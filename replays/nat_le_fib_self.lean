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
s 1
s 2
s 3
s 4
v n0
+ 5 6
v n1
= 7 8
bot
imp 9 10
all 11
imp 12 10
+ 1 6
* 1 8
s 15
= 14 16
imp 17 10
all 18
imp 19 10
v n2
* 6 16
+ 22 0
= 21 23
imp 24 10
all 25
imp 26 10
imp 27 10
imp 20 28
imp 29 10
+ 2 6
* 2 8
s 32
= 31 33
imp 34 10
all 35
imp 36 10
* 6 33
+ 38 1
= 21 39
imp 40 10
all 41
imp 42 10
imp 43 10
imp 37 44
imp 45 10
v n3
s 47
s 48
+ 49 6
v n7
= 50 51
imp 52 10
all 53
imp 54 10
s 21
+ 56 6
v n4
* 48 58
s 59
= 57 60
imp 61 10
all 62
imp 63 10
v n5
* 6 60
+ 66 21
= 65 67
imp 68 10
all 69
imp 70 10
imp 71 10
imp 64 72
imp 73 10
s 8
+ 75 6
* 49 58
s 77
= 76 78
imp 79 10
all 80
imp 81 10
* 6 78
+ 83 8
= 65 84
imp 85 10
all 86
imp 87 10
imp 88 10
imp 82 89
imp 90 10
+ 21 8
s 92
+ 93 6
s 49
* 95 58
s 96
= 94 97
imp 98 10
all 99
imp 100 10
* 6 97
+ 102 92
= 65 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 101 108
imp 109 10
imp 91 110
imp 74 111
imp 55 112
all 113
all 114
all 115
+ 48 6
s 58
* 118 8
s 119
= 117 120
imp 121 10
all 122
imp 123 10
* 6 120
+ 125 47
= 21 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
imp 133 10
imp 116 134
imp 135 10
imp 136 10
imp 46 137
imp 138 10
imp 139 10
imp 30 140
imp 141 10
imp 142 10
all 143
imp 144 10
imp 145 10
all 146
imp 147 10
+ 21 6
= 149 8
imp 150 10
all 151
imp 152 10
imp 148 153
all 154
imp 13 155
all 156"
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
imp 373 89
imp 456 801
imp 802 89
imp 803 89
imp 373 804
imp 805 89
imp 806 89
imp 356 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
= 341 17
imp 816 89
all 817
imp 818 89
= 341 5
imp 820 89
all 821
imp 822 89
= 341 69
imp 824 89
all 825
imp 826 89
imp 823 827
imp 819 828
all 829
all 830
* 112 1
= 832 17
imp 833 89
all 834
imp 835 89
= 832 69
imp 837 89
all 838
imp 839 89
imp 836 840
all 841
all 842
all 843
imp 173 108
all 845
all 846
= 25 69
imp 848 89
all 849
imp 850 89
imp 823 851
all 852
all 853
= 8 112
imp 855 89
all 856
imp 857 89
= 59 17
imp 859 89
all 860
imp 861 89
imp 858 862
imp 823 863
all 864
imp 121 89
imp 865 866
imp 867 89
imp 868 89
imp 823 869
imp 870 89
imp 871 89
all 872
imp 873 89
all 874
all 875
imp 823 197
all 877
* 5 5
* 5 879
s 880
= 58 881
imp 882 89
all 883
imp 884 89
imp 823 885
all 886
* 112 17
* 888 59
* 148 70
= 889 890
all 891
all 892
all 893
all 894
= 341 127
imp 896 89
all 897
imp 898 89
= 8 127
imp 900 89
all 901
imp 902 89
= 59 225
imp 904 89
all 905
imp 906 89
imp 903 907
imp 823 908
all 909
= 25 112
imp 911 89
all 912
imp 913 89
* 168 225
s 915
* 916 5
* 246 225
s 918
* 919 1
s 920
= 917 921
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 219 928
imp 914 929
imp 910 930
imp 899 931
all 932
all 933
all 934
all 935
s 70
* 5 937
+ 938 1
* 17 939
s 940
s 69
* 942 937
= 941 943
all 944
all 945
all 946
= 59 112
imp 948 89
all 949
imp 950 89
imp 204 951
imp 823 952
all 953
= 7 112
imp 955 89
all 956
imp 957 89
* 6 127
s 959
* 960 1
* 308 17
s 962
= 961 963
imp 964 89
all 965
imp 966 89
imp 958 967
all 968
imp 969 89
all 970
imp 971 89
imp 954 972
imp 819 973
all 974
all 975
s 251
+ 888 5
* 977 978
+ 17 979
* 1 978
+ 981 17
* 982 246
+ 983 5
= 980 984
all 985
all 986
all 987
all 988
* 308 1
= 990 5
imp 991 89
all 992
imp 993 89
+ 225 5
= 995 314
imp 996 89
all 997
imp 998 89
imp 999 89
imp 312 1000
imp 1001 89
imp 994 1002
imp 321 1003
all 1004
all 1005
all 1006
all 1007
all 1008
= 341 112
imp 1010 89
all 1011
imp 1012 89
= 59 127
imp 1014 89
all 1015
imp 1016 89
imp 858 1017
imp 823 1018
all 1019
= 5 314
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 312 1025
imp 1026 89
= 169 225
imp 1028 89
all 1029
imp 1030 89
* 168 567
s 1032
= 7 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 5
= 515 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
= 112 1039
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1037 1051
imp 1052 89
imp 1046 1053
imp 1031 1054
all 1055
all 1056
imp 1057 89
imp 1027 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 858 1063
imp 1020 1064
imp 1013 1065
all 1066
all 1067
all 1068
all 1069
imp 292 903
all 1071
all 1072
all 1073
all 1074
= 128 5
imp 1076 89
all 1077
imp 1078 89
* 168 127
s 1080
= 7 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 5
= 112 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1046 1094
imp 1031 1095
all 1096
all 1097
imp 1098 89
all 1099
imp 1100 89
imp 1079 1101
imp 865 1102
imp 823 1103
all 1104
all 1105
all 1106
all 1107
s 231
= 419 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 112
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
= 169 567
imp 1123 89
all 1124
imp 1125 89
* 168 515
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 655 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 292
imp 1126 1142
all 1143
all 1144
imp 1145 89
imp 1122 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
all 1155
all 1156
all 1157
* 168 655
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 5
= 558 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 1046
imp 1031 1174
all 1175
all 1176
= 169 112
imp 1178 89
all 1179
imp 1180 89
= 225 1087
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1085 1186
imp 1187 89
imp 1188 1046
imp 1181 1189
imp 1177 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
= 375 516
imp 1199 89
all 1200
imp 1201 89
imp 1202 414
all 1203
all 1204
all 1205
* 526 5
s 1207
= 419 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 112
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1206 1222
imp 1223 89
imp 1224 89
imp 373 1225
imp 1226 89
imp 1227 89
imp 356 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
s 725
= 375 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 414
all 1242
all 1243
all 1244
+ 112 127
s 1246
+ 1247 1
s 734
* 1249 5
s 1250
= 1248 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 1246
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1245 1265
imp 1266 89
imp 1267 89
imp 373 1268
imp 1269 89
imp 1270 89
imp 356 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 720 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1236 1285
all 1286
all 1287
+ 127 112
s 1289
+ 1290 1
= 1291 1251
imp 1292 89
all 1293
imp 1294 89
+ 1256 1289
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1303 89
imp 1245 1304
imp 1305 89
imp 1306 89
imp 373 1307
imp 1308 89
imp 1309 89
imp 356 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 791 1318
imp 693 1319
all 1320
all 1321
all 1322
imp 356 89
imp 418 1324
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
s 357
s 1339
s 1340
= 375 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 414
all 1346
all 1347
all 1348
s 1341
+ 1350 1
* 1350 5
s 1352
= 1351 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 1341
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1349 1367
imp 1368 89
imp 1369 89
imp 373 1370
imp 1371 89
imp 1372 89
imp 356 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1236 89
all 1382
imp 1383 89
all 1384
= 375 515
imp 1386 89
all 1387
imp 1388 89
imp 1389 414
all 1390
all 1391
all 1392
imp 1122 89
imp 1393 1394
imp 1395 89
imp 1396 89
imp 373 1397
imp 1398 89
imp 1399 89
imp 356 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
all 1411
= 224 112
imp 1413 89
all 1414
imp 1415 89
s 133
+ 1417 1
= 1418 135
imp 1419 89
all 1420
imp 1421 89
imp 108 1422
imp 1416 1423
all 1424
all 1425
all 1426
all 1427
+ 226 1
= 1429 570
imp 1430 89
all 1431
imp 1432 89
+ 575 225
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 566 1442
imp 1443 89
imp 1444 89
imp 373 1445
imp 1446 89
imp 1447 89
imp 356 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
= 224 610
imp 1457 89
all 1458
imp 1459 89
+ 615 127
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
imp 1468 89
imp 607 1469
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
s 599
= 375 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 414
all 1489
all 1490
all 1491
s 608
* 1493 5
s 1494
= 419 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 112
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
imp 1508 89
imp 1492 1509
imp 1510 89
imp 1511 89
imp 373 1512
imp 1513 89
imp 1514 89
imp 356 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
= 1 18
imp 1523 1524
imp 1483 1525
imp 1456 1526
all 1527
all 1528
all 1529
all 1530
imp 791 108
imp 693 1532
all 1533
all 1534
all 1535
imp 1236 823
all 1537
all 1538
imp 1408 823
imp 819 1540
all 1541
all 1542
= 358 112
imp 1544 89
all 1545
imp 1546 89
imp 791 186
imp 693 1548
imp 1547 1549
all 1550
all 1551
all 1552
+ 1341 515
= 375 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 414
all 1559
all 1560
all 1561
+ 1341 127
s 1563
* 1564 5
s 1565
= 419 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 112
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 373 1583
imp 1584 89
imp 1585 89
imp 356 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
+ 1341 17
+ 1595 1
= 1596 5
imp 1597 89
all 1598
imp 1599 89
imp 1594 1600
all 1601
all 1602
+ 1341 1
= 1604 17
imp 1605 89
all 1606
hyp
+ 1341 567
= 375 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 414
all 1614
all 1615
all 1616
+ 1341 112
s 1618
* 1619 5
s 1620
= 224 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 127
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1617 1635
imp 1636 89
imp 1637 89
imp 373 1638
imp 1639 89
imp 1640 89
imp 356 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
spec 1602 1 1608
spec 1601 5 1650
= 375 567
imp 1652 89
all 1653
imp 1654 89
imp 1655 414
all 1656
all 1657
all 1658
* 246 5
s 1660
= 1429 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 225
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1659 1675
imp 1676 89
imp 1677 89
imp 373 1678
imp 1679 89
imp 1680 89
imp 356 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
+ 1341 5
= 1 1690
refl 1604
law 1692
subst 1691 1604 17 1608 1693
subst 1689 17 1604 1694 1608
mp 1649 1651 1695
subst 858 1604 17 1608 1696
mp 117 1608 1697
intro 1698
gen 1699
mp 1607 1608 1700
intro 1701
dne 1702
intro 1703
gen 1704
intro 1705
gen 1706
intro 1707
+ 1341 516
= 375 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 414
all 1714
all 1715
all 1716
+ 1341 223
s 1718
* 1719 5
s 1720
= 419 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 112
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
imp 1734 89
imp 1717 1735
imp 1736 89
imp 1737 89
imp 373 1738
imp 1739 89
imp 1740 89
imp 356 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 1341 168
+ 1750 1
= 1751 5
imp 1752 89
all 1753
imp 1754 89
imp 1749 1755
all 1756
imp 1602 1757
all 1758
+ 1341 0
= 375 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 414
all 1765
all 1766
all 1767
s 1760
* 1769 5
s 1770
= 419 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 112
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 89
imp 1768 1785
imp 1786 89
imp 1787 89
imp 373 1788
imp 1789 89
imp 1790 89
imp 356 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
+ 1760 1
= 1800 5
imp 1801 89
all 1802
imp 1803 89
imp 1799 1804
all 1805
ind 1602
= 1760 1
imp 1808 1804
spec 110 1760 1608
spec 1809 1 1810
= 419 1353
imp 1812 89
all 1813
imp 1814 89
+ 1358 112
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1349 1824
imp 1825 89
imp 1826 89
imp 373 1827
imp 1828 89
imp 1829 89
imp 356 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
= 1341 1
imp 1838 1839
imp 1381 1840
= 224 1353
imp 1842 89
all 1843
imp 1844 89
+ 1358 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1349 1854
imp 1855 89
imp 1856 89
imp 373 1857
imp 1858 89
imp 1859 89
imp 356 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1838 104
imp 1868 1869
all 1870
spec 724 1341 1608
spec 1871 1341 1872
spec 1841 1 1873
mp 1381 1874 1608
= 224 1661
imp 1876 89
all 1877
imp 1878 89
+ 1666 127
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1659 1888
imp 1889 89
imp 1890 89
imp 373 1891
imp 1892 89
imp 1893 89
imp 356 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
+ 51 51
+ 51 1903
+ 51 1904
+ 51 1905
= 1 1341
+ 1905 51
= 1908 1
+ 1904 51
+ 51 1910
= 1911 341
= 1910 1
+ 1903 51
+ 51 1914
= 1915 341
+ 1903 1
+ 51 341
= 1917 1918
+ 51 5
+ 1920 1
+ 51 8
= 1921 1922
all 1923
spec 23 51 1608
spec 1924 51 1925
spec 1919 51 1926
refl 1915
law 1928
subst 1916 1914 1904 1927 1929
+ 1904 1
+ 51 1917
= 1931 1932
spec 1924 1903 1925
spec 1933 51 1934
subst 1913 1915 1905 1930 1935
refl 1911
law 1937
subst 1912 1910 1905 1936 1938
+ 1905 1
+ 51 1931
= 1940 1941
spec 1924 1904 1925
spec 1942 51 1943
subst 1909 1911 1906 1939 1944
s 1905
= 1 1908
+ 1905 0
s 1948
= 1949 193
add0 1905
law 1951
refl 1949
law 1953
subst 1950 1948 1905 1952 1954
addS 1905 0
law 1956
subst 1909 1949 1946 1955 1957
refl 1908
law 1959
subst 1947 1908 1946 1958 1960
= 1341 193
= 1340 1
s 1904
= 1 1910
+ 1904 0
s 1966
= 1967 193
add0 1904
law 1969
refl 1967
law 1971
subst 1968 1966 1904 1970 1972
addS 1904 0
law 1974
subst 1913 1967 1964 1973 1975
refl 1910
law 1977
subst 1965 1910 1964 1976 1978
= 1340 193
= 1339 1
s 1903
= 1 1914
= 1914 1
+ 1903 0
s 1985
= 1986 193
add0 1903
law 1988
refl 1986
law 1990
subst 1987 1985 1903 1989 1991
addS 1903 0
law 1993
subst 1984 1986 1982 1992 1994
refl 1914
law 1996
subst 1983 1914 1982 1995 1997
= 1339 193
= 1 1903
= 1903 1
+ 51 0
s 2002
= 2003 193
add0 51
law 2005
refl 2003
law 2007
subst 2004 2002 51 2006 2008
addS 51 0
law 2010
subst 2001 2003 357 2009 2011
refl 1903
law 2013
subst 2000 1903 357 2012 2014
refl 1339
law 2016
subst 1999 357 1903 2015 2017
subst 1981 1982 1914 1998 2018
subst 1981 1914 1904 1927 2019
refl 1340
law 2021
subst 1980 1339 1904 2020 2022
subst 1963 1964 1910 1979 2023
subst 1963 1910 1905 1936 2024
refl 1341
law 2026
subst 1962 1340 1905 2025 2027
subst 1839 1946 1908 1961 2028
subst 1839 1908 1906 1945 2029
subst 1907 1341 1906 2030 2027
+ 1906 0
add0 1906
law 2033
+ 1 0
= 1760 2035
refl 1760
law 2037
subst 2036 1341 1906 2030 2038
subst 1808 2032 1906 2034 2039
subst 1808 1906 1341 2031 2040
subst 1902 1760 1341 2041 1608
mp 1838 1875 2042
subst 1808 1341 1 2043 2041
mp 1808 1811 2044
intro 2045
gen 2046
mp 1806 1807 2047
+ 1341 655
= 375 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 414
all 2054
all 2055
all 2056
+ 1341 225
s 2058
* 2059 5
s 2060
= 419 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 112
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 89
imp 2057 2075
imp 2076 89
imp 2077 89
imp 373 2078
imp 2079 89
imp 2080 89
imp 356 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
spec 1411 1690 1608
+ 1341 246
+ 2093 1
= 2094 17
imp 2095 89
all 2096
imp 2097 89
+ 1619 1
= 2099 17
imp 2100 89
all 2101
imp 2102 89
= 2094 1619
imp 2104 89
all 2105
imp 2106 89
+ 1718 1
= 2108 1564
imp 2109 89
all 2110
imp 2111 89
+ 1564 1
= 2113 5
imp 2114 89
all 2115
imp 2116 89
= 2108 5
imp 2118 89
all 2119
imp 2120 89
imp 2117 2121
imp 2112 2122
+ 1341 226
+ 2124 1
= 2125 17
imp 2126 89
all 2127
imp 2128 89
= 2125 5
imp 2130 89
all 2131
imp 2132 89
imp 108 2133
imp 2129 2134
all 2135
s 1595
spec 125 1750 1608
spec 2136 2137 2138
spec 2123 5 2139
= 1750 2137
= 2093 1
imp 2142 2121
spec 110 1750 1608
spec 2143 2137 2144
+ 51 17
+ 51 2146
+ 51 2147
+ 51 2148
+ 51 2149
+ 51 2150
= 1 1619
= 1619 1
+ 2150 51
+ 51 112
+ 51 2155
+ 51 2156
+ 51 2157
+ 51 2158
+ 2159 51
= 2160 1
+ 2149 51
+ 51 2162
+ 2158 51
+ 51 2164
= 2165 341
= 2164 1
+ 2148 51
+ 51 2168
+ 2157 51
+ 51 2170
= 2171 341
= 2170 1
+ 2147 51
+ 51 2174
+ 2156 51
+ 51 2176
= 2177 341
= 2176 1
+ 2146 51
+ 51 2180
+ 2155 51
+ 51 2182
= 2183 341
= 2182 1
+ 17 51
+ 51 2186
+ 112 51
+ 51 2188
= 2189 341
+ 1 112
= 113 2191
spec 15 17 1608
spec 2192 51 2193
refl 2187
law 2195
subst 2190 2186 2146 2194 2196
+ 2155 1
+ 51 113
= 2198 2199
spec 1924 17 1925
spec 2200 51 2201
subst 2185 2187 2147 2197 2202
refl 2181
law 2204
subst 2184 2180 2147 2203 2205
+ 2156 1
+ 51 2198
= 2207 2208
spec 1924 2146 1925
spec 2209 51 2210
subst 2179 2181 2148 2206 2211
refl 2175
law 2213
subst 2178 2174 2148 2212 2214
+ 2157 1
+ 51 2207
= 2216 2217
spec 1924 2147 1925
spec 2218 51 2219
subst 2173 2175 2149 2215 2220
refl 2169
law 2222
subst 2172 2168 2149 2221 2223
+ 2158 1
+ 51 2216
= 2225 2226
spec 1924 2148 1925
spec 2227 51 2228
subst 2167 2169 2150 2224 2229
refl 2163
law 2231
subst 2166 2162 2150 2230 2232
+ 2159 1
+ 51 2225
= 2234 2235
spec 1924 2149 1925
spec 2236 51 2237
subst 2161 2163 2151 2233 2238
s 2150
= 1 2160
+ 2150 0
s 2242
+ 2159 0
s 2244
= 2245 193
add0 2150
law 2247
refl 2243
law 2249
subst 2246 2242 2150 2248 2250
addS 2150 0
law 2252
subst 2161 2243 2240 2251 2253
refl 2154
law 2255
subst 2241 2154 2240 2254 2256
= 1619 193
= 1618 1
+ 1906 17
+ 1906 112
= 2261 1
+ 1905 17
+ 51 2263
+ 1905 112
+ 51 2265
= 2266 341
= 2265 1
+ 1904 17
+ 51 2269
+ 1904 112
+ 51 2271
= 2272 341
= 2271 1
+ 1903 17
+ 51 2275
+ 1903 112
+ 51 2277
= 2278 341
spec 1919 17 1926
refl 2276
law 2281
subst 2279 2275 2147 2280 2282
spec 1933 17 1934
subst 2274 2276 2148 2283 2284
refl 2270
law 2286
subst 2273 2269 2148 2285 2287
spec 1942 17 1943
subst 2268 2270 2149 2288 2289
refl 2264
law 2291
subst 2267 2263 2149 2290 2292
+ 1906 1
+ 51 1940
= 2294 2295
spec 1924 1905 1925
spec 2296 17 2297
subst 2262 2264 2150 2293 2298
= 1618 2191
refl 1595
law 2301
subst 2300 1341 1906 2030 2302
subst 2259 2260 2150 2299 2303
refl 2137
law 2305
subst 2258 1595 2150 2304 2306
subst 2153 2240 2154 2257 2307
subst 2153 2154 2151 2239 2308
subst 2152 2137 2151 2309 2306
+ 1906 2146
+ 1906 2155
= 2312 1
+ 1905 2146
+ 51 2314
+ 1905 2155
+ 51 2316
= 2317 341
= 2316 1
+ 1904 2146
+ 51 2320
+ 1904 2155
+ 51 2322
= 2323 341
= 2322 1
+ 1903 2146
+ 51 2326
+ 1903 2155
+ 51 2328
= 2329 341
spec 1919 2146 1926
refl 2327
law 2332
subst 2330 2326 2148 2331 2333
spec 1933 2146 1934
subst 2325 2327 2149 2334 2335
refl 2321
law 2337
subst 2324 2320 2149 2336 2338
spec 1942 2146 1943
subst 2319 2321 2150 2339 2340
refl 2315
law 2342
subst 2318 2314 2150 2341 2343
spec 2296 2146 2297
subst 2313 2315 2151 2344 2345
+ 1906 168
+ 1906 246
= 2348 2294
= 246 1
= 1 2188
= 2188 1
+ 17 0
s 2353
+ 112 0
s 2355
= 2356 193
add0 17
law 2358
refl 2354
law 2360
subst 2357 2353 17 2359 2361
addS 17 0
law 2363
subst 2352 2354 168 2362 2364
refl 2186
law 2366
subst 2351 2186 168 2365 2367
subst 2350 2186 2146 2194 2368
refl 2347
law 2370
subst 2349 168 2146 2369 2371
+ 1 246
= 2093 2373
refl 1750
law 2375
subst 2374 1341 1906 2030 2376
subst 2142 2347 2311 2372 2377
subst 2142 2311 2151 2346 2378
subst 2142 2151 2137 2310 2379
mp 2141 2145 2380
mp 2107 2140 2381
= 25 17
imp 2383 89
all 2384
imp 2385 89
= 2113 112
imp 2387 89
all 2388
imp 2389 89
imp 121 2117
imp 2390 2391
+ 2059 1
= 2393 17
imp 2394 89
all 2395
imp 2396 89
= 2393 5
imp 2398 89
all 2399
imp 2400 89
imp 108 2401
imp 2397 2402
all 2403
spec 125 2137 1608
spec 2404 5 2405
spec 2392 5 2406
= 2099 6
imp 2408 89
all 2409
imp 2410 89
= 2113 168
imp 2412 89
all 2413
imp 2414 89
imp 186 2117
imp 2415 2416
spec 2404 193 2405
spec 2417 5 2418
+ 1618 1
= 2420 5
imp 2421 89
all 2422
imp 2423 89
+ 1563 1
= 2425 5
imp 2426 89
all 2427
imp 2428 89
= 2113 6
imp 2430 89
all 2431
imp 2432 89
imp 2429 2433
spec 175 1595 1608
spec 2434 1 2435
+ 1341 558
= 375 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 414
all 2442
all 2443
all 2444
s 1609
* 2446 5
s 2447
= 419 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 112
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2461 89
imp 2445 2462
imp 2463 89
imp 2464 89
imp 373 2465
imp 2466 89
imp 2467 89
imp 356 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 2429
spec 2477 1 1608
mp 2089 2478 1608
mp 2424 2436 2479
mp 2411 2419 2480
s 2049
= 375 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 414
all 2487
all 2488
all 2489
s 2059
* 2491 5
s 2492
= 224 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 127
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
imp 2506 89
imp 2490 2507
imp 2508 89
imp 2509 89
imp 373 2510
imp 2511 89
imp 2512 89
imp 356 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
= 358 1618
imp 2522 89
all 2523
imp 2524 89
= 358 1563
imp 2526 89
all 2527
imp 2528 89
= 224 2448
imp 2530 89
all 2531
imp 2532 89
+ 2453 127
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 89
imp 2445 2542
imp 2543 89
imp 2544 89
imp 373 2545
imp 2546 89
imp 2547 89
imp 356 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
s 2437
= 375 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 414
all 2562
all 2563
all 2564
s 2446
* 2566 5
s 2567
= 419 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 112
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2565 2582
imp 2583 89
imp 2584 89
imp 373 2585
imp 2586 89
imp 2587 89
imp 356 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 186
imp 2556 2597
imp 2529 2598
= 358 2058
imp 2600 89
all 2601
imp 2602 89
v n10
+ 1341 2604
= 375 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 414
all 2610
all 2611
all 2612
s 1554
* 2614 5
s 2615
= 224 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 127
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 89
imp 2613 2630
imp 2631 89
imp 2632 89
imp 373 2633
imp 2634 89
imp 2635 89
imp 356 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
s 2605
= 375 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 414
all 2650
all 2651
all 2652
s 2614
* 2654 5
s 2655
= 419 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 112
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2653 2670
imp 2671 89
imp 2672 89
imp 373 2673
imp 2674 89
imp 2675 89
imp 356 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 186
imp 2644 2685
imp 2603 2686
all 2687
spec 1552 1595 1608
spec 2688 1 2689
spec 2599 5 2690
= 1604 1618
imp 2692 89
all 2693
imp 2694 89
= 358 1341
imp 2696 89
all 2697
imp 2698 89
= 1604 5
imp 2700 89
all 2701
imp 2702 89
= 358 5
imp 2704 89
all 2705
imp 2706 89
imp 2703 2707
imp 2699 2708
= 358 17
imp 2710 89
all 2711
imp 2712 89
imp 108 2707
imp 2713 2714
all 2715
spec 125 357 1608
spec 2716 1341 2717
spec 2709 1595 2718
+ 357 1339
= 2720 1341
spec 2697 1339 1608
= 2720 1
+ 1903 1904
spec 1919 1904 1926
+ 1903 1339
= 2726 1917
refl 2726
law 2728
subst 2727 1339 1904 2020 2729
+ 1 1339
= 2720 2731
refl 2720
law 2733
subst 2732 357 1903 2015 2734
subst 2723 2726 2724 2730 2735
subst 2723 2724 1906 2725 2736
subst 2723 1906 1341 2031 2737
mp 2721 2722 2738
intro 2739
mp 2699 2719 2740
= 1595 1595
spec 2693 17 1608
mp 2742 2743 2302
intro 2744
mp 2695 2741 2745
mp 2525 2691 2746
mp 2089 2747 1608
subst 1689 1750 2137 2380 1608
mp 2521 2748 2749
mp 219 2481 2750
mp 2103 2407 2751
= 5 5
= 17 1
imp 2754 121
spec 110 5 1608
spec 2755 5 2756
refl 5
law 2758
mp 2753 2757 2759
mp 2386 2752 2760
mp 2103 2382 2761
mp 2098 1608 2762
intro 2763
gen 2764
mp 2091 2092 2765
intro 2766
dne 2767
intro 2768
gen 2769
intro 2770
gen 2771
mp 1759 2048 2772
mp 1603 1708 2773
intro 2774
= 112 193
imp 2776 89
all 2777
spec 877 17 1608
= 341 357
imp 2780 89
all 2781
imp 2782 89
imp 2707 823
imp 2783 2784
imp 108 823
imp 819 2786
all 2787
spec 125 51 1608
spec 2788 357 2789
spec 2785 17 2790
spec 102 51 1608
mp 2783 2791 2792
mp 1547 2793 1608
mp 1013 2779 2794
= 419 17
imp 2796 89
all 2797
imp 2798 89
spec 1411 1 1608
+ 0 127
s 2801
+ 2802 1
= 2803 112
imp 2804 89
all 2805
imp 2806 89
= 224 2802
imp 2808 89
all 2809
imp 2810 89
+ 0 225
s 2812
= 1429 2813
imp 2814 89
all 2815
imp 2816 89
+ 2813 1
= 2818 5
imp 2819 89
all 2820
imp 2821 89
= 1429 5
imp 2823 89
all 2824
imp 2825 89
imp 2822 2826
imp 2817 2827
+ 568 1
= 2829 17
imp 2830 89
all 2831
imp 2832 89
= 2829 5
imp 2834 89
all 2835
imp 2836 89
imp 108 2837
imp 2833 2838
all 2839
+ 0 112
s 2841
spec 125 246 1608
spec 2840 2842 2843
spec 2828 17 2844
= 246 2842
= 223 1
imp 2847 2826
spec 110 246 1608
spec 2848 2842 2849
= 1 2802
= 2802 1
+ 1 127
= 128 2853
spec 15 112 1608
spec 2854 51 2855
+ 127 51
= 1 2857
= 2857 1
+ 127 0
s 2860
= 2861 193
add0 112
law 2863
refl 2356
law 2865
subst 2862 2355 112 2864 2866
addS 112 0
law 2868
subst 2859 2356 246 2867 2869
refl 2188
law 2871
subst 2858 2188 246 2870 2872
= 2802 193
spec 3 112 1608
refl 2842
law 2876
subst 2874 2841 112 2875 2877
subst 2852 246 2188 2873 2878
subst 2852 2188 2155 2856 2879
subst 2851 2842 2155 2880 2877
subst 2847 2188 2155 2856 2873
subst 2847 2155 2842 2881 2882
mp 2846 2850 2883
mp 2811 2845 2884
+ 5 127
+ 2886 1
= 2887 112
imp 2888 89
all 2889
imp 2890 89
= 2803 2886
imp 2892 89
all 2893
imp 2894 89
+ 17 225
= 2818 2896
imp 2897 89
all 2898
imp 2899 89
+ 2896 1
= 2901 5
imp 2902 89
all 2903
imp 2904 89
imp 2905 2822
imp 2900 2906
+ 0 567
s 2908
+ 2909 1
= 2910 17
imp 2911 89
all 2912
imp 2913 89
= 2910 5
imp 2915 89
all 2916
imp 2917 89
imp 108 2918
imp 2914 2919
all 2920
spec 125 2842 1608
spec 2921 2191 2922
spec 2907 17 2923
= 128 127
imp 2925 89
all 2926
imp 2927 89
+ 225 1
= 2929 5
imp 2930 89
all 2931
imp 2932 89
= 2818 18
imp 2934 89
all 2935
imp 2936 89
imp 2933 2937
imp 819 2938
+ 0 17
s 2940
+ 2941 1
= 2942 135
imp 2943 89
all 2944
imp 2945 89
imp 108 2946
imp 1013 2947
all 2948
all 2949
spec 1427 0 1608
spec 2950 1 2951
spec 2949 112 2952
spec 2939 112 2953
imp 720 823
imp 1013 2955
spec 1542 5 1608
spec 2956 1 2957
= 358 168
imp 2959 89
all 2960
imp 2961 89
= 358 6
imp 2963 89
all 2964
imp 2965 89
imp 2966 823
spec 846 51 1608
spec 2967 5 2968
subst 2707 127 6 1608 1608
mp 2962 2969 2970
mp 819 2958 2971
mp 1408 2972 1608
mp 823 2954 2973
spec 92 112 1608
mp 2928 2974 2975
mp 2895 2924 2976
= 2191 17
= 2886 1
imp 2979 2905
spec 110 2191 1608
spec 2980 17 2981
= 1 112
= 1429 529
imp 2984 89
all 2985
imp 2986 89
+ 534 225
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 89
imp 525 2996
imp 2997 89
imp 2998 89
imp 373 2999
imp 3000 89
imp 3001 89
imp 356 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
= 2829 1208
imp 3011 89
all 3012
imp 3013 89
+ 1213 567
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 1206 3023
imp 3024 89
imp 3025 89
imp 373 3026
imp 3027 89
imp 3028 89
imp 356 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
+ 516 1
= 3038 736
imp 3039 89
all 3040
imp 3041 89
+ 741 515
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 733 3051
imp 3052 89
imp 3053 89
imp 373 3054
imp 3055 89
imp 3056 89
imp 356 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 419 1251
imp 3066 89
all 3067
imp 3068 89
+ 1256 112
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3076 89
imp 3077 89
imp 1245 3078
imp 3079 89
imp 3080 89
imp 373 3081
imp 3082 89
imp 3083 89
imp 356 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 1 2886
imp 3092 3093
imp 3065 3094
imp 693 3095
= 375 2604
imp 3097 89
all 3098
imp 3099 89
imp 3100 414
all 3101
all 3102
all 3103
* 516 5
s 3105
= 1429 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 225
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3104 3120
imp 3121 89
imp 3122 89
imp 373 3123
imp 3124 89
imp 3125 89
imp 356 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
s 2604
= 375 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 414
all 3140
all 3141
all 3142
* 517 5
s 3144
= 224 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3143 3159
imp 3160 89
imp 3161 89
imp 373 3162
imp 3163 89
imp 3164 89
imp 356 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
s 3135
= 375 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 414
all 3179
all 3180
all 3181
s 517
* 3183 5
s 3184
= 419 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 112
= 17 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 3182 3199
imp 3200 89
imp 3201 89
imp 373 3202
imp 3203 89
imp 3204 89
imp 356 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 1524
imp 3173 3214
imp 3134 3215
all 3216
all 3217
spec 1530 5 1608
spec 3218 1 3219
spec 1528 112 3220
spec 3096 17 3221
mp 1408 3222 1608
= 3038 1661
imp 3224 89
all 3225
imp 3226 89
+ 1666 515
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 89
imp 1659 3236
imp 3237 89
imp 3238 89
imp 373 3239
imp 3240 89
imp 3241 89
imp 356 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
subst 3250 127 6 1608 1608
mp 3037 3223 3251
= 2829 1661
imp 3253 89
all 3254
imp 3255 89
+ 1666 567
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3256 3262
imp 3263 89
imp 3264 89
imp 1659 3265
imp 3266 89
imp 3267 89
imp 373 3268
imp 3269 89
imp 3270 89
imp 356 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
s 6
= 226 193
refl 223
law 3282
subst 3281 127 6 1608 3283
subst 3279 223 3280 3284 1608
mp 3010 3252 3285
refl 17
law 3287
subst 2983 17 2191 3286 3288
mp 2978 2982 3289
mp 2891 2977 3290
mp 2807 2885 3291
mp 1416 1608 3292
intro 3293
gen 3294
mp 1410 2800 3295
intro 3296
dne 3297
mp 2799 1608 3298
intro 3299
gen 3300
mp 2778 2795 3301
intro 3302
dne 3303
intro 3304
intro 3305
intro 3306
gen 3307
gen 3308
gen 3309
mp 1553 2775 3310
intro 3311
= 17 193
imp 3313 89
all 3314
spec 877 5 1608
mp 819 3316 1608
= 375 568
imp 3318 89
all 3319
imp 3320 89
imp 3321 414
all 3322
all 3323
all 3324
* 374 5
s 3326
= 224 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 127
= 17 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
imp 3340 89
imp 3325 3341
imp 3342 89
imp 3343 89
imp 373 3344
imp 3345 89
imp 3346 89
imp 356 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
spec 1538 1 1608
spec 1537 5 3356
subst 1689 17 193 1608 1608
mp 3355 3357 3358
mp 819 1608 3359
intro 3360
gen 3361
mp 3315 3317 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
mp 1543 3312 3369
intro 3370
imp 557 823
all 3372
imp 1538 3373
all 3374
imp 483 823
all 3376
ind 1538
= 1 5
spec 485 1 1608
mp 483 3380 1608
refl 1
law 3382
subst 3379 1 51 3381 3383
spec 92 51 1608
subst 823 51 1 3384 3385
intro 3386
gen 3387
mp 3377 3378 3388
imp 791 89
all 3390
spec 1411 6 1608
spec 2788 1 2789
spec 2787 5 3393
imp 638 823
spec 3395 1 1608
mp 791 3396 1608
mp 823 3394 3397
= 224 1251
imp 3399 89
all 3400
imp 3401 89
+ 1256 127
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 1245 3411
imp 3412 89
imp 3413 89
imp 373 3414
imp 3415 89
imp 3416 89
imp 356 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 1523 108
imp 1483 3426
imp 3213 108
imp 3173 3428
all 3429
spec 1535 168 1608
spec 3430 1 3431
spec 3427 5 3432
mp 791 3433 1608
mp 3425 3434 1608
mp 204 3398 3435
mp 819 1608 3436
intro 3437
gen 3438
mp 3391 3392 3439
intro 3440
dne 3441
intro 3442
gen 3443
intro 3444
gen 3445
mp 3375 3389 3446
mp 1539 3371 3447
intro 3448
= 17 0
imp 3450 89
spec 198 17 1608
mp 3451 3452 1608
spec 130 1 1608
+ 127 5
= 3455 1
spec 2854 1 2855
subst 3456 2191 17 3289 3457
mp 114 3454 3458
intro 3459
mp 132 1608 3460
intro 3461
gen 3462
mp 1410 2800 3463
intro 3464
dne 3465
mp 117 1608 3466
intro 3467
gen 3468
mp 2778 3453 3469
intro 3470
dne 3471
mp 108 1608 3472
intro 3473
= 1 17
= 224 343
imp 3476 89
all 3477
imp 3478 89
+ 348 127
= 17 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
imp 3487 89
imp 418 3488
imp 3489 89
imp 3490 89
imp 373 3491
imp 3492 89
imp 3493 89
imp 356 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
spec 447 5 1608
subst 1689 17 0 1608 1608
mp 3502 3503 3504
subst 3475 5 0 3505 2759
spec 97 1 1608
subst 204 0 5 3506 3507
mp 108 1608 3508
intro 3509
mp 3451 3474 3510
intro 3511
dne 3512
intro 3513
intro 3514
gen 3515
gen 3516
gen 3517
mp 1536 3449 3518
intro 3519
+ 225 127
s 3521
+ 3522 1
= 3523 1495
imp 3524 89
all 3525
imp 3526 89
+ 1500 3521
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
imp 1492 3536
imp 3537 89
imp 3538 89
imp 373 3539
imp 3540 89
imp 3541 89
imp 356 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 224 3185
imp 3551 89
all 3552
imp 3553 89
+ 3190 127
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 3182 3563
imp 3564 89
imp 3565 89
imp 373 3566
imp 3567 89
imp 3568 89
imp 356 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3213 104
imp 3577 3578
v n11
s 3580
s 3581
= 375 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 414
all 3587
all 3588
all 3589
s 1237
* 3591 5
s 3592
= 224 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 127
= 17 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
imp 3606 89
imp 3590 3607
imp 3608 89
imp 3609 89
imp 373 3610
imp 3611 89
imp 3612 89
imp 356 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 419 3593
imp 3622 89
all 3623
imp 3624 89
+ 3598 112
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 3633 89
imp 3590 3634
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
imp 3648 104
imp 3621 3649
all 3650
spec 724 374 1608
spec 3651 1 3652
spec 3579 18 3653
mp 1523 3654 1608
= 2829 3106
imp 3656 89
all 3657
imp 3658 89
+ 3111 567
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 3104 3668
imp 3669 89
imp 3670 89
imp 373 3671
imp 3672 89
imp 3673 89
imp 356 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 419 3145
imp 3683 89
all 3684
imp 3685 89
+ 3150 112
= 17 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
imp 3694 89
imp 3143 3695
imp 3696 89
imp 3697 89
imp 373 3698
imp 3699 89
imp 3700 89
imp 356 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
+ 567 112
s 3710
+ 3711 1
= 3712 3185
imp 3713 89
all 3714
imp 3715 89
+ 3190 3710
= 17 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 89
imp 3182 3725
imp 3726 89
imp 3727 89
imp 373 3728
imp 3729 89
imp 3730 89
imp 356 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3709 3739
imp 3682 3740
= 375 3580
imp 3742 89
all 3743
imp 3744 89
imp 3745 414
all 3746
all 3747
all 3748
* 725 5
s 3750
= 224 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 127
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 89
imp 3749 3765
imp 3766 89
imp 3767 89
imp 373 3768
imp 3769 89
imp 3770 89
imp 356 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 375 3581
imp 3780 89
all 3781
imp 3782 89
imp 3783 414
all 3784
all 3785
all 3786
* 1237 5
s 3788
= 419 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 112
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
imp 3802 89
imp 3787 3803
imp 3804 89
imp 3805 89
imp 373 3806
imp 3807 89
imp 3808 89
imp 356 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 1291 3593
imp 3818 89
all 3819
imp 3820 89
+ 3598 1289
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3590 3830
imp 3831 89
imp 3832 89
imp 373 3833
imp 3834 89
imp 3835 89
imp 356 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3817 3844
imp 3779 3845
all 3846
spec 1322 112 1608
spec 3847 17 3848
spec 3741 5 3849
mp 1456 3850 1608
mp 1483 3851 1608
mp 3550 3655 3852
intro 3853
intro 3854
intro 3855
gen 3856
gen 3857
gen 3858
gen 3859
mp 1531 3520 3860
intro 3861
+ 223 17
+ 3863 1
= 3864 135
imp 3865 89
all 3866
imp 3867 89
= 1418 3863
imp 3869 89
all 3870
imp 3871 89
+ 225 112
s 3873
+ 3874 1
+ 226 112
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
+ 3876 1
= 3881 5
imp 3882 89
all 3883
imp 3884 89
= 3875 5
imp 3886 89
all 3887
imp 3888 89
imp 3885 3889
imp 3880 3890
+ 567 127
s 3892
+ 3893 1
= 3894 17
imp 3895 89
all 3896
imp 3897 89
= 3894 5
imp 3899 89
all 3900
imp 3901 89
imp 108 3902
imp 3898 3903
all 3904
+ 246 5
s 135
spec 125 3907 1608
spec 3905 3906 3908
spec 3891 25 3909
= 3907 3906
= 1417 1
imp 3912 3889
spec 110 3907 1608
spec 3913 3906 3914
= 1 3863
s 128
= 224 3917
spec 11 112 1608
spec 3918 5 3919
refl 3906
law 3921
subst 3916 3906 3907 3920 3922
mp 3911 3915 3923
mp 3872 3910 3924
= 1429 127
imp 3926 89
all 3927
imp 3928 89
= 3881 3455
imp 3930 89
all 3931
imp 3932 89
imp 121 3933
imp 3929 3934
= 2829 225
imp 3936 89
all 3937
imp 3938 89
+ 568 17
+ 3940 1
= 3941 995
imp 3942 89
all 3943
imp 3944 89
imp 108 3945
imp 3939 3946
all 3947
= 3038 112
imp 3949 89
all 3950
imp 3951 89
+ 516 17
+ 3953 1
= 3954 135
imp 3955 89
all 3956
imp 3957 89
imp 108 3958
imp 3952 3959
all 3960
all 3961
spec 144 246 1608
spec 3962 17 3963
spec 3948 5 3964
spec 3935 1 3965
mp 1416 3966 1608
mp 108 3967 1608
mp 3868 3925 3968
intro 3969
intro 3970
gen 3971
gen 3972
gen 3973
gen 3974
mp 1428 3862 3975
intro 3976
imp 1411 1384
all 3978
imp 446 89
all 3980
imp 3981 89
ind 1411
spec 3980 0 1608
mp 1338 3984 1608
intro 3985
mp 3982 3983 3986
spec 1384 1 1608
intro 3988
gen 3989
mp 3979 3987 3990
mp 1412 3977 3991
intro 3992
imp 557 89
all 3994
imp 3995 89
imp 1384 3996
all 3997
imp 483 89
all 3999
imp 4000 89
ind 1384
spec 3999 51 1608
mp 815 4003 1608
intro 4004
mp 4001 4002 4005
imp 3092 89
all 4007
imp 4008 89
= 419 570
imp 4010 89
all 4011
imp 4012 89
+ 575 112
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 566 4022
imp 4023 89
imp 4024 89
imp 373 4025
imp 4026 89
imp 4027 89
imp 356 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
= 1248 1495
imp 4037 89
all 4038
imp 4039 89
+ 1500 1246
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 1492 4049
imp 4050 89
imp 4051 89
imp 373 4052
imp 4053 89
imp 4054 89
imp 356 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4036 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 791 4069
spec 1287 5 1608
spec 4070 1 4071
mp 1236 4072 1608
imp 1523 89
all 4074
imp 4075 89
spec 4074 13 1608
mp 1279 1608 1608
intro 4078
intro 4079
mp 1281 1608 4080
intro 4081
dne 4082
mp 1279 4077 4083
intro 4084
mp 4076 1608 4085
intro 4086
gen 4087
mp 1284 4073 4088
intro 4089
dne 4090
mp 4009 1608 4091
intro 4092
gen 4093
mp 1383 1608 4094
intro 4095
dne 4096
intro 4097
gen 4098
mp 3998 4006 4099
mp 1385 3993 4100
intro 4101
= 375 357
imp 4103 89
all 4104
imp 4105 89
imp 4106 414
all 4107
all 4108
all 4109
* 1339 5
s 4111
= 358 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 51
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
imp 4110 4126
imp 4127 89
imp 4128 89
imp 373 4129
imp 4130 89
imp 4131 89
imp 356 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
= 375 1339
imp 4141 89
all 4142
imp 4143 89
imp 4144 414
all 4145
all 4146
all 4147
+ 1339 1
* 1340 5
s 4150
= 4149 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 357
= 17 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
imp 4164 89
imp 4148 4165
imp 4166 89
imp 4167 89
imp 373 4168
imp 4169 89
imp 4170 89
imp 356 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
= 375 1340
imp 4180 89
all 4181
imp 4182 89
imp 4183 414
all 4184
all 4185
all 4186
+ 1340 1
* 1341 5
s 4189
= 4188 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 1339
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4187 4204
imp 4205 89
imp 4206 89
imp 373 4207
imp 4208 89
imp 4209 89
imp 356 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
= 419 4190
imp 4219 89
all 4220
imp 4221 89
+ 4195 112
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
imp 4230 89
imp 4187 4231
imp 4232 89
imp 4233 89
imp 373 4234
imp 4235 89
imp 4236 89
imp 356 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
+ 357 112
s 4246
+ 4247 1
= 4248 1353
imp 4249 89
all 4250
imp 4251 89
+ 1358 4246
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 1349 4261
imp 4262 89
imp 4263 89
imp 373 4264
imp 4265 89
imp 4266 89
imp 356 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4245 4275
imp 4179 4276
= 224 4151
imp 4278 89
all 4279
imp 4280 89
+ 4156 127
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 89
imp 4148 4290
imp 4291 89
imp 4292 89
imp 373 4293
imp 4294 89
imp 4295 89
imp 356 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
= 1291 1353
imp 4305 89
all 4306
imp 4307 89
+ 1358 1289
= 17 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
imp 4316 89
imp 1349 4317
imp 4318 89
imp 4319 89
imp 373 4320
imp 4321 89
imp 4322 89
imp 356 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4245 4331
imp 4304 4332
all 4333
spec 1322 1339 1608
spec 4334 357 4335
spec 4277 1339 4336
mp 4179 4337 1608
mp 4218 4338 1608
subst 1838 2720 1341 2738 4339
intro 4340
+ 51 357
= 4342 1
= 1 1339
subst 4344 1339 1904 2020 2017
= 4342 341
refl 4342
law 4347
subst 4346 357 1903 2015 4348
subst 4343 1904 1339 4345 4349
= 419 4151
imp 4351 89
all 4352
imp 4353 89
+ 4156 112
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4148 4363
imp 4364 89
imp 4365 89
imp 373 4366
imp 4367 89
imp 4368 89
imp 356 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
s 2155
+ 4378 1
= 4379 4190
imp 4380 89
all 4381
imp 4382 89
+ 4195 2155
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 89
imp 4187 4392
imp 4393 89
imp 4394 89
imp 373 4395
imp 4396 89
imp 4397 89
imp 356 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4377 4406
imp 4140 4407
= 224 4112
imp 4409 89
all 4410
imp 4411 89
+ 4117 127
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 4110 4421
imp 4422 89
imp 4423 89
imp 373 4424
imp 4425 89
imp 4426 89
imp 356 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 1291 4190
imp 4436 89
all 4437
imp 4438 89
+ 4195 1289
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 4187 4448
imp 4449 89
imp 4450 89
imp 373 4451
imp 4452 89
imp 4453 89
imp 356 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4377 4462
imp 4435 4463
all 4464
spec 1322 357 1608
spec 4465 51 4466
spec 4408 357 4467
mp 4140 4468 1608
mp 4179 4469 1608
subst 4245 4342 1339 4350 4470
mp 4218 4341 4471
intro 4472
= 1 357
refl 357
law 4475
subst 4474 357 1903 2015 4476
= 419 4112
imp 4478 89
all 4479
imp 4480 89
+ 4117 112
= 17 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
imp 4489 89
imp 4110 4490
imp 4491 89
imp 4492 89
imp 373 4493
imp 4494 89
imp 4495 89
imp 356 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
= 4379 4151
imp 4505 89
all 4506
imp 4507 89
+ 4156 2155
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 89
imp 4148 4517
imp 4518 89
imp 4519 89
imp 373 4520
imp 4521 89
imp 4522 89
imp 356 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4504 4531
imp 815 4532
= 224 360
imp 4534 89
all 4535
imp 4536 89
+ 365 127
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4545 89
imp 456 4546
imp 4547 89
imp 4548 89
imp 373 4549
imp 4550 89
imp 4551 89
imp 356 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
= 1291 4151
imp 4561 89
all 4562
imp 4563 89
+ 4156 1289
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4572 89
imp 4148 4573
imp 4574 89
imp 4575 89
imp 373 4576
imp 4577 89
imp 4578 89
imp 356 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4504 4587
imp 4560 4588
all 4589
spec 1322 51 1608
spec 4590 51 4591
spec 4533 51 4592
mp 815 4593 1608
mp 4140 4594 1608
subst 4377 1903 357 4477 4595
mp 4179 4473 4596
intro 4597
+ 0 51
spec 3 51 1608
+ 2842 1
= 4601 4112
imp 4602 89
all 4603
imp 4604 89
+ 4117 2841
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 4110 4614
imp 4615 89
imp 4616 89
imp 373 4617
imp 4618 89
imp 4619 89
imp 356 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 483 4628
imp 1338 4629
= 1291 4112
imp 4631 89
all 4632
imp 4633 89
+ 4117 1289
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4642 89
imp 4110 4643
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
imp 483 4657
imp 3502 4658
all 4659
spec 1322 0 1608
spec 4660 0 4661
spec 4630 51 4662
mp 1338 4663 1608
mp 815 4664 1608
subst 4504 4599 51 4600 4665
mp 4140 4598 4666
intro 4667
mp 815 4668 1608
mp 1381 4102 4669
intro 4670
= 1340 349
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 347 4676
imp 4677 89
= 1340 366
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 364 4683
imp 4684 89
= 1340 314
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 312 4690
imp 4691 89
= 1340 387
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 385 4697
imp 4698 89
= 1340 405
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 403 4704
imp 4705 89
imp 4699 4706
imp 4692 4707
imp 379 4708
all 4709
all 4710
all 4711
imp 4678 89
imp 4712 4713
imp 4714 89
imp 4715 89
imp 4685 4716
imp 4717 89
imp 4718 89
imp 4678 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
spec 1336 1340 1608
* 51 51
s 4726
= 341 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 0
= 1340 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
* 357 51
s 4741
= 358 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 51
= 1340 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
* 246 51
s 4756
= 169 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 17
= 1340 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
* 374 51
s 4771
= 7 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 5
= 1340 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
* 397 51
s 4786
= 396 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 18
= 1340 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
imp 4785 4800
imp 4770 4801
imp 379 4802
all 4803
all 4804
all 4805
imp 4740 89
imp 4806 4807
imp 4808 89
imp 4809 89
imp 4755 4810
imp 4811 89
imp 4812 89
imp 4740 4813
imp 4814 89
spec 4722 51 1608
= 1903 4727
spec 4729 51 1608
= 1 4727
= 4727 1
= 4727 193
spec 56 51 1608
refl 4727
law 4823
subst 4821 4726 51 4822 4824
subst 4820 357 1903 2015 4825
subst 4819 4727 1903 4826 4824
mp 4817 4818 4827
intro 4828
mp 4731 1608 4829
* 357 4727
+ 4831 0
= 1340 4832
spec 4735 357 1608
= 1 4832
= 4832 1
= 4832 2035
= 4831 1
* 1903 1903
= 4839 1
+ 1903 1903
spec 1919 1903 1926
* 51 1903
+ 4843 4843
= 4844 1
+ 1903 4843
= 4846 1917
= 4843 1
+ 4726 4726
= 4849 1
+ 51 4726
= 4851 341
refl 4851
law 4853
subst 4852 4726 51 4822 4854
+ 1 4726
= 4849 4856
refl 4849
law 4858
subst 4857 4726 51 4822 4859
subst 4850 4851 1903 4855 4860
* 51 341
+ 4726 55
= 4862 4863
* 51 8
+ 342 55
= 4865 4866
all 4867
spec 74 51 1608
spec 4868 51 4869
spec 4864 51 4870
subst 4848 4849 1903 4861 4871
refl 4846
law 4873
subst 4847 4843 1903 4872 4874
+ 1 4843
= 4844 4876
refl 4844
law 4878
subst 4877 4843 1903 4872 4879
subst 4845 4846 4841 4875 4880
* 1903 1
+ 55 55
= 4882 4883
* 1920 1
+ 55 59
= 4885 4886
all 4887
spec 80 51 1608
spec 4888 51 4889
spec 4884 1903 4890
subst 4840 4844 4841 4881 4891
subst 4840 4841 1905 4842 4892
* 1903 4727
= 4894 4882
refl 4894
law 4896
subst 4895 4727 1903 4826 4897
= 4831 4732
refl 4831
law 4900
subst 4899 357 1903 2015 4901
subst 4838 4894 4839 4898 4902
subst 4838 4839 1905 4893 4903
refl 4832
law 4905
subst 4837 4831 1905 4904 4906
subst 4836 1948 1905 1952 4907
subst 4835 4832 1905 4908 4906
subst 1963 1905 4832 4909 2025
mp 4833 4834 4910
intro 4911
mp 4737 4830 4912
intro 4913
mp 4740 1608 4914
+ 357 51
= 4916 4742
spec 4744 51 1608
= 4916 1
= 1 4742
= 4742 1
= 4742 193
= 4741 1
* 1903 51
= 4924 1
spec 4884 51 4890
subst 4925 4849 1903 4861 4926
= 4741 52
refl 4741
law 4929
subst 4928 357 1903 2015 4930
subst 4923 4924 1903 4927 4931
refl 4742
law 4933
subst 4922 4741 1903 4932 4934
subst 4921 1982 1914 1998 4935
subst 4921 1914 1904 1927 4936
subst 4920 4742 1904 4937 4934
+ 1 51
= 4916 4939
refl 4916
law 4941
subst 4940 357 1903 2015 4942
subst 4919 1914 1904 1927 4943
subst 4919 1904 4742 4938 4944
mp 4917 4918 4945
intro 4946
mp 4746 1608 4947
* 51 4742
+ 4949 51
= 1340 4950
spec 4750 51 1608
= 1 4950
= 4950 1
= 4950 4939
= 4949 1
* 51 1904
= 4957 1
+ 4726 4843
= 4959 1
+ 51 4843
= 4961 341
refl 4961
law 4963
subst 4962 4843 1903 4872 4964
= 4959 4876
refl 4959
law 4967
subst 4966 4726 51 4822 4968
subst 4960 4961 1904 4965 4969
spec 4864 1903 4870
subst 4958 4959 1904 4970 4971
= 4949 55
refl 4949
law 4974
subst 4973 4742 1904 4937 4975
subst 4956 4957 1904 4972 4976
refl 4950
law 4978
subst 4955 4949 1904 4977 4979
subst 4954 1910 1905 1936 4980
subst 4953 4950 1905 4981 4979
subst 1963 1905 4950 4982 2025
mp 4951 4952 4983
intro 4984
mp 4752 4948 4985
intro 4986
mp 4755 1608 4987
= 375 246
imp 4989 89
all 4990
imp 4991 89
spec 181 168 1608
= 2 246
imp 4994 89
all 4995
imp 4996 89
+ 526 1
= 4998 0
imp 4999 89
all 5000
imp 5001 89
= 4998 5
imp 5003 89
all 5004
imp 5005 89
imp 97 5006
imp 5002 5007
+ 734 1
= 5009 17
imp 5010 89
all 5011
imp 5012 89
= 5009 5
imp 5014 89
all 5015
imp 5016 89
imp 108 5017
imp 5013 5018
all 5019
s 168
spec 125 5021 1608
spec 5020 0 5022
spec 5008 168 5023
mp 379 5024 1608
spec 97 168 1608
mp 4997 5025 5026
mp 4992 4993 5027
intro 5028
dne 5029
intro 5030
intro 5031
intro 5032
gen 5033
gen 5034
gen 5035
mp 4806 1608 5036
mp 4740 5037 4914
intro 5038
mp 4809 4988 5039
intro 5040
mp 4812 4915 5041
intro 5042
mp 4815 4816 5043
intro 5044
mp 4724 4725 5045
intro 5046
mp 1338 4671 5047
intro 5048
= 419 3106
imp 5050 89
all 5051
imp 5052 89
+ 3111 112
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 89
imp 3104 5062
imp 5063 89
imp 5064 89
imp 373 5065
imp 5066 89
imp 5067 89
imp 356 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
= 1248 3185
imp 5077 89
all 5078
imp 5079 89
+ 3190 1246
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
imp 5088 89
imp 3182 5089
imp 5090 89
imp 5091 89
imp 373 5092
imp 5093 89
imp 5094 89
imp 356 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5076 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 638 5109
spec 1287 17 1608
spec 5110 1 5111
mp 791 5112 1608
+ 112 225
s 5114
+ 5115 1
= 5116 3185
imp 5117 89
all 5118
imp 5119 89
+ 3190 5114
= 17 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5120 5126
imp 5127 89
imp 5128 89
imp 3182 5129
imp 5130 89
imp 5131 89
imp 373 5132
imp 5133 89
imp 5134 89
imp 356 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
= 224 3106
imp 5144 89
all 5145
imp 5146 89
+ 3111 127
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
imp 5155 89
imp 3104 5156
imp 5157 89
imp 5158 89
imp 373 5159
imp 5160 89
imp 5161 89
imp 356 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5076 104
imp 5170 5171
= 419 3751
imp 5173 89
all 5174
imp 5175 89
+ 3756 112
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 89
imp 3749 5185
imp 5186 89
imp 5187 89
imp 373 5188
imp 5189 89
imp 5190 89
imp 356 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 104
imp 3779 5200
all 5201
spec 724 112 1608
spec 5202 1 5203
spec 5172 17 5204
mp 4036 1608 1608
intro 5206
intro 5207
mp 4065 1608 5208
intro 5209
dne 5210
mp 4036 5205 5211
mp 1456 5212 1608
mp 4063 1608 1608
intro 5214
intro 5215
mp 4065 1608 5216
intro 5217
dne 5218
subst 5143 1 17 5213 5219
mp 3550 1608 5220
intro 5221
gen 5222
mp 4068 5113 5223
intro 5224
dne 5225
intro 5226
intro 5227
gen 5228
gen 5229
gen 5230
mp 1323 5049 5231
intro 5232
= 5116 1495
imp 5234 89
all 5235
imp 5236 89
+ 1500 5114
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5237 5243
imp 5244 89
imp 5245 89
imp 1492 5246
imp 5247 89
imp 5248 89
imp 373 5249
imp 5250 89
imp 5251 89
imp 356 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 4036 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
+ 112 567
s 5267
+ 5268 1
= 5269 3185
imp 5270 89
all 5271
imp 5272 89
+ 3190 5267
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 3182 5282
imp 5283 89
imp 5284 89
imp 373 5285
imp 5286 89
imp 5287 89
imp 356 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5076 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
* 226 17
s 5303
= 7 5304
imp 5305 89
all 5306
imp 5307 89
* 1 5304
+ 5309 5
= 112 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 89
all 5318
= 225 285
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 283 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
all 5329
spec 513 5 1608
spec 5330 1 5331
spec 511 112 5332
+ 112 515
s 5334
+ 5335 1
= 5336 3593
imp 5337 89
all 5338
imp 5339 89
+ 3598 5334
= 17 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 89
imp 3590 5349
imp 5350 89
imp 5351 89
imp 373 5352
imp 5353 89
imp 5354 89
imp 356 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5199 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
spec 5367 1 1608
= 127 349
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 347 5375
imp 5376 89
= 127 366
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 364 5382
imp 5383 89
= 515 314
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 312 5389
imp 5390 89
= 515 387
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 385 5396
imp 5397 89
= 515 405
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 403 5403
imp 5404 89
imp 5398 5405
imp 5391 5406
imp 562 5407
all 5408
all 5409
all 5410
= 169 570
imp 5412 89
all 5413
imp 5414 89
+ 575 17
= 127 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 5411 5424
imp 5425 89
imp 5426 89
imp 5384 5427
imp 5428 89
imp 5429 89
imp 5377 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
spec 5074 17 1608
* 51 17
s 5437
= 341 5438
imp 5439 89
all 5440
imp 5441 89
* 1 5438
+ 5443 0
= 112 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
* 357 17
s 5452
= 358 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 51
= 112 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
= 169 919
imp 5467 89
all 5468
imp 5469 89
* 1 919
+ 5471 17
= 567 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
* 374 225
s 5480
= 7 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 5
= 567 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
* 397 225
s 5495
= 396 5496
imp 5497 89
all 5498
imp 5499 89
* 1 5496
+ 5501 18
= 567 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
imp 5494 5509
imp 5479 5510
imp 659 5511
all 5512
all 5513
all 5514
imp 5515 5318
imp 5516 89
imp 5517 89
imp 5466 5518
imp 5519 89
imp 5520 89
imp 5451 5521
imp 5522 89
spec 5433 5 1608
mp 5451 1608 1608
mp 5466 1608 1608
= 4998 599
imp 5527 89
all 5528
imp 5529 89
* 223 567
s 5531
= 419 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 112
= 515 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
* 526 567
s 5546
= 7 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5
= 515 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
+ 3907 1
* 527 567
s 5562
= 5561 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 135
= 515 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
imp 5560 5576
imp 5545 5577
imp 5530 5578
= 5009 3135
imp 5580 89
all 5581
imp 5582 89
* 226 515
s 5584
= 169 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 17
= 655 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
* 734 515
s 5599
= 7 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 5
= 655 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
* 1249 515
s 5614
= 396 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 18
= 655 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
imp 5613 5628
imp 5598 5629
imp 5583 5630
all 5631
* 246 655
s 5633
= 169 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 17
= 558 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
* 374 655
s 5648
= 7 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 5
= 558 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
* 397 655
s 5663
= 396 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 18
= 558 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
imp 5662 5677
imp 5647 5678
imp 3783 5679
all 5680
all 5681
spec 5682 17 1608
spec 5632 5 5683
spec 5579 1 5684
+ 655 1
= 5686 725
imp 5687 89
all 5688
imp 5689 89
= 4998 558
imp 5691 89
all 5692
imp 5693 89
+ 558 1
= 5695 5
imp 5696 89
all 5697
imp 5698 89
imp 5699 5006
imp 5694 5700
spec 5020 515 5022
spec 5701 516 5702
mp 659 5703 1608
spec 102 515 1608
mp 5690 5704 5705
mp 729 5685 5706
mp 5479 5707 1608
mp 5494 5708 1608
intro 5709
intro 5710
intro 5711
gen 5712
gen 5713
gen 5714
mp 5515 1608 5715
mp 5317 5716 1608
intro 5717
mp 5517 5526 5718
intro 5719
mp 5520 5525 5720
intro 5721
mp 5523 5524 5722
intro 5723
mp 5435 5436 5724
intro 5725
mp 5076 1608 5726
= 169 1484
imp 5728 89
all 5729
imp 5730 89
imp 1046 292
imp 5731 5732
all 5733
all 5734
imp 5735 89
imp 5281 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
= 169 3174
imp 5744 89
all 5745
imp 5746 89
imp 5747 1142
all 5748
all 5749
imp 5750 89
imp 3633 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 1173 292
imp 1126 5760
all 5761
all 5762
imp 5763 89
imp 1122 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
all 5772
= 2604 1134
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 1132 5778
imp 5779 89
imp 5780 292
imp 1126 5781
all 5782
all 5783
imp 5784 89
imp 1122 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
all 5793
all 5794
spec 1157 17 1608
spec 5795 5 5796
spec 5773 526 5797
spec 5759 2191 5798
+ 127 515
s 5800
+ 5801 1
= 5802 3593
imp 5803 89
all 5804
imp 5805 89
+ 3598 5800
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 5814 89
imp 3590 5815
imp 5816 89
imp 5817 89
imp 373 5818
imp 5819 89
imp 5820 89
imp 356 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
v n12
s 5830
s 5831
= 375 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 414
all 5837
all 5838
all 5839
+ 225 655
s 5841
+ 5842 1
s 1484
* 5844 5
s 5845
= 5843 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 5841
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
imp 5859 89
imp 5840 5860
imp 5861 89
imp 5862 89
imp 373 5863
imp 5864 89
imp 5865 89
imp 356 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
= 112 349
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 347 5879
imp 5880 89
= 112 366
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 364 5886
imp 5887 89
= 567 314
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 312 5893
imp 5894 89
= 567 387
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 385 5900
imp 5901 89
= 567 405
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 403 5907
imp 5908 89
imp 5902 5909
imp 5895 5910
imp 3586 5911
all 5912
all 5913
all 5914
= 112 5807
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5806 5920
imp 5921 89
imp 5922 89
imp 5915 5923
imp 5924 89
imp 5925 89
imp 5888 5926
imp 5927 89
imp 5928 89
imp 5881 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
spec 5872 5 1608
spec 5932 1 1608
* 51 127
s 5937
= 341 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 0
= 225 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
= 341 517
imp 5952 89
all 5953
imp 5954 89
= 341 1237
imp 5956 89
all 5957
imp 5958 89
* 51 225
s 5960
= 7 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 5
= 567 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
= 7 5438
imp 5975 89
all 5976
imp 5977 89
+ 5443 5
= 112 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
imp 5974 5986
imp 5959 5987
spec 5734 0 1608
spec 5988 0 5989
spec 490 568 1608
mp 5955 5990 5991
mp 5951 5992 1608
mp 356 1608 5993
* 357 127
s 5995
= 358 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 51
= 225 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
= 358 517
imp 6010 89
all 6011
imp 6012 89
= 358 1237
imp 6014 89
all 6015
imp 6016 89
* 357 225
s 6018
= 7 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 5
= 567 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
= 7 5453
imp 6033 89
all 6034
imp 6035 89
+ 5458 5
= 112 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
imp 6032 6044
imp 6017 6045
spec 5734 51 1608
spec 6046 51 6047
= 341 516
imp 6049 89
all 6050
imp 6051 89
imp 823 2966
spec 175 51 1608
spec 6053 568 6054
spec 490 567 1608
mp 6052 6055 6056
mp 6013 6048 6057
mp 6009 6058 1608
mp 373 1608 6059
= 17 558
imp 6061 89
* 397 515
s 6063
= 396 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 18
= 655 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
+ 397 1
= 6078 3174
imp 6079 89
all 6080
imp 6081 89
+ 527 1
= 6083 3582
imp 6084 89
all 6085
imp 6086 89
* 527 655
s 6088
= 7 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 5
= 558 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
* 527 225
s 6103
= 7 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 5
= 567 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6102 6117
imp 6087 6118
= 169 5832
imp 6120 89
all 6121
imp 6122 89
* 168 558
s 6124
= 7 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 5
= 2604 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
imp 6138 1046
imp 6123 6139
all 6140
spec 6141 5021 1608
spec 6119 8 6142
= 6083 6
imp 6144 89
all 6145
imp 6146 89
imp 5006 6147
spec 175 5021 1608
spec 6148 599 6149
mp 3139 6150 1608
mp 6082 6143 6151
* 374 515
s 6153
= 7 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 5
= 655 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
* 246 515
s 6168
= 169 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 17
= 655 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
= 4998 3581
imp 6183 89
all 6184
imp 6185 89
* 223 655
s 6187
= 419 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 112
= 558 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
* 526 655
s 6202
= 7 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 5
= 558 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
= 5561 6089
imp 6217 89
all 6218
imp 6219 89
+ 6094 135
= 558 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6216 6228
imp 6201 6229
imp 6186 6230
= 5009 5831
imp 6232 89
all 6233
imp 6234 89
* 226 558
s 6236
= 169 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 17
= 2604 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
* 734 558
s 6251
= 7 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 5
= 2604 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
* 1249 558
s 6266
= 396 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 18
= 2604 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
imp 6265 6280
imp 6250 6281
imp 6235 6282
all 6283
v n13
s 6285
= 375 6286
imp 6287 89
all 6288
imp 6289 89
* 246 2604
s 6291
= 169 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 17
= 3580 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
* 374 2604
s 6306
= 7 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 5
= 3580 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
* 397 2604
s 6321
= 396 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 18
= 3580 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6320 6335
imp 6305 6336
imp 6290 6337
all 6338
all 6339
spec 6340 17 1608
spec 6284 5 6341
spec 6231 1 6342
mp 3139 6343 1608
= 419 3174
imp 6345 89
all 6346
imp 6347 89
all 6141
s 6286
= 169 6350
imp 6351 89
all 6352
imp 6353 89
* 168 2604
s 6355
= 7 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 5
= 3580 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
imp 6369 1141
imp 6354 6370
all 6371
all 6372
= 224 3582
imp 6374 89
all 6375
imp 6376 89
* 223 225
s 6378
= 7 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 5
= 567 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
= 7 6188
imp 6393 89
all 6394
imp 6395 89
+ 6193 5
= 558 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
imp 6392 6404
imp 6377 6405
imp 6373 6406
v n14
s 6408
s 6409
= 169 6410
imp 6411 89
all 6412
imp 6413 89
* 168 3580
s 6415
= 7 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 5
= 5830 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
imp 6429 1173
imp 6414 6430
all 6431
all 6432
imp 1046 6138
imp 6123 6434
imp 6433 6435
all 6436
* 168 5830
s 6438
= 7 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 5
= 6285 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
imp 6452 6138
imp 1031 6453
all 6454
all 6455
imp 1141 6369
imp 1181 6457
imp 6456 6458
all 6459
all 6460
* 168 6285
s 6462
= 7 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 5
= 6408 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
= 3580 1039
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 1037 6481
imp 6482 89
imp 6476 6483
imp 1031 6484
all 6485
all 6486
= 558 1087
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 1085 6492
imp 6493 89
imp 6494 6429
imp 1181 6495
imp 6487 6496
all 6497
all 6498
all 6499
* 168 6408
s 6501
= 7 6502
imp 6503 89
all 6504
imp 6505 89
v n15
* 1 6502
+ 6508 5
= 6507 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6506 6514
imp 6515 89
imp 6516 1046
imp 1031 6517
all 6518
all 6519
imp 1188 6452
imp 1181 6521
imp 6520 6522
all 6523
all 6524
all 6525
all 6526
v n16
= 6528 1166
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 1164 6533
imp 6534 89
imp 6535 1046
imp 1031 6536
all 6537
all 6538
= 6408 1039
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 1037 6544
imp 6545 89
imp 1188 6546
imp 1181 6547
imp 6539 6548
all 6549
all 6550
all 6551
all 6552
all 6553
spec 1197 515 1608
spec 6554 567 6555
spec 6527 127 6556
spec 6500 112 6557
spec 6461 1484 6558
spec 6437 17 6559
spec 6407 5 6560
mp 6349 6561 1608
= 419 374
imp 6563 89
all 6564
imp 6565 89
= 224 526
imp 6567 89
all 6568
imp 6569 89
= 224 5
imp 6571 89
all 6572
imp 6573 89
imp 5006 6574
imp 6570 6575
= 1429 17
imp 6577 89
all 6578
imp 6579 89
imp 108 2826
imp 6580 6581
all 6582
spec 125 168 1608
spec 6583 5021 6584
spec 6576 1484 6585
spec 102 168 1608
mp 6566 6586 6587
mp 3178 6588 1608
mp 6348 6562 6589
mp 321 6590 1608
mp 6182 6344 6591
= 4998 3582
imp 6593 89
all 6594
imp 6595 89
* 526 225
s 6597
= 7 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 5
= 567 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
imp 6611 6216
imp 6596 6612
imp 6373 6613
spec 6437 168 6559
spec 6614 1 6615
mp 6349 6616 1608
mp 3178 6617 1608
mp 394 6618 1608
mp 6167 6592 6619
mp 6077 6152 6620
intro 6621
= 419 2604
imp 6623 89
all 6624
imp 6625 89
= 4998 6
imp 6627 89
all 6628
imp 6629 89
imp 6574 6630
spec 175 168 1608
spec 6631 558 6632
= 113 2604
imp 6634 89
all 6635
imp 6636 89
= 112 1
imp 6638 89
imp 6639 6574
imp 1079 6640
spec 210 17 1608
spec 6641 558 6642
= 419 3135
imp 6644 89
all 6645
imp 6646 89
= 224 6
imp 6648 89
all 6649
imp 6650 89
imp 6651 1079
spec 846 17 1608
spec 6652 558 6653
imp 6630 6574
spec 846 168 1608
spec 6655 599 6656
mp 3178 6657 1608
mp 6647 6654 6658
mp 6637 6643 6659
mp 6062 6660 1608
mp 6626 6633 6661
mp 3139 6622 6662
mp 412 1608 6663
intro 6664
+ 112 17
s 6666
+ 6667 1
s 3280
* 6669 225
s 6670
= 6668 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 6666
= 567 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
subst 2983 17 558 1608 3288
+ 5 17
s 6686
+ 6687 1
s 3582
* 6689 225
s 6690
= 6688 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 6686
= 567 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
* 3135 127
s 6705
= 169 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 17
= 225 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
= 2829 6706
imp 6720 89
all 6721
imp 6722 89
+ 6711 567
= 225 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
* 3581 225
s 6732
= 3038 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 515
= 567 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
= 7 6733
imp 6747 89
all 6748
imp 6749 89
+ 6738 5
= 567 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
= 567 1
imp 6758 6759
imp 6746 6760
* 5831 567
s 6762
= 169 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 17
= 515 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
= 7 6763
imp 6777 89
all 6778
imp 6779 89
+ 6768 5
= 515 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 104
imp 6776 6789
all 6790
= 7 6169
imp 6792 89
all 6793
imp 6794 89
+ 6174 5
= 655 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6795 6801
imp 6802 89
imp 6803 104
imp 6182 6804
all 6805
all 6806
= 558 314
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 312 6812
imp 6813 89
= 558 326
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 325 6819
imp 6820 89
imp 6821 104
imp 6814 6822
all 6823
all 6824
all 6825
spec 339 127 1608
spec 6826 112 6827
spec 6807 558 6828
spec 6791 225 6829
spec 6761 5 6830
* 3135 515
s 6832
= 2829 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 567
= 655 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
+ 3135 1
= 6847 3174
imp 6848 89
all 6849
imp 6850 89
+ 3581 1
= 6852 3582
imp 6853 89
all 6854
imp 6855 89
* 3581 655
s 6857
= 7 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 5
= 558 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 6758
imp 6856 6872
spec 6141 558 1608
spec 6873 225 6874
= 6847 3135
imp 6876 89
all 6877
imp 6878 89
= 6852 3581
imp 6880 89
all 6881
imp 6882 89
= 6852 5
imp 6884 89
all 6885
imp 6886 89
imp 6887 6887
imp 6883 6888
+ 5831 1
= 6890 17
imp 6891 89
all 6892
imp 6893 89
= 6890 5
imp 6895 89
all 6896
imp 6897 89
imp 108 6898
imp 6894 6899
all 6900
spec 125 599 1608
spec 6901 599 6902
spec 6889 1484 6903
spec 92 599 1608
mp 6879 6904 6905
spec 102 599 1608
mp 6851 6906 6907
mp 6851 6875 6908
mp 6846 6909 1608
mp 6731 6831 6910
* 6 225
s 6912
= 419 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 112
= 567 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
subst 6926 17 558 1608 1608
mp 6719 6911 6927
+ 515 5
s 6929
+ 6930 1
= 6931 6691
imp 6932 89
all 6933
imp 6934 89
+ 6696 6929
= 567 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
* 3174 127
s 6944
= 7 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 5
= 225 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
+ 599 1
= 6959 6945
imp 6960 89
all 6961
imp 6962 89
+ 6950 558
= 225 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
* 3582 225
s 6972
= 6847 6973
imp 6974 89
all 6975
imp 6976 89
* 1 6973
+ 6978 2604
= 567 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
= 7 6973
imp 6987 89
all 6988
imp 6989 89
+ 6978 5
= 567 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
= 558 1
imp 6998 6999
imp 6986 7000
* 5832 567
s 7002
= 169 7003
imp 7004 89
all 7005
imp 7006 89
* 1 7003
+ 7008 17
= 515 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7007 7014
imp 7015 89
= 7 7003
imp 7017 89
all 7018
imp 7019 89
+ 7008 5
= 515 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7020 7026
imp 7027 89
imp 7028 104
imp 7016 7029
all 7030
spec 6807 599 6828
spec 7031 655 7032
spec 7001 1 7033
* 3174 515
s 7035
= 6959 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 558
= 655 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
+ 3174 1
= 7050 3174
imp 7051 89
all 7052
imp 7053 89
+ 3582 1
= 7055 3582
imp 7056 89
all 7057
imp 7058 89
* 3582 655
s 7060
= 7 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 5
= 558 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
imp 7074 6998
imp 7059 7075
spec 6141 599 1608
spec 7076 655 7077
spec 92 1484 1608
mp 7054 7078 7079
mp 7049 7080 1608
mp 6971 7034 7081
* 3280 225
s 7083
= 169 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 17
= 567 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
subst 7097 17 558 1608 1608
mp 6958 7082 7098
subst 6943 655 1 7099 1608
subst 6704 225 5 6928 7100
subst 6684 558 17 6685 7101
mp 412 1608 7102
intro 7103
mp 6062 6665 7104
intro 7105
dne 7106
intro 7107
intro 7108
intro 7109
gen 7110
gen 7111
gen 7112
mp 3182 1608 7113
mp 5281 7114 1608
intro 7115
mp 5284 6060 7116
intro 7117
mp 5287 5994 7118
intro 7119
mp 5290 5936 7120
intro 7121
mp 5934 5935 7122
intro 7123
intro 7124
mp 5735 1608 1608
intro 7126
intro 7127
mp 5737 1608 7128
intro 7129
dne 7130
mp 5735 7125 7131
intro 7132
mp 5281 1608 1608
intro 7134
intro 7135
mp 5737 1608 7136
intro 7137
dne 7138
mp 5281 7133 7139
intro 7140
mp 5738 7141 1608
mp 5874 1608 7142
intro 7143
gen 7144
mp 5740 1608 7145
intro 7146
dne 7147
mp 5829 1608 7148
intro 7149
gen 7150
mp 5743 5799 7151
intro 7152
dne 7153
mp 5296 5727 7154
intro 7155
mp 5299 5370 7156
intro 7157
mp 5369 1608 7158
intro 7159
gen 7160
mp 5319 5333 7161
intro 7162
dne 7163
intro 7164
mp 1221 1608 1608
intro 7166
intro 7167
mp 1223 1608 7168
intro 7169
dne 7170
mp 1221 7165 7171
intro 7172
mp 1206 1608 1608
intro 7174
intro 7175
mp 1223 1608 7176
intro 7177
dne 7178
mp 1206 7173 7179
intro 7180
mp 1224 1608 1608
intro 7182
intro 7183
mp 1226 1608 7184
intro 7185
dne 7186
mp 1224 7181 7187
intro 7188
mp 373 1608 1608
intro 7190
intro 7191
mp 1226 1608 7192
intro 7193
dne 7194
mp 373 7189 7195
intro 7196
mp 1227 1608 1608
intro 7198
intro 7199
mp 1229 1608 7200
intro 7201
dne 7202
mp 1227 7197 7203
intro 7204
mp 356 1608 1608
intro 7206
intro 7207
mp 1229 1608 7208
intro 7209
dne 7210
mp 356 7205 7211
intro 7212
mp 1230 7213 1608
mp 5302 1608 7214
intro 7215
gen 7216
mp 1232 1608 7217
intro 7218
dne 7219
mp 5266 1608 7220
intro 7221
gen 7222
mp 1235 1608 7223
intro 7224
dne 7225
intro 7226
gen 7227
gen 7228
mp 1288 5233 7229
intro 7230
imp 6803 89
all 7232
imp 1173 89
all 7234
imp 7235 89
= 2604 285
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 283 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
all 7246
spec 513 567 1608
spec 7247 225 7248
spec 7236 5 7249
= 7 919
imp 7251 89
all 7252
imp 7253 89
+ 5471 5
= 567 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
= 169 5532
imp 7263 89
all 7264
imp 7265 89
+ 5537 17
= 515 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
= 7 5532
imp 7275 89
all 7276
imp 7277 89
+ 5537 5
= 515 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 104
imp 7274 7287
= 7 5585
imp 7289 89
all 7290
imp 7291 89
+ 5590 5
= 655 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 104
imp 5598 7301
all 7302
= 7 5634
imp 7304 89
all 7305
imp 7306 89
+ 5639 5
= 558 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 104
imp 5647 7316
all 7317
all 7318
= 2604 314
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 312 7324
imp 7325 89
= 2604 326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 325 7331
imp 7332 89
imp 7333 104
imp 7326 7334
all 7335
all 7336
all 7337
spec 339 225 1608
spec 7338 127 7339
spec 7319 17 7340
spec 7303 1 7341
spec 7288 5 7342
= 419 127
imp 7344 89
all 7345
imp 7346 89
= 224 225
imp 7348 89
all 7349
imp 7350 89
imp 6404 7286
imp 7351 7352
imp 6138 1141
imp 1126 7354
all 7355
spec 7356 17 1608
spec 7353 1 7357
mp 7347 7358 1608
mp 6803 7359 1608
mp 7262 7343 7360
mp 5479 7361 1608
subst 6404 1 5 7362 1608
mp 6182 1608 7363
intro 7364
gen 7365
mp 7233 7250 7366
intro 7367
dne 7368
intro 7369
intro 7370
intro 7371
gen 7372
gen 7373
gen 7374
gen 7375
gen 7376
gen 7377
gen 7378
mp 1198 7231 7379
intro 7380
imp 903 862
imp 823 7382
all 7383
+ 225 17
+ 7385 1
= 7386 5
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 89
imp 823 7394
imp 7395 89
imp 7396 89
all 7397
+ 3710 1
= 7399 5
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 865 7404
imp 7405 89
imp 7406 89
imp 823 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
spec 875 113 1608
spec 7412 5 7413
= 169 515
imp 7415 89
all 7416
imp 7417 89
imp 7418 5760
all 7419
all 7420
imp 7421 89
imp 678 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 1141 1094
imp 1126 7431
all 7432
all 7433
imp 7434 89
all 7435
= 8 225
imp 7437 89
all 7438
imp 7439 89
imp 7440 862
imp 823 7441
all 7442
+ 567 1
= 7444 5
imp 7445 89
all 7446
imp 7447 89
imp 1173 1094
imp 7418 7449
all 7450
all 7451
imp 7452 89
all 7453
imp 7454 89
imp 7448 7455
imp 7443 7456
imp 823 7457
+ 515 1
= 7459 5
imp 7460 89
all 7461
imp 7462 89
imp 6138 1094
imp 1031 7464
all 7465
all 7466
imp 7467 89
all 7468
imp 7469 89
imp 7463 7470
imp 865 7471
imp 823 7472
all 7473
= 5686 5
imp 7475 89
all 7476
imp 7477 89
imp 6483 1094
imp 1031 7479
all 7480
all 7481
imp 7482 89
all 7483
imp 7484 89
imp 7478 7485
imp 865 7486
imp 823 7487
all 7488
all 7489
spec 1107 127 1608
spec 7490 112 7491
spec 7474 17 7492
spec 7458 1 7493
mp 823 7494 1608
mp 7384 7495 1608
= 2929 7385
imp 7497 89
all 7498
imp 7499 89
= 7444 3710
imp 7501 89
all 7502
imp 7503 89
imp 7403 7448
imp 7504 7505
= 7459 17
imp 7507 89
all 7508
imp 7509 89
imp 108 7463
imp 7510 7511
all 7512
spec 125 127 1608
spec 7513 3455 7514
spec 7506 1 7515
= 3455 3455
spec 7498 5 1608
refl 3455
law 7519
mp 7517 7518 7520
intro 7521
mp 7500 7516 7522
mp 7390 7523 1608
mp 2933 7496 7524
= 169 655
imp 7526 89
all 7527
imp 7528 89
imp 6138 292
imp 7529 7530
all 7531
all 7532
imp 7533 89
imp 1441 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
* 226 112
s 7543
= 224 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 127
= 5 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
= 7 916
imp 7558 89
all 7559
imp 7560 89
* 1 916
+ 7562 5
= 127 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7561 7568
imp 7569 89
= 112 7563
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7561 7575
imp 7576 89
imp 7570 7577
imp 7418 7578
all 7579
all 7580
imp 7581 89
imp 7557 7582
imp 7583 89
imp 7584 89
all 7585
imp 7440 951
imp 823 7587
all 7588
= 8 567
imp 7590 89
all 7591
imp 7592 89
imp 7593 1017
imp 823 7594
all 7595
* 568 127
s 7597
= 169 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 17
= 5 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
= 225 1039
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 1037 7616
imp 7617 89
imp 7618 1053
imp 7529 7619
all 7620
all 7621
imp 7622 89
imp 7611 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 858 7628
imp 7596 7629
imp 1013 7630
imp 858 907
imp 823 7632
all 7633
= 5 5472
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 5470 7639
imp 7640 89
= 567 1134
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 1132 7646
imp 7647 89
= 112 1134
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 1132 7653
imp 7654 89
imp 7648 7655
imp 1031 7656
all 7657
all 7658
imp 7659 89
imp 7641 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 903 7665
imp 7634 7666
imp 899 7667
all 7668
spec 1069 1 1608
spec 1068 5 7670
spec 7669 112 7671
spec 7631 17 7672
mp 819 7673 1608
mp 7589 7674 1608
= 7399 17
imp 7676 89
all 7677
imp 7678 89
= 113 3710
imp 7680 89
all 7681
imp 7682 89
+ 515 127
= 128 7684
imp 7685 89
all 7686
imp 7687 89
+ 7684 1
= 7689 5
imp 7690 89
all 7691
imp 7692 89
imp 7693 1079
imp 7688 7694
= 2929 17
imp 7696 89
all 7697
imp 7698 89
imp 108 2933
imp 7699 7700
all 7701
spec 125 17 1608
spec 7702 7385 7703
spec 7695 5 7704
= 2896 7385
spec 7681 225 1608
spec 2192 225 2193
mp 7706 7707 7708
intro 7709
mp 7683 7705 7710
mp 7679 7711 1608
mp 117 7675 7712
= 169 558
imp 7714 89
all 7715
imp 7716 89
imp 6369 292
imp 7717 7718
all 7719
all 7720
imp 7721 89
imp 3667 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
spec 7728 1 1608
imp 1173 7577
imp 7418 7732
all 7733
all 7734
imp 7735 89
imp 7557 7736
imp 7737 89
spec 7537 17 1608
mp 7557 1608 1608
= 419 655
imp 7741 89
all 7742
imp 7743 89
* 246 567
s 7745
= 7 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 5
= 225 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
= 127 7752
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7750 7764
imp 7765 89
imp 7759 7766
imp 7744 7767
= 225 1134
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 1132 7773
imp 7774 89
imp 7648 7775
imp 7717 7776
all 7777
spec 7778 5 1608
spec 7768 1 7779
mp 7418 7780 1608
* 246 558
s 7782
= 7 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 5
= 2604 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
imp 7796 7759
imp 7744 7797
imp 6369 7648
imp 7717 7799
all 7800
spec 7801 5 1608
spec 7798 1 7802
mp 7418 7803 1608
mp 1173 7804 1608
mp 7570 7781 7805
intro 7806
intro 7807
gen 7808
gen 7809
mp 7735 7740 7810
intro 7811
mp 7738 7739 7812
intro 7813
mp 7539 7731 7814
intro 7815
intro 7816
mp 7581 1608 1608
intro 7818
intro 7819
mp 7583 1608 7820
intro 7821
dne 7822
mp 7581 7817 7823
intro 7824
intro 7740
intro 7826
mp 7583 1608 7827
intro 7828
dne 7829
mp 7557 7825 7830
intro 7831
mp 7584 7832 1608
mp 7730 1608 7833
intro 7834
gen 7835
mp 7586 7713 7836
intro 7837
dne 7838
mp 7542 1608 7839
intro 7840
gen 7841
mp 7436 7525 7842
intro 7843
dne 7844
intro 7845
mp 7390 1608 1608
intro 7847
intro 7848
mp 7392 1608 7849
intro 7850
dne 7851
mp 7390 7846 7852
intro 7853
mp 7384 1608 1608
intro 7855
intro 7856
mp 7392 1608 7857
intro 7858
dne 7859
mp 7384 7854 7860
intro 7861
mp 7393 1608 1608
intro 7863
intro 7864
mp 7395 1608 7865
intro 7866
dne 7867
mp 7393 7862 7868
intro 7869
mp 823 1608 1608
intro 7871
intro 7872
mp 7395 1608 7873
intro 7874
dne 7875
mp 823 7870 7876
intro 7877
mp 7396 7878 1608
mp 7430 1608 7879
intro 7880
gen 7881
mp 7398 7414 7882
intro 7883
dne 7884
gen 7885
gen 7886
gen 7887
gen 7888
mp 1158 7381 7889
intro 7890
= 169 127
imp 7892 89
all 7893
imp 7894 89
imp 1141 7577
imp 7895 7896
all 7897
all 7898
imp 7899 89
all 7900
imp 7901 89
imp 858 7902
all 7903
spec 7903 5 1608
spec 92 5 1608
mp 2386 7905 7906
intro 7907
= 169 223
imp 7909 89
all 7910
imp 7911 89
imp 7912 7896
all 7913
all 7914
imp 7915 89
all 7916
imp 7917 89
imp 958 7918
imp 7903 7919
all 7920
= 2 17
imp 7922 89
all 7923
imp 7924 89
= 169 0
imp 7926 89
all 7927
imp 7928 89
imp 7929 1095
all 7930
all 7931
imp 7932 89
all 7933
imp 7934 89
imp 7925 7935
ind 7903
= 567 7563
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7561 7942
imp 7943 89
= 0 285
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 283 7949
imp 7950 89
imp 7944 7951
imp 7929 7952
all 7953
all 7954
spec 7933 0 1608
= 169 17
imp 7957 89
all 7958
imp 7959 89
spec 181 5 1608
= 419 0
imp 7962 89
all 7963
imp 7964 89
= 419 5
imp 7966 89
all 7967
imp 7968 89
imp 97 7969
imp 7965 7970
= 224 17
imp 7972 89
all 7973
imp 7974 89
imp 108 6574
imp 7975 7976
all 7977
spec 125 6 1608
spec 7978 0 7979
spec 7971 5 7980
mp 7929 7981 1608
spec 97 5 1608
mp 7925 7982 7983
mp 7960 7961 7984
intro 7985
dne 7986
intro 7987
intro 7988
gen 7989
gen 7990
mp 7955 7956 7991
intro 7992
intro 7993
mp 7936 7937 7994
mp 858 1608 1608
= 169 226
imp 7997 89
all 7998
imp 7999 89
imp 1173 1053
imp 8000 8001
all 8002
all 8003
imp 8004 89
all 8005
imp 8006 89
= 515 7752
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 7750 8012
imp 8013 89
imp 8014 89
all 8015
imp 1141 89
all 8017
imp 8018 89
= 558 285
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 283 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
all 8029
spec 513 225 1608
spec 8030 127 8031
spec 8019 5 8032
= 169 568
imp 8034 89
all 8035
imp 8036 89
imp 6138 7655
imp 8037 8038
all 8039
all 8040
imp 8041 89
all 8042
imp 8043 89
= 169 6379
imp 8045 89
all 8046
imp 8047 89
+ 6384 17
= 5 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 7775 7655
imp 1126 8057
all 8058
all 8059
imp 8060 89
imp 8056 8061
imp 8062 89
imp 8063 89
all 8064
= 341 225
imp 8066 89
all 8067
imp 8068 89
= 59 567
imp 8070 89
all 8071
imp 8072 89
imp 7440 8073
imp 823 8074
all 8075
* 226 567
s 8077
= 169 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 17
= 5 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
= 567 1166
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 1164 8096
imp 8097 89
= 112 1166
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 1164 8103
imp 8104 89
imp 8098 8105
imp 7418 8106
all 8107
all 8108
imp 8109 89
imp 8091 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 7440 8115
imp 8076 8116
imp 8069 8117
= 341 567
imp 8119 89
all 8120
imp 8121 89
= 59 515
imp 8123 89
all 8124
imp 8125 89
imp 858 8126
imp 823 8127
all 8128
= 5 6175
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 6173 8134
imp 8135 89
= 515 6131
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 6129 8141
imp 8142 89
= 112 6131
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 6129 8148
imp 8149 89
imp 8143 8150
imp 1031 8151
all 8152
all 8153
imp 8154 89
imp 8136 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 7593 8160
imp 8129 8161
imp 8122 8162
all 8163
= 655 1039
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 1037 8169
imp 8170 89
imp 8171 1053
imp 1031 8172
all 8173
all 8174
imp 8175 89
imp 1027 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 858 8181
imp 1020 8182
imp 1013 8183
all 8184
all 8185
spec 1069 5 1608
spec 8186 112 8187
spec 8164 17 8188
spec 8118 1 8189
mp 899 8190 1608
= 8 515
imp 8192 89
all 8193
imp 8194 89
imp 8195 8073
imp 823 8196
spec 8197 1 1608
mp 823 8198 1608
= 128 567
imp 8200 89
all 8201
imp 8202 89
= 25 225
imp 8204 89
all 8205
imp 8206 89
imp 2933 108
imp 8207 8208
spec 125 1 1608
spec 124 112 8210
spec 8209 225 8211
mp 903 8212 1608
mp 8203 8213 1608
mp 7593 8199 8214
intro 8215
intro 8216
gen 8217
mp 910 8191 8218
= 7459 127
imp 8220 89
all 8221
imp 8222 89
= 25 655
imp 8224 89
all 8225
imp 8226 89
imp 7478 108
imp 8227 8228
spec 124 567 8210
spec 8229 112 8230
* 223 515
s 8232
= 7 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 5
= 655 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
= 8 655
imp 8247 89
all 8248
imp 8249 89
imp 8246 8250
= 8 558
imp 8252 89
all 8253
imp 8254 89
imp 1173 8255
all 8256
= 8 2604
imp 8258 89
all 8259
imp 8260 89
imp 7243 8261
all 8262
all 8263
spec 1074 567 1608
spec 8264 225 8265
spec 8257 17 8266
spec 8251 1 8267
mp 8014 8268 1608
mp 8195 8231 8269
mp 8223 8270 1608
mp 903 8219 8271
= 169 516
imp 8273 89
all 8274
imp 8275 89
imp 6369 8105
imp 8276 8277
all 8278
all 8279
imp 8280 89
all 8281
imp 8282 89
spec 8281 1 1608
= 5 225
imp 8285 89
= 419 515
imp 8287 89
all 8288
imp 8289 89
= 567 7308
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 7307 8295
imp 8296 89
= 127 7308
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 7307 8302
imp 8303 89
imp 8297 8304
imp 8290 8305
= 225 6131
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 6129 8311
imp 8312 89
imp 8143 8313
imp 7529 8314
all 8315
spec 8316 5 1608
spec 8306 1 8317
mp 1126 8318 1608
= 7 6292
imp 8320 89
all 8321
imp 8322 89
+ 6297 5
= 3580 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
imp 8331 8297
imp 8290 8332
imp 6429 8143
imp 7529 8334
all 8335
spec 8336 5 1608
spec 8333 1 8337
mp 1126 8338 1608
mp 6138 8339 1608
mp 7775 8319 8340
intro 8341
= 25 567
imp 8343 89
all 8344
imp 8345 89
imp 2754 89
imp 8347 7969
imp 121 8348
spec 210 5 1608
spec 8349 225 8350
= 419 6
imp 8352 89
all 8353
imp 8354 89
imp 8355 121
spec 846 5 1608
spec 8356 225 8357
mp 8037 8358 1608
mp 8346 8351 8359
mp 8286 8360 1608
mp 1126 8342 8361
mp 7655 1608 8362
intro 8363
* 6 655
s 8365
= 169 8366
imp 8367 89
all 8368
imp 8369 89
* 1 8366
+ 8371 17
= 127 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8370 8377
imp 8378 89
subst 3475 5 225 1608 2759
* 568 558
s 8381
= 7 8382
imp 8383 89
all 8384
imp 8385 89
* 1 8382
+ 8387 5
= 2604 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
* 516 655
s 8396
= 7 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 5
= 127 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
= 224 8382
imp 8411 89
all 8412
imp 8413 89
+ 8387 127
= 2604 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8414 8420
imp 8421 89
* 516 2604
s 8423
= 1429 8424
imp 8425 89
all 8426
imp 8427 89
* 1 8424
+ 8429 225
= 3580 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8428 8435
imp 8436 89
= 7 8424
imp 8438 89
all 8439
imp 8440 89
+ 8429 5
= 3580 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 8441 8447
imp 8448 89
= 127 1
imp 8449 8450
imp 8437 8451
* 725 3580
s 8453
= 169 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 17
= 5830 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
= 7 8454
imp 8468 89
all 8469
imp 8470 89
+ 8459 5
= 5830 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
imp 8479 104
imp 8467 8480
all 8481
* 246 5830
s 8483
= 169 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 17
= 6285 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
= 7 8484
imp 8498 89
all 8499
imp 8500 89
+ 8489 5
= 6285 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 8509 104
imp 8497 8510
all 8511
all 8512
= 6408 314
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 312 8518
imp 8519 89
= 6408 326
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 325 8525
imp 8526 89
imp 8527 104
imp 8520 8528
all 8529
all 8530
all 8531
spec 339 558 1608
spec 8532 655 8533
spec 8513 225 8534
spec 8482 112 8535
spec 8452 1 8536
mp 8422 8537 1608
mp 8395 8538 1608
subst 8410 112 1 8539 1608
intro 8540
* 6 2604
s 8542
= 169 8543
imp 8544 89
all 8545
imp 8546 89
* 1 8543
+ 8548 17
= 3580 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
= 1 567
refl 225
law 8558
subst 8557 225 5 8380 8559
subst 8556 5 225 8560 1608
mp 8395 8541 8561
subst 8379 225 5 8380 8562
mp 7655 1608 8563
intro 8564
mp 8286 8364 8565
intro 8566
dne 8567
intro 8568
intro 8569
gen 8570
gen 8571
mp 8041 8284 8572
intro 8573
intro 8574
mp 8060 1608 1608
intro 8576
intro 8577
mp 8062 1608 8578
intro 8579
dne 8580
mp 8060 8575 8581
intro 8582
mp 8056 1608 1608
intro 8584
intro 8585
mp 8062 1608 8586
intro 8587
dne 8588
mp 8056 8583 8589
intro 8590
mp 8063 8591 1608
mp 8283 1608 8592
intro 8593
gen 8594
mp 8065 8272 8595
intro 8596
dne 8597
mp 8044 1608 8598
intro 8599
gen 8600
mp 8016 8033 8601
intro 8602
dne 8603
mp 8007 1608 8604
intro 8605
gen 8606
mp 7901 7996 8607
intro 8608
dne 8609
intro 8610
= 25 168
imp 8612 89
all 8613
imp 8614 89
imp 186 108
imp 8615 8616
spec 124 193 8210
spec 8617 17 8618
spec 102 1 1608
mp 102 8619 8620
mp 958 8621 1608
mp 858 8611 8622
intro 8623
intro 8624
gen 8625
mp 7921 7995 8626
mp 7904 7908 8627
intro 8628
intro 8629
intro 8630
gen 8631
gen 8632
gen 8633
gen 8634
mp 1108 7891 8635
intro 8636
mp 289 1608 1608
intro 8638
intro 8639
mp 291 1608 8640
intro 8641
dne 8642
+ 5 284
= 8644 127
spec 8205 284 1608
* 5 308
+ 17 8647
= 8648 1
= 1 225
refl 127
law 8651
subst 8650 127 285 1608 8652
= 25 42
spec 15 5 1608
spec 8654 284 8655
subst 8649 285 127 8653 8656
mp 8645 8646 8657
intro 8658
mp 8207 1608 8659
intro 8660
gen 8661
mp 288 8643 8662
intro 8663
dne 8664
intro 8665
gen 8666
gen 8667
gen 8668
gen 8669
mp 1075 8637 8670
intro 8671
= 7 127
imp 8673 89
all 8674
imp 8675 89
* 6913 1
* 6379 17
s 8678
= 8677 8679
imp 8680 89
all 8681
imp 8682 89
imp 8676 8683
all 8684
imp 8685 89
all 8686
imp 204 907
imp 823 8688
all 8689
* 6 567
s 8691
* 8692 1
* 7746 17
s 8694
= 8693 8695
imp 8696 89
all 8697
imp 8698 89
imp 958 8699
all 8700
imp 8701 89
all 8702
imp 8703 89
imp 8690 8704
imp 899 8705
spec 975 17 1608
spec 8706 5 8707
mp 1013 8708 1608
mp 1020 8709 1608
= 419 6379
imp 8711 89
all 8712
imp 8713 89
+ 6384 112
= 5 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8714 8720
imp 8721 89
imp 1141 7655
imp 1126 8723
all 8724
all 8725
imp 8726 89
imp 8722 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
* 308 5
s 8733
* 307 225
+ 8735 17
* 8734 8736
+ 225 8737
= 8738 314
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 312 8743
imp 8744 89
* 8078 112
s 8746
* 8077 515
+ 8748 127
* 8747 8749
+ 515 8750
= 8751 1039
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 1037 8756
imp 8757 89
imp 1046 8758
imp 1031 8759
all 8760
all 8761
imp 8762 89
imp 8745 8763
imp 8764 89
s 293
* 278 127
+ 8767 5
* 8766 8768
+ 127 8769
spec 8730 8770 1608
= 25 307
imp 8772 89
all 8773
imp 8774 89
imp 121 8355
spec 175 5 1608
spec 8776 278 8777
= 128 307
imp 8779 89
all 8780
imp 8781 89
= 25 127
imp 8783 89
all 8784
imp 8785 89
= 113 225
imp 8787 89
all 8788
imp 8789 89
imp 2933 121
imp 8790 8791
= 128 17
imp 8793 89
all 8794
imp 8795 89
imp 108 1079
imp 8796 8797
all 8798
spec 125 5 1608
spec 8799 112 8800
spec 8792 278 8801
mp 8786 8802 1608
+ 5937 1
= 8804 307
imp 8805 89
all 8806
imp 8807 89
= 128 5937
imp 8809 89
all 8810
imp 8811 89
= 2929 5960
imp 8813 89
all 8814
imp 8815 89
+ 5960 1
= 8817 5
imp 8818 89
all 8819
imp 8820 89
imp 8821 2933
imp 8816 8822
= 7444 17
imp 8824 89
all 8825
imp 8826 89
imp 108 7448
imp 8827 8828
all 8829
* 51 112
spec 125 112 1608
spec 8830 8831 8832
spec 8823 278 8833
= 112 8831
imp 8450 2933
spec 110 112 1608
spec 8836 8831 8837
= 1 5937
spec 56 112 1608
refl 8831
law 8841
subst 8839 8831 112 8840 8842
mp 8835 8838 8843
mp 8812 8834 8844
= 341 246
imp 8846 89
all 8847
imp 8848 89
= 341 223
imp 8850 89
all 8851
imp 8852 89
= 8817 231
imp 8854 89
all 8855
imp 8856 89
imp 2933 8857
imp 8853 8858
= 341 226
imp 8860 89
all 8861
imp 8862 89
+ 5437 1
= 8864 664
imp 8865 89
all 8866
imp 8867 89
imp 108 8868
imp 8863 8869
all 8870
= 8864 148
imp 8872 89
all 8873
imp 8874 89
imp 108 8875
imp 1013 8876
all 8877
all 8878
spec 157 51 1608
spec 8879 168 8880
spec 8871 112 8881
spec 8859 112 8882
spec 490 17 1608
mp 8849 8883 8884
mp 2928 8885 2975
mp 8808 8845 8886
mp 8782 8803 8887
mp 8775 8778 8888
mp 312 1608 8889
* 1 8768
+ 8891 127
* 8892 279
+ 8893 5
= 8770 8894
spec 8740 8892 1608
s 990
* 8897 8736
+ 225 8898
* 1 8736
+ 8900 225
* 8901 308
+ 8902 17
= 8899 8903
* 6379 1
s 8905
* 6378 567
+ 8907 5
* 8906 8908
+ 567 8909
* 1 8908
+ 8911 567
* 8912 6379
+ 8913 5
= 8910 8914
all 8915
* 8078 1
s 8917
* 8077 17
+ 8919 5
* 8918 8920
+ 17 8921
* 1 8920
+ 8923 17
* 8924 8078
+ 8925 5
= 8922 8926
all 8927
all 8928
spec 988 278 1608
spec 8929 127 8930
spec 8916 5 8931
spec 8904 1 8932
mp 8895 8896 8933
intro 8934
mp 8742 8890 8935
intro 8936
mp 8745 1608 8937
* 1033 1
= 8939 8750
imp 8940 89
all 8941
imp 8942 89
* 6169 1
= 8944 5
imp 8945 89
all 8946
imp 8947 89
+ 655 5
= 8949 6175
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 6173 8954
imp 8955 89
imp 8948 8956
imp 6182 8957
+ 8907 112
* 8679 8959
= 169 6188
imp 8961 89
all 8962
imp 8963 89
+ 6193 17
= 558 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
* 6188 1
= 8973 5
imp 8974 89
all 8975
imp 8976 89
+ 558 5
= 8978 8965
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8964 8983
imp 8984 89
imp 8977 8985
imp 8972 8986
all 8987
= 169 7783
imp 8989 89
all 8990
imp 8991 89
+ 7788 17
= 2604 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 8992 8998
imp 8999 89
* 7783 1
= 9001 5
imp 9002 89
all 9003
imp 9004 89
+ 2604 5
= 9006 8993
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 8992 9011
imp 9012 89
imp 9005 9013
imp 9000 9014
all 9015
all 9016
= 3580 314
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 312 9022
imp 9023 89
+ 3580 5
= 9025 314
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 312 9030
imp 9031 89
imp 994 9032
imp 9024 9033
all 9034
all 9035
all 9036
spec 1008 567 1608
spec 9037 225 9038
spec 9017 5 9039
spec 8988 1 9040
spec 8958 8960 9041
mp 1046 9042 1608
= 8939 8747
imp 9044 89
all 9045
imp 9046 89
* 568 515
s 9048
* 9049 127
s 9050
= 8944 9051
imp 9052 89
all 9053
imp 9054 89
* 9051 5
= 8944 9056
imp 9057 89
all 9058
imp 9059 89
imp 9055 9060
= 8973 17
imp 9062 89
all 9063
imp 9064 89
= 8973 69
imp 9066 89
all 9067
imp 9068 89
imp 9065 9069
all 9070
spec 843 6913 1608
spec 9071 8679 9072
spec 9061 8959 9073
= 7 567
imp 9075 89
all 9076
imp 9077 89
* 6 515
s 9079
* 9080 1
= 9081 9051
imp 9082 89
all 9083
imp 9084 89
imp 9078 9085
spec 9086 5 1608
mp 1031 9087 1608
mp 9047 9074 9088
mp 8943 9043 9089
intro 9090
intro 9091
gen 9092
gen 9093
mp 8762 8938 9094
intro 9095
mp 8765 8771 9096
intro 9097
mp 8732 1608 9098
intro 9099
gen 9100
mp 8687 8710 9101
intro 9102
dne 9103
intro 9104
intro 9105
intro 9106
gen 9107
gen 9108
gen 9109
gen 9110
mp 1070 8672 9111
intro 9112
mp 312 1608 1608
intro 9114
intro 9115
mp 320 1608 9116
intro 9117
dne 9118
mp 312 1608 9119
mp 318 1608 1608
intro 9121
intro 9122
mp 320 1608 9123
intro 9124
dne 9125
+ 567 17
= 9127 8715
imp 9128 89
all 9129
imp 9130 89
= 8905 17
imp 9132 89
all 9133
+ 515 112
+ 8083 127
= 9135 9136
imp 9137 89
all 9138
imp 9139 89
* 8 6379
+ 9141 112
= 9127 9142
spec 9138 8 1608
* 18 8078
+ 9145 127
= 2191 9146
* 5 6379
+ 9148 112
= 1 515
refl 567
law 9151
subst 9150 567 9149 1608 9152
* 17 8078
+ 9154 127
+ 9155 1
= 9156 9146
* 8078 5
= 1 9158
refl 8905
law 9160
subst 9159 8905 17 1608 9161
subst 2983 17 8905 9162 3288
+ 9155 9158
= 9164 1
* 127 225
* 1 9166
* 1 225
* 5 9166
* 5 225
+ 9170 112
+ 9169 9171
+ 5 9172
+ 9168 9173
+ 9167 9174
+ 1 9175
= 1 9146
= 9146 1
+ 9169 9170
+ 5 9179
+ 9168 9180
+ 9167 9181
+ 1 9182
+ 9183 112
* 225 567
* 5 9185
* 5 567
* 17 9185
* 17 567
+ 9188 9189
+ 17 9190
+ 9187 9191
+ 9186 9192
+ 5 9193
+ 9194 127
= 9195 1
+ 9182 112
+ 1 9197
+ 9193 127
+ 5 9199
= 9200 8
= 9199 1
+ 9181 112
+ 9167 9203
+ 9192 127
+ 9186 9205
+ 9186 1
= 9206 9207
= 9205 1
+ 9180 112
+ 9168 9210
+ 9191 127
+ 9187 9212
+ 9187 1
= 9213 9214
= 9212 1
+ 9179 112
+ 5 9217
+ 9190 127
+ 17 9219
= 9220 25
+ 9190 1
+ 9189 1
+ 9188 9223
= 9222 9224
* 567 515
* 112 9226
+ 9227 5
+ 9228 1
+ 9227 8
= 9229 9230
all 9231
spec 23 9169 1608
spec 9232 9170 9233
spec 9225 112 9234
refl 9218
law 9236
subst 9221 9217 9172 9235 9237
+ 9191 1
+ 17 9222
= 9239 9240
+ 112 8
= 159 9242
all 9243
spec 23 5 1608
spec 9244 9179 9245
spec 9241 112 9246
subst 9216 9218 9173 9238 9247
refl 9211
law 9249
subst 9215 9210 9173 9248 9250
+ 9192 1
+ 9187 9239
= 9252 9253
* 17 515
+ 9255 5
+ 9256 1
+ 9255 8
= 9257 9258
all 9259
spec 23 9168 1608
spec 9260 9180 9261
spec 9254 112 9262
subst 9209 9211 9174 9251 9263
refl 9204
law 9265
subst 9208 9203 9174 9264 9266
+ 9193 1
+ 9186 9252
= 9268 9269
* 17 9226
+ 9271 5
+ 9272 1
+ 9271 8
= 9273 9274
all 9275
spec 23 9167 1608
spec 9276 9181 9277
spec 9270 112 9278
subst 9202 9204 9175 9267 9279
refl 9198
law 9281
subst 9201 9197 9175 9280 9282
+ 9194 1
+ 5 9268
= 9284 9285
spec 23 1 1608
spec 22 9182 9287
spec 9286 112 9288
subst 9196 9198 9176 9283 9289
= 9146 2853
= 9145 1
+ 9166 225
+ 51 9293
* 13 9294
+ 9185 567
+ 51 9296
* 6686 9297
= 9298 1
+ 9167 9168
+ 1 9300
+ 9301 9180
+ 9186 9187
+ 5 9303
+ 9304 9191
= 9305 1
+ 9300 9180
+ 1 9307
+ 9303 9191
+ 5 9309
= 9310 8
+ 9303 1
+ 9186 9214
= 9312 9313
spec 9276 9168 9277
spec 9314 9180 9315
refl 9308
law 9317
subst 9311 9307 9182 9316 9318
+ 9304 1
+ 5 9312
= 9320 9321
spec 22 9300 9287
spec 9322 9180 9323
subst 9306 9308 9183 9319 9324
* 1 9294
* 5 9294
+ 9326 9327
* 5 9297
* 17 9297
+ 9329 9330
= 9331 1
+ 9301 9327
+ 9304 9330
= 9334 9320
= 9330 1
* 5 51
* 5 9293
+ 9337 9338
* 17 51
* 17 9296
+ 9340 9341
= 9342 1
+ 5 9338
+ 17 9341
= 9345 25
+ 9185 1
* 17 9347
+ 9188 70
= 9348 9349
* 112 8
+ 148 832
= 9351 9352
all 9353
spec 74 5 1608
spec 9354 9166 9355
spec 9350 225 9356
refl 9344
law 9358
subst 9346 9338 9179 9357 9359
+ 1 9341
= 9342 9361
spec 53 5 1608
refl 9339
law 9364
subst 9362 9337 5 9363 9365
subst 9343 9344 9180 9360 9366
* 17 341
+ 9340 70
= 9368 9369
spec 9354 51 9355
spec 9370 9293 9371
subst 9336 9339 9180 9367 9372
refl 9333
law 9374
subst 9335 9327 9180 9373 9375
+ 1 9330
= 9331 9377
= 9329 1
* 1 9293
+ 52 9380
* 5 9296
+ 9337 9382
= 9383 1
+ 1 9380
+ 5 9382
= 9386 8
* 5 9347
+ 9186 59
= 9388 9389
spec 74 1 1608
spec 73 9166 9391
spec 9390 225 9392
refl 9385
law 9394
subst 9387 9380 9300 9393 9395
+ 1 9382
= 9383 9397
spec 53 1 1608
refl 9381
law 9400
subst 9398 52 1 9399 9401
subst 9384 9385 9301 9396 9402
* 5 341
+ 9337 59
= 9404 9405
spec 73 51 9391
spec 9406 9293 9407
subst 9379 9381 9301 9403 9408
refl 9328
law 9410
subst 9378 9326 9301 9409 9411
subst 9332 9333 9302 9376 9412
* 6686 1
+ 59 70
= 9414 9415
spec 80 1 1608
spec 79 5 9417
spec 9416 9294 9418
subst 9299 9328 9302 9413 9419
subst 9299 9302 9183 9325 9420
* 13 6379
* 6686 8078
= 9423 9414
= 8078 1
+ 9293 51
+ 9296 51
= 9427 1
+ 51 225
+ 9166 9429
+ 9185 341
+ 51 9347
= 9431 9432
+ 9226 8
+ 9226 1
+ 5 9435
= 9434 9436
all 9437
spec 34 9166 1608
spec 9438 51 9439
spec 9433 225 9440
+ 225 51
+ 9166 9442
+ 567 51
+ 9185 9444
= 9445 9347
+ 1 567
= 7444 9447
spec 15 225 1608
spec 9448 51 9449
refl 9443
law 9451
subst 9446 9442 9429 9450 9452
+ 9296 1
+ 9185 7444
= 9454 9455
+ 9226 5
+ 9457 1
= 9458 9434
all 9459
spec 23 9166 1608
spec 9460 225 9461
spec 9456 51 9462
subst 9428 9443 9430 9453 9463
subst 9428 9430 9294 9441 9464
s 9293
= 1 9427
+ 9293 0
s 9468
+ 9296 0
s 9470
= 9471 193
add0 9293
law 9473
refl 9469
law 9475
subst 9472 9468 9293 9474 9476
addS 9293 0
law 9478
subst 9428 9469 9466 9477 9479
refl 9426
law 9481
subst 9467 9426 9466 9480 9482
= 8078 193
= 8077 1
+ 51 127
* 9486 225
* 9429 567
= 9488 1
+ 225 9166
spec 9448 9166 9449
+ 5960 9166
* 51 567
+ 9493 9185
+ 1 9185
= 9494 9495
spec 56 225 1608
refl 9492
law 9498
subst 9496 5960 225 9497 9499
* 9429 1
* 225 1
+ 55 9502
= 9501 9503
spec 4888 127 4889
spec 9504 225 9505
subst 9489 9492 9490 9500 9506
subst 9489 9490 9293 9491 9507
* 1 567
= 8077 9509
= 226 1
+ 1 225
= 2929 9512
spec 15 127 1608
spec 9513 51 9514
= 1 9442
= 9442 1
+ 225 0
s 9518
= 9519 193
add0 127
law 9521
refl 2861
law 9523
subst 9520 2860 127 9522 9524
addS 127 0
law 9526
subst 9517 2861 223 9525 9527
refl 2857
law 9529
subst 9516 2857 223 9528 9530
subst 9511 2857 9486 9515 9531
refl 6378
law 9533
subst 9510 223 9486 9532 9534
subst 9485 9487 9293 9508 9535
refl 6379
law 9537
subst 9484 6378 9293 9536 9538
subst 9425 9466 9426 9483 9539
subst 9425 9426 9294 9465 9540
refl 9422
law 9542
subst 9424 6379 9294 9541 9543
= 9145 8083
spec 8654 1 8655
refl 9141
law 9547
subst 9545 8 13 9546 9548
subst 9292 9422 9295 9544 9549
subst 9292 9295 9183 9421 9550
refl 9142
law 9552
subst 9291 9141 9183 9551 9553
subst 9178 9184 9176 9290 9554
subst 9177 9142 9176 9555 9553
+ 9173 9301
+ 9189 127
+ 9188 9558
+ 17 9559
+ 9560 9304
= 9561 1
+ 9168 9172
+ 9167 9563
+ 1 9564
+ 5 9565
+ 9187 9559
+ 9186 9567
+ 5 9568
+ 17 9569
= 9570 1
+ 5 9564
+ 1 9572
+ 17 9568
+ 5 9574
= 9575 8
= 9574 1
+ 5 9563
+ 9167 9578
+ 17 9567
+ 9186 9580
= 9581 9207
+ 17 9214
+ 9187 25
= 9583 9584
+ 5 113
= 9242 9586
all 9587
spec 34 5 1608
spec 9588 9168 9589
spec 9585 9172 9590
refl 9579
law 9592
subst 9582 9578 9174 9591 9593
+ 17 9207
+ 9186 25
= 9595 9596
spec 9588 9167 9589
spec 9597 9563 9598
subst 9577 9579 9175 9594 9599
refl 9573
law 9601
subst 9576 9572 9175 9600 9602
spec 9588 1 9589
spec 32 9564 9604
subst 9571 9573 9176 9603 9605
+ 9172 9301
+ 5 9607
+ 9559 9304
+ 17 9609
= 9610 25
= 9609 1
+ 9168 9171
+ 9167 9613
+ 1 9614
+ 9169 9615
+ 9187 9558
+ 9186 9617
+ 5 9618
+ 9188 9619
= 9620 1
+ 9169 9614
+ 1 9622
+ 9188 9618
+ 5 9624
= 9625 8
= 9624 1
+ 9169 9613
+ 9167 9628
+ 9188 9617
+ 9186 9630
= 9631 9207
+ 9188 9214
+ 9188 1
+ 9187 9634
= 9633 9635
+ 9227 1
+ 5 9637
= 9230 9638
all 9639
spec 34 9169 1608
spec 9640 9168 9641
spec 9636 9171 9642
refl 9629
law 9644
subst 9632 9628 9563 9643 9645
+ 9188 9207
+ 9186 9634
= 9647 9648
spec 9640 9167 9641
spec 9649 9613 9650
subst 9627 9629 9564 9646 9651
refl 9623
law 9653
subst 9626 9622 9564 9652 9654
+ 9188 8
+ 5 9634
= 9656 9657
spec 9640 1 9641
spec 9658 9614 9659
subst 9621 9623 9565 9655 9660
+ 9171 9301
+ 9169 9662
+ 9558 9304
+ 9188 9664
= 9665 9634
= 9664 1
+ 9168 112
+ 9167 9668
+ 1 9669
+ 9170 9670
+ 9187 127
+ 9186 9672
+ 5 9673
+ 9189 9674
= 9675 1
+ 9170 9669
+ 1 9677
+ 9189 9673
+ 5 9679
= 9680 8
= 9679 1
+ 9170 9668
+ 9167 9683
+ 9189 9672
+ 9186 9685
= 9686 9207
+ 9189 9214
+ 9187 9223
= 9688 9689
* 112 515
+ 9691 8
+ 9691 1
+ 5 9693
= 9692 9694
all 9695
spec 34 9170 1608
spec 9696 9168 9697
spec 9690 112 9698
refl 9684
law 9700
subst 9687 9683 9613 9699 9701
+ 9189 9207
+ 9186 9223
= 9703 9704
spec 9696 9167 9697
spec 9705 9668 9706
subst 9682 9684 9614 9702 9707
refl 9678
law 9709
subst 9681 9677 9614 9708 9710
+ 9189 8
+ 5 9223
= 9712 9713
spec 9696 1 9697
spec 9714 9669 9715
subst 9676 9678 9615 9711 9716
+ 112 9301
+ 9170 9718
+ 127 9304
+ 9189 9720
= 9721 9223
= 9720 1
+ 112 9300
+ 1 9724
+ 127 9303
+ 5 9726
= 9727 8
= 9726 1
+ 112 9168
+ 9167 9730
+ 127 9187
+ 9186 9732
= 9733 9207
spec 2854 9168 2855
refl 9731
law 9736
subst 9734 9730 9668 9735 9737
+ 127 9207
+ 9186 128
= 9739 9740
+ 225 8
+ 5 2929
= 9742 9743
all 9744
spec 34 112 1608
spec 9745 9167 9746
spec 9741 9168 9747
subst 9729 9731 9669 9738 9748
refl 9725
law 9750
subst 9728 9724 9669 9749 9751
+ 127 8
+ 5 128
= 9753 9754
spec 9745 1 9746
spec 9755 9300 9756
subst 9723 9725 9670 9752 9757
refl 9719
law 9759
subst 9722 9718 9670 9758 9760
+ 9558 1
+ 9189 128
= 9762 9763
+ 9691 5
+ 9765 1
= 9766 9692
all 9767
spec 23 9170 1608
spec 9768 112 9769
spec 9764 9301 9770
subst 9667 9719 9671 9761 9771
subst 9667 9671 9615 9717 9772
refl 9663
law 9774
subst 9666 9662 9615 9773 9775
+ 9559 1
+ 9188 9762
= 9777 9778
spec 9232 9171 9233
spec 9779 9301 9780
subst 9612 9663 9616 9776 9781
subst 9612 9616 9565 9661 9782
refl 9608
law 9784
subst 9611 9607 9565 9783 9785
+ 9560 1
+ 17 9777
= 9787 9788
spec 9244 9172 9245
spec 9789 9301 9790
subst 9562 9608 9566 9786 9791
subst 9562 9566 9176 9606 9792
+ 9173 8905
+ 9560 9158
= 9795 9787
= 9158 1
* 9294 1
* 9297 5
= 9799 1
* 9293 1
+ 55 9801
* 9296 5
+ 342 9803
= 9804 1
+ 1 9801
+ 5 9803
= 9807 8
= 9803 1
* 9166 1
+ 9810 9502
* 9185 5
* 567 5
+ 9812 9813
= 9814 1
+ 9167 9502
+ 9186 9813
= 9817 9207
* 567 1
= 9819 9509
spec 66 225 1608
spec 9820 1 9821
refl 9816
law 9823
subst 9818 9502 9168 9822 9824
+ 1 9813
= 9814 9826
= 9812 1
* 127 9168
* 225 9187
= 9830 1
* 1 127
* 9832 225
* 9170 1
* 5 9502
= 9834 9835
spec 86 1 1608
spec 85 127 9837
spec 9836 225 9838
* 127 1
* 9840 225
* 225 5
* 9842 567
= 9843 9509
= 9502 9168
spec 66 127 1608
spec 9845 1 9846
refl 9841
law 9848
subst 9844 9840 9832 9847 9849
= 1 9843
* 9842 1
* 225 59
= 9852 9853
* 9813 1
* 567 59
= 9855 9856
all 9857
spec 86 127 1608
spec 9858 1 9859
spec 9854 225 9860
subst 9851 9841 9829 9861 9849
subst 9831 9841 9833 9850 9862
subst 9831 9833 9167 9839 9863
* 127 9502
* 225 9813
= 9866 9502
refl 9865
law 9868
subst 9867 9502 9168 9822 9869
* 9185 1
* 225 9819
= 9871 9872
spec 9858 225 9859
spec 9873 1 9874
subst 9828 9865 9829 9870 9875
subst 9828 9829 9167 9864 9876
refl 9811
law 9878
subst 9827 9810 9167 9877 9879
subst 9815 9816 9300 9825 9880
* 9296 1
+ 9871 9819
= 9882 9883
* 9457 1
* 9226 1
+ 9886 59
= 9885 9887
all 9888
spec 80 9166 1608
spec 9889 225 9890
spec 9884 1 9891
subst 9809 9811 9300 9881 9892
refl 9806
law 9894
subst 9808 9801 9300 9893 9895
+ 1 9803
= 9804 9897
spec 56 1 1608
refl 9802
law 9900
subst 9898 55 1 9899 9901
subst 9805 9806 9301 9896 9902
* 9297 1
+ 55 9882
= 9904 9905
spec 4888 9293 4889
spec 9906 1 9907
subst 9800 9802 9301 9903 9908
= 9158 64
subst 9910 6379 9294 9541 9161
subst 9797 9798 9301 9909 9911
refl 9794
law 9913
subst 9796 8905 9301 9912 9914
+ 1 9158
= 9164 9916
= 9155 1
= 9155 2853
= 9154 1
= 9154 70
refl 9148
law 9922
subst 9921 6379 9294 9541 9923
subst 9920 9327 9180 9373 9924
refl 9149
law 9926
subst 9919 9148 9180 9925 9927
subst 9918 9210 9173 9248 9928
+ 9149 8905
refl 9930
law 9931
subst 9917 9149 9173 9929 9932
subst 9165 9794 9557 9915 9933
subst 9165 9557 9176 9793 9934
subst 9165 9176 9142 9556 9935
subst 9157 8905 17 9163 9936
subst 9147 9149 567 9153 9937
mp 9143 9144 9938
intro 9939
mp 9140 1608 9940
intro 9941
gen 9942
mp 9134 1608 9943
intro 9944
dne 9945
mp 9131 1608 9946
intro 9947
gen 9948
mp 317 9126 9949
intro 9950
dne 9951
mp 999 9120 9952
intro 9953
intro 9954
intro 9955
gen 9956
gen 9957
gen 9958
gen 9959
gen 9960
mp 1009 9113 9961
intro 9962
* 127 112
+ 9964 17
* 1109 9965
+ 112 9966
= 9967 1
* 5 112
* 1 9969
* 17 112
* 1 9971
* 112 112
* 17 9973
* 1 9974
+ 17 9971
+ 5 9976
+ 9975 9977
+ 9972 9978
+ 9970 9979
+ 64 9980
* 5 9965
+ 9982 112
* 9983 223
+ 9984 17
= 1 9985
= 9985 1
+ 9975 9976
+ 9972 9988
+ 9970 9989
+ 64 9990
+ 9991 5
* 5 17
* 17 127
* 5 9994
* 112 127
* 5 9996
* 127 127
* 112 9998
* 5 9999
+ 112 9996
+ 10000 10001
+ 9997 10002
+ 9995 10003
+ 9993 10004
+ 10005 17
= 10006 1
+ 9990 5
+ 64 10008
+ 10004 17
+ 9993 10010
+ 9993 1
= 10011 10012
= 10010 1
+ 9989 5
+ 9970 10015
+ 10003 17
+ 9995 10017
+ 9995 1
= 10018 10019
= 10017 1
+ 9988 5
+ 9972 10022
+ 10002 17
+ 9997 10024
+ 9997 1
= 10025 10026
= 10024 1
+ 9976 5
+ 9975 10029
+ 10001 17
+ 10000 10031
+ 10000 1
= 10032 10033
= 10031 1
+ 5 9971
+ 17 10036
+ 112 25
+ 17 113
= 10038 10039
all 9755
spec 34 17 1608
spec 10041 5 10042
spec 10040 9971 10043
+ 9971 5
+ 17 10045
+ 9996 17
+ 112 10047
= 10048 113
+ 9996 1
+ 1 9996
= 10050 10051
spec 15 9971 1608
spec 10052 5 10053
refl 10046
law 10055
subst 10049 10045 10036 10054 10056
+ 10001 1
+ 112 10050
= 10058 10059
+ 3455 1
= 10061 9753
all 10062
spec 23 17 1608
spec 10063 9971 10064
spec 10060 5 10065
subst 10035 10046 10037 10057 10066
subst 10035 10037 9977 10044 10067
refl 10030
law 10069
subst 10034 10029 9977 10068 10070
+ 10002 1
+ 10000 10058
= 10072 10073
* 225 225
* 127 10075
* 17 10076
+ 10077 5
+ 10078 1
+ 10077 8
= 10079 10080
all 10081
spec 23 9975 1608
spec 10082 9976 10083
spec 10074 5 10084
subst 10028 10030 9978 10071 10085
refl 10023
law 10087
subst 10027 10022 9978 10086 10088
+ 10003 1
+ 9997 10072
= 10090 10091
* 17 9166
+ 10093 5
+ 10094 1
+ 10093 8
= 10095 10096
all 10097
spec 23 9972 1608
spec 10098 9988 10099
spec 10092 5 10100
subst 10021 10023 9979 10089 10101
refl 10016
law 10103
subst 10020 10015 9979 10102 10104
+ 10004 1
+ 9995 10090
= 10106 10107
* 112 225
* 17 10109
+ 10110 5
+ 10111 1
+ 10110 8
= 10112 10113
all 10114
spec 23 9970 1608
spec 10115 9989 10116
spec 10108 5 10117
subst 10014 10016 9980 10105 10118
refl 10009
law 10120
subst 10013 10008 9980 10119 10121
+ 10005 1
+ 9993 10106
= 10123 10124
+ 10045 1
+ 9971 8
= 10126 10127
all 10128
spec 23 64 1608
spec 10129 9990 10130
spec 10125 5 10131
subst 10007 10009 9981 10122 10132
= 9985 42
= 9984 1
+ 9972 17
+ 64 10136
* 10137 2155
+ 9997 112
+ 9993 10139
* 10140 9486
= 10141 1
+ 64 9970
+ 10143 9989
+ 9993 9995
+ 10145 1
+ 9993 10019
= 10146 10147
spec 10129 9970 10130
spec 10148 9989 10149
* 64 2155
* 10136 2155
+ 10151 10152
* 9993 9486
* 10139 9486
+ 10154 10155
= 10156 1
+ 10143 10152
+ 10145 10155
= 10159 10146
= 10155 1
+ 9972 9975
+ 10162 9976
+ 9997 10000
+ 10164 1
+ 9997 10033
= 10165 10166
spec 10098 9975 10099
spec 10167 9976 10168
* 9972 2155
* 17 2155
+ 10170 10171
* 9997 9486
* 112 9486
+ 10173 10174
= 10175 1
+ 10162 10171
+ 10164 10174
= 10178 10165
= 10174 1
+ 9340 9971
* 112 51
+ 10182 9996
= 10183 10051
spec 53 17 1608
refl 10181
law 10186
subst 10184 9340 17 10185 10187
* 112 341
+ 10182 832
= 10189 10190
* 127 8
* 127 5
+ 10193 9840
= 10192 10194
all 10195
spec 74 17 1608
spec 10196 51 10197
spec 10191 112 10198
subst 10180 10181 9976 10188 10199
refl 10177
law 10201
subst 10179 10171 9976 10200 10202
+ 1 10174
= 10175 10204
= 10173 1
* 9972 51
* 9972 112
+ 10207 10208
* 9997 51
* 9997 127
+ 10210 10211
= 10212 1
+ 9972 10208
+ 9997 10211
= 10215 10026
= 10211 1
* 9971 112
* 1 10218
* 9996 127
* 5 10220
= 10221 59
* 9996 1
* 112 9840
= 10223 10224
* 10193 1
* 127 59
= 10226 10227
all 10228
spec 86 17 1608
spec 10229 112 10230
spec 10225 112 10231
refl 10219
law 10233
subst 10222 10218 9974 10232 10234
* 9997 1
* 5 10223
= 10236 10237
spec 85 9971 9837
spec 10238 112 10239
subst 10217 10219 9975 10235 10240
refl 10214
law 10242
subst 10216 10208 9975 10241 10243
+ 1 10211
= 10212 10245
spec 53 9972 1608
refl 10209
law 10248
subst 10246 10207 9972 10247 10249
subst 10213 10214 10162 10244 10250
* 9997 341
+ 10210 10236
= 10252 10253
* 10093 8
* 10093 5
* 10093 1
+ 10256 10257
= 10255 10258
all 10259
spec 74 9972 1608
spec 10260 51 10261
spec 10254 112 10262
subst 10206 10209 10162 10251 10263
refl 10172
law 10265
subst 10205 10170 10162 10264 10266
subst 10176 10177 10163 10203 10267
* 10139 1
+ 10236 832
= 10269 10270
* 10094 1
+ 10257 59
= 10272 10273
all 10274
spec 80 9972 1608
spec 10275 17 10276
spec 10271 2155 10277
subst 10161 10172 10163 10268 10278
subst 10161 10163 9989 10169 10279
refl 10158
law 10281
subst 10160 10152 9989 10280 10282
+ 1 10155
= 10156 10284
= 10154 1
* 64 51
* 64 112
+ 10287 10288
* 9993 51
* 9993 127
+ 10290 10291
= 10292 1
+ 64 10288
+ 9993 10291
= 10295 10012
* 9993 1
* 5 70
= 10297 10298
spec 85 5 9837
spec 10299 112 10300
refl 10294
law 10302
subst 10296 10288 9970 10301 10303
+ 1 10291
= 10292 10305
spec 53 64 1608
refl 10289
law 10308
subst 10306 10287 64 10307 10309
subst 10293 10294 10143 10304 10310
* 9993 341
+ 10290 10297
= 10312 10313
* 9971 8
* 9971 5
* 9971 1
+ 10316 10317
= 10315 10318
all 10319
spec 74 64 1608
spec 10320 51 10321
spec 10314 112 10322
subst 10286 10289 10143 10311 10323
refl 10153
law 10325
subst 10285 10151 10143 10324 10326
subst 10157 10158 10144 10283 10327
* 10140 1
+ 10297 10269
= 10329 10330
* 10045 1
+ 10317 59
= 10332 10333
all 10334
spec 80 64 1608
spec 10335 10136 10336
spec 10331 2155 10337
subst 10142 10153 10144 10328 10338
subst 10142 10144 9991 10150 10339
* 10137 246
* 10140 223
= 10342 10329
refl 10341
law 10344
subst 10343 246 2155 2882 10345
* 1 223
= 9984 10347
= 9983 1
+ 64 9972
+ 10350 17
+ 9993 9997
+ 10352 1
+ 9993 10026
= 10353 10354
spec 10129 9972 10130
spec 10355 17 10356
= 9983 2191
= 9982 1
* 1 10036
* 5 25
+ 9993 59
= 10361 10362
spec 73 5 9391
spec 10363 9971 10364
= 9982 59
= 9965 1
= 9965 42
= 9840 9832
spec 66 112 1608
spec 10369 17 10370
refl 978
law 10372
subst 10368 888 9971 10371 10373
subst 10367 10045 10036 10054 10374
refl 981
law 10376
subst 10366 978 10036 10375 10377
subst 10359 10360 10350 10365 10378
refl 982
law 10380
subst 10358 981 10350 10379 10381
subst 10349 10351 10137 10357 10382
refl 983
law 10384
subst 10348 982 10137 10383 10385
subst 10135 10341 10138 10346 10386
subst 10135 10138 9991 10340 10387
refl 984
law 10389
subst 10134 983 9991 10388 10390
subst 9987 9992 9981 10133 10391
subst 9986 984 9981 10392 10390
+ 9975 10036
+ 9972 10394
+ 9970 10395
+ 64 10396
+ 17 10397
+ 17 9996
+ 10000 10399
+ 9997 10400
+ 9995 10401
+ 9993 10402
+ 112 10403
= 10404 1
+ 17 10396
+ 64 10406
+ 112 10402
+ 9993 10408
= 10409 10012
= 10408 1
+ 17 10395
+ 9970 10412
+ 112 10401
+ 9995 10414
= 10415 10019
= 10414 1
+ 17 10394
+ 9972 10418
+ 112 10400
+ 9997 10420
= 10421 10026
= 10420 1
+ 9975 10037
+ 112 10399
+ 10000 10425
= 10426 10033
refl 10424
law 10428
subst 10427 10037 9977 10044 10429
+ 112 10033
+ 10000 113
= 10431 10432
spec 10041 9975 10042
spec 10433 10036 10434
subst 10423 10424 9978 10430 10435
refl 10419
law 10437
subst 10422 10418 9978 10436 10438
+ 112 10026
+ 9997 113
= 10440 10441
spec 10041 9972 10042
spec 10442 10394 10443
subst 10417 10419 9979 10439 10444
refl 10413
law 10446
subst 10416 10412 9979 10445 10447
+ 112 10019
+ 9995 113
= 10449 10450
spec 10041 9970 10042
spec 10451 10395 10452
subst 10411 10413 9980 10448 10453
refl 10407
law 10455
subst 10410 10406 9980 10454 10456
+ 112 10012
+ 9993 113
= 10458 10459
spec 10041 64 10042
spec 10460 10396 10461
subst 10405 10407 9981 10457 10462
= 9967 113
= 9966 1
* 1 112
+ 1 10466
+ 51 10467
* 10468 10036
* 5 127
+ 5 10470
+ 51 10471
* 10472 10399
= 10473 1
+ 9970 10162
+ 64 10475
+ 10036 10476
+ 9995 10164
+ 9993 10478
+ 10399 10479
= 10480 1
+ 9975 9971
+ 9972 10482
+ 9970 10483
+ 64 10484
+ 5 10485
+ 10000 9996
+ 9997 10487
+ 9995 10488
+ 9993 10489
+ 17 10490
= 10491 1
+ 5 10484
+ 64 10493
+ 17 10489
+ 9993 10495
= 10496 10012
= 10495 1
+ 5 10483
+ 9970 10499
+ 17 10488
+ 9995 10501
= 10502 10019
= 10501 1
+ 5 10482
+ 9972 10505
+ 17 10487
+ 9997 10507
= 10508 10026
+ 17 10033
+ 10000 25
= 10510 10511
spec 9588 9975 9589
spec 10512 9971 10513
refl 10506
law 10515
subst 10509 10505 10394 10514 10516
+ 17 10026
+ 9997 25
= 10518 10519
spec 9588 9972 9589
spec 10520 10482 10521
subst 10504 10506 10395 10517 10522
refl 10500
law 10524
subst 10503 10499 10395 10523 10525
+ 17 10019
+ 9995 25
= 10527 10528
spec 9588 9970 9589
spec 10529 10483 10530
subst 10498 10500 10396 10526 10531
refl 10494
law 10533
subst 10497 10493 10396 10532 10534
+ 17 10012
+ 9993 25
= 10536 10537
spec 9588 64 9589
spec 10538 10484 10539
subst 10492 10494 10397 10535 10540
+ 9971 10476
+ 5 10542
+ 9996 10479
+ 17 10544
= 10545 25
= 10544 1
+ 9971 10475
+ 64 10548
+ 9996 10478
+ 9993 10550
= 10551 10012
= 10550 1
+ 9971 10162
+ 9970 10554
+ 9996 10164
+ 9995 10556
= 10557 10019
= 10556 1
+ 9971 9975
+ 9972 10560
+ 9996 10000
+ 9997 10562
= 10563 10026
spec 10052 9975 10053
refl 10561
law 10566
subst 10564 10560 10482 10565 10567
+ 9996 10026
+ 9997 10050
= 10569 10570
+ 9166 8
+ 9166 1
+ 5 10573
= 10572 10574
all 10575
spec 34 9971 1608
spec 10576 9972 10577
spec 10571 9975 10578
subst 10559 10561 10483 10568 10579
refl 10555
law 10581
subst 10558 10554 10483 10580 10582
+ 9996 10019
+ 9995 10050
= 10584 10585
spec 10576 9970 10577
spec 10586 10162 10587
subst 10553 10555 10484 10583 10588
refl 10549
law 10590
subst 10552 10548 10484 10589 10591
+ 9996 10012
+ 9993 10050
= 10593 10594
spec 10576 64 10577
spec 10595 10475 10596
subst 10547 10549 10485 10592 10597
refl 10543
law 10599
subst 10546 10542 10485 10598 10600
+ 10399 1
+ 17 10050
= 10602 10603
spec 9244 9971 9245
spec 10604 10476 10605
subst 10481 10543 10486 10601 10606
subst 10481 10486 10397 10541 10607
* 51 10036
* 10467 10036
+ 10609 10610
* 51 10399
* 10471 10399
+ 10612 10613
= 10614 1
+ 10036 10610
+ 10399 10613
= 10617 10602
= 10613 1
+ 9970 9975
+ 10350 10620
+ 9995 10000
+ 10352 10622
= 10623 1
+ 9972 10620
+ 64 10625
+ 9997 10622
+ 9993 10627
= 10628 10012
+ 9997 10019
+ 9995 10026
= 10630 10631
+ 10093 1
+ 5 10633
= 10096 10634
all 10635
spec 34 9972 1608
spec 10636 9970 10637
spec 10632 9975 10638
refl 10626
law 10640
subst 10629 10625 10475 10639 10641
spec 10355 10620 10356
subst 10624 10626 10476 10642 10643
* 10466 10036
+ 10360 10645
* 5 10399
* 10470 10399
+ 10647 10648
= 10649 1
+ 10350 10645
+ 10352 10648
= 10652 10353
= 10648 1
* 10466 5
* 10466 9971
+ 10655 10656
* 10470 17
* 10470 9996
+ 10658 10659
= 10660 1
+ 9970 10656
+ 9995 10659
= 10663 10019
= 10659 1
* 112 9971
* 1 10666
* 127 9996
* 5 10668
= 10669 59
= 10668 1
* 888 112
* 9964 127
= 10673 9832
refl 10672
law 10675
subst 10674 888 9971 10371 10676
= 1 10673
* 9964 1
* 127 832
= 10679 10680
all 9854
spec 86 112 1608
spec 10682 17 10683
spec 10681 112 10684
subst 10678 10672 10666 10685 10676
subst 10671 10672 10218 10677 10686
subst 10671 10218 9974 10232 10687
refl 10667
law 10689
subst 10670 10666 9974 10688 10690
* 10470 1
* 5 9840
= 10692 10693
spec 85 112 9837
spec 10694 9971 10695
subst 10665 10667 9975 10691 10696
refl 10662
law 10698
subst 10664 10656 9975 10697 10699
+ 1 10659
= 10660 10701
= 10658 1
* 1 148
* 5 146
= 10705 59
spec 10369 5 10370
refl 10704
law 10708
subst 10706 148 9969 10707 10709
spec 10694 5 10695
subst 10703 10704 9970 10710 10711
refl 10657
law 10713
subst 10702 10655 9970 10712 10714
subst 10661 10662 10620 10700 10715
* 10470 25
+ 10658 10692
= 10717 10718
* 17 225
* 10720 8
* 10720 5
* 10720 1
+ 10722 10723
= 10721 10724
all 10725
spec 74 10466 1608
spec 10726 5 10727
spec 10719 9971 10728
subst 10654 10657 10620 10716 10729
refl 10651
law 10731
subst 10653 10645 10620 10730 10732
+ 1 10648
= 10649 10734
refl 10646
law 10736
subst 10735 10360 10350 10365 10737
subst 10650 10651 10621 10733 10738
* 10471 1
+ 59 10692
= 10740 10741
spec 79 10466 9417
spec 10742 10036 10743
subst 10619 10646 10621 10739 10744
subst 10619 10621 10476 10644 10745
refl 10616
law 10747
subst 10618 10610 10476 10746 10748
+ 1 10613
= 10614 10750
= 10612 1
* 51 9971
+ 342 10753
* 51 9996
+ 5437 10755
= 10756 1
+ 5 10753
+ 17 10755
= 10759 25
spec 56 9971 1608
refl 10758
law 10762
subst 10760 10753 9971 10761 10763
+ 1 10755
= 10756 10765
spec 56 5 1608
refl 10754
law 10768
subst 10766 342 5 10767 10769
subst 10757 10758 10036 10764 10770
* 51 25
+ 5437 55
= 10772 10773
spec 4868 5 4869
spec 10774 9971 10775
subst 10752 10754 10036 10771 10776
refl 10611
law 10778
subst 10751 10609 10036 10777 10779
subst 10615 10616 10477 10749 10780
* 10472 1
+ 55 10740
= 10782 10783
spec 4888 10467 4889
spec 10784 10036 10785
subst 10474 10611 10477 10781 10786
subst 10474 10477 10397 10608 10787
* 10468 978
* 10472 9965
= 10790 10782
refl 10789
law 10792
subst 10791 978 10036 10375 10793
* 1 9965
= 9966 10795
= 1109 1
+ 10467 51
+ 10471 51
= 10799 1
+ 51 10466
+ 1 10801
+ 5 341
= 10803 1922
spec 34 1 1608
spec 33 51 10805
spec 10804 10466 10806
+ 10466 51
+ 1 10808
+ 10470 51
+ 5 10810
= 10811 8
+ 10470 1
+ 1 10470
= 10813 10814
spec 15 10466 1608
spec 10815 51 10816
refl 10809
law 10818
subst 10812 10808 10801 10817 10819
+ 10471 1
+ 5 10813
= 10821 10822
spec 22 10466 9287
spec 10823 51 10824
subst 10800 10809 10802 10820 10825
subst 10800 10802 10468 10807 10826
s 10467
= 1 10799
+ 10467 0
s 10830
+ 10471 0
s 10832
= 10833 193
add0 10467
law 10835
refl 10831
law 10837
subst 10834 10830 10467 10836 10838
addS 10467 0
law 10840
subst 10800 10831 10828 10839 10841
refl 10798
law 10843
subst 10829 10798 10828 10842 10844
= 1109 193
= 231 1
* 2155 1
* 9486 5
= 10849 1
+ 55 832
+ 342 10193
= 10852 1
+ 1 832
+ 5 10193
= 10855 8
spec 10369 1 10370
refl 10854
law 10858
subst 10856 832 10466 10857 10859
+ 1 10193
= 10852 10861
refl 10851
law 10863
subst 10862 55 1 9899 10864
subst 10853 10854 10467 10860 10865
* 9486 1
+ 55 9840
= 10867 10868
spec 4888 112 4889
spec 10869 1 10870
subst 10850 10851 10467 10866 10871
= 231 64
refl 251
law 10874
subst 10873 246 2155 2882 10875
subst 10847 10848 10467 10872 10876
refl 977
law 10878
subst 10846 251 10467 10877 10879
subst 10797 10828 10798 10845 10880
subst 10797 10798 10468 10827 10881
refl 979
law 10883
subst 10796 977 10468 10882 10884
subst 10465 10789 10469 10794 10885
subst 10465 10469 10397 10788 10886
refl 980
law 10888
subst 10464 979 10397 10887 10889
subst 9968 10398 9981 10463 10890
subst 9968 9981 984 10393 10891
gen 10892
gen 10893
gen 10894
gen 10895
mp 989 9963 10896
intro 10897
imp 958 8683
all 10899
imp 10900 89
all 10901
imp 10902 89
imp 204 10903
all 10904
spec 10904 1 1608
spec 92 1 1608
mp 92 10906 10907
intro 10908
imp 263 8683
all 10910
imp 10911 89
all 10912
imp 10913 89
imp 219 10914
imp 10904 10915
all 10916
= 7 0
imp 10918 89
all 10919
imp 10920 89
imp 10921 967
all 10922
imp 10923 89
all 10924
imp 10925 89
imp 97 10926
ind 10904
* 6 112
s 10929
* 10930 1
* 279 0
s 10932
= 10931 10933
imp 10934 89
all 10935
imp 10936 89
imp 10921 10937
all 10938
spec 10924 0 1608
spec 181 1 1608
imp 97 186
imp 7929 10942
imp 108 7969
imp 2799 10944
all 10945
spec 125 193 1608
spec 10946 0 10947
spec 10943 1 10948
mp 10921 10949 1608
mp 97 10950 3507
mp 180 10941 10951
intro 10952
dne 10953
intro 10954
gen 10955
mp 10939 10940 10956
intro 10957
intro 10958
mp 10927 10928 10959
spec 8617 5 8618
mp 102 10961 8620
mp 219 10962 1608
mp 204 1608 10963
= 7 223
imp 10965 89
all 10966
imp 10967 89
* 8078 17
s 10969
= 8693 10970
imp 10971 89
all 10972
imp 10973 89
imp 10968 10974
all 10975
imp 10976 89
all 10977
imp 10978 89
* 919 5
= 10980 8906
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
= 113 112
imp 10987 89
all 10988
imp 10989 89
* 1033 5
= 10991 8918
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 8676 10998
imp 2928 10999
imp 8076 11000
imp 8069 11001
imp 7593 8126
imp 823 11003
all 11004
* 1128 5
s 8944
= 11006 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 219 11014
imp 8207 11015
imp 11005 11016
imp 8122 11017
all 11018
= 341 515
imp 11020 89
all 11021
imp 11022 89
= 59 655
imp 11024 89
all 11025
imp 11026 89
imp 903 11027
imp 823 11028
all 11029
* 1160 5
* 5634 1
s 11032
= 11031 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 219 11040
imp 914 11041
imp 11030 11042
imp 11023 11043
all 11044
all 11045
spec 935 112 1608
spec 11046 17 11047
spec 11019 17 11048
spec 11002 5 11049
mp 899 11050 1608
mp 910 11051 1608
spec 92 17 1608
mp 10990 11052 11053
mp 1181 11054 1608
= 7 226
imp 11056 89
all 11057
imp 11058 89
* 9049 17
s 11060
= 9081 11061
imp 11062 89
all 11063
imp 11064 89
imp 11059 11065
all 11066
imp 11067 89
all 11068
imp 11069 89
= 7 568
imp 11071 89
all 11072
imp 11073 89
* 8366 1
* 8397 17
s 11076
= 11075 11077
imp 11078 89
all 11079
imp 11080 89
imp 11074 11081
all 11082
imp 11083 89
all 11084
imp 11085 89
* 127 11061
+ 11087 17
* 9049 11088
s 11089
= 9081 11090
imp 11091 89
all 11092
imp 11093 89
imp 11059 11094
all 11095
* 17 8906
+ 11097 1
spec 11084 11098 1608
* 1160 1
= 11100 5
imp 11101 89
all 11102
imp 11103 89
s 9158
* 8747 11105
* 112 11105
+ 11107 5
* 8078 11108
s 11109
= 1 11090
* 9049 1
s 11112
* 127 11113
+ 11114 1
* 9049 11115
s 11116
* 9051 11113
= 11117 11118
* 8397 1
s 11120
* 5 11121
+ 11122 1
* 8397 11123
s 11124
* 8397 5
s 11126
* 11127 11121
= 11125 11128
all 11129
spec 946 8078 1608
spec 11130 112 11131
spec 11119 5 11132
refl 11110
law 11134
subst 11111 11110 11106 11133 11135
= 1 127
imp 11137 89
* 9051 11061
= 9081 11139
imp 11140 89
all 11141
imp 11142 89
* 8397 225
s 11144
= 11100 11145
imp 11146 89
all 11147
imp 11148 89
* 11145 5
= 11100 11150
imp 11151 89
all 11152
imp 11153 89
imp 11149 11154
= 9001 17
imp 11156 89
all 11157
imp 11158 89
= 9001 69
imp 11160 89
all 11161
imp 11162 89
imp 11159 11163
all 11164
* 193 567
s 11166
spec 843 11167 1608
spec 11165 8747 11168
spec 11155 11105 11169
= 7 225
imp 11171 89
all 11172
imp 11173 89
= 11075 11145
imp 11175 89
all 11176
imp 11177 89
imp 9078 11178
spec 11179 1 1608
spec 210 1 1608
spec 209 127 11181
spec 846 1 1608
spec 845 127 11183
mp 11059 11184 1608
mp 7440 11182 11185
mp 11138 11186 1608
mp 11174 11180 11187
mp 9085 11170 11188
mp 11143 1608 11189
intro 11190
* 8397 112
s 11192
* 11145 11193
= 11075 11194
imp 11195 89
all 11196
imp 11197 89
subst 3379 1 127 1608 3383
* 568 655
s 11200
* 11201 1
= 11202 5
imp 11203 89
all 11204
imp 11205 89
* 11105 8747
= 1 11139
* 9051 1
* 1 9051
= 11209 11210
spec 66 8747 1608
spec 11211 11105 11212
refl 11106
law 11214
subst 11208 11106 11207 11213 11215
* 5585 1
= 11217 11061
imp 11218 89
all 11219
imp 11220 89
= 11202 11193
imp 11222 89
all 11223
imp 11224 89
* 11193 5
= 11202 11226
imp 11227 89
all 11228
imp 11229 89
imp 11225 11230
* 516 558
s 11232
* 11233 1
= 11234 17
imp 11235 89
all 11236
imp 11237 89
= 11234 69
imp 11239 89
all 11240
imp 11241 89
imp 11238 11242
all 11243
spec 843 5532 1608
spec 11244 11105 11245
spec 11231 8747 11246
* 5532 17
= 11248 11105
spec 11219 17 1608
mp 11249 11250 1608
intro 11251
mp 11221 11247 11252
subst 11206 11207 11106 11216 11253
subst 11198 127 1 11199 11254
mp 11143 1608 11255
intro 11256
mp 11138 11191 11257
intro 11258
dne 11259
subst 11104 11106 11110 11136 11260
intro 11261
gen 11262
mp 11096 11099 11263
intro 11264
mp 11086 1608 11265
intro 11266
gen 11267
mp 10983 1608 11268
intro 11269
dne 11270
mp 11070 1608 11271
intro 11272
gen 11273
mp 10986 11055 11274
intro 11275
dne 11276
mp 10979 1608 11277
intro 11278
gen 11279
mp 10902 10964 11280
intro 11281
dne 11282
intro 11283
intro 11284
gen 11285
mp 10917 10960 11286
mp 10905 10909 11287
intro 11288
intro 11289
gen 11290
gen 11291
mp 976 10898 11292
intro 11293
s 148
* 17 11295
+ 11296 5
* 112 11297
s 11298
= 11299 1
* 17 17
* 5 11301
* 1 11302
* 1 17
+ 11304 9993
+ 11303 11305
+ 51 11306
s 888
* 11308 11295
= 1 11309
= 11309 1
+ 51 9993
+ 51 11304
* 11312 11313
+ 51 9971
+ 51 9969
* 11315 11316
= 11317 1
+ 11303 9993
+ 11313 11319
* 5 9974
+ 11321 9971
+ 11316 11322
= 11323 1
+ 11304 11319
+ 51 11325
+ 9969 11322
+ 51 11327
= 11328 341
+ 11321 1
+ 9969 11330
+ 9969 1
+ 11321 11332
= 11331 11333
+ 9994 8
+ 9994 1
+ 5 11336
= 11335 11337
all 11338
spec 34 11304 1608
spec 11339 11303 11340
spec 11334 9993 11341
refl 11326
law 11343
subst 11329 11325 11306 11342 11344
+ 11316 1
+ 51 11332
= 11346 11347
spec 1924 11304 1925
spec 11348 11319 11349
subst 11324 11326 11307 11345 11350
* 51 11313
* 9993 11313
+ 11352 11353
* 51 11316
* 9971 11316
+ 11355 11356
= 11357 1
+ 11313 11353
+ 11316 11356
= 11360 11346
= 11356 1
+ 9993 11303
+ 9971 1
+ 1 9971
= 11364 11365
spec 15 9993 1608
spec 11366 11303 11367
* 9993 11304
+ 10290 11369
* 9971 51
* 9971 9969
+ 11371 11372
= 11373 1
+ 9993 11369
+ 9971 11372
= 11376 11364
= 11372 1
* 1 11301
* 5 11379
* 5 9973
* 17 11381
= 11382 1
* 64 11301
spec 10299 11301 10300
* 59 11301
* 69 9973
* 1 9973
= 11387 11388
= 70 11304
spec 66 5 1608
spec 11390 1 11391
refl 11386
law 11393
subst 11389 59 64 11392 11394
= 1 11387
* 148 1
* 112 59
= 11397 11398
all 11399
spec 86 5 1608
spec 11400 1 11401
spec 84 11301 11402
subst 11396 11386 11380 11403 11394
subst 11383 11386 11384 11395 11404
subst 11383 11384 11303 11385 11405
* 17 11304
* 5 11407
* 112 9969
* 17 11409
= 11410 70
= 11409 1
* 11304 17
* 9969 1
* 5 832
= 11414 11415
spec 85 17 9837
spec 11416 17 11417
* 70 17
* 148 112
= 11420 10466
= 832 10466
spec 66 17 1608
spec 11422 1 11423
refl 11419
law 11425
subst 11421 70 11304 11424 11426
= 1 11420
spec 10229 1 10230
spec 11399 17 11429
subst 11428 11419 11407 11430 11426
subst 11412 11419 11413 11427 11431
subst 11412 11413 11379 11418 11432
refl 11408
law 11434
subst 11411 11407 11379 11433 11435
* 17 832
= 10317 11437
spec 11400 17 11401
spec 11438 11304 11439
subst 11378 11408 11380 11436 11440
subst 11378 11380 11303 11406 11441
refl 11375
law 11443
subst 11377 11369 11303 11442 11444
+ 1 11372
= 11373 11446
spec 53 9993 1608
refl 11370
law 11449
subst 11447 10290 9993 11448 11450
subst 11374 11375 11363 11445 11451
* 9971 341
+ 11371 10317
= 11453 11454
* 9996 8
* 9996 5
+ 11457 10223
= 11456 11458
all 11459
spec 74 9993 1608
spec 11460 51 11461
spec 11455 11304 11462
subst 11362 11370 11363 11452 11463
subst 11362 11363 11319 11368 11464
refl 11359
law 11466
subst 11361 11353 11319 11465 11467
+ 1 11356
= 11357 11469
= 11355 1
* 51 11304
+ 4726 11472
* 51 9969
+ 4726 11474
= 11475 1
+ 51 11472
+ 51 11474
= 11478 341
spec 56 11304 1608
refl 11477
law 11481
subst 11479 11472 11304 11480 11482
+ 1 11474
= 11475 11484
refl 11473
law 11486
subst 11485 4726 51 4822 11487
subst 11476 11477 11313 11483 11488
spec 4864 11304 4870
subst 11471 11473 11313 11489 11490
refl 11354
law 11492
subst 11470 11352 11313 11491 11493
subst 11358 11359 11320 11468 11494
* 11315 1
+ 55 10317
= 11496 11497
spec 4888 9993 4889
spec 11498 11313 11499
subst 11318 11354 11320 11495 11500
subst 11318 11320 11307 11351 11501
* 11312 937
* 11315 11295
= 11504 11496
= 11295 1
+ 11304 51
+ 1 9969
= 11332 11508
spec 15 11304 1608
spec 11509 51 11510
s 11304
+ 9969 51
= 1 11513
= 11513 1
+ 11304 0
s 11516
+ 9969 0
s 11518
= 11519 193
add0 11304
law 11521
refl 11517
law 11523
subst 11520 11516 11304 11522 11524
addS 11304 0
law 11526
subst 11515 11517 11512 11525 11527
refl 11507
law 11529
subst 11514 11507 11512 11528 11530
= 11295 193
refl 937
law 11533
subst 11532 70 11304 11424 11534
subst 11506 11512 11507 11531 11535
subst 11506 11507 11313 11511 11536
refl 11503
law 11538
subst 11505 937 11313 11537 11539
* 1 11295
= 11309 11541
= 11308 1
+ 9993 51
spec 11366 51 11367
s 9993
+ 9971 51
= 1 11547
= 11547 1
+ 9993 0
s 11550
+ 9971 0
s 11552
= 11553 193
add0 9993
law 11555
refl 11551
law 11557
subst 11554 11550 9993 11556 11558
addS 9993 0
law 11560
subst 11549 11551 11546 11559 11561
refl 11544
law 11563
subst 11548 11544 11546 11562 11564
= 11308 193
spec 11422 5 11423
refl 942
law 11568
subst 11566 69 9993 11567 11569
subst 11543 11546 11544 11565 11570
subst 11543 11544 11312 11545 11571
refl 943
law 11573
subst 11542 942 11312 11572 11574
subst 11311 11503 11314 11540 11575
subst 11311 11314 11307 11502 11576
subst 11310 943 11307 11577 11574
+ 11306 51
+ 9969 9971
+ 11321 11580
+ 11581 51
= 11582 1
+ 51 11305
+ 11303 11584
+ 11321 341
+ 51 11330
= 11586 11587
* 17 9999
+ 11589 8
+ 11589 1
+ 5 11591
= 11590 11592
all 11593
spec 34 11303 1608
spec 11594 51 11595
spec 11588 11305 11596
+ 11305 51
+ 11303 11598
+ 11580 51
+ 11321 11600
= 11601 11330
= 11600 1
+ 11304 11312
+ 9969 341
= 11605 11347
spec 11339 51 11340
spec 11606 9993 11607
+ 11304 11544
+ 9969 11547
= 11610 11332
refl 11609
law 11612
subst 11611 11544 11312 11545 11613
+ 11580 1
+ 9969 11364
= 11615 11616
+ 9994 5
+ 11618 1
= 11619 11335
all 11620
spec 23 11304 1608
spec 11621 9993 11622
spec 11617 51 11623
subst 11603 11609 11604 11614 11624
subst 11603 11604 11584 11608 11625
refl 11599
law 11627
subst 11602 11598 11584 11626 11628
+ 11581 1
+ 11321 11615
= 11630 11631
+ 11589 5
+ 11633 1
= 11634 11590
all 11635
spec 23 11303 1608
spec 11636 11305 11637
spec 11632 51 11638
subst 11583 11599 11585 11629 11639
subst 11583 11585 11307 11597 11640
s 11306
= 1 11582
+ 11306 0
s 11644
+ 11581 0
s 11646
= 11647 193
add0 11306
law 11649
refl 11645
law 11651
subst 11648 11644 11306 11650 11652
addS 11306 0
law 11654
subst 11583 11645 11642 11653 11655
refl 11579
law 11657
subst 11643 11579 11642 11656 11658
= 11299 193
= 11298 1
* 1 9993
+ 11662 5
+ 1 11663
* 17 11664
* 5 9971
+ 11666 17
+ 5 11667
* 112 11668
= 11669 1
* 17 11663
+ 70 11671
* 112 11667
+ 148 11673
= 11674 1
+ 11304 11671
+ 9969 11673
= 11677 11332
= 11673 1
* 17 11662
+ 11680 69
* 112 11666
+ 11682 888
= 11683 1
+ 11303 69
+ 11321 888
= 11686 11330
refl 11685
law 11688
subst 11687 69 9993 11567 11689
+ 1 888
= 11683 11691
= 11682 1
* 17 9993
* 1 11694
* 5 10666
= 11696 59
= 10666 1
* 9993 17
spec 11438 17 11439
* 69 17
= 10672 10466
refl 11701
law 11703
subst 11702 69 9993 11567 11704
= 1 10672
* 888 1
* 112 70
= 11707 11708
spec 10229 5 10230
spec 11709 17 11710
subst 11706 11701 11694 11711 11704
subst 11698 11701 11699 11705 11712
subst 11698 11699 11302 11700 11713
refl 11695
law 11715
subst 11697 11694 11302 11714 11716
* 11304 9993
spec 11416 9993 11417
* 70 9993
* 148 9971
= 11721 9972
refl 11720
law 11723
subst 11722 70 11304 11424 11724
= 1 11721
spec 11399 9993 11429
subst 11726 11720 11680 11727 11724
subst 11693 11720 11718 11725 11728
subst 11693 11718 11695 11719 11729
subst 11693 11695 11303 11717 11730
refl 11681
law 11732
subst 11692 11680 11303 11731 11733
subst 11684 11685 11319 11690 11734
+ 11666 1
* 112 11736
+ 11682 832
= 11737 11738
spec 10196 11662 10197
spec 11739 5 11740
subst 11679 11681 11319 11735 11741
refl 11676
law 11743
subst 11678 11671 11319 11742 11744
+ 1 11673
= 11674 11746
refl 11672
law 11748
subst 11747 70 11304 11424 11749
subst 11675 11676 11325 11745 11750
spec 10196 1 10197
spec 9353 11663 11752
subst 11670 11672 11325 11751 11753
subst 11670 11325 11306 11342 11754
= 11298 832
= 11297 1
+ 11663 1
+ 11667 5
= 11759 1
+ 11662 13
+ 11666 8
+ 5 11736
= 11762 11763
* 17 9996
+ 11765 8
+ 11765 1
+ 5 11767
= 11766 11768
all 11769
spec 34 11662 1608
spec 11770 1 11771
spec 11764 5 11772
+ 11662 8
+ 11666 18
= 11775 11736
refl 11774
law 11777
subst 11776 8 13 9546 11778
+ 11667 1
+ 11666 25
= 11780 11781
+ 11765 5
+ 11783 1
= 11784 11766
all 11785
spec 23 11662 1608
spec 11786 5 11787
spec 11782 1 11788
subst 11760 11774 11761 11779 11789
subst 11760 11761 11664 11773 11790
= 11297 13
= 11296 1
* 5 11313
* 17 11316
= 11795 1
+ 5 11662
spec 8654 11662 8655
* 5 11304
+ 9337 11799
* 17 9969
+ 9340 11801
= 11802 1
+ 5 11799
+ 17 11801
= 11805 25
= 11801 1
* 64 17
spec 10299 17 10300
* 59 17
* 69 112
= 11811 10466
refl 11810
law 11813
subst 11812 59 64 11392 11814
= 1 11811
spec 84 17 11402
subst 11816 11810 11799 11817 11814
subst 11807 11810 11808 11815 11818
subst 11807 11808 11662 11809 11819
refl 11804
law 11821
subst 11806 11799 11662 11820 11822
+ 1 11801
= 11802 11824
refl 11800
law 11826
subst 11825 9337 5 9363 11827
subst 11803 11804 11797 11823 11828
spec 9370 11304 9371
subst 11796 11800 11797 11829 11830
subst 11796 11797 11663 11798 11831
= 11296 70
refl 938
law 11834
subst 11833 937 11313 11537 11835
subst 11793 11794 11663 11832 11836
refl 939
law 11838
subst 11792 938 11663 11837 11839
subst 11757 11758 11664 11791 11840
refl 940
law 11842
subst 11756 939 11664 11841 11843
subst 11661 11665 11306 11755 11844
refl 941
law 11846
subst 11660 940 11306 11845 11847
subst 11300 11642 11579 11659 11848
subst 11300 11579 11307 11641 11849
subst 11300 11307 943 11578 11850
gen 11851
gen 11852
gen 11853
mp 947 11294 11854
intro 11855
* 7746 5
* 5532 1
s 11858
= 11857 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 58 225
imp 11867 89
all 11868
spec 8075 193 1608
spec 490 1 1608
mp 490 11870 11871
= 113 127
imp 11873 89
all 11874
imp 11875 89
imp 1079 186
imp 7895 11877
spec 10946 17 10947
spec 11878 112 11879
+ 193 5
= 11881 17
spec 956 5 1608
+ 6 17
= 11884 1
+ 51 13
+ 168 5
= 1 11887
= 11887 1
+ 2146 5
= 11890 1
+ 51 18
= 11892 341
refl 1922
law 11894
subst 11893 8 13 9546 11895
+ 2146 1
+ 51 25
= 11897 11898
spec 1924 5 1925
spec 11899 1 11900
subst 11891 1922 11886 11896 11901
= 11887 13
= 168 1
+ 5 51
spec 8654 51 8655
= 1 2186
= 2186 1
+ 5 0
s 11909
= 2354 193
add0 5
law 11912
refl 11910
law 11914
subst 11911 11909 5 11913 11915
addS 5 0
law 11917
subst 11908 11910 6 11916 11918
refl 11905
law 11920
subst 11907 11905 6 11919 11921
subst 11904 11905 1920 11906 11922
refl 7
law 11924
subst 11903 6 1920 11923 11925
subst 11889 1921 11886 11902 11926
subst 11888 7 11886 11927 11925
+ 341 5
spec 1924 1 1925
spec 1923 5 11930
= 11884 42
= 6 1
spec 15 1 1608
spec 14 51 11934
= 1 11905
= 11905 1
s 2035
= 11910 193
add0 1
law 11940
refl 11938
law 11942
subst 11939 2035 1 11941 11943
addS 1 0
law 11945
subst 11937 11938 193 11944 11946
refl 4939
law 11948
subst 11936 4939 193 11947 11949
subst 11933 4939 341 11935 11950
refl 11881
law 11952
subst 11932 193 341 11951 11953
subst 11885 11929 11886 11931 11954
subst 11885 11886 7 11928 11955
subst 11885 7 17 1608 11956
mp 11882 11883 11957
intro 11958
mp 958 11880 11959
mp 11876 11960 1608
mp 8676 11872 11961
* 8233 5
s 11217
= 11963 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
* 7746 1
* 7745 7745
* 7745 11973
s 11974
= 11972 11975
imp 11976 89
all 11977
= 341 7745
imp 11979 89
all 11980
imp 11981 89
spec 886 915 1608
= 341 231
imp 11984 89
all 11985
imp 11986 89
imp 823 11987
imp 8853 11988
spec 830 168 1608
spec 11989 225 11990
mp 8849 11991 8884
mp 8122 11992 1608
mp 11982 11983 11993
* 226 655
s 11995
* 11996 5
s 11202
= 11997 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
* 223 17
* 223 8232
* 12006 12007
+ 12008 5
* 8233 12009
= 12010 11964
imp 12011 89
all 12012
imp 12013 89
* 246 7745
* 1660 12015
+ 12016 1
spec 12003 12017 1608
* 7746 12017
* 5532 12016
s 12020
= 12019 12021
spec 12012 12016 1608
= 12010 1
* 7746 12016
+ 12025 11972
* 8233 12008
+ 12027 11963
= 12028 1
+ 12025 11975
* 8232 8232
* 8232 12031
s 12032
+ 12027 12033
= 12034 1
* 1032 12016
s 12036
+ 12025 12037
* 6168 12008
s 12039
+ 12027 12040
= 12041 1
+ 7746 1032
* 12043 12016
s 12044
+ 8233 6168
* 12046 12008
s 12047
* 1 12008
s 12049
= 12048 12050
= 1 5585
= 5585 1
+ 246 168
* 12054 567
s 12055
+ 223 246
* 12057 515
s 12058
= 12059 1
+ 7745 1032
s 12061
= 1 12046
+ 8233 1
+ 8232 1
s 12065
= 12064 12066
spec 11 7745 1608
spec 12067 1032 12068
refl 12043
law 12070
subst 12063 12043 12062 12069 12071
= 12059 193
* 12057 1
+ 234 251
= 12074 12075
+ 226 5
* 12077 1
* 226 1
+ 12079 59
= 12078 12080
all 12081
spec 80 246 1608
spec 12082 168 12083
spec 12076 567 12084
refl 12056
law 12086
subst 12073 12055 12061 12085 12087
subst 12060 12062 12043 12072 12088
* 1 515
s 12090
= 5585 12091
+ 246 17
s 12093
= 1 12057
addS 246 17
law 12096
refl 12054
law 12098
subst 12095 12054 12094 12097 12099
+ 223 112
= 1 12101
refl 12093
law 12103
subst 12102 12093 127 1608 12104
subst 3281 127 12093 12105 3283
subst 9511 12094 12054 12100 12106
refl 5532
law 12108
subst 12092 223 12054 12107 12109
subst 12053 12056 12043 12089 12110
subst 12052 5532 12043 12111 12109
refl 12045
law 12113
subst 12051 12043 5532 12112 12114
+ 12025 12036
s 12116
+ 12027 12039
s 12118
= 12119 193
= 1 12047
* 12046 1
* 8233 1
* 6168 1
+ 12123 12124
= 12122 12125
+ 11996 5
* 12127 1
* 11996 1
+ 12129 59
= 12128 12130
all 12131
spec 80 7746 1608
spec 12132 1032 12133
spec 12126 12016 12134
refl 12044
law 12136
subst 12121 12044 12116 12135 12137
refl 12117
law 12139
subst 12120 12116 12044 12138 12140
addS 12025 12036
law 12142
subst 12042 12117 12045 12141 12143
subst 12042 12045 12021 12115 12144
+ 12027 193
= 12034 12146
= 1 12039
= 12039 1
* 168 1660
* 567 12015
* 12150 12151
* 515 12007
* 1 12153
= 12154 12032
* 246 12006
= 1 12156
= 12156 1
* 168 5
* 246 12159
* 246 17
* 223 12161
= 12162 234
refl 12160
law 12164
subst 12163 12159 567 1608 12165
+ 11666 9969
+ 9993 12167
+ 5 12168
= 1 12162
= 12162 1
+ 5 9993
* 2155 12172
* 9486 9976
= 12174 1
+ 12172 12167
+ 9976 1
+ 17 11364
= 12177 12178
spec 9244 9993 9245
spec 12179 12167 12180
* 51 12172
* 112 12172
+ 12182 12183
* 51 9976
* 127 9976
+ 12185 12186
= 12187 1
+ 12172 12183
+ 9976 12186
= 12190 12177
= 12186 1
+ 9969 11666
+ 1 9994
= 11336 12194
spec 15 9969 1608
spec 12195 11666 12196
* 112 9993
+ 148 12198
* 127 9971
+ 146 12200
= 12201 1
+ 9969 12198
+ 9994 12200
= 12204 11336
= 12200 1
* 5 888
* 17 9964
= 12208 70
refl 12207
law 12210
subst 12209 888 9971 10371 12211
* 9969 17
* 9994 1
* 17 9840
= 12214 12215
spec 11400 112 11401
spec 12216 17 12217
* 148 17
* 146 112
= 12220 10466
refl 12219
law 12222
subst 12221 148 9969 10707 12223
= 1 12220
* 146 1
* 127 70
= 12226 12227
spec 10682 5 10683
spec 12228 17 12229
subst 12225 12219 12198 12230 12223
subst 12206 12219 12213 12224 12231
subst 12206 12213 12207 12218 12232
subst 12206 12207 11666 12212 12233
refl 12203
law 12235
subst 12205 12198 11666 12234 12236
+ 1 12200
= 12201 12238
refl 12199
law 12240
subst 12239 148 9969 10707 12241
subst 12202 12203 12193 12237 12242
* 127 25
+ 146 9840
= 12244 12245
* 225 8
+ 9842 9502
= 12247 12248
all 12249
spec 74 112 1608
spec 12250 5 12251
spec 12246 9993 12252
subst 12192 12199 12193 12243 12253
subst 12192 12193 12167 12197 12254
refl 12189
law 12256
subst 12191 12183 12167 12255 12257
+ 1 12186
= 12187 12259
= 12185 1
* 51 9993
+ 342 12262
+ 5437 10753
= 12264 1
+ 5 12262
+ 17 10753
= 12267 25
spec 56 9993 1608
refl 12266
law 12270
subst 12268 12262 9993 12269 12271
+ 1 10753
= 12264 12273
refl 12263
law 12275
subst 12274 342 5 10767 12276
subst 12265 12266 12172 12272 12277
spec 10774 9993 10775
subst 12261 12263 12172 12278 12279
refl 12184
law 12281
subst 12260 12182 12172 12280 12282
subst 12188 12189 12176 12258 12283
spec 10869 12172 10870
subst 12175 12184 12176 12284 12285
subst 12175 12176 12169 12181 12286
* 2155 12159
* 9486 12161
= 12289 10867
= 12161 1
* 2146 5
* 2155 17
= 12293 1
+ 342 69
+ 5437 888
= 12296 1
+ 5 69
+ 17 888
= 12299 25
refl 12298
law 12301
subst 12300 69 9993 11567 12302
= 12296 11691
refl 12295
law 12305
subst 12304 342 5 10767 12306
subst 12297 12298 12172 12303 12307
= 10848 10851
spec 4888 17 4889
spec 12309 5 12310
subst 12294 12295 12172 12308 12311
= 12161 11304
refl 12159
law 12314
subst 12313 168 2146 2369 12315
subst 12291 12292 12172 12312 12316
refl 12288
law 12318
subst 12290 12159 12172 12317 12319
* 1 12161
= 12162 12321
subst 12322 246 2155 2882 12165
subst 12171 12288 12173 12320 12323
subst 12171 12173 12169 12287 12324
subst 12170 12160 12169 12325 12165
+ 5 9969
* 2146 12327
+ 17 9994
* 2155 12329
= 12330 1
+ 9993 11666
+ 12327 12332
+ 9971 11765
+ 12329 12334
= 12335 1
+ 9969 12332
+ 5 12337
+ 9994 12334
+ 17 12339
= 12340 25
= 12339 1
+ 9993 12193
+ 9994 11765
+ 9971 12344
= 12345 11364
refl 12343
law 12347
subst 12346 12193 12167 12197 12348
+ 9994 11364
+ 9971 11336
= 12350 12351
+ 10109 8
+ 10109 1
+ 5 12354
= 12353 12355
all 12356
spec 34 9969 1608
spec 12357 9993 12358
spec 12352 11666 12359
subst 12342 12343 12168 12349 12360
refl 12338
law 12362
subst 12341 12337 12168 12361 12363
+ 12329 1
+ 17 11336
= 12365 12366
spec 9244 9969 9245
spec 12367 12332 12368
subst 12336 12338 12169 12364 12369
* 51 12327
* 17 12327
+ 12371 12372
* 51 12329
* 112 12329
+ 12374 12375
= 12376 1
+ 12327 12372
+ 12329 12375
= 12379 12365
= 12375 1
+ 69 11801
* 112 9994
+ 888 12383
= 12384 1
+ 9993 11801
+ 9971 12383
= 12387 11364
= 12383 1
* 9993 112
spec 11438 112 11439
* 888 127
= 12392 9832
refl 11811
law 12394
subst 12393 69 9993 11567 12395
= 1 12392
spec 11709 112 11710
subst 12397 11811 11801 12398 12395
subst 12389 11811 12390 12396 12399
subst 12389 12390 11666 12391 12400
refl 12386
law 12402
subst 12388 11801 11666 12401 12403
+ 1 12383
= 12384 12405
refl 12382
law 12407
subst 12406 69 9993 11567 12408
subst 12385 12386 12332 12404 12409
* 112 25
+ 888 832
= 12411 12412
spec 10196 5 10197
spec 12413 9969 12414
subst 12381 12382 12332 12410 12415
refl 12378
law 12417
subst 12380 12372 12332 12416 12418
+ 1 12375
= 12376 12420
= 12374 1
+ 342 11474
* 51 9994
+ 5437 12424
= 12425 1
+ 5 11474
+ 17 12424
= 12428 25
spec 56 9969 1608
refl 12427
law 12431
subst 12429 11474 9969 12430 12432
+ 1 12424
= 12425 12434
refl 12423
law 12436
subst 12435 342 5 10767 12437
subst 12426 12427 12327 12433 12438
spec 10774 9969 10775
subst 12422 12423 12327 12439 12440
refl 12373
law 12442
subst 12421 12371 12327 12441 12443
subst 12377 12378 12333 12419 12444
spec 12309 12327 12310
subst 12331 12373 12333 12445 12446
subst 12331 12333 12169 12370 12447
* 2146 1660
* 2155 12006
= 12450 10848
= 12006 1
* 2155 5
* 9486 17
= 12454 1
+ 342 148
+ 5437 146
= 12457 1
+ 5 148
+ 17 146
= 12460 25
refl 12459
law 12462
subst 12461 148 9969 10707 12463
+ 1 146
= 12457 12465
refl 12456
law 12467
subst 12466 342 5 10767 12468
subst 12458 12459 12327 12464 12469
spec 10869 5 10870
subst 12455 12456 12327 12470 12471
= 12006 11304
refl 1660
law 12474
subst 12473 246 2155 2882 12475
subst 12452 12453 12327 12472 12476
refl 12449
law 12478
subst 12451 1660 12327 12477 12479
* 1 12006
= 12156 12481
refl 12150
law 12483
subst 12482 168 2146 2369 12484
subst 12158 12449 12328 12480 12485
subst 12158 12328 12169 12448 12486
subst 12158 12169 12160 12326 12487
subst 12158 12160 7745 12166 12488
subst 12157 12150 7745 12489 12484
* 8232 1
= 12491 12032
= 1 12153
= 12153 1
* 567 246
* 12495 7745
* 515 223
* 12497 8232
* 1 8232
= 12498 12499
* 515 1
= 12501 12090
spec 66 567 1608
spec 12502 246 12503
refl 12496
law 12505
subst 12500 12495 7745 12504 12506
= 1 12498
* 12497 1
* 515 234
= 12509 12510
* 655 5
* 12512 1
* 655 59
= 12513 12514
all 12515
spec 86 567 1608
spec 12516 246 12517
spec 12511 7745 12518
subst 12508 12496 12151 12519 12506
subst 12494 12496 11973 12507 12520
refl 12151
law 12522
subst 12493 12151 11973 12521 12523
refl 11974
law 12525
subst 12492 11973 12151 12524 12526
subst 12155 7745 12150 12490 12527
* 12006 1
* 6168 12529
* 12156 12501
= 12530 12531
* 6187 59
* 655 1
* 231 12534
= 12533 12535
all 12536
* 5303 59
* 664 70
= 12538 12539
all 12540
all 12541
spec 894 168 1608
spec 12542 567 12543
spec 12537 1660 12544
spec 12532 12015 12545
subst 12149 12152 11974 12528 12546
refl 12036
law 12548
subst 12148 12036 11974 12547 12549
refl 12030
law 12551
subst 12147 11974 12036 12550 12552
subst 12035 12038 12021 12145 12553
+ 12027 1
= 12028 12555
refl 12026
law 12557
subst 12556 11972 11975 1608 12558
subst 12029 12030 12021 12554 12559
+ 12008 1
* 8233 12561
+ 12027 12123
= 12562 12563
* 11996 8
+ 11997 12129
= 12565 12566
all 12567
spec 74 7746 1608
spec 12568 12016 12569
spec 12564 1 12570
subst 12024 12026 12021 12560 12571
mp 12022 12023 12572
intro 12573
mp 12014 12018 12574
intro 12575
mp 12005 1608 12576
intro 12577
gen 12578
mp 11978 11994 12579
intro 12580
dne 12581
mp 11971 1608 12582
intro 12583
gen 12584
mp 11869 11962 12585
intro 12586
dne 12587
mp 11866 1608 12588
intro 12589
gen 12590
mp 218 1608 12591
intro 12592
dne 12593
intro 12594
intro 12595
intro 12596
intro 12597
gen 12598
gen 12599
gen 12600
gen 12601
mp 936 11856 12602
intro 12603
* 9964 69
= 12605 1
* 112 83
* 112 69
* 127 12608
= 12609 1
* 112 10298
* 146 148
= 1 12612
spec 12228 70 12229
refl 890
law 12615
subst 12613 890 12611 12614 12616
= 12609 9840
= 12608 1
* 17 148
= 1 12620
= 12620 1
= 12620 70
refl 10298
law 12624
subst 12623 70 11304 11424 12625
subst 12622 11799 11662 11820 12626
subst 12621 10298 11662 12627 12625
* 17 64
= 12198 1
* 1 69
= 12207 59
refl 12631
law 12633
subst 12632 69 9993 11567 12634
* 11304 5
spec 11416 5 11417
* 70 5
= 12219 11304
refl 12638
law 12640
subst 12639 70 11304 11424 12641
= 1 12219
spec 11399 5 11429
subst 12643 12638 12629 12644 12641
subst 12630 12638 12636 12642 12645
subst 12630 12636 12631 12637 12646
subst 12630 12631 11662 12635 12647
= 12608 832
refl 83
law 12650
subst 12649 59 64 11392 12651
subst 12619 12629 11662 12648 12652
subst 12619 11662 10298 12628 12653
refl 12607
law 12655
subst 12618 83 10298 12654 12656
subst 12610 12611 890 12617 12657
spec 10681 59 10684
subst 12606 12607 890 12658 12659
gen 12660
gen 12661
gen 12662
gen 12663
mp 895 12604 12664
intro 12665
spec 877 1 1608
mp 823 12667 1608
* 168 1
* 17 11301
s 12670
= 12669 12671
imp 12672 89
all 12673
imp 12674 89
s 59
* 6 12676
= 12677 881
spec 12673 12676 1608
s 64
* 193 12680
* 1 1
* 1 12682
s 12683
= 12681 12684
subst 3475 5 193 1608 2759
* 6 5
s 12687
* 3280 12688
= 12689 1
+ 12682 12683
+ 12682 12691
+ 12682 12692
+ 1 12693
+ 1 12694
+ 1 12695
+ 51 12696
+ 51 12697
* 193 193
* 193 12699
s 12700
* 6 6
* 6 12702
s 12703
= 1 12704
= 12704 1
+ 12697 51
+ 879 880
+ 879 12708
+ 879 12709
+ 5 12710
+ 5 12711
+ 5 12712
+ 51 12713
+ 12714 51
= 12715 1
+ 12696 51
+ 51 12717
+ 12713 51
+ 51 12719
= 12720 341
= 12719 1
+ 51 12695
+ 1 12723
spec 10804 12695 10806
+ 12695 51
+ 1 12726
+ 12712 51
+ 5 12728
= 12729 8
= 12728 1
+ 51 12694
+ 1 12732
spec 10804 12694 10806
+ 12694 51
+ 1 12735
+ 12711 51
+ 5 12737
= 12738 8
= 12737 1
+ 51 12693
+ 1 12741
spec 10804 12693 10806
+ 12693 51
+ 1 12744
+ 12710 51
+ 5 12746
= 12747 8
= 12746 1
+ 51 12692
+ 12682 12750
+ 879 341
+ 879 1
+ 51 12753
= 12752 12754
+ 11301 8
+ 11301 1
+ 5 12757
= 12756 12758
all 12759
spec 34 12682 1608
spec 12760 51 12761
spec 12755 12692 12762
+ 12692 51
+ 12682 12764
+ 12709 51
+ 879 12766
= 12767 12753
= 12766 1
+ 51 12691
+ 12682 12770
spec 12755 12691 12762
+ 12691 51
+ 12682 12773
+ 12708 51
+ 879 12775
= 12776 12753
= 12775 1
+ 51 12683
+ 12682 12779
spec 12755 12683 12762
+ 12683 51
+ 12682 12782
+ 880 51
+ 879 12784
= 12785 12753
+ 880 1
+ 1 880
= 12787 12788
spec 15 12683 1608
spec 12789 51 12790
refl 12783
law 12792
subst 12786 12782 12779 12791 12793
+ 12708 1
+ 879 12787
= 12795 12796
+ 11301 5
+ 12798 1
= 12799 12756
all 12800
spec 23 12682 1608
spec 12801 12683 12802
spec 12797 51 12803
subst 12778 12783 12780 12794 12804
subst 12778 12780 12770 12781 12805
refl 12774
law 12807
subst 12777 12773 12770 12806 12808
+ 12709 1
+ 879 12795
= 12810 12811
spec 12801 12691 12802
spec 12812 51 12813
subst 12769 12774 12771 12809 12814
subst 12769 12771 12750 12772 12815
refl 12765
law 12817
subst 12768 12764 12750 12816 12818
+ 12710 1
+ 879 12810
= 12820 12821
spec 12801 12692 12802
spec 12822 51 12823
subst 12749 12765 12751 12819 12824
subst 12749 12751 12741 12763 12825
refl 12745
law 12827
subst 12748 12744 12741 12826 12828
+ 12711 1
+ 5 12820
= 12830 12831
spec 22 12693 9287
spec 12832 51 12833
subst 12740 12745 12742 12829 12834
subst 12740 12742 12732 12743 12835
refl 12736
law 12837
subst 12739 12735 12732 12836 12838
+ 12712 1
+ 5 12830
= 12840 12841
spec 22 12694 9287
spec 12842 51 12843
subst 12731 12736 12733 12839 12844
subst 12731 12733 12723 12734 12845
refl 12727
law 12847
subst 12730 12726 12723 12846 12848
+ 12713 1
+ 5 12840
= 12850 12851
spec 22 12695 9287
spec 12852 51 12853
subst 12722 12727 12724 12849 12854
subst 12722 12724 12697 12725 12855
refl 12718
law 12857
subst 12721 12717 12697 12856 12858
+ 12714 1
+ 51 12850
= 12860 12861
spec 1924 12696 1925
spec 12862 51 12863
subst 12716 12718 12698 12859 12864
s 12697
= 1 12715
+ 12697 0
s 12868
+ 12714 0
s 12870
= 12871 193
add0 12697
law 12873
refl 12869
law 12875
subst 12872 12868 12697 12874 12876
addS 12697 0
law 12878
subst 12716 12869 12866 12877 12879
refl 12707
law 12881
subst 12867 12707 12866 12880 12882
= 12704 193
= 12703 1
+ 1 12682
+ 1 12886
+ 51 12887
* 341 12888
+ 5 879
+ 5 12890
+ 51 12891
* 1920 12892
= 12893 1
+ 1 12692
+ 12888 12895
+ 5 12709
+ 12892 12897
= 12898 1
+ 12887 12895
+ 51 12900
+ 12891 12897
+ 51 12902
= 12903 341
= 12902 1
+ 12886 12895
+ 1 12906
+ 12890 12897
+ 5 12908
= 12909 8
= 12908 1
+ 12682 12895
+ 1 12912
+ 879 12897
+ 5 12914
= 12915 8
+ 879 8
+ 5 12753
= 12917 12918
spec 12760 1 12761
spec 12919 12692 12920
refl 12913
law 12922
subst 12916 12912 12694 12921 12923
+ 12890 1
= 12925 12918
spec 22 12682 9287
spec 12926 12895 12927
subst 12911 12913 12695 12924 12928
refl 12907
law 12930
subst 12910 12906 12695 12929 12931
+ 12891 1
+ 5 12925
= 12933 12934
spec 22 12886 9287
spec 12935 12895 12936
subst 12905 12907 12696 12932 12937
refl 12901
law 12939
subst 12904 12900 12696 12938 12940
+ 12892 1
+ 51 12933
= 12942 12943
spec 1924 12887 1925
spec 12944 12895 12945
subst 12899 12901 12697 12941 12946
* 51 12888
* 1 12888
+ 12948 12949
* 51 12892
* 5 12892
+ 12951 12952
= 12953 1
+ 12888 12949
+ 12892 12952
= 12956 12942
= 12952 1
* 1 12887
+ 52 12959
* 5 12891
+ 9337 12961
= 12962 1
+ 1 12959
+ 5 12961
= 12965 8
= 12961 1
* 1 12886
+ 12682 12968
* 5 12890
+ 879 12970
= 12971 12753
* 5 8
+ 879 59
= 12973 12974
spec 73 1 9391
spec 12975 12682 12976
refl 12969
law 12978
subst 12972 12968 12691 12977 12979
spec 12975 12886 12976
subst 12967 12969 12692 12980 12981
refl 12964
law 12983
subst 12966 12959 12692 12982 12984
+ 1 12961
= 12962 12986
refl 12960
law 12988
subst 12987 52 1 9399 12989
subst 12963 12964 12895 12985 12990
spec 9406 12887 9407
subst 12958 12960 12895 12991 12992
refl 12955
law 12994
subst 12957 12949 12895 12993 12995
+ 1 12952
= 12953 12997
= 12951 1
* 51 12887
+ 4726 13000
* 51 12891
+ 4726 13002
= 13003 1
+ 51 13000
+ 51 13002
= 13006 341
= 13002 1
* 51 12886
+ 55 13009
* 51 12890
+ 342 13011
= 13012 1
+ 1 13009
+ 5 13011
= 13015 8
= 13011 1
* 51 12682
+ 55 13018
* 51 879
+ 342 13020
= 13021 1
+ 1 13018
+ 5 13020
= 13024 8
spec 56 12682 1608
refl 13023
law 13027
subst 13025 13018 12682 13026 13028
+ 1 13020
= 13021 13030
refl 13019
law 13032
subst 13031 55 1 9899 13033
subst 13022 13023 12886 13029 13034
spec 4868 1 4869
spec 4867 12682 13036
subst 13017 13019 12886 13035 13037
refl 13014
law 13039
subst 13016 13009 12886 13038 13040
+ 1 13011
= 13012 13042
refl 13010
law 13044
subst 13043 55 1 9899 13045
subst 13013 13014 12887 13041 13046
spec 4867 12886 13036
subst 13008 13010 12887 13047 13048
refl 13005
law 13050
subst 13007 13000 12887 13049 13051
+ 1 13002
= 13003 13053
refl 13001
law 13055
subst 13054 4726 51 4822 13056
subst 13004 13005 12888 13052 13057
spec 4864 12887 4870
subst 12999 13001 12888 13058 13059
refl 12950
law 13061
subst 12998 12948 12888 13060 13062
subst 12954 12955 12896 12996 13063
spec 4888 1 4889
spec 4887 12888 13065
subst 12894 12950 12896 13064 13066
subst 12894 12896 12697 12947 13067
* 341 12699
* 1920 12702
= 13070 4885
= 12702 1
* 341 341
* 1920 1920
= 13074 1
+ 341 12886
spec 1923 12886 11930
* 1 341
+ 4862 13078
* 51 1920
* 5 1920
+ 13080 13081
= 13082 1
+ 341 13078
+ 1920 13081
= 13085 1921
= 13081 1
+ 52 12682
+ 9337 879
+ 1 879
= 13089 13090
refl 13088
law 13092
subst 13091 52 1 9399 13093
spec 9406 1 9407
subst 13087 13088 12886 13094 13095
refl 13084
law 13097
subst 13086 13078 12886 13096 13098
+ 1 13081
= 13082 13100
= 13080 1
+ 4726 342
= 13103 1
+ 51 55
+ 51 342
= 13106 341
refl 13105
law 13108
subst 13107 55 1 9899 13109
+ 1 342
= 13103 13111
refl 4863
law 13113
subst 13112 4726 51 4822 13114
subst 13104 13105 341 13110 13115
spec 4864 1 4870
subst 13102 4863 341 13116 13117
refl 13079
law 13119
subst 13101 4862 341 13118 13120
subst 13083 13084 13076 13099 13121
spec 4887 341 13065
subst 13075 13079 13076 13122 13123
subst 13075 13076 12888 13077 13124
* 341 193
* 1920 6
= 13127 4885
refl 13126
law 13129
subst 13128 193 341 11951 13130
* 1 6
= 12702 13132
refl 12699
law 13134
subst 13133 193 341 11951 13135
subst 13072 13126 13073 13131 13136
subst 13072 13073 12888 13125 13137
refl 13069
law 13139
subst 13071 12699 12888 13138 13140
* 1 12702
= 12703 13142
refl 12700
law 13144
subst 13143 193 341 11951 13145
subst 12885 13069 12889 13141 13146
subst 12885 12889 12697 13068 13147
refl 12701
law 13149
subst 12884 12700 12697 13148 13150
subst 12706 12866 12707 12883 13151
subst 12706 12707 12698 12865 13152
subst 12705 12701 12698 13153 13150
+ 51 12886
* 1918 13155
+ 51 1920
+ 51 12890
* 13157 13158
= 13159 1
+ 1 12895
+ 51 13161
+ 13155 13162
+ 5 12897
+ 51 13164
+ 13158 13165
= 13166 1
+ 12886 13162
+ 51 13168
+ 12890 13165
+ 51 13170
= 13171 341
= 13170 1
+ 12682 13162
+ 1 13174
+ 879 13165
+ 5 13176
= 13177 8
= 13176 1
+ 12682 13161
+ 51 13180
+ 879 13164
+ 51 13182
= 13183 341
= 13182 1
spec 12919 12895 12920
subst 13185 12913 12695 12924 13186
refl 13181
law 13188
subst 13184 13180 12695 13187 13189
spec 12755 13161 12762
subst 13179 13181 12723 13190 13191
refl 13175
law 13193
subst 13178 13174 12723 13192 13194
spec 12926 13162 12927
subst 13173 13175 12724 13195 13196
subst 13173 12724 12697 12725 13197
refl 13169
law 13199
subst 13172 13168 12697 13198 13200
+ 13158 1
+ 51 12925
= 13202 13203
spec 1924 12886 1925
spec 13204 13162 13205
subst 13167 13169 12698 13201 13206
* 51 13155
* 341 13155
+ 13208 13209
* 51 13158
* 1920 13158
+ 13211 13212
= 13213 1
+ 13155 13209
+ 13158 13212
= 13216 13202
= 13212 1
+ 1 12691
+ 13155 13219
+ 5 12708
+ 13158 13221
= 13222 1
+ 12886 13219
+ 51 13224
+ 12890 13221
+ 51 13226
= 13227 341
= 13226 1
+ 12682 13219
+ 1 13230
+ 879 13221
+ 5 13232
= 13233 8
spec 12919 12691 12920
refl 13231
law 13236
subst 13234 13230 12895 13235 13237
spec 12926 13219 12927
subst 13229 13231 13161 13238 13239
refl 13225
law 13241
subst 13228 13224 13161 13240 13242
spec 13204 13219 13205
subst 13223 13225 13162 13243 13244
* 1 13155
+ 13208 13246
* 5 13158
+ 13211 13248
= 13249 1
+ 13155 13246
+ 13158 13248
= 13252 13202
= 13248 1
+ 52 12968
+ 9337 12970
= 13256 1
+ 1 12968
+ 5 12970
= 13259 8
refl 13258
law 13261
subst 13260 12968 12691 12977 13262
+ 1 12970
= 13256 13264
refl 13255
law 13266
subst 13265 52 1 9399 13267
subst 13257 13258 13219 13263 13268
spec 9406 12886 9407
subst 13254 13255 13219 13269 13270
refl 13251
law 13272
subst 13253 13246 13219 13271 13273
+ 1 13248
= 13249 13275
= 13211 1
+ 4726 13009
+ 4726 13011
= 13279 1
+ 51 13009
+ 51 13011
= 13282 341
refl 13281
law 13284
subst 13283 13009 12886 13038 13285
= 13279 13042
refl 13278
law 13288
subst 13287 4726 51 4822 13289
subst 13280 13281 13155 13286 13290
spec 4864 12886 4870
subst 13277 13278 13155 13291 13292
refl 13247
law 13294
subst 13276 13208 13155 13293 13295
subst 13250 13251 13220 13274 13296
spec 4887 13155 13065
subst 13218 13247 13220 13297 13298
subst 13218 13220 13162 13245 13299
refl 13215
law 13301
subst 13217 13209 13162 13300 13302
+ 1 13212
= 13213 13304
refl 13210
law 13306
subst 13305 13208 13155 13293 13307
subst 13214 13215 13163 13303 13308
* 13157 1
+ 55 4885
= 13310 13311
spec 4888 341 4889
spec 13312 13155 13313
subst 13160 13210 13163 13309 13314
subst 13160 13163 12698 13207 13315
* 193 1
s 13317
* 1918 13318
* 13157 12688
= 13320 13310
= 12688 1
+ 12886 51
+ 12890 51
= 13324 1
+ 51 12682
+ 1 13326
spec 10804 12682 10806
+ 12682 51
+ 1 13329
+ 879 51
+ 5 13331
= 13332 8
= 12753 13090
spec 15 12682 1608
spec 13334 51 13335
refl 13330
law 13337
subst 13333 13329 13326 13336 13338
spec 12926 51 12927
subst 13325 13330 13327 13339 13340
subst 13325 13327 13155 13328 13341
s 12886
= 1 13324
+ 12886 0
s 13345
+ 12890 0
s 13347
= 13348 193
add0 12886
law 13350
refl 13346
law 13352
subst 13349 13345 12886 13351 13353
addS 12886 0
law 13355
subst 13325 13346 13343 13354 13356
refl 13323
law 13358
subst 13344 13323 13343 13357 13359
= 12688 193
= 12687 1
* 341 1
* 1920 5
= 13364 1
+ 55 12682
+ 342 879
= 13367 13090
refl 13366
law 13369
subst 13368 55 1 9899 13370
spec 4887 1 13065
subst 13365 13366 12886 13371 13372
= 12687 64
refl 13317
law 13375
subst 13374 193 341 11951 13376
subst 13362 13363 12886 13373 13377
refl 13318
law 13379
subst 13361 13317 12886 13378 13380
subst 13322 13343 13323 13360 13381
subst 13322 13323 13155 13342 13382
refl 13319
law 13384
subst 13321 13318 13155 13383 13385
* 1 12688
= 12689 13387
s 193
= 3280 1
+ 341 51
+ 1920 51
= 13392 1
+ 51 4939
+ 51 11905
= 13395 341
refl 13394
law 13397
subst 13396 4939 341 11935 13398
spec 1923 51 11930
subst 13393 13394 1918 13399 13400
s 341
= 1 13392
+ 341 0
s 13404
+ 1920 0
s 13406
= 13407 193
add0 341
law 13409
refl 13405
law 13411
subst 13408 13404 341 13410 13412
addS 341 0
law 13414
subst 13393 13405 13402 13413 13415
refl 13391
law 13417
subst 13403 13391 13402 13416 13418
= 3280 193
refl 13389
law 13421
subst 13420 193 341 11951 13422
subst 13390 13402 13391 13419 13423
subst 13390 13391 1918 13401 13424
* 13389 13318
refl 13426
law 13427
subst 13388 13389 1918 13425 13428
subst 12690 13319 13156 13386 13429
subst 12690 13156 12698 13316 13430
subst 12690 12698 12701 13154 13431
subst 12685 193 5 12686 13432
mp 12678 12679 13433
intro 13434
mp 12675 1608 13435
intro 13436
gen 13437
mp 196 12668 13438
intro 13439
dne 13440
intro 13441
gen 13442
mp 887 12666 13443
intro 13444
spec 198 1 1608
= 0 1
imp 13447 89
imp 823 13448
spec 189 0 1608
spec 13449 1 13450
mp 823 13451 1608
subst 3379 1 0 1608 3383
mp 13447 13452 13453
intro 13454
mp 192 13446 13455
intro 13456
gen 13457
mp 878 13445 13458
intro 13459
= 8 246
imp 13461 89
all 13462
imp 13463 89
imp 13464 862
imp 823 13465
all 13466
imp 13467 866
imp 13468 89
imp 13469 89
imp 823 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 874 13475
all 13476
= 8 0
imp 13478 89
all 13479
imp 13480 89
imp 13481 862
imp 823 13482
all 13483
imp 13484 200
imp 13485 89
imp 13486 89
imp 823 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
ind 874
= 59 168
imp 13494 89
all 13495
imp 13496 89
imp 13481 13497
imp 823 13498
all 13499
imp 102 89
imp 13500 13501
imp 13502 89
imp 13503 89
imp 490 13504
imp 13505 89
spec 13490 193 1608
mp 490 1608 11871
= 341 0
imp 13509 89
all 13510
imp 13511 89
spec 181 0 1608
spec 2787 0 3393
mp 823 13514 1608
mp 13481 13515 1608
mp 13512 13513 13516
intro 13517
dne 13518
intro 13519
intro 13520
gen 13521
mp 13500 1608 13522
mp 102 13523 8620
intro 13524
mp 13503 13508 13525
intro 13526
mp 13506 13507 13527
intro 13528
mp 13492 13493 13529
= 8 223
imp 13531 89
all 13532
imp 13533 89
imp 13534 862
imp 823 13535
all 13536
imp 1079 89
imp 13537 13538
imp 13539 89
imp 13540 89
imp 823 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
* 5 168
= 341 13547
imp 13548 89
all 13549
imp 13550 89
* 17 246
= 59 13552
imp 13553 89
all 13554
imp 13555 89
imp 13464 13556
imp 823 13557
all 13558
= 113 13547
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13559 13564
imp 13565 89
imp 13566 89
imp 13551 13567
imp 13568 89
spec 13544 13132 1608
= 341 168
imp 13571 89
all 13572
imp 13573 89
spec 830 1 1608
spec 829 6 13575
mp 823 13576 1608
spec 490 5 1608
mp 13574 13577 13578
mp 13551 1608 13579
= 1 168
imp 13581 89
= 70 112
imp 13583 89
all 13584
imp 13585 89
= 70 148
imp 13587 89
all 13588
imp 13589 89
imp 13586 13590
spec 843 1 1608
spec 842 5 13592
spec 13591 168 13593
imp 903 951
imp 823 13595
spec 13596 1 1608
mp 823 13597 1608
spec 845 17 11183
spec 209 168 11181
mp 13464 13600 1608
mp 13582 13601 1608
mp 263 13599 13602
mp 858 13598 13603
mp 862 13594 13604
mp 13556 1608 13605
intro 13606
= 64 13547
spec 13554 5 1608
= 11304 13552
subst 3379 1 168 1608 3383
* 1 246
= 251 13612
spec 66 168 1608
spec 13613 5 13614
subst 13610 168 1 13611 13615
mp 13608 13609 13616
intro 13617
mp 13556 1608 13618
intro 13619
mp 13582 13607 13620
intro 13621
dne 13622
intro 13623
intro 13624
gen 13625
mp 13559 1608 13626
= 8 13547
imp 13628 89
all 13629
imp 13630 89
spec 7702 1 7703
spec 8798 13132 13632
mp 121 13633 1608
spec 853 1 1608
spec 852 6 13635
mp 13574 13636 13578
mp 13631 13634 13637
mp 13563 13627 13638
intro 13639
mp 13566 13580 13640
intro 13641
mp 13569 13570 13642
intro 13643
intro 13644
mp 121 1608 1608
intro 13646
intro 13647
mp 867 1608 13648
intro 13649
dne 13650
mp 121 13645 13651
intro 13652
mp 865 1608 1608
intro 13654
intro 13655
mp 867 1608 13656
intro 13657
dne 13658
mp 865 13653 13659
intro 13660
mp 868 1608 1608
intro 13662
intro 13663
mp 870 1608 13664
intro 13665
dne 13666
mp 868 13661 13667
intro 13668
mp 870 1608 7873
intro 13670
dne 13671
mp 823 13669 13672
intro 13673
mp 871 13674 1608
mp 13546 1608 13675
intro 13676
gen 13677
mp 873 1608 13678
intro 13679
dne 13680
intro 13681
gen 13682
mp 13477 13530 13683
gen 13684
mp 876 13460 13685
intro 13686
+ 9340 1
= 13688 69
imp 13689 89
all 13690
imp 13691 89
= 25 9340
imp 13693 89
all 13694
imp 13695 89
= 113 10182
imp 13697 89
all 13698
imp 13699 89
+ 10182 1
= 13701 5
imp 13702 89
all 13703
imp 13704 89
imp 13705 121
imp 13700 13706
spec 8799 9337 8800
spec 13707 59 13708
= 5 9337
spec 2755 9337 2756
= 1 9340
refl 9337
law 13713
subst 13712 9337 5 9363 13714
mp 13710 13711 13715
mp 13696 13709 13716
= 13701 148
imp 13718 89
all 13719
imp 13720 89
imp 823 13721
imp 10990 13722
= 147 10193
imp 13724 89
all 13725
imp 13726 89
imp 108 13727
imp 2928 13728
all 13729
= 2929 112
imp 13731 89
all 13732
imp 13733 89
* 225 17
+ 13735 1
= 13736 148
imp 13737 89
all 13738
imp 13739 89
imp 108 13740
imp 13734 13741
all 13742
all 13743
spec 157 5 1608
spec 13744 5 13745
spec 13730 51 13746
spec 13723 1 13747
mp 2386 13748 7906
mp 823 13749 1608
mp 13692 13717 13750
intro 13751
gen 13752
gen 13753
mp 854 13687 13754
intro 13755
+ 2186 1
= 13757 11905
imp 13758 89
all 13759
imp 13760 89
= 10061 18
imp 13762 89
all 13763
imp 13764 89
imp 13765 8796
all 13766
spec 166 5 1608
spec 13767 1 13768
spec 164 51 13769
= 169 11905
imp 13771 89
all 13772
imp 13773 89
= 13757 168
imp 13775 89
all 13776
imp 13777 89
+ 2188 1
= 13779 246
imp 13780 89
all 13781
imp 13782 89
= 13779 5
imp 13784 89
all 13785
imp 13786 89
imp 7969 13787
imp 13783 13788
+ 2857 1
= 13790 17
imp 13791 89
all 13792
imp 13793 89
= 13790 5
imp 13795 89
all 13796
imp 13797 89
imp 108 13798
imp 13794 13799
all 13800
spec 125 11905 1608
spec 13801 6 13802
spec 13789 4939 13803
= 11905 6
imp 11908 13787
spec 110 11905 1608
spec 13806 6 13807
refl 6
law 13809
subst 13581 6 1920 11923 13810
subst 11908 1920 6 13811 11906
mp 13805 13808 13812
mp 13778 13804 13813
= 7 11905
imp 13815 89
all 13816
imp 13817 89
= 419 168
imp 13819 89
all 13820
imp 13821 89
imp 186 7969
imp 13822 13823
spec 7978 193 7979
spec 13824 4939 13825
mp 173 13826 1608
= 193 4939
imp 11933 186
spec 110 193 1608
spec 13829 4939 13830
subst 11936 4939 341 11935 11949
subst 11933 341 4939 13832 11951
mp 13828 13831 13833
mp 13818 13827 13834
mp 13774 13814 13835
mp 13761 13770 13836
intro 13837
gen 13838
gen 13839
mp 847 13756 13840
intro 13841
= 9840 888
imp 13843 89
all 13844
imp 13845 89
* 112 64
= 13847 69
spec 13844 64 1608
* 127 9993
= 13850 1
* 832 5
* 10193 17
= 13853 11304
refl 13852
law 13855
subst 13854 832 17 1608 13856
= 1 13853
spec 10682 1 10683
spec 10228 5 13859
subst 13858 13852 13847 13860 13856
subst 13851 13852 69 13857 13861
mp 13848 13849 13862
intro 13863
mp 13846 1608 13864
intro 13865
gen 13866
mp 835 1608 13867
intro 13868
dne 13869
intro 13870
gen 13871
gen 13872
gen 13873
mp 844 13842 13874
intro 13875
+ 4726 1
= 13877 69
imp 13878 89
all 13879
imp 13880 89
= 341 4726
imp 13882 89
all 13883
imp 13884 89
= 13877 5
imp 13886 89
all 13887
imp 13888 89
imp 13889 823
imp 13885 13890
spec 2788 4726 2789
spec 13891 59 13892
= 51 4726
= 51 1
imp 13895 823
spec 110 51 1608
spec 13896 4726 13897
= 1 4726
refl 4726
law 13900
subst 13899 4726 51 4822 13901
mp 13894 13898 13902
mp 13885 13893 13903
= 13877 148
imp 13905 89
all 13906
imp 13907 89
imp 823 13908
imp 1013 13909
= 8864 10193
imp 13911 89
all 13912
imp 13913 89
imp 108 13914
imp 899 13915
all 13916
spec 8879 5 8880
spec 13917 51 13918
spec 13910 1 13919
mp 819 13920 1608
mp 823 13921 1608
mp 13881 13904 13922
intro 13923
intro 13924
gen 13925
gen 13926
mp 831 13876 13927
intro 13928
imp 452 4708
all 13930
all 13931
all 13932
imp 4685 89
imp 13933 13934
imp 13935 89
imp 13936 89
imp 4685 13937
imp 13938 89
imp 13939 89
imp 4678 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
spec 813 1340 1608
imp 452 4802
all 13947
all 13948
all 13949
imp 4755 89
imp 13950 13951
imp 13952 89
imp 13953 89
imp 4755 13954
imp 13955 89
imp 13956 89
imp 4740 13957
imp 13958 89
spec 13943 51 1608
= 4998 51
imp 13961 89
all 13962
imp 13963 89
imp 823 5006
imp 13964 13965
spec 5020 51 5022
spec 13966 168 13967
mp 452 13968 1608
mp 8849 13969 8884
mp 4992 4993 13970
intro 13971
dne 13972
intro 13973
intro 13974
intro 13975
gen 13976
gen 13977
gen 13978
mp 13950 1608 13979
mp 4755 13980 4987
intro 13981
mp 13953 4988 13982
intro 13983
mp 13956 4915 13984
intro 13985
mp 13959 13960 13986
intro 13987
mp 13945 13946 13988
intro 13989
mp 815 13929 13990
intro 13991
spec 798 1 1608
mp 724 1608 1608
intro 13994
intro 13995
mp 797 13993 13996
intro 13997
dne 13998
gen 13999
mp 800 13992 14000
intro 14001
imp 3092 104
imp 3425 14003
all 14004
all 14005
imp 14006 89
imp 795 14007
imp 14008 89
imp 798 14009
all 14010
imp 446 104
imp 3502 14012
all 14013
all 14014
imp 483 104
imp 4560 14016
all 14017
all 14018
imp 14019 89
imp 14015 14020
imp 14021 89
ind 798
spec 447 1 1608
mp 446 14024 1608
subst 3379 1 0 14025 3383
mp 3502 3503 1608
subst 2754 0 1 14026 14027
intro 14028
intro 14029
gen 14030
gen 14031
mp 14015 1608 14032
spec 485 5 1608
mp 4560 14034 1608
subst 2754 51 1 3384 14035
intro 14036
intro 14037
gen 14038
gen 14039
mp 14019 14033 14040
intro 14041
mp 14022 14023 14042
mp 795 1608 1608
intro 14044
intro 14045
mp 797 1608 14046
intro 14047
dne 14048
mp 795 1608 14049
= 112 8
imp 14051 89
imp 3709 14052
imp 14053 89
imp 14054 89
imp 5170 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 3817 640
imp 14063 89
imp 14064 89
imp 3779 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 1523 14073
spec 653 17 1608
spec 14074 5 14075
mp 3425 14076 1608
= 112 17
= 375 5830
imp 14079 89
all 14080
imp 14081 89
imp 14082 414
all 14083
all 14084
all 14085
* 599 5
s 14087
= 224 14088
imp 14089 89
all 14090
imp 14091 89
* 1 14088
+ 14093 127
= 17 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14092 14099
imp 14100 89
imp 14101 89
imp 14086 14102
imp 14103 89
imp 14104 89
imp 373 14105
imp 14106 89
imp 14107 89
imp 356 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
= 375 5831
imp 14117 89
all 14118
imp 14119 89
imp 14120 414
all 14121
all 14122
all 14123
* 1484 5
s 14125
= 419 14126
imp 14127 89
all 14128
imp 14129 89
* 1 14126
+ 14131 112
= 17 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 14130 14137
imp 14138 89
imp 14139 89
imp 14124 14140
imp 14141 89
imp 14142 89
imp 373 14143
imp 14144 89
imp 14145 89
imp 356 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
= 127 8
imp 14155 89
imp 14154 14156
imp 14157 89
imp 14158 89
imp 14116 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
= 1429 3185
imp 14167 89
all 14168
imp 14169 89
+ 3190 225
= 17 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14170 14176
imp 14177 89
imp 14178 89
imp 3182 14179
imp 14180 89
imp 14181 89
imp 373 14182
imp 14183 89
imp 14184 89
imp 356 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
= 375 6285
imp 14194 89
all 14195
imp 14196 89
imp 14197 414
all 14198
all 14199
all 14200
* 3135 5
s 14202
= 224 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 127
= 17 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
imp 14216 89
imp 14201 14217
imp 14218 89
imp 14219 89
imp 373 14220
imp 14221 89
imp 14222 89
imp 356 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 6290 414
all 14232
all 14233
all 14234
* 3174 5
s 14236
= 419 14237
imp 14238 89
all 14239
imp 14240 89
* 1 14237
+ 14242 112
= 17 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14241 14248
imp 14249 89
imp 14250 89
imp 14235 14251
imp 14252 89
imp 14253 89
imp 373 14254
imp 14255 89
imp 14256 89
imp 356 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 640
imp 14266 89
imp 14267 89
imp 14231 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 3648 14276
spec 653 127 1608
spec 14277 17 14278
mp 14193 14279 1608
= 127 112
= 225 127
= 1289 1
subst 8650 127 8 1608 8652
= 2191 18
= 2829 14088
imp 14286 89
all 14287
imp 14288 89
+ 14093 567
= 17 14290
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 14289 14295
imp 14296 89
imp 14297 89
imp 14086 14298
imp 14299 89
imp 14300 89
imp 373 14301
imp 14302 89
imp 14303 89
imp 356 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
= 3038 14203
imp 14313 89
all 14314
imp 14315 89
+ 14208 515
= 17 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 14316 14322
imp 14323 89
imp 14324 89
imp 14201 14325
imp 14326 89
imp 14327 89
imp 373 14328
imp 14329 89
imp 14330 89
imp 356 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
= 419 14203
imp 14340 89
all 14341
imp 14342 89
+ 14208 112
= 17 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14343 14349
imp 14350 89
imp 14351 89
imp 14201 14352
imp 14353 89
imp 14354 89
imp 373 14355
imp 14356 89
imp 14357 89
imp 356 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 8450
imp 14339 14367
= 375 6408
imp 14369 89
all 14370
imp 14371 89
imp 14372 414
all 14373
all 14374
all 14375
* 3581 5
s 14377
= 224 14378
imp 14379 89
all 14380
imp 14381 89
* 1 14378
+ 14383 127
= 17 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14382 14389
imp 14390 89
imp 14391 89
imp 14376 14392
imp 14393 89
imp 14394 89
imp 373 14395
imp 14396 89
imp 14397 89
imp 356 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
= 419 14378
imp 14407 89
all 14408
imp 14409 89
+ 14383 112
= 17 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 14418 89
imp 14376 14419
imp 14420 89
imp 14421 89
imp 373 14422
imp 14423 89
imp 14424 89
imp 356 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 104
imp 14406 14434
all 14435
all 14436
= 375 6409
imp 14438 89
all 14439
imp 14440 89
imp 14441 414
all 14442
all 14443
all 14444
* 3582 5
s 14446
= 224 14447
imp 14448 89
all 14449
imp 14450 89
* 1 14447
+ 14452 127
= 17 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14451 14458
imp 14459 89
imp 14460 89
imp 14445 14461
imp 14462 89
imp 14463 89
imp 373 14464
imp 14465 89
imp 14466 89
imp 356 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
= 419 14447
imp 14476 89
all 14477
imp 14478 89
+ 14452 112
= 17 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
imp 14479 14485
imp 14486 89
imp 14487 89
imp 14445 14488
imp 14489 89
imp 14490 89
imp 373 14491
imp 14492 89
imp 14493 89
imp 356 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 104
imp 14475 14503
all 14504
all 14505
imp 14506 89
imp 14437 14507
mp 14437 1608 1608
intro 14509
intro 14510
mp 14508 1608 14511
intro 14512
dne 14513
spec 14436 112 14514
spec 14368 5 14515
mp 14312 14516 1608
mp 14116 14517 1608
refl 112
law 14519
subst 11137 112 5 14518 14520
= 25 18
= 1429 14126
imp 14523 89
all 14524
imp 14525 89
+ 14131 225
= 17 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14526 14532
imp 14533 89
imp 14534 89
imp 14124 14535
imp 14536 89
imp 14537 89
imp 373 14538
imp 14539 89
imp 14540 89
imp 356 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
= 2829 14237
imp 14550 89
all 14551
imp 14552 89
+ 14242 567
= 17 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14561 89
imp 14235 14562
imp 14563 89
imp 14564 89
imp 373 14565
imp 14566 89
imp 14567 89
imp 356 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14265 6638
imp 14576 14577
mp 14506 1608 1608
intro 14579
intro 14580
mp 14508 1608 14581
intro 14582
dne 14583
spec 14505 17 14584
spec 14578 1 14585
mp 14549 14586 1608
mp 14154 14587 1608
subst 2983 17 1 14588 3288
refl 8
law 14590
subst 14522 1 17 14589 14591
subst 14285 5 112 14521 14592
subst 14283 8 127 14284 14593
subst 6759 6666 127 14594 1608
intro 14595
mp 14155 1608 1608
intro 14597
intro 14598
mp 14157 1608 14599
intro 14600
dne 14601
mp 14155 14596 14602
intro 14603
mp 14154 1608 1608
intro 14605
intro 14606
mp 14157 1608 14607
intro 14608
dne 14609
mp 14154 14604 14610
intro 14611
mp 14158 1608 1608
intro 14613
intro 14614
mp 14160 1608 14615
intro 14616
dne 14617
mp 14158 14612 14618
intro 14619
mp 14116 1608 1608
intro 14621
intro 14622
mp 14160 1608 14623
intro 14624
dne 14625
mp 14116 14620 14626
intro 14627
mp 14161 14628 1608
mp 14282 1608 14629
intro 14630
gen 14631
mp 14163 1608 14632
intro 14633
dne 14634
mp 14281 1608 14635
intro 14636
gen 14637
mp 14166 14280 14638
intro 14639
dne 14640
intro 14641
mp 14051 1608 1608
intro 14643
intro 14644
mp 14053 1608 14645
intro 14646
dne 14647
mp 14051 14642 14648
intro 14649
mp 3709 1608 1608
intro 14651
intro 14652
mp 14053 1608 14653
intro 14654
dne 14655
mp 3709 14650 14656
intro 14657
mp 14054 1608 1608
intro 14659
intro 14660
mp 14056 1608 14661
intro 14662
dne 14663
mp 14054 14658 14664
intro 14665
mp 5170 1608 1608
intro 14667
intro 14668
mp 14056 1608 14669
intro 14670
dne 14671
mp 5170 14666 14672
intro 14673
mp 14057 14674 1608
mp 14078 1608 14675
intro 14676
gen 14677
mp 14059 1608 14678
intro 14679
dne 14680
mp 37 1608 14681
intro 14682
gen 14683
mp 14062 14077 14684
intro 14685
dne 14686
intro 14687
intro 14688
gen 14689
gen 14690
mp 14006 14050 14691
intro 14692
intro 14693
gen 14694
mp 14011 14043 14695
mp 799 14002 14696
intro 14697
imp 14062 89
imp 3817 14156
imp 14700 89
imp 14701 89
imp 3779 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
= 225 8
imp 14711 89
imp 14154 14712
imp 14713 89
imp 14714 89
imp 14116 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
* 608 112
s 14724
= 7 14725
imp 14726 89
all 14727
imp 14728 89
* 1 14725
+ 14730 5
= 127 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14729 14736
imp 14737 89
imp 14738 89
all 14739
imp 1188 89
all 14741
imp 14742 89
= 567 285
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 283 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
all 14753
spec 513 17 1608
spec 14754 5 14755
spec 14743 223 14756
= 567 8
imp 14758 89
imp 14265 14759
imp 14760 89
imp 14761 89
imp 14231 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
= 1429 14088
imp 14771 89
all 14772
imp 14773 89
+ 14093 225
= 17 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14774 14780
imp 14781 89
imp 14782 89
imp 14086 14783
imp 14784 89
imp 14785 89
imp 373 14786
imp 14787 89
imp 14788 89
imp 356 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
= 225 25
imp 14798 89
imp 14154 14799
imp 14800 89
imp 14801 89
imp 14797 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
spec 14768 5 1608
spec 14805 1 1608
= 225 349
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 347 14814
imp 14815 89
= 225 366
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 364 14821
imp 14822 89
= 655 314
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 312 14828
imp 14829 89
= 655 387
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 385 14835
imp 14836 89
= 655 405
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 403 14842
imp 14843 89
imp 14837 14844
imp 14830 14845
imp 3100 14846
all 14847
all 14848
all 14849
= 225 5054
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 5053 14855
imp 14856 89
imp 14857 89
imp 14850 14858
imp 14859 89
imp 14860 89
imp 14823 14861
imp 14862 89
imp 14863 89
imp 14816 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
spec 3777 112 1608
s 8831
= 341 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 0
= 127 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
* 357 112
s 14885
= 358 14886
imp 14887 89
all 14888
imp 14889 89
* 1 14886
+ 14891 51
= 127 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
= 169 7746
imp 14900 89
all 14901
imp 14902 89
+ 7751 17
= 515 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
* 374 567
s 14912
= 7 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 5
= 515 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
* 397 567
s 14927
= 396 14928
imp 14929 89
all 14930
imp 14931 89
* 1 14928
+ 14933 18
= 515 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
imp 14926 14941
imp 14911 14942
imp 562 14943
all 14944
all 14945
all 14946
* 568 112
s 14948
= 169 14949
imp 14950 89
all 14951
imp 14952 89
* 1 14949
+ 14954 17
= 127 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 14953 14960
imp 14961 89
imp 14962 89
imp 14947 14963
imp 14964 89
imp 14965 89
imp 14899 14966
imp 14967 89
imp 14968 89
imp 14884 14969
imp 14970 89
spec 14867 17 1608
mp 14884 1608 1608
mp 14899 1608 1608
= 4998 3174
imp 14975 89
all 14976
imp 14977 89
= 419 8233
imp 14979 89
all 14980
imp 14981 89
+ 8238 112
= 655 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14982 14988
imp 14989 89
* 526 515
s 14991
= 7 14992
imp 14993 89
all 14994
imp 14995 89
* 1 14992
+ 14997 5
= 655 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14996 15003
imp 15004 89
* 527 515
s 15006
= 5561 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 135
= 655 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
imp 15005 15020
imp 14990 15021
imp 14978 15022
= 5009 3582
imp 15024 89
all 15025
imp 15026 89
= 169 11996
imp 15028 89
all 15029
imp 15030 89
* 1 11996
+ 15032 17
= 558 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
* 734 655
s 15041
= 7 15042
imp 15043 89
all 15044
imp 15045 89
* 1 15042
+ 15047 5
= 558 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15046 15053
imp 15054 89
* 1249 655
s 15056
= 396 15057
imp 15058 89
all 15059
imp 15060 89
* 1 15057
+ 15062 18
= 558 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15061 15068
imp 15069 89
imp 15055 15070
imp 15040 15071
imp 15027 15072
all 15073
* 374 558
s 15075
= 7 15076
imp 15077 89
all 15078
imp 15079 89
* 1 15076
+ 15081 5
= 2604 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15080 15087
imp 15088 89
* 397 558
s 15090
= 396 15091
imp 15092 89
all 15093
imp 15094 89
* 1 15091
+ 15096 18
= 2604 15097
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15095 15102
imp 15103 89
imp 15089 15104
imp 9000 15105
imp 5836 15106
all 15107
all 15108
spec 15109 17 1608
spec 15074 5 15110
spec 15023 1 15111
= 5695 1484
imp 15113 89
all 15114
imp 15115 89
= 4998 2604
imp 15117 89
all 15118
imp 15119 89
+ 2604 1
= 15121 5
imp 15122 89
all 15123
imp 15124 89
imp 15125 5006
imp 15120 15126
spec 5020 655 5022
spec 15127 1237 15128
mp 562 15129 1608
= 6959 1484
imp 15131 89
all 15132
imp 15133 89
= 5695 599
imp 15135 89
all 15136
imp 15137 89
= 15121 3135
imp 15139 89
all 15140
imp 15141 89
= 6847 5
imp 15143 89
all 15144
imp 15145 89
imp 15146 15125
imp 15142 15147
+ 3580 1
= 15149 17
imp 15150 89
all 15151
imp 15152 89
= 15149 5
imp 15154 89
all 15155
imp 15156 89
imp 108 15157
imp 15153 15158
all 15159
spec 125 655 1608
spec 15160 725 15161
spec 15148 1237 15162
spec 102 655 1608
mp 15138 15163 15164
= 6959 599
imp 15166 89
all 15167
imp 15168 89
imp 15146 15146
imp 6879 15170
= 6852 17
imp 15172 89
all 15173
imp 15174 89
imp 108 6887
imp 15175 15176
all 15177
spec 125 725 1608
spec 15178 725 15179
spec 15171 1237 15180
spec 92 725 1608
mp 15169 15181 15182
spec 102 725 1608
mp 15134 15183 15184
mp 15134 15165 15185
mp 15116 15130 15186
mp 1488 15112 15187
mp 14911 15188 1608
mp 14926 15189 1608
intro 15190
intro 15191
intro 15192
gen 15193
gen 15194
gen 15195
mp 14947 1608 15196
mp 14962 15197 1608
intro 15198
mp 14965 14974 15199
intro 15200
mp 14968 14973 15201
intro 15202
mp 14971 14972 15203
intro 15204
mp 14869 14870 15205
intro 15206
mp 3779 1608 15207
imp 3139 14846
all 15209
all 15210
all 15211
= 169 3145
imp 15213 89
all 15214
imp 15215 89
+ 3150 17
= 225 15217
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 15216 15222
imp 15223 89
imp 15224 89
imp 15212 15225
imp 15226 89
imp 15227 89
imp 14823 15228
imp 15229 89
imp 15230 89
imp 14816 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
spec 3815 112 1608
imp 603 14943
all 15238
all 15239
all 15240
imp 15241 14739
imp 15242 89
imp 15243 89
imp 14899 15244
imp 15245 89
imp 15246 89
imp 14884 15247
imp 15248 89
spec 15234 17 1608
= 4998 3135
imp 15251 89
all 15252
imp 15253 89
imp 15146 5006
imp 15254 15255
spec 5020 725 5022
spec 15256 1237 15257
mp 603 15258 1608
mp 15134 15259 15184
mp 1488 15112 15260
mp 14911 15261 1608
mp 14926 15262 1608
intro 15263
intro 15264
intro 15265
gen 15266
gen 15267
gen 15268
mp 15241 1608 15269
mp 14738 15270 1608
intro 15271
mp 15243 14974 15272
intro 15273
mp 15246 14973 15274
intro 15275
mp 15249 15250 15276
intro 15277
mp 15236 15237 15278
intro 15279
mp 3817 1608 15280
* 1493 112
s 15282
= 396 15283
imp 15284 89
all 15285
imp 15286 89
* 1 15283
+ 15288 18
= 127 15289
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 15287 15294
imp 15295 89
= 1429 15283
imp 15297 89
all 15298
imp 15299 89
+ 15288 225
= 127 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15300 15306
imp 15307 89
* 3183 127
s 15309
= 2829 15310
imp 15311 89
all 15312
imp 15313 89
* 1 15310
+ 15315 567
= 225 15316
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 15314 15321
imp 15322 89
= 7 15310
imp 15324 89
all 15325
imp 15326 89
+ 15315 5
= 225 15328
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15327 15333
imp 15334 89
= 225 1
imp 15335 15336
imp 15323 15337
* 3591 225
s 15339
= 169 15340
imp 15341 89
all 15342
imp 15343 89
* 1 15340
+ 15345 17
= 567 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15344 15351
imp 15352 89
= 7 15340
imp 15354 89
all 15355
imp 15356 89
+ 15345 5
= 567 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 15365 104
imp 15353 15366
all 15367
imp 8014 104
imp 14911 15369
all 15370
all 15371
= 655 326
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 325 15377
imp 15378 89
imp 15379 104
imp 14830 15380
all 15381
all 15382
all 15383
spec 339 112 1608
spec 15384 17 15385
spec 15372 734 15386
spec 15368 127 15387
spec 15338 8 15388
mp 15308 15389 1608
+ 608 1
= 15391 608
imp 15392 89
all 15393
imp 15394 89
+ 517 1
= 15396 517
imp 15397 89
all 15398
imp 15399 89
* 516 127
s 15401
= 419 15402
imp 15403 89
all 15404
imp 15405 89
* 1 15402
+ 15407 112
= 225 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15406 15413
imp 15414 89
* 517 127
s 15416
= 7 15417
imp 15418 89
all 15419
imp 15420 89
* 1 15417
+ 15422 5
= 225 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15421 15428
imp 15429 89
= 5561 15310
imp 15431 89
all 15432
imp 15433 89
+ 15315 135
= 225 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 15434 15440
imp 15441 89
imp 15430 15442
imp 15415 15443
imp 15400 15444
+ 1237 1
= 15446 1237
imp 15447 89
all 15448
imp 15449 89
* 725 225
s 15451
= 169 15452
imp 15453 89
all 15454
imp 15455 89
* 1 15452
+ 15457 17
= 567 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15456 15463
imp 15464 89
* 1237 225
s 15466
= 7 15467
imp 15468 89
all 15469
imp 15470 89
* 1 15467
+ 15472 5
= 567 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15471 15478
imp 15479 89
= 396 15340
imp 15481 89
all 15482
imp 15483 89
+ 15345 18
= 567 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15484 15490
imp 15491 89
imp 15480 15492
imp 15465 15493
imp 15450 15494
all 15495
imp 1488 14943
all 15497
all 15498
spec 15499 225 1608
spec 15496 5 15500
spec 15445 1 15501
spec 92 734 1608
mp 15395 15502 15503
mp 14962 15504 1608
mp 14738 15505 1608
mp 15296 15390 15506
mp 14155 15281 15507
intro 15508
mp 14701 15208 15509
intro 15510
mp 14704 14809 15511
intro 15512
mp 14807 14808 15513
intro 15514
mp 14770 1608 15515
intro 15516
gen 15517
mp 14740 14757 15518
intro 15519
dne 15520
mp 14723 1608 15521
intro 15522
gen 15523
mp 5319 5333 15524
intro 15525
dne 15526
intro 15527
mp 542 1608 1608
intro 15529
intro 15530
mp 544 1608 15531
intro 15532
dne 15533
mp 542 15528 15534
intro 15535
mp 525 1608 1608
intro 15537
intro 15538
mp 544 1608 15539
intro 15540
dne 15541
mp 525 15536 15542
intro 15543
mp 545 1608 1608
intro 15545
intro 15546
mp 547 1608 15547
intro 15548
dne 15549
mp 545 15544 15550
intro 15551
mp 547 1608 7192
intro 15553
dne 15554
mp 373 15552 15555
intro 15556
mp 548 1608 1608
intro 15558
intro 15559
mp 550 1608 15560
intro 15561
dne 15562
mp 548 15557 15563
intro 15564
mp 550 1608 7208
intro 15566
dne 15567
mp 356 15565 15568
intro 15569
mp 551 15570 1608
mp 14710 1608 15571
intro 15572
gen 15573
mp 553 1608 15574
intro 15575
dne 15576
mp 14699 1608 15577
intro 15578
gen 15579
mp 556 1608 15580
intro 15581
dne 15582
intro 15583
gen 15584
gen 15585
mp 654 14698 15586
intro 15587
imp 301 89
all 15589
+ 990 5
= 15591 17
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 325 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
* 193 5
spec 502 15602 1608
spec 15601 17 15603
imp 333 89
all 15605
imp 15606 89
spec 15605 1 1608
= 15591 225
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 325 15613
imp 15614 89
imp 15615 333
* 916 1
+ 15617 5
= 15618 567
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 7561 15623
imp 15624 89
imp 15625 7944
all 15626
= 294 515
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 283 15632
imp 15633 89
= 515 285
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 283 15639
imp 15640 89
imp 15634 15641
all 15642
all 15643
spec 507 112 1608
spec 15644 17 15645
spec 15627 5 15646
spec 15616 1 15647
mp 301 15648 1608
mp 292 15608 15649
intro 15650
mp 15607 1608 15651
intro 15652
gen 15653
mp 15590 15604 15654
intro 15655
dne 15656
gen 15657
gen 15658
gen 15659
mp 514 15588 15660
intro 15661
mp 283 1608 1608
intro 15663
intro 15664
mp 300 1608 15665
intro 15666
dne 15667
mp 283 1608 15668
mp 298 1608 1608
intro 15670
intro 15671
mp 300 1608 15672
intro 15673
dne 15674
spec 316 1 1608
+ 8733 17
= 15677 42
= 990 313
spec 66 279 1608
spec 15679 1 15680
refl 294
law 15682
subst 15678 293 284 15681 15683
= 1 15677
subst 15685 294 127 1608 15683
subst 15336 294 285 15684 15686
mp 286 15676 15687
intro 15688
mp 318 1608 15689
intro 15690
gen 15691
mp 297 15675 15692
intro 15693
dne 15694
mp 289 15669 15695
intro 15696
intro 15697
gen 15698
gen 15699
gen 15700
gen 15701
mp 508 15662 15702
intro 15703
= 264 168
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 263 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 501 15714
all 15715
= 7 168
imp 15717 89
all 15718
imp 15719 89
+ 12669 5
= 15721 0
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15720 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
ind 501
+ 58 0
= 15733 0
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 490 15738
imp 15739 89
spec 15729 0 1608
* 193 0
+ 15742 0
= 15743 0
spec 15735 0 1608
* 6 0
+ 15746 0
= 15747 1
mul0 193
law 15749
add0 15742
law 15751
subst 15748 15742 0 15750 15752
mp 15744 15745 15753
intro 15754
mp 15737 13508 15755
intro 15756
mp 15740 15741 15757
intro 15758
mp 15731 15732 15759
+ 234 5
= 15761 246
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 10968 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
mp 495 1608 1608
intro 15772
intro 15773
mp 497 1608 15774
intro 15775
dne 15776
+ 12079 5
= 15778 223
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 11059 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
= 6 246
imp 15789 89
+ 5021 1
= 15791 223
imp 15792 89
all 15793
imp 15794 89
+ 234 168
= 15796 246
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
imp 15795 15801
imp 15802 89
spec 15786 6 1608
imp 11904 89
= 375 5
imp 15806 89
all 15807
imp 15808 89
imp 15805 15809
imp 7969 15810
spec 210 6 1608
spec 15811 246 15812
mp 7912 15813 1608
mp 15790 15814 1608
mp 15795 1608 15815
+ 251 6
= 15817 168
spec 15798 1 1608
+ 231 168
= 15820 1
s 264
+ 231 17
s 15823
= 15824 193
refl 15822
law 15826
subst 15825 264 17 1608 15827
addS 251 5
law 15829
subst 15821 15822 168 15828 15830
mp 15818 15819 15831
intro 15832
mp 15800 15816 15833
intro 15834
mp 15803 15804 15835
intro 15836
mp 15788 1608 15837
intro 15838
+ 234 0
= 15840 246
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 8853 15845
imp 15846 89
spec 15786 0 1608
spec 490 112 1608
mp 8853 1608 15849
* 246 193
+ 15851 0
= 15852 168
spec 15842 193 1608
* 223 6
+ 15855 0
= 15856 1
+ 251 246
+ 231 223
= 15859 1
+ 64 1
+ 64 168
= 15861 15862
= 1 223
subst 13581 6 246 1608 13810
refl 246
law 15866
subst 15864 246 6 15865 15867
+ 58 6
refl 15869
law 15870
subst 15863 6 246 15868 15871
subst 15860 15817 168 15831 15872
mulS 246 1
law 15874
add0 15851
law 15876
subst 15857 15851 15858 15875 15877
subst 15857 15858 168 15873 15878
mp 15853 15854 15879
intro 15880
mp 15844 15850 15881
intro 15882
mp 15847 15848 15883
intro 15884
mp 15788 1608 15885
intro 15886
mp 15790 15839 15887
intro 15888
dne 15889
mp 15788 1608 15890
intro 15891
gen 15892
mp 494 15777 15893
intro 15894
dne 15895
intro 15896
mp 263 1608 1608
intro 15898
intro 15899
mp 497 1608 15900
intro 15901
dne 15902
mp 263 15897 15903
mp 15771 1608 15904
intro 15905
gen 15906
mp 500 1608 15907
intro 15908
dne 15909
intro 15910
gen 15911
mp 15716 15760 15912
gen 15913
mp 503 15704 15914
intro 15915
imp 97 490
spec 175 0 1608
spec 15917 1 15918
mp 97 15919 3507
gen 15920
mp 491 15916 15921
intro 15922
= 5 51
= 17 51
= 224 5453
imp 15926 89
all 15927
imp 15928 89
+ 5458 127
= 112 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15929 15935
imp 15936 89
imp 6044 6638
imp 15937 15938
= 169 14886
imp 15940 89
all 15941
imp 15942 89
+ 14891 17
= 127 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15943 15949
imp 15950 89
= 7 14886
imp 15952 89
all 15953
imp 15954 89
+ 14891 5
= 127 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15955 15961
imp 15962 89
imp 15963 104
imp 15951 15964
all 15965
= 567 326
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 325 15971
imp 15972 89
imp 15973 104
imp 5895 15974
all 15975
all 15976
all 15977
spec 339 5 1608
spec 15978 1 15979
spec 337 51 15980
spec 15966 17 15981
spec 15939 51 15982
mp 468 15983 1608
mp 373 15984 1608
intro 15985
mp 468 1608 1608
intro 15987
intro 15988
mp 470 1608 15989
intro 15990
dne 15991
mp 468 15986 15992
intro 15993
mp 456 1608 1608
intro 15995
intro 15996
mp 470 1608 15997
intro 15998
dne 15999
mp 456 15994 16000
intro 16001
mp 471 1608 1608
intro 16003
intro 16004
mp 473 1608 16005
intro 16006
dne 16007
mp 471 16002 16008
intro 16009
mp 473 1608 7192
intro 16011
dne 16012
mp 373 16010 16013
intro 16014
mp 474 1608 1608
intro 16016
intro 16017
mp 476 1608 16018
intro 16019
dne 16020
mp 474 16015 16021
intro 16022
mp 476 1608 7208
intro 16024
dne 16025
mp 356 16023 16026
intro 16027
mp 477 16028 1608
mp 15925 1608 16029
intro 16030
gen 16031
mp 479 1608 16032
intro 16033
dne 16034
mp 15924 1608 16035
intro 16036
gen 16037
mp 482 1608 16038
intro 16039
dne 16040
intro 16041
gen 16042
mp 486 15923 16043
intro 16044
= 5 0
= 224 5438
imp 16047 89
all 16048
imp 16049 89
+ 5443 127
= 112 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16050 16056
imp 16057 89
imp 5986 6638
imp 16058 16059
= 169 14871
imp 16061 89
all 16062
imp 16063 89
+ 14876 17
= 127 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
= 7 14871
imp 16073 89
all 16074
imp 16075 89
+ 14876 5
= 127 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16076 16082
imp 16083 89
imp 16084 104
imp 16072 16085
all 16086
spec 337 0 15980
spec 16087 17 16088
spec 16060 0 16089
mp 431 16090 1608
mp 356 16091 1608
intro 16092
mp 431 1608 1608
intro 16094
intro 16095
mp 433 1608 16096
intro 16097
dne 16098
mp 431 16093 16099
intro 16100
mp 418 1608 1608
intro 16102
intro 16103
mp 433 1608 16104
intro 16105
dne 16106
mp 418 16101 16107
intro 16108
mp 434 1608 1608
intro 16110
intro 16111
mp 436 1608 16112
intro 16113
dne 16114
mp 434 16109 16115
intro 16116
mp 436 1608 7192
intro 16118
dne 16119
mp 373 16117 16120
intro 16121
mp 437 1608 1608
intro 16123
intro 16124
mp 439 1608 16125
intro 16126
dne 16127
mp 437 16122 16128
intro 16129
mp 439 1608 7208
intro 16131
dne 16132
mp 356 16130 16133
intro 16134
mp 440 16135 1608
mp 3450 1608 16136
intro 16137
gen 16138
mp 442 1608 16139
intro 16140
dne 16141
mp 16046 1608 16142
intro 16143
gen 16144
mp 445 1608 16145
intro 16146
dne 16147
intro 16148
gen 16149
mp 448 16045 16150
intro 16151
+ 990 17
= 16153 225
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 312 16158
imp 16159 89
+ 8905 112
= 16161 567
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 8714 16166
imp 16167 89
+ 8905 5
= 16169 567
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 6383 16174
imp 16175 89
imp 16176 2754
imp 16168 16177
+ 8917 17
= 16179 515
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 8082 16184
imp 16185 89
= 7 8078
imp 16187 89
all 16188
imp 16189 89
+ 8917 5
= 16191 515
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16190 16196
imp 16197 89
imp 16198 104
imp 16186 16199
all 16200
= 252 655
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 250 16206
imp 16207 89
= 264 655
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 263 16213
imp 16214 89
imp 16215 104
imp 16208 16216
all 16217
all 16218
spec 276 127 1608
spec 16219 278 16220
spec 16201 5 16221
spec 16178 1 16222
imp 6392 16176
+ 8939 5
= 16225 515
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 1037 16230
imp 16231 89
imp 1046 16232
all 16233
= 655 285
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 283 16239
imp 16240 89
= 294 655
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 283 16246
imp 16247 89
imp 16241 16248
all 16249
all 16250
spec 305 127 1608
spec 16251 112 16252
spec 16234 17 16253
spec 16224 5 16254
mp 321 16255 1608
mp 16160 16223 16256
spec 16224 1 16254
mp 333 16258 1608
mp 15615 16257 16259
intro 16260
intro 16261
gen 16262
gen 16263
gen 16264
gen 16265
gen 16266
mp 340 16152 16267
intro 16268
mp 291 1608 15665
intro 16270
dne 16271
mp 283 1608 16272
spec 16155 1 1608
= 15677 1
subst 16275 285 127 8653 15684
mp 295 16274 16276
intro 16277
mp 16157 1608 16278
intro 16279
gen 16280
mp 288 8643 16281
intro 16282
dne 16283
mp 298 16273 16284
intro 16285
intro 16286
gen 16287
gen 16288
gen 16289
gen 16290
mp 306 16269 16291
intro 16292
imp 236 89
all 16294
= 232 15823
= 2853 2191
imp 16297 14281
= 9512 13
= 225 5
imp 16299 16300
all 16301
spec 46 112 1608
spec 16302 17 16303
spec 16298 231 16304
+ 5303 127
= 16306 1
+ 12079 112
+ 5303 112
= 16308 16309
imp 858 2754
imp 121 16311
spec 214 5 1608
spec 16312 1 16313
= 419 226
imp 16315 89
all 16316
imp 16317 89
= 224 568
imp 16319 89
all 16320
imp 16321 89
+ 664 112
= 16323 567
+ 12079 127
= 16325 567
imp 16326 204
imp 16324 16327
imp 16322 16328
= 1429 516
imp 16330 89
all 16331
imp 16332 89
+ 569 127
= 16334 515
* 568 1
+ 16336 225
= 16337 515
imp 16338 204
imp 16335 16339
imp 16333 16340
all 16341
= 2829 725
imp 16343 89
all 16344
imp 16345 89
+ 3105 225
= 16347 655
* 516 1
+ 16349 17
= 16350 655
imp 16351 204
imp 16348 16352
imp 16346 16353
all 16354
all 16355
= 224 599
imp 16357 89
all 16358
imp 16359 89
+ 3750 112
= 16361 558
* 725 1
+ 16363 17
= 16364 558
imp 16365 204
imp 16362 16366
imp 16360 16367
all 16368
all 16369
all 16370
= 232 2604
= 235 2604
imp 16373 204
imp 16372 16374
imp 230 16375
all 16376
all 16377
all 16378
all 16379
spec 244 225 1608
spec 16380 127 16381
spec 16371 17 16382
spec 16356 112 16383
spec 16342 1 16384
spec 16329 5 16385
mp 16318 16386 1608
mp 236 16387 1608
mp 233 16388 1608
mp 108 16314 16389
= 1429 568
imp 16391 89
all 16392
imp 16393 89
= 16306 567
= 16308 567
imp 16396 858
imp 16395 16397
imp 16394 16398
= 2829 516
imp 16400 89
all 16401
imp 16402 89
+ 569 225
= 16404 515
+ 16336 127
= 16406 515
imp 16407 204
imp 16405 16408
imp 16403 16409
all 16410
= 3038 725
imp 16412 89
all 16413
imp 16414 89
+ 3105 567
= 16416 655
imp 16417 16352
imp 16415 16418
all 16419
all 16420
spec 16371 112 16382
spec 16421 17 16422
spec 16411 5 16423
spec 16399 1 16424
mp 230 16425 1608
mp 233 16426 1608
mp 236 16427 1608
mp 204 16390 16428
subst 3475 5 1 16429 2759
subst 3379 1 5 16430 3383
refl 15823
law 16432
subst 16310 5 1 16431 16433
= 1 16323
refl 235
law 16436
subst 16435 235 225 1608 16437
subst 6759 235 15823 16434 16438
subst 16307 225 15823 16439 1608
mp 16296 16305 16440
mp 14078 1608 16441
intro 16442
gen 16443
mp 16295 1608 16444
intro 16445
dne 16446
mp 37 1608 16447
intro 16448
gen 16449
mp 255 1608 16450
intro 16451
dne 16452
intro 16453
mp 268 1608 1608
intro 16455
intro 16456
mp 270 1608 16457
intro 16458
dne 16459
mp 268 16454 16460
intro 16461
mp 270 1608 15900
intro 16463
dne 16464
mp 263 16462 16465
intro 16466
mp 271 16467 1608
intro 16468
mp 256 1608 1608
intro 16470
intro 16471
mp 258 1608 16472
intro 16473
dne 16474
mp 256 16469 16475
intro 16476
mp 250 1608 1608
intro 16478
intro 16479
mp 258 1608 16480
intro 16481
dne 16482
mp 250 16477 16483
intro 16484
mp 259 16485 1608
intro 16486
intro 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 277 16293 16492
intro 16493
s 16306
+ 16495 1
= 16496 16306
imp 16497 89
all 16498
imp 16499 89
spec 181 232 1608
+ 16323 1
= 16502 16306
imp 16503 89
all 16504
imp 16505 89
= 16496 16323
imp 16507 89
all 16508
imp 16509 89
+ 14948 225
s 16511
+ 16512 1
* 568 17
+ 16514 127
= 16513 16515
imp 16516 89
all 16517
imp 16518 89
+ 16515 1
= 16520 5
imp 16521 89
all 16522
imp 16523 89
= 16513 5
imp 16525 89
all 16526
imp 16527 89
imp 16524 16528
imp 16519 16529
+ 15401 567
s 16531
+ 16532 1
= 16533 17
imp 16534 89
all 16535
imp 16536 89
= 16533 5
imp 16538 89
all 16539
imp 16540 89
imp 108 16541
imp 16537 16542
all 16543
s 232
spec 125 16545 1608
spec 16544 235 16546
spec 16530 232 16547
+ 5303 226
+ 16549 1
= 16550 16323
imp 16551 89
all 16552
imp 16553 89
= 16496 16549
imp 16555 89
all 16556
imp 16557 89
+ 14948 568
= 16513 16559
imp 16560 89
all 16561
imp 16562 89
+ 16559 1
= 16564 5
imp 16565 89
all 16566
imp 16567 89
imp 16568 16528
imp 16563 16569
spec 16544 15859 16546
spec 16570 235 16571
+ 5303 223
+ 16573 1
= 16574 16549
imp 16575 89
all 16576
imp 16577 89
= 16496 16573
imp 16579 89
all 16580
imp 16581 89
+ 14948 226
= 16513 16583
imp 16584 89
all 16585
imp 16586 89
+ 16583 1
= 16588 5
imp 16589 89
all 16590
imp 16591 89
imp 16592 16528
imp 16587 16593
+ 231 246
spec 16544 16595 16546
spec 16594 15859 16596
= 16545 16595
= 16495 1
imp 16599 16528
spec 110 16545 1608
spec 16600 16595 16601
= 1 16573
addS 231 112
law 16604
refl 16595
law 16606
subst 16603 16595 16545 16605 16607
mp 16598 16602 16608
mp 16582 16597 16609
+ 5303 1
= 16611 5303
imp 16612 89
all 16613
imp 16614 89
+ 14948 1
= 16616 14948
imp 16617 89
all 16618
imp 16619 89
+ 14948 5
= 16588 16621
imp 16622 89
all 16623
imp 16624 89
imp 2826 16625
imp 16620 16626
+ 15401 1
= 16628 15401
imp 16629 89
all 16630
imp 16631 89
+ 15401 17
+ 16633 1
+ 15401 5
= 16634 16635
imp 16636 89
all 16637
imp 16638 89
imp 108 16639
imp 16632 16640
all 16641
+ 15451 1
= 16643 112
imp 16644 89
all 16645
imp 16646 89
+ 15451 17
+ 16648 1
= 16649 135
imp 16650 89
all 16651
imp 16652 89
imp 108 16653
imp 16647 16654
all 16655
all 16656
spec 144 231 1608
spec 16657 231 16658
spec 16642 246 16659
spec 16627 223 16660
spec 92 231 1608
mp 16615 16661 16662
mp 230 16663 1608
mp 16578 16610 16664
mp 16558 16572 16665
+ 664 1
= 16667 16323
imp 16668 89
all 16669
imp 16670 89
= 16550 664
imp 16672 89
all 16673
imp 16674 89
= 16564 16514
imp 16676 89
all 16677
imp 16678 89
+ 16514 1
= 16680 5
imp 16681 89
all 16682
imp 16683 89
imp 16684 16568
imp 16679 16685
+ 15401 516
+ 16687 1
= 16688 17
imp 16689 89
all 16690
imp 16691 89
= 16688 5
imp 16693 89
all 16694
imp 16695 89
imp 108 16696
imp 16692 16697
all 16698
spec 125 15859 1608
spec 16699 234 16700
spec 16686 235 16701
* 226 168
+ 16703 1
= 16704 664
imp 16705 89
all 16706
imp 16707 89
= 16550 16703
imp 16709 89
all 16710
imp 16711 89
* 568 246
= 16564 16713
imp 16714 89
all 16715
imp 16716 89
+ 16713 1
= 16718 5
imp 16719 89
all 16720
imp 16721 89
imp 16722 16568
imp 16717 16723
spec 16699 15855 16700
spec 16724 234 16725
= 15859 15855
= 16549 1
imp 16728 16568
spec 110 15859 1608
spec 16729 15855 16730
= 1 16703
mulS 223 5
law 16733
refl 15855
law 16735
subst 16732 15855 15859 16734 16736
mp 16727 16731 16737
mp 16712 16726 16738
= 1429 226
imp 16740 89
all 16741
imp 16742 89
= 2829 568
imp 16744 89
all 16745
imp 16746 89
= 16718 569
imp 16748 89
all 16749
imp 16750 89
imp 7969 16751
imp 16747 16752
= 3038 516
imp 16754 89
all 16755
imp 16756 89
* 516 17
+ 16758 1
= 16759 3105
imp 16760 89
all 16761
imp 16762 89
imp 108 16763
imp 16757 16764
all 16765
+ 725 1
= 16767 112
imp 16768 89
all 16769
imp 16770 89
* 725 17
+ 16772 1
= 16773 148
imp 16774 89
all 16775
imp 16776 89
imp 108 16777
imp 16771 16778
all 16779
all 16780
spec 157 223 1608
spec 16781 223 16782
spec 16766 6 16783
spec 16753 1 16784
spec 92 223 1608
mp 16743 16785 16786
mp 186 16787 1608
mp 16708 16739 16788
mp 16675 16702 16789
= 235 235
spec 16669 17 1608
mp 16791 16792 16437
intro 16793
mp 16671 16790 16794
mp 16554 16666 16795
mp 16510 16548 16796
= 235 232
= 16323 1
imp 16799 16524
spec 110 235 1608
spec 16800 232 16801
= 1 16306
refl 232
law 16804
subst 16803 232 225 1608 16805
subst 16799 225 232 16806 1608
mp 16798 16802 16807
mp 16506 16797 16808
mp 16500 16501 16809
intro 16810
imp 204 89
spec 221 1 1608
spec 220 5 16813
mp 16812 16814 1608
mp 186 16811 16815
intro 16816
dne 16817
intro 16818
intro 16819
intro 16820
gen 16821
gen 16822
gen 16823
gen 16824
gen 16825
gen 16826
mp 245 16494 16827
intro 16828
imp 3379 89
spec 209 5 11181
imp 866 858
spec 206 5 1608
spec 16832 1 16833
mp 200 16834 1608
mp 204 16831 16835
spec 2755 1 2756
subst 3379 1 5 1608 3383
mp 104 16837 16838
mp 108 1608 16839
intro 16840
mp 16830 16836 16841
intro 16842
gen 16843
gen 16844
mp 222 16829 16845
intro 16846
spec 7978 1 7979
spec 10945 5 16848
spec 8349 1 8350
mp 108 16850 1608
mp 187 16851 1608
mp 186 16849 16852
mp 204 16853 1608
mp 7960 7961 16854
intro 16855
dne 16856
intro 16857
intro 16858
gen 16859
gen 16860
mp 215 16847 16861
intro 16862
mp 192 13446 1608
spec 1414 1 1608
+ 223 5
= 16866 1
= 1 133
refl 135
law 16869
subst 16868 135 17 1608 16870
subst 2983 17 135 16871 3288
= 16866 128
+ 51 2191
+ 112 193
+ 127 6
= 1 16876
= 16876 1
+ 112 341
+ 127 1920
= 16880 1
+ 51 3455
= 16882 341
refl 2199
law 16884
subst 16883 113 2191 3457 16885
+ 127 341
+ 51 128
= 16887 16888
spec 9745 51 9746
spec 16889 1 16890
subst 16881 2199 16874 16886 16891
= 16876 128
refl 16875
law 16894
subst 16893 193 341 11951 16895
subst 16878 16879 16874 16892 16896
subst 16877 16875 16874 16897 16895
+ 9486 5
= 16899 1
+ 9486 1
= 16901 16888
spec 1924 112 1925
spec 16902 1 16903
subst 16900 2199 16874 16886 16904
= 16866 13
refl 419
law 16907
subst 16906 246 2155 2882 16908
subst 16867 2198 16874 16905 16909
subst 16867 16874 16875 16898 16910
subst 16873 193 5 12686 16911
subst 16867 135 17 16872 16912
mp 2796 16865 16913
intro 16914
mp 1416 1608 16915
intro 16916
gen 16917
mp 196 16864 16918
intro 16919
dne 16920
mp 2799 1608 16921
intro 16922
= 112 113
= 1 2355
refl 2353
law 16926
subst 16925 2353 17 2359 16927
subst 16924 0 1 13453 16928
subst 6638 25 5 1608 16929
mp 37 1608 16930
intro 16931
dne 16932
mp 2799 1608 16933
intro 16934
mp 192 16923 16935
intro 16936
dne 16937
mp 2799 1608 16938
intro 16939
gen 16940
mp 107 1608 16941
intro 16942
dne 16943
intro 16944
intro 16945
gen 16946
gen 16947
mp 211 16863 16948
intro 16949
imp 186 89
= 8 168
imp 16952 89
all 16953
imp 16954 89
imp 16951 16955
all 16956
imp 206 16957
all 16958
imp 97 89
imp 16960 13481
all 16961
ind 206
mp 97 1608 3507
intro 16964
dne 16965
intro 16966
gen 16967
mp 16962 16963 16968
= 25 246
imp 16970 89
all 16971
imp 16972 89
spec 175 1 1608
spec 174 17 16974
imp 13538 903
spec 16976 1 1608
imp 1079 6651
spec 175 17 1608
spec 16978 1 16979
mp 121 16980 1608
subst 6574 193 5 12686 16981
mp 2799 1608 16982
intro 16983
mp 866 16977 16984
mp 858 16975 16985
subst 13534 193 5 12686 16986
mp 16973 1608 16987
intro 16988
gen 16989
mp 196 16864 16990
intro 16991
dne 16992
mp 16955 1608 16993
intro 16994
spec 97 6 1608
subst 13464 0 1 13453 16996
mp 16955 1608 16997
intro 16998
mp 192 16995 16999
intro 17000
dne 17001
intro 17002
gen 17003
intro 17004
gen 17005
mp 16959 16969 17006
mp 207 16950 17007
intro 17008
= 193 0
imp 17010 89
= 6 193
imp 17012 89
all 17013
imp 17014 89
imp 17011 17015
imp 198 17016
all 17017
= 0 0
imp 17019 89
= 0 193
imp 17021 89
all 17022
imp 17023 89
imp 17020 17024
ind 198
refl 0
law 17027
mp 17019 1608 17028
intro 17029
dne 17030
intro 17031
mp 17025 17026 17032
= 193 193
spec 17013 1 1608
refl 193
law 17036
mp 17034 17035 17037
intro 17038
intro 17039
intro 17040
gen 17041
mp 17018 17033 17042
mp 199 17009 17043
intro 17044
mp 186 16849 1608
spec 110 1 1608
spec 109 5 17047
subst 3475 5 1 1608 2759
mp 3379 17048 17049
mp 204 17046 17050
mp 7960 7961 17051
intro 17052
intro 17053
gen 17054
gen 17055
mp 190 17045 17056
intro 17057
nz 1
law 17059
+ 5 193
= 17061 11909
+ 1 6
= 17063 2035
= 6 0
imp 17064 17065
+ 1 168
= 17067 13
= 168 5
imp 17068 17069
all 17070
spec 46 193 1608
spec 17071 0 17072
spec 17066 5 17073
+ 17 6
= 17075 1
= 1 2353
refl 11909
law 17078
subst 17077 11909 5 11913 17079
subst 11889 5 11909 17080 1608
+ 17 1920
= 17082 1
+ 17 341
= 17084 11898
spec 9588 51 9589
spec 17085 1 17086
subst 17083 1922 11886 11896 17087
= 17075 25
refl 17061
law 17090
subst 17089 193 341 11951 17091
subst 17076 10803 11886 17088 17092
subst 17076 11886 7 11928 17093
subst 17076 7 11909 17081 17094
mp 17062 17074 17095
mp 17010 17060 17096
mp 89 1608 17097
intro 17098
gen 17099
mp 179 1608 17100
intro 17101
dne 17102
intro 17103
gen 17104
mp 182 17058 17105
intro 17106
spec 13820 1 1608
= 3906 193
= 1 135
refl 25
law 17111
subst 17110 25 5 1608 17112
subst 3475 5 25 17113 2759
= 3906 1
+ 51 42
s 25
= 1 3907
= 3907 1
+ 42 51
+ 5 112
+ 17121 51
= 17122 1
+ 1 2146
spec 10804 17 10806
+ 1 2186
+ 5 2188
= 17127 8
refl 17126
law 17129
subst 17128 2186 2146 2194 17130
+ 17121 1
= 17132 9586
spec 22 17 9287
spec 17133 51 17134
subst 17123 17126 17124 17131 17135
subst 17123 17124 17116 17125 17136
s 42
= 1 17122
+ 42 0
s 17140
+ 17121 0
s 17142
= 17143 193
add0 42
law 17145
refl 17141
law 17147
subst 17144 17140 42 17146 17148
addS 42 0
law 17150
subst 17123 17141 17138 17149 17151
refl 17120
law 17153
subst 17139 17120 17138 17152 17154
= 3907 193
spec 2192 1 2193
refl 17117
law 17158
subst 17156 25 42 17157 17159
subst 17119 17138 17120 17155 17160
subst 17119 17120 17116 17137 17161
subst 17118 17117 17116 17162 17159
+ 2155 5
= 17164 1
+ 51 135
= 17166 341
refl 11898
law 17168
subst 17167 25 42 17157 17169
spec 2200 1 2201
subst 17165 11898 17116 17170 17171
= 3906 13
refl 169
law 17174
subst 17173 168 2146 2369 17175
subst 17115 11897 17116 17172 17176
subst 17115 17116 17117 17163 17177
subst 17109 25 5 17114 17178
mp 170 17108 17179
intro 17180
mp 13822 1608 17181
intro 17182
gen 17183
mp 107 1608 17184
intro 17185
dne 17186
intro 17187
gen 17188
gen 17189
mp 176 17107 17190
intro 17191
+ 113 5
= 17193 18
= 10061 113
= 3455 112
imp 17195 17196
= 7386 8
= 7385 5
imp 17198 17199
all 17200
spec 40 113 1608
spec 17201 17 17202
spec 17197 5 17203
+ 3455 17
= 17205 1
+ 1 17121
+ 133 5
= 1 17208
= 17208 1
+ 17 127
+ 17211 5
= 17212 1
+ 5 2191
spec 32 112 9604
+ 17 3455
= 17216 25
refl 9586
law 17218
subst 17217 113 2191 3457 17219
+ 17211 1
+ 17 128
= 17221 17222
spec 9244 112 9245
spec 17223 1 17224
subst 17213 9586 17214 17220 17225
subst 17213 17214 17207 17215 17226
= 17208 13
spec 2854 5 2855
refl 159
law 17230
subst 17228 135 17121 17229 17231
subst 17210 17132 17207 17227 17232
subst 17209 159 17207 17233 17231
+ 2191 5
+ 2886 17
= 17236 1
+ 1 135
+ 5 133
= 17239 8
refl 17238
law 17241
subst 17240 135 17121 17229 17242
= 2887 9754
spec 22 112 9287
spec 17244 5 17245
subst 17237 17238 17207 17243 17246
= 17205 42
refl 17193
law 17249
subst 17248 113 2191 3457 17250
subst 17206 17235 17207 17247 17251
subst 17206 17207 159 17234 17252
subst 17206 159 18 1608 17253
mp 17194 17204 17254
mp 114 3454 17255
intro 17256
mp 132 1608 17257
intro 17258
gen 17259
mp 162 1608 17260
intro 17261
dne 17262
intro 17263
gen 17264
gen 17265
gen 17266
mp 167 17192 17267
intro 17268
* 225 112
+ 17270 1
= 17271 146
imp 17272 89
all 17273
imp 17274 89
* 567 127
+ 17276 1
= 17277 17270
imp 17278 89
all 17279
imp 17280 89
+ 9969 9840
+ 17270 17282
= 17283 146
spec 17279 17282 1608
+ 9994 64
+ 17276 17286
= 17287 10466
= 1 9127
refl 995
law 17290
subst 17289 995 127 1608 17291
subst 8650 127 995 17292 8652
* 9127 5
+ 9994 17294
+ 17276 17295
* 9127 1
= 17296 17297
= 1 3455
refl 113
law 17300
subst 17299 113 17 1608 17301
subst 2983 17 113 17302 3288
= 17296 1
+ 9969 10109
+ 9168 17305
+ 64 17306
* 995 113
* 9127 3455
= 1 17309
= 17309 1
+ 5 225
* 17312 2191
+ 17 567
* 17314 2886
= 17315 1
+ 64 9969
+ 9168 10109
+ 17317 17318
+ 9993 9994
* 127 567
+ 9187 17321
+ 17320 17322
= 17323 1
+ 9969 17318
+ 64 17325
+ 9994 17322
+ 9993 17327
= 17328 10012
+ 9994 9214
+ 9187 11336
= 17330 17331
spec 12357 9168 12358
spec 17332 10109 17333
refl 17326
law 17335
subst 17329 17325 17306 17334 17336
+ 17320 1
+ 9993 11336
= 17338 17339
spec 10129 9969 10130
spec 17340 17318 17341
subst 17324 17326 17307 17337 17342
* 5 2191
* 225 2191
+ 17344 17345
* 17 2886
* 567 2886
+ 17347 17348
= 17349 1
+ 17317 17345
+ 17320 17348
= 17352 17338
= 17348 1
+ 9502 17270
+ 9813 17276
= 17356 1
+ 9168 17270
+ 9187 17276
= 17359 9214
spec 9820 112 9821
refl 17358
law 17362
subst 17360 17270 10109 17361 17363
+ 1 17276
= 17356 17365
refl 17355
law 17367
subst 17366 9502 9168 9822 17368
subst 17357 17358 17318 17364 17369
* 567 8
+ 9813 9819
= 17371 17372
* 515 8
* 515 5
+ 17375 12501
= 17374 17376
all 17377
spec 74 225 1608
spec 17378 1 17379
spec 17373 112 17380
subst 17354 17355 17318 17370 17381
refl 17351
law 17383
subst 17353 17345 17318 17382 17384
+ 1 17348
= 17349 17386
= 17347 1
+ 59 9969
+ 69 9994
= 17390 12194
refl 17389
law 17392
subst 17391 59 64 11392 17393
spec 9354 1 9355
spec 72 112 17395
subst 17388 17389 17317 17394 17396
refl 17346
law 17398
subst 17387 17344 17317 17397 17399
subst 17350 17351 17319 17385 17400
* 17314 1
+ 70 9819
= 17402 17403
* 135 1
+ 832 59
= 17405 17406
all 17407
spec 80 5 1608
spec 17408 225 17409
spec 17404 2191 17410
subst 17316 17346 17319 17401 17411
subst 17316 17319 17307 17343 17412
* 17312 113
* 17314 3455
= 17415 17402
refl 17414
law 17417
subst 17416 113 2191 3457 17418
* 1 3455
= 17309 17420
spec 9448 5 9449
refl 17308
law 17423
subst 17421 995 17312 17422 17424
subst 17311 17414 17313 17419 17425
subst 17311 17313 17307 17413 17426
subst 17310 17308 17307 17427 17424
+ 9168 9969
+ 64 17429
+ 10109 17430
+ 9187 9994
+ 9993 17432
+ 17321 17433
= 17434 1
+ 10109 17429
+ 64 17436
+ 17321 17432
+ 9993 17438
= 17439 10012
= 17438 1
+ 10109 9969
+ 9168 17442
+ 17321 9994
+ 9187 17444
= 17445 9214
+ 17321 1
+ 1 17321
= 17447 17448
spec 15 10109 1608
spec 17449 9969 17450
refl 17443
law 17452
subst 17446 17442 17305 17451 17453
+ 17321 9214
+ 9187 17447
= 17455 17456
* 225 515
+ 17458 8
+ 17458 1
+ 5 17460
= 17459 17461
all 17462
spec 34 10109 1608
spec 17463 9168 17464
spec 17457 9969 17465
subst 17441 17443 17306 17454 17466
refl 17437
law 17468
subst 17440 17436 17306 17467 17469
+ 17321 10012
+ 9993 17447
= 17471 17472
spec 17463 64 17464
spec 17473 17429 17474
subst 17435 17437 17307 17470 17475
* 995 1
+ 9969 17477
+ 10109 17478
+ 17321 17295
= 17480 17447
= 17295 1
+ 64 9168
+ 9969 17483
+ 9993 9187
+ 9994 17485
= 17486 1
+ 9969 9168
+ 64 17488
+ 9994 9187
+ 9993 17490
= 17491 10012
spec 12195 9168 12196
refl 17489
law 17494
subst 17492 17488 17429 17493 17495
+ 9994 10012
= 17497 17339
spec 12357 64 12358
spec 17498 9168 17499
subst 17487 17489 17430 17496 17500
= 17295 11336
= 17294 1
* 17312 1
* 17314 5
= 17505 1
+ 59 9502
+ 69 9813
= 17508 1
+ 64 9502
+ 9993 9813
= 17511 10012
refl 17510
law 17513
subst 17512 9502 9168 9822 17514
= 17508 9826
refl 17507
law 17517
subst 17516 59 64 11392 17518
subst 17509 17510 17483 17515 17519
spec 17404 1 17410
subst 17506 17507 17483 17520 17521
= 17294 64
refl 17477
law 17524
subst 17523 995 17312 17422 17525
subst 17503 17504 17483 17522 17526
refl 17478
law 17528
subst 17502 17477 17483 17527 17529
subst 17482 17484 17430 17501 17530
refl 17479
law 17532
subst 17481 17478 17430 17531 17533
+ 1 17295
= 17296 17535
+ 17270 17478
refl 17537
law 17538
subst 17536 17270 10109 17361 17539
subst 17304 17479 17431 17534 17540
subst 17304 17431 17307 17476 17541
subst 17304 17307 17308 17428 17542
subst 17298 113 17 17303 17543
subst 17288 995 127 17293 17544
mp 17284 17285 17545
intro 17546
mp 17281 1608 17547
intro 17548
gen 17549
mp 116 1608 17550
intro 17551
dne 17552
mp 17275 1608 17553
intro 17554
gen 17555
mp 131 1608 17556
intro 17557
dne 17558
intro 17559
intro 17560
gen 17561
gen 17562
gen 17563
gen 17564
mp 158 17269 17565
intro 17566
+ 3873 1
= 17568 133
imp 17569 89
all 17570
imp 17571 89
+ 3892 1
= 17573 3873
imp 17574 89
all 17575
imp 17576 89
+ 3873 8
= 17578 133
spec 17575 8 1608
+ 3892 18
= 17581 2191
+ 9127 1
= 17581 17583
= 17581 1
+ 5 5114
+ 1 17586
+ 995 113
+ 9127 3455
= 1 17589
= 17589 1
+ 17312 2191
+ 17314 2886
= 17593 1
+ 1 5114
+ 5 17595
spec 32 5114 9604
+ 225 2191
+ 5 17598
+ 567 2886
+ 17 17600
= 17601 25
= 17600 1
+ 1 3873
+ 5 3892
= 17605 8
spec 9448 112 9449
refl 17604
law 17608
subst 17606 3873 5114 17607 17609
+ 567 8
+ 5 7444
= 17611 17612
+ 515 8
+ 5 7459
= 17614 17615
all 17616
spec 34 225 1608
spec 17617 1 17618
spec 17613 112 17619
subst 17603 17604 17595 17610 17620
refl 17599
law 17622
subst 17602 17598 17595 17621 17623
+ 17314 1
+ 17 7444
= 17625 17626
spec 9244 225 9245
spec 17627 2191 17628
subst 17594 17599 17596 17624 17629
subst 17594 17596 17587 17597 17630
+ 17312 113
+ 17314 3455
= 17633 17625
refl 17632
law 17635
subst 17634 113 2191 3457 17636
+ 1 3455
= 17589 17638
refl 17588
law 17640
subst 17639 995 17312 17422 17641
subst 17591 17632 17592 17637 17642
subst 17591 17592 17587 17631 17643
subst 17590 17588 17587 17644 17641
+ 5114 13
+ 127 567
+ 17647 6686
= 17648 1
+ 1 17312
+ 112 17650
+ 5 17314
+ 127 17652
= 17653 1
+ 112 17312
+ 1 17655
+ 127 17314
+ 5 17657
= 17658 8
+ 127 25
= 17660 17222
spec 9745 5 9746
spec 17661 225 17662
refl 17656
law 17664
subst 17659 17655 17586 17663 17665
spec 9755 17312 9756
subst 17654 17656 17587 17666 17667
+ 225 13
+ 112 17669
+ 567 6686
+ 127 17671
= 17672 128
= 17671 1
+ 1 995
+ 5 9127
= 17676 8
refl 17675
law 17678
subst 17677 995 17312 17422 17679
spec 17613 5 17619
subst 17674 17675 17650 17680 17681
refl 17670
law 17683
subst 17673 17669 17650 17682 17684
+ 17647 1
+ 127 7444
= 17686 17687
+ 995 1
= 17689 9742
all 17690
spec 23 112 1608
spec 17691 225 17692
spec 17688 13 17693
subst 17649 17670 17651 17685 17694
subst 17649 17651 17587 17668 17695
+ 5114 8
+ 17647 18
= 17698 17686
refl 17697
law 17700
subst 17699 8 13 9546 17701
+ 1 18
= 17581 17703
refl 17578
law 17705
subst 17704 3873 5114 17607 17706
subst 17585 17697 17646 17702 17707
subst 17585 17646 17587 17696 17708
subst 17585 17587 17588 17645 17709
subst 17584 113 17 17303 17710
subst 17582 995 127 17293 17711
mp 17579 17580 17712
intro 17713
mp 17577 1608 17714
intro 17715
gen 17716
mp 116 1608 17717
intro 17718
dne 17719
mp 17572 1608 17720
intro 17721
gen 17722
mp 131 1608 17723
intro 17724
dne 17725
intro 17726
intro 17727
gen 17728
gen 17729
gen 17730
gen 17731
mp 145 17567 17732
intro 17733
= 9753 17
spec 13732 8 1608
+ 225 18
= 17737 1
= 17737 13
= 1 7385
subst 17740 3455 112 1608 7520
subst 11137 112 3455 17741 14520
+ 1 2886
+ 7385 5
= 1 17744
= 17744 1
+ 2896 5
= 17747 1
+ 5 2853
spec 32 127 9604
+ 17 995
= 17751 25
spec 9513 1 9514
refl 9754
law 17754
subst 17752 128 2853 17753 17755
+ 17 2929
= 2901 17757
spec 9244 127 9245
spec 17758 1 17759
subst 17748 9754 17749 17756 17760
subst 17748 17749 17743 17750 17761
= 17744 13
spec 9513 5 9514
refl 10061
law 17765
subst 17763 3455 2886 17764 17766
subst 17746 2887 17743 17762 17767
subst 17745 10061 17743 17768 17766
+ 127 13
+ 225 6686
= 17771 1
+ 5 7385
= 17773 8
refl 17638
law 17775
subst 17774 3455 2886 17764 17776
all 17613
spec 34 127 1608
spec 17778 1 17779
spec 9744 5 17780
subst 17772 17638 17743 17777 17781
= 17737 2929
refl 9753
law 17784
subst 17783 8 13 9546 17785
subst 17738 17770 17743 17782 17786
subst 17738 17743 10061 17769 17787
subst 17739 3455 112 17742 17788
subst 17738 113 17 17303 17789
mp 17735 17736 17790
intro 17791
mp 13734 1608 17792
intro 17793
gen 17794
mp 116 1608 17795
intro 17796
dne 17797
mp 8796 1608 17798
intro 17799
gen 17800
mp 116 1608 17801
intro 17802
dne 17803
intro 17804
intro 17805
gen 17806
gen 17807
gen 17808
mp 126 17734 17809
intro 17810
= 11909 1
spec 106 0 1608
= 2353 1
subst 17814 5 1 1608 11913
mp 17812 17813 17815
intro 17816
intro 17817
gen 17818
gen 17819
mp 111 17811 17820
intro 17821
= 4939 193
spec 100 51 1608
= 1 6
subst 17825 193 341 11951 17037
subst 11937 341 193 17826 11935
mp 17823 17824 17827
intro 17828
gen 17829
mp 103 17822 17830
intro 17831
spec 95 1 1608
spec 3 1 1608
mp 3 17833 17834
intro 17835
gen 17836
mp 98 17832 17837
intro 17838
= 2035 1
spec 90 0 1608
mp 17840 17841 11941
intro 17842
gen 17843
mp 93 17839 17844
intro 17845
* 69 193
* 5 193
* 17 17848
= 17847 17849
imp 84 17850
all 17851
* 59 0
* 1 0
* 5 17854
= 17853 17855
ind 84
* 69 0
= 17858 1
* 5 0
* 17 0
= 17861 70
= 1 17860
mul0 1
law 17864
refl 17854
law 17866
subst 17863 17854 0 17865 17867
refl 17860
law 17869
subst 17862 0 17854 17868 17870
= 1 17861
mul0 5
law 17873
subst 17872 17860 0 17874 17870
subst 13447 17860 17855 17871 17875
mul0 59
law 17877
subst 17859 0 17855 17876 17878
mp 17856 17857 17879
* 888 6
= 17881 1
+ 82 69
* 888 5
+ 17884 888
= 17885 1
+ 83 69
+ 12608 888
= 17888 1
+ 59 5
* 17 17890
+ 69 17
* 112 17892
= 17893 832
* 17 6
= 1 17895
mulS 5 1
law 17897
refl 17848
law 17899
subst 17896 17848 17890 17898 17900
refl 17891
law 17902
subst 17894 17890 17848 17901 17903
= 1 17893
+ 69 1
* 112 17906
+ 12608 832
= 17907 17908
spec 10196 59 10197
spec 17909 5 17910
subst 17905 17891 17887 17911 17903
subst 17889 17891 17849 17904 17912
= 17885 11691
refl 17883
law 17915
subst 17914 82 83 1608 17916
subst 17886 17887 17849 17913 17917
mulS 69 1
law 17919
subst 17882 17883 17849 17918 17920
intro 17921
gen 17922
mp 17852 17880 17923
gen 17924
gen 17925
mp 87 17846 17926
intro 17927
* 6666 5
= 17929 1
* 1 18
* 5 6666
= 17932 1
+ 11304 64
+ 9969 9993
= 17935 1
+ 70 64
+ 148 9993
+ 148 1
= 17938 17939
spec 66 1 1608
spec 65 5 17941
refl 17937
law 17943
subst 17940 64 59 17942 17944
+ 1 9993
= 17935 17946
spec 65 17 17941
refl 17934
law 17949
subst 17947 11304 70 17948 17950
subst 17936 17937 77 17945 17951
* 5 113
+ 9969 59
= 17953 17954
spec 73 17 9391
spec 17955 5 17956
subst 17933 17934 77 17952 17957
* 6666 1
* 1 6666
= 17959 17960
spec 66 18 1608
spec 17961 1 17962
subst 17930 17931 77 17958 17963
gen 17964
gen 17965
gen 17966
mp 81 17928 17967
intro 17968
* 17 17061
* 17 193
+ 69 17971
= 17970 17972
imp 72 17973
all 17974
* 5 2035
+ 59 17860
= 17976 17977
ind 72
* 17 11909
= 17980 1
= 69 1
+ 59 0
+ 69 0
= 17984 17906
refl 17983
law 17986
subst 17985 0 17860 17875 17987
= 1 17984
add0 59
law 17990
subst 17989 17983 59 17991 17987
subst 17982 17983 17977 17988 17992
= 17980 70
refl 17976
law 17995
subst 17994 2035 1 11941 17996
subst 17981 59 17977 17993 17997
mp 17978 17979 17998
* 112 17075
= 18000 1
* 17 9
* 112 395
= 18003 1
+ 68 17
* 112 18
+ 18006 112
= 18007 1
+ 71 17
+ 888 148
+ 18010 112
= 18011 1
+ 70 17
+ 69 18013
+ 148 112
+ 888 18015
+ 888 1
= 18016 18017
* 112 6
= 1 18019
mulS 17 1
law 18021
refl 17971
law 18023
subst 18020 17971 18013 18022 18024
refl 18014
law 18026
subst 18018 18013 17971 18025 18027
+ 18010 1
+ 888 17939
= 18029 18030
+ 9964 5
+ 18032 1
+ 9964 8
= 18033 18034
all 18035
spec 23 69 1608
spec 18036 70 18037
spec 18031 17 18038
subst 18012 18014 17972 18028 18039
= 18007 2191
refl 18005
law 18042
subst 18041 68 71 1608 18043
subst 18008 18009 17972 18040 18044
mulS 17 8
law 18046
subst 18004 18005 17972 18045 18047
= 18000 832
addS 5 1
law 18050
refl 17970
law 18052
subst 18049 17061 9 18051 18053
subst 18001 18002 17972 18048 18054
intro 18055
gen 18056
mp 17975 17999 18057
gen 18058
gen 18059
mp 75 17969 18060
intro 18061
= 17848 15602
imp 65 18063
all 18064
= 17854 48
ind 65
= 17860 1
* 0 5
= 1 18069
spec 49 1 1608
refl 48
law 18072
subst 18070 48 0 18071 18073
subst 18068 0 48 18074 17865
mp 18066 18067 18075
= 17895 1
= 17892 1
+ 64 5
* 6 17
= 1 18080
spec 62 1 1608
spec 61 5 18082
refl 15602
law 18084
subst 18081 15602 18079 18083 18085
= 17892 42
refl 17890
law 18088
subst 18087 59 64 1608 18089
subst 18078 18079 15602 18086 18090
subst 18077 17890 15602 18091 17898
intro 18092
gen 18093
mp 18065 18076 18094
gen 18095
mp 67 18062 18096
intro 18097
* 6 193
+ 17848 193
= 18099 18100
imp 61 18101
all 18102
+ 17854 0
= 15742 18104
ind 61
= 15746 1
+ 17860 0
= 1 18108
add0 17854
law 18110
refl 18104
law 18112
subst 18109 18104 17854 18111 18113
subst 13447 17854 18104 18114 17868
subst 18107 0 18104 18115 15750
mp 18105 18106 18116
* 168 6
= 18118 1
+ 12159 168
= 18120 1
+ 60 6
+ 69 5
+ 18123 168
= 18124 1
+ 60 5
s 18126
+ 18123 17
s 18128
= 18129 1
+ 17890 1
s 18131
+ 17892 5
s 18133
= 18134 1
+ 17890 193
+ 17892 6
= 18137 17063
refl 18136
law 18139
subst 18138 17890 17848 17901 18140
= 1 18137
addS 17890 1
law 18143
subst 18142 18136 18132 18144 18140
subst 18135 18136 18100 18141 18145
= 18129 193
+ 18123 1
+ 17906 5
= 18148 18149
+ 978 1
+ 18017 5
= 18151 18152
all 18153
spec 29 59 1608
spec 18154 1 18155
spec 18150 5 18156
refl 18127
law 18158
subst 18147 18126 18131 18157 18159
subst 18130 18132 18100 18146 18160
addS 60 5
law 18162
subst 18125 18127 18100 18161 18163
= 18120 17067
subst 18165 58 60 1608 15871
subst 18121 18122 18100 18164 18166
mulS 6 1
law 18168
subst 18119 15869 18100 18167 18169
intro 18170
gen 18171
mp 18103 18117 18172
gen 18173
mp 63 18098 18174
intro 18175
* 51 193
= 18177 193
imp 56 18178
all 18179
* 51 0
= 18181 0
ind 56
mul0 51
law 18184
mp 18182 18183 18185
* 51 6
= 18187 1
+ 55 51
+ 342 51
= 18190 1
+ 55 0
s 18192
+ 342 0
s 18194
= 18195 1
s 55
= 343 193
refl 18197
law 18199
subst 18198 55 1 1608 18200
= 18195 193
add0 55
law 18203
refl 18193
law 18205
subst 18202 18192 55 18204 18206
subst 18196 18197 193 18201 18207
addS 55 0
law 18209
subst 18191 18193 193 18208 18210
mulS 51 1
law 18212
subst 18188 18189 193 18211 18213
intro 18214
gen 18215
mp 18180 18186 18216
mp 57 18176 18217
intro 18218
= 9337 1
+ 17854 1
+ 17860 5
= 18222 1
= 18222 13
refl 18221
law 18225
subst 18224 17854 0 17865 18226
subst 18223 2 1 17834 18227
mulS 1 0
law 18229
subst 18220 18221 1 18228 18230
gen 18231
mp 54 18219 18232
intro 18233
* 0 193
= 18235 0
imp 49 18236
all 18237
* 0 0
= 18239 0
ind 49
mul0 0
law 18242
mp 18240 18241 18243
* 0 6
= 18245 1
+ 48 0
+ 18069 0
= 18248 1
add0 48
law 18250
subst 18249 48 0 1608 18251
mulS 0 1
law 18253
subst 18246 18247 0 18252 18254
intro 18255
gen 18256
mp 18238 18244 18257
mp 50 18234 18258
intro 18259
= 113 25
imp 18261 14078
= 128 8
= 127 5
imp 18263 18264
all 18265
spec 40 17 1608
spec 18266 5 18267
spec 18262 1 18268
= 135 1
= 17121 1
spec 14 5 11934
subst 18271 13 8 18272 1608
subst 18270 42 8 18273 17157
mp 36 18269 18274
intro 18275
gen 18276
gen 18277
gen 18278
mp 47 18260 18279
intro 18280
+ 17 193
= 18282 17061
imp 18283 37
imp 38 18284
all 18285
= 11909 2035
imp 18287 104
ind 38
subst 17814 2035 1 11941 1608
subst 2754 11909 1 18290 17080
intro 18291
mp 18288 18289 18292
= 17117 9
inj 25 8
law 18295
+ 112 6
= 18297 1
subst 18298 17061 9 18051 1608
= 1 18297
addS 17 1
law 18301
refl 18282
law 18303
subst 18300 18282 17117 18302 18304
subst 17119 18282 9 18299 18305
mp 18294 18296 18306
mp 36 1608 18307
intro 18308
intro 18309
gen 18310
mp 18286 18293 18311
gen 18312
gen 18313
mp 41 18281 18314
intro 18315
+ 112 18
= 18317 1
+ 6666 5
= 18319 1
+ 6686 1
+ 17 112
+ 18322 1
= 18323 10039
spec 9244 17 9245
spec 18324 1 18325
= 18319 13
spec 2192 5 2193
refl 19
law 18329
subst 18327 18 6686 18328 18330
subst 18320 18321 31 18326 18331
= 1 18319
+ 6666 1
= 18334 10038
spec 10063 5 10064
spec 18335 1 18336
subst 18333 19 20 18337 18330
subst 18318 19 31 18332 18338
gen 18339
gen 18340
gen 18341
mp 35 18316 18342
intro 18343
+ 17 13
+ 135 17
= 1 18346
spec 10063 1 10064
spec 9243 5 18348
refl 26
law 18350
subst 18347 26 18345 18349 18351
= 18317 113
refl 20
law 18354
subst 18353 8 13 9546 18355
subst 18318 18345 26 18352 18356
subst 18320 20 26 18357 18337
gen 18358
gen 18359
gen 18360
mp 30 18344 18361
intro 18362
+ 18 193
+ 17 17061
= 18364 18365
imp 21 18366
all 18367
+ 8 0
+ 5 2035
= 18369 18370
ind 21
+ 18 0
= 18373 1
= 18 25
= 1 11909
refl 2035
law 18377
subst 18376 2035 1 11941 18378
subst 18375 1 2035 18379 14591
add0 8
law 18381
subst 18374 8 18370 18380 18382
mp 18371 18372 18383
+ 6666 6
= 18385 1
s 19
s 18319
= 18388 1
s 20
s 18317
= 18391 1
+ 17 9
+ 112 395
= 18394 113
= 1 17075
subst 18396 17061 9 18051 17091
refl 18393
law 18398
subst 18395 9 17061 18397 18399
= 1 18394
addS 17 8
law 18402
subst 18401 18393 18390 18403 18399
subst 18392 18393 18365 18400 18404
= 18388 193
refl 18387
law 18407
subst 18406 19 20 1608 18408
subst 18389 18390 18365 18405 18409
addS 18 1
law 18411
subst 18386 18387 18365 18410 18412
intro 18413
gen 18414
mp 18368 18384 18415
gen 18416
gen 18417
mp 24 18363 18418
intro 18419
= 17061 11881
imp 14 18421
all 18422
= 2035 2
ind 14
+ 0 5
= 1 18426
refl 2
law 18428
subst 18427 2 1 17834 18429
subst 17812 1 2 18430 11941
mp 18424 18425 18431
= 395 1
s 13
= 1 11884
spec 11 1 1608
spec 10 5 18436
subst 18435 11881 18434 18437 11953
= 395 193
refl 9
law 18440
subst 18439 8 13 1608 18441
subst 18433 18434 11881 18438 18442
subst 17076 9 11881 18443 18051
intro 18444
gen 18445
mp 18423 18432 18446
gen 18447
mp 16 18420 18448
intro 18449
+ 6 193
s 17061
= 18451 18452
imp 10 18453
all 18454
+ 193 0
= 18456 11938
ind 10
+ 6 0
= 18459 1
subst 17012 1 2035 18379 17037
add0 193
law 18462
subst 18460 193 11938 18461 18463
mp 18457 18458 18464
+ 168 6
= 18466 1
s 7
s 11887
= 18469 1
s 9
s 395
= 18472 193
refl 18471
law 18474
subst 18473 9 17061 18397 18475
= 18469 193
refl 18468
law 18478
subst 18477 7 9 1608 18479
subst 18470 18471 18452 18476 18480
addS 6 1
law 18482
subst 18467 18468 18452 18481 18483
intro 18484
gen 18485
mp 18455 18465 18486
gen 18487
mp 12 18450 18488
intro 18489
+ 0 193
= 18491 193
imp 3 18492
all 18493
+ 0 0
= 18495 0
ind 3
add0 0
law 18498
mp 18496 18497 18499
+ 0 6
= 18501 1
s 2
s 18426
= 18504 193
refl 18503
law 18506
subst 18505 2 1 1608 18507
addS 0 1
law 18509
subst 18502 18503 193 18508 18510
intro 18511
gen 18512
mp 18494 18500 18513
mp 4 18490 18514"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) :=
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
