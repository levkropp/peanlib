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
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n7
= 29 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
* 28 5
s 37
= 36 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
* 11 53
s 54
+ 55 3
s 28
* 57 5
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 34 73
all 74
all 75
s 5
+ 77 3
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 5
= 18 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 27 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 11 3
= 108 18
imp 109 7
all 110
imp 111 7
imp 107 112
all 113
+ 43 3
= 115 1
imp 116 7
all 117
imp 118 7
= 3 0
imp 119 120
= 11 0
imp 122 120
= 4 43
imp 124 7
all 125
imp 126 7
+ 1 3
= 128 18
imp 129 7
all 130
imp 131 7
v n6
= 29 133
imp 134 7
all 135
imp 136 7
v n9
* 11 138
s 139
+ 140 3
= 141 59
imp 142 7
all 143
imp 144 7
+ 64 139
= 43 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 145 151
imp 152 7
imp 52 153
imp 137 154
all 155
all 156
s 43
* 158 11
s 159
= 78 160
imp 161 7
all 162
imp 163 7
* 3 160
+ 165 5
= 18 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 164 171
imp 172 7
imp 173 7
imp 157 174
imp 175 7
imp 176 7
imp 27 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 182 7
all 183
imp 184 7
= 108 5
imp 186 7
all 187
imp 188 7
* 11 79
= 78 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 189 195
imp 196 7
imp 197 7
imp 185 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 132 203
imp 127 204
imp 205 7
imp 123 206
imp 207 7
imp 208 7
imp 121 209
imp 210 7
+ 5 3
= 212 11
imp 213 7
all 214
imp 215 7
imp 211 216
all 217
imp 114 218
imp 10 219
all 220
all 221
all 222"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 113 51
imp 902 89
all 903
imp 904 89
imp 905 191
= 5 0
imp 907 191
* 5 747
s 909
+ 910 1
= 911 258
imp 912 89
all 913
imp 914 89
+ 263 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 251 923
imp 740 924
all 925
all 926
imp 927 834
imp 928 89
imp 929 89
imp 232 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
* 5 127
= 722 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 337 944
imp 945 89
imp 946 89
imp 938 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 298 952
imp 901 953
imp 954 89
imp 908 955
imp 956 89
imp 957 89
imp 906 958
imp 959 89
imp 960 952
imp 298 961
imp 901 962
all 963
all 964
all 965
= 70 5
imp 967 89
all 968
imp 969 89
imp 192 108
imp 970 971
all 972
all 973
* 5 569
s 975
+ 976 1
= 977 258
imp 978 89
all 979
imp 980 89
+ 263 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 251 989
imp 236 990
all 991
all 992
= 722 219
imp 994 89
all 995
imp 996 89
+ 224 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 232 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 722 859
imp 1022 89
all 1023
imp 1024 89
+ 864 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 853 1034
imp 1035 89
imp 1036 89
imp 232 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 576
imp 1046 89
all 1047
imp 1048 89
imp 1049 924
all 1050
all 1051
* 620 5
s 1053
= 722 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 232 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 619 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 232 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 780
s 1122
+ 1123 1
= 1124 258
imp 1125 89
all 1126
imp 1127 89
+ 263 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 251 1136
imp 740 1137
all 1138
all 1139
imp 1140 834
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 747 569
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 252 112
s 1160
+ 1161 1
+ 569 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 232 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 845 1194
all 1195
all 1196
all 1197
= 169 747
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 846 5
s 1206
= 619 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 232 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 232 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 970
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 845 302
all 1255
all 1256
imp 302 1257
all 1258
= 289 252
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 217 252
imp 1273 89
all 1274
imp 1275 89
+ 252 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 258
imp 1290 89
all 1291
imp 1292 89
+ 263 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 251 1301
imp 1202 1302
all 1303
all 1304
= 722 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 232 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 252
imp 1330 89
all 1331
imp 1332 89
+ 620 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 417 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 722 17
imp 1356 89
all 1357
imp 1358 89
= 619 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 417 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 421 432
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1205 1318
imp 1383 89
imp 1384 89
imp 232 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 740 1302
all 1396
all 1397
imp 1398 834
imp 1399 89
imp 1400 89
imp 232 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
hyp
spec 892 112 1413
spec 1412 17 1414
= 128 17
imp 1416 89
all 1417
imp 1418 89
imp 1281 907
imp 1282 907
imp 1049 1302
all 1422
all 1423
imp 1424 1068
imp 1425 89
imp 1426 89
imp 232 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
= 619 975
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 421 1440
imp 1441 89
imp 1442 89
imp 1435 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 550 1448
imp 1276 1449
imp 1450 89
imp 1421 1451
imp 1452 89
imp 1453 89
imp 1420 1454
imp 1455 89
= 217 569
imp 1457 89
all 1458
imp 1459 89
+ 569 1
= 1461 51
imp 1462 89
all 1463
imp 1464 89
imp 1465 1282
v n11
* 5 1467
s 1468
+ 1469 1
= 1470 258
imp 1471 89
all 1472
imp 1473 89
+ 263 1468
= 127 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 251 1482
imp 1202 1483
all 1484
all 1485
imp 1486 1318
imp 1487 89
imp 1488 89
imp 232 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
= 1334 815
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1333 1502
imp 1503 89
imp 1504 89
imp 1497 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 417 1510
imp 1460 1511
imp 1512 89
imp 1285 1513
imp 1514 89
imp 1515 89
imp 1466 1516
imp 1517 89
= 169 780
imp 1519 89
all 1520
imp 1521 89
imp 1522 1302
all 1523
all 1524
s 576
* 1526 5
s 1527
= 722 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 112
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1525 1542
imp 1543 89
imp 1544 89
imp 232 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 1277 112
imp 1554 89
all 1555
imp 1556 89
imp 421 1557
imp 1553 1558
imp 1518 1559
imp 1460 1560
= 217 576
imp 1562 89
all 1563
imp 1564 89
+ 576 1
= 1566 51
imp 1567 89
all 1568
imp 1569 89
imp 1570 1284
= 127 0
imp 1572 1284
v n12
* 5 1574
s 1575
+ 1576 1
= 1577 258
imp 1578 89
all 1579
imp 1580 89
+ 263 1575
= 127 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 251 1589
imp 1522 1590
all 1591
all 1592
imp 1593 1542
imp 1594 89
imp 1595 89
imp 232 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
= 8 569
imp 1605 89
all 1606
imp 1607 89
+ 846 1
= 1609 909
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 89
imp 1604 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1263 1622
imp 1565 1623
imp 1624 89
imp 1573 1625
imp 1626 89
imp 1627 89
imp 1571 1628
imp 1629 89
imp 740 1483
all 1631
all 1632
imp 1633 834
imp 1634 89
imp 1635 89
imp 232 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 25 127
imp 1645 89
all 1646
imp 1647 89
imp 1333 1648
imp 1644 1649
imp 1630 1650
imp 1565 1651
all 1652
= 217 747
imp 1654 89
all 1655
imp 1656 89
+ 747 1
= 1658 51
imp 1659 89
all 1660
imp 1661 89
imp 1662 1282
= 252 0
imp 1664 1282
= 289 569
imp 1666 89
all 1667
imp 1668 89
v n13
* 5 1670
s 1671
+ 1672 1
= 1673 258
imp 1674 89
all 1675
imp 1676 89
+ 263 1671
= 127 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 251 1685
imp 1202 1686
all 1687
all 1688
imp 1689 1318
imp 1690 89
imp 1691 89
imp 232 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
= 8 576
imp 1701 89
all 1702
imp 1703 89
+ 1526 1
= 1705 1122
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1704 1710
imp 1711 89
imp 1712 89
imp 1700 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1669 1718
imp 1657 1719
imp 1720 89
imp 1665 1721
imp 1722 89
imp 1723 89
imp 1663 1724
imp 1725 89
imp 740 1590
all 1727
all 1728
imp 1729 834
imp 1730 89
imp 1731 89
imp 232 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1608 432
imp 1740 1741
imp 1726 1742
imp 1657 1743
all 1744
all 1745
= 217 780
imp 1747 89
all 1748
imp 1749 89
+ 780 1
= 1751 51
imp 1752 89
all 1753
imp 1754 89
imp 1755 1282
v n14
* 5 1757
s 1758
+ 1759 1
= 1760 258
imp 1761 89
all 1762
imp 1763 89
+ 263 1758
= 127 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
imp 251 1772
imp 1202 1773
all 1774
all 1775
imp 1776 1318
imp 1777 89
imp 1778 89
imp 232 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 1334 1287
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1333 1792
imp 1793 89
imp 1794 89
imp 1787 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 417 1800
imp 1750 1801
imp 1802 89
imp 1285 1803
imp 1804 89
imp 1805 89
imp 1756 1806
imp 1807 89
imp 740 1686
all 1809
all 1810
imp 1811 834
imp 1812 89
imp 1813 89
imp 232 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 1374
imp 1808 1823
imp 1750 1824
all 1825
all 1826
all 1827
spec 1381 127 1413
spec 1828 17 1829
spec 1746 5 1830
spec 1653 112 1831
spec 1561 1 1832
mp 1276 1833 1413
mp 1456 1834 1413
mp 1393 1835 1413
imp 1553 421
spec 1837 1 1413
mp 1393 1838 1413
mp 337 1836 1839
mp 1419 1413 1840
intro 1841
gen 1842
mp 1395 1415 1843
intro 1844
dne 1845
intro 1846
gen 1847
intro 1848
intro 1849
gen 1850
gen 1851
gen 1852
intro 1853
imp 1359 89
imp 1363 89
imp 1856 421
spec 896 17 1413
spec 1857 5 1858
= 619 127
imp 1860 89
all 1861
imp 1862 89
spec 181 112 1413
= 1334 17
imp 1865 89
all 1866
imp 1867 89
= 1334 5
imp 1869 89
all 1870
imp 1871 89
imp 108 1872
imp 1868 1873
= 1609 17
imp 1875 89
all 1876
imp 1877 89
= 1609 5
imp 1879 89
all 1880
imp 1881 89
imp 108 1882
imp 1878 1883
all 1884
spec 125 356 1413
spec 1885 1 1886
spec 1874 112 1887
imp 1465 1284
imp 1522 1483
all 1890
all 1891
imp 1892 1542
imp 1893 89
imp 1894 89
imp 232 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 1609 815
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1608 1908
imp 1909 89
imp 1910 89
imp 1903 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1263 1916
imp 1460 1917
imp 1918 89
imp 1573 1919
imp 1920 89
imp 1921 89
imp 1889 1922
imp 1923 89
= 619 112
imp 1925 89
all 1926
imp 1927 89
imp 1435 1872
imp 1928 1929
imp 1924 1930
imp 1263 1931
imp 1460 1932
imp 1570 1572
imp 1664 1572
= 169 1286
imp 1936 89
all 1937
imp 1938 89
imp 1939 1590
all 1940
all 1941
s 747
* 1943 5
s 1944
= 722 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 112
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 89
imp 1942 1959
imp 1960 89
imp 1961 89
imp 232 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 1705 909
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1704 1975
imp 1976 89
imp 1977 89
imp 1970 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1669 1983
imp 1565 1984
imp 1985 89
imp 1935 1986
imp 1987 89
imp 1988 89
imp 1934 1989
imp 1990 89
imp 1644 1882
imp 1868 1992
imp 1991 1993
imp 1669 1994
imp 1565 1995
all 1996
= 289 576
imp 1998 89
all 1999
imp 2000 89
= 569 0
imp 2002 1282
= 8 747
imp 2004 89
all 2005
imp 2006 89
+ 1943 1
= 2008 1122
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 1700 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2001 2021
imp 1657 2022
imp 2023 89
imp 2003 2024
imp 2025 89
imp 2026 89
imp 1663 2027
imp 2028 89
= 1705 5
imp 2030 89
all 2031
imp 2032 89
imp 1740 2033
imp 1359 2034
imp 2029 2035
imp 2001 2036
imp 1657 2037
all 2038
all 2039
imp 1822 1363
imp 1359 2041
imp 1808 2042
imp 417 2043
imp 1750 2044
all 2045
all 2046
all 2047
spec 1372 127 1413
spec 2048 112 2049
spec 2040 17 2050
spec 1997 5 2051
spec 1933 1 2052
mp 1276 2053 1413
imp 108 302
imp 298 2055
all 2056
spec 125 51 1413
spec 2057 1 2058
spec 2056 112 2059
imp 1435 302
imp 1644 302
all 2062
spec 1258 127 1413
= 289 216
imp 2065 89
all 2066
imp 2067 89
= 217 5
imp 2069 89
all 2070
imp 2071 89
imp 2072 302
imp 2068 2073
spec 2057 216 2058
spec 2074 127 2075
spec 102 51 1413
mp 2068 2076 2077
mp 1276 2078 1413
mp 1263 2064 2079
spec 2063 5 2080
spec 2061 1 2081
mp 1151 2082 1413
mp 302 2060 2083
mp 421 2084 1413
mp 417 2054 2085
mp 1355 2086 1413
mp 1359 2087 1413
mp 1151 2088 1413
mp 1363 1888 2089
mp 421 2090 1413
mp 1863 1864 2091
intro 2092
mp 1855 1859 2093
intro 2094
intro 2095
intro 2096
intro 2097
gen 2098
gen 2099
gen 2100
gen 2101
gen 2102
mp 1382 1854 2103
intro 2104
imp 1465 191
imp 1572 191
imp 1644 1911
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 1263 2112
imp 1460 2113
imp 2114 89
imp 2107 2115
imp 2116 89
imp 2117 89
imp 2106 2118
imp 2119 89
imp 2120 2112
imp 1263 2121
imp 1460 2122
imp 1570 191
= 722 909
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 337 2129
imp 2130 89
imp 2131 89
imp 1740 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 298 2137
imp 1565 2138
imp 2139 89
imp 908 2140
imp 2141 89
imp 2142 89
imp 2124 2143
imp 2144 89
imp 2145 2137
imp 298 2146
imp 1565 2147
all 2148
spec 965 127 1413
spec 2149 112 2150
spec 2123 17 2151
mp 1276 2152 1413
mp 417 2153 1413
mp 1355 2154 1413
+ 975 1
= 2156 17
imp 2157 89
all 2158
imp 2159 89
* 17 576
= 1609 2161
imp 2162 89
all 2163
imp 2164 89
+ 2161 1
= 2166 5
imp 2167 89
all 2168
imp 2169 89
imp 2170 1882
imp 2165 2171
= 1705 17
imp 2173 89
all 2174
imp 2175 89
imp 108 2033
imp 2176 2177
all 2178
* 1 252
spec 125 618 1413
spec 2179 2180 2181
spec 2172 5 2182
mp 1338 2183 1413
imp 1424 1104
imp 2185 89
imp 2186 89
imp 232 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 169 1943
imp 2196 89
all 2197
imp 2198 89
imp 2199 1302
all 2200
all 2201
* 112 747
s 2203
+ 2204 1
s 846
* 2206 5
s 2207
= 2205 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 2203
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2202 2222
imp 2223 89
imp 2224 89
imp 232 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 1334 127
imp 2234 89
all 2235
imp 2236 89
s 780
= 169 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 1483
all 2243
all 2244
* 127 780
s 2246
+ 2247 1
s 1526
* 2249 5
s 2250
= 2248 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 2246
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
imp 2264 89
imp 2245 2265
imp 2266 89
imp 2267 89
imp 232 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 1497 2170
imp 2276 2277
imp 2237 2278
imp 2001 2279
= 289 747
imp 2281 89
all 2282
imp 2283 89
= 1609 252
imp 2285 89
all 2286
imp 2287 89
s 1286
= 169 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 1590
all 2294
all 2295
s 1943
* 2297 5
s 2298
= 619 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 127
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2296 2313
imp 2314 89
imp 2315 89
imp 232 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 1604 108
imp 2324 2325
imp 2288 2326
imp 2284 2327
all 2328
= 289 780
imp 2330 89
all 2331
imp 2332 89
= 1705 112
imp 2334 89
all 2335
imp 2336 89
s 1467
= 169 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 1686
all 2343
all 2344
s 2238
* 2346 5
s 2347
= 619 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 127
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2345 2362
imp 2363 89
imp 2364 89
imp 232 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 1049 1686
all 2374
all 2375
imp 2376 1068
imp 2377 89
imp 2378 89
imp 232 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 108
imp 2373 2388
imp 2337 2389
imp 2333 2390
all 2391
all 2392
= 289 1286
imp 2394 89
all 2395
imp 2396 89
imp 1776 1221
imp 2398 89
imp 2399 89
imp 232 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 1049 1773
all 2409
all 2410
imp 2411 1068
imp 2412 89
imp 2413 89
imp 232 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 108
imp 2408 2423
imp 132 2424
imp 2397 2425
all 2426
all 2427
all 2428
spec 1271 252 1413
spec 2429 356 2430
spec 2393 17 2431
spec 2329 2180 2432
spec 2280 5 2433
spec 2074 252 2075
mp 2068 2435 2077
mp 1460 2436 1413
mp 1669 2434 2437
mp 1928 2438 1413
* 112 780
s 2440
+ 2441 1
= 2442 2251
imp 2443 89
all 2444
imp 2445 89
+ 2256 2440
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 2245 2455
imp 2456 89
imp 2457 89
imp 232 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 1903 2466
imp 850 1590
all 2468
all 2469
* 112 1286
s 2471
+ 2472 1
= 2473 859
imp 2474 89
all 2475
imp 2476 89
+ 864 2471
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 2470 2486
imp 2487 89
imp 2488 89
imp 232 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 1740 2497
all 2498
spec 887 252 1413
spec 2499 112 2500
spec 2467 1 2501
mp 1329 2502 1413
mp 2233 2439 2503
mp 2195 2504 1413
mp 2160 2184 2505
intro 2506
mp 1338 1413 1413
intro 2508
intro 2509
mp 1340 1413 2510
intro 2511
dne 2512
mp 1338 2507 2513
intro 2514
mp 1333 1413 1413
intro 2516
intro 2517
mp 1340 1413 2518
intro 2519
dne 2520
mp 1333 2515 2521
intro 2522
mp 1341 1413 1413
intro 2524
intro 2525
mp 1343 1413 2526
intro 2527
dne 2528
mp 1341 2523 2529
intro 2530
mp 1329 1413 1413
intro 2532
intro 2533
mp 1343 1413 2534
intro 2535
dne 2536
mp 1329 2531 2537
intro 2538
mp 1344 2539 1413
mp 1868 1413 2540
intro 2541
gen 2542
mp 1346 2155 2543
intro 2544
dne 2545
intro 2546
intro 2547
intro 2548
intro 2549
intro 2550
gen 2551
gen 2552
gen 2553
gen 2554
gen 2555
mp 1373 2105 2556
intro 2557
= 311 5
imp 2559 89
all 2560
imp 2561 89
imp 192 121
imp 2562 2563
spec 973 5 1413
spec 2564 1 2565
= 1277 127
imp 2567 89
all 2568
imp 2569 89
= 1334 1528
imp 2571 89
all 2572
imp 2573 89
+ 1533 252
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 2582 89
imp 1525 2583
imp 2584 89
imp 2585 89
imp 232 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 1329 2562
imp 2594 2595
imp 2570 2596
= 1461 252
imp 2598 89
all 2599
imp 2600 89
imp 1939 1483
all 2602
all 2603
= 619 1945
imp 2605 89
all 2606
imp 2607 89
+ 1950 127
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 89
imp 2604 2617
imp 2618 89
imp 2619 89
imp 232 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 1903 970
imp 2628 2629
imp 2601 2630
all 2631
= 1566 112
imp 2633 89
all 2634
imp 2635 89
= 169 1467
imp 2637 89
all 2638
imp 2639 89
imp 2640 1590
all 2641
all 2642
* 2238 5
s 2644
= 619 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 127
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
imp 2658 89
imp 2643 2659
imp 2660 89
imp 2661 89
imp 232 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 1049 1590
all 2671
all 2672
imp 2673 1068
imp 2674 89
imp 2675 89
imp 232 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 970
imp 2670 2685
imp 2636 2686
all 2687
all 2688
imp 1689 1221
imp 2690 89
imp 2691 89
imp 232 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2387 970
imp 2700 2701
imp 132 2702
all 2703
all 2704
all 2705
spec 1253 127 1413
spec 2706 112 2707
spec 2689 17 2708
spec 2632 5 2709
spec 2597 1 2710
mp 132 2711 1413
mp 1232 2712 1413
mp 1246 2713 1413
mp 970 2566 2714
= 0 1
imp 2716 89
imp 302 2717
spec 189 0 1413
spec 2718 1 2719
imp 1329 302
mp 1263 2064 1413
spec 2063 17 2722
spec 2721 1 2723
mp 1246 2724 1413
mp 302 2720 2725
= 1 5
refl 1
law 2728
subst 2727 1 0 1413 2729
mp 2716 2726 2730
intro 2731
mp 192 2715 2732
intro 2733
intro 2734
intro 2735
intro 2736
gen 2737
gen 2738
gen 2739
gen 2740
gen 2741
mp 1272 2558 2742
intro 2743
imp 1045 302
all 2745
imp 1256 2746
all 2747
imp 1017 302
all 2749
ind 1256
imp 236 830
all 2752
all 2753
imp 2754 1006
imp 2755 89
imp 2756 89
imp 232 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 1018
spec 1020 5 1413
spec 2766 1 2767
mp 1017 2768 1413
subst 2727 1 51 2769 2729
spec 92 51 1413
subst 302 51 1 2770 2771
intro 2772
gen 2773
mp 2750 2751 2774
= 169 1526
imp 2776 89
all 2777
imp 2778 89
imp 2779 924
all 2780
all 2781
s 620
* 2783 5
s 2784
= 722 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 112
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2782 2799
imp 2800 89
imp 2801 89
imp 232 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
* 1 127
= 5 2811
imp 2812 89
imp 1393 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2810 2818
imp 850 1137
all 2820
all 2821
imp 2822 1034
imp 2823 89
imp 2824 89
imp 232 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 5 2180
imp 2834 89
imp 1435 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2833 2840
all 2841
spec 1090 17 1413
spec 2842 5 2843
spec 2819 1 2844
mp 1045 2845 1413
= 1 17
mp 1081 1413 1413
intro 2848
intro 2849
mp 1083 1413 2850
intro 2851
dne 2852
refl 5
law 2854
subst 2847 5 1080 2853 2855
spec 309 1 1413
spec 308 112 2857
imp 1393 302
spec 2859 1 1413
mp 1079 1413 1413
intro 2861
intro 2862
mp 1083 1413 2863
intro 2864
dne 2865
mp 1079 2860 2866
mp 302 2858 2867
mp 417 2868 1413
subst 302 1080 5 2856 2869
mp 298 1413 2870
intro 2871
gen 2872
mp 1086 2846 2873
intro 2874
dne 2875
intro 2876
gen 2877
intro 2878
gen 2879
mp 2748 2775 2880
intro 2881
gen 2882
mp 1259 2744 2883
intro 2884
imp 1644 89
all 2886
imp 1740 89
all 2888
imp 2889 89
spec 892 252 1413
spec 2890 1 2891
* 127 1
= 2893 112
imp 2894 89
all 2895
imp 2896 89
* 252 1
= 2898 5
imp 2899 89
all 2900
imp 2901 89
imp 1892 2583
imp 2903 89
imp 2904 89
imp 232 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
* 569 112
s 2914
+ 2915 1
= 2916 1528
imp 2917 89
all 2918
imp 2919 89
+ 1533 2914
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
imp 1892 2929
imp 2930 89
imp 2931 89
imp 232 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
* 576 127
s 2941
+ 2942 1
= 2943 1945
imp 2944 89
all 2945
imp 2946 89
+ 1950 2941
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 1942 2956
imp 2957 89
imp 2958 89
imp 232 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
* 127 5
= 2968 1
imp 1970 2969
imp 2967 2970
imp 2640 1686
all 2972
all 2973
imp 2974 2659
imp 2975 89
imp 2976 89
imp 232 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
= 722 2645
imp 2986 89
all 2987
imp 2988 89
+ 2650 112
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 2974 2998
imp 2999 89
imp 3000 89
imp 232 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 104
imp 2985 3010
all 3011
imp 2411 1104
imp 3013 89
imp 3014 89
imp 232 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 2422 104
imp 3023 3024
all 3025
all 3026
spec 1120 569 1413
spec 3027 127 3028
spec 3012 311 3029
spec 2971 17 3030
imp 568 1590
all 3032
all 3033
* 356 5
s 3035
= 2943 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 2941
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3034 3050
imp 3051 89
imp 3052 89
imp 232 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
+ 1467 576
= 169 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 1590
all 3067
all 3068
* 576 112
s 3070
+ 3071 1
+ 780 252
s 3073
* 3074 5
s 3075
= 3072 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 3070
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 3089 89
imp 3069 3090
imp 3091 89
imp 3092 89
imp 232 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 2684 3101
+ 1574 569
= 169 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 1686
all 3108
all 3109
* 747 112
s 3111
+ 3112 1
+ 1286 127
s 3114
* 3115 5
s 3116
= 3113 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 3111
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3110 3131
imp 3132 89
imp 3133 89
imp 232 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 1822 3142
all 3143
= 1609 1945
imp 3145 89
all 3146
imp 3147 89
+ 1950 569
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 3156 89
imp 2604 3157
imp 3158 89
imp 3159 89
imp 232 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 2643 2998
imp 3169 89
imp 3170 89
imp 232 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 740 1773
all 3180
all 3181
imp 3182 834
imp 3183 89
imp 3184 89
imp 232 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
+ 1670 569
= 169 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 1773
all 3199
all 3200
+ 1467 127
s 3202
* 3203 5
s 3204
= 1162 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 1160
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3221 89
imp 232 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3193 3230
all 3231
all 3232
imp 3179 3233
v n15
* 5 3235
s 3236
+ 3237 1
= 3238 258
imp 3239 89
all 3240
imp 3241 89
+ 263 3236
= 127 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 251 3250
imp 740 3251
all 3252
all 3253
imp 3254 834
imp 3255 89
imp 3256 89
imp 232 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 1156 3251
all 3266
all 3267
imp 3268 1180
imp 3269 89
imp 3270 89
imp 232 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3265 3279
all 3280
all 3281
imp 1822 3282
all 3283
spec 1197 569 1413
spec 3284 252 3285
spec 3234 112 3286
mp 3168 3287 1413
spec 3144 5 3288
spec 3102 1 3289
mp 1644 3290 1413
subst 3061 532 127 1413 3291
mp 2940 3031 3292
mp 2913 3293 1413
= 311 311
= 2893 2968
imp 3296 89
spec 3297 1 1413
refl 311
law 3299
mp 3295 3298 3300
intro 3301
subst 2902 311 17 3294 3302
mp 2897 1413 3303
intro 3304
gen 3305
mp 2887 2892 3306
intro 3307
dne 3308
mp 315 1413 3309
intro 3310
gen 3311
mp 131 1413 3312
intro 3313
dne 3314
intro 3315
intro 3316
intro 3317
gen 3318
gen 3319
gen 3320
gen 3321
gen 3322
mp 1254 2885 3323
intro 3324
+ 747 846
= 169 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 1137
all 3331
all 3332
+ 569 618
s 3334
* 3335 5
s 3336
= 1162 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 1160
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 89
imp 3333 3351
imp 3352 89
imp 3353 89
imp 232 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 2833 3362
all 3363
imp 1193 3364
all 3365
imp 236 924
all 3367
all 3368
imp 3369 1006
imp 3370 89
imp 3371 89
imp 232 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
+ 576 0
= 169 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 924
all 3386
all 3387
* 127 112
s 3389
+ 3390 1
+ 252 0
s 3392
* 3393 5
s 3394
= 3391 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 3389
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
imp 3408 89
imp 3388 3409
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3380 3420
all 3421
ind 1193
+ 747 0
= 169 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 1137
all 3429
all 3430
+ 569 0
s 3432
* 3433 5
s 3434
= 722 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 112
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
imp 3448 89
imp 3431 3449
imp 3450 89
imp 3451 89
imp 232 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
= 1 69
= 70 17
imp 236 1137
all 3463
all 3464
imp 3465 1006
imp 3466 89
imp 3467 89
imp 232 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 1018
spec 1020 112 1413
spec 3477 1 3478
mp 3380 3479 1413
subst 2727 1 51 3480 2729
spec 53 5 1413
subst 3462 51 1 3481 3482
refl 59
law 3484
subst 3461 59 5 3483 3485
imp 568 1137
all 3487
all 3488
= 1334 3036
imp 3490 89
all 3491
imp 3492 89
+ 3041 252
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 3489 3502
imp 3503 89
imp 3504 89
imp 232 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
+ 17 0
+ 112 0
= 1 3515
add0 17
law 3517
refl 3514
law 3519
subst 3516 3514 17 3518 3520
subst 3513 17 3514 3521 1413
subst 3460 5 59 3486 3522
intro 3523
gen 3524
mp 3422 3423 3525
imp 2779 1302
all 3527
all 3528
imp 3529 2799
imp 3530 89
imp 3531 89
imp 232 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
* 1 569
= 5 3541
imp 3542 89
imp 1497 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3540 3548
imp 850 1483
all 3550
all 3551
imp 3552 1034
imp 3553 89
imp 3554 89
imp 232 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
* 1 576
= 5 3564
imp 3565 89
imp 2684 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3563 3571
all 3572
spec 1090 127 1413
spec 3573 5 3574
spec 3549 1 3575
mp 2833 3576 1413
+ 780 1526
= 169 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 1302
all 3583
all 3584
* 569 127
s 3586
+ 3587 1
+ 576 620
s 3589
* 3590 5
s 3591
= 3588 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 3586
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3605 89
imp 3585 3606
imp 3607 89
imp 3608 89
imp 232 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
+ 1286 1943
= 169 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 1483
all 3623
all 3624
s 3326
* 3626 5
s 3627
= 722 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 112
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 89
imp 3625 3642
imp 3643 89
imp 3644 89
imp 232 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
* 311 252
* 2968 569
= 3655 1
* 112 2180
* 127 975
= 3658 2893
subst 2847 5 2180 1413 2855
refl 3657
law 3661
subst 3659 2180 5 3660 3662
* 1 854
= 1 3658
= 3658 1
* 1080 252
* 939 1
* 5 2893
= 3668 3669
spec 86 1 1413
spec 85 112 3671
spec 3670 252 3672
= 3655 3541
= 2893 2811
spec 66 112 1413
spec 3675 1 3676
refl 3654
law 3678
subst 3674 311 1080 3677 3679
= 1 3655
* 2968 1
* 127 59
= 3682 3683
* 252 5
* 3685 1
* 252 59
= 3686 3687
all 3688
spec 86 112 1413
spec 3689 1 3690
spec 3684 252 3691
subst 3681 3654 3657 3692 3679
subst 3666 3654 3667 3680 3693
subst 3666 3667 3664 3673 3694
subst 3665 3657 3664 3695 3662
subst 3656 3667 3664 3673 3680
subst 3656 3664 3657 3696 3697
subst 3656 3657 148 3663 3698
imp 568 1483
all 3700
all 3701
* 2941 780
s 3703
+ 3704 1
= 3705 3036
imp 3706 89
all 3707
imp 3708 89
+ 3041 3703
= 17 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3709 3715
imp 3716 89
imp 3717 89
imp 3702 3718
imp 3719 89
imp 3720 89
imp 232 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
s 133
+ 127 168
+ 252 112
s 3732
= 3733 1
+ 17 127
+ 51 3735
+ 252 356
= 1 3737
= 3737 1
+ 51 17
+ 127 3740
+ 51 112
+ 252 3742
= 3743 1
+ 51 133
+ 51 3732
= 3746 289
+ 1 252
= 1277 3748
spec 15 127 1413
spec 3749 17 3750
refl 3745
law 3752
subst 3747 133 3735 3751 3753
+ 252 289
+ 51 1277
= 3755 3756
+ 569 8
+ 5 1461
= 3758 3759
all 3760
spec 34 127 1413
spec 3761 51 3762
spec 3757 17 3763
subst 3744 3745 3736 3754 3764
= 3737 1277
= 356 1
+ 17 51
+ 1 112
= 113 3769
spec 15 17 1413
spec 3770 51 3771
+ 112 51
= 1 3773
= 3773 1
s 3514
s 3515
= 3777 193
refl 3776
law 3779
subst 3778 3514 17 3518 3780
addS 17 0
law 3782
subst 3775 3776 168 3781 3783
refl 3768
law 3785
subst 3774 3768 168 3784 3786
subst 3767 3768 3740 3772 3787
refl 3731
law 3789
subst 3766 168 3740 3788 3790
subst 3739 3741 3736 3765 3791
subst 3738 3731 3736 3792 3790
+ 3735 51
+ 112 252
+ 3795 51
= 3796 1
+ 51 127
+ 17 3798
+ 112 289
+ 51 113
= 3800 3801
+ 127 8
+ 5 128
= 3803 3804
all 3805
spec 34 17 1413
spec 3806 51 3807
spec 3802 127 3808
+ 127 51
+ 17 3810
+ 252 51
+ 112 3812
= 3813 113
spec 3749 51 3750
refl 3811
law 3816
subst 3814 3810 3798 3815 3817
+ 3795 1
+ 112 1277
= 3819 3820
+ 127 5
+ 3822 1
= 3823 3803
all 3824
spec 23 17 1413
spec 3825 127 3826
spec 3821 51 3827
subst 3797 3811 3799 3818 3828
subst 3797 3799 3736 3809 3829
s 3735
= 1 3796
+ 3735 0
s 3833
+ 3795 0
s 3835
= 3836 193
add0 3735
law 3838
refl 3834
law 3840
subst 3837 3833 3735 3839 3841
addS 3735 0
law 3843
subst 3797 3834 3831 3842 3844
refl 3794
law 3846
subst 3832 3794 3831 3845 3847
= 3733 193
refl 3730
law 3850
subst 3849 133 3735 3751 3851
subst 3734 3831 3794 3848 3852
subst 3734 3794 3736 3830 3853
subst 3734 3736 3731 3793 3854
+ 780 576
= 169 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 1302
all 3861
all 3862
+ 576 252
s 3864
* 3865 5
s 3866
= 2916 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 2914
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3863 3881
imp 3882 89
imp 3883 89
imp 232 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
+ 1286 747
= 169 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 1483
all 3898
all 3899
s 1152
* 3901 5
s 3902
= 722 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 112
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3900 3917
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
s 3893
= 169 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 1483
all 3934
all 3935
s 3901
* 3937 5
s 3938
= 2442 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 2440
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
imp 3936 3953
imp 3954 89
imp 3955 89
imp 232 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3928 3964
spec 2499 133 2500
spec 3965 311 3966
= 3072 3903
imp 3968 89
all 3969
imp 3970 89
+ 3908 3070
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 3900 3980
imp 3981 89
imp 3982 89
imp 232 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 1497 3991
spec 3992 1 1413
mp 1435 3993 1413
mp 3892 3967 3994
subst 3729 3730 3731 3855 3995
subst 3653 3654 148 3699 3996
intro 3997
mp 2834 1413 1413
intro 3999
intro 4000
mp 2836 1413 4001
intro 4002
dne 4003
mp 2834 3998 4004
intro 4005
mp 1435 1413 1413
intro 4007
intro 4008
mp 2836 1413 4009
intro 4010
dne 4011
mp 1435 4006 4012
intro 4013
mp 2837 4014 1413
mp 3617 1413 4015
intro 4016
gen 4017
mp 2839 3577 4018
intro 4019
dne 4020
intro 4021
gen 4022
intro 4023
gen 4024
mp 3366 3526 4025
intro 4026
gen 4027
gen 4028
gen 4029
mp 1198 3325 4030
intro 4031
= 619 2785
imp 4033 89
all 4034
imp 4035 89
+ 2790 127
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
imp 2782 4045
imp 4046 89
imp 4047 89
imp 232 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 2810 104
imp 4056 4057
all 4058
all 4059
imp 1119 4060
all 4061
= 619 219
imp 4063 89
all 4064
imp 4065 89
+ 224 127
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 2754 4075
imp 4076 89
imp 4077 89
imp 232 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 2765 104
imp 4086 4087
all 4088
all 4089
ind 1119
= 17 1
imp 3380 1018
spec 1020 17 1413
spec 4093 1 4094
mp 2765 4095 1413
subst 2727 1 51 4096 2729
spec 4093 5 4094
mp 4086 4098 1413
subst 4092 51 1 4097 4099
intro 4100
intro 4101
gen 4102
gen 4103
mp 4090 4091 4104
= 17 2811
imp 4106 89
imp 1393 4107
imp 4108 89
imp 4109 89
all 4110
imp 2199 1137
all 4112
all 4113
= 722 2208
imp 4115 89
all 4116
imp 4117 89
+ 2213 112
= 17 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 4126 89
imp 4114 4127
imp 4128 89
imp 4129 89
imp 232 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 1553 2835
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4138 4143
imp 850 1302
all 4145
all 4146
imp 4147 1034
imp 4148 89
imp 4149 89
imp 232 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 1049 1483
all 4159
all 4160
imp 4161 1068
imp 4162 89
imp 4163 89
imp 232 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 3543
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4158 4177
all 4178
spec 1090 112 1413
spec 4179 17 4180
spec 4144 5 4181
mp 4056 4182 1413
= 17 2180
imp 4184 89
imp 1553 4185
imp 4186 89
imp 4187 89
all 4188
= 619 2208
imp 4190 89
all 4191
imp 4192 89
+ 2213 127
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 4114 4202
imp 4203 89
imp 4204 89
imp 232 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 2242 1302
all 4214
all 4215
= 722 2251
imp 4217 89
all 4218
imp 4219 89
+ 2256 112
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 4228 89
imp 4216 4229
imp 4230 89
imp 4231 89
imp 232 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 2604 1959
imp 4241 89
imp 4242 89
imp 232 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 3543
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4240 4256
spec 3573 112 3574
spec 4257 5 4258
mp 4213 4259 1413
= 112 17
= 127 1
* 17 569
= 4263 1
= 1 112
mp 4184 1413 1413
intro 4266
intro 4267
mp 4186 1413 4268
intro 4269
dne 4270
refl 17
law 4272
subst 4265 17 2180 4271 4273
= 4263 3541
= 619 1528
imp 4276 89
all 4277
imp 4278 89
+ 1533 127
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
imp 4287 89
imp 1525 4288
imp 4289 89
imp 4290 89
imp 232 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
= 1334 1945
imp 4300 89
all 4301
imp 4302 89
+ 1950 252
= 17 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4303 4309
imp 4310 89
imp 4311 89
imp 2604 4312
imp 4313 89
imp 4314 89
imp 232 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4251 4092
imp 4323 4324
imp 3179 104
imp 2670 4326
all 4327
spec 4328 5 1413
spec 4325 1 4329
= 112 253
imp 4331 89
imp 4299 4332
mp 4299 1413 1413
intro 4334
intro 4335
mp 4333 1413 4336
intro 4337
dne 4338
mp 4299 4330 4339
mp 1553 1413 1413
intro 4341
intro 4342
mp 4186 1413 4343
intro 4344
dne 4345
mp 1553 4340 4346
refl 253
law 4348
subst 4275 5 1 4347 4349
subst 4264 2180 17 4274 4350
mp 4331 1413 1413
intro 4352
intro 4353
mp 4333 1413 4354
intro 4355
dne 4356
subst 4262 253 17 4351 4357
mp 4261 1413 4358
intro 4359
gen 4360
mp 4189 4260 4361
intro 4362
dne 4363
mp 37 1413 4364
intro 4365
gen 4366
mp 4111 4183 4367
intro 4368
dne 4369
intro 4370
intro 4371
gen 4372
gen 4373
intro 4374
gen 4375
mp 4062 4105 4376
gen 4377
mp 1121 4032 4378
intro 4379
imp 4111 89
= 112 2180
imp 4382 89
imp 1553 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
* 620 17
s 4389
= 7 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 5
= 112 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
all 4404
= 252 244
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 242 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
all 4415
spec 393 5 1413
spec 4416 1 4417
spec 391 112 4418
= 127 3541
imp 4420 89
imp 4251 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
spec 4424 1 1413
= 127 225
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 223 4432
imp 4433 89
= 569 244
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 242 4439
imp 4440 89
= 569 1129
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 1128 4446
imp 4447 89
imp 4441 4448
imp 1202 4449
all 4450
all 4451
= 169 1207
imp 4453 89
all 4454
imp 4455 89
+ 1212 17
= 127 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 4464 89
imp 4452 4465
imp 4466 89
imp 4467 89
imp 4434 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
spec 1551 17 1413
* 51 17
s 4475
= 217 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 51
= 112 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
* 256 127
s 4490
= 911 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 909
= 252 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
imp 804 4504
imp 1049 4505
all 4506
all 4507
imp 4508 4404
imp 4509 89
imp 4510 89
imp 4489 4511
imp 4512 89
spec 4471 5 1413
mp 4489 1413 1413
= 722 1943
imp 4516 89
all 4517
imp 4518 89
= 7 441
imp 4520 89
all 4521
imp 4522 89
* 1 441
+ 4524 5
= 569 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
s 356
* 4533 252
s 4534
= 1124 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 1122
= 569 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 4532 4548
imp 4519 4549
* 256 569
s 4551
= 1289 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 1287
= 576 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
imp 585 4565
imp 2242 4566
all 4567
spec 4568 5 1413
spec 4550 1 4569
= 1566 1526
imp 4571 89
all 4572
imp 4573 89
= 722 747
imp 4575 89
all 4576
imp 4577 89
= 1658 5
imp 4579 89
all 4580
imp 4581 89
= 722 5
imp 4583 89
all 4584
imp 4585 89
imp 4582 4586
imp 4578 4587
= 619 17
imp 4589 89
all 4590
imp 4591 89
imp 108 1363
imp 4592 4593
all 4594
spec 125 6 1413
spec 4595 569 4596
spec 4588 846 4597
mp 1049 4598 1413
spec 102 569 1413
mp 4574 4599 4600
mp 2779 4570 4601
mp 804 4602 1413
intro 4603
intro 4604
gen 4605
gen 4606
mp 4508 1413 4607
mp 4403 4608 1413
intro 4609
mp 4510 4515 4610
intro 4611
mp 4513 4514 4612
intro 4613
mp 4473 4474 4614
intro 4615
mp 1553 1413 4616
* 2783 17
s 4618
= 977 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 975
= 112 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
= 619 4619
imp 4633 89
all 4634
imp 4635 89
+ 4624 127
= 112 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
* 2206 112
s 4645
= 1334 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 252
= 127 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
= 7 4646
imp 4660 89
all 4661
imp 4662 89
+ 4651 5
= 127 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
imp 4671 4262
imp 4659 4672
* 2249 127
s 4674
= 169 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 17
= 252 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
= 7 4675
imp 4689 89
all 4690
imp 4691 89
+ 4680 5
= 252 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 4700 104
imp 4688 4701
all 4702
= 169 441
imp 4704 89
all 4705
imp 4706 89
+ 4524 17
= 569 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4532 104
imp 4715 4716
all 4717
all 4718
= 576 519
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 517 4724
imp 4725 89
= 576 674
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 673 4731
imp 4732 89
imp 4733 104
imp 4726 4734
all 4735
all 4736
all 4737
spec 687 17 1413
spec 4738 5 4739
spec 4719 618 4740
spec 4703 112 4741
spec 4673 2180 4742
mp 4644 4743 1413
= 1334 620
imp 4745 89
all 4746
imp 4747 89
= 1609 846
imp 4749 89
all 4750
imp 4751 89
* 846 112
s 4753
= 7 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 5
= 127 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 817 4646
imp 4768 89
all 4769
imp 4770 89
+ 4651 815
= 127 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4767 4779
imp 4752 4780
imp 2779 4505
all 4782
spec 4783 127 1413
spec 4781 1 4784
spec 92 618 1413
mp 4748 4785 4786
mp 4403 4787 1413
mp 4632 4744 4788
mp 4382 4617 4789
intro 4790
mp 4385 4427 4791
intro 4792
mp 4426 1413 4793
intro 4794
gen 4795
mp 4405 4419 4796
intro 4797
dne 4798
intro 4799
mp 1033 1413 1413
intro 4801
intro 4802
mp 1035 1413 4803
intro 4804
dne 4805
mp 1033 4800 4806
intro 4807
mp 853 1413 1413
intro 4809
intro 4810
mp 1035 1413 4811
intro 4812
dne 4813
mp 853 4808 4814
intro 4815
mp 1036 1413 1413
intro 4817
intro 4818
mp 1038 1413 4819
intro 4820
dne 4821
mp 1036 4816 4822
intro 4823
mp 232 1413 1413
intro 4825
intro 4826
mp 1038 1413 4827
intro 4828
dne 4829
mp 232 4824 4830
intro 4831
mp 1039 4832 1413
mp 4388 1413 4833
intro 4834
gen 4835
mp 1041 1413 4836
intro 4837
dne 4838
mp 4381 1413 4839
intro 4840
gen 4841
mp 1044 1413 4842
intro 4843
dne 4844
intro 4845
gen 4846
gen 4847
gen 4848
mp 1091 4380 4849
intro 4850
= 5 51
= 17 51
= 619 4476
imp 4854 89
all 4855
imp 4856 89
+ 4481 127
= 112 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
= 7 4476
imp 4866 89
all 4867
imp 4868 89
+ 4481 5
= 112 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
= 112 1
imp 4877 4878
imp 4865 4879
* 51 112
s 4881
= 169 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 17
= 127 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
= 7 4882
imp 4896 89
all 4897
imp 4898 89
+ 4887 5
= 127 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
imp 4907 104
imp 4895 4908
all 4909
= 569 519
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 517 4915
imp 4916 89
= 569 674
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 673 4922
imp 4923 89
imp 4924 104
imp 4917 4925
all 4926
all 4927
all 4928
spec 687 5 1413
spec 4929 1 4930
spec 685 0 4931
spec 4910 17 4932
spec 4880 51 4933
mp 1005 4934 1413
mp 232 4935 1413
intro 4936
mp 1005 1413 1413
intro 4938
intro 4939
mp 1007 1413 4940
intro 4941
dne 4942
mp 1005 4937 4943
intro 4944
mp 993 1413 1413
intro 4946
intro 4947
mp 1007 1413 4948
intro 4949
dne 4950
mp 993 4945 4951
intro 4952
mp 1008 1413 1413
intro 4954
intro 4955
mp 1010 1413 4956
intro 4957
dne 4958
mp 1008 4953 4959
intro 4960
mp 1010 1413 4827
intro 4962
dne 4963
mp 232 4961 4964
intro 4965
mp 1011 4966 1413
mp 4853 1413 4967
intro 4968
gen 4969
mp 1013 1413 4970
intro 4971
dne 4972
mp 4852 1413 4973
intro 4974
gen 4975
mp 1016 1413 4976
intro 4977
dne 4978
intro 4979
gen 4980
gen 4981
mp 1021 4851 4982
intro 4983
+ 148 1
= 4985 17
imp 4986 89
all 4987
imp 4988 89
= 113 148
imp 4990 89
all 4991
imp 4992 89
= 128 146
imp 4994 89
all 4995
imp 4996 89
= 147 5
imp 4998 89
all 4999
imp 5000 89
imp 5001 692
imp 4997 5002
= 1277 17
imp 5004 89
all 5005
imp 5006 89
= 1277 5
imp 5008 89
all 5009
imp 5010 89
imp 108 5011
imp 5007 5012
all 5013
spec 125 17 1413
spec 5014 70 5015
spec 5003 5 5016
= 128 2968
imp 5018 89
all 5019
imp 5020 89
imp 302 5021
spec 332 17 1413
spec 5022 1 5023
imp 2717 302
imp 97 5025
spec 210 0 1413
spec 5026 1 5027
spec 97 1 1413
mp 97 5028 5029
refl 0
law 5031
subst 191 0 1 1413 5032
mp 191 1413 5033
intro 5034
mp 2717 5030 5035
mp 302 5024 5036
mp 4993 5017 5037
= 148 1
imp 5039 5001
spec 110 70 1413
spec 5040 5 5041
mp 967 5042 1413
mp 4989 5038 5043
intro 5044
* 17 0
mul0 17
law 5047
= 148 311
refl 70
law 5050
subst 5049 1 0 1413 5051
subst 5039 5046 0 5048 5052
= 1 148
subst 5054 70 5 1413 5051
subst 4092 70 0 5053 5055
mp 907 1413 5056
intro 5057
mp 192 5045 5058
mp 117 1413 5059
intro 5060
gen 5061
mp 969 1413 5062
intro 5063
dne 5064
intro 5065
intro 5066
gen 5067
gen 5068
mp 974 4984 5069
intro 5070
mp 957 1413 1413
intro 5072
intro 5073
mp 959 1413 5074
intro 5075
dne 5076
mp 954 1413 1413
intro 5078
intro 5079
mp 956 5077 5080
intro 5081
dne 5082
mp 901 5083 1413
mp 298 5084 1413
intro 5085
intro 5086
intro 5087
gen 5088
gen 5089
gen 5090
mp 966 5071 5091
intro 5092
imp 204 89
spec 616 1 1413
spec 615 5 5095
mp 5094 5096 1413
mp 186 1413 5097
intro 5098
dne 5099
intro 5100
gen 5101
gen 5102
mp 897 5093 5103
intro 5104
imp 1045 89
all 5106
imp 5107 89
imp 891 5108
all 5109
imp 1017 89
all 5111
imp 5112 89
ind 891
spec 5111 51 1413
spec 287 1 1413
mp 287 5115 5116
intro 5117
mp 5113 5114 5118
imp 2810 89
all 5120
imp 5121 89
* 1 17
spec 5120 5123 1413
* 112 569
s 5125
+ 5126 1
= 5127 2785
imp 5128 89
all 5129
imp 5130 89
+ 2790 5125
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 2782 5140
imp 5141 89
imp 5142 89
imp 232 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 1079 5151
* 112 576
s 5153
+ 5154 1
= 5155 859
imp 5156 89
all 5157
imp 5158 89
+ 864 5153
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 2822 5168
imp 5169 89
imp 5170 89
imp 232 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1151 5179
all 5180
spec 887 17 1413
spec 5181 5 5182
spec 5152 1 5183
mp 845 5184 1413
mp 884 5124 5185
intro 5186
mp 5122 1413 5187
intro 5188
gen 5189
mp 890 1413 5190
intro 5191
dne 5192
intro 5193
gen 5194
mp 5110 5119 5195
gen 5196
mp 893 5105 5197
intro 5198
* 127 569
s 5200
+ 5201 1
= 5202 2785
imp 5203 89
all 5204
imp 5205 89
+ 2790 5200
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 2782 5215
imp 5216 89
imp 5217 89
imp 232 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
* 252 576
s 5227
+ 5228 1
= 5229 2208
imp 5230 89
all 5231
imp 5232 89
+ 2213 5227
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5233 5239
imp 5240 89
imp 5241 89
imp 4114 5242
imp 5243 89
imp 5244 89
imp 232 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
= 7 438
imp 5254 89
all 5255
imp 5256 89
* 1 438
+ 5258 5
= 569 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
imp 5266 251
imp 2199 5267
all 5268
all 5269
imp 5270 89
imp 5241 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 585 251
imp 2242 5279
all 5280
all 5281
imp 5282 89
imp 4228 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
* 17 127
= 780 749
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 746 5297
imp 5298 89
imp 5299 251
imp 740 5300
all 5301
all 5302
imp 5303 89
imp 736 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
all 5312
all 5313
spec 772 5 1413
spec 5314 1 5315
spec 770 356 5316
spec 5291 5292 5317
* 569 747
s 5319
+ 5320 1
= 5321 2251
imp 5322 89
all 5323
imp 5324 89
+ 2256 5319
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 89
imp 4216 5334
imp 5335 89
imp 5336 89
imp 232 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 2293 1483
all 5346
all 5347
* 576 780
s 5349
+ 5350 1
= 5351 2299
imp 5352 89
all 5353
imp 5354 89
+ 2304 5349
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
imp 5363 89
imp 5348 5364
imp 5365 89
imp 5366 89
imp 232 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
= 112 225
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 223 5380
imp 5381 89
= 252 1294
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 1293 5387
imp 5388 89
imp 4412 5389
imp 2242 5390
all 5391
all 5392
= 112 5326
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5325 5398
imp 5399 89
imp 5400 89
imp 5393 5401
imp 5402 89
imp 5403 89
imp 5382 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
spec 5373 5 1413
spec 5407 1 1413
= 217 4882
imp 5412 89
all 5413
imp 5414 89
+ 4887 51
= 127 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
= 289 846
imp 5424 89
all 5425
imp 5426 89
= 289 1526
imp 5428 89
all 5429
imp 5430 89
* 51 127
s 5432
= 7 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 5
= 252 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
imp 5446 4877
imp 5431 5447
spec 5269 0 1413
spec 5448 51 5449
spec 293 252 1413
mp 5427 5450 5451
mp 5423 5452 1413
mp 232 1413 5453
= 5 576
imp 5455 89
* 256 252
s 5457
= 1124 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 1122
= 569 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
+ 256 1
= 5472 1943
imp 5473 89
all 5474
imp 5475 89
+ 4533 1
= 5477 2238
imp 5478 89
all 5479
imp 5480 89
* 4533 569
s 5482
= 7 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 5
= 576 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
* 4533 127
s 5497
= 7 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 5
= 252 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5496 5511
imp 5481 5512
* 1 747
imp 756 5266
imp 2293 5515
all 5516
spec 5517 6 1413
spec 5513 5514 5518
= 5477 6
imp 5520 89
all 5521
imp 5522 89
imp 4586 5523
spec 175 6 1413
spec 5524 576 5525
mp 1202 5526 1413
mp 5476 5519 5527
= 722 780
imp 5529 89
all 5530
imp 5531 89
* 356 569
s 5533
= 7 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 5
= 576 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
= 1289 5483
imp 5548 89
all 5549
imp 5550 89
+ 5488 1287
= 576 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5547 5559
imp 5532 5560
* 256 576
s 5562
= 1470 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 1468
= 747 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
imp 756 5576
imp 1939 5577
all 5578
spec 5579 5 1413
spec 5561 1 5580
mp 1202 5581 1413
all 5517
imp 2342 790
all 5584
all 5585
= 722 2238
imp 5587 89
all 5588
imp 5589 89
imp 681 5547
imp 5590 5591
imp 5586 5592
s 1574
= 169 5594
imp 5595 89
all 5596
imp 5597 89
* 168 780
s 5599
= 7 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 5
= 1286 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
imp 5613 756
imp 5598 5614
all 5615
all 5616
imp 5266 756
imp 2293 5618
imp 5617 5619
all 5620
* 168 1286
s 5622
= 7 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5
= 1467 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5636 789
imp 568 5637
all 5638
all 5639
imp 585 789
imp 797 5641
imp 5640 5642
all 5643
all 5644
* 168 1467
s 5646
= 7 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 5
= 1574 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
= 1286 578
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 575 5665
imp 5666 89
imp 5660 5667
imp 568 5668
all 5669
all 5670
= 747 700
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 698 5676
imp 5677 89
imp 5678 5613
imp 797 5679
imp 5671 5680
all 5681
all 5682
all 5683
* 168 1574
s 5685
= 7 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 5
= 1670 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
imp 5699 585
imp 568 5700
all 5701
all 5702
imp 804 5636
imp 797 5704
imp 5703 5705
all 5706
all 5707
all 5708
all 5709
= 1757 782
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 779 5715
imp 5716 89
imp 5717 585
imp 568 5718
all 5719
all 5720
= 1574 578
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 575 5726
imp 5727 89
imp 804 5728
imp 797 5729
imp 5721 5730
all 5731
all 5732
all 5733
all 5734
all 5735
spec 813 252 1413
spec 5736 127 5737
spec 5710 112 5738
spec 5684 17 5739
spec 5645 1526 5740
spec 5621 5 5741
spec 5593 1 5742
mp 5583 5743 1413
mp 2199 5744 1413
mp 251 5745 1413
mp 5266 5582 5746
mp 5471 5528 5747
intro 5748
= 25 747
imp 5750 89
all 5751
imp 5752 89
imp 4092 89
imp 5754 4586
imp 121 5755
spec 210 5 1413
spec 5756 576 5757
= 722 6
imp 5759 89
all 5760
imp 5761 89
imp 5762 121
spec 325 5 1413
spec 5763 576 5764
mp 2199 5765 1413
mp 5753 5758 5766
mp 5456 5767 1413
mp 1202 5749 5768
mp 1136 1413 5769
intro 5770
* 17 1286
s 5772
+ 5773 1
s 6
* 5775 127
s 5776
= 5774 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 5772
= 252 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
subst 2847 5 576 1413 2855
* 2346 127
s 5792
= 1289 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 1287
= 252 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
* 1943 112
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 127 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
= 1705 5808
imp 5822 89
all 5823
imp 5824 89
+ 5813 576
= 127 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5825 5831
imp 5832 89
* 2238 127
s 5834
= 2008 5835
imp 5836 89
all 5837
imp 5838 89
* 1 5835
+ 5840 747
= 252 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
= 7 5835
imp 5849 89
all 5850
imp 5851 89
+ 5840 5
= 252 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5852 5858
imp 5859 89
= 576 1
imp 5860 5861
imp 5848 5862
* 2289 252
s 5864
= 169 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 17
= 569 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
= 7 5865
imp 5879 89
all 5880
imp 5881 89
+ 5870 5
= 569 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 104
imp 5878 5891
all 5892
= 169 5534
imp 5894 89
all 5895
imp 5896 89
+ 5539 17
= 576 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5547 104
imp 5905 5906
all 5907
all 5908
= 747 519
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 517 5914
imp 5915 89
= 747 674
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 673 5921
imp 5922 89
imp 5923 104
imp 5916 5924
all 5925
all 5926
all 5927
spec 687 112 1413
spec 5928 17 5929
spec 5909 576 5930
spec 5893 569 5931
spec 5863 1 5932
* 1943 252
s 5934
= 1705 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 576
= 569 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
= 2008 1943
imp 5949 89
all 5950
imp 5951 89
+ 2238 1
= 5953 2238
imp 5954 89
all 5955
imp 5956 89
* 2238 569
s 5958
= 7 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 5
= 576 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
imp 5972 5860
imp 5957 5973
spec 5517 576 1413
spec 5974 569 5975
spec 92 1526 1413
mp 5952 5976 5977
mp 5948 5978 1413
mp 5833 5933 5979
= 169 482
imp 5981 89
all 5982
imp 5983 89
* 1 482
+ 5985 17
= 252 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
subst 5993 5 576 1413 1413
mp 5821 5980 5994
subst 5806 569 1 5995 1413
subst 5790 576 5 5791 5996
mp 1136 1413 5997
intro 5998
mp 5456 5771 5999
intro 6000
dne 6001
intro 6002
intro 6003
gen 6004
gen 6005
mp 4114 1413 6006
mp 5241 6007 1413
intro 6008
mp 5244 5454 6009
intro 6010
mp 5247 5411 6011
intro 6012
mp 5409 5410 6013
intro 6014
intro 6015
mp 5270 1413 1413
intro 6017
intro 6018
mp 5272 1413 6019
intro 6020
dne 6021
mp 5270 6016 6022
intro 6023
mp 5241 1413 1413
intro 6025
intro 6026
mp 5272 1413 6027
intro 6028
dne 6029
mp 5241 6024 6030
intro 6031
mp 5273 6032 1413
mp 5375 1413 6033
intro 6034
gen 6035
mp 5275 1413 6036
intro 6037
dne 6038
mp 5345 1413 6039
intro 6040
gen 6041
mp 5278 5318 6042
intro 6043
dne 6044
intro 6045
mp 736 1413 1413
intro 6047
intro 6048
mp 835 1413 6049
intro 6050
dne 6051
mp 736 6046 6052
intro 6053
mp 833 1413 1413
intro 6055
intro 6056
mp 835 1413 6057
intro 6058
dne 6059
mp 833 6054 6060
intro 6061
mp 836 1413 1413
intro 6063
intro 6064
mp 838 1413 6065
intro 6066
dne 6067
mp 836 6062 6068
intro 6069
mp 838 1413 4827
intro 6071
dne 6072
mp 232 6070 6073
intro 6074
mp 839 6075 1413
mp 5253 1413 6076
intro 6077
gen 6078
mp 841 1413 6079
intro 6080
dne 6081
mp 5226 1413 6082
intro 6083
gen 6084
mp 844 1413 6085
intro 6086
dne 6087
intro 6088
gen 6089
gen 6090
gen 6091
mp 888 5199 6092
intro 6093
* 356 576
s 6095
= 7 6096
imp 6097 89
all 6098
imp 6099 89
* 1 6096
+ 6101 5
= 747 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6100 6107
imp 6108 89
imp 6109 89
all 6110
imp 789 89
all 6112
imp 6113 89
= 1286 244
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 242 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
all 6124
spec 393 569 1413
spec 6125 252 6126
spec 6114 5 6127
= 169 6096
imp 6129 89
all 6130
imp 6131 89
+ 6101 17
= 747 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
* 618 747
s 6141
= 7 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 5
= 780 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
* 618 569
s 6156
= 169 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 17
= 576 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
= 7 6157
imp 6171 89
all 6172
imp 6173 89
+ 6162 5
= 576 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 104
imp 6170 6183
* 620 576
s 6185
= 169 6186
imp 6187 89
all 6188
imp 6189 89
* 1 6186
+ 6191 17
= 747 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6190 6197
imp 6198 89
= 7 6186
imp 6200 89
all 6201
imp 6202 89
+ 6191 5
= 747 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 6211 104
imp 6199 6212
all 6213
* 356 747
s 6215
= 169 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 17
= 780 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
= 7 6216
imp 6230 89
all 6231
imp 6232 89
+ 6221 5
= 780 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 104
imp 6229 6242
all 6243
all 6244
= 1286 519
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 517 6250
imp 6251 89
= 1286 674
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 673 6257
imp 6258 89
imp 6259 104
imp 6252 6260
all 6261
all 6262
all 6263
spec 687 252 1413
spec 6264 127 6265
spec 6245 17 6266
spec 6214 1 6267
spec 6184 5 6268
= 722 127
imp 6270 89
all 6271
imp 6272 89
= 619 252
imp 6274 89
all 6275
imp 6276 89
imp 6155 6182
imp 6277 6278
imp 740 5614
all 6280
spec 6281 17 1413
spec 6279 1 6282
mp 6273 6283 1413
mp 6109 6284 1413
mp 4532 6269 6285
mp 4715 6286 1413
subst 6155 1 5 6287 1413
mp 6140 1413 6288
intro 6289
gen 6290
mp 6111 6128 6291
intro 6292
dne 6293
intro 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
gen 6301
gen 6302
gen 6303
mp 814 6094 6304
intro 6305
imp 421 341
imp 302 6307
all 6308
+ 252 17
+ 6310 1
= 6311 5
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 302 6319
imp 6320 89
imp 6321 89
all 6322
+ 569 112
+ 6324 1
= 6325 5
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 344 6330
imp 6331 89
imp 6332 89
imp 302 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
spec 354 113 1413
spec 6338 5 6339
imp 789 251
imp 1049 6341
all 6342
all 6343
imp 6344 89
imp 1103 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 756 707
imp 740 6354
all 6355
all 6356
imp 6357 89
all 6358
imp 1333 341
imp 302 6360
all 6361
= 1461 5
imp 6363 89
all 6364
imp 6365 89
imp 789 707
imp 1049 6367
all 6368
all 6369
imp 6370 89
all 6371
imp 6372 89
imp 6366 6373
imp 6362 6374
imp 302 6375
= 1566 5
imp 6377 89
all 6378
imp 6379 89
imp 5613 707
imp 568 6381
all 6382
all 6383
imp 6384 89
all 6385
imp 6386 89
imp 6380 6387
imp 344 6388
imp 302 6389
all 6390
= 1467 578
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 575 6396
imp 6397 89
imp 6398 707
imp 568 6399
all 6400
all 6401
imp 6402 89
all 6403
imp 6404 89
imp 4582 6405
imp 344 6406
imp 302 6407
all 6408
all 6409
spec 720 127 1413
spec 6410 112 6411
spec 6391 17 6412
spec 6376 1 6413
mp 302 6414 1413
mp 6309 6415 1413
= 1277 6310
imp 6417 89
all 6418
imp 6419 89
= 1461 6324
imp 6421 89
all 6422
imp 6423 89
imp 6329 6366
imp 6424 6425
= 1566 17
imp 6427 89
all 6428
imp 6429 89
imp 108 6380
imp 6430 6431
all 6432
spec 125 127 1413
spec 6433 3822 6434
spec 6426 1 6435
= 3822 3822
spec 6418 5 1413
refl 3822
law 6439
mp 6437 6438 6440
intro 6441
mp 6420 6436 6442
mp 6315 6443 1413
mp 5011 6416 6444
= 1334 1207
imp 6446 89
all 6447
imp 6448 89
+ 1212 252
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
imp 5613 251
imp 1202 6458
all 6459
all 6460
imp 6461 89
imp 6457 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
* 620 112
s 6471
= 619 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 127
= 5 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
= 127 5259
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 5257 6490
imp 6491 89
= 112 5259
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 5257 6497
imp 6498 89
imp 6492 6499
imp 1049 6500
all 6501
all 6502
imp 6503 89
imp 6485 6504
imp 6505 89
imp 6506 89
all 6507
imp 1333 473
imp 302 6509
all 6510
imp 1608 554
imp 302 6512
all 6513
* 846 127
s 6515
= 169 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 17
= 5 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
= 252 578
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 575 6534
imp 6535 89
imp 6536 592
imp 1202 6537
all 6538
all 6539
imp 6540 89
imp 6529 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 337 6546
imp 6514 6547
imp 550 6548
imp 337 425
imp 302 6550
all 6551
= 5 4708
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 4707 6557
imp 6558 89
= 569 749
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 746 6564
imp 6565 89
= 112 749
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 746 6571
imp 6572 89
imp 6566 6573
imp 568 6574
all 6575
all 6576
imp 6577 89
imp 6559 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 421 6583
imp 6552 6584
imp 417 6585
all 6586
spec 608 1 1413
spec 607 5 6588
spec 6587 112 6589
spec 6549 17 6590
mp 298 6591 1413
mp 6511 6592 1413
= 6325 17
imp 6594 89
all 6595
imp 6596 89
= 113 6324
imp 6598 89
all 6599
imp 6600 89
+ 576 127
= 128 6602
imp 6603 89
all 6604
imp 6605 89
+ 6602 1
= 6607 5
imp 6608 89
all 6609
imp 6610 89
imp 6611 692
imp 6606 6612
spec 5014 6310 5015
spec 6613 5 6614
+ 17 252
= 6616 6310
spec 6599 252 1413
spec 3770 252 3771
mp 6617 6618 6619
intro 6620
mp 6601 6615 6621
mp 6597 6622 1413
mp 117 6593 6623
= 1609 1528
imp 6625 89
all 6626
imp 6627 89
+ 1533 569
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 5636 251
imp 1522 6637
all 6638
all 6639
imp 6640 89
imp 6636 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
spec 6647 1 1413
imp 789 6499
imp 1049 6651
all 6652
all 6653
imp 6654 89
imp 6485 6655
imp 6656 89
spec 6465 17 1413
mp 6485 1413 1413
= 252 5540
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 5538 6664
imp 6665 89
= 127 5540
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 5538 6671
imp 6672 89
imp 6666 6673
imp 4578 6674
= 252 749
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 746 6680
imp 6681 89
imp 6566 6682
imp 1522 6683
all 6684
spec 6685 5 1413
spec 6675 1 6686
mp 1049 6687 1413
* 356 780
s 6689
= 7 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 5
= 1286 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 6666
imp 4578 6704
imp 5636 6566
imp 1522 6706
all 6707
spec 6708 5 1413
spec 6705 1 6709
mp 1049 6710 1413
mp 789 6711 1413
mp 6492 6688 6712
intro 6713
intro 6714
gen 6715
gen 6716
mp 6654 6659 6717
intro 6718
mp 6657 6658 6719
intro 6720
mp 6467 6650 6721
intro 6722
intro 6723
mp 6503 1413 1413
intro 6725
intro 6726
mp 6505 1413 6727
intro 6728
dne 6729
mp 6503 6724 6730
intro 6731
intro 6659
intro 6733
mp 6505 1413 6734
intro 6735
dne 6736
mp 6485 6732 6737
intro 6738
mp 6506 6739 1413
mp 6649 1413 6740
intro 6741
gen 6742
mp 6508 6624 6743
intro 6744
dne 6745
mp 6470 1413 6746
intro 6747
gen 6748
mp 6359 6445 6749
intro 6750
dne 6751
intro 6752
mp 6315 1413 1413
intro 6754
intro 6755
mp 6317 1413 6756
intro 6757
dne 6758
mp 6315 6753 6759
intro 6760
mp 6309 1413 1413
intro 6762
intro 6763
mp 6317 1413 6764
intro 6765
dne 6766
mp 6309 6761 6767
intro 6768
mp 6318 1413 1413
intro 6770
intro 6771
mp 6320 1413 6772
intro 6773
dne 6774
mp 6318 6769 6775
intro 6776
mp 302 1413 1413
intro 6778
intro 6779
mp 6320 1413 6780
intro 6781
dne 6782
mp 302 6777 6783
intro 6784
mp 6321 6785 1413
mp 6353 1413 6786
intro 6787
gen 6788
mp 6323 6340 6789
intro 6790
dne 6791
gen 6792
gen 6793
gen 6794
gen 6795
mp 773 6306 6796
intro 6797
= 169 127
imp 6799 89
all 6800
imp 6801 89
imp 756 6499
imp 6802 6803
all 6804
all 6805
imp 6806 89
all 6807
imp 6808 89
imp 337 6809
all 6810
= 25 17
imp 6812 89
all 6813
imp 6814 89
spec 6810 5 1413
spec 92 5 1413
mp 6815 6816 6817
intro 6818
= 169 618
imp 6820 89
all 6821
imp 6822 89
imp 6823 6803
all 6824
all 6825
imp 6826 89
all 6827
imp 6828 89
imp 480 6829
imp 6810 6830
all 6831
= 2 17
imp 6833 89
all 6834
imp 6835 89
imp 236 708
all 6837
all 6838
imp 6839 89
all 6840
imp 6841 89
imp 6836 6842
ind 6810
= 0 244
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 242 6849
imp 6850 89
imp 5266 6851
imp 236 6852
all 6853
all 6854
spec 6840 0 1413
= 169 17
imp 6857 89
all 6858
imp 6859 89
spec 181 5 1413
= 722 0
imp 6862 89
all 6863
imp 6864 89
imp 97 4586
imp 6865 6866
spec 4595 0 4596
spec 6867 5 6868
mp 236 6869 1413
spec 97 5 1413
mp 6836 6870 6871
mp 6860 6861 6872
intro 6873
dne 6874
intro 6875
intro 6876
gen 6877
gen 6878
mp 6855 6856 6879
intro 6880
intro 6881
mp 6843 6844 6882
mp 337 1413 1413
= 169 620
imp 6885 89
all 6886
imp 6887 89
imp 789 592
imp 6888 6889
all 6890
all 6891
imp 6892 89
all 6893
imp 6894 89
imp 5547 89
all 6896
imp 756 89
all 6898
imp 6899 89
= 780 244
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 242 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
all 6910
spec 393 252 1413
spec 6911 127 6912
spec 6900 5 6913
imp 5613 6573
imp 850 6915
all 6916
all 6917
imp 6918 89
all 6919
imp 6920 89
* 618 252
s 6922
= 169 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 17
= 5 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
imp 6682 6573
imp 740 6937
all 6938
all 6939
imp 6940 89
imp 6936 6941
imp 6942 89
imp 6943 89
all 6944
= 59 569
imp 6946 89
all 6947
imp 6948 89
imp 1333 6949
imp 302 6950
all 6951
* 620 569
s 6953
= 169 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 17
= 5 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
= 569 782
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 779 6972
imp 6973 89
= 112 782
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 779 6979
imp 6980 89
imp 6974 6981
imp 1049 6982
all 6983
all 6984
imp 6985 89
imp 6967 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 1333 6991
imp 6952 6992
imp 1263 6993
= 59 576
imp 6995 89
all 6996
imp 6997 89
imp 337 6998
imp 302 6999
all 7000
= 5 6133
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6132 7006
imp 7007 89
= 576 5606
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 5604 7013
imp 7014 89
= 112 5606
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 5604 7020
imp 7021 89
imp 7015 7022
imp 568 7023
all 7024
all 7025
imp 7026 89
imp 7008 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 1608 7032
imp 7001 7033
imp 1669 7034
all 7035
= 747 578
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 575 7041
imp 7042 89
imp 7043 592
imp 568 7044
all 7045
all 7046
imp 7047 89
imp 564 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 337 7053
imp 557 7054
imp 550 7055
all 7056
all 7057
spec 608 5 1413
spec 7058 112 7059
spec 7036 17 7060
spec 6994 1 7061
mp 417 7062 1413
imp 1704 6949
imp 302 7064
spec 7065 1 1413
mp 302 7066 1413
= 128 569
imp 7068 89
all 7069
imp 7070 89
= 25 252
imp 7072 89
all 7073
imp 7074 89
imp 5011 108
imp 7075 7076
spec 125 1 1413
spec 124 112 7078
spec 7077 252 7079
mp 421 7080 1413
mp 7071 7081 1413
mp 1608 7067 7082
intro 7083
intro 7084
gen 7085
mp 428 7063 7086
= 1566 127
imp 7088 89
all 7089
imp 7090 89
imp 4582 108
imp 5753 7092
spec 124 569 7078
spec 7093 112 7094
* 618 576
s 7096
= 7 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 5
= 747 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
imp 7110 2007
= 8 780
imp 7112 89
all 7113
imp 7114 89
imp 789 7115
all 7116
= 8 1286
imp 7118 89
all 7119
imp 7120 89
imp 6121 7121
all 7122
all 7123
spec 613 569 1413
spec 7124 252 7125
spec 7117 17 7126
spec 7111 1 7127
mp 5547 7128 1413
mp 1704 7095 7129
mp 7091 7130 1413
mp 421 7087 7131
imp 5636 6981
imp 2779 7133
all 7134
all 7135
imp 7136 89
all 7137
imp 7138 89
spec 7137 1 1413
= 5 252
imp 7141 89
= 722 576
imp 7143 89
all 7144
imp 7145 89
= 569 6234
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 6233 7151
imp 7152 89
= 127 6234
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 6233 7158
imp 7159 89
imp 7153 7160
imp 7146 7161
= 252 5606
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 5604 7167
imp 7168 89
imp 7015 7169
imp 1202 7170
all 7171
spec 7172 5 1413
spec 7162 1 7173
mp 740 7174 1413
* 356 1286
s 7176
= 7 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 5
= 1467 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
imp 7190 7153
imp 7146 7191
imp 5660 7015
imp 1202 7193
all 7194
spec 7195 5 1413
spec 7192 1 7196
mp 740 7197 1413
mp 5613 7198 1413
mp 6682 7175 7199
intro 7200
= 25 569
imp 7202 89
all 7203
imp 7204 89
spec 5756 252 5757
spec 5763 252 5764
mp 850 7207 1413
mp 7205 7206 7208
mp 7142 7209 1413
mp 740 7201 7210
mp 6573 1413 7211
intro 7212
* 6 747
s 7214
= 169 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 17
= 127 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
subst 2847 5 252 1413 2855
* 846 780
s 7230
= 7 7231
imp 7232 89
all 7233
imp 7234 89
* 1 7231
+ 7236 5
= 1286 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7235 7242
imp 7243 89
* 1526 747
s 7245
= 7 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 5
= 127 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
= 619 7231
imp 7260 89
all 7261
imp 7262 89
+ 7236 127
= 1286 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
* 1526 1286
s 7272
= 1334 7273
imp 7274 89
all 7275
imp 7276 89
* 1 7273
+ 7278 252
= 1467 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7277 7284
imp 7285 89
= 7 7273
imp 7287 89
all 7288
imp 7289 89
+ 7278 5
= 1467 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7290 7296
imp 7297 89
imp 7298 4262
imp 7286 7299
* 1943 1467
s 7301
= 169 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 17
= 1574 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
= 7 7302
imp 7316 89
all 7317
imp 7318 89
+ 7307 5
= 1574 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7319 7325
imp 7326 89
imp 7327 104
imp 7315 7328
all 7329
* 356 1574
s 7331
= 169 7332
imp 7333 89
all 7334
imp 7335 89
* 1 7332
+ 7337 17
= 1670 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
= 7 7332
imp 7346 89
all 7347
imp 7348 89
+ 7337 5
= 1670 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7349 7355
imp 7356 89
imp 7357 104
imp 7345 7358
all 7359
all 7360
= 1757 519
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 517 7366
imp 7367 89
= 1757 674
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 673 7373
imp 7374 89
imp 7375 104
imp 7368 7376
all 7377
all 7378
all 7379
spec 687 780 1413
spec 7380 747 7381
spec 7361 252 7382
spec 7330 112 7383
spec 7300 1 7384
mp 7271 7385 1413
mp 7244 7386 1413
subst 7259 112 1 7387 1413
intro 7388
* 6 1286
s 7390
= 169 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 17
= 1467 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
= 1 569
refl 252
law 7406
subst 7405 252 5 7229 7407
subst 7404 5 252 7408 1413
mp 7244 7389 7409
subst 7228 252 5 7229 7410
mp 6573 1413 7411
intro 7412
mp 7142 7213 7413
intro 7414
dne 7415
intro 7416
intro 7417
gen 7418
gen 7419
mp 6918 7140 7420
intro 7421
intro 7422
mp 6940 1413 1413
intro 7424
intro 7425
mp 6942 1413 7426
intro 7427
dne 7428
mp 6940 7423 7429
intro 7430
mp 6936 1413 1413
intro 7432
intro 7433
mp 6942 1413 7434
intro 7435
dne 7436
mp 6936 7431 7437
intro 7438
mp 6943 7439 1413
mp 7139 1413 7440
intro 7441
gen 7442
mp 6945 7132 7443
intro 7444
dne 7445
mp 6921 1413 7446
intro 7447
gen 7448
mp 6897 6914 7449
intro 7450
dne 7451
mp 6895 1413 7452
intro 7453
gen 7454
mp 6808 6884 7455
intro 7456
dne 7457
intro 7458
= 25 168
imp 7460 89
all 7461
imp 7462 89
imp 186 108
imp 7463 7464
spec 124 193 7078
spec 7465 17 7466
spec 102 1 1413
mp 102 7467 7468
mp 480 7469 1413
mp 337 7459 7470
intro 7471
intro 7472
gen 7473
mp 6832 6883 7474
mp 6811 6819 7475
intro 7476
intro 7477
intro 7478
gen 7479
gen 7480
gen 7481
gen 7482
mp 721 6798 7483
intro 7484
+ 527 5
= 7486 252
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 673 7491
imp 7492 89
+ 527 17
= 7494 252
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 517 7499
imp 7500 89
= 722 6923
imp 7502 89
all 7503
imp 7504 89
* 6923 1
+ 7506 112
= 7507 569
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7505 7512
imp 7513 89
= 7 6923
imp 7515 89
all 7516
imp 7517 89
+ 7506 5
= 7519 569
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 7526 4092
imp 7514 7527
* 6954 1
+ 7529 17
= 7530 576
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 6958 7535
imp 7536 89
= 7 6954
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 7542 576
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 104
imp 7537 7550
all 7551
= 644 747
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 643 7557
imp 7558 89
= 362 747
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 360 7564
imp 7565 89
imp 7566 104
imp 7559 7567
all 7568
all 7569
spec 663 127 1413
spec 7570 237 7571
spec 7552 5 7572
spec 7528 1 7573
+ 6928 5
= 569 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7518 7580
imp 7581 89
imp 7582 7526
* 571 1
+ 7584 5
= 7585 576
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 575 7590
imp 7591 89
imp 585 7592
all 7593
= 747 244
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 242 7599
imp 7600 89
= 376 747
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 242 7606
imp 7607 89
imp 7601 7608
all 7609
all 7610
spec 668 127 1413
spec 7611 112 7612
spec 7594 17 7613
spec 7583 5 7614
mp 526 7615 1413
mp 7501 7574 7616
spec 7583 1 7614
mp 681 7618 1413
mp 7493 7617 7619
intro 7620
intro 7621
gen 7622
gen 7623
gen 7624
gen 7625
gen 7626
mp 688 7485 7627
intro 7628
mp 242 1413 1413
intro 7630
intro 7631
mp 250 1413 7632
intro 7633
dne 7634
mp 242 1413 7635
mp 248 1413 1413
intro 7637
intro 7638
mp 250 1413 7639
intro 7640
dne 7641
spec 7496 1 1413
* 485 5
+ 7644 17
= 7645 1
= 1 252
refl 127
law 7648
subst 7647 127 244 1413 7649
= 7645 42
= 527 518
spec 66 238 1413
spec 7652 1 7653
refl 376
law 7655
subst 7651 375 243 7654 7656
subst 7646 244 127 7650 7657
mp 377 7643 7658
intro 7659
mp 7498 1413 7660
intro 7661
gen 7662
mp 247 7642 7663
intro 7664
dne 7665
mp 380 7636 7666
intro 7667
intro 7668
gen 7669
gen 7670
gen 7671
gen 7672
mp 669 7629 7673
intro 7674
imp 630 89
all 7676
+ 625 17
= 626 7678
+ 1 127
= 7680 3769
= 127 112
imp 7681 7682
= 3748 13
= 252 5
imp 7684 7685
all 7686
spec 46 112 1413
spec 7687 17 7688
spec 7683 625 7689
+ 4389 127
= 7691 1
= 569 1
* 620 1
+ 7694 112
+ 4389 112
= 7695 7696
imp 337 4092
imp 121 7698
spec 214 5 1413
spec 7699 1 7700
= 722 620
imp 7702 89
all 7703
imp 7704 89
= 619 846
imp 7706 89
all 7707
imp 7708 89
+ 1053 112
= 7710 569
+ 7694 127
= 7712 569
imp 7713 204
imp 7711 7714
imp 7709 7715
= 1334 1526
imp 7717 89
all 7718
imp 7719 89
+ 1206 127
= 7721 576
* 846 1
+ 7723 252
= 7724 576
imp 7725 204
imp 7722 7726
imp 7720 7727
all 7728
= 1609 1943
imp 7730 89
all 7731
imp 7732 89
+ 1527 252
= 7734 747
* 1526 1
+ 7736 17
= 7737 747
imp 7738 204
imp 7735 7739
imp 7733 7740
all 7741
all 7742
= 619 2238
imp 7744 89
all 7745
imp 7746 89
+ 1944 112
= 7748 780
* 1943 1
+ 7750 17
= 7751 780
imp 7752 204
imp 7749 7753
imp 7747 7754
all 7755
all 7756
all 7757
= 626 1286
= 629 1286
imp 7760 204
imp 7759 7761
imp 624 7762
all 7763
all 7764
all 7765
all 7766
spec 638 252 1413
spec 7767 127 7768
spec 7758 17 7769
spec 7743 112 7770
spec 7729 1 7771
spec 7716 5 7772
mp 7705 7773 1413
mp 630 7774 1413
mp 627 7775 1413
mp 108 7701 7776
= 1334 846
imp 7778 89
all 7779
imp 7780 89
= 7691 569
= 7695 569
imp 7783 337
imp 7782 7784
imp 7781 7785
= 1609 1526
imp 7787 89
all 7788
imp 7789 89
+ 1206 252
= 7791 576
+ 7723 127
= 7793 576
imp 7794 204
imp 7792 7795
imp 7790 7796
all 7797
= 1705 1943
imp 7799 89
all 7800
imp 7801 89
+ 1527 569
= 7803 747
imp 7804 7739
imp 7802 7805
all 7806
all 7807
spec 7758 112 7769
spec 7808 17 7809
spec 7798 5 7810
spec 7786 1 7811
mp 624 7812 1413
mp 627 7813 1413
mp 630 7814 1413
mp 204 7777 7815
subst 2847 5 1 7816 2855
subst 2727 1 5 7817 2729
refl 7678
law 7819
subst 7697 5 1 7818 7820
= 1 7710
refl 629
law 7823
subst 7822 629 252 1413 7824
subst 7693 629 7678 7821 7825
subst 7692 252 7678 7826 1413
mp 7679 7690 7827
mp 4261 1413 7828
intro 7829
gen 7830
mp 7677 1413 7831
intro 7832
dne 7833
mp 37 1413 7834
intro 7835
gen 7836
mp 647 1413 7837
intro 7838
dne 7839
intro 7840
mp 655 1413 1413
intro 7842
intro 7843
mp 657 1413 7844
intro 7845
dne 7846
mp 655 7841 7847
intro 7848
mp 360 1413 1413
intro 7850
intro 7851
mp 657 1413 7852
intro 7853
dne 7854
mp 360 7849 7855
intro 7856
mp 658 7857 1413
intro 7858
mp 648 1413 1413
intro 7860
intro 7861
mp 650 1413 7862
intro 7863
dne 7864
mp 648 7859 7865
intro 7866
mp 643 1413 1413
intro 7868
intro 7869
mp 650 1413 7870
intro 7871
dne 7872
mp 643 7867 7873
intro 7874
mp 651 7875 1413
intro 7876
intro 7877
gen 7878
gen 7879
gen 7880
gen 7881
mp 664 7675 7882
intro 7883
s 7691
+ 7885 1
= 7886 7691
imp 7887 89
all 7888
imp 7889 89
spec 181 626 1413
+ 7710 1
= 7892 7691
imp 7893 89
all 7894
imp 7895 89
= 7886 7710
imp 7897 89
all 7898
imp 7899 89
+ 4753 252
s 7901
+ 7902 1
* 846 17
+ 7904 127
= 7903 7905
imp 7906 89
all 7907
imp 7908 89
+ 7905 1
= 7910 5
imp 7911 89
all 7912
imp 7913 89
= 7903 5
imp 7915 89
all 7916
imp 7917 89
imp 7914 7918
imp 7909 7919
* 1526 127
+ 7921 569
s 7922
+ 7923 1
= 7924 17
imp 7925 89
all 7926
imp 7927 89
= 7924 5
imp 7929 89
all 7930
imp 7931 89
imp 108 7932
imp 7928 7933
all 7934
s 626
spec 125 7936 1413
spec 7935 629 7937
spec 7920 626 7938
+ 4389 620
+ 7940 1
= 7941 7710
imp 7942 89
all 7943
imp 7944 89
= 7886 7940
imp 7946 89
all 7947
imp 7948 89
+ 4753 846
= 7903 7950
imp 7951 89
all 7952
imp 7953 89
+ 7950 1
= 7955 5
imp 7956 89
all 7957
imp 7958 89
imp 7959 7918
imp 7954 7960
+ 625 618
spec 7935 7962 7937
spec 7961 629 7963
+ 4389 618
+ 7965 1
= 7966 7940
imp 7967 89
all 7968
imp 7969 89
= 7886 7965
imp 7971 89
all 7972
imp 7973 89
+ 4753 620
= 7903 7975
imp 7976 89
all 7977
imp 7978 89
+ 7975 1
= 7980 5
imp 7981 89
all 7982
imp 7983 89
imp 7984 7918
imp 7979 7985
+ 625 356
spec 7935 7987 7937
spec 7986 7962 7988
= 7936 7987
= 7885 1
imp 7991 7918
spec 110 7936 1413
spec 7992 7987 7993
= 1 7965
addS 625 112
law 7996
refl 7987
law 7998
subst 7995 7987 7936 7997 7999
mp 7990 7994 8000
mp 7974 7989 8001
+ 4389 1
= 8003 4389
imp 8004 89
all 8005
imp 8006 89
+ 4753 1
= 8008 4753
imp 8009 89
all 8010
imp 8011 89
+ 4753 5
= 7980 8013
imp 8014 89
all 8015
imp 8016 89
imp 1872 8017
imp 8012 8018
+ 7921 1
= 8020 7921
imp 8021 89
all 8022
imp 8023 89
+ 7921 17
+ 8025 1
+ 7921 5
= 8026 8027
imp 8028 89
all 8029
imp 8030 89
imp 108 8031
imp 8024 8032
all 8033
+ 5934 1
= 8035 112
imp 8036 89
all 8037
imp 8038 89
+ 5934 17
+ 8040 1
= 8041 135
imp 8042 89
all 8043
imp 8044 89
imp 108 8045
imp 8039 8046
all 8047
all 8048
spec 144 625 1413
spec 8049 625 8050
spec 8034 356 8051
spec 8019 618 8052
spec 92 625 1413
mp 8007 8053 8054
mp 624 8055 1413
mp 7970 8002 8056
mp 7949 7964 8057
+ 1053 1
= 8059 7710
imp 8060 89
all 8061
imp 8062 89
= 7941 1053
imp 8064 89
all 8065
imp 8066 89
= 7955 7904
imp 8068 89
all 8069
imp 8070 89
+ 7904 1
= 8072 5
imp 8073 89
all 8074
imp 8075 89
imp 8076 7959
imp 8071 8077
+ 7921 1526
+ 8079 1
= 8080 17
imp 8081 89
all 8082
imp 8083 89
= 8080 5
imp 8085 89
all 8086
imp 8087 89
imp 108 8088
imp 8084 8089
all 8090
spec 125 7962 1413
spec 8091 628 8092
spec 8078 629 8093
* 620 168
+ 8095 1
= 8096 1053
imp 8097 89
all 8098
imp 8099 89
= 7941 8095
imp 8101 89
all 8102
imp 8103 89
* 846 356
= 7955 8105
imp 8106 89
all 8107
imp 8108 89
+ 8105 1
= 8110 5
imp 8111 89
all 8112
imp 8113 89
imp 8114 7959
imp 8109 8115
* 618 6
spec 8091 8117 8092
spec 8116 628 8118
= 7962 8117
= 7940 1
imp 8121 7959
spec 110 7962 1413
spec 8122 8117 8123
= 1 8095
mulS 618 5
law 8126
refl 8117
law 8128
subst 8125 8117 7962 8127 8129
mp 8120 8124 8130
mp 8104 8119 8131
= 8110 1206
imp 8133 89
all 8134
imp 8135 89
imp 4586 8136
imp 4752 8137
= 1705 1526
imp 8139 89
all 8140
imp 8141 89
* 1526 17
+ 8143 1
= 8144 1527
imp 8145 89
all 8146
imp 8147 89
imp 108 8148
imp 8142 8149
all 8150
= 2008 112
imp 8152 89
all 8153
imp 8154 89
* 1943 17
+ 8156 1
= 8157 148
imp 8158 89
all 8159
imp 8160 89
imp 108 8161
imp 8155 8162
all 8163
all 8164
spec 157 618 1413
spec 8165 618 8166
spec 8151 6 8167
spec 8138 1 8168
mp 4748 8169 4786
mp 186 8170 1413
mp 8100 8132 8171
mp 8067 8094 8172
= 629 629
spec 8061 17 1413
mp 8174 8175 7824
intro 8176
mp 8063 8173 8177
mp 7945 8058 8178
mp 7900 7939 8179
= 629 626
= 7710 1
imp 8182 7914
spec 110 629 1413
spec 8183 626 8184
= 1 7691
refl 626
law 8187
subst 8186 626 252 1413 8188
subst 8182 252 626 8189 1413
mp 8181 8185 8190
mp 7896 8180 8191
mp 7890 7891 8192
intro 8193
mp 186 8194 5097
intro 8195
dne 8196
intro 8197
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
gen 8203
gen 8204
gen 8205
mp 639 7884 8206
intro 8207
imp 2727 89
spec 210 1 1413
spec 209 5 8210
imp 345 337
spec 206 5 1413
spec 8212 1 8213
mp 200 8214 1413
mp 204 8211 8215
imp 4092 121
spec 110 5 1413
spec 8217 1 8218
subst 2727 1 5 1413 2729
mp 104 8219 8220
mp 108 1413 8221
intro 8222
mp 8209 8216 8223
intro 8224
gen 8225
gen 8226
mp 617 8208 8227
intro 8228
+ 5 243
= 8230 127
spec 7073 243 1413
* 5 485
+ 17 8233
= 8234 1
= 25 42
spec 15 5 1413
spec 8236 243 8237
subst 8235 244 127 7650 8238
mp 8231 8232 8239
intro 8240
mp 7075 1413 8241
intro 8242
gen 8243
mp 247 7642 8244
intro 8245
dne 8246
intro 8247
gen 8248
gen 8249
gen 8250
gen 8251
mp 614 8229 8252
intro 8253
= 7 127
imp 8255 89
all 8256
imp 8257 89
* 6 252
s 8259
* 8260 1
* 6923 17
s 8262
= 8261 8263
imp 8264 89
all 8265
imp 8266 89
imp 8258 8267
all 8268
imp 8269 89
all 8270
imp 204 425
imp 302 8272
all 8273
* 6 569
s 8275
* 8276 1
* 5534 17
s 8278
= 8277 8279
imp 8280 89
all 8281
imp 8282 89
imp 480 8283
all 8284
imp 8285 89
all 8286
imp 8287 89
imp 8274 8288
imp 417 8289
spec 499 17 1413
spec 8290 5 8291
mp 550 8292 1413
mp 557 8293 1413
+ 6928 112
= 5 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 7505 8300
imp 8301 89
imp 756 6573
imp 740 8303
all 8304
all 8305
imp 8306 89
imp 8302 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
s 7644
* 484 252
+ 8314 17
* 8313 8315
+ 252 8316
= 8317 519
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 517 8322
imp 8323 89
* 6954 112
s 8325
* 6953 576
+ 8327 127
* 8326 8328
+ 576 8329
= 8330 578
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 575 8335
imp 8336 89
imp 585 8337
imp 568 8338
all 8339
all 8340
imp 8341 89
imp 8324 8342
imp 8343 89
s 375
* 237 127
+ 8346 5
* 8345 8347
+ 127 8348
spec 8310 8349 1413
= 25 484
imp 8351 89
all 8352
imp 8353 89
imp 121 5762
spec 175 5 1413
spec 8355 237 8356
= 128 484
imp 8358 89
all 8359
imp 8360 89
= 113 252
imp 8362 89
all 8363
imp 8364 89
imp 5011 121
imp 8365 8366
imp 108 692
imp 1419 8368
all 8369
spec 125 5 1413
spec 8370 112 8371
spec 8367 237 8372
mp 1648 8373 1413
+ 5432 1
= 8375 484
imp 8376 89
all 8377
imp 8378 89
= 128 5432
imp 8380 89
all 8381
imp 8382 89
* 51 252
= 1277 8384
imp 8385 89
all 8386
imp 8387 89
+ 8384 1
= 8389 5
imp 8390 89
all 8391
imp 8392 89
imp 8393 5011
imp 8388 8394
= 1461 17
imp 8396 89
all 8397
imp 8398 89
imp 108 6366
imp 8399 8400
all 8401
spec 125 112 1413
spec 8402 4881 8403
spec 8395 237 8404
= 112 4881
imp 4262 5011
spec 110 112 1413
spec 8407 4881 8408
= 1 5432
spec 56 112 1413
refl 4881
law 8412
subst 8410 4881 112 8411 8413
mp 8406 8409 8414
mp 8383 8405 8415
= 128 127
imp 8417 89
all 8418
imp 8419 89
= 289 356
imp 8421 89
all 8422
imp 8423 89
= 289 618
imp 8425 89
all 8426
imp 8427 89
= 8389 625
imp 8429 89
all 8430
imp 8431 89
imp 5011 8432
imp 8428 8433
= 289 620
imp 8435 89
all 8436
imp 8437 89
+ 4475 1
= 8439 1053
imp 8440 89
all 8441
imp 8442 89
imp 108 8443
imp 8438 8444
all 8445
= 8439 148
imp 8447 89
all 8448
imp 8449 89
imp 108 8450
imp 550 8451
all 8452
all 8453
spec 157 51 1413
spec 8454 168 8455
spec 8446 112 8456
spec 8434 112 8457
spec 293 17 1413
mp 8424 8458 8459
spec 92 112 1413
mp 8420 8460 8461
mp 8379 8416 8462
mp 8361 8374 8463
mp 8354 8357 8464
mp 517 1413 8465
* 1 8347
+ 8467 127
* 8468 238
+ 8469 5
= 8349 8470
spec 8319 8468 1413
s 527
* 8473 8315
+ 252 8474
* 1 8315
+ 8476 252
* 8477 485
+ 8478 17
= 8475 8479
s 7506
* 6922 569
+ 8482 5
* 8481 8483
+ 569 8484
* 1 8483
+ 8486 569
* 8487 6923
+ 8488 5
= 8485 8489
all 8490
s 7529
* 6953 17
+ 8493 5
* 8492 8494
+ 17 8495
* 1 8494
+ 8497 17
* 8498 6954
+ 8499 5
= 8496 8500
all 8501
all 8502
spec 512 237 1413
spec 8503 127 8504
spec 8491 5 8505
spec 8480 1 8506
mp 8471 8472 8507
intro 8508
mp 8321 8466 8509
intro 8510
mp 8324 1413 8511
= 7584 8329
imp 8513 89
all 8514
imp 8515 89
* 6096 1
= 8517 5
imp 8518 89
all 8519
imp 8520 89
+ 747 5
= 8522 6133
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 6132 8527
imp 8528 89
imp 8521 8529
imp 6140 8530
+ 8482 112
* 8263 8532
= 169 6142
imp 8534 89
all 8535
imp 8536 89
+ 6147 17
= 780 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8537 8543
imp 8544 89
* 6142 1
= 8546 5
imp 8547 89
all 8548
imp 8549 89
+ 780 5
= 8551 8538
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8537 8556
imp 8557 89
imp 8550 8558
imp 8545 8559
all 8560
= 169 6690
imp 8562 89
all 8563
imp 8564 89
+ 6695 17
= 1286 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8565 8571
imp 8572 89
* 6690 1
= 8574 5
imp 8575 89
all 8576
imp 8577 89
+ 1286 5
= 8579 8566
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8565 8584
imp 8585 89
imp 8578 8586
imp 8573 8587
all 8588
all 8589
= 1467 519
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 517 8595
imp 8596 89
+ 1467 5
= 8598 519
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 517 8603
imp 8604 89
imp 531 8605
imp 8597 8606
all 8607
all 8608
all 8609
spec 545 569 1413
spec 8610 252 8611
spec 8590 5 8612
spec 8561 1 8613
spec 8531 8533 8614
mp 585 8615 1413
= 7584 8326
imp 8617 89
all 8618
imp 8619 89
* 846 576
s 8621
* 8622 127
s 8623
= 8517 8624
imp 8625 89
all 8626
imp 8627 89
* 8624 5
= 8517 8629
imp 8630 89
all 8631
imp 8632 89
imp 8628 8633
= 8546 17
imp 8635 89
all 8636
imp 8637 89
= 8546 69
imp 8639 89
all 8640
imp 8641 89
imp 8638 8642
all 8643
spec 322 8260 1413
spec 8644 8263 8645
spec 8634 8532 8646
= 7 569
imp 8648 89
all 8649
imp 8650 89
* 6 576
s 8652
* 8653 1
= 8654 8624
imp 8655 89
all 8656
imp 8657 89
imp 8651 8658
spec 8659 5 1413
mp 568 8660 1413
mp 8620 8647 8661
mp 8516 8616 8662
intro 8663
intro 8664
gen 8665
gen 8666
mp 8341 8512 8667
intro 8668
mp 8344 8350 8669
intro 8670
mp 8312 1413 8671
intro 8672
gen 8673
mp 8271 8294 8674
intro 8675
dne 8676
intro 8677
intro 8678
intro 8679
gen 8680
gen 8681
gen 8682
gen 8683
mp 609 8254 8684
intro 8685
mp 517 1413 1413
intro 8687
intro 8688
mp 525 1413 8689
intro 8690
dne 8691
mp 517 1413 8692
mp 523 1413 1413
intro 8694
intro 8695
mp 525 1413 8696
intro 8697
dne 8698
+ 569 17
= 8700 8295
imp 8701 89
all 8702
imp 8703 89
= 7506 17
imp 8705 89
all 8706
+ 576 112
+ 6959 127
= 8708 8709
imp 8710 89
all 8711
imp 8712 89
* 8 6923
+ 8714 112
= 8700 8715
spec 8711 8 1413
* 18 6954
+ 8718 127
= 3769 8719
* 5 6923
+ 8721 112
= 1 576
refl 569
law 8724
subst 8723 569 8722 1413 8725
* 17 6954
+ 8727 127
+ 8728 1
= 8729 8719
* 6954 5
= 1 8731
refl 7506
law 8733
subst 8732 7506 17 1413 8734
subst 4265 17 7506 8735 4273
+ 8728 8731
= 8737 1
* 127 252
* 1 8739
* 5 8739
+ 253 112
+ 8741 8742
+ 5 8743
+ 2180 8744
+ 8740 8745
+ 1 8746
= 1 8719
= 8719 1
+ 8741 253
+ 5 8750
+ 2180 8751
+ 8740 8752
+ 1 8753
+ 8754 112
* 252 569
* 5 8756
* 17 8756
+ 8758 4263
+ 17 8759
+ 975 8760
+ 8757 8761
+ 5 8762
+ 8763 127
= 8764 1
+ 8753 112
+ 1 8766
+ 8762 127
+ 5 8768
= 8769 8
= 8768 1
+ 8752 112
+ 8740 8772
+ 8761 127
+ 8757 8774
+ 8757 1
= 8775 8776
= 8774 1
+ 8751 112
+ 2180 8779
+ 8760 127
+ 975 8781
= 8782 2156
= 8781 1
+ 8750 112
+ 5 8785
+ 8759 127
+ 17 8787
= 8788 25
+ 8759 1
+ 4263 1
+ 8758 8791
= 8790 8792
* 569 576
* 112 8794
+ 8795 5
+ 8796 1
+ 8795 8
= 8797 8798
all 8799
spec 23 8741 1413
spec 8800 253 8801
spec 8793 112 8802
refl 8786
law 8804
subst 8789 8785 8743 8803 8805
+ 8760 1
+ 17 8790
= 8807 8808
+ 112 8
= 159 8810
all 8811
spec 23 5 1413
spec 8812 8750 8813
spec 8809 112 8814
subst 8784 8786 8744 8806 8815
refl 8780
law 8817
subst 8783 8779 8744 8816 8818
+ 8761 1
+ 975 8807
= 8820 8821
+ 2161 5
+ 8823 1
+ 2161 8
= 8824 8825
all 8826
spec 23 2180 1413
spec 8827 8751 8828
spec 8822 112 8829
subst 8778 8780 8745 8819 8830
refl 8773
law 8832
subst 8777 8772 8745 8831 8833
+ 8762 1
+ 8757 8820
= 8835 8836
* 17 8794
+ 8838 5
+ 8839 1
+ 8838 8
= 8840 8841
all 8842
spec 23 8740 1413
spec 8843 8752 8844
spec 8837 112 8845
subst 8771 8773 8746 8834 8846
refl 8767
law 8848
subst 8770 8766 8746 8847 8849
+ 8763 1
+ 5 8835
= 8851 8852
spec 23 1 1413
spec 22 8753 8854
spec 8853 112 8855
subst 8765 8767 8747 8850 8856
= 8719 7680
= 8718 1
+ 8739 252
+ 51 8860
* 13 8861
+ 5 17
+ 8756 569
+ 51 8864
* 8863 8865
= 8866 1
+ 8740 2180
+ 1 8868
+ 8869 8751
+ 8757 975
+ 5 8871
+ 8872 8760
= 8873 1
+ 8868 8751
+ 1 8875
+ 8871 8760
+ 5 8877
= 8878 8
+ 8871 1
+ 8757 2156
= 8880 8881
spec 8843 2180 8844
spec 8882 8751 8883
refl 8876
law 8885
subst 8879 8875 8753 8884 8886
+ 8872 1
+ 5 8880
= 8888 8889
spec 22 8868 8854
spec 8890 8751 8891
subst 8874 8876 8754 8887 8892
* 1 8861
* 5 8861
+ 8894 8895
* 5 8865
* 17 8865
+ 8897 8898
= 8899 1
+ 8869 8895
+ 8872 8898
= 8902 8888
= 8898 1
* 5 51
* 5 8860
+ 8905 8906
* 17 51
* 17 8864
+ 8908 8909
= 8910 1
+ 5 8906
+ 17 8909
= 8913 25
+ 8756 1
* 17 8915
+ 8758 70
= 8916 8917
* 112 8
+ 148 311
= 8919 8920
all 8921
spec 74 5 1413
spec 8922 8739 8923
spec 8918 252 8924
refl 8912
law 8926
subst 8914 8906 8750 8925 8927
+ 1 8909
= 8910 8929
refl 8907
law 8931
subst 8930 8905 5 3482 8932
subst 8911 8912 8751 8928 8933
* 17 289
+ 8908 70
= 8935 8936
spec 8922 51 8923
spec 8937 8860 8938
subst 8904 8907 8751 8934 8939
refl 8901
law 8941
subst 8903 8895 8751 8940 8942
+ 1 8898
= 8899 8944
= 8897 1
* 1 8860
+ 52 8947
* 5 8864
+ 8905 8949
= 8950 1
+ 1 8947
+ 5 8949
= 8953 8
* 5 8915
+ 8757 59
= 8955 8956
spec 74 1 1413
spec 73 8739 8958
spec 8957 252 8959
refl 8952
law 8961
subst 8954 8947 8868 8960 8962
+ 1 8949
= 8950 8964
spec 53 1 1413
refl 8948
law 8967
subst 8965 52 1 8966 8968
subst 8951 8952 8869 8963 8969
* 5 289
+ 8905 59
= 8971 8972
spec 73 51 8958
spec 8973 8860 8974
subst 8946 8948 8869 8970 8975
refl 8896
law 8977
subst 8945 8894 8869 8976 8978
subst 8900 8901 8870 8943 8979
* 8863 1
+ 59 70
= 8981 8982
spec 80 1 1413
spec 79 5 8984
spec 8983 8861 8985
subst 8867 8896 8870 8980 8986
subst 8867 8870 8754 8893 8987
* 13 6923
* 8863 6954
= 8990 8981
= 6954 1
+ 8860 51
+ 8864 51
= 8994 1
+ 51 252
+ 8739 8996
+ 8756 289
+ 51 8915
= 8998 8999
+ 8794 8
+ 8794 1
+ 5 9002
= 9001 9003
all 9004
spec 34 8739 1413
spec 9005 51 9006
spec 9000 252 9007
+ 8739 3812
+ 569 51
+ 8756 9010
= 9011 8915
+ 1 569
= 1461 9013
spec 15 252 1413
spec 9014 51 9015
refl 9009
law 9017
subst 9012 3812 8996 9016 9018
+ 8864 1
+ 8756 1461
= 9020 9021
+ 8794 5
+ 9023 1
= 9024 9001
all 9025
spec 23 8739 1413
spec 9026 252 9027
spec 9022 51 9028
subst 8995 9009 8997 9019 9029
subst 8995 8997 8861 9008 9030
s 8860
= 1 8994
+ 8860 0
s 9034
+ 8864 0
s 9036
= 9037 193
add0 8860
law 9039
refl 9035
law 9041
subst 9038 9034 8860 9040 9042
addS 8860 0
law 9044
subst 8995 9035 9032 9043 9045
refl 8993
law 9047
subst 9033 8993 9032 9046 9048
= 6954 193
= 6953 1
* 3798 252
* 8996 569
= 9053 1
+ 252 8739
spec 9014 8739 9015
+ 8384 8739
* 51 569
+ 9058 8756
+ 1 8756
= 9059 9060
spec 56 252 1413
refl 9057
law 9063
subst 9061 8384 252 9062 9064
* 8996 1
+ 55 2898
= 9066 9067
+ 51 5
* 9069 1
+ 55 59
= 9070 9071
all 9072
spec 80 51 1413
spec 9073 127 9074
spec 9068 252 9075
subst 9054 9057 9055 9065 9076
subst 9054 9055 8860 9056 9077
= 6953 3541
= 620 1
= 1 3812
= 3812 1
+ 127 0
s 9083
= 3393 193
add0 127
law 9086
refl 9084
law 9088
subst 9085 9083 127 9087 9089
addS 127 0
law 9091
subst 9082 9084 618 9090 9092
refl 3810
law 9094
subst 9081 3810 618 9093 9095
subst 9080 3810 3798 3815 9096
refl 6922
law 9098
subst 9079 618 3798 9097 9099
subst 9051 9052 8860 9078 9100
refl 6923
law 9102
subst 9050 6922 8860 9101 9103
subst 8992 9032 8993 9049 9104
subst 8992 8993 8861 9031 9105
refl 8989
law 9107
subst 8991 6923 8861 9106 9108
= 8718 6959
spec 8236 1 8237
refl 8714
law 9112
subst 9110 8 13 9111 9113
subst 8859 8989 8862 9109 9114
subst 8859 8862 8754 8988 9115
refl 8715
law 9117
subst 8858 8714 8754 9116 9118
subst 8749 8755 8747 8857 9119
subst 8748 8715 8747 9120 9118
+ 8744 8869
+ 4263 127
+ 8758 9123
+ 17 9124
+ 9125 8872
= 9126 1
+ 2180 8743
+ 8740 9128
+ 1 9129
+ 5 9130
+ 975 9124
+ 8757 9132
+ 5 9133
+ 17 9134
= 9135 1
+ 5 9129
+ 1 9137
+ 17 9133
+ 5 9139
= 9140 8
= 9139 1
+ 5 9128
+ 8740 9143
+ 17 9132
+ 8757 9145
= 9146 8776
+ 17 2156
+ 975 25
= 9148 9149
+ 5 113
= 8810 9151
all 9152
spec 34 5 1413
spec 9153 2180 9154
spec 9150 8743 9155
refl 9144
law 9157
subst 9147 9143 8745 9156 9158
+ 17 8776
+ 8757 25
= 9160 9161
spec 9153 8740 9154
spec 9162 9128 9163
subst 9142 9144 8746 9159 9164
refl 9138
law 9166
subst 9141 9137 8746 9165 9167
spec 9153 1 9154
spec 32 9129 9169
subst 9136 9138 8747 9168 9170
+ 8743 8869
+ 5 9172
+ 9124 8872
+ 17 9174
= 9175 25
= 9174 1
+ 2180 8742
+ 8740 9178
+ 1 9179
+ 8741 9180
+ 975 9123
+ 8757 9182
+ 5 9183
+ 8758 9184
= 9185 1
+ 8741 9179
+ 1 9187
+ 8758 9183
+ 5 9189
= 9190 8
= 9189 1
+ 8741 9178
+ 8740 9193
+ 8758 9182
+ 8757 9195
= 9196 8776
+ 8758 2156
+ 8758 1
+ 975 9199
= 9198 9200
+ 8795 1
+ 5 9202
= 8798 9203
all 9204
spec 34 8741 1413
spec 9205 2180 9206
spec 9201 8742 9207
refl 9194
law 9209
subst 9197 9193 9128 9208 9210
+ 8758 8776
+ 8757 9199
= 9212 9213
spec 9205 8740 9206
spec 9214 9178 9215
subst 9192 9194 9129 9211 9216
refl 9188
law 9218
subst 9191 9187 9129 9217 9219
+ 8758 8
+ 5 9199
= 9221 9222
spec 9205 1 9206
spec 9223 9179 9224
subst 9186 9188 9130 9220 9225
+ 8742 8869
+ 8741 9227
+ 9123 8872
+ 8758 9229
= 9230 9199
= 9229 1
+ 2180 112
+ 8740 9233
+ 1 9234
+ 253 9235
+ 975 127
+ 8757 9237
+ 5 9238
+ 4263 9239
= 9240 1
+ 253 9234
+ 1 9242
+ 4263 9238
+ 5 9244
= 9245 8
= 9244 1
+ 253 9233
+ 8740 9248
+ 4263 9237
+ 8757 9250
= 9251 8776
+ 4263 2156
+ 975 8791
= 9253 9254
+ 5153 8
+ 5153 1
+ 5 9257
= 9256 9258
all 9259
spec 34 253 1413
spec 9260 2180 9261
spec 9255 112 9262
refl 9249
law 9264
subst 9252 9248 9178 9263 9265
+ 4263 8776
+ 8757 8791
= 9267 9268
spec 9260 8740 9261
spec 9269 9233 9270
subst 9247 9249 9179 9266 9271
refl 9243
law 9273
subst 9246 9242 9179 9272 9274
+ 4263 8
+ 5 8791
= 9276 9277
spec 9260 1 9261
spec 9278 9234 9279
subst 9241 9243 9180 9275 9280
+ 112 8869
+ 253 9282
+ 127 8872
+ 4263 9284
= 9285 8791
= 9284 1
+ 112 8868
+ 1 9288
+ 127 8871
+ 5 9290
= 9291 8
= 9290 1
+ 112 2180
+ 8740 9294
+ 127 975
+ 8757 9296
= 9297 8776
= 128 7680
spec 15 112 1413
spec 9299 2180 9300
refl 9295
law 9302
subst 9298 9294 9233 9301 9303
+ 127 8776
+ 8757 128
= 9305 9306
+ 252 8
+ 5 1277
= 9308 9309
all 9310
spec 34 112 1413
spec 9311 8740 9312
spec 9307 2180 9313
subst 9293 9295 9234 9304 9314
refl 9289
law 9316
subst 9292 9288 9234 9315 9317
spec 9311 1 9312
spec 3805 8868 9319
subst 9287 9289 9235 9318 9320
refl 9283
law 9322
subst 9286 9282 9235 9321 9323
+ 9123 1
+ 4263 128
= 9325 9326
+ 5153 5
+ 9328 1
= 9329 9256
all 9330
spec 23 253 1413
spec 9331 112 9332
spec 9327 8869 9333
subst 9232 9283 9236 9324 9334
subst 9232 9236 9180 9281 9335
refl 9228
law 9337
subst 9231 9227 9180 9336 9338
+ 9124 1
+ 8758 9325
= 9340 9341
spec 8800 8742 8801
spec 9342 8869 9343
subst 9177 9228 9181 9339 9344
subst 9177 9181 9130 9226 9345
refl 9173
law 9347
subst 9176 9172 9130 9346 9348
+ 9125 1
+ 17 9340
= 9350 9351
spec 8812 8743 8813
spec 9352 8869 9353
subst 9127 9173 9131 9349 9354
subst 9127 9131 8747 9171 9355
+ 8744 7506
+ 9125 8731
= 9358 9350
= 8731 1
* 8861 1
* 8865 5
= 9362 1
* 8860 1
+ 55 9364
* 8864 5
+ 218 9366
= 9367 1
+ 1 9364
+ 5 9366
= 9370 8
= 9366 1
* 8739 1
+ 9373 2898
* 8756 5
* 569 5
+ 9375 9376
= 9377 1
+ 8740 2898
+ 8757 9376
= 9380 8776
* 569 1
= 9382 3541
spec 66 252 1413
spec 9383 1 9384
refl 9379
law 9386
subst 9381 2898 2180 9385 9387
+ 1 9376
= 9377 9389
= 9375 1
* 127 2180
* 252 975
= 9393 1
* 2811 252
* 253 1
* 5 2898
= 9396 9397
spec 85 127 3671
spec 9398 252 9399
* 2893 252
* 3685 569
= 9402 3541
= 2898 2180
spec 66 127 1413
spec 9404 1 9405
refl 9401
law 9407
subst 9403 2893 2811 9406 9408
= 1 9402
* 9376 1
* 569 59
= 9411 9412
all 9413
spec 86 127 1413
spec 9414 1 9415
spec 3688 252 9416
subst 9410 9401 9392 9417 9408
subst 9394 9401 9395 9409 9418
subst 9394 9395 8740 9400 9419
* 127 2898
* 252 9376
= 9422 2898
refl 9421
law 9424
subst 9423 2898 2180 9385 9425
* 8756 1
* 252 9382
= 9427 9428
spec 9414 252 9415
spec 9429 1 9430
subst 9391 9421 9392 9426 9431
subst 9391 9392 8740 9420 9432
refl 9374
law 9434
subst 9390 9373 8740 9433 9435
subst 9378 9379 8868 9388 9436
* 8864 1
+ 9427 9382
= 9438 9439
* 9023 1
* 8794 1
+ 9442 59
= 9441 9443
all 9444
spec 80 8739 1413
spec 9445 252 9446
spec 9440 1 9447
subst 9372 9374 8868 9437 9448
refl 9369
law 9450
subst 9371 9364 8868 9449 9451
+ 1 9366
= 9367 9453
spec 56 1 1413
refl 9365
law 9456
subst 9454 55 1 9455 9457
subst 9368 9369 8869 9452 9458
* 8865 1
+ 55 9438
= 9460 9461
spec 9073 8860 9074
spec 9462 1 9463
subst 9363 9365 8869 9459 9464
= 8731 64
subst 9466 6923 8861 9106 8734
subst 9360 9361 8869 9465 9467
refl 9357
law 9469
subst 9359 7506 8869 9468 9470
+ 1 8731
= 8737 9472
= 8728 1
= 8728 7680
= 8727 1
= 8727 70
refl 8721
law 9478
subst 9477 6923 8861 9106 9479
subst 9476 8895 8751 8940 9480
refl 8722
law 9482
subst 9475 8721 8751 9481 9483
subst 9474 8779 8744 8816 9484
+ 8722 7506
refl 9486
law 9487
subst 9473 8722 8744 9485 9488
subst 8738 9357 9122 9471 9489
subst 8738 9122 8747 9356 9490
subst 8738 8747 8715 9121 9491
subst 8730 7506 17 8736 9492
subst 8720 8722 569 8726 9493
mp 8716 8717 9494
intro 9495
mp 8713 1413 9496
intro 9497
gen 9498
mp 8707 1413 9499
intro 9500
dne 9501
mp 8704 1413 9502
intro 9503
gen 9504
mp 522 8699 9505
intro 9506
dne 9507
mp 536 8693 9508
intro 9509
intro 9510
intro 9511
gen 9512
gen 9513
gen 9514
gen 9515
gen 9516
mp 546 8686 9517
intro 9518
+ 3389 17
* 723 9520
+ 112 9521
= 9522 1
* 5 112
* 1 9524
* 17 112
* 1 9526
* 112 112
* 17 9528
* 1 9529
+ 17 9526
+ 5 9531
+ 9530 9532
+ 9527 9533
+ 9525 9534
+ 64 9535
* 5 9520
+ 9537 112
* 9538 618
+ 9539 17
= 1 9540
= 9540 1
+ 9530 9531
+ 9527 9543
+ 9525 9544
+ 64 9545
+ 9546 5
* 5 17
* 5 5292
* 112 127
* 5 9550
* 127 127
* 112 9552
* 5 9553
+ 112 9550
+ 9554 9555
+ 9551 9556
+ 9549 9557
+ 9548 9558
+ 9559 17
= 9560 1
+ 9545 5
+ 64 9562
+ 9558 17
+ 9548 9564
+ 9548 1
= 9565 9566
= 9564 1
+ 9544 5
+ 9525 9569
+ 9557 17
+ 9549 9571
+ 9549 1
= 9572 9573
= 9571 1
+ 9543 5
+ 9527 9576
+ 9556 17
+ 9551 9578
+ 9551 1
= 9579 9580
= 9578 1
+ 9531 5
+ 9530 9583
+ 9555 17
+ 9554 9585
+ 9554 1
= 9586 9587
= 9585 1
+ 5 9526
+ 17 9590
+ 112 25
+ 17 113
= 9592 9593
spec 3806 5 3807
spec 9594 9526 9595
+ 9526 5
+ 17 9597
+ 9550 17
+ 112 9599
= 9600 113
+ 9550 1
+ 1 9550
= 9602 9603
spec 15 9526 1413
spec 9604 5 9605
refl 9598
law 9607
subst 9601 9597 9590 9606 9608
+ 9555 1
+ 112 9602
= 9610 9611
spec 3825 9526 3826
spec 9612 5 9613
subst 9589 9598 9591 9609 9614
subst 9589 9591 9532 9596 9615
refl 9584
law 9617
subst 9588 9583 9532 9616 9618
+ 9556 1
+ 9554 9610
= 9620 9621
* 252 252
* 127 9623
* 17 9624
+ 9625 5
+ 9626 1
+ 9625 8
= 9627 9628
all 9629
spec 23 9530 1413
spec 9630 9531 9631
spec 9622 5 9632
subst 9582 9584 9533 9619 9633
refl 9577
law 9635
subst 9581 9576 9533 9634 9636
+ 9557 1
+ 9551 9620
= 9638 9639
* 17 8739
+ 9641 5
+ 9642 1
+ 9641 8
= 9643 9644
all 9645
spec 23 9527 1413
spec 9646 9543 9647
spec 9640 5 9648
subst 9575 9577 9534 9637 9649
refl 9570
law 9651
subst 9574 9569 9534 9650 9652
+ 9558 1
+ 9549 9638
= 9654 9655
* 17 854
+ 9657 5
+ 9658 1
+ 9657 8
= 9659 9660
all 9661
spec 23 9525 1413
spec 9662 9544 9663
spec 9656 5 9664
subst 9568 9570 9535 9653 9665
refl 9563
law 9667
subst 9567 9562 9535 9666 9668
+ 9559 1
+ 9548 9654
= 9670 9671
+ 9597 1
+ 9526 8
= 9673 9674
all 9675
spec 23 64 1413
spec 9676 9545 9677
spec 9672 5 9678
subst 9561 9563 9536 9669 9679
= 9540 42
= 9539 1
+ 9527 17
+ 64 9683
* 9684 3742
+ 9551 112
+ 9548 9686
* 9687 3798
= 9688 1
+ 64 9525
+ 9690 9544
+ 9548 9549
+ 9692 1
+ 9548 9573
= 9693 9694
spec 9676 9525 9677
spec 9695 9544 9696
* 64 3742
* 9683 3742
+ 9698 9699
* 9548 3798
* 9686 3798
+ 9701 9702
= 9703 1
+ 9690 9699
+ 9692 9702
= 9706 9693
= 9702 1
+ 9527 9530
+ 9709 9531
+ 9551 9554
+ 9711 1
+ 9551 9587
= 9712 9713
spec 9646 9530 9647
spec 9714 9531 9715
* 9527 3742
* 17 3742
+ 9717 9718
* 9551 3798
* 112 3798
+ 9720 9721
= 9722 1
+ 9709 9718
+ 9711 9721
= 9725 9712
= 9721 1
+ 8908 9526
* 112 51
+ 9729 9550
= 9730 9603
spec 53 17 1413
refl 9728
law 9733
subst 9731 8908 17 9732 9734
* 112 289
+ 9729 311
= 9736 9737
* 127 8
+ 2968 2893
= 9739 9740
all 9741
spec 74 17 1413
spec 9742 51 9743
spec 9738 112 9744
subst 9727 9728 9531 9735 9745
refl 9724
law 9747
subst 9726 9718 9531 9746 9748
+ 1 9721
= 9722 9750
= 9720 1
* 9527 51
* 9527 112
+ 9753 9754
* 9551 51
* 9551 127
+ 9756 9757
= 9758 1
+ 9527 9754
+ 9551 9757
= 9761 9580
= 9757 1
* 9526 112
* 1 9764
* 9550 127
* 5 9766
= 9767 59
* 9550 1
* 112 2893
= 9769 9770
all 3684
spec 86 17 1413
spec 9772 112 9773
spec 9771 112 9774
refl 9765
law 9776
subst 9768 9764 9529 9775 9777
* 9551 1
* 5 9769
= 9779 9780
spec 85 9526 3671
spec 9781 112 9782
subst 9763 9765 9530 9778 9783
refl 9760
law 9785
subst 9762 9754 9530 9784 9786
+ 1 9757
= 9758 9788
spec 53 9527 1413
refl 9755
law 9791
subst 9789 9753 9527 9790 9792
subst 9759 9760 9709 9787 9793
* 9551 289
+ 9756 9779
= 9795 9796
* 9641 8
* 9641 5
* 9641 1
+ 9799 9800
= 9798 9801
all 9802
spec 74 9527 1413
spec 9803 51 9804
spec 9797 112 9805
subst 9752 9755 9709 9794 9806
refl 9719
law 9808
subst 9751 9717 9709 9807 9809
subst 9723 9724 9710 9749 9810
* 9686 1
+ 9779 311
= 9812 9813
* 9642 1
+ 9800 59
= 9815 9816
all 9817
spec 80 9527 1413
spec 9818 17 9819
spec 9814 3742 9820
subst 9708 9719 9710 9811 9821
subst 9708 9710 9544 9716 9822
refl 9705
law 9824
subst 9707 9699 9544 9823 9825
+ 1 9702
= 9703 9827
= 9701 1
* 64 51
* 64 112
+ 9830 9831
* 9548 51
* 9548 127
+ 9833 9834
= 9835 1
+ 64 9831
+ 9548 9834
= 9838 9566
* 9548 1
* 5 70
= 9840 9841
spec 85 5 3671
spec 9842 112 9843
refl 9837
law 9845
subst 9839 9831 9525 9844 9846
+ 1 9834
= 9835 9848
spec 53 64 1413
refl 9832
law 9851
subst 9849 9830 64 9850 9852
subst 9836 9837 9690 9847 9853
* 9548 289
+ 9833 9840
= 9855 9856
* 9526 8
* 9526 5
* 9526 1
+ 9859 9860
= 9858 9861
all 9862
spec 74 64 1413
spec 9863 51 9864
spec 9857 112 9865
subst 9829 9832 9690 9854 9866
refl 9700
law 9868
subst 9828 9698 9690 9867 9869
subst 9704 9705 9691 9826 9870
* 9687 1
+ 9840 9812
= 9872 9873
* 9597 1
+ 9860 59
= 9875 9876
all 9877
spec 80 64 1413
spec 9878 9683 9879
spec 9874 3742 9880
subst 9689 9700 9691 9871 9881
subst 9689 9691 9546 9697 9882
* 9684 356
* 9687 618
= 9885 9872
= 618 1
spec 9299 51 9300
= 1 3810
= 3810 1
= 9084 193
add0 112
law 9892
refl 3777
law 9894
subst 9891 3515 112 9893 9895
addS 112 0
law 9897
subst 9890 3777 356 9896 9898
refl 3773
law 9900
subst 9889 3773 356 9899 9901
subst 9887 3773 3742 9888 9902
refl 9884
law 9904
subst 9886 356 3742 9903 9905
* 1 618
= 9539 9907
= 9538 1
+ 64 9527
+ 9910 17
+ 9548 9551
+ 9912 1
+ 9548 9580
= 9913 9914
spec 9676 9527 9677
spec 9915 17 9916
= 9538 3769
= 9537 1
* 1 9590
* 5 25
+ 9548 59
= 9921 9922
spec 73 5 8958
spec 9923 9526 9924
= 9537 59
= 9520 1
= 9520 42
spec 3675 17 3676
refl 502
law 9930
subst 9928 406 9526 9929 9931
subst 9927 9597 9590 9606 9932
refl 505
law 9934
subst 9926 502 9590 9933 9935
subst 9919 9920 9910 9925 9936
refl 506
law 9938
subst 9918 505 9910 9937 9939
subst 9909 9911 9684 9917 9940
refl 507
law 9942
subst 9908 506 9684 9941 9943
subst 9682 9884 9685 9906 9944
subst 9682 9685 9546 9883 9945
refl 508
law 9947
subst 9681 507 9546 9946 9948
subst 9542 9547 9536 9680 9949
subst 9541 508 9536 9950 9948
+ 9530 9590
+ 9527 9952
+ 9525 9953
+ 64 9954
+ 17 9955
+ 17 9550
+ 9554 9957
+ 9551 9958
+ 9549 9959
+ 9548 9960
+ 112 9961
= 9962 1
+ 17 9954
+ 64 9964
+ 112 9960
+ 9548 9966
= 9967 9566
= 9966 1
+ 17 9953
+ 9525 9970
+ 112 9959
+ 9549 9972
= 9973 9573
= 9972 1
+ 17 9952
+ 9527 9976
+ 112 9958
+ 9551 9978
= 9979 9580
= 9978 1
+ 9530 9591
+ 112 9957
+ 9554 9983
= 9984 9587
refl 9982
law 9986
subst 9985 9591 9532 9596 9987
+ 112 9587
+ 9554 113
= 9989 9990
spec 3806 9530 3807
spec 9991 9590 9992
subst 9981 9982 9533 9988 9993
refl 9977
law 9995
subst 9980 9976 9533 9994 9996
+ 112 9580
+ 9551 113
= 9998 9999
spec 3806 9527 3807
spec 10000 9952 10001
subst 9975 9977 9534 9997 10002
refl 9971
law 10004
subst 9974 9970 9534 10003 10005
+ 112 9573
+ 9549 113
= 10007 10008
spec 3806 9525 3807
spec 10009 9953 10010
subst 9969 9971 9535 10006 10011
refl 9965
law 10013
subst 9968 9964 9535 10012 10014
+ 112 9566
+ 9548 113
= 10016 10017
spec 3806 64 3807
spec 10018 9954 10019
subst 9963 9965 9536 10015 10020
= 9522 113
= 9521 1
+ 1 1080
+ 51 10024
* 10025 9590
+ 5 939
+ 51 10027
* 10028 9957
= 10029 1
+ 9525 9709
+ 64 10031
+ 9590 10032
+ 9549 9711
+ 9548 10034
+ 9957 10035
= 10036 1
+ 9530 9526
+ 9527 10038
+ 9525 10039
+ 64 10040
+ 5 10041
+ 9554 9550
+ 9551 10043
+ 9549 10044
+ 9548 10045
+ 17 10046
= 10047 1
+ 5 10040
+ 64 10049
+ 17 10045
+ 9548 10051
= 10052 9566
= 10051 1
+ 5 10039
+ 9525 10055
+ 17 10044
+ 9549 10057
= 10058 9573
= 10057 1
+ 5 10038
+ 9527 10061
+ 17 10043
+ 9551 10063
= 10064 9580
+ 17 9587
+ 9554 25
= 10066 10067
spec 9153 9530 9154
spec 10068 9526 10069
refl 10062
law 10071
subst 10065 10061 9952 10070 10072
+ 17 9580
+ 9551 25
= 10074 10075
spec 9153 9527 9154
spec 10076 10038 10077
subst 10060 10062 9953 10073 10078
refl 10056
law 10080
subst 10059 10055 9953 10079 10081
+ 17 9573
+ 9549 25
= 10083 10084
spec 9153 9525 9154
spec 10085 10039 10086
subst 10054 10056 9954 10082 10087
refl 10050
law 10089
subst 10053 10049 9954 10088 10090
+ 17 9566
+ 9548 25
= 10092 10093
spec 9153 64 9154
spec 10094 10040 10095
subst 10048 10050 9955 10091 10096
+ 9526 10032
+ 5 10098
+ 9550 10035
+ 17 10100
= 10101 25
= 10100 1
+ 9526 10031
+ 64 10104
+ 9550 10034
+ 9548 10106
= 10107 9566
= 10106 1
+ 9526 9709
+ 9525 10110
+ 9550 9711
+ 9549 10112
= 10113 9573
= 10112 1
+ 9526 9530
+ 9527 10116
+ 9550 9554
+ 9551 10118
= 10119 9580
spec 9604 9530 9605
refl 10117
law 10122
subst 10120 10116 10038 10121 10123
+ 9550 9580
+ 9551 9602
= 10125 10126
+ 8739 8
+ 8739 1
+ 5 10129
= 10128 10130
all 10131
spec 34 9526 1413
spec 10132 9527 10133
spec 10127 9530 10134
subst 10115 10117 10039 10124 10135
refl 10111
law 10137
subst 10114 10110 10039 10136 10138
+ 9550 9573
+ 9549 9602
= 10140 10141
spec 10132 9525 10133
spec 10142 9709 10143
subst 10109 10111 10040 10139 10144
refl 10105
law 10146
subst 10108 10104 10040 10145 10147
+ 9550 9566
+ 9548 9602
= 10149 10150
spec 10132 64 10133
spec 10151 10031 10152
subst 10103 10105 10041 10148 10153
refl 10099
law 10155
subst 10102 10098 10041 10154 10156
+ 9957 1
+ 17 9602
= 10158 10159
spec 8812 9526 8813
spec 10160 10032 10161
subst 10037 10099 10042 10157 10162
subst 10037 10042 9955 10097 10163
* 51 9590
* 10024 9590
+ 10165 10166
* 51 9957
* 10027 9957
+ 10168 10169
= 10170 1
+ 9590 10166
+ 9957 10169
= 10173 10158
= 10169 1
+ 9525 9530
+ 9910 10176
+ 9549 9554
+ 9912 10178
= 10179 1
+ 9527 10176
+ 64 10181
+ 9551 10178
+ 9548 10183
= 10184 9566
+ 9551 9573
+ 9549 9580
= 10186 10187
+ 9641 1
+ 5 10189
= 9644 10190
all 10191
spec 34 9527 1413
spec 10192 9525 10193
spec 10188 9530 10194
refl 10182
law 10196
subst 10185 10181 10031 10195 10197
spec 9915 10176 9916
subst 10180 10182 10032 10198 10199
* 1080 9590
+ 9920 10201
* 5 9957
* 939 9957
+ 10203 10204
= 10205 1
+ 9910 10201
+ 9912 10204
= 10208 9913
= 10204 1
* 1080 5
* 1080 9526
+ 10211 10212
* 939 17
* 939 9550
+ 10214 10215
= 10216 1
+ 9525 10212
+ 9549 10215
= 10219 9573
= 10215 1
* 112 9526
* 1 10222
* 127 9550
* 5 10224
= 10225 59
= 10224 1
* 406 112
* 3389 127
= 10229 2811
refl 10228
law 10231
subst 10230 406 9526 9929 10232
= 1 10229
* 3389 1
* 127 311
= 10235 10236
spec 3689 17 3690
spec 10237 112 10238
subst 10234 10228 10222 10239 10232
subst 10227 10228 9764 10233 10240
subst 10227 9764 9529 9775 10241
refl 10223
law 10243
subst 10226 10222 9529 10242 10244
spec 3670 9526 3672
subst 10221 10223 9530 10245 10246
refl 10218
law 10248
subst 10220 10212 9530 10247 10249
+ 1 10215
= 10216 10251
= 10214 1
* 1 148
* 5 146
= 10255 59
spec 3675 5 3676
refl 10254
law 10258
subst 10256 148 9524 10257 10259
spec 3670 5 3672
subst 10253 10254 9525 10260 10261
refl 10213
law 10263
subst 10252 10211 9525 10262 10264
subst 10217 10218 10176 10250 10265
* 939 25
+ 10214 3668
= 10267 10268
* 17 252
* 10270 8
* 10270 5
* 10270 1
+ 10272 10273
= 10271 10274
all 10275
spec 74 1080 1413
spec 10276 5 10277
spec 10269 9526 10278
subst 10210 10213 10176 10266 10279
refl 10207
law 10281
subst 10209 10201 10176 10280 10282
+ 1 10204
= 10205 10284
refl 10202
law 10286
subst 10285 9920 9910 9925 10287
subst 10206 10207 10177 10283 10288
* 10027 1
+ 59 3668
= 10290 10291
spec 79 1080 8984
spec 10292 9590 10293
subst 10175 10202 10177 10289 10294
subst 10175 10177 10032 10200 10295
refl 10172
law 10297
subst 10174 10166 10032 10296 10298
+ 1 10169
= 10170 10300
= 10168 1
* 51 9526
+ 218 10303
* 51 9550
+ 4475 10305
= 10306 1
+ 5 10303
+ 17 10305
= 10309 25
spec 56 9526 1413
refl 10308
law 10312
subst 10310 10303 9526 10311 10313
+ 1 10305
= 10306 10315
spec 56 5 1413
refl 10304
law 10318
subst 10316 218 5 10317 10319
subst 10307 10308 9590 10314 10320
* 51 25
+ 4475 55
= 10322 10323
* 51 8
+ 218 55
= 10325 10326
all 10327
spec 74 51 1413
spec 10328 5 10329
spec 10324 9526 10330
subst 10302 10304 9590 10321 10331
refl 10167
law 10333
subst 10301 10165 9590 10332 10334
subst 10171 10172 10033 10299 10335
* 10028 1
+ 55 10290
= 10337 10338
spec 9073 10024 9074
spec 10339 9590 10340
subst 10030 10167 10033 10336 10341
subst 10030 10033 9955 10164 10342
* 10025 502
* 10028 9520
= 10345 10337
refl 10344
law 10347
subst 10346 502 9590 9933 10348
* 1 9520
= 9521 10350
= 723 1
+ 10024 51
+ 10027 51
= 10354 1
+ 51 1080
+ 1 10356
+ 5 289
+ 51 8
= 10358 10359
spec 34 1 1413
spec 33 51 10361
spec 10360 1080 10362
+ 1080 51
+ 1 10364
+ 939 51
+ 5 10366
= 10367 8
+ 939 1
+ 1 939
= 10369 10370
spec 15 1080 1413
spec 10371 51 10372
refl 10365
law 10374
subst 10368 10364 10356 10373 10375
+ 10027 1
+ 5 10369
= 10377 10378
spec 22 1080 8854
spec 10379 51 10380
subst 10355 10365 10357 10376 10381
subst 10355 10357 10025 10363 10382
s 10024
= 1 10354
+ 10024 0
s 10386
+ 10027 0
s 10388
= 10389 193
add0 10024
law 10391
refl 10387
law 10393
subst 10390 10386 10024 10392 10394
addS 10024 0
law 10396
subst 10355 10387 10384 10395 10397
refl 10353
law 10399
subst 10385 10353 10384 10398 10400
= 723 193
= 625 1
* 3742 1
* 3798 5
= 10405 1
+ 55 311
+ 218 2968
= 10408 1
+ 1 311
+ 5 2968
= 10411 8
refl 10410
law 10413
subst 10412 311 1080 3677 10414
+ 1 2968
= 10408 10416
refl 10407
law 10418
subst 10417 55 1 9455 10419
subst 10409 10410 10024 10415 10420
* 3798 1
+ 55 2893
= 10422 10423
spec 9073 112 9074
spec 10424 1 10425
subst 10406 10407 10024 10421 10426
= 625 64
refl 361
law 10429
subst 10428 356 3742 9903 10430
subst 10403 10404 10024 10427 10431
refl 501
law 10433
subst 10402 361 10024 10432 10434
subst 10352 10384 10353 10401 10435
subst 10352 10353 10025 10383 10436
refl 503
law 10438
subst 10351 501 10025 10437 10439
subst 10023 10344 10026 10349 10440
subst 10023 10026 9955 10343 10441
refl 504
law 10443
subst 10022 503 9955 10442 10444
subst 9523 9956 9536 10021 10445
subst 9523 9536 508 9951 10446
gen 10447
gen 10448
gen 10449
gen 10450
mp 513 9519 10451
intro 10452
imp 480 8267
all 10454
imp 10455 89
all 10456
imp 10457 89
imp 204 10458
all 10459
spec 10459 1 1413
spec 92 1 1413
mp 92 10461 10462
intro 10463
imp 360 8267
all 10465
imp 10466 89
all 10467
imp 10468 89
imp 436 10469
imp 10459 10470
all 10471
= 7 0
imp 10473 89
all 10474
imp 10475 89
imp 10476 491
all 10477
imp 10478 89
all 10479
imp 10480 89
imp 97 10481
ind 10459
* 6 112
s 10484
* 10485 1
* 238 0
s 10487
= 10486 10488
imp 10489 89
all 10490
imp 10491 89
imp 10476 10492
all 10493
spec 10479 0 1413
spec 181 1 1413
imp 97 186
imp 236 10497
imp 108 4586
imp 1359 10499
all 10500
spec 125 193 1413
spec 10501 0 10502
spec 10498 1 10503
mp 10476 10504 1413
mp 97 10505 5029
mp 180 10496 10506
intro 10507
dne 10508
intro 10509
gen 10510
mp 10494 10495 10511
intro 10512
intro 10513
mp 10482 10483 10514
spec 7465 5 7466
mp 102 10516 7468
mp 436 10517 1413
mp 204 1413 10518
= 7 618
imp 10520 89
all 10521
imp 10522 89
* 6954 17
s 10524
= 8277 10525
imp 10526 89
all 10527
imp 10528 89
imp 10523 10529
all 10530
imp 10531 89
all 10532
imp 10533 89
* 441 5
= 10535 8481
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
= 113 112
imp 10542 89
all 10543
imp 10544 89
* 571 5
= 10546 8492
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 8258 10553
imp 8420 10554
imp 6952 10555
imp 1263 10556
imp 1608 6998
imp 302 10558
all 10559
* 742 5
s 8517
= 10561 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 436 10569
imp 7075 10570
imp 10560 10571
imp 1669 10572
all 10573
= 59 747
imp 10575 89
all 10576
imp 10577 89
imp 421 10578
imp 302 10579
all 10580
* 775 5
* 6216 1
s 10583
= 10582 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 436 10591
imp 432 10592
imp 10581 10593
imp 2001 10594
all 10595
all 10596
spec 457 112 1413
spec 10597 17 10598
spec 10574 17 10599
spec 10557 5 10600
mp 417 10601 1413
mp 428 10602 1413
spec 92 17 1413
mp 10545 10603 10604
mp 797 10605 1413
= 7 620
imp 10607 89
all 10608
imp 10609 89
* 8622 17
s 10611
= 8654 10612
imp 10613 89
all 10614
imp 10615 89
imp 10610 10616
all 10617
imp 10618 89
all 10619
imp 10620 89
= 7 846
imp 10622 89
all 10623
imp 10624 89
* 7215 1
* 7246 17
s 10627
= 10626 10628
imp 10629 89
all 10630
imp 10631 89
imp 10625 10632
all 10633
imp 10634 89
all 10635
imp 10636 89
* 127 10612
+ 10638 17
* 8622 10639
s 10640
= 8654 10641
imp 10642 89
all 10643
imp 10644 89
imp 10610 10645
all 10646
* 17 8481
+ 10648 1
spec 10635 10649 1413
* 775 1
= 10651 5
imp 10652 89
all 10653
imp 10654 89
s 8731
* 8326 10656
* 112 10656
+ 10658 5
* 6954 10659
s 10660
= 1 10641
* 8622 1
s 10663
* 127 10664
+ 10665 1
* 8622 10666
s 10667
* 8624 10664
= 10668 10669
* 7246 1
s 10671
* 5 10672
+ 10673 1
* 7246 10674
s 10675
* 7246 5
s 10677
* 10678 10672
= 10676 10679
all 10680
spec 468 6954 1413
spec 10681 112 10682
spec 10670 5 10683
refl 10661
law 10685
subst 10662 10661 10657 10684 10686
= 1 127
imp 10688 89
* 8624 10612
= 8654 10690
imp 10691 89
all 10692
imp 10693 89
* 7246 252
s 10695
= 10651 10696
imp 10697 89
all 10698
imp 10699 89
* 10696 5
= 10651 10701
imp 10702 89
all 10703
imp 10704 89
imp 10700 10705
= 8574 17
imp 10707 89
all 10708
imp 10709 89
= 8574 69
imp 10711 89
all 10712
imp 10713 89
imp 10710 10714
all 10715
* 193 569
s 10717
spec 322 10718 1413
spec 10716 8326 10719
spec 10706 10656 10720
= 7 252
imp 10722 89
all 10723
imp 10724 89
= 10626 10696
imp 10726 89
all 10727
imp 10728 89
imp 8651 10729
spec 10730 1 1413
spec 209 127 8210
spec 325 1 1413
spec 324 127 10733
mp 10610 10734 1413
mp 1333 10732 10735
mp 10689 10736 1413
mp 10725 10731 10737
mp 8658 10721 10738
mp 10694 1413 10739
intro 10740
* 7246 112
s 10742
* 10696 10743
= 10626 10744
imp 10745 89
all 10746
imp 10747 89
subst 2727 1 127 1413 2729
* 846 747
s 10750
* 10751 1
= 10752 5
imp 10753 89
all 10754
imp 10755 89
* 10656 8326
= 1 10690
* 8624 1
* 1 8624
= 10759 10760
spec 66 8326 1413
spec 10761 10656 10762
refl 10657
law 10764
subst 10758 10657 10757 10763 10765
* 6186 1
= 10767 10612
imp 10768 89
all 10769
imp 10770 89
= 10752 10743
imp 10772 89
all 10773
imp 10774 89
* 10743 5
= 10752 10776
imp 10777 89
all 10778
imp 10779 89
imp 10775 10780
* 1526 780
s 10782
* 10783 1
= 10784 17
imp 10785 89
all 10786
imp 10787 89
= 10784 69
imp 10789 89
all 10790
imp 10791 89
imp 10788 10792
all 10793
spec 322 6157 1413
spec 10794 10656 10795
spec 10781 8326 10796
* 6157 17
= 10798 10656
spec 10769 17 1413
mp 10799 10800 1413
intro 10801
mp 10771 10797 10802
subst 10756 10757 10657 10766 10803
subst 10748 127 1 10749 10804
mp 10694 1413 10805
intro 10806
mp 10689 10741 10807
intro 10808
dne 10809
subst 10655 10657 10661 10687 10810
intro 10811
gen 10812
mp 10647 10650 10813
intro 10814
mp 10637 1413 10815
intro 10816
gen 10817
mp 10538 1413 10818
intro 10819
dne 10820
mp 10621 1413 10821
intro 10822
gen 10823
mp 10541 10606 10824
intro 10825
dne 10826
mp 10534 1413 10827
intro 10828
gen 10829
mp 10457 10519 10830
intro 10831
dne 10832
intro 10833
intro 10834
gen 10835
mp 10472 10515 10836
mp 10460 10464 10837
intro 10838
intro 10839
gen 10840
gen 10841
mp 500 10453 10842
intro 10843
s 148
* 17 10845
+ 10846 5
* 112 10847
s 10848
= 10849 1
* 17 17
* 5 10851
* 1 10852
+ 5123 9548
+ 10853 10854
+ 51 10855
s 406
* 10857 10845
= 1 10858
= 10858 1
+ 51 9548
+ 51 5123
* 10861 10862
+ 51 9526
+ 51 9524
* 10864 10865
= 10866 1
+ 10853 9548
+ 10862 10868
* 5 9529
+ 10870 9526
+ 10865 10871
= 10872 1
+ 5123 10868
+ 51 10874
+ 9524 10871
+ 51 10876
= 10877 289
+ 10870 1
+ 9524 10879
+ 9524 1
+ 10870 10881
= 10880 10882
+ 5292 8
+ 5292 1
+ 5 10885
= 10884 10886
all 10887
spec 34 5123 1413
spec 10888 10853 10889
spec 10883 9548 10890
refl 10875
law 10892
subst 10878 10874 10855 10891 10893
+ 10865 1
+ 51 10881
= 10895 10896
+ 9069 1
= 10898 10359
all 10899
spec 23 51 1413
spec 10900 5123 10901
spec 10897 10868 10902
subst 10873 10875 10856 10894 10903
* 51 10862
* 9548 10862
+ 10905 10906
* 51 10865
* 9526 10865
+ 10908 10909
= 10910 1
+ 10862 10906
+ 10865 10909
= 10913 10895
= 10909 1
+ 9548 10853
+ 9526 1
+ 1 9526
= 10917 10918
spec 15 9548 1413
spec 10919 10853 10920
* 9548 5123
+ 9833 10922
* 9526 51
* 9526 9524
+ 10924 10925
= 10926 1
+ 9548 10922
+ 9526 10925
= 10929 10917
= 10925 1
* 1 10851
* 5 10932
* 5 9528
* 17 10934
= 10935 1
* 64 10851
spec 9842 10851 9843
* 59 10851
* 69 9528
* 1 9528
= 10940 10941
= 70 5123
spec 66 5 1413
spec 10943 1 10944
refl 10939
law 10946
subst 10942 59 64 10945 10947
= 1 10940
* 148 1
* 112 59
= 10950 10951
all 10952
spec 86 5 1413
spec 10953 1 10954
spec 84 10851 10955
subst 10949 10939 10933 10956 10947
subst 10936 10939 10937 10948 10957
subst 10936 10937 10853 10938 10958
* 17 5123
* 5 10960
* 112 9524
* 17 10962
= 10963 70
= 10962 1
* 5123 17
* 9524 1
* 5 311
= 10967 10968
spec 85 17 3671
spec 10969 17 10970
* 70 17
* 148 112
= 10973 1080
= 311 1080
spec 66 17 1413
spec 10975 1 10976
refl 10972
law 10978
subst 10974 70 5123 10977 10979
= 1 10973
spec 9772 1 9773
spec 10952 17 10982
subst 10981 10972 10960 10983 10979
subst 10965 10972 10966 10980 10984
subst 10965 10966 10932 10971 10985
refl 10961
law 10987
subst 10964 10960 10932 10986 10988
* 17 311
= 9860 10990
spec 10953 17 10954
spec 10991 5123 10992
subst 10931 10961 10933 10989 10993
subst 10931 10933 10853 10959 10994
refl 10928
law 10996
subst 10930 10922 10853 10995 10997
+ 1 10925
= 10926 10999
spec 53 9548 1413
refl 10923
law 11002
subst 11000 9833 9548 11001 11003
subst 10927 10928 10916 10998 11004
* 9526 289
+ 10924 9860
= 11006 11007
* 9550 8
* 9550 5
+ 11010 9769
= 11009 11011
all 11012
spec 74 9548 1413
spec 11013 51 11014
spec 11008 5123 11015
subst 10915 10923 10916 11005 11016
subst 10915 10916 10868 10921 11017
refl 10912
law 11019
subst 10914 10906 10868 11018 11020
+ 1 10909
= 10910 11022
= 10908 1
* 51 51
* 51 5123
+ 11025 11026
* 51 9524
+ 11025 11028
= 11029 1
+ 51 11026
+ 51 11028
= 11032 289
spec 56 5123 1413
refl 11031
law 11035
subst 11033 11026 5123 11034 11036
+ 1 11028
= 11029 11038
spec 56 51 1413
refl 11027
law 11041
subst 11039 11025 51 11040 11042
subst 11030 11031 10862 11037 11043
* 51 289
+ 11025 55
= 11045 11046
spec 10328 51 10329
spec 11047 5123 11048
subst 11024 11027 10862 11044 11049
refl 10907
law 11051
subst 11023 10905 10862 11050 11052
subst 10911 10912 10869 11021 11053
* 10864 1
+ 55 9860
= 11055 11056
spec 9073 9548 9074
spec 11057 10862 11058
subst 10867 10907 10869 11054 11059
subst 10867 10869 10856 10904 11060
* 10861 459
* 10864 10845
= 11063 11055
= 10845 1
+ 5123 51
+ 1 9524
= 10881 11067
spec 15 5123 1413
spec 11068 51 11069
s 5123
+ 9524 51
= 1 11072
= 11072 1
+ 5123 0
s 11075
+ 9524 0
s 11077
= 11078 193
add0 5123
law 11080
refl 11076
law 11082
subst 11079 11075 5123 11081 11083
addS 5123 0
law 11085
subst 11074 11076 11071 11084 11086
refl 11066
law 11088
subst 11073 11066 11071 11087 11089
= 10845 193
refl 459
law 11092
subst 11091 70 5123 10977 11093
subst 11065 11071 11066 11090 11094
subst 11065 11066 10862 11070 11095
refl 11062
law 11097
subst 11064 459 10862 11096 11098
* 1 10845
= 10858 11100
= 10857 1
+ 9548 51
spec 10919 51 10920
s 9548
+ 9526 51
= 1 11106
= 11106 1
+ 9548 0
s 11109
+ 9526 0
s 11111
= 11112 193
add0 9548
law 11114
refl 11110
law 11116
subst 11113 11109 9548 11115 11117
addS 9548 0
law 11119
subst 11108 11110 11105 11118 11120
refl 11103
law 11122
subst 11107 11103 11105 11121 11123
= 10857 193
spec 10975 5 10976
refl 464
law 11127
subst 11125 69 9548 11126 11128
subst 11102 11105 11103 11124 11129
subst 11102 11103 10861 11104 11130
refl 465
law 11132
subst 11101 464 10861 11131 11133
subst 10860 11062 10863 11099 11134
subst 10860 10863 10856 11061 11135
subst 10859 465 10856 11136 11133
+ 10855 51
+ 9524 9526
+ 10870 11139
+ 11140 51
= 11141 1
+ 51 10854
+ 10853 11143
+ 10870 289
+ 51 10879
= 11145 11146
* 17 9553
+ 11148 8
+ 11148 1
+ 5 11150
= 11149 11151
all 11152
spec 34 10853 1413
spec 11153 51 11154
spec 11147 10854 11155
+ 10854 51
+ 10853 11157
+ 11139 51
+ 10870 11159
= 11160 10879
= 11159 1
+ 5123 10861
+ 9524 289
= 11164 10896
spec 10888 51 10889
spec 11165 9548 11166
+ 5123 11103
+ 9524 11106
= 11169 10881
refl 11168
law 11171
subst 11170 11103 10861 11104 11172
+ 11139 1
+ 9524 10917
= 11174 11175
+ 5292 5
+ 11177 1
= 11178 10884
all 11179
spec 23 5123 1413
spec 11180 9548 11181
spec 11176 51 11182
subst 11162 11168 11163 11173 11183
subst 11162 11163 11143 11167 11184
refl 11158
law 11186
subst 11161 11157 11143 11185 11187
+ 11140 1
+ 10870 11174
= 11189 11190
+ 11148 5
+ 11192 1
= 11193 11149
all 11194
spec 23 10853 1413
spec 11195 10854 11196
spec 11191 51 11197
subst 11142 11158 11144 11188 11198
subst 11142 11144 10856 11156 11199
s 10855
= 1 11141
+ 10855 0
s 11203
+ 11140 0
s 11205
= 11206 193
add0 10855
law 11208
refl 11204
law 11210
subst 11207 11203 10855 11209 11211
addS 10855 0
law 11213
subst 11142 11204 11201 11212 11214
refl 11138
law 11216
subst 11202 11138 11201 11215 11217
= 10849 193
= 10848 1
* 1 9548
+ 11221 5
+ 1 11222
* 17 11223
* 5 9526
+ 11225 17
+ 5 11226
* 112 11227
= 11228 1
* 17 11222
+ 70 11230
* 112 11226
+ 148 11232
= 11233 1
+ 5123 11230
+ 9524 11232
= 11236 10881
= 11232 1
* 17 11221
+ 11239 69
* 112 11225
+ 11241 406
= 11242 1
+ 10853 69
+ 10870 406
= 11245 10879
refl 11244
law 11247
subst 11246 69 9548 11126 11248
+ 1 406
= 11242 11250
= 11241 1
* 17 9548
* 1 11253
* 5 10222
= 11255 59
= 10222 1
* 9548 17
spec 10991 17 10992
* 69 17
= 10228 1080
refl 11260
law 11262
subst 11261 69 9548 11126 11263
= 1 10228
* 406 1
* 112 70
= 11266 11267
spec 9772 5 9773
spec 11268 17 11269
subst 11265 11260 11253 11270 11263
subst 11257 11260 11258 11264 11271
subst 11257 11258 10852 11259 11272
refl 11254
law 11274
subst 11256 11253 10852 11273 11275
* 5123 9548
spec 10969 9548 10970
* 70 9548
* 148 9526
= 11280 9527
refl 11279
law 11282
subst 11281 70 5123 10977 11283
= 1 11280
spec 10952 9548 10982
subst 11285 11279 11239 11286 11283
subst 11252 11279 11277 11284 11287
subst 11252 11277 11254 11278 11288
subst 11252 11254 10853 11276 11289
refl 11240
law 11291
subst 11251 11239 10853 11290 11292
subst 11243 11244 10868 11249 11293
+ 11225 1
* 112 11295
+ 11241 311
= 11296 11297
spec 9742 11221 9743
spec 11298 5 11299
subst 11238 11240 10868 11294 11300
refl 11235
law 11302
subst 11237 11230 10868 11301 11303
+ 1 11232
= 11233 11305
refl 11231
law 11307
subst 11306 70 5123 10977 11308
subst 11234 11235 10874 11304 11309
spec 9742 1 9743
spec 8921 11222 11311
subst 11229 11231 10874 11310 11312
subst 11229 10874 10855 10891 11313
= 10848 311
= 10847 1
+ 11222 1
+ 11226 5
= 11318 1
+ 11221 13
+ 11225 8
+ 5 11295
= 11321 11322
* 17 9550
+ 11324 8
+ 11324 1
+ 5 11326
= 11325 11327
all 11328
spec 34 11221 1413
spec 11329 1 11330
spec 11323 5 11331
+ 11221 8
+ 11225 18
= 11334 11295
refl 11333
law 11336
subst 11335 8 13 9111 11337
+ 11226 1
+ 11225 25
= 11339 11340
+ 11324 5
+ 11342 1
= 11343 11325
all 11344
spec 23 11221 1413
spec 11345 5 11346
spec 11341 1 11347
subst 11319 11333 11320 11338 11348
subst 11319 11320 11223 11332 11349
= 10847 13
= 10846 1
* 5 10862
* 17 10865
= 11354 1
+ 5 11221
spec 8236 11221 8237
* 5 5123
+ 8905 11358
* 17 9524
+ 8908 11360
= 11361 1
+ 5 11358
+ 17 11360
= 11364 25
= 11360 1
* 64 17
spec 9842 17 9843
* 59 17
* 69 112
= 11370 1080
refl 11369
law 11372
subst 11371 59 64 10945 11373
= 1 11370
spec 84 17 10955
subst 11375 11369 11358 11376 11373
subst 11366 11369 11367 11374 11377
subst 11366 11367 11221 11368 11378
refl 11363
law 11380
subst 11365 11358 11221 11379 11381
+ 1 11360
= 11361 11383
refl 11359
law 11385
subst 11384 8905 5 3482 11386
subst 11362 11363 11356 11382 11387
spec 8937 5123 8938
subst 11355 11359 11356 11388 11389
subst 11355 11356 11222 11357 11390
= 10846 70
refl 460
law 11393
subst 11392 459 10862 11096 11394
subst 11352 11353 11222 11391 11395
refl 461
law 11397
subst 11351 460 11222 11396 11398
subst 11316 11317 11223 11350 11399
refl 462
law 11401
subst 11315 461 11223 11400 11402
subst 11220 11224 10855 11314 11403
refl 463
law 11405
subst 11219 462 10855 11404 11406
subst 10850 11201 11138 11218 11407
subst 10850 11138 10856 11200 11408
subst 10850 10856 465 11137 11409
gen 11410
gen 11411
gen 11412
mp 469 10844 11413
intro 11414
* 5534 5
* 6157 1
s 11417
= 11416 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
= 58 252
imp 11426 89
all 11427
spec 6951 193 1413
spec 293 1 1413
mp 293 11429 11430
= 113 127
imp 11432 89
all 11433
imp 11434 89
imp 692 186
imp 6802 11436
spec 10501 17 10502
spec 11437 112 11438
+ 193 5
= 11440 17
spec 478 5 1413
+ 6 17
= 11443 1
+ 51 13
+ 168 5
= 1 11446
= 11446 1
+ 3740 5
= 11449 1
+ 51 18
= 11451 289
refl 10359
law 11453
subst 11452 8 13 9111 11454
+ 3740 1
+ 51 25
= 11456 11457
spec 10900 5 10901
spec 11458 1 11459
subst 11450 10359 11445 11455 11460
= 11446 13
= 168 1
+ 5 51
spec 8236 51 8237
= 1 3768
= 3768 1
+ 5 0
s 11468
= 3776 193
add0 5
law 11471
refl 11469
law 11473
subst 11470 11468 5 11472 11474
addS 5 0
law 11476
subst 11467 11469 6 11475 11477
refl 11464
law 11479
subst 11466 11464 6 11478 11480
subst 11463 11464 9069 11465 11481
refl 7
law 11483
subst 11462 6 9069 11482 11484
subst 11448 10898 11445 11461 11485
subst 11447 7 11445 11486 11484
+ 289 5
spec 10900 1 10901
spec 10899 5 11489
= 11443 42
= 6 1
+ 1 51
spec 15 1 1413
spec 14 51 11494
= 1 11464
= 11464 1
+ 1 0
s 11498
= 11469 193
add0 1
law 11501
refl 11499
law 11503
subst 11500 11498 1 11502 11504
addS 1 0
law 11506
subst 11497 11499 193 11505 11507
refl 11493
law 11509
subst 11496 11493 193 11508 11510
subst 11492 11493 289 11495 11511
refl 11440
law 11513
subst 11491 193 289 11512 11514
subst 11444 11488 11445 11490 11515
subst 11444 11445 7 11487 11516
subst 11444 7 17 1413 11517
mp 11441 11442 11518
intro 11519
mp 480 11439 11520
mp 11435 11521 1413
mp 8258 11431 11522
* 7097 5
s 10767
= 11524 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
* 5534 1
* 5533 5533
* 5533 11534
s 11535
= 11533 11536
imp 11537 89
all 11538
= 289 5533
imp 11540 89
all 11541
imp 11542 89
spec 404 437 1413
= 289 625
imp 11545 89
all 11546
imp 11547 89
imp 302 11548
imp 8428 11549
spec 309 168 1413
spec 11550 252 11551
mp 8424 11552 8459
mp 1669 11553 1413
mp 11543 11544 11554
* 620 747
s 11556
* 11557 5
s 10752
= 11558 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
* 618 17
* 618 7096
* 11567 11568
+ 11569 5
* 7097 11570
= 11571 11525
imp 11572 89
all 11573
imp 11574 89
* 356 5533
* 3035 11576
+ 11577 1
spec 11564 11578 1413
* 5534 11578
* 6157 11577
s 11581
= 11580 11582
spec 11573 11577 1413
= 11571 1
* 5534 11577
+ 11586 11533
* 7097 11569
+ 11588 11524
= 11589 1
+ 11586 11536
* 7096 7096
* 7096 11592
s 11593
+ 11588 11594
= 11595 1
* 570 11577
s 11597
+ 11586 11598
* 6095 11569
s 11600
+ 11588 11601
= 11602 1
+ 5534 570
* 11604 11577
s 11605
+ 7097 6095
* 11607 11569
s 11608
* 1 11569
s 11610
= 11609 11611
= 1 6186
= 6186 1
+ 356 168
* 11615 569
s 11616
+ 618 356
* 11618 576
s 11619
= 11620 1
+ 5533 570
s 11622
= 1 11607
+ 7097 1
+ 7096 1
s 11626
= 11625 11627
spec 11 5533 1413
spec 11628 570 11629
refl 11604
law 11631
subst 11624 11604 11623 11630 11632
= 11620 193
* 11618 1
+ 628 361
= 11635 11636
+ 620 5
* 11638 1
+ 7694 59
= 11639 11640
all 11641
spec 80 356 1413
spec 11642 168 11643
spec 11637 569 11644
refl 11617
law 11646
subst 11634 11616 11622 11645 11647
subst 11621 11623 11604 11633 11648
s 3564
= 6186 11650
+ 356 17
s 11652
= 1 11618
addS 356 17
law 11655
refl 11615
law 11657
subst 11654 11615 11653 11656 11658
= 620 193
+ 618 112
= 1 11661
refl 11652
law 11663
subst 11662 11652 127 1413 11664
refl 618
law 11666
subst 11660 127 11652 11665 11667
subst 9080 11653 11615 11659 11668
refl 6157
law 11670
subst 11651 618 11615 11669 11671
subst 11614 11617 11604 11649 11672
subst 11613 6157 11604 11673 11671
refl 11606
law 11675
subst 11612 11604 6157 11674 11676
+ 11586 11597
s 11678
+ 11588 11600
s 11680
= 11681 193
= 1 11608
* 11607 1
* 7097 1
* 6095 1
+ 11685 11686
= 11684 11687
+ 11557 5
* 11689 1
* 11557 1
+ 11691 59
= 11690 11692
all 11693
spec 80 5534 1413
spec 11694 570 11695
spec 11688 11577 11696
refl 11605
law 11698
subst 11683 11605 11678 11697 11699
refl 11679
law 11701
subst 11682 11678 11605 11700 11702
addS 11586 11597
law 11704
subst 11603 11679 11606 11703 11705
subst 11603 11606 11582 11677 11706
+ 11588 193
= 11595 11708
= 1 11600
= 11600 1
* 168 3035
* 569 11576
* 11712 11713
* 576 11568
* 1 11715
= 11716 11593
* 356 11567
= 1 11718
= 11718 1
* 168 5
* 356 11721
* 356 17
* 618 11723
= 11724 628
refl 11722
law 11726
subst 11725 11721 569 1413 11727
+ 11225 9524
+ 9548 11729
+ 5 11730
= 1 11724
= 11724 1
+ 5 9548
* 3742 11734
* 3798 9531
= 11736 1
+ 11734 11729
+ 9531 1
+ 17 10917
= 11739 11740
spec 8812 9548 8813
spec 11741 11729 11742
* 51 11734
* 112 11734
+ 11744 11745
* 51 9531
* 127 9531
+ 11747 11748
= 11749 1
+ 11734 11745
+ 9531 11748
= 11752 11739
= 11748 1
+ 9524 11225
+ 1 5292
= 10885 11756
spec 15 9524 1413
spec 11757 11225 11758
* 112 9548
+ 148 11760
* 127 9526
+ 146 11762
= 11763 1
+ 9524 11760
+ 5292 11762
= 11766 10885
= 11762 1
* 5 406
* 17 3389
= 11770 70
refl 11769
law 11772
subst 11771 406 9526 9929 11773
* 9524 17
* 5292 1
* 17 2893
= 11776 11777
spec 10953 112 10954
spec 11778 17 11779
* 148 17
* 146 112
= 11782 1080
refl 11781
law 11784
subst 11783 148 9524 10257 11785
= 1 11782
* 146 1
* 127 70
= 11788 11789
spec 3689 5 3690
spec 11790 17 11791
subst 11787 11781 11760 11792 11785
subst 11768 11781 11775 11786 11793
subst 11768 11775 11769 11780 11794
subst 11768 11769 11225 11774 11795
refl 11765
law 11797
subst 11767 11760 11225 11796 11798
+ 1 11762
= 11763 11800
refl 11761
law 11802
subst 11801 148 9524 10257 11803
subst 11764 11765 11755 11799 11804
* 127 25
+ 146 2893
= 11806 11807
* 252 8
+ 3685 2898
= 11809 11810
all 11811
spec 74 112 1413
spec 11812 5 11813
spec 11808 9548 11814
subst 11754 11761 11755 11805 11815
subst 11754 11755 11729 11759 11816
refl 11751
law 11818
subst 11753 11745 11729 11817 11819
+ 1 11748
= 11749 11821
= 11747 1
* 51 9548
+ 218 11824
+ 4475 10303
= 11826 1
+ 5 11824
+ 17 10303
= 11829 25
spec 56 9548 1413
refl 11828
law 11832
subst 11830 11824 9548 11831 11833
+ 1 10303
= 11826 11835
refl 11825
law 11837
subst 11836 218 5 10317 11838
subst 11827 11828 11734 11834 11839
spec 10324 9548 10330
subst 11823 11825 11734 11840 11841
refl 11746
law 11843
subst 11822 11744 11734 11842 11844
subst 11750 11751 11738 11820 11845
spec 10424 11734 10425
subst 11737 11746 11738 11846 11847
subst 11737 11738 11731 11743 11848
* 3742 11721
* 3798 11723
= 11851 10422
= 11723 1
* 3740 5
* 3742 17
= 11855 1
+ 218 69
+ 4475 406
= 11858 1
+ 5 69
+ 17 406
= 11861 25
refl 11860
law 11863
subst 11862 69 9548 11126 11864
= 11858 11250
refl 11857
law 11867
subst 11866 218 5 10317 11868
subst 11859 11860 11734 11865 11869
= 10404 10407
spec 9073 17 9074
spec 11871 5 11872
subst 11856 11857 11734 11870 11873
= 11723 5123
refl 11721
law 11876
subst 11875 168 3740 3788 11877
subst 11853 11854 11734 11874 11878
refl 11850
law 11880
subst 11852 11721 11734 11879 11881
* 1 11723
= 11724 11883
subst 11884 356 3742 9903 11727
subst 11733 11850 11735 11882 11885
subst 11733 11735 11731 11849 11886
subst 11732 11722 11731 11887 11727
+ 5 9524
* 3740 11889
+ 17 5292
* 3742 11891
= 11892 1
+ 9548 11225
+ 11889 11894
+ 9526 11324
+ 11891 11896
= 11897 1
+ 9524 11894
+ 5 11899
+ 5292 11896
+ 17 11901
= 11902 25
= 11901 1
+ 9548 11755
+ 5292 11324
+ 9526 11906
= 11907 10917
refl 11905
law 11909
subst 11908 11755 11729 11759 11910
+ 5292 10917
+ 9526 10885
= 11912 11913
+ 854 8
+ 854 1
+ 5 11916
= 11915 11917
all 11918
spec 34 9524 1413
spec 11919 9548 11920
spec 11914 11225 11921
subst 11904 11905 11730 11911 11922
refl 11900
law 11924
subst 11903 11899 11730 11923 11925
+ 11891 1
+ 17 10885
= 11927 11928
spec 8812 9524 8813
spec 11929 11894 11930
subst 11898 11900 11731 11926 11931
* 51 11889
* 17 11889
+ 11933 11934
* 51 11891
* 112 11891
+ 11936 11937
= 11938 1
+ 11889 11934
+ 11891 11937
= 11941 11927
= 11937 1
+ 69 11360
* 112 5292
+ 406 11945
= 11946 1
+ 9548 11360
+ 9526 11945
= 11949 10917
= 11945 1
* 9548 112
spec 10991 112 10992
* 406 127
= 11954 2811
refl 11370
law 11956
subst 11955 69 9548 11126 11957
= 1 11954
spec 11268 112 11269
subst 11959 11370 11360 11960 11957
subst 11951 11370 11952 11958 11961
subst 11951 11952 11225 11953 11962
refl 11948
law 11964
subst 11950 11360 11225 11963 11965
+ 1 11945
= 11946 11967
refl 11944
law 11969
subst 11968 69 9548 11126 11970
subst 11947 11948 11894 11966 11971
* 112 25
+ 406 311
= 11973 11974
spec 9742 5 9743
spec 11975 9524 11976
subst 11943 11944 11894 11972 11977
refl 11940
law 11979
subst 11942 11934 11894 11978 11980
+ 1 11937
= 11938 11982
= 11936 1
+ 218 11028
* 51 5292
+ 4475 11986
= 11987 1
+ 5 11028
+ 17 11986
= 11990 25
spec 56 9524 1413
refl 11989
law 11993
subst 11991 11028 9524 11992 11994
+ 1 11986
= 11987 11996
refl 11985
law 11998
subst 11997 218 5 10317 11999
subst 11988 11989 11889 11995 12000
spec 10324 9524 10330
subst 11984 11985 11889 12001 12002
refl 11935
law 12004
subst 11983 11933 11889 12003 12005
subst 11939 11940 11895 11981 12006
spec 11871 11889 11872
subst 11893 11935 11895 12007 12008
subst 11893 11895 11731 11932 12009
* 3740 3035
* 3742 11567
= 12012 10404
= 11567 1
* 3742 5
* 3798 17
= 12016 1
+ 218 148
+ 4475 146
= 12019 1
+ 5 148
+ 17 146
= 12022 25
refl 12021
law 12024
subst 12023 148 9524 10257 12025
+ 1 146
= 12019 12027
refl 12018
law 12029
subst 12028 218 5 10317 12030
subst 12020 12021 11889 12026 12031
spec 10424 5 10425
subst 12017 12018 11889 12032 12033
= 11567 5123
refl 3035
law 12036
subst 12035 356 3742 9903 12037
subst 12014 12015 11889 12034 12038
refl 12011
law 12040
subst 12013 3035 11889 12039 12041
* 1 11567
= 11718 12043
refl 11712
law 12045
subst 12044 168 3740 3788 12046
subst 11720 12011 11890 12042 12047
subst 11720 11890 11731 12010 12048
subst 11720 11731 11722 11888 12049
subst 11720 11722 5533 11728 12050
subst 11719 11712 5533 12051 12046
* 7096 1
= 12053 11593
= 1 11715
= 11715 1
* 569 356
* 12057 5533
* 576 618
* 12059 7096
* 1 7096
= 12060 12061
* 576 1
= 12063 3564
spec 66 569 1413
spec 12064 356 12065
refl 12058
law 12067
subst 12062 12057 5533 12066 12068
= 1 12060
* 12059 1
* 576 628
= 12071 12072
* 747 5
* 12074 1
* 747 59
= 12075 12076
all 12077
spec 86 569 1413
spec 12078 356 12079
spec 12073 5533 12080
subst 12070 12058 11713 12081 12068
subst 12056 12058 11534 12069 12082
refl 11713
law 12084
subst 12055 11713 11534 12083 12085
refl 11535
law 12087
subst 12054 11534 11713 12086 12088
subst 11717 5533 11712 12052 12089
* 11567 1
* 6095 12091
* 11718 12063
= 12092 12093
* 6141 59
* 747 1
* 625 12096
= 12095 12097
all 12098
* 4389 59
* 1053 70
= 12100 12101
all 12102
all 12103
spec 412 168 1413
spec 12104 569 12105
spec 12099 3035 12106
spec 12094 11576 12107
subst 11711 11714 11535 12090 12108
refl 11597
law 12110
subst 11710 11597 11535 12109 12111
refl 11591
law 12113
subst 11709 11535 11597 12112 12114
subst 11596 11599 11582 11707 12115
+ 11588 1
= 11589 12117
refl 11587
law 12119
subst 12118 11533 11536 1413 12120
subst 11590 11591 11582 12116 12121
+ 11569 1
* 7097 12123
+ 11588 11685
= 12124 12125
* 11557 8
+ 11558 11691
= 12127 12128
all 12129
spec 74 5534 1413
spec 12130 11577 12131
spec 12126 1 12132
subst 11585 11587 11582 12122 12133
mp 11583 11584 12134
intro 12135
mp 11575 11579 12136
intro 12137
mp 11566 1413 12138
intro 12139
gen 12140
mp 11539 11555 12141
intro 12142
dne 12143
mp 11532 1413 12144
intro 12145
gen 12146
mp 11428 11523 12147
intro 12148
dne 12149
mp 11425 1413 12150
intro 12151
gen 12152
mp 435 1413 12153
intro 12154
dne 12155
intro 12156
intro 12157
intro 12158
intro 12159
gen 12160
gen 12161
gen 12162
gen 12163
mp 458 11415 12164
intro 12165
* 3389 69
= 12167 1
* 112 83
* 112 69
* 127 12170
= 12171 1
* 112 9841
* 146 148
= 1 12174
spec 11790 70 11791
refl 408
law 12177
subst 12175 408 12173 12176 12178
= 12171 2893
= 12170 1
* 17 148
= 1 12182
= 12182 1
= 12182 70
refl 9841
law 12186
subst 12185 70 5123 10977 12187
subst 12184 11358 11221 11379 12188
subst 12183 9841 11221 12189 12187
* 17 64
= 11760 1
* 1 69
= 11769 59
refl 12193
law 12195
subst 12194 69 9548 11126 12196
* 5123 5
spec 10969 5 10970
* 70 5
= 11781 5123
refl 12200
law 12202
subst 12201 70 5123 10977 12203
= 1 11781
spec 10952 5 10982
subst 12205 12200 12191 12206 12203
subst 12192 12200 12198 12204 12207
subst 12192 12198 12193 12199 12208
subst 12192 12193 11221 12197 12209
= 12170 311
refl 83
law 12212
subst 12211 59 64 10945 12213
subst 12181 12191 11221 12210 12214
subst 12181 11221 9841 12190 12215
refl 12169
law 12217
subst 12180 83 9841 12216 12218
subst 12172 12173 408 12179 12219
spec 10237 59 10238
subst 12168 12169 408 12220 12221
gen 12222
gen 12223
gen 12224
gen 12225
mp 413 12166 12226
intro 12227
spec 395 1 1413
mp 302 12229 1413
* 168 1
* 17 10851
s 12232
= 12231 12233
imp 12234 89
all 12235
imp 12236 89
s 59
* 6 12238
= 12239 399
spec 12235 12238 1413
s 64
* 193 12242
* 1 1
* 1 12244
s 12245
= 12243 12246
subst 2847 5 193 1413 2855
* 6 5
s 12249
* 5775 12250
= 12251 1
+ 12244 12245
+ 12244 12253
+ 12244 12254
+ 1 12255
+ 1 12256
+ 1 12257
+ 51 12258
+ 51 12259
* 193 193
* 193 12261
s 12262
* 6 6
* 6 12264
s 12265
= 1 12266
= 12266 1
+ 12259 51
+ 397 398
+ 397 12270
+ 397 12271
+ 5 12272
+ 5 12273
+ 5 12274
+ 51 12275
+ 12276 51
= 12277 1
+ 12258 51
+ 51 12279
+ 12275 51
+ 51 12281
= 12282 289
= 12281 1
+ 51 12257
+ 1 12285
spec 10360 12257 10362
+ 12257 51
+ 1 12288
+ 12274 51
+ 5 12290
= 12291 8
= 12290 1
+ 51 12256
+ 1 12294
spec 10360 12256 10362
+ 12256 51
+ 1 12297
+ 12273 51
+ 5 12299
= 12300 8
= 12299 1
+ 51 12255
+ 1 12303
spec 10360 12255 10362
+ 12255 51
+ 1 12306
+ 12272 51
+ 5 12308
= 12309 8
= 12308 1
+ 51 12254
+ 12244 12312
+ 397 289
+ 397 1
+ 51 12315
= 12314 12316
+ 10851 8
+ 10851 1
+ 5 12319
= 12318 12320
all 12321
spec 34 12244 1413
spec 12322 51 12323
spec 12317 12254 12324
+ 12254 51
+ 12244 12326
+ 12271 51
+ 397 12328
= 12329 12315
= 12328 1
+ 51 12253
+ 12244 12332
spec 12317 12253 12324
+ 12253 51
+ 12244 12335
+ 12270 51
+ 397 12337
= 12338 12315
= 12337 1
+ 51 12245
+ 12244 12341
spec 12317 12245 12324
+ 12245 51
+ 12244 12344
+ 398 51
+ 397 12346
= 12347 12315
+ 398 1
+ 1 398
= 12349 12350
spec 15 12245 1413
spec 12351 51 12352
refl 12345
law 12354
subst 12348 12344 12341 12353 12355
+ 12270 1
+ 397 12349
= 12357 12358
+ 10851 5
+ 12360 1
= 12361 12318
all 12362
spec 23 12244 1413
spec 12363 12245 12364
spec 12359 51 12365
subst 12340 12345 12342 12356 12366
subst 12340 12342 12332 12343 12367
refl 12336
law 12369
subst 12339 12335 12332 12368 12370
+ 12271 1
+ 397 12357
= 12372 12373
spec 12363 12253 12364
spec 12374 51 12375
subst 12331 12336 12333 12371 12376
subst 12331 12333 12312 12334 12377
refl 12327
law 12379
subst 12330 12326 12312 12378 12380
+ 12272 1
+ 397 12372
= 12382 12383
spec 12363 12254 12364
spec 12384 51 12385
subst 12311 12327 12313 12381 12386
subst 12311 12313 12303 12325 12387
refl 12307
law 12389
subst 12310 12306 12303 12388 12390
+ 12273 1
+ 5 12382
= 12392 12393
spec 22 12255 8854
spec 12394 51 12395
subst 12302 12307 12304 12391 12396
subst 12302 12304 12294 12305 12397
refl 12298
law 12399
subst 12301 12297 12294 12398 12400
+ 12274 1
+ 5 12392
= 12402 12403
spec 22 12256 8854
spec 12404 51 12405
subst 12293 12298 12295 12401 12406
subst 12293 12295 12285 12296 12407
refl 12289
law 12409
subst 12292 12288 12285 12408 12410
+ 12275 1
+ 5 12402
= 12412 12413
spec 22 12257 8854
spec 12414 51 12415
subst 12284 12289 12286 12411 12416
subst 12284 12286 12259 12287 12417
refl 12280
law 12419
subst 12283 12279 12259 12418 12420
+ 12276 1
+ 51 12412
= 12422 12423
spec 10900 12258 10901
spec 12424 51 12425
subst 12278 12280 12260 12421 12426
s 12259
= 1 12277
+ 12259 0
s 12430
+ 12276 0
s 12432
= 12433 193
add0 12259
law 12435
refl 12431
law 12437
subst 12434 12430 12259 12436 12438
addS 12259 0
law 12440
subst 12278 12431 12428 12439 12441
refl 12269
law 12443
subst 12429 12269 12428 12442 12444
= 12266 193
= 12265 1
+ 1 12244
+ 1 12448
+ 51 12449
* 289 12450
+ 5 397
+ 5 12452
+ 51 12453
* 9069 12454
= 12455 1
+ 1 12254
+ 12450 12457
+ 5 12271
+ 12454 12459
= 12460 1
+ 12449 12457
+ 51 12462
+ 12453 12459
+ 51 12464
= 12465 289
= 12464 1
+ 12448 12457
+ 1 12468
+ 12452 12459
+ 5 12470
= 12471 8
= 12470 1
+ 12244 12457
+ 1 12474
+ 397 12459
+ 5 12476
= 12477 8
+ 397 8
+ 5 12315
= 12479 12480
spec 12322 1 12323
spec 12481 12254 12482
refl 12475
law 12484
subst 12478 12474 12256 12483 12485
+ 12452 1
= 12487 12480
spec 22 12244 8854
spec 12488 12457 12489
subst 12473 12475 12257 12486 12490
refl 12469
law 12492
subst 12472 12468 12257 12491 12493
+ 12453 1
+ 5 12487
= 12495 12496
spec 22 12448 8854
spec 12497 12457 12498
subst 12467 12469 12258 12494 12499
refl 12463
law 12501
subst 12466 12462 12258 12500 12502
+ 12454 1
+ 51 12495
= 12504 12505
spec 10900 12449 10901
spec 12506 12457 12507
subst 12461 12463 12259 12503 12508
* 51 12450
* 1 12450
+ 12510 12511
* 51 12454
* 5 12454
+ 12513 12514
= 12515 1
+ 12450 12511
+ 12454 12514
= 12518 12504
= 12514 1
* 1 12449
+ 52 12521
* 5 12453
+ 8905 12523
= 12524 1
+ 1 12521
+ 5 12523
= 12527 8
= 12523 1
* 1 12448
+ 12244 12530
* 5 12452
+ 397 12532
= 12533 12315
* 5 8
+ 397 59
= 12535 12536
spec 73 1 8958
spec 12537 12244 12538
refl 12531
law 12540
subst 12534 12530 12253 12539 12541
spec 12537 12448 12538
subst 12529 12531 12254 12542 12543
refl 12526
law 12545
subst 12528 12521 12254 12544 12546
+ 1 12523
= 12524 12548
refl 12522
law 12550
subst 12549 52 1 8966 12551
subst 12525 12526 12457 12547 12552
spec 8973 12449 8974
subst 12520 12522 12457 12553 12554
refl 12517
law 12556
subst 12519 12511 12457 12555 12557
+ 1 12514
= 12515 12559
= 12513 1
* 51 12449
+ 11025 12562
* 51 12453
+ 11025 12564
= 12565 1
+ 51 12562
+ 51 12564
= 12568 289
= 12564 1
* 51 12448
+ 55 12571
* 51 12452
+ 218 12573
= 12574 1
+ 1 12571
+ 5 12573
= 12577 8
= 12573 1
* 51 12244
+ 55 12580
* 51 397
+ 218 12582
= 12583 1
+ 1 12580
+ 5 12582
= 12586 8
spec 56 12244 1413
refl 12585
law 12589
subst 12587 12580 12244 12588 12590
+ 1 12582
= 12583 12592
refl 12581
law 12594
subst 12593 55 1 9455 12595
subst 12584 12585 12448 12591 12596
spec 10328 1 10329
spec 10327 12244 12598
subst 12579 12581 12448 12597 12599
refl 12576
law 12601
subst 12578 12571 12448 12600 12602
+ 1 12573
= 12574 12604
refl 12572
law 12606
subst 12605 55 1 9455 12607
subst 12575 12576 12449 12603 12608
spec 10327 12448 12598
subst 12570 12572 12449 12609 12610
refl 12567
law 12612
subst 12569 12562 12449 12611 12613
+ 1 12564
= 12565 12615
refl 12563
law 12617
subst 12616 11025 51 11040 12618
subst 12566 12567 12450 12614 12619
spec 11047 12449 11048
subst 12561 12563 12450 12620 12621
refl 12512
law 12623
subst 12560 12510 12450 12622 12624
subst 12516 12517 12458 12558 12625
spec 9073 1 9074
spec 9072 12450 12627
subst 12456 12512 12458 12626 12628
subst 12456 12458 12259 12509 12629
* 289 12261
* 9069 12264
= 12632 9070
= 12264 1
* 289 289
* 9069 9069
= 12636 1
+ 289 12448
spec 10899 12448 11489
* 1 289
+ 11045 12640
* 51 9069
* 5 9069
+ 12642 12643
= 12644 1
+ 289 12640
+ 9069 12643
= 12647 10898
= 12643 1
+ 52 12244
+ 8905 397
+ 1 397
= 12651 12652
refl 12650
law 12654
subst 12653 52 1 8966 12655
spec 8973 1 8974
subst 12649 12650 12448 12656 12657
refl 12646
law 12659
subst 12648 12640 12448 12658 12660
+ 1 12643
= 12644 12662
= 12642 1
+ 11025 218
= 12665 1
+ 51 55
+ 51 218
= 12668 289
refl 12667
law 12670
subst 12669 55 1 9455 12671
+ 1 218
= 12665 12673
refl 11046
law 12675
subst 12674 11025 51 11040 12676
subst 12666 12667 289 12672 12677
spec 11047 1 11048
subst 12664 11046 289 12678 12679
refl 12641
law 12681
subst 12663 11045 289 12680 12682
subst 12645 12646 12638 12661 12683
spec 9072 289 12627
subst 12637 12641 12638 12684 12685
subst 12637 12638 12450 12639 12686
* 289 193
* 9069 6
= 12689 9070
refl 12688
law 12691
subst 12690 193 289 11512 12692
* 1 6
= 12264 12694
refl 12261
law 12696
subst 12695 193 289 11512 12697
subst 12634 12688 12635 12693 12698
subst 12634 12635 12450 12687 12699
refl 12631
law 12701
subst 12633 12261 12450 12700 12702
* 1 12264
= 12265 12704
refl 12262
law 12706
subst 12705 193 289 11512 12707
subst 12447 12631 12451 12703 12708
subst 12447 12451 12259 12630 12709
refl 12263
law 12711
subst 12446 12262 12259 12710 12712
subst 12268 12428 12269 12445 12713
subst 12268 12269 12260 12427 12714
subst 12267 12263 12260 12715 12712
+ 51 289
+ 51 12448
* 12717 12718
+ 51 9069
+ 51 12452
* 12720 12721
= 12722 1
+ 1 12457
+ 51 12724
+ 12718 12725
+ 5 12459
+ 51 12727
+ 12721 12728
= 12729 1
+ 12448 12725
+ 51 12731
+ 12452 12728
+ 51 12733
= 12734 289
= 12733 1
+ 12244 12725
+ 1 12737
+ 397 12728
+ 5 12739
= 12740 8
= 12739 1
+ 12244 12724
+ 51 12743
+ 397 12727
+ 51 12745
= 12746 289
= 12745 1
spec 12481 12457 12482
subst 12748 12475 12257 12486 12749
refl 12744
law 12751
subst 12747 12743 12257 12750 12752
spec 12317 12724 12324
subst 12742 12744 12285 12753 12754
refl 12738
law 12756
subst 12741 12737 12285 12755 12757
spec 12488 12725 12489
subst 12736 12738 12286 12758 12759
subst 12736 12286 12259 12287 12760
refl 12732
law 12762
subst 12735 12731 12259 12761 12763
+ 12721 1
+ 51 12487
= 12765 12766
spec 10900 12448 10901
spec 12767 12725 12768
subst 12730 12732 12260 12764 12769
* 51 12718
* 289 12718
+ 12771 12772
* 51 12721
* 9069 12721
+ 12774 12775
= 12776 1
+ 12718 12772
+ 12721 12775
= 12779 12765
= 12775 1
+ 1 12253
+ 12718 12782
+ 5 12270
+ 12721 12784
= 12785 1
+ 12448 12782
+ 51 12787
+ 12452 12784
+ 51 12789
= 12790 289
= 12789 1
+ 12244 12782
+ 1 12793
+ 397 12784
+ 5 12795
= 12796 8
spec 12481 12253 12482
refl 12794
law 12799
subst 12797 12793 12457 12798 12800
spec 12488 12782 12489
subst 12792 12794 12724 12801 12802
refl 12788
law 12804
subst 12791 12787 12724 12803 12805
spec 12767 12782 12768
subst 12786 12788 12725 12806 12807
* 1 12718
+ 12771 12809
* 5 12721
+ 12774 12811
= 12812 1
+ 12718 12809
+ 12721 12811
= 12815 12765
= 12811 1
+ 52 12530
+ 8905 12532
= 12819 1
+ 1 12530
+ 5 12532
= 12822 8
refl 12821
law 12824
subst 12823 12530 12253 12539 12825
+ 1 12532
= 12819 12827
refl 12818
law 12829
subst 12828 52 1 8966 12830
subst 12820 12821 12782 12826 12831
spec 8973 12448 8974
subst 12817 12818 12782 12832 12833
refl 12814
law 12835
subst 12816 12809 12782 12834 12836
+ 1 12811
= 12812 12838
= 12774 1
+ 11025 12571
+ 11025 12573
= 12842 1
+ 51 12571
+ 51 12573
= 12845 289
refl 12844
law 12847
subst 12846 12571 12448 12600 12848
= 12842 12604
refl 12841
law 12851
subst 12850 11025 51 11040 12852
subst 12843 12844 12718 12849 12853
spec 11047 12448 11048
subst 12840 12841 12718 12854 12855
refl 12810
law 12857
subst 12839 12771 12718 12856 12858
subst 12813 12814 12783 12837 12859
spec 9072 12718 12627
subst 12781 12810 12783 12860 12861
subst 12781 12783 12725 12808 12862
refl 12778
law 12864
subst 12780 12772 12725 12863 12865
+ 1 12775
= 12776 12867
refl 12773
law 12869
subst 12868 12771 12718 12856 12870
subst 12777 12778 12726 12866 12871
* 12720 1
+ 55 9070
= 12873 12874
spec 9073 289 9074
spec 12875 12718 12876
subst 12723 12773 12726 12872 12877
subst 12723 12726 12260 12770 12878
* 193 1
s 12880
* 12717 12881
* 12720 12250
= 12883 12873
= 12250 1
+ 12448 51
+ 12452 51
= 12887 1
+ 51 12244
+ 1 12889
spec 10360 12244 10362
+ 12244 51
+ 1 12892
+ 397 51
+ 5 12894
= 12895 8
= 12315 12652
spec 15 12244 1413
spec 12897 51 12898
refl 12893
law 12900
subst 12896 12892 12889 12899 12901
spec 12488 51 12489
subst 12888 12893 12890 12902 12903
subst 12888 12890 12718 12891 12904
s 12448
= 1 12887
+ 12448 0
s 12908
+ 12452 0
s 12910
= 12911 193
add0 12448
law 12913
refl 12909
law 12915
subst 12912 12908 12448 12914 12916
addS 12448 0
law 12918
subst 12888 12909 12906 12917 12919
refl 12886
law 12921
subst 12907 12886 12906 12920 12922
= 12250 193
= 12249 1
* 289 1
* 9069 5
= 12927 1
+ 55 12244
+ 218 397
= 12930 12652
refl 12929
law 12932
subst 12931 55 1 9455 12933
spec 9072 1 12627
subst 12928 12929 12448 12934 12935
= 12249 64
refl 12880
law 12938
subst 12937 193 289 11512 12939
subst 12925 12926 12448 12936 12940
refl 12881
law 12942
subst 12924 12880 12448 12941 12943
subst 12885 12906 12886 12923 12944
subst 12885 12886 12718 12905 12945
refl 12882
law 12947
subst 12884 12881 12718 12946 12948
* 1 12250
= 12251 12950
s 193
= 5775 1
+ 289 51
+ 9069 51
= 12955 1
+ 51 11493
+ 51 11464
= 12958 289
refl 12957
law 12960
subst 12959 11493 289 11495 12961
spec 10899 51 11489
subst 12956 12957 12717 12962 12963
s 289
= 1 12955
+ 289 0
s 12967
+ 9069 0
s 12969
= 12970 193
add0 289
law 12972
refl 12968
law 12974
subst 12971 12967 289 12973 12975
addS 289 0
law 12977
subst 12956 12968 12965 12976 12978
refl 12954
law 12980
subst 12966 12954 12965 12979 12981
= 5775 193
refl 12952
law 12984
subst 12983 193 289 11512 12985
subst 12953 12965 12954 12982 12986
subst 12953 12954 12717 12964 12987
* 12952 12881
refl 12989
law 12990
subst 12951 12952 12717 12988 12991
subst 12252 12882 12719 12949 12992
subst 12252 12719 12260 12879 12993
subst 12252 12260 12263 12716 12994
subst 12247 193 5 12248 12995
mp 12240 12241 12996
intro 12997
mp 12237 1413 12998
intro 12999
gen 13000
mp 196 12230 13001
intro 13002
dne 13003
intro 13004
gen 13005
mp 405 12228 13006
intro 13007
spec 198 1 1413
mp 302 2720 1413
mp 2716 13010 2730
intro 13011
mp 192 13009 13012
intro 13013
gen 13014
mp 396 13008 13015
intro 13016
imp 383 89
all 13018
= 7486 17
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 673 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
* 193 5
spec 373 13030 1413
spec 13029 17 13031
imp 681 89
all 13033
imp 13034 89
spec 13033 1 1413
imp 7493 681
* 438 1
+ 13038 5
= 13039 569
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 5257 13044
imp 13045 89
imp 13046 5266
all 13047
= 376 576
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 242 13053
imp 13054 89
= 576 244
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 242 13060
imp 13061 89
imp 13055 13062
all 13063
all 13064
spec 387 112 1413
spec 13065 17 13066
spec 13048 5 13067
spec 13037 1 13068
mp 383 13069 1413
mp 251 13036 13070
intro 13071
mp 13035 1413 13072
intro 13073
gen 13074
mp 13019 13032 13075
intro 13076
dne 13077
gen 13078
gen 13079
gen 13080
mp 394 13017 13081
intro 13082
mp 382 1413 7632
intro 13084
dne 13085
mp 242 1413 13086
mp 380 1413 1413
intro 13088
intro 13089
mp 382 1413 13090
intro 13091
dne 13092
spec 521 1 1413
= 252 1
= 1 7645
subst 13096 376 127 1413 7656
subst 13095 376 244 7657 13097
mp 245 13094 13098
intro 13099
mp 523 1413 13100
intro 13101
gen 13102
mp 379 13093 13103
intro 13104
dne 13105
mp 248 13087 13106
intro 13107
intro 13108
gen 13109
gen 13110
gen 13111
gen 13112
mp 388 13083 13113
intro 13114
= 362 168
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 360 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 372 13125
all 13126
= 7 168
imp 13128 89
all 13129
imp 13130 89
+ 12231 5
= 13132 0
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 13131 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
ind 372
+ 58 0
= 13144 0
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 293 13149
imp 13150 89
spec 13140 0 1413
mp 293 1413 11430
* 193 0
+ 13154 0
= 13155 0
spec 13146 0 1413
* 6 0
+ 13158 0
= 13159 1
mul0 193
law 13161
add0 13154
law 13163
subst 13160 13154 0 13162 13164
mp 13156 13157 13165
intro 13166
mp 13148 13153 13167
intro 13168
mp 13151 13152 13169
intro 13170
mp 13142 13143 13171
+ 628 5
= 13173 356
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 10523 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
mp 366 1413 1413
intro 13184
intro 13185
mp 368 1413 13186
intro 13187
dne 13188
+ 7694 5
= 13190 618
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 10610 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
= 6 356
imp 13201 89
= 5472 618
imp 13203 89
all 13204
imp 13205 89
+ 628 168
= 13207 356
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13206 13212
imp 13213 89
spec 13198 6 1413
imp 11463 89
= 5477 5
imp 13217 89
all 13218
imp 13219 89
imp 13216 13220
imp 4586 13221
spec 210 6 1413
spec 13222 356 13223
mp 6823 13224 1413
mp 13202 13225 1413
mp 13206 1413 13226
+ 361 6
= 13228 168
spec 13209 1 1413
+ 625 168
= 13231 1
s 362
s 7678
= 13234 193
refl 13233
law 13236
subst 13235 362 17 1413 13237
addS 361 5
law 13239
subst 13232 13233 168 13238 13240
mp 13229 13230 13241
intro 13242
mp 13211 13227 13243
intro 13244
mp 13214 13215 13245
intro 13246
mp 13200 1413 13247
intro 13248
+ 628 0
= 13250 356
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 8428 13255
imp 13256 89
spec 13198 0 1413
spec 293 112 1413
mp 8428 1413 13259
* 356 193
+ 13261 0
= 13262 168
spec 13252 193 1413
+ 8117 0
= 13265 1
+ 361 356
= 7962 1
+ 64 1
+ 64 168
= 13269 13270
= 1 618
= 1 168
refl 6
law 13274
subst 13273 6 356 1413 13275
refl 356
law 13277
subst 13272 356 6 13276 13278
+ 58 6
refl 13280
law 13281
subst 13271 6 356 13279 13282
subst 13268 13228 168 13241 13283
mulS 356 1
law 13285
add0 13261
law 13287
subst 13266 13261 13267 13286 13288
subst 13266 13267 168 13284 13289
mp 13263 13264 13290
intro 13291
mp 13254 13260 13292
intro 13293
mp 13257 13258 13294
intro 13295
mp 13200 1413 13296
intro 13297
mp 13202 13249 13298
intro 13299
dne 13300
mp 13200 1413 13301
intro 13302
gen 13303
mp 365 13189 13304
intro 13305
dne 13306
intro 13307
mp 368 1413 7852
intro 13309
dne 13310
mp 360 13308 13311
mp 13183 1413 13312
intro 13313
gen 13314
mp 371 1413 13315
intro 13316
dne 13317
intro 13318
gen 13319
mp 13127 13172 13320
gen 13321
mp 374 13115 13322
intro 13323
= 8 356
imp 13325 89
all 13326
imp 13327 89
imp 13328 341
imp 302 13329
all 13330
imp 13331 345
imp 13332 89
imp 13333 89
imp 302 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 353 13339
all 13340
= 8 0
imp 13342 89
all 13343
imp 13344 89
imp 13345 341
imp 302 13346
all 13347
imp 13348 200
imp 13349 89
imp 13350 89
imp 302 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
ind 353
= 59 168
imp 13358 89
all 13359
imp 13360 89
imp 13345 13361
imp 302 13362
all 13363
imp 102 89
imp 13364 13365
imp 13366 89
imp 13367 89
imp 293 13368
imp 13369 89
spec 13354 193 1413
= 289 0
imp 13372 89
all 13373
imp 13374 89
spec 181 0 1413
spec 2056 0 2059
mp 302 13377 1413
mp 13345 13378 1413
mp 13375 13376 13379
intro 13380
dne 13381
intro 13382
intro 13383
gen 13384
mp 13364 1413 13385
mp 102 13386 7468
intro 13387
mp 13367 13153 13388
intro 13389
mp 13370 13371 13390
intro 13391
mp 13356 13357 13392
= 8 618
imp 13394 89
all 13395
imp 13396 89
imp 13397 341
imp 302 13398
all 13399
imp 692 89
imp 13400 13401
imp 13402 89
imp 13403 89
imp 302 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
* 5 168
= 289 13410
imp 13411 89
all 13412
imp 13413 89
* 17 356
= 59 13415
imp 13416 89
all 13417
imp 13418 89
imp 13328 13419
imp 302 13420
all 13421
= 113 13410
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13422 13427
imp 13428 89
imp 13429 89
imp 13414 13430
imp 13431 89
spec 13407 12694 1413
= 289 168
imp 13434 89
all 13435
imp 13436 89
spec 308 6 2857
mp 302 13438 1413
spec 293 5 1413
mp 13437 13439 13440
mp 13414 1413 13441
imp 13273 89
= 70 112
imp 13444 89
all 13445
imp 13446 89
= 70 148
imp 13448 89
all 13449
imp 13450 89
imp 13447 13451
spec 322 1 1413
spec 321 5 13453
spec 13452 168 13454
imp 421 473
imp 302 13456
spec 13457 1 1413
mp 302 13458 1413
spec 324 17 10733
spec 209 168 8210
mp 13328 13461 1413
mp 13443 13462 1413
mp 360 13460 13463
mp 337 13459 13464
mp 341 13455 13465
mp 13419 1413 13466
intro 13467
= 64 13410
spec 13417 5 1413
= 5123 13415
subst 2727 1 168 1413 2729
* 1 356
= 361 13473
spec 66 168 1413
spec 13474 5 13475
subst 13471 168 1 13472 13476
mp 13469 13470 13477
intro 13478
mp 13419 1413 13479
intro 13480
mp 13443 13468 13481
intro 13482
dne 13483
intro 13484
intro 13485
gen 13486
mp 13422 1413 13487
= 8 13410
imp 13489 89
all 13490
imp 13491 89
spec 5014 1 5015
spec 8369 12694 13493
mp 121 13494 1413
spec 332 1 1413
spec 331 6 13496
mp 13437 13497 13440
mp 13492 13495 13498
mp 13426 13488 13499
intro 13500
mp 13429 13442 13501
intro 13502
mp 13432 13433 13503
intro 13504
intro 13505
mp 121 1413 1413
intro 13507
intro 13508
mp 346 1413 13509
intro 13510
dne 13511
mp 121 13506 13512
intro 13513
mp 344 1413 1413
intro 13515
intro 13516
mp 346 1413 13517
intro 13518
dne 13519
mp 344 13514 13520
intro 13521
mp 347 1413 1413
intro 13523
intro 13524
mp 349 1413 13525
intro 13526
dne 13527
mp 347 13522 13528
intro 13529
mp 349 1413 6780
intro 13531
dne 13532
mp 302 13530 13533
intro 13534
mp 350 13535 1413
mp 13409 1413 13536
intro 13537
gen 13538
mp 352 1413 13539
intro 13540
dne 13541
intro 13542
gen 13543
mp 13341 13393 13544
gen 13545
mp 355 13324 13546
intro 13547
+ 8908 1
= 13549 69
imp 13550 89
all 13551
imp 13552 89
= 25 8908
imp 13554 89
all 13555
imp 13556 89
= 113 9729
imp 13558 89
all 13559
imp 13560 89
+ 9729 1
= 13562 5
imp 13563 89
all 13564
imp 13565 89
imp 13566 121
imp 13561 13567
spec 8370 8905 8371
spec 13568 59 13569
= 5 8905
spec 8217 8905 8218
= 1 8908
refl 8905
law 13574
subst 13573 8905 5 3482 13575
mp 13571 13572 13576
mp 13557 13570 13577
= 13562 148
imp 13579 89
all 13580
imp 13581 89
imp 302 13582
imp 10545 13583
= 147 2968
imp 13585 89
all 13586
imp 13587 89
imp 108 13588
imp 8420 13589
all 13590
* 252 17
+ 13592 1
= 13593 148
imp 13594 89
all 13595
imp 13596 89
imp 108 13597
imp 1557 13598
all 13599
all 13600
spec 157 5 1413
spec 13601 5 13602
spec 13591 51 13603
spec 13584 1 13604
mp 6815 13605 6817
mp 302 13606 1413
mp 13553 13578 13607
intro 13608
gen 13609
gen 13610
mp 333 13548 13611
intro 13612
+ 3768 1
= 13614 11464
imp 13615 89
all 13616
imp 13617 89
= 3823 18
imp 13619 89
all 13620
imp 13621 89
imp 13622 1419
all 13623
spec 166 5 1413
spec 13624 1 13625
spec 164 51 13626
= 169 11464
imp 13628 89
all 13629
imp 13630 89
= 13614 168
imp 13632 89
all 13633
imp 13634 89
+ 3773 1
= 13636 356
imp 13637 89
all 13638
imp 13639 89
= 13636 5
imp 13641 89
all 13642
imp 13643 89
imp 4586 13644
imp 13640 13645
+ 3810 1
= 13647 17
imp 13648 89
all 13649
imp 13650 89
= 13647 5
imp 13652 89
all 13653
imp 13654 89
imp 108 13655
imp 13651 13656
all 13657
spec 125 11464 1413
spec 13658 6 13659
spec 13646 11493 13660
= 11464 6
imp 11467 13644
spec 110 11464 1413
spec 13663 6 13664
subst 13273 6 9069 11482 13275
subst 11467 9069 6 13666 11465
mp 13662 13665 13667
mp 13635 13661 13668
= 7 11464
imp 13670 89
all 13671
imp 13672 89
= 722 168
imp 13674 89
all 13675
imp 13676 89
imp 186 4586
imp 13677 13678
spec 4595 193 4596
spec 13679 11493 13680
mp 173 13681 1413
= 193 11493
imp 11492 186
spec 110 193 1413
spec 13684 11493 13685
subst 11496 11493 289 11495 11510
subst 11492 289 11493 13687 11512
mp 13683 13686 13688
mp 13673 13682 13689
mp 13631 13669 13690
mp 13618 13627 13691
intro 13692
gen 13693
gen 13694
mp 326 13613 13695
intro 13696
= 2893 406
imp 13698 89
all 13699
imp 13700 89
* 112 64
= 13702 69
spec 13699 64 1413
* 127 9548
= 13705 1
* 311 5
* 2968 17
= 13708 5123
refl 13707
law 13710
subst 13709 311 17 1413 13711
= 1 13708
spec 3684 5 3691
subst 13713 13707 13702 13714 13711
subst 13706 13707 69 13712 13715
mp 13703 13704 13716
intro 13717
mp 13701 1413 13718
intro 13719
gen 13720
mp 314 1413 13721
intro 13722
dne 13723
intro 13724
gen 13725
gen 13726
gen 13727
mp 323 13697 13728
intro 13729
+ 11025 1
= 13731 69
imp 13732 89
all 13733
imp 13734 89
= 289 11025
imp 13736 89
all 13737
imp 13738 89
= 13731 5
imp 13740 89
all 13741
imp 13742 89
imp 13743 302
imp 13739 13744
spec 2057 11025 2058
spec 13745 59 13746
= 51 11025
= 51 1
imp 13749 302
spec 110 51 1413
spec 13750 11025 13751
= 1 11025
refl 11025
law 13754
subst 13753 11025 51 11040 13755
mp 13748 13752 13756
mp 13739 13747 13757
= 13731 148
imp 13759 89
all 13760
imp 13761 89
imp 302 13762
imp 550 13763
= 8439 2968
imp 13765 89
all 13766
imp 13767 89
imp 108 13768
imp 417 13769
all 13770
spec 8454 5 8455
spec 13771 51 13772
spec 13764 1 13773
mp 298 13774 1413
mp 302 13775 1413
mp 13735 13758 13776
intro 13777
intro 13778
gen 13779
gen 13780
mp 310 13730 13781
intro 13782
imp 97 293
spec 175 0 1413
spec 13784 1 13785
mp 97 13786 5029
gen 13787
mp 294 13783 13788
intro 13789
= 51 225
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 223 13795
imp 13796 89
= 51 244
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 242 13802
imp 13803 89
s 939
+ 13805 1
= 13806 258
imp 13807 89
all 13808
imp 13809 89
+ 263 939
= 51 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
imp 13804 13818
imp 236 13819
all 13820
all 13821
imp 13797 89
imp 13822 13823
imp 13824 89
imp 13825 89
imp 13797 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
spec 285 51 1413
s 11025
= 217 13833
imp 13834 89
all 13835
imp 13836 89
* 1 13833
+ 13838 51
= 51 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
* 168 51
s 13847
= 7 13848
imp 13849 89
all 13850
imp 13851 89
* 1 13848
+ 13853 5
= 51 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13852 13859
imp 13860 89
s 9524
+ 13862 1
* 256 51
s 13864
= 13863 13865
imp 13866 89
all 13867
imp 13868 89
* 1 13865
+ 13870 9524
= 51 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13869 13876
imp 13877 89
imp 13861 13878
imp 236 13879
all 13880
all 13881
imp 13846 89
imp 13882 13883
imp 13884 89
imp 13885 89
imp 13846 13886
imp 13887 89
spec 13829 51 1413
+ 216 0
= 13890 13833
spec 13835 0 1413
= 13890 1
+ 51 51
= 1 13833
= 13833 1
= 1 13894
= 13894 1
+ 51 0
s 13899
= 13900 193
add0 51
law 13902
refl 13900
law 13904
subst 13901 13899 51 13903 13905
addS 51 0
law 13907
subst 13898 13900 216 13906 13908
refl 13894
law 13910
subst 13897 13894 216 13909 13911
= 13833 193
refl 13833
law 13914
subst 13913 11025 51 11040 13915
subst 13896 216 13894 13912 13916
subst 13895 13833 13894 13917 13915
+ 13894 0
add0 13894
law 13920
= 13890 11498
refl 13890
law 13923
subst 13922 216 13894 13912 13924
subst 13893 13919 13894 13921 13925
subst 13893 13894 13833 13918 13926
mp 13891 13892 13927
intro 13928
mp 13837 1413 13929
* 0 13833
+ 13931 51
= 51 13932
spec 13841 0 1413
= 1 13932
= 13932 1
+ 0 51
spec 3 51 1413
= 13932 11493
= 13931 1
* 0 13894
spec 49 13894 1413
= 13931 48
refl 13931
law 13944
subst 13943 13833 13894 13917 13945
subst 13940 13941 0 13942 13946
refl 13932
law 13948
subst 13939 13931 0 13947 13949
subst 13936 13937 51 13938 13950
subst 13935 13932 51 13951 13949
mp 13933 13934 13952
intro 13953
mp 13843 13930 13954
intro 13955
mp 13846 1413 13956
mp 13882 1413 6879
mp 13846 13958 13956
intro 13959
mp 13885 13957 13960
intro 13961
mp 13888 13889 13962
intro 13963
mp 13831 13832 13964
intro 13965
gen 13966
mp 288 13790 13967
intro 13968
spec 4595 1 4596
spec 10500 5 13970
spec 5756 1 5757
mp 108 13972 1413
mp 187 13973 1413
mp 186 13971 13974
mp 204 13975 1413
mp 6860 6861 13976
intro 13977
dne 13978
intro 13979
intro 13980
gen 13981
gen 13982
mp 215 13969 13983
intro 13984
mp 192 13009 1413
spec 1926 1 1413
+ 618 5
= 13988 1
= 1 133
refl 135
law 13991
subst 13990 135 17 1413 13992
subst 4265 17 135 13993 4273
= 13988 128
+ 51 3769
+ 112 193
+ 127 6
= 1 13998
= 13998 1
+ 127 9069
= 14001 1
+ 51 3822
= 14003 289
spec 9299 1 9300
refl 3801
law 14006
subst 14004 113 3769 14005 14007
+ 127 289
+ 51 128
= 14009 14010
spec 9311 51 9312
spec 14011 1 14012
subst 14002 3801 13996 14008 14013
= 13998 128
refl 13997
law 14016
subst 14015 193 289 11512 14017
subst 14000 3800 13996 14014 14018
subst 13999 13997 13996 14019 14017
+ 3742 1
+ 3798 5
= 14022 1
+ 3798 1
= 14024 14010
spec 10900 112 10901
spec 14025 1 14026
subst 14023 3801 13996 14008 14027
= 13988 13
refl 722
law 14030
subst 14029 356 3742 9903 14031
subst 13989 14021 13996 14028 14032
subst 13989 13996 13997 14020 14033
subst 13995 193 5 12248 14034
subst 13989 135 17 13994 14035
mp 1356 13987 14036
intro 14037
mp 1928 1413 14038
intro 14039
gen 14040
mp 196 13986 14041
intro 14042
dne 14043
mp 1359 1413 14044
intro 14045
= 112 113
subst 14047 0 1 2730 3521
subst 4878 25 5 1413 14048
mp 37 1413 14049
intro 14050
dne 14051
mp 1359 1413 14052
intro 14053
mp 192 14046 14054
intro 14055
dne 14056
mp 1359 1413 14057
intro 14058
gen 14059
mp 107 1413 14060
intro 14061
dne 14062
intro 14063
intro 14064
gen 14065
gen 14066
mp 211 13985 14067
intro 14068
= 8 168
imp 14070 89
all 14071
imp 14072 89
imp 894 14073
all 14074
imp 206 14075
all 14076
imp 97 89
imp 14078 13345
all 14079
ind 206
mp 97 1413 5029
intro 14082
dne 14083
intro 14084
gen 14085
mp 14080 14081 14086
= 25 356
imp 14088 89
all 14089
imp 14090 89
spec 175 1 1413
spec 174 17 14092
imp 13401 421
spec 14094 1 1413
= 619 6
imp 14096 89
all 14097
imp 14098 89
imp 692 14099
spec 175 17 1413
spec 14100 1 14101
mp 121 14102 1413
subst 1363 193 5 12248 14103
mp 1359 1413 14104
intro 14105
mp 345 14095 14106
mp 337 14093 14107
subst 13397 193 5 12248 14108
mp 14091 1413 14109
intro 14110
gen 14111
mp 196 13986 14112
intro 14113
dne 14114
mp 14073 1413 14115
intro 14116
spec 97 6 1413
subst 13328 0 1 2730 14118
mp 14073 1413 14119
intro 14120
mp 192 14117 14121
intro 14122
dne 14123
intro 14124
gen 14125
intro 14126
gen 14127
mp 14077 14087 14128
mp 207 14069 14129
intro 14130
= 193 0
imp 14132 89
= 6 193
imp 14134 89
all 14135
imp 14136 89
imp 14133 14137
imp 198 14138
all 14139
= 0 0
imp 14141 89
= 0 193
imp 14143 89
all 14144
imp 14145 89
imp 14142 14146
ind 198
mp 14141 1413 5032
intro 14149
dne 14150
intro 14151
mp 14147 14148 14152
= 193 193
spec 14135 1 1413
refl 193
law 14156
mp 14154 14155 14157
intro 14158
intro 14159
intro 14160
gen 14161
mp 14140 14153 14162
mp 199 14131 14163
intro 14164
mp 186 13971 1413
spec 110 1 1413
spec 109 5 14167
subst 2847 5 1 1413 2855
mp 2727 14168 14169
mp 204 14166 14170
mp 6860 6861 14171
intro 14172
intro 14173
gen 14174
gen 14175
mp 190 14165 14176
intro 14177
nz 1
law 14179
+ 5 193
= 14181 11468
+ 1 6
= 14183 11498
= 6 0
imp 14184 14185
+ 1 168
= 14187 13
= 168 5
imp 14188 14189
all 14190
spec 46 193 1413
spec 14191 0 14192
spec 14186 5 14193
+ 17 6
= 14195 1
= 1 3514
refl 11468
law 14198
subst 14197 11468 5 11472 14199
subst 11448 5 11468 14200 1413
+ 17 9069
= 14202 1
+ 17 289
= 14204 11457
spec 9153 51 9154
spec 14205 1 14206
subst 14203 10359 11445 11455 14207
= 14195 25
refl 14181
law 14210
subst 14209 193 289 11512 14211
subst 14196 10358 11445 14208 14212
subst 14196 11445 7 11487 14213
subst 14196 7 11468 14201 14214
mp 14182 14194 14215
mp 14132 14180 14216
mp 89 1413 14217
intro 14218
gen 14219
mp 179 1413 14220
intro 14221
dne 14222
intro 14223
gen 14224
mp 182 14178 14225
intro 14226
spec 13675 1 1413
+ 356 5
= 14229 193
= 1 135
refl 25
law 14232
subst 14231 25 5 1413 14233
subst 2847 5 25 14234 2855
= 14229 1
+ 51 42
s 25
s 135
= 1 14239
= 14239 1
+ 42 51
+ 5 112
+ 14243 51
= 14244 1
+ 1 3740
spec 10360 17 10362
+ 1 3768
+ 5 3773
= 14249 8
refl 14248
law 14251
subst 14250 3768 3740 3772 14252
+ 14243 1
= 14254 9151
spec 22 17 8854
spec 14255 51 14256
subst 14245 14248 14246 14253 14257
subst 14245 14246 14237 14247 14258
s 42
= 1 14244
+ 42 0
s 14262
+ 14243 0
s 14264
= 14265 193
add0 42
law 14267
refl 14263
law 14269
subst 14266 14262 42 14268 14270
addS 42 0
law 14272
subst 14245 14263 14260 14271 14273
refl 14242
law 14275
subst 14261 14242 14260 14274 14276
= 14239 193
spec 3770 1 3771
refl 14238
law 14280
subst 14278 25 42 14279 14281
subst 14241 14260 14242 14277 14282
subst 14241 14242 14237 14259 14283
subst 14240 14238 14237 14284 14281
+ 3742 5
= 14286 1
+ 51 135
= 14288 289
refl 11457
law 14290
subst 14289 25 42 14279 14291
= 14021 3801
spec 10900 17 10901
spec 14293 1 14294
subst 14287 11457 14237 14292 14295
= 14229 13
refl 169
law 14298
subst 14297 168 3740 3788 14299
subst 14236 11456 14237 14296 14300
subst 14236 14237 14238 14285 14301
subst 14230 25 5 14235 14302
mp 170 14228 14303
intro 14304
mp 13677 1413 14305
intro 14306
gen 14307
mp 107 1413 14308
intro 14309
dne 14310
intro 14311
gen 14312
gen 14313
mp 176 14227 14314
intro 14315
spec 130 1 1413
+ 113 5
= 14318 18
= 3823 113
= 3822 112
imp 14320 14321
= 6311 8
= 6310 5
imp 14323 14324
all 14325
spec 40 113 1413
spec 14326 17 14327
spec 14322 5 14328
+ 3822 17
= 14330 1
+ 1 14243
+ 133 5
= 1 14333
= 14333 1
+ 3735 5
= 14336 1
+ 5 3769
spec 32 112 9169
+ 17 3822
= 14340 25
refl 9151
law 14342
subst 14341 113 3769 14005 14343
+ 3735 1
+ 17 128
= 14345 14346
spec 8812 112 8813
spec 14347 1 14348
subst 14337 9151 14338 14344 14349
subst 14337 14338 14332 14339 14350
= 14333 13
spec 9299 5 9300
refl 159
law 14354
subst 14352 135 14243 14353 14355
subst 14335 14254 14332 14351 14356
subst 14334 159 14332 14357 14355
+ 3769 5
+ 5 127
+ 14360 17
= 14361 1
+ 1 135
+ 5 133
= 14364 8
refl 14363
law 14366
subst 14365 135 14243 14353 14367
+ 14360 1
= 14369 3804
spec 22 112 8854
spec 14370 5 14371
subst 14362 14363 14332 14368 14372
= 14330 42
refl 14318
law 14375
subst 14374 113 3769 14005 14376
subst 14331 14359 14332 14373 14377
subst 14331 14332 159 14358 14378
subst 14331 159 18 1413 14379
mp 14319 14329 14380
mp 114 14317 14381
intro 14382
mp 132 1413 14383
intro 14384
gen 14385
mp 162 1413 14386
intro 14387
dne 14388
intro 14389
gen 14390
gen 14391
gen 14392
mp 167 14316 14393
intro 14394
+ 1160 1
= 14396 146
imp 14397 89
all 14398
imp 14399 89
+ 3586 1
= 14401 1160
imp 14402 89
all 14403
imp 14404 89
+ 9524 2893
+ 1160 14406
= 14407 146
spec 14403 14406 1413
+ 5292 64
+ 3586 14410
= 14411 1080
= 1 8700
refl 532
law 14414
subst 14413 532 127 1413 14415
subst 7647 127 532 14416 7649
* 8700 5
+ 5292 14418
+ 3586 14419
* 8700 1
= 14420 14421
= 1 3822
refl 113
law 14424
subst 14423 113 17 1413 14425
subst 4265 17 113 14426 4273
= 14420 1
+ 9524 854
+ 2180 14429
+ 64 14430
* 532 113
* 8700 3822
= 1 14433
= 14433 1
+ 5 252
* 14436 3769
+ 17 569
* 14438 14360
= 14439 1
+ 64 9524
+ 2180 854
+ 14441 14442
+ 9548 5292
+ 975 5200
+ 14444 14445
= 14446 1
+ 9524 14442
+ 64 14448
+ 5292 14445
+ 9548 14450
= 14451 9566
+ 5292 2156
+ 975 10885
= 14453 14454
spec 11919 2180 11920
spec 14455 854 14456
refl 14449
law 14458
subst 14452 14448 14430 14457 14459
+ 14444 1
+ 9548 10885
= 14461 14462
spec 9676 9524 9677
spec 14463 14442 14464
subst 14447 14449 14431 14460 14465
* 5 3769
* 252 3769
+ 14467 14468
* 17 14360
* 569 14360
+ 14470 14471
= 14472 1
+ 14441 14468
+ 14444 14471
= 14475 14461
= 14471 1
+ 2898 1160
+ 9376 3586
= 14479 1
+ 2180 1160
+ 975 3586
= 14482 2156
spec 9383 112 9384
refl 14481
law 14485
subst 14483 1160 854 14484 14486
+ 1 3586
= 14479 14488
refl 14478
law 14490
subst 14489 2898 2180 9385 14491
subst 14480 14481 14442 14487 14492
* 569 8
+ 9376 9382
= 14494 14495
* 576 8
* 576 5
+ 14498 12063
= 14497 14499
all 14500
spec 74 252 1413
spec 14501 1 14502
spec 14496 112 14503
subst 14477 14478 14442 14493 14504
refl 14474
law 14506
subst 14476 14468 14442 14505 14507
+ 1 14471
= 14472 14509
= 14470 1
+ 59 9524
+ 69 5292
= 14513 11756
refl 14512
law 14515
subst 14514 59 64 10945 14516
spec 8922 1 8923
spec 72 112 14518
subst 14511 14512 14441 14517 14519
refl 14469
law 14521
subst 14510 14467 14441 14520 14522
subst 14473 14474 14443 14508 14523
* 14438 1
+ 70 9382
= 14525 14526
* 135 1
+ 311 59
= 14528 14529
all 14530
spec 80 5 1413
spec 14531 252 14532
spec 14527 3769 14533
subst 14440 14469 14443 14524 14534
subst 14440 14443 14431 14466 14535
* 14436 113
* 14438 3822
= 14538 14525
refl 14537
law 14540
subst 14539 113 3769 14005 14541
* 1 3822
= 14433 14543
spec 9014 5 9015
refl 14432
law 14546
subst 14544 532 14436 14545 14547
subst 14435 14537 14437 14542 14548
subst 14435 14437 14431 14536 14549
subst 14434 14432 14431 14550 14547
+ 2180 9524
+ 64 14552
+ 854 14553
+ 975 5292
+ 9548 14555
+ 5200 14556
= 14557 1
+ 854 14552
+ 64 14559
+ 5200 14555
+ 9548 14561
= 14562 9566
= 14561 1
+ 854 9524
+ 2180 14565
+ 5200 5292
+ 975 14567
= 14568 2156
+ 5200 1
+ 1 5200
= 14570 14571
spec 15 854 1413
spec 14572 9524 14573
refl 14566
law 14575
subst 14569 14565 14429 14574 14576
+ 5200 2156
+ 975 14570
= 14578 14579
+ 5227 8
+ 5227 1
+ 5 14582
= 14581 14583
all 14584
spec 34 854 1413
spec 14585 2180 14586
spec 14580 9524 14587
subst 14564 14566 14430 14577 14588
refl 14560
law 14590
subst 14563 14559 14430 14589 14591
+ 5200 9566
+ 9548 14570
= 14593 14594
spec 14585 64 14586
spec 14595 14552 14596
subst 14558 14560 14431 14592 14597
* 532 1
+ 9524 14599
+ 854 14600
+ 5200 14419
= 14602 14570
= 14419 1
+ 64 2180
+ 9524 14605
+ 9548 975
+ 5292 14607
= 14608 1
+ 9524 2180
+ 64 14610
+ 5292 975
+ 9548 14612
= 14613 9566
spec 11757 2180 11758
refl 14611
law 14616
subst 14614 14610 14552 14615 14617
+ 5292 9566
= 14619 14462
spec 11919 64 11920
spec 14620 2180 14621
subst 14609 14611 14553 14618 14622
= 14419 10885
= 14418 1
* 14436 1
* 14438 5
= 14627 1
+ 59 2898
+ 69 9376
= 14630 1
+ 64 2898
+ 9548 9376
= 14633 9566
refl 14632
law 14635
subst 14634 2898 2180 9385 14636
= 14630 9389
refl 14629
law 14639
subst 14638 59 64 10945 14640
subst 14631 14632 14605 14637 14641
spec 14527 1 14533
subst 14628 14629 14605 14642 14643
= 14418 64
refl 14599
law 14646
subst 14645 532 14436 14545 14647
subst 14625 14626 14605 14644 14648
refl 14600
law 14650
subst 14624 14599 14605 14649 14651
subst 14604 14606 14553 14623 14652
refl 14601
law 14654
subst 14603 14600 14553 14653 14655
+ 1 14419
= 14420 14657
+ 1160 14600
refl 14659
law 14660
subst 14658 1160 854 14484 14661
subst 14428 14601 14554 14656 14662
subst 14428 14554 14431 14598 14663
subst 14428 14431 14432 14551 14664
subst 14422 113 17 14427 14665
subst 14412 532 127 14417 14666
mp 14408 14409 14667
intro 14668
mp 14405 1413 14669
intro 14670
gen 14671
mp 116 1413 14672
intro 14673
dne 14674
mp 14400 1413 14675
intro 14676
gen 14677
mp 131 1413 14678
intro 14679
dne 14680
intro 14681
intro 14682
gen 14683
gen 14684
gen 14685
gen 14686
mp 158 14395 14687
intro 14688
+ 3732 1
= 14690 133
imp 14691 89
all 14692
imp 14693 89
+ 1163 1
= 14695 3732
imp 14696 89
all 14697
imp 14698 89
+ 3732 8
= 14700 133
spec 14697 8 1413
+ 1163 18
= 14703 3769
+ 8700 1
= 14703 14705
= 14703 1
+ 5 3795
+ 1 14708
+ 532 113
+ 8700 3822
= 1 14711
= 14711 1
+ 14436 3769
+ 14438 14360
= 14715 1
+ 1 3795
+ 5 14717
spec 32 3795 9169
+ 252 3769
+ 5 14720
+ 569 14360
+ 17 14722
= 14723 25
= 14722 1
+ 1 3732
+ 5 1163
= 14727 8
spec 9014 112 9015
refl 14726
law 14730
subst 14728 3732 3795 14729 14731
+ 576 8
+ 5 1566
= 14733 14734
all 14735
spec 34 252 1413
spec 14736 1 14737
spec 3760 112 14738
subst 14725 14726 14717 14732 14739
refl 14721
law 14741
subst 14724 14720 14717 14740 14742
+ 14438 1
+ 17 1461
= 14744 14745
spec 8812 252 8813
spec 14746 3769 14747
subst 14716 14721 14718 14743 14748
subst 14716 14718 14709 14719 14749
+ 14436 113
+ 14438 3822
= 14752 14744
refl 14751
law 14754
subst 14753 113 3769 14005 14755
+ 1 3822
= 14711 14757
refl 14710
law 14759
subst 14758 532 14436 14545 14760
subst 14713 14751 14714 14756 14761
subst 14713 14714 14709 14750 14762
subst 14712 14710 14709 14763 14760
+ 3795 13
+ 127 569
+ 14766 8863
= 14767 1
+ 1 14436
+ 112 14769
+ 5 14438
+ 127 14771
= 14772 1
+ 112 14436
+ 1 14774
+ 127 14438
+ 5 14776
= 14777 8
+ 127 25
= 14779 14346
spec 9311 5 9312
spec 14780 252 14781
refl 14775
law 14783
subst 14778 14774 14708 14782 14784
spec 3805 14436 9319
subst 14773 14775 14709 14785 14786
+ 252 13
+ 112 14788
+ 569 8863
+ 127 14790
= 14791 128
= 14790 1
+ 1 532
+ 5 8700
= 14795 8
refl 14794
law 14797
subst 14796 532 14436 14545 14798
spec 3760 5 14738
subst 14793 14794 14769 14799 14800
refl 14789
law 14802
subst 14792 14788 14769 14801 14803
+ 14766 1
+ 127 1461
= 14805 14806
+ 532 1
= 14808 9308
all 14809
spec 23 112 1413
spec 14810 252 14811
spec 14807 13 14812
subst 14768 14789 14770 14804 14813
subst 14768 14770 14709 14787 14814
+ 3795 8
+ 14766 18
= 14817 14805
refl 14816
law 14819
subst 14818 8 13 9111 14820
+ 1 18
= 14703 14822
refl 14700
law 14824
subst 14823 3732 3795 14729 14825
subst 14707 14816 14765 14821 14826
subst 14707 14765 14709 14815 14827
subst 14707 14709 14710 14764 14828
subst 14706 113 17 14427 14829
subst 14704 532 127 14417 14830
mp 14701 14702 14831
intro 14832
mp 14699 1413 14833
intro 14834
gen 14835
mp 116 1413 14836
intro 14837
dne 14838
mp 14694 1413 14839
intro 14840
gen 14841
mp 131 1413 14842
intro 14843
dne 14844
intro 14845
intro 14846
gen 14847
gen 14848
gen 14849
gen 14850
mp 145 14689 14851
intro 14852
= 3803 17
spec 1555 8 1413
+ 252 18
= 14856 1
= 14856 13
= 1 6310
subst 14859 3822 112 1413 6440
refl 112
law 14861
subst 10688 112 3822 14860 14862
+ 1 14360
+ 6310 5
= 1 14865
= 14865 1
+ 6616 5
= 14868 1
+ 5 7680
spec 32 127 9169
+ 17 532
= 14872 25
spec 3749 1 3750
refl 3804
law 14875
subst 14873 128 7680 14874 14876
+ 6616 1
+ 17 1277
= 14878 14879
spec 8812 127 8813
spec 14880 1 14881
subst 14869 3804 14870 14877 14882
subst 14869 14870 14864 14871 14883
= 14865 13
spec 3749 5 3750
refl 3823
law 14887
subst 14885 3822 14360 14886 14888
subst 14867 14369 14864 14884 14889
subst 14866 3823 14864 14890 14888
+ 127 13
+ 252 8863
= 14893 1
+ 5 6310
= 14895 8
refl 14757
law 14897
subst 14896 3822 14360 14886 14898
spec 3761 1 3762
spec 9310 5 14900
subst 14894 14757 14864 14899 14901
= 14856 1277
refl 3803
law 14904
subst 14903 8 13 9111 14905
subst 14857 14892 14864 14902 14906
subst 14857 14864 3823 14891 14907
subst 14858 3822 112 14863 14908
subst 14857 113 17 14427 14909
mp 14854 14855 14910
intro 14911
mp 1557 1413 14912
intro 14913
gen 14914
mp 116 1413 14915
intro 14916
dne 14917
mp 1419 1413 14918
intro 14919
gen 14920
mp 116 1413 14921
intro 14922
dne 14923
intro 14924
intro 14925
gen 14926
gen 14927
gen 14928
mp 126 14853 14929
intro 14930
= 11468 1
spec 106 0 1413
= 3514 1
subst 14934 5 1 1413 11472
mp 14932 14933 14935
intro 14936
intro 14937
gen 14938
gen 14939
mp 111 14931 14940
intro 14941
= 11493 193
spec 100 51 1413
= 1 6
subst 14945 193 289 11512 14157
subst 11497 289 193 14946 11495
mp 14943 14944 14947
intro 14948
gen 14949
mp 103 14942 14950
intro 14951
spec 95 1 1413
spec 3 1 1413
mp 3 14953 14954
intro 14955
gen 14956
mp 98 14952 14957
intro 14958
= 11498 1
spec 90 0 1413
mp 14960 14961 11502
intro 14962
gen 14963
mp 93 14959 14964
intro 14965
* 69 193
* 5 193
* 17 14968
= 14967 14969
imp 84 14970
all 14971
* 59 0
* 1 0
* 5 14974
= 14973 14975
ind 84
* 69 0
= 14978 1
* 5 0
= 5046 70
= 1 14980
mul0 1
law 14983
refl 14974
law 14985
subst 14982 14974 0 14984 14986
refl 14980
law 14988
subst 14981 0 14974 14987 14989
= 1 5046
mul0 5
law 14992
subst 14991 14980 0 14993 14989
subst 2716 14980 14975 14990 14994
mul0 59
law 14996
subst 14979 0 14975 14995 14997
mp 14976 14977 14998
* 406 6
= 15000 1
+ 82 69
* 406 5
+ 15003 406
= 15004 1
+ 83 69
+ 12170 406
= 15007 1
+ 59 5
* 17 15009
+ 69 17
* 112 15011
= 15012 311
* 17 6
= 1 15014
mulS 5 1
law 15016
refl 14968
law 15018
subst 15015 14968 15009 15017 15019
refl 15010
law 15021
subst 15013 15009 14968 15020 15022
= 1 15012
+ 69 1
* 112 15025
+ 12170 311
= 15026 15027
spec 9742 59 9743
spec 15028 5 15029
subst 15024 15010 15006 15030 15022
subst 15008 15010 14969 15023 15031
= 15004 11250
refl 15002
law 15034
subst 15033 82 83 1413 15035
subst 15005 15006 14969 15032 15036
mulS 69 1
law 15038
subst 15001 15002 14969 15037 15039
intro 15040
gen 15041
mp 14972 14999 15042
gen 15043
gen 15044
mp 87 14966 15045
intro 15046
+ 112 17
* 15048 5
= 15049 1
* 1 18
* 5 15048
= 15052 1
+ 5123 64
+ 9524 9548
= 15055 1
+ 70 64
+ 148 9548
= 15058 4985
spec 66 1 1413
spec 65 5 15060
refl 15057
law 15062
subst 15059 64 59 15061 15063
+ 1 9548
= 15055 15065
spec 65 17 15060
refl 15054
law 15068
subst 15066 5123 70 15067 15069
subst 15056 15057 77 15064 15070
* 5 113
+ 9524 59
= 15072 15073
spec 73 17 8958
spec 15074 5 15075
subst 15053 15054 77 15071 15076
* 15048 1
* 1 15048
= 15078 15079
spec 66 18 1413
spec 15080 1 15081
subst 15050 15051 77 15077 15082
gen 15083
gen 15084
gen 15085
mp 81 15047 15086
intro 15087
* 17 14181
* 17 193
+ 69 15090
= 15089 15091
imp 72 15092
all 15093
* 5 11498
+ 59 14980
= 15095 15096
ind 72
* 17 11468
= 15099 1
= 69 1
+ 59 0
+ 69 0
= 15103 15025
refl 15102
law 15105
subst 15104 0 14980 14994 15106
= 1 15103
add0 59
law 15109
subst 15108 15102 59 15110 15106
subst 15101 15102 15096 15107 15111
= 15099 70
refl 15095
law 15114
subst 15113 11498 1 11502 15115
subst 15100 59 15096 15112 15116
mp 15097 15098 15117
* 112 14195
= 15119 1
* 17 9
s 18
* 112 15122
= 15123 1
+ 68 17
* 112 18
+ 15126 112
= 15127 1
+ 71 17
+ 406 148
+ 15130 112
= 15131 1
+ 70 17
+ 69 15133
+ 148 112
+ 406 15135
+ 406 1
= 15136 15137
* 112 6
= 1 15139
mulS 17 1
law 15141
refl 15090
law 15143
subst 15140 15090 15133 15142 15144
refl 15134
law 15146
subst 15138 15133 15090 15145 15147
+ 15130 1
+ 406 4985
= 15149 15150
+ 3389 5
+ 15152 1
+ 3389 8
= 15153 15154
all 15155
spec 23 69 1413
spec 15156 70 15157
spec 15151 17 15158
subst 15132 15134 15091 15148 15159
= 15127 3769
refl 15125
law 15162
subst 15161 68 71 1413 15163
subst 15128 15129 15091 15160 15164
mulS 17 8
law 15166
subst 15124 15125 15091 15165 15167
= 15119 311
addS 5 1
law 15170
refl 15089
law 15172
subst 15169 14181 9 15171 15173
subst 15120 15121 15091 15168 15174
intro 15175
gen 15176
mp 15094 15118 15177
gen 15178
gen 15179
mp 75 15088 15180
intro 15181
= 14968 13030
imp 65 15183
all 15184
= 14974 48
ind 65
= 14980 1
* 0 5
= 1 15189
spec 49 1 1413
refl 48
law 15192
subst 15190 48 0 15191 15193
subst 15188 0 48 15194 14984
mp 15186 15187 15195
= 15014 1
= 15011 1
+ 64 5
* 6 17
= 1 15200
spec 62 1 1413
spec 61 5 15202
refl 13030
law 15204
subst 15201 13030 15199 15203 15205
= 15011 42
refl 15009
law 15208
subst 15207 59 64 1413 15209
subst 15198 15199 13030 15206 15210
subst 15197 15009 13030 15211 15017
intro 15212
gen 15213
mp 15185 15196 15214
gen 15215
mp 67 15182 15216
intro 15217
* 6 193
+ 14968 193
= 15219 15220
imp 61 15221
all 15222
+ 14974 0
= 13154 15224
ind 61
= 13158 1
+ 14980 0
= 1 15228
add0 14974
law 15230
refl 15224
law 15232
subst 15229 15224 14974 15231 15233
subst 2716 14974 15224 15234 14987
subst 15227 0 15224 15235 13162
mp 15225 15226 15236
* 168 6
= 15238 1
+ 11721 168
= 15240 1
+ 60 6
+ 69 5
+ 15243 168
= 15244 1
+ 60 5
s 15246
+ 15243 17
s 15248
= 15249 1
+ 15009 1
s 15251
+ 15011 5
s 15253
= 15254 1
+ 15009 193
+ 15011 6
= 15257 14183
refl 15256
law 15259
subst 15258 15009 14968 15020 15260
= 1 15257
addS 15009 1
law 15263
subst 15262 15256 15252 15264 15260
subst 15255 15256 15220 15261 15265
= 15249 193
+ 15243 1
+ 15025 5
= 15268 15269
+ 502 1
+ 15137 5
= 15271 15272
all 15273
spec 29 59 1413
spec 15274 1 15275
spec 15270 5 15276
refl 15247
law 15278
subst 15267 15246 15251 15277 15279
subst 15250 15252 15220 15266 15280
addS 60 5
law 15282
subst 15245 15247 15220 15281 15283
= 15240 14187
subst 15285 58 60 1413 13282
subst 15241 15242 15220 15284 15286
mulS 6 1
law 15288
subst 15239 13280 15220 15287 15289
intro 15290
gen 15291
mp 15223 15237 15292
gen 15293
mp 63 15218 15294
intro 15295
* 51 193
= 15297 193
imp 56 15298
all 15299
* 51 0
= 15301 0
ind 56
mul0 51
law 15304
mp 15302 15303 15305
* 51 6
= 15307 1
+ 55 51
+ 218 51
= 15310 1
+ 55 0
s 15312
+ 218 0
s 15314
= 15315 1
s 55
= 219 193
refl 15317
law 15319
subst 15318 55 1 1413 15320
= 15315 193
add0 55
law 15323
refl 15313
law 15325
subst 15322 15312 55 15324 15326
subst 15316 15317 193 15321 15327
addS 55 0
law 15329
subst 15311 15313 193 15328 15330
mulS 51 1
law 15332
subst 15308 15309 193 15331 15333
intro 15334
gen 15335
mp 15300 15306 15336
mp 57 15296 15337
intro 15338
= 8905 1
+ 14974 1
+ 14980 5
= 15342 1
= 15342 13
refl 15341
law 15345
subst 15344 14974 0 14984 15346
subst 15343 2 1 14954 15347
mulS 1 0
law 15349
subst 15340 15341 1 15348 15350
gen 15351
mp 54 15339 15352
intro 15353
* 0 193
= 15355 0
imp 49 15356
all 15357
* 0 0
= 15359 0
ind 49
mul0 0
law 15362
mp 15360 15361 15363
* 0 6
= 15365 1
+ 48 0
+ 15189 0
= 15368 1
add0 48
law 15370
subst 15369 48 0 1413 15371
mulS 0 1
law 15373
subst 15366 15367 0 15372 15374
intro 15375
gen 15376
mp 15358 15364 15377
mp 50 15354 15378
intro 15379
= 113 25
imp 15381 4261
= 128 8
= 127 5
imp 15383 15384
all 15385
spec 40 17 1413
spec 15386 5 15387
spec 15382 1 15388
= 135 1
= 14243 1
spec 14 5 11494
subst 15391 13 8 15392 1413
subst 15390 42 8 15393 14279
mp 36 15389 15394
intro 15395
gen 15396
gen 15397
gen 15398
mp 47 15380 15399
intro 15400
+ 17 193
= 15402 14181
imp 15403 37
imp 38 15404
all 15405
= 11468 11498
imp 15407 104
ind 38
subst 14934 11498 1 11502 1413
subst 4092 11468 1 15410 14200
intro 15411
mp 15408 15409 15412
= 14238 9
inj 25 8
law 15415
+ 112 6
= 15417 1
subst 15418 14181 9 15171 1413
= 1 15417
addS 17 1
law 15421
refl 15402
law 15423
subst 15420 15402 14238 15422 15424
subst 14241 15402 9 15419 15425
mp 15414 15416 15426
mp 36 1413 15427
intro 15428
intro 15429
gen 15430
mp 15406 15413 15431
gen 15432
gen 15433
mp 41 15401 15434
intro 15435
+ 112 18
= 15437 1
+ 15048 5
= 15439 1
+ 8863 1
+ 17 112
+ 15442 1
= 15443 9593
spec 8812 17 8813
spec 15444 1 15445
= 15439 13
spec 3770 5 3771
refl 19
law 15449
subst 15447 18 8863 15448 15450
subst 15440 15441 31 15446 15451
= 1 15439
+ 15048 1
= 15454 9592
spec 3825 5 3826
spec 15455 1 15456
subst 15453 19 20 15457 15450
subst 15438 19 31 15452 15458
gen 15459
gen 15460
gen 15461
mp 35 15436 15462
intro 15463
+ 17 13
+ 135 17
= 1 15466
spec 3825 1 3826
spec 8811 5 15468
refl 26
law 15470
subst 15467 26 15465 15469 15471
= 15437 113
refl 20
law 15474
subst 15473 8 13 9111 15475
subst 15438 15465 26 15472 15476
subst 15440 20 26 15477 15457
gen 15478
gen 15479
gen 15480
mp 30 15464 15481
intro 15482
+ 18 193
+ 17 14181
= 15484 15485
imp 21 15486
all 15487
+ 8 0
+ 5 11498
= 15489 15490
ind 21
+ 18 0
= 15493 1
= 18 25
= 1 11468
refl 11498
law 15497
subst 15496 11498 1 11502 15498
refl 8
law 15500
subst 15495 1 11498 15499 15501
add0 8
law 15503
subst 15494 8 15490 15502 15504
mp 15491 15492 15505
+ 15048 6
= 15507 1
s 19
s 15439
= 15510 1
s 20
s 15437
= 15513 1
+ 17 9
+ 112 15122
= 15516 113
= 1 14195
subst 15518 14181 9 15171 14211
refl 15515
law 15520
subst 15517 9 14181 15519 15521
= 1 15516
addS 17 8
law 15524
subst 15523 15515 15512 15525 15521
subst 15514 15515 15485 15522 15526
= 15510 193
refl 15509
law 15529
subst 15528 19 20 1413 15530
subst 15511 15512 15485 15527 15531
addS 18 1
law 15533
subst 15508 15509 15485 15532 15534
intro 15535
gen 15536
mp 15488 15506 15537
gen 15538
gen 15539
mp 24 15483 15540
intro 15541
= 14181 11440
imp 14 15543
all 15544
= 11498 2
ind 14
+ 0 5
= 1 15548
refl 2
law 15550
subst 15549 2 1 14954 15551
subst 14932 1 2 15552 11502
mp 15546 15547 15553
= 15122 1
s 13
= 1 11443
spec 11 1 1413
spec 10 5 15558
subst 15557 11440 15556 15559 11514
= 15122 193
refl 9
law 15562
subst 15561 8 13 1413 15563
subst 15555 15556 11440 15560 15564
subst 14196 9 11440 15565 15171
intro 15566
gen 15567
mp 15545 15554 15568
gen 15569
mp 16 15542 15570
intro 15571
+ 6 193
s 14181
= 15573 15574
imp 10 15575
all 15576
+ 193 0
= 15578 11499
ind 10
+ 6 0
= 15581 1
subst 14134 1 11498 15499 14157
add0 193
law 15584
subst 15582 193 11499 15583 15585
mp 15579 15580 15586
+ 168 6
= 15588 1
s 7
s 11446
= 15591 1
s 9
s 15122
= 15594 193
refl 15593
law 15596
subst 15595 9 14181 15519 15597
= 15591 193
refl 15590
law 15600
subst 15599 7 9 1413 15601
subst 15592 15593 15574 15598 15602
addS 6 1
law 15604
subst 15589 15590 15574 15603 15605
intro 15606
gen 15607
mp 15577 15587 15608
gen 15609
mp 12 15572 15610
intro 15611
+ 0 193
= 15613 193
imp 3 15614
all 15615
+ 0 0
= 15617 0
ind 3
add0 0
law 15620
mp 15618 15619 15621
+ 0 6
= 15623 1
s 2
s 15548
= 15626 193
refl 15625
law 15628
subst 15627 2 1 1413 15629
addS 0 1
law 15631
subst 15624 15625 193 15630 15632
intro 15633
gen 15634
mp 15616 15622 15635
mp 4 15612 15636"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))))) :=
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
