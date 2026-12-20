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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 5 0
imp 16 17
v n3
+ 19 3
= 20 1
imp 21 7
all 22
imp 23 7
imp 24 17
= 4 11
imp 26 7
all 27
imp 28 7
= 4 19
imp 30 7
all 31
imp 32 7
s 5
= 34 19
* 1 5
s 36
= 4 37
imp 38 7
all 39
imp 40 7
v n2
* 3 37
+ 43 1
= 42 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 41 49
imp 50 7
s 42
+ 52 3
v n6
= 53 54
imp 55 7
all 56
imp 57 7
+ 34 3
* 52 19
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 5
= 11 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n10
* 5 75
s 76
+ 77 3
s 52
* 79 19
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 11 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 74 94
imp 58 95
all 96
all 97
s 19
+ 99 3
s 11
* 101 5
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 19
= 42 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 116 7
imp 98 117
imp 118 7
imp 119 7
imp 51 120
imp 121 7
imp 122 7
all 123
imp 124 7
imp 125 7
all 126
imp 127 7
v n5
= 59 129
imp 130 7
all 131
imp 132 7
+ 129 3
* 5 54
= 134 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 133 140
imp 141 7
imp 142 7
imp 128 143
imp 144 7
imp 145 7
imp 35 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 33 154
imp 29 155
imp 156 7
imp 25 157
imp 158 7
imp 159 7
imp 18 160
imp 161 7
v n8
* 5 163
s 164
+ 165 3
= 166 81
imp 167 7
all 168
imp 169 7
+ 86 164
= 11 171
imp 172 7
all 173
imp 174 7
imp 175 7
imp 170 176
imp 177 7
imp 74 178
imp 58 179
all 180
all 181
imp 182 117
imp 183 7
imp 184 7
imp 51 185
imp 186 7
imp 187 7
all 188
imp 189 7
imp 190 7
all 191
imp 192 7
= 20 5
imp 194 7
all 195
imp 196 7
imp 193 197
imp 162 198
all 199
all 200
all 201
imp 10 202
all 203"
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
= 217 112
imp 218 89
all 219
imp 220 89
= 217 17
imp 222 89
all 223
imp 224 89
= 113 51
imp 226 89
all 227
imp 228 89
imp 229 191
= 25 51
imp 231 89
all 232
imp 233 89
imp 234 191
= 6 17
* 51 5
s 237
= 217 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 51
= 17 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n6
= 169 252
imp 253 89
all 254
imp 255 89
* 168 112
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n9
* 5 272
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
s 112
+ 296 1
s 127
* 298 5
s 299
= 297 300
imp 301 89
all 302
imp 303 89
* 1 300
+ 305 112
= 17 306
imp 307 89
all 308
imp 309 89
imp 310 89
imp 304 311
imp 312 89
imp 313 89
imp 295 314
imp 315 89
imp 316 89
imp 251 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 7 127
imp 326 89
all 327
imp 328 89
v n5
* 5 330
= 128 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
imp 338 89
imp 325 339
imp 340 89
imp 341 89
imp 236 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 225 350
imp 221 351
imp 352 89
imp 235 353
imp 354 89
imp 355 89
imp 230 356
imp 357 89
imp 358 350
imp 225 359
imp 221 360
all 361
all 362
all 363
= 7 17
imp 365 89
all 366
imp 367 89
imp 200 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 331
+ 396 1
= 397 278
imp 398 89
all 399
imp 400 89
+ 283 331
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 271 409
imp 395 410
all 411
all 412
imp 251 89
imp 413 414
imp 415 89
imp 416 89
imp 251 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 296
imp 482 89
all 483
imp 484 89
* 296 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 258 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 262 506
imp 507 89
imp 508 271
all 509
all 510
all 511
all 512
imp 271 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 330
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 330
s 558
* 559 5
* 296 330
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 368 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 296 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 296
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 330 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 330 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 330
imp 686 89
all 687
imp 688 89
* 168 252
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 271 546
all 730
all 731
all 732
all 733
+ 298 1
s 330
= 735 736
imp 737 89
all 738
imp 739 89
+ 299 112
= 741 330
* 298 1
+ 743 17
= 744 330
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 296
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 271 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 330 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 271
imp 256 853
all 854
all 855
imp 856 89
imp 313 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 272 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 330 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 278
imp 913 89
all 914
imp 915 89
+ 283 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 271 924
imp 256 925
all 926
all 927
imp 928 314
imp 929 89
imp 930 89
imp 251 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 252
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 330
s 948
+ 949 1
s 298
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 251 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 252
s 988
+ 989 1
= 990 278
imp 991 89
all 992
imp 993 89
+ 283 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 271 1002
imp 395 1003
all 1004
all 1005
= 297 238
imp 1007 89
all 1008
imp 1009 89
+ 243 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 251 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 297 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 251 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 278
imp 1066 89
all 1067
imp 1068 89
+ 283 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 271 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 297 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 251 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 251 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 252
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 292
all 1156
all 1157
* 330 112
s 1159
+ 1160 1
+ 252 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 251 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 325 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 292
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 251 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 292
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 251 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 330
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 217 330
imp 1272 89
all 1273
imp 1274 89
+ 330 1
= 1276 51
imp 1277 89
all 1278
imp 1279 89
= 17 0
imp 1280 1281
= 128 51
imp 1283 89
all 1284
imp 1285 89
imp 1286 1281
= 217 127
imp 1288 89
all 1289
imp 1290 89
= 6 127
v n11
* 5 1293
s 1294
+ 1295 1
= 1296 278
imp 1297 89
all 1298
imp 1299 89
+ 283 1294
= 127 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 271 1308
imp 256 1309
all 1310
all 1311
imp 1312 314
imp 1313 89
imp 1314 89
imp 251 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 7 252
imp 1324 89
all 1325
imp 1326 89
+ 252 1
= 1328 910
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1323 1336
imp 1337 89
imp 1338 89
imp 1292 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1291 1347
imp 1275 1348
imp 1349 89
imp 1287 1350
imp 1351 89
imp 1352 89
imp 1282 1353
imp 1354 89
imp 325 807
imp 117 1356
imp 1355 1357
imp 1275 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 256 1078
all 1365
all 1366
imp 1367 314
imp 1368 89
imp 1369 89
imp 251 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 25 17
imp 1379 89
all 1380
imp 1381 89
= 5 0
imp 1286 1383
imp 229 1383
= 6 112
v n10
* 5 1387
s 1388
+ 1389 1
= 1390 278
imp 1391 89
all 1392
imp 1393 89
+ 283 1388
= 127 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 271 1402
imp 256 1403
all 1404
all 1405
imp 1406 314
imp 1407 89
imp 1408 89
imp 251 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 7 330
imp 1418 89
all 1419
imp 1420 89
= 1276 988
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1421 1426
imp 1427 89
imp 1428 89
imp 1417 1429
imp 1430 89
imp 1431 89
imp 1386 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 221 1440
imp 1291 1441
imp 1442 89
imp 1385 1443
imp 1444 89
imp 1445 89
imp 1384 1446
imp 1447 89
= 113 112
imp 1449 89
all 1450
imp 1451 89
imp 1245 807
imp 1452 1453
imp 1355 1454
imp 1275 1455
= 217 252
imp 1457 89
all 1458
imp 1459 89
= 1328 51
imp 1461 89
all 1462
imp 1463 89
= 112 0
imp 1464 1465
imp 1280 1465
= 6 330
v n12
* 5 1469
s 1470
+ 1471 1
= 1472 278
imp 1473 89
all 1474
imp 1475 89
+ 283 1470
= 127 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 271 1484
imp 256 1485
all 1486
all 1487
imp 1488 314
imp 1489 89
imp 1490 89
imp 251 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
= 7 696
imp 1500 89
all 1501
imp 1502 89
+ 696 1
= 1504 1063
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 1511 89
imp 1499 1512
imp 1513 89
imp 1514 89
imp 1468 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1275 1523
imp 1460 1524
imp 1525 89
imp 1467 1526
imp 1527 89
imp 1528 89
imp 1466 1529
imp 1530 89
= 128 17
imp 1532 89
all 1533
imp 1534 89
= 1276 5
imp 1536 89
all 1537
imp 1538 89
imp 1417 1539
imp 1535 1540
imp 1531 1541
imp 1460 1542
all 1543
= 217 696
imp 1545 89
all 1546
imp 1547 89
= 1504 51
imp 1549 89
all 1550
imp 1551 89
imp 1552 1281
imp 1464 1281
v n13
* 5 1555
s 1556
+ 1557 1
= 1558 278
imp 1559 89
all 1560
imp 1561 89
+ 283 1556
= 127 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 271 1570
imp 256 1571
all 1572
all 1573
imp 1574 314
imp 1575 89
imp 1576 89
imp 251 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 7 843
imp 1586 89
all 1587
imp 1588 89
+ 843 1
= 1590 273
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1585 1598
imp 1599 89
imp 1600 89
imp 1292 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1460 1609
imp 1548 1610
imp 1611 89
imp 1554 1612
imp 1613 89
imp 1614 89
imp 1553 1615
imp 1616 89
= 1328 5
imp 1618 89
all 1619
imp 1620 89
imp 1323 1621
imp 117 1622
imp 1617 1623
imp 1548 1624
all 1625
all 1626
= 217 843
imp 1628 89
all 1629
imp 1630 89
= 1590 51
imp 1632 89
all 1633
imp 1634 89
imp 1635 1281
v n14
* 5 1637
s 1638
+ 1639 1
= 1640 278
imp 1641 89
all 1642
imp 1643 89
+ 283 1638
= 127 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 271 1652
imp 256 1653
all 1654
all 1655
imp 1656 314
imp 1657 89
imp 1658 89
imp 251 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 1328 1388
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1327 1672
imp 1673 89
imp 1674 89
imp 1667 1675
imp 1676 89
imp 1677 89
imp 1292 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1291 1686
imp 1631 1687
imp 1688 89
imp 1287 1689
imp 1690 89
imp 1691 89
imp 1636 1692
imp 1693 89
imp 1499 807
imp 117 1695
imp 1694 1696
imp 1631 1697
all 1698
all 1699
all 1700
hyp
spec 1363 112 1702
spec 1701 17 1703
spec 1627 5 1704
spec 1544 5 1705
spec 1456 1 1706
mp 1291 1707 1702
mp 1448 1708 1702
spec 92 5 1702
mp 1382 1709 1710
mp 1378 1711 1702
intro 1712
intro 1713
gen 1714
gen 1715
gen 1716
intro 1717
gen 1718
intro 1719
imp 1286 89
imp 1464 191
imp 1280 191
imp 236 1515
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1275 1731
imp 1460 1732
imp 1733 89
imp 1723 1734
imp 1735 89
imp 1736 89
imp 1722 1737
imp 1738 89
imp 1739 1731
imp 1275 1740
imp 1460 1741
imp 1552 191
= 128 273
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 329 1748
imp 1749 89
imp 1750 89
imp 1585 1751
imp 1752 89
imp 1753 89
imp 236 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 225 1762
imp 1548 1763
imp 1764 89
imp 235 1765
imp 1766 89
imp 1767 89
imp 1743 1768
imp 1769 89
imp 1770 1762
imp 225 1771
imp 1548 1772
all 1773
spec 363 127 1702
spec 1774 112 1775
spec 1742 17 1776
mp 1275 1777 1702
imp 1539 89
imp 1779 1421
spec 370 112 1702
spec 1780 51 1781
mp 1721 1782 1702
mp 1291 1778 1783
mp 1355 1784 1702
= 1276 17
imp 1786 89
all 1787
imp 1788 89
= 1328 112
imp 1790 89
all 1791
imp 1792 89
+ 910 1
= 1794 112
imp 1795 89
all 1796
imp 1797 89
* 17 843
= 1504 1799
imp 1800 89
all 1801
imp 1802 89
+ 1799 1
= 1804 5
imp 1805 89
all 1806
imp 1807 89
= 1504 5
imp 1809 89
all 1810
imp 1811 89
imp 1808 1812
imp 1803 1813
= 1590 17
imp 1815 89
all 1816
imp 1817 89
= 1590 5
imp 1819 89
all 1820
imp 1821 89
imp 108 1822
imp 1818 1823
all 1824
* 1 252
spec 125 330 1702
spec 1825 1826 1827
spec 1814 17 1828
mp 1332 1829 1702
imp 1201 1309
all 1831
all 1832
+ 736 1
= 1834 1206
imp 1835 89
all 1836
imp 1837 89
+ 1211 330
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 1846 89
imp 1833 1847
imp 1848 89
imp 1849 89
imp 251 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 944 1309
all 1859
all 1860
* 112 272
s 1862
+ 1863 1
= 1864 953
imp 1865 89
all 1866
imp 1867 89
+ 958 1862
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 89
imp 1861 1877
imp 1878 89
imp 1879 89
imp 251 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 169 127
imp 1889 89
all 1890
imp 1891 89
= 372 696
imp 1893 89
all 1894
imp 1895 89
= 372 843
imp 1897 89
all 1898
imp 1899 89
= 297 330
imp 1901 89
all 1902
imp 1903 89
s 696
= 169 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 1485
all 1910
all 1911
* 127 1387
s 1913
+ 1914 1
s 736
* 1916 5
s 1917
= 1915 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 1913
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1912 1932
imp 1933 89
imp 1934 89
imp 251 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 169 272
imp 1944 89
all 1945
imp 1946 89
imp 1947 1485
all 1948
all 1949
* 1905 5
s 1951
= 297 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 112
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1950 1966
imp 1967 89
imp 1968 89
imp 251 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 1808
imp 1943 1978
imp 1904 1979
imp 1900 1980
= 372 272
imp 1982 89
all 1983
imp 1984 89
= 735 252
imp 1986 89
all 1987
imp 1988 89
s 843
= 169 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 1571
all 1995
all 1996
s 940
* 1998 5
s 1999
= 735 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 127
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1997 2014
imp 2015 89
imp 2016 89
imp 251 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 169 1387
imp 2026 89
all 2027
imp 2028 89
imp 2029 1571
all 2030
all 2031
* 1990 5
s 2033
= 297 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 112
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 89
imp 2032 2048
imp 2049 89
imp 2050 89
imp 251 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 108
imp 2025 2060
imp 1989 2061
imp 1985 2062
all 2063
= 372 1387
imp 2065 89
all 2066
imp 2067 89
= 1834 112
imp 2069 89
all 2070
imp 2071 89
s 272
= 169 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 1653
all 2078
all 2079
s 1905
* 2081 5
s 2082
= 735 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 127
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
imp 2080 2097
imp 2098 89
imp 2099 89
imp 251 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1062 1653
all 2109
all 2110
imp 2111 1097
imp 2112 89
imp 2113 89
imp 251 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 108
imp 2108 2123
imp 2072 2124
imp 2068 2125
all 2126
all 2127
= 372 1293
imp 2129 89
all 2130
imp 2131 89
v n15
* 5 2133
s 2134
+ 2135 1
= 2136 278
imp 2137 89
all 2138
imp 2139 89
+ 283 2134
= 127 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
imp 271 2148
imp 1201 2149
all 2150
all 2151
imp 2152 1220
imp 2153 89
imp 2154 89
imp 251 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 1062 2149
all 2164
all 2165
imp 2166 1097
imp 2167 89
imp 2168 89
imp 251 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 108
imp 2163 2178
imp 132 2179
imp 2132 2180
all 2181
all 2182
all 2183
spec 1270 252 1702
spec 2184 6 2185
spec 2128 112 2186
spec 2064 1826 2187
spec 1981 17 2188
= 372 216
imp 2190 89
all 2191
imp 2192 89
= 217 5
imp 2194 89
all 2195
imp 2196 89
imp 2197 376
imp 2193 2198
imp 108 376
imp 435 2200
all 2201
spec 125 51 1702
spec 2202 216 2203
spec 2199 252 2204
spec 102 51 1702
mp 2193 2205 2206
mp 1548 2207 1702
mp 1896 2189 2208
= 8 330
imp 2210 89
all 2211
imp 2212 89
= 1 168
refl 6
law 2215
subst 2214 6 127 1702 2216
subst 2213 127 6 2217 1702
mp 1892 2209 2218
imp 1062 1485
all 2220
all 2221
imp 2222 1097
imp 2223 89
imp 2224 89
imp 251 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
* 112 1387
s 2234
+ 2235 1
= 2236 1918
imp 2237 89
all 2238
imp 2239 89
+ 1923 2234
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 1912 2249
imp 2250 89
imp 2251 89
imp 251 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2233 2260
imp 944 1571
all 2262
all 2263
* 112 1293
s 2265
+ 2266 1
= 2267 953
imp 2268 89
all 2269
imp 2270 89
+ 958 2265
= 17 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2271 2277
imp 2278 89
imp 2279 89
imp 2264 2280
imp 2281 89
imp 2282 89
imp 251 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 1585 2291
all 2292
spec 981 252 1702
spec 2293 5 2294
spec 2261 1 2295
mp 1323 2296 1702
mp 1888 2219 2297
mp 1858 2298 1702
mp 1798 1830 2299
intro 2300
mp 1332 1702 1702
intro 2302
intro 2303
mp 1334 1702 2304
intro 2305
dne 2306
mp 1332 2301 2307
intro 2308
mp 1327 1702 1702
intro 2310
intro 2311
mp 1334 1702 2312
intro 2313
dne 2314
mp 1327 2309 2315
intro 2316
mp 1335 1702 1702
intro 2318
intro 2319
mp 1337 1702 2320
intro 2321
dne 2322
mp 1335 2317 2323
intro 2324
mp 1323 1702 1702
intro 2326
intro 2327
mp 1337 1702 2328
intro 2329
dne 2330
mp 1323 2325 2331
intro 2332
mp 1338 1702 1702
intro 2334
intro 2335
mp 1340 1702 2336
intro 2337
dne 2338
mp 1338 2333 2339
intro 2340
mp 1292 1702 1702
intro 2342
intro 2343
mp 1340 1702 2344
intro 2345
dne 2346
mp 1292 2341 2347
intro 2348
mp 1341 2349 1702
mp 1793 1702 2350
intro 2351
gen 2352
mp 1343 1702 2353
intro 2354
dne 2355
mp 1789 1702 2356
intro 2357
gen 2358
mp 1346 1785 2359
intro 2360
dne 2361
mp 807 1702 2362
intro 2363
imp 376 1539
imp 1280 2365
= 1328 17
imp 2367 89
all 2368
imp 2369 89
imp 108 1621
imp 2370 2371
all 2372
spec 125 112 1702
spec 2373 51 2374
spec 2366 1 2375
mp 1286 2376 1702
imp 1062 1403
all 2378
all 2379
imp 2380 1097
imp 2381 89
imp 2382 89
imp 251 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 376
imp 1323 376
all 2393
spec 1257 127 1702
spec 2199 127 2204
mp 2193 2396 2206
mp 1275 2397 1702
mp 1262 2395 2398
spec 2394 5 2399
spec 2392 1 2400
mp 325 2401 1702
mp 376 2377 2402
mp 807 1702 2403
intro 2404
mp 1721 2364 2405
intro 2406
dne 2407
intro 2408
intro 2409
intro 2410
intro 2411
gen 2412
gen 2413
gen 2414
gen 2415
gen 2416
mp 1364 1720 2417
intro 2418
= 444 5
imp 2420 89
all 2421
imp 2422 89
imp 192 121
imp 2423 2424
spec 390 5 1702
spec 2425 1 2426
= 1276 127
imp 2428 89
all 2429
imp 2430 89
imp 1947 1403
all 2432
all 2433
= 1834 1952
imp 2435 89
all 2436
imp 2437 89
+ 1957 330
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 2434 2447
imp 2448 89
imp 2449 89
imp 251 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 1201 1403
all 2459
all 2460
= 297 1206
imp 2462 89
all 2463
imp 2464 89
+ 1211 112
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 2461 2474
imp 2475 89
imp 2476 89
imp 251 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 2423
imp 2458 2486
imp 2431 2487
= 1328 330
imp 2489 89
all 2490
imp 2491 89
imp 2029 1309
all 2493
all 2494
= 735 2034
imp 2496 89
all 2497
imp 2498 89
+ 2039 127
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 2507 89
imp 2495 2508
imp 2509 89
imp 2510 89
imp 251 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 1947 1309
all 2520
all 2521
imp 2522 1966
imp 2523 89
imp 2524 89
imp 251 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 387
imp 2519 2534
imp 2492 2535
all 2536
= 1504 112
imp 2538 89
all 2539
imp 2540 89
= 169 1293
imp 2542 89
all 2543
imp 2544 89
imp 2545 1485
all 2546
all 2547
* 2073 5
s 2549
= 735 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 127
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
imp 2563 89
imp 2548 2564
imp 2565 89
imp 2566 89
imp 251 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2233 387
imp 2575 2576
imp 2541 2577
all 2578
all 2579
imp 1201 1571
all 2581
all 2582
imp 2583 1220
imp 2584 89
imp 2585 89
imp 251 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 1062 1571
all 2595
all 2596
imp 2597 1097
imp 2598 89
imp 2599 89
imp 251 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 387
imp 2594 2609
imp 132 2610
all 2611
all 2612
all 2613
spec 1252 127 1702
spec 2614 112 2615
spec 2580 17 2616
spec 2537 5 2617
spec 2488 1 2618
mp 132 2619 1702
mp 1231 2620 1702
mp 1245 2621 1702
mp 387 2427 2622
= 0 1
imp 2624 89
imp 376 2625
spec 189 0 1702
spec 2626 1 2627
imp 2485 376
mp 1262 2395 1702
spec 2394 17 2630
spec 2629 1 2631
mp 1245 2632 1702
mp 376 2628 2633
= 1 5
refl 1
law 2636
subst 2635 1 0 1702 2637
mp 2624 2634 2638
intro 2639
mp 192 2623 2640
intro 2641
intro 2642
intro 2643
intro 2644
gen 2645
gen 2646
gen 2647
gen 2648
gen 2649
mp 1271 2419 2650
intro 2651
imp 1058 376
all 2653
imp 1255 2654
all 2655
imp 1030 376
all 2657
ind 1255
imp 395 925
all 2660
all 2661
imp 2662 1019
imp 2663 89
imp 2664 89
imp 251 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 1031
spec 1033 5 1702
spec 2674 1 2675
mp 1030 2676 1702
subst 2635 1 51 2677 2637
spec 92 51 1702
subst 376 51 1 2678 2679
intro 2680
gen 2681
mp 2658 2659 2682
imp 1909 1078
all 2684
all 2685
= 297 1918
imp 2687 89
all 2688
imp 2689 89
+ 1923 112
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2690 2696
imp 2697 89
imp 2698 89
imp 2686 2699
imp 2700 89
imp 2701 89
imp 251 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 1204 2474
imp 2711 89
imp 2712 89
imp 251 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
* 1 127
= 5 2722
imp 2723 89
imp 2721 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2710 2729
imp 944 292
all 2731
all 2732
imp 2733 1047
imp 2734 89
imp 2735 89
imp 251 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
* 1 330
= 5 2745
imp 2746 89
imp 2391 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2744 2752
all 2753
spec 1119 17 1702
spec 2754 5 2755
spec 2730 1 2756
mp 1058 2757 1702
= 1 17
mp 1110 1702 1702
intro 2760
intro 2761
mp 1112 1702 2762
intro 2763
dne 2764
refl 5
law 2766
subst 2759 5 1109 2765 2767
spec 442 1 1702
spec 441 112 2769
imp 2721 376
spec 2771 1 1702
mp 1108 1702 1702
intro 2773
intro 2774
mp 1112 1702 2775
intro 2776
dne 2777
mp 1108 2772 2778
mp 376 2770 2779
mp 542 2780 1702
subst 376 1109 5 2768 2781
mp 435 1702 2782
intro 2783
gen 2784
mp 1115 2758 2785
intro 2786
dne 2787
intro 2788
gen 2789
intro 2790
gen 2791
mp 2656 2683 2792
intro 2793
gen 2794
mp 1258 2652 2795
intro 2796
imp 1323 89
all 2798
imp 1499 89
all 2800
imp 2801 89
spec 986 330 1702
spec 2802 1 2803
* 127 1
= 2805 112
imp 2806 89
all 2807
imp 2808 89
* 330 1
= 2810 5
imp 2811 89
all 2812
imp 2813 89
imp 2522 2447
imp 2815 89
imp 2816 89
imp 251 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
* 252 112
s 2826
+ 2827 1
= 2828 1952
imp 2829 89
all 2830
imp 2831 89
+ 1957 2826
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 89
imp 2522 2841
imp 2842 89
imp 2843 89
imp 251 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2029 1485
all 2853
all 2854
* 696 127
s 2856
+ 2857 1
= 2858 2034
imp 2859 89
all 2860
imp 2861 89
+ 2039 2856
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2855 2871
imp 2872 89
imp 2873 89
imp 251 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2855 2048
imp 2883 89
imp 2884 89
imp 251 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
* 127 5
= 2894 1
imp 2893 2895
imp 2882 2896
imp 2545 1571
all 2898
all 2899
imp 2900 2564
imp 2901 89
imp 2902 89
imp 251 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
= 297 2550
imp 2912 89
all 2913
imp 2914 89
+ 2555 112
= 17 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2915 2921
imp 2922 89
imp 2923 89
imp 2900 2924
imp 2925 89
imp 2926 89
imp 251 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 104
imp 2911 2936
all 2937
imp 2111 1133
imp 2939 89
imp 2940 89
imp 251 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2122 104
imp 2949 2950
all 2951
all 2952
spec 1149 252 1702
spec 2953 127 2954
spec 2938 444 2955
spec 2897 17 2956
imp 689 1485
all 2958
all 2959
* 296 5
s 2961
= 2858 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 2856
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 89
imp 2960 2976
imp 2977 89
imp 2978 89
imp 251 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 1293 696
= 169 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 1485
all 2993
all 2994
* 696 112
s 2996
+ 2997 1
+ 272 330
s 2999
* 3000 5
s 3001
= 2998 3002
imp 3003 89
all 3004
imp 3005 89
* 1 3002
+ 3007 2996
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
imp 3015 89
imp 2995 3016
imp 3017 89
imp 3018 89
imp 251 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 2233 3027
+ 1469 252
= 169 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 1571
all 3034
all 3035
* 843 112
s 3037
+ 3038 1
+ 1387 127
s 3040
* 3041 5
s 3042
= 3039 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 3037
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 3056 89
imp 3036 3057
imp 3058 89
imp 3059 89
imp 251 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 1585 3068
all 3069
+ 940 1
= 3071 2034
imp 3072 89
all 3073
imp 3074 89
+ 2039 252
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
imp 3083 89
imp 2495 3084
imp 3085 89
imp 3086 89
imp 251 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 2548 2924
imp 3096 89
imp 3097 89
imp 251 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
+ 1555 252
= 169 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 1653
all 3112
all 3113
+ 1293 127
s 3115
* 3116 5
s 3117
= 1161 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 1159
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3114 3132
imp 3133 89
imp 3134 89
imp 251 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 1667 3143
all 3144
all 3145
imp 3106 3146
imp 256 2149
all 3148
all 3149
imp 3150 314
imp 3151 89
imp 3152 89
imp 251 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 1155 2149
all 3162
all 3163
imp 3164 1179
imp 3165 89
imp 3166 89
imp 251 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3161 3175
all 3176
all 3177
imp 1585 3178
all 3179
spec 1196 252 1702
spec 3180 330 3181
spec 3147 112 3182
mp 3095 3183 1702
spec 3070 5 3184
spec 3028 1 3185
mp 1323 3186 1702
subst 2987 653 127 1702 3187
mp 2852 2957 3188
mp 2825 3189 1702
= 444 444
= 2805 2894
imp 3192 89
spec 3193 1 1702
refl 444
law 3195
mp 3191 3194 3196
intro 3197
subst 2814 444 17 3190 3198
mp 2809 1702 3199
intro 3200
gen 3201
mp 2799 2804 3202
intro 3203
dne 3204
mp 448 1702 3205
intro 3206
gen 3207
mp 131 1702 3208
intro 3209
dne 3210
intro 3211
intro 3212
intro 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1253 2797 3219
intro 3220
+ 843 940
= 169 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 292
all 3227
all 3228
+ 252 298
s 3230
* 3231 5
s 3232
= 1161 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 1159
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3229 3247
imp 3248 89
imp 3249 89
imp 251 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 2744 3258
all 3259
imp 1192 3260
all 3261
imp 395 1078
all 3263
all 3264
imp 3265 1019
imp 3266 89
imp 3267 89
imp 251 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
+ 696 0
= 169 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 1078
all 3282
all 3283
* 127 112
s 3285
+ 3286 1
+ 330 0
s 3288
* 3289 5
s 3290
= 3287 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 3285
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 89
imp 3284 3305
imp 3306 89
imp 3307 89
imp 251 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3276 3316
all 3317
ind 1192
+ 843 0
= 169 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 292
all 3325
all 3326
+ 252 0
s 3328
* 3329 5
s 3330
= 297 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 112
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3327 3345
imp 3346 89
imp 3347 89
imp 251 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 1 69
= 70 17
imp 395 292
all 3359
all 3360
imp 3361 1019
imp 3362 89
imp 3363 89
imp 251 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 1031
spec 1033 112 1702
spec 3373 1 3374
mp 3276 3375 1702
subst 2635 1 51 3376 2637
spec 53 5 1702
subst 3358 51 1 3377 3378
refl 59
law 3380
subst 3357 59 5 3379 3381
imp 689 292
all 3383
all 3384
= 1834 2962
imp 3386 89
all 3387
imp 3388 89
+ 2967 330
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3389 3395
imp 3396 89
imp 3397 89
imp 3385 3398
imp 3399 89
imp 3400 89
imp 251 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
+ 17 0
+ 112 0
= 1 3411
add0 17
law 3413
refl 3410
law 3415
subst 3412 3410 17 3414 3416
subst 3409 17 3410 3417 1702
subst 3356 5 59 3382 3418
intro 3419
gen 3420
mp 3318 3319 3421
imp 1909 1403
all 3423
all 3424
imp 3425 2699
imp 3426 89
imp 3427 89
imp 251 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 1833 2474
imp 3437 89
imp 3438 89
imp 251 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 5 1826
imp 3448 89
imp 3447 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3436 3454
imp 1861 1047
imp 3456 89
imp 3457 89
imp 251 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
* 1 696
= 5 3467
imp 3468 89
imp 2233 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3466 3474
all 3475
spec 1119 127 1702
spec 3476 5 3477
spec 3455 1 3478
mp 2744 3479 1702
+ 272 1905
= 169 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 1403
all 3486
all 3487
* 252 127
s 3489
+ 3490 1
+ 696 736
s 3492
* 3493 5
s 3494
= 3491 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 3489
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
imp 3488 3509
imp 3510 89
imp 3511 89
imp 251 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
+ 1387 1990
= 169 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 1309
all 3526
all 3527
s 3222
* 3529 5
s 3530
= 297 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 112
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 89
imp 3528 3545
imp 3546 89
imp 3547 89
imp 251 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 444 330
* 2894 252
= 3558 1
* 112 2745
* 127 988
= 3561 2805
subst 2759 5 2745 1702 2767
refl 3560
law 3564
subst 3562 2745 5 3563 3565
* 1 948
= 1 3561
= 3561 1
* 1109 330
* 5 127
* 3571 1
* 5 2805
= 3572 3573
spec 86 1 1702
spec 85 112 3575
spec 3574 330 3576
= 3558 1826
= 2805 2722
spec 66 112 1702
spec 3579 1 3580
refl 3557
law 3582
subst 3578 444 1109 3581 3583
= 1 3558
* 2894 1
* 127 59
= 3586 3587
* 330 5
* 3589 1
* 330 59
= 3590 3591
all 3592
spec 86 112 1702
spec 3593 1 3594
spec 3588 330 3595
subst 3585 3557 3560 3596 3583
subst 3569 3557 3570 3584 3597
subst 3569 3570 3567 3577 3598
subst 3568 3560 3567 3599 3565
subst 3559 3570 3567 3577 3584
subst 3559 3567 3560 3600 3601
subst 3559 3560 148 3566 3602
imp 689 1309
all 3604
all 3605
* 2856 272
s 3607
+ 3608 1
= 3609 2962
imp 3610 89
all 3611
imp 3612 89
+ 2967 3607
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 3606 3622
imp 3623 89
imp 3624 89
imp 251 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
s 133
+ 127 168
+ 330 112
s 3636
= 3637 1
+ 17 127
+ 51 3639
+ 330 296
= 1 3641
= 3641 1
+ 51 17
+ 127 3644
+ 51 112
+ 330 3646
= 3647 1
+ 51 133
+ 51 3636
= 3650 372
+ 1 330
= 1276 3652
spec 15 127 1702
spec 3653 17 3654
refl 3649
law 3656
subst 3651 133 3639 3655 3657
+ 330 372
+ 51 1276
= 3659 3660
+ 252 8
+ 5 1328
= 3662 3663
all 3664
spec 34 127 1702
spec 3665 51 3666
spec 3661 17 3667
subst 3648 3649 3640 3658 3668
= 3641 1276
= 296 1
+ 17 51
+ 1 112
= 113 3673
spec 15 17 1702
spec 3674 51 3675
+ 112 51
= 1 3677
= 3677 1
s 3410
s 3411
= 3681 193
refl 3680
law 3683
subst 3682 3410 17 3414 3684
addS 17 0
law 3686
subst 3679 3680 168 3685 3687
refl 3672
law 3689
subst 3678 3672 168 3688 3690
subst 3671 3672 3644 3676 3691
refl 3635
law 3693
subst 3670 168 3644 3692 3694
subst 3643 3645 3640 3669 3695
subst 3642 3635 3640 3696 3694
+ 3639 51
+ 112 330
+ 3699 51
= 3700 1
+ 51 127
+ 17 3702
+ 112 372
+ 51 113
= 3704 3705
+ 127 8
+ 5 128
= 3707 3708
all 3709
spec 34 17 1702
spec 3710 51 3711
spec 3706 127 3712
+ 127 51
+ 17 3714
+ 330 51
+ 112 3716
= 3717 113
spec 3653 51 3654
refl 3715
law 3720
subst 3718 3714 3702 3719 3721
+ 3699 1
+ 112 1276
= 3723 3724
+ 127 5
+ 3726 1
= 3727 3707
all 3728
spec 23 17 1702
spec 3729 127 3730
spec 3725 51 3731
subst 3701 3715 3703 3722 3732
subst 3701 3703 3640 3713 3733
s 3639
= 1 3700
+ 3639 0
s 3737
+ 3699 0
s 3739
= 3740 193
add0 3639
law 3742
refl 3738
law 3744
subst 3741 3737 3639 3743 3745
addS 3639 0
law 3747
subst 3701 3738 3735 3746 3748
refl 3698
law 3750
subst 3736 3698 3735 3749 3751
= 3637 193
refl 3634
law 3754
subst 3753 133 3639 3655 3755
subst 3638 3735 3698 3752 3756
subst 3638 3698 3640 3734 3757
subst 3638 3640 3635 3697 3758
+ 272 696
= 169 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 1403
all 3765
all 3766
+ 696 330
s 3768
* 3769 5
s 3770
= 2828 3771
imp 3772 89
all 3773
imp 3774 89
* 1 3771
+ 3776 2826
= 17 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3775 3782
imp 3783 89
imp 3784 89
imp 3767 3785
imp 3786 89
imp 3787 89
imp 251 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 1387 843
= 169 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 1309
all 3802
all 3803
s 1151
* 3805 5
s 3806
= 297 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 112
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3820 89
imp 3804 3821
imp 3822 89
imp 3823 89
imp 251 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
s 3797
= 169 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 1309
all 3838
all 3839
s 3805
* 3841 5
s 3842
= 1864 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 1862
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3856 89
imp 3840 3857
imp 3858 89
imp 3859 89
imp 251 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3832 3868
imp 944 1485
all 3870
all 3871
= 2236 953
imp 3873 89
all 3874
imp 3875 89
+ 958 2234
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 3872 3885
imp 3886 89
imp 3887 89
imp 251 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 1499 3896
all 3897
spec 981 330 1702
spec 3898 133 3899
spec 3869 444 3900
= 2998 3807
imp 3902 89
all 3903
imp 3904 89
+ 3812 2996
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 3804 3914
imp 3915 89
imp 3916 89
imp 251 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3447 3925
spec 3926 1 1702
mp 2391 3927 1702
mp 3796 3901 3928
subst 3633 3634 3635 3759 3929
subst 3556 3557 148 3603 3930
intro 3931
mp 2746 1702 1702
intro 3933
intro 3934
mp 2748 1702 3935
intro 3936
dne 3937
mp 2746 3932 3938
intro 3939
mp 2391 1702 1702
intro 3941
intro 3942
mp 2748 1702 3943
intro 3944
dne 3945
mp 2391 3940 3946
intro 3947
mp 2749 3948 1702
mp 3520 1702 3949
intro 3950
gen 3951
mp 2751 3480 3952
intro 3953
dne 3954
intro 3955
gen 3956
intro 3957
gen 3958
mp 3262 3422 3959
intro 3960
gen 3961
gen 3962
gen 3963
mp 1197 3221 3964
intro 3965
= 735 1918
imp 3967 89
all 3968
imp 3969 89
+ 1923 127
= 17 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 3978 89
imp 2686 3979
imp 3980 89
imp 3981 89
imp 251 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 2710 104
imp 3990 3991
all 3992
all 3993
imp 1148 3994
all 3995
= 735 238
imp 3997 89
all 3998
imp 3999 89
+ 243 127
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 4008 89
imp 2662 4009
imp 4010 89
imp 4011 89
imp 251 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 2673 104
imp 4020 4021
all 4022
all 4023
ind 1148
= 17 1
imp 3276 1031
spec 1033 17 1702
spec 4027 1 4028
mp 2673 4029 1702
subst 2635 1 51 4030 2637
spec 4027 5 4028
mp 4020 4032 1702
subst 4026 51 1 4031 4033
intro 4034
intro 4035
gen 4036
gen 4037
mp 4024 4025 4038
= 17 2722
imp 4040 89
imp 2721 4041
imp 4042 89
imp 4043 89
all 4044
imp 1994 292
all 4046
all 4047
= 297 2000
imp 4049 89
all 4050
imp 4051 89
+ 2005 112
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 4048 4061
imp 4062 89
imp 4063 89
imp 251 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 2434 1966
imp 4073 89
imp 4074 89
imp 251 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 2747
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4072 4088
imp 944 1403
all 4090
all 4091
imp 4092 1047
imp 4093 89
imp 4094 89
imp 251 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 1062 1309
all 4104
all 4105
imp 4106 1097
imp 4107 89
imp 4108 89
imp 251 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 3449
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4103 4122
all 4123
spec 1119 112 1702
spec 4124 17 4125
spec 4089 5 4126
mp 3990 4127 1702
= 17 2745
imp 4129 89
imp 4083 4130
imp 4131 89
imp 4132 89
all 4133
imp 4048 2014
imp 4135 89
imp 4136 89
imp 251 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 2077 1403
all 4146
all 4147
= 297 2083
imp 4149 89
all 4150
imp 4151 89
+ 2088 112
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 89
imp 4148 4161
imp 4162 89
imp 4163 89
imp 251 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 2495 2048
imp 4173 89
imp 4174 89
imp 251 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 3449
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4172 4188
spec 3476 112 3477
spec 4189 5 4190
mp 4145 4191 1702
= 112 17
= 127 1
* 17 252
= 4195 1
= 1 112
mp 4129 1702 1702
intro 4198
intro 4199
mp 4131 1702 4200
intro 4201
dne 4202
refl 17
law 4204
subst 4197 17 2745 4203 4205
= 4195 1826
= 735 1952
imp 4208 89
all 4209
imp 4210 89
+ 1957 127
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 2434 4220
imp 4221 89
imp 4222 89
imp 251 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 1834 2034
imp 4232 89
all 4233
imp 4234 89
+ 2039 330
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 2495 4244
imp 4245 89
imp 4246 89
imp 251 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4183 4026
imp 4255 4256
imp 3106 104
imp 2575 4258
all 4259
spec 4260 5 1702
spec 4257 1 4261
= 112 331
imp 4263 89
imp 4231 4264
mp 4231 1702 1702
intro 4266
intro 4267
mp 4265 1702 4268
intro 4269
dne 4270
mp 4231 4262 4271
mp 4083 1702 1702
intro 4273
intro 4274
mp 4131 1702 4275
intro 4276
dne 4277
mp 4083 4272 4278
refl 331
law 4280
subst 4207 5 1 4279 4281
subst 4196 2745 17 4206 4282
mp 4263 1702 1702
intro 4284
intro 4285
mp 4265 1702 4286
intro 4287
dne 4288
subst 4194 331 17 4283 4289
mp 4193 1702 4290
intro 4291
gen 4292
mp 4134 4192 4293
intro 4294
dne 4295
mp 37 1702 4296
intro 4297
gen 4298
mp 4045 4128 4299
intro 4300
dne 4301
intro 4302
intro 4303
gen 4304
gen 4305
intro 4306
gen 4307
mp 3996 4039 4308
gen 4309
mp 1150 3966 4310
intro 4311
imp 4045 89
= 112 2745
imp 4314 89
imp 4083 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 736 17
s 4321
= 7 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 5
= 112 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
all 4336
= 330 264
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 262 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
all 4347
spec 518 5 1702
spec 4348 1 4349
spec 516 112 4350
= 127 1826
imp 4352 89
imp 4183 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
spec 4356 1 1702
= 127 244
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 242 4364
imp 4365 89
= 252 264
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 262 4371
imp 4372 89
= 252 284
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 282 4378
imp 4379 89
imp 4373 4380
imp 1201 4381
all 4382
all 4383
= 169 1206
imp 4385 89
all 4386
imp 4387 89
+ 1211 17
= 127 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4396 89
imp 4384 4397
imp 4398 89
imp 4399 89
imp 4366 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
spec 4081 17 1702
* 51 17
s 4407
= 217 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 51
= 112 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
* 276 127
s 4422
= 1065 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 1063
= 330 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 899 4436
imp 1062 4437
all 4438
all 4439
imp 4440 4336
imp 4441 89
imp 4442 89
imp 4421 4443
imp 4444 89
spec 4403 5 1702
mp 4421 1702 1702
= 297 1990
imp 4448 89
all 4449
imp 4450 89
= 7 562
imp 4452 89
all 4453
imp 4454 89
* 1 562
+ 4456 5
= 252 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
s 296
* 4465 330
s 4466
= 275 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 273
= 252 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
imp 4464 4480
imp 4451 4481
* 276 252
s 4483
= 1390 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 1388
= 696 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
imp 705 4497
imp 2077 4498
all 4499
spec 4500 5 1702
spec 4482 1 4501
= 1504 1905
imp 4503 89
all 4504
imp 4505 89
= 297 843
imp 4507 89
all 4508
imp 4509 89
= 297 5
imp 4511 89
all 4512
imp 4513 89
imp 1822 4514
imp 4510 4515
= 735 17
imp 4517 89
all 4518
imp 4519 89
= 735 5
imp 4521 89
all 4522
imp 4523 89
imp 108 4524
imp 4520 4525
all 4526
spec 125 6 1702
spec 4527 252 4528
spec 4516 940 4529
mp 1062 4530 1702
spec 102 252 1702
mp 4506 4531 4532
mp 1909 4502 4533
mp 899 4534 1702
intro 4535
intro 4536
gen 4537
gen 4538
mp 4440 1702 4539
mp 4335 4540 1702
intro 4541
mp 4442 4447 4542
intro 4543
mp 4445 4446 4544
intro 4545
mp 4405 4406 4546
intro 4547
mp 4083 1702 4548
* 1916 17
s 4550
= 990 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 988
= 112 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
= 735 4551
imp 4565 89
all 4566
imp 4567 89
+ 4556 127
= 112 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
* 1998 112
s 4577
= 1834 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 330
= 127 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
= 7 4578
imp 4592 89
all 4593
imp 4594 89
+ 4583 5
= 127 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
imp 4603 4194
imp 4591 4604
* 2081 127
s 4606
= 169 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 17
= 330 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
= 7 4607
imp 4621 89
all 4622
imp 4623 89
+ 4612 5
= 330 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 104
imp 4620 4633
all 4634
= 169 562
imp 4636 89
all 4637
imp 4638 89
+ 4456 17
= 252 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4464 104
imp 4647 4648
all 4649
all 4650
= 696 640
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 638 4656
imp 4657 89
= 696 789
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 788 4663
imp 4664 89
imp 4665 104
imp 4658 4666
all 4667
all 4668
all 4669
spec 802 17 1702
spec 4670 5 4671
spec 4651 298 4672
spec 4635 112 4673
spec 4605 2745 4674
mp 4576 4675 1702
= 1834 736
imp 4677 89
all 4678
imp 4679 89
= 3071 940
imp 4681 89
all 4682
imp 4683 89
* 940 112
s 4685
= 7 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 5
= 127 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
= 912 4578
imp 4700 89
all 4701
imp 4702 89
+ 4583 910
= 127 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4703 4709
imp 4710 89
imp 4699 4711
imp 4684 4712
imp 1909 4437
all 4714
spec 4715 127 1702
spec 4713 1 4716
spec 92 298 1702
mp 4680 4717 4718
mp 4335 4719 1702
mp 4564 4676 4720
mp 4314 4549 4721
intro 4722
mp 4317 4359 4723
intro 4724
mp 4358 1702 4725
intro 4726
gen 4727
mp 4337 4351 4728
intro 4729
dne 4730
intro 4731
mp 1046 1702 1702
intro 4733
intro 4734
mp 1048 1702 4735
intro 4736
dne 4737
mp 1046 4732 4738
intro 4739
mp 947 1702 1702
intro 4741
intro 4742
mp 1048 1702 4743
intro 4744
dne 4745
mp 947 4740 4746
intro 4747
mp 1049 1702 1702
intro 4749
intro 4750
mp 1051 1702 4751
intro 4752
dne 4753
mp 1049 4748 4754
intro 4755
mp 251 1702 1702
intro 4757
intro 4758
mp 1051 1702 4759
intro 4760
dne 4761
mp 251 4756 4762
intro 4763
mp 1052 4764 1702
mp 4320 1702 4765
intro 4766
gen 4767
mp 1054 1702 4768
intro 4769
dne 4770
mp 4313 1702 4771
intro 4772
gen 4773
mp 1057 1702 4774
intro 4775
dne 4776
intro 4777
gen 4778
gen 4779
gen 4780
mp 1120 4312 4781
intro 4782
= 5 51
= 17 51
= 735 4408
imp 4786 89
all 4787
imp 4788 89
+ 4413 127
= 112 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
= 7 4408
imp 4798 89
all 4799
imp 4800 89
+ 4413 5
= 112 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
= 112 1
imp 4809 4810
imp 4797 4811
* 51 112
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 127 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 7 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 5
= 127 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 104
imp 4827 4840
all 4841
= 252 640
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 638 4847
imp 4848 89
= 252 789
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 788 4854
imp 4855 89
imp 4856 104
imp 4849 4857
all 4858
all 4859
all 4860
spec 802 5 1702
spec 4861 1 4862
spec 800 0 4863
spec 4842 17 4864
spec 4812 51 4865
mp 1018 4866 1702
mp 251 4867 1702
intro 4868
mp 1018 1702 1702
intro 4870
intro 4871
mp 1020 1702 4872
intro 4873
dne 4874
mp 1018 4869 4875
intro 4876
mp 1006 1702 1702
intro 4878
intro 4879
mp 1020 1702 4880
intro 4881
dne 4882
mp 1006 4877 4883
intro 4884
mp 1021 1702 1702
intro 4886
intro 4887
mp 1023 1702 4888
intro 4889
dne 4890
mp 1021 4885 4891
intro 4892
mp 1023 1702 4759
intro 4894
dne 4895
mp 251 4893 4896
intro 4897
mp 1024 4898 1702
mp 4785 1702 4899
intro 4900
gen 4901
mp 1026 1702 4902
intro 4903
dne 4904
mp 4784 1702 4905
intro 4906
gen 4907
mp 1029 1702 4908
intro 4909
dne 4910
intro 4911
gen 4912
gen 4913
mp 1034 4783 4914
intro 4915
imp 1058 89
all 4917
imp 4918 89
imp 985 4919
all 4920
imp 1030 89
all 4922
imp 4923 89
ind 985
spec 4922 51 1702
spec 425 1 1702
mp 425 4926 4927
intro 4928
mp 4924 4925 4929
imp 2710 89
all 4931
imp 4932 89
* 1 17
spec 4931 4934 1702
* 112 252
s 4936
+ 4937 1
= 4938 1918
imp 4939 89
all 4940
imp 4941 89
+ 1923 4936
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
imp 4950 89
imp 2686 4951
imp 4952 89
imp 4953 89
imp 251 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 1108 4962
* 112 696
s 4964
+ 4965 1
= 4966 953
imp 4967 89
all 4968
imp 4969 89
+ 958 4964
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 4978 89
imp 2733 4979
imp 4980 89
imp 4981 89
imp 251 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 325 4990
all 4991
spec 981 17 1702
spec 4992 5 4993
spec 4963 1 4994
mp 939 4995 1702
mp 978 4935 4996
intro 4997
mp 4933 1702 4998
intro 4999
gen 5000
mp 984 1702 5001
intro 5002
dne 5003
intro 5004
gen 5005
mp 4921 4930 5006
gen 5007
mp 987 4916 5008
intro 5009
* 127 252
s 5011
+ 5012 1
= 5013 1918
imp 5014 89
all 5015
imp 5016 89
+ 1923 5011
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 2686 5026
imp 5027 89
imp 5028 89
imp 251 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
* 330 696
s 5038
+ 5039 1
= 5040 2000
imp 5041 89
all 5042
imp 5043 89
+ 2005 5038
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 4048 5053
imp 5054 89
imp 5055 89
imp 251 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
= 7 559
imp 5065 89
all 5066
imp 5067 89
* 1 559
+ 5069 5
= 252 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5068 5075
imp 5076 89
imp 5077 271
imp 1994 5078
all 5079
all 5080
imp 5081 89
imp 5052 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 705 271
imp 2077 5090
all 5091
all 5092
imp 5093 89
imp 4160 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
* 17 127
= 272 845
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 842 5108
imp 5109 89
imp 5110 271
imp 256 5111
all 5112
all 5113
imp 5114 89
imp 313 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
all 5123
all 5124
spec 868 5 1702
spec 5125 1 5126
spec 866 296 5127
spec 5102 5103 5128
* 252 843
s 5130
+ 5131 1
= 5132 2083
imp 5133 89
all 5134
imp 5135 89
+ 2088 5130
= 17 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 89
imp 4148 5145
imp 5146 89
imp 5147 89
imp 251 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
s 1387
= 169 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 1309
all 5162
all 5163
* 696 272
s 5165
+ 5166 1
s 1990
* 5168 5
s 5169
= 5167 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 5165
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5164 5184
imp 5185 89
imp 5186 89
imp 251 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 112 244
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 242 5200
imp 5201 89
= 330 1395
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 1394 5207
imp 5208 89
imp 4344 5209
imp 2077 5210
all 5211
all 5212
= 112 5137
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5136 5218
imp 5219 89
imp 5220 89
imp 5213 5221
imp 5222 89
imp 5223 89
imp 5202 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
spec 5193 5 1702
spec 5227 1 1702
= 217 4814
imp 5232 89
all 5233
imp 5234 89
+ 4819 51
= 127 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
= 372 940
imp 5244 89
all 5245
imp 5246 89
= 372 1905
imp 5248 89
all 5249
imp 5250 89
* 51 127
s 5252
= 7 5253
imp 5254 89
all 5255
imp 5256 89
* 1 5253
+ 5258 5
= 330 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
imp 5266 4809
imp 5251 5267
spec 5080 0 1702
spec 5268 51 5269
spec 430 330 1702
mp 5247 5270 5271
mp 5243 5272 1702
mp 251 1702 5273
= 5 696
imp 5275 89
* 276 330
s 5277
= 275 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 273
= 252 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
+ 276 1
= 5292 1990
imp 5293 89
all 5294
imp 5295 89
+ 4465 1
= 5297 2073
imp 5298 89
all 5299
imp 5300 89
* 4465 252
s 5302
= 7 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 5
= 696 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
* 4465 127
s 5317
= 7 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 5
= 330 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5316 5331
imp 5301 5332
* 1 843
imp 852 5077
imp 5161 5335
all 5336
spec 5337 6 1702
spec 5333 5334 5338
= 5297 6
imp 5340 89
all 5341
imp 5342 89
imp 4514 5343
spec 175 6 1702
spec 5344 696 5345
mp 1201 5346 1702
mp 5296 5339 5347
= 297 272
imp 5349 89
all 5350
imp 5351 89
* 296 252
s 5353
= 7 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 5
= 696 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
= 1390 5303
imp 5368 89
all 5369
imp 5370 89
+ 5308 1388
= 696 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5367 5379
imp 5352 5380
* 276 696
s 5382
= 1296 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 1294
= 843 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
imp 852 5396
imp 2029 5397
all 5398
spec 5399 5 1702
spec 5381 1 5400
mp 1201 5401 1702
all 5337
s 1293
= 169 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 885
all 5409
all 5410
= 297 2073
imp 5412 89
all 5413
imp 5414 89
imp 796 5367
imp 5415 5416
imp 5411 5417
s 1469
= 169 5419
imp 5420 89
all 5421
imp 5422 89
* 168 272
s 5424
= 7 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 5
= 1387 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 852
imp 5423 5439
all 5440
all 5441
imp 5077 852
imp 5161 5443
imp 5442 5444
all 5445
* 168 1387
s 5447
= 7 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 5
= 1293 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
imp 5461 884
imp 689 5462
all 5463
all 5464
imp 705 884
imp 892 5466
imp 5465 5467
all 5468
all 5469
* 168 1293
s 5471
= 7 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 5
= 1469 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
= 1387 698
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 695 5490
imp 5491 89
imp 5485 5492
imp 689 5493
all 5494
all 5495
= 843 815
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 813 5501
imp 5502 89
imp 5503 5438
imp 892 5504
imp 5496 5505
all 5506
all 5507
all 5508
* 168 1469
s 5510
= 7 5511
imp 5512 89
all 5513
imp 5514 89
* 1 5511
+ 5516 5
= 1555 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5515 5522
imp 5523 89
imp 5524 705
imp 689 5525
all 5526
all 5527
imp 899 5461
imp 892 5529
imp 5528 5530
all 5531
all 5532
all 5533
all 5534
= 1637 877
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 875 5540
imp 5541 89
imp 5542 705
imp 689 5543
all 5544
all 5545
= 1469 698
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 695 5551
imp 5552 89
imp 899 5553
imp 892 5554
imp 5546 5555
all 5556
all 5557
all 5558
all 5559
all 5560
spec 908 330 1702
spec 5561 127 5562
spec 5535 112 5563
spec 5509 17 5564
spec 5470 1905 5565
spec 5446 5 5566
spec 5418 1 5567
mp 5403 5568 1702
mp 1994 5569 1702
mp 271 5570 1702
mp 5077 5402 5571
mp 5291 5348 5572
intro 5573
= 25 843
imp 5575 89
all 5576
imp 5577 89
imp 4026 89
imp 5579 4514
imp 121 5580
spec 210 5 1702
spec 5581 696 5582
= 297 6
imp 5584 89
all 5585
imp 5586 89
imp 5587 121
spec 458 5 1702
spec 5588 696 5589
mp 1994 5590 1702
mp 5578 5583 5591
mp 5276 5592 1702
mp 1201 5574 5593
mp 291 1702 5594
intro 5595
* 17 1387
s 5597
+ 5598 1
s 6
* 5600 127
s 5601
= 5599 5602
imp 5603 89
all 5604
imp 5605 89
* 1 5602
+ 5607 5597
= 330 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
subst 2759 5 696 1702 2767
s 2073
* 5617 127
s 5618
= 1390 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 1388
= 330 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
* 1990 112
s 5633
= 7 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 5
= 127 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
+ 1905 1
= 5648 5634
imp 5649 89
all 5650
imp 5651 89
+ 5639 696
= 127 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
+ 1990 1
* 2073 127
s 5662
= 5661 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 843
= 330 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
= 7 5663
imp 5677 89
all 5678
imp 5679 89
+ 5668 5
= 330 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
= 696 1
imp 5688 5689
imp 5676 5690
* 5157 330
s 5692
= 169 5693
imp 5694 89
all 5695
imp 5696 89
* 1 5693
+ 5698 17
= 252 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
= 7 5693
imp 5707 89
all 5708
imp 5709 89
+ 5698 5
= 252 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
imp 5718 104
imp 5706 5719
all 5720
= 169 5354
imp 5722 89
all 5723
imp 5724 89
+ 5359 17
= 696 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 5367 104
imp 5733 5734
all 5735
all 5736
= 843 640
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 638 5742
imp 5743 89
= 843 789
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 788 5749
imp 5750 89
imp 5751 104
imp 5744 5752
all 5753
all 5754
all 5755
spec 802 112 1702
spec 5756 17 5757
spec 5737 696 5758
spec 5721 252 5759
spec 5691 1 5760
* 1990 330
s 5762
= 5648 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 696
= 252 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
= 5661 1990
imp 5777 89
all 5778
imp 5779 89
+ 2073 1
= 5781 2073
imp 5782 89
all 5783
imp 5784 89
* 2073 252
s 5786
= 7 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 5
= 696 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 5688
imp 5785 5801
spec 5337 696 1702
spec 5802 252 5803
spec 92 1905 1702
mp 5780 5804 5805
mp 5776 5806 1702
mp 5660 5761 5807
= 169 603
imp 5809 89
all 5810
imp 5811 89
* 1 603
+ 5813 17
= 330 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
subst 5821 5 696 1702 1702
mp 5647 5808 5822
subst 5632 252 1 5823 1702
subst 5615 696 5 5616 5824
mp 291 1702 5825
intro 5826
mp 5276 5596 5827
intro 5828
dne 5829
intro 5830
intro 5831
gen 5832
gen 5833
mp 4048 1702 5834
mp 5052 5835 1702
intro 5836
mp 5055 5274 5837
intro 5838
mp 5058 5231 5839
intro 5840
mp 5229 5230 5841
intro 5842
intro 5843
mp 5081 1702 1702
intro 5845
intro 5846
mp 5083 1702 5847
intro 5848
dne 5849
mp 5081 5844 5850
intro 5851
mp 5052 1702 1702
intro 5853
intro 5854
mp 5083 1702 5855
intro 5856
dne 5857
mp 5052 5852 5858
intro 5859
mp 5084 5860 1702
mp 5195 1702 5861
intro 5862
gen 5863
mp 5086 1702 5864
intro 5865
dne 5866
mp 5156 1702 5867
intro 5868
gen 5869
mp 5089 5129 5870
intro 5871
dne 5872
intro 5873
mp 313 1702 1702
intro 5875
intro 5876
mp 929 1702 5877
intro 5878
dne 5879
mp 313 5874 5880
intro 5881
mp 928 1702 1702
intro 5883
intro 5884
mp 929 1702 5885
intro 5886
dne 5887
mp 928 5882 5888
intro 5889
mp 930 1702 1702
intro 5891
intro 5892
mp 932 1702 5893
intro 5894
dne 5895
mp 930 5890 5896
intro 5897
mp 932 1702 4759
intro 5899
dne 5900
mp 251 5898 5901
intro 5902
mp 933 5903 1702
mp 5064 1702 5904
intro 5905
gen 5906
mp 935 1702 5907
intro 5908
dne 5909
mp 5037 1702 5910
intro 5911
gen 5912
mp 938 1702 5913
intro 5914
dne 5915
intro 5916
gen 5917
gen 5918
gen 5919
mp 982 5010 5920
intro 5921
* 296 696
s 5923
= 7 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 5
= 843 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 89
all 5938
imp 884 89
all 5940
imp 5941 89
= 1387 264
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 262 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
all 5952
spec 518 252 1702
spec 5953 330 5954
spec 5942 5 5955
= 169 5924
imp 5957 89
all 5958
imp 5959 89
+ 5929 17
= 843 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
* 298 843
s 5969
= 7 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 5
= 272 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
* 298 252
s 5984
= 169 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 17
= 696 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 7 5985
imp 5999 89
all 6000
imp 6001 89
+ 5990 5
= 696 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 6010 104
imp 5998 6011
* 736 696
s 6013
= 169 6014
imp 6015 89
all 6016
imp 6017 89
* 1 6014
+ 6019 17
= 843 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6018 6025
imp 6026 89
= 7 6014
imp 6028 89
all 6029
imp 6030 89
+ 6019 5
= 843 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 104
imp 6027 6040
all 6041
* 296 843
s 6043
= 169 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 17
= 272 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
= 7 6044
imp 6058 89
all 6059
imp 6060 89
+ 6049 5
= 272 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 6069 104
imp 6057 6070
all 6071
all 6072
= 1387 640
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 638 6078
imp 6079 89
= 1387 789
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 788 6085
imp 6086 89
imp 6087 104
imp 6080 6088
all 6089
all 6090
all 6091
spec 802 330 1702
spec 6092 127 6093
spec 6073 17 6094
spec 6042 1 6095
spec 6012 5 6096
= 297 127
imp 6098 89
all 6099
imp 6100 89
= 735 330
imp 6102 89
all 6103
imp 6104 89
imp 5983 6010
imp 6105 6106
imp 256 5439
all 6108
spec 6109 17 1702
spec 6107 1 6110
mp 6101 6111 1702
mp 5937 6112 1702
mp 4464 6097 6113
mp 4647 6114 1702
subst 5983 1 5 6115 1702
mp 5968 1702 6116
intro 6117
gen 6118
mp 5939 5956 6119
intro 6120
dne 6121
intro 6122
intro 6123
intro 6124
gen 6125
gen 6126
gen 6127
gen 6128
gen 6129
gen 6130
gen 6131
mp 909 5922 6132
intro 6133
imp 546 467
imp 376 6135
all 6136
+ 330 17
+ 6138 1
= 6139 5
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 376 6147
imp 6148 89
imp 6149 89
all 6150
+ 252 112
+ 6152 1
= 6153 5
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 470 6158
imp 6159 89
imp 6160 89
imp 376 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
spec 480 113 1702
spec 6166 5 6167
imp 884 271
imp 1062 6169
all 6170
all 6171
imp 6172 89
imp 1132 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 852 822
imp 256 6182
all 6183
all 6184
imp 6185 89
all 6186
imp 2213 467
imp 376 6188
all 6189
imp 884 822
imp 1062 6191
all 6192
all 6193
imp 6194 89
all 6195
imp 6196 89
imp 1621 6197
imp 6190 6198
imp 376 6199
imp 5438 822
imp 689 6201
all 6202
all 6203
imp 6204 89
all 6205
imp 6206 89
imp 1812 6207
imp 470 6208
imp 376 6209
all 6210
= 1293 698
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 695 6216
imp 6217 89
imp 6218 822
imp 689 6219
all 6220
all 6221
imp 6222 89
all 6223
imp 6224 89
imp 1822 6225
imp 470 6226
imp 376 6227
all 6228
all 6229
spec 835 127 1702
spec 6230 112 6231
spec 6211 17 6232
spec 6200 1 6233
mp 376 6234 1702
mp 6137 6235 1702
= 1276 6138
imp 6237 89
all 6238
imp 6239 89
= 1328 6152
imp 6241 89
all 6242
imp 6243 89
imp 6157 1621
imp 6244 6245
= 1504 17
imp 6247 89
all 6248
imp 6249 89
imp 108 1812
imp 6250 6251
all 6252
spec 125 127 1702
spec 6253 3726 6254
spec 6246 1 6255
= 3726 3726
spec 6238 5 1702
refl 3726
law 6259
mp 6257 6258 6260
intro 6261
mp 6240 6256 6262
mp 6143 6263 1702
mp 1539 6236 6264
imp 5438 271
imp 1201 6266
all 6267
all 6268
imp 6269 89
imp 1846 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
* 736 112
s 6279
= 735 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 127
= 5 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
= 127 5070
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 5068 6298
imp 6299 89
= 112 5070
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 5068 6305
imp 6306 89
imp 6300 6307
imp 1062 6308
all 6309
all 6310
imp 6311 89
imp 6293 6312
imp 6313 89
imp 6314 89
all 6315
imp 2213 594
imp 376 6317
all 6318
= 8 252
imp 6320 89
all 6321
imp 6322 89
imp 6323 675
imp 376 6324
all 6325
* 940 127
s 6327
= 169 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 17
= 5 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
= 330 698
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 695 6346
imp 6347 89
imp 6348 712
imp 1201 6349
all 6350
all 6351
imp 6352 89
imp 6341 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 463 6358
imp 6326 6359
imp 671 6360
imp 463 550
imp 376 6362
all 6363
= 5 4640
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 4639 6369
imp 6370 89
= 252 845
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 842 6376
imp 6377 89
= 112 845
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 842 6383
imp 6384 89
imp 6378 6385
imp 689 6386
all 6387
all 6388
imp 6389 89
imp 6371 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 546 6395
imp 6364 6396
imp 542 6397
all 6398
spec 728 1 1702
spec 727 5 6400
spec 6399 112 6401
spec 6361 17 6402
mp 435 6403 1702
mp 6319 6404 1702
= 6153 17
imp 6406 89
all 6407
imp 6408 89
= 113 6152
imp 6410 89
all 6411
imp 6412 89
+ 696 127
= 128 6414
imp 6415 89
all 6416
imp 6417 89
+ 6414 1
= 6419 5
imp 6420 89
all 6421
imp 6422 89
imp 6423 807
imp 6418 6424
imp 108 1539
imp 1789 6426
all 6427
spec 125 17 1702
spec 6428 6138 6429
spec 6425 5 6430
+ 17 330
= 6432 6138
spec 6411 330 1702
spec 3674 330 3675
mp 6433 6434 6435
intro 6436
mp 6413 6431 6437
mp 6409 6438 1702
mp 117 6405 6439
= 3071 1952
imp 6441 89
all 6442
imp 6443 89
+ 1957 252
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 5461 271
imp 1947 6453
all 6454
all 6455
imp 6456 89
imp 6452 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
spec 6463 1 1702
imp 884 6307
imp 1062 6467
all 6468
all 6469
imp 6470 89
imp 6293 6471
imp 6472 89
spec 6273 17 1702
mp 6293 1702 1702
= 330 5360
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 5358 6480
imp 6481 89
= 127 5360
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 5358 6487
imp 6488 89
imp 6482 6489
imp 4510 6490
= 330 845
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 842 6496
imp 6497 89
imp 6378 6498
imp 1947 6499
all 6500
spec 6501 5 1702
spec 6491 1 6502
mp 1062 6503 1702
* 296 272
s 6505
= 7 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 5
= 1387 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
imp 6519 6482
imp 4510 6520
imp 5461 6378
imp 1947 6522
all 6523
spec 6524 5 1702
spec 6521 1 6525
mp 1062 6526 1702
mp 884 6527 1702
mp 6300 6504 6528
intro 6529
intro 6530
gen 6531
gen 6532
mp 6470 6475 6533
intro 6534
mp 6473 6474 6535
intro 6536
mp 6275 6466 6537
intro 6538
intro 6539
mp 6311 1702 1702
intro 6541
intro 6542
mp 6313 1702 6543
intro 6544
dne 6545
mp 6311 6540 6546
intro 6547
intro 6475
intro 6549
mp 6313 1702 6550
intro 6551
dne 6552
mp 6293 6548 6553
intro 6554
mp 6314 6555 1702
mp 6465 1702 6556
intro 6557
gen 6558
mp 6316 6440 6559
intro 6560
dne 6561
mp 6278 1702 6562
intro 6563
gen 6564
mp 6187 6265 6565
intro 6566
dne 6567
intro 6568
mp 6143 1702 1702
intro 6570
intro 6571
mp 6145 1702 6572
intro 6573
dne 6574
mp 6143 6569 6575
intro 6576
mp 6137 1702 1702
intro 6578
intro 6579
mp 6145 1702 6580
intro 6581
dne 6582
mp 6137 6577 6583
intro 6584
mp 6146 1702 1702
intro 6586
intro 6587
mp 6148 1702 6588
intro 6589
dne 6590
mp 6146 6585 6591
intro 6592
mp 376 1702 1702
intro 6594
intro 6595
mp 6148 1702 6596
intro 6597
dne 6598
mp 376 6593 6599
intro 6600
mp 6149 6601 1702
mp 6181 1702 6602
intro 6603
gen 6604
mp 6151 6168 6605
intro 6606
dne 6607
gen 6608
gen 6609
gen 6610
gen 6611
mp 869 6134 6612
intro 6613
imp 852 6307
imp 1892 6615
all 6616
all 6617
imp 6618 89
all 6619
imp 6620 89
imp 463 6621
all 6622
spec 6622 5 1702
mp 1382 6624 1710
intro 6625
= 169 298
imp 6627 89
all 6628
imp 6629 89
imp 6630 6615
all 6631
all 6632
imp 6633 89
all 6634
imp 6635 89
imp 601 6636
imp 6622 6637
all 6638
= 2 17
imp 6640 89
all 6641
imp 6642 89
imp 395 823
all 6644
all 6645
imp 6646 89
all 6647
imp 6648 89
imp 6643 6649
ind 6622
= 0 264
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 262 6656
imp 6657 89
imp 5077 6658
imp 395 6659
all 6660
all 6661
spec 6647 0 1702
= 169 17
imp 6664 89
all 6665
imp 6666 89
spec 181 5 1702
= 297 0
imp 6669 89
all 6670
imp 6671 89
imp 97 4514
imp 6672 6673
spec 4527 0 4528
spec 6674 5 6675
mp 395 6676 1702
spec 97 5 1702
mp 6643 6677 6678
mp 6667 6668 6679
intro 6680
dne 6681
intro 6682
intro 6683
gen 6684
gen 6685
mp 6662 6663 6686
intro 6687
intro 6688
mp 6650 6651 6689
mp 463 1702 1702
= 169 736
imp 6692 89
all 6693
imp 6694 89
imp 884 712
imp 6695 6696
all 6697
all 6698
imp 6699 89
all 6700
imp 6701 89
imp 5367 89
all 6703
imp 852 89
all 6705
imp 6706 89
= 272 264
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 262 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
all 6717
spec 518 330 1702
spec 6718 127 6719
spec 6707 5 6720
imp 5438 6385
imp 944 6722
all 6723
all 6724
imp 6725 89
all 6726
imp 6727 89
* 298 330
s 6729
= 169 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 17
= 5 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
imp 6498 6385
imp 256 6744
all 6745
all 6746
imp 6747 89
imp 6743 6748
imp 6749 89
imp 6750 89
all 6751
= 59 252
imp 6753 89
all 6754
imp 6755 89
imp 2213 6756
imp 376 6757
all 6758
* 736 252
s 6760
= 169 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 17
= 5 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
= 252 877
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 875 6779
imp 6780 89
= 112 877
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 875 6786
imp 6787 89
imp 6781 6788
imp 1062 6789
all 6790
all 6791
imp 6792 89
imp 6774 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 2213 6798
imp 6759 6799
imp 1262 6800
= 372 252
imp 6802 89
all 6803
imp 6804 89
= 59 696
imp 6806 89
all 6807
imp 6808 89
imp 463 6809
imp 376 6810
all 6811
= 5 5961
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 5960 6817
imp 6818 89
= 696 5431
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 5429 6824
imp 6825 89
= 112 5431
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 5429 6831
imp 6832 89
imp 6826 6833
imp 689 6834
all 6835
all 6836
imp 6837 89
imp 6819 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6323 6843
imp 6812 6844
imp 6805 6845
all 6846
= 843 698
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 695 6852
imp 6853 89
imp 6854 712
imp 689 6855
all 6856
all 6857
imp 6858 89
imp 685 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 463 6864
imp 678 6865
imp 671 6866
all 6867
all 6868
spec 728 5 1702
spec 6869 112 6870
spec 6847 17 6871
spec 6801 1 6872
mp 542 6873 1702
= 8 696
imp 6875 89
all 6876
imp 6877 89
imp 6878 6756
imp 376 6879
spec 6880 1 1702
mp 376 6881 1702
= 128 252
imp 6883 89
all 6884
imp 6885 89
= 25 330
imp 6887 89
all 6888
imp 6889 89
imp 1539 108
imp 6890 6891
spec 125 1 1702
spec 124 112 6893
spec 6892 330 6894
mp 546 6895 1702
mp 6886 6896 1702
mp 6323 6882 6897
intro 6898
intro 6899
gen 6900
mp 553 6874 6901
= 1504 127
imp 6903 89
all 6904
imp 6905 89
imp 1822 108
imp 5578 6907
spec 124 252 6893
spec 6908 112 6909
* 298 696
s 6911
= 7 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 5
= 843 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
= 8 843
imp 6926 89
all 6927
imp 6928 89
imp 6925 6929
= 8 272
imp 6931 89
all 6932
imp 6933 89
imp 884 6934
all 6935
= 8 1387
imp 6937 89
all 6938
imp 6939 89
imp 5949 6940
all 6941
all 6942
spec 733 252 1702
spec 6943 330 6944
spec 6936 17 6945
spec 6930 1 6946
mp 5367 6947 1702
mp 6878 6910 6948
mp 6906 6949 1702
mp 546 6902 6950
imp 5461 6788
imp 1909 6952
all 6953
all 6954
imp 6955 89
all 6956
imp 6957 89
spec 6956 1 1702
= 5 330
imp 6960 89
= 297 696
imp 6962 89
all 6963
imp 6964 89
= 252 6062
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6061 6970
imp 6971 89
= 127 6062
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6061 6977
imp 6978 89
imp 6972 6979
imp 6965 6980
= 330 5431
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 5429 6986
imp 6987 89
imp 6826 6988
imp 1201 6989
all 6990
spec 6991 5 1702
spec 6981 1 6992
mp 256 6993 1702
* 296 1387
s 6995
= 7 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 5
= 1293 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
imp 7009 6972
imp 6965 7010
imp 5485 6826
imp 1201 7012
all 7013
spec 7014 5 1702
spec 7011 1 7015
mp 256 7016 1702
mp 5438 7017 1702
mp 6498 6994 7018
intro 7019
= 25 252
imp 7021 89
all 7022
imp 7023 89
spec 5581 330 5582
spec 5588 330 5589
mp 944 7026 1702
mp 7024 7025 7027
mp 6961 7028 1702
mp 256 7020 7029
mp 6385 1702 7030
intro 7031
* 6 843
s 7033
= 169 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 17
= 127 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
subst 2759 5 330 1702 2767
* 940 272
s 7049
= 7 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 5
= 1387 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
* 1905 843
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 127 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 735 7050
imp 7079 89
all 7080
imp 7081 89
+ 7055 127
= 1387 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
* 1905 1387
s 7091
= 1834 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 330
= 1293 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
= 7 7092
imp 7106 89
all 7107
imp 7108 89
+ 7097 5
= 1293 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
imp 7117 4194
imp 7105 7118
* 1990 1293
s 7120
= 169 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 17
= 1469 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
= 7 7121
imp 7135 89
all 7136
imp 7137 89
+ 7126 5
= 1469 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 104
imp 7134 7147
all 7148
* 296 1469
s 7150
= 169 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 17
= 1555 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
= 7 7151
imp 7165 89
all 7166
imp 7167 89
+ 7156 5
= 1555 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7176 104
imp 7164 7177
all 7178
all 7179
= 1637 640
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 638 7185
imp 7186 89
= 1637 789
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 788 7192
imp 7193 89
imp 7194 104
imp 7187 7195
all 7196
all 7197
all 7198
spec 802 272 1702
spec 7199 843 7200
spec 7180 330 7201
spec 7149 112 7202
spec 7119 1 7203
mp 7090 7204 1702
mp 7063 7205 1702
subst 7078 112 1 7206 1702
intro 7207
* 6 1387
s 7209
= 169 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 17
= 1293 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
= 1 252
refl 330
law 7225
subst 7224 330 5 7048 7226
subst 7223 5 330 7227 1702
mp 7063 7208 7228
subst 7047 330 5 7048 7229
mp 6385 1702 7230
intro 7231
mp 6961 7032 7232
intro 7233
dne 7234
intro 7235
intro 7236
gen 7237
gen 7238
mp 6725 6959 7239
intro 7240
intro 7241
mp 6747 1702 1702
intro 7243
intro 7244
mp 6749 1702 7245
intro 7246
dne 7247
mp 6747 7242 7248
intro 7249
mp 6743 1702 1702
intro 7251
intro 7252
mp 6749 1702 7253
intro 7254
dne 7255
mp 6743 7250 7256
intro 7257
mp 6750 7258 1702
mp 6958 1702 7259
intro 7260
gen 7261
mp 6752 6951 7262
intro 7263
dne 7264
mp 6728 1702 7265
intro 7266
gen 7267
mp 6704 6721 7268
intro 7269
dne 7270
mp 6702 1702 7271
intro 7272
gen 7273
mp 6620 6691 7274
intro 7275
dne 7276
intro 7277
= 25 168
imp 7279 89
all 7280
imp 7281 89
imp 186 108
imp 7282 7283
spec 124 193 6893
spec 7284 17 7285
spec 102 1 1702
mp 102 7286 7287
mp 601 7288 1702
mp 463 7278 7289
intro 7290
intro 7291
gen 7292
mp 6639 6690 7293
mp 6623 6626 7294
intro 7295
intro 7296
intro 7297
gen 7298
gen 7299
gen 7300
gen 7301
mp 836 6614 7302
intro 7303
+ 648 5
= 7305 330
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 788 7310
imp 7311 89
+ 648 17
= 7313 330
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 638 7318
imp 7319 89
= 297 6730
imp 7321 89
all 7322
imp 7323 89
* 6730 1
+ 7325 112
= 7326 252
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
= 7 6730
imp 7334 89
all 7335
imp 7336 89
+ 7325 5
= 7338 252
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 4026
imp 7333 7346
* 6761 1
+ 7348 17
= 7349 696
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 6765 7354
imp 7355 89
= 7 6761
imp 7357 89
all 7358
imp 7359 89
+ 7348 5
= 7361 696
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7360 7366
imp 7367 89
imp 7368 104
imp 7356 7369
all 7370
= 759 843
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 758 7376
imp 7377 89
= 487 843
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 485 7383
imp 7384 89
imp 7385 104
imp 7378 7386
all 7387
all 7388
spec 778 127 1702
spec 7389 257 7390
spec 7371 5 7391
spec 7347 1 7392
+ 6735 5
= 252 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7337 7399
imp 7400 89
imp 7401 7345
* 691 1
+ 7403 5
= 7404 696
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 695 7409
imp 7410 89
imp 705 7411
all 7412
= 843 264
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 262 7418
imp 7419 89
= 501 843
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 262 7425
imp 7426 89
imp 7420 7427
all 7428
all 7429
spec 783 127 1702
spec 7430 112 7431
spec 7413 17 7432
spec 7402 5 7433
mp 647 7434 1702
mp 7320 7393 7435
spec 7402 1 7433
mp 796 7437 1702
mp 7312 7436 7438
intro 7439
intro 7440
gen 7441
gen 7442
gen 7443
gen 7444
gen 7445
mp 803 7304 7446
intro 7447
mp 262 1702 1702
intro 7449
intro 7450
mp 270 1702 7451
intro 7452
dne 7453
mp 262 1702 7454
mp 268 1702 1702
intro 7456
intro 7457
mp 270 1702 7458
intro 7459
dne 7460
spec 7315 1 1702
* 606 5
+ 7463 17
= 7464 1
= 1 330
refl 127
law 7467
subst 7466 127 264 1702 7468
= 7464 42
= 648 639
spec 66 258 1702
spec 7471 1 7472
refl 501
law 7474
subst 7470 500 263 7473 7475
subst 7465 264 127 7469 7476
mp 502 7462 7477
intro 7478
mp 7317 1702 7479
intro 7480
gen 7481
mp 267 7461 7482
intro 7483
dne 7484
mp 505 7455 7485
intro 7486
intro 7487
gen 7488
gen 7489
gen 7490
gen 7491
mp 784 7448 7492
intro 7493
imp 745 89
all 7495
+ 299 17
= 741 7497
+ 1 127
= 7499 3673
= 127 112
imp 7500 7501
= 3652 13
= 330 5
imp 7503 7504
all 7505
spec 46 112 1702
spec 7506 17 7507
spec 7502 299 7508
+ 4321 127
= 7510 1
= 252 1
* 736 1
+ 7513 112
+ 4321 112
= 7514 7515
imp 463 4026
imp 121 7517
spec 214 5 1702
spec 7518 1 7519
= 297 736
imp 7521 89
all 7522
imp 7523 89
= 735 940
imp 7525 89
all 7526
imp 7527 89
+ 1082 112
= 7529 252
+ 7513 127
= 7531 252
imp 7532 204
imp 7530 7533
imp 7528 7534
= 1834 1905
imp 7536 89
all 7537
imp 7538 89
+ 1205 127
= 7540 696
* 940 1
+ 7542 330
= 7543 696
imp 7544 204
imp 7541 7545
imp 7539 7546
all 7547
= 3071 1990
imp 7549 89
all 7550
imp 7551 89
+ 1951 330
= 7553 843
* 1905 1
+ 7555 17
= 7556 843
imp 7557 204
imp 7554 7558
imp 7552 7559
all 7560
all 7561
= 735 2073
imp 7563 89
all 7564
imp 7565 89
+ 2033 112
= 7567 272
* 1990 1
+ 7569 17
= 7570 272
imp 7571 204
imp 7568 7572
imp 7566 7573
all 7574
all 7575
all 7576
= 741 1387
= 744 1387
imp 7579 204
imp 7578 7580
imp 740 7581
all 7582
all 7583
all 7584
all 7585
spec 753 330 1702
spec 7586 127 7587
spec 7577 17 7588
spec 7562 112 7589
spec 7548 1 7590
spec 7535 5 7591
mp 7524 7592 1702
mp 745 7593 1702
mp 742 7594 1702
mp 108 7520 7595
= 1834 940
imp 7597 89
all 7598
imp 7599 89
= 7510 252
= 7514 252
imp 7602 463
imp 7601 7603
imp 7600 7604
= 3071 1905
imp 7606 89
all 7607
imp 7608 89
+ 1205 330
= 7610 696
+ 7542 127
= 7612 696
imp 7613 204
imp 7611 7614
imp 7609 7615
all 7616
= 5648 1990
imp 7618 89
all 7619
imp 7620 89
+ 1951 252
= 7622 843
imp 7623 7558
imp 7621 7624
all 7625
all 7626
spec 7577 112 7588
spec 7627 17 7628
spec 7617 5 7629
spec 7605 1 7630
mp 740 7631 1702
mp 742 7632 1702
mp 745 7633 1702
mp 204 7596 7634
subst 2759 5 1 7635 2767
subst 2635 1 5 7636 2637
refl 7497
law 7638
subst 7516 5 1 7637 7639
= 1 7529
refl 744
law 7642
subst 7641 744 330 1702 7643
subst 7512 744 7497 7640 7644
subst 7511 330 7497 7645 1702
mp 7498 7509 7646
mp 4193 1702 7647
intro 7648
gen 7649
mp 7496 1702 7650
intro 7651
dne 7652
mp 37 1702 7653
intro 7654
gen 7655
mp 762 1702 7656
intro 7657
dne 7658
intro 7659
mp 770 1702 1702
intro 7661
intro 7662
mp 772 1702 7663
intro 7664
dne 7665
mp 770 7660 7666
intro 7667
mp 485 1702 1702
intro 7669
intro 7670
mp 772 1702 7671
intro 7672
dne 7673
mp 485 7668 7674
intro 7675
mp 773 7676 1702
intro 7677
mp 763 1702 1702
intro 7679
intro 7680
mp 765 1702 7681
intro 7682
dne 7683
mp 763 7678 7684
intro 7685
mp 758 1702 1702
intro 7687
intro 7688
mp 765 1702 7689
intro 7690
dne 7691
mp 758 7686 7692
intro 7693
mp 766 7694 1702
intro 7695
intro 7696
gen 7697
gen 7698
gen 7699
gen 7700
mp 779 7494 7701
intro 7702
s 7510
+ 7704 1
= 7705 7510
imp 7706 89
all 7707
imp 7708 89
spec 181 741 1702
+ 7529 1
= 7711 7510
imp 7712 89
all 7713
imp 7714 89
= 7705 7529
imp 7716 89
all 7717
imp 7718 89
+ 4685 330
s 7720
+ 7721 1
* 940 17
+ 7723 127
= 7722 7724
imp 7725 89
all 7726
imp 7727 89
+ 7724 1
= 7729 5
imp 7730 89
all 7731
imp 7732 89
= 7722 5
imp 7734 89
all 7735
imp 7736 89
imp 7733 7737
imp 7728 7738
* 1905 127
+ 7740 252
s 7741
+ 7742 1
= 7743 17
imp 7744 89
all 7745
imp 7746 89
= 7743 5
imp 7748 89
all 7749
imp 7750 89
imp 108 7751
imp 7747 7752
all 7753
s 741
spec 125 7755 1702
spec 7754 744 7756
spec 7739 741 7757
+ 4321 736
+ 7759 1
= 7760 7529
imp 7761 89
all 7762
imp 7763 89
= 7705 7759
imp 7765 89
all 7766
imp 7767 89
+ 4685 940
= 7722 7769
imp 7770 89
all 7771
imp 7772 89
+ 7769 1
= 7774 5
imp 7775 89
all 7776
imp 7777 89
imp 7778 7737
imp 7773 7779
+ 299 298
spec 7754 7781 7756
spec 7780 744 7782
+ 4321 298
+ 7784 1
= 7785 7759
imp 7786 89
all 7787
imp 7788 89
= 7705 7784
imp 7790 89
all 7791
imp 7792 89
+ 4685 736
= 7722 7794
imp 7795 89
all 7796
imp 7797 89
+ 7794 1
= 7799 5
imp 7800 89
all 7801
imp 7802 89
imp 7803 7737
imp 7798 7804
+ 299 296
spec 7754 7806 7756
spec 7805 7781 7807
= 7755 7806
= 7704 1
imp 7810 7737
spec 110 7755 1702
spec 7811 7806 7812
= 1 7784
addS 299 112
law 7815
refl 7806
law 7817
subst 7814 7806 7755 7816 7818
mp 7809 7813 7819
mp 7793 7808 7820
+ 4321 1
= 7822 4321
imp 7823 89
all 7824
imp 7825 89
+ 4685 1
= 7827 4685
imp 7828 89
all 7829
imp 7830 89
= 1834 5
imp 7832 89
all 7833
imp 7834 89
+ 4685 5
= 7799 7836
imp 7837 89
all 7838
imp 7839 89
imp 7835 7840
imp 7831 7841
+ 7740 1
= 7843 7740
imp 7844 89
all 7845
imp 7846 89
+ 7740 17
+ 7848 1
+ 7740 5
= 7849 7850
imp 7851 89
all 7852
imp 7853 89
imp 108 7854
imp 7847 7855
all 7856
+ 5762 1
= 7858 112
imp 7859 89
all 7860
imp 7861 89
+ 5762 17
+ 7863 1
= 7864 135
imp 7865 89
all 7866
imp 7867 89
imp 108 7868
imp 7862 7869
all 7870
all 7871
spec 144 299 1702
spec 7872 299 7873
spec 7857 296 7874
spec 7842 298 7875
spec 92 299 1702
mp 7826 7876 7877
mp 740 7878 1702
mp 7789 7821 7879
mp 7768 7783 7880
+ 1082 1
= 7882 7529
imp 7883 89
all 7884
imp 7885 89
= 7760 1082
imp 7887 89
all 7888
imp 7889 89
= 7774 7723
imp 7891 89
all 7892
imp 7893 89
+ 7723 1
= 7895 5
imp 7896 89
all 7897
imp 7898 89
imp 7899 7778
imp 7894 7900
+ 7740 1905
+ 7902 1
= 7903 17
imp 7904 89
all 7905
imp 7906 89
= 7903 5
imp 7908 89
all 7909
imp 7910 89
imp 108 7911
imp 7907 7912
all 7913
spec 125 7781 1702
spec 7914 743 7915
spec 7901 744 7916
* 736 168
+ 7918 1
= 7919 1082
imp 7920 89
all 7921
imp 7922 89
= 7760 7918
imp 7924 89
all 7925
imp 7926 89
* 940 296
= 7774 7928
imp 7929 89
all 7930
imp 7931 89
+ 7928 1
= 7933 5
imp 7934 89
all 7935
imp 7936 89
imp 7937 7778
imp 7932 7938
* 298 6
spec 7914 7940 7915
spec 7939 743 7941
= 7781 7940
= 7759 1
imp 7944 7778
spec 110 7781 1702
spec 7945 7940 7946
= 1 7918
mulS 298 5
law 7949
refl 7940
law 7951
subst 7948 7940 7781 7950 7952
mp 7943 7947 7953
mp 7927 7942 7954
= 7933 1205
imp 7956 89
all 7957
imp 7958 89
imp 4514 7959
imp 4684 7960
= 5648 1905
imp 7962 89
all 7963
imp 7964 89
* 1905 17
+ 7966 1
= 7967 1951
imp 7968 89
all 7969
imp 7970 89
imp 108 7971
imp 7965 7972
all 7973
= 5661 112
imp 7975 89
all 7976
imp 7977 89
* 1990 17
+ 7979 1
= 7980 148
imp 7981 89
all 7982
imp 7983 89
imp 108 7984
imp 7978 7985
all 7986
all 7987
spec 157 298 1702
spec 7988 298 7989
spec 7974 6 7990
spec 7961 1 7991
mp 4680 7992 4718
mp 186 7993 1702
mp 7923 7955 7994
mp 7890 7917 7995
= 744 744
spec 7884 17 1702
mp 7997 7998 7643
intro 7999
mp 7886 7996 8000
mp 7764 7881 8001
mp 7719 7758 8002
= 744 741
= 7529 1
imp 8005 7733
spec 110 744 1702
spec 8006 741 8007
= 1 7510
refl 741
law 8010
subst 8009 741 330 1702 8011
subst 8005 330 741 8012 1702
mp 8004 8008 8013
mp 7715 8003 8014
mp 7709 7710 8015
intro 8016
imp 204 89
spec 370 1 1702
spec 369 5 8019
mp 8018 8020 1702
mp 186 8017 8021
intro 8022
dne 8023
intro 8024
intro 8025
intro 8026
gen 8027
gen 8028
gen 8029
gen 8030
gen 8031
gen 8032
mp 754 7703 8033
intro 8034
+ 5 263
= 8036 127
spec 6888 263 1702
* 5 606
+ 17 8039
= 8040 1
= 25 42
spec 15 5 1702
spec 8042 263 8043
subst 8041 264 127 7469 8044
mp 8037 8038 8045
intro 8046
mp 6890 1702 8047
intro 8048
gen 8049
mp 267 7461 8050
intro 8051
dne 8052
intro 8053
gen 8054
gen 8055
gen 8056
gen 8057
mp 734 8035 8058
intro 8059
* 6 330
s 8061
* 8062 1
* 6730 17
s 8064
= 8063 8065
imp 8066 89
all 8067
imp 8068 89
imp 329 8069
all 8070
imp 8071 89
all 8072
imp 204 550
imp 376 8074
all 8075
* 6 252
s 8077
* 8078 1
* 5354 17
s 8080
= 8079 8081
imp 8082 89
all 8083
imp 8084 89
imp 601 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
imp 8076 8090
imp 542 8091
spec 620 17 1702
spec 8092 5 8093
mp 671 8094 1702
mp 678 8095 1702
+ 6735 112
= 5 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 7324 8102
imp 8103 89
imp 852 6385
imp 256 8105
all 8106
all 8107
imp 8108 89
imp 8104 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
s 7463
* 605 330
+ 8116 17
* 8115 8117
+ 330 8118
= 8119 640
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 638 8124
imp 8125 89
* 6761 112
s 8127
* 6760 696
+ 8129 127
* 8128 8130
+ 696 8131
= 8132 698
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 695 8137
imp 8138 89
imp 705 8139
imp 689 8140
all 8141
all 8142
imp 8143 89
imp 8126 8144
imp 8145 89
s 500
* 257 127
+ 8148 5
* 8147 8149
+ 127 8150
spec 8112 8151 1702
= 25 605
imp 8153 89
all 8154
imp 8155 89
imp 121 5587
spec 175 5 1702
spec 8157 257 8158
= 128 605
imp 8160 89
all 8161
imp 8162 89
= 25 127
imp 8164 89
all 8165
imp 8166 89
= 113 330
imp 8168 89
all 8169
imp 8170 89
imp 1539 121
imp 8171 8172
imp 108 807
imp 1535 8174
all 8175
spec 125 5 1702
spec 8176 112 8177
spec 8173 257 8178
mp 8167 8179 1702
+ 5252 1
= 8181 605
imp 8182 89
all 8183
imp 8184 89
= 128 5252
imp 8186 89
all 8187
imp 8188 89
* 51 330
= 1276 8190
imp 8191 89
all 8192
imp 8193 89
+ 8190 1
= 8195 5
imp 8196 89
all 8197
imp 8198 89
imp 8199 1539
imp 8194 8200
spec 2373 4813 2374
spec 8201 257 8202
= 112 4813
imp 4194 1539
spec 110 112 1702
spec 8205 4813 8206
= 1 5252
spec 56 112 1702
refl 4813
law 8210
subst 8208 4813 112 8209 8211
mp 8204 8207 8212
mp 8189 8203 8213
= 128 127
imp 8215 89
all 8216
imp 8217 89
= 372 296
imp 8219 89
all 8220
imp 8221 89
= 372 298
imp 8223 89
all 8224
imp 8225 89
= 8195 299
imp 8227 89
all 8228
imp 8229 89
imp 1539 8230
imp 8226 8231
= 372 736
imp 8233 89
all 8234
imp 8235 89
+ 4407 1
= 8237 1082
imp 8238 89
all 8239
imp 8240 89
imp 108 8241
imp 8236 8242
all 8243
= 8237 148
imp 8245 89
all 8246
imp 8247 89
imp 108 8248
imp 671 8249
all 8250
all 8251
spec 157 51 1702
spec 8252 168 8253
spec 8244 112 8254
spec 8232 112 8255
spec 430 17 1702
mp 8222 8256 8257
spec 92 112 1702
mp 8218 8258 8259
mp 8185 8214 8260
mp 8163 8180 8261
mp 8156 8159 8262
mp 638 1702 8263
* 1 8149
+ 8265 127
* 8266 258
+ 8267 5
= 8151 8268
spec 8121 8266 1702
s 648
* 8271 8117
+ 330 8272
* 1 8117
+ 8274 330
* 8275 606
+ 8276 17
= 8273 8277
s 7325
* 6729 252
+ 8280 5
* 8279 8281
+ 252 8282
* 1 8281
+ 8284 252
* 8285 6730
+ 8286 5
= 8283 8287
all 8288
s 7348
* 6760 17
+ 8291 5
* 8290 8292
+ 17 8293
* 1 8292
+ 8295 17
* 8296 6761
+ 8297 5
= 8294 8298
all 8299
all 8300
spec 633 257 1702
spec 8301 127 8302
spec 8289 5 8303
spec 8278 1 8304
mp 8269 8270 8305
intro 8306
mp 8123 8264 8307
intro 8308
mp 8126 1702 8309
= 7403 8131
imp 8311 89
all 8312
imp 8313 89
* 5924 1
= 8315 5
imp 8316 89
all 8317
imp 8318 89
+ 843 5
= 8320 5961
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 5960 8325
imp 8326 89
imp 8319 8327
imp 5968 8328
+ 8280 112
* 8065 8330
= 169 5970
imp 8332 89
all 8333
imp 8334 89
+ 5975 17
= 272 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
* 5970 1
= 8344 5
imp 8345 89
all 8346
imp 8347 89
+ 272 5
= 8349 8336
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8335 8354
imp 8355 89
imp 8348 8356
imp 8343 8357
all 8358
= 169 6506
imp 8360 89
all 8361
imp 8362 89
+ 6511 17
= 1387 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
* 6506 1
= 8372 5
imp 8373 89
all 8374
imp 8375 89
+ 1387 5
= 8377 8364
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8363 8382
imp 8383 89
imp 8376 8384
imp 8371 8385
all 8386
all 8387
= 1293 640
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 638 8393
imp 8394 89
+ 1293 5
= 8396 640
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 638 8401
imp 8402 89
imp 652 8403
imp 8395 8404
all 8405
all 8406
all 8407
spec 666 252 1702
spec 8408 330 8409
spec 8388 5 8410
spec 8359 1 8411
spec 8329 8331 8412
mp 705 8413 1702
= 7403 8128
imp 8415 89
all 8416
imp 8417 89
* 940 696
s 8419
* 8420 127
s 8421
= 8315 8422
imp 8423 89
all 8424
imp 8425 89
* 8422 5
= 8315 8427
imp 8428 89
all 8429
imp 8430 89
imp 8426 8431
= 8344 17
imp 8433 89
all 8434
imp 8435 89
= 8344 69
imp 8437 89
all 8438
imp 8439 89
imp 8436 8440
all 8441
spec 455 8062 1702
spec 8442 8065 8443
spec 8432 8330 8444
* 6 696
s 8446
* 8447 1
= 8448 8422
imp 8449 89
all 8450
imp 8451 89
imp 1327 8452
spec 8453 5 1702
mp 689 8454 1702
mp 8418 8445 8455
mp 8314 8414 8456
intro 8457
intro 8458
gen 8459
gen 8460
mp 8143 8310 8461
intro 8462
mp 8146 8152 8463
intro 8464
mp 8114 1702 8465
intro 8466
gen 8467
mp 8073 8096 8468
intro 8469
dne 8470
intro 8471
intro 8472
intro 8473
gen 8474
gen 8475
gen 8476
gen 8477
mp 729 8060 8478
intro 8479
mp 638 1702 1702
intro 8481
intro 8482
mp 646 1702 8483
intro 8484
dne 8485
mp 638 1702 8486
mp 644 1702 1702
intro 8488
intro 8489
mp 646 1702 8490
intro 8491
dne 8492
+ 252 17
= 8494 8097
imp 8495 89
all 8496
imp 8497 89
= 7325 17
imp 8499 89
all 8500
+ 696 112
+ 6766 127
= 8502 8503
imp 8504 89
all 8505
imp 8506 89
* 8 6730
+ 8508 112
= 8494 8509
spec 8505 8 1702
* 18 6761
+ 8512 127
= 3673 8513
* 5 6730
+ 8515 112
= 1 696
refl 252
law 8518
subst 8517 252 8516 1702 8519
* 17 6761
+ 8521 127
+ 8522 1
= 8523 8513
* 6761 5
= 1 8525
refl 7325
law 8527
subst 8526 7325 17 1702 8528
subst 4197 17 7325 8529 4205
+ 8522 8525
= 8531 1
* 127 330
* 1 8533
* 5 8533
+ 331 112
+ 8535 8536
+ 5 8537
+ 2745 8538
+ 8534 8539
+ 1 8540
= 1 8513
= 8513 1
+ 8535 331
+ 5 8544
+ 2745 8545
+ 8534 8546
+ 1 8547
+ 8548 112
* 330 252
* 5 8550
* 17 8550
+ 8552 4195
+ 17 8553
+ 988 8554
+ 8551 8555
+ 5 8556
+ 8557 127
= 8558 1
+ 8547 112
+ 1 8560
+ 8556 127
+ 5 8562
= 8563 8
= 8562 1
+ 8546 112
+ 8534 8566
+ 8555 127
+ 8551 8568
+ 8551 1
= 8569 8570
= 8568 1
+ 8545 112
+ 2745 8573
+ 8554 127
+ 988 8575
+ 988 1
= 8576 8577
= 8575 1
+ 8544 112
+ 5 8580
+ 8553 127
+ 17 8582
= 8583 25
+ 8553 1
+ 4195 1
+ 8552 8586
= 8585 8587
* 252 696
* 112 8589
+ 8590 5
+ 8591 1
+ 8590 8
= 8592 8593
all 8594
spec 23 8535 1702
spec 8595 331 8596
spec 8588 112 8597
refl 8581
law 8599
subst 8584 8580 8537 8598 8600
+ 8554 1
+ 17 8585
= 8602 8603
+ 112 8
= 159 8605
all 8606
spec 23 5 1702
spec 8607 8544 8608
spec 8604 112 8609
subst 8579 8581 8538 8601 8610
refl 8574
law 8612
subst 8578 8573 8538 8611 8613
+ 8555 1
+ 988 8602
= 8615 8616
* 17 696
+ 8618 5
+ 8619 1
+ 8618 8
= 8620 8621
all 8622
spec 23 2745 1702
spec 8623 8545 8624
spec 8617 112 8625
subst 8572 8574 8539 8614 8626
refl 8567
law 8628
subst 8571 8566 8539 8627 8629
+ 8556 1
+ 8551 8615
= 8631 8632
* 17 8589
+ 8634 5
+ 8635 1
+ 8634 8
= 8636 8637
all 8638
spec 23 8534 1702
spec 8639 8546 8640
spec 8633 112 8641
subst 8565 8567 8540 8630 8642
refl 8561
law 8644
subst 8564 8560 8540 8643 8645
+ 8557 1
+ 5 8631
= 8647 8648
spec 23 1 1702
spec 22 8547 8650
spec 8649 112 8651
subst 8559 8561 8541 8646 8652
= 8513 7499
= 8512 1
+ 8533 330
+ 51 8656
* 13 8657
+ 5 17
+ 8550 252
+ 51 8660
* 8659 8661
= 8662 1
+ 8534 2745
+ 1 8664
+ 8665 8545
+ 8551 988
+ 5 8667
+ 8668 8554
= 8669 1
+ 8664 8545
+ 1 8671
+ 8667 8554
+ 5 8673
= 8674 8
+ 8667 1
+ 8551 8577
= 8676 8677
spec 8639 2745 8640
spec 8678 8545 8679
refl 8672
law 8681
subst 8675 8671 8547 8680 8682
+ 8668 1
+ 5 8676
= 8684 8685
spec 22 8664 8650
spec 8686 8545 8687
subst 8670 8672 8548 8683 8688
* 1 8657
* 5 8657
+ 8690 8691
* 5 8661
* 17 8661
+ 8693 8694
= 8695 1
+ 8665 8691
+ 8668 8694
= 8698 8684
= 8694 1
* 5 51
* 5 8656
+ 8701 8702
* 17 51
* 17 8660
+ 8704 8705
= 8706 1
+ 5 8702
+ 17 8705
= 8709 25
+ 8550 1
* 17 8711
+ 8552 70
= 8712 8713
* 112 8
+ 148 444
= 8715 8716
all 8717
spec 74 5 1702
spec 8718 8533 8719
spec 8714 330 8720
refl 8708
law 8722
subst 8710 8702 8544 8721 8723
+ 1 8705
= 8706 8725
refl 8703
law 8727
subst 8726 8701 5 3378 8728
subst 8707 8708 8545 8724 8729
* 17 372
+ 8704 70
= 8731 8732
spec 8718 51 8719
spec 8733 8656 8734
subst 8700 8703 8545 8730 8735
refl 8697
law 8737
subst 8699 8691 8545 8736 8738
+ 1 8694
= 8695 8740
= 8693 1
* 1 8656
+ 52 8743
* 5 8660
+ 8701 8745
= 8746 1
+ 1 8743
+ 5 8745
= 8749 8
* 5 8711
+ 8551 59
= 8751 8752
spec 74 1 1702
spec 73 8533 8754
spec 8753 330 8755
refl 8748
law 8757
subst 8750 8743 8664 8756 8758
+ 1 8745
= 8746 8760
spec 53 1 1702
refl 8744
law 8763
subst 8761 52 1 8762 8764
subst 8747 8748 8665 8759 8765
* 5 372
+ 8701 59
= 8767 8768
spec 73 51 8754
spec 8769 8656 8770
subst 8742 8744 8665 8766 8771
refl 8692
law 8773
subst 8741 8690 8665 8772 8774
subst 8696 8697 8666 8739 8775
* 8659 1
+ 59 70
= 8777 8778
spec 80 1 1702
spec 79 5 8780
spec 8779 8657 8781
subst 8663 8692 8666 8776 8782
subst 8663 8666 8548 8689 8783
* 13 6730
* 8659 6761
= 8786 8777
= 6761 1
+ 8656 51
+ 8660 51
= 8790 1
+ 51 330
+ 8533 8792
+ 8550 372
+ 51 8711
= 8794 8795
+ 8589 8
+ 8589 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8533 1702
spec 8801 51 8802
spec 8796 330 8803
+ 8533 3716
+ 252 51
+ 8550 8806
= 8807 8711
+ 1 252
= 1328 8809
spec 15 330 1702
spec 8810 51 8811
refl 8805
law 8813
subst 8808 3716 8792 8812 8814
+ 8660 1
+ 8550 1328
= 8816 8817
+ 8589 5
+ 8819 1
= 8820 8797
all 8821
spec 23 8533 1702
spec 8822 330 8823
spec 8818 51 8824
subst 8791 8805 8793 8815 8825
subst 8791 8793 8657 8804 8826
s 8656
= 1 8790
+ 8656 0
s 8830
+ 8660 0
s 8832
= 8833 193
add0 8656
law 8835
refl 8831
law 8837
subst 8834 8830 8656 8836 8838
addS 8656 0
law 8840
subst 8791 8831 8828 8839 8841
refl 8789
law 8843
subst 8829 8789 8828 8842 8844
= 6761 193
= 6760 1
* 3702 330
* 8792 252
= 8849 1
+ 330 8533
spec 8810 8533 8811
+ 8190 8533
* 51 252
+ 8854 8550
+ 1 8550
= 8855 8856
spec 56 330 1702
refl 8853
law 8859
subst 8857 8190 330 8858 8860
* 8792 1
+ 55 2810
= 8862 8863
+ 51 5
* 8865 1
+ 55 59
= 8866 8867
all 8868
spec 80 51 1702
spec 8869 127 8870
spec 8864 330 8871
subst 8850 8853 8851 8861 8872
subst 8850 8851 8656 8852 8873
= 6760 1826
= 736 1
= 1 3716
= 3716 1
+ 127 0
s 8879
= 3289 193
add0 127
law 8882
refl 8880
law 8884
subst 8881 8879 127 8883 8885
addS 127 0
law 8887
subst 8878 8880 298 8886 8888
refl 3714
law 8890
subst 8877 3714 298 8889 8891
subst 8876 3714 3702 3719 8892
refl 6729
law 8894
subst 8875 298 3702 8893 8895
subst 8847 8848 8656 8874 8896
refl 6730
law 8898
subst 8846 6729 8656 8897 8899
subst 8788 8828 8789 8845 8900
subst 8788 8789 8657 8827 8901
refl 8785
law 8903
subst 8787 6730 8657 8902 8904
= 8512 6766
spec 8042 1 8043
refl 8508
law 8908
subst 8906 8 13 8907 8909
subst 8655 8785 8658 8905 8910
subst 8655 8658 8548 8784 8911
refl 8509
law 8913
subst 8654 8508 8548 8912 8914
subst 8543 8549 8541 8653 8915
subst 8542 8509 8541 8916 8914
+ 8538 8665
+ 4195 127
+ 8552 8919
+ 17 8920
+ 8921 8668
= 8922 1
+ 2745 8537
+ 8534 8924
+ 1 8925
+ 5 8926
+ 988 8920
+ 8551 8928
+ 5 8929
+ 17 8930
= 8931 1
+ 5 8925
+ 1 8933
+ 17 8929
+ 5 8935
= 8936 8
= 8935 1
+ 5 8924
+ 8534 8939
+ 17 8928
+ 8551 8941
= 8942 8570
+ 17 8577
+ 988 25
= 8944 8945
+ 5 113
= 8605 8947
all 8948
spec 34 5 1702
spec 8949 2745 8950
spec 8946 8537 8951
refl 8940
law 8953
subst 8943 8939 8539 8952 8954
+ 17 8570
+ 8551 25
= 8956 8957
spec 8949 8534 8950
spec 8958 8924 8959
subst 8938 8940 8540 8955 8960
refl 8934
law 8962
subst 8937 8933 8540 8961 8963
spec 8949 1 8950
spec 32 8925 8965
subst 8932 8934 8541 8964 8966
+ 8537 8665
+ 5 8968
+ 8920 8668
+ 17 8970
= 8971 25
= 8970 1
+ 2745 8536
+ 8534 8974
+ 1 8975
+ 8535 8976
+ 988 8919
+ 8551 8978
+ 5 8979
+ 8552 8980
= 8981 1
+ 8535 8975
+ 1 8983
+ 8552 8979
+ 5 8985
= 8986 8
= 8985 1
+ 8535 8974
+ 8534 8989
+ 8552 8978
+ 8551 8991
= 8992 8570
+ 8552 8577
+ 8552 1
+ 988 8995
= 8994 8996
+ 8590 1
+ 5 8998
= 8593 8999
all 9000
spec 34 8535 1702
spec 9001 2745 9002
spec 8997 8536 9003
refl 8990
law 9005
subst 8993 8989 8924 9004 9006
+ 8552 8570
+ 8551 8995
= 9008 9009
spec 9001 8534 9002
spec 9010 8974 9011
subst 8988 8990 8925 9007 9012
refl 8984
law 9014
subst 8987 8983 8925 9013 9015
+ 8552 8
+ 5 8995
= 9017 9018
spec 9001 1 9002
spec 9019 8975 9020
subst 8982 8984 8926 9016 9021
+ 8536 8665
+ 8535 9023
+ 8919 8668
+ 8552 9025
= 9026 8995
= 9025 1
+ 2745 112
+ 8534 9029
+ 1 9030
+ 331 9031
+ 988 127
+ 8551 9033
+ 5 9034
+ 4195 9035
= 9036 1
+ 331 9030
+ 1 9038
+ 4195 9034
+ 5 9040
= 9041 8
= 9040 1
+ 331 9029
+ 8534 9044
+ 4195 9033
+ 8551 9046
= 9047 8570
+ 4195 8577
+ 988 8586
= 9049 9050
+ 4964 8
+ 4964 1
+ 5 9053
= 9052 9054
all 9055
spec 34 331 1702
spec 9056 2745 9057
spec 9051 112 9058
refl 9045
law 9060
subst 9048 9044 8974 9059 9061
+ 4195 8570
+ 8551 8586
= 9063 9064
spec 9056 8534 9057
spec 9065 9029 9066
subst 9043 9045 8975 9062 9067
refl 9039
law 9069
subst 9042 9038 8975 9068 9070
+ 4195 8
+ 5 8586
= 9072 9073
spec 9056 1 9057
spec 9074 9030 9075
subst 9037 9039 8976 9071 9076
+ 112 8665
+ 331 9078
+ 127 8668
+ 4195 9080
= 9081 8586
= 9080 1
+ 112 8664
+ 1 9084
+ 127 8667
+ 5 9086
= 9087 8
= 9086 1
+ 112 2745
+ 8534 9090
+ 127 988
+ 8551 9092
= 9093 8570
= 128 7499
spec 15 112 1702
spec 9095 2745 9096
refl 9091
law 9098
subst 9094 9090 9029 9097 9099
+ 127 8570
+ 8551 128
= 9101 9102
+ 330 8
+ 5 1276
= 9104 9105
all 9106
spec 34 112 1702
spec 9107 8534 9108
spec 9103 2745 9109
subst 9089 9091 9030 9100 9110
refl 9085
law 9112
subst 9088 9084 9030 9111 9113
spec 9107 1 9108
spec 3709 8664 9115
subst 9083 9085 9031 9114 9116
refl 9079
law 9118
subst 9082 9078 9031 9117 9119
+ 8919 1
+ 4195 128
= 9121 9122
+ 4964 5
+ 9124 1
= 9125 9052
all 9126
spec 23 331 1702
spec 9127 112 9128
spec 9123 8665 9129
subst 9028 9079 9032 9120 9130
subst 9028 9032 8976 9077 9131
refl 9024
law 9133
subst 9027 9023 8976 9132 9134
+ 8920 1
+ 8552 9121
= 9136 9137
spec 8595 8536 8596
spec 9138 8665 9139
subst 8973 9024 8977 9135 9140
subst 8973 8977 8926 9022 9141
refl 8969
law 9143
subst 8972 8968 8926 9142 9144
+ 8921 1
+ 17 9136
= 9146 9147
spec 8607 8537 8608
spec 9148 8665 9149
subst 8923 8969 8927 9145 9150
subst 8923 8927 8541 8967 9151
+ 8538 7325
+ 8921 8525
= 9154 9146
= 8525 1
* 8657 1
* 8661 5
= 9158 1
* 8656 1
+ 55 9160
* 8660 5
+ 237 9162
= 9163 1
+ 1 9160
+ 5 9162
= 9166 8
= 9162 1
* 8533 1
+ 9169 2810
* 8550 5
* 252 5
+ 9171 9172
= 9173 1
+ 8534 2810
+ 8551 9172
= 9176 8570
* 252 1
= 9178 1826
spec 66 330 1702
spec 9179 1 9180
refl 9175
law 9182
subst 9177 2810 2745 9181 9183
+ 1 9172
= 9173 9185
= 9171 1
* 127 2745
* 330 988
= 9189 1
* 2722 330
* 331 1
* 5 2810
= 9192 9193
spec 85 127 3575
spec 9194 330 9195
* 2805 330
* 3589 252
= 9198 1826
= 2810 2745
spec 66 127 1702
spec 9200 1 9201
refl 9197
law 9203
subst 9199 2805 2722 9202 9204
= 1 9198
* 9172 1
* 252 59
= 9207 9208
all 9209
spec 86 127 1702
spec 9210 1 9211
spec 3592 330 9212
subst 9206 9197 9188 9213 9204
subst 9190 9197 9191 9205 9214
subst 9190 9191 8534 9196 9215
* 127 2810
* 330 9172
= 9218 2810
refl 9217
law 9220
subst 9219 2810 2745 9181 9221
* 8550 1
* 330 9178
= 9223 9224
spec 9210 330 9211
spec 9225 1 9226
subst 9187 9217 9188 9222 9227
subst 9187 9188 8534 9216 9228
refl 9170
law 9230
subst 9186 9169 8534 9229 9231
subst 9174 9175 8664 9184 9232
* 8660 1
+ 9223 9178
= 9234 9235
* 8819 1
* 8589 1
+ 9238 59
= 9237 9239
all 9240
spec 80 8533 1702
spec 9241 330 9242
spec 9236 1 9243
subst 9168 9170 8664 9233 9244
refl 9165
law 9246
subst 9167 9160 8664 9245 9247
+ 1 9162
= 9163 9249
spec 56 1 1702
refl 9161
law 9252
subst 9250 55 1 9251 9253
subst 9164 9165 8665 9248 9254
* 8661 1
+ 55 9234
= 9256 9257
spec 8869 8656 8870
spec 9258 1 9259
subst 9159 9161 8665 9255 9260
= 8525 64
subst 9262 6730 8657 8902 8528
subst 9156 9157 8665 9261 9263
refl 9153
law 9265
subst 9155 7325 8665 9264 9266
+ 1 8525
= 8531 9268
= 8522 1
= 8522 7499
= 8521 1
= 8521 70
refl 8515
law 9274
subst 9273 6730 8657 8902 9275
subst 9272 8691 8545 8736 9276
refl 8516
law 9278
subst 9271 8515 8545 9277 9279
subst 9270 8573 8538 8611 9280
+ 8516 7325
refl 9282
law 9283
subst 9269 8516 8538 9281 9284
subst 8532 9153 8918 9267 9285
subst 8532 8918 8541 9152 9286
subst 8532 8541 8509 8917 9287
subst 8524 7325 17 8530 9288
subst 8514 8516 252 8520 9289
mp 8510 8511 9290
intro 9291
mp 8507 1702 9292
intro 9293
gen 9294
mp 8501 1702 9295
intro 9296
dne 9297
mp 8498 1702 9298
intro 9299
gen 9300
mp 643 8493 9301
intro 9302
dne 9303
mp 657 8487 9304
intro 9305
intro 9306
intro 9307
gen 9308
gen 9309
gen 9310
gen 9311
gen 9312
mp 667 8480 9313
intro 9314
+ 3285 17
* 300 9316
+ 112 9317
= 9318 1
* 5 112
* 1 9320
* 17 112
* 1 9322
* 112 112
* 17 9324
* 1 9325
+ 17 9322
+ 5 9327
+ 9326 9328
+ 9323 9329
+ 9321 9330
+ 64 9331
* 5 9316
+ 9333 112
* 9334 298
+ 9335 17
= 1 9336
= 9336 1
+ 9326 9327
+ 9323 9339
+ 9321 9340
+ 64 9341
+ 9342 5
* 5 17
* 5 5103
* 112 127
* 5 9346
* 127 127
* 112 9348
* 5 9349
+ 112 9346
+ 9350 9351
+ 9347 9352
+ 9345 9353
+ 9344 9354
+ 9355 17
= 9356 1
+ 9341 5
+ 64 9358
+ 9354 17
+ 9344 9360
+ 9344 1
= 9361 9362
= 9360 1
+ 9340 5
+ 9321 9365
+ 9353 17
+ 9345 9367
+ 9345 1
= 9368 9369
= 9367 1
+ 9339 5
+ 9323 9372
+ 9352 17
+ 9347 9374
+ 9347 1
= 9375 9376
= 9374 1
+ 9327 5
+ 9326 9379
+ 9351 17
+ 9350 9381
+ 9350 1
= 9382 9383
= 9381 1
+ 5 9322
+ 17 9386
+ 112 25
+ 17 113
= 9388 9389
spec 3710 5 3711
spec 9390 9322 9391
+ 9322 5
+ 17 9393
+ 9346 17
+ 112 9395
= 9396 113
+ 9346 1
+ 1 9346
= 9398 9399
spec 15 9322 1702
spec 9400 5 9401
refl 9394
law 9403
subst 9397 9393 9386 9402 9404
+ 9351 1
+ 112 9398
= 9406 9407
spec 3729 9322 3730
spec 9408 5 9409
subst 9385 9394 9387 9405 9410
subst 9385 9387 9328 9392 9411
refl 9380
law 9413
subst 9384 9379 9328 9412 9414
+ 9352 1
+ 9350 9406
= 9416 9417
* 330 330
* 127 9419
* 17 9420
+ 9421 5
+ 9422 1
+ 9421 8
= 9423 9424
all 9425
spec 23 9326 1702
spec 9426 9327 9427
spec 9418 5 9428
subst 9378 9380 9329 9415 9429
refl 9373
law 9431
subst 9377 9372 9329 9430 9432
+ 9353 1
+ 9347 9416
= 9434 9435
* 17 8533
+ 9437 5
+ 9438 1
+ 9437 8
= 9439 9440
all 9441
spec 23 9323 1702
spec 9442 9339 9443
spec 9436 5 9444
subst 9371 9373 9330 9433 9445
refl 9366
law 9447
subst 9370 9365 9330 9446 9448
+ 9354 1
+ 9345 9434
= 9450 9451
* 17 948
+ 9453 5
+ 9454 1
+ 9453 8
= 9455 9456
all 9457
spec 23 9321 1702
spec 9458 9340 9459
spec 9452 5 9460
subst 9364 9366 9331 9449 9461
refl 9359
law 9463
subst 9363 9358 9331 9462 9464
+ 9355 1
+ 9344 9450
= 9466 9467
+ 9393 1
+ 9322 8
= 9469 9470
all 9471
spec 23 64 1702
spec 9472 9341 9473
spec 9468 5 9474
subst 9357 9359 9332 9465 9475
= 9336 42
= 9335 1
+ 9323 17
+ 64 9479
* 9480 3646
+ 9347 112
+ 9344 9482
* 9483 3702
= 9484 1
+ 64 9321
+ 9486 9340
+ 9344 9345
+ 9488 1
+ 9344 9369
= 9489 9490
spec 9472 9321 9473
spec 9491 9340 9492
* 64 3646
* 9479 3646
+ 9494 9495
* 9344 3702
* 9482 3702
+ 9497 9498
= 9499 1
+ 9486 9495
+ 9488 9498
= 9502 9489
= 9498 1
+ 9323 9326
+ 9505 9327
+ 9347 9350
+ 9507 1
+ 9347 9383
= 9508 9509
spec 9442 9326 9443
spec 9510 9327 9511
* 9323 3646
* 17 3646
+ 9513 9514
* 9347 3702
* 112 3702
+ 9516 9517
= 9518 1
+ 9505 9514
+ 9507 9517
= 9521 9508
= 9517 1
+ 8704 9322
* 112 51
+ 9525 9346
= 9526 9399
spec 53 17 1702
refl 9524
law 9529
subst 9527 8704 17 9528 9530
* 112 372
+ 9525 444
= 9532 9533
* 127 8
+ 2894 2805
= 9535 9536
all 9537
spec 74 17 1702
spec 9538 51 9539
spec 9534 112 9540
subst 9523 9524 9327 9531 9541
refl 9520
law 9543
subst 9522 9514 9327 9542 9544
+ 1 9517
= 9518 9546
= 9516 1
* 9323 51
* 9323 112
+ 9549 9550
* 9347 51
* 9347 127
+ 9552 9553
= 9554 1
+ 9323 9550
+ 9347 9553
= 9557 9376
= 9553 1
* 9322 112
* 1 9560
* 9346 127
* 5 9562
= 9563 59
* 9346 1
* 112 2805
= 9565 9566
all 3588
spec 86 17 1702
spec 9568 112 9569
spec 9567 112 9570
refl 9561
law 9572
subst 9564 9560 9325 9571 9573
* 9347 1
* 5 9565
= 9575 9576
spec 85 9322 3575
spec 9577 112 9578
subst 9559 9561 9326 9574 9579
refl 9556
law 9581
subst 9558 9550 9326 9580 9582
+ 1 9553
= 9554 9584
spec 53 9323 1702
refl 9551
law 9587
subst 9585 9549 9323 9586 9588
subst 9555 9556 9505 9583 9589
* 9347 372
+ 9552 9575
= 9591 9592
* 9437 8
* 9437 5
* 9437 1
+ 9595 9596
= 9594 9597
all 9598
spec 74 9323 1702
spec 9599 51 9600
spec 9593 112 9601
subst 9548 9551 9505 9590 9602
refl 9515
law 9604
subst 9547 9513 9505 9603 9605
subst 9519 9520 9506 9545 9606
* 9482 1
+ 9575 444
= 9608 9609
* 9438 1
+ 9596 59
= 9611 9612
all 9613
spec 80 9323 1702
spec 9614 17 9615
spec 9610 3646 9616
subst 9504 9515 9506 9607 9617
subst 9504 9506 9340 9512 9618
refl 9501
law 9620
subst 9503 9495 9340 9619 9621
+ 1 9498
= 9499 9623
= 9497 1
* 64 51
* 64 112
+ 9626 9627
* 9344 51
* 9344 127
+ 9629 9630
= 9631 1
+ 64 9627
+ 9344 9630
= 9634 9362
* 9344 1
* 5 70
= 9636 9637
spec 85 5 3575
spec 9638 112 9639
refl 9633
law 9641
subst 9635 9627 9321 9640 9642
+ 1 9630
= 9631 9644
spec 53 64 1702
refl 9628
law 9647
subst 9645 9626 64 9646 9648
subst 9632 9633 9486 9643 9649
* 9344 372
+ 9629 9636
= 9651 9652
* 9322 8
* 9322 5
* 9322 1
+ 9655 9656
= 9654 9657
all 9658
spec 74 64 1702
spec 9659 51 9660
spec 9653 112 9661
subst 9625 9628 9486 9650 9662
refl 9496
law 9664
subst 9624 9494 9486 9663 9665
subst 9500 9501 9487 9622 9666
* 9483 1
+ 9636 9608
= 9668 9669
* 9393 1
+ 9656 59
= 9671 9672
all 9673
spec 80 64 1702
spec 9674 9479 9675
spec 9670 3646 9676
subst 9485 9496 9487 9667 9677
subst 9485 9487 9342 9493 9678
* 9480 296
* 9483 298
= 9681 9668
= 298 1
spec 9095 51 9096
= 1 3714
= 3714 1
= 8880 193
add0 112
law 9688
refl 3681
law 9690
subst 9687 3411 112 9689 9691
addS 112 0
law 9693
subst 9686 3681 296 9692 9694
refl 3677
law 9696
subst 9685 3677 296 9695 9697
subst 9683 3677 3646 9684 9698
refl 9680
law 9700
subst 9682 296 3646 9699 9701
* 1 298
= 9335 9703
= 9334 1
+ 64 9323
+ 9706 17
+ 9344 9347
+ 9708 1
+ 9344 9376
= 9709 9710
spec 9472 9323 9473
spec 9711 17 9712
= 9334 3673
= 9333 1
* 1 9386
* 5 25
+ 9344 59
= 9717 9718
spec 73 5 8754
spec 9719 9322 9720
= 9333 59
= 9316 1
= 9316 42
spec 3579 17 3580
refl 623
law 9726
subst 9724 531 9322 9725 9727
subst 9723 9393 9386 9402 9728
refl 626
law 9730
subst 9722 623 9386 9729 9731
subst 9715 9716 9706 9721 9732
refl 627
law 9734
subst 9714 626 9706 9733 9735
subst 9705 9707 9480 9713 9736
refl 628
law 9738
subst 9704 627 9480 9737 9739
subst 9478 9680 9481 9702 9740
subst 9478 9481 9342 9679 9741
refl 629
law 9743
subst 9477 628 9342 9742 9744
subst 9338 9343 9332 9476 9745
subst 9337 629 9332 9746 9744
+ 9326 9386
+ 9323 9748
+ 9321 9749
+ 64 9750
+ 17 9751
+ 17 9346
+ 9350 9753
+ 9347 9754
+ 9345 9755
+ 9344 9756
+ 112 9757
= 9758 1
+ 17 9750
+ 64 9760
+ 112 9756
+ 9344 9762
= 9763 9362
= 9762 1
+ 17 9749
+ 9321 9766
+ 112 9755
+ 9345 9768
= 9769 9369
= 9768 1
+ 17 9748
+ 9323 9772
+ 112 9754
+ 9347 9774
= 9775 9376
= 9774 1
+ 9326 9387
+ 112 9753
+ 9350 9779
= 9780 9383
refl 9778
law 9782
subst 9781 9387 9328 9392 9783
+ 112 9383
+ 9350 113
= 9785 9786
spec 3710 9326 3711
spec 9787 9386 9788
subst 9777 9778 9329 9784 9789
refl 9773
law 9791
subst 9776 9772 9329 9790 9792
+ 112 9376
+ 9347 113
= 9794 9795
spec 3710 9323 3711
spec 9796 9748 9797
subst 9771 9773 9330 9793 9798
refl 9767
law 9800
subst 9770 9766 9330 9799 9801
+ 112 9369
+ 9345 113
= 9803 9804
spec 3710 9321 3711
spec 9805 9749 9806
subst 9765 9767 9331 9802 9807
refl 9761
law 9809
subst 9764 9760 9331 9808 9810
+ 112 9362
+ 9344 113
= 9812 9813
spec 3710 64 3711
spec 9814 9750 9815
subst 9759 9761 9332 9811 9816
= 9318 113
= 9317 1
+ 1 1109
+ 51 9820
* 9821 9386
+ 5 3571
+ 51 9823
* 9824 9753
= 9825 1
+ 9321 9505
+ 64 9827
+ 9386 9828
+ 9345 9507
+ 9344 9830
+ 9753 9831
= 9832 1
+ 9326 9322
+ 9323 9834
+ 9321 9835
+ 64 9836
+ 5 9837
+ 9350 9346
+ 9347 9839
+ 9345 9840
+ 9344 9841
+ 17 9842
= 9843 1
+ 5 9836
+ 64 9845
+ 17 9841
+ 9344 9847
= 9848 9362
= 9847 1
+ 5 9835
+ 9321 9851
+ 17 9840
+ 9345 9853
= 9854 9369
= 9853 1
+ 5 9834
+ 9323 9857
+ 17 9839
+ 9347 9859
= 9860 9376
+ 17 9383
+ 9350 25
= 9862 9863
spec 8949 9326 8950
spec 9864 9322 9865
refl 9858
law 9867
subst 9861 9857 9748 9866 9868
+ 17 9376
+ 9347 25
= 9870 9871
spec 8949 9323 8950
spec 9872 9834 9873
subst 9856 9858 9749 9869 9874
refl 9852
law 9876
subst 9855 9851 9749 9875 9877
+ 17 9369
+ 9345 25
= 9879 9880
spec 8949 9321 8950
spec 9881 9835 9882
subst 9850 9852 9750 9878 9883
refl 9846
law 9885
subst 9849 9845 9750 9884 9886
+ 17 9362
+ 9344 25
= 9888 9889
spec 8949 64 8950
spec 9890 9836 9891
subst 9844 9846 9751 9887 9892
+ 9322 9828
+ 5 9894
+ 9346 9831
+ 17 9896
= 9897 25
= 9896 1
+ 9322 9827
+ 64 9900
+ 9346 9830
+ 9344 9902
= 9903 9362
= 9902 1
+ 9322 9505
+ 9321 9906
+ 9346 9507
+ 9345 9908
= 9909 9369
= 9908 1
+ 9322 9326
+ 9323 9912
+ 9346 9350
+ 9347 9914
= 9915 9376
spec 9400 9326 9401
refl 9913
law 9918
subst 9916 9912 9834 9917 9919
+ 9346 9376
+ 9347 9398
= 9921 9922
+ 8533 8
+ 8533 1
+ 5 9925
= 9924 9926
all 9927
spec 34 9322 1702
spec 9928 9323 9929
spec 9923 9326 9930
subst 9911 9913 9835 9920 9931
refl 9907
law 9933
subst 9910 9906 9835 9932 9934
+ 9346 9369
+ 9345 9398
= 9936 9937
spec 9928 9321 9929
spec 9938 9505 9939
subst 9905 9907 9836 9935 9940
refl 9901
law 9942
subst 9904 9900 9836 9941 9943
+ 9346 9362
+ 9344 9398
= 9945 9946
spec 9928 64 9929
spec 9947 9827 9948
subst 9899 9901 9837 9944 9949
refl 9895
law 9951
subst 9898 9894 9837 9950 9952
+ 9753 1
+ 17 9398
= 9954 9955
spec 8607 9322 8608
spec 9956 9828 9957
subst 9833 9895 9838 9953 9958
subst 9833 9838 9751 9893 9959
* 51 9386
* 9820 9386
+ 9961 9962
* 51 9753
* 9823 9753
+ 9964 9965
= 9966 1
+ 9386 9962
+ 9753 9965
= 9969 9954
= 9965 1
+ 9321 9326
+ 9706 9972
+ 9345 9350
+ 9708 9974
= 9975 1
+ 9323 9972
+ 64 9977
+ 9347 9974
+ 9344 9979
= 9980 9362
+ 9347 9369
+ 9345 9376
= 9982 9983
+ 9437 1
+ 5 9985
= 9440 9986
all 9987
spec 34 9323 1702
spec 9988 9321 9989
spec 9984 9326 9990
refl 9978
law 9992
subst 9981 9977 9827 9991 9993
spec 9711 9972 9712
subst 9976 9978 9828 9994 9995
* 1109 9386
+ 9716 9997
* 5 9753
* 3571 9753
+ 9999 10000
= 10001 1
+ 9706 9997
+ 9708 10000
= 10004 9709
= 10000 1
* 1109 5
* 1109 9322
+ 10007 10008
* 3571 17
* 3571 9346
+ 10010 10011
= 10012 1
+ 9321 10008
+ 9345 10011
= 10015 9369
= 10011 1
* 112 9322
* 1 10018
* 127 9346
* 5 10020
= 10021 59
= 10020 1
* 531 112
* 3285 127
= 10025 2722
refl 10024
law 10027
subst 10026 531 9322 9725 10028
= 1 10025
* 3285 1
* 127 444
= 10031 10032
spec 3593 17 3594
spec 10033 112 10034
subst 10030 10024 10018 10035 10028
subst 10023 10024 9560 10029 10036
subst 10023 9560 9325 9571 10037
refl 10019
law 10039
subst 10022 10018 9325 10038 10040
spec 3574 9322 3576
subst 10017 10019 9326 10041 10042
refl 10014
law 10044
subst 10016 10008 9326 10043 10045
+ 1 10011
= 10012 10047
= 10010 1
* 1 148
* 5 146
= 10051 59
spec 3579 5 3580
refl 10050
law 10054
subst 10052 148 9320 10053 10055
spec 3574 5 3576
subst 10049 10050 9321 10056 10057
refl 10009
law 10059
subst 10048 10007 9321 10058 10060
subst 10013 10014 9972 10046 10061
* 3571 25
+ 10010 3572
= 10063 10064
* 17 330
* 10066 8
* 10066 5
* 10066 1
+ 10068 10069
= 10067 10070
all 10071
spec 74 1109 1702
spec 10072 5 10073
spec 10065 9322 10074
subst 10006 10009 9972 10062 10075
refl 10003
law 10077
subst 10005 9997 9972 10076 10078
+ 1 10000
= 10001 10080
refl 9998
law 10082
subst 10081 9716 9706 9721 10083
subst 10002 10003 9973 10079 10084
* 9823 1
+ 59 3572
= 10086 10087
spec 79 1109 8780
spec 10088 9386 10089
subst 9971 9998 9973 10085 10090
subst 9971 9973 9828 9996 10091
refl 9968
law 10093
subst 9970 9962 9828 10092 10094
+ 1 9965
= 9966 10096
= 9964 1
* 51 9322
+ 237 10099
* 51 9346
+ 4407 10101
= 10102 1
+ 5 10099
+ 17 10101
= 10105 25
spec 56 9322 1702
refl 10104
law 10108
subst 10106 10099 9322 10107 10109
+ 1 10101
= 10102 10111
spec 56 5 1702
refl 10100
law 10114
subst 10112 237 5 10113 10115
subst 10103 10104 9386 10110 10116
* 51 25
+ 4407 55
= 10118 10119
* 51 8
+ 237 55
= 10121 10122
all 10123
spec 74 51 1702
spec 10124 5 10125
spec 10120 9322 10126
subst 10098 10100 9386 10117 10127
refl 9963
law 10129
subst 10097 9961 9386 10128 10130
subst 9967 9968 9829 10095 10131
* 9824 1
+ 55 10086
= 10133 10134
spec 8869 9820 8870
spec 10135 9386 10136
subst 9826 9963 9829 10132 10137
subst 9826 9829 9751 9960 10138
* 9821 623
* 9824 9316
= 10141 10133
refl 10140
law 10143
subst 10142 623 9386 9729 10144
* 1 9316
= 9317 10146
= 300 1
+ 9820 51
+ 9823 51
= 10150 1
+ 51 1109
+ 1 10152
+ 5 372
+ 51 8
= 10154 10155
spec 34 1 1702
spec 33 51 10157
spec 10156 1109 10158
+ 1109 51
+ 1 10160
+ 3571 51
+ 5 10162
= 10163 8
+ 3571 1
+ 1 3571
= 10165 10166
spec 15 1109 1702
spec 10167 51 10168
refl 10161
law 10170
subst 10164 10160 10152 10169 10171
+ 9823 1
+ 5 10165
= 10173 10174
spec 22 1109 8650
spec 10175 51 10176
subst 10151 10161 10153 10172 10177
subst 10151 10153 9821 10159 10178
s 9820
= 1 10150
+ 9820 0
s 10182
+ 9823 0
s 10184
= 10185 193
add0 9820
law 10187
refl 10183
law 10189
subst 10186 10182 9820 10188 10190
addS 9820 0
law 10192
subst 10151 10183 10180 10191 10193
refl 10149
law 10195
subst 10181 10149 10180 10194 10196
= 300 193
= 299 1
* 3646 1
* 3702 5
= 10201 1
+ 55 444
+ 237 2894
= 10204 1
+ 1 444
+ 5 2894
= 10207 8
refl 10206
law 10209
subst 10208 444 1109 3581 10210
+ 1 2894
= 10204 10212
refl 10203
law 10214
subst 10213 55 1 9251 10215
subst 10205 10206 9820 10211 10216
* 3702 1
+ 55 2805
= 10218 10219
spec 8869 112 8870
spec 10220 1 10221
subst 10202 10203 9820 10217 10222
= 299 64
refl 486
law 10225
subst 10224 296 3646 9699 10226
subst 10199 10200 9820 10223 10227
refl 622
law 10229
subst 10198 486 9820 10228 10230
subst 10148 10180 10149 10197 10231
subst 10148 10149 9821 10179 10232
refl 624
law 10234
subst 10147 622 9821 10233 10235
subst 9819 10140 9822 10145 10236
subst 9819 9822 9751 10139 10237
refl 625
law 10239
subst 9818 624 9751 10238 10240
subst 9319 9752 9332 9817 10241
subst 9319 9332 629 9747 10242
gen 10243
gen 10244
gen 10245
gen 10246
mp 634 9315 10247
intro 10248
imp 601 8069
all 10250
imp 10251 89
all 10252
imp 10253 89
imp 204 10254
all 10255
spec 10255 1 1702
spec 92 1 1702
mp 92 10257 10258
intro 10259
imp 485 8069
all 10261
imp 10262 89
all 10263
imp 10264 89
imp 368 10265
imp 10255 10266
all 10267
= 7 0
imp 10269 89
all 10270
imp 10271 89
imp 10272 612
all 10273
imp 10274 89
all 10275
imp 10276 89
imp 97 10277
ind 10255
* 6 112
s 10280
* 10281 1
* 258 0
s 10283
= 10282 10284
imp 10285 89
all 10286
imp 10287 89
imp 10272 10288
all 10289
spec 10275 0 1702
spec 181 1 1702
imp 97 186
imp 395 10293
= 297 17
imp 10295 89
all 10296
imp 10297 89
imp 108 4514
imp 10298 10299
all 10300
spec 125 193 1702
spec 10301 0 10302
spec 10294 1 10303
mp 10272 10304 1702
spec 97 1 1702
mp 97 10305 10306
mp 180 10292 10307
intro 10308
dne 10309
intro 10310
gen 10311
mp 10290 10291 10312
intro 10313
intro 10314
mp 10278 10279 10315
spec 7284 5 7285
mp 102 10317 7287
mp 368 10318 1702
mp 204 1702 10319
= 7 298
imp 10321 89
all 10322
imp 10323 89
* 6761 17
s 10325
= 8079 10326
imp 10327 89
all 10328
imp 10329 89
imp 10324 10330
all 10331
imp 10332 89
all 10333
imp 10334 89
* 562 5
= 10336 8279
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
* 691 5
= 10343 8290
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 329 10350
imp 8218 10351
imp 6759 10352
imp 1262 10353
imp 6323 6809
imp 376 10355
all 10356
* 838 5
s 8315
= 10358 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 368 10366
imp 6890 10367
imp 10357 10368
imp 6805 10369
all 10370
= 59 843
imp 10372 89
all 10373
imp 10374 89
imp 546 10375
imp 376 10376
all 10377
* 871 5
* 6044 1
s 10380
= 10379 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 368 10388
imp 557 10389
imp 10378 10390
imp 1896 10391
all 10392
all 10393
spec 578 112 1702
spec 10394 17 10395
spec 10371 17 10396
spec 10354 5 10397
mp 542 10398 1702
mp 553 10399 1702
spec 92 17 1702
mp 1452 10400 10401
mp 892 10402 1702
= 7 736
imp 10404 89
all 10405
imp 10406 89
* 8420 17
s 10408
= 8448 10409
imp 10410 89
all 10411
imp 10412 89
imp 10407 10413
all 10414
imp 10415 89
all 10416
imp 10417 89
= 7 940
imp 10419 89
all 10420
imp 10421 89
* 7034 1
* 7065 17
s 10424
= 10423 10425
imp 10426 89
all 10427
imp 10428 89
imp 10422 10429
all 10430
imp 10431 89
all 10432
imp 10433 89
* 127 10409
+ 10435 17
* 8420 10436
s 10437
= 8448 10438
imp 10439 89
all 10440
imp 10441 89
imp 10407 10442
all 10443
* 17 8279
+ 10445 1
spec 10432 10446 1702
* 871 1
= 10448 5
imp 10449 89
all 10450
imp 10451 89
s 8525
* 8128 10453
* 112 10453
+ 10455 5
* 6761 10456
s 10457
= 1 10438
* 8420 1
s 10460
* 127 10461
+ 10462 1
* 8420 10463
s 10464
* 8422 10461
= 10465 10466
* 7065 1
s 10468
* 5 10469
+ 10470 1
* 7065 10471
s 10472
* 7065 5
s 10474
* 10475 10469
= 10473 10476
all 10477
spec 589 6761 1702
spec 10478 112 10479
spec 10467 5 10480
refl 10458
law 10482
subst 10459 10458 10454 10481 10483
= 1 127
imp 10485 89
* 8422 10409
= 8448 10487
imp 10488 89
all 10489
imp 10490 89
* 7065 330
s 10492
= 10448 10493
imp 10494 89
all 10495
imp 10496 89
* 10493 5
= 10448 10498
imp 10499 89
all 10500
imp 10501 89
imp 10497 10502
= 8372 17
imp 10504 89
all 10505
imp 10506 89
= 8372 69
imp 10508 89
all 10509
imp 10510 89
imp 10507 10511
all 10512
* 193 252
s 10514
spec 455 10515 1702
spec 10513 8128 10516
spec 10503 10453 10517
= 10423 10493
imp 10519 89
all 10520
imp 10521 89
imp 1327 10522
spec 10523 1 1702
spec 210 1 1702
spec 209 127 10525
spec 458 1 1702
spec 457 127 10527
mp 10407 10528 1702
mp 2213 10526 10529
mp 10486 10530 1702
mp 1421 10524 10531
mp 8452 10518 10532
mp 10491 1702 10533
intro 10534
* 7065 112
s 10536
* 10493 10537
= 10423 10538
imp 10539 89
all 10540
imp 10541 89
subst 2635 1 127 1702 2637
* 940 843
s 10544
* 10545 1
= 10546 5
imp 10547 89
all 10548
imp 10549 89
* 10453 8128
= 1 10487
* 8422 1
* 1 8422
= 10553 10554
spec 66 8128 1702
spec 10555 10453 10556
refl 10454
law 10558
subst 10552 10454 10551 10557 10559
* 6014 1
= 10561 10409
imp 10562 89
all 10563
imp 10564 89
= 10546 10537
imp 10566 89
all 10567
imp 10568 89
* 10537 5
= 10546 10570
imp 10571 89
all 10572
imp 10573 89
imp 10569 10574
* 1905 272
s 10576
* 10577 1
= 10578 17
imp 10579 89
all 10580
imp 10581 89
= 10578 69
imp 10583 89
all 10584
imp 10585 89
imp 10582 10586
all 10587
spec 455 5985 1702
spec 10588 10453 10589
spec 10575 8128 10590
* 5985 17
= 10592 10453
spec 10563 17 1702
mp 10593 10594 1702
intro 10595
mp 10565 10591 10596
subst 10550 10551 10454 10560 10597
subst 10542 127 1 10543 10598
mp 10491 1702 10599
intro 10600
mp 10486 10535 10601
intro 10602
dne 10603
subst 10452 10454 10458 10484 10604
intro 10605
gen 10606
mp 10444 10447 10607
intro 10608
mp 10434 1702 10609
intro 10610
gen 10611
mp 10339 1702 10612
intro 10613
dne 10614
mp 10418 1702 10615
intro 10616
gen 10617
mp 10342 10403 10618
intro 10619
dne 10620
mp 10335 1702 10621
intro 10622
gen 10623
mp 10253 10320 10624
intro 10625
dne 10626
intro 10627
intro 10628
gen 10629
mp 10268 10316 10630
mp 10256 10260 10631
intro 10632
intro 10633
gen 10634
gen 10635
mp 621 10249 10636
intro 10637
s 148
* 17 10639
+ 10640 5
* 112 10641
s 10642
= 10643 1
* 17 17
* 5 10645
* 1 10646
+ 4934 9344
+ 10647 10648
+ 51 10649
s 531
* 10651 10639
= 1 10652
= 10652 1
+ 51 9344
+ 51 4934
* 10655 10656
+ 51 9322
+ 51 9320
* 10658 10659
= 10660 1
+ 10647 9344
+ 10656 10662
* 5 9325
+ 10664 9322
+ 10659 10665
= 10666 1
+ 4934 10662
+ 51 10668
+ 9320 10665
+ 51 10670
= 10671 372
+ 10664 1
+ 9320 10673
+ 9320 1
+ 10664 10675
= 10674 10676
+ 5103 8
+ 5103 1
+ 5 10679
= 10678 10680
all 10681
spec 34 4934 1702
spec 10682 10647 10683
spec 10677 9344 10684
refl 10669
law 10686
subst 10672 10668 10649 10685 10687
+ 10659 1
+ 51 10675
= 10689 10690
+ 8865 1
= 10692 10155
all 10693
spec 23 51 1702
spec 10694 4934 10695
spec 10691 10662 10696
subst 10667 10669 10650 10688 10697
* 51 10656
* 9344 10656
+ 10699 10700
* 51 10659
* 9322 10659
+ 10702 10703
= 10704 1
+ 10656 10700
+ 10659 10703
= 10707 10689
= 10703 1
+ 9344 10647
+ 9322 1
+ 1 9322
= 10711 10712
spec 15 9344 1702
spec 10713 10647 10714
* 9344 4934
+ 9629 10716
* 9322 51
* 9322 9320
+ 10718 10719
= 10720 1
+ 9344 10716
+ 9322 10719
= 10723 10711
= 10719 1
* 1 10645
* 5 10726
* 5 9324
* 17 10728
= 10729 1
* 64 10645
spec 9638 10645 9639
* 59 10645
* 69 9324
* 1 9324
= 10734 10735
= 70 4934
spec 66 5 1702
spec 10737 1 10738
refl 10733
law 10740
subst 10736 59 64 10739 10741
= 1 10734
* 148 1
* 112 59
= 10744 10745
all 10746
spec 86 5 1702
spec 10747 1 10748
spec 84 10645 10749
subst 10743 10733 10727 10750 10741
subst 10730 10733 10731 10742 10751
subst 10730 10731 10647 10732 10752
* 17 4934
* 5 10754
* 112 9320
* 17 10756
= 10757 70
= 10756 1
* 4934 17
* 9320 1
* 5 444
= 10761 10762
spec 85 17 3575
spec 10763 17 10764
* 70 17
* 148 112
= 10767 1109
= 444 1109
spec 66 17 1702
spec 10769 1 10770
refl 10766
law 10772
subst 10768 70 4934 10771 10773
= 1 10767
spec 9568 1 9569
spec 10746 17 10776
subst 10775 10766 10754 10777 10773
subst 10759 10766 10760 10774 10778
subst 10759 10760 10726 10765 10779
refl 10755
law 10781
subst 10758 10754 10726 10780 10782
* 17 444
= 9656 10784
spec 10747 17 10748
spec 10785 4934 10786
subst 10725 10755 10727 10783 10787
subst 10725 10727 10647 10753 10788
refl 10722
law 10790
subst 10724 10716 10647 10789 10791
+ 1 10719
= 10720 10793
spec 53 9344 1702
refl 10717
law 10796
subst 10794 9629 9344 10795 10797
subst 10721 10722 10710 10792 10798
* 9322 372
+ 10718 9656
= 10800 10801
* 9346 8
* 9346 5
+ 10804 9565
= 10803 10805
all 10806
spec 74 9344 1702
spec 10807 51 10808
spec 10802 4934 10809
subst 10709 10717 10710 10799 10810
subst 10709 10710 10662 10715 10811
refl 10706
law 10813
subst 10708 10700 10662 10812 10814
+ 1 10703
= 10704 10816
= 10702 1
* 51 51
* 51 4934
+ 10819 10820
* 51 9320
+ 10819 10822
= 10823 1
+ 51 10820
+ 51 10822
= 10826 372
spec 56 4934 1702
refl 10825
law 10829
subst 10827 10820 4934 10828 10830
+ 1 10822
= 10823 10832
spec 56 51 1702
refl 10821
law 10835
subst 10833 10819 51 10834 10836
subst 10824 10825 10656 10831 10837
* 51 372
+ 10819 55
= 10839 10840
spec 10124 51 10125
spec 10841 4934 10842
subst 10818 10821 10656 10838 10843
refl 10701
law 10845
subst 10817 10699 10656 10844 10846
subst 10705 10706 10663 10815 10847
* 10658 1
+ 55 9656
= 10849 10850
spec 8869 9344 8870
spec 10851 10656 10852
subst 10661 10701 10663 10848 10853
subst 10661 10663 10650 10698 10854
* 10655 580
* 10658 10639
= 10857 10849
= 10639 1
+ 4934 51
+ 1 9320
= 10675 10861
spec 15 4934 1702
spec 10862 51 10863
s 4934
+ 9320 51
= 1 10866
= 10866 1
+ 4934 0
s 10869
+ 9320 0
s 10871
= 10872 193
add0 4934
law 10874
refl 10870
law 10876
subst 10873 10869 4934 10875 10877
addS 4934 0
law 10879
subst 10868 10870 10865 10878 10880
refl 10860
law 10882
subst 10867 10860 10865 10881 10883
= 10639 193
refl 580
law 10886
subst 10885 70 4934 10771 10887
subst 10859 10865 10860 10884 10888
subst 10859 10860 10656 10864 10889
refl 10856
law 10891
subst 10858 580 10656 10890 10892
* 1 10639
= 10652 10894
= 10651 1
+ 9344 51
spec 10713 51 10714
s 9344
+ 9322 51
= 1 10900
= 10900 1
+ 9344 0
s 10903
+ 9322 0
s 10905
= 10906 193
add0 9344
law 10908
refl 10904
law 10910
subst 10907 10903 9344 10909 10911
addS 9344 0
law 10913
subst 10902 10904 10899 10912 10914
refl 10897
law 10916
subst 10901 10897 10899 10915 10917
= 10651 193
spec 10769 5 10770
refl 585
law 10921
subst 10919 69 9344 10920 10922
subst 10896 10899 10897 10918 10923
subst 10896 10897 10655 10898 10924
refl 586
law 10926
subst 10895 585 10655 10925 10927
subst 10654 10856 10657 10893 10928
subst 10654 10657 10650 10855 10929
subst 10653 586 10650 10930 10927
+ 10649 51
+ 9320 9322
+ 10664 10933
+ 10934 51
= 10935 1
+ 51 10648
+ 10647 10937
+ 10664 372
+ 51 10673
= 10939 10940
* 17 9349
+ 10942 8
+ 10942 1
+ 5 10944
= 10943 10945
all 10946
spec 34 10647 1702
spec 10947 51 10948
spec 10941 10648 10949
+ 10648 51
+ 10647 10951
+ 10933 51
+ 10664 10953
= 10954 10673
= 10953 1
+ 4934 10655
+ 9320 372
= 10958 10690
spec 10682 51 10683
spec 10959 9344 10960
+ 4934 10897
+ 9320 10900
= 10963 10675
refl 10962
law 10965
subst 10964 10897 10655 10898 10966
+ 10933 1
+ 9320 10711
= 10968 10969
+ 5103 5
+ 10971 1
= 10972 10678
all 10973
spec 23 4934 1702
spec 10974 9344 10975
spec 10970 51 10976
subst 10956 10962 10957 10967 10977
subst 10956 10957 10937 10961 10978
refl 10952
law 10980
subst 10955 10951 10937 10979 10981
+ 10934 1
+ 10664 10968
= 10983 10984
+ 10942 5
+ 10986 1
= 10987 10943
all 10988
spec 23 10647 1702
spec 10989 10648 10990
spec 10985 51 10991
subst 10936 10952 10938 10982 10992
subst 10936 10938 10650 10950 10993
s 10649
= 1 10935
+ 10649 0
s 10997
+ 10934 0
s 10999
= 11000 193
add0 10649
law 11002
refl 10998
law 11004
subst 11001 10997 10649 11003 11005
addS 10649 0
law 11007
subst 10936 10998 10995 11006 11008
refl 10932
law 11010
subst 10996 10932 10995 11009 11011
= 10643 193
= 10642 1
* 1 9344
+ 11015 5
+ 1 11016
* 17 11017
* 5 9322
+ 11019 17
+ 5 11020
* 112 11021
= 11022 1
* 17 11016
+ 70 11024
* 112 11020
+ 148 11026
= 11027 1
+ 4934 11024
+ 9320 11026
= 11030 10675
= 11026 1
* 17 11015
+ 11033 69
* 112 11019
+ 11035 531
= 11036 1
+ 10647 69
+ 10664 531
= 11039 10673
refl 11038
law 11041
subst 11040 69 9344 10920 11042
+ 1 531
= 11036 11044
= 11035 1
* 17 9344
* 1 11047
* 5 10018
= 11049 59
= 10018 1
* 9344 17
spec 10785 17 10786
* 69 17
= 10024 1109
refl 11054
law 11056
subst 11055 69 9344 10920 11057
= 1 10024
* 531 1
* 112 70
= 11060 11061
spec 9568 5 9569
spec 11062 17 11063
subst 11059 11054 11047 11064 11057
subst 11051 11054 11052 11058 11065
subst 11051 11052 10646 11053 11066
refl 11048
law 11068
subst 11050 11047 10646 11067 11069
* 4934 9344
spec 10763 9344 10764
* 70 9344
* 148 9322
= 11074 9323
refl 11073
law 11076
subst 11075 70 4934 10771 11077
= 1 11074
spec 10746 9344 10776
subst 11079 11073 11033 11080 11077
subst 11046 11073 11071 11078 11081
subst 11046 11071 11048 11072 11082
subst 11046 11048 10647 11070 11083
refl 11034
law 11085
subst 11045 11033 10647 11084 11086
subst 11037 11038 10662 11043 11087
+ 11019 1
* 112 11089
+ 11035 444
= 11090 11091
spec 9538 11015 9539
spec 11092 5 11093
subst 11032 11034 10662 11088 11094
refl 11029
law 11096
subst 11031 11024 10662 11095 11097
+ 1 11026
= 11027 11099
refl 11025
law 11101
subst 11100 70 4934 10771 11102
subst 11028 11029 10668 11098 11103
spec 9538 1 9539
spec 8717 11016 11105
subst 11023 11025 10668 11104 11106
subst 11023 10668 10649 10685 11107
= 10642 444
= 10641 1
+ 11016 1
+ 11020 5
= 11112 1
+ 11015 13
+ 11019 8
+ 5 11089
= 11115 11116
* 17 9346
+ 11118 8
+ 11118 1
+ 5 11120
= 11119 11121
all 11122
spec 34 11015 1702
spec 11123 1 11124
spec 11117 5 11125
+ 11015 8
+ 11019 18
= 11128 11089
refl 11127
law 11130
subst 11129 8 13 8907 11131
+ 11020 1
+ 11019 25
= 11133 11134
+ 11118 5
+ 11136 1
= 11137 11119
all 11138
spec 23 11015 1702
spec 11139 5 11140
spec 11135 1 11141
subst 11113 11127 11114 11132 11142
subst 11113 11114 11017 11126 11143
= 10641 13
= 10640 1
* 5 10656
* 17 10659
= 11148 1
+ 5 11015
spec 8042 11015 8043
* 5 4934
+ 8701 11152
* 17 9320
+ 8704 11154
= 11155 1
+ 5 11152
+ 17 11154
= 11158 25
= 11154 1
* 64 17
spec 9638 17 9639
* 59 17
* 69 112
= 11164 1109
refl 11163
law 11166
subst 11165 59 64 10739 11167
= 1 11164
spec 84 17 10749
subst 11169 11163 11152 11170 11167
subst 11160 11163 11161 11168 11171
subst 11160 11161 11015 11162 11172
refl 11157
law 11174
subst 11159 11152 11015 11173 11175
+ 1 11154
= 11155 11177
refl 11153
law 11179
subst 11178 8701 5 3378 11180
subst 11156 11157 11150 11176 11181
spec 8733 4934 8734
subst 11149 11153 11150 11182 11183
subst 11149 11150 11016 11151 11184
= 10640 70
refl 581
law 11187
subst 11186 580 10656 10890 11188
subst 11146 11147 11016 11185 11189
refl 582
law 11191
subst 11145 581 11016 11190 11192
subst 11110 11111 11017 11144 11193
refl 583
law 11195
subst 11109 582 11017 11194 11196
subst 11014 11018 10649 11108 11197
refl 584
law 11199
subst 11013 583 10649 11198 11200
subst 10644 10995 10932 11012 11201
subst 10644 10932 10650 10994 11202
subst 10644 10650 586 10931 11203
gen 11204
gen 11205
gen 11206
mp 590 10638 11207
intro 11208
* 5354 5
* 5985 1
s 11211
= 11210 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
= 58 330
imp 11220 89
all 11221
spec 6758 193 1702
spec 430 1 1702
mp 430 11223 11224
= 113 127
imp 11226 89
all 11227
imp 11228 89
imp 807 186
imp 1892 11230
spec 10301 17 10302
spec 11231 112 11232
+ 193 5
= 11234 17
spec 599 5 1702
+ 6 17
= 11237 1
+ 51 13
+ 168 5
= 1 11240
= 11240 1
+ 3644 5
= 11243 1
+ 51 18
= 11245 372
refl 10155
law 11247
subst 11246 8 13 8907 11248
+ 3644 1
+ 51 25
= 11250 11251
spec 10694 5 10695
spec 11252 1 11253
subst 11244 10155 11239 11249 11254
= 11240 13
= 168 1
+ 5 51
spec 8042 51 8043
= 1 3672
= 3672 1
+ 5 0
s 11262
= 3680 193
add0 5
law 11265
refl 11263
law 11267
subst 11264 11262 5 11266 11268
addS 5 0
law 11270
subst 11261 11263 6 11269 11271
refl 11258
law 11273
subst 11260 11258 6 11272 11274
subst 11257 11258 8865 11259 11275
refl 7
law 11277
subst 11256 6 8865 11276 11278
subst 11242 10692 11239 11255 11279
subst 11241 7 11239 11280 11278
+ 372 5
spec 10694 1 10695
spec 10693 5 11283
= 11237 42
= 6 1
+ 1 51
spec 15 1 1702
spec 14 51 11288
= 1 11258
= 11258 1
+ 1 0
s 11292
= 11263 193
add0 1
law 11295
refl 11293
law 11297
subst 11294 11292 1 11296 11298
addS 1 0
law 11300
subst 11291 11293 193 11299 11301
refl 11287
law 11303
subst 11290 11287 193 11302 11304
subst 11286 11287 372 11289 11305
refl 11234
law 11307
subst 11285 193 372 11306 11308
subst 11238 11282 11239 11284 11309
subst 11238 11239 7 11281 11310
subst 11238 7 17 1702 11311
mp 11235 11236 11312
intro 11313
mp 601 11233 11314
mp 11229 11315 1702
mp 329 11225 11316
* 6912 5
s 10561
= 11318 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
* 5354 1
* 5353 5353
* 5353 11328
s 11329
= 11327 11330
imp 11331 89
all 11332
= 372 5353
imp 11334 89
all 11335
imp 11336 89
spec 529 558 1702
= 372 299
imp 11339 89
all 11340
imp 11341 89
imp 376 11342
imp 8226 11343
spec 442 168 1702
spec 11344 330 11345
mp 8222 11346 8257
mp 6805 11347 1702
mp 11337 11338 11348
* 736 843
s 11350
* 11351 5
s 10546
= 11352 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
* 298 17
* 298 6911
* 11361 11362
+ 11363 5
* 6912 11364
= 11365 11319
imp 11366 89
all 11367
imp 11368 89
* 296 5353
* 2961 11370
+ 11371 1
spec 11358 11372 1702
* 5354 11372
* 5985 11371
s 11375
= 11374 11376
spec 11367 11371 1702
= 11365 1
* 5354 11371
+ 11380 11327
* 6912 11363
+ 11382 11318
= 11383 1
+ 11380 11330
* 6911 6911
* 6911 11386
s 11387
+ 11382 11388
= 11389 1
* 690 11371
s 11391
+ 11380 11392
* 5923 11363
s 11394
+ 11382 11395
= 11396 1
+ 5354 690
* 11398 11371
s 11399
+ 6912 5923
* 11401 11363
s 11402
* 1 11363
s 11404
= 11403 11405
= 1 6014
= 6014 1
+ 296 168
* 11409 252
s 11410
+ 298 296
* 11412 696
s 11413
= 11414 1
+ 5353 690
s 11416
= 1 11401
+ 6912 1
+ 6911 1
s 11420
= 11419 11421
spec 11 5353 1702
spec 11422 690 11423
refl 11398
law 11425
subst 11418 11398 11417 11424 11426
= 11414 193
* 11412 1
+ 743 486
= 11429 11430
+ 736 5
* 11432 1
+ 7513 59
= 11433 11434
all 11435
spec 80 296 1702
spec 11436 168 11437
spec 11431 252 11438
refl 11411
law 11440
subst 11428 11410 11416 11439 11441
subst 11415 11417 11398 11427 11442
s 3467
= 6014 11444
+ 296 17
s 11446
= 1 11412
addS 296 17
law 11449
refl 11409
law 11451
subst 11448 11409 11447 11450 11452
= 736 193
+ 298 112
= 1 11455
refl 11446
law 11457
subst 11456 11446 127 1702 11458
refl 298
law 11460
subst 11454 127 11446 11459 11461
subst 8876 11447 11409 11453 11462
refl 5985
law 11464
subst 11445 298 11409 11463 11465
subst 11408 11411 11398 11443 11466
subst 11407 5985 11398 11467 11465
refl 11400
law 11469
subst 11406 11398 5985 11468 11470
+ 11380 11391
s 11472
+ 11382 11394
s 11474
= 11475 193
= 1 11402
* 11401 1
* 6912 1
* 5923 1
+ 11479 11480
= 11478 11481
+ 11351 5
* 11483 1
* 11351 1
+ 11485 59
= 11484 11486
all 11487
spec 80 5354 1702
spec 11488 690 11489
spec 11482 11371 11490
refl 11399
law 11492
subst 11477 11399 11472 11491 11493
refl 11473
law 11495
subst 11476 11472 11399 11494 11496
addS 11380 11391
law 11498
subst 11397 11473 11400 11497 11499
subst 11397 11400 11376 11471 11500
+ 11382 193
= 11389 11502
= 1 11394
= 11394 1
* 168 2961
* 252 11370
* 11506 11507
* 696 11362
* 1 11509
= 11510 11387
* 296 11361
= 1 11512
= 11512 1
* 168 5
* 296 11515
* 296 17
* 298 11517
= 11518 743
refl 11516
law 11520
subst 11519 11515 252 1702 11521
+ 11019 9320
+ 9344 11523
+ 5 11524
= 1 11518
= 11518 1
+ 5 9344
* 3646 11528
* 3702 9327
= 11530 1
+ 11528 11523
+ 9327 1
+ 17 10711
= 11533 11534
spec 8607 9344 8608
spec 11535 11523 11536
* 51 11528
* 112 11528
+ 11538 11539
* 51 9327
* 127 9327
+ 11541 11542
= 11543 1
+ 11528 11539
+ 9327 11542
= 11546 11533
= 11542 1
+ 9320 11019
+ 1 5103
= 10679 11550
spec 15 9320 1702
spec 11551 11019 11552
* 112 9344
+ 148 11554
* 127 9322
+ 146 11556
= 11557 1
+ 9320 11554
+ 5103 11556
= 11560 10679
= 11556 1
* 5 531
* 17 3285
= 11564 70
refl 11563
law 11566
subst 11565 531 9322 9725 11567
* 9320 17
* 5103 1
* 17 2805
= 11570 11571
spec 10747 112 10748
spec 11572 17 11573
* 148 17
* 146 112
= 11576 1109
refl 11575
law 11578
subst 11577 148 9320 10053 11579
= 1 11576
* 146 1
* 127 70
= 11582 11583
spec 3593 5 3594
spec 11584 17 11585
subst 11581 11575 11554 11586 11579
subst 11562 11575 11569 11580 11587
subst 11562 11569 11563 11574 11588
subst 11562 11563 11019 11568 11589
refl 11559
law 11591
subst 11561 11554 11019 11590 11592
+ 1 11556
= 11557 11594
refl 11555
law 11596
subst 11595 148 9320 10053 11597
subst 11558 11559 11549 11593 11598
* 127 25
+ 146 2805
= 11600 11601
* 330 8
+ 3589 2810
= 11603 11604
all 11605
spec 74 112 1702
spec 11606 5 11607
spec 11602 9344 11608
subst 11548 11555 11549 11599 11609
subst 11548 11549 11523 11553 11610
refl 11545
law 11612
subst 11547 11539 11523 11611 11613
+ 1 11542
= 11543 11615
= 11541 1
* 51 9344
+ 237 11618
+ 4407 10099
= 11620 1
+ 5 11618
+ 17 10099
= 11623 25
spec 56 9344 1702
refl 11622
law 11626
subst 11624 11618 9344 11625 11627
+ 1 10099
= 11620 11629
refl 11619
law 11631
subst 11630 237 5 10113 11632
subst 11621 11622 11528 11628 11633
spec 10120 9344 10126
subst 11617 11619 11528 11634 11635
refl 11540
law 11637
subst 11616 11538 11528 11636 11638
subst 11544 11545 11532 11614 11639
spec 10220 11528 10221
subst 11531 11540 11532 11640 11641
subst 11531 11532 11525 11537 11642
* 3646 11515
* 3702 11517
= 11645 10218
= 11517 1
* 3644 5
* 3646 17
= 11649 1
+ 237 69
+ 4407 531
= 11652 1
+ 5 69
+ 17 531
= 11655 25
refl 11654
law 11657
subst 11656 69 9344 10920 11658
= 11652 11044
refl 11651
law 11661
subst 11660 237 5 10113 11662
subst 11653 11654 11528 11659 11663
= 10200 10203
spec 8869 17 8870
spec 11665 5 11666
subst 11650 11651 11528 11664 11667
= 11517 4934
refl 11515
law 11670
subst 11669 168 3644 3692 11671
subst 11647 11648 11528 11668 11672
refl 11644
law 11674
subst 11646 11515 11528 11673 11675
* 1 11517
= 11518 11677
subst 11678 296 3646 9699 11521
subst 11527 11644 11529 11676 11679
subst 11527 11529 11525 11643 11680
subst 11526 11516 11525 11681 11521
+ 5 9320
* 3644 11683
+ 17 5103
* 3646 11685
= 11686 1
+ 9344 11019
+ 11683 11688
+ 9322 11118
+ 11685 11690
= 11691 1
+ 9320 11688
+ 5 11693
+ 5103 11690
+ 17 11695
= 11696 25
= 11695 1
+ 9344 11549
+ 5103 11118
+ 9322 11700
= 11701 10711
refl 11699
law 11703
subst 11702 11549 11523 11553 11704
+ 5103 10711
+ 9322 10679
= 11706 11707
+ 948 8
+ 948 1
+ 5 11710
= 11709 11711
all 11712
spec 34 9320 1702
spec 11713 9344 11714
spec 11708 11019 11715
subst 11698 11699 11524 11705 11716
refl 11694
law 11718
subst 11697 11693 11524 11717 11719
+ 11685 1
+ 17 10679
= 11721 11722
spec 8607 9320 8608
spec 11723 11688 11724
subst 11692 11694 11525 11720 11725
* 51 11683
* 17 11683
+ 11727 11728
* 51 11685
* 112 11685
+ 11730 11731
= 11732 1
+ 11683 11728
+ 11685 11731
= 11735 11721
= 11731 1
+ 69 11154
* 112 5103
+ 531 11739
= 11740 1
+ 9344 11154
+ 9322 11739
= 11743 10711
= 11739 1
* 9344 112
spec 10785 112 10786
* 531 127
= 11748 2722
refl 11164
law 11750
subst 11749 69 9344 10920 11751
= 1 11748
spec 11062 112 11063
subst 11753 11164 11154 11754 11751
subst 11745 11164 11746 11752 11755
subst 11745 11746 11019 11747 11756
refl 11742
law 11758
subst 11744 11154 11019 11757 11759
+ 1 11739
= 11740 11761
refl 11738
law 11763
subst 11762 69 9344 10920 11764
subst 11741 11742 11688 11760 11765
* 112 25
+ 531 444
= 11767 11768
spec 9538 5 9539
spec 11769 9320 11770
subst 11737 11738 11688 11766 11771
refl 11734
law 11773
subst 11736 11728 11688 11772 11774
+ 1 11731
= 11732 11776
= 11730 1
+ 237 10822
* 51 5103
+ 4407 11780
= 11781 1
+ 5 10822
+ 17 11780
= 11784 25
spec 56 9320 1702
refl 11783
law 11787
subst 11785 10822 9320 11786 11788
+ 1 11780
= 11781 11790
refl 11779
law 11792
subst 11791 237 5 10113 11793
subst 11782 11783 11683 11789 11794
spec 10120 9320 10126
subst 11778 11779 11683 11795 11796
refl 11729
law 11798
subst 11777 11727 11683 11797 11799
subst 11733 11734 11689 11775 11800
spec 11665 11683 11666
subst 11687 11729 11689 11801 11802
subst 11687 11689 11525 11726 11803
* 3644 2961
* 3646 11361
= 11806 10200
= 11361 1
* 3646 5
* 3702 17
= 11810 1
+ 237 148
+ 4407 146
= 11813 1
+ 5 148
+ 17 146
= 11816 25
refl 11815
law 11818
subst 11817 148 9320 10053 11819
+ 1 146
= 11813 11821
refl 11812
law 11823
subst 11822 237 5 10113 11824
subst 11814 11815 11683 11820 11825
spec 10220 5 10221
subst 11811 11812 11683 11826 11827
= 11361 4934
refl 2961
law 11830
subst 11829 296 3646 9699 11831
subst 11808 11809 11683 11828 11832
refl 11805
law 11834
subst 11807 2961 11683 11833 11835
* 1 11361
= 11512 11837
refl 11506
law 11839
subst 11838 168 3644 3692 11840
subst 11514 11805 11684 11836 11841
subst 11514 11684 11525 11804 11842
subst 11514 11525 11516 11682 11843
subst 11514 11516 5353 11522 11844
subst 11513 11506 5353 11845 11840
* 6911 1
= 11847 11387
= 1 11509
= 11509 1
* 252 296
* 11851 5353
* 696 298
* 11853 6911
* 1 6911
= 11854 11855
* 696 1
= 11857 3467
spec 66 252 1702
spec 11858 296 11859
refl 11852
law 11861
subst 11856 11851 5353 11860 11862
= 1 11854
* 11853 1
* 696 743
= 11865 11866
* 843 5
* 11868 1
* 843 59
= 11869 11870
all 11871
spec 86 252 1702
spec 11872 296 11873
spec 11867 5353 11874
subst 11864 11852 11507 11875 11862
subst 11850 11852 11328 11863 11876
refl 11507
law 11878
subst 11849 11507 11328 11877 11879
refl 11329
law 11881
subst 11848 11328 11507 11880 11882
subst 11511 5353 11506 11846 11883
* 11361 1
* 5923 11885
* 11512 11857
= 11886 11887
* 5969 59
* 843 1
* 299 11890
= 11889 11891
all 11892
* 4321 59
* 1082 70
= 11894 11895
all 11896
all 11897
spec 537 168 1702
spec 11898 252 11899
spec 11893 2961 11900
spec 11888 11370 11901
subst 11505 11508 11329 11884 11902
refl 11391
law 11904
subst 11504 11391 11329 11903 11905
refl 11385
law 11907
subst 11503 11329 11391 11906 11908
subst 11390 11393 11376 11501 11909
+ 11382 1
= 11383 11911
refl 11381
law 11913
subst 11912 11327 11330 1702 11914
subst 11384 11385 11376 11910 11915
+ 11363 1
* 6912 11917
+ 11382 11479
= 11918 11919
* 11351 8
+ 11352 11485
= 11921 11922
all 11923
spec 74 5354 1702
spec 11924 11371 11925
spec 11920 1 11926
subst 11379 11381 11376 11916 11927
mp 11377 11378 11928
intro 11929
mp 11369 11373 11930
intro 11931
mp 11360 1702 11932
intro 11933
gen 11934
mp 11333 11349 11935
intro 11936
dne 11937
mp 11326 1702 11938
intro 11939
gen 11940
mp 11222 11317 11941
intro 11942
dne 11943
mp 11219 1702 11944
intro 11945
gen 11946
mp 367 1702 11947
intro 11948
dne 11949
intro 11950
intro 11951
intro 11952
intro 11953
gen 11954
gen 11955
gen 11956
gen 11957
mp 579 11209 11958
intro 11959
* 3285 69
= 11961 1
* 112 83
* 112 69
* 127 11964
= 11965 1
* 112 9637
* 146 148
= 1 11968
spec 11584 70 11585
refl 533
law 11971
subst 11969 533 11967 11970 11972
= 11965 2805
= 11964 1
* 17 148
= 1 11976
= 11976 1
= 11976 70
refl 9637
law 11980
subst 11979 70 4934 10771 11981
subst 11978 11152 11015 11173 11982
subst 11977 9637 11015 11983 11981
* 17 64
= 11554 1
* 1 69
= 11563 59
refl 11987
law 11989
subst 11988 69 9344 10920 11990
* 4934 5
spec 10763 5 10764
* 70 5
= 11575 4934
refl 11994
law 11996
subst 11995 70 4934 10771 11997
= 1 11575
spec 10746 5 10776
subst 11999 11994 11985 12000 11997
subst 11986 11994 11992 11998 12001
subst 11986 11992 11987 11993 12002
subst 11986 11987 11015 11991 12003
= 11964 444
refl 83
law 12006
subst 12005 59 64 10739 12007
subst 11975 11985 11015 12004 12008
subst 11975 11015 9637 11984 12009
refl 11963
law 12011
subst 11974 83 9637 12010 12012
subst 11966 11967 533 11973 12013
spec 10033 59 10034
subst 11962 11963 533 12014 12015
gen 12016
gen 12017
gen 12018
gen 12019
mp 538 11960 12020
intro 12021
spec 520 1 1702
mp 376 12023 1702
* 168 1
* 17 10645
s 12026
= 12025 12027
imp 12028 89
all 12029
imp 12030 89
s 59
* 6 12032
= 12033 524
spec 12029 12032 1702
s 64
* 193 12036
* 1 1
* 1 12038
s 12039
= 12037 12040
subst 2759 5 193 1702 2767
* 6 5
s 12043
* 5600 12044
= 12045 1
+ 12038 12039
+ 12038 12047
+ 12038 12048
+ 1 12049
+ 1 12050
+ 1 12051
+ 51 12052
+ 51 12053
* 193 193
* 193 12055
s 12056
* 6 6
* 6 12058
s 12059
= 1 12060
= 12060 1
+ 12053 51
+ 522 523
+ 522 12064
+ 522 12065
+ 5 12066
+ 5 12067
+ 5 12068
+ 51 12069
+ 12070 51
= 12071 1
+ 12052 51
+ 51 12073
+ 12069 51
+ 51 12075
= 12076 372
= 12075 1
+ 51 12051
+ 1 12079
spec 10156 12051 10158
+ 12051 51
+ 1 12082
+ 12068 51
+ 5 12084
= 12085 8
= 12084 1
+ 51 12050
+ 1 12088
spec 10156 12050 10158
+ 12050 51
+ 1 12091
+ 12067 51
+ 5 12093
= 12094 8
= 12093 1
+ 51 12049
+ 1 12097
spec 10156 12049 10158
+ 12049 51
+ 1 12100
+ 12066 51
+ 5 12102
= 12103 8
= 12102 1
+ 51 12048
+ 12038 12106
+ 522 372
+ 522 1
+ 51 12109
= 12108 12110
+ 10645 8
+ 10645 1
+ 5 12113
= 12112 12114
all 12115
spec 34 12038 1702
spec 12116 51 12117
spec 12111 12048 12118
+ 12048 51
+ 12038 12120
+ 12065 51
+ 522 12122
= 12123 12109
= 12122 1
+ 51 12047
+ 12038 12126
spec 12111 12047 12118
+ 12047 51
+ 12038 12129
+ 12064 51
+ 522 12131
= 12132 12109
= 12131 1
+ 51 12039
+ 12038 12135
spec 12111 12039 12118
+ 12039 51
+ 12038 12138
+ 523 51
+ 522 12140
= 12141 12109
+ 523 1
+ 1 523
= 12143 12144
spec 15 12039 1702
spec 12145 51 12146
refl 12139
law 12148
subst 12142 12138 12135 12147 12149
+ 12064 1
+ 522 12143
= 12151 12152
+ 10645 5
+ 12154 1
= 12155 12112
all 12156
spec 23 12038 1702
spec 12157 12039 12158
spec 12153 51 12159
subst 12134 12139 12136 12150 12160
subst 12134 12136 12126 12137 12161
refl 12130
law 12163
subst 12133 12129 12126 12162 12164
+ 12065 1
+ 522 12151
= 12166 12167
spec 12157 12047 12158
spec 12168 51 12169
subst 12125 12130 12127 12165 12170
subst 12125 12127 12106 12128 12171
refl 12121
law 12173
subst 12124 12120 12106 12172 12174
+ 12066 1
+ 522 12166
= 12176 12177
spec 12157 12048 12158
spec 12178 51 12179
subst 12105 12121 12107 12175 12180
subst 12105 12107 12097 12119 12181
refl 12101
law 12183
subst 12104 12100 12097 12182 12184
+ 12067 1
+ 5 12176
= 12186 12187
spec 22 12049 8650
spec 12188 51 12189
subst 12096 12101 12098 12185 12190
subst 12096 12098 12088 12099 12191
refl 12092
law 12193
subst 12095 12091 12088 12192 12194
+ 12068 1
+ 5 12186
= 12196 12197
spec 22 12050 8650
spec 12198 51 12199
subst 12087 12092 12089 12195 12200
subst 12087 12089 12079 12090 12201
refl 12083
law 12203
subst 12086 12082 12079 12202 12204
+ 12069 1
+ 5 12196
= 12206 12207
spec 22 12051 8650
spec 12208 51 12209
subst 12078 12083 12080 12205 12210
subst 12078 12080 12053 12081 12211
refl 12074
law 12213
subst 12077 12073 12053 12212 12214
+ 12070 1
+ 51 12206
= 12216 12217
spec 10694 12052 10695
spec 12218 51 12219
subst 12072 12074 12054 12215 12220
s 12053
= 1 12071
+ 12053 0
s 12224
+ 12070 0
s 12226
= 12227 193
add0 12053
law 12229
refl 12225
law 12231
subst 12228 12224 12053 12230 12232
addS 12053 0
law 12234
subst 12072 12225 12222 12233 12235
refl 12063
law 12237
subst 12223 12063 12222 12236 12238
= 12060 193
= 12059 1
+ 1 12038
+ 1 12242
+ 51 12243
* 372 12244
+ 5 522
+ 5 12246
+ 51 12247
* 8865 12248
= 12249 1
+ 1 12048
+ 12244 12251
+ 5 12065
+ 12248 12253
= 12254 1
+ 12243 12251
+ 51 12256
+ 12247 12253
+ 51 12258
= 12259 372
= 12258 1
+ 12242 12251
+ 1 12262
+ 12246 12253
+ 5 12264
= 12265 8
= 12264 1
+ 12038 12251
+ 1 12268
+ 522 12253
+ 5 12270
= 12271 8
+ 522 8
+ 5 12109
= 12273 12274
spec 12116 1 12117
spec 12275 12048 12276
refl 12269
law 12278
subst 12272 12268 12050 12277 12279
+ 12246 1
= 12281 12274
spec 22 12038 8650
spec 12282 12251 12283
subst 12267 12269 12051 12280 12284
refl 12263
law 12286
subst 12266 12262 12051 12285 12287
+ 12247 1
+ 5 12281
= 12289 12290
spec 22 12242 8650
spec 12291 12251 12292
subst 12261 12263 12052 12288 12293
refl 12257
law 12295
subst 12260 12256 12052 12294 12296
+ 12248 1
+ 51 12289
= 12298 12299
spec 10694 12243 10695
spec 12300 12251 12301
subst 12255 12257 12053 12297 12302
* 51 12244
* 1 12244
+ 12304 12305
* 51 12248
* 5 12248
+ 12307 12308
= 12309 1
+ 12244 12305
+ 12248 12308
= 12312 12298
= 12308 1
* 1 12243
+ 52 12315
* 5 12247
+ 8701 12317
= 12318 1
+ 1 12315
+ 5 12317
= 12321 8
= 12317 1
* 1 12242
+ 12038 12324
* 5 12246
+ 522 12326
= 12327 12109
* 5 8
+ 522 59
= 12329 12330
spec 73 1 8754
spec 12331 12038 12332
refl 12325
law 12334
subst 12328 12324 12047 12333 12335
spec 12331 12242 12332
subst 12323 12325 12048 12336 12337
refl 12320
law 12339
subst 12322 12315 12048 12338 12340
+ 1 12317
= 12318 12342
refl 12316
law 12344
subst 12343 52 1 8762 12345
subst 12319 12320 12251 12341 12346
spec 8769 12243 8770
subst 12314 12316 12251 12347 12348
refl 12311
law 12350
subst 12313 12305 12251 12349 12351
+ 1 12308
= 12309 12353
= 12307 1
* 51 12243
+ 10819 12356
* 51 12247
+ 10819 12358
= 12359 1
+ 51 12356
+ 51 12358
= 12362 372
= 12358 1
* 51 12242
+ 55 12365
* 51 12246
+ 237 12367
= 12368 1
+ 1 12365
+ 5 12367
= 12371 8
= 12367 1
* 51 12038
+ 55 12374
* 51 522
+ 237 12376
= 12377 1
+ 1 12374
+ 5 12376
= 12380 8
spec 56 12038 1702
refl 12379
law 12383
subst 12381 12374 12038 12382 12384
+ 1 12376
= 12377 12386
refl 12375
law 12388
subst 12387 55 1 9251 12389
subst 12378 12379 12242 12385 12390
spec 10124 1 10125
spec 10123 12038 12392
subst 12373 12375 12242 12391 12393
refl 12370
law 12395
subst 12372 12365 12242 12394 12396
+ 1 12367
= 12368 12398
refl 12366
law 12400
subst 12399 55 1 9251 12401
subst 12369 12370 12243 12397 12402
spec 10123 12242 12392
subst 12364 12366 12243 12403 12404
refl 12361
law 12406
subst 12363 12356 12243 12405 12407
+ 1 12358
= 12359 12409
refl 12357
law 12411
subst 12410 10819 51 10834 12412
subst 12360 12361 12244 12408 12413
spec 10841 12243 10842
subst 12355 12357 12244 12414 12415
refl 12306
law 12417
subst 12354 12304 12244 12416 12418
subst 12310 12311 12252 12352 12419
spec 8869 1 8870
spec 8868 12244 12421
subst 12250 12306 12252 12420 12422
subst 12250 12252 12053 12303 12423
* 372 12055
* 8865 12058
= 12426 8866
= 12058 1
* 372 372
* 8865 8865
= 12430 1
+ 372 12242
spec 10693 12242 11283
* 1 372
+ 10839 12434
* 51 8865
* 5 8865
+ 12436 12437
= 12438 1
+ 372 12434
+ 8865 12437
= 12441 10692
= 12437 1
+ 52 12038
+ 8701 522
+ 1 522
= 12445 12446
refl 12444
law 12448
subst 12447 52 1 8762 12449
spec 8769 1 8770
subst 12443 12444 12242 12450 12451
refl 12440
law 12453
subst 12442 12434 12242 12452 12454
+ 1 12437
= 12438 12456
= 12436 1
+ 10819 237
= 12459 1
+ 51 55
+ 51 237
= 12462 372
refl 12461
law 12464
subst 12463 55 1 9251 12465
+ 1 237
= 12459 12467
refl 10840
law 12469
subst 12468 10819 51 10834 12470
subst 12460 12461 372 12466 12471
spec 10841 1 10842
subst 12458 10840 372 12472 12473
refl 12435
law 12475
subst 12457 10839 372 12474 12476
subst 12439 12440 12432 12455 12477
spec 8868 372 12421
subst 12431 12435 12432 12478 12479
subst 12431 12432 12244 12433 12480
* 372 193
* 8865 6
= 12483 8866
refl 12482
law 12485
subst 12484 193 372 11306 12486
* 1 6
= 12058 12488
refl 12055
law 12490
subst 12489 193 372 11306 12491
subst 12428 12482 12429 12487 12492
subst 12428 12429 12244 12481 12493
refl 12425
law 12495
subst 12427 12055 12244 12494 12496
* 1 12058
= 12059 12498
refl 12056
law 12500
subst 12499 193 372 11306 12501
subst 12241 12425 12245 12497 12502
subst 12241 12245 12053 12424 12503
refl 12057
law 12505
subst 12240 12056 12053 12504 12506
subst 12062 12222 12063 12239 12507
subst 12062 12063 12054 12221 12508
subst 12061 12057 12054 12509 12506
+ 51 372
+ 51 12242
* 12511 12512
+ 51 8865
+ 51 12246
* 12514 12515
= 12516 1
+ 1 12251
+ 51 12518
+ 12512 12519
+ 5 12253
+ 51 12521
+ 12515 12522
= 12523 1
+ 12242 12519
+ 51 12525
+ 12246 12522
+ 51 12527
= 12528 372
= 12527 1
+ 12038 12519
+ 1 12531
+ 522 12522
+ 5 12533
= 12534 8
= 12533 1
+ 12038 12518
+ 51 12537
+ 522 12521
+ 51 12539
= 12540 372
= 12539 1
spec 12275 12251 12276
subst 12542 12269 12051 12280 12543
refl 12538
law 12545
subst 12541 12537 12051 12544 12546
spec 12111 12518 12118
subst 12536 12538 12079 12547 12548
refl 12532
law 12550
subst 12535 12531 12079 12549 12551
spec 12282 12519 12283
subst 12530 12532 12080 12552 12553
subst 12530 12080 12053 12081 12554
refl 12526
law 12556
subst 12529 12525 12053 12555 12557
+ 12515 1
+ 51 12281
= 12559 12560
spec 10694 12242 10695
spec 12561 12519 12562
subst 12524 12526 12054 12558 12563
* 51 12512
* 372 12512
+ 12565 12566
* 51 12515
* 8865 12515
+ 12568 12569
= 12570 1
+ 12512 12566
+ 12515 12569
= 12573 12559
= 12569 1
+ 1 12047
+ 12512 12576
+ 5 12064
+ 12515 12578
= 12579 1
+ 12242 12576
+ 51 12581
+ 12246 12578
+ 51 12583
= 12584 372
= 12583 1
+ 12038 12576
+ 1 12587
+ 522 12578
+ 5 12589
= 12590 8
spec 12275 12047 12276
refl 12588
law 12593
subst 12591 12587 12251 12592 12594
spec 12282 12576 12283
subst 12586 12588 12518 12595 12596
refl 12582
law 12598
subst 12585 12581 12518 12597 12599
spec 12561 12576 12562
subst 12580 12582 12519 12600 12601
* 1 12512
+ 12565 12603
* 5 12515
+ 12568 12605
= 12606 1
+ 12512 12603
+ 12515 12605
= 12609 12559
= 12605 1
+ 52 12324
+ 8701 12326
= 12613 1
+ 1 12324
+ 5 12326
= 12616 8
refl 12615
law 12618
subst 12617 12324 12047 12333 12619
+ 1 12326
= 12613 12621
refl 12612
law 12623
subst 12622 52 1 8762 12624
subst 12614 12615 12576 12620 12625
spec 8769 12242 8770
subst 12611 12612 12576 12626 12627
refl 12608
law 12629
subst 12610 12603 12576 12628 12630
+ 1 12605
= 12606 12632
= 12568 1
+ 10819 12365
+ 10819 12367
= 12636 1
+ 51 12365
+ 51 12367
= 12639 372
refl 12638
law 12641
subst 12640 12365 12242 12394 12642
= 12636 12398
refl 12635
law 12645
subst 12644 10819 51 10834 12646
subst 12637 12638 12512 12643 12647
spec 10841 12242 10842
subst 12634 12635 12512 12648 12649
refl 12604
law 12651
subst 12633 12565 12512 12650 12652
subst 12607 12608 12577 12631 12653
spec 8868 12512 12421
subst 12575 12604 12577 12654 12655
subst 12575 12577 12519 12602 12656
refl 12572
law 12658
subst 12574 12566 12519 12657 12659
+ 1 12569
= 12570 12661
refl 12567
law 12663
subst 12662 12565 12512 12650 12664
subst 12571 12572 12520 12660 12665
* 12514 1
+ 55 8866
= 12667 12668
spec 8869 372 8870
spec 12669 12512 12670
subst 12517 12567 12520 12666 12671
subst 12517 12520 12054 12564 12672
* 193 1
s 12674
* 12511 12675
* 12514 12044
= 12677 12667
= 12044 1
+ 12242 51
+ 12246 51
= 12681 1
+ 51 12038
+ 1 12683
spec 10156 12038 10158
+ 12038 51
+ 1 12686
+ 522 51
+ 5 12688
= 12689 8
= 12109 12446
spec 15 12038 1702
spec 12691 51 12692
refl 12687
law 12694
subst 12690 12686 12683 12693 12695
spec 12282 51 12283
subst 12682 12687 12684 12696 12697
subst 12682 12684 12512 12685 12698
s 12242
= 1 12681
+ 12242 0
s 12702
+ 12246 0
s 12704
= 12705 193
add0 12242
law 12707
refl 12703
law 12709
subst 12706 12702 12242 12708 12710
addS 12242 0
law 12712
subst 12682 12703 12700 12711 12713
refl 12680
law 12715
subst 12701 12680 12700 12714 12716
= 12044 193
= 12043 1
* 372 1
* 8865 5
= 12721 1
+ 55 12038
+ 237 522
= 12724 12446
refl 12723
law 12726
subst 12725 55 1 9251 12727
spec 8868 1 12421
subst 12722 12723 12242 12728 12729
= 12043 64
refl 12674
law 12732
subst 12731 193 372 11306 12733
subst 12719 12720 12242 12730 12734
refl 12675
law 12736
subst 12718 12674 12242 12735 12737
subst 12679 12700 12680 12717 12738
subst 12679 12680 12512 12699 12739
refl 12676
law 12741
subst 12678 12675 12512 12740 12742
* 1 12044
= 12045 12744
s 193
= 5600 1
+ 372 51
+ 8865 51
= 12749 1
+ 51 11287
+ 51 11258
= 12752 372
refl 12751
law 12754
subst 12753 11287 372 11289 12755
spec 10693 51 11283
subst 12750 12751 12511 12756 12757
s 372
= 1 12749
+ 372 0
s 12761
+ 8865 0
s 12763
= 12764 193
add0 372
law 12766
refl 12762
law 12768
subst 12765 12761 372 12767 12769
addS 372 0
law 12771
subst 12750 12762 12759 12770 12772
refl 12748
law 12774
subst 12760 12748 12759 12773 12775
= 5600 193
refl 12746
law 12778
subst 12777 193 372 11306 12779
subst 12747 12759 12748 12776 12780
subst 12747 12748 12511 12758 12781
* 12746 12675
refl 12783
law 12784
subst 12745 12746 12511 12782 12785
subst 12046 12676 12513 12743 12786
subst 12046 12513 12054 12673 12787
subst 12046 12054 12057 12510 12788
subst 12041 193 5 12042 12789
mp 12034 12035 12790
intro 12791
mp 12031 1702 12792
intro 12793
gen 12794
mp 196 12024 12795
intro 12796
dne 12797
intro 12798
gen 12799
mp 530 12022 12800
intro 12801
spec 198 1 1702
mp 376 2628 1702
mp 2624 12804 2638
intro 12805
mp 192 12803 12806
intro 12807
gen 12808
mp 521 12802 12809
intro 12810
imp 508 89
all 12812
= 7305 17
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 788 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
* 193 5
spec 498 12824 1702
spec 12823 17 12825
imp 796 89
all 12827
imp 12828 89
spec 12827 1 1702
imp 7312 796
* 559 1
+ 12832 5
= 12833 252
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 5068 12838
imp 12839 89
imp 12840 5077
all 12841
= 501 696
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 262 12847
imp 12848 89
= 696 264
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 262 12854
imp 12855 89
imp 12849 12856
all 12857
all 12858
spec 512 112 1702
spec 12859 17 12860
spec 12842 5 12861
spec 12831 1 12862
mp 508 12863 1702
mp 271 12830 12864
intro 12865
mp 12829 1702 12866
intro 12867
gen 12868
mp 12813 12826 12869
intro 12870
dne 12871
gen 12872
gen 12873
gen 12874
mp 519 12811 12875
intro 12876
mp 507 1702 7451
intro 12878
dne 12879
mp 262 1702 12880
mp 505 1702 1702
intro 12882
intro 12883
mp 507 1702 12884
intro 12885
dne 12886
spec 642 1 1702
= 330 1
= 1 7464
subst 12890 501 127 1702 7475
subst 12889 501 264 7476 12891
mp 265 12888 12892
intro 12893
mp 644 1702 12894
intro 12895
gen 12896
mp 504 12887 12897
intro 12898
dne 12899
mp 268 12881 12900
intro 12901
intro 12902
gen 12903
gen 12904
gen 12905
gen 12906
mp 513 12877 12907
intro 12908
= 487 168
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 485 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 497 12919
all 12920
= 7 168
imp 12922 89
all 12923
imp 12924 89
+ 12025 5
= 12926 0
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
ind 497
+ 58 0
= 12938 0
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 430 12943
imp 12944 89
spec 12934 0 1702
mp 430 1702 11224
* 193 0
+ 12948 0
= 12949 0
spec 12940 0 1702
* 6 0
+ 12952 0
= 12953 1
mul0 193
law 12955
add0 12948
law 12957
subst 12954 12948 0 12956 12958
mp 12950 12951 12959
intro 12960
mp 12942 12947 12961
intro 12962
mp 12945 12946 12963
intro 12964
mp 12936 12937 12965
+ 743 5
= 12967 296
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 10324 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
mp 491 1702 1702
intro 12978
intro 12979
mp 493 1702 12980
intro 12981
dne 12982
+ 7513 5
= 12984 298
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 10407 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
= 6 296
imp 12995 89
= 5292 298
imp 12997 89
all 12998
imp 12999 89
+ 743 168
= 13001 296
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 13000 13006
imp 13007 89
spec 12992 6 1702
imp 11257 89
= 5297 5
imp 13011 89
all 13012
imp 13013 89
imp 13010 13014
imp 4514 13015
spec 210 6 1702
spec 13016 296 13017
mp 6630 13018 1702
mp 12996 13019 1702
mp 13000 1702 13020
+ 486 6
= 13022 168
spec 13003 1 1702
+ 299 168
= 13025 1
s 487
s 7497
= 13028 193
refl 13027
law 13030
subst 13029 487 17 1702 13031
addS 486 5
law 13033
subst 13026 13027 168 13032 13034
mp 13023 13024 13035
intro 13036
mp 13005 13021 13037
intro 13038
mp 13008 13009 13039
intro 13040
mp 12994 1702 13041
intro 13042
+ 743 0
= 13044 296
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 8226 13049
imp 13050 89
spec 12992 0 1702
spec 430 112 1702
mp 8226 1702 13053
* 296 193
+ 13055 0
= 13056 168
spec 13046 193 1702
+ 7940 0
= 13059 1
+ 486 296
= 7781 1
+ 64 1
+ 64 168
= 13063 13064
= 1 298
subst 2214 6 296 1702 2216
refl 296
law 13068
subst 13066 296 6 13067 13069
+ 58 6
refl 13071
law 13072
subst 13065 6 296 13070 13073
subst 13062 13022 168 13035 13074
mulS 296 1
law 13076
add0 13055
law 13078
subst 13060 13055 13061 13077 13079
subst 13060 13061 168 13075 13080
mp 13057 13058 13081
intro 13082
mp 13048 13054 13083
intro 13084
mp 13051 13052 13085
intro 13086
mp 12994 1702 13087
intro 13088
mp 12996 13043 13089
intro 13090
dne 13091
mp 12994 1702 13092
intro 13093
gen 13094
mp 490 12983 13095
intro 13096
dne 13097
intro 13098
mp 493 1702 7671
intro 13100
dne 13101
mp 485 13099 13102
mp 12977 1702 13103
intro 13104
gen 13105
mp 496 1702 13106
intro 13107
dne 13108
intro 13109
gen 13110
mp 12921 12966 13111
gen 13112
mp 499 12909 13113
intro 13114
= 8 296
imp 13116 89
all 13117
imp 13118 89
imp 13119 467
imp 376 13120
all 13121
imp 13122 471
imp 13123 89
imp 13124 89
imp 376 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 479 13130
all 13131
= 8 0
imp 13133 89
all 13134
imp 13135 89
imp 13136 467
imp 376 13137
all 13138
imp 13139 200
imp 13140 89
imp 13141 89
imp 376 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
ind 479
= 59 168
imp 13149 89
all 13150
imp 13151 89
imp 13136 13152
imp 376 13153
all 13154
imp 102 89
imp 13155 13156
imp 13157 89
imp 13158 89
imp 430 13159
imp 13160 89
spec 13145 193 1702
= 372 0
imp 13163 89
all 13164
imp 13165 89
spec 181 0 1702
spec 2202 1 2203
spec 2201 0 13168
mp 376 13169 1702
mp 13136 13170 1702
mp 13166 13167 13171
intro 13172
dne 13173
intro 13174
intro 13175
gen 13176
mp 13155 1702 13177
mp 102 13178 7287
intro 13179
mp 13158 12947 13180
intro 13181
mp 13161 13162 13182
intro 13183
mp 13147 13148 13184
= 8 298
imp 13186 89
all 13187
imp 13188 89
imp 13189 467
imp 376 13190
all 13191
imp 807 89
imp 13192 13193
imp 13194 89
imp 13195 89
imp 376 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
* 5 168
= 372 13202
imp 13203 89
all 13204
imp 13205 89
* 17 296
= 59 13207
imp 13208 89
all 13209
imp 13210 89
imp 13119 13211
imp 376 13212
all 13213
= 113 13202
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13214 13219
imp 13220 89
imp 13221 89
imp 13206 13222
imp 13223 89
spec 13199 12488 1702
= 372 168
imp 13226 89
all 13227
imp 13228 89
spec 441 6 2769
mp 376 13230 1702
spec 430 5 1702
mp 13229 13231 13232
mp 13206 1702 13233
imp 2214 89
= 70 112
imp 13236 89
all 13237
imp 13238 89
= 70 148
imp 13240 89
all 13241
imp 13242 89
imp 13239 13243
spec 455 1 1702
spec 454 5 13245
spec 13244 168 13246
imp 546 594
imp 376 13248
spec 13249 1 1702
mp 376 13250 1702
spec 457 17 10527
spec 209 168 10525
mp 13119 13253 1702
mp 13235 13254 1702
mp 485 13252 13255
mp 463 13251 13256
mp 467 13247 13257
mp 13211 1702 13258
intro 13259
= 64 13202
spec 13209 5 1702
= 4934 13207
subst 2635 1 168 1702 2637
* 1 296
= 486 13265
spec 66 168 1702
spec 13266 5 13267
subst 13263 168 1 13264 13268
mp 13261 13262 13269
intro 13270
mp 13211 1702 13271
intro 13272
mp 13235 13260 13273
intro 13274
dne 13275
intro 13276
intro 13277
gen 13278
mp 13214 1702 13279
= 8 13202
imp 13281 89
all 13282
imp 13283 89
spec 6428 1 6429
spec 8175 12488 13285
mp 121 13286 1702
spec 382 1 1702
spec 381 6 13288
mp 13229 13289 13232
mp 13284 13287 13290
mp 13218 13280 13291
intro 13292
mp 13221 13234 13293
intro 13294
mp 13224 13225 13295
intro 13296
intro 13297
mp 121 1702 1702
intro 13299
intro 13300
mp 472 1702 13301
intro 13302
dne 13303
mp 121 13298 13304
intro 13305
mp 470 1702 1702
intro 13307
intro 13308
mp 472 1702 13309
intro 13310
dne 13311
mp 470 13306 13312
intro 13313
mp 473 1702 1702
intro 13315
intro 13316
mp 475 1702 13317
intro 13318
dne 13319
mp 473 13314 13320
intro 13321
mp 475 1702 6596
intro 13323
dne 13324
mp 376 13322 13325
intro 13326
mp 476 13327 1702
mp 13201 1702 13328
intro 13329
gen 13330
mp 478 1702 13331
intro 13332
dne 13333
intro 13334
gen 13335
mp 13132 13185 13336
gen 13337
mp 481 13115 13338
intro 13339
+ 3672 1
= 13341 11258
imp 13342 89
all 13343
imp 13344 89
= 3727 18
imp 13346 89
all 13347
imp 13348 89
imp 13349 1535
all 13350
spec 166 5 1702
spec 13351 1 13352
spec 164 51 13353
= 169 11258
imp 13355 89
all 13356
imp 13357 89
= 13341 168
imp 13359 89
all 13360
imp 13361 89
+ 3677 1
= 13363 296
imp 13364 89
all 13365
imp 13366 89
= 13363 5
imp 13368 89
all 13369
imp 13370 89
imp 4514 13371
imp 13367 13372
+ 3714 1
= 13374 17
imp 13375 89
all 13376
imp 13377 89
= 13374 5
imp 13379 89
all 13380
imp 13381 89
imp 108 13382
imp 13378 13383
all 13384
spec 125 11258 1702
spec 13385 6 13386
spec 13373 11287 13387
= 11258 6
imp 11261 13371
spec 110 11258 1702
spec 13390 6 13391
subst 2214 6 8865 11276 2216
subst 11261 8865 6 13393 11259
mp 13389 13392 13394
mp 13362 13388 13395
= 7 11258
imp 13397 89
all 13398
imp 13399 89
= 297 168
imp 13401 89
all 13402
imp 13403 89
imp 186 4514
imp 13404 13405
spec 4527 193 4528
spec 13406 11287 13407
mp 173 13408 1702
= 193 11287
imp 11286 186
spec 110 193 1702
spec 13411 11287 13412
subst 11290 11287 372 11289 11304
subst 11286 372 11287 13414 11306
mp 13410 13413 13415
mp 13400 13409 13416
mp 13358 13396 13417
mp 13345 13354 13418
intro 13419
gen 13420
gen 13421
mp 459 13340 13422
intro 13423
= 2805 531
imp 13425 89
all 13426
imp 13427 89
* 112 64
= 13429 69
spec 13426 64 1702
* 127 9344
= 13432 1
* 444 5
* 2894 17
= 13435 4934
refl 13434
law 13437
subst 13436 444 17 1702 13438
= 1 13435
spec 3588 5 3595
subst 13440 13434 13429 13441 13438
subst 13433 13434 69 13439 13442
mp 13430 13431 13443
intro 13444
mp 13428 1702 13445
intro 13446
gen 13447
mp 447 1702 13448
intro 13449
dne 13450
intro 13451
gen 13452
gen 13453
gen 13454
mp 456 13424 13455
intro 13456
+ 10819 1
= 13458 69
imp 13459 89
all 13460
imp 13461 89
= 372 10819
imp 13463 89
all 13464
imp 13465 89
= 13458 5
imp 13467 89
all 13468
imp 13469 89
imp 13470 376
imp 13466 13471
spec 2202 10819 2203
spec 13472 59 13473
= 51 10819
= 51 1
imp 13476 376
spec 110 51 1702
spec 13477 10819 13478
= 1 10819
refl 10819
law 13481
subst 13480 10819 51 10834 13482
mp 13475 13479 13483
mp 13466 13474 13484
= 13458 148
imp 13486 89
all 13487
imp 13488 89
imp 376 13489
imp 671 13490
= 8237 2894
imp 13492 89
all 13493
imp 13494 89
imp 108 13495
imp 542 13496
all 13497
spec 8252 5 8253
spec 13498 51 13499
spec 13491 1 13500
mp 435 13501 1702
mp 376 13502 1702
mp 13462 13485 13503
intro 13504
intro 13505
gen 13506
gen 13507
mp 443 13457 13508
intro 13509
imp 97 430
spec 175 0 1702
spec 13511 1 13512
mp 97 13513 10306
gen 13514
mp 431 13510 13515
intro 13516
= 51 244
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 242 13522
imp 13523 89
= 51 264
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 262 13529
imp 13530 89
s 3571
+ 13532 1
= 13533 278
imp 13534 89
all 13535
imp 13536 89
+ 283 3571
= 51 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13531 13545
imp 395 13546
all 13547
all 13548
imp 13524 89
imp 13549 13550
imp 13551 89
imp 13552 89
imp 13524 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
spec 423 51 1702
s 10819
= 217 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 51
= 51 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
* 168 51
s 13574
= 7 13575
imp 13576 89
all 13577
imp 13578 89
* 1 13575
+ 13580 5
= 51 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13579 13586
imp 13587 89
s 9320
+ 13589 1
* 276 51
s 13591
= 13590 13592
imp 13593 89
all 13594
imp 13595 89
* 1 13592
+ 13597 9320
= 51 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
imp 13588 13605
imp 395 13606
all 13607
all 13608
imp 13573 89
imp 13609 13610
imp 13611 89
imp 13612 89
imp 13573 13613
imp 13614 89
spec 13556 51 1702
+ 216 0
= 13617 13560
spec 13562 0 1702
= 13617 1
+ 51 51
= 1 13560
= 13560 1
= 1 13621
= 13621 1
+ 51 0
s 13626
= 13627 193
add0 51
law 13629
refl 13627
law 13631
subst 13628 13626 51 13630 13632
addS 51 0
law 13634
subst 13625 13627 216 13633 13635
refl 13621
law 13637
subst 13624 13621 216 13636 13638
= 13560 193
refl 13560
law 13641
subst 13640 10819 51 10834 13642
subst 13623 216 13621 13639 13643
subst 13622 13560 13621 13644 13642
+ 13621 0
add0 13621
law 13647
= 13617 11292
refl 13617
law 13650
subst 13649 216 13621 13639 13651
subst 13620 13646 13621 13648 13652
subst 13620 13621 13560 13645 13653
mp 13618 13619 13654
intro 13655
mp 13564 1702 13656
* 0 13560
+ 13658 51
= 51 13659
spec 13568 0 1702
= 1 13659
= 13659 1
+ 0 51
spec 3 51 1702
= 13659 11287
= 13658 1
* 0 13621
spec 49 13621 1702
= 13658 48
refl 13658
law 13671
subst 13670 13560 13621 13644 13672
subst 13667 13668 0 13669 13673
refl 13659
law 13675
subst 13666 13658 0 13674 13676
subst 13663 13664 51 13665 13677
subst 13662 13659 51 13678 13676
mp 13660 13661 13679
intro 13680
mp 13570 13657 13681
intro 13682
mp 13573 1702 13683
mp 13609 1702 6686
mp 13573 13685 13683
intro 13686
mp 13612 13684 13687
intro 13688
mp 13615 13616 13689
intro 13690
mp 13558 13559 13691
intro 13692
gen 13693
mp 426 13517 13694
intro 13695
+ 148 1
= 13697 17
imp 13698 89
all 13699
imp 13700 89
= 113 148
imp 13702 89
all 13703
imp 13704 89
= 128 146
imp 13706 89
all 13707
imp 13708 89
= 147 5
imp 13710 89
all 13711
imp 13712 89
imp 13713 807
imp 13709 13714
spec 6428 70 6429
spec 13715 5 13716
= 128 2894
imp 13718 89
all 13719
imp 13720 89
imp 376 13721
spec 382 17 1702
spec 13722 1 13723
imp 2625 376
imp 97 13725
spec 210 0 1702
spec 13726 1 13727
mp 97 13728 10306
refl 0
law 13730
subst 191 0 1 1702 13731
mp 191 1702 13732
intro 13733
mp 2625 13729 13734
mp 376 13724 13735
mp 13705 13717 13736
= 148 1
imp 13738 13713
spec 110 70 1702
spec 13739 5 13740
mp 384 13741 1702
mp 13701 13737 13742
intro 13743
* 17 0
mul0 17
law 13746
= 148 444
refl 70
law 13749
subst 13748 1 0 1702 13750
subst 13738 13745 0 13747 13751
= 1 148
subst 13753 70 5 1702 13750
subst 4026 70 0 13752 13754
mp 1383 1702 13755
intro 13756
mp 192 13744 13757
mp 117 1702 13758
intro 13759
gen 13760
mp 386 1702 13761
intro 13762
dne 13763
intro 13764
intro 13765
gen 13766
gen 13767
mp 391 13696 13768
intro 13769
+ 8704 1
= 13771 69
imp 13772 89
all 13773
imp 13774 89
= 25 8704
imp 13776 89
all 13777
imp 13778 89
= 113 9525
imp 13780 89
all 13781
imp 13782 89
+ 9525 1
= 13784 5
imp 13785 89
all 13786
imp 13787 89
imp 13788 121
imp 13783 13789
spec 8176 8701 8177
spec 13790 59 13791
= 5 8701
imp 4026 121
spec 110 5 1702
spec 13794 8701 13795
= 1 8704
refl 8701
law 13798
subst 13797 8701 5 3378 13799
mp 13793 13796 13800
mp 13779 13792 13801
= 13784 148
imp 13803 89
all 13804
imp 13805 89
imp 376 13806
imp 1452 13807
= 147 2894
imp 13809 89
all 13810
imp 13811 89
imp 108 13812
imp 8218 13813
all 13814
= 1276 112
imp 13816 89
all 13817
imp 13818 89
* 330 17
+ 13820 1
= 13821 148
imp 13822 89
all 13823
imp 13824 89
imp 108 13825
imp 13819 13826
all 13827
all 13828
spec 157 5 1702
spec 13829 5 13830
spec 13815 51 13831
spec 13808 1 13832
mp 1382 13833 1710
mp 376 13834 1702
mp 13775 13802 13835
intro 13836
gen 13837
gen 13838
mp 383 13770 13839
intro 13840
imp 2635 89
spec 209 5 10525
imp 471 463
spec 206 5 1702
spec 13844 1 13845
mp 200 13846 1702
mp 204 13843 13847
spec 13794 1 13795
subst 2635 1 5 1702 2637
mp 104 13849 13850
mp 108 1702 13851
intro 13852
mp 13842 13848 13853
intro 13854
gen 13855
gen 13856
mp 371 13841 13857
intro 13858
mp 355 1702 1702
intro 13860
intro 13861
mp 357 1702 13862
intro 13863
dne 13864
mp 352 1702 1702
intro 13866
intro 13867
mp 354 13865 13868
intro 13869
dne 13870
mp 221 13871 1702
mp 225 13872 1702
intro 13873
intro 13874
intro 13875
gen 13876
gen 13877
gen 13878
mp 364 13859 13879
intro 13880
spec 4527 1 4528
spec 10300 5 13882
spec 5581 1 5582
mp 108 13884 1702
mp 187 13885 1702
mp 186 13883 13886
mp 204 13887 1702
mp 6667 6668 13888
intro 13889
dne 13890
intro 13891
intro 13892
gen 13893
gen 13894
mp 215 13881 13895
intro 13896
mp 192 12803 1702
= 735 112
imp 13899 89
all 13900
imp 13901 89
spec 13900 1 1702
+ 298 5
= 13904 1
= 1 133
refl 135
law 13907
subst 13906 135 17 1702 13908
subst 4197 17 135 13909 4205
= 13904 128
+ 51 3673
+ 112 193
+ 127 6
= 1 13914
= 13914 1
+ 127 8865
= 13917 1
+ 51 3726
= 13919 372
spec 9095 1 9096
refl 3705
law 13922
subst 13920 113 3673 13921 13923
+ 127 372
+ 51 128
= 13925 13926
spec 9107 51 9108
spec 13927 1 13928
subst 13918 3705 13912 13924 13929
= 13914 128
refl 13913
law 13932
subst 13931 193 372 11306 13933
subst 13916 3704 13912 13930 13934
subst 13915 13913 13912 13935 13933
+ 3646 1
+ 3702 5
= 13938 1
+ 3702 1
= 13940 13926
spec 10694 112 10695
spec 13941 1 13942
subst 13939 3705 13912 13924 13943
= 13904 13
refl 297
law 13946
subst 13945 296 3646 9699 13947
subst 13905 13937 13912 13944 13948
subst 13905 13912 13913 13936 13949
subst 13911 193 5 12042 13950
subst 13905 135 17 13910 13951
mp 10295 13903 13952
intro 13953
mp 13902 1702 13954
intro 13955
gen 13956
mp 196 13898 13957
intro 13958
dne 13959
mp 10298 1702 13960
intro 13961
= 112 113
subst 13963 0 1 2638 3417
subst 4810 25 5 1702 13964
mp 37 1702 13965
intro 13966
dne 13967
mp 10298 1702 13968
intro 13969
mp 192 13962 13970
intro 13971
dne 13972
mp 10298 1702 13973
intro 13974
gen 13975
mp 107 1702 13976
intro 13977
dne 13978
intro 13979
intro 13980
gen 13981
gen 13982
mp 211 13897 13983
intro 13984
imp 186 89
= 8 168
imp 13987 89
all 13988
imp 13989 89
imp 13986 13990
all 13991
imp 206 13992
all 13993
imp 97 89
imp 13995 13136
all 13996
ind 206
mp 97 1702 10306
intro 13999
dne 14000
intro 14001
gen 14002
mp 13997 13998 14003
= 25 296
imp 14005 89
all 14006
imp 14007 89
spec 175 1 1702
spec 174 17 14009
imp 13193 546
spec 14011 1 1702
= 735 6
imp 14013 89
all 14014
imp 14015 89
imp 807 14016
spec 175 17 1702
spec 14017 1 14018
mp 121 14019 1702
subst 4524 193 5 12042 14020
mp 10298 1702 14021
intro 14022
mp 471 14012 14023
mp 463 14010 14024
subst 13189 193 5 12042 14025
mp 14008 1702 14026
intro 14027
gen 14028
mp 196 13898 14029
intro 14030
dne 14031
mp 13990 1702 14032
intro 14033
spec 97 6 1702
subst 13119 0 1 2638 14035
mp 13990 1702 14036
intro 14037
mp 192 14034 14038
intro 14039
dne 14040
intro 14041
gen 14042
intro 14043
gen 14044
mp 13994 14004 14045
mp 207 13985 14046
intro 14047
= 193 0
imp 14049 89
= 6 193
imp 14051 89
all 14052
imp 14053 89
imp 14050 14054
imp 198 14055
all 14056
= 0 0
imp 14058 89
= 0 193
imp 14060 89
all 14061
imp 14062 89
imp 14059 14063
ind 198
mp 14058 1702 13731
intro 14066
dne 14067
intro 14068
mp 14064 14065 14069
= 193 193
spec 14052 1 1702
refl 193
law 14073
mp 14071 14072 14074
intro 14075
intro 14076
intro 14077
gen 14078
mp 14057 14070 14079
mp 199 14048 14080
intro 14081
mp 186 13883 1702
spec 110 1 1702
spec 109 5 14084
subst 2759 5 1 1702 2767
mp 2635 14085 14086
mp 204 14083 14087
mp 6667 6668 14088
intro 14089
intro 14090
gen 14091
gen 14092
mp 190 14082 14093
intro 14094
nz 1
law 14096
+ 5 193
= 14098 11262
+ 1 6
= 14100 11292
= 6 0
imp 14101 14102
+ 1 168
= 14104 13
= 168 5
imp 14105 14106
all 14107
spec 46 193 1702
spec 14108 0 14109
spec 14103 5 14110
+ 17 6
= 14112 1
= 1 3410
refl 11262
law 14115
subst 14114 11262 5 11266 14116
subst 11242 5 11262 14117 1702
+ 17 8865
= 14119 1
+ 17 372
= 14121 11251
spec 8949 51 8950
spec 14122 1 14123
subst 14120 10155 11239 11249 14124
= 14112 25
refl 14098
law 14127
subst 14126 193 372 11306 14128
subst 14113 10154 11239 14125 14129
subst 14113 11239 7 11281 14130
subst 14113 7 11262 14118 14131
mp 14099 14111 14132
mp 14049 14097 14133
mp 89 1702 14134
intro 14135
gen 14136
mp 179 1702 14137
intro 14138
dne 14139
intro 14140
gen 14141
mp 182 14095 14142
intro 14143
spec 13402 1 1702
+ 296 5
= 14146 193
= 1 135
refl 25
law 14149
subst 14148 25 5 1702 14150
subst 2759 5 25 14151 2767
= 14146 1
+ 51 42
s 25
s 135
= 1 14156
= 14156 1
+ 42 51
+ 5 112
+ 14160 51
= 14161 1
+ 1 3644
spec 10156 17 10158
+ 1 3672
+ 5 3677
= 14166 8
refl 14165
law 14168
subst 14167 3672 3644 3676 14169
+ 14160 1
= 14171 8947
spec 22 17 8650
spec 14172 51 14173
subst 14162 14165 14163 14170 14174
subst 14162 14163 14154 14164 14175
s 42
= 1 14161
+ 42 0
s 14179
+ 14160 0
s 14181
= 14182 193
add0 42
law 14184
refl 14180
law 14186
subst 14183 14179 42 14185 14187
addS 42 0
law 14189
subst 14162 14180 14177 14188 14190
refl 14159
law 14192
subst 14178 14159 14177 14191 14193
= 14156 193
spec 3674 1 3675
refl 14155
law 14197
subst 14195 25 42 14196 14198
subst 14158 14177 14159 14194 14199
subst 14158 14159 14154 14176 14200
subst 14157 14155 14154 14201 14198
+ 3646 5
= 14203 1
+ 51 135
= 14205 372
refl 11251
law 14207
subst 14206 25 42 14196 14208
= 13937 3705
spec 10694 17 10695
spec 14210 1 14211
subst 14204 11251 14154 14209 14212
= 14146 13
refl 169
law 14215
subst 14214 168 3644 3692 14216
subst 14153 11250 14154 14213 14217
subst 14153 14154 14155 14202 14218
subst 14147 25 5 14152 14219
mp 170 14145 14220
intro 14221
mp 13404 1702 14222
intro 14223
gen 14224
mp 107 1702 14225
intro 14226
dne 14227
intro 14228
gen 14229
gen 14230
mp 176 14144 14231
intro 14232
spec 130 1 1702
+ 113 5
= 14235 18
= 3727 113
= 3726 112
imp 14237 14238
= 6139 8
= 6138 5
imp 14240 14241
all 14242
spec 40 113 1702
spec 14243 17 14244
spec 14239 5 14245
+ 3726 17
= 14247 1
+ 1 14160
+ 133 5
= 1 14250
= 14250 1
+ 3639 5
= 14253 1
+ 5 3673
spec 32 112 8965
+ 17 3726
= 14257 25
refl 8947
law 14259
subst 14258 113 3673 13921 14260
+ 3639 1
+ 17 128
= 14262 14263
spec 8607 112 8608
spec 14264 1 14265
subst 14254 8947 14255 14261 14266
subst 14254 14255 14249 14256 14267
= 14250 13
spec 9095 5 9096
refl 159
law 14271
subst 14269 135 14160 14270 14272
subst 14252 14171 14249 14268 14273
subst 14251 159 14249 14274 14272
+ 3673 5
+ 5 127
+ 14277 17
= 14278 1
+ 1 135
+ 5 133
= 14281 8
refl 14280
law 14283
subst 14282 135 14160 14270 14284
+ 14277 1
= 14286 3708
spec 22 112 8650
spec 14287 5 14288
subst 14279 14280 14249 14285 14289
= 14247 42
refl 14235
law 14292
subst 14291 113 3673 13921 14293
subst 14248 14276 14249 14290 14294
subst 14248 14249 159 14275 14295
subst 14248 159 18 1702 14296
mp 14236 14246 14297
mp 114 14234 14298
intro 14299
mp 132 1702 14300
intro 14301
gen 14302
mp 162 1702 14303
intro 14304
dne 14305
intro 14306
gen 14307
gen 14308
gen 14309
mp 167 14233 14310
intro 14311
+ 1159 1
= 14313 146
imp 14314 89
all 14315
imp 14316 89
+ 3489 1
= 14318 1159
imp 14319 89
all 14320
imp 14321 89
+ 9320 2805
+ 1159 14323
= 14324 146
spec 14320 14323 1702
+ 5103 64
+ 3489 14327
= 14328 1109
= 1 8494
refl 653
law 14331
subst 14330 653 127 1702 14332
subst 7466 127 653 14333 7468
* 8494 5
+ 5103 14335
+ 3489 14336
* 8494 1
= 14337 14338
= 1 3726
refl 113
law 14341
subst 14340 113 17 1702 14342
subst 4197 17 113 14343 4205
= 14337 1
+ 9320 948
+ 2745 14346
+ 64 14347
* 653 113
* 8494 3726
= 1 14350
= 14350 1
+ 5 330
* 14353 3673
+ 17 252
* 14355 14277
= 14356 1
+ 64 9320
+ 2745 948
+ 14358 14359
+ 9344 5103
+ 988 5011
+ 14361 14362
= 14363 1
+ 9320 14359
+ 64 14365
+ 5103 14362
+ 9344 14367
= 14368 9362
+ 5103 8577
+ 988 10679
= 14370 14371
spec 11713 2745 11714
spec 14372 948 14373
refl 14366
law 14375
subst 14369 14365 14347 14374 14376
+ 14361 1
+ 9344 10679
= 14378 14379
spec 9472 9320 9473
spec 14380 14359 14381
subst 14364 14366 14348 14377 14382
* 5 3673
* 330 3673
+ 14384 14385
* 17 14277
* 252 14277
+ 14387 14388
= 14389 1
+ 14358 14385
+ 14361 14388
= 14392 14378
= 14388 1
+ 2810 1159
+ 9172 3489
= 14396 1
+ 2745 1159
+ 988 3489
= 14399 8577
spec 9179 112 9180
refl 14398
law 14402
subst 14400 1159 948 14401 14403
+ 1 3489
= 14396 14405
refl 14395
law 14407
subst 14406 2810 2745 9181 14408
subst 14397 14398 14359 14404 14409
* 252 8
+ 9172 9178
= 14411 14412
* 696 8
* 696 5
+ 14415 11857
= 14414 14416
all 14417
spec 74 330 1702
spec 14418 1 14419
spec 14413 112 14420
subst 14394 14395 14359 14410 14421
refl 14391
law 14423
subst 14393 14385 14359 14422 14424
+ 1 14388
= 14389 14426
= 14387 1
+ 59 9320
+ 69 5103
= 14430 11550
refl 14429
law 14432
subst 14431 59 64 10739 14433
spec 8718 1 8719
spec 72 112 14435
subst 14428 14429 14358 14434 14436
refl 14386
law 14438
subst 14427 14384 14358 14437 14439
subst 14390 14391 14360 14425 14440
* 14355 1
+ 70 9178
= 14442 14443
* 135 1
+ 444 59
= 14445 14446
all 14447
spec 80 5 1702
spec 14448 330 14449
spec 14444 3673 14450
subst 14357 14386 14360 14441 14451
subst 14357 14360 14348 14383 14452
* 14353 113
* 14355 3726
= 14455 14442
refl 14454
law 14457
subst 14456 113 3673 13921 14458
* 1 3726
= 14350 14460
spec 8810 5 8811
refl 14349
law 14463
subst 14461 653 14353 14462 14464
subst 14352 14454 14354 14459 14465
subst 14352 14354 14348 14453 14466
subst 14351 14349 14348 14467 14464
+ 2745 9320
+ 64 14469
+ 948 14470
+ 988 5103
+ 9344 14472
+ 5011 14473
= 14474 1
+ 948 14469
+ 64 14476
+ 5011 14472
+ 9344 14478
= 14479 9362
= 14478 1
+ 948 9320
+ 2745 14482
+ 5011 5103
+ 988 14484
= 14485 8577
+ 5011 1
+ 1 5011
= 14487 14488
spec 15 948 1702
spec 14489 9320 14490
refl 14483
law 14492
subst 14486 14482 14346 14491 14493
+ 5011 8577
+ 988 14487
= 14495 14496
+ 5038 8
+ 5038 1
+ 5 14499
= 14498 14500
all 14501
spec 34 948 1702
spec 14502 2745 14503
spec 14497 9320 14504
subst 14481 14483 14347 14494 14505
refl 14477
law 14507
subst 14480 14476 14347 14506 14508
+ 5011 9362
+ 9344 14487
= 14510 14511
spec 14502 64 14503
spec 14512 14469 14513
subst 14475 14477 14348 14509 14514
* 653 1
+ 9320 14516
+ 948 14517
+ 5011 14336
= 14519 14487
= 14336 1
+ 64 2745
+ 9320 14522
+ 9344 988
+ 5103 14524
= 14525 1
+ 9320 2745
+ 64 14527
+ 5103 988
+ 9344 14529
= 14530 9362
spec 11551 2745 11552
refl 14528
law 14533
subst 14531 14527 14469 14532 14534
+ 5103 9362
= 14536 14379
spec 11713 64 11714
spec 14537 2745 14538
subst 14526 14528 14470 14535 14539
= 14336 10679
= 14335 1
* 14353 1
* 14355 5
= 14544 1
+ 59 2810
+ 69 9172
= 14547 1
+ 64 2810
+ 9344 9172
= 14550 9362
refl 14549
law 14552
subst 14551 2810 2745 9181 14553
= 14547 9185
refl 14546
law 14556
subst 14555 59 64 10739 14557
subst 14548 14549 14522 14554 14558
spec 14444 1 14450
subst 14545 14546 14522 14559 14560
= 14335 64
refl 14516
law 14563
subst 14562 653 14353 14462 14564
subst 14542 14543 14522 14561 14565
refl 14517
law 14567
subst 14541 14516 14522 14566 14568
subst 14521 14523 14470 14540 14569
refl 14518
law 14571
subst 14520 14517 14470 14570 14572
+ 1 14336
= 14337 14574
+ 1159 14517
refl 14576
law 14577
subst 14575 1159 948 14401 14578
subst 14345 14518 14471 14573 14579
subst 14345 14471 14348 14515 14580
subst 14345 14348 14349 14468 14581
subst 14339 113 17 14344 14582
subst 14329 653 127 14334 14583
mp 14325 14326 14584
intro 14585
mp 14322 1702 14586
intro 14587
gen 14588
mp 116 1702 14589
intro 14590
dne 14591
mp 14317 1702 14592
intro 14593
gen 14594
mp 131 1702 14595
intro 14596
dne 14597
intro 14598
intro 14599
gen 14600
gen 14601
gen 14602
gen 14603
mp 158 14312 14604
intro 14605
+ 3636 1
= 14607 133
imp 14608 89
all 14609
imp 14610 89
+ 1162 1
= 14612 3636
imp 14613 89
all 14614
imp 14615 89
+ 3636 8
= 14617 133
spec 14614 8 1702
+ 1162 18
= 14620 3673
+ 8494 1
= 14620 14622
= 14620 1
+ 5 3699
+ 1 14625
+ 653 113
+ 8494 3726
= 1 14628
= 14628 1
+ 14353 3673
+ 14355 14277
= 14632 1
+ 1 3699
+ 5 14634
spec 32 3699 8965
+ 330 3673
+ 5 14637
+ 252 14277
+ 17 14639
= 14640 25
= 14639 1
+ 1 3636
+ 5 1162
= 14644 8
spec 8810 112 8811
refl 14643
law 14647
subst 14645 3636 3699 14646 14648
+ 696 8
+ 5 1504
= 14650 14651
all 14652
spec 34 330 1702
spec 14653 1 14654
spec 3664 112 14655
subst 14642 14643 14634 14649 14656
refl 14638
law 14658
subst 14641 14637 14634 14657 14659
+ 14355 1
+ 17 1328
= 14661 14662
spec 8607 330 8608
spec 14663 3673 14664
subst 14633 14638 14635 14660 14665
subst 14633 14635 14626 14636 14666
+ 14353 113
+ 14355 3726
= 14669 14661
refl 14668
law 14671
subst 14670 113 3673 13921 14672
+ 1 3726
= 14628 14674
refl 14627
law 14676
subst 14675 653 14353 14462 14677
subst 14630 14668 14631 14673 14678
subst 14630 14631 14626 14667 14679
subst 14629 14627 14626 14680 14677
+ 3699 13
+ 127 252
+ 14683 8659
= 14684 1
+ 1 14353
+ 112 14686
+ 5 14355
+ 127 14688
= 14689 1
+ 112 14353
+ 1 14691
+ 127 14355
+ 5 14693
= 14694 8
+ 127 25
= 14696 14263
spec 9107 5 9108
spec 14697 330 14698
refl 14692
law 14700
subst 14695 14691 14625 14699 14701
spec 3709 14353 9115
subst 14690 14692 14626 14702 14703
+ 330 13
+ 112 14705
+ 252 8659
+ 127 14707
= 14708 128
= 14707 1
+ 1 653
+ 5 8494
= 14712 8
refl 14711
law 14714
subst 14713 653 14353 14462 14715
spec 3664 5 14655
subst 14710 14711 14686 14716 14717
refl 14706
law 14719
subst 14709 14705 14686 14718 14720
+ 14683 1
+ 127 1328
= 14722 14723
+ 653 1
= 14725 9104
all 14726
spec 23 112 1702
spec 14727 330 14728
spec 14724 13 14729
subst 14685 14706 14687 14721 14730
subst 14685 14687 14626 14704 14731
+ 3699 8
+ 14683 18
= 14734 14722
refl 14733
law 14736
subst 14735 8 13 8907 14737
+ 1 18
= 14620 14739
refl 14617
law 14741
subst 14740 3636 3699 14646 14742
subst 14624 14733 14682 14738 14743
subst 14624 14682 14626 14732 14744
subst 14624 14626 14627 14681 14745
subst 14623 113 17 14344 14746
subst 14621 653 127 14334 14747
mp 14618 14619 14748
intro 14749
mp 14616 1702 14750
intro 14751
gen 14752
mp 116 1702 14753
intro 14754
dne 14755
mp 14611 1702 14756
intro 14757
gen 14758
mp 131 1702 14759
intro 14760
dne 14761
intro 14762
intro 14763
gen 14764
gen 14765
gen 14766
gen 14767
mp 145 14606 14768
intro 14769
= 3707 17
spec 13817 8 1702
+ 330 18
= 14773 1
= 14773 13
= 1 6138
subst 14776 3726 112 1702 6260
refl 112
law 14778
subst 10485 112 3726 14777 14779
+ 1 14277
+ 6138 5
= 1 14782
= 14782 1
+ 6432 5
= 14785 1
+ 5 7499
spec 32 127 8965
+ 17 653
= 14789 25
spec 3653 1 3654
refl 3708
law 14792
subst 14790 128 7499 14791 14793
+ 6432 1
+ 17 1276
= 14795 14796
spec 8607 127 8608
spec 14797 1 14798
subst 14786 3708 14787 14794 14799
subst 14786 14787 14781 14788 14800
= 14782 13
spec 3653 5 3654
refl 3727
law 14804
subst 14802 3726 14277 14803 14805
subst 14784 14286 14781 14801 14806
subst 14783 3727 14781 14807 14805
+ 127 13
+ 330 8659
= 14810 1
+ 5 6138
= 14812 8
refl 14674
law 14814
subst 14813 3726 14277 14803 14815
spec 3665 1 3666
spec 9106 5 14817
subst 14811 14674 14781 14816 14818
= 14773 1276
refl 3707
law 14821
subst 14820 8 13 8907 14822
subst 14774 14809 14781 14819 14823
subst 14774 14781 3727 14808 14824
subst 14775 3726 112 14780 14825
subst 14774 113 17 14344 14826
mp 14771 14772 14827
intro 14828
mp 13819 1702 14829
intro 14830
gen 14831
mp 116 1702 14832
intro 14833
dne 14834
mp 1535 1702 14835
intro 14836
gen 14837
mp 116 1702 14838
intro 14839
dne 14840
intro 14841
intro 14842
gen 14843
gen 14844
gen 14845
mp 126 14770 14846
intro 14847
= 11262 1
spec 106 0 1702
= 3410 1
subst 14851 5 1 1702 11266
mp 14849 14850 14852
intro 14853
intro 14854
gen 14855
gen 14856
mp 111 14848 14857
intro 14858
= 11287 193
spec 100 51 1702
= 1 6
subst 14862 193 372 11306 14074
subst 11291 372 193 14863 11289
mp 14860 14861 14864
intro 14865
gen 14866
mp 103 14859 14867
intro 14868
spec 95 1 1702
spec 3 1 1702
mp 3 14870 14871
intro 14872
gen 14873
mp 98 14869 14874
intro 14875
= 11292 1
spec 90 0 1702
mp 14877 14878 11296
intro 14879
gen 14880
mp 93 14876 14881
intro 14882
* 69 193
* 5 193
* 17 14885
= 14884 14886
imp 84 14887
all 14888
* 59 0
* 1 0
* 5 14891
= 14890 14892
ind 84
* 69 0
= 14895 1
* 5 0
= 13745 70
= 1 14897
mul0 1
law 14900
refl 14891
law 14902
subst 14899 14891 0 14901 14903
refl 14897
law 14905
subst 14898 0 14891 14904 14906
= 1 13745
mul0 5
law 14909
subst 14908 14897 0 14910 14906
subst 2624 14897 14892 14907 14911
mul0 59
law 14913
subst 14896 0 14892 14912 14914
mp 14893 14894 14915
* 531 6
= 14917 1
+ 82 69
* 531 5
+ 14920 531
= 14921 1
+ 83 69
+ 11964 531
= 14924 1
+ 59 5
* 17 14926
+ 69 17
* 112 14928
= 14929 444
* 17 6
= 1 14931
mulS 5 1
law 14933
refl 14885
law 14935
subst 14932 14885 14926 14934 14936
refl 14927
law 14938
subst 14930 14926 14885 14937 14939
= 1 14929
+ 69 1
* 112 14942
+ 11964 444
= 14943 14944
spec 9538 59 9539
spec 14945 5 14946
subst 14941 14927 14923 14947 14939
subst 14925 14927 14886 14940 14948
= 14921 11044
refl 14919
law 14951
subst 14950 82 83 1702 14952
subst 14922 14923 14886 14949 14953
mulS 69 1
law 14955
subst 14918 14919 14886 14954 14956
intro 14957
gen 14958
mp 14889 14916 14959
gen 14960
gen 14961
mp 87 14883 14962
intro 14963
+ 112 17
* 14965 5
= 14966 1
* 1 18
* 5 14965
= 14969 1
+ 4934 64
+ 9320 9344
= 14972 1
+ 70 64
+ 148 9344
= 14975 13697
spec 66 1 1702
spec 65 5 14977
refl 14974
law 14979
subst 14976 64 59 14978 14980
+ 1 9344
= 14972 14982
spec 65 17 14977
refl 14971
law 14985
subst 14983 4934 70 14984 14986
subst 14973 14974 77 14981 14987
* 5 113
+ 9320 59
= 14989 14990
spec 73 17 8754
spec 14991 5 14992
subst 14970 14971 77 14988 14993
* 14965 1
* 1 14965
= 14995 14996
spec 66 18 1702
spec 14997 1 14998
subst 14967 14968 77 14994 14999
gen 15000
gen 15001
gen 15002
mp 81 14964 15003
intro 15004
* 17 14098
* 17 193
+ 69 15007
= 15006 15008
imp 72 15009
all 15010
* 5 11292
+ 59 14897
= 15012 15013
ind 72
* 17 11262
= 15016 1
= 69 1
+ 59 0
+ 69 0
= 15020 14942
refl 15019
law 15022
subst 15021 0 14897 14911 15023
= 1 15020
add0 59
law 15026
subst 15025 15019 59 15027 15023
subst 15018 15019 15013 15024 15028
= 15016 70
refl 15012
law 15031
subst 15030 11292 1 11296 15032
subst 15017 59 15013 15029 15033
mp 15014 15015 15034
* 112 14112
= 15036 1
* 17 9
s 18
* 112 15039
= 15040 1
+ 68 17
* 112 18
+ 15043 112
= 15044 1
+ 71 17
+ 531 148
+ 15047 112
= 15048 1
+ 70 17
+ 69 15050
+ 148 112
+ 531 15052
+ 531 1
= 15053 15054
* 112 6
= 1 15056
mulS 17 1
law 15058
refl 15007
law 15060
subst 15057 15007 15050 15059 15061
refl 15051
law 15063
subst 15055 15050 15007 15062 15064
+ 15047 1
+ 531 13697
= 15066 15067
+ 3285 5
+ 15069 1
+ 3285 8
= 15070 15071
all 15072
spec 23 69 1702
spec 15073 70 15074
spec 15068 17 15075
subst 15049 15051 15008 15065 15076
= 15044 3673
refl 15042
law 15079
subst 15078 68 71 1702 15080
subst 15045 15046 15008 15077 15081
mulS 17 8
law 15083
subst 15041 15042 15008 15082 15084
= 15036 444
addS 5 1
law 15087
refl 15006
law 15089
subst 15086 14098 9 15088 15090
subst 15037 15038 15008 15085 15091
intro 15092
gen 15093
mp 15011 15035 15094
gen 15095
gen 15096
mp 75 15005 15097
intro 15098
= 14885 12824
imp 65 15100
all 15101
= 14891 48
ind 65
= 14897 1
* 0 5
= 1 15106
spec 49 1 1702
refl 48
law 15109
subst 15107 48 0 15108 15110
subst 15105 0 48 15111 14901
mp 15103 15104 15112
= 14931 1
= 14928 1
+ 64 5
* 6 17
= 1 15117
spec 62 1 1702
spec 61 5 15119
refl 12824
law 15121
subst 15118 12824 15116 15120 15122
= 14928 42
refl 14926
law 15125
subst 15124 59 64 1702 15126
subst 15115 15116 12824 15123 15127
subst 15114 14926 12824 15128 14934
intro 15129
gen 15130
mp 15102 15113 15131
gen 15132
mp 67 15099 15133
intro 15134
* 6 193
+ 14885 193
= 15136 15137
imp 61 15138
all 15139
+ 14891 0
= 12948 15141
ind 61
= 12952 1
+ 14897 0
= 1 15145
add0 14891
law 15147
refl 15141
law 15149
subst 15146 15141 14891 15148 15150
subst 2624 14891 15141 15151 14904
subst 15144 0 15141 15152 12956
mp 15142 15143 15153
* 168 6
= 15155 1
+ 11515 168
= 15157 1
+ 60 6
+ 69 5
+ 15160 168
= 15161 1
+ 60 5
s 15163
+ 15160 17
s 15165
= 15166 1
+ 14926 1
s 15168
+ 14928 5
s 15170
= 15171 1
+ 14926 193
+ 14928 6
= 15174 14100
refl 15173
law 15176
subst 15175 14926 14885 14937 15177
= 1 15174
addS 14926 1
law 15180
subst 15179 15173 15169 15181 15177
subst 15172 15173 15137 15178 15182
= 15166 193
+ 15160 1
+ 14942 5
= 15185 15186
+ 623 1
+ 15054 5
= 15188 15189
all 15190
spec 29 59 1702
spec 15191 1 15192
spec 15187 5 15193
refl 15164
law 15195
subst 15184 15163 15168 15194 15196
subst 15167 15169 15137 15183 15197
addS 60 5
law 15199
subst 15162 15164 15137 15198 15200
= 15157 14104
subst 15202 58 60 1702 13073
subst 15158 15159 15137 15201 15203
mulS 6 1
law 15205
subst 15156 13071 15137 15204 15206
intro 15207
gen 15208
mp 15140 15154 15209
gen 15210
mp 63 15135 15211
intro 15212
* 51 193
= 15214 193
imp 56 15215
all 15216
* 51 0
= 15218 0
ind 56
mul0 51
law 15221
mp 15219 15220 15222
* 51 6
= 15224 1
+ 55 51
+ 237 51
= 15227 1
+ 55 0
s 15229
+ 237 0
s 15231
= 15232 1
s 55
= 238 193
refl 15234
law 15236
subst 15235 55 1 1702 15237
= 15232 193
add0 55
law 15240
refl 15230
law 15242
subst 15239 15229 55 15241 15243
subst 15233 15234 193 15238 15244
addS 55 0
law 15246
subst 15228 15230 193 15245 15247
mulS 51 1
law 15249
subst 15225 15226 193 15248 15250
intro 15251
gen 15252
mp 15217 15223 15253
mp 57 15213 15254
intro 15255
= 8701 1
+ 14891 1
+ 14897 5
= 15259 1
= 15259 13
refl 15258
law 15262
subst 15261 14891 0 14901 15263
subst 15260 2 1 14871 15264
mulS 1 0
law 15266
subst 15257 15258 1 15265 15267
gen 15268
mp 54 15256 15269
intro 15270
* 0 193
= 15272 0
imp 49 15273
all 15274
* 0 0
= 15276 0
ind 49
mul0 0
law 15279
mp 15277 15278 15280
* 0 6
= 15282 1
+ 48 0
+ 15106 0
= 15285 1
add0 48
law 15287
subst 15286 48 0 1702 15288
mulS 0 1
law 15290
subst 15283 15284 0 15289 15291
intro 15292
gen 15293
mp 15275 15281 15294
mp 50 15271 15295
intro 15296
= 113 25
imp 15298 4193
= 128 8
= 127 5
imp 15300 15301
all 15302
spec 40 17 1702
spec 15303 5 15304
spec 15299 1 15305
= 135 1
= 14160 1
spec 14 5 11288
subst 15308 13 8 15309 1702
subst 15307 42 8 15310 14196
mp 36 15306 15311
intro 15312
gen 15313
gen 15314
gen 15315
mp 47 15297 15316
intro 15317
+ 17 193
= 15319 14098
imp 15320 37
imp 38 15321
all 15322
= 11262 11292
imp 15324 104
ind 38
subst 14851 11292 1 11296 1702
subst 4026 11262 1 15327 14117
intro 15328
mp 15325 15326 15329
= 14155 9
inj 25 8
law 15332
+ 112 6
= 15334 1
subst 15335 14098 9 15088 1702
= 1 15334
addS 17 1
law 15338
refl 15319
law 15340
subst 15337 15319 14155 15339 15341
subst 14158 15319 9 15336 15342
mp 15331 15333 15343
mp 36 1702 15344
intro 15345
intro 15346
gen 15347
mp 15323 15330 15348
gen 15349
gen 15350
mp 41 15318 15351
intro 15352
+ 112 18
= 15354 1
+ 14965 5
= 15356 1
+ 8659 1
+ 17 112
+ 15359 1
= 15360 9389
spec 8607 17 8608
spec 15361 1 15362
= 15356 13
spec 3674 5 3675
refl 19
law 15366
subst 15364 18 8659 15365 15367
subst 15357 15358 31 15363 15368
= 1 15356
+ 14965 1
= 15371 9388
spec 3729 5 3730
spec 15372 1 15373
subst 15370 19 20 15374 15367
subst 15355 19 31 15369 15375
gen 15376
gen 15377
gen 15378
mp 35 15353 15379
intro 15380
+ 17 13
+ 135 17
= 1 15383
spec 3729 1 3730
spec 8606 5 15385
refl 26
law 15387
subst 15384 26 15382 15386 15388
= 15354 113
refl 20
law 15391
subst 15390 8 13 8907 15392
subst 15355 15382 26 15389 15393
subst 15357 20 26 15394 15374
gen 15395
gen 15396
gen 15397
mp 30 15381 15398
intro 15399
+ 18 193
+ 17 14098
= 15401 15402
imp 21 15403
all 15404
+ 8 0
+ 5 11292
= 15406 15407
ind 21
+ 18 0
= 15410 1
= 18 25
= 1 11262
refl 11292
law 15414
subst 15413 11292 1 11296 15415
refl 8
law 15417
subst 15412 1 11292 15416 15418
add0 8
law 15420
subst 15411 8 15407 15419 15421
mp 15408 15409 15422
+ 14965 6
= 15424 1
s 19
s 15356
= 15427 1
s 20
s 15354
= 15430 1
+ 17 9
+ 112 15039
= 15433 113
= 1 14112
subst 15435 14098 9 15088 14128
refl 15432
law 15437
subst 15434 9 14098 15436 15438
= 1 15433
addS 17 8
law 15441
subst 15440 15432 15429 15442 15438
subst 15431 15432 15402 15439 15443
= 15427 193
refl 15426
law 15446
subst 15445 19 20 1702 15447
subst 15428 15429 15402 15444 15448
addS 18 1
law 15450
subst 15425 15426 15402 15449 15451
intro 15452
gen 15453
mp 15405 15423 15454
gen 15455
gen 15456
mp 24 15400 15457
intro 15458
= 14098 11234
imp 14 15460
all 15461
= 11292 2
ind 14
+ 0 5
= 1 15465
refl 2
law 15467
subst 15466 2 1 14871 15468
subst 14849 1 2 15469 11296
mp 15463 15464 15470
= 15039 1
s 13
= 1 11237
spec 11 1 1702
spec 10 5 15475
subst 15474 11234 15473 15476 11308
= 15039 193
refl 9
law 15479
subst 15478 8 13 1702 15480
subst 15472 15473 11234 15477 15481
subst 14113 9 11234 15482 15088
intro 15483
gen 15484
mp 15462 15471 15485
gen 15486
mp 16 15459 15487
intro 15488
+ 6 193
s 14098
= 15490 15491
imp 10 15492
all 15493
+ 193 0
= 15495 11293
ind 10
+ 6 0
= 15498 1
subst 14051 1 11292 15416 14074
add0 193
law 15501
subst 15499 193 11293 15500 15502
mp 15496 15497 15503
+ 168 6
= 15505 1
s 7
s 11240
= 15508 1
s 9
s 15039
= 15511 193
refl 15510
law 15513
subst 15512 9 14098 15436 15514
= 15508 193
refl 15507
law 15517
subst 15516 7 9 1702 15518
subst 15509 15510 15491 15515 15519
addS 6 1
law 15521
subst 15506 15507 15491 15520 15522
intro 15523
gen 15524
mp 15494 15504 15525
gen 15526
mp 12 15489 15527
intro 15528
+ 0 193
= 15530 193
imp 3 15531
all 15532
+ 0 0
= 15534 0
ind 3
add0 0
law 15537
mp 15535 15536 15538
+ 0 6
= 15540 1
s 2
s 15465
= 15543 193
refl 15542
law 15545
subst 15544 2 1 1702 15546
addS 0 1
law 15548
subst 15541 15542 193 15547 15549
intro 15550
gen 15551
mp 15533 15539 15552
mp 4 15529 15553"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))))) :=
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
