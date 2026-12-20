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
  peanis_table% "v n2
v n1
v n0
* 1 2
= 0 3
* 1 1
+ 5 2
v n4
= 6 7
bot
imp 8 9
all 10
imp 11 9
s 7
+ 13 2
s 1
* 15 15
= 14 16
imp 17 9
all 18
imp 19 9
imp 20 9
imp 12 21
imp 22 9
v n3
+ 24 2
= 25 1
imp 26 9
all 27
imp 28 9
imp 23 29
all 30
imp 31 9
+ 0 2
= 33 1
imp 34 9
all 35
imp 36 9
imp 23 37
all 38
imp 32 39
imp 4 40
all 41
all 42
all 43"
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
s 17
+ 141 1
= 142 6
imp 143 89
all 144
imp 145 89
imp 103 146
all 147
all 148
= 7 5
imp 150 89
all 151
imp 152 89
imp 153 89
all 154
= 1 0
imp 156 89
s 1
= 5 158
imp 159 89
all 160
imp 161 89
imp 157 162
all 163
imp 103 89
= 8 17
imp 166 89
all 167
imp 168 89
imp 165 169
all 170
all 171
imp 99 89
= 142 5
imp 174 89
all 175
imp 176 89
imp 173 177
imp 103 178
all 179
all 180
= 7 17
imp 182 89
all 183
imp 184 89
imp 165 185
all 186
all 187
imp 177 89
imp 189 169
all 190
all 191
* 17 17
+ 193 1
= 194 107
imp 195 89
all 196
imp 197 89
* 5 5
+ 199 1
= 200 107
imp 201 89
all 202
imp 203 89
s 107
+ 205 1
* 6 6
= 206 207
imp 208 89
all 209
imp 210 89
imp 211 89
imp 204 212
imp 213 89
imp 214 103
imp 198 215
all 216
all 217
all 218
= 200 122
imp 220 89
all 221
imp 222 89
s 122
+ 224 1
= 225 207
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 194 122
imp 233 89
all 234
imp 235 89
* 107 107
+ 237 1
v n5
= 238 239
imp 240 89
all 241
imp 242 89
= 200 239
imp 244 89
all 245
imp 246 89
s 239
+ 248 1
= 249 207
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 116
imp 243 257
v n6
= 194 259
imp 260 89
all 261
imp 262 89
= 200 259
imp 264 89
all 265
imp 266 89
s 259
+ 268 1
= 269 207
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 276 103
imp 263 277
all 278
hyp
spec 218 107 280
spec 279 5 281
spec 258 1 282
* 107 17
+ 284 1
= 285 122
imp 286 89
all 287
imp 288 89
= 194 284
imp 290 89
all 291
imp 292 89
* 122 107
= 238 294
imp 295 89
all 296
imp 297 89
+ 294 1
= 299 5
imp 300 89
all 301
imp 302 89
= 238 5
imp 304 89
all 305
imp 306 89
imp 303 307
imp 298 308
* 122 122
+ 310 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 5
imp 316 89
all 317
imp 318 89
imp 103 319
imp 315 320
all 321
spec 120 199 280
spec 322 69 323
spec 309 107 324
= 25 17
imp 326 89
all 327
imp 328 89
= 25 107
imp 330 89
all 331
imp 332 89
= 108 122
imp 334 89
all 335
imp 336 89
* 122 5
= 238 338
imp 339 89
all 340
imp 341 89
imp 116 342
imp 337 343
= 123 239
imp 345 89
all 346
imp 347 89
* 239 5
= 129 349
imp 350 89
all 351
imp 352 89
imp 103 353
imp 348 354
all 355
+ 239 1
= 357 107
imp 358 89
all 359
imp 360 89
* 239 17
+ 362 1
= 363 130
imp 364 89
all 365
imp 366 89
imp 103 367
imp 361 368
all 369
all 370
spec 139 5 280
spec 371 17 372
spec 356 5 373
spec 344 5 374
imp 112 89
= 123 5
imp 377 89
all 378
imp 379 89
imp 380 89
= 8 122
imp 382 89
all 383
imp 384 89
imp 381 385
spec 171 17 280
spec 386 5 387
imp 256 380
all 389
= 311 239
imp 391 89
all 392
imp 393 89
* 239 239
+ 395 1
= 396 259
imp 397 89
all 398
imp 399 89
= 357 5
imp 401 89
all 402
imp 403 89
imp 276 404
imp 400 405
v n7
= 194 407
imp 408 89
all 409
imp 410 89
= 200 407
imp 412 89
all 413
imp 414 89
s 407
+ 416 1
= 417 207
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
imp 424 103
imp 411 425
all 426
spec 218 122 280
spec 427 107 428
spec 406 1 429
= 299 239
imp 431 89
all 432
imp 433 89
= 311 294
imp 435 89
all 436
imp 437 89
* 239 122
= 396 439
imp 440 89
all 441
imp 442 89
+ 439 1
= 444 5
imp 445 89
all 446
imp 447 89
= 396 5
imp 449 89
all 450
imp 451 89
imp 448 452
imp 443 453
* 259 259
+ 455 1
= 456 17
imp 457 89
all 458
imp 459 89
= 456 5
imp 461 89
all 462
imp 463 89
imp 103 464
imp 460 465
all 466
spec 120 237 280
spec 467 284 468
spec 454 122 469
= 123 122
imp 471 89
all 472
imp 473 89
= 357 239
imp 475 89
all 476
imp 477 89
= 396 349
imp 479 89
all 480
imp 481 89
imp 404 482
imp 478 483
+ 259 1
= 485 259
imp 486 89
all 487
imp 488 89
* 259 17
+ 490 1
* 259 5
= 491 492
imp 493 89
all 494
imp 495 89
imp 103 496
imp 489 497
all 498
+ 407 1
= 500 107
imp 501 89
all 502
imp 503 89
* 407 17
+ 505 1
= 506 130
imp 507 89
all 508
imp 509 89
imp 103 510
imp 504 511
all 512
all 513
spec 139 107 280
spec 514 107 515
spec 499 107 516
spec 484 17 517
spec 92 107 280
mp 474 518 519
mp 127 520 280
mp 438 470 521
= 284 122
= 294 1
imp 524 448
spec 105 284 280
spec 525 122 526
= 1 239
refl 122
law 529
subst 528 122 284 280 530
mp 523 527 531
mp 434 522 532
mp 394 430 533
mp 256 534 280
intro 535
gen 536
mp 390 280 537
intro 538
mp 376 388 539
mp 333 375 540
spec 92 5 280
mp 329 541 542
mp 293 325 543
= 69 107
= 284 1
imp 546 303
spec 105 69 280
spec 547 107 548
= 1 122
refl 107
law 551
subst 550 107 69 280 552
mp 545 549 553
mp 289 544 554
mp 236 283 555
mp 232 556 280
intro 557
gen 558
intro 559
intro 560
gen 561
gen 562
gen 563
intro 564
imp 185 89
spec 191 1 280
spec 190 5 567
= 206 107
imp 569 89
all 570
imp 571 89
spec 154 17 280
+ 207 1
= 574 107
imp 575 89
all 576
imp 577 89
* 141 141
= 225 579
imp 580 89
all 581
imp 582 89
+ 579 1
= 584 5
imp 585 89
all 586
imp 587 89
= 225 5
imp 589 89
all 590
imp 591 89
imp 588 592
imp 583 593
= 249 17
imp 595 89
all 596
imp 597 89
= 249 5
imp 599 89
all 600
imp 601 89
imp 103 602
imp 598 603
all 604
* 158 158
spec 120 141 280
spec 605 606 607
spec 594 17 608
mp 211 280 280
intro 610
intro 611
mp 213 280 612
intro 613
dne 614
mp 211 609 615
= 574 193
imp 617 89
all 618
imp 619 89
= 584 237
imp 621 89
all 622
imp 623 89
imp 307 588
imp 624 625
* 205 205
+ 627 1
= 628 17
imp 629 89
all 630
imp 631 89
= 628 5
imp 633 89
all 634
imp 635 89
imp 103 636
imp 632 637
all 638
spec 120 606 280
spec 639 199 640
spec 626 17 641
= 142 107
imp 643 89
all 644
imp 645 89
= 584 130
imp 647 89
all 648
imp 649 89
imp 177 650
imp 646 651
= 206 122
imp 653 89
all 654
imp 655 89
* 205 17
+ 657 1
= 658 338
imp 659 89
all 660
imp 661 89
imp 103 662
imp 656 663
all 664
= 225 107
imp 666 89
all 667
imp 668 89
* 224 17
+ 670 1
= 671 130
imp 672 89
all 673
imp 674 89
imp 103 675
imp 669 676
all 677
all 678
spec 139 158 280
spec 679 5 680
spec 665 158 681
spec 652 5 682
mp 185 683 280
mp 185 684 280
mp 620 642 685
mp 198 686 280
mp 578 616 687
mp 572 573 688
intro 689
mp 566 568 690
intro 691
intro 692
gen 693
gen 694
gen 695
mp 219 565 696
intro 697
imp 169 89
spec 187 1 280
spec 186 5 700
mp 699 701 280
mp 177 280 702
intro 703
dne 704
intro 705
gen 706
gen 707
mp 192 698 708
intro 709
= 1 5
imp 711 89
spec 180 1 280
spec 179 5 713
imp 116 89
= 8 107
imp 716 89
all 717
imp 718 89
imp 715 719
spec 171 5 280
spec 720 1 721
mp 165 722 280
mp 169 714 723
= 17 1
imp 725 116
spec 105 5 280
spec 726 1 727
refl 1
law 729
subst 711 1 5 280 730
mp 99 728 731
mp 103 280 732
intro 733
mp 712 724 734
intro 735
gen 736
gen 737
mp 188 710 738
intro 739
= 206 17
imp 741 89
all 742
imp 743 89
spec 163 1 280
mp 157 745 280
spec 667 1 280
+ 224 5
= 748 1
+ 107 5
= 1 107
+ 122 17
= 1 752
refl 750
law 754
subst 753 750 17 280 755
refl 17
law 757
subst 751 17 750 756 758
= 748 123
= 1 17
refl 5
law 762
subst 761 5 158 280 763
+ 1 107
+ 51 765
+ 107 158
+ 122 6
= 1 768
= 768 1
+ 51 1
+ 107 771
+ 51 5
+ 122 773
= 774 1
+ 51 108
+ 122 5
+ 51 777
= 778 771
+ 1 122
= 123 780
spec 15 107 280
spec 781 1 782
refl 776
law 784
subst 779 108 765 783 785
+ 122 771
+ 51 123
= 787 788
+ 239 8
+ 5 357
= 790 791
all 792
spec 34 107 280
spec 793 51 794
spec 789 1 795
subst 775 776 766 786 796
= 768 123
= 6 1
+ 1 51
spec 15 1 280
spec 14 51 801
+ 5 51
= 1 803
= 803 1
+ 1 0
s 806
+ 5 0
s 808
= 809 158
add0 1
law 811
refl 807
law 813
subst 810 806 1 812 814
addS 1 0
law 816
subst 805 807 158 815 817
refl 800
law 819
subst 804 800 158 818 820
subst 799 800 771 802 821
refl 767
law 823
subst 798 158 771 822 824
subst 770 772 766 797 825
subst 769 767 766 826 824
+ 51 107
+ 828 1
+ 51 122
+ 830 5
= 831 1
+ 830 1
= 833 788
+ 773 1
+ 51 8
= 835 836
all 837
spec 23 51 280
spec 838 107 839
spec 834 1 840
subst 832 776 766 786 841
= 748 13
= 224 1
+ 107 51
spec 781 51 782
+ 122 51
= 1 847
= 847 1
+ 107 0
s 850
+ 122 0
s 852
= 853 158
add0 107
law 855
refl 851
law 857
subst 854 850 107 856 858
addS 107 0
law 860
subst 849 851 205 859 861
refl 845
law 863
subst 848 845 205 862 864
subst 844 845 828 846 865
refl 206
law 867
subst 843 205 828 866 868
subst 749 829 766 842 869
subst 749 766 767 827 870
subst 760 158 5 764 871
subst 749 750 17 759 872
mp 741 747 873
intro 874
mp 669 280 875
intro 876
gen 877
mp 161 746 878
intro 879
dne 880
mp 744 280 881
intro 882
= 107 1
= 107 108
subst 711 1 0 280 730
= 1 850
+ 17 0
add0 17
law 889
refl 888
law 891
subst 887 888 17 890 892
subst 885 0 1 886 893
subst 884 25 5 280 894
mp 37 280 895
intro 896
dne 897
mp 744 280 898
intro 899
mp 157 883 900
intro 901
dne 902
mp 744 280 903
intro 904
gen 905
mp 102 280 906
intro 907
dne 908
intro 909
intro 910
gen 911
gen 912
mp 181 740 913
intro 914
= 8 141
imp 916 89
all 917
imp 918 89
imp 189 919
all 920
imp 171 921
all 922
imp 97 89
= 8 0
imp 925 89
all 926
imp 927 89
imp 924 928
all 929
ind 171
spec 97 1 280
mp 97 280 932
intro 933
dne 934
intro 935
gen 936
mp 930 931 937
= 25 205
imp 939 89
all 940
imp 941 89
= 8 224
imp 943 89
all 944
imp 945 89
spec 148 1 280
spec 147 17 947
spec 386 1 280
= 225 6
imp 950 89
all 951
imp 952 89
imp 380 953
spec 148 17 280
spec 954 1 955
mp 116 956 280
subst 592 158 5 764 957
mp 744 280 958
intro 959
mp 715 949 960
mp 719 948 961
subst 946 158 5 764 962
mp 942 280 963
intro 964
gen 965
mp 161 746 966
intro 967
dne 968
mp 919 280 969
intro 970
= 8 205
imp 972 89
all 973
imp 974 89
spec 97 6 280
subst 975 0 1 886 976
mp 919 280 977
intro 978
mp 157 971 979
intro 980
dne 981
intro 982
gen 983
intro 984
gen 985
mp 923 938 986
mp 172 915 987
intro 988
= 158 0
imp 990 89
= 6 158
imp 992 89
all 993
imp 994 89
imp 991 995
imp 163 996
all 997
= 0 0
imp 999 89
= 0 158
imp 1001 89
all 1002
imp 1003 89
imp 1000 1004
ind 163
refl 0
law 1007
mp 999 280 1008
intro 1009
dne 1010
intro 1011
mp 1005 1006 1012
= 158 158
spec 993 1 280
refl 158
law 1016
mp 1014 1015 1017
intro 1018
intro 1019
intro 1020
gen 1021
mp 998 1013 1022
mp 164 989 1023
intro 1024
nz 1
law 1026
+ 5 158
= 1028 808
+ 1 6
= 1030 806
= 6 0
imp 1031 1032
+ 1 141
= 1034 13
= 141 5
imp 1035 1036
all 1037
spec 46 158 280
spec 1038 0 1039
spec 1033 5 1040
+ 17 6
= 1042 1
+ 141 5
= 1044 1
= 1 888
add0 5
law 1047
refl 808
law 1049
subst 1046 808 5 1048 1050
subst 1045 5 808 1051 280
+ 51 13
= 1 1044
+ 51 17
+ 1055 5
= 1056 1
+ 51 18
= 1058 771
= 25 42
spec 15 5 280
spec 1060 1 1061
refl 836
law 1063
subst 1059 8 13 1062 1064
+ 1055 1
+ 51 25
= 1066 1067
spec 838 5 839
spec 1068 1 1069
subst 1057 836 1053 1065 1070
= 1044 13
= 141 1
spec 1060 51 1061
+ 17 51
= 1 1075
= 1075 1
s 888
= 1078 158
refl 809
law 1080
subst 1079 808 5 1048 1081
addS 5 0
law 1083
subst 1077 809 6 1082 1084
refl 803
law 1086
subst 1076 803 6 1085 1087
subst 1073 803 773 1074 1088
refl 7
law 1090
subst 1072 6 773 1089 1091
subst 1045 835 1053 1071 1092
subst 1054 7 1053 1093 1091
+ 5 771
+ 17 773
= 1096 1
+ 17 771
= 1098 1067
+ 107 8
+ 5 108
= 1100 1101
all 1102
spec 34 5 280
spec 1103 51 1104
spec 1099 1 1105
subst 1097 836 1053 1065 1106
= 1042 25
refl 1028
law 1109
subst 1108 158 771 822 1110
subst 1043 1095 1053 1107 1111
subst 1043 1053 7 1094 1112
subst 1043 7 808 1052 1113
mp 1029 1041 1114
mp 990 1027 1115
mp 89 280 1116
intro 1117
gen 1118
mp 152 280 1119
intro 1120
dne 1121
intro 1122
gen 1123
mp 155 1025 1124
intro 1125
= 206 141
imp 1127 89
all 1128
imp 1129 89
spec 1128 1 280
+ 205 5
= 1132 158
= 1 750
refl 25
law 1135
subst 1134 25 5 280 1136
subst 761 5 25 1137 763
= 1132 1
+ 51 42
s 25
s 750
= 1 1142
= 1142 1
+ 42 51
+ 5 107
+ 1146 51
= 1147 1
+ 1 1055
= 1095 836
spec 34 1 280
spec 33 51 1151
spec 1150 17 1152
+ 1 1075
+ 5 845
= 1155 8
= 108 765
spec 15 17 280
spec 1157 51 1158
refl 1154
law 1160
subst 1156 1075 1055 1159 1161
+ 1146 1
= 1163 1101
spec 23 1 280
spec 22 17 1165
spec 1164 51 1166
subst 1148 1154 1149 1162 1167
subst 1148 1149 1140 1153 1168
s 42
= 1 1147
+ 42 0
s 1172
+ 1146 0
s 1174
= 1175 158
add0 42
law 1177
refl 1173
law 1179
subst 1176 1172 42 1178 1180
addS 42 0
law 1182
subst 1148 1173 1170 1181 1183
refl 1145
law 1185
subst 1171 1145 1170 1184 1186
= 1142 158
spec 1157 1 1158
refl 1141
law 1190
subst 1188 25 42 1189 1191
subst 1144 1170 1145 1187 1192
subst 1144 1145 1140 1169 1193
subst 1143 1141 1140 1194 1191
+ 828 5
= 1196 1
+ 51 750
= 1198 771
refl 1067
law 1200
subst 1199 25 42 1189 1201
= 829 776
spec 838 17 839
spec 1203 1 1204
subst 1197 1067 1140 1202 1205
= 1132 13
= 205 1
= 1 845
= 845 1
= 851 158
refl 1078
law 1212
subst 1211 888 17 890 1213
addS 17 0
law 1215
subst 1210 1078 141 1214 1216
refl 1075
law 1218
subst 1209 1075 141 1217 1219
subst 1208 1075 1055 1159 1220
refl 142
law 1222
subst 1207 141 1055 1221 1223
subst 1139 1066 1140 1206 1224
subst 1139 1140 1141 1195 1225
subst 1133 25 5 1138 1226
mp 143 1131 1227
intro 1228
mp 1130 280 1229
intro 1230
gen 1231
mp 102 280 1232
intro 1233
dne 1234
intro 1235
gen 1236
gen 1237
mp 149 1126 1238
intro 1239
* 239 107
+ 1241 1
= 1242 128
imp 1243 89
all 1244
imp 1245 89
* 259 122
+ 1247 1
= 1248 1241
imp 1249 89
all 1250
imp 1251 89
* 5 107
* 122 1
+ 1253 1254
+ 1241 1255
= 1256 128
spec 1250 1255 280
* 17 122
+ 1259 64
+ 1247 1260
* 1 107
= 1261 1262
+ 239 5
+ 259 17
= 1 1265
refl 1264
law 1267
subst 1266 1264 122 280 1268
subst 528 122 1264 1269 530
* 1265 5
+ 1259 1271
+ 1247 1272
* 1265 1
= 1273 1274
= 1 777
refl 108
law 1277
subst 1276 108 17 280 1278
subst 751 17 108 1279 758
= 1273 1
* 1 239
* 107 239
+ 1253 1283
+ 1282 1284
+ 64 1285
* 1264 108
* 1265 777
= 1 1288
= 1288 1
+ 5 239
* 1291 765
+ 17 259
+ 5 122
* 1293 1294
= 1295 1
+ 64 1253
+ 1282 1283
+ 1297 1298
* 5 17
+ 1300 1259
* 5 259
* 122 259
+ 1302 1303
+ 1301 1304
= 1305 1
+ 1253 1298
+ 64 1307
+ 1259 1304
+ 1300 1309
+ 1300 1
= 1310 1311
+ 1302 1
+ 1259 1313
+ 1259 1
+ 1302 1315
= 1314 1316
+ 1283 8
+ 1283 1
+ 5 1319
= 1318 1320
all 1321
spec 34 1253 280
spec 1322 1282 1323
spec 1317 1283 1324
refl 1308
law 1326
subst 1312 1307 1285 1325 1327
+ 1301 1
+ 1300 1315
= 1329 1330
* 17 107
+ 1332 5
+ 1333 1
+ 1332 8
= 1334 1335
all 1336
spec 23 64 280
spec 1337 1253 1338
spec 1331 1298 1339
subst 1306 1308 1286 1328 1340
* 5 765
* 239 765
+ 1342 1343
* 17 1294
* 259 1294
+ 1345 1346
= 1347 1
+ 1297 1343
+ 1301 1346
= 1350 1329
= 1346 1
* 239 1
+ 1353 1241
+ 492 1247
= 1355 1
+ 1282 1241
+ 1302 1247
= 1358 1313
* 259 1
* 1 259
= 1360 1361
spec 66 239 280
spec 1362 107 1363
refl 1357
law 1365
subst 1359 1241 1283 1364 1366
+ 1 1247
= 1355 1368
spec 1362 1 1363
refl 1354
law 1371
subst 1369 1353 1282 1370 1372
subst 1356 1357 1298 1367 1373
* 259 8
+ 492 1360
= 1375 1376
* 407 8
* 407 5
* 407 1
+ 1379 1380
= 1378 1381
all 1382
spec 74 239 280
spec 1383 1 1384
spec 1377 107 1385
subst 1352 1354 1298 1374 1386
refl 1349
law 1388
subst 1351 1343 1298 1387 1389
+ 1 1346
= 1347 1391
= 1345 1
+ 59 1253
+ 69 1259
+ 1 1259
= 1395 1396
* 1 17
= 70 1398
spec 66 5 280
spec 1399 1 1400
refl 1394
law 1402
subst 1397 59 64 1401 1403
* 107 8
* 107 1
+ 130 1406
= 1405 1407
all 1408
spec 74 5 280
spec 1409 1 1410
spec 72 107 1411
subst 1393 1394 1297 1404 1412
refl 1344
law 1414
subst 1392 1342 1297 1413 1415
subst 1348 1349 1299 1390 1416
* 1293 1
+ 70 1360
= 1418 1419
* 750 1
+ 1406 59
= 1421 1422
all 1423
spec 80 5 280
spec 1424 239 1425
spec 1420 765 1426
subst 1296 1344 1299 1417 1427
subst 1296 1299 1286 1341 1428
* 1291 108
* 1293 777
= 1431 1418
refl 1430
law 1433
subst 1432 108 765 783 1434
* 1 777
= 1288 1436
+ 1 259
= 485 1438
spec 15 239 280
spec 1439 5 1440
refl 1287
law 1442
subst 1437 1264 1291 1441 1443
subst 1290 1430 1292 1435 1444
subst 1290 1292 1286 1429 1445
subst 1289 1287 1286 1446 1443
+ 1282 1253
+ 64 1448
+ 1283 1449
+ 1302 1259
+ 1300 1451
+ 1303 1452
= 1453 1
+ 1283 1448
+ 64 1455
+ 1303 1451
+ 1300 1457
= 1458 1311
= 1457 1
+ 1283 1253
+ 1282 1461
+ 1303 1259
+ 1302 1463
= 1464 1313
+ 1303 1
+ 1 1303
= 1466 1467
spec 15 1283 280
spec 1468 1253 1469
refl 1462
law 1471
subst 1465 1461 1284 1470 1472
+ 1303 1313
+ 1302 1466
= 1474 1475
* 239 407
+ 1477 8
+ 1477 1
+ 5 1479
= 1478 1480
all 1481
spec 34 1283 280
spec 1482 1282 1483
spec 1476 1253 1484
subst 1460 1462 1285 1473 1485
refl 1456
law 1487
subst 1459 1455 1285 1486 1488
+ 1303 1311
+ 1300 1466
= 1490 1491
spec 1482 64 1483
spec 1492 1448 1493
subst 1454 1456 1286 1489 1494
* 1264 1
+ 1253 1496
+ 1283 1497
+ 1303 1272
= 1499 1466
= 1272 1
+ 64 1282
+ 1253 1502
+ 1300 1302
+ 1259 1504
= 1505 1
+ 1253 1282
+ 64 1507
+ 1259 1302
+ 1300 1509
= 1510 1311
= 1315 1396
spec 15 1253 280
spec 1512 1282 1513
refl 1508
law 1515
subst 1511 1507 1448 1514 1516
+ 1259 1311
= 1518 1330
spec 1322 64 1323
spec 1519 1282 1520
subst 1506 1508 1449 1517 1521
= 1272 1315
= 1271 1
* 1291 1
* 1293 5
= 1526 1
+ 59 1353
+ 69 492
= 1529 1
+ 64 1353
+ 1300 492
= 1532 1311
refl 1531
law 1534
subst 1533 1353 1282 1370 1535
+ 1 492
= 1529 1537
refl 1528
law 1539
subst 1538 59 64 1401 1540
subst 1530 1531 1502 1536 1541
spec 1420 1 1426
subst 1527 1528 1502 1542 1543
= 1271 64
refl 1496
law 1546
subst 1545 1264 1291 1441 1547
subst 1524 1525 1502 1544 1548
refl 1497
law 1550
subst 1523 1496 1502 1549 1551
subst 1501 1503 1449 1522 1552
refl 1498
law 1554
subst 1500 1497 1449 1553 1555
+ 1 1272
= 1273 1557
+ 1241 1497
refl 1559
law 1560
subst 1558 1241 1283 1364 1561
subst 1281 1498 1450 1556 1562
subst 1281 1450 1286 1495 1563
subst 1281 1286 1287 1447 1564
subst 1275 108 17 1280 1565
subst 1263 1264 122 1270 1566
mp 1257 1258 1567
intro 1568
mp 1252 280 1569
intro 1570
gen 1571
mp 111 280 1572
intro 1573
dne 1574
mp 1246 280 1575
intro 1576
gen 1577
mp 126 280 1578
intro 1579
dne 1580
intro 1581
intro 1582
gen 1583
gen 1584
gen 1585
gen 1586
mp 140 1240 1587
intro 1588
= 123 17
imp 1590 89
all 1591
imp 1592 89
+ 122 8
= 1594 17
spec 359 8 280
+ 239 18
= 1597 1
= 1597 13
+ 239 17
= 1 1600
refl 777
law 1602
subst 1601 777 107 280 1603
subst 550 107 777 1604 552
+ 1 1294
+ 777 1
+ 1600 5
= 1 1608
= 1608 1
+ 1294 1
+ 17 239
+ 1612 5
= 1613 1
+ 5 780
spec 1103 1 1104
spec 32 122 1616
+ 5 123
+ 17 1264
= 1619 25
+ 1 239
= 357 1621
spec 15 122 280
spec 1622 1 1623
refl 1618
law 1625
subst 1620 123 780 1624 1626
+ 1612 1
+ 17 357
= 1628 1629
+ 750 1
= 1631 1100
all 1632
spec 23 5 280
spec 1633 122 1634
spec 1630 1 1635
subst 1614 1618 1615 1627 1636
subst 1614 1615 1606 1617 1637
= 1608 13
spec 1622 5 1623
refl 1607
law 1641
subst 1639 777 1294 1640 1642
subst 1610 1611 1606 1638 1643
subst 1609 1607 1606 1644 1642
+ 122 13
+ 5 17
+ 239 1647
= 1648 1
+ 1 777
+ 5 1600
= 1651 8
refl 1650
law 1653
subst 1652 777 1294 1640 1654
+ 259 8
+ 5 485
= 1656 1657
all 1658
spec 34 122 280
spec 1659 1 1660
spec 792 5 1661
subst 1649 1650 1606 1655 1662
= 1597 357
refl 1594
law 1665
subst 1664 8 13 1062 1666
subst 1598 1646 1606 1663 1667
subst 1598 1606 1607 1645 1668
subst 1599 777 107 1605 1669
subst 1598 108 17 1280 1670
mp 1595 1596 1671
intro 1672
mp 361 280 1673
intro 1674
gen 1675
mp 111 280 1676
intro 1677
dne 1678
mp 1593 280 1679
intro 1680
gen 1681
mp 111 280 1682
intro 1683
dne 1684
intro 1685
intro 1686
gen 1687
gen 1688
gen 1689
mp 121 1589 1690
intro 1691
= 808 1
spec 101 0 280
= 888 1
subst 1695 5 1 280 1048
mp 1693 1694 1696
intro 1697
intro 1698
gen 1699
gen 1700
mp 106 1692 1701
intro 1702
spec 95 1 280
spec 3 1 280
mp 3 1704 1705
intro 1706
gen 1707
mp 98 1703 1708
intro 1709
= 806 1
spec 90 0 280
mp 1711 1712 812
intro 1713
gen 1714
mp 93 1710 1715
intro 1716
* 69 158
* 5 158
* 17 1719
= 1718 1720
imp 84 1721
all 1722
* 59 0
* 1 0
* 5 1725
= 1724 1726
ind 84
* 69 0
= 1729 1
= 0 1
* 5 0
* 17 0
= 1733 70
= 1 1732
mul0 1
law 1736
refl 1725
law 1738
subst 1735 1725 0 1737 1739
refl 1732
law 1741
subst 1734 0 1725 1740 1742
= 1 1733
mul0 5
law 1745
subst 1744 1732 0 1746 1742
subst 1731 1732 1726 1743 1747
mul0 59
law 1749
subst 1730 0 1726 1748 1750
mp 1727 1728 1751
* 284 6
= 1753 1
+ 82 69
* 284 5
+ 1756 284
= 1757 1
+ 83 69
* 107 69
+ 1760 284
= 1761 1
+ 59 5
* 17 1763
+ 69 17
* 107 1765
= 1766 1406
* 17 6
= 1 1768
mulS 5 1
law 1770
refl 1719
law 1772
subst 1769 1719 1763 1771 1773
refl 1764
law 1775
subst 1767 1763 1719 1774 1776
= 1 1766
+ 69 1
* 107 1779
+ 1760 1406
= 1780 1781
* 122 8
+ 338 1254
= 1783 1784
all 1785
spec 74 17 280
spec 1786 59 1787
spec 1782 5 1788
subst 1778 1764 1759 1789 1776
subst 1762 1764 1720 1777 1790
+ 1 284
= 1757 1792
refl 1755
law 1794
subst 1793 82 83 280 1795
subst 1758 1759 1720 1791 1796
mulS 69 1
law 1798
subst 1754 1755 1720 1797 1799
intro 1800
gen 1801
mp 1723 1752 1802
gen 1803
gen 1804
mp 87 1717 1805
intro 1806
+ 107 17
* 1808 5
= 1809 1
* 1 18
* 5 1808
= 1812 1
+ 1398 64
+ 1253 1300
= 1815 1
+ 70 64
+ 130 1300
+ 130 1
= 1818 1819
spec 66 1 280
spec 65 5 1821
refl 1817
law 1823
subst 1820 64 59 1822 1824
+ 1 1300
= 1815 1826
spec 65 17 1821
refl 1814
law 1829
subst 1827 1398 70 1828 1830
subst 1816 1817 77 1825 1831
* 5 108
+ 1253 59
= 1833 1834
spec 74 1 280
spec 73 17 1836
spec 1835 5 1837
subst 1813 1814 77 1832 1838
* 1808 1
* 1 1808
= 1840 1841
spec 66 18 280
spec 1842 1 1843
subst 1810 1811 77 1839 1844
gen 1845
gen 1846
gen 1847
mp 81 1807 1848
intro 1849
* 17 1028
* 17 158
+ 69 1852
= 1851 1853
imp 72 1854
all 1855
* 5 806
+ 59 1732
= 1857 1858
ind 72
* 17 808
= 1861 1
= 69 1
+ 59 0
+ 69 0
= 1865 1779
refl 1864
law 1867
subst 1866 0 1732 1747 1868
= 1 1865
add0 59
law 1871
subst 1870 1864 59 1872 1868
subst 1863 1864 1858 1869 1873
= 1861 70
refl 1857
law 1876
subst 1875 806 1 812 1877
subst 1862 59 1858 1874 1878
mp 1859 1860 1879
* 107 1042
= 1881 1
* 17 9
s 18
* 107 1884
= 1885 1
+ 68 17
* 107 18
+ 1888 107
= 1889 1
+ 71 17
+ 284 130
+ 1892 107
= 1893 1
+ 70 17
+ 69 1895
+ 130 107
+ 284 1897
= 1898 285
* 107 6
= 1 1900
mulS 17 1
law 1902
refl 1852
law 1904
subst 1901 1852 1895 1903 1905
refl 1896
law 1907
subst 1899 1895 1852 1906 1908
+ 1892 1
+ 284 1819
= 1910 1911
+ 294 5
+ 1913 1
+ 294 8
= 1914 1915
all 1916
spec 23 69 280
spec 1917 70 1918
spec 1912 17 1919
subst 1894 1896 1853 1909 1920
= 1889 765
refl 1887
law 1923
subst 1922 68 71 280 1924
subst 1890 1891 1853 1921 1925
mulS 17 8
law 1927
subst 1886 1887 1853 1926 1928
= 1881 1406
addS 5 1
law 1931
refl 1851
law 1933
subst 1930 1028 9 1932 1934
subst 1882 1883 1853 1929 1935
intro 1936
gen 1937
mp 1856 1880 1938
gen 1939
gen 1940
mp 75 1850 1941
intro 1942
* 158 5
= 1719 1944
imp 65 1945
all 1946
= 1725 48
ind 65
= 1732 1
* 0 5
= 1 1951
spec 49 1 280
refl 48
law 1954
subst 1952 48 0 1953 1955
subst 1950 0 48 1956 1737
mp 1948 1949 1957
= 1768 1
= 1765 1
+ 64 5
* 6 17
= 1 1962
spec 62 1 280
spec 61 5 1964
refl 1944
law 1966
subst 1963 1944 1961 1965 1967
= 1765 42
refl 1763
law 1970
subst 1969 59 64 280 1971
subst 1960 1961 1944 1968 1972
subst 1959 1763 1944 1973 1771
intro 1974
gen 1975
mp 1947 1958 1976
gen 1977
mp 67 1943 1978
intro 1979
* 6 158
+ 1719 158
= 1981 1982
imp 61 1983
all 1984
* 158 0
+ 1725 0
= 1986 1987
ind 61
* 6 0
= 1990 1
+ 1732 0
= 1 1992
add0 1725
law 1994
refl 1987
law 1996
subst 1993 1987 1725 1995 1997
subst 1731 1725 1987 1998 1740
mul0 158
law 2000
subst 1991 0 1987 1999 2001
mp 1988 1989 2002
* 141 6
= 2004 1
+ 58 6
* 141 5
+ 2007 141
= 2008 1
+ 60 6
+ 69 5
+ 2011 141
= 2012 1
+ 60 5
s 2014
+ 2011 17
s 2016
= 2017 1
+ 1763 1
s 2019
+ 1765 5
s 2021
= 2022 1
+ 1763 158
+ 1765 6
= 2025 1030
refl 2024
law 2027
subst 2026 1763 1719 1774 2028
= 1 2025
addS 1763 1
law 2031
subst 2030 2024 2020 2032 2028
subst 2023 2024 1982 2029 2033
= 2017 158
+ 2011 1
+ 1779 5
= 2036 2037
+ 284 5
+ 2039 1
+ 285 5
= 2040 2041
all 2042
spec 29 59 280
spec 2043 1 2044
spec 2038 5 2045
refl 2015
law 2047
subst 2035 2014 2019 2046 2048
subst 2018 2020 1982 2034 2049
addS 60 5
law 2051
subst 2013 2015 1982 2050 2052
= 2008 1034
refl 2006
law 2055
subst 2054 58 60 280 2056
subst 2009 2010 1982 2053 2057
mulS 6 1
law 2059
subst 2005 2006 1982 2058 2060
intro 2061
gen 2062
mp 1985 2003 2063
gen 2064
mp 63 1980 2065
intro 2066
* 51 158
= 2068 158
imp 56 2069
all 2070
* 51 0
= 2072 0
ind 56
mul0 51
law 2075
mp 2073 2074 2076
* 51 6
= 2078 1
+ 55 51
* 51 5
+ 2081 51
= 2082 1
+ 55 0
s 2084
+ 2081 0
s 2086
= 2087 1
s 55
s 2081
= 2090 158
refl 2089
law 2092
subst 2091 55 1 280 2093
= 2087 158
add0 55
law 2096
refl 2085
law 2098
subst 2095 2084 55 2097 2099
subst 2088 2089 158 2094 2100
addS 55 0
law 2102
subst 2083 2085 158 2101 2103
mulS 51 1
law 2105
subst 2079 2080 158 2104 2106
intro 2107
gen 2108
mp 2071 2077 2109
mp 57 2067 2110
intro 2111
* 5 51
= 2113 1
+ 1725 1
+ 1732 5
= 2116 1
= 2116 13
refl 2115
law 2119
subst 2118 1725 0 1737 2120
subst 2117 2 1 1705 2121
mulS 1 0
law 2123
subst 2114 2115 1 2122 2124
gen 2125
mp 54 2112 2126
intro 2127
* 0 158
= 2129 0
imp 49 2130
all 2131
* 0 0
= 2133 0
ind 49
mul0 0
law 2136
mp 2134 2135 2137
* 0 6
= 2139 1
+ 48 0
+ 1951 0
= 2142 1
add0 48
law 2144
subst 2143 48 0 280 2145
mulS 0 1
law 2147
subst 2140 2141 0 2146 2148
intro 2149
gen 2150
mp 2132 2138 2151
mp 50 2128 2152
intro 2153
= 108 25
= 107 17
imp 2155 2156
= 123 8
= 122 5
imp 2158 2159
all 2160
spec 40 17 280
spec 2161 5 2162
spec 2157 1 2163
= 750 1
= 1146 1
spec 14 5 801
subst 2166 13 8 2167 280
subst 2165 42 8 2168 1189
mp 36 2164 2169
intro 2170
gen 2171
gen 2172
gen 2173
mp 47 2154 2174
intro 2175
+ 17 158
= 2177 1028
imp 2178 37
imp 38 2179
all 2180
= 808 806
imp 2182 99
ind 38
subst 1695 806 1 812 280
subst 725 808 1 2185 1051
intro 2186
mp 2183 2184 2187
= 1141 9
inj 25 8
law 2190
+ 107 6
= 2192 1
subst 2193 1028 9 1932 280
= 1 2192
addS 17 1
law 2196
refl 2177
law 2198
subst 2195 2177 1141 2197 2199
subst 1144 2177 9 2194 2200
mp 2189 2191 2201
mp 36 280 2202
intro 2203
intro 2204
gen 2205
mp 2181 2188 2206
gen 2207
gen 2208
mp 41 2176 2209
intro 2210
+ 107 18
= 2212 1
+ 1808 5
= 2214 1
+ 1647 1
+ 17 107
+ 2217 1
+ 17 108
= 2218 2219
spec 1633 17 1634
spec 2220 1 2221
= 2214 13
spec 1157 5 1158
refl 19
law 2225
subst 2223 18 1647 2224 2226
subst 2215 2216 31 2222 2227
= 1 2214
+ 1808 1
+ 107 25
= 2230 2231
= 1607 1594
all 2233
spec 23 17 280
spec 2234 5 2235
spec 2232 1 2236
subst 2229 19 20 2237 2226
subst 2213 19 31 2228 2238
gen 2239
gen 2240
gen 2241
mp 35 2211 2242
intro 2243
+ 17 13
+ 750 17
= 1 2246
spec 2234 1 2235
spec 1632 5 2248
refl 26
law 2250
subst 2247 26 2245 2249 2251
= 2212 108
refl 20
law 2254
subst 2253 8 13 1062 2255
subst 2213 2245 26 2252 2256
subst 2215 20 26 2257 2237
gen 2258
gen 2259
gen 2260
mp 30 2244 2261
intro 2262
+ 18 158
+ 17 1028
= 2264 2265
imp 21 2266
all 2267
+ 8 0
+ 5 806
= 2269 2270
ind 21
+ 18 0
= 2273 1
= 18 25
= 1 808
refl 806
law 2277
subst 2276 806 1 812 2278
refl 8
law 2280
subst 2275 1 806 2279 2281
add0 8
law 2283
subst 2274 8 2270 2282 2284
mp 2271 2272 2285
+ 1808 6
= 2287 1
s 19
s 2214
= 2290 1
s 20
s 2212
= 2293 1
+ 17 9
+ 107 1884
= 2296 108
= 1 1042
subst 2298 1028 9 1932 1110
refl 2295
law 2300
subst 2297 9 1028 2299 2301
= 1 2296
addS 17 8
law 2304
subst 2303 2295 2292 2305 2301
subst 2294 2295 2265 2302 2306
= 2290 158
refl 2289
law 2309
subst 2308 19 20 280 2310
subst 2291 2292 2265 2307 2311
addS 18 1
law 2313
subst 2288 2289 2265 2312 2314
intro 2315
gen 2316
mp 2268 2286 2317
gen 2318
gen 2319
mp 24 2263 2320
intro 2321
+ 158 5
= 1028 2323
imp 14 2324
all 2325
= 806 2
ind 14
+ 0 5
= 1 2329
refl 2
law 2331
subst 2330 2 1 1705 2332
subst 1693 1 2 2333 812
mp 2327 2328 2334
= 1884 1
s 13
+ 6 17
= 1 2338
spec 11 1 280
spec 10 5 2340
refl 2323
law 2342
subst 2339 2323 2337 2341 2343
= 1884 158
refl 9
law 2346
subst 2345 8 13 280 2347
subst 2336 2337 2323 2344 2348
subst 1043 9 2323 2349 1932
intro 2350
gen 2351
mp 2326 2335 2352
gen 2353
mp 16 2322 2354
intro 2355
+ 6 158
s 1028
= 2357 2358
imp 10 2359
all 2360
+ 158 0
= 2362 807
ind 10
+ 6 0
= 2365 1
subst 992 1 806 2279 1017
add0 158
law 2368
subst 2366 158 807 2367 2369
mp 2363 2364 2370
+ 141 6
= 2372 1
s 7
s 1044
= 2375 1
s 9
s 1884
= 2378 158
refl 2377
law 2380
subst 2379 9 1028 2299 2381
= 2375 158
refl 2374
law 2384
subst 2383 7 9 280 2385
subst 2376 2377 2358 2382 2386
addS 6 1
law 2388
subst 2373 2374 2358 2387 2389
intro 2390
gen 2391
mp 2361 2371 2392
gen 2393
mp 12 2356 2394
intro 2395
+ 0 158
= 2397 158
imp 3 2398
all 2399
+ 0 0
= 2401 0
ind 3
add0 0
law 2404
mp 2402 2403 2405
+ 0 6
= 2407 1
s 2
s 2329
= 2410 158
refl 2409
law 2412
subst 2411 2 1 280 2413
addS 0 1
law 2415
subst 2408 2409 158 2414 2416
intro 2417
gen 2418
mp 2400 2406 2419
mp 4 2396 2420"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((n3 * n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((n3 * n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((n3 * n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = ((Nat.succ n3) * (Nat.succ n3))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → False) → (∀ n3 : Nat, (((∃ n4 : Nat, (((n3 * n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = ((Nat.succ n3) * (Nat.succ n3))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
