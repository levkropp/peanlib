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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 1
= 3 10
imp 11 6
= 2 3
imp 13 6
all 14
imp 15 6
imp 12 16
imp 9 17
imp 17 9
imp 19 6
imp 18 20
imp 21 6
all 22
all 23"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
= 8 6
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
+ 51 5
+ 66 1
= 67 18
imp 68 38
all 69
imp 70 38
imp 71 56
all 72
all 73
all 74
= 1 0
imp 76 38
s 1
= 5 78
imp 79 38
all 80
imp 81 38
imp 77 82
all 83
imp 43 38
s 17
+ 86 1
= 87 5
imp 88 38
all 89
imp 90 38
imp 85 91
imp 47 92
all 93
all 94
= 87 6
imp 96 38
all 97
imp 98 38
imp 99 47
all 100
all 101
imp 80 47
= 25 6
imp 104 38
all 105
imp 106 38
imp 103 107
imp 107 103
hyp
s 51
+ 111 1
= 112 6
imp 113 38
all 114
imp 115 38
imp 116 60
spec 101 5 110
spec 117 1 118
= 17 1
imp 120 38
= 112 5
imp 122 38
all 123
imp 124 38
imp 121 125
imp 60 126
spec 94 5 110
spec 127 78 128
mp 107 129 110
mp 80 130 110
mp 99 119 131
intro 132
intro 133
mp 109 110 134
v n4
+ 136 1
= 137 17
imp 138 38
all 139
imp 140 38
= 137 5
imp 142 38
all 143
imp 144 38
imp 47 145
imp 141 146
all 147
spec 64 5 110
spec 148 1 149
spec 62 78 150
mp 80 110 110
mp 47 151 152
spec 41 1 110
mp 41 153 154
mp 107 110 155
intro 156
imp 120 60
spec 49 5 110
spec 158 78 159
mp 79 160 110
mp 107 110 161
intro 162
mp 80 157 163
intro 164
dne 165
intro 166
mp 108 135 167
intro 168
gen 169
gen 170
intro 171
s 0
+ 17 173
+ 174 1
+ 5 173
= 175 176
imp 177 38
all 178
imp 179 38
+ 136 5
+ 181 1
= 182 18
imp 183 38
all 184
imp 185 38
imp 186 141
all 187
spec 74 5 110
spec 188 1 189
spec 72 173 190
= 87 176
imp 192 38
all 193
imp 194 38
= 175 86
imp 196 38
all 197
imp 198 38
+ 51 173
+ 200 1
= 201 111
imp 202 38
all 203
imp 204 38
= 201 5
imp 206 38
all 207
imp 208 38
imp 125 209
imp 205 210
+ 1 173
+ 136 173
+ 213 1
= 214 17
imp 215 38
all 216
imp 217 38
= 214 5
imp 219 38
all 220
imp 221 38
imp 47 222
imp 218 223
all 224
spec 64 176 110
spec 225 6 226
spec 211 212 227
= 176 6
= 174 1
imp 230 209
spec 49 176 110
spec 231 6 232
+ 173 5
= 1 86
= 86 1
+ 1 17
= 25 237
spec 15 5 110
spec 238 173 239
= 1 174
+ 5 0
s 242
+ 17 0
s 244
= 245 78
add0 5
law 247
refl 243
law 249
subst 246 242 5 248 250
addS 5 0
law 252
subst 230 243 6 251 253
refl 176
law 255
subst 241 176 6 254 256
subst 236 176 234 240 257
refl 6
law 259
subst 235 6 234 258 260
subst 230 234 6 261 240
mp 229 233 262
mp 199 228 263
= 7 176
imp 265 38
all 266
imp 267 38
= 112 86
imp 269 38
all 270
imp 271 38
imp 91 125
imp 272 273
s 136
+ 275 1
= 276 17
imp 277 38
all 278
imp 279 38
= 276 5
imp 281 38
all 282
imp 283 38
imp 47 284
imp 280 285
all 286
spec 64 6 110
spec 287 78 288
spec 274 212 289
mp 99 290 110
= 78 212
= 6 1
imp 293 91
spec 49 78 110
spec 294 212 295
+ 173 1
= 1 176
spec 15 1 110
spec 14 173 299
refl 212
law 301
subst 298 212 297 300 302
= 176 1
+ 1 0
s 305
= 243 78
add0 1
law 308
refl 306
law 310
subst 307 305 1 309 311
addS 1 0
law 313
subst 304 306 78 312 314
subst 298 212 78 315 302
subst 293 212 297 300 316
subst 293 297 212 303 317
mp 292 296 318
mp 268 291 319
mp 195 264 320
mp 180 191 321
intro 322
gen 323
gen 324
mp 102 172 325
intro 326
= 112 17
imp 328 38
all 329
imp 330 38
spec 83 1 110
mp 77 332 110
= 276 51
imp 334 38
all 335
imp 336 38
spec 335 1 110
+ 275 5
= 339 1
= 1 51
+ 136 17
= 1 342
refl 66
law 344
subst 343 66 17 110 345
refl 17
law 347
subst 341 17 66 346 348
= 339 137
= 1 17
refl 5
law 352
subst 351 5 78 110 353
+ 1 51
+ 173 355
+ 51 78
+ 136 6
= 1 358
= 358 1
+ 51 297
+ 136 234
= 362 1
+ 173 52
+ 173 181
= 365 297
+ 1 136
= 137 367
spec 15 51 110
spec 368 1 369
refl 364
law 371
subst 366 52 355 370 372
+ 136 297
+ 173 137
= 374 375
v n5
+ 377 8
+ 377 1
+ 5 379
= 378 380
all 381
spec 29 51 110
spec 382 173 383
spec 376 1 384
subst 363 364 356 373 385
= 358 137
refl 357
law 388
subst 387 78 297 317 389
subst 360 361 356 386 390
subst 359 357 356 391 389
+ 173 51
+ 393 1
+ 173 136
+ 395 5
= 396 1
+ 395 1
= 398 375
+ 234 1
+ 173 8
= 400 401
all 402
spec 23 173 110
spec 403 51 404
spec 399 1 405
subst 397 364 356 373 406
= 339 13
= 275 1
spec 368 173 369
= 1 213
= 213 1
+ 51 0
s 413
+ 136 0
s 415
= 416 78
add0 51
law 418
refl 414
law 420
subst 417 413 51 419 421
addS 51 0
law 423
subst 412 414 111 422 424
refl 200
law 426
subst 411 200 111 425 427
subst 409 200 393 410 428
refl 112
law 430
subst 408 111 393 429 431
subst 340 394 356 407 432
subst 340 356 357 392 433
subst 350 78 5 354 434
subst 340 66 17 349 435
mp 328 338 436
intro 437
mp 337 110 438
intro 439
gen 440
mp 81 333 441
intro 442
dne 443
mp 331 110 444
intro 445
= 51 1
= 51 52
= 1 5
refl 1
law 450
subst 449 1 0 110 451
= 1 413
add0 17
law 454
refl 244
law 456
subst 453 244 17 455 457
subst 448 0 1 452 458
subst 447 25 5 110 459
mp 32 110 460
intro 461
dne 462
mp 331 110 463
intro 464
mp 77 446 465
intro 466
dne 467
mp 331 110 468
intro 469
gen 470
mp 46 110 471
intro 472
dne 473
intro 474
intro 475
gen 476
gen 477
mp 95 327 478
intro 479
= 78 0
imp 481 38
= 6 78
imp 483 38
all 484
imp 485 38
imp 482 486
imp 83 487
all 488
= 0 0
imp 490 38
= 0 78
imp 492 38
all 493
imp 494 38
imp 491 495
ind 83
refl 0
law 498
mp 490 110 499
intro 500
dne 501
intro 502
mp 496 497 503
= 78 78
spec 484 1 110
refl 78
law 507
mp 505 506 508
intro 509
intro 510
intro 511
gen 512
mp 489 504 513
mp 84 480 514
intro 515
= 137 51
imp 517 38
all 518
imp 519 38
spec 518 1 110
+ 52 5
= 522 18
= 182 52
= 181 51
imp 524 525
+ 377 17
+ 527 1
= 528 8
= 527 5
imp 529 530
all 531
spec 35 52 110
spec 532 17 533
spec 526 5 534
+ 181 17
= 536 1
+ 5 51
+ 1 538
+ 342 5
= 1 540
= 540 1
+ 538 1
+ 17 136
+ 544 5
= 545 1
+ 5 355
+ 51 8
+ 5 52
= 548 549
all 550
spec 29 5 110
spec 551 1 552
spec 27 51 553
+ 17 181
= 555 25
refl 549
law 557
subst 556 52 355 370 558
+ 544 1
+ 17 137
= 560 561
= 67 548
all 563
spec 23 5 110
spec 564 51 565
spec 562 1 566
subst 546 549 547 559 567
subst 546 547 539 554 568
= 540 13
spec 368 5 369
refl 67
law 572
subst 570 66 538 571 573
subst 542 543 539 569 574
subst 541 67 539 575 573
+ 355 5
+ 5 136
+ 578 17
= 579 1
+ 1 66
+ 5 342
= 582 8
refl 581
law 584
subst 583 66 538 571 585
+ 578 1
+ 5 137
= 587 588
spec 23 1 110
spec 22 51 590
spec 589 5 591
subst 580 581 539 586 592
= 536 237
refl 522
law 595
subst 594 52 355 370 596
subst 537 577 539 593 597
subst 537 539 67 576 598
subst 537 67 18 110 599
mp 523 535 600
mp 53 521 601
intro 602
mp 520 110 603
intro 604
gen 605
mp 70 110 606
intro 607
dne 608
intro 609
gen 610
gen 611
gen 612
mp 75 516 613
intro 614
= 379 51
imp 616 38
all 617
imp 618 38
+ 136 8
= 620 17
spec 617 8 110
+ 377 18
= 623 1
= 1 181
refl 52
law 626
subst 625 52 17 110 627
subst 341 17 52 628 348
= 623 13
= 1 136
= 1 527
refl 181
law 633
subst 632 181 51 110 634
refl 51
law 636
subst 631 51 181 635 637
+ 1 578
+ 527 5
= 1 640
= 640 1
+ 17 377
+ 643 5
= 644 1
+ 5 367
spec 27 136 553
+ 377 5
+ 17 648
= 649 25
+ 1 377
= 379 651
spec 15 136 110
spec 652 1 653
refl 588
law 655
subst 650 137 367 654 656
+ 643 1
+ 17 379
= 658 659
spec 564 136 565
spec 660 1 661
subst 645 588 646 657 662
subst 645 646 639 647 663
= 640 13
spec 652 5 653
refl 182
law 667
subst 665 181 578 666 668
subst 642 587 639 664 669
subst 641 182 639 670 668
+ 136 13
+ 5 17
+ 377 673
= 674 1
+ 1 181
+ 5 527
= 677 8
refl 676
law 679
subst 678 181 578 666 680
v n6
+ 682 8
+ 682 1
+ 5 684
= 683 685
all 686
spec 29 136 110
spec 687 1 688
spec 381 5 689
subst 675 676 639 681 690
= 623 379
spec 238 1 239
refl 620
law 694
subst 692 8 13 693 695
subst 624 672 639 691 696
subst 624 639 182 671 697
subst 630 181 51 638 698
subst 624 52 17 629 699
mp 621 622 700
intro 701
mp 619 110 702
intro 703
gen 704
mp 55 110 705
intro 706
dne 707
mp 141 110 708
intro 709
gen 710
mp 55 110 711
intro 712
dne 713
intro 714
intro 715
gen 716
gen 717
gen 718
mp 65 615 719
intro 720
= 242 1
spec 45 0 110
= 244 1
subst 724 5 1 110 248
mp 722 723 725
intro 726
intro 727
gen 728
gen 729
mp 50 721 730
intro 731
= 212 78
spec 39 173 110
= 1 6
subst 735 78 297 317 508
subst 304 297 78 736 300
mp 733 734 737
intro 738
gen 739
mp 42 732 740
intro 741
+ 17 78
+ 5 78
= 743 744
imp 745 32
imp 33 746
all 747
= 242 305
imp 749 43
ind 33
subst 724 305 1 309 110
= 1 244
refl 242
law 754
subst 753 242 5 248 755
subst 120 242 1 752 756
intro 757
mp 750 751 758
s 25
= 760 9
inj 25 8
law 762
s 66
= 764 1
+ 51 6
= 766 1
addS 5 1
law 768
subst 767 744 9 769 110
= 1 766
addS 17 1
law 772
refl 743
law 774
subst 771 743 760 773 775
subst 765 743 9 770 776
mp 761 763 777
mp 31 110 778
intro 779
intro 780
gen 781
mp 748 759 782
gen 783
gen 784
mp 36 742 785
intro 786
+ 51 18
= 788 1
+ 51 17
+ 790 5
= 791 1
+ 673 1
+ 17 51
+ 794 1
+ 17 52
= 795 796
spec 564 17 565
spec 797 1 798
= 791 13
= 52 355
spec 15 17 110
spec 801 5 802
refl 19
law 804
subst 800 18 673 803 805
subst 792 793 26 799 806
= 1 791
+ 790 1
+ 51 25
= 809 810
= 182 620
all 812
spec 23 17 110
spec 813 5 814
spec 811 1 815
subst 808 19 20 816 805
subst 789 19 26 807 817
gen 818
gen 819
gen 820
mp 30 787 821
intro 822
+ 18 78
+ 17 744
= 824 825
imp 21 826
all 827
+ 8 0
+ 5 305
= 829 830
ind 21
+ 18 0
= 833 1
= 18 25
= 1 242
refl 305
law 837
subst 836 305 1 309 838
refl 8
law 840
subst 835 1 305 839 841
add0 8
law 843
subst 834 8 830 842 844
mp 831 832 845
+ 790 6
= 847 1
s 19
s 791
= 850 1
s 20
s 788
= 853 1
+ 17 9
s 18
+ 51 856
= 857 52
+ 17 6
= 1 859
refl 744
law 861
subst 860 744 9 769 862
refl 855
law 864
subst 858 9 744 863 865
= 1 857
addS 17 8
law 868
subst 867 855 852 869 865
subst 854 855 825 866 870
= 850 78
refl 849
law 873
subst 872 19 20 110 874
subst 851 852 825 871 875
addS 18 1
law 877
subst 848 849 825 876 878
intro 879
gen 880
mp 828 846 881
gen 882
gen 883
mp 24 823 884
intro 885
+ 78 5
= 744 887
imp 14 888
all 889
= 305 2
ind 14
+ 0 5
= 1 893
spec 3 1 110
refl 2
law 896
subst 894 2 1 895 897
subst 722 1 2 898 309
mp 891 892 899
= 859 1
= 856 1
s 13
+ 6 17
= 1 904
spec 11 1 110
spec 10 5 906
refl 887
law 908
subst 905 887 903 907 909
= 856 78
refl 9
law 912
subst 911 8 13 110 913
subst 902 903 887 910 914
subst 901 9 887 915 769
intro 916
gen 917
mp 890 900 918
gen 919
mp 16 886 920
intro 921
+ 6 78
s 744
= 923 924
imp 10 925
all 926
+ 78 0
= 928 306
ind 10
+ 6 0
= 931 1
subst 483 1 305 839 508
add0 78
law 934
subst 932 78 306 933 935
mp 929 930 936
+ 86 6
= 938 1
s 7
+ 86 5
s 941
= 942 1
s 9
s 856
= 945 78
refl 944
law 947
subst 946 9 744 863 948
= 942 78
refl 940
law 951
subst 950 7 9 110 952
subst 943 944 924 949 953
addS 6 1
law 955
subst 939 940 924 954 956
intro 957
gen 958
mp 927 937 959
gen 960
mp 12 922 961
intro 962
+ 0 78
= 964 78
imp 3 965
all 966
+ 0 0
= 968 0
ind 3
add0 0
law 971
mp 969 970 972
+ 0 6
= 974 1
s 2
s 893
= 977 78
refl 976
law 979
subst 978 2 1 110 980
addS 0 1
law 982
subst 975 976 78 981 983
intro 984
gen 985
mp 967 973 986
mp 4 963 987"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))))))) :=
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
