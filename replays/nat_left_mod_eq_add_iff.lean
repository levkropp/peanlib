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
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
+ 0 5
v n0
* 1 7
+ 6 8
= 4 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
* 0 7
= 18 2
imp 19 11
all 20
imp 21 11
imp 17 22
imp 22 17
imp 24 11
imp 23 25
imp 26 11
all 27
all 28
all 29"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 17 114
v n5
* 234 5
+ 233 235
+ 17 99
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
* 114 5
+ 99 261
* 114 1
+ 17 263
= 262 264
imp 265 76
all 266
imp 267 76
imp 268 76
all 269
imp 270 76
+ 17 261
+ 99 263
= 272 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 271 280
all 281
all 282
all 283
imp 255 246
all 285
all 286
all 287
all 288
imp 229 225
all 290
all 291
+ 99 17
+ 293 263
= 262 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 206 301
imp 301 206
hyp
+ 0 263
= 272 305
imp 306 76
all 307
imp 308 76
imp 309 76
all 310
imp 311 76
+ 17 235
+ 0 238
= 313 314
imp 315 76
all 316
imp 317 76
imp 318 76
all 319
imp 320 76
= 263 5
imp 322 76
all 323
imp 324 76
imp 321 325
spec 231 17 304
spec 326 1 327
+ 293 261
+ 99 0
+ 330 263
= 329 331
imp 332 76
all 333
imp 334 76
imp 335 76
all 336
imp 337 76
+ 237 235
+ 17 0
+ 340 238
= 339 341
imp 342 76
all 343
imp 344 76
imp 345 76
all 346
imp 347 76
+ 99 235
= 349 314
imp 350 76
all 351
imp 352 76
imp 353 76
all 354
imp 355 76
imp 348 356
v n6
* 358 5
+ 233 359
* 358 1
+ 237 361
= 360 362
imp 363 76
all 364
imp 365 76
imp 366 76
all 367
imp 368 76
+ 114 359
+ 99 361
= 370 371
imp 372 76
all 373
imp 374 76
imp 375 76
all 376
imp 377 76
imp 369 378
all 379
v n7
* 381 5
+ 233 382
* 381 1
+ 237 384
= 383 385
imp 386 76
all 387
imp 388 76
imp 389 76
all 390
imp 391 76
+ 114 382
+ 99 384
= 393 394
imp 395 76
all 396
imp 397 76
imp 398 76
all 399
imp 400 76
imp 392 401
all 402
all 403
spec 259 17 304
spec 404 1 405
spec 380 0 406
spec 357 5 407
+ 114 99
+ 409 235
+ 17 238
= 410 411
imp 412 76
all 413
imp 414 76
imp 415 76
all 416
imp 417 76
+ 5 0
= 1 340
add0 5
law 421
refl 419
law 423
subst 420 419 5 422 424
+ 114 238
= 313 426
imp 427 76
all 428
imp 429 76
imp 430 76
all 431
imp 432 76
refl 8
law 434
= 247 411
imp 436 76
all 437
imp 438 76
imp 439 76
all 440
imp 441 76
imp 442 433
+ 99 359
+ 17 361
= 444 445
imp 446 76
all 447
imp 448 76
imp 449 76
all 450
imp 451 76
+ 17 359
= 453 371
imp 454 76
all 455
imp 456 76
imp 457 76
all 458
imp 459 76
imp 452 460
all 461
spec 283 17 304
spec 462 5 463
spec 443 8 464
mp 301 465 304
subst 433 8 8 435 466
subst 418 5 419 425 467
mp 338 408 468
mp 312 328 469
intro 470
mp 303 304 471
= 329 273
imp 473 76
all 474
imp 475 76
imp 476 76
all 477
imp 478 76
+ 409 238
= 313 480
imp 481 76
all 482
imp 483 76
imp 484 76
all 485
imp 486 76
imp 418 487
spec 462 8 463
spec 488 5 489
+ 114 0
+ 491 238
= 313 492
imp 493 76
all 494
imp 495 76
imp 496 76
all 497
imp 498 76
imp 356 348
imp 378 369
all 501
imp 401 392
all 503
all 504
spec 288 17 304
spec 505 1 506
spec 502 0 507
spec 500 5 508
imp 325 321
spec 291 17 304
spec 510 1 511
mp 206 512 304
mp 312 509 513
subst 499 8 8 435 514
subst 418 419 5 422 515
mp 479 490 516
intro 517
mp 302 472 518
intro 519
gen 520
gen 521
gen 522
intro 523
= 262 305
imp 525 76
all 526
imp 527 76
imp 528 76
all 529
imp 530 76
* 99 0
+ 17 532
= 533 218
imp 534 76
all 535
imp 536 76
spec 529 0 304
* 17 0
+ 5 539
+ 0 63
= 540 541
spec 535 1 304
= 533 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 548
= 548 1
+ 0 547
spec 3 547 304
= 548 2
* 1 99
= 194 554
spec 59 17 304
spec 555 1 556
refl 541
law 558
subst 553 63 547 557 559
subst 550 551 547 552 560
subst 549 541 547 561 559
subst 546 547 541 562 557
= 1 122
refl 63
law 565
subst 564 63 5 304 566
subst 545 63 541 563 567
= 533 25
mul0 17
law 570
refl 540
law 572
subst 569 539 0 571 573
subst 544 419 5 422 574
subst 544 5 541 568 575
mp 542 543 576
intro 577
mp 537 538 578
intro 579
mp 531 304 580
intro 581
gen 582
mp 228 304 583
intro 584
dne 585
intro 586
gen 587
gen 588
mp 292 524 589
intro 590
+ 99 234
+ 592 359
+ 99 114
+ 594 361
= 593 595
imp 596 76
all 597
imp 598 76
imp 599 76
all 600
imp 601 76
+ 114 358
+ 603 382
+ 114 234
+ 605 384
= 604 606
imp 607 76
all 608
imp 609 76
imp 610 76
all 611
imp 612 76
* 358 17
+ 592 614
= 615 595
imp 616 76
all 617
imp 618 76
spec 611 5 304
spec 617 1 304
= 615 1
+ 17 247
+ 234 614
+ 99 624
= 625 1
+ 17 248
+ 99 370
= 628 1
* 1 234
+ 630 237
+ 594 359
= 1 632
= 632 1
+ 237 630
* 5 358
+ 594 636
= 637 1
+ 630 99
+ 17 639
+ 636 1
+ 99 641
+ 636 100
= 642 643
+ 114 8
+ 5 115
= 645 646
all 647
spec 34 17 304
spec 648 630 649
spec 644 99 650
+ 99 630
+ 17 652
+ 114 636
+ 99 654
= 655 100
+ 1 114
= 115 657
spec 15 99 304
spec 658 630 659
refl 653
law 661
subst 656 652 639 660 662
+ 594 1
+ 99 115
= 664 665
+ 114 5
+ 667 1
= 668 645
all 669
spec 23 17 304
spec 670 99 671
spec 666 630 672
subst 638 653 640 663 673
subst 638 640 631 651 674
= 632 664
* 1 358
= 361 677
spec 59 234 304
spec 678 1 679
refl 239
law 681
subst 676 238 630 680 682
subst 634 635 631 675 683
subst 633 239 631 684 682
= 628 100
= 370 1
= 370 115
refl 248
law 689
subst 688 238 630 680 690
subst 687 652 639 660 691
refl 627
law 693
subst 686 248 639 692 694
subst 629 640 631 651 695
subst 629 631 239 685 696
= 625 100
refl 623
law 699
subst 698 247 248 304 700
subst 626 627 239 697 701
* 5 234
+ 703 233
= 1 625
+ 703 114
+ 17 706
* 17 358
+ 708 1
+ 99 709
+ 708 100
= 710 711
spec 648 703 649
spec 712 114 713
= 624 1
+ 114 703
+ 234 1
+ 1 234
= 717 718
spec 15 114 304
spec 719 703 720
= 624 717
spec 678 5 679
refl 247
law 724
subst 722 235 703 723 725
subst 715 716 706 721 726
subst 698 247 706 727 700
subst 626 707 704 714 728
subst 705 623 704 729 700
+ 233 703
+ 592 708
= 732 1
+ 17 716
+ 234 708
+ 99 735
= 736 100
refl 734
law 738
subst 737 716 706 721 739
+ 592 1
+ 99 717
= 741 742
spec 670 114 671
spec 743 703 744
subst 733 734 707 740 745
subst 733 707 704 714 746
= 615 741
refl 236
law 749
subst 748 235 703 723 750
subst 622 731 704 747 751
subst 622 704 623 730 752
subst 622 623 239 702 753
mp 240 621 754
intro 755
mp 619 620 756
intro 757
mp 613 304 758
intro 759
gen 760
mp 251 304 761
intro 762
dne 763
mp 602 304 764
intro 765
gen 766
mp 254 304 767
intro 768
dne 769
intro 770
gen 771
gen 772
gen 773
gen 774
mp 289 591 775
intro 776
= 349 426
imp 778 76
all 779
imp 780 76
imp 781 76
all 782
imp 783 76
+ 234 361
= 370 785
imp 786 76
all 787
imp 788 76
imp 789 76
all 790
imp 791 76
spec 790 1 304
= 264 262
spec 779 5 304
* 234 17
+ 114 796
= 1 797
refl 262
law 799
subst 798 262 264 304 800
mp 794 795 801
intro 802
mp 781 793 803
intro 804
mp 792 304 805
intro 806
gen 807
mp 267 304 808
intro 809
dne 810
mp 784 304 811
intro 812
gen 813
mp 270 304 814
intro 815
dne 816
intro 817
gen 818
gen 819
gen 820
mp 284 777 821
intro 822
+ 234 359
+ 114 361
= 824 825
imp 826 76
all 827
imp 828 76
imp 829 76
all 830
imp 831 76
+ 358 382
+ 234 384
= 833 834
imp 835 76
all 836
imp 837 76
imp 838 76
all 839
imp 840 76
= 624 825
imp 842 76
all 843
imp 844 76
spec 839 5 304
spec 843 1 304
= 623 627
+ 1 624
+ 1 370
= 849 850
= 624 370
imp 851 852
* 381 99
+ 358 854
+ 1 855
= 856 13
= 855 5
imp 857 858
all 859
spec 46 247 304
spec 860 248 861
spec 853 17 862
= 1 628
subst 864 627 631 696 694
subst 634 631 627 865 684
subst 622 239 627 866 304
= 1 615
subst 868 236 704 752 750
subst 626 704 236 869 729
subst 626 236 627 867 870
mp 848 863 871
mp 249 847 872
intro 873
mp 845 846 874
intro 875
mp 841 304 876
intro 877
gen 878
mp 242 304 879
intro 880
dne 881
mp 832 304 882
intro 883
gen 884
mp 245 304 885
intro 886
dne 887
intro 888
gen 889
gen 890
gen 891
gen 892
mp 260 823 893
intro 894
= 263 99
imp 896 76
all 897
imp 898 76
+ 99 120
= 263 900
imp 901 76
all 902
imp 903 76
= 263 120
imp 905 76
all 906
imp 907 76
= 238 5
imp 909 76
all 910
imp 911 76
= 238 667
imp 913 76
all 914
imp 915 76
= 238 114
imp 917 76
all 918
imp 919 76
imp 916 920
imp 912 921
= 361 5
imp 923 76
all 924
imp 925 76
= 361 18
imp 927 76
all 928
imp 929 76
= 361 17
imp 931 76
all 932
imp 933 76
imp 930 934
imp 926 935
all 936
spec 215 99 304
spec 937 17 938
spec 922 122 939
= 122 122
spec 906 5 304
refl 122
law 943
mp 941 942 944
intro 945
mp 908 940 946
= 194 217
spec 902 1 304
= 261 1
= 1 900
refl 217
law 952
subst 951 217 218 304 953
+ 0 261
= 1 955
= 955 1
+ 0 554
spec 3 554 304
= 955 2
* 1 114
= 263 961
spec 59 99 304
spec 962 1 963
refl 218
law 965
subst 960 194 554 964 966
subst 957 958 554 959 967
subst 956 218 554 968 966
subst 950 554 218 969 964
subst 950 218 217 954 970
mp 948 949 971
intro 972
mp 904 947 973
mp 899 304 974
intro 975
gen 976
mp 221 304 977
intro 978
dne 979
mp 198 304 980
intro 981
gen 982
mp 224 304 983
intro 984
dne 985
intro 986
gen 987
gen 988
mp 232 895 989
intro 990
+ 5 17
= 194 992
imp 993 76
all 994
imp 995 76
= 263 17
imp 997 76
all 998
imp 999 76
= 263 18
imp 1001 76
all 1002
imp 1003 76
imp 1004 325
imp 1000 1005
= 238 17
imp 1007 76
all 1008
imp 1009 76
= 238 18
imp 1011 76
all 1012
imp 1013 76
imp 1014 912
imp 1010 1015
all 1016
spec 210 17 304
spec 1017 1 1018
spec 1006 5 1019
mp 206 1020 304
= 25 42
spec 15 5 304
spec 1022 1 1023
subst 325 8 13 1024 304
mp 996 1021 1025
intro 1026
intro 1027
gen 1028
gen 1029
gen 1030
mp 216 991 1031
intro 1032
= 263 293
imp 1034 76
all 1035
= 238 99
imp 1037 76
all 1038
imp 1039 76
+ 409 1
= 1041 114
imp 1042 76
all 1043
imp 1044 76
= 17 0
= 1 99
refl 17
law 1048
subst 1047 17 0 304 1049
spec 79 114 304
subst 926 0 17 1050 1051
intro 1052
= 100 0
imp 1054 76
all 1055
imp 1056 76
spec 192 17 304
+ 0 114
= 664 1059
imp 1060 76
all 1061
imp 1062 76
+ 0 5
= 668 1064
imp 1065 76
all 1066
imp 1067 76
= 115 0
imp 1069 76
all 1070
imp 1071 76
imp 1068 1072
+ 234 5
+ 1074 1
= 1075 18
imp 1076 76
all 1077
imp 1078 76
= 717 17
imp 1080 76
all 1081
imp 1082 76
imp 1079 1083
all 1084
spec 141 17 304
spec 1085 0 1086
spec 1073 99 1087
= 1041 1059
imp 1089 76
all 1090
imp 1091 76
= 664 409
imp 1093 76
all 1094
imp 1095 76
+ 605 1
+ 234 114
= 1097 1098
imp 1099 76
all 1100
imp 1101 76
+ 1098 1
= 1103 5
imp 1104 76
all 1105
imp 1106 76
= 1097 5
imp 1108 76
all 1109
imp 1110 76
imp 1107 1111
imp 1102 1112
+ 0 99
+ 234 358
+ 1115 1
= 1116 17
imp 1117 76
all 1118
imp 1119 76
= 1116 5
imp 1121 76
all 1122
imp 1123 76
imp 95 1124
imp 1120 1125
all 1126
spec 112 237 304
spec 1127 293 1128
spec 1113 1114 1129
= 237 293
= 594 1
imp 1132 1111
spec 97 237 304
spec 1133 293 1134
= 1 409
spec 658 17 659
refl 293
law 1138
subst 1136 293 237 1137 1139
mp 1131 1135 1140
mp 1096 1130 1141
= 115 1059
imp 1143 76
all 1144
imp 1145 76
= 1103 234
imp 1147 76
all 1148
imp 1149 76
= 717 5
imp 1151 76
all 1152
imp 1153 76
imp 1154 1107
imp 1150 1155
+ 358 234
+ 1157 1
= 1158 17
imp 1159 76
all 1160
imp 1161 76
= 1158 5
imp 1163 76
all 1164
imp 1165 76
imp 95 1166
imp 1162 1167
all 1168
spec 112 293 304
spec 1169 99 1170
spec 1156 1114 1171
mp 1045 1172 304
= 99 1114
= 114 1
imp 1175 1154
spec 97 99 304
spec 1176 1114 1177
= 1 1059
spec 3 99 304
refl 1114
law 1181
subst 1179 1114 99 1180 1182
mp 1174 1178 1183
mp 1146 1173 1184
mp 1092 1142 1185
mp 1063 1088 1186
mp 1057 1058 1187
mp 1046 1053 1188
intro 1189
+ 235 1
= 1191 114
imp 1192 76
all 1193
imp 1194 76
= 1041 235
imp 1196 76
all 1197
imp 1198 76
= 1103 614
imp 1200 76
all 1201
imp 1202 76
+ 614 1
= 1204 5
imp 1205 76
all 1206
imp 1207 76
imp 1208 1107
imp 1203 1209
spec 1169 263 1170
spec 1210 99 1211
= 293 263
= 409 1
imp 1214 1107
spec 97 293 304
spec 1215 263 1216
= 1 235
refl 263
law 1219
subst 1218 263 293 304 1220
mp 1213 1217 1221
mp 1199 1212 1222
+ 796 1
= 1224 114
imp 1225 76
all 1226
imp 1227 76
= 1191 796
imp 1229 76
all 1230
imp 1231 76
* 358 99
= 1204 1233
imp 1234 76
all 1235
imp 1236 76
+ 1233 1
= 1238 5
imp 1239 76
all 1240
imp 1241 76
imp 1242 1208
imp 1237 1243
+ 854 1
= 1245 17
imp 1246 76
all 1247
imp 1248 76
= 1245 5
imp 1250 76
all 1251
imp 1252 76
imp 95 1253
imp 1249 1254
all 1255
spec 112 263 304
spec 1256 261 1257
spec 1244 99 1258
= 717 234
imp 1260 76
all 1261
imp 1262 76
+ 358 1
= 1264 358
imp 1265 76
all 1266
imp 1267 76
= 1204 359
imp 1269 76
all 1270
imp 1271 76
imp 95 1272
imp 1268 1273
+ 381 1
= 1275 381
imp 1276 76
all 1277
imp 1278 76
* 381 17
+ 1280 1
= 1281 382
imp 1282 76
all 1283
imp 1284 76
imp 95 1285
imp 1279 1286
all 1287
v n8
+ 1289 1
= 1290 99
imp 1291 76
all 1292
imp 1293 76
* 1289 17
+ 1295 1
= 1296 122
imp 1297 76
all 1298
imp 1299 76
imp 95 1300
imp 1294 1301
all 1302
all 1303
spec 131 114 304
spec 1304 114 1305
spec 1288 1 1306
spec 1274 5 1307
spec 84 114 304
mp 1263 1308 1309
imp 108 76
= 8 99
imp 1312 76
all 1313
imp 1314 76
imp 1311 1315
spec 173 5 304
spec 1316 1 1317
mp 167 1318 304
mp 171 1310 1319
mp 1232 1259 1320
= 261 99
= 796 1
imp 1323 1242
spec 97 261 304
spec 1324 99 1325
mp 1322 1326 304
mp 1228 1321 1327
mp 1195 1223 1328
mp 1045 1190 1329
mp 1040 304 1330
intro 1331
= 361 114
imp 1333 76
all 1334
imp 1335 76
spec 1334 1 304
= 426 409
+ 1 359
= 1339 657
= 359 114
imp 1340 1341
+ 1 1280
= 1343 13
= 1280 5
imp 1344 1345
all 1346
spec 46 238 304
spec 1347 99 1348
spec 1342 114 1349
= 824 1
+ 796 238
+ 1233 359
= 1353 1
* 234 25
* 358 133
= 1356 1
= 1356 361
refl 1355
law 1359
subst 1358 25 5 304 1360
subst 1357 235 409 304 1361
= 1 1356
* 358 100
+ 1233 361
= 1364 1365
* 381 8
+ 382 384
= 1367 1368
all 1369
spec 67 234 304
spec 1370 17 1371
spec 1366 1 1372
subst 1363 1355 1352 1373 1360
subst 1354 1355 409 1362 1374
= 824 1339
= 1 1233
refl 796
law 1378
subst 1377 796 114 304 1379
refl 426
law 1381
subst 1376 114 796 1380 1382
subst 1351 1352 409 1375 1383
mp 1338 1350 1384
mp 1037 1337 1385
intro 1386
mp 1336 304 1387
intro 1388
gen 1389
mp 94 304 1390
intro 1391
dne 1392
mp 1040 304 1393
intro 1394
mp 167 1332 1395
intro 1396
dne 1397
mp 1040 304 1398
intro 1399
gen 1400
mp 1036 304 1401
intro 1402
dne 1403
mp 1000 304 1404
intro 1405
gen 1406
mp 197 304 1407
intro 1408
dne 1409
intro 1410
intro 1411
gen 1412
gen 1413
gen 1414
mp 211 1033 1415
intro 1416
spec 186 1 304
spec 185 0 1418
mp 191 1419 304
spec 89 1 304
mp 89 1420 1421
intro 1422
gen 1423
mp 193 1417 1424
intro 1425
= 144 17
imp 1427 76
all 1428
imp 1429 76
spec 156 5 304
s 99
+ 1432 1
= 1433 17
imp 1434 76
all 1435
imp 1436 76
= 1433 5
imp 1438 76
all 1439
imp 1440 76
imp 95 1441
imp 1437 1442
s 114
+ 1444 1
= 1445 17
imp 1446 76
all 1447
imp 1448 76
= 1445 5
imp 1450 76
all 1451
imp 1452 76
imp 95 1453
imp 1449 1454
all 1455
spec 112 6 304
spec 1456 1 1457
spec 1443 5 1458
imp 545 76
imp 1460 1441
imp 108 1461
spec 182 5 304
spec 1462 1 1463
mp 95 1464 304
mp 175 1465 304
mp 179 1459 1466
mp 171 1467 304
mp 1430 1431 1468
intro 1469
dne 1470
intro 1471
intro 1472
gen 1473
gen 1474
mp 187 1426 1475
intro 1476
spec 165 1 304
mp 159 1478 304
= 1445 99
imp 1480 76
all 1481
imp 1482 76
spec 1481 1 304
+ 1444 5
= 1485 1
+ 114 17
= 1 1487
refl 133
law 1489
subst 1488 133 17 304 1490
subst 1047 17 133 1491 1049
= 1485 115
= 1 17
refl 5
law 1495
subst 1494 5 160 304 1496
s 0
+ 1 99
+ 1498 1499
+ 99 160
+ 114 6
= 1 1502
= 1502 1
+ 1498 1
+ 99 1505
+ 1498 5
+ 114 1507
= 1508 1
+ 1498 100
+ 1498 667
= 1511 1505
spec 658 1 659
refl 1510
law 1514
subst 1512 100 1499 1513 1515
+ 114 1505
+ 1498 115
= 1517 1518
+ 234 8
+ 5 717
= 1520 1521
all 1522
spec 34 99 304
spec 1523 1498 1524
spec 1519 1 1525
subst 1509 1510 1500 1516 1526
= 1502 115
= 6 1
+ 1 1498
spec 15 1 304
spec 14 1498 1531
+ 5 1498
= 1 1533
= 1533 1
+ 1 0
s 1536
s 419
= 1538 160
add0 1
law 1540
refl 1537
law 1542
subst 1539 1536 1 1541 1543
addS 1 0
law 1545
subst 1535 1537 160 1544 1546
refl 1530
law 1548
subst 1534 1530 160 1547 1549
subst 1529 1530 1505 1532 1550
refl 1501
law 1552
subst 1528 160 1505 1551 1553
subst 1504 1506 1500 1527 1554
subst 1503 1501 1500 1555 1553
+ 1498 99
+ 1557 1
+ 1498 114
+ 1559 5
= 1560 1
+ 1559 1
= 1562 1518
+ 1507 1
+ 1498 8
= 1564 1565
all 1566
spec 23 1498 304
spec 1567 99 1568
spec 1563 1 1569
subst 1561 1510 1500 1516 1570
= 1485 13
= 1444 1
+ 99 1498
spec 658 1498 659
+ 114 1498
= 1 1576
= 1576 1
s 330
s 491
= 1580 160
add0 99
law 1582
refl 1579
law 1584
subst 1581 330 99 1583 1585
addS 99 0
law 1587
subst 1578 1579 1432 1586 1588
refl 1574
law 1590
subst 1577 1574 1432 1589 1591
subst 1573 1574 1557 1575 1592
refl 1433
law 1594
subst 1572 1432 1557 1593 1595
subst 1486 1558 1500 1571 1596
subst 1486 1500 1501 1556 1597
subst 1493 160 5 1497 1598
subst 1486 133 17 1492 1599
mp 1434 1484 1600
intro 1601
mp 1483 304 1602
intro 1603
gen 1604
mp 163 1479 1605
intro 1606
dne 1607
mp 1437 304 1608
intro 1609
= 99 1
= 99 100
= 1 5
refl 1
law 1614
subst 1613 1 0 304 1615
= 1 330
add0 17
law 1618
refl 340
law 1620
subst 1617 340 17 1619 1621
subst 1612 0 1 1616 1622
subst 1611 25 5 304 1623
mp 37 304 1624
intro 1625
dne 1626
mp 1437 304 1627
intro 1628
mp 159 1610 1629
intro 1630
dne 1631
mp 1437 304 1632
intro 1633
gen 1634
mp 94 304 1635
intro 1636
dne 1637
intro 1638
intro 1639
gen 1640
gen 1641
mp 183 1477 1642
intro 1643
imp 179 76
= 8 143
imp 1646 76
all 1647
imp 1648 76
imp 1645 1649
all 1650
imp 173 1651
all 1652
imp 89 76
imp 1654 191
all 1655
ind 173
mp 89 304 1421
intro 1658
dne 1659
intro 1660
gen 1661
mp 1656 1657 1662
= 25 1432
imp 1664 76
all 1665
imp 1666 76
= 8 1444
imp 1668 76
all 1669
imp 1670 76
spec 150 1 304
spec 149 17 1672
= 115 5
imp 1674 76
all 1675
imp 1676 76
imp 1677 76
= 8 114
imp 1679 76
all 1680
imp 1681 76
imp 1678 1682
spec 1683 1 304
= 1445 6
imp 1685 76
all 1686
imp 1687 76
imp 1677 1688
spec 150 17 304
spec 1689 1 1690
mp 108 1691 304
subst 1453 160 5 1497 1692
mp 1437 304 1693
intro 1694
mp 1311 1684 1695
mp 1315 1673 1696
subst 1671 160 5 1497 1697
mp 1667 304 1698
intro 1699
gen 1700
mp 163 1479 1701
intro 1702
dne 1703
mp 1649 304 1704
intro 1705
= 8 1432
imp 1707 76
all 1708
imp 1709 76
spec 89 6 304
subst 1710 0 1 1616 1711
mp 1649 304 1712
intro 1713
mp 159 1706 1714
intro 1715
dne 1716
intro 1717
gen 1718
intro 1719
gen 1720
mp 1653 1663 1721
mp 174 1644 1722
intro 1723
= 160 0
imp 1725 76
= 6 160
imp 1727 76
all 1728
imp 1729 76
imp 1726 1730
imp 165 1731
all 1732
= 0 0
imp 1734 76
= 0 160
imp 1736 76
all 1737
imp 1738 76
imp 1735 1739
ind 165
refl 0
law 1742
mp 1734 304 1743
intro 1744
dne 1745
intro 1746
mp 1740 1741 1747
= 160 160
spec 1728 1 304
refl 160
law 1751
mp 1749 1750 1752
intro 1753
intro 1754
intro 1755
gen 1756
mp 1733 1748 1757
mp 166 1724 1758
intro 1759
nz 1
law 1761
+ 5 160
= 1763 419
+ 1 6
= 1765 1536
= 6 0
imp 1766 1767
+ 1 143
= 1769 13
= 143 5
imp 1770 1771
all 1772
spec 46 160 304
spec 1773 0 1774
spec 1768 5 1775
+ 17 6
= 1777 1
+ 143 5
= 1779 1
subst 1780 5 419 425 304
+ 1498 13
= 1 1779
+ 1498 17
+ 1784 5
= 1785 1
+ 1498 18
= 1787 1505
refl 1565
law 1789
subst 1788 8 13 1024 1790
+ 1784 1
+ 1498 25
= 1792 1793
spec 1567 5 1568
spec 1794 1 1795
subst 1786 1565 1782 1791 1796
= 1779 13
= 143 1
spec 1022 1498 1023
+ 17 1498
= 1 1801
= 1801 1
s 340
= 1804 160
refl 1538
law 1806
subst 1805 419 5 422 1807
addS 5 0
law 1809
subst 1803 1538 6 1808 1810
refl 1533
law 1812
subst 1802 1533 6 1811 1813
subst 1799 1533 1507 1800 1814
refl 7
law 1816
subst 1798 6 1507 1815 1817
subst 1780 1564 1782 1797 1818
subst 1783 7 1782 1819 1817
+ 5 1505
+ 17 1507
= 1822 1
+ 17 1505
= 1824 1793
+ 99 8
+ 5 100
= 1826 1827
all 1828
spec 34 5 304
spec 1829 1498 1830
spec 1825 1 1831
subst 1823 1565 1782 1791 1832
= 1777 25
refl 1763
law 1835
subst 1834 160 1505 1551 1836
subst 1778 1821 1782 1833 1837
subst 1778 1782 7 1820 1838
subst 1778 7 419 1781 1839
mp 1764 1776 1840
mp 1725 1762 1841
mp 76 304 1842
intro 1843
gen 1844
mp 154 304 1845
intro 1846
dne 1847
intro 1848
gen 1849
mp 157 1760 1850
intro 1851
= 1433 143
imp 1853 76
all 1854
imp 1855 76
spec 1854 1 304
+ 1432 5
= 1858 160
= 1 133
refl 25
law 1861
subst 1860 25 5 304 1862
subst 1494 5 25 1863 1496
= 1858 1
+ 1498 42
s 25
s 133
= 1 1868
= 1868 1
+ 42 1498
+ 5 99
+ 1872 1498
= 1873 1
+ 1 1784
= 1821 1565
spec 34 1 304
spec 33 1498 1877
spec 1876 17 1878
+ 1 1801
+ 5 1574
= 1881 8
= 100 1499
spec 15 17 304
spec 1883 1498 1884
refl 1880
law 1886
subst 1882 1801 1784 1885 1887
+ 1872 1
= 1889 1827
spec 23 1 304
spec 22 17 1891
spec 1890 1498 1892
subst 1874 1880 1875 1888 1893
subst 1874 1875 1866 1879 1894
s 42
= 1 1873
+ 42 0
s 1898
+ 1872 0
s 1900
= 1901 160
add0 42
law 1903
refl 1899
law 1905
subst 1902 1898 42 1904 1906
addS 42 0
law 1908
subst 1874 1899 1896 1907 1909
refl 1871
law 1911
subst 1897 1871 1896 1910 1912
= 1868 160
spec 1883 1 1884
refl 1867
law 1916
subst 1914 25 42 1915 1917
subst 1870 1896 1871 1913 1918
subst 1870 1871 1866 1895 1919
subst 1869 1867 1866 1920 1917
+ 1557 5
= 1922 1
+ 1498 133
= 1924 1505
refl 1793
law 1926
subst 1925 25 42 1915 1927
= 1558 1510
spec 1567 17 1568
spec 1929 1 1930
subst 1923 1793 1866 1928 1931
= 1858 13
= 1432 1
= 1 1574
= 1574 1
= 1579 160
refl 1804
law 1938
subst 1937 340 17 1619 1939
addS 17 0
law 1941
subst 1936 1804 143 1940 1942
refl 1801
law 1944
subst 1935 1801 143 1943 1945
subst 1934 1801 1784 1885 1946
refl 144
law 1948
subst 1933 143 1784 1947 1949
subst 1865 1792 1866 1932 1950
subst 1865 1866 1867 1921 1951
subst 1859 25 5 1864 1952
mp 145 1857 1953
intro 1954
mp 1856 304 1955
intro 1956
gen 1957
mp 94 304 1958
intro 1959
dne 1960
intro 1961
gen 1962
gen 1963
mp 151 1852 1964
intro 1965
spec 117 1 304
+ 100 5
= 1968 18
= 668 100
= 667 99
imp 1970 1971
+ 234 17
+ 1973 1
= 1974 8
= 1973 5
imp 1975 1976
all 1977
spec 40 100 304
spec 1978 17 1979
spec 1972 5 1980
+ 667 17
= 1982 1
+ 1 1872
+ 1487 5
= 1 1985
= 1985 1
+ 233 5
= 1988 1
+ 5 1499
spec 1829 1 1830
spec 32 99 1991
+ 17 667
= 1993 25
refl 1827
law 1995
subst 1994 100 1499 1513 1996
+ 233 1
+ 17 115
= 1998 1999
= 134 1826
all 2001
spec 23 5 304
spec 2002 99 2003
spec 2000 1 2004
subst 1989 1827 1990 1997 2005
subst 1989 1990 1984 1992 2006
= 1985 13
spec 658 5 659
refl 134
law 2010
subst 2008 133 1872 2009 2011
subst 1987 1889 1984 2007 2012
subst 1986 134 1984 2013 2011
+ 1499 5
+ 5 114
+ 2016 17
= 2017 1
+ 1 133
+ 5 1487
= 2020 8
refl 2019
law 2022
subst 2021 133 1872 2009 2023
+ 2016 1
= 2025 646
spec 22 99 1891
spec 2026 5 2027
subst 2018 2019 1984 2024 2028
= 1982 42
refl 1968
law 2031
subst 2030 100 1499 1513 2032
subst 1983 2015 1984 2029 2033
subst 1983 1984 134 2014 2034
subst 1983 134 18 304 2035
mp 1969 1981 2036
mp 101 1967 2037
intro 2038
mp 119 304 2039
intro 2040
gen 2041
mp 137 304 2042
intro 2043
dne 2044
intro 2045
gen 2046
gen 2047
gen 2048
mp 142 1966 2049
intro 2050
* 234 99
+ 2052 1
= 2053 120
imp 2054 76
all 2055
imp 2056 76
* 358 114
+ 2058 1
= 2059 2052
imp 2060 76
all 2061
imp 2062 76
* 5 99
+ 2064 263
+ 2052 2065
= 2066 120
spec 2061 2065 304
* 17 114
+ 2069 57
+ 2058 2070
= 2071 554
= 1 234
+ 358 17
= 1 2074
refl 1074
law 2076
subst 2075 1074 114 304 2077
refl 114
law 2079
subst 2073 114 1074 2078 2080
* 2074 5
+ 2069 2082
+ 2058 2083
* 2074 1
= 2084 2085
= 1 667
refl 100
law 2088
subst 2087 100 17 304 2089
subst 1047 17 100 2090 1049
= 2084 1
* 99 234
+ 2064 2093
+ 630 2094
+ 57 2095
* 1074 100
* 2074 667
= 1 2098
= 2098 1
+ 5 234
* 2101 1499
+ 17 358
* 2103 2016
= 2104 1
+ 57 2064
+ 630 2093
+ 2106 2107
* 5 17
+ 2109 2069
* 114 358
+ 636 2111
+ 2110 2112
= 2113 1
+ 2064 2107
+ 57 2115
+ 2069 2112
+ 2109 2117
+ 2109 1
= 2118 2119
+ 2069 641
+ 2069 1
+ 636 2122
= 2121 2123
+ 2093 8
+ 2093 1
+ 5 2126
= 2125 2127
all 2128
spec 34 2064 304
spec 2129 630 2130
spec 2124 2093 2131
refl 2116
law 2133
subst 2120 2115 2095 2132 2134
+ 2110 1
+ 2109 2122
= 2136 2137
* 17 99
+ 2139 5
+ 2140 1
+ 2139 8
= 2141 2142
all 2143
spec 23 57 304
spec 2144 2064 2145
spec 2138 2107 2146
subst 2114 2116 2096 2135 2147
* 5 1499
* 234 1499
+ 2149 2150
* 17 2016
* 358 2016
+ 2152 2153
= 2154 1
+ 2106 2150
+ 2110 2153
= 2157 2136
= 2153 1
+ 238 2052
+ 359 2058
= 2161 1
+ 630 2052
+ 636 2058
= 2164 641
spec 678 99 679
refl 2163
law 2167
subst 2165 2052 2093 2166 2168
+ 1 2058
= 2161 2170
refl 2160
law 2172
subst 2171 238 630 680 2173
subst 2162 2163 2107 2169 2174
* 358 8
+ 359 361
= 2176 2177
spec 1370 1 1371
spec 2178 99 2179
subst 2159 2160 2107 2175 2180
refl 2156
law 2182
subst 2158 2150 2107 2181 2183
+ 1 2153
= 2154 2185
= 2152 1
+ 52 2064
+ 62 2069
+ 1 2069
= 2189 2190
= 63 547
spec 59 5 304
spec 2192 1 2193
refl 2188
law 2195
subst 2191 52 57 2194 2196
* 99 8
+ 122 194
= 2198 2199
all 2200
spec 67 5 304
spec 2201 1 2202
spec 65 99 2203
subst 2187 2188 2106 2197 2204
refl 2151
law 2206
subst 2186 2149 2106 2205 2207
subst 2155 2156 2108 2184 2208
* 2103 1
+ 63 361
= 2210 2211
* 133 1
+ 194 52
= 2213 2214
all 2215
spec 73 5 304
spec 2216 234 2217
spec 2212 1499 2218
subst 2105 2151 2108 2209 2219
subst 2105 2108 2096 2148 2220
* 2101 100
* 2103 667
= 2223 2210
refl 2222
law 2225
subst 2224 100 1499 1513 2226
* 1 667
= 2098 2228
+ 1 358
= 1264 2230
spec 15 234 304
spec 2231 5 2232
refl 2097
law 2234
subst 2229 1074 2101 2233 2235
subst 2100 2222 2102 2227 2236
subst 2100 2102 2096 2221 2237
subst 2099 2097 2096 2238 2235
+ 630 2064
+ 57 2240
+ 2093 2241
+ 636 2069
+ 2109 2243
+ 2111 2244
= 2245 1
+ 2093 2240
+ 57 2247
+ 2111 2243
+ 2109 2249
= 2250 2119
= 2249 1
+ 2093 2064
+ 630 2253
+ 2111 2069
+ 636 2255
= 2256 641
+ 2111 1
+ 1 2111
= 2258 2259
spec 15 2093 304
spec 2260 2064 2261
refl 2254
law 2263
subst 2257 2253 2094 2262 2264
+ 2111 641
+ 636 2258
= 2266 2267
* 234 381
+ 2269 8
+ 2269 1
+ 5 2271
= 2270 2272
all 2273
spec 34 2093 304
spec 2274 630 2275
spec 2268 2064 2276
subst 2252 2254 2095 2265 2277
refl 2248
law 2279
subst 2251 2247 2095 2278 2280
+ 2111 2119
+ 2109 2258
= 2282 2283
spec 2274 57 2275
spec 2284 2240 2285
subst 2246 2248 2096 2281 2286
* 1074 1
+ 2064 2288
+ 2093 2289
+ 2111 2083
= 2291 2258
= 2083 1
+ 57 630
+ 2064 2294
+ 2109 636
+ 2069 2296
= 2297 1
+ 2064 630
+ 57 2299
+ 2069 636
+ 2109 2301
= 2302 2119
= 2122 2190
spec 15 2064 304
spec 2304 630 2305
refl 2300
law 2307
subst 2303 2299 2240 2306 2308
+ 2069 2119
= 2310 2137
spec 2129 57 2130
spec 2311 630 2312
subst 2298 2300 2241 2309 2313
= 2083 2122
= 2082 1
* 2101 1
* 2103 5
= 2318 1
+ 52 238
+ 62 359
= 2321 1
+ 57 238
+ 2109 359
= 2324 2119
refl 2323
law 2326
subst 2325 238 630 680 2327
= 2321 1339
refl 2320
law 2330
subst 2329 52 57 2194 2331
subst 2322 2323 2294 2328 2332
spec 2212 1 2218
subst 2319 2320 2294 2333 2334
= 2082 57
refl 2288
law 2337
subst 2336 1074 2101 2233 2338
subst 2316 2317 2294 2335 2339
refl 2289
law 2341
subst 2315 2288 2294 2340 2342
subst 2293 2295 2241 2314 2343
refl 2290
law 2345
subst 2292 2289 2241 2344 2346
+ 1 2083
= 2084 2348
+ 2052 2289
refl 2350
law 2351
subst 2349 2052 2093 2166 2352
subst 2092 2290 2242 2347 2353
subst 2092 2242 2096 2287 2354
subst 2092 2096 2097 2239 2355
subst 2086 100 17 2091 2356
subst 2072 1074 114 2081 2357
mp 2067 2068 2358
intro 2359
mp 2063 304 2360
intro 2361
gen 2362
mp 103 304 2363
intro 2364
dne 2365
mp 2057 304 2366
intro 2367
gen 2368
mp 118 304 2369
intro 2370
dne 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 132 2051 2378
intro 2379
= 115 17
imp 2381 76
all 2382
imp 2383 76
= 717 99
imp 2385 76
all 2386
imp 2387 76
= 645 17
spec 2386 8 304
+ 234 18
= 2391 1
= 2391 13
= 1 114
= 1 1973
refl 667
law 2396
subst 2395 667 99 304 2397
refl 99
law 2399
subst 2394 99 667 2398 2400
+ 1 2016
+ 1973 5
= 1 2403
= 2403 1
+ 17 234
+ 2406 5
= 2407 1
+ 5 657
spec 32 114 1991
+ 17 1074
= 2411 25
spec 719 1 720
refl 646
law 2414
subst 2412 115 657 2413 2415
+ 2406 1
+ 17 717
= 2417 2418
spec 2002 114 2003
spec 2419 1 2420
subst 2408 646 2409 2416 2421
subst 2408 2409 2402 2410 2422
= 2403 13
spec 719 5 720
refl 668
law 2426
subst 2424 667 2016 2425 2427
subst 2405 2025 2402 2423 2428
subst 2404 668 2402 2429 2427
+ 114 13
+ 234 992
= 2432 1
+ 1 667
+ 5 1973
= 2435 8
refl 2434
law 2437
subst 2436 667 2016 2425 2438
+ 358 8
+ 5 1264
= 2440 2441
all 2442
spec 34 114 304
spec 2443 1 2444
spec 1522 5 2445
subst 2433 2434 2402 2439 2446
= 2391 717
refl 645
law 2449
subst 2448 8 13 1024 2450
subst 2392 2431 2402 2447 2451
subst 2392 2402 668 2430 2452
subst 2393 667 99 2401 2453
subst 2392 100 17 2091 2454
mp 2389 2390 2455
intro 2456
mp 2388 304 2457
intro 2458
gen 2459
mp 103 304 2460
intro 2461
dne 2462
mp 2384 304 2463
intro 2464
gen 2465
mp 103 304 2466
intro 2467
dne 2468
intro 2469
intro 2470
gen 2471
gen 2472
gen 2473
mp 113 2380 2474
intro 2475
= 419 1
spec 93 0 304
= 340 1
subst 2479 5 1 304 422
mp 2477 2478 2480
intro 2481
intro 2482
gen 2483
gen 2484
mp 98 2476 2485
intro 2486
spec 87 1 304
spec 3 1 304
mp 3 2488 2489
intro 2490
gen 2491
mp 90 2487 2492
intro 2493
= 1536 1
spec 82 0 304
mp 2495 2496 1541
intro 2497
gen 2498
mp 85 2494 2499
intro 2500
* 1 0
= 2502 0
spec 77 0 304
mul0 1
law 2505
mp 2503 2504 2506
intro 2507
gen 2508
mp 80 2501 2509
intro 2510
* 293 5
= 2512 1
* 1 18
* 5 293
= 2515 1
+ 547 57
+ 2064 2109
= 2518 1
+ 63 57
+ 122 2109
+ 122 1
= 2521 2522
spec 59 1 304
spec 58 5 2524
refl 2520
law 2526
subst 2523 57 52 2525 2527
+ 1 2109
= 2518 2529
spec 58 17 2524
refl 2517
law 2532
subst 2530 547 63 2531 2533
subst 2519 2520 70 2528 2534
* 5 100
+ 2064 52
= 2536 2537
spec 67 1 304
spec 66 17 2539
spec 2538 5 2540
subst 2516 2517 70 2535 2541
* 293 1
* 1 293
= 2543 2544
spec 59 18 304
spec 2545 1 2546
subst 2513 2514 70 2542 2547
gen 2548
gen 2549
gen 2550
mp 74 2511 2551
intro 2552
* 17 1763
* 17 160
+ 62 2555
= 2554 2556
imp 65 2557
all 2558
* 5 1536
* 5 0
+ 52 2561
= 2560 2562
ind 65
* 17 419
= 2565 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2569 2570
= 1 539
mul0 5
law 2573
refl 2561
law 2575
subst 2572 2561 0 2574 2576
refl 2568
law 2578
subst 2571 0 2561 2577 2579
= 1 2569
add0 52
law 2582
subst 2581 2568 52 2583 2579
subst 2567 2568 2562 2580 2584
= 2565 63
refl 2560
law 2587
subst 2586 1536 1 1541 2588
subst 2566 52 2562 2585 2589
mp 2563 2564 2590
* 99 1777
= 2592 1
* 17 9
s 18
* 99 2595
= 2596 1
+ 61 17
* 99 18
+ 2599 99
= 2600 1
+ 64 17
* 99 17
+ 2603 122
+ 2604 99
= 2605 1
+ 63 17
+ 62 2607
+ 122 99
+ 2603 2609
+ 2603 1
= 2610 2611
* 99 6
= 1 2613
mulS 17 1
law 2615
refl 2555
law 2617
subst 2614 2555 2607 2616 2618
refl 2608
law 2620
subst 2612 2607 2555 2619 2621
+ 2604 1
+ 2603 2522
= 2623 2624
* 114 99
+ 2626 5
+ 2627 1
+ 2626 8
= 2628 2629
all 2630
spec 23 62 304
spec 2631 63 2632
spec 2625 17 2633
subst 2606 2608 2556 2622 2634
= 2600 1499
refl 2598
law 2637
subst 2636 61 64 304 2638
subst 2601 2602 2556 2635 2639
mulS 17 8
law 2641
subst 2597 2598 2556 2640 2642
= 2592 194
addS 5 1
law 2645
refl 2554
law 2647
subst 2644 1763 9 2646 2648
subst 2593 2594 2556 2643 2649
intro 2650
gen 2651
mp 2559 2591 2652
gen 2653
gen 2654
mp 68 2553 2655
intro 2656
* 5 160
* 160 5
= 2658 2659
imp 58 2660
all 2661
= 2502 48
ind 58
= 2561 1
* 0 5
= 1 2666
spec 49 1 304
refl 48
law 2669
subst 2667 48 0 2668 2670
subst 2665 0 48 2671 2506
mp 2663 2664 2672
* 17 6
= 2674 1
+ 52 5
+ 62 17
= 2677 1
+ 57 5
* 6 17
= 1 2680
spec 55 1 304
spec 54 5 2682
refl 2659
law 2684
subst 2681 2659 2679 2683 2685
= 2677 42
refl 2676
law 2688
subst 2687 52 57 304 2689
subst 2678 2679 2659 2686 2690
mulS 5 1
law 2692
subst 2675 2676 2659 2691 2693
intro 2694
gen 2695
mp 2662 2673 2696
gen 2697
mp 60 2657 2698
intro 2699
* 6 160
+ 2658 160
= 2701 2702
imp 54 2703
all 2704
* 160 0
+ 2502 0
= 2706 2707
ind 54
* 6 0
= 2710 1
= 0 1
+ 2561 0
= 1 2713
add0 2502
law 2715
refl 2707
law 2717
subst 2714 2707 2502 2716 2718
= 1 2561
refl 2502
law 2721
subst 2720 2502 0 2506 2722
subst 2712 2502 2707 2719 2723
mul0 160
law 2725
subst 2711 0 2707 2724 2726
mp 2708 2709 2727
* 143 6
= 2729 1
+ 51 6
* 143 5
+ 2732 143
= 2733 1
+ 53 6
+ 62 5
+ 2736 143
= 2737 1
+ 53 5
s 2739
+ 2736 17
s 2741
= 2742 1
+ 2676 1
s 2744
+ 2677 5
s 2746
= 2747 1
+ 2676 160
+ 2677 6
= 2750 1765
= 1 2674
refl 2658
law 2753
subst 2752 2658 2676 2693 2754
refl 2749
law 2756
subst 2751 2676 2658 2755 2757
= 1 2750
addS 2676 1
law 2760
subst 2759 2749 2745 2761 2757
subst 2748 2749 2702 2758 2762
= 2742 160
+ 2736 1
+ 2570 5
= 2765 2766
+ 2603 5
+ 2768 1
+ 2611 5
= 2769 2770
all 2771
spec 29 52 304
spec 2772 1 2773
spec 2767 5 2774
refl 2740
law 2776
subst 2764 2739 2744 2775 2777
subst 2743 2745 2702 2763 2778
addS 53 5
law 2780
subst 2738 2740 2702 2779 2781
= 2733 1769
refl 2731
law 2784
subst 2783 51 53 304 2785
subst 2734 2735 2702 2782 2786
mulS 6 1
law 2788
subst 2730 2731 2702 2787 2789
intro 2790
gen 2791
mp 2705 2728 2792
gen 2793
mp 56 2700 2794
intro 2795
* 0 160
= 2797 0
imp 49 2798
all 2799
* 0 0
= 2801 0
ind 49
mul0 0
law 2804
mp 2802 2803 2805
* 0 6
= 2807 1
+ 48 0
+ 2666 0
= 2810 1
add0 48
law 2812
subst 2811 48 0 304 2813
mulS 0 1
law 2815
subst 2808 2809 0 2814 2816
intro 2817
gen 2818
mp 2800 2806 2819
mp 50 2796 2820
intro 2821
= 100 25
= 99 17
imp 2823 2824
= 115 8
= 114 5
imp 2826 2827
all 2828
spec 40 17 304
spec 2829 5 2830
spec 2825 1 2831
= 133 1
= 1872 1
spec 14 5 1531
subst 2834 13 8 2835 304
subst 2833 42 8 2836 1915
mp 36 2832 2837
intro 2838
gen 2839
gen 2840
gen 2841
mp 47 2822 2842
intro 2843
+ 17 160
= 2845 1763
imp 2846 37
imp 38 2847
all 2848
= 419 1536
imp 2850 91
ind 38
subst 2479 1536 1 1541 304
subst 545 419 1 2853 425
intro 2854
mp 2851 2852 2855
= 1867 9
inj 25 8
law 2858
+ 99 6
= 2860 1
subst 2861 1763 9 2646 304
= 1 2860
addS 17 1
law 2864
refl 2845
law 2866
subst 2863 2845 1867 2865 2867
subst 1870 2845 9 2862 2868
mp 2857 2859 2869
mp 36 304 2870
intro 2871
intro 2872
gen 2873
mp 2849 2856 2874
gen 2875
gen 2876
mp 41 2844 2877
intro 2878
+ 99 18
= 2880 1
+ 293 5
= 2882 1
+ 992 1
+ 237 1
+ 17 100
= 2885 2886
spec 2002 17 2003
spec 2887 1 2888
= 2882 13
spec 1883 5 1884
refl 19
law 2892
subst 2890 18 992 2891 2893
subst 2883 2884 31 2889 2894
= 1 2882
+ 293 1
+ 99 25
= 2897 2898
spec 670 5 671
spec 2899 1 2900
subst 2896 19 20 2901 2893
subst 2881 19 31 2895 2902
gen 2903
gen 2904
gen 2905
mp 35 2879 2906
intro 2907
+ 17 13
+ 133 17
= 1 2910
spec 670 1 671
spec 2001 5 2912
refl 26
law 2914
subst 2911 26 2909 2913 2915
= 2880 100
refl 20
law 2918
subst 2917 8 13 1024 2919
subst 2881 2909 26 2916 2920
subst 2883 20 26 2921 2901
gen 2922
gen 2923
gen 2924
mp 30 2908 2925
intro 2926
+ 18 160
+ 17 1763
= 2928 2929
imp 21 2930
all 2931
+ 8 0
+ 5 1536
= 2933 2934
ind 21
+ 18 0
= 2937 1
= 18 25
= 1 419
refl 1536
law 2941
subst 2940 1536 1 1541 2942
subst 2939 1 1536 2943 435
add0 8
law 2945
subst 2938 8 2934 2944 2946
mp 2935 2936 2947
+ 293 6
= 2949 1
s 19
s 2882
= 2952 1
s 20
s 2880
= 2955 1
+ 17 9
+ 99 2595
= 2958 100
= 1 1777
subst 2960 1763 9 2646 1836
refl 2957
law 2962
subst 2959 9 1763 2961 2963
= 1 2958
addS 17 8
law 2966
subst 2965 2957 2954 2967 2963
subst 2956 2957 2929 2964 2968
= 2952 160
refl 2951
law 2971
subst 2970 19 20 304 2972
subst 2953 2954 2929 2969 2973
addS 18 1
law 2975
subst 2950 2951 2929 2974 2976
intro 2977
gen 2978
mp 2932 2948 2979
gen 2980
gen 2981
mp 24 2927 2982
intro 2983
+ 160 5
= 1763 2985
imp 14 2986
all 2987
= 1536 2
ind 14
= 1 1064
refl 2
law 2992
subst 2991 2 1 2489 2993
subst 2477 1 2 2994 1541
mp 2989 2990 2995
= 2595 1
s 13
+ 6 17
= 1 2999
spec 11 1 304
spec 10 5 3001
refl 2985
law 3003
subst 3000 2985 2998 3002 3004
= 2595 160
refl 9
law 3007
subst 3006 8 13 304 3008
subst 2997 2998 2985 3005 3009
subst 1778 9 2985 3010 2646
intro 3011
gen 3012
mp 2988 2996 3013
gen 3014
mp 16 2984 3015
intro 3016
+ 6 160
s 1763
= 3018 3019
imp 10 3020
all 3021
+ 160 0
= 3023 1537
ind 10
+ 6 0
= 3026 1
subst 1727 1 1536 2943 1752
add0 160
law 3029
subst 3027 160 1537 3028 3030
mp 3024 3025 3031
+ 143 6
= 3033 1
s 7
s 1779
= 3036 1
s 9
s 2595
= 3039 160
refl 3038
law 3041
subst 3040 9 1763 2961 3042
= 3036 160
refl 3035
law 3045
subst 3044 7 9 304 3046
subst 3037 3038 3019 3043 3047
addS 6 1
law 3049
subst 3034 3035 3019 3048 3050
intro 3051
gen 3052
mp 3022 3032 3053
gen 3054
mp 12 3017 3055
intro 3056
+ 0 160
= 3058 160
imp 3 3059
all 3060
+ 0 0
= 3062 0
ind 3
add0 0
law 3065
mp 3063 3064 3066
+ 0 6
= 3068 1
s 2
s 1064
= 3071 160
refl 3070
law 3073
subst 3072 2 1 304 3074
addS 0 1
law 3076
subst 3069 3070 160 3075 3077
intro 3078
gen 3079
mp 3061 3067 3080
mp 4 3057 3081"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))))) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n1 + n2) + (n0 * n4)))))))))) :=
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
