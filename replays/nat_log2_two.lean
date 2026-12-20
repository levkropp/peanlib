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
= 4 1
bot
imp 5 6
all 7
imp 8 6
= 3 0
imp 9 10
= 2 0
imp 12 10
= 4 2
imp 14 6
all 15
imp 16 6
+ 1 3
= 18 2
imp 19 6
all 20
imp 21 6
v n1
* 1 23
s 24
= 4 25
imp 26 6
all 27
imp 28 6
v n2
* 3 25
+ 31 1
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
s 30
+ 40 3
v n6
= 41 42
imp 43 6
all 44
imp 45 6
s 23
+ 47 3
v n3
* 40 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 3 51
+ 57 23
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 23 2
s 66
+ 67 3
s 40
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 3 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 3
s 56
* 91 23
s 92
= 90 93
imp 94 6
all 95
imp 96 6
* 3 93
+ 98 49
= 30 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 88 107
imp 108 6
imp 109 6
imp 39 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
+ 23 3
= 119 2
imp 120 6
all 121
imp 122 6
s 2
+ 124 3
= 125 66
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
imp 132 6
imp 118 133
imp 134 6
imp 135 6
all 136
imp 137 6
imp 22 138
imp 17 139
imp 140 6
imp 13 141
imp 142 6
imp 143 6
imp 11 144
imp 145 6
= 3 1
imp 146 147
all 148"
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
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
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
imp 259 1009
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
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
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
imp 259 1071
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
= 722 1054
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
imp 259 1107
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
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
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
imp 259 1183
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
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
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
imp 259 1224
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
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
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
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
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
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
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
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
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
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
= 25 51
imp 1374 89
all 1375
imp 1376 89
imp 1377 191
= 0 0
imp 1379 191
= 228 17
imp 1381 89
all 1382
imp 1383 89
= 233 0
imp 1385 89
all 1386
imp 1387 89
= 8 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 233 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 926 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1388 1406
imp 1384 1407
imp 1408 89
imp 1380 1409
imp 1410 89
imp 1411 89
imp 1378 1412
imp 1413 89
imp 1414 191
all 1415
all 1416
imp 359 191
imp 241 1418
all 1419
all 1420
all 1421
= 128 51
imp 1423 89
all 1424
imp 1425 89
imp 1426 243
imp 1282 243
= 228 127
imp 1429 89
all 1430
imp 1431 89
= 722 390
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 533 1437
imp 1438 89
imp 1439 89
imp 1246 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 658 1445
imp 1432 1446
imp 1447 89
imp 1428 1448
imp 1449 89
imp 1450 89
imp 1427 1451
imp 1452 89
imp 1426 191
imp 1282 191
imp 1151 1440
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 658 1460
imp 1432 1461
imp 1462 89
imp 1455 1463
imp 1464 89
imp 1465 89
imp 1454 1466
imp 1467 89
imp 1468 104
imp 1453 1469
all 1470
all 1471
all 1472
all 1473
imp 342 1453
imp 337 1475
imp 333 1476
imp 658 1477
imp 1432 1478
all 1479
all 1480
all 1481
all 1482
= 722 112
imp 1484 89
all 1485
imp 1486 89
s 146
+ 1488 1
= 1489 148
imp 1490 89
all 1491
imp 1492 89
imp 108 1493
imp 237 1494
imp 1487 1495
all 1496
all 1497
all 1498
all 1499
imp 241 243
imp 191 243
= 169 338
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 204 1507
imp 1508 89
imp 1509 89
imp 1079 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 369 1515
imp 232 1516
imp 1517 89
imp 1502 1518
imp 1519 89
imp 1520 89
imp 1501 1521
imp 1522 89
imp 926 1523
imp 232 1524
all 1525
all 1526
all 1527
= 169 51
imp 1529 89
all 1530
imp 1531 89
imp 1532 405
all 1533
all 1534
* 227 5
s 1536
= 305 1537
imp 1538 89
all 1539
imp 1540 89
* 1 1537
+ 1542 112
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1550 89
imp 1535 1551
imp 1552 89
imp 1553 89
imp 259 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
all 1562
= 228 51
imp 1564 89
all 1565
imp 1566 89
= 51 0
imp 1567 1568
= 227 0
imp 1570 1568
= 228 227
imp 1572 89
all 1573
imp 1574 89
= 233 227
imp 1576 89
all 1577
imp 1578 89
* 5 227
s 1580
+ 1581 1
= 1582 286
imp 1583 89
all 1584
imp 1585 89
+ 291 1580
= 127 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 279 1594
imp 1532 1595
all 1596
all 1597
imp 1598 1551
imp 1599 89
imp 1600 89
imp 259 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
= 8 227
imp 1610 89
all 1611
imp 1612 89
s 227
+ 1614 1
= 1615 1580
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1609 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1579 1628
imp 1575 1629
imp 1630 89
imp 1571 1631
imp 1632 89
imp 1633 89
imp 1569 1634
imp 1635 89
imp 1567 191
imp 1570 191
imp 264 1595
all 1639
all 1640
imp 1641 322
imp 1642 89
imp 1643 89
imp 259 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 1623
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1579 1657
imp 1575 1658
imp 1659 89
imp 1638 1660
imp 1661 89
imp 1662 89
imp 1637 1663
imp 1664 89
imp 1567 243
imp 1570 243
imp 1049 1595
all 1668
all 1669
imp 1670 1068
imp 1671 89
imp 1672 89
imp 259 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 1623
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1579 1686
imp 1575 1687
imp 1688 89
imp 1667 1689
imp 1690 89
imp 1691 89
imp 1666 1692
imp 1693 89
imp 1665 104
imp 1694 1695
all 1696
= 722 1580
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 533 1702
imp 1703 89
imp 1704 89
imp 1681 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 658 1710
imp 1575 1711
imp 1712 89
imp 1428 1713
imp 1714 89
imp 1715 89
imp 1666 1716
imp 1717 89
imp 1652 1705
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 658 1723
imp 1575 1724
imp 1725 89
imp 1455 1726
imp 1727 89
imp 1728 89
imp 1637 1729
imp 1730 89
imp 1731 104
imp 1718 1732
all 1733
all 1734
hyp
spec 1473 227 1736
spec 1735 227 1737
spec 1697 1 1738
spec 1696 51 1739
mp 1665 1740 1736
= 1615 1537
imp 1742 89
all 1743
imp 1744 89
+ 1542 227
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 1753 89
imp 1598 1754
imp 1755 89
imp 1756 89
imp 259 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 191 1568
= 169 1580
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 204 1771
imp 1772 89
imp 1773 89
imp 1609 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 369 1779
imp 1575 1780
imp 1781 89
imp 1766 1782
imp 1783 89
imp 1784 89
imp 1569 1785
imp 1786 89
imp 1609 1787
imp 1575 1788
imp 1681 1774
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 369 1794
imp 1575 1795
imp 1796 89
imp 1502 1797
imp 1798 89
imp 1799 89
imp 1666 1800
imp 1801 89
imp 1652 1802
imp 1575 1803
all 1804
spec 1527 227 1736
spec 1805 51 1806
spec 1789 227 1807
spec 92 227 1736
mp 1575 1808 1809
spec 1562 227 1736
mp 1765 1810 1811
mp 1636 1741 1812
intro 1813
gen 1814
intro 1815
imp 1532 990
all 1817
all 1818
imp 1819 1551
imp 1820 89
imp 1821 89
imp 259 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
spec 56 1 1736
* 112 127
s 1832
+ 1833 1
= 1834 1537
imp 1835 89
all 1836
imp 1837 89
+ 1542 1832
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 1846 89
imp 1819 1847
imp 1848 89
imp 1849 89
imp 259 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1017 1858
spec 968 1 1736
spec 967 0 1860
spec 1859 51 1861
spec 420 1 1736
mp 420 1862 1863
subst 1830 55 1 1831 1864
gen 1865
mp 1563 1816 1866
intro 1867
= 7 1393
imp 1869 89
all 1870
imp 1871 89
imp 1426 1282
imp 243 1282
imp 1205 1318
imp 1875 89
imp 1876 89
imp 259 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 305 390
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 337 1890
imp 1891 89
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 237 1898
imp 1432 1899
imp 1900 89
imp 1874 1901
imp 1902 89
imp 1903 89
imp 1873 1904
imp 1905 89
imp 1506 1906
imp 204 1907
imp 1079 1908
imp 237 1909
imp 1432 1910
imp 1281 243
imp 1049 1302
all 1913
all 1914
imp 1915 1068
imp 1916 89
imp 1917 89
imp 259 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
= 722 975
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 533 1931
imp 1932 89
imp 1933 89
imp 1926 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 658 1939
imp 1276 1940
imp 1941 89
imp 1428 1942
imp 1943 89
imp 1944 89
imp 1912 1945
imp 1946 89
imp 1889 1947
imp 337 1948
imp 1151 1949
imp 658 1950
imp 1276 1951
all 1952
= 228 260
imp 1954 89
all 1955
imp 1956 89
imp 264 1302
all 1958
all 1959
imp 1960 322
imp 1961 89
imp 1962 89
imp 259 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 305 975
imp 1972 89
all 1973
imp 1974 89
+ 260 1
= 1976 51
imp 1977 89
all 1978
imp 1979 89
imp 1980 243
v n11
* 5 1982
s 1983
+ 1984 1
= 1985 286
imp 1986 89
all 1987
imp 1988 89
+ 291 1983
= 127 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
imp 279 1997
imp 1049 1998
all 1999
all 2000
imp 2001 1068
imp 2002 89
imp 2003 89
imp 259 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 722 897
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 533 2017
imp 2018 89
imp 2019 89
imp 2012 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 658 2025
imp 1957 2026
imp 2027 89
imp 1428 2028
imp 2029 89
imp 2030 89
imp 1981 2031
imp 2032 89
imp 1975 2033
imp 337 2034
imp 1971 2035
imp 658 2036
imp 1957 2037
all 2038
all 2039
spec 1482 17 1736
spec 2040 1 2041
spec 1953 5 2042
spec 1911 1 2043
mp 232 2044 1736
imp 1079 369
imp 1151 369
all 2047
spec 1258 17 1736
= 228 5
imp 2050 89
all 2051
imp 2052 89
imp 2053 369
imp 1579 2054
imp 108 369
imp 237 2056
all 2057
spec 125 51 1736
spec 2058 227 2059
spec 2055 17 2060
spec 102 51 1736
mp 1579 2061 2062
mp 232 2063 1736
mp 658 2049 2064
spec 2048 5 2065
spec 2046 1 2066
mp 926 2067 1736
mp 369 2045 2068
mp 926 2069 1736
spec 92 1 1736
mp 92 2070 2071
+ 246 1
= 2073 1393
imp 2074 89
all 2075
imp 2076 89
= 7 246
imp 2078 89
all 2079
imp 2080 89
* 51 17
s 2082
= 169 2083
imp 2084 89
all 2085
imp 2086 89
+ 2083 1
= 2088 5
imp 2089 89
all 2090
imp 2091 89
imp 2092 186
imp 2087 2093
* 1 17
= 305 5
imp 2096 89
all 2097
imp 2098 89
imp 108 2099
imp 1359 2100
all 2101
s 55
spec 125 193 1736
spec 2102 2103 2104
spec 2094 2095 2105
= 193 2103
= 6 1
imp 2108 186
spec 110 193 1736
spec 2109 2103 2110
= 1 246
= 246 1
+ 1 51
spec 15 1 1736
spec 14 51 2115
+ 5 51
= 1 2117
= 2117 1
+ 1 0
s 2120
+ 5 0
s 2122
= 2123 193
add0 1
law 2125
refl 2121
law 2127
subst 2124 2120 1 2126 2128
addS 1 0
law 2130
subst 2119 2121 193 2129 2131
refl 2114
law 2133
subst 2118 2114 193 2132 2134
= 246 193
refl 2103
law 2137
subst 2136 55 1 1831 2138
subst 2113 193 2114 2135 2139
subst 2113 2114 233 2116 2140
subst 2112 2103 233 2141 2138
subst 2108 2114 233 2116 2135
subst 2108 233 2103 2142 2143
mp 2107 2111 2144
mp 2081 2106 2145
+ 148 1
= 2147 1393
imp 2148 89
all 2149
imp 2150 89
= 2073 148
imp 2152 89
all 2153
imp 2154 89
= 2088 146
imp 2156 89
all 2157
imp 2158 89
= 147 5
imp 2160 89
all 2161
imp 2162 89
imp 2163 2092
imp 2159 2164
* 51 112
s 2166
+ 2167 1
= 2168 17
imp 2169 89
all 2170
imp 2171 89
= 2168 5
imp 2173 89
all 2174
imp 2175 89
imp 108 2176
imp 2172 2177
all 2178
spec 125 2103 1736
spec 2179 70 2180
spec 2165 2095 2181
* 127 5
= 2088 2183
imp 2184 89
all 2185
imp 2186 89
imp 108 2187
imp 237 2188
imp 1432 2189
* 389 5
= 2088 2191
imp 2192 89
all 2193
imp 2194 89
imp 108 2195
imp 237 2196
imp 1276 2197
all 2198
= 2088 148
imp 2200 89
all 2201
imp 2202 89
imp 108 2203
imp 237 2204
imp 232 2205
all 2206
all 2207
spec 1499 51 1736
spec 2208 17 2209
spec 2199 1 2210
spec 2190 1 2211
mp 232 2212 1736
mp 369 2213 2068
mp 92 2214 2071
mp 2155 2182 2215
= 70 2095
= 148 1
imp 2218 2163
spec 110 70 1736
spec 2219 2095 2220
= 435 1080
spec 66 17 1736
spec 2222 1 2223
mp 2217 2221 2224
mp 2151 2216 2225
mp 2077 2146 2226
mp 1872 2072 2227
intro 2228
intro 2229
gen 2230
gen 2231
gen 2232
mp 1528 1868 2233
intro 2234
* 306 17
+ 2236 1
= 2237 148
imp 2238 89
all 2239
imp 2240 89
= 1489 2236
imp 2242 89
all 2243
imp 2244 89
* 723 112
= 1162 2246
imp 2247 89
all 2248
imp 2249 89
+ 2246 1
= 2251 5
imp 2252 89
all 2253
imp 2254 89
= 1162 5
imp 2256 89
all 2257
imp 2258 89
imp 2255 2259
imp 2250 2260
* 260 127
s 2262
+ 2263 1
= 2264 17
imp 2265 89
all 2266
imp 2267 89
= 2264 5
imp 2269 89
all 2270
imp 2271 89
imp 108 2272
imp 2268 2273
all 2274
* 304 5
s 148
spec 125 2277 1736
spec 2275 2276 2278
spec 2261 70 2279
+ 146 51
+ 2281 1
= 2282 2236
imp 2283 89
all 2284
imp 2285 89
= 1489 2281
imp 2287 89
all 2288
imp 2289 89
+ 1160 51
= 1162 2291
imp 2292 89
all 2293
imp 2294 89
+ 2291 1
= 2296 5
imp 2297 89
all 2298
imp 2299 89
imp 2300 2259
imp 2295 2301
+ 148 51
spec 2275 2303 2278
spec 2302 2276 2304
= 2277 2303
= 1488 1
imp 2307 2259
spec 110 2277 1736
spec 2308 2303 2309
+ 51 1393
= 1 2281
= 2281 1
+ 1393 51
* 17 127
+ 2315 1
+ 1 2315
= 2316 2317
spec 15 1393 1736
spec 2318 51 2319
= 2281 2114
* 127 1
* 1 127
= 2322 2323
spec 66 112 1736
spec 2324 5 2325
refl 2303
law 2327
subst 2321 148 1393 2326 2328
subst 2313 2314 2311 2320 2329
subst 2312 2303 2311 2330 2328
s 1393
+ 2315 51
= 1 2333
= 2333 1
+ 1393 0
s 2336
+ 2315 0
s 2338
= 2339 193
add0 1393
law 2341
refl 2337
law 2343
subst 2340 2336 1393 2342 2344
addS 1393 0
law 2346
subst 2335 2337 2332 2345 2347
refl 2314
law 2349
subst 2334 2314 2332 2348 2350
= 1488 193
refl 2277
law 2353
subst 2352 148 1393 2326 2354
subst 2307 2332 2314 2351 2355
subst 2307 2314 2311 2320 2356
subst 2307 2311 2303 2331 2357
mp 2306 2310 2358
mp 2290 2305 2359
+ 146 17
+ 2361 1
= 2362 2236
imp 2363 89
all 2364
imp 2365 89
= 2282 2361
imp 2367 89
all 2368
imp 2369 89
+ 1160 112
= 2296 2371
imp 2372 89
all 2373
imp 2374 89
+ 2371 1
= 2376 5
imp 2377 89
all 2378
imp 2379 89
imp 2380 2300
imp 2375 2381
+ 2262 51
+ 2383 1
= 2384 17
imp 2385 89
all 2386
imp 2387 89
= 2384 5
imp 2389 89
all 2390
imp 2391 89
imp 108 2392
imp 2388 2393
all 2394
+ 148 5
spec 125 2303 1736
spec 2395 2396 2397
spec 2382 2276 2398
= 147 146
imp 2400 89
all 2401
imp 2402 89
+ 1160 1
= 2404 1160
imp 2405 89
all 2406
imp 2407 89
+ 1160 5
= 2296 2409
imp 2410 89
all 2411
imp 2412 89
imp 369 2413
imp 2408 2414
+ 2262 1
= 2416 2262
imp 2417 89
all 2418
imp 2419 89
+ 2262 17
+ 2421 1
+ 2262 5
= 2422 2423
imp 2424 89
all 2425
imp 2426 89
imp 108 2427
imp 2420 2428
all 2429
* 683 389
+ 2431 1
= 2432 112
imp 2433 89
all 2434
imp 2435 89
+ 2431 17
+ 2437 1
= 2438 135
imp 2439 89
all 2440
imp 2441 89
imp 108 2442
imp 2436 2443
all 2444
all 2445
spec 144 148 1736
spec 2446 148 2447
spec 2430 51 2448
spec 2415 5 2449
spec 92 148 1736
mp 2403 2450 2451
mp 237 2452 1736
mp 2370 2399 2453
= 2396 2276
= 2361 1
imp 2456 2380
spec 110 2396 1736
spec 2457 2276 2458
+ 5 1393
= 1 2236
= 2236 1
+ 51 112
* 2463 5
+ 51 127
* 2465 17
= 2466 1
+ 245 148
+ 2082 146
= 2469 1
+ 5 148
+ 17 146
= 2472 25
refl 2471
law 2474
subst 2473 148 1393 2326 2475
+ 1 146
= 2469 2477
spec 56 5 1736
refl 2468
law 2480
subst 2478 245 5 2479 2481
subst 2470 2471 2460 2476 2482
* 2465 1
+ 55 2322
= 2484 2485
+ 51 5
* 2487 1
+ 55 59
= 2488 2489
all 2490
spec 80 51 1736
spec 2491 112 2492
spec 2486 5 2493
subst 2467 2468 2460 2483 2494
= 2236 2095
= 306 1
+ 112 51
+ 1 127
= 128 2499
spec 15 112 1736
spec 2500 51 2501
+ 127 51
= 1 2503
= 2503 1
+ 112 0
s 2506
+ 127 0
s 2508
= 2509 193
add0 112
law 2511
refl 2507
law 2513
subst 2510 2506 112 2512 2514
addS 112 0
law 2516
subst 2505 2507 304 2515 2517
refl 2498
law 2519
subst 2504 2498 304 2518 2520
subst 2497 2498 2463 2502 2521
refl 2276
law 2523
subst 2496 304 2463 2522 2524
subst 2462 2464 2460 2495 2525
subst 2461 2276 2460 2526 2524
+ 1393 5
spec 2318 5 2319
= 2361 42
refl 2396
law 2531
subst 2530 148 1393 2326 2532
subst 2456 2528 2460 2529 2533
subst 2456 2460 2276 2527 2534
mp 2455 2459 2535
mp 2366 2454 2536
mp 2286 2360 2537
mp 2245 2280 2538
= 1334 127
imp 2540 89
all 2541
imp 2542 89
= 2251 2183
imp 2544 89
all 2545
imp 2546 89
imp 121 2547
imp 2543 2548
+ 927 1
= 2550 389
imp 2551 89
all 2552
imp 2553 89
* 927 17
+ 2555 1
= 2556 2191
imp 2557 89
all 2558
imp 2559 89
imp 108 2560
imp 2554 2561
all 2562
s 683
+ 2564 1
= 2565 112
imp 2566 89
all 2567
imp 2568 89
* 2564 17
+ 2570 1
= 2571 148
imp 2572 89
all 2573
imp 2574 89
imp 108 2575
imp 2569 2576
all 2577
all 2578
spec 157 304 1736
spec 2579 17 2580
spec 2563 5 2581
spec 2549 1 2582
mp 1487 2583 1736
mp 108 2584 1736
mp 2241 2539 2585
intro 2586
intro 2587
intro 2588
gen 2589
gen 2590
gen 2591
gen 2592
mp 1500 2235 2593
intro 2594
spec 181 51 1736
= 1277 5
imp 2597 89
all 2598
imp 2599 89
imp 2600 2053
imp 1276 2601
imp 108 2053
imp 1384 2603
all 2604
spec 125 227 1736
spec 2605 112 2606
spec 2602 51 2607
mp 1432 2608 1736
mp 1426 2609 1736
mp 1567 2596 2610
intro 2611
dne 2612
intro 2613
mp 1427 1736 2614
spec 181 0 1736
= 113 0
imp 2617 89
all 2618
imp 2619 89
imp 794 369
imp 529 2621
spec 2058 17 2059
spec 2622 0 2623
mp 658 2624 1736
= 112 1
imp 2626 794
spec 110 17 1736
spec 2627 0 2628
mp 1282 2629 1736
mp 2620 2625 2630
mp 1388 2616 2631
intro 2632
dne 2633
intro 2634
mp 1428 1736 2635
spec 1443 1 1736
mp 333 1736 1736
mp 337 1736 1736
mp 342 2639 1736
intro 2640
mp 345 2638 2641
intro 2642
mp 348 2637 2643
intro 2644
intro 2645
intro 2646
mp 1447 2636 2647
intro 2648
mp 1450 2615 2649
intro 2650
intro 2651
intro 2652
intro 2653
intro 2654
intro 2655
gen 2656
gen 2657
gen 2658
gen 2659
mp 1483 2595 2660
intro 2661
imp 1426 89
imp 1282 89
= 17 1
imp 337 2665
imp 121 2666
spec 214 5 1736
spec 2667 1 2668
imp 219 89
spec 225 1 1736
spec 224 5 2671
imp 1281 191
imp 1284 191
imp 1971 1342
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 529 2679
imp 1276 2680
imp 2681 89
imp 2674 2682
imp 2683 89
imp 2684 89
imp 2673 2685
imp 2686 89
imp 2687 2679
imp 529 2688
imp 1276 2689
imp 1980 191
imp 264 1998
all 2692
all 2693
imp 2694 322
imp 2695 89
imp 2696 89
imp 259 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
= 305 897
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 337 2710
imp 2711 89
imp 2712 89
imp 2705 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 237 2718
imp 1957 2719
imp 2720 89
imp 244 2721
imp 2722 89
imp 2723 89
imp 2691 2724
imp 2725 89
imp 2726 2718
imp 237 2727
imp 1957 2728
all 2729
spec 364 112 1736
spec 2730 17 2731
spec 2690 5 2732
mp 1432 2733 1736
mp 658 2734 1736
mp 1453 2735 1736
= 722 127
imp 2737 89
all 2738
imp 2739 89
spec 181 112 1736
= 1334 17
imp 2742 89
all 2743
imp 2744 89
= 1334 5
imp 2746 89
all 2747
imp 2748 89
imp 108 2749
imp 2745 2750
= 2550 17
imp 2752 89
all 2753
imp 2754 89
= 2550 5
imp 2756 89
all 2757
imp 2758 89
imp 108 2759
imp 2755 2760
all 2761
spec 125 304 1736
spec 2762 1 2763
spec 2751 112 2764
imp 1284 243
imp 1926 1342
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 529 2771
imp 1276 2772
imp 2773 89
imp 2766 2774
imp 2775 89
imp 2776 89
imp 1912 2777
imp 2778 89
imp 1980 1282
= 127 0
imp 2781 1282
imp 1202 1998
all 2783
all 2784
imp 2785 1318
imp 2786 89
imp 2787 89
imp 259 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 8 260
imp 2797 89
all 2798
imp 2799 89
= 2550 897
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2800 2805
imp 2806 89
imp 2807 89
imp 2796 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 1263 2813
imp 1957 2814
imp 2815 89
imp 2782 2816
imp 2817 89
imp 2818 89
imp 2780 2819
imp 2820 89
= 305 127
imp 2822 89
all 2823
imp 2824 89
imp 1329 2749
imp 2825 2826
imp 2821 2827
imp 1263 2828
imp 1957 2829
= 228 683
imp 2831 89
all 2832
imp 2833 89
= 233 260
imp 2835 89
all 2836
imp 2837 89
+ 683 1
= 2839 51
imp 2840 89
all 2841
imp 2842 89
imp 2843 1284
= 389 0
imp 2845 1284
= 169 862
imp 2847 89
all 2848
imp 2849 89
v n12
* 5 2851
s 2852
+ 2853 1
= 2854 286
imp 2855 89
all 2856
imp 2857 89
+ 291 2852
= 127 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 279 2866
imp 2850 2867
all 2868
all 2869
* 2564 5
s 2871
= 305 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 112
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2870 2886
imp 2887 89
imp 2888 89
imp 259 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 8 683
imp 2898 89
all 2899
imp 2900 89
= 2565 281
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2901 2906
imp 2907 89
imp 2908 89
imp 2897 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2838 2914
imp 2834 2915
imp 2916 89
imp 2846 2917
imp 2918 89
imp 2919 89
imp 2844 2920
imp 2921 89
= 722 17
imp 2923 89
all 2924
imp 2925 89
imp 2705 2759
imp 2926 2927
imp 2922 2928
imp 2838 2929
imp 2834 2930
all 2931
= 228 280
imp 2933 89
all 2934
imp 2935 89
= 233 683
imp 2937 89
all 2938
imp 2939 89
+ 280 1
= 2941 51
imp 2942 89
all 2943
imp 2944 89
imp 2945 1282
= 260 0
imp 2947 1282
v n13
* 5 2949
s 2950
+ 2951 1
= 2952 286
imp 2953 89
all 2954
imp 2955 89
+ 291 2950
= 127 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2956 2962
imp 2963 89
imp 279 2964
imp 1202 2965
all 2966
all 2967
imp 2968 1318
imp 2969 89
imp 2970 89
imp 259 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
= 8 280
imp 2980 89
all 2981
imp 2982 89
s 280
+ 2984 1
= 2985 1122
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 2992 89
imp 2979 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2940 2998
imp 2936 2999
imp 3000 89
imp 2948 3001
imp 3002 89
imp 3003 89
imp 2946 3004
imp 3005 89
imp 264 2867
all 3007
all 3008
imp 3009 322
imp 3010 89
imp 3011 89
imp 259 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 2565 5
imp 3021 89
all 3022
imp 3023 89
imp 3020 3024
imp 1359 3025
imp 3006 3026
imp 2940 3027
imp 2936 3028
all 3029
all 3030
= 228 862
imp 3032 89
all 3033
imp 3034 89
+ 862 1
= 3036 51
imp 3037 89
all 3038
imp 3039 89
imp 3040 1282
v n14
* 5 3042
s 3043
+ 3044 1
= 3045 286
imp 3046 89
all 3047
imp 3048 89
+ 291 3043
= 127 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 279 3057
imp 1202 3058
all 3059
all 3060
imp 3061 1318
imp 3062 89
imp 3063 89
imp 259 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
= 1334 1287
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 1333 3077
imp 3078 89
imp 3079 89
imp 3072 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 529 3085
imp 3035 3086
imp 3087 89
imp 1285 3088
imp 3089 89
imp 3090 89
imp 3041 3091
imp 3092 89
imp 264 2965
all 3094
all 3095
imp 3096 322
imp 3097 89
imp 3098 89
imp 259 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 1363
imp 1359 3108
imp 3093 3109
imp 529 3110
imp 3035 3111
all 3112
all 3113
all 3114
spec 1372 127 1736
spec 3115 112 3116
spec 3031 5 3117
spec 2932 17 3118
spec 2830 1 3119
mp 1276 3120 1736
mp 529 3121 1736
mp 2779 3122 1736
mp 879 3123 1736
mp 1246 3124 1736
mp 1363 2765 3125
mp 533 3126 1736
mp 2740 2741 3127
intro 3128
mp 1436 1736 1736
intro 3130
intro 3131
mp 1438 1736 3132
intro 3133
dne 3134
mp 1436 3129 3135
intro 3136
mp 533 1736 1736
intro 3138
intro 3139
mp 1438 1736 3140
intro 3141
dne 3142
mp 533 3137 3143
intro 3144
mp 1439 1736 1736
intro 3146
intro 3147
mp 1441 1736 3148
intro 3149
dne 3150
mp 1439 3145 3151
intro 3152
mp 1246 1736 1736
intro 3154
intro 3155
mp 1441 1736 3156
intro 3157
dne 3158
mp 1246 3153 3159
intro 3160
mp 1442 3161 1736
mp 89 1736 3162
intro 3163
gen 3164
mp 1444 2736 3165
intro 3166
dne 3167
intro 3168
mp 2670 2672 3169
mp 108 2669 3170
imp 2099 89
imp 3172 337
spec 225 5 1736
spec 3173 1 3174
spec 2690 1 2732
mp 1432 3176 1736
mp 658 3177 1736
mp 1468 3178 1736
imp 1980 1284
imp 2781 1284
imp 2850 1998
all 3182
all 3183
imp 3184 2886
imp 3185 89
imp 3186 89
imp 259 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 2808
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1263 3200
imp 1957 3201
imp 3202 89
imp 3181 3203
imp 3204 89
imp 3205 89
imp 3180 3206
imp 3207 89
imp 1926 2749
imp 1487 3209
imp 3208 3210
imp 1263 3211
imp 1957 3212
imp 2843 2781
imp 2845 2781
= 169 1286
imp 3216 89
all 3217
imp 3218 89
imp 3219 2867
all 3220
all 3221
* 2984 5
s 3223
= 305 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 112
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3222 3238
imp 3239 89
imp 3240 89
imp 259 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 2909
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 2838 3254
imp 2834 3255
imp 3256 89
imp 3215 3257
imp 3258 89
imp 3259 89
imp 3214 3260
imp 3261 89
imp 2745 2927
imp 3262 3263
imp 2838 3264
imp 2834 3265
all 3266
spec 3031 17 3117
spec 3267 5 3268
spec 3213 1 3269
mp 1276 3270 1736
mp 529 3271 1736
mp 1355 3272 1736
mp 1359 3273 1736
mp 1151 3274 1736
mp 1363 2765 3275
mp 533 3276 1736
mp 2740 2741 3277
intro 3278
mp 1436 3279 3135
intro 3280
mp 533 3281 3143
intro 3282
mp 1456 1736 3148
intro 3284
dne 3285
mp 1439 3283 3286
intro 3287
mp 1151 1736 1736
intro 3289
intro 3290
mp 1456 1736 3291
intro 3292
dne 3293
mp 1151 3288 3294
intro 3295
mp 1457 3296 1736
mp 89 1736 3297
intro 3298
gen 3299
mp 1459 3179 3300
intro 3301
dne 3302
intro 3303
mp 223 3175 3304
mp 204 3171 3305
intro 3306
= 0 17
imp 3308 89
= 2 112
imp 3310 89
all 3311
imp 3312 89
= 0 1
imp 3314 89
imp 3315 369
imp 97 3316
spec 210 0 1736
spec 3317 17 3318
spec 97 17 1736
mp 3313 3319 3320
refl 0
law 3322
subst 191 0 17 1736 3323
mp 1282 1736 3324
intro 3325
mp 3309 3321 3326
mp 658 3307 3327
intro 3328
imp 2600 89
= 7 389
imp 3331 89
all 3332
imp 3333 89
imp 3330 3334
spec 221 112 1736
spec 3335 51 3336
mp 2663 3337 1736
mp 1432 3329 3338
mp 104 1736 3339
intro 3340
= 1 5
= 233 390
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 1392 3347
imp 3348 89
imp 3349 89
imp 1151 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 1388 3355
imp 1432 3356
imp 3357 89
imp 1380 3358
imp 3359 89
imp 3360 89
imp 1454 3361
imp 3362 89
= 233 975
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 1392 3368
imp 3369 89
imp 3370 89
imp 1971 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 1388 3376
imp 1276 3377
imp 3378 89
imp 1380 3379
imp 3380 89
imp 3381 89
imp 2673 3382
imp 3383 89
imp 3384 191
spec 1416 112 1736
spec 3385 1 3386
= 169 975
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 204 3392
imp 3393 89
imp 3394 89
imp 1926 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 369 3400
imp 1276 3401
imp 3402 89
imp 1502 3403
imp 3404 89
imp 3405 89
imp 1912 3406
imp 3407 89
subst 3408 17 0 1736 1736
mp 3363 3387 3409
refl 1
law 3411
subst 3342 1 0 3410 3412
imp 1379 243
imp 1246 3350
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 1388 3419
imp 1432 3420
imp 3421 89
imp 3414 3422
imp 3423 89
imp 3424 89
imp 1427 3425
imp 3426 89
spec 3385 5 3386
imp 191 1282
imp 1329 3395
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 369 3434
imp 1276 3435
imp 3436 89
imp 3429 3437
imp 3438 89
imp 3439 89
imp 1283 3440
imp 3441 89
subst 3442 17 0 1736 1736
mp 3427 3428 3443
subst 2665 0 1 3413 3444
mp 104 1736 3445
intro 3446
mp 2664 3341 3447
intro 3448
dne 3449
mp 104 1736 3450
intro 3451
imp 2687 191
imp 1281 3453
imp 2726 191
imp 1980 3455
all 3456
spec 1421 112 1736
spec 3457 17 3458
spec 3454 1 3459
mp 1426 3460 1736
mp 1468 3461 1736
subst 3342 1 0 3462 3412
spec 3454 5 3459
mp 1426 3464 1736
mp 1453 3465 1736
subst 2665 0 1 3463 3466
mp 104 1736 3467
intro 3468
mp 2663 3452 3469
intro 3470
dne 3471
intro 3472
intro 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 1474 2662 3478
intro 3479
mp 242 1736 1736
intro 3481
intro 3482
mp 358 1736 3483
intro 3484
dne 3485
mp 241 3486 1736
intro 3487
intro 3488
gen 3489
gen 3490
gen 3491
mp 1422 3480 3492
intro 3493
mp 1411 1736 1736
intro 3495
intro 3496
mp 1413 1736 3497
intro 3498
dne 3499
mp 1380 1736 1736
intro 3501
intro 3502
mp 1410 3500 3503
intro 3504
dne 3505
mp 1379 3506 3323
intro 3507
gen 3508
gen 3509
mp 1417 3494 3510
intro 3511
imp 2781 191
imp 2705 2808
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 1263 3518
imp 1957 3519
imp 3520 89
imp 3513 3521
imp 3522 89
imp 3523 89
imp 2691 3524
imp 3525 89
imp 3526 3518
imp 1263 3527
imp 1957 3528
imp 2843 191
= 305 281
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 337 3535
imp 3536 89
imp 3537 89
imp 3020 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 237 3543
imp 2834 3544
imp 3545 89
imp 244 3546
imp 3547 89
imp 3548 89
imp 3530 3549
imp 3550 89
imp 3551 3543
imp 237 3552
imp 2834 3553
all 3554
spec 364 127 1736
spec 3555 112 3556
spec 3529 17 3557
mp 1276 3558 1736
mp 529 3559 1736
mp 1355 3560 1736
+ 975 1
= 3562 17
imp 3563 89
all 3564
imp 3565 89
* 17 683
= 2550 3567
imp 3568 89
all 3569
imp 3570 89
+ 3567 1
= 3572 5
imp 3573 89
all 3574
imp 3575 89
imp 3576 2759
imp 3571 3577
= 2565 17
imp 3579 89
all 3580
imp 3581 89
imp 108 3024
imp 3582 3583
all 3584
* 1 389
spec 125 306 1736
spec 3585 3586 3587
spec 3578 5 3588
mp 1338 3589 1736
imp 1915 1104
imp 3591 89
imp 3592 89
imp 259 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
= 169 2984
imp 3602 89
all 3603
imp 3604 89
imp 3605 1302
all 3606
all 3607
* 112 280
s 3609
+ 3610 1
s 927
* 3612 5
s 3613
= 3611 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 3609
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 89
imp 3608 3628
imp 3629 89
imp 3630 89
imp 259 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
s 862
= 169 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 1998
all 3645
all 3646
* 127 862
s 3648
+ 3649 1
s 2564
* 3651 5
s 3652
= 3650 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 3648
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3647 3667
imp 3668 89
imp 3669 89
imp 259 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 2796 3576
imp 3678 3679
imp 2543 3680
imp 2940 3681
= 233 280
imp 3683 89
all 3684
imp 3685 89
s 1286
= 169 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 2867
all 3692
all 3693
s 2984
* 3695 5
s 3696
= 722 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 127
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 89
imp 3694 3711
imp 3712 89
imp 3713 89
imp 259 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 2897 108
imp 3722 3723
imp 2554 3724
imp 3686 3725
all 3726
= 233 862
imp 3728 89
all 3729
imp 3730 89
s 1982
= 169 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 2965
all 3737
all 3738
s 3640
* 3740 5
s 3741
= 722 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 127
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
imp 3755 89
imp 3739 3756
imp 3757 89
imp 3758 89
imp 259 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 1049 2965
all 3768
all 3769
imp 3770 1068
imp 3771 89
imp 3772 89
imp 259 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 108
imp 3767 3782
imp 2569 3783
imp 3731 3784
all 3785
all 3786
= 233 1286
imp 3788 89
all 3789
imp 3790 89
imp 3061 1221
imp 3792 89
imp 3793 89
imp 259 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 1049 3058
all 3803
all 3804
imp 3805 1068
imp 3806 89
imp 3807 89
imp 259 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 108
imp 3802 3817
imp 132 3818
imp 3791 3819
all 3820
all 3821
all 3822
spec 1271 389 1736
spec 3823 304 3824
spec 3787 17 3825
spec 3727 3586 3826
spec 3682 5 3827
spec 2055 389 2060
mp 1579 3829 2062
mp 1957 3830 1736
mp 2838 3828 3831
mp 1487 3832 1736
* 112 862
s 3834
+ 3835 1
= 3836 3653
imp 3837 89
all 3838
imp 3839 89
+ 3658 3834
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 3848 89
imp 3647 3849
imp 3850 89
imp 3851 89
imp 259 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3195 3860
imp 931 2867
all 3862
all 3863
* 112 1286
s 3865
+ 3866 1
= 3867 940
imp 3868 89
all 3869
imp 3870 89
+ 945 3865
= 17 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 3879 89
imp 3864 3880
imp 3881 89
imp 3882 89
imp 259 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3020 3891
all 3892
spec 968 389 1736
spec 3893 112 3894
spec 3861 1 3895
mp 1329 3896 1736
mp 3639 3833 3897
mp 3601 3898 1736
mp 3566 3590 3899
intro 3900
mp 1338 1736 1736
intro 3902
intro 3903
mp 1340 1736 3904
intro 3905
dne 3906
mp 1338 3901 3907
intro 3908
mp 1333 1736 1736
intro 3910
intro 3911
mp 1340 1736 3912
intro 3913
dne 3914
mp 1333 3909 3915
intro 3916
mp 1341 1736 1736
intro 3918
intro 3919
mp 1343 1736 3920
intro 3921
dne 3922
mp 1341 3917 3923
intro 3924
mp 1329 1736 1736
intro 3926
intro 3927
mp 1343 1736 3928
intro 3929
dne 3930
mp 1329 3925 3931
intro 3932
mp 1344 3933 1736
mp 2745 1736 3934
intro 3935
gen 3936
mp 1346 3561 3937
intro 3938
dne 3939
intro 3940
intro 3941
intro 3942
intro 3943
intro 3944
gen 3945
gen 3946
gen 3947
gen 3948
gen 3949
mp 1373 3512 3950
intro 3951
= 435 5
imp 3953 89
all 3954
imp 3955 89
imp 192 121
imp 3956 3957
spec 383 5 1736
spec 3958 1 3959
= 1277 127
imp 3961 89
all 3962
imp 3963 89
imp 2850 1302
all 3965
all 3966
= 1334 2872
imp 3968 89
all 3969
imp 3970 89
+ 2877 389
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 3967 3980
imp 3981 89
imp 3982 89
imp 259 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 1329 3956
imp 3991 3992
imp 3964 3993
= 1976 389
imp 3995 89
all 3996
imp 3997 89
imp 3219 1998
all 3999
all 4000
= 722 3224
imp 4002 89
all 4003
imp 4004 89
+ 3229 127
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 4001 4014
imp 4015 89
imp 4016 89
imp 259 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3195 380
imp 4025 4026
imp 3998 4027
all 4028
= 2839 112
imp 4030 89
all 4031
imp 4032 89
= 169 1982
imp 4034 89
all 4035
imp 4036 89
imp 4037 2867
all 4038
all 4039
* 3640 5
s 4041
= 722 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 127
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
imp 4055 89
imp 4040 4056
imp 4057 89
imp 4058 89
imp 259 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 1049 2867
all 4068
all 4069
imp 4070 1068
imp 4071 89
imp 4072 89
imp 259 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 380
imp 4067 4082
imp 4033 4083
all 4084
all 4085
imp 2968 1221
imp 4087 89
imp 4088 89
imp 259 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 3781 380
imp 4097 4098
imp 132 4099
all 4100
all 4101
all 4102
spec 1253 127 1736
spec 4103 112 4104
spec 4086 17 4105
spec 4029 5 4106
spec 3994 1 4107
mp 132 4108 1736
mp 1232 4109 1736
mp 1246 4110 1736
mp 380 3960 4111
imp 369 3315
spec 189 0 1736
spec 4113 1 4114
imp 1329 369
imp 2705 369
all 4117
spec 1258 127 1736
mp 1263 4119 1736
spec 4118 17 4120
spec 4116 1 4121
mp 1246 4122 1736
mp 369 4115 4123
subst 3342 1 0 1736 3412
mp 3314 4124 4125
intro 4126
mp 192 4112 4127
intro 4128
intro 4129
intro 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 1272 3952 4137
intro 4138
imp 1045 369
all 4140
imp 1256 4141
all 4142
imp 1017 369
all 4144
ind 1256
imp 388 912
all 4147
all 4148
imp 4149 1006
imp 4150 89
imp 4151 89
imp 259 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 1018
spec 1020 5 1736
spec 4161 1 4162
mp 1017 4163 1736
subst 3342 1 51 4164 3412
spec 92 51 1736
subst 369 51 1 4165 4166
intro 4167
gen 4168
mp 4145 4146 4169
= 169 2564
imp 4171 89
all 4172
imp 4173 89
imp 4174 300
all 4175
all 4176
s 723
* 4178 5
s 4179
= 305 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 112
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 4193 89
imp 4177 4194
imp 4195 89
imp 4196 89
imp 259 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
= 5 2323
imp 4206 89
imp 1885 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4205 4212
imp 931 1137
all 4214
all 4215
imp 4216 1034
imp 4217 89
imp 4218 89
imp 259 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
= 5 3586
imp 4228 89
imp 1926 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4227 4234
all 4235
spec 1090 17 1736
spec 4236 5 4237
spec 4213 1 4238
mp 1045 4239 1736
= 1 17
mp 1081 1736 1736
intro 4242
intro 4243
mp 1083 1736 4244
intro 4245
dne 4246
refl 5
law 4248
subst 4241 5 1080 4247 4249
spec 433 1 1736
spec 432 112 4251
imp 1885 369
spec 4253 1 1736
mp 1079 1736 1736
intro 4255
intro 4256
mp 1083 1736 4257
intro 4258
dne 4259
mp 1079 4254 4260
mp 369 4252 4261
mp 529 4262 1736
subst 369 1080 5 4250 4263
mp 237 1736 4264
intro 4265
gen 4266
mp 1086 4240 4267
intro 4268
dne 4269
intro 4270
gen 4271
intro 4272
gen 4273
mp 4143 4170 4274
intro 4275
gen 4276
mp 1259 4139 4277
intro 4278
imp 2705 89
all 4280
imp 3020 89
all 4282
imp 4283 89
spec 973 389 1736
spec 4284 1 4285
= 2322 112
imp 4287 89
all 4288
imp 4289 89
* 389 1
= 4291 5
imp 4292 89
all 4293
imp 4294 89
imp 3184 3980
imp 4296 89
imp 4297 89
imp 259 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
* 260 112
s 4307
+ 4308 1
= 4309 2872
imp 4310 89
all 4311
imp 4312 89
+ 2877 4307
= 17 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4313 4319
imp 4320 89
imp 4321 89
imp 3184 4322
imp 4323 89
imp 4324 89
imp 259 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
* 683 127
s 4334
+ 4335 1
= 4336 3224
imp 4337 89
all 4338
imp 4339 89
+ 3229 4334
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4340 4346
imp 4347 89
imp 4348 89
imp 3222 4349
imp 4350 89
imp 4351 89
imp 259 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
= 2183 1
imp 3249 4361
imp 4360 4362
imp 4037 2965
all 4364
all 4365
imp 4366 4056
imp 4367 89
imp 4368 89
imp 259 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 305 4042
imp 4378 89
all 4379
imp 4380 89
+ 4047 112
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 4366 4390
imp 4391 89
imp 4392 89
imp 259 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 104
imp 4377 4402
all 4403
imp 3805 1104
imp 4405 89
imp 4406 89
imp 259 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 3816 104
imp 4415 4416
all 4417
all 4418
spec 1120 260 1736
spec 4419 127 4420
spec 4404 435 4421
spec 4363 17 4422
imp 676 2867
all 4424
all 4425
s 2276
= 4336 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 4334
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4426 4441
imp 4442 89
imp 4443 89
imp 259 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
+ 1982 683
= 169 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 2867
all 4458
all 4459
* 683 112
s 4461
+ 4462 1
+ 862 389
s 4464
* 4465 5
s 4466
= 4463 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 4461
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
imp 4480 89
imp 4460 4481
imp 4482 89
imp 4483 89
imp 259 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4081 4492
+ 2851 260
= 169 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 2965
all 4499
all 4500
* 280 112
s 4502
+ 4503 1
+ 1286 127
s 4505
* 4506 5
s 4507
= 4504 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 4502
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4521 89
imp 4501 4522
imp 4523 89
imp 4524 89
imp 259 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 3107 4533
all 4534
= 2550 3224
imp 4536 89
all 4537
imp 4538 89
+ 3229 260
= 17 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 89
imp 4001 4548
imp 4549 89
imp 4550 89
imp 259 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4040 4390
imp 4560 89
imp 4561 89
imp 259 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 264 3058
all 4571
all 4572
imp 4573 322
imp 4574 89
imp 4575 89
imp 259 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
+ 2949 260
= 169 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 3058
all 4590
all 4591
+ 1982 127
s 4593
* 4594 5
s 4595
= 1162 4596
imp 4597 89
all 4598
imp 4599 89
* 1 4596
+ 4601 1160
= 17 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4600 4607
imp 4608 89
imp 4609 89
imp 4592 4610
imp 4611 89
imp 4612 89
imp 259 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4584 4621
all 4622
all 4623
imp 4570 4624
v n15
* 5 4626
s 4627
+ 4628 1
= 4629 286
imp 4630 89
all 4631
imp 4632 89
+ 291 4627
= 127 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 279 4641
imp 264 4642
all 4643
all 4644
imp 4645 322
imp 4646 89
imp 4647 89
imp 259 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 1156 4642
all 4657
all 4658
imp 4659 1180
imp 4660 89
imp 4661 89
imp 259 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4656 4670
all 4671
all 4672
imp 3107 4673
all 4674
spec 1197 260 1736
spec 4675 389 4676
spec 4625 112 4677
mp 4559 4678 1736
spec 4535 5 4679
spec 4493 1 4680
mp 2705 4681 1736
subst 4452 640 127 1736 4682
mp 4333 4423 4683
mp 4306 4684 1736
= 435 435
= 2322 2183
imp 4687 89
spec 4688 1 1736
refl 435
law 4690
mp 4686 4689 4691
intro 4692
subst 4295 435 17 4685 4693
mp 4290 1736 4694
intro 4695
gen 4696
mp 4281 4286 4697
intro 4698
dne 4699
mp 439 1736 4700
intro 4701
gen 4702
mp 131 1736 4703
intro 4704
dne 4705
intro 4706
intro 4707
intro 4708
gen 4709
gen 4710
gen 4711
gen 4712
gen 4713
mp 1254 4279 4714
intro 4715
+ 280 927
= 169 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 1137
all 4722
all 4723
+ 260 306
s 4725
* 4726 5
s 4727
= 1162 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 1160
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
imp 4741 89
imp 4724 4742
imp 4743 89
imp 4744 89
imp 259 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4227 4753
all 4754
imp 1193 4755
all 4756
imp 388 300
all 4758
all 4759
imp 4760 1006
imp 4761 89
imp 4762 89
imp 259 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
+ 683 0
= 169 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 300
all 4777
all 4778
* 127 112
s 4780
+ 4781 1
+ 389 0
s 4783
* 4784 5
s 4785
= 4782 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 4780
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 89
imp 4779 4800
imp 4801 89
imp 4802 89
imp 259 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4771 4811
all 4812
ind 1193
+ 280 0
= 169 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 1137
all 4820
all 4821
+ 260 0
s 4823
* 4824 5
s 4825
= 305 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 112
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 89
imp 4822 4840
imp 4841 89
imp 4842 89
imp 259 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
= 1 69
= 70 17
imp 388 1137
all 4854
all 4855
imp 4856 1006
imp 4857 89
imp 4858 89
imp 259 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 1018
spec 1020 112 1736
spec 4868 1 4869
mp 4771 4870 1736
subst 3342 1 51 4871 3412
spec 53 5 1736
subst 4853 51 1 4872 4873
refl 59
law 4875
subst 4852 59 5 4874 4876
imp 676 1137
all 4878
all 4879
= 1334 4427
imp 4881 89
all 4882
imp 4883 89
+ 4432 389
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 4880 4893
imp 4894 89
imp 4895 89
imp 259 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
+ 17 0
= 1 2506
add0 17
law 4907
refl 4905
law 4909
subst 4906 4905 17 4908 4910
subst 4904 17 4905 4911 1736
subst 4851 5 59 4877 4912
intro 4913
gen 4914
mp 4813 4814 4915
imp 4174 1302
all 4917
all 4918
imp 4919 4194
imp 4920 89
imp 4921 89
imp 259 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
* 1 260
= 5 4931
imp 4932 89
imp 2796 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4930 4938
imp 931 1998
all 4940
all 4941
imp 4942 1034
imp 4943 89
imp 4944 89
imp 259 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
* 1 683
= 5 4954
imp 4955 89
imp 4081 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4953 4961
all 4962
spec 1090 127 1736
spec 4963 5 4964
spec 4939 1 4965
mp 4227 4966 1736
+ 862 2564
= 169 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 1302
all 4973
all 4974
+ 683 723
s 4976
* 4977 5
s 4978
= 2264 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 2262
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 89
imp 4975 4993
imp 4994 89
imp 4995 89
imp 259 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
+ 1286 2984
= 169 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 1998
all 5010
all 5011
s 4717
* 5013 5
s 5014
= 305 5015
imp 5016 89
all 5017
imp 5018 89
* 1 5015
+ 5020 112
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5019 5026
imp 5027 89
imp 5028 89
imp 5012 5029
imp 5030 89
imp 5031 89
imp 259 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
* 435 389
* 2183 260
= 5042 1
* 112 3586
* 127 975
= 5045 2322
subst 4241 5 3586 1736 4249
refl 5044
law 5048
subst 5046 3586 5 5047 5049
* 1 935
= 1 5045
= 5045 1
* 1080 389
* 338 1
* 5 2322
= 5055 5056
spec 86 1 1736
spec 85 112 5058
spec 5057 389 5059
= 5042 4931
spec 2324 1 2325
refl 5041
law 5063
subst 5061 435 1080 5062 5064
= 1 5042
* 2183 1
* 127 59
= 5067 5068
* 2191 1
* 389 59
= 5070 5071
all 5072
spec 86 112 1736
spec 5073 1 5074
spec 5069 389 5075
subst 5066 5041 5044 5076 5064
subst 5053 5041 5054 5065 5077
subst 5053 5054 5051 5060 5078
subst 5052 5044 5051 5079 5049
subst 5043 5054 5051 5060 5065
subst 5043 5051 5044 5080 5081
subst 5043 5044 148 5050 5082
imp 676 1998
all 5084
all 5085
* 4334 862
s 5087
+ 5088 1
= 5089 4427
imp 5090 89
all 5091
imp 5092 89
+ 4432 5087
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 5101 89
imp 5086 5102
imp 5103 89
imp 5104 89
imp 259 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
s 133
+ 127 168
+ 389 112
s 5116
= 5117 1
+ 17 127
+ 51 5119
+ 389 304
= 1 5121
= 5121 1
+ 51 17
+ 127 5124
+ 389 2463
= 5126 1
+ 51 133
+ 51 5116
= 5129 233
+ 1 389
= 1277 5131
spec 15 127 1736
spec 5132 17 5133
refl 5128
law 5135
subst 5130 133 5119 5134 5136
+ 389 233
+ 51 1277
= 5138 5139
+ 260 8
+ 5 1976
= 5141 5142
all 5143
spec 34 127 1736
spec 5144 51 5145
spec 5140 17 5146
subst 5127 5128 5120 5137 5147
= 5121 1277
= 304 1
+ 17 51
+ 1 112
= 113 5152
spec 15 17 1736
spec 5153 51 5154
= 1 2498
= 2498 1
s 4905
= 2507 193
refl 5158
law 5160
subst 5159 4905 17 4908 5161
addS 17 0
law 5163
subst 5157 5158 168 5162 5164
refl 5151
law 5166
subst 5156 5151 168 5165 5167
subst 5150 5151 5124 5155 5168
refl 5115
law 5170
subst 5149 168 5124 5169 5171
subst 5123 5125 5120 5148 5172
subst 5122 5115 5120 5173 5171
+ 5119 51
+ 112 389
+ 5176 51
= 5177 1
+ 17 2465
+ 112 233
+ 51 113
= 5180 5181
+ 127 8
+ 5 128
= 5183 5184
all 5185
spec 34 17 1736
spec 5186 51 5187
spec 5182 127 5188
+ 17 2503
+ 389 51
+ 112 5191
= 5192 113
spec 5132 51 5133
refl 5190
law 5195
subst 5193 2503 2465 5194 5196
+ 5176 1
+ 112 1277
= 5198 5199
+ 127 5
+ 5201 1
= 5202 5183
all 5203
spec 23 17 1736
spec 5204 127 5205
spec 5200 51 5206
subst 5178 5190 5179 5197 5207
subst 5178 5179 5120 5189 5208
s 5119
= 1 5177
+ 5119 0
s 5212
+ 5176 0
s 5214
= 5215 193
add0 5119
law 5217
refl 5213
law 5219
subst 5216 5212 5119 5218 5220
addS 5119 0
law 5222
subst 5178 5213 5210 5221 5223
refl 5175
law 5225
subst 5211 5175 5210 5224 5226
= 5117 193
refl 5114
law 5229
subst 5228 133 5119 5134 5230
subst 5118 5210 5175 5227 5231
subst 5118 5175 5120 5209 5232
subst 5118 5120 5115 5174 5233
+ 862 683
= 169 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 1302
all 5240
all 5241
+ 683 389
s 5243
* 5244 5
s 5245
= 4309 5246
imp 5247 89
all 5248
imp 5249 89
* 1 5246
+ 5251 4307
= 17 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5250 5257
imp 5258 89
imp 5259 89
imp 5242 5260
imp 5261 89
imp 5262 89
imp 259 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
+ 1286 280
= 169 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 1998
all 5277
all 5278
s 1152
* 5280 5
s 5281
= 305 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 112
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 89
imp 5279 5296
imp 5297 89
imp 5298 89
imp 259 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
s 5272
= 169 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 1998
all 5313
all 5314
s 5280
* 5316 5
s 5317
= 3836 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 3834
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 89
imp 5315 5332
imp 5333 89
imp 5334 89
imp 259 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5307 5343
spec 3893 133 3894
spec 5344 435 5345
= 4463 5282
imp 5347 89
all 5348
imp 5349 89
+ 5287 4461
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 5279 5359
imp 5360 89
imp 5361 89
imp 259 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 2796 5370
spec 5371 1 1736
mp 1926 5372 1736
mp 5271 5346 5373
subst 5113 5114 5115 5234 5374
subst 5040 5041 148 5083 5375
intro 5376
mp 4228 1736 1736
intro 5378
intro 5379
mp 4230 1736 5380
intro 5381
dne 5382
mp 4228 5377 5383
intro 5384
mp 1926 1736 1736
intro 5386
intro 5387
mp 4230 1736 5388
intro 5389
dne 5390
mp 1926 5385 5391
intro 5392
mp 4231 5393 1736
mp 5004 1736 5394
intro 5395
gen 5396
mp 4233 4967 5397
intro 5398
dne 5399
intro 5400
gen 5401
intro 5402
gen 5403
mp 4757 4916 5404
intro 5405
gen 5406
gen 5407
gen 5408
mp 1198 4716 5409
intro 5410
= 722 4180
imp 5412 89
all 5413
imp 5414 89
+ 4185 127
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 4177 5424
imp 5425 89
imp 5426 89
imp 259 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 4205 104
imp 5435 5436
all 5437
all 5438
imp 1119 5439
all 5440
= 722 246
imp 5442 89
all 5443
imp 5444 89
+ 251 127
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
imp 5453 89
imp 4149 5454
imp 5455 89
imp 5456 89
imp 259 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 4160 104
imp 5465 5466
all 5467
all 5468
ind 1119
imp 4771 1018
spec 1020 17 1736
spec 5471 1 5472
mp 4160 5473 1736
subst 3342 1 51 5474 3412
spec 5471 5 5472
mp 5465 5476 1736
subst 2665 51 1 5475 5477
intro 5478
intro 5479
gen 5480
gen 5481
mp 5469 5470 5482
= 17 2323
imp 5484 89
imp 1885 5485
imp 5486 89
imp 5487 89
all 5488
imp 3605 1137
all 5490
all 5491
= 305 3614
imp 5493 89
all 5494
imp 5495 89
+ 3619 112
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 5492 5505
imp 5506 89
imp 5507 89
imp 259 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 3967 2886
imp 5517 89
imp 5518 89
imp 259 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 4229
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5516 5532
imp 931 1302
all 5534
all 5535
imp 5536 1034
imp 5537 89
imp 5538 89
imp 259 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 2012 4933
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5547 5552
all 5553
spec 1090 112 1736
spec 5554 17 5555
spec 5533 5 5556
mp 5435 5557 1736
= 17 3586
imp 5559 89
imp 5527 5560
imp 5561 89
imp 5562 89
all 5563
= 722 3614
imp 5565 89
all 5566
imp 5567 89
+ 3619 127
= 17 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 5576 89
imp 5492 5577
imp 5578 89
imp 5579 89
imp 259 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 3644 1302
all 5589
all 5590
= 305 3653
imp 5592 89
all 5593
imp 5594 89
+ 3658 112
= 17 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 89
imp 5591 5604
imp 5605 89
imp 5606 89
imp 259 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 4001 3238
imp 5616 89
imp 5617 89
imp 259 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 4933
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5615 5631
spec 4963 112 4964
spec 5632 5 5633
mp 5588 5634 1736
= 112 17
= 127 1
* 17 260
= 5638 1
= 1 112
mp 5559 1736 1736
intro 5641
intro 5642
mp 5561 1736 5643
intro 5644
dne 5645
refl 17
law 5647
subst 5640 17 3586 5646 5648
= 5638 4931
= 722 2872
imp 5651 89
all 5652
imp 5653 89
+ 2877 127
= 17 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5654 5660
imp 5661 89
imp 5662 89
imp 3967 5663
imp 5664 89
imp 5665 89
imp 259 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
= 1334 3224
imp 5675 89
all 5676
imp 5677 89
+ 3229 389
= 17 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
imp 5686 89
imp 4001 5687
imp 5688 89
imp 5689 89
imp 259 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5626 2665
imp 5698 5699
imp 4570 104
imp 4067 5701
all 5702
spec 5703 5 1736
spec 5700 1 5704
= 112 390
imp 5706 89
imp 5674 5707
mp 5674 1736 1736
intro 5709
intro 5710
mp 5708 1736 5711
intro 5712
dne 5713
mp 5674 5705 5714
mp 5527 1736 1736
intro 5716
intro 5717
mp 5561 1736 5718
intro 5719
dne 5720
mp 5527 5715 5721
refl 390
law 5723
subst 5650 5 1 5722 5724
subst 5639 3586 17 5649 5725
mp 5706 1736 1736
intro 5727
intro 5728
mp 5708 1736 5729
intro 5730
dne 5731
subst 5637 390 17 5726 5732
mp 5636 1736 5733
intro 5734
gen 5735
mp 5564 5635 5736
intro 5737
dne 5738
mp 37 1736 5739
intro 5740
gen 5741
mp 5489 5558 5742
intro 5743
dne 5744
intro 5745
intro 5746
gen 5747
gen 5748
intro 5749
gen 5750
mp 5441 5483 5751
gen 5752
mp 1121 5411 5753
intro 5754
imp 5489 89
= 112 3586
imp 5757 89
imp 5527 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
* 723 17
s 5764
= 7 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 5
= 112 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
all 5779
= 389 272
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 270 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
all 5790
spec 505 5 1736
spec 5791 1 5792
spec 503 112 5793
= 127 4931
imp 5795 89
imp 5626 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
spec 5799 1 1736
= 127 252
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 250 5807
imp 5808 89
= 260 272
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 270 5814
imp 5815 89
= 260 1129
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 1128 5821
imp 5822 89
imp 5816 5823
imp 1202 5824
all 5825
all 5826
= 169 1207
imp 5828 89
all 5829
imp 5830 89
+ 1212 17
= 127 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5831 5837
imp 5838 89
imp 5839 89
imp 5827 5840
imp 5841 89
imp 5842 89
imp 5809 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
spec 5525 17 1736
= 228 2083
imp 5850 89
all 5851
imp 5852 89
* 1 2083
+ 5854 51
= 112 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
* 284 127
s 5863
= 283 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 281
= 389 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 886 5877
imp 1049 5878
all 5879
all 5880
imp 5881 5779
imp 5882 89
imp 5883 89
imp 5862 5884
imp 5885 89
spec 5846 5 1736
mp 5862 1736 1736
= 305 2984
imp 5889 89
all 5890
imp 5891 89
= 7 549
imp 5893 89
all 5894
imp 5895 89
* 1 549
+ 5897 5
= 260 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
s 304
* 5906 389
s 5907
= 1124 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 1122
= 260 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
imp 5905 5921
imp 5892 5922
* 284 260
s 5924
= 1289 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 1287
= 683 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 692 5938
imp 3644 5939
all 5940
spec 5941 5 1736
spec 5923 1 5942
= 2839 2564
imp 5944 89
all 5945
imp 5946 89
= 305 280
imp 5948 89
all 5949
imp 5950 89
= 2941 5
imp 5952 89
all 5953
imp 5954 89
imp 5955 2099
imp 5951 5956
imp 108 1363
imp 2926 5958
all 5959
spec 125 6 1736
spec 5960 260 5961
spec 5957 927 5962
mp 1049 5963 1736
spec 102 260 1736
mp 5947 5964 5965
mp 4174 5943 5966
mp 886 5967 1736
intro 5968
intro 5969
gen 5970
gen 5971
mp 5881 1736 5972
mp 5778 5973 1736
intro 5974
mp 5883 5888 5975
intro 5976
mp 5886 5887 5977
intro 5978
mp 5848 5849 5979
intro 5980
mp 5527 1736 5981
* 4178 17
s 5983
= 977 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 975
= 112 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
= 722 5984
imp 5998 89
all 5999
imp 6000 89
+ 5989 127
= 112 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
* 3612 112
s 6010
= 1334 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 389
= 127 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
= 7 6011
imp 6025 89
all 6026
imp 6027 89
+ 6016 5
= 127 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 5637
imp 6024 6037
* 3651 127
s 6039
= 169 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 17
= 389 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
= 7 6040
imp 6054 89
all 6055
imp 6056 89
+ 6045 5
= 389 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 104
imp 6053 6066
all 6067
= 169 549
imp 6069 89
all 6070
imp 6071 89
+ 5897 17
= 260 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 5905 104
imp 6080 6081
all 6082
all 6083
= 683 627
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 625 6089
imp 6090 89
= 683 776
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 775 6096
imp 6097 89
imp 6098 104
imp 6091 6099
all 6100
all 6101
all 6102
spec 789 17 1736
spec 6103 5 6104
spec 6084 306 6105
spec 6068 112 6106
spec 6038 3586 6107
mp 6009 6108 1736
= 1334 723
imp 6110 89
all 6111
imp 6112 89
= 2550 927
imp 6114 89
all 6115
imp 6116 89
* 927 112
s 6118
= 7 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 5
= 127 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
= 899 6011
imp 6133 89
all 6134
imp 6135 89
+ 6016 897
= 127 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6132 6144
imp 6117 6145
imp 4174 5878
all 6147
spec 6148 127 1736
spec 6146 1 6149
spec 92 306 1736
mp 6113 6150 6151
mp 5778 6152 1736
mp 5997 6109 6153
mp 5757 5982 6154
intro 6155
mp 5760 5802 6156
intro 6157
mp 5801 1736 6158
intro 6159
gen 6160
mp 5780 5794 6161
intro 6162
dne 6163
intro 6164
mp 1033 1736 1736
intro 6166
intro 6167
mp 1035 1736 6168
intro 6169
dne 6170
mp 1033 6165 6171
intro 6172
mp 934 1736 1736
intro 6174
intro 6175
mp 1035 1736 6176
intro 6177
dne 6178
mp 934 6173 6179
intro 6180
mp 1036 1736 1736
intro 6182
intro 6183
mp 1038 1736 6184
intro 6185
dne 6186
mp 1036 6181 6187
intro 6188
mp 259 1736 1736
intro 6190
intro 6191
mp 1038 1736 6192
intro 6193
dne 6194
mp 259 6189 6195
intro 6196
mp 1039 6197 1736
mp 5763 1736 6198
intro 6199
gen 6200
mp 1041 1736 6201
intro 6202
dne 6203
mp 5756 1736 6204
intro 6205
gen 6206
mp 1044 1736 6207
intro 6208
dne 6209
intro 6210
gen 6211
gen 6212
gen 6213
mp 1091 5755 6214
intro 6215
= 5 51
= 17 51
= 722 2083
imp 6219 89
all 6220
imp 6221 89
+ 5854 127
= 112 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
= 7 2083
imp 6231 89
all 6232
imp 6233 89
+ 5854 5
= 112 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 2626
imp 6230 6243
= 169 2167
imp 6245 89
all 6246
imp 6247 89
* 1 2167
+ 6249 17
= 127 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
= 7 2167
imp 6258 89
all 6259
imp 6260 89
+ 6249 5
= 127 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 104
imp 6257 6270
all 6271
= 260 627
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 625 6277
imp 6278 89
= 260 776
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 775 6284
imp 6285 89
imp 6286 104
imp 6279 6287
all 6288
all 6289
all 6290
spec 789 5 1736
spec 6291 1 6292
spec 787 0 6293
spec 6272 17 6294
spec 6244 51 6295
mp 1005 6296 1736
mp 259 6297 1736
intro 6298
mp 1005 1736 1736
intro 6300
intro 6301
mp 1007 1736 6302
intro 6303
dne 6304
mp 1005 6299 6305
intro 6306
mp 993 1736 1736
intro 6308
intro 6309
mp 1007 1736 6310
intro 6311
dne 6312
mp 993 6307 6313
intro 6314
mp 1008 1736 1736
intro 6316
intro 6317
mp 1010 1736 6318
intro 6319
dne 6320
mp 1008 6315 6321
intro 6322
mp 1010 1736 6192
intro 6324
dne 6325
mp 259 6323 6326
intro 6327
mp 1011 6328 1736
mp 6218 1736 6329
intro 6330
gen 6331
mp 1013 1736 6332
intro 6333
dne 6334
mp 6217 1736 6335
intro 6336
gen 6337
mp 1016 1736 6338
intro 6339
dne 6340
intro 6341
gen 6342
gen 6343
mp 1021 6216 6344
intro 6345
imp 1045 89
all 6347
imp 6348 89
imp 972 6349
all 6350
imp 1017 89
all 6352
imp 6353 89
ind 972
spec 6352 51 1736
mp 420 6356 1863
intro 6357
mp 6354 6355 6358
imp 4205 89
all 6360
imp 6361 89
spec 6360 2095 1736
* 112 260
s 6364
+ 6365 1
= 6366 4180
imp 6367 89
all 6368
imp 6369 89
+ 4185 6364
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 4177 6379
imp 6380 89
imp 6381 89
imp 259 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 1079 6390
* 112 683
s 6392
+ 6393 1
= 6394 940
imp 6395 89
all 6396
imp 6397 89
+ 945 6392
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 89
imp 4216 6407
imp 6408 89
imp 6409 89
imp 259 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 1151 6418
all 6419
spec 968 17 1736
spec 6420 5 6421
spec 6391 1 6422
mp 926 6423 1736
mp 965 6363 6424
intro 6425
mp 6362 1736 6426
intro 6427
gen 6428
mp 971 1736 6429
intro 6430
dne 6431
intro 6432
gen 6433
mp 6351 6359 6434
gen 6435
mp 974 6346 6436
intro 6437
* 127 260
s 6439
+ 6440 1
= 6441 4180
imp 6442 89
all 6443
imp 6444 89
+ 4185 6439
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 4177 6454
imp 6455 89
imp 6456 89
imp 259 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
* 389 683
s 6466
+ 6467 1
= 6468 3614
imp 6469 89
all 6470
imp 6471 89
+ 3619 6466
= 17 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 6480 89
imp 5492 6481
imp 6482 89
imp 6483 89
imp 259 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 7 546
imp 6493 89
all 6494
imp 6495 89
* 1 546
+ 6497 5
= 260 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 279
imp 3605 6506
all 6507
all 6508
imp 6509 89
imp 6480 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 692 279
imp 3644 6518
all 6519
all 6520
imp 6521 89
imp 5603 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
= 862 831
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 829 6535
imp 6536 89
imp 6537 279
imp 264 6538
all 6539
all 6540
imp 6541 89
imp 321 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
all 6550
all 6551
spec 854 5 1736
spec 6552 1 6553
spec 852 304 6554
spec 6530 2315 6555
* 260 280
s 6557
+ 6558 1
= 6559 3653
imp 6560 89
all 6561
imp 6562 89
+ 3658 6557
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 5591 6572
imp 6573 89
imp 6574 89
imp 259 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 3691 1998
all 6584
all 6585
* 683 862
s 6587
+ 6588 1
= 6589 3697
imp 6590 89
all 6591
imp 6592 89
+ 3702 6587
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
imp 6601 89
imp 6586 6602
imp 6603 89
imp 6604 89
imp 259 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
= 112 252
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 250 6618
imp 6619 89
= 389 1294
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 1293 6625
imp 6626 89
imp 5787 6627
imp 3644 6628
all 6629
all 6630
= 112 6564
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6563 6636
imp 6637 89
imp 6638 89
imp 6631 6639
imp 6640 89
imp 6641 89
imp 6620 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
spec 6611 5 1736
spec 6645 1 1736
= 228 2167
imp 6650 89
all 6651
imp 6652 89
+ 6249 51
= 127 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
= 233 927
imp 6662 89
all 6663
imp 6664 89
= 233 2564
imp 6666 89
all 6667
imp 6668 89
* 51 127
s 6670
= 7 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 5
= 389 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 6242
imp 6669 6685
spec 6508 0 1736
spec 6686 51 6687
spec 425 389 1736
mp 6665 6688 6689
mp 6661 6690 1736
mp 259 1736 6691
= 5 683
imp 6693 89
* 284 389
s 6695
= 1124 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 1122
= 260 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
+ 284 1
= 6710 2984
imp 6711 89
all 6712
imp 6713 89
+ 5906 1
= 6715 3640
imp 6716 89
all 6717
imp 6718 89
* 5906 260
s 6720
= 7 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 5
= 683 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
* 5906 127
s 6735
= 7 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 5
= 389 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6734 6749
imp 6719 6750
* 1 280
imp 838 6505
imp 3691 6753
all 6754
spec 6755 6 1736
spec 6751 6752 6756
= 6715 6
imp 6758 89
all 6759
imp 6760 89
imp 2099 6761
spec 175 6 1736
spec 6762 683 6763
mp 1202 6764 1736
mp 6714 6757 6765
= 305 862
imp 6767 89
all 6768
imp 6769 89
* 304 260
s 6771
= 7 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 5
= 683 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
= 1289 6721
imp 6786 89
all 6787
imp 6788 89
+ 6726 1287
= 683 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6789 6795
imp 6796 89
imp 6785 6797
imp 6770 6798
* 284 683
s 6800
= 1985 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 1983
= 280 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
imp 838 6814
imp 3219 6815
all 6816
spec 6817 5 1736
spec 6799 1 6818
mp 1202 6819 1736
all 6755
imp 3736 872
all 6822
all 6823
= 305 3640
imp 6825 89
all 6826
imp 6827 89
imp 783 6785
imp 6828 6829
imp 6824 6830
s 2851
= 169 6832
imp 6833 89
all 6834
imp 6835 89
* 168 862
s 6837
= 7 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 5
= 1286 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
imp 6851 838
imp 6836 6852
all 6853
all 6854
imp 6505 838
imp 3691 6856
imp 6855 6857
all 6858
* 168 1286
s 6860
= 7 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 5
= 1982 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
imp 6874 871
imp 676 6875
all 6876
all 6877
imp 692 871
imp 879 6879
imp 6878 6880
all 6881
all 6882
* 168 1982
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 2851 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
= 1286 685
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 682 6903
imp 6904 89
imp 6898 6905
imp 676 6906
all 6907
all 6908
= 280 802
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 800 6914
imp 6915 89
imp 6916 6851
imp 879 6917
imp 6909 6918
all 6919
all 6920
all 6921
* 168 2851
s 6923
= 7 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 5
= 2949 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 692
imp 676 6938
all 6939
all 6940
imp 886 6874
imp 879 6942
imp 6941 6943
all 6944
all 6945
all 6946
all 6947
= 3042 864
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 861 6953
imp 6954 89
imp 6955 692
imp 676 6956
all 6957
all 6958
= 2851 685
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 682 6964
imp 6965 89
imp 886 6966
imp 879 6967
imp 6959 6968
all 6969
all 6970
all 6971
all 6972
all 6973
spec 895 389 1736
spec 6974 127 6975
spec 6948 112 6976
spec 6922 17 6977
spec 6883 2564 6978
spec 6859 5 6979
spec 6831 1 6980
mp 6821 6981 1736
mp 3605 6982 1736
mp 279 6983 1736
mp 6505 6820 6984
mp 6709 6766 6985
intro 6986
= 25 280
imp 6988 89
all 6989
imp 6990 89
imp 2665 89
imp 6992 2099
imp 121 6993
spec 210 5 1736
spec 6994 683 6995
= 305 6
imp 6997 89
all 6998
imp 6999 89
imp 7000 121
spec 449 5 1736
spec 7001 683 7002
mp 3605 7003 1736
mp 6991 6996 7004
mp 6694 7005 1736
mp 1202 6987 7006
mp 1136 1736 7007
intro 7008
* 17 1286
s 7010
+ 7011 1
s 6
* 7013 127
s 7014
= 7012 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 7010
= 389 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
subst 4241 5 683 1736 4249
* 3740 127
s 7030
= 1289 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 1287
= 389 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
* 2984 112
s 7045
= 7 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 5
= 127 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
= 2565 7046
imp 7060 89
all 7061
imp 7062 89
+ 7051 683
= 127 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
* 3640 127
s 7072
= 2985 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 280
= 389 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 7 7073
imp 7087 89
all 7088
imp 7089 89
+ 7078 5
= 389 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
= 683 1
imp 7098 7099
imp 7086 7100
* 3687 389
s 7102
= 169 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 17
= 260 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
= 7 7103
imp 7117 89
all 7118
imp 7119 89
+ 7108 5
= 260 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 104
imp 7116 7129
all 7130
= 169 6772
imp 7132 89
all 7133
imp 7134 89
+ 6777 17
= 683 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
imp 6785 104
imp 7143 7144
all 7145
all 7146
= 280 627
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 625 7152
imp 7153 89
= 280 776
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 775 7159
imp 7160 89
imp 7161 104
imp 7154 7162
all 7163
all 7164
all 7165
spec 789 112 1736
spec 7166 17 7167
spec 7147 683 7168
spec 7131 260 7169
spec 7101 1 7170
* 2984 389
s 7172
= 2565 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 683
= 260 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
= 2985 2984
imp 7187 89
all 7188
imp 7189 89
+ 3640 1
= 7191 3640
imp 7192 89
all 7193
imp 7194 89
* 3640 260
s 7196
= 7 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 5
= 683 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 7098
imp 7195 7211
spec 6755 683 1736
spec 7212 260 7213
spec 92 2564 1736
mp 7190 7214 7215
mp 7186 7216 1736
mp 7071 7171 7217
= 169 590
imp 7219 89
all 7220
imp 7221 89
* 1 590
+ 7223 17
= 389 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
subst 7231 5 683 1736 1736
mp 7059 7218 7232
subst 7044 260 1 7233 1736
subst 7028 683 5 7029 7234
mp 1136 1736 7235
intro 7236
mp 6694 7009 7237
intro 7238
dne 7239
intro 7240
intro 7241
gen 7242
gen 7243
mp 5492 1736 7244
mp 6480 7245 1736
intro 7246
mp 6483 6692 7247
intro 7248
mp 6486 6649 7249
intro 7250
mp 6647 6648 7251
intro 7252
intro 7253
mp 6509 1736 1736
intro 7255
intro 7256
mp 6511 1736 7257
intro 7258
dne 7259
mp 6509 7254 7260
intro 7261
mp 6480 1736 1736
intro 7263
intro 7264
mp 6511 1736 7265
intro 7266
dne 7267
mp 6480 7262 7268
intro 7269
mp 6512 7270 1736
mp 6613 1736 7271
intro 7272
gen 7273
mp 6514 1736 7274
intro 7275
dne 7276
mp 6583 1736 7277
intro 7278
gen 7279
mp 6517 6556 7280
intro 7281
dne 7282
intro 7283
mp 321 1736 1736
intro 7285
intro 7286
mp 916 1736 7287
intro 7288
dne 7289
mp 321 7284 7290
intro 7291
mp 915 1736 1736
intro 7293
intro 7294
mp 916 1736 7295
intro 7296
dne 7297
mp 915 7292 7298
intro 7299
mp 917 1736 1736
intro 7301
intro 7302
mp 919 1736 7303
intro 7304
dne 7305
mp 917 7300 7306
intro 7307
mp 919 1736 6192
intro 7309
dne 7310
mp 259 7308 7311
intro 7312
mp 920 7313 1736
mp 6492 1736 7314
intro 7315
gen 7316
mp 922 1736 7317
intro 7318
dne 7319
mp 6465 1736 7320
intro 7321
gen 7322
mp 925 1736 7323
intro 7324
dne 7325
intro 7326
gen 7327
gen 7328
gen 7329
mp 969 6438 7330
intro 7331
* 304 683
s 7333
= 7 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 5
= 280 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
imp 7347 89
all 7348
imp 871 89
all 7350
imp 7351 89
= 1286 272
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 270 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
all 7362
spec 505 260 1736
spec 7363 389 7364
spec 7352 5 7365
= 169 7334
imp 7367 89
all 7368
imp 7369 89
+ 7339 17
= 280 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
* 306 280
s 7379
= 7 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 5
= 862 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
* 306 260
s 7394
= 169 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 17
= 683 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
= 7 7395
imp 7409 89
all 7410
imp 7411 89
+ 7400 5
= 683 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 104
imp 7408 7421
* 723 683
s 7423
= 169 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 17
= 280 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
= 7 7424
imp 7438 89
all 7439
imp 7440 89
+ 7429 5
= 280 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 104
imp 7437 7450
all 7451
* 304 280
s 7453
= 169 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 17
= 862 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
= 7 7454
imp 7468 89
all 7469
imp 7470 89
+ 7459 5
= 862 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7479 104
imp 7467 7480
all 7481
all 7482
= 1286 627
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 625 7488
imp 7489 89
= 1286 776
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 775 7495
imp 7496 89
imp 7497 104
imp 7490 7498
all 7499
all 7500
all 7501
spec 789 389 1736
spec 7502 127 7503
spec 7483 17 7504
spec 7452 1 7505
spec 7422 5 7506
= 722 389
imp 7508 89
all 7509
imp 7510 89
imp 7393 7420
imp 7511 7512
imp 264 6852
all 7514
spec 7515 17 1736
spec 7513 1 7516
mp 2825 7517 1736
mp 7347 7518 1736
mp 5905 7507 7519
mp 6080 7520 1736
subst 7393 1 5 7521 1736
mp 7378 1736 7522
intro 7523
gen 7524
mp 7349 7366 7525
intro 7526
dne 7527
intro 7528
intro 7529
intro 7530
gen 7531
gen 7532
gen 7533
gen 7534
gen 7535
gen 7536
gen 7537
mp 896 7332 7538
intro 7539
imp 533 454
imp 369 7541
all 7542
+ 389 17
+ 7544 1
= 7545 5
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
imp 7552 89
imp 369 7553
imp 7554 89
imp 7555 89
all 7556
+ 260 112
+ 7558 1
= 7559 5
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 457 7564
imp 7565 89
imp 7566 89
imp 369 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
spec 467 113 1736
spec 7572 5 7573
imp 871 279
imp 1049 7575
all 7576
all 7577
imp 7578 89
imp 1103 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 838 809
imp 264 7588
all 7589
all 7590
imp 7591 89
all 7592
imp 1333 454
imp 369 7594
all 7595
= 1976 5
imp 7597 89
all 7598
imp 7599 89
imp 871 809
imp 1049 7601
all 7602
all 7603
imp 7604 89
all 7605
imp 7606 89
imp 7600 7607
imp 7596 7608
imp 369 7609
= 2839 5
imp 7611 89
all 7612
imp 7613 89
imp 6851 809
imp 676 7615
all 7616
all 7617
imp 7618 89
all 7619
imp 7620 89
imp 7614 7621
imp 457 7622
imp 369 7623
all 7624
= 1982 685
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 682 7630
imp 7631 89
imp 7632 809
imp 676 7633
all 7634
all 7635
imp 7636 89
all 7637
imp 7638 89
imp 5955 7639
imp 457 7640
imp 369 7641
all 7642
all 7643
spec 822 127 1736
spec 7644 112 7645
spec 7625 17 7646
spec 7610 1 7647
mp 369 7648 1736
mp 7543 7649 1736
= 1277 7544
imp 7651 89
all 7652
imp 7653 89
= 1976 7558
imp 7655 89
all 7656
imp 7657 89
imp 7563 7600
imp 7658 7659
= 2839 17
imp 7661 89
all 7662
imp 7663 89
imp 108 7614
imp 7664 7665
all 7666
spec 125 127 1736
spec 7667 5201 7668
spec 7660 1 7669
= 5201 5201
spec 7652 5 1736
refl 5201
law 7673
mp 7671 7672 7674
intro 7675
mp 7654 7670 7676
mp 7549 7677 1736
mp 2600 7650 7678
= 1334 1207
imp 7680 89
all 7681
imp 7682 89
+ 1212 389
= 17 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
imp 6851 279
imp 1202 7692
all 7693
all 7694
imp 7695 89
imp 7691 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
s 2246
= 722 7705
imp 7706 89
all 7707
imp 7708 89
* 1 7705
+ 7710 127
= 5 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7709 7716
imp 7717 89
= 127 6498
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 6496 7723
imp 7724 89
= 112 6498
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 6496 7730
imp 7731 89
imp 7725 7732
imp 1049 7733
all 7734
all 7735
imp 7736 89
imp 7718 7737
imp 7738 89
imp 7739 89
all 7740
imp 1333 581
imp 369 7742
all 7743
imp 2800 662
imp 369 7745
all 7746
* 927 127
s 7748
= 169 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 17
= 5 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
= 389 685
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 682 7767
imp 7768 89
imp 7769 699
imp 1202 7770
all 7771
all 7772
imp 7773 89
imp 7762 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 337 7779
imp 7747 7780
imp 658 7781
imp 337 537
imp 369 7783
all 7784
= 5 6073
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 6072 7790
imp 7791 89
= 260 831
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 829 7797
imp 7798 89
= 112 831
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 829 7804
imp 7805 89
imp 7799 7806
imp 676 7807
all 7808
all 7809
imp 7810 89
imp 7792 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 533 7816
imp 7785 7817
imp 529 7818
all 7819
spec 715 1 1736
spec 714 5 7821
spec 7820 112 7822
spec 7782 17 7823
mp 237 7824 1736
mp 7744 7825 1736
= 7559 17
imp 7827 89
all 7828
imp 7829 89
= 113 7558
imp 7831 89
all 7832
imp 7833 89
+ 683 127
= 128 7835
imp 7836 89
all 7837
imp 7838 89
+ 7835 1
= 7840 5
imp 7841 89
all 7842
imp 7843 89
imp 7844 794
imp 7839 7845
= 1277 17
imp 7847 89
all 7848
imp 7849 89
imp 108 2600
imp 7850 7851
all 7852
spec 125 17 1736
spec 7853 7544 7854
spec 7846 5 7855
+ 17 389
= 7857 7544
spec 7832 389 1736
spec 5153 389 5154
mp 7858 7859 7860
intro 7861
mp 7834 7856 7862
mp 7830 7863 1736
mp 117 7826 7864
= 2550 2872
imp 7866 89
all 7867
imp 7868 89
+ 2877 260
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7869 7875
imp 7876 89
imp 6874 279
imp 2850 7878
all 7879
all 7880
imp 7881 89
imp 7877 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
spec 7888 1 1736
imp 871 7732
imp 1049 7892
all 7893
all 7894
imp 7895 89
imp 7718 7896
imp 7897 89
spec 7699 17 1736
mp 7718 1736 1736
= 389 6778
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 6776 7905
imp 7906 89
= 127 6778
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 6776 7912
imp 7913 89
imp 7907 7914
imp 5951 7915
= 389 831
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 829 7921
imp 7922 89
imp 7799 7923
imp 2850 7924
all 7925
spec 7926 5 1736
spec 7916 1 7927
mp 1049 7928 1736
* 304 862
s 7930
= 7 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 5
= 1286 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 7944 7907
imp 5951 7945
imp 6874 7799
imp 2850 7947
all 7948
spec 7949 5 1736
spec 7946 1 7950
mp 1049 7951 1736
mp 871 7952 1736
mp 7725 7929 7953
intro 7954
intro 7955
gen 7956
gen 7957
mp 7895 7900 7958
intro 7959
mp 7898 7899 7960
intro 7961
mp 7701 7891 7962
intro 7963
intro 7964
mp 7736 1736 1736
intro 7966
intro 7967
mp 7738 1736 7968
intro 7969
dne 7970
mp 7736 7965 7971
intro 7972
intro 7900
intro 7974
mp 7738 1736 7975
intro 7976
dne 7977
mp 7718 7973 7978
intro 7979
mp 7739 7980 1736
mp 7890 1736 7981
intro 7982
gen 7983
mp 7741 7865 7984
intro 7985
dne 7986
mp 7704 1736 7987
intro 7988
gen 7989
mp 7593 7679 7990
intro 7991
dne 7992
intro 7993
mp 7549 1736 1736
intro 7995
intro 7996
mp 7551 1736 7997
intro 7998
dne 7999
mp 7549 7994 8000
intro 8001
mp 7543 1736 1736
intro 8003
intro 8004
mp 7551 1736 8005
intro 8006
dne 8007
mp 7543 8002 8008
intro 8009
mp 7552 1736 1736
intro 8011
intro 8012
mp 7554 1736 8013
intro 8014
dne 8015
mp 7552 8010 8016
intro 8017
mp 369 1736 1736
intro 8019
intro 8020
mp 7554 1736 8021
intro 8022
dne 8023
mp 369 8018 8024
intro 8025
mp 7555 8026 1736
mp 7587 1736 8027
intro 8028
gen 8029
mp 7557 7574 8030
intro 8031
dne 8032
gen 8033
gen 8034
gen 8035
gen 8036
mp 855 7540 8037
intro 8038
= 169 127
imp 8040 89
all 8041
imp 8042 89
imp 838 7732
imp 8043 8044
all 8045
all 8046
imp 8047 89
all 8048
imp 8049 89
imp 337 8050
all 8051
= 25 17
imp 8053 89
all 8054
imp 8055 89
spec 8051 5 1736
spec 92 5 1736
mp 8056 8057 8058
intro 8059
= 169 306
imp 8061 89
all 8062
imp 8063 89
imp 8064 8044
all 8065
all 8066
imp 8067 89
all 8068
imp 8069 89
imp 588 8070
imp 8051 8071
all 8072
= 2 17
imp 8074 89
all 8075
imp 8076 89
imp 388 810
all 8078
all 8079
imp 8080 89
all 8081
imp 8082 89
imp 8077 8083
ind 8051
= 0 272
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 270 8090
imp 8091 89
imp 6505 8092
imp 388 8093
all 8094
all 8095
spec 8081 0 1736
= 169 17
imp 8098 89
all 8099
imp 8100 89
spec 181 5 1736
= 305 0
imp 8103 89
all 8104
imp 8105 89
imp 97 2099
imp 8106 8107
spec 5960 0 5961
spec 8108 5 8109
mp 388 8110 1736
spec 97 5 1736
mp 8077 8111 8112
mp 8101 8102 8113
intro 8114
dne 8115
intro 8116
intro 8117
gen 8118
gen 8119
mp 8096 8097 8120
intro 8121
intro 8122
mp 8084 8085 8123
= 169 723
imp 8125 89
all 8126
imp 8127 89
imp 871 699
imp 8128 8129
all 8130
all 8131
imp 8132 89
all 8133
imp 8134 89
imp 6785 89
all 8136
imp 838 89
all 8138
imp 8139 89
= 862 272
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 270 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
all 8150
spec 505 389 1736
spec 8151 127 8152
spec 8140 5 8153
imp 6851 7806
imp 931 8155
all 8156
all 8157
imp 8158 89
all 8159
imp 8160 89
* 306 389
s 8162
= 169 8163
imp 8164 89
all 8165
imp 8166 89
* 1 8163
+ 8168 17
= 5 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8167 8174
imp 8175 89
imp 7923 7806
imp 264 8177
all 8178
all 8179
imp 8180 89
imp 8176 8181
imp 8182 89
imp 8183 89
all 8184
= 59 260
imp 8186 89
all 8187
imp 8188 89
imp 1333 8189
imp 369 8190
all 8191
* 723 260
s 8193
= 169 8194
imp 8195 89
all 8196
imp 8197 89
* 1 8194
+ 8199 17
= 5 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8198 8205
imp 8206 89
= 260 864
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 861 8212
imp 8213 89
= 112 864
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 861 8219
imp 8220 89
imp 8214 8221
imp 1049 8222
all 8223
all 8224
imp 8225 89
imp 8207 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 1333 8231
imp 8192 8232
imp 1263 8233
= 59 683
imp 8235 89
all 8236
imp 8237 89
imp 337 8238
imp 369 8239
all 8240
= 5 7371
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 7370 8246
imp 8247 89
= 683 6844
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 6842 8253
imp 8254 89
= 112 6844
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 6842 8260
imp 8261 89
imp 8255 8262
imp 676 8263
all 8264
all 8265
imp 8266 89
imp 8248 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 2800 8272
imp 8241 8273
imp 2838 8274
all 8275
= 280 685
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 682 8281
imp 8282 89
imp 8283 699
imp 676 8284
all 8285
all 8286
imp 8287 89
imp 672 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 337 8293
imp 665 8294
imp 658 8295
all 8296
all 8297
spec 715 5 1736
spec 8298 112 8299
spec 8276 17 8300
spec 8234 1 8301
mp 529 8302 1736
imp 2901 8189
imp 369 8304
spec 8305 1 1736
mp 369 8306 1736
= 128 260
imp 8308 89
all 8309
imp 8310 89
= 25 389
imp 8312 89
all 8313
imp 8314 89
imp 2600 108
imp 8315 8316
spec 125 1 1736
spec 124 112 8318
spec 8317 389 8319
mp 533 8320 1736
mp 8311 8321 1736
mp 2800 8307 8322
intro 8323
intro 8324
gen 8325
mp 540 8303 8326
= 2839 127
imp 8328 89
all 8329
imp 8330 89
imp 5955 108
imp 6991 8332
spec 124 260 8318
spec 8333 112 8334
* 306 683
s 8336
= 7 8337
imp 8338 89
all 8339
imp 8340 89
* 1 8337
+ 8342 5
= 280 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8341 8348
imp 8349 89
imp 8350 2983
= 8 862
imp 8352 89
all 8353
imp 8354 89
imp 871 8355
all 8356
= 8 1286
imp 8358 89
all 8359
imp 8360 89
imp 7359 8361
all 8362
all 8363
spec 720 260 1736
spec 8364 389 8365
spec 8357 17 8366
spec 8351 1 8367
mp 6785 8368 1736
mp 2901 8335 8369
mp 8331 8370 1736
mp 533 8327 8371
imp 6874 8221
imp 4174 8373
all 8374
all 8375
imp 8376 89
all 8377
imp 8378 89
spec 8377 1 1736
= 5 389
imp 8381 89
= 305 683
imp 8383 89
all 8384
imp 8385 89
= 260 7472
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 7471 8391
imp 8392 89
= 127 7472
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 7471 8398
imp 8399 89
imp 8393 8400
imp 8386 8401
= 389 6844
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 6842 8407
imp 8408 89
imp 8255 8409
imp 1202 8410
all 8411
spec 8412 5 1736
spec 8402 1 8413
mp 264 8414 1736
* 304 1286
s 8416
= 7 8417
imp 8418 89
all 8419
imp 8420 89
* 1 8417
+ 8422 5
= 1982 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
imp 8430 8393
imp 8386 8431
imp 6898 8255
imp 1202 8433
all 8434
spec 8435 5 1736
spec 8432 1 8436
mp 264 8437 1736
mp 6851 8438 1736
mp 7923 8415 8439
intro 8440
= 25 260
imp 8442 89
all 8443
imp 8444 89
spec 6994 389 6995
spec 7001 389 7002
mp 931 8447 1736
mp 8445 8446 8448
mp 8382 8449 1736
mp 264 8441 8450
mp 7806 1736 8451
intro 8452
* 6 280
s 8454
= 169 8455
imp 8456 89
all 8457
imp 8458 89
* 1 8455
+ 8460 17
= 127 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8459 8466
imp 8467 89
subst 4241 5 389 1736 4249
* 927 862
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 1286 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
* 2564 280
s 8485
= 7 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 5
= 127 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
= 722 8471
imp 8500 89
all 8501
imp 8502 89
+ 8476 127
= 1286 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
* 2564 1286
s 8512
= 1334 8513
imp 8514 89
all 8515
imp 8516 89
* 1 8513
+ 8518 389
= 1982 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8517 8524
imp 8525 89
= 7 8513
imp 8527 89
all 8528
imp 8529 89
+ 8518 5
= 1982 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
imp 8538 5637
imp 8526 8539
* 2984 1982
s 8541
= 169 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 17
= 2851 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
= 7 8542
imp 8556 89
all 8557
imp 8558 89
+ 8547 5
= 2851 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8559 8565
imp 8566 89
imp 8567 104
imp 8555 8568
all 8569
* 304 2851
s 8571
= 169 8572
imp 8573 89
all 8574
imp 8575 89
* 1 8572
+ 8577 17
= 2949 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8576 8583
imp 8584 89
= 7 8572
imp 8586 89
all 8587
imp 8588 89
+ 8577 5
= 2949 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 104
imp 8585 8598
all 8599
all 8600
= 3042 627
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 625 8606
imp 8607 89
= 3042 776
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 775 8613
imp 8614 89
imp 8615 104
imp 8608 8616
all 8617
all 8618
all 8619
spec 789 862 1736
spec 8620 280 8621
spec 8601 389 8622
spec 8570 112 8623
spec 8540 1 8624
mp 8511 8625 1736
mp 8484 8626 1736
subst 8499 112 1 8627 1736
intro 8628
* 6 1286
s 8630
= 169 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 17
= 1982 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
= 1 260
refl 389
law 8646
subst 8645 389 5 8469 8647
subst 8644 5 389 8648 1736
mp 8484 8629 8649
subst 8468 389 5 8469 8650
mp 7806 1736 8651
intro 8652
mp 8382 8453 8653
intro 8654
dne 8655
intro 8656
intro 8657
gen 8658
gen 8659
mp 8158 8380 8660
intro 8661
intro 8662
mp 8180 1736 1736
intro 8664
intro 8665
mp 8182 1736 8666
intro 8667
dne 8668
mp 8180 8663 8669
intro 8670
mp 8176 1736 1736
intro 8672
intro 8673
mp 8182 1736 8674
intro 8675
dne 8676
mp 8176 8671 8677
intro 8678
mp 8183 8679 1736
mp 8379 1736 8680
intro 8681
gen 8682
mp 8185 8372 8683
intro 8684
dne 8685
mp 8161 1736 8686
intro 8687
gen 8688
mp 8137 8154 8689
intro 8690
dne 8691
mp 8135 1736 8692
intro 8693
gen 8694
mp 8049 2639 8695
intro 8696
dne 8697
intro 8698
= 25 168
imp 8700 89
all 8701
imp 8702 89
imp 186 108
imp 8703 8704
spec 124 193 8318
spec 8705 17 8706
spec 102 1 1736
mp 102 8707 8708
mp 588 8709 1736
mp 337 8699 8710
intro 8711
intro 8712
gen 8713
mp 8073 8124 8714
mp 8052 8060 8715
intro 8716
intro 8717
intro 8718
gen 8719
gen 8720
gen 8721
gen 8722
mp 823 8039 8723
intro 8724
+ 635 5
= 8726 389
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 775 8731
imp 8732 89
+ 635 17
= 8734 389
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 625 8739
imp 8740 89
= 305 8163
imp 8742 89
all 8743
imp 8744 89
* 8163 1
+ 8746 112
= 8747 260
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8745 8752
imp 8753 89
= 7 8163
imp 8755 89
all 8756
imp 8757 89
+ 8746 5
= 8759 260
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
imp 8766 2665
imp 8754 8767
* 8194 1
+ 8769 17
= 8770 683
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8198 8775
imp 8776 89
= 7 8194
imp 8778 89
all 8779
imp 8780 89
+ 8769 5
= 8782 683
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 104
imp 8777 8790
all 8791
= 746 280
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 745 8797
imp 8798 89
= 474 280
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 472 8804
imp 8805 89
imp 8806 104
imp 8799 8807
all 8808
all 8809
spec 765 127 1736
spec 8810 265 8811
spec 8792 5 8812
spec 8768 1 8813
+ 8168 5
= 260 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8758 8820
imp 8821 89
imp 8822 8766
* 678 1
+ 8824 5
= 8825 683
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 682 8830
imp 8831 89
imp 692 8832
all 8833
= 280 272
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 270 8839
imp 8840 89
= 488 280
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 270 8846
imp 8847 89
imp 8841 8848
all 8849
all 8850
spec 770 127 1736
spec 8851 112 8852
spec 8834 17 8853
spec 8823 5 8854
mp 634 8855 1736
mp 8741 8814 8856
spec 8823 1 8854
mp 783 8858 1736
mp 8733 8857 8859
intro 8860
intro 8861
gen 8862
gen 8863
gen 8864
gen 8865
gen 8866
mp 790 8725 8867
intro 8868
mp 270 1736 1736
intro 8870
intro 8871
mp 278 1736 8872
intro 8873
dne 8874
mp 270 1736 8875
mp 276 1736 1736
intro 8877
intro 8878
mp 278 1736 8879
intro 8880
dne 8881
spec 8736 1 1736
* 593 5
+ 8884 17
= 8885 1
= 1 389
refl 127
law 8888
subst 8887 127 272 1736 8889
= 8885 42
= 635 626
spec 66 266 1736
spec 8892 1 8893
refl 488
law 8895
subst 8891 487 271 8894 8896
subst 8886 272 127 8890 8897
mp 489 8883 8898
intro 8899
mp 8738 1736 8900
intro 8901
gen 8902
mp 275 8882 8903
intro 8904
dne 8905
mp 492 8876 8906
intro 8907
intro 8908
gen 8909
gen 8910
gen 8911
gen 8912
mp 771 8869 8913
intro 8914
imp 732 89
all 8916
+ 307 17
= 728 8918
= 2499 5152
= 127 112
imp 8920 8921
= 5131 13
= 389 5
imp 8923 8924
all 8925
spec 46 112 1736
spec 8926 17 8927
spec 8922 307 8928
+ 5764 127
= 8930 1
= 260 1
* 723 1
+ 8933 112
+ 5764 112
= 8934 8935
= 305 723
imp 8937 89
all 8938
imp 8939 89
= 722 927
imp 8941 89
all 8942
imp 8943 89
+ 1053 112
= 8945 260
+ 8933 127
= 8947 260
imp 8948 204
imp 8946 8949
imp 8944 8950
= 1334 2564
imp 8952 89
all 8953
imp 8954 89
+ 1206 127
= 8956 683
* 927 1
+ 8958 389
= 8959 683
imp 8960 204
imp 8957 8961
imp 8955 8962
all 8963
= 2550 2984
imp 8965 89
all 8966
imp 8967 89
+ 2871 389
= 8969 280
* 2564 1
+ 8971 17
= 8972 280
imp 8973 204
imp 8970 8974
imp 8968 8975
all 8976
all 8977
= 722 3640
imp 8979 89
all 8980
imp 8981 89
+ 3223 112
= 8983 862
* 2984 1
+ 8985 17
= 8986 862
imp 8987 204
imp 8984 8988
imp 8982 8989
all 8990
all 8991
all 8992
= 728 1286
= 731 1286
imp 8995 204
imp 8994 8996
imp 727 8997
all 8998
all 8999
all 9000
all 9001
spec 740 389 1736
spec 9002 127 9003
spec 8993 17 9004
spec 8978 112 9005
spec 8964 1 9006
spec 8951 5 9007
mp 8940 9008 1736
mp 732 9009 1736
mp 729 9010 1736
mp 108 2669 9011
= 1334 927
imp 9013 89
all 9014
imp 9015 89
= 8930 260
= 8934 260
imp 9018 337
imp 9017 9019
imp 9016 9020
= 2550 2564
imp 9022 89
all 9023
imp 9024 89
+ 1206 389
= 9026 683
+ 8958 127
= 9028 683
imp 9029 204
imp 9027 9030
imp 9025 9031
all 9032
= 2565 2984
imp 9034 89
all 9035
imp 9036 89
+ 2871 260
= 9038 280
imp 9039 8974
imp 9037 9040
all 9041
all 9042
spec 8993 112 9004
spec 9043 17 9044
spec 9033 5 9045
spec 9021 1 9046
mp 727 9047 1736
mp 729 9048 1736
mp 732 9049 1736
mp 204 9012 9050
subst 4241 5 1 9051 4249
subst 3342 1 5 9052 3412
refl 8918
law 9054
subst 8936 5 1 9053 9055
= 1 8945
refl 731
law 9058
subst 9057 731 389 1736 9059
subst 8932 731 8918 9056 9060
subst 8931 389 8918 9061 1736
mp 8919 8929 9062
mp 5636 1736 9063
intro 9064
gen 9065
mp 8917 1736 9066
intro 9067
dne 9068
mp 37 1736 9069
intro 9070
gen 9071
mp 749 1736 9072
intro 9073
dne 9074
intro 9075
mp 757 1736 1736
intro 9077
intro 9078
mp 759 1736 9079
intro 9080
dne 9081
mp 757 9076 9082
intro 9083
mp 472 1736 1736
intro 9085
intro 9086
mp 759 1736 9087
intro 9088
dne 9089
mp 472 9084 9090
intro 9091
mp 760 9092 1736
intro 9093
mp 750 1736 1736
intro 9095
intro 9096
mp 752 1736 9097
intro 9098
dne 9099
mp 750 9094 9100
intro 9101
mp 745 1736 1736
intro 9103
intro 9104
mp 752 1736 9105
intro 9106
dne 9107
mp 745 9102 9108
intro 9109
mp 753 9110 1736
intro 9111
intro 9112
gen 9113
gen 9114
gen 9115
gen 9116
mp 766 8915 9117
intro 9118
s 8930
+ 9120 1
= 9121 8930
imp 9122 89
all 9123
imp 9124 89
spec 181 728 1736
+ 8945 1
= 9127 8930
imp 9128 89
all 9129
imp 9130 89
= 9121 8945
imp 9132 89
all 9133
imp 9134 89
+ 6118 389
s 9136
+ 9137 1
+ 2555 127
= 9138 9139
imp 9140 89
all 9141
imp 9142 89
+ 9139 1
= 9144 5
imp 9145 89
all 9146
imp 9147 89
= 9138 5
imp 9149 89
all 9150
imp 9151 89
imp 9148 9152
imp 9143 9153
* 2564 127
+ 9155 260
s 9156
+ 9157 1
= 9158 17
imp 9159 89
all 9160
imp 9161 89
= 9158 5
imp 9163 89
all 9164
imp 9165 89
imp 108 9166
imp 9162 9167
all 9168
s 728
spec 125 9170 1736
spec 9169 731 9171
spec 9154 728 9172
+ 5764 723
+ 9174 1
= 9175 8945
imp 9176 89
all 9177
imp 9178 89
= 9121 9174
imp 9180 89
all 9181
imp 9182 89
+ 6118 927
= 9138 9184
imp 9185 89
all 9186
imp 9187 89
+ 9184 1
= 9189 5
imp 9190 89
all 9191
imp 9192 89
imp 9193 9152
imp 9188 9194
+ 307 306
spec 9169 9196 9171
spec 9195 731 9197
+ 5764 306
+ 9199 1
= 9200 9174
imp 9201 89
all 9202
imp 9203 89
= 9121 9199
imp 9205 89
all 9206
imp 9207 89
+ 6118 723
= 9138 9209
imp 9210 89
all 9211
imp 9212 89
+ 9209 1
= 9214 5
imp 9215 89
all 9216
imp 9217 89
imp 9218 9152
imp 9213 9219
+ 307 304
spec 9169 9221 9171
spec 9220 9196 9222
= 9170 9221
= 9120 1
imp 9225 9152
spec 110 9170 1736
spec 9226 9221 9227
= 1 9199
addS 307 112
law 9230
refl 9221
law 9232
subst 9229 9221 9170 9231 9233
mp 9224 9228 9234
mp 9208 9223 9235
+ 5764 1
= 9237 5764
imp 9238 89
all 9239
imp 9240 89
+ 6118 1
= 9242 6118
imp 9243 89
all 9244
imp 9245 89
+ 6118 5
= 9214 9247
imp 9248 89
all 9249
imp 9250 89
imp 2749 9251
imp 9246 9252
+ 9155 1
= 9254 9155
imp 9255 89
all 9256
imp 9257 89
+ 9155 17
+ 9259 1
+ 9155 5
= 9260 9261
imp 9262 89
all 9263
imp 9264 89
imp 108 9265
imp 9258 9266
all 9267
+ 7172 1
= 9269 112
imp 9270 89
all 9271
imp 9272 89
+ 7172 17
+ 9274 1
= 9275 135
imp 9276 89
all 9277
imp 9278 89
imp 108 9279
imp 9273 9280
all 9281
all 9282
spec 144 307 1736
spec 9283 307 9284
spec 9268 304 9285
spec 9253 306 9286
spec 92 307 1736
mp 9241 9287 9288
mp 727 9289 1736
mp 9204 9236 9290
mp 9183 9198 9291
+ 1053 1
= 9293 8945
imp 9294 89
all 9295
imp 9296 89
= 9175 1053
imp 9298 89
all 9299
imp 9300 89
= 9189 2555
imp 9302 89
all 9303
imp 9304 89
= 2556 5
imp 9306 89
all 9307
imp 9308 89
imp 9309 9193
imp 9305 9310
+ 9155 2564
+ 9312 1
= 9313 17
imp 9314 89
all 9315
imp 9316 89
= 9313 5
imp 9318 89
all 9319
imp 9320 89
imp 108 9321
imp 9317 9322
all 9323
spec 125 9196 1736
spec 9324 730 9325
spec 9311 731 9326
* 723 168
+ 9328 1
= 9329 1053
imp 9330 89
all 9331
imp 9332 89
= 9175 9328
imp 9334 89
all 9335
imp 9336 89
* 927 304
= 9189 9338
imp 9339 89
all 9340
imp 9341 89
+ 9338 1
= 9343 5
imp 9344 89
all 9345
imp 9346 89
imp 9347 9193
imp 9342 9348
* 306 6
spec 9324 9350 9325
spec 9349 730 9351
= 9196 9350
= 9174 1
imp 9354 9193
spec 110 9196 1736
spec 9355 9350 9356
= 1 9328
mulS 306 5
law 9359
refl 9350
law 9361
subst 9358 9350 9196 9360 9362
mp 9353 9357 9363
mp 9337 9352 9364
= 9343 1206
imp 9366 89
all 9367
imp 9368 89
imp 2099 9369
imp 6117 9370
= 2565 2564
imp 9372 89
all 9373
imp 9374 89
= 2571 2871
imp 9376 89
all 9377
imp 9378 89
imp 108 9379
imp 9375 9380
all 9381
= 2985 112
imp 9383 89
all 9384
imp 9385 89
* 2984 17
+ 9387 1
= 9388 148
imp 9389 89
all 9390
imp 9391 89
imp 108 9392
imp 9386 9393
all 9394
all 9395
spec 157 306 1736
spec 9396 306 9397
spec 9382 6 9398
spec 9371 1 9399
mp 6113 9400 6151
mp 186 9401 1736
mp 9333 9365 9402
mp 9301 9327 9403
= 731 731
spec 9295 17 1736
mp 9405 9406 9059
intro 9407
mp 9297 9404 9408
mp 9179 9292 9409
mp 9135 9173 9410
= 731 728
= 8945 1
imp 9413 9148
spec 110 731 1736
spec 9414 728 9415
= 1 8930
refl 728
law 9418
subst 9417 728 389 1736 9419
subst 9413 389 728 9420 1736
mp 9412 9416 9421
mp 9131 9411 9422
mp 9125 9126 9423
intro 9424
imp 204 89
spec 221 1 1736
spec 220 5 9427
mp 9426 9428 1736
mp 186 9425 9429
intro 9430
dne 9431
intro 9432
intro 9433
intro 9434
gen 9435
gen 9436
gen 9437
gen 9438
gen 9439
gen 9440
mp 741 9119 9441
intro 9442
+ 5 271
= 9444 127
spec 8313 271 1736
* 5 593
+ 17 9447
= 9448 1
= 25 42
spec 15 5 1736
spec 9450 271 9451
subst 9449 272 127 8890 9452
mp 9445 9446 9453
intro 9454
mp 8315 1736 9455
intro 9456
gen 9457
mp 275 8882 9458
intro 9459
dne 9460
intro 9461
gen 9462
gen 9463
gen 9464
gen 9465
mp 721 9443 9466
intro 9467
= 7 127
imp 9469 89
all 9470
imp 9471 89
* 6 389
s 9473
* 9474 1
* 8163 17
s 9476
= 9475 9477
imp 9478 89
all 9479
imp 9480 89
imp 9472 9481
all 9482
imp 9483 89
all 9484
imp 204 537
imp 369 9486
all 9487
* 6 260
s 9489
* 9490 1
* 6772 17
s 9492
= 9491 9493
imp 9494 89
all 9495
imp 9496 89
imp 588 9497
all 9498
imp 9499 89
all 9500
imp 9501 89
imp 9488 9502
imp 529 9503
spec 607 17 1736
spec 9504 5 9505
mp 658 9506 1736
mp 665 9507 1736
+ 8168 112
= 5 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 8745 9514
imp 9515 89
imp 838 7806
imp 264 9517
all 9518
all 9519
imp 9520 89
imp 9516 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
s 8884
* 592 389
+ 9528 17
* 9527 9529
+ 389 9530
= 9531 627
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 625 9536
imp 9537 89
* 8194 112
s 9539
* 8193 683
+ 9541 127
* 9540 9542
+ 683 9543
= 9544 685
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 682 9549
imp 9550 89
imp 692 9551
imp 676 9552
all 9553
all 9554
imp 9555 89
imp 9538 9556
imp 9557 89
s 487
* 265 127
+ 9560 5
* 9559 9561
+ 127 9562
spec 9524 9563 1736
= 25 592
imp 9565 89
all 9566
imp 9567 89
imp 121 7000
spec 175 5 1736
spec 9569 265 9570
= 128 592
imp 9572 89
all 9573
imp 9574 89
= 25 127
imp 9576 89
all 9577
imp 9578 89
= 113 389
imp 9580 89
all 9581
imp 9582 89
imp 2600 121
imp 9583 9584
= 128 17
imp 9586 89
all 9587
imp 9588 89
imp 108 794
imp 9589 9590
all 9591
spec 125 5 1736
spec 9592 112 9593
spec 9585 265 9594
mp 9579 9595 1736
+ 6670 1
= 9597 592
imp 9598 89
all 9599
imp 9600 89
= 128 6670
imp 9602 89
all 9603
imp 9604 89
* 51 389
= 1277 9606
imp 9607 89
all 9608
imp 9609 89
+ 9606 1
= 9611 5
imp 9612 89
all 9613
imp 9614 89
imp 9615 2600
imp 9610 9616
= 1976 17
imp 9618 89
all 9619
imp 9620 89
imp 108 7600
imp 9621 9622
all 9623
spec 125 112 1736
spec 9624 2166 9625
spec 9617 265 9626
= 112 2166
imp 5637 2600
spec 110 112 1736
spec 9629 2166 9630
= 1 6670
spec 56 112 1736
refl 2166
law 9634
subst 9632 2166 112 9633 9635
mp 9628 9631 9636
mp 9605 9627 9637
= 128 127
imp 9639 89
all 9640
imp 9641 89
= 233 304
imp 9643 89
all 9644
imp 9645 89
= 233 306
imp 9647 89
all 9648
imp 9649 89
= 9611 307
imp 9651 89
all 9652
imp 9653 89
imp 2600 9654
imp 9650 9655
= 233 723
imp 9657 89
all 9658
imp 9659 89
+ 2082 1
= 9661 1053
imp 9662 89
all 9663
imp 9664 89
imp 108 9665
imp 9660 9666
all 9667
= 9661 148
imp 9669 89
all 9670
imp 9671 89
imp 108 9672
imp 658 9673
all 9674
all 9675
spec 157 51 1736
spec 9676 168 9677
spec 9668 112 9678
spec 9656 112 9679
spec 425 17 1736
mp 9646 9680 9681
spec 92 112 1736
mp 9642 9682 9683
mp 9601 9638 9684
mp 9575 9596 9685
mp 9568 9571 9686
mp 625 1736 9687
* 1 9561
+ 9689 127
* 9690 266
+ 9691 5
= 9563 9692
spec 9533 9690 1736
s 635
* 9695 9529
+ 389 9696
* 1 9529
+ 9698 389
* 9699 593
+ 9700 17
= 9697 9701
s 8746
* 8162 260
+ 9704 5
* 9703 9705
+ 260 9706
* 1 9705
+ 9708 260
* 9709 8163
+ 9710 5
= 9707 9711
all 9712
s 8769
* 8193 17
+ 9715 5
* 9714 9716
+ 17 9717
* 1 9716
+ 9719 17
* 9720 8194
+ 9721 5
= 9718 9722
all 9723
all 9724
spec 620 265 1736
spec 9725 127 9726
spec 9713 5 9727
spec 9702 1 9728
mp 9693 9694 9729
intro 9730
mp 9535 9688 9731
intro 9732
mp 9538 1736 9733
= 8824 9543
imp 9735 89
all 9736
imp 9737 89
* 7334 1
= 9739 5
imp 9740 89
all 9741
imp 9742 89
+ 280 5
= 9744 7371
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 7370 9749
imp 9750 89
imp 9743 9751
imp 7378 9752
+ 9704 112
* 9477 9754
= 169 7380
imp 9756 89
all 9757
imp 9758 89
+ 7385 17
= 862 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
* 7380 1
= 9768 5
imp 9769 89
all 9770
imp 9771 89
+ 862 5
= 9773 9760
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9759 9778
imp 9779 89
imp 9772 9780
imp 9767 9781
all 9782
= 169 7931
imp 9784 89
all 9785
imp 9786 89
+ 7936 17
= 1286 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
* 7931 1
= 9796 5
imp 9797 89
all 9798
imp 9799 89
+ 1286 5
= 9801 9788
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9787 9806
imp 9807 89
imp 9800 9808
imp 9795 9809
all 9810
all 9811
= 1982 627
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 625 9817
imp 9818 89
+ 1982 5
= 9820 627
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 625 9825
imp 9826 89
imp 639 9827
imp 9819 9828
all 9829
all 9830
all 9831
spec 653 260 1736
spec 9832 389 9833
spec 9812 5 9834
spec 9783 1 9835
spec 9753 9755 9836
mp 692 9837 1736
= 8824 9540
imp 9839 89
all 9840
imp 9841 89
* 927 683
s 9843
* 9844 127
s 9845
= 9739 9846
imp 9847 89
all 9848
imp 9849 89
* 9846 5
= 9739 9851
imp 9852 89
all 9853
imp 9854 89
imp 9850 9855
= 9768 17
imp 9857 89
all 9858
imp 9859 89
= 9768 69
imp 9861 89
all 9862
imp 9863 89
imp 9860 9864
all 9865
spec 446 9474 1736
spec 9866 9477 9867
spec 9856 9754 9868
= 7 260
imp 9870 89
all 9871
imp 9872 89
* 6 683
s 9874
* 9875 1
= 9876 9846
imp 9877 89
all 9878
imp 9879 89
imp 9873 9880
spec 9881 5 1736
mp 676 9882 1736
mp 9842 9869 9883
mp 9738 9838 9884
intro 9885
intro 9886
gen 9887
gen 9888
mp 9555 9734 9889
intro 9890
mp 9558 9564 9891
intro 9892
mp 9526 1736 9893
intro 9894
gen 9895
mp 9485 9508 9896
intro 9897
dne 9898
intro 9899
intro 9900
intro 9901
gen 9902
gen 9903
gen 9904
gen 9905
mp 716 9468 9906
intro 9907
mp 625 1736 1736
intro 9909
intro 9910
mp 633 1736 9911
intro 9912
dne 9913
mp 625 1736 9914
mp 631 1736 1736
intro 9916
intro 9917
mp 633 1736 9918
intro 9919
dne 9920
+ 260 17
= 9922 9509
imp 9923 89
all 9924
imp 9925 89
= 8746 17
imp 9927 89
all 9928
+ 683 112
+ 8199 127
= 9930 9931
imp 9932 89
all 9933
imp 9934 89
* 8 8163
+ 9936 112
= 9922 9937
spec 9933 8 1736
* 18 8194
+ 9940 127
= 5152 9941
* 5 8163
+ 9943 112
= 1 683
refl 260
law 9946
subst 9945 260 9944 1736 9947
* 17 8194
+ 9949 127
+ 9950 1
= 9951 9941
* 8194 5
= 1 9953
refl 8746
law 9955
subst 9954 8746 17 1736 9956
subst 5640 17 8746 9957 5648
+ 9950 9953
= 9959 1
* 127 389
* 1 9961
* 5 9961
+ 390 112
+ 9963 9964
+ 5 9965
+ 3586 9966
+ 9962 9967
+ 1 9968
= 1 9941
= 9941 1
+ 9963 390
+ 5 9972
+ 3586 9973
+ 9962 9974
+ 1 9975
+ 9976 112
* 389 260
* 5 9978
* 17 9978
+ 9980 5638
+ 17 9981
+ 975 9982
+ 9979 9983
+ 5 9984
+ 9985 127
= 9986 1
+ 9975 112
+ 1 9988
+ 9984 127
+ 5 9990
= 9991 8
= 9990 1
+ 9974 112
+ 9962 9994
+ 9983 127
+ 9979 9996
+ 9979 1
= 9997 9998
= 9996 1
+ 9973 112
+ 3586 10001
+ 9982 127
+ 975 10003
= 10004 3562
= 10003 1
+ 9972 112
+ 5 10007
+ 9981 127
+ 17 10009
= 10010 25
+ 9981 1
+ 5638 1
+ 9980 10013
= 10012 10014
* 260 683
* 112 10016
+ 10017 5
+ 10018 1
+ 10017 8
= 10019 10020
all 10021
spec 23 9963 1736
spec 10022 390 10023
spec 10015 112 10024
refl 10008
law 10026
subst 10011 10007 9965 10025 10027
+ 9982 1
+ 17 10012
= 10029 10030
+ 112 8
= 159 10032
all 10033
spec 23 5 1736
spec 10034 9972 10035
spec 10031 112 10036
subst 10006 10008 9966 10028 10037
refl 10002
law 10039
subst 10005 10001 9966 10038 10040
+ 9983 1
+ 975 10029
= 10042 10043
+ 3567 5
+ 10045 1
+ 3567 8
= 10046 10047
all 10048
spec 23 3586 1736
spec 10049 9973 10050
spec 10044 112 10051
subst 10000 10002 9967 10041 10052
refl 9995
law 10054
subst 9999 9994 9967 10053 10055
+ 9984 1
+ 9979 10042
= 10057 10058
* 17 10016
+ 10060 5
+ 10061 1
+ 10060 8
= 10062 10063
all 10064
spec 23 9962 1736
spec 10065 9974 10066
spec 10059 112 10067
subst 9993 9995 9968 10056 10068
refl 9989
law 10070
subst 9992 9988 9968 10069 10071
+ 9985 1
+ 5 10057
= 10073 10074
spec 23 1 1736
spec 22 9975 10076
spec 10075 112 10077
subst 9987 9989 9969 10072 10078
= 9941 2499
= 9940 1
+ 9961 389
+ 51 10082
* 13 10083
+ 5 17
+ 9978 260
+ 51 10086
* 10085 10087
= 10088 1
+ 9962 3586
+ 1 10090
+ 10091 9973
+ 9979 975
+ 5 10093
+ 10094 9982
= 10095 1
+ 10090 9973
+ 1 10097
+ 10093 9982
+ 5 10099
= 10100 8
+ 10093 1
+ 9979 3562
= 10102 10103
spec 10065 3586 10066
spec 10104 9973 10105
refl 10098
law 10107
subst 10101 10097 9975 10106 10108
+ 10094 1
+ 5 10102
= 10110 10111
spec 22 10090 10076
spec 10112 9973 10113
subst 10096 10098 9976 10109 10114
* 1 10083
* 5 10083
+ 10116 10117
* 5 10087
* 17 10087
+ 10119 10120
= 10121 1
+ 10091 10117
+ 10094 10120
= 10124 10110
= 10120 1
* 5 51
* 5 10082
+ 10127 10128
* 17 51
* 17 10086
+ 10130 10131
= 10132 1
+ 5 10128
+ 17 10131
= 10135 25
+ 9978 1
* 17 10137
+ 9980 70
= 10138 10139
* 112 8
+ 148 435
= 10141 10142
all 10143
spec 74 5 1736
spec 10144 9961 10145
spec 10140 389 10146
refl 10134
law 10148
subst 10136 10128 9972 10147 10149
+ 1 10131
= 10132 10151
refl 10129
law 10153
subst 10152 10127 5 4873 10154
subst 10133 10134 9973 10150 10155
* 17 233
+ 10130 70
= 10157 10158
spec 10144 51 10145
spec 10159 10082 10160
subst 10126 10129 9973 10156 10161
refl 10123
law 10163
subst 10125 10117 9973 10162 10164
+ 1 10120
= 10121 10166
= 10119 1
* 1 10082
+ 52 10169
* 5 10086
+ 10127 10171
= 10172 1
+ 1 10169
+ 5 10171
= 10175 8
* 5 10137
+ 9979 59
= 10177 10178
spec 74 1 1736
spec 73 9961 10180
spec 10179 389 10181
refl 10174
law 10183
subst 10176 10169 10090 10182 10184
+ 1 10171
= 10172 10186
spec 53 1 1736
refl 10170
law 10189
subst 10187 52 1 10188 10190
subst 10173 10174 10091 10185 10191
* 5 233
+ 10127 59
= 10193 10194
spec 73 51 10180
spec 10195 10082 10196
subst 10168 10170 10091 10192 10197
refl 10118
law 10199
subst 10167 10116 10091 10198 10200
subst 10122 10123 10092 10165 10201
* 10085 1
+ 59 70
= 10203 10204
spec 80 1 1736
spec 79 5 10206
spec 10205 10083 10207
subst 10089 10118 10092 10202 10208
subst 10089 10092 9976 10115 10209
* 13 8163
* 10085 8194
= 10212 10203
= 8194 1
+ 10082 51
+ 10086 51
= 10216 1
+ 51 389
+ 9961 10218
+ 9978 233
+ 51 10137
= 10220 10221
+ 10016 8
+ 10016 1
+ 5 10224
= 10223 10225
all 10226
spec 34 9961 1736
spec 10227 51 10228
spec 10222 389 10229
+ 9961 5191
+ 260 51
+ 9978 10232
= 10233 10137
+ 1 260
= 1976 10235
spec 15 389 1736
spec 10236 51 10237
refl 10231
law 10239
subst 10234 5191 10218 10238 10240
+ 10086 1
+ 9978 1976
= 10242 10243
+ 10016 5
+ 10245 1
= 10246 10223
all 10247
spec 23 9961 1736
spec 10248 389 10249
spec 10244 51 10250
subst 10217 10231 10219 10241 10251
subst 10217 10219 10083 10230 10252
s 10082
= 1 10216
+ 10082 0
s 10256
+ 10086 0
s 10258
= 10259 193
add0 10082
law 10261
refl 10257
law 10263
subst 10260 10256 10082 10262 10264
addS 10082 0
law 10266
subst 10217 10257 10254 10265 10267
refl 10215
law 10269
subst 10255 10215 10254 10268 10270
= 8194 193
= 8193 1
* 2465 389
* 10218 260
= 10275 1
+ 389 9961
spec 10236 9961 10237
+ 9606 9961
* 51 260
+ 10280 9978
+ 1 9978
= 10281 10282
spec 56 389 1736
refl 10279
law 10285
subst 10283 9606 389 10284 10286
* 10218 1
+ 55 4291
= 10288 10289
spec 2491 127 2492
spec 10290 389 10291
subst 10276 10279 10277 10287 10292
subst 10276 10277 10082 10278 10293
= 8193 4931
= 723 1
= 1 5191
= 5191 1
= 4784 193
add0 127
law 10300
refl 2509
law 10302
subst 10299 2508 127 10301 10303
addS 127 0
law 10305
subst 10298 2509 306 10304 10306
refl 2503
law 10308
subst 10297 2503 306 10307 10309
subst 10296 2503 2465 5194 10310
refl 8162
law 10312
subst 10295 306 2465 10311 10313
subst 10273 10274 10082 10294 10314
refl 8163
law 10316
subst 10272 8162 10082 10315 10317
subst 10214 10254 10215 10271 10318
subst 10214 10215 10083 10253 10319
refl 10211
law 10321
subst 10213 8163 10083 10320 10322
= 9940 8199
spec 9450 1 9451
refl 9936
law 10326
subst 10324 8 13 10325 10327
subst 10081 10211 10084 10323 10328
subst 10081 10084 9976 10210 10329
refl 9937
law 10331
subst 10080 9936 9976 10330 10332
subst 9971 9977 9969 10079 10333
subst 9970 9937 9969 10334 10332
+ 9966 10091
+ 5638 127
+ 9980 10337
+ 17 10338
+ 10339 10094
= 10340 1
+ 3586 9965
+ 9962 10342
+ 1 10343
+ 5 10344
+ 975 10338
+ 9979 10346
+ 5 10347
+ 17 10348
= 10349 1
+ 5 10343
+ 1 10351
+ 17 10347
+ 5 10353
= 10354 8
= 10353 1
+ 5 10342
+ 9962 10357
+ 17 10346
+ 9979 10359
= 10360 9998
+ 17 3562
+ 975 25
= 10362 10363
+ 5 113
= 10032 10365
all 10366
spec 34 5 1736
spec 10367 3586 10368
spec 10364 9965 10369
refl 10358
law 10371
subst 10361 10357 9967 10370 10372
+ 17 9998
+ 9979 25
= 10374 10375
spec 10367 9962 10368
spec 10376 10342 10377
subst 10356 10358 9968 10373 10378
refl 10352
law 10380
subst 10355 10351 9968 10379 10381
spec 10367 1 10368
spec 32 10343 10383
subst 10350 10352 9969 10382 10384
+ 9965 10091
+ 5 10386
+ 10338 10094
+ 17 10388
= 10389 25
= 10388 1
+ 3586 9964
+ 9962 10392
+ 1 10393
+ 9963 10394
+ 975 10337
+ 9979 10396
+ 5 10397
+ 9980 10398
= 10399 1
+ 9963 10393
+ 1 10401
+ 9980 10397
+ 5 10403
= 10404 8
= 10403 1
+ 9963 10392
+ 9962 10407
+ 9980 10396
+ 9979 10409
= 10410 9998
+ 9980 3562
+ 9980 1
+ 975 10413
= 10412 10414
+ 10017 1
+ 5 10416
= 10020 10417
all 10418
spec 34 9963 1736
spec 10419 3586 10420
spec 10415 9964 10421
refl 10408
law 10423
subst 10411 10407 10342 10422 10424
+ 9980 9998
+ 9979 10413
= 10426 10427
spec 10419 9962 10420
spec 10428 10392 10429
subst 10406 10408 10343 10425 10430
refl 10402
law 10432
subst 10405 10401 10343 10431 10433
+ 9980 8
+ 5 10413
= 10435 10436
spec 10419 1 10420
spec 10437 10393 10438
subst 10400 10402 10344 10434 10439
+ 9964 10091
+ 9963 10441
+ 10337 10094
+ 9980 10443
= 10444 10413
= 10443 1
+ 3586 112
+ 9962 10447
+ 1 10448
+ 390 10449
+ 975 127
+ 9979 10451
+ 5 10452
+ 5638 10453
= 10454 1
+ 390 10448
+ 1 10456
+ 5638 10452
+ 5 10458
= 10459 8
= 10458 1
+ 390 10447
+ 9962 10462
+ 5638 10451
+ 9979 10464
= 10465 9998
+ 5638 3562
+ 975 10013
= 10467 10468
+ 6392 8
+ 6392 1
+ 5 10471
= 10470 10472
all 10473
spec 34 390 1736
spec 10474 3586 10475
spec 10469 112 10476
refl 10463
law 10478
subst 10466 10462 10392 10477 10479
+ 5638 9998
+ 9979 10013
= 10481 10482
spec 10474 9962 10475
spec 10483 10447 10484
subst 10461 10463 10393 10480 10485
refl 10457
law 10487
subst 10460 10456 10393 10486 10488
+ 5638 8
+ 5 10013
= 10490 10491
spec 10474 1 10475
spec 10492 10448 10493
subst 10455 10457 10394 10489 10494
+ 112 10091
+ 390 10496
+ 127 10094
+ 5638 10498
= 10499 10013
= 10498 1
+ 112 10090
+ 1 10502
+ 127 10093
+ 5 10504
= 10505 8
= 10504 1
+ 112 3586
+ 9962 10508
+ 127 975
+ 9979 10510
= 10511 9998
spec 2500 3586 2501
refl 10509
law 10514
subst 10512 10508 10447 10513 10515
+ 127 9998
+ 9979 128
= 10517 10518
+ 389 8
+ 5 1277
= 10520 10521
all 10522
spec 34 112 1736
spec 10523 9962 10524
spec 10519 3586 10525
subst 10507 10509 10448 10516 10526
refl 10503
law 10528
subst 10506 10502 10448 10527 10529
spec 10523 1 10524
spec 5185 10090 10531
subst 10501 10503 10449 10530 10532
refl 10497
law 10534
subst 10500 10496 10449 10533 10535
+ 10337 1
+ 5638 128
= 10537 10538
+ 6392 5
+ 10540 1
= 10541 10470
all 10542
spec 23 390 1736
spec 10543 112 10544
spec 10539 10091 10545
subst 10446 10497 10450 10536 10546
subst 10446 10450 10394 10495 10547
refl 10442
law 10549
subst 10445 10441 10394 10548 10550
+ 10338 1
+ 9980 10537
= 10552 10553
spec 10022 9964 10023
spec 10554 10091 10555
subst 10391 10442 10395 10551 10556
subst 10391 10395 10344 10440 10557
refl 10387
law 10559
subst 10390 10386 10344 10558 10560
+ 10339 1
+ 17 10552
= 10562 10563
spec 10034 9965 10035
spec 10564 10091 10565
subst 10341 10387 10345 10561 10566
subst 10341 10345 9969 10385 10567
+ 9966 8746
+ 10339 9953
= 10570 10562
= 9953 1
* 10083 1
* 10087 5
= 10574 1
* 10082 1
+ 55 10576
* 10086 5
+ 245 10578
= 10579 1
+ 1 10576
+ 5 10578
= 10582 8
= 10578 1
* 9961 1
+ 10585 4291
* 9978 5
* 260 5
+ 10587 10588
= 10589 1
+ 9962 4291
+ 9979 10588
= 10592 9998
* 260 1
= 10594 4931
spec 66 389 1736
spec 10595 1 10596
refl 10591
law 10598
subst 10593 4291 3586 10597 10599
+ 1 10588
= 10589 10601
= 10587 1
* 127 3586
* 389 975
= 10605 1
* 2323 389
* 390 1
* 5 4291
= 10608 10609
spec 85 127 5058
spec 10610 389 10611
* 2322 389
* 2191 260
= 10614 4931
= 4291 3586
spec 66 127 1736
spec 10616 1 10617
refl 10613
law 10619
subst 10615 2322 2323 10618 10620
= 1 10614
* 10588 1
* 260 59
= 10623 10624
all 10625
spec 86 127 1736
spec 10626 1 10627
spec 5072 389 10628
subst 10622 10613 10604 10629 10620
subst 10606 10613 10607 10621 10630
subst 10606 10607 9962 10612 10631
* 127 4291
* 389 10588
= 10634 4291
refl 10633
law 10636
subst 10635 4291 3586 10597 10637
* 9978 1
* 389 10594
= 10639 10640
spec 10626 389 10627
spec 10641 1 10642
subst 10603 10633 10604 10638 10643
subst 10603 10604 9962 10632 10644
refl 10586
law 10646
subst 10602 10585 9962 10645 10647
subst 10590 10591 10090 10600 10648
* 10086 1
+ 10639 10594
= 10650 10651
* 10245 1
* 10016 1
+ 10654 59
= 10653 10655
all 10656
spec 80 9961 1736
spec 10657 389 10658
spec 10652 1 10659
subst 10584 10586 10090 10649 10660
refl 10581
law 10662
subst 10583 10576 10090 10661 10663
+ 1 10578
= 10579 10665
refl 10577
law 10667
subst 10666 55 1 1831 10668
subst 10580 10581 10091 10664 10669
* 10087 1
+ 55 10650
= 10671 10672
spec 2491 10082 2492
spec 10673 1 10674
subst 10575 10577 10091 10670 10675
= 9953 64
subst 10677 8163 10083 10320 9956
subst 10572 10573 10091 10676 10678
refl 10569
law 10680
subst 10571 8746 10091 10679 10681
+ 1 9953
= 9959 10683
= 9950 1
= 9950 2499
= 9949 1
= 9949 70
refl 9943
law 10689
subst 10688 8163 10083 10320 10690
subst 10687 10117 9973 10162 10691
refl 9944
law 10693
subst 10686 9943 9973 10692 10694
subst 10685 10001 9966 10038 10695
+ 9944 8746
refl 10697
law 10698
subst 10684 9944 9966 10696 10699
subst 9960 10569 10336 10682 10700
subst 9960 10336 9969 10568 10701
subst 9960 9969 9937 10335 10702
subst 9952 8746 17 9958 10703
subst 9942 9944 260 9948 10704
mp 9938 9939 10705
intro 10706
mp 9935 1736 10707
intro 10708
gen 10709
mp 9929 1736 10710
intro 10711
dne 10712
mp 9926 1736 10713
intro 10714
gen 10715
mp 630 9921 10716
intro 10717
dne 10718
mp 644 9915 10719
intro 10720
intro 10721
intro 10722
gen 10723
gen 10724
gen 10725
gen 10726
gen 10727
mp 654 9908 10728
intro 10729
+ 4780 17
* 308 10731
+ 112 10732
= 10733 1
* 1 1393
* 17 112
* 1 10736
* 112 112
* 17 10738
* 1 10739
+ 17 10736
+ 5 10741
+ 10740 10742
+ 10737 10743
+ 10735 10744
+ 64 10745
* 5 10731
+ 10747 112
* 10748 306
+ 10749 17
= 1 10750
= 10750 1
+ 10740 10741
+ 10737 10753
+ 10735 10754
+ 64 10755
+ 10756 5
* 5 17
* 5 2315
* 5 1832
* 127 127
* 112 10761
* 5 10762
+ 112 1832
+ 10763 10764
+ 10760 10765
+ 10759 10766
+ 10758 10767
+ 10768 17
= 10769 1
+ 10755 5
+ 64 10771
+ 10767 17
+ 10758 10773
+ 10758 1
= 10774 10775
= 10773 1
+ 10754 5
+ 10735 10778
+ 10766 17
+ 10759 10780
+ 10759 1
= 10781 10782
= 10780 1
+ 10753 5
+ 10737 10785
+ 10765 17
+ 10760 10787
+ 10760 1
= 10788 10789
= 10787 1
+ 10741 5
+ 10740 10792
+ 10764 17
+ 10763 10794
+ 10763 1
= 10795 10796
= 10794 1
+ 5 10736
+ 17 10799
+ 112 25
+ 17 113
= 10801 10802
spec 5186 5 5187
spec 10803 10736 10804
+ 10736 5
+ 17 10806
+ 1832 17
+ 112 10808
= 10809 113
+ 1832 1
+ 1 1832
= 10811 10812
spec 15 10736 1736
spec 10813 5 10814
refl 10807
law 10816
subst 10810 10806 10799 10815 10817
+ 10764 1
+ 112 10811
= 10819 10820
spec 5204 10736 5205
spec 10821 5 10822
subst 10798 10807 10800 10818 10823
subst 10798 10800 10742 10805 10824
refl 10793
law 10826
subst 10797 10792 10742 10825 10827
+ 10765 1
+ 10763 10819
= 10829 10830
* 389 389
* 127 10832
* 17 10833
+ 10834 5
+ 10835 1
+ 10834 8
= 10836 10837
all 10838
spec 23 10740 1736
spec 10839 10741 10840
spec 10831 5 10841
subst 10791 10793 10743 10828 10842
refl 10786
law 10844
subst 10790 10785 10743 10843 10845
+ 10766 1
+ 10760 10829
= 10847 10848
* 17 9961
+ 10850 5
+ 10851 1
+ 10850 8
= 10852 10853
all 10854
spec 23 10737 1736
spec 10855 10753 10856
spec 10849 5 10857
subst 10784 10786 10744 10846 10858
refl 10779
law 10860
subst 10783 10778 10744 10859 10861
+ 10767 1
+ 10759 10847
= 10863 10864
* 17 935
+ 10866 5
+ 10867 1
+ 10866 8
= 10868 10869
all 10870
spec 23 10735 1736
spec 10871 10754 10872
spec 10865 5 10873
subst 10777 10779 10745 10862 10874
refl 10772
law 10876
subst 10776 10771 10745 10875 10877
+ 10768 1
+ 10758 10863
= 10879 10880
+ 10806 1
+ 10736 8
= 10882 10883
all 10884
spec 23 64 1736
spec 10885 10755 10886
spec 10881 5 10887
subst 10770 10772 10746 10878 10888
= 10750 42
= 10749 1
+ 10737 17
+ 64 10892
* 10893 2463
+ 10760 112
+ 10758 10895
* 10896 2465
= 10897 1
+ 64 10735
+ 10899 10754
+ 10758 10759
+ 10901 1
+ 10758 10782
= 10902 10903
spec 10885 10735 10886
spec 10904 10754 10905
* 64 2463
* 10892 2463
+ 10907 10908
* 10758 2465
* 10895 2465
+ 10910 10911
= 10912 1
+ 10899 10908
+ 10901 10911
= 10915 10902
= 10911 1
+ 10737 10740
+ 10918 10741
+ 10760 10763
+ 10920 1
+ 10760 10796
= 10921 10922
spec 10855 10740 10856
spec 10923 10741 10924
* 10737 2463
* 17 2463
+ 10926 10927
* 10760 2465
* 112 2465
+ 10929 10930
= 10931 1
+ 10918 10927
+ 10920 10930
= 10934 10921
= 10930 1
+ 10130 10736
* 112 51
+ 10938 1832
= 10939 10812
spec 53 17 1736
refl 10937
law 10942
subst 10940 10130 17 10941 10943
* 112 233
+ 10938 435
= 10945 10946
* 127 8
+ 2183 2322
= 10948 10949
all 10950
spec 74 17 1736
spec 10951 51 10952
spec 10947 112 10953
subst 10936 10937 10741 10944 10954
refl 10933
law 10956
subst 10935 10927 10741 10955 10957
+ 1 10930
= 10931 10959
= 10929 1
* 10737 51
* 10737 112
+ 10962 10963
* 10760 51
* 10760 127
+ 10965 10966
= 10967 1
+ 10737 10963
+ 10760 10966
= 10970 10789
= 10966 1
* 10736 112
* 1 10973
* 1832 127
* 5 10975
= 10976 59
* 1832 1
* 112 2322
= 10978 10979
all 5069
spec 86 17 1736
spec 10981 112 10982
spec 10980 112 10983
refl 10974
law 10985
subst 10977 10973 10739 10984 10986
* 10760 1
* 5 10978
= 10988 10989
spec 85 10736 5058
spec 10990 112 10991
subst 10972 10974 10740 10987 10992
refl 10969
law 10994
subst 10971 10963 10740 10993 10995
+ 1 10966
= 10967 10997
spec 53 10737 1736
refl 10964
law 11000
subst 10998 10962 10737 10999 11001
subst 10968 10969 10918 10996 11002
* 10760 233
+ 10965 10988
= 11004 11005
* 10850 8
* 10850 5
* 10850 1
+ 11008 11009
= 11007 11010
all 11011
spec 74 10737 1736
spec 11012 51 11013
spec 11006 112 11014
subst 10961 10964 10918 11003 11015
refl 10928
law 11017
subst 10960 10926 10918 11016 11018
subst 10932 10933 10919 10958 11019
* 10895 1
+ 10988 435
= 11021 11022
* 10851 1
+ 11009 59
= 11024 11025
all 11026
spec 80 10737 1736
spec 11027 17 11028
spec 11023 2463 11029
subst 10917 10928 10919 11020 11030
subst 10917 10919 10754 10925 11031
refl 10914
law 11033
subst 10916 10908 10754 11032 11034
+ 1 10911
= 10912 11036
= 10910 1
* 64 51
* 64 112
+ 11039 11040
* 10758 51
* 10758 127
+ 11042 11043
= 11044 1
+ 64 11040
+ 10758 11043
= 11047 10775
* 10758 1
* 5 70
= 11049 11050
spec 85 5 5058
spec 11051 112 11052
refl 11046
law 11054
subst 11048 11040 10735 11053 11055
+ 1 11043
= 11044 11057
spec 53 64 1736
refl 11041
law 11060
subst 11058 11039 64 11059 11061
subst 11045 11046 10899 11056 11062
* 10758 233
+ 11042 11049
= 11064 11065
* 10736 8
* 10736 5
* 10736 1
+ 11068 11069
= 11067 11070
all 11071
spec 74 64 1736
spec 11072 51 11073
spec 11066 112 11074
subst 11038 11041 10899 11063 11075
refl 10909
law 11077
subst 11037 10907 10899 11076 11078
subst 10913 10914 10900 11035 11079
* 10896 1
+ 11049 11021
= 11081 11082
* 10806 1
+ 11069 59
= 11084 11085
all 11086
spec 80 64 1736
spec 11087 10892 11088
spec 11083 2463 11089
subst 10898 10909 10900 11080 11090
subst 10898 10900 10756 10906 11091
* 10893 304
* 10896 306
= 11094 11081
refl 11093
law 11096
subst 11095 304 2463 2522 11097
* 1 306
= 10749 11099
= 10748 1
+ 64 10737
+ 11102 17
+ 10758 10760
+ 11104 1
+ 10758 10789
= 11105 11106
spec 10885 10737 10886
spec 11107 17 11108
= 10748 5152
= 10747 1
* 1 10799
* 5 25
+ 10758 59
= 11113 11114
spec 73 5 10180
spec 11115 10736 11116
= 10747 59
= 10731 1
= 10731 42
spec 2324 17 2325
refl 610
law 11122
subst 11120 518 10736 11121 11123
subst 11119 10806 10799 10815 11124
refl 613
law 11126
subst 11118 610 10799 11125 11127
subst 11111 11112 11102 11117 11128
refl 614
law 11130
subst 11110 613 11102 11129 11131
subst 11101 11103 10893 11109 11132
refl 615
law 11134
subst 11100 614 10893 11133 11135
subst 10891 11093 10894 11098 11136
subst 10891 10894 10756 11092 11137
refl 616
law 11139
subst 10890 615 10756 11138 11140
subst 10752 10757 10746 10889 11141
subst 10751 616 10746 11142 11140
+ 10740 10799
+ 10737 11144
+ 10735 11145
+ 64 11146
+ 17 11147
+ 17 1832
+ 10763 11149
+ 10760 11150
+ 10759 11151
+ 10758 11152
+ 112 11153
= 11154 1
+ 17 11146
+ 64 11156
+ 112 11152
+ 10758 11158
= 11159 10775
= 11158 1
+ 17 11145
+ 10735 11162
+ 112 11151
+ 10759 11164
= 11165 10782
= 11164 1
+ 17 11144
+ 10737 11168
+ 112 11150
+ 10760 11170
= 11171 10789
= 11170 1
+ 10740 10800
+ 112 11149
+ 10763 11175
= 11176 10796
refl 11174
law 11178
subst 11177 10800 10742 10805 11179
+ 112 10796
+ 10763 113
= 11181 11182
spec 5186 10740 5187
spec 11183 10799 11184
subst 11173 11174 10743 11180 11185
refl 11169
law 11187
subst 11172 11168 10743 11186 11188
+ 112 10789
+ 10760 113
= 11190 11191
spec 5186 10737 5187
spec 11192 11144 11193
subst 11167 11169 10744 11189 11194
refl 11163
law 11196
subst 11166 11162 10744 11195 11197
+ 112 10782
+ 10759 113
= 11199 11200
spec 5186 10735 5187
spec 11201 11145 11202
subst 11161 11163 10745 11198 11203
refl 11157
law 11205
subst 11160 11156 10745 11204 11206
+ 112 10775
+ 10758 113
= 11208 11209
spec 5186 64 5187
spec 11210 11146 11211
subst 11155 11157 10746 11207 11212
= 10733 113
= 10732 1
+ 1 1080
+ 51 11216
* 11217 10799
+ 5 338
+ 51 11219
* 11220 11149
= 11221 1
+ 10735 10918
+ 64 11223
+ 10799 11224
+ 10759 10920
+ 10758 11226
+ 11149 11227
= 11228 1
+ 10740 10736
+ 10737 11230
+ 10735 11231
+ 64 11232
+ 5 11233
+ 10763 1832
+ 10760 11235
+ 10759 11236
+ 10758 11237
+ 17 11238
= 11239 1
+ 5 11232
+ 64 11241
+ 17 11237
+ 10758 11243
= 11244 10775
= 11243 1
+ 5 11231
+ 10735 11247
+ 17 11236
+ 10759 11249
= 11250 10782
= 11249 1
+ 5 11230
+ 10737 11253
+ 17 11235
+ 10760 11255
= 11256 10789
+ 17 10796
+ 10763 25
= 11258 11259
spec 10367 10740 10368
spec 11260 10736 11261
refl 11254
law 11263
subst 11257 11253 11144 11262 11264
+ 17 10789
+ 10760 25
= 11266 11267
spec 10367 10737 10368
spec 11268 11230 11269
subst 11252 11254 11145 11265 11270
refl 11248
law 11272
subst 11251 11247 11145 11271 11273
+ 17 10782
+ 10759 25
= 11275 11276
spec 10367 10735 10368
spec 11277 11231 11278
subst 11246 11248 11146 11274 11279
refl 11242
law 11281
subst 11245 11241 11146 11280 11282
+ 17 10775
+ 10758 25
= 11284 11285
spec 10367 64 10368
spec 11286 11232 11287
subst 11240 11242 11147 11283 11288
+ 10736 11224
+ 5 11290
+ 1832 11227
+ 17 11292
= 11293 25
= 11292 1
+ 10736 11223
+ 64 11296
+ 1832 11226
+ 10758 11298
= 11299 10775
= 11298 1
+ 10736 10918
+ 10735 11302
+ 1832 10920
+ 10759 11304
= 11305 10782
= 11304 1
+ 10736 10740
+ 10737 11308
+ 1832 10763
+ 10760 11310
= 11311 10789
spec 10813 10740 10814
refl 11309
law 11314
subst 11312 11308 11230 11313 11315
+ 1832 10789
+ 10760 10811
= 11317 11318
+ 9961 8
+ 9961 1
+ 5 11321
= 11320 11322
all 11323
spec 34 10736 1736
spec 11324 10737 11325
spec 11319 10740 11326
subst 11307 11309 11231 11316 11327
refl 11303
law 11329
subst 11306 11302 11231 11328 11330
+ 1832 10782
+ 10759 10811
= 11332 11333
spec 11324 10735 11325
spec 11334 10918 11335
subst 11301 11303 11232 11331 11336
refl 11297
law 11338
subst 11300 11296 11232 11337 11339
+ 1832 10775
+ 10758 10811
= 11341 11342
spec 11324 64 11325
spec 11343 11223 11344
subst 11295 11297 11233 11340 11345
refl 11291
law 11347
subst 11294 11290 11233 11346 11348
+ 11149 1
+ 17 10811
= 11350 11351
spec 10034 10736 10035
spec 11352 11224 11353
subst 11229 11291 11234 11349 11354
subst 11229 11234 11147 11289 11355
* 51 10799
* 11216 10799
+ 11357 11358
* 51 11149
* 11219 11149
+ 11360 11361
= 11362 1
+ 10799 11358
+ 11149 11361
= 11365 11350
= 11361 1
+ 10735 10740
+ 11102 11368
+ 10759 10763
+ 11104 11370
= 11371 1
+ 10737 11368
+ 64 11373
+ 10760 11370
+ 10758 11375
= 11376 10775
+ 10760 10782
+ 10759 10789
= 11378 11379
+ 10850 1
+ 5 11381
= 10853 11382
all 11383
spec 34 10737 1736
spec 11384 10735 11385
spec 11380 10740 11386
refl 11374
law 11388
subst 11377 11373 11223 11387 11389
spec 11107 11368 11108
subst 11372 11374 11224 11390 11391
* 1080 10799
+ 11112 11393
* 5 11149
* 338 11149
+ 11395 11396
= 11397 1
+ 11102 11393
+ 11104 11396
= 11400 11105
= 11396 1
* 1080 5
* 1080 10736
+ 11403 11404
* 338 17
* 338 1832
+ 11406 11407
= 11408 1
+ 10735 11404
+ 10759 11407
= 11411 10782
= 11407 1
* 112 10736
* 1 11414
* 127 1832
* 5 11416
= 11417 59
= 11416 1
* 518 112
* 4780 127
= 11421 2323
refl 11420
law 11423
subst 11422 518 10736 11121 11424
= 1 11421
* 4780 1
* 127 435
= 11427 11428
spec 5073 17 5074
spec 11429 112 11430
subst 11426 11420 11414 11431 11424
subst 11419 11420 10973 11425 11432
subst 11419 10973 10739 10984 11433
refl 11415
law 11435
subst 11418 11414 10739 11434 11436
spec 5057 10736 5059
subst 11413 11415 10740 11437 11438
refl 11410
law 11440
subst 11412 11404 10740 11439 11441
+ 1 11407
= 11408 11443
= 11406 1
* 1 148
* 5 146
= 11447 59
refl 11446
law 11449
subst 11448 148 1393 2326 11450
spec 5057 5 5059
subst 11445 11446 10735 11451 11452
refl 11405
law 11454
subst 11444 11403 10735 11453 11455
subst 11409 11410 11368 11442 11456
* 338 25
+ 11406 5055
= 11458 11459
* 17 389
* 11461 8
* 11461 5
* 11461 1
+ 11463 11464
= 11462 11465
all 11466
spec 74 1080 1736
spec 11467 5 11468
spec 11460 10736 11469
subst 11402 11405 11368 11457 11470
refl 11399
law 11472
subst 11401 11393 11368 11471 11473
+ 1 11396
= 11397 11475
refl 11394
law 11477
subst 11476 11112 11102 11117 11478
subst 11398 11399 11369 11474 11479
* 11219 1
+ 59 5055
= 11481 11482
spec 79 1080 10206
spec 11483 10799 11484
subst 11367 11394 11369 11480 11485
subst 11367 11369 11224 11392 11486
refl 11364
law 11488
subst 11366 11358 11224 11487 11489
+ 1 11361
= 11362 11491
= 11360 1
* 51 10736
+ 245 11494
* 51 1832
+ 2082 11496
= 11497 1
+ 5 11494
+ 17 11496
= 11500 25
spec 56 10736 1736
refl 11499
law 11503
subst 11501 11494 10736 11502 11504
+ 1 11496
= 11497 11506
refl 11495
law 11508
subst 11507 245 5 2479 11509
subst 11498 11499 10799 11505 11510
* 51 25
+ 2082 55
= 11512 11513
* 51 8
+ 245 55
= 11515 11516
all 11517
spec 74 51 1736
spec 11518 5 11519
spec 11514 10736 11520
subst 11493 11495 10799 11511 11521
refl 11359
law 11523
subst 11492 11357 10799 11522 11524
subst 11363 11364 11225 11490 11525
* 11220 1
+ 55 11481
= 11527 11528
spec 2491 11216 2492
spec 11529 10799 11530
subst 11222 11359 11225 11526 11531
subst 11222 11225 11147 11356 11532
* 11217 610
* 11220 10731
= 11535 11527
refl 11534
law 11537
subst 11536 610 10799 11125 11538
* 1 10731
= 10732 11540
= 308 1
+ 11216 51
+ 11219 51
= 11544 1
+ 51 1080
+ 1 11546
+ 5 233
+ 51 8
= 11548 11549
spec 34 1 1736
spec 33 51 11551
spec 11550 1080 11552
+ 1080 51
+ 1 11554
+ 338 51
+ 5 11556
= 11557 8
+ 338 1
+ 1 338
= 11559 11560
spec 15 1080 1736
spec 11561 51 11562
refl 11555
law 11564
subst 11558 11554 11546 11563 11565
+ 11219 1
+ 5 11559
= 11567 11568
spec 22 1080 10076
spec 11569 51 11570
subst 11545 11555 11547 11566 11571
subst 11545 11547 11217 11553 11572
s 11216
= 1 11544
+ 11216 0
s 11576
+ 11219 0
s 11578
= 11579 193
add0 11216
law 11581
refl 11577
law 11583
subst 11580 11576 11216 11582 11584
addS 11216 0
law 11586
subst 11545 11577 11574 11585 11587
refl 11543
law 11589
subst 11575 11543 11574 11588 11590
= 308 193
= 307 1
* 2463 1
* 2465 5
= 11595 1
+ 55 435
+ 245 2183
= 11598 1
+ 1 435
+ 5 2183
= 11601 8
refl 11600
law 11603
subst 11602 435 1080 5062 11604
+ 1 2183
= 11598 11606
refl 11597
law 11608
subst 11607 55 1 1831 11609
subst 11599 11600 11216 11605 11610
spec 2486 1 2493
subst 11596 11597 11216 11611 11612
= 307 64
refl 473
law 11615
subst 11614 304 2463 2522 11616
subst 11593 11594 11216 11613 11617
refl 609
law 11619
subst 11592 473 11216 11618 11620
subst 11542 11574 11543 11591 11621
subst 11542 11543 11217 11573 11622
refl 611
law 11624
subst 11541 609 11217 11623 11625
subst 11215 11534 11218 11539 11626
subst 11215 11218 11147 11533 11627
refl 612
law 11629
subst 11214 611 11147 11628 11630
subst 10734 11148 10746 11213 11631
subst 10734 10746 616 11143 11632
gen 11633
gen 11634
gen 11635
gen 11636
mp 621 10730 11637
intro 11638
imp 588 9481
all 11640
imp 11641 89
all 11642
imp 11643 89
imp 204 11644
all 11645
spec 11645 1 1736
mp 92 11647 2071
intro 11648
imp 472 9481
all 11650
imp 11651 89
all 11652
imp 11653 89
imp 219 11654
imp 11645 11655
all 11656
= 7 0
imp 11658 89
all 11659
imp 11660 89
imp 11661 599
all 11662
imp 11663 89
all 11664
imp 11665 89
imp 97 11666
ind 11645
* 6 112
s 11669
* 11670 1
* 266 0
s 11672
= 11671 11673
imp 11674 89
all 11675
imp 11676 89
imp 11661 11677
all 11678
spec 11664 0 1736
spec 181 1 1736
imp 97 186
imp 388 11682
spec 2102 0 2104
spec 11683 1 11684
mp 11661 11685 1736
spec 97 1 1736
mp 97 11686 11687
mp 180 11681 11688
intro 11689
dne 11690
intro 11691
gen 11692
mp 11679 11680 11693
intro 11694
intro 11695
mp 11667 11668 11696
spec 8705 5 8706
mp 102 11698 8708
mp 219 11699 1736
mp 204 1736 11700
= 7 306
imp 11702 89
all 11703
imp 11704 89
* 8194 17
s 11706
= 9491 11707
imp 11708 89
all 11709
imp 11710 89
imp 11705 11711
all 11712
imp 11713 89
all 11714
imp 11715 89
* 549 5
= 11717 9703
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
= 113 112
imp 11724 89
all 11725
imp 11726 89
* 678 5
= 11728 9714
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 9472 11735
imp 9642 11736
imp 8192 11737
imp 1263 11738
imp 2800 8238
imp 369 11740
all 11741
* 825 5
s 9739
= 11743 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 219 11751
imp 8315 11752
imp 11742 11753
imp 2838 11754
all 11755
= 59 280
imp 11757 89
all 11758
imp 11759 89
imp 533 11760
imp 369 11761
all 11762
* 857 5
* 7454 1
s 11765
= 11764 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 219 11773
imp 544 11774
imp 11763 11775
imp 2940 11776
all 11777
all 11778
spec 565 112 1736
spec 11779 17 11780
spec 11756 17 11781
spec 11739 5 11782
mp 529 11783 1736
mp 540 11784 1736
spec 92 17 1736
mp 11727 11785 11786
mp 879 11787 1736
= 7 723
imp 11789 89
all 11790
imp 11791 89
* 9844 17
s 11793
= 9876 11794
imp 11795 89
all 11796
imp 11797 89
imp 11792 11798
all 11799
imp 11800 89
all 11801
imp 11802 89
= 7 927
imp 11804 89
all 11805
imp 11806 89
* 8455 1
* 8486 17
s 11809
= 11808 11810
imp 11811 89
all 11812
imp 11813 89
imp 11807 11814
all 11815
imp 11816 89
all 11817
imp 11818 89
* 127 11794
+ 11820 17
* 9844 11821
s 11822
= 9876 11823
imp 11824 89
all 11825
imp 11826 89
imp 11792 11827
all 11828
* 17 9703
+ 11830 1
spec 11817 11831 1736
* 857 1
= 11833 5
imp 11834 89
all 11835
imp 11836 89
s 9953
* 9540 11838
* 112 11838
+ 11840 5
* 8194 11841
s 11842
= 1 11823
* 9844 1
s 11845
* 127 11846
+ 11847 1
* 9844 11848
s 11849
* 9846 11846
= 11850 11851
* 8486 1
s 11853
* 5 11854
+ 11855 1
* 8486 11856
s 11857
* 8486 5
s 11859
* 11860 11854
= 11858 11861
all 11862
spec 576 8194 1736
spec 11863 112 11864
spec 11852 5 11865
refl 11843
law 11867
subst 11844 11843 11839 11866 11868
= 1 127
imp 11870 89
* 9846 11794
= 9876 11872
imp 11873 89
all 11874
imp 11875 89
* 8486 389
s 11877
= 11833 11878
imp 11879 89
all 11880
imp 11881 89
* 11878 5
= 11833 11883
imp 11884 89
all 11885
imp 11886 89
imp 11882 11887
= 9796 17
imp 11889 89
all 11890
imp 11891 89
= 9796 69
imp 11893 89
all 11894
imp 11895 89
imp 11892 11896
all 11897
* 193 260
s 11899
spec 446 11900 1736
spec 11898 9540 11901
spec 11888 11838 11902
= 11808 11878
imp 11904 89
all 11905
imp 11906 89
imp 9873 11907
spec 11908 1 1736
spec 210 1 1736
spec 209 127 11910
spec 449 1 1736
spec 448 127 11912
mp 11792 11913 1736
mp 1333 11911 11914
mp 11871 11915 1736
mp 3334 11909 11916
mp 9880 11903 11917
mp 11876 1736 11918
intro 11919
* 8486 112
s 11921
* 11878 11922
= 11808 11923
imp 11924 89
all 11925
imp 11926 89
subst 3342 1 127 1736 3412
* 927 280
s 11929
* 11930 1
= 11931 5
imp 11932 89
all 11933
imp 11934 89
* 11838 9540
= 1 11872
* 9846 1
* 1 9846
= 11938 11939
spec 66 9540 1736
spec 11940 11838 11941
refl 11839
law 11943
subst 11937 11839 11936 11942 11944
* 7424 1
= 11946 11794
imp 11947 89
all 11948
imp 11949 89
= 11931 11922
imp 11951 89
all 11952
imp 11953 89
* 11922 5
= 11931 11955
imp 11956 89
all 11957
imp 11958 89
imp 11954 11959
* 2564 862
s 11961
* 11962 1
= 11963 17
imp 11964 89
all 11965
imp 11966 89
= 11963 69
imp 11968 89
all 11969
imp 11970 89
imp 11967 11971
all 11972
spec 446 7395 1736
spec 11973 11838 11974
spec 11960 9540 11975
* 7395 17
= 11977 11838
spec 11948 17 1736
mp 11978 11979 1736
intro 11980
mp 11950 11976 11981
subst 11935 11936 11839 11945 11982
subst 11927 127 1 11928 11983
mp 11876 1736 11984
intro 11985
mp 11871 11920 11986
intro 11987
dne 11988
subst 11837 11839 11843 11869 11989
intro 11990
gen 11991
mp 11829 11832 11992
intro 11993
mp 11819 1736 11994
intro 11995
gen 11996
mp 11720 1736 11997
intro 11998
dne 11999
mp 11803 1736 12000
intro 12001
gen 12002
mp 11723 11788 12003
intro 12004
dne 12005
mp 11716 1736 12006
intro 12007
gen 12008
mp 11643 11701 12009
intro 12010
dne 12011
intro 12012
intro 12013
gen 12014
mp 11657 11697 12015
mp 11646 11649 12016
intro 12017
intro 12018
gen 12019
gen 12020
mp 608 11639 12021
intro 12022
* 17 2277
+ 12024 5
* 112 12025
s 12026
= 12027 1
* 17 17
* 5 12029
* 1 12030
+ 2095 10758
+ 12031 12032
+ 51 12033
s 518
* 12035 2277
= 1 12036
= 12036 1
+ 51 10758
+ 51 2095
* 12039 12040
+ 51 10736
* 12042 2311
= 12043 1
+ 12031 10758
+ 12040 12045
* 5 10739
+ 12047 10736
+ 2311 12048
= 12049 1
+ 2095 12045
+ 51 12051
+ 1393 12048
+ 51 12053
= 12054 233
+ 12047 1
+ 1393 12056
+ 1393 1
+ 12047 12058
= 12057 12059
+ 2315 8
+ 5 2316
= 12061 12062
all 12063
spec 34 2095 1736
spec 12064 12031 12065
spec 12060 10758 12066
refl 12052
law 12068
subst 12055 12051 12033 12067 12069
+ 2311 1
+ 51 12058
= 12071 12072
+ 2487 1
= 12074 11549
all 12075
spec 23 51 1736
spec 12076 2095 12077
spec 12073 12045 12078
subst 12050 12052 12034 12070 12079
* 51 12040
* 10758 12040
+ 12081 12082
* 51 2311
* 10736 2311
+ 12084 12085
= 12086 1
+ 12040 12082
+ 2311 12085
= 12089 12071
= 12085 1
+ 10758 12031
+ 10736 1
+ 1 10736
= 12093 12094
spec 15 10758 1736
spec 12095 12031 12096
* 10758 2095
+ 11042 12098
* 10736 51
* 10736 1393
+ 12100 12101
= 12102 1
+ 10758 12098
+ 10736 12101
= 12105 12093
= 12101 1
* 1 12029
* 5 12108
* 5 10738
* 17 12110
= 12111 1
* 64 12029
spec 11051 12029 11052
* 59 12029
* 69 10738
* 1 10738
= 12116 12117
spec 66 5 1736
spec 2217 1 12119
refl 12115
law 12121
subst 12118 59 64 12120 12122
= 1 12116
* 148 1
* 112 59
= 12125 12126
all 12127
spec 86 5 1736
spec 12128 1 12129
spec 84 12029 12130
subst 12124 12115 12109 12131 12122
subst 12112 12115 12113 12123 12132
subst 12112 12113 12031 12114 12133
* 17 2095
* 5 12135
* 112 1393
* 17 12137
= 12138 70
= 12137 1
* 2095 17
* 1393 1
* 5 435
= 12142 12143
spec 85 17 5058
spec 12144 17 12145
* 70 17
* 148 112
= 12148 1080
refl 12147
law 12150
subst 12149 70 2095 2224 12151
= 1 12148
spec 10981 1 10982
spec 12127 17 12154
subst 12153 12147 12135 12155 12151
subst 12140 12147 12141 12152 12156
subst 12140 12141 12108 12146 12157
refl 12136
law 12159
subst 12139 12135 12108 12158 12160
* 17 435
= 11069 12162
spec 12128 17 12129
spec 12163 2095 12164
subst 12107 12136 12109 12161 12165
subst 12107 12109 12031 12134 12166
refl 12104
law 12168
subst 12106 12098 12031 12167 12169
+ 1 12101
= 12102 12171
spec 53 10758 1736
refl 12099
law 12174
subst 12172 11042 10758 12173 12175
subst 12103 12104 12092 12170 12176
* 10736 233
+ 12100 11069
= 12178 12179
* 1832 8
* 1832 5
+ 12182 10978
= 12181 12183
all 12184
spec 74 10758 1736
spec 12185 51 12186
spec 12180 2095 12187
subst 12091 12099 12092 12177 12188
subst 12091 12092 12045 12097 12189
refl 12088
law 12191
subst 12090 12082 12045 12190 12192
+ 1 12085
= 12086 12194
= 12084 1
* 51 51
* 51 2095
+ 12197 12198
* 51 1393
+ 12197 12200
= 12201 1
+ 51 12198
+ 51 12200
= 12204 233
spec 56 2095 1736
refl 12203
law 12207
subst 12205 12198 2095 12206 12208
+ 1 12200
= 12201 12210
spec 56 51 1736
refl 12199
law 12213
subst 12211 12197 51 12212 12214
subst 12202 12203 12040 12209 12215
* 51 233
+ 12197 55
= 12217 12218
spec 11518 51 11519
spec 12219 2095 12220
subst 12196 12199 12040 12216 12221
refl 12083
law 12223
subst 12195 12081 12040 12222 12224
subst 12087 12088 12046 12193 12225
* 12042 1
+ 55 11069
= 12227 12228
spec 2491 10758 2492
spec 12229 12040 12230
subst 12044 12083 12046 12226 12231
subst 12044 12046 12034 12080 12232
* 12039 567
* 12042 2277
= 12235 12227
= 2277 1
+ 2095 51
+ 1 1393
= 12058 12239
spec 15 2095 1736
spec 12240 51 12241
s 2095
= 1 2314
= 2314 1
+ 2095 0
s 12246
= 2337 193
add0 2095
law 12249
refl 12247
law 12251
subst 12248 12246 2095 12250 12252
addS 2095 0
law 12254
subst 12245 12247 12243 12253 12255
refl 12238
law 12257
subst 12244 12238 12243 12256 12258
= 2277 193
refl 567
law 12261
subst 12260 70 2095 2224 12262
subst 12237 12243 12238 12259 12263
subst 12237 12238 12040 12242 12264
refl 12234
law 12266
subst 12236 567 12040 12265 12267
* 1 2277
= 12036 12269
= 12035 1
+ 10758 51
spec 12095 51 12096
s 10758
+ 10736 51
= 1 12275
= 12275 1
+ 10758 0
s 12278
+ 10736 0
s 12280
= 12281 193
add0 10758
law 12283
refl 12279
law 12285
subst 12282 12278 10758 12284 12286
addS 10758 0
law 12288
subst 12277 12279 12274 12287 12289
refl 12272
law 12291
subst 12276 12272 12274 12290 12292
= 12035 193
spec 2222 5 2223
refl 572
law 12296
subst 12294 69 10758 12295 12297
subst 12271 12274 12272 12293 12298
subst 12271 12272 12039 12273 12299
refl 573
law 12301
subst 12270 572 12039 12300 12302
subst 12038 12234 12041 12268 12303
subst 12038 12041 12034 12233 12304
subst 12037 573 12034 12305 12302
+ 12033 51
+ 1393 10736
+ 12047 12308
+ 12309 51
= 12310 1
+ 51 12032
+ 12031 12312
+ 12047 233
+ 51 12056
= 12314 12315
* 17 10762
+ 12317 8
+ 12317 1
+ 5 12319
= 12318 12320
all 12321
spec 34 12031 1736
spec 12322 51 12323
spec 12316 12032 12324
+ 12032 51
+ 12031 12326
+ 12308 51
+ 12047 12328
= 12329 12056
= 12328 1
+ 2095 12039
+ 1393 233
= 12333 12072
spec 12064 51 12065
spec 12334 10758 12335
+ 2095 12272
+ 1393 12275
= 12338 12058
refl 12337
law 12340
subst 12339 12272 12039 12273 12341
+ 12308 1
+ 1393 12093
= 12343 12344
+ 2315 5
+ 12346 1
= 12347 12061
all 12348
spec 23 2095 1736
spec 12349 10758 12350
spec 12345 51 12351
subst 12331 12337 12332 12342 12352
subst 12331 12332 12312 12336 12353
refl 12327
law 12355
subst 12330 12326 12312 12354 12356
+ 12309 1
+ 12047 12343
= 12358 12359
+ 12317 5
+ 12361 1
= 12362 12318
all 12363
spec 23 12031 1736
spec 12364 12032 12365
spec 12360 51 12366
subst 12311 12327 12313 12357 12367
subst 12311 12313 12034 12325 12368
s 12033
= 1 12310
+ 12033 0
s 12372
+ 12309 0
s 12374
= 12375 193
add0 12033
law 12377
refl 12373
law 12379
subst 12376 12372 12033 12378 12380
addS 12033 0
law 12382
subst 12311 12373 12370 12381 12383
refl 12307
law 12385
subst 12371 12307 12370 12384 12386
= 12027 193
= 12026 1
* 1 10758
+ 12390 5
+ 1 12391
* 17 12392
* 5 10736
+ 12394 17
+ 5 12395
* 112 12396
= 12397 1
* 17 12391
+ 70 12399
* 112 12395
+ 148 12401
= 12402 1
+ 2095 12399
+ 1393 12401
= 12405 12058
= 12401 1
* 17 12390
+ 12408 69
* 112 12394
+ 12410 518
= 12411 1
+ 12031 69
+ 12047 518
= 12414 12056
refl 12413
law 12416
subst 12415 69 10758 12295 12417
+ 1 518
= 12411 12419
= 12410 1
* 17 10758
* 1 12422
* 5 11414
= 12424 59
= 11414 1
* 10758 17
spec 12163 17 12164
* 69 17
= 11420 1080
refl 12429
law 12431
subst 12430 69 10758 12295 12432
= 1 11420
* 518 1
* 112 70
= 12435 12436
spec 10981 5 10982
spec 12437 17 12438
subst 12434 12429 12422 12439 12432
subst 12426 12429 12427 12433 12440
subst 12426 12427 12030 12428 12441
refl 12423
law 12443
subst 12425 12422 12030 12442 12444
* 2095 10758
spec 12144 10758 12145
* 70 10758
* 148 10736
= 12449 10737
refl 12448
law 12451
subst 12450 70 2095 2224 12452
= 1 12449
spec 12127 10758 12154
subst 12454 12448 12408 12455 12452
subst 12421 12448 12446 12453 12456
subst 12421 12446 12423 12447 12457
subst 12421 12423 12031 12445 12458
refl 12409
law 12460
subst 12420 12408 12031 12459 12461
subst 12412 12413 12045 12418 12462
+ 12394 1
* 112 12464
+ 12410 435
= 12465 12466
spec 10951 12390 10952
spec 12467 5 12468
subst 12407 12409 12045 12463 12469
refl 12404
law 12471
subst 12406 12399 12045 12470 12472
+ 1 12401
= 12402 12474
refl 12400
law 12476
subst 12475 70 2095 2224 12477
subst 12403 12404 12051 12473 12478
spec 10951 1 10952
spec 10143 12391 12480
subst 12398 12400 12051 12479 12481
subst 12398 12051 12033 12067 12482
= 12026 435
= 12025 1
+ 12391 1
+ 12395 5
= 12487 1
+ 12390 13
+ 12394 8
+ 5 12464
= 12490 12491
* 17 1832
+ 12493 8
+ 12493 1
+ 5 12495
= 12494 12496
all 12497
spec 34 12390 1736
spec 12498 1 12499
spec 12492 5 12500
+ 12390 8
+ 12394 18
= 12503 12464
refl 12502
law 12505
subst 12504 8 13 10325 12506
+ 12395 1
+ 12394 25
= 12508 12509
+ 12493 5
+ 12511 1
= 12512 12494
all 12513
spec 23 12390 1736
spec 12514 5 12515
spec 12510 1 12516
subst 12488 12502 12489 12507 12517
subst 12488 12489 12392 12501 12518
= 12025 13
= 12024 1
* 5 12040
* 17 2311
= 12523 1
+ 5 12390
spec 9450 12390 9451
* 5 2095
+ 10127 12527
* 17 1393
+ 10130 12529
= 12530 1
+ 5 12527
+ 17 12529
= 12533 25
= 12529 1
* 64 17
spec 11051 17 11052
* 59 17
* 69 112
= 12539 1080
refl 12538
law 12541
subst 12540 59 64 12120 12542
= 1 12539
spec 84 17 12130
subst 12544 12538 12527 12545 12542
subst 12535 12538 12536 12543 12546
subst 12535 12536 12390 12537 12547
refl 12532
law 12549
subst 12534 12527 12390 12548 12550
+ 1 12529
= 12530 12552
refl 12528
law 12554
subst 12553 10127 5 4873 12555
subst 12531 12532 12525 12551 12556
spec 10159 2095 10160
subst 12524 12528 12525 12557 12558
subst 12524 12525 12391 12526 12559
= 12024 70
refl 568
law 12562
subst 12561 567 12040 12265 12563
subst 12521 12522 12391 12560 12564
refl 569
law 12566
subst 12520 568 12391 12565 12567
subst 12485 12486 12392 12519 12568
refl 570
law 12570
subst 12484 569 12392 12569 12571
subst 12389 12393 12033 12483 12572
refl 571
law 12574
subst 12388 570 12033 12573 12575
subst 12028 12370 12307 12387 12576
subst 12028 12307 12034 12369 12577
subst 12028 12034 573 12306 12578
gen 12579
gen 12580
gen 12581
mp 577 12023 12582
intro 12583
* 6772 5
* 7395 1
s 12586
= 12585 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
= 58 389
imp 12595 89
all 12596
spec 8191 193 1736
spec 425 1 1736
mp 425 12598 12599
= 113 127
imp 12601 89
all 12602
imp 12603 89
imp 794 186
imp 8043 12605
spec 2102 17 2104
spec 12606 112 12607
+ 193 5
= 12609 17
spec 586 5 1736
+ 6 17
= 12612 1
+ 51 13
+ 168 5
= 1 12615
= 12615 1
+ 5124 5
= 12618 1
+ 51 18
= 12620 233
refl 11549
law 12622
subst 12621 8 13 10325 12623
+ 5124 1
+ 51 25
= 12625 12626
spec 12076 5 12077
spec 12627 1 12628
subst 12619 11549 12614 12624 12629
= 12615 13
= 168 1
spec 9450 51 9451
= 1 5151
= 5151 1
= 5158 193
add0 5
law 12637
refl 2123
law 12639
subst 12636 2122 5 12638 12640
addS 5 0
law 12642
subst 12635 2123 6 12641 12643
refl 2117
law 12645
subst 12634 2117 6 12644 12646
subst 12632 2117 2487 12633 12647
refl 7
law 12649
subst 12631 6 2487 12648 12650
subst 12617 12074 12614 12630 12651
subst 12616 7 12614 12652 12650
+ 233 5
spec 12076 1 12077
spec 12075 5 12655
= 12612 42
refl 12609
law 12658
subst 12657 193 233 2143 12659
subst 12613 12654 12614 12656 12660
subst 12613 12614 7 12653 12661
subst 12613 7 17 1736 12662
mp 12610 12611 12663
intro 12664
mp 588 12608 12665
mp 12604 12666 1736
mp 9472 12600 12667
* 8337 5
s 11946
= 12669 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
* 6772 1
* 6771 6771
* 6771 12679
s 12680
= 12678 12681
imp 12682 89
all 12683
= 233 6771
imp 12685 89
all 12686
imp 12687 89
spec 516 545 1736
= 233 307
imp 12690 89
all 12691
imp 12692 89
imp 369 12693
imp 9650 12694
spec 433 168 1736
spec 12695 389 12696
mp 9646 12697 9681
mp 2838 12698 1736
mp 12688 12689 12699
* 723 280
s 12701
* 12702 5
s 11931
= 12703 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
* 306 8336
* 2236 12712
+ 12713 5
* 8337 12714
= 12715 12670
imp 12716 89
all 12717
imp 12718 89
* 304 6771
* 2276 12720
+ 12721 1
spec 12709 12722 1736
* 6772 12722
* 7395 12721
s 12725
= 12724 12726
spec 12717 12721 1736
= 12715 1
* 6772 12721
+ 12730 12678
* 8337 12713
+ 12732 12669
= 12733 1
+ 12730 12681
* 8336 8336
* 8336 12736
s 12737
+ 12732 12738
= 12739 1
* 677 12721
s 12741
+ 12730 12742
* 7333 12713
s 12744
+ 12732 12745
= 12746 1
+ 6772 677
* 12748 12721
s 12749
+ 8337 7333
* 12751 12713
s 12752
* 1 12713
s 12754
= 12753 12755
= 1 7424
= 7424 1
+ 304 168
* 12759 260
s 12760
+ 306 304
* 12762 683
s 12763
= 12764 1
+ 6771 677
s 12766
= 1 12751
+ 8337 1
+ 8336 1
s 12770
= 12769 12771
spec 11 6771 1736
spec 12772 677 12773
refl 12748
law 12775
subst 12768 12748 12767 12774 12776
= 12764 193
* 12762 1
+ 730 473
= 12779 12780
+ 723 5
* 12782 1
+ 8933 59
= 12783 12784
all 12785
spec 80 304 1736
spec 12786 168 12787
spec 12781 260 12788
refl 12761
law 12790
subst 12778 12760 12766 12789 12791
subst 12765 12767 12748 12777 12792
s 4954
= 7424 12794
+ 304 17
s 12796
= 1 12762
addS 304 17
law 12799
refl 12759
law 12801
subst 12798 12759 12797 12800 12802
= 723 193
+ 306 112
= 1 12805
refl 12796
law 12807
subst 12806 12796 127 1736 12808
refl 306
law 12810
subst 12804 127 12796 12809 12811
subst 10296 12797 12759 12803 12812
refl 7395
law 12814
subst 12795 306 12759 12813 12815
subst 12758 12761 12748 12793 12816
subst 12757 7395 12748 12817 12815
refl 12750
law 12819
subst 12756 12748 7395 12818 12820
+ 12730 12741
s 12822
+ 12732 12744
s 12824
= 12825 193
= 1 12752
* 12751 1
* 8337 1
* 7333 1
+ 12829 12830
= 12828 12831
+ 12702 5
* 12833 1
* 12702 1
+ 12835 59
= 12834 12836
all 12837
spec 80 6772 1736
spec 12838 677 12839
spec 12832 12721 12840
refl 12749
law 12842
subst 12827 12749 12822 12841 12843
refl 12823
law 12845
subst 12826 12822 12749 12844 12846
addS 12730 12741
law 12848
subst 12747 12823 12750 12847 12849
subst 12747 12750 12726 12821 12850
+ 12732 193
= 12739 12852
= 1 12744
= 12744 1
* 168 2276
* 260 12720
* 12856 12857
* 683 12712
* 1 12859
= 12860 12737
* 304 2236
= 1 12862
= 12862 1
* 168 5
* 304 12865
* 304 17
* 306 12867
= 12868 730
refl 12866
law 12870
subst 12869 12865 260 1736 12871
+ 12394 1393
+ 10758 12873
+ 5 12874
= 1 12868
= 12868 1
+ 5 10758
* 2463 12878
* 2465 10741
= 12880 1
+ 12878 12873
+ 10741 1
+ 17 12093
= 12883 12884
spec 10034 10758 10035
spec 12885 12873 12886
* 51 12878
* 112 12878
+ 12888 12889
* 51 10741
* 127 10741
+ 12891 12892
= 12893 1
+ 12878 12889
+ 10741 12892
= 12896 12883
= 12892 1
+ 1393 12394
spec 2318 12394 2319
* 112 10758
+ 148 12901
* 127 10736
+ 146 12903
= 12904 1
+ 1393 12901
+ 2315 12903
= 12907 2316
= 12903 1
* 5 518
* 17 4780
= 12911 70
refl 12910
law 12913
subst 12912 518 10736 11121 12914
* 1393 17
* 2315 1
* 17 2322
= 12917 12918
spec 12128 112 12129
spec 12919 17 12920
* 148 17
* 146 112
= 12923 1080
refl 12922
law 12925
subst 12924 148 1393 2326 12926
= 1 12923
* 146 1
* 127 70
= 12929 12930
spec 5073 5 5074
spec 12931 17 12932
subst 12928 12922 12901 12933 12926
subst 12909 12922 12916 12927 12934
subst 12909 12916 12910 12921 12935
subst 12909 12910 12394 12915 12936
refl 12906
law 12938
subst 12908 12901 12394 12937 12939
+ 1 12903
= 12904 12941
refl 12902
law 12943
subst 12942 148 1393 2326 12944
subst 12905 12906 12899 12940 12945
* 127 25
+ 146 2322
= 12947 12948
* 389 8
+ 2191 4291
= 12950 12951
all 12952
spec 74 112 1736
spec 12953 5 12954
spec 12949 10758 12955
subst 12898 12902 12899 12946 12956
subst 12898 12899 12873 12900 12957
refl 12895
law 12959
subst 12897 12889 12873 12958 12960
+ 1 12892
= 12893 12962
= 12891 1
* 51 10758
+ 245 12965
+ 2082 11494
= 12967 1
+ 5 12965
+ 17 11494
= 12970 25
spec 56 10758 1736
refl 12969
law 12973
subst 12971 12965 10758 12972 12974
+ 1 11494
= 12967 12976
refl 12966
law 12978
subst 12977 245 5 2479 12979
subst 12968 12969 12878 12975 12980
spec 11514 10758 11520
subst 12964 12966 12878 12981 12982
refl 12890
law 12984
subst 12963 12888 12878 12983 12985
subst 12894 12895 12882 12961 12986
spec 2486 12878 2493
subst 12881 12890 12882 12987 12988
subst 12881 12882 12875 12887 12989
* 2463 12865
* 2465 12867
= 12992 2484
= 12867 1
* 5124 5
* 2463 17
= 12996 1
+ 245 69
+ 2082 518
= 12999 1
+ 5 69
+ 17 518
= 13002 25
refl 13001
law 13004
subst 13003 69 10758 12295 13005
= 12999 12419
refl 12998
law 13008
subst 13007 245 5 2479 13009
subst 13000 13001 12878 13006 13010
= 11594 11597
spec 2491 17 2492
spec 13012 5 13013
subst 12997 12998 12878 13011 13014
= 12867 2095
refl 12865
law 13017
subst 13016 168 5124 5169 13018
subst 12994 12995 12878 13015 13019
refl 12991
law 13021
subst 12993 12865 12878 13020 13022
* 1 12867
= 12868 13024
subst 13025 304 2463 2522 12871
subst 12877 12991 12879 13023 13026
subst 12877 12879 12875 12990 13027
subst 12876 12866 12875 13028 12871
* 5124 2460
+ 17 2315
* 2463 13031
= 13032 1
+ 10758 12394
+ 2460 13034
+ 10736 12493
+ 13031 13036
= 13037 1
+ 1393 13034
+ 5 13039
+ 2315 13036
+ 17 13041
= 13042 25
= 13041 1
+ 10758 12899
+ 2315 12493
+ 10736 13046
= 13047 12093
refl 13045
law 13049
subst 13048 12899 12873 12900 13050
+ 2315 12093
+ 10736 2316
= 13052 13053
+ 935 8
+ 935 1
+ 5 13056
= 13055 13057
all 13058
spec 34 1393 1736
spec 13059 10758 13060
spec 13054 12394 13061
subst 13044 13045 12874 13051 13062
refl 13040
law 13064
subst 13043 13039 12874 13063 13065
+ 13031 1
+ 17 2316
= 13067 13068
spec 10034 1393 10035
spec 13069 13034 13070
subst 13038 13040 12875 13066 13071
* 51 2460
* 17 2460
+ 13073 13074
* 51 13031
* 112 13031
+ 13076 13077
= 13078 1
+ 2460 13074
+ 13031 13077
= 13081 13067
= 13077 1
+ 69 12529
* 112 2315
+ 518 13085
= 13086 1
+ 10758 12529
+ 10736 13085
= 13089 12093
= 13085 1
* 10758 112
spec 12163 112 12164
* 518 127
= 13094 2323
refl 12539
law 13096
subst 13095 69 10758 12295 13097
= 1 13094
spec 12437 112 12438
subst 13099 12539 12529 13100 13097
subst 13091 12539 13092 13098 13101
subst 13091 13092 12394 13093 13102
refl 13088
law 13104
subst 13090 12529 12394 13103 13105
+ 1 13085
= 13086 13107
refl 13084
law 13109
subst 13108 69 10758 12295 13110
subst 13087 13088 13034 13106 13111
* 112 25
+ 518 435
= 13113 13114
spec 10951 5 10952
spec 13115 1393 13116
subst 13083 13084 13034 13112 13117
refl 13080
law 13119
subst 13082 13074 13034 13118 13120
+ 1 13077
= 13078 13122
= 13076 1
+ 245 12200
* 51 2315
+ 2082 13126
= 13127 1
+ 5 12200
+ 17 13126
= 13130 25
spec 56 1393 1736
refl 13129
law 13133
subst 13131 12200 1393 13132 13134
+ 1 13126
= 13127 13136
refl 13125
law 13138
subst 13137 245 5 2479 13139
subst 13128 13129 2460 13135 13140
spec 11514 1393 11520
subst 13124 13125 2460 13141 13142
refl 13075
law 13144
subst 13123 13073 2460 13143 13145
subst 13079 13080 13035 13121 13146
spec 13012 2460 13013
subst 13033 13075 13035 13147 13148
subst 13033 13035 12875 13072 13149
* 5124 2276
* 2463 2236
= 13152 11594
refl 13151
law 13154
subst 13153 2276 2460 2526 13155
* 1 2236
= 12862 13157
refl 12856
law 13159
subst 13158 168 5124 5169 13160
subst 12864 13151 13030 13156 13161
subst 12864 13030 12875 13150 13162
subst 12864 12875 12866 13029 13163
subst 12864 12866 6771 12872 13164
subst 12863 12856 6771 13165 13160
* 8336 1
= 13167 12737
= 1 12859
= 12859 1
* 260 304
* 13171 6771
* 683 306
* 13173 8336
* 1 8336
= 13174 13175
* 683 1
= 13177 4954
spec 66 260 1736
spec 13178 304 13179
refl 13172
law 13181
subst 13176 13171 6771 13180 13182
= 1 13174
* 13173 1
* 683 730
= 13185 13186
* 280 5
* 13188 1
* 280 59
= 13189 13190
all 13191
spec 86 260 1736
spec 13192 304 13193
spec 13187 6771 13194
subst 13184 13172 12857 13195 13182
subst 13170 13172 12679 13183 13196
refl 12857
law 13198
subst 13169 12857 12679 13197 13199
refl 12680
law 13201
subst 13168 12679 12857 13200 13202
subst 12861 6771 12856 13166 13203
* 2236 1
* 7333 13205
* 12862 13177
= 13206 13207
* 7379 59
* 280 1
* 307 13210
= 13209 13211
all 13212
* 5764 59
* 1053 70
= 13214 13215
all 13216
all 13217
spec 524 168 1736
spec 13218 260 13219
spec 13213 2276 13220
spec 13208 12720 13221
subst 12855 12858 12680 13204 13222
refl 12741
law 13224
subst 12854 12741 12680 13223 13225
refl 12735
law 13227
subst 12853 12680 12741 13226 13228
subst 12740 12743 12726 12851 13229
+ 12732 1
= 12733 13231
refl 12731
law 13233
subst 13232 12678 12681 1736 13234
subst 12734 12735 12726 13230 13235
+ 12713 1
* 8337 13237
+ 12732 12829
= 13238 13239
* 12702 8
+ 12703 12835
= 13241 13242
all 13243
spec 74 6772 1736
spec 13244 12721 13245
spec 13240 1 13246
subst 12729 12731 12726 13236 13247
mp 12727 12728 13248
intro 13249
mp 12719 12723 13250
intro 13251
mp 12711 1736 13252
intro 13253
gen 13254
mp 12684 12700 13255
intro 13256
dne 13257
mp 12677 1736 13258
intro 13259
gen 13260
mp 12597 12668 13261
intro 13262
dne 13263
mp 12594 1736 13264
intro 13265
gen 13266
mp 218 1736 13267
intro 13268
dne 13269
intro 13270
intro 13271
intro 13272
intro 13273
gen 13274
gen 13275
gen 13276
gen 13277
mp 566 12584 13278
intro 13279
* 4780 69
= 13281 1
* 112 83
* 112 69
* 127 13284
= 13285 1
* 112 11050
* 146 148
= 1 13288
spec 12931 70 12932
refl 520
law 13291
subst 13289 520 13287 13290 13292
= 13285 2322
= 13284 1
* 17 148
= 1 13296
= 13296 1
= 13296 70
refl 11050
law 13300
subst 13299 70 2095 2224 13301
subst 13298 12527 12390 12548 13302
subst 13297 11050 12390 13303 13301
* 17 64
= 12901 1
* 1 69
= 12910 59
refl 13307
law 13309
subst 13308 69 10758 12295 13310
* 2095 5
spec 12144 5 12145
* 70 5
= 12922 2095
refl 13314
law 13316
subst 13315 70 2095 2224 13317
= 1 12922
spec 12127 5 12154
subst 13319 13314 13305 13320 13317
subst 13306 13314 13312 13318 13321
subst 13306 13312 13307 13313 13322
subst 13306 13307 12390 13311 13323
= 13284 435
refl 83
law 13326
subst 13325 59 64 12120 13327
subst 13295 13305 12390 13324 13328
subst 13295 12390 11050 13304 13329
refl 13283
law 13331
subst 13294 83 11050 13330 13332
subst 13286 13287 520 13293 13333
spec 11429 59 11430
subst 13282 13283 520 13334 13335
gen 13336
gen 13337
gen 13338
gen 13339
mp 525 13280 13340
intro 13341
spec 507 1 1736
mp 369 13343 1736
* 168 1
* 17 12029
s 13346
= 13345 13347
imp 13348 89
all 13349
imp 13350 89
s 59
* 6 13352
= 13353 511
spec 13349 13352 1736
s 64
* 193 13356
* 1 1
* 1 13358
s 13359
= 13357 13360
subst 4241 5 193 1736 4249
* 6 5
s 13363
* 7013 13364
= 13365 1
+ 13358 13359
+ 13358 13367
+ 13358 13368
+ 1 13369
+ 1 13370
+ 1 13371
+ 51 13372
+ 51 13373
* 193 193
* 193 13375
s 13376
* 6 6
* 6 13378
s 13379
= 1 13380
= 13380 1
+ 13373 51
+ 509 510
+ 509 13384
+ 509 13385
+ 5 13386
+ 5 13387
+ 5 13388
+ 51 13389
+ 13390 51
= 13391 1
+ 13372 51
+ 51 13393
+ 13389 51
+ 51 13395
= 13396 233
= 13395 1
+ 51 13371
+ 1 13399
spec 11550 13371 11552
+ 13371 51
+ 1 13402
+ 13388 51
+ 5 13404
= 13405 8
= 13404 1
+ 51 13370
+ 1 13408
spec 11550 13370 11552
+ 13370 51
+ 1 13411
+ 13387 51
+ 5 13413
= 13414 8
= 13413 1
+ 51 13369
+ 1 13417
spec 11550 13369 11552
+ 13369 51
+ 1 13420
+ 13386 51
+ 5 13422
= 13423 8
= 13422 1
+ 51 13368
+ 13358 13426
+ 509 233
+ 509 1
+ 51 13429
= 13428 13430
+ 12029 8
+ 12029 1
+ 5 13433
= 13432 13434
all 13435
spec 34 13358 1736
spec 13436 51 13437
spec 13431 13368 13438
+ 13368 51
+ 13358 13440
+ 13385 51
+ 509 13442
= 13443 13429
= 13442 1
+ 51 13367
+ 13358 13446
spec 13431 13367 13438
+ 13367 51
+ 13358 13449
+ 13384 51
+ 509 13451
= 13452 13429
= 13451 1
+ 51 13359
+ 13358 13455
spec 13431 13359 13438
+ 13359 51
+ 13358 13458
+ 510 51
+ 509 13460
= 13461 13429
+ 510 1
+ 1 510
= 13463 13464
spec 15 13359 1736
spec 13465 51 13466
refl 13459
law 13468
subst 13462 13458 13455 13467 13469
+ 13384 1
+ 509 13463
= 13471 13472
+ 12029 5
+ 13474 1
= 13475 13432
all 13476
spec 23 13358 1736
spec 13477 13359 13478
spec 13473 51 13479
subst 13454 13459 13456 13470 13480
subst 13454 13456 13446 13457 13481
refl 13450
law 13483
subst 13453 13449 13446 13482 13484
+ 13385 1
+ 509 13471
= 13486 13487
spec 13477 13367 13478
spec 13488 51 13489
subst 13445 13450 13447 13485 13490
subst 13445 13447 13426 13448 13491
refl 13441
law 13493
subst 13444 13440 13426 13492 13494
+ 13386 1
+ 509 13486
= 13496 13497
spec 13477 13368 13478
spec 13498 51 13499
subst 13425 13441 13427 13495 13500
subst 13425 13427 13417 13439 13501
refl 13421
law 13503
subst 13424 13420 13417 13502 13504
+ 13387 1
+ 5 13496
= 13506 13507
spec 22 13369 10076
spec 13508 51 13509
subst 13416 13421 13418 13505 13510
subst 13416 13418 13408 13419 13511
refl 13412
law 13513
subst 13415 13411 13408 13512 13514
+ 13388 1
+ 5 13506
= 13516 13517
spec 22 13370 10076
spec 13518 51 13519
subst 13407 13412 13409 13515 13520
subst 13407 13409 13399 13410 13521
refl 13403
law 13523
subst 13406 13402 13399 13522 13524
+ 13389 1
+ 5 13516
= 13526 13527
spec 22 13371 10076
spec 13528 51 13529
subst 13398 13403 13400 13525 13530
subst 13398 13400 13373 13401 13531
refl 13394
law 13533
subst 13397 13393 13373 13532 13534
+ 13390 1
+ 51 13526
= 13536 13537
spec 12076 13372 12077
spec 13538 51 13539
subst 13392 13394 13374 13535 13540
s 13373
= 1 13391
+ 13373 0
s 13544
+ 13390 0
s 13546
= 13547 193
add0 13373
law 13549
refl 13545
law 13551
subst 13548 13544 13373 13550 13552
addS 13373 0
law 13554
subst 13392 13545 13542 13553 13555
refl 13383
law 13557
subst 13543 13383 13542 13556 13558
= 13380 193
= 13379 1
+ 1 13358
+ 1 13562
+ 51 13563
* 233 13564
+ 5 509
+ 5 13566
+ 51 13567
* 2487 13568
= 13569 1
+ 1 13368
+ 13564 13571
+ 5 13385
+ 13568 13573
= 13574 1
+ 13563 13571
+ 51 13576
+ 13567 13573
+ 51 13578
= 13579 233
= 13578 1
+ 13562 13571
+ 1 13582
+ 13566 13573
+ 5 13584
= 13585 8
= 13584 1
+ 13358 13571
+ 1 13588
+ 509 13573
+ 5 13590
= 13591 8
+ 509 8
+ 5 13429
= 13593 13594
spec 13436 1 13437
spec 13595 13368 13596
refl 13589
law 13598
subst 13592 13588 13370 13597 13599
+ 13566 1
= 13601 13594
spec 22 13358 10076
spec 13602 13571 13603
subst 13587 13589 13371 13600 13604
refl 13583
law 13606
subst 13586 13582 13371 13605 13607
+ 13567 1
+ 5 13601
= 13609 13610
spec 22 13562 10076
spec 13611 13571 13612
subst 13581 13583 13372 13608 13613
refl 13577
law 13615
subst 13580 13576 13372 13614 13616
+ 13568 1
+ 51 13609
= 13618 13619
spec 12076 13563 12077
spec 13620 13571 13621
subst 13575 13577 13373 13617 13622
* 51 13564
* 1 13564
+ 13624 13625
* 51 13568
* 5 13568
+ 13627 13628
= 13629 1
+ 13564 13625
+ 13568 13628
= 13632 13618
= 13628 1
* 1 13563
+ 52 13635
* 5 13567
+ 10127 13637
= 13638 1
+ 1 13635
+ 5 13637
= 13641 8
= 13637 1
* 1 13562
+ 13358 13644
* 5 13566
+ 509 13646
= 13647 13429
* 5 8
+ 509 59
= 13649 13650
spec 73 1 10180
spec 13651 13358 13652
refl 13645
law 13654
subst 13648 13644 13367 13653 13655
spec 13651 13562 13652
subst 13643 13645 13368 13656 13657
refl 13640
law 13659
subst 13642 13635 13368 13658 13660
+ 1 13637
= 13638 13662
refl 13636
law 13664
subst 13663 52 1 10188 13665
subst 13639 13640 13571 13661 13666
spec 10195 13563 10196
subst 13634 13636 13571 13667 13668
refl 13631
law 13670
subst 13633 13625 13571 13669 13671
+ 1 13628
= 13629 13673
= 13627 1
* 51 13563
+ 12197 13676
* 51 13567
+ 12197 13678
= 13679 1
+ 51 13676
+ 51 13678
= 13682 233
= 13678 1
* 51 13562
+ 55 13685
* 51 13566
+ 245 13687
= 13688 1
+ 1 13685
+ 5 13687
= 13691 8
= 13687 1
* 51 13358
+ 55 13694
* 51 509
+ 245 13696
= 13697 1
+ 1 13694
+ 5 13696
= 13700 8
spec 56 13358 1736
refl 13699
law 13703
subst 13701 13694 13358 13702 13704
+ 1 13696
= 13697 13706
refl 13695
law 13708
subst 13707 55 1 1831 13709
subst 13698 13699 13562 13705 13710
spec 11518 1 11519
spec 11517 13358 13712
subst 13693 13695 13562 13711 13713
refl 13690
law 13715
subst 13692 13685 13562 13714 13716
+ 1 13687
= 13688 13718
refl 13686
law 13720
subst 13719 55 1 1831 13721
subst 13689 13690 13563 13717 13722
spec 11517 13562 13712
subst 13684 13686 13563 13723 13724
refl 13681
law 13726
subst 13683 13676 13563 13725 13727
+ 1 13678
= 13679 13729
refl 13677
law 13731
subst 13730 12197 51 12212 13732
subst 13680 13681 13564 13728 13733
spec 12219 13563 12220
subst 13675 13677 13564 13734 13735
refl 13626
law 13737
subst 13674 13624 13564 13736 13738
subst 13630 13631 13572 13672 13739
spec 2491 1 2492
spec 2490 13564 13741
subst 13570 13626 13572 13740 13742
subst 13570 13572 13373 13623 13743
* 233 13375
* 2487 13378
= 13746 2488
= 13378 1
* 233 233
* 2487 2487
= 13750 1
+ 233 13562
spec 12075 13562 12655
* 1 233
+ 12217 13754
* 51 2487
* 5 2487
+ 13756 13757
= 13758 1
+ 233 13754
+ 2487 13757
= 13761 12074
= 13757 1
+ 52 13358
+ 10127 509
+ 1 509
= 13765 13766
refl 13764
law 13768
subst 13767 52 1 10188 13769
spec 10195 1 10196
subst 13763 13764 13562 13770 13771
refl 13760
law 13773
subst 13762 13754 13562 13772 13774
+ 1 13757
= 13758 13776
= 13756 1
+ 12197 245
= 13779 1
+ 51 55
+ 51 245
= 13782 233
refl 13781
law 13784
subst 13783 55 1 1831 13785
+ 1 245
= 13779 13787
refl 12218
law 13789
subst 13788 12197 51 12212 13790
subst 13780 13781 233 13786 13791
spec 12219 1 12220
subst 13778 12218 233 13792 13793
refl 13755
law 13795
subst 13777 12217 233 13794 13796
subst 13759 13760 13752 13775 13797
spec 2490 233 13741
subst 13751 13755 13752 13798 13799
subst 13751 13752 13564 13753 13800
* 233 193
* 2487 6
= 13803 2488
refl 13802
law 13805
subst 13804 193 233 2143 13806
* 1 6
= 13378 13808
refl 13375
law 13810
subst 13809 193 233 2143 13811
subst 13748 13802 13749 13807 13812
subst 13748 13749 13564 13801 13813
refl 13745
law 13815
subst 13747 13375 13564 13814 13816
* 1 13378
= 13379 13818
refl 13376
law 13820
subst 13819 193 233 2143 13821
subst 13561 13745 13565 13817 13822
subst 13561 13565 13373 13744 13823
refl 13377
law 13825
subst 13560 13376 13373 13824 13826
subst 13382 13542 13383 13559 13827
subst 13382 13383 13374 13541 13828
subst 13381 13377 13374 13829 13826
+ 51 233
+ 51 13562
* 13831 13832
+ 51 2487
+ 51 13566
* 13834 13835
= 13836 1
+ 1 13571
+ 51 13838
+ 13832 13839
+ 5 13573
+ 51 13841
+ 13835 13842
= 13843 1
+ 13562 13839
+ 51 13845
+ 13566 13842
+ 51 13847
= 13848 233
= 13847 1
+ 13358 13839
+ 1 13851
+ 509 13842
+ 5 13853
= 13854 8
= 13853 1
+ 13358 13838
+ 51 13857
+ 509 13841
+ 51 13859
= 13860 233
= 13859 1
spec 13595 13571 13596
subst 13862 13589 13371 13600 13863
refl 13858
law 13865
subst 13861 13857 13371 13864 13866
spec 13431 13838 13438
subst 13856 13858 13399 13867 13868
refl 13852
law 13870
subst 13855 13851 13399 13869 13871
spec 13602 13839 13603
subst 13850 13852 13400 13872 13873
subst 13850 13400 13373 13401 13874
refl 13846
law 13876
subst 13849 13845 13373 13875 13877
+ 13835 1
+ 51 13601
= 13879 13880
spec 12076 13562 12077
spec 13881 13839 13882
subst 13844 13846 13374 13878 13883
* 51 13832
* 233 13832
+ 13885 13886
* 51 13835
* 2487 13835
+ 13888 13889
= 13890 1
+ 13832 13886
+ 13835 13889
= 13893 13879
= 13889 1
+ 1 13367
+ 13832 13896
+ 5 13384
+ 13835 13898
= 13899 1
+ 13562 13896
+ 51 13901
+ 13566 13898
+ 51 13903
= 13904 233
= 13903 1
+ 13358 13896
+ 1 13907
+ 509 13898
+ 5 13909
= 13910 8
spec 13595 13367 13596
refl 13908
law 13913
subst 13911 13907 13571 13912 13914
spec 13602 13896 13603
subst 13906 13908 13838 13915 13916
refl 13902
law 13918
subst 13905 13901 13838 13917 13919
spec 13881 13896 13882
subst 13900 13902 13839 13920 13921
* 1 13832
+ 13885 13923
* 5 13835
+ 13888 13925
= 13926 1
+ 13832 13923
+ 13835 13925
= 13929 13879
= 13925 1
+ 52 13644
+ 10127 13646
= 13933 1
+ 1 13644
+ 5 13646
= 13936 8
refl 13935
law 13938
subst 13937 13644 13367 13653 13939
+ 1 13646
= 13933 13941
refl 13932
law 13943
subst 13942 52 1 10188 13944
subst 13934 13935 13896 13940 13945
spec 10195 13562 10196
subst 13931 13932 13896 13946 13947
refl 13928
law 13949
subst 13930 13923 13896 13948 13950
+ 1 13925
= 13926 13952
= 13888 1
+ 12197 13685
+ 12197 13687
= 13956 1
+ 51 13685
+ 51 13687
= 13959 233
refl 13958
law 13961
subst 13960 13685 13562 13714 13962
= 13956 13718
refl 13955
law 13965
subst 13964 12197 51 12212 13966
subst 13957 13958 13832 13963 13967
spec 12219 13562 12220
subst 13954 13955 13832 13968 13969
refl 13924
law 13971
subst 13953 13885 13832 13970 13972
subst 13927 13928 13897 13951 13973
spec 2490 13832 13741
subst 13895 13924 13897 13974 13975
subst 13895 13897 13839 13922 13976
refl 13892
law 13978
subst 13894 13886 13839 13977 13979
+ 1 13889
= 13890 13981
refl 13887
law 13983
subst 13982 13885 13832 13970 13984
subst 13891 13892 13840 13980 13985
* 13834 1
+ 55 2488
= 13987 13988
spec 2491 233 2492
spec 13989 13832 13990
subst 13837 13887 13840 13986 13991
subst 13837 13840 13374 13884 13992
* 193 1
s 13994
* 13831 13995
* 13834 13364
= 13997 13987
= 13364 1
+ 13562 51
+ 13566 51
= 14001 1
+ 51 13358
+ 1 14003
spec 11550 13358 11552
+ 13358 51
+ 1 14006
+ 509 51
+ 5 14008
= 14009 8
= 13429 13766
spec 15 13358 1736
spec 14011 51 14012
refl 14007
law 14014
subst 14010 14006 14003 14013 14015
spec 13602 51 13603
subst 14002 14007 14004 14016 14017
subst 14002 14004 13832 14005 14018
s 13562
= 1 14001
+ 13562 0
s 14022
+ 13566 0
s 14024
= 14025 193
add0 13562
law 14027
refl 14023
law 14029
subst 14026 14022 13562 14028 14030
addS 13562 0
law 14032
subst 14002 14023 14020 14031 14033
refl 14000
law 14035
subst 14021 14000 14020 14034 14036
= 13364 193
= 13363 1
* 233 1
* 2487 5
= 14041 1
+ 55 13358
+ 245 509
= 14044 13766
refl 14043
law 14046
subst 14045 55 1 1831 14047
spec 2490 1 13741
subst 14042 14043 13562 14048 14049
= 13363 64
refl 13994
law 14052
subst 14051 193 233 2143 14053
subst 14039 14040 13562 14050 14054
refl 13995
law 14056
subst 14038 13994 13562 14055 14057
subst 13999 14020 14000 14037 14058
subst 13999 14000 13832 14019 14059
refl 13996
law 14061
subst 13998 13995 13832 14060 14062
* 1 13364
= 13365 14064
s 193
= 7013 1
+ 233 51
+ 2487 51
= 14069 1
+ 51 2114
+ 51 2117
= 14072 233
refl 14071
law 14074
subst 14073 2114 233 2116 14075
spec 12075 51 12655
subst 14070 14071 13831 14076 14077
s 233
= 1 14069
+ 233 0
s 14081
+ 2487 0
s 14083
= 14084 193
add0 233
law 14086
refl 14082
law 14088
subst 14085 14081 233 14087 14089
addS 233 0
law 14091
subst 14070 14082 14079 14090 14092
refl 14068
law 14094
subst 14080 14068 14079 14093 14095
= 7013 193
refl 14066
law 14098
subst 14097 193 233 2143 14099
subst 14067 14079 14068 14096 14100
subst 14067 14068 13831 14078 14101
* 14066 13995
refl 14103
law 14104
subst 14065 14066 13831 14102 14105
subst 13366 13996 13833 14063 14106
subst 13366 13833 13374 13993 14107
subst 13366 13374 13377 13830 14108
subst 13361 193 5 13362 14109
mp 13354 13355 14110
intro 14111
mp 13351 1736 14112
intro 14113
gen 14114
mp 196 13344 14115
intro 14116
dne 14117
intro 14118
gen 14119
mp 517 13342 14120
intro 14121
spec 198 1 1736
mp 369 4115 1736
mp 3314 14124 4125
intro 14125
mp 192 14123 14126
intro 14127
gen 14128
mp 508 14122 14129
intro 14130
imp 495 89
all 14132
= 8726 17
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 775 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
* 193 5
spec 485 14144 1736
spec 14143 17 14145
imp 783 89
all 14147
imp 14148 89
spec 14147 1 1736
imp 8733 783
* 546 1
+ 14152 5
= 14153 260
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 6496 14158
imp 14159 89
imp 14160 6505
all 14161
= 488 683
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 270 14167
imp 14168 89
= 683 272
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 270 14174
imp 14175 89
imp 14169 14176
all 14177
all 14178
spec 499 112 1736
spec 14179 17 14180
spec 14162 5 14181
spec 14151 1 14182
mp 495 14183 1736
mp 279 14150 14184
intro 14185
mp 14149 1736 14186
intro 14187
gen 14188
mp 14133 14146 14189
intro 14190
dne 14191
gen 14192
gen 14193
gen 14194
mp 506 14131 14195
intro 14196
mp 494 1736 8872
intro 14198
dne 14199
mp 270 1736 14200
mp 492 1736 1736
intro 14202
intro 14203
mp 494 1736 14204
intro 14205
dne 14206
spec 629 1 1736
= 389 1
= 1 8885
subst 14210 488 127 1736 8896
subst 14209 488 272 8897 14211
mp 273 14208 14212
intro 14213
mp 631 1736 14214
intro 14215
gen 14216
mp 491 14207 14217
intro 14218
dne 14219
mp 276 14201 14220
intro 14221
intro 14222
gen 14223
gen 14224
gen 14225
gen 14226
mp 500 14197 14227
intro 14228
= 474 168
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 472 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 484 14239
all 14240
= 7 168
imp 14242 89
all 14243
imp 14244 89
+ 13345 5
= 14246 0
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 14245 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
ind 484
+ 58 0
= 14258 0
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 425 14263
imp 14264 89
spec 14254 0 1736
mp 425 1736 12599
* 193 0
+ 14268 0
= 14269 0
spec 14260 0 1736
* 6 0
+ 14272 0
= 14273 1
mul0 193
law 14275
add0 14268
law 14277
subst 14274 14268 0 14276 14278
mp 14270 14271 14279
intro 14280
mp 14262 14267 14281
intro 14282
mp 14265 14266 14283
intro 14284
mp 14256 14257 14285
+ 730 5
= 14287 304
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 11705 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
mp 478 1736 1736
intro 14298
intro 14299
mp 480 1736 14300
intro 14301
dne 14302
+ 8933 5
= 14304 306
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 11792 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
= 6 304
imp 14315 89
= 6710 306
imp 14317 89
all 14318
imp 14319 89
+ 730 168
= 14321 304
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
spec 14312 6 1736
imp 12632 89
= 6715 5
imp 14331 89
all 14332
imp 14333 89
imp 14330 14334
imp 2099 14335
spec 210 6 1736
spec 14336 304 14337
mp 8064 14338 1736
mp 14316 14339 1736
mp 14320 1736 14340
+ 473 6
= 14342 168
spec 14323 1 1736
+ 307 168
= 14345 1
s 474
s 8918
= 14348 193
refl 14347
law 14350
subst 14349 474 17 1736 14351
addS 473 5
law 14353
subst 14346 14347 168 14352 14354
mp 14343 14344 14355
intro 14356
mp 14325 14341 14357
intro 14358
mp 14328 14329 14359
intro 14360
mp 14314 1736 14361
intro 14362
+ 730 0
= 14364 304
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 9650 14369
imp 14370 89
spec 14312 0 1736
spec 425 112 1736
mp 9650 1736 14373
* 304 193
+ 14375 0
= 14376 168
spec 14366 193 1736
+ 9350 0
= 14379 1
+ 473 304
= 9196 1
+ 64 1
+ 64 168
= 14383 14384
= 1 306
= 1 168
refl 6
law 14388
subst 14387 6 304 1736 14389
refl 304
law 14391
subst 14386 304 6 14390 14392
+ 58 6
refl 14394
law 14395
subst 14385 6 304 14393 14396
subst 14382 14342 168 14355 14397
mulS 304 1
law 14399
add0 14375
law 14401
subst 14380 14375 14381 14400 14402
subst 14380 14381 168 14398 14403
mp 14377 14378 14404
intro 14405
mp 14368 14374 14406
intro 14407
mp 14371 14372 14408
intro 14409
mp 14314 1736 14410
intro 14411
mp 14316 14363 14412
intro 14413
dne 14414
mp 14314 1736 14415
intro 14416
gen 14417
mp 477 14303 14418
intro 14419
dne 14420
intro 14421
mp 480 1736 9087
intro 14423
dne 14424
mp 472 14422 14425
mp 14297 1736 14426
intro 14427
gen 14428
mp 483 1736 14429
intro 14430
dne 14431
intro 14432
gen 14433
mp 14241 14286 14434
gen 14435
mp 486 14229 14436
intro 14437
= 8 304
imp 14439 89
all 14440
imp 14441 89
imp 14442 454
imp 369 14443
all 14444
imp 14445 458
imp 14446 89
imp 14447 89
imp 369 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 466 14453
all 14454
imp 1392 454
imp 369 14456
all 14457
imp 14458 200
imp 14459 89
imp 14460 89
imp 369 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
ind 466
= 59 168
imp 14468 89
all 14469
imp 14470 89
imp 1392 14471
imp 369 14472
all 14473
imp 102 89
imp 14474 14475
imp 14476 89
imp 14477 89
imp 425 14478
imp 14479 89
spec 14464 193 1736
spec 2058 1 2059
spec 2057 0 14482
mp 369 14483 1736
mp 1392 14484 1736
mp 1388 2616 14485
intro 14486
dne 14487
intro 14488
intro 14489
gen 14490
mp 14474 1736 14491
mp 102 14492 8708
intro 14493
mp 14477 14267 14494
intro 14495
mp 14480 14481 14496
intro 14497
mp 14466 14467 14498
= 8 306
imp 14500 89
all 14501
imp 14502 89
imp 14503 454
imp 369 14504
all 14505
imp 794 89
imp 14506 14507
imp 14508 89
imp 14509 89
imp 369 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
* 5 168
= 233 14516
imp 14517 89
all 14518
imp 14519 89
* 17 304
= 59 14521
imp 14522 89
all 14523
imp 14524 89
imp 14442 14525
imp 369 14526
all 14527
= 113 14516
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14528 14533
imp 14534 89
imp 14535 89
imp 14520 14536
imp 14537 89
spec 14513 13808 1736
= 233 168
imp 14540 89
all 14541
imp 14542 89
spec 432 6 4251
mp 369 14544 1736
spec 425 5 1736
mp 14543 14545 14546
mp 14520 1736 14547
imp 14387 89
= 70 112
imp 14550 89
all 14551
imp 14552 89
= 70 148
imp 14554 89
all 14555
imp 14556 89
imp 14553 14557
spec 446 1 1736
spec 445 5 14559
spec 14558 168 14560
imp 533 581
imp 369 14562
spec 14563 1 1736
mp 369 14564 1736
spec 448 17 11912
spec 209 168 11910
mp 14442 14567 1736
mp 14549 14568 1736
mp 472 14566 14569
mp 337 14565 14570
mp 454 14561 14571
mp 14525 1736 14572
intro 14573
= 64 14516
spec 14523 5 1736
= 2095 14521
subst 3342 1 168 1736 3412
* 1 304
= 473 14579
spec 66 168 1736
spec 14580 5 14581
subst 14577 168 1 14578 14582
mp 14575 14576 14583
intro 14584
mp 14525 1736 14585
intro 14586
mp 14549 14574 14587
intro 14588
dne 14589
intro 14590
intro 14591
gen 14592
mp 14528 1736 14593
= 8 14516
imp 14595 89
all 14596
imp 14597 89
spec 7853 1 7854
spec 9591 13808 14599
mp 121 14600 1736
spec 375 1 1736
spec 374 6 14602
mp 14543 14603 14546
mp 14598 14601 14604
mp 14532 14594 14605
intro 14606
mp 14535 14548 14607
intro 14608
mp 14538 14539 14609
intro 14610
intro 14611
mp 121 1736 1736
intro 14613
intro 14614
mp 459 1736 14615
intro 14616
dne 14617
mp 121 14612 14618
intro 14619
mp 457 1736 1736
intro 14621
intro 14622
mp 459 1736 14623
intro 14624
dne 14625
mp 457 14620 14626
intro 14627
mp 460 1736 1736
intro 14629
intro 14630
mp 462 1736 14631
intro 14632
dne 14633
mp 460 14628 14634
intro 14635
mp 462 1736 8021
intro 14637
dne 14638
mp 369 14636 14639
intro 14640
mp 463 14641 1736
mp 14515 1736 14642
intro 14643
gen 14644
mp 465 1736 14645
intro 14646
dne 14647
intro 14648
gen 14649
mp 14455 14499 14650
gen 14651
mp 468 14438 14652
intro 14653
+ 5151 1
= 14655 2117
imp 14656 89
all 14657
imp 14658 89
= 5202 18
imp 14660 89
all 14661
imp 14662 89
imp 14663 9589
all 14664
spec 166 5 1736
spec 14665 1 14666
spec 164 51 14667
= 169 2117
imp 14669 89
all 14670
imp 14671 89
= 14655 168
imp 14673 89
all 14674
imp 14675 89
+ 2498 1
= 14677 304
imp 14678 89
all 14679
imp 14680 89
= 14677 5
imp 14682 89
all 14683
imp 14684 89
imp 2099 14685
imp 14681 14686
+ 2503 1
= 14688 17
imp 14689 89
all 14690
imp 14691 89
= 14688 5
imp 14693 89
all 14694
imp 14695 89
imp 108 14696
imp 14692 14697
all 14698
spec 125 2117 1736
spec 14699 6 14700
spec 14687 2114 14701
= 2117 6
imp 12635 14685
spec 110 2117 1736
spec 14704 6 14705
subst 14387 6 2487 12648 14389
subst 12635 2487 6 14707 12633
mp 14703 14706 14708
mp 14676 14702 14709
= 7 2117
imp 14711 89
all 14712
imp 14713 89
= 305 168
imp 14715 89
all 14716
imp 14717 89
imp 186 2099
imp 14718 14719
spec 5960 193 5961
spec 14720 2114 14721
mp 173 14722 1736
= 193 2114
spec 2109 2114 2110
subst 2118 2114 233 2116 2134
subst 2108 233 2114 14726 2143
mp 14724 14725 14727
mp 14714 14723 14728
mp 14672 14710 14729
mp 14659 14668 14730
intro 14731
gen 14732
gen 14733
mp 450 14654 14734
intro 14735
= 2322 518
imp 14737 89
all 14738
imp 14739 89
* 112 64
= 14741 69
spec 14738 64 1736
* 127 10758
= 14744 1
* 435 5
* 2183 17
= 14747 2095
refl 14746
law 14749
subst 14748 435 17 1736 14750
= 1 14747
spec 5069 5 5075
subst 14752 14746 14741 14753 14750
subst 14745 14746 69 14751 14754
mp 14742 14743 14755
intro 14756
mp 14740 1736 14757
intro 14758
gen 14759
mp 438 1736 14760
intro 14761
dne 14762
intro 14763
gen 14764
gen 14765
gen 14766
mp 447 14736 14767
intro 14768
+ 12197 1
= 14770 69
imp 14771 89
all 14772
imp 14773 89
= 233 12197
imp 14775 89
all 14776
imp 14777 89
= 14770 5
imp 14779 89
all 14780
imp 14781 89
imp 14782 369
imp 14778 14783
spec 2058 12197 2059
spec 14784 59 14785
= 51 12197
= 51 1
imp 14788 369
spec 110 51 1736
spec 14789 12197 14790
= 1 12197
refl 12197
law 14793
subst 14792 12197 51 12212 14794
mp 14787 14791 14795
mp 14778 14786 14796
= 14770 148
imp 14798 89
all 14799
imp 14800 89
imp 369 14801
imp 658 14802
= 9661 2183
imp 14804 89
all 14805
imp 14806 89
imp 108 14807
imp 529 14808
all 14809
spec 9676 5 9677
spec 14810 51 14811
spec 14803 1 14812
mp 237 14813 1736
mp 369 14814 1736
mp 14774 14797 14815
intro 14816
intro 14817
gen 14818
gen 14819
mp 434 14769 14820
intro 14821
imp 97 425
spec 175 0 1736
spec 14823 1 14824
mp 97 14825 11687
gen 14826
mp 426 14822 14827
intro 14828
= 51 252
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 250 14834
imp 14835 89
= 51 272
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 270 14841
imp 14842 89
s 338
+ 14844 1
= 14845 286
imp 14846 89
all 14847
imp 14848 89
+ 291 338
= 51 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
imp 14843 14857
imp 388 14858
all 14859
all 14860
imp 14836 89
imp 14861 14862
imp 14863 89
imp 14864 89
imp 14836 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
spec 418 51 1736
s 12197
= 228 14872
imp 14873 89
all 14874
imp 14875 89
* 1 14872
+ 14877 51
= 51 14878
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 14876 14883
imp 14884 89
* 168 51
s 14886
= 7 14887
imp 14888 89
all 14889
imp 14890 89
* 1 14887
+ 14892 5
= 51 14893
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 14891 14898
imp 14899 89
+ 2332 1
* 284 51
s 14902
= 14901 14903
imp 14904 89
all 14905
imp 14906 89
* 1 14903
+ 14908 1393
= 51 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14907 14914
imp 14915 89
imp 14900 14916
imp 388 14917
all 14918
all 14919
imp 14885 89
imp 14920 14921
imp 14922 89
imp 14923 89
imp 14885 14924
imp 14925 89
spec 14868 51 1736
+ 227 0
= 14928 14872
spec 14874 0 1736
= 14928 1
+ 51 51
= 1 14872
= 14872 1
= 1 14932
= 14932 1
+ 51 0
s 14937
= 14938 193
add0 51
law 14940
refl 14938
law 14942
subst 14939 14937 51 14941 14943
addS 51 0
law 14945
subst 14936 14938 227 14944 14946
refl 14932
law 14948
subst 14935 14932 227 14947 14949
= 14872 193
refl 14872
law 14952
subst 14951 12197 51 12212 14953
subst 14934 227 14932 14950 14954
subst 14933 14872 14932 14955 14953
+ 14932 0
add0 14932
law 14958
= 14928 2120
refl 14928
law 14961
subst 14960 227 14932 14950 14962
subst 14931 14957 14932 14959 14963
subst 14931 14932 14872 14956 14964
mp 14929 14930 14965
intro 14966
mp 14876 1736 14967
* 0 14872
+ 14969 51
= 51 14970
spec 14880 0 1736
= 1 14970
= 14970 1
+ 0 51
spec 3 51 1736
= 14970 2114
= 14969 1
* 0 14932
spec 49 14932 1736
= 14969 48
refl 14969
law 14982
subst 14981 14872 14932 14955 14983
subst 14978 14979 0 14980 14984
refl 14970
law 14986
subst 14977 14969 0 14985 14987
subst 14974 14975 51 14976 14988
subst 14973 14970 51 14989 14987
mp 14971 14972 14990
intro 14991
mp 14882 14968 14992
intro 14993
mp 14885 1736 14994
mp 14920 1736 8120
mp 14885 14996 14994
intro 14997
mp 14923 14995 14998
intro 14999
mp 14926 14927 15000
intro 15001
mp 14870 14871 15002
intro 15003
gen 15004
mp 421 14829 15005
intro 15006
= 2147 17
imp 15008 89
all 15009
imp 15010 89
= 113 148
imp 15012 89
all 15013
imp 15014 89
= 128 146
imp 15016 89
all 15017
imp 15018 89
imp 2163 794
imp 15019 15020
spec 7853 70 7854
spec 15021 5 15022
= 128 2183
imp 15024 89
all 15025
imp 15026 89
imp 369 15027
spec 375 17 1736
spec 15028 1 15029
spec 3317 1 3318
mp 97 15031 11687
subst 191 0 1 1736 3323
mp 191 1736 15033
intro 15034
mp 3315 15032 15035
mp 369 15030 15036
mp 15015 15023 15037
spec 2219 5 2220
mp 377 15039 1736
mp 15011 15038 15040
intro 15041
* 17 0
mul0 17
law 15044
= 148 435
refl 70
law 15047
subst 15046 1 0 1736 15048
subst 2218 15043 0 15045 15049
= 1 148
subst 15051 70 5 1736 15048
subst 2665 70 0 15050 15052
mp 243 1736 15053
intro 15054
mp 192 15042 15055
mp 117 1736 15056
intro 15057
gen 15058
mp 379 1736 15059
intro 15060
dne 15061
intro 15062
intro 15063
gen 15064
gen 15065
mp 384 15007 15066
intro 15067
+ 10130 1
= 15069 69
imp 15070 89
all 15071
imp 15072 89
= 25 10130
imp 15074 89
all 15075
imp 15076 89
= 113 10938
imp 15078 89
all 15079
imp 15080 89
+ 10938 1
= 15082 5
imp 15083 89
all 15084
imp 15085 89
imp 15086 121
imp 15081 15087
spec 9592 10127 9593
spec 15088 59 15089
= 5 10127
imp 2665 121
spec 110 5 1736
spec 15092 10127 15093
= 1 10130
refl 10127
law 15096
subst 15095 10127 5 4873 15097
mp 15091 15094 15098
mp 15077 15090 15099
= 15082 148
imp 15101 89
all 15102
imp 15103 89
imp 369 15104
imp 11727 15105
= 147 2183
imp 15107 89
all 15108
imp 15109 89
imp 108 15110
imp 9642 15111
all 15112
= 1277 112
imp 15114 89
all 15115
imp 15116 89
* 389 17
+ 15118 1
= 15119 148
imp 15120 89
all 15121
imp 15122 89
imp 108 15123
imp 15117 15124
all 15125
all 15126
spec 157 5 1736
spec 15127 5 15128
spec 15113 51 15129
spec 15106 1 15130
mp 8056 15131 8058
mp 369 15132 1736
mp 15073 15100 15133
intro 15134
gen 15135
gen 15136
mp 376 15068 15137
intro 15138
mp 356 1736 1736
intro 15140
intro 15141
mp 358 1736 15142
intro 15143
dne 15144
mp 353 1736 1736
intro 15146
intro 15147
mp 355 15145 15148
intro 15149
dne 15150
mp 232 15151 1736
mp 237 15152 1736
intro 15153
intro 15154
intro 15155
gen 15156
gen 15157
gen 15158
mp 365 15139 15159
intro 15160
mp 186 1736 9429
intro 15162
dne 15163
intro 15164
gen 15165
gen 15166
mp 226 15161 15167
intro 15168
imp 3342 89
spec 209 5 11910
imp 458 337
spec 206 5 1736
spec 15172 1 15173
mp 200 15174 1736
mp 204 15171 15175
spec 15092 1 15093
subst 3342 1 5 1736 3412
mp 104 15177 15178
mp 108 1736 15179
intro 15180
mp 15170 15176 15181
intro 15182
gen 15183
gen 15184
mp 222 15169 15185
intro 15186
spec 5960 1 5961
spec 2101 5 15188
spec 6994 1 6995
mp 108 15190 1736
mp 187 15191 1736
mp 186 15189 15192
mp 204 15193 1736
mp 8101 8102 15194
intro 15195
dne 15196
intro 15197
intro 15198
gen 15199
gen 15200
mp 215 15187 15201
intro 15202
mp 192 14123 1736
spec 1485 1 1736
+ 306 5
= 15206 1
= 1 133
refl 135
law 15209
subst 15208 135 17 1736 15210
subst 5640 17 135 15211 5648
= 15206 128
+ 51 5152
+ 112 193
+ 127 6
= 1 15216
= 15216 1
+ 127 2487
= 15219 1
+ 51 5201
= 15221 233
spec 2500 1 2501
refl 5181
law 15224
subst 15222 113 5152 15223 15225
+ 127 233
+ 51 128
= 15227 15228
spec 10523 51 10524
spec 15229 1 15230
subst 15220 5181 15214 15226 15231
= 15216 128
refl 15215
law 15234
subst 15233 193 233 2143 15235
subst 15218 5180 15214 15232 15236
subst 15217 15215 15214 15237 15235
+ 2463 1
+ 2465 5
= 15240 1
+ 2465 1
= 15242 15228
spec 12076 112 12077
spec 15243 1 15244
subst 15241 5181 15214 15226 15245
= 15206 13
refl 305
law 15248
subst 15247 304 2463 2522 15249
subst 15207 15239 15214 15246 15250
subst 15207 15214 15215 15238 15251
subst 15213 193 5 13362 15252
subst 15207 135 17 15212 15253
mp 1356 15205 15254
intro 15255
mp 1487 1736 15256
intro 15257
gen 15258
mp 196 15204 15259
intro 15260
dne 15261
mp 1359 1736 15262
intro 15263
= 112 113
subst 15265 0 1 4125 4911
subst 2626 25 5 1736 15266
mp 37 1736 15267
intro 15268
dne 15269
mp 1359 1736 15270
intro 15271
mp 192 15264 15272
intro 15273
dne 15274
mp 1359 1736 15275
intro 15276
gen 15277
mp 107 1736 15278
intro 15279
dne 15280
intro 15281
intro 15282
gen 15283
gen 15284
mp 211 15203 15285
intro 15286
= 8 168
imp 15288 89
all 15289
imp 15290 89
imp 223 15291
all 15292
imp 206 15293
all 15294
imp 97 89
imp 15296 1392
all 15297
ind 206
mp 97 1736 11687
intro 15300
dne 15301
intro 15302
gen 15303
mp 15298 15299 15304
= 25 304
imp 15306 89
all 15307
imp 15308 89
spec 175 1 1736
spec 174 17 15310
imp 14507 533
spec 15312 1 1736
= 722 6
imp 15314 89
all 15315
imp 15316 89
imp 794 15317
spec 175 17 1736
spec 15318 1 15319
mp 121 15320 1736
subst 1363 193 5 13362 15321
mp 1359 1736 15322
intro 15323
mp 458 15313 15324
mp 337 15311 15325
subst 14503 193 5 13362 15326
mp 15309 1736 15327
intro 15328
gen 15329
mp 196 15204 15330
intro 15331
dne 15332
mp 15291 1736 15333
intro 15334
spec 97 6 1736
subst 14442 0 1 4125 15336
mp 15291 1736 15337
intro 15338
mp 192 15335 15339
intro 15340
dne 15341
intro 15342
gen 15343
intro 15344
gen 15345
mp 15295 15305 15346
mp 207 15287 15347
intro 15348
= 193 0
imp 15350 89
= 6 193
imp 15352 89
all 15353
imp 15354 89
imp 15351 15355
imp 198 15356
all 15357
imp 1379 89
= 0 193
imp 15360 89
all 15361
imp 15362 89
imp 15359 15363
ind 198
mp 1379 1736 3323
intro 15366
dne 15367
intro 15368
mp 15364 15365 15369
= 193 193
spec 15353 1 1736
refl 193
law 15373
mp 15371 15372 15374
intro 15375
intro 15376
intro 15377
gen 15378
mp 15358 15370 15379
mp 199 15349 15380
intro 15381
mp 186 15189 1736
spec 110 1 1736
spec 109 5 15384
subst 4241 5 1 1736 4249
mp 3342 15385 15386
mp 204 15383 15387
mp 8101 8102 15388
intro 15389
intro 15390
gen 15391
gen 15392
mp 190 15382 15393
intro 15394
nz 1
law 15396
+ 5 193
= 15398 2122
+ 1 6
= 15400 2120
= 6 0
imp 15401 15402
+ 1 168
= 15404 13
= 168 5
imp 15405 15406
all 15407
spec 46 193 1736
spec 15408 0 15409
spec 15403 5 15410
+ 17 6
= 15412 1
= 1 4905
refl 2122
law 15415
subst 15414 2122 5 12638 15416
subst 12617 5 2122 15417 1736
+ 17 2487
= 15419 1
+ 17 233
= 15421 12626
spec 10367 51 10368
spec 15422 1 15423
subst 15420 11549 12614 12624 15424
= 15412 25
refl 15398
law 15427
subst 15426 193 233 2143 15428
subst 15413 11548 12614 15425 15429
subst 15413 12614 7 12653 15430
subst 15413 7 2122 15418 15431
mp 15399 15411 15432
mp 15350 15397 15433
mp 89 1736 15434
intro 15435
gen 15436
mp 179 1736 15437
intro 15438
dne 15439
intro 15440
gen 15441
mp 182 15395 15442
intro 15443
spec 14716 1 1736
+ 304 5
= 15446 193
= 1 135
refl 25
law 15449
subst 15448 25 5 1736 15450
subst 4241 5 25 15451 4249
= 15446 1
+ 51 42
s 25
s 135
= 1 15456
= 15456 1
+ 42 51
+ 5 112
+ 15460 51
= 15461 1
+ 1 5124
spec 11550 17 11552
+ 1 5151
+ 5 2498
= 15466 8
refl 15465
law 15468
subst 15467 5151 5124 5155 15469
+ 15460 1
= 15471 10365
spec 22 17 10076
spec 15472 51 15473
subst 15462 15465 15463 15470 15474
subst 15462 15463 15454 15464 15475
s 42
= 1 15461
+ 42 0
s 15479
+ 15460 0
s 15481
= 15482 193
add0 42
law 15484
refl 15480
law 15486
subst 15483 15479 42 15485 15487
addS 42 0
law 15489
subst 15462 15480 15477 15488 15490
refl 15459
law 15492
subst 15478 15459 15477 15491 15493
= 15456 193
spec 5153 1 5154
refl 15455
law 15497
subst 15495 25 42 15496 15498
subst 15458 15477 15459 15494 15499
subst 15458 15459 15454 15476 15500
subst 15457 15455 15454 15501 15498
+ 2463 5
= 15503 1
+ 51 135
= 15505 233
refl 12626
law 15507
subst 15506 25 42 15496 15508
= 15239 5181
spec 12076 17 12077
spec 15510 1 15511
subst 15504 12626 15454 15509 15512
= 15446 13
refl 169
law 15515
subst 15514 168 5124 5169 15516
subst 15453 12625 15454 15513 15517
subst 15453 15454 15455 15502 15518
subst 15447 25 5 15452 15519
mp 170 15445 15520
intro 15521
mp 14718 1736 15522
intro 15523
gen 15524
mp 107 1736 15525
intro 15526
dne 15527
intro 15528
gen 15529
gen 15530
mp 176 15444 15531
intro 15532
spec 130 1 1736
+ 113 5
= 15535 18
= 5202 113
= 5201 112
imp 15537 15538
= 7545 8
= 7544 5
imp 15540 15541
all 15542
spec 40 113 1736
spec 15543 17 15544
spec 15539 5 15545
+ 5201 17
= 15547 1
+ 1 15460
+ 133 5
= 1 15550
= 15550 1
+ 5119 5
= 15553 1
+ 5 5152
spec 32 112 10383
+ 17 5201
= 15557 25
refl 10365
law 15559
subst 15558 113 5152 15223 15560
+ 5119 1
+ 17 128
= 15562 15563
spec 10034 112 10035
spec 15564 1 15565
subst 15554 10365 15555 15561 15566
subst 15554 15555 15549 15556 15567
= 15550 13
spec 2500 5 2501
refl 159
law 15571
subst 15569 135 15460 15570 15572
subst 15552 15471 15549 15568 15573
subst 15551 159 15549 15574 15572
+ 5152 5
+ 5 127
+ 15577 17
= 15578 1
+ 1 135
+ 5 133
= 15581 8
refl 15580
law 15583
subst 15582 135 15460 15570 15584
+ 15577 1
= 15586 5184
spec 22 112 10076
spec 15587 5 15588
subst 15579 15580 15549 15585 15589
= 15547 42
refl 15535
law 15592
subst 15591 113 5152 15223 15593
subst 15548 15576 15549 15590 15594
subst 15548 15549 159 15575 15595
subst 15548 159 18 1736 15596
mp 15536 15546 15597
mp 114 15534 15598
intro 15599
mp 132 1736 15600
intro 15601
gen 15602
mp 162 1736 15603
intro 15604
dne 15605
intro 15606
gen 15607
gen 15608
gen 15609
mp 167 15533 15610
intro 15611
= 2404 146
imp 15613 89
all 15614
imp 15615 89
= 2416 1160
imp 15617 89
all 15618
imp 15619 89
+ 1393 2322
+ 1160 15621
= 15622 146
spec 15618 15621 1736
+ 2315 64
+ 2262 15625
= 15626 1080
= 1 9922
refl 640
law 15629
subst 15628 640 127 1736 15630
subst 8887 127 640 15631 8889
* 9922 5
+ 2315 15633
+ 2262 15634
* 9922 1
= 15635 15636
= 1 5201
refl 113
law 15639
subst 15638 113 17 1736 15640
subst 5640 17 113 15641 5648
= 15635 1
+ 1393 935
+ 3586 15644
+ 64 15645
* 640 113
* 9922 5201
= 1 15648
= 15648 1
+ 5 389
* 15651 5152
+ 17 260
* 15653 15577
= 15654 1
+ 64 1393
+ 3586 935
+ 15656 15657
+ 10758 2315
+ 975 6439
+ 15659 15660
= 15661 1
+ 1393 15657
+ 64 15663
+ 2315 15660
+ 10758 15665
= 15666 10775
+ 2315 3562
+ 975 2316
= 15668 15669
spec 13059 3586 13060
spec 15670 935 15671
refl 15664
law 15673
subst 15667 15663 15645 15672 15674
+ 15659 1
+ 10758 2316
= 15676 15677
spec 10885 1393 10886
spec 15678 15657 15679
subst 15662 15664 15646 15675 15680
* 5 5152
* 389 5152
+ 15682 15683
* 17 15577
* 260 15577
+ 15685 15686
= 15687 1
+ 15656 15683
+ 15659 15686
= 15690 15676
= 15686 1
+ 4291 1160
+ 10588 2262
= 15694 1
+ 3586 1160
+ 975 2262
= 15697 3562
spec 10595 112 10596
refl 15696
law 15700
subst 15698 1160 935 15699 15701
+ 1 2262
= 15694 15703
refl 15693
law 15705
subst 15704 4291 3586 10597 15706
subst 15695 15696 15657 15702 15707
* 260 8
+ 10588 10594
= 15709 15710
* 683 8
* 683 5
+ 15713 13177
= 15712 15714
all 15715
spec 74 389 1736
spec 15716 1 15717
spec 15711 112 15718
subst 15692 15693 15657 15708 15719
refl 15689
law 15721
subst 15691 15683 15657 15720 15722
+ 1 15686
= 15687 15724
= 15685 1
+ 59 1393
+ 69 2315
= 15728 2317
refl 15727
law 15730
subst 15729 59 64 12120 15731
spec 10144 1 10145
spec 72 112 15733
subst 15726 15727 15656 15732 15734
refl 15684
law 15736
subst 15725 15682 15656 15735 15737
subst 15688 15689 15658 15723 15738
* 15653 1
+ 70 10594
= 15740 15741
* 135 1
+ 435 59
= 15743 15744
all 15745
spec 80 5 1736
spec 15746 389 15747
spec 15742 5152 15748
subst 15655 15684 15658 15739 15749
subst 15655 15658 15646 15681 15750
* 15651 113
* 15653 5201
= 15753 15740
refl 15752
law 15755
subst 15754 113 5152 15223 15756
* 1 5201
= 15648 15758
spec 10236 5 10237
refl 15647
law 15761
subst 15759 640 15651 15760 15762
subst 15650 15752 15652 15757 15763
subst 15650 15652 15646 15751 15764
subst 15649 15647 15646 15765 15762
+ 3586 1393
+ 64 15767
+ 935 15768
+ 975 2315
+ 10758 15770
+ 6439 15771
= 15772 1
+ 935 15767
+ 64 15774
+ 6439 15770
+ 10758 15776
= 15777 10775
= 15776 1
+ 935 1393
+ 3586 15780
+ 6439 2315
+ 975 15782
= 15783 3562
+ 6439 1
+ 1 6439
= 15785 15786
spec 15 935 1736
spec 15787 1393 15788
refl 15781
law 15790
subst 15784 15780 15644 15789 15791
+ 6439 3562
+ 975 15785
= 15793 15794
+ 6466 8
+ 6466 1
+ 5 15797
= 15796 15798
all 15799
spec 34 935 1736
spec 15800 3586 15801
spec 15795 1393 15802
subst 15779 15781 15645 15792 15803
refl 15775
law 15805
subst 15778 15774 15645 15804 15806
+ 6439 10775
+ 10758 15785
= 15808 15809
spec 15800 64 15801
spec 15810 15767 15811
subst 15773 15775 15646 15807 15812
* 640 1
+ 1393 15814
+ 935 15815
+ 6439 15634
= 15817 15785
= 15634 1
+ 64 3586
+ 1393 15820
+ 10758 975
+ 2315 15822
= 15823 1
+ 1393 3586
+ 64 15825
+ 2315 975
+ 10758 15827
= 15828 10775
spec 2318 3586 2319
refl 15826
law 15831
subst 15829 15825 15767 15830 15832
+ 2315 10775
= 15834 15677
spec 13059 64 13060
spec 15835 3586 15836
subst 15824 15826 15768 15833 15837
= 15634 2316
= 15633 1
* 15651 1
* 15653 5
= 15842 1
+ 59 4291
+ 69 10588
= 15845 1
+ 64 4291
+ 10758 10588
= 15848 10775
refl 15847
law 15850
subst 15849 4291 3586 10597 15851
= 15845 10601
refl 15844
law 15854
subst 15853 59 64 12120 15855
subst 15846 15847 15820 15852 15856
spec 15742 1 15748
subst 15843 15844 15820 15857 15858
= 15633 64
refl 15814
law 15861
subst 15860 640 15651 15760 15862
subst 15840 15841 15820 15859 15863
refl 15815
law 15865
subst 15839 15814 15820 15864 15866
subst 15819 15821 15768 15838 15867
refl 15816
law 15869
subst 15818 15815 15768 15868 15870
+ 1 15634
= 15635 15872
+ 1160 15815
refl 15874
law 15875
subst 15873 1160 935 15699 15876
subst 15643 15816 15769 15871 15877
subst 15643 15769 15646 15813 15878
subst 15643 15646 15647 15766 15879
subst 15637 113 17 15642 15880
subst 15627 640 127 15632 15881
mp 15623 15624 15882
intro 15883
mp 15620 1736 15884
intro 15885
gen 15886
mp 116 1736 15887
intro 15888
dne 15889
mp 15616 1736 15890
intro 15891
gen 15892
mp 131 1736 15893
intro 15894
dne 15895
intro 15896
intro 15897
gen 15898
gen 15899
gen 15900
gen 15901
mp 158 15612 15902
intro 15903
+ 5116 1
= 15905 133
imp 15906 89
all 15907
imp 15908 89
+ 1163 1
= 15910 5116
imp 15911 89
all 15912
imp 15913 89
+ 5116 8
= 15915 133
spec 15912 8 1736
+ 1163 18
= 15918 5152
+ 9922 1
= 15918 15920
= 15918 1
+ 5 5176
+ 1 15923
+ 640 113
+ 9922 5201
= 1 15926
= 15926 1
+ 15651 5152
+ 15653 15577
= 15930 1
+ 1 5176
+ 5 15932
spec 32 5176 10383
+ 389 5152
+ 5 15935
+ 260 15577
+ 17 15937
= 15938 25
= 15937 1
+ 1 5116
+ 5 1163
= 15942 8
spec 10236 112 10237
refl 15941
law 15945
subst 15943 5116 5176 15944 15946
+ 683 8
+ 5 2839
= 15948 15949
all 15950
spec 34 389 1736
spec 15951 1 15952
spec 5143 112 15953
subst 15940 15941 15932 15947 15954
refl 15936
law 15956
subst 15939 15935 15932 15955 15957
+ 15653 1
+ 17 1976
= 15959 15960
spec 10034 389 10035
spec 15961 5152 15962
subst 15931 15936 15933 15958 15963
subst 15931 15933 15924 15934 15964
+ 15651 113
+ 15653 5201
= 15967 15959
refl 15966
law 15969
subst 15968 113 5152 15223 15970
+ 1 5201
= 15926 15972
refl 15925
law 15974
subst 15973 640 15651 15760 15975
subst 15928 15966 15929 15971 15976
subst 15928 15929 15924 15965 15977
subst 15927 15925 15924 15978 15975
+ 5176 13
+ 127 260
+ 15981 10085
= 15982 1
+ 1 15651
+ 112 15984
+ 5 15653
+ 127 15986
= 15987 1
+ 112 15651
+ 1 15989
+ 127 15653
+ 5 15991
= 15992 8
+ 127 25
= 15994 15563
spec 10523 5 10524
spec 15995 389 15996
refl 15990
law 15998
subst 15993 15989 15923 15997 15999
spec 5185 15651 10531
subst 15988 15990 15924 16000 16001
+ 389 13
+ 112 16003
+ 260 10085
+ 127 16005
= 16006 128
= 16005 1
+ 1 640
+ 5 9922
= 16010 8
refl 16009
law 16012
subst 16011 640 15651 15760 16013
spec 5143 5 15953
subst 16008 16009 15984 16014 16015
refl 16004
law 16017
subst 16007 16003 15984 16016 16018
+ 15981 1
+ 127 1976
= 16020 16021
+ 640 1
= 16023 10520
all 16024
spec 23 112 1736
spec 16025 389 16026
spec 16022 13 16027
subst 15983 16004 15985 16019 16028
subst 15983 15985 15924 16002 16029
+ 5176 8
+ 15981 18
= 16032 16020
refl 16031
law 16034
subst 16033 8 13 10325 16035
+ 1 18
= 15918 16037
refl 15915
law 16039
subst 16038 5116 5176 15944 16040
subst 15922 16031 15980 16036 16041
subst 15922 15980 15924 16030 16042
subst 15922 15924 15925 15979 16043
subst 15921 113 17 15642 16044
subst 15919 640 127 15632 16045
mp 15916 15917 16046
intro 16047
mp 15914 1736 16048
intro 16049
gen 16050
mp 116 1736 16051
intro 16052
dne 16053
mp 15909 1736 16054
intro 16055
gen 16056
mp 131 1736 16057
intro 16058
dne 16059
intro 16060
intro 16061
gen 16062
gen 16063
gen 16064
gen 16065
mp 145 15904 16066
intro 16067
= 5183 17
spec 15115 8 1736
+ 389 18
= 16071 1
= 16071 13
= 1 7544
subst 16074 5201 112 1736 7674
refl 112
law 16076
subst 11870 112 5201 16075 16077
+ 1 15577
+ 7544 5
= 1 16080
= 16080 1
+ 7857 5
= 16083 1
+ 5 2499
spec 32 127 10383
+ 17 640
= 16087 25
spec 5132 1 5133
refl 5184
law 16090
subst 16088 128 2499 16089 16091
+ 7857 1
+ 17 1277
= 16093 16094
spec 10034 127 10035
spec 16095 1 16096
subst 16084 5184 16085 16092 16097
subst 16084 16085 16079 16086 16098
= 16080 13
spec 5132 5 5133
refl 5202
law 16102
subst 16100 5201 15577 16101 16103
subst 16082 15586 16079 16099 16104
subst 16081 5202 16079 16105 16103
+ 127 13
+ 389 10085
= 16108 1
+ 5 7544
= 16110 8
refl 15972
law 16112
subst 16111 5201 15577 16101 16113
spec 5144 1 5145
spec 10522 5 16115
subst 16109 15972 16079 16114 16116
= 16071 1277
refl 5183
law 16119
subst 16118 8 13 10325 16120
subst 16072 16107 16079 16117 16121
subst 16072 16079 5202 16106 16122
subst 16073 5201 112 16078 16123
subst 16072 113 17 15642 16124
mp 16069 16070 16125
intro 16126
mp 15117 1736 16127
intro 16128
gen 16129
mp 116 1736 16130
intro 16131
dne 16132
mp 9589 1736 16133
intro 16134
gen 16135
mp 116 1736 16136
intro 16137
dne 16138
intro 16139
intro 16140
gen 16141
gen 16142
gen 16143
mp 126 16068 16144
intro 16145
= 2122 1
spec 106 0 1736
= 4905 1
subst 16149 5 1 1736 12638
mp 16147 16148 16150
intro 16151
intro 16152
gen 16153
gen 16154
mp 111 16146 16155
intro 16156
= 2114 193
spec 100 51 1736
= 1 6
subst 16160 193 233 2143 15374
subst 2119 233 193 16161 2116
mp 16158 16159 16162
intro 16163
gen 16164
mp 103 16157 16165
intro 16166
spec 95 1 1736
spec 3 1 1736
mp 3 16168 16169
intro 16170
gen 16171
mp 98 16167 16172
intro 16173
= 2120 1
spec 90 0 1736
mp 16175 16176 2126
intro 16177
gen 16178
mp 93 16174 16179
intro 16180
* 69 193
* 5 193
* 17 16183
= 16182 16184
imp 84 16185
all 16186
* 59 0
* 1 0
* 5 16189
= 16188 16190
ind 84
* 69 0
= 16193 1
* 5 0
= 15043 70
= 1 16195
mul0 1
law 16198
refl 16189
law 16200
subst 16197 16189 0 16199 16201
refl 16195
law 16203
subst 16196 0 16189 16202 16204
= 1 15043
mul0 5
law 16207
subst 16206 16195 0 16208 16204
subst 3314 16195 16190 16205 16209
mul0 59
law 16211
subst 16194 0 16190 16210 16212
mp 16191 16192 16213
* 518 6
= 16215 1
+ 82 69
* 518 5
+ 16218 518
= 16219 1
+ 83 69
+ 13284 518
= 16222 1
+ 59 5
* 17 16224
+ 69 17
* 112 16226
= 16227 435
* 17 6
= 1 16229
mulS 5 1
law 16231
refl 16183
law 16233
subst 16230 16183 16224 16232 16234
refl 16225
law 16236
subst 16228 16224 16183 16235 16237
= 1 16227
+ 69 1
* 112 16240
+ 13284 435
= 16241 16242
spec 10951 59 10952
spec 16243 5 16244
subst 16239 16225 16221 16245 16237
subst 16223 16225 16184 16238 16246
= 16219 12419
refl 16217
law 16249
subst 16248 82 83 1736 16250
subst 16220 16221 16184 16247 16251
mulS 69 1
law 16253
subst 16216 16217 16184 16252 16254
intro 16255
gen 16256
mp 16187 16214 16257
gen 16258
gen 16259
mp 87 16181 16260
intro 16261
+ 112 17
* 16263 5
= 16264 1
* 1 18
* 5 16263
= 16267 1
+ 2095 64
+ 1393 10758
= 16270 1
+ 70 64
+ 148 10758
= 16273 2147
spec 66 1 1736
spec 65 5 16275
refl 16272
law 16277
subst 16274 64 59 16276 16278
+ 1 10758
= 16270 16280
spec 65 17 16275
refl 16269
law 16283
subst 16281 2095 70 16282 16284
subst 16271 16272 77 16279 16285
* 5 113
+ 1393 59
= 16287 16288
spec 73 17 10180
spec 16289 5 16290
subst 16268 16269 77 16286 16291
* 16263 1
* 1 16263
= 16293 16294
spec 66 18 1736
spec 16295 1 16296
subst 16265 16266 77 16292 16297
gen 16298
gen 16299
gen 16300
mp 81 16262 16301
intro 16302
* 17 15398
* 17 193
+ 69 16305
= 16304 16306
imp 72 16307
all 16308
* 5 2120
+ 59 16195
= 16310 16311
ind 72
* 17 2122
= 16314 1
= 69 1
+ 59 0
+ 69 0
= 16318 16240
refl 16317
law 16320
subst 16319 0 16195 16209 16321
= 1 16318
add0 59
law 16324
subst 16323 16317 59 16325 16321
subst 16316 16317 16311 16322 16326
= 16314 70
refl 16310
law 16329
subst 16328 2120 1 2126 16330
subst 16315 59 16311 16327 16331
mp 16312 16313 16332
* 112 15412
= 16334 1
* 17 9
s 18
* 112 16337
= 16338 1
+ 68 17
* 112 18
+ 16341 112
= 16342 1
+ 71 17
+ 518 148
+ 16345 112
= 16346 1
+ 70 17
+ 69 16348
+ 148 112
+ 518 16350
+ 518 1
= 16351 16352
* 112 6
= 1 16354
mulS 17 1
law 16356
refl 16305
law 16358
subst 16355 16305 16348 16357 16359
refl 16349
law 16361
subst 16353 16348 16305 16360 16362
+ 16345 1
+ 518 2147
= 16364 16365
+ 4780 5
+ 16367 1
+ 4780 8
= 16368 16369
all 16370
spec 23 69 1736
spec 16371 70 16372
spec 16366 17 16373
subst 16347 16349 16306 16363 16374
= 16342 5152
refl 16340
law 16377
subst 16376 68 71 1736 16378
subst 16343 16344 16306 16375 16379
mulS 17 8
law 16381
subst 16339 16340 16306 16380 16382
= 16334 435
addS 5 1
law 16385
refl 16304
law 16387
subst 16384 15398 9 16386 16388
subst 16335 16336 16306 16383 16389
intro 16390
gen 16391
mp 16309 16333 16392
gen 16393
gen 16394
mp 75 16303 16395
intro 16396
= 16183 14144
imp 65 16398
all 16399
= 16189 48
ind 65
= 16195 1
* 0 5
= 1 16404
spec 49 1 1736
refl 48
law 16407
subst 16405 48 0 16406 16408
subst 16403 0 48 16409 16199
mp 16401 16402 16410
= 16229 1
= 16226 1
+ 64 5
* 6 17
= 1 16415
spec 62 1 1736
spec 61 5 16417
refl 14144
law 16419
subst 16416 14144 16414 16418 16420
= 16226 42
refl 16224
law 16423
subst 16422 59 64 1736 16424
subst 16413 16414 14144 16421 16425
subst 16412 16224 14144 16426 16232
intro 16427
gen 16428
mp 16400 16411 16429
gen 16430
mp 67 16397 16431
intro 16432
* 6 193
+ 16183 193
= 16434 16435
imp 61 16436
all 16437
+ 16189 0
= 14268 16439
ind 61
= 14272 1
+ 16195 0
= 1 16443
add0 16189
law 16445
refl 16439
law 16447
subst 16444 16439 16189 16446 16448
subst 3314 16189 16439 16449 16202
subst 16442 0 16439 16450 14276
mp 16440 16441 16451
* 168 6
= 16453 1
+ 12865 168
= 16455 1
+ 60 6
+ 69 5
+ 16458 168
= 16459 1
+ 60 5
s 16461
+ 16458 17
s 16463
= 16464 1
+ 16224 1
s 16466
+ 16226 5
s 16468
= 16469 1
+ 16224 193
+ 16226 6
= 16472 15400
refl 16471
law 16474
subst 16473 16224 16183 16235 16475
= 1 16472
addS 16224 1
law 16478
subst 16477 16471 16467 16479 16475
subst 16470 16471 16435 16476 16480
= 16464 193
+ 16458 1
+ 16240 5
= 16483 16484
+ 610 1
+ 16352 5
= 16486 16487
all 16488
spec 29 59 1736
spec 16489 1 16490
spec 16485 5 16491
refl 16462
law 16493
subst 16482 16461 16466 16492 16494
subst 16465 16467 16435 16481 16495
addS 60 5
law 16497
subst 16460 16462 16435 16496 16498
= 16455 15404
subst 16500 58 60 1736 14396
subst 16456 16457 16435 16499 16501
mulS 6 1
law 16503
subst 16454 14394 16435 16502 16504
intro 16505
gen 16506
mp 16438 16452 16507
gen 16508
mp 63 16433 16509
intro 16510
* 51 193
= 16512 193
imp 56 16513
all 16514
* 51 0
= 16516 0
ind 56
mul0 51
law 16519
mp 16517 16518 16520
* 51 6
= 16522 1
+ 55 51
+ 245 51
= 16525 1
+ 55 0
s 16527
+ 245 0
s 16529
= 16530 1
subst 2136 55 1 1736 2138
= 16530 193
add0 55
law 16534
refl 16528
law 16536
subst 16533 16527 55 16535 16537
subst 16531 2103 193 16532 16538
addS 55 0
law 16540
subst 16526 16528 193 16539 16541
mulS 51 1
law 16543
subst 16523 16524 193 16542 16544
intro 16545
gen 16546
mp 16515 16521 16547
mp 57 16511 16548
intro 16549
= 10127 1
+ 16189 1
+ 16195 5
= 16553 1
= 16553 13
refl 16552
law 16556
subst 16555 16189 0 16199 16557
subst 16554 2 1 16169 16558
mulS 1 0
law 16560
subst 16551 16552 1 16559 16561
gen 16562
mp 54 16550 16563
intro 16564
* 0 193
= 16566 0
imp 49 16567
all 16568
* 0 0
= 16570 0
ind 49
mul0 0
law 16573
mp 16571 16572 16574
* 0 6
= 16576 1
+ 48 0
+ 16404 0
= 16579 1
add0 48
law 16581
subst 16580 48 0 1736 16582
mulS 0 1
law 16584
subst 16577 16578 0 16583 16585
intro 16586
gen 16587
mp 16569 16575 16588
mp 50 16565 16589
intro 16590
= 113 25
imp 16592 5636
= 128 8
= 127 5
imp 16594 16595
all 16596
spec 40 17 1736
spec 16597 5 16598
spec 16593 1 16599
= 135 1
= 15460 1
spec 14 5 2115
subst 16602 13 8 16603 1736
subst 16601 42 8 16604 15496
mp 36 16600 16605
intro 16606
gen 16607
gen 16608
gen 16609
mp 47 16591 16610
intro 16611
+ 17 193
= 16613 15398
imp 16614 37
imp 38 16615
all 16616
= 2122 2120
imp 16618 104
ind 38
subst 16149 2120 1 2126 1736
subst 2665 2122 1 16621 15417
intro 16622
mp 16619 16620 16623
= 15455 9
inj 25 8
law 16626
+ 112 6
= 16628 1
subst 16629 15398 9 16386 1736
= 1 16628
addS 17 1
law 16632
refl 16613
law 16634
subst 16631 16613 15455 16633 16635
subst 15458 16613 9 16630 16636
mp 16625 16627 16637
mp 36 1736 16638
intro 16639
intro 16640
gen 16641
mp 16617 16624 16642
gen 16643
gen 16644
mp 41 16612 16645
intro 16646
+ 112 18
= 16648 1
+ 16263 5
= 16650 1
+ 10085 1
+ 17 112
+ 16653 1
= 16654 10802
spec 10034 17 10035
spec 16655 1 16656
= 16650 13
spec 5153 5 5154
refl 19
law 16660
subst 16658 18 10085 16659 16661
subst 16651 16652 31 16657 16662
= 1 16650
+ 16263 1
= 16665 10801
spec 5204 5 5205
spec 16666 1 16667
subst 16664 19 20 16668 16661
subst 16649 19 31 16663 16669
gen 16670
gen 16671
gen 16672
mp 35 16647 16673
intro 16674
+ 17 13
+ 135 17
= 1 16677
spec 5204 1 5205
spec 10033 5 16679
refl 26
law 16681
subst 16678 26 16676 16680 16682
= 16648 113
refl 20
law 16685
subst 16684 8 13 10325 16686
subst 16649 16676 26 16683 16687
subst 16651 20 26 16688 16668
gen 16689
gen 16690
gen 16691
mp 30 16675 16692
intro 16693
+ 18 193
+ 17 15398
= 16695 16696
imp 21 16697
all 16698
+ 8 0
+ 5 2120
= 16700 16701
ind 21
+ 18 0
= 16704 1
= 18 25
= 1 2122
refl 2120
law 16708
subst 16707 2120 1 2126 16709
refl 8
law 16711
subst 16706 1 2120 16710 16712
add0 8
law 16714
subst 16705 8 16701 16713 16715
mp 16702 16703 16716
+ 16263 6
= 16718 1
s 19
s 16650
= 16721 1
s 20
s 16648
= 16724 1
+ 17 9
+ 112 16337
= 16727 113
= 1 15412
subst 16729 15398 9 16386 15428
refl 16726
law 16731
subst 16728 9 15398 16730 16732
= 1 16727
addS 17 8
law 16735
subst 16734 16726 16723 16736 16732
subst 16725 16726 16696 16733 16737
= 16721 193
refl 16720
law 16740
subst 16739 19 20 1736 16741
subst 16722 16723 16696 16738 16742
addS 18 1
law 16744
subst 16719 16720 16696 16743 16745
intro 16746
gen 16747
mp 16699 16717 16748
gen 16749
gen 16750
mp 24 16694 16751
intro 16752
= 15398 12609
imp 14 16754
all 16755
= 2120 2
ind 14
+ 0 5
= 1 16759
refl 2
law 16761
subst 16760 2 1 16169 16762
subst 16147 1 2 16763 2126
mp 16757 16758 16764
= 16337 1
s 13
= 1 12612
spec 11 1 1736
spec 10 5 16769
subst 16768 12609 16767 16770 12659
= 16337 193
refl 9
law 16773
subst 16772 8 13 1736 16774
subst 16766 16767 12609 16771 16775
subst 15413 9 12609 16776 16386
intro 16777
gen 16778
mp 16756 16765 16779
gen 16780
mp 16 16753 16781
intro 16782
+ 6 193
s 15398
= 16784 16785
imp 10 16786
all 16787
+ 193 0
= 16789 2121
ind 10
+ 6 0
= 16792 1
subst 15352 1 2120 16710 15374
add0 193
law 16795
subst 16793 193 2121 16794 16796
mp 16790 16791 16797
+ 168 6
= 16799 1
s 7
s 12615
= 16802 1
s 9
s 16337
= 16805 193
refl 16804
law 16807
subst 16806 9 15398 16730 16808
= 16802 193
refl 16801
law 16811
subst 16810 7 9 1736 16812
subst 16803 16804 16785 16809 16813
addS 6 1
law 16815
subst 16800 16801 16785 16814 16816
intro 16817
gen 16818
mp 16788 16798 16819
gen 16820
mp 12 16783 16821
intro 16822
+ 0 193
= 16824 193
imp 3 16825
all 16826
+ 0 0
= 16828 0
ind 3
add0 0
law 16831
mp 16829 16830 16832
+ 0 6
= 16834 1
s 2
s 16759
= 16837 193
refl 16836
law 16839
subst 16838 2 1 1736 16840
addS 0 1
law 16842
subst 16835 16836 193 16841 16843
intro 16844
gen 16845
mp 16827 16833 16846
mp 4 16823 16847"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (n1 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) ∧ ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (n1 * (Nat.succ (Nat.succ 0)))))))))))) → (n0 = (Nat.succ 0)))) :=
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
