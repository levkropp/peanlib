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
  peanis_table% "v n5
z
= 0 1
v n3
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n6
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 7
v n7
= 17 18
imp 19 11
all 20
imp 21 11
v n4
* 9 23
+ 24 7
= 25 0
imp 26 11
imp 22 27
imp 28 11
imp 29 11
all 30
imp 31 11
imp 14 32
imp 33 11
imp 5 34
imp 35 11
+ 9 7
= 37 6
imp 38 11
all 39
imp 40 11
v n2
= 42 1
imp 41 43
imp 4 43
s 6
+ 46 7
= 47 9
imp 48 11
all 49
imp 50 11
= 8 23
imp 52 11
all 53
imp 54 11
* 6 15
s 56
= 47 57
imp 58 11
all 59
imp 60 11
* 7 57
+ 62 6
= 42 63
imp 64 11
all 65
imp 66 11
imp 67 11
imp 61 68
imp 69 11
s 42
+ 71 7
v n8
= 72 73
imp 74 11
all 75
imp 76 11
* 71 3
s 78
= 17 79
imp 80 11
all 81
imp 82 11
* 7 79
+ 84 15
= 23 85
imp 86 11
all 87
imp 88 11
imp 89 11
imp 83 90
imp 91 11
v n11
* 15 93
s 94
+ 95 7
s 71
* 97 3
s 98
= 96 99
imp 100 11
all 101
imp 102 11
* 7 99
+ 104 94
= 23 105
imp 106 11
all 107
imp 108 11
imp 109 11
imp 103 110
imp 111 11
imp 92 112
imp 77 113
all 114
all 115
s 3
+ 117 7
s 9
* 119 15
s 120
= 118 121
imp 122 11
all 123
imp 124 11
* 7 121
+ 126 3
= 42 127
imp 128 11
all 129
imp 130 11
imp 131 11
imp 125 132
imp 133 11
imp 134 11
imp 116 135
imp 136 11
imp 137 11
imp 70 138
imp 139 11
imp 140 11
all 141
imp 142 11
imp 143 11
all 144
imp 145 11
+ 15 7
= 147 0
imp 148 11
all 149
imp 150 11
s 0
+ 152 7
* 15 18
= 153 154
imp 155 11
all 156
imp 157 11
imp 158 11
imp 151 159
imp 160 11
imp 161 11
imp 146 162
imp 163 11
imp 164 11
all 165
imp 166 11
imp 55 167
imp 51 168
imp 169 11
imp 45 170
imp 171 11
imp 172 11
imp 44 173
imp 174 11
= 15 1
imp 41 176
= 23 1
imp 178 176
= 8 0
imp 180 11
all 181
imp 182 11
= 72 18
imp 184 11
all 185
imp 186 11
imp 187 113
all 188
all 189
* 152 15
s 191
= 118 192
imp 193 11
all 194
imp 195 11
* 7 192
+ 197 3
= 42 198
imp 199 11
all 200
imp 201 11
imp 202 11
imp 196 203
imp 204 11
imp 205 11
imp 190 206
imp 207 11
imp 208 11
imp 70 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
= 147 9
imp 218 11
all 219
imp 220 11
+ 119 7
= 222 154
imp 223 11
all 224
imp 225 11
imp 226 11
imp 221 227
imp 228 11
imp 229 11
imp 217 230
imp 231 11
imp 232 11
all 233
imp 234 11
imp 183 235
imp 51 236
imp 237 11
imp 179 238
imp 239 11
imp 240 11
imp 177 241
imp 242 11
= 8 42
imp 244 11
all 245
imp 246 11
= 8 15
imp 247 248
+ 42 7
= 250 6
imp 251 11
all 252
imp 253 11
= 7 1
imp 254 255
imp 256 11
imp 249 257
imp 258 11
= 42 7
imp 259 260
imp 243 261
imp 175 262
imp 36 263
all 264
all 265
all 266
all 267
all 268
all 269"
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
s 51
+ 223 1
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
* 168 259
s 440
* 441 5
* 363 259
s 443
* 444 1
s 445
= 442 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 219 453
imp 439 454
imp 435 455
imp 424 456
all 457
all 458
all 459
all 460
s 70
* 5 462
+ 463 1
* 17 464
s 465
s 69
* 467 462
= 466 468
all 469
all 470
all 471
= 59 112
imp 473 89
all 474
imp 475 89
imp 204 476
imp 309 477
all 478
= 7 112
imp 480 89
all 481
imp 482 89
* 6 127
s 484
* 485 1
* 363 127
s 487
* 488 17
s 489
= 486 490
imp 491 89
all 492
imp 493 89
imp 483 494
all 495
imp 496 89
all 497
imp 498 89
imp 479 499
imp 305 500
all 501
all 502
s 368
+ 413 5
* 504 505
+ 17 506
* 1 505
+ 508 17
* 509 363
+ 510 5
= 507 511
all 512
all 513
all 514
all 515
= 169 488
imp 517 89
all 518
imp 519 89
* 1 488
+ 521 17
= 259 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
* 488 1
= 530 5
imp 531 89
all 532
imp 533 89
+ 259 5
= 535 522
imp 536 89
all 537
imp 538 89
imp 539 89
imp 520 540
imp 541 89
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 296 112
imp 550 89
all 551
imp 552 89
= 59 127
imp 554 89
all 555
imp 556 89
imp 344 557
imp 309 558
all 559
= 5 522
imp 561 89
all 562
imp 563 89
imp 564 89
imp 520 565
imp 566 89
= 169 259
imp 568 89
all 569
imp 570 89
v n6
* 168 572
s 573
= 7 574
imp 575 89
all 576
imp 577 89
v n7
* 1 574
+ 580 5
= 579 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
= 112 581
imp 589 89
all 590
imp 591 89
imp 592 89
imp 578 593
imp 594 89
imp 588 595
imp 571 596
all 597
all 598
imp 599 89
imp 567 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 344 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 258 428
all 613
all 614
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 363
imp 640 89
all 641
imp 642 89
+ 368 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 369 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 367 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 390
all 665
all 666
all 667
all 668
= 7 488
imp 670 89
all 671
imp 672 89
+ 521 5
= 259 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 529 682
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
imp 588 707
imp 571 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 351 715
imp 309 716
all 717
all 718
all 719
all 720
+ 363 1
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
= 169 572
imp 737 89
all 738
imp 739 89
* 168 579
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
imp 756 258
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
imp 789 588
imp 571 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 259 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 588
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 579
s 815
+ 816 1
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 572
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 259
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
imp 239 876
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
= 113 127
imp 894 89
all 895
imp 896 89
= 18 112
imp 897 898
= 5 0
imp 132 900
imp 901 89
imp 899 902
imp 903 89
= 159 127
imp 905 89
all 906
imp 907 89
imp 908 204
imp 904 909
all 910
all 911
all 912
all 913
imp 186 89
imp 915 204
all 916
all 917
= 224 112
imp 919 89
all 920
imp 921 89
= 113 51
imp 923 89
all 924
imp 925 89
imp 926 191
imp 900 191
* 5 747
s 929
+ 930 1
= 931 265
imp 932 89
all 933
imp 934 89
+ 270 929
= 127 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 258 943
imp 740 944
all 945
all 946
imp 947 834
imp 948 89
imp 949 89
imp 239 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
* 5 127
= 722 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 344 964
imp 965 89
imp 966 89
imp 958 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 305 972
imp 922 973
imp 974 89
imp 928 975
imp 976 89
imp 977 89
imp 927 978
imp 979 89
imp 980 972
imp 305 981
imp 922 982
all 983
all 984
all 985
= 70 5
imp 987 89
all 988
imp 989 89
imp 192 108
imp 990 991
all 992
all 993
* 5 572
s 995
+ 996 1
= 997 265
imp 998 89
all 999
imp 1000 89
+ 270 995
= 127 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 258 1009
imp 243 1010
all 1011
all 1012
= 722 226
imp 1014 89
all 1015
imp 1016 89
+ 231 112
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 1025 89
imp 1013 1026
imp 1027 89
imp 1028 89
imp 239 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
= 1 51
imp 1037 1038
all 1039
all 1040
= 722 859
imp 1042 89
all 1043
imp 1044 89
+ 864 112
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 853 1054
imp 1055 89
imp 1056 89
imp 239 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 579
imp 1066 89
all 1067
imp 1068 89
imp 1069 944
all 1070
all 1071
* 620 5
s 1073
= 722 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 239 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 1 112
= 5 1100
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1065 1107
all 1108
all 1109
all 1110
= 619 1074
imp 1112 89
all 1113
imp 1114 89
+ 1079 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 89
imp 1072 1124
imp 1125 89
imp 1126 89
imp 239 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1099 104
imp 1135 1136
all 1137
all 1138
all 1139
all 1140
* 5 780
s 1142
+ 1143 1
= 1144 265
imp 1145 89
all 1146
imp 1147 89
+ 270 1142
= 127 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 258 1156
imp 740 1157
all 1158
all 1159
imp 1160 834
imp 1161 89
imp 1162 89
imp 239 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
+ 747 572
= 169 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 1157
all 1177
all 1178
* 259 112
s 1180
+ 1181 1
+ 572 127
s 1183
* 1184 5
s 1185
= 1182 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 1180
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1179 1200
imp 1201 89
imp 1202 89
imp 239 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1171 1211
all 1212
all 1213
imp 845 1214
all 1215
all 1216
all 1217
= 169 747
imp 1219 89
all 1220
imp 1221 89
imp 1222 1157
all 1223
all 1224
* 846 5
s 1226
= 619 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 127
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 89
imp 1225 1241
imp 1242 89
imp 1243 89
imp 239 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1069 1157
all 1253
all 1254
imp 1255 1088
imp 1256 89
imp 1257 89
imp 239 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 990
imp 1252 1267
imp 132 1268
all 1269
all 1270
all 1271
all 1272
all 1273
imp 845 309
all 1275
all 1276
imp 309 1277
all 1278
= 296 259
imp 1280 89
all 1281
imp 1282 89
imp 1266 108
imp 1252 1284
imp 132 1285
imp 1283 1286
all 1287
all 1288
all 1289
all 1290
all 1291
= 224 259
imp 1293 89
all 1294
imp 1295 89
+ 259 1
= 1297 51
imp 1298 89
all 1299
imp 1300 89
= 17 0
imp 1301 1302
= 112 0
imp 1304 1302
v n10
* 5 1306
s 1307
+ 1308 1
= 1309 265
imp 1310 89
all 1311
imp 1312 89
+ 270 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 258 1321
imp 1222 1322
all 1323
all 1324
= 722 1227
imp 1326 89
all 1327
imp 1328 89
+ 1232 112
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 239 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
= 8 259
imp 1350 89
all 1351
imp 1352 89
+ 620 1
= 1354 995
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 1349 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 424 1367
imp 1296 1368
imp 1369 89
imp 1305 1370
imp 1371 89
imp 1372 89
imp 1303 1373
imp 1374 89
= 722 17
imp 1376 89
all 1377
imp 1378 89
= 619 5
imp 1380 89
all 1381
imp 1382 89
imp 1171 1383
imp 1379 1384
imp 1375 1385
imp 424 1386
imp 1296 1387
all 1388
all 1389
all 1390
all 1391
all 1392
imp 428 439
imp 1171 1394
imp 1375 1395
imp 1296 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 69 1
= 1403 112
imp 1404 89
imp 483 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 309 1413
all 1414
all 1415
= 1 112
imp 1302 1417
+ 318 5
= 1419 127
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 483 1424
imp 1425 89
imp 553 1426
imp 1427 89
imp 1418 1428
imp 1429 89
imp 1407 1430
all 1431
all 1432
all 1433
all 1434
= 1 17
imp 900 1436
+ 70 5
= 1438 112
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 219 1443
imp 1444 89
imp 305 1445
imp 1446 89
imp 1437 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
all 1452
all 1453
= 722 259
imp 1455 89
all 1456
imp 1457 89
* 127 112
+ 1459 17
= 1460 259
imp 1461 89
imp 1458 1462
imp 1463 89
= 7 259
imp 1465 89
all 1466
imp 1467 89
* 127 5
+ 1469 1
= 1470 259
imp 1471 89
imp 1468 1472
imp 1473 89
= 112 5
= 17 1
imp 1476 89
imp 1475 1477
imp 1478 89
imp 1474 1479
imp 1464 1480
all 1481
all 1482
all 1483
all 1484
all 1485
all 1486
imp 1302 900
= 7 127
imp 1489 89
all 1490
imp 1491 89
+ 413 1
= 1493 127
imp 1494 89
imp 1492 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 553 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 1430 1407
imp 1504 1505
imp 553 1506
all 1507
all 1508
all 1509
all 1510
imp 1430 1404
imp 1504 1512
all 1513
all 1514
all 1515
all 1516
imp 305 1410
imp 1518 89
imp 928 1519
imp 1520 89
all 1405
imp 1522 89
imp 1521 1523
all 1524
all 1525
all 1526
= 619 112
imp 1528 89
all 1529
imp 1530 89
s 133
+ 1532 1
= 1533 135
imp 1534 89
all 1535
imp 1536 89
imp 108 1537
imp 1531 1538
all 1539
all 1540
all 1541
all 1542
* 17 6
= 722 1544
imp 1545 89
all 1546
imp 1547 89
imp 1521 1548
imp 305 1549
all 1550
all 1551
all 1552
+ 148 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 204 1558
imp 1558 204
imp 1560 89
imp 1559 1561
imp 1562 89
imp 1504 1563
imp 553 1564
all 1565
all 1566
all 1567
all 1568
imp 1171 428
imp 439 1570
imp 1375 1571
imp 424 1572
imp 1296 1573
all 1574
all 1575
all 1576
all 1577
all 1578
= 8 0
imp 1580 89
all 1581
imp 1582 89
imp 1583 191
all 1584
imp 980 191
imp 926 1586
all 1587
all 1588
all 1589
all 1573
all 1591
all 1592
all 1593
all 1594
= 25 51
imp 1596 89
all 1597
imp 1598 89
imp 1599 191
= 0 0
imp 1601 191
= 224 17
imp 1603 89
all 1604
imp 1605 89
= 296 0
imp 1607 89
all 1608
imp 1609 89
* 5 112
= 296 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1583 1616
imp 1617 89
imp 1618 89
imp 845 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1610 1624
imp 1606 1625
imp 1626 89
imp 1602 1627
imp 1628 89
imp 1629 89
imp 1600 1630
imp 1631 89
imp 1632 191
all 1633
all 1634
imp 1302 191
imp 1492 1556
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 553 1641
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 104
imp 1504 1646
all 1647
all 1648
all 1649
all 1650
= 1403 0
imp 1652 89
imp 483 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 305 1658
imp 1659 89
imp 928 1660
imp 1661 89
imp 1662 191
all 1663
all 1664
= 169 1306
imp 1666 89
all 1667
imp 1668 89
v n12
* 5 1670
s 1671
+ 1672 1
= 1673 265
imp 1674 89
all 1675
imp 1676 89
+ 270 1671
= 127 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 258 1685
imp 1669 1686
all 1687
all 1688
s 579
+ 1690 1
s 747
* 1692 5
s 1693
= 1691 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 579
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
imp 1689 1708
imp 1709 89
imp 1710 89
imp 239 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
= 127 0
imp 1720 1304
= 7 572
imp 1722 89
all 1723
imp 1724 89
* 259 127
+ 1726 1
= 1727 579
imp 1728 89
imp 1725 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1283 1734
imp 1735 89
imp 1721 1736
imp 1737 89
+ 747 1
= 1739 51
imp 1740 89
all 1741
imp 1742 89
imp 1743 1302
= 224 747
imp 1745 89
all 1746
imp 1747 89
v n13
* 5 1749
s 1750
+ 1751 1
= 1752 265
imp 1753 89
all 1754
imp 1755 89
+ 270 1750
= 127 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 258 1764
imp 1222 1765
all 1766
all 1767
imp 1768 1338
imp 1769 89
imp 1770 89
imp 239 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 1354 1142
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1353 1784
imp 1785 89
imp 1786 89
imp 1779 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 424 1792
imp 1748 1793
imp 1794 89
imp 1305 1795
imp 1796 89
imp 1797 89
imp 1744 1798
imp 1799 89
imp 1743 900
= 572 0
imp 1802 900
= 296 579
imp 1804 89
all 1805
imp 1806 89
imp 1069 1765
all 1808
all 1809
imp 1810 1088
imp 1811 89
imp 1812 89
imp 239 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
= 8 747
imp 1822 89
all 1823
imp 1824 89
+ 1692 1
= 1826 1142
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1833 89
imp 1821 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1807 1839
imp 1748 1840
imp 1841 89
imp 1803 1842
imp 1843 89
imp 1844 89
imp 1801 1845
imp 1846 89
+ 572 1
= 1848 17
imp 1849 89
all 1850
imp 1851 89
= 1297 5
imp 1852 1853
= 25 572
imp 1855 89
all 1856
imp 1857 89
imp 1858 191
imp 1859 89
imp 1854 1860
imp 1861 89
imp 1862 1476
imp 1847 1863
imp 1800 1864
imp 1738 1865
imp 1719 1866
all 1867
all 1868
all 1869
all 1870
all 1871
all 1872
all 1873
all 1874
= 169 51
imp 1876 89
all 1877
imp 1878 89
imp 1879 279
all 1880
all 1881
* 223 5
s 1883
= 722 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 112
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1882 1898
imp 1899 89
imp 1900 89
imp 239 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
all 1909
imp 305 306
imp 1600 89
imp 1911 1912
imp 1913 89
= 1848 51
imp 1915 89
all 1916
imp 1917 89
imp 1918 900
imp 1720 900
= 224 572
imp 1921 89
all 1922
imp 1923 89
v n11
* 5 1925
s 1926
+ 1927 1
= 1928 265
imp 1929 89
all 1930
imp 1931 89
+ 270 1926
= 127 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 258 1940
imp 1069 1941
all 1942
all 1943
imp 1944 1088
imp 1945 89
imp 1946 89
imp 239 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
= 8 572
imp 1956 89
all 1957
imp 1958 89
+ 846 1
= 1960 815
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
imp 1967 89
imp 1955 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1283 1973
imp 1924 1974
imp 1975 89
imp 1920 1976
imp 1977 89
imp 1978 89
imp 1919 1979
imp 1980 89
imp 1918 1302
imp 1222 1941
all 1983
all 1984
imp 1985 1338
imp 1986 89
imp 1987 89
imp 239 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
= 1354 815
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1353 2001
imp 2002 89
imp 2003 89
imp 1996 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 424 2009
imp 1924 2010
imp 2011 89
imp 1305 2012
imp 2013 89
imp 2014 89
imp 1982 2015
imp 2016 89
= 259 0
imp 2018 1304
= 296 572
imp 2020 89
all 2021
imp 2022 89
= 7 579
imp 2024 89
all 2025
imp 2026 89
* 572 127
+ 2028 1
= 2029 259
imp 2030 89
imp 2027 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2023 2036
imp 2037 89
imp 2019 2038
imp 2039 89
imp 1879 1322
all 2041
all 2042
= 1826 1884
imp 2044 89
all 2045
imp 2046 89
+ 1889 747
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 89
imp 2043 2056
imp 2057 89
imp 2058 89
imp 239 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1879 1941
all 2068
all 2069
s 780
+ 2071 1
= 2072 1884
imp 2073 89
all 2074
imp 2075 89
+ 1889 780
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 2070 2085
imp 2086 89
imp 2087 89
imp 239 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 1802 1720
= 7 747
imp 2098 89
all 2099
imp 2100 89
* 579 259
+ 2102 1
= 2103 572
imp 2104 89
imp 2101 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 1807 2110
imp 2111 89
imp 2097 2112
imp 2113 89
+ 579 1
= 2115 51
imp 2116 89
all 2117
imp 2118 89
imp 2119 1304
= 224 579
imp 2121 89
all 2122
imp 2123 89
= 169 780
imp 2125 89
all 2126
imp 2127 89
imp 2128 1686
all 2129
all 2130
* 1690 5
s 2132
= 722 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 112
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 2146 89
imp 2131 2147
imp 2148 89
imp 2149 89
imp 239 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
= 1960 929
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 1959 2163
imp 2164 89
imp 2165 89
imp 2158 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1283 2171
imp 2124 2172
imp 2173 89
imp 1721 2174
imp 2175 89
imp 2176 89
imp 2120 2177
imp 2178 89
imp 2119 1302
imp 2018 1302
imp 1222 1686
all 2182
all 2183
imp 2184 1338
imp 2185 89
imp 2186 89
imp 239 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 8 579
imp 2196 89
all 2197
imp 2198 89
= 1691 929
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2199 2204
imp 2205 89
imp 2206 89
imp 2195 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2023 2212
imp 2124 2213
imp 2214 89
imp 2181 2215
imp 2216 89
imp 2217 89
imp 2180 2218
imp 2219 89
imp 553 302
imp 927 89
imp 2221 2222
imp 2223 89
= 112 1
imp 2224 2225
imp 2220 2226
imp 2179 2227
imp 2114 2228
imp 2096 2229
imp 1879 1686
all 2231
all 2232
s 1306
+ 2234 1
= 2235 1884
imp 2236 89
all 2237
imp 2238 89
+ 1889 1306
= 17 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 2247 89
imp 2233 2248
imp 2249 89
imp 2250 89
imp 239 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 579 0
imp 2260 2018
= 296 747
imp 2262 89
all 2263
imp 2264 89
= 7 780
imp 2266 89
all 2267
imp 2268 89
* 747 572
+ 2270 1
= 2271 579
imp 2272 89
imp 2269 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2265 2278
imp 2279 89
imp 2261 2280
imp 2281 89
imp 1743 1720
imp 2018 1720
imp 1669 1765
all 2285
all 2286
= 722 1694
imp 2288 89
all 2289
imp 2290 89
+ 1699 112
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 2287 2300
imp 2301 89
imp 2302 89
imp 239 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 1691 1142
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2199 2316
imp 2317 89
imp 2318 89
imp 2311 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2023 2324
imp 1748 2325
imp 2326 89
imp 2284 2327
imp 2328 89
imp 2329 89
imp 2283 2330
imp 2331 89
= 127 1
imp 1914 2333
imp 1847 2334
imp 2332 2335
imp 2282 2336
imp 2259 2337
all 2338
imp 1879 1765
all 2340
all 2341
s 1925
+ 2343 1
= 2344 1884
imp 2345 89
all 2346
imp 2347 89
+ 1889 1925
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2348 2354
imp 2355 89
imp 2356 89
imp 2342 2357
imp 2358 89
imp 2359 89
imp 239 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 747 0
imp 2369 1802
= 296 780
imp 2371 89
all 2372
imp 2373 89
= 7 1306
imp 2375 89
all 2376
imp 2377 89
* 780 579
+ 2379 1
= 2380 747
imp 2381 89
imp 2378 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2374 2387
imp 2388 89
imp 2370 2389
imp 2390 89
+ 780 1
= 2392 51
imp 2393 89
all 2394
imp 2395 89
imp 2396 1302
imp 1802 1302
= 224 780
imp 2399 89
all 2400
imp 2401 89
v n14
* 5 2403
s 2404
+ 2405 1
= 2406 265
imp 2407 89
all 2408
imp 2409 89
+ 270 2404
= 127 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 258 2418
imp 1222 2419
all 2420
all 2421
imp 2422 1338
imp 2423 89
imp 2424 89
imp 239 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 1826 1307
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 1825 2438
imp 2439 89
imp 2440 89
imp 2433 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 1807 2446
imp 2402 2447
imp 2448 89
imp 2398 2449
imp 2450 89
imp 2451 89
imp 2397 2452
imp 2453 89
imp 2396 900
imp 2260 900
imp 1069 2419
all 2457
all 2458
imp 2459 1088
imp 2460 89
imp 2461 89
imp 239 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
= 8 780
imp 2471 89
all 2472
imp 2473 89
= 2072 1307
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2474 2479
imp 2480 89
imp 2481 89
imp 2470 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2265 2487
imp 2402 2488
imp 2489 89
imp 2456 2490
imp 2491 89
imp 2492 89
imp 2455 2493
imp 2494 89
imp 1914 1476
imp 2495 2496
imp 2454 2497
imp 2391 2498
imp 2368 2499
all 2500
all 2501
imp 1879 2419
all 2503
all 2504
s 1670
+ 2506 1
= 2507 1884
imp 2508 89
all 2509
imp 2510 89
+ 1889 1670
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 89
imp 2505 2520
imp 2521 89
imp 2522 89
imp 239 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
= 780 0
imp 2532 1304
= 296 1306
imp 2534 89
all 2535
imp 2536 89
= 7 1925
imp 2538 89
all 2539
imp 2540 89
* 1306 127
+ 2542 1
= 2543 780
imp 2544 89
imp 2541 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2537 2550
imp 2551 89
imp 2533 2552
imp 2553 89
+ 1306 1
= 2555 51
imp 2556 89
all 2557
imp 2558 89
imp 2559 1302
= 224 1306
imp 2561 89
all 2562
imp 2563 89
v n15
* 5 2565
s 2566
+ 2567 1
= 2568 265
imp 2569 89
all 2570
imp 2571 89
+ 270 2566
= 127 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 258 2580
imp 1222 2581
all 2582
all 2583
imp 2584 1338
imp 2585 89
imp 2586 89
imp 239 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
= 1354 1926
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 1353 2600
imp 2601 89
imp 2602 89
imp 2595 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 424 2608
imp 2564 2609
imp 2610 89
imp 1305 2611
imp 2612 89
imp 2613 89
imp 2560 2614
imp 2615 89
imp 2559 900
imp 2369 900
imp 1069 2581
all 2619
all 2620
imp 2621 1088
imp 2622 89
imp 2623 89
imp 239 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
= 8 1306
imp 2633 89
all 2634
imp 2635 89
= 2235 1926
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2636 2641
imp 2642 89
imp 2643 89
imp 2632 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2374 2649
imp 2564 2650
imp 2651 89
imp 2618 2652
imp 2653 89
imp 2654 89
imp 2617 2655
imp 2656 89
imp 2657 2496
imp 2616 2658
imp 2554 2659
imp 2531 2660
all 2661
all 2662
all 2663
imp 1879 2581
all 2665
all 2666
= 1691 1884
imp 2668 89
all 2669
imp 2670 89
+ 1889 579
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2667 2680
imp 2681 89
imp 2682 89
imp 239 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 1727 1306
imp 2692 89
imp 1725 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 1283 2698
imp 2699 89
imp 1721 2700
imp 2701 89
+ 1925 1
= 2703 51
imp 2704 89
all 2705
imp 2706 89
imp 2707 1302
= 224 1925
imp 2709 89
all 2710
imp 2711 89
v n16
* 5 2713
s 2714
+ 2715 1
= 2716 265
imp 2717 89
all 2718
imp 2719 89
+ 270 2714
= 127 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 258 2728
imp 1222 2729
all 2730
all 2731
imp 2732 1338
imp 2733 89
imp 2734 89
imp 239 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
= 1354 1671
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 1353 2748
imp 2749 89
imp 2750 89
imp 2743 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 424 2756
imp 2712 2757
imp 2758 89
imp 1305 2759
imp 2760 89
imp 2761 89
imp 2708 2762
imp 2763 89
imp 2707 900
imp 2532 900
imp 1069 2729
all 2767
all 2768
imp 2769 1088
imp 2770 89
imp 2771 89
imp 239 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
= 8 1925
imp 2781 89
all 2782
imp 2783 89
= 2344 1671
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2784 2789
imp 2790 89
imp 2791 89
imp 2780 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2537 2797
imp 2712 2798
imp 2799 89
imp 2766 2800
imp 2801 89
imp 2802 89
imp 2765 2803
imp 2804 89
imp 2805 2496
imp 2764 2806
imp 2702 2807
imp 2691 2808
all 2809
all 2810
all 2811
all 2812
imp 1669 2729
all 2814
all 2815
imp 2816 1708
imp 2817 89
imp 2818 89
imp 239 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
= 1727 1925
imp 2828 89
imp 1725 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 1283 2834
imp 2835 89
imp 1721 2836
imp 2837 89
+ 1670 1
= 2839 51
imp 2840 89
all 2841
imp 2842 89
imp 2843 1302
= 224 1670
imp 2845 89
all 2846
imp 2847 89
v n17
* 5 2849
s 2850
+ 2851 1
= 2852 265
imp 2853 89
all 2854
imp 2855 89
+ 270 2850
= 127 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 258 2864
imp 1222 2865
all 2866
all 2867
imp 2868 1338
imp 2869 89
imp 2870 89
imp 239 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 1354 1750
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 1353 2884
imp 2885 89
imp 2886 89
imp 2879 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 424 2892
imp 2848 2893
imp 2894 89
imp 1305 2895
imp 2896 89
imp 2897 89
imp 2844 2898
imp 2899 89
imp 2843 900
= 1306 0
imp 2902 900
= 296 1925
imp 2904 89
all 2905
imp 2906 89
imp 1069 2865
all 2908
all 2909
imp 2910 1088
imp 2911 89
imp 2912 89
imp 239 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
= 8 1670
imp 2922 89
all 2923
imp 2924 89
= 2507 1750
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2925 2930
imp 2931 89
imp 2932 89
imp 2921 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2907 2938
imp 2848 2939
imp 2940 89
imp 2903 2941
imp 2942 89
imp 2943 89
imp 2901 2944
imp 2945 89
imp 2946 1863
imp 2900 2947
imp 2838 2948
imp 2827 2949
all 2950
all 2951
all 2952
all 2953
all 2954
imp 1669 2865
all 2956
all 2957
imp 2958 1708
imp 2959 89
imp 2960 89
imp 239 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
+ 1749 1
= 2970 51
imp 2971 89
all 2972
imp 2973 89
imp 2974 1302
= 224 1749
imp 2976 89
all 2977
imp 2978 89
v n18
* 5 2980
s 2981
+ 2982 1
= 2983 265
imp 2984 89
all 2985
imp 2986 89
+ 270 2981
= 127 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 258 2995
imp 1222 2996
all 2997
all 2998
imp 2999 1338
imp 3000 89
imp 3001 89
imp 239 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
= 1354 2404
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 1353 3015
imp 3016 89
imp 3017 89
imp 3010 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 424 3023
imp 2979 3024
imp 3025 89
imp 1305 3026
imp 3027 89
imp 3028 89
imp 2975 3029
imp 3030 89
imp 2974 900
imp 1069 2996
all 3033
all 3034
imp 3035 1088
imp 3036 89
imp 3037 89
imp 239 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 1826 2404
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 1825 3051
imp 3052 89
imp 3053 89
imp 3046 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 1807 3059
imp 2979 3060
imp 3061 89
imp 1803 3062
imp 3063 89
imp 3064 89
imp 3032 3065
imp 3066 89
imp 3067 1863
imp 3031 3068
imp 1738 3069
imp 2969 3070
all 3071
all 3072
all 3073
all 3074
all 3075
all 3076
hyp
spec 1874 259 3078
spec 3077 127 3079
spec 2955 51 3080
spec 2813 259 3081
spec 2664 112 3082
spec 2502 17 3083
spec 2339 5 3084
spec 2230 1 3085
spec 1909 259 3078
mp 2067 3086 3087
mp 2040 3088 3078
mp 2017 3089 3078
mp 1981 3090 3078
mp 1914 3091 3078
intro 3092
intro 3093
intro 3094
intro 3095
gen 3096
gen 3097
gen 3098
gen 3099
gen 3100
gen 3101
intro 3102
imp 1879 1010
all 3104
all 3105
imp 3106 1898
imp 3107 89
imp 3108 89
imp 239 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
spec 56 1 3078
* 112 127
s 3119
+ 3120 1
= 3121 1884
imp 3122 89
all 3123
imp 3124 89
+ 1889 3119
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 3106 3134
imp 3135 89
imp 3136 89
imp 239 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 1037 3145
spec 887 1 3078
spec 886 0 3147
spec 3146 51 3148
spec 294 1 3078
mp 294 3149 3150
subst 3117 55 1 3118 3151
gen 3152
mp 1910 3103 3153
intro 3154
imp 1743 89
imp 1802 89
imp 428 2225
imp 692 3158
spec 214 17 3078
spec 3159 1 3160
imp 1302 89
imp 1779 89
all 3163
imp 740 2419
all 3165
all 3166
imp 3167 834
imp 3168 89
imp 3169 89
imp 239 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
spec 892 579 3078
spec 3181 17 3182
= 128 17
imp 3184 89
all 3185
imp 3186 89
+ 579 127
+ 3188 1
= 3189 112
imp 3190 89
all 3191
imp 3192 89
= 2115 112
imp 3194 89
all 3195
imp 3196 89
+ 572 5
= 3198 17
imp 3197 3199
= 113 579
imp 3201 89
all 3202
imp 3203 89
imp 3204 900
imp 3205 89
imp 3200 3206
imp 3207 89
= 1739 127
imp 3209 89
all 3210
imp 3211 89
+ 579 17
= 3213 112
imp 3212 3214
= 128 747
imp 3216 89
all 3217
imp 3218 89
imp 3219 1302
imp 3220 89
imp 3215 3221
imp 3222 89
+ 747 5
+ 3224 1
= 3225 127
imp 3226 89
all 3227
imp 3228 89
imp 3229 344
imp 3223 3230
= 2392 259
imp 3232 89
all 3233
imp 3234 89
= 3224 127
imp 3235 3236
= 1297 780
imp 3238 89
all 3239
imp 3240 89
imp 3241 900
imp 3242 89
imp 3237 3243
imp 3244 89
+ 780 5
+ 3246 1
= 3247 259
imp 3248 89
all 3249
imp 3250 89
imp 3251 204
imp 3245 3252
all 3253
= 113 572
imp 3255 89
all 3256
imp 3257 89
= 18 259
imp 3258 3259
= 1848 112
imp 3261 89
all 3262
imp 3263 89
imp 3264 900
imp 3265 89
imp 3260 3266
imp 3267 89
= 159 572
imp 3269 89
all 3270
imp 3271 89
imp 3272 204
imp 3268 3273
all 3274
all 3275
spec 913 17 3078
spec 3276 572 3277
spec 3254 5 3278
spec 3231 112 3279
mp 3208 3280 3078
* 572 5
+ 3282 1
= 3283 747
imp 3284 89
all 3285
imp 3286 89
+ 1925 747
= 169 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 1765
all 3293
all 3294
* 747 112
s 3296
+ 3297 1
+ 780 572
s 3299
* 3300 5
s 3301
= 3298 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 3296
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 89
imp 3295 3316
imp 3317 89
imp 3318 89
imp 239 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2260 1302
imp 2433 2482
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 2265 3333
imp 2402 3334
imp 3335 89
imp 3328 3336
imp 3337 89
imp 3338 89
imp 2397 3339
imp 3340 89
imp 2559 1304
imp 2369 1304
imp 2128 2581
all 3344
all 3345
imp 3346 2147
imp 3347 89
imp 3348 89
imp 239 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 2644
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 2374 3362
imp 2564 3363
imp 3364 89
imp 3343 3365
imp 3366 89
imp 3367 89
imp 3342 3368
imp 3369 89
+ 1670 780
= 169 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 2419
all 3376
all 3377
+ 1306 579
s 3379
* 3380 5
s 3381
= 722 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 112
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
imp 3378 3396
imp 3397 89
imp 3398 89
imp 239 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
+ 747 259
+ 3408 1
= 3409 127
imp 3410 89
all 3411
imp 3412 89
imp 2474 3413
imp 3407 3414
imp 3370 3415
imp 2564 3416
* 259 1
imp 2707 1720
imp 2532 1720
imp 2816 2300
imp 3421 89
imp 3422 89
imp 239 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 2792
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 2537 3436
imp 2712 3437
imp 3438 89
imp 3420 3439
imp 3440 89
imp 3441 89
imp 3419 3442
imp 3443 89
imp 740 2581
all 3445
all 3446
imp 3447 834
imp 3448 89
imp 3449 89
imp 239 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 25 259
imp 3459 89
all 3460
imp 3461 89
imp 2636 3462
imp 3458 3463
imp 3444 3464
imp 2712 3465
all 3466
+ 572 112
imp 2902 1302
imp 2879 2933
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2907 3474
imp 2848 3475
imp 3476 89
imp 3469 3477
imp 3478 89
imp 3479 89
imp 2844 3480
imp 3481 89
imp 740 2729
all 3483
all 3484
imp 3485 834
imp 3486 89
imp 3487 89
imp 239 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 2784 439
imp 3496 3497
imp 3482 3498
imp 2848 3499
all 3500
all 3501
imp 740 2865
all 3503
all 3504
imp 3505 834
imp 3506 89
imp 3507 89
imp 239 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 1394
imp 3031 3517
imp 2979 3518
all 3519
all 3520
all 3521
spec 1401 747 3078
spec 3522 579 3523
spec 3502 17 3524
spec 3467 3468 3525
spec 3417 3418 3526
mp 2402 3527 3078
mp 3341 3528 3078
imp 2128 2419
all 3530
all 3531
imp 3532 2147
imp 3533 89
imp 3534 89
imp 239 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
* 780 112
s 3544
+ 3545 1
= 3546 3382
imp 3547 89
all 3548
imp 3549 89
+ 3387 3544
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3558 89
imp 3378 3559
imp 3560 89
imp 3561 89
imp 239 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3543 3570
+ 1749 572
= 169 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 2581
all 3577
all 3578
* 1306 112
s 3580
+ 3581 1
+ 1925 127
s 3583
* 3584 5
s 3585
= 3582 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 3580
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 3599 89
imp 3579 3600
imp 3601 89
imp 3602 89
imp 239 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3458 3611
all 3612
= 169 1925
imp 3614 89
all 3615
imp 3616 89
imp 3617 1765
all 3618
all 3619
* 2071 5
s 3621
= 1826 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 747
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3620 3636
imp 3637 89
imp 3638 89
imp 239 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
= 169 1670
imp 3648 89
all 3649
imp 3650 89
imp 3651 2419
all 3652
all 3653
* 2234 5
s 3655
= 722 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 112
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
imp 3669 89
imp 3654 3670
imp 3671 89
imp 3672 89
imp 239 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
+ 2403 572
= 169 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 2729
all 3687
all 3688
+ 1670 127
s 3690
* 3691 5
s 3692
= 1182 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 1180
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 89
imp 3689 3707
imp 3708 89
imp 3709 89
imp 239 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3496 3718
all 3719
all 3720
imp 3681 3721
imp 1176 2865
all 3723
all 3724
imp 3725 1200
imp 3726 89
imp 3727 89
imp 239 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3516 3736
all 3737
all 3738
imp 3458 3739
all 3740
spec 1217 747 3078
spec 3741 572 3742
spec 3722 259 3743
mp 3647 3744 3078
spec 3613 112 3745
spec 3571 1 3746
mp 1779 3747 3078
mp 3327 3529 3748
imp 1353 3287
imp 3287 1353
imp 3751 89
imp 3750 3752
* 572 259
+ 3754 1
= 3755 747
imp 3756 89
imp 2027 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 2023 3762
imp 3763 89
imp 2284 3764
imp 3765 89
imp 1802 2018
* 579 572
+ 3768 1
= 3769 780
imp 3770 89
imp 2101 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 1807 3776
imp 3777 89
imp 3767 3778
imp 3779 89
* 579 5
+ 3781 1
= 3782 780
imp 3783 89
all 3784
imp 3785 89
imp 1959 3786
imp 3786 1959
imp 3788 89
imp 3787 3789
imp 3790 89
imp 3780 3791
imp 1807 3792
* 747 17
+ 3794 1
= 3795 1306
imp 3796 89
imp 2269 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 2265 3802
imp 3803 89
imp 2456 3804
imp 3805 89
* 747 5
+ 3807 1
= 3808 1306
imp 3809 89
all 3810
imp 3811 89
imp 204 3812
imp 3812 204
imp 3814 89
imp 3813 3815
imp 3816 89
imp 3806 3817
imp 2265 3818
all 3819
= 1493 1925
imp 3821 89
imp 1492 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 553 3827
imp 3828 89
imp 1488 3829
imp 3830 89
= 1554 1925
imp 3832 89
all 3833
imp 3834 89
imp 204 3835
imp 3835 204
imp 3837 89
imp 3836 3838
imp 3839 89
imp 3831 3840
imp 553 3841
all 3842
all 3843
spec 1568 579 3078
spec 3844 259 3845
spec 3820 127 3846
spec 3793 1 3847
imp 3681 309
imp 3458 309
all 3850
spec 1278 747 3078
= 296 223
imp 3853 89
all 3854
imp 3855 89
= 224 5
imp 3857 89
all 3858
imp 3859 89
imp 3860 309
imp 3856 3861
imp 108 309
imp 305 3863
all 3864
spec 125 51 3078
spec 3865 223 3866
spec 3862 747 3867
spec 102 51 3078
mp 3856 3868 3869
mp 2402 3870 3078
mp 2374 3852 3871
spec 3851 572 3872
spec 3849 259 3873
mp 3647 3874 3078
mp 2023 3848 3875
mp 3766 3876 3078
mp 3750 3078 3078
intro 3878
intro 3879
mp 3753 3877 3880
intro 3881
dne 3882
= 128 127
imp 3884 89
all 3885
imp 3886 89
imp 2396 1304
= 1960 1307
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 1959 3893
imp 3894 89
imp 3895 89
imp 3543 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1283 3901
imp 2402 3902
imp 3903 89
imp 1721 3904
imp 3905 89
imp 3906 89
imp 3888 3907
imp 3908 89
imp 2559 1720
imp 1669 2581
all 3911
all 3912
imp 3913 2300
imp 3914 89
imp 3915 89
imp 239 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 1691 1926
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 2199 3929
imp 3930 89
imp 3931 89
imp 3924 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 2023 3937
imp 2564 3938
imp 3939 89
imp 2284 3940
imp 3941 89
imp 3942 89
imp 3910 3943
imp 3944 89
= 1297 259
imp 3946 89
all 3947
imp 3948 89
imp 3543 1959
imp 3949 3950
imp 3945 3951
imp 2023 3952
imp 2707 2018
imp 3617 2729
all 3955
all 3956
= 722 3622
imp 3958 89
all 3959
imp 3960 89
+ 3627 112
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 3957 3970
imp 3971 89
imp 3972 89
imp 239 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
= 1826 1671
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 1825 3986
imp 3987 89
imp 3988 89
imp 3981 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 1807 3994
imp 2712 3995
imp 3996 89
imp 3767 3997
imp 3998 89
imp 3999 89
imp 3954 4000
imp 4001 89
imp 3458 2199
imp 1858 4003
imp 4002 4004
imp 1807 4005
all 4006
= 2072 1750
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 2474 4012
imp 4013 89
imp 4014 89
imp 2879 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 2265 4020
imp 2848 4021
imp 4022 89
imp 3328 4023
imp 4024 89
imp 4025 89
imp 2844 4026
imp 4027 89
imp 3496 1825
imp 439 4029
imp 4028 4030
imp 2265 4031
all 4032
all 4033
imp 3516 428
imp 439 4035
imp 3031 4036
imp 424 4037
all 4038
all 4039
all 4040
spec 1594 747 3078
spec 4041 127 4042
spec 4034 112 4043
spec 4007 112 4044
spec 3953 1 4045
= 0 127
imp 4047 89
= 2 259
imp 4049 89
all 4050
imp 4051 89
= 0 1
imp 4053 89
imp 4054 309
imp 97 4055
spec 210 0 3078
spec 4056 127 4057
spec 97 127 3078
mp 4052 4058 4059
imp 1601 1304
= 296 1307
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 1583 4066
imp 4067 89
imp 4068 89
imp 3543 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 1610 4074
imp 2402 4075
imp 4076 89
imp 4061 4077
imp 4078 89
imp 4079 89
imp 3888 4080
imp 4081 89
imp 2559 191
= 296 1926
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 1583 4088
imp 4089 89
imp 4090 89
imp 3458 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 1610 4096
imp 2564 4097
imp 4098 89
imp 1602 4099
imp 4100 89
imp 4101 89
imp 4083 4102
imp 4103 89
imp 4104 191
spec 1634 747 3078
spec 4105 112 4106
imp 191 1720
= 169 1926
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 204 4113
imp 4114 89
imp 4115 89
imp 3924 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 309 4121
imp 2564 4122
imp 4123 89
imp 4108 4124
imp 4125 89
imp 4126 89
imp 3910 4127
imp 4128 89
subst 4129 127 0 3078 3078
mp 4082 4107 4130
mp 1304 3078 4131
intro 4132
refl 0
law 4134
subst 191 0 127 3078 4135
mp 1720 4133 4136
intro 4137
mp 4048 4060 4138
mp 1283 4046 4139
mp 3909 4140 3078
spec 92 112 3078
mp 3887 4141 4142
mp 1779 4143 3078
mp 1353 3883 4144
mp 3287 3749 4145
mp 3193 3281 4146
mp 3187 3078 4147
intro 4148
gen 4149
mp 3164 3183 4150
intro 4151
dne 4152
mp 121 3078 4153
intro 4154
refl 17
law 4156
subst 1417 17 0 3078 4157
spec 97 1 3078
subst 204 0 17 4158 4159
mp 121 3078 4160
intro 4161
mp 3162 4155 4162
intro 4163
dne 4164
mp 121 3161 4165
imp 740 1765
all 4167
all 4168
imp 4169 834
imp 4170 89
imp 4171 89
imp 239 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
spec 3181 1 3182
= 25 127
imp 4184 89
all 4185
imp 4186 89
= 113 259
imp 4188 89
all 4189
imp 4190 89
imp 1959 4191
imp 2470 4192
imp 3945 4193
imp 2564 4194
imp 2199 1858
imp 3458 4196
imp 4002 4197
imp 2712 4198
all 4199
imp 1825 439
imp 3496 4201
imp 4028 4202
imp 2848 4203
all 4204
all 4205
spec 3522 127 3523
spec 4206 112 4207
spec 4200 5 4208
spec 4195 1 4209
mp 2402 4210 3078
mp 3909 4211 3078
mp 4180 4212 3078
mp 3751 3078 3078
intro 4214
intro 4215
mp 3753 3877 4216
intro 4217
dne 4218
= 3298 1074
imp 4220 89
all 4221
imp 4222 89
+ 1079 3296
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
imp 1810 4232
imp 4233 89
imp 4234 89
imp 239 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
= 113 112
imp 4244 89
all 4245
imp 4246 89
imp 2433 2474
imp 3887 4248
imp 3370 4249
imp 2374 4250
imp 3458 2636
imp 3462 4252
imp 3444 4253
imp 2537 4254
all 4255
imp 3496 2784
imp 439 4257
imp 3482 4258
imp 2907 4259
all 4260
all 4261
spec 4041 579 4042
spec 4262 17 4263
spec 4256 17 4264
spec 4251 3418 4265
= 0 579
imp 4267 89
= 2 747
imp 4269 89
all 4270
imp 4271 89
spec 4056 579 4057
spec 97 579 3078
mp 4272 4273 4274
subst 191 0 579 3078 4135
mp 2260 3078 4276
intro 4277
mp 4268 4275 4278
mp 2265 4266 4279
mp 3341 4280 3078
spec 92 17 3078
mp 4247 4281 4282
imp 571 2419
all 4284
all 4285
* 780 127
s 4287
+ 4288 1
* 363 5
s 4290
= 4289 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 4287
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 4304 89
imp 4286 4305
imp 4306 89
imp 4307 89
imp 239 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
mp 3200 3078 3078
intro 4317
intro 4318
mp 3207 3078 4319
intro 4320
dne 4321
imp 3204 89
imp 692 89
imp 4324 428
spec 206 17 3078
spec 4325 572 4326
mp 3205 3078 3078
intro 4328
intro 4329
mp 3207 3078 4330
intro 4331
dne 4332
mp 3204 4333 3078
mp 900 3078 4334
intro 4335
mp 4323 4327 4336
mp 3197 4322 4337
+ 1670 579
= 169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 2419
all 4344
all 4345
+ 1306 259
s 4347
* 4348 5
s 4349
= 3546 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 3544
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 89
imp 4346 4364
imp 4365 89
imp 4366 89
imp 239 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 2470 4375
spec 3613 5 3745
spec 4376 1 4377
mp 4180 4378 3078
subst 4316 3198 17 4338 4379
mp 4243 4283 4380
mp 3287 4219 4381
mp 1353 4213 4382
mp 4187 3078 4383
intro 4384
gen 4385
mp 4182 4183 4386
intro 4387
dne 4388
mp 344 3078 4389
intro 4390
= 1 5
refl 1
law 4393
subst 4392 1 0 3078 4394
spec 97 17 3078
subst 428 0 1 4395 4396
mp 344 3078 4397
intro 4398
mp 192 4391 4399
intro 4400
dne 4401
mp 344 4166 4402
intro 4403
= 2392 5
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4409 2269
spec 221 579 3078
spec 4410 51 4411
mp 3156 4412 3078
mp 1748 4404 4413
mp 1476 3078 4414
intro 4415
mp 1859 3078 3078
intro 4417
intro 4418
mp 1861 3078 4419
intro 4420
dne 4421
imp 1601 900
= 296 1142
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 1583 4428
imp 4429 89
imp 4430 89
imp 1821 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 1610 4436
imp 1748 4437
imp 4438 89
imp 4423 4439
imp 4440 89
imp 4441 89
imp 1801 4442
imp 4443 89
imp 2396 191
imp 3178 4069
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 1610 4450
imp 2402 4451
imp 4452 89
imp 1602 4453
imp 4454 89
imp 4455 89
imp 4445 4456
imp 4457 89
imp 4458 191
spec 1634 579 3078
spec 4459 5 4460
imp 191 1302
= 169 1307
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 204 4467
imp 4468 89
imp 4469 89
imp 2433 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 309 4475
imp 2402 4476
imp 4477 89
imp 4462 4478
imp 4479 89
imp 4480 89
imp 2397 4481
imp 4482 89
subst 4483 572 0 3078 3078
mp 4444 4461 4484
refl 5
law 4486
subst 1436 5 0 4485 4487
spec 97 259 3078
subst 2199 0 5 4488 4489
mp 1858 4422 4490
subst 4392 1 0 4491 4394
imp 1601 1302
imp 1779 4431
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 1610 4498
imp 1748 4499
imp 4500 89
imp 4493 4501
imp 4502 89
imp 4503 89
imp 1744 4504
imp 4505 89
spec 4459 17 4460
imp 191 1304
imp 3543 4470
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 309 4513
imp 2402 4514
imp 4515 89
imp 4508 4516
imp 4517 89
imp 4518 89
imp 3888 4519
imp 4520 89
= 1727 0
imp 4522 89
imp 1725 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 1283 4528
imp 4529 89
imp 1721 4530
imp 4531 89
imp 2018 191
= 3283 0
imp 4534 89
imp 2027 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 2023 4540
imp 4541 89
imp 4533 4542
imp 4543 89
imp 4544 191
spec 1664 127 3078
spec 4545 112 4546
= 3755 5
imp 4548 89
imp 2027 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 2023 4554
imp 4555 89
imp 2284 4556
imp 4557 89
subst 4558 572 0 3078 3078
mp 4532 4547 4559
subst 4521 112 0 4560 3078
mp 4506 4507 4561
subst 2225 0 1 4492 4562
mp 1476 3078 4563
intro 4564
mp 3157 4416 4565
intro 4566
dne 4567
mp 1476 3078 4568
intro 4569
imp 2260 191
imp 3178 2482
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 2265 4576
imp 2402 4577
imp 4578 89
imp 4571 4579
imp 4580 89
imp 4581 89
imp 4445 4582
imp 4583 89
imp 4584 191
imp 2396 4585
= 722 1926
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 344 4591
imp 4592 89
imp 4593 89
imp 3458 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 305 4599
imp 2564 4600
imp 4601 89
imp 928 4602
imp 4603 89
imp 4604 89
imp 4083 4605
imp 4606 89
imp 4607 191
imp 2559 4608
all 4609
spec 1589 579 3078
spec 4610 572 4611
spec 4586 5 4612
mp 1743 4613 3078
mp 1847 4614 3078
subst 1436 5 0 4615 4487
subst 2199 0 5 4616 4489
mp 1858 4422 4617
subst 4392 1 0 4618 4394
imp 1720 191
imp 3178 3896
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 1283 4625
imp 2402 4626
imp 4627 89
imp 4620 4628
imp 4629 89
imp 4630 89
imp 4445 4631
imp 4632 89
imp 4633 191
imp 2396 4634
spec 4610 112 4611
spec 4635 17 4636
mp 1743 4637 3078
mp 1800 4638 3078
subst 2225 0 1 4619 4639
mp 1476 3078 4640
intro 4641
mp 3156 4570 4642
intro 4643
dne 4644
intro 4645
intro 4646
intro 4647
intro 4648
intro 4649
gen 4650
gen 4651
gen 4652
gen 4653
gen 4654
gen 4655
gen 4656
gen 4657
mp 1875 3155 4658
intro 4659
imp 900 1601
* 17 0
+ 4662 1
= 4663 0
imp 4664 89
imp 483 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 305 4670
imp 4671 89
imp 4661 4672
imp 4673 89
= 1493 0
imp 4675 89
imp 1492 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 553 4681
imp 4682 89
imp 1488 4683
imp 4684 89
= 1554 0
imp 4686 89
imp 1492 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 553 4692
imp 4693 89
imp 1636 4694
imp 4695 89
imp 4696 104
imp 4685 4697
imp 1304 900
= 147 0
imp 4700 89
imp 1468 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 424 4706
imp 4707 89
imp 4699 4708
imp 4709 89
imp 1304 191
= 1470 0
imp 4712 89
imp 1468 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 424 4718
imp 4719 89
imp 4711 4720
imp 4721 89
imp 4722 104
imp 4710 4723
all 4724
all 4698
all 4726
spec 1650 0 3078
spec 4727 5 4728
spec 4725 1 4729
spec 4698 0 4730
mp 1662 4731 3078
intro 4135
mp 4661 3078 4733
* 5 0
+ 4735 0
= 4736 0
imp 4737 89
imp 305 4738
imp 4739 89
spec 4668 0 3078
mp 305 3078 3078
+ 4662 0
= 4743 1
+ 0 0
add0 0
law 4746
+ 1 0
= 4743 4748
mul0 5
law 4750
refl 4736
law 4752
subst 4749 4735 0 4751 4753
subst 4744 4745 0 4747 4754
mp 4737 4742 4755
intro 4756
mp 4740 4741 4757
intro 4758
intro 4759
mp 4671 4734 4760
intro 4761
mp 4674 4732 4762
intro 4763
gen 4764
gen 4765
mp 1665 4660 4766
intro 4767
mp 1501 3078 3078
intro 4769
intro 4770
mp 1503 3078 4771
intro 4772
dne 4773
= 0 17
imp 4775 89
= 2 112
imp 4777 89
all 4778
imp 4779 89
spec 4056 17 4057
mp 4780 4781 4396
subst 191 0 17 3078 4135
mp 1302 3078 4783
intro 4784
mp 4776 4782 4785
mp 553 4774 4786
= 147 259
imp 4788 89
imp 1468 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 424 4794
imp 4795 89
imp 4699 4796
mp 4795 3078 3078
intro 4798
intro 4799
mp 4797 3078 4800
intro 4801
dne 4802
= 0 112
imp 4804 89
= 2 127
imp 4806 89
all 4807
imp 4808 89
spec 4056 112 4057
spec 97 112 3078
mp 4809 4810 4811
subst 191 0 112 3078 4135
mp 1304 3078 4813
intro 4814
mp 4805 4812 4815
mp 424 4803 4816
= 112 17
imp 4818 187
+ 1459 5
= 4820 259
imp 4821 89
imp 571 4822
imp 4823 89
= 722 572
imp 4825 89
all 4826
imp 4827 89
+ 1726 17
= 4829 572
imp 4830 89
imp 4828 4831
imp 4832 89
+ 1180 1
= 4834 572
imp 4835 89
imp 1725 4836
imp 4837 89
= 127 112
imp 4839 1477
imp 4840 89
imp 4838 4841
imp 4833 4842
= 619 579
imp 4844 89
all 4845
imp 4846 89
+ 3754 112
= 4848 579
imp 4849 89
imp 4847 4850
imp 4851 89
= 3283 579
imp 4853 89
imp 2027 4854
imp 4855 89
= 259 5
imp 2225 89
imp 4857 4858
imp 4859 89
imp 4856 4860
imp 4852 4861
all 4862
= 722 747
imp 4864 89
all 4865
imp 4866 89
+ 3768 17
= 4868 747
imp 4869 89
imp 4867 4870
imp 4871 89
= 3782 747
imp 4873 89
imp 2101 4874
imp 4875 89
= 572 5
imp 4877 1477
imp 4878 89
imp 4876 4879
imp 4872 4880
all 4881
all 4882
= 722 780
imp 4884 89
all 4885
imp 4886 89
+ 3296 17
= 4888 780
imp 4889 89
imp 4887 4890
imp 4891 89
= 3808 780
imp 4893 89
imp 2269 4894
imp 4895 89
imp 4896 1479
imp 4892 4897
all 4898
all 4899
all 4900
= 1460 1306
imp 4902 89
imp 1458 4903
imp 4904 89
= 1470 1306
imp 4906 89
imp 1468 4907
imp 4908 89
imp 4909 1479
imp 4905 4910
all 4911
all 4912
all 4913
all 4914
spec 1486 259 3078
spec 4915 127 4916
spec 4901 112 4917
spec 4883 5 4918
spec 4863 17 4919
spec 4843 1 4920
mp 4824 4921 3078
mp 4791 4922 3078
mp 4818 3078 3078
intro 4924
intro 4925
mp 4819 4923 4926
intro 4927
dne 4928
intro 4929
mp 4788 3078 3078
intro 4931
intro 4932
mp 4790 3078 4933
intro 4934
dne 4935
mp 4788 4930 4936
intro 4937
mp 1468 3078 3078
intro 4939
intro 4940
mp 4790 3078 4941
intro 4942
dne 4943
mp 1468 4938 4944
intro 4945
mp 4791 4946 3078
mp 4818 3078 4947
intro 4948
gen 4949
mp 4793 4817 4950
intro 4951
dne 4952
intro 4953
mp 1494 3078 3078
intro 4955
intro 4956
mp 1496 3078 4957
intro 4958
dne 4959
mp 1494 4954 4960
intro 4961
mp 1492 3078 3078
intro 4963
intro 4964
mp 1496 3078 4965
intro 4966
dne 4967
mp 1492 4962 4968
intro 4969
mp 1497 4970 3078
mp 37 3078 4971
intro 4972
gen 4973
mp 1499 4787 4974
intro 4975
dne 4976
mp 104 3078 4977
intro 4978
mp 1636 3078 3078
intro 4980
intro 4981
mp 1644 3078 4982
intro 4983
dne 4984
mp 1302 4985 3078
subst 4392 1 0 4986 4394
mp 1488 3078 3078
intro 4988
intro 4989
mp 1503 3078 4990
intro 4991
dne 4992
mp 1302 4993 3078
subst 1476 0 1 4987 4994
mp 104 3078 4995
intro 4996
mp 3162 4979 4997
intro 4998
dne 4999
intro 5000
intro 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 1651 4768 5006
intro 5007
mp 1629 3078 3078
intro 5009
intro 5010
mp 1631 3078 5011
intro 5012
dne 5013
mp 1602 3078 3078
intro 5015
intro 5016
mp 1628 5014 5017
intro 5018
dne 5019
mp 1601 5020 4135
intro 5021
gen 5022
gen 5023
mp 1635 5008 5024
intro 5025
imp 1301 89
imp 1918 1304
imp 2128 1941
all 5029
all 5030
imp 5031 2147
imp 5032 89
imp 5033 89
imp 239 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 1968
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 1283 5047
imp 1924 5048
imp 5049 89
imp 1721 5050
imp 5051 89
imp 5052 89
imp 5028 5053
imp 5054 89
imp 1069 1322
all 5056
all 5057
imp 5058 1088
imp 5059 89
imp 5060 89
imp 239 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 1353
imp 897 5070
imp 5055 5071
imp 1283 5072
imp 1924 5073
imp 2119 1720
imp 1689 2300
imp 5076 89
imp 5077 89
imp 239 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 2207
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 2023 5091
imp 2124 5092
imp 5093 89
imp 2284 5094
imp 5095 89
imp 5096 89
imp 5075 5097
imp 5098 89
imp 740 1941
all 5100
all 5101
imp 5102 834
imp 5103 89
imp 5104 89
imp 239 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 1959
imp 3462 5114
imp 5099 5115
imp 2023 5116
imp 2124 5117
all 5118
imp 1779 1834
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 1807 5124
imp 1748 5125
imp 5126 89
imp 2398 5127
imp 5128 89
imp 5129 89
imp 1744 5130
imp 5131 89
imp 740 1686
all 5133
all 5134
imp 5135 834
imp 5136 89
imp 5137 89
imp 239 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 2199
imp 439 5147
imp 5132 5148
imp 1807 5149
imp 1748 5150
all 5151
all 5152
= 1354 1307
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 1353 5158
imp 5159 89
imp 5160 89
imp 2433 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 424 5166
imp 2402 5167
imp 5168 89
imp 1305 5169
imp 5170 89
imp 5171 89
imp 2397 5172
imp 5173 89
imp 4180 428
imp 439 5175
imp 5174 5176
imp 424 5177
imp 2402 5178
all 5179
all 5180
all 5181
spec 1578 127 3078
spec 5182 112 5183
spec 5153 17 5184
spec 5119 5 5185
spec 5074 1 5186
= 1848 5
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5192 1725
spec 221 127 3078
spec 5193 51 5194
mp 5027 5195 3078
mp 1296 5187 5196
mp 424 5197 3078
mp 1375 5198 3078
mp 439 5199 3078
mp 1171 5200 3078
mp 428 3078 5201
intro 5202
imp 243 1157
all 5204
all 5205
imp 5206 1026
imp 5207 89
imp 5208 89
imp 239 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 243 1322
all 5218
all 5219
imp 5220 1026
imp 5221 89
imp 5222 89
imp 239 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 1038
spec 1040 127 3078
spec 5232 1 5233
imp 571 1322
all 5235
all 5236
= 619 4291
imp 5238 89
all 5239
imp 5240 89
+ 4296 127
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 5237 5250
imp 5251 89
imp 5252 89
imp 239 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
= 25 0
imp 5262 89
all 5263
imp 5264 89
spec 1584 5 3078
imp 1918 191
imp 5113 1968
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 1283 5272
imp 1924 5273
imp 5274 89
imp 4620 5275
imp 5276 89
imp 5277 89
imp 5267 5278
imp 5279 89
imp 5280 191
imp 1918 5281
imp 2119 191
= 722 929
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 344 5288
imp 5289 89
imp 5290 89
imp 5146 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 305 5296
imp 2124 5297
imp 5298 89
imp 928 5299
imp 5300 89
imp 5301 89
imp 5283 5302
imp 5303 89
imp 5304 191
imp 2119 5305
all 5306
spec 1589 127 3078
spec 5307 112 5308
spec 5282 17 5309
mp 1301 5310 3078
mp 1375 5311 3078
subst 121 17 0 5312 3078
mp 5265 5266 5313
subst 5261 5 0 5314 3078
mp 5217 5234 5315
subst 4392 1 51 5316 4394
subst 1353 51 1 5317 3078
mp 428 3078 5318
intro 5319
mp 5027 5203 5320
intro 5321
dne 5322
intro 5323
intro 5324
intro 5325
intro 5326
gen 5327
gen 5328
gen 5329
gen 5330
gen 5331
mp 1595 5026 5332
intro 5333
mp 927 3078 3078
intro 5335
intro 5336
mp 979 3078 5337
intro 5338
dne 5339
mp 926 5340 3078
intro 5341
intro 5342
gen 5343
gen 5344
gen 5345
mp 1590 5334 5346
intro 5347
spec 214 1 3078
spec 213 0 5349
mp 1583 5350 3078
mp 97 5351 4159
intro 5352
gen 5353
mp 1585 5348 5354
intro 5355
imp 5280 5272
imp 1283 5357
imp 1924 5358
imp 5304 5296
imp 305 5360
imp 2124 5361
all 5362
spec 985 127 3078
spec 5363 112 5364
spec 5359 17 5365
mp 1296 5366 3078
mp 424 5367 3078
mp 1375 5368 3078
imp 108 692
imp 3187 5370
all 5371
spec 125 5 3078
spec 5372 1 5373
spec 123 127 5374
imp 5058 1124
imp 5376 89
imp 5377 89
imp 239 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
= 128 259
imp 5387 89
all 5388
imp 5389 89
= 1354 1227
imp 5391 89
all 5392
imp 5393 89
+ 1232 259
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5394 5400
imp 5401 89
imp 5402 89
imp 1985 5403
imp 5404 89
imp 5405 89
imp 239 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5042 121
imp 5414 5415
imp 5390 5416
imp 1807 5417
= 1297 572
imp 5419 89
all 5420
imp 5421 89
= 619 2133
imp 5423 89
all 5424
imp 5425 89
+ 2138 127
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 89
imp 2131 5435
imp 5436 89
imp 5437 89
imp 239 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5086 108
imp 5446 5447
imp 5422 5448
imp 2265 5449
all 5450
= 619 1694
imp 5452 89
all 5453
imp 5454 89
+ 1699 127
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 2287 5464
imp 5465 89
imp 5466 89
imp 239 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 1821 108
imp 5475 5476
imp 3264 5477
imp 2374 5478
all 5479
all 5480
imp 2422 1241
imp 5482 89
imp 5483 89
imp 239 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 2470 108
imp 5492 5493
imp 132 5494
imp 2537 5495
all 5496
all 5497
all 5498
spec 1291 259 3078
spec 5499 17 5500
spec 5481 112 5501
spec 5451 5 5502
spec 5418 1 5503
spec 3862 259 3867
mp 3856 5505 3869
mp 1924 5506 3078
mp 2023 5504 5507
mp 897 5508 3078
mp 5386 5509 3078
mp 1349 5510 3078
mp 108 5375 5511
mp 1353 5512 3078
intro 5513
mp 1358 3078 3078
intro 5515
intro 5516
mp 1360 3078 5517
intro 5518
dne 5519
mp 1358 5514 5520
intro 5521
mp 1353 3078 3078
intro 5523
intro 5524
mp 1360 3078 5525
intro 5526
dne 5527
mp 1353 5522 5528
intro 5529
mp 1361 3078 3078
intro 5531
intro 5532
mp 1363 3078 5533
intro 5534
dne 5535
mp 1361 5530 5536
intro 5537
mp 1349 3078 3078
intro 5539
intro 5540
mp 1363 3078 5541
intro 5542
dne 5543
mp 1349 5538 5544
intro 5545
mp 1364 5546 3078
mp 3462 3078 5547
intro 5548
gen 5549
mp 1366 5369 5550
intro 5551
dne 5552
intro 5553
intro 5554
intro 5555
intro 5556
intro 5557
gen 5558
gen 5559
gen 5560
gen 5561
gen 5562
mp 1579 5356 5563
intro 5564
all 1495
imp 5566 89
= 1554 413
imp 5568 89
all 5569
imp 5570 89
= 147 1459
imp 5572 89
all 5573
imp 5574 89
+ 1459 1
= 5576 5
imp 5577 89
all 5578
imp 5579 89
= 147 5
imp 5581 89
all 5582
imp 5583 89
imp 5580 5584
imp 5575 5585
= 4834 17
imp 5587 89
all 5588
imp 5589 89
= 4834 5
imp 5591 89
all 5592
imp 5593 89
imp 108 5594
imp 5590 5595
all 5596
spec 125 70 3078
spec 5597 69 5598
spec 5586 112 5599
= 147 1469
imp 5601 89
all 5602
imp 5603 89
imp 108 5604
imp 3887 5605
* 259 17
+ 5607 1
* 259 5
= 5608 5609
imp 5610 89
all 5611
imp 5612 89
imp 108 5613
imp 3949 5614
all 5615
* 572 17
+ 5617 1
= 5618 148
imp 5619 89
all 5620
imp 5621 89
imp 108 5622
imp 3264 5623
all 5624
all 5625
spec 157 17 3078
spec 5626 17 5627
spec 5616 1 5628
spec 5606 5 5629
mp 4247 5630 4282
mp 204 5631 3078
mp 5571 5600 5632
imp 1474 89
all 5634
imp 5635 89
imp 424 5636
imp 5637 89
imp 4711 5638
imp 5639 89
all 1472
imp 5641 89
imp 5640 5642
= 1403 572
imp 5644 89
imp 483 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 305 5650
imp 5651 89
imp 928 5652
imp 5653 89
all 5645
imp 5655 89
imp 5654 5656
all 5657
spec 1526 112 3078
spec 5658 17 5659
spec 5643 5 5660
mp 1504 5661 3078
mp 5567 5633 5662
intro 5663
mp 1559 3078 5664
= 619 127
imp 5666 89
all 5667
imp 5668 89
spec 181 112 3078
= 619 148
imp 5671 89
all 5672
imp 5673 89
= 1354 146
imp 5675 89
all 5676
imp 5677 89
= 1354 5
imp 5679 89
all 5680
imp 5681 89
imp 5584 5682
imp 5678 5683
= 1960 17
imp 5685 89
all 5686
imp 5687 89
= 1960 5
imp 5689 89
all 5690
imp 5691 89
imp 108 5692
imp 5688 5693
all 5694
spec 125 363 3078
spec 5695 70 5696
spec 5684 112 5697
* 112 168
+ 5699 1
= 5700 148
imp 5701 89
all 5702
imp 5703 89
= 619 5699
imp 5705 89
all 5706
imp 5707 89
* 127 363
= 1354 5709
imp 5710 89
all 5711
imp 5712 89
+ 5709 1
= 5714 5
imp 5715 89
all 5716
imp 5717 89
imp 5718 5682
imp 5713 5719
spec 5695 1544 5696
spec 5720 70 5721
* 127 6
= 1354 5723
imp 5724 89
all 5725
imp 5726 89
imp 5640 5727
imp 424 5728
= 1960 1544
imp 5730 89
all 5731
imp 5732 89
imp 5654 5733
imp 305 5734
all 5735
spec 1552 112 3078
spec 5736 17 5737
spec 5729 5 5738
mp 553 5739 3078
mp 1504 5740 3078
mp 5708 5722 5741
= 722 5
imp 5743 89
all 5744
imp 5745 89
= 5714 1469
imp 5747 89
all 5748
imp 5749 89
imp 5746 5750
imp 3887 5751
spec 5616 6 5628
spec 5752 1 5753
mp 4247 5754 4282
imp 204 89
spec 221 1 3078
spec 220 5 5757
mp 5756 5758 3078
mp 186 5755 5759
mp 5704 5742 5760
mp 5674 5698 5761
mp 1558 5762 3078
mp 5669 5670 5763
intro 5764
dne 5765
intro 5766
mp 1560 5665 5767
intro 5768
intro 5769
intro 5770
gen 5771
gen 5772
gen 5773
gen 5774
mp 1569 5565 5775
intro 5776
mp 1518 3078 3078
intro 5778
intro 5779
mp 1520 3078 5780
intro 5781
dne 5782
mp 305 5783 3078
+ 5 413
s 5785
+ 5786 1
= 5787 5699
imp 5788 89
all 5789
imp 5790 89
= 619 5786
imp 5792 89
all 5793
imp 5794 89
+ 17 1459
s 5796
= 1354 5797
imp 5798 89
all 5799
imp 5800 89
+ 5797 1
= 5802 5
imp 5803 89
all 5804
imp 5805 89
imp 5806 5682
imp 5801 5807
+ 1 69
s 5809
spec 5695 5810 5696
spec 5808 1544 5811
= 363 5810
= 618 1
imp 5814 5682
spec 110 363 3078
spec 5815 5810 5816
= 618 193
= 505 1
* 5 17
+ 1 5820
= 1 5785
= 5785 8
= 318 1100
spec 66 17 3078
spec 5824 5 5825
refl 5809
law 5827
subst 5823 69 5820 5826 5828
subst 5822 5809 5821 5829 5828
+ 5820 1
* 17 112
+ 5832 1
+ 1 5832
= 5833 5834
spec 15 5820 3078
spec 5835 1 5836
= 505 13
refl 1403
law 5839
subst 5838 69 5820 5826 5840
subst 5819 5831 5821 5837 5841
subst 5819 5821 5809 5830 5842
= 1 505
subst 5844 1403 112 3078 5840
subst 2333 1403 5809 5843 5845
refl 363
law 5847
subst 5818 112 5809 5846 5848
mp 5813 5817 5849
mp 5795 5812 5850
+ 112 413
+ 5852 1
= 5853 5699
imp 5854 89
all 5855
imp 5856 89
= 5787 5852
imp 5858 89
all 5859
imp 5860 89
+ 127 1459
= 5802 5862
imp 5863 89
all 5864
imp 5865 89
+ 5862 1
= 5867 5
imp 5868 89
all 5869
imp 5870 89
imp 5871 5806
imp 5866 5872
+ 112 1726
s 5874
+ 5875 1
= 5876 17
imp 5877 89
all 5878
imp 5879 89
= 5876 5
imp 5881 89
all 5882
imp 5883 89
imp 108 5884
imp 5880 5885
all 5886
+ 17 69
spec 125 5810 3078
spec 5887 5888 5889
spec 5873 1544 5890
= 1493 413
imp 5892 89
all 5893
imp 5894 89
= 169 127
imp 5896 89
all 5897
imp 5898 89
+ 127 5
= 5802 5900
imp 5901 89
all 5902
imp 5903 89
imp 5580 5904
imp 5899 5905
+ 112 17
s 5907
+ 5908 1
= 5909 535
imp 5910 89
all 5911
imp 5912 89
imp 108 5913
imp 1458 5914
all 5915
spec 1542 1 3078
spec 1541 17 5917
spec 5916 69 5918
spec 5906 69 5919
mp 483 5920 3078
spec 92 69 3078
mp 5895 5921 5922
mp 5861 5891 5923
= 5888 1544
= 5852 1
imp 5926 5871
spec 110 5888 3078
spec 5927 1544 5928
+ 5820 17
= 1 5699
= 5699 1
+ 51 5
* 17 5933
+ 51 17
* 112 5935
= 5936 1
+ 17 5820
+ 1 112
= 113 5939
spec 15 17 3078
spec 5940 5820 5941
* 17 51
+ 5943 69
* 112 51
+ 5945 413
= 5946 1
= 5852 113
refl 5888
law 5949
subst 5948 69 5820 5826 5950
+ 1 413
= 5946 5952
spec 53 17 3078
refl 5944
law 5955
subst 5953 5943 17 5954 5956
subst 5947 5888 5938 5951 5957
* 112 296
+ 5945 318
= 5959 5960
* 127 8
* 127 1
+ 1469 5963
= 5962 5964
all 5965
spec 74 17 3078
spec 5966 51 5967
spec 5961 5 5968
subst 5937 5944 5938 5958 5969
subst 5937 5938 5930 5942 5970
= 5699 318
= 168 1
+ 5 51
= 25 42
spec 15 5 3078
spec 5975 51 5976
+ 17 51
= 1 5978
= 5978 1
+ 5 0
s 5981
+ 17 0
s 5983
= 5984 193
add0 5
law 5986
refl 5982
law 5988
subst 5985 5981 5 5987 5989
addS 5 0
law 5991
subst 5980 5982 6 5990 5992
refl 5974
law 5994
subst 5979 5974 6 5993 5995
subst 5973 5974 5933 5977 5996
refl 1544
law 5998
subst 5972 6 5933 5997 5999
subst 5932 5934 5930 5971 6000
subst 5931 1544 5930 6001 5999
subst 5926 5938 5930 5942 5951
subst 5926 5930 1544 6002 6003
mp 5925 5929 6004
mp 5857 5924 6005
mp 5791 5851 6006
intro 6007
mp 1404 3078 3078
intro 6009
intro 6010
mp 1406 3078 6011
intro 6012
dne 6013
mp 1404 6008 6014
intro 6015
mp 483 3078 3078
intro 6017
intro 6018
mp 1406 3078 6019
intro 6020
dne 6021
mp 483 6016 6022
intro 6023
mp 1407 6024 3078
mp 5708 3078 6025
intro 6026
gen 6027
mp 1409 5784 6028
intro 6029
dne 6030
intro 6031
intro 6032
gen 6033
gen 6034
gen 6035
mp 1553 5777 6036
intro 6037
+ 618 17
+ 6039 1
= 6040 135
imp 6041 89
all 6042
imp 6043 89
= 1533 6039
imp 6045 89
all 6046
imp 6047 89
+ 259 112
s 6049
+ 6050 1
+ 620 112
= 6051 6052
imp 6053 89
all 6054
imp 6055 89
+ 6052 1
= 6057 5
imp 6058 89
all 6059
imp 6060 89
= 6051 5
imp 6062 89
all 6063
imp 6064 89
imp 6061 6065
imp 6056 6066
+ 1184 1
= 6068 17
imp 6069 89
all 6070
imp 6071 89
= 6068 5
imp 6073 89
all 6074
imp 6075 89
imp 108 6076
imp 6072 6077
all 6078
+ 363 5
s 135
spec 125 6081 3078
spec 6079 6080 6082
spec 6067 25 6083
= 6081 6080
= 1532 1
imp 6086 6065
spec 110 6081 3078
spec 6087 6080 6088
= 1 6039
s 128
= 619 6091
spec 11 112 3078
spec 6092 5 6093
refl 6080
law 6095
subst 6090 6080 6081 6094 6096
mp 6085 6089 6097
mp 6048 6084 6098
= 1354 127
imp 6100 89
all 6101
imp 6102 89
= 6057 5900
imp 6104 89
all 6105
imp 6106 89
imp 121 6107
imp 6103 6108
= 1960 259
imp 6110 89
all 6111
imp 6112 89
+ 846 17
+ 6114 1
= 6115 535
imp 6116 89
all 6117
imp 6118 89
imp 108 6119
imp 6113 6120
all 6121
= 1691 112
imp 6123 89
all 6124
imp 6125 89
+ 1690 17
+ 6127 1
= 6128 135
imp 6129 89
all 6130
imp 6131 89
imp 108 6132
imp 6126 6133
all 6134
all 6135
spec 144 363 3078
spec 6136 17 6137
spec 6122 5 6138
spec 6109 1 6139
mp 1531 6140 3078
mp 108 6141 3078
mp 6044 6099 6142
intro 6143
intro 6144
gen 6145
gen 6146
gen 6147
gen 6148
mp 1543 6038 6149
intro 6150
imp 1430 89
all 6152
= 1 127
imp 900 6154
= 1438 259
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 219 6160
imp 6161 89
imp 305 6162
imp 6163 89
imp 6155 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
spec 1453 17 3078
spec 6169 5 6170
spec 1495 1 3078
= 5576 259
imp 6173 89
imp 1468 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 424 6179
imp 6180 89
imp 1305 6181
imp 6182 89
imp 1304 6154
+ 5963 5
= 6185 259
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 1492 6190
imp 6191 89
imp 424 6192
imp 6193 89
imp 6184 6194
imp 6195 89
imp 6196 1494
imp 6183 6197
= 5608 572
imp 6199 89
imp 1725 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 1283 6205
imp 6206 89
imp 1920 6207
imp 6208 89
= 1 259
imp 1720 6210
+ 3418 5
= 6212 572
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 1468 6217
imp 6218 89
imp 1283 6219
imp 6220 89
imp 6211 6221
imp 6222 89
imp 6223 1471
imp 6209 6224
all 6225
= 1493 579
imp 6227 89
imp 1492 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 553 6233
imp 6234 89
imp 1488 6235
imp 6236 89
= 1 572
imp 1302 6238
= 1419 579
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 483 6244
imp 6245 89
imp 553 6246
imp 6247 89
imp 6239 6248
imp 6249 89
imp 6250 5644
imp 6237 6251
all 6252
all 6253
spec 1516 112 3078
spec 6254 17 6255
spec 6226 5 6256
spec 6198 1 6257
mp 1504 6258 3078
mp 1430 6259 3078
mp 1404 6172 6260
intro 6261
mp 5567 3078 6262
intro 6263
gen 6264
mp 6153 6171 6265
intro 6266
dne 6267
intro 6268
gen 6269
gen 6270
gen 6271
mp 1527 6151 6272
intro 6273
imp 6196 1497
imp 6183 6275
imp 424 6276
imp 6223 1474
imp 6209 6278
imp 1283 6279
all 6280
imp 6250 5647
imp 6237 6282
imp 553 6283
all 6284
all 6285
spec 1510 112 3078
spec 6286 17 6287
spec 6281 5 6288
spec 6277 1 6289
mp 553 6290 4786
mp 1504 6291 3078
mp 1430 6292 3078
mp 1406 6293 6011
intro 6294
dne 6295
mp 1404 3078 6296
intro 6297
mp 1418 3078 3078
intro 6299
intro 6300
mp 1429 3078 6301
intro 6302
dne 6303
mp 1302 6304 3078
spec 3 1 3078
= 413 1
* 0 5
spec 49 5 3078
* 1 17
= 413 6310
refl 69
law 6312
subst 6311 17 0 3078 6313
subst 6307 6308 0 6309 6314
subst 5838 69 0 6315 5840
subst 5819 2 1 6306 6316
subst 5819 1 112 6305 6317
mp 1404 3078 6318
intro 6319
mp 3162 6298 6320
intro 6321
dne 6322
intro 6323
intro 6324
gen 6325
gen 6326
gen 6327
gen 6328
mp 1517 6274 6329
intro 6330
mp 553 4774 3078
= 505 127
imp 6333 89
imp 5899 6334
imp 6335 89
+ 5963 17
= 6337 259
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 5899 6342
imp 6343 89
imp 1458 6339
imp 6345 89
= 1727 572
imp 6347 89
imp 1725 6348
imp 6349 89
= 5 17
imp 6351 89
imp 2225 6352
+ 5609 1
= 6354 572
imp 6355 89
imp 1725 6356
imp 6357 89
= 127 5
imp 6359 1477
imp 6360 89
imp 6358 6361
imp 4833 6362
spec 4863 1 4919
spec 6363 17 6364
mp 4824 6365 3078
mp 6346 6366 3078
mp 6351 3078 3078
intro 6368
intro 6369
mp 6353 6367 6370
intro 6371
dne 6372
subst 6350 5 17 6373 3078
intro 6374
mp 1458 3078 3078
mp 6338 6376 3078
intro 6377
mp 6346 6375 6378
mp 1464 3078 6379
intro 6380
gen 6381
mp 6340 3078 6382
intro 6383
dne 6384
intro 6385
mp 6341 3078 3078
intro 6387
intro 6388
mp 6343 3078 6389
intro 6390
dne 6391
mp 6341 6386 6392
intro 6393
mp 5899 3078 3078
intro 6395
intro 6396
mp 6343 3078 6397
intro 6398
dne 6399
mp 5899 6394 6400
intro 6401
= 5 127
imp 1304 6403
imp 424 6344
imp 6405 89
imp 6404 6406
mp 6405 3078 3078
intro 6408
intro 6409
mp 6407 3078 6410
intro 6411
dne 6412
mp 424 6413 3078
mp 6344 6402 6414
intro 6415
mp 1494 6416 4960
intro 6417
mp 1492 6418 4968
intro 6419
mp 1497 6420 3078
mp 6336 3078 6421
intro 6422
gen 6423
mp 1499 6332 6424
intro 6425
dne 6426
intro 6427
intro 6428
intro 6429
gen 6430
gen 6431
gen 6432
gen 6433
mp 1511 6331 6434
intro 6435
= 259 193
imp 6437 89
all 6438
spec 402 127 3078
= 296 363
imp 6441 89
all 6442
imp 6443 89
= 296 618
imp 6445 89
all 6446
imp 6447 89
imp 1383 309
imp 6448 6449
spec 3865 168 3866
spec 6450 127 6451
imp 97 300
spec 175 0 3078
spec 6453 17 6454
mp 4780 6455 4396
mp 6444 6452 6456
intro 6376
intro 6458
mp 1463 3078 6459
intro 6460
dne 6461
mp 1458 6457 6462
mp 1283 6440 6463
= 127 17
imp 1475 89
imp 6465 6466
imp 6467 89
= 619 6
imp 6469 89
all 6470
imp 6471 89
* 193 127
+ 6473 112
= 6474 572
imp 6475 89
imp 6472 6476
imp 6477 89
* 193 17
+ 6479 5
= 6480 572
imp 6481 89
imp 173 6482
imp 6483 89
= 1297 112
imp 6485 89
all 6486
imp 6487 89
= 259 1
imp 1959 6489
imp 5191 6490
spec 214 127 3078
spec 6491 17 6492
= 722 168
imp 6494 89
all 6495
imp 6496 89
* 6 112
+ 6498 17
= 6499 579
+ 58 127
= 6501 579
imp 6502 428
imp 6500 6503
imp 6497 6504
= 619 363
imp 6506 89
all 6507
imp 6508 89
* 168 5
+ 6510 112
= 6511 747
* 168 1
+ 6513 259
= 6514 747
imp 6515 204
imp 6512 6516
imp 6509 6517
all 6518
= 1354 618
imp 6520 89
all 6521
imp 6522 89
+ 4290 127
= 6524 780
= 644 780
imp 6526 204
imp 6525 6527
imp 6523 6528
all 6529
all 6530
= 626 1306
= 629 1306
imp 6533 204
imp 6532 6534
imp 624 6535
all 6536
all 6537
all 6538
= 626 1925
= 629 1925
imp 6541 204
imp 6540 6542
imp 624 6543
all 6544
all 6545
all 6546
all 6547
spec 638 572 3078
spec 6548 1 6549
spec 6539 5 6550
spec 6531 112 6551
spec 6519 17 6552
spec 6505 127 6553
mp 173 6554 3078
mp 6481 6555 3078
mp 6475 6556 3078
mp 6488 6493 6557
= 1354 168
imp 6559 89
all 6560
imp 6561 89
* 6 259
+ 6563 127
= 6564 579
+ 58 17
= 6566 579
imp 6567 1959
imp 6565 6568
imp 6562 6569
= 1960 363
imp 6571 89
all 6572
imp 6573 89
+ 6510 259
= 6575 747
+ 6513 112
= 6577 747
imp 6578 204
imp 6576 6579
imp 6574 6580
all 6581
= 1691 618
imp 6583 89
all 6584
imp 6585 89
+ 4290 572
= 6587 780
imp 6588 6527
imp 6586 6589
all 6590
all 6591
spec 6539 112 6550
spec 6592 5 6593
spec 6582 127 6594
spec 6570 17 6595
mp 6472 6596 3078
mp 6475 6597 3078
mp 6481 6598 3078
mp 4191 6558 6599
mp 6465 3078 6600
+ 6473 5
= 6474 6602
+ 1 127
= 6604 42
imp 6605 6465
+ 1 259
= 6607 13
imp 6608 4857
all 6609
spec 46 112 3078
spec 6610 5 6611
spec 6606 6473 6612
= 6564 1
= 579 1
= 6499 6566
refl 127
law 6617
subst 6210 127 17 6600 6618
refl 6480
law 6620
subst 6616 17 127 6619 6621
= 1 6499
subst 6623 6480 572 3078 6621
subst 6615 6480 6602 6622 6624
subst 6614 572 6602 6625 3078
mp 6603 6613 6626
mp 1475 6601 6627
intro 6628
intro 6629
mp 6481 3078 3078
intro 6631
intro 6632
mp 6483 3078 6633
intro 6634
dne 6635
mp 6481 6630 6636
intro 6637
mp 173 3078 3078
intro 6639
intro 6640
mp 6483 3078 6641
intro 6642
dne 6643
mp 173 6638 6644
intro 6645
+ 1100 17
= 6647 579
imp 6648 89
imp 5746 6649
imp 6650 89
subst 6651 259 193 3078 3078
mp 6484 6646 6652
intro 6653
mp 6475 3078 3078
intro 6655
intro 6656
mp 6477 3078 6657
intro 6658
dne 6659
mp 6475 6654 6660
intro 6661
mp 6472 3078 3078
intro 6663
intro 6664
mp 6477 3078 6665
intro 6666
dne 6667
mp 6472 6662 6668
intro 6669
* 1 259
+ 6671 127
= 6672 579
imp 6673 89
imp 5682 6674
imp 6675 89
subst 6676 259 193 3078 3078
mp 6478 6670 6677
mp 6468 3078 6678
intro 6679
gen 6680
mp 6439 6464 6681
intro 6682
dne 6683
intro 6684
intro 6685
gen 6686
gen 6687
gen 6688
gen 6689
gen 6690
gen 6691
mp 1487 6436 6692
intro 6693
= 1403 127
imp 6695 89
imp 483 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 309 6704
spec 1415 5 3078
spec 6705 1 6706
spec 4056 1 4057
mp 97 6708 4159
subst 191 0 1 3078 4135
mp 191 3078 6710
intro 6711
mp 4054 6709 6712
mp 309 6707 6713
imp 6153 89
imp 6196 89
all 6716
imp 6717 89
spec 6716 1 3078
imp 1497 6196
imp 1474 6223
all 6721
imp 5647 6250
all 6723
all 6724
spec 1434 112 3078
spec 6725 17 6726
spec 6722 5 6727
spec 6720 1 6728
mp 1407 6729 3078
mp 1430 6719 6730
intro 6731
mp 6718 3078 6732
intro 6733
gen 6734
mp 1409 3078 6735
intro 6736
dne 6737
mp 6715 3078 6738
intro 6739
gen 6740
mp 1412 6714 6741
intro 6742
dne 6743
mp 1452 3078 6744
intro 6745
= 5 5
imp 191 6747
+ 59 17
= 6749 17
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 186 6754
imp 6755 89
imp 309 6756
imp 6757 89
imp 6748 6758
imp 6759 89
spec 1450 5 3078
intro 4487
mp 6748 3078 6762
imp 309 4054
spec 189 0 3078
spec 6764 1 6765
mp 309 6766 3078
mp 4053 6767 4395
intro 6768
dne 6769
intro 6770
mp 6757 6763 6771
intro 6772
mp 6760 6761 6773
intro 6774
mp 1452 3078 6775
intro 6776
mp 192 6746 6777
intro 6778
dne 6779
gen 6780
gen 6781
mp 1454 6694 6782
intro 6783
spec 6764 17 6765
= 296 168
imp 6786 89
all 6787
imp 6788 89
imp 186 309
imp 6789 6790
spec 3865 193 3866
spec 6791 17 6792
spec 6453 1 6454
mp 97 6794 4159
mp 300 6793 6795
mp 483 6796 6022
mp 553 6785 6797
mp 4775 6798 4158
intro 6799
dne 6800
intro 6801
mp 1418 3078 6802
mp 483 3078 6022
spec 1421 5 3078
mp 1404 6805 6014
intro 6806
mp 1423 6804 6807
intro 6808
intro 6809
mp 1427 6803 6810
intro 6811
intro 6812
gen 6813
gen 6814
gen 6815
gen 6816
mp 1435 6784 6817
intro 6818
spec 402 1 3078
mp 309 6820 3078
imp 1641 89
all 6822
imp 6823 89
= 1403 259
imp 6825 89
imp 483 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
subst 1436 5 193 3078 4487
= 7 168
imp 6836 89
all 6837
imp 6838 89
+ 6513 5
= 6840 127
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
all 6848
spec 380 1 3078
spec 379 17 6850
= 7 618
imp 6852 89
all 6853
imp 6854 89
+ 4290 1
= 6856 259
imp 6857 89
imp 6855 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 7 620
imp 6867 89
all 6868
imp 6869 89
+ 625 1
= 6871 572
imp 6872 89
imp 6870 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
spec 6879 1 3078
imp 643 6842
imp 6883 89
spec 6861 5 3078
mp 643 3078 3078
mp 6841 6886 3078
intro 6887
mp 6884 6885 6888
intro 6889
mp 6863 6882 6890
intro 6891
mp 6881 3078 6892
intro 6893
gen 6894
mp 6843 3078 6895
intro 6896
dne 6897
intro 6898
mp 6844 3078 3078
intro 6900
intro 6901
mp 6846 3078 6902
intro 6903
dne 6904
mp 6844 6899 6905
intro 6906
mp 6839 3078 3078
intro 6908
intro 6909
mp 6846 3078 6910
intro 6911
dne 6912
mp 6839 6907 6913
intro 6914
mp 6847 6915 3078
mp 6866 3078 6916
intro 6917
gen 6918
mp 6849 6851 6919
intro 6920
dne 6921
subst 6834 193 5 6835 6922
mp 6824 3078 6923
intro 6924
gen 6925
mp 196 6821 6926
intro 6927
dne 6928
intro 6929
gen 6930
gen 6931
mp 1416 6819 6932
intro 6933
imp 1379 89
imp 1383 89
imp 6936 428
spec 917 17 3078
spec 6937 5 6938
= 1354 17
imp 6940 89
all 6941
imp 6942 89
imp 108 5682
imp 6943 6944
spec 5695 1 5696
spec 6945 112 6946
imp 5069 5682
imp 1531 6948
imp 5055 6949
imp 1283 6950
imp 1924 6951
imp 5113 5692
imp 6943 6953
imp 5099 6954
imp 2023 6955
imp 2124 6956
all 6957
= 1691 5
imp 6959 89
all 6960
imp 6961 89
imp 5146 6962
imp 1379 6963
imp 5132 6964
imp 1807 6965
imp 1748 6966
all 6967
all 6968
imp 4180 1383
imp 1379 6970
imp 5174 6971
imp 424 6972
imp 2402 6973
all 6974
all 6975
all 6976
spec 1392 127 3078
spec 6977 112 6978
spec 6969 17 6979
spec 6958 5 6980
spec 6952 1 6981
mp 1296 6982 3078
spec 3865 1 3866
spec 3864 112 6984
imp 5069 309
imp 5113 309
all 6987
spec 1278 127 3078
spec 3862 127 3867
mp 3856 6990 3869
mp 1296 6991 3078
mp 1283 6989 6992
spec 6988 5 6993
spec 6986 1 6994
mp 1171 6995 3078
mp 309 6985 6996
mp 428 6997 3078
mp 424 6983 6998
mp 1375 6999 3078
mp 1379 7000 3078
mp 1171 7001 3078
mp 1383 6947 7002
mp 428 7003 3078
mp 5669 5670 7004
intro 7005
mp 6935 6939 7006
intro 7007
intro 7008
intro 7009
intro 7010
gen 7011
gen 7012
gen 7013
gen 7014
gen 7015
mp 1402 6934 7016
intro 7017
+ 995 1
= 7019 17
imp 7020 89
all 7021
imp 7022 89
* 17 579
= 1960 7024
imp 7025 89
all 7026
imp 7027 89
+ 7024 1
= 7029 5
imp 7030 89
all 7031
imp 7032 89
imp 7033 5692
imp 7028 7034
= 1691 17
imp 7036 89
all 7037
imp 7038 89
imp 108 6962
imp 7039 7040
all 7041
spec 125 618 3078
spec 7042 6671 7043
spec 7035 5 7044
mp 1358 7045 3078
= 169 1692
imp 7047 89
all 7048
imp 7049 89
imp 7050 1322
all 7051
all 7052
* 112 747
s 7054
+ 7055 1
s 846
* 7057 5
s 7058
= 7056 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 7054
= 17 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 89
imp 7053 7073
imp 7074 89
imp 7075 89
imp 239 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 169 2071
imp 7085 89
all 7086
imp 7087 89
imp 7088 1941
all 7089
all 7090
* 127 780
s 7092
+ 7093 1
s 1690
* 7095 5
s 7096
= 7094 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 7092
= 17 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
imp 7110 89
imp 7091 7111
imp 7112 89
imp 7113 89
imp 239 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 1996 7033
imp 7122 7123
imp 6103 7124
imp 1807 7125
= 169 2234
imp 7127 89
all 7128
imp 7129 89
imp 7130 1686
all 7131
all 7132
s 1692
* 7134 5
s 7135
= 619 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 127
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
imp 7149 89
imp 7133 7150
imp 7151 89
imp 7152 89
imp 239 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 2158 108
imp 7161 7162
imp 6113 7163
imp 2265 7164
all 7165
= 169 2343
imp 7167 89
all 7168
imp 7169 89
imp 7170 1765
all 7171
all 7172
s 2071
* 7174 5
s 7175
= 619 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 127
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 7189 89
imp 7173 7190
imp 7191 89
imp 7192 89
imp 239 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 5476
imp 6126 7202
imp 2374 7203
all 7204
all 7205
spec 5499 363 5500
spec 7206 17 7207
spec 7166 6671 7208
spec 7126 5 7209
mp 2023 7210 5507
mp 1531 7211 3078
* 112 780
s 7213
+ 7214 1
= 7215 7097
imp 7216 89
all 7217
imp 7218 89
+ 7102 7213
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 89
imp 7091 7228
imp 7229 89
imp 7230 89
imp 239 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 5042 7239
imp 850 1686
all 7241
all 7242
* 112 1306
s 7244
+ 7245 1
= 7246 859
imp 7247 89
all 7248
imp 7249 89
+ 864 7244
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
imp 7258 89
imp 7243 7259
imp 7260 89
imp 7261 89
imp 239 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 5146 7270
all 7271
spec 887 259 3078
spec 7272 112 7273
spec 7240 1 7274
mp 1349 7275 3078
mp 7084 7212 7276
mp 5386 7277 3078
mp 7023 7046 7278
intro 7279
mp 1358 7280 5520
intro 7281
mp 1353 7282 5528
intro 7283
mp 1361 7284 5536
intro 7285
mp 1349 7286 5544
intro 7287
mp 1364 7288 3078
mp 6943 3078 7289
intro 7290
gen 7291
mp 1366 5369 7292
intro 7293
dne 7294
intro 7295
intro 7296
intro 7297
intro 7298
intro 7299
gen 7300
gen 7301
gen 7302
gen 7303
gen 7304
mp 1393 7018 7305
intro 7306
= 318 5
imp 7308 89
all 7309
imp 7310 89
imp 192 121
imp 7311 7312
spec 993 5 3078
spec 7313 1 7314
= 1297 127
imp 7316 89
all 7317
imp 7318 89
imp 2128 1322
all 7320
all 7321
= 1354 2133
imp 7323 89
all 7324
imp 7325 89
+ 2138 259
= 17 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 89
imp 7322 7335
imp 7336 89
imp 7337 89
imp 239 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 1349 7311
imp 7346 7347
imp 7319 7348
= 1848 259
imp 7350 89
all 7351
imp 7352 89
imp 1669 1941
all 7354
all 7355
imp 7356 5464
imp 7357 89
imp 7358 89
imp 239 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 5042 990
imp 7367 7368
imp 7353 7369
all 7370
imp 3617 1686
all 7372
all 7373
= 619 3622
imp 7375 89
all 7376
imp 7377 89
+ 3627 127
= 17 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
imp 7386 89
imp 7374 7387
imp 7388 89
imp 7389 89
imp 239 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 1069 1686
all 7399
all 7400
imp 7401 1088
imp 7402 89
imp 7403 89
imp 239 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 990
imp 7398 7413
imp 3197 7414
all 7415
all 7416
imp 1768 1241
imp 7418 89
imp 7419 89
imp 239 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 1821 990
imp 7428 7429
imp 132 7430
all 7431
all 7432
all 7433
spec 1273 127 3078
spec 7434 112 7435
spec 7417 17 7436
spec 7371 5 7437
spec 7349 1 7438
mp 132 7439 3078
mp 1252 7440 3078
mp 1266 7441 3078
mp 990 7315 7442
imp 1349 309
mp 1283 6989 3078
spec 6988 17 7445
spec 7444 1 7446
mp 1266 7447 3078
mp 309 6766 7448
mp 4053 7449 4395
intro 7450
mp 192 7443 7451
intro 7452
intro 7453
intro 7454
intro 7455
gen 7456
gen 7457
gen 7458
gen 7459
gen 7460
mp 1292 7307 7461
intro 7462
imp 1065 309
all 7464
imp 1276 7465
all 7466
imp 1037 309
all 7468
ind 1276
imp 243 830
all 7471
all 7472
imp 7473 1026
imp 7474 89
imp 7475 89
imp 239 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 1038
spec 1040 5 3078
spec 7485 1 7486
mp 1037 7487 3078
subst 4392 1 51 7488 4394
spec 92 51 3078
subst 309 51 1 7489 7490
intro 7491
gen 7492
mp 7469 7470 7493
= 169 1690
imp 7495 89
all 7496
imp 7497 89
imp 7498 944
all 7499
all 7500
s 620
* 7502 5
s 7503
= 722 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 112
= 17 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
imp 7517 89
imp 7501 7518
imp 7519 89
imp 7520 89
imp 239 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 1225 1338
imp 7530 89
imp 7531 89
imp 239 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
* 1 127
= 5 7541
imp 7542 89
imp 7540 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7529 7548
imp 850 1157
all 7550
all 7551
imp 7552 1054
imp 7553 89
imp 7554 89
imp 239 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
= 5 6671
imp 7564 89
imp 5069 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7563 7570
all 7571
spec 1110 17 3078
spec 7572 5 7573
spec 7549 1 7574
mp 1065 7575 3078
mp 1101 3078 3078
intro 7577
intro 7578
mp 1103 3078 7579
intro 7580
dne 7581
subst 1436 5 1100 7582 4487
spec 316 1 3078
spec 315 112 7584
imp 7540 309
spec 7586 1 3078
mp 1099 3078 3078
intro 7588
intro 7589
mp 1103 3078 7590
intro 7591
dne 7592
mp 1099 7587 7593
mp 309 7585 7594
mp 424 7595 3078
subst 309 1100 5 7583 7596
mp 305 3078 7597
intro 7598
gen 7599
mp 1106 7576 7600
intro 7601
dne 7602
intro 7603
gen 7604
intro 7605
gen 7606
mp 7467 7494 7607
intro 7608
gen 7609
mp 1279 7463 7610
intro 7611
imp 5113 89
all 7613
imp 5146 89
all 7615
imp 7616 89
spec 892 259 3078
spec 7617 1 7618
= 5963 112
imp 7620 89
all 7621
imp 7622 89
= 3418 5
imp 7624 89
all 7625
imp 7626 89
imp 5031 7335
imp 7628 89
imp 7629 89
imp 239 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
* 572 112
s 7639
+ 7640 1
= 7641 2133
imp 7642 89
all 7643
imp 7644 89
+ 2138 7639
= 17 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7645 7651
imp 7652 89
imp 7653 89
imp 5031 7654
imp 7655 89
imp 7656 89
imp 239 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
* 579 127
s 7666
+ 7667 1
= 7668 1694
imp 7669 89
all 7670
imp 7671 89
+ 1699 7666
= 17 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
imp 7680 89
imp 1689 7681
imp 7682 89
imp 7683 89
imp 239 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
= 1469 1
imp 5086 7693
imp 7692 7694
imp 3620 7387
imp 7696 89
imp 7697 89
imp 239 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 3620 3970
imp 7707 89
imp 7708 89
imp 239 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 104
imp 7706 7718
all 7719
imp 2459 1124
imp 7721 89
imp 7722 89
imp 239 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 2470 104
imp 7731 7732
all 7733
all 7734
spec 1140 572 3078
spec 7735 127 7736
spec 7720 318 7737
spec 7695 17 7738
imp 571 1686
all 7740
all 7741
= 7668 4291
imp 7743 89
all 7744
imp 7745 89
+ 4296 7666
= 17 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
imp 7754 89
imp 7742 7755
imp 7756 89
imp 7757 89
imp 239 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
+ 1925 579
= 169 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 1686
all 7772
all 7773
* 579 112
s 7775
+ 7776 1
+ 780 259
s 7778
* 7779 5
s 7780
= 7777 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 7775
= 17 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
imp 7794 89
imp 7774 7795
imp 7796 89
imp 7797 89
imp 239 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7412 7806
+ 1670 572
= 169 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 1765
all 7813
all 7814
+ 1306 127
s 7816
* 7817 5
s 7818
= 3298 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 3296
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
imp 7832 89
imp 7815 7833
imp 7834 89
imp 7835 89
imp 239 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 4180 7844
all 7845
= 1960 1694
imp 7847 89
all 7848
imp 7849 89
+ 1699 572
= 17 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7850 7856
imp 7857 89
imp 7858 89
imp 7356 7859
imp 7860 89
imp 7861 89
imp 239 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7374 3970
imp 7871 89
imp 7872 89
imp 239 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 3576 2419
all 7882
all 7883
= 1182 3586
imp 7885 89
all 7886
imp 7887 89
+ 3591 1180
= 17 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7888 7894
imp 7895 89
imp 7896 89
imp 7884 7897
imp 7898 89
imp 7899 89
imp 239 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 3178 7908
all 7909
all 7910
imp 7881 7911
imp 1176 2581
all 7913
all 7914
imp 7915 1200
imp 7916 89
imp 7917 89
imp 239 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 3458 7926
all 7927
all 7928
imp 4180 7929
all 7930
spec 1217 572 3078
spec 7931 259 7932
spec 7912 112 7933
mp 7870 7934 3078
spec 7846 5 7935
spec 7807 1 7936
mp 5113 7937 3078
subst 7766 535 127 3078 7938
mp 7665 7739 7939
mp 7638 7940 3078
= 318 318
= 5963 1469
imp 7943 89
spec 7944 1 3078
refl 318
law 7946
mp 7942 7945 7947
intro 7948
subst 7627 318 17 7941 7949
mp 7623 3078 7950
intro 7951
gen 7952
mp 7614 7619 7953
intro 7954
dne 7955
mp 322 3078 7956
intro 7957
gen 7958
mp 131 3078 7959
intro 7960
dne 7961
intro 7962
intro 7963
intro 7964
gen 7965
gen 7966
gen 7967
gen 7968
gen 7969
mp 1274 7612 7970
intro 7971
+ 747 846
= 169 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 1157
all 7978
all 7979
+ 572 618
s 7981
* 7982 5
s 7983
= 1182 7984
imp 7985 89
all 7986
imp 7987 89
* 1 7984
+ 7989 1180
= 17 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7988 7995
imp 7996 89
imp 7997 89
imp 7980 7998
imp 7999 89
imp 8000 89
imp 239 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 7563 8009
all 8010
imp 1213 8011
all 8012
imp 243 944
all 8014
all 8015
imp 8016 1026
imp 8017 89
imp 8018 89
imp 239 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
+ 579 0
= 169 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 944
all 8033
all 8034
s 1459
+ 8036 1
+ 259 0
s 8038
* 8039 5
s 8040
= 8037 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 1459
= 17 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
imp 8054 89
imp 8035 8055
imp 8056 89
imp 8057 89
imp 239 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8027 8066
all 8067
ind 1213
+ 747 0
= 169 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 1157
all 8075
all 8076
+ 572 0
s 8078
* 8079 5
s 8080
= 722 8081
imp 8082 89
all 8083
imp 8084 89
* 1 8081
+ 8086 112
= 17 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8085 8092
imp 8093 89
imp 8094 89
imp 8077 8095
imp 8096 89
imp 8097 89
imp 239 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
= 1 69
= 70 17
imp 5217 1038
spec 1040 112 3078
spec 8109 1 8110
mp 8027 8111 3078
subst 4392 1 51 8112 4394
spec 53 5 3078
subst 8108 51 1 8113 8114
refl 59
law 8116
subst 8107 59 5 8115 8117
imp 571 1157
all 8119
all 8120
= 1354 4291
imp 8122 89
all 8123
imp 8124 89
+ 4296 259
= 17 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
imp 8133 89
imp 8121 8134
imp 8135 89
imp 8136 89
imp 239 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
+ 112 0
= 1 8146
add0 17
law 8148
refl 5983
law 8150
subst 8147 5983 17 8149 8151
subst 8145 17 5983 8152 3078
subst 8106 5 59 8118 8153
intro 8154
gen 8155
mp 8068 8069 8156
imp 7498 1322
all 8158
all 8159
imp 8160 7518
imp 8161 89
imp 8162 89
imp 239 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
* 1 572
= 5 8172
imp 8173 89
imp 1996 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8171 8179
imp 850 1941
all 8181
all 8182
imp 8183 1054
imp 8184 89
imp 8185 89
imp 239 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
* 1 579
= 5 8195
imp 8196 89
imp 7412 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8194 8202
all 8203
spec 1110 127 3078
spec 8204 5 8205
spec 8180 1 8206
mp 7563 8207 3078
+ 780 1690
= 169 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 1322
all 8214
all 8215
s 2028
+ 8217 1
+ 579 620
s 8219
* 8220 5
s 8221
= 8218 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 2028
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8235 89
imp 8216 8236
imp 8237 89
imp 8238 89
imp 239 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
+ 1306 1692
= 169 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 1941
all 8253
all 8254
s 7973
* 8256 5
s 8257
= 722 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 112
= 17 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
imp 8271 89
imp 8255 8272
imp 8273 89
imp 8274 89
imp 239 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
* 318 259
* 1469 572
= 8285 1
* 112 6671
* 127 995
= 8288 5963
subst 1436 5 6671 3078 4487
refl 8287
law 8291
subst 8289 6671 5 8290 8292
* 1 854
= 1 8288
= 8288 1
* 1100 259
* 959 1
* 5 5963
= 8298 8299
spec 86 1 3078
spec 85 112 8301
spec 8300 259 8302
= 8285 8172
= 5963 7541
spec 66 112 3078
spec 8305 1 8306
refl 8284
law 8308
subst 8304 318 1100 8307 8309
= 1 8285
* 1469 1
* 127 59
= 8312 8313
* 5609 1
* 259 59
= 8315 8316
all 8317
spec 86 112 3078
spec 8318 1 8319
spec 8314 259 8320
subst 8311 8284 8287 8321 8309
subst 8296 8284 8297 8310 8322
subst 8296 8297 8294 8303 8323
subst 8295 8287 8294 8324 8292
subst 8286 8297 8294 8303 8310
subst 8286 8294 8287 8325 8326
subst 8286 8287 148 8293 8327
imp 571 1941
all 8329
all 8330
* 7666 780
s 8332
+ 8333 1
= 8334 4291
imp 8335 89
all 8336
imp 8337 89
+ 4296 8332
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 89
imp 8331 8347
imp 8348 89
imp 8349 89
imp 239 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
+ 127 168
= 6050 1
+ 17 127
+ 51 8361
+ 259 363
= 1 8363
= 8363 1
+ 127 5935
+ 51 112
+ 259 8367
= 8368 1
+ 51 133
+ 51 6049
= 8371 296
= 1297 6607
spec 15 127 3078
spec 8373 17 8374
refl 8370
law 8376
subst 8372 133 8361 8375 8377
+ 259 296
+ 51 1297
= 8379 8380
+ 572 8
+ 5 1848
= 8382 8383
all 8384
spec 34 127 3078
spec 8385 51 8386
spec 8381 17 8387
subst 8369 8370 8362 8378 8388
= 8363 1297
= 363 1
spec 5940 51 5941
+ 112 51
= 1 8393
= 8393 1
s 8146
= 8396 193
refl 5984
law 8398
subst 8397 5983 17 8149 8399
addS 17 0
law 8401
subst 8395 5984 168 8400 8402
refl 5978
law 8404
subst 8394 5978 168 8403 8405
subst 8391 5978 5935 8392 8406
refl 8359
law 8408
subst 8390 168 5935 8407 8409
subst 8365 8366 8362 8389 8410
subst 8364 8359 8362 8411 8409
+ 8361 51
+ 112 259
+ 8414 51
= 8415 1
+ 51 127
+ 17 8417
+ 112 296
+ 51 113
= 8419 8420
+ 127 8
+ 5 128
= 8422 8423
all 8424
spec 34 17 3078
spec 8425 51 8426
spec 8421 127 8427
+ 127 51
+ 17 8429
+ 259 51
+ 112 8431
= 8432 113
spec 8373 51 8374
refl 8430
law 8435
subst 8433 8429 8417 8434 8436
+ 8414 1
+ 112 1297
= 8438 8439
+ 5900 1
= 8441 8422
all 8442
spec 23 17 3078
spec 8443 127 8444
spec 8440 51 8445
subst 8416 8430 8418 8437 8446
subst 8416 8418 8362 8428 8447
s 8361
= 1 8415
+ 8361 0
s 8451
+ 8414 0
s 8453
= 8454 193
add0 8361
law 8456
refl 8452
law 8458
subst 8455 8451 8361 8457 8459
addS 8361 0
law 8461
subst 8416 8452 8449 8460 8462
refl 8413
law 8464
subst 8450 8413 8449 8463 8465
= 6050 193
refl 1532
law 8468
subst 8467 133 8361 8375 8469
subst 8360 8449 8413 8466 8470
subst 8360 8413 8362 8448 8471
subst 8360 8362 8359 8412 8472
+ 780 579
= 169 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 1322
all 8479
all 8480
+ 579 259
s 8482
* 8483 5
s 8484
= 7641 8485
imp 8486 89
all 8487
imp 8488 89
* 1 8485
+ 8490 7639
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8489 8496
imp 8497 89
imp 8498 89
imp 8481 8499
imp 8500 89
imp 8501 89
imp 239 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
+ 1306 747
= 169 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 1941
all 8516
all 8517
s 1172
* 8519 5
s 8520
= 722 8521
imp 8522 89
all 8523
imp 8524 89
* 1 8521
+ 8526 112
= 17 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8525 8532
imp 8533 89
imp 8534 89
imp 8518 8535
imp 8536 89
imp 8537 89
imp 239 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
s 8511
= 169 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 1941
all 8552
all 8553
s 8519
* 8555 5
s 8556
= 7215 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 7213
= 17 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 89
imp 8554 8571
imp 8572 89
imp 8573 89
imp 239 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8546 8582
spec 7272 133 7273
spec 8583 318 8584
= 7777 8521
imp 8586 89
all 8587
imp 8588 89
+ 8526 7775
= 17 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 89
imp 8518 8598
imp 8599 89
imp 8600 89
imp 239 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 1996 8609
spec 8610 1 3078
mp 5069 8611 3078
mp 8510 8585 8612
subst 8358 1532 8359 8473 8613
subst 8283 8284 148 8328 8614
intro 8615
mp 7564 3078 3078
intro 8617
intro 8618
mp 7566 3078 8619
intro 8620
dne 8621
mp 7564 8616 8622
intro 8623
mp 5069 3078 3078
intro 8625
intro 8626
mp 7566 3078 8627
intro 8628
dne 8629
mp 5069 8624 8630
intro 8631
mp 7567 8632 3078
mp 8247 3078 8633
intro 8634
gen 8635
mp 7569 8208 8636
intro 8637
dne 8638
intro 8639
gen 8640
intro 8641
gen 8642
mp 8013 8157 8643
intro 8644
gen 8645
gen 8646
gen 8647
mp 1218 7972 8648
intro 8649
= 619 7504
imp 8651 89
all 8652
imp 8653 89
+ 7509 127
= 17 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8654 8660
imp 8661 89
imp 8662 89
imp 7501 8663
imp 8664 89
imp 8665 89
imp 239 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 7529 104
imp 8674 8675
all 8676
all 8677
imp 1139 8678
all 8679
= 619 226
imp 8681 89
all 8682
imp 8683 89
+ 231 127
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 8692 89
imp 7473 8693
imp 8694 89
imp 8695 89
imp 239 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 7484 104
imp 8704 8705
all 8706
all 8707
ind 1139
imp 8027 1038
spec 1040 17 3078
spec 8710 1 8711
mp 7484 8712 3078
subst 4392 1 51 8713 4394
spec 8710 5 8711
mp 8704 8715 3078
subst 1476 51 1 8714 8716
intro 8717
intro 8718
gen 8719
gen 8720
mp 8708 8709 8721
= 17 7541
imp 8723 89
imp 7540 8724
imp 8725 89
imp 8726 89
all 8727
imp 7050 1157
all 8729
all 8730
= 722 7059
imp 8732 89
all 8733
imp 8734 89
+ 7064 112
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 8731 8744
imp 8745 89
imp 8746 89
imp 239 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 7322 2147
imp 8756 89
imp 8757 89
imp 239 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 7565
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8755 8771
imp 850 1322
all 8773
all 8774
imp 8775 1054
imp 8776 89
imp 8777 89
imp 239 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 1955 8174
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8786 8791
all 8792
spec 1110 112 3078
spec 8793 17 8794
spec 8772 5 8795
mp 8674 8796 3078
= 17 6671
imp 8798 89
imp 8766 8799
imp 8800 89
imp 8801 89
all 8802
= 619 7059
imp 8804 89
all 8805
imp 8806 89
+ 7064 127
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 8731 8816
imp 8817 89
imp 8818 89
imp 239 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 7088 1322
all 8828
all 8829
= 722 7097
imp 8831 89
all 8832
imp 8833 89
+ 7102 112
= 17 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8834 8840
imp 8841 89
imp 8842 89
imp 8830 8843
imp 8844 89
imp 8845 89
imp 239 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 7356 2300
imp 8855 89
imp 8856 89
imp 239 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 8174
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8854 8870
spec 8204 112 8205
spec 8871 5 8872
mp 8827 8873 3078
* 17 572
= 8875 1
mp 8798 3078 3078
intro 8877
intro 8878
mp 8800 3078 8879
intro 8880
dne 8881
subst 1417 17 6671 8882 4157
= 8875 8172
imp 7322 5435
imp 8885 89
imp 8886 89
imp 239 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
= 1354 1694
imp 8896 89
all 8897
imp 8898 89
+ 1699 259
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 7356 8908
imp 8909 89
imp 8910 89
imp 239 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8865 1476
imp 8919 8920
imp 7881 104
imp 7398 8922
all 8923
spec 8924 5 3078
spec 8921 1 8925
= 112 260
imp 8927 89
imp 8895 8928
mp 8895 3078 3078
intro 8930
intro 8931
mp 8929 3078 8932
intro 8933
dne 8934
mp 8895 8926 8935
mp 8766 3078 3078
intro 8937
intro 8938
mp 8800 3078 8939
intro 8940
dne 8941
mp 8766 8936 8942
refl 260
law 8944
subst 8884 5 1 8943 8945
subst 8876 6671 17 8883 8946
mp 8927 3078 3078
intro 8948
intro 8949
mp 8929 3078 8950
intro 8951
dne 8952
subst 2333 260 17 8947 8953
mp 4818 3078 8954
intro 8955
gen 8956
mp 8803 8874 8957
intro 8958
dne 8959
mp 37 3078 8960
intro 8961
gen 8962
mp 8728 8797 8963
intro 8964
dne 8965
intro 8966
intro 8967
gen 8968
gen 8969
intro 8970
gen 8971
mp 8680 8722 8972
gen 8973
mp 1141 8650 8974
intro 8975
imp 8728 89
= 112 6671
imp 8978 89
imp 8766 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
* 620 17
s 8985
= 7 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 5
= 112 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
imp 8999 89
all 9000
= 259 251
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 249 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
all 9011
spec 400 5 3078
spec 9012 1 9013
spec 398 112 9014
= 127 8172
imp 9016 89
imp 8865 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
spec 9020 1 3078
= 127 232
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 230 9028
imp 9029 89
= 572 251
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 249 9035
imp 9036 89
= 572 1149
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 1148 9042
imp 9043 89
imp 9037 9044
imp 1222 9045
all 9046
all 9047
= 169 1227
imp 9049 89
all 9050
imp 9051 89
+ 1232 17
= 127 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
imp 9060 89
imp 9048 9061
imp 9062 89
imp 9063 89
imp 9030 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
spec 8764 17 3078
* 51 17
s 9071
= 224 9072
imp 9073 89
all 9074
imp 9075 89
* 1 9072
+ 9077 51
= 112 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9076 9083
imp 9084 89
* 263 127
s 9086
= 931 9087
imp 9088 89
all 9089
imp 9090 89
* 1 9087
+ 9092 929
= 259 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9091 9098
imp 9099 89
imp 804 9100
imp 1069 9101
all 9102
all 9103
imp 9104 9000
imp 9105 89
imp 9106 89
imp 9085 9107
imp 9108 89
spec 9067 5 3078
mp 9085 3078 3078
= 722 1692
imp 9112 89
all 9113
imp 9114 89
= 7 444
imp 9116 89
all 9117
imp 9118 89
* 1 444
+ 9120 5
= 572 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9119 9126
imp 9127 89
s 363
* 9129 259
s 9130
= 1144 9131
imp 9132 89
all 9133
imp 9134 89
* 1 9131
+ 9136 1142
= 572 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9135 9142
imp 9143 89
imp 9128 9144
imp 9115 9145
* 263 572
s 9147
= 1309 9148
imp 9149 89
all 9150
imp 9151 89
* 1 9148
+ 9153 1307
= 579 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9152 9159
imp 9160 89
imp 588 9161
imp 7088 9162
all 9163
spec 9164 5 3078
spec 9146 1 9165
= 2115 1690
imp 9167 89
all 9168
imp 9169 89
= 1739 5
imp 9171 89
all 9172
imp 9173 89
imp 9174 5746
imp 4867 9175
= 619 17
imp 9177 89
all 9178
imp 9179 89
imp 108 1383
imp 9180 9181
all 9182
spec 125 6 3078
spec 9183 572 9184
spec 9176 846 9185
mp 1069 9186 3078
spec 102 572 3078
mp 9170 9187 9188
mp 7498 9166 9189
mp 804 9190 3078
intro 9191
intro 9192
gen 9193
gen 9194
mp 9104 3078 9195
mp 8999 9196 3078
intro 9197
mp 9106 9111 9198
intro 9199
mp 9109 9110 9200
intro 9201
mp 9069 9070 9202
intro 9203
mp 8766 3078 9204
* 7502 17
s 9206
= 997 9207
imp 9208 89
all 9209
imp 9210 89
* 1 9207
+ 9212 995
= 112 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9211 9218
imp 9219 89
= 619 9207
imp 9221 89
all 9222
imp 9223 89
+ 9212 127
= 112 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9224 9230
imp 9231 89
* 7057 112
s 9233
= 1354 9234
imp 9235 89
all 9236
imp 9237 89
* 1 9234
+ 9239 259
= 127 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
= 7 9234
imp 9248 89
all 9249
imp 9250 89
+ 9239 5
= 127 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 2333
imp 9247 9260
* 7095 127
s 9262
= 169 9263
imp 9264 89
all 9265
imp 9266 89
* 1 9263
+ 9268 17
= 259 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9267 9274
imp 9275 89
= 7 9263
imp 9277 89
all 9278
imp 9279 89
+ 9268 5
= 259 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9280 9286
imp 9287 89
imp 9288 104
imp 9276 9289
all 9290
= 169 444
imp 9292 89
all 9293
imp 9294 89
+ 9120 17
= 572 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9128 104
imp 9303 9304
all 9305
all 9306
= 579 522
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 520 9312
imp 9313 89
= 579 674
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 673 9319
imp 9320 89
imp 9321 104
imp 9314 9322
all 9323
all 9324
all 9325
spec 687 17 3078
spec 9326 5 9327
spec 9307 618 9328
spec 9291 112 9329
spec 9261 6671 9330
mp 9232 9331 3078
= 1354 620
imp 9333 89
all 9334
imp 9335 89
= 1960 846
imp 9337 89
all 9338
imp 9339 89
* 846 112
s 9341
= 7 9342
imp 9343 89
all 9344
imp 9345 89
* 1 9342
+ 9347 5
= 127 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9346 9353
imp 9354 89
= 817 9234
imp 9356 89
all 9357
imp 9358 89
+ 9239 815
= 127 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9359 9365
imp 9366 89
imp 9355 9367
imp 9340 9368
imp 7498 9101
all 9370
spec 9371 127 3078
spec 9369 1 9372
spec 92 618 3078
mp 9336 9373 9374
mp 8999 9375 3078
mp 9220 9332 9376
mp 8978 9205 9377
intro 9378
mp 8981 9023 9379
intro 9380
mp 9022 3078 9381
intro 9382
gen 9383
mp 9001 9015 9384
intro 9385
dne 9386
intro 9387
mp 1053 3078 3078
intro 9389
intro 9390
mp 1055 3078 9391
intro 9392
dne 9393
mp 1053 9388 9394
intro 9395
mp 853 3078 3078
intro 9397
intro 9398
mp 1055 3078 9399
intro 9400
dne 9401
mp 853 9396 9402
intro 9403
mp 1056 3078 3078
intro 9405
intro 9406
mp 1058 3078 9407
intro 9408
dne 9409
mp 1056 9404 9410
intro 9411
mp 239 3078 3078
intro 9413
intro 9414
mp 1058 3078 9415
intro 9416
dne 9417
mp 239 9412 9418
intro 9419
mp 1059 9420 3078
mp 8984 3078 9421
intro 9422
gen 9423
mp 1061 3078 9424
intro 9425
dne 9426
mp 8977 3078 9427
intro 9428
gen 9429
mp 1064 3078 9430
intro 9431
dne 9432
intro 9433
gen 9434
gen 9435
gen 9436
mp 1111 8976 9437
intro 9438
= 5 51
= 17 51
= 619 9072
imp 9442 89
all 9443
imp 9444 89
+ 9077 127
= 112 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9445 9451
imp 9452 89
= 7 9072
imp 9454 89
all 9455
imp 9456 89
+ 9077 5
= 112 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9457 9463
imp 9464 89
imp 9465 2225
imp 9453 9466
* 51 112
s 9468
= 169 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 17
= 127 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
= 7 9469
imp 9483 89
all 9484
imp 9485 89
+ 9474 5
= 127 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 104
imp 9482 9495
all 9496
= 572 522
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 520 9502
imp 9503 89
= 572 674
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 673 9509
imp 9510 89
imp 9511 104
imp 9504 9512
all 9513
all 9514
all 9515
spec 687 5 3078
spec 9516 1 9517
spec 685 0 9518
spec 9497 17 9519
spec 9467 51 9520
mp 1025 9521 3078
mp 239 9522 3078
intro 9523
mp 1025 3078 3078
intro 9525
intro 9526
mp 1027 3078 9527
intro 9528
dne 9529
mp 1025 9524 9530
intro 9531
mp 1013 3078 3078
intro 9533
intro 9534
mp 1027 3078 9535
intro 9536
dne 9537
mp 1013 9532 9538
intro 9539
mp 1028 3078 3078
intro 9541
intro 9542
mp 1030 3078 9543
intro 9544
dne 9545
mp 1028 9540 9546
intro 9547
mp 1030 3078 9415
intro 9549
dne 9550
mp 239 9548 9551
intro 9552
mp 1031 9553 3078
mp 9441 3078 9554
intro 9555
gen 9556
mp 1033 3078 9557
intro 9558
dne 9559
mp 9440 3078 9560
intro 9561
gen 9562
mp 1036 3078 9563
intro 9564
dne 9565
intro 9566
gen 9567
gen 9568
mp 1041 9439 9569
intro 9570
= 1554 17
imp 9572 89
all 9573
imp 9574 89
= 113 148
imp 9576 89
all 9577
imp 9578 89
= 128 146
imp 9580 89
all 9581
imp 9582 89
imp 5584 692
imp 9583 9584
= 1297 17
imp 9586 89
all 9587
imp 9588 89
imp 1853 89
all 9590
imp 9591 89
imp 108 9592
imp 9589 9593
all 9594
spec 125 17 3078
spec 9595 70 9596
spec 9585 5 9597
= 128 1469
imp 9599 89
all 9600
imp 9601 89
imp 309 9602
spec 339 17 3078
spec 9603 1 9604
mp 309 9605 6713
mp 9579 9598 9606
= 148 1
imp 9608 5584
spec 110 70 3078
spec 9609 5 9610
mp 987 9611 3078
mp 9575 9607 9612
intro 9613
mul0 17
law 9615
= 148 318
refl 70
law 9618
subst 9617 1 0 3078 9619
subst 9608 4662 0 9616 9620
= 1 148
subst 9622 70 5 3078 9619
subst 1476 70 0 9621 9623
mp 900 3078 9624
intro 9625
mp 192 9614 9626
mp 117 3078 9627
intro 9628
gen 9629
mp 989 3078 9630
intro 9631
dne 9632
intro 9633
intro 9634
gen 9635
gen 9636
mp 994 9571 9637
intro 9638
mp 977 3078 3078
intro 9640
intro 9641
mp 979 3078 9642
intro 9643
dne 9644
mp 974 3078 3078
intro 9646
intro 9647
mp 976 9645 9648
intro 9649
dne 9650
mp 922 9651 3078
mp 305 9652 3078
intro 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
mp 986 9639 9659
intro 9660
mp 186 3078 5759
intro 9662
dne 9663
intro 9664
gen 9665
gen 9666
mp 918 9661 9667
intro 9668
+ 5 112
+ 9670 1
+ 17 112
= 9671 9672
imp 9673 89
all 9674
imp 9675 89
= 19 135
imp 9677 89
all 9678
imp 9679 89
imp 9680 439
spec 166 1 3078
spec 165 5 9682
spec 9681 17 9683
= 159 9672
imp 9685 89
all 9686
imp 9687 89
= 9671 135
imp 9689 89
all 9690
imp 9691 89
+ 8361 1
= 9693 133
imp 9694 89
all 9695
imp 9696 89
= 134 5
imp 9698 89
all 9699
imp 9700 89
= 9693 5
imp 9702 89
all 9703
imp 9704 89
imp 9701 9705
imp 9697 9706
+ 5 17
= 8438 17
imp 9709 89
all 9710
imp 9711 89
= 8438 5
imp 9713 89
all 9714
imp 9715 89
imp 108 9716
imp 9712 9717
all 9718
spec 125 42 3078
spec 9719 25 9720
spec 9707 9708 9721
= 42 25
= 9670 1
imp 9724 9705
spec 110 42 3078
spec 9725 25 9726
= 1 135
spec 5940 1 5941
refl 25
law 9730
subst 9728 25 42 9729 9731
mp 9723 9727 9732
mp 9692 9722 9733
= 128 9672
imp 9735 89
all 9736
imp 9737 89
= 134 259
imp 9739 89
all 9740
imp 9741 89
imp 9592 9701
imp 9742 9743
+ 6049 1
= 9745 17
imp 9746 89
all 9747
imp 9748 89
= 9745 5
imp 9750 89
all 9751
imp 9752 89
imp 108 9753
imp 9749 9754
all 9755
spec 125 25 3078
spec 9756 112 9757
spec 9744 9708 9758
mp 908 9759 3078
= 112 9708
imp 2333 9592
spec 110 112 3078
spec 9762 9708 9763
spec 5940 5 5941
= 1 5907
mp 899 3078 3078
intro 9767
intro 9768
mp 903 3078 9769
intro 9770
dne 9771
= 113 135
imp 9773 89
all 9774
imp 9775 89
= 128 133
imp 9777 89
all 9778
imp 9779 89
imp 9701 692
imp 9780 9781
spec 9595 25 9596
spec 9782 112 9783
= 25 25
spec 9774 1 3078
mp 9785 9786 9731
intro 9787
mp 9776 9784 9788
mp 908 9789 3078
mp 897 9772 9790
refl 18
law 9792
subst 9766 18 112 9791 9793
subst 2333 18 9708 9765 9794
mp 9761 9764 9795
mp 9738 9760 9796
mp 9688 9734 9797
mp 9676 9684 9798
intro 9799
intro 9800
gen 9801
gen 9802
gen 9803
gen 9804
mp 914 9669 9805
intro 9806
imp 1065 89
all 9808
imp 9809 89
imp 891 9810
all 9811
imp 1037 89
all 9813
imp 9814 89
ind 891
spec 9813 51 3078
mp 294 9817 3150
intro 9818
mp 9815 9816 9819
imp 7529 89
all 9821
imp 9822 89
spec 9821 6310 3078
* 112 572
s 9825
+ 9826 1
= 9827 7504
imp 9828 89
all 9829
imp 9830 89
+ 7509 9825
= 17 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9831 9837
imp 9838 89
imp 9839 89
imp 7501 9840
imp 9841 89
imp 9842 89
imp 239 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 1099 9851
* 112 579
s 9853
+ 9854 1
= 9855 859
imp 9856 89
all 9857
imp 9858 89
+ 864 9853
= 17 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 9867 89
imp 7552 9868
imp 9869 89
imp 9870 89
imp 239 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 1171 9879
all 9880
spec 887 17 3078
spec 9881 5 9882
spec 9852 1 9883
mp 845 9884 3078
mp 884 9824 9885
intro 9886
mp 9823 3078 9887
intro 9888
gen 9889
mp 890 3078 9890
intro 9891
dne 9892
intro 9893
gen 9894
mp 9812 9820 9895
gen 9896
mp 893 9807 9897
intro 9898
* 127 572
s 9900
+ 9901 1
= 9902 7504
imp 9903 89
all 9904
imp 9905 89
+ 7509 9900
= 17 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9906 9912
imp 9913 89
imp 9914 89
imp 7501 9915
imp 9916 89
imp 9917 89
imp 239 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
* 259 579
s 9927
+ 9928 1
= 9929 7059
imp 9930 89
all 9931
imp 9932 89
+ 7064 9927
= 17 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9933 9939
imp 9940 89
imp 9941 89
imp 8731 9942
imp 9943 89
imp 9944 89
imp 239 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
= 7 441
imp 9954 89
all 9955
imp 9956 89
* 1 441
+ 9958 5
= 572 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
imp 9966 258
imp 7050 9967
all 9968
all 9969
imp 9970 89
imp 9941 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 588 258
imp 7088 9979
all 9980
all 9981
imp 9982 89
imp 8842 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
* 17 127
= 780 749
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 746 9997
imp 9998 89
imp 9999 258
imp 740 10000
all 10001
all 10002
imp 10003 89
imp 736 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
all 10012
all 10013
spec 772 5 3078
spec 10014 1 10015
spec 770 363 10016
spec 9991 9992 10017
* 572 747
s 10019
+ 10020 1
= 10021 7097
imp 10022 89
all 10023
imp 10024 89
+ 7102 10019
= 17 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10025 10031
imp 10032 89
imp 10033 89
imp 8830 10034
imp 10035 89
imp 10036 89
imp 239 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 7130 1941
all 10046
all 10047
* 579 780
s 10049
+ 10050 1
= 10051 7136
imp 10052 89
all 10053
imp 10054 89
+ 7141 10049
= 17 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10055 10061
imp 10062 89
imp 10063 89
imp 10048 10064
imp 10065 89
imp 10066 89
imp 239 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
= 112 232
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 230 10080
imp 10081 89
= 259 1314
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 1313 10087
imp 10088 89
imp 9008 10089
imp 7088 10090
all 10091
all 10092
= 112 10026
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10025 10098
imp 10099 89
imp 10100 89
imp 10093 10101
imp 10102 89
imp 10103 89
imp 10082 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
spec 10073 5 3078
spec 10107 1 3078
= 224 9469
imp 10112 89
all 10113
imp 10114 89
+ 9474 51
= 127 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10115 10121
imp 10122 89
= 296 846
imp 10124 89
all 10125
imp 10126 89
= 296 1690
imp 10128 89
all 10129
imp 10130 89
* 51 127
s 10132
= 7 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 5
= 259 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
imp 10146 9465
imp 10131 10147
spec 9969 0 3078
spec 10148 51 10149
spec 300 259 3078
mp 10127 10150 10151
mp 10123 10152 3078
mp 239 3078 10153
= 5 579
imp 10155 89
* 263 259
s 10157
= 1144 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 1142
= 572 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
+ 263 1
= 10172 1692
imp 10173 89
all 10174
imp 10175 89
+ 9129 1
= 10177 2071
imp 10178 89
all 10179
imp 10180 89
* 9129 572
s 10182
= 7 10183
imp 10184 89
all 10185
imp 10186 89
* 1 10183
+ 10188 5
= 579 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10187 10194
imp 10195 89
* 9129 127
s 10197
= 7 10198
imp 10199 89
all 10200
imp 10201 89
* 1 10198
+ 10203 5
= 259 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10202 10209
imp 10210 89
imp 10196 10211
imp 10181 10212
* 1 747
imp 756 9966
imp 7130 10215
all 10216
spec 10217 6 3078
spec 10213 10214 10218
= 10177 6
imp 10220 89
all 10221
imp 10222 89
imp 5746 10223
spec 175 6 3078
spec 10224 579 10225
mp 1222 10226 3078
mp 10176 10219 10227
* 363 572
s 10229
= 7 10230
imp 10231 89
all 10232
imp 10233 89
* 1 10230
+ 10235 5
= 579 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10234 10241
imp 10242 89
= 1309 10183
imp 10244 89
all 10245
imp 10246 89
+ 10188 1307
= 579 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10243 10255
imp 4887 10256
* 263 579
s 10258
= 1928 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 1926
= 747 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
imp 756 10272
imp 1669 10273
all 10274
spec 10275 5 3078
spec 10257 1 10276
mp 1222 10277 3078
all 10217
imp 7170 790
all 10280
all 10281
= 722 2071
imp 10283 89
all 10284
imp 10285 89
imp 681 10243
imp 10286 10287
imp 10282 10288
= 169 2506
imp 10290 89
all 10291
imp 10292 89
* 168 780
s 10294
= 7 10295
imp 10296 89
all 10297
imp 10298 89
* 1 10295
+ 10300 5
= 1306 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10299 10306
imp 10307 89
imp 10308 756
imp 10293 10309
all 10310
all 10311
imp 9966 756
imp 7130 10313
imp 10312 10314
all 10315
* 168 1306
s 10317
= 7 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 5
= 1925 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 10331 789
imp 571 10332
all 10333
all 10334
imp 588 789
imp 797 10336
imp 10335 10337
all 10338
all 10339
* 168 1925
s 10341
= 7 10342
imp 10343 89
all 10344
imp 10345 89
* 1 10342
+ 10347 5
= 1670 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10346 10353
imp 10354 89
= 1306 581
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 578 10360
imp 10361 89
imp 10355 10362
imp 571 10363
all 10364
all 10365
= 747 700
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 698 10371
imp 10372 89
imp 10373 10308
imp 797 10374
imp 10366 10375
all 10376
all 10377
all 10378
* 168 1670
s 10380
= 7 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 5
= 1749 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 588
imp 571 10395
all 10396
all 10397
imp 804 10331
imp 797 10399
imp 10398 10400
all 10401
all 10402
all 10403
all 10404
= 2403 782
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 779 10410
imp 10411 89
imp 10412 588
imp 571 10413
all 10414
all 10415
= 1670 581
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 578 10421
imp 10422 89
imp 804 10423
imp 797 10424
imp 10416 10425
all 10426
all 10427
all 10428
all 10429
all 10430
spec 813 259 3078
spec 10431 127 10432
spec 10405 112 10433
spec 10379 17 10434
spec 10340 1690 10435
spec 10316 5 10436
spec 10289 1 10437
mp 10279 10438 3078
mp 7050 10439 3078
mp 258 10440 3078
mp 9966 10278 10441
mp 10171 10228 10442
intro 10443
= 25 747
imp 10445 89
all 10446
imp 10447 89
imp 1477 5746
imp 121 10449
spec 210 5 3078
spec 10450 579 10451
= 722 6
imp 10453 89
all 10454
imp 10455 89
imp 10456 121
spec 332 5 3078
spec 10457 579 10458
mp 7050 10459 3078
mp 10448 10452 10460
mp 10156 10461 3078
mp 1222 10444 10462
mp 1156 3078 10463
intro 10464
* 17 1306
s 10466
+ 10467 1
s 6
* 10469 127
s 10470
= 10468 10471
imp 10472 89
all 10473
imp 10474 89
* 1 10471
+ 10476 10466
= 259 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10475 10482
imp 10483 89
subst 1436 5 579 3078 4487
* 7174 127
s 10486
= 1309 10487
imp 10488 89
all 10489
imp 10490 89
* 1 10487
+ 10492 1307
= 259 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10491 10498
imp 10499 89
* 1692 112
s 10501
= 7 10502
imp 10503 89
all 10504
imp 10505 89
* 1 10502
+ 10507 5
= 127 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10506 10513
imp 10514 89
= 1691 10502
imp 10516 89
all 10517
imp 10518 89
+ 10507 579
= 127 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10519 10525
imp 10526 89
* 2071 127
s 10528
= 1826 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 747
= 259 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
= 7 10529
imp 10543 89
all 10544
imp 10545 89
+ 10534 5
= 259 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 6615
imp 10542 10555
* 2234 259
s 10557
= 169 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 17
= 572 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
= 7 10558
imp 10572 89
all 10573
imp 10574 89
+ 10563 5
= 572 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10575 10581
imp 10582 89
imp 10583 104
imp 10571 10584
all 10585
= 169 10230
imp 10587 89
all 10588
imp 10589 89
+ 10235 17
= 579 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
imp 10243 104
imp 10598 10599
all 10600
all 10601
= 747 522
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 520 10607
imp 10608 89
= 747 674
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 673 10614
imp 10615 89
imp 10616 104
imp 10609 10617
all 10618
all 10619
all 10620
spec 687 112 3078
spec 10621 17 10622
spec 10602 579 10623
spec 10586 572 10624
spec 10556 1 10625
* 1692 259
s 10627
= 1691 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 579
= 572 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
= 1826 1692
imp 10642 89
all 10643
imp 10644 89
= 2072 2071
imp 10646 89
all 10647
imp 10648 89
* 2071 572
s 10650
= 7 10651
imp 10652 89
all 10653
imp 10654 89
* 1 10651
+ 10656 5
= 579 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10655 10662
imp 10663 89
imp 10664 10554
imp 10649 10665
spec 10217 579 3078
spec 10666 572 10667
spec 92 1690 3078
mp 10645 10668 10669
mp 10641 10670 3078
mp 10527 10626 10671
= 169 485
imp 10673 89
all 10674
imp 10675 89
* 1 485
+ 10677 17
= 259 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10676 10683
imp 10684 89
subst 10685 5 579 3078 3078
mp 10515 10672 10686
subst 10500 572 1 10687 3078
subst 10484 579 5 10485 10688
mp 1156 3078 10689
intro 10690
mp 10156 10465 10691
intro 10692
dne 10693
intro 10694
intro 10695
gen 10696
gen 10697
mp 8731 3078 10698
mp 9941 10699 3078
intro 10700
mp 9944 10154 10701
intro 10702
mp 9947 10111 10703
intro 10704
mp 10109 10110 10705
intro 10706
intro 10707
mp 9970 3078 3078
intro 10709
intro 10710
mp 9972 3078 10711
intro 10712
dne 10713
mp 9970 10708 10714
intro 10715
mp 9941 3078 3078
intro 10717
intro 10718
mp 9972 3078 10719
intro 10720
dne 10721
mp 9941 10716 10722
intro 10723
mp 9973 10724 3078
mp 10075 3078 10725
intro 10726
gen 10727
mp 9975 3078 10728
intro 10729
dne 10730
mp 10045 3078 10731
intro 10732
gen 10733
mp 9978 10018 10734
intro 10735
dne 10736
intro 10737
mp 736 3078 3078
intro 10739
intro 10740
mp 835 3078 10741
intro 10742
dne 10743
mp 736 10738 10744
intro 10745
mp 833 3078 3078
intro 10747
intro 10748
mp 835 3078 10749
intro 10750
dne 10751
mp 833 10746 10752
intro 10753
mp 836 3078 3078
intro 10755
intro 10756
mp 838 3078 10757
intro 10758
dne 10759
mp 836 10754 10760
intro 10761
mp 838 3078 9415
intro 10763
dne 10764
mp 239 10762 10765
intro 10766
mp 839 10767 3078
mp 9953 3078 10768
intro 10769
gen 10770
mp 841 3078 10771
intro 10772
dne 10773
mp 9926 3078 10774
intro 10775
gen 10776
mp 844 3078 10777
intro 10778
dne 10779
intro 10780
gen 10781
gen 10782
gen 10783
mp 888 9899 10784
intro 10785
* 363 579
s 10787
= 7 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 5
= 747 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
imp 10801 89
all 10802
imp 789 89
all 10804
imp 10805 89
= 1306 251
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 249 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
all 10816
spec 400 572 3078
spec 10817 259 10818
spec 10806 5 10819
= 169 10788
imp 10821 89
all 10822
imp 10823 89
+ 10793 17
= 747 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10824 10830
imp 10831 89
* 618 747
s 10833
= 7 10834
imp 10835 89
all 10836
imp 10837 89
* 1 10834
+ 10839 5
= 780 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10838 10845
imp 10846 89
* 618 572
s 10848
= 169 10849
imp 10850 89
all 10851
imp 10852 89
* 1 10849
+ 10854 17
= 579 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10853 10860
imp 10861 89
= 7 10849
imp 10863 89
all 10864
imp 10865 89
+ 10854 5
= 579 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10866 10872
imp 10873 89
imp 10874 104
imp 10862 10875
* 620 579
s 10877
= 169 10878
imp 10879 89
all 10880
imp 10881 89
* 1 10878
+ 10883 17
= 747 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10882 10889
imp 10890 89
= 7 10878
imp 10892 89
all 10893
imp 10894 89
+ 10883 5
= 747 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
imp 10903 104
imp 10891 10904
all 10905
* 363 747
s 10907
= 169 10908
imp 10909 89
all 10910
imp 10911 89
* 1 10908
+ 10913 17
= 780 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10912 10919
imp 10920 89
= 7 10908
imp 10922 89
all 10923
imp 10924 89
+ 10913 5
= 780 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 104
imp 10921 10934
all 10935
all 10936
= 1306 522
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 520 10942
imp 10943 89
= 1306 674
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 673 10949
imp 10950 89
imp 10951 104
imp 10944 10952
all 10953
all 10954
all 10955
spec 687 259 3078
spec 10956 127 10957
spec 10937 17 10958
spec 10906 1 10959
spec 10876 5 10960
= 722 127
imp 10962 89
all 10963
imp 10964 89
= 619 259
imp 10966 89
all 10967
imp 10968 89
imp 10847 10874
imp 10969 10970
imp 740 10309
all 10972
spec 10973 17 3078
spec 10971 1 10974
mp 10965 10975 3078
mp 10801 10976 3078
mp 9128 10961 10977
mp 9303 10978 3078
subst 10847 1 5 10979 3078
mp 10832 3078 10980
intro 10981
gen 10982
mp 10803 10820 10983
intro 10984
dne 10985
intro 10986
intro 10987
intro 10988
gen 10989
gen 10990
gen 10991
gen 10992
gen 10993
gen 10994
gen 10995
mp 814 10786 10996
intro 10997
imp 428 348
imp 309 10999
all 11000
+ 259 17
+ 11002 1
= 11003 5
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 11010 89
imp 309 11011
imp 11012 89
imp 11013 89
all 11014
+ 3468 1
= 11016 5
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 351 11021
imp 11022 89
imp 11023 89
imp 309 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
spec 361 113 3078
spec 11029 5 11030
imp 789 258
imp 1069 11032
all 11033
all 11034
imp 11035 89
imp 1123 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 756 707
imp 740 11045
all 11046
all 11047
imp 11048 89
all 11049
imp 1353 348
imp 309 11051
all 11052
imp 789 707
imp 1069 11054
all 11055
all 11056
imp 11057 89
all 11058
imp 11059 89
imp 5191 11060
imp 11053 11061
imp 309 11062
= 2115 5
imp 11064 89
all 11065
imp 11066 89
imp 10308 707
imp 571 11068
all 11069
all 11070
imp 11071 89
all 11072
imp 11073 89
imp 11067 11074
imp 351 11075
imp 309 11076
all 11077
= 1925 581
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 578 11083
imp 11084 89
imp 11085 707
imp 571 11086
all 11087
all 11088
imp 11089 89
all 11090
imp 11091 89
imp 9174 11092
imp 351 11093
imp 309 11094
all 11095
all 11096
spec 720 127 3078
spec 11097 112 11098
spec 11078 17 11099
spec 11063 1 11100
mp 309 11101 3078
mp 11001 11102 3078
= 1297 11002
imp 11104 89
all 11105
imp 11106 89
= 1848 3468
imp 11108 89
all 11109
imp 11110 89
imp 11020 5191
imp 11111 11112
= 2115 17
imp 11114 89
all 11115
imp 11116 89
imp 108 11067
imp 11117 11118
all 11119
spec 125 127 3078
spec 11120 5900 11121
spec 11113 1 11122
= 5900 5900
spec 11105 5 3078
refl 5900
law 11126
mp 11124 11125 11127
intro 11128
mp 11107 11123 11129
mp 11007 11130 3078
mp 9592 11103 11131
imp 10308 258
imp 1222 11133
all 11134
all 11135
imp 11136 89
imp 5402 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
* 620 112
s 11146
= 619 11147
imp 11148 89
all 11149
imp 11150 89
* 1 11147
+ 11152 127
= 5 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11151 11158
imp 11159 89
= 127 9959
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 9957 11165
imp 11166 89
= 112 9959
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 9957 11172
imp 11173 89
imp 11167 11174
imp 1069 11175
all 11176
all 11177
imp 11178 89
imp 11160 11179
imp 11180 89
imp 11181 89
all 11182
imp 1353 476
imp 309 11184
all 11185
imp 1959 557
imp 309 11187
all 11188
* 846 127
s 11190
= 169 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 17
= 5 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
= 259 581
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 578 11209
imp 11210 89
imp 11211 595
imp 1222 11212
all 11213
all 11214
imp 11215 89
imp 11204 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 344 11221
imp 11189 11222
imp 553 11223
imp 344 432
imp 309 11225
all 11226
= 5 9296
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 9295 11232
imp 11233 89
= 572 749
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 746 11239
imp 11240 89
= 112 749
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 746 11246
imp 11247 89
imp 11241 11248
imp 571 11249
all 11250
all 11251
imp 11252 89
imp 11234 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 428 11258
imp 11227 11259
imp 424 11260
all 11261
spec 611 1 3078
spec 610 5 11263
spec 11262 112 11264
spec 11224 17 11265
mp 305 11266 3078
mp 11186 11267 3078
= 11016 17
imp 11269 89
all 11270
imp 11271 89
= 113 3468
imp 11273 89
all 11274
imp 11275 89
= 128 3188
imp 11277 89
all 11278
imp 11279 89
= 3189 5
imp 11281 89
all 11282
imp 11283 89
imp 11284 692
imp 11280 11285
spec 9595 11002 9596
spec 11286 5 11287
+ 17 259
= 11289 11002
spec 11274 259 3078
spec 5940 259 5941
mp 11290 11291 11292
intro 11293
mp 11276 11288 11294
mp 11272 11295 3078
mp 117 11268 11296
= 1960 2133
imp 11298 89
all 11299
imp 11300 89
+ 2138 572
= 17 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11301 11307
imp 11308 89
imp 10331 258
imp 2128 11310
all 11311
all 11312
imp 11313 89
imp 11309 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
spec 11320 1 3078
imp 789 11174
imp 1069 11324
all 11325
all 11326
imp 11327 89
imp 11160 11328
imp 11329 89
spec 11140 17 3078
mp 11160 3078 3078
= 259 10236
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 10234 11337
imp 11338 89
= 127 10236
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 10234 11344
imp 11345 89
imp 11339 11346
imp 4867 11347
= 259 749
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 746 11353
imp 11354 89
imp 11241 11355
imp 2128 11356
all 11357
spec 11358 5 3078
spec 11348 1 11359
mp 1069 11360 3078
* 363 780
s 11362
= 7 11363
imp 11364 89
all 11365
imp 11366 89
* 1 11363
+ 11368 5
= 1306 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11367 11374
imp 11375 89
imp 11376 11339
imp 4867 11377
imp 10331 11241
imp 2128 11379
all 11380
spec 11381 5 3078
spec 11378 1 11382
mp 1069 11383 3078
mp 789 11384 3078
mp 11167 11361 11385
intro 11386
intro 11387
gen 11388
gen 11389
mp 11327 11332 11390
intro 11391
mp 11330 11331 11392
intro 11393
mp 11142 11323 11394
intro 11395
intro 11396
mp 11178 3078 3078
intro 11398
intro 11399
mp 11180 3078 11400
intro 11401
dne 11402
mp 11178 11397 11403
intro 11404
intro 11332
intro 11406
mp 11180 3078 11407
intro 11408
dne 11409
mp 11160 11405 11410
intro 11411
mp 11181 11412 3078
mp 11322 3078 11413
intro 11414
gen 11415
mp 11183 11297 11416
intro 11417
dne 11418
mp 11145 3078 11419
intro 11420
gen 11421
mp 11050 11132 11422
intro 11423
dne 11424
intro 11425
mp 11007 3078 3078
intro 11427
intro 11428
mp 11009 3078 11429
intro 11430
dne 11431
mp 11007 11426 11432
intro 11433
mp 11001 3078 3078
intro 11435
intro 11436
mp 11009 3078 11437
intro 11438
dne 11439
mp 11001 11434 11440
intro 11441
mp 11010 3078 3078
intro 11443
intro 11444
mp 11012 3078 11445
intro 11446
dne 11447
mp 11010 11442 11448
intro 11449
mp 309 3078 3078
intro 11451
intro 11452
mp 11012 3078 11453
intro 11454
dne 11455
mp 309 11450 11456
intro 11457
mp 11013 11458 3078
mp 11044 3078 11459
intro 11460
gen 11461
mp 11015 11031 11462
intro 11463
dne 11464
gen 11465
gen 11466
gen 11467
gen 11468
mp 773 10998 11469
intro 11470
imp 756 11174
imp 5899 11472
all 11473
all 11474
imp 11475 89
all 11476
imp 11477 89
imp 344 11478
all 11479
= 25 17
imp 11481 89
all 11482
imp 11483 89
spec 11479 5 3078
spec 92 5 3078
mp 11484 11485 11486
intro 11487
= 169 618
imp 11489 89
all 11490
imp 11491 89
imp 11492 11472
all 11493
all 11494
imp 11495 89
all 11496
imp 11497 89
imp 483 11498
imp 11479 11499
all 11500
= 2 17
imp 11502 89
all 11503
imp 11504 89
imp 243 708
all 11506
all 11507
imp 11508 89
all 11509
imp 11510 89
imp 11505 11511
ind 11479
= 0 251
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 249 11518
imp 11519 89
imp 9966 11520
imp 243 11521
all 11522
all 11523
spec 11509 0 3078
= 169 17
imp 11526 89
all 11527
imp 11528 89
spec 181 5 3078
= 722 0
imp 11531 89
all 11532
imp 11533 89
imp 97 5746
imp 11534 11535
spec 9183 0 9184
spec 11536 5 11537
mp 243 11538 3078
spec 97 5 3078
mp 11505 11539 11540
mp 11529 11530 11541
intro 11542
dne 11543
intro 11544
intro 11545
gen 11546
gen 11547
mp 11524 11525 11548
intro 11549
intro 11550
mp 11512 11513 11551
mp 344 3078 3078
= 169 620
imp 11554 89
all 11555
imp 11556 89
imp 789 595
imp 11557 11558
all 11559
all 11560
imp 11561 89
all 11562
imp 11563 89
imp 10243 89
all 11565
imp 756 89
all 11567
imp 11568 89
= 780 251
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 249 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
all 11579
spec 400 259 3078
spec 11580 127 11581
spec 11569 5 11582
imp 10308 11248
imp 850 11584
all 11585
all 11586
imp 11587 89
all 11588
imp 11589 89
* 618 259
s 11591
= 169 11592
imp 11593 89
all 11594
imp 11595 89
* 1 11592
+ 11597 17
= 5 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11596 11603
imp 11604 89
imp 11355 11248
imp 740 11606
all 11607
all 11608
imp 11609 89
imp 11605 11610
imp 11611 89
imp 11612 89
all 11613
= 59 572
imp 11615 89
all 11616
imp 11617 89
imp 1353 11618
imp 309 11619
all 11620
* 620 572
s 11622
= 169 11623
imp 11624 89
all 11625
imp 11626 89
* 1 11623
+ 11628 17
= 5 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
= 572 782
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 779 11641
imp 11642 89
= 112 782
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 779 11648
imp 11649 89
imp 11643 11650
imp 1069 11651
all 11652
all 11653
imp 11654 89
imp 11636 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 1353 11660
imp 11621 11661
imp 1283 11662
= 59 579
imp 11664 89
all 11665
imp 11666 89
imp 344 11667
imp 309 11668
all 11669
= 5 10825
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 10824 11675
imp 11676 89
= 579 10301
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 10299 11682
imp 11683 89
= 112 10301
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 10299 11689
imp 11690 89
imp 11684 11691
imp 571 11692
all 11693
all 11694
imp 11695 89
imp 11677 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 1959 11701
imp 11670 11702
imp 2023 11703
all 11704
= 747 581
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 578 11710
imp 11711 89
imp 11712 595
imp 571 11713
all 11714
all 11715
imp 11716 89
imp 567 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 344 11722
imp 560 11723
imp 553 11724
all 11725
all 11726
spec 611 5 3078
spec 11727 112 11728
spec 11705 17 11729
spec 11663 1 11730
mp 424 11731 3078
imp 2199 11618
imp 309 11733
spec 11734 1 3078
mp 309 11735 3078
= 128 572
imp 11737 89
all 11738
imp 11739 89
imp 9592 108
imp 3462 11741
spec 125 1 3078
spec 124 112 11743
spec 11742 259 11744
mp 428 11745 3078
mp 11740 11746 3078
mp 1959 11736 11747
intro 11748
intro 11749
gen 11750
mp 435 11732 11751
= 2115 127
imp 11753 89
all 11754
imp 11755 89
imp 9174 108
imp 10448 11757
spec 124 572 11743
spec 11758 112 11759
* 618 579
s 11761
= 7 11762
imp 11763 89
all 11764
imp 11765 89
* 1 11762
+ 11767 5
= 747 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11766 11773
imp 11774 89
imp 11775 1825
imp 789 2474
all 11777
imp 10813 2636
all 11779
all 11780
spec 616 572 3078
spec 11781 259 11782
spec 11778 17 11783
spec 11776 1 11784
mp 10243 11785 3078
mp 2199 11760 11786
mp 11756 11787 3078
mp 428 11752 11788
imp 10331 11650
imp 7498 11790
all 11791
all 11792
imp 11793 89
all 11794
imp 11795 89
spec 11794 1 3078
= 5 259
imp 11798 89
= 722 579
imp 11800 89
all 11801
imp 11802 89
= 572 10926
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 10925 11808
imp 11809 89
= 127 10926
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 10925 11815
imp 11816 89
imp 11810 11817
imp 11803 11818
= 259 10301
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 10299 11824
imp 11825 89
imp 11684 11826
imp 1222 11827
all 11828
spec 11829 5 3078
spec 11819 1 11830
mp 740 11831 3078
* 363 1306
s 11833
= 7 11834
imp 11835 89
all 11836
imp 11837 89
* 1 11834
+ 11839 5
= 1925 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11838 11845
imp 11846 89
imp 11847 11810
imp 11803 11848
imp 10355 11684
imp 1222 11850
all 11851
spec 11852 5 3078
spec 11849 1 11853
mp 740 11854 3078
mp 10308 11855 3078
mp 11355 11832 11856
intro 11857
spec 10450 259 10451
spec 10457 259 10458
mp 850 11860 3078
mp 1858 11859 11861
mp 11799 11862 3078
mp 740 11858 11863
mp 11248 3078 11864
intro 11865
* 6 747
s 11867
= 169 11868
imp 11869 89
all 11870
imp 11871 89
* 1 11868
+ 11873 17
= 127 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11872 11879
imp 11880 89
subst 1436 5 259 3078 4487
* 846 780
s 11883
= 7 11884
imp 11885 89
all 11886
imp 11887 89
* 1 11884
+ 11889 5
= 1306 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11888 11895
imp 11896 89
* 1690 747
s 11898
= 7 11899
imp 11900 89
all 11901
imp 11902 89
* 1 11899
+ 11904 5
= 127 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11903 11910
imp 11911 89
= 619 11884
imp 11913 89
all 11914
imp 11915 89
+ 11889 127
= 1306 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 11916 11922
imp 11923 89
* 1690 1306
s 11925
= 1354 11926
imp 11927 89
all 11928
imp 11929 89
* 1 11926
+ 11931 259
= 1925 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11930 11937
imp 11938 89
= 7 11926
imp 11940 89
all 11941
imp 11942 89
+ 11931 5
= 1925 11944
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 11943 11949
imp 11950 89
imp 11951 2333
imp 11939 11952
* 1692 1925
s 11954
= 169 11955
imp 11956 89
all 11957
imp 11958 89
* 1 11955
+ 11960 17
= 1670 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11959 11966
imp 11967 89
= 7 11955
imp 11969 89
all 11970
imp 11971 89
+ 11960 5
= 1670 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11972 11978
imp 11979 89
imp 11980 104
imp 11968 11981
all 11982
* 363 1670
s 11984
= 169 11985
imp 11986 89
all 11987
imp 11988 89
* 1 11985
+ 11990 17
= 1749 11991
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
= 1749 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12002 12008
imp 12009 89
imp 12010 104
imp 11998 12011
all 12012
all 12013
= 2403 522
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 520 12019
imp 12020 89
= 2403 674
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 673 12026
imp 12027 89
imp 12028 104
imp 12021 12029
all 12030
all 12031
all 12032
spec 687 780 3078
spec 12033 747 12034
spec 12014 259 12035
spec 11983 112 12036
spec 11953 1 12037
mp 11924 12038 3078
mp 11897 12039 3078
subst 11912 112 1 12040 3078
intro 12041
* 6 1306
s 12043
= 169 12044
imp 12045 89
all 12046
imp 12047 89
* 1 12044
+ 12049 17
= 1925 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
refl 259
law 12058
subst 6238 259 5 11882 12059
subst 12057 5 259 12060 3078
mp 11897 12042 12061
subst 11881 259 5 11882 12062
mp 11248 3078 12063
intro 12064
mp 11799 11866 12065
intro 12066
dne 12067
intro 12068
intro 12069
gen 12070
gen 12071
mp 11587 11797 12072
intro 12073
intro 12074
mp 11609 3078 3078
intro 12076
intro 12077
mp 11611 3078 12078
intro 12079
dne 12080
mp 11609 12075 12081
intro 12082
mp 11605 3078 3078
intro 12084
intro 12085
mp 11611 3078 12086
intro 12087
dne 12088
mp 11605 12083 12089
intro 12090
mp 11612 12091 3078
mp 11796 3078 12092
intro 12093
gen 12094
mp 11614 11789 12095
intro 12096
dne 12097
mp 11590 3078 12098
intro 12099
gen 12100
mp 11566 11583 12101
intro 12102
dne 12103
mp 11564 3078 12104
intro 12105
gen 12106
mp 11477 11553 12107
intro 12108
dne 12109
intro 12110
= 25 168
imp 12112 89
all 12113
imp 12114 89
imp 186 108
imp 12115 12116
spec 124 193 11743
spec 12117 17 12118
spec 102 1 3078
mp 102 12119 12120
mp 483 12121 3078
mp 344 12111 12122
intro 12123
intro 12124
gen 12125
mp 11501 11552 12126
mp 11480 11488 12127
intro 12128
intro 12129
intro 12130
gen 12131
gen 12132
gen 12133
gen 12134
mp 721 11471 12135
intro 12136
+ 530 5
= 12138 259
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 673 12143
imp 12144 89
+ 530 17
= 12146 259
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 520 12151
imp 12152 89
= 722 11592
imp 12154 89
all 12155
imp 12156 89
* 11592 1
+ 12158 112
= 12159 572
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
= 7 11592
imp 12167 89
all 12168
imp 12169 89
+ 12158 5
= 12171 572
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12170 12176
imp 12177 89
imp 12178 1476
imp 12166 12179
* 11623 1
+ 12181 17
= 12182 579
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 11627 12187
imp 12188 89
= 7 11623
imp 12190 89
all 12191
imp 12192 89
+ 12181 5
= 12194 579
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12193 12199
imp 12200 89
imp 12201 104
imp 12189 12202
all 12203
= 644 747
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 643 12209
imp 12210 89
= 369 747
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 367 12216
imp 12217 89
imp 12218 104
imp 12211 12219
all 12220
all 12221
spec 663 127 3078
spec 12222 244 12223
spec 12204 5 12224
spec 12180 1 12225
+ 11597 5
= 572 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12170 12232
imp 12233 89
imp 12234 12178
* 574 1
+ 12236 5
= 12237 579
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 578 12242
imp 12243 89
imp 588 12244
all 12245
= 747 251
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 249 12251
imp 12252 89
= 383 747
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 249 12258
imp 12259 89
imp 12253 12260
all 12261
all 12262
spec 668 127 3078
spec 12263 112 12264
spec 12246 17 12265
spec 12235 5 12266
mp 529 12267 3078
mp 12153 12226 12268
spec 12235 1 12266
mp 681 12270 3078
mp 12145 12269 12271
intro 12272
intro 12273
gen 12274
gen 12275
gen 12276
gen 12277
gen 12278
mp 688 12137 12279
intro 12280
mp 249 3078 3078
intro 12282
intro 12283
mp 257 3078 12284
intro 12285
dne 12286
mp 249 3078 12287
mp 255 3078 3078
intro 12289
intro 12290
mp 257 3078 12291
intro 12292
dne 12293
spec 12148 1 3078
* 488 5
+ 12296 17
= 12297 1
subst 6210 127 251 3078 6618
= 12297 42
= 530 521
spec 66 245 3078
spec 12301 1 12302
refl 383
law 12304
subst 12300 382 250 12303 12305
subst 12298 251 127 12299 12306
mp 384 12295 12307
intro 12308
mp 12150 3078 12309
intro 12310
gen 12311
mp 254 12294 12312
intro 12313
dne 12314
mp 387 12288 12315
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
gen 12321
mp 669 12281 12322
intro 12323
imp 630 89
all 12325
+ 625 17
= 626 12327
= 6604 5939
imp 12329 4839
spec 6610 17 6611
spec 12330 625 12331
+ 8985 127
= 12333 1
= 572 1
* 620 1
+ 12336 112
+ 8985 112
= 12337 12338
imp 344 1476
imp 121 12340
spec 214 5 3078
spec 12341 1 12342
= 722 620
imp 12344 89
all 12345
imp 12346 89
= 619 846
imp 12348 89
all 12349
imp 12350 89
+ 1073 112
= 12352 572
+ 12336 127
= 12354 572
imp 12355 204
imp 12353 12356
imp 12351 12357
= 1354 1690
imp 12359 89
all 12360
imp 12361 89
+ 1226 127
= 12363 579
* 846 1
+ 12365 259
= 12366 579
imp 12367 204
imp 12364 12368
imp 12362 12369
all 12370
= 1960 1692
imp 12372 89
all 12373
imp 12374 89
+ 2132 259
= 12376 747
* 1690 1
+ 12378 17
= 12379 747
imp 12380 204
imp 12377 12381
imp 12375 12382
all 12383
all 12384
= 619 2071
imp 12386 89
all 12387
imp 12388 89
+ 1693 112
= 12390 780
* 1692 1
+ 12392 17
= 12393 780
imp 12394 204
imp 12391 12395
imp 12389 12396
all 12397
all 12398
all 12399
all 6539
spec 638 259 3078
spec 12401 127 12402
spec 12400 17 12403
spec 12385 112 12404
spec 12371 1 12405
spec 12358 5 12406
mp 12347 12407 3078
mp 630 12408 3078
mp 627 12409 3078
mp 108 12343 12410
= 1354 846
imp 12412 89
all 12413
imp 12414 89
= 12333 572
= 12337 572
imp 12417 344
imp 12416 12418
imp 12415 12419
= 1960 1690
imp 12421 89
all 12422
imp 12423 89
+ 1226 259
= 12425 579
+ 12365 127
= 12427 579
imp 12428 204
imp 12426 12429
imp 12424 12430
all 12431
= 1691 1692
imp 12433 89
all 12434
imp 12435 89
+ 2132 572
= 12437 747
imp 12438 12381
imp 12436 12439
all 12440
all 12441
spec 12400 112 12403
spec 12442 17 12443
spec 12432 5 12444
spec 12420 1 12445
mp 624 12446 3078
mp 627 12447 3078
mp 630 12448 3078
mp 204 12411 12449
subst 1436 5 1 12450 4487
subst 4392 1 5 12451 4394
refl 12327
law 12453
subst 12339 5 1 12452 12454
= 1 12352
refl 629
law 12457
subst 12456 629 259 3078 12458
subst 12335 629 12327 12455 12459
subst 12334 259 12327 12460 3078
mp 12328 12332 12461
mp 4818 3078 12462
intro 12463
gen 12464
mp 12326 3078 12465
intro 12466
dne 12467
mp 37 3078 12468
intro 12469
gen 12470
mp 647 3078 12471
intro 12472
dne 12473
intro 12474
mp 655 3078 3078
intro 12476
intro 12477
mp 657 3078 12478
intro 12479
dne 12480
mp 655 12475 12481
intro 12482
mp 367 3078 3078
intro 12484
intro 12485
mp 657 3078 12486
intro 12487
dne 12488
mp 367 12483 12489
intro 12490
mp 658 12491 3078
intro 12492
mp 648 3078 3078
intro 12494
intro 12495
mp 650 3078 12496
intro 12497
dne 12498
mp 648 12493 12499
intro 12500
intro 6886
intro 12502
mp 650 3078 12503
intro 12504
dne 12505
mp 643 12501 12506
intro 12507
mp 651 12508 3078
intro 12509
intro 12510
gen 12511
gen 12512
gen 12513
gen 12514
mp 664 12324 12515
intro 12516
s 12333
+ 12518 1
= 12519 12333
imp 12520 89
all 12521
imp 12522 89
spec 181 626 3078
+ 12352 1
= 12525 12333
imp 12526 89
all 12527
imp 12528 89
= 12519 12352
imp 12530 89
all 12531
imp 12532 89
+ 9341 259
s 12534
+ 12535 1
* 846 17
+ 12537 127
= 12536 12538
imp 12539 89
all 12540
imp 12541 89
+ 12538 1
= 12543 5
imp 12544 89
all 12545
imp 12546 89
= 12536 5
imp 12548 89
all 12549
imp 12550 89
imp 12547 12551
imp 12542 12552
* 1690 127
+ 12554 572
s 12555
+ 12556 1
= 12557 17
imp 12558 89
all 12559
imp 12560 89
= 12557 5
imp 12562 89
all 12563
imp 12564 89
imp 108 12565
imp 12561 12566
all 12567
s 626
spec 125 12569 3078
spec 12568 629 12570
spec 12553 626 12571
+ 8985 620
+ 12573 1
= 12574 12352
imp 12575 89
all 12576
imp 12577 89
= 12519 12573
imp 12579 89
all 12580
imp 12581 89
+ 9341 846
= 12536 12583
imp 12584 89
all 12585
imp 12586 89
+ 12583 1
= 12588 5
imp 12589 89
all 12590
imp 12591 89
imp 12592 12551
imp 12587 12593
+ 625 618
spec 12568 12595 12570
spec 12594 629 12596
+ 8985 618
+ 12598 1
= 12599 12573
imp 12600 89
all 12601
imp 12602 89
= 12519 12598
imp 12604 89
all 12605
imp 12606 89
+ 9341 620
= 12536 12608
imp 12609 89
all 12610
imp 12611 89
+ 12608 1
= 12613 5
imp 12614 89
all 12615
imp 12616 89
imp 12617 12551
imp 12612 12618
+ 625 363
spec 12568 12620 12570
spec 12619 12595 12621
= 12569 12620
= 12518 1
imp 12624 12551
spec 110 12569 3078
spec 12625 12620 12626
= 1 12598
addS 625 112
law 12629
refl 12620
law 12631
subst 12628 12620 12569 12630 12632
mp 12623 12627 12633
mp 12607 12622 12634
+ 8985 1
= 12636 8985
imp 12637 89
all 12638
imp 12639 89
+ 9341 1
= 12641 9341
imp 12642 89
all 12643
imp 12644 89
+ 9341 5
= 12613 12646
imp 12647 89
all 12648
imp 12649 89
imp 5682 12650
imp 12645 12651
+ 12554 1
= 12653 12554
imp 12654 89
all 12655
imp 12656 89
+ 12554 17
+ 12658 1
+ 12554 5
= 12659 12660
imp 12661 89
all 12662
imp 12663 89
imp 108 12664
imp 12657 12665
all 12666
+ 10627 1
= 12668 112
imp 12669 89
all 12670
imp 12671 89
+ 10627 17
+ 12673 1
= 12674 135
imp 12675 89
all 12676
imp 12677 89
imp 108 12678
imp 12672 12679
all 12680
all 12681
spec 144 625 3078
spec 12682 625 12683
spec 12667 363 12684
spec 12652 618 12685
spec 92 625 3078
mp 12640 12686 12687
mp 624 12688 3078
mp 12603 12635 12689
mp 12582 12597 12690
+ 1073 1
= 12692 12352
imp 12693 89
all 12694
imp 12695 89
= 12574 1073
imp 12697 89
all 12698
imp 12699 89
= 12588 12537
imp 12701 89
all 12702
imp 12703 89
+ 12537 1
= 12705 5
imp 12706 89
all 12707
imp 12708 89
imp 12709 12592
imp 12704 12710
+ 12554 1690
+ 12712 1
= 12713 17
imp 12714 89
all 12715
imp 12716 89
= 12713 5
imp 12718 89
all 12719
imp 12720 89
imp 108 12721
imp 12717 12722
all 12723
spec 125 12595 3078
spec 12724 628 12725
spec 12711 629 12726
* 620 168
+ 12728 1
= 12729 1073
imp 12730 89
all 12731
imp 12732 89
= 12574 12728
imp 12734 89
all 12735
imp 12736 89
* 846 363
= 12588 12738
imp 12739 89
all 12740
imp 12741 89
+ 12738 1
= 12743 5
imp 12744 89
all 12745
imp 12746 89
imp 12747 12592
imp 12742 12748
* 618 6
spec 12724 12750 12725
spec 12749 628 12751
= 12595 12750
= 12573 1
imp 12754 12592
spec 110 12595 3078
spec 12755 12750 12756
= 1 12728
mulS 618 5
law 12759
refl 12750
law 12761
subst 12758 12750 12595 12760 12762
mp 12753 12757 12763
mp 12737 12752 12764
= 12743 1226
imp 12766 89
all 12767
imp 12768 89
imp 5746 12769
imp 9340 12770
= 1691 1690
imp 12772 89
all 12773
imp 12774 89
* 1690 17
+ 12776 1
= 12777 2132
imp 12778 89
all 12779
imp 12780 89
imp 108 12781
imp 12775 12782
all 12783
= 1826 112
imp 12785 89
all 12786
imp 12787 89
* 1692 17
+ 12789 1
= 12790 148
imp 12791 89
all 12792
imp 12793 89
imp 108 12794
imp 12788 12795
all 12796
all 12797
spec 157 618 3078
spec 12798 618 12799
spec 12784 6 12800
spec 12771 1 12801
mp 9336 12802 9374
mp 186 12803 3078
mp 12733 12765 12804
mp 12700 12727 12805
= 629 629
spec 12694 17 3078
mp 12807 12808 12458
intro 12809
mp 12696 12806 12810
mp 12578 12691 12811
mp 12533 12572 12812
= 629 626
= 12352 1
imp 12815 12547
spec 110 629 3078
spec 12816 626 12817
= 1 12333
refl 626
law 12820
subst 12819 626 259 3078 12821
subst 12815 259 626 12822 3078
mp 12814 12818 12823
mp 12529 12813 12824
mp 12523 12524 12825
intro 12826
mp 186 12827 5759
intro 12828
dne 12829
intro 12830
intro 12831
intro 12832
gen 12833
gen 12834
gen 12835
gen 12836
gen 12837
gen 12838
mp 639 12517 12839
intro 12840
+ 5 250
= 12842 127
spec 3460 250 3078
* 5 488
+ 17 12845
= 12846 1
spec 5975 250 5976
subst 12847 251 127 12299 12848
mp 12843 12844 12849
intro 12850
mp 3462 3078 12851
intro 12852
gen 12853
mp 254 12294 12854
intro 12855
dne 12856
intro 12857
gen 12858
gen 12859
gen 12860
gen 12861
mp 617 12841 12862
intro 12863
s 6563
* 12865 1
* 11592 17
s 12867
= 12866 12868
imp 12869 89
all 12870
imp 12871 89
imp 1492 12872
all 12873
imp 12874 89
all 12875
imp 204 432
imp 309 12877
all 12878
* 6 572
s 12880
* 12881 1
* 10230 17
s 12883
= 12882 12884
imp 12885 89
all 12886
imp 12887 89
imp 483 12888
all 12889
imp 12890 89
all 12891
imp 12892 89
imp 12879 12893
imp 424 12894
spec 502 17 3078
spec 12895 5 12896
mp 553 12897 3078
mp 560 12898 3078
+ 11597 112
= 5 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12157 12905
imp 12906 89
imp 756 11248
imp 740 12908
all 12909
all 12910
imp 12911 89
imp 12907 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
s 12296
* 487 259
+ 12919 17
* 12918 12920
+ 259 12921
= 12922 522
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 520 12927
imp 12928 89
* 11623 112
s 12930
* 11622 579
+ 12932 127
* 12931 12933
+ 579 12934
= 12935 581
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 578 12940
imp 12941 89
imp 588 12942
imp 571 12943
all 12944
all 12945
imp 12946 89
imp 12929 12947
imp 12948 89
s 382
* 244 127
+ 12951 5
* 12950 12952
+ 127 12953
spec 12915 12954 3078
= 25 487
imp 12956 89
all 12957
imp 12958 89
imp 121 10456
spec 175 5 3078
spec 12960 244 12961
= 128 487
imp 12963 89
all 12964
imp 12965 89
imp 9592 121
imp 4191 12967
spec 5372 112 5373
spec 12968 244 12969
mp 4187 12970 3078
+ 10132 1
= 12972 487
imp 12973 89
all 12974
imp 12975 89
= 128 10132
imp 12977 89
all 12978
imp 12979 89
* 51 259
= 1297 12981
imp 12982 89
all 12983
imp 12984 89
+ 12981 1
= 12986 5
imp 12987 89
all 12988
imp 12989 89
imp 12990 9592
imp 12985 12991
imp 108 5191
imp 1852 12993
all 12994
spec 125 112 3078
spec 12995 9468 12996
spec 12992 244 12997
= 112 9468
spec 9762 9468 9763
= 1 10132
spec 56 112 3078
refl 9468
law 13003
subst 13001 9468 112 13002 13004
mp 12999 13000 13005
mp 12980 12998 13006
= 12986 625
imp 13008 89
all 13009
imp 13010 89
imp 9592 13011
imp 6448 13012
= 296 620
imp 13014 89
all 13015
imp 13016 89
+ 9071 1
= 13018 1073
imp 13019 89
all 13020
imp 13021 89
imp 108 13022
imp 13017 13023
all 13024
= 13018 148
imp 13026 89
all 13027
imp 13028 89
imp 108 13029
imp 553 13030
all 13031
all 13032
spec 157 51 3078
spec 13033 168 13034
spec 13025 112 13035
spec 13013 112 13036
spec 300 17 3078
mp 6444 13037 13038
mp 3887 13039 4142
mp 12976 13007 13040
mp 12966 12971 13041
mp 12959 12962 13042
mp 520 3078 13043
* 1 12952
+ 13045 127
* 13046 245
+ 13047 5
= 12954 13048
spec 12924 13046 3078
s 530
* 13051 12920
+ 259 13052
* 1 12920
+ 13054 259
* 13055 488
+ 13056 17
= 13053 13057
s 12158
* 11591 572
+ 13060 5
* 13059 13061
+ 572 13062
* 1 13061
+ 13064 572
* 13065 11592
+ 13066 5
= 13063 13067
all 13068
s 12181
* 11622 17
+ 13071 5
* 13070 13072
+ 17 13073
* 1 13072
+ 13075 17
* 13076 11623
+ 13077 5
= 13074 13078
all 13079
all 13080
spec 515 244 3078
spec 13081 127 13082
spec 13069 5 13083
spec 13058 1 13084
mp 13049 13050 13085
intro 13086
mp 12926 13044 13087
intro 13088
mp 12929 3078 13089
= 12236 12934
imp 13091 89
all 13092
imp 13093 89
* 10788 1
= 13095 5
imp 13096 89
all 13097
imp 13098 89
= 3224 10825
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 10824 13104
imp 13105 89
imp 13099 13106
imp 10832 13107
+ 13060 112
* 12868 13109
= 169 10834
imp 13111 89
all 13112
imp 13113 89
+ 10839 17
= 780 13115
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 13114 13120
imp 13121 89
* 10834 1
= 13123 5
imp 13124 89
all 13125
imp 13126 89
= 3246 13115
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13114 13132
imp 13133 89
imp 13127 13134
imp 13122 13135
all 13136
= 169 11363
imp 13138 89
all 13139
imp 13140 89
+ 11368 17
= 1306 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13141 13147
imp 13148 89
* 11363 1
= 13150 5
imp 13151 89
all 13152
imp 13153 89
+ 1306 5
= 13155 13142
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 13141 13160
imp 13161 89
imp 13154 13162
imp 13149 13163
all 13164
all 13165
= 1925 522
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 520 13171
imp 13172 89
+ 1925 5
= 13174 522
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 520 13179
imp 13180 89
imp 534 13181
imp 13173 13182
all 13183
all 13184
all 13185
spec 548 572 3078
spec 13186 259 13187
spec 13166 5 13188
spec 13137 1 13189
spec 13108 13110 13190
mp 588 13191 3078
= 12236 12931
imp 13193 89
all 13194
imp 13195 89
* 846 579
s 13197
* 13198 127
s 13199
= 13095 13200
imp 13201 89
all 13202
imp 13203 89
* 13200 5
= 13095 13205
imp 13206 89
all 13207
imp 13208 89
imp 13204 13209
= 13123 17
imp 13211 89
all 13212
imp 13213 89
= 13123 69
imp 13215 89
all 13216
imp 13217 89
imp 13214 13218
all 13219
spec 329 12865 3078
spec 13220 12868 13221
spec 13210 13109 13222
* 6 579
s 13224
* 13225 1
= 13226 13200
imp 13227 89
all 13228
imp 13229 89
imp 1725 13230
spec 13231 5 3078
mp 571 13232 3078
mp 13196 13223 13233
mp 13094 13192 13234
intro 13235
intro 13236
gen 13237
gen 13238
mp 12946 13090 13239
intro 13240
mp 12949 12955 13241
intro 13242
mp 12917 3078 13243
intro 13244
gen 13245
mp 12876 12899 13246
intro 13247
dne 13248
intro 13249
intro 13250
intro 13251
gen 13252
gen 13253
gen 13254
gen 13255
mp 612 12864 13256
intro 13257
mp 520 3078 3078
intro 13259
intro 13260
mp 528 3078 13261
intro 13262
dne 13263
mp 520 3078 13264
mp 526 3078 3078
intro 13266
intro 13267
mp 528 3078 13268
intro 13269
dne 13270
+ 572 17
= 13272 12900
imp 13273 89
all 13274
imp 13275 89
= 12158 17
imp 13277 89
all 13278
+ 579 112
+ 11628 127
= 13280 13281
imp 13282 89
all 13283
imp 13284 89
* 8 11592
+ 13286 112
= 13272 13287
spec 13283 8 3078
* 18 11623
+ 13290 127
= 5939 13291
* 5 11592
+ 13293 112
= 1 579
refl 572
law 13296
subst 13295 572 13294 3078 13297
* 17 11623
+ 13299 127
+ 13300 1
= 13301 13291
* 11623 5
= 1 13303
refl 12158
law 13305
subst 13304 12158 17 3078 13306
subst 1417 17 12158 13307 4157
+ 13300 13303
= 13309 1
* 127 259
* 1 13311
* 5 13311
+ 260 112
+ 13313 13314
+ 5 13315
+ 6671 13316
+ 13312 13317
+ 1 13318
= 1 13291
= 13291 1
+ 13313 260
+ 5 13322
+ 6671 13323
+ 13312 13324
+ 1 13325
+ 13326 112
* 259 572
* 5 13328
* 17 13328
+ 13330 8875
+ 17 13331
+ 995 13332
+ 13329 13333
+ 5 13334
+ 13335 127
= 13336 1
+ 13325 112
+ 1 13338
+ 13334 127
+ 5 13340
= 13341 8
= 13340 1
+ 13324 112
+ 13312 13344
+ 13333 127
+ 13329 13346
+ 13329 1
= 13347 13348
= 13346 1
+ 13323 112
+ 6671 13351
+ 13332 127
+ 995 13353
= 13354 7019
= 13353 1
+ 13322 112
+ 5 13357
+ 13331 127
+ 17 13359
= 13360 25
+ 13331 1
+ 8875 1
+ 13330 13363
= 13362 13364
* 572 579
* 112 13366
+ 13367 5
+ 13368 1
+ 13367 8
= 13369 13370
all 13371
spec 23 13313 3078
spec 13372 260 13373
spec 13365 112 13374
refl 13358
law 13376
subst 13361 13357 13315 13375 13377
+ 13332 1
+ 17 13362
= 13379 13380
+ 112 8
= 159 13382
all 13383
spec 23 5 3078
spec 13384 13322 13385
spec 13381 112 13386
subst 13356 13358 13316 13378 13387
refl 13352
law 13389
subst 13355 13351 13316 13388 13390
+ 13333 1
+ 995 13379
= 13392 13393
+ 7024 5
+ 13395 1
+ 7024 8
= 13396 13397
all 13398
spec 23 6671 3078
spec 13399 13323 13400
spec 13394 112 13401
subst 13350 13352 13317 13391 13402
refl 13345
law 13404
subst 13349 13344 13317 13403 13405
+ 13334 1
+ 13329 13392
= 13407 13408
* 17 13366
+ 13410 5
+ 13411 1
+ 13410 8
= 13412 13413
all 13414
spec 23 13312 3078
spec 13415 13324 13416
spec 13409 112 13417
subst 13343 13345 13318 13406 13418
refl 13339
law 13420
subst 13342 13338 13318 13419 13421
+ 13335 1
+ 5 13407
= 13423 13424
spec 23 1 3078
spec 22 13325 13426
spec 13425 112 13427
subst 13337 13339 13319 13422 13428
= 13291 6604
= 13290 1
+ 13311 259
+ 51 13432
* 13 13433
+ 13328 572
+ 51 13435
* 9708 13436
= 13437 1
+ 13312 6671
+ 1 13439
+ 13440 13323
+ 13329 995
+ 5 13442
+ 13443 13332
= 13444 1
+ 13439 13323
+ 1 13446
+ 13442 13332
+ 5 13448
= 13449 8
+ 13442 1
+ 13329 7019
= 13451 13452
spec 13415 6671 13416
spec 13453 13323 13454
refl 13447
law 13456
subst 13450 13446 13325 13455 13457
+ 13443 1
+ 5 13451
= 13459 13460
spec 22 13439 13426
spec 13461 13323 13462
subst 13445 13447 13326 13458 13463
* 1 13433
* 5 13433
+ 13465 13466
* 5 13436
* 17 13436
+ 13468 13469
= 13470 1
+ 13440 13466
+ 13443 13469
= 13473 13459
= 13469 1
* 5 51
* 5 13432
+ 13476 13477
* 17 13435
+ 5943 13479
= 13480 1
+ 5 13477
+ 17 13479
= 13483 25
+ 13328 1
* 17 13485
+ 13330 70
= 13486 13487
* 112 8
+ 148 318
= 13489 13490
all 13491
spec 74 5 3078
spec 13492 13311 13493
spec 13488 259 13494
refl 13482
law 13496
subst 13484 13477 13322 13495 13497
+ 1 13479
= 13480 13499
refl 13478
law 13501
subst 13500 13476 5 8114 13502
subst 13481 13482 13323 13498 13503
* 17 296
+ 5943 70
= 13505 13506
spec 13492 51 13493
spec 13507 13432 13508
subst 13475 13478 13323 13504 13509
refl 13472
law 13511
subst 13474 13466 13323 13510 13512
+ 1 13469
= 13470 13514
= 13468 1
* 1 13432
+ 52 13517
* 5 13435
+ 13476 13519
= 13520 1
+ 1 13517
+ 5 13519
= 13523 8
* 5 13485
+ 13329 59
= 13525 13526
spec 74 1 3078
spec 73 13311 13528
spec 13527 259 13529
refl 13522
law 13531
subst 13524 13517 13439 13530 13532
+ 1 13519
= 13520 13534
spec 53 1 3078
refl 13518
law 13537
subst 13535 52 1 13536 13538
subst 13521 13522 13440 13533 13539
* 5 296
+ 13476 59
= 13541 13542
spec 73 51 13528
spec 13543 13432 13544
subst 13516 13518 13440 13540 13545
refl 13467
law 13547
subst 13515 13465 13440 13546 13548
subst 13471 13472 13441 13513 13549
* 9708 1
+ 59 70
= 13551 13552
spec 80 1 3078
spec 79 5 13554
spec 13553 13433 13555
subst 13438 13467 13441 13550 13556
subst 13438 13441 13326 13464 13557
* 13 11592
* 9708 11623
= 13560 13551
= 11623 1
+ 13432 51
+ 13435 51
= 13564 1
+ 51 259
+ 13311 13566
+ 13328 296
+ 51 13485
= 13568 13569
+ 13366 8
+ 13366 1
+ 5 13572
= 13571 13573
all 13574
spec 34 13311 3078
spec 13575 51 13576
spec 13570 259 13577
+ 13311 8431
+ 572 51
+ 13328 13580
= 13581 13485
+ 1 572
= 1848 13583
spec 15 259 3078
spec 13584 51 13585
refl 13579
law 13587
subst 13582 8431 13566 13586 13588
+ 13435 1
+ 13328 1848
= 13590 13591
+ 13366 5
+ 13593 1
= 13594 13571
all 13595
spec 23 13311 3078
spec 13596 259 13597
spec 13592 51 13598
subst 13565 13579 13567 13589 13599
subst 13565 13567 13433 13578 13600
s 13432
= 1 13564
+ 13432 0
s 13604
+ 13435 0
s 13606
= 13607 193
add0 13432
law 13609
refl 13605
law 13611
subst 13608 13604 13432 13610 13612
addS 13432 0
law 13614
subst 13565 13605 13602 13613 13615
refl 13563
law 13617
subst 13603 13563 13602 13616 13618
= 11623 193
= 11622 1
* 8417 259
* 13566 572
= 13623 1
+ 259 13311
spec 13584 13311 13585
+ 12981 13311
* 51 572
+ 13628 13328
+ 1 13328
= 13629 13630
spec 56 259 3078
refl 13627
law 13633
subst 13631 12981 259 13632 13634
* 13566 1
+ 55 3418
= 13636 13637
* 5933 1
+ 55 59
= 13639 13640
all 13641
spec 80 51 3078
spec 13642 127 13643
spec 13638 259 13644
subst 13624 13627 13625 13635 13645
subst 13624 13625 13432 13626 13646
= 11622 8172
= 620 1
= 1 8431
= 8431 1
+ 127 0
s 13652
= 8039 193
add0 127
law 13655
refl 13653
law 13657
subst 13654 13652 127 13656 13658
addS 127 0
law 13660
subst 13651 13653 618 13659 13661
refl 8429
law 13663
subst 13650 8429 618 13662 13664
subst 13649 8429 8417 8434 13665
refl 11591
law 13667
subst 13648 618 8417 13666 13668
subst 13621 13622 13432 13647 13669
refl 11592
law 13671
subst 13620 11591 13432 13670 13672
subst 13562 13602 13563 13619 13673
subst 13562 13563 13433 13601 13674
refl 13559
law 13676
subst 13561 11592 13433 13675 13677
= 13290 11628
spec 5975 1 5976
refl 13286
law 13681
subst 13679 8 13 13680 13682
subst 13431 13559 13434 13678 13683
subst 13431 13434 13326 13558 13684
refl 13287
law 13686
subst 13430 13286 13326 13685 13687
subst 13321 13327 13319 13429 13688
subst 13320 13287 13319 13689 13687
+ 13316 13440
+ 8875 127
+ 13330 13692
+ 17 13693
+ 13694 13443
= 13695 1
+ 6671 13315
+ 13312 13697
+ 1 13698
+ 5 13699
+ 995 13693
+ 13329 13701
+ 5 13702
+ 17 13703
= 13704 1
+ 5 13698
+ 1 13706
+ 17 13702
+ 5 13708
= 13709 8
= 13708 1
+ 5 13697
+ 13312 13712
+ 17 13701
+ 13329 13714
= 13715 13348
+ 17 7019
+ 995 25
= 13717 13718
+ 5 113
= 13382 13720
all 13721
spec 34 5 3078
spec 13722 6671 13723
spec 13719 13315 13724
refl 13713
law 13726
subst 13716 13712 13317 13725 13727
+ 17 13348
+ 13329 25
= 13729 13730
spec 13722 13312 13723
spec 13731 13697 13732
subst 13711 13713 13318 13728 13733
refl 13707
law 13735
subst 13710 13706 13318 13734 13736
spec 13722 1 13723
spec 32 13698 13738
subst 13705 13707 13319 13737 13739
+ 13315 13440
+ 5 13741
+ 13693 13443
+ 17 13743
= 13744 25
= 13743 1
+ 6671 13314
+ 13312 13747
+ 1 13748
+ 13313 13749
+ 995 13692
+ 13329 13751
+ 5 13752
+ 13330 13753
= 13754 1
+ 13313 13748
+ 1 13756
+ 13330 13752
+ 5 13758
= 13759 8
= 13758 1
+ 13313 13747
+ 13312 13762
+ 13330 13751
+ 13329 13764
= 13765 13348
+ 13330 7019
+ 13330 1
+ 995 13768
= 13767 13769
+ 13367 1
+ 5 13771
= 13370 13772
all 13773
spec 34 13313 3078
spec 13774 6671 13775
spec 13770 13314 13776
refl 13763
law 13778
subst 13766 13762 13697 13777 13779
+ 13330 13348
+ 13329 13768
= 13781 13782
spec 13774 13312 13775
spec 13783 13747 13784
subst 13761 13763 13698 13780 13785
refl 13757
law 13787
subst 13760 13756 13698 13786 13788
+ 13330 8
+ 5 13768
= 13790 13791
spec 13774 1 13775
spec 13792 13748 13793
subst 13755 13757 13699 13789 13794
+ 13314 13440
+ 13313 13796
+ 13692 13443
+ 13330 13798
= 13799 13768
= 13798 1
+ 6671 112
+ 13312 13802
+ 1 13803
+ 260 13804
+ 995 127
+ 13329 13806
+ 5 13807
+ 8875 13808
= 13809 1
+ 260 13803
+ 1 13811
+ 8875 13807
+ 5 13813
= 13814 8
= 13813 1
+ 260 13802
+ 13312 13817
+ 8875 13806
+ 13329 13819
= 13820 13348
+ 8875 7019
+ 995 13363
= 13822 13823
+ 9853 8
+ 9853 1
+ 5 13826
= 13825 13827
all 13828
spec 34 260 3078
spec 13829 6671 13830
spec 13824 112 13831
refl 13818
law 13833
subst 13821 13817 13747 13832 13834
+ 8875 13348
+ 13329 13363
= 13836 13837
spec 13829 13312 13830
spec 13838 13802 13839
subst 13816 13818 13748 13835 13840
refl 13812
law 13842
subst 13815 13811 13748 13841 13843
+ 8875 8
+ 5 13363
= 13845 13846
spec 13829 1 13830
spec 13847 13803 13848
subst 13810 13812 13749 13844 13849
+ 112 13440
+ 260 13851
+ 127 13443
+ 8875 13853
= 13854 13363
= 13853 1
+ 112 13439
+ 1 13857
+ 127 13442
+ 5 13859
= 13860 8
= 13859 1
+ 112 6671
+ 13312 13863
+ 127 995
+ 13329 13865
= 13866 13348
= 128 6604
spec 15 112 3078
spec 13868 6671 13869
refl 13864
law 13871
subst 13867 13863 13802 13870 13872
+ 127 13348
+ 13329 128
= 13874 13875
+ 259 8
+ 5 1297
= 13877 13878
all 13879
spec 34 112 3078
spec 13880 13312 13881
spec 13876 6671 13882
subst 13862 13864 13803 13873 13883
refl 13858
law 13885
subst 13861 13857 13803 13884 13886
spec 13880 1 13881
spec 8424 13439 13888
subst 13856 13858 13804 13887 13889
refl 13852
law 13891
subst 13855 13851 13804 13890 13892
+ 13692 1
+ 8875 128
= 13894 13895
+ 9853 5
+ 13897 1
= 13898 13825
all 13899
spec 23 260 3078
spec 13900 112 13901
spec 13896 13440 13902
subst 13801 13852 13805 13893 13903
subst 13801 13805 13749 13850 13904
refl 13797
law 13906
subst 13800 13796 13749 13905 13907
+ 13693 1
+ 13330 13894
= 13909 13910
spec 13372 13314 13373
spec 13911 13440 13912
subst 13746 13797 13750 13908 13913
subst 13746 13750 13699 13795 13914
refl 13742
law 13916
subst 13745 13741 13699 13915 13917
+ 13694 1
+ 17 13909
= 13919 13920
spec 13384 13315 13385
spec 13921 13440 13922
subst 13696 13742 13700 13918 13923
subst 13696 13700 13319 13740 13924
+ 13316 12158
+ 13694 13303
= 13927 13919
= 13303 1
* 13433 1
* 13436 5
= 13931 1
* 13432 1
+ 55 13933
* 13435 5
+ 225 13935
= 13936 1
+ 1 13933
+ 5 13935
= 13939 8
= 13935 1
* 13311 1
+ 13942 3418
* 13328 5
+ 13944 3282
= 13945 1
+ 13312 3418
+ 13329 3282
= 13948 13348
* 572 1
= 13950 8172
spec 66 259 3078
spec 13951 1 13952
refl 13947
law 13954
subst 13949 3418 6671 13953 13955
+ 1 3282
= 13945 13957
= 13944 1
* 127 6671
* 259 995
= 13961 1
* 7541 259
* 260 1
* 5 3418
= 13964 13965
spec 85 127 8301
spec 13966 259 13967
* 5963 259
* 5609 572
= 13970 8172
= 3418 6671
spec 66 127 3078
spec 13972 1 13973
refl 13969
law 13975
subst 13971 5963 7541 13974 13976
= 1 13970
* 3282 1
* 572 59
= 13979 13980
all 13981
spec 86 127 3078
spec 13982 1 13983
spec 8317 259 13984
subst 13978 13969 13960 13985 13976
subst 13962 13969 13963 13977 13986
subst 13962 13963 13312 13968 13987
* 127 3418
* 259 3282
= 13990 3418
refl 13989
law 13992
subst 13991 3418 6671 13953 13993
* 13328 1
* 259 13950
= 13995 13996
spec 13982 259 13983
spec 13997 1 13998
subst 13959 13989 13960 13994 13999
subst 13959 13960 13312 13988 14000
refl 13943
law 14002
subst 13958 13942 13312 14001 14003
subst 13946 13947 13439 13956 14004
* 13435 1
+ 13995 13950
= 14006 14007
* 13593 1
* 13366 1
+ 14010 59
= 14009 14011
all 14012
spec 80 13311 3078
spec 14013 259 14014
spec 14008 1 14015
subst 13941 13943 13439 14005 14016
refl 13938
law 14018
subst 13940 13933 13439 14017 14019
+ 1 13935
= 13936 14021
refl 13934
law 14023
subst 14022 55 1 3118 14024
subst 13937 13938 13440 14020 14025
* 13436 1
+ 55 14006
= 14027 14028
spec 13642 13432 13643
spec 14029 1 14030
subst 13932 13934 13440 14026 14031
= 13303 64
subst 14033 11592 13433 13675 13306
subst 13929 13930 13440 14032 14034
refl 13926
law 14036
subst 13928 12158 13440 14035 14037
+ 1 13303
= 13309 14039
= 13300 1
= 13300 6604
= 13299 1
= 13299 70
refl 13293
law 14045
subst 14044 11592 13433 13675 14046
subst 14043 13466 13323 13510 14047
refl 13294
law 14049
subst 14042 13293 13323 14048 14050
subst 14041 13351 13316 13388 14051
+ 13294 12158
refl 14053
law 14054
subst 14040 13294 13316 14052 14055
subst 13310 13926 13691 14038 14056
subst 13310 13691 13319 13925 14057
subst 13310 13319 13287 13690 14058
subst 13302 12158 17 13308 14059
subst 13292 13294 572 13298 14060
mp 13288 13289 14061
intro 14062
mp 13285 3078 14063
intro 14064
gen 14065
mp 13279 3078 14066
intro 14067
dne 14068
mp 13276 3078 14069
intro 14070
gen 14071
mp 525 13271 14072
intro 14073
dne 14074
mp 539 13265 14075
intro 14076
intro 14077
intro 14078
gen 14079
gen 14080
gen 14081
gen 14082
gen 14083
mp 549 13258 14084
intro 14085
* 723 1460
+ 112 14087
= 14088 1
* 1 1611
* 1 5832
* 112 112
* 17 14092
* 1 14093
+ 17 5832
+ 5 14095
+ 14094 14096
+ 14091 14097
+ 14090 14098
+ 64 14099
* 5 1460
+ 14101 112
* 14102 618
+ 14103 17
= 1 14104
= 14104 1
+ 14094 14095
+ 14091 14107
+ 14090 14108
+ 64 14109
+ 14110 5
* 5 9992
* 5 3119
* 127 127
* 112 14114
* 5 14115
+ 112 3119
+ 14116 14117
+ 14113 14118
+ 14112 14119
+ 5820 14120
+ 14121 17
= 14122 1
+ 14109 5
+ 64 14124
+ 14120 17
+ 5820 14126
= 14127 5831
= 14126 1
+ 14108 5
+ 14090 14130
+ 14119 17
+ 14112 14132
+ 14112 1
= 14133 14134
= 14132 1
+ 14107 5
+ 14091 14137
+ 14118 17
+ 14113 14139
+ 14113 1
= 14140 14141
= 14139 1
+ 14095 5
+ 14094 14144
+ 14117 17
+ 14116 14146
+ 14116 1
= 14147 14148
= 14146 1
+ 5 5832
+ 17 14151
+ 112 25
+ 17 113
= 14153 14154
spec 8425 5 8426
spec 14155 5832 14156
+ 5832 5
+ 17 14158
+ 3119 17
+ 112 14160
= 14161 113
+ 3119 1
+ 1 3119
= 14163 14164
spec 15 5832 3078
spec 14165 5 14166
refl 14159
law 14168
subst 14162 14158 14151 14167 14169
+ 14117 1
+ 112 14163
= 14171 14172
spec 8443 5832 8444
spec 14173 5 14174
subst 14150 14159 14152 14170 14175
subst 14150 14152 14096 14157 14176
refl 14145
law 14178
subst 14149 14144 14096 14177 14179
+ 14118 1
+ 14116 14171
= 14181 14182
* 259 259
* 127 14184
* 17 14185
+ 14186 5
+ 14187 1
+ 14186 8
= 14188 14189
all 14190
spec 23 14094 3078
spec 14191 14095 14192
spec 14183 5 14193
subst 14143 14145 14097 14180 14194
refl 14138
law 14196
subst 14142 14137 14097 14195 14197
+ 14119 1
+ 14113 14181
= 14199 14200
* 17 13311
+ 14202 5
+ 14203 1
+ 14202 8
= 14204 14205
all 14206
spec 23 14091 3078
spec 14207 14107 14208
spec 14201 5 14209
subst 14136 14138 14098 14198 14210
refl 14131
law 14212
subst 14135 14130 14098 14211 14213
+ 14120 1
+ 14112 14199
= 14215 14216
* 17 854
+ 14218 5
+ 14219 1
+ 14218 8
= 14220 14221
all 14222
spec 23 14090 3078
spec 14223 14108 14224
spec 14217 5 14225
subst 14129 14131 14099 14214 14226
refl 14125
law 14228
subst 14128 14124 14099 14227 14229
+ 14121 1
+ 5820 14215
= 14231 14232
+ 14158 1
+ 5832 8
= 14234 14235
all 14236
spec 23 64 3078
spec 14237 14109 14238
spec 14233 5 14239
subst 14123 14125 14100 14230 14240
= 14104 42
= 14103 1
+ 14091 17
+ 64 14244
* 14245 8367
+ 14113 112
+ 5820 14247
* 14248 8417
= 14249 1
+ 64 14090
+ 14251 14108
+ 5820 14112
+ 14253 1
+ 5820 14134
= 14254 14255
spec 14237 14090 14238
spec 14256 14108 14257
* 64 8367
* 14244 8367
+ 14259 14260
* 5820 8417
* 14247 8417
+ 14262 14263
= 14264 1
+ 14251 14260
+ 14253 14263
= 14267 14254
= 14263 1
+ 14091 14094
+ 14270 14095
+ 14113 14116
+ 14272 1
+ 14113 14148
= 14273 14274
spec 14207 14094 14208
spec 14275 14095 14276
* 14091 8367
* 17 8367
+ 14278 14279
* 14113 8417
* 112 8417
+ 14281 14282
= 14283 1
+ 14270 14279
+ 14272 14282
= 14286 14273
= 14282 1
+ 5943 5832
+ 5945 3119
= 14290 14164
refl 14289
law 14292
subst 14291 5943 17 5954 14293
spec 5961 112 5968
subst 14288 14289 14095 14294 14295
refl 14285
law 14297
subst 14287 14279 14095 14296 14298
+ 1 14282
= 14283 14300
= 14281 1
* 14091 51
* 14091 112
+ 14303 14304
* 14113 51
* 14113 127
+ 14306 14307
= 14308 1
+ 14091 14304
+ 14113 14307
= 14311 14141
= 14307 1
* 5832 112
* 1 14314
* 3119 127
* 5 14316
= 14317 59
* 3119 1
* 112 5963
= 14319 14320
all 8314
spec 86 17 3078
spec 14322 112 14323
spec 14321 112 14324
refl 14315
law 14326
subst 14318 14314 14093 14325 14327
* 14113 1
* 5 14319
= 14329 14330
spec 85 5832 8301
spec 14331 112 14332
subst 14313 14315 14094 14328 14333
refl 14310
law 14335
subst 14312 14304 14094 14334 14336
+ 1 14307
= 14308 14338
spec 53 14091 3078
refl 14305
law 14341
subst 14339 14303 14091 14340 14342
subst 14309 14310 14270 14337 14343
* 14113 296
+ 14306 14329
= 14345 14346
* 14202 8
* 14202 5
* 14202 1
+ 14349 14350
= 14348 14351
all 14352
spec 74 14091 3078
spec 14353 51 14354
spec 14347 112 14355
subst 14302 14305 14270 14344 14356
refl 14280
law 14358
subst 14301 14278 14270 14357 14359
subst 14284 14285 14271 14299 14360
* 14247 1
+ 14329 318
= 14362 14363
* 14203 1
+ 14350 59
= 14365 14366
all 14367
spec 80 14091 3078
spec 14368 17 14369
spec 14364 8367 14370
subst 14269 14280 14271 14361 14371
subst 14269 14271 14108 14277 14372
refl 14266
law 14374
subst 14268 14260 14108 14373 14375
+ 1 14263
= 14264 14377
= 14262 1
* 64 51
* 64 112
+ 14380 14381
* 5820 51
* 5820 127
+ 14383 14384
= 14385 1
+ 64 14381
+ 5820 14384
= 14388 5831
* 5820 1
* 5 70
= 14390 14391
spec 85 5 8301
spec 14392 112 14393
refl 14387
law 14395
subst 14389 14381 14090 14394 14396
+ 1 14384
= 14385 14398
spec 53 64 3078
refl 14382
law 14401
subst 14399 14380 64 14400 14402
subst 14386 14387 14251 14397 14403
* 5820 296
+ 14383 14390
= 14405 14406
* 5832 8
* 5832 5
* 5832 1
+ 14409 14410
= 14408 14411
all 14412
spec 74 64 3078
spec 14413 51 14414
spec 14407 112 14415
subst 14379 14382 14251 14404 14416
refl 14261
law 14418
subst 14378 14259 14251 14417 14419
subst 14265 14266 14252 14376 14420
* 14248 1
+ 14390 14362
= 14422 14423
* 14158 1
+ 14410 59
= 14425 14426
all 14427
spec 80 64 3078
spec 14428 14244 14429
spec 14424 8367 14430
subst 14250 14261 14252 14421 14431
subst 14250 14252 14110 14258 14432
* 14245 363
* 14248 618
= 14435 14422
spec 13868 51 13869
= 1 8429
= 8429 1
= 13653 193
add0 112
law 14441
refl 8396
law 14443
subst 14440 8146 112 14442 14444
addS 112 0
law 14446
subst 14439 8396 363 14445 14447
refl 8393
law 14449
subst 14438 8393 363 14448 14450
subst 5814 8393 8367 14437 14451
refl 14434
law 14453
subst 14436 363 8367 14452 14454
* 1 618
= 14103 14456
= 14102 1
+ 64 14091
+ 14459 17
+ 5820 14113
+ 14461 1
+ 5820 14141
= 14462 14463
spec 14237 14091 14238
spec 14464 17 14465
= 14102 5939
= 14101 1
* 1 14151
* 5 25
+ 5820 59
= 14470 14471
spec 73 5 13528
spec 14472 5832 14473
= 14101 59
= 1460 1
= 1460 42
spec 8305 17 8306
refl 505
law 14479
subst 14477 413 5832 14478 14480
subst 14476 14158 14151 14167 14481
refl 508
law 14483
subst 14475 505 14151 14482 14484
subst 14468 14469 14459 14474 14485
refl 509
law 14487
subst 14467 508 14459 14486 14488
subst 14458 14460 14245 14466 14489
refl 510
law 14491
subst 14457 509 14245 14490 14492
subst 14243 14434 14246 14455 14493
subst 14243 14246 14110 14433 14494
refl 511
law 14496
subst 14242 510 14110 14495 14497
subst 14106 14111 14100 14241 14498
subst 14105 511 14100 14499 14497
+ 14094 14151
+ 14091 14501
+ 14090 14502
+ 64 14503
+ 17 14504
+ 17 3119
+ 14116 14506
+ 14113 14507
+ 14112 14508
+ 5820 14509
+ 112 14510
= 14511 1
+ 17 14503
+ 64 14513
+ 112 14509
+ 5820 14515
= 14516 5831
= 14515 1
+ 17 14502
+ 14090 14519
+ 112 14508
+ 14112 14521
= 14522 14134
= 14521 1
+ 17 14501
+ 14091 14525
+ 112 14507
+ 14113 14527
= 14528 14141
= 14527 1
+ 14094 14152
+ 112 14506
+ 14116 14532
= 14533 14148
refl 14531
law 14535
subst 14534 14152 14096 14157 14536
+ 112 14148
+ 14116 113
= 14538 14539
spec 8425 14094 8426
spec 14540 14151 14541
subst 14530 14531 14097 14537 14542
refl 14526
law 14544
subst 14529 14525 14097 14543 14545
+ 112 14141
+ 14113 113
= 14547 14548
spec 8425 14091 8426
spec 14549 14501 14550
subst 14524 14526 14098 14546 14551
refl 14520
law 14553
subst 14523 14519 14098 14552 14554
+ 112 14134
+ 14112 113
= 14556 14557
spec 8425 14090 8426
spec 14558 14502 14559
subst 14518 14520 14099 14555 14560
refl 14514
law 14562
subst 14517 14513 14099 14561 14563
+ 112 5831
+ 5820 113
= 14565 14566
spec 8425 64 8426
spec 14567 14503 14568
subst 14512 14514 14100 14564 14569
= 14088 113
= 14087 1
+ 1 1100
+ 51 14573
* 14574 14151
+ 5 959
+ 51 14576
* 14577 14506
= 14578 1
+ 14090 14270
+ 64 14580
+ 14151 14581
+ 14112 14272
+ 5820 14583
+ 14506 14584
= 14585 1
+ 14094 5832
+ 14091 14587
+ 14090 14588
+ 64 14589
+ 5 14590
+ 14116 3119
+ 14113 14592
+ 14112 14593
+ 5820 14594
+ 17 14595
= 14596 1
+ 5 14589
+ 64 14598
+ 17 14594
+ 5820 14600
= 14601 5831
= 14600 1
+ 5 14588
+ 14090 14604
+ 17 14593
+ 14112 14606
= 14607 14134
= 14606 1
+ 5 14587
+ 14091 14610
+ 17 14592
+ 14113 14612
= 14613 14141
+ 17 14148
+ 14116 25
= 14615 14616
spec 13722 14094 13723
spec 14617 5832 14618
refl 14611
law 14620
subst 14614 14610 14501 14619 14621
+ 17 14141
+ 14113 25
= 14623 14624
spec 13722 14091 13723
spec 14625 14587 14626
subst 14609 14611 14502 14622 14627
refl 14605
law 14629
subst 14608 14604 14502 14628 14630
+ 17 14134
+ 14112 25
= 14632 14633
spec 13722 14090 13723
spec 14634 14588 14635
subst 14603 14605 14503 14631 14636
refl 14599
law 14638
subst 14602 14598 14503 14637 14639
+ 17 5831
+ 5820 25
= 14641 14642
spec 13722 64 13723
spec 14643 14589 14644
subst 14597 14599 14504 14640 14645
+ 5832 14581
+ 5 14647
+ 3119 14584
+ 17 14649
= 14650 25
= 14649 1
+ 5832 14580
+ 64 14653
+ 3119 14583
+ 5820 14655
= 14656 5831
= 14655 1
+ 5832 14270
+ 14090 14659
+ 3119 14272
+ 14112 14661
= 14662 14134
= 14661 1
+ 5832 14094
+ 14091 14665
+ 3119 14116
+ 14113 14667
= 14668 14141
spec 14165 14094 14166
refl 14666
law 14671
subst 14669 14665 14587 14670 14672
+ 3119 14141
+ 14113 14163
= 14674 14675
+ 13311 8
+ 13311 1
+ 5 14678
= 14677 14679
all 14680
spec 34 5832 3078
spec 14681 14091 14682
spec 14676 14094 14683
subst 14664 14666 14588 14673 14684
refl 14660
law 14686
subst 14663 14659 14588 14685 14687
+ 3119 14134
+ 14112 14163
= 14689 14690
spec 14681 14090 14682
spec 14691 14270 14692
subst 14658 14660 14589 14688 14693
refl 14654
law 14695
subst 14657 14653 14589 14694 14696
+ 3119 5831
+ 5820 14163
= 14698 14699
spec 14681 64 14682
spec 14700 14580 14701
subst 14652 14654 14590 14697 14702
refl 14648
law 14704
subst 14651 14647 14590 14703 14705
+ 14506 1
+ 17 14163
= 14707 14708
spec 13384 5832 13385
spec 14709 14581 14710
subst 14586 14648 14591 14706 14711
subst 14586 14591 14504 14646 14712
* 51 14151
* 14573 14151
+ 14714 14715
* 51 14506
* 14576 14506
+ 14717 14718
= 14719 1
+ 14151 14715
+ 14506 14718
= 14722 14707
= 14718 1
+ 14090 14094
+ 14459 14725
+ 14112 14116
+ 14461 14727
= 14728 1
+ 14091 14725
+ 64 14730
+ 14113 14727
+ 5820 14732
= 14733 5831
+ 14113 14134
+ 14112 14141
= 14735 14736
+ 14202 1
+ 5 14738
= 14205 14739
all 14740
spec 34 14091 3078
spec 14741 14090 14742
spec 14737 14094 14743
refl 14731
law 14745
subst 14734 14730 14580 14744 14746
spec 14464 14725 14465
subst 14729 14731 14581 14747 14748
* 1100 14151
+ 14469 14750
* 5 14506
* 959 14506
+ 14752 14753
= 14754 1
+ 14459 14750
+ 14461 14753
= 14757 14462
= 14753 1
* 1100 5
* 1100 5832
+ 14760 14761
* 959 17
* 959 3119
+ 14763 14764
= 14765 1
+ 14090 14761
+ 14112 14764
= 14768 14134
= 14764 1
* 112 5832
* 1 14771
* 127 3119
* 5 14773
= 14774 59
= 14773 1
* 413 112
* 1459 127
= 14778 7541
refl 14777
law 14780
subst 14779 413 5832 14478 14781
= 1 14778
* 1459 1
* 127 318
= 14784 14785
spec 8318 17 8319
spec 14786 112 14787
subst 14783 14777 14771 14788 14781
subst 14776 14777 14314 14782 14789
subst 14776 14314 14093 14325 14790
refl 14772
law 14792
subst 14775 14771 14093 14791 14793
spec 8300 5832 8302
subst 14770 14772 14094 14794 14795
refl 14767
law 14797
subst 14769 14761 14094 14796 14798
+ 1 14764
= 14765 14800
= 14763 1
* 1 148
* 5 146
= 14804 59
spec 8305 5 8306
refl 14803
law 14807
subst 14805 148 1611 14806 14808
spec 8300 5 8302
subst 14802 14803 14090 14809 14810
refl 14762
law 14812
subst 14801 14760 14090 14811 14813
subst 14766 14767 14725 14799 14814
* 959 25
+ 14763 8298
= 14816 14817
* 17 259
* 14819 8
* 14819 5
* 14819 1
+ 14821 14822
= 14820 14823
all 14824
spec 74 1100 3078
spec 14825 5 14826
spec 14818 5832 14827
subst 14759 14762 14725 14815 14828
refl 14756
law 14830
subst 14758 14750 14725 14829 14831
+ 1 14753
= 14754 14833
refl 14751
law 14835
subst 14834 14469 14459 14474 14836
subst 14755 14756 14726 14832 14837
* 14576 1
+ 59 8298
= 14839 14840
spec 79 1100 13554
spec 14841 14151 14842
subst 14724 14751 14726 14838 14843
subst 14724 14726 14581 14749 14844
refl 14721
law 14846
subst 14723 14715 14581 14845 14847
+ 1 14718
= 14719 14849
= 14717 1
* 51 5832
+ 225 14852
* 51 3119
+ 9071 14854
= 14855 1
+ 5 14852
+ 17 14854
= 14858 25
spec 56 5832 3078
refl 14857
law 14861
subst 14859 14852 5832 14860 14862
+ 1 14854
= 14855 14864
spec 56 5 3078
refl 14853
law 14867
subst 14865 225 5 14866 14868
subst 14856 14857 14151 14863 14869
* 51 25
+ 9071 55
= 14871 14872
* 51 8
+ 225 55
= 14874 14875
all 14876
spec 74 51 3078
spec 14877 5 14878
spec 14873 5832 14879
subst 14851 14853 14151 14870 14880
refl 14716
law 14882
subst 14850 14714 14151 14881 14883
subst 14720 14721 14582 14848 14884
* 14577 1
+ 55 14839
= 14886 14887
spec 13642 14573 13643
spec 14888 14151 14889
subst 14579 14716 14582 14885 14890
subst 14579 14582 14504 14713 14891
* 14574 505
* 14577 1460
= 14894 14886
refl 14893
law 14896
subst 14895 505 14151 14482 14897
* 1 1460
= 14087 14899
= 723 1
+ 14573 51
+ 14576 51
= 14903 1
+ 51 1100
+ 1 14905
+ 5 296
+ 51 8
= 14907 14908
spec 34 1 3078
spec 33 51 14910
spec 14909 1100 14911
+ 1100 51
+ 1 14913
+ 959 51
+ 5 14915
= 14916 8
+ 959 1
+ 1 959
= 14918 14919
spec 15 1100 3078
spec 14920 51 14921
refl 14914
law 14923
subst 14917 14913 14905 14922 14924
+ 14576 1
+ 5 14918
= 14926 14927
spec 22 1100 13426
spec 14928 51 14929
subst 14904 14914 14906 14925 14930
subst 14904 14906 14574 14912 14931
s 14573
= 1 14903
+ 14573 0
s 14935
+ 14576 0
s 14937
= 14938 193
add0 14573
law 14940
refl 14936
law 14942
subst 14939 14935 14573 14941 14943
addS 14573 0
law 14945
subst 14904 14936 14933 14944 14946
refl 14902
law 14948
subst 14934 14902 14933 14947 14949
= 723 193
= 625 1
* 8367 1
* 8417 5
= 14954 1
+ 55 318
+ 225 1469
= 14957 1
+ 1 318
+ 5 1469
= 14960 8
refl 14959
law 14962
subst 14961 318 1100 8307 14963
+ 1 1469
= 14957 14965
refl 14956
law 14967
subst 14966 55 1 3118 14968
subst 14958 14959 14573 14964 14969
* 8417 1
+ 55 5963
= 14971 14972
spec 13642 112 13643
spec 14973 1 14974
subst 14955 14956 14573 14970 14975
= 625 64
refl 368
law 14978
subst 14977 363 8367 14452 14979
subst 14952 14953 14573 14976 14980
refl 504
law 14982
subst 14951 368 14573 14981 14983
subst 14901 14933 14902 14950 14984
subst 14901 14902 14574 14932 14985
refl 506
law 14987
subst 14900 504 14574 14986 14988
subst 14572 14893 14575 14898 14989
subst 14572 14575 14504 14892 14990
refl 507
law 14992
subst 14571 506 14504 14991 14993
subst 14089 14505 14100 14570 14994
subst 14089 14100 511 14500 14995
gen 14996
gen 14997
gen 14998
gen 14999
mp 516 14086 15000
intro 15001
imp 483 12872
all 15003
imp 15004 89
all 15005
imp 15006 89
imp 204 15007
all 15008
spec 15008 1 3078
spec 92 1 3078
mp 92 15010 15011
intro 15012
imp 367 12872
all 15014
imp 15015 89
all 15016
imp 15017 89
imp 219 15018
imp 15008 15019
all 15020
= 7 0
imp 15022 89
all 15023
imp 15024 89
imp 15025 494
all 15026
imp 15027 89
all 15028
imp 15029 89
imp 97 15030
ind 15008
s 6498
* 15033 1
* 245 0
s 15035
= 15034 15036
imp 15037 89
all 15038
imp 15039 89
imp 15025 15040
all 15041
spec 15028 0 3078
spec 181 1 3078
imp 97 186
imp 243 15045
imp 108 5746
imp 1379 15047
all 15048
spec 125 193 3078
spec 15049 0 15050
spec 15046 1 15051
mp 15025 15052 3078
mp 97 15053 4159
mp 180 15044 15054
intro 15055
dne 15056
intro 15057
gen 15058
mp 15042 15043 15059
intro 15060
intro 15061
mp 15031 15032 15062
spec 12117 5 12118
mp 102 15064 12120
mp 219 15065 3078
mp 204 3078 15066
* 11623 17
s 15068
= 12882 15069
imp 15070 89
all 15071
imp 15072 89
imp 6855 15073
all 15074
imp 15075 89
all 15076
imp 15077 89
* 444 5
= 15079 13059
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
* 574 5
= 15086 13070
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 1492 15093
imp 3887 15094
imp 11621 15095
imp 1283 15096
imp 1959 11667
imp 309 15098
all 15099
* 742 5
s 13095
= 15101 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 219 15109
imp 3462 15110
imp 15100 15111
imp 2023 15112
all 15113
= 59 747
imp 15115 89
all 15116
imp 15117 89
imp 428 15118
imp 309 15119
all 15120
* 775 5
* 10908 1
s 15123
= 15122 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 219 15131
imp 439 15132
imp 15121 15133
imp 1807 15134
all 15135
all 15136
spec 460 112 3078
spec 15137 17 15138
spec 15114 17 15139
spec 15097 5 15140
mp 424 15141 3078
mp 435 15142 3078
mp 4247 15143 4282
mp 797 15144 3078
* 13198 17
s 15146
= 13226 15147
imp 15148 89
all 15149
imp 15150 89
imp 6870 15151
all 15152
imp 15153 89
all 15154
imp 15155 89
= 7 846
imp 15157 89
all 15158
imp 15159 89
* 11868 1
* 11899 17
s 15162
= 15161 15163
imp 15164 89
all 15165
imp 15166 89
imp 15160 15167
all 15168
imp 15169 89
all 15170
imp 15171 89
* 127 15147
+ 15173 17
* 13198 15174
s 15175
= 13226 15176
imp 15177 89
all 15178
imp 15179 89
imp 6870 15180
all 15181
* 17 13059
+ 15183 1
spec 15170 15184 3078
* 775 1
= 15186 5
imp 15187 89
all 15188
imp 15189 89
s 13303
* 12931 15191
* 112 15191
+ 15193 5
* 11623 15194
s 15195
= 1 15176
* 13198 1
s 15198
* 127 15199
+ 15200 1
* 13198 15201
s 15202
* 13200 15199
= 15203 15204
* 11899 1
s 15206
* 5 15207
+ 15208 1
* 11899 15209
s 15210
* 11899 5
s 15212
* 15213 15207
= 15211 15214
all 15215
spec 471 11623 3078
spec 15216 112 15217
spec 15205 5 15218
refl 15196
law 15220
subst 15197 15196 15192 15219 15221
imp 6154 89
* 13200 15147
= 13226 15224
imp 15225 89
all 15226
imp 15227 89
* 11899 259
s 15229
= 15186 15230
imp 15231 89
all 15232
imp 15233 89
* 15230 5
= 15186 15235
imp 15236 89
all 15237
imp 15238 89
imp 15234 15239
= 13150 17
imp 15241 89
all 15242
imp 15243 89
= 13150 69
imp 15245 89
all 15246
imp 15247 89
imp 15244 15248
all 15249
* 193 572
s 15251
spec 329 15252 3078
spec 15250 12931 15253
spec 15240 15191 15254
= 15161 15230
imp 15256 89
all 15257
imp 15258 89
imp 1725 15259
spec 15260 1 3078
spec 210 1 3078
spec 209 127 15262
spec 332 1 3078
spec 331 127 15264
mp 6870 15265 3078
mp 1353 15263 15266
mp 15223 15267 3078
mp 1468 15261 15268
mp 13230 15255 15269
mp 15228 3078 15270
intro 15271
* 11899 112
s 15273
* 15230 15274
= 15161 15275
imp 15276 89
all 15277
imp 15278 89
subst 4392 1 127 3078 4394
* 846 747
s 15281
* 15282 1
= 15283 5
imp 15284 89
all 15285
imp 15286 89
* 15191 12931
= 1 15224
* 13200 1
* 1 13200
= 15290 15291
spec 66 12931 3078
spec 15292 15191 15293
refl 15192
law 15295
subst 15289 15192 15288 15294 15296
* 10878 1
= 15298 15147
imp 15299 89
all 15300
imp 15301 89
= 15283 15274
imp 15303 89
all 15304
imp 15305 89
* 15274 5
= 15283 15307
imp 15308 89
all 15309
imp 15310 89
imp 15306 15311
* 1690 780
s 15313
* 15314 1
= 15315 17
imp 15316 89
all 15317
imp 15318 89
= 15315 69
imp 15320 89
all 15321
imp 15322 89
imp 15319 15323
all 15324
spec 329 10849 3078
spec 15325 15191 15326
spec 15312 12931 15327
* 10849 17
= 15329 15191
spec 15300 17 3078
mp 15330 15331 3078
intro 15332
mp 15302 15328 15333
subst 15287 15288 15192 15297 15334
subst 15279 127 1 15280 15335
mp 15228 3078 15336
intro 15337
mp 15223 15272 15338
intro 15339
dne 15340
subst 15190 15192 15196 15222 15341
intro 15342
gen 15343
mp 15182 15185 15344
intro 15345
mp 15172 3078 15346
intro 15347
gen 15348
mp 15082 3078 15349
intro 15350
dne 15351
mp 15156 3078 15352
intro 15353
gen 15354
mp 15085 15145 15355
intro 15356
dne 15357
mp 15078 3078 15358
intro 15359
gen 15360
mp 15006 15067 15361
intro 15362
dne 15363
intro 15364
intro 15365
gen 15366
mp 15021 15063 15367
mp 15009 15013 15368
intro 15369
intro 15370
gen 15371
gen 15372
mp 503 15002 15373
intro 15374
s 148
* 17 15376
+ 15377 5
* 112 15378
s 15379
= 15380 1
* 17 17
* 5 15382
* 1 15383
+ 6310 5820
+ 15384 15385
+ 51 15386
s 413
* 15388 15376
= 1 15389
= 15389 1
+ 51 5820
+ 51 6310
* 15392 15393
+ 51 5832
+ 51 1611
* 15395 15396
= 15397 1
+ 15384 5820
+ 15393 15399
* 5 14093
+ 15401 5832
+ 15396 15402
= 15403 1
+ 6310 15399
+ 51 15405
+ 1611 15402
+ 51 15407
= 15408 296
+ 15401 1
+ 1611 15410
+ 1611 1
+ 15401 15412
= 15411 15413
+ 9992 8
+ 9992 1
+ 5 15416
= 15415 15417
all 15418
spec 34 6310 3078
spec 15419 15384 15420
spec 15414 5820 15421
refl 15406
law 15423
subst 15409 15405 15386 15422 15424
+ 15396 1
+ 51 15412
= 15426 15427
+ 5933 1
= 15429 14908
all 15430
spec 23 51 3078
spec 15431 6310 15432
spec 15428 15399 15433
subst 15404 15406 15387 15425 15434
* 51 15393
* 5820 15393
+ 15436 15437
* 51 15396
* 5832 15396
+ 15439 15440
= 15441 1
+ 15393 15437
+ 15396 15440
= 15444 15426
= 15440 1
+ 5820 15384
spec 5835 15384 5836
* 5820 6310
+ 14383 15449
* 5832 51
* 5832 1611
+ 15451 15452
= 15453 1
+ 5820 15449
+ 5832 15452
= 15456 5833
= 15452 1
* 1 15382
* 5 15459
* 5 14092
* 17 15461
= 15462 1
* 64 15382
spec 14392 15382 14393
* 59 15382
* 69 14092
* 1 14092
= 15467 15468
= 70 6310
spec 66 5 3078
spec 15470 1 15471
refl 15466
law 15473
subst 15469 59 64 15472 15474
= 1 15467
* 148 1
* 112 59
= 15477 15478
all 15479
spec 86 5 3078
spec 15480 1 15481
spec 84 15382 15482
subst 15476 15466 15460 15483 15474
subst 15463 15466 15464 15475 15484
subst 15463 15464 15384 15465 15485
* 17 6310
* 5 15487
* 112 1611
* 17 15489
= 15490 70
= 15489 1
* 6310 17
* 1611 1
* 5 318
= 15494 15495
spec 85 17 8301
spec 15496 17 15497
* 70 17
* 148 112
= 15500 1100
spec 5824 1 5825
refl 15499
law 15503
subst 15501 70 6310 15502 15504
= 1 15500
spec 14322 1 14323
spec 15479 17 15507
subst 15506 15499 15487 15508 15504
subst 15492 15499 15493 15505 15509
subst 15492 15493 15459 15498 15510
refl 15488
law 15512
subst 15491 15487 15459 15511 15513
* 17 318
= 14410 15515
spec 15480 17 15481
spec 15516 6310 15517
subst 15458 15488 15460 15514 15518
subst 15458 15460 15384 15486 15519
refl 15455
law 15521
subst 15457 15449 15384 15520 15522
+ 1 15452
= 15453 15524
spec 53 5820 3078
refl 15450
law 15527
subst 15525 14383 5820 15526 15528
subst 15454 15455 15447 15523 15529
* 5832 296
+ 15451 14410
= 15531 15532
* 3119 8
* 3119 5
+ 15535 14319
= 15534 15536
all 15537
spec 74 5820 3078
spec 15538 51 15539
spec 15533 6310 15540
subst 15446 15450 15447 15530 15541
subst 15446 15447 15399 15448 15542
refl 15443
law 15544
subst 15445 15437 15399 15543 15545
+ 1 15440
= 15441 15547
= 15439 1
* 51 51
* 51 6310
+ 15550 15551
* 51 1611
+ 15550 15553
= 15554 1
+ 51 15551
+ 51 15553
= 15557 296
spec 56 6310 3078
refl 15556
law 15560
subst 15558 15551 6310 15559 15561
+ 1 15553
= 15554 15563
spec 56 51 3078
refl 15552
law 15566
subst 15564 15550 51 15565 15567
subst 15555 15556 15393 15562 15568
* 51 296
+ 15550 55
= 15570 15571
spec 14877 51 14878
spec 15572 6310 15573
subst 15549 15552 15393 15569 15574
refl 15438
law 15576
subst 15548 15436 15393 15575 15577
subst 15442 15443 15400 15546 15578
* 15395 1
+ 55 14410
= 15580 15581
spec 13642 5820 13643
spec 15582 15393 15583
subst 15398 15438 15400 15579 15584
subst 15398 15400 15387 15435 15585
* 15392 462
* 15395 15376
= 15588 15580
= 15376 1
+ 6310 51
+ 1 1611
= 15412 15592
spec 15 6310 3078
spec 15593 51 15594
s 6310
+ 1611 51
= 1 15597
= 15597 1
+ 6310 0
s 15600
+ 1611 0
s 15602
= 15603 193
add0 6310
law 15605
refl 15601
law 15607
subst 15604 15600 6310 15606 15608
addS 6310 0
law 15610
subst 15599 15601 15596 15609 15611
refl 15591
law 15613
subst 15598 15591 15596 15612 15614
= 15376 193
refl 462
law 15617
subst 15616 70 6310 15502 15618
subst 15590 15596 15591 15615 15619
subst 15590 15591 15393 15595 15620
refl 15587
law 15622
subst 15589 462 15393 15621 15623
* 1 15376
= 15389 15625
= 15388 1
+ 5820 51
spec 5835 51 5836
s 5820
+ 5832 51
= 1 15631
= 15631 1
+ 5820 0
s 15634
+ 5832 0
s 15636
= 15637 193
add0 5820
law 15639
refl 15635
law 15641
subst 15638 15634 5820 15640 15642
addS 5820 0
law 15644
subst 15633 15635 15630 15643 15645
refl 15628
law 15647
subst 15632 15628 15630 15646 15648
= 15388 193
refl 467
law 15651
subst 15650 69 5820 5826 15652
subst 15627 15630 15628 15649 15653
subst 15627 15628 15392 15629 15654
refl 468
law 15656
subst 15626 467 15392 15655 15657
subst 15391 15587 15394 15624 15658
subst 15391 15394 15387 15586 15659
subst 15390 468 15387 15660 15657
+ 15386 51
+ 1611 5832
+ 15401 15663
+ 15664 51
= 15665 1
+ 51 15385
+ 15384 15667
+ 15401 296
+ 51 15410
= 15669 15670
* 17 14115
+ 15672 8
+ 15672 1
+ 5 15674
= 15673 15675
all 15676
spec 34 15384 3078
spec 15677 51 15678
spec 15671 15385 15679
+ 15385 51
+ 15384 15681
+ 15663 51
+ 15401 15683
= 15684 15410
= 15683 1
+ 6310 15392
+ 1611 296
= 15688 15427
spec 15419 51 15420
spec 15689 5820 15690
+ 6310 15628
+ 1611 15631
= 15693 15412
refl 15692
law 15695
subst 15694 15628 15392 15629 15696
+ 15663 1
+ 1611 5833
= 15698 15699
+ 9992 5
+ 15701 1
= 15702 15415
all 15703
spec 23 6310 3078
spec 15704 5820 15705
spec 15700 51 15706
subst 15686 15692 15687 15697 15707
subst 15686 15687 15667 15691 15708
refl 15682
law 15710
subst 15685 15681 15667 15709 15711
+ 15664 1
+ 15401 15698
= 15713 15714
+ 15672 5
+ 15716 1
= 15717 15673
all 15718
spec 23 15384 3078
spec 15719 15385 15720
spec 15715 51 15721
subst 15666 15682 15668 15712 15722
subst 15666 15668 15387 15680 15723
s 15386
= 1 15665
+ 15386 0
s 15727
+ 15664 0
s 15729
= 15730 193
add0 15386
law 15732
refl 15728
law 15734
subst 15731 15727 15386 15733 15735
addS 15386 0
law 15737
subst 15666 15728 15725 15736 15738
refl 15662
law 15740
subst 15726 15662 15725 15739 15741
= 15380 193
= 15379 1
* 1 5820
+ 15745 5
+ 1 15746
* 17 15747
* 5 5832
+ 15749 17
+ 5 15750
* 112 15751
= 15752 1
* 17 15746
+ 70 15754
* 112 15750
+ 148 15756
= 15757 1
+ 6310 15754
+ 1611 15756
= 15760 15412
= 15756 1
* 17 15745
+ 15763 69
* 112 15749
+ 15765 413
= 15766 1
+ 15384 69
+ 15401 413
= 15769 15410
refl 15768
law 15771
subst 15770 69 5820 5826 15772
= 15766 5952
= 15765 1
* 17 5820
* 1 15776
* 5 14771
= 15778 59
= 14771 1
* 5820 17
spec 15516 17 15517
* 69 17
= 14777 1100
refl 15783
law 15785
subst 15784 69 5820 5826 15786
= 1 14777
* 413 1
* 112 70
= 15789 15790
spec 14322 5 14323
spec 15791 17 15792
subst 15788 15783 15776 15793 15786
subst 15780 15783 15781 15787 15794
subst 15780 15781 15383 15782 15795
refl 15777
law 15797
subst 15779 15776 15383 15796 15798
* 6310 5820
spec 15496 5820 15497
* 70 5820
* 148 5832
= 15803 14091
refl 15802
law 15805
subst 15804 70 6310 15502 15806
= 1 15803
spec 15479 5820 15507
subst 15808 15802 15763 15809 15806
subst 15775 15802 15800 15807 15810
subst 15775 15800 15777 15801 15811
subst 15775 15777 15384 15799 15812
refl 15764
law 15814
subst 15774 15763 15384 15813 15815
subst 15767 15768 15399 15773 15816
+ 15749 1
* 112 15818
+ 15765 318
= 15819 15820
spec 5966 15745 5967
spec 15821 5 15822
subst 15762 15764 15399 15817 15823
refl 15759
law 15825
subst 15761 15754 15399 15824 15826
+ 1 15756
= 15757 15828
refl 15755
law 15830
subst 15829 70 6310 15502 15831
subst 15758 15759 15405 15827 15832
spec 5966 1 5967
spec 13491 15746 15834
subst 15753 15755 15405 15833 15835
subst 15753 15405 15386 15422 15836
= 15379 318
= 15378 1
+ 15746 1
+ 15750 5
= 15841 1
+ 15745 13
+ 15749 8
+ 5 15818
= 15844 15845
* 17 3119
+ 15847 8
+ 15847 1
+ 5 15849
= 15848 15850
all 15851
spec 34 15745 3078
spec 15852 1 15853
spec 15846 5 15854
+ 15745 8
+ 15749 18
= 15857 15818
refl 15856
law 15859
subst 15858 8 13 13680 15860
+ 15750 1
+ 15749 25
= 15862 15863
+ 15847 5
+ 15865 1
= 15866 15848
all 15867
spec 23 15745 3078
spec 15868 5 15869
spec 15864 1 15870
subst 15842 15856 15843 15861 15871
subst 15842 15843 15747 15855 15872
= 15378 13
= 15377 1
* 5 15393
* 17 15396
= 15877 1
+ 5 15745
spec 5975 15745 5976
* 5 6310
+ 13476 15881
* 17 1611
+ 5943 15883
= 15884 1
+ 5 15881
+ 17 15883
= 15887 25
= 15883 1
* 64 17
spec 14392 17 14393
* 59 17
* 69 112
= 15893 1100
refl 15892
law 15895
subst 15894 59 64 15472 15896
= 1 15893
spec 84 17 15482
subst 15898 15892 15881 15899 15896
subst 15889 15892 15890 15897 15900
subst 15889 15890 15745 15891 15901
refl 15886
law 15903
subst 15888 15881 15745 15902 15904
+ 1 15883
= 15884 15906
refl 15882
law 15908
subst 15907 13476 5 8114 15909
subst 15885 15886 15879 15905 15910
spec 13507 6310 13508
subst 15878 15882 15879 15911 15912
subst 15878 15879 15746 15880 15913
= 15377 70
refl 463
law 15916
subst 15915 462 15393 15621 15917
subst 15875 15876 15746 15914 15918
refl 464
law 15920
subst 15874 463 15746 15919 15921
subst 15839 15840 15747 15873 15922
refl 465
law 15924
subst 15838 464 15747 15923 15925
subst 15744 15748 15386 15837 15926
refl 466
law 15928
subst 15743 465 15386 15927 15929
subst 15381 15725 15662 15742 15930
subst 15381 15662 15387 15724 15931
subst 15381 15387 468 15661 15932
gen 15933
gen 15934
gen 15935
mp 472 15375 15936
intro 15937
* 10230 5
* 10849 1
s 15940
= 15939 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
= 58 259
imp 15949 89
all 15950
spec 11620 193 3078
spec 300 1 3078
mp 300 15952 15953
imp 692 186
imp 5899 15955
spec 15049 17 15050
spec 15956 112 15957
+ 193 5
= 15959 17
spec 481 5 3078
+ 6 17
= 15962 1
+ 51 13
+ 168 5
= 1 15965
= 15965 1
+ 5935 5
= 15968 1
+ 51 18
= 15970 296
refl 14908
law 15972
subst 15971 8 13 13680 15973
+ 5935 1
+ 51 25
= 15975 15976
spec 15431 5 15432
spec 15977 1 15978
subst 15969 14908 15964 15974 15979
= 15965 13
refl 7
law 15982
subst 15981 6 5933 5997 15983
subst 15967 15429 15964 15980 15984
subst 15966 7 15964 15985 15983
+ 296 5
spec 15431 1 15432
spec 15430 5 15988
= 15962 42
= 6 1
+ 1 51
spec 15 1 3078
spec 14 51 15993
= 1 5974
= 5974 1
s 4748
= 5982 193
add0 1
law 15999
refl 15997
law 16001
subst 15998 4748 1 16000 16002
addS 1 0
law 16004
subst 15996 15997 193 16003 16005
refl 15992
law 16007
subst 15995 15992 193 16006 16008
subst 15991 15992 296 15994 16009
refl 15959
law 16011
subst 15990 193 296 16010 16012
subst 15963 15987 15964 15989 16013
subst 15963 15964 7 15986 16014
subst 15963 7 17 3078 16015
mp 15960 15961 16016
intro 16017
mp 483 15958 16018
mp 897 16019 3078
mp 1492 15954 16020
* 11762 5
s 15298
= 16022 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
* 10230 1
* 10229 10229
* 10229 16032
s 16033
= 16031 16034
imp 16035 89
all 16036
= 296 10229
imp 16038 89
all 16039
imp 16040 89
spec 411 440 3078
= 296 625
imp 16043 89
all 16044
imp 16045 89
imp 309 16046
imp 6448 16047
spec 316 168 3078
spec 16048 259 16049
mp 6444 16050 13038
mp 2023 16051 3078
mp 16041 16042 16052
* 620 747
s 16054
* 16055 5
s 15283
= 16056 16057
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
* 618 17
* 618 11761
* 16065 16066
+ 16067 5
* 11762 16068
= 16069 16023
imp 16070 89
all 16071
imp 16072 89
* 363 10229
* 4290 16074
+ 16075 1
spec 16062 16076 3078
* 10230 16076
* 10849 16075
s 16079
= 16078 16080
spec 16071 16075 3078
= 16069 1
* 10230 16075
+ 16084 16031
* 11762 16067
+ 16086 16022
= 16087 1
+ 16084 16034
* 11761 11761
* 11761 16090
s 16091
+ 16086 16092
= 16093 1
* 573 16075
s 16095
+ 16084 16096
* 10787 16067
s 16098
+ 16086 16099
= 16100 1
+ 10230 573
* 16102 16075
s 16103
+ 11762 10787
* 16105 16067
s 16106
* 1 16067
s 16108
= 16107 16109
= 1 10878
= 10878 1
+ 363 168
* 16113 572
s 16114
+ 618 363
* 16116 579
s 16117
= 16118 1
+ 10229 573
s 16120
= 1 16105
+ 11762 1
+ 11761 1
s 16124
= 16123 16125
spec 11 10229 3078
spec 16126 573 16127
refl 16102
law 16129
subst 16122 16102 16121 16128 16130
= 16118 193
* 16116 1
+ 628 368
= 16133 16134
+ 620 5
* 16136 1
+ 12336 59
= 16137 16138
all 16139
spec 80 363 3078
spec 16140 168 16141
spec 16135 572 16142
refl 16115
law 16144
subst 16132 16114 16120 16143 16145
subst 16119 16121 16102 16131 16146
s 8195
= 10878 16148
+ 363 17
s 16150
= 1 16116
addS 363 17
law 16153
refl 16113
law 16155
subst 16152 16113 16151 16154 16156
= 620 193
+ 618 112
= 1 16159
refl 16150
law 16161
subst 16160 16150 127 3078 16162
refl 618
law 16164
subst 16158 127 16150 16163 16165
subst 13649 16151 16113 16157 16166
refl 10849
law 16168
subst 16149 618 16113 16167 16169
subst 16112 16115 16102 16147 16170
subst 16111 10849 16102 16171 16169
refl 16104
law 16173
subst 16110 16102 10849 16172 16174
+ 16084 16095
s 16176
+ 16086 16098
s 16178
= 16179 193
= 1 16106
* 16105 1
* 11762 1
* 10787 1
+ 16183 16184
= 16182 16185
+ 16055 5
* 16187 1
* 16055 1
+ 16189 59
= 16188 16190
all 16191
spec 80 10230 3078
spec 16192 573 16193
spec 16186 16075 16194
refl 16103
law 16196
subst 16181 16103 16176 16195 16197
refl 16177
law 16199
subst 16180 16176 16103 16198 16200
addS 16084 16095
law 16202
subst 16101 16177 16104 16201 16203
subst 16101 16104 16080 16175 16204
+ 16086 193
= 16093 16206
= 1 16098
= 16098 1
* 168 4290
* 572 16074
* 16210 16211
* 579 16066
* 1 16213
= 16214 16091
* 363 16065
= 1 16216
= 16216 1
* 363 6510
* 363 17
* 618 16220
= 16221 628
refl 16219
law 16223
subst 16222 6510 572 3078 16224
+ 15749 1611
+ 5820 16226
+ 5 16227
= 1 16221
= 16221 1
+ 5 5820
* 8367 16231
* 8417 14095
= 16233 1
+ 16231 16226
+ 14095 1
+ 17 5833
= 16236 16237
spec 13384 5820 13385
spec 16238 16226 16239
* 51 16231
* 112 16231
+ 16241 16242
* 51 14095
* 127 14095
+ 16244 16245
= 16246 1
+ 16231 16242
+ 14095 16245
= 16249 16236
= 16245 1
+ 1611 15749
+ 1 9992
= 15416 16253
spec 15 1611 3078
spec 16254 15749 16255
* 112 5820
+ 148 16257
* 127 5832
+ 146 16259
= 16260 1
+ 1611 16257
+ 9992 16259
= 16263 15416
= 16259 1
* 5 413
* 17 1459
= 16267 70
refl 16266
law 16269
subst 16268 413 5832 14478 16270
* 1611 17
* 9992 1
* 17 5963
= 16273 16274
spec 15480 112 15481
spec 16275 17 16276
* 148 17
* 146 112
= 16279 1100
refl 16278
law 16281
subst 16280 148 1611 14806 16282
= 1 16279
* 146 1
* 127 70
= 16285 16286
spec 8318 5 8319
spec 16287 17 16288
subst 16284 16278 16257 16289 16282
subst 16265 16278 16272 16283 16290
subst 16265 16272 16266 16277 16291
subst 16265 16266 15749 16271 16292
refl 16262
law 16294
subst 16264 16257 15749 16293 16295
+ 1 16259
= 16260 16297
refl 16258
law 16299
subst 16298 148 1611 14806 16300
subst 16261 16262 16252 16296 16301
* 127 25
+ 146 5963
= 16303 16304
* 259 8
+ 5609 3418
= 16306 16307
all 16308
spec 74 112 3078
spec 16309 5 16310
spec 16305 5820 16311
subst 16251 16258 16252 16302 16312
subst 16251 16252 16226 16256 16313
refl 16248
law 16315
subst 16250 16242 16226 16314 16316
+ 1 16245
= 16246 16318
= 16244 1
* 51 5820
+ 225 16321
+ 9071 14852
= 16323 1
+ 5 16321
+ 17 14852
= 16326 25
spec 56 5820 3078
refl 16325
law 16329
subst 16327 16321 5820 16328 16330
+ 1 14852
= 16323 16332
refl 16322
law 16334
subst 16333 225 5 14866 16335
subst 16324 16325 16231 16331 16336
spec 14873 5820 14879
subst 16320 16322 16231 16337 16338
refl 16243
law 16340
subst 16319 16241 16231 16339 16341
subst 16247 16248 16235 16317 16342
spec 14973 16231 14974
subst 16234 16243 16235 16343 16344
subst 16234 16235 16228 16240 16345
* 8367 6510
* 8417 16220
= 16348 14971
= 16220 1
* 5935 5
* 8367 17
= 16352 1
+ 225 69
+ 9071 413
= 16355 1
+ 5 69
+ 17 413
= 16358 25
refl 16357
law 16360
subst 16359 69 5820 5826 16361
= 16355 5952
refl 16354
law 16364
subst 16363 225 5 14866 16365
subst 16356 16357 16231 16362 16366
= 14953 14956
spec 13642 17 13643
spec 16368 5 16369
subst 16353 16354 16231 16367 16370
= 16220 6310
refl 6510
law 16373
subst 16372 168 5935 8407 16374
subst 16350 16351 16231 16371 16375
refl 16347
law 16377
subst 16349 6510 16231 16376 16378
* 1 16220
= 16221 16380
subst 16381 363 8367 14452 16224
subst 16230 16347 16232 16379 16382
subst 16230 16232 16228 16346 16383
subst 16229 16219 16228 16384 16224
+ 5 1611
* 5935 16386
+ 17 9992
* 8367 16388
= 16389 1
+ 5820 15749
+ 16386 16391
+ 5832 15847
+ 16388 16393
= 16394 1
+ 1611 16391
+ 5 16396
+ 9992 16393
+ 17 16398
= 16399 25
= 16398 1
+ 5820 16252
+ 9992 15847
+ 5832 16403
= 16404 5833
refl 16402
law 16406
subst 16405 16252 16226 16256 16407
+ 9992 5833
+ 5832 15416
= 16409 16410
+ 854 8
+ 854 1
+ 5 16413
= 16412 16414
all 16415
spec 34 1611 3078
spec 16416 5820 16417
spec 16411 15749 16418
subst 16401 16402 16227 16408 16419
refl 16397
law 16421
subst 16400 16396 16227 16420 16422
+ 16388 1
+ 17 15416
= 16424 16425
spec 13384 1611 13385
spec 16426 16391 16427
subst 16395 16397 16228 16423 16428
* 51 16386
* 17 16386
+ 16430 16431
* 51 16388
* 112 16388
+ 16433 16434
= 16435 1
+ 16386 16431
+ 16388 16434
= 16438 16424
= 16434 1
+ 69 15883
* 112 9992
+ 413 16442
= 16443 1
+ 5820 15883
+ 5832 16442
= 16446 5833
= 16442 1
* 5820 112
spec 15516 112 15517
* 413 127
= 16451 7541
refl 15893
law 16453
subst 16452 69 5820 5826 16454
= 1 16451
spec 15791 112 15792
subst 16456 15893 15883 16457 16454
subst 16448 15893 16449 16455 16458
subst 16448 16449 15749 16450 16459
refl 16445
law 16461
subst 16447 15883 15749 16460 16462
+ 1 16442
= 16443 16464
refl 16441
law 16466
subst 16465 69 5820 5826 16467
subst 16444 16445 16391 16463 16468
* 112 25
+ 413 318
= 16470 16471
spec 5966 5 5967
spec 16472 1611 16473
subst 16440 16441 16391 16469 16474
refl 16437
law 16476
subst 16439 16431 16391 16475 16477
+ 1 16434
= 16435 16479
= 16433 1
+ 225 15553
* 51 9992
+ 9071 16483
= 16484 1
+ 5 15553
+ 17 16483
= 16487 25
spec 56 1611 3078
refl 16486
law 16490
subst 16488 15553 1611 16489 16491
+ 1 16483
= 16484 16493
refl 16482
law 16495
subst 16494 225 5 14866 16496
subst 16485 16486 16386 16492 16497
spec 14873 1611 14879
subst 16481 16482 16386 16498 16499
refl 16432
law 16501
subst 16480 16430 16386 16500 16502
subst 16436 16437 16392 16478 16503
spec 16368 16386 16369
subst 16390 16432 16392 16504 16505
subst 16390 16392 16228 16429 16506
* 5935 4290
* 8367 16065
= 16509 14953
= 16065 1
* 8367 5
* 8417 17
= 16513 1
+ 225 148
+ 9071 146
= 16516 1
+ 5 148
+ 17 146
= 16519 25
refl 16518
law 16521
subst 16520 148 1611 14806 16522
+ 1 146
= 16516 16524
refl 16515
law 16526
subst 16525 225 5 14866 16527
subst 16517 16518 16386 16523 16528
spec 14973 5 14974
subst 16514 16515 16386 16529 16530
= 16065 6310
refl 4290
law 16533
subst 16532 363 8367 14452 16534
subst 16511 16512 16386 16531 16535
refl 16508
law 16537
subst 16510 4290 16386 16536 16538
* 1 16065
= 16216 16540
refl 16210
law 16542
subst 16541 168 5935 8407 16543
subst 16218 16508 16387 16539 16544
subst 16218 16387 16228 16507 16545
subst 16218 16228 16219 16385 16546
subst 16218 16219 10229 16225 16547
subst 16217 16210 10229 16548 16543
* 11761 1
= 16550 16091
= 1 16213
= 16213 1
* 572 363
* 16554 10229
* 579 618
* 16556 11761
* 1 11761
= 16557 16558
* 579 1
= 16560 8195
spec 66 572 3078
spec 16561 363 16562
refl 16555
law 16564
subst 16559 16554 10229 16563 16565
= 1 16557
* 16556 1
* 579 628
= 16568 16569
* 3807 1
* 747 59
= 16571 16572
all 16573
spec 86 572 3078
spec 16574 363 16575
spec 16570 10229 16576
subst 16567 16555 16211 16577 16565
subst 16553 16555 16032 16566 16578
refl 16211
law 16580
subst 16552 16211 16032 16579 16581
refl 16033
law 16583
subst 16551 16032 16211 16582 16584
subst 16215 10229 16210 16549 16585
* 16065 1
* 10787 16587
* 16216 16560
= 16588 16589
* 10833 59
* 747 1
* 625 16592
= 16591 16593
all 16594
* 8985 59
* 1073 70
= 16596 16597
all 16598
all 16599
spec 419 168 3078
spec 16600 572 16601
spec 16595 4290 16602
spec 16590 16074 16603
subst 16209 16212 16033 16586 16604
refl 16095
law 16606
subst 16208 16095 16033 16605 16607
refl 16089
law 16609
subst 16207 16033 16095 16608 16610
subst 16094 16097 16080 16205 16611
+ 16086 1
= 16087 16613
refl 16085
law 16615
subst 16614 16031 16034 3078 16616
subst 16088 16089 16080 16612 16617
+ 16067 1
* 11762 16619
+ 16086 16183
= 16620 16621
* 16055 8
+ 16056 16189
= 16623 16624
all 16625
spec 74 10230 3078
spec 16626 16075 16627
spec 16622 1 16628
subst 16083 16085 16080 16618 16629
mp 16081 16082 16630
intro 16631
mp 16073 16077 16632
intro 16633
mp 16064 3078 16634
intro 16635
gen 16636
mp 16037 16053 16637
intro 16638
dne 16639
mp 16030 3078 16640
intro 16641
gen 16642
mp 15951 16021 16643
intro 16644
dne 16645
mp 15948 3078 16646
intro 16647
gen 16648
mp 218 3078 16649
intro 16650
dne 16651
intro 16652
intro 16653
intro 16654
intro 16655
gen 16656
gen 16657
gen 16658
gen 16659
mp 461 15938 16660
intro 16661
* 1459 69
= 16663 1
* 112 83
* 112 69
* 127 16666
= 16667 1
* 112 14391
* 146 148
= 1 16670
spec 16287 70 16288
refl 415
law 16673
subst 16671 415 16669 16672 16674
= 16667 5963
= 16666 1
* 17 148
= 1 16678
= 16678 1
= 16678 70
refl 14391
law 16682
subst 16681 70 6310 15502 16683
subst 16680 15881 15745 15902 16684
subst 16679 14391 15745 16685 16683
* 17 64
= 16257 1
* 1 69
= 16266 59
refl 16689
law 16691
subst 16690 69 5820 5826 16692
* 6310 5
spec 15496 5 15497
* 70 5
= 16278 6310
refl 16696
law 16698
subst 16697 70 6310 15502 16699
= 1 16278
spec 15479 5 15507
subst 16701 16696 16687 16702 16699
subst 16688 16696 16694 16700 16703
subst 16688 16694 16689 16695 16704
subst 16688 16689 15745 16693 16705
= 16666 318
refl 83
law 16708
subst 16707 59 64 15472 16709
subst 16677 16687 15745 16706 16710
subst 16677 15745 14391 16686 16711
refl 16665
law 16713
subst 16676 83 14391 16712 16714
subst 16668 16669 415 16675 16715
spec 14786 59 14787
subst 16664 16665 415 16716 16717
gen 16718
gen 16719
gen 16720
gen 16721
mp 420 16662 16722
intro 16723
* 17 15382
s 16725
= 6513 16726
imp 16727 89
all 16728
imp 16729 89
s 59
* 6 16731
= 16732 406
spec 16728 16731 3078
s 64
* 193 16735
* 1 1
* 1 16737
s 16738
= 16736 16739
* 6 5
s 16741
* 10469 16742
= 16743 1
+ 16737 16738
+ 16737 16745
+ 16737 16746
+ 1 16747
+ 1 16748
+ 1 16749
+ 51 16750
+ 51 16751
* 193 193
* 193 16753
s 16754
* 6 6
* 6 16756
s 16757
= 1 16758
= 16758 1
+ 16751 51
+ 404 405
+ 404 16762
+ 404 16763
+ 5 16764
+ 5 16765
+ 5 16766
+ 51 16767
+ 16768 51
= 16769 1
+ 16750 51
+ 51 16771
+ 16767 51
+ 51 16773
= 16774 296
= 16773 1
+ 51 16749
+ 1 16777
spec 14909 16749 14911
+ 16749 51
+ 1 16780
+ 16766 51
+ 5 16782
= 16783 8
= 16782 1
+ 51 16748
+ 1 16786
spec 14909 16748 14911
+ 16748 51
+ 1 16789
+ 16765 51
+ 5 16791
= 16792 8
= 16791 1
+ 51 16747
+ 1 16795
spec 14909 16747 14911
+ 16747 51
+ 1 16798
+ 16764 51
+ 5 16800
= 16801 8
= 16800 1
+ 51 16746
+ 16737 16804
+ 404 296
+ 404 1
+ 51 16807
= 16806 16808
+ 15382 8
+ 15382 1
+ 5 16811
= 16810 16812
all 16813
spec 34 16737 3078
spec 16814 51 16815
spec 16809 16746 16816
+ 16746 51
+ 16737 16818
+ 16763 51
+ 404 16820
= 16821 16807
= 16820 1
+ 51 16745
+ 16737 16824
spec 16809 16745 16816
+ 16745 51
+ 16737 16827
+ 16762 51
+ 404 16829
= 16830 16807
= 16829 1
+ 51 16738
+ 16737 16833
spec 16809 16738 16816
+ 16738 51
+ 16737 16836
+ 405 51
+ 404 16838
= 16839 16807
+ 405 1
+ 1 405
= 16841 16842
spec 15 16738 3078
spec 16843 51 16844
refl 16837
law 16846
subst 16840 16836 16833 16845 16847
+ 16762 1
+ 404 16841
= 16849 16850
+ 15382 5
+ 16852 1
= 16853 16810
all 16854
spec 23 16737 3078
spec 16855 16738 16856
spec 16851 51 16857
subst 16832 16837 16834 16848 16858
subst 16832 16834 16824 16835 16859
refl 16828
law 16861
subst 16831 16827 16824 16860 16862
+ 16763 1
+ 404 16849
= 16864 16865
spec 16855 16745 16856
spec 16866 51 16867
subst 16823 16828 16825 16863 16868
subst 16823 16825 16804 16826 16869
refl 16819
law 16871
subst 16822 16818 16804 16870 16872
+ 16764 1
+ 404 16864
= 16874 16875
spec 16855 16746 16856
spec 16876 51 16877
subst 16803 16819 16805 16873 16878
subst 16803 16805 16795 16817 16879
refl 16799
law 16881
subst 16802 16798 16795 16880 16882
+ 16765 1
+ 5 16874
= 16884 16885
spec 22 16747 13426
spec 16886 51 16887
subst 16794 16799 16796 16883 16888
subst 16794 16796 16786 16797 16889
refl 16790
law 16891
subst 16793 16789 16786 16890 16892
+ 16766 1
+ 5 16884
= 16894 16895
spec 22 16748 13426
spec 16896 51 16897
subst 16785 16790 16787 16893 16898
subst 16785 16787 16777 16788 16899
refl 16781
law 16901
subst 16784 16780 16777 16900 16902
+ 16767 1
+ 5 16894
= 16904 16905
spec 22 16749 13426
spec 16906 51 16907
subst 16776 16781 16778 16903 16908
subst 16776 16778 16751 16779 16909
refl 16772
law 16911
subst 16775 16771 16751 16910 16912
+ 16768 1
+ 51 16904
= 16914 16915
spec 15431 16750 15432
spec 16916 51 16917
subst 16770 16772 16752 16913 16918
s 16751
= 1 16769
+ 16751 0
s 16922
+ 16768 0
s 16924
= 16925 193
add0 16751
law 16927
refl 16923
law 16929
subst 16926 16922 16751 16928 16930
addS 16751 0
law 16932
subst 16770 16923 16920 16931 16933
refl 16761
law 16935
subst 16921 16761 16920 16934 16936
= 16758 193
= 16757 1
+ 1 16737
+ 1 16940
+ 51 16941
* 296 16942
+ 5 404
+ 5 16944
+ 51 16945
* 5933 16946
= 16947 1
+ 1 16746
+ 16942 16949
+ 5 16763
+ 16946 16951
= 16952 1
+ 16941 16949
+ 51 16954
+ 16945 16951
+ 51 16956
= 16957 296
= 16956 1
+ 16940 16949
+ 1 16960
+ 16944 16951
+ 5 16962
= 16963 8
= 16962 1
+ 16737 16949
+ 1 16966
+ 404 16951
+ 5 16968
= 16969 8
+ 404 8
+ 5 16807
= 16971 16972
spec 16814 1 16815
spec 16973 16746 16974
refl 16967
law 16976
subst 16970 16966 16748 16975 16977
+ 16944 1
= 16979 16972
spec 22 16737 13426
spec 16980 16949 16981
subst 16965 16967 16749 16978 16982
refl 16961
law 16984
subst 16964 16960 16749 16983 16985
+ 16945 1
+ 5 16979
= 16987 16988
spec 22 16940 13426
spec 16989 16949 16990
subst 16959 16961 16750 16986 16991
refl 16955
law 16993
subst 16958 16954 16750 16992 16994
+ 16946 1
+ 51 16987
= 16996 16997
spec 15431 16941 15432
spec 16998 16949 16999
subst 16953 16955 16751 16995 17000
* 51 16942
* 1 16942
+ 17002 17003
* 51 16946
* 5 16946
+ 17005 17006
= 17007 1
+ 16942 17003
+ 16946 17006
= 17010 16996
= 17006 1
* 1 16941
+ 52 17013
* 5 16945
+ 13476 17015
= 17016 1
+ 1 17013
+ 5 17015
= 17019 8
= 17015 1
* 1 16940
+ 16737 17022
* 5 16944
+ 404 17024
= 17025 16807
* 5 8
+ 404 59
= 17027 17028
spec 73 1 13528
spec 17029 16737 17030
refl 17023
law 17032
subst 17026 17022 16745 17031 17033
spec 17029 16940 17030
subst 17021 17023 16746 17034 17035
refl 17018
law 17037
subst 17020 17013 16746 17036 17038
+ 1 17015
= 17016 17040
refl 17014
law 17042
subst 17041 52 1 13536 17043
subst 17017 17018 16949 17039 17044
spec 13543 16941 13544
subst 17012 17014 16949 17045 17046
refl 17009
law 17048
subst 17011 17003 16949 17047 17049
+ 1 17006
= 17007 17051
= 17005 1
* 51 16941
+ 15550 17054
* 51 16945
+ 15550 17056
= 17057 1
+ 51 17054
+ 51 17056
= 17060 296
= 17056 1
* 51 16940
+ 55 17063
* 51 16944
+ 225 17065
= 17066 1
+ 1 17063
+ 5 17065
= 17069 8
= 17065 1
* 51 16737
+ 55 17072
* 51 404
+ 225 17074
= 17075 1
+ 1 17072
+ 5 17074
= 17078 8
spec 56 16737 3078
refl 17077
law 17081
subst 17079 17072 16737 17080 17082
+ 1 17074
= 17075 17084
refl 17073
law 17086
subst 17085 55 1 3118 17087
subst 17076 17077 16940 17083 17088
spec 14877 1 14878
spec 14876 16737 17090
subst 17071 17073 16940 17089 17091
refl 17068
law 17093
subst 17070 17063 16940 17092 17094
+ 1 17065
= 17066 17096
refl 17064
law 17098
subst 17097 55 1 3118 17099
subst 17067 17068 16941 17095 17100
spec 14876 16940 17090
subst 17062 17064 16941 17101 17102
refl 17059
law 17104
subst 17061 17054 16941 17103 17105
+ 1 17056
= 17057 17107
refl 17055
law 17109
subst 17108 15550 51 15565 17110
subst 17058 17059 16942 17106 17111
spec 15572 16941 15573
subst 17053 17055 16942 17112 17113
refl 17004
law 17115
subst 17052 17002 16942 17114 17116
subst 17008 17009 16950 17050 17117
spec 13642 1 13643
spec 13641 16942 17119
subst 16948 17004 16950 17118 17120
subst 16948 16950 16751 17001 17121
* 296 16753
* 5933 16756
= 17124 13639
= 16756 1
* 296 296
* 5933 5933
= 17128 1
+ 296 16940
spec 15430 16940 15988
* 1 296
+ 15570 17132
* 51 5933
* 5 5933
+ 17134 17135
= 17136 1
+ 296 17132
+ 5933 17135
= 17139 15429
= 17135 1
+ 52 16737
+ 13476 404
+ 1 404
= 17143 17144
refl 17142
law 17146
subst 17145 52 1 13536 17147
spec 13543 1 13544
subst 17141 17142 16940 17148 17149
refl 17138
law 17151
subst 17140 17132 16940 17150 17152
+ 1 17135
= 17136 17154
= 17134 1
+ 15550 225
= 17157 1
+ 51 55
+ 51 225
= 17160 296
refl 17159
law 17162
subst 17161 55 1 3118 17163
+ 1 225
= 17157 17165
refl 15571
law 17167
subst 17166 15550 51 15565 17168
subst 17158 17159 296 17164 17169
spec 15572 1 15573
subst 17156 15571 296 17170 17171
refl 17133
law 17173
subst 17155 15570 296 17172 17174
subst 17137 17138 17130 17153 17175
spec 13641 296 17119
subst 17129 17133 17130 17176 17177
subst 17129 17130 16942 17131 17178
* 296 193
* 5933 6
= 17181 13639
refl 17180
law 17183
subst 17182 193 296 16010 17184
* 1 6
= 16756 17186
refl 16753
law 17188
subst 17187 193 296 16010 17189
subst 17126 17180 17127 17185 17190
subst 17126 17127 16942 17179 17191
refl 17123
law 17193
subst 17125 16753 16942 17192 17194
* 1 16756
= 16757 17196
refl 16754
law 17198
subst 17197 193 296 16010 17199
subst 16939 17123 16943 17195 17200
subst 16939 16943 16751 17122 17201
refl 16755
law 17203
subst 16938 16754 16751 17202 17204
subst 16760 16920 16761 16937 17205
subst 16760 16761 16752 16919 17206
subst 16759 16755 16752 17207 17204
+ 51 296
+ 51 16940
* 17209 17210
+ 51 5933
+ 51 16944
* 17212 17213
= 17214 1
+ 1 16949
+ 51 17216
+ 17210 17217
+ 5 16951
+ 51 17219
+ 17213 17220
= 17221 1
+ 16940 17217
+ 51 17223
+ 16944 17220
+ 51 17225
= 17226 296
= 17225 1
+ 16737 17217
+ 1 17229
+ 404 17220
+ 5 17231
= 17232 8
= 17231 1
+ 16737 17216
+ 51 17235
+ 404 17219
+ 51 17237
= 17238 296
= 17237 1
spec 16973 16949 16974
subst 17240 16967 16749 16978 17241
refl 17236
law 17243
subst 17239 17235 16749 17242 17244
spec 16809 17216 16816
subst 17234 17236 16777 17245 17246
refl 17230
law 17248
subst 17233 17229 16777 17247 17249
spec 16980 17217 16981
subst 17228 17230 16778 17250 17251
subst 17228 16778 16751 16779 17252
refl 17224
law 17254
subst 17227 17223 16751 17253 17255
+ 17213 1
+ 51 16979
= 17257 17258
spec 15431 16940 15432
spec 17259 17217 17260
subst 17222 17224 16752 17256 17261
* 51 17210
* 296 17210
+ 17263 17264
* 51 17213
* 5933 17213
+ 17266 17267
= 17268 1
+ 17210 17264
+ 17213 17267
= 17271 17257
= 17267 1
+ 1 16745
+ 17210 17274
+ 5 16762
+ 17213 17276
= 17277 1
+ 16940 17274
+ 51 17279
+ 16944 17276
+ 51 17281
= 17282 296
= 17281 1
+ 16737 17274
+ 1 17285
+ 404 17276
+ 5 17287
= 17288 8
spec 16973 16745 16974
refl 17286
law 17291
subst 17289 17285 16949 17290 17292
spec 16980 17274 16981
subst 17284 17286 17216 17293 17294
refl 17280
law 17296
subst 17283 17279 17216 17295 17297
spec 17259 17274 17260
subst 17278 17280 17217 17298 17299
* 1 17210
+ 17263 17301
* 5 17213
+ 17266 17303
= 17304 1
+ 17210 17301
+ 17213 17303
= 17307 17257
= 17303 1
+ 52 17022
+ 13476 17024
= 17311 1
+ 1 17022
+ 5 17024
= 17314 8
refl 17313
law 17316
subst 17315 17022 16745 17031 17317
+ 1 17024
= 17311 17319
refl 17310
law 17321
subst 17320 52 1 13536 17322
subst 17312 17313 17274 17318 17323
spec 13543 16940 13544
subst 17309 17310 17274 17324 17325
refl 17306
law 17327
subst 17308 17301 17274 17326 17328
+ 1 17303
= 17304 17330
= 17266 1
+ 15550 17063
+ 15550 17065
= 17334 1
+ 51 17063
+ 51 17065
= 17337 296
refl 17336
law 17339
subst 17338 17063 16940 17092 17340
= 17334 17096
refl 17333
law 17343
subst 17342 15550 51 15565 17344
subst 17335 17336 17210 17341 17345
spec 15572 16940 15573
subst 17332 17333 17210 17346 17347
refl 17302
law 17349
subst 17331 17263 17210 17348 17350
subst 17305 17306 17275 17329 17351
spec 13641 17210 17119
subst 17273 17302 17275 17352 17353
subst 17273 17275 17217 17300 17354
refl 17270
law 17356
subst 17272 17264 17217 17355 17357
+ 1 17267
= 17268 17359
refl 17265
law 17361
subst 17360 17263 17210 17348 17362
subst 17269 17270 17218 17358 17363
* 17212 1
+ 55 13639
= 17365 17366
spec 13642 296 13643
spec 17367 17210 17368
subst 17215 17265 17218 17364 17369
subst 17215 17218 16752 17262 17370
* 193 1
s 17372
* 17209 17373
* 17212 16742
= 17375 17365
= 16742 1
+ 16940 51
+ 16944 51
= 17379 1
+ 51 16737
+ 1 17381
spec 14909 16737 14911
+ 16737 51
+ 1 17384
+ 404 51
+ 5 17386
= 17387 8
= 16807 17144
spec 15 16737 3078
spec 17389 51 17390
refl 17385
law 17392
subst 17388 17384 17381 17391 17393
spec 16980 51 16981
subst 17380 17385 17382 17394 17395
subst 17380 17382 17210 17383 17396
s 16940
= 1 17379
+ 16940 0
s 17400
+ 16944 0
s 17402
= 17403 193
add0 16940
law 17405
refl 17401
law 17407
subst 17404 17400 16940 17406 17408
addS 16940 0
law 17410
subst 17380 17401 17398 17409 17411
refl 17378
law 17413
subst 17399 17378 17398 17412 17414
= 16742 193
= 16741 1
* 296 1
* 5933 5
= 17419 1
+ 55 16737
+ 225 404
= 17422 17144
refl 17421
law 17424
subst 17423 55 1 3118 17425
spec 13641 1 17119
subst 17420 17421 16940 17426 17427
= 16741 64
refl 17372
law 17430
subst 17429 193 296 16010 17431
subst 17417 17418 16940 17428 17432
refl 17373
law 17434
subst 17416 17372 16940 17433 17435
subst 17377 17398 17378 17415 17436
subst 17377 17378 17210 17397 17437
refl 17374
law 17439
subst 17376 17373 17210 17438 17440
* 1 16742
= 16743 17442
s 193
= 10469 1
+ 296 51
+ 5933 51
= 17447 1
+ 51 15992
+ 51 5974
= 17450 296
refl 17449
law 17452
subst 17451 15992 296 15994 17453
spec 15430 51 15988
subst 17448 17449 17209 17454 17455
s 296
= 1 17447
+ 296 0
s 17459
+ 5933 0
s 17461
= 17462 193
add0 296
law 17464
refl 17460
law 17466
subst 17463 17459 296 17465 17467
addS 296 0
law 17469
subst 17448 17460 17457 17468 17470
refl 17446
law 17472
subst 17458 17446 17457 17471 17473
= 10469 193
refl 17444
law 17476
subst 17475 193 296 16010 17477
subst 17445 17457 17446 17474 17478
subst 17445 17446 17209 17456 17479
* 17444 17373
refl 17481
law 17482
subst 17443 17444 17209 17480 17483
subst 16744 17374 17211 17441 17484
subst 16744 17211 16752 17371 17485
subst 16744 16752 16755 17208 17486
subst 16740 193 5 6835 17487
mp 16733 16734 17488
intro 17489
mp 16730 3078 17490
intro 17491
gen 17492
mp 196 6821 17493
intro 17494
dne 17495
intro 17496
gen 17497
mp 412 16724 17498
intro 17499
spec 198 1 3078
mp 192 17501 6769
intro 17502
gen 17503
mp 403 17500 17504
intro 17505
imp 390 89
all 17507
= 12138 17
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 673 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
* 193 5
spec 380 17519 3078
spec 17518 17 17520
imp 681 89
all 17522
imp 17523 89
spec 17522 1 3078
imp 12145 681
* 441 1
+ 17527 5
= 17528 572
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 9957 17533
imp 17534 89
imp 17535 9966
all 17536
= 383 579
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 249 17542
imp 17543 89
= 579 251
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
imp 249 17549
imp 17550 89
imp 17544 17551
all 17552
all 17553
spec 394 112 3078
spec 17554 17 17555
spec 17537 5 17556
spec 17526 1 17557
mp 390 17558 3078
mp 258 17525 17559
intro 17560
mp 17524 3078 17561
intro 17562
gen 17563
mp 17508 17521 17564
intro 17565
dne 17566
gen 17567
gen 17568
gen 17569
mp 401 17506 17570
intro 17571
mp 389 3078 12284
intro 17573
dne 17574
mp 249 3078 17575
mp 387 3078 3078
intro 17577
intro 17578
mp 389 3078 17579
intro 17580
dne 17581
spec 524 1 3078
= 1 12297
subst 17584 383 127 3078 12305
subst 6489 383 251 12306 17585
mp 252 17583 17586
intro 17587
mp 526 3078 17588
intro 17589
gen 17590
mp 386 17582 17591
intro 17592
dne 17593
mp 255 17576 17594
intro 17595
intro 17596
gen 17597
gen 17598
gen 17599
gen 17600
mp 395 17572 17601
intro 17602
= 369 168
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 367 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 379 17613
all 17614
= 6840 0
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 6839 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
ind 379
+ 58 0
= 17627 0
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 300 17632
imp 17633 89
spec 17623 0 3078
mp 300 3078 15953
* 193 0
+ 17637 0
= 17638 0
spec 17629 0 3078
* 6 0
+ 17641 0
= 17642 1
mul0 193
law 17644
add0 17637
law 17646
subst 17643 17637 0 17645 17647
mp 17639 17640 17648
intro 17649
mp 17631 17636 17650
intro 17651
mp 17634 17635 17652
intro 17653
mp 17625 17626 17654
+ 628 5
= 17656 363
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 6855 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
mp 373 3078 3078
intro 17667
intro 17668
mp 375 3078 17669
intro 17670
dne 17671
+ 12336 5
= 17673 618
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 6870 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
= 6 363
imp 17684 89
= 10172 618
imp 17686 89
all 17687
imp 17688 89
+ 628 168
= 17690 363
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 17689 17695
imp 17696 89
spec 17681 6 3078
imp 5973 89
= 10177 5
imp 17700 89
all 17701
imp 17702 89
imp 17699 17703
imp 5746 17704
spec 210 6 3078
spec 17705 363 17706
mp 11492 17707 3078
mp 17685 17708 3078
mp 17689 3078 17709
+ 368 6
= 17711 168
spec 17692 1 3078
+ 625 168
= 17714 1
s 369
s 12327
= 17717 193
refl 17716
law 17719
subst 17718 369 17 3078 17720
addS 368 5
law 17722
subst 17715 17716 168 17721 17723
mp 17712 17713 17724
intro 17725
mp 17694 17710 17726
intro 17727
mp 17697 17698 17728
intro 17729
mp 17683 3078 17730
intro 17731
+ 628 0
= 17733 363
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 6448 17738
imp 17739 89
spec 17681 0 3078
spec 300 112 3078
mp 6448 3078 17742
* 363 193
+ 17744 0
= 17745 168
spec 17735 193 3078
+ 12750 0
= 17748 1
+ 368 363
= 12595 1
+ 64 1
+ 64 168
= 17752 17753
= 1 618
= 1 168
refl 6
law 17757
subst 17756 6 363 3078 17758
subst 17755 363 6 17759 5848
+ 58 6
refl 17761
law 17762
subst 17754 6 363 17760 17763
subst 17751 17711 168 17724 17764
mulS 363 1
law 17766
add0 17744
law 17768
subst 17749 17744 17750 17767 17769
subst 17749 17750 168 17765 17770
mp 17746 17747 17771
intro 17772
mp 17737 17743 17773
intro 17774
mp 17740 17741 17775
intro 17776
mp 17683 3078 17777
intro 17778
mp 17685 17732 17779
intro 17780
dne 17781
mp 17683 3078 17782
intro 17783
gen 17784
mp 372 17672 17785
intro 17786
dne 17787
intro 17788
mp 375 3078 12486
intro 17790
dne 17791
mp 367 17789 17792
mp 17666 3078 17793
intro 17794
gen 17795
mp 378 3078 17796
intro 17797
dne 17798
intro 17799
gen 17800
mp 17615 17655 17801
gen 17802
mp 381 17603 17803
intro 17804
= 8 363
imp 17806 89
all 17807
imp 17808 89
imp 17809 348
imp 309 17810
all 17811
imp 17812 352
imp 17813 89
imp 17814 89
imp 309 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 360 17820
all 17821
imp 1583 348
imp 309 17823
all 17824
imp 17825 200
imp 17826 89
imp 17827 89
imp 309 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
ind 360
= 59 168
imp 17835 89
all 17836
imp 17837 89
imp 1583 17838
imp 309 17839
all 17840
imp 102 89
imp 17841 17842
imp 17843 89
imp 17844 89
imp 300 17845
imp 17846 89
spec 17831 193 3078
spec 181 0 3078
spec 3864 0 6984
mp 309 17850 3078
mp 1583 17851 3078
mp 1610 17849 17852
intro 17853
dne 17854
intro 17855
intro 17856
gen 17857
mp 17841 3078 17858
mp 102 17859 12120
intro 17860
mp 17844 17636 17861
intro 17862
mp 17847 17848 17863
intro 17864
mp 17833 17834 17865
= 8 618
imp 17867 89
all 17868
imp 17869 89
imp 17870 348
imp 309 17871
all 17872
imp 17873 4324
imp 17874 89
imp 17875 89
imp 309 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
* 5 168
= 296 17882
imp 17883 89
all 17884
imp 17885 89
* 17 363
= 59 17887
imp 17888 89
all 17889
imp 17890 89
imp 17809 17891
imp 309 17892
all 17893
= 113 17882
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 17894 17899
imp 17900 89
imp 17901 89
imp 17886 17902
imp 17903 89
spec 17879 17186 3078
spec 315 6 7584
mp 309 17906 3078
spec 300 5 3078
mp 6789 17907 17908
mp 17886 3078 17909
imp 17756 89
= 70 112
imp 17912 89
all 17913
imp 17914 89
= 70 148
imp 17916 89
all 17917
imp 17918 89
imp 17915 17919
spec 329 1 3078
spec 328 5 17921
spec 17920 168 17922
imp 428 476
imp 309 17924
spec 17925 1 3078
mp 309 17926 3078
spec 331 17 15264
spec 209 168 15262
mp 17809 17929 3078
mp 17911 17930 3078
mp 367 17928 17931
mp 344 17927 17932
mp 348 17923 17933
mp 17891 3078 17934
intro 17935
= 64 17882
spec 17889 5 3078
= 6310 17887
subst 4392 1 168 3078 4394
* 1 363
= 368 17941
spec 66 168 3078
spec 17942 5 17943
subst 17939 168 1 17940 17944
mp 17937 17938 17945
intro 17946
mp 17891 3078 17947
intro 17948
mp 17911 17936 17949
intro 17950
dne 17951
intro 17952
intro 17953
gen 17954
mp 17894 3078 17955
= 8 17882
imp 17957 89
all 17958
imp 17959 89
spec 9595 1 9596
spec 5371 17186 17961
mp 121 17962 3078
spec 339 1 3078
spec 338 6 17964
mp 6789 17965 17908
mp 17960 17963 17966
mp 17898 17956 17967
intro 17968
mp 17901 17910 17969
intro 17970
mp 17904 17905 17971
intro 17972
intro 17973
mp 121 3078 3078
intro 17975
intro 17976
mp 353 3078 17977
intro 17978
dne 17979
mp 121 17974 17980
intro 17981
mp 351 3078 3078
intro 17983
intro 17984
mp 353 3078 17985
intro 17986
dne 17987
mp 351 17982 17988
intro 17989
mp 354 3078 3078
intro 17991
intro 17992
mp 356 3078 17993
intro 17994
dne 17995
mp 354 17990 17996
intro 17997
mp 356 3078 11453
intro 17999
dne 18000
mp 309 17998 18001
intro 18002
mp 357 18003 3078
mp 17881 3078 18004
intro 18005
gen 18006
mp 359 3078 18007
intro 18008
dne 18009
intro 18010
gen 18011
mp 17822 17866 18012
gen 18013
mp 362 17805 18014
intro 18015
+ 5943 1
= 18017 69
imp 18018 89
all 18019
imp 18020 89
= 25 5943
imp 18022 89
all 18023
imp 18024 89
= 113 5945
imp 18026 89
all 18027
imp 18028 89
+ 5945 1
= 18030 5
imp 18031 89
all 18032
imp 18033 89
imp 18034 121
imp 18029 18035
spec 5372 13476 5373
spec 18036 59 18037
= 5 13476
imp 1476 121
spec 110 5 3078
spec 18040 13476 18041
= 1 5943
refl 13476
law 18044
subst 18043 13476 5 8114 18045
mp 18039 18042 18046
mp 18025 18038 18047
= 18030 148
imp 18049 89
all 18050
imp 18051 89
imp 309 18052
imp 4247 18053
all 5606
= 5608 148
imp 18056 89
all 18057
imp 18058 89
imp 108 18059
imp 6488 18060
all 18061
all 18062
spec 157 5 3078
spec 18063 5 18064
spec 18055 51 18065
spec 18054 1 18066
mp 11484 18067 11486
mp 309 18068 3078
mp 18021 18048 18069
intro 18070
gen 18071
gen 18072
mp 340 18016 18073
intro 18074
+ 5978 1
= 18076 5974
imp 18077 89
all 18078
imp 18079 89
= 8441 18
imp 18081 89
all 18082
imp 18083 89
imp 18084 3187
all 18085
spec 166 5 3078
spec 18086 1 18087
spec 164 51 18088
= 169 5974
imp 18090 89
all 18091
imp 18092 89
= 18076 168
imp 18094 89
all 18095
imp 18096 89
+ 8393 1
= 18098 363
imp 18099 89
all 18100
imp 18101 89
= 18098 5
imp 18103 89
all 18104
imp 18105 89
imp 5746 18106
imp 18102 18107
+ 8429 1
= 18109 17
imp 18110 89
all 18111
imp 18112 89
= 18109 5
imp 18114 89
all 18115
imp 18116 89
imp 108 18117
imp 18113 18118
all 18119
spec 125 5974 3078
spec 18120 6 18121
spec 18108 15992 18122
= 5974 6
imp 5980 18106
spec 110 5974 3078
spec 18125 6 18126
subst 17756 6 5933 5997 17758
subst 5980 5933 6 18128 5977
mp 18124 18127 18129
mp 18097 18123 18130
= 7 5974
imp 18132 89
all 18133
imp 18134 89
imp 186 5746
imp 6497 18136
spec 9183 193 9184
spec 18137 15992 18138
mp 173 18139 3078
= 193 15992
imp 15991 186
spec 110 193 3078
spec 18142 15992 18143
subst 15995 15992 296 15994 16008
subst 15991 296 15992 18145 16010
mp 18141 18144 18146
mp 18135 18140 18147
mp 18093 18131 18148
mp 18080 18089 18149
intro 18150
gen 18151
gen 18152
mp 333 18075 18153
intro 18154
= 5963 413
imp 18156 89
all 18157
imp 18158 89
* 112 64
= 18160 69
spec 18157 64 3078
* 127 5820
= 18163 1
* 318 5
* 1469 17
= 18166 6310
refl 18165
law 18168
subst 18167 318 17 3078 18169
= 1 18166
spec 8314 5 8320
subst 18171 18165 18160 18172 18169
subst 18164 18165 69 18170 18173
mp 18161 18162 18174
intro 18175
mp 18159 3078 18176
intro 18177
gen 18178
mp 321 3078 18179
intro 18180
dne 18181
intro 18182
gen 18183
gen 18184
gen 18185
mp 330 18155 18186
intro 18187
+ 15550 1
= 18189 69
imp 18190 89
all 18191
imp 18192 89
= 296 15550
imp 18194 89
all 18195
imp 18196 89
= 18189 5
imp 18198 89
all 18199
imp 18200 89
imp 18201 309
imp 18197 18202
spec 3865 15550 3866
spec 18203 59 18204
= 51 15550
= 51 1
imp 18207 309
spec 110 51 3078
spec 18208 15550 18209
= 1 15550
refl 15550
law 18212
subst 18211 15550 51 15565 18213
mp 18206 18210 18214
mp 18197 18205 18215
= 18189 148
imp 18217 89
all 18218
imp 18219 89
imp 309 18220
imp 553 18221
= 13018 1469
imp 18223 89
all 18224
imp 18225 89
imp 108 18226
imp 424 18227
all 18228
spec 13033 5 13034
spec 18229 51 18230
spec 18222 1 18231
mp 305 18232 3078
mp 309 18233 3078
mp 18193 18216 18234
intro 18235
intro 18236
gen 18237
gen 18238
mp 317 18188 18239
intro 18240
gen 6795
mp 301 18241 18242
intro 18243
= 51 232
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 230 18249
imp 18250 89
= 51 251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 249 18256
imp 18257 89
s 959
+ 18259 1
= 18260 265
imp 18261 89
all 18262
imp 18263 89
+ 270 959
= 51 18265
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
imp 18264 18270
imp 18271 89
imp 18258 18272
imp 243 18273
all 18274
all 18275
imp 18251 89
imp 18276 18277
imp 18278 89
imp 18279 89
imp 18251 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
spec 292 51 3078
s 15550
= 224 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 51
= 51 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
* 168 51
s 18301
= 7 18302
imp 18303 89
all 18304
imp 18305 89
* 1 18302
+ 18307 5
= 51 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18306 18313
imp 18314 89
s 1611
+ 18316 1
* 263 51
s 18318
= 18317 18319
imp 18320 89
all 18321
imp 18322 89
* 1 18319
+ 18324 1611
= 51 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 18323 18330
imp 18331 89
imp 18315 18332
imp 243 18333
all 18334
all 18335
imp 18300 89
imp 18336 18337
imp 18338 89
imp 18339 89
imp 18300 18340
imp 18341 89
spec 18283 51 3078
+ 223 0
= 18344 18287
spec 18289 0 3078
= 18344 1
+ 51 51
= 1 18287
= 18287 1
= 1 18348
= 18348 1
+ 51 0
s 18353
= 18354 193
add0 51
law 18356
refl 18354
law 18358
subst 18355 18353 51 18357 18359
addS 51 0
law 18361
subst 18352 18354 223 18360 18362
refl 18348
law 18364
subst 18351 18348 223 18363 18365
= 18287 193
refl 18287
law 18368
subst 18367 15550 51 15565 18369
subst 18350 223 18348 18366 18370
subst 18349 18287 18348 18371 18369
+ 18348 0
add0 18348
law 18374
= 18344 4748
refl 18344
law 18377
subst 18376 223 18348 18366 18378
subst 18347 18373 18348 18375 18379
subst 18347 18348 18287 18372 18380
mp 18345 18346 18381
intro 18382
mp 18291 3078 18383
* 0 18287
+ 18385 51
= 51 18386
spec 18295 0 3078
= 1 18386
= 18386 1
+ 0 51
spec 3 51 3078
= 18386 15992
= 18385 1
* 0 18348
spec 49 18348 3078
= 18385 48
refl 18385
law 18398
subst 18397 18287 18348 18371 18399
subst 18394 18395 0 18396 18400
refl 18386
law 18402
subst 18393 18385 0 18401 18403
subst 18390 18391 51 18392 18404
subst 18389 18386 51 18405 18403
mp 18387 18388 18406
intro 18407
mp 18297 18384 18408
intro 18409
mp 18300 3078 18410
mp 18336 3078 11548
mp 18300 18412 18410
intro 18413
mp 18339 18411 18414
intro 18415
mp 18342 18343 18416
intro 18417
mp 18285 18286 18418
intro 18419
gen 18420
mp 295 18244 18421
intro 18422
imp 4392 89
spec 209 5 15262
imp 352 344
spec 206 5 3078
spec 18426 1 18427
mp 200 18428 3078
mp 204 18425 18429
spec 18040 1 18041
subst 4392 1 5 3078 4394
mp 104 18431 18432
mp 108 3078 18433
intro 18434
mp 18424 18430 18435
intro 18436
gen 18437
gen 18438
mp 222 18423 18439
intro 18440
spec 9183 1 9184
spec 15048 5 18442
spec 10450 1 10451
mp 108 18444 3078
mp 187 18445 3078
mp 186 18443 18446
mp 204 18447 3078
mp 11529 11530 18448
intro 18449
dne 18450
intro 18451
intro 18452
gen 18453
gen 18454
mp 215 18441 18455
intro 18456
mp 192 17501 3078
spec 1529 1 3078
+ 618 5
= 18460 1
= 1 133
refl 135
law 18463
subst 18462 135 17 3078 18464
subst 1417 17 135 18465 4157
= 18460 128
+ 51 5939
+ 112 193
+ 127 6
= 1 18470
= 18470 1
+ 127 5933
= 18473 1
+ 51 5900
= 18475 296
spec 13868 1 13869
refl 8420
law 18478
subst 18476 113 5939 18477 18479
+ 127 296
+ 51 128
= 18481 18482
spec 13880 51 13881
spec 18483 1 18484
subst 18474 8420 18468 18480 18485
= 18470 128
refl 18469
law 18488
subst 18487 193 296 16010 18489
subst 18472 8419 18468 18486 18490
subst 18471 18469 18468 18491 18489
+ 8367 1
+ 8417 5
= 18494 1
+ 8417 1
= 18496 18482
spec 15431 112 15432
spec 18497 1 18498
subst 18495 8420 18468 18480 18499
= 18460 13
refl 722
law 18502
subst 18501 363 8367 14452 18503
subst 18461 18493 18468 18500 18504
subst 18461 18468 18469 18492 18505
subst 18467 193 5 6835 18506
subst 18461 135 17 18466 18507
mp 1376 18459 18508
intro 18509
mp 1531 3078 18510
intro 18511
gen 18512
mp 196 18458 18513
intro 18514
dne 18515
mp 1379 3078 18516
intro 18517
= 112 113
subst 18519 0 1 4395 8152
subst 2225 25 5 3078 18520
mp 37 3078 18521
intro 18522
dne 18523
mp 1379 3078 18524
intro 18525
mp 192 18518 18526
intro 18527
dne 18528
mp 1379 3078 18529
intro 18530
gen 18531
mp 107 3078 18532
intro 18533
dne 18534
intro 18535
intro 18536
gen 18537
gen 18538
mp 211 18457 18539
intro 18540
= 8 168
imp 18542 89
all 18543
imp 18544 89
imp 915 18545
all 18546
imp 206 18547
all 18548
imp 97 89
imp 18550 1583
all 18551
ind 206
mp 97 3078 4159
intro 18554
dne 18555
intro 18556
gen 18557
mp 18552 18553 18558
= 25 363
imp 18560 89
all 18561
imp 18562 89
spec 175 1 3078
spec 174 17 18564
spec 4325 1 3078
imp 692 6472
spec 175 17 3078
spec 18567 1 18568
mp 121 18569 3078
subst 1383 193 5 6835 18570
mp 1379 3078 18571
intro 18572
mp 352 18566 18573
mp 344 18565 18574
subst 17870 193 5 6835 18575
mp 18563 3078 18576
intro 18577
gen 18578
mp 196 18458 18579
intro 18580
dne 18581
mp 18545 3078 18582
intro 18583
spec 97 6 3078
subst 17809 0 1 4395 18585
mp 18545 3078 18586
intro 18587
mp 192 18584 18588
intro 18589
dne 18590
intro 18591
gen 18592
intro 18593
gen 18594
mp 18549 18559 18595
mp 207 18541 18596
intro 18597
= 193 0
imp 18599 89
= 6 193
imp 18601 89
all 18602
imp 18603 89
imp 18600 18604
imp 198 18605
all 18606
imp 1601 89
= 0 193
imp 18609 89
all 18610
imp 18611 89
imp 18608 18612
ind 198
mp 1601 3078 4135
intro 18615
dne 18616
intro 18617
mp 18613 18614 18618
= 193 193
spec 18602 1 3078
refl 193
law 18622
mp 18620 18621 18623
intro 18624
intro 18625
intro 18626
gen 18627
mp 18607 18619 18628
mp 199 18598 18629
intro 18630
mp 186 18443 3078
spec 110 1 3078
spec 109 5 18633
subst 1436 5 1 3078 4487
mp 4392 18634 18635
mp 204 18632 18636
mp 11529 11530 18637
intro 18638
intro 18639
gen 18640
gen 18641
mp 190 18631 18642
intro 18643
nz 1
law 18645
+ 5 193
= 18647 5981
+ 1 6
= 18649 4748
= 6 0
imp 18650 18651
+ 1 168
= 18653 13
= 168 5
imp 18654 18655
all 18656
spec 46 193 3078
spec 18657 0 18658
spec 18652 5 18659
+ 17 6
= 18661 1
= 1 5983
refl 5981
law 18664
subst 18663 5981 5 5987 18665
subst 15967 5 5981 18666 3078
+ 17 5933
= 18668 1
+ 17 296
= 18670 15976
spec 13722 51 13723
spec 18671 1 18672
subst 18669 14908 15964 15974 18673
= 18661 25
refl 18647
law 18676
subst 18675 193 296 16010 18677
subst 18662 14907 15964 18674 18678
subst 18662 15964 7 15986 18679
subst 18662 7 5981 18667 18680
mp 18648 18660 18681
mp 18599 18646 18682
mp 89 3078 18683
intro 18684
gen 18685
mp 179 3078 18686
intro 18687
dne 18688
intro 18689
gen 18690
mp 182 18644 18691
intro 18692
spec 6495 1 3078
= 6080 193
subst 9728 25 5 3078 9731
subst 1436 5 25 18696 4487
= 6080 1
+ 51 42
s 25
= 1 6081
= 6081 1
+ 42 51
+ 9670 51
= 18704 1
+ 1 5935
spec 14909 17 14911
+ 1 5978
+ 5 8393
= 18709 8
refl 18708
law 18711
subst 18710 5978 5935 8392 18712
= 9671 13720
spec 22 17 13426
spec 18714 51 18715
subst 18705 18708 18706 18713 18716
subst 18705 18706 18699 18707 18717
s 42
= 1 18704
+ 42 0
s 18721
+ 9670 0
s 18723
= 18724 193
add0 42
law 18726
refl 18722
law 18728
subst 18725 18721 42 18727 18729
addS 42 0
law 18731
subst 18705 18722 18719 18730 18732
refl 18703
law 18734
subst 18720 18703 18719 18733 18735
= 6081 193
refl 18700
law 18738
subst 18737 25 42 9729 18739
subst 18702 18719 18703 18736 18740
subst 18702 18703 18699 18718 18741
subst 18701 18700 18699 18742 18739
+ 8367 5
= 18744 1
+ 51 135
= 18746 296
refl 15976
law 18748
subst 18747 25 42 9729 18749
= 18493 8420
spec 15431 17 15432
spec 18751 1 18752
subst 18745 15976 18699 18750 18753
= 6080 13
refl 169
law 18756
subst 18755 168 5935 8407 18757
subst 18698 15975 18699 18754 18758
subst 18698 18699 18700 18743 18759
subst 18695 25 5 18697 18760
mp 170 18694 18761
intro 18762
mp 6497 3078 18763
intro 18764
gen 18765
mp 107 3078 18766
intro 18767
dne 18768
intro 18769
gen 18770
gen 18771
mp 176 18693 18772
intro 18773
spec 130 1 3078
+ 113 5
= 18776 18
= 8441 113
= 5900 112
imp 18778 18779
= 11003 8
= 11002 5
imp 18781 18782
all 18783
spec 40 113 3078
spec 18784 17 18785
spec 18780 5 18786
+ 5900 17
= 18788 1
+ 1 9670
+ 133 5
= 1 18791
= 18791 1
+ 8361 5
= 18794 1
+ 5 5939
spec 32 112 13738
+ 17 5900
= 18798 25
refl 13720
law 18800
subst 18799 113 5939 18477 18801
+ 17 128
= 9693 18803
spec 13384 112 13385
spec 18804 1 18805
subst 18795 13720 18796 18802 18806
subst 18795 18796 18790 18797 18807
= 18791 13
spec 13868 5 13869
refl 159
law 18811
subst 18809 135 9670 18810 18812
subst 18793 9671 18790 18808 18813
subst 18792 159 18790 18814 18812
+ 5939 5
+ 5 127
+ 18817 17
= 18818 1
+ 1 135
+ 5 133
= 18821 8
refl 18820
law 18823
subst 18822 135 9670 18810 18824
+ 18817 1
= 18826 8423
spec 22 112 13426
spec 18827 5 18828
subst 18819 18820 18790 18825 18829
= 18788 42
refl 18776
law 18832
subst 18831 113 5939 18477 18833
subst 18789 18816 18790 18830 18834
subst 18789 18790 159 18815 18835
subst 18789 159 18 3078 18836
mp 18777 18787 18837
mp 114 18775 18838
intro 18839
mp 132 3078 18840
intro 18841
gen 18842
mp 162 3078 18843
intro 18844
dne 18845
intro 18846
gen 18847
gen 18848
gen 18849
mp 167 18774 18850
intro 18851
= 4834 146
imp 18853 89
all 18854
imp 18855 89
= 2029 1180
imp 18857 89
all 18858
imp 18859 89
+ 1611 5963
+ 1180 18861
= 18862 146
spec 18858 18861 3078
+ 9992 64
+ 2028 18865
= 18866 1100
= 1 13272
refl 535
law 18869
subst 18868 535 127 3078 18870
subst 6210 127 535 18871 6618
* 13272 5
+ 9992 18873
+ 2028 18874
* 13272 1
= 18875 18876
= 1 5900
refl 113
law 18879
subst 18878 113 17 3078 18880
subst 1417 17 113 18881 4157
= 18875 1
+ 1611 854
+ 6671 18884
+ 64 18885
* 535 113
* 13272 5900
= 1 18888
= 18888 1
+ 5 259
* 18891 5939
+ 17 572
* 18893 18817
= 18894 1
+ 64 1611
+ 6671 854
+ 18896 18897
+ 5820 9992
+ 995 9900
+ 18899 18900
= 18901 1
+ 1611 18897
+ 64 18903
+ 9992 18900
+ 5820 18905
= 18906 5831
+ 9992 7019
+ 995 15416
= 18908 18909
spec 16416 6671 16417
spec 18910 854 18911
refl 18904
law 18913
subst 18907 18903 18885 18912 18914
+ 18899 1
+ 5820 15416
= 18916 18917
spec 14237 1611 14238
spec 18918 18897 18919
subst 18902 18904 18886 18915 18920
* 5 5939
* 259 5939
+ 18922 18923
* 17 18817
* 572 18817
+ 18925 18926
= 18927 1
+ 18896 18923
+ 18899 18926
= 18930 18916
= 18926 1
+ 3418 1180
+ 3282 2028
= 18934 1
+ 6671 1180
+ 995 2028
= 18937 7019
spec 13951 112 13952
refl 18936
law 18940
subst 18938 1180 854 18939 18941
+ 1 2028
= 18934 18943
refl 18933
law 18945
subst 18944 3418 6671 13953 18946
subst 18935 18936 18897 18942 18947
* 572 8
+ 3282 13950
= 18949 18950
* 579 8
+ 3781 16560
= 18952 18953
all 18954
spec 74 259 3078
spec 18955 1 18956
spec 18951 112 18957
subst 18932 18933 18897 18948 18958
refl 18929
law 18960
subst 18931 18923 18897 18959 18961
+ 1 18926
= 18927 18963
= 18925 1
+ 59 1611
+ 69 9992
= 18967 16253
refl 18966
law 18969
subst 18968 59 64 15472 18970
spec 13492 1 13493
spec 72 112 18972
subst 18965 18966 18896 18971 18973
refl 18924
law 18975
subst 18964 18922 18896 18974 18976
subst 18928 18929 18898 18962 18977
* 18893 1
+ 70 13950
= 18979 18980
* 135 1
+ 318 59
= 18982 18983
all 18984
spec 80 5 3078
spec 18985 259 18986
spec 18981 5939 18987
subst 18895 18924 18898 18978 18988
subst 18895 18898 18886 18921 18989
* 18891 113
* 18893 5900
= 18992 18979
refl 18991
law 18994
subst 18993 113 5939 18477 18995
* 1 5900
= 18888 18997
spec 13584 5 13585
refl 18887
law 19000
subst 18998 535 18891 18999 19001
subst 18890 18991 18892 18996 19002
subst 18890 18892 18886 18990 19003
subst 18889 18887 18886 19004 19001
+ 6671 1611
+ 64 19006
+ 854 19007
+ 995 9992
+ 5820 19009
+ 9900 19010
= 19011 1
+ 854 19006
+ 64 19013
+ 9900 19009
+ 5820 19015
= 19016 5831
= 19015 1
+ 854 1611
+ 6671 19019
+ 9900 9992
+ 995 19021
= 19022 7019
+ 9900 1
+ 1 9900
= 19024 19025
spec 15 854 3078
spec 19026 1611 19027
refl 19020
law 19029
subst 19023 19019 18884 19028 19030
+ 9900 7019
+ 995 19024
= 19032 19033
+ 9927 8
+ 9927 1
+ 5 19036
= 19035 19037
all 19038
spec 34 854 3078
spec 19039 6671 19040
spec 19034 1611 19041
subst 19018 19020 18885 19031 19042
refl 19014
law 19044
subst 19017 19013 18885 19043 19045
+ 9900 5831
+ 5820 19024
= 19047 19048
spec 19039 64 19040
spec 19049 19006 19050
subst 19012 19014 18886 19046 19051
* 535 1
+ 1611 19053
+ 854 19054
+ 9900 18874
= 19056 19024
= 18874 1
+ 64 6671
+ 1611 19059
+ 5820 995
+ 9992 19061
= 19062 1
+ 1611 6671
+ 64 19064
+ 9992 995
+ 5820 19066
= 19067 5831
spec 16254 6671 16255
refl 19065
law 19070
subst 19068 19064 19006 19069 19071
+ 9992 5831
= 19073 18917
spec 16416 64 16417
spec 19074 6671 19075
subst 19063 19065 19007 19072 19076
= 18874 15416
= 18873 1
* 18891 1
* 18893 5
= 19081 1
+ 59 3418
+ 69 3282
= 19084 1
+ 64 3418
+ 5820 3282
= 19087 5831
refl 19086
law 19089
subst 19088 3418 6671 13953 19090
= 19084 13957
refl 19083
law 19093
subst 19092 59 64 15472 19094
subst 19085 19086 19059 19091 19095
spec 18981 1 18987
subst 19082 19083 19059 19096 19097
= 18873 64
refl 19053
law 19100
subst 19099 535 18891 18999 19101
subst 19079 19080 19059 19098 19102
refl 19054
law 19104
subst 19078 19053 19059 19103 19105
subst 19058 19060 19007 19077 19106
refl 19055
law 19108
subst 19057 19054 19007 19107 19109
+ 1 18874
= 18875 19111
+ 1180 19054
refl 19113
law 19114
subst 19112 1180 854 18939 19115
subst 18883 19055 19008 19110 19116
subst 18883 19008 18886 19052 19117
subst 18883 18886 18887 19005 19118
subst 18877 113 17 18882 19119
subst 18867 535 127 18872 19120
mp 18863 18864 19121
intro 19122
mp 18860 3078 19123
intro 19124
gen 19125
mp 116 3078 19126
intro 19127
dne 19128
mp 18856 3078 19129
intro 19130
gen 19131
mp 131 3078 19132
intro 19133
dne 19134
intro 19135
intro 19136
gen 19137
gen 19138
gen 19139
gen 19140
mp 158 18852 19141
intro 19142
= 9745 133
imp 19144 89
all 19145
imp 19146 89
+ 1183 1
= 19148 6049
imp 19149 89
all 19150
imp 19151 89
+ 6049 8
= 19153 133
spec 19150 8 3078
+ 1183 18
= 19156 5939
+ 13272 1
= 19156 19158
= 19156 1
+ 5 8414
+ 1 19161
+ 535 113
+ 13272 5900
= 1 19164
= 19164 1
+ 18891 5939
+ 18893 18817
= 19168 1
+ 1 8414
+ 5 19170
spec 32 8414 13738
+ 259 5939
+ 5 19173
+ 572 18817
+ 17 19175
= 19176 25
= 19175 1
+ 1 6049
+ 5 1183
= 19180 8
spec 13584 112 13585
refl 19179
law 19183
subst 19181 6049 8414 19182 19184
+ 579 8
+ 5 2115
= 19186 19187
all 19188
spec 34 259 3078
spec 19189 1 19190
spec 8384 112 19191
subst 19178 19179 19170 19185 19192
refl 19174
law 19194
subst 19177 19173 19170 19193 19195
+ 18893 1
+ 17 1848
= 19197 19198
spec 13384 259 13385
spec 19199 5939 19200
subst 19169 19174 19171 19196 19201
subst 19169 19171 19162 19172 19202
+ 18891 113
+ 18893 5900
= 19205 19197
refl 19204
law 19207
subst 19206 113 5939 18477 19208
+ 1 5900
= 19164 19210
refl 19163
law 19212
subst 19211 535 18891 18999 19213
subst 19166 19204 19167 19209 19214
subst 19166 19167 19162 19203 19215
subst 19165 19163 19162 19216 19213
+ 8414 13
+ 127 572
+ 19219 9708
= 19220 1
+ 1 18891
+ 112 19222
+ 5 18893
+ 127 19224
= 19225 1
+ 112 18891
+ 1 19227
+ 127 18893
+ 5 19229
= 19230 8
+ 127 25
= 19232 18803
spec 13880 5 13881
spec 19233 259 19234
refl 19228
law 19236
subst 19231 19227 19161 19235 19237
spec 8424 18891 13888
subst 19226 19228 19162 19238 19239
+ 259 13
+ 112 19241
+ 572 9708
+ 127 19243
= 19244 128
= 19243 1
+ 1 535
+ 5 13272
= 19248 8
refl 19247
law 19250
subst 19249 535 18891 18999 19251
spec 8384 5 19191
subst 19246 19247 19222 19252 19253
refl 19242
law 19255
subst 19245 19241 19222 19254 19256
+ 19219 1
+ 127 1848
= 19258 19259
+ 535 1
= 19261 13877
all 19262
spec 23 112 3078
spec 19263 259 19264
spec 19260 13 19265
subst 19221 19242 19223 19257 19266
subst 19221 19223 19162 19240 19267
+ 8414 8
+ 19219 18
= 19270 19258
refl 19269
law 19272
subst 19271 8 13 13680 19273
+ 1 18
= 19156 19275
refl 19153
law 19277
subst 19276 6049 8414 19182 19278
subst 19160 19269 19218 19274 19279
subst 19160 19218 19162 19268 19280
subst 19160 19162 19163 19217 19281
subst 19159 113 17 18882 19282
subst 19157 535 127 18872 19283
mp 19154 19155 19284
intro 19285
mp 19152 3078 19286
intro 19287
gen 19288
mp 116 3078 19289
intro 19290
dne 19291
mp 19147 3078 19292
intro 19293
gen 19294
mp 131 3078 19295
intro 19296
dne 19297
intro 19298
intro 19299
gen 19300
gen 19301
gen 19302
gen 19303
mp 145 19143 19304
intro 19305
= 8422 17
spec 6486 8 3078
+ 259 18
= 19309 1
= 19309 13
= 1 11002
subst 19312 5900 112 3078 11127
refl 112
law 19314
subst 6154 112 5900 19313 19315
+ 1 18817
+ 11002 5
= 1 19318
= 19318 1
+ 11289 5
= 19321 1
+ 5 6604
spec 32 127 13738
+ 17 535
= 19325 25
spec 8373 1 8374
refl 8423
law 19328
subst 19326 128 6604 19327 19329
+ 11289 1
+ 17 1297
= 19331 19332
spec 13384 127 13385
spec 19333 1 19334
subst 19322 8423 19323 19330 19335
subst 19322 19323 19317 19324 19336
= 19318 13
spec 8373 5 8374
refl 8441
law 19340
subst 19338 5900 18817 19339 19341
subst 19320 18826 19317 19337 19342
subst 19319 8441 19317 19343 19341
+ 127 13
+ 259 9708
= 19346 1
+ 5 11002
= 19348 8
refl 19210
law 19350
subst 19349 5900 18817 19339 19351
spec 8385 1 8386
spec 13879 5 19353
subst 19347 19210 19317 19352 19354
= 19309 1297
refl 8422
law 19357
subst 19356 8 13 13680 19358
subst 19310 19345 19317 19355 19359
subst 19310 19317 8441 19344 19360
subst 19311 5900 112 19316 19361
subst 19310 113 17 18882 19362
mp 19307 19308 19363
intro 19364
mp 6488 3078 19365
intro 19366
gen 19367
mp 116 3078 19368
intro 19369
dne 19370
mp 3187 3078 19371
intro 19372
gen 19373
mp 116 3078 19374
intro 19375
dne 19376
intro 19377
intro 19378
gen 19379
gen 19380
gen 19381
mp 126 19306 19382
intro 19383
= 5981 1
spec 106 0 3078
= 5983 1
subst 19387 5 1 3078 5987
mp 19385 19386 19388
intro 19389
intro 19390
gen 19391
gen 19392
mp 111 19384 19393
intro 19394
= 15992 193
spec 100 51 3078
= 1 6
subst 19398 193 296 16010 18623
subst 15996 296 193 19399 15994
mp 19396 19397 19400
intro 19401
gen 19402
mp 103 19395 19403
intro 19404
spec 95 1 3078
mp 3 19406 6306
intro 19407
gen 19408
mp 98 19405 19409
intro 19410
= 4748 1
spec 90 0 3078
mp 19412 19413 16000
intro 19414
gen 19415
mp 93 19411 19416
intro 19417
* 69 193
* 5 193
* 17 19420
= 19419 19421
imp 84 19422
all 19423
* 59 0
* 1 0
* 5 19426
= 19425 19427
ind 84
* 69 0
= 19430 1
= 4662 70
= 1 4735
mul0 1
law 19434
refl 19426
law 19436
subst 19433 19426 0 19435 19437
refl 4735
law 19439
subst 19432 0 19426 19438 19440
= 1 4662
subst 19442 4735 0 4751 19440
subst 4053 4735 19427 19441 19443
mul0 59
law 19445
subst 19431 0 19427 19444 19446
mp 19428 19429 19447
* 413 6
= 19449 1
+ 82 69
* 413 5
+ 19452 413
= 19453 1
+ 83 69
+ 16666 413
= 19456 1
+ 59 5
* 17 19458
+ 69 17
* 112 19460
= 19461 318
= 1 1544
mulS 5 1
law 19464
refl 19420
law 19466
subst 19463 19420 19458 19465 19467
refl 19459
law 19469
subst 19462 19458 19420 19468 19470
= 1 19461
* 112 1403
+ 16666 318
= 19473 19474
spec 5966 59 5967
spec 19475 5 19476
subst 19472 19459 19455 19477 19470
subst 19457 19459 19421 19471 19478
= 19453 5952
refl 19451
law 19481
subst 19480 82 83 3078 19482
subst 19454 19455 19421 19479 19483
mulS 69 1
law 19485
subst 19450 19451 19421 19484 19486
intro 19487
gen 19488
mp 19424 19448 19489
gen 19490
gen 19491
mp 87 19418 19492
intro 19493
* 5907 5
= 19495 1
* 1 18
* 5 5907
= 19498 1
+ 6310 64
+ 1611 5820
= 19501 1
+ 70 64
+ 148 5820
= 19504 1554
spec 66 1 3078
spec 65 5 19506
refl 19503
law 19508
subst 19505 64 59 19507 19509
= 19501 5821
spec 65 17 19506
refl 19500
law 19513
subst 19511 6310 70 19512 19514
subst 19502 19503 77 19510 19515
* 5 113
+ 1611 59
= 19517 19518
spec 73 17 13528
spec 19519 5 19520
subst 19499 19500 77 19516 19521
* 5907 1
* 1 5907
= 19523 19524
spec 66 18 3078
spec 19525 1 19526
subst 19496 19497 77 19522 19527
gen 19528
gen 19529
gen 19530
mp 81 19494 19531
intro 19532
* 17 18647
* 17 193
+ 69 19535
= 19534 19536
imp 72 19537
all 19538
* 5 4748
+ 59 4735
= 19540 19541
ind 72
* 17 5981
= 19544 1
= 69 1
+ 59 0
+ 69 0
= 19548 1403
refl 19547
law 19550
subst 19549 0 4735 19443 19551
= 1 19548
add0 59
law 19554
subst 19553 19547 59 19555 19551
subst 19546 19547 19541 19552 19556
= 19544 70
refl 19540
law 19559
subst 19558 4748 1 16000 19560
subst 19545 59 19541 19557 19561
mp 19542 19543 19562
* 112 18661
= 19564 1
* 17 9
s 18
* 112 19567
= 19568 1
+ 68 17
* 112 18
+ 19571 112
= 19572 1
+ 71 17
+ 413 148
+ 19575 112
= 19576 1
+ 70 17
+ 69 19578
+ 148 112
+ 413 19580
= 19581 1493
* 112 6
= 1 19583
mulS 17 1
law 19585
refl 19535
law 19587
subst 19584 19535 19578 19586 19588
refl 19579
law 19590
subst 19582 19578 19535 19589 19591
+ 19575 1
+ 413 1554
= 19593 19594
+ 4820 1
+ 1459 8
= 19596 19597
all 19598
spec 23 69 3078
spec 19599 70 19600
spec 19595 17 19601
subst 19577 19579 19536 19592 19602
= 19572 5939
refl 19570
law 19605
subst 19604 68 71 3078 19606
subst 19573 19574 19536 19603 19607
mulS 17 8
law 19609
subst 19569 19570 19536 19608 19610
= 19564 318
addS 5 1
law 19613
refl 19534
law 19615
subst 19612 18647 9 19614 19616
subst 19565 19566 19536 19611 19617
intro 19618
gen 19619
mp 19539 19563 19620
gen 19621
gen 19622
mp 75 19533 19623
intro 19624
= 19420 17519
imp 65 19626
all 19627
= 19426 48
ind 65
= 4735 1
= 1 6308
spec 49 1 3078
refl 48
law 19634
subst 19632 48 0 19633 19635
subst 19631 0 48 19636 19435
mp 19629 19630 19637
= 1544 1
= 19460 1
+ 64 5
* 6 17
= 1 19642
spec 62 1 3078
spec 61 5 19644
refl 17519
law 19646
subst 19643 17519 19641 19645 19647
= 19460 42
refl 19458
law 19650
subst 19649 59 64 3078 19651
subst 19640 19641 17519 19648 19652
subst 19639 19458 17519 19653 19465
intro 19654
gen 19655
mp 19628 19638 19656
gen 19657
mp 67 19625 19658
intro 19659
* 6 193
+ 19420 193
= 19661 19662
imp 61 19663
all 19664
+ 19426 0
= 17637 19666
ind 61
= 17641 1
= 1 4736
add0 19426
law 19671
refl 19666
law 19673
subst 19670 19666 19426 19672 19674
subst 4053 19426 19666 19675 19438
subst 19669 0 19666 19676 17645
mp 19667 19668 19677
* 168 6
= 19679 1
+ 6510 168
= 19681 1
+ 60 6
+ 69 5
+ 19684 168
= 19685 1
+ 60 5
s 19687
+ 19684 17
s 19689
= 19690 1
+ 19458 1
s 19692
+ 19460 5
s 19694
= 19695 1
+ 19458 193
+ 19460 6
= 19698 18649
refl 19697
law 19700
subst 19699 19458 19420 19468 19701
= 1 19698
addS 19458 1
law 19704
subst 19703 19697 19693 19705 19701
subst 19696 19697 19662 19702 19706
= 19690 193
+ 19684 1
+ 1403 5
= 19709 19710
+ 505 1
+ 1493 5
= 19712 19713
all 19714
spec 29 59 3078
spec 19715 1 19716
spec 19711 5 19717
refl 19688
law 19719
subst 19708 19687 19692 19718 19720
subst 19691 19693 19662 19707 19721
addS 60 5
law 19723
subst 19686 19688 19662 19722 19724
= 19681 18653
subst 19726 58 60 3078 17763
subst 19682 19683 19662 19725 19727
mulS 6 1
law 19729
subst 19680 17761 19662 19728 19730
intro 19731
gen 19732
mp 19665 19678 19733
gen 19734
mp 63 19660 19735
intro 19736
* 51 193
= 19738 193
imp 56 19739
all 19740
* 51 0
= 19742 0
ind 56
mul0 51
law 19745
mp 19743 19744 19746
* 51 6
= 19748 1
+ 55 51
+ 225 51
= 19751 1
+ 55 0
s 19753
+ 225 0
s 19755
= 19756 1
s 55
= 226 193
refl 19758
law 19760
subst 19759 55 1 3078 19761
= 19756 193
add0 55
law 19764
refl 19754
law 19766
subst 19763 19753 55 19765 19767
subst 19757 19758 193 19762 19768
addS 55 0
law 19770
subst 19752 19754 193 19769 19771
mulS 51 1
law 19773
subst 19749 19750 193 19772 19774
intro 19775
gen 19776
mp 19741 19747 19777
mp 57 19737 19778
intro 19779
= 13476 1
+ 19426 1
+ 4735 5
= 19783 1
= 19783 13
refl 19782
law 19786
subst 19785 19426 0 19435 19787
subst 19784 2 1 6306 19788
mulS 1 0
law 19790
subst 19781 19782 1 19789 19791
gen 19792
mp 54 19780 19793
intro 19794
* 0 193
= 19796 0
imp 49 19797
all 19798
* 0 0
= 19800 0
ind 49
mul0 0
law 19803
mp 19801 19802 19804
* 0 6
= 19806 1
+ 48 0
+ 6308 0
= 19809 1
add0 48
law 19811
subst 19810 48 0 3078 19812
mulS 0 1
law 19814
subst 19807 19808 0 19813 19815
intro 19816
gen 19817
mp 19799 19805 19818
mp 50 19795 19819
intro 19820
= 113 25
imp 19822 4818
= 128 8
imp 19824 6359
all 19825
spec 40 17 3078
spec 19826 5 19827
spec 19823 1 19828
= 135 1
spec 14 5 15993
subst 9724 13 8 19831 3078
subst 19830 42 8 19832 9729
mp 36 19829 19833
intro 19834
gen 19835
gen 19836
gen 19837
mp 47 19821 19838
intro 19839
+ 17 193
= 19841 18647
imp 19842 37
imp 38 19843
all 19844
= 5981 4748
imp 19846 104
ind 38
subst 19387 4748 1 16000 3078
subst 1476 5981 1 19849 18666
intro 19850
mp 19847 19848 19851
= 18700 9
inj 25 8
law 19854
+ 112 6
= 19856 1
subst 19857 18647 9 19614 3078
= 1 19856
addS 17 1
law 19860
refl 19841
law 19862
subst 19859 19841 18700 19861 19863
subst 18702 19841 9 19858 19864
mp 19853 19855 19865
mp 36 3078 19866
intro 19867
intro 19868
gen 19869
mp 19845 19852 19870
gen 19871
gen 19872
mp 41 19840 19873
intro 19874
+ 112 18
= 19876 1
+ 5907 5
= 19878 1
+ 9708 1
+ 9672 1
= 19881 14154
spec 13384 17 13385
spec 19882 1 19883
= 19878 13
refl 19
law 19886
subst 19885 18 9708 9765 19887
subst 19879 19880 31 19884 19888
= 1 19878
+ 5907 1
= 19891 14153
spec 8443 5 8444
spec 19892 1 19893
subst 19890 19 20 19894 19887
subst 19877 19 31 19889 19895
gen 19896
gen 19897
gen 19898
mp 35 19875 19899
intro 19900
+ 17 13
+ 135 17
= 1 19903
spec 8443 1 8444
spec 13383 5 19905
refl 26
law 19907
subst 19904 26 19902 19906 19908
= 19876 113
refl 20
law 19911
subst 19910 8 13 13680 19912
subst 19877 19902 26 19909 19913
subst 19879 20 26 19914 19894
gen 19915
gen 19916
gen 19917
mp 30 19901 19918
intro 19919
+ 18 193
+ 17 18647
= 19921 19922
imp 21 19923
all 19924
+ 8 0
+ 5 4748
= 19926 19927
ind 21
+ 18 0
= 19930 1
= 18 25
= 1 5981
refl 4748
law 19934
subst 19933 4748 1 16000 19935
refl 8
law 19937
subst 19932 1 4748 19936 19938
add0 8
law 19940
subst 19931 8 19927 19939 19941
mp 19928 19929 19942
+ 5907 6
= 19944 1
s 19
s 19878
= 19947 1
s 20
s 19876
= 19950 1
+ 17 9
+ 112 19567
= 19953 113
= 1 18661
subst 19955 18647 9 19614 18677
refl 19952
law 19957
subst 19954 9 18647 19956 19958
= 1 19953
addS 17 8
law 19961
subst 19960 19952 19949 19962 19958
subst 19951 19952 19922 19959 19963
= 19947 193
refl 19946
law 19966
subst 19965 19 20 3078 19967
subst 19948 19949 19922 19964 19968
addS 18 1
law 19970
subst 19945 19946 19922 19969 19971
intro 19972
gen 19973
mp 19925 19943 19974
gen 19975
gen 19976
mp 24 19920 19977
intro 19978
= 18647 15959
imp 14 19980
all 19981
= 4748 2
ind 14
+ 0 5
= 1 19985
refl 2
law 19987
subst 19986 2 1 6306 19988
subst 19385 1 2 19989 16000
mp 19983 19984 19990
= 19567 1
s 13
= 1 15962
spec 11 1 3078
spec 10 5 19995
subst 19994 15959 19993 19996 16012
= 19567 193
refl 9
law 19999
subst 19998 8 13 3078 20000
subst 19992 19993 15959 19997 20001
subst 18662 9 15959 20002 19614
intro 20003
gen 20004
mp 19982 19991 20005
gen 20006
mp 16 19979 20007
intro 20008
+ 6 193
s 18647
= 20010 20011
imp 10 20012
all 20013
+ 193 0
= 20015 15997
ind 10
+ 6 0
= 20018 1
subst 18601 1 4748 19936 18623
add0 193
law 20021
subst 20019 193 15997 20020 20022
mp 20016 20017 20023
+ 168 6
= 20025 1
s 7
s 15965
= 20028 1
s 9
s 19567
= 20031 193
refl 20030
law 20033
subst 20032 9 18647 19956 20034
= 20028 193
refl 20027
law 20037
subst 20036 7 9 3078 20038
subst 20029 20030 20011 20035 20039
addS 6 1
law 20041
subst 20026 20027 20011 20040 20042
intro 20043
gen 20044
mp 20014 20024 20045
gen 20046
mp 12 20009 20047
intro 20048
+ 0 193
= 20050 193
imp 3 20051
all 20052
= 4745 0
ind 3
mp 20054 20055 4747
+ 0 6
= 20057 1
s 2
s 19985
= 20060 193
refl 20059
law 20062
subst 20061 2 1 3078 20063
addS 0 1
law 20065
subst 20058 20059 193 20064 20066
intro 20067
gen 20068
mp 20053 20056 20069
mp 4 20049 20070"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n2) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → (((Nat.succ 0) + n5) = n4)) → ((((∀ n6 : Nat, (((n4 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (n3 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n2) + n6) = n1))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n2)) ∧ (∃ n7 : Nat, (((Nat.succ n2) + n7) = (n6 * n0)))))))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = (n6 * n0)))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (((Nat.succ 0) + n5) = n4)) ∧ ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ 0))) → (n5 = 0))) → (n3 = n5))))))))))) :=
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
