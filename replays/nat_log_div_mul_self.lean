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
z
= 0 1
v n2
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n5
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 7
v n6
= 17 18
imp 19 11
all 20
imp 21 11
v n3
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
= 15 1
imp 41 42
* 3 0
= 44 1
imp 45 42
s 6
+ 47 7
= 48 9
imp 49 11
all 50
imp 51 11
* 23 9
= 8 53
imp 54 11
all 55
imp 56 11
* 6 15
s 58
= 48 59
imp 60 11
all 61
imp 62 11
* 7 59
+ 64 6
= 3 65
imp 66 11
all 67
imp 68 11
imp 69 11
imp 63 70
imp 71 11
s 3
+ 73 7
v n7
= 74 75
imp 76 11
all 77
imp 78 11
* 73 23
s 80
= 17 81
imp 82 11
all 83
imp 84 11
* 7 81
+ 86 15
= 0 87
imp 88 11
all 89
imp 90 11
imp 91 11
imp 85 92
imp 93 11
v n10
* 15 95
s 96
+ 97 7
s 73
* 99 23
s 100
= 98 101
imp 102 11
all 103
imp 104 11
* 7 101
+ 106 96
= 0 107
imp 108 11
all 109
imp 110 11
imp 111 11
imp 105 112
imp 113 11
imp 94 114
imp 79 115
all 116
all 117
s 23
+ 119 7
s 9
* 121 15
s 122
= 120 123
imp 124 11
all 125
imp 126 11
* 7 123
+ 128 23
= 3 129
imp 130 11
all 131
imp 132 11
imp 133 11
imp 127 134
imp 135 11
imp 136 11
imp 118 137
imp 138 11
imp 139 11
imp 72 140
imp 141 11
imp 142 11
all 143
imp 144 11
imp 145 11
all 146
imp 147 11
+ 15 7
* 0 18
= 149 150
imp 151 11
all 152
imp 153 11
s 150
+ 155 7
* 15 18
= 156 157
imp 158 11
all 159
imp 160 11
imp 161 11
imp 154 162
imp 163 11
imp 164 11
imp 148 165
imp 166 11
imp 167 11
all 168
imp 169 11
imp 57 170
imp 52 171
imp 172 11
imp 46 173
imp 174 11
imp 175 11
imp 43 176
imp 177 11
= 7 1
imp 41 179
= 23 1
imp 181 179
= 8 0
imp 183 11
all 184
imp 185 11
= 74 18
imp 187 11
all 188
imp 189 11
imp 190 115
all 191
all 192
s 0
* 194 15
s 195
= 120 196
imp 197 11
all 198
imp 199 11
* 7 196
+ 201 23
= 3 202
imp 203 11
all 204
imp 205 11
imp 206 11
imp 200 207
imp 208 11
imp 209 11
imp 193 210
imp 211 11
imp 212 11
imp 72 213
imp 214 11
imp 215 11
all 216
imp 217 11
imp 218 11
all 219
imp 220 11
= 149 9
imp 222 11
all 223
imp 224 11
+ 121 7
= 226 157
imp 227 11
all 228
imp 229 11
imp 230 11
imp 225 231
imp 232 11
imp 233 11
imp 221 234
imp 235 11
imp 236 11
all 237
imp 238 11
imp 186 239
imp 52 240
imp 241 11
imp 182 242
imp 243 11
imp 244 11
imp 180 245
imp 246 11
= 15 7
imp 247 248
imp 178 249
imp 36 250
all 251
all 252
all 253
all 254
all 255"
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
= 25 51
imp 296 89
all 297
imp 298 89
= 0 0
imp 299 300
imp 191 300
= 224 17
imp 303 89
all 304
imp 305 89
+ 51 1
= 307 5
imp 308 89
all 309
imp 310 89
v n7
* 5 312
s 313
+ 314 1
= 315 265
imp 316 89
all 317
imp 318 89
+ 270 313
= 127 320
imp 321 89
all 322
imp 323 89
imp 324 89
imp 319 325
imp 326 89
imp 258 327
imp 243 328
all 329
all 330
s 112
+ 332 1
= 333 226
imp 334 89
all 335
imp 336 89
+ 231 112
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 331 346
imp 347 89
imp 348 89
imp 239 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
* 5 112
= 169 358
imp 359 89
all 360
imp 361 89
imp 362 89
imp 204 363
imp 364 89
imp 365 89
imp 357 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 311 371
imp 306 372
imp 373 89
imp 302 374
imp 375 89
imp 376 89
imp 301 377
imp 378 89
imp 219 379
all 380
all 381
= 224 112
imp 383 89
all 384
imp 385 89
= 307 17
imp 387 89
all 388
imp 389 89
= 113 51
imp 391 89
all 392
imp 393 89
imp 394 191
= 5 0
imp 396 191
v n6
= 169 398
imp 399 89
all 400
imp 401 89
v n8
* 5 403
s 404
+ 405 1
= 406 265
imp 407 89
all 408
imp 409 89
+ 270 404
= 127 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 258 418
imp 402 419
all 420
all 421
s 127
* 423 5
s 424
= 333 425
imp 426 89
all 427
imp 428 89
* 1 425
+ 430 112
= 17 431
imp 432 89
all 433
imp 434 89
imp 435 89
imp 429 436
imp 437 89
imp 438 89
imp 422 439
imp 440 89
imp 441 89
imp 239 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
= 8 112
imp 451 89
all 452
imp 453 89
* 5 127
= 333 455
imp 456 89
all 457
imp 458 89
imp 459 89
imp 454 460
imp 461 89
imp 462 89
imp 450 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 390 468
imp 386 469
imp 470 89
imp 397 471
imp 472 89
imp 473 89
imp 395 474
imp 475 89
imp 476 468
imp 390 477
imp 386 478
all 479
all 480
all 481
= 307 6
imp 483 89
all 484
imp 485 89
all 486
imp 186 89
imp 488 204
all 489
all 490
= 224 127
imp 492 89
all 493
imp 494 89
= 307 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 396
= 17 0
imp 505 396
= 169 312
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 265
imp 515 89
all 516
imp 517 89
+ 270 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 258 526
imp 510 527
all 528
all 529
s 259
* 531 5
s 532
= 333 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 239 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 423 1
= 563 260
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 459 584
imp 454 585
imp 450 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 424 112
= 598 259
* 423 1
+ 600 17
= 601 259
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 332
imp 612 89
all 613
imp 614 89
* 332 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 332
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 245 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 249 649
imp 650 89
imp 258 651
all 652
all 653
all 654
all 655
* 332 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 259 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 259 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 398
s 691
+ 692 1
= 693 265
imp 694 89
all 695
imp 696 89
+ 270 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 258 705
imp 243 706
all 707
all 708
imp 709 346
imp 710 89
imp 711 89
imp 239 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 258
all 737
all 738
all 739
all 740
imp 258 89
all 742
imp 743 89
all 744
all 745
all 746
s 398
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 328
all 753
all 754
s 423
* 756 5
s 757
= 333 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 239 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 419
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 239 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 307 69
imp 810 89
all 811
imp 812 89
imp 311 813
imp 390 814
all 815
all 816
imp 402 328
all 818
all 819
imp 820 439
imp 821 89
imp 822 89
imp 239 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 311
all 832
all 833
imp 311 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 390 847
imp 840 848
all 849
all 850
all 851
all 852
imp 394 396
imp 191 396
= 169 455
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 311 868
imp 386 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 386 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 311 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 454 908
imp 311 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 311 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 311 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 311 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 307 127
imp 942 89
all 943
imp 944 89
= 59 259
imp 946 89
all 947
imp 948 89
imp 562 949
imp 311 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 259
s 957
* 958 5
* 332 259
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 219 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 311 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 390 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 332
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 259 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 454 1055
imp 311 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 259
imp 1066 89
all 1067
imp 1068 89
* 168 398
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 312 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 454 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 258 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 311 1141
all 1142
all 1143
all 1144
all 1145
* 168 312
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 403 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 258
imp 402 1162
all 1163
all 1164
imp 1165 89
imp 438 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 403
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 259 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 259
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 239 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 224 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 307 168
imp 1256 89
all 1257
imp 1258 89
= 8 332
imp 1260 89
all 1261
imp 1262 89
s 332
+ 1264 1
= 1265 455
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 450 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 386 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 395 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 300
imp 300 300
= 307 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 307 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 299 379
all 1330
all 1331
imp 476 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 239 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 402 527
all 1381
all 1382
imp 1383 439
imp 1384 89
imp 1385 89
imp 239 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 403 398
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 259 112
s 1403
+ 1404 1
+ 398 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 239 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 403
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 239 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 307 259
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 224 259
imp 1497 89
all 1498
imp 1499 89
+ 259 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 265
imp 1513 89
all 1514
imp 1515 89
+ 270 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 258 1524
imp 1445 1525
all 1526
all 1527
= 333 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 239 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 259
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
= 333 17
imp 1579 89
all 1580
imp 1581 89
= 563 5
imp 1583 89
all 1584
imp 1585 89
imp 1394 1586
imp 1582 1587
imp 1578 1588
imp 945 1589
imp 1500 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 299 191
imp 300 191
= 307 358
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1306 1603
imp 1604 89
imp 1605 89
imp 831 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1302 1611
imp 306 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1597 1617
imp 1618 89
imp 1619 191
all 1620
all 1621
imp 476 191
imp 394 1623
all 1624
all 1625
all 1626
imp 503 191
imp 505 191
imp 1394 571
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 499 1634
imp 495 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1642 104
imp 584 1643
all 1644
all 1645
all 1646
all 1647
imp 362 386
imp 204 1649
all 1650
all 1651
all 1652
all 587
all 1654
all 1655
all 1656
= 193 0
imp 394 1658
= 1307 0
imp 1660 1658
* 17 112
= 307 1662
imp 1663 89
all 1664
imp 1665 89
imp 752 419
all 1667
all 1668
imp 1669 772
imp 1670 89
imp 1671 89
imp 239 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
* 112 127
= 8 1681
imp 1682 89
all 1683
imp 1684 89
s 1681
+ 1686 1
= 1687 455
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1680 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1666 1700
imp 386 1701
imp 1702 89
imp 1661 1703
imp 1704 89
imp 1705 89
imp 1659 1706
imp 1707 89
imp 476 1708
imp 390 1709
imp 386 1710
all 1711
all 1712
all 1713
+ 69 1
= 1715 112
imp 1716 89
imp 1000 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 311 1725
all 1726
all 1727
= 1 112
imp 505 1729
+ 882 5
= 1731 127
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1000 1736
imp 1737 89
imp 499 1738
imp 1739 89
imp 1730 1740
imp 1741 89
imp 1719 1742
all 1743
all 1744
all 1745
all 1746
= 1 17
imp 396 1748
+ 70 5
= 1750 112
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 219 1755
imp 1756 89
imp 390 1757
imp 1758 89
imp 1749 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
all 1764
all 1765
= 333 259
imp 1767 89
all 1768
imp 1769 89
* 127 112
+ 1771 17
= 1772 259
imp 1773 89
imp 1770 1774
imp 1775 89
= 7 259
imp 1777 89
all 1778
imp 1779 89
* 127 5
+ 1781 1
= 1782 259
imp 1783 89
imp 1780 1784
imp 1785 89
= 112 5
= 17 1
imp 1788 89
imp 1787 1789
imp 1790 89
imp 1786 1791
imp 1776 1792
all 1793
all 1794
all 1795
all 1796
all 1797
all 1798
= 7 127
imp 1800 89
all 1801
imp 1802 89
+ 934 1
= 1804 127
imp 1805 89
imp 1803 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 499 1811
imp 1812 89
imp 506 1813
imp 1814 89
imp 1742 1719
imp 1815 1816
imp 499 1817
all 1818
all 1819
all 1820
all 1821
imp 1742 1716
imp 1815 1823
all 1824
all 1825
all 1826
all 1827
imp 390 1722
imp 1829 89
imp 397 1830
imp 1831 89
all 1717
imp 1833 89
imp 1832 1834
all 1835
all 1836
all 1837
s 133
+ 1839 1
= 1840 135
imp 1841 89
all 1842
imp 1843 89
imp 108 1844
imp 840 1845
all 1846
all 1847
all 1848
all 1849
* 17 6
= 333 1851
imp 1852 89
all 1853
imp 1854 89
imp 1832 1855
imp 390 1856
all 1857
all 1858
all 1859
+ 148 1
= 1861 127
imp 1862 89
all 1863
imp 1864 89
imp 204 1865
imp 1865 204
imp 1867 89
imp 1866 1868
imp 1869 89
imp 1815 1870
imp 499 1871
all 1872
all 1873
all 1874
all 1875
imp 956 201
imp 117 191
imp 1878 89
imp 1877 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
all 1884
all 1885
= 169 51
imp 1887 89
all 1888
imp 1889 89
imp 1890 279
all 1891
all 1892
* 223 5
s 1894
= 333 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 112
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1893 1909
imp 1910 89
imp 1911 89
imp 239 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
all 1920
imp 476 311
imp 117 1922
imp 386 1923
all 1924
all 1925
all 1926
= 113 127
imp 1928 89
all 1929
imp 1930 89
= 18 112
imp 1931 1932
imp 132 396
imp 1934 89
imp 1933 1935
imp 1936 89
= 159 127
imp 1938 89
all 1939
imp 1940 89
imp 1941 204
imp 1937 1942
all 1943
all 1944
all 1945
all 1946
imp 562 956
imp 1394 1948
imp 1578 1949
imp 1500 1950
all 1951
all 1952
all 1953
all 1954
all 1955
imp 1394 562
imp 956 1957
imp 1578 1958
imp 945 1959
imp 1500 1960
all 1961
all 1962
all 1963
all 1964
all 1965
imp 1306 191
all 1967
all 1960
all 1969
all 1970
all 1971
all 1972
imp 1803 1863
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 499 1978
imp 1979 89
imp 1629 1980
imp 1981 89
imp 1982 104
imp 1815 1983
all 1984
all 1985
all 1986
all 1987
= 1715 0
imp 1989 89
imp 1000 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 390 1995
imp 1996 89
imp 397 1997
imp 1998 89
imp 1999 191
all 2000
all 2001
= 169 1509
imp 2003 89
all 2004
imp 2005 89
v n12
* 5 2007
s 2008
+ 2009 1
= 2010 265
imp 2011 89
all 2012
imp 2013 89
+ 270 2008
= 127 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 258 2022
imp 2006 2023
all 2024
all 2025
s 312
+ 2027 1
s 403
* 2029 5
s 2030
= 2028 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 312
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2044 89
imp 2026 2045
imp 2046 89
imp 2047 89
imp 239 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
= 127 0
imp 2057 1507
= 7 398
imp 2059 89
all 2060
imp 2061 89
* 259 127
+ 2063 1
= 2064 312
imp 2065 89
imp 2062 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 1487 2071
imp 2072 89
imp 2058 2073
imp 2074 89
+ 403 1
= 2076 51
imp 2077 89
all 2078
imp 2079 89
imp 2080 505
= 224 403
imp 2082 89
all 2083
imp 2084 89
v n13
* 5 2086
s 2087
+ 2088 1
= 2089 265
imp 2090 89
all 2091
imp 2092 89
+ 270 2087
= 127 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 258 2101
imp 1445 2102
all 2103
all 2104
imp 2105 1541
imp 2106 89
imp 2107 89
imp 239 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
= 1557 512
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 1556 2121
imp 2122 89
imp 2123 89
imp 2116 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 945 2129
imp 2085 2130
imp 2131 89
imp 1508 2132
imp 2133 89
imp 2134 89
imp 2081 2135
imp 2136 89
imp 2080 396
= 398 0
imp 2139 396
= 307 312
imp 2141 89
all 2142
imp 2143 89
imp 510 2102
all 2145
all 2146
imp 2147 547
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
= 8 403
imp 2159 89
all 2160
imp 2161 89
+ 2029 1
= 2163 512
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 2170 89
imp 2158 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2144 2176
imp 2085 2177
imp 2178 89
imp 2140 2179
imp 2180 89
imp 2181 89
imp 2138 2182
imp 2183 89
+ 398 1
= 2185 17
imp 2186 89
all 2187
imp 2188 89
= 1501 5
imp 2189 2190
= 25 398
imp 2192 89
all 2193
imp 2194 89
imp 2195 191
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 1788
imp 2184 2200
imp 2137 2201
imp 2075 2202
imp 2056 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
= 259 0
imp 2213 1507
= 307 398
imp 2215 89
all 2216
imp 2217 89
= 7 312
imp 2219 89
all 2220
imp 2221 89
* 398 127
+ 2223 1
= 2224 259
imp 2225 89
imp 2222 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2218 2231
imp 2232 89
imp 2214 2233
imp 2234 89
= 2185 51
imp 2236 89
all 2237
imp 2238 89
imp 2239 505
= 224 398
imp 2241 89
all 2242
imp 2243 89
v n11
* 5 2245
s 2246
+ 2247 1
= 2248 265
imp 2249 89
all 2250
imp 2251 89
+ 270 2246
= 127 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 258 2260
imp 1445 2261
all 2262
all 2263
imp 2264 1541
imp 2265 89
imp 2266 89
imp 239 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 1557 313
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 1556 2280
imp 2281 89
imp 2282 89
imp 2275 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 945 2288
imp 2244 2289
imp 2290 89
imp 1508 2291
imp 2292 89
imp 2293 89
imp 2240 2294
imp 2295 89
imp 2239 396
imp 2057 396
imp 510 2261
all 2299
all 2300
imp 2301 547
imp 2302 89
imp 2303 89
imp 239 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 8 398
imp 2313 89
all 2314
imp 2315 89
+ 748 1
= 2317 313
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 2324 89
imp 2312 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 1487 2330
imp 2244 2331
imp 2332 89
imp 2298 2333
imp 2334 89
imp 2335 89
imp 2297 2336
imp 2337 89
imp 390 308
imp 1597 89
imp 2339 2340
imp 2341 89
imp 2342 1788
imp 2338 2343
imp 2296 2344
imp 2235 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
= 1501 127
imp 2353 89
all 2354
imp 2355 89
imp 2057 505
+ 1403 1
= 2358 127
imp 2359 89
imp 2062 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 1487 2365
imp 2366 89
imp 2357 2367
imp 2368 89
imp 1505 396
imp 1507 396
imp 510 1525
all 2372
all 2373
imp 2374 547
imp 2375 89
imp 2376 89
imp 239 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 1565
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 945 2390
imp 1500 2391
imp 2392 89
imp 2371 2393
imp 2394 89
imp 2395 89
imp 2370 2396
imp 2397 89
imp 1505 191
imp 402 1525
all 2400
all 2401
imp 2402 439
imp 2403 89
imp 2404 89
imp 239 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 563 691
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 562 2418
imp 2419 89
imp 2420 89
imp 2413 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 499 2426
imp 1500 2427
imp 2428 89
imp 1629 2429
imp 2430 89
imp 2431 89
imp 2399 2432
imp 2433 89
+ 1 51
= 5 2435
imp 2434 2436
imp 2398 2437
imp 2369 2438
imp 2356 2439
imp 1500 2440
all 2441
all 2442
all 2443
all 2444
all 2445
imp 1505 89
hyp
= 563 259
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2239 191
imp 1507 191
imp 402 2261
all 2456
all 2457
imp 2458 439
imp 2459 89
imp 2460 89
imp 239 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 2283
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 945 2474
imp 2244 2475
imp 2476 89
imp 2455 2477
imp 2478 89
imp 2479 89
imp 2454 2480
imp 2481 89
imp 2482 89
all 2483
+ 312 1
= 2485 51
imp 2486 89
all 2487
imp 2488 89
imp 2489 191
= 224 312
imp 2491 89
all 2492
imp 2493 89
imp 402 2023
all 2495
all 2496
imp 2497 439
imp 2498 89
imp 2499 89
imp 239 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
= 333 404
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 454 2513
imp 2514 89
imp 2515 89
imp 2508 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 390 2521
imp 2494 2522
imp 2523 89
imp 397 2524
imp 2525 89
imp 2526 89
imp 2490 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
spec 1336 127 2448
spec 2532 17 2533
= 112 1
= 6 1
= 2185 259
imp 2537 89
all 2538
imp 2539 89
= 2485 398
imp 2541 89
all 2542
imp 2543 89
imp 2139 2057
= 7 403
imp 2546 89
all 2547
imp 2548 89
* 312 259
+ 2550 1
= 2551 398
imp 2552 89
imp 2549 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2144 2558
imp 2559 89
imp 2545 2560
imp 2561 89
imp 2489 505
imp 2213 505
imp 1445 2023
all 2565
all 2566
imp 2567 1541
imp 2568 89
imp 2569 89
imp 239 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 8 312
imp 2579 89
all 2580
imp 2581 89
= 2028 404
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2582 2587
imp 2588 89
imp 2589 89
imp 2578 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2218 2595
imp 2494 2596
imp 2597 89
imp 2564 2598
imp 2599 89
imp 2600 89
imp 2563 2601
imp 2602 89
imp 2057 191
= 2317 404
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2316 2609
imp 2610 89
imp 2611 89
imp 2508 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 1487 2617
imp 2494 2618
imp 2619 89
imp 2604 2620
imp 2621 89
imp 2622 89
imp 2490 2623
imp 2624 89
= 17 2435
imp 2625 2626
imp 2603 2627
imp 2562 2628
imp 2544 2629
imp 2494 2630
= 2076 312
imp 2632 89
all 2633
imp 2634 89
= 312 0
imp 2636 2213
= 307 403
imp 2638 89
all 2639
imp 2640 89
= 7 511
imp 2642 89
all 2643
imp 2644 89
* 403 398
+ 2646 1
= 2647 312
imp 2648 89
imp 2645 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2641 2654
imp 2655 89
imp 2637 2656
imp 2657 89
imp 2080 191
imp 2213 191
imp 402 2102
all 2661
all 2662
imp 2663 439
imp 2664 89
imp 2665 89
imp 239 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
= 2028 512
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2582 2679
imp 2680 89
imp 2681 89
imp 2674 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2218 2687
imp 2085 2688
imp 2689 89
imp 2660 2690
imp 2691 89
imp 2692 89
imp 2659 2693
imp 2694 89
imp 2695 2436
imp 2184 2696
imp 2658 2697
imp 2635 2698
imp 2085 2699
all 2700
= 224 511
imp 2702 89
all 2703
imp 2704 89
+ 511 1
= 2706 403
imp 2707 89
all 2708
imp 2709 89
= 403 0
imp 2711 505
= 307 511
imp 2713 89
all 2714
imp 2715 89
= 7 1509
imp 2717 89
all 2718
imp 2719 89
* 511 112
+ 2721 1
= 2722 403
imp 2723 89
imp 2720 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2716 2729
imp 2730 89
imp 2712 2731
imp 2732 89
= 2706 51
imp 2734 89
all 2735
imp 2736 89
imp 2737 396
imp 2636 396
v n14
* 5 2740
s 2741
+ 2742 1
= 2743 265
imp 2744 89
all 2745
imp 2746 89
+ 270 2741
= 127 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
imp 258 2755
imp 510 2756
all 2757
all 2758
imp 2759 547
imp 2760 89
imp 2761 89
imp 239 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 8 511
imp 2771 89
all 2772
imp 2773 89
s 511
+ 2775 1
= 2776 1510
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2770 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2641 2789
imp 2705 2790
imp 2791 89
imp 2739 2792
imp 2793 89
imp 2794 89
imp 2738 2795
imp 2796 89
imp 2737 191
imp 402 2756
all 2799
all 2800
imp 2801 439
imp 2802 89
imp 2803 89
imp 239 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 563 1510
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 562 2817
imp 2818 89
imp 2819 89
imp 2812 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 499 2825
imp 2705 2826
imp 2827 89
imp 1629 2828
imp 2829 89
imp 2830 89
imp 2798 2831
imp 2832 89
imp 2833 2436
imp 2797 2834
imp 2733 2835
imp 2710 2836
imp 2705 2837
all 2838
all 2839
= 224 1509
imp 2841 89
all 2842
imp 2843 89
+ 1509 1
= 2845 127
imp 2846 89
all 2847
imp 2848 89
= 511 0
imp 2850 505
= 307 1509
imp 2852 89
all 2853
imp 2854 89
= 7 2245
imp 2856 89
all 2857
imp 2858 89
* 1509 112
+ 2860 1
= 2861 127
imp 2862 89
imp 2859 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2855 2868
imp 2869 89
imp 2851 2870
imp 2871 89
= 2845 51
imp 2873 89
all 2874
imp 2875 89
imp 2876 396
v n15
* 5 2878
s 2879
+ 2880 1
= 2881 265
imp 2882 89
all 2883
imp 2884 89
+ 270 2879
= 127 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2885 2891
imp 2892 89
imp 258 2893
imp 510 2894
all 2895
all 2896
imp 2897 547
imp 2898 89
imp 2899 89
imp 239 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
= 1557 2246
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 1556 2913
imp 2914 89
imp 2915 89
imp 2908 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 945 2921
imp 2844 2922
imp 2923 89
imp 2371 2924
imp 2925 89
imp 2926 89
imp 2877 2927
imp 2928 89
imp 2876 191
imp 402 2894
all 2931
all 2932
imp 2933 439
imp 2934 89
imp 2935 89
imp 239 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
= 563 2246
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 562 2949
imp 2950 89
imp 2951 89
imp 2944 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 499 2957
imp 2844 2958
imp 2959 89
imp 1629 2960
imp 2961 89
imp 2962 89
imp 2930 2963
imp 2964 89
imp 2965 2436
imp 2929 2966
imp 2872 2967
imp 2849 2968
imp 2844 2969
all 2970
all 2971
all 2972
spec 2445 259 2448
spec 2973 127 2974
spec 2840 112 2975
spec 2701 5 2976
spec 2631 1 2977
mp 2244 2978 2448
= 1557 398
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
= 2317 5
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2989 2316
spec 490 127 2448
spec 2990 259 2991
mp 2984 2992 2448
mp 2540 2979 2993
mp 2235 2994 2448
mp 2338 2995 2448
mp 2482 2996 2448
refl 5
law 2998
subst 1748 5 2435 2997 2999
+ 5 51
= 1 3001
spec 15 1 2448
spec 14 51 3003
refl 2435
law 3005
subst 3002 2435 307 3004 3006
= 3001 1
+ 1 0
s 3009
+ 5 0
s 3011
= 3012 193
add0 1
law 3014
refl 3010
law 3016
subst 3013 3009 1 3015 3017
addS 1 0
law 3019
subst 3008 3010 193 3018 3020
subst 3002 2435 193 3021 3006
subst 2536 2435 307 3004 3022
subst 2536 307 2435 3007 3023
subst 2536 2435 5 3000 3024
imp 2239 1658
= 1219 0
imp 3027 1658
* 127 398
= 307 3029
imp 3030 89
all 3031
imp 3032 89
imp 752 2261
all 3034
all 3035
imp 3036 772
imp 3037 89
imp 3038 89
imp 239 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
* 259 312
= 8 3048
imp 3049 89
all 3050
imp 3051 89
s 3048
+ 3053 1
= 3054 313
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
imp 3061 89
imp 3047 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3033 3067
imp 2244 3068
imp 3069 89
imp 3028 3070
imp 3071 89
imp 3072 89
imp 3026 3073
imp 3074 89
imp 3027 505
imp 2275 3062
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3033 3081
imp 2244 3082
imp 3083 89
imp 3076 3084
imp 3085 89
imp 3086 89
imp 2240 3087
imp 3088 89
imp 2489 1507
= 3029 0
imp 3091 1507
= 307 3048
imp 3093 89
all 3094
imp 3095 89
= 169 511
imp 3097 89
all 3098
imp 3099 89
imp 3100 2023
all 3101
all 3102
* 2027 5
s 3104
= 333 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 112
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3118 89
imp 3103 3119
imp 3120 89
imp 3121 89
imp 239 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
* 398 403
= 8 3131
imp 3132 89
all 3133
imp 3134 89
s 3131
+ 3136 1
= 3137 404
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 89
imp 3130 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3096 3150
imp 2494 3151
imp 3152 89
imp 3092 3153
imp 3154 89
imp 3155 89
imp 3090 3156
imp 3157 89
imp 3091 191
imp 2508 3145
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3096 3164
imp 2494 3165
imp 3166 89
imp 3159 3167
imp 3168 89
imp 3169 89
imp 2490 3170
imp 3171 89
imp 3172 2535
imp 3158 3173
= 3048 0
imp 3175 396
= 307 3131
imp 3177 89
all 3178
imp 3179 89
* 312 511
= 8 3181
imp 3182 89
all 3183
imp 3184 89
s 3181
+ 3186 1
= 3187 512
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 2158 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3180 3200
imp 2085 3201
imp 3202 89
imp 3176 3203
imp 3204 89
imp 3205 89
imp 2138 3206
imp 3207 89
imp 3175 191
imp 2674 3195
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3180 3214
imp 2085 3215
imp 3216 89
imp 3209 3217
imp 3218 89
imp 3219 89
imp 2659 3220
imp 3221 89
imp 3222 104
imp 3208 3223
all 3224
imp 2770 2820
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 499 3230
imp 2705 3231
imp 3232 89
imp 506 3233
imp 3234 89
imp 3235 89
imp 2738 3236
imp 3237 89
imp 2833 104
imp 3238 3239
all 3240
all 3241
spec 1647 259 2448
spec 3242 1219 3243
spec 3225 17 3244
spec 3174 193 3245
mp 3089 3246 2448
imp 2489 1658
imp 3091 1658
imp 752 2023
all 3250
all 3251
imp 3252 772
imp 3253 89
imp 3254 89
imp 239 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 3145
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3096 3268
imp 2494 3269
imp 3270 89
imp 3249 3271
imp 3272 89
imp 3273 89
imp 3248 3274
imp 3275 89
imp 2625 3276
imp 1487 3277
imp 2494 3278
= 333 512
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 454 3284
imp 3285 89
imp 3286 89
imp 2674 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 390 3292
imp 2085 3293
imp 3294 89
imp 397 3295
imp 3296 89
imp 3297 89
imp 2659 3298
imp 3299 89
imp 2080 1658
= 313 0
imp 3302 1658
* 17 403
= 307 3304
imp 3305 89
all 3306
imp 3307 89
imp 752 2102
all 3309
all 3310
imp 3311 772
imp 3312 89
imp 3313 89
imp 239 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
* 112 511
= 8 3323
imp 3324 89
all 3325
imp 3326 89
s 3323
+ 3328 1
= 3329 512
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
imp 3336 89
imp 3322 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3308 3342
imp 2085 3343
imp 3344 89
imp 3303 3345
imp 3346 89
imp 3347 89
imp 3301 3348
imp 3349 89
imp 3300 3350
imp 390 3351
imp 2085 3352
all 3353
spec 1713 259 2448
spec 3354 112 3355
spec 3279 1 3356
mp 2244 3357 2448
* 398 51
+ 3359 1
= 3360 259
imp 3361 89
all 3362
imp 3363 89
imp 945 3364
imp 3364 945
imp 3366 89
imp 3365 3367
* 312 5
+ 3369 1
= 3370 398
imp 3371 89
all 3372
imp 3373 89
imp 1556 3374
imp 3374 1556
imp 3376 89
imp 3375 3377
imp 3378 89
imp 2562 3379
imp 2144 3380
* 403 17
+ 3382 1
= 3383 312
imp 3384 89
imp 2645 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 2641 3390
imp 3391 89
imp 2739 3392
imp 3393 89
* 403 5
+ 3395 1
= 3396 312
imp 3397 89
all 3398
imp 3399 89
imp 204 3400
imp 3400 204
imp 3402 89
imp 3401 3403
imp 3404 89
imp 3394 3405
imp 2641 3406
all 3407
= 1804 403
imp 3409 89
imp 1803 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 499 3415
imp 3416 89
imp 506 3417
imp 3418 89
= 1861 403
imp 3420 89
all 3421
imp 3422 89
imp 204 3423
imp 3423 204
imp 3425 89
imp 3424 3426
imp 3427 89
imp 3419 3428
imp 499 3429
all 3430
all 3431
spec 1875 127 2448
spec 3432 259 3433
spec 3408 112 3434
spec 3381 51 3435
= 307 223
imp 3437 89
all 3438
imp 3439 89
imp 1253 311
imp 3440 3441
imp 108 311
imp 390 3443
all 3444
spec 125 51 2448
spec 3445 223 3446
spec 3442 259 3447
spec 102 51 2448
mp 3440 3448 3449
mp 2244 3450 2448
mp 2218 3436 3451
mp 2235 3452 2448
mp 3366 2448 2448
intro 3454
intro 3455
mp 3368 3453 3456
intro 3457
dne 3458
* 259 51
= 1 3359
spec 53 259 2448
refl 3460
law 3463
subst 3461 3460 259 3462 3464
subst 2316 259 3460 3465 2993
mp 3364 3459 3466
mp 945 3358 3467
mp 2482 3468 2448
mp 3075 3247 3469
subst 2535 193 5 3025 3470
mp 37 2448 3471
intro 3472
gen 3473
mp 2484 2534 3474
intro 3475
dne 3476
mp 104 2448 3477
intro 3478
= 1 5
imp 1505 300
imp 1507 300
imp 243 1525
all 3483
all 3484
imp 3485 346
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
imp 3496 1565
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 945 3501
imp 1500 3502
imp 3503 89
imp 3482 3504
imp 3505 89
imp 3506 89
imp 3481 3507
imp 3508 89
imp 2413 1565
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 945 3514
imp 1500 3515
imp 3516 89
imp 2455 3517
imp 3518 89
imp 3519 89
imp 2399 3520
imp 3521 89
imp 2469 2325
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 1487 3527
imp 2244 3528
imp 3529 89
imp 2604 3530
imp 3531 89
imp 3532 89
imp 2454 3533
imp 3534 89
imp 3535 104
imp 2338 3536
imp 2489 396
imp 2213 396
imp 510 2023
all 3540
all 3541
imp 3542 547
imp 3543 89
imp 3544 89
imp 239 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2590
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 2218 3558
imp 2494 3559
imp 3560 89
imp 3539 3561
imp 3562 89
imp 3563 89
imp 3538 3564
imp 3565 89
imp 2508 2590
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 2218 3571
imp 2494 3572
imp 3573 89
imp 2660 3574
imp 3575 89
imp 3576 89
imp 2490 3577
imp 3578 89
imp 3579 104
imp 3566 3580
all 3581
= 563 512
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 562 3587
imp 3588 89
imp 3589 89
imp 2158 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 499 3595
imp 2085 3596
imp 3597 89
imp 506 3598
imp 3599 89
imp 3600 89
imp 2138 3601
imp 3602 89
imp 2674 3590
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 499 3608
imp 2085 3609
imp 3610 89
imp 1629 3611
imp 3612 89
imp 3613 89
imp 2659 3614
imp 3615 89
imp 3616 104
imp 3603 3617
all 3618
all 3619
spec 1647 127 2448
spec 3620 112 3621
spec 3582 1 3622
spec 3537 0 3623
mp 3522 3624 2448
imp 2239 300
imp 243 2261
all 3627
all 3628
imp 3629 346
imp 3630 89
imp 3631 89
imp 239 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
= 169 313
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 204 3645
imp 3646 89
imp 3647 89
imp 3640 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 311 3653
imp 2244 3654
imp 3655 89
imp 302 3656
imp 3657 89
imp 3658 89
imp 3626 3659
imp 3660 89
imp 2062 3661
spec 381 127 2448
spec 3662 112 3663
mp 2452 3664 2448
mp 3509 3625 3665
refl 1
law 3667
subst 3480 1 0 3666 3668
* 17 127
= 3670 0
imp 3671 300
= 307 1219
imp 3673 89
all 3674
imp 3675 89
= 8 3029
imp 3677 89
all 3678
imp 3679 89
s 3029
+ 3681 1
= 3682 691
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3496 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3676 3695
imp 1500 3696
imp 3697 89
imp 3672 3698
imp 3699 89
imp 3700 89
imp 3481 3701
imp 3702 89
imp 3671 396
imp 2385 3690
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3676 3709
imp 1500 3710
imp 3711 89
imp 3704 3712
imp 3713 89
imp 3714 89
imp 2370 3715
imp 3716 89
imp 3027 191
imp 2469 3062
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3033 3723
imp 2244 3724
imp 3725 89
imp 3718 3726
imp 3727 89
imp 3728 89
imp 2454 3729
imp 3730 89
imp 3731 1788
imp 3089 3732
imp 3091 396
imp 3553 3145
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3096 3739
imp 2494 3740
imp 3741 89
imp 3734 3742
imp 3743 89
imp 3744 89
imp 3538 3745
imp 3746 89
imp 3172 104
imp 3747 3748
all 3749
spec 3620 3670 3621
spec 3750 5 3751
spec 3733 0 3752
mp 3717 3753 2448
= 1221 259
imp 3755 89
all 3756
imp 3757 89
spec 3662 3670 3663
= 1221 423
imp 3760 89
all 3761
imp 3762 89
= 3682 531
imp 3764 89
all 3765
imp 3766 89
= 1557 5
imp 3768 89
all 3769
imp 3770 89
= 3682 5
imp 3772 89
all 3773
imp 3774 89
imp 3771 3775
imp 3767 3776
= 3054 17
imp 3778 89
all 3779
imp 3780 89
= 3054 5
imp 3782 89
all 3783
imp 3784 89
imp 108 3785
imp 3781 3786
all 3787
s 3670
spec 125 3789 2448
spec 3788 332 3790
spec 3777 127 3791
+ 1219 1
= 3793 127
imp 3794 89
all 3795
imp 3796 89
+ 3029 1
= 3798 5
imp 3799 89
all 3800
imp 3801 89
= 3682 6
imp 3803 89
all 3804
imp 3805 89
imp 3802 3806
spec 175 3670 2448
spec 3807 112 3808
all 2360
imp 3810 89
= 3793 1403
imp 3812 89
all 3813
imp 3814 89
= 3798 2223
imp 3816 89
all 3817
imp 3818 89
= 2224 5
imp 3820 89
all 3821
imp 3822 89
imp 3823 3802
imp 3819 3824
+ 3048 1
= 3826 17
imp 3827 89
all 3828
imp 3829 89
= 3826 5
imp 3831 89
all 3832
imp 3833 89
imp 108 3834
imp 3830 3835
all 3836
spec 125 3670 2448
spec 3837 146 3838
spec 3825 112 3839
= 3670 146
= 1219 1
imp 3842 3802
spec 110 3670 2448
spec 3843 146 3844
= 1 1403
* 259 1
* 1 259
= 3847 3848
spec 66 127 2448
spec 3849 17 3850
refl 146
law 3852
subst 3846 146 3670 3851 3853
mp 3841 3845 3854
mp 3815 3840 3855
= 128 127
imp 3857 89
all 3858
imp 3859 89
all 2226
imp 3861 89
imp 2190 89
all 3863
imp 3864 89
imp 3865 3823
imp 3862 3866
= 2551 17
imp 3868 89
all 3869
imp 3870 89
= 2551 5
imp 3872 89
all 3873
imp 3874 89
imp 108 3875
imp 3871 3876
all 3877
spec 125 146 2448
spec 3878 112 3879
spec 3867 112 3880
* 398 5
+ 3882 1
= 3883 259
imp 3884 89
imp 2222 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 2218 3890
imp 3891 89
imp 2660 3892
imp 3893 89
all 3885
imp 3895 89
imp 3894 3896
= 1715 398
imp 3898 89
imp 1000 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 390 3904
imp 3905 89
imp 397 3906
imp 3907 89
all 3899
imp 3909 89
imp 3908 3910
all 3911
spec 1837 112 2448
spec 3912 127 3913
spec 3897 17 3914
mp 2369 3915 2448
mp 3811 3881 3916
= 112 112
= 127 1
imp 3919 3865
spec 110 112 2448
spec 3920 112 3921
refl 112
law 3923
mp 3918 3922 3924
mp 3860 3917 3925
mp 3811 3856 3926
mp 3797 3809 3927
mp 3763 3792 3928
mp 2452 3929 2448
mp 3758 3759 3930
mp 3703 3754 3931
subst 1788 0 1 3669 3932
mp 104 2448 3933
intro 3934
mp 2453 3479 3935
intro 3936
dne 3937
intro 3938
= 2185 5
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3944 2062
spec 221 127 2448
spec 3945 51 3946
mp 2447 3947 2448
mp 1500 3939 3948
mp 104 2448 3949
intro 3950
imp 3535 191
imp 2239 3952
imp 2529 191
imp 2489 3954
all 3955
spec 1626 127 2448
spec 3956 112 3957
spec 3953 1 3958
mp 1505 3959 2448
mp 3522 3960 2448
subst 3480 1 0 3961 3668
imp 3731 191
imp 2239 3963
spec 3956 3670 3957
spec 3964 5 3965
mp 1505 3966 2448
mp 3717 3967 2448
subst 1788 0 1 3962 3968
mp 104 2448 3969
intro 3970
mp 2447 3951 3971
intro 3972
dne 3973
intro 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
intro 3982
imp 499 387
imp 395 89
imp 3984 3985
imp 3986 89
imp 3987 89
all 3988
= 25 127
imp 3990 89
all 3991
imp 3992 89
imp 3993 451
= 128 17
imp 3995 89
all 3996
imp 3997 89
imp 3998 191
imp 3999 89
imp 3994 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
spec 1885 5 2448
spec 4005 51 4006
= 17 3001
+ 51 5
= 4009 1
+ 17 51
= 1 4011
= 25 42
spec 15 5 2448
spec 4013 51 4014
refl 3001
law 4016
subst 4012 3001 4009 4015 4017
= 4009 307
imp 2275 2325
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 1487 4024
imp 2244 4025
imp 4026 89
imp 2357 4027
imp 4028 89
imp 4029 89
imp 2240 4030
imp 4031 89
imp 2312 2283
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 945 4037
imp 2244 4038
imp 4039 89
imp 2371 4040
imp 4041 89
imp 4042 89
imp 2297 4043
imp 4044 89
imp 2578 2612
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 1487 4050
imp 2494 4051
imp 4052 89
imp 2357 4053
imp 4054 89
imp 4055 89
imp 2563 4056
imp 4057 89
imp 3130 2590
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 2218 4063
imp 2494 4064
imp 4065 89
imp 2214 4066
imp 4067 89
imp 4068 89
imp 3090 4069
imp 4070 89
imp 945 496
imp 1628 89
imp 4072 4073
imp 4074 89
imp 4075 1788
imp 4071 4076
imp 4058 4077
imp 2562 4078
imp 2080 1507
imp 3100 2102
all 4081
all 4082
imp 4083 3119
imp 4084 89
imp 4085 89
imp 239 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 2682
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 2218 4099
imp 2085 4100
imp 4101 89
imp 2214 4102
imp 4103 89
imp 4104 89
imp 4080 4105
imp 4106 89
imp 2342 2535
imp 2184 4108
imp 4107 4109
imp 2658 4110
all 4111
imp 2711 2139
* 511 312
+ 4114 1
= 4115 403
imp 4116 89
imp 2720 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 2716 4122
imp 4123 89
imp 4113 4124
imp 4125 89
imp 2737 505
imp 2139 505
imp 1445 2756
all 4129
all 4130
imp 4131 1541
imp 4132 89
imp 4133 89
imp 239 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 2163 1510
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 2162 4147
imp 4148 89
imp 4149 89
imp 4142 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 2144 4155
imp 2705 4156
imp 4157 89
imp 4128 4158
imp 4159 89
imp 4160 89
imp 4127 4161
imp 4162 89
imp 2797 2343
imp 4163 4164
imp 4126 4165
all 4166
all 4167
imp 2850 1507
* 1509 127
+ 4170 1
= 4171 511
imp 4172 89
imp 2859 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 2855 4178
imp 4179 89
imp 4169 4180
imp 4181 89
imp 2876 505
imp 1445 2894
all 4184
all 4185
imp 4186 1541
imp 4187 89
imp 4188 89
imp 239 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 2916
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 945 4202
imp 2844 4203
imp 4204 89
imp 1508 4205
imp 4206 89
imp 4207 89
imp 4183 4208
imp 4209 89
imp 2711 396
= 8 1509
imp 4212 89
all 4213
imp 4214 89
s 1509
+ 4216 1
= 4217 2246
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
imp 4224 89
imp 2908 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 2716 4230
imp 2844 4231
imp 4232 89
imp 4211 4233
imp 4234 89
imp 4235 89
imp 2877 4236
imp 4237 89
imp 4238 2343
imp 4210 4239
imp 4182 4240
all 4241
all 4242
all 4243
= 1509 0
imp 4245 1507
= 307 2245
imp 4247 89
all 4248
imp 4249 89
= 7 2007
imp 4251 89
all 4252
imp 4253 89
* 2245 127
+ 4255 1
= 4256 259
imp 4257 89
imp 4254 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4250 4263
imp 4264 89
imp 4246 4265
imp 4266 89
+ 2245 1
= 4268 51
imp 4269 89
all 4270
imp 4271 89
imp 4272 505
= 224 2245
imp 4274 89
all 4275
imp 4276 89
v n16
* 5 4278
s 4279
+ 4280 1
= 4281 265
imp 4282 89
all 4283
imp 4284 89
+ 270 4279
= 127 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 258 4293
imp 1445 4294
all 4295
all 4296
imp 4297 1541
imp 4298 89
imp 4299 89
imp 239 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
= 1557 2008
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 1556 4313
imp 4314 89
imp 4315 89
imp 4308 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 945 4321
imp 4277 4322
imp 4323 89
imp 1508 4324
imp 4325 89
imp 4326 89
imp 4273 4327
imp 4328 89
imp 4272 396
imp 510 4294
all 4331
all 4332
imp 4333 547
imp 4334 89
imp 4335 89
imp 239 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
= 2317 2008
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 2316 4349
imp 4350 89
imp 4351 89
imp 4344 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 1487 4357
imp 4277 4358
imp 4359 89
imp 2298 4360
imp 4361 89
imp 4362 89
imp 4330 4363
imp 4364 89
imp 4365 2343
imp 4329 4366
imp 4267 4367
all 4368
all 4369
all 4370
all 4371
spec 2351 259 2448
spec 4372 127 4373
spec 4244 112 4374
spec 4168 5 4375
spec 4112 17 4376
spec 4079 1 4377
mp 2235 4378 2448
mp 4045 4379 2448
mp 4032 4380 2448
mp 3987 4381 2448
subst 1748 5 1 4382 2999
refl 307
law 4384
subst 4019 1 5 4383 4385
subst 4010 4009 3001 4018 4386
= 1 4009
mp 3984 2448 2448
intro 4389
intro 4390
mp 3986 2448 4391
intro 4392
dne 4393
imp 3579 311
imp 2544 4395
imp 2494 4396
= 2076 17
imp 4398 89
all 4399
imp 4400 89
imp 3300 311
imp 4401 4402
imp 2085 4403
all 4404
spec 1926 259 2448
spec 4405 127 4406
spec 4397 17 4407
mp 2244 4408 2448
mp 2540 4409 2448
mp 4032 4410 2448
mp 499 4394 4411
subst 4388 307 17 4412 4385
subst 2535 307 3001 4387 4413
mp 4008 2448 4414
intro 4415
gen 4416
mp 3989 4007 4417
intro 4418
dne 4419
intro 4420
intro 4421
intro 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
gen 4429
mp 2446 3983 4430
intro 4431
imp 1890 1525
all 4433
all 4434
= 2163 1895
imp 4436 89
all 4437
imp 4438 89
+ 1900 403
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 4435 4448
imp 4449 89
imp 4450 89
imp 239 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 1890 2261
all 4460
all 4461
= 2776 1895
imp 4463 89
all 4464
imp 4465 89
+ 1900 511
= 17 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4466 4472
imp 4473 89
imp 4474 89
imp 4462 4475
imp 4476 89
imp 4477 89
imp 239 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 3130 2612
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 1487 4491
imp 2494 4492
imp 4493 89
imp 2058 4494
imp 4495 89
imp 4496 89
imp 3090 4497
imp 4498 89
imp 3987 2535
imp 2603 4500
imp 4499 4501
imp 2562 4502
imp 4486 4503
imp 1890 2023
all 4505
all 4506
= 4217 1895
imp 4508 89
all 4509
imp 4510 89
+ 1900 1509
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 4507 4520
imp 4521 89
imp 4522 89
imp 239 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 2080 2057
imp 2213 2057
imp 2006 2102
all 4534
all 4535
= 333 2031
imp 4537 89
all 4538
imp 4539 89
+ 2036 112
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 89
imp 4536 4549
imp 4550 89
imp 4551 89
imp 239 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 2682
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 2218 4565
imp 2085 4566
imp 4567 89
imp 4533 4568
imp 4569 89
imp 4570 89
imp 4532 4571
imp 4572 89
imp 2342 3919
imp 2184 4574
imp 4573 4575
imp 2658 4576
imp 4531 4577
all 4578
imp 1890 2102
all 4580
all 4581
s 2245
+ 4583 1
= 4584 1895
imp 4585 89
all 4586
imp 4587 89
+ 1900 2245
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
imp 4596 89
imp 4582 4597
imp 4598 89
imp 4599 89
imp 239 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 4166
all 4609
all 4610
imp 1890 2756
all 4612
all 4613
s 2007
+ 4615 1
= 4616 1895
imp 4617 89
all 4618
imp 4619 89
+ 1900 2007
= 17 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
imp 4628 89
imp 4614 4629
imp 4630 89
imp 4631 89
imp 239 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 4241
all 4641
all 4642
all 4643
imp 1890 2894
all 4645
all 4646
= 2028 1895
imp 4648 89
all 4649
imp 4650 89
+ 1900 312
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
imp 4659 89
imp 4647 4660
imp 4661 89
imp 4662 89
imp 239 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
= 2064 1509
imp 4672 89
imp 2062 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 1487 4678
imp 4679 89
imp 2058 4680
imp 4681 89
imp 2850 396
= 8 2245
imp 4684 89
all 4685
imp 4686 89
= 4584 2008
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4687 4692
imp 4693 89
imp 4694 89
imp 4344 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 2855 4700
imp 4277 4701
imp 4702 89
imp 4683 4703
imp 4704 89
imp 4705 89
imp 4330 4706
imp 4707 89
imp 4708 2343
imp 4329 4709
imp 4682 4710
imp 4671 4711
all 4712
all 4713
all 4714
all 4715
imp 2006 4294
all 4717
all 4718
imp 4719 2045
imp 4720 89
imp 4721 89
imp 239 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
= 2064 2245
imp 4731 89
imp 2062 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 1487 4737
imp 4738 89
imp 2058 4739
imp 4740 89
+ 2007 1
= 4742 51
imp 4743 89
all 4744
imp 4745 89
imp 4746 505
= 224 2007
imp 4748 89
all 4749
imp 4750 89
v n17
* 5 4752
s 4753
+ 4754 1
= 4755 265
imp 4756 89
all 4757
imp 4758 89
+ 270 4753
= 127 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 258 4767
imp 1445 4768
all 4769
all 4770
imp 4771 1541
imp 4772 89
imp 4773 89
imp 239 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
= 1557 2087
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 1556 4787
imp 4788 89
imp 4789 89
imp 4782 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 945 4795
imp 4751 4796
imp 4797 89
imp 1508 4798
imp 4799 89
imp 4800 89
imp 4747 4801
imp 4802 89
imp 4746 396
imp 4245 396
imp 510 4768
all 4806
all 4807
imp 4808 547
imp 4809 89
imp 4810 89
imp 239 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
= 8 2007
imp 4820 89
all 4821
imp 4822 89
= 4616 2087
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4823 4828
imp 4829 89
imp 4830 89
imp 4819 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4250 4836
imp 4751 4837
imp 4838 89
imp 4805 4839
imp 4840 89
imp 4841 89
imp 4804 4842
imp 4843 89
imp 4844 2200
imp 4803 4845
imp 4741 4846
imp 4730 4847
all 4848
all 4849
all 4850
all 4851
all 4852
imp 2006 4768
all 4854
all 4855
imp 4856 2045
imp 4857 89
imp 4858 89
imp 239 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
+ 2086 1
= 4868 51
imp 4869 89
all 4870
imp 4871 89
imp 4872 505
= 224 2086
imp 4874 89
all 4875
imp 4876 89
v n18
* 5 4878
s 4879
+ 4880 1
= 4881 265
imp 4882 89
all 4883
imp 4884 89
+ 270 4879
= 127 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4885 4891
imp 4892 89
imp 258 4893
imp 1445 4894
all 4895
all 4896
imp 4897 1541
imp 4898 89
imp 4899 89
imp 239 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
= 1557 2741
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 1556 4913
imp 4914 89
imp 4915 89
imp 4908 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 945 4921
imp 4877 4922
imp 4923 89
imp 1508 4924
imp 4925 89
imp 4926 89
imp 4873 4927
imp 4928 89
imp 4872 396
imp 510 4894
all 4931
all 4932
imp 4933 547
imp 4934 89
imp 4935 89
imp 239 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 2163 2741
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 2162 4949
imp 4950 89
imp 4951 89
imp 4944 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 2144 4957
imp 4877 4958
imp 4959 89
imp 2140 4960
imp 4961 89
imp 4962 89
imp 4930 4963
imp 4964 89
imp 4965 2200
imp 4929 4966
imp 2075 4967
imp 4867 4968
all 4969
all 4970
all 4971
all 4972
all 4973
all 4974
spec 2211 259 2448
spec 4975 127 4976
spec 4853 51 4977
spec 4716 259 4978
spec 4644 112 4979
spec 4611 17 4980
spec 4579 5 4981
spec 4504 1 4982
spec 1920 259 2448
mp 4459 4983 4984
mp 2235 4985 2448
mp 2296 4986 2448
mp 2338 4987 2448
mp 2342 4988 2448
intro 4989
intro 4990
intro 4991
intro 4992
gen 4993
gen 4994
gen 4995
gen 4996
gen 4997
gen 4998
mp 2352 4432 4999
intro 5000
imp 2080 89
imp 2139 89
imp 562 2535
imp 1117 5004
spec 214 17 2448
spec 5005 1 5006
imp 505 89
imp 2116 89
all 5009
imp 2812 89
all 5011
imp 5012 89
spec 1349 312 2448
spec 5013 17 5014
+ 312 127
+ 5016 1
= 5017 112
imp 5018 89
all 5019
imp 5020 89
= 2485 112
imp 5022 89
all 5023
imp 5024 89
+ 398 5
= 5026 17
imp 5025 5027
= 113 312
imp 5029 89
all 5030
imp 5031 89
imp 5032 396
imp 5033 89
imp 5028 5034
imp 5035 89
= 2076 127
imp 5037 89
all 5038
imp 5039 89
+ 312 17
= 5041 112
imp 5040 5042
= 128 403
imp 5044 89
all 5045
imp 5046 89
imp 5047 505
imp 5048 89
imp 5043 5049
imp 5050 89
+ 403 5
+ 5052 1
= 5053 127
imp 5054 89
all 5055
imp 5056 89
imp 5057 454
imp 5051 5058
= 2706 259
imp 5060 89
all 5061
imp 5062 89
= 5052 127
imp 5063 5064
= 1501 511
imp 5066 89
all 5067
imp 5068 89
imp 5069 396
imp 5070 89
imp 5065 5071
imp 5072 89
+ 511 5
+ 5074 1
= 5075 259
imp 5076 89
all 5077
imp 5078 89
imp 5079 204
imp 5073 5080
all 5081
= 113 398
imp 5083 89
all 5084
imp 5085 89
= 18 259
imp 5086 5087
= 2185 112
imp 5089 89
all 5090
imp 5091 89
imp 5092 396
imp 5093 89
imp 5088 5094
imp 5095 89
= 159 398
imp 5097 89
all 5098
imp 5099 89
imp 5100 204
imp 5096 5101
all 5102
all 5103
spec 1946 17 2448
spec 5104 398 5105
spec 5082 5 5106
spec 5059 112 5107
mp 5036 5108 2448
= 3883 403
imp 5110 89
all 5111
imp 5112 89
+ 2245 403
= 169 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 2102
all 5119
all 5120
* 403 112
s 5122
+ 5123 1
+ 511 398
s 5125
* 5126 5
s 5127
= 5124 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5122
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 89
imp 5121 5142
imp 5143 89
imp 5144 89
imp 239 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 2636 505
imp 4142 2784
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 2641 5159
imp 2705 5160
imp 5161 89
imp 5154 5162
imp 5163 89
imp 5164 89
imp 4127 5165
imp 5166 89
imp 2876 1507
imp 2711 1507
imp 3100 2894
all 5170
all 5171
imp 5172 3119
imp 5173 89
imp 5174 89
imp 239 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 4225
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 2716 5188
imp 2844 5189
imp 5190 89
imp 5169 5191
imp 5192 89
imp 5193 89
imp 5168 5194
imp 5195 89
+ 2007 511
= 169 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 2756
all 5202
all 5203
+ 1509 312
s 5205
* 5206 5
s 5207
= 333 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 112
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5204 5222
imp 5223 89
imp 5224 89
imp 239 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
+ 403 259
+ 5234 1
= 5235 127
imp 5236 89
all 5237
imp 5238 89
imp 2774 5239
imp 5233 5240
imp 5196 5241
imp 2844 5242
imp 4272 2057
imp 2850 2057
imp 4719 4549
imp 5246 89
imp 5247 89
imp 239 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 4695
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 2855 5261
imp 4277 5262
imp 5263 89
imp 5245 5264
imp 5265 89
imp 5266 89
imp 5244 5267
imp 5268 89
= 25 259
imp 5270 89
all 5271
imp 5272 89
imp 4215 5273
imp 2944 5274
imp 5269 5275
imp 4277 5276
all 5277
+ 398 112
imp 4245 505
imp 4782 4831
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 4250 5285
imp 4751 5286
imp 5287 89
imp 5280 5288
imp 5289 89
imp 5290 89
imp 4747 5291
imp 5292 89
imp 402 4294
all 5294
all 5295
imp 5296 439
imp 5297 89
imp 5298 89
imp 239 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 4687 956
imp 5307 5308
imp 5293 5309
imp 4751 5310
all 5311
all 5312
imp 402 4768
all 5314
all 5315
imp 5316 439
imp 5317 89
imp 5318 89
imp 239 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 1948
imp 4929 5328
imp 4877 5329
all 5330
all 5331
all 5332
spec 1955 403 2448
spec 5333 312 5334
spec 5313 17 5335
spec 5278 5279 5336
spec 5243 3847 5337
mp 2705 5338 2448
mp 5167 5339 2448
imp 3100 2756
all 5341
all 5342
imp 5343 3119
imp 5344 89
imp 5345 89
imp 239 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
s 2721
+ 5355 1
= 5356 5208
imp 5357 89
all 5358
imp 5359 89
+ 5213 2721
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 5204 5369
imp 5370 89
imp 5371 89
imp 239 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5354 5380
+ 2086 398
= 169 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 2894
all 5387
all 5388
s 2860
+ 5390 1
+ 2245 127
s 5392
* 5393 5
s 5394
= 5391 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 2860
= 17 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
imp 5408 89
imp 5389 5409
imp 5410 89
imp 5411 89
imp 239 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 2944 5420
all 5421
= 169 2245
imp 5423 89
all 5424
imp 5425 89
imp 5426 2102
all 5427
all 5428
* 2775 5
s 5430
= 2163 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 403
= 17 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 89
imp 5429 5445
imp 5446 89
imp 5447 89
imp 239 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
= 169 2007
imp 5457 89
all 5458
imp 5459 89
imp 5460 2756
all 5461
all 5462
* 4216 5
s 5464
= 333 5465
imp 5466 89
all 5467
imp 5468 89
* 1 5465
+ 5470 112
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5469 5476
imp 5477 89
imp 5478 89
imp 5463 5479
imp 5480 89
imp 5481 89
imp 239 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
+ 2740 398
= 169 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 4294
all 5496
all 5497
+ 2007 127
s 5499
* 5500 5
s 5501
= 1405 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 1403
= 17 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
imp 5515 89
imp 5498 5516
imp 5517 89
imp 5518 89
imp 239 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5307 5527
all 5528
all 5529
imp 5490 5530
imp 1399 4768
all 5532
all 5533
imp 5534 1423
imp 5535 89
imp 5536 89
imp 239 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5327 5545
all 5546
all 5547
imp 2944 5548
all 5549
spec 1440 403 2448
spec 5550 398 5551
spec 5531 259 5552
mp 5456 5553 2448
spec 5422 112 5554
spec 5381 1 5555
mp 2116 5556 2448
mp 5153 5340 5557
imp 1556 5113
imp 5113 1556
imp 5560 89
imp 5559 5561
* 398 259
+ 5563 1
= 5564 403
imp 5565 89
imp 2222 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 2218 5571
imp 5572 89
imp 4533 5573
imp 5574 89
imp 2139 2213
* 312 398
+ 5577 1
= 5578 511
imp 5579 89
imp 2549 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 2144 5585
imp 5586 89
imp 5576 5587
imp 5588 89
= 3370 511
imp 5590 89
all 5591
imp 5592 89
imp 2316 5593
imp 5593 2316
imp 5595 89
imp 5594 5596
imp 5597 89
imp 5589 5598
imp 2144 5599
= 3383 1509
imp 5601 89
imp 2645 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 2641 5607
imp 5608 89
imp 2739 5609
imp 5610 89
= 3396 1509
imp 5612 89
all 5613
imp 5614 89
imp 204 5615
imp 5615 204
imp 5617 89
imp 5616 5618
imp 5619 89
imp 5611 5620
imp 2641 5621
all 5622
= 1804 2245
imp 5624 89
imp 1803 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 499 5630
imp 5631 89
imp 506 5632
imp 5633 89
= 1861 2245
imp 5635 89
all 5636
imp 5637 89
imp 204 5638
imp 5638 204
imp 5640 89
imp 5639 5641
imp 5642 89
imp 5634 5643
imp 499 5644
all 5645
all 5646
spec 1875 312 2448
spec 5647 259 5648
spec 5623 127 5649
spec 5600 1 5650
imp 5490 311
imp 2944 311
all 5653
spec 835 403 2448
spec 3442 403 3447
mp 3440 5656 3449
mp 2705 5657 2448
mp 2716 5655 5658
spec 5654 398 5659
spec 5652 259 5660
mp 5456 5661 2448
mp 2218 5651 5662
mp 5575 5663 2448
mp 5559 2448 2448
intro 5665
intro 5666
mp 5562 5664 5667
intro 5668
dne 5669
imp 2737 1507
= 2317 1510
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 2316 5676
imp 5677 89
imp 5678 89
imp 5354 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 1487 5684
imp 2705 5685
imp 5686 89
imp 2058 5687
imp 5688 89
imp 5689 89
imp 5671 5690
imp 5691 89
imp 2876 2057
imp 2006 2894
all 5694
all 5695
imp 5696 4549
imp 5697 89
imp 5698 89
imp 239 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
= 2028 2246
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 2582 5712
imp 5713 89
imp 5714 89
imp 5707 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 2218 5720
imp 2844 5721
imp 5722 89
imp 4533 5723
imp 5724 89
imp 5725 89
imp 5693 5726
imp 5727 89
= 1501 259
imp 5729 89
all 5730
imp 5731 89
imp 5354 2316
imp 5732 5733
imp 5728 5734
imp 2218 5735
imp 4272 2213
imp 5426 4294
all 5738
all 5739
= 333 5431
imp 5741 89
all 5742
imp 5743 89
+ 5436 112
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 5740 5753
imp 5754 89
imp 5755 89
imp 239 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
= 2163 2008
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 2162 5769
imp 5770 89
imp 5771 89
imp 5764 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 2144 5777
imp 4277 5778
imp 5779 89
imp 5576 5780
imp 5781 89
imp 5782 89
imp 5737 5783
imp 5784 89
imp 2944 2582
imp 2195 5786
imp 5785 5787
imp 2144 5788
all 5789
= 2776 2087
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 2774 5795
imp 5796 89
imp 5797 89
imp 4782 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 2641 5803
imp 4751 5804
imp 5805 89
imp 5154 5806
imp 5807 89
imp 5808 89
imp 4747 5809
imp 5810 89
imp 5307 2162
imp 956 5812
imp 5811 5813
imp 2641 5814
all 5815
all 5816
imp 5327 562
imp 956 5818
imp 4929 5819
imp 945 5820
all 5821
all 5822
all 5823
spec 1972 403 2448
spec 5824 127 5825
spec 5817 112 5826
spec 5790 112 5827
spec 5736 1 5828
= 0 127
imp 5830 89
= 2 259
imp 5832 89
all 5833
imp 5834 89
= 0 1
imp 5836 89
imp 5837 311
imp 97 5838
spec 210 0 2448
spec 5839 127 5840
spec 97 127 2448
mp 5835 5841 5842
imp 300 1507
= 307 1510
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 1306 5849
imp 5850 89
imp 5851 89
imp 5354 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1302 5857
imp 2705 5858
imp 5859 89
imp 5844 5860
imp 5861 89
imp 5862 89
imp 5671 5863
imp 5864 89
= 307 2246
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 1306 5870
imp 5871 89
imp 5872 89
imp 2944 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 1302 5878
imp 2844 5879
imp 5880 89
imp 1598 5881
imp 5882 89
imp 5883 89
imp 2930 5884
imp 5885 89
imp 5886 191
spec 1621 403 2448
spec 5887 112 5888
imp 191 2057
= 169 2246
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 204 5895
imp 5896 89
imp 5897 89
imp 5707 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 311 5903
imp 2844 5904
imp 5905 89
imp 5890 5906
imp 5907 89
imp 5908 89
imp 5693 5909
imp 5910 89
subst 5911 127 0 2448 2448
mp 5865 5889 5912
mp 1507 2448 5913
intro 5914
refl 0
law 5916
subst 191 0 127 2448 5917
mp 2057 5915 5918
intro 5919
mp 5831 5843 5920
mp 1487 5829 5921
mp 5692 5922 2448
spec 92 112 2448
mp 3860 5923 5924
mp 2116 5925 2448
mp 1556 5670 5926
mp 5113 5558 5927
mp 5021 5109 5928
mp 3998 2448 5929
intro 5930
gen 5931
mp 5010 5015 5932
intro 5933
dne 5934
mp 121 2448 5935
intro 5936
refl 17
law 5938
subst 1729 17 0 2448 5939
spec 97 1 2448
subst 204 0 17 5940 5941
mp 121 2448 5942
intro 5943
mp 5008 5937 5944
intro 5945
dne 5946
mp 121 5007 5947
imp 2674 89
all 5949
spec 5013 1 5014
= 113 259
imp 5952 89
all 5953
imp 5954 89
imp 2316 5955
imp 2770 5956
imp 5728 5957
imp 2844 5958
imp 2582 2195
imp 2944 5960
imp 5785 5961
imp 4277 5962
all 5963
imp 2162 956
imp 5307 5965
imp 5811 5966
imp 4751 5967
all 5968
all 5969
spec 5333 127 5334
spec 5970 112 5971
spec 5964 5 5972
spec 5959 1 5973
mp 2705 5974 2448
mp 5692 5975 2448
mp 2674 5976 2448
mp 5560 2448 2448
intro 5978
intro 5979
mp 5562 5664 5980
intro 5981
dne 5982
= 5124 533
imp 5984 89
all 5985
imp 5986 89
+ 538 5122
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 89
imp 2147 5996
imp 5997 89
imp 5998 89
imp 239 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
= 113 112
imp 6008 89
all 6009
imp 6010 89
imp 4142 2774
imp 3860 6012
imp 5196 6013
imp 2716 6014
imp 2944 4215
imp 5273 6016
imp 5269 6017
imp 2855 6018
all 6019
imp 5307 4687
imp 956 6021
imp 5293 6022
imp 4250 6023
all 6024
all 6025
spec 5824 312 5825
spec 6026 17 6027
spec 6020 17 6028
spec 6015 3847 6029
= 0 312
imp 6031 89
= 2 403
imp 6033 89
all 6034
imp 6035 89
spec 5839 312 5840
spec 97 312 2448
mp 6036 6037 6038
subst 191 0 312 2448 5917
mp 2636 2448 6040
intro 6041
mp 6032 6039 6042
mp 2641 6030 6043
mp 5167 6044 2448
spec 92 17 2448
mp 6011 6045 6046
imp 1069 2756
all 6048
all 6049
* 511 127
s 6051
+ 6052 1
* 332 5
s 6054
= 6053 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 6051
= 17 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 89
imp 6050 6069
imp 6070 89
imp 6071 89
imp 239 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
mp 5028 2448 2448
intro 6081
intro 6082
mp 5035 2448 6083
intro 6084
dne 6085
imp 5032 89
imp 1117 89
imp 6088 562
spec 206 17 2448
spec 6089 398 6090
mp 5033 2448 2448
intro 6092
intro 6093
mp 5035 2448 6094
intro 6095
dne 6096
mp 5032 6097 2448
mp 396 2448 6098
intro 6099
mp 6087 6091 6100
mp 5025 6086 6101
+ 2007 312
= 169 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 2756
all 6108
all 6109
+ 1509 259
s 6111
* 6112 5
s 6113
= 5356 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 2721
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 6127 89
imp 6110 6128
imp 6129 89
imp 6130 89
imp 239 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 2770 6139
spec 5422 5 5554
spec 6140 1 6141
mp 2674 6142 2448
subst 6080 5026 17 6102 6143
mp 6007 6047 6144
mp 5113 5983 6145
mp 1556 5977 6146
mp 3993 2448 6147
intro 6148
gen 6149
mp 5950 5951 6150
intro 6151
dne 6152
mp 454 2448 6153
intro 6154
subst 3480 1 0 2448 3668
spec 97 17 2448
subst 562 0 1 6156 6157
mp 454 2448 6158
intro 6159
mp 192 6155 6160
intro 6161
dne 6162
mp 454 5948 6163
intro 6164
= 2706 5
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6170 2645
spec 221 312 2448
spec 6171 51 6172
mp 5002 6173 2448
mp 2085 6165 6174
mp 1788 2448 6175
intro 6176
mp 2196 2448 2448
intro 6178
intro 6179
mp 2198 2448 6180
intro 6181
dne 6182
imp 300 396
= 307 512
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 1306 6189
imp 6190 89
imp 6191 89
imp 2158 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 1302 6197
imp 2085 6198
imp 6199 89
imp 6184 6200
imp 6201 89
imp 6202 89
imp 2138 6203
imp 6204 89
imp 2812 5852
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 1302 6210
imp 2705 6211
imp 6212 89
imp 1598 6213
imp 6214 89
imp 6215 89
imp 2798 6216
imp 6217 89
imp 6218 191
spec 1621 312 2448
spec 6219 5 6220
imp 191 505
= 169 1510
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 204 6227
imp 6228 89
imp 6229 89
imp 4142 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 311 6235
imp 2705 6236
imp 6237 89
imp 6222 6238
imp 6239 89
imp 6240 89
imp 4127 6241
imp 6242 89
subst 6243 398 0 2448 2448
mp 6205 6221 6244
subst 1748 5 0 6245 2999
spec 97 259 2448
subst 2582 0 5 6246 6247
mp 2195 6183 6248
subst 3480 1 0 6249 3668
imp 300 505
imp 2116 6192
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 1302 6256
imp 2085 6257
imp 6258 89
imp 6251 6259
imp 6260 89
imp 6261 89
imp 2081 6262
imp 6263 89
spec 6219 17 6220
imp 191 1507
imp 5354 6230
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 311 6271
imp 2705 6272
imp 6273 89
imp 6266 6274
imp 6275 89
imp 6276 89
imp 5671 6277
imp 6278 89
= 2064 0
imp 6280 89
imp 2062 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 1487 6286
imp 6287 89
imp 2058 6288
imp 6289 89
= 3883 0
imp 6291 89
imp 2222 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 2218 6297
imp 6298 89
imp 2660 6299
imp 6300 89
imp 6301 191
spec 2001 127 2448
spec 6302 112 6303
= 5564 5
imp 6305 89
imp 2222 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 2218 6311
imp 6312 89
imp 4533 6313
imp 6314 89
subst 6315 398 0 2448 2448
mp 6290 6304 6316
subst 6279 112 0 6317 2448
mp 6264 6265 6318
subst 2535 0 1 6250 6319
mp 1788 2448 6320
intro 6321
mp 5003 6177 6322
intro 6323
dne 6324
mp 1788 2448 6325
intro 6326
imp 2636 191
imp 2812 2784
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 2641 6333
imp 2705 6334
imp 6335 89
imp 6328 6336
imp 6337 89
imp 6338 89
imp 2798 6339
imp 6340 89
imp 6341 191
imp 2737 6342
= 333 2246
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 454 6348
imp 6349 89
imp 6350 89
imp 2944 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 390 6356
imp 2844 6357
imp 6358 89
imp 397 6359
imp 6360 89
imp 6361 89
imp 2930 6362
imp 6363 89
imp 6364 191
imp 2876 6365
all 6366
spec 1626 312 2448
spec 6367 398 6368
spec 6343 5 6369
mp 2080 6370 2448
mp 2184 6371 2448
subst 1748 5 0 6372 2999
subst 2582 0 5 6373 6247
mp 2195 6183 6374
subst 3480 1 0 6375 3668
imp 2812 5679
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 1487 6381
imp 2705 6382
imp 6383 89
imp 2604 6384
imp 6385 89
imp 6386 89
imp 2798 6387
imp 6388 89
imp 6389 191
imp 2737 6390
spec 6367 112 6368
spec 6391 17 6392
mp 2080 6393 2448
mp 2137 6394 2448
subst 2535 0 1 6376 6395
mp 1788 2448 6396
intro 6397
mp 5002 6327 6398
intro 6399
dne 6400
intro 6401
intro 6402
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
gen 6412
gen 6413
mp 2212 5001 6414
intro 6415
imp 396 300
* 17 0
+ 6418 1
= 6419 0
imp 6420 89
imp 1000 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 390 6426
imp 6427 89
imp 6417 6428
imp 6429 89
= 1804 0
imp 6431 89
imp 1803 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 499 6437
imp 6438 89
imp 506 6439
imp 6440 89
= 1861 0
imp 6442 89
imp 1803 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 499 6448
imp 6449 89
imp 1629 6450
imp 6451 89
imp 6452 104
imp 6441 6453
= 147 0
imp 6455 89
imp 1780 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 945 6461
imp 6462 89
imp 2371 6463
imp 6464 89
= 1782 0
imp 6466 89
imp 1780 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 945 6472
imp 6473 89
imp 2455 6474
imp 6475 89
imp 6476 104
imp 6465 6477
all 6478
all 6454
all 6480
spec 1987 0 2448
spec 6481 5 6482
spec 6479 1 6483
spec 6454 0 6484
mp 1999 6485 2448
intro 5917
mp 6417 2448 6487
* 5 0
+ 6489 0
= 6490 0
imp 6491 89
imp 390 6492
imp 6493 89
spec 6424 0 2448
mp 390 2448 2448
+ 6418 0
= 6497 1
+ 0 0
add0 0
law 6500
= 6497 3009
mul0 5
law 6503
refl 6490
law 6505
subst 6502 6489 0 6504 6506
subst 6498 6499 0 6501 6507
mp 6491 6496 6508
intro 6509
mp 6494 6495 6510
intro 6511
intro 6512
mp 6427 6488 6513
intro 6514
mp 6430 6486 6515
intro 6516
gen 6517
gen 6518
mp 2002 6416 6519
intro 6520
mp 1812 2448 2448
intro 6522
intro 6523
mp 1814 2448 6524
intro 6525
dne 6526
= 0 17
imp 6528 89
= 2 112
imp 6530 89
all 6531
imp 6532 89
spec 5839 17 5840
mp 6533 6534 6157
subst 191 0 17 2448 5917
mp 505 2448 6536
intro 6537
mp 6529 6535 6538
mp 499 6527 6539
= 147 259
imp 6541 89
imp 1780 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 945 6547
imp 6548 89
imp 2371 6549
mp 6548 2448 2448
intro 6551
intro 6552
mp 6550 2448 6553
intro 6554
dne 6555
= 0 112
imp 6557 89
= 2 127
imp 6559 89
all 6560
imp 6561 89
spec 5839 112 5840
spec 97 112 2448
mp 6562 6563 6564
subst 191 0 112 2448 5917
mp 1507 2448 6566
intro 6567
mp 6558 6565 6568
mp 945 6556 6569
= 112 17
imp 6571 187
+ 1771 5
= 6573 259
imp 6574 89
imp 1069 6575
imp 6576 89
= 333 398
imp 6578 89
all 6579
imp 6580 89
+ 2063 17
= 6582 398
imp 6583 89
imp 6581 6584
imp 6585 89
= 2358 398
imp 6587 89
imp 2062 6588
imp 6589 89
= 127 112
imp 6591 1789
imp 6592 89
imp 6590 6593
imp 6586 6594
= 563 312
imp 6596 89
all 6597
imp 6598 89
+ 5563 112
= 6600 312
imp 6601 89
imp 6599 6602
imp 6603 89
= 3883 312
imp 6605 89
imp 2222 6606
imp 6607 89
= 259 5
imp 2535 89
imp 6609 6610
imp 6611 89
imp 6608 6612
imp 6604 6613
all 6614
= 333 403
imp 6616 89
all 6617
imp 6618 89
+ 5577 17
= 6620 403
imp 6621 89
imp 6619 6622
imp 6623 89
= 3370 403
imp 6625 89
imp 2549 6626
imp 6627 89
= 398 5
imp 6629 1789
imp 6630 89
imp 6628 6631
imp 6624 6632
all 6633
all 6634
= 333 511
imp 6636 89
all 6637
imp 6638 89
+ 5122 17
= 6640 511
imp 6641 89
imp 6639 6642
imp 6643 89
= 3396 511
imp 6645 89
imp 2645 6646
imp 6647 89
imp 6648 1791
imp 6644 6649
all 6650
all 6651
all 6652
= 1772 1509
imp 6654 89
imp 1770 6655
imp 6656 89
= 1782 1509
imp 6658 89
imp 1780 6659
imp 6660 89
imp 6661 1791
imp 6657 6662
all 6663
all 6664
all 6665
all 6666
spec 1798 259 2448
spec 6667 127 6668
spec 6653 112 6669
spec 6635 5 6670
spec 6615 17 6671
spec 6595 1 6672
mp 6577 6673 2448
mp 6544 6674 2448
mp 6571 2448 2448
intro 6676
intro 6677
mp 6572 6675 6678
intro 6679
dne 6680
intro 6681
mp 6541 2448 2448
intro 6683
intro 6684
mp 6543 2448 6685
intro 6686
dne 6687
mp 6541 6682 6688
intro 6689
mp 1780 2448 2448
intro 6691
intro 6692
mp 6543 2448 6693
intro 6694
dne 6695
mp 1780 6690 6696
intro 6697
mp 6544 6698 2448
mp 6571 2448 6699
intro 6700
gen 6701
mp 6546 6570 6702
intro 6703
dne 6704
intro 6705
mp 1805 2448 2448
intro 6707
intro 6708
mp 1807 2448 6709
intro 6710
dne 6711
mp 1805 6706 6712
intro 6713
mp 1803 2448 2448
intro 6715
intro 6716
mp 1807 2448 6717
intro 6718
dne 6719
mp 1803 6714 6720
intro 6721
mp 1808 6722 2448
mp 37 2448 6723
intro 6724
gen 6725
mp 1810 6540 6726
intro 6727
dne 6728
mp 104 2448 6729
intro 6730
mp 1629 2448 2448
intro 6732
intro 6733
mp 1981 2448 6734
intro 6735
dne 6736
mp 505 6737 2448
subst 3480 1 0 6738 3668
mp 506 2448 2448
intro 6740
intro 6741
mp 1814 2448 6742
intro 6743
dne 6744
mp 505 6745 2448
subst 1788 0 1 6739 6746
mp 104 2448 6747
intro 6748
mp 5008 6731 6749
intro 6750
dne 6751
intro 6752
intro 6753
gen 6754
gen 6755
gen 6756
gen 6757
mp 1988 6521 6758
intro 6759
imp 2239 1507
imp 3100 2261
all 6762
all 6763
imp 6764 3119
imp 6765 89
imp 6766 89
imp 239 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 2325
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 1487 6780
imp 2244 6781
imp 6782 89
imp 2058 6783
imp 6784 89
imp 6785 89
imp 6761 6786
imp 6787 89
imp 2385 1556
imp 1931 6789
imp 6788 6790
imp 1487 6791
imp 2244 6792
imp 2489 2057
imp 2026 4549
imp 6795 89
imp 6796 89
imp 239 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 2590
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 2218 6810
imp 2494 6811
imp 6812 89
imp 4533 6813
imp 6814 89
imp 6815 89
imp 6794 6816
imp 6817 89
imp 2469 2316
imp 5273 6819
imp 6818 6820
imp 2218 6821
imp 2494 6822
all 6823
imp 2116 2171
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 2144 6829
imp 2085 6830
imp 6831 89
imp 4128 6832
imp 6833 89
imp 6834 89
imp 2081 6835
imp 6836 89
imp 2508 2582
imp 956 6838
imp 6837 6839
imp 2144 6840
imp 2085 6841
all 6842
all 6843
= 1557 1510
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 1556 6849
imp 6850 89
imp 6851 89
imp 4142 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 945 6857
imp 2705 6858
imp 6859 89
imp 1508 6860
imp 6861 89
imp 6862 89
imp 4127 6863
imp 6864 89
imp 2674 562
imp 956 6866
imp 6865 6867
imp 945 6868
imp 2705 6869
all 6870
all 6871
all 6872
spec 1965 127 2448
spec 6873 112 6874
spec 6844 17 6875
spec 6824 5 6876
spec 6793 1 6877
mp 1500 6878 3948
mp 945 6879 2448
mp 1578 6880 2448
mp 956 6881 2448
mp 1394 6882 2448
mp 562 2448 6883
intro 6884
imp 243 527
all 6886
all 6887
imp 6888 346
imp 6889 89
imp 6890 89
imp 239 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 3496 721
spec 723 127 2448
spec 6900 1 6901
imp 1069 1525
all 6903
all 6904
= 563 6055
imp 6906 89
all 6907
imp 6908 89
+ 6060 127
= 17 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 6917 89
imp 6905 6918
imp 6919 89
imp 6920 89
imp 239 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
= 25 0
imp 6930 89
all 6931
imp 6932 89
spec 1967 5 2448
spec 3953 17 3958
mp 1505 6935 2448
mp 1578 6936 2448
subst 121 17 0 6937 2448
mp 6933 6934 6938
subst 6929 5 0 6939 2448
mp 6899 6902 6940
subst 3480 1 51 6941 3668
subst 1556 51 1 6942 2448
mp 562 2448 6943
intro 6944
mp 2447 6885 6945
intro 6946
dne 6947
intro 6948
intro 6949
intro 6950
intro 6951
gen 6952
gen 6953
gen 6954
gen 6955
gen 6956
mp 1973 6760 6957
intro 6958
spec 214 1 2448
spec 213 0 6960
mp 1306 6961 2448
mp 97 6962 5941
intro 6963
gen 6964
mp 1968 6959 6965
intro 6966
imp 3535 3527
imp 1487 6968
imp 2244 6969
imp 2529 2521
imp 390 6971
imp 2494 6972
all 6973
spec 481 127 2448
spec 6974 112 6975
spec 6970 17 6976
mp 1500 6977 2448
mp 945 6978 2448
mp 1578 6979 2448
imp 108 1117
imp 3998 6981
all 6982
spec 125 5 2448
spec 6983 1 6984
spec 123 127 6985
imp 2374 1363
imp 6987 89
imp 6988 89
imp 239 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
= 128 259
imp 6998 89
all 6999
imp 7000 89
= 1557 1450
imp 7002 89
all 7003
imp 7004 89
+ 1455 259
= 17 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7005 7011
imp 7012 89
imp 7013 89
imp 2264 7014
imp 7015 89
imp 7016 89
imp 239 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 6775 121
imp 7025 7026
imp 7001 7027
imp 2144 7028
= 1501 398
imp 7030 89
all 7031
imp 7032 89
= 563 3105
imp 7034 89
all 7035
imp 7036 89
+ 3110 127
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 89
imp 3103 7046
imp 7047 89
imp 7048 89
imp 239 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 6805 108
imp 7057 7058
imp 7033 7059
imp 2641 7060
all 7061
= 563 2031
imp 7063 89
all 7064
imp 7065 89
+ 2036 127
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 4536 7075
imp 7076 89
imp 7077 89
imp 239 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 2158 108
imp 7086 7087
imp 5092 7088
imp 2716 7089
all 7090
all 7091
imp 4131 1464
imp 7093 89
imp 7094 89
imp 239 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 2770 108
imp 7103 7104
imp 132 7105
imp 2855 7106
all 7107
all 7108
all 7109
spec 1495 259 2448
spec 7110 17 7111
spec 7092 112 7112
spec 7062 5 7113
spec 7029 1 7114
mp 2218 7115 3451
mp 1931 7116 2448
mp 6997 7117 2448
mp 1552 7118 2448
mp 108 6986 7119
mp 1556 7120 2448
intro 7121
mp 1561 2448 2448
intro 7123
intro 7124
mp 1563 2448 7125
intro 7126
dne 7127
mp 1561 7122 7128
intro 7129
mp 1556 2448 2448
intro 7131
intro 7132
mp 1563 2448 7133
intro 7134
dne 7135
mp 1556 7130 7136
intro 7137
mp 1564 2448 2448
intro 7139
intro 7140
mp 1566 2448 7141
intro 7142
dne 7143
mp 1564 7138 7144
intro 7145
mp 1552 2448 2448
intro 7147
intro 7148
mp 1566 2448 7149
intro 7150
dne 7151
mp 1552 7146 7152
intro 7153
mp 1567 7154 2448
mp 5273 2448 7155
intro 7156
gen 7157
mp 1569 6980 7158
intro 7159
dne 7160
intro 7161
intro 7162
intro 7163
intro 7164
intro 7165
gen 7166
gen 7167
gen 7168
gen 7169
gen 7170
mp 1966 6967 7171
intro 7172
imp 1582 89
imp 1586 89
imp 7175 562
spec 490 17 2448
spec 7176 5 7177
= 563 127
imp 7179 89
all 7180
imp 7181 89
spec 181 112 2448
= 1557 17
imp 7184 89
all 7185
imp 7186 89
imp 108 3771
imp 7187 7188
= 2317 17
imp 7190 89
all 7191
imp 7192 89
imp 108 2988
imp 7193 7194
all 7195
spec 125 332 2448
spec 7196 1 7197
spec 7189 112 7198
imp 2385 3771
imp 840 7200
imp 6788 7201
imp 1487 7202
imp 2244 7203
imp 2469 2988
imp 7187 7205
imp 6818 7206
imp 2218 7207
imp 2494 7208
all 7209
= 2028 5
imp 7211 89
all 7212
imp 7213 89
imp 2508 7214
imp 1582 7215
imp 6837 7216
imp 2144 7217
imp 2085 7218
all 7219
all 7220
imp 2674 1586
imp 1582 7222
imp 6865 7223
imp 945 7224
imp 2705 7225
all 7226
all 7227
all 7228
spec 1595 127 2448
spec 7229 112 7230
spec 7221 17 7231
spec 7210 5 7232
spec 7204 1 7233
mp 1500 7234 2448
spec 3445 1 3446
spec 3444 112 7236
imp 2385 311
imp 2469 311
all 7239
spec 835 127 2448
spec 3442 127 3447
mp 3440 7242 3449
mp 1500 7243 2448
mp 1487 7241 7244
spec 7240 5 7245
spec 7238 1 7246
mp 1394 7247 2448
mp 311 7237 7248
mp 562 7249 2448
mp 945 7235 7250
mp 1578 7251 2448
mp 1582 7252 2448
mp 1394 7253 2448
mp 1586 7199 7254
mp 562 7255 2448
mp 7182 7183 7256
intro 7257
mp 7174 7178 7258
intro 7259
intro 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 1956 7173 7268
intro 7269
+ 5 112
+ 7271 1
+ 17 112
= 7272 7273
imp 7274 89
all 7275
imp 7276 89
= 19 135
imp 7278 89
all 7279
imp 7280 89
imp 7281 956
spec 166 1 2448
spec 165 5 7283
spec 7282 17 7284
= 159 7273
imp 7286 89
all 7287
imp 7288 89
= 7272 135
imp 7290 89
all 7291
imp 7292 89
+ 17 127
+ 7294 1
= 7295 133
imp 7296 89
all 7297
imp 7298 89
= 134 5
imp 7300 89
all 7301
imp 7302 89
= 7295 5
imp 7304 89
all 7305
imp 7306 89
imp 7303 7307
imp 7299 7308
+ 5 17
+ 112 259
+ 7311 1
= 7312 17
imp 7313 89
all 7314
imp 7315 89
= 7312 5
imp 7317 89
all 7318
imp 7319 89
imp 108 7320
imp 7316 7321
all 7322
spec 125 42 2448
spec 7323 25 7324
spec 7309 7310 7325
= 42 25
= 7271 1
imp 7328 7307
spec 110 42 2448
spec 7329 25 7330
= 1 135
+ 1 112
= 113 7333
spec 15 17 2448
spec 7334 1 7335
refl 25
law 7337
subst 7332 25 42 7336 7338
mp 7327 7331 7339
mp 7293 7326 7340
= 128 7273
imp 7342 89
all 7343
imp 7344 89
= 134 259
imp 7346 89
all 7347
imp 7348 89
imp 3865 7303
imp 7349 7350
+ 259 112
+ 7352 1
= 7353 17
imp 7354 89
all 7355
imp 7356 89
= 7353 5
imp 7358 89
all 7359
imp 7360 89
imp 108 7361
imp 7357 7362
all 7363
spec 125 25 2448
spec 7364 112 7365
spec 7351 7310 7366
mp 1941 7367 2448
= 112 7310
spec 3920 7310 3921
spec 7334 5 7335
+ 112 17
= 1 7372
mp 1933 2448 2448
intro 7374
intro 7375
mp 1936 2448 7376
intro 7377
dne 7378
= 113 135
imp 7380 89
all 7381
imp 7382 89
= 128 133
imp 7384 89
all 7385
imp 7386 89
imp 7303 1117
imp 7387 7388
= 1501 17
imp 7390 89
all 7391
imp 7392 89
imp 108 3865
imp 7393 7394
all 7395
spec 125 17 2448
spec 7396 25 7397
spec 7389 112 7398
= 25 25
spec 7381 1 2448
mp 7400 7401 7338
intro 7402
mp 7383 7399 7403
mp 1941 7404 2448
mp 1931 7379 7405
refl 18
law 7407
subst 7373 18 112 7406 7408
subst 3919 18 7310 7371 7409
mp 7369 7370 7410
mp 7345 7368 7411
mp 7289 7341 7412
mp 7277 7285 7413
intro 7414
intro 7415
gen 7416
gen 7417
gen 7418
gen 7419
mp 1947 7270 7420
intro 7421
imp 1306 89
spec 221 1 2448
spec 220 0 7424
= 169 17
imp 7426 89
all 7427
imp 7428 89
spec 181 5 2448
= 333 127
imp 7431 89
all 7432
imp 7433 89
= 333 5
imp 7435 89
all 7436
imp 7437 89
imp 1117 7438
imp 7434 7439
= 563 17
imp 7441 89
all 7442
imp 7443 89
imp 108 1586
imp 7444 7445
all 7446
spec 125 6 2448
spec 7447 17 7448
spec 7440 5 7449
imp 1890 328
all 7451
all 7452
= 1557 1895
imp 7454 89
all 7455
imp 7456 89
+ 1900 259
= 17 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7457 7463
imp 7464 89
imp 7465 89
imp 7453 7466
imp 7467 89
imp 7468 89
imp 239 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
= 7 51
imp 7478 89
all 7479
imp 7480 89
imp 1890 419
all 7482
all 7483
imp 7484 1909
imp 7485 89
imp 7486 89
imp 239 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 7438
imp 1890 7496
imp 584 7497
imp 499 7498
imp 495 7499
imp 2413 3771
imp 1582 7501
imp 4032 7502
imp 1487 7503
imp 2244 7504
all 7505
all 7506
= 1557 404
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 1556 7512
imp 7513 89
imp 7514 89
imp 2578 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 945 7520
imp 2494 7521
imp 7522 89
imp 1508 7523
imp 7524 89
imp 7525 89
imp 2563 7526
imp 7527 89
imp 2469 1586
imp 1582 7529
imp 7528 7530
imp 945 7531
imp 2494 7532
all 7533
all 7534
all 7535
spec 1595 17 2448
spec 7536 5 7537
spec 7507 1 7538
spec 1592 51 7539
spec 7500 17 7540
mp 386 7541 2448
imp 1117 311
imp 945 7543
spec 3445 17 3446
spec 7544 5 7545
spec 3442 17 3447
mp 3440 7547 3449
mp 386 7548 2448
mp 499 7546 7549
mp 117 7550 2448
mp 390 7542 7551
mp 476 7552 2448
spec 175 1 2448
spec 174 0 7554
mp 1306 7555 2448
mp 7481 7553 7556
spec 1920 17 2448
mp 7477 7557 7558
mp 1201 7450 7559
mp 117 7560 2448
mp 7429 7430 7561
intro 7562
mp 7423 7425 7563
intro 7564
intro 7565
intro 7566
gen 7567
gen 7568
gen 7569
mp 1927 7422 7570
intro 7571
imp 1890 706
all 7573
all 7574
imp 7575 1909
imp 7576 89
imp 7577 89
imp 239 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
spec 56 1 2448
= 1687 1895
imp 7588 89
all 7589
imp 7590 89
+ 1900 1681
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 7599 89
imp 7575 7600
imp 7601 89
imp 7602 89
imp 239 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 720 7611
spec 1248 1 2448
spec 1247 0 7613
spec 7612 51 7614
spec 294 1 2448
mp 294 7615 7616
subst 7586 55 1 7587 7617
gen 7618
mp 1921 7572 7619
intro 7620
imp 912 454
spec 206 5 2448
spec 7622 1 7623
mp 200 7624 2448
imp 1931 953
imp 132 191
imp 7627 89
imp 7626 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
spec 7631 1 2448
intro 2448
mp 1877 2448 7635
mp 117 2448 2448
intro 7637
dne 7638
intro 7639
mp 1878 7636 7640
intro 7641
mp 1881 7634 7642
intro 7643
mp 7633 2448 7644
intro 7645
gen 7646
mp 203 7625 7647
intro 7648
dne 7649
mp 1884 2448 7650
intro 7651
= 3009 5
imp 204 7653
imp 108 300
imp 7655 89
imp 7654 7656
imp 7657 89
spec 1882 0 2448
= 3011 1
spec 213 5 6960
mp 204 7661 2448
mp 108 7662 2448
subst 7660 1 5 7663 3015
intro 7664
mp 7654 2448 7665
mp 7655 7666 6487
intro 7667
mp 7658 7659 7668
intro 7669
mp 1884 2448 7670
intro 7671
mp 200 7652 7672
intro 7673
dne 7674
gen 7675
gen 7676
mp 1886 7621 7677
intro 7678
all 1806
imp 7680 89
= 1861 934
imp 7682 89
all 7683
imp 7684 89
= 147 1771
imp 7686 89
all 7687
imp 7688 89
+ 1771 1
= 7690 5
imp 7691 89
all 7692
imp 7693 89
= 147 5
imp 7695 89
all 7696
imp 7697 89
imp 7694 7698
imp 7689 7699
= 2358 17
imp 7701 89
all 7702
imp 7703 89
= 2358 5
imp 7705 89
all 7706
imp 7707 89
imp 108 7708
imp 7704 7709
all 7710
spec 125 70 2448
spec 7711 69 7712
spec 7700 112 7713
= 147 1781
imp 7715 89
all 7716
imp 7717 89
imp 108 7718
imp 3860 7719
* 259 17
+ 7721 1
* 259 5
= 7722 7723
imp 7724 89
all 7725
imp 7726 89
imp 108 7727
imp 5732 7728
all 7729
* 398 17
+ 7731 1
= 7732 148
imp 7733 89
all 7734
imp 7735 89
imp 108 7736
imp 5092 7737
all 7738
all 7739
spec 157 17 2448
spec 7740 17 7741
spec 7730 1 7742
spec 7720 5 7743
mp 6011 7744 6046
mp 204 7745 2448
mp 7685 7714 7746
imp 1786 89
all 7748
imp 7749 89
imp 945 7750
imp 7751 89
imp 2455 7752
imp 7753 89
all 1784
imp 7755 89
imp 7754 7756
spec 3912 17 3913
spec 7757 5 7758
mp 1815 7759 2448
mp 7681 7747 7760
intro 7761
mp 1866 2448 7762
= 563 148
imp 7764 89
all 7765
imp 7766 89
= 1557 146
imp 7768 89
all 7769
imp 7770 89
imp 7698 3771
imp 7771 7772
spec 7196 70 7197
spec 7773 112 7774
* 112 168
+ 7776 1
= 7777 148
imp 7778 89
all 7779
imp 7780 89
= 563 7776
imp 7782 89
all 7783
imp 7784 89
* 127 332
= 1557 7786
imp 7787 89
all 7788
imp 7789 89
+ 7786 1
= 7791 5
imp 7792 89
all 7793
imp 7794 89
imp 7795 3771
imp 7790 7796
spec 7196 1851 7197
spec 7797 70 7798
* 127 6
= 1557 7800
imp 7801 89
all 7802
imp 7803 89
imp 7754 7804
imp 945 7805
= 2317 1851
imp 7807 89
all 7808
imp 7809 89
imp 3908 7810
imp 390 7811
all 7812
spec 1859 112 2448
spec 7813 17 7814
spec 7806 5 7815
mp 499 7816 2448
mp 1815 7817 2448
mp 7785 7799 7818
= 7791 1781
imp 7820 89
all 7821
imp 7822 89
imp 7438 7823
imp 3860 7824
spec 7730 6 7742
spec 7825 1 7826
mp 6011 7827 6046
imp 204 89
spec 220 5 7424
mp 7829 7830 2448
mp 186 7828 7831
mp 7781 7819 7832
mp 7767 7775 7833
mp 1865 7834 2448
mp 7182 7183 7835
intro 7836
dne 7837
intro 7838
mp 1867 7763 7839
intro 7840
intro 7841
intro 7842
gen 7843
gen 7844
gen 7845
gen 7846
mp 1876 7679 7847
intro 7848
mp 1829 2448 2448
intro 7850
intro 7851
mp 1831 2448 7852
intro 7853
dne 7854
mp 390 7855 2448
+ 5 934
s 7857
+ 7858 1
= 7859 7776
imp 7860 89
all 7861
imp 7862 89
= 563 7858
imp 7864 89
all 7865
imp 7866 89
+ 17 1771
s 7868
= 1557 7869
imp 7870 89
all 7871
imp 7872 89
+ 7869 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
imp 7878 3771
imp 7873 7879
+ 1 69
s 7881
spec 7196 7882 7197
spec 7880 1851 7883
= 332 7882
= 423 1
imp 7886 3771
spec 110 332 2448
spec 7887 7882 7888
= 423 193
= 1020 1
+ 1 1307
= 1 7857
= 7857 8
= 882 798
spec 66 17 2448
spec 7895 5 7896
refl 7881
law 7898
subst 7894 69 1307 7897 7899
subst 7893 7881 7892 7900 7899
+ 1307 1
+ 1662 1
+ 1 1662
= 7903 7904
spec 15 1307 2448
spec 7905 1 7906
= 1020 13
refl 1715
law 7909
subst 7908 69 1307 7897 7910
subst 7891 7902 7892 7907 7911
subst 7891 7892 7881 7901 7912
= 1 1020
subst 7914 1715 112 2448 7910
subst 3919 1715 7881 7913 7915
refl 332
law 7917
subst 7890 112 7881 7916 7918
mp 7885 7889 7919
mp 7867 7884 7920
+ 112 934
+ 7922 1
= 7923 7776
imp 7924 89
all 7925
imp 7926 89
= 7859 7922
imp 7928 89
all 7929
imp 7930 89
+ 127 1771
= 7874 7932
imp 7933 89
all 7934
imp 7935 89
+ 7932 1
= 7937 5
imp 7938 89
all 7939
imp 7940 89
imp 7941 7878
imp 7936 7942
+ 112 2063
s 7944
+ 7945 1
= 7946 17
imp 7947 89
all 7948
imp 7949 89
= 7946 5
imp 7951 89
all 7952
imp 7953 89
imp 108 7954
imp 7950 7955
all 7956
+ 17 69
spec 125 7882 2448
spec 7957 7958 7959
spec 7943 1851 7960
= 1804 934
imp 7962 89
all 7963
imp 7964 89
= 169 127
imp 7966 89
all 7967
imp 7968 89
+ 127 5
= 7874 7970
imp 7971 89
all 7972
imp 7973 89
imp 7694 7974
imp 7969 7975
s 7372
+ 7977 1
= 7978 1037
imp 7979 89
all 7980
imp 7981 89
imp 108 7982
imp 1770 7983
all 7984
spec 1849 1 2448
spec 1848 17 7986
spec 7985 69 7987
spec 7976 69 7988
mp 1000 7989 2448
spec 92 69 2448
mp 7965 7990 7991
mp 7931 7961 7992
= 7958 1851
= 7922 1
imp 7995 7941
spec 110 7958 2448
spec 7996 1851 7997
+ 1307 17
= 1 7776
= 7776 1
* 17 4009
+ 51 17
* 112 8003
= 8004 1
+ 17 1307
spec 7334 1307 7335
* 17 51
+ 8008 69
* 112 51
+ 8010 934
= 8011 1
= 7922 113
refl 7958
law 8014
subst 8013 69 1307 7897 8015
+ 1 934
= 8011 8017
spec 53 17 2448
refl 8009
law 8020
subst 8018 8008 17 8019 8021
subst 8012 7958 8006 8016 8022
* 112 307
+ 8010 882
= 8024 8025
* 127 8
* 127 1
+ 1781 8028
= 8027 8029
all 8030
spec 74 17 2448
spec 8031 51 8032
spec 8026 5 8033
subst 8005 8009 8006 8023 8034
subst 8005 8006 7999 8007 8035
= 7776 882
= 168 1
= 4011 1
+ 17 0
s 8040
= 8041 193
add0 5
law 8043
refl 3012
law 8045
subst 8042 3011 5 8044 8046
addS 5 0
law 8048
subst 8039 3012 6 8047 8049
subst 4012 3001 6 8050 4017
subst 8038 3001 4009 4015 8051
refl 1851
law 8053
subst 8037 6 4009 8052 8054
subst 8001 8002 7999 8036 8055
subst 8000 1851 7999 8056 8054
subst 7995 8006 7999 8007 8016
subst 7995 7999 1851 8057 8058
mp 7994 7998 8059
mp 7927 7993 8060
mp 7863 7921 8061
intro 8062
mp 1716 2448 2448
intro 8064
intro 8065
mp 1718 2448 8066
intro 8067
dne 8068
mp 1716 8063 8069
intro 8070
mp 1000 2448 2448
intro 8072
intro 8073
mp 1718 2448 8074
intro 8075
dne 8076
mp 1000 8071 8077
intro 8078
mp 1719 8079 2448
mp 7785 2448 8080
intro 8081
gen 8082
mp 1721 7856 8083
intro 8084
dne 8085
intro 8086
intro 8087
gen 8088
gen 8089
gen 8090
mp 1860 7849 8091
intro 8092
+ 423 17
+ 8094 1
= 8095 135
imp 8096 89
all 8097
imp 8098 89
= 1840 8094
imp 8100 89
all 8101
imp 8102 89
s 7352
+ 8104 1
+ 531 112
= 8105 8106
imp 8107 89
all 8108
imp 8109 89
+ 8106 1
= 8111 5
imp 8112 89
all 8113
imp 8114 89
= 8105 5
imp 8116 89
all 8117
imp 8118 89
imp 8115 8119
imp 8110 8120
+ 1407 1
= 8122 17
imp 8123 89
all 8124
imp 8125 89
= 8122 5
imp 8127 89
all 8128
imp 8129 89
imp 108 8130
imp 8126 8131
all 8132
+ 332 5
s 135
spec 125 8135 2448
spec 8133 8134 8136
spec 8121 25 8137
= 8135 8134
= 1839 1
imp 8140 8119
spec 110 8135 2448
spec 8141 8134 8142
= 1 8094
s 128
= 563 8145
spec 11 112 2448
spec 8146 5 8147
refl 8134
law 8149
subst 8144 8134 8135 8148 8150
mp 8139 8143 8151
mp 8103 8138 8152
= 1557 127
imp 8154 89
all 8155
imp 8156 89
= 8111 7970
imp 8158 89
all 8159
imp 8160 89
imp 121 8161
imp 8157 8162
= 2317 259
imp 8164 89
all 8165
imp 8166 89
+ 748 17
+ 8168 1
= 8169 1037
imp 8170 89
all 8171
imp 8172 89
imp 108 8173
imp 8167 8174
all 8175
= 2028 112
imp 8177 89
all 8178
imp 8179 89
+ 2027 17
+ 8181 1
= 8182 135
imp 8183 89
all 8184
imp 8185 89
imp 108 8186
imp 8180 8187
all 8188
all 8189
spec 144 332 2448
spec 8190 17 8191
spec 8176 5 8192
spec 8163 1 8193
mp 840 8194 2448
mp 108 8195 2448
mp 8099 8153 8196
intro 8197
intro 8198
gen 8199
gen 8200
gen 8201
gen 8202
mp 1850 8093 8203
intro 8204
imp 1742 89
all 8206
= 1 127
imp 396 8208
= 1750 259
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 219 8214
imp 8215 89
imp 390 8216
imp 8217 89
imp 8209 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
spec 1765 17 2448
spec 8223 5 8224
spec 1806 1 2448
= 7690 259
imp 8227 89
imp 1780 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 945 8233
imp 8234 89
imp 1508 8235
imp 8236 89
imp 1507 8208
+ 8028 5
= 8239 259
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 1803 8244
imp 8245 89
imp 945 8246
imp 8247 89
imp 8238 8248
imp 8249 89
imp 8250 1805
imp 8237 8251
= 7722 398
imp 8253 89
imp 2062 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 1487 8259
imp 8260 89
imp 2298 8261
imp 8262 89
= 1 259
imp 2057 8264
+ 3847 5
= 8266 398
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 1780 8271
imp 8272 89
imp 1487 8273
imp 8274 89
imp 8265 8275
imp 8276 89
imp 8277 1783
imp 8263 8278
all 8279
= 1804 312
imp 8281 89
imp 1803 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 499 8287
imp 8288 89
imp 506 8289
imp 8290 89
= 1 398
imp 505 8292
= 1731 312
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 1000 8298
imp 8299 89
imp 499 8300
imp 8301 89
imp 8293 8302
imp 8303 89
imp 8304 3898
imp 8291 8305
all 8306
all 8307
spec 1827 112 2448
spec 8308 17 8309
spec 8280 5 8310
spec 8252 1 8311
mp 1815 8312 2448
mp 1742 8313 2448
mp 1716 8226 8314
intro 8315
mp 7681 2448 8316
intro 8317
gen 8318
mp 8207 8225 8319
intro 8320
dne 8321
intro 8322
gen 8323
gen 8324
gen 8325
mp 1838 8205 8326
intro 8327
imp 8250 1808
imp 8237 8329
imp 945 8330
imp 8277 1786
imp 8263 8332
imp 1487 8333
all 8334
imp 8304 3901
imp 8291 8336
imp 499 8337
all 8338
all 8339
spec 1821 112 2448
spec 8340 17 8341
spec 8335 5 8342
spec 8331 1 8343
mp 499 8344 6539
mp 1815 8345 2448
mp 1742 8346 2448
mp 1718 8347 8066
intro 8348
dne 8349
mp 1716 2448 8350
intro 8351
mp 1730 2448 2448
intro 8353
intro 8354
mp 1741 2448 8355
intro 8356
dne 8357
mp 505 8358 2448
spec 3 1 2448
= 934 1
* 0 5
spec 49 5 2448
* 1 17
= 934 8364
refl 69
law 8366
subst 8365 17 0 2448 8367
subst 8361 8362 0 8363 8368
subst 7908 69 0 8369 7910
subst 7891 2 1 8360 8370
subst 7891 1 112 8359 8371
mp 1716 2448 8372
intro 8373
mp 5008 8352 8374
intro 8375
dne 8376
intro 8377
intro 8378
gen 8379
gen 8380
gen 8381
gen 8382
mp 1828 8328 8383
intro 8384
mp 499 6527 2448
= 1020 127
imp 8387 89
imp 7969 8388
imp 8389 89
+ 8028 17
= 8391 259
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 7969 8396
imp 8397 89
imp 1770 8393
imp 8399 89
= 2064 398
imp 8401 89
imp 2062 8402
imp 8403 89
= 5 17
imp 8405 89
imp 2535 8406
+ 7723 1
= 8408 398
imp 8409 89
imp 2062 8410
imp 8411 89
= 127 5
imp 8413 1789
imp 8414 89
imp 8412 8415
imp 6586 8416
spec 6615 1 6671
spec 8417 17 8418
mp 6577 8419 2448
mp 8400 8420 2448
mp 8405 2448 2448
intro 8422
intro 8423
mp 8407 8421 8424
intro 8425
dne 8426
subst 8404 5 17 8427 2448
intro 8428
mp 1770 2448 2448
mp 8392 8430 2448
intro 8431
mp 8400 8429 8432
mp 1776 2448 8433
intro 8434
gen 8435
mp 8394 2448 8436
intro 8437
dne 8438
intro 8439
mp 8395 2448 2448
intro 8441
intro 8442
mp 8397 2448 8443
intro 8444
dne 8445
mp 8395 8440 8446
intro 8447
mp 7969 2448 2448
intro 8449
intro 8450
mp 8397 2448 8451
intro 8452
dne 8453
mp 7969 8448 8454
intro 8455
= 5 127
imp 1507 8457
imp 945 8398
imp 8459 89
imp 8458 8460
mp 8459 2448 2448
intro 8462
intro 8463
mp 8461 2448 8464
intro 8465
dne 8466
mp 945 8467 2448
mp 8398 8456 8468
intro 8469
mp 1805 8470 6712
intro 8471
mp 1803 8472 6720
intro 8473
mp 1808 8474 2448
mp 8390 2448 8475
intro 8476
gen 8477
mp 1810 8386 8478
intro 8479
dne 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
mp 1822 8385 8488
intro 8489
= 259 193
imp 8491 89
all 8492
spec 923 127 2448
= 307 332
imp 8495 89
all 8496
imp 8497 89
= 307 423
imp 8499 89
all 8500
imp 8501 89
imp 1586 311
imp 8502 8503
spec 3445 168 3446
spec 8504 127 8505
imp 97 486
spec 175 0 2448
spec 8507 17 8508
mp 6533 8509 6157
mp 8498 8506 8510
intro 8430
intro 8512
mp 1775 2448 8513
intro 8514
dne 8515
mp 1770 8511 8516
mp 1487 8494 8517
= 127 17
imp 1787 89
imp 8519 8520
imp 8521 89
= 563 6
imp 8523 89
all 8524
imp 8525 89
* 193 127
+ 8527 112
= 8528 398
imp 8529 89
imp 8526 8530
imp 8531 89
* 193 17
+ 8533 5
= 8534 398
imp 8535 89
imp 173 8536
imp 8537 89
= 1501 112
imp 8539 89
all 8540
imp 8541 89
= 259 1
imp 2316 8543
imp 3943 8544
spec 214 127 2448
spec 8545 17 8546
= 333 168
imp 8548 89
all 8549
imp 8550 89
* 6 112
+ 8552 17
= 8553 312
+ 58 127
= 8555 312
imp 8556 562
imp 8554 8557
imp 8551 8558
= 563 332
imp 8560 89
all 8561
imp 8562 89
* 168 5
+ 8564 112
= 8565 403
* 168 1
+ 8567 259
= 8568 403
imp 8569 204
imp 8566 8570
imp 8563 8571
all 8572
= 1557 423
imp 8574 89
all 8575
imp 8576 89
+ 6054 127
= 8578 511
= 617 511
imp 8580 204
imp 8579 8581
imp 8577 8582
all 8583
all 8584
= 598 1509
= 601 1509
imp 8587 204
imp 8586 8588
imp 597 8589
all 8590
all 8591
all 8592
= 598 2245
= 601 2245
imp 8595 204
imp 8594 8596
imp 597 8597
all 8598
all 8599
all 8600
all 8601
spec 610 398 2448
spec 8602 1 8603
spec 8593 5 8604
spec 8585 112 8605
spec 8573 17 8606
spec 8559 127 8607
mp 173 8608 2448
mp 8535 8609 2448
mp 8529 8610 2448
mp 8542 8547 8611
= 1557 168
imp 8613 89
all 8614
imp 8615 89
* 6 259
+ 8617 127
= 8618 312
+ 58 17
= 8620 312
imp 8621 2316
imp 8619 8622
imp 8616 8623
= 2317 332
imp 8625 89
all 8626
imp 8627 89
+ 8564 259
= 8629 403
+ 8567 112
= 8631 403
imp 8632 204
imp 8630 8633
imp 8628 8634
all 8635
= 2028 423
imp 8637 89
all 8638
imp 8639 89
+ 6054 398
= 8641 511
imp 8642 8581
imp 8640 8643
all 8644
all 8645
spec 8593 112 8604
spec 8646 5 8647
spec 8636 127 8648
spec 8624 17 8649
mp 8526 8650 2448
mp 8529 8651 2448
mp 8535 8652 2448
mp 5955 8612 8653
mp 8519 2448 8654
+ 8527 5
= 8528 8656
+ 1 127
= 8658 42
imp 8659 8519
+ 1 259
= 8661 13
imp 8662 6609
all 8663
spec 46 112 2448
spec 8664 5 8665
spec 8660 8527 8666
= 8618 1
= 312 1
= 8553 8620
refl 127
law 8671
subst 8264 127 17 8654 8672
refl 8534
law 8674
subst 8670 17 127 8673 8675
= 1 8553
subst 8677 8534 398 2448 8675
subst 8669 8534 8656 8676 8678
subst 8668 398 8656 8679 2448
mp 8657 8667 8680
mp 1787 8655 8681
intro 8682
intro 8683
mp 8535 2448 2448
intro 8685
intro 8686
mp 8537 2448 8687
intro 8688
dne 8689
mp 8535 8684 8690
intro 8691
mp 173 2448 2448
intro 8693
intro 8694
mp 8537 2448 8695
intro 8696
dne 8697
mp 173 8692 8698
intro 8699
+ 798 17
= 8701 312
imp 8702 89
imp 7438 8703
imp 8704 89
subst 8705 259 193 2448 2448
mp 8538 8700 8706
intro 8707
mp 8529 2448 2448
intro 8709
intro 8710
mp 8531 2448 8711
intro 8712
dne 8713
mp 8529 8708 8714
intro 8715
mp 8526 2448 2448
intro 8717
intro 8718
mp 8531 2448 8719
intro 8720
dne 8721
mp 8526 8716 8722
intro 8723
+ 3848 127
= 8725 312
imp 8726 89
imp 3771 8727
imp 8728 89
subst 8729 259 193 2448 2448
mp 8532 8724 8730
mp 8522 2448 8731
intro 8732
gen 8733
mp 8493 8518 8734
intro 8735
dne 8736
intro 8737
intro 8738
gen 8739
gen 8740
gen 8741
gen 8742
gen 8743
gen 8744
mp 1799 8490 8745
intro 8746
= 1715 127
imp 8748 89
imp 1000 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 311 8757
spec 1727 5 2448
spec 8758 1 8759
spec 5839 1 5840
mp 97 8761 5941
subst 191 0 1 2448 5917
mp 191 2448 8763
intro 8764
mp 5837 8762 8765
mp 311 8760 8766
imp 8207 89
imp 8250 89
all 8769
imp 8770 89
spec 8769 1 2448
imp 1808 8250
imp 1786 8277
all 8774
imp 3901 8304
all 8776
all 8777
spec 1746 112 2448
spec 8778 17 8779
spec 8775 5 8780
spec 8773 1 8781
mp 1719 8782 2448
mp 1742 8772 8783
intro 8784
mp 8771 2448 8785
intro 8786
gen 8787
mp 1721 2448 8788
intro 8789
dne 8790
mp 8768 2448 8791
intro 8792
gen 8793
mp 1724 8767 8794
intro 8795
dne 8796
mp 1764 2448 8797
intro 8798
= 5 5
imp 191 8800
+ 59 17
= 8802 17
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 186 8807
imp 8808 89
imp 311 8809
imp 8810 89
imp 8801 8811
imp 8812 89
spec 1762 5 2448
intro 2999
mp 8801 2448 8815
imp 311 5837
spec 189 0 2448
spec 8817 1 8818
mp 311 8819 2448
mp 5836 8820 6156
intro 8821
dne 8822
intro 8823
mp 8810 8816 8824
intro 8825
mp 8813 8814 8826
intro 8827
mp 1764 2448 8828
intro 8829
mp 192 8799 8830
intro 8831
dne 8832
gen 8833
gen 8834
mp 1766 8747 8835
intro 8836
spec 8817 17 8818
imp 186 311
imp 1259 8839
spec 3445 193 3446
spec 8840 17 8841
spec 8507 1 8508
mp 97 8843 5941
mp 486 8842 8844
mp 1000 8845 8077
mp 499 8838 8846
mp 6528 8847 5940
intro 8848
dne 8849
intro 8850
mp 1730 2448 8851
mp 1000 2448 8077
spec 1733 5 2448
mp 1716 8854 8069
intro 8855
mp 1735 8853 8856
intro 8857
intro 8858
mp 1739 8852 8859
intro 8860
intro 8861
gen 8862
gen 8863
gen 8864
gen 8865
mp 1747 8837 8866
intro 8867
spec 923 1 2448
mp 311 8869 2448
imp 1978 89
all 8871
imp 8872 89
= 1715 259
imp 8874 89
imp 1000 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
subst 1748 5 193 2448 2999
= 7 168
imp 8885 89
all 8886
imp 8887 89
+ 8567 5
= 8889 127
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
imp 8896 89
all 8897
spec 735 1 2448
spec 734 17 8899
= 7 423
imp 8901 89
all 8902
imp 8903 89
+ 6054 1
= 8905 259
imp 8906 89
imp 8904 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
= 7 531
imp 8916 89
all 8917
imp 8918 89
+ 424 1
= 8920 398
imp 8921 89
imp 8919 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
spec 8928 1 2448
imp 615 8891
imp 8932 89
spec 8910 5 2448
mp 615 2448 2448
mp 8890 8935 2448
intro 8936
mp 8933 8934 8937
intro 8938
mp 8912 8931 8939
intro 8940
mp 8930 2448 8941
intro 8942
gen 8943
mp 8892 2448 8944
intro 8945
dne 8946
intro 8947
mp 8893 2448 2448
intro 8949
intro 8950
mp 8895 2448 8951
intro 8952
dne 8953
mp 8893 8948 8954
intro 8955
mp 8888 2448 2448
intro 8957
intro 8958
mp 8895 2448 8959
intro 8960
dne 8961
mp 8888 8956 8962
intro 8963
mp 8896 8964 2448
mp 8915 2448 8965
intro 8966
gen 8967
mp 8898 8900 8968
intro 8969
dne 8970
subst 8883 193 5 8884 8971
mp 8873 2448 8972
intro 8973
gen 8974
mp 196 8870 8975
intro 8976
dne 8977
intro 8978
gen 8979
gen 8980
mp 1728 8868 8981
intro 8982
imp 1642 1634
imp 499 8984
imp 495 8985
= 333 691
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 454 8991
imp 8992 89
imp 8993 89
imp 2413 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 390 8999
imp 1500 9000
imp 9001 89
imp 397 9002
imp 9003 89
imp 9004 89
imp 2399 9005
imp 9006 89
imp 9007 8999
imp 390 9008
imp 1500 9009
all 9010
spec 481 17 2448
spec 9011 5 9012
spec 8986 1 9013
mp 386 9014 2448
mp 390 9015 2448
mp 476 9016 2448
imp 503 1254
= 1662 0
imp 9019 1254
= 307 1681
imp 9021 89
all 9022
imp 9023 89
= 169 2027
imp 9025 89
all 9026
imp 9027 89
imp 9028 527
all 9029
all 9030
s 531
* 9032 5
s 9033
= 333 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 112
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 9031 9048
imp 9049 89
imp 9050 89
imp 239 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
* 127 259
= 8 9060
imp 9061 89
all 9062
imp 9063 89
s 9060
+ 9065 1
= 9066 260
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
imp 9073 89
imp 9059 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9024 9079
imp 495 9080
imp 9081 89
imp 9020 9082
imp 9083 89
imp 9084 89
imp 9018 9085
imp 9086 89
* 455 127
= 1687 9088
imp 9089 89
all 9090
imp 9091 89
+ 455 1
= 9093 1681
imp 9094 89
all 9095
imp 9096 89
* 112 398
s 9098
+ 9099 1
= 9100 758
imp 9101 89
all 9102
imp 9103 89
+ 763 9098
= 17 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9104 9110
imp 9111 89
imp 9112 89
imp 1669 9113
imp 9114 89
imp 9115 89
imp 239 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
= 168 0
imp 1505 9125
= 1681 0
imp 9127 9125
= 307 9060
imp 9129 89
all 9130
imp 9131 89
= 169 2029
imp 9133 89
all 9134
imp 9135 89
imp 9136 1525
all 9137
all 9138
s 748
* 9140 5
s 9141
= 333 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 112
= 17 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
imp 9155 89
imp 9139 9156
imp 9157 89
imp 9158 89
imp 239 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
* 259 398
= 8 9168
imp 9169 89
all 9170
imp 9171 89
s 9168
+ 9173 1
= 9174 691
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
imp 9181 89
imp 9167 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9132 9187
imp 1500 9188
imp 9189 89
imp 9128 9190
imp 9191 89
imp 9192 89
imp 9126 9193
imp 9194 89
imp 9070 9195
imp 9064 9196
imp 9059 9197
= 9060 0
imp 9199 396
= 307 9168
imp 9201 89
all 9202
imp 9203 89
* 398 312
= 8 9205
imp 9206 89
all 9207
imp 9208 89
s 9205
+ 9210 1
= 9211 313
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9209 9216
imp 9217 89
imp 9218 89
imp 2312 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9204 9224
imp 2244 9225
imp 9226 89
imp 9200 9227
imp 9228 89
imp 9229 89
imp 2297 9230
imp 9231 89
imp 9178 9232
imp 9172 9233
imp 2413 9234
all 9235
= 333 313
imp 9237 89
all 9238
imp 9239 89
= 563 404
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 562 9245
imp 9246 89
imp 9247 89
imp 3553 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 499 9253
imp 2494 9254
imp 9255 89
imp 506 9256
imp 9257 89
imp 9258 89
imp 3538 9259
imp 9260 89
imp 9240 9261
imp 454 9262
imp 2469 9263
all 9264
all 9265
spec 1656 112 2448
spec 9266 1662 9267
spec 9236 6 9268
spec 9198 798 9269
* 112 312
s 9271
+ 9272 1
= 9273 9034
imp 9274 89
all 9275
imp 9276 89
+ 9039 9271
= 17 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9277 9283
imp 9284 89
imp 9285 89
imp 9031 9286
imp 9287 89
imp 9288 89
imp 239 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 558 9297
imp 752 1525
all 9299
all 9300
* 112 403
s 9302
+ 9303 1
= 9304 758
imp 9305 89
all 9306
imp 9307 89
+ 763 9302
= 17 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 9308 9314
imp 9315 89
imp 9316 89
imp 9301 9317
imp 9318 89
imp 9319 89
imp 239 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 2413 9328
all 9329
spec 1248 112 2448
spec 9330 5 9331
spec 9298 1 9332
mp 450 9333 2448
mp 9124 9270 9334
* 17 259
+ 9336 1
= 9337 1781
imp 9338 89
all 9339
imp 9340 89
imp 3865 9341
imp 3993 9342
= 1804 7723
imp 9344 89
all 9345
imp 9346 89
imp 108 9347
imp 5955 9348
all 9349
spec 157 1 2448
spec 156 17 9351
spec 9350 112 9352
spec 9343 112 9353
mp 454 9354 2448
mp 3860 9355 5924
mp 9097 9335 9356
= 563 9336
imp 9358 89
all 9359
imp 9360 89
* 9336 5
= 9066 9362
imp 9363 89
all 9364
imp 9365 89
imp 3865 9366
imp 1487 9367
imp 9361 9368
= 1557 9098
imp 9370 89
all 9371
imp 9372 89
s 7721
+ 9374 1
* 9098 5
= 9375 9376
imp 9377 89
all 9378
imp 9379 89
imp 108 9380
imp 390 9381
imp 9373 9382
all 9383
= 2317 112
imp 9385 89
all 9386
imp 9387 89
s 7731
+ 9389 1
= 9390 148
imp 9391 89
all 9392
imp 9393 89
imp 108 9394
imp 390 9395
imp 9388 9396
all 9397
all 9398
spec 852 17 2448
spec 9399 798 9400
spec 9384 112 9401
spec 9369 112 9402
mp 459 9403 2448
spec 3442 112 3447
mp 3440 9405 3449
mp 495 9406 2448
mp 945 9404 9407
mp 3860 9408 5924
mp 9092 9357 9409
intro 9410
mp 459 2448 2448
intro 9412
intro 9413
mp 461 2448 9414
intro 9415
dne 9416
mp 459 9411 9417
intro 9418
mp 454 2448 2448
intro 9420
intro 9421
mp 461 2448 9422
intro 9423
dne 9424
mp 454 9419 9425
intro 9426
mp 462 2448 2448
intro 9428
intro 9429
mp 464 2448 9430
intro 9431
dne 9432
mp 462 9427 9433
intro 9434
mp 450 2448 2448
intro 9436
intro 9437
mp 464 2448 9438
intro 9439
dne 9440
mp 450 9435 9441
intro 9442
mp 465 9443 2448
mp 9087 2448 9444
intro 9445
gen 9446
mp 467 9017 9447
intro 9448
dne 9449
intro 9450
intro 9451
intro 9452
gen 9453
gen 9454
gen 9455
mp 1714 8983 9456
intro 9457
imp 567 1578
imp 562 9459
imp 558 9460
imp 945 9461
imp 1500 9462
imp 1561 2338
imp 1556 9464
imp 2413 9465
imp 1487 9466
imp 2244 9467
all 9468
imp 499 9264
imp 2494 9470
all 9471
all 9472
spec 592 112 2448
spec 9473 17 9474
spec 9469 5 9475
spec 9463 1 9476
mp 495 9477 2448
spec 3444 17 7236
imp 558 311
imp 2413 311
all 9481
spec 835 112 2448
mp 945 9483 9407
spec 9482 5 9484
spec 9480 1 9485
mp 450 9486 2448
mp 311 9479 9487
mp 454 9488 2448
mp 499 9478 9489
mp 450 9490 2448
mp 454 9491 2448
mp 459 9492 2448
intro 9493
imp 567 1500
imp 562 9495
= 169 691
imp 9497 89
all 9498
imp 9499 89
imp 9500 2244
imp 204 9501
all 9502
spec 1652 112 2448
spec 9503 17 9504
spec 9496 1 9505
mp 454 9506 2448
mp 459 9507 2448
mp 495 9494 9508
intro 9509
intro 9510
intro 9511
gen 9512
gen 9513
gen 9514
gen 9515
mp 1657 9458 9516
intro 9517
imp 394 89
imp 6088 1803
spec 221 17 2448
spec 9520 51 9521
+ 358 1
= 9523 17
imp 9524 89
all 9525
imp 9526 89
= 333 3670
imp 9528 89
all 9529
imp 9530 89
+ 3670 1
= 9532 5
imp 9533 89
all 9534
imp 9535 89
imp 9536 7438
imp 9531 9537
spec 7447 8364 7448
spec 9538 5 9539
mp 362 9540 2448
= 9523 5
imp 9542 89
all 9543
imp 9544 89
= 9532 17
imp 9546 89
all 9547
imp 9548 89
imp 108 9536
imp 9549 9550
= 3793 17
imp 9552 89
all 9553
imp 9554 89
= 3793 5
imp 9556 89
all 9557
imp 9558 89
imp 108 9559
imp 9555 9560
all 9561
spec 125 8364 2448
spec 9562 1 9563
spec 9551 5 9564
= 9523 358
imp 9566 89
all 9567
imp 9568 89
= 9532 3670
imp 9570 89
all 9571
imp 9572 89
imp 9536 9536
imp 9573 9574
spec 9562 8364 9563
spec 9575 1 9576
= 8364 8364
= 358 1
imp 9579 9536
spec 110 8364 2448
spec 9580 8364 9581
refl 8364
law 9583
mp 9578 9582 9584
mp 9569 9577 9585
* 5 51
+ 9587 1
= 9588 5
imp 9589 89
all 9590
imp 9591 89
= 9523 9587
imp 9593 89
all 9594
imp 9595 89
= 9532 8008
imp 9597 89
all 9598
imp 9599 89
+ 8008 1
= 9601 5
imp 9602 89
all 9603
imp 9604 89
imp 9605 9536
imp 9600 9606
spec 9562 52 9563
spec 9607 1 9608
= 25 17
imp 9610 89
all 9611
imp 9612 89
= 9532 69
imp 9614 89
all 9615
imp 9616 89
imp 1117 9617
imp 9613 9618
= 1804 148
imp 9620 89
all 9621
imp 9622 89
imp 108 9623
imp 6011 9624
all 9625
spec 156 1 9351
spec 9626 17 9627
spec 9619 51 9628
spec 92 1 2448
mp 92 9629 9630
mp 394 9631 2448
mp 9596 9609 9632
= 9587 1
imp 9634 9605
spec 110 52 2448
spec 9635 1 9636
spec 53 1 2448
mp 53 9637 9638
mp 9592 9633 9639
mp 9545 9586 9640
mp 9545 9565 9641
mp 204 9642 2448
mp 9527 9541 9643
mp 7429 7430 9644
intro 9645
mp 9519 9522 9646
intro 9647
intro 9648
gen 9649
gen 9650
gen 9651
mp 1653 9518 9652
intro 9653
imp 503 89
imp 454 1788
imp 121 9656
spec 214 5 2448
spec 9657 1 9658
imp 219 89
spec 490 1 2448
spec 489 5 9661
imp 3522 3514
imp 945 9663
imp 1500 9664
imp 9240 89
imp 454 9666
imp 9667 89
imp 9668 89
imp 2469 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 390 9674
imp 2244 9675
imp 9676 89
imp 397 9677
imp 9678 89
imp 9679 89
imp 2454 9680
imp 9681 89
imp 9682 9674
imp 390 9683
imp 2244 9684
all 9685
spec 481 112 2448
spec 9686 17 9687
spec 9665 5 9688
mp 495 9689 2448
mp 499 9690 2448
mp 584 9691 2448
imp 1552 3771
imp 7434 9693
imp 4032 9694
imp 1487 9695
imp 2244 9696
imp 7444 7205
imp 4071 9698
imp 2218 9699
imp 2494 9700
all 9701
spec 7221 5 7231
spec 9702 17 9703
spec 9697 1 9704
mp 1500 9705 2448
mp 945 9706 2448
mp 2398 9707 2448
mp 1201 9708 2448
mp 558 9709 2448
mp 1586 7199 9710
mp 562 9711 2448
mp 7182 7183 9712
intro 9713
mp 567 2448 2448
intro 9715
intro 9716
mp 569 2448 9717
intro 9718
dne 9719
mp 567 9714 9720
intro 9721
mp 562 2448 2448
intro 9723
intro 9724
mp 569 2448 9725
intro 9726
dne 9727
mp 562 9722 9728
intro 9729
mp 570 2448 2448
intro 9731
intro 9732
mp 572 2448 9733
intro 9734
dne 9735
mp 570 9730 9736
intro 9737
mp 558 2448 2448
intro 9739
intro 9740
mp 572 2448 9741
intro 9742
dne 9743
mp 558 9738 9744
intro 9745
mp 573 9746 2448
mp 89 2448 9747
intro 9748
gen 9749
mp 575 9692 9750
intro 9751
dne 9752
intro 9753
mp 9660 9662 9754
mp 108 9659 9755
imp 7438 89
imp 9757 454
spec 490 5 2448
spec 9758 1 9759
spec 9665 1 9688
mp 495 9761 2448
mp 499 9762 2448
mp 1642 9763 2448
mp 945 7235 2448
mp 1578 9765 2448
mp 1582 9766 2448
mp 1394 9767 2448
mp 1586 7199 9768
mp 562 9769 2448
mp 7182 7183 9770
intro 9771
mp 567 9772 9720
intro 9773
mp 562 9774 9728
intro 9775
mp 1630 2448 9733
intro 9777
dne 9778
mp 570 9776 9779
intro 9780
mp 1394 2448 2448
intro 9782
intro 9783
mp 1630 2448 9784
intro 9785
dne 9786
mp 1394 9781 9787
intro 9788
mp 1631 9789 2448
mp 89 2448 9790
intro 9791
gen 9792
mp 1633 9764 9793
intro 9794
dne 9795
intro 9796
mp 488 9760 9797
mp 204 9756 9798
intro 9799
mp 499 9800 6539
intro 9801
imp 3865 89
imp 9803 1780
spec 221 112 2448
spec 9804 51 9805
mp 9655 9806 2448
mp 495 9802 9807
mp 104 2448 9808
intro 9809
= 307 260
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 1306 9815
imp 9816 89
imp 9817 89
imp 1394 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 1302 9823
imp 495 9824
imp 9825 89
imp 1598 9826
imp 9827 89
imp 9828 89
imp 1628 9829
imp 9830 89
= 307 691
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 1306 9836
imp 9837 89
imp 9838 89
imp 2413 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 1302 9844
imp 1500 9845
imp 9846 89
imp 1598 9847
imp 9848 89
imp 9849 89
imp 2399 9850
imp 9851 89
imp 9852 191
spec 1621 112 2448
spec 9853 1 9854
imp 9500 89
imp 204 9856
imp 9857 89
imp 9858 89
imp 2385 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 311 9864
imp 1500 9865
imp 9866 89
imp 855 9867
imp 9868 89
imp 9869 89
imp 2370 9870
imp 9871 89
subst 9872 17 0 2448 2448
mp 9831 9855 9873
subst 3480 1 0 9874 3668
imp 558 9818
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 1302 9880
imp 495 9881
imp 9882 89
imp 6184 9883
imp 9884 89
imp 9885 89
imp 504 9886
imp 9887 89
spec 9853 5 9854
imp 1552 9859
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 311 9894
imp 1500 9895
imp 9896 89
imp 6222 9897
imp 9898 89
imp 9899 89
imp 1506 9900
imp 9901 89
subst 9902 17 0 2448 2448
mp 9888 9889 9903
subst 1788 0 1 9875 9904
mp 104 2448 9905
intro 9906
mp 5008 9810 9907
intro 9908
dne 9909
mp 104 2448 9910
intro 9911
imp 3522 191
imp 1505 9913
imp 9682 191
imp 2239 9915
all 9916
spec 1626 112 2448
spec 9917 17 9918
spec 9914 1 9919
mp 503 9920 2448
mp 1642 9921 2448
subst 3480 1 0 9922 3668
spec 9914 5 9919
mp 503 9924 2448
mp 584 9925 2448
subst 1788 0 1 9923 9926
mp 104 2448 9927
intro 9928
mp 9655 9912 9929
intro 9930
dne 9931
intro 9932
intro 9933
gen 9934
gen 9935
gen 9936
gen 9937
mp 1648 9654 9938
intro 9939
mp 395 2448 2448
intro 9941
intro 9942
mp 475 2448 9943
intro 9944
dne 9945
mp 394 9946 2448
intro 9947
intro 9948
gen 9949
gen 9950
gen 9951
mp 1627 9940 9952
intro 9953
mp 1616 2448 2448
intro 9955
intro 9956
mp 1618 2448 9957
intro 9958
dne 9959
mp 1598 2448 2448
intro 9961
intro 9962
mp 1615 9960 9963
intro 9964
dne 9965
mp 300 9966 5917
intro 9967
gen 9968
gen 9969
mp 1622 9954 9970
intro 9971
+ 691 1
= 9973 17
imp 9974 89
all 9975
imp 9976 89
* 17 312
= 2317 9978
imp 9979 89
all 9980
imp 9981 89
+ 9978 1
= 9983 5
imp 9984 89
all 9985
imp 9986 89
imp 9987 2988
imp 9982 9988
= 2028 17
imp 9990 89
all 9991
imp 9992 89
imp 108 7214
imp 9993 9994
all 9995
spec 125 423 2448
spec 9996 3848 9997
spec 9989 5 9998
mp 1561 9999 2448
= 9304 9142
imp 10001 89
all 10002
imp 10003 89
+ 9147 9302
= 17 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
imp 10012 89
imp 9139 10013
imp 10014 89
imp 10015 89
imp 239 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
= 169 2775
imp 10025 89
all 10026
imp 10027 89
imp 10028 2261
all 10029
all 10030
* 127 511
s 10032
+ 10033 1
s 2027
* 10035 5
s 10036
= 10034 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 10032
= 17 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10050 89
imp 10031 10051
imp 10052 89
imp 10053 89
imp 239 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 2275 9987
imp 10062 10063
imp 8157 10064
imp 2144 10065
= 169 4216
imp 10067 89
all 10068
imp 10069 89
imp 10070 2023
all 10071
all 10072
s 2029
* 10074 5
s 10075
= 563 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 127
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
imp 10089 89
imp 10073 10090
imp 10091 89
imp 10092 89
imp 239 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 3130 108
imp 10101 10102
imp 8167 10103
imp 2641 10104
all 10105
= 169 4583
imp 10107 89
all 10108
imp 10109 89
imp 10110 2102
all 10111
all 10112
s 2775
* 10114 5
s 10115
= 563 10116
imp 10117 89
all 10118
imp 10119 89
* 1 10116
+ 10121 127
= 17 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10120 10127
imp 10128 89
imp 10129 89
imp 10113 10130
imp 10131 89
imp 10132 89
imp 239 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 7087
imp 8180 10142
imp 2716 10143
all 10144
all 10145
spec 7110 332 7111
spec 10146 17 10147
spec 10106 3848 10148
spec 10066 5 10149
mp 2218 10150 3451
mp 840 10151 2448
= 3329 10037
imp 10153 89
all 10154
imp 10155 89
+ 10042 3323
= 17 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
imp 10156 10162
imp 10163 89
imp 10164 89
imp 10031 10165
imp 10166 89
imp 10167 89
imp 239 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 6775 10176
* 112 1509
s 10178
+ 10179 1
= 10180 758
imp 10181 89
all 10182
imp 10183 89
+ 763 10178
= 17 10185
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
imp 10184 10190
imp 10191 89
imp 10192 89
imp 3252 10193
imp 10194 89
imp 10195 89
imp 239 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 2508 10204
all 10205
spec 1248 259 2448
spec 10206 112 10207
spec 10177 1 10208
mp 1552 10209 2448
mp 10024 10152 10210
mp 6997 10211 2448
mp 9977 10000 10212
intro 10213
mp 1561 10214 7128
intro 10215
mp 1556 10216 7136
intro 10217
mp 1564 10218 7144
intro 10219
mp 1552 10220 7152
intro 10221
mp 1567 10222 2448
mp 7187 2448 10223
intro 10224
gen 10225
mp 1569 6980 10226
intro 10227
dne 10228
intro 10229
intro 10230
intro 10231
intro 10232
intro 10233
gen 10234
gen 10235
gen 10236
gen 10237
gen 10238
mp 1596 9972 10239
intro 10240
= 882 5
imp 10242 89
all 10243
imp 10244 89
imp 192 121
imp 10245 10246
spec 1344 5 2448
spec 10247 1 10248
imp 3100 1525
all 10250
all 10251
= 1557 3105
imp 10253 89
all 10254
imp 10255 89
+ 3110 259
= 17 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10256 10262
imp 10263 89
imp 10264 89
imp 10252 10265
imp 10266 89
imp 10267 89
imp 239 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 1552 10245
imp 10276 10277
imp 2356 10278
imp 2006 2261
all 10280
all 10281
imp 10282 7075
imp 10283 89
imp 10284 89
imp 239 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 6775 1341
imp 10293 10294
imp 2540 10295
all 10296
imp 5426 2023
all 10298
all 10299
= 563 5431
imp 10301 89
all 10302
imp 10303 89
+ 5436 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
imp 10312 89
imp 10300 10313
imp 10314 89
imp 10315 89
imp 239 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 3553 1341
imp 10324 10325
imp 5025 10326
all 10327
all 10328
imp 2105 1464
imp 10330 89
imp 10331 89
imp 239 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 2158 1341
imp 10340 10341
imp 132 10342
all 10343
all 10344
all 10345
spec 1482 127 2448
spec 10346 112 10347
spec 10329 17 10348
spec 10297 5 10349
spec 10279 1 10350
mp 132 10351 2448
mp 1475 10352 2448
mp 558 10353 2448
mp 1341 10249 10354
imp 1552 311
mp 1487 7241 2448
spec 7240 17 10357
spec 10356 1 10358
mp 558 10359 2448
mp 311 8819 10360
mp 5836 10361 6156
intro 10362
mp 192 10355 10363
intro 10364
intro 10365
intro 10366
intro 10367
gen 10368
gen 10369
gen 10370
gen 10371
gen 10372
mp 1496 10241 10373
intro 10374
imp 2469 89
all 10376
imp 2508 89
all 10378
imp 10379 89
spec 1349 259 2448
spec 10380 1 10381
= 8028 112
imp 10383 89
all 10384
imp 10385 89
= 3847 5
imp 10387 89
all 10388
imp 10389 89
imp 6764 10265
imp 10391 89
imp 10392 89
imp 239 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
* 398 112
s 10402
+ 10403 1
= 10404 3105
imp 10405 89
all 10406
imp 10407 89
+ 3110 10402
= 17 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
imp 6764 10417
imp 10418 89
imp 10419 89
imp 239 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
* 312 127
s 10429
+ 10430 1
= 10431 2031
imp 10432 89
all 10433
imp 10434 89
+ 2036 10429
= 17 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 89
imp 2026 10444
imp 10445 89
imp 10446 89
imp 239 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
= 1781 1
imp 6805 10456
imp 10455 10457
imp 5429 10313
imp 10459 89
imp 10460 89
imp 239 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 5429 5753
imp 10470 89
imp 10471 89
imp 239 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 104
imp 10469 10481
all 10482
imp 2759 1363
imp 10484 89
imp 10485 89
imp 239 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 2770 104
imp 10494 10495
all 10496
all 10497
spec 1379 398 2448
spec 10498 127 10499
spec 10483 882 10500
spec 10458 17 10501
imp 1069 2023
all 10503
all 10504
= 10431 6055
imp 10506 89
all 10507
imp 10508 89
+ 6060 10429
= 17 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
imp 10517 89
imp 10505 10518
imp 10519 89
imp 10520 89
imp 239 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
+ 2245 312
= 169 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 2023
all 10535
all 10536
* 312 112
s 10538
+ 10539 1
+ 511 259
s 10541
* 10542 5
s 10543
= 10540 10544
imp 10545 89
all 10546
imp 10547 89
* 1 10544
+ 10549 10538
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10548 10555
imp 10556 89
imp 10557 89
imp 10537 10558
imp 10559 89
imp 10560 89
imp 239 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 3553 10569
+ 2007 398
= 169 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 2102
all 10576
all 10577
+ 1509 127
s 10579
* 10580 5
s 10581
= 5124 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 5122
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 89
imp 10578 10596
imp 10597 89
imp 10598 89
imp 239 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 2674 10607
all 10608
= 2317 2031
imp 10610 89
all 10611
imp 10612 89
+ 2036 398
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
imp 10621 89
imp 10282 10622
imp 10623 89
imp 10624 89
imp 239 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10300 5753
imp 10634 89
imp 10635 89
imp 239 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 5386 2756
all 10645
all 10646
= 1405 5395
imp 10648 89
all 10649
imp 10650 89
+ 5400 1403
= 17 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 89
imp 10647 10660
imp 10661 89
imp 10662 89
imp 239 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 2812 10671
all 10672
all 10673
imp 10644 10674
imp 1399 2894
all 10676
all 10677
imp 10678 1423
imp 10679 89
imp 10680 89
imp 239 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 2944 10689
all 10690
all 10691
imp 2674 10692
all 10693
spec 1440 398 2448
spec 10694 259 10695
spec 10675 112 10696
mp 10633 10697 2448
spec 10609 5 10698
spec 10570 1 10699
mp 2469 10700 2448
subst 10529 1037 127 2448 10701
mp 10428 10502 10702
mp 10401 10703 2448
= 882 882
= 8028 1781
imp 10706 89
spec 10707 1 2448
refl 882
law 10709
mp 10705 10708 10710
intro 10711
subst 10390 882 17 10704 10712
mp 10386 2448 10713
intro 10714
gen 10715
mp 10377 10382 10716
intro 10717
dne 10718
mp 886 2448 10719
intro 10720
gen 10721
mp 131 2448 10722
intro 10723
dne 10724
intro 10725
intro 10726
intro 10727
gen 10728
gen 10729
gen 10730
gen 10731
gen 10732
mp 1483 10375 10733
intro 10734
imp 752 527
all 10736
all 10737
imp 10738 772
imp 10739 89
imp 10740 89
imp 239 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
+ 403 748
= 169 10750
imp 10751 89
all 10752
imp 10753 89
imp 10754 527
all 10755
all 10756
+ 398 423
s 10758
* 10759 5
s 10760
= 1405 10761
imp 10762 89
all 10763
imp 10764 89
* 1 10761
+ 10766 1403
= 17 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10765 10772
imp 10773 89
imp 10774 89
imp 10757 10775
imp 10776 89
imp 10777 89
imp 239 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10749 10786
all 10787
imp 1436 10788
all 10789
imp 243 419
all 10791
all 10792
imp 10793 346
imp 10794 89
imp 10795 89
imp 239 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
+ 312 0
= 169 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 419
all 10810
all 10811
s 1771
+ 10813 1
+ 259 0
s 10815
* 10816 5
s 10817
= 10814 10818
imp 10819 89
all 10820
imp 10821 89
* 1 10818
+ 10823 1771
= 17 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10822 10829
imp 10830 89
imp 10831 89
imp 10812 10832
imp 10833 89
imp 10834 89
imp 239 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10804 10843
all 10844
ind 1436
+ 403 0
= 169 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 527
all 10852
all 10853
+ 398 0
s 10855
* 10856 5
s 10857
= 333 10858
imp 10859 89
all 10860
imp 10861 89
* 1 10858
+ 10863 112
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10862 10869
imp 10870 89
imp 10871 89
imp 10854 10872
imp 10873 89
imp 10874 89
imp 239 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
= 1 69
= 70 17
imp 6899 721
spec 723 112 2448
spec 10886 1 10887
mp 10804 10888 2448
subst 3480 1 51 10889 3668
spec 53 5 2448
subst 10885 51 1 10890 10891
refl 59
law 10893
subst 10884 59 5 10892 10894
imp 1069 527
all 10896
all 10897
= 1557 6055
imp 10899 89
all 10900
imp 10901 89
+ 6060 259
= 17 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
imp 10910 89
imp 10898 10911
imp 10912 89
imp 10913 89
imp 239 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
+ 112 0
= 1 10923
add0 17
law 10925
refl 8040
law 10927
subst 10924 8040 17 10926 10928
subst 10922 17 8040 10929 2448
subst 10883 5 59 10895 10930
intro 10931
gen 10932
mp 10845 10846 10933
= 5 3848
imp 10935 89
imp 2385 10936
imp 10937 89
imp 10938 89
all 10939
imp 9028 1525
all 10941
all 10942
imp 10943 9048
imp 10944 89
imp 10945 89
imp 239 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
* 1 398
= 5 10955
imp 10956 89
imp 2275 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10954 10962
* 1 312
= 5 10964
imp 10965 89
imp 3553 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 3047 10971
all 10972
spec 808 127 2448
spec 10973 5 10974
spec 10963 1 10975
mp 10749 10976 2448
+ 511 2027
= 169 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 1525
all 10983
all 10984
s 2223
+ 10986 1
+ 312 531
s 10988
* 10989 5
s 10990
= 10987 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 2223
= 17 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
imp 11004 89
imp 10985 11005
imp 11006 89
imp 11007 89
imp 239 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
+ 1509 2029
= 169 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 2261
all 11022
all 11023
s 10750
* 11025 5
s 11026
= 333 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 112
= 17 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
imp 11040 89
imp 11024 11041
imp 11042 89
imp 11043 89
imp 239 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
* 882 259
* 1781 398
= 11054 1
* 112 3848
* 127 691
= 11057 8028
subst 1748 5 3848 2448 2999
refl 11056
law 11060
subst 11058 3848 5 11059 11061
* 1 1219
= 1 11057
= 11057 1
* 798 259
* 455 1
* 5 8028
= 11067 11068
spec 86 1 2448
spec 85 112 11070
spec 11069 259 11071
= 11054 10955
* 1 127
= 8028 11074
spec 66 112 2448
spec 11075 1 11076
refl 11053
law 11078
subst 11073 882 798 11077 11079
= 1 11054
* 1781 1
* 127 59
= 11082 11083
* 7723 1
* 259 59
= 11085 11086
all 11087
spec 86 112 2448
spec 11088 1 11089
spec 11084 259 11090
subst 11081 11053 11056 11091 11079
subst 11065 11053 11066 11080 11092
subst 11065 11066 11063 11072 11093
subst 11064 11056 11063 11094 11061
subst 11055 11066 11063 11072 11080
subst 11055 11063 11056 11095 11096
subst 11055 11056 148 11062 11097
imp 1069 2261
all 11099
all 11100
* 10429 511
s 11102
+ 11103 1
= 11104 6055
imp 11105 89
all 11106
imp 11107 89
+ 6060 11102
= 17 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
imp 11116 89
imp 11101 11117
imp 11118 89
imp 11119 89
imp 239 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
+ 127 168
= 8104 1
+ 51 7294
+ 259 332
= 1 11132
= 11132 1
+ 127 8003
+ 51 112
+ 259 11136
= 11137 1
+ 51 133
+ 51 7352
= 11140 307
= 1501 8661
spec 15 127 2448
spec 11142 17 11143
refl 11139
law 11145
subst 11141 133 7294 11144 11146
+ 259 307
+ 51 1501
= 11148 11149
+ 398 8
+ 5 2185
= 11151 11152
all 11153
spec 34 127 2448
spec 11154 51 11155
spec 11150 17 11156
subst 11138 11139 11131 11147 11157
= 11132 1501
= 332 1
spec 7334 51 7335
+ 112 51
= 1 11162
= 11162 1
s 10923
= 11165 193
refl 8041
law 11167
subst 11166 8040 17 10926 11168
addS 17 0
law 11170
subst 11164 8041 168 11169 11171
refl 4011
law 11173
subst 11163 4011 168 11172 11174
subst 11160 4011 8003 11161 11175
refl 11129
law 11177
subst 11159 168 8003 11176 11178
subst 11134 11135 11131 11158 11179
subst 11133 11129 11131 11180 11178
+ 7294 51
+ 7311 51
= 11183 1
+ 51 127
+ 17 11185
+ 112 307
+ 51 113
= 11187 11188
+ 127 8
+ 5 128
= 11190 11191
all 11192
spec 34 17 2448
spec 11193 51 11194
spec 11189 127 11195
+ 127 51
+ 17 11197
+ 259 51
+ 112 11199
= 11200 113
spec 11142 51 11143
refl 11198
law 11203
subst 11201 11197 11185 11202 11204
+ 112 1501
= 7312 11206
+ 7970 1
= 11208 11190
all 11209
spec 23 17 2448
spec 11210 127 11211
spec 11207 51 11212
subst 11184 11198 11186 11205 11213
subst 11184 11186 11131 11196 11214
s 7294
= 1 11183
+ 7294 0
s 11218
+ 7311 0
s 11220
= 11221 193
add0 7294
law 11223
refl 11219
law 11225
subst 11222 11218 7294 11224 11226
addS 7294 0
law 11228
subst 11184 11219 11216 11227 11229
refl 11182
law 11231
subst 11217 11182 11216 11230 11232
= 8104 193
refl 1839
law 11235
subst 11234 133 7294 11144 11236
subst 11130 11216 11182 11233 11237
subst 11130 11182 11131 11215 11238
subst 11130 11131 11129 11181 11239
+ 511 312
= 169 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 1525
all 11246
all 11247
+ 312 259
s 11249
* 11250 5
s 11251
= 10404 11252
imp 11253 89
all 11254
imp 11255 89
* 1 11252
+ 11257 10402
= 17 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11256 11263
imp 11264 89
imp 11265 89
imp 11248 11266
imp 11267 89
imp 11268 89
imp 239 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
+ 1509 403
= 169 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 2261
all 11283
all 11284
s 1395
* 11286 5
s 11287
= 333 11288
imp 11289 89
all 11290
imp 11291 89
* 1 11288
+ 11293 112
= 17 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11292 11299
imp 11300 89
imp 11301 89
imp 11285 11302
imp 11303 89
imp 11304 89
imp 239 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
s 11278
= 169 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 2261
all 11319
all 11320
s 11286
* 11322 5
s 11323
= 3329 11324
imp 11325 89
all 11326
imp 11327 89
* 1 11324
+ 11329 3323
= 17 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11328 11335
imp 11336 89
imp 11337 89
imp 11321 11338
imp 11339 89
imp 11340 89
imp 239 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11313 11349
spec 10206 133 10207
spec 11350 882 11351
= 10540 11288
imp 11353 89
all 11354
imp 11355 89
+ 11293 10538
= 17 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11356 11362
imp 11363 89
imp 11364 89
imp 11285 11365
imp 11366 89
imp 11367 89
imp 239 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 2275 11376
spec 11377 1 2448
mp 2385 11378 2448
mp 11277 11352 11379
subst 11128 1839 11129 11240 11380
subst 11052 11053 148 11098 11381
intro 11382
mp 10935 2448 2448
intro 11384
intro 11385
mp 10937 2448 11386
intro 11387
dne 11388
mp 10935 11383 11389
intro 11390
mp 2385 2448 2448
intro 11392
intro 11393
mp 10937 2448 11394
intro 11395
dne 11396
mp 2385 11391 11397
intro 11398
mp 10938 11399 2448
mp 11016 2448 11400
intro 11401
gen 11402
mp 10940 10977 11403
intro 11404
dne 11405
intro 11406
gen 11407
intro 11408
gen 11409
mp 10790 10934 11410
intro 11411
gen 11412
gen 11413
gen 11414
mp 1441 10735 11415
intro 11416
imp 9028 419
all 11418
all 11419
= 563 9034
imp 11421 89
all 11422
imp 11423 89
+ 9039 127
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 11420 11433
imp 11434 89
imp 11435 89
imp 239 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11420 9048
imp 11445 89
imp 11446 89
imp 239 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 104
imp 11444 11456
all 11457
all 11458
imp 1378 11459
all 11460
= 563 226
imp 11462 89
all 11463
imp 11464 89
+ 231 127
= 17 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11465 11471
imp 11472 89
imp 11473 89
imp 331 11474
imp 11475 89
imp 11476 89
imp 239 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 357 104
imp 11485 11486
all 11487
all 11488
ind 1378
imp 10804 721
spec 723 17 2448
spec 11491 1 11492
mp 357 11493 2448
subst 3480 1 51 11494 3668
spec 11491 5 11492
mp 11485 11496 2448
subst 1788 51 1 11495 11497
intro 11498
intro 11499
gen 11500
gen 11501
mp 11489 11490 11502
imp 1448 1541
imp 11504 89
imp 11505 89
imp 239 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
= 17 11074
imp 11515 89
imp 11514 11516
imp 11517 89
imp 11518 89
all 11519
imp 9136 527
all 11521
all 11522
imp 11523 9156
imp 11524 89
imp 11525 89
imp 239 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 10252 3119
imp 11535 89
imp 11536 89
imp 239 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 10936
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11534 11550
imp 9301 772
imp 11552 89
imp 11553 89
imp 239 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 2312 10957
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11562 11567
all 11568
spec 808 112 2448
spec 11569 17 11570
spec 11551 5 11571
mp 11444 11572 2448
= 17 3848
imp 11574 89
imp 11545 11575
imp 11576 89
imp 11577 89
all 11578
= 563 9142
imp 11580 89
all 11581
imp 11582 89
+ 9147 127
= 17 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11583 11589
imp 11590 89
imp 11591 89
imp 11523 11592
imp 11593 89
imp 11594 89
imp 239 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 10028 1525
all 11604
all 11605
= 333 10037
imp 11607 89
all 11608
imp 11609 89
+ 10042 112
= 17 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11610 11616
imp 11617 89
imp 11618 89
imp 11606 11619
imp 11620 89
imp 11621 89
imp 239 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 10282 4549
imp 11631 89
imp 11632 89
imp 239 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 10957
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11630 11646
spec 10973 112 10974
spec 11647 5 11648
mp 11603 11649 2448
* 17 398
= 11651 1
mp 11574 2448 2448
intro 11653
intro 11654
mp 11576 2448 11655
intro 11656
dne 11657
subst 1729 17 3848 11658 5939
= 11651 10955
imp 10252 7046
imp 11661 89
imp 11662 89
imp 239 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
= 1557 2031
imp 11672 89
all 11673
imp 11674 89
+ 2036 259
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11683 89
imp 10282 11684
imp 11685 89
imp 11686 89
imp 239 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11641 1788
imp 11695 11696
imp 10644 104
imp 10324 11698
all 11699
spec 11700 5 2448
spec 11697 1 11701
= 112 260
imp 11703 89
imp 11671 11704
mp 11671 2448 2448
intro 11706
intro 11707
mp 11705 2448 11708
intro 11709
dne 11710
mp 11671 11702 11711
mp 11545 2448 2448
intro 11713
intro 11714
mp 11576 2448 11715
intro 11716
dne 11717
mp 11545 11712 11718
refl 260
law 11720
subst 11660 5 1 11719 11721
subst 11652 3848 17 11659 11722
mp 11703 2448 2448
intro 11724
intro 11725
mp 11705 2448 11726
intro 11727
dne 11728
subst 3919 260 17 11723 11729
mp 6571 2448 11730
intro 11731
gen 11732
mp 11579 11650 11733
intro 11734
dne 11735
mp 37 2448 11736
intro 11737
gen 11738
mp 11520 11573 11739
intro 11740
dne 11741
intro 11742
intro 11743
gen 11744
gen 11745
intro 11746
gen 11747
mp 11461 11503 11748
gen 11749
mp 1380 11417 11750
intro 11751
imp 783 89
all 11753
imp 11754 89
imp 1348 11755
all 11756
imp 720 89
all 11758
imp 11759 89
ind 1348
spec 11758 51 2448
mp 294 11762 7616
intro 11763
mp 11760 11761 11764
imp 11455 89
all 11766
imp 11767 89
spec 11766 8364 2448
= 9100 9034
imp 11770 89
all 11771
imp 11772 89
+ 9039 9098
= 17 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11773 11779
imp 11780 89
imp 11781 89
imp 11420 11782
imp 11783 89
imp 11784 89
imp 239 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 797 11793
= 9273 758
imp 11795 89
all 11796
imp 11797 89
+ 763 9271
= 17 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11798 11804
imp 11805 89
imp 11806 89
imp 10738 11807
imp 11808 89
imp 11809 89
imp 239 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 1394 11818
all 11819
spec 1248 17 2448
spec 11820 5 11821
spec 11794 1 11822
mp 831 11823 2448
mp 1245 11769 11824
intro 11825
mp 11768 2448 11826
intro 11827
gen 11828
mp 1347 2448 11829
intro 11830
dne 11831
intro 11832
gen 11833
mp 11757 11765 11834
gen 11835
mp 1350 11752 11836
intro 11837
= 1861 17
imp 11839 89
all 11840
imp 11841 89
= 113 148
imp 11843 89
all 11844
imp 11845 89
= 128 146
imp 11847 89
all 11848
imp 11849 89
imp 7698 1117
imp 11850 11851
spec 7396 70 7397
spec 11852 5 11853
= 128 1781
imp 11855 89
all 11856
imp 11857 89
imp 311 11858
spec 903 17 2448
spec 11859 1 11860
mp 311 11861 8766
mp 11846 11854 11862
= 148 1
imp 11864 7698
spec 110 70 2448
spec 11865 5 11866
mp 1338 11867 2448
mp 11842 11863 11868
intro 11869
mul0 17
law 11871
= 148 882
refl 70
law 11874
subst 11873 1 0 2448 11875
subst 11864 6418 0 11872 11876
= 1 148
subst 11878 70 5 2448 11875
subst 1788 70 0 11877 11879
mp 396 2448 11880
intro 11881
mp 192 11870 11882
mp 117 2448 11883
intro 11884
gen 11885
mp 1340 2448 11886
intro 11887
dne 11888
intro 11889
intro 11890
gen 11891
gen 11892
mp 1345 11838 11893
intro 11894
imp 299 89
spec 198 1 2448
mp 192 11897 2448
imp 1642 89
all 11899
imp 11900 89
imp 9007 89
all 11902
imp 11903 89
= 1265 691
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 1263 11909
imp 11910 89
imp 11911 89
imp 2413 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 1259 11917
imp 1500 11918
imp 11919 89
imp 1255 11920
imp 11921 89
imp 11922 89
imp 2399 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
spec 1291 17 2448
mp 9519 9522 2448
mp 386 11929 11930
spec 11928 1 11931
subst 11904 193 5 8884 11932
mp 11901 2448 11933
intro 11934
gen 11935
mp 196 11898 11936
intro 11937
dne 11938
mp 1335 2448 11939
intro 11940
spec 1333 0 2448
imp 394 300
imp 10804 863
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 311 11948
imp 386 11949
imp 11950 89
imp 302 11951
imp 11952 89
imp 11953 89
imp 11943 11954
imp 11955 89
spec 1328 5 2448
subst 11956 0 1 6156 11957
mp 379 11942 11958
intro 11959
mp 1335 2448 11960
intro 11961
mp 192 11941 11962
intro 11963
dne 11964
mp 1335 2448 11965
intro 11966
imp 394 11956
spec 1331 5 2448
spec 11968 1 11969
mp 299 11970 2448
mp 379 11942 11971
intro 11972
mp 1335 2448 11973
intro 11974
mp 11896 11967 11975
intro 11976
dne 11977
gen 11978
gen 11979
mp 1337 11895 11980
intro 11981
mp 301 2448 6487
mp 302 2448 6487
= 224 51
imp 11985 89
all 11986
imp 11987 89
spec 181 51 2448
imp 121 1253
imp 386 11990
imp 108 1253
imp 306 11992
all 11993
spec 125 223 2448
spec 11994 5 11995
spec 11991 51 11996
mp 306 11997 2448
mp 299 11998 2448
mp 11988 11989 11999
intro 12000
dne 12001
intro 12002
intro 12003
mp 373 11984 12004
intro 12005
mp 376 11983 12006
intro 12007
intro 12008
gen 12009
gen 12010
mp 1332 11982 12011
intro 12012
mp 1297 2448 6487
mp 1298 2448 6487
spec 181 0 2448
= 2 0
imp 12017 89
all 12018
imp 12019 89
imp 97 311
imp 1302 12021
spec 3445 0 3446
spec 12022 0 12023
mp 1302 12024 2448
spec 92 0 2448
mp 12020 12025 12026
mp 1302 12016 12027
intro 12028
dne 12029
intro 12030
intro 12031
mp 1322 12015 12032
intro 12033
mp 1325 12014 12034
intro 12035
gen 12036
mp 1329 12013 12037
intro 12038
s 6
= 12040 0
imp 12041 191
= 307 263
imp 12043 89
all 12044
imp 12045 89
= 8 1264
imp 12047 89
all 12048
imp 12049 89
s 1264
+ 12051 1
= 12052 455
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12050 12057
imp 12058 89
imp 12059 89
imp 450 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12046 12065
imp 386 12066
imp 12067 89
imp 12042 12068
imp 12069 89
imp 12070 89
imp 395 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 1289 12076
all 12077
= 51 0
imp 12079 191
= 307 51
imp 12081 89
all 12082
imp 12083 89
= 224 358
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 1296 12089
imp 12090 89
imp 12091 89
imp 831 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12084 12097
imp 306 12098
imp 12099 89
imp 12080 12100
imp 12101 89
imp 12102 89
imp 1597 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
ind 1289
imp 12079 300
= 224 1307
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 1296 12115
imp 12116 89
imp 12117 89
imp 720 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12084 12123
imp 1253 12124
imp 12125 89
imp 12110 12126
imp 12127 89
imp 12128 89
imp 1297 12129
imp 12130 89
spec 12106 0 2448
spec 381 1 2448
spec 380 51 12133
mp 1253 12134 2448
mp 12131 12132 12135
intro 12136
mp 12108 12109 12137
= 263 0
imp 12139 191
= 307 1264
imp 12141 89
all 12142
imp 12143 89
= 8 756
imp 12145 89
all 12146
imp 12147 89
s 756
+ 12149 1
= 12150 260
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
imp 12157 89
imp 1394 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12144 12163
imp 495 12164
imp 12165 89
imp 12140 12166
imp 12167 89
imp 12168 89
imp 1628 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 9125 191
= 8 423
imp 12176 89
all 12177
imp 12178 89
+ 756 1
= 12180 260
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
imp 12187 89
imp 1394 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 8498 12193
imp 495 12194
imp 12195 89
imp 12175 12196
imp 12197 89
imp 12198 89
imp 1628 12199
imp 12200 89
imp 12201 12193
imp 8498 12202
imp 495 12203
spec 9011 6 9012
spec 12204 1 12205
mp 386 12206 2448
spec 486 5 2448
mp 1259 12207 12208
mp 1286 12209 2448
= 1264 0
imp 12211 191
= 307 756
imp 12213 89
all 12214
imp 12215 89
= 8 9032
imp 12217 89
all 12218
imp 12219 89
s 9032
+ 12221 1
= 12222 691
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12220 12227
imp 12228 89
imp 12229 89
imp 2413 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12216 12235
imp 1500 12236
imp 12237 89
imp 12212 12238
imp 12239 89
imp 12240 89
imp 2399 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12139 1254
imp 9059 12158
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12144 12252
imp 495 12253
imp 12254 89
imp 12247 12255
imp 12256 89
imp 12257 89
imp 9018 12258
imp 12259 89
spec 12244 6 2448
imp 191 9125
imp 9167 9859
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 311 12267
imp 1500 12268
imp 12269 89
imp 12262 12270
imp 12271 89
imp 12272 89
imp 9126 12273
imp 12274 89
= 9093 1264
imp 12276 89
all 12277
imp 12278 89
= 9337 5
imp 12280 89
all 12281
imp 12282 89
= 8 9336
imp 12284 89
all 12285
imp 12286 89
= 455 1
imp 12287 12288
imp 12283 12289
spec 214 798 2448
spec 12290 263 12291
= 12150 5
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12297 12148
spec 490 263 2448
spec 12298 798 12299
mp 12057 12300 2448
mp 12279 12292 12301
mp 1269 12302 2448
imp 9059 12275
imp 1500 12304
imp 2312 3648
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 311 12310
imp 2244 12311
imp 12312 89
imp 855 12313
imp 12314 89
imp 12315 89
imp 2297 12316
imp 12317 89
imp 2413 12318
imp 2244 12319
all 12320
spec 880 112 2448
spec 12321 6 12322
spec 12305 798 12323
mp 495 12324 2448
mp 9124 12325 9334
subst 12275 798 263 12303 12326
mp 12260 12261 12327
intro 12328
mp 12246 2448 12329
intro 12330
imp 12139 396
imp 558 12158
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12144 12337
imp 495 12338
imp 12339 89
imp 12332 12340
imp 12341 89
imp 12342 89
imp 504 12343
imp 12344 89
spec 12244 5 2448
imp 12211 505
imp 1552 12230
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12216 12352
imp 1500 12353
imp 12354 89
imp 12347 12355
imp 12356 89
imp 12357 89
imp 1506 12358
imp 12359 89
imp 12154 12360
imp 12148 12361
imp 558 12362
imp 12216 12363
imp 1500 12364
= 307 9032
imp 12366 89
all 12367
imp 12368 89
= 756 0
imp 12370 396
= 8 9140
imp 12372 89
all 12373
imp 12374 89
s 9140
+ 12376 1
= 12377 313
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12375 12382
imp 12383 89
imp 12384 89
imp 2312 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12369 12390
imp 2244 12391
imp 12392 89
imp 12371 12393
imp 12394 89
imp 12395 89
imp 2297 12396
imp 12397 89
imp 12226 12398
imp 12220 12399
imp 2413 12400
imp 12369 12401
imp 2244 12402
all 12403
spec 9473 263 9474
spec 12404 5 12405
spec 12365 1 12406
mp 495 12407 2448
spec 486 168 2448
mp 12144 12408 12409
mp 450 12410 2448
= 333 1264
imp 12412 89
all 12413
imp 12414 89
= 25 423
imp 12416 89
all 12417
imp 12418 89
imp 1586 108
imp 12419 12420
spec 125 1 2448
spec 124 168 12422
spec 12421 263 12423
mp 1263 12424 2448
spec 102 168 2448
mp 12415 12425 12426
mp 12050 12411 12427
mp 12056 12428 2448
mp 12345 12346 12429
intro 12430
mp 12246 2448 12431
intro 12432
mp 12057 12331 12433
intro 12434
dne 12435
intro 12436
mp 1269 2448 2448
intro 12438
intro 12439
mp 1271 2448 12440
intro 12441
dne 12442
mp 1269 12437 12443
intro 12444
mp 1263 2448 2448
intro 12446
intro 12447
mp 1271 2448 12448
intro 12449
dne 12450
mp 1263 12445 12451
intro 12452
mp 1272 2448 2448
intro 12454
intro 12455
mp 1274 2448 12456
intro 12457
dne 12458
mp 1272 12453 12459
intro 12460
mp 1274 2448 9438
intro 12462
dne 12463
mp 450 12461 12464
intro 12465
mp 1275 12466 2448
mp 12246 2448 12467
intro 12468
gen 12469
mp 1277 12210 12470
intro 12471
dne 12472
mp 12174 2448 12473
intro 12474
gen 12475
mp 1288 2448 12476
intro 12477
dne 12478
intro 12479
gen 12480
mp 12078 12138 12481
intro 12482
gen 12483
mp 1292 12039 12484
intro 12485
= 3682 9034
imp 12487 89
all 12488
imp 12489 89
+ 9039 3029
= 17 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 89
imp 11420 12499
imp 12500 89
imp 12501 89
imp 239 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
= 3054 9142
imp 12511 89
all 12512
imp 12513 89
+ 9147 3048
= 17 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12522 89
imp 11523 12523
imp 12524 89
imp 12525 89
imp 239 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
= 7 958
imp 12535 89
all 12536
imp 12537 89
* 1 958
+ 12539 5
= 398 12540
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12538 12545
imp 12546 89
imp 12547 258
imp 9136 12548
all 12549
all 12550
imp 12551 89
imp 12522 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 1084 258
imp 10028 12560
all 12561
all 12562
imp 12563 89
imp 11618 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
= 511 1154
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 1152 12577
imp 12578 89
imp 12579 258
imp 402 12580
all 12581
all 12582
imp 12583 89
imp 438 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
all 12592
all 12593
spec 1177 5 2448
spec 12594 1 12595
spec 1175 332 12596
spec 12572 3670 12597
= 3137 10037
imp 12599 89
all 12600
imp 12601 89
+ 10042 3131
= 17 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12602 12608
imp 12609 89
imp 12610 89
imp 11606 12611
imp 12612 89
imp 12613 89
imp 239 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 10070 2261
all 12623
all 12624
= 3187 10076
imp 12626 89
all 12627
imp 12628 89
+ 10081 3181
= 17 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12637 89
imp 12625 12638
imp 12639 89
imp 12640 89
imp 239 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
= 112 232
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 230 12654
imp 12655 89
= 259 251
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 249 12661
imp 12662 89
= 259 1517
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 1516 12668
imp 12669 89
imp 12663 12670
imp 10028 12671
all 12672
all 12673
= 112 12603
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12602 12679
imp 12680 89
imp 12681 89
imp 12674 12682
imp 12683 89
imp 12684 89
imp 12656 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
spec 12647 5 2448
spec 12688 1 2448
* 51 112
s 12693
= 224 12694
imp 12695 89
all 12696
imp 12697 89
* 1 12694
+ 12699 51
= 127 12700
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12698 12705
imp 12706 89
= 307 748
imp 12708 89
all 12709
imp 12710 89
= 307 2027
imp 12712 89
all 12713
imp 12714 89
* 51 127
s 12716
= 7 12717
imp 12718 89
all 12719
imp 12720 89
* 1 12717
+ 12722 5
= 259 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12721 12728
imp 12729 89
* 51 17
s 12731
= 7 12732
imp 12733 89
all 12734
imp 12735 89
* 1 12732
+ 12737 5
= 112 12738
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12736 12743
imp 12744 89
imp 12730 12745
imp 12715 12746
spec 12550 0 2448
spec 12747 51 12748
spec 486 259 2448
mp 12711 12749 12750
mp 12707 12751 2448
mp 239 2448 12752
= 5 312
imp 12754 89
* 263 259
s 12756
= 514 12757
imp 12758 89
all 12759
imp 12760 89
* 1 12757
+ 12762 512
= 398 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12761 12768
imp 12769 89
+ 263 1
= 12771 2029
imp 12772 89
all 12773
imp 12774 89
= 1265 2775
imp 12776 89
all 12777
imp 12778 89
* 1264 398
s 12780
= 7 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 5
= 312 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
* 1264 127
s 12795
= 7 12796
imp 12797 89
all 12798
imp 12799 89
* 1 12796
+ 12801 5
= 259 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 12800 12807
imp 12808 89
imp 12794 12809
imp 12779 12810
* 1 403
imp 1161 12547
imp 10070 12813
all 12814
spec 12815 6 2448
spec 12811 12812 12816
= 1265 6
imp 12818 89
all 12819
imp 12820 89
imp 7438 12821
spec 175 6 2448
spec 12822 312 12823
mp 1445 12824 2448
mp 12775 12817 12825
* 332 398
s 12827
= 7 12828
imp 12829 89
all 12830
imp 12831 89
* 1 12828
+ 12833 5
= 312 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12832 12839
imp 12840 89
= 1512 12781
imp 12842 89
all 12843
imp 12844 89
+ 12786 1510
= 312 12846
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 12845 12851
imp 12852 89
imp 12841 12853
imp 6639 12854
* 263 312
s 12856
= 2248 12857
imp 12858 89
all 12859
imp 12860 89
* 1 12857
+ 12862 2246
= 403 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12861 12868
imp 12869 89
imp 1161 12870
imp 2006 12871
all 12872
spec 12873 5 2448
spec 12855 1 12874
mp 1445 12875 2448
all 12815
imp 10110 1194
all 12878
all 12879
= 333 2775
imp 12881 89
all 12882
imp 12883 89
imp 683 12841
imp 12884 12885
imp 12880 12886
= 169 4615
imp 12888 89
all 12889
imp 12890 89
* 168 511
s 12892
= 7 12893
imp 12894 89
all 12895
imp 12896 89
* 1 12893
+ 12898 5
= 1509 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12897 12904
imp 12905 89
imp 12906 1161
imp 12891 12907
all 12908
all 12909
imp 12547 1161
imp 10070 12911
imp 12910 12912
all 12913
* 168 1509
s 12915
= 7 12916
imp 12917 89
all 12918
imp 12919 89
* 1 12916
+ 12921 5
= 2245 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12920 12927
imp 12928 89
imp 12929 1193
imp 1069 12930
all 12931
all 12932
imp 1084 1193
imp 1201 12934
imp 12933 12935
all 12936
all 12937
* 168 2245
s 12939
= 7 12940
imp 12941 89
all 12942
imp 12943 89
* 1 12940
+ 12945 5
= 2007 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12944 12951
imp 12952 89
= 1509 1077
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 1075 12958
imp 12959 89
imp 12953 12960
imp 1069 12961
all 12962
all 12963
= 403 1125
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 1123 12969
imp 12970 89
imp 12971 12906
imp 1201 12972
imp 12964 12973
all 12974
all 12975
all 12976
* 168 2007
s 12978
= 7 12979
imp 12980 89
all 12981
imp 12982 89
* 1 12979
+ 12984 5
= 2086 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 12983 12990
imp 12991 89
imp 12992 1084
imp 1069 12993
all 12994
all 12995
imp 1208 12929
imp 1201 12997
imp 12996 12998
all 12999
all 13000
all 13001
all 13002
= 2740 1186
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 1184 13008
imp 13009 89
imp 13010 1084
imp 1069 13011
all 13012
all 13013
= 2007 1077
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 1075 13019
imp 13020 89
imp 1208 13021
imp 1201 13022
imp 13014 13023
all 13024
all 13025
all 13026
all 13027
all 13028
spec 1217 259 2448
spec 13029 127 13030
spec 13003 112 13031
spec 12977 17 13032
spec 12938 2027 13033
spec 12914 5 13034
spec 12887 1 13035
mp 12877 13036 2448
mp 9136 13037 2448
mp 258 13038 2448
mp 12547 12876 13039
mp 12770 12826 13040
intro 13041
= 25 403
imp 13043 89
all 13044
imp 13045 89
imp 1789 7438
imp 121 13047
spec 210 5 2448
spec 13048 312 13049
= 333 6
imp 13051 89
all 13052
imp 13053 89
imp 13054 121
spec 896 5 2448
spec 13055 312 13056
mp 9136 13057 2448
mp 13046 13050 13058
mp 12755 13059 2448
mp 1445 13042 13060
mp 526 2448 13061
intro 13062
* 17 1509
s 13064
+ 13065 1
* 12040 127
s 13067
= 13066 13068
imp 13069 89
all 13070
imp 13071 89
* 1 13068
+ 13073 13064
= 259 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13072 13079
imp 13080 89
subst 1748 5 312 2448 2999
* 10114 127
s 13083
= 1512 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 1510
= 259 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
* 2029 112
s 13098
= 7 13099
imp 13100 89
all 13101
imp 13102 89
* 1 13099
+ 13104 5
= 127 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13103 13110
imp 13111 89
= 2028 13099
imp 13113 89
all 13114
imp 13115 89
+ 13104 312
= 127 13117
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 13116 13122
imp 13123 89
* 2775 127
s 13125
= 2163 13126
imp 13127 89
all 13128
imp 13129 89
* 1 13126
+ 13131 403
= 259 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 13130 13137
imp 13138 89
= 7 13126
imp 13140 89
all 13141
imp 13142 89
+ 13131 5
= 259 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 13143 13149
imp 13150 89
imp 13151 8669
imp 13139 13152
* 4216 259
s 13154
= 169 13155
imp 13156 89
all 13157
imp 13158 89
* 1 13155
+ 13160 17
= 398 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13159 13166
imp 13167 89
= 7 13155
imp 13169 89
all 13170
imp 13171 89
+ 13160 5
= 398 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 13172 13178
imp 13179 89
imp 13180 104
imp 13168 13181
all 13182
= 169 12828
imp 13184 89
all 13185
imp 13186 89
+ 12833 17
= 312 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 13187 13193
imp 13194 89
imp 12841 104
imp 13195 13196
all 13197
all 13198
= 403 664
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 662 13204
imp 13205 89
= 403 676
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 675 13211
imp 13212 89
imp 13213 104
imp 13206 13214
all 13215
all 13216
all 13217
spec 689 112 2448
spec 13218 17 13219
spec 13199 312 13220
spec 13183 398 13221
spec 13153 1 13222
* 2029 259
s 13224
= 2028 13225
imp 13226 89
all 13227
imp 13228 89
* 1 13225
+ 13230 312
= 398 13231
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 13229 13236
imp 13237 89
= 2163 2029
imp 13239 89
all 13240
imp 13241 89
= 2776 2775
imp 13243 89
all 13244
imp 13245 89
* 2775 398
s 13247
= 7 13248
imp 13249 89
all 13250
imp 13251 89
* 1 13248
+ 13253 5
= 312 13254
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13252 13259
imp 13260 89
imp 13261 13151
imp 13246 13262
spec 12815 312 2448
spec 13263 398 13264
spec 92 2027 2448
mp 13242 13265 13266
mp 13238 13267 2448
mp 13124 13223 13268
= 169 1002
imp 13270 89
all 13271
imp 13272 89
* 1 1002
+ 13274 17
= 259 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
subst 13282 5 312 2448 2448
mp 13112 13269 13283
subst 13097 398 1 13284 2448
subst 13081 312 5 13082 13285
mp 526 2448 13286
intro 13287
mp 12755 13063 13288
intro 13289
dne 13290
intro 13291
intro 13292
gen 13293
gen 13294
mp 11523 2448 13295
mp 12522 13296 2448
intro 13297
mp 12525 12753 13298
intro 13299
mp 12528 12692 13300
intro 13301
mp 12690 12691 13302
intro 13303
intro 13304
mp 12551 2448 2448
intro 13306
intro 13307
mp 12553 2448 13308
intro 13309
dne 13310
mp 12551 13305 13311
intro 13312
mp 12522 2448 2448
intro 13314
intro 13315
mp 12553 2448 13316
intro 13317
dne 13318
mp 12522 13313 13319
intro 13320
mp 12554 13321 2448
mp 12649 2448 13322
intro 13323
gen 13324
mp 12556 2448 13325
intro 13326
dne 13327
mp 12622 2448 13328
intro 13329
gen 13330
mp 12559 12598 13331
intro 13332
dne 13333
intro 13334
mp 438 2448 2448
intro 13336
intro 13337
mp 821 2448 13338
intro 13339
dne 13340
mp 438 13335 13341
intro 13342
mp 820 2448 2448
intro 13344
intro 13345
mp 821 2448 13346
intro 13347
dne 13348
mp 820 13343 13349
intro 13350
mp 822 2448 2448
intro 13352
intro 13353
mp 824 2448 13354
intro 13355
dne 13356
mp 822 13351 13357
intro 13358
mp 239 2448 2448
intro 13360
intro 13361
mp 824 2448 13362
intro 13363
dne 13364
mp 239 13359 13365
intro 13366
mp 825 13367 2448
mp 12534 2448 13368
intro 13369
gen 13370
mp 827 2448 13371
intro 13372
dne 13373
mp 12510 2448 13374
intro 13375
gen 13376
mp 830 2448 13377
intro 13378
dne 13379
intro 13380
gen 13381
gen 13382
gen 13383
mp 1249 12486 13384
intro 13385
* 332 312
s 13387
= 7 13388
imp 13389 89
all 13390
imp 13391 89
* 1 13388
+ 13393 5
= 403 13394
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 13392 13399
imp 13400 89
imp 13401 89
all 13402
imp 1193 89
all 13404
imp 13405 89
= 1509 251
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 249 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
all 13416
spec 746 398 2448
spec 13417 259 13418
spec 13406 5 13419
= 169 13388
imp 13421 89
all 13422
imp 13423 89
+ 13393 17
= 403 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13424 13430
imp 13431 89
* 423 403
s 13433
= 7 13434
imp 13435 89
all 13436
imp 13437 89
* 1 13434
+ 13439 5
= 511 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13438 13445
imp 13446 89
= 169 961
imp 13448 89
all 13449
imp 13450 89
* 1 961
+ 13452 17
= 398 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
= 7 961
imp 13461 89
all 13462
imp 13463 89
+ 13452 5
= 398 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
* 423 398
s 13473
= 169 13474
imp 13475 89
all 13476
imp 13477 89
* 1 13474
+ 13479 17
= 312 13480
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 13478 13485
imp 13486 89
= 7 13474
imp 13488 89
all 13489
imp 13490 89
+ 13479 5
= 312 13492
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 13491 13497
imp 13498 89
imp 13499 104
imp 13487 13500
* 531 312
s 13502
= 169 13503
imp 13504 89
all 13505
imp 13506 89
* 1 13503
+ 13508 17
= 403 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13507 13514
imp 13515 89
= 7 13503
imp 13517 89
all 13518
imp 13519 89
+ 13508 5
= 403 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
imp 13528 104
imp 13516 13529
all 13530
* 332 403
s 13532
= 169 13533
imp 13534 89
all 13535
imp 13536 89
* 1 13533
+ 13538 17
= 511 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13537 13544
imp 13545 89
= 7 13533
imp 13547 89
all 13548
imp 13549 89
+ 13538 5
= 511 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13550 13556
imp 13557 89
imp 13558 104
imp 13546 13559
all 13560
all 13561
= 1509 664
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 662 13567
imp 13568 89
= 1509 676
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 675 13574
imp 13575 89
imp 13576 104
imp 13569 13577
all 13578
all 13579
all 13580
spec 689 259 2448
spec 13581 127 13582
spec 13562 17 13583
spec 13531 1 13584
spec 13501 5 13585
imp 13447 13499
imp 2452 13587
imp 402 12907
all 13589
spec 13590 17 2448
spec 13588 1 13591
mp 7434 13592 2448
mp 13401 13593 2448
mp 13472 13586 13594
mp 13460 13595 2448
subst 13447 1 5 13596 2448
mp 13432 2448 13597
intro 13598
gen 13599
mp 13403 13420 13600
intro 13601
dne 13602
intro 13603
intro 13604
intro 13605
gen 13606
gen 13607
gen 13608
gen 13609
gen 13610
gen 13611
gen 13612
mp 1218 13386 13613
intro 13614
imp 562 908
imp 311 13616
all 13617
+ 259 17
+ 13619 1
= 13620 5
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13618 13625
imp 13626 89
imp 13627 89
imp 311 13628
imp 13629 89
imp 13630 89
all 13631
+ 5279 1
= 13633 5
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 911 13638
imp 13639 89
imp 13640 89
imp 311 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
spec 921 113 2448
spec 13646 5 13647
imp 1193 258
imp 510 13649
all 13650
all 13651
imp 13652 89
imp 1362 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 1161 1132
imp 402 13662
all 13663
all 13664
imp 13665 89
all 13666
imp 1556 908
imp 311 13668
all 13669
imp 1193 1132
imp 510 13671
all 13672
all 13673
imp 13674 89
all 13675
imp 13676 89
imp 3943 13677
imp 13670 13678
imp 311 13679
= 2485 5
imp 13681 89
all 13682
imp 13683 89
imp 12906 1132
imp 1069 13685
all 13686
all 13687
imp 13688 89
all 13689
imp 13690 89
imp 13684 13691
imp 911 13692
imp 311 13693
all 13694
= 2076 5
imp 13696 89
all 13697
imp 13698 89
= 2245 1077
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 1075 13704
imp 13705 89
imp 13706 1132
imp 1069 13707
all 13708
all 13709
imp 13710 89
all 13711
imp 13712 89
imp 13699 13713
imp 911 13714
imp 311 13715
all 13716
all 13717
spec 1145 127 2448
spec 13718 112 13719
spec 13695 17 13720
spec 13680 1 13721
mp 311 13722 2448
mp 13618 13723 2448
= 1501 13619
imp 13725 89
all 13726
imp 13727 89
= 2185 5279
imp 13729 89
all 13730
imp 13731 89
imp 13637 3943
imp 13732 13733
= 2485 17
imp 13735 89
all 13736
imp 13737 89
imp 108 13684
imp 13738 13739
all 13740
spec 125 127 2448
spec 13741 7970 13742
spec 13734 1 13743
= 7970 7970
spec 13726 5 2448
refl 7970
law 13747
mp 13745 13746 13748
intro 13749
mp 13728 13744 13750
mp 13624 13751 2448
mp 3865 13724 13752
imp 12906 258
imp 1445 13754
all 13755
all 13756
imp 13757 89
imp 7013 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
* 531 112
s 13767
= 563 13768
imp 13769 89
all 13770
imp 13771 89
* 1 13768
+ 13773 127
= 5 13774
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 13772 13779
imp 13780 89
= 127 12540
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 12538 13786
imp 13787 89
= 112 12540
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 12538 13793
imp 13794 89
imp 13788 13795
imp 510 13796
all 13797
all 13798
imp 13799 89
imp 13781 13800
imp 13801 89
imp 13802 89
all 13803
imp 1556 993
imp 311 13805
all 13806
imp 2316 1055
imp 311 13808
all 13809
* 748 127
s 13811
= 169 13812
imp 13813 89
all 13814
imp 13815 89
* 1 13812
+ 13817 17
= 5 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13816 13823
imp 13824 89
= 259 1077
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 1075 13830
imp 13831 89
imp 13832 1091
imp 1445 13833
all 13834
all 13835
imp 13836 89
imp 13825 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 454 13842
imp 13810 13843
imp 499 13844
imp 454 949
imp 311 13846
all 13847
= 5 13453
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 13451 13853
imp 13854 89
= 398 1154
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 1152 13860
imp 13861 89
= 112 1154
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 1152 13867
imp 13868 89
imp 13862 13869
imp 1069 13870
all 13871
all 13872
imp 13873 89
imp 13855 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 562 13879
imp 13848 13880
imp 945 13881
all 13882
spec 1107 1 2448
spec 1106 5 13884
spec 13883 112 13885
spec 13845 17 13886
mp 390 13887 2448
mp 13807 13888 2448
= 13633 17
imp 13890 89
all 13891
imp 13892 89
= 113 5279
imp 13894 89
all 13895
imp 13896 89
= 128 5016
imp 13898 89
all 13899
imp 13900 89
= 5017 5
imp 13902 89
all 13903
imp 13904 89
imp 13905 1117
imp 13901 13906
spec 7396 13619 7397
spec 13907 5 13908
+ 17 259
= 13910 13619
spec 13895 259 2448
spec 7334 259 7335
mp 13911 13912 13913
intro 13914
mp 13897 13909 13915
mp 13893 13916 2448
mp 117 13889 13917
= 2317 3105
imp 13919 89
all 13920
imp 13921 89
+ 3110 398
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13922 13928
imp 13929 89
imp 12929 258
imp 3100 13931
all 13932
all 13933
imp 13934 89
imp 13930 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
spec 13941 1 2448
imp 1193 13795
imp 510 13945
all 13946
all 13947
imp 13948 89
imp 13781 13949
imp 13950 89
spec 13761 17 2448
mp 13781 2448 2448
= 259 12834
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 12832 13958
imp 13959 89
= 127 12834
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 12832 13965
imp 13966 89
imp 13960 13967
imp 6619 13968
= 259 1154
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 1152 13974
imp 13975 89
imp 13862 13976
imp 3100 13977
all 13978
spec 13979 5 2448
spec 13969 1 13980
mp 510 13981 2448
* 332 511
s 13983
= 7 13984
imp 13985 89
all 13986
imp 13987 89
* 1 13984
+ 13989 5
= 1509 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13988 13995
imp 13996 89
imp 13997 13960
imp 6619 13998
imp 12929 13862
imp 3100 14000
all 14001
spec 14002 5 2448
spec 13999 1 14003
mp 510 14004 2448
mp 1193 14005 2448
mp 13788 13982 14006
intro 14007
intro 14008
gen 14009
gen 14010
mp 13948 13953 14011
intro 14012
mp 13951 13952 14013
intro 14014
mp 13763 13944 14015
intro 14016
intro 14017
mp 13799 2448 2448
intro 14019
intro 14020
mp 13801 2448 14021
intro 14022
dne 14023
mp 13799 14018 14024
intro 14025
intro 13953
intro 14027
mp 13801 2448 14028
intro 14029
dne 14030
mp 13781 14026 14031
intro 14032
mp 13802 14033 2448
mp 13943 2448 14034
intro 14035
gen 14036
mp 13804 13918 14037
intro 14038
dne 14039
mp 13766 2448 14040
intro 14041
gen 14042
mp 13667 13753 14043
intro 14044
dne 14045
intro 14046
mp 13624 2448 2448
intro 14048
intro 14049
mp 13626 2448 14050
intro 14051
dne 14052
mp 13624 14047 14053
intro 14054
mp 13618 2448 2448
intro 14056
intro 14057
mp 13626 2448 14058
intro 14059
dne 14060
mp 13618 14055 14061
intro 14062
mp 13627 2448 2448
intro 14064
intro 14065
mp 13629 2448 14066
intro 14067
dne 14068
mp 13627 14063 14069
intro 14070
mp 311 2448 2448
intro 14072
intro 14073
mp 13629 2448 14074
intro 14075
dne 14076
mp 311 14071 14077
intro 14078
mp 13630 14079 2448
mp 13661 2448 14080
intro 14081
gen 14082
mp 13632 13648 14083
intro 14084
dne 14085
gen 14086
gen 14087
gen 14088
gen 14089
mp 1178 13615 14090
intro 14091
imp 1161 13795
imp 7969 14093
all 14094
all 14095
imp 14096 89
all 14097
imp 14098 89
imp 454 14099
all 14100
spec 14100 5 2448
spec 92 5 2448
mp 9613 14102 14103
intro 14104
= 169 423
imp 14106 89
all 14107
imp 14108 89
imp 14109 14093
all 14110
all 14111
imp 14112 89
all 14113
imp 14114 89
imp 1000 14115
imp 14100 14116
all 14117
= 2 17
imp 14119 89
all 14120
imp 14121 89
imp 243 1133
all 14123
all 14124
imp 14125 89
all 14126
imp 14127 89
imp 14122 14128
ind 14100
= 0 251
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 249 14135
imp 14136 89
imp 12547 14137
imp 243 14138
all 14139
all 14140
spec 14126 0 2448
= 333 0
imp 14143 89
all 14144
imp 14145 89
imp 97 7438
imp 14146 14147
spec 7447 0 7448
spec 14148 5 14149
mp 243 14150 2448
spec 97 5 2448
mp 14122 14151 14152
mp 7429 7430 14153
intro 14154
dne 14155
intro 14156
intro 14157
gen 14158
gen 14159
mp 14141 14142 14160
intro 14161
intro 14162
mp 14129 14130 14163
= 169 531
imp 14165 89
all 14166
imp 14167 89
imp 1193 1091
imp 14168 14169
all 14170
all 14171
imp 14172 89
all 14173
imp 14174 89
imp 12841 89
all 14176
imp 1161 89
all 14178
imp 14179 89
= 511 251
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 249 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
all 14190
spec 746 259 2448
spec 14191 127 14192
spec 14180 5 14193
imp 12906 13869
imp 752 14195
all 14196
all 14197
imp 14198 89
all 14199
imp 14200 89
* 423 259
s 14202
= 169 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 17
= 5 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
imp 13976 13869
imp 402 14217
all 14218
all 14219
imp 14220 89
imp 14216 14221
imp 14222 89
imp 14223 89
all 14224
= 59 398
imp 14226 89
all 14227
imp 14228 89
imp 1556 14229
imp 311 14230
all 14231
* 531 398
s 14233
= 169 14234
imp 14235 89
all 14236
imp 14237 89
* 1 14234
+ 14239 17
= 5 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14238 14245
imp 14246 89
= 398 1186
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 1184 14252
imp 14253 89
= 112 1186
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 1184 14259
imp 14260 89
imp 14254 14261
imp 510 14262
all 14263
all 14264
imp 14265 89
imp 14247 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 1556 14271
imp 14232 14272
imp 1487 14273
= 59 312
imp 14275 89
all 14276
imp 14277 89
imp 454 14278
imp 311 14279
all 14280
= 5 13425
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 13424 14286
imp 14287 89
= 312 12899
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 12897 14293
imp 14294 89
= 112 12899
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 12897 14300
imp 14301 89
imp 14295 14302
imp 1069 14303
all 14304
all 14305
imp 14306 89
imp 14288 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 2316 14312
imp 14281 14313
imp 2218 14314
all 14315
= 403 1077
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 1075 14321
imp 14322 89
imp 14323 1091
imp 1069 14324
all 14325
all 14326
imp 14327 89
imp 1065 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 454 14333
imp 1058 14334
imp 499 14335
all 14336
all 14337
spec 1107 5 2448
spec 14338 112 14339
spec 14316 17 14340
spec 14274 1 14341
mp 945 14342 2448
imp 2582 14229
imp 311 14344
spec 14345 1 2448
mp 311 14346 2448
= 128 398
imp 14348 89
all 14349
imp 14350 89
imp 3865 108
imp 5273 14352
spec 124 112 12422
spec 14353 259 14354
mp 562 14355 2448
mp 14351 14356 2448
mp 2316 14347 14357
intro 14358
intro 14359
gen 14360
mp 952 14343 14361
= 2485 127
imp 14363 89
all 14364
imp 14365 89
imp 13699 108
imp 13046 14367
spec 124 398 12422
spec 14368 112 14369
* 423 312
s 14371
= 7 14372
imp 14373 89
all 14374
imp 14375 89
* 1 14372
+ 14377 5
= 403 14378
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 14376 14383
imp 14384 89
imp 14385 2162
imp 1193 2774
all 14387
imp 13413 4215
all 14389
all 14390
spec 1112 398 2448
spec 14391 259 14392
spec 14388 17 14393
spec 14386 1 14394
mp 12841 14395 2448
mp 2582 14370 14396
mp 14366 14397 2448
mp 562 14362 14398
imp 12929 14261
imp 9028 14400
all 14401
all 14402
imp 14403 89
all 14404
imp 14405 89
spec 14404 1 2448
= 5 259
imp 14408 89
= 333 312
imp 14410 89
all 14411
imp 14412 89
= 398 13551
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 13550 14418
imp 14419 89
= 127 13551
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 13550 14425
imp 14426 89
imp 14420 14427
imp 14413 14428
= 259 12899
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 12897 14434
imp 14435 89
imp 14295 14436
imp 1445 14437
all 14438
spec 14439 5 2448
spec 14429 1 14440
mp 402 14441 2448
* 332 1509
s 14443
= 7 14444
imp 14445 89
all 14446
imp 14447 89
* 1 14444
+ 14449 5
= 2245 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14448 14455
imp 14456 89
imp 14457 14420
imp 14413 14458
imp 12953 14295
imp 1445 14460
all 14461
spec 14462 5 2448
spec 14459 1 14463
mp 402 14464 2448
mp 12906 14465 2448
mp 13976 14442 14466
intro 14467
spec 13048 259 13049
spec 13055 259 13056
mp 752 14470 2448
mp 2195 14469 14471
mp 14409 14472 2448
mp 402 14468 14473
mp 13869 2448 14474
intro 14475
* 6 403
s 14477
= 169 14478
imp 14479 89
all 14480
imp 14481 89
* 1 14478
+ 14483 17
= 127 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14482 14489
imp 14490 89
subst 1748 5 259 2448 2999
* 748 511
s 14493
= 7 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 5
= 1509 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
* 2027 403
s 14508
= 7 14509
imp 14510 89
all 14511
imp 14512 89
* 1 14509
+ 14514 5
= 127 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
= 563 14494
imp 14523 89
all 14524
imp 14525 89
+ 14499 127
= 1509 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14526 14532
imp 14533 89
* 2027 1509
s 14535
= 1557 14536
imp 14537 89
all 14538
imp 14539 89
* 1 14536
+ 14541 259
= 2245 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14540 14547
imp 14548 89
= 7 14536
imp 14550 89
all 14551
imp 14552 89
+ 14541 5
= 2245 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14561 3919
imp 14549 14562
* 2029 2245
s 14564
= 169 14565
imp 14566 89
all 14567
imp 14568 89
* 1 14565
+ 14570 17
= 2007 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14569 14576
imp 14577 89
= 7 14565
imp 14579 89
all 14580
imp 14581 89
+ 14570 5
= 2007 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14582 14588
imp 14589 89
imp 14590 104
imp 14578 14591
all 14592
* 332 2007
s 14594
= 169 14595
imp 14596 89
all 14597
imp 14598 89
* 1 14595
+ 14600 17
= 2086 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
= 7 14595
imp 14609 89
all 14610
imp 14611 89
+ 14600 5
= 2086 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14612 14618
imp 14619 89
imp 14620 104
imp 14608 14621
all 14622
all 14623
= 2740 664
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 662 14629
imp 14630 89
= 2740 676
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 675 14636
imp 14637 89
imp 14638 104
imp 14631 14639
all 14640
all 14641
all 14642
spec 689 511 2448
spec 14643 403 14644
spec 14624 259 14645
spec 14593 112 14646
spec 14563 1 14647
mp 14534 14648 2448
mp 14507 14649 2448
subst 14522 112 1 14650 2448
intro 14651
* 6 1509
s 14653
= 169 14654
imp 14655 89
all 14656
imp 14657 89
* 1 14654
+ 14659 17
= 2245 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14658 14665
imp 14666 89
refl 259
law 14668
subst 8292 259 5 14492 14669
subst 14667 5 259 14670 2448
mp 14507 14652 14671
subst 14491 259 5 14492 14672
mp 13869 2448 14673
intro 14674
mp 14409 14476 14675
intro 14676
dne 14677
intro 14678
intro 14679
gen 14680
gen 14681
mp 14198 14407 14682
intro 14683
intro 14684
mp 14220 2448 2448
intro 14686
intro 14687
mp 14222 2448 14688
intro 14689
dne 14690
mp 14220 14685 14691
intro 14692
mp 14216 2448 2448
intro 14694
intro 14695
mp 14222 2448 14696
intro 14697
dne 14698
mp 14216 14693 14699
intro 14700
mp 14223 14701 2448
mp 14406 2448 14702
intro 14703
gen 14704
mp 14225 14399 14705
intro 14706
dne 14707
mp 14201 2448 14708
intro 14709
gen 14710
mp 14177 14194 14711
intro 14712
dne 14713
mp 14175 2448 14714
intro 14715
gen 14716
mp 14098 9420 14717
intro 14718
dne 14719
intro 14720
= 25 168
imp 14722 89
all 14723
imp 14724 89
imp 186 108
imp 14725 14726
spec 124 193 12422
spec 14727 17 14728
spec 102 1 2448
mp 102 14729 14730
mp 1000 14731 2448
mp 454 14721 14732
intro 14733
intro 14734
gen 14735
mp 14118 14164 14736
mp 14101 14105 14737
intro 14738
intro 14739
intro 14740
gen 14741
gen 14742
gen 14743
gen 14744
mp 1146 14092 14745
intro 14746
mp 255 2448 2448
intro 14748
intro 14749
mp 257 2448 14750
intro 14751
dne 14752
+ 5 250
= 14754 127
spec 5271 250 2448
* 5 658
+ 17 14757
= 14758 1
subst 8264 127 251 2448 8672
spec 4013 250 4014
subst 14759 251 127 14760 14761
mp 14755 14756 14762
intro 14763
mp 5273 2448 14764
intro 14765
gen 14766
mp 254 14753 14767
intro 14768
dne 14769
intro 14770
gen 14771
gen 14772
gen 14773
gen 14774
mp 1113 14747 14775
intro 14776
s 8617
* 14778 1
* 14203 17
s 14780
= 14779 14781
imp 14782 89
all 14783
imp 14784 89
imp 1803 14785
all 14786
imp 14787 89
all 14788
imp 204 949
imp 311 14790
all 14791
* 6 398
s 14793
* 14794 1
* 12828 17
s 14796
= 14795 14797
imp 14798 89
all 14799
imp 14800 89
imp 1000 14801
all 14802
imp 14803 89
all 14804
imp 14805 89
imp 14792 14806
imp 945 14807
spec 1017 17 2448
spec 14808 5 14809
mp 499 14810 2448
mp 1058 14811 2448
= 333 14203
imp 14813 89
all 14814
imp 14815 89
+ 14208 112
= 5 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 1161 13869
imp 402 14825
all 14826
all 14827
imp 14828 89
imp 14824 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
* 658 5
s 14835
* 657 259
+ 14837 17
* 14836 14838
+ 259 14839
= 14840 664
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 662 14845
imp 14846 89
* 14234 112
s 14848
* 14233 312
+ 14850 127
* 14849 14851
+ 312 14852
= 14853 1077
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 1075 14858
imp 14859 89
imp 1084 14860
imp 1069 14861
all 14862
all 14863
imp 14864 89
imp 14847 14865
imp 14866 89
s 643
* 244 127
+ 14869 5
* 14868 14870
+ 127 14871
spec 14832 14872 2448
= 25 657
imp 14874 89
all 14875
imp 14876 89
imp 121 13054
spec 175 5 2448
spec 14878 244 14879
= 128 657
imp 14881 89
all 14882
imp 14883 89
imp 3865 121
imp 5955 14885
spec 6983 112 6984
spec 14886 244 14887
mp 3993 14888 2448
+ 12716 1
= 14890 657
imp 14891 89
all 14892
imp 14893 89
= 128 12716
imp 14895 89
all 14896
imp 14897 89
* 51 259
= 1501 14899
imp 14900 89
all 14901
imp 14902 89
+ 14899 1
= 14904 5
imp 14905 89
all 14906
imp 14907 89
imp 14908 3865
imp 14903 14909
imp 108 3943
imp 2189 14911
all 14912
spec 125 112 2448
spec 14913 12693 14914
spec 14910 244 14915
= 112 12693
spec 3920 12693 3921
= 1 12716
spec 56 112 2448
refl 12693
law 14921
subst 14919 12693 112 14920 14922
mp 14917 14918 14923
mp 14898 14916 14924
= 14904 424
imp 14926 89
all 14927
imp 14928 89
imp 3865 14929
imp 8502 14930
= 307 531
imp 14932 89
all 14933
imp 14934 89
+ 12731 1
= 14936 532
imp 14937 89
all 14938
imp 14939 89
imp 108 14940
imp 14935 14941
all 14942
= 14936 148
imp 14944 89
all 14945
imp 14946 89
imp 108 14947
imp 499 14948
all 14949
all 14950
spec 157 51 2448
spec 14951 168 14952
spec 14943 112 14953
spec 14931 112 14954
spec 486 17 2448
mp 8498 14955 14956
mp 3860 14957 5924
mp 14894 14925 14958
mp 14884 14889 14959
mp 14877 14880 14960
mp 662 2448 14961
* 1 14870
+ 14963 127
* 14964 245
+ 14965 5
= 14872 14966
spec 14842 14964 2448
s 1032
* 14969 14838
+ 259 14970
* 1 14838
+ 14972 259
* 14973 658
+ 14974 17
= 14971 14975
* 14203 1
s 14977
* 14202 398
+ 14979 5
* 14978 14980
+ 398 14981
* 1 14980
+ 14983 398
* 14984 14203
+ 14985 5
= 14982 14986
all 14987
* 14234 1
s 14989
* 14233 17
+ 14991 5
* 14990 14992
+ 17 14993
* 1 14992
+ 14995 17
* 14996 14234
+ 14997 5
= 14994 14998
all 14999
all 15000
spec 1030 244 2448
spec 15001 127 15002
spec 14988 5 15003
spec 14976 1 15004
mp 14967 14968 15005
intro 15006
mp 14844 14962 15007
intro 15008
mp 14847 2448 15009
* 1071 1
= 15011 14852
imp 15012 89
all 15013
imp 15014 89
* 13388 1
= 15016 5
imp 15017 89
all 15018
imp 15019 89
= 5052 13425
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 13424 15025
imp 15026 89
imp 15020 15027
imp 13432 15028
+ 14979 112
* 14781 15030
= 169 13434
imp 15032 89
all 15033
imp 15034 89
+ 13439 17
= 511 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15035 15041
imp 15042 89
* 13434 1
= 15044 5
imp 15045 89
all 15046
imp 15047 89
= 5074 15036
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15035 15053
imp 15054 89
imp 15048 15055
imp 15043 15056
all 15057
= 169 13984
imp 15059 89
all 15060
imp 15061 89
+ 13989 17
= 1509 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15062 15068
imp 15069 89
* 13984 1
= 15071 5
imp 15072 89
all 15073
imp 15074 89
+ 1509 5
= 15076 15063
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15062 15081
imp 15082 89
imp 15075 15083
imp 15070 15084
all 15085
all 15086
= 2245 664
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 662 15092
imp 15093 89
+ 2245 5
= 15095 664
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 662 15100
imp 15101 89
imp 1036 15102
imp 15094 15103
all 15104
all 15105
all 15106
spec 1050 398 2448
spec 15107 259 15108
spec 15087 5 15109
spec 15058 1 15110
spec 15029 15031 15111
mp 1084 15112 2448
= 15011 14849
imp 15114 89
all 15115
imp 15116 89
* 748 312
s 15118
* 15119 127
s 15120
= 15016 15121
imp 15122 89
all 15123
imp 15124 89
* 15121 5
= 15016 15126
imp 15127 89
all 15128
imp 15129 89
imp 15125 15130
= 15044 17
imp 15132 89
all 15133
imp 15134 89
= 15044 69
imp 15136 89
all 15137
imp 15138 89
imp 15135 15139
all 15140
spec 893 14778 2448
spec 15141 14781 15142
spec 15131 15030 15143
* 6 312
s 15145
* 15146 1
= 15147 15121
imp 15148 89
all 15149
imp 15150 89
imp 2062 15151
spec 15152 5 2448
mp 1069 15153 2448
mp 15117 15144 15154
mp 15015 15113 15155
intro 15156
intro 15157
gen 15158
gen 15159
mp 14864 15010 15160
intro 15161
mp 14867 14873 15162
intro 15163
mp 14834 2448 15164
intro 15165
gen 15166
mp 14789 14812 15167
intro 15168
dne 15169
intro 15170
intro 15171
intro 15172
gen 15173
gen 15174
gen 15175
gen 15176
mp 1108 14777 15177
intro 15178
mp 662 2448 2448
intro 15180
intro 15181
mp 670 2448 15182
intro 15183
dne 15184
mp 662 2448 15185
mp 668 2448 2448
intro 15187
intro 15188
mp 670 2448 15189
intro 15190
dne 15191
+ 398 17
= 15193 14817
imp 15194 89
all 15195
imp 15196 89
= 14977 17
imp 15198 89
all 15199
+ 312 112
+ 14239 127
= 15201 15202
imp 15203 89
all 15204
imp 15205 89
* 8 14203
+ 15207 112
= 15193 15208
spec 15204 8 2448
* 18 14234
+ 15211 127
= 7333 15212
* 5 14203
+ 15214 112
= 1 312
refl 398
law 15217
subst 15216 398 15215 2448 15218
* 17 14234
+ 15220 127
+ 15221 1
= 15222 15212
* 14234 5
= 1 15224
refl 14977
law 15226
subst 15225 14977 17 2448 15227
subst 1729 17 14977 15228 5939
+ 15221 15224
= 15230 1
* 1 9060
* 5 9060
+ 260 112
+ 15233 15234
+ 5 15235
+ 3848 15236
+ 15232 15237
+ 1 15238
= 1 15212
= 15212 1
+ 15233 260
+ 5 15242
+ 3848 15243
+ 15232 15244
+ 1 15245
+ 15246 112
* 5 9168
* 17 9168
+ 15249 11651
+ 17 15250
+ 691 15251
+ 15248 15252
+ 5 15253
+ 15254 127
= 15255 1
+ 15245 112
+ 1 15257
+ 15253 127
+ 5 15259
= 15260 8
= 15259 1
+ 15244 112
+ 15232 15263
+ 15252 127
+ 15248 15265
+ 15248 1
= 15266 15267
= 15265 1
+ 15243 112
+ 3848 15270
+ 15251 127
+ 691 15272
= 15273 9973
= 15272 1
+ 15242 112
+ 5 15276
+ 15250 127
+ 17 15278
= 15279 25
+ 15250 1
+ 11651 1
+ 15249 15282
= 15281 15283
* 112 9205
+ 15285 5
+ 15286 1
+ 15285 8
= 15287 15288
all 15289
spec 23 15233 2448
spec 15290 260 15291
spec 15284 112 15292
refl 15277
law 15294
subst 15280 15276 15235 15293 15295
+ 15251 1
+ 17 15281
= 15297 15298
+ 112 8
= 159 15300
all 15301
spec 23 5 2448
spec 15302 15242 15303
spec 15299 112 15304
subst 15275 15277 15236 15296 15305
refl 15271
law 15307
subst 15274 15270 15236 15306 15308
+ 15252 1
+ 691 15297
= 15310 15311
+ 9978 5
+ 15313 1
+ 9978 8
= 15314 15315
all 15316
spec 23 3848 2448
spec 15317 15243 15318
spec 15312 112 15319
subst 15269 15271 15237 15309 15320
refl 15264
law 15322
subst 15268 15263 15237 15321 15323
+ 15253 1
+ 15248 15310
= 15325 15326
* 17 9205
+ 15328 5
+ 15329 1
+ 15328 8
= 15330 15331
all 15332
spec 23 15232 2448
spec 15333 15244 15334
spec 15327 112 15335
subst 15262 15264 15238 15324 15336
refl 15258
law 15338
subst 15261 15257 15238 15337 15339
+ 15254 1
+ 5 15325
= 15341 15342
spec 23 1 2448
spec 22 15245 15344
spec 15343 112 15345
subst 15256 15258 15239 15340 15346
= 15212 8658
= 15211 1
+ 9060 259
+ 51 15350
* 13 15351
+ 9168 398
+ 51 15353
* 7310 15354
= 15355 1
+ 15232 3848
+ 1 15357
+ 15358 15243
+ 15248 691
+ 5 15360
+ 15361 15251
= 15362 1
+ 15357 15243
+ 1 15364
+ 15360 15251
+ 5 15366
= 15367 8
+ 15360 1
+ 15248 9973
= 15369 15370
spec 15333 3848 15334
spec 15371 15243 15372
refl 15365
law 15374
subst 15368 15364 15245 15373 15375
+ 15361 1
+ 5 15369
= 15377 15378
spec 22 15357 15344
spec 15379 15243 15380
subst 15363 15365 15246 15376 15381
* 1 15351
* 5 15351
+ 15383 15384
* 5 15354
* 17 15354
+ 15386 15387
= 15388 1
+ 15358 15384
+ 15361 15387
= 15391 15377
= 15387 1
* 5 15350
+ 9587 15394
* 17 15353
+ 8008 15396
= 15397 1
+ 5 15394
+ 17 15396
= 15400 25
+ 9168 1
* 17 15402
+ 15249 70
= 15403 15404
* 112 8
+ 148 882
= 15406 15407
all 15408
spec 74 5 2448
spec 15409 9060 15410
spec 15405 259 15411
refl 15399
law 15413
subst 15401 15394 15242 15412 15414
+ 1 15396
= 15397 15416
refl 15395
law 15418
subst 15417 9587 5 10891 15419
subst 15398 15399 15243 15415 15420
* 17 307
+ 8008 70
= 15422 15423
spec 15409 51 15410
spec 15424 15350 15425
subst 15393 15395 15243 15421 15426
refl 15390
law 15428
subst 15392 15384 15243 15427 15429
+ 1 15387
= 15388 15431
= 15386 1
* 1 15350
+ 52 15434
* 5 15353
+ 9587 15436
= 15437 1
+ 1 15434
+ 5 15436
= 15440 8
* 5 15402
+ 15248 59
= 15442 15443
spec 74 1 2448
spec 73 9060 15445
spec 15444 259 15446
refl 15439
law 15448
subst 15441 15434 15357 15447 15449
+ 1 15436
= 15437 15451
refl 15435
law 15453
subst 15452 52 1 9638 15454
subst 15438 15439 15358 15450 15455
* 5 307
+ 9587 59
= 15457 15458
spec 73 51 15445
spec 15459 15350 15460
subst 15433 15435 15358 15456 15461
refl 15385
law 15463
subst 15432 15383 15358 15462 15464
subst 15389 15390 15359 15430 15465
* 7310 1
+ 59 70
= 15467 15468
spec 80 1 2448
spec 79 5 15470
spec 15469 15351 15471
subst 15356 15385 15359 15466 15472
subst 15356 15359 15246 15382 15473
* 13 14203
* 7310 14234
= 15476 15467
= 14234 1
+ 15350 51
+ 15353 51
= 15480 1
+ 51 259
+ 9060 15482
+ 9168 307
+ 51 15402
= 15484 15485
+ 9205 8
+ 9205 1
+ 5 15488
= 15487 15489
all 15490
spec 34 9060 2448
spec 15491 51 15492
spec 15486 259 15493
+ 9060 11199
+ 398 51
+ 9168 15496
= 15497 15402
+ 1 398
= 2185 15499
spec 15 259 2448
spec 15500 51 15501
refl 15495
law 15503
subst 15498 11199 15482 15502 15504
+ 15353 1
+ 9168 2185
= 15506 15507
+ 9205 5
+ 15509 1
= 15510 15487
all 15511
spec 23 9060 2448
spec 15512 259 15513
spec 15508 51 15514
subst 15481 15495 15483 15505 15515
subst 15481 15483 15351 15494 15516
s 15350
= 1 15480
+ 15350 0
s 15520
+ 15353 0
s 15522
= 15523 193
add0 15350
law 15525
refl 15521
law 15527
subst 15524 15520 15350 15526 15528
addS 15350 0
law 15530
subst 15481 15521 15518 15529 15531
refl 15479
law 15533
subst 15519 15479 15518 15532 15534
= 14234 193
= 14233 1
* 11185 259
* 15482 398
= 15539 1
+ 259 9060
spec 15500 9060 15501
+ 14899 9060
* 51 398
+ 15544 9168
+ 1 9168
= 15545 15546
spec 56 259 2448
refl 15543
law 15549
subst 15547 14899 259 15548 15550
* 15482 1
+ 55 3847
= 15552 15553
* 4009 1
+ 55 59
= 15555 15556
all 15557
spec 80 51 2448
spec 15558 127 15559
spec 15554 259 15560
subst 15540 15543 15541 15551 15561
subst 15540 15541 15350 15542 15562
= 14233 10955
= 531 1
= 1 11199
= 11199 1
+ 127 0
s 15568
= 10816 193
add0 127
law 15571
refl 15569
law 15573
subst 15570 15568 127 15572 15574
addS 127 0
law 15576
subst 15567 15569 423 15575 15577
refl 11197
law 15579
subst 15566 11197 423 15578 15580
subst 15565 11197 11185 11202 15581
refl 14202
law 15583
subst 15564 423 11185 15582 15584
subst 15537 15538 15350 15563 15585
refl 14203
law 15587
subst 15536 14202 15350 15586 15588
subst 15478 15518 15479 15535 15589
subst 15478 15479 15351 15517 15590
refl 15475
law 15592
subst 15477 14203 15351 15591 15593
= 15211 14239
spec 4013 1 4014
refl 15207
law 15597
subst 15595 8 13 15596 15598
subst 15349 15475 15352 15594 15599
subst 15349 15352 15246 15474 15600
refl 15208
law 15602
subst 15348 15207 15246 15601 15603
subst 15241 15247 15239 15347 15604
subst 15240 15208 15239 15605 15603
+ 15236 15358
+ 11651 127
+ 15249 15608
+ 17 15609
+ 15610 15361
= 15611 1
+ 3848 15235
+ 15232 15613
+ 1 15614
+ 5 15615
+ 691 15609
+ 15248 15617
+ 5 15618
+ 17 15619
= 15620 1
+ 5 15614
+ 1 15622
+ 17 15618
+ 5 15624
= 15625 8
= 15624 1
+ 5 15613
+ 15232 15628
+ 17 15617
+ 15248 15630
= 15631 15267
+ 17 9973
+ 691 25
= 15633 15634
+ 5 113
= 15300 15636
all 15637
spec 34 5 2448
spec 15638 3848 15639
spec 15635 15235 15640
refl 15629
law 15642
subst 15632 15628 15237 15641 15643
+ 17 15267
+ 15248 25
= 15645 15646
spec 15638 15232 15639
spec 15647 15613 15648
subst 15627 15629 15238 15644 15649
refl 15623
law 15651
subst 15626 15622 15238 15650 15652
spec 15638 1 15639
spec 32 15614 15654
subst 15621 15623 15239 15653 15655
+ 15235 15358
+ 5 15657
+ 15609 15361
+ 17 15659
= 15660 25
= 15659 1
+ 3848 15234
+ 15232 15663
+ 1 15664
+ 15233 15665
+ 691 15608
+ 15248 15667
+ 5 15668
+ 15249 15669
= 15670 1
+ 15233 15664
+ 1 15672
+ 15249 15668
+ 5 15674
= 15675 8
= 15674 1
+ 15233 15663
+ 15232 15678
+ 15249 15667
+ 15248 15680
= 15681 15267
+ 15249 9973
+ 15249 1
+ 691 15684
= 15683 15685
+ 15285 1
+ 5 15687
= 15288 15688
all 15689
spec 34 15233 2448
spec 15690 3848 15691
spec 15686 15234 15692
refl 15679
law 15694
subst 15682 15678 15613 15693 15695
+ 15249 15267
+ 15248 15684
= 15697 15698
spec 15690 15232 15691
spec 15699 15663 15700
subst 15677 15679 15614 15696 15701
refl 15673
law 15703
subst 15676 15672 15614 15702 15704
+ 15249 8
+ 5 15684
= 15706 15707
spec 15690 1 15691
spec 15708 15664 15709
subst 15671 15673 15615 15705 15710
+ 15234 15358
+ 15233 15712
+ 15608 15361
+ 15249 15714
= 15715 15684
= 15714 1
+ 3848 112
+ 15232 15718
+ 1 15719
+ 260 15720
+ 691 127
+ 15248 15722
+ 5 15723
+ 11651 15724
= 15725 1
+ 260 15719
+ 1 15727
+ 11651 15723
+ 5 15729
= 15730 8
= 15729 1
+ 260 15718
+ 15232 15733
+ 11651 15722
+ 15248 15735
= 15736 15267
+ 11651 9973
+ 691 15282
= 15738 15739
+ 9271 8
+ 9271 1
+ 5 15742
= 15741 15743
all 15744
spec 34 260 2448
spec 15745 3848 15746
spec 15740 112 15747
refl 15734
law 15749
subst 15737 15733 15663 15748 15750
+ 11651 15267
+ 15248 15282
= 15752 15753
spec 15745 15232 15746
spec 15754 15718 15755
subst 15732 15734 15664 15751 15756
refl 15728
law 15758
subst 15731 15727 15664 15757 15759
+ 11651 8
+ 5 15282
= 15761 15762
spec 15745 1 15746
spec 15763 15719 15764
subst 15726 15728 15665 15760 15765
+ 112 15358
+ 260 15767
+ 127 15361
+ 11651 15769
= 15770 15282
= 15769 1
+ 112 15357
+ 1 15773
+ 127 15360
+ 5 15775
= 15776 8
= 15775 1
+ 112 3848
+ 15232 15779
+ 127 691
+ 15248 15781
= 15782 15267
= 128 8658
spec 15 112 2448
spec 15784 3848 15785
refl 15780
law 15787
subst 15783 15779 15718 15786 15788
+ 127 15267
+ 15248 128
= 15790 15791
+ 259 8
+ 5 1501
= 15793 15794
all 15795
spec 34 112 2448
spec 15796 15232 15797
spec 15792 3848 15798
subst 15778 15780 15719 15789 15799
refl 15774
law 15801
subst 15777 15773 15719 15800 15802
spec 15796 1 15797
spec 11192 15357 15804
subst 15772 15774 15720 15803 15805
refl 15768
law 15807
subst 15771 15767 15720 15806 15808
+ 15608 1
+ 11651 128
= 15810 15811
+ 9271 5
+ 15813 1
= 15814 15741
all 15815
spec 23 260 2448
spec 15816 112 15817
spec 15812 15358 15818
subst 15717 15768 15721 15809 15819
subst 15717 15721 15665 15766 15820
refl 15713
law 15822
subst 15716 15712 15665 15821 15823
+ 15609 1
+ 15249 15810
= 15825 15826
spec 15290 15234 15291
spec 15827 15358 15828
subst 15662 15713 15666 15824 15829
subst 15662 15666 15615 15711 15830
refl 15658
law 15832
subst 15661 15657 15615 15831 15833
+ 15610 1
+ 17 15825
= 15835 15836
spec 15302 15235 15303
spec 15837 15358 15838
subst 15612 15658 15616 15834 15839
subst 15612 15616 15239 15656 15840
+ 15236 14977
+ 15610 15224
= 15843 15835
= 15224 1
* 15351 1
* 15354 5
= 15847 1
* 15350 1
+ 55 15849
* 15353 5
+ 225 15851
= 15852 1
+ 1 15849
+ 5 15851
= 15855 8
= 15851 1
* 9060 1
+ 15858 3847
* 9168 5
+ 15860 3882
= 15861 1
+ 15232 3847
+ 15248 3882
= 15864 15267
* 398 1
= 15866 10955
spec 66 259 2448
spec 15867 1 15868
refl 15863
law 15870
subst 15865 3847 3848 15869 15871
+ 1 3882
= 15861 15873
= 15860 1
* 127 3848
* 259 691
= 15877 1
* 11074 259
* 260 1
* 5 3847
= 15880 15881
spec 85 127 11070
spec 15882 259 15883
* 8028 259
* 7723 398
= 15886 10955
spec 3849 1 3850
refl 15885
law 15889
subst 15887 8028 11074 15888 15890
= 1 15886
* 3882 1
* 398 59
= 15893 15894
all 15895
spec 86 127 2448
spec 15896 1 15897
spec 11087 259 15898
subst 15892 15885 15876 15899 15890
subst 15878 15885 15879 15891 15900
subst 15878 15879 15232 15884 15901
* 127 3847
* 259 3882
= 15904 3847
refl 15903
law 15906
subst 15905 3847 3848 15869 15907
* 9168 1
* 259 15866
= 15909 15910
spec 15896 259 15897
spec 15911 1 15912
subst 15875 15903 15876 15908 15913
subst 15875 15876 15232 15902 15914
refl 15859
law 15916
subst 15874 15858 15232 15915 15917
subst 15862 15863 15357 15872 15918
* 15353 1
+ 15909 15866
= 15920 15921
* 15509 1
* 9205 1
+ 15924 59
= 15923 15925
all 15926
spec 80 9060 2448
spec 15927 259 15928
spec 15922 1 15929
subst 15857 15859 15357 15919 15930
refl 15854
law 15932
subst 15856 15849 15357 15931 15933
+ 1 15851
= 15852 15935
refl 15850
law 15937
subst 15936 55 1 7587 15938
subst 15853 15854 15358 15934 15939
* 15354 1
+ 55 15920
= 15941 15942
spec 15558 15350 15559
spec 15943 1 15944
subst 15848 15850 15358 15940 15945
= 15224 64
subst 15947 14203 15351 15591 15227
subst 15845 15846 15358 15946 15948
refl 15842
law 15950
subst 15844 14977 15358 15949 15951
+ 1 15224
= 15230 15953
= 15221 1
= 15221 8658
= 15220 1
= 15220 70
refl 15214
law 15959
subst 15958 14203 15351 15591 15960
subst 15957 15384 15243 15427 15961
refl 15215
law 15963
subst 15956 15214 15243 15962 15964
subst 15955 15270 15236 15306 15965
+ 15215 14977
refl 15967
law 15968
subst 15954 15215 15236 15966 15969
subst 15231 15842 15607 15952 15970
subst 15231 15607 15239 15841 15971
subst 15231 15239 15208 15606 15972
subst 15223 14977 17 15229 15973
subst 15213 15215 398 15219 15974
mp 15209 15210 15975
intro 15976
mp 15206 2448 15977
intro 15978
gen 15979
mp 15200 2448 15980
intro 15981
dne 15982
mp 15197 2448 15983
intro 15984
gen 15985
mp 667 15192 15986
intro 15987
dne 15988
mp 1041 15186 15989
intro 15990
intro 15991
intro 15992
gen 15993
gen 15994
gen 15995
gen 15996
gen 15997
mp 1051 15179 15998
intro 15999
* 425 1772
+ 112 16001
= 16002 1
* 1 358
* 1 1662
* 112 112
* 17 16006
* 1 16007
+ 17 1662
+ 5 16009
+ 16008 16010
+ 16005 16011
+ 16004 16012
+ 64 16013
* 5 1772
+ 16015 112
* 16016 423
+ 16017 17
= 1 16018
= 16018 1
+ 16008 16009
+ 16005 16021
+ 16004 16022
+ 64 16023
+ 16024 5
* 5 3670
* 5 1681
* 127 127
* 112 16028
* 5 16029
+ 112 1681
+ 16030 16031
+ 16027 16032
+ 16026 16033
+ 1307 16034
+ 16035 17
= 16036 1
+ 16023 5
+ 64 16038
+ 16034 17
+ 1307 16040
= 16041 7902
= 16040 1
+ 16022 5
+ 16004 16044
+ 16033 17
+ 16026 16046
+ 16026 1
= 16047 16048
= 16046 1
+ 16021 5
+ 16005 16051
+ 16032 17
+ 16027 16053
+ 16027 1
= 16054 16055
= 16053 1
+ 16009 5
+ 16008 16058
+ 16031 17
+ 16030 16060
+ 16030 1
= 16061 16062
= 16060 1
+ 5 1662
+ 17 16065
+ 112 25
+ 17 113
= 16067 16068
spec 11193 5 11194
spec 16069 1662 16070
+ 1662 5
+ 17 16072
+ 1681 17
+ 112 16074
= 16075 113
+ 1681 1
+ 1 1681
= 16077 16078
spec 15 1662 2448
spec 16079 5 16080
refl 16073
law 16082
subst 16076 16072 16065 16081 16083
+ 16031 1
+ 112 16077
= 16085 16086
spec 11210 1662 11211
spec 16087 5 16088
subst 16064 16073 16066 16084 16089
subst 16064 16066 16010 16071 16090
refl 16059
law 16092
subst 16063 16058 16010 16091 16093
+ 16032 1
+ 16030 16085
= 16095 16096
* 259 259
* 127 16098
* 17 16099
+ 16100 5
+ 16101 1
+ 16100 8
= 16102 16103
all 16104
spec 23 16008 2448
spec 16105 16009 16106
spec 16097 5 16107
subst 16057 16059 16011 16094 16108
refl 16052
law 16110
subst 16056 16051 16011 16109 16111
+ 16033 1
+ 16027 16095
= 16113 16114
* 17 9060
+ 16116 5
+ 16117 1
+ 16116 8
= 16118 16119
all 16120
spec 23 16005 2448
spec 16121 16021 16122
spec 16115 5 16123
subst 16050 16052 16012 16112 16124
refl 16045
law 16126
subst 16049 16044 16012 16125 16127
+ 16034 1
+ 16026 16113
= 16129 16130
* 17 1219
+ 16132 5
+ 16133 1
+ 16132 8
= 16134 16135
all 16136
spec 23 16004 2448
spec 16137 16022 16138
spec 16131 5 16139
subst 16043 16045 16013 16128 16140
refl 16039
law 16142
subst 16042 16038 16013 16141 16143
+ 16035 1
+ 1307 16129
= 16145 16146
+ 16072 1
+ 1662 8
= 16148 16149
all 16150
spec 23 64 2448
spec 16151 16023 16152
spec 16147 5 16153
subst 16037 16039 16014 16144 16154
= 16018 42
= 16017 1
+ 16005 17
+ 64 16158
* 16159 11136
+ 16027 112
+ 1307 16161
* 16162 11185
= 16163 1
+ 64 16004
+ 16165 16022
+ 1307 16026
+ 16167 1
+ 1307 16048
= 16168 16169
spec 16151 16004 16152
spec 16170 16022 16171
* 64 11136
* 16158 11136
+ 16173 16174
* 1307 11185
* 16161 11185
+ 16176 16177
= 16178 1
+ 16165 16174
+ 16167 16177
= 16181 16168
= 16177 1
+ 16005 16008
+ 16184 16009
+ 16027 16030
+ 16186 1
+ 16027 16062
= 16187 16188
spec 16121 16008 16122
spec 16189 16009 16190
* 16005 11136
* 17 11136
+ 16192 16193
* 16027 11185
* 112 11185
+ 16195 16196
= 16197 1
+ 16184 16193
+ 16186 16196
= 16200 16187
= 16196 1
+ 8008 1662
+ 8010 1681
= 16204 16078
refl 16203
law 16206
subst 16205 8008 17 8019 16207
spec 8026 112 8033
subst 16202 16203 16009 16208 16209
refl 16199
law 16211
subst 16201 16193 16009 16210 16212
+ 1 16196
= 16197 16214
= 16195 1
* 16005 51
* 16005 112
+ 16217 16218
* 16027 51
* 16027 127
+ 16220 16221
= 16222 1
+ 16005 16218
+ 16027 16221
= 16225 16055
= 16221 1
* 1662 112
* 1 16228
* 1681 127
* 5 16230
= 16231 59
* 1681 1
* 112 8028
= 16233 16234
all 11084
spec 86 17 2448
spec 16236 112 16237
spec 16235 112 16238
refl 16229
law 16240
subst 16232 16228 16007 16239 16241
* 16027 1
* 5 16233
= 16243 16244
spec 85 1662 11070
spec 16245 112 16246
subst 16227 16229 16008 16242 16247
refl 16224
law 16249
subst 16226 16218 16008 16248 16250
+ 1 16221
= 16222 16252
spec 53 16005 2448
refl 16219
law 16255
subst 16253 16217 16005 16254 16256
subst 16223 16224 16184 16251 16257
* 16027 307
+ 16220 16243
= 16259 16260
* 16116 8
* 16116 5
* 16116 1
+ 16263 16264
= 16262 16265
all 16266
spec 74 16005 2448
spec 16267 51 16268
spec 16261 112 16269
subst 16216 16219 16184 16258 16270
refl 16194
law 16272
subst 16215 16192 16184 16271 16273
subst 16198 16199 16185 16213 16274
* 16161 1
+ 16243 882
= 16276 16277
* 16117 1
+ 16264 59
= 16279 16280
all 16281
spec 80 16005 2448
spec 16282 17 16283
spec 16278 11136 16284
subst 16183 16194 16185 16275 16285
subst 16183 16185 16022 16191 16286
refl 16180
law 16288
subst 16182 16174 16022 16287 16289
+ 1 16177
= 16178 16291
= 16176 1
* 64 51
* 64 112
+ 16294 16295
* 1307 51
* 1307 127
+ 16297 16298
= 16299 1
+ 64 16295
+ 1307 16298
= 16302 7902
* 1307 1
* 5 70
= 16304 16305
spec 85 5 11070
spec 16306 112 16307
refl 16301
law 16309
subst 16303 16295 16004 16308 16310
+ 1 16298
= 16299 16312
spec 53 64 2448
refl 16296
law 16315
subst 16313 16294 64 16314 16316
subst 16300 16301 16165 16311 16317
* 1307 307
+ 16297 16304
= 16319 16320
* 1662 8
* 1662 5
* 1662 1
+ 16323 16324
= 16322 16325
all 16326
spec 74 64 2448
spec 16327 51 16328
spec 16321 112 16329
subst 16293 16296 16165 16318 16330
refl 16175
law 16332
subst 16292 16173 16165 16331 16333
subst 16179 16180 16166 16290 16334
* 16162 1
+ 16304 16276
= 16336 16337
* 16072 1
+ 16324 59
= 16339 16340
all 16341
spec 80 64 2448
spec 16342 16158 16343
spec 16338 11136 16344
subst 16164 16175 16166 16335 16345
subst 16164 16166 16024 16172 16346
* 16159 332
* 16162 423
= 16349 16336
spec 15784 51 15785
= 1 11197
= 11197 1
= 15569 193
add0 112
law 16355
refl 11165
law 16357
subst 16354 10923 112 16356 16358
addS 112 0
law 16360
subst 16353 11165 332 16359 16361
refl 11162
law 16363
subst 16352 11162 332 16362 16364
subst 7886 11162 11136 16351 16365
refl 16348
law 16367
subst 16350 332 11136 16366 16368
* 1 423
= 16017 16370
= 16016 1
+ 64 16005
+ 16373 17
+ 1307 16027
+ 16375 1
+ 1307 16055
= 16376 16377
spec 16151 16005 16152
spec 16378 17 16379
= 16016 7333
= 16015 1
* 1 16065
* 5 25
+ 1307 59
= 16384 16385
spec 73 5 15445
spec 16386 1662 16387
= 16015 59
= 1772 1
= 1772 42
spec 11075 17 11076
refl 1020
law 16393
subst 16391 934 1662 16392 16394
subst 16390 16072 16065 16081 16395
refl 1023
law 16397
subst 16389 1020 16065 16396 16398
subst 16382 16383 16373 16388 16399
refl 1024
law 16401
subst 16381 1023 16373 16400 16402
subst 16372 16374 16159 16380 16403
refl 1025
law 16405
subst 16371 1024 16159 16404 16406
subst 16157 16348 16160 16369 16407
subst 16157 16160 16024 16347 16408
refl 1026
law 16410
subst 16156 1025 16024 16409 16411
subst 16020 16025 16014 16155 16412
subst 16019 1026 16014 16413 16411
+ 16008 16065
+ 16005 16415
+ 16004 16416
+ 64 16417
+ 17 16418
+ 17 1681
+ 16030 16420
+ 16027 16421
+ 16026 16422
+ 1307 16423
+ 112 16424
= 16425 1
+ 17 16417
+ 64 16427
+ 112 16423
+ 1307 16429
= 16430 7902
= 16429 1
+ 17 16416
+ 16004 16433
+ 112 16422
+ 16026 16435
= 16436 16048
= 16435 1
+ 17 16415
+ 16005 16439
+ 112 16421
+ 16027 16441
= 16442 16055
= 16441 1
+ 16008 16066
+ 112 16420
+ 16030 16446
= 16447 16062
refl 16445
law 16449
subst 16448 16066 16010 16071 16450
+ 112 16062
+ 16030 113
= 16452 16453
spec 11193 16008 11194
spec 16454 16065 16455
subst 16444 16445 16011 16451 16456
refl 16440
law 16458
subst 16443 16439 16011 16457 16459
+ 112 16055
+ 16027 113
= 16461 16462
spec 11193 16005 11194
spec 16463 16415 16464
subst 16438 16440 16012 16460 16465
refl 16434
law 16467
subst 16437 16433 16012 16466 16468
+ 112 16048
+ 16026 113
= 16470 16471
spec 11193 16004 11194
spec 16472 16416 16473
subst 16432 16434 16013 16469 16474
refl 16428
law 16476
subst 16431 16427 16013 16475 16477
+ 112 7902
+ 1307 113
= 16479 16480
spec 11193 64 11194
spec 16481 16417 16482
subst 16426 16428 16014 16478 16483
= 16002 113
= 16001 1
+ 1 798
+ 51 16487
* 16488 16065
+ 5 455
+ 51 16490
* 16491 16420
= 16492 1
+ 16004 16184
+ 64 16494
+ 16065 16495
+ 16026 16186
+ 1307 16497
+ 16420 16498
= 16499 1
+ 16008 1662
+ 16005 16501
+ 16004 16502
+ 64 16503
+ 5 16504
+ 16030 1681
+ 16027 16506
+ 16026 16507
+ 1307 16508
+ 17 16509
= 16510 1
+ 5 16503
+ 64 16512
+ 17 16508
+ 1307 16514
= 16515 7902
= 16514 1
+ 5 16502
+ 16004 16518
+ 17 16507
+ 16026 16520
= 16521 16048
= 16520 1
+ 5 16501
+ 16005 16524
+ 17 16506
+ 16027 16526
= 16527 16055
+ 17 16062
+ 16030 25
= 16529 16530
spec 15638 16008 15639
spec 16531 1662 16532
refl 16525
law 16534
subst 16528 16524 16415 16533 16535
+ 17 16055
+ 16027 25
= 16537 16538
spec 15638 16005 15639
spec 16539 16501 16540
subst 16523 16525 16416 16536 16541
refl 16519
law 16543
subst 16522 16518 16416 16542 16544
+ 17 16048
+ 16026 25
= 16546 16547
spec 15638 16004 15639
spec 16548 16502 16549
subst 16517 16519 16417 16545 16550
refl 16513
law 16552
subst 16516 16512 16417 16551 16553
+ 17 7902
+ 1307 25
= 16555 16556
spec 15638 64 15639
spec 16557 16503 16558
subst 16511 16513 16418 16554 16559
+ 1662 16495
+ 5 16561
+ 1681 16498
+ 17 16563
= 16564 25
= 16563 1
+ 1662 16494
+ 64 16567
+ 1681 16497
+ 1307 16569
= 16570 7902
= 16569 1
+ 1662 16184
+ 16004 16573
+ 1681 16186
+ 16026 16575
= 16576 16048
= 16575 1
+ 1662 16008
+ 16005 16579
+ 1681 16030
+ 16027 16581
= 16582 16055
spec 16079 16008 16080
refl 16580
law 16585
subst 16583 16579 16501 16584 16586
+ 1681 16055
+ 16027 16077
= 16588 16589
+ 9060 8
+ 9060 1
+ 5 16592
= 16591 16593
all 16594
spec 34 1662 2448
spec 16595 16005 16596
spec 16590 16008 16597
subst 16578 16580 16502 16587 16598
refl 16574
law 16600
subst 16577 16573 16502 16599 16601
+ 1681 16048
+ 16026 16077
= 16603 16604
spec 16595 16004 16596
spec 16605 16184 16606
subst 16572 16574 16503 16602 16607
refl 16568
law 16609
subst 16571 16567 16503 16608 16610
+ 1681 7902
+ 1307 16077
= 16612 16613
spec 16595 64 16596
spec 16614 16494 16615
subst 16566 16568 16504 16611 16616
refl 16562
law 16618
subst 16565 16561 16504 16617 16619
+ 16420 1
+ 17 16077
= 16621 16622
spec 15302 1662 15303
spec 16623 16495 16624
subst 16500 16562 16505 16620 16625
subst 16500 16505 16418 16560 16626
* 51 16065
* 16487 16065
+ 16628 16629
* 51 16420
* 16490 16420
+ 16631 16632
= 16633 1
+ 16065 16629
+ 16420 16632
= 16636 16621
= 16632 1
+ 16004 16008
+ 16373 16639
+ 16026 16030
+ 16375 16641
= 16642 1
+ 16005 16639
+ 64 16644
+ 16027 16641
+ 1307 16646
= 16647 7902
+ 16027 16048
+ 16026 16055
= 16649 16650
+ 16116 1
+ 5 16652
= 16119 16653
all 16654
spec 34 16005 2448
spec 16655 16004 16656
spec 16651 16008 16657
refl 16645
law 16659
subst 16648 16644 16494 16658 16660
spec 16378 16639 16379
subst 16643 16645 16495 16661 16662
* 798 16065
+ 16383 16664
* 5 16420
* 455 16420
+ 16666 16667
= 16668 1
+ 16373 16664
+ 16375 16667
= 16671 16376
= 16667 1
* 798 5
* 798 1662
+ 16674 16675
* 455 17
* 455 1681
+ 16677 16678
= 16679 1
+ 16004 16675
+ 16026 16678
= 16682 16048
= 16678 1
* 112 1662
* 1 16685
* 127 1681
* 5 16687
= 16688 59
= 16687 1
* 934 112
* 1771 127
= 16692 11074
refl 16691
law 16694
subst 16693 934 1662 16392 16695
= 1 16692
* 1771 1
* 127 882
= 16698 16699
spec 11088 17 11089
spec 16700 112 16701
subst 16697 16691 16685 16702 16695
subst 16690 16691 16228 16696 16703
subst 16690 16228 16007 16239 16704
refl 16686
law 16706
subst 16689 16685 16007 16705 16707
spec 11069 1662 11071
subst 16684 16686 16008 16708 16709
refl 16681
law 16711
subst 16683 16675 16008 16710 16712
+ 1 16678
= 16679 16714
= 16677 1
* 1 148
* 5 146
= 16718 59
spec 11075 5 11076
refl 16717
law 16721
subst 16719 148 358 16720 16722
spec 11069 5 11071
subst 16716 16717 16004 16723 16724
refl 16676
law 16726
subst 16715 16674 16004 16725 16727
subst 16680 16681 16639 16713 16728
* 455 25
+ 16677 11067
= 16730 16731
* 9336 8
* 9336 1
+ 9362 16734
= 16733 16735
all 16736
spec 74 798 2448
spec 16737 5 16738
spec 16732 1662 16739
subst 16673 16676 16639 16729 16740
refl 16670
law 16742
subst 16672 16664 16639 16741 16743
+ 1 16667
= 16668 16745
refl 16665
law 16747
subst 16746 16383 16373 16388 16748
subst 16669 16670 16640 16744 16749
* 16490 1
+ 59 11067
= 16751 16752
spec 79 798 15470
spec 16753 16065 16754
subst 16638 16665 16640 16750 16755
subst 16638 16640 16495 16663 16756
refl 16635
law 16758
subst 16637 16629 16495 16757 16759
+ 1 16632
= 16633 16761
= 16631 1
* 51 1662
+ 225 16764
* 51 1681
+ 12731 16766
= 16767 1
+ 5 16764
+ 17 16766
= 16770 25
spec 56 1662 2448
refl 16769
law 16773
subst 16771 16764 1662 16772 16774
+ 1 16766
= 16767 16776
spec 56 5 2448
refl 16765
law 16779
subst 16777 225 5 16778 16780
subst 16768 16769 16065 16775 16781
* 51 25
+ 12731 55
= 16783 16784
* 51 8
+ 225 55
= 16786 16787
all 16788
spec 74 51 2448
spec 16789 5 16790
spec 16785 1662 16791
subst 16763 16765 16065 16782 16792
refl 16630
law 16794
subst 16762 16628 16065 16793 16795
subst 16634 16635 16496 16760 16796
* 16491 1
+ 55 16751
= 16798 16799
spec 15558 16487 15559
spec 16800 16065 16801
subst 16493 16630 16496 16797 16802
subst 16493 16496 16418 16627 16803
* 16488 1020
* 16491 1772
= 16806 16798
refl 16805
law 16808
subst 16807 1020 16065 16396 16809
* 1 1772
= 16001 16811
= 425 1
+ 16487 51
+ 16490 51
= 16815 1
+ 51 798
+ 1 16817
+ 5 307
+ 51 8
= 16819 16820
spec 34 1 2448
spec 33 51 16822
spec 16821 798 16823
+ 798 51
+ 1 16825
+ 455 51
+ 5 16827
= 16828 8
+ 1 455
= 9093 16830
spec 15 798 2448
spec 16831 51 16832
refl 16826
law 16834
subst 16829 16825 16817 16833 16835
+ 16490 1
+ 5 9093
= 16837 16838
spec 22 798 15344
spec 16839 51 16840
subst 16816 16826 16818 16836 16841
subst 16816 16818 16488 16824 16842
s 16487
= 1 16815
+ 16487 0
s 16846
+ 16490 0
s 16848
= 16849 193
add0 16487
law 16851
refl 16847
law 16853
subst 16850 16846 16487 16852 16854
addS 16487 0
law 16856
subst 16816 16847 16844 16855 16857
refl 16814
law 16859
subst 16845 16814 16844 16858 16860
= 425 193
= 424 1
* 11136 1
* 11185 5
= 16865 1
+ 55 882
+ 225 1781
= 16868 1
+ 1 882
+ 5 1781
= 16871 8
refl 16870
law 16873
subst 16872 882 798 11077 16874
+ 1 1781
= 16868 16876
refl 16867
law 16878
subst 16877 55 1 7587 16879
subst 16869 16870 16487 16875 16880
* 11185 1
+ 55 8028
= 16882 16883
spec 15558 112 15559
spec 16884 1 16885
subst 16866 16867 16487 16881 16886
= 424 64
refl 616
law 16889
subst 16888 332 11136 16366 16890
subst 16863 16864 16487 16887 16891
refl 1019
law 16893
subst 16862 616 16487 16892 16894
subst 16813 16844 16814 16861 16895
subst 16813 16814 16488 16843 16896
refl 1021
law 16898
subst 16812 1019 16488 16897 16899
subst 16486 16805 16489 16810 16900
subst 16486 16489 16418 16804 16901
refl 1022
law 16903
subst 16485 1021 16418 16902 16904
subst 16003 16419 16014 16484 16905
subst 16003 16014 1026 16414 16906
gen 16907
gen 16908
gen 16909
gen 16910
mp 1031 16000 16911
intro 16912
imp 1000 14785
all 16914
imp 16915 89
all 16916
imp 16917 89
imp 204 16918
all 16919
spec 16919 1 2448
mp 92 16921 9630
intro 16922
imp 628 14785
all 16924
imp 16925 89
all 16926
imp 16927 89
imp 219 16928
imp 16919 16929
all 16930
= 7 0
imp 16932 89
all 16933
imp 16934 89
imp 16935 1009
all 16936
imp 16937 89
all 16938
imp 16939 89
imp 97 16940
ind 16919
s 8552
* 16943 1
* 245 0
s 16945
= 16944 16946
imp 16947 89
all 16948
imp 16949 89
imp 16935 16950
all 16951
spec 16938 0 2448
spec 181 1 2448
imp 97 186
imp 243 16955
imp 108 7438
imp 1582 16957
all 16958
spec 125 193 2448
spec 16959 0 16960
spec 16956 1 16961
mp 16935 16962 2448
mp 97 16963 5941
mp 180 16954 16964
intro 16965
dne 16966
intro 16967
gen 16968
mp 16952 16953 16969
intro 16970
intro 16971
mp 16941 16942 16972
spec 14727 5 14728
mp 102 16974 14730
mp 219 16975 2448
mp 204 2448 16976
* 14234 17
s 16978
= 14795 16979
imp 16980 89
all 16981
imp 16982 89
imp 8904 16983
all 16984
imp 16985 89
all 16986
imp 16987 89
* 961 5
= 16989 14978
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
* 1071 5
= 16996 14990
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 1803 17003
imp 3860 17004
imp 14232 17005
imp 1487 17006
imp 2316 14278
imp 311 17008
all 17009
* 1148 5
s 15016
= 17011 17012
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 219 17019
imp 5273 17020
imp 17010 17021
imp 2218 17022
all 17023
= 59 403
imp 17025 89
all 17026
imp 17027 89
imp 562 17028
imp 311 17029
all 17030
* 1180 5
* 13533 1
s 17033
= 17032 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 219 17041
imp 956 17042
imp 17031 17043
imp 2144 17044
all 17045
all 17046
spec 977 112 2448
spec 17047 17 17048
spec 17024 17 17049
spec 17007 5 17050
mp 945 17051 2448
mp 952 17052 2448
mp 6011 17053 6046
mp 1201 17054 2448
* 15119 17
s 17056
= 15147 17057
imp 17058 89
all 17059
imp 17060 89
imp 8919 17061
all 17062
imp 17063 89
all 17064
imp 17065 89
= 7 748
imp 17067 89
all 17068
imp 17069 89
* 14478 1
* 14509 17
s 17072
= 17071 17073
imp 17074 89
all 17075
imp 17076 89
imp 17070 17077
all 17078
imp 17079 89
all 17080
imp 17081 89
* 127 17057
+ 17083 17
* 15119 17084
s 17085
= 15147 17086
imp 17087 89
all 17088
imp 17089 89
imp 8919 17090
all 17091
* 17 14978
+ 17093 1
spec 17080 17094 2448
* 1180 1
= 17096 5
imp 17097 89
all 17098
imp 17099 89
s 15224
* 14849 17101
* 112 17101
+ 17103 5
* 14234 17104
s 17105
= 1 17086
* 15119 1
s 17108
* 127 17109
+ 17110 1
* 15119 17111
s 17112
* 15121 17109
= 17113 17114
* 14509 1
s 17116
* 5 17117
+ 17118 1
* 14509 17119
s 17120
* 14509 5
s 17122
* 17123 17117
= 17121 17124
all 17125
spec 988 14234 2448
spec 17126 112 17127
spec 17115 5 17128
refl 17106
law 17130
subst 17107 17106 17102 17129 17131
imp 8208 89
* 15121 17057
= 15147 17134
imp 17135 89
all 17136
imp 17137 89
* 14509 259
s 17139
= 17096 17140
imp 17141 89
all 17142
imp 17143 89
* 17140 5
= 17096 17145
imp 17146 89
all 17147
imp 17148 89
imp 17144 17149
= 15071 17
imp 17151 89
all 17152
imp 17153 89
= 15071 69
imp 17155 89
all 17156
imp 17157 89
imp 17154 17158
all 17159
* 193 398
s 17161
spec 893 17162 2448
spec 17160 14849 17163
spec 17150 17101 17164
= 17071 17140
imp 17166 89
all 17167
imp 17168 89
imp 2062 17169
spec 17170 1 2448
spec 210 1 2448
spec 209 127 17172
spec 896 1 2448
spec 895 127 17174
mp 8919 17175 2448
mp 1556 17173 17176
mp 17133 17177 2448
mp 1780 17171 17178
mp 15151 17165 17179
mp 17138 2448 17180
intro 17181
* 14509 112
s 17183
* 17140 17184
= 17071 17185
imp 17186 89
all 17187
imp 17188 89
subst 3480 1 127 2448 3668
* 748 403
s 17191
* 17192 1
= 17193 5
imp 17194 89
all 17195
imp 17196 89
* 17101 14849
= 1 17134
* 15121 1
* 1 15121
= 17200 17201
spec 66 14849 2448
spec 17202 17101 17203
refl 17102
law 17205
subst 17199 17102 17198 17204 17206
* 13503 1
= 17208 17057
imp 17209 89
all 17210
imp 17211 89
= 17193 17184
imp 17213 89
all 17214
imp 17215 89
* 17184 5
= 17193 17217
imp 17218 89
all 17219
imp 17220 89
imp 17216 17221
* 2027 511
s 17223
* 17224 1
= 17225 17
imp 17226 89
all 17227
imp 17228 89
= 17225 69
imp 17230 89
all 17231
imp 17232 89
imp 17229 17233
all 17234
spec 893 13474 2448
spec 17235 17101 17236
spec 17222 14849 17237
* 13474 17
= 17239 17101
spec 17210 17 2448
mp 17240 17241 2448
intro 17242
mp 17212 17238 17243
subst 17197 17198 17102 17207 17244
subst 17189 127 1 17190 17245
mp 17138 2448 17246
intro 17247
mp 17133 17182 17248
intro 17249
dne 17250
subst 17100 17102 17106 17132 17251
intro 17252
gen 17253
mp 17092 17095 17254
intro 17255
mp 17082 2448 17256
intro 17257
gen 17258
mp 16992 2448 17259
intro 17260
dne 17261
mp 17066 2448 17262
intro 17263
gen 17264
mp 16995 17055 17265
intro 17266
dne 17267
mp 16988 2448 17268
intro 17269
gen 17270
mp 16917 16977 17271
intro 17272
dne 17273
intro 17274
intro 17275
gen 17276
mp 16931 16973 17277
mp 16920 16923 17278
intro 17279
intro 17280
gen 17281
gen 17282
mp 1018 16913 17283
intro 17284
s 148
* 17 17286
+ 17287 5
* 112 17288
s 17289
= 17290 1
* 17 17
* 5 17292
* 1 17293
+ 8364 1307
+ 17294 17295
+ 51 17296
s 934
* 17298 17286
= 1 17299
= 17299 1
+ 51 1307
+ 51 8364
* 17302 17303
+ 51 1662
+ 51 358
* 17305 17306
= 17307 1
+ 17294 1307
+ 17303 17309
* 5 16007
+ 17311 1662
+ 17306 17312
= 17313 1
+ 8364 17309
+ 51 17315
+ 358 17312
+ 51 17317
= 17318 307
+ 17311 1
+ 358 17320
+ 17311 9523
= 17321 17322
+ 3670 8
+ 5 9532
= 17324 17325
all 17326
spec 34 8364 2448
spec 17327 17294 17328
spec 17323 1307 17329
refl 17316
law 17331
subst 17319 17315 17296 17330 17332
+ 17306 1
+ 51 9523
= 17334 17335
+ 4009 1
= 17337 16820
all 17338
spec 23 51 2448
spec 17339 8364 17340
spec 17336 17309 17341
subst 17314 17316 17297 17333 17342
* 51 17303
* 1307 17303
+ 17344 17345
* 51 17306
* 1662 17306
+ 17347 17348
= 17349 1
+ 17303 17345
+ 17306 17348
= 17352 17334
= 17348 1
+ 1307 17294
spec 7905 17294 7906
* 1307 8364
+ 16297 17357
* 1662 51
* 1662 358
+ 17359 17360
= 17361 1
+ 1307 17357
+ 1662 17360
= 17364 7903
= 17360 1
* 1 17292
* 5 17367
* 5 16006
* 17 17369
= 17370 1
* 64 17292
spec 16306 17292 16307
* 59 17292
* 69 16006
* 1 16006
= 17375 17376
= 70 8364
spec 66 5 2448
spec 17378 1 17379
refl 17374
law 17381
subst 17377 59 64 17380 17382
= 1 17375
* 148 1
* 112 59
= 17385 17386
all 17387
spec 86 5 2448
spec 17388 1 17389
spec 84 17292 17390
subst 17384 17374 17368 17391 17382
subst 17371 17374 17372 17383 17392
subst 17371 17372 17294 17373 17393
* 17 8364
* 5 17395
* 112 358
* 17 17397
= 17398 70
= 17397 1
* 8364 17
* 358 1
* 5 882
= 17402 17403
spec 85 17 11070
spec 17404 17 17405
* 70 17
* 148 112
= 17408 798
spec 7895 1 7896
refl 17407
law 17411
subst 17409 70 8364 17410 17412
= 1 17408
spec 16236 1 16237
spec 17387 17 17415
subst 17414 17407 17395 17416 17412
subst 17400 17407 17401 17413 17417
subst 17400 17401 17367 17406 17418
refl 17396
law 17420
subst 17399 17395 17367 17419 17421
* 17 882
= 16324 17423
spec 17388 17 17389
spec 17424 8364 17425
subst 17366 17396 17368 17422 17426
subst 17366 17368 17294 17394 17427
refl 17363
law 17429
subst 17365 17357 17294 17428 17430
+ 1 17360
= 17361 17432
spec 53 1307 2448
refl 17358
law 17435
subst 17433 16297 1307 17434 17436
subst 17362 17363 17355 17431 17437
* 1662 307
+ 17359 16324
= 17439 17440
* 1681 8
* 1681 5
+ 17443 16233
= 17442 17444
all 17445
spec 74 1307 2448
spec 17446 51 17447
spec 17441 8364 17448
subst 17354 17358 17355 17438 17449
subst 17354 17355 17309 17356 17450
refl 17351
law 17452
subst 17353 17345 17309 17451 17453
+ 1 17348
= 17349 17455
= 17347 1
* 51 51
* 51 8364
+ 17458 17459
* 51 358
+ 17458 17461
= 17462 1
+ 51 17459
+ 51 17461
= 17465 307
spec 56 8364 2448
refl 17464
law 17468
subst 17466 17459 8364 17467 17469
+ 1 17461
= 17462 17471
spec 56 51 2448
refl 17460
law 17474
subst 17472 17458 51 17473 17475
subst 17463 17464 17303 17470 17476
* 51 307
+ 17458 55
= 17478 17479
spec 16789 51 16790
spec 17480 8364 17481
subst 17457 17460 17303 17477 17482
refl 17346
law 17484
subst 17456 17344 17303 17483 17485
subst 17350 17351 17310 17454 17486
* 17305 1
+ 55 16324
= 17488 17489
spec 15558 1307 15559
spec 17490 17303 17491
subst 17308 17346 17310 17487 17492
subst 17308 17310 17297 17343 17493
* 17302 979
* 17305 17286
= 17496 17488
= 17286 1
+ 8364 51
+ 1 358
= 9523 17500
spec 15 8364 2448
spec 17501 51 17502
s 8364
+ 358 51
= 1 17505
= 17505 1
+ 8364 0
s 17508
+ 358 0
s 17510
= 17511 193
add0 8364
law 17513
refl 17509
law 17515
subst 17512 17508 8364 17514 17516
addS 8364 0
law 17518
subst 17507 17509 17504 17517 17519
refl 17499
law 17521
subst 17506 17499 17504 17520 17522
= 17286 193
refl 979
law 17525
subst 17524 70 8364 17410 17526
subst 17498 17504 17499 17523 17527
subst 17498 17499 17303 17503 17528
refl 17495
law 17530
subst 17497 979 17303 17529 17531
* 1 17286
= 17299 17533
= 17298 1
+ 1307 51
spec 7905 51 7906
s 1307
+ 1662 51
= 1 17539
= 17539 1
+ 1307 0
s 17542
+ 1662 0
s 17544
= 17545 193
add0 1307
law 17547
refl 17543
law 17549
subst 17546 17542 1307 17548 17550
addS 1307 0
law 17552
subst 17541 17543 17538 17551 17553
refl 17536
law 17555
subst 17540 17536 17538 17554 17556
= 17298 193
refl 984
law 17559
subst 17558 69 1307 7897 17560
subst 17535 17538 17536 17557 17561
subst 17535 17536 17302 17537 17562
refl 985
law 17564
subst 17534 984 17302 17563 17565
subst 17301 17495 17304 17532 17566
subst 17301 17304 17297 17494 17567
subst 17300 985 17297 17568 17565
+ 17296 51
+ 358 1662
+ 17311 17571
+ 17572 51
= 17573 1
+ 51 17295
+ 17294 17575
+ 17311 307
+ 51 17320
= 17577 17578
* 17 16029
+ 17580 8
+ 17580 1
+ 5 17582
= 17581 17583
all 17584
spec 34 17294 2448
spec 17585 51 17586
spec 17579 17295 17587
+ 17295 51
+ 17294 17589
+ 17571 51
+ 17311 17591
= 17592 17320
= 17591 1
+ 8364 17302
+ 358 307
= 17596 17335
spec 17327 51 17328
spec 17597 1307 17598
+ 8364 17536
+ 358 17539
= 17601 9523
refl 17600
law 17603
subst 17602 17536 17302 17537 17604
+ 17571 1
+ 358 7903
= 17606 17607
+ 3670 5
+ 17609 1
= 17610 17324
all 17611
spec 23 8364 2448
spec 17612 1307 17613
spec 17608 51 17614
subst 17594 17600 17595 17605 17615
subst 17594 17595 17575 17599 17616
refl 17590
law 17618
subst 17593 17589 17575 17617 17619
+ 17572 1
+ 17311 17606
= 17621 17622
+ 17580 5
+ 17624 1
= 17625 17581
all 17626
spec 23 17294 2448
spec 17627 17295 17628
spec 17623 51 17629
subst 17574 17590 17576 17620 17630
subst 17574 17576 17297 17588 17631
s 17296
= 1 17573
+ 17296 0
s 17635
+ 17572 0
s 17637
= 17638 193
add0 17296
law 17640
refl 17636
law 17642
subst 17639 17635 17296 17641 17643
addS 17296 0
law 17645
subst 17574 17636 17633 17644 17646
refl 17570
law 17648
subst 17634 17570 17633 17647 17649
= 17290 193
= 17289 1
* 1 1307
+ 17653 5
+ 1 17654
* 17 17655
* 5 1662
+ 17657 17
+ 5 17658
* 112 17659
= 17660 1
* 17 17654
+ 70 17662
* 112 17658
+ 148 17664
= 17665 1
+ 8364 17662
+ 358 17664
= 17668 9523
= 17664 1
* 17 17653
+ 17671 69
* 112 17657
+ 17673 934
= 17674 1
+ 17294 69
+ 17311 934
= 17677 17320
refl 17676
law 17679
subst 17678 69 1307 7897 17680
= 17674 8017
= 17673 1
* 17 1307
* 1 17684
* 5 16685
= 17686 59
= 16685 1
* 1307 17
spec 17424 17 17425
* 69 17
= 16691 798
refl 17691
law 17693
subst 17692 69 1307 7897 17694
= 1 16691
* 934 1
* 112 70
= 17697 17698
spec 16236 5 16237
spec 17699 17 17700
subst 17696 17691 17684 17701 17694
subst 17688 17691 17689 17695 17702
subst 17688 17689 17293 17690 17703
refl 17685
law 17705
subst 17687 17684 17293 17704 17706
* 8364 1307
spec 17404 1307 17405
* 70 1307
* 148 1662
= 17711 16005
refl 17710
law 17713
subst 17712 70 8364 17410 17714
= 1 17711
spec 17387 1307 17415
subst 17716 17710 17671 17717 17714
subst 17683 17710 17708 17715 17718
subst 17683 17708 17685 17709 17719
subst 17683 17685 17294 17707 17720
refl 17672
law 17722
subst 17682 17671 17294 17721 17723
subst 17675 17676 17309 17681 17724
+ 17657 1
* 112 17726
+ 17673 882
= 17727 17728
spec 8031 17653 8032
spec 17729 5 17730
subst 17670 17672 17309 17725 17731
refl 17667
law 17733
subst 17669 17662 17309 17732 17734
+ 1 17664
= 17665 17736
refl 17663
law 17738
subst 17737 70 8364 17410 17739
subst 17666 17667 17315 17735 17740
spec 8031 1 8032
spec 15408 17654 17742
subst 17661 17663 17315 17741 17743
subst 17661 17315 17296 17330 17744
= 17289 882
= 17288 1
+ 17654 1
+ 17658 5
= 17749 1
+ 17653 13
+ 17657 8
+ 5 17726
= 17752 17753
* 17 1681
+ 17755 8
+ 17755 1
+ 5 17757
= 17756 17758
all 17759
spec 34 17653 2448
spec 17760 1 17761
spec 17754 5 17762
+ 17653 8
+ 17657 18
= 17765 17726
refl 17764
law 17767
subst 17766 8 13 15596 17768
+ 17658 1
+ 17657 25
= 17770 17771
+ 17755 5
+ 17773 1
= 17774 17756
all 17775
spec 23 17653 2448
spec 17776 5 17777
spec 17772 1 17778
subst 17750 17764 17751 17769 17779
subst 17750 17751 17655 17763 17780
= 17288 13
= 17287 1
* 5 17303
* 17 17306
= 17785 1
+ 5 17653
spec 4013 17653 4014
* 5 8364
+ 9587 17789
* 17 358
+ 8008 17791
= 17792 1
+ 5 17789
+ 17 17791
= 17795 25
= 17791 1
* 64 17
spec 16306 17 16307
* 59 17
* 69 112
= 17801 798
refl 17800
law 17803
subst 17802 59 64 17380 17804
= 1 17801
spec 84 17 17390
subst 17806 17800 17789 17807 17804
subst 17797 17800 17798 17805 17808
subst 17797 17798 17653 17799 17809
refl 17794
law 17811
subst 17796 17789 17653 17810 17812
+ 1 17791
= 17792 17814
refl 17790
law 17816
subst 17815 9587 5 10891 17817
subst 17793 17794 17787 17813 17818
spec 15424 8364 15425
subst 17786 17790 17787 17819 17820
subst 17786 17787 17654 17788 17821
= 17287 70
refl 980
law 17824
subst 17823 979 17303 17529 17825
subst 17783 17784 17654 17822 17826
refl 981
law 17828
subst 17782 980 17654 17827 17829
subst 17747 17748 17655 17781 17830
refl 982
law 17832
subst 17746 981 17655 17831 17833
subst 17652 17656 17296 17745 17834
refl 983
law 17836
subst 17651 982 17296 17835 17837
subst 17291 17633 17570 17650 17838
subst 17291 17570 17297 17632 17839
subst 17291 17297 985 17569 17840
gen 17841
gen 17842
gen 17843
mp 989 17285 17844
intro 17845
* 12828 5
* 13474 1
s 17848
= 17847 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
= 58 259
imp 17857 89
all 17858
spec 14231 193 2448
spec 486 1 2448
mp 486 17860 17861
imp 1117 186
imp 7969 17863
spec 16959 17 16960
spec 17864 112 17865
+ 193 5
= 17867 17
spec 998 5 2448
+ 6 17
= 17870 1
+ 51 13
+ 168 5
= 1 17873
= 17873 1
+ 8003 5
= 17876 1
+ 51 18
= 17878 307
refl 16820
law 17880
subst 17879 8 13 15596 17881
+ 8003 1
+ 51 25
= 17883 17884
spec 17339 5 17340
spec 17885 1 17886
subst 17877 16820 17872 17882 17887
= 17873 13
refl 7
law 17890
subst 17889 6 4009 8052 17891
subst 17875 17337 17872 17888 17892
subst 17874 7 17872 17893 17891
+ 307 5
spec 17339 1 17340
spec 17338 5 17896
= 17870 42
refl 17867
law 17899
subst 17898 193 307 3023 17900
subst 17871 17895 17872 17897 17901
subst 17871 17872 7 17894 17902
subst 17871 7 17 2448 17903
mp 17868 17869 17904
intro 17905
mp 1000 17866 17906
mp 1931 17907 2448
mp 1803 17862 17908
* 14372 5
s 17208
= 17910 17911
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
* 12828 1
* 12827 12827
* 12827 17920
s 17921
= 17919 17922
imp 17923 89
all 17924
= 307 12827
imp 17926 89
all 17927
imp 17928 89
spec 932 957 2448
= 307 424
imp 17931 89
all 17932
imp 17933 89
imp 311 17934
imp 8502 17935
spec 816 168 2448
spec 17936 259 17937
mp 8498 17938 14956
mp 2218 17939 2448
mp 17929 17930 17940
* 531 403
s 17942
* 17943 5
s 17193
= 17944 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
* 423 17
* 423 14371
* 17953 17954
+ 17955 5
* 14372 17956
= 17957 17911
imp 17958 89
all 17959
imp 17960 89
* 332 12827
* 6054 17962
+ 17963 1
spec 17950 17964 2448
* 12828 17964
* 13474 17963
s 17967
= 17966 17968
spec 17959 17963 2448
= 17957 1
* 12828 17963
+ 17972 17919
* 14372 17955
+ 17974 17910
= 17975 1
+ 17972 17922
* 14371 14371
* 14371 17978
s 17979
+ 17974 17980
= 17981 1
* 1070 17963
s 17983
+ 17972 17984
* 13387 17955
s 17986
+ 17974 17987
= 17988 1
+ 12828 1070
* 17990 17963
s 17991
+ 14372 13387
* 17993 17955
s 17994
* 1 17955
s 17996
= 17995 17997
= 1 13503
= 13503 1
+ 332 168
* 18001 398
s 18002
+ 423 332
* 18004 312
s 18005
= 18006 1
+ 12827 1070
s 18008
= 1 17993
+ 14372 1
+ 14371 1
s 18012
= 18011 18013
spec 11 12827 2448
spec 18014 1070 18015
refl 17990
law 18017
subst 18010 17990 18009 18016 18018
= 18006 193
* 18004 1
+ 600 616
= 18021 18022
+ 531 5
* 18024 1
* 531 1
+ 18026 59
= 18025 18027
all 18028
spec 80 332 2448
spec 18029 168 18030
spec 18023 398 18031
refl 18003
law 18033
subst 18020 18002 18008 18032 18034
subst 18007 18009 17990 18019 18035
s 10964
= 13503 18037
+ 332 17
s 18039
= 1 18004
addS 332 17
law 18042
refl 18001
law 18044
subst 18041 18001 18040 18043 18045
= 531 193
+ 423 112
= 1 18048
refl 18039
law 18050
subst 18049 18039 127 2448 18051
refl 423
law 18053
subst 18047 127 18039 18052 18054
subst 15565 18040 18001 18046 18055
refl 13474
law 18057
subst 18038 423 18001 18056 18058
subst 18000 18003 17990 18036 18059
subst 17999 13474 17990 18060 18058
refl 17992
law 18062
subst 17998 17990 13474 18061 18063
+ 17972 17983
s 18065
+ 17974 17986
s 18067
= 18068 193
= 1 17994
* 17993 1
* 14372 1
* 13387 1
+ 18072 18073
= 18071 18074
+ 17943 5
* 18076 1
* 17943 1
+ 18078 59
= 18077 18079
all 18080
spec 80 12828 2448
spec 18081 1070 18082
spec 18075 17963 18083
refl 17991
law 18085
subst 18070 17991 18065 18084 18086
refl 18066
law 18088
subst 18069 18065 17991 18087 18089
addS 17972 17983
law 18091
subst 17989 18066 17992 18090 18092
subst 17989 17992 17968 18064 18093
+ 17974 193
= 17981 18095
= 1 17986
= 17986 1
* 168 6054
* 398 17962
* 18099 18100
* 312 17954
* 1 18102
= 18103 17979
* 332 17953
= 1 18105
= 18105 1
* 332 8564
* 332 17
* 423 18109
= 18110 600
refl 18108
law 18112
subst 18111 8564 398 2448 18113
+ 17657 358
+ 1307 18115
+ 5 18116
= 1 18110
= 18110 1
+ 5 1307
* 11136 18120
* 11185 16009
= 18122 1
+ 18120 18115
+ 16009 1
+ 17 7903
= 18125 18126
spec 15302 1307 15303
spec 18127 18115 18128
* 51 18120
* 112 18120
+ 18130 18131
* 51 16009
* 127 16009
+ 18133 18134
= 18135 1
+ 18120 18131
+ 16009 18134
= 18138 18125
= 18134 1
+ 358 17657
+ 1 3670
= 9532 18142
spec 15 358 2448
spec 18143 17657 18144
* 112 1307
+ 148 18146
* 127 1662
+ 146 18148
= 18149 1
+ 358 18146
+ 3670 18148
= 18152 9532
= 18148 1
* 5 934
* 17 1771
= 18156 70
refl 18155
law 18158
subst 18157 934 1662 16392 18159
* 358 17
* 3670 1
* 17 8028
= 18162 18163
spec 17388 112 17389
spec 18164 17 18165
* 148 17
* 146 112
= 18168 798
refl 18167
law 18170
subst 18169 148 358 16720 18171
= 1 18168
* 146 1
* 127 70
= 18174 18175
spec 11088 5 11089
spec 18176 17 18177
subst 18173 18167 18146 18178 18171
subst 18154 18167 18161 18172 18179
subst 18154 18161 18155 18166 18180
subst 18154 18155 17657 18160 18181
refl 18151
law 18183
subst 18153 18146 17657 18182 18184
+ 1 18148
= 18149 18186
refl 18147
law 18188
subst 18187 148 358 16720 18189
subst 18150 18151 18141 18185 18190
* 127 25
+ 146 8028
= 18192 18193
* 259 8
+ 7723 3847
= 18195 18196
all 18197
spec 74 112 2448
spec 18198 5 18199
spec 18194 1307 18200
subst 18140 18147 18141 18191 18201
subst 18140 18141 18115 18145 18202
refl 18137
law 18204
subst 18139 18131 18115 18203 18205
+ 1 18134
= 18135 18207
= 18133 1
* 51 1307
+ 225 18210
+ 12731 16764
= 18212 1
+ 5 18210
+ 17 16764
= 18215 25
spec 56 1307 2448
refl 18214
law 18218
subst 18216 18210 1307 18217 18219
+ 1 16764
= 18212 18221
refl 18211
law 18223
subst 18222 225 5 16778 18224
subst 18213 18214 18120 18220 18225
spec 16785 1307 16791
subst 18209 18211 18120 18226 18227
refl 18132
law 18229
subst 18208 18130 18120 18228 18230
subst 18136 18137 18124 18206 18231
spec 16884 18120 16885
subst 18123 18132 18124 18232 18233
subst 18123 18124 18117 18129 18234
* 11136 8564
* 11185 18109
= 18237 16882
= 18109 1
* 8003 5
* 11136 17
= 18241 1
+ 225 69
+ 12731 934
= 18244 1
+ 5 69
+ 17 934
= 18247 25
refl 18246
law 18249
subst 18248 69 1307 7897 18250
= 18244 8017
refl 18243
law 18253
subst 18252 225 5 16778 18254
subst 18245 18246 18120 18251 18255
= 16864 16867
spec 15558 17 15559
spec 18257 5 18258
subst 18242 18243 18120 18256 18259
= 18109 8364
refl 8564
law 18262
subst 18261 168 8003 11176 18263
subst 18239 18240 18120 18260 18264
refl 18236
law 18266
subst 18238 8564 18120 18265 18267
* 1 18109
= 18110 18269
subst 18270 332 11136 16366 18113
subst 18119 18236 18121 18268 18271
subst 18119 18121 18117 18235 18272
subst 18118 18108 18117 18273 18113
+ 5 358
* 8003 18275
+ 17 3670
* 11136 18277
= 18278 1
+ 1307 17657
+ 18275 18280
+ 1662 17755
+ 18277 18282
= 18283 1
+ 358 18280
+ 5 18285
+ 3670 18282
+ 17 18287
= 18288 25
= 18287 1
+ 1307 18141
+ 3670 17755
+ 1662 18292
= 18293 7903
refl 18291
law 18295
subst 18294 18141 18115 18145 18296
+ 3670 7903
+ 1662 9532
= 18298 18299
+ 1219 8
+ 5 3793
= 18301 18302
all 18303
spec 34 358 2448
spec 18304 1307 18305
spec 18300 17657 18306
subst 18290 18291 18116 18297 18307
refl 18286
law 18309
subst 18289 18285 18116 18308 18310
+ 18277 1
+ 17 9532
= 18312 18313
spec 15302 358 15303
spec 18314 18280 18315
subst 18284 18286 18117 18311 18316
* 51 18275
* 17 18275
+ 18318 18319
* 51 18277
* 112 18277
+ 18321 18322
= 18323 1
+ 18275 18319
+ 18277 18322
= 18326 18312
= 18322 1
+ 69 17791
* 112 3670
+ 934 18330
= 18331 1
+ 1307 17791
+ 1662 18330
= 18334 7903
= 18330 1
* 1307 112
spec 17424 112 17425
* 934 127
= 18339 11074
refl 17801
law 18341
subst 18340 69 1307 7897 18342
= 1 18339
spec 17699 112 17700
subst 18344 17801 17791 18345 18342
subst 18336 17801 18337 18343 18346
subst 18336 18337 17657 18338 18347
refl 18333
law 18349
subst 18335 17791 17657 18348 18350
+ 1 18330
= 18331 18352
refl 18329
law 18354
subst 18353 69 1307 7897 18355
subst 18332 18333 18280 18351 18356
* 112 25
+ 934 882
= 18358 18359
spec 8031 5 8032
spec 18360 358 18361
subst 18328 18329 18280 18357 18362
refl 18325
law 18364
subst 18327 18319 18280 18363 18365
+ 1 18322
= 18323 18367
= 18321 1
+ 225 17461
* 51 3670
+ 12731 18371
= 18372 1
+ 5 17461
+ 17 18371
= 18375 25
spec 56 358 2448
refl 18374
law 18378
subst 18376 17461 358 18377 18379
+ 1 18371
= 18372 18381
refl 18370
law 18383
subst 18382 225 5 16778 18384
subst 18373 18374 18275 18380 18385
spec 16785 358 16791
subst 18369 18370 18275 18386 18387
refl 18320
law 18389
subst 18368 18318 18275 18388 18390
subst 18324 18325 18281 18366 18391
spec 18257 18275 18258
subst 18279 18320 18281 18392 18393
subst 18279 18281 18117 18317 18394
* 8003 6054
* 11136 17953
= 18397 16864
= 17953 1
* 11136 5
* 11185 17
= 18401 1
+ 225 148
+ 12731 146
= 18404 1
+ 5 148
+ 17 146
= 18407 25
refl 18406
law 18409
subst 18408 148 358 16720 18410
+ 1 146
= 18404 18412
refl 18403
law 18414
subst 18413 225 5 16778 18415
subst 18405 18406 18275 18411 18416
spec 16884 5 16885
subst 18402 18403 18275 18417 18418
= 17953 8364
refl 6054
law 18421
subst 18420 332 11136 16366 18422
subst 18399 18400 18275 18419 18423
refl 18396
law 18425
subst 18398 6054 18275 18424 18426
* 1 17953
= 18105 18428
refl 18099
law 18430
subst 18429 168 8003 11176 18431
subst 18107 18396 18276 18427 18432
subst 18107 18276 18117 18395 18433
subst 18107 18117 18108 18274 18434
subst 18107 18108 12827 18114 18435
subst 18106 18099 12827 18436 18431
* 14371 1
= 18438 17979
= 1 18102
= 18102 1
* 398 332
* 18442 12827
* 312 423
* 18444 14371
* 1 14371
= 18445 18446
* 312 1
= 18448 10964
spec 66 398 2448
spec 18449 332 18450
refl 18443
law 18452
subst 18447 18442 12827 18451 18453
= 1 18445
* 18444 1
* 312 600
= 18456 18457
* 3395 1
* 403 59
= 18459 18460
all 18461
spec 86 398 2448
spec 18462 332 18463
spec 18458 12827 18464
subst 18455 18443 18100 18465 18453
subst 18441 18443 17920 18454 18466
refl 18100
law 18468
subst 18440 18100 17920 18467 18469
refl 17921
law 18471
subst 18439 17920 18100 18470 18472
subst 18104 12827 18099 18437 18473
* 17953 1
* 13387 18475
* 18105 18448
= 18476 18477
* 13433 59
* 403 1
* 424 18480
= 18479 18481
all 18482
* 531 17
* 18484 59
* 532 70
= 18485 18486
all 18487
all 18488
spec 940 168 2448
spec 18489 398 18490
spec 18483 6054 18491
spec 18478 17962 18492
subst 18098 18101 17921 18474 18493
refl 17983
law 18495
subst 18097 17983 17921 18494 18496
refl 17977
law 18498
subst 18096 17921 17983 18497 18499
subst 17982 17985 17968 18094 18500
+ 17974 1
= 17975 18502
refl 17973
law 18504
subst 18503 17919 17922 2448 18505
subst 17976 17977 17968 18501 18506
+ 17955 1
* 14372 18508
+ 17974 18072
= 18509 18510
* 17943 8
+ 17944 18078
= 18512 18513
all 18514
spec 74 12828 2448
spec 18515 17963 18516
spec 18511 1 18517
subst 17971 17973 17968 18507 18518
mp 17969 17970 18519
intro 18520
mp 17961 17965 18521
intro 18522
mp 17952 2448 18523
intro 18524
gen 18525
mp 17925 17941 18526
intro 18527
dne 18528
mp 17918 2448 18529
intro 18530
gen 18531
mp 17859 17909 18532
intro 18533
dne 18534
mp 17856 2448 18535
intro 18536
gen 18537
mp 218 2448 18538
intro 18539
dne 18540
intro 18541
intro 18542
intro 18543
intro 18544
gen 18545
gen 18546
gen 18547
gen 18548
mp 978 17846 18549
intro 18550
* 1771 69
= 18552 1
* 112 83
* 112 69
* 127 18555
= 18556 1
* 112 16305
* 146 148
= 1 18559
spec 18176 70 18177
refl 936
law 18562
subst 18560 936 18558 18561 18563
= 18556 8028
= 18555 1
* 17 148
= 1 18567
= 18567 1
= 18567 70
refl 16305
law 18571
subst 18570 70 8364 17410 18572
subst 18569 17789 17653 17810 18573
subst 18568 16305 17653 18574 18572
* 17 64
= 18146 1
* 1 69
= 18155 59
refl 18578
law 18580
subst 18579 69 1307 7897 18581
* 8364 5
spec 17404 5 17405
* 70 5
= 18167 8364
refl 18585
law 18587
subst 18586 70 8364 17410 18588
= 1 18167
spec 17387 5 17415
subst 18590 18585 18576 18591 18588
subst 18577 18585 18583 18589 18592
subst 18577 18583 18578 18584 18593
subst 18577 18578 17653 18582 18594
= 18555 882
refl 83
law 18597
subst 18596 59 64 17380 18598
subst 18566 18576 17653 18595 18599
subst 18566 17653 16305 18575 18600
refl 18554
law 18602
subst 18565 83 16305 18601 18603
subst 18557 18558 936 18564 18604
spec 16700 59 16701
subst 18553 18554 936 18605 18606
gen 18607
gen 18608
gen 18609
gen 18610
mp 941 18551 18611
intro 18612
* 17 17292
s 18614
= 8567 18615
imp 18616 89
all 18617
imp 18618 89
s 59
* 6 18620
= 18621 927
spec 18617 18620 2448
s 64
* 193 18624
* 1 1
* 1 18626
s 18627
= 18625 18628
* 6 5
s 18630
* 12040 18631
= 18632 1
+ 18626 18627
+ 18626 18634
+ 18626 18635
+ 1 18636
+ 1 18637
+ 1 18638
+ 51 18639
+ 51 18640
* 193 193
* 193 18642
s 18643
* 6 6
* 6 18645
s 18646
= 1 18647
= 18647 1
+ 18640 51
+ 925 926
+ 925 18651
+ 925 18652
+ 5 18653
+ 5 18654
+ 5 18655
+ 51 18656
+ 18657 51
= 18658 1
+ 18639 51
+ 51 18660
+ 18656 51
+ 51 18662
= 18663 307
= 18662 1
+ 51 18638
+ 1 18666
spec 16821 18638 16823
+ 18638 51
+ 1 18669
+ 18655 51
+ 5 18671
= 18672 8
= 18671 1
+ 51 18637
+ 1 18675
spec 16821 18637 16823
+ 18637 51
+ 1 18678
+ 18654 51
+ 5 18680
= 18681 8
= 18680 1
+ 51 18636
+ 1 18684
spec 16821 18636 16823
+ 18636 51
+ 1 18687
+ 18653 51
+ 5 18689
= 18690 8
= 18689 1
+ 51 18635
+ 18626 18693
+ 925 307
+ 925 1
+ 51 18696
= 18695 18697
+ 17292 8
+ 17292 1
+ 5 18700
= 18699 18701
all 18702
spec 34 18626 2448
spec 18703 51 18704
spec 18698 18635 18705
+ 18635 51
+ 18626 18707
+ 18652 51
+ 925 18709
= 18710 18696
= 18709 1
+ 51 18634
+ 18626 18713
spec 18698 18634 18705
+ 18634 51
+ 18626 18716
+ 18651 51
+ 925 18718
= 18719 18696
= 18718 1
+ 51 18627
+ 18626 18722
spec 18698 18627 18705
+ 18627 51
+ 18626 18725
+ 926 51
+ 925 18727
= 18728 18696
+ 926 1
+ 1 926
= 18730 18731
spec 15 18627 2448
spec 18732 51 18733
refl 18726
law 18735
subst 18729 18725 18722 18734 18736
+ 18651 1
+ 925 18730
= 18738 18739
+ 17292 5
+ 18741 1
= 18742 18699
all 18743
spec 23 18626 2448
spec 18744 18627 18745
spec 18740 51 18746
subst 18721 18726 18723 18737 18747
subst 18721 18723 18713 18724 18748
refl 18717
law 18750
subst 18720 18716 18713 18749 18751
+ 18652 1
+ 925 18738
= 18753 18754
spec 18744 18634 18745
spec 18755 51 18756
subst 18712 18717 18714 18752 18757
subst 18712 18714 18693 18715 18758
refl 18708
law 18760
subst 18711 18707 18693 18759 18761
+ 18653 1
+ 925 18753
= 18763 18764
spec 18744 18635 18745
spec 18765 51 18766
subst 18692 18708 18694 18762 18767
subst 18692 18694 18684 18706 18768
refl 18688
law 18770
subst 18691 18687 18684 18769 18771
+ 18654 1
+ 5 18763
= 18773 18774
spec 22 18636 15344
spec 18775 51 18776
subst 18683 18688 18685 18772 18777
subst 18683 18685 18675 18686 18778
refl 18679
law 18780
subst 18682 18678 18675 18779 18781
+ 18655 1
+ 5 18773
= 18783 18784
spec 22 18637 15344
spec 18785 51 18786
subst 18674 18679 18676 18782 18787
subst 18674 18676 18666 18677 18788
refl 18670
law 18790
subst 18673 18669 18666 18789 18791
+ 18656 1
+ 5 18783
= 18793 18794
spec 22 18638 15344
spec 18795 51 18796
subst 18665 18670 18667 18792 18797
subst 18665 18667 18640 18668 18798
refl 18661
law 18800
subst 18664 18660 18640 18799 18801
+ 18657 1
+ 51 18793
= 18803 18804
spec 17339 18639 17340
spec 18805 51 18806
subst 18659 18661 18641 18802 18807
s 18640
= 1 18658
+ 18640 0
s 18811
+ 18657 0
s 18813
= 18814 193
add0 18640
law 18816
refl 18812
law 18818
subst 18815 18811 18640 18817 18819
addS 18640 0
law 18821
subst 18659 18812 18809 18820 18822
refl 18650
law 18824
subst 18810 18650 18809 18823 18825
= 18647 193
= 18646 1
+ 1 18626
+ 1 18829
+ 51 18830
* 307 18831
+ 5 925
+ 5 18833
+ 51 18834
* 4009 18835
= 18836 1
+ 1 18635
+ 18831 18838
+ 5 18652
+ 18835 18840
= 18841 1
+ 18830 18838
+ 51 18843
+ 18834 18840
+ 51 18845
= 18846 307
= 18845 1
+ 18829 18838
+ 1 18849
+ 18833 18840
+ 5 18851
= 18852 8
= 18851 1
+ 18626 18838
+ 1 18855
+ 925 18840
+ 5 18857
= 18858 8
+ 925 8
+ 5 18696
= 18860 18861
spec 18703 1 18704
spec 18862 18635 18863
refl 18856
law 18865
subst 18859 18855 18637 18864 18866
+ 18833 1
= 18868 18861
spec 22 18626 15344
spec 18869 18838 18870
subst 18854 18856 18638 18867 18871
refl 18850
law 18873
subst 18853 18849 18638 18872 18874
+ 18834 1
+ 5 18868
= 18876 18877
spec 22 18829 15344
spec 18878 18838 18879
subst 18848 18850 18639 18875 18880
refl 18844
law 18882
subst 18847 18843 18639 18881 18883
+ 18835 1
+ 51 18876
= 18885 18886
spec 17339 18830 17340
spec 18887 18838 18888
subst 18842 18844 18640 18884 18889
* 51 18831
* 1 18831
+ 18891 18892
* 51 18835
* 5 18835
+ 18894 18895
= 18896 1
+ 18831 18892
+ 18835 18895
= 18899 18885
= 18895 1
* 1 18830
+ 52 18902
* 5 18834
+ 9587 18904
= 18905 1
+ 1 18902
+ 5 18904
= 18908 8
= 18904 1
* 1 18829
+ 18626 18911
* 5 18833
+ 925 18913
= 18914 18696
* 5 8
+ 925 59
= 18916 18917
spec 73 1 15445
spec 18918 18626 18919
refl 18912
law 18921
subst 18915 18911 18634 18920 18922
spec 18918 18829 18919
subst 18910 18912 18635 18923 18924
refl 18907
law 18926
subst 18909 18902 18635 18925 18927
+ 1 18904
= 18905 18929
refl 18903
law 18931
subst 18930 52 1 9638 18932
subst 18906 18907 18838 18928 18933
spec 15459 18830 15460
subst 18901 18903 18838 18934 18935
refl 18898
law 18937
subst 18900 18892 18838 18936 18938
+ 1 18895
= 18896 18940
= 18894 1
* 51 18830
+ 17458 18943
* 51 18834
+ 17458 18945
= 18946 1
+ 51 18943
+ 51 18945
= 18949 307
= 18945 1
* 51 18829
+ 55 18952
* 51 18833
+ 225 18954
= 18955 1
+ 1 18952
+ 5 18954
= 18958 8
= 18954 1
* 51 18626
+ 55 18961
* 51 925
+ 225 18963
= 18964 1
+ 1 18961
+ 5 18963
= 18967 8
spec 56 18626 2448
refl 18966
law 18970
subst 18968 18961 18626 18969 18971
+ 1 18963
= 18964 18973
refl 18962
law 18975
subst 18974 55 1 7587 18976
subst 18965 18966 18829 18972 18977
spec 16789 1 16790
spec 16788 18626 18979
subst 18960 18962 18829 18978 18980
refl 18957
law 18982
subst 18959 18952 18829 18981 18983
+ 1 18954
= 18955 18985
refl 18953
law 18987
subst 18986 55 1 7587 18988
subst 18956 18957 18830 18984 18989
spec 16788 18829 18979
subst 18951 18953 18830 18990 18991
refl 18948
law 18993
subst 18950 18943 18830 18992 18994
+ 1 18945
= 18946 18996
refl 18944
law 18998
subst 18997 17458 51 17473 18999
subst 18947 18948 18831 18995 19000
spec 17480 18830 17481
subst 18942 18944 18831 19001 19002
refl 18893
law 19004
subst 18941 18891 18831 19003 19005
subst 18897 18898 18839 18939 19006
spec 15558 1 15559
spec 15557 18831 19008
subst 18837 18893 18839 19007 19009
subst 18837 18839 18640 18890 19010
* 307 18642
* 4009 18645
= 19013 15555
= 18645 1
* 307 307
* 4009 4009
= 19017 1
+ 307 18829
spec 17338 18829 17896
* 1 307
+ 17478 19021
* 51 4009
* 5 4009
+ 19023 19024
= 19025 1
+ 307 19021
+ 4009 19024
= 19028 17337
= 19024 1
+ 52 18626
+ 9587 925
+ 1 925
= 19032 19033
refl 19031
law 19035
subst 19034 52 1 9638 19036
spec 15459 1 15460
subst 19030 19031 18829 19037 19038
refl 19027
law 19040
subst 19029 19021 18829 19039 19041
+ 1 19024
= 19025 19043
= 19023 1
+ 17458 225
= 19046 1
+ 51 55
+ 51 225
= 19049 307
refl 19048
law 19051
subst 19050 55 1 7587 19052
+ 1 225
= 19046 19054
refl 17479
law 19056
subst 19055 17458 51 17473 19057
subst 19047 19048 307 19053 19058
spec 17480 1 17481
subst 19045 17479 307 19059 19060
refl 19022
law 19062
subst 19044 17478 307 19061 19063
subst 19026 19027 19019 19042 19064
spec 15557 307 19008
subst 19018 19022 19019 19065 19066
subst 19018 19019 18831 19020 19067
* 307 193
* 4009 6
= 19070 15555
refl 19069
law 19072
subst 19071 193 307 3023 19073
* 1 6
= 18645 19075
refl 18642
law 19077
subst 19076 193 307 3023 19078
subst 19015 19069 19016 19074 19079
subst 19015 19016 18831 19068 19080
refl 19012
law 19082
subst 19014 18642 18831 19081 19083
* 1 18645
= 18646 19085
refl 18643
law 19087
subst 19086 193 307 3023 19088
subst 18828 19012 18832 19084 19089
subst 18828 18832 18640 19011 19090
refl 18644
law 19092
subst 18827 18643 18640 19091 19093
subst 18649 18809 18650 18826 19094
subst 18649 18650 18641 18808 19095
subst 18648 18644 18641 19096 19093
+ 51 307
+ 51 18829
* 19098 19099
+ 51 4009
+ 51 18833
* 19101 19102
= 19103 1
+ 1 18838
+ 51 19105
+ 19099 19106
+ 5 18840
+ 51 19108
+ 19102 19109
= 19110 1
+ 18829 19106
+ 51 19112
+ 18833 19109
+ 51 19114
= 19115 307
= 19114 1
+ 18626 19106
+ 1 19118
+ 925 19109
+ 5 19120
= 19121 8
= 19120 1
+ 18626 19105
+ 51 19124
+ 925 19108
+ 51 19126
= 19127 307
= 19126 1
spec 18862 18838 18863
subst 19129 18856 18638 18867 19130
refl 19125
law 19132
subst 19128 19124 18638 19131 19133
spec 18698 19105 18705
subst 19123 19125 18666 19134 19135
refl 19119
law 19137
subst 19122 19118 18666 19136 19138
spec 18869 19106 18870
subst 19117 19119 18667 19139 19140
subst 19117 18667 18640 18668 19141
refl 19113
law 19143
subst 19116 19112 18640 19142 19144
+ 19102 1
+ 51 18868
= 19146 19147
spec 17339 18829 17340
spec 19148 19106 19149
subst 19111 19113 18641 19145 19150
* 51 19099
* 307 19099
+ 19152 19153
* 51 19102
* 4009 19102
+ 19155 19156
= 19157 1
+ 19099 19153
+ 19102 19156
= 19160 19146
= 19156 1
+ 1 18634
+ 19099 19163
+ 5 18651
+ 19102 19165
= 19166 1
+ 18829 19163
+ 51 19168
+ 18833 19165
+ 51 19170
= 19171 307
= 19170 1
+ 18626 19163
+ 1 19174
+ 925 19165
+ 5 19176
= 19177 8
spec 18862 18634 18863
refl 19175
law 19180
subst 19178 19174 18838 19179 19181
spec 18869 19163 18870
subst 19173 19175 19105 19182 19183
refl 19169
law 19185
subst 19172 19168 19105 19184 19186
spec 19148 19163 19149
subst 19167 19169 19106 19187 19188
* 1 19099
+ 19152 19190
* 5 19102
+ 19155 19192
= 19193 1
+ 19099 19190
+ 19102 19192
= 19196 19146
= 19192 1
+ 52 18911
+ 9587 18913
= 19200 1
+ 1 18911
+ 5 18913
= 19203 8
refl 19202
law 19205
subst 19204 18911 18634 18920 19206
+ 1 18913
= 19200 19208
refl 19199
law 19210
subst 19209 52 1 9638 19211
subst 19201 19202 19163 19207 19212
spec 15459 18829 15460
subst 19198 19199 19163 19213 19214
refl 19195
law 19216
subst 19197 19190 19163 19215 19217
+ 1 19192
= 19193 19219
= 19155 1
+ 17458 18952
+ 17458 18954
= 19223 1
+ 51 18952
+ 51 18954
= 19226 307
refl 19225
law 19228
subst 19227 18952 18829 18981 19229
= 19223 18985
refl 19222
law 19232
subst 19231 17458 51 17473 19233
subst 19224 19225 19099 19230 19234
spec 17480 18829 17481
subst 19221 19222 19099 19235 19236
refl 19191
law 19238
subst 19220 19152 19099 19237 19239
subst 19194 19195 19164 19218 19240
spec 15557 19099 19008
subst 19162 19191 19164 19241 19242
subst 19162 19164 19106 19189 19243
refl 19159
law 19245
subst 19161 19153 19106 19244 19246
+ 1 19156
= 19157 19248
refl 19154
law 19250
subst 19249 19152 19099 19237 19251
subst 19158 19159 19107 19247 19252
* 19101 1
+ 55 15555
= 19254 19255
spec 15558 307 15559
spec 19256 19099 19257
subst 19104 19154 19107 19253 19258
subst 19104 19107 18641 19151 19259
* 193 1
s 19261
* 19098 19262
* 19101 18631
= 19264 19254
= 18631 1
+ 18829 51
+ 18833 51
= 19268 1
+ 51 18626
+ 1 19270
spec 16821 18626 16823
+ 18626 51
+ 1 19273
+ 925 51
+ 5 19275
= 19276 8
= 18696 19033
spec 15 18626 2448
spec 19278 51 19279
refl 19274
law 19281
subst 19277 19273 19270 19280 19282
spec 18869 51 18870
subst 19269 19274 19271 19283 19284
subst 19269 19271 19099 19272 19285
s 18829
= 1 19268
+ 18829 0
s 19289
+ 18833 0
s 19291
= 19292 193
add0 18829
law 19294
refl 19290
law 19296
subst 19293 19289 18829 19295 19297
addS 18829 0
law 19299
subst 19269 19290 19287 19298 19300
refl 19267
law 19302
subst 19288 19267 19287 19301 19303
= 18631 193
= 18630 1
* 307 1
* 4009 5
= 19308 1
+ 55 18626
+ 225 925
= 19311 19033
refl 19310
law 19313
subst 19312 55 1 7587 19314
spec 15557 1 19008
subst 19309 19310 18829 19315 19316
= 18630 64
refl 19261
law 19319
subst 19318 193 307 3023 19320
subst 19306 19307 18829 19317 19321
refl 19262
law 19323
subst 19305 19261 18829 19322 19324
subst 19266 19287 19267 19304 19325
subst 19266 19267 19099 19286 19326
refl 19263
law 19328
subst 19265 19262 19099 19327 19329
* 1 18631
= 18632 19331
s 193
= 12040 1
+ 307 51
+ 4009 51
= 19336 1
+ 51 2435
+ 51 3001
= 19339 307
refl 19338
law 19341
subst 19340 2435 307 3004 19342
spec 17338 51 17896
subst 19337 19338 19098 19343 19344
s 307
= 1 19336
+ 307 0
s 19348
+ 4009 0
s 19350
= 19351 193
add0 307
law 19353
refl 19349
law 19355
subst 19352 19348 307 19354 19356
addS 307 0
law 19358
subst 19337 19349 19346 19357 19359
refl 19335
law 19361
subst 19347 19335 19346 19360 19362
= 12040 193
refl 19333
law 19365
subst 19364 193 307 3023 19366
subst 19334 19346 19335 19363 19367
subst 19334 19335 19098 19345 19368
* 19333 19262
refl 19370
law 19371
subst 19332 19333 19098 19369 19372
subst 18633 19263 19100 19330 19373
subst 18633 19100 18641 19260 19374
subst 18633 18641 18644 19097 19375
subst 18629 193 5 8884 19376
mp 18622 18623 19377
intro 19378
mp 18619 2448 19379
intro 19380
gen 19381
mp 196 8870 19382
intro 19383
dne 19384
intro 19385
gen 19386
mp 933 18613 19387
intro 19388
mp 192 11897 8822
intro 19390
gen 19391
mp 924 19389 19392
intro 19393
imp 1263 908
imp 311 19395
all 19396
imp 19397 912
imp 19398 89
imp 19399 89
imp 311 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 920 19405
all 19406
imp 1306 908
imp 311 19408
all 19409
imp 19410 200
imp 19411 89
imp 19412 89
imp 311 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
ind 920
= 59 168
imp 19420 89
all 19421
imp 19422 89
imp 1306 19423
imp 311 19424
all 19425
imp 102 89
imp 19426 19427
imp 19428 89
imp 19429 89
imp 486 19430
imp 19431 89
spec 19416 193 2448
mp 486 2448 17861
spec 3444 0 7236
mp 311 19435 2448
mp 1306 19436 2448
mp 1302 12016 19437
intro 19438
dne 19439
intro 19440
intro 19441
gen 19442
mp 19426 2448 19443
mp 102 19444 14730
intro 19445
mp 19429 19434 19446
intro 19447
mp 19432 19433 19448
intro 19449
mp 19418 19419 19450
imp 12179 908
imp 311 19452
all 19453
imp 19454 6088
imp 19455 89
imp 19456 89
imp 311 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
* 5 168
= 307 19463
imp 19464 89
all 19465
imp 19466 89
* 17 332
= 59 19468
imp 19469 89
all 19470
imp 19471 89
imp 1263 19472
imp 311 19473
all 19474
= 113 19463
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19475 19480
imp 19481 89
imp 19482 89
imp 19467 19483
imp 19484 89
spec 19460 19075 2448
spec 816 1 2448
spec 815 6 19487
mp 311 19488 2448
mp 1259 19489 12208
mp 19467 2448 19490
= 1 168
imp 19492 89
= 70 112
imp 19494 89
all 19495
imp 19496 89
= 70 148
imp 19498 89
all 19499
imp 19500 89
imp 19497 19501
spec 893 1 2448
spec 892 5 19503
spec 19502 168 19504
imp 562 993
imp 311 19506
spec 19507 1 2448
mp 311 19508 2448
spec 895 17 17174
spec 209 168 17172
mp 1263 19511 2448
mp 19493 19512 2448
mp 628 19510 19513
mp 454 19509 19514
mp 908 19505 19515
mp 19472 2448 19516
intro 19517
= 64 19463
spec 19470 5 2448
= 8364 19468
subst 3480 1 168 2448 3668
* 1 332
= 616 19523
spec 66 168 2448
spec 19524 5 19525
subst 19521 168 1 19522 19526
mp 19519 19520 19527
intro 19528
mp 19472 2448 19529
intro 19530
mp 19493 19518 19531
intro 19532
dne 19533
intro 19534
intro 19535
gen 19536
mp 19475 2448 19537
= 8 19463
imp 19539 89
all 19540
imp 19541 89
spec 7396 1 7397
spec 6982 19075 19543
mp 121 19544 2448
spec 903 1 2448
spec 902 6 19546
mp 1259 19547 12208
mp 19542 19545 19548
mp 19479 19538 19549
intro 19550
mp 19482 19491 19551
intro 19552
mp 19485 19486 19553
intro 19554
intro 19555
mp 121 2448 2448
intro 19557
intro 19558
mp 913 2448 19559
intro 19560
dne 19561
mp 121 19556 19562
intro 19563
mp 911 2448 2448
intro 19565
intro 19566
mp 913 2448 19567
intro 19568
dne 19569
mp 911 19564 19570
intro 19571
mp 914 2448 2448
intro 19573
intro 19574
mp 916 2448 19575
intro 19576
dne 19577
mp 914 19572 19578
intro 19579
mp 916 2448 14074
intro 19581
dne 19582
mp 311 19580 19583
intro 19584
mp 917 19585 2448
mp 19462 2448 19586
intro 19587
gen 19588
mp 919 2448 19589
intro 19590
dne 19591
intro 19592
gen 19593
mp 19407 19451 19594
gen 19595
mp 922 19394 19596
intro 19597
= 9601 69
imp 19599 89
all 19600
imp 19601 89
= 25 8008
imp 19603 89
all 19604
imp 19605 89
= 113 8010
imp 19607 89
all 19608
imp 19609 89
+ 8010 1
= 19611 5
imp 19612 89
all 19613
imp 19614 89
imp 19615 121
imp 19610 19616
spec 6983 9587 6984
spec 19617 59 19618
= 5 9587
imp 1788 121
spec 110 5 2448
spec 19621 9587 19622
= 1 8008
refl 9587
law 19625
subst 19624 9587 5 10891 19626
mp 19620 19623 19627
mp 19606 19619 19628
= 19611 148
imp 19630 89
all 19631
imp 19632 89
imp 311 19633
imp 6011 19634
all 7720
= 7722 148
imp 19637 89
all 19638
imp 19639 89
imp 108 19640
imp 8542 19641
all 19642
all 19643
spec 157 5 2448
spec 19644 5 19645
spec 19636 51 19646
spec 19635 1 19647
mp 9613 19648 14103
mp 311 19649 2448
mp 19602 19629 19650
intro 19651
gen 19652
gen 19653
mp 904 19598 19654
intro 19655
+ 4011 1
= 19657 3001
imp 19658 89
all 19659
imp 19660 89
= 11208 18
imp 19662 89
all 19663
imp 19664 89
imp 19665 3998
all 19666
spec 166 5 2448
spec 19667 1 19668
spec 164 51 19669
= 169 3001
imp 19671 89
all 19672
imp 19673 89
= 19657 168
imp 19675 89
all 19676
imp 19677 89
+ 11162 1
= 19679 332
imp 19680 89
all 19681
imp 19682 89
= 19679 5
imp 19684 89
all 19685
imp 19686 89
imp 7438 19687
imp 19683 19688
+ 11197 1
= 19690 17
imp 19691 89
all 19692
imp 19693 89
= 19690 5
imp 19695 89
all 19696
imp 19697 89
imp 108 19698
imp 19694 19699
all 19700
spec 125 3001 2448
spec 19701 6 19702
spec 19689 2435 19703
= 3001 6
imp 8039 19687
spec 110 3001 2448
spec 19706 6 19707
refl 6
law 19709
subst 19492 6 4009 8052 19710
subst 8039 4009 6 19711 4015
mp 19705 19708 19712
mp 19678 19704 19713
= 7 3001
imp 19715 89
all 19716
imp 19717 89
imp 186 7438
imp 8551 19719
spec 7447 193 7448
spec 19720 2435 19721
mp 173 19722 2448
= 193 2435
imp 2536 186
spec 110 193 2448
spec 19725 2435 19726
mp 19724 19727 3024
mp 19718 19723 19728
mp 19674 19714 19729
mp 19661 19670 19730
intro 19731
gen 19732
gen 19733
mp 897 19656 19734
intro 19735
= 8028 934
imp 19737 89
all 19738
imp 19739 89
* 112 64
= 19741 69
spec 19738 64 2448
* 127 1307
= 19744 1
* 882 5
* 1781 17
= 19747 8364
refl 19746
law 19749
subst 19748 882 17 2448 19750
= 1 19747
spec 11084 5 11090
subst 19752 19746 19741 19753 19750
subst 19745 19746 69 19751 19754
mp 19742 19743 19755
intro 19756
mp 19740 2448 19757
intro 19758
gen 19759
mp 885 2448 19760
intro 19761
dne 19762
intro 19763
gen 19764
gen 19765
gen 19766
mp 894 19736 19767
intro 19768
= 7 358
imp 19770 89
all 19771
imp 19772 89
imp 503 505
imp 396 505
= 333 260
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 454 19780
imp 19781 89
imp 19782 89
imp 11514 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 390 19788
imp 495 19789
imp 19790 89
imp 19775 19791
imp 19792 89
imp 19793 89
imp 19774 19794
imp 19795 89
imp 859 19796
imp 204 19797
imp 797 19798
imp 390 19799
imp 495 19800
imp 2385 2421
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 499 19806
imp 1500 19807
imp 19808 89
imp 506 19809
imp 19810 89
imp 19811 89
imp 2370 19812
imp 19813 89
imp 19779 19814
imp 454 19815
imp 1394 19816
imp 499 19817
imp 1500 19818
all 19819
= 563 313
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 562 19825
imp 19826 89
imp 19827 89
imp 2312 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 499 19833
imp 2244 19834
imp 19835 89
imp 506 19836
imp 19837 89
imp 19838 89
imp 2297 19839
imp 19840 89
imp 8990 19841
imp 454 19842
imp 2413 19843
imp 499 19844
imp 2244 19845
all 19846
all 19847
spec 592 17 2448
spec 19848 1 19849
spec 19820 5 19850
spec 19801 1 19851
mp 386 19852 2448
imp 797 311
imp 1394 311
all 19855
spec 835 17 2448
mp 499 19857 7549
spec 19856 5 19858
spec 19854 1 19859
mp 831 19860 2448
mp 311 19853 19861
mp 831 19862 2448
mp 92 19863 9630
+ 226 1
= 19865 358
imp 19866 89
all 19867
imp 19868 89
= 7 226
imp 19870 89
all 19871
imp 19872 89
= 169 12732
imp 19874 89
all 19875
imp 19876 89
+ 12732 1
= 19878 5
imp 19879 89
all 19880
imp 19881 89
imp 19882 186
imp 19877 19883
s 55
spec 16959 19885 16960
spec 19884 8364 19886
= 193 19885
spec 19725 19885 19726
= 1 226
= 226 1
= 226 193
refl 19885
law 19893
subst 19892 55 1 7587 19894
subst 19891 193 2435 3022 19895
subst 19891 2435 307 3004 19896
subst 19890 19885 307 19897 19894
subst 2536 307 19885 19898 3023
mp 19888 19889 19899
mp 19873 19887 19900
= 1861 358
imp 19902 89
all 19903
imp 19904 89
= 19865 148
imp 19906 89
all 19907
imp 19908 89
= 19878 146
imp 19910 89
all 19911
imp 19912 89
imp 7698 19882
imp 19913 19914
+ 12694 1
= 19916 17
imp 19917 89
all 19918
imp 19919 89
= 19916 5
imp 19921 89
all 19922
imp 19923 89
imp 108 19924
imp 19920 19925
all 19926
spec 125 19885 2448
spec 19927 70 19928
spec 19915 8364 19929
= 19878 1781
imp 19931 89
all 19932
imp 19933 89
imp 108 19934
imp 390 19935
imp 495 19936
= 19878 7723
imp 19938 89
all 19939
imp 19940 89
imp 108 19941
imp 390 19942
imp 1500 19943
all 19944
= 19878 148
imp 19946 89
all 19947
imp 19948 89
imp 108 19949
imp 390 19950
imp 386 19951
all 19952
all 19953
spec 852 51 2448
spec 19954 17 19955
spec 19945 1 19956
spec 19937 1 19957
mp 386 19958 2448
mp 311 19959 19861
mp 92 19960 9630
mp 19909 19930 19961
spec 11865 8364 11866
mp 17378 19963 17410
mp 19905 19962 19964
mp 19869 19901 19965
mp 19773 19864 19966
intro 19967
intro 19968
gen 19969
gen 19970
gen 19971
mp 881 19769 19972
intro 19973
+ 17953 1
= 19975 148
imp 19976 89
all 19977
imp 19978 89
= 842 17953
imp 19980 89
all 19981
imp 19982 89
= 1405 13767
imp 19984 89
all 19985
imp 19986 89
+ 13767 1
= 19988 5
imp 19989 89
all 19990
imp 19991 89
= 1405 5
imp 19993 89
all 19994
imp 19995 89
imp 19992 19996
imp 19987 19997
= 10987 17
imp 19999 89
all 20000
imp 20001 89
= 10987 5
imp 20003 89
all 20004
imp 20005 89
imp 108 20006
imp 20002 20007
all 20008
spec 125 17286 2448
spec 20009 6054 20010
spec 19998 70 20011
+ 146 51
+ 20013 1
= 20014 17953
imp 20015 89
all 20016
imp 20017 89
= 842 20013
imp 20019 89
all 20020
imp 20021 89
+ 1403 51
= 1405 20023
imp 20024 89
all 20025
imp 20026 89
+ 20023 1
= 20028 5
imp 20029 89
all 20030
imp 20031 89
imp 20032 19996
imp 20027 20033
+ 148 51
spec 20009 20035 20010
spec 20034 6054 20036
= 17286 20035
= 841 1
imp 20039 19996
spec 110 17286 2448
spec 20040 20035 20041
= 1 20013
= 20013 1
spec 18143 51 18144
= 20013 2435
refl 20035
law 20047
subst 20046 148 358 16720 20048
subst 20044 17505 17306 20045 20049
subst 20043 20035 17306 20050 20048
s 358
+ 3670 51
= 1 20053
= 20053 1
+ 3670 0
s 20056
= 20057 193
add0 358
law 20059
refl 17511
law 20061
subst 20058 17510 358 20060 20062
addS 358 0
law 20064
subst 20055 17511 20052 20063 20065
refl 17505
law 20067
subst 20054 17505 20052 20066 20068
= 841 193
refl 17286
law 20071
subst 20070 148 358 16720 20072
subst 20039 20052 17505 20069 20073
subst 20039 17505 17306 20045 20074
subst 20039 17306 20035 20051 20075
mp 20038 20042 20076
mp 20022 20037 20077
+ 146 17
+ 20079 1
= 20080 17953
imp 20081 89
all 20082
imp 20083 89
= 20014 20079
imp 20085 89
all 20086
imp 20087 89
+ 1403 112
= 20028 20089
imp 20090 89
all 20091
imp 20092 89
+ 20089 1
= 20094 5
imp 20095 89
all 20096
imp 20097 89
imp 20098 20032
imp 20093 20099
+ 2223 51
+ 20101 1
= 20102 17
imp 20103 89
all 20104
imp 20105 89
= 20102 5
imp 20107 89
all 20108
imp 20109 89
imp 108 20110
imp 20106 20111
all 20112
+ 148 5
spec 125 20035 2448
spec 20113 20114 20115
spec 20100 6054 20116
= 147 146
imp 20118 89
all 20119
imp 20120 89
= 2358 1403
imp 20122 89
all 20123
imp 20124 89
+ 1403 5
= 20028 20126
imp 20127 89
all 20128
imp 20129 89
imp 311 20130
imp 20125 20131
= 2224 2223
imp 20133 89
all 20134
imp 20135 89
+ 2223 17
+ 20137 1
+ 2223 5
= 20138 20139
imp 20140 89
all 20141
imp 20142 89
imp 108 20143
imp 20136 20144
all 20145
= 2551 112
imp 20147 89
all 20148
imp 20149 89
+ 2550 17
+ 20151 1
= 20152 135
imp 20153 89
all 20154
imp 20155 89
imp 108 20156
imp 20150 20157
all 20158
all 20159
spec 144 148 2448
spec 20160 148 20161
spec 20146 51 20162
spec 20132 5 20163
spec 92 148 2448
mp 20121 20164 20165
mp 390 20166 2448
mp 20088 20117 20167
= 20114 6054
= 20079 1
imp 20170 20098
spec 110 20114 2448
spec 20171 6054 20172
= 1 17953
subst 20174 6054 18275 18424 18422
+ 358 5
spec 18143 5 18144
= 20079 42
refl 20114
law 20179
subst 20178 148 358 16720 20180
subst 20170 20176 18275 20177 20181
subst 20170 18275 6054 20175 20182
mp 20169 20173 20183
mp 20084 20168 20184
mp 20018 20078 20185
mp 19983 20012 20186
= 19988 1781
imp 20188 89
all 20189
imp 20190 89
imp 121 20191
imp 8157 20192
* 748 17
+ 20194 1
= 20195 7723
imp 20196 89
all 20197
imp 20198 89
imp 108 20199
imp 8167 20200
all 20201
* 2027 17
+ 20203 1
= 20204 148
imp 20205 89
all 20206
imp 20207 89
imp 108 20208
imp 8180 20209
all 20210
all 20211
spec 157 332 2448
spec 20212 17 20213
spec 20202 5 20214
spec 20193 1 20215
mp 840 20216 2448
mp 108 20217 2448
mp 19979 20187 20218
intro 20219
intro 20220
intro 20221
gen 20222
gen 20223
gen 20224
gen 20225
mp 853 19974 20226
intro 20227
imp 783 311
all 20229
imp 833 20230
all 20231
imp 720 311
all 20233
ind 833
imp 357 721
spec 723 5 2448
spec 20236 1 20237
mp 720 20238 2448
subst 3480 1 51 20239 3668
spec 92 51 2448
subst 311 51 1 20240 20241
intro 20242
gen 20243
mp 20234 20235 20244
= 5 11074
imp 20246 89
imp 11514 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 11455 20252
imp 10940 89
imp 10749 20254
all 20255
spec 808 17 2448
spec 20256 5 20257
spec 20253 1 20258
mp 783 20259 2448
mp 799 2448 2448
intro 20261
intro 20262
mp 801 2448 20263
intro 20264
dne 20265
subst 1748 5 798 20266 2999
spec 815 112 19487
imp 11514 311
spec 20269 1 2448
mp 797 2448 2448
intro 20271
intro 20272
mp 801 2448 20273
intro 20274
dne 20275
mp 797 20270 20276
mp 311 20268 20277
mp 945 20278 2448
subst 311 798 5 20267 20279
mp 390 2448 20280
intro 20281
gen 20282
mp 804 20260 20283
intro 20284
dne 20285
intro 20286
gen 20287
intro 20288
gen 20289
mp 20232 20245 20290
intro 20291
gen 20292
mp 836 20228 20293
intro 20294
+ 17458 1
= 20296 69
imp 20297 89
all 20298
imp 20299 89
= 307 17458
imp 20301 89
all 20302
imp 20303 89
= 20296 5
imp 20305 89
all 20306
imp 20307 89
imp 20308 311
imp 20304 20309
spec 3445 17458 3446
spec 20310 59 20311
= 51 17458
= 51 1
imp 20314 311
spec 110 51 2448
spec 20315 17458 20316
= 1 17458
refl 17458
law 20319
subst 20318 17458 51 17473 20320
mp 20313 20317 20321
mp 20304 20312 20322
= 20296 148
imp 20324 89
all 20325
imp 20326 89
imp 311 20327
imp 499 20328
= 14936 1781
imp 20330 89
all 20331
imp 20332 89
imp 108 20333
imp 945 20334
all 20335
spec 14951 5 14952
spec 20336 51 20337
spec 20329 1 20338
mp 390 20339 2448
mp 311 20340 2448
mp 20300 20323 20341
intro 20342
intro 20343
gen 20344
gen 20345
mp 817 20295 20346
intro 20347
imp 11520 89
= 112 3848
imp 20350 89
imp 11545 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
s 18484
= 7 20357
imp 20358 89
all 20359
imp 20360 89
* 1 20357
+ 20362 5
= 112 20363
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 20361 20368
imp 20369 89
imp 20370 89
all 20371
imp 12663 89
all 20373
imp 20374 89
all 20375
spec 746 5 2448
spec 20376 1 20377
spec 744 112 20378
= 127 10955
imp 20380 89
imp 11641 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
spec 20384 1 2448
= 127 232
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
imp 230 20392
imp 20393 89
= 398 251
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 249 20399
imp 20400 89
= 398 519
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 518 20406
imp 20407 89
imp 20401 20408
imp 1445 20409
all 20410
all 20411
= 169 1450
imp 20413 89
all 20414
imp 20415 89
+ 1455 17
= 127 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20416 20422
imp 20423 89
imp 20424 89
imp 20412 20425
imp 20426 89
imp 20427 89
imp 20394 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
spec 11543 17 2448
= 224 12732
imp 20435 89
all 20436
imp 20437 89
+ 12737 51
= 112 20439
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 20438 20444
imp 20445 89
* 263 127
s 20447
= 406 20448
imp 20449 89
all 20450
imp 20451 89
* 1 20448
+ 20453 404
= 259 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20452 20459
imp 20460 89
imp 1208 20461
imp 510 20462
all 20463
all 20464
imp 20465 20371
imp 20466 89
imp 20467 89
imp 20446 20468
imp 20469 89
spec 20431 5 2448
mp 20446 2448 2448
= 333 2029
imp 20473 89
all 20474
imp 20475 89
* 1264 259
s 20477
= 514 20478
imp 20479 89
all 20480
imp 20481 89
* 1 20478
+ 20483 512
= 398 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20482 20489
imp 20490 89
imp 13472 20491
imp 20476 20492
* 263 398
s 20494
= 1512 20495
imp 20496 89
all 20497
imp 20498 89
* 1 20495
+ 20500 1510
= 312 20501
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 20499 20506
imp 20507 89
imp 1084 20508
imp 10028 20509
all 20510
spec 20511 5 2448
spec 20493 1 20512
= 2485 2027
imp 20514 89
all 20515
imp 20516 89
imp 13699 7438
imp 6619 20518
spec 7447 398 7448
spec 20519 748 20520
mp 510 20521 2448
spec 102 398 2448
mp 20517 20522 20523
mp 9028 20513 20524
mp 1208 20525 2448
intro 20526
intro 20527
gen 20528
gen 20529
mp 20465 2448 20530
mp 20370 20531 2448
intro 20532
mp 20467 20472 20533
intro 20534
mp 20470 20471 20535
intro 20536
mp 20433 20434 20537
intro 20538
mp 11545 2448 20539
* 9032 17
s 20541
= 693 20542
imp 20543 89
all 20544
imp 20545 89
* 1 20542
+ 20547 691
= 112 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
imp 20546 20553
imp 20554 89
= 563 20542
imp 20556 89
all 20557
imp 20558 89
+ 20547 127
= 112 20560
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 20559 20565
imp 20566 89
* 9140 112
s 20568
= 1557 20569
imp 20570 89
all 20571
imp 20572 89
* 1 20569
+ 20574 259
= 127 20575
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 20573 20580
imp 20581 89
= 7 20569
imp 20583 89
all 20584
imp 20585 89
+ 20574 5
= 127 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 20586 20592
imp 20593 89
imp 20594 3919
imp 20582 20595
* 10035 127
s 20597
= 169 20598
imp 20599 89
all 20600
imp 20601 89
* 1 20598
+ 20603 17
= 259 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20602 20609
imp 20610 89
= 7 20598
imp 20612 89
all 20613
imp 20614 89
+ 20603 5
= 259 20616
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
imp 20615 20621
imp 20622 89
imp 20623 104
imp 20611 20624
all 20625
imp 13472 104
imp 13460 20627
all 20628
all 20629
= 312 664
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
imp 662 20635
imp 20636 89
= 312 676
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
imp 675 20642
imp 20643 89
imp 20644 104
imp 20637 20645
all 20646
all 20647
all 20648
spec 689 17 2448
spec 20649 5 20650
spec 20630 423 20651
spec 20626 112 20652
spec 20596 3848 20653
mp 20567 20654 2448
= 1557 531
imp 20656 89
all 20657
imp 20658 89
= 2317 748
imp 20660 89
all 20661
imp 20662 89
* 748 112
s 20664
= 7 20665
imp 20666 89
all 20667
imp 20668 89
* 1 20665
+ 20670 5
= 127 20671
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 20669 20676
imp 20677 89
= 315 20569
imp 20679 89
all 20680
imp 20681 89
+ 20574 313
= 127 20683
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
imp 20682 20688
imp 20689 89
imp 20678 20690
imp 20663 20691
imp 9028 20462
all 20693
spec 20694 127 2448
spec 20692 1 20695
spec 92 423 2448
mp 20659 20696 20697
mp 20370 20698 2448
mp 20555 20655 20699
mp 20350 20540 20700
intro 20701
mp 20353 20387 20702
intro 20703
mp 20386 2448 20704
intro 20705
gen 20706
mp 20372 20379 20707
intro 20708
dne 20709
intro 20710
mp 771 2448 2448
intro 20712
intro 20713
mp 773 2448 20714
intro 20715
dne 20716
mp 771 20711 20717
intro 20718
mp 755 2448 2448
intro 20720
intro 20721
mp 773 2448 20722
intro 20723
dne 20724
mp 755 20719 20725
intro 20726
mp 774 2448 2448
intro 20728
intro 20729
mp 776 2448 20730
intro 20731
dne 20732
mp 774 20727 20733
intro 20734
mp 776 2448 13362
intro 20736
dne 20737
mp 239 20735 20738
intro 20739
mp 777 20740 2448
mp 20356 2448 20741
intro 20742
gen 20743
mp 779 2448 20744
intro 20745
dne 20746
mp 20349 2448 20747
intro 20748
gen 20749
mp 782 2448 20750
intro 20751
dne 20752
intro 20753
gen 20754
gen 20755
gen 20756
mp 809 20348 20757
intro 20758
imp 651 89
all 20760
+ 1032 5
= 20762 17
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
imp 675 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
* 193 5
spec 735 20773 2448
spec 20772 17 20774
imp 683 89
all 20776
imp 20777 89
spec 20776 1 2448
= 20762 259
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
imp 675 20784
imp 20785 89
imp 20786 683
* 958 1
+ 20788 5
= 20789 398
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
imp 12538 20794
imp 20795 89
imp 20796 12547
all 20797
= 644 312
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
imp 249 20803
imp 20804 89
= 312 251
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 249 20810
imp 20811 89
imp 20805 20812
all 20813
all 20814
spec 740 112 2448
spec 20815 17 20816
spec 20798 5 20817
spec 20787 1 20818
mp 651 20819 2448
mp 258 20779 20820
intro 20821
mp 20778 2448 20822
intro 20823
gen 20824
mp 20761 20775 20825
intro 20826
dne 20827
gen 20828
gen 20829
gen 20830
mp 747 20759 20831
intro 20832
mp 249 2448 2448
intro 20834
intro 20835
mp 650 2448 20836
intro 20837
dne 20838
mp 249 2448 20839
mp 648 2448 2448
intro 20841
intro 20842
mp 650 2448 20843
intro 20844
dne 20845
spec 666 1 2448
+ 14835 17
= 20848 42
= 1032 663
spec 66 245 2448
spec 20850 1 20851
refl 644
law 20853
subst 20849 643 250 20852 20854
= 1 20848
subst 20856 644 127 2448 20854
subst 8543 644 251 20855 20857
mp 252 20847 20858
intro 20859
mp 668 2448 20860
intro 20861
gen 20862
mp 647 20846 20863
intro 20864
dne 20865
mp 255 20840 20866
intro 20867
intro 20868
gen 20869
gen 20870
gen 20871
gen 20872
mp 741 20833 20873
intro 20874
= 629 168
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 628 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 734 20885
all 20886
= 8889 0
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 8888 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
ind 734
+ 58 0
= 20899 0
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
imp 486 20904
imp 20905 89
spec 20895 0 2448
* 193 0
+ 20908 0
= 20909 0
spec 20901 0 2448
* 6 0
+ 20912 0
= 20913 1
mul0 193
law 20915
add0 20908
law 20917
subst 20914 20908 0 20916 20918
mp 20910 20911 20919
intro 20920
mp 20903 19434 20921
intro 20922
mp 20906 20907 20923
intro 20924
mp 20897 20898 20925
+ 600 5
= 20927 332
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
imp 8904 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
mp 728 2448 2448
intro 20938
intro 20939
mp 730 2448 20940
intro 20941
dne 20942
+ 18026 5
= 20944 423
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 8919 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
= 6 332
imp 20955 89
= 12771 423
imp 20957 89
all 20958
imp 20959 89
+ 600 168
= 20961 332
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
imp 20960 20966
imp 20967 89
spec 20952 6 2448
imp 8038 89
= 1265 5
imp 20971 89
all 20972
imp 20973 89
imp 20970 20974
imp 7438 20975
spec 210 6 2448
spec 20976 332 20977
mp 14109 20978 2448
mp 20956 20979 2448
mp 20960 2448 20980
+ 616 6
= 20982 168
spec 20963 1 2448
+ 424 168
= 20985 1
s 629
+ 424 17
s 20988
= 20989 193
refl 20987
law 20991
subst 20990 629 17 2448 20992
addS 616 5
law 20994
subst 20986 20987 168 20993 20995
mp 20983 20984 20996
intro 20997
mp 20965 20981 20998
intro 20999
mp 20968 20969 21000
intro 21001
mp 20954 2448 21002
intro 21003
+ 600 0
= 21005 332
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
imp 8502 21010
imp 21011 89
spec 20952 0 2448
spec 486 112 2448
mp 8502 2448 21014
* 332 193
+ 21016 0
= 21017 168
spec 21007 193 2448
* 423 6
+ 21020 0
= 21021 1
+ 616 332
+ 424 423
= 21024 1
+ 64 1
+ 64 168
= 21026 21027
= 1 423
subst 19492 6 332 2448 19710
subst 21029 332 6 21030 7918
+ 58 6
refl 21032
law 21033
subst 21028 6 332 21031 21034
subst 21025 20982 168 20996 21035
mulS 332 1
law 21037
add0 21016
law 21039
subst 21022 21016 21023 21038 21040
subst 21022 21023 168 21036 21041
mp 21018 21019 21042
intro 21043
mp 21009 21015 21044
intro 21045
mp 21012 21013 21046
intro 21047
mp 20954 2448 21048
intro 21049
mp 20956 21004 21050
intro 21051
dne 21052
mp 20954 2448 21053
intro 21054
gen 21055
mp 727 20943 21056
intro 21057
dne 21058
intro 21059
mp 628 2448 2448
intro 21061
intro 21062
mp 730 2448 21063
intro 21064
dne 21065
mp 628 21060 21066
mp 20937 2448 21067
intro 21068
gen 21069
mp 733 2448 21070
intro 21071
dne 21072
intro 21073
gen 21074
mp 20887 20926 21075
gen 21076
mp 736 20875 21077
intro 21078
= 5 51
= 17 51
= 563 12732
imp 21082 89
all 21083
imp 21084 89
+ 12737 127
= 112 21086
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
imp 21085 21091
imp 21092 89
imp 12745 2535
imp 21093 21094
= 169 12694
imp 21096 89
all 21097
imp 21098 89
+ 12699 17
= 127 21100
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
imp 21099 21105
imp 21106 89
= 7 12694
imp 21108 89
all 21109
imp 21110 89
+ 12699 5
= 127 21112
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 21111 21117
imp 21118 89
imp 21119 104
imp 21107 21120
all 21121
= 398 664
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
imp 662 21127
imp 21128 89
= 398 676
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
imp 675 21134
imp 21135 89
imp 21136 104
imp 21129 21137
all 21138
all 21139
all 21140
spec 689 5 2448
spec 21141 1 21142
spec 687 0 21143
spec 21122 17 21144
spec 21095 51 21145
mp 345 21146 2448
mp 239 21147 2448
intro 21148
mp 345 2448 2448
intro 21150
intro 21151
mp 710 2448 21152
intro 21153
dne 21154
mp 345 21149 21155
intro 21156
mp 709 2448 2448
intro 21158
intro 21159
mp 710 2448 21160
intro 21161
dne 21162
mp 709 21157 21163
intro 21164
mp 711 2448 2448
intro 21166
intro 21167
mp 713 2448 21168
intro 21169
dne 21170
mp 711 21165 21171
intro 21172
mp 713 2448 13362
intro 21174
dne 21175
mp 239 21173 21176
intro 21177
mp 714 21178 2448
mp 21081 2448 21179
intro 21180
gen 21181
mp 716 2448 21182
intro 21183
dne 21184
mp 21080 2448 21185
intro 21186
gen 21187
mp 719 2448 21188
intro 21189
dne 21190
intro 21191
gen 21192
gen 21193
mp 724 21079 21194
intro 21195
+ 1032 17
= 21197 259
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
imp 662 21202
imp 21203 89
+ 14977 112
= 21205 398
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 14816 21210
imp 21211 89
= 7 14203
imp 21213 89
all 21214
imp 21215 89
+ 14977 5
= 21217 398
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 21216 21222
imp 21223 89
imp 21224 1788
imp 21212 21225
+ 14989 17
= 21227 312
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 14238 21232
imp 21233 89
= 7 14234
imp 21235 89
all 21236
imp 21237 89
+ 14989 5
= 21239 312
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
imp 21238 21244
imp 21245 89
imp 21246 104
imp 21234 21247
all 21248
= 617 403
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
imp 615 21254
imp 21255 89
= 629 403
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
imp 628 21261
imp 21262 89
imp 21263 104
imp 21256 21264
all 21265
all 21266
spec 641 127 2448
spec 21267 244 21268
spec 21249 5 21269
spec 21226 1 21270
+ 14208 5
= 398 21272
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
imp 21216 21277
imp 21278 89
imp 21279 21224
+ 15011 5
= 21281 312
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 1075 21286
imp 21287 89
imp 1084 21288
all 21289
= 403 251
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
imp 249 21295
imp 21296 89
= 644 403
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
imp 249 21302
imp 21303 89
imp 21297 21304
all 21305
all 21306
spec 655 127 2448
spec 21307 112 21308
spec 21290 17 21309
spec 21280 5 21310
mp 671 21311 2448
mp 21204 21271 21312
spec 21280 1 21310
mp 683 21314 2448
mp 20786 21313 21315
intro 21316
intro 21317
gen 21318
gen 21319
gen 21320
gen 21321
gen 21322
mp 690 21196 21323
intro 21324
mp 257 2448 20836
intro 21326
dne 21327
mp 249 2448 21328
spec 21199 1 2448
= 20848 1
subst 21331 251 127 14760 20855
mp 645 21330 21332
intro 21333
mp 21201 2448 21334
intro 21335
gen 21336
mp 254 14753 21337
intro 21338
dne 21339
mp 648 21329 21340
intro 21341
intro 21342
gen 21343
gen 21344
gen 21345
gen 21346
mp 656 21325 21347
intro 21348
imp 602 89
all 21350
= 598 20988
= 8658 7333
imp 21353 6591
spec 8664 17 8665
spec 21354 424 21355
+ 18484 127
= 21357 1
= 398 1
+ 18026 112
+ 18484 112
= 21360 21361
= 333 531
imp 21363 89
all 21364
imp 21365 89
= 563 748
imp 21367 89
all 21368
imp 21369 89
+ 532 112
= 21371 398
+ 18026 127
= 21373 398
imp 21374 204
imp 21372 21375
imp 21370 21376
= 1557 2027
imp 21378 89
all 21379
imp 21380 89
+ 1449 127
= 21382 312
* 748 1
+ 21384 259
= 21385 312
imp 21386 204
imp 21383 21387
imp 21381 21388
all 21389
= 2317 2029
imp 21391 89
all 21392
imp 21393 89
+ 3104 259
= 21395 403
* 2027 1
+ 21397 17
= 21398 403
imp 21399 204
imp 21396 21400
imp 21394 21401
all 21402
all 21403
= 563 2775
imp 21405 89
all 21406
imp 21407 89
+ 2030 112
= 21409 511
* 2029 1
+ 21411 17
= 21412 511
imp 21413 204
imp 21410 21414
imp 21408 21415
all 21416
all 21417
all 21418
all 8593
spec 610 259 2448
spec 21420 127 21421
spec 21419 17 21422
spec 21404 112 21423
spec 21390 1 21424
spec 21377 5 21425
mp 21366 21426 2448
mp 602 21427 2448
mp 599 21428 2448
mp 108 9659 21429
= 1557 748
imp 21431 89
all 21432
imp 21433 89
= 21357 398
= 21360 398
imp 21436 454
imp 21435 21437
imp 21434 21438
= 2317 2027
imp 21440 89
all 21441
imp 21442 89
+ 1449 259
= 21444 312
+ 21384 127
= 21446 312
imp 21447 204
imp 21445 21448
imp 21443 21449
all 21450
= 2028 2029
imp 21452 89
all 21453
imp 21454 89
+ 3104 398
= 21456 403
imp 21457 21400
imp 21455 21458
all 21459
all 21460
spec 21419 112 21422
spec 21461 17 21462
spec 21451 5 21463
spec 21439 1 21464
mp 597 21465 2448
mp 599 21466 2448
mp 602 21467 2448
mp 204 21430 21468
subst 1748 5 1 21469 2999
subst 3480 1 5 21470 3668
refl 20988
law 21472
subst 21362 5 1 21471 21473
= 1 21371
refl 601
law 21476
subst 21475 601 259 2448 21477
subst 21359 601 20988 21474 21478
subst 21358 259 20988 21479 2448
mp 21352 21356 21480
mp 6571 2448 21481
intro 21482
gen 21483
mp 21351 2448 21484
intro 21485
dne 21486
mp 37 2448 21487
intro 21488
gen 21489
mp 620 2448 21490
intro 21491
dne 21492
intro 21493
mp 633 2448 2448
intro 21495
intro 21496
mp 635 2448 21497
intro 21498
dne 21499
mp 633 21494 21500
intro 21501
mp 635 2448 21063
intro 21503
dne 21504
mp 628 21502 21505
intro 21506
mp 636 21507 2448
intro 21508
mp 621 2448 2448
intro 21510
intro 21511
mp 623 2448 21512
intro 21513
dne 21514
mp 621 21509 21515
intro 21516
intro 8935
intro 21518
mp 623 2448 21519
intro 21520
dne 21521
mp 615 21517 21522
intro 21523
mp 624 21524 2448
intro 21525
intro 21526
gen 21527
gen 21528
gen 21529
gen 21530
mp 642 21349 21531
intro 21532
s 21357
+ 21534 1
= 21535 21357
imp 21536 89
all 21537
imp 21538 89
spec 181 598 2448
+ 21371 1
= 21541 21357
imp 21542 89
all 21543
imp 21544 89
= 21535 21371
imp 21546 89
all 21547
imp 21548 89
+ 20664 259
s 21550
+ 21551 1
+ 20194 127
= 21552 21553
imp 21554 89
all 21555
imp 21556 89
+ 21553 1
= 21558 5
imp 21559 89
all 21560
imp 21561 89
= 21552 5
imp 21563 89
all 21564
imp 21565 89
imp 21562 21566
imp 21557 21567
* 2027 127
+ 21569 398
s 21570
+ 21571 1
= 21572 17
imp 21573 89
all 21574
imp 21575 89
= 21572 5
imp 21577 89
all 21578
imp 21579 89
imp 108 21580
imp 21576 21581
all 21582
s 598
spec 125 21584 2448
spec 21583 601 21585
spec 21568 598 21586
+ 18484 531
+ 21588 1
= 21589 21371
imp 21590 89
all 21591
imp 21592 89
= 21535 21588
imp 21594 89
all 21595
imp 21596 89
+ 20664 748
= 21552 21598
imp 21599 89
all 21600
imp 21601 89
+ 21598 1
= 21603 5
imp 21604 89
all 21605
imp 21606 89
imp 21607 21566
imp 21602 21608
spec 21583 21024 21585
spec 21609 601 21610
+ 18484 423
+ 21612 1
= 21613 21588
imp 21614 89
all 21615
imp 21616 89
= 21535 21612
imp 21618 89
all 21619
imp 21620 89
+ 20664 531
= 21552 21622
imp 21623 89
all 21624
imp 21625 89
+ 21622 1
= 21627 5
imp 21628 89
all 21629
imp 21630 89
imp 21631 21566
imp 21626 21632
+ 424 332
spec 21583 21634 21585
spec 21633 21024 21635
= 21584 21634
= 21534 1
imp 21638 21566
spec 110 21584 2448
spec 21639 21634 21640
= 1 21612
addS 424 112
law 21643
refl 21634
law 21645
subst 21642 21634 21584 21644 21646
mp 21637 21641 21647
mp 21621 21636 21648
+ 18484 1
= 21650 18484
imp 21651 89
all 21652
imp 21653 89
+ 20664 1
= 21655 20664
imp 21656 89
all 21657
imp 21658 89
+ 20664 5
= 21627 21660
imp 21661 89
all 21662
imp 21663 89
imp 3771 21664
imp 21659 21665
+ 21569 1
= 21667 21569
imp 21668 89
all 21669
imp 21670 89
+ 21569 17
+ 21672 1
+ 21569 5
= 21673 21674
imp 21675 89
all 21676
imp 21677 89
imp 108 21678
imp 21671 21679
all 21680
+ 13224 1
= 21682 112
imp 21683 89
all 21684
imp 21685 89
+ 13224 17
+ 21687 1
= 21688 135
imp 21689 89
all 21690
imp 21691 89
imp 108 21692
imp 21686 21693
all 21694
all 21695
spec 144 424 2448
spec 21696 424 21697
spec 21681 332 21698
spec 21666 423 21699
spec 92 424 2448
mp 21654 21700 21701
mp 597 21702 2448
mp 21617 21649 21703
mp 21597 21611 21704
+ 532 1
= 21706 21371
imp 21707 89
all 21708
imp 21709 89
= 21589 532
imp 21711 89
all 21712
imp 21713 89
= 21603 20194
imp 21715 89
all 21716
imp 21717 89
= 20195 5
imp 21719 89
all 21720
imp 21721 89
imp 21722 21607
imp 21718 21723
+ 21569 2027
+ 21725 1
= 21726 17
imp 21727 89
all 21728
imp 21729 89
= 21726 5
imp 21731 89
all 21732
imp 21733 89
imp 108 21734
imp 21730 21735
all 21736
spec 125 21024 2448
spec 21737 600 21738
spec 21724 601 21739
* 531 168
+ 21741 1
= 21742 532
imp 21743 89
all 21744
imp 21745 89
= 21589 21741
imp 21747 89
all 21748
imp 21749 89
* 748 332
= 21603 21751
imp 21752 89
all 21753
imp 21754 89
+ 21751 1
= 21756 5
imp 21757 89
all 21758
imp 21759 89
imp 21760 21607
imp 21755 21761
spec 21737 21020 21738
spec 21762 600 21763
= 21024 21020
= 21588 1
imp 21766 21607
spec 110 21024 2448
spec 21767 21020 21768
= 1 21741
mulS 423 5
law 21771
refl 21020
law 21773
subst 21770 21020 21024 21772 21774
mp 21765 21769 21775
mp 21750 21764 21776
= 21756 1449
imp 21778 89
all 21779
imp 21780 89
imp 7438 21781
imp 20663 21782
= 2028 2027
imp 21784 89
all 21785
imp 21786 89
= 20204 3104
imp 21788 89
all 21789
imp 21790 89
imp 108 21791
imp 21787 21792
all 21793
= 2163 112
imp 21795 89
all 21796
imp 21797 89
* 2029 17
+ 21799 1
= 21800 148
imp 21801 89
all 21802
imp 21803 89
imp 108 21804
imp 21798 21805
all 21806
all 21807
spec 157 423 2448
spec 21808 423 21809
spec 21794 6 21810
spec 21783 1 21811
mp 20659 21812 20697
mp 186 21813 2448
mp 21746 21777 21814
mp 21714 21740 21815
= 601 601
spec 21708 17 2448
mp 21817 21818 21477
intro 21819
mp 21710 21816 21820
mp 21593 21705 21821
mp 21549 21587 21822
= 601 598
= 21371 1
imp 21825 21562
spec 110 601 2448
spec 21826 598 21827
= 1 21357
refl 598
law 21830
subst 21829 598 259 2448 21831
subst 21825 259 598 21832 2448
mp 21824 21828 21833
mp 21545 21823 21834
mp 21539 21540 21835
intro 21836
mp 186 21837 7831
intro 21838
dne 21839
intro 21840
intro 21841
intro 21842
gen 21843
gen 21844
gen 21845
gen 21846
gen 21847
gen 21848
mp 611 21533 21849
intro 21850
imp 3865 1253
imp 1500 21852
spec 11994 112 11995
spec 21853 51 21854
mp 495 21855 2448
mp 503 21856 2448
mp 11988 11989 21857
intro 21858
dne 21859
intro 21860
mp 504 2448 21861
= 113 0
imp 21863 89
all 21864
imp 21865 89
spec 7544 0 7545
mp 499 21867 2448
imp 2535 1117
spec 110 17 2448
spec 21869 0 21870
mp 505 21871 2448
mp 21866 21868 21872
mp 1302 12016 21873
intro 21874
dne 21875
intro 21876
mp 506 2448 21877
spec 574 1 2448
mp 459 9420 2448
intro 21880
mp 462 9436 21881
intro 21882
mp 465 21879 21883
intro 21884
intro 21885
intro 21886
mp 578 21878 21887
intro 21888
mp 581 21862 21889
intro 21890
intro 21891
intro 21892
intro 21893
intro 21894
intro 21895
gen 21896
gen 21897
gen 21898
gen 21899
mp 593 21851 21900
intro 21901
mp 186 2448 7831
intro 21903
dne 21904
intro 21905
gen 21906
gen 21907
mp 491 21902 21908
intro 21909
gen 8844
mp 487 21910 21911
intro 21912
mp 473 2448 2448
intro 21914
intro 21915
mp 475 2448 21916
intro 21917
dne 21918
mp 470 2448 2448
intro 21920
intro 21921
mp 472 21919 21922
intro 21923
dne 21924
mp 386 21925 2448
mp 390 21926 2448
intro 21927
intro 21928
intro 21929
gen 21930
gen 21931
gen 21932
mp 482 21913 21933
intro 21934
imp 709 283
imp 21936 89
imp 21937 89
imp 239 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
= 7 12731
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
imp 311 21951
imp 21952 89
imp 21953 89
imp 21946 21954
imp 21955 89
spec 369 51 2448
spec 294 5 2448
mp 21946 2448 21958
= 1 12731
refl 225
law 21961
subst 21960 225 5 16778 21962
subst 186 5 225 21963 2448
mp 21950 14072 21964
intro 21965
mp 21953 21959 21966
intro 21967
mp 21956 21957 21968
intro 21969
intro 21970
intro 21971
mp 373 11984 21972
intro 21973
mp 376 11983 21974
intro 21975
intro 21976
gen 21977
gen 21978
mp 382 21935 21979
intro 21980
= 51 232
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
imp 230 21986
imp 21987 89
= 51 251
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 249 21993
imp 21994 89
s 455
+ 21996 1
= 21997 265
imp 21998 89
all 21999
imp 22000 89
+ 270 455
= 51 22002
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
imp 22001 22007
imp 22008 89
imp 21995 22009
imp 243 22010
all 22011
all 22012
imp 21988 89
imp 22013 22014
imp 22015 89
imp 22016 89
imp 21988 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
spec 292 51 2448
s 17458
= 224 22024
imp 22025 89
all 22026
imp 22027 89
* 1 22024
+ 22029 51
= 51 22030
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
imp 22028 22035
imp 22036 89
* 168 51
s 22038
= 7 22039
imp 22040 89
all 22041
imp 22042 89
* 1 22039
+ 22044 5
= 51 22045
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22043 22050
imp 22051 89
+ 20052 1
* 263 51
s 22054
= 22053 22055
imp 22056 89
all 22057
imp 22058 89
* 1 22055
+ 22060 358
= 51 22061
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 22059 22066
imp 22067 89
imp 22052 22068
imp 243 22069
all 22070
all 22071
imp 22037 89
imp 22072 22073
imp 22074 89
imp 22075 89
imp 22037 22076
imp 22077 89
spec 22020 51 2448
+ 223 0
= 22080 22024
spec 22026 0 2448
= 22080 1
+ 51 51
= 1 22024
= 22024 1
= 1 22084
= 22084 1
+ 51 0
s 22089
= 22090 193
add0 51
law 22092
refl 22090
law 22094
subst 22091 22089 51 22093 22095
addS 51 0
law 22097
subst 22088 22090 223 22096 22098
refl 22084
law 22100
subst 22087 22084 223 22099 22101
= 22024 193
refl 22024
law 22104
subst 22103 17458 51 17473 22105
subst 22086 223 22084 22102 22106
subst 22085 22024 22084 22107 22105
+ 22084 0
add0 22084
law 22110
= 22080 3009
refl 22080
law 22113
subst 22112 223 22084 22102 22114
subst 22083 22109 22084 22111 22115
subst 22083 22084 22024 22108 22116
mp 22081 22082 22117
intro 22118
mp 22028 2448 22119
* 0 22024
+ 22121 51
= 51 22122
spec 22032 0 2448
= 1 22122
= 22122 1
+ 0 51
spec 3 51 2448
= 22122 2435
= 22121 1
* 0 22084
spec 49 22084 2448
= 22121 48
refl 22121
law 22134
subst 22133 22024 22084 22107 22135
subst 22130 22131 0 22132 22136
refl 22122
law 22138
subst 22129 22121 0 22137 22139
subst 22126 22127 51 22128 22140
subst 22125 22122 51 22141 22139
mp 22123 22124 22142
intro 22143
mp 22034 22120 22144
intro 22145
mp 22037 2448 22146
mp 22072 2448 14160
mp 22037 22148 22146
intro 22149
mp 22075 22147 22150
intro 22151
mp 22078 22079 22152
intro 22153
mp 22022 22023 22154
intro 22155
gen 22156
mp 295 21981 22157
intro 22158
imp 3480 89
spec 209 5 17172
mp 204 22161 7625
spec 19621 1 19622
subst 3480 1 5 2448 3668
mp 104 22163 22164
mp 108 2448 22165
intro 22166
mp 22160 22162 22167
intro 22168
gen 22169
gen 22170
mp 222 22159 22171
intro 22172
spec 7447 1 7448
spec 16958 5 22174
spec 13048 1 13049
mp 108 22176 2448
mp 187 22177 2448
mp 186 22175 22178
mp 204 22179 2448
mp 7429 7430 22180
intro 22181
dne 22182
intro 22183
intro 22184
gen 22185
gen 22186
mp 215 22173 22187
intro 22188
spec 838 1 2448
+ 423 5
= 22191 1
= 1 133
refl 135
law 22194
subst 22193 135 17 2448 22195
subst 1729 17 135 22196 5939
= 22191 128
+ 51 7333
+ 112 193
+ 127 6
= 1 22201
= 22201 1
+ 127 4009
= 22204 1
+ 51 7970
= 22206 307
spec 15784 1 15785
refl 11188
law 22209
subst 22207 113 7333 22208 22210
+ 127 307
+ 51 128
= 22212 22213
spec 15796 51 15797
spec 22214 1 22215
subst 22205 11188 22199 22211 22216
= 22201 128
refl 22200
law 22219
subst 22218 193 307 3023 22220
subst 22203 11187 22199 22217 22221
subst 22202 22200 22199 22222 22220
+ 11136 1
+ 11185 5
= 22225 1
+ 11185 1
= 22227 22213
spec 17339 112 17340
spec 22228 1 22229
subst 22226 11188 22199 22211 22230
= 22191 13
refl 333
law 22233
subst 22232 332 11136 16366 22234
subst 22192 22224 22199 22231 22235
subst 22192 22199 22200 22223 22236
subst 22198 193 5 8884 22237
subst 22192 135 17 22197 22238
mp 1579 22190 22239
intro 22240
mp 840 2448 22241
intro 22242
gen 22243
mp 196 11898 22244
intro 22245
dne 22246
mp 1582 2448 22247
intro 22248
= 112 113
subst 22250 0 1 6156 10929
subst 2535 25 5 2448 22251
mp 37 2448 22252
intro 22253
dne 22254
mp 1582 2448 22255
intro 22256
mp 192 22249 22257
intro 22258
dne 22259
mp 1582 2448 22260
intro 22261
gen 22262
mp 107 2448 22263
intro 22264
dne 22265
intro 22266
intro 22267
gen 22268
gen 22269
mp 211 22189 22270
intro 22271
= 8 168
imp 22273 89
all 22274
imp 22275 89
imp 488 22276
all 22277
imp 206 22278
all 22279
imp 97 89
imp 22281 1306
all 22282
ind 206
mp 97 2448 5941
intro 22285
dne 22286
intro 22287
gen 22288
mp 22283 22284 22289
= 25 332
imp 22291 89
all 22292
imp 22293 89
spec 174 17 7554
spec 6089 1 2448
imp 1117 8526
spec 175 17 2448
spec 22297 1 22298
mp 121 22299 2448
subst 1586 193 5 8884 22300
mp 1582 2448 22301
intro 22302
mp 912 22296 22303
mp 454 22295 22304
subst 12179 193 5 8884 22305
mp 22294 2448 22306
intro 22307
gen 22308
mp 196 11898 22309
intro 22310
dne 22311
mp 22276 2448 22312
intro 22313
spec 97 6 2448
subst 1263 0 1 6156 22315
mp 22276 2448 22316
intro 22317
mp 192 22314 22318
intro 22319
dne 22320
intro 22321
gen 22322
intro 22323
gen 22324
mp 22280 22290 22325
mp 207 22272 22326
intro 22327
imp 1658 89
= 6 193
imp 22330 89
all 22331
imp 22332 89
imp 22329 22333
imp 198 22334
all 22335
imp 300 89
= 0 193
imp 22338 89
all 22339
imp 22340 89
imp 22337 22341
ind 198
mp 300 2448 5917
intro 22344
dne 22345
intro 22346
mp 22342 22343 22347
= 193 193
spec 22331 1 2448
refl 193
law 22351
mp 22349 22350 22352
intro 22353
intro 22354
intro 22355
gen 22356
mp 22336 22348 22357
mp 199 22328 22358
intro 22359
mp 186 22175 2448
spec 110 1 2448
spec 109 5 22362
subst 1748 5 1 2448 2999
mp 3480 22363 22364
mp 204 22361 22365
mp 7429 7430 22366
intro 22367
intro 22368
gen 22369
gen 22370
mp 190 22360 22371
intro 22372
nz 1
law 22374
+ 5 193
= 22376 3011
+ 1 6
= 22378 3009
imp 22379 1254
+ 1 168
= 22381 13
= 168 5
imp 22382 22383
all 22384
spec 46 193 2448
spec 22385 0 22386
spec 22380 5 22387
+ 17 6
= 22389 1
= 1 8040
refl 3011
law 22392
subst 22391 3011 5 8044 22393
subst 17875 5 3011 22394 2448
+ 17 4009
= 22396 1
+ 17 307
= 22398 17884
spec 15638 51 15639
spec 22399 1 22400
subst 22397 16820 17872 17882 22401
= 22389 25
refl 22376
law 22404
subst 22403 193 307 3023 22405
subst 22390 16819 17872 22402 22406
subst 22390 17872 7 17894 22407
subst 22390 7 3011 22395 22408
mp 22377 22388 22409
mp 1658 22375 22410
mp 89 2448 22411
intro 22412
gen 22413
mp 179 2448 22414
intro 22415
dne 22416
intro 22417
gen 22418
mp 182 22373 22419
intro 22420
spec 8549 1 2448
= 8134 193
subst 7332 25 5 2448 7338
subst 1748 5 25 22424 2999
= 8134 1
+ 51 42
s 25
= 1 8135
= 8135 1
+ 42 51
+ 7271 51
= 22432 1
+ 1 8003
spec 16821 17 16823
+ 1 4011
+ 5 11162
= 22437 8
refl 22436
law 22439
subst 22438 4011 8003 11161 22440
= 7272 15636
spec 22 17 15344
spec 22442 51 22443
subst 22433 22436 22434 22441 22444
subst 22433 22434 22427 22435 22445
s 42
= 1 22432
+ 42 0
s 22449
+ 7271 0
s 22451
= 22452 193
add0 42
law 22454
refl 22450
law 22456
subst 22453 22449 42 22455 22457
addS 42 0
law 22459
subst 22433 22450 22447 22458 22460
refl 22431
law 22462
subst 22448 22431 22447 22461 22463
= 8135 193
refl 22428
law 22466
subst 22465 25 42 7336 22467
subst 22430 22447 22431 22464 22468
subst 22430 22431 22427 22446 22469
subst 22429 22428 22427 22470 22467
+ 11136 5
= 22472 1
+ 51 135
= 22474 307
refl 17884
law 22476
subst 22475 25 42 7336 22477
= 22224 11188
spec 17339 17 17340
spec 22479 1 22480
subst 22473 17884 22427 22478 22481
= 8134 13
refl 169
law 22484
subst 22483 168 8003 11176 22485
subst 22426 17883 22427 22482 22486
subst 22426 22427 22428 22471 22487
subst 22423 25 5 22425 22488
mp 170 22422 22489
intro 22490
mp 8551 2448 22491
intro 22492
gen 22493
mp 107 2448 22494
intro 22495
dne 22496
intro 22497
gen 22498
gen 22499
mp 176 22421 22500
intro 22501
spec 130 1 2448
+ 113 5
= 22504 18
= 11208 113
= 7970 112
imp 22506 22507
= 13620 8
= 13619 5
imp 22509 22510
all 22511
spec 40 113 2448
spec 22512 17 22513
spec 22508 5 22514
+ 7970 17
= 22516 1
+ 1 7271
+ 133 5
= 1 22519
= 22519 1
+ 7294 5
= 22522 1
+ 5 7333
spec 32 112 15654
+ 17 7970
= 22526 25
refl 15636
law 22528
subst 22527 113 7333 22208 22529
+ 17 128
= 7295 22531
spec 15302 112 15303
spec 22532 1 22533
subst 22523 15636 22524 22530 22534
subst 22523 22524 22518 22525 22535
= 22519 13
spec 15784 5 15785
refl 159
law 22539
subst 22537 135 7271 22538 22540
subst 22521 7272 22518 22536 22541
subst 22520 159 22518 22542 22540
+ 7333 5
+ 5 127
+ 22545 17
= 22546 1
+ 1 135
+ 5 133
= 22549 8
refl 22548
law 22551
subst 22550 135 7271 22538 22552
+ 22545 1
= 22554 11191
spec 22 112 15344
spec 22555 5 22556
subst 22547 22548 22518 22553 22557
= 22516 42
refl 22504
law 22560
subst 22559 113 7333 22208 22561
subst 22517 22544 22518 22558 22562
subst 22517 22518 159 22543 22563
subst 22517 159 18 2448 22564
mp 22505 22515 22565
mp 114 22503 22566
intro 22567
mp 132 2448 22568
intro 22569
gen 22570
mp 162 2448 22571
intro 22572
dne 22573
intro 22574
gen 22575
gen 22576
gen 22577
mp 167 22502 22578
intro 22579
= 2358 146
imp 22581 89
all 22582
imp 22583 89
= 2224 1403
imp 22585 89
all 22586
imp 22587 89
+ 358 8028
+ 1403 22589
= 22590 146
spec 22586 22589 2448
+ 3670 64
+ 2223 22593
= 22594 798
= 1 15193
refl 1037
law 22597
subst 22596 1037 127 2448 22598
subst 8264 127 1037 22599 8672
* 15193 5
+ 3670 22601
+ 2223 22602
* 15193 1
= 22603 22604
= 1 7970
refl 113
law 22607
subst 22606 113 17 2448 22608
subst 1729 17 113 22609 5939
= 22603 1
+ 358 1219
+ 3848 22612
+ 64 22613
* 1037 113
* 15193 7970
= 1 22616
= 22616 1
+ 5 259
* 22619 7333
+ 17 398
* 22621 22545
= 22622 1
+ 64 358
+ 3848 1219
+ 22624 22625
+ 1307 3670
+ 691 3029
+ 22627 22628
= 22629 1
+ 358 22625
+ 64 22631
+ 3670 22628
+ 1307 22633
= 22634 7902
+ 3670 9973
+ 691 9532
= 22636 22637
spec 18304 3848 18305
spec 22638 1219 22639
refl 22632
law 22641
subst 22635 22631 22613 22640 22642
+ 22627 1
+ 1307 9532
= 22644 22645
spec 16151 358 16152
spec 22646 22625 22647
subst 22630 22632 22614 22643 22648
* 5 7333
* 259 7333
+ 22650 22651
* 17 22545
* 398 22545
+ 22653 22654
= 22655 1
+ 22624 22651
+ 22627 22654
= 22658 22644
= 22654 1
+ 3847 1403
+ 3882 2223
= 22662 1
+ 3848 1403
+ 691 2223
= 22665 9973
spec 15867 112 15868
refl 22664
law 22668
subst 22666 1403 1219 22667 22669
+ 1 2223
= 22662 22671
refl 22661
law 22673
subst 22672 3847 3848 15869 22674
subst 22663 22664 22625 22670 22675
* 398 8
+ 3882 15866
= 22677 22678
* 312 8
+ 3369 18448
= 22680 22681
all 22682
spec 74 259 2448
spec 22683 1 22684
spec 22679 112 22685
subst 22660 22661 22625 22676 22686
refl 22657
law 22688
subst 22659 22651 22625 22687 22689
+ 1 22654
= 22655 22691
= 22653 1
+ 59 358
+ 69 3670
= 22695 18142
refl 22694
law 22697
subst 22696 59 64 17380 22698
spec 15409 1 15410
spec 72 112 22700
subst 22693 22694 22624 22699 22701
refl 22652
law 22703
subst 22692 22650 22624 22702 22704
subst 22656 22657 22626 22690 22705
* 22621 1
+ 70 15866
= 22707 22708
* 135 1
+ 882 59
= 22710 22711
all 22712
spec 80 5 2448
spec 22713 259 22714
spec 22709 7333 22715
subst 22623 22652 22626 22706 22716
subst 22623 22626 22614 22649 22717
* 22619 113
* 22621 7970
= 22720 22707
refl 22719
law 22722
subst 22721 113 7333 22208 22723
* 1 7970
= 22616 22725
spec 15500 5 15501
refl 22615
law 22728
subst 22726 1037 22619 22727 22729
subst 22618 22719 22620 22724 22730
subst 22618 22620 22614 22718 22731
subst 22617 22615 22614 22732 22729
+ 3848 358
+ 64 22734
+ 1219 22735
+ 691 3670
+ 1307 22737
+ 3029 22738
= 22739 1
+ 1219 22734
+ 64 22741
+ 3029 22737
+ 1307 22743
= 22744 7902
= 22743 1
+ 1219 358
+ 3848 22747
+ 3029 3670
+ 691 22749
= 22750 9973
+ 1 3029
= 3798 22752
spec 15 1219 2448
spec 22753 358 22754
refl 22748
law 22756
subst 22751 22747 22612 22755 22757
+ 3029 9973
+ 691 3798
= 22759 22760
+ 3048 8
+ 5 3826
= 22762 22763
all 22764
spec 34 1219 2448
spec 22765 3848 22766
spec 22761 358 22767
subst 22746 22748 22613 22758 22768
refl 22742
law 22770
subst 22745 22741 22613 22769 22771
+ 3029 7902
+ 1307 3798
= 22773 22774
spec 22765 64 22766
spec 22775 22734 22776
subst 22740 22742 22614 22772 22777
* 1037 1
+ 358 22779
+ 1219 22780
+ 3029 22602
= 22782 3798
= 22602 1
+ 64 3848
+ 358 22785
+ 1307 691
+ 3670 22787
= 22788 1
+ 358 3848
+ 64 22790
+ 3670 691
+ 1307 22792
= 22793 7902
spec 18143 3848 18144
refl 22791
law 22796
subst 22794 22790 22734 22795 22797
+ 3670 7902
= 22799 22645
spec 18304 64 18305
spec 22800 3848 22801
subst 22789 22791 22735 22798 22802
= 22602 9532
= 22601 1
* 22619 1
* 22621 5
= 22807 1
+ 59 3847
+ 69 3882
= 22810 1
+ 64 3847
+ 1307 3882
= 22813 7902
refl 22812
law 22815
subst 22814 3847 3848 15869 22816
= 22810 15873
refl 22809
law 22819
subst 22818 59 64 17380 22820
subst 22811 22812 22785 22817 22821
spec 22709 1 22715
subst 22808 22809 22785 22822 22823
= 22601 64
refl 22779
law 22826
subst 22825 1037 22619 22727 22827
subst 22805 22806 22785 22824 22828
refl 22780
law 22830
subst 22804 22779 22785 22829 22831
subst 22784 22786 22735 22803 22832
refl 22781
law 22834
subst 22783 22780 22735 22833 22835
+ 1 22602
= 22603 22837
+ 1403 22780
refl 22839
law 22840
subst 22838 1403 1219 22667 22841
subst 22611 22781 22736 22836 22842
subst 22611 22736 22614 22778 22843
subst 22611 22614 22615 22733 22844
subst 22605 113 17 22610 22845
subst 22595 1037 127 22600 22846
mp 22591 22592 22847
intro 22848
mp 22588 2448 22849
intro 22850
gen 22851
mp 116 2448 22852
intro 22853
dne 22854
mp 22584 2448 22855
intro 22856
gen 22857
mp 131 2448 22858
intro 22859
dne 22860
intro 22861
intro 22862
gen 22863
gen 22864
gen 22865
gen 22866
mp 158 22580 22867
intro 22868
= 7353 133
imp 22870 89
all 22871
imp 22872 89
+ 1406 1
= 22874 7352
imp 22875 89
all 22876
imp 22877 89
+ 7352 8
= 22879 133
spec 22876 8 2448
+ 1406 18
= 22882 7333
+ 15193 1
= 22882 22884
= 22882 1
+ 5 7311
+ 1 22887
+ 1037 113
+ 15193 7970
= 1 22890
= 22890 1
+ 22619 7333
+ 22621 22545
= 22894 1
+ 1 7311
+ 5 22896
spec 32 7311 15654
+ 259 7333
+ 5 22899
+ 398 22545
+ 17 22901
= 22902 25
= 22901 1
+ 1 7352
+ 5 1406
= 22906 8
spec 15500 112 15501
refl 22905
law 22909
subst 22907 7352 7311 22908 22910
+ 312 8
+ 5 2485
= 22912 22913
all 22914
spec 34 259 2448
spec 22915 1 22916
spec 11153 112 22917
subst 22904 22905 22896 22911 22918
refl 22900
law 22920
subst 22903 22899 22896 22919 22921
+ 22621 1
+ 17 2185
= 22923 22924
spec 15302 259 15303
spec 22925 7333 22926
subst 22895 22900 22897 22922 22927
subst 22895 22897 22888 22898 22928
+ 22619 113
+ 22621 7970
= 22931 22923
refl 22930
law 22933
subst 22932 113 7333 22208 22934
+ 1 7970
= 22890 22936
refl 22889
law 22938
subst 22937 1037 22619 22727 22939
subst 22892 22930 22893 22935 22940
subst 22892 22893 22888 22929 22941
subst 22891 22889 22888 22942 22939
+ 7311 13
+ 127 398
+ 22945 7310
= 22946 1
+ 1 22619
+ 112 22948
+ 5 22621
+ 127 22950
= 22951 1
+ 112 22619
+ 1 22953
+ 127 22621
+ 5 22955
= 22956 8
+ 127 25
= 22958 22531
spec 15796 5 15797
spec 22959 259 22960
refl 22954
law 22962
subst 22957 22953 22887 22961 22963
spec 11192 22619 15804
subst 22952 22954 22888 22964 22965
+ 259 13
+ 112 22967
+ 398 7310
+ 127 22969
= 22970 128
= 22969 1
+ 1 1037
+ 5 15193
= 22974 8
refl 22973
law 22976
subst 22975 1037 22619 22727 22977
spec 11153 5 22917
subst 22972 22973 22948 22978 22979
refl 22968
law 22981
subst 22971 22967 22948 22980 22982
+ 22945 1
+ 127 2185
= 22984 22985
+ 1037 1
= 22987 15793
all 22988
spec 23 112 2448
spec 22989 259 22990
spec 22986 13 22991
subst 22947 22968 22949 22983 22992
subst 22947 22949 22888 22966 22993
+ 7311 8
+ 22945 18
= 22996 22984
refl 22995
law 22998
subst 22997 8 13 15596 22999
+ 1 18
= 22882 23001
refl 22879
law 23003
subst 23002 7352 7311 22908 23004
subst 22886 22995 22944 23000 23005
subst 22886 22944 22888 22994 23006
subst 22886 22888 22889 22943 23007
subst 22885 113 17 22610 23008
subst 22883 1037 127 22600 23009
mp 22880 22881 23010
intro 23011
mp 22878 2448 23012
intro 23013
gen 23014
mp 116 2448 23015
intro 23016
dne 23017
mp 22873 2448 23018
intro 23019
gen 23020
mp 131 2448 23021
intro 23022
dne 23023
intro 23024
intro 23025
gen 23026
gen 23027
gen 23028
gen 23029
mp 145 22869 23030
intro 23031
= 11190 17
spec 8540 8 2448
+ 259 18
= 23035 1
= 23035 13
= 1 13619
subst 23038 7970 112 2448 13748
subst 8208 112 7970 23039 3924
+ 1 22545
+ 13619 5
= 1 23042
= 23042 1
+ 13910 5
= 23045 1
+ 5 8658
spec 32 127 15654
+ 17 1037
= 23049 25
spec 11142 1 11143
refl 11191
law 23052
subst 23050 128 8658 23051 23053
+ 13910 1
+ 17 1501
= 23055 23056
spec 15302 127 15303
spec 23057 1 23058
subst 23046 11191 23047 23054 23059
subst 23046 23047 23041 23048 23060
= 23042 13
spec 11142 5 11143
refl 11208
law 23064
subst 23062 7970 22545 23063 23065
subst 23044 22554 23041 23061 23066
subst 23043 11208 23041 23067 23065
+ 127 13
+ 259 7310
= 23070 1
+ 5 13619
= 23072 8
refl 22936
law 23074
subst 23073 7970 22545 23063 23075
spec 11154 1 11155
spec 15795 5 23077
subst 23071 22936 23041 23076 23078
= 23035 1501
refl 11190
law 23081
subst 23080 8 13 15596 23082
subst 23036 23069 23041 23079 23083
subst 23036 23041 11208 23068 23084
subst 23037 7970 112 23040 23085
subst 23036 113 17 22610 23086
mp 23033 23034 23087
intro 23088
mp 8542 2448 23089
intro 23090
gen 23091
mp 116 2448 23092
intro 23093
dne 23094
mp 3998 2448 23095
intro 23096
gen 23097
mp 116 2448 23098
intro 23099
dne 23100
intro 23101
intro 23102
gen 23103
gen 23104
gen 23105
mp 126 23032 23106
intro 23107
spec 106 0 2448
= 8040 1
subst 23110 5 1 2448 8044
mp 7660 23109 23111
intro 23112
intro 23113
gen 23114
gen 23115
mp 111 23108 23116
intro 23117
= 2435 193
spec 100 51 2448
= 1 6
subst 23121 193 307 3023 22352
subst 3008 307 193 23122 3004
mp 23119 23120 23123
intro 23124
gen 23125
mp 103 23118 23126
intro 23127
spec 95 1 2448
mp 3 23129 8360
intro 23130
gen 23131
mp 98 23128 23132
intro 23133
= 3009 1
spec 90 0 2448
mp 23135 23136 3015
intro 23137
gen 23138
mp 93 23134 23139
intro 23140
* 69 193
* 5 193
* 17 23143
= 23142 23144
imp 84 23145
all 23146
* 59 0
* 1 0
* 5 23149
= 23148 23150
ind 84
* 69 0
= 23153 1
= 6418 70
= 1 6489
mul0 1
law 23157
refl 23149
law 23159
subst 23156 23149 0 23158 23160
refl 6489
law 23162
subst 23155 0 23149 23161 23163
= 1 6418
subst 23165 6489 0 6504 23163
subst 5836 6489 23150 23164 23166
mul0 59
law 23168
subst 23154 0 23150 23167 23169
mp 23151 23152 23170
* 934 6
= 23172 1
+ 82 69
* 934 5
+ 23175 934
= 23176 1
+ 83 69
+ 18555 934
= 23179 1
+ 59 5
* 17 23181
+ 69 17
* 112 23183
= 23184 882
= 1 1851
mulS 5 1
law 23187
refl 23143
law 23189
subst 23186 23143 23181 23188 23190
refl 23182
law 23192
subst 23185 23181 23143 23191 23193
= 1 23184
* 112 1715
+ 18555 882
= 23196 23197
spec 8031 59 8032
spec 23198 5 23199
subst 23195 23182 23178 23200 23193
subst 23180 23182 23144 23194 23201
= 23176 8017
refl 23174
law 23204
subst 23203 82 83 2448 23205
subst 23177 23178 23144 23202 23206
mulS 69 1
law 23208
subst 23173 23174 23144 23207 23209
intro 23210
gen 23211
mp 23147 23171 23212
gen 23213
gen 23214
mp 87 23141 23215
intro 23216
* 7372 5
= 23218 1
* 1 18
* 5 7372
= 23221 1
+ 8364 64
+ 358 1307
= 23224 1
+ 70 64
+ 148 1307
= 23227 1861
spec 66 1 2448
spec 65 5 23229
refl 23226
law 23231
subst 23228 64 59 23230 23232
= 23224 7892
spec 65 17 23229
refl 23223
law 23236
subst 23234 8364 70 23235 23237
subst 23225 23226 77 23233 23238
* 5 113
+ 358 59
= 23240 23241
spec 73 17 15445
spec 23242 5 23243
subst 23222 23223 77 23239 23244
* 7372 1
* 1 7372
= 23246 23247
spec 66 18 2448
spec 23248 1 23249
subst 23219 23220 77 23245 23250
gen 23251
gen 23252
gen 23253
mp 81 23217 23254
intro 23255
* 17 22376
* 17 193
+ 69 23258
= 23257 23259
imp 72 23260
all 23261
* 5 3009
+ 59 6489
= 23263 23264
ind 72
* 17 3011
= 23267 1
= 69 1
+ 59 0
+ 69 0
= 23271 1715
refl 23270
law 23273
subst 23272 0 6489 23166 23274
= 1 23271
add0 59
law 23277
subst 23276 23270 59 23278 23274
subst 23269 23270 23264 23275 23279
= 23267 70
refl 23263
law 23282
subst 23281 3009 1 3015 23283
subst 23268 59 23264 23280 23284
mp 23265 23266 23285
* 112 22389
= 23287 1
* 17 9
s 18
* 112 23290
= 23291 1
+ 68 17
* 112 18
+ 23294 112
= 23295 1
+ 71 17
+ 934 148
+ 23298 112
= 23299 1
+ 70 17
+ 69 23301
+ 148 112
+ 934 23303
= 23304 1804
* 112 6
= 1 23306
mulS 17 1
law 23308
refl 23258
law 23310
subst 23307 23258 23301 23309 23311
refl 23302
law 23313
subst 23305 23301 23258 23312 23314
+ 23298 1
+ 934 1861
= 23316 23317
+ 6573 1
+ 1771 8
= 23319 23320
all 23321
spec 23 69 2448
spec 23322 70 23323
spec 23318 17 23324
subst 23300 23302 23259 23315 23325
= 23295 7333
refl 23293
law 23328
subst 23327 68 71 2448 23329
subst 23296 23297 23259 23326 23330
mulS 17 8
law 23332
subst 23292 23293 23259 23331 23333
= 23287 882
addS 5 1
law 23336
refl 23257
law 23338
subst 23335 22376 9 23337 23339
subst 23288 23289 23259 23334 23340
intro 23341
gen 23342
mp 23262 23286 23343
gen 23344
gen 23345
mp 75 23256 23346
intro 23347
= 23143 20773
imp 65 23349
all 23350
= 23149 48
ind 65
= 6489 1
= 1 8362
spec 49 1 2448
refl 48
law 23357
subst 23355 48 0 23356 23358
subst 23354 0 48 23359 23158
mp 23352 23353 23360
= 1851 1
= 23183 1
+ 64 5
* 6 17
= 1 23365
spec 62 1 2448
spec 61 5 23367
refl 20773
law 23369
subst 23366 20773 23364 23368 23370
= 23183 42
refl 23181
law 23373
subst 23372 59 64 2448 23374
subst 23363 23364 20773 23371 23375
subst 23362 23181 20773 23376 23188
intro 23377
gen 23378
mp 23351 23361 23379
gen 23380
mp 67 23348 23381
intro 23382
* 6 193
+ 23143 193
= 23384 23385
imp 61 23386
all 23387
+ 23149 0
= 20908 23389
ind 61
= 20912 1
= 1 6490
add0 23149
law 23394
refl 23389
law 23396
subst 23393 23389 23149 23395 23397
subst 5836 23149 23389 23398 23161
subst 23392 0 23389 23399 20916
mp 23390 23391 23400
* 168 6
= 23402 1
+ 8564 168
= 23404 1
+ 60 6
+ 69 5
+ 23407 168
= 23408 1
+ 60 5
s 23410
+ 23407 17
s 23412
= 23413 1
+ 23181 1
s 23415
+ 23183 5
s 23417
= 23418 1
+ 23181 193
+ 23183 6
= 23421 22378
refl 23420
law 23423
subst 23422 23181 23143 23191 23424
= 1 23421
addS 23181 1
law 23427
subst 23426 23420 23416 23428 23424
subst 23419 23420 23385 23425 23429
= 23413 193
+ 23407 1
+ 1715 5
= 23432 23433
+ 1020 1
+ 1804 5
= 23435 23436
all 23437
spec 29 59 2448
spec 23438 1 23439
spec 23434 5 23440
refl 23411
law 23442
subst 23431 23410 23415 23441 23443
subst 23414 23416 23385 23430 23444
addS 60 5
law 23446
subst 23409 23411 23385 23445 23447
= 23404 22381
subst 23449 58 60 2448 21034
subst 23405 23406 23385 23448 23450
mulS 6 1
law 23452
subst 23403 21032 23385 23451 23453
intro 23454
gen 23455
mp 23388 23401 23456
gen 23457
mp 63 23383 23458
intro 23459
* 51 193
= 23461 193
imp 56 23462
all 23463
* 51 0
= 23465 0
ind 56
mul0 51
law 23468
mp 23466 23467 23469
* 51 6
= 23471 1
+ 55 51
+ 225 51
= 23474 1
+ 55 0
s 23476
+ 225 0
s 23478
= 23479 1
subst 19892 55 1 2448 19894
= 23479 193
add0 55
law 23483
refl 23477
law 23485
subst 23482 23476 55 23484 23486
subst 23480 19885 193 23481 23487
addS 55 0
law 23489
subst 23475 23477 193 23488 23490
mulS 51 1
law 23492
subst 23472 23473 193 23491 23493
intro 23494
gen 23495
mp 23464 23470 23496
mp 57 23460 23497
intro 23498
+ 23149 1
+ 6489 5
= 23501 1
= 23501 13
refl 23500
law 23504
subst 23503 23149 0 23158 23505
subst 23502 2 1 8360 23506
mulS 1 0
law 23508
subst 9634 23500 1 23507 23509
gen 23510
mp 54 23499 23511
intro 23512
* 0 193
= 23514 0
imp 49 23515
all 23516
* 0 0
= 23518 0
ind 49
mul0 0
law 23521
mp 23519 23520 23522
* 0 6
= 23524 1
+ 48 0
+ 8362 0
= 23527 1
add0 48
law 23529
subst 23528 48 0 2448 23530
mulS 0 1
law 23532
subst 23525 23526 0 23531 23533
intro 23534
gen 23535
mp 23517 23523 23536
mp 50 23513 23537
intro 23538
= 113 25
imp 23540 6571
= 128 8
imp 23542 8413
all 23543
spec 40 17 2448
spec 23544 5 23545
spec 23541 1 23546
= 135 1
spec 14 5 3003
subst 7328 13 8 23549 2448
subst 23548 42 8 23550 7336
mp 36 23547 23551
intro 23552
gen 23553
gen 23554
gen 23555
mp 47 23539 23556
intro 23557
+ 17 193
= 23559 22376
imp 23560 37
imp 38 23561
all 23562
= 3011 3009
imp 23564 104
ind 38
subst 23110 3009 1 3015 2448
subst 1788 3011 1 23567 22394
intro 23568
mp 23565 23566 23569
= 22428 9
inj 25 8
law 23572
+ 112 6
= 23574 1
subst 23575 22376 9 23337 2448
= 1 23574
addS 17 1
law 23578
refl 23559
law 23580
subst 23577 23559 22428 23579 23581
subst 22430 23559 9 23576 23582
mp 23571 23573 23583
mp 36 2448 23584
intro 23585
intro 23586
gen 23587
mp 23563 23570 23588
gen 23589
gen 23590
mp 41 23558 23591
intro 23592
+ 112 18
= 23594 1
+ 7372 5
= 23596 1
+ 7310 1
+ 7273 1
= 23599 16068
spec 15302 17 15303
spec 23600 1 23601
= 23596 13
refl 19
law 23604
subst 23603 18 7310 7371 23605
subst 23597 23598 31 23602 23606
= 1 23596
+ 7372 1
= 23609 16067
spec 11210 5 11211
spec 23610 1 23611
subst 23608 19 20 23612 23605
subst 23595 19 31 23607 23613
gen 23614
gen 23615
gen 23616
mp 35 23593 23617
intro 23618
+ 17 13
+ 135 17
= 1 23621
spec 11210 1 11211
spec 15301 5 23623
refl 26
law 23625
subst 23622 26 23620 23624 23626
= 23594 113
refl 20
law 23629
subst 23628 8 13 15596 23630
subst 23595 23620 26 23627 23631
subst 23597 20 26 23632 23612
gen 23633
gen 23634
gen 23635
mp 30 23619 23636
intro 23637
+ 18 193
+ 17 22376
= 23639 23640
imp 21 23641
all 23642
+ 8 0
+ 5 3009
= 23644 23645
ind 21
+ 18 0
= 23648 1
= 18 25
= 1 3011
refl 3009
law 23652
subst 23651 3009 1 3015 23653
refl 8
law 23655
subst 23650 1 3009 23654 23656
add0 8
law 23658
subst 23649 8 23645 23657 23659
mp 23646 23647 23660
+ 7372 6
= 23662 1
s 19
s 23596
= 23665 1
s 20
s 23594
= 23668 1
+ 17 9
+ 112 23290
= 23671 113
= 1 22389
subst 23673 22376 9 23337 22405
refl 23670
law 23675
subst 23672 9 22376 23674 23676
= 1 23671
addS 17 8
law 23679
subst 23678 23670 23667 23680 23676
subst 23669 23670 23640 23677 23681
= 23665 193
refl 23664
law 23684
subst 23683 19 20 2448 23685
subst 23666 23667 23640 23682 23686
addS 18 1
law 23688
subst 23663 23664 23640 23687 23689
intro 23690
gen 23691
mp 23643 23661 23692
gen 23693
gen 23694
mp 24 23638 23695
intro 23696
= 22376 17867
imp 14 23698
all 23699
= 3009 2
ind 14
+ 0 5
= 1 23703
refl 2
law 23705
subst 23704 2 1 8360 23706
subst 7660 1 2 23707 3015
mp 23701 23702 23708
= 23290 1
s 13
= 1 17870
spec 11 1 2448
spec 10 5 23713
subst 23712 17867 23711 23714 17900
= 23290 193
refl 9
law 23717
subst 23716 8 13 2448 23718
subst 23710 23711 17867 23715 23719
subst 22390 9 17867 23720 23337
intro 23721
gen 23722
mp 23700 23709 23723
gen 23724
mp 16 23697 23725
intro 23726
+ 6 193
s 22376
= 23728 23729
imp 10 23730
all 23731
+ 193 0
= 23733 3010
ind 10
+ 6 0
= 23736 1
subst 22330 1 3009 23654 22352
add0 193
law 23739
subst 23737 193 3010 23738 23740
mp 23734 23735 23741
+ 168 6
= 23743 1
s 7
s 17873
= 23746 1
s 9
s 23290
= 23749 193
refl 23748
law 23751
subst 23750 9 22376 23674 23752
= 23746 193
refl 23745
law 23755
subst 23754 7 9 2448 23756
subst 23747 23748 23729 23753 23757
addS 6 1
law 23759
subst 23744 23745 23729 23758 23760
intro 23761
gen 23762
mp 23732 23742 23763
gen 23764
mp 12 23727 23765
intro 23766
+ 0 193
= 23768 193
imp 3 23769
all 23770
= 6499 0
ind 3
mp 23772 23773 6501
+ 0 6
= 23775 1
s 2
s 23703
= 23778 193
refl 23777
law 23780
subst 23779 2 1 2448 23781
addS 0 1
law 23783
subst 23776 23777 193 23782 23784
intro 23785
gen 23786
mp 23771 23774 23787
mp 4 23767 23788"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n2) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n2 * n0) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n2 * n0)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = (n2 * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n2 * n0)) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n2) + n5) = n1))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n2 * n0) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n2 * n0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = (n2 * n0))) ∧ (∃ n6 : Nat, (((Nat.succ (n2 * n0)) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → (n3 = n4))))))))) :=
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
