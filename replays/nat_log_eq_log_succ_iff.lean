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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
v n4
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
v n1
= 19 0
imp 18 20
= 5 0
imp 22 20
= 4 13
imp 24 7
all 25
imp 26 7
+ 1 3
v n3
= 28 29
imp 30 7
all 31
imp 32 7
* 1 19
s 34
= 4 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 1
= 5 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
s 5
+ 49 3
v n7
= 50 51
imp 52 7
all 53
imp 54 7
s 19
+ 56 3
* 49 29
s 58
= 57 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 19
= 13 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
v n9
* 19 73
s 74
+ 75 3
s 49
* 77 29
s 78
= 76 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 74
= 13 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
imp 72 92
imp 55 93
all 94
all 95
s 29
+ 97 3
v n5
s 99
* 100 19
s 101
= 98 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 29
= 5 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 96 116
imp 117 7
imp 118 7
imp 48 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
+ 19 3
= 128 13
imp 129 7
all 130
imp 131 7
s 13
+ 133 3
* 19 99
= 134 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 132 140
imp 141 7
imp 142 7
imp 127 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 33 148
imp 27 149
imp 150 7
imp 23 151
imp 152 7
imp 153 7
imp 21 154
imp 155 7
imp 18 11
+ 5 1
= 158 0
imp 159 11
+ 29 1
= 28 161
imp 162 7
all 163
imp 164 7
v n6
= 50 166
imp 167 7
all 168
imp 169 7
imp 170 93
all 171
all 172
* 133 19
s 174
= 98 175
imp 176 7
all 177
imp 178 7
* 3 175
+ 180 29
= 5 181
imp 182 7
all 183
imp 184 7
imp 185 7
imp 179 186
imp 187 7
imp 188 7
imp 173 189
imp 190 7
imp 191 7
imp 48 192
imp 193 7
imp 194 7
all 195
imp 196 7
imp 197 7
all 198
imp 199 7
+ 13 1
= 128 201
imp 202 7
all 203
imp 204 7
s 201
+ 206 3
= 207 135
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 200 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 165 220
imp 27 221
imp 222 7
imp 160 223
imp 224 7
imp 225 7
imp 157 226
imp 227 7
= 19 3
imp 228 229
imp 156 230
all 231
all 232
imp 159 20
imp 127 215
imp 235 7
imp 236 7
all 237
imp 238 7
imp 165 239
imp 27 240
imp 241 7
imp 234 242
imp 243 7
imp 244 7
imp 21 245
imp 246 7
v n8
* 19 248
s 249
+ 250 3
= 251 79
imp 252 7
all 253
imp 254 7
+ 84 249
= 13 256
imp 257 7
all 258
imp 259 7
imp 260 7
imp 255 261
imp 262 7
imp 72 263
imp 170 264
all 265
all 266
imp 267 189
imp 268 7
imp 269 7
imp 48 270
imp 271 7
imp 272 7
all 273
imp 274 7
imp 275 7
all 276
imp 277 7
= 3 158
imp 278 279
imp 247 280
all 281
all 282
imp 283 7
imp 233 284
imp 284 233
imp 286 7
imp 285 287
imp 288 7
imp 12 289
imp 10 290
all 291
all 292"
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
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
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
imp 232 550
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
+ 420 1
= 563 253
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
imp 456 584
imp 451 585
imp 447 586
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
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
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
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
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
= 252 676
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
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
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
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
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
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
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
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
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
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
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
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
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
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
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
imp 292 970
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
imp 308 994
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
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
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
+ 252 5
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
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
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
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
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
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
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
* 168 400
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
= 252 1125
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
* 112 252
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
imp 232 1237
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
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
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
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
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
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
imp 831 89
all 1338
imp 1339 89
all 1340
all 1341
= 70 5
imp 1343 89
all 1344
imp 1345 89
imp 192 108
imp 1346 1347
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
imp 232 1366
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
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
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
imp 232 1426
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
= 169 400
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
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1346
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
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
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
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
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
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
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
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
imp 1394 562
imp 956 1579
imp 1578 1580
imp 945 1581
imp 1500 1582
all 1583
all 1584
all 1585
all 1586
all 1587
imp 1306 191
all 1589
imp 473 191
imp 391 1591
all 1592
all 1593
all 1594
all 1582
all 1596
all 1597
all 1598
all 1599
= 563 5
imp 1601 89
all 1602
imp 1603 89
= 330 17
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
imp 1394 1609
imp 1578 1610
imp 945 1611
all 1612
all 1613
all 1614
all 1615
all 1616
imp 1394 1604
imp 1608 1618
imp 1578 1619
imp 945 1620
imp 1500 1621
all 1622
all 1623
all 1624
all 1625
all 1626
imp 562 956
imp 1394 1628
imp 1578 1629
imp 1500 1630
all 1631
all 1632
all 1633
all 1634
all 1635
imp 296 191
imp 297 191
= 304 355
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1306 1643
imp 1644 89
imp 1645 89
imp 831 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1302 1651
imp 303 1652
imp 1653 89
imp 1638 1654
imp 1655 89
imp 1656 89
imp 1637 1657
imp 1658 89
imp 1659 191
all 1660
all 1661
imp 1505 393
imp 1507 393
imp 510 1525
all 1665
all 1666
imp 1667 547
imp 1668 89
imp 1669 89
imp 232 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 1565
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 945 1683
imp 1500 1684
imp 1685 89
imp 1664 1686
imp 1687 89
imp 1688 89
imp 1663 1689
imp 1690 89
imp 1505 191
imp 505 191
imp 399 1525
all 1694
all 1695
imp 1696 436
imp 1697 89
imp 1698 89
imp 232 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 563 691
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 562 1712
imp 1713 89
imp 1714 89
imp 1707 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 499 1720
imp 1500 1721
imp 1722 89
imp 1693 1723
imp 1724 89
imp 1725 89
imp 1692 1726
imp 1727 89
imp 1728 108
imp 1691 1729
imp 132 1730
all 1731
all 1732
all 1733
all 1734
all 1735
imp 1500 1620
all 1737
all 1738
all 1739
all 1740
all 1741
imp 503 191
imp 1394 571
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 499 1748
imp 495 1749
imp 1750 89
imp 1693 1751
imp 1752 89
imp 1753 89
imp 1743 1754
imp 1755 89
imp 1756 104
imp 584 1757
all 1758
all 1759
all 1760
all 1761
+ 17 51
= 1763 0
imp 1764 393
+ 112 51
= 304 1766
imp 1767 89
all 1768
imp 1769 89
+ 127 51
= 8 1771
imp 1772 89
all 1773
imp 1774 89
s 1771
+ 1776 1
= 1777 253
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 89
imp 558 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1770 1790
imp 495 1791
imp 1792 89
imp 1765 1793
imp 1794 89
imp 1795 89
imp 504 1796
imp 1797 89
= 1 1763
imp 447 1799
imp 1798 1800
all 1801
all 1802
imp 1803 89
imp 1764 191
imp 1394 1785
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1770 1810
imp 495 1811
imp 1812 89
imp 1805 1813
imp 1814 89
imp 1815 89
imp 1743 1816
imp 1817 89
imp 1818 104
imp 584 1819
all 1820
all 1821
imp 1804 1822
imp 1822 1804
hyp
= 330 253
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 451 1830
imp 1831 89
imp 1832 89
imp 1394 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 387 1838
imp 495 1839
imp 1840 89
imp 394 1841
imp 1842 89
imp 1843 89
imp 1743 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
spec 1336 5 1825
spec 1849 1 1850
imp 1818 89
all 1852
= 330 691
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 451 1858
imp 1859 89
imp 1860 89
imp 1707 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 387 1866
imp 1500 1867
imp 1868 89
imp 394 1869
imp 1870 89
imp 1871 89
imp 1692 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
+ 5 51
spec 1336 17 1825
spec 1877 1878 1879
= 330 5
imp 1881 89
all 1882
imp 1883 89
= 17 1
imp 1885 89
imp 1884 1886
spec 189 5 1825
spec 1887 1 1888
imp 1394 89
all 1890
imp 1707 89
all 1892
imp 1893 89
spec 1341 112 1825
spec 1894 1 1895
+ 395 1
= 1897 51
imp 1898 89
all 1899
imp 1900 89
imp 1901 1507
= 127 0
imp 1903 1507
= 217 395
imp 1905 89
all 1906
imp 1907 89
= 169 511
imp 1909 89
all 1910
imp 1911 89
v n11
* 5 1913
s 1914
+ 1915 1
= 1916 258
imp 1917 89
all 1918
imp 1919 89
+ 263 1914
= 127 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 251 1928
imp 1912 1929
all 1930
all 1931
s 309
* 1933 5
s 1934
= 330 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 112
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 89
imp 1932 1949
imp 1950 89
imp 1951 89
imp 232 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
= 8 395
imp 1961 89
all 1962
imp 1963 89
+ 748 1
= 1965 310
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 89
imp 1960 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1487 1978
imp 1908 1979
imp 1980 89
imp 1904 1981
imp 1982 89
imp 1983 89
imp 1902 1984
imp 1985 89
= 1557 5
imp 1987 89
all 1988
imp 1989 89
imp 1990 840
imp 1678 1991
imp 1986 1992
imp 1487 1993
= 304 395
imp 1995 89
all 1996
imp 1997 89
+ 309 1
= 1999 51
imp 2000 89
all 2001
imp 2002 89
imp 2003 1903
= 252 0
imp 2005 1903
= 217 309
imp 2007 89
all 2008
imp 2009 89
= 169 1509
imp 2011 89
all 2012
imp 2013 89
v n12
* 5 2015
s 2016
+ 2017 1
= 2018 258
imp 2019 89
all 2020
imp 2021 89
+ 263 2016
= 127 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 251 2030
imp 2014 2031
all 2032
all 2033
s 400
* 2035 5
s 2036
= 330 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 112
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2034 2051
imp 2052 89
imp 2053 89
imp 232 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 8 309
imp 2063 89
all 2064
imp 2065 89
+ 1933 1
= 2067 401
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 89
imp 2062 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1998 2080
imp 2010 2081
imp 2082 89
imp 2006 2083
imp 2084 89
imp 2085 89
imp 2004 2086
imp 2087 89
imp 399 1929
all 2089
all 2090
imp 2091 436
imp 2092 89
imp 2093 89
imp 232 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
= 1965 5
imp 2103 89
all 2104
imp 2105 89
= 1557 17
imp 2107 89
all 2108
imp 2109 89
imp 2106 2110
imp 2102 2111
imp 2088 2112
imp 1998 2113
all 2114
= 304 309
imp 2116 89
all 2117
imp 2118 89
+ 400 1
= 2120 51
imp 2121 89
all 2122
imp 2123 89
imp 2124 505
= 395 0
imp 2126 505
= 217 400
imp 2128 89
all 2129
imp 2130 89
v n13
* 5 2132
s 2133
+ 2134 1
= 2135 258
imp 2136 89
all 2137
imp 2138 89
+ 263 2133
= 127 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 251 2147
imp 1445 2148
all 2149
all 2150
imp 2151 1541
imp 2152 89
imp 2153 89
imp 232 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
= 8 400
imp 2163 89
all 2164
imp 2165 89
+ 2035 1
= 2167 512
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 89
imp 2162 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2119 2180
imp 2131 2181
imp 2182 89
imp 2127 2183
imp 2184 89
imp 2185 89
imp 2125 2186
imp 2187 89
imp 399 2031
all 2189
all 2190
imp 2191 436
imp 2192 89
imp 2193 89
imp 232 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 2067 5
imp 2203 89
all 2204
imp 2205 89
imp 2206 1608
imp 2202 2207
imp 2188 2208
imp 2119 2209
all 2210
all 2211
+ 511 1
= 2213 51
imp 2214 89
all 2215
imp 2216 89
imp 2217 505
= 217 511
imp 2219 89
all 2220
imp 2221 89
v n14
* 5 2223
s 2224
+ 2225 1
= 2226 258
imp 2227 89
all 2228
imp 2229 89
+ 263 2224
= 127 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 251 2238
imp 1445 2239
all 2240
all 2241
imp 2242 1541
imp 2243 89
imp 2244 89
imp 232 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
= 1557 1510
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 1556 2258
imp 2259 89
imp 2260 89
imp 2253 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 945 2266
imp 2222 2267
imp 2268 89
imp 1508 2269
imp 2270 89
imp 2271 89
imp 2218 2272
imp 2273 89
imp 399 2148
all 2275
all 2276
imp 2277 436
imp 2278 89
imp 2279 89
imp 232 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 1609
imp 2274 2289
imp 945 2290
all 2291
all 2292
all 2293
spec 1616 127 1825
spec 2294 112 2295
spec 2212 17 2296
spec 2115 5 2297
spec 1994 1 2298
= 0 112
imp 2300 89
= 2 127
imp 2302 89
all 2303
imp 2304 89
= 0 1
imp 2306 89
imp 2307 308
imp 97 2308
spec 210 0 1825
spec 2309 112 2310
spec 97 112 1825
mp 2305 2311 2312
refl 0
law 2314
subst 191 0 112 1825 2315
mp 1507 1825 2316
intro 2317
mp 2301 2313 2318
mp 945 2299 2319
mp 1578 2320 1825
mp 1394 2321 1825
= 329 1
= 420 1
imp 2324 1990
spec 110 329 1825
spec 2325 1 2326
= 1 5
= 1766 0
imp 2329 393
= 304 1771
imp 2331 89
all 2332
imp 2333 89
+ 252 51
= 8 2335
imp 2336 89
all 2337
imp 2338 89
s 2335
+ 2340 1
= 2341 691
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
imp 2348 89
imp 1678 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2334 2354
imp 1500 2355
imp 2356 89
imp 2330 2357
imp 2358 89
imp 2359 89
imp 1663 2360
imp 2361 89
imp 1901 505
= 1771 0
imp 2364 505
= 304 2335
imp 2366 89
all 2367
imp 2368 89
imp 1445 1929
all 2370
all 2371
imp 2372 1541
imp 2373 89
imp 2374 89
imp 232 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
+ 395 51
= 8 2384
imp 2385 89
all 2386
imp 2387 89
s 2384
+ 2389 1
= 2390 310
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2383 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2369 2403
imp 1908 2404
imp 2405 89
imp 2365 2406
imp 2407 89
imp 2408 89
imp 2363 2409
imp 2410 89
= 1 1771
imp 1678 2412
imp 2411 2413
imp 2003 393
= 2335 0
imp 2416 393
= 304 2384
imp 2418 89
all 2419
imp 2420 89
imp 510 2031
all 2422
all 2423
imp 2424 547
imp 2425 89
imp 2426 89
imp 232 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
+ 309 51
= 8 2436
imp 2437 89
all 2438
imp 2439 89
s 2436
+ 2441 1
= 2442 401
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2435 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2421 2455
imp 2010 2456
imp 2457 89
imp 2417 2458
imp 2459 89
imp 2460 89
imp 2415 2461
imp 2462 89
= 1 2335
imp 2102 2464
imp 2463 2465
all 2466
spec 2467 5 1825
spec 2414 1 2468
mp 2362 2469 1825
mp 1394 2470 1825
refl 1
law 2472
subst 2328 1 1766 2471 2473
+ 51 112
+ 1 127
= 128 2476
spec 15 112 1825
spec 2477 51 2478
refl 1766
law 2480
subst 2412 1766 2475 2479 2481
= 1771 1
+ 112 0
s 2484
+ 127 0
s 2486
= 2487 193
add0 112
law 2489
refl 2485
law 2491
subst 2488 2484 112 2490 2492
addS 112 0
law 2494
subst 2483 2485 329 2493 2495
subst 2412 1766 329 2496 2481
subst 2324 1766 2475 2479 2497
subst 2324 2475 1766 2482 2498
subst 2324 1766 1 2474 2499
mp 2323 2327 2500
mp 1604 2322 2501
mp 1608 1825 2502
intro 2503
gen 2504
mp 1891 1896 2505
intro 2506
dne 2507
mp 186 1889 2508
imp 2329 191
imp 1707 2349
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2334 2515
imp 1500 2516
imp 2517 89
imp 2510 2518
imp 2519 89
imp 2520 89
imp 1692 2521
imp 2522 89
imp 2523 1885
imp 1578 2524
imp 1901 393
imp 1903 393
imp 510 1929
all 2528
all 2529
imp 2530 547
imp 2531 89
imp 2532 89
imp 232 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 1973
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 1487 2546
imp 1908 2547
imp 2548 89
imp 2527 2549
imp 2550 89
imp 2551 89
imp 2526 2552
imp 2553 89
imp 1901 191
imp 2364 191
imp 2102 2398
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2369 2561
imp 1908 2562
imp 2563 89
imp 2556 2564
imp 2565 89
imp 2566 89
imp 2555 2567
imp 2568 89
imp 2569 104
imp 2554 2570
all 2571
spec 2572 5 1825
spec 2525 1 2573
mp 584 2574 1825
mp 1818 2575 1825
mp 104 2509 2576
mp 89 1825 2577
intro 2578
gen 2579
mp 1853 1880 2580
intro 2581
dne 2582
mp 89 1825 2583
intro 2584
gen 2585
mp 1334 1851 2586
intro 2587
dne 2588
intro 2589
intro 2590
mp 1824 1825 2591
imp 451 1885
imp 121 2593
spec 214 5 1825
spec 2594 1 2595
= 113 1766
imp 2597 89
all 2598
imp 2599 89
= 128 1771
imp 2601 89
all 2602
imp 2603 89
imp 2523 121
imp 1578 2605
imp 2604 2606
= 1501 2335
imp 2608 89
all 2609
imp 2610 89
imp 2569 108
imp 2554 2612
imp 2611 2613
all 2614
= 1897 112
imp 2616 89
all 2617
imp 2618 89
imp 2005 393
imp 2435 2075
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 1998 2625
imp 2010 2626
imp 2627 89
imp 2620 2628
imp 2629 89
imp 2630 89
imp 2415 2631
imp 2632 89
imp 2003 191
= 563 401
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 562 2639
imp 2640 89
imp 2641 89
imp 2202 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 499 2647
imp 2010 2648
imp 2649 89
imp 1693 2650
imp 2651 89
imp 2652 89
imp 2634 2653
imp 2654 89
imp 2655 108
imp 2633 2656
imp 2619 2657
all 2658
all 2659
imp 2124 393
imp 510 2148
all 2662
all 2663
imp 2664 547
imp 2665 89
imp 2666 89
imp 232 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
= 1557 512
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 1556 2680
imp 2681 89
imp 2682 89
imp 2675 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 945 2688
imp 2131 2689
imp 2690 89
imp 1664 2691
imp 2692 89
imp 2693 89
imp 2661 2694
imp 2695 89
imp 2124 191
= 563 512
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 562 2702
imp 2703 89
imp 2704 89
imp 2288 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 499 2710
imp 2131 2711
imp 2712 89
imp 1693 2713
imp 2714 89
imp 2715 89
imp 2697 2716
imp 2717 89
imp 2718 108
imp 2696 2719
imp 132 2720
all 2721
all 2722
all 2723
spec 1735 112 1825
spec 2724 17 2725
spec 2660 1763 2726
spec 2615 5 2727
spec 2607 1 2728
= 1763 1763
spec 2598 51 1825
refl 1763
law 2732
mp 2730 2731 2733
intro 2734
mp 2600 2729 2735
mp 584 2736 1825
mp 1818 2737 1825
mp 108 2596 2738
imp 1884 89
imp 2740 451
spec 490 5 1825
spec 2741 1 2742
imp 2364 393
imp 2541 2398
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2369 2749
imp 1908 2750
imp 2751 89
imp 2744 2752
imp 2753 89
imp 2754 89
imp 2526 2755
imp 2756 89
imp 1707 2412
imp 2757 2758
all 2759
all 2760
+ 2335 1
= 2762 5
imp 2763 89
all 2764
imp 2765 89
spec 214 1 1825
spec 213 1771 2767
= 25 17
imp 2769 89
all 2770
imp 2771 89
imp 2003 505
imp 2416 505
imp 1445 2031
all 2775
all 2776
imp 2777 1541
imp 2778 89
imp 2779 89
imp 232 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 2450
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2421 2793
imp 2010 2794
imp 2795 89
imp 2774 2796
imp 2797 89
imp 2798 89
imp 2773 2799
imp 2800 89
= 113 112
imp 2802 89
all 2803
imp 2804 89
imp 2541 2388
imp 2805 2806
imp 2801 2807
imp 2421 2808
= 304 2436
imp 2810 89
all 2811
imp 2812 89
imp 2124 1507
= 2384 0
imp 2815 1507
imp 1912 2148
all 2817
all 2818
imp 2819 1949
imp 2820 89
imp 2821 89
imp 232 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
+ 400 51
= 8 2831
imp 2832 89
all 2833
imp 2834 89
s 2831
+ 2836 1
= 2837 512
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2830 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2813 2850
imp 2131 2851
imp 2852 89
imp 2816 2853
imp 2854 89
imp 2855 89
imp 2814 2856
imp 2857 89
= 25 127
imp 2859 89
all 2860
imp 2861 89
imp 2202 2440
imp 2862 2863
imp 2858 2864
imp 2813 2865
all 2866
= 304 2831
imp 2868 89
all 2869
imp 2870 89
= 2436 0
imp 2872 505
+ 511 51
= 8 2874
imp 2875 89
all 2876
imp 2877 89
s 2874
+ 2879 1
= 2880 1510
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2253 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2871 2893
imp 2222 2894
imp 2895 89
imp 2873 2896
imp 2897 89
imp 2898 89
imp 2218 2899
imp 2900 89
imp 2288 2835
imp 956 2902
imp 2901 2903
imp 2871 2904
all 2905
all 2906
+ 1509 1
= 2908 51
imp 2909 89
all 2910
imp 2911 89
imp 2912 505
= 217 1509
imp 2914 89
all 2915
imp 2916 89
v n15
* 5 2918
s 2919
+ 2920 1
= 2921 258
imp 2922 89
all 2923
imp 2924 89
+ 263 2919
= 127 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 251 2933
imp 1445 2934
all 2935
all 2936
imp 2937 1541
imp 2938 89
imp 2939 89
imp 232 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 1557 1914
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 1556 2953
imp 2954 89
imp 2955 89
imp 2948 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 945 2961
imp 2917 2962
imp 2963 89
imp 1508 2964
imp 2965 89
imp 2966 89
imp 2913 2967
imp 2968 89
imp 399 2239
all 2970
all 2971
imp 2972 436
imp 2973 89
imp 2974 89
imp 232 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 562
imp 956 2984
imp 2969 2985
imp 945 2986
all 2987
all 2988
all 2989
spec 1599 252 1825
spec 2990 1771 2991
spec 2907 5 2992
spec 2867 5 2993
spec 2809 1 2994
= 531 1
+ 51 127
+ 1 252
= 1501 2998
spec 15 127 1825
spec 2999 51 3000
refl 1771
law 3002
subst 2464 1771 2997 3001 3003
= 2335 1
+ 252 0
s 3006
= 3007 193
add0 127
law 3009
refl 2487
law 3011
subst 3008 2486 127 3010 3012
addS 127 0
law 3014
subst 3005 2487 420 3013 3015
subst 2464 1771 420 3016 3003
subst 2996 1771 2997 3001 3017
subst 2996 2997 1771 3004 3018
spec 483 127 1825
subst 308 420 1771 3019 3020
mp 2369 2995 3021
mp 2757 3022 1825
spec 92 5 1825
mp 2772 3023 3024
mp 1707 3025 1825
mp 2339 2768 3026
= 563 17
imp 3028 89
all 3029
imp 3030 89
= 1557 112
imp 3032 89
all 3033
imp 3034 89
imp 2541 2106
imp 3035 3036
imp 2088 3037
imp 2010 3038
imp 2124 2005
imp 2126 2005
= 169 1913
imp 3042 89
all 3043
imp 3044 89
imp 3045 2148
all 3046
all 3047
s 511
* 3049 5
s 3050
= 330 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 112
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3048 3065
imp 3066 89
imp 3067 89
imp 232 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 2175
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2119 3081
imp 2131 3082
imp 3083 89
imp 3041 3084
imp 3085 89
imp 3086 89
imp 3040 3087
imp 3088 89
= 1965 17
imp 3090 89
all 3091
imp 3092 89
imp 2202 2206
imp 3093 3094
imp 3089 3095
imp 2131 3096
all 3097
= 309 0
imp 3099 505
= 304 400
imp 3101 89
all 3102
imp 3103 89
= 8 511
imp 3105 89
all 3106
imp 3107 89
+ 3049 1
= 3109 1510
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 2253 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3104 3122
imp 2222 3123
imp 3124 89
imp 3100 3125
imp 3126 89
imp 3127 89
imp 2218 3128
imp 3129 89
= 2167 5
imp 3131 89
all 3132
imp 3133 89
imp 2288 3134
imp 1608 3135
imp 3130 3136
imp 2222 3137
all 3138
all 3139
imp 2983 1604
imp 1608 3141
imp 2969 3142
imp 2917 3143
all 3144
all 3145
all 3146
spec 1741 252 1825
spec 3147 127 3148
spec 3140 112 3149
spec 3098 5 3150
spec 3039 1 3151
mp 1908 3152 1825
mp 1986 3153 1825
imp 2003 1507
imp 2416 1507
imp 1912 2031
all 3157
all 3158
imp 3159 1949
imp 3160 89
imp 3161 89
imp 232 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 2450
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 2421 3175
imp 2010 3176
imp 3177 89
imp 3156 3178
imp 3179 89
imp 3180 89
imp 3155 3181
imp 3182 89
imp 2416 191
imp 2202 2450
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 2421 3189
imp 2010 3190
imp 3191 89
imp 3184 3192
imp 3193 89
imp 3194 89
imp 2634 3195
imp 3196 89
= 112 1
imp 3197 3198
imp 3183 3199
imp 2815 393
imp 2675 2845
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2813 3206
imp 2131 3207
imp 3208 89
imp 3201 3209
imp 3210 89
imp 3211 89
imp 2661 3212
imp 3213 89
imp 2815 191
imp 2288 2845
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 2813 3220
imp 2131 3221
imp 3222 89
imp 3215 3223
imp 3224 89
imp 3225 89
imp 2697 3226
imp 3227 89
imp 3228 104
imp 3214 3229
all 3230
imp 2217 393
imp 510 2239
all 3233
all 3234
imp 3235 547
imp 3236 89
imp 3237 89
imp 232 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 563 1510
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 562 3251
imp 3252 89
imp 3253 89
imp 3246 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 499 3259
imp 2222 3260
imp 3261 89
imp 506 3262
imp 3263 89
imp 3264 89
imp 3232 3265
imp 3266 89
imp 2217 191
imp 2983 3254
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 499 3273
imp 2222 3274
imp 3275 89
imp 1693 3276
imp 3277 89
imp 3278 89
imp 3268 3279
imp 3280 89
imp 3281 104
imp 3267 3282
all 3283
all 3284
spec 1761 252 1825
spec 3285 1771 3286
spec 3231 17 3287
spec 3200 5 3288
mp 2411 3289 1825
mp 2757 3290 1825
subst 1990 17 5 3291 1825
mp 3031 3154 3292
mp 1707 3293 1825
subst 204 420 1771 3019 3294
mp 2766 3027 3295
intro 3296
intro 3297
gen 3298
gen 3299
mp 2761 1825 3300
intro 3301
mp 488 2743 3302
mp 204 2739 3303
intro 3304
intro 3305
gen 3306
gen 3307
intro 3308
mp 1823 2592 3309
intro 3310
intro 3311
intro 3312
gen 3313
gen 3314
intro 3315
imp 503 89
imp 505 89
imp 292 89
spec 490 1 1825
spec 489 5 3320
imp 1507 191
imp 1707 1565
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 945 3327
imp 1500 3328
imp 3329 89
imp 3322 3330
imp 3331 89
imp 3332 89
imp 1692 3333
imp 3334 89
imp 3335 3327
imp 945 3336
imp 1500 3337
= 330 310
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 451 3343
imp 3344 89
imp 3345 89
imp 2102 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 387 3351
imp 1908 3352
imp 3353 89
imp 394 3354
imp 3355 89
imp 3356 89
imp 2555 3357
imp 3358 89
imp 3359 3351
imp 387 3360
imp 1908 3361
all 3362
spec 478 112 1825
spec 3363 17 3364
spec 3338 5 3365
mp 495 3366 1825
mp 499 3367 1825
mp 584 3368 1825
= 563 127
imp 3370 89
all 3371
imp 3372 89
spec 181 112 1825
imp 108 1990
imp 2110 3375
imp 108 2106
imp 3093 3377
all 3378
spec 125 329 1825
spec 3379 1 3380
spec 3376 112 3381
imp 1903 505
imp 2383 1973
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 1487 3388
imp 1908 3389
imp 3390 89
imp 3383 3391
imp 3392 89
imp 3393 89
imp 2363 3394
imp 3395 89
= 330 127
imp 3397 89
all 3398
imp 3399 89
imp 1552 1990
imp 3400 3401
imp 3396 3402
imp 1487 3403
imp 1908 3404
imp 2005 1507
imp 3170 2075
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 1998 3411
imp 2010 3412
imp 3413 89
imp 3406 3414
imp 3415 89
imp 3416 89
imp 3155 3417
imp 3418 89
imp 2102 2106
imp 3031 3420
imp 3419 3421
imp 1998 3422
imp 2010 3423
all 3424
imp 1608 3094
imp 2188 3426
imp 2119 3427
imp 2131 3428
all 3429
all 3430
imp 2288 1604
imp 1608 3432
imp 2274 3433
imp 945 3434
imp 2222 3435
all 3436
all 3437
all 3438
spec 1626 127 1825
spec 3439 112 3440
spec 3431 5 3441
spec 3425 17 3442
spec 3405 1 3443
mp 1500 3444 1825
mp 945 3445 1825
mp 1691 3446 1825
mp 1201 3447 1825
mp 558 3448 1825
mp 1604 3382 3449
mp 562 3450 1825
mp 3373 3374 3451
intro 3452
mp 567 1825 1825
intro 3454
intro 3455
mp 569 1825 3456
intro 3457
dne 3458
mp 567 3453 3459
intro 3460
mp 562 1825 1825
intro 3462
intro 3463
mp 569 1825 3464
intro 3465
dne 3466
mp 562 3461 3467
intro 3468
mp 570 1825 1825
intro 3470
intro 3471
mp 572 1825 3472
intro 3473
dne 3474
mp 570 3469 3475
intro 3476
mp 558 1825 1825
intro 3478
intro 3479
mp 572 1825 3480
intro 3481
dne 3482
mp 558 3477 3483
intro 3484
mp 573 3485 1825
mp 89 1825 3486
intro 3487
gen 3488
mp 575 3369 3489
intro 3490
dne 3491
intro 3492
mp 3319 3321 3493
mp 108 2596 3494
spec 3338 1 3365
mp 495 3496 1825
mp 499 3497 1825
mp 1756 3498 1825
imp 1678 1990
imp 840 3500
imp 1986 3501
imp 1487 3502
imp 1908 3503
imp 2110 3420
imp 2088 3505
imp 1998 3506
imp 2010 3507
all 3508
spec 3431 17 3441
spec 3509 5 3510
spec 3504 1 3511
mp 1500 3512 1825
mp 945 3513 1825
mp 1578 3514 1825
mp 1608 3515 1825
mp 1394 3516 1825
mp 1604 3382 3517
mp 562 3518 1825
mp 3373 3374 3519
intro 3520
mp 567 3521 3459
intro 3522
mp 562 3523 3467
intro 3524
mp 1744 1825 3472
intro 3526
dne 3527
mp 570 3525 3528
intro 3529
mp 1394 1825 1825
intro 3531
intro 3532
mp 1744 1825 3533
intro 3534
dne 3535
mp 1394 3530 3536
intro 3537
mp 1745 3538 1825
mp 89 1825 3539
intro 3540
gen 3541
mp 1747 3499 3542
intro 3543
dne 3544
intro 3545
mp 488 2743 3546
mp 204 3495 3547
intro 3548
= 0 17
imp 3550 89
= 2 112
imp 3552 89
all 3553
imp 3554 89
spec 2309 17 2310
spec 97 17 1825
mp 3555 3556 3557
subst 191 0 17 1825 2315
mp 505 1825 3559
intro 3560
mp 3551 3558 3561
mp 499 3549 3562
intro 3563
= 1501 5
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
= 7 252
imp 3570 89
all 3571
imp 3572 89
imp 3569 3573
spec 486 112 1825
spec 3574 51 3575
mp 3317 3576 1825
mp 495 3564 3577
mp 104 1825 3578
intro 3579
= 304 253
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 1306 3585
imp 3586 89
imp 3587 89
imp 1394 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 1302 3593
imp 495 3594
imp 3595 89
imp 1638 3596
imp 3597 89
imp 3598 89
imp 1743 3599
imp 3600 89
= 304 691
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 1306 3606
imp 3607 89
imp 3608 89
imp 1707 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1302 3614
imp 1500 3615
imp 3616 89
imp 1638 3617
imp 3618 89
imp 3619 89
imp 1692 3620
imp 3621 89
imp 3622 191
spec 1661 112 1825
spec 3623 1 3624
= 169 691
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 204 3630
imp 3631 89
imp 3632 89
imp 1678 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 308 3638
imp 1500 3639
imp 3640 89
imp 855 3641
imp 3642 89
imp 3643 89
imp 1663 3644
imp 3645 89
subst 3646 17 0 1825 1825
mp 3601 3625 3647
subst 2328 1 0 3648 2473
imp 297 393
imp 558 3588
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 1302 3655
imp 495 3656
imp 3657 89
imp 3650 3658
imp 3659 89
imp 3660 89
imp 504 3661
imp 3662 89
spec 3623 5 3624
imp 191 505
imp 1552 3633
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 308 3670
imp 1500 3671
imp 3672 89
imp 3665 3673
imp 3674 89
imp 3675 89
imp 1506 3676
imp 3677 89
subst 3678 17 0 1825 1825
mp 3663 3664 3679
subst 1885 0 1 3649 3680
mp 104 1825 3681
intro 3682
mp 3318 3580 3683
intro 3684
dne 3685
mp 104 1825 3686
intro 3687
imp 3335 191
imp 1505 3689
imp 3359 191
imp 1901 3691
all 3692
spec 1594 112 1825
spec 3693 17 3694
spec 3690 1 3695
mp 503 3696 1825
mp 1756 3697 1825
subst 2328 1 0 3698 2473
spec 3690 5 3695
mp 503 3700 1825
mp 584 3701 1825
subst 1885 0 1 3699 3702
mp 104 1825 3703
intro 3704
mp 3317 3688 3705
intro 3706
dne 3707
intro 3708
intro 3709
gen 3710
gen 3711
gen 3712
gen 3713
mp 1762 3316 3714
intro 3715
imp 562 89
spec 486 1 1825
spec 485 112 3718
= 330 112
imp 3720 89
all 3721
imp 3722 89
spec 181 17 1825
imp 121 1604
imp 840 3725
all 3376
spec 125 168 1825
spec 3727 5 3728
spec 3726 17 3729
mp 1608 3730 1825
= 113 127
imp 3732 89
all 3733
imp 3734 89
imp 1556 3735
imp 1678 3736
imp 1986 3737
imp 1908 3738
= 25 252
imp 3740 89
all 3741
imp 3742 89
imp 1964 3743
imp 2102 3744
imp 2088 3745
imp 2010 3746
all 3747
imp 2066 956
imp 2202 3749
imp 2188 3750
imp 2131 3751
all 3752
all 3753
imp 2288 1628
imp 2274 3755
imp 2222 3756
all 3757
all 3758
all 3759
spec 1635 127 1825
spec 3760 112 3761
spec 3754 17 3762
spec 3748 5 3763
spec 3739 1 3764
mp 1500 3765 1825
mp 1578 3766 1825
mp 1394 3767 1825
mp 562 3768 1825
mp 956 3731 3769
mp 3723 3724 3770
intro 3771
mp 3717 3719 3772
intro 3773
intro 3774
intro 3775
intro 3776
gen 3777
gen 3778
gen 3779
gen 3780
gen 3781
mp 1742 3716 3782
intro 3783
imp 1507 89
imp 1505 89
imp 1678 89
all 3787
imp 2102 89
all 3789
imp 3790 89
spec 1341 127 1825
spec 3791 5 3792
= 1557 310
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 1556 3798
imp 3799 89
imp 3800 89
imp 2541 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 945 3806
imp 1908 3807
imp 3808 89
imp 1664 3809
imp 3810 89
imp 3811 89
imp 2526 3812
imp 3813 89
= 1965 401
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 1964 3819
imp 3820 89
imp 3821 89
imp 2788 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 1487 3827
imp 2010 3828
imp 3829 89
imp 3383 3830
imp 3831 89
imp 3832 89
imp 2773 3833
imp 3834 89
imp 1556 132
imp 2383 3836
imp 3835 3837
imp 2010 3838
= 2067 512
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 2066 3844
imp 3845 89
imp 3846 89
imp 2830 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 1998 3852
imp 2131 3853
imp 3854 89
imp 3406 3855
imp 3856 89
imp 3857 89
imp 2814 3858
imp 3859 89
imp 1964 2862
imp 2202 3861
imp 3860 3862
imp 2131 3863
all 3864
= 2167 1510
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 2166 3870
imp 3871 89
imp 3872 89
imp 2253 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 2119 3878
imp 2222 3879
imp 3880 89
imp 2127 3881
imp 3882 89
imp 3883 89
imp 2218 3884
imp 3885 89
imp 2288 3749
imp 3886 3887
imp 2222 3888
all 3889
all 3890
imp 2983 1628
imp 2969 3892
imp 2917 3893
all 3894
all 3895
all 3896
spec 1635 252 1825
spec 3897 112 3898
spec 3891 5 3899
spec 3865 17 3900
spec 3839 1 3901
imp 1901 89
= 1999 5
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
= 7 309
imp 3909 89
all 3910
imp 3911 89
imp 3908 3912
spec 486 252 1825
spec 3913 51 3914
mp 3903 3915 1825
mp 1908 3902 3916
mp 3814 3917 1825
mp 1678 3918 1825
= 1501 127
imp 3920 89
all 3921
imp 3922 89
= 25 395
imp 3924 89
all 3925
imp 3926 89
= 1897 5
imp 3928 89
all 3929
imp 3930 89
imp 3931 108
imp 3927 3932
spec 125 1 1825
spec 124 127 3934
spec 3933 112 3935
= 128 127
imp 3937 89
all 3938
imp 3939 89
imp 2383 1964
imp 3940 3941
imp 3419 3942
imp 1998 3943
imp 2124 1903
imp 2126 1903
imp 2014 2148
all 3947
all 3948
imp 3949 2051
imp 3950 89
imp 3951 89
imp 232 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 2175
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 2119 3965
imp 2131 3966
imp 3967 89
imp 3946 3968
imp 3969 89
imp 3970 89
imp 3945 3971
imp 3972 89
imp 2202 2066
imp 3743 3974
imp 3973 3975
imp 2119 3976
all 3977
imp 2288 2166
imp 956 3979
imp 3130 3980
imp 3104 3981
all 3982
all 3983
spec 2990 127 2991
spec 3984 17 3985
spec 3978 17 3986
spec 3944 1 3987
= 0 127
imp 3989 89
= 2 252
imp 3991 89
all 3992
imp 3993 89
spec 2309 127 2310
spec 97 127 1825
mp 3994 3995 3996
subst 191 0 127 1825 2315
mp 1903 1825 3998
intro 3999
mp 3990 3997 4000
mp 1487 3988 4001
mp 3396 4002 1825
spec 92 17 1825
mp 2805 4003 4004
mp 1678 4005 1825
mp 1556 3936 4006
mp 3923 4007 1825
mp 562 3919 4008
mp 117 1825 4009
intro 4010
gen 4011
mp 3788 3793 4012
intro 4013
dne 4014
mp 108 1825 4015
intro 4016
= 1 17
imp 1903 191
imp 2102 1973
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 1487 4024
imp 1908 4025
imp 4026 89
imp 4019 4027
imp 4028 89
imp 4029 89
imp 2555 4030
imp 4031 89
imp 4032 191
imp 1901 4033
= 330 401
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 451 4039
imp 4040 89
imp 4041 89
imp 2202 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 387 4047
imp 2010 4048
imp 4049 89
imp 394 4050
imp 4051 89
imp 4052 89
imp 2634 4053
imp 4054 89
imp 4055 191
imp 2003 4056
all 4057
spec 1594 127 1825
spec 4058 112 4059
spec 4034 5 4060
mp 1505 4061 1825
mp 1691 4062 1825
refl 5
law 4064
subst 4018 5 0 4063 4065
spec 97 1 1825
subst 204 0 5 4066 4067
mp 108 1825 4068
intro 4069
mp 3786 4017 4070
intro 4071
dne 4072
mp 108 1825 4073
intro 4074
imp 1678 3609
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 1302 4080
imp 1500 4081
imp 4082 89
imp 3650 4083
imp 4084 89
imp 4085 89
imp 1663 4086
imp 4087 89
= 304 310
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 1306 4093
imp 4094 89
imp 4095 89
imp 2102 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 1302 4101
imp 1908 4102
imp 4103 89
imp 1638 4104
imp 4105 89
imp 4106 89
imp 2555 4107
imp 4108 89
imp 4109 191
spec 1661 127 1825
spec 4110 5 4111
= 169 310
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 204 4117
imp 4118 89
imp 4119 89
imp 2383 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 308 4125
imp 1908 4126
imp 4127 89
imp 3665 4128
imp 4129 89
imp 4130 89
imp 2363 4131
imp 4132 89
subst 4133 112 0 1825 1825
mp 4088 4112 4134
subst 4018 5 0 4135 4065
subst 204 0 5 4136 4067
mp 108 1825 4137
intro 4138
mp 3785 4075 4139
intro 4140
dne 4141
intro 4142
intro 4143
intro 4144
gen 4145
gen 4146
gen 4147
gen 4148
gen 4149
mp 1736 3784 4150
intro 4151
mp 1656 1825 1825
intro 4153
intro 4154
mp 1658 1825 4155
intro 4156
dne 4157
mp 1638 1825 1825
intro 4159
intro 4160
mp 1655 4158 4161
intro 4162
dne 4163
mp 297 4164 2315
intro 4165
gen 4166
gen 4167
mp 1662 4152 4168
intro 4169
imp 1608 89
imp 1604 89
imp 4172 562
spec 490 17 1825
spec 4173 5 4174
imp 108 308
imp 387 4176
all 4177
spec 125 51 1825
spec 4178 1 4179
spec 4177 112 4180
imp 1678 308
imp 2102 308
all 4183
spec 835 127 1825
= 304 216
imp 4186 89
all 4187
imp 4188 89
imp 1253 308
imp 4189 4190
spec 4178 216 4179
spec 4191 127 4192
spec 102 51 1825
mp 4189 4193 4194
mp 1500 4195 1825
mp 1487 4185 4196
spec 4184 5 4197
spec 4182 1 4198
mp 1394 4199 1825
mp 308 4181 4200
mp 562 4201 1825
mp 945 3513 4202
mp 1578 4203 1825
mp 1608 4204 1825
mp 1394 4205 1825
mp 1604 3382 4206
mp 562 4207 1825
mp 3373 3374 4208
intro 4209
mp 4171 4175 4210
intro 4211
intro 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 1636 4170 4220
intro 4221
imp 4032 4024
imp 1487 4223
imp 1908 4224
imp 4055 4047
imp 387 4226
imp 2010 4227
all 4228
spec 478 127 1825
spec 4229 112 4230
spec 4225 17 4231
mp 1500 4232 1825
mp 945 4233 1825
mp 1578 4234 1825
+ 691 1
= 4236 17
imp 4237 89
all 4238
imp 4239 89
* 17 309
= 1965 4241
imp 4242 89
all 4243
imp 4244 89
+ 4241 1
= 4246 5
imp 4247 89
all 4248
imp 4249 89
imp 4250 2106
imp 4245 4251
= 2067 17
imp 4253 89
all 4254
imp 4255 89
imp 108 2206
imp 4256 4257
all 4258
* 1 252
spec 125 420 1825
spec 4259 4260 4261
spec 4252 5 4262
mp 1561 4263 1825
imp 1667 1363
imp 4265 89
imp 4266 89
imp 232 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
= 169 2035
imp 4276 89
all 4277
imp 4278 89
imp 4279 1525
all 4280
all 4281
* 112 400
s 4283
+ 4284 1
s 748
* 4286 5
s 4287
= 4285 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 4283
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4282 4302
imp 4303 89
imp 4304 89
imp 232 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 1557 127
imp 4314 89
all 4315
imp 4316 89
= 169 3049
imp 4318 89
all 4319
imp 4320 89
imp 4321 1929
all 4322
all 4323
* 127 511
s 4325
+ 4326 1
s 1933
* 4328 5
s 4329
= 4327 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 4325
= 17 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
imp 4343 89
imp 4324 4344
imp 4345 89
imp 4346 89
imp 232 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 2383 4250
imp 4355 4356
imp 4317 4357
imp 2119 4358
= 1965 252
imp 4360 89
all 4361
imp 4362 89
s 1509
= 169 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 2031
all 4369
all 4370
s 2035
* 4372 5
s 4373
= 563 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 127
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
imp 4371 4388
imp 4389 89
imp 4390 89
imp 232 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 3170 108
imp 4399 4400
imp 4363 4401
imp 3104 4402
all 4403
= 304 511
imp 4405 89
all 4406
imp 4407 89
= 2067 112
imp 4409 89
all 4410
imp 4411 89
s 1913
= 169 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 2148
all 4418
all 4419
s 3049
* 4421 5
s 4422
= 563 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 127
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 4436 89
imp 4420 4437
imp 4438 89
imp 4439 89
imp 232 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 2675 108
imp 4448 4449
imp 4412 4450
imp 4408 4451
all 4452
all 4453
= 304 1509
imp 4455 89
all 4456
imp 4457 89
imp 2242 1464
imp 4459 89
imp 4460 89
imp 232 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 3246 108
imp 4469 4470
imp 132 4471
imp 4458 4472
all 4473
all 4474
all 4475
spec 1495 252 1825
spec 4476 329 4477
spec 4454 17 4478
spec 4404 4260 4479
spec 4359 5 4480
spec 4191 252 4192
mp 4189 4482 4194
mp 1908 4483 1825
mp 1998 4481 4484
mp 840 4485 1825
* 112 511
s 4487
+ 4488 1
= 4489 4330
imp 4490 89
all 4491
imp 4492 89
+ 4335 4487
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 4324 4502
imp 4503 89
imp 4504 89
imp 232 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 1960 4513
imp 752 2031
all 4515
all 4516
* 112 1509
s 4518
+ 4519 1
= 4520 758
imp 4521 89
all 4522
imp 4523 89
+ 763 4518
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4532 89
imp 4517 4533
imp 4534 89
imp 4535 89
imp 232 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 2202 4544
all 4545
spec 1248 252 1825
spec 4546 112 4547
spec 4514 1 4548
mp 1552 4549 1825
mp 4313 4486 4550
mp 4275 4551 1825
mp 4240 4264 4552
intro 4553
mp 1561 1825 1825
intro 4555
intro 4556
mp 1563 1825 4557
intro 4558
dne 4559
mp 1561 4554 4560
intro 4561
mp 1556 1825 1825
intro 4563
intro 4564
mp 1563 1825 4565
intro 4566
dne 4567
mp 1556 4562 4568
intro 4569
mp 1564 1825 1825
intro 4571
intro 4572
mp 1566 1825 4573
intro 4574
dne 4575
mp 1564 4570 4576
intro 4577
mp 1552 1825 1825
intro 4579
intro 4580
mp 1566 1825 4581
intro 4582
dne 4583
mp 1552 4578 4584
intro 4585
mp 1567 4586 1825
mp 2110 1825 4587
intro 4588
gen 4589
mp 1569 4235 4590
intro 4591
dne 4592
intro 4593
intro 4594
intro 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
gen 4601
gen 4602
mp 1627 4222 4603
intro 4604
imp 956 89
imp 912 1000
spec 486 5 1825
spec 4607 17 4608
mp 1604 3382 1825
imp 1678 1556
imp 3735 4611
imp 1986 4612
imp 1487 4613
imp 2102 1964
imp 3743 4615
imp 2088 4616
imp 1998 4617
all 4618
imp 956 3974
imp 2188 4620
imp 2119 4621
all 4622
all 4623
imp 2288 562
imp 956 4625
imp 2274 4626
imp 945 4627
all 4628
all 4629
all 4630
spec 1599 127 1825
spec 4631 112 4632
spec 4624 17 4633
spec 4619 5 4634
spec 4614 1 4635
mp 945 4636 1825
mp 1578 4637 1825
mp 956 4638 1825
mp 1394 4639 1825
mp 562 4610 4640
mp 3373 3374 4641
intro 4642
mp 4606 4609 4643
intro 4644
intro 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
mp 1617 4605 4653
intro 4654
imp 1908 4614
imp 2010 4618
all 4657
imp 2131 4622
all 4659
all 4660
imp 2222 4628
all 4662
all 4663
all 4664
spec 1587 127 1825
spec 4665 112 4666
spec 4661 17 4667
spec 4658 5 4668
spec 4656 1 4669
imp 3931 89
= 7 395
imp 4672 89
all 4673
imp 4674 89
imp 4671 4675
spec 486 127 1825
spec 4676 51 4677
mp 3786 4678 1825
mp 1500 4670 4679
mp 945 4680 1825
mp 1578 4681 1825
mp 956 4682 1825
mp 1394 4683 1825
mp 562 1825 4684
intro 4685
imp 236 527
all 4687
all 4688
imp 4689 343
imp 4690 89
imp 4691 89
imp 232 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 236 1525
all 4701
all 4702
imp 4703 343
imp 4704 89
imp 4705 89
imp 232 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 721
spec 723 127 1825
spec 4715 1 4716
imp 1069 1525
all 4718
all 4719
* 329 5
s 4721
= 563 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 127
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 89
imp 4720 4736
imp 4737 89
imp 4738 89
imp 232 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
= 25 0
imp 4748 89
all 4749
imp 4750 89
spec 1589 5 1825
spec 4034 17 4060
mp 1505 4753 1825
mp 1578 4754 1825
subst 121 17 0 4755 1825
mp 4751 4752 4756
subst 4747 5 0 4757 1825
mp 4700 4717 4758
subst 2328 1 51 4759 2473
subst 1556 51 1 4760 1825
mp 562 1825 4761
intro 4762
mp 3786 4686 4763
intro 4764
dne 4765
intro 4766
intro 4767
intro 4768
intro 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
mp 1600 4655 4775
intro 4776
mp 392 1825 1825
intro 4778
intro 4779
mp 472 1825 4780
intro 4781
dne 4782
mp 391 4783 1825
intro 4784
intro 4785
gen 4786
gen 4787
gen 4788
mp 1595 4777 4789
intro 4790
spec 213 0 2767
mp 1306 4792 1825
mp 97 4793 4067
intro 4794
gen 4795
mp 1590 4791 4796
intro 4797
= 128 17
imp 4799 89
all 4800
imp 4801 89
imp 108 1117
imp 4802 4803
all 4804
spec 125 5 1825
spec 4805 1 4806
spec 123 127 4807
= 128 252
imp 4809 89
all 4810
imp 4811 89
= 1557 1450
imp 4813 89
all 4814
imp 4815 89
+ 1455 252
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
imp 2372 4825
imp 4826 89
imp 4827 89
imp 232 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 1960 121
imp 4836 4837
imp 4812 4838
imp 2119 4839
= 1501 395
imp 4841 89
all 4842
imp 4843 89
= 563 1935
imp 4845 89
all 4846
imp 4847 89
+ 1940 127
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 3159 4857
imp 4858 89
imp 4859 89
imp 232 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 2062 108
imp 4868 4869
imp 4844 4870
imp 3104 4871
all 4872
= 563 2037
imp 4874 89
all 4875
imp 4876 89
+ 2042 127
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4885 89
imp 3949 4886
imp 4887 89
imp 4888 89
imp 232 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 4449
imp 2619 4898
imp 4408 4899
all 4900
all 4901
spec 4476 17 4477
spec 4902 112 4903
spec 4873 5 4904
spec 4840 1 4905
mp 1998 4906 4484
mp 3735 4907 1825
mp 4275 4908 1825
mp 1552 4909 1825
mp 108 4808 4910
mp 1556 4911 1825
intro 4912
mp 1561 4913 4560
intro 4914
mp 1556 4915 4568
intro 4916
mp 1564 4917 4576
intro 4918
mp 1552 4919 4584
intro 4920
mp 1567 4921 1825
mp 3743 1825 4922
intro 4923
gen 4924
mp 1569 4235 4925
intro 4926
dne 4927
intro 4928
intro 4929
intro 4930
intro 4931
intro 4932
gen 4933
gen 4934
gen 4935
gen 4936
gen 4937
mp 1588 4798 4938
intro 4939
= 882 5
imp 4941 89
all 4942
imp 4943 89
imp 192 121
imp 4944 4945
spec 1349 5 1825
spec 4946 1 4947
imp 1912 1525
all 4949
all 4950
= 1557 1935
imp 4952 89
all 4953
imp 4954 89
+ 1940 252
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4963 89
imp 4951 4964
imp 4965 89
imp 4966 89
imp 232 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 1552 4944
imp 4975 4976
imp 3923 4977
= 1897 252
imp 4979 89
all 4980
imp 4981 89
imp 2014 1929
all 4983
all 4984
imp 4985 4886
imp 4986 89
imp 4987 89
imp 232 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 1960 1346
imp 4996 4997
imp 4982 4998
all 4999
= 1999 112
imp 5001 89
all 5002
imp 5003 89
imp 3045 2031
all 5005
all 5006
= 563 3051
imp 5008 89
all 5009
imp 5010 89
+ 3056 127
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5011 5017
imp 5018 89
imp 5019 89
imp 5007 5020
imp 5021 89
imp 5022 89
imp 232 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 2435 1346
imp 5031 5032
imp 5004 5033
all 5034
all 5035
imp 2151 1464
imp 5037 89
imp 5038 89
imp 232 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 2675 1346
imp 5047 5048
imp 132 5049
all 5050
all 5051
all 5052
spec 1482 127 1825
spec 5053 112 5054
spec 5036 17 5055
spec 5000 5 5056
spec 4978 1 5057
mp 132 5058 1825
mp 1475 5059 1825
mp 558 5060 1825
mp 1346 4948 5061
imp 308 2307
spec 189 0 1825
spec 5063 1 5064
imp 1552 308
mp 1487 4185 1825
spec 4184 17 5067
spec 5066 1 5068
mp 558 5069 1825
mp 308 5065 5070
subst 2328 1 0 1825 2473
mp 2306 5071 5072
intro 5073
mp 192 5062 5074
intro 5075
intro 5076
intro 5077
intro 5078
gen 5079
gen 5080
gen 5081
gen 5082
gen 5083
mp 1496 4940 5084
intro 5085
imp 2202 89
all 5087
imp 5088 89
spec 1341 252 1825
spec 5089 1 5090
* 127 1
= 5092 112
imp 5093 89
all 5094
imp 5095 89
* 252 1
= 5097 5
imp 5098 89
all 5099
imp 5100 89
imp 1932 4964
imp 5102 89
imp 5103 89
imp 232 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
* 395 112
s 5113
+ 5114 1
= 5115 1935
imp 5116 89
all 5117
imp 5118 89
+ 1940 5113
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 5127 89
imp 1932 5128
imp 5129 89
imp 5130 89
imp 232 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
* 309 127
s 5140
+ 5141 1
= 5142 2037
imp 5143 89
all 5144
imp 5145 89
+ 2042 5140
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 2034 5155
imp 5156 89
imp 5157 89
imp 232 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
* 127 5
= 5167 1
imp 2062 5168
imp 5166 5169
imp 3048 5020
imp 5171 89
imp 5172 89
imp 232 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 3076 104
imp 5181 5182
all 5183
imp 3235 1363
imp 5185 89
imp 5186 89
imp 232 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 3246 104
imp 5195 5196
all 5197
all 5198
spec 1379 395 1825
spec 5199 127 5200
spec 5184 882 5201
spec 5170 17 5202
imp 1069 2031
all 5204
all 5205
= 5142 4722
imp 5207 89
all 5208
imp 5209 89
+ 4727 5140
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 89
imp 5206 5219
imp 5220 89
imp 5221 89
imp 232 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
+ 1913 309
= 169 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 2031
all 5236
all 5237
* 309 112
s 5239
+ 5240 1
+ 511 252
s 5242
* 5243 5
s 5244
= 5241 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5239
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
imp 5258 89
imp 5238 5259
imp 5260 89
imp 5261 89
imp 232 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 2435 5270
+ 2015 395
= 169 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 2148
all 5277
all 5278
* 400 112
s 5280
+ 5281 1
+ 1509 127
s 5283
* 5284 5
s 5285
= 5282 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 5280
= 17 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 89
imp 5279 5300
imp 5301 89
imp 5302 89
imp 232 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 2288 5311
all 5312
= 1965 2037
imp 5314 89
all 5315
imp 5316 89
+ 2042 395
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 4985 5326
imp 5327 89
imp 5328 89
imp 232 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5007 3065
imp 5338 89
imp 5339 89
imp 232 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
+ 2132 395
= 169 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 2239
all 5354
all 5355
+ 1913 127
s 5357
* 5358 5
s 5359
= 1405 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 1403
= 17 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 89
imp 5356 5374
imp 5375 89
imp 5376 89
imp 232 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 2983 5385
all 5386
all 5387
imp 5348 5388
imp 399 2934
all 5390
all 5391
imp 5392 436
imp 5393 89
imp 5394 89
imp 232 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 1399 2934
all 5404
all 5405
imp 5406 1423
imp 5407 89
imp 5408 89
imp 232 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5403 5417
all 5418
all 5419
imp 2288 5420
all 5421
spec 1440 395 1825
spec 5422 252 5423
spec 5389 112 5424
mp 5337 5425 1825
spec 5313 5 5426
spec 5271 1 5427
mp 2102 5428 1825
subst 5230 1037 127 1825 5429
mp 5139 5203 5430
mp 5112 5431 1825
= 882 882
= 5092 5167
imp 5434 89
spec 5435 1 1825
refl 882
law 5437
mp 5433 5436 5438
intro 5439
subst 5101 882 17 5432 5440
mp 5096 1825 5441
intro 5442
gen 5443
mp 3790 5091 5444
intro 5445
dne 5446
mp 886 1825 5447
intro 5448
gen 5449
mp 131 1825 5450
intro 5451
dne 5452
intro 5453
intro 5454
intro 5455
gen 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 1483 5086 5461
intro 5462
imp 752 527
all 5464
all 5465
imp 5466 772
imp 5467 89
imp 5468 89
imp 232 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
+ 400 748
= 169 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 527
all 5483
all 5484
+ 395 420
s 5486
* 5487 5
s 5488
= 1405 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 1403
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
imp 5502 89
imp 5485 5503
imp 5504 89
imp 5505 89
imp 232 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5477 5514
all 5515
imp 1436 5516
all 5517
imp 236 416
all 5519
all 5520
imp 5521 343
imp 5522 89
imp 5523 89
imp 232 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
+ 309 0
= 169 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 416
all 5538
all 5539
* 127 112
s 5541
+ 5542 1
* 3007 5
s 5544
= 5543 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 5541
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
imp 5558 89
imp 5540 5559
imp 5560 89
imp 5561 89
imp 232 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5532 5570
all 5571
ind 1436
+ 400 0
= 169 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 527
all 5579
all 5580
+ 395 0
s 5582
* 5583 5
s 5584
= 330 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 112
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
imp 5598 89
imp 5581 5599
imp 5600 89
imp 5601 89
imp 232 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 1 69
= 70 17
imp 4700 721
spec 723 112 1825
spec 5613 1 5614
mp 5532 5615 1825
subst 2328 1 51 5616 2473
spec 53 5 1825
subst 5612 51 1 5617 5618
refl 59
law 5620
subst 5611 59 5 5619 5621
imp 1069 527
all 5623
all 5624
= 1557 4722
imp 5626 89
all 5627
imp 5628 89
+ 4727 252
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 89
imp 5625 5638
imp 5639 89
imp 5640 89
imp 232 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
+ 17 0
= 1 2484
add0 17
law 5652
refl 5650
law 5654
subst 5651 5650 17 5653 5655
subst 5649 17 5650 5656 1825
subst 5610 5 59 5622 5657
intro 5658
gen 5659
mp 5572 5573 5660
= 5 4260
imp 5662 89
imp 1678 5663
imp 5664 89
imp 5665 89
all 5666
= 169 1933
imp 5668 89
all 5669
imp 5670 89
imp 5671 1525
all 5672
all 5673
s 531
* 5675 5
s 5676
= 330 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 112
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 5674 5691
imp 5692 89
imp 5693 89
imp 232 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
* 1 395
= 5 5703
imp 5704 89
imp 2383 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5702 5710
imp 752 1929
all 5712
all 5713
imp 5714 772
imp 5715 89
imp 5716 89
imp 232 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
* 1 309
= 5 5726
imp 5727 89
imp 2435 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5725 5733
all 5734
spec 808 127 1825
spec 5735 5 5736
spec 5711 1 5737
mp 5477 5738 1825
+ 511 1933
= 169 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 1525
all 5745
all 5746
* 395 127
s 5748
+ 5749 1
+ 309 531
s 5751
* 5752 5
s 5753
= 5750 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 5748
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5747 5768
imp 5769 89
imp 5770 89
imp 232 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
+ 1509 2035
= 169 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 1929
all 5785
all 5786
s 5478
* 5788 5
s 5789
= 330 5790
imp 5791 89
all 5792
imp 5793 89
* 1 5790
+ 5795 112
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5794 5801
imp 5802 89
imp 5803 89
imp 5787 5804
imp 5805 89
imp 5806 89
imp 232 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
* 882 252
* 5167 395
= 5817 1
* 112 4260
* 127 691
= 5820 5092
subst 4018 5 4260 1825 4065
refl 5819
law 5823
subst 5821 4260 5 5822 5824
* 1 1219
= 1 5820
= 5820 1
* 798 252
* 452 1
* 5 5092
= 5830 5831
spec 86 1 1825
spec 85 112 5833
spec 5832 252 5834
= 5817 5703
* 1 127
= 5092 5837
spec 66 112 1825
spec 5838 1 5839
refl 5816
law 5841
subst 5836 882 798 5840 5842
= 1 5817
* 5167 1
* 127 59
= 5845 5846
* 252 5
* 5848 1
* 252 59
= 5849 5850
all 5851
spec 86 112 1825
spec 5852 1 5853
spec 5847 252 5854
subst 5844 5816 5819 5855 5842
subst 5828 5816 5829 5843 5856
subst 5828 5829 5826 5835 5857
subst 5827 5819 5826 5858 5824
subst 5818 5829 5826 5835 5843
subst 5818 5826 5819 5859 5860
subst 5818 5819 148 5825 5861
imp 1069 1929
all 5863
all 5864
* 5140 511
s 5866
+ 5867 1
= 5868 4722
imp 5869 89
all 5870
imp 5871 89
+ 4727 5866
= 17 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 89
imp 5865 5881
imp 5882 89
imp 5883 89
imp 232 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
s 133
+ 127 168
+ 252 112
s 5895
= 5896 1
+ 17 127
+ 51 5898
+ 252 329
= 1 5900
= 5900 1
+ 51 17
+ 127 5903
+ 252 2475
= 5905 1
+ 51 133
+ 51 5895
= 5908 304
spec 2999 17 3000
refl 5907
law 5911
subst 5909 133 5898 5910 5912
+ 252 304
+ 51 1501
= 5914 5915
+ 395 8
+ 5 1897
= 5917 5918
all 5919
spec 34 127 1825
spec 5920 51 5921
spec 5916 17 5922
subst 5906 5907 5899 5913 5923
= 5900 1501
+ 1 112
= 113 5926
spec 15 17 1825
spec 5927 51 5928
= 1 1766
= 1766 1
s 5650
= 2485 193
refl 5932
law 5934
subst 5933 5650 17 5653 5935
addS 17 0
law 5937
subst 5931 5932 168 5936 5938
subst 5930 1763 168 5939 2733
subst 2323 1763 5903 5929 5940
refl 5894
law 5942
subst 5925 168 5903 5941 5943
subst 5902 5904 5899 5924 5944
subst 5901 5894 5899 5945 5943
+ 5898 51
+ 112 252
+ 5948 51
= 5949 1
+ 17 2997
+ 112 304
+ 51 113
= 5952 5953
+ 127 8
+ 5 128
= 5955 5956
all 5957
spec 34 17 1825
spec 5958 51 5959
spec 5954 127 5960
+ 17 1771
+ 112 2335
= 5963 113
refl 5962
law 5965
subst 5964 1771 2997 3001 5966
+ 5948 1
+ 112 1501
= 5968 5969
+ 127 5
+ 5971 1
= 5972 5955
all 5973
spec 23 17 1825
spec 5974 127 5975
spec 5970 51 5976
subst 5950 5962 5951 5967 5977
subst 5950 5951 5899 5961 5978
s 5898
= 1 5949
+ 5898 0
s 5982
+ 5948 0
s 5984
= 5985 193
add0 5898
law 5987
refl 5983
law 5989
subst 5986 5982 5898 5988 5990
addS 5898 0
law 5992
subst 5950 5983 5980 5991 5993
refl 5947
law 5995
subst 5981 5947 5980 5994 5996
= 5896 193
refl 5893
law 5999
subst 5998 133 5898 5910 6000
subst 5897 5980 5947 5997 6001
subst 5897 5947 5899 5979 6002
subst 5897 5899 5894 5946 6003
+ 511 309
= 169 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 1525
all 6010
all 6011
+ 309 252
s 6013
* 6014 5
s 6015
= 5115 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 5113
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 89
imp 6012 6030
imp 6031 89
imp 6032 89
imp 232 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
+ 1509 400
= 169 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 1929
all 6047
all 6048
s 1395
* 6050 5
s 6051
= 330 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 112
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6049 6066
imp 6067 89
imp 6068 89
imp 232 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
s 6042
= 169 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 1929
all 6083
all 6084
s 6050
* 6086 5
s 6087
= 4489 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 4487
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 89
imp 6085 6102
imp 6103 89
imp 6104 89
imp 232 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6077 6113
spec 4546 133 4547
spec 6114 882 6115
= 5241 6052
imp 6117 89
all 6118
imp 6119 89
+ 6057 5239
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 6049 6129
imp 6130 89
imp 6131 89
imp 232 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 2383 6140
spec 6141 1 1825
mp 1678 6142 1825
mp 6041 6116 6143
subst 5892 5893 5894 6004 6144
subst 5815 5816 148 5862 6145
intro 6146
mp 5662 1825 1825
intro 6148
intro 6149
mp 5664 1825 6150
intro 6151
dne 6152
mp 5662 6147 6153
intro 6154
mp 1678 1825 1825
intro 6156
intro 6157
mp 5664 1825 6158
intro 6159
dne 6160
mp 1678 6155 6161
intro 6162
mp 5665 6163 1825
mp 5779 1825 6164
intro 6165
gen 6166
mp 5667 5739 6167
intro 6168
dne 6169
intro 6170
gen 6171
intro 6172
gen 6173
mp 5518 5661 6174
intro 6175
gen 6176
gen 6177
gen 6178
mp 1441 5463 6179
intro 6180
imp 5671 416
all 6182
all 6183
= 563 5677
imp 6185 89
all 6186
imp 6187 89
+ 5682 127
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 89
imp 6184 6197
imp 6198 89
imp 6199 89
imp 232 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6184 5691
imp 6209 89
imp 6210 89
imp 232 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 104
imp 6208 6220
all 6221
all 6222
imp 1378 6223
all 6224
= 563 219
imp 6226 89
all 6227
imp 6228 89
+ 224 127
= 17 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
imp 6237 89
imp 328 6238
imp 6239 89
imp 6240 89
imp 232 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 354 104
imp 6249 6250
all 6251
all 6252
ind 1378
imp 5532 721
spec 723 17 1825
spec 6255 1 6256
mp 354 6257 1825
subst 2328 1 51 6258 2473
spec 6255 5 6256
mp 6249 6260 1825
subst 1885 51 1 6259 6261
intro 6262
intro 6263
gen 6264
gen 6265
mp 6253 6254 6266
imp 1448 1541
imp 6268 89
imp 6269 89
imp 232 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
= 17 5837
imp 6279 89
imp 6278 6280
imp 6281 89
imp 6282 89
all 6283
imp 4279 527
all 6285
all 6286
= 330 4288
imp 6288 89
all 6289
imp 6290 89
+ 4293 112
= 17 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6291 6297
imp 6298 89
imp 6299 89
imp 6287 6300
imp 6301 89
imp 6302 89
imp 232 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 4951 1949
imp 6312 89
imp 6313 89
imp 232 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 5663
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6311 6327
imp 752 1525
all 6329
all 6330
imp 6331 772
imp 6332 89
imp 6333 89
imp 232 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 2541 5705
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6342 6347
all 6348
spec 808 112 1825
spec 6349 17 6350
spec 6328 5 6351
mp 6208 6352 1825
= 17 4260
imp 6354 89
imp 6322 6355
imp 6356 89
imp 6357 89
all 6358
= 563 4288
imp 6360 89
all 6361
imp 6362 89
+ 4293 127
= 17 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 89
imp 6287 6372
imp 6373 89
imp 6374 89
imp 232 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 4321 1525
all 6384
all 6385
= 330 4330
imp 6387 89
all 6388
imp 6389 89
+ 4335 112
= 17 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
imp 6398 89
imp 6386 6399
imp 6400 89
imp 6401 89
imp 232 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 4985 2051
imp 6411 89
imp 6412 89
imp 232 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 5705
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6410 6426
spec 5735 112 5736
spec 6427 5 6428
mp 6383 6429 1825
= 112 17
= 127 1
* 17 395
= 6433 1
= 1 112
mp 6354 1825 1825
intro 6436
intro 6437
mp 6356 1825 6438
intro 6439
dne 6440
refl 17
law 6442
subst 6435 17 4260 6441 6443
= 6433 5703
imp 4951 4857
imp 6446 89
imp 6447 89
imp 232 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
= 1557 2037
imp 6457 89
all 6458
imp 6459 89
+ 2042 252
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
imp 6468 89
imp 4985 6469
imp 6470 89
imp 6471 89
imp 232 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6421 1885
imp 6480 6481
imp 5348 104
imp 5031 6483
all 6484
spec 6485 5 1825
spec 6482 1 6486
= 112 253
imp 6488 89
imp 6456 6489
mp 6456 1825 1825
intro 6491
intro 6492
mp 6490 1825 6493
intro 6494
dne 6495
mp 6456 6487 6496
mp 6322 1825 1825
intro 6498
intro 6499
mp 6356 1825 6500
intro 6501
dne 6502
mp 6322 6497 6503
refl 253
law 6505
subst 6445 5 1 6504 6506
subst 6434 4260 17 6444 6507
mp 6488 1825 1825
intro 6509
intro 6510
mp 6490 1825 6511
intro 6512
dne 6513
subst 6432 253 17 6508 6514
mp 6431 1825 6515
intro 6516
gen 6517
mp 6359 6430 6518
intro 6519
dne 6520
mp 37 1825 6521
intro 6522
gen 6523
mp 6284 6353 6524
intro 6525
dne 6526
intro 6527
intro 6528
gen 6529
gen 6530
intro 6531
gen 6532
mp 6225 6267 6533
gen 6534
mp 1380 6181 6535
intro 6536
+ 148 1
= 6538 17
imp 6539 89
all 6540
imp 6541 89
= 113 148
imp 6543 89
all 6544
imp 6545 89
= 128 146
imp 6547 89
all 6548
imp 6549 89
= 147 5
imp 6551 89
all 6552
imp 6553 89
imp 6554 1117
imp 6550 6555
= 1501 17
imp 6557 89
all 6558
imp 6559 89
imp 108 3568
imp 6560 6561
all 6562
spec 125 17 1825
spec 6563 70 6564
spec 6556 5 6565
= 128 5167
imp 6567 89
all 6568
imp 6569 89
imp 308 6570
spec 903 17 1825
spec 6571 1 6572
spec 2309 1 2310
mp 97 6574 4067
subst 191 0 1 1825 2315
mp 191 1825 6576
intro 6577
mp 2307 6575 6578
mp 308 6573 6579
mp 6546 6566 6580
= 148 1
imp 6582 6554
spec 110 70 1825
spec 6583 5 6584
mp 1343 6585 1825
mp 6542 6581 6586
intro 6587
* 17 0
mul0 17
law 6590
= 148 882
refl 70
law 6593
subst 6592 1 0 1825 6594
subst 6582 6589 0 6591 6595
= 1 148
subst 6597 70 5 1825 6594
subst 1885 70 0 6596 6598
mp 393 1825 6599
intro 6600
mp 192 6588 6601
mp 117 1825 6602
intro 6603
gen 6604
mp 1345 1825 6605
intro 6606
dne 6607
intro 6608
intro 6609
gen 6610
gen 6611
mp 1350 6537 6612
intro 6613
imp 783 89
all 6615
imp 6616 89
imp 1340 6617
all 6618
imp 720 89
all 6620
imp 6621 89
ind 1340
spec 6620 51 1825
spec 287 1 1825
mp 287 6624 6625
intro 6626
mp 6622 6623 6627
imp 6219 89
all 6629
imp 6630 89
* 1 17
spec 6629 6632 1825
* 112 395
s 6634
+ 6635 1
= 6636 5677
imp 6637 89
all 6638
imp 6639 89
+ 5682 6634
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 6184 6649
imp 6650 89
imp 6651 89
imp 232 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 797 6660
* 112 309
s 6662
+ 6663 1
= 6664 758
imp 6665 89
all 6666
imp 6667 89
+ 763 6662
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 89
imp 5466 6677
imp 6678 89
imp 6679 89
imp 232 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 1394 6688
all 6689
spec 1248 17 1825
spec 6690 5 6691
spec 6661 1 6692
mp 831 6693 1825
mp 1245 6633 6694
intro 6695
mp 6631 1825 6696
intro 6697
gen 6698
mp 1339 1825 6699
intro 6700
dne 6701
intro 6702
gen 6703
mp 6619 6628 6704
gen 6705
mp 1342 6614 6706
intro 6707
imp 296 89
spec 198 1 1825
mp 192 6710 1825
imp 1756 89
all 6712
imp 6713 89
subst 4018 5 193 1825 4065
= 1265 691
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 1263 6720
imp 6721 89
imp 6722 89
imp 1707 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 1259 6728
imp 1500 6729
imp 6730 89
imp 1255 6731
imp 6732 89
imp 6733 89
imp 1692 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
spec 1291 17 1825
imp 391 89
imp 1117 89
= 7 127
imp 6743 89
all 6744
imp 6745 89
imp 6742 6746
spec 486 17 1825
spec 6747 51 6748
mp 6741 6749 1825
mp 383 6740 6750
spec 6739 1 6751
subst 1877 193 5 6715 6752
mp 6714 1825 6753
intro 6754
gen 6755
mp 196 6711 6756
intro 6757
dne 6758
mp 1335 1825 6759
intro 6760
spec 1333 0 1825
imp 391 297
imp 5532 863
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 308 6768
imp 383 6769
imp 6770 89
imp 299 6771
imp 6772 89
imp 6773 89
imp 6763 6774
imp 6775 89
spec 1328 5 1825
subst 6776 0 1 5072 6777
mp 376 6762 6778
intro 6779
mp 1335 1825 6780
intro 6781
mp 192 6761 6782
intro 6783
dne 6784
mp 1335 1825 6785
intro 6786
imp 391 6776
spec 1331 5 1825
spec 6788 1 6789
mp 296 6790 1825
mp 376 6762 6791
intro 6792
mp 1335 1825 6793
intro 6794
mp 6709 6787 6795
intro 6796
dne 6797
gen 6798
gen 6799
mp 1337 6708 6800
intro 6801
intro 2315
mp 298 1825 6803
mp 299 1825 6803
= 217 51
imp 6806 89
all 6807
imp 6808 89
spec 181 51 1825
imp 121 1253
imp 383 6811
imp 108 1253
imp 303 6813
all 6814
spec 125 216 1825
spec 6815 5 6816
spec 6812 51 6817
mp 303 6818 1825
mp 296 6819 1825
mp 6809 6810 6820
intro 6821
dne 6822
intro 6823
intro 6824
mp 370 6805 6825
intro 6826
mp 373 6804 6827
intro 6828
intro 6829
gen 6830
gen 6831
mp 1332 6802 6832
intro 6833
mp 1297 1825 6803
mp 1298 1825 6803
spec 181 0 1825
= 2 0
imp 6838 89
all 6839
imp 6840 89
imp 97 308
imp 1302 6842
spec 4178 0 4179
spec 6843 0 6844
mp 1302 6845 1825
spec 92 0 1825
mp 6841 6846 6847
mp 1302 6837 6848
intro 6849
dne 6850
intro 6851
intro 6852
mp 1322 6836 6853
intro 6854
mp 1325 6835 6855
intro 6856
gen 6857
mp 1329 6834 6858
intro 6859
s 6
= 6861 0
imp 6862 191
= 304 256
imp 6864 89
all 6865
imp 6866 89
= 8 1264
imp 6868 89
all 6869
imp 6870 89
s 1264
+ 6872 1
= 6873 452
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6880 89
imp 447 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6867 6886
imp 383 6887
imp 6888 89
imp 6863 6889
imp 6890 89
imp 6891 89
imp 392 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 1289 6897
all 6898
= 51 0
imp 6900 191
= 304 51
imp 6902 89
all 6903
imp 6904 89
= 217 355
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 1296 6910
imp 6911 89
imp 6912 89
imp 831 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6905 6918
imp 303 6919
imp 6920 89
imp 6901 6921
imp 6922 89
imp 6923 89
imp 1637 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
ind 1289
imp 6900 297
= 217 1307
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 1296 6936
imp 6937 89
imp 6938 89
imp 720 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6905 6944
imp 1253 6945
imp 6946 89
imp 6931 6947
imp 6948 89
imp 6949 89
imp 1297 6950
imp 6951 89
spec 6927 0 1825
spec 378 1 1825
spec 377 51 6954
mp 1253 6955 1825
mp 6952 6953 6956
intro 6957
mp 6929 6930 6958
= 256 0
imp 6960 191
= 304 1264
imp 6962 89
all 6963
imp 6964 89
= 8 756
imp 6966 89
all 6967
imp 6968 89
s 756
+ 6970 1
= 6971 253
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6969 6976
imp 6977 89
imp 6978 89
imp 1394 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6965 6984
imp 495 6985
imp 6986 89
imp 6961 6987
imp 6988 89
imp 6989 89
imp 1743 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
= 304 329
imp 6996 89
all 6997
imp 6998 89
= 168 0
imp 7000 191
= 8 420
imp 7002 89
all 7003
imp 7004 89
+ 756 1
= 7006 253
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7005 7011
imp 7012 89
imp 7013 89
imp 1394 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6999 7019
imp 495 7020
imp 7021 89
imp 7001 7022
imp 7023 89
imp 7024 89
imp 1743 7025
imp 7026 89
imp 7027 7019
imp 6999 7028
imp 495 7029
imp 1874 1866
imp 387 7031
imp 1500 7032
all 7033
spec 478 17 1825
spec 7034 6 7035
spec 7030 1 7036
mp 383 7037 1825
spec 483 5 1825
mp 1259 7038 7039
mp 1286 7040 1825
= 1264 0
imp 7042 191
= 304 756
imp 7044 89
all 7045
imp 7046 89
= 8 5675
imp 7048 89
all 7049
imp 7050 89
s 5675
+ 7052 1
= 7053 691
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
imp 7060 89
imp 1707 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7047 7066
imp 1500 7067
imp 7068 89
imp 7043 7069
imp 7070 89
imp 7071 89
imp 1692 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 503 1254
imp 6960 1254
imp 5671 527
all 7080
all 7081
imp 7082 5691
imp 7083 89
imp 7084 89
imp 232 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 6979
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 6965 7098
imp 495 7099
imp 7100 89
imp 7079 7101
imp 7102 89
imp 7103 89
imp 7078 7104
imp 7105 89
spec 7075 6 1825
imp 1505 7000
imp 191 7000
imp 4282 6300
imp 7110 89
imp 7111 89
imp 232 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 3633
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 308 7125
imp 1500 7126
imp 7127 89
imp 7109 7128
imp 7129 89
imp 7130 89
imp 7108 7131
imp 7132 89
+ 452 1
= 7134 1264
imp 7135 89
all 7136
imp 7137 89
* 17 252
+ 7139 1
= 7140 5
imp 7141 89
all 7142
imp 7143 89
= 8 7139
imp 7145 89
all 7146
imp 7147 89
= 452 1
imp 7148 7149
imp 7144 7150
spec 214 798 1825
spec 7151 256 7152
= 6971 5
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7158 6969
spec 490 256 1825
spec 7159 798 7160
mp 6878 7161 1825
mp 7138 7153 7162
mp 1269 7163 1825
imp 752 416
all 7165
all 7166
= 6636 758
imp 7168 89
all 7169
imp 7170 89
+ 763 6634
= 17 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
imp 7179 89
imp 7167 7180
imp 7181 89
imp 7182 89
imp 232 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7093 7133
imp 1500 7192
imp 2541 4120
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 308 7198
imp 1908 7199
imp 7200 89
imp 855 7201
imp 7202 89
imp 7203 89
imp 2526 7204
imp 7205 89
imp 1707 7206
imp 1908 7207
all 7208
spec 880 112 1825
spec 7209 6 7210
spec 7193 798 7211
mp 495 7212 1825
= 6664 5677
imp 7214 89
all 7215
imp 7216 89
+ 5682 6662
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 89
imp 7082 7226
imp 7227 89
imp 7228 89
imp 232 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 558 7237
= 4285 758
imp 7239 89
all 7240
imp 7241 89
+ 763 4283
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
imp 6331 7251
imp 7252 89
imp 7253 89
imp 232 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 1707 7262
all 7263
spec 1248 112 1825
spec 7264 5 7265
spec 7238 1 7266
mp 447 7267 1825
mp 7191 7213 7268
subst 7133 798 256 7164 7269
mp 7106 7107 7270
intro 7271
mp 7077 1825 7272
intro 7273
imp 6960 393
imp 558 6979
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 6965 7280
imp 495 7281
imp 7282 89
imp 7275 7283
imp 7284 89
imp 7285 89
imp 504 7286
imp 7287 89
spec 7075 5 1825
imp 7042 505
imp 1552 7061
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7047 7295
imp 1500 7296
imp 7297 89
imp 7290 7298
imp 7299 89
imp 7300 89
imp 1506 7301
imp 7302 89
imp 6975 7303
imp 6969 7304
imp 558 7305
imp 7047 7306
imp 1500 7307
= 304 5675
imp 7309 89
all 7310
imp 7311 89
= 756 0
imp 7313 393
= 8 4286
imp 7315 89
all 7316
imp 7317 89
s 4286
+ 7319 1
= 7320 310
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 89
imp 2541 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7312 7333
imp 1908 7334
imp 7335 89
imp 7314 7336
imp 7337 89
imp 7338 89
imp 2526 7339
imp 7340 89
imp 7057 7341
imp 7051 7342
imp 1707 7343
imp 7312 7344
imp 1908 7345
all 7346
imp 2435 2642
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 499 7352
imp 2010 7353
imp 7354 89
imp 506 7355
imp 7356 89
imp 7357 89
imp 2415 7358
imp 7359 89
imp 3342 7360
imp 451 7361
imp 2102 7362
imp 499 7363
imp 2010 7364
all 7365
all 7366
spec 592 112 1825
spec 7367 256 7368
spec 7347 5 7369
spec 7308 1 7370
mp 495 7371 1825
spec 483 168 1825
mp 6965 7372 7373
mp 447 7374 1825
= 330 1264
imp 7376 89
all 7377
imp 7378 89
= 25 420
imp 7380 89
all 7381
imp 7382 89
imp 1604 108
imp 7383 7384
spec 124 168 3934
spec 7385 256 7386
mp 1263 7387 1825
spec 102 168 1825
mp 7379 7388 7389
mp 6871 7375 7390
mp 6877 7391 1825
mp 7288 7289 7392
intro 7393
mp 7077 1825 7394
intro 7395
mp 6878 7274 7396
intro 7397
dne 7398
intro 7399
mp 1269 1825 1825
intro 7401
intro 7402
mp 1271 1825 7403
intro 7404
dne 7405
mp 1269 7400 7406
intro 7407
mp 1263 1825 1825
intro 7409
intro 7410
mp 1271 1825 7411
intro 7412
dne 7413
mp 1263 7408 7414
intro 7415
mp 1272 1825 1825
intro 7417
intro 7418
mp 1274 1825 7419
intro 7420
dne 7421
mp 1272 7416 7422
intro 7423
mp 447 1825 1825
intro 7425
intro 7426
mp 1274 1825 7427
intro 7428
dne 7429
mp 447 7424 7430
intro 7431
mp 1275 7432 1825
mp 7077 1825 7433
intro 7434
gen 7435
mp 1277 7041 7436
intro 7437
dne 7438
mp 6995 1825 7439
intro 7440
gen 7441
mp 1288 1825 7442
intro 7443
dne 7444
intro 7445
gen 7446
mp 6899 6959 7447
intro 7448
gen 7449
mp 1292 6860 7450
intro 7451
* 127 395
s 7453
+ 7454 1
= 7455 5677
imp 7456 89
all 7457
imp 7458 89
+ 5682 7453
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
imp 6184 7468
imp 7469 89
imp 7470 89
imp 232 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
* 252 309
s 7480
+ 7481 1
= 7482 4288
imp 7483 89
all 7484
imp 7485 89
+ 4293 7480
= 17 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 7494 89
imp 6287 7495
imp 7496 89
imp 7497 89
imp 232 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
= 7 958
imp 7507 89
all 7508
imp 7509 89
* 1 958
+ 7511 5
= 395 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
imp 7519 251
imp 4279 7520
all 7521
all 7522
imp 7523 89
imp 7494 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 1084 251
imp 4321 7532
all 7533
all 7534
imp 7535 89
imp 6398 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
* 17 127
= 511 1154
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 1152 7550
imp 7551 89
imp 7552 251
imp 399 7553
all 7554
all 7555
imp 7556 89
imp 435 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
all 7565
all 7566
spec 1177 5 1825
spec 7567 1 7568
spec 1175 329 7569
spec 7544 7545 7570
* 395 400
s 7572
+ 7573 1
= 7574 4330
imp 7575 89
all 7576
imp 7577 89
+ 4335 7572
= 17 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7578 7584
imp 7585 89
imp 7586 89
imp 6386 7587
imp 7588 89
imp 7589 89
imp 232 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 4368 1929
all 7599
all 7600
* 309 511
s 7602
+ 7603 1
= 7604 4374
imp 7605 89
all 7606
imp 7607 89
+ 4379 7602
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 89
imp 7601 7617
imp 7618 89
imp 7619 89
imp 232 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
= 112 225
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 223 7633
imp 7634 89
= 252 244
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 242 7640
imp 7641 89
= 252 1517
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 1516 7647
imp 7648 89
imp 7642 7649
imp 4321 7650
all 7651
all 7652
= 112 7579
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7578 7658
imp 7659 89
imp 7660 89
imp 7653 7661
imp 7662 89
imp 7663 89
imp 7635 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
spec 7626 5 1825
spec 7667 1 1825
* 51 112
s 7672
= 217 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 51
= 127 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
= 304 748
imp 7687 89
all 7688
imp 7689 89
= 304 1933
imp 7691 89
all 7692
imp 7693 89
* 51 127
s 7695
= 7 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 5
= 252 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
* 51 17
s 7710
= 7 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 5
= 112 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7709 7724
imp 7694 7725
spec 7522 0 1825
spec 7726 51 7727
spec 483 252 1825
mp 7690 7728 7729
mp 7686 7730 1825
mp 232 1825 7731
= 5 309
imp 7733 89
* 256 252
s 7735
= 514 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 512
= 395 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
+ 256 1
= 7750 2035
imp 7751 89
all 7752
imp 7753 89
= 1265 3049
imp 7755 89
all 7756
imp 7757 89
* 1264 395
s 7759
= 7 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 5
= 309 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
* 1264 127
s 7774
= 7 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 5
= 252 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
imp 7773 7788
imp 7758 7789
* 1 400
imp 1161 7519
imp 4368 7792
all 7793
spec 7794 6 1825
spec 7790 7791 7795
= 1265 6
imp 7797 89
all 7798
imp 7799 89
imp 1884 7800
spec 175 6 1825
spec 7801 309 7802
mp 1445 7803 1825
mp 7754 7796 7804
= 330 511
imp 7806 89
all 7807
imp 7808 89
* 329 395
s 7810
= 7 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 5
= 309 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 1512 7760
imp 7825 89
all 7826
imp 7827 89
+ 7765 1510
= 309 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7828 7834
imp 7835 89
imp 7824 7836
imp 7809 7837
* 256 309
s 7839
= 1916 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 1914
= 400 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
imp 1161 7853
imp 2014 7854
all 7855
spec 7856 5 1825
spec 7838 1 7857
mp 1445 7858 1825
all 7794
imp 4417 1194
all 7861
all 7862
= 330 3049
imp 7864 89
all 7865
imp 7866 89
imp 683 7824
imp 7867 7868
imp 7863 7869
s 2015
= 169 7871
imp 7872 89
all 7873
imp 7874 89
* 168 511
s 7876
= 7 7877
imp 7878 89
all 7879
imp 7880 89
* 1 7877
+ 7882 5
= 1509 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7881 7888
imp 7889 89
imp 7890 1161
imp 7875 7891
all 7892
all 7893
imp 7519 1161
imp 4368 7895
imp 7894 7896
all 7897
* 168 1509
s 7899
= 7 7900
imp 7901 89
all 7902
imp 7903 89
* 1 7900
+ 7905 5
= 1913 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
imp 7913 1193
imp 1069 7914
all 7915
all 7916
imp 1084 1193
imp 1201 7918
imp 7917 7919
all 7920
all 7921
* 168 1913
s 7923
= 7 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 5
= 2015 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
= 1509 1077
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 1075 7942
imp 7943 89
imp 7937 7944
imp 1069 7945
all 7946
all 7947
= 400 1125
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 1123 7953
imp 7954 89
imp 7955 7890
imp 1201 7956
imp 7948 7957
all 7958
all 7959
all 7960
* 168 2015
s 7962
= 7 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 5
= 2132 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
imp 7976 1084
imp 1069 7977
all 7978
all 7979
imp 1208 7913
imp 1201 7981
imp 7980 7982
all 7983
all 7984
all 7985
all 7986
= 2223 1186
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 1184 7992
imp 7993 89
imp 7994 1084
imp 1069 7995
all 7996
all 7997
= 2015 1077
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 1075 8003
imp 8004 89
imp 1208 8005
imp 1201 8006
imp 7998 8007
all 8008
all 8009
all 8010
all 8011
all 8012
spec 1217 252 1825
spec 8013 127 8014
spec 7987 112 8015
spec 7961 17 8016
spec 7922 1933 8017
spec 7898 5 8018
spec 7870 1 8019
mp 7860 8020 1825
mp 4279 8021 1825
mp 251 8022 1825
mp 7519 7859 8023
mp 7749 7805 8024
intro 8025
= 25 400
imp 8027 89
all 8028
imp 8029 89
imp 1886 1884
imp 121 8031
spec 210 5 1825
spec 8032 309 8033
= 330 6
imp 8035 89
all 8036
imp 8037 89
imp 8038 121
spec 896 5 1825
spec 8039 309 8040
mp 4279 8041 1825
mp 8030 8034 8042
mp 7734 8043 1825
mp 1445 8026 8044
mp 526 1825 8045
intro 8046
* 17 1509
s 8048
+ 8049 1
* 6861 127
s 8051
= 8050 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 8048
= 252 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
subst 4018 5 309 1825 4065
* 4421 127
s 8067
= 1512 8068
imp 8069 89
all 8070
imp 8071 89
* 1 8068
+ 8073 1510
= 252 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8072 8079
imp 8080 89
* 2035 112
s 8082
= 7 8083
imp 8084 89
all 8085
imp 8086 89
* 1 8083
+ 8088 5
= 127 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8087 8094
imp 8095 89
= 2067 8083
imp 8097 89
all 8098
imp 8099 89
+ 8088 309
= 127 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
* 3049 127
s 8109
= 2167 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 400
= 252 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
= 7 8110
imp 8124 89
all 8125
imp 8126 89
+ 8115 5
= 252 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
= 309 1
imp 8135 8136
imp 8123 8137
* 4364 252
s 8139
= 169 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 17
= 395 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
= 7 8140
imp 8154 89
all 8155
imp 8156 89
+ 8145 5
= 395 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 104
imp 8153 8166
all 8167
= 169 7811
imp 8169 89
all 8170
imp 8171 89
+ 7816 17
= 309 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8172 8178
imp 8179 89
imp 7824 104
imp 8180 8181
all 8182
all 8183
= 400 664
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 662 8189
imp 8190 89
= 400 676
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 675 8196
imp 8197 89
imp 8198 104
imp 8191 8199
all 8200
all 8201
all 8202
spec 689 112 1825
spec 8203 17 8204
spec 8184 309 8205
spec 8168 395 8206
spec 8138 1 8207
* 2035 252
s 8209
= 2067 8210
imp 8211 89
all 8212
imp 8213 89
* 1 8210
+ 8215 309
= 395 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8214 8221
imp 8222 89
= 2167 2035
imp 8224 89
all 8225
imp 8226 89
= 3109 3049
imp 8228 89
all 8229
imp 8230 89
* 3049 395
s 8232
= 7 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 5
= 309 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
imp 8246 8135
imp 8231 8247
spec 7794 309 1825
spec 8248 395 8249
spec 92 1933 1825
mp 8227 8250 8251
mp 8223 8252 1825
mp 8108 8208 8253
= 169 1002
imp 8255 89
all 8256
imp 8257 89
* 1 1002
+ 8259 17
= 252 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8258 8265
imp 8266 89
subst 8267 5 309 1825 1825
mp 8096 8254 8268
subst 8081 395 1 8269 1825
subst 8065 309 5 8066 8270
mp 526 1825 8271
intro 8272
mp 7734 8047 8273
intro 8274
dne 8275
intro 8276
intro 8277
gen 8278
gen 8279
mp 6287 1825 8280
mp 7494 8281 1825
intro 8282
mp 7497 7732 8283
intro 8284
mp 7500 7671 8285
intro 8286
mp 7669 7670 8287
intro 8288
intro 8289
mp 7523 1825 1825
intro 8291
intro 8292
mp 7525 1825 8293
intro 8294
dne 8295
mp 7523 8290 8296
intro 8297
mp 7494 1825 1825
intro 8299
intro 8300
mp 7525 1825 8301
intro 8302
dne 8303
mp 7494 8298 8304
intro 8305
mp 7526 8306 1825
mp 7628 1825 8307
intro 8308
gen 8309
mp 7528 1825 8310
intro 8311
dne 8312
mp 7598 1825 8313
intro 8314
gen 8315
mp 7531 7571 8316
intro 8317
dne 8318
intro 8319
mp 435 1825 1825
intro 8321
intro 8322
mp 821 1825 8323
intro 8324
dne 8325
mp 435 8320 8326
intro 8327
mp 820 1825 1825
intro 8329
intro 8330
mp 821 1825 8331
intro 8332
dne 8333
mp 820 8328 8334
intro 8335
mp 822 1825 1825
intro 8337
intro 8338
mp 824 1825 8339
intro 8340
dne 8341
mp 822 8336 8342
intro 8343
mp 232 1825 1825
intro 8345
intro 8346
mp 824 1825 8347
intro 8348
dne 8349
mp 232 8344 8350
intro 8351
mp 825 8352 1825
mp 7506 1825 8353
intro 8354
gen 8355
mp 827 1825 8356
intro 8357
dne 8358
mp 7479 1825 8359
intro 8360
gen 8361
mp 830 1825 8362
intro 8363
dne 8364
intro 8365
gen 8366
gen 8367
gen 8368
mp 1249 7452 8369
intro 8370
* 329 309
s 8372
= 7 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 5
= 400 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
imp 8386 89
all 8387
imp 1193 89
all 8389
imp 8390 89
= 1509 244
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 242 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
all 8401
spec 746 395 1825
spec 8402 252 8403
spec 8391 5 8404
= 169 8373
imp 8406 89
all 8407
imp 8408 89
+ 8378 17
= 400 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
* 420 400
s 8418
= 7 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 5
= 511 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
= 169 961
imp 8433 89
all 8434
imp 8435 89
* 1 961
+ 8437 17
= 395 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
= 7 961
imp 8446 89
all 8447
imp 8448 89
+ 8437 5
= 395 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
* 420 395
s 8458
= 169 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 17
= 309 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 7 8459
imp 8473 89
all 8474
imp 8475 89
+ 8464 5
= 309 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 104
imp 8472 8485
* 531 309
s 8487
= 169 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 17
= 400 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
= 7 8488
imp 8502 89
all 8503
imp 8504 89
+ 8493 5
= 400 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
imp 8513 104
imp 8501 8514
all 8515
* 329 400
s 8517
= 169 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 17
= 511 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 7 8518
imp 8532 89
all 8533
imp 8534 89
+ 8523 5
= 511 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8535 8541
imp 8542 89
imp 8543 104
imp 8531 8544
all 8545
all 8546
= 1509 664
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 662 8552
imp 8553 89
= 1509 676
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 675 8559
imp 8560 89
imp 8561 104
imp 8554 8562
all 8563
all 8564
all 8565
spec 689 252 1825
spec 8566 127 8567
spec 8547 17 8568
spec 8516 1 8569
spec 8486 5 8570
= 563 252
imp 8572 89
all 8573
imp 8574 89
imp 8432 8484
imp 8575 8576
imp 399 7891
all 8578
spec 8579 17 1825
spec 8577 1 8580
mp 3400 8581 1825
mp 8386 8582 1825
mp 8457 8571 8583
mp 8445 8584 1825
subst 8432 1 5 8585 1825
mp 8417 1825 8586
intro 8587
gen 8588
mp 8388 8405 8589
intro 8590
dne 8591
intro 8592
intro 8593
intro 8594
gen 8595
gen 8596
gen 8597
gen 8598
gen 8599
gen 8600
gen 8601
mp 1218 8371 8602
intro 8603
imp 562 908
imp 308 8605
all 8606
+ 252 17
+ 8608 1
= 8609 5
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8607 8614
imp 8615 89
imp 8616 89
imp 308 8617
imp 8618 89
imp 8619 89
all 8620
+ 395 112
+ 8622 1
= 8623 5
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 911 8628
imp 8629 89
imp 8630 89
imp 308 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
spec 921 113 1825
spec 8636 5 8637
imp 1193 251
imp 510 8639
all 8640
all 8641
imp 8642 89
imp 1362 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 1161 1132
imp 399 8652
all 8653
all 8654
imp 8655 89
all 8656
imp 1556 908
imp 308 8658
all 8659
imp 1193 1132
imp 510 8661
all 8662
all 8663
imp 8664 89
all 8665
imp 8666 89
imp 3931 8667
imp 8660 8668
imp 308 8669
imp 7890 1132
imp 1069 8671
all 8672
all 8673
imp 8674 89
all 8675
imp 8676 89
imp 3907 8677
imp 911 8678
imp 308 8679
all 8680
= 2120 5
imp 8682 89
all 8683
imp 8684 89
= 1913 1077
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 1075 8690
imp 8691 89
imp 8692 1132
imp 1069 8693
all 8694
all 8695
imp 8696 89
all 8697
imp 8698 89
imp 8685 8699
imp 911 8700
imp 308 8701
all 8702
all 8703
spec 1145 127 1825
spec 8704 112 8705
spec 8681 17 8706
spec 8670 1 8707
mp 308 8708 1825
mp 8607 8709 1825
= 1501 8608
imp 8711 89
all 8712
imp 8713 89
= 1897 8622
imp 8715 89
all 8716
imp 8717 89
imp 8627 3931
imp 8718 8719
= 1999 17
imp 8721 89
all 8722
imp 8723 89
imp 108 3907
imp 8724 8725
all 8726
spec 125 127 1825
spec 8727 5971 8728
spec 8720 1 8729
= 5971 5971
spec 8712 5 1825
refl 5971
law 8733
mp 8731 8732 8734
intro 8735
mp 8714 8730 8736
mp 8613 8737 1825
mp 3568 8710 8738
imp 7890 251
imp 1445 8740
all 8741
all 8742
imp 8743 89
imp 4824 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
* 531 112
s 8753
= 563 8754
imp 8755 89
all 8756
imp 8757 89
* 1 8754
+ 8759 127
= 5 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8758 8765
imp 8766 89
= 127 7512
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 7510 8772
imp 8773 89
= 112 7512
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 7510 8779
imp 8780 89
imp 8774 8781
imp 510 8782
all 8783
all 8784
imp 8785 89
imp 8767 8786
imp 8787 89
imp 8788 89
all 8789
imp 1556 993
imp 308 8791
all 8792
imp 1964 1055
imp 308 8794
all 8795
* 748 127
s 8797
= 169 8798
imp 8799 89
all 8800
imp 8801 89
* 1 8798
+ 8803 17
= 5 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8802 8809
imp 8810 89
= 252 1077
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 1075 8816
imp 8817 89
imp 8818 1091
imp 1445 8819
all 8820
all 8821
imp 8822 89
imp 8811 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 451 8828
imp 8796 8829
imp 499 8830
imp 451 949
imp 308 8832
all 8833
= 5 8438
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8436 8839
imp 8840 89
= 395 1154
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 1152 8846
imp 8847 89
= 112 1154
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 1152 8853
imp 8854 89
imp 8848 8855
imp 1069 8856
all 8857
all 8858
imp 8859 89
imp 8841 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 562 8865
imp 8834 8866
imp 945 8867
all 8868
spec 1107 1 1825
spec 1106 5 8870
spec 8869 112 8871
spec 8831 17 8872
mp 387 8873 1825
mp 8793 8874 1825
= 8623 17
imp 8876 89
all 8877
imp 8878 89
= 113 8622
imp 8880 89
all 8881
imp 8882 89
+ 309 127
= 128 8884
imp 8885 89
all 8886
imp 8887 89
+ 8884 1
= 8889 5
imp 8890 89
all 8891
imp 8892 89
imp 8893 1117
imp 8888 8894
spec 6563 8608 6564
spec 8895 5 8896
+ 17 252
= 8898 8608
spec 8881 252 1825
spec 5927 252 5928
mp 8899 8900 8901
intro 8902
mp 8883 8897 8903
mp 8879 8904 1825
mp 117 8875 8905
= 1965 1935
imp 8907 89
all 8908
imp 8909 89
+ 1940 395
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 7913 251
imp 1912 8919
all 8920
all 8921
imp 8922 89
imp 8918 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
spec 8929 1 1825
imp 1193 8781
imp 510 8933
all 8934
all 8935
imp 8936 89
imp 8767 8937
imp 8938 89
spec 8747 17 1825
mp 8767 1825 1825
= 330 400
imp 8942 89
all 8943
imp 8944 89
= 252 7817
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 7815 8950
imp 8951 89
= 127 7817
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 7815 8957
imp 8958 89
imp 8952 8959
imp 8945 8960
= 252 1154
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 1152 8966
imp 8967 89
imp 8848 8968
imp 1912 8969
all 8970
spec 8971 5 1825
spec 8961 1 8972
mp 510 8973 1825
* 329 511
s 8975
= 7 8976
imp 8977 89
all 8978
imp 8979 89
* 1 8976
+ 8981 5
= 1509 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8980 8987
imp 8988 89
imp 8989 8952
imp 8945 8990
imp 7913 8848
imp 1912 8992
all 8993
spec 8994 5 1825
spec 8991 1 8995
mp 510 8996 1825
mp 1193 8997 1825
mp 8774 8974 8998
intro 8999
intro 9000
gen 9001
gen 9002
mp 8936 8941 9003
intro 9004
mp 8939 8940 9005
intro 9006
mp 8749 8932 9007
intro 9008
intro 9009
mp 8785 1825 1825
intro 9011
intro 9012
mp 8787 1825 9013
intro 9014
dne 9015
mp 8785 9010 9016
intro 9017
intro 8941
intro 9019
mp 8787 1825 9020
intro 9021
dne 9022
mp 8767 9018 9023
intro 9024
mp 8788 9025 1825
mp 8931 1825 9026
intro 9027
gen 9028
mp 8790 8906 9029
intro 9030
dne 9031
mp 8752 1825 9032
intro 9033
gen 9034
mp 8657 8739 9035
intro 9036
dne 9037
intro 9038
mp 8613 1825 1825
intro 9040
intro 9041
mp 8615 1825 9042
intro 9043
dne 9044
mp 8613 9039 9045
intro 9046
mp 8607 1825 1825
intro 9048
intro 9049
mp 8615 1825 9050
intro 9051
dne 9052
mp 8607 9047 9053
intro 9054
mp 8616 1825 1825
intro 9056
intro 9057
mp 8618 1825 9058
intro 9059
dne 9060
mp 8616 9055 9061
intro 9062
mp 308 1825 1825
intro 9064
intro 9065
mp 8618 1825 9066
intro 9067
dne 9068
mp 308 9063 9069
intro 9070
mp 8619 9071 1825
mp 8651 1825 9072
intro 9073
gen 9074
mp 8621 8638 9075
intro 9076
dne 9077
gen 9078
gen 9079
gen 9080
gen 9081
mp 1178 8604 9082
intro 9083
= 169 127
imp 9085 89
all 9086
imp 9087 89
imp 1161 8781
imp 9088 9089
all 9090
all 9091
imp 9092 89
all 9093
imp 9094 89
imp 451 9095
all 9096
spec 9096 5 1825
mp 2772 9098 3024
intro 9099
= 169 420
imp 9101 89
all 9102
imp 9103 89
imp 9104 9089
all 9105
all 9106
imp 9107 89
all 9108
imp 9109 89
imp 1000 9110
imp 9096 9111
all 9112
= 2 17
imp 9114 89
all 9115
imp 9116 89
imp 236 1133
all 9118
all 9119
imp 9120 89
all 9121
imp 9122 89
imp 9117 9123
ind 9096
= 0 244
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 242 9130
imp 9131 89
imp 7519 9132
imp 236 9133
all 9134
all 9135
spec 9121 0 1825
= 169 17
imp 9138 89
all 9139
imp 9140 89
spec 181 5 1825
= 330 0
imp 9143 89
all 9144
imp 9145 89
imp 97 1884
imp 9146 9147
imp 108 1604
imp 3031 9149
all 9150
spec 125 6 1825
spec 9151 0 9152
spec 9148 5 9153
mp 236 9154 1825
spec 97 5 1825
mp 9117 9155 9156
mp 9141 9142 9157
intro 9158
dne 9159
intro 9160
intro 9161
gen 9162
gen 9163
mp 9136 9137 9164
intro 9165
intro 9166
mp 9124 9125 9167
mp 451 1825 1825
= 169 531
imp 9170 89
all 9171
imp 9172 89
imp 1193 1091
imp 9173 9174
all 9175
all 9176
imp 9177 89
all 9178
imp 9179 89
imp 7824 89
all 9181
imp 1161 89
all 9183
imp 9184 89
= 511 244
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 242 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
all 9195
spec 746 252 1825
spec 9196 127 9197
spec 9185 5 9198
imp 7890 8855
imp 752 9200
all 9201
all 9202
imp 9203 89
all 9204
imp 9205 89
* 420 252
s 9207
= 169 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 17
= 5 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
imp 8968 8855
imp 399 9222
all 9223
all 9224
imp 9225 89
imp 9221 9226
imp 9227 89
imp 9228 89
all 9229
= 59 395
imp 9231 89
all 9232
imp 9233 89
imp 1556 9234
imp 308 9235
all 9236
* 531 395
s 9238
= 169 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 17
= 5 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
= 395 1186
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 1184 9257
imp 9258 89
= 112 1186
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 1184 9264
imp 9265 89
imp 9259 9266
imp 510 9267
all 9268
all 9269
imp 9270 89
imp 9252 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 1556 9276
imp 9237 9277
imp 1487 9278
= 59 309
imp 9280 89
all 9281
imp 9282 89
imp 451 9283
imp 308 9284
all 9285
= 5 8410
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 8409 9291
imp 9292 89
= 309 7883
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 7881 9298
imp 9299 89
= 112 7883
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 7881 9305
imp 9306 89
imp 9300 9307
imp 1069 9308
all 9309
all 9310
imp 9311 89
imp 9293 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 1964 9317
imp 9286 9318
imp 1998 9319
all 9320
= 400 1077
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 1075 9326
imp 9327 89
imp 9328 1091
imp 1069 9329
all 9330
all 9331
imp 9332 89
imp 1065 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 451 9338
imp 1058 9339
imp 499 9340
all 9341
all 9342
spec 1107 5 1825
spec 9343 112 9344
spec 9321 17 9345
spec 9279 1 9346
mp 945 9347 1825
imp 2066 9234
imp 308 9349
spec 9350 1 1825
mp 308 9351 1825
= 128 395
imp 9353 89
all 9354
imp 9355 89
imp 3568 108
imp 3743 9357
spec 124 112 3934
spec 9358 252 9359
mp 562 9360 1825
mp 9356 9361 1825
mp 1964 9352 9362
intro 9363
intro 9364
gen 9365
mp 952 9348 9366
= 1999 127
imp 9368 89
all 9369
imp 9370 89
imp 8685 108
imp 8030 9372
spec 124 395 3934
spec 9373 112 9374
* 420 309
s 9376
= 7 9377
imp 9378 89
all 9379
imp 9380 89
* 1 9377
+ 9382 5
= 400 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9381 9388
imp 9389 89
imp 9390 2166
imp 1193 3108
all 9392
= 8 1509
imp 9394 89
all 9395
imp 9396 89
imp 8398 9397
all 9398
all 9399
spec 1112 395 1825
spec 9400 252 9401
spec 9393 17 9402
spec 9391 1 9403
mp 7824 9404 1825
mp 2066 9375 9405
mp 9371 9406 1825
mp 562 9367 9407
imp 7913 9266
imp 5671 9409
all 9410
all 9411
imp 9412 89
all 9413
imp 9414 89
spec 9413 1 1825
= 5 252
imp 9417 89
= 330 309
imp 9419 89
all 9420
imp 9421 89
= 395 8536
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 8535 9427
imp 9428 89
= 127 8536
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 8535 9434
imp 9435 89
imp 9429 9436
imp 9422 9437
= 252 7883
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 7881 9443
imp 9444 89
imp 9300 9445
imp 1445 9446
all 9447
spec 9448 5 1825
spec 9438 1 9449
mp 399 9450 1825
* 329 1509
s 9452
= 7 9453
imp 9454 89
all 9455
imp 9456 89
* 1 9453
+ 9458 5
= 1913 9459
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9457 9464
imp 9465 89
imp 9466 9429
imp 9422 9467
imp 7937 9300
imp 1445 9469
all 9470
spec 9471 5 1825
spec 9468 1 9472
mp 399 9473 1825
mp 7890 9474 1825
mp 8968 9451 9475
intro 9476
spec 8032 252 8033
spec 8039 252 8040
mp 752 9479 1825
mp 3927 9478 9480
mp 9418 9481 1825
mp 399 9477 9482
mp 8855 1825 9483
intro 9484
* 6 400
s 9486
= 169 9487
imp 9488 89
all 9489
imp 9490 89
* 1 9487
+ 9492 17
= 127 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9491 9498
imp 9499 89
subst 4018 5 252 1825 4065
* 748 511
s 9502
= 7 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 5
= 1509 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
* 1933 400
s 9517
= 7 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 5
= 127 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
= 563 9503
imp 9532 89
all 9533
imp 9534 89
+ 9508 127
= 1509 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9542 89
* 1933 1509
s 9544
= 1557 9545
imp 9546 89
all 9547
imp 9548 89
* 1 9545
+ 9550 252
= 1913 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9549 9556
imp 9557 89
= 7 9545
imp 9559 89
all 9560
imp 9561 89
+ 9550 5
= 1913 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9562 9568
imp 9569 89
imp 9570 6432
imp 9558 9571
* 2035 1913
s 9573
= 169 9574
imp 9575 89
all 9576
imp 9577 89
* 1 9574
+ 9579 17
= 2015 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9578 9585
imp 9586 89
= 7 9574
imp 9588 89
all 9589
imp 9590 89
+ 9579 5
= 2015 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9591 9597
imp 9598 89
imp 9599 104
imp 9587 9600
all 9601
* 329 2015
s 9603
= 169 9604
imp 9605 89
all 9606
imp 9607 89
* 1 9604
+ 9609 17
= 2132 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9608 9615
imp 9616 89
= 7 9604
imp 9618 89
all 9619
imp 9620 89
+ 9609 5
= 2132 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 104
imp 9617 9630
all 9631
all 9632
= 2223 664
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 662 9638
imp 9639 89
= 2223 676
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 675 9645
imp 9646 89
imp 9647 104
imp 9640 9648
all 9649
all 9650
all 9651
spec 689 511 1825
spec 9652 400 9653
spec 9633 252 9654
spec 9602 112 9655
spec 9572 1 9656
mp 9543 9657 1825
mp 9516 9658 1825
subst 9531 112 1 9659 1825
intro 9660
* 6 1509
s 9662
= 169 9663
imp 9664 89
all 9665
imp 9666 89
* 1 9663
+ 9668 17
= 1913 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9667 9674
imp 9675 89
= 1 395
refl 252
law 9678
subst 9677 252 5 9501 9679
subst 9676 5 252 9680 1825
mp 9516 9661 9681
subst 9500 252 5 9501 9682
mp 8855 1825 9683
intro 9684
mp 9418 9485 9685
intro 9686
dne 9687
intro 9688
intro 9689
gen 9690
gen 9691
mp 9203 9416 9692
intro 9693
intro 9694
mp 9225 1825 1825
intro 9696
intro 9697
mp 9227 1825 9698
intro 9699
dne 9700
mp 9225 9695 9701
intro 9702
mp 9221 1825 1825
intro 9704
intro 9705
mp 9227 1825 9706
intro 9707
dne 9708
mp 9221 9703 9709
intro 9710
mp 9228 9711 1825
mp 9415 1825 9712
intro 9713
gen 9714
mp 9230 9408 9715
intro 9716
dne 9717
mp 9206 1825 9718
intro 9719
gen 9720
mp 9182 9199 9721
intro 9722
dne 9723
mp 9180 1825 9724
intro 9725
gen 9726
mp 9094 9169 9727
intro 9728
dne 9729
intro 9730
= 25 168
imp 9732 89
all 9733
imp 9734 89
imp 186 108
imp 9735 9736
spec 124 193 3934
spec 9737 17 9738
spec 102 1 1825
mp 102 9739 9740
mp 1000 9741 1825
mp 451 9731 9742
intro 9743
intro 9744
gen 9745
mp 9113 9168 9746
mp 9097 9100 9747
intro 9748
intro 9749
intro 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 1146 9084 9755
intro 9756
mp 248 1825 1825
intro 9758
intro 9759
mp 250 1825 9760
intro 9761
dne 9762
+ 5 243
= 9764 127
spec 3741 243 1825
* 5 658
+ 17 9767
= 9768 1
= 1 252
refl 127
law 9771
subst 9770 127 244 1825 9772
= 25 42
spec 15 5 1825
spec 9774 243 9775
subst 9769 244 127 9773 9776
mp 9765 9766 9777
intro 9778
mp 3743 1825 9779
intro 9780
gen 9781
mp 247 9763 9782
intro 9783
dne 9784
intro 9785
gen 9786
gen 9787
gen 9788
gen 9789
mp 1113 9757 9790
intro 9791
* 6 252
s 9793
* 9794 1
* 9208 17
s 9796
= 9795 9797
imp 9798 89
all 9799
imp 9800 89
imp 6746 9801
all 9802
imp 9803 89
all 9804
imp 204 949
imp 308 9806
all 9807
* 6 395
s 9809
* 9810 1
* 7811 17
s 9812
= 9811 9813
imp 9814 89
all 9815
imp 9816 89
imp 1000 9817
all 9818
imp 9819 89
all 9820
imp 9821 89
imp 9808 9822
imp 945 9823
spec 1017 17 1825
spec 9824 5 9825
mp 499 9826 1825
mp 1058 9827 1825
= 330 9208
imp 9829 89
all 9830
imp 9831 89
+ 9213 112
= 5 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
imp 1161 8855
imp 399 9841
all 9842
all 9843
imp 9844 89
imp 9840 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
* 658 5
s 9851
* 657 252
+ 9853 17
* 9852 9854
+ 252 9855
= 9856 664
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 662 9861
imp 9862 89
* 9239 112
s 9864
* 9238 309
+ 9866 127
* 9865 9867
+ 309 9868
= 9869 1077
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 1075 9874
imp 9875 89
imp 1084 9876
imp 1069 9877
all 9878
all 9879
imp 9880 89
imp 9863 9881
imp 9882 89
s 643
* 237 127
+ 9885 5
* 9884 9886
+ 127 9887
spec 9848 9888 1825
= 25 657
imp 9890 89
all 9891
imp 9892 89
imp 121 8038
spec 175 5 1825
spec 9894 237 9895
= 128 657
imp 9897 89
all 9898
imp 9899 89
= 113 252
imp 9901 89
all 9902
imp 9903 89
imp 3568 121
imp 9904 9905
spec 4805 112 4806
spec 9906 237 9907
mp 2862 9908 1825
+ 7695 1
= 9910 657
imp 9911 89
all 9912
imp 9913 89
= 128 7695
imp 9915 89
all 9916
imp 9917 89
* 51 252
= 1501 9919
imp 9920 89
all 9921
imp 9922 89
+ 9919 1
= 9924 5
imp 9925 89
all 9926
imp 9927 89
imp 9928 3568
imp 9923 9929
= 1897 17
imp 9931 89
all 9932
imp 9933 89
imp 108 3931
imp 9934 9935
all 9936
spec 125 112 1825
spec 9937 7672 9938
spec 9930 237 9939
= 112 7672
imp 6432 3568
spec 110 112 1825
spec 9942 7672 9943
= 1 7695
spec 56 112 1825
refl 7672
law 9947
subst 9945 7672 112 9946 9948
mp 9941 9944 9949
mp 9918 9940 9950
= 304 420
imp 9952 89
all 9953
imp 9954 89
= 9924 421
imp 9956 89
all 9957
imp 9958 89
imp 3568 9959
imp 9955 9960
= 304 531
imp 9962 89
all 9963
imp 9964 89
+ 7710 1
= 9966 532
imp 9967 89
all 9968
imp 9969 89
imp 108 9970
imp 9965 9971
all 9972
= 9966 148
imp 9974 89
all 9975
imp 9976 89
imp 108 9977
imp 499 9978
all 9979
all 9980
spec 157 51 1825
spec 9981 168 9982
spec 9973 112 9983
spec 9961 112 9984
spec 483 17 1825
mp 6999 9985 9986
spec 92 112 1825
mp 3940 9987 9988
mp 9914 9951 9989
mp 9900 9909 9990
mp 9893 9896 9991
mp 662 1825 9992
* 1 9886
+ 9994 127
* 9995 238
+ 9996 5
= 9888 9997
spec 9858 9995 1825
s 1032
* 10000 9854
+ 252 10001
* 1 9854
+ 10003 252
* 10004 658
+ 10005 17
= 10002 10006
* 9208 1
s 10008
* 9207 395
+ 10010 5
* 10009 10011
+ 395 10012
* 1 10011
+ 10014 395
* 10015 9208
+ 10016 5
= 10013 10017
all 10018
* 9239 1
s 10020
* 9238 17
+ 10022 5
* 10021 10023
+ 17 10024
* 1 10023
+ 10026 17
* 10027 9239
+ 10028 5
= 10025 10029
all 10030
all 10031
spec 1030 237 1825
spec 10032 127 10033
spec 10019 5 10034
spec 10007 1 10035
mp 9998 9999 10036
intro 10037
mp 9860 9993 10038
intro 10039
mp 9863 1825 10040
* 1071 1
= 10042 9868
imp 10043 89
all 10044
imp 10045 89
* 8373 1
= 10047 5
imp 10048 89
all 10049
imp 10050 89
+ 400 5
= 10052 8410
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 8409 10057
imp 10058 89
imp 10051 10059
imp 8417 10060
+ 10010 112
* 9797 10062
= 169 8419
imp 10064 89
all 10065
imp 10066 89
+ 8424 17
= 511 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
* 8419 1
= 10076 5
imp 10077 89
all 10078
imp 10079 89
+ 511 5
= 10081 10068
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10067 10086
imp 10087 89
imp 10080 10088
imp 10075 10089
all 10090
= 169 8976
imp 10092 89
all 10093
imp 10094 89
+ 8981 17
= 1509 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10095 10101
imp 10102 89
* 8976 1
= 10104 5
imp 10105 89
all 10106
imp 10107 89
+ 1509 5
= 10109 10096
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10095 10114
imp 10115 89
imp 10108 10116
imp 10103 10117
all 10118
all 10119
= 1913 664
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 662 10125
imp 10126 89
+ 1913 5
= 10128 664
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 662 10133
imp 10134 89
imp 1036 10135
imp 10127 10136
all 10137
all 10138
all 10139
spec 1050 395 1825
spec 10140 252 10141
spec 10120 5 10142
spec 10091 1 10143
spec 10061 10063 10144
mp 1084 10145 1825
= 10042 9865
imp 10147 89
all 10148
imp 10149 89
* 748 309
s 10151
* 10152 127
s 10153
= 10047 10154
imp 10155 89
all 10156
imp 10157 89
* 10154 5
= 10047 10159
imp 10160 89
all 10161
imp 10162 89
imp 10158 10163
= 10076 17
imp 10165 89
all 10166
imp 10167 89
= 10076 69
imp 10169 89
all 10170
imp 10171 89
imp 10168 10172
all 10173
spec 893 9794 1825
spec 10174 9797 10175
spec 10164 10062 10176
* 6 309
s 10178
* 10179 1
= 10180 10154
imp 10181 89
all 10182
imp 10183 89
imp 4675 10184
spec 10185 5 1825
mp 1069 10186 1825
mp 10150 10177 10187
mp 10046 10146 10188
intro 10189
intro 10190
gen 10191
gen 10192
mp 9880 10041 10193
intro 10194
mp 9883 9889 10195
intro 10196
mp 9850 1825 10197
intro 10198
gen 10199
mp 9805 9828 10200
intro 10201
dne 10202
intro 10203
intro 10204
intro 10205
gen 10206
gen 10207
gen 10208
gen 10209
mp 1108 9792 10210
intro 10211
mp 662 1825 1825
intro 10213
intro 10214
mp 670 1825 10215
intro 10216
dne 10217
mp 662 1825 10218
mp 668 1825 1825
intro 10220
intro 10221
mp 670 1825 10222
intro 10223
dne 10224
+ 395 17
= 10226 9833
imp 10227 89
all 10228
imp 10229 89
= 10008 17
imp 10231 89
all 10232
+ 309 112
+ 9244 127
= 10234 10235
imp 10236 89
all 10237
imp 10238 89
* 8 9208
+ 10240 112
= 10226 10241
spec 10237 8 1825
* 18 9239
+ 10244 127
= 5926 10245
* 5 9208
+ 10247 112
= 1 309
refl 395
law 10250
subst 10249 395 10248 1825 10251
* 17 9239
+ 10253 127
+ 10254 1
= 10255 10245
* 9239 5
= 1 10257
refl 10008
law 10259
subst 10258 10008 17 1825 10260
subst 6435 17 10008 10261 6443
+ 10254 10257
= 10263 1
* 127 252
* 1 10265
* 5 10265
+ 253 112
+ 10267 10268
+ 5 10269
+ 4260 10270
+ 10266 10271
+ 1 10272
= 1 10245
= 10245 1
+ 10267 253
+ 5 10276
+ 4260 10277
+ 10266 10278
+ 1 10279
+ 10280 112
* 252 395
* 5 10282
* 17 10282
+ 10284 6433
+ 17 10285
+ 691 10286
+ 10283 10287
+ 5 10288
+ 10289 127
= 10290 1
+ 10279 112
+ 1 10292
+ 10288 127
+ 5 10294
= 10295 8
= 10294 1
+ 10278 112
+ 10266 10298
+ 10287 127
+ 10283 10300
+ 10283 1
= 10301 10302
= 10300 1
+ 10277 112
+ 4260 10305
+ 10286 127
+ 691 10307
= 10308 4236
= 10307 1
+ 10276 112
+ 5 10311
+ 10285 127
+ 17 10313
= 10314 25
+ 10285 1
+ 6433 1
+ 10284 10317
= 10316 10318
* 395 309
* 112 10320
+ 10321 5
+ 10322 1
+ 10321 8
= 10323 10324
all 10325
spec 23 10267 1825
spec 10326 253 10327
spec 10319 112 10328
refl 10312
law 10330
subst 10315 10311 10269 10329 10331
+ 10286 1
+ 17 10316
= 10333 10334
+ 112 8
= 159 10336
all 10337
spec 23 5 1825
spec 10338 10276 10339
spec 10335 112 10340
subst 10310 10312 10270 10332 10341
refl 10306
law 10343
subst 10309 10305 10270 10342 10344
+ 10287 1
+ 691 10333
= 10346 10347
+ 4241 5
+ 10349 1
+ 4241 8
= 10350 10351
all 10352
spec 23 4260 1825
spec 10353 10277 10354
spec 10348 112 10355
subst 10304 10306 10271 10345 10356
refl 10299
law 10358
subst 10303 10298 10271 10357 10359
+ 10288 1
+ 10283 10346
= 10361 10362
* 17 10320
+ 10364 5
+ 10365 1
+ 10364 8
= 10366 10367
all 10368
spec 23 10266 1825
spec 10369 10278 10370
spec 10363 112 10371
subst 10297 10299 10272 10360 10372
refl 10293
law 10374
subst 10296 10292 10272 10373 10375
+ 10289 1
+ 5 10361
= 10377 10378
spec 23 1 1825
spec 22 10279 10380
spec 10379 112 10381
subst 10291 10293 10273 10376 10382
= 10245 2476
= 10244 1
+ 10265 252
+ 51 10386
* 13 10387
+ 5 17
+ 10282 395
+ 51 10390
* 10389 10391
= 10392 1
+ 10266 4260
+ 1 10394
+ 10395 10277
+ 10283 691
+ 5 10397
+ 10398 10286
= 10399 1
+ 10394 10277
+ 1 10401
+ 10397 10286
+ 5 10403
= 10404 8
+ 10397 1
+ 10283 4236
= 10406 10407
spec 10369 4260 10370
spec 10408 10277 10409
refl 10402
law 10411
subst 10405 10401 10279 10410 10412
+ 10398 1
+ 5 10406
= 10414 10415
spec 22 10394 10380
spec 10416 10277 10417
subst 10400 10402 10280 10413 10418
* 1 10387
* 5 10387
+ 10420 10421
* 5 10391
* 17 10391
+ 10423 10424
= 10425 1
+ 10395 10421
+ 10398 10424
= 10428 10414
= 10424 1
* 5 51
* 5 10386
+ 10431 10432
* 17 51
* 17 10390
+ 10434 10435
= 10436 1
+ 5 10432
+ 17 10435
= 10439 25
+ 10282 1
* 17 10441
+ 10284 70
= 10442 10443
* 112 8
+ 148 882
= 10445 10446
all 10447
spec 74 5 1825
spec 10448 10265 10449
spec 10444 252 10450
refl 10438
law 10452
subst 10440 10432 10276 10451 10453
+ 1 10435
= 10436 10455
refl 10433
law 10457
subst 10456 10431 5 5618 10458
subst 10437 10438 10277 10454 10459
* 17 304
+ 10434 70
= 10461 10462
spec 10448 51 10449
spec 10463 10386 10464
subst 10430 10433 10277 10460 10465
refl 10427
law 10467
subst 10429 10421 10277 10466 10468
+ 1 10424
= 10425 10470
= 10423 1
* 1 10386
+ 52 10473
* 5 10390
+ 10431 10475
= 10476 1
+ 1 10473
+ 5 10475
= 10479 8
* 5 10441
+ 10283 59
= 10481 10482
spec 74 1 1825
spec 73 10265 10484
spec 10483 252 10485
refl 10478
law 10487
subst 10480 10473 10394 10486 10488
+ 1 10475
= 10476 10490
spec 53 1 1825
refl 10474
law 10493
subst 10491 52 1 10492 10494
subst 10477 10478 10395 10489 10495
* 5 304
+ 10431 59
= 10497 10498
spec 73 51 10484
spec 10499 10386 10500
subst 10472 10474 10395 10496 10501
refl 10422
law 10503
subst 10471 10420 10395 10502 10504
subst 10426 10427 10396 10469 10505
* 10389 1
+ 59 70
= 10507 10508
spec 80 1 1825
spec 79 5 10510
spec 10509 10387 10511
subst 10393 10422 10396 10506 10512
subst 10393 10396 10280 10419 10513
* 13 9208
* 10389 9239
= 10516 10507
= 9239 1
+ 10386 51
+ 10390 51
= 10520 1
+ 51 252
+ 10265 10522
+ 10282 304
+ 51 10441
= 10524 10525
+ 10320 8
+ 10320 1
+ 5 10528
= 10527 10529
all 10530
spec 34 10265 1825
spec 10531 51 10532
spec 10526 252 10533
+ 10265 2335
+ 10282 2384
= 10536 10441
+ 1 395
= 1897 10538
spec 15 252 1825
spec 10539 51 10540
refl 10535
law 10542
subst 10537 2335 10522 10541 10543
+ 10390 1
+ 10282 1897
= 10545 10546
+ 10320 5
+ 10548 1
= 10549 10527
all 10550
spec 23 10265 1825
spec 10551 252 10552
spec 10547 51 10553
subst 10521 10535 10523 10544 10554
subst 10521 10523 10387 10534 10555
s 10386
= 1 10520
+ 10386 0
s 10559
+ 10390 0
s 10561
= 10562 193
add0 10386
law 10564
refl 10560
law 10566
subst 10563 10559 10386 10565 10567
addS 10386 0
law 10569
subst 10521 10560 10557 10568 10570
refl 10519
law 10572
subst 10558 10519 10557 10571 10573
= 9239 193
= 9238 1
* 2997 252
* 10522 395
= 10578 1
+ 252 10265
spec 10539 10265 10540
+ 9919 10265
* 51 395
+ 10583 10282
+ 1 10282
= 10584 10585
spec 56 252 1825
refl 10582
law 10588
subst 10586 9919 252 10587 10589
* 10522 1
+ 55 5097
= 10591 10592
+ 51 5
* 10594 1
+ 55 59
= 10595 10596
all 10597
spec 80 51 1825
spec 10598 127 10599
spec 10593 252 10600
subst 10579 10582 10580 10590 10601
subst 10579 10580 10386 10581 10602
= 9238 5703
refl 9207
law 10605
subst 10604 420 2997 3018 10606
subst 10576 10577 10386 10603 10607
refl 9208
law 10609
subst 10575 9207 10386 10608 10610
subst 10518 10557 10519 10574 10611
subst 10518 10519 10387 10556 10612
refl 10515
law 10614
subst 10517 9208 10387 10613 10615
= 10244 9244
spec 9774 1 9775
refl 10240
law 10619
subst 10617 8 13 10618 10620
subst 10385 10515 10388 10616 10621
subst 10385 10388 10280 10514 10622
refl 10241
law 10624
subst 10384 10240 10280 10623 10625
subst 10275 10281 10273 10383 10626
subst 10274 10241 10273 10627 10625
+ 10270 10395
+ 6433 127
+ 10284 10630
+ 17 10631
+ 10632 10398
= 10633 1
+ 4260 10269
+ 10266 10635
+ 1 10636
+ 5 10637
+ 691 10631
+ 10283 10639
+ 5 10640
+ 17 10641
= 10642 1
+ 5 10636
+ 1 10644
+ 17 10640
+ 5 10646
= 10647 8
= 10646 1
+ 5 10635
+ 10266 10650
+ 17 10639
+ 10283 10652
= 10653 10302
+ 17 4236
+ 691 25
= 10655 10656
+ 5 113
= 10336 10658
all 10659
spec 34 5 1825
spec 10660 4260 10661
spec 10657 10269 10662
refl 10651
law 10664
subst 10654 10650 10271 10663 10665
+ 17 10302
+ 10283 25
= 10667 10668
spec 10660 10266 10661
spec 10669 10635 10670
subst 10649 10651 10272 10666 10671
refl 10645
law 10673
subst 10648 10644 10272 10672 10674
spec 10660 1 10661
spec 32 10636 10676
subst 10643 10645 10273 10675 10677
+ 10269 10395
+ 5 10679
+ 10631 10398
+ 17 10681
= 10682 25
= 10681 1
+ 4260 10268
+ 10266 10685
+ 1 10686
+ 10267 10687
+ 691 10630
+ 10283 10689
+ 5 10690
+ 10284 10691
= 10692 1
+ 10267 10686
+ 1 10694
+ 10284 10690
+ 5 10696
= 10697 8
= 10696 1
+ 10267 10685
+ 10266 10700
+ 10284 10689
+ 10283 10702
= 10703 10302
+ 10284 4236
+ 10284 1
+ 691 10706
= 10705 10707
+ 10321 1
+ 5 10709
= 10324 10710
all 10711
spec 34 10267 1825
spec 10712 4260 10713
spec 10708 10268 10714
refl 10701
law 10716
subst 10704 10700 10635 10715 10717
+ 10284 10302
+ 10283 10706
= 10719 10720
spec 10712 10266 10713
spec 10721 10685 10722
subst 10699 10701 10636 10718 10723
refl 10695
law 10725
subst 10698 10694 10636 10724 10726
+ 10284 8
+ 5 10706
= 10728 10729
spec 10712 1 10713
spec 10730 10686 10731
subst 10693 10695 10637 10727 10732
+ 10268 10395
+ 10267 10734
+ 10630 10398
+ 10284 10736
= 10737 10706
= 10736 1
+ 4260 112
+ 10266 10740
+ 1 10741
+ 253 10742
+ 691 127
+ 10283 10744
+ 5 10745
+ 6433 10746
= 10747 1
+ 253 10741
+ 1 10749
+ 6433 10745
+ 5 10751
= 10752 8
= 10751 1
+ 253 10740
+ 10266 10755
+ 6433 10744
+ 10283 10757
= 10758 10302
+ 6433 4236
+ 691 10317
= 10760 10761
+ 6662 8
+ 6662 1
+ 5 10764
= 10763 10765
all 10766
spec 34 253 1825
spec 10767 4260 10768
spec 10762 112 10769
refl 10756
law 10771
subst 10759 10755 10685 10770 10772
+ 6433 10302
+ 10283 10317
= 10774 10775
spec 10767 10266 10768
spec 10776 10740 10777
subst 10754 10756 10686 10773 10778
refl 10750
law 10780
subst 10753 10749 10686 10779 10781
+ 6433 8
+ 5 10317
= 10783 10784
spec 10767 1 10768
spec 10785 10741 10786
subst 10748 10750 10687 10782 10787
+ 112 10395
+ 253 10789
+ 127 10398
+ 6433 10791
= 10792 10317
= 10791 1
+ 112 10394
+ 1 10795
+ 127 10397
+ 5 10797
= 10798 8
= 10797 1
+ 112 4260
+ 10266 10801
+ 127 691
+ 10283 10803
= 10804 10302
spec 2477 4260 2478
refl 10802
law 10807
subst 10805 10801 10740 10806 10808
+ 127 10302
+ 10283 128
= 10810 10811
+ 252 8
+ 5 1501
= 10813 10814
all 10815
spec 34 112 1825
spec 10816 10266 10817
spec 10812 4260 10818
subst 10800 10802 10741 10809 10819
refl 10796
law 10821
subst 10799 10795 10741 10820 10822
spec 10816 1 10817
spec 5957 10394 10824
subst 10794 10796 10742 10823 10825
refl 10790
law 10827
subst 10793 10789 10742 10826 10828
+ 10630 1
+ 6433 128
= 10830 10831
+ 6662 5
+ 10833 1
= 10834 10763
all 10835
spec 23 253 1825
spec 10836 112 10837
spec 10832 10395 10838
subst 10739 10790 10743 10829 10839
subst 10739 10743 10687 10788 10840
refl 10735
law 10842
subst 10738 10734 10687 10841 10843
+ 10631 1
+ 10284 10830
= 10845 10846
spec 10326 10268 10327
spec 10847 10395 10848
subst 10684 10735 10688 10844 10849
subst 10684 10688 10637 10733 10850
refl 10680
law 10852
subst 10683 10679 10637 10851 10853
+ 10632 1
+ 17 10845
= 10855 10856
spec 10338 10269 10339
spec 10857 10395 10858
subst 10634 10680 10638 10854 10859
subst 10634 10638 10273 10678 10860
+ 10270 10008
+ 10632 10257
= 10863 10855
= 10257 1
* 10387 1
* 10391 5
= 10867 1
* 10386 1
+ 55 10869
* 10390 5
+ 218 10871
= 10872 1
+ 1 10869
+ 5 10871
= 10875 8
= 10871 1
* 10265 1
+ 10878 5097
* 10282 5
* 395 5
+ 10880 10881
= 10882 1
+ 10266 5097
+ 10283 10881
= 10885 10302
* 395 1
= 10887 5703
spec 66 252 1825
spec 10888 1 10889
refl 10884
law 10891
subst 10886 5097 4260 10890 10892
+ 1 10881
= 10882 10894
= 10880 1
* 127 4260
* 252 691
= 10898 1
* 5837 252
* 253 1
* 5 5097
= 10901 10902
spec 85 127 5833
spec 10903 252 10904
* 5092 252
* 5848 395
= 10907 5703
= 5097 4260
spec 66 127 1825
spec 10909 1 10910
refl 10906
law 10912
subst 10908 5092 5837 10911 10913
= 1 10907
* 10881 1
* 395 59
= 10916 10917
all 10918
spec 86 127 1825
spec 10919 1 10920
spec 5851 252 10921
subst 10915 10906 10897 10922 10913
subst 10899 10906 10900 10914 10923
subst 10899 10900 10266 10905 10924
* 127 5097
* 252 10881
= 10927 5097
refl 10926
law 10929
subst 10928 5097 4260 10890 10930
* 10282 1
* 252 10887
= 10932 10933
spec 10919 252 10920
spec 10934 1 10935
subst 10896 10926 10897 10931 10936
subst 10896 10897 10266 10925 10937
refl 10879
law 10939
subst 10895 10878 10266 10938 10940
subst 10883 10884 10394 10893 10941
* 10390 1
+ 10932 10887
= 10943 10944
* 10548 1
* 10320 1
+ 10947 59
= 10946 10948
all 10949
spec 80 10265 1825
spec 10950 252 10951
spec 10945 1 10952
subst 10877 10879 10394 10942 10953
refl 10874
law 10955
subst 10876 10869 10394 10954 10956
+ 1 10871
= 10872 10958
spec 56 1 1825
refl 10870
law 10961
subst 10959 55 1 10960 10962
subst 10873 10874 10395 10957 10963
* 10391 1
+ 55 10943
= 10965 10966
spec 10598 10386 10599
spec 10967 1 10968
subst 10868 10870 10395 10964 10969
= 10257 64
subst 10971 9208 10387 10613 10260
subst 10865 10866 10395 10970 10972
refl 10862
law 10974
subst 10864 10008 10395 10973 10975
+ 1 10257
= 10263 10977
= 10254 1
= 10254 2476
= 10253 1
= 10253 70
refl 10247
law 10983
subst 10982 9208 10387 10613 10984
subst 10981 10421 10277 10466 10985
refl 10248
law 10987
subst 10980 10247 10277 10986 10988
subst 10979 10305 10270 10342 10989
+ 10248 10008
refl 10991
law 10992
subst 10978 10248 10270 10990 10993
subst 10264 10862 10629 10976 10994
subst 10264 10629 10273 10861 10995
subst 10264 10273 10241 10628 10996
subst 10256 10008 17 10262 10997
subst 10246 10248 395 10252 10998
mp 10242 10243 10999
intro 11000
mp 10239 1825 11001
intro 11002
gen 11003
mp 10233 1825 11004
intro 11005
dne 11006
mp 10230 1825 11007
intro 11008
gen 11009
mp 667 10225 11010
intro 11011
dne 11012
mp 1041 10219 11013
intro 11014
intro 11015
intro 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
mp 1051 10212 11022
intro 11023
+ 5541 17
* 422 11025
+ 112 11026
= 11027 1
* 1 355
* 17 112
* 1 11030
* 112 112
* 17 11032
* 1 11033
+ 17 11030
+ 5 11035
+ 11034 11036
+ 11031 11037
+ 11029 11038
+ 64 11039
* 5 11025
+ 11041 112
* 11042 420
+ 11043 17
= 1 11044
= 11044 1
+ 11034 11035
+ 11031 11047
+ 11029 11048
+ 64 11049
+ 11050 5
* 5 7545
* 112 127
* 5 11053
* 127 127
* 112 11055
* 5 11056
+ 112 11053
+ 11057 11058
+ 11054 11059
+ 11052 11060
+ 1307 11061
+ 11062 17
= 11063 1
+ 11049 5
+ 64 11065
+ 11061 17
+ 1307 11067
+ 1307 1
= 11068 11069
= 11067 1
+ 11048 5
+ 11029 11072
+ 11060 17
+ 11052 11074
+ 11052 1
= 11075 11076
= 11074 1
+ 11047 5
+ 11031 11079
+ 11059 17
+ 11054 11081
+ 11054 1
= 11082 11083
= 11081 1
+ 11035 5
+ 11034 11086
+ 11058 17
+ 11057 11088
+ 11057 1
= 11089 11090
= 11088 1
+ 5 11030
+ 17 11093
+ 112 25
+ 17 113
= 11095 11096
spec 5958 5 5959
spec 11097 11030 11098
+ 11030 5
+ 17 11100
+ 11053 17
+ 112 11102
= 11103 113
+ 11053 1
+ 1 11053
= 11105 11106
spec 15 11030 1825
spec 11107 5 11108
refl 11101
law 11110
subst 11104 11100 11093 11109 11111
+ 11058 1
+ 112 11105
= 11113 11114
spec 5974 11030 5975
spec 11115 5 11116
subst 11092 11101 11094 11112 11117
subst 11092 11094 11036 11099 11118
refl 11087
law 11120
subst 11091 11086 11036 11119 11121
+ 11059 1
+ 11057 11113
= 11123 11124
* 252 252
* 127 11126
* 17 11127
+ 11128 5
+ 11129 1
+ 11128 8
= 11130 11131
all 11132
spec 23 11034 1825
spec 11133 11035 11134
spec 11125 5 11135
subst 11085 11087 11037 11122 11136
refl 11080
law 11138
subst 11084 11079 11037 11137 11139
+ 11060 1
+ 11054 11123
= 11141 11142
* 17 10265
+ 11144 5
+ 11145 1
+ 11144 8
= 11146 11147
all 11148
spec 23 11031 1825
spec 11149 11047 11150
spec 11143 5 11151
subst 11078 11080 11038 11140 11152
refl 11073
law 11154
subst 11077 11072 11038 11153 11155
+ 11061 1
+ 11052 11141
= 11157 11158
* 17 1219
+ 11160 5
+ 11161 1
+ 11160 8
= 11162 11163
all 11164
spec 23 11029 1825
spec 11165 11048 11166
spec 11159 5 11167
subst 11071 11073 11039 11156 11168
refl 11066
law 11170
subst 11070 11065 11039 11169 11171
+ 11062 1
+ 1307 11157
= 11173 11174
+ 11100 1
+ 11030 8
= 11176 11177
all 11178
spec 23 64 1825
spec 11179 11049 11180
spec 11175 5 11181
subst 11064 11066 11040 11172 11182
= 11044 42
= 11043 1
+ 11031 17
+ 64 11186
* 11187 2475
+ 11054 112
+ 1307 11189
* 11190 2997
= 11191 1
+ 64 11029
+ 11193 11048
+ 1307 11052
+ 11195 1
+ 1307 11076
= 11196 11197
spec 11179 11029 11180
spec 11198 11048 11199
* 64 2475
* 11186 2475
+ 11201 11202
* 1307 2997
* 11189 2997
+ 11204 11205
= 11206 1
+ 11193 11202
+ 11195 11205
= 11209 11196
= 11205 1
+ 11031 11034
+ 11212 11035
+ 11054 11057
+ 11214 1
+ 11054 11090
= 11215 11216
spec 11149 11034 11150
spec 11217 11035 11218
* 11031 2475
* 17 2475
+ 11220 11221
* 11054 2997
* 112 2997
+ 11223 11224
= 11225 1
+ 11212 11221
+ 11214 11224
= 11228 11215
= 11224 1
+ 10434 11030
* 112 51
+ 11232 11053
= 11233 11106
spec 53 17 1825
refl 11231
law 11236
subst 11234 10434 17 11235 11237
* 112 304
+ 11232 882
= 11239 11240
* 127 8
+ 5167 5092
= 11242 11243
all 11244
spec 74 17 1825
spec 11245 51 11246
spec 11241 112 11247
subst 11230 11231 11035 11238 11248
refl 11227
law 11250
subst 11229 11221 11035 11249 11251
+ 1 11224
= 11225 11253
= 11223 1
* 11031 51
* 11031 112
+ 11256 11257
* 11054 51
* 11054 127
+ 11259 11260
= 11261 1
+ 11031 11257
+ 11054 11260
= 11264 11083
= 11260 1
* 11030 112
* 1 11267
* 11053 127
* 5 11269
= 11270 59
* 11053 1
* 112 5092
= 11272 11273
all 5847
spec 86 17 1825
spec 11275 112 11276
spec 11274 112 11277
refl 11268
law 11279
subst 11271 11267 11033 11278 11280
* 11054 1
* 5 11272
= 11282 11283
spec 85 11030 5833
spec 11284 112 11285
subst 11266 11268 11034 11281 11286
refl 11263
law 11288
subst 11265 11257 11034 11287 11289
+ 1 11260
= 11261 11291
spec 53 11031 1825
refl 11258
law 11294
subst 11292 11256 11031 11293 11295
subst 11262 11263 11212 11290 11296
* 11054 304
+ 11259 11282
= 11298 11299
* 11144 8
* 11144 5
* 11144 1
+ 11302 11303
= 11301 11304
all 11305
spec 74 11031 1825
spec 11306 51 11307
spec 11300 112 11308
subst 11255 11258 11212 11297 11309
refl 11222
law 11311
subst 11254 11220 11212 11310 11312
subst 11226 11227 11213 11252 11313
* 11189 1
+ 11282 882
= 11315 11316
* 11145 1
+ 11303 59
= 11318 11319
all 11320
spec 80 11031 1825
spec 11321 17 11322
spec 11317 2475 11323
subst 11211 11222 11213 11314 11324
subst 11211 11213 11048 11219 11325
refl 11208
law 11327
subst 11210 11202 11048 11326 11328
+ 1 11205
= 11206 11330
= 11204 1
* 64 51
* 64 112
+ 11333 11334
* 1307 51
* 1307 127
+ 11336 11337
= 11338 1
+ 64 11334
+ 1307 11337
= 11341 11069
* 1307 1
* 5 70
= 11343 11344
spec 85 5 5833
spec 11345 112 11346
refl 11340
law 11348
subst 11342 11334 11029 11347 11349
+ 1 11337
= 11338 11351
spec 53 64 1825
refl 11335
law 11354
subst 11352 11333 64 11353 11355
subst 11339 11340 11193 11350 11356
* 1307 304
+ 11336 11343
= 11358 11359
* 11030 8
* 11030 5
* 11030 1
+ 11362 11363
= 11361 11364
all 11365
spec 74 64 1825
spec 11366 51 11367
spec 11360 112 11368
subst 11332 11335 11193 11357 11369
refl 11203
law 11371
subst 11331 11201 11193 11370 11372
subst 11207 11208 11194 11329 11373
* 11190 1
+ 11343 11315
= 11375 11376
* 11100 1
+ 11363 59
= 11378 11379
all 11380
spec 80 64 1825
spec 11381 11186 11382
spec 11377 2475 11383
subst 11192 11203 11194 11374 11384
subst 11192 11194 11050 11200 11385
* 11187 329
* 11190 420
= 11388 11375
refl 11387
law 11390
subst 11389 329 2475 2498 11391
* 1 420
= 11043 11393
= 11042 1
+ 64 11031
+ 11396 17
+ 1307 11054
+ 11398 1
+ 1307 11083
= 11399 11400
spec 11179 11031 11180
spec 11401 17 11402
= 11042 5926
= 11041 1
* 1 11093
* 5 25
+ 1307 59
= 11407 11408
spec 73 5 10484
spec 11409 11030 11410
= 11041 59
= 11025 1
= 11025 42
spec 5838 17 5839
refl 1020
law 11416
subst 11414 934 11030 11415 11417
subst 11413 11100 11093 11109 11418
refl 1023
law 11420
subst 11412 1020 11093 11419 11421
subst 11405 11406 11396 11411 11422
refl 1024
law 11424
subst 11404 1023 11396 11423 11425
subst 11395 11397 11187 11403 11426
refl 1025
law 11428
subst 11394 1024 11187 11427 11429
subst 11185 11387 11188 11392 11430
subst 11185 11188 11050 11386 11431
refl 1026
law 11433
subst 11184 1025 11050 11432 11434
subst 11046 11051 11040 11183 11435
subst 11045 1026 11040 11436 11434
+ 11034 11093
+ 11031 11438
+ 11029 11439
+ 64 11440
+ 17 11441
+ 17 11053
+ 11057 11443
+ 11054 11444
+ 11052 11445
+ 1307 11446
+ 112 11447
= 11448 1
+ 17 11440
+ 64 11450
+ 112 11446
+ 1307 11452
= 11453 11069
= 11452 1
+ 17 11439
+ 11029 11456
+ 112 11445
+ 11052 11458
= 11459 11076
= 11458 1
+ 17 11438
+ 11031 11462
+ 112 11444
+ 11054 11464
= 11465 11083
= 11464 1
+ 11034 11094
+ 112 11443
+ 11057 11469
= 11470 11090
refl 11468
law 11472
subst 11471 11094 11036 11099 11473
+ 112 11090
+ 11057 113
= 11475 11476
spec 5958 11034 5959
spec 11477 11093 11478
subst 11467 11468 11037 11474 11479
refl 11463
law 11481
subst 11466 11462 11037 11480 11482
+ 112 11083
+ 11054 113
= 11484 11485
spec 5958 11031 5959
spec 11486 11438 11487
subst 11461 11463 11038 11483 11488
refl 11457
law 11490
subst 11460 11456 11038 11489 11491
+ 112 11076
+ 11052 113
= 11493 11494
spec 5958 11029 5959
spec 11495 11439 11496
subst 11455 11457 11039 11492 11497
refl 11451
law 11499
subst 11454 11450 11039 11498 11500
+ 112 11069
+ 1307 113
= 11502 11503
spec 5958 64 5959
spec 11504 11440 11505
subst 11449 11451 11040 11501 11506
= 11027 113
= 11026 1
+ 1 798
+ 51 11510
* 11511 11093
+ 5 452
+ 51 11513
* 11514 11443
= 11515 1
+ 11029 11212
+ 64 11517
+ 11093 11518
+ 11052 11214
+ 1307 11520
+ 11443 11521
= 11522 1
+ 11034 11030
+ 11031 11524
+ 11029 11525
+ 64 11526
+ 5 11527
+ 11057 11053
+ 11054 11529
+ 11052 11530
+ 1307 11531
+ 17 11532
= 11533 1
+ 5 11526
+ 64 11535
+ 17 11531
+ 1307 11537
= 11538 11069
= 11537 1
+ 5 11525
+ 11029 11541
+ 17 11530
+ 11052 11543
= 11544 11076
= 11543 1
+ 5 11524
+ 11031 11547
+ 17 11529
+ 11054 11549
= 11550 11083
+ 17 11090
+ 11057 25
= 11552 11553
spec 10660 11034 10661
spec 11554 11030 11555
refl 11548
law 11557
subst 11551 11547 11438 11556 11558
+ 17 11083
+ 11054 25
= 11560 11561
spec 10660 11031 10661
spec 11562 11524 11563
subst 11546 11548 11439 11559 11564
refl 11542
law 11566
subst 11545 11541 11439 11565 11567
+ 17 11076
+ 11052 25
= 11569 11570
spec 10660 11029 10661
spec 11571 11525 11572
subst 11540 11542 11440 11568 11573
refl 11536
law 11575
subst 11539 11535 11440 11574 11576
+ 17 11069
+ 1307 25
= 11578 11579
spec 10660 64 10661
spec 11580 11526 11581
subst 11534 11536 11441 11577 11582
+ 11030 11518
+ 5 11584
+ 11053 11521
+ 17 11586
= 11587 25
= 11586 1
+ 11030 11517
+ 64 11590
+ 11053 11520
+ 1307 11592
= 11593 11069
= 11592 1
+ 11030 11212
+ 11029 11596
+ 11053 11214
+ 11052 11598
= 11599 11076
= 11598 1
+ 11030 11034
+ 11031 11602
+ 11053 11057
+ 11054 11604
= 11605 11083
spec 11107 11034 11108
refl 11603
law 11608
subst 11606 11602 11524 11607 11609
+ 11053 11083
+ 11054 11105
= 11611 11612
+ 10265 8
+ 10265 1
+ 5 11615
= 11614 11616
all 11617
spec 34 11030 1825
spec 11618 11031 11619
spec 11613 11034 11620
subst 11601 11603 11525 11610 11621
refl 11597
law 11623
subst 11600 11596 11525 11622 11624
+ 11053 11076
+ 11052 11105
= 11626 11627
spec 11618 11029 11619
spec 11628 11212 11629
subst 11595 11597 11526 11625 11630
refl 11591
law 11632
subst 11594 11590 11526 11631 11633
+ 11053 11069
+ 1307 11105
= 11635 11636
spec 11618 64 11619
spec 11637 11517 11638
subst 11589 11591 11527 11634 11639
refl 11585
law 11641
subst 11588 11584 11527 11640 11642
+ 11443 1
+ 17 11105
= 11644 11645
spec 10338 11030 10339
spec 11646 11518 11647
subst 11523 11585 11528 11643 11648
subst 11523 11528 11441 11583 11649
* 51 11093
* 11510 11093
+ 11651 11652
* 51 11443
* 11513 11443
+ 11654 11655
= 11656 1
+ 11093 11652
+ 11443 11655
= 11659 11644
= 11655 1
+ 11029 11034
+ 11396 11662
+ 11052 11057
+ 11398 11664
= 11665 1
+ 11031 11662
+ 64 11667
+ 11054 11664
+ 1307 11669
= 11670 11069
+ 11054 11076
+ 11052 11083
= 11672 11673
+ 11144 1
+ 5 11675
= 11147 11676
all 11677
spec 34 11031 1825
spec 11678 11029 11679
spec 11674 11034 11680
refl 11668
law 11682
subst 11671 11667 11517 11681 11683
spec 11401 11662 11402
subst 11666 11668 11518 11684 11685
* 798 11093
+ 11406 11687
* 5 11443
* 452 11443
+ 11689 11690
= 11691 1
+ 11396 11687
+ 11398 11690
= 11694 11399
= 11690 1
* 798 5
* 798 11030
+ 11697 11698
* 452 17
* 452 11053
+ 11700 11701
= 11702 1
+ 11029 11698
+ 11052 11701
= 11705 11076
= 11701 1
* 112 11030
* 1 11708
* 127 11053
* 5 11710
= 11711 59
= 11710 1
* 934 112
* 5541 127
= 11715 5837
refl 11714
law 11717
subst 11716 934 11030 11415 11718
= 1 11715
* 5541 1
* 127 882
= 11721 11722
spec 5852 17 5853
spec 11723 112 11724
subst 11720 11714 11708 11725 11718
subst 11713 11714 11267 11719 11726
subst 11713 11267 11033 11278 11727
refl 11709
law 11729
subst 11712 11708 11033 11728 11730
spec 5832 11030 5834
subst 11707 11709 11034 11731 11732
refl 11704
law 11734
subst 11706 11698 11034 11733 11735
+ 1 11701
= 11702 11737
= 11700 1
* 1 148
* 5 146
= 11741 59
spec 5838 5 5839
refl 11740
law 11744
subst 11742 148 355 11743 11745
spec 5832 5 5834
subst 11739 11740 11029 11746 11747
refl 11699
law 11749
subst 11738 11697 11029 11748 11750
subst 11703 11704 11662 11736 11751
* 452 25
+ 11700 5830
= 11753 11754
* 7139 8
* 7139 5
* 7139 1
+ 11757 11758
= 11756 11759
all 11760
spec 74 798 1825
spec 11761 5 11762
spec 11755 11030 11763
subst 11696 11699 11662 11752 11764
refl 11693
law 11766
subst 11695 11687 11662 11765 11767
+ 1 11690
= 11691 11769
refl 11688
law 11771
subst 11770 11406 11396 11411 11772
subst 11692 11693 11663 11768 11773
* 11513 1
+ 59 5830
= 11775 11776
spec 79 798 10510
spec 11777 11093 11778
subst 11661 11688 11663 11774 11779
subst 11661 11663 11518 11686 11780
refl 11658
law 11782
subst 11660 11652 11518 11781 11783
+ 1 11655
= 11656 11785
= 11654 1
* 51 11030
+ 218 11788
* 51 11053
+ 7710 11790
= 11791 1
+ 5 11788
+ 17 11790
= 11794 25
spec 56 11030 1825
refl 11793
law 11797
subst 11795 11788 11030 11796 11798
+ 1 11790
= 11791 11800
spec 56 5 1825
refl 11789
law 11803
subst 11801 218 5 11802 11804
subst 11792 11793 11093 11799 11805
* 51 25
+ 7710 55
= 11807 11808
* 51 8
+ 218 55
= 11810 11811
all 11812
spec 74 51 1825
spec 11813 5 11814
spec 11809 11030 11815
subst 11787 11789 11093 11806 11816
refl 11653
law 11818
subst 11786 11651 11093 11817 11819
subst 11657 11658 11519 11784 11820
* 11514 1
+ 55 11775
= 11822 11823
spec 10598 11510 10599
spec 11824 11093 11825
subst 11516 11653 11519 11821 11826
subst 11516 11519 11441 11650 11827
* 11511 1020
* 11514 11025
= 11830 11822
refl 11829
law 11832
subst 11831 1020 11093 11419 11833
* 1 11025
= 11026 11835
= 422 1
+ 11510 51
+ 11513 51
= 11839 1
+ 51 798
+ 1 11841
+ 5 304
+ 51 8
= 11843 11844
spec 34 1 1825
spec 33 51 11846
spec 11845 798 11847
+ 798 51
+ 1 11849
+ 452 51
+ 5 11851
= 11852 8
+ 1 452
= 7134 11854
spec 15 798 1825
spec 11855 51 11856
refl 11850
law 11858
subst 11853 11849 11841 11857 11859
+ 11513 1
+ 5 7134
= 11861 11862
spec 22 798 10380
spec 11863 51 11864
subst 11840 11850 11842 11860 11865
subst 11840 11842 11511 11848 11866
s 11510
= 1 11839
+ 11510 0
s 11870
+ 11513 0
s 11872
= 11873 193
add0 11510
law 11875
refl 11871
law 11877
subst 11874 11870 11510 11876 11878
addS 11510 0
law 11880
subst 11840 11871 11868 11879 11881
refl 11838
law 11883
subst 11869 11838 11868 11882 11884
= 422 193
= 421 1
* 2475 1
* 2997 5
= 11889 1
+ 55 882
+ 218 5167
= 11892 1
+ 1 882
+ 5 5167
= 11895 8
refl 11894
law 11897
subst 11896 882 798 5840 11898
+ 1 5167
= 11892 11900
refl 11891
law 11902
subst 11901 55 1 10960 11903
subst 11893 11894 11510 11899 11904
* 2997 1
+ 55 5092
= 11906 11907
spec 10598 112 10599
spec 11908 1 11909
subst 11890 11891 11510 11905 11910
= 421 64
refl 616
law 11913
subst 11912 329 2475 2498 11914
subst 11887 11888 11510 11911 11915
refl 1019
law 11917
subst 11886 616 11510 11916 11918
subst 11837 11868 11838 11885 11919
subst 11837 11838 11511 11867 11920
refl 1021
law 11922
subst 11836 1019 11511 11921 11923
subst 11509 11829 11512 11834 11924
subst 11509 11512 11441 11828 11925
refl 1022
law 11927
subst 11508 1021 11441 11926 11928
subst 11028 11442 11040 11507 11929
subst 11028 11040 1026 11437 11930
gen 11931
gen 11932
gen 11933
gen 11934
mp 1031 11024 11935
intro 11936
imp 1000 9801
all 11938
imp 11939 89
all 11940
imp 11941 89
imp 204 11942
all 11943
spec 11943 1 1825
spec 92 1 1825
mp 92 11945 11946
intro 11947
imp 628 9801
all 11949
imp 11950 89
all 11951
imp 11952 89
imp 292 11953
imp 11943 11954
all 11955
= 7 0
imp 11957 89
all 11958
imp 11959 89
imp 11960 1009
all 11961
imp 11962 89
all 11963
imp 11964 89
imp 97 11965
ind 11943
* 6 112
s 11968
* 11969 1
* 238 0
s 11971
= 11970 11972
imp 11973 89
all 11974
imp 11975 89
imp 11960 11976
all 11977
spec 11963 0 1825
spec 181 1 1825
imp 97 186
imp 236 11981
imp 108 1884
imp 1608 11983
all 11984
spec 125 193 1825
spec 11985 0 11986
spec 11982 1 11987
mp 11960 11988 1825
mp 97 11989 4067
mp 180 11980 11990
intro 11991
dne 11992
intro 11993
gen 11994
mp 11978 11979 11995
intro 11996
intro 11997
mp 11966 11967 11998
spec 9737 5 9738
mp 102 12000 9740
mp 292 12001 1825
mp 204 1825 12002
= 7 420
imp 12004 89
all 12005
imp 12006 89
* 9239 17
s 12008
= 9811 12009
imp 12010 89
all 12011
imp 12012 89
imp 12007 12013
all 12014
imp 12015 89
all 12016
imp 12017 89
* 961 5
= 12019 10009
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
* 1071 5
= 12026 10021
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 6746 12033
imp 3940 12034
imp 9237 12035
imp 1487 12036
imp 1964 9283
imp 308 12038
all 12039
* 1148 5
s 10047
= 12041 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 292 12049
imp 3743 12050
imp 12040 12051
imp 1998 12052
all 12053
= 59 400
imp 12055 89
all 12056
imp 12057 89
imp 562 12058
imp 308 12059
all 12060
* 1180 5
* 8518 1
s 12063
= 12062 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 292 12071
imp 956 12072
imp 12061 12073
imp 2119 12074
all 12075
all 12076
spec 977 112 1825
spec 12077 17 12078
spec 12054 17 12079
spec 12037 5 12080
mp 945 12081 1825
mp 952 12082 1825
mp 2805 12083 4004
mp 1201 12084 1825
= 7 531
imp 12086 89
all 12087
imp 12088 89
* 10152 17
s 12090
= 10180 12091
imp 12092 89
all 12093
imp 12094 89
imp 12089 12095
all 12096
imp 12097 89
all 12098
imp 12099 89
= 7 748
imp 12101 89
all 12102
imp 12103 89
* 9487 1
* 9518 17
s 12106
= 12105 12107
imp 12108 89
all 12109
imp 12110 89
imp 12104 12111
all 12112
imp 12113 89
all 12114
imp 12115 89
* 127 12091
+ 12117 17
* 10152 12118
s 12119
= 10180 12120
imp 12121 89
all 12122
imp 12123 89
imp 12089 12124
all 12125
* 17 10009
+ 12127 1
spec 12114 12128 1825
* 1180 1
= 12130 5
imp 12131 89
all 12132
imp 12133 89
s 10257
* 9865 12135
* 112 12135
+ 12137 5
* 9239 12138
s 12139
= 1 12120
* 10152 1
s 12142
* 127 12143
+ 12144 1
* 10152 12145
s 12146
* 10154 12143
= 12147 12148
* 9518 1
s 12150
* 5 12151
+ 12152 1
* 9518 12153
s 12154
* 9518 5
s 12156
* 12157 12151
= 12155 12158
all 12159
spec 988 9239 1825
spec 12160 112 12161
spec 12149 5 12162
refl 12140
law 12164
subst 12141 12140 12136 12163 12165
= 1 127
imp 12167 89
* 10154 12091
= 10180 12169
imp 12170 89
all 12171
imp 12172 89
* 9518 252
s 12174
= 12130 12175
imp 12176 89
all 12177
imp 12178 89
* 12175 5
= 12130 12180
imp 12181 89
all 12182
imp 12183 89
imp 12179 12184
= 10104 17
imp 12186 89
all 12187
imp 12188 89
= 10104 69
imp 12190 89
all 12191
imp 12192 89
imp 12189 12193
all 12194
* 193 395
s 12196
spec 893 12197 1825
spec 12195 9865 12198
spec 12185 12135 12199
= 12105 12175
imp 12201 89
all 12202
imp 12203 89
imp 4675 12204
spec 12205 1 1825
spec 210 1 1825
spec 209 127 12207
spec 896 1 1825
spec 895 127 12209
mp 12089 12210 1825
mp 1556 12208 12211
mp 12168 12212 1825
mp 3573 12206 12213
mp 10184 12200 12214
mp 12173 1825 12215
intro 12216
* 9518 112
s 12218
* 12175 12219
= 12105 12220
imp 12221 89
all 12222
imp 12223 89
subst 2328 1 127 1825 2473
* 748 400
s 12226
* 12227 1
= 12228 5
imp 12229 89
all 12230
imp 12231 89
* 12135 9865
= 1 12169
* 10154 1
* 1 10154
= 12235 12236
spec 66 9865 1825
spec 12237 12135 12238
refl 12136
law 12240
subst 12234 12136 12233 12239 12241
* 8488 1
= 12243 12091
imp 12244 89
all 12245
imp 12246 89
= 12228 12219
imp 12248 89
all 12249
imp 12250 89
* 12219 5
= 12228 12252
imp 12253 89
all 12254
imp 12255 89
imp 12251 12256
* 1933 511
s 12258
* 12259 1
= 12260 17
imp 12261 89
all 12262
imp 12263 89
= 12260 69
imp 12265 89
all 12266
imp 12267 89
imp 12264 12268
all 12269
spec 893 8459 1825
spec 12270 12135 12271
spec 12257 9865 12272
* 8459 17
= 12274 12135
spec 12245 17 1825
mp 12275 12276 1825
intro 12277
mp 12247 12273 12278
subst 12232 12233 12136 12242 12279
subst 12224 127 1 12225 12280
mp 12173 1825 12281
intro 12282
mp 12168 12217 12283
intro 12284
dne 12285
subst 12134 12136 12140 12166 12286
intro 12287
gen 12288
mp 12126 12129 12289
intro 12290
mp 12116 1825 12291
intro 12292
gen 12293
mp 12022 1825 12294
intro 12295
dne 12296
mp 12100 1825 12297
intro 12298
gen 12299
mp 12025 12085 12300
intro 12301
dne 12302
mp 12018 1825 12303
intro 12304
gen 12305
mp 11941 12003 12306
intro 12307
dne 12308
intro 12309
intro 12310
gen 12311
mp 11956 11999 12312
mp 11944 11948 12313
intro 12314
intro 12315
gen 12316
gen 12317
mp 1018 11937 12318
intro 12319
s 148
* 17 12321
+ 12322 5
* 112 12323
s 12324
= 12325 1
* 17 17
* 5 12327
* 1 12328
+ 6632 1307
+ 12329 12330
+ 51 12331
s 934
* 12333 12321
= 1 12334
= 12334 1
+ 51 1307
+ 51 6632
* 12337 12338
+ 51 11030
+ 51 355
* 12340 12341
= 12342 1
+ 12329 1307
+ 12338 12344
* 5 11033
+ 12346 11030
+ 12341 12347
= 12348 1
+ 6632 12344
+ 51 12350
+ 355 12347
+ 51 12352
= 12353 304
+ 12346 1
+ 355 12355
+ 355 1
+ 12346 12357
= 12356 12358
+ 7545 8
+ 7545 1
+ 5 12361
= 12360 12362
all 12363
spec 34 6632 1825
spec 12364 12329 12365
spec 12359 1307 12366
refl 12351
law 12368
subst 12354 12350 12331 12367 12369
+ 12341 1
+ 51 12357
= 12371 12372
+ 10594 1
= 12374 11844
all 12375
spec 23 51 1825
spec 12376 6632 12377
spec 12373 12344 12378
subst 12349 12351 12332 12370 12379
* 51 12338
* 1307 12338
+ 12381 12382
* 51 12341
* 11030 12341
+ 12384 12385
= 12386 1
+ 12338 12382
+ 12341 12385
= 12389 12371
= 12385 1
+ 1307 12329
+ 11030 1
+ 1 11030
= 12393 12394
spec 15 1307 1825
spec 12395 12329 12396
* 1307 6632
+ 11336 12398
* 11030 51
* 11030 355
+ 12400 12401
= 12402 1
+ 1307 12398
+ 11030 12401
= 12405 12393
= 12401 1
* 1 12327
* 5 12408
* 5 11032
* 17 12410
= 12411 1
* 64 12327
spec 11345 12327 11346
* 59 12327
* 69 11032
* 1 11032
= 12416 12417
= 70 6632
spec 66 5 1825
spec 12419 1 12420
refl 12415
law 12422
subst 12418 59 64 12421 12423
= 1 12416
* 148 1
* 112 59
= 12426 12427
all 12428
spec 86 5 1825
spec 12429 1 12430
spec 84 12327 12431
subst 12425 12415 12409 12432 12423
subst 12412 12415 12413 12424 12433
subst 12412 12413 12329 12414 12434
* 17 6632
* 5 12436
* 112 355
* 17 12438
= 12439 70
= 12438 1
* 6632 17
* 355 1
* 5 882
= 12443 12444
spec 85 17 5833
spec 12445 17 12446
* 70 17
* 148 112
= 12449 798
= 882 798
spec 66 17 1825
spec 12451 1 12452
refl 12448
law 12454
subst 12450 70 6632 12453 12455
= 1 12449
spec 11275 1 11276
spec 12428 17 12458
subst 12457 12448 12436 12459 12455
subst 12441 12448 12442 12456 12460
subst 12441 12442 12408 12447 12461
refl 12437
law 12463
subst 12440 12436 12408 12462 12464
* 17 882
= 11363 12466
spec 12429 17 12430
spec 12467 6632 12468
subst 12407 12437 12409 12465 12469
subst 12407 12409 12329 12435 12470
refl 12404
law 12472
subst 12406 12398 12329 12471 12473
+ 1 12401
= 12402 12475
spec 53 1307 1825
refl 12399
law 12478
subst 12476 11336 1307 12477 12479
subst 12403 12404 12392 12474 12480
* 11030 304
+ 12400 11363
= 12482 12483
* 11053 8
* 11053 5
+ 12486 11272
= 12485 12487
all 12488
spec 74 1307 1825
spec 12489 51 12490
spec 12484 6632 12491
subst 12391 12399 12392 12481 12492
subst 12391 12392 12344 12397 12493
refl 12388
law 12495
subst 12390 12382 12344 12494 12496
+ 1 12385
= 12386 12498
= 12384 1
* 51 51
* 51 6632
+ 12501 12502
* 51 355
+ 12501 12504
= 12505 1
+ 51 12502
+ 51 12504
= 12508 304
spec 56 6632 1825
refl 12507
law 12511
subst 12509 12502 6632 12510 12512
+ 1 12504
= 12505 12514
spec 56 51 1825
refl 12503
law 12517
subst 12515 12501 51 12516 12518
subst 12506 12507 12338 12513 12519
* 51 304
+ 12501 55
= 12521 12522
spec 11813 51 11814
spec 12523 6632 12524
subst 12500 12503 12338 12520 12525
refl 12383
law 12527
subst 12499 12381 12338 12526 12528
subst 12387 12388 12345 12497 12529
* 12340 1
+ 55 11363
= 12531 12532
spec 10598 1307 10599
spec 12533 12338 12534
subst 12343 12383 12345 12530 12535
subst 12343 12345 12332 12380 12536
* 12337 979
* 12340 12321
= 12539 12531
= 12321 1
+ 6632 51
+ 1 355
= 12357 12543
spec 15 6632 1825
spec 12544 51 12545
s 6632
+ 355 51
= 1 12548
= 12548 1
+ 6632 0
s 12551
+ 355 0
s 12553
= 12554 193
add0 6632
law 12556
refl 12552
law 12558
subst 12555 12551 6632 12557 12559
addS 6632 0
law 12561
subst 12550 12552 12547 12560 12562
refl 12542
law 12564
subst 12549 12542 12547 12563 12565
= 12321 193
refl 979
law 12568
subst 12567 70 6632 12453 12569
subst 12541 12547 12542 12566 12570
subst 12541 12542 12338 12546 12571
refl 12538
law 12573
subst 12540 979 12338 12572 12574
* 1 12321
= 12334 12576
= 12333 1
+ 1307 51
spec 12395 51 12396
s 1307
+ 11030 51
= 1 12582
= 12582 1
+ 1307 0
s 12585
+ 11030 0
s 12587
= 12588 193
add0 1307
law 12590
refl 12586
law 12592
subst 12589 12585 1307 12591 12593
addS 1307 0
law 12595
subst 12584 12586 12581 12594 12596
refl 12579
law 12598
subst 12583 12579 12581 12597 12599
= 12333 193
spec 12451 5 12452
refl 984
law 12603
subst 12601 69 1307 12602 12604
subst 12578 12581 12579 12600 12605
subst 12578 12579 12337 12580 12606
refl 985
law 12608
subst 12577 984 12337 12607 12609
subst 12336 12538 12339 12575 12610
subst 12336 12339 12332 12537 12611
subst 12335 985 12332 12612 12609
+ 12331 51
+ 355 11030
+ 12346 12615
+ 12616 51
= 12617 1
+ 51 12330
+ 12329 12619
+ 12346 304
+ 51 12355
= 12621 12622
* 17 11056
+ 12624 8
+ 12624 1
+ 5 12626
= 12625 12627
all 12628
spec 34 12329 1825
spec 12629 51 12630
spec 12623 12330 12631
+ 12330 51
+ 12329 12633
+ 12615 51
+ 12346 12635
= 12636 12355
= 12635 1
+ 6632 12337
+ 355 304
= 12640 12372
spec 12364 51 12365
spec 12641 1307 12642
+ 6632 12579
+ 355 12582
= 12645 12357
refl 12644
law 12647
subst 12646 12579 12337 12580 12648
+ 12615 1
+ 355 12393
= 12650 12651
+ 7545 5
+ 12653 1
= 12654 12360
all 12655
spec 23 6632 1825
spec 12656 1307 12657
spec 12652 51 12658
subst 12638 12644 12639 12649 12659
subst 12638 12639 12619 12643 12660
refl 12634
law 12662
subst 12637 12633 12619 12661 12663
+ 12616 1
+ 12346 12650
= 12665 12666
+ 12624 5
+ 12668 1
= 12669 12625
all 12670
spec 23 12329 1825
spec 12671 12330 12672
spec 12667 51 12673
subst 12618 12634 12620 12664 12674
subst 12618 12620 12332 12632 12675
s 12331
= 1 12617
+ 12331 0
s 12679
+ 12616 0
s 12681
= 12682 193
add0 12331
law 12684
refl 12680
law 12686
subst 12683 12679 12331 12685 12687
addS 12331 0
law 12689
subst 12618 12680 12677 12688 12690
refl 12614
law 12692
subst 12678 12614 12677 12691 12693
= 12325 193
= 12324 1
* 1 1307
+ 12697 5
+ 1 12698
* 17 12699
* 5 11030
+ 12701 17
+ 5 12702
* 112 12703
= 12704 1
* 17 12698
+ 70 12706
* 112 12702
+ 148 12708
= 12709 1
+ 6632 12706
+ 355 12708
= 12712 12357
= 12708 1
* 17 12697
+ 12715 69
* 112 12701
+ 12717 934
= 12718 1
+ 12329 69
+ 12346 934
= 12721 12355
refl 12720
law 12723
subst 12722 69 1307 12602 12724
+ 1 934
= 12718 12726
= 12717 1
* 17 1307
* 1 12729
* 5 11708
= 12731 59
= 11708 1
* 1307 17
spec 12467 17 12468
* 69 17
= 11714 798
refl 12736
law 12738
subst 12737 69 1307 12602 12739
= 1 11714
* 934 1
* 112 70
= 12742 12743
spec 11275 5 11276
spec 12744 17 12745
subst 12741 12736 12729 12746 12739
subst 12733 12736 12734 12740 12747
subst 12733 12734 12328 12735 12748
refl 12730
law 12750
subst 12732 12729 12328 12749 12751
* 6632 1307
spec 12445 1307 12446
* 70 1307
* 148 11030
= 12756 11031
refl 12755
law 12758
subst 12757 70 6632 12453 12759
= 1 12756
spec 12428 1307 12458
subst 12761 12755 12715 12762 12759
subst 12728 12755 12753 12760 12763
subst 12728 12753 12730 12754 12764
subst 12728 12730 12329 12752 12765
refl 12716
law 12767
subst 12727 12715 12329 12766 12768
subst 12719 12720 12344 12725 12769
+ 12701 1
* 112 12771
+ 12717 882
= 12772 12773
spec 11245 12697 11246
spec 12774 5 12775
subst 12714 12716 12344 12770 12776
refl 12711
law 12778
subst 12713 12706 12344 12777 12779
+ 1 12708
= 12709 12781
refl 12707
law 12783
subst 12782 70 6632 12453 12784
subst 12710 12711 12350 12780 12785
spec 11245 1 11246
spec 10447 12698 12787
subst 12705 12707 12350 12786 12788
subst 12705 12350 12331 12367 12789
= 12324 882
= 12323 1
+ 12698 1
+ 12702 5
= 12794 1
+ 12697 13
+ 12701 8
+ 5 12771
= 12797 12798
* 17 11053
+ 12800 8
+ 12800 1
+ 5 12802
= 12801 12803
all 12804
spec 34 12697 1825
spec 12805 1 12806
spec 12799 5 12807
+ 12697 8
+ 12701 18
= 12810 12771
refl 12809
law 12812
subst 12811 8 13 10618 12813
+ 12702 1
+ 12701 25
= 12815 12816
+ 12800 5
+ 12818 1
= 12819 12801
all 12820
spec 23 12697 1825
spec 12821 5 12822
spec 12817 1 12823
subst 12795 12809 12796 12814 12824
subst 12795 12796 12699 12808 12825
= 12323 13
= 12322 1
* 5 12338
* 17 12341
= 12830 1
+ 5 12697
spec 9774 12697 9775
* 5 6632
+ 10431 12834
* 17 355
+ 10434 12836
= 12837 1
+ 5 12834
+ 17 12836
= 12840 25
= 12836 1
* 64 17
spec 11345 17 11346
* 59 17
* 69 112
= 12846 798
refl 12845
law 12848
subst 12847 59 64 12421 12849
= 1 12846
spec 84 17 12431
subst 12851 12845 12834 12852 12849
subst 12842 12845 12843 12850 12853
subst 12842 12843 12697 12844 12854
refl 12839
law 12856
subst 12841 12834 12697 12855 12857
+ 1 12836
= 12837 12859
refl 12835
law 12861
subst 12860 10431 5 5618 12862
subst 12838 12839 12832 12858 12863
spec 10463 6632 10464
subst 12831 12835 12832 12864 12865
subst 12831 12832 12698 12833 12866
= 12322 70
refl 980
law 12869
subst 12868 979 12338 12572 12870
subst 12828 12829 12698 12867 12871
refl 981
law 12873
subst 12827 980 12698 12872 12874
subst 12792 12793 12699 12826 12875
refl 982
law 12877
subst 12791 981 12699 12876 12878
subst 12696 12700 12331 12790 12879
refl 983
law 12881
subst 12695 982 12331 12880 12882
subst 12326 12677 12614 12694 12883
subst 12326 12614 12332 12676 12884
subst 12326 12332 985 12613 12885
gen 12886
gen 12887
gen 12888
mp 989 12320 12889
intro 12890
* 7811 5
* 8459 1
s 12893
= 12892 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
= 58 252
imp 12902 89
all 12903
spec 9236 193 1825
spec 483 1 1825
mp 483 12905 12906
imp 1117 186
imp 9088 12908
spec 11985 17 11986
spec 12909 112 12910
+ 193 5
= 12912 17
spec 998 5 1825
+ 6 17
= 12915 1
+ 51 13
+ 168 5
= 1 12918
= 12918 1
+ 5903 5
= 12921 1
+ 51 18
= 12923 304
refl 11844
law 12925
subst 12924 8 13 10618 12926
+ 5903 1
+ 51 25
= 12928 12929
spec 12376 5 12377
spec 12930 1 12931
subst 12922 11844 12917 12927 12932
= 12918 13
= 168 1
spec 9774 51 9775
= 1763 1
+ 5 0
s 12938
= 5932 193
add0 5
law 12941
refl 12939
law 12943
subst 12940 12938 5 12942 12944
addS 5 0
law 12946
subst 12937 12939 6 12945 12947
refl 1878
law 12949
subst 1799 1878 6 12948 12950
subst 12935 1878 10594 12936 12951
refl 7
law 12953
subst 12934 6 10594 12952 12954
subst 12920 12374 12917 12933 12955
subst 12919 7 12917 12956 12954
+ 304 5
spec 12376 1 12377
spec 12375 5 12959
= 12915 42
= 6 1
+ 1 51
spec 15 1 1825
spec 14 51 12964
= 1 1878
= 1878 1
+ 1 0
s 12968
= 12939 193
add0 1
law 12971
refl 12969
law 12973
subst 12970 12968 1 12972 12974
addS 1 0
law 12976
subst 12967 12969 193 12975 12977
refl 12963
law 12979
subst 12966 12963 193 12978 12980
subst 12962 12963 304 12965 12981
refl 12912
law 12983
subst 12961 193 304 12982 12984
subst 12916 12958 12917 12960 12985
subst 12916 12917 7 12957 12986
subst 12916 7 17 1825 12987
mp 12913 12914 12988
intro 12989
mp 1000 12911 12990
mp 3735 12991 1825
mp 6746 12907 12992
* 9377 5
s 12243
= 12994 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
* 7811 1
* 7810 7810
* 7810 13004
s 13005
= 13003 13006
imp 13007 89
all 13008
= 304 7810
imp 13010 89
all 13011
imp 13012 89
spec 932 957 1825
= 304 421
imp 13015 89
all 13016
imp 13017 89
imp 308 13018
imp 9955 13019
spec 816 168 1825
spec 13020 252 13021
mp 6999 13022 9986
mp 1998 13023 1825
mp 13013 13014 13024
* 531 400
s 13026
* 13027 5
s 12228
= 13028 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
* 420 17
* 420 9376
* 13037 13038
+ 13039 5
* 9377 13040
= 13041 12995
imp 13042 89
all 13043
imp 13044 89
* 329 7810
* 4721 13046
+ 13047 1
spec 13034 13048 1825
* 7811 13048
* 8459 13047
s 13051
= 13050 13052
spec 13043 13047 1825
= 13041 1
* 7811 13047
+ 13056 13003
* 9377 13039
+ 13058 12994
= 13059 1
+ 13056 13006
* 9376 9376
* 9376 13062
s 13063
+ 13058 13064
= 13065 1
* 1070 13047
s 13067
+ 13056 13068
* 8372 13039
s 13070
+ 13058 13071
= 13072 1
+ 7811 1070
* 13074 13047
s 13075
+ 9377 8372
* 13077 13039
s 13078
* 1 13039
s 13080
= 13079 13081
= 1 8488
= 8488 1
+ 329 168
* 13085 395
s 13086
+ 420 329
* 13088 309
s 13089
= 13090 1
+ 7810 1070
s 13092
= 1 13077
+ 9377 1
+ 9376 1
s 13096
= 13095 13097
spec 11 7810 1825
spec 13098 1070 13099
refl 13074
law 13101
subst 13094 13074 13093 13100 13102
= 13090 193
* 13088 1
+ 600 616
= 13105 13106
+ 531 5
* 13108 1
* 531 1
+ 13110 59
= 13109 13111
all 13112
spec 80 329 1825
spec 13113 168 13114
spec 13107 395 13115
refl 13087
law 13117
subst 13104 13086 13092 13116 13118
subst 13091 13093 13074 13103 13119
s 5726
= 8488 13121
+ 329 17
s 13123
= 1 13088
addS 329 17
law 13126
refl 13085
law 13128
subst 13125 13085 13124 13127 13129
= 531 193
+ 420 112
= 1 13132
refl 13123
law 13134
subst 13133 13123 127 1825 13135
refl 420
law 13137
subst 13131 127 13123 13136 13138
subst 2996 13124 13085 13130 13139
refl 8459
law 13141
subst 13122 420 13085 13140 13142
subst 13084 13087 13074 13120 13143
subst 13083 8459 13074 13144 13142
refl 13076
law 13146
subst 13082 13074 8459 13145 13147
+ 13056 13067
s 13149
+ 13058 13070
s 13151
= 13152 193
= 1 13078
* 13077 1
* 9377 1
* 8372 1
+ 13156 13157
= 13155 13158
+ 13027 5
* 13160 1
* 13027 1
+ 13162 59
= 13161 13163
all 13164
spec 80 7811 1825
spec 13165 1070 13166
spec 13159 13047 13167
refl 13075
law 13169
subst 13154 13075 13149 13168 13170
refl 13150
law 13172
subst 13153 13149 13075 13171 13173
addS 13056 13067
law 13175
subst 13073 13150 13076 13174 13176
subst 13073 13076 13052 13148 13177
+ 13058 193
= 13065 13179
= 1 13070
= 13070 1
* 168 4721
* 395 13046
* 13183 13184
* 309 13038
* 1 13186
= 13187 13063
* 329 13037
= 1 13189
= 13189 1
* 168 5
* 329 13192
* 329 17
* 420 13194
= 13195 600
refl 13193
law 13197
subst 13196 13192 395 1825 13198
+ 12701 355
+ 1307 13200
+ 5 13201
= 1 13195
= 13195 1
+ 5 1307
* 2475 13205
* 2997 11035
= 13207 1
+ 13205 13200
+ 11035 1
+ 17 12393
= 13210 13211
spec 10338 1307 10339
spec 13212 13200 13213
* 51 13205
* 112 13205
+ 13215 13216
* 51 11035
* 127 11035
+ 13218 13219
= 13220 1
+ 13205 13216
+ 11035 13219
= 13223 13210
= 13219 1
+ 355 12701
+ 1 7545
= 12361 13227
spec 15 355 1825
spec 13228 12701 13229
* 112 1307
+ 148 13231
* 127 11030
+ 146 13233
= 13234 1
+ 355 13231
+ 7545 13233
= 13237 12361
= 13233 1
* 5 934
* 17 5541
= 13241 70
refl 13240
law 13243
subst 13242 934 11030 11415 13244
* 355 17
* 7545 1
* 17 5092
= 13247 13248
spec 12429 112 12430
spec 13249 17 13250
* 148 17
* 146 112
= 13253 798
refl 13252
law 13255
subst 13254 148 355 11743 13256
= 1 13253
* 146 1
* 127 70
= 13259 13260
spec 5852 5 5853
spec 13261 17 13262
subst 13258 13252 13231 13263 13256
subst 13239 13252 13246 13257 13264
subst 13239 13246 13240 13251 13265
subst 13239 13240 12701 13245 13266
refl 13236
law 13268
subst 13238 13231 12701 13267 13269
+ 1 13233
= 13234 13271
refl 13232
law 13273
subst 13272 148 355 11743 13274
subst 13235 13236 13226 13270 13275
* 127 25
+ 146 5092
= 13277 13278
* 252 8
+ 5848 5097
= 13280 13281
all 13282
spec 74 112 1825
spec 13283 5 13284
spec 13279 1307 13285
subst 13225 13232 13226 13276 13286
subst 13225 13226 13200 13230 13287
refl 13222
law 13289
subst 13224 13216 13200 13288 13290
+ 1 13219
= 13220 13292
= 13218 1
* 51 1307
+ 218 13295
+ 7710 11788
= 13297 1
+ 5 13295
+ 17 11788
= 13300 25
spec 56 1307 1825
refl 13299
law 13303
subst 13301 13295 1307 13302 13304
+ 1 11788
= 13297 13306
refl 13296
law 13308
subst 13307 218 5 11802 13309
subst 13298 13299 13205 13305 13310
spec 11809 1307 11815
subst 13294 13296 13205 13311 13312
refl 13217
law 13314
subst 13293 13215 13205 13313 13315
subst 13221 13222 13209 13291 13316
spec 11908 13205 11909
subst 13208 13217 13209 13317 13318
subst 13208 13209 13202 13214 13319
* 2475 13192
* 2997 13194
= 13322 11906
= 13194 1
* 5903 5
* 2475 17
= 13326 1
+ 218 69
+ 7710 934
= 13329 1
+ 5 69
+ 17 934
= 13332 25
refl 13331
law 13334
subst 13333 69 1307 12602 13335
= 13329 12726
refl 13328
law 13338
subst 13337 218 5 11802 13339
subst 13330 13331 13205 13336 13340
= 11888 11891
spec 10598 17 10599
spec 13342 5 13343
subst 13327 13328 13205 13341 13344
= 13194 6632
refl 13192
law 13347
subst 13346 168 5903 5941 13348
subst 13324 13325 13205 13345 13349
refl 13321
law 13351
subst 13323 13192 13205 13350 13352
* 1 13194
= 13195 13354
subst 13355 329 2475 2498 13198
subst 13204 13321 13206 13353 13356
subst 13204 13206 13202 13320 13357
subst 13203 13193 13202 13358 13198
+ 5 355
* 5903 13360
+ 17 7545
* 2475 13362
= 13363 1
+ 1307 12701
+ 13360 13365
+ 11030 12800
+ 13362 13367
= 13368 1
+ 355 13365
+ 5 13370
+ 7545 13367
+ 17 13372
= 13373 25
= 13372 1
+ 1307 13226
+ 7545 12800
+ 11030 13377
= 13378 12393
refl 13376
law 13380
subst 13379 13226 13200 13230 13381
+ 7545 12393
+ 11030 12361
= 13383 13384
+ 1219 8
+ 1219 1
+ 5 13387
= 13386 13388
all 13389
spec 34 355 1825
spec 13390 1307 13391
spec 13385 12701 13392
subst 13375 13376 13201 13382 13393
refl 13371
law 13395
subst 13374 13370 13201 13394 13396
+ 13362 1
+ 17 12361
= 13398 13399
spec 10338 355 10339
spec 13400 13365 13401
subst 13369 13371 13202 13397 13402
* 51 13360
* 17 13360
+ 13404 13405
* 51 13362
* 112 13362
+ 13407 13408
= 13409 1
+ 13360 13405
+ 13362 13408
= 13412 13398
= 13408 1
+ 69 12836
* 112 7545
+ 934 13416
= 13417 1
+ 1307 12836
+ 11030 13416
= 13420 12393
= 13416 1
* 1307 112
spec 12467 112 12468
* 934 127
= 13425 5837
refl 12846
law 13427
subst 13426 69 1307 12602 13428
= 1 13425
spec 12744 112 12745
subst 13430 12846 12836 13431 13428
subst 13422 12846 13423 13429 13432
subst 13422 13423 12701 13424 13433
refl 13419
law 13435
subst 13421 12836 12701 13434 13436
+ 1 13416
= 13417 13438
refl 13415
law 13440
subst 13439 69 1307 12602 13441
subst 13418 13419 13365 13437 13442
* 112 25
+ 934 882
= 13444 13445
spec 11245 5 11246
spec 13446 355 13447
subst 13414 13415 13365 13443 13448
refl 13411
law 13450
subst 13413 13405 13365 13449 13451
+ 1 13408
= 13409 13453
= 13407 1
+ 218 12504
* 51 7545
+ 7710 13457
= 13458 1
+ 5 12504
+ 17 13457
= 13461 25
spec 56 355 1825
refl 13460
law 13464
subst 13462 12504 355 13463 13465
+ 1 13457
= 13458 13467
refl 13456
law 13469
subst 13468 218 5 11802 13470
subst 13459 13460 13360 13466 13471
spec 11809 355 11815
subst 13455 13456 13360 13472 13473
refl 13406
law 13475
subst 13454 13404 13360 13474 13476
subst 13410 13411 13366 13452 13477
spec 13342 13360 13343
subst 13364 13406 13366 13478 13479
subst 13364 13366 13202 13403 13480
* 5903 4721
* 2475 13037
= 13483 11888
= 13037 1
* 2475 5
* 2997 17
= 13487 1
+ 218 148
+ 7710 146
= 13490 1
+ 5 148
+ 17 146
= 13493 25
refl 13492
law 13495
subst 13494 148 355 11743 13496
+ 1 146
= 13490 13498
refl 13489
law 13500
subst 13499 218 5 11802 13501
subst 13491 13492 13360 13497 13502
spec 11908 5 11909
subst 13488 13489 13360 13503 13504
= 13037 6632
refl 4721
law 13507
subst 13506 329 2475 2498 13508
subst 13485 13486 13360 13505 13509
refl 13482
law 13511
subst 13484 4721 13360 13510 13512
* 1 13037
= 13189 13514
refl 13183
law 13516
subst 13515 168 5903 5941 13517
subst 13191 13482 13361 13513 13518
subst 13191 13361 13202 13481 13519
subst 13191 13202 13193 13359 13520
subst 13191 13193 7810 13199 13521
subst 13190 13183 7810 13522 13517
* 9376 1
= 13524 13063
= 1 13186
= 13186 1
* 395 329
* 13528 7810
* 309 420
* 13530 9376
* 1 9376
= 13531 13532
* 309 1
= 13534 5726
spec 66 395 1825
spec 13535 329 13536
refl 13529
law 13538
subst 13533 13528 7810 13537 13539
= 1 13531
* 13530 1
* 309 600
= 13542 13543
* 400 5
* 13545 1
* 400 59
= 13546 13547
all 13548
spec 86 395 1825
spec 13549 329 13550
spec 13544 7810 13551
subst 13541 13529 13184 13552 13539
subst 13527 13529 13004 13540 13553
refl 13184
law 13555
subst 13526 13184 13004 13554 13556
refl 13005
law 13558
subst 13525 13004 13184 13557 13559
subst 13188 7810 13183 13523 13560
* 13037 1
* 8372 13562
* 13189 13534
= 13563 13564
* 8418 59
* 400 1
* 421 13567
= 13566 13568
all 13569
* 531 17
* 13571 59
* 532 70
= 13572 13573
all 13574
all 13575
spec 940 168 1825
spec 13576 395 13577
spec 13570 4721 13578
spec 13565 13046 13579
subst 13182 13185 13005 13561 13580
refl 13067
law 13582
subst 13181 13067 13005 13581 13583
refl 13061
law 13585
subst 13180 13005 13067 13584 13586
subst 13066 13069 13052 13178 13587
+ 13058 1
= 13059 13589
refl 13057
law 13591
subst 13590 13003 13006 1825 13592
subst 13060 13061 13052 13588 13593
+ 13039 1
* 9377 13595
+ 13058 13156
= 13596 13597
* 13027 8
+ 13028 13162
= 13599 13600
all 13601
spec 74 7811 1825
spec 13602 13047 13603
spec 13598 1 13604
subst 13055 13057 13052 13594 13605
mp 13053 13054 13606
intro 13607
mp 13045 13049 13608
intro 13609
mp 13036 1825 13610
intro 13611
gen 13612
mp 13009 13025 13613
intro 13614
dne 13615
mp 13002 1825 13616
intro 13617
gen 13618
mp 12904 12993 13619
intro 13620
dne 13621
mp 12901 1825 13622
intro 13623
gen 13624
mp 291 1825 13625
intro 13626
dne 13627
intro 13628
intro 13629
intro 13630
intro 13631
gen 13632
gen 13633
gen 13634
gen 13635
mp 978 12891 13636
intro 13637
* 5541 69
= 13639 1
* 112 83
* 112 69
* 127 13642
= 13643 1
* 112 11344
* 146 148
= 1 13646
spec 13261 70 13262
refl 936
law 13649
subst 13647 936 13645 13648 13650
= 13643 5092
= 13642 1
* 17 148
= 1 13654
= 13654 1
= 13654 70
refl 11344
law 13658
subst 13657 70 6632 12453 13659
subst 13656 12834 12697 12855 13660
subst 13655 11344 12697 13661 13659
* 17 64
= 13231 1
* 1 69
= 13240 59
refl 13665
law 13667
subst 13666 69 1307 12602 13668
* 6632 5
spec 12445 5 12446
* 70 5
= 13252 6632
refl 13672
law 13674
subst 13673 70 6632 12453 13675
= 1 13252
spec 12428 5 12458
subst 13677 13672 13663 13678 13675
subst 13664 13672 13670 13676 13679
subst 13664 13670 13665 13671 13680
subst 13664 13665 12697 13669 13681
= 13642 882
refl 83
law 13684
subst 13683 59 64 12421 13685
subst 13653 13663 12697 13682 13686
subst 13653 12697 11344 13662 13687
refl 13641
law 13689
subst 13652 83 11344 13688 13690
subst 13644 13645 936 13651 13691
spec 11723 59 11724
subst 13640 13641 936 13692 13693
gen 13694
gen 13695
gen 13696
gen 13697
mp 941 13638 13698
intro 13699
spec 923 1 1825
mp 308 13701 1825
* 168 1
* 17 12327
s 13704
= 13703 13705
imp 13706 89
all 13707
imp 13708 89
s 59
* 6 13710
= 13711 927
spec 13707 13710 1825
s 64
* 193 13714
* 1 1
* 1 13716
s 13717
= 13715 13718
* 6 5
s 13720
* 6861 13721
= 13722 1
+ 13716 13717
+ 13716 13724
+ 13716 13725
+ 1 13726
+ 1 13727
+ 1 13728
+ 51 13729
+ 51 13730
* 193 193
* 193 13732
s 13733
* 6 6
* 6 13735
s 13736
= 1 13737
= 13737 1
+ 13730 51
+ 925 926
+ 925 13741
+ 925 13742
+ 5 13743
+ 5 13744
+ 5 13745
+ 51 13746
+ 13747 51
= 13748 1
+ 13729 51
+ 51 13750
+ 13746 51
+ 51 13752
= 13753 304
= 13752 1
+ 51 13728
+ 1 13756
spec 11845 13728 11847
+ 13728 51
+ 1 13759
+ 13745 51
+ 5 13761
= 13762 8
= 13761 1
+ 51 13727
+ 1 13765
spec 11845 13727 11847
+ 13727 51
+ 1 13768
+ 13744 51
+ 5 13770
= 13771 8
= 13770 1
+ 51 13726
+ 1 13774
spec 11845 13726 11847
+ 13726 51
+ 1 13777
+ 13743 51
+ 5 13779
= 13780 8
= 13779 1
+ 51 13725
+ 13716 13783
+ 925 304
+ 925 1
+ 51 13786
= 13785 13787
+ 12327 8
+ 12327 1
+ 5 13790
= 13789 13791
all 13792
spec 34 13716 1825
spec 13793 51 13794
spec 13788 13725 13795
+ 13725 51
+ 13716 13797
+ 13742 51
+ 925 13799
= 13800 13786
= 13799 1
+ 51 13724
+ 13716 13803
spec 13788 13724 13795
+ 13724 51
+ 13716 13806
+ 13741 51
+ 925 13808
= 13809 13786
= 13808 1
+ 51 13717
+ 13716 13812
spec 13788 13717 13795
+ 13717 51
+ 13716 13815
+ 926 51
+ 925 13817
= 13818 13786
+ 926 1
+ 1 926
= 13820 13821
spec 15 13717 1825
spec 13822 51 13823
refl 13816
law 13825
subst 13819 13815 13812 13824 13826
+ 13741 1
+ 925 13820
= 13828 13829
+ 12327 5
+ 13831 1
= 13832 13789
all 13833
spec 23 13716 1825
spec 13834 13717 13835
spec 13830 51 13836
subst 13811 13816 13813 13827 13837
subst 13811 13813 13803 13814 13838
refl 13807
law 13840
subst 13810 13806 13803 13839 13841
+ 13742 1
+ 925 13828
= 13843 13844
spec 13834 13724 13835
spec 13845 51 13846
subst 13802 13807 13804 13842 13847
subst 13802 13804 13783 13805 13848
refl 13798
law 13850
subst 13801 13797 13783 13849 13851
+ 13743 1
+ 925 13843
= 13853 13854
spec 13834 13725 13835
spec 13855 51 13856
subst 13782 13798 13784 13852 13857
subst 13782 13784 13774 13796 13858
refl 13778
law 13860
subst 13781 13777 13774 13859 13861
+ 13744 1
+ 5 13853
= 13863 13864
spec 22 13726 10380
spec 13865 51 13866
subst 13773 13778 13775 13862 13867
subst 13773 13775 13765 13776 13868
refl 13769
law 13870
subst 13772 13768 13765 13869 13871
+ 13745 1
+ 5 13863
= 13873 13874
spec 22 13727 10380
spec 13875 51 13876
subst 13764 13769 13766 13872 13877
subst 13764 13766 13756 13767 13878
refl 13760
law 13880
subst 13763 13759 13756 13879 13881
+ 13746 1
+ 5 13873
= 13883 13884
spec 22 13728 10380
spec 13885 51 13886
subst 13755 13760 13757 13882 13887
subst 13755 13757 13730 13758 13888
refl 13751
law 13890
subst 13754 13750 13730 13889 13891
+ 13747 1
+ 51 13883
= 13893 13894
spec 12376 13729 12377
spec 13895 51 13896
subst 13749 13751 13731 13892 13897
s 13730
= 1 13748
+ 13730 0
s 13901
+ 13747 0
s 13903
= 13904 193
add0 13730
law 13906
refl 13902
law 13908
subst 13905 13901 13730 13907 13909
addS 13730 0
law 13911
subst 13749 13902 13899 13910 13912
refl 13740
law 13914
subst 13900 13740 13899 13913 13915
= 13737 193
= 13736 1
+ 1 13716
+ 1 13919
+ 51 13920
* 304 13921
+ 5 925
+ 5 13923
+ 51 13924
* 10594 13925
= 13926 1
+ 1 13725
+ 13921 13928
+ 5 13742
+ 13925 13930
= 13931 1
+ 13920 13928
+ 51 13933
+ 13924 13930
+ 51 13935
= 13936 304
= 13935 1
+ 13919 13928
+ 1 13939
+ 13923 13930
+ 5 13941
= 13942 8
= 13941 1
+ 13716 13928
+ 1 13945
+ 925 13930
+ 5 13947
= 13948 8
+ 925 8
+ 5 13786
= 13950 13951
spec 13793 1 13794
spec 13952 13725 13953
refl 13946
law 13955
subst 13949 13945 13727 13954 13956
+ 13923 1
= 13958 13951
spec 22 13716 10380
spec 13959 13928 13960
subst 13944 13946 13728 13957 13961
refl 13940
law 13963
subst 13943 13939 13728 13962 13964
+ 13924 1
+ 5 13958
= 13966 13967
spec 22 13919 10380
spec 13968 13928 13969
subst 13938 13940 13729 13965 13970
refl 13934
law 13972
subst 13937 13933 13729 13971 13973
+ 13925 1
+ 51 13966
= 13975 13976
spec 12376 13920 12377
spec 13977 13928 13978
subst 13932 13934 13730 13974 13979
* 51 13921
* 1 13921
+ 13981 13982
* 51 13925
* 5 13925
+ 13984 13985
= 13986 1
+ 13921 13982
+ 13925 13985
= 13989 13975
= 13985 1
* 1 13920
+ 52 13992
* 5 13924
+ 10431 13994
= 13995 1
+ 1 13992
+ 5 13994
= 13998 8
= 13994 1
* 1 13919
+ 13716 14001
* 5 13923
+ 925 14003
= 14004 13786
* 5 8
+ 925 59
= 14006 14007
spec 73 1 10484
spec 14008 13716 14009
refl 14002
law 14011
subst 14005 14001 13724 14010 14012
spec 14008 13919 14009
subst 14000 14002 13725 14013 14014
refl 13997
law 14016
subst 13999 13992 13725 14015 14017
+ 1 13994
= 13995 14019
refl 13993
law 14021
subst 14020 52 1 10492 14022
subst 13996 13997 13928 14018 14023
spec 10499 13920 10500
subst 13991 13993 13928 14024 14025
refl 13988
law 14027
subst 13990 13982 13928 14026 14028
+ 1 13985
= 13986 14030
= 13984 1
* 51 13920
+ 12501 14033
* 51 13924
+ 12501 14035
= 14036 1
+ 51 14033
+ 51 14035
= 14039 304
= 14035 1
* 51 13919
+ 55 14042
* 51 13923
+ 218 14044
= 14045 1
+ 1 14042
+ 5 14044
= 14048 8
= 14044 1
* 51 13716
+ 55 14051
* 51 925
+ 218 14053
= 14054 1
+ 1 14051
+ 5 14053
= 14057 8
spec 56 13716 1825
refl 14056
law 14060
subst 14058 14051 13716 14059 14061
+ 1 14053
= 14054 14063
refl 14052
law 14065
subst 14064 55 1 10960 14066
subst 14055 14056 13919 14062 14067
spec 11813 1 11814
spec 11812 13716 14069
subst 14050 14052 13919 14068 14070
refl 14047
law 14072
subst 14049 14042 13919 14071 14073
+ 1 14044
= 14045 14075
refl 14043
law 14077
subst 14076 55 1 10960 14078
subst 14046 14047 13920 14074 14079
spec 11812 13919 14069
subst 14041 14043 13920 14080 14081
refl 14038
law 14083
subst 14040 14033 13920 14082 14084
+ 1 14035
= 14036 14086
refl 14034
law 14088
subst 14087 12501 51 12516 14089
subst 14037 14038 13921 14085 14090
spec 12523 13920 12524
subst 14032 14034 13921 14091 14092
refl 13983
law 14094
subst 14031 13981 13921 14093 14095
subst 13987 13988 13929 14029 14096
spec 10598 1 10599
spec 10597 13921 14098
subst 13927 13983 13929 14097 14099
subst 13927 13929 13730 13980 14100
* 304 13732
* 10594 13735
= 14103 10595
= 13735 1
* 304 304
* 10594 10594
= 14107 1
+ 304 13919
spec 12375 13919 12959
* 1 304
+ 12521 14111
* 51 10594
* 5 10594
+ 14113 14114
= 14115 1
+ 304 14111
+ 10594 14114
= 14118 12374
= 14114 1
+ 52 13716
+ 10431 925
+ 1 925
= 14122 14123
refl 14121
law 14125
subst 14124 52 1 10492 14126
spec 10499 1 10500
subst 14120 14121 13919 14127 14128
refl 14117
law 14130
subst 14119 14111 13919 14129 14131
+ 1 14114
= 14115 14133
= 14113 1
+ 12501 218
= 14136 1
+ 51 55
+ 51 218
= 14139 304
refl 14138
law 14141
subst 14140 55 1 10960 14142
+ 1 218
= 14136 14144
refl 12522
law 14146
subst 14145 12501 51 12516 14147
subst 14137 14138 304 14143 14148
spec 12523 1 12524
subst 14135 12522 304 14149 14150
refl 14112
law 14152
subst 14134 12521 304 14151 14153
subst 14116 14117 14109 14132 14154
spec 10597 304 14098
subst 14108 14112 14109 14155 14156
subst 14108 14109 13921 14110 14157
* 304 193
* 10594 6
= 14160 10595
refl 14159
law 14162
subst 14161 193 304 12982 14163
* 1 6
= 13735 14165
refl 13732
law 14167
subst 14166 193 304 12982 14168
subst 14105 14159 14106 14164 14169
subst 14105 14106 13921 14158 14170
refl 14102
law 14172
subst 14104 13732 13921 14171 14173
* 1 13735
= 13736 14175
refl 13733
law 14177
subst 14176 193 304 12982 14178
subst 13918 14102 13922 14174 14179
subst 13918 13922 13730 14101 14180
refl 13734
law 14182
subst 13917 13733 13730 14181 14183
subst 13739 13899 13740 13916 14184
subst 13739 13740 13731 13898 14185
subst 13738 13734 13731 14186 14183
+ 51 304
+ 51 13919
* 14188 14189
+ 51 10594
+ 51 13923
* 14191 14192
= 14193 1
+ 1 13928
+ 51 14195
+ 14189 14196
+ 5 13930
+ 51 14198
+ 14192 14199
= 14200 1
+ 13919 14196
+ 51 14202
+ 13923 14199
+ 51 14204
= 14205 304
= 14204 1
+ 13716 14196
+ 1 14208
+ 925 14199
+ 5 14210
= 14211 8
= 14210 1
+ 13716 14195
+ 51 14214
+ 925 14198
+ 51 14216
= 14217 304
= 14216 1
spec 13952 13928 13953
subst 14219 13946 13728 13957 14220
refl 14215
law 14222
subst 14218 14214 13728 14221 14223
spec 13788 14195 13795
subst 14213 14215 13756 14224 14225
refl 14209
law 14227
subst 14212 14208 13756 14226 14228
spec 13959 14196 13960
subst 14207 14209 13757 14229 14230
subst 14207 13757 13730 13758 14231
refl 14203
law 14233
subst 14206 14202 13730 14232 14234
+ 14192 1
+ 51 13958
= 14236 14237
spec 12376 13919 12377
spec 14238 14196 14239
subst 14201 14203 13731 14235 14240
* 51 14189
* 304 14189
+ 14242 14243
* 51 14192
* 10594 14192
+ 14245 14246
= 14247 1
+ 14189 14243
+ 14192 14246
= 14250 14236
= 14246 1
+ 1 13724
+ 14189 14253
+ 5 13741
+ 14192 14255
= 14256 1
+ 13919 14253
+ 51 14258
+ 13923 14255
+ 51 14260
= 14261 304
= 14260 1
+ 13716 14253
+ 1 14264
+ 925 14255
+ 5 14266
= 14267 8
spec 13952 13724 13953
refl 14265
law 14270
subst 14268 14264 13928 14269 14271
spec 13959 14253 13960
subst 14263 14265 14195 14272 14273
refl 14259
law 14275
subst 14262 14258 14195 14274 14276
spec 14238 14253 14239
subst 14257 14259 14196 14277 14278
* 1 14189
+ 14242 14280
* 5 14192
+ 14245 14282
= 14283 1
+ 14189 14280
+ 14192 14282
= 14286 14236
= 14282 1
+ 52 14001
+ 10431 14003
= 14290 1
+ 1 14001
+ 5 14003
= 14293 8
refl 14292
law 14295
subst 14294 14001 13724 14010 14296
+ 1 14003
= 14290 14298
refl 14289
law 14300
subst 14299 52 1 10492 14301
subst 14291 14292 14253 14297 14302
spec 10499 13919 10500
subst 14288 14289 14253 14303 14304
refl 14285
law 14306
subst 14287 14280 14253 14305 14307
+ 1 14282
= 14283 14309
= 14245 1
+ 12501 14042
+ 12501 14044
= 14313 1
+ 51 14042
+ 51 14044
= 14316 304
refl 14315
law 14318
subst 14317 14042 13919 14071 14319
= 14313 14075
refl 14312
law 14322
subst 14321 12501 51 12516 14323
subst 14314 14315 14189 14320 14324
spec 12523 13919 12524
subst 14311 14312 14189 14325 14326
refl 14281
law 14328
subst 14310 14242 14189 14327 14329
subst 14284 14285 14254 14308 14330
spec 10597 14189 14098
subst 14252 14281 14254 14331 14332
subst 14252 14254 14196 14279 14333
refl 14249
law 14335
subst 14251 14243 14196 14334 14336
+ 1 14246
= 14247 14338
refl 14244
law 14340
subst 14339 14242 14189 14327 14341
subst 14248 14249 14197 14337 14342
* 14191 1
+ 55 10595
= 14344 14345
spec 10598 304 10599
spec 14346 14189 14347
subst 14194 14244 14197 14343 14348
subst 14194 14197 13731 14241 14349
* 193 1
s 14351
* 14188 14352
* 14191 13721
= 14354 14344
= 13721 1
+ 13919 51
+ 13923 51
= 14358 1
+ 51 13716
+ 1 14360
spec 11845 13716 11847
+ 13716 51
+ 1 14363
+ 925 51
+ 5 14365
= 14366 8
= 13786 14123
spec 15 13716 1825
spec 14368 51 14369
refl 14364
law 14371
subst 14367 14363 14360 14370 14372
spec 13959 51 13960
subst 14359 14364 14361 14373 14374
subst 14359 14361 14189 14362 14375
s 13919
= 1 14358
+ 13919 0
s 14379
+ 13923 0
s 14381
= 14382 193
add0 13919
law 14384
refl 14380
law 14386
subst 14383 14379 13919 14385 14387
addS 13919 0
law 14389
subst 14359 14380 14377 14388 14390
refl 14357
law 14392
subst 14378 14357 14377 14391 14393
= 13721 193
= 13720 1
* 304 1
* 10594 5
= 14398 1
+ 55 13716
+ 218 925
= 14401 14123
refl 14400
law 14403
subst 14402 55 1 10960 14404
spec 10597 1 14098
subst 14399 14400 13919 14405 14406
= 13720 64
refl 14351
law 14409
subst 14408 193 304 12982 14410
subst 14396 14397 13919 14407 14411
refl 14352
law 14413
subst 14395 14351 13919 14412 14414
subst 14356 14377 14357 14394 14415
subst 14356 14357 14189 14376 14416
refl 14353
law 14418
subst 14355 14352 14189 14417 14419
* 1 13721
= 13722 14421
s 193
= 6861 1
+ 304 51
+ 10594 51
= 14426 1
+ 51 12963
+ 51 1878
= 14429 304
refl 14428
law 14431
subst 14430 12963 304 12965 14432
spec 12375 51 12959
subst 14427 14428 14188 14433 14434
s 304
= 1 14426
+ 304 0
s 14438
+ 10594 0
s 14440
= 14441 193
add0 304
law 14443
refl 14439
law 14445
subst 14442 14438 304 14444 14446
addS 304 0
law 14448
subst 14427 14439 14436 14447 14449
refl 14425
law 14451
subst 14437 14425 14436 14450 14452
= 6861 193
refl 14423
law 14455
subst 14454 193 304 12982 14456
subst 14424 14436 14425 14453 14457
subst 14424 14425 14188 14435 14458
* 14423 14352
refl 14460
law 14461
subst 14422 14423 14188 14459 14462
subst 13723 14353 14190 14420 14463
subst 13723 14190 13731 14350 14464
subst 13723 13731 13734 14187 14465
subst 13719 193 5 6715 14466
mp 13712 13713 14467
intro 14468
mp 13709 1825 14469
intro 14470
gen 14471
mp 196 13702 14472
intro 14473
dne 14474
intro 14475
gen 14476
mp 933 13700 14477
intro 14478
mp 308 5065 1825
mp 2306 14480 5072
intro 14481
mp 192 6710 14482
intro 14483
gen 14484
mp 924 14479 14485
intro 14486
imp 1263 908
imp 308 14488
all 14489
imp 14490 912
imp 14491 89
imp 14492 89
imp 308 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 920 14498
all 14499
imp 1306 908
imp 308 14501
all 14502
imp 14503 200
imp 14504 89
imp 14505 89
imp 308 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
ind 920
= 59 168
imp 14513 89
all 14514
imp 14515 89
imp 1306 14516
imp 308 14517
all 14518
imp 102 89
imp 14519 14520
imp 14521 89
imp 14522 89
imp 483 14523
imp 14524 89
spec 14509 193 1825
mp 483 1825 12906
spec 4177 0 4180
mp 308 14528 1825
mp 1306 14529 1825
mp 1302 6837 14530
intro 14531
dne 14532
intro 14533
intro 14534
gen 14535
mp 14519 1825 14536
mp 102 14537 9740
intro 14538
mp 14522 14527 14539
intro 14540
mp 14525 14526 14541
intro 14542
mp 14511 14512 14543
imp 7005 908
imp 308 14545
all 14546
imp 14547 6742
imp 14548 89
imp 14549 89
imp 308 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
* 5 168
= 304 14556
imp 14557 89
all 14558
imp 14559 89
* 17 329
= 59 14561
imp 14562 89
all 14563
imp 14564 89
imp 1263 14565
imp 308 14566
all 14567
= 113 14556
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14568 14573
imp 14574 89
imp 14575 89
imp 14560 14576
imp 14577 89
spec 14553 14165 1825
spec 816 1 1825
spec 815 6 14580
mp 308 14581 1825
mp 1259 14582 7039
mp 14560 1825 14583
= 1 168
imp 14585 89
= 70 112
imp 14587 89
all 14588
imp 14589 89
= 70 148
imp 14591 89
all 14592
imp 14593 89
imp 14590 14594
spec 893 1 1825
spec 892 5 14596
spec 14595 168 14597
imp 562 993
imp 308 14599
spec 14600 1 1825
mp 308 14601 1825
spec 895 17 12209
spec 209 168 12207
mp 1263 14604 1825
mp 14586 14605 1825
mp 628 14603 14606
mp 451 14602 14607
mp 908 14598 14608
mp 14565 1825 14609
intro 14610
= 64 14556
spec 14563 5 1825
= 6632 14561
subst 2328 1 168 1825 2473
* 1 329
= 616 14616
spec 66 168 1825
spec 14617 5 14618
subst 14614 168 1 14615 14619
mp 14612 14613 14620
intro 14621
mp 14565 1825 14622
intro 14623
mp 14586 14611 14624
intro 14625
dne 14626
intro 14627
intro 14628
gen 14629
mp 14568 1825 14630
= 8 14556
imp 14632 89
all 14633
imp 14634 89
spec 6563 1 6564
spec 4804 14165 14636
mp 121 14637 1825
spec 903 1 1825
spec 902 6 14639
mp 1259 14640 7039
mp 14635 14638 14641
mp 14572 14631 14642
intro 14643
mp 14575 14584 14644
intro 14645
mp 14578 14579 14646
intro 14647
intro 14648
mp 121 1825 1825
intro 14650
intro 14651
mp 913 1825 14652
intro 14653
dne 14654
mp 121 14649 14655
intro 14656
mp 911 1825 1825
intro 14658
intro 14659
mp 913 1825 14660
intro 14661
dne 14662
mp 911 14657 14663
intro 14664
mp 914 1825 1825
intro 14666
intro 14667
mp 916 1825 14668
intro 14669
dne 14670
mp 914 14665 14671
intro 14672
mp 916 1825 9066
intro 14674
dne 14675
mp 308 14673 14676
intro 14677
mp 917 14678 1825
mp 14555 1825 14679
intro 14680
gen 14681
mp 919 1825 14682
intro 14683
dne 14684
intro 14685
gen 14686
mp 14500 14544 14687
gen 14688
mp 922 14487 14689
intro 14690
+ 10434 1
= 14692 69
imp 14693 89
all 14694
imp 14695 89
= 25 10434
imp 14697 89
all 14698
imp 14699 89
= 113 11232
imp 14701 89
all 14702
imp 14703 89
+ 11232 1
= 14705 5
imp 14706 89
all 14707
imp 14708 89
imp 14709 121
imp 14704 14710
spec 4805 10431 4806
spec 14711 59 14712
= 5 10431
imp 1885 121
spec 110 5 1825
spec 14715 10431 14716
= 1 10434
refl 10431
law 14719
subst 14718 10431 5 5618 14720
mp 14714 14717 14721
mp 14700 14713 14722
= 14705 148
imp 14724 89
all 14725
imp 14726 89
imp 308 14727
imp 2805 14728
= 147 5167
imp 14730 89
all 14731
imp 14732 89
imp 108 14733
imp 3940 14734
all 14735
= 1501 112
imp 14737 89
all 14738
imp 14739 89
* 252 17
+ 14741 1
= 14742 148
imp 14743 89
all 14744
imp 14745 89
imp 108 14746
imp 14740 14747
all 14748
all 14749
spec 157 5 1825
spec 14750 5 14751
spec 14736 51 14752
spec 14729 1 14753
mp 2772 14754 3024
mp 308 14755 1825
mp 14696 14723 14756
intro 14757
gen 14758
gen 14759
mp 904 14691 14760
intro 14761
+ 1763 1
= 14763 1878
imp 14764 89
all 14765
imp 14766 89
= 5972 18
imp 14768 89
all 14769
imp 14770 89
imp 14771 4802
all 14772
spec 166 5 1825
spec 14773 1 14774
spec 164 51 14775
= 169 1878
imp 14777 89
all 14778
imp 14779 89
= 14763 168
imp 14781 89
all 14782
imp 14783 89
+ 1766 1
= 14785 329
imp 14786 89
all 14787
imp 14788 89
= 14785 5
imp 14790 89
all 14791
imp 14792 89
imp 1884 14793
imp 14789 14794
+ 1771 1
= 14796 17
imp 14797 89
all 14798
imp 14799 89
= 14796 5
imp 14801 89
all 14802
imp 14803 89
imp 108 14804
imp 14800 14805
all 14806
spec 125 1878 1825
spec 14807 6 14808
spec 14795 12963 14809
= 1878 6
imp 12937 14793
spec 110 1878 1825
spec 14812 6 14813
refl 6
law 14815
subst 14585 6 10594 12952 14816
subst 12937 10594 6 14817 12936
mp 14811 14814 14818
mp 14784 14810 14819
= 7 1878
imp 14821 89
all 14822
imp 14823 89
= 330 168
imp 14825 89
all 14826
imp 14827 89
imp 186 1884
imp 14828 14829
spec 9151 193 9152
spec 14830 12963 14831
mp 173 14832 1825
= 193 12963
imp 12962 186
spec 110 193 1825
spec 14835 12963 14836
subst 12966 12963 304 12965 12980
subst 12962 304 12963 14838 12982
mp 14834 14837 14839
mp 14824 14833 14840
mp 14780 14820 14841
mp 14767 14776 14842
intro 14843
gen 14844
gen 14845
mp 897 14762 14846
intro 14847
= 5092 934
imp 14849 89
all 14850
imp 14851 89
* 112 64
= 14853 69
spec 14850 64 1825
* 127 1307
= 14856 1
* 882 5
* 5167 17
= 14859 6632
refl 14858
law 14861
subst 14860 882 17 1825 14862
= 1 14859
spec 5847 5 5854
subst 14864 14858 14853 14865 14862
subst 14857 14858 69 14863 14866
mp 14854 14855 14867
intro 14868
mp 14852 1825 14869
intro 14870
gen 14871
mp 885 1825 14872
intro 14873
dne 14874
intro 14875
gen 14876
gen 14877
gen 14878
mp 894 14848 14879
intro 14880
= 7 355
imp 14882 89
all 14883
imp 14884 89
imp 503 505
imp 393 505
imp 6278 1833
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 387 14892
imp 495 14893
imp 14894 89
imp 14887 14895
imp 14896 89
imp 14897 89
imp 14886 14898
imp 14899 89
imp 859 14900
imp 204 14901
imp 797 14902
imp 387 14903
imp 495 14904
imp 1678 1715
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 499 14910
imp 1500 14911
imp 14912 89
imp 506 14913
imp 14914 89
imp 14915 89
imp 1663 14916
imp 14917 89
imp 1829 14918
imp 451 14919
imp 1394 14920
imp 499 14921
imp 1500 14922
all 14923
= 563 310
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 562 14929
imp 14930 89
imp 14931 89
imp 2541 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 499 14937
imp 1908 14938
imp 14939 89
imp 506 14940
imp 14941 89
imp 14942 89
imp 2526 14943
imp 14944 89
imp 1857 14945
imp 451 14946
imp 1707 14947
imp 499 14948
imp 1908 14949
all 14950
all 14951
spec 592 17 1825
spec 14952 1 14953
spec 14924 5 14954
spec 14905 1 14955
mp 383 14956 1825
imp 797 308
imp 1394 308
all 14959
spec 835 17 1825
spec 4191 17 4192
mp 4189 14962 4194
mp 383 14963 1825
mp 499 14961 14964
spec 14960 5 14965
spec 14958 1 14966
mp 831 14967 1825
mp 308 14957 14968
mp 831 14969 1825
mp 92 14970 11946
+ 219 1
= 14972 355
imp 14973 89
all 14974
imp 14975 89
= 7 219
imp 14977 89
all 14978
imp 14979 89
= 169 7711
imp 14981 89
all 14982
imp 14983 89
+ 7711 1
= 14985 5
imp 14986 89
all 14987
imp 14988 89
imp 14989 186
imp 14984 14990
s 55
spec 11985 14992 11986
spec 14991 6632 14993
= 193 14992
spec 14835 14992 14836
= 1 219
= 219 1
= 219 193
refl 14992
law 15000
subst 14999 55 1 10960 15001
subst 14998 193 12963 12981 15002
subst 14998 12963 304 12965 15003
subst 14997 14992 304 15004 15001
subst 12962 304 14992 15005 12982
mp 14995 14996 15006
mp 14980 14994 15007
= 6538 355
imp 15009 89
all 15010
imp 15011 89
= 14972 148
imp 15013 89
all 15014
imp 15015 89
= 14985 146
imp 15017 89
all 15018
imp 15019 89
imp 6554 14989
imp 15020 15021
+ 7673 1
= 15023 17
imp 15024 89
all 15025
imp 15026 89
= 15023 5
imp 15028 89
all 15029
imp 15030 89
imp 108 15031
imp 15027 15032
all 15033
spec 125 14992 1825
spec 15034 70 15035
spec 15022 6632 15036
= 14985 5167
imp 15038 89
all 15039
imp 15040 89
imp 108 15041
imp 387 15042
imp 495 15043
= 14985 5848
imp 15045 89
all 15046
imp 15047 89
imp 108 15048
imp 387 15049
imp 1500 15050
all 15051
= 14985 148
imp 15053 89
all 15054
imp 15055 89
imp 108 15056
imp 387 15057
imp 383 15058
all 15059
all 15060
spec 852 51 1825
spec 15061 17 15062
spec 15052 1 15063
spec 15044 1 15064
mp 383 15065 1825
mp 308 15066 14968
mp 92 15067 11946
mp 15016 15037 15068
spec 6583 6632 6584
mp 12419 15070 12453
mp 15012 15069 15071
mp 14976 15008 15072
mp 14885 14971 15073
intro 15074
intro 15075
gen 15076
gen 15077
gen 15078
mp 881 14881 15079
intro 15080
+ 13037 1
= 15082 148
imp 15083 89
all 15084
imp 15085 89
= 842 13037
imp 15087 89
all 15088
imp 15089 89
= 1405 8753
imp 15091 89
all 15092
imp 15093 89
+ 8753 1
= 15095 5
imp 15096 89
all 15097
imp 15098 89
= 1405 5
imp 15100 89
all 15101
imp 15102 89
imp 15099 15103
imp 15094 15104
= 5750 17
imp 15106 89
all 15107
imp 15108 89
= 5750 5
imp 15110 89
all 15111
imp 15112 89
imp 108 15113
imp 15109 15114
all 15115
spec 125 12321 1825
spec 15116 4721 15117
spec 15105 70 15118
+ 146 51
+ 15120 1
= 15121 13037
imp 15122 89
all 15123
imp 15124 89
= 842 15120
imp 15126 89
all 15127
imp 15128 89
+ 1403 51
= 1405 15130
imp 15131 89
all 15132
imp 15133 89
+ 15130 1
= 15135 5
imp 15136 89
all 15137
imp 15138 89
imp 15139 15103
imp 15134 15140
+ 148 51
spec 15116 15142 15117
spec 15141 4721 15143
= 12321 15142
= 841 1
imp 15146 15103
spec 110 12321 1825
spec 15147 15142 15148
= 1 15120
= 15120 1
spec 13228 51 13229
= 15120 12963
refl 15142
law 15154
subst 15153 148 355 11743 15155
subst 15151 12548 12341 15152 15156
subst 15150 15142 12341 15157 15155
s 355
+ 7545 51
= 1 15160
= 15160 1
+ 7545 0
s 15163
= 15164 193
add0 355
law 15166
refl 12554
law 15168
subst 15165 12553 355 15167 15169
addS 355 0
law 15171
subst 15162 12554 15159 15170 15172
refl 12548
law 15174
subst 15161 12548 15159 15173 15175
= 841 193
refl 12321
law 15178
subst 15177 148 355 11743 15179
subst 15146 15159 12548 15176 15180
subst 15146 12548 12341 15152 15181
subst 15146 12341 15142 15158 15182
mp 15145 15149 15183
mp 15129 15144 15184
+ 146 17
+ 15186 1
= 15187 13037
imp 15188 89
all 15189
imp 15190 89
= 15121 15186
imp 15192 89
all 15193
imp 15194 89
+ 1403 112
= 15135 15196
imp 15197 89
all 15198
imp 15199 89
+ 15196 1
= 15201 5
imp 15202 89
all 15203
imp 15204 89
imp 15205 15139
imp 15200 15206
+ 5748 51
+ 15208 1
= 15209 17
imp 15210 89
all 15211
imp 15212 89
= 15209 5
imp 15214 89
all 15215
imp 15216 89
imp 108 15217
imp 15213 15218
all 15219
+ 148 5
spec 125 15142 1825
spec 15220 15221 15222
spec 15207 4721 15223
= 147 146
imp 15225 89
all 15226
imp 15227 89
+ 1403 1
= 15229 1403
imp 15230 89
all 15231
imp 15232 89
+ 1403 5
= 15135 15234
imp 15235 89
all 15236
imp 15237 89
imp 308 15238
imp 15233 15239
+ 5748 1
= 15241 5748
imp 15242 89
all 15243
imp 15244 89
+ 5748 17
+ 15246 1
+ 5748 5
= 15247 15248
imp 15249 89
all 15250
imp 15251 89
imp 108 15252
imp 15245 15253
all 15254
* 309 252
+ 15256 1
= 15257 112
imp 15258 89
all 15259
imp 15260 89
+ 15256 17
+ 15262 1
= 15263 135
imp 15264 89
all 15265
imp 15266 89
imp 108 15267
imp 15261 15268
all 15269
all 15270
spec 144 148 1825
spec 15271 148 15272
spec 15255 51 15273
spec 15240 5 15274
spec 92 148 1825
mp 15228 15275 15276
mp 387 15277 1825
mp 15195 15224 15278
= 15221 4721
= 15186 1
imp 15281 15205
spec 110 15221 1825
spec 15282 4721 15283
= 1 13037
subst 15285 4721 13360 13510 13508
+ 355 5
spec 13228 5 13229
= 15186 42
refl 15221
law 15290
subst 15289 148 355 11743 15291
subst 15281 15287 13360 15288 15292
subst 15281 13360 4721 15286 15293
mp 15280 15284 15294
mp 15191 15279 15295
mp 15125 15185 15296
mp 15090 15119 15297
= 15095 5167
imp 15299 89
all 15300
imp 15301 89
imp 121 15302
imp 4317 15303
* 748 17
+ 15305 1
= 15306 5848
imp 15307 89
all 15308
imp 15309 89
imp 108 15310
imp 4363 15311
all 15312
* 1933 17
+ 15314 1
= 15315 148
imp 15316 89
all 15317
imp 15318 89
imp 108 15319
imp 4412 15320
all 15321
all 15322
spec 157 329 1825
spec 15323 17 15324
spec 15313 5 15325
spec 15304 1 15326
mp 840 15327 1825
mp 108 15328 1825
mp 15086 15298 15329
intro 15330
intro 15331
intro 15332
gen 15333
gen 15334
gen 15335
gen 15336
mp 853 15081 15337
intro 15338
imp 783 308
all 15340
imp 833 15341
all 15342
imp 720 308
all 15344
ind 833
imp 354 721
spec 723 5 1825
spec 15347 1 15348
mp 720 15349 1825
subst 2328 1 51 15350 2473
spec 92 51 1825
subst 308 51 1 15351 15352
intro 15353
gen 15354
mp 15345 15346 15355
= 5 5837
imp 15357 89
imp 6278 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 6219 15363
imp 5667 89
imp 5477 15365
all 15366
spec 808 17 1825
spec 15367 5 15368
spec 15364 1 15369
mp 783 15370 1825
mp 799 1825 1825
intro 15372
intro 15373
mp 801 1825 15374
intro 15375
dne 15376
subst 4018 5 798 15377 4065
spec 815 112 14580
imp 6278 308
spec 15380 1 1825
mp 797 1825 1825
intro 15382
intro 15383
mp 801 1825 15384
intro 15385
dne 15386
mp 797 15381 15387
mp 308 15379 15388
mp 945 15389 1825
subst 308 798 5 15378 15390
mp 387 1825 15391
intro 15392
gen 15393
mp 804 15371 15394
intro 15395
dne 15396
intro 15397
gen 15398
intro 15399
gen 15400
mp 15343 15356 15401
intro 15402
gen 15403
mp 836 15339 15404
intro 15405
+ 12501 1
= 15407 69
imp 15408 89
all 15409
imp 15410 89
= 304 12501
imp 15412 89
all 15413
imp 15414 89
= 15407 5
imp 15416 89
all 15417
imp 15418 89
imp 15419 308
imp 15415 15420
spec 4178 12501 4179
spec 15421 59 15422
= 51 12501
= 51 1
imp 15425 308
spec 110 51 1825
spec 15426 12501 15427
= 1 12501
refl 12501
law 15430
subst 15429 12501 51 12516 15431
mp 15424 15428 15432
mp 15415 15423 15433
= 15407 148
imp 15435 89
all 15436
imp 15437 89
imp 308 15438
imp 499 15439
= 9966 5167
imp 15441 89
all 15442
imp 15443 89
imp 108 15444
imp 945 15445
all 15446
spec 9981 5 9982
spec 15447 51 15448
spec 15440 1 15449
mp 387 15450 1825
mp 308 15451 1825
mp 15411 15434 15452
intro 15453
intro 15454
gen 15455
gen 15456
mp 817 15406 15457
intro 15458
imp 6284 89
= 112 4260
imp 15461 89
imp 6322 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
s 13571
= 7 15468
imp 15469 89
all 15470
imp 15471 89
* 1 15468
+ 15473 5
= 112 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
imp 15481 89
all 15482
imp 7642 89
all 15484
imp 15485 89
all 15486
spec 746 5 1825
spec 15487 1 15488
spec 744 112 15489
= 127 5703
imp 15491 89
imp 6421 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
spec 15495 1 1825
= 127 225
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 223 15503
imp 15504 89
= 395 244
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 242 15510
imp 15511 89
= 395 519
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 518 15517
imp 15518 89
imp 15512 15519
imp 1445 15520
all 15521
all 15522
= 169 1450
imp 15524 89
all 15525
imp 15526 89
+ 1455 17
= 127 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
imp 15535 89
imp 15523 15536
imp 15537 89
imp 15538 89
imp 15505 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
spec 6320 17 1825
= 217 7711
imp 15546 89
all 15547
imp 15548 89
+ 7716 51
= 112 15550
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 15549 15555
imp 15556 89
* 256 127
s 15558
= 403 15559
imp 15560 89
all 15561
imp 15562 89
* 1 15559
+ 15564 401
= 252 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 15563 15570
imp 15571 89
imp 1208 15572
imp 510 15573
all 15574
all 15575
imp 15576 15482
imp 15577 89
imp 15578 89
imp 15557 15579
imp 15580 89
spec 15542 5 1825
mp 15557 1825 1825
= 330 2035
imp 15584 89
all 15585
imp 15586 89
* 1264 252
s 15588
= 514 15589
imp 15590 89
all 15591
imp 15592 89
* 1 15589
+ 15594 512
= 395 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15593 15600
imp 15601 89
imp 8457 15602
imp 15587 15603
* 256 395
s 15605
= 1512 15606
imp 15607 89
all 15608
imp 15609 89
* 1 15606
+ 15611 1510
= 309 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15610 15617
imp 15618 89
imp 1084 15619
imp 4321 15620
all 15621
spec 15622 5 1825
spec 15604 1 15623
= 1999 1933
imp 15625 89
all 15626
imp 15627 89
imp 8685 1884
imp 8945 15629
spec 9151 395 9152
spec 15630 748 15631
mp 510 15632 1825
spec 102 395 1825
mp 15628 15633 15634
mp 5671 15624 15635
mp 1208 15636 1825
intro 15637
intro 15638
gen 15639
gen 15640
mp 15576 1825 15641
mp 15481 15642 1825
intro 15643
mp 15578 15583 15644
intro 15645
mp 15581 15582 15646
intro 15647
mp 15544 15545 15648
intro 15649
mp 6322 1825 15650
* 5675 17
s 15652
= 693 15653
imp 15654 89
all 15655
imp 15656 89
* 1 15653
+ 15658 691
= 112 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15657 15664
imp 15665 89
= 563 15653
imp 15667 89
all 15668
imp 15669 89
+ 15658 127
= 112 15671
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15670 15676
imp 15677 89
* 4286 112
s 15679
= 1557 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 252
= 127 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
= 7 15680
imp 15694 89
all 15695
imp 15696 89
+ 15685 5
= 127 15698
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15697 15703
imp 15704 89
imp 15705 6432
imp 15693 15706
* 4328 127
s 15708
= 169 15709
imp 15710 89
all 15711
imp 15712 89
* 1 15709
+ 15714 17
= 252 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 15713 15720
imp 15721 89
= 7 15709
imp 15723 89
all 15724
imp 15725 89
+ 15714 5
= 252 15727
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 15726 15732
imp 15733 89
imp 15734 104
imp 15722 15735
all 15736
imp 8457 104
imp 8445 15738
all 15739
all 15740
= 309 664
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 662 15746
imp 15747 89
= 309 676
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 675 15753
imp 15754 89
imp 15755 104
imp 15748 15756
all 15757
all 15758
all 15759
spec 689 17 1825
spec 15760 5 15761
spec 15741 420 15762
spec 15737 112 15763
spec 15707 4260 15764
mp 15678 15765 1825
= 1557 531
imp 15767 89
all 15768
imp 15769 89
= 1965 748
imp 15771 89
all 15772
imp 15773 89
* 748 112
s 15775
= 7 15776
imp 15777 89
all 15778
imp 15779 89
* 1 15776
+ 15781 5
= 127 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15780 15787
imp 15788 89
= 312 15680
imp 15790 89
all 15791
imp 15792 89
+ 15685 310
= 127 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15793 15799
imp 15800 89
imp 15789 15801
imp 15774 15802
imp 5671 15573
all 15804
spec 15805 127 1825
spec 15803 1 15806
spec 92 420 1825
mp 15770 15807 15808
mp 15481 15809 1825
mp 15666 15766 15810
mp 15461 15651 15811
intro 15812
mp 15464 15498 15813
intro 15814
mp 15497 1825 15815
intro 15816
gen 15817
mp 15483 15490 15818
intro 15819
dne 15820
intro 15821
mp 771 1825 1825
intro 15823
intro 15824
mp 773 1825 15825
intro 15826
dne 15827
mp 771 15822 15828
intro 15829
mp 755 1825 1825
intro 15831
intro 15832
mp 773 1825 15833
intro 15834
dne 15835
mp 755 15830 15836
intro 15837
mp 774 1825 1825
intro 15839
intro 15840
mp 776 1825 15841
intro 15842
dne 15843
mp 774 15838 15844
intro 15845
mp 776 1825 8347
intro 15847
dne 15848
mp 232 15846 15849
intro 15850
mp 777 15851 1825
mp 15467 1825 15852
intro 15853
gen 15854
mp 779 1825 15855
intro 15856
dne 15857
mp 15460 1825 15858
intro 15859
gen 15860
mp 782 1825 15861
intro 15862
dne 15863
intro 15864
gen 15865
gen 15866
gen 15867
mp 809 15459 15868
intro 15869
imp 651 89
all 15871
+ 1032 5
= 15873 17
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 675 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
* 193 5
spec 735 15884 1825
spec 15883 17 15885
imp 683 89
all 15887
imp 15888 89
spec 15887 1 1825
= 15873 252
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 675 15895
imp 15896 89
imp 15897 683
* 958 1
+ 15899 5
= 15900 395
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 7510 15905
imp 15906 89
imp 15907 7519
all 15908
= 644 309
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 242 15914
imp 15915 89
= 309 244
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 242 15921
imp 15922 89
imp 15916 15923
all 15924
all 15925
spec 740 112 1825
spec 15926 17 15927
spec 15909 5 15928
spec 15898 1 15929
mp 651 15930 1825
mp 251 15890 15931
intro 15932
mp 15889 1825 15933
intro 15934
gen 15935
mp 15872 15886 15936
intro 15937
dne 15938
gen 15939
gen 15940
gen 15941
mp 747 15870 15942
intro 15943
mp 242 1825 1825
intro 15945
intro 15946
mp 650 1825 15947
intro 15948
dne 15949
mp 242 1825 15950
mp 648 1825 1825
intro 15952
intro 15953
mp 650 1825 15954
intro 15955
dne 15956
spec 666 1 1825
= 252 1
+ 9851 17
= 15960 42
= 1032 663
spec 66 238 1825
spec 15962 1 15963
refl 644
law 15965
subst 15961 643 243 15964 15966
= 1 15960
subst 15968 644 127 1825 15966
subst 15959 644 244 15967 15969
mp 245 15958 15970
intro 15971
mp 668 1825 15972
intro 15973
gen 15974
mp 647 15957 15975
intro 15976
dne 15977
mp 248 15951 15978
intro 15979
intro 15980
gen 15981
gen 15982
gen 15983
gen 15984
mp 741 15944 15985
intro 15986
= 629 168
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 628 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 734 15997
all 15998
= 7 168
imp 16000 89
all 16001
imp 16002 89
+ 13703 5
= 16004 0
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16003 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
ind 734
+ 58 0
= 16016 0
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 483 16021
imp 16022 89
spec 16012 0 1825
* 193 0
+ 16025 0
= 16026 0
spec 16018 0 1825
* 6 0
+ 16029 0
= 16030 1
mul0 193
law 16032
add0 16025
law 16034
subst 16031 16025 0 16033 16035
mp 16027 16028 16036
intro 16037
mp 16020 14527 16038
intro 16039
mp 16023 16024 16040
intro 16041
mp 16014 16015 16042
+ 600 5
= 16044 329
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 12007 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
mp 728 1825 1825
intro 16055
intro 16056
mp 730 1825 16057
intro 16058
dne 16059
+ 13110 5
= 16061 420
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 12089 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
= 6 329
imp 16072 89
= 7750 420
imp 16074 89
all 16075
imp 16076 89
+ 600 168
= 16078 329
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
imp 16077 16083
imp 16084 89
spec 16069 6 1825
imp 12935 89
= 1265 5
imp 16088 89
all 16089
imp 16090 89
imp 16087 16091
imp 1884 16092
spec 210 6 1825
spec 16093 329 16094
mp 9104 16095 1825
mp 16073 16096 1825
mp 16077 1825 16097
+ 616 6
= 16099 168
spec 16080 1 1825
+ 421 168
= 16102 1
s 629
+ 421 17
s 16105
= 16106 193
refl 16104
law 16108
subst 16107 629 17 1825 16109
addS 616 5
law 16111
subst 16103 16104 168 16110 16112
mp 16100 16101 16113
intro 16114
mp 16082 16098 16115
intro 16116
mp 16085 16086 16117
intro 16118
mp 16071 1825 16119
intro 16120
+ 600 0
= 16122 329
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 9955 16127
imp 16128 89
spec 16069 0 1825
spec 483 112 1825
mp 9955 1825 16131
* 329 193
+ 16133 0
= 16134 168
spec 16124 193 1825
* 420 6
+ 16137 0
= 16138 1
+ 616 329
+ 421 420
= 16141 1
+ 64 1
+ 64 168
= 16143 16144
= 1 420
subst 14585 6 329 1825 14816
refl 329
law 16148
subst 16146 329 6 16147 16149
+ 58 6
refl 16151
law 16152
subst 16145 6 329 16150 16153
subst 16142 16099 168 16113 16154
mulS 329 1
law 16156
add0 16133
law 16158
subst 16139 16133 16140 16157 16159
subst 16139 16140 168 16155 16160
mp 16135 16136 16161
intro 16162
mp 16126 16132 16163
intro 16164
mp 16129 16130 16165
intro 16166
mp 16071 1825 16167
intro 16168
mp 16073 16121 16169
intro 16170
dne 16171
mp 16071 1825 16172
intro 16173
gen 16174
mp 727 16060 16175
intro 16176
dne 16177
intro 16178
mp 628 1825 1825
intro 16180
intro 16181
mp 730 1825 16182
intro 16183
dne 16184
mp 628 16179 16185
mp 16054 1825 16186
intro 16187
gen 16188
mp 733 1825 16189
intro 16190
dne 16191
intro 16192
gen 16193
mp 15999 16043 16194
gen 16195
mp 736 15987 16196
intro 16197
= 5 51
= 17 51
= 563 7711
imp 16201 89
all 16202
imp 16203 89
+ 7716 127
= 112 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16204 16210
imp 16211 89
imp 7724 3198
imp 16212 16213
= 169 7673
imp 16215 89
all 16216
imp 16217 89
+ 7678 17
= 127 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16218 16224
imp 16225 89
= 7 7673
imp 16227 89
all 16228
imp 16229 89
+ 7678 5
= 127 16231
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16230 16236
imp 16237 89
imp 16238 104
imp 16226 16239
all 16240
= 395 664
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 662 16246
imp 16247 89
= 395 676
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 675 16253
imp 16254 89
imp 16255 104
imp 16248 16256
all 16257
all 16258
all 16259
spec 689 5 1825
spec 16260 1 16261
spec 687 0 16262
spec 16241 17 16263
spec 16214 51 16264
mp 342 16265 1825
mp 232 16266 1825
intro 16267
mp 342 1825 1825
intro 16269
intro 16270
mp 710 1825 16271
intro 16272
dne 16273
mp 342 16268 16274
intro 16275
mp 709 1825 1825
intro 16277
intro 16278
mp 710 1825 16279
intro 16280
dne 16281
mp 709 16276 16282
intro 16283
mp 711 1825 1825
intro 16285
intro 16286
mp 713 1825 16287
intro 16288
dne 16289
mp 711 16284 16290
intro 16291
mp 713 1825 8347
intro 16293
dne 16294
mp 232 16292 16295
intro 16296
mp 714 16297 1825
mp 16200 1825 16298
intro 16299
gen 16300
mp 716 1825 16301
intro 16302
dne 16303
mp 16199 1825 16304
intro 16305
gen 16306
mp 719 1825 16307
intro 16308
dne 16309
intro 16310
gen 16311
gen 16312
mp 724 16198 16313
intro 16314
+ 1032 17
= 16316 252
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 662 16321
imp 16322 89
+ 10008 112
= 16324 395
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 9832 16329
imp 16330 89
= 7 9208
imp 16332 89
all 16333
imp 16334 89
+ 10008 5
= 16336 395
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16335 16341
imp 16342 89
imp 16343 1885
imp 16331 16344
+ 10020 17
= 16346 309
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 9243 16351
imp 16352 89
= 7 9239
imp 16354 89
all 16355
imp 16356 89
+ 10020 5
= 16358 309
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 16357 16363
imp 16364 89
imp 16365 104
imp 16353 16366
all 16367
= 617 400
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 615 16373
imp 16374 89
= 629 400
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 628 16380
imp 16381 89
imp 16382 104
imp 16375 16383
all 16384
all 16385
spec 641 127 1825
spec 16386 237 16387
spec 16368 5 16388
spec 16345 1 16389
+ 9213 5
= 395 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16335 16396
imp 16397 89
imp 16398 16343
+ 10042 5
= 16400 309
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 1075 16405
imp 16406 89
imp 1084 16407
all 16408
= 400 244
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 242 16414
imp 16415 89
= 644 400
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 242 16421
imp 16422 89
imp 16416 16423
all 16424
all 16425
spec 655 127 1825
spec 16426 112 16427
spec 16409 17 16428
spec 16399 5 16429
mp 671 16430 1825
mp 16323 16390 16431
spec 16399 1 16429
mp 683 16433 1825
mp 15897 16432 16434
intro 16435
intro 16436
gen 16437
gen 16438
gen 16439
gen 16440
gen 16441
mp 690 16315 16442
intro 16443
mp 250 1825 15947
intro 16445
dne 16446
mp 242 1825 16447
spec 16318 1 1825
= 15960 1
subst 16450 244 127 9773 15967
mp 645 16449 16451
intro 16452
mp 16320 1825 16453
intro 16454
gen 16455
mp 247 9763 16456
intro 16457
dne 16458
mp 648 16448 16459
intro 16460
intro 16461
gen 16462
gen 16463
gen 16464
gen 16465
mp 656 16444 16466
intro 16467
imp 602 89
all 16469
= 598 16105
= 2476 5926
= 127 112
imp 16472 16473
= 2998 13
= 252 5
imp 16475 16476
all 16477
spec 46 112 1825
spec 16478 17 16479
spec 16474 421 16480
+ 13571 127
= 16482 1
= 395 1
+ 13110 112
+ 13571 112
= 16485 16486
= 330 531
imp 16488 89
all 16489
imp 16490 89
= 563 748
imp 16492 89
all 16493
imp 16494 89
+ 532 112
= 16496 395
+ 13110 127
= 16498 395
imp 16499 204
imp 16497 16500
imp 16495 16501
= 1557 1933
imp 16503 89
all 16504
imp 16505 89
+ 1449 127
= 16507 309
* 748 1
+ 16509 252
= 16510 309
imp 16511 204
imp 16508 16512
imp 16506 16513
all 16514
= 1965 2035
imp 16516 89
all 16517
imp 16518 89
+ 1934 252
= 16520 400
* 1933 1
+ 16522 17
= 16523 400
imp 16524 204
imp 16521 16525
imp 16519 16526
all 16527
all 16528
= 563 3049
imp 16530 89
all 16531
imp 16532 89
+ 2036 112
= 16534 511
* 2035 1
+ 16536 17
= 16537 511
imp 16538 204
imp 16535 16539
imp 16533 16540
all 16541
all 16542
all 16543
= 598 1509
= 601 1509
imp 16546 204
imp 16545 16547
imp 597 16548
all 16549
all 16550
all 16551
all 16552
spec 610 252 1825
spec 16553 127 16554
spec 16544 17 16555
spec 16529 112 16556
spec 16515 1 16557
spec 16502 5 16558
mp 16491 16559 1825
mp 602 16560 1825
mp 599 16561 1825
mp 108 2596 16562
= 1557 748
imp 16564 89
all 16565
imp 16566 89
= 16482 395
= 16485 395
imp 16569 451
imp 16568 16570
imp 16567 16571
= 1965 1933
imp 16573 89
all 16574
imp 16575 89
+ 1449 252
= 16577 309
+ 16509 127
= 16579 309
imp 16580 204
imp 16578 16581
imp 16576 16582
all 16583
= 2067 2035
imp 16585 89
all 16586
imp 16587 89
+ 1934 395
= 16589 400
imp 16590 16525
imp 16588 16591
all 16592
all 16593
spec 16544 112 16555
spec 16594 17 16595
spec 16584 5 16596
spec 16572 1 16597
mp 597 16598 1825
mp 599 16599 1825
mp 602 16600 1825
mp 204 16563 16601
subst 4018 5 1 16602 4065
subst 2328 1 5 16603 2473
refl 16105
law 16605
subst 16487 5 1 16604 16606
= 1 16496
refl 601
law 16609
subst 16608 601 252 1825 16610
subst 16484 601 16105 16607 16611
subst 16483 252 16105 16612 1825
mp 16471 16481 16613
mp 6431 1825 16614
intro 16615
gen 16616
mp 16470 1825 16617
intro 16618
dne 16619
mp 37 1825 16620
intro 16621
gen 16622
mp 620 1825 16623
intro 16624
dne 16625
intro 16626
mp 633 1825 1825
intro 16628
intro 16629
mp 635 1825 16630
intro 16631
dne 16632
mp 633 16627 16633
intro 16634
mp 635 1825 16182
intro 16636
dne 16637
mp 628 16635 16638
intro 16639
mp 636 16640 1825
intro 16641
mp 621 1825 1825
intro 16643
intro 16644
mp 623 1825 16645
intro 16646
dne 16647
mp 621 16642 16648
intro 16649
mp 615 1825 1825
intro 16651
intro 16652
mp 623 1825 16653
intro 16654
dne 16655
mp 615 16650 16656
intro 16657
mp 624 16658 1825
intro 16659
intro 16660
gen 16661
gen 16662
gen 16663
gen 16664
mp 642 16468 16665
intro 16666
s 16482
+ 16668 1
= 16669 16482
imp 16670 89
all 16671
imp 16672 89
spec 181 598 1825
+ 16496 1
= 16675 16482
imp 16676 89
all 16677
imp 16678 89
= 16669 16496
imp 16680 89
all 16681
imp 16682 89
+ 15775 252
s 16684
+ 16685 1
+ 15305 127
= 16686 16687
imp 16688 89
all 16689
imp 16690 89
+ 16687 1
= 16692 5
imp 16693 89
all 16694
imp 16695 89
= 16686 5
imp 16697 89
all 16698
imp 16699 89
imp 16696 16700
imp 16691 16701
* 1933 127
+ 16703 395
s 16704
+ 16705 1
= 16706 17
imp 16707 89
all 16708
imp 16709 89
= 16706 5
imp 16711 89
all 16712
imp 16713 89
imp 108 16714
imp 16710 16715
all 16716
s 598
spec 125 16718 1825
spec 16717 601 16719
spec 16702 598 16720
+ 13571 531
+ 16722 1
= 16723 16496
imp 16724 89
all 16725
imp 16726 89
= 16669 16722
imp 16728 89
all 16729
imp 16730 89
+ 15775 748
= 16686 16732
imp 16733 89
all 16734
imp 16735 89
+ 16732 1
= 16737 5
imp 16738 89
all 16739
imp 16740 89
imp 16741 16700
imp 16736 16742
spec 16717 16141 16719
spec 16743 601 16744
+ 13571 420
+ 16746 1
= 16747 16722
imp 16748 89
all 16749
imp 16750 89
= 16669 16746
imp 16752 89
all 16753
imp 16754 89
+ 15775 531
= 16686 16756
imp 16757 89
all 16758
imp 16759 89
+ 16756 1
= 16761 5
imp 16762 89
all 16763
imp 16764 89
imp 16765 16700
imp 16760 16766
+ 421 329
spec 16717 16768 16719
spec 16767 16141 16769
= 16718 16768
= 16668 1
imp 16772 16700
spec 110 16718 1825
spec 16773 16768 16774
= 1 16746
addS 421 112
law 16777
refl 16768
law 16779
subst 16776 16768 16718 16778 16780
mp 16771 16775 16781
mp 16755 16770 16782
+ 13571 1
= 16784 13571
imp 16785 89
all 16786
imp 16787 89
+ 15775 1
= 16789 15775
imp 16790 89
all 16791
imp 16792 89
+ 15775 5
= 16761 16794
imp 16795 89
all 16796
imp 16797 89
imp 1990 16798
imp 16793 16799
+ 16703 1
= 16801 16703
imp 16802 89
all 16803
imp 16804 89
+ 16703 17
+ 16806 1
+ 16703 5
= 16807 16808
imp 16809 89
all 16810
imp 16811 89
imp 108 16812
imp 16805 16813
all 16814
+ 8209 1
= 16816 112
imp 16817 89
all 16818
imp 16819 89
+ 8209 17
+ 16821 1
= 16822 135
imp 16823 89
all 16824
imp 16825 89
imp 108 16826
imp 16820 16827
all 16828
all 16829
spec 144 421 1825
spec 16830 421 16831
spec 16815 329 16832
spec 16800 420 16833
spec 92 421 1825
mp 16788 16834 16835
mp 597 16836 1825
mp 16751 16783 16837
mp 16731 16745 16838
+ 532 1
= 16840 16496
imp 16841 89
all 16842
imp 16843 89
= 16723 532
imp 16845 89
all 16846
imp 16847 89
= 16737 15305
imp 16849 89
all 16850
imp 16851 89
= 15306 5
imp 16853 89
all 16854
imp 16855 89
imp 16856 16741
imp 16852 16857
+ 16703 1933
+ 16859 1
= 16860 17
imp 16861 89
all 16862
imp 16863 89
= 16860 5
imp 16865 89
all 16866
imp 16867 89
imp 108 16868
imp 16864 16869
all 16870
spec 125 16141 1825
spec 16871 600 16872
spec 16858 601 16873
* 531 168
+ 16875 1
= 16876 532
imp 16877 89
all 16878
imp 16879 89
= 16723 16875
imp 16881 89
all 16882
imp 16883 89
* 748 329
= 16737 16885
imp 16886 89
all 16887
imp 16888 89
+ 16885 1
= 16890 5
imp 16891 89
all 16892
imp 16893 89
imp 16894 16741
imp 16889 16895
spec 16871 16137 16872
spec 16896 600 16897
= 16141 16137
= 16722 1
imp 16900 16741
spec 110 16141 1825
spec 16901 16137 16902
= 1 16875
mulS 420 5
law 16905
refl 16137
law 16907
subst 16904 16137 16141 16906 16908
mp 16899 16903 16909
mp 16884 16898 16910
= 16890 1449
imp 16912 89
all 16913
imp 16914 89
imp 1884 16915
imp 15774 16916
= 2067 1933
imp 16918 89
all 16919
imp 16920 89
= 15315 1934
imp 16922 89
all 16923
imp 16924 89
imp 108 16925
imp 16921 16926
all 16927
= 2167 112
imp 16929 89
all 16930
imp 16931 89
* 2035 17
+ 16933 1
= 16934 148
imp 16935 89
all 16936
imp 16937 89
imp 108 16938
imp 16932 16939
all 16940
all 16941
spec 157 420 1825
spec 16942 420 16943
spec 16928 6 16944
spec 16917 1 16945
mp 15770 16946 15808
mp 186 16947 1825
mp 16880 16911 16948
mp 16848 16874 16949
= 601 601
spec 16842 17 1825
mp 16951 16952 16610
intro 16953
mp 16844 16950 16954
mp 16727 16839 16955
mp 16683 16721 16956
= 601 598
= 16496 1
imp 16959 16696
spec 110 601 1825
spec 16960 598 16961
= 1 16482
refl 598
law 16964
subst 16963 598 252 1825 16965
subst 16959 252 598 16966 1825
mp 16958 16962 16967
mp 16679 16957 16968
mp 16673 16674 16969
intro 16970
imp 204 89
spec 485 5 3718
mp 16972 16973 1825
mp 186 16971 16974
intro 16975
dne 16976
intro 16977
intro 16978
intro 16979
gen 16980
gen 16981
gen 16982
gen 16983
gen 16984
gen 16985
mp 611 16667 16986
intro 16987
imp 3568 1253
imp 1500 16989
spec 6815 112 6816
spec 16990 51 16991
mp 495 16992 1825
mp 503 16993 1825
mp 6809 6810 16994
intro 16995
dne 16996
intro 16997
mp 504 1825 16998
= 113 0
imp 17000 89
all 17001
imp 17002 89
imp 1117 308
imp 945 17004
spec 4178 17 4179
spec 17005 0 17006
mp 499 17007 1825
imp 3198 1117
spec 110 17 1825
spec 17009 0 17010
mp 505 17011 1825
mp 17003 17008 17012
mp 1302 6837 17013
intro 17014
dne 17015
intro 17016
mp 506 1825 17017
spec 574 1 1825
mp 456 9169 1825
intro 17020
mp 459 7425 17021
intro 17022
mp 462 17019 17023
intro 17024
intro 17025
intro 17026
mp 578 17018 17027
intro 17028
mp 581 16999 17029
intro 17030
intro 17031
intro 17032
intro 17033
intro 17034
intro 17035
gen 17036
gen 17037
gen 17038
gen 17039
mp 593 16988 17040
intro 17041
mp 186 1825 16974
intro 17043
dne 17044
intro 17045
gen 17046
gen 17047
mp 491 17042 17048
intro 17049
imp 2328 89
spec 209 5 12207
imp 912 451
spec 206 5 1825
spec 17053 1 17054
mp 200 17055 1825
mp 204 17052 17056
spec 14715 1 14716
subst 2328 1 5 1825 2473
mp 104 17058 17059
mp 108 1825 17060
intro 17061
mp 17051 17057 17062
intro 17063
gen 17064
gen 17065
mp 487 17050 17066
intro 17067
imp 97 483
spec 175 0 1825
spec 17069 1 17070
mp 97 17071 4067
gen 17072
mp 484 17068 17073
intro 17074
mp 470 1825 1825
intro 17076
intro 17077
mp 472 1825 17078
intro 17079
dne 17080
mp 467 1825 1825
intro 17082
intro 17083
mp 469 17081 17084
intro 17085
dne 17086
mp 383 17087 1825
mp 387 17088 1825
intro 17089
intro 17090
intro 17091
gen 17092
gen 17093
gen 17094
mp 479 17075 17095
intro 17096
imp 709 276
imp 17098 89
imp 17099 89
imp 232 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
= 7 7710
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 308 17113
imp 17114 89
imp 17115 89
imp 17108 17116
imp 17117 89
spec 366 51 1825
spec 287 5 1825
mp 17108 1825 17120
= 1 7710
refl 218
law 17123
subst 17122 218 5 11802 17124
subst 186 5 218 17125 1825
mp 17112 9064 17126
intro 17127
mp 17115 17121 17128
intro 17129
mp 17118 17119 17130
intro 17131
intro 17132
intro 17133
mp 370 6805 17134
intro 17135
mp 373 6804 17136
intro 17137
intro 17138
gen 17139
gen 17140
mp 379 17097 17141
intro 17142
= 51 225
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 223 17148
imp 17149 89
= 51 244
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 242 17155
imp 17156 89
s 452
+ 17158 1
= 17159 258
imp 17160 89
all 17161
imp 17162 89
+ 263 452
= 51 17164
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 17163 17169
imp 17170 89
imp 17157 17171
imp 236 17172
all 17173
all 17174
imp 17150 89
imp 17175 17176
imp 17177 89
imp 17178 89
imp 17150 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
spec 285 51 1825
s 12501
= 217 17186
imp 17187 89
all 17188
imp 17189 89
* 1 17186
+ 17191 51
= 51 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17190 17197
imp 17198 89
* 168 51
s 17200
= 7 17201
imp 17202 89
all 17203
imp 17204 89
* 1 17201
+ 17206 5
= 51 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
+ 15159 1
* 256 51
s 17216
= 17215 17217
imp 17218 89
all 17219
imp 17220 89
* 1 17217
+ 17222 355
= 51 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 17221 17228
imp 17229 89
imp 17214 17230
imp 236 17231
all 17232
all 17233
imp 17199 89
imp 17234 17235
imp 17236 89
imp 17237 89
imp 17199 17238
imp 17239 89
spec 17182 51 1825
+ 216 0
= 17242 17186
spec 17188 0 1825
= 17242 1
+ 51 51
= 1 17186
= 17186 1
= 1 17246
= 17246 1
+ 51 0
s 17251
= 17252 193
add0 51
law 17254
refl 17252
law 17256
subst 17253 17251 51 17255 17257
addS 51 0
law 17259
subst 17250 17252 216 17258 17260
refl 17246
law 17262
subst 17249 17246 216 17261 17263
= 17186 193
refl 17186
law 17266
subst 17265 12501 51 12516 17267
subst 17248 216 17246 17264 17268
subst 17247 17186 17246 17269 17267
+ 17246 0
add0 17246
law 17272
= 17242 12968
refl 17242
law 17275
subst 17274 216 17246 17264 17276
subst 17245 17271 17246 17273 17277
subst 17245 17246 17186 17270 17278
mp 17243 17244 17279
intro 17280
mp 17190 1825 17281
* 0 17186
+ 17283 51
= 51 17284
spec 17194 0 1825
= 1 17284
= 17284 1
+ 0 51
spec 3 51 1825
= 17284 12963
= 17283 1
* 0 17246
spec 49 17246 1825
= 17283 48
refl 17283
law 17296
subst 17295 17186 17246 17269 17297
subst 17292 17293 0 17294 17298
refl 17284
law 17300
subst 17291 17283 0 17299 17301
subst 17288 17289 51 17290 17302
subst 17287 17284 51 17303 17301
mp 17285 17286 17304
intro 17305
mp 17196 17282 17306
intro 17307
mp 17199 1825 17308
mp 17234 1825 9164
mp 17199 17310 17308
intro 17311
mp 17237 17309 17312
intro 17313
mp 17240 17241 17314
intro 17315
mp 17184 17185 17316
intro 17317
gen 17318
mp 288 17143 17319
intro 17320
spec 9151 1 9152
spec 11984 5 17322
spec 8032 1 8033
mp 108 17324 1825
mp 187 17325 1825
mp 186 17323 17326
mp 204 17327 1825
mp 9141 9142 17328
intro 17329
dne 17330
intro 17331
intro 17332
gen 17333
gen 17334
mp 215 17321 17335
intro 17336
spec 838 1 1825
+ 420 5
= 17339 1
= 1 133
refl 135
law 17342
subst 17341 135 17 1825 17343
subst 6435 17 135 17344 6443
= 17339 128
+ 51 5926
+ 112 193
+ 127 6
= 1 17349
= 17349 1
+ 127 10594
= 17352 1
+ 51 5971
= 17354 304
spec 2477 1 2478
refl 5953
law 17357
subst 17355 113 5926 17356 17358
+ 127 304
+ 51 128
= 17360 17361
spec 10816 51 10817
spec 17362 1 17363
subst 17353 5953 17347 17359 17364
= 17349 128
refl 17348
law 17367
subst 17366 193 304 12982 17368
subst 17351 5952 17347 17365 17369
subst 17350 17348 17347 17370 17368
+ 2475 1
+ 2997 5
= 17373 1
+ 2997 1
= 17375 17361
spec 12376 112 12377
spec 17376 1 17377
subst 17374 5953 17347 17359 17378
= 17339 13
refl 330
law 17381
subst 17380 329 2475 2498 17382
subst 17340 17372 17347 17379 17383
subst 17340 17347 17348 17371 17384
subst 17346 193 5 6715 17385
subst 17340 135 17 17345 17386
mp 1605 17338 17387
intro 17388
mp 840 1825 17389
intro 17390
gen 17391
mp 196 6711 17392
intro 17393
dne 17394
mp 1608 1825 17395
intro 17396
= 112 113
subst 17398 0 1 5072 5656
subst 3198 25 5 1825 17399
mp 37 1825 17400
intro 17401
dne 17402
mp 1608 1825 17403
intro 17404
mp 192 17397 17405
intro 17406
dne 17407
mp 1608 1825 17408
intro 17409
gen 17410
mp 107 1825 17411
intro 17412
dne 17413
intro 17414
intro 17415
gen 17416
gen 17417
mp 211 17337 17418
intro 17419
= 8 168
imp 17421 89
all 17422
imp 17423 89
imp 488 17424
all 17425
imp 206 17426
all 17427
imp 97 89
imp 17429 1306
all 17430
ind 206
mp 97 1825 4067
intro 17433
dne 17434
intro 17435
gen 17436
mp 17431 17432 17437
= 25 329
imp 17439 89
all 17440
imp 17441 89
spec 175 1 1825
spec 174 17 17443
imp 6742 562
spec 17445 1 1825
= 563 6
imp 17447 89
all 17448
imp 17449 89
imp 1117 17450
spec 175 17 1825
spec 17451 1 17452
mp 121 17453 1825
subst 1604 193 5 6715 17454
mp 1608 1825 17455
intro 17456
mp 912 17446 17457
mp 451 17444 17458
subst 7005 193 5 6715 17459
mp 17442 1825 17460
intro 17461
gen 17462
mp 196 6711 17463
intro 17464
dne 17465
mp 17424 1825 17466
intro 17467
spec 97 6 1825
subst 1263 0 1 5072 17469
mp 17424 1825 17470
intro 17471
mp 192 17468 17472
intro 17473
dne 17474
intro 17475
gen 17476
intro 17477
gen 17478
mp 17428 17438 17479
mp 207 17420 17480
intro 17481
= 193 0
imp 17483 89
= 6 193
imp 17485 89
all 17486
imp 17487 89
imp 17484 17488
imp 198 17489
all 17490
imp 297 89
= 0 193
imp 17493 89
all 17494
imp 17495 89
imp 17492 17496
ind 198
mp 297 1825 2315
intro 17499
dne 17500
intro 17501
mp 17497 17498 17502
= 193 193
spec 17486 1 1825
refl 193
law 17506
mp 17504 17505 17507
intro 17508
intro 17509
intro 17510
gen 17511
mp 17491 17503 17512
mp 199 17482 17513
intro 17514
mp 186 17323 1825
spec 110 1 1825
spec 109 5 17517
subst 4018 5 1 1825 4065
mp 2328 17518 17519
mp 204 17516 17520
mp 9141 9142 17521
intro 17522
intro 17523
gen 17524
gen 17525
mp 190 17515 17526
intro 17527
nz 1
law 17529
+ 5 193
= 17531 12938
+ 1 6
= 17533 12968
imp 17534 1254
+ 1 168
= 17536 13
= 168 5
imp 17537 17538
all 17539
spec 46 193 1825
spec 17540 0 17541
spec 17535 5 17542
+ 17 6
= 17544 1
= 1 5650
refl 12938
law 17547
subst 17546 12938 5 12942 17548
subst 12920 5 12938 17549 1825
+ 17 10594
= 17551 1
+ 17 304
= 17553 12929
spec 10660 51 10661
spec 17554 1 17555
subst 17552 11844 12917 12927 17556
= 17544 25
refl 17531
law 17559
subst 17558 193 304 12982 17560
subst 17545 11843 12917 17557 17561
subst 17545 12917 7 12957 17562
subst 17545 7 12938 17550 17563
mp 17532 17543 17564
mp 17483 17530 17565
mp 89 1825 17566
intro 17567
gen 17568
mp 179 1825 17569
intro 17570
dne 17571
intro 17572
gen 17573
mp 182 17528 17574
intro 17575
spec 14826 1 1825
+ 329 5
= 17578 193
= 1 135
refl 25
law 17581
subst 17580 25 5 1825 17582
subst 4018 5 25 17583 4065
= 17578 1
+ 51 42
s 25
s 135
= 1 17588
= 17588 1
+ 42 51
+ 5 112
+ 17592 51
= 17593 1
+ 1 5903
spec 11845 17 11847
+ 1 1763
+ 5 1766
= 17598 8
refl 17597
law 17600
subst 17599 1763 5903 5929 17601
+ 17592 1
= 17603 10658
spec 22 17 10380
spec 17604 51 17605
subst 17594 17597 17595 17602 17606
subst 17594 17595 17586 17596 17607
s 42
= 1 17593
+ 42 0
s 17611
+ 17592 0
s 17613
= 17614 193
add0 42
law 17616
refl 17612
law 17618
subst 17615 17611 42 17617 17619
addS 42 0
law 17621
subst 17594 17612 17609 17620 17622
refl 17591
law 17624
subst 17610 17591 17609 17623 17625
= 17588 193
spec 5927 1 5928
refl 17587
law 17629
subst 17627 25 42 17628 17630
subst 17590 17609 17591 17626 17631
subst 17590 17591 17586 17608 17632
subst 17589 17587 17586 17633 17630
+ 2475 5
= 17635 1
+ 51 135
= 17637 304
refl 12929
law 17639
subst 17638 25 42 17628 17640
= 17372 5953
spec 12376 17 12377
spec 17642 1 17643
subst 17636 12929 17586 17641 17644
= 17578 13
refl 169
law 17647
subst 17646 168 5903 5941 17648
subst 17585 12928 17586 17645 17649
subst 17585 17586 17587 17634 17650
subst 17579 25 5 17584 17651
mp 170 17577 17652
intro 17653
mp 14828 1825 17654
intro 17655
gen 17656
mp 107 1825 17657
intro 17658
dne 17659
intro 17660
gen 17661
gen 17662
mp 176 17576 17663
intro 17664
spec 130 1 1825
+ 113 5
= 17667 18
= 5972 113
= 5971 112
imp 17669 17670
= 8609 8
= 8608 5
imp 17672 17673
all 17674
spec 40 113 1825
spec 17675 17 17676
spec 17671 5 17677
+ 5971 17
= 17679 1
+ 1 17592
+ 133 5
= 1 17682
= 17682 1
+ 5898 5
= 17685 1
+ 5 5926
spec 32 112 10676
+ 17 5971
= 17689 25
refl 10658
law 17691
subst 17690 113 5926 17356 17692
+ 5898 1
+ 17 128
= 17694 17695
spec 10338 112 10339
spec 17696 1 17697
subst 17686 10658 17687 17693 17698
subst 17686 17687 17681 17688 17699
= 17682 13
spec 2477 5 2478
refl 159
law 17703
subst 17701 135 17592 17702 17704
subst 17684 17603 17681 17700 17705
subst 17683 159 17681 17706 17704
+ 5926 5
+ 5 127
+ 17709 17
= 17710 1
+ 1 135
+ 5 133
= 17713 8
refl 17712
law 17715
subst 17714 135 17592 17702 17716
+ 17709 1
= 17718 5956
spec 22 112 10380
spec 17719 5 17720
subst 17711 17712 17681 17717 17721
= 17679 42
refl 17667
law 17724
subst 17723 113 5926 17356 17725
subst 17680 17708 17681 17722 17726
subst 17680 17681 159 17707 17727
subst 17680 159 18 1825 17728
mp 17668 17678 17729
mp 114 17666 17730
intro 17731
mp 132 1825 17732
intro 17733
gen 17734
mp 162 1825 17735
intro 17736
dne 17737
intro 17738
gen 17739
gen 17740
gen 17741
mp 167 17665 17742
intro 17743
= 15229 146
imp 17745 89
all 17746
imp 17747 89
= 15241 1403
imp 17749 89
all 17750
imp 17751 89
+ 355 5092
+ 1403 17753
= 17754 146
spec 17750 17753 1825
+ 7545 64
+ 5748 17757
= 17758 798
= 1 10226
refl 1037
law 17761
subst 17760 1037 127 1825 17762
subst 9770 127 1037 17763 9772
* 10226 5
+ 7545 17765
+ 5748 17766
* 10226 1
= 17767 17768
= 1 5971
refl 113
law 17771
subst 17770 113 17 1825 17772
subst 6435 17 113 17773 6443
= 17767 1
+ 355 1219
+ 4260 17776
+ 64 17777
* 1037 113
* 10226 5971
= 1 17780
= 17780 1
+ 5 252
* 17783 5926
+ 17 395
* 17785 17709
= 17786 1
+ 64 355
+ 4260 1219
+ 17788 17789
+ 1307 7545
+ 691 7453
+ 17791 17792
= 17793 1
+ 355 17789
+ 64 17795
+ 7545 17792
+ 1307 17797
= 17798 11069
+ 7545 4236
+ 691 12361
= 17800 17801
spec 13390 4260 13391
spec 17802 1219 17803
refl 17796
law 17805
subst 17799 17795 17777 17804 17806
+ 17791 1
+ 1307 12361
= 17808 17809
spec 11179 355 11180
spec 17810 17789 17811
subst 17794 17796 17778 17807 17812
* 5 5926
* 252 5926
+ 17814 17815
* 17 17709
* 395 17709
+ 17817 17818
= 17819 1
+ 17788 17815
+ 17791 17818
= 17822 17808
= 17818 1
+ 5097 1403
+ 10881 5748
= 17826 1
+ 4260 1403
+ 691 5748
= 17829 4236
spec 10888 112 10889
refl 17828
law 17832
subst 17830 1403 1219 17831 17833
+ 1 5748
= 17826 17835
refl 17825
law 17837
subst 17836 5097 4260 10890 17838
subst 17827 17828 17789 17834 17839
* 395 8
+ 10881 10887
= 17841 17842
* 309 8
* 309 5
+ 17845 13534
= 17844 17846
all 17847
spec 74 252 1825
spec 17848 1 17849
spec 17843 112 17850
subst 17824 17825 17789 17840 17851
refl 17821
law 17853
subst 17823 17815 17789 17852 17854
+ 1 17818
= 17819 17856
= 17817 1
+ 59 355
+ 69 7545
= 17860 13227
refl 17859
law 17862
subst 17861 59 64 12421 17863
spec 10448 1 10449
spec 72 112 17865
subst 17858 17859 17788 17864 17866
refl 17816
law 17868
subst 17857 17814 17788 17867 17869
subst 17820 17821 17790 17855 17870
* 17785 1
+ 70 10887
= 17872 17873
* 135 1
+ 882 59
= 17875 17876
all 17877
spec 80 5 1825
spec 17878 252 17879
spec 17874 5926 17880
subst 17787 17816 17790 17871 17881
subst 17787 17790 17778 17813 17882
* 17783 113
* 17785 5971
= 17885 17872
refl 17884
law 17887
subst 17886 113 5926 17356 17888
* 1 5971
= 17780 17890
spec 10539 5 10540
refl 17779
law 17893
subst 17891 1037 17783 17892 17894
subst 17782 17884 17784 17889 17895
subst 17782 17784 17778 17883 17896
subst 17781 17779 17778 17897 17894
+ 4260 355
+ 64 17899
+ 1219 17900
+ 691 7545
+ 1307 17902
+ 7453 17903
= 17904 1
+ 1219 17899
+ 64 17906
+ 7453 17902
+ 1307 17908
= 17909 11069
= 17908 1
+ 1219 355
+ 4260 17912
+ 7453 7545
+ 691 17914
= 17915 4236
+ 7453 1
+ 1 7453
= 17917 17918
spec 15 1219 1825
spec 17919 355 17920
refl 17913
law 17922
subst 17916 17912 17776 17921 17923
+ 7453 4236
+ 691 17917
= 17925 17926
+ 7480 8
+ 7480 1
+ 5 17929
= 17928 17930
all 17931
spec 34 1219 1825
spec 17932 4260 17933
spec 17927 355 17934
subst 17911 17913 17777 17924 17935
refl 17907
law 17937
subst 17910 17906 17777 17936 17938
+ 7453 11069
+ 1307 17917
= 17940 17941
spec 17932 64 17933
spec 17942 17899 17943
subst 17905 17907 17778 17939 17944
* 1037 1
+ 355 17946
+ 1219 17947
+ 7453 17766
= 17949 17917
= 17766 1
+ 64 4260
+ 355 17952
+ 1307 691
+ 7545 17954
= 17955 1
+ 355 4260
+ 64 17957
+ 7545 691
+ 1307 17959
= 17960 11069
spec 13228 4260 13229
refl 17958
law 17963
subst 17961 17957 17899 17962 17964
+ 7545 11069
= 17966 17809
spec 13390 64 13391
spec 17967 4260 17968
subst 17956 17958 17900 17965 17969
= 17766 12361
= 17765 1
* 17783 1
* 17785 5
= 17974 1
+ 59 5097
+ 69 10881
= 17977 1
+ 64 5097
+ 1307 10881
= 17980 11069
refl 17979
law 17982
subst 17981 5097 4260 10890 17983
= 17977 10894
refl 17976
law 17986
subst 17985 59 64 12421 17987
subst 17978 17979 17952 17984 17988
spec 17874 1 17880
subst 17975 17976 17952 17989 17990
= 17765 64
refl 17946
law 17993
subst 17992 1037 17783 17892 17994
subst 17972 17973 17952 17991 17995
refl 17947
law 17997
subst 17971 17946 17952 17996 17998
subst 17951 17953 17900 17970 17999
refl 17948
law 18001
subst 17950 17947 17900 18000 18002
+ 1 17766
= 17767 18004
+ 1403 17947
refl 18006
law 18007
subst 18005 1403 1219 17831 18008
subst 17775 17948 17901 18003 18009
subst 17775 17901 17778 17945 18010
subst 17775 17778 17779 17898 18011
subst 17769 113 17 17774 18012
subst 17759 1037 127 17764 18013
mp 17755 17756 18014
intro 18015
mp 17752 1825 18016
intro 18017
gen 18018
mp 116 1825 18019
intro 18020
dne 18021
mp 17748 1825 18022
intro 18023
gen 18024
mp 131 1825 18025
intro 18026
dne 18027
intro 18028
intro 18029
gen 18030
gen 18031
gen 18032
gen 18033
mp 158 17744 18034
intro 18035
+ 5895 1
= 18037 133
imp 18038 89
all 18039
imp 18040 89
+ 1406 1
= 18042 5895
imp 18043 89
all 18044
imp 18045 89
+ 5895 8
= 18047 133
spec 18044 8 1825
+ 1406 18
= 18050 5926
+ 10226 1
= 18050 18052
= 18050 1
+ 5 5948
+ 1 18055
+ 1037 113
+ 10226 5971
= 1 18058
= 18058 1
+ 17783 5926
+ 17785 17709
= 18062 1
+ 1 5948
+ 5 18064
spec 32 5948 10676
+ 252 5926
+ 5 18067
+ 395 17709
+ 17 18069
= 18070 25
= 18069 1
+ 1 5895
+ 5 1406
= 18074 8
spec 10539 112 10540
refl 18073
law 18077
subst 18075 5895 5948 18076 18078
+ 309 8
+ 5 1999
= 18080 18081
all 18082
spec 34 252 1825
spec 18083 1 18084
spec 5919 112 18085
subst 18072 18073 18064 18079 18086
refl 18068
law 18088
subst 18071 18067 18064 18087 18089
+ 17785 1
+ 17 1897
= 18091 18092
spec 10338 252 10339
spec 18093 5926 18094
subst 18063 18068 18065 18090 18095
subst 18063 18065 18056 18066 18096
+ 17783 113
+ 17785 5971
= 18099 18091
refl 18098
law 18101
subst 18100 113 5926 17356 18102
+ 1 5971
= 18058 18104
refl 18057
law 18106
subst 18105 1037 17783 17892 18107
subst 18060 18098 18061 18103 18108
subst 18060 18061 18056 18097 18109
subst 18059 18057 18056 18110 18107
+ 5948 13
+ 127 395
+ 18113 10389
= 18114 1
+ 1 17783
+ 112 18116
+ 5 17785
+ 127 18118
= 18119 1
+ 112 17783
+ 1 18121
+ 127 17785
+ 5 18123
= 18124 8
+ 127 25
= 18126 17695
spec 10816 5 10817
spec 18127 252 18128
refl 18122
law 18130
subst 18125 18121 18055 18129 18131
spec 5957 17783 10824
subst 18120 18122 18056 18132 18133
+ 252 13
+ 112 18135
+ 395 10389
+ 127 18137
= 18138 128
= 18137 1
+ 1 1037
+ 5 10226
= 18142 8
refl 18141
law 18144
subst 18143 1037 17783 17892 18145
spec 5919 5 18085
subst 18140 18141 18116 18146 18147
refl 18136
law 18149
subst 18139 18135 18116 18148 18150
+ 18113 1
+ 127 1897
= 18152 18153
+ 1037 1
= 18155 10813
all 18156
spec 23 112 1825
spec 18157 252 18158
spec 18154 13 18159
subst 18115 18136 18117 18151 18160
subst 18115 18117 18056 18134 18161
+ 5948 8
+ 18113 18
= 18164 18152
refl 18163
law 18166
subst 18165 8 13 10618 18167
+ 1 18
= 18050 18169
refl 18047
law 18171
subst 18170 5895 5948 18076 18172
subst 18054 18163 18112 18168 18173
subst 18054 18112 18056 18162 18174
subst 18054 18056 18057 18111 18175
subst 18053 113 17 17774 18176
subst 18051 1037 127 17764 18177
mp 18048 18049 18178
intro 18179
mp 18046 1825 18180
intro 18181
gen 18182
mp 116 1825 18183
intro 18184
dne 18185
mp 18041 1825 18186
intro 18187
gen 18188
mp 131 1825 18189
intro 18190
dne 18191
intro 18192
intro 18193
gen 18194
gen 18195
gen 18196
gen 18197
mp 145 18036 18198
intro 18199
= 5955 17
spec 14738 8 1825
+ 252 18
= 18203 1
= 18203 13
= 1 8608
subst 18206 5971 112 1825 8734
refl 112
law 18208
subst 12167 112 5971 18207 18209
+ 1 17709
+ 8608 5
= 1 18212
= 18212 1
+ 8898 5
= 18215 1
+ 5 2476
spec 32 127 10676
+ 17 1037
= 18219 25
spec 2999 1 3000
refl 5956
law 18222
subst 18220 128 2476 18221 18223
+ 8898 1
+ 17 1501
= 18225 18226
spec 10338 127 10339
spec 18227 1 18228
subst 18216 5956 18217 18224 18229
subst 18216 18217 18211 18218 18230
= 18212 13
spec 2999 5 3000
refl 5972
law 18234
subst 18232 5971 17709 18233 18235
subst 18214 17718 18211 18231 18236
subst 18213 5972 18211 18237 18235
+ 127 13
+ 252 10389
= 18240 1
+ 5 8608
= 18242 8
refl 18104
law 18244
subst 18243 5971 17709 18233 18245
spec 5920 1 5921
spec 10815 5 18247
subst 18241 18104 18211 18246 18248
= 18203 1501
refl 5955
law 18251
subst 18250 8 13 10618 18252
subst 18204 18239 18211 18249 18253
subst 18204 18211 5972 18238 18254
subst 18205 5971 112 18210 18255
subst 18204 113 17 17774 18256
mp 18201 18202 18257
intro 18258
mp 14740 1825 18259
intro 18260
gen 18261
mp 116 1825 18262
intro 18263
dne 18264
mp 4802 1825 18265
intro 18266
gen 18267
mp 116 1825 18268
intro 18269
dne 18270
intro 18271
intro 18272
gen 18273
gen 18274
gen 18275
mp 126 18200 18276
intro 18277
= 12938 1
spec 106 0 1825
= 5650 1
subst 18281 5 1 1825 12942
mp 18279 18280 18282
intro 18283
intro 18284
gen 18285
gen 18286
mp 111 18278 18287
intro 18288
= 12963 193
spec 100 51 1825
= 1 6
subst 18292 193 304 12982 17507
subst 12967 304 193 18293 12965
mp 18290 18291 18294
intro 18295
gen 18296
mp 103 18289 18297
intro 18298
spec 95 1 1825
spec 3 1 1825
mp 3 18300 18301
intro 18302
gen 18303
mp 98 18299 18304
intro 18305
= 12968 1
spec 90 0 1825
mp 18307 18308 12972
intro 18309
gen 18310
mp 93 18306 18311
intro 18312
* 69 193
* 5 193
* 17 18315
= 18314 18316
imp 84 18317
all 18318
* 59 0
* 1 0
* 5 18321
= 18320 18322
ind 84
* 69 0
= 18325 1
* 5 0
= 6589 70
= 1 18327
mul0 1
law 18330
refl 18321
law 18332
subst 18329 18321 0 18331 18333
refl 18327
law 18335
subst 18328 0 18321 18334 18336
= 1 6589
mul0 5
law 18339
subst 18338 18327 0 18340 18336
subst 2306 18327 18322 18337 18341
mul0 59
law 18343
subst 18326 0 18322 18342 18344
mp 18323 18324 18345
* 934 6
= 18347 1
+ 82 69
* 934 5
+ 18350 934
= 18351 1
+ 83 69
+ 13642 934
= 18354 1
+ 59 5
* 17 18356
+ 69 17
* 112 18358
= 18359 882
* 17 6
= 1 18361
mulS 5 1
law 18363
refl 18315
law 18365
subst 18362 18315 18356 18364 18366
refl 18357
law 18368
subst 18360 18356 18315 18367 18369
= 1 18359
+ 69 1
* 112 18372
+ 13642 882
= 18373 18374
spec 11245 59 11246
spec 18375 5 18376
subst 18371 18357 18353 18377 18369
subst 18355 18357 18316 18370 18378
= 18351 12726
refl 18349
law 18381
subst 18380 82 83 1825 18382
subst 18352 18353 18316 18379 18383
mulS 69 1
law 18385
subst 18348 18349 18316 18384 18386
intro 18387
gen 18388
mp 18319 18346 18389
gen 18390
gen 18391
mp 87 18313 18392
intro 18393
+ 112 17
* 18395 5
= 18396 1
* 1 18
* 5 18395
= 18399 1
+ 6632 64
+ 355 1307
= 18402 1
+ 70 64
+ 148 1307
= 18405 6538
spec 66 1 1825
spec 65 5 18407
refl 18404
law 18409
subst 18406 64 59 18408 18410
+ 1 1307
= 18402 18412
spec 65 17 18407
refl 18401
law 18415
subst 18413 6632 70 18414 18416
subst 18403 18404 77 18411 18417
* 5 113
+ 355 59
= 18419 18420
spec 73 17 10484
spec 18421 5 18422
subst 18400 18401 77 18418 18423
* 18395 1
* 1 18395
= 18425 18426
spec 66 18 1825
spec 18427 1 18428
subst 18397 18398 77 18424 18429
gen 18430
gen 18431
gen 18432
mp 81 18394 18433
intro 18434
* 17 17531
* 17 193
+ 69 18437
= 18436 18438
imp 72 18439
all 18440
* 5 12968
+ 59 18327
= 18442 18443
ind 72
* 17 12938
= 18446 1
= 69 1
+ 59 0
+ 69 0
= 18450 18372
refl 18449
law 18452
subst 18451 0 18327 18341 18453
= 1 18450
add0 59
law 18456
subst 18455 18449 59 18457 18453
subst 18448 18449 18443 18454 18458
= 18446 70
refl 18442
law 18461
subst 18460 12968 1 12972 18462
subst 18447 59 18443 18459 18463
mp 18444 18445 18464
* 112 17544
= 18466 1
* 17 9
s 18
* 112 18469
= 18470 1
+ 68 17
* 112 18
+ 18473 112
= 18474 1
+ 71 17
+ 934 148
+ 18477 112
= 18478 1
+ 70 17
+ 69 18480
+ 148 112
+ 934 18482
+ 934 1
= 18483 18484
* 112 6
= 1 18486
mulS 17 1
law 18488
refl 18437
law 18490
subst 18487 18437 18480 18489 18491
refl 18481
law 18493
subst 18485 18480 18437 18492 18494
+ 18477 1
+ 934 6538
= 18496 18497
+ 5541 5
+ 18499 1
+ 5541 8
= 18500 18501
all 18502
spec 23 69 1825
spec 18503 70 18504
spec 18498 17 18505
subst 18479 18481 18438 18495 18506
= 18474 5926
refl 18472
law 18509
subst 18508 68 71 1825 18510
subst 18475 18476 18438 18507 18511
mulS 17 8
law 18513
subst 18471 18472 18438 18512 18514
= 18466 882
addS 5 1
law 18517
refl 18436
law 18519
subst 18516 17531 9 18518 18520
subst 18467 18468 18438 18515 18521
intro 18522
gen 18523
mp 18441 18465 18524
gen 18525
gen 18526
mp 75 18435 18527
intro 18528
= 18315 15884
imp 65 18530
all 18531
= 18321 48
ind 65
= 18327 1
* 0 5
= 1 18536
spec 49 1 1825
refl 48
law 18539
subst 18537 48 0 18538 18540
subst 18535 0 48 18541 18331
mp 18533 18534 18542
= 18361 1
= 18358 1
+ 64 5
* 6 17
= 1 18547
spec 62 1 1825
spec 61 5 18549
refl 15884
law 18551
subst 18548 15884 18546 18550 18552
= 18358 42
refl 18356
law 18555
subst 18554 59 64 1825 18556
subst 18545 18546 15884 18553 18557
subst 18544 18356 15884 18558 18364
intro 18559
gen 18560
mp 18532 18543 18561
gen 18562
mp 67 18529 18563
intro 18564
* 6 193
+ 18315 193
= 18566 18567
imp 61 18568
all 18569
+ 18321 0
= 16025 18571
ind 61
= 16029 1
+ 18327 0
= 1 18575
add0 18321
law 18577
refl 18571
law 18579
subst 18576 18571 18321 18578 18580
subst 2306 18321 18571 18581 18334
subst 18574 0 18571 18582 16033
mp 18572 18573 18583
* 168 6
= 18585 1
+ 13192 168
= 18587 1
+ 60 6
+ 69 5
+ 18590 168
= 18591 1
+ 60 5
s 18593
+ 18590 17
s 18595
= 18596 1
+ 18356 1
s 18598
+ 18358 5
s 18600
= 18601 1
+ 18356 193
+ 18358 6
= 18604 17533
refl 18603
law 18606
subst 18605 18356 18315 18367 18607
= 1 18604
addS 18356 1
law 18610
subst 18609 18603 18599 18611 18607
subst 18602 18603 18567 18608 18612
= 18596 193
+ 18590 1
+ 18372 5
= 18615 18616
+ 1020 1
+ 18484 5
= 18618 18619
all 18620
spec 29 59 1825
spec 18621 1 18622
spec 18617 5 18623
refl 18594
law 18625
subst 18614 18593 18598 18624 18626
subst 18597 18599 18567 18613 18627
addS 60 5
law 18629
subst 18592 18594 18567 18628 18630
= 18587 17536
subst 18632 58 60 1825 16153
subst 18588 18589 18567 18631 18633
mulS 6 1
law 18635
subst 18586 16151 18567 18634 18636
intro 18637
gen 18638
mp 18570 18584 18639
gen 18640
mp 63 18565 18641
intro 18642
* 51 193
= 18644 193
imp 56 18645
all 18646
* 51 0
= 18648 0
ind 56
mul0 51
law 18651
mp 18649 18650 18652
* 51 6
= 18654 1
+ 55 51
+ 218 51
= 18657 1
+ 55 0
s 18659
+ 218 0
s 18661
= 18662 1
subst 14999 55 1 1825 15001
= 18662 193
add0 55
law 18666
refl 18660
law 18668
subst 18665 18659 55 18667 18669
subst 18663 14992 193 18664 18670
addS 55 0
law 18672
subst 18658 18660 193 18671 18673
mulS 51 1
law 18675
subst 18655 18656 193 18674 18676
intro 18677
gen 18678
mp 18647 18653 18679
mp 57 18643 18680
intro 18681
= 10431 1
+ 18321 1
+ 18327 5
= 18685 1
= 18685 13
refl 18684
law 18688
subst 18687 18321 0 18331 18689
subst 18686 2 1 18301 18690
mulS 1 0
law 18692
subst 18683 18684 1 18691 18693
gen 18694
mp 54 18682 18695
intro 18696
* 0 193
= 18698 0
imp 49 18699
all 18700
* 0 0
= 18702 0
ind 49
mul0 0
law 18705
mp 18703 18704 18706
* 0 6
= 18708 1
+ 48 0
+ 18536 0
= 18711 1
add0 48
law 18713
subst 18712 48 0 1825 18714
mulS 0 1
law 18716
subst 18709 18710 0 18715 18717
intro 18718
gen 18719
mp 18701 18707 18720
mp 50 18697 18721
intro 18722
= 113 25
imp 18724 6431
= 128 8
= 127 5
imp 18726 18727
all 18728
spec 40 17 1825
spec 18729 5 18730
spec 18725 1 18731
= 135 1
= 17592 1
spec 14 5 12964
subst 18734 13 8 18735 1825
subst 18733 42 8 18736 17628
mp 36 18732 18737
intro 18738
gen 18739
gen 18740
gen 18741
mp 47 18723 18742
intro 18743
+ 17 193
= 18745 17531
imp 18746 37
imp 38 18747
all 18748
= 12938 12968
imp 18750 104
ind 38
subst 18281 12968 1 12972 1825
subst 1885 12938 1 18753 17549
intro 18754
mp 18751 18752 18755
= 17587 9
inj 25 8
law 18758
+ 112 6
= 18760 1
subst 18761 17531 9 18518 1825
= 1 18760
addS 17 1
law 18764
refl 18745
law 18766
subst 18763 18745 17587 18765 18767
subst 17590 18745 9 18762 18768
mp 18757 18759 18769
mp 36 1825 18770
intro 18771
intro 18772
gen 18773
mp 18749 18756 18774
gen 18775
gen 18776
mp 41 18744 18777
intro 18778
+ 112 18
= 18780 1
+ 18395 5
= 18782 1
+ 10389 1
+ 17 112
+ 18785 1
= 18786 11096
spec 10338 17 10339
spec 18787 1 18788
= 18782 13
spec 5927 5 5928
refl 19
law 18792
subst 18790 18 10389 18791 18793
subst 18783 18784 31 18789 18794
= 1 18782
+ 18395 1
= 18797 11095
spec 5974 5 5975
spec 18798 1 18799
subst 18796 19 20 18800 18793
subst 18781 19 31 18795 18801
gen 18802
gen 18803
gen 18804
mp 35 18779 18805
intro 18806
+ 17 13
+ 135 17
= 1 18809
spec 5974 1 5975
spec 10337 5 18811
refl 26
law 18813
subst 18810 26 18808 18812 18814
= 18780 113
refl 20
law 18817
subst 18816 8 13 10618 18818
subst 18781 18808 26 18815 18819
subst 18783 20 26 18820 18800
gen 18821
gen 18822
gen 18823
mp 30 18807 18824
intro 18825
+ 18 193
+ 17 17531
= 18827 18828
imp 21 18829
all 18830
+ 8 0
+ 5 12968
= 18832 18833
ind 21
+ 18 0
= 18836 1
= 18 25
= 1 12938
refl 12968
law 18840
subst 18839 12968 1 12972 18841
refl 8
law 18843
subst 18838 1 12968 18842 18844
add0 8
law 18846
subst 18837 8 18833 18845 18847
mp 18834 18835 18848
+ 18395 6
= 18850 1
s 19
s 18782
= 18853 1
s 20
s 18780
= 18856 1
+ 17 9
+ 112 18469
= 18859 113
= 1 17544
subst 18861 17531 9 18518 17560
refl 18858
law 18863
subst 18860 9 17531 18862 18864
= 1 18859
addS 17 8
law 18867
subst 18866 18858 18855 18868 18864
subst 18857 18858 18828 18865 18869
= 18853 193
refl 18852
law 18872
subst 18871 19 20 1825 18873
subst 18854 18855 18828 18870 18874
addS 18 1
law 18876
subst 18851 18852 18828 18875 18877
intro 18878
gen 18879
mp 18831 18849 18880
gen 18881
gen 18882
mp 24 18826 18883
intro 18884
= 17531 12912
imp 14 18886
all 18887
= 12968 2
ind 14
+ 0 5
= 1 18891
refl 2
law 18893
subst 18892 2 1 18301 18894
subst 18279 1 2 18895 12972
mp 18889 18890 18896
= 18469 1
s 13
= 1 12915
spec 11 1 1825
spec 10 5 18901
subst 18900 12912 18899 18902 12984
= 18469 193
refl 9
law 18905
subst 18904 8 13 1825 18906
subst 18898 18899 12912 18903 18907
subst 17545 9 12912 18908 18518
intro 18909
gen 18910
mp 18888 18897 18911
gen 18912
mp 16 18885 18913
intro 18914
+ 6 193
s 17531
= 18916 18917
imp 10 18918
all 18919
+ 193 0
= 18921 12969
ind 10
+ 6 0
= 18924 1
subst 17485 1 12968 18842 17507
add0 193
law 18927
subst 18925 193 12969 18926 18928
mp 18922 18923 18929
+ 168 6
= 18931 1
s 7
s 12918
= 18934 1
s 9
s 18469
= 18937 193
refl 18936
law 18939
subst 18938 9 17531 18862 18940
= 18934 193
refl 18933
law 18943
subst 18942 7 9 1825 18944
subst 18935 18936 18917 18941 18945
addS 6 1
law 18947
subst 18932 18933 18917 18946 18948
intro 18949
gen 18950
mp 18920 18930 18951
gen 18952
mp 12 18915 18953
intro 18954
+ 0 193
= 18956 193
imp 3 18957
all 18958
+ 0 0
= 18960 0
ind 3
add0 0
law 18963
mp 18961 18962 18964
+ 0 6
= 18966 1
s 2
s 18891
= 18969 193
refl 18968
law 18971
subst 18970 2 1 1825 18972
addS 0 1
law 18974
subst 18967 18968 193 18973 18975
intro 18976
gen 18977
mp 18959 18965 18978
mp 4 18955 18979"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3))))) → ((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + (Nat.succ 0))))))) → False)) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + (Nat.succ 0))))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → (n2 = n3))))) → ((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = (n1 + (Nat.succ 0))))))) → False)) ∧ (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = (n1 + (Nat.succ 0))))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → (n2 = n3))))))))))) :=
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
