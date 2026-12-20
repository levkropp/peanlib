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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n1
= 12 3
imp 13 10
s 4
+ 15 1
= 16 0
imp 17 6
all 18
imp 19 6
+ 4 1
v n2
= 21 22
imp 23 6
all 24
imp 25 6
* 4 12
s 27
= 16 28
imp 29 6
all 30
imp 31 6
* 1 28
+ 33 4
= 22 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 32 39
imp 40 6
s 22
+ 42 1
v n6
= 43 44
imp 45 6
all 46
imp 47 6
s 12
+ 49 1
* 42 0
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 1 52
+ 58 12
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n8
* 12 67
s 68
+ 69 1
s 42
* 71 0
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 57 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 48 87
all 88
all 89
s 0
+ 91 1
s 57
* 93 12
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 0
= 22 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 90 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
+ 12 1
= 121 0
imp 122 6
all 123
imp 124 6
* 12 57
= 92 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 132 6
imp 133 6
imp 120 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 26 139
imp 20 140
imp 141 6
imp 14 142
imp 143 6
imp 144 6
imp 11 145
imp 146 6
= 1 4
imp 147 148
all 149
* 22 22
= 50 151
imp 152 6
all 153
imp 154 6
= 16 22
imp 156 6
all 157
imp 158 6
+ 22 1
= 160 12
imp 161 6
all 162
imp 163 6
imp 164 6
imp 159 165
imp 166 6
imp 167 6
imp 155 168
imp 169 6
imp 150 170
imp 170 150
imp 172 6
imp 171 173
imp 174 6
all 175
all 176"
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
imp 558 1341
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
imp 296 191
imp 297 191
= 304 355
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1306 1607
imp 1608 89
imp 1609 89
imp 831 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1302 1615
imp 303 1616
imp 1617 89
imp 1602 1618
imp 1619 89
imp 1620 89
imp 1601 1621
imp 1622 89
imp 1623 191
all 1624
all 1625
= 169 51
imp 1627 89
all 1628
imp 1629 89
imp 1630 272
all 1631
all 1632
* 216 5
s 1634
= 330 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 112
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 232 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
= 330 17
imp 1662 89
all 1663
imp 1664 89
= 563 5
imp 1666 89
all 1667
imp 1668 89
imp 1394 1669
imp 1665 1670
imp 1578 1671
imp 945 1672
imp 1500 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 562 956
imp 1394 1680
imp 1578 1681
imp 1500 1682
all 1683
all 1684
all 1685
all 1686
all 1687
imp 1500 1672
all 1689
all 1690
all 1691
all 1692
all 1693
= 169 216
imp 1695 89
all 1696
imp 1697 89
imp 1698 272
all 1699
all 1700
* 112 112
s 1702
+ 1703 1
s 216
* 1705 5
s 1706
= 1704 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 1702
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1701 1721
imp 1722 89
imp 1723 89
imp 232 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
all 1732
imp 503 191
imp 505 191
imp 1394 571
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 499 1740
imp 495 1741
imp 1742 89
imp 1735 1743
imp 1744 89
imp 1745 89
imp 1734 1746
imp 1747 89
imp 1748 104
imp 584 1749
all 1750
all 1751
all 1752
all 1753
imp 359 383
imp 204 1755
all 1756
all 1757
all 1758
all 587
all 1760
all 1761
all 1762
imp 473 721
all 1764
* 17 17
= 7 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 108 1771
imp 1772 89
imp 1765 1773
imp 1773 1765
imp 1775 89
imp 1774 1776
imp 1777 89
all 1778
all 1779
imp 303 200
imp 1781 89
imp 1782 89
imp 1770 1783
imp 1784 89
imp 1785 1765
imp 1765 1785
hyp
mp 1770 1788 1788
imp 859 495
imp 204 1790
all 1791
spec 1758 5 1788
spec 1792 1 1793
spec 1756 5 1794
mp 108 1795 1788
mp 1770 1796 1788
mp 303 1788 1797
mp 108 1798 1788
intro 1799
mp 1782 1789 1800
intro 1801
intro 1802
intro 1789
intro 1804
mp 1772 1788 1805
intro 1806
dne 1807
mp 1770 1803 1808
intro 1809
mp 108 1788 1788
intro 1811
intro 1812
mp 1772 1788 1813
intro 1814
dne 1815
mp 108 1810 1816
intro 1817
= 330 253
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 451 1823
imp 1824 89
imp 1825 89
imp 1394 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 387 1831
imp 495 1832
imp 1833 89
imp 394 1834
imp 1835 89
imp 1836 89
imp 1734 1837
imp 1838 89
imp 1839 721
all 1840
= 7 1702
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 121 1846
imp 1847 89
imp 1841 1848
imp 1848 1841
imp 1850 89
imp 1849 1851
imp 1852 89
spec 1779 5 1788
spec 1853 1 1854
mp 1774 1788 1788
intro 1856
intro 1857
mp 1777 1855 1858
intro 1859
dne 1860
mp 1765 1861 1788
mp 1773 1818 1862
intro 1863
mp 1787 1788 1864
mp 1775 1788 1788
intro 1866
intro 1867
mp 1777 1855 1868
intro 1869
dne 1870
mp 1770 1811 1788
intro 1872
mp 1773 1871 1873
intro 1874
mp 1781 1788 1813
intro 1876
dne 1877
mp 108 1875 1878
intro 1879
mp 303 1788 1788
intro 1881
intro 1882
mp 1781 1788 1883
intro 1884
dne 1885
mp 303 1880 1886
intro 1887
mp 1782 1788 1788
intro 1889
intro 1890
mp 1784 1788 1891
intro 1892
dne 1893
mp 1782 1888 1894
intro 1895
mp 1784 1788 1805
intro 1897
dne 1898
mp 1770 1896 1899
intro 1900
mp 1785 1901 1788
intro 1902
mp 1786 1865 1903
intro 1904
gen 1905
gen 1906
intro 1907
imp 1839 89
all 1909
imp 1910 89
spec 1336 5 1788
spec 1911 1 1912
= 169 1702
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 117 1918
imp 1919 89
= 51 0
imp 391 1921
imp 393 1921
imp 1630 416
all 1924
all 1925
imp 1926 1649
imp 1927 89
imp 1928 89
imp 232 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 460
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 387 1942
imp 383 1943
imp 1944 89
imp 1923 1945
imp 1946 89
imp 1947 89
imp 1922 1948
imp 1949 89
imp 1630 325
all 1951
all 1952
= 1557 1635
imp 1954 89
all 1955
imp 1956 89
+ 1640 252
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 89
imp 1953 1966
imp 1967 89
imp 1968 89
imp 232 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 304 51
imp 1978 89
all 1979
imp 1980 89
imp 503 1921
imp 505 1921
imp 1630 527
all 1984
all 1985
imp 1986 1649
imp 1987 89
imp 1988 89
imp 232 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 571
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 499 2002
imp 495 2003
imp 2004 89
imp 1983 2005
imp 2006 89
imp 2007 89
imp 1982 2008
imp 2009 89
imp 1937 451
imp 1981 2011
imp 2010 2012
imp 499 2013
imp 1505 1921
imp 1507 1921
imp 1630 1525
all 2017
all 2018
imp 2019 1649
imp 2020 89
imp 2021 89
imp 232 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 1565
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 945 2035
imp 1500 2036
imp 2037 89
imp 2016 2038
imp 2039 89
imp 2040 89
imp 2015 2041
imp 2042 89
imp 296 1579
imp 2043 2044
imp 945 2045
all 2046
+ 395 1
= 2048 51
imp 2049 89
all 2050
imp 2051 89
imp 2052 505
= 127 0
imp 2054 505
= 217 395
imp 2056 89
all 2057
imp 2058 89
v n11
* 5 2060
s 2061
+ 2062 1
= 2063 258
imp 2064 89
all 2065
imp 2066 89
+ 263 2061
= 127 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 251 2075
imp 1445 2076
all 2077
all 2078
imp 2079 1541
imp 2080 89
imp 2081 89
imp 232 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
= 8 395
imp 2091 89
all 2092
imp 2093 89
+ 748 1
= 2095 310
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2094 2100
imp 2101 89
imp 2102 89
imp 2090 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1487 2108
imp 2059 2109
imp 2110 89
imp 2055 2111
imp 2112 89
imp 2113 89
imp 2053 2114
imp 2115 89
imp 399 1525
all 2117
all 2118
imp 2119 436
imp 2120 89
imp 2121 89
imp 232 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 1556
imp 956 2131
imp 2116 2132
imp 1487 2133
all 2134
all 2135
+ 309 1
= 2137 51
imp 2138 89
all 2139
imp 2140 89
imp 2141 505
= 217 309
imp 2143 89
all 2144
imp 2145 89
v n12
* 5 2147
s 2148
+ 2149 1
= 2150 258
imp 2151 89
all 2152
imp 2153 89
+ 263 2148
= 127 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 251 2162
imp 1445 2163
all 2164
all 2165
imp 2166 1541
imp 2167 89
imp 2168 89
imp 232 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 1557 401
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 1556 2182
imp 2183 89
imp 2184 89
imp 2177 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 945 2190
imp 2146 2191
imp 2192 89
imp 1508 2193
imp 2194 89
imp 2195 89
imp 2142 2196
imp 2197 89
imp 399 2076
all 2199
all 2200
imp 2201 436
imp 2202 89
imp 2203 89
imp 232 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 562
imp 956 2213
imp 2198 2214
imp 945 2215
all 2216
all 2217
all 2218
spec 1599 17 1788
spec 2219 5 2220
spec 2136 51 2221
spec 2047 51 2222
spec 2014 17 2223
= 0 5
imp 2225 89
= 2 17
imp 2227 89
all 2228
imp 2229 89
= 0 1
imp 2231 89
imp 2232 308
imp 97 2233
spec 210 0 1788
spec 2234 5 2235
spec 97 5 1788
mp 2230 2236 2237
nz 0
law 2239
imp 297 1921
= 304 452
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 1306 2246
imp 2247 89
imp 2248 89
imp 1937 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 1302 2254
imp 383 2255
imp 2256 89
imp 2241 2257
imp 2258 89
imp 2259 89
imp 1922 2260
imp 2261 89
= 304 253
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 1306 2267
imp 2268 89
imp 2269 89
imp 1394 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 1302 2275
imp 495 2276
imp 2277 89
imp 1602 2278
imp 2279 89
imp 2280 89
imp 1734 2281
imp 2282 89
imp 2283 191
spec 1625 17 1788
spec 2284 51 2285
imp 191 1921
= 169 253
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 204 2292
imp 2293 89
imp 2294 89
imp 1997 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 308 2300
imp 495 2301
imp 2302 89
imp 2287 2303
imp 2304 89
imp 2305 89
imp 1982 2306
imp 2307 89
subst 2308 5 0 1788 1788
mp 2262 2286 2309
mp 1921 2240 2310
intro 2311
refl 0
law 2313
subst 191 0 5 1788 2314
mp 393 2312 2315
intro 2316
mp 2226 2238 2317
mp 387 2224 2318
mp 1950 2319 1788
spec 92 51 1788
mp 1981 2320 2321
spec 1660 17 1788
mp 1977 2322 2323
mp 117 1788 2324
imp 1698 325
all 2326
all 2327
* 252 252
s 2329
+ 2330 1
= 2331 1707
imp 2332 89
all 2333
imp 2334 89
+ 1712 2329
= 17 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 89
imp 2328 2344
imp 2345 89
imp 2346 89
imp 232 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
= 217 216
imp 2356 89
all 2357
imp 2358 89
imp 1698 416
all 2360
all 2361
= 330 1707
imp 2363 89
all 2364
imp 2365 89
+ 1712 112
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 2362 2375
imp 2376 89
imp 2377 89
imp 232 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 330 5
imp 2387 89
all 2388
imp 2389 89
imp 2386 2390
imp 2359 2391
imp 2010 2392
imp 495 2393
imp 303 1670
imp 2043 2395
imp 1500 2396
all 2397
= 1557 5
imp 2399 89
all 2400
imp 2401 89
imp 2130 2402
imp 1665 2403
imp 2116 2404
imp 2059 2405
all 2406
all 2407
imp 2212 1669
imp 1665 2409
imp 2198 2410
imp 2146 2411
all 2412
all 2413
all 2414
spec 1693 17 1788
spec 2415 5 2416
spec 2408 51 2417
spec 2398 216 2418
spec 2394 1766 2419
imp 391 89
imp 1117 89
= 7 127
imp 2423 89
all 2424
imp 2425 89
imp 2422 2426
spec 486 17 1788
spec 2427 51 2428
imp 1748 191
imp 503 2430
imp 1505 191
= 330 691
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 451 2437
imp 2438 89
imp 2439 89
imp 2130 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 387 2445
imp 1500 2446
imp 2447 89
imp 394 2448
imp 2449 89
imp 2450 89
imp 2432 2451
imp 2452 89
imp 2453 191
imp 1505 2454
all 2455
spec 1594 17 1788
spec 2456 5 2457
spec 2431 51 2458
mp 391 2459 1788
mp 1950 2460 1788
mp 1921 2240 2461
intro 2462
mp 2421 2429 2463
mp 383 2420 2464
mp 1950 2465 1788
spec 92 216 1788
mp 2359 2466 2467
spec 1732 17 1788
mp 2355 2468 2469
mp 1917 2325 2470
intro 2471
intro 2472
imp 1748 721
spec 2474 1 1788
mp 473 2475 1788
subst 1748 1 51 2476 1788
mp 1950 2473 2477
mp 1920 1788 2478
intro 2479
gen 2480
mp 1334 1913 2481
intro 2482
dne 2483
intro 2484
mp 1774 1788 2485
imp 1505 393
imp 1507 393
imp 510 1525
all 2489
all 2490
imp 2491 547
imp 2492 89
imp 2493 89
imp 232 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 1565
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 945 2507
imp 1500 2508
imp 2509 89
imp 2488 2510
imp 2511 89
imp 2512 89
imp 2487 2513
imp 2514 89
imp 1507 191
imp 2130 1565
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 945 2521
imp 1500 2522
imp 2523 89
imp 2516 2524
imp 2525 89
imp 2526 89
imp 2432 2527
imp 2528 89
imp 2529 104
imp 2515 2530
all 2531
imp 2052 393
imp 510 2076
all 2534
all 2535
imp 2536 547
imp 2537 89
imp 2538 89
imp 232 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
= 563 310
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 562 2552
imp 2553 89
imp 2554 89
imp 2547 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 499 2560
imp 2059 2561
imp 2562 89
imp 506 2563
imp 2564 89
imp 2565 89
imp 2533 2566
imp 2567 89
imp 2052 191
imp 2212 2555
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 499 2574
imp 2059 2575
imp 2576 89
imp 1735 2577
imp 2578 89
imp 2579 89
imp 2569 2580
imp 2581 89
imp 2582 104
imp 2568 2583
all 2584
all 2585
spec 1753 17 1788
spec 2586 5 2587
spec 2532 1 2588
spec 1750 51 2589
mp 473 2590 1788
imp 456 2010
imp 451 2592
imp 1937 2593
imp 567 2515
imp 562 2595
imp 1394 2596
all 2597
imp 2436 2568
imp 451 2599
imp 2130 2600
all 2601
all 2602
spec 1762 17 1788
spec 2603 5 2604
spec 2598 51 2605
spec 2594 17 2606
mp 1977 2607 2323
mp 117 1788 1788
intro 2609
intro 2610
mp 1919 1788 2611
intro 2612
dne 2613
mp 117 2608 2614
mp 1917 1788 1788
intro 2616
intro 2617
mp 1919 1788 2618
intro 2619
dne 2620
mp 1917 2615 2621
mp 1950 2591 2622
intro 2623
gen 2624
intro 2625
mp 1775 2486 2626
intro 2627
gen 2628
gen 2629
mp 1780 1908 2630
intro 2631
imp 567 1578
imp 562 2633
imp 558 2634
imp 945 2635
imp 1500 2636
imp 2054 393
imp 2547 2103
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 1487 2643
imp 2059 2644
imp 2645 89
imp 2638 2646
imp 2647 89
imp 2648 89
imp 2533 2649
imp 2650 89
imp 1561 2651
imp 1556 2652
imp 2130 2653
imp 1487 2654
imp 2059 2655
all 2656
= 330 310
imp 2658 89
all 2659
imp 2660 89
imp 2141 393
imp 510 2163
all 2663
all 2664
imp 2665 547
imp 2666 89
imp 2667 89
imp 232 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
= 563 401
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 562 2681
imp 2682 89
imp 2683 89
imp 2676 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 499 2689
imp 2146 2690
imp 2691 89
imp 506 2692
imp 2693 89
imp 2694 89
imp 2662 2695
imp 2696 89
imp 2661 2697
imp 451 2698
imp 2212 2699
imp 499 2700
imp 2146 2701
all 2702
all 2703
spec 592 112 1788
spec 2704 17 2705
spec 2657 5 2706
spec 2637 1 2707
mp 495 2708 1788
imp 108 308
imp 387 2710
all 2711
spec 125 51 1788
spec 2712 1 2713
spec 2711 17 2714
imp 558 308
imp 2130 308
all 2717
spec 835 112 1788
= 304 216
imp 2720 89
all 2721
imp 2722 89
imp 1253 308
imp 2723 2724
spec 2712 216 2713
spec 2725 112 2726
spec 102 51 1788
mp 2723 2727 2728
mp 495 2729 1788
mp 945 2719 2730
spec 2718 5 2731
spec 2716 1 2732
mp 447 2733 1788
mp 308 2715 2734
mp 451 2735 1788
mp 499 2709 2736
mp 447 2737 1788
mp 451 2738 1788
mp 456 2739 1788
intro 2740
imp 567 1500
imp 562 2742
= 169 691
imp 2744 89
all 2745
imp 2746 89
imp 2747 2059
imp 204 2748
all 2749
spec 1758 112 1788
spec 2750 17 2751
spec 2743 1 2752
mp 451 2753 1788
mp 456 2754 1788
mp 495 2741 2755
intro 2756
intro 2757
intro 2758
gen 2759
gen 2760
gen 2761
gen 2762
mp 1763 2632 2763
intro 2764
= 169 17
imp 2766 89
all 2767
imp 2768 89
spec 181 5 1788
+ 355 1
= 2771 17
imp 2772 89
all 2773
imp 2774 89
* 17 127
= 330 2776
imp 2777 89
all 2778
imp 2779 89
+ 2776 1
= 2781 5
imp 2782 89
all 2783
imp 2784 89
imp 2785 2390
imp 2780 2786
= 563 17
imp 2788 89
all 2789
imp 2790 89
imp 108 1669
imp 2791 2792
all 2793
* 1 17
spec 125 6 1788
spec 2794 2795 2796
spec 2787 5 2797
mp 359 2798 1788
= 2771 5
imp 2800 89
all 2801
imp 2802 89
= 2781 17
imp 2804 89
all 2805
imp 2806 89
imp 108 2785
imp 2807 2808
+ 1219 1
= 2810 17
imp 2811 89
all 2812
imp 2813 89
= 2810 5
imp 2815 89
all 2816
imp 2817 89
imp 108 2818
imp 2814 2819
all 2820
spec 125 2795 1788
spec 2821 1 2822
spec 2809 5 2823
= 2771 355
imp 2825 89
all 2826
imp 2827 89
= 2781 2776
imp 2829 89
all 2830
imp 2831 89
imp 2785 2785
imp 2832 2833
spec 2821 2795 2822
spec 2834 1 2835
= 2795 2795
= 355 1
imp 2838 2785
spec 110 2795 1788
spec 2839 2795 2840
refl 2795
law 2842
mp 2837 2841 2843
mp 2828 2836 2844
* 5 51
+ 2846 1
= 2847 5
imp 2848 89
all 2849
imp 2850 89
= 2771 2846
imp 2852 89
all 2853
imp 2854 89
* 17 51
= 2781 2856
imp 2857 89
all 2858
imp 2859 89
+ 2856 1
= 2861 5
imp 2862 89
all 2863
imp 2864 89
imp 2865 2785
imp 2860 2866
spec 2821 52 2822
spec 2867 1 2868
= 25 17
imp 2870 89
all 2871
imp 2872 89
= 2781 69
imp 2874 89
all 2875
imp 2876 89
imp 1117 2877
imp 2873 2878
= 113 112
imp 2880 89
all 2881
imp 2882 89
+ 934 1
= 2884 148
imp 2885 89
all 2886
imp 2887 89
imp 108 2888
imp 2883 2889
all 2890
spec 157 1 1788
spec 156 1 2892
spec 2891 17 2893
spec 2879 51 2894
spec 92 1 1788
mp 92 2895 2896
mp 391 2897 1788
mp 2855 2869 2898
= 2846 1
imp 2900 2865
spec 110 52 1788
spec 2901 1 2902
spec 53 1 1788
mp 53 2903 2904
mp 2851 2899 2905
mp 2803 2845 2906
mp 2803 2824 2907
mp 204 2908 1788
mp 2775 2799 2909
mp 2769 2770 2910
intro 2911
mp 2421 2429 2912
intro 2913
intro 2914
gen 2915
gen 2916
gen 2917
mp 1759 2765 2918
intro 2919
imp 503 89
imp 505 89
= 17 1
imp 451 2923
imp 121 2924
spec 214 5 1788
spec 2925 1 2926
imp 292 89
spec 490 1 1788
spec 489 5 2929
imp 2529 2521
imp 945 2931
imp 1500 2932
imp 2661 89
imp 451 2934
imp 2935 89
imp 2936 89
imp 2212 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 387 2942
imp 2059 2943
imp 2944 89
imp 394 2945
imp 2946 89
imp 2947 89
imp 2569 2948
imp 2949 89
imp 2950 2942
imp 387 2951
imp 2059 2952
all 2953
spec 478 112 1788
spec 2954 17 2955
spec 2933 5 2956
mp 495 2957 1788
mp 499 2958 1788
mp 584 2959 1788
= 563 127
imp 2961 89
all 2962
imp 2963 89
spec 181 112 1788
= 1557 17
imp 2966 89
all 2967
imp 2968 89
imp 108 2402
imp 2969 2970
= 2095 17
imp 2972 89
all 2973
imp 2974 89
= 2095 5
imp 2976 89
all 2977
imp 2978 89
imp 108 2979
imp 2975 2980
all 2981
spec 125 329 1788
spec 2982 1 2983
spec 2971 112 2984
= 330 127
imp 2986 89
all 2987
imp 2988 89
imp 1552 2402
imp 2989 2990
imp 2116 2991
imp 1487 2992
imp 2059 2993
= 304 395
imp 2995 89
all 2996
imp 2997 89
imp 2141 1507
= 252 0
imp 3000 1507
= 169 511
imp 3002 89
all 3003
imp 3004 89
imp 3005 2163
all 3006
all 3007
s 309
* 3009 5
s 3010
= 330 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 112
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3008 3025
imp 3026 89
imp 3027 89
imp 232 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
= 8 309
imp 3037 89
all 3038
imp 3039 89
+ 3009 1
= 3041 401
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 89
imp 3036 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2998 3054
imp 2146 3055
imp 3056 89
imp 3001 3057
imp 3058 89
imp 3059 89
imp 2999 3060
imp 3061 89
imp 2212 2979
imp 2791 3063
imp 3062 3064
imp 2998 3065
imp 2146 3066
all 3067
= 217 400
imp 3069 89
all 3070
imp 3071 89
= 304 309
imp 3073 89
all 3074
imp 3075 89
+ 400 1
= 3077 51
imp 3078 89
all 3079
imp 3080 89
imp 3081 505
= 395 0
imp 3083 505
v n13
* 5 3085
s 3086
+ 3087 1
= 3088 258
imp 3089 89
all 3090
imp 3091 89
+ 263 3086
= 127 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 251 3100
imp 1445 3101
all 3102
all 3103
imp 3104 1541
imp 3105 89
imp 3106 89
imp 232 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 8 400
imp 3116 89
all 3117
imp 3118 89
s 400
+ 3120 1
= 3121 512
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3115 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3076 3134
imp 3072 3135
imp 3136 89
imp 3084 3137
imp 3138 89
imp 3139 89
imp 3082 3140
imp 3141 89
imp 399 2163
all 3143
all 3144
imp 3145 436
imp 3146 89
imp 3147 89
imp 232 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 3041 5
imp 3157 89
all 3158
imp 3159 89
imp 3156 3160
imp 1665 3161
imp 3142 3162
imp 3076 3163
imp 3072 3164
all 3165
all 3166
= 217 511
imp 3168 89
all 3169
imp 3170 89
+ 511 1
= 3172 51
imp 3173 89
all 3174
imp 3175 89
imp 3176 505
v n14
* 5 3178
s 3179
+ 3180 1
= 3181 258
imp 3182 89
all 3183
imp 3184 89
+ 263 3179
= 127 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 251 3193
imp 1445 3194
all 3195
all 3196
imp 3197 1541
imp 3198 89
imp 3199 89
imp 232 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
= 1557 1510
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 1556 3213
imp 3214 89
imp 3215 89
imp 3208 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 945 3221
imp 3171 3222
imp 3223 89
imp 1508 3224
imp 3225 89
imp 3226 89
imp 3177 3227
imp 3228 89
imp 399 3101
all 3230
all 3231
imp 3232 436
imp 3233 89
imp 3234 89
imp 232 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 1669
imp 1665 3244
imp 3229 3245
imp 945 3246
imp 3171 3247
all 3248
all 3249
all 3250
spec 1678 127 1788
spec 3251 112 3252
spec 3167 5 3253
spec 3068 17 3254
spec 2994 1 3255
mp 1500 3256 1788
mp 945 3257 1788
mp 2515 3258 1788
mp 1201 3259 1788
mp 558 3260 1788
mp 1669 2985 3261
mp 562 3262 1788
mp 2964 2965 3263
intro 3264
mp 567 1788 1788
intro 3266
intro 3267
mp 569 1788 3268
intro 3269
dne 3270
mp 567 3265 3271
intro 3272
mp 562 1788 1788
intro 3274
intro 3275
mp 569 1788 3276
intro 3277
dne 3278
mp 562 3273 3279
intro 3280
mp 570 1788 1788
intro 3282
intro 3283
mp 572 1788 3284
intro 3285
dne 3286
mp 570 3281 3287
intro 3288
mp 558 1788 1788
intro 3290
intro 3291
mp 572 1788 3292
intro 3293
dne 3294
mp 558 3289 3295
intro 3296
mp 573 3297 1788
mp 89 1788 3298
intro 3299
gen 3300
mp 575 2960 3301
intro 3302
dne 3303
intro 3304
mp 2928 2930 3305
mp 108 2927 3306
imp 2390 89
imp 3308 451
spec 490 5 1788
spec 3309 1 3310
spec 2933 1 2956
mp 495 3312 1788
mp 499 3313 1788
mp 1748 3314 1788
imp 2052 1507
imp 2054 1507
imp 3005 2076
all 3318
all 3319
imp 3320 3025
imp 3321 89
imp 3322 89
imp 232 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 2103
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 1487 3336
imp 2059 3337
imp 3338 89
imp 3317 3339
imp 3340 89
imp 3341 89
imp 3316 3342
imp 3343 89
imp 2502 2402
imp 840 3345
imp 3344 3346
imp 1487 3347
imp 2059 3348
imp 2141 2054
imp 3000 2054
= 169 1509
imp 3352 89
all 3353
imp 3354 89
imp 3355 2163
all 3356
all 3357
* 3120 5
s 3359
= 330 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 112
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3358 3374
imp 3375 89
imp 3376 89
imp 232 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 3049
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 2998 3390
imp 2146 3391
imp 3392 89
imp 3351 3393
imp 3394 89
imp 3395 89
imp 3350 3396
imp 3397 89
imp 2969 3063
imp 3398 3399
imp 2998 3400
imp 2146 3401
all 3402
spec 3167 17 3253
spec 3403 5 3404
spec 3349 1 3405
mp 1500 3406 1788
mp 945 3407 1788
mp 1578 3408 1788
mp 1665 3409 1788
mp 1394 3410 1788
mp 1669 2985 3411
mp 562 3412 1788
mp 2964 2965 3413
intro 3414
mp 567 3415 3271
intro 3416
mp 562 3417 3279
intro 3418
mp 1736 1788 3284
intro 3420
dne 3421
mp 570 3419 3422
intro 3423
mp 1394 1788 1788
intro 3425
intro 3426
mp 1736 1788 3427
intro 3428
dne 3429
mp 1394 3424 3430
intro 3431
mp 1737 3432 1788
mp 89 1788 3433
intro 3434
gen 3435
mp 1739 3315 3436
intro 3437
dne 3438
intro 3439
mp 488 3311 3440
mp 204 3307 3441
intro 3442
= 0 17
imp 3444 89
= 2 112
imp 3446 89
all 3447
imp 3448 89
spec 2234 17 2235
spec 97 17 1788
mp 3449 3450 3451
subst 191 0 17 1788 2314
mp 505 1788 3453
intro 3454
mp 3445 3452 3455
mp 499 3443 3456
intro 3457
= 1501 5
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
= 7 252
imp 3464 89
all 3465
imp 3466 89
imp 3463 3467
spec 486 112 1788
spec 3468 51 3469
mp 2921 3470 1788
mp 495 3458 3471
mp 104 1788 3472
intro 3473
= 1 5
= 304 691
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 1306 3480
imp 3481 89
imp 3482 89
imp 2130 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 1302 3488
imp 1500 3489
imp 3490 89
imp 1602 3491
imp 3492 89
imp 3493 89
imp 2432 3494
imp 3495 89
imp 3496 191
spec 1625 112 1788
spec 3497 1 3498
imp 2747 89
imp 204 3500
imp 3501 89
imp 3502 89
imp 2502 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 308 3508
imp 1500 3509
imp 3510 89
imp 855 3511
imp 3512 89
imp 3513 89
imp 2487 3514
imp 3515 89
subst 3516 17 0 1788 1788
mp 2283 3499 3517
refl 1
law 3519
subst 3475 1 0 3518 3520
imp 297 393
imp 558 2270
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 1302 3527
imp 495 3528
imp 3529 89
imp 3522 3530
imp 3531 89
imp 3532 89
imp 504 3533
imp 3534 89
spec 3497 5 3498
imp 191 505
imp 1552 3503
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 308 3542
imp 1500 3543
imp 3544 89
imp 3537 3545
imp 3546 89
imp 3547 89
imp 1506 3548
imp 3549 89
subst 3550 17 0 1788 1788
mp 3535 3536 3551
subst 2923 0 1 3521 3552
mp 104 1788 3553
intro 3554
mp 2922 3474 3555
intro 3556
dne 3557
mp 104 1788 3558
intro 3559
imp 2529 191
imp 1505 3561
imp 2950 191
imp 2052 3563
all 3564
spec 1594 112 1788
spec 3565 17 3566
spec 3562 1 3567
mp 503 3568 1788
mp 1748 3569 1788
subst 3475 1 0 3570 3520
spec 3562 5 3567
mp 503 3572 1788
mp 584 3573 1788
subst 2923 0 1 3571 3574
mp 104 1788 3575
intro 3576
mp 2921 3560 3577
intro 3578
dne 3579
intro 3580
intro 3581
gen 3582
gen 3583
gen 3584
gen 3585
mp 1754 2920 3586
intro 3587
imp 1630 706
all 3589
all 3590
imp 3591 1649
imp 3592 89
imp 3593 89
imp 232 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 1698 706
all 3603
all 3604
* 112 127
s 3606
+ 3607 1
= 3608 1707
imp 3609 89
all 3610
imp 3611 89
+ 1712 3606
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 3605 3621
imp 3622 89
imp 3623 89
imp 232 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3602 3632
spec 1248 1 1788
spec 1247 51 3634
spec 3633 1 3635
spec 1660 1 1788
mp 1660 3636 3637
gen 3638
mp 1733 3588 3639
intro 3640
imp 562 89
spec 486 1 1788
spec 485 112 3643
= 330 112
imp 3645 89
all 3646
imp 3647 89
spec 181 17 1788
imp 121 1669
imp 840 3650
all 2971
spec 125 168 1788
spec 3652 5 3653
spec 3651 17 3654
mp 1665 3655 1788
= 113 127
imp 3657 89
all 3658
imp 3659 89
imp 1556 3660
imp 2502 3661
imp 3344 3662
imp 2059 3663
= 25 252
imp 3665 89
all 3666
imp 3667 89
imp 2094 3668
imp 2212 3669
imp 3398 3670
imp 2146 3671
all 3672
imp 3040 956
imp 3156 3674
imp 3142 3675
imp 3072 3676
all 3677
all 3678
imp 3243 1680
imp 3229 3680
imp 3171 3681
all 3682
all 3683
all 3684
spec 1687 127 1788
spec 3685 112 3686
spec 3679 17 3687
spec 3673 5 3688
spec 3664 1 3689
mp 1500 3690 1788
mp 1578 3691 1788
mp 1394 3692 1788
mp 562 3693 1788
mp 956 3656 3694
mp 3648 3649 3695
intro 3696
mp 3642 3644 3697
intro 3698
intro 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
gen 3705
gen 3706
mp 1694 3641 3707
intro 3708
imp 1665 89
imp 1669 89
imp 3711 562
spec 490 17 1788
spec 3712 5 3713
spec 2711 112 2714
imp 2502 308
imp 2212 308
all 3717
spec 835 127 1788
spec 2725 127 2726
mp 2723 3720 2728
mp 1500 3721 1788
mp 1487 3719 3722
spec 3718 5 3723
spec 3716 1 3724
mp 1394 3725 1788
mp 308 3715 3726
mp 562 3727 1788
mp 945 3407 3728
mp 1578 3729 1788
mp 1665 3730 1788
mp 1394 3731 1788
mp 1669 2985 3732
mp 562 3733 1788
mp 2964 2965 3734
intro 3735
mp 3710 3714 3736
intro 3737
intro 3738
intro 3739
intro 3740
gen 3741
gen 3742
gen 3743
gen 3744
gen 3745
mp 1688 3709 3746
intro 3747
imp 2054 191
imp 2212 2103
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 1487 3754
imp 2059 3755
imp 3756 89
imp 3749 3757
imp 3758 89
imp 3759 89
imp 2569 3760
imp 3761 89
imp 3762 3754
imp 1487 3763
imp 2059 3764
imp 2141 191
= 330 401
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 451 3771
imp 3772 89
imp 3773 89
imp 3156 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 387 3779
imp 2146 3780
imp 3781 89
imp 394 3782
imp 3783 89
imp 3784 89
imp 3766 3785
imp 3786 89
imp 3787 3779
imp 387 3788
imp 2146 3789
all 3790
spec 478 127 1788
spec 3791 112 3792
spec 3765 17 3793
mp 1500 3794 1788
mp 945 3795 1788
mp 1578 3796 1788
+ 691 1
= 3798 17
imp 3799 89
all 3800
imp 3801 89
* 17 309
= 2095 3803
imp 3804 89
all 3805
imp 3806 89
+ 3803 1
= 3808 5
imp 3809 89
all 3810
imp 3811 89
imp 3812 2979
imp 3807 3813
= 3041 17
imp 3815 89
all 3816
imp 3817 89
imp 108 3160
imp 3818 3819
all 3820
* 1 252
spec 125 420 1788
spec 3821 3822 3823
spec 3814 5 3824
mp 1561 3825 1788
imp 2491 1363
imp 3827 89
imp 3828 89
imp 232 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
= 169 3120
imp 3838 89
all 3839
imp 3840 89
imp 3841 1525
all 3842
all 3843
* 112 400
s 3845
+ 3846 1
s 748
* 3848 5
s 3849
= 3847 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 3845
= 17 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
imp 3863 89
imp 3844 3864
imp 3865 89
imp 3866 89
imp 232 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
= 1557 127
imp 3876 89
all 3877
imp 3878 89
s 511
= 169 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 2076
all 3885
all 3886
* 127 511
s 3888
+ 3889 1
s 3009
* 3891 5
s 3892
= 3890 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 3888
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3887 3907
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 2090 3812
imp 3918 3919
imp 3879 3920
imp 3076 3921
= 304 400
imp 3923 89
all 3924
imp 3925 89
= 2095 252
imp 3927 89
all 3928
imp 3929 89
s 1509
= 169 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 2163
all 3936
all 3937
s 3120
* 3939 5
s 3940
= 563 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 127
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3954 89
imp 3938 3955
imp 3956 89
imp 3957 89
imp 232 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3036 108
imp 3966 3967
imp 3930 3968
imp 3926 3969
all 3970
= 304 511
imp 3972 89
all 3973
imp 3974 89
= 3041 112
imp 3976 89
all 3977
imp 3978 89
s 2060
= 169 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 3101
all 3985
all 3986
s 3880
* 3988 5
s 3989
= 563 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 127
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 89
imp 3987 4004
imp 4005 89
imp 4006 89
imp 232 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 510 3101
all 4016
all 4017
imp 4018 547
imp 4019 89
imp 4020 89
imp 232 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 108
imp 4015 4030
imp 3979 4031
imp 3975 4032
all 4033
all 4034
= 304 1509
imp 4036 89
all 4037
imp 4038 89
imp 3197 1464
imp 4040 89
imp 4041 89
imp 232 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 510 3194
all 4051
all 4052
imp 4053 547
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 108
imp 4050 4065
imp 132 4066
imp 4039 4067
all 4068
all 4069
all 4070
spec 1495 252 1788
spec 4071 329 4072
spec 4035 17 4073
spec 3971 3822 4074
spec 3922 5 4075
spec 2725 252 2726
mp 2723 4077 2728
mp 2059 4078 1788
mp 2998 4076 4079
mp 840 4080 1788
* 112 511
s 4082
+ 4083 1
= 4084 3893
imp 4085 89
all 4086
imp 4087 89
+ 3898 4082
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 3887 4097
imp 4098 89
imp 4099 89
imp 232 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 3331 4108
imp 752 2163
all 4110
all 4111
* 112 1509
s 4113
+ 4114 1
= 4115 758
imp 4116 89
all 4117
imp 4118 89
+ 763 4113
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4112 4128
imp 4129 89
imp 4130 89
imp 232 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 3156 4139
all 4140
spec 1248 252 1788
spec 4141 112 4142
spec 4109 1 4143
mp 1552 4144 1788
mp 3875 4081 4145
mp 3837 4146 1788
mp 3802 3826 4147
intro 4148
mp 1561 1788 1788
intro 4150
intro 4151
mp 1563 1788 4152
intro 4153
dne 4154
mp 1561 4149 4155
intro 4156
mp 1556 1788 1788
intro 4158
intro 4159
mp 1563 1788 4160
intro 4161
dne 4162
mp 1556 4157 4163
intro 4164
mp 1564 1788 1788
intro 4166
intro 4167
mp 1566 1788 4168
intro 4169
dne 4170
mp 1564 4165 4171
intro 4172
mp 1552 1788 1788
intro 4174
intro 4175
mp 1566 1788 4176
intro 4177
dne 4178
mp 1552 4173 4179
intro 4180
mp 1567 4181 1788
mp 2969 1788 4182
intro 4183
gen 4184
mp 1569 3797 4185
intro 4186
dne 4187
intro 4188
intro 4189
intro 4190
intro 4191
intro 4192
gen 4193
gen 4194
gen 4195
gen 4196
gen 4197
mp 1679 3748 4198
intro 4199
spec 56 1 1788
= 3608 1635
imp 4202 89
all 4203
imp 4204 89
+ 1640 3606
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 89
imp 3591 4214
imp 4215 89
imp 4216 89
imp 232 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 720 4225
spec 1247 0 3634
spec 4226 51 4227
spec 287 1 1788
mp 287 4228 4229
subst 3602 55 1 4201 4230
gen 4231
mp 1661 4200 4232
intro 4233
mp 1620 1788 1788
intro 4235
intro 4236
mp 1622 1788 4237
intro 4238
dne 4239
mp 1602 1788 1788
intro 4241
intro 4242
mp 1619 4240 4243
intro 4244
dne 4245
mp 297 4246 2314
intro 4247
gen 4248
gen 4249
mp 1626 4234 4250
intro 4251
imp 1505 89
imp 2502 1556
imp 3660 4254
imp 3344 4255
imp 1487 4256
imp 2059 4257
imp 2212 2094
imp 3668 4259
imp 3398 4260
imp 2998 4261
imp 2146 4262
all 4263
imp 3156 3040
imp 956 4265
imp 3142 4266
imp 3076 4267
imp 3072 4268
all 4269
all 4270
imp 3243 562
imp 956 4272
imp 3229 4273
imp 945 4274
imp 3171 4275
all 4276
all 4277
all 4278
spec 1587 127 1788
spec 4279 112 4280
spec 4271 17 4281
spec 4264 5 4282
spec 4258 1 4283
= 2048 5
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
= 7 395
imp 4290 89
all 4291
imp 4292 89
imp 4289 4293
spec 486 127 1788
spec 4294 51 4295
mp 4253 4296 1788
mp 1500 4284 4297
mp 945 4298 1788
mp 1578 4299 1788
mp 956 4300 1788
mp 1394 4301 1788
mp 562 1788 4302
intro 4303
imp 236 527
all 4305
all 4306
imp 4307 343
imp 4308 89
imp 4309 89
imp 232 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 236 1525
all 4319
all 4320
imp 4321 343
imp 4322 89
imp 4323 89
imp 232 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 721
spec 723 127 1788
spec 4333 1 4334
imp 1069 1525
all 4336
all 4337
* 329 5
s 4339
= 563 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 127
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
imp 4353 89
imp 4338 4354
imp 4355 89
imp 4356 89
imp 232 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
= 25 0
imp 4366 89
all 4367
imp 4368 89
spec 1589 5 1788
imp 3762 191
imp 2052 4371
imp 3787 191
imp 2141 4373
all 4374
spec 1594 127 1788
spec 4375 112 4376
spec 4372 17 4377
mp 1505 4378 1788
mp 1578 4379 1788
subst 121 17 0 4380 1788
mp 4369 4370 4381
subst 4365 5 0 4382 1788
mp 4318 4335 4383
subst 3475 1 51 4384 3520
subst 1556 51 1 4385 1788
mp 562 1788 4386
intro 4387
mp 4253 4304 4388
intro 4389
dne 4390
intro 4391
intro 4392
intro 4393
intro 4394
gen 4395
gen 4396
gen 4397
gen 4398
gen 4399
mp 1600 4252 4400
intro 4401
mp 392 1788 1788
intro 4403
intro 4404
mp 472 1788 4405
intro 4406
dne 4407
mp 391 4408 1788
intro 4409
intro 4410
gen 4411
gen 4412
gen 4413
mp 1595 4402 4414
intro 4415
spec 214 1 1788
spec 213 0 4417
mp 1306 4418 1788
spec 97 1 1788
mp 97 4419 4420
intro 4421
gen 4422
mp 1590 4416 4423
intro 4424
= 128 17
imp 4426 89
all 4427
imp 4428 89
imp 108 1117
imp 4429 4430
all 4431
spec 125 5 1788
spec 4432 1 4433
spec 123 127 4434
= 128 252
imp 4436 89
all 4437
imp 4438 89
= 1557 1450
imp 4440 89
all 4441
imp 4442 89
+ 1455 252
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 4451 89
imp 2079 4452
imp 4453 89
imp 4454 89
imp 232 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 3331 121
imp 4463 4464
imp 4439 4465
imp 3076 4466
= 1501 395
imp 4468 89
all 4469
imp 4470 89
= 563 3011
imp 4472 89
all 4473
imp 4474 89
+ 3016 127
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 3008 4484
imp 4485 89
imp 4486 89
imp 232 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 3385 108
imp 4495 4496
imp 4471 4497
imp 3926 4498
all 4499
= 2048 112
imp 4501 89
all 4502
imp 4503 89
imp 3355 3101
all 4505
all 4506
= 563 3360
imp 4508 89
all 4509
imp 4510 89
+ 3365 127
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
imp 232 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 4030
imp 4504 4532
imp 3975 4533
all 4534
all 4535
spec 4071 17 4072
spec 4536 112 4537
spec 4500 5 4538
spec 4467 1 4539
mp 2998 4540 4079
mp 3660 4541 1788
mp 3837 4542 1788
mp 1552 4543 1788
mp 108 4435 4544
mp 1556 4545 1788
intro 4546
mp 1561 4547 4155
intro 4548
mp 1556 4549 4163
intro 4550
mp 1564 4551 4171
intro 4552
mp 1552 4553 4179
intro 4554
mp 1567 4555 1788
mp 3668 1788 4556
intro 4557
gen 4558
mp 1569 3797 4559
intro 4560
dne 4561
intro 4562
intro 4563
intro 4564
intro 4565
intro 4566
gen 4567
gen 4568
gen 4569
gen 4570
gen 4571
mp 1588 4425 4572
intro 4573
= 882 5
imp 4575 89
all 4576
imp 4577 89
imp 192 121
imp 4578 4579
spec 1344 5 1788
spec 4580 1 4581
= 1501 127
imp 4583 89
all 4584
imp 4585 89
imp 3005 1525
all 4587
all 4588
= 1557 3011
imp 4590 89
all 4591
imp 4592 89
+ 3016 252
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 4589 4602
imp 4603 89
imp 4604 89
imp 232 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 1552 4578
imp 4613 4614
imp 4586 4615
= 2048 252
imp 4617 89
all 4618
imp 4619 89
imp 3355 2076
all 4621
all 4622
imp 4623 4520
imp 4624 89
imp 4625 89
imp 232 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 3331 1341
imp 4634 4635
imp 4620 4636
all 4637
= 2137 112
imp 4639 89
all 4640
imp 4641 89
= 169 2060
imp 4643 89
all 4644
imp 4645 89
imp 4646 2163
all 4647
all 4648
* 3880 5
s 4650
= 563 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 127
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
imp 4664 89
imp 4649 4665
imp 4666 89
imp 4667 89
imp 232 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 2676 1341
imp 4676 4677
imp 4642 4678
all 4679
all 4680
imp 3104 1464
imp 4682 89
imp 4683 89
imp 232 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4029 1341
imp 4692 4693
imp 132 4694
all 4695
all 4696
all 4697
spec 1482 127 1788
spec 4698 112 4699
spec 4681 17 4700
spec 4638 5 4701
spec 4616 1 4702
mp 132 4703 1788
mp 1475 4704 1788
mp 558 4705 1788
mp 1341 4582 4706
imp 308 2232
spec 189 0 1788
spec 4708 1 4709
imp 1552 308
mp 1487 3719 1788
spec 3718 17 4712
spec 4711 1 4713
mp 558 4714 1788
mp 308 4710 4715
subst 3475 1 0 1788 3520
mp 2231 4716 4717
intro 4718
mp 192 4707 4719
intro 4720
intro 4721
intro 4722
intro 4723
gen 4724
gen 4725
gen 4726
gen 4727
gen 4728
mp 1496 4574 4729
intro 4730
imp 2212 89
all 4732
imp 3156 89
all 4734
imp 4735 89
spec 1349 252 1788
spec 4736 1 4737
* 127 1
= 4739 112
imp 4740 89
all 4741
imp 4742 89
* 252 1
= 4744 5
imp 4745 89
all 4746
imp 4747 89
imp 3320 4602
imp 4749 89
imp 4750 89
imp 232 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
* 395 112
s 4760
+ 4761 1
= 4762 3011
imp 4763 89
all 4764
imp 4765 89
+ 3016 4760
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 3320 4775
imp 4776 89
imp 4777 89
imp 232 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
* 309 127
s 4787
+ 4788 1
= 4789 3360
imp 4790 89
all 4791
imp 4792 89
+ 3365 4787
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 3358 4802
imp 4803 89
imp 4804 89
imp 232 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
* 127 5
= 4814 1
imp 3385 4815
imp 4813 4816
imp 4646 3101
all 4818
all 4819
imp 4820 4665
imp 4821 89
imp 4822 89
imp 232 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
= 330 4651
imp 4832 89
all 4833
imp 4834 89
+ 4656 112
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 4820 4844
imp 4845 89
imp 4846 89
imp 232 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 104
imp 4831 4856
all 4857
imp 4053 1363
imp 4859 89
imp 4860 89
imp 232 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4064 104
imp 4869 4870
all 4871
all 4872
spec 1379 395 1788
spec 4873 127 4874
spec 4858 882 4875
spec 4817 17 4876
imp 1069 2163
all 4878
all 4879
= 4789 4340
imp 4881 89
all 4882
imp 4883 89
+ 4345 4787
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
imp 232 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
+ 2060 309
= 169 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 2163
all 4910
all 4911
* 309 112
s 4913
+ 4914 1
+ 511 252
s 4916
* 4917 5
s 4918
= 4915 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 4913
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4912 4933
imp 4934 89
imp 4935 89
imp 232 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 2676 4944
+ 2147 395
= 169 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 3101
all 4951
all 4952
* 400 112
s 4954
+ 4955 1
+ 1509 127
s 4957
* 4958 5
s 4959
= 4956 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 4954
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 89
imp 4953 4974
imp 4975 89
imp 4976 89
imp 232 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 3243 4985
all 4986
= 2095 3360
imp 4988 89
all 4989
imp 4990 89
+ 3365 395
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 89
imp 4623 5000
imp 5001 89
imp 5002 89
imp 232 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 4649 4844
imp 5012 89
imp 5013 89
imp 232 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 399 3194
all 5023
all 5024
imp 5025 436
imp 5026 89
imp 5027 89
imp 232 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
+ 3085 395
= 169 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 3194
all 5042
all 5043
+ 2060 127
s 5045
* 5046 5
s 5047
= 1405 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 1403
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
imp 5044 5062
imp 5063 89
imp 5064 89
imp 232 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5036 5073
all 5074
all 5075
imp 5022 5076
v n15
* 5 5078
s 5079
+ 5080 1
= 5081 258
imp 5082 89
all 5083
imp 5084 89
+ 263 5079
= 127 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 251 5093
imp 399 5094
all 5095
all 5096
imp 5097 436
imp 5098 89
imp 5099 89
imp 232 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 1399 5094
all 5109
all 5110
imp 5111 1423
imp 5112 89
imp 5113 89
imp 232 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5108 5122
all 5123
all 5124
imp 3243 5125
all 5126
spec 1440 395 1788
spec 5127 252 5128
spec 5077 112 5129
mp 5011 5130 1788
spec 4987 5 5131
spec 4945 1 5132
mp 2212 5133 1788
subst 4904 1037 127 1788 5134
mp 4786 4877 5135
mp 4759 5136 1788
= 882 882
= 4739 4814
imp 5139 89
spec 5140 1 1788
refl 882
law 5142
mp 5138 5141 5143
intro 5144
subst 4748 882 17 5137 5145
mp 4743 1788 5146
intro 5147
gen 5148
mp 4733 4738 5149
intro 5150
dne 5151
mp 886 1788 5152
intro 5153
gen 5154
mp 131 1788 5155
intro 5156
dne 5157
intro 5158
intro 5159
intro 5160
gen 5161
gen 5162
gen 5163
gen 5164
gen 5165
mp 1483 4731 5166
intro 5167
imp 752 527
all 5169
all 5170
imp 5171 772
imp 5172 89
imp 5173 89
imp 232 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
+ 400 748
= 169 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 527
all 5188
all 5189
+ 395 420
s 5191
* 5192 5
s 5193
= 1405 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 1403
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 5207 89
imp 5190 5208
imp 5209 89
imp 5210 89
imp 232 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5182 5219
all 5220
imp 1436 5221
all 5222
imp 236 416
all 5224
all 5225
imp 5226 343
imp 5227 89
imp 5228 89
imp 232 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
+ 309 0
= 169 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 416
all 5243
all 5244
* 127 112
s 5246
+ 5247 1
+ 252 0
s 5249
* 5250 5
s 5251
= 5248 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 5246
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
imp 5265 89
imp 5245 5266
imp 5267 89
imp 5268 89
imp 232 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5237 5277
all 5278
ind 1436
+ 400 0
= 169 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 527
all 5286
all 5287
+ 395 0
s 5289
* 5290 5
s 5291
= 330 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 112
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
imp 5305 89
imp 5288 5306
imp 5307 89
imp 5308 89
imp 232 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 1 69
= 70 17
imp 4318 721
spec 723 112 1788
spec 5320 1 5321
mp 5237 5322 1788
subst 3475 1 51 5323 3520
spec 53 5 1788
subst 5319 51 1 5324 5325
refl 59
law 5327
subst 5318 59 5 5326 5328
imp 1069 527
all 5330
all 5331
= 1557 4340
imp 5333 89
all 5334
imp 5335 89
+ 4345 252
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
imp 5332 5345
imp 5346 89
imp 5347 89
imp 232 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
+ 17 0
+ 112 0
= 1 5358
add0 17
law 5360
refl 5357
law 5362
subst 5359 5357 17 5361 5363
subst 5356 17 5357 5364 1788
subst 5317 5 59 5329 5365
intro 5366
gen 5367
mp 5279 5280 5368
= 5 3822
imp 5370 89
imp 2502 5371
imp 5372 89
imp 5373 89
all 5374
= 169 3009
imp 5376 89
all 5377
imp 5378 89
imp 5379 1525
all 5380
all 5381
s 531
* 5383 5
s 5384
= 330 5385
imp 5386 89
all 5387
imp 5388 89
* 1 5385
+ 5390 112
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5389 5396
imp 5397 89
imp 5398 89
imp 5382 5399
imp 5400 89
imp 5401 89
imp 232 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
* 1 395
= 5 5411
imp 5412 89
imp 2090 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5410 5418
imp 752 2076
all 5420
all 5421
imp 5422 772
imp 5423 89
imp 5424 89
imp 232 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
* 1 309
= 5 5434
imp 5435 89
imp 2676 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5433 5441
all 5442
spec 808 127 1788
spec 5443 5 5444
spec 5419 1 5445
mp 5182 5446 1788
+ 511 3009
= 169 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 1525
all 5453
all 5454
* 395 127
s 5456
+ 5457 1
+ 309 531
s 5459
* 5460 5
s 5461
= 5458 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 5456
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 89
imp 5455 5476
imp 5477 89
imp 5478 89
imp 232 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
+ 1509 3120
= 169 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 2076
all 5493
all 5494
s 5183
* 5496 5
s 5497
= 330 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 112
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 89
imp 5495 5512
imp 5513 89
imp 5514 89
imp 232 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
* 882 252
* 4814 395
= 5525 1
* 112 3822
* 127 691
= 5528 4739
= 1 17
refl 5
law 5531
subst 5530 5 3822 1788 5532
refl 5527
law 5534
subst 5529 3822 5 5533 5535
* 1 1219
= 1 5528
= 5528 1
* 798 252
* 452 1
* 5 4739
= 5541 5542
spec 86 1 1788
spec 85 112 5544
spec 5543 252 5545
= 5525 5411
* 1 127
= 4739 5548
spec 66 112 1788
spec 5549 1 5550
refl 5524
law 5552
subst 5547 882 798 5551 5553
= 1 5525
* 4814 1
* 127 59
= 5556 5557
* 252 5
* 5559 1
* 252 59
= 5560 5561
all 5562
spec 86 112 1788
spec 5563 1 5564
spec 5558 252 5565
subst 5555 5524 5527 5566 5553
subst 5539 5524 5540 5554 5567
subst 5539 5540 5537 5546 5568
subst 5538 5527 5537 5569 5535
subst 5526 5540 5537 5546 5554
subst 5526 5537 5527 5570 5571
subst 5526 5527 148 5536 5572
imp 1069 2076
all 5574
all 5575
* 4787 511
s 5577
+ 5578 1
= 5579 4340
imp 5580 89
all 5581
imp 5582 89
+ 4345 5577
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 89
imp 5576 5592
imp 5593 89
imp 5594 89
imp 232 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
s 133
+ 127 168
+ 252 112
s 5606
= 5607 1
+ 17 127
+ 51 5609
+ 252 329
= 1 5611
= 5611 1
+ 51 17
+ 127 5614
+ 51 112
+ 252 5616
= 5617 1
+ 51 133
+ 51 5606
= 5620 304
+ 1 252
= 1501 5622
spec 15 127 1788
spec 5623 17 5624
refl 5619
law 5626
subst 5621 133 5609 5625 5627
+ 252 304
+ 51 1501
= 5629 5630
+ 395 8
+ 5 2048
= 5632 5633
all 5634
spec 34 127 1788
spec 5635 51 5636
spec 5631 17 5637
subst 5618 5619 5610 5628 5638
= 5611 1501
= 329 1
+ 17 51
+ 1 112
= 113 5643
spec 15 17 1788
spec 5644 51 5645
+ 112 51
= 1 5647
= 5647 1
s 5357
s 5358
= 5651 193
refl 5650
law 5653
subst 5652 5357 17 5361 5654
addS 17 0
law 5656
subst 5649 5650 168 5655 5657
refl 5642
law 5659
subst 5648 5642 168 5658 5660
subst 5641 5642 5614 5646 5661
refl 5605
law 5663
subst 5640 168 5614 5662 5664
subst 5613 5615 5610 5639 5665
subst 5612 5605 5610 5666 5664
+ 5609 51
+ 112 252
+ 5669 51
= 5670 1
+ 51 127
+ 17 5672
+ 112 304
+ 51 113
= 5674 5675
+ 127 8
+ 5 128
= 5677 5678
all 5679
spec 34 17 1788
spec 5680 51 5681
spec 5676 127 5682
+ 127 51
+ 17 5684
+ 252 51
+ 112 5686
= 5687 113
spec 5623 51 5624
refl 5685
law 5690
subst 5688 5684 5672 5689 5691
+ 5669 1
+ 112 1501
= 5693 5694
+ 127 5
+ 5696 1
= 5697 5677
all 5698
spec 23 17 1788
spec 5699 127 5700
spec 5695 51 5701
subst 5671 5685 5673 5692 5702
subst 5671 5673 5610 5683 5703
s 5609
= 1 5670
+ 5609 0
s 5707
+ 5669 0
s 5709
= 5710 193
add0 5609
law 5712
refl 5708
law 5714
subst 5711 5707 5609 5713 5715
addS 5609 0
law 5717
subst 5671 5708 5705 5716 5718
refl 5668
law 5720
subst 5706 5668 5705 5719 5721
= 5607 193
refl 5604
law 5724
subst 5723 133 5609 5625 5725
subst 5608 5705 5668 5722 5726
subst 5608 5668 5610 5704 5727
subst 5608 5610 5605 5667 5728
+ 511 309
= 169 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 1525
all 5735
all 5736
+ 309 252
s 5738
* 5739 5
s 5740
= 4762 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 4760
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5737 5755
imp 5756 89
imp 5757 89
imp 232 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
+ 1509 400
= 169 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 2076
all 5772
all 5773
s 1395
* 5775 5
s 5776
= 330 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 112
= 17 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
imp 5790 89
imp 5774 5791
imp 5792 89
imp 5793 89
imp 232 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
s 5767
= 169 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 2076
all 5808
all 5809
s 5775
* 5811 5
s 5812
= 4084 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 4082
= 17 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
imp 5826 89
imp 5810 5827
imp 5828 89
imp 5829 89
imp 232 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5802 5838
spec 4141 133 4142
spec 5839 882 5840
= 4915 5777
imp 5842 89
all 5843
imp 5844 89
+ 5782 4913
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 89
imp 5774 5854
imp 5855 89
imp 5856 89
imp 232 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 2090 5865
spec 5866 1 1788
mp 2502 5867 1788
mp 5766 5841 5868
subst 5603 5604 5605 5729 5869
subst 5523 5524 148 5573 5870
intro 5871
mp 5370 1788 1788
intro 5873
intro 5874
mp 5372 1788 5875
intro 5876
dne 5877
mp 5370 5872 5878
intro 5879
mp 2502 1788 1788
intro 5881
intro 5882
mp 5372 1788 5883
intro 5884
dne 5885
mp 2502 5880 5886
intro 5887
mp 5373 5888 1788
mp 5487 1788 5889
intro 5890
gen 5891
mp 5375 5447 5892
intro 5893
dne 5894
intro 5895
gen 5896
intro 5897
gen 5898
mp 5223 5369 5899
intro 5900
gen 5901
gen 5902
gen 5903
mp 1441 5168 5904
intro 5905
imp 5379 416
all 5907
all 5908
= 563 5385
imp 5910 89
all 5911
imp 5912 89
+ 5390 127
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 89
imp 5909 5922
imp 5923 89
imp 5924 89
imp 232 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5909 5399
imp 5934 89
imp 5935 89
imp 232 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 104
imp 5933 5945
all 5946
all 5947
imp 1378 5948
all 5949
= 563 219
imp 5951 89
all 5952
imp 5953 89
+ 224 127
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 89
imp 328 5963
imp 5964 89
imp 5965 89
imp 232 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 354 104
imp 5974 5975
all 5976
all 5977
ind 1378
imp 5237 721
spec 723 17 1788
spec 5980 1 5981
mp 354 5982 1788
subst 3475 1 51 5983 3520
spec 5980 5 5981
mp 5974 5985 1788
subst 2923 51 1 5984 5986
intro 5987
intro 5988
gen 5989
gen 5990
mp 5978 5979 5991
imp 1448 1541
imp 5993 89
imp 5994 89
imp 232 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
= 17 5548
imp 6004 89
imp 6003 6005
imp 6006 89
imp 6007 89
all 6008
imp 3841 527
all 6010
all 6011
= 330 3850
imp 6013 89
all 6014
imp 6015 89
+ 3855 112
= 17 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6016 6022
imp 6023 89
imp 6024 89
imp 6012 6025
imp 6026 89
imp 6027 89
imp 232 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 4589 3025
imp 6037 89
imp 6038 89
imp 232 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 5371
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6036 6052
imp 752 1525
all 6054
all 6055
imp 6056 772
imp 6057 89
imp 6058 89
imp 232 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 2547 5413
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6067 6072
all 6073
spec 808 112 1788
spec 6074 17 6075
spec 6053 5 6076
mp 5933 6077 1788
= 17 3822
imp 6079 89
imp 6047 6080
imp 6081 89
imp 6082 89
all 6083
= 563 3850
imp 6085 89
all 6086
imp 6087 89
+ 3855 127
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 6012 6097
imp 6098 89
imp 6099 89
imp 232 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 3884 1525
all 6109
all 6110
= 330 3893
imp 6112 89
all 6113
imp 6114 89
+ 3898 112
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 6111 6124
imp 6125 89
imp 6126 89
imp 232 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 4623 3374
imp 6136 89
imp 6137 89
imp 232 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 5413
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6135 6151
spec 5443 112 5444
spec 6152 5 6153
mp 6108 6154 1788
= 112 17
= 127 1
* 17 395
= 6158 1
= 1 112
mp 6079 1788 1788
intro 6161
intro 6162
mp 6081 1788 6163
intro 6164
dne 6165
refl 17
law 6167
subst 6160 17 3822 6166 6168
= 6158 5411
imp 4589 4484
imp 6171 89
imp 6172 89
imp 232 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
= 1557 3360
imp 6182 89
all 6183
imp 6184 89
+ 3365 252
= 17 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6185 6191
imp 6192 89
imp 6193 89
imp 4623 6194
imp 6195 89
imp 6196 89
imp 232 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6146 2923
imp 6205 6206
imp 5022 104
imp 4676 6208
all 6209
spec 6210 5 1788
spec 6207 1 6211
= 112 253
imp 6213 89
imp 6181 6214
mp 6181 1788 1788
intro 6216
intro 6217
mp 6215 1788 6218
intro 6219
dne 6220
mp 6181 6212 6221
mp 6047 1788 1788
intro 6223
intro 6224
mp 6081 1788 6225
intro 6226
dne 6227
mp 6047 6222 6228
refl 253
law 6230
subst 6170 5 1 6229 6231
subst 6159 3822 17 6169 6232
mp 6213 1788 1788
intro 6234
intro 6235
mp 6215 1788 6236
intro 6237
dne 6238
subst 6157 253 17 6233 6239
mp 6156 1788 6240
intro 6241
gen 6242
mp 6084 6155 6243
intro 6244
dne 6245
mp 37 1788 6246
intro 6247
gen 6248
mp 6009 6078 6249
intro 6250
dne 6251
intro 6252
intro 6253
gen 6254
gen 6255
intro 6256
gen 6257
mp 5950 5992 6258
gen 6259
mp 1380 5906 6260
intro 6261
imp 783 89
all 6263
imp 6264 89
imp 1348 6265
all 6266
imp 720 89
all 6268
imp 6269 89
ind 1348
spec 6268 51 1788
mp 287 6272 4229
intro 6273
mp 6270 6271 6274
imp 5944 89
all 6276
imp 6277 89
spec 6276 2795 1788
* 112 395
s 6280
+ 6281 1
= 6282 5385
imp 6283 89
all 6284
imp 6285 89
+ 5390 6280
= 17 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
imp 6294 89
imp 5909 6295
imp 6296 89
imp 6297 89
imp 232 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 797 6306
* 112 309
s 6308
+ 6309 1
= 6310 758
imp 6311 89
all 6312
imp 6313 89
+ 763 6308
= 17 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6314 6320
imp 6321 89
imp 6322 89
imp 5171 6323
imp 6324 89
imp 6325 89
imp 232 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 1394 6334
all 6335
spec 1248 17 1788
spec 6336 5 6337
spec 6307 1 6338
mp 831 6339 1788
mp 1245 6279 6340
intro 6341
mp 6278 1788 6342
intro 6343
gen 6344
mp 1347 1788 6345
intro 6346
dne 6347
intro 6348
gen 6349
mp 6267 6275 6350
gen 6351
mp 1350 6262 6352
intro 6353
+ 148 1
= 6355 17
imp 6356 89
all 6357
imp 6358 89
= 113 148
imp 6360 89
all 6361
imp 6362 89
= 128 146
imp 6364 89
all 6365
imp 6366 89
= 147 5
imp 6368 89
all 6369
imp 6370 89
imp 6371 1117
imp 6367 6372
= 1501 17
imp 6374 89
all 6375
imp 6376 89
imp 108 3462
imp 6377 6378
all 6379
spec 125 17 1788
spec 6380 70 6381
spec 6373 5 6382
= 128 4814
imp 6384 89
all 6385
imp 6386 89
imp 308 6387
spec 903 17 1788
spec 6388 1 6389
spec 2234 1 2235
mp 97 6391 4420
subst 191 0 1 1788 2314
mp 191 1788 6393
intro 6394
mp 2232 6392 6395
mp 308 6390 6396
mp 6363 6383 6397
= 148 1
imp 6399 6371
spec 110 70 1788
spec 6400 5 6401
mp 1338 6402 1788
mp 6359 6398 6403
intro 6404
* 17 0
mul0 17
law 6407
= 148 882
refl 70
law 6410
subst 6409 1 0 1788 6411
subst 6399 6406 0 6408 6412
= 1 148
subst 6414 70 5 1788 6411
subst 2923 70 0 6413 6415
mp 393 1788 6416
intro 6417
mp 192 6405 6418
mp 117 1788 6419
intro 6420
gen 6421
mp 1340 1788 6422
intro 6423
dne 6424
intro 6425
intro 6426
gen 6427
gen 6428
mp 1345 6354 6429
intro 6430
imp 296 89
spec 198 1 1788
mp 192 6433 1788
imp 1748 89
all 6435
imp 6436 89
imp 2453 89
all 6438
imp 6439 89
subst 5530 5 193 1788 5532
= 1265 691
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 1263 6446
imp 6447 89
imp 6448 89
imp 2130 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 1259 6454
imp 1500 6455
imp 6456 89
imp 1255 6457
imp 6458 89
imp 6459 89
imp 2432 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
spec 1291 17 1788
mp 2421 2429 1788
mp 383 6466 6467
spec 6465 1 6468
subst 6440 193 5 6441 6469
mp 6437 1788 6470
intro 6471
gen 6472
mp 196 6434 6473
intro 6474
dne 6475
mp 1335 1788 6476
intro 6477
spec 1333 0 1788
imp 391 297
imp 5237 863
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 308 6485
imp 383 6486
imp 6487 89
imp 299 6488
imp 6489 89
imp 6490 89
imp 6480 6491
imp 6492 89
spec 1328 5 1788
subst 6493 0 1 4717 6494
mp 376 6479 6495
intro 6496
mp 1335 1788 6497
intro 6498
mp 192 6478 6499
intro 6500
dne 6501
mp 1335 1788 6502
intro 6503
imp 391 6493
spec 1331 5 1788
spec 6505 1 6506
mp 296 6507 1788
mp 376 6479 6508
intro 6509
mp 1335 1788 6510
intro 6511
mp 6432 6504 6512
intro 6513
dne 6514
gen 6515
gen 6516
mp 1337 6431 6517
intro 6518
intro 2314
mp 298 1788 6520
mp 299 1788 6520
= 217 51
imp 6523 89
all 6524
imp 6525 89
spec 181 51 1788
imp 121 1253
imp 383 6528
imp 108 1253
imp 303 6530
all 6531
spec 125 216 1788
spec 6532 5 6533
spec 6529 51 6534
mp 303 6535 1788
mp 296 6536 1788
mp 6526 6527 6537
intro 6538
dne 6539
intro 6540
intro 6541
mp 370 6522 6542
intro 6543
mp 373 6521 6544
intro 6545
intro 6546
gen 6547
gen 6548
mp 1332 6519 6549
intro 6550
mp 1297 1788 6520
mp 1298 1788 6520
spec 181 0 1788
= 2 0
imp 6555 89
all 6556
imp 6557 89
imp 97 308
imp 1302 6559
spec 2712 0 2713
spec 6560 0 6561
mp 1302 6562 1788
spec 92 0 1788
mp 6558 6563 6564
mp 1302 6554 6565
intro 6566
dne 6567
intro 6568
intro 6569
mp 1322 6553 6570
intro 6571
mp 1325 6552 6572
intro 6573
gen 6574
mp 1329 6551 6575
intro 6576
s 6
= 6578 0
imp 6579 191
= 304 256
imp 6581 89
all 6582
imp 6583 89
= 8 1264
imp 6585 89
all 6586
imp 6587 89
s 1264
+ 6589 1
= 6590 452
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
imp 6597 89
imp 447 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6584 6603
imp 383 6604
imp 6605 89
imp 6580 6606
imp 6607 89
imp 6608 89
imp 392 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 1289 6614
all 6615
imp 1921 191
= 217 355
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 1296 6622
imp 6623 89
imp 6624 89
imp 831 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 1981 6630
imp 303 6631
imp 6632 89
imp 6617 6633
imp 6634 89
imp 6635 89
imp 1601 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
ind 1289
imp 1921 297
= 217 1307
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 1296 6648
imp 6649 89
imp 6650 89
imp 720 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 1981 6656
imp 1253 6657
imp 6658 89
imp 6643 6659
imp 6660 89
imp 6661 89
imp 1297 6662
imp 6663 89
spec 6639 0 1788
spec 378 1 1788
spec 377 51 6666
mp 1253 6667 1788
mp 6664 6665 6668
intro 6669
mp 6641 6642 6670
= 256 0
imp 6672 191
= 304 1264
imp 6674 89
all 6675
imp 6676 89
= 8 756
imp 6678 89
all 6679
imp 6680 89
s 756
+ 6682 1
= 6683 253
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
imp 6690 89
imp 1394 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6677 6696
imp 495 6697
imp 6698 89
imp 6673 6699
imp 6700 89
imp 6701 89
imp 1734 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
= 304 329
imp 6708 89
all 6709
imp 6710 89
= 168 0
imp 6712 191
= 8 420
imp 6714 89
all 6715
imp 6716 89
+ 756 1
= 6718 253
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 89
imp 1394 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6711 6731
imp 495 6732
imp 6733 89
imp 6713 6734
imp 6735 89
imp 6736 89
imp 1734 6737
imp 6738 89
imp 6739 6731
imp 6711 6740
imp 495 6741
imp 2453 2445
imp 387 6743
imp 1500 6744
all 6745
spec 478 17 1788
spec 6746 6 6747
spec 6742 1 6748
mp 383 6749 1788
spec 483 5 1788
mp 1259 6750 6751
mp 1286 6752 1788
= 1264 0
imp 6754 191
= 304 756
imp 6756 89
all 6757
imp 6758 89
= 8 5383
imp 6760 89
all 6761
imp 6762 89
s 5383
+ 6764 1
= 6765 691
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
imp 6772 89
imp 2130 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6759 6778
imp 1500 6779
imp 6780 89
imp 6755 6781
imp 6782 89
imp 6783 89
imp 2432 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 503 1254
imp 6672 1254
imp 5379 527
all 6792
all 6793
imp 6794 5399
imp 6795 89
imp 6796 89
imp 232 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 6691
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6677 6810
imp 495 6811
imp 6812 89
imp 6791 6813
imp 6814 89
imp 6815 89
imp 6790 6816
imp 6817 89
spec 6787 6 1788
imp 1505 6712
imp 191 6712
imp 3844 6025
imp 6822 89
imp 6823 89
imp 232 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 3503
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 308 6837
imp 1500 6838
imp 6839 89
imp 6821 6840
imp 6841 89
imp 6842 89
imp 6820 6843
imp 6844 89
+ 452 1
= 6846 1264
imp 6847 89
all 6848
imp 6849 89
* 17 252
+ 6851 1
= 6852 5
imp 6853 89
all 6854
imp 6855 89
= 8 6851
imp 6857 89
all 6858
imp 6859 89
= 452 1
imp 6860 6861
imp 6856 6862
spec 214 798 1788
spec 6863 256 6864
= 6683 5
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6870 6681
spec 490 256 1788
spec 6871 798 6872
mp 6595 6873 1788
mp 6850 6865 6874
mp 1269 6875 1788
imp 752 416
all 6877
all 6878
= 6282 758
imp 6880 89
all 6881
imp 6882 89
+ 763 6280
= 17 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
imp 6891 89
imp 6879 6892
imp 6893 89
imp 6894 89
imp 232 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6805 6845
imp 1500 6904
= 169 310
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 204 6910
imp 6911 89
imp 6912 89
imp 2547 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 308 6918
imp 2059 6919
imp 6920 89
imp 855 6921
imp 6922 89
imp 6923 89
imp 2533 6924
imp 6925 89
imp 2130 6926
imp 2059 6927
all 6928
spec 880 112 1788
spec 6929 6 6930
spec 6905 798 6931
mp 495 6932 1788
= 6310 5385
imp 6934 89
all 6935
imp 6936 89
+ 5390 6308
= 17 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6937 6943
imp 6944 89
imp 6945 89
imp 6794 6946
imp 6947 89
imp 6948 89
imp 232 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 558 6957
= 3847 758
imp 6959 89
all 6960
imp 6961 89
+ 763 3845
= 17 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6970 89
imp 6056 6971
imp 6972 89
imp 6973 89
imp 232 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 2130 6982
all 6983
spec 1248 112 1788
spec 6984 5 6985
spec 6958 1 6986
mp 447 6987 1788
mp 6903 6933 6988
subst 6845 798 256 6876 6989
mp 6818 6819 6990
intro 6991
mp 6789 1788 6992
intro 6993
imp 6672 393
imp 558 6691
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6677 7000
imp 495 7001
imp 7002 89
imp 6995 7003
imp 7004 89
imp 7005 89
imp 504 7006
imp 7007 89
spec 6787 5 1788
imp 6754 505
imp 1552 6773
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 6759 7015
imp 1500 7016
imp 7017 89
imp 7010 7018
imp 7019 89
imp 7020 89
imp 1506 7021
imp 7022 89
imp 6687 7023
imp 6681 7024
imp 558 7025
imp 6759 7026
imp 1500 7027
= 304 5383
imp 7029 89
all 7030
imp 7031 89
= 756 0
imp 7033 393
= 8 3848
imp 7035 89
all 7036
imp 7037 89
s 3848
+ 7039 1
= 7040 310
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7047 89
imp 2547 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7032 7053
imp 2059 7054
imp 7055 89
imp 7034 7056
imp 7057 89
imp 7058 89
imp 2533 7059
imp 7060 89
imp 6769 7061
imp 6763 7062
imp 2130 7063
imp 7032 7064
imp 2059 7065
all 7066
spec 2704 256 2705
spec 7067 5 7068
spec 7028 1 7069
mp 495 7070 1788
spec 483 168 1788
mp 6677 7071 7072
mp 447 7073 1788
= 330 1264
imp 7075 89
all 7076
imp 7077 89
= 25 420
imp 7079 89
all 7080
imp 7081 89
imp 1669 108
imp 7082 7083
spec 125 1 1788
spec 124 168 7085
spec 7084 256 7086
mp 1263 7087 1788
spec 102 168 1788
mp 7078 7088 7089
mp 6588 7074 7090
mp 6594 7091 1788
mp 7008 7009 7092
intro 7093
mp 6789 1788 7094
intro 7095
mp 6595 6994 7096
intro 7097
dne 7098
intro 7099
mp 1269 1788 1788
intro 7101
intro 7102
mp 1271 1788 7103
intro 7104
dne 7105
mp 1269 7100 7106
intro 7107
mp 1263 1788 1788
intro 7109
intro 7110
mp 1271 1788 7111
intro 7112
dne 7113
mp 1263 7108 7114
intro 7115
mp 1272 1788 1788
intro 7117
intro 7118
mp 1274 1788 7119
intro 7120
dne 7121
mp 1272 7116 7122
intro 7123
mp 447 1788 1788
intro 7125
intro 7126
mp 1274 1788 7127
intro 7128
dne 7129
mp 447 7124 7130
intro 7131
mp 1275 7132 1788
mp 6789 1788 7133
intro 7134
gen 7135
mp 1277 6753 7136
intro 7137
dne 7138
mp 6707 1788 7139
intro 7140
gen 7141
mp 1288 1788 7142
intro 7143
dne 7144
intro 7145
gen 7146
mp 6616 6671 7147
intro 7148
gen 7149
mp 1292 6577 7150
intro 7151
* 127 395
s 7153
+ 7154 1
= 7155 5385
imp 7156 89
all 7157
imp 7158 89
+ 5390 7153
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 5909 7168
imp 7169 89
imp 7170 89
imp 232 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
* 252 309
s 7180
+ 7181 1
= 7182 3850
imp 7183 89
all 7184
imp 7185 89
+ 3855 7180
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 6012 7195
imp 7196 89
imp 7197 89
imp 232 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
= 7 958
imp 7207 89
all 7208
imp 7209 89
* 1 958
+ 7211 5
= 395 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
imp 7219 251
imp 3841 7220
all 7221
all 7222
imp 7223 89
imp 7194 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 1084 251
imp 3884 7232
all 7233
all 7234
imp 7235 89
imp 6123 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
= 511 1154
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 1152 7249
imp 7250 89
imp 7251 251
imp 399 7252
all 7253
all 7254
imp 7255 89
imp 435 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
all 7264
all 7265
spec 1177 5 1788
spec 7266 1 7267
spec 1175 329 7268
spec 7244 2776 7269
* 395 400
s 7271
+ 7272 1
= 7273 3893
imp 7274 89
all 7275
imp 7276 89
+ 3898 7271
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 6111 7286
imp 7287 89
imp 7288 89
imp 232 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 3935 2076
all 7298
all 7299
* 309 511
s 7301
+ 7302 1
= 7303 3941
imp 7304 89
all 7305
imp 7306 89
+ 3946 7301
= 17 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 89
imp 7300 7316
imp 7317 89
imp 7318 89
imp 232 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
= 112 225
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 223 7332
imp 7333 89
= 252 244
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 242 7339
imp 7340 89
= 252 1517
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 1516 7346
imp 7347 89
imp 7341 7348
imp 3884 7349
all 7350
all 7351
= 112 7278
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7277 7357
imp 7358 89
imp 7359 89
imp 7352 7360
imp 7361 89
imp 7362 89
imp 7334 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
spec 7325 5 1788
spec 7366 1 1788
* 51 112
s 7371
= 217 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 51
= 127 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
= 304 748
imp 7386 89
all 7387
imp 7388 89
= 304 3009
imp 7390 89
all 7391
imp 7392 89
* 51 127
s 7394
= 7 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 5
= 252 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
* 51 17
s 7409
= 7 7410
imp 7411 89
all 7412
imp 7413 89
* 1 7410
+ 7415 5
= 112 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7414 7421
imp 7422 89
imp 7408 7423
imp 7393 7424
spec 7222 0 1788
spec 7425 51 7426
spec 483 252 1788
mp 7389 7427 7428
mp 7385 7429 1788
mp 232 1788 7430
= 5 309
imp 7432 89
* 256 252
s 7434
= 514 7435
imp 7436 89
all 7437
imp 7438 89
* 1 7435
+ 7440 512
= 395 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7439 7446
imp 7447 89
+ 256 1
= 7449 3120
imp 7450 89
all 7451
imp 7452 89
= 1265 3880
imp 7454 89
all 7455
imp 7456 89
* 1264 395
s 7458
= 7 7459
imp 7460 89
all 7461
imp 7462 89
* 1 7459
+ 7464 5
= 309 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7463 7470
imp 7471 89
* 1264 127
s 7473
= 7 7474
imp 7475 89
all 7476
imp 7477 89
* 1 7474
+ 7479 5
= 252 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7478 7485
imp 7486 89
imp 7472 7487
imp 7457 7488
* 1 400
imp 1161 7219
imp 3935 7491
all 7492
spec 7493 6 1788
spec 7489 7490 7494
= 1265 6
imp 7496 89
all 7497
imp 7498 89
imp 2390 7499
spec 175 6 1788
spec 7500 309 7501
mp 1445 7502 1788
mp 7453 7495 7503
= 330 511
imp 7505 89
all 7506
imp 7507 89
* 329 395
s 7509
= 7 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 5
= 309 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
= 1512 7459
imp 7524 89
all 7525
imp 7526 89
+ 7464 1510
= 309 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
imp 7523 7535
imp 7508 7536
* 256 309
s 7538
= 2063 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 2061
= 400 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
imp 1161 7552
imp 3355 7553
all 7554
spec 7555 5 1788
spec 7537 1 7556
mp 1445 7557 1788
all 7493
imp 3984 1194
all 7560
all 7561
= 330 3880
imp 7563 89
all 7564
imp 7565 89
imp 683 7523
imp 7566 7567
imp 7562 7568
s 2147
= 169 7570
imp 7571 89
all 7572
imp 7573 89
* 168 511
s 7575
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 5
= 1509 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7589 1161
imp 7574 7590
all 7591
all 7592
imp 7219 1161
imp 3935 7594
imp 7593 7595
all 7596
* 168 1509
s 7598
= 7 7599
imp 7600 89
all 7601
imp 7602 89
* 1 7599
+ 7604 5
= 2060 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7603 7610
imp 7611 89
imp 7612 1193
imp 1069 7613
all 7614
all 7615
imp 1084 1193
imp 1201 7617
imp 7616 7618
all 7619
all 7620
* 168 2060
s 7622
= 7 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 5
= 2147 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
= 1509 1077
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 1075 7641
imp 7642 89
imp 7636 7643
imp 1069 7644
all 7645
all 7646
= 400 1125
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 1123 7652
imp 7653 89
imp 7654 7589
imp 1201 7655
imp 7647 7656
all 7657
all 7658
all 7659
* 168 2147
s 7661
= 7 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 5
= 3085 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
imp 7675 1084
imp 1069 7676
all 7677
all 7678
imp 1208 7612
imp 1201 7680
imp 7679 7681
all 7682
all 7683
all 7684
all 7685
= 3178 1186
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 1184 7691
imp 7692 89
imp 7693 1084
imp 1069 7694
all 7695
all 7696
= 2147 1077
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 1075 7702
imp 7703 89
imp 1208 7704
imp 1201 7705
imp 7697 7706
all 7707
all 7708
all 7709
all 7710
all 7711
spec 1217 252 1788
spec 7712 127 7713
spec 7686 112 7714
spec 7660 17 7715
spec 7621 3009 7716
spec 7597 5 7717
spec 7569 1 7718
mp 7559 7719 1788
mp 3841 7720 1788
mp 251 7721 1788
mp 7219 7558 7722
mp 7448 7504 7723
intro 7724
= 25 400
imp 7726 89
all 7727
imp 7728 89
imp 2923 89
imp 7730 2390
imp 121 7731
spec 210 5 1788
spec 7732 309 7733
= 330 6
imp 7735 89
all 7736
imp 7737 89
imp 7738 121
spec 896 5 1788
spec 7739 309 7740
mp 3841 7741 1788
mp 7729 7734 7742
mp 7433 7743 1788
mp 1445 7725 7744
mp 526 1788 7745
intro 7746
* 17 1509
s 7748
+ 7749 1
* 6578 127
s 7751
= 7750 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 7748
= 252 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
subst 5530 5 309 1788 5532
* 3988 127
s 7767
= 1512 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 1510
= 252 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
* 3120 112
s 7782
= 7 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 5
= 127 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
= 3041 7783
imp 7797 89
all 7798
imp 7799 89
+ 7788 309
= 127 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
* 3880 127
s 7809
= 3121 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 400
= 252 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 7 7810
imp 7824 89
all 7825
imp 7826 89
+ 7815 5
= 252 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7827 7833
imp 7834 89
= 309 1
imp 7835 7836
imp 7823 7837
* 3931 252
s 7839
= 169 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 17
= 395 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 7 7840
imp 7854 89
all 7855
imp 7856 89
+ 7845 5
= 395 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7865 104
imp 7853 7866
all 7867
= 169 7510
imp 7869 89
all 7870
imp 7871 89
+ 7515 17
= 309 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7872 7878
imp 7879 89
imp 7523 104
imp 7880 7881
all 7882
all 7883
= 400 664
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 662 7889
imp 7890 89
= 400 676
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 675 7896
imp 7897 89
imp 7898 104
imp 7891 7899
all 7900
all 7901
all 7902
spec 689 112 1788
spec 7903 17 7904
spec 7884 309 7905
spec 7868 395 7906
spec 7838 1 7907
* 3120 252
s 7909
= 3041 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 309
= 395 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
= 3121 3120
imp 7924 89
all 7925
imp 7926 89
+ 3880 1
= 7928 3880
imp 7929 89
all 7930
imp 7931 89
* 3880 395
s 7933
= 7 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 5
= 309 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
imp 7947 7835
imp 7932 7948
spec 7493 309 1788
spec 7949 395 7950
spec 92 3009 1788
mp 7927 7951 7952
mp 7923 7953 1788
mp 7808 7908 7954
= 169 1002
imp 7956 89
all 7957
imp 7958 89
* 1 1002
+ 7960 17
= 252 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
subst 7968 5 309 1788 1788
mp 7796 7955 7969
subst 7781 395 1 7970 1788
subst 7765 309 5 7766 7971
mp 526 1788 7972
intro 7973
mp 7433 7747 7974
intro 7975
dne 7976
intro 7977
intro 7978
gen 7979
gen 7980
mp 6012 1788 7981
mp 7194 7982 1788
intro 7983
mp 7197 7431 7984
intro 7985
mp 7200 7370 7986
intro 7987
mp 7368 7369 7988
intro 7989
intro 7990
mp 7223 1788 1788
intro 7992
intro 7993
mp 7225 1788 7994
intro 7995
dne 7996
mp 7223 7991 7997
intro 7998
mp 7194 1788 1788
intro 8000
intro 8001
mp 7225 1788 8002
intro 8003
dne 8004
mp 7194 7999 8005
intro 8006
mp 7226 8007 1788
mp 7327 1788 8008
intro 8009
gen 8010
mp 7228 1788 8011
intro 8012
dne 8013
mp 7297 1788 8014
intro 8015
gen 8016
mp 7231 7270 8017
intro 8018
dne 8019
intro 8020
mp 435 1788 1788
intro 8022
intro 8023
mp 821 1788 8024
intro 8025
dne 8026
mp 435 8021 8027
intro 8028
mp 820 1788 1788
intro 8030
intro 8031
mp 821 1788 8032
intro 8033
dne 8034
mp 820 8029 8035
intro 8036
mp 822 1788 1788
intro 8038
intro 8039
mp 824 1788 8040
intro 8041
dne 8042
mp 822 8037 8043
intro 8044
mp 232 1788 1788
intro 8046
intro 8047
mp 824 1788 8048
intro 8049
dne 8050
mp 232 8045 8051
intro 8052
mp 825 8053 1788
mp 7206 1788 8054
intro 8055
gen 8056
mp 827 1788 8057
intro 8058
dne 8059
mp 7179 1788 8060
intro 8061
gen 8062
mp 830 1788 8063
intro 8064
dne 8065
intro 8066
gen 8067
gen 8068
gen 8069
mp 1249 7152 8070
intro 8071
* 329 309
s 8073
= 7 8074
imp 8075 89
all 8076
imp 8077 89
* 1 8074
+ 8079 5
= 400 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8078 8085
imp 8086 89
imp 8087 89
all 8088
imp 1193 89
all 8090
imp 8091 89
= 1509 244
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 242 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
all 8102
spec 746 395 1788
spec 8103 252 8104
spec 8092 5 8105
= 169 8074
imp 8107 89
all 8108
imp 8109 89
+ 8079 17
= 400 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
* 420 400
s 8119
= 7 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 5
= 511 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
= 169 961
imp 8134 89
all 8135
imp 8136 89
* 1 961
+ 8138 17
= 395 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8137 8144
imp 8145 89
= 7 961
imp 8147 89
all 8148
imp 8149 89
+ 8138 5
= 395 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
* 420 395
s 8159
= 169 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 17
= 309 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
= 7 8160
imp 8174 89
all 8175
imp 8176 89
+ 8165 5
= 309 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
imp 8185 104
imp 8173 8186
* 531 309
s 8188
= 169 8189
imp 8190 89
all 8191
imp 8192 89
* 1 8189
+ 8194 17
= 400 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8193 8200
imp 8201 89
= 7 8189
imp 8203 89
all 8204
imp 8205 89
+ 8194 5
= 400 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 8214 104
imp 8202 8215
all 8216
* 329 400
s 8218
= 169 8219
imp 8220 89
all 8221
imp 8222 89
* 1 8219
+ 8224 17
= 511 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8223 8230
imp 8231 89
= 7 8219
imp 8233 89
all 8234
imp 8235 89
+ 8224 5
= 511 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8244 104
imp 8232 8245
all 8246
all 8247
= 1509 664
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 662 8253
imp 8254 89
= 1509 676
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 675 8260
imp 8261 89
imp 8262 104
imp 8255 8263
all 8264
all 8265
all 8266
spec 689 252 1788
spec 8267 127 8268
spec 8248 17 8269
spec 8217 1 8270
spec 8187 5 8271
= 563 252
imp 8273 89
all 8274
imp 8275 89
imp 8133 8185
imp 8276 8277
imp 399 7590
all 8279
spec 8280 17 1788
spec 8278 1 8281
mp 2989 8282 1788
mp 8087 8283 1788
mp 8158 8272 8284
mp 8146 8285 1788
subst 8133 1 5 8286 1788
mp 8118 1788 8287
intro 8288
gen 8289
mp 8089 8106 8290
intro 8291
dne 8292
intro 8293
intro 8294
intro 8295
gen 8296
gen 8297
gen 8298
gen 8299
gen 8300
gen 8301
gen 8302
mp 1218 8072 8303
intro 8304
imp 562 908
imp 308 8306
all 8307
+ 252 17
+ 8309 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8308 8315
imp 8316 89
imp 8317 89
imp 308 8318
imp 8319 89
imp 8320 89
all 8321
+ 395 112
+ 8323 1
= 8324 5
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 911 8329
imp 8330 89
imp 8331 89
imp 308 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
spec 921 113 1788
spec 8337 5 8338
imp 1193 251
imp 510 8340
all 8341
all 8342
imp 8343 89
imp 1362 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 1161 1132
imp 399 8353
all 8354
all 8355
imp 8356 89
all 8357
imp 1556 908
imp 308 8359
all 8360
imp 1193 1132
imp 510 8362
all 8363
all 8364
imp 8365 89
all 8366
imp 8367 89
imp 4288 8368
imp 8361 8369
imp 308 8370
= 2137 5
imp 8372 89
all 8373
imp 8374 89
imp 7589 1132
imp 1069 8376
all 8377
all 8378
imp 8379 89
all 8380
imp 8381 89
imp 8375 8382
imp 911 8383
imp 308 8384
all 8385
= 3077 5
imp 8387 89
all 8388
imp 8389 89
= 2060 1077
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 1075 8395
imp 8396 89
imp 8397 1132
imp 1069 8398
all 8399
all 8400
imp 8401 89
all 8402
imp 8403 89
imp 8390 8404
imp 911 8405
imp 308 8406
all 8407
all 8408
spec 1145 127 1788
spec 8409 112 8410
spec 8386 17 8411
spec 8371 1 8412
mp 308 8413 1788
mp 8308 8414 1788
= 1501 8309
imp 8416 89
all 8417
imp 8418 89
= 2048 8323
imp 8420 89
all 8421
imp 8422 89
imp 8328 4288
imp 8423 8424
= 2137 17
imp 8426 89
all 8427
imp 8428 89
imp 108 8375
imp 8429 8430
all 8431
spec 125 127 1788
spec 8432 5696 8433
spec 8425 1 8434
= 5696 5696
spec 8417 5 1788
refl 5696
law 8438
mp 8436 8437 8439
intro 8440
mp 8419 8435 8441
mp 8314 8442 1788
mp 3462 8415 8443
imp 7589 251
imp 1445 8445
all 8446
all 8447
imp 8448 89
imp 4451 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
* 531 112
s 8458
= 563 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 127
= 5 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 127 7212
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 7210 8477
imp 8478 89
= 112 7212
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 7210 8484
imp 8485 89
imp 8479 8486
imp 510 8487
all 8488
all 8489
imp 8490 89
imp 8472 8491
imp 8492 89
imp 8493 89
all 8494
imp 1556 993
imp 308 8496
all 8497
imp 2094 1055
imp 308 8499
all 8500
* 748 127
s 8502
= 169 8503
imp 8504 89
all 8505
imp 8506 89
* 1 8503
+ 8508 17
= 5 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8507 8514
imp 8515 89
= 252 1077
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 1075 8521
imp 8522 89
imp 8523 1091
imp 1445 8524
all 8525
all 8526
imp 8527 89
imp 8516 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 451 8533
imp 8501 8534
imp 499 8535
imp 451 949
imp 308 8537
all 8538
= 5 8139
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8137 8544
imp 8545 89
= 395 1154
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 1152 8551
imp 8552 89
= 112 1154
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 1152 8558
imp 8559 89
imp 8553 8560
imp 1069 8561
all 8562
all 8563
imp 8564 89
imp 8546 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 562 8570
imp 8539 8571
imp 945 8572
all 8573
spec 1107 1 1788
spec 1106 5 8575
spec 8574 112 8576
spec 8536 17 8577
mp 387 8578 1788
mp 8498 8579 1788
= 8324 17
imp 8581 89
all 8582
imp 8583 89
= 113 8323
imp 8585 89
all 8586
imp 8587 89
+ 309 127
= 128 8589
imp 8590 89
all 8591
imp 8592 89
+ 8589 1
= 8594 5
imp 8595 89
all 8596
imp 8597 89
imp 8598 1117
imp 8593 8599
spec 6380 8309 6381
spec 8600 5 8601
+ 17 252
= 8603 8309
spec 8586 252 1788
spec 5644 252 5645
mp 8604 8605 8606
intro 8607
mp 8588 8602 8608
mp 8584 8609 1788
mp 117 8580 8610
= 2095 3011
imp 8612 89
all 8613
imp 8614 89
+ 3016 395
= 17 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8615 8621
imp 8622 89
imp 7612 251
imp 3005 8624
all 8625
all 8626
imp 8627 89
imp 8623 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
spec 8634 1 1788
imp 1193 8486
imp 510 8638
all 8639
all 8640
imp 8641 89
imp 8472 8642
imp 8643 89
spec 8452 17 1788
mp 8472 1788 1788
= 330 400
imp 8647 89
all 8648
imp 8649 89
= 252 7516
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 7514 8655
imp 8656 89
= 127 7516
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 7514 8662
imp 8663 89
imp 8657 8664
imp 8650 8665
= 252 1154
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 1152 8671
imp 8672 89
imp 8553 8673
imp 3005 8674
all 8675
spec 8676 5 1788
spec 8666 1 8677
mp 510 8678 1788
* 329 511
s 8680
= 7 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 5
= 1509 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
imp 8694 8657
imp 8650 8695
imp 7612 8553
imp 3005 8697
all 8698
spec 8699 5 1788
spec 8696 1 8700
mp 510 8701 1788
mp 1193 8702 1788
mp 8479 8679 8703
intro 8704
intro 8705
gen 8706
gen 8707
mp 8641 8646 8708
intro 8709
mp 8644 8645 8710
intro 8711
mp 8454 8637 8712
intro 8713
intro 8714
mp 8490 1788 1788
intro 8716
intro 8717
mp 8492 1788 8718
intro 8719
dne 8720
mp 8490 8715 8721
intro 8722
intro 8646
intro 8724
mp 8492 1788 8725
intro 8726
dne 8727
mp 8472 8723 8728
intro 8729
mp 8493 8730 1788
mp 8636 1788 8731
intro 8732
gen 8733
mp 8495 8611 8734
intro 8735
dne 8736
mp 8457 1788 8737
intro 8738
gen 8739
mp 8358 8444 8740
intro 8741
dne 8742
intro 8743
mp 8314 1788 1788
intro 8745
intro 8746
mp 8316 1788 8747
intro 8748
dne 8749
mp 8314 8744 8750
intro 8751
mp 8308 1788 1788
intro 8753
intro 8754
mp 8316 1788 8755
intro 8756
dne 8757
mp 8308 8752 8758
intro 8759
mp 8317 1788 1788
intro 8761
intro 8762
mp 8319 1788 8763
intro 8764
dne 8765
mp 8317 8760 8766
intro 8767
mp 308 1788 1788
intro 8769
intro 8770
mp 8319 1788 8771
intro 8772
dne 8773
mp 308 8768 8774
intro 8775
mp 8320 8776 1788
mp 8352 1788 8777
intro 8778
gen 8779
mp 8322 8339 8780
intro 8781
dne 8782
gen 8783
gen 8784
gen 8785
gen 8786
mp 1178 8305 8787
intro 8788
= 169 127
imp 8790 89
all 8791
imp 8792 89
imp 1161 8486
imp 8793 8794
all 8795
all 8796
imp 8797 89
all 8798
imp 8799 89
imp 451 8800
all 8801
spec 8801 5 1788
spec 92 5 1788
mp 2873 8803 8804
intro 8805
= 169 420
imp 8807 89
all 8808
imp 8809 89
imp 8810 8794
all 8811
all 8812
imp 8813 89
all 8814
imp 8815 89
imp 1000 8816
imp 8801 8817
all 8818
imp 236 1133
all 8820
all 8821
imp 8822 89
all 8823
imp 8824 89
imp 2230 8825
ind 8801
= 0 244
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 242 8832
imp 8833 89
imp 7219 8834
imp 236 8835
all 8836
all 8837
spec 8823 0 1788
= 330 0
imp 8840 89
all 8841
imp 8842 89
imp 97 2390
imp 8843 8844
spec 2794 0 2796
spec 8845 5 8846
mp 236 8847 1788
mp 2230 8848 2237
mp 2769 2770 8849
intro 8850
dne 8851
intro 8852
intro 8853
gen 8854
gen 8855
mp 8838 8839 8856
intro 8857
intro 8858
mp 8826 8827 8859
mp 451 1788 1788
= 169 531
imp 8862 89
all 8863
imp 8864 89
imp 1193 1091
imp 8865 8866
all 8867
all 8868
imp 8869 89
all 8870
imp 8871 89
imp 7523 89
all 8873
imp 1161 89
all 8875
imp 8876 89
= 511 244
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 242 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
all 8887
spec 746 252 1788
spec 8888 127 8889
spec 8877 5 8890
imp 7589 8560
imp 752 8892
all 8893
all 8894
imp 8895 89
all 8896
imp 8897 89
* 420 252
s 8899
= 169 8900
imp 8901 89
all 8902
imp 8903 89
* 1 8900
+ 8905 17
= 5 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8904 8911
imp 8912 89
imp 8673 8560
imp 399 8914
all 8915
all 8916
imp 8917 89
imp 8913 8918
imp 8919 89
imp 8920 89
all 8921
= 59 395
imp 8923 89
all 8924
imp 8925 89
imp 1556 8926
imp 308 8927
all 8928
* 531 395
s 8930
= 169 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 17
= 5 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
= 395 1186
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 1184 8949
imp 8950 89
= 112 1186
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 1184 8956
imp 8957 89
imp 8951 8958
imp 510 8959
all 8960
all 8961
imp 8962 89
imp 8944 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 1556 8968
imp 8929 8969
imp 1487 8970
= 59 309
imp 8972 89
all 8973
imp 8974 89
imp 451 8975
imp 308 8976
all 8977
= 5 8111
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8110 8983
imp 8984 89
= 309 7582
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 7580 8990
imp 8991 89
= 112 7582
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 7580 8997
imp 8998 89
imp 8992 8999
imp 1069 9000
all 9001
all 9002
imp 9003 89
imp 8985 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 2094 9009
imp 8978 9010
imp 2998 9011
all 9012
= 400 1077
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 1075 9018
imp 9019 89
imp 9020 1091
imp 1069 9021
all 9022
all 9023
imp 9024 89
imp 1065 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 451 9030
imp 1058 9031
imp 499 9032
all 9033
all 9034
spec 1107 5 1788
spec 9035 112 9036
spec 9013 17 9037
spec 8971 1 9038
mp 945 9039 1788
imp 3040 8926
imp 308 9041
spec 9042 1 1788
mp 308 9043 1788
= 128 395
imp 9045 89
all 9046
imp 9047 89
imp 3462 108
imp 3668 9049
spec 124 112 7085
spec 9050 252 9051
mp 562 9052 1788
mp 9048 9053 1788
mp 2094 9044 9054
intro 9055
intro 9056
gen 9057
mp 952 9040 9058
= 2137 127
imp 9060 89
all 9061
imp 9062 89
imp 8390 108
imp 7729 9064
spec 124 395 7085
spec 9065 112 9066
* 420 309
s 9068
= 7 9069
imp 9070 89
all 9071
imp 9072 89
* 1 9069
+ 9074 5
= 400 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9073 9080
imp 9081 89
imp 9082 3119
= 8 511
imp 9084 89
all 9085
imp 9086 89
imp 1193 9087
all 9088
= 8 1509
imp 9090 89
all 9091
imp 9092 89
imp 8099 9093
all 9094
all 9095
spec 1112 395 1788
spec 9096 252 9097
spec 9089 17 9098
spec 9083 1 9099
mp 7523 9100 1788
mp 3040 9067 9101
mp 9063 9102 1788
mp 562 9059 9103
imp 7612 8958
imp 5379 9105
all 9106
all 9107
imp 9108 89
all 9109
imp 9110 89
spec 9109 1 1788
= 5 252
imp 9113 89
= 330 309
imp 9115 89
all 9116
imp 9117 89
= 395 8237
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 8236 9123
imp 9124 89
= 127 8237
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 8236 9130
imp 9131 89
imp 9125 9132
imp 9118 9133
= 252 7582
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 7580 9139
imp 9140 89
imp 8992 9141
imp 1445 9142
all 9143
spec 9144 5 1788
spec 9134 1 9145
mp 399 9146 1788
* 329 1509
s 9148
= 7 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 5
= 2060 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
imp 9162 9125
imp 9118 9163
imp 7636 8992
imp 1445 9165
all 9166
spec 9167 5 1788
spec 9164 1 9168
mp 399 9169 1788
mp 7589 9170 1788
mp 8673 9147 9171
intro 9172
= 25 395
imp 9174 89
all 9175
imp 9176 89
spec 7732 252 7733
spec 7739 252 7740
mp 752 9179 1788
mp 9177 9178 9180
mp 9114 9181 1788
mp 399 9173 9182
mp 8560 1788 9183
intro 9184
* 6 400
s 9186
= 169 9187
imp 9188 89
all 9189
imp 9190 89
* 1 9187
+ 9192 17
= 127 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9191 9198
imp 9199 89
subst 5530 5 252 1788 5532
* 748 511
s 9202
= 7 9203
imp 9204 89
all 9205
imp 9206 89
* 1 9203
+ 9208 5
= 1509 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9207 9214
imp 9215 89
* 3009 400
s 9217
= 7 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 5
= 127 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
= 563 9203
imp 9232 89
all 9233
imp 9234 89
+ 9208 127
= 1509 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
* 3009 1509
s 9244
= 1557 9245
imp 9246 89
all 9247
imp 9248 89
* 1 9245
+ 9250 252
= 2060 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9249 9256
imp 9257 89
= 7 9245
imp 9259 89
all 9260
imp 9261 89
+ 9250 5
= 2060 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
imp 9270 6157
imp 9258 9271
* 3120 2060
s 9273
= 169 9274
imp 9275 89
all 9276
imp 9277 89
* 1 9274
+ 9279 17
= 2147 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9278 9285
imp 9286 89
= 7 9274
imp 9288 89
all 9289
imp 9290 89
+ 9279 5
= 2147 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9291 9297
imp 9298 89
imp 9299 104
imp 9287 9300
all 9301
* 329 2147
s 9303
= 169 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 17
= 3085 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
= 7 9304
imp 9318 89
all 9319
imp 9320 89
+ 9309 5
= 3085 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
imp 9329 104
imp 9317 9330
all 9331
all 9332
= 3178 664
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 662 9338
imp 9339 89
= 3178 676
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 675 9345
imp 9346 89
imp 9347 104
imp 9340 9348
all 9349
all 9350
all 9351
spec 689 511 1788
spec 9352 400 9353
spec 9333 252 9354
spec 9302 112 9355
spec 9272 1 9356
mp 9243 9357 1788
mp 9216 9358 1788
subst 9231 112 1 9359 1788
intro 9360
* 6 1509
s 9362
= 169 9363
imp 9364 89
all 9365
imp 9366 89
* 1 9363
+ 9368 17
= 2060 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 9367 9374
imp 9375 89
= 1 395
refl 252
law 9378
subst 9377 252 5 9201 9379
subst 9376 5 252 9380 1788
mp 9216 9361 9381
subst 9200 252 5 9201 9382
mp 8560 1788 9383
intro 9384
mp 9114 9185 9385
intro 9386
dne 9387
intro 9388
intro 9389
gen 9390
gen 9391
mp 8895 9112 9392
intro 9393
intro 9394
mp 8917 1788 1788
intro 9396
intro 9397
mp 8919 1788 9398
intro 9399
dne 9400
mp 8917 9395 9401
intro 9402
mp 8913 1788 1788
intro 9404
intro 9405
mp 8919 1788 9406
intro 9407
dne 9408
mp 8913 9403 9409
intro 9410
mp 8920 9411 1788
mp 9111 1788 9412
intro 9413
gen 9414
mp 8922 9104 9415
intro 9416
dne 9417
mp 8898 1788 9418
intro 9419
gen 9420
mp 8874 8891 9421
intro 9422
dne 9423
mp 8872 1788 9424
intro 9425
gen 9426
mp 8799 8861 9427
intro 9428
dne 9429
intro 9430
= 25 168
imp 9432 89
all 9433
imp 9434 89
imp 186 108
imp 9435 9436
spec 124 193 7085
spec 9437 17 9438
spec 102 1 1788
mp 102 9439 9440
mp 1000 9441 1788
mp 451 9431 9442
intro 9443
intro 9444
gen 9445
mp 8819 8860 9446
mp 8802 8806 9447
intro 9448
intro 9449
intro 9450
gen 9451
gen 9452
gen 9453
gen 9454
mp 1146 8789 9455
intro 9456
mp 248 1788 1788
intro 9458
intro 9459
mp 250 1788 9460
intro 9461
dne 9462
+ 5 243
= 9464 127
spec 3666 243 1788
* 5 658
+ 17 9467
= 9468 1
= 1 252
refl 127
law 9471
subst 9470 127 244 1788 9472
= 25 42
spec 15 5 1788
spec 9474 243 9475
subst 9469 244 127 9473 9476
mp 9465 9466 9477
intro 9478
mp 3668 1788 9479
intro 9480
gen 9481
mp 247 9463 9482
intro 9483
dne 9484
intro 9485
gen 9486
gen 9487
gen 9488
gen 9489
mp 1113 9457 9490
intro 9491
* 6 252
s 9493
* 9494 1
* 8900 17
s 9496
= 9495 9497
imp 9498 89
all 9499
imp 9500 89
imp 2426 9501
all 9502
imp 9503 89
all 9504
imp 204 949
imp 308 9506
all 9507
* 6 395
s 9509
* 9510 1
* 7510 17
s 9512
= 9511 9513
imp 9514 89
all 9515
imp 9516 89
imp 1000 9517
all 9518
imp 9519 89
all 9520
imp 9521 89
imp 9508 9522
imp 945 9523
spec 1017 17 1788
spec 9524 5 9525
mp 499 9526 1788
mp 1058 9527 1788
= 330 8900
imp 9529 89
all 9530
imp 9531 89
+ 8905 112
= 5 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
imp 1161 8560
imp 399 9541
all 9542
all 9543
imp 9544 89
imp 9540 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
* 658 5
s 9551
* 657 252
+ 9553 17
* 9552 9554
+ 252 9555
= 9556 664
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 662 9561
imp 9562 89
* 8931 112
s 9564
* 8930 309
+ 9566 127
* 9565 9567
+ 309 9568
= 9569 1077
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 1075 9574
imp 9575 89
imp 1084 9576
imp 1069 9577
all 9578
all 9579
imp 9580 89
imp 9563 9581
imp 9582 89
s 643
* 237 127
+ 9585 5
* 9584 9586
+ 127 9587
spec 9548 9588 1788
= 25 657
imp 9590 89
all 9591
imp 9592 89
imp 121 7738
spec 175 5 1788
spec 9594 237 9595
= 128 657
imp 9597 89
all 9598
imp 9599 89
= 25 127
imp 9601 89
all 9602
imp 9603 89
= 113 252
imp 9605 89
all 9606
imp 9607 89
imp 3462 121
imp 9608 9609
spec 4432 112 4433
spec 9610 237 9611
mp 9604 9612 1788
+ 7394 1
= 9614 657
imp 9615 89
all 9616
imp 9617 89
= 128 7394
imp 9619 89
all 9620
imp 9621 89
* 51 252
= 1501 9623
imp 9624 89
all 9625
imp 9626 89
+ 9623 1
= 9628 5
imp 9629 89
all 9630
imp 9631 89
imp 9632 3462
imp 9627 9633
= 2048 17
imp 9635 89
all 9636
imp 9637 89
imp 108 4288
imp 9638 9639
all 9640
spec 125 112 1788
spec 9641 7371 9642
spec 9634 237 9643
= 112 7371
imp 6157 3462
spec 110 112 1788
spec 9646 7371 9647
= 1 7394
spec 56 112 1788
refl 7371
law 9651
subst 9649 7371 112 9650 9652
mp 9645 9648 9653
mp 9622 9644 9654
= 128 127
imp 9656 89
all 9657
imp 9658 89
= 304 420
imp 9660 89
all 9661
imp 9662 89
= 9628 421
imp 9664 89
all 9665
imp 9666 89
imp 3462 9667
imp 9663 9668
= 304 531
imp 9670 89
all 9671
imp 9672 89
+ 7409 1
= 9674 532
imp 9675 89
all 9676
imp 9677 89
imp 108 9678
imp 9673 9679
all 9680
= 9674 148
imp 9682 89
all 9683
imp 9684 89
imp 108 9685
imp 499 9686
all 9687
all 9688
spec 157 51 1788
spec 9689 168 9690
spec 9681 112 9691
spec 9669 112 9692
spec 483 17 1788
mp 6711 9693 9694
spec 92 112 1788
mp 9659 9695 9696
mp 9618 9655 9697
mp 9600 9613 9698
mp 9593 9596 9699
mp 662 1788 9700
* 1 9586
+ 9702 127
* 9703 238
+ 9704 5
= 9588 9705
spec 9558 9703 1788
s 1032
* 9708 9554
+ 252 9709
* 1 9554
+ 9711 252
* 9712 658
+ 9713 17
= 9710 9714
* 8900 1
s 9716
* 8899 395
+ 9718 5
* 9717 9719
+ 395 9720
* 1 9719
+ 9722 395
* 9723 8900
+ 9724 5
= 9721 9725
all 9726
* 8931 1
s 9728
* 8930 17
+ 9730 5
* 9729 9731
+ 17 9732
* 1 9731
+ 9734 17
* 9735 8931
+ 9736 5
= 9733 9737
all 9738
all 9739
spec 1030 237 1788
spec 9740 127 9741
spec 9727 5 9742
spec 9715 1 9743
mp 9706 9707 9744
intro 9745
mp 9560 9701 9746
intro 9747
mp 9563 1788 9748
* 1071 1
= 9750 9568
imp 9751 89
all 9752
imp 9753 89
* 8074 1
= 9755 5
imp 9756 89
all 9757
imp 9758 89
+ 400 5
= 9760 8111
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 8110 9765
imp 9766 89
imp 9759 9767
imp 8118 9768
+ 9718 112
* 9497 9770
= 169 8120
imp 9772 89
all 9773
imp 9774 89
+ 8125 17
= 511 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
* 8120 1
= 9784 5
imp 9785 89
all 9786
imp 9787 89
+ 511 5
= 9789 9776
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9775 9794
imp 9795 89
imp 9788 9796
imp 9783 9797
all 9798
= 169 8681
imp 9800 89
all 9801
imp 9802 89
+ 8686 17
= 1509 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
* 8681 1
= 9812 5
imp 9813 89
all 9814
imp 9815 89
+ 1509 5
= 9817 9804
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9803 9822
imp 9823 89
imp 9816 9824
imp 9811 9825
all 9826
all 9827
= 2060 664
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 662 9833
imp 9834 89
+ 2060 5
= 9836 664
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 662 9841
imp 9842 89
imp 1036 9843
imp 9835 9844
all 9845
all 9846
all 9847
spec 1050 395 1788
spec 9848 252 9849
spec 9828 5 9850
spec 9799 1 9851
spec 9769 9771 9852
mp 1084 9853 1788
= 9750 9565
imp 9855 89
all 9856
imp 9857 89
* 748 309
s 9859
* 9860 127
s 9861
= 9755 9862
imp 9863 89
all 9864
imp 9865 89
* 9862 5
= 9755 9867
imp 9868 89
all 9869
imp 9870 89
imp 9866 9871
= 9784 17
imp 9873 89
all 9874
imp 9875 89
= 9784 69
imp 9877 89
all 9878
imp 9879 89
imp 9876 9880
all 9881
spec 893 9494 1788
spec 9882 9497 9883
spec 9872 9770 9884
* 6 309
s 9886
* 9887 1
= 9888 9862
imp 9889 89
all 9890
imp 9891 89
imp 4293 9892
spec 9893 5 1788
mp 1069 9894 1788
mp 9858 9885 9895
mp 9754 9854 9896
intro 9897
intro 9898
gen 9899
gen 9900
mp 9580 9749 9901
intro 9902
mp 9583 9589 9903
intro 9904
mp 9550 1788 9905
intro 9906
gen 9907
mp 9505 9528 9908
intro 9909
dne 9910
intro 9911
intro 9912
intro 9913
gen 9914
gen 9915
gen 9916
gen 9917
mp 1108 9492 9918
intro 9919
mp 662 1788 1788
intro 9921
intro 9922
mp 670 1788 9923
intro 9924
dne 9925
mp 662 1788 9926
mp 668 1788 1788
intro 9928
intro 9929
mp 670 1788 9930
intro 9931
dne 9932
+ 395 17
= 9934 9533
imp 9935 89
all 9936
imp 9937 89
= 9716 17
imp 9939 89
all 9940
+ 309 112
+ 8936 127
= 9942 9943
imp 9944 89
all 9945
imp 9946 89
* 8 8900
+ 9948 112
= 9934 9949
spec 9945 8 1788
* 18 8931
+ 9952 127
= 5643 9953
* 5 8900
+ 9955 112
= 1 309
refl 395
law 9958
subst 9957 395 9956 1788 9959
* 17 8931
+ 9961 127
+ 9962 1
= 9963 9953
* 8931 5
= 1 9965
refl 9716
law 9967
subst 9966 9716 17 1788 9968
subst 6160 17 9716 9969 6168
+ 9962 9965
= 9971 1
* 127 252
* 1 9973
* 5 9973
+ 253 112
+ 9975 9976
+ 5 9977
+ 3822 9978
+ 9974 9979
+ 1 9980
= 1 9953
= 9953 1
+ 9975 253
+ 5 9984
+ 3822 9985
+ 9974 9986
+ 1 9987
+ 9988 112
* 252 395
* 5 9990
* 17 9990
+ 9992 6158
+ 17 9993
+ 691 9994
+ 9991 9995
+ 5 9996
+ 9997 127
= 9998 1
+ 9987 112
+ 1 10000
+ 9996 127
+ 5 10002
= 10003 8
= 10002 1
+ 9986 112
+ 9974 10006
+ 9995 127
+ 9991 10008
+ 9991 1
= 10009 10010
= 10008 1
+ 9985 112
+ 3822 10013
+ 9994 127
+ 691 10015
= 10016 3798
= 10015 1
+ 9984 112
+ 5 10019
+ 9993 127
+ 17 10021
= 10022 25
+ 9993 1
+ 6158 1
+ 9992 10025
= 10024 10026
* 395 309
* 112 10028
+ 10029 5
+ 10030 1
+ 10029 8
= 10031 10032
all 10033
spec 23 9975 1788
spec 10034 253 10035
spec 10027 112 10036
refl 10020
law 10038
subst 10023 10019 9977 10037 10039
+ 9994 1
+ 17 10024
= 10041 10042
+ 112 8
= 159 10044
all 10045
spec 23 5 1788
spec 10046 9984 10047
spec 10043 112 10048
subst 10018 10020 9978 10040 10049
refl 10014
law 10051
subst 10017 10013 9978 10050 10052
+ 9995 1
+ 691 10041
= 10054 10055
+ 3803 5
+ 10057 1
+ 3803 8
= 10058 10059
all 10060
spec 23 3822 1788
spec 10061 9985 10062
spec 10056 112 10063
subst 10012 10014 9979 10053 10064
refl 10007
law 10066
subst 10011 10006 9979 10065 10067
+ 9996 1
+ 9991 10054
= 10069 10070
* 17 10028
+ 10072 5
+ 10073 1
+ 10072 8
= 10074 10075
all 10076
spec 23 9974 1788
spec 10077 9986 10078
spec 10071 112 10079
subst 10005 10007 9980 10068 10080
refl 10001
law 10082
subst 10004 10000 9980 10081 10083
+ 9997 1
+ 5 10069
= 10085 10086
spec 23 1 1788
spec 22 9987 10088
spec 10087 112 10089
subst 9999 10001 9981 10084 10090
+ 1 127
= 9953 10092
= 9952 1
+ 9973 252
+ 51 10095
* 13 10096
+ 5 17
+ 9990 395
+ 51 10099
* 10098 10100
= 10101 1
+ 9974 3822
+ 1 10103
+ 10104 9985
+ 9991 691
+ 5 10106
+ 10107 9994
= 10108 1
+ 10103 9985
+ 1 10110
+ 10106 9994
+ 5 10112
= 10113 8
+ 10106 1
+ 9991 3798
= 10115 10116
spec 10077 3822 10078
spec 10117 9985 10118
refl 10111
law 10120
subst 10114 10110 9987 10119 10121
+ 10107 1
+ 5 10115
= 10123 10124
spec 22 10103 10088
spec 10125 9985 10126
subst 10109 10111 9988 10122 10127
* 1 10096
* 5 10096
+ 10129 10130
* 5 10100
* 17 10100
+ 10132 10133
= 10134 1
+ 10104 10130
+ 10107 10133
= 10137 10123
= 10133 1
* 5 10095
+ 2846 10140
* 17 10099
+ 2856 10142
= 10143 1
+ 5 10140
+ 17 10142
= 10146 25
+ 9990 1
* 17 10148
+ 9992 70
= 10149 10150
* 112 8
+ 148 882
= 10152 10153
all 10154
spec 74 5 1788
spec 10155 9973 10156
spec 10151 252 10157
refl 10145
law 10159
subst 10147 10140 9984 10158 10160
+ 1 10142
= 10143 10162
refl 10141
law 10164
subst 10163 2846 5 5325 10165
subst 10144 10145 9985 10161 10166
* 17 304
+ 2856 70
= 10168 10169
spec 10155 51 10156
spec 10170 10095 10171
subst 10139 10141 9985 10167 10172
refl 10136
law 10174
subst 10138 10130 9985 10173 10175
+ 1 10133
= 10134 10177
= 10132 1
* 1 10095
+ 52 10180
* 5 10099
+ 2846 10182
= 10183 1
+ 1 10180
+ 5 10182
= 10186 8
* 5 10148
+ 9991 59
= 10188 10189
spec 74 1 1788
spec 73 9973 10191
spec 10190 252 10192
refl 10185
law 10194
subst 10187 10180 10103 10193 10195
+ 1 10182
= 10183 10197
refl 10181
law 10199
subst 10198 52 1 2904 10200
subst 10184 10185 10104 10196 10201
* 5 304
+ 2846 59
= 10203 10204
spec 73 51 10191
spec 10205 10095 10206
subst 10179 10181 10104 10202 10207
refl 10131
law 10209
subst 10178 10129 10104 10208 10210
subst 10135 10136 10105 10176 10211
* 10098 1
+ 59 70
= 10213 10214
spec 80 1 1788
spec 79 5 10216
spec 10215 10096 10217
subst 10102 10131 10105 10212 10218
subst 10102 10105 9988 10128 10219
* 13 8900
* 10098 8931
= 10222 10213
= 8931 1
+ 10095 51
+ 10099 51
= 10226 1
+ 51 252
+ 9973 10228
+ 9990 304
+ 51 10148
= 10230 10231
+ 10028 8
+ 10028 1
+ 5 10234
= 10233 10235
all 10236
spec 34 9973 1788
spec 10237 51 10238
spec 10232 252 10239
+ 9973 5686
+ 395 51
+ 9990 10242
= 10243 10148
+ 1 395
= 2048 10245
spec 15 252 1788
spec 10246 51 10247
refl 10241
law 10249
subst 10244 5686 10228 10248 10250
+ 10099 1
+ 9990 2048
= 10252 10253
+ 10028 5
+ 10255 1
= 10256 10233
all 10257
spec 23 9973 1788
spec 10258 252 10259
spec 10254 51 10260
subst 10227 10241 10229 10251 10261
subst 10227 10229 10096 10240 10262
s 10095
= 1 10226
+ 10095 0
s 10266
+ 10099 0
s 10268
= 10269 193
add0 10095
law 10271
refl 10267
law 10273
subst 10270 10266 10095 10272 10274
addS 10095 0
law 10276
subst 10227 10267 10264 10275 10277
refl 10225
law 10279
subst 10265 10225 10264 10278 10280
= 8931 193
= 8930 1
* 5672 252
* 10228 395
= 10285 1
+ 252 9973
spec 10246 9973 10247
+ 9623 9973
* 51 395
+ 10290 9990
+ 1 9990
= 10291 10292
spec 56 252 1788
refl 10289
law 10295
subst 10293 9623 252 10294 10296
* 10228 1
+ 55 4744
= 10298 10299
+ 51 5
* 10301 1
+ 55 59
= 10302 10303
all 10304
spec 80 51 1788
spec 10305 127 10306
spec 10300 252 10307
subst 10286 10289 10287 10297 10308
subst 10286 10287 10095 10288 10309
= 8930 5411
= 531 1
= 1 5686
= 5686 1
+ 127 0
s 10315
= 5250 193
add0 127
law 10318
refl 10316
law 10320
subst 10317 10315 127 10319 10321
addS 127 0
law 10323
subst 10314 10316 420 10322 10324
refl 5684
law 10326
subst 10313 5684 420 10325 10327
subst 10312 5684 5672 5689 10328
refl 8899
law 10330
subst 10311 420 5672 10329 10331
subst 10283 10284 10095 10310 10332
refl 8900
law 10334
subst 10282 8899 10095 10333 10335
subst 10224 10264 10225 10281 10336
subst 10224 10225 10096 10263 10337
refl 10221
law 10339
subst 10223 8900 10096 10338 10340
= 9952 8936
spec 9474 1 9475
refl 9948
law 10344
subst 10342 8 13 10343 10345
subst 10094 10221 10097 10341 10346
subst 10094 10097 9988 10220 10347
refl 9949
law 10349
subst 10093 9948 9988 10348 10350
subst 9983 9989 9981 10091 10351
subst 9982 9949 9981 10352 10350
+ 9978 10104
+ 6158 127
+ 9992 10355
+ 17 10356
+ 10357 10107
= 10358 1
+ 3822 9977
+ 9974 10360
+ 1 10361
+ 5 10362
+ 691 10356
+ 9991 10364
+ 5 10365
+ 17 10366
= 10367 1
+ 5 10361
+ 1 10369
+ 17 10365
+ 5 10371
= 10372 8
= 10371 1
+ 5 10360
+ 9974 10375
+ 17 10364
+ 9991 10377
= 10378 10010
+ 17 3798
+ 691 25
= 10380 10381
+ 5 113
= 10044 10383
all 10384
spec 34 5 1788
spec 10385 3822 10386
spec 10382 9977 10387
refl 10376
law 10389
subst 10379 10375 9979 10388 10390
+ 17 10010
+ 9991 25
= 10392 10393
spec 10385 9974 10386
spec 10394 10360 10395
subst 10374 10376 9980 10391 10396
refl 10370
law 10398
subst 10373 10369 9980 10397 10399
spec 10385 1 10386
spec 32 10361 10401
subst 10368 10370 9981 10400 10402
+ 9977 10104
+ 5 10404
+ 10356 10107
+ 17 10406
= 10407 25
= 10406 1
+ 3822 9976
+ 9974 10410
+ 1 10411
+ 9975 10412
+ 691 10355
+ 9991 10414
+ 5 10415
+ 9992 10416
= 10417 1
+ 9975 10411
+ 1 10419
+ 9992 10415
+ 5 10421
= 10422 8
= 10421 1
+ 9975 10410
+ 9974 10425
+ 9992 10414
+ 9991 10427
= 10428 10010
+ 9992 3798
+ 9992 1
+ 691 10431
= 10430 10432
+ 10029 1
+ 5 10434
= 10032 10435
all 10436
spec 34 9975 1788
spec 10437 3822 10438
spec 10433 9976 10439
refl 10426
law 10441
subst 10429 10425 10360 10440 10442
+ 9992 10010
+ 9991 10431
= 10444 10445
spec 10437 9974 10438
spec 10446 10410 10447
subst 10424 10426 10361 10443 10448
refl 10420
law 10450
subst 10423 10419 10361 10449 10451
+ 9992 8
+ 5 10431
= 10453 10454
spec 10437 1 10438
spec 10455 10411 10456
subst 10418 10420 10362 10452 10457
+ 9976 10104
+ 9975 10459
+ 10355 10107
+ 9992 10461
= 10462 10431
= 10461 1
+ 3822 112
+ 9974 10465
+ 1 10466
+ 253 10467
+ 691 127
+ 9991 10469
+ 5 10470
+ 6158 10471
= 10472 1
+ 253 10466
+ 1 10474
+ 6158 10470
+ 5 10476
= 10477 8
= 10476 1
+ 253 10465
+ 9974 10480
+ 6158 10469
+ 9991 10482
= 10483 10010
+ 6158 3798
+ 691 10025
= 10485 10486
+ 6308 8
+ 6308 1
+ 5 10489
= 10488 10490
all 10491
spec 34 253 1788
spec 10492 3822 10493
spec 10487 112 10494
refl 10481
law 10496
subst 10484 10480 10410 10495 10497
+ 6158 10010
+ 9991 10025
= 10499 10500
spec 10492 9974 10493
spec 10501 10465 10502
subst 10479 10481 10411 10498 10503
refl 10475
law 10505
subst 10478 10474 10411 10504 10506
+ 6158 8
+ 5 10025
= 10508 10509
spec 10492 1 10493
spec 10510 10466 10511
subst 10473 10475 10412 10507 10512
+ 112 10104
+ 253 10514
+ 127 10107
+ 6158 10516
= 10517 10025
= 10516 1
+ 112 10103
+ 1 10520
+ 127 10106
+ 5 10522
= 10523 8
= 10522 1
+ 112 3822
+ 9974 10526
+ 127 691
+ 9991 10528
= 10529 10010
= 128 10092
spec 15 112 1788
spec 10531 3822 10532
refl 10527
law 10534
subst 10530 10526 10465 10533 10535
+ 127 10010
+ 9991 128
= 10537 10538
+ 252 8
+ 5 1501
= 10540 10541
all 10542
spec 34 112 1788
spec 10543 9974 10544
spec 10539 3822 10545
subst 10525 10527 10466 10536 10546
refl 10521
law 10548
subst 10524 10520 10466 10547 10549
spec 10543 1 10544
spec 5679 10103 10551
subst 10519 10521 10467 10550 10552
refl 10515
law 10554
subst 10518 10514 10467 10553 10555
+ 10355 1
+ 6158 128
= 10557 10558
+ 6308 5
+ 10560 1
= 10561 10488
all 10562
spec 23 253 1788
spec 10563 112 10564
spec 10559 10104 10565
subst 10464 10515 10468 10556 10566
subst 10464 10468 10412 10513 10567
refl 10460
law 10569
subst 10463 10459 10412 10568 10570
+ 10356 1
+ 9992 10557
= 10572 10573
spec 10034 9976 10035
spec 10574 10104 10575
subst 10409 10460 10413 10571 10576
subst 10409 10413 10362 10458 10577
refl 10405
law 10579
subst 10408 10404 10362 10578 10580
+ 10357 1
+ 17 10572
= 10582 10583
spec 10046 9977 10047
spec 10584 10104 10585
subst 10359 10405 10363 10581 10586
subst 10359 10363 9981 10403 10587
+ 9978 9716
+ 10357 9965
= 10590 10582
= 9965 1
* 10096 1
* 10100 5
= 10594 1
* 10095 1
+ 55 10596
* 10099 5
+ 218 10598
= 10599 1
+ 1 10596
+ 5 10598
= 10602 8
= 10598 1
* 9973 1
+ 10605 4744
* 9990 5
* 395 5
+ 10607 10608
= 10609 1
+ 9974 4744
+ 9991 10608
= 10612 10010
* 395 1
= 10614 5411
spec 66 252 1788
spec 10615 1 10616
refl 10611
law 10618
subst 10613 4744 3822 10617 10619
+ 1 10608
= 10609 10621
= 10607 1
* 127 3822
* 252 691
= 10625 1
* 5548 252
* 253 1
* 5 4744
= 10628 10629
spec 85 127 5544
spec 10630 252 10631
* 4739 252
* 5559 395
= 10634 5411
= 4744 3822
spec 66 127 1788
spec 10636 1 10637
refl 10633
law 10639
subst 10635 4739 5548 10638 10640
= 1 10634
* 10608 1
* 395 59
= 10643 10644
all 10645
spec 86 127 1788
spec 10646 1 10647
spec 5562 252 10648
subst 10642 10633 10624 10649 10640
subst 10626 10633 10627 10641 10650
subst 10626 10627 9974 10632 10651
* 127 4744
* 252 10608
= 10654 4744
refl 10653
law 10656
subst 10655 4744 3822 10617 10657
* 9990 1
* 252 10614
= 10659 10660
spec 10646 252 10647
spec 10661 1 10662
subst 10623 10653 10624 10658 10663
subst 10623 10624 9974 10652 10664
refl 10606
law 10666
subst 10622 10605 9974 10665 10667
subst 10610 10611 10103 10620 10668
* 10099 1
+ 10659 10614
= 10670 10671
* 10255 1
* 10028 1
+ 10674 59
= 10673 10675
all 10676
spec 80 9973 1788
spec 10677 252 10678
spec 10672 1 10679
subst 10604 10606 10103 10669 10680
refl 10601
law 10682
subst 10603 10596 10103 10681 10683
+ 1 10598
= 10599 10685
refl 10597
law 10687
subst 10686 55 1 4201 10688
subst 10600 10601 10104 10684 10689
* 10100 1
+ 55 10670
= 10691 10692
spec 10305 10095 10306
spec 10693 1 10694
subst 10595 10597 10104 10690 10695
= 9965 64
subst 10697 8900 10096 10338 9968
subst 10592 10593 10104 10696 10698
refl 10589
law 10700
subst 10591 9716 10104 10699 10701
+ 1 9965
= 9971 10703
= 9962 1
= 9962 10092
= 9961 1
= 9961 70
refl 9955
law 10709
subst 10708 8900 10096 10338 10710
subst 10707 10130 9985 10173 10711
refl 9956
law 10713
subst 10706 9955 9985 10712 10714
subst 10705 10013 9978 10050 10715
+ 9956 9716
refl 10717
law 10718
subst 10704 9956 9978 10716 10719
subst 9972 10589 10354 10702 10720
subst 9972 10354 9981 10588 10721
subst 9972 9981 9949 10353 10722
subst 9964 9716 17 9970 10723
subst 9954 9956 395 9960 10724
mp 9950 9951 10725
intro 10726
mp 9947 1788 10727
intro 10728
gen 10729
mp 9941 1788 10730
intro 10731
dne 10732
mp 9938 1788 10733
intro 10734
gen 10735
mp 667 9933 10736
intro 10737
dne 10738
mp 1041 9927 10739
intro 10740
intro 10741
intro 10742
gen 10743
gen 10744
gen 10745
gen 10746
gen 10747
mp 1051 9920 10748
intro 10749
+ 5246 17
* 422 10751
+ 112 10752
= 10753 1
* 1 355
* 17 112
* 1 10756
* 17 1702
* 1 10758
+ 17 10756
+ 5 10760
+ 10759 10761
+ 10757 10762
+ 10755 10763
+ 64 10764
* 5 10751
+ 10766 112
* 10767 420
+ 10768 17
= 1 10769
= 10769 1
+ 10759 10760
+ 10757 10772
+ 10755 10773
+ 64 10774
+ 10775 5
* 5 2776
* 5 3606
* 127 127
* 112 10779
* 5 10780
+ 112 3606
+ 10781 10782
+ 10778 10783
+ 10777 10784
+ 1307 10785
+ 10786 17
= 10787 1
+ 10774 5
+ 64 10789
+ 10785 17
+ 1307 10791
+ 1307 1
= 10792 10793
= 10791 1
+ 10773 5
+ 10755 10796
+ 10784 17
+ 10777 10798
+ 10777 1
= 10799 10800
= 10798 1
+ 10772 5
+ 10757 10803
+ 10783 17
+ 10778 10805
+ 10778 1
= 10806 10807
= 10805 1
+ 10760 5
+ 10759 10810
+ 10782 17
+ 10781 10812
+ 10781 1
= 10813 10814
= 10812 1
+ 5 10756
+ 17 10817
+ 112 25
+ 17 113
= 10819 10820
spec 5680 5 5681
spec 10821 10756 10822
+ 10756 5
+ 17 10824
+ 3606 17
+ 112 10826
= 10827 113
+ 3606 1
+ 1 3606
= 10829 10830
spec 15 10756 1788
spec 10831 5 10832
refl 10825
law 10834
subst 10828 10824 10817 10833 10835
+ 10782 1
+ 112 10829
= 10837 10838
spec 5699 10756 5700
spec 10839 5 10840
subst 10816 10825 10818 10836 10841
subst 10816 10818 10761 10823 10842
refl 10811
law 10844
subst 10815 10810 10761 10843 10845
+ 10783 1
+ 10781 10837
= 10847 10848
* 127 2329
* 17 10850
+ 10851 5
+ 10852 1
+ 10851 8
= 10853 10854
all 10855
spec 23 10759 1788
spec 10856 10760 10857
spec 10849 5 10858
subst 10809 10811 10762 10846 10859
refl 10804
law 10861
subst 10808 10803 10762 10860 10862
+ 10784 1
+ 10778 10847
= 10864 10865
* 17 9973
+ 10867 5
+ 10868 1
+ 10867 8
= 10869 10870
all 10871
spec 23 10757 1788
spec 10872 10772 10873
spec 10866 5 10874
subst 10802 10804 10763 10863 10875
refl 10797
law 10877
subst 10801 10796 10763 10876 10878
+ 10785 1
+ 10777 10864
= 10880 10881
* 17 1219
+ 10883 5
+ 10884 1
+ 10883 8
= 10885 10886
all 10887
spec 23 10755 1788
spec 10888 10773 10889
spec 10882 5 10890
subst 10795 10797 10764 10879 10891
refl 10790
law 10893
subst 10794 10789 10764 10892 10894
+ 10786 1
+ 1307 10880
= 10896 10897
+ 10824 1
+ 10756 8
= 10899 10900
all 10901
spec 23 64 1788
spec 10902 10774 10903
spec 10898 5 10904
subst 10788 10790 10765 10895 10905
= 10769 42
= 10768 1
+ 10757 17
+ 64 10909
* 10910 5616
+ 10778 112
+ 1307 10912
* 10913 5672
= 10914 1
+ 64 10755
+ 10916 10773
+ 1307 10777
+ 10918 1
+ 1307 10800
= 10919 10920
spec 10902 10755 10903
spec 10921 10773 10922
* 64 5616
* 10909 5616
+ 10924 10925
* 1307 5672
* 10912 5672
+ 10927 10928
= 10929 1
+ 10916 10925
+ 10918 10928
= 10932 10919
= 10928 1
+ 10757 10759
+ 10935 10760
+ 10778 10781
+ 10937 1
+ 10778 10814
= 10938 10939
spec 10872 10759 10873
spec 10940 10760 10941
* 10757 5616
* 17 5616
+ 10943 10944
* 10778 5672
* 112 5672
+ 10946 10947
= 10948 1
+ 10935 10944
+ 10937 10947
= 10951 10938
= 10947 1
+ 2856 10756
* 112 51
+ 10955 3606
= 10956 10830
spec 53 17 1788
refl 10954
law 10959
subst 10957 2856 17 10958 10960
* 112 304
+ 10955 882
= 10962 10963
* 127 8
+ 4814 4739
= 10965 10966
all 10967
spec 74 17 1788
spec 10968 51 10969
spec 10964 112 10970
subst 10953 10954 10760 10961 10971
refl 10950
law 10973
subst 10952 10944 10760 10972 10974
+ 1 10947
= 10948 10976
= 10946 1
* 10757 51
* 10757 112
+ 10979 10980
* 10778 51
* 10778 127
+ 10982 10983
= 10984 1
+ 10757 10980
+ 10778 10983
= 10987 10807
= 10983 1
* 10756 112
* 1 10990
* 3606 127
* 5 10992
= 10993 59
* 3606 1
* 112 4739
= 10995 10996
all 5558
spec 86 17 1788
spec 10998 112 10999
spec 10997 112 11000
refl 10991
law 11002
subst 10994 10990 10758 11001 11003
* 10778 1
* 5 10995
= 11005 11006
spec 85 10756 5544
spec 11007 112 11008
subst 10989 10991 10759 11004 11009
refl 10986
law 11011
subst 10988 10980 10759 11010 11012
+ 1 10983
= 10984 11014
spec 53 10757 1788
refl 10981
law 11017
subst 11015 10979 10757 11016 11018
subst 10985 10986 10935 11013 11019
* 10778 304
+ 10982 11005
= 11021 11022
* 10867 8
* 10867 5
* 10867 1
+ 11025 11026
= 11024 11027
all 11028
spec 74 10757 1788
spec 11029 51 11030
spec 11023 112 11031
subst 10978 10981 10935 11020 11032
refl 10945
law 11034
subst 10977 10943 10935 11033 11035
subst 10949 10950 10936 10975 11036
* 10912 1
+ 11005 882
= 11038 11039
* 10868 1
+ 11026 59
= 11041 11042
all 11043
spec 80 10757 1788
spec 11044 17 11045
spec 11040 5616 11046
subst 10934 10945 10936 11037 11047
subst 10934 10936 10773 10942 11048
refl 10931
law 11050
subst 10933 10925 10773 11049 11051
+ 1 10928
= 10929 11053
= 10927 1
* 64 51
* 64 112
+ 11056 11057
* 1307 51
* 1307 127
+ 11059 11060
= 11061 1
+ 64 11057
+ 1307 11060
= 11064 10793
* 1307 1
* 5 70
= 11066 11067
spec 85 5 5544
spec 11068 112 11069
refl 11063
law 11071
subst 11065 11057 10755 11070 11072
+ 1 11060
= 11061 11074
spec 53 64 1788
refl 11058
law 11077
subst 11075 11056 64 11076 11078
subst 11062 11063 10916 11073 11079
* 1307 304
+ 11059 11066
= 11081 11082
* 10756 8
* 10756 5
* 10756 1
+ 11085 11086
= 11084 11087
all 11088
spec 74 64 1788
spec 11089 51 11090
spec 11083 112 11091
subst 11055 11058 10916 11080 11092
refl 10926
law 11094
subst 11054 10924 10916 11093 11095
subst 10930 10931 10917 11052 11096
* 10913 1
+ 11066 11038
= 11098 11099
* 10824 1
+ 11086 59
= 11101 11102
all 11103
spec 80 64 1788
spec 11104 10909 11105
spec 11100 5616 11106
subst 10915 10926 10917 11097 11107
subst 10915 10917 10775 10923 11108
* 10910 329
* 10913 420
= 11111 11098
= 420 1
spec 10531 51 10532
= 1 5684
= 5684 1
= 10316 193
add0 112
law 11118
refl 5651
law 11120
subst 11117 5358 112 11119 11121
addS 112 0
law 11123
subst 11116 5651 329 11122 11124
refl 5647
law 11126
subst 11115 5647 329 11125 11127
subst 11113 5647 5616 11114 11128
refl 11110
law 11130
subst 11112 329 5616 11129 11131
* 1 420
= 10768 11133
= 10767 1
+ 64 10757
+ 11136 17
+ 1307 10778
+ 11138 1
+ 1307 10807
= 11139 11140
spec 10902 10757 10903
spec 11141 17 11142
= 10767 5643
= 10766 1
* 1 10817
* 5 25
+ 1307 59
= 11147 11148
spec 73 5 10191
spec 11149 10756 11150
= 10766 59
= 10751 1
= 10751 42
spec 5549 17 5550
refl 1020
law 11156
subst 11154 934 10756 11155 11157
subst 11153 10824 10817 10833 11158
refl 1023
law 11160
subst 11152 1020 10817 11159 11161
subst 11145 11146 11136 11151 11162
refl 1024
law 11164
subst 11144 1023 11136 11163 11165
subst 11135 11137 10910 11143 11166
refl 1025
law 11168
subst 11134 1024 10910 11167 11169
subst 10908 11110 10911 11132 11170
subst 10908 10911 10775 11109 11171
refl 1026
law 11173
subst 10907 1025 10775 11172 11174
subst 10771 10776 10765 10906 11175
subst 10770 1026 10765 11176 11174
+ 10759 10817
+ 10757 11178
+ 10755 11179
+ 64 11180
+ 17 11181
+ 17 3606
+ 10781 11183
+ 10778 11184
+ 10777 11185
+ 1307 11186
+ 112 11187
= 11188 1
+ 17 11180
+ 64 11190
+ 112 11186
+ 1307 11192
= 11193 10793
= 11192 1
+ 17 11179
+ 10755 11196
+ 112 11185
+ 10777 11198
= 11199 10800
= 11198 1
+ 17 11178
+ 10757 11202
+ 112 11184
+ 10778 11204
= 11205 10807
= 11204 1
+ 10759 10818
+ 112 11183
+ 10781 11209
= 11210 10814
refl 11208
law 11212
subst 11211 10818 10761 10823 11213
+ 112 10814
+ 10781 113
= 11215 11216
spec 5680 10759 5681
spec 11217 10817 11218
subst 11207 11208 10762 11214 11219
refl 11203
law 11221
subst 11206 11202 10762 11220 11222
+ 112 10807
+ 10778 113
= 11224 11225
spec 5680 10757 5681
spec 11226 11178 11227
subst 11201 11203 10763 11223 11228
refl 11197
law 11230
subst 11200 11196 10763 11229 11231
+ 112 10800
+ 10777 113
= 11233 11234
spec 5680 10755 5681
spec 11235 11179 11236
subst 11195 11197 10764 11232 11237
refl 11191
law 11239
subst 11194 11190 10764 11238 11240
+ 112 10793
+ 1307 113
= 11242 11243
spec 5680 64 5681
spec 11244 11180 11245
subst 11189 11191 10765 11241 11246
= 10753 113
= 10752 1
+ 1 798
+ 51 11250
* 11251 10817
+ 5 452
+ 51 11253
* 11254 11183
= 11255 1
+ 10755 10935
+ 64 11257
+ 10817 11258
+ 10777 10937
+ 1307 11260
+ 11183 11261
= 11262 1
+ 10759 10756
+ 10757 11264
+ 10755 11265
+ 64 11266
+ 5 11267
+ 10781 3606
+ 10778 11269
+ 10777 11270
+ 1307 11271
+ 17 11272
= 11273 1
+ 5 11266
+ 64 11275
+ 17 11271
+ 1307 11277
= 11278 10793
= 11277 1
+ 5 11265
+ 10755 11281
+ 17 11270
+ 10777 11283
= 11284 10800
= 11283 1
+ 5 11264
+ 10757 11287
+ 17 11269
+ 10778 11289
= 11290 10807
+ 17 10814
+ 10781 25
= 11292 11293
spec 10385 10759 10386
spec 11294 10756 11295
refl 11288
law 11297
subst 11291 11287 11178 11296 11298
+ 17 10807
+ 10778 25
= 11300 11301
spec 10385 10757 10386
spec 11302 11264 11303
subst 11286 11288 11179 11299 11304
refl 11282
law 11306
subst 11285 11281 11179 11305 11307
+ 17 10800
+ 10777 25
= 11309 11310
spec 10385 10755 10386
spec 11311 11265 11312
subst 11280 11282 11180 11308 11313
refl 11276
law 11315
subst 11279 11275 11180 11314 11316
+ 17 10793
+ 1307 25
= 11318 11319
spec 10385 64 10386
spec 11320 11266 11321
subst 11274 11276 11181 11317 11322
+ 10756 11258
+ 5 11324
+ 3606 11261
+ 17 11326
= 11327 25
= 11326 1
+ 10756 11257
+ 64 11330
+ 3606 11260
+ 1307 11332
= 11333 10793
= 11332 1
+ 10756 10935
+ 10755 11336
+ 3606 10937
+ 10777 11338
= 11339 10800
= 11338 1
+ 10756 10759
+ 10757 11342
+ 3606 10781
+ 10778 11344
= 11345 10807
spec 10831 10759 10832
refl 11343
law 11348
subst 11346 11342 11264 11347 11349
+ 3606 10807
+ 10778 10829
= 11351 11352
+ 9973 8
+ 9973 1
+ 5 11355
= 11354 11356
all 11357
spec 34 10756 1788
spec 11358 10757 11359
spec 11353 10759 11360
subst 11341 11343 11265 11350 11361
refl 11337
law 11363
subst 11340 11336 11265 11362 11364
+ 3606 10800
+ 10777 10829
= 11366 11367
spec 11358 10755 11359
spec 11368 10935 11369
subst 11335 11337 11266 11365 11370
refl 11331
law 11372
subst 11334 11330 11266 11371 11373
+ 3606 10793
+ 1307 10829
= 11375 11376
spec 11358 64 11359
spec 11377 11257 11378
subst 11329 11331 11267 11374 11379
refl 11325
law 11381
subst 11328 11324 11267 11380 11382
+ 11183 1
+ 17 10829
= 11384 11385
spec 10046 10756 10047
spec 11386 11258 11387
subst 11263 11325 11268 11383 11388
subst 11263 11268 11181 11323 11389
* 51 10817
* 11250 10817
+ 11391 11392
* 51 11183
* 11253 11183
+ 11394 11395
= 11396 1
+ 10817 11392
+ 11183 11395
= 11399 11384
= 11395 1
+ 10755 10759
+ 11136 11402
+ 10777 10781
+ 11138 11404
= 11405 1
+ 10757 11402
+ 64 11407
+ 10778 11404
+ 1307 11409
= 11410 10793
+ 10778 10800
+ 10777 10807
= 11412 11413
+ 10867 1
+ 5 11415
= 10870 11416
all 11417
spec 34 10757 1788
spec 11418 10755 11419
spec 11414 10759 11420
refl 11408
law 11422
subst 11411 11407 11257 11421 11423
spec 11141 11402 11142
subst 11406 11408 11258 11424 11425
* 798 10817
+ 11146 11427
* 5 11183
* 452 11183
+ 11429 11430
= 11431 1
+ 11136 11427
+ 11138 11430
= 11434 11139
= 11430 1
* 798 5
* 798 10756
+ 11437 11438
* 452 17
* 452 3606
+ 11440 11441
= 11442 1
+ 10755 11438
+ 10777 11441
= 11445 10800
= 11441 1
* 112 10756
* 1 11448
* 127 3606
* 5 11450
= 11451 59
= 11450 1
* 934 112
* 5246 127
= 11455 5548
refl 11454
law 11457
subst 11456 934 10756 11155 11458
= 1 11455
* 5246 1
* 127 882
= 11461 11462
spec 5563 17 5564
spec 11463 112 11464
subst 11460 11454 11448 11465 11458
subst 11453 11454 10990 11459 11466
subst 11453 10990 10758 11001 11467
refl 11449
law 11469
subst 11452 11448 10758 11468 11470
spec 5543 10756 5545
subst 11447 11449 10759 11471 11472
refl 11444
law 11474
subst 11446 11438 10759 11473 11475
+ 1 11441
= 11442 11477
= 11440 1
* 1 148
* 5 146
= 11481 59
spec 5549 5 5550
refl 11480
law 11484
subst 11482 148 355 11483 11485
spec 5543 5 5545
subst 11479 11480 10755 11486 11487
refl 11439
law 11489
subst 11478 11437 10755 11488 11490
subst 11443 11444 11402 11476 11491
* 452 25
+ 11440 5541
= 11493 11494
* 6851 8
* 6851 5
* 6851 1
+ 11497 11498
= 11496 11499
all 11500
spec 74 798 1788
spec 11501 5 11502
spec 11495 10756 11503
subst 11436 11439 11402 11492 11504
refl 11433
law 11506
subst 11435 11427 11402 11505 11507
+ 1 11430
= 11431 11509
refl 11428
law 11511
subst 11510 11146 11136 11151 11512
subst 11432 11433 11403 11508 11513
* 11253 1
+ 59 5541
= 11515 11516
spec 79 798 10216
spec 11517 10817 11518
subst 11401 11428 11403 11514 11519
subst 11401 11403 11258 11426 11520
refl 11398
law 11522
subst 11400 11392 11258 11521 11523
+ 1 11395
= 11396 11525
= 11394 1
* 51 10756
+ 218 11528
* 51 3606
+ 7409 11530
= 11531 1
+ 5 11528
+ 17 11530
= 11534 25
spec 56 10756 1788
refl 11533
law 11537
subst 11535 11528 10756 11536 11538
+ 1 11530
= 11531 11540
spec 56 5 1788
refl 11529
law 11543
subst 11541 218 5 11542 11544
subst 11532 11533 10817 11539 11545
* 51 25
+ 7409 55
= 11547 11548
* 51 8
+ 218 55
= 11550 11551
all 11552
spec 74 51 1788
spec 11553 5 11554
spec 11549 10756 11555
subst 11527 11529 10817 11546 11556
refl 11393
law 11558
subst 11526 11391 10817 11557 11559
subst 11397 11398 11259 11524 11560
* 11254 1
+ 55 11515
= 11562 11563
spec 10305 11250 10306
spec 11564 10817 11565
subst 11256 11393 11259 11561 11566
subst 11256 11259 11181 11390 11567
* 11251 1020
* 11254 10751
= 11570 11562
refl 11569
law 11572
subst 11571 1020 10817 11159 11573
* 1 10751
= 10752 11575
= 422 1
+ 11250 51
+ 11253 51
= 11579 1
+ 51 798
+ 1 11581
+ 5 304
+ 51 8
= 11583 11584
spec 34 1 1788
spec 33 51 11586
spec 11585 798 11587
+ 798 51
+ 1 11589
+ 452 51
+ 5 11591
= 11592 8
+ 1 452
= 6846 11594
spec 15 798 1788
spec 11595 51 11596
refl 11590
law 11598
subst 11593 11589 11581 11597 11599
+ 11253 1
+ 5 6846
= 11601 11602
spec 22 798 10088
spec 11603 51 11604
subst 11580 11590 11582 11600 11605
subst 11580 11582 11251 11588 11606
s 11250
= 1 11579
+ 11250 0
s 11610
+ 11253 0
s 11612
= 11613 193
add0 11250
law 11615
refl 11611
law 11617
subst 11614 11610 11250 11616 11618
addS 11250 0
law 11620
subst 11580 11611 11608 11619 11621
refl 11578
law 11623
subst 11609 11578 11608 11622 11624
= 422 193
= 421 1
* 5616 1
* 5672 5
= 11629 1
+ 55 882
+ 218 4814
= 11632 1
+ 1 882
+ 5 4814
= 11635 8
refl 11634
law 11637
subst 11636 882 798 5551 11638
+ 1 4814
= 11632 11640
refl 11631
law 11642
subst 11641 55 1 4201 11643
subst 11633 11634 11250 11639 11644
* 5672 1
+ 55 4739
= 11646 11647
spec 10305 112 10306
spec 11648 1 11649
subst 11630 11631 11250 11645 11650
= 421 64
refl 616
law 11653
subst 11652 329 5616 11129 11654
subst 11627 11628 11250 11651 11655
refl 1019
law 11657
subst 11626 616 11250 11656 11658
subst 11577 11608 11578 11625 11659
subst 11577 11578 11251 11607 11660
refl 1021
law 11662
subst 11576 1019 11251 11661 11663
subst 11249 11569 11252 11574 11664
subst 11249 11252 11181 11568 11665
refl 1022
law 11667
subst 11248 1021 11181 11666 11668
subst 10754 11182 10765 11247 11669
subst 10754 10765 1026 11177 11670
gen 11671
gen 11672
gen 11673
gen 11674
mp 1031 10750 11675
intro 11676
imp 1000 9501
all 11678
imp 11679 89
all 11680
imp 11681 89
imp 204 11682
all 11683
spec 11683 1 1788
mp 92 11685 2896
intro 11686
imp 628 9501
all 11688
imp 11689 89
all 11690
imp 11691 89
imp 292 11692
imp 11683 11693
all 11694
= 7 0
imp 11696 89
all 11697
imp 11698 89
imp 11699 1009
all 11700
imp 11701 89
all 11702
imp 11703 89
imp 97 11704
ind 11683
* 6 112
s 11707
* 11708 1
* 238 0
s 11710
= 11709 11711
imp 11712 89
all 11713
imp 11714 89
imp 11699 11715
all 11716
spec 11702 0 1788
spec 181 1 1788
imp 97 186
imp 236 11720
imp 108 2390
imp 1665 11722
all 11723
spec 125 193 1788
spec 11724 0 11725
spec 11721 1 11726
mp 11699 11727 1788
mp 97 11728 4420
mp 180 11719 11729
intro 11730
dne 11731
intro 11732
gen 11733
mp 11717 11718 11734
intro 11735
intro 11736
mp 11705 11706 11737
spec 9437 5 9438
mp 102 11739 9440
mp 292 11740 1788
mp 204 1788 11741
= 7 420
imp 11743 89
all 11744
imp 11745 89
* 8931 17
s 11747
= 9511 11748
imp 11749 89
all 11750
imp 11751 89
imp 11746 11752
all 11753
imp 11754 89
all 11755
imp 11756 89
* 961 5
= 11758 9717
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
* 1071 5
= 11765 9729
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 2426 11772
imp 9659 11773
imp 8929 11774
imp 1487 11775
imp 2094 8975
imp 308 11777
all 11778
* 1148 5
s 9755
= 11780 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 292 11788
imp 3668 11789
imp 11779 11790
imp 2998 11791
all 11792
= 59 400
imp 11794 89
all 11795
imp 11796 89
imp 562 11797
imp 308 11798
all 11799
* 1180 5
* 8219 1
s 11802
= 11801 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 292 11810
imp 956 11811
imp 11800 11812
imp 3076 11813
all 11814
all 11815
spec 977 112 1788
spec 11816 17 11817
spec 11793 17 11818
spec 11776 5 11819
mp 945 11820 1788
mp 952 11821 1788
spec 92 17 1788
mp 2883 11822 11823
mp 1201 11824 1788
= 7 531
imp 11826 89
all 11827
imp 11828 89
* 9860 17
s 11830
= 9888 11831
imp 11832 89
all 11833
imp 11834 89
imp 11829 11835
all 11836
imp 11837 89
all 11838
imp 11839 89
= 7 748
imp 11841 89
all 11842
imp 11843 89
* 9187 1
* 9218 17
s 11846
= 11845 11847
imp 11848 89
all 11849
imp 11850 89
imp 11844 11851
all 11852
imp 11853 89
all 11854
imp 11855 89
* 127 11831
+ 11857 17
* 9860 11858
s 11859
= 9888 11860
imp 11861 89
all 11862
imp 11863 89
imp 11829 11864
all 11865
* 17 9717
+ 11867 1
spec 11854 11868 1788
* 1180 1
= 11870 5
imp 11871 89
all 11872
imp 11873 89
s 9965
* 9565 11875
* 112 11875
+ 11877 5
* 8931 11878
s 11879
= 1 11860
* 9860 1
s 11882
* 127 11883
+ 11884 1
* 9860 11885
s 11886
* 9862 11883
= 11887 11888
* 9218 1
s 11890
* 5 11891
+ 11892 1
* 9218 11893
s 11894
* 9218 5
s 11896
* 11897 11891
= 11895 11898
all 11899
spec 988 8931 1788
spec 11900 112 11901
spec 11889 5 11902
refl 11880
law 11904
subst 11881 11880 11876 11903 11905
= 1 127
imp 11907 89
* 9862 11831
= 9888 11909
imp 11910 89
all 11911
imp 11912 89
* 9218 252
s 11914
= 11870 11915
imp 11916 89
all 11917
imp 11918 89
* 11915 5
= 11870 11920
imp 11921 89
all 11922
imp 11923 89
imp 11919 11924
= 9812 17
imp 11926 89
all 11927
imp 11928 89
= 9812 69
imp 11930 89
all 11931
imp 11932 89
imp 11929 11933
all 11934
* 193 395
s 11936
spec 893 11937 1788
spec 11935 9565 11938
spec 11925 11875 11939
= 11845 11915
imp 11941 89
all 11942
imp 11943 89
imp 4293 11944
spec 11945 1 1788
spec 210 1 1788
spec 209 127 11947
spec 896 1 1788
spec 895 127 11949
mp 11829 11950 1788
mp 1556 11948 11951
mp 11908 11952 1788
mp 3467 11946 11953
mp 9892 11940 11954
mp 11913 1788 11955
intro 11956
* 9218 112
s 11958
* 11915 11959
= 11845 11960
imp 11961 89
all 11962
imp 11963 89
subst 3475 1 127 1788 3520
* 748 400
s 11966
* 11967 1
= 11968 5
imp 11969 89
all 11970
imp 11971 89
* 11875 9565
= 1 11909
* 9862 1
* 1 9862
= 11975 11976
spec 66 9565 1788
spec 11977 11875 11978
refl 11876
law 11980
subst 11974 11876 11973 11979 11981
* 8189 1
= 11983 11831
imp 11984 89
all 11985
imp 11986 89
= 11968 11959
imp 11988 89
all 11989
imp 11990 89
* 11959 5
= 11968 11992
imp 11993 89
all 11994
imp 11995 89
imp 11991 11996
* 3009 511
s 11998
* 11999 1
= 12000 17
imp 12001 89
all 12002
imp 12003 89
= 12000 69
imp 12005 89
all 12006
imp 12007 89
imp 12004 12008
all 12009
spec 893 8160 1788
spec 12010 11875 12011
spec 11997 9565 12012
* 8160 17
= 12014 11875
spec 11985 17 1788
mp 12015 12016 1788
intro 12017
mp 11987 12013 12018
subst 11972 11973 11876 11982 12019
subst 11964 127 1 11965 12020
mp 11913 1788 12021
intro 12022
mp 11908 11957 12023
intro 12024
dne 12025
subst 11874 11876 11880 11906 12026
intro 12027
gen 12028
mp 11866 11869 12029
intro 12030
mp 11856 1788 12031
intro 12032
gen 12033
mp 11761 1788 12034
intro 12035
dne 12036
mp 11840 1788 12037
intro 12038
gen 12039
mp 11764 11825 12040
intro 12041
dne 12042
mp 11757 1788 12043
intro 12044
gen 12045
mp 11681 11742 12046
intro 12047
dne 12048
intro 12049
intro 12050
gen 12051
mp 11695 11738 12052
mp 11684 11687 12053
intro 12054
intro 12055
gen 12056
gen 12057
mp 1018 11677 12058
intro 12059
s 148
* 17 12061
+ 12062 5
* 112 12063
s 12064
= 12065 1
* 5 1766
* 1 12067
+ 2795 1307
+ 12068 12069
+ 51 12070
s 934
* 12072 12061
= 1 12073
= 12073 1
+ 51 1307
+ 51 2795
* 12076 12077
+ 51 10756
+ 51 355
* 12079 12080
= 12081 1
+ 12068 1307
+ 12077 12083
* 5 10758
+ 12085 10756
+ 12080 12086
= 12087 1
+ 2795 12083
+ 51 12089
+ 355 12086
+ 51 12091
= 12092 304
+ 12085 1
+ 355 12094
+ 12085 2771
= 12095 12096
+ 2776 8
+ 5 2781
= 12098 12099
all 12100
spec 34 2795 1788
spec 12101 12068 12102
spec 12097 1307 12103
refl 12090
law 12105
subst 12093 12089 12070 12104 12106
+ 12080 1
+ 51 2771
= 12108 12109
+ 10301 1
= 12111 11584
all 12112
spec 23 51 1788
spec 12113 2795 12114
spec 12110 12083 12115
subst 12088 12090 12071 12107 12116
* 51 12077
* 1307 12077
+ 12118 12119
* 51 12080
* 10756 12080
+ 12121 12122
= 12123 1
+ 12077 12119
+ 12080 12122
= 12126 12108
= 12122 1
+ 1307 12068
+ 10756 1
+ 1 10756
= 12130 12131
spec 15 1307 1788
spec 12132 12068 12133
* 1307 2795
+ 11059 12135
* 10756 51
* 10756 355
+ 12137 12138
= 12139 1
+ 1307 12135
+ 10756 12138
= 12142 12130
= 12138 1
* 1 1766
* 5 12145
* 5 1702
* 17 12147
= 12148 1
* 64 1766
spec 11068 1766 11069
* 59 1766
* 69 1702
* 1 1702
= 12153 12154
= 70 2795
spec 66 5 1788
spec 12156 1 12157
refl 12152
law 12159
subst 12155 59 64 12158 12160
= 1 12153
* 148 1
* 112 59
= 12163 12164
all 12165
spec 86 5 1788
spec 12166 1 12167
spec 84 1766 12168
subst 12162 12152 12146 12169 12160
subst 12149 12152 12150 12161 12170
subst 12149 12150 12068 12151 12171
* 17 2795
* 5 12173
* 112 355
* 17 12175
= 12176 70
= 12175 1
* 2795 17
* 355 1
* 5 882
= 12180 12181
spec 85 17 5544
spec 12182 17 12183
* 70 17
* 148 112
= 12186 798
= 882 798
spec 66 17 1788
spec 12188 1 12189
refl 12185
law 12191
subst 12187 70 2795 12190 12192
= 1 12186
spec 10998 1 10999
spec 12165 17 12195
subst 12194 12185 12173 12196 12192
subst 12178 12185 12179 12193 12197
subst 12178 12179 12145 12184 12198
refl 12174
law 12200
subst 12177 12173 12145 12199 12201
* 17 882
= 11086 12203
spec 12166 17 12167
spec 12204 2795 12205
subst 12144 12174 12146 12202 12206
subst 12144 12146 12068 12172 12207
refl 12141
law 12209
subst 12143 12135 12068 12208 12210
+ 1 12138
= 12139 12212
spec 53 1307 1788
refl 12136
law 12215
subst 12213 11059 1307 12214 12216
subst 12140 12141 12129 12211 12217
* 10756 304
+ 12137 11086
= 12219 12220
* 3606 8
* 3606 5
+ 12223 10995
= 12222 12224
all 12225
spec 74 1307 1788
spec 12226 51 12227
spec 12221 2795 12228
subst 12128 12136 12129 12218 12229
subst 12128 12129 12083 12134 12230
refl 12125
law 12232
subst 12127 12119 12083 12231 12233
+ 1 12122
= 12123 12235
= 12121 1
* 51 51
* 51 2795
+ 12238 12239
* 51 355
+ 12238 12241
= 12242 1
+ 51 12239
+ 51 12241
= 12245 304
spec 56 2795 1788
refl 12244
law 12248
subst 12246 12239 2795 12247 12249
+ 1 12241
= 12242 12251
spec 56 51 1788
refl 12240
law 12254
subst 12252 12238 51 12253 12255
subst 12243 12244 12077 12250 12256
* 51 304
+ 12238 55
= 12258 12259
spec 11553 51 11554
spec 12260 2795 12261
subst 12237 12240 12077 12257 12262
refl 12120
law 12264
subst 12236 12118 12077 12263 12265
subst 12124 12125 12084 12234 12266
* 12079 1
+ 55 11086
= 12268 12269
spec 10305 1307 10306
spec 12270 12077 12271
subst 12082 12120 12084 12267 12272
subst 12082 12084 12071 12117 12273
* 12076 979
* 12079 12061
= 12276 12268
= 12061 1
+ 2795 51
+ 1 355
= 2771 12280
spec 15 2795 1788
spec 12281 51 12282
s 2795
+ 355 51
= 1 12285
= 12285 1
+ 2795 0
s 12288
+ 355 0
s 12290
= 12291 193
add0 2795
law 12293
refl 12289
law 12295
subst 12292 12288 2795 12294 12296
addS 2795 0
law 12298
subst 12287 12289 12284 12297 12299
refl 12279
law 12301
subst 12286 12279 12284 12300 12302
= 12061 193
refl 979
law 12305
subst 12304 70 2795 12190 12306
subst 12278 12284 12279 12303 12307
subst 12278 12279 12077 12283 12308
refl 12275
law 12310
subst 12277 979 12077 12309 12311
* 1 12061
= 12073 12313
= 12072 1
+ 1307 51
spec 12132 51 12133
s 1307
+ 10756 51
= 1 12319
= 12319 1
+ 1307 0
s 12322
+ 10756 0
s 12324
= 12325 193
add0 1307
law 12327
refl 12323
law 12329
subst 12326 12322 1307 12328 12330
addS 1307 0
law 12332
subst 12321 12323 12318 12331 12333
refl 12316
law 12335
subst 12320 12316 12318 12334 12336
= 12072 193
spec 12188 5 12189
refl 984
law 12340
subst 12338 69 1307 12339 12341
subst 12315 12318 12316 12337 12342
subst 12315 12316 12076 12317 12343
refl 985
law 12345
subst 12314 984 12076 12344 12346
subst 12075 12275 12078 12312 12347
subst 12075 12078 12071 12274 12348
subst 12074 985 12071 12349 12346
+ 12070 51
+ 355 10756
+ 12085 12352
+ 12353 51
= 12354 1
+ 51 12069
+ 12068 12356
+ 12085 304
+ 51 12094
= 12358 12359
* 17 10780
+ 12361 8
+ 12361 1
+ 5 12363
= 12362 12364
all 12365
spec 34 12068 1788
spec 12366 51 12367
spec 12360 12069 12368
+ 12069 51
+ 12068 12370
+ 12352 51
+ 12085 12372
= 12373 12094
= 12372 1
+ 2795 12076
+ 355 304
= 12377 12109
spec 12101 51 12102
spec 12378 1307 12379
+ 2795 12316
+ 355 12319
= 12382 2771
refl 12381
law 12384
subst 12383 12316 12076 12317 12385
+ 12352 1
+ 355 12130
= 12387 12388
+ 2776 5
+ 12390 1
= 12391 12098
all 12392
spec 23 2795 1788
spec 12393 1307 12394
spec 12389 51 12395
subst 12375 12381 12376 12386 12396
subst 12375 12376 12356 12380 12397
refl 12371
law 12399
subst 12374 12370 12356 12398 12400
+ 12353 1
+ 12085 12387
= 12402 12403
+ 12361 5
+ 12405 1
= 12406 12362
all 12407
spec 23 12068 1788
spec 12408 12069 12409
spec 12404 51 12410
subst 12355 12371 12357 12401 12411
subst 12355 12357 12071 12369 12412
s 12070
= 1 12354
+ 12070 0
s 12416
+ 12353 0
s 12418
= 12419 193
add0 12070
law 12421
refl 12417
law 12423
subst 12420 12416 12070 12422 12424
addS 12070 0
law 12426
subst 12355 12417 12414 12425 12427
refl 12351
law 12429
subst 12415 12351 12414 12428 12430
= 12065 193
= 12064 1
* 1 1307
+ 12434 5
+ 1 12435
* 17 12436
* 5 10756
+ 12438 17
+ 5 12439
* 112 12440
= 12441 1
* 17 12435
+ 70 12443
* 112 12439
+ 148 12445
= 12446 1
+ 2795 12443
+ 355 12445
= 12449 2771
= 12445 1
* 17 12434
+ 12452 69
* 112 12438
+ 12454 934
= 12455 1
+ 12068 69
+ 12085 934
= 12458 12094
refl 12457
law 12460
subst 12459 69 1307 12339 12461
+ 1 934
= 12455 12463
= 12454 1
* 17 1307
* 1 12466
* 5 11448
= 12468 59
= 11448 1
* 1307 17
spec 12204 17 12205
* 69 17
= 11454 798
refl 12473
law 12475
subst 12474 69 1307 12339 12476
= 1 11454
* 934 1
* 112 70
= 12479 12480
spec 10998 5 10999
spec 12481 17 12482
subst 12478 12473 12466 12483 12476
subst 12470 12473 12471 12477 12484
subst 12470 12471 12067 12472 12485
refl 12467
law 12487
subst 12469 12466 12067 12486 12488
* 2795 1307
spec 12182 1307 12183
* 70 1307
* 148 10756
= 12493 10757
refl 12492
law 12495
subst 12494 70 2795 12190 12496
= 1 12493
spec 12165 1307 12195
subst 12498 12492 12452 12499 12496
subst 12465 12492 12490 12497 12500
subst 12465 12490 12467 12491 12501
subst 12465 12467 12068 12489 12502
refl 12453
law 12504
subst 12464 12452 12068 12503 12505
subst 12456 12457 12083 12462 12506
+ 12438 1
* 112 12508
+ 12454 882
= 12509 12510
spec 10968 12434 10969
spec 12511 5 12512
subst 12451 12453 12083 12507 12513
refl 12448
law 12515
subst 12450 12443 12083 12514 12516
+ 1 12445
= 12446 12518
refl 12444
law 12520
subst 12519 70 2795 12190 12521
subst 12447 12448 12089 12517 12522
spec 10968 1 10969
spec 10154 12435 12524
subst 12442 12444 12089 12523 12525
subst 12442 12089 12070 12104 12526
= 12064 882
= 12063 1
+ 12435 1
+ 12439 5
= 12531 1
+ 12434 13
+ 12438 8
+ 5 12508
= 12534 12535
* 17 3606
+ 12537 8
+ 12537 1
+ 5 12539
= 12538 12540
all 12541
spec 34 12434 1788
spec 12542 1 12543
spec 12536 5 12544
+ 12434 8
+ 12438 18
= 12547 12508
refl 12546
law 12549
subst 12548 8 13 10343 12550
+ 12439 1
+ 12438 25
= 12552 12553
+ 12537 5
+ 12555 1
= 12556 12538
all 12557
spec 23 12434 1788
spec 12558 5 12559
spec 12554 1 12560
subst 12532 12546 12533 12551 12561
subst 12532 12533 12436 12545 12562
= 12063 13
= 12062 1
* 5 12077
* 17 12080
= 12567 1
+ 5 12434
spec 9474 12434 9475
* 5 2795
+ 2846 12571
* 17 355
+ 2856 12573
= 12574 1
+ 5 12571
+ 17 12573
= 12577 25
= 12573 1
* 64 17
spec 11068 17 11069
* 59 17
* 69 112
= 12583 798
refl 12582
law 12585
subst 12584 59 64 12158 12586
= 1 12583
spec 84 17 12168
subst 12588 12582 12571 12589 12586
subst 12579 12582 12580 12587 12590
subst 12579 12580 12434 12581 12591
refl 12576
law 12593
subst 12578 12571 12434 12592 12594
+ 1 12573
= 12574 12596
refl 12572
law 12598
subst 12597 2846 5 5325 12599
subst 12575 12576 12569 12595 12600
spec 10170 2795 10171
subst 12568 12572 12569 12601 12602
subst 12568 12569 12435 12570 12603
= 12062 70
refl 980
law 12606
subst 12605 979 12077 12309 12607
subst 12565 12566 12435 12604 12608
refl 981
law 12610
subst 12564 980 12435 12609 12611
subst 12529 12530 12436 12563 12612
refl 982
law 12614
subst 12528 981 12436 12613 12615
subst 12433 12437 12070 12527 12616
refl 983
law 12618
subst 12432 982 12070 12617 12619
subst 12066 12414 12351 12431 12620
subst 12066 12351 12071 12413 12621
subst 12066 12071 985 12350 12622
gen 12623
gen 12624
gen 12625
mp 989 12060 12626
intro 12627
* 7510 5
* 8160 1
s 12630
= 12629 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
= 58 252
imp 12639 89
all 12640
spec 8928 193 1788
spec 483 1 1788
mp 483 12642 12643
imp 1117 186
imp 8793 12645
spec 11724 17 11725
spec 12646 112 12647
+ 193 5
= 12649 17
spec 998 5 1788
+ 6 17
= 12652 1
+ 51 13
+ 168 5
= 1 12655
= 12655 1
+ 5614 5
= 12658 1
+ 51 18
= 12660 304
refl 11584
law 12662
subst 12661 8 13 10343 12663
+ 5614 1
+ 51 25
= 12665 12666
spec 12113 5 12114
spec 12667 1 12668
subst 12659 11584 12654 12664 12669
= 12655 13
= 168 1
+ 5 51
spec 9474 51 9475
= 1 5642
= 5642 1
+ 5 0
s 12677
= 5650 193
add0 5
law 12680
refl 12678
law 12682
subst 12679 12677 5 12681 12683
addS 5 0
law 12685
subst 12676 12678 6 12684 12686
refl 12673
law 12688
subst 12675 12673 6 12687 12689
subst 12672 12673 10301 12674 12690
refl 7
law 12692
subst 12671 6 10301 12691 12693
subst 12657 12111 12654 12670 12694
subst 12656 7 12654 12695 12693
+ 304 5
spec 12113 1 12114
spec 12112 5 12698
= 12652 42
= 6 1
+ 1 51
spec 15 1 1788
spec 14 51 12703
= 1 12673
= 12673 1
+ 1 0
s 12707
= 12678 193
add0 1
law 12710
refl 12708
law 12712
subst 12709 12707 1 12711 12713
addS 1 0
law 12715
subst 12706 12708 193 12714 12716
refl 12702
law 12718
subst 12705 12702 193 12717 12719
subst 12701 12702 304 12704 12720
refl 12649
law 12722
subst 12700 193 304 12721 12723
subst 12653 12697 12654 12699 12724
subst 12653 12654 7 12696 12725
subst 12653 7 17 1788 12726
mp 12650 12651 12727
intro 12728
mp 1000 12648 12729
mp 3660 12730 1788
mp 2426 12644 12731
* 9069 5
s 11983
= 12733 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
* 7510 1
* 7509 7509
* 7509 12743
s 12744
= 12742 12745
imp 12746 89
all 12747
= 304 7509
imp 12749 89
all 12750
imp 12751 89
spec 932 957 1788
= 304 421
imp 12754 89
all 12755
imp 12756 89
imp 308 12757
imp 9663 12758
spec 816 168 1788
spec 12759 252 12760
mp 6711 12761 9694
mp 2998 12762 1788
mp 12752 12753 12763
* 531 400
s 12765
* 12766 5
s 11968
= 12767 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
* 420 17
* 420 9068
* 12776 12777
+ 12778 5
* 9069 12779
= 12780 12734
imp 12781 89
all 12782
imp 12783 89
* 329 7509
* 4339 12785
+ 12786 1
spec 12773 12787 1788
* 7510 12787
* 8160 12786
s 12790
= 12789 12791
spec 12782 12786 1788
= 12780 1
* 7510 12786
+ 12795 12742
* 9069 12778
+ 12797 12733
= 12798 1
+ 12795 12745
* 9068 9068
* 9068 12801
s 12802
+ 12797 12803
= 12804 1
* 1070 12786
s 12806
+ 12795 12807
* 8073 12778
s 12809
+ 12797 12810
= 12811 1
+ 7510 1070
* 12813 12786
s 12814
+ 9069 8073
* 12816 12778
s 12817
* 1 12778
s 12819
= 12818 12820
= 1 8189
= 8189 1
+ 329 168
* 12824 395
s 12825
+ 420 329
* 12827 309
s 12828
= 12829 1
+ 7509 1070
s 12831
= 1 12816
+ 9069 1
+ 9068 1
s 12835
= 12834 12836
spec 11 7509 1788
spec 12837 1070 12838
refl 12813
law 12840
subst 12833 12813 12832 12839 12841
= 12829 193
* 12827 1
+ 600 616
= 12844 12845
+ 531 5
* 12847 1
* 531 1
+ 12849 59
= 12848 12850
all 12851
spec 80 329 1788
spec 12852 168 12853
spec 12846 395 12854
refl 12826
law 12856
subst 12843 12825 12831 12855 12857
subst 12830 12832 12813 12842 12858
s 5434
= 8189 12860
+ 329 17
s 12862
= 1 12827
addS 329 17
law 12865
refl 12824
law 12867
subst 12864 12824 12863 12866 12868
= 531 193
+ 420 112
= 1 12871
refl 12862
law 12873
subst 12872 12862 127 1788 12874
refl 420
law 12876
subst 12870 127 12862 12875 12877
subst 10312 12863 12824 12869 12878
refl 8160
law 12880
subst 12861 420 12824 12879 12881
subst 12823 12826 12813 12859 12882
subst 12822 8160 12813 12883 12881
refl 12815
law 12885
subst 12821 12813 8160 12884 12886
+ 12795 12806
s 12888
+ 12797 12809
s 12890
= 12891 193
= 1 12817
* 12816 1
* 9069 1
* 8073 1
+ 12895 12896
= 12894 12897
+ 12766 5
* 12899 1
* 12766 1
+ 12901 59
= 12900 12902
all 12903
spec 80 7510 1788
spec 12904 1070 12905
spec 12898 12786 12906
refl 12814
law 12908
subst 12893 12814 12888 12907 12909
refl 12889
law 12911
subst 12892 12888 12814 12910 12912
addS 12795 12806
law 12914
subst 12812 12889 12815 12913 12915
subst 12812 12815 12791 12887 12916
+ 12797 193
= 12804 12918
= 1 12809
= 12809 1
* 168 4339
* 395 12785
* 12922 12923
* 309 12777
* 1 12925
= 12926 12802
* 329 12776
= 1 12928
= 12928 1
* 168 5
* 329 12931
* 329 17
* 420 12933
= 12934 600
refl 12932
law 12936
subst 12935 12931 395 1788 12937
+ 12438 355
+ 1307 12939
+ 5 12940
= 1 12934
= 12934 1
+ 5 1307
* 5616 12944
* 5672 10760
= 12946 1
+ 12944 12939
+ 10760 1
+ 17 12130
= 12949 12950
spec 10046 1307 10047
spec 12951 12939 12952
* 51 12944
* 112 12944
+ 12954 12955
* 51 10760
* 127 10760
+ 12957 12958
= 12959 1
+ 12944 12955
+ 10760 12958
= 12962 12949
= 12958 1
+ 355 12438
+ 1 2776
= 2781 12966
spec 15 355 1788
spec 12967 12438 12968
* 112 1307
+ 148 12970
* 127 10756
+ 146 12972
= 12973 1
+ 355 12970
+ 2776 12972
= 12976 2781
= 12972 1
* 5 934
* 17 5246
= 12980 70
refl 12979
law 12982
subst 12981 934 10756 11155 12983
* 355 17
* 2776 1
* 17 4739
= 12986 12987
spec 12166 112 12167
spec 12988 17 12989
* 148 17
* 146 112
= 12992 798
refl 12991
law 12994
subst 12993 148 355 11483 12995
= 1 12992
* 146 1
* 127 70
= 12998 12999
spec 5563 5 5564
spec 13000 17 13001
subst 12997 12991 12970 13002 12995
subst 12978 12991 12985 12996 13003
subst 12978 12985 12979 12990 13004
subst 12978 12979 12438 12984 13005
refl 12975
law 13007
subst 12977 12970 12438 13006 13008
+ 1 12972
= 12973 13010
refl 12971
law 13012
subst 13011 148 355 11483 13013
subst 12974 12975 12965 13009 13014
* 127 25
+ 146 4739
= 13016 13017
* 252 8
+ 5559 4744
= 13019 13020
all 13021
spec 74 112 1788
spec 13022 5 13023
spec 13018 1307 13024
subst 12964 12971 12965 13015 13025
subst 12964 12965 12939 12969 13026
refl 12961
law 13028
subst 12963 12955 12939 13027 13029
+ 1 12958
= 12959 13031
= 12957 1
* 51 1307
+ 218 13034
+ 7409 11528
= 13036 1
+ 5 13034
+ 17 11528
= 13039 25
spec 56 1307 1788
refl 13038
law 13042
subst 13040 13034 1307 13041 13043
+ 1 11528
= 13036 13045
refl 13035
law 13047
subst 13046 218 5 11542 13048
subst 13037 13038 12944 13044 13049
spec 11549 1307 11555
subst 13033 13035 12944 13050 13051
refl 12956
law 13053
subst 13032 12954 12944 13052 13054
subst 12960 12961 12948 13030 13055
spec 11648 12944 11649
subst 12947 12956 12948 13056 13057
subst 12947 12948 12941 12953 13058
* 5616 12931
* 5672 12933
= 13061 11646
= 12933 1
* 5614 5
* 5616 17
= 13065 1
+ 218 69
+ 7409 934
= 13068 1
+ 5 69
+ 17 934
= 13071 25
refl 13070
law 13073
subst 13072 69 1307 12339 13074
= 13068 12463
refl 13067
law 13077
subst 13076 218 5 11542 13078
subst 13069 13070 12944 13075 13079
= 11628 11631
spec 10305 17 10306
spec 13081 5 13082
subst 13066 13067 12944 13080 13083
= 12933 2795
refl 12931
law 13086
subst 13085 168 5614 5662 13087
subst 13063 13064 12944 13084 13088
refl 13060
law 13090
subst 13062 12931 12944 13089 13091
* 1 12933
= 12934 13093
subst 13094 329 5616 11129 12937
subst 12943 13060 12945 13092 13095
subst 12943 12945 12941 13059 13096
subst 12942 12932 12941 13097 12937
+ 5 355
* 5614 13099
+ 17 2776
* 5616 13101
= 13102 1
+ 1307 12438
+ 13099 13104
+ 10756 12537
+ 13101 13106
= 13107 1
+ 355 13104
+ 5 13109
+ 2776 13106
+ 17 13111
= 13112 25
= 13111 1
+ 1307 12965
+ 2776 12537
+ 10756 13116
= 13117 12130
refl 13115
law 13119
subst 13118 12965 12939 12969 13120
+ 2776 12130
+ 10756 2781
= 13122 13123
+ 1219 8
+ 5 2810
= 13125 13126
all 13127
spec 34 355 1788
spec 13128 1307 13129
spec 13124 12438 13130
subst 13114 13115 12940 13121 13131
refl 13110
law 13133
subst 13113 13109 12940 13132 13134
+ 13101 1
+ 17 2781
= 13136 13137
spec 10046 355 10047
spec 13138 13104 13139
subst 13108 13110 12941 13135 13140
* 51 13099
* 17 13099
+ 13142 13143
* 51 13101
* 112 13101
+ 13145 13146
= 13147 1
+ 13099 13143
+ 13101 13146
= 13150 13136
= 13146 1
+ 69 12573
* 112 2776
+ 934 13154
= 13155 1
+ 1307 12573
+ 10756 13154
= 13158 12130
= 13154 1
* 1307 112
spec 12204 112 12205
* 934 127
= 13163 5548
refl 12583
law 13165
subst 13164 69 1307 12339 13166
= 1 13163
spec 12481 112 12482
subst 13168 12583 12573 13169 13166
subst 13160 12583 13161 13167 13170
subst 13160 13161 12438 13162 13171
refl 13157
law 13173
subst 13159 12573 12438 13172 13174
+ 1 13154
= 13155 13176
refl 13153
law 13178
subst 13177 69 1307 12339 13179
subst 13156 13157 13104 13175 13180
* 112 25
+ 934 882
= 13182 13183
spec 10968 5 10969
spec 13184 355 13185
subst 13152 13153 13104 13181 13186
refl 13149
law 13188
subst 13151 13143 13104 13187 13189
+ 1 13146
= 13147 13191
= 13145 1
+ 218 12241
* 51 2776
+ 7409 13195
= 13196 1
+ 5 12241
+ 17 13195
= 13199 25
spec 56 355 1788
refl 13198
law 13202
subst 13200 12241 355 13201 13203
+ 1 13195
= 13196 13205
refl 13194
law 13207
subst 13206 218 5 11542 13208
subst 13197 13198 13099 13204 13209
spec 11549 355 11555
subst 13193 13194 13099 13210 13211
refl 13144
law 13213
subst 13192 13142 13099 13212 13214
subst 13148 13149 13105 13190 13215
spec 13081 13099 13082
subst 13103 13144 13105 13216 13217
subst 13103 13105 12941 13141 13218
* 5614 4339
* 5616 12776
= 13221 11628
= 12776 1
* 5616 5
* 5672 17
= 13225 1
+ 218 148
+ 7409 146
= 13228 1
+ 5 148
+ 17 146
= 13231 25
refl 13230
law 13233
subst 13232 148 355 11483 13234
+ 1 146
= 13228 13236
refl 13227
law 13238
subst 13237 218 5 11542 13239
subst 13229 13230 13099 13235 13240
spec 11648 5 11649
subst 13226 13227 13099 13241 13242
= 12776 2795
refl 4339
law 13245
subst 13244 329 5616 11129 13246
subst 13223 13224 13099 13243 13247
refl 13220
law 13249
subst 13222 4339 13099 13248 13250
* 1 12776
= 12928 13252
refl 12922
law 13254
subst 13253 168 5614 5662 13255
subst 12930 13220 13100 13251 13256
subst 12930 13100 12941 13219 13257
subst 12930 12941 12932 13098 13258
subst 12930 12932 7509 12938 13259
subst 12929 12922 7509 13260 13255
* 9068 1
= 13262 12802
= 1 12925
= 12925 1
* 395 329
* 13266 7509
* 309 420
* 13268 9068
* 1 9068
= 13269 13270
* 309 1
= 13272 5434
spec 66 395 1788
spec 13273 329 13274
refl 13267
law 13276
subst 13271 13266 7509 13275 13277
= 1 13269
* 13268 1
* 309 600
= 13280 13281
* 400 5
* 13283 1
* 400 59
= 13284 13285
all 13286
spec 86 395 1788
spec 13287 329 13288
spec 13282 7509 13289
subst 13279 13267 12923 13290 13277
subst 13265 13267 12743 13278 13291
refl 12923
law 13293
subst 13264 12923 12743 13292 13294
refl 12744
law 13296
subst 13263 12743 12923 13295 13297
subst 12927 7509 12922 13261 13298
* 12776 1
* 8073 13300
* 12928 13272
= 13301 13302
* 8119 59
* 400 1
* 421 13305
= 13304 13306
all 13307
* 531 17
* 13309 59
* 532 70
= 13310 13311
all 13312
all 13313
spec 940 168 1788
spec 13314 395 13315
spec 13308 4339 13316
spec 13303 12785 13317
subst 12921 12924 12744 13299 13318
refl 12806
law 13320
subst 12920 12806 12744 13319 13321
refl 12800
law 13323
subst 12919 12744 12806 13322 13324
subst 12805 12808 12791 12917 13325
+ 12797 1
= 12798 13327
refl 12796
law 13329
subst 13328 12742 12745 1788 13330
subst 12799 12800 12791 13326 13331
+ 12778 1
* 9069 13333
+ 12797 12895
= 13334 13335
* 12766 8
+ 12767 12901
= 13337 13338
all 13339
spec 74 7510 1788
spec 13340 12786 13341
spec 13336 1 13342
subst 12794 12796 12791 13332 13343
mp 12792 12793 13344
intro 13345
mp 12784 12788 13346
intro 13347
mp 12775 1788 13348
intro 13349
gen 13350
mp 12748 12764 13351
intro 13352
dne 13353
mp 12741 1788 13354
intro 13355
gen 13356
mp 12641 12732 13357
intro 13358
dne 13359
mp 12638 1788 13360
intro 13361
gen 13362
mp 291 1788 13363
intro 13364
dne 13365
intro 13366
intro 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
gen 13373
mp 978 12628 13374
intro 13375
* 5246 69
= 13377 1
* 112 83
* 112 69
* 127 13380
= 13381 1
* 112 11067
* 146 148
= 1 13384
spec 13000 70 13001
refl 936
law 13387
subst 13385 936 13383 13386 13388
= 13381 4739
= 13380 1
* 17 148
= 1 13392
= 13392 1
= 13392 70
refl 11067
law 13396
subst 13395 70 2795 12190 13397
subst 13394 12571 12434 12592 13398
subst 13393 11067 12434 13399 13397
* 17 64
= 12970 1
* 1 69
= 12979 59
refl 13403
law 13405
subst 13404 69 1307 12339 13406
* 2795 5
spec 12182 5 12183
* 70 5
= 12991 2795
refl 13410
law 13412
subst 13411 70 2795 12190 13413
= 1 12991
spec 12165 5 12195
subst 13415 13410 13401 13416 13413
subst 13402 13410 13408 13414 13417
subst 13402 13408 13403 13409 13418
subst 13402 13403 12434 13407 13419
= 13380 882
refl 83
law 13422
subst 13421 59 64 12158 13423
subst 13391 13401 12434 13420 13424
subst 13391 12434 11067 13400 13425
refl 13379
law 13427
subst 13390 83 11067 13426 13428
subst 13382 13383 936 13389 13429
spec 11463 59 11464
subst 13378 13379 936 13430 13431
gen 13432
gen 13433
gen 13434
gen 13435
mp 941 13376 13436
intro 13437
spec 923 1 1788
mp 308 13439 1788
* 168 1
* 17 1766
s 13442
= 13441 13443
imp 13444 89
all 13445
imp 13446 89
s 59
* 6 13448
= 13449 927
spec 13445 13448 1788
s 64
* 193 13452
* 1 1
* 1 13454
s 13455
= 13453 13456
* 6 5
s 13458
* 6578 13459
= 13460 1
+ 13454 13455
+ 13454 13462
+ 13454 13463
+ 1 13464
+ 1 13465
+ 1 13466
+ 51 13467
+ 51 13468
* 193 193
* 193 13470
s 13471
* 6 6
* 6 13473
s 13474
= 1 13475
= 13475 1
+ 13468 51
+ 925 926
+ 925 13479
+ 925 13480
+ 5 13481
+ 5 13482
+ 5 13483
+ 51 13484
+ 13485 51
= 13486 1
+ 13467 51
+ 51 13488
+ 13484 51
+ 51 13490
= 13491 304
= 13490 1
+ 51 13466
+ 1 13494
spec 11585 13466 11587
+ 13466 51
+ 1 13497
+ 13483 51
+ 5 13499
= 13500 8
= 13499 1
+ 51 13465
+ 1 13503
spec 11585 13465 11587
+ 13465 51
+ 1 13506
+ 13482 51
+ 5 13508
= 13509 8
= 13508 1
+ 51 13464
+ 1 13512
spec 11585 13464 11587
+ 13464 51
+ 1 13515
+ 13481 51
+ 5 13517
= 13518 8
= 13517 1
+ 51 13463
+ 13454 13521
+ 925 304
+ 925 1
+ 51 13524
= 13523 13525
+ 1766 8
+ 1766 1
+ 5 13528
= 13527 13529
all 13530
spec 34 13454 1788
spec 13531 51 13532
spec 13526 13463 13533
+ 13463 51
+ 13454 13535
+ 13480 51
+ 925 13537
= 13538 13524
= 13537 1
+ 51 13462
+ 13454 13541
spec 13526 13462 13533
+ 13462 51
+ 13454 13544
+ 13479 51
+ 925 13546
= 13547 13524
= 13546 1
+ 51 13455
+ 13454 13550
spec 13526 13455 13533
+ 13455 51
+ 13454 13553
+ 926 51
+ 925 13555
= 13556 13524
+ 926 1
+ 1 926
= 13558 13559
spec 15 13455 1788
spec 13560 51 13561
refl 13554
law 13563
subst 13557 13553 13550 13562 13564
+ 13479 1
+ 925 13558
= 13566 13567
+ 1766 5
+ 13569 1
= 13570 13527
all 13571
spec 23 13454 1788
spec 13572 13455 13573
spec 13568 51 13574
subst 13549 13554 13551 13565 13575
subst 13549 13551 13541 13552 13576
refl 13545
law 13578
subst 13548 13544 13541 13577 13579
+ 13480 1
+ 925 13566
= 13581 13582
spec 13572 13462 13573
spec 13583 51 13584
subst 13540 13545 13542 13580 13585
subst 13540 13542 13521 13543 13586
refl 13536
law 13588
subst 13539 13535 13521 13587 13589
+ 13481 1
+ 925 13581
= 13591 13592
spec 13572 13463 13573
spec 13593 51 13594
subst 13520 13536 13522 13590 13595
subst 13520 13522 13512 13534 13596
refl 13516
law 13598
subst 13519 13515 13512 13597 13599
+ 13482 1
+ 5 13591
= 13601 13602
spec 22 13464 10088
spec 13603 51 13604
subst 13511 13516 13513 13600 13605
subst 13511 13513 13503 13514 13606
refl 13507
law 13608
subst 13510 13506 13503 13607 13609
+ 13483 1
+ 5 13601
= 13611 13612
spec 22 13465 10088
spec 13613 51 13614
subst 13502 13507 13504 13610 13615
subst 13502 13504 13494 13505 13616
refl 13498
law 13618
subst 13501 13497 13494 13617 13619
+ 13484 1
+ 5 13611
= 13621 13622
spec 22 13466 10088
spec 13623 51 13624
subst 13493 13498 13495 13620 13625
subst 13493 13495 13468 13496 13626
refl 13489
law 13628
subst 13492 13488 13468 13627 13629
+ 13485 1
+ 51 13621
= 13631 13632
spec 12113 13467 12114
spec 13633 51 13634
subst 13487 13489 13469 13630 13635
s 13468
= 1 13486
+ 13468 0
s 13639
+ 13485 0
s 13641
= 13642 193
add0 13468
law 13644
refl 13640
law 13646
subst 13643 13639 13468 13645 13647
addS 13468 0
law 13649
subst 13487 13640 13637 13648 13650
refl 13478
law 13652
subst 13638 13478 13637 13651 13653
= 13475 193
= 13474 1
+ 1 13454
+ 1 13657
+ 51 13658
* 304 13659
+ 5 925
+ 5 13661
+ 51 13662
* 10301 13663
= 13664 1
+ 1 13463
+ 13659 13666
+ 5 13480
+ 13663 13668
= 13669 1
+ 13658 13666
+ 51 13671
+ 13662 13668
+ 51 13673
= 13674 304
= 13673 1
+ 13657 13666
+ 1 13677
+ 13661 13668
+ 5 13679
= 13680 8
= 13679 1
+ 13454 13666
+ 1 13683
+ 925 13668
+ 5 13685
= 13686 8
+ 925 8
+ 5 13524
= 13688 13689
spec 13531 1 13532
spec 13690 13463 13691
refl 13684
law 13693
subst 13687 13683 13465 13692 13694
+ 13661 1
= 13696 13689
spec 22 13454 10088
spec 13697 13666 13698
subst 13682 13684 13466 13695 13699
refl 13678
law 13701
subst 13681 13677 13466 13700 13702
+ 13662 1
+ 5 13696
= 13704 13705
spec 22 13657 10088
spec 13706 13666 13707
subst 13676 13678 13467 13703 13708
refl 13672
law 13710
subst 13675 13671 13467 13709 13711
+ 13663 1
+ 51 13704
= 13713 13714
spec 12113 13658 12114
spec 13715 13666 13716
subst 13670 13672 13468 13712 13717
* 51 13659
* 1 13659
+ 13719 13720
* 51 13663
* 5 13663
+ 13722 13723
= 13724 1
+ 13659 13720
+ 13663 13723
= 13727 13713
= 13723 1
* 1 13658
+ 52 13730
* 5 13662
+ 2846 13732
= 13733 1
+ 1 13730
+ 5 13732
= 13736 8
= 13732 1
* 1 13657
+ 13454 13739
* 5 13661
+ 925 13741
= 13742 13524
* 5 8
+ 925 59
= 13744 13745
spec 73 1 10191
spec 13746 13454 13747
refl 13740
law 13749
subst 13743 13739 13462 13748 13750
spec 13746 13657 13747
subst 13738 13740 13463 13751 13752
refl 13735
law 13754
subst 13737 13730 13463 13753 13755
+ 1 13732
= 13733 13757
refl 13731
law 13759
subst 13758 52 1 2904 13760
subst 13734 13735 13666 13756 13761
spec 10205 13658 10206
subst 13729 13731 13666 13762 13763
refl 13726
law 13765
subst 13728 13720 13666 13764 13766
+ 1 13723
= 13724 13768
= 13722 1
* 51 13658
+ 12238 13771
* 51 13662
+ 12238 13773
= 13774 1
+ 51 13771
+ 51 13773
= 13777 304
= 13773 1
* 51 13657
+ 55 13780
* 51 13661
+ 218 13782
= 13783 1
+ 1 13780
+ 5 13782
= 13786 8
= 13782 1
* 51 13454
+ 55 13789
* 51 925
+ 218 13791
= 13792 1
+ 1 13789
+ 5 13791
= 13795 8
spec 56 13454 1788
refl 13794
law 13798
subst 13796 13789 13454 13797 13799
+ 1 13791
= 13792 13801
refl 13790
law 13803
subst 13802 55 1 4201 13804
subst 13793 13794 13657 13800 13805
spec 11553 1 11554
spec 11552 13454 13807
subst 13788 13790 13657 13806 13808
refl 13785
law 13810
subst 13787 13780 13657 13809 13811
+ 1 13782
= 13783 13813
refl 13781
law 13815
subst 13814 55 1 4201 13816
subst 13784 13785 13658 13812 13817
spec 11552 13657 13807
subst 13779 13781 13658 13818 13819
refl 13776
law 13821
subst 13778 13771 13658 13820 13822
+ 1 13773
= 13774 13824
refl 13772
law 13826
subst 13825 12238 51 12253 13827
subst 13775 13776 13659 13823 13828
spec 12260 13658 12261
subst 13770 13772 13659 13829 13830
refl 13721
law 13832
subst 13769 13719 13659 13831 13833
subst 13725 13726 13667 13767 13834
spec 10305 1 10306
spec 10304 13659 13836
subst 13665 13721 13667 13835 13837
subst 13665 13667 13468 13718 13838
* 304 13470
* 10301 13473
= 13841 10302
= 13473 1
* 304 304
* 10301 10301
= 13845 1
+ 304 13657
spec 12112 13657 12698
* 1 304
+ 12258 13849
* 51 10301
* 5 10301
+ 13851 13852
= 13853 1
+ 304 13849
+ 10301 13852
= 13856 12111
= 13852 1
+ 52 13454
+ 2846 925
+ 1 925
= 13860 13861
refl 13859
law 13863
subst 13862 52 1 2904 13864
spec 10205 1 10206
subst 13858 13859 13657 13865 13866
refl 13855
law 13868
subst 13857 13849 13657 13867 13869
+ 1 13852
= 13853 13871
= 13851 1
+ 12238 218
= 13874 1
+ 51 55
+ 51 218
= 13877 304
refl 13876
law 13879
subst 13878 55 1 4201 13880
+ 1 218
= 13874 13882
refl 12259
law 13884
subst 13883 12238 51 12253 13885
subst 13875 13876 304 13881 13886
spec 12260 1 12261
subst 13873 12259 304 13887 13888
refl 13850
law 13890
subst 13872 12258 304 13889 13891
subst 13854 13855 13847 13870 13892
spec 10304 304 13836
subst 13846 13850 13847 13893 13894
subst 13846 13847 13659 13848 13895
* 304 193
* 10301 6
= 13898 10302
refl 13897
law 13900
subst 13899 193 304 12721 13901
* 1 6
= 13473 13903
refl 13470
law 13905
subst 13904 193 304 12721 13906
subst 13843 13897 13844 13902 13907
subst 13843 13844 13659 13896 13908
refl 13840
law 13910
subst 13842 13470 13659 13909 13911
* 1 13473
= 13474 13913
refl 13471
law 13915
subst 13914 193 304 12721 13916
subst 13656 13840 13660 13912 13917
subst 13656 13660 13468 13839 13918
refl 13472
law 13920
subst 13655 13471 13468 13919 13921
subst 13477 13637 13478 13654 13922
subst 13477 13478 13469 13636 13923
subst 13476 13472 13469 13924 13921
+ 51 304
+ 51 13657
* 13926 13927
+ 51 10301
+ 51 13661
* 13929 13930
= 13931 1
+ 1 13666
+ 51 13933
+ 13927 13934
+ 5 13668
+ 51 13936
+ 13930 13937
= 13938 1
+ 13657 13934
+ 51 13940
+ 13661 13937
+ 51 13942
= 13943 304
= 13942 1
+ 13454 13934
+ 1 13946
+ 925 13937
+ 5 13948
= 13949 8
= 13948 1
+ 13454 13933
+ 51 13952
+ 925 13936
+ 51 13954
= 13955 304
= 13954 1
spec 13690 13666 13691
subst 13957 13684 13466 13695 13958
refl 13953
law 13960
subst 13956 13952 13466 13959 13961
spec 13526 13933 13533
subst 13951 13953 13494 13962 13963
refl 13947
law 13965
subst 13950 13946 13494 13964 13966
spec 13697 13934 13698
subst 13945 13947 13495 13967 13968
subst 13945 13495 13468 13496 13969
refl 13941
law 13971
subst 13944 13940 13468 13970 13972
+ 13930 1
+ 51 13696
= 13974 13975
spec 12113 13657 12114
spec 13976 13934 13977
subst 13939 13941 13469 13973 13978
* 51 13927
* 304 13927
+ 13980 13981
* 51 13930
* 10301 13930
+ 13983 13984
= 13985 1
+ 13927 13981
+ 13930 13984
= 13988 13974
= 13984 1
+ 1 13462
+ 13927 13991
+ 5 13479
+ 13930 13993
= 13994 1
+ 13657 13991
+ 51 13996
+ 13661 13993
+ 51 13998
= 13999 304
= 13998 1
+ 13454 13991
+ 1 14002
+ 925 13993
+ 5 14004
= 14005 8
spec 13690 13462 13691
refl 14003
law 14008
subst 14006 14002 13666 14007 14009
spec 13697 13991 13698
subst 14001 14003 13933 14010 14011
refl 13997
law 14013
subst 14000 13996 13933 14012 14014
spec 13976 13991 13977
subst 13995 13997 13934 14015 14016
* 1 13927
+ 13980 14018
* 5 13930
+ 13983 14020
= 14021 1
+ 13927 14018
+ 13930 14020
= 14024 13974
= 14020 1
+ 52 13739
+ 2846 13741
= 14028 1
+ 1 13739
+ 5 13741
= 14031 8
refl 14030
law 14033
subst 14032 13739 13462 13748 14034
+ 1 13741
= 14028 14036
refl 14027
law 14038
subst 14037 52 1 2904 14039
subst 14029 14030 13991 14035 14040
spec 10205 13657 10206
subst 14026 14027 13991 14041 14042
refl 14023
law 14044
subst 14025 14018 13991 14043 14045
+ 1 14020
= 14021 14047
= 13983 1
+ 12238 13780
+ 12238 13782
= 14051 1
+ 51 13780
+ 51 13782
= 14054 304
refl 14053
law 14056
subst 14055 13780 13657 13809 14057
= 14051 13813
refl 14050
law 14060
subst 14059 12238 51 12253 14061
subst 14052 14053 13927 14058 14062
spec 12260 13657 12261
subst 14049 14050 13927 14063 14064
refl 14019
law 14066
subst 14048 13980 13927 14065 14067
subst 14022 14023 13992 14046 14068
spec 10304 13927 13836
subst 13990 14019 13992 14069 14070
subst 13990 13992 13934 14017 14071
refl 13987
law 14073
subst 13989 13981 13934 14072 14074
+ 1 13984
= 13985 14076
refl 13982
law 14078
subst 14077 13980 13927 14065 14079
subst 13986 13987 13935 14075 14080
* 13929 1
+ 55 10302
= 14082 14083
spec 10305 304 10306
spec 14084 13927 14085
subst 13932 13982 13935 14081 14086
subst 13932 13935 13469 13979 14087
* 193 1
s 14089
* 13926 14090
* 13929 13459
= 14092 14082
= 13459 1
+ 13657 51
+ 13661 51
= 14096 1
+ 51 13454
+ 1 14098
spec 11585 13454 11587
+ 13454 51
+ 1 14101
+ 925 51
+ 5 14103
= 14104 8
= 13524 13861
spec 15 13454 1788
spec 14106 51 14107
refl 14102
law 14109
subst 14105 14101 14098 14108 14110
spec 13697 51 13698
subst 14097 14102 14099 14111 14112
subst 14097 14099 13927 14100 14113
s 13657
= 1 14096
+ 13657 0
s 14117
+ 13661 0
s 14119
= 14120 193
add0 13657
law 14122
refl 14118
law 14124
subst 14121 14117 13657 14123 14125
addS 13657 0
law 14127
subst 14097 14118 14115 14126 14128
refl 14095
law 14130
subst 14116 14095 14115 14129 14131
= 13459 193
= 13458 1
* 304 1
* 10301 5
= 14136 1
+ 55 13454
+ 218 925
= 14139 13861
refl 14138
law 14141
subst 14140 55 1 4201 14142
spec 10304 1 13836
subst 14137 14138 13657 14143 14144
= 13458 64
refl 14089
law 14147
subst 14146 193 304 12721 14148
subst 14134 14135 13657 14145 14149
refl 14090
law 14151
subst 14133 14089 13657 14150 14152
subst 14094 14115 14095 14132 14153
subst 14094 14095 13927 14114 14154
refl 14091
law 14156
subst 14093 14090 13927 14155 14157
* 1 13459
= 13460 14159
s 193
= 6578 1
+ 304 51
+ 10301 51
= 14164 1
+ 51 12702
+ 51 12673
= 14167 304
refl 14166
law 14169
subst 14168 12702 304 12704 14170
spec 12112 51 12698
subst 14165 14166 13926 14171 14172
s 304
= 1 14164
+ 304 0
s 14176
+ 10301 0
s 14178
= 14179 193
add0 304
law 14181
refl 14177
law 14183
subst 14180 14176 304 14182 14184
addS 304 0
law 14186
subst 14165 14177 14174 14185 14187
refl 14163
law 14189
subst 14175 14163 14174 14188 14190
= 6578 193
refl 14161
law 14193
subst 14192 193 304 12721 14194
subst 14162 14174 14163 14191 14195
subst 14162 14163 13926 14173 14196
* 14161 14090
refl 14198
law 14199
subst 14160 14161 13926 14197 14200
subst 13461 14091 13928 14158 14201
subst 13461 13928 13469 14088 14202
subst 13461 13469 13472 13925 14203
subst 13457 193 5 6441 14204
mp 13450 13451 14205
intro 14206
mp 13447 1788 14207
intro 14208
gen 14209
mp 196 13440 14210
intro 14211
dne 14212
intro 14213
gen 14214
mp 933 13438 14215
intro 14216
mp 308 4710 1788
mp 2231 14218 4717
intro 14219
mp 192 6433 14220
intro 14221
gen 14222
mp 924 14217 14223
intro 14224
imp 1263 908
imp 308 14226
all 14227
imp 14228 912
imp 14229 89
imp 14230 89
imp 308 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 920 14236
all 14237
imp 1306 908
imp 308 14239
all 14240
imp 14241 200
imp 14242 89
imp 14243 89
imp 308 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
ind 920
= 59 168
imp 14251 89
all 14252
imp 14253 89
imp 1306 14254
imp 308 14255
all 14256
imp 102 89
imp 14257 14258
imp 14259 89
imp 14260 89
imp 483 14261
imp 14262 89
spec 14247 193 1788
mp 483 1788 12643
spec 2711 0 2714
mp 308 14266 1788
mp 1306 14267 1788
mp 1302 6554 14268
intro 14269
dne 14270
intro 14271
intro 14272
gen 14273
mp 14257 1788 14274
mp 102 14275 9440
intro 14276
mp 14260 14265 14277
intro 14278
mp 14263 14264 14279
intro 14280
mp 14249 14250 14281
imp 6717 908
imp 308 14283
all 14284
imp 14285 2422
imp 14286 89
imp 14287 89
imp 308 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
* 5 168
= 304 14294
imp 14295 89
all 14296
imp 14297 89
* 17 329
= 59 14299
imp 14300 89
all 14301
imp 14302 89
imp 1263 14303
imp 308 14304
all 14305
= 113 14294
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14306 14311
imp 14312 89
imp 14313 89
imp 14298 14314
imp 14315 89
spec 14291 13903 1788
spec 816 1 1788
spec 815 6 14318
mp 308 14319 1788
mp 1259 14320 6751
mp 14298 1788 14321
= 1 168
imp 14323 89
= 70 112
imp 14325 89
all 14326
imp 14327 89
= 70 148
imp 14329 89
all 14330
imp 14331 89
imp 14328 14332
spec 893 1 1788
spec 892 5 14334
spec 14333 168 14335
imp 562 993
imp 308 14337
spec 14338 1 1788
mp 308 14339 1788
spec 895 17 11949
spec 209 168 11947
mp 1263 14342 1788
mp 14324 14343 1788
mp 628 14341 14344
mp 451 14340 14345
mp 908 14336 14346
mp 14303 1788 14347
intro 14348
= 64 14294
spec 14301 5 1788
= 2795 14299
subst 3475 1 168 1788 3520
* 1 329
= 616 14354
spec 66 168 1788
spec 14355 5 14356
subst 14352 168 1 14353 14357
mp 14350 14351 14358
intro 14359
mp 14303 1788 14360
intro 14361
mp 14324 14349 14362
intro 14363
dne 14364
intro 14365
intro 14366
gen 14367
mp 14306 1788 14368
= 8 14294
imp 14370 89
all 14371
imp 14372 89
spec 6380 1 6381
spec 4431 13903 14374
mp 121 14375 1788
spec 903 1 1788
spec 902 6 14377
mp 1259 14378 6751
mp 14373 14376 14379
mp 14310 14369 14380
intro 14381
mp 14313 14322 14382
intro 14383
mp 14316 14317 14384
intro 14385
intro 14386
mp 121 1788 1788
intro 14388
intro 14389
mp 913 1788 14390
intro 14391
dne 14392
mp 121 14387 14393
intro 14394
mp 911 1788 1788
intro 14396
intro 14397
mp 913 1788 14398
intro 14399
dne 14400
mp 911 14395 14401
intro 14402
mp 914 1788 1788
intro 14404
intro 14405
mp 916 1788 14406
intro 14407
dne 14408
mp 914 14403 14409
intro 14410
mp 916 1788 8771
intro 14412
dne 14413
mp 308 14411 14414
intro 14415
mp 917 14416 1788
mp 14293 1788 14417
intro 14418
gen 14419
mp 919 1788 14420
intro 14421
dne 14422
intro 14423
gen 14424
mp 14238 14282 14425
gen 14426
mp 922 14225 14427
intro 14428
= 2861 69
imp 14430 89
all 14431
imp 14432 89
= 25 2856
imp 14434 89
all 14435
imp 14436 89
= 113 10955
imp 14438 89
all 14439
imp 14440 89
+ 10955 1
= 14442 5
imp 14443 89
all 14444
imp 14445 89
imp 14446 121
imp 14441 14447
spec 4432 2846 4433
spec 14448 59 14449
= 5 2846
imp 2923 121
spec 110 5 1788
spec 14452 2846 14453
= 1 2856
refl 2846
law 14456
subst 14455 2846 5 5325 14457
mp 14451 14454 14458
mp 14437 14450 14459
= 14442 148
imp 14461 89
all 14462
imp 14463 89
imp 308 14464
imp 2883 14465
= 147 4814
imp 14467 89
all 14468
imp 14469 89
imp 108 14470
imp 9659 14471
all 14472
= 1501 112
imp 14474 89
all 14475
imp 14476 89
* 252 17
+ 14478 1
= 14479 148
imp 14480 89
all 14481
imp 14482 89
imp 108 14483
imp 14477 14484
all 14485
all 14486
spec 157 5 1788
spec 14487 5 14488
spec 14473 51 14489
spec 14466 1 14490
mp 2873 14491 8804
mp 308 14492 1788
mp 14433 14460 14493
intro 14494
gen 14495
gen 14496
mp 904 14429 14497
intro 14498
+ 5642 1
= 14500 12673
imp 14501 89
all 14502
imp 14503 89
= 5697 18
imp 14505 89
all 14506
imp 14507 89
imp 14508 4429
all 14509
spec 166 5 1788
spec 14510 1 14511
spec 164 51 14512
= 169 12673
imp 14514 89
all 14515
imp 14516 89
= 14500 168
imp 14518 89
all 14519
imp 14520 89
+ 5647 1
= 14522 329
imp 14523 89
all 14524
imp 14525 89
= 14522 5
imp 14527 89
all 14528
imp 14529 89
imp 2390 14530
imp 14526 14531
+ 5684 1
= 14533 17
imp 14534 89
all 14535
imp 14536 89
= 14533 5
imp 14538 89
all 14539
imp 14540 89
imp 108 14541
imp 14537 14542
all 14543
spec 125 12673 1788
spec 14544 6 14545
spec 14532 12702 14546
= 12673 6
imp 12676 14530
spec 110 12673 1788
spec 14549 6 14550
refl 6
law 14552
subst 14323 6 10301 12691 14553
subst 12676 10301 6 14554 12674
mp 14548 14551 14555
mp 14521 14547 14556
= 7 12673
imp 14558 89
all 14559
imp 14560 89
= 330 168
imp 14562 89
all 14563
imp 14564 89
imp 186 2390
imp 14565 14566
spec 2794 193 2796
spec 14567 12702 14568
mp 173 14569 1788
= 193 12702
imp 12701 186
spec 110 193 1788
spec 14572 12702 14573
subst 12705 12702 304 12704 12719
subst 12701 304 12702 14575 12721
mp 14571 14574 14576
mp 14561 14570 14577
mp 14517 14557 14578
mp 14504 14513 14579
intro 14580
gen 14581
gen 14582
mp 897 14499 14583
intro 14584
= 4739 934
imp 14586 89
all 14587
imp 14588 89
* 112 64
= 14590 69
spec 14587 64 1788
* 127 1307
= 14593 1
* 882 5
* 4814 17
= 14596 2795
refl 14595
law 14598
subst 14597 882 17 1788 14599
= 1 14596
spec 5558 5 5565
subst 14601 14595 14590 14602 14599
subst 14594 14595 69 14600 14603
mp 14591 14592 14604
intro 14605
mp 14589 1788 14606
intro 14607
gen 14608
mp 885 1788 14609
intro 14610
dne 14611
intro 14612
gen 14613
gen 14614
gen 14615
mp 894 14585 14616
intro 14617
= 7 355
imp 14619 89
all 14620
imp 14621 89
imp 503 505
imp 393 505
imp 6003 1826
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 387 14629
imp 495 14630
imp 14631 89
imp 14624 14632
imp 14633 89
imp 14634 89
imp 14623 14635
imp 14636 89
imp 859 14637
imp 204 14638
imp 797 14639
imp 387 14640
imp 495 14641
= 563 691
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 562 14647
imp 14648 89
imp 14649 89
imp 2502 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 499 14655
imp 1500 14656
imp 14657 89
imp 506 14658
imp 14659 89
imp 14660 89
imp 2487 14661
imp 14662 89
imp 1822 14663
imp 451 14664
imp 1394 14665
imp 499 14666
imp 1500 14667
all 14668
imp 499 2601
imp 2059 14670
all 14671
all 14672
spec 592 17 1788
spec 14673 1 14674
spec 14669 5 14675
spec 14642 1 14676
mp 383 14677 1788
imp 797 308
imp 1394 308
all 14680
spec 835 17 1788
spec 2725 17 2726
mp 2723 14683 2728
mp 383 14684 1788
mp 499 14682 14685
spec 14681 5 14686
spec 14679 1 14687
mp 831 14688 1788
mp 308 14678 14689
mp 831 14690 1788
mp 92 14691 2896
+ 219 1
= 14693 355
imp 14694 89
all 14695
imp 14696 89
= 7 219
imp 14698 89
all 14699
imp 14700 89
= 169 7410
imp 14702 89
all 14703
imp 14704 89
+ 7410 1
= 14706 5
imp 14707 89
all 14708
imp 14709 89
imp 14710 186
imp 14705 14711
s 55
spec 11724 14713 11725
spec 14712 2795 14714
= 193 14713
spec 14572 14713 14573
= 1 219
= 219 1
= 219 193
refl 14713
law 14721
subst 14720 55 1 4201 14722
subst 14719 193 12702 12720 14723
subst 14719 12702 304 12704 14724
subst 14718 14713 304 14725 14722
subst 12701 304 14713 14726 12721
mp 14716 14717 14727
mp 14701 14715 14728
= 6355 355
imp 14730 89
all 14731
imp 14732 89
= 14693 148
imp 14734 89
all 14735
imp 14736 89
= 14706 146
imp 14738 89
all 14739
imp 14740 89
imp 6371 14710
imp 14741 14742
+ 7372 1
= 14744 17
imp 14745 89
all 14746
imp 14747 89
= 14744 5
imp 14749 89
all 14750
imp 14751 89
imp 108 14752
imp 14748 14753
all 14754
spec 125 14713 1788
spec 14755 70 14756
spec 14743 2795 14757
= 14706 4814
imp 14759 89
all 14760
imp 14761 89
imp 108 14762
imp 387 14763
imp 495 14764
= 14706 5559
imp 14766 89
all 14767
imp 14768 89
imp 108 14769
imp 387 14770
imp 1500 14771
all 14772
= 14706 148
imp 14774 89
all 14775
imp 14776 89
imp 108 14777
imp 387 14778
imp 383 14779
all 14780
all 14781
spec 852 51 1788
spec 14782 17 14783
spec 14773 1 14784
spec 14765 1 14785
mp 383 14786 1788
mp 308 14787 14689
mp 92 14788 2896
mp 14737 14758 14789
spec 6400 2795 6401
mp 12156 14791 12190
mp 14733 14790 14792
mp 14697 14729 14793
mp 14622 14692 14794
intro 14795
intro 14796
gen 14797
gen 14798
gen 14799
mp 881 14618 14800
intro 14801
+ 12776 1
= 14803 148
imp 14804 89
all 14805
imp 14806 89
= 842 12776
imp 14808 89
all 14809
imp 14810 89
= 1405 8458
imp 14812 89
all 14813
imp 14814 89
+ 8458 1
= 14816 5
imp 14817 89
all 14818
imp 14819 89
= 1405 5
imp 14821 89
all 14822
imp 14823 89
imp 14820 14824
imp 14815 14825
= 5458 17
imp 14827 89
all 14828
imp 14829 89
= 5458 5
imp 14831 89
all 14832
imp 14833 89
imp 108 14834
imp 14830 14835
all 14836
spec 125 12061 1788
spec 14837 4339 14838
spec 14826 70 14839
+ 146 51
+ 14841 1
= 14842 12776
imp 14843 89
all 14844
imp 14845 89
= 842 14841
imp 14847 89
all 14848
imp 14849 89
+ 1403 51
= 1405 14851
imp 14852 89
all 14853
imp 14854 89
+ 14851 1
= 14856 5
imp 14857 89
all 14858
imp 14859 89
imp 14860 14824
imp 14855 14861
+ 148 51
spec 14837 14863 14838
spec 14862 4339 14864
= 12061 14863
= 841 1
imp 14867 14824
spec 110 12061 1788
spec 14868 14863 14869
= 1 14841
= 14841 1
spec 12967 51 12968
= 14841 12702
refl 14863
law 14875
subst 14874 148 355 11483 14876
subst 14872 12285 12080 14873 14877
subst 14871 14863 12080 14878 14876
s 355
+ 2776 51
= 1 14881
= 14881 1
+ 2776 0
s 14884
= 14885 193
add0 355
law 14887
refl 12291
law 14889
subst 14886 12290 355 14888 14890
addS 355 0
law 14892
subst 14883 12291 14880 14891 14893
refl 12285
law 14895
subst 14882 12285 14880 14894 14896
= 841 193
refl 12061
law 14899
subst 14898 148 355 11483 14900
subst 14867 14880 12285 14897 14901
subst 14867 12285 12080 14873 14902
subst 14867 12080 14863 14879 14903
mp 14866 14870 14904
mp 14850 14865 14905
+ 146 17
+ 14907 1
= 14908 12776
imp 14909 89
all 14910
imp 14911 89
= 14842 14907
imp 14913 89
all 14914
imp 14915 89
+ 1403 112
= 14856 14917
imp 14918 89
all 14919
imp 14920 89
+ 14917 1
= 14922 5
imp 14923 89
all 14924
imp 14925 89
imp 14926 14860
imp 14921 14927
+ 5456 51
+ 14929 1
= 14930 17
imp 14931 89
all 14932
imp 14933 89
= 14930 5
imp 14935 89
all 14936
imp 14937 89
imp 108 14938
imp 14934 14939
all 14940
+ 148 5
spec 125 14863 1788
spec 14941 14942 14943
spec 14928 4339 14944
= 147 146
imp 14946 89
all 14947
imp 14948 89
+ 1403 1
= 14950 1403
imp 14951 89
all 14952
imp 14953 89
+ 1403 5
= 14856 14955
imp 14956 89
all 14957
imp 14958 89
imp 308 14959
imp 14954 14960
+ 5456 1
= 14962 5456
imp 14963 89
all 14964
imp 14965 89
+ 5456 17
+ 14967 1
+ 5456 5
= 14968 14969
imp 14970 89
all 14971
imp 14972 89
imp 108 14973
imp 14966 14974
all 14975
* 309 252
+ 14977 1
= 14978 112
imp 14979 89
all 14980
imp 14981 89
+ 14977 17
+ 14983 1
= 14984 135
imp 14985 89
all 14986
imp 14987 89
imp 108 14988
imp 14982 14989
all 14990
all 14991
spec 144 148 1788
spec 14992 148 14993
spec 14976 51 14994
spec 14961 5 14995
spec 92 148 1788
mp 14949 14996 14997
mp 387 14998 1788
mp 14916 14945 14999
= 14942 4339
= 14907 1
imp 15002 14926
spec 110 14942 1788
spec 15003 4339 15004
= 1 12776
subst 15006 4339 13099 13248 13246
+ 355 5
spec 12967 5 12968
= 14907 42
refl 14942
law 15011
subst 15010 148 355 11483 15012
subst 15002 15008 13099 15009 15013
subst 15002 13099 4339 15007 15014
mp 15001 15005 15015
mp 14912 15000 15016
mp 14846 14906 15017
mp 14811 14840 15018
= 14816 4814
imp 15020 89
all 15021
imp 15022 89
imp 121 15023
imp 3879 15024
* 748 17
+ 15026 1
= 15027 5559
imp 15028 89
all 15029
imp 15030 89
imp 108 15031
imp 3930 15032
all 15033
* 3009 17
+ 15035 1
= 15036 148
imp 15037 89
all 15038
imp 15039 89
imp 108 15040
imp 3979 15041
all 15042
all 15043
spec 157 329 1788
spec 15044 17 15045
spec 15034 5 15046
spec 15025 1 15047
mp 840 15048 1788
mp 108 15049 1788
mp 14807 15019 15050
intro 15051
intro 15052
intro 15053
gen 15054
gen 15055
gen 15056
gen 15057
mp 853 14802 15058
intro 15059
imp 783 308
all 15061
imp 833 15062
all 15063
imp 720 308
all 15065
ind 833
imp 354 721
spec 723 5 1788
spec 15068 1 15069
mp 720 15070 1788
subst 3475 1 51 15071 3520
subst 308 51 1 15072 2321
intro 15073
gen 15074
mp 15066 15067 15075
= 5 5548
imp 15077 89
imp 6003 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 5944 15083
imp 5375 89
imp 5182 15085
all 15086
spec 808 17 1788
spec 15087 5 15088
spec 15084 1 15089
mp 783 15090 1788
mp 799 1788 1788
intro 15092
intro 15093
mp 801 1788 15094
intro 15095
dne 15096
subst 5530 5 798 15097 5532
spec 815 112 14318
imp 6003 308
spec 15100 1 1788
mp 797 1788 1788
intro 15102
intro 15103
mp 801 1788 15104
intro 15105
dne 15106
mp 797 15101 15107
mp 308 15099 15108
mp 945 15109 1788
subst 308 798 5 15098 15110
mp 387 1788 15111
intro 15112
gen 15113
mp 804 15091 15114
intro 15115
dne 15116
intro 15117
gen 15118
intro 15119
gen 15120
mp 15064 15076 15121
intro 15122
gen 15123
mp 836 15060 15124
intro 15125
+ 12238 1
= 15127 69
imp 15128 89
all 15129
imp 15130 89
= 304 12238
imp 15132 89
all 15133
imp 15134 89
= 15127 5
imp 15136 89
all 15137
imp 15138 89
imp 15139 308
imp 15135 15140
spec 2712 12238 2713
spec 15141 59 15142
= 51 12238
= 51 1
imp 15145 308
spec 110 51 1788
spec 15146 12238 15147
= 1 12238
refl 12238
law 15150
subst 15149 12238 51 12253 15151
mp 15144 15148 15152
mp 15135 15143 15153
= 15127 148
imp 15155 89
all 15156
imp 15157 89
imp 308 15158
imp 499 15159
= 9674 4814
imp 15161 89
all 15162
imp 15163 89
imp 108 15164
imp 945 15165
all 15166
spec 9689 5 9690
spec 15167 51 15168
spec 15160 1 15169
mp 387 15170 1788
mp 308 15171 1788
mp 15131 15154 15172
intro 15173
intro 15174
gen 15175
gen 15176
mp 817 15126 15177
intro 15178
imp 6009 89
= 112 3822
imp 15181 89
imp 6047 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
s 13309
= 7 15188
imp 15189 89
all 15190
imp 15191 89
* 1 15188
+ 15193 5
= 112 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15192 15199
imp 15200 89
imp 15201 89
all 15202
imp 7341 89
all 15204
imp 15205 89
all 15206
spec 746 5 1788
spec 15207 1 15208
spec 744 112 15209
= 127 5411
imp 15211 89
imp 6146 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
spec 15215 1 1788
= 127 225
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 223 15223
imp 15224 89
= 395 244
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 242 15230
imp 15231 89
= 395 519
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 518 15237
imp 15238 89
imp 15232 15239
imp 1445 15240
all 15241
all 15242
= 169 1450
imp 15244 89
all 15245
imp 15246 89
+ 1455 17
= 127 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15247 15253
imp 15254 89
imp 15255 89
imp 15243 15256
imp 15257 89
imp 15258 89
imp 15225 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
spec 6045 17 1788
= 217 7410
imp 15266 89
all 15267
imp 15268 89
+ 7415 51
= 112 15270
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 15269 15275
imp 15276 89
* 256 127
s 15278
= 403 15279
imp 15280 89
all 15281
imp 15282 89
* 1 15279
+ 15284 401
= 252 15285
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 15283 15290
imp 15291 89
imp 1208 15292
imp 510 15293
all 15294
all 15295
imp 15296 15202
imp 15297 89
imp 15298 89
imp 15277 15299
imp 15300 89
spec 15262 5 1788
mp 15277 1788 1788
= 330 3120
imp 15304 89
all 15305
imp 15306 89
* 1264 252
s 15308
= 514 15309
imp 15310 89
all 15311
imp 15312 89
* 1 15309
+ 15314 512
= 395 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15313 15320
imp 15321 89
imp 8158 15322
imp 15307 15323
* 256 395
s 15325
= 1512 15326
imp 15327 89
all 15328
imp 15329 89
* 1 15326
+ 15331 1510
= 309 15332
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 15330 15337
imp 15338 89
imp 1084 15339
imp 3884 15340
all 15341
spec 15342 5 1788
spec 15324 1 15343
= 2137 3009
imp 15345 89
all 15346
imp 15347 89
imp 8390 2390
imp 8650 15349
spec 2794 395 2796
spec 15350 748 15351
mp 510 15352 1788
spec 102 395 1788
mp 15348 15353 15354
mp 5379 15344 15355
mp 1208 15356 1788
intro 15357
intro 15358
gen 15359
gen 15360
mp 15296 1788 15361
mp 15201 15362 1788
intro 15363
mp 15298 15303 15364
intro 15365
mp 15301 15302 15366
intro 15367
mp 15264 15265 15368
intro 15369
mp 6047 1788 15370
* 5383 17
s 15372
= 693 15373
imp 15374 89
all 15375
imp 15376 89
* 1 15373
+ 15378 691
= 112 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 15377 15384
imp 15385 89
= 563 15373
imp 15387 89
all 15388
imp 15389 89
+ 15378 127
= 112 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15390 15396
imp 15397 89
* 3848 112
s 15399
= 1557 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 252
= 127 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
= 7 15400
imp 15414 89
all 15415
imp 15416 89
+ 15405 5
= 127 15418
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
imp 15417 15423
imp 15424 89
imp 15425 6157
imp 15413 15426
* 3891 127
s 15428
= 169 15429
imp 15430 89
all 15431
imp 15432 89
* 1 15429
+ 15434 17
= 252 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 15433 15440
imp 15441 89
= 7 15429
imp 15443 89
all 15444
imp 15445 89
+ 15434 5
= 252 15447
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 15446 15452
imp 15453 89
imp 15454 104
imp 15442 15455
all 15456
imp 8158 104
imp 8146 15458
all 15459
all 15460
= 309 664
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 662 15466
imp 15467 89
= 309 676
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 675 15473
imp 15474 89
imp 15475 104
imp 15468 15476
all 15477
all 15478
all 15479
spec 689 17 1788
spec 15480 5 15481
spec 15461 420 15482
spec 15457 112 15483
spec 15427 3822 15484
mp 15398 15485 1788
= 1557 531
imp 15487 89
all 15488
imp 15489 89
= 2095 748
imp 15491 89
all 15492
imp 15493 89
* 748 112
s 15495
= 7 15496
imp 15497 89
all 15498
imp 15499 89
* 1 15496
+ 15501 5
= 127 15502
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 15500 15507
imp 15508 89
= 312 15400
imp 15510 89
all 15511
imp 15512 89
+ 15405 310
= 127 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15513 15519
imp 15520 89
imp 15509 15521
imp 15494 15522
imp 5379 15293
all 15524
spec 15525 127 1788
spec 15523 1 15526
spec 92 420 1788
mp 15490 15527 15528
mp 15201 15529 1788
mp 15386 15486 15530
mp 15181 15371 15531
intro 15532
mp 15184 15218 15533
intro 15534
mp 15217 1788 15535
intro 15536
gen 15537
mp 15203 15210 15538
intro 15539
dne 15540
intro 15541
mp 771 1788 1788
intro 15543
intro 15544
mp 773 1788 15545
intro 15546
dne 15547
mp 771 15542 15548
intro 15549
mp 755 1788 1788
intro 15551
intro 15552
mp 773 1788 15553
intro 15554
dne 15555
mp 755 15550 15556
intro 15557
mp 774 1788 1788
intro 15559
intro 15560
mp 776 1788 15561
intro 15562
dne 15563
mp 774 15558 15564
intro 15565
mp 776 1788 8048
intro 15567
dne 15568
mp 232 15566 15569
intro 15570
mp 777 15571 1788
mp 15187 1788 15572
intro 15573
gen 15574
mp 779 1788 15575
intro 15576
dne 15577
mp 15180 1788 15578
intro 15579
gen 15580
mp 782 1788 15581
intro 15582
dne 15583
intro 15584
gen 15585
gen 15586
gen 15587
mp 809 15179 15588
intro 15589
imp 651 89
all 15591
+ 1032 5
= 15593 17
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 675 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
* 193 5
spec 735 15604 1788
spec 15603 17 15605
imp 683 89
all 15607
imp 15608 89
spec 15607 1 1788
= 15593 252
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 675 15615
imp 15616 89
imp 15617 683
* 958 1
+ 15619 5
= 15620 395
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 7210 15625
imp 15626 89
imp 15627 7219
all 15628
= 644 309
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 242 15634
imp 15635 89
= 309 244
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 242 15641
imp 15642 89
imp 15636 15643
all 15644
all 15645
spec 740 112 1788
spec 15646 17 15647
spec 15629 5 15648
spec 15618 1 15649
mp 651 15650 1788
mp 251 15610 15651
intro 15652
mp 15609 1788 15653
intro 15654
gen 15655
mp 15592 15606 15656
intro 15657
dne 15658
gen 15659
gen 15660
gen 15661
mp 747 15590 15662
intro 15663
mp 242 1788 1788
intro 15665
intro 15666
mp 650 1788 15667
intro 15668
dne 15669
mp 242 1788 15670
mp 648 1788 1788
intro 15672
intro 15673
mp 650 1788 15674
intro 15675
dne 15676
spec 666 1 1788
= 252 1
+ 9551 17
= 15680 42
= 1032 663
spec 66 238 1788
spec 15682 1 15683
refl 644
law 15685
subst 15681 643 243 15684 15686
= 1 15680
subst 15688 644 127 1788 15686
subst 15679 644 244 15687 15689
mp 245 15678 15690
intro 15691
mp 668 1788 15692
intro 15693
gen 15694
mp 647 15677 15695
intro 15696
dne 15697
mp 248 15671 15698
intro 15699
intro 15700
gen 15701
gen 15702
gen 15703
gen 15704
mp 741 15664 15705
intro 15706
= 629 168
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 628 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 734 15717
all 15718
= 7 168
imp 15720 89
all 15721
imp 15722 89
+ 13441 5
= 15724 0
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 15723 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
ind 734
+ 58 0
= 15736 0
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 483 15741
imp 15742 89
spec 15732 0 1788
* 193 0
+ 15745 0
= 15746 0
spec 15738 0 1788
* 6 0
+ 15749 0
= 15750 1
mul0 193
law 15752
add0 15745
law 15754
subst 15751 15745 0 15753 15755
mp 15747 15748 15756
intro 15757
mp 15740 14265 15758
intro 15759
mp 15743 15744 15760
intro 15761
mp 15734 15735 15762
+ 600 5
= 15764 329
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 11746 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
mp 728 1788 1788
intro 15775
intro 15776
mp 730 1788 15777
intro 15778
dne 15779
+ 12849 5
= 15781 420
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 11829 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
= 6 329
imp 15792 89
= 7449 420
imp 15794 89
all 15795
imp 15796 89
+ 600 168
= 15798 329
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
spec 15789 6 1788
imp 12672 89
= 1265 5
imp 15808 89
all 15809
imp 15810 89
imp 15807 15811
imp 2390 15812
spec 210 6 1788
spec 15813 329 15814
mp 8810 15815 1788
mp 15793 15816 1788
mp 15797 1788 15817
+ 616 6
= 15819 168
spec 15800 1 1788
+ 421 168
= 15822 1
s 629
+ 421 17
s 15825
= 15826 193
refl 15824
law 15828
subst 15827 629 17 1788 15829
addS 616 5
law 15831
subst 15823 15824 168 15830 15832
mp 15820 15821 15833
intro 15834
mp 15802 15818 15835
intro 15836
mp 15805 15806 15837
intro 15838
mp 15791 1788 15839
intro 15840
+ 600 0
= 15842 329
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 9663 15847
imp 15848 89
spec 15789 0 1788
spec 483 112 1788
mp 9663 1788 15851
* 329 193
+ 15853 0
= 15854 168
spec 15844 193 1788
* 420 6
+ 15857 0
= 15858 1
+ 616 329
+ 421 420
= 15861 1
+ 64 1
+ 64 168
= 15863 15864
= 1 420
subst 14323 6 329 1788 14553
refl 329
law 15868
subst 15866 329 6 15867 15869
+ 58 6
refl 15871
law 15872
subst 15865 6 329 15870 15873
subst 15862 15819 168 15833 15874
mulS 329 1
law 15876
add0 15853
law 15878
subst 15859 15853 15860 15877 15879
subst 15859 15860 168 15875 15880
mp 15855 15856 15881
intro 15882
mp 15846 15852 15883
intro 15884
mp 15849 15850 15885
intro 15886
mp 15791 1788 15887
intro 15888
mp 15793 15841 15889
intro 15890
dne 15891
mp 15791 1788 15892
intro 15893
gen 15894
mp 727 15780 15895
intro 15896
dne 15897
intro 15898
mp 628 1788 1788
intro 15900
intro 15901
mp 730 1788 15902
intro 15903
dne 15904
mp 628 15899 15905
mp 15774 1788 15906
intro 15907
gen 15908
mp 733 1788 15909
intro 15910
dne 15911
intro 15912
gen 15913
mp 15719 15763 15914
gen 15915
mp 736 15707 15916
intro 15917
= 5 51
= 17 51
= 563 7410
imp 15921 89
all 15922
imp 15923 89
+ 7415 127
= 112 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
= 112 1
imp 7423 15933
imp 15932 15934
= 169 7372
imp 15936 89
all 15937
imp 15938 89
+ 7377 17
= 127 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15939 15945
imp 15946 89
= 7 7372
imp 15948 89
all 15949
imp 15950 89
+ 7377 5
= 127 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 15951 15957
imp 15958 89
imp 15959 104
imp 15947 15960
all 15961
= 395 664
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 662 15967
imp 15968 89
= 395 676
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 675 15974
imp 15975 89
imp 15976 104
imp 15969 15977
all 15978
all 15979
all 15980
spec 689 5 1788
spec 15981 1 15982
spec 687 0 15983
spec 15962 17 15984
spec 15935 51 15985
mp 342 15986 1788
mp 232 15987 1788
intro 15988
mp 342 1788 1788
intro 15990
intro 15991
mp 710 1788 15992
intro 15993
dne 15994
mp 342 15989 15995
intro 15996
mp 709 1788 1788
intro 15998
intro 15999
mp 710 1788 16000
intro 16001
dne 16002
mp 709 15997 16003
intro 16004
mp 711 1788 1788
intro 16006
intro 16007
mp 713 1788 16008
intro 16009
dne 16010
mp 711 16005 16011
intro 16012
mp 713 1788 8048
intro 16014
dne 16015
mp 232 16013 16016
intro 16017
mp 714 16018 1788
mp 15920 1788 16019
intro 16020
gen 16021
mp 716 1788 16022
intro 16023
dne 16024
mp 15919 1788 16025
intro 16026
gen 16027
mp 719 1788 16028
intro 16029
dne 16030
intro 16031
gen 16032
gen 16033
mp 724 15918 16034
intro 16035
+ 1032 17
= 16037 252
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 662 16042
imp 16043 89
+ 9716 112
= 16045 395
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 9532 16050
imp 16051 89
= 7 8900
imp 16053 89
all 16054
imp 16055 89
+ 9716 5
= 16057 395
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 16056 16062
imp 16063 89
imp 16064 2923
imp 16052 16065
+ 9728 17
= 16067 309
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 8935 16072
imp 16073 89
= 7 8931
imp 16075 89
all 16076
imp 16077 89
+ 9728 5
= 16079 309
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 16078 16084
imp 16085 89
imp 16086 104
imp 16074 16087
all 16088
= 617 400
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 615 16094
imp 16095 89
= 629 400
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 628 16101
imp 16102 89
imp 16103 104
imp 16096 16104
all 16105
all 16106
spec 641 127 1788
spec 16107 237 16108
spec 16089 5 16109
spec 16066 1 16110
+ 8905 5
= 395 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16056 16117
imp 16118 89
imp 16119 16064
+ 9750 5
= 16121 309
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 1075 16126
imp 16127 89
imp 1084 16128
all 16129
= 400 244
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 242 16135
imp 16136 89
= 644 400
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 242 16142
imp 16143 89
imp 16137 16144
all 16145
all 16146
spec 655 127 1788
spec 16147 112 16148
spec 16130 17 16149
spec 16120 5 16150
mp 671 16151 1788
mp 16044 16111 16152
spec 16120 1 16150
mp 683 16154 1788
mp 15617 16153 16155
intro 16156
intro 16157
gen 16158
gen 16159
gen 16160
gen 16161
gen 16162
mp 690 16036 16163
intro 16164
mp 250 1788 15667
intro 16166
dne 16167
mp 242 1788 16168
spec 16039 1 1788
= 15680 1
subst 16171 244 127 9473 15687
mp 645 16170 16172
intro 16173
mp 16041 1788 16174
intro 16175
gen 16176
mp 247 9463 16177
intro 16178
dne 16179
mp 648 16169 16180
intro 16181
intro 16182
gen 16183
gen 16184
gen 16185
gen 16186
mp 656 16165 16187
intro 16188
imp 602 89
all 16190
= 598 15825
= 10092 5643
= 127 112
imp 16193 16194
= 5622 13
= 252 5
imp 16196 16197
all 16198
spec 46 112 1788
spec 16199 17 16200
spec 16195 421 16201
+ 13309 127
= 16203 1
= 395 1
+ 12849 112
+ 13309 112
= 16206 16207
= 330 531
imp 16209 89
all 16210
imp 16211 89
= 563 748
imp 16213 89
all 16214
imp 16215 89
+ 532 112
= 16217 395
+ 12849 127
= 16219 395
imp 16220 204
imp 16218 16221
imp 16216 16222
= 1557 3009
imp 16224 89
all 16225
imp 16226 89
+ 1449 127
= 16228 309
* 748 1
+ 16230 252
= 16231 309
imp 16232 204
imp 16229 16233
imp 16227 16234
all 16235
= 2095 3120
imp 16237 89
all 16238
imp 16239 89
+ 3010 252
= 16241 400
* 3009 1
+ 16243 17
= 16244 400
imp 16245 204
imp 16242 16246
imp 16240 16247
all 16248
all 16249
= 563 3880
imp 16251 89
all 16252
imp 16253 89
+ 3359 112
= 16255 511
* 3120 1
+ 16257 17
= 16258 511
imp 16259 204
imp 16256 16260
imp 16254 16261
all 16262
all 16263
all 16264
= 598 1509
= 601 1509
imp 16267 204
imp 16266 16268
imp 597 16269
all 16270
all 16271
all 16272
all 16273
spec 610 252 1788
spec 16274 127 16275
spec 16265 17 16276
spec 16250 112 16277
spec 16236 1 16278
spec 16223 5 16279
mp 16212 16280 1788
mp 602 16281 1788
mp 599 16282 1788
mp 108 2927 16283
= 1557 748
imp 16285 89
all 16286
imp 16287 89
= 16203 395
= 16206 395
imp 16290 451
imp 16289 16291
imp 16288 16292
= 2095 3009
imp 16294 89
all 16295
imp 16296 89
+ 1449 252
= 16298 309
+ 16230 127
= 16300 309
imp 16301 204
imp 16299 16302
imp 16297 16303
all 16304
= 3041 3120
imp 16306 89
all 16307
imp 16308 89
+ 3010 395
= 16310 400
imp 16311 16246
imp 16309 16312
all 16313
all 16314
spec 16265 112 16276
spec 16315 17 16316
spec 16305 5 16317
spec 16293 1 16318
mp 597 16319 1788
mp 599 16320 1788
mp 602 16321 1788
mp 204 16284 16322
subst 5530 5 1 16323 5532
subst 3475 1 5 16324 3520
refl 15825
law 16326
subst 16208 5 1 16325 16327
= 1 16217
refl 601
law 16330
subst 16329 601 252 1788 16331
subst 16205 601 15825 16328 16332
subst 16204 252 15825 16333 1788
mp 16192 16202 16334
mp 6156 1788 16335
intro 16336
gen 16337
mp 16191 1788 16338
intro 16339
dne 16340
mp 37 1788 16341
intro 16342
gen 16343
mp 620 1788 16344
intro 16345
dne 16346
intro 16347
mp 633 1788 1788
intro 16349
intro 16350
mp 635 1788 16351
intro 16352
dne 16353
mp 633 16348 16354
intro 16355
mp 635 1788 15902
intro 16357
dne 16358
mp 628 16356 16359
intro 16360
mp 636 16361 1788
intro 16362
mp 621 1788 1788
intro 16364
intro 16365
mp 623 1788 16366
intro 16367
dne 16368
mp 621 16363 16369
intro 16370
mp 615 1788 1788
intro 16372
intro 16373
mp 623 1788 16374
intro 16375
dne 16376
mp 615 16371 16377
intro 16378
mp 624 16379 1788
intro 16380
intro 16381
gen 16382
gen 16383
gen 16384
gen 16385
mp 642 16189 16386
intro 16387
s 16203
+ 16389 1
= 16390 16203
imp 16391 89
all 16392
imp 16393 89
spec 181 598 1788
+ 16217 1
= 16396 16203
imp 16397 89
all 16398
imp 16399 89
= 16390 16217
imp 16401 89
all 16402
imp 16403 89
+ 15495 252
s 16405
+ 16406 1
+ 15026 127
= 16407 16408
imp 16409 89
all 16410
imp 16411 89
+ 16408 1
= 16413 5
imp 16414 89
all 16415
imp 16416 89
= 16407 5
imp 16418 89
all 16419
imp 16420 89
imp 16417 16421
imp 16412 16422
* 3009 127
+ 16424 395
s 16425
+ 16426 1
= 16427 17
imp 16428 89
all 16429
imp 16430 89
= 16427 5
imp 16432 89
all 16433
imp 16434 89
imp 108 16435
imp 16431 16436
all 16437
s 598
spec 125 16439 1788
spec 16438 601 16440
spec 16423 598 16441
+ 13309 531
+ 16443 1
= 16444 16217
imp 16445 89
all 16446
imp 16447 89
= 16390 16443
imp 16449 89
all 16450
imp 16451 89
+ 15495 748
= 16407 16453
imp 16454 89
all 16455
imp 16456 89
+ 16453 1
= 16458 5
imp 16459 89
all 16460
imp 16461 89
imp 16462 16421
imp 16457 16463
spec 16438 15861 16440
spec 16464 601 16465
+ 13309 420
+ 16467 1
= 16468 16443
imp 16469 89
all 16470
imp 16471 89
= 16390 16467
imp 16473 89
all 16474
imp 16475 89
+ 15495 531
= 16407 16477
imp 16478 89
all 16479
imp 16480 89
+ 16477 1
= 16482 5
imp 16483 89
all 16484
imp 16485 89
imp 16486 16421
imp 16481 16487
+ 421 329
spec 16438 16489 16440
spec 16488 15861 16490
= 16439 16489
= 16389 1
imp 16493 16421
spec 110 16439 1788
spec 16494 16489 16495
= 1 16467
addS 421 112
law 16498
refl 16489
law 16500
subst 16497 16489 16439 16499 16501
mp 16492 16496 16502
mp 16476 16491 16503
+ 13309 1
= 16505 13309
imp 16506 89
all 16507
imp 16508 89
+ 15495 1
= 16510 15495
imp 16511 89
all 16512
imp 16513 89
+ 15495 5
= 16482 16515
imp 16516 89
all 16517
imp 16518 89
imp 2402 16519
imp 16514 16520
+ 16424 1
= 16522 16424
imp 16523 89
all 16524
imp 16525 89
+ 16424 17
+ 16527 1
+ 16424 5
= 16528 16529
imp 16530 89
all 16531
imp 16532 89
imp 108 16533
imp 16526 16534
all 16535
+ 7909 1
= 16537 112
imp 16538 89
all 16539
imp 16540 89
+ 7909 17
+ 16542 1
= 16543 135
imp 16544 89
all 16545
imp 16546 89
imp 108 16547
imp 16541 16548
all 16549
all 16550
spec 144 421 1788
spec 16551 421 16552
spec 16536 329 16553
spec 16521 420 16554
spec 92 421 1788
mp 16509 16555 16556
mp 597 16557 1788
mp 16472 16504 16558
mp 16452 16466 16559
+ 532 1
= 16561 16217
imp 16562 89
all 16563
imp 16564 89
= 16444 532
imp 16566 89
all 16567
imp 16568 89
= 16458 15026
imp 16570 89
all 16571
imp 16572 89
= 15027 5
imp 16574 89
all 16575
imp 16576 89
imp 16577 16462
imp 16573 16578
+ 16424 3009
+ 16580 1
= 16581 17
imp 16582 89
all 16583
imp 16584 89
= 16581 5
imp 16586 89
all 16587
imp 16588 89
imp 108 16589
imp 16585 16590
all 16591
spec 125 15861 1788
spec 16592 600 16593
spec 16579 601 16594
* 531 168
+ 16596 1
= 16597 532
imp 16598 89
all 16599
imp 16600 89
= 16444 16596
imp 16602 89
all 16603
imp 16604 89
* 748 329
= 16458 16606
imp 16607 89
all 16608
imp 16609 89
+ 16606 1
= 16611 5
imp 16612 89
all 16613
imp 16614 89
imp 16615 16462
imp 16610 16616
spec 16592 15857 16593
spec 16617 600 16618
= 15861 15857
= 16443 1
imp 16621 16462
spec 110 15861 1788
spec 16622 15857 16623
= 1 16596
mulS 420 5
law 16626
refl 15857
law 16628
subst 16625 15857 15861 16627 16629
mp 16620 16624 16630
mp 16605 16619 16631
= 16611 1449
imp 16633 89
all 16634
imp 16635 89
imp 2390 16636
imp 15494 16637
= 3041 3009
imp 16639 89
all 16640
imp 16641 89
= 15036 3010
imp 16643 89
all 16644
imp 16645 89
imp 108 16646
imp 16642 16647
all 16648
= 3121 112
imp 16650 89
all 16651
imp 16652 89
* 3120 17
+ 16654 1
= 16655 148
imp 16656 89
all 16657
imp 16658 89
imp 108 16659
imp 16653 16660
all 16661
all 16662
spec 157 420 1788
spec 16663 420 16664
spec 16649 6 16665
spec 16638 1 16666
mp 15490 16667 15528
mp 186 16668 1788
mp 16601 16632 16669
mp 16569 16595 16670
= 601 601
spec 16563 17 1788
mp 16672 16673 16331
intro 16674
mp 16565 16671 16675
mp 16448 16560 16676
mp 16404 16442 16677
= 601 598
= 16217 1
imp 16680 16417
spec 110 601 1788
spec 16681 598 16682
= 1 16203
refl 598
law 16685
subst 16684 598 252 1788 16686
subst 16680 252 598 16687 1788
mp 16679 16683 16688
mp 16400 16678 16689
mp 16394 16395 16690
intro 16691
imp 204 89
spec 485 5 3643
mp 16693 16694 1788
mp 186 16692 16695
intro 16696
dne 16697
intro 16698
intro 16699
intro 16700
gen 16701
gen 16702
gen 16703
gen 16704
gen 16705
gen 16706
mp 611 16388 16707
intro 16708
imp 3462 1253
imp 1500 16710
spec 6532 112 6533
spec 16711 51 16712
mp 495 16713 1788
mp 503 16714 1788
mp 6526 6527 16715
intro 16716
dne 16717
intro 16718
mp 504 1788 16719
= 113 0
imp 16721 89
all 16722
imp 16723 89
imp 1117 308
imp 945 16725
spec 2712 17 2713
spec 16726 0 16727
mp 499 16728 1788
imp 15933 1117
spec 110 17 1788
spec 16730 0 16731
mp 505 16732 1788
mp 16724 16729 16733
mp 1302 6554 16734
intro 16735
dne 16736
intro 16737
mp 506 1788 16738
spec 574 1 1788
mp 456 8861 1788
intro 16741
mp 459 7125 16742
intro 16743
mp 462 16740 16744
intro 16745
intro 16746
intro 16747
mp 578 16739 16748
intro 16749
mp 581 16720 16750
intro 16751
intro 16752
intro 16753
intro 16754
intro 16755
intro 16756
gen 16757
gen 16758
gen 16759
gen 16760
mp 593 16709 16761
intro 16762
mp 186 1788 16695
intro 16764
dne 16765
intro 16766
gen 16767
gen 16768
mp 491 16763 16769
intro 16770
imp 3475 89
spec 209 5 11947
imp 912 451
spec 206 5 1788
spec 16774 1 16775
mp 200 16776 1788
mp 204 16773 16777
spec 14452 1 14453
subst 3475 1 5 1788 3520
mp 104 16779 16780
mp 108 1788 16781
intro 16782
mp 16772 16778 16783
intro 16784
gen 16785
gen 16786
mp 487 16771 16787
intro 16788
imp 97 483
spec 175 0 1788
spec 16790 1 16791
mp 97 16792 4420
gen 16793
mp 484 16789 16794
intro 16795
mp 470 1788 1788
intro 16797
intro 16798
mp 472 1788 16799
intro 16800
dne 16801
mp 467 1788 1788
intro 16803
intro 16804
mp 469 16802 16805
intro 16806
dne 16807
mp 383 16808 1788
mp 387 16809 1788
intro 16810
intro 16811
intro 16812
gen 16813
gen 16814
gen 16815
mp 479 16796 16816
intro 16817
imp 709 276
imp 16819 89
imp 16820 89
imp 232 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
= 7 7409
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 308 16834
imp 16835 89
imp 16836 89
imp 16829 16837
imp 16838 89
spec 366 51 1788
spec 287 5 1788
mp 16829 1788 16841
= 1 7409
refl 218
law 16844
subst 16843 218 5 11542 16845
subst 186 5 218 16846 1788
mp 16833 8769 16847
intro 16848
mp 16836 16842 16849
intro 16850
mp 16839 16840 16851
intro 16852
intro 16853
intro 16854
mp 370 6522 16855
intro 16856
mp 373 6521 16857
intro 16858
intro 16859
gen 16860
gen 16861
mp 379 16818 16862
intro 16863
= 51 225
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 223 16869
imp 16870 89
= 51 244
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 242 16876
imp 16877 89
s 452
+ 16879 1
= 16880 258
imp 16881 89
all 16882
imp 16883 89
+ 263 452
= 51 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 16884 16890
imp 16891 89
imp 16878 16892
imp 236 16893
all 16894
all 16895
imp 16871 89
imp 16896 16897
imp 16898 89
imp 16899 89
imp 16871 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
spec 285 51 1788
s 12238
= 217 16907
imp 16908 89
all 16909
imp 16910 89
* 1 16907
+ 16912 51
= 51 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16911 16918
imp 16919 89
* 168 51
s 16921
= 7 16922
imp 16923 89
all 16924
imp 16925 89
* 1 16922
+ 16927 5
= 51 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16926 16933
imp 16934 89
+ 14880 1
* 256 51
s 16937
= 16936 16938
imp 16939 89
all 16940
imp 16941 89
* 1 16938
+ 16943 355
= 51 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 16942 16949
imp 16950 89
imp 16935 16951
imp 236 16952
all 16953
all 16954
imp 16920 89
imp 16955 16956
imp 16957 89
imp 16958 89
imp 16920 16959
imp 16960 89
spec 16903 51 1788
+ 216 0
= 16963 16907
spec 16909 0 1788
= 16963 1
+ 51 51
= 1 16907
= 16907 1
= 1 16967
= 16967 1
+ 51 0
s 16972
= 16973 193
add0 51
law 16975
refl 16973
law 16977
subst 16974 16972 51 16976 16978
addS 51 0
law 16980
subst 16971 16973 216 16979 16981
refl 16967
law 16983
subst 16970 16967 216 16982 16984
= 16907 193
refl 16907
law 16987
subst 16986 12238 51 12253 16988
subst 16969 216 16967 16985 16989
subst 16968 16907 16967 16990 16988
+ 16967 0
add0 16967
law 16993
= 16963 12707
refl 16963
law 16996
subst 16995 216 16967 16985 16997
subst 16966 16992 16967 16994 16998
subst 16966 16967 16907 16991 16999
mp 16964 16965 17000
intro 17001
mp 16911 1788 17002
* 0 16907
+ 17004 51
= 51 17005
spec 16915 0 1788
= 1 17005
= 17005 1
+ 0 51
spec 3 51 1788
= 17005 12702
= 17004 1
* 0 16967
spec 49 16967 1788
= 17004 48
refl 17004
law 17017
subst 17016 16907 16967 16990 17018
subst 17013 17014 0 17015 17019
refl 17005
law 17021
subst 17012 17004 0 17020 17022
subst 17009 17010 51 17011 17023
subst 17008 17005 51 17024 17022
mp 17006 17007 17025
intro 17026
mp 16917 17003 17027
intro 17028
mp 16920 1788 17029
mp 16955 1788 8856
mp 16920 17031 17029
intro 17032
mp 16958 17030 17033
intro 17034
mp 16961 16962 17035
intro 17036
mp 16905 16906 17037
intro 17038
gen 17039
mp 288 16864 17040
intro 17041
spec 2794 1 2796
spec 11723 5 17043
spec 7732 1 7733
mp 108 17045 1788
mp 187 17046 1788
mp 186 17044 17047
mp 204 17048 1788
mp 2769 2770 17049
intro 17050
dne 17051
intro 17052
intro 17053
gen 17054
gen 17055
mp 215 17042 17056
intro 17057
spec 838 1 1788
+ 420 5
= 17060 1
= 1 133
refl 135
law 17063
subst 17062 135 17 1788 17064
subst 6160 17 135 17065 6168
= 17060 128
+ 51 5643
+ 112 193
+ 127 6
= 1 17070
= 17070 1
+ 127 10301
= 17073 1
+ 51 5696
= 17075 304
spec 10531 1 10532
refl 5675
law 17078
subst 17076 113 5643 17077 17079
+ 127 304
+ 51 128
= 17081 17082
spec 10543 51 10544
spec 17083 1 17084
subst 17074 5675 17068 17080 17085
= 17070 128
refl 17069
law 17088
subst 17087 193 304 12721 17089
subst 17072 5674 17068 17086 17090
subst 17071 17069 17068 17091 17089
+ 5616 1
+ 5672 5
= 17094 1
+ 5672 1
= 17096 17082
spec 12113 112 12114
spec 17097 1 17098
subst 17095 5675 17068 17080 17099
= 17060 13
refl 330
law 17102
subst 17101 329 5616 11129 17103
subst 17061 17093 17068 17100 17104
subst 17061 17068 17069 17092 17105
subst 17067 193 5 6441 17106
subst 17061 135 17 17066 17107
mp 1662 17059 17108
intro 17109
mp 840 1788 17110
intro 17111
gen 17112
mp 196 6434 17113
intro 17114
dne 17115
mp 1665 1788 17116
intro 17117
= 112 113
subst 17119 0 1 4717 5364
subst 15933 25 5 1788 17120
mp 37 1788 17121
intro 17122
dne 17123
mp 1665 1788 17124
intro 17125
mp 192 17118 17126
intro 17127
dne 17128
mp 1665 1788 17129
intro 17130
gen 17131
mp 107 1788 17132
intro 17133
dne 17134
intro 17135
intro 17136
gen 17137
gen 17138
mp 211 17058 17139
intro 17140
= 8 168
imp 17142 89
all 17143
imp 17144 89
imp 488 17145
all 17146
imp 206 17147
all 17148
imp 97 89
imp 17150 1306
all 17151
ind 206
mp 97 1788 4420
intro 17154
dne 17155
intro 17156
gen 17157
mp 17152 17153 17158
= 25 329
imp 17160 89
all 17161
imp 17162 89
spec 175 1 1788
spec 174 17 17164
imp 2422 562
spec 17166 1 1788
= 563 6
imp 17168 89
all 17169
imp 17170 89
imp 1117 17171
spec 175 17 1788
spec 17172 1 17173
mp 121 17174 1788
subst 1669 193 5 6441 17175
mp 1665 1788 17176
intro 17177
mp 912 17167 17178
mp 451 17165 17179
subst 6717 193 5 6441 17180
mp 17163 1788 17181
intro 17182
gen 17183
mp 196 6434 17184
intro 17185
dne 17186
mp 17145 1788 17187
intro 17188
spec 97 6 1788
subst 1263 0 1 4717 17190
mp 17145 1788 17191
intro 17192
mp 192 17189 17193
intro 17194
dne 17195
intro 17196
gen 17197
intro 17198
gen 17199
mp 17149 17159 17200
mp 207 17141 17201
intro 17202
= 193 0
imp 17204 89
= 6 193
imp 17206 89
all 17207
imp 17208 89
imp 17205 17209
imp 198 17210
all 17211
imp 297 89
= 0 193
imp 17214 89
all 17215
imp 17216 89
imp 17213 17217
ind 198
mp 297 1788 2314
intro 17220
dne 17221
intro 17222
mp 17218 17219 17223
= 193 193
spec 17207 1 1788
refl 193
law 17227
mp 17225 17226 17228
intro 17229
intro 17230
intro 17231
gen 17232
mp 17212 17224 17233
mp 199 17203 17234
intro 17235
mp 186 17044 1788
spec 110 1 1788
spec 109 5 17238
subst 5530 5 1 1788 5532
mp 3475 17239 17240
mp 204 17237 17241
mp 2769 2770 17242
intro 17243
intro 17244
gen 17245
gen 17246
mp 190 17236 17247
intro 17248
nz 1
law 17250
+ 5 193
= 17252 12677
+ 1 6
= 17254 12707
imp 17255 1254
+ 1 168
= 17257 13
= 168 5
imp 17258 17259
all 17260
spec 46 193 1788
spec 17261 0 17262
spec 17256 5 17263
+ 17 6
= 17265 1
= 1 5357
refl 12677
law 17268
subst 17267 12677 5 12681 17269
subst 12657 5 12677 17270 1788
+ 17 10301
= 17272 1
+ 17 304
= 17274 12666
spec 10385 51 10386
spec 17275 1 17276
subst 17273 11584 12654 12664 17277
= 17265 25
refl 17252
law 17280
subst 17279 193 304 12721 17281
subst 17266 11583 12654 17278 17282
subst 17266 12654 7 12696 17283
subst 17266 7 12677 17271 17284
mp 17253 17264 17285
mp 17204 17251 17286
mp 89 1788 17287
intro 17288
gen 17289
mp 179 1788 17290
intro 17291
dne 17292
intro 17293
gen 17294
mp 182 17249 17295
intro 17296
spec 14563 1 1788
+ 329 5
= 17299 193
= 1 135
refl 25
law 17302
subst 17301 25 5 1788 17303
subst 5530 5 25 17304 5532
= 17299 1
+ 51 42
s 25
s 135
= 1 17309
= 17309 1
+ 42 51
+ 5 112
+ 17313 51
= 17314 1
+ 1 5614
spec 11585 17 11587
+ 1 5642
+ 5 5647
= 17319 8
refl 17318
law 17321
subst 17320 5642 5614 5646 17322
+ 17313 1
= 17324 10383
spec 22 17 10088
spec 17325 51 17326
subst 17315 17318 17316 17323 17327
subst 17315 17316 17307 17317 17328
s 42
= 1 17314
+ 42 0
s 17332
+ 17313 0
s 17334
= 17335 193
add0 42
law 17337
refl 17333
law 17339
subst 17336 17332 42 17338 17340
addS 42 0
law 17342
subst 17315 17333 17330 17341 17343
refl 17312
law 17345
subst 17331 17312 17330 17344 17346
= 17309 193
spec 5644 1 5645
refl 17308
law 17350
subst 17348 25 42 17349 17351
subst 17311 17330 17312 17347 17352
subst 17311 17312 17307 17329 17353
subst 17310 17308 17307 17354 17351
+ 5616 5
= 17356 1
+ 51 135
= 17358 304
refl 12666
law 17360
subst 17359 25 42 17349 17361
= 17093 5675
spec 12113 17 12114
spec 17363 1 17364
subst 17357 12666 17307 17362 17365
= 17299 13
refl 169
law 17368
subst 17367 168 5614 5662 17369
subst 17306 12665 17307 17366 17370
subst 17306 17307 17308 17355 17371
subst 17300 25 5 17305 17372
mp 170 17298 17373
intro 17374
mp 14565 1788 17375
intro 17376
gen 17377
mp 107 1788 17378
intro 17379
dne 17380
intro 17381
gen 17382
gen 17383
mp 176 17297 17384
intro 17385
spec 130 1 1788
+ 113 5
= 17388 18
= 5697 113
= 5696 112
imp 17390 17391
= 8310 8
= 8309 5
imp 17393 17394
all 17395
spec 40 113 1788
spec 17396 17 17397
spec 17392 5 17398
+ 5696 17
= 17400 1
+ 1 17313
+ 133 5
= 1 17403
= 17403 1
+ 5609 5
= 17406 1
+ 5 5643
spec 32 112 10401
+ 17 5696
= 17410 25
refl 10383
law 17412
subst 17411 113 5643 17077 17413
+ 5609 1
+ 17 128
= 17415 17416
spec 10046 112 10047
spec 17417 1 17418
subst 17407 10383 17408 17414 17419
subst 17407 17408 17402 17409 17420
= 17403 13
spec 10531 5 10532
refl 159
law 17424
subst 17422 135 17313 17423 17425
subst 17405 17324 17402 17421 17426
subst 17404 159 17402 17427 17425
+ 5643 5
+ 5 127
+ 17430 17
= 17431 1
+ 1 135
+ 5 133
= 17434 8
refl 17433
law 17436
subst 17435 135 17313 17423 17437
+ 17430 1
= 17439 5678
spec 22 112 10088
spec 17440 5 17441
subst 17432 17433 17402 17438 17442
= 17400 42
refl 17388
law 17445
subst 17444 113 5643 17077 17446
subst 17401 17429 17402 17443 17447
subst 17401 17402 159 17428 17448
subst 17401 159 18 1788 17449
mp 17389 17399 17450
mp 114 17387 17451
intro 17452
mp 132 1788 17453
intro 17454
gen 17455
mp 162 1788 17456
intro 17457
dne 17458
intro 17459
gen 17460
gen 17461
gen 17462
mp 167 17386 17463
intro 17464
= 14950 146
imp 17466 89
all 17467
imp 17468 89
= 14962 1403
imp 17470 89
all 17471
imp 17472 89
+ 355 4739
+ 1403 17474
= 17475 146
spec 17471 17474 1788
+ 2776 64
+ 5456 17478
= 17479 798
= 1 9934
refl 1037
law 17482
subst 17481 1037 127 1788 17483
subst 9470 127 1037 17484 9472
* 9934 5
+ 2776 17486
+ 5456 17487
* 9934 1
= 17488 17489
= 1 5696
refl 113
law 17492
subst 17491 113 17 1788 17493
subst 6160 17 113 17494 6168
= 17488 1
+ 355 1219
+ 3822 17497
+ 64 17498
* 1037 113
* 9934 5696
= 1 17501
= 17501 1
+ 5 252
* 17504 5643
+ 17 395
* 17506 17430
= 17507 1
+ 64 355
+ 3822 1219
+ 17509 17510
+ 1307 2776
+ 691 7153
+ 17512 17513
= 17514 1
+ 355 17510
+ 64 17516
+ 2776 17513
+ 1307 17518
= 17519 10793
+ 2776 3798
+ 691 2781
= 17521 17522
spec 13128 3822 13129
spec 17523 1219 17524
refl 17517
law 17526
subst 17520 17516 17498 17525 17527
+ 17512 1
+ 1307 2781
= 17529 17530
spec 10902 355 10903
spec 17531 17510 17532
subst 17515 17517 17499 17528 17533
* 5 5643
* 252 5643
+ 17535 17536
* 17 17430
* 395 17430
+ 17538 17539
= 17540 1
+ 17509 17536
+ 17512 17539
= 17543 17529
= 17539 1
+ 4744 1403
+ 10608 5456
= 17547 1
+ 3822 1403
+ 691 5456
= 17550 3798
spec 10615 112 10616
refl 17549
law 17553
subst 17551 1403 1219 17552 17554
+ 1 5456
= 17547 17556
refl 17546
law 17558
subst 17557 4744 3822 10617 17559
subst 17548 17549 17510 17555 17560
* 395 8
+ 10608 10614
= 17562 17563
* 309 8
* 309 5
+ 17566 13272
= 17565 17567
all 17568
spec 74 252 1788
spec 17569 1 17570
spec 17564 112 17571
subst 17545 17546 17510 17561 17572
refl 17542
law 17574
subst 17544 17536 17510 17573 17575
+ 1 17539
= 17540 17577
= 17538 1
+ 59 355
+ 69 2776
= 17581 12966
refl 17580
law 17583
subst 17582 59 64 12158 17584
spec 10155 1 10156
spec 72 112 17586
subst 17579 17580 17509 17585 17587
refl 17537
law 17589
subst 17578 17535 17509 17588 17590
subst 17541 17542 17511 17576 17591
* 17506 1
+ 70 10614
= 17593 17594
* 135 1
+ 882 59
= 17596 17597
all 17598
spec 80 5 1788
spec 17599 252 17600
spec 17595 5643 17601
subst 17508 17537 17511 17592 17602
subst 17508 17511 17499 17534 17603
* 17504 113
* 17506 5696
= 17606 17593
refl 17605
law 17608
subst 17607 113 5643 17077 17609
* 1 5696
= 17501 17611
spec 10246 5 10247
refl 17500
law 17614
subst 17612 1037 17504 17613 17615
subst 17503 17605 17505 17610 17616
subst 17503 17505 17499 17604 17617
subst 17502 17500 17499 17618 17615
+ 3822 355
+ 64 17620
+ 1219 17621
+ 691 2776
+ 1307 17623
+ 7153 17624
= 17625 1
+ 1219 17620
+ 64 17627
+ 7153 17623
+ 1307 17629
= 17630 10793
= 17629 1
+ 1219 355
+ 3822 17633
+ 7153 2776
+ 691 17635
= 17636 3798
+ 7153 1
+ 1 7153
= 17638 17639
spec 15 1219 1788
spec 17640 355 17641
refl 17634
law 17643
subst 17637 17633 17497 17642 17644
+ 7153 3798
+ 691 17638
= 17646 17647
+ 7180 8
+ 7180 1
+ 5 17650
= 17649 17651
all 17652
spec 34 1219 1788
spec 17653 3822 17654
spec 17648 355 17655
subst 17632 17634 17498 17645 17656
refl 17628
law 17658
subst 17631 17627 17498 17657 17659
+ 7153 10793
+ 1307 17638
= 17661 17662
spec 17653 64 17654
spec 17663 17620 17664
subst 17626 17628 17499 17660 17665
* 1037 1
+ 355 17667
+ 1219 17668
+ 7153 17487
= 17670 17638
= 17487 1
+ 64 3822
+ 355 17673
+ 1307 691
+ 2776 17675
= 17676 1
+ 355 3822
+ 64 17678
+ 2776 691
+ 1307 17680
= 17681 10793
spec 12967 3822 12968
refl 17679
law 17684
subst 17682 17678 17620 17683 17685
+ 2776 10793
= 17687 17530
spec 13128 64 13129
spec 17688 3822 17689
subst 17677 17679 17621 17686 17690
= 17487 2781
= 17486 1
* 17504 1
* 17506 5
= 17695 1
+ 59 4744
+ 69 10608
= 17698 1
+ 64 4744
+ 1307 10608
= 17701 10793
refl 17700
law 17703
subst 17702 4744 3822 10617 17704
= 17698 10621
refl 17697
law 17707
subst 17706 59 64 12158 17708
subst 17699 17700 17673 17705 17709
spec 17595 1 17601
subst 17696 17697 17673 17710 17711
= 17486 64
refl 17667
law 17714
subst 17713 1037 17504 17613 17715
subst 17693 17694 17673 17712 17716
refl 17668
law 17718
subst 17692 17667 17673 17717 17719
subst 17672 17674 17621 17691 17720
refl 17669
law 17722
subst 17671 17668 17621 17721 17723
+ 1 17487
= 17488 17725
+ 1403 17668
refl 17727
law 17728
subst 17726 1403 1219 17552 17729
subst 17496 17669 17622 17724 17730
subst 17496 17622 17499 17666 17731
subst 17496 17499 17500 17619 17732
subst 17490 113 17 17495 17733
subst 17480 1037 127 17485 17734
mp 17476 17477 17735
intro 17736
mp 17473 1788 17737
intro 17738
gen 17739
mp 116 1788 17740
intro 17741
dne 17742
mp 17469 1788 17743
intro 17744
gen 17745
mp 131 1788 17746
intro 17747
dne 17748
intro 17749
intro 17750
gen 17751
gen 17752
gen 17753
gen 17754
mp 158 17465 17755
intro 17756
+ 5606 1
= 17758 133
imp 17759 89
all 17760
imp 17761 89
+ 1406 1
= 17763 5606
imp 17764 89
all 17765
imp 17766 89
+ 5606 8
= 17768 133
spec 17765 8 1788
+ 1406 18
= 17771 5643
+ 9934 1
= 17771 17773
= 17771 1
+ 5 5669
+ 1 17776
+ 1037 113
+ 9934 5696
= 1 17779
= 17779 1
+ 17504 5643
+ 17506 17430
= 17783 1
+ 1 5669
+ 5 17785
spec 32 5669 10401
+ 252 5643
+ 5 17788
+ 395 17430
+ 17 17790
= 17791 25
= 17790 1
+ 1 5606
+ 5 1406
= 17795 8
spec 10246 112 10247
refl 17794
law 17798
subst 17796 5606 5669 17797 17799
+ 309 8
+ 5 2137
= 17801 17802
all 17803
spec 34 252 1788
spec 17804 1 17805
spec 5634 112 17806
subst 17793 17794 17785 17800 17807
refl 17789
law 17809
subst 17792 17788 17785 17808 17810
+ 17506 1
+ 17 2048
= 17812 17813
spec 10046 252 10047
spec 17814 5643 17815
subst 17784 17789 17786 17811 17816
subst 17784 17786 17777 17787 17817
+ 17504 113
+ 17506 5696
= 17820 17812
refl 17819
law 17822
subst 17821 113 5643 17077 17823
+ 1 5696
= 17779 17825
refl 17778
law 17827
subst 17826 1037 17504 17613 17828
subst 17781 17819 17782 17824 17829
subst 17781 17782 17777 17818 17830
subst 17780 17778 17777 17831 17828
+ 5669 13
+ 127 395
+ 17834 10098
= 17835 1
+ 1 17504
+ 112 17837
+ 5 17506
+ 127 17839
= 17840 1
+ 112 17504
+ 1 17842
+ 127 17506
+ 5 17844
= 17845 8
+ 127 25
= 17847 17416
spec 10543 5 10544
spec 17848 252 17849
refl 17843
law 17851
subst 17846 17842 17776 17850 17852
spec 5679 17504 10551
subst 17841 17843 17777 17853 17854
+ 252 13
+ 112 17856
+ 395 10098
+ 127 17858
= 17859 128
= 17858 1
+ 1 1037
+ 5 9934
= 17863 8
refl 17862
law 17865
subst 17864 1037 17504 17613 17866
spec 5634 5 17806
subst 17861 17862 17837 17867 17868
refl 17857
law 17870
subst 17860 17856 17837 17869 17871
+ 17834 1
+ 127 2048
= 17873 17874
+ 1037 1
= 17876 10540
all 17877
spec 23 112 1788
spec 17878 252 17879
spec 17875 13 17880
subst 17836 17857 17838 17872 17881
subst 17836 17838 17777 17855 17882
+ 5669 8
+ 17834 18
= 17885 17873
refl 17884
law 17887
subst 17886 8 13 10343 17888
+ 1 18
= 17771 17890
refl 17768
law 17892
subst 17891 5606 5669 17797 17893
subst 17775 17884 17833 17889 17894
subst 17775 17833 17777 17883 17895
subst 17775 17777 17778 17832 17896
subst 17774 113 17 17495 17897
subst 17772 1037 127 17485 17898
mp 17769 17770 17899
intro 17900
mp 17767 1788 17901
intro 17902
gen 17903
mp 116 1788 17904
intro 17905
dne 17906
mp 17762 1788 17907
intro 17908
gen 17909
mp 131 1788 17910
intro 17911
dne 17912
intro 17913
intro 17914
gen 17915
gen 17916
gen 17917
gen 17918
mp 145 17757 17919
intro 17920
= 5677 17
spec 14475 8 1788
+ 252 18
= 17924 1
= 17924 13
= 1 8309
subst 17927 5696 112 1788 8439
refl 112
law 17929
subst 11907 112 5696 17928 17930
+ 1 17430
+ 8309 5
= 1 17933
= 17933 1
+ 8603 5
= 17936 1
+ 5 10092
spec 32 127 10401
+ 17 1037
= 17940 25
spec 5623 1 5624
refl 5678
law 17943
subst 17941 128 10092 17942 17944
+ 8603 1
+ 17 1501
= 17946 17947
spec 10046 127 10047
spec 17948 1 17949
subst 17937 5678 17938 17945 17950
subst 17937 17938 17932 17939 17951
= 17933 13
spec 5623 5 5624
refl 5697
law 17955
subst 17953 5696 17430 17954 17956
subst 17935 17439 17932 17952 17957
subst 17934 5697 17932 17958 17956
+ 127 13
+ 252 10098
= 17961 1
+ 5 8309
= 17963 8
refl 17825
law 17965
subst 17964 5696 17430 17954 17966
spec 5635 1 5636
spec 10542 5 17968
subst 17962 17825 17932 17967 17969
= 17924 1501
refl 5677
law 17972
subst 17971 8 13 10343 17973
subst 17925 17960 17932 17970 17974
subst 17925 17932 5697 17959 17975
subst 17926 5696 112 17931 17976
subst 17925 113 17 17495 17977
mp 17922 17923 17978
intro 17979
mp 14477 1788 17980
intro 17981
gen 17982
mp 116 1788 17983
intro 17984
dne 17985
mp 4429 1788 17986
intro 17987
gen 17988
mp 116 1788 17989
intro 17990
dne 17991
intro 17992
intro 17993
gen 17994
gen 17995
gen 17996
mp 126 17921 17997
intro 17998
= 12677 1
spec 106 0 1788
= 5357 1
subst 18002 5 1 1788 12681
mp 18000 18001 18003
intro 18004
intro 18005
gen 18006
gen 18007
mp 111 17999 18008
intro 18009
= 12702 193
spec 100 51 1788
= 1 6
subst 18013 193 304 12721 17228
subst 12706 304 193 18014 12704
mp 18011 18012 18015
intro 18016
gen 18017
mp 103 18010 18018
intro 18019
spec 95 1 1788
spec 3 1 1788
mp 3 18021 18022
intro 18023
gen 18024
mp 98 18020 18025
intro 18026
= 12707 1
spec 90 0 1788
mp 18028 18029 12711
intro 18030
gen 18031
mp 93 18027 18032
intro 18033
* 69 193
* 5 193
* 17 18036
= 18035 18037
imp 84 18038
all 18039
* 59 0
* 1 0
* 5 18042
= 18041 18043
ind 84
* 69 0
= 18046 1
* 5 0
= 6406 70
= 1 18048
mul0 1
law 18051
refl 18042
law 18053
subst 18050 18042 0 18052 18054
refl 18048
law 18056
subst 18049 0 18042 18055 18057
= 1 6406
mul0 5
law 18060
subst 18059 18048 0 18061 18057
subst 2231 18048 18043 18058 18062
mul0 59
law 18064
subst 18047 0 18043 18063 18065
mp 18044 18045 18066
* 934 6
= 18068 1
+ 82 69
* 934 5
+ 18071 934
= 18072 1
+ 83 69
+ 13380 934
= 18075 1
+ 59 5
* 17 18077
+ 69 17
* 112 18079
= 18080 882
* 17 6
= 1 18082
mulS 5 1
law 18084
refl 18036
law 18086
subst 18083 18036 18077 18085 18087
refl 18078
law 18089
subst 18081 18077 18036 18088 18090
= 1 18080
+ 69 1
* 112 18093
+ 13380 882
= 18094 18095
spec 10968 59 10969
spec 18096 5 18097
subst 18092 18078 18074 18098 18090
subst 18076 18078 18037 18091 18099
= 18072 12463
refl 18070
law 18102
subst 18101 82 83 1788 18103
subst 18073 18074 18037 18100 18104
mulS 69 1
law 18106
subst 18069 18070 18037 18105 18107
intro 18108
gen 18109
mp 18040 18067 18110
gen 18111
gen 18112
mp 87 18034 18113
intro 18114
+ 112 17
* 18116 5
= 18117 1
* 1 18
* 5 18116
= 18120 1
+ 2795 64
+ 355 1307
= 18123 1
+ 70 64
+ 148 1307
= 18126 6355
spec 66 1 1788
spec 65 5 18128
refl 18125
law 18130
subst 18127 64 59 18129 18131
+ 1 1307
= 18123 18133
spec 65 17 18128
refl 18122
law 18136
subst 18134 2795 70 18135 18137
subst 18124 18125 77 18132 18138
* 5 113
+ 355 59
= 18140 18141
spec 73 17 10191
spec 18142 5 18143
subst 18121 18122 77 18139 18144
* 18116 1
* 1 18116
= 18146 18147
spec 66 18 1788
spec 18148 1 18149
subst 18118 18119 77 18145 18150
gen 18151
gen 18152
gen 18153
mp 81 18115 18154
intro 18155
* 17 17252
* 17 193
+ 69 18158
= 18157 18159
imp 72 18160
all 18161
* 5 12707
+ 59 18048
= 18163 18164
ind 72
* 17 12677
= 18167 1
= 69 1
+ 59 0
+ 69 0
= 18171 18093
refl 18170
law 18173
subst 18172 0 18048 18062 18174
= 1 18171
add0 59
law 18177
subst 18176 18170 59 18178 18174
subst 18169 18170 18164 18175 18179
= 18167 70
refl 18163
law 18182
subst 18181 12707 1 12711 18183
subst 18168 59 18164 18180 18184
mp 18165 18166 18185
* 112 17265
= 18187 1
* 17 9
s 18
* 112 18190
= 18191 1
+ 68 17
* 112 18
+ 18194 112
= 18195 1
+ 71 17
+ 934 148
+ 18198 112
= 18199 1
+ 70 17
+ 69 18201
+ 148 112
+ 934 18203
= 18204 2884
* 112 6
= 1 18206
mulS 17 1
law 18208
refl 18158
law 18210
subst 18207 18158 18201 18209 18211
refl 18202
law 18213
subst 18205 18201 18158 18212 18214
+ 18198 1
+ 934 6355
= 18216 18217
+ 5246 5
+ 18219 1
+ 5246 8
= 18220 18221
all 18222
spec 23 69 1788
spec 18223 70 18224
spec 18218 17 18225
subst 18200 18202 18159 18215 18226
= 18195 5643
refl 18193
law 18229
subst 18228 68 71 1788 18230
subst 18196 18197 18159 18227 18231
mulS 17 8
law 18233
subst 18192 18193 18159 18232 18234
= 18187 882
addS 5 1
law 18237
refl 18157
law 18239
subst 18236 17252 9 18238 18240
subst 18188 18189 18159 18235 18241
intro 18242
gen 18243
mp 18162 18186 18244
gen 18245
gen 18246
mp 75 18156 18247
intro 18248
= 18036 15604
imp 65 18250
all 18251
= 18042 48
ind 65
= 18048 1
* 0 5
= 1 18256
spec 49 1 1788
refl 48
law 18259
subst 18257 48 0 18258 18260
subst 18255 0 48 18261 18052
mp 18253 18254 18262
= 18082 1
= 18079 1
+ 64 5
* 6 17
= 1 18267
spec 62 1 1788
spec 61 5 18269
refl 15604
law 18271
subst 18268 15604 18266 18270 18272
= 18079 42
refl 18077
law 18275
subst 18274 59 64 1788 18276
subst 18265 18266 15604 18273 18277
subst 18264 18077 15604 18278 18085
intro 18279
gen 18280
mp 18252 18263 18281
gen 18282
mp 67 18249 18283
intro 18284
* 6 193
+ 18036 193
= 18286 18287
imp 61 18288
all 18289
+ 18042 0
= 15745 18291
ind 61
= 15749 1
+ 18048 0
= 1 18295
add0 18042
law 18297
refl 18291
law 18299
subst 18296 18291 18042 18298 18300
subst 2231 18042 18291 18301 18055
subst 18294 0 18291 18302 15753
mp 18292 18293 18303
* 168 6
= 18305 1
+ 12931 168
= 18307 1
+ 60 6
+ 69 5
+ 18310 168
= 18311 1
+ 60 5
s 18313
+ 18310 17
s 18315
= 18316 1
+ 18077 1
s 18318
+ 18079 5
s 18320
= 18321 1
+ 18077 193
+ 18079 6
= 18324 17254
refl 18323
law 18326
subst 18325 18077 18036 18088 18327
= 1 18324
addS 18077 1
law 18330
subst 18329 18323 18319 18331 18327
subst 18322 18323 18287 18328 18332
= 18316 193
+ 18310 1
+ 18093 5
= 18335 18336
+ 1020 1
+ 2884 5
= 18338 18339
all 18340
spec 29 59 1788
spec 18341 1 18342
spec 18337 5 18343
refl 18314
law 18345
subst 18334 18313 18318 18344 18346
subst 18317 18319 18287 18333 18347
addS 60 5
law 18349
subst 18312 18314 18287 18348 18350
= 18307 17257
subst 18352 58 60 1788 15873
subst 18308 18309 18287 18351 18353
mulS 6 1
law 18355
subst 18306 15871 18287 18354 18356
intro 18357
gen 18358
mp 18290 18304 18359
gen 18360
mp 63 18285 18361
intro 18362
* 51 193
= 18364 193
imp 56 18365
all 18366
* 51 0
= 18368 0
ind 56
mul0 51
law 18371
mp 18369 18370 18372
* 51 6
= 18374 1
+ 55 51
+ 218 51
= 18377 1
+ 55 0
s 18379
+ 218 0
s 18381
= 18382 1
subst 14720 55 1 1788 14722
= 18382 193
add0 55
law 18386
refl 18380
law 18388
subst 18385 18379 55 18387 18389
subst 18383 14713 193 18384 18390
addS 55 0
law 18392
subst 18378 18380 193 18391 18393
mulS 51 1
law 18395
subst 18375 18376 193 18394 18396
intro 18397
gen 18398
mp 18367 18373 18399
mp 57 18363 18400
intro 18401
+ 18042 1
+ 18048 5
= 18404 1
= 18404 13
refl 18403
law 18407
subst 18406 18042 0 18052 18408
subst 18405 2 1 18022 18409
mulS 1 0
law 18411
subst 2900 18403 1 18410 18412
gen 18413
mp 54 18402 18414
intro 18415
* 0 193
= 18417 0
imp 49 18418
all 18419
* 0 0
= 18421 0
ind 49
mul0 0
law 18424
mp 18422 18423 18425
* 0 6
= 18427 1
+ 48 0
+ 18256 0
= 18430 1
add0 48
law 18432
subst 18431 48 0 1788 18433
mulS 0 1
law 18435
subst 18428 18429 0 18434 18436
intro 18437
gen 18438
mp 18420 18426 18439
mp 50 18416 18440
intro 18441
= 113 25
imp 18443 6156
= 128 8
= 127 5
imp 18445 18446
all 18447
spec 40 17 1788
spec 18448 5 18449
spec 18444 1 18450
= 135 1
= 17313 1
spec 14 5 12703
subst 18453 13 8 18454 1788
subst 18452 42 8 18455 17349
mp 36 18451 18456
intro 18457
gen 18458
gen 18459
gen 18460
mp 47 18442 18461
intro 18462
+ 17 193
= 18464 17252
imp 18465 37
imp 38 18466
all 18467
= 12677 12707
imp 18469 104
ind 38
subst 18002 12707 1 12711 1788
subst 2923 12677 1 18472 17270
intro 18473
mp 18470 18471 18474
= 17308 9
inj 25 8
law 18477
+ 112 6
= 18479 1
subst 18480 17252 9 18238 1788
= 1 18479
addS 17 1
law 18483
refl 18464
law 18485
subst 18482 18464 17308 18484 18486
subst 17311 18464 9 18481 18487
mp 18476 18478 18488
mp 36 1788 18489
intro 18490
intro 18491
gen 18492
mp 18468 18475 18493
gen 18494
gen 18495
mp 41 18463 18496
intro 18497
+ 112 18
= 18499 1
+ 18116 5
= 18501 1
+ 10098 1
+ 17 112
+ 18504 1
= 18505 10820
spec 10046 17 10047
spec 18506 1 18507
= 18501 13
spec 5644 5 5645
refl 19
law 18511
subst 18509 18 10098 18510 18512
subst 18502 18503 31 18508 18513
= 1 18501
+ 18116 1
= 18516 10819
spec 5699 5 5700
spec 18517 1 18518
subst 18515 19 20 18519 18512
subst 18500 19 31 18514 18520
gen 18521
gen 18522
gen 18523
mp 35 18498 18524
intro 18525
+ 17 13
+ 135 17
= 1 18528
spec 5699 1 5700
spec 10045 5 18530
refl 26
law 18532
subst 18529 26 18527 18531 18533
= 18499 113
refl 20
law 18536
subst 18535 8 13 10343 18537
subst 18500 18527 26 18534 18538
subst 18502 20 26 18539 18519
gen 18540
gen 18541
gen 18542
mp 30 18526 18543
intro 18544
+ 18 193
+ 17 17252
= 18546 18547
imp 21 18548
all 18549
+ 8 0
+ 5 12707
= 18551 18552
ind 21
+ 18 0
= 18555 1
= 18 25
= 1 12677
refl 12707
law 18559
subst 18558 12707 1 12711 18560
refl 8
law 18562
subst 18557 1 12707 18561 18563
add0 8
law 18565
subst 18556 8 18552 18564 18566
mp 18553 18554 18567
+ 18116 6
= 18569 1
s 19
s 18501
= 18572 1
s 20
s 18499
= 18575 1
+ 17 9
+ 112 18190
= 18578 113
= 1 17265
subst 18580 17252 9 18238 17281
refl 18577
law 18582
subst 18579 9 17252 18581 18583
= 1 18578
addS 17 8
law 18586
subst 18585 18577 18574 18587 18583
subst 18576 18577 18547 18584 18588
= 18572 193
refl 18571
law 18591
subst 18590 19 20 1788 18592
subst 18573 18574 18547 18589 18593
addS 18 1
law 18595
subst 18570 18571 18547 18594 18596
intro 18597
gen 18598
mp 18550 18568 18599
gen 18600
gen 18601
mp 24 18545 18602
intro 18603
= 17252 12649
imp 14 18605
all 18606
= 12707 2
ind 14
+ 0 5
= 1 18610
refl 2
law 18612
subst 18611 2 1 18022 18613
subst 18000 1 2 18614 12711
mp 18608 18609 18615
= 18190 1
s 13
= 1 12652
spec 11 1 1788
spec 10 5 18620
subst 18619 12649 18618 18621 12723
= 18190 193
refl 9
law 18624
subst 18623 8 13 1788 18625
subst 18617 18618 12649 18622 18626
subst 17266 9 12649 18627 18238
intro 18628
gen 18629
mp 18607 18616 18630
gen 18631
mp 16 18604 18632
intro 18633
+ 6 193
s 17252
= 18635 18636
imp 10 18637
all 18638
+ 193 0
= 18640 12708
ind 10
+ 6 0
= 18643 1
subst 17206 1 12707 18561 17228
add0 193
law 18646
subst 18644 193 12708 18645 18647
mp 18641 18642 18648
+ 168 6
= 18650 1
s 7
s 12655
= 18653 1
s 9
s 18190
= 18656 193
refl 18655
law 18658
subst 18657 9 17252 18581 18659
= 18653 193
refl 18652
law 18662
subst 18661 7 9 1788 18663
subst 18654 18655 18636 18660 18664
addS 6 1
law 18666
subst 18651 18652 18636 18665 18667
intro 18668
gen 18669
mp 18639 18649 18670
gen 18671
mp 12 18634 18672
intro 18673
+ 0 193
= 18675 193
imp 3 18676
all 18677
+ 0 0
= 18679 0
ind 3
add0 0
law 18682
mp 18680 18681 18683
+ 0 6
= 18685 1
s 2
s 18610
= 18688 193
refl 18687
law 18690
subst 18689 2 1 1788 18691
addS 0 1
law 18693
subst 18686 18687 193 18692 18694
intro 18695
gen 18696
mp 18678 18684 18697
mp 4 18674 18698"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ (((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∃ n2 : Nat, ((n0 + n2) = n1)))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = (Nat.succ 0)))))))) :=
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
