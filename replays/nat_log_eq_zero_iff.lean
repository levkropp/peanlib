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
imp 147 10
all 148
= 50 22
imp 150 6
all 151
imp 152 6
imp 153 6
+ 22 1
= 155 4
imp 156 6
all 157
imp 158 6
imp 154 159
imp 149 160
imp 160 149
imp 162 6
imp 161 163
imp 164 6
all 165
all 166"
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
* 51 5
s 229
= 228 230
imp 231 89
all 232
imp 233 89
* 1 230
+ 235 51
= 17 236
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
= 169 0
imp 244 89
all 245
imp 246 89
* 168 112
s 248
= 7 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 5
= 127 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n5
* 5 263
s 264
+ 265 1
s 168
* 267 112
s 268
= 266 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 264
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
imp 262 282
imp 247 283
all 284
all 285
imp 243 89
imp 286 287
imp 288 89
imp 289 89
imp 243 290
imp 291 89
imp 292 89
all 293
imp 294 89
imp 295 89
all 296
imp 297 89
all 298
= 25 51
imp 300 89
all 301
imp 302 89
= 0 0
imp 303 304
imp 191 304
= 228 17
imp 307 89
all 308
imp 309 89
+ 51 1
= 311 5
imp 312 89
all 313
imp 314 89
v n7
* 5 316
s 317
+ 318 1
= 319 269
imp 320 89
all 321
imp 322 89
+ 274 317
= 127 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 323 329
imp 330 89
imp 262 331
imp 247 332
all 333
all 334
s 112
+ 336 1
= 337 230
imp 338 89
all 339
imp 340 89
+ 235 112
= 17 342
imp 343 89
all 344
imp 345 89
imp 346 89
imp 341 347
imp 348 89
imp 349 89
imp 335 350
imp 351 89
imp 352 89
imp 243 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
* 5 112
= 169 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 204 367
imp 368 89
imp 369 89
imp 361 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 315 375
imp 310 376
imp 377 89
imp 306 378
imp 379 89
imp 380 89
imp 305 381
imp 382 89
imp 219 383
all 384
all 385
= 228 112
imp 387 89
all 388
imp 389 89
= 311 17
imp 391 89
all 392
imp 393 89
= 113 51
imp 395 89
all 396
imp 397 89
imp 398 191
= 5 0
imp 400 191
v n6
= 169 402
imp 403 89
all 404
imp 405 89
v n8
* 5 407
s 408
+ 409 1
= 410 269
imp 411 89
all 412
imp 413 89
+ 274 408
= 127 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 414 420
imp 421 89
imp 262 422
imp 406 423
all 424
all 425
s 127
* 427 5
s 428
= 337 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 112
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
imp 426 443
imp 444 89
imp 445 89
imp 243 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
= 8 112
imp 455 89
all 456
imp 457 89
* 5 127
= 337 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
imp 466 89
imp 454 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 394 472
imp 390 473
imp 474 89
imp 401 475
imp 476 89
imp 477 89
imp 399 478
imp 479 89
imp 480 472
imp 394 481
imp 390 482
all 483
all 484
all 485
= 311 6
imp 487 89
all 488
imp 489 89
all 490
= 228 127
imp 492 89
all 493
imp 494 89
= 311 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 400
= 17 0
imp 505 400
= 169 316
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 269
imp 515 89
all 516
imp 517 89
+ 274 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 262 526
imp 510 527
all 528
all 529
s 263
* 531 5
s 532
= 337 533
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
imp 243 550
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
+ 427 1
= 563 264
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
imp 463 584
imp 458 585
imp 454 586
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
+ 428 112
= 598 263
* 427 1
+ 600 17
= 601 263
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 336
imp 612 89
all 613
imp 614 89
* 336 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 336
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
* 249 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 253 649
imp 650 89
imp 262 651
all 652
all 653
all 654
all 655
* 336 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 263 664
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
= 263 676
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
* 5 402
s 691
+ 692 1
= 693 269
imp 694 89
all 695
imp 696 89
+ 274 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 262 705
imp 247 706
all 707
all 708
imp 709 350
imp 710 89
imp 711 89
imp 243 712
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
imp 651 262
all 737
all 738
all 739
all 740
imp 262 89
all 742
imp 743 89
all 744
all 745
all 746
s 402
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 332
all 753
all 754
s 427
* 756 5
s 757
= 337 758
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
imp 243 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 423
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 243 789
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
= 311 69
imp 810 89
all 811
imp 812 89
imp 315 813
imp 394 814
all 815
all 816
imp 406 332
all 818
all 819
imp 820 443
imp 821 89
imp 822 89
imp 243 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 315
all 832
all 833
imp 315 834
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
imp 394 847
imp 840 848
all 849
all 850
all 851
all 852
imp 398 400
imp 191 400
= 169 459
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
imp 315 868
imp 390 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 390 877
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
imp 315 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 458 908
imp 315 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 315 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 315 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 315 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 311 127
imp 942 89
all 943
imp 944 89
= 59 263
imp 946 89
all 947
imp 948 89
imp 562 949
imp 315 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 263
s 957
* 958 5
* 336 263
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
imp 315 994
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
imp 394 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 336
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
+ 263 5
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
imp 458 1055
imp 315 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 263
imp 1066 89
all 1067
imp 1068 89
* 168 402
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 316 1077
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
imp 458 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 262 562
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
imp 315 1141
all 1142
all 1143
all 1144
all 1145
* 168 316
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 407 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 262
imp 406 1162
all 1163
all 1164
imp 1165 89
imp 442 1166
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
* 168 407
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
= 263 1125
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
* 112 263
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
imp 243 1237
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
= 228 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 311 168
imp 1256 89
all 1257
imp 1258 89
= 8 336
imp 1260 89
all 1261
imp 1262 89
s 336
+ 1264 1
= 1265 459
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 454 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 390 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 399 1284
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
imp 1296 304
imp 304 304
= 311 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 311 1307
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
imp 303 383
all 1330
all 1331
imp 480 89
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
imp 243 1366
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
imp 406 527
all 1381
all 1382
imp 1383 443
imp 1384 89
imp 1385 89
imp 243 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 407 402
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 263 112
s 1403
+ 1404 1
+ 402 127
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
imp 243 1426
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
= 169 407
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
imp 243 1467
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
= 311 263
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
= 228 263
imp 1497 89
all 1498
imp 1499 89
+ 263 1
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
= 1512 269
imp 1513 89
all 1514
imp 1515 89
+ 274 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 262 1524
imp 1445 1525
all 1526
all 1527
= 337 1450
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
imp 243 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 263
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
= 337 17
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
= 169 51
imp 1597 89
all 1598
imp 1599 89
imp 1600 283
all 1601
all 1602
* 227 5
s 1604
= 337 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 112
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1603 1619
imp 1620 89
imp 1621 89
imp 243 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
all 1630
imp 480 315
imp 117 1632
imp 390 1633
all 1634
all 1635
all 1636
imp 480 191
imp 398 1638
all 1639
all 1640
all 1641
imp 303 191
imp 304 191
= 311 362
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1306 1649
imp 1650 89
imp 1651 89
imp 831 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1302 1657
imp 310 1658
imp 1659 89
imp 1644 1660
imp 1661 89
imp 1662 89
imp 1643 1663
imp 1664 89
imp 1665 191
all 1666
all 1667
imp 503 191
imp 505 191
imp 1394 571
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 499 1675
imp 495 1676
imp 1677 89
imp 1670 1678
imp 1679 89
imp 1680 89
imp 1669 1681
imp 1682 89
imp 1683 104
imp 584 1684
all 1685
all 1686
all 1687
all 1688
imp 219 89
imp 1690 303
all 1638
imp 1691 1692
imp 1692 1691
hyp
imp 310 89
imp 1253 89
imp 1697 1296
spec 225 51 1695
spec 1698 5 1699
= 337 264
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 458 1705
imp 1706 89
imp 1707 89
imp 1394 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 394 1713
imp 495 1714
imp 1715 89
imp 401 1716
imp 1717 89
imp 1718 89
imp 1669 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
spec 1336 5 1695
spec 1724 1 1725
= 0 1
imp 1727 89
imp 315 1728
spec 189 0 1695
spec 1729 1 1730
imp 1683 315
imp 132 1732
imp 495 1733
= 1501 17
imp 1735 89
all 1736
imp 1737 89
imp 1505 191
imp 406 1525
all 1740
all 1741
imp 1742 443
imp 1743 89
imp 1744 89
imp 243 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
= 337 691
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 458 1758
imp 1759 89
imp 1760 89
imp 1753 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 394 1766
imp 1500 1767
imp 1768 89
imp 401 1769
imp 1770 89
imp 1771 89
imp 1739 1772
imp 1773 89
imp 1774 315
imp 1738 1775
imp 1500 1776
all 1777
spec 1636 17 1695
spec 1778 5 1779
spec 1734 1 1780
mp 390 1781 1695
imp 1201 89
= 337 5
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1788 458
spec 225 5 1695
spec 1789 17 1790
mp 1783 1791 1695
mp 117 1782 1792
mp 480 1793 1695
mp 315 1731 1794
= 1 5
imp 1683 191
spec 1797 1 1695
mp 480 1798 1695
refl 1
law 1800
subst 1796 1 0 1799 1801
mp 1727 1795 1802
mp 89 1695 1803
intro 1804
gen 1805
mp 1334 1726 1806
intro 1807
dne 1808
intro 1809
mp 1696 1700 1810
intro 1811
intro 1812
mp 1694 1695 1813
imp 503 1797
imp 1774 191
imp 1505 1816
all 1817
spec 1641 17 1695
spec 1818 5 1819
spec 1815 1 1820
mp 1783 1695 1695
mp 398 1821 1822
mp 480 1823 1695
mp 191 1695 1824
intro 1825
imp 398 304
imp 400 304
imp 247 423
all 1829
all 1830
imp 1831 350
imp 1832 89
imp 1833 89
imp 243 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 467
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 394 1847
imp 390 1848
imp 1849 89
imp 1828 1850
imp 1851 89
imp 1852 89
imp 1827 1853
imp 1854 89
imp 1505 400
imp 1507 400
imp 510 1525
all 1858
all 1859
imp 1860 547
imp 1861 89
imp 1862 89
imp 243 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 1565
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 945 1876
imp 1500 1877
imp 1878 89
imp 1857 1879
imp 1880 89
imp 1881 89
imp 1856 1882
imp 1883 89
imp 1507 191
imp 1753 1565
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 945 1890
imp 1500 1891
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 89
imp 1739 1896
imp 1897 89
imp 1898 104
imp 1884 1899
all 1900
+ 402 1
= 1902 51
imp 1903 89
all 1904
imp 1905 89
imp 1906 400
= 228 402
imp 1908 89
all 1909
imp 1910 89
v n11
* 5 1912
s 1913
+ 1914 1
= 1915 269
imp 1916 89
all 1917
imp 1918 89
+ 274 1913
= 127 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 262 1927
imp 510 1928
all 1929
all 1930
imp 1931 547
imp 1932 89
imp 1933 89
imp 243 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
= 563 317
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 562 1947
imp 1948 89
imp 1949 89
imp 1942 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 499 1955
imp 1911 1956
imp 1957 89
imp 506 1958
imp 1959 89
imp 1960 89
imp 1907 1961
imp 1962 89
imp 1906 191
imp 406 1928
all 1965
all 1966
imp 1967 443
imp 1968 89
imp 1969 89
imp 243 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 1950
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 499 1983
imp 1911 1984
imp 1985 89
imp 1670 1986
imp 1987 89
imp 1988 89
imp 1964 1989
imp 1990 89
imp 1991 104
imp 1963 1992
all 1993
all 1994
spec 1688 17 1695
spec 1995 5 1996
spec 1901 1 1997
spec 1685 0 1998
mp 480 1999 1695
= 7 127
imp 2001 89
all 2002
imp 2003 89
imp 503 304
imp 247 527
all 2006
all 2007
imp 2008 350
imp 2009 89
imp 2010 89
imp 243 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
= 169 264
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 204 2024
imp 2025 89
imp 2026 89
imp 2019 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 315 2032
imp 495 2033
imp 2034 89
imp 306 2035
imp 2036 89
imp 2037 89
imp 2005 2038
imp 2039 89
imp 2004 2040
spec 385 17 1695
spec 2041 5 2042
mp 1201 2043 1695
mp 1855 2000 2044
mp 191 1695 2045
intro 2046
mp 1783 1826 2047
intro 2048
dne 2049
intro 2050
gen 2051
intro 2052
mp 1693 1814 2053
intro 2054
gen 2055
gen 2056
intro 2057
imp 503 89
imp 505 89
= 17 1
imp 458 2061
imp 121 2062
spec 214 5 1695
spec 2063 1 2064
spec 225 1 1695
spec 224 5 2066
imp 1898 1890
imp 945 2068
imp 1500 2069
= 337 317
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 458 2075
imp 2076 89
imp 2077 89
imp 1978 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 394 2083
imp 1911 2084
imp 2085 89
imp 401 2086
imp 2087 89
imp 2088 89
imp 1964 2089
imp 2090 89
imp 2091 2083
imp 394 2092
imp 1911 2093
all 2094
spec 485 112 1695
spec 2095 17 2096
spec 2070 5 2097
mp 495 2098 1695
mp 499 2099 1695
mp 584 2100 1695
= 563 127
imp 2102 89
all 2103
imp 2104 89
spec 181 112 1695
= 1557 17
imp 2107 89
all 2108
imp 2109 89
= 1557 5
imp 2111 89
all 2112
imp 2113 89
imp 108 2114
imp 2110 2115
+ 748 1
= 2117 17
imp 2118 89
all 2119
imp 2120 89
= 2117 5
imp 2122 89
all 2123
imp 2124 89
imp 108 2125
imp 2121 2126
all 2127
spec 125 336 1695
spec 2128 1 2129
spec 2116 112 2130
imp 1906 505
= 127 0
imp 2133 505
imp 1445 1928
all 2135
all 2136
imp 2137 1541
imp 2138 89
imp 2139 89
imp 243 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 8 402
imp 2149 89
all 2150
imp 2151 89
= 2117 317
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2152 2157
imp 2158 89
imp 2159 89
imp 2148 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1487 2165
imp 1911 2166
imp 2167 89
imp 2134 2168
imp 2169 89
imp 2170 89
imp 2132 2171
imp 2172 89
= 337 127
imp 2174 89
all 2175
imp 2176 89
imp 1552 2114
imp 2177 2178
imp 2173 2179
imp 1487 2180
imp 1911 2181
= 228 316
imp 2183 89
all 2184
imp 2185 89
= 311 402
imp 2187 89
all 2188
imp 2189 89
+ 316 1
= 2191 51
imp 2192 89
all 2193
imp 2194 89
imp 2195 1507
= 263 0
imp 2197 1507
= 169 511
imp 2199 89
all 2200
imp 2201 89
v n12
* 5 2203
s 2204
+ 2205 1
= 2206 269
imp 2207 89
all 2208
imp 2209 89
+ 274 2204
= 127 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 262 2218
imp 2202 2219
all 2220
all 2221
s 316
* 2223 5
s 2224
= 337 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 112
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
imp 2222 2239
imp 2240 89
imp 2241 89
imp 243 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 8 316
imp 2251 89
all 2252
imp 2253 89
+ 2223 1
= 2255 408
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2250 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2190 2268
imp 2186 2269
imp 2270 89
imp 2198 2271
imp 2272 89
imp 2273 89
imp 2196 2274
imp 2275 89
= 563 17
imp 2277 89
all 2278
imp 2279 89
imp 1978 2125
imp 2280 2281
imp 2276 2282
imp 2190 2283
imp 2186 2284
all 2285
= 228 407
imp 2287 89
all 2288
imp 2289 89
= 311 316
imp 2291 89
all 2292
imp 2293 89
+ 407 1
= 2295 51
imp 2296 89
all 2297
imp 2298 89
imp 2299 505
= 402 0
imp 2301 505
v n13
* 5 2303
s 2304
+ 2305 1
= 2306 269
imp 2307 89
all 2308
imp 2309 89
+ 274 2304
= 127 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 262 2318
imp 1445 2319
all 2320
all 2321
imp 2322 1541
imp 2323 89
imp 2324 89
imp 243 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 8 407
imp 2334 89
all 2335
imp 2336 89
s 407
+ 2338 1
= 2339 512
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2333 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2294 2352
imp 2290 2353
imp 2354 89
imp 2302 2355
imp 2356 89
imp 2357 89
imp 2300 2358
imp 2359 89
imp 406 2219
all 2361
all 2362
imp 2363 443
imp 2364 89
imp 2365 89
imp 243 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
= 2255 5
imp 2375 89
all 2376
imp 2377 89
imp 2374 2378
imp 1582 2379
imp 2360 2380
imp 2294 2381
imp 2290 2382
all 2383
all 2384
= 228 511
imp 2386 89
all 2387
imp 2388 89
+ 511 1
= 2390 51
imp 2391 89
all 2392
imp 2393 89
imp 2394 505
v n14
* 5 2396
s 2397
+ 2398 1
= 2399 269
imp 2400 89
all 2401
imp 2402 89
+ 274 2397
= 127 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 262 2411
imp 1445 2412
all 2413
all 2414
imp 2415 1541
imp 2416 89
imp 2417 89
imp 243 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
= 1557 1510
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 1556 2431
imp 2432 89
imp 2433 89
imp 2426 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 945 2439
imp 2389 2440
imp 2441 89
imp 1508 2442
imp 2443 89
imp 2444 89
imp 2395 2445
imp 2446 89
imp 406 2319
all 2448
all 2449
imp 2450 443
imp 2451 89
imp 2452 89
imp 243 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 1586
imp 1582 2462
imp 2447 2463
imp 945 2464
imp 2389 2465
all 2466
all 2467
all 2468
spec 1595 127 1695
spec 2469 112 2470
spec 2385 5 2471
spec 2286 17 2472
spec 2182 1 2473
mp 1500 2474 1695
mp 945 2475 1695
mp 1884 2476 1695
mp 1201 2477 1695
mp 558 2478 1695
mp 1586 2131 2479
mp 562 2480 1695
mp 2105 2106 2481
intro 2482
mp 567 1695 1695
intro 2484
intro 2485
mp 569 1695 2486
intro 2487
dne 2488
mp 567 2483 2489
intro 2490
mp 562 1695 1695
intro 2492
intro 2493
mp 569 1695 2494
intro 2495
dne 2496
mp 562 2491 2497
intro 2498
mp 570 1695 1695
intro 2500
intro 2501
mp 572 1695 2502
intro 2503
dne 2504
mp 570 2499 2505
intro 2506
mp 558 1695 1695
intro 2508
intro 2509
mp 572 1695 2510
intro 2511
dne 2512
mp 558 2507 2513
intro 2514
mp 573 2515 1695
mp 89 1695 2516
intro 2517
gen 2518
mp 575 2101 2519
intro 2520
dne 2521
intro 2522
mp 1690 2067 2523
mp 108 2065 2524
spec 1789 1 1790
spec 2070 1 2097
mp 495 2527 1695
mp 499 2528 1695
mp 1683 2529 1695
imp 1906 1507
imp 2133 1507
imp 2202 1928
all 2533
all 2534
imp 2535 2239
imp 2536 89
imp 2537 89
imp 243 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 2160
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 1487 2551
imp 1911 2552
imp 2553 89
imp 2532 2554
imp 2555 89
imp 2556 89
imp 2531 2557
imp 2558 89
imp 1871 2114
imp 840 2560
imp 2559 2561
imp 1487 2562
imp 1911 2563
imp 2195 2133
imp 2197 2133
= 169 1509
imp 2567 89
all 2568
imp 2569 89
imp 2570 2219
all 2571
all 2572
* 2338 5
s 2574
= 337 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 112
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2588 89
imp 2573 2589
imp 2590 89
imp 2591 89
imp 243 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 2263
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2190 2605
imp 2186 2606
imp 2607 89
imp 2566 2608
imp 2609 89
imp 2610 89
imp 2565 2611
imp 2612 89
imp 2110 2281
imp 2613 2614
imp 2190 2615
imp 2186 2616
all 2617
spec 2385 17 2471
spec 2618 5 2619
spec 2564 1 2620
mp 1500 2621 1695
mp 945 2622 1695
mp 1578 2623 1695
mp 1582 2624 1695
mp 1394 2625 1695
mp 1586 2131 2626
mp 562 2627 1695
mp 2105 2106 2628
intro 2629
mp 567 2630 2489
intro 2631
mp 562 2632 2497
intro 2633
mp 1671 1695 2502
intro 2635
dne 2636
mp 570 2634 2637
intro 2638
mp 1394 1695 1695
intro 2640
intro 2641
mp 1671 1695 2642
intro 2643
dne 2644
mp 1394 2639 2645
intro 2646
mp 1672 2647 1695
mp 89 1695 2648
intro 2649
gen 2650
mp 1674 2530 2651
intro 2652
dne 2653
intro 2654
mp 223 2526 2655
mp 204 2525 2656
intro 2657
= 0 17
imp 2659 89
= 2 112
imp 2661 89
all 2662
imp 2663 89
imp 1728 315
imp 97 2665
spec 210 0 1695
spec 2666 17 2667
spec 97 17 1695
mp 2664 2668 2669
refl 0
law 2671
subst 191 0 17 1695 2672
mp 505 1695 2673
intro 2674
mp 2660 2670 2675
mp 499 2658 2676
intro 2677
= 1501 5
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
= 7 263
imp 2684 89
all 2685
imp 2686 89
imp 2683 2687
spec 221 112 1695
spec 2688 51 2689
mp 2059 2690 1695
mp 495 2678 2691
mp 104 1695 2692
intro 2693
= 311 264
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 1306 2699
imp 2700 89
imp 2701 89
imp 1394 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 1302 2707
imp 495 2708
imp 2709 89
imp 1644 2710
imp 2711 89
imp 2712 89
imp 1669 2713
imp 2714 89
= 311 691
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 1306 2720
imp 2721 89
imp 2722 89
imp 1753 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 1302 2728
imp 1500 2729
imp 2730 89
imp 1644 2731
imp 2732 89
imp 2733 89
imp 1739 2734
imp 2735 89
imp 2736 191
spec 1667 112 1695
spec 2737 1 2738
= 169 691
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 204 2744
imp 2745 89
imp 2746 89
imp 1871 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 315 2752
imp 1500 2753
imp 2754 89
imp 855 2755
imp 2756 89
imp 2757 89
imp 1856 2758
imp 2759 89
subst 2760 17 0 1695 1695
mp 2715 2739 2761
subst 1796 1 0 2762 1801
imp 304 400
imp 558 2702
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 1302 2769
imp 495 2770
imp 2771 89
imp 2764 2772
imp 2773 89
imp 2774 89
imp 504 2775
imp 2776 89
spec 2737 5 2738
imp 191 505
imp 1552 2747
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 315 2784
imp 1500 2785
imp 2786 89
imp 2779 2787
imp 2788 89
imp 2789 89
imp 1506 2790
imp 2791 89
subst 2792 17 0 1695 1695
mp 2777 2778 2793
subst 2061 0 1 2763 2794
mp 104 1695 2795
intro 2796
mp 2060 2694 2797
intro 2798
dne 2799
mp 104 1695 2800
intro 2801
imp 1898 191
imp 1505 2803
imp 2091 191
imp 1906 2805
all 2806
spec 1641 112 1695
spec 2807 17 2808
spec 2804 1 2809
mp 503 2810 1695
mp 1683 2811 1695
subst 1796 1 0 2812 1801
spec 2804 5 2809
mp 503 2814 1695
mp 584 2815 1695
subst 2061 0 1 2813 2816
mp 104 1695 2817
intro 2818
mp 2059 2802 2819
intro 2820
dne 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
gen 2827
mp 1689 2058 2828
intro 2829
mp 1662 1695 1695
intro 2831
intro 2832
mp 1664 1695 2833
intro 2834
dne 2835
mp 1644 1695 1695
intro 2837
intro 2838
mp 1661 2836 2839
intro 2840
dne 2841
mp 304 2842 2672
intro 2843
gen 2844
gen 2845
mp 1668 2830 2846
intro 2847
mp 399 1695 1695
intro 2849
intro 2850
mp 479 1695 2851
intro 2852
dne 2853
mp 398 2854 1695
intro 2855
intro 2856
gen 2857
gen 2858
gen 2859
mp 1642 2848 2860
intro 2861
imp 1306 89
spec 221 1 1695
spec 220 0 2864
= 169 17
imp 2866 89
all 2867
imp 2868 89
spec 181 5 1695
imp 1117 1787
imp 2177 2871
imp 108 1586
imp 2280 2873
all 2874
spec 125 6 1695
spec 2875 17 2876
spec 2872 5 2877
imp 1600 332
all 2879
all 2880
= 1557 1605
imp 2882 89
all 2883
imp 2884 89
+ 1610 263
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2885 2891
imp 2892 89
imp 2893 89
imp 2881 2894
imp 2895 89
imp 2896 89
imp 243 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
= 7 51
imp 2906 89
all 2907
imp 2908 89
imp 1600 423
all 2910
all 2911
imp 2912 1619
imp 2913 89
imp 2914 89
imp 243 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 1787
imp 1600 2924
imp 584 2925
imp 499 2926
imp 495 2927
imp 1753 2114
imp 1582 2929
imp 2173 2930
imp 1487 2931
imp 1911 2932
all 2933
all 2934
imp 2195 505
imp 1445 2219
all 2937
all 2938
imp 2939 1541
imp 2940 89
imp 2941 89
imp 243 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
= 1557 408
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 1556 2955
imp 2956 89
imp 2957 89
imp 2950 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 945 2963
imp 2186 2964
imp 2965 89
imp 1508 2966
imp 2967 89
imp 2968 89
imp 2936 2969
imp 2970 89
imp 1978 1586
imp 1582 2972
imp 2971 2973
imp 945 2974
imp 2186 2975
all 2976
all 2977
all 2978
spec 1595 17 1695
spec 2979 5 2980
spec 2935 1 2981
spec 1592 51 2982
spec 2928 17 2983
mp 390 2984 1695
imp 1117 315
imp 945 2986
imp 108 315
imp 394 2988
all 2989
spec 125 51 1695
spec 2990 17 2991
spec 2987 5 2992
= 311 227
imp 2994 89
all 2995
imp 2996 89
imp 1253 315
imp 2997 2998
spec 2990 227 2991
spec 2999 17 3000
spec 102 51 1695
mp 2997 3001 3002
mp 390 3003 1695
mp 499 2993 3004
mp 117 3005 1695
mp 394 2985 3006
mp 480 3007 1695
spec 175 1 1695
spec 174 0 3009
mp 1306 3010 1695
mp 2909 3008 3011
spec 1630 17 1695
mp 2905 3012 3013
mp 1201 2878 3014
mp 117 3015 1695
mp 2869 2870 3016
intro 3017
mp 2863 2865 3018
intro 3019
intro 3020
intro 3021
gen 3022
gen 3023
gen 3024
mp 1637 2862 3025
intro 3026
imp 1600 706
all 3028
all 3029
imp 3030 1619
imp 3031 89
imp 3032 89
imp 243 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
spec 56 1 1695
* 112 127
s 3043
+ 3044 1
= 3045 1605
imp 3046 89
all 3047
imp 3048 89
+ 1610 3043
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 3057 89
imp 3030 3058
imp 3059 89
imp 3060 89
imp 243 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 720 3069
spec 1248 1 1695
spec 1247 0 3071
spec 3070 51 3072
spec 298 1 1695
mp 298 3073 3074
subst 3041 55 1 3042 3075
gen 3076
mp 1631 3027 3077
intro 3078
imp 2133 191
imp 1978 2160
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 1487 3085
imp 1911 3086
imp 3087 89
imp 3080 3088
imp 3089 89
imp 3090 89
imp 1964 3091
imp 3092 89
imp 3093 3085
imp 1487 3094
imp 1911 3095
imp 2195 191
= 337 408
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 458 3102
imp 3103 89
imp 3104 89
imp 2374 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 394 3110
imp 2186 3111
imp 3112 89
imp 401 3113
imp 3114 89
imp 3115 89
imp 3097 3116
imp 3117 89
imp 3118 3110
imp 394 3119
imp 2186 3120
all 3121
spec 485 127 1695
spec 3122 112 3123
spec 3096 17 3124
mp 1500 3125 1695
mp 945 3126 1695
mp 1578 3127 1695
+ 691 1
= 3129 17
imp 3130 89
all 3131
imp 3132 89
* 17 316
= 2117 3134
imp 3135 89
all 3136
imp 3137 89
+ 3134 1
= 3139 5
imp 3140 89
all 3141
imp 3142 89
imp 3143 2125
imp 3138 3144
= 2255 17
imp 3146 89
all 3147
imp 3148 89
imp 108 2378
imp 3149 3150
all 3151
* 1 263
spec 125 427 1695
spec 3152 3153 3154
spec 3145 5 3155
mp 1561 3156 1695
imp 1860 1363
imp 3158 89
imp 3159 89
imp 243 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 169 2338
imp 3169 89
all 3170
imp 3171 89
imp 3172 1525
all 3173
all 3174
* 112 407
s 3176
+ 3177 1
s 748
* 3179 5
s 3180
= 3178 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 3176
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3175 3195
imp 3196 89
imp 3197 89
imp 243 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 1557 127
imp 3207 89
all 3208
imp 3209 89
s 511
= 169 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 1928
all 3216
all 3217
* 127 511
s 3219
+ 3220 1
s 2223
* 3222 5
s 3223
= 3221 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 3219
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3218 3238
imp 3239 89
imp 3240 89
imp 243 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 2148 3143
imp 3249 3250
imp 3210 3251
imp 2294 3252
= 311 407
imp 3254 89
all 3255
imp 3256 89
= 2117 263
imp 3258 89
all 3259
imp 3260 89
s 1509
= 169 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 2219
all 3267
all 3268
s 2338
* 3270 5
s 3271
= 563 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 127
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3269 3286
imp 3287 89
imp 3288 89
imp 243 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 2250 108
imp 3297 3298
imp 3261 3299
imp 3257 3300
all 3301
= 311 511
imp 3303 89
all 3304
imp 3305 89
= 2255 112
imp 3307 89
all 3308
imp 3309 89
s 1912
= 169 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 2319
all 3316
all 3317
s 3211
* 3319 5
s 3320
= 563 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 127
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 89
imp 3318 3335
imp 3336 89
imp 3337 89
imp 243 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 510 2319
all 3347
all 3348
imp 3349 547
imp 3350 89
imp 3351 89
imp 243 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 108
imp 3346 3361
imp 3310 3362
imp 3306 3363
all 3364
all 3365
= 311 1509
imp 3367 89
all 3368
imp 3369 89
imp 2415 1464
imp 3371 89
imp 3372 89
imp 243 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 510 2412
all 3382
all 3383
imp 3384 547
imp 3385 89
imp 3386 89
imp 243 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 108
imp 3381 3396
imp 132 3397
imp 3370 3398
all 3399
all 3400
all 3401
spec 1495 263 1695
spec 3402 336 3403
spec 3366 17 3404
spec 3302 3153 3405
spec 3253 5 3406
spec 2999 263 3000
mp 2997 3408 3002
mp 1911 3409 1695
mp 2190 3407 3410
mp 840 3411 1695
* 112 511
s 3413
+ 3414 1
= 3415 3224
imp 3416 89
all 3417
imp 3418 89
+ 3229 3413
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 3218 3428
imp 3429 89
imp 3430 89
imp 243 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 2546 3439
imp 752 2219
all 3441
all 3442
* 112 1509
s 3444
+ 3445 1
= 3446 758
imp 3447 89
all 3448
imp 3449 89
+ 763 3444
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
imp 3443 3459
imp 3460 89
imp 3461 89
imp 243 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2374 3470
all 3471
spec 1248 263 1695
spec 3472 112 3473
spec 3440 1 3474
mp 1552 3475 1695
mp 3206 3412 3476
mp 3168 3477 1695
mp 3133 3157 3478
intro 3479
mp 1561 1695 1695
intro 3481
intro 3482
mp 1563 1695 3483
intro 3484
dne 3485
mp 1561 3480 3486
intro 3487
mp 1556 1695 1695
intro 3489
intro 3490
mp 1563 1695 3491
intro 3492
dne 3493
mp 1556 3488 3494
intro 3495
mp 1564 1695 1695
intro 3497
intro 3498
mp 1566 1695 3499
intro 3500
dne 3501
mp 1564 3496 3502
intro 3503
mp 1552 1695 1695
intro 3505
intro 3506
mp 1566 1695 3507
intro 3508
dne 3509
mp 1552 3504 3510
intro 3511
mp 1567 3512 1695
mp 2110 1695 3513
intro 3514
gen 3515
mp 1569 3128 3516
intro 3517
dne 3518
intro 3519
intro 3520
intro 3521
intro 3522
intro 3523
gen 3524
gen 3525
gen 3526
gen 3527
gen 3528
mp 1596 3079 3529
intro 3530
= 882 5
imp 3532 89
all 3533
imp 3534 89
imp 192 121
imp 3535 3536
spec 1344 5 1695
spec 3537 1 3538
= 1501 127
imp 3540 89
all 3541
imp 3542 89
imp 2202 1525
all 3544
all 3545
= 1557 2225
imp 3547 89
all 3548
imp 3549 89
+ 2230 263
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3558 89
imp 3546 3559
imp 3560 89
imp 3561 89
imp 243 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 1552 3535
imp 3570 3571
imp 3543 3572
= 1902 263
imp 3574 89
all 3575
imp 3576 89
imp 2570 1928
all 3578
all 3579
= 563 2575
imp 3581 89
all 3582
imp 3583 89
+ 2580 127
= 17 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 89
imp 3580 3593
imp 3594 89
imp 3595 89
imp 243 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2546 1341
imp 3604 3605
imp 3577 3606
all 3607
= 2191 112
imp 3609 89
all 3610
imp 3611 89
= 169 1912
imp 3613 89
all 3614
imp 3615 89
imp 3616 2219
all 3617
all 3618
* 3211 5
s 3620
= 563 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 127
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3634 89
imp 3619 3635
imp 3636 89
imp 3637 89
imp 243 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 510 2219
all 3647
all 3648
imp 3649 547
imp 3650 89
imp 3651 89
imp 243 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 1341
imp 3646 3661
imp 3612 3662
all 3663
all 3664
imp 2322 1464
imp 3666 89
imp 3667 89
imp 243 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3360 1341
imp 3676 3677
imp 132 3678
all 3679
all 3680
all 3681
spec 1482 127 1695
spec 3682 112 3683
spec 3665 17 3684
spec 3608 5 3685
spec 3573 1 3686
mp 132 3687 1695
mp 1475 3688 1695
mp 558 3689 1695
mp 1341 3539 3690
imp 1552 315
imp 1978 315
all 3693
spec 835 127 1695
mp 1487 3695 1695
spec 3694 17 3696
spec 3692 1 3697
mp 558 3698 1695
mp 315 1731 3699
subst 1796 1 0 1695 1801
mp 1727 3700 3701
intro 3702
mp 192 3691 3703
intro 3704
intro 3705
intro 3706
intro 3707
gen 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 1496 3531 3713
intro 3714
imp 1978 89
all 3716
imp 2374 89
all 3718
imp 3719 89
spec 1349 263 1695
spec 3720 1 3721
* 127 1
= 3723 112
imp 3724 89
all 3725
imp 3726 89
* 263 1
= 3728 5
imp 3729 89
all 3730
imp 3731 89
imp 2535 3559
imp 3733 89
imp 3734 89
imp 243 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
* 402 112
s 3744
+ 3745 1
= 3746 2225
imp 3747 89
all 3748
imp 3749 89
+ 2230 3744
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 89
imp 2535 3759
imp 3760 89
imp 3761 89
imp 243 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
* 316 127
s 3771
+ 3772 1
= 3773 2575
imp 3774 89
all 3775
imp 3776 89
+ 2580 3771
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 2573 3786
imp 3787 89
imp 3788 89
imp 243 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
* 127 5
= 3798 1
imp 2600 3799
imp 3797 3800
imp 3616 2319
all 3802
all 3803
imp 3804 3635
imp 3805 89
imp 3806 89
imp 243 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
= 337 3621
imp 3816 89
all 3817
imp 3818 89
+ 3626 112
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 3804 3828
imp 3829 89
imp 3830 89
imp 243 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 104
imp 3815 3840
all 3841
imp 3384 1363
imp 3843 89
imp 3844 89
imp 243 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3395 104
imp 3853 3854
all 3855
all 3856
spec 1379 402 1695
spec 3857 127 3858
spec 3842 882 3859
spec 3801 17 3860
imp 1069 2219
all 3862
all 3863
* 336 5
s 3865
= 3773 3866
imp 3867 89
all 3868
imp 3869 89
* 1 3866
+ 3871 3771
= 17 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
imp 3879 89
imp 3864 3880
imp 3881 89
imp 3882 89
imp 243 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
+ 1912 316
= 169 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 2219
all 3897
all 3898
* 316 112
s 3900
+ 3901 1
+ 511 263
s 3903
* 3904 5
s 3905
= 3902 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 3900
= 17 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
imp 3919 89
imp 3899 3920
imp 3921 89
imp 3922 89
imp 243 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3660 3931
+ 2203 402
= 169 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 2319
all 3938
all 3939
* 407 112
s 3941
+ 3942 1
+ 1509 127
s 3944
* 3945 5
s 3946
= 3943 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 3941
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 89
imp 3940 3961
imp 3962 89
imp 3963 89
imp 243 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 2461 3972
all 3973
= 2117 2575
imp 3975 89
all 3976
imp 3977 89
+ 2580 402
= 17 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3978 3984
imp 3985 89
imp 3986 89
imp 3580 3987
imp 3988 89
imp 3989 89
imp 243 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3619 3828
imp 3999 89
imp 4000 89
imp 243 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 406 2412
all 4010
all 4011
imp 4012 443
imp 4013 89
imp 4014 89
imp 243 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
+ 2303 402
= 169 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 2412
all 4029
all 4030
+ 1912 127
s 4032
* 4033 5
s 4034
= 1405 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 1403
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
imp 4048 89
imp 4031 4049
imp 4050 89
imp 4051 89
imp 243 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4023 4060
all 4061
all 4062
imp 4009 4063
v n15
* 5 4065
s 4066
+ 4067 1
= 4068 269
imp 4069 89
all 4070
imp 4071 89
+ 274 4066
= 127 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 262 4080
imp 406 4081
all 4082
all 4083
imp 4084 443
imp 4085 89
imp 4086 89
imp 243 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 1399 4081
all 4096
all 4097
imp 4098 1423
imp 4099 89
imp 4100 89
imp 243 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4095 4109
all 4110
all 4111
imp 2461 4112
all 4113
spec 1440 402 1695
spec 4114 263 4115
spec 4064 112 4116
mp 3998 4117 1695
spec 3974 5 4118
spec 3932 1 4119
mp 1978 4120 1695
subst 3891 1037 127 1695 4121
mp 3770 3861 4122
mp 3743 4123 1695
= 882 882
= 3723 3798
imp 4126 89
spec 4127 1 1695
refl 882
law 4129
mp 4125 4128 4130
intro 4131
subst 3732 882 17 4124 4132
mp 3727 1695 4133
intro 4134
gen 4135
mp 3717 3722 4136
intro 4137
dne 4138
mp 886 1695 4139
intro 4140
gen 4141
mp 131 1695 4142
intro 4143
dne 4144
intro 4145
intro 4146
intro 4147
gen 4148
gen 4149
gen 4150
gen 4151
gen 4152
mp 1483 3715 4153
intro 4154
imp 752 527
all 4156
all 4157
imp 4158 772
imp 4159 89
imp 4160 89
imp 243 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
+ 407 748
= 169 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 527
all 4175
all 4176
+ 402 427
s 4178
* 4179 5
s 4180
= 1405 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 1403
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 89
imp 4177 4195
imp 4196 89
imp 4197 89
imp 243 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4169 4206
all 4207
imp 1436 4208
all 4209
+ 316 0
= 169 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 423
all 4216
all 4217
* 127 112
s 4219
+ 4220 1
+ 263 0
s 4222
* 4223 5
s 4224
= 4221 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 4219
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 89
imp 4218 4239
imp 4240 89
imp 4241 89
imp 243 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 1842 4250
all 4251
ind 1436
+ 407 0
= 169 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 527
all 4259
all 4260
+ 402 0
s 4262
* 4263 5
s 4264
= 337 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 112
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 89
imp 4261 4279
imp 4280 89
imp 4281 89
imp 243 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 1 69
= 70 17
imp 2019 721
spec 723 112 1695
spec 4293 1 4294
mp 1842 4295 1695
subst 1796 1 51 4296 1801
spec 53 5 1695
subst 4292 51 1 4297 4298
refl 59
law 4300
subst 4291 59 5 4299 4301
imp 1069 527
all 4303
all 4304
= 1557 3866
imp 4306 89
all 4307
imp 4308 89
+ 3871 263
= 17 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 4317 89
imp 4305 4318
imp 4319 89
imp 4320 89
imp 243 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
+ 17 0
+ 112 0
= 1 4331
add0 17
law 4333
refl 4330
law 4335
subst 4332 4330 17 4334 4336
subst 4329 17 4330 4337 1695
subst 4290 5 59 4302 4338
intro 4339
gen 4340
mp 4252 4253 4341
= 5 3153
imp 4343 89
imp 1871 4344
imp 4345 89
imp 4346 89
all 4347
= 169 2223
imp 4349 89
all 4350
imp 4351 89
imp 4352 1525
all 4353
all 4354
s 531
* 4356 5
s 4357
= 337 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 112
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
imp 4371 89
imp 4355 4372
imp 4373 89
imp 4374 89
imp 243 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
* 1 402
= 5 4384
imp 4385 89
imp 2148 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4383 4391
imp 752 1928
all 4393
all 4394
imp 4395 772
imp 4396 89
imp 4397 89
imp 243 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
* 1 316
= 5 4407
imp 4408 89
imp 3660 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4406 4414
all 4415
spec 808 127 1695
spec 4416 5 4417
spec 4392 1 4418
mp 4169 4419 1695
+ 511 2223
= 169 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 1525
all 4426
all 4427
* 402 127
s 4429
+ 4430 1
+ 316 531
s 4432
* 4433 5
s 4434
= 4431 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 4429
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 89
imp 4428 4449
imp 4450 89
imp 4451 89
imp 243 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
+ 1509 2338
= 169 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 1928
all 4466
all 4467
s 4170
* 4469 5
s 4470
= 337 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 112
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4468 4485
imp 4486 89
imp 4487 89
imp 243 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
* 882 263
* 3798 402
= 4498 1
* 112 3153
* 127 691
= 4501 3723
= 1 17
refl 5
law 4504
subst 4503 5 3153 1695 4505
refl 4500
law 4507
subst 4502 3153 5 4506 4508
* 1 1219
= 1 4501
= 4501 1
* 798 263
* 459 1
* 5 3723
= 4514 4515
spec 86 1 1695
spec 85 112 4517
spec 4516 263 4518
= 4498 4384
* 1 127
= 3723 4521
spec 66 112 1695
spec 4522 1 4523
refl 4497
law 4525
subst 4520 882 798 4524 4526
= 1 4498
* 3798 1
* 127 59
= 4529 4530
* 263 5
* 4532 1
* 263 59
= 4533 4534
all 4535
spec 86 112 1695
spec 4536 1 4537
spec 4531 263 4538
subst 4528 4497 4500 4539 4526
subst 4512 4497 4513 4527 4540
subst 4512 4513 4510 4519 4541
subst 4511 4500 4510 4542 4508
subst 4499 4513 4510 4519 4527
subst 4499 4510 4500 4543 4544
subst 4499 4500 148 4509 4545
imp 1069 1928
all 4547
all 4548
* 3771 511
s 4550
+ 4551 1
= 4552 3866
imp 4553 89
all 4554
imp 4555 89
+ 3871 4550
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 4549 4565
imp 4566 89
imp 4567 89
imp 243 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
s 133
+ 127 168
+ 263 112
s 4579
= 4580 1
+ 17 127
+ 51 4582
+ 263 336
= 1 4584
= 4584 1
+ 51 17
+ 127 4587
+ 51 112
+ 263 4589
= 4590 1
+ 51 133
+ 51 4579
= 4593 311
+ 1 263
= 1501 4595
spec 15 127 1695
spec 4596 17 4597
refl 4592
law 4599
subst 4594 133 4582 4598 4600
+ 263 311
+ 51 1501
= 4602 4603
+ 402 8
+ 5 1902
= 4605 4606
all 4607
spec 34 127 1695
spec 4608 51 4609
spec 4604 17 4610
subst 4591 4592 4583 4601 4611
= 4584 1501
= 336 1
+ 17 51
+ 1 112
= 113 4616
spec 15 17 1695
spec 4617 51 4618
+ 112 51
= 1 4620
= 4620 1
s 4330
s 4331
= 4624 193
refl 4623
law 4626
subst 4625 4330 17 4334 4627
addS 17 0
law 4629
subst 4622 4623 168 4628 4630
refl 4615
law 4632
subst 4621 4615 168 4631 4633
subst 4614 4615 4587 4619 4634
refl 4578
law 4636
subst 4613 168 4587 4635 4637
subst 4586 4588 4583 4612 4638
subst 4585 4578 4583 4639 4637
+ 4582 51
+ 112 263
+ 4642 51
= 4643 1
+ 51 127
+ 17 4645
+ 112 311
+ 51 113
= 4647 4648
+ 127 8
+ 5 128
= 4650 4651
all 4652
spec 34 17 1695
spec 4653 51 4654
spec 4649 127 4655
+ 127 51
+ 17 4657
+ 263 51
+ 112 4659
= 4660 113
spec 4596 51 4597
refl 4658
law 4663
subst 4661 4657 4645 4662 4664
+ 4642 1
+ 112 1501
= 4666 4667
+ 127 5
+ 4669 1
= 4670 4650
all 4671
spec 23 17 1695
spec 4672 127 4673
spec 4668 51 4674
subst 4644 4658 4646 4665 4675
subst 4644 4646 4583 4656 4676
s 4582
= 1 4643
+ 4582 0
s 4680
+ 4642 0
s 4682
= 4683 193
add0 4582
law 4685
refl 4681
law 4687
subst 4684 4680 4582 4686 4688
addS 4582 0
law 4690
subst 4644 4681 4678 4689 4691
refl 4641
law 4693
subst 4679 4641 4678 4692 4694
= 4580 193
refl 4577
law 4697
subst 4696 133 4582 4598 4698
subst 4581 4678 4641 4695 4699
subst 4581 4641 4583 4677 4700
subst 4581 4583 4578 4640 4701
+ 511 316
= 169 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 1525
all 4708
all 4709
+ 316 263
s 4711
* 4712 5
s 4713
= 3746 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 3744
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 89
imp 4710 4728
imp 4729 89
imp 4730 89
imp 243 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
+ 1509 407
= 169 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 1928
all 4745
all 4746
s 1395
* 4748 5
s 4749
= 337 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 112
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
imp 4763 89
imp 4747 4764
imp 4765 89
imp 4766 89
imp 243 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
s 4740
= 169 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 1928
all 4781
all 4782
s 4748
* 4784 5
s 4785
= 3415 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 3413
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 89
imp 4783 4800
imp 4801 89
imp 4802 89
imp 243 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4775 4811
spec 3472 133 3473
spec 4812 882 4813
= 3902 4750
imp 4815 89
all 4816
imp 4817 89
+ 4755 3900
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 89
imp 4747 4827
imp 4828 89
imp 4829 89
imp 243 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 2148 4838
spec 4839 1 1695
mp 1871 4840 1695
mp 4739 4814 4841
subst 4576 4577 4578 4702 4842
subst 4496 4497 148 4546 4843
intro 4844
mp 4343 1695 1695
intro 4846
intro 4847
mp 4345 1695 4848
intro 4849
dne 4850
mp 4343 4845 4851
intro 4852
mp 1871 1695 1695
intro 4854
intro 4855
mp 4345 1695 4856
intro 4857
dne 4858
mp 1871 4853 4859
intro 4860
mp 4346 4861 1695
mp 4460 1695 4862
intro 4863
gen 4864
mp 4348 4420 4865
intro 4866
dne 4867
intro 4868
gen 4869
intro 4870
gen 4871
mp 4210 4342 4872
intro 4873
gen 4874
gen 4875
gen 4876
mp 1441 4155 4877
intro 4878
imp 4352 423
all 4880
all 4881
= 563 4358
imp 4883 89
all 4884
imp 4885 89
+ 4363 127
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
imp 4882 4895
imp 4896 89
imp 4897 89
imp 243 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4882 4372
imp 4907 89
imp 4908 89
imp 243 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 104
imp 4906 4918
all 4919
all 4920
imp 1378 4921
all 4922
= 563 230
imp 4924 89
all 4925
imp 4926 89
+ 235 127
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4935 89
imp 335 4936
imp 4937 89
imp 4938 89
imp 243 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 361 104
imp 4947 4948
all 4949
all 4950
ind 1378
imp 1842 721
spec 723 17 1695
spec 4953 1 4954
mp 361 4955 1695
subst 1796 1 51 4956 1801
spec 4953 5 4954
mp 4947 4958 1695
subst 2061 51 1 4957 4959
intro 4960
intro 4961
gen 4962
gen 4963
mp 4951 4952 4964
imp 1448 1541
imp 4966 89
imp 4967 89
imp 243 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
= 17 4521
imp 4977 89
imp 4976 4978
imp 4979 89
imp 4980 89
all 4981
imp 3172 527
all 4983
all 4984
= 337 3181
imp 4986 89
all 4987
imp 4988 89
+ 3186 112
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 4985 4998
imp 4999 89
imp 5000 89
imp 243 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 3546 2239
imp 5010 89
imp 5011 89
imp 243 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 4344
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5009 5025
imp 752 1525
all 5027
all 5028
imp 5029 772
imp 5030 89
imp 5031 89
imp 243 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 1942 4386
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5040 5045
all 5046
spec 808 112 1695
spec 5047 17 5048
spec 5026 5 5049
mp 4906 5050 1695
= 17 3153
imp 5052 89
imp 5020 5053
imp 5054 89
imp 5055 89
all 5056
= 563 3181
imp 5058 89
all 5059
imp 5060 89
+ 3186 127
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 5069 89
imp 4985 5070
imp 5071 89
imp 5072 89
imp 243 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 3215 1525
all 5082
all 5083
= 337 3224
imp 5085 89
all 5086
imp 5087 89
+ 3229 112
= 17 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 89
imp 5084 5097
imp 5098 89
imp 5099 89
imp 243 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 3580 2589
imp 5109 89
imp 5110 89
imp 243 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 4386
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5108 5124
spec 4416 112 4417
spec 5125 5 5126
mp 5081 5127 1695
= 112 17
= 127 1
* 17 402
= 5131 1
= 1 112
mp 5052 1695 1695
intro 5134
intro 5135
mp 5054 1695 5136
intro 5137
dne 5138
refl 17
law 5140
subst 5133 17 3153 5139 5141
= 5131 4384
= 563 2225
imp 5144 89
all 5145
imp 5146 89
+ 2230 127
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
imp 5155 89
imp 3546 5156
imp 5157 89
imp 5158 89
imp 243 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
= 1557 2575
imp 5168 89
all 5169
imp 5170 89
+ 2580 263
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5171 5177
imp 5178 89
imp 5179 89
imp 3580 5180
imp 5181 89
imp 5182 89
imp 243 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5119 2061
imp 5191 5192
imp 4009 104
imp 3646 5194
all 5195
spec 5196 5 1695
spec 5193 1 5197
= 112 264
imp 5199 89
imp 5167 5200
mp 5167 1695 1695
intro 5202
intro 5203
mp 5201 1695 5204
intro 5205
dne 5206
mp 5167 5198 5207
mp 5020 1695 1695
intro 5209
intro 5210
mp 5054 1695 5211
intro 5212
dne 5213
mp 5020 5208 5214
refl 264
law 5216
subst 5143 5 1 5215 5217
subst 5132 3153 17 5142 5218
mp 5199 1695 1695
intro 5220
intro 5221
mp 5201 1695 5222
intro 5223
dne 5224
subst 5130 264 17 5219 5225
mp 5129 1695 5226
intro 5227
gen 5228
mp 5057 5128 5229
intro 5230
dne 5231
mp 37 1695 5232
intro 5233
gen 5234
mp 4982 5051 5235
intro 5236
dne 5237
intro 5238
intro 5239
gen 5240
gen 5241
intro 5242
gen 5243
mp 4923 4965 5244
gen 5245
mp 1380 4879 5246
intro 5247
imp 783 89
all 5249
imp 5250 89
imp 1348 5251
all 5252
imp 720 89
all 5254
imp 5255 89
ind 1348
spec 5254 51 1695
mp 298 5258 3074
intro 5259
mp 5256 5257 5260
imp 4917 89
all 5262
imp 5263 89
* 1 17
spec 5262 5265 1695
* 112 402
s 5267
+ 5268 1
= 5269 4358
imp 5270 89
all 5271
imp 5272 89
+ 4363 5267
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 4882 5282
imp 5283 89
imp 5284 89
imp 243 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 797 5293
* 112 316
s 5295
+ 5296 1
= 5297 758
imp 5298 89
all 5299
imp 5300 89
+ 763 5295
= 17 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 89
imp 4158 5310
imp 5311 89
imp 5312 89
imp 243 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 1394 5321
all 5322
spec 1248 17 1695
spec 5323 5 5324
spec 5294 1 5325
mp 831 5326 1695
mp 1245 5266 5327
intro 5328
mp 5264 1695 5329
intro 5330
gen 5331
mp 1347 1695 5332
intro 5333
dne 5334
intro 5335
gen 5336
mp 5253 5261 5337
gen 5338
mp 1350 5248 5339
intro 5340
+ 148 1
= 5342 17
imp 5343 89
all 5344
imp 5345 89
= 113 148
imp 5347 89
all 5348
imp 5349 89
= 128 146
imp 5351 89
all 5352
imp 5353 89
= 147 5
imp 5355 89
all 5356
imp 5357 89
imp 5358 1117
imp 5354 5359
imp 108 2682
imp 1738 5361
all 5362
spec 125 17 1695
spec 5363 70 5364
spec 5360 5 5365
= 128 3798
imp 5367 89
all 5368
imp 5369 89
imp 315 5370
spec 903 17 1695
spec 5371 1 5372
spec 2666 1 2667
spec 97 1 1695
mp 97 5374 5375
subst 191 0 1 1695 2672
mp 191 1695 5377
intro 5378
mp 1728 5376 5379
mp 315 5373 5380
mp 5350 5366 5381
= 148 1
imp 5383 5358
spec 110 70 1695
spec 5384 5 5385
mp 1338 5386 1695
mp 5346 5382 5387
intro 5388
* 17 0
mul0 17
law 5391
= 148 882
refl 70
law 5394
subst 5393 1 0 1695 5395
subst 5383 5390 0 5392 5396
= 1 148
subst 5398 70 5 1695 5395
subst 2061 70 0 5397 5399
mp 400 1695 5400
intro 5401
mp 192 5389 5402
mp 117 1695 5403
intro 5404
gen 5405
mp 1340 1695 5406
intro 5407
dne 5408
intro 5409
intro 5410
gen 5411
gen 5412
mp 1345 5341 5413
intro 5414
imp 303 89
spec 198 1 1695
mp 192 5417 1695
imp 1683 89
all 5419
imp 5420 89
imp 1774 89
all 5422
imp 5423 89
subst 4503 5 193 1695 4505
= 1265 691
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 1263 5430
imp 5431 89
imp 5432 89
imp 1753 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 1259 5438
imp 1500 5439
imp 5440 89
imp 1255 5441
imp 5442 89
imp 5443 89
imp 1739 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
spec 1291 17 1695
imp 398 89
imp 1117 89
imp 5452 2004
spec 221 17 1695
spec 5453 51 5454
mp 5451 5455 1695
mp 390 5450 5456
spec 5449 1 5457
subst 5424 193 5 5425 5458
mp 5421 1695 5459
intro 5460
gen 5461
mp 196 5418 5462
intro 5463
dne 5464
mp 1335 1695 5465
intro 5466
spec 1333 0 1695
imp 1842 863
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 315 5473
imp 390 5474
imp 5475 89
imp 306 5476
imp 5477 89
imp 5478 89
imp 1827 5479
imp 5480 89
spec 1328 5 1695
subst 5481 0 1 3701 5482
mp 383 5468 5483
intro 5484
mp 1335 1695 5485
intro 5486
mp 192 5467 5487
intro 5488
dne 5489
mp 1335 1695 5490
intro 5491
imp 398 5481
spec 1331 5 1695
spec 5493 1 5494
mp 303 5495 1695
mp 383 5468 5496
intro 5497
mp 1335 1695 5498
intro 5499
mp 5416 5492 5500
intro 5501
dne 5502
gen 5503
gen 5504
mp 1337 5415 5505
intro 5506
intro 2672
mp 305 1695 5508
mp 306 1695 5508
= 228 51
imp 5511 89
all 5512
imp 5513 89
spec 181 51 1695
imp 121 1253
imp 390 5516
imp 108 1253
imp 310 5518
all 5519
spec 125 227 1695
spec 5520 5 5521
spec 5517 51 5522
mp 310 5523 1695
mp 303 5524 1695
mp 5514 5515 5525
intro 5526
dne 5527
intro 5528
intro 5529
mp 377 5510 5530
intro 5531
mp 380 5509 5532
intro 5533
intro 5534
gen 5535
gen 5536
mp 1332 5507 5537
intro 5538
mp 1297 1695 5508
mp 1298 1695 5508
spec 181 0 1695
= 2 0
imp 5543 89
all 5544
imp 5545 89
imp 97 315
imp 1302 5547
spec 2990 0 2991
spec 5548 0 5549
mp 1302 5550 1695
spec 92 0 1695
mp 5546 5551 5552
mp 1302 5542 5553
intro 5554
dne 5555
intro 5556
intro 5557
mp 1322 5541 5558
intro 5559
mp 1325 5540 5560
intro 5561
gen 5562
mp 1329 5539 5563
intro 5564
s 6
= 5566 0
imp 5567 191
= 311 267
imp 5569 89
all 5570
imp 5571 89
= 8 1264
imp 5573 89
all 5574
imp 5575 89
s 1264
+ 5577 1
= 5578 459
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
imp 5585 89
imp 454 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5572 5591
imp 390 5592
imp 5593 89
imp 5568 5594
imp 5595 89
imp 5596 89
imp 399 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 1289 5602
all 5603
= 51 0
imp 5605 191
= 311 51
imp 5607 89
all 5608
imp 5609 89
= 228 362
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 1296 5615
imp 5616 89
imp 5617 89
imp 831 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5610 5623
imp 310 5624
imp 5625 89
imp 5606 5626
imp 5627 89
imp 5628 89
imp 1643 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
ind 1289
imp 5605 304
= 228 1307
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 1296 5641
imp 5642 89
imp 5643 89
imp 720 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5610 5649
imp 1253 5650
imp 5651 89
imp 5636 5652
imp 5653 89
imp 5654 89
imp 1297 5655
imp 5656 89
spec 5632 0 1695
spec 385 1 1695
spec 384 51 5659
mp 1253 5660 1695
mp 5657 5658 5661
intro 5662
mp 5634 5635 5663
= 267 0
imp 5665 191
= 311 1264
imp 5667 89
all 5668
imp 5669 89
= 8 756
imp 5671 89
all 5672
imp 5673 89
s 756
+ 5675 1
= 5676 264
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 89
imp 1394 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5670 5689
imp 495 5690
imp 5691 89
imp 5666 5692
imp 5693 89
imp 5694 89
imp 1669 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
= 311 336
imp 5701 89
all 5702
imp 5703 89
= 168 0
imp 5705 191
= 8 427
imp 5707 89
all 5708
imp 5709 89
+ 756 1
= 5711 264
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
imp 5718 89
imp 1394 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5704 5724
imp 495 5725
imp 5726 89
imp 5706 5727
imp 5728 89
imp 5729 89
imp 1669 5730
imp 5731 89
imp 5732 5724
imp 5704 5733
imp 495 5734
imp 1774 1766
imp 394 5736
imp 1500 5737
all 5738
spec 485 17 1695
spec 5739 6 5740
spec 5735 1 5741
mp 390 5742 1695
spec 490 5 1695
mp 1259 5743 5744
mp 1286 5745 1695
= 1264 0
imp 5747 191
= 311 756
imp 5749 89
all 5750
imp 5751 89
= 8 4356
imp 5753 89
all 5754
imp 5755 89
s 4356
+ 5757 1
= 5758 691
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5756 5763
imp 5764 89
imp 5765 89
imp 1753 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5752 5771
imp 1500 5772
imp 5773 89
imp 5748 5774
imp 5775 89
imp 5776 89
imp 1739 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 503 1254
imp 5665 1254
imp 4352 527
all 5785
all 5786
imp 5787 4372
imp 5788 89
imp 5789 89
imp 243 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 5684
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5670 5803
imp 495 5804
imp 5805 89
imp 5784 5806
imp 5807 89
imp 5808 89
imp 5783 5809
imp 5810 89
spec 5780 6 1695
imp 1505 5705
imp 191 5705
imp 3175 4998
imp 5815 89
imp 5816 89
imp 243 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 2747
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 315 5830
imp 1500 5831
imp 5832 89
imp 5814 5833
imp 5834 89
imp 5835 89
imp 5813 5836
imp 5837 89
+ 459 1
= 5839 1264
imp 5840 89
all 5841
imp 5842 89
* 17 263
+ 5844 1
= 5845 5
imp 5846 89
all 5847
imp 5848 89
= 8 5844
imp 5850 89
all 5851
imp 5852 89
= 459 1
imp 5853 5854
imp 5849 5855
spec 214 798 1695
spec 5856 267 5857
= 5676 5
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5863 5674
spec 225 267 1695
spec 5864 798 5865
mp 5583 5866 1695
mp 5843 5858 5867
mp 1269 5868 1695
imp 752 423
all 5870
all 5871
= 5269 758
imp 5873 89
all 5874
imp 5875 89
+ 763 5267
= 17 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 5872 5885
imp 5886 89
imp 5887 89
imp 243 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5798 5838
imp 1500 5897
= 169 317
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 204 5903
imp 5904 89
imp 5905 89
imp 1942 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 315 5911
imp 1911 5912
imp 5913 89
imp 855 5914
imp 5915 89
imp 5916 89
imp 1907 5917
imp 5918 89
imp 1753 5919
imp 1911 5920
all 5921
spec 880 112 1695
spec 5922 6 5923
spec 5898 798 5924
mp 495 5925 1695
= 5297 4358
imp 5927 89
all 5928
imp 5929 89
+ 4363 5295
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
imp 5938 89
imp 5787 5939
imp 5940 89
imp 5941 89
imp 243 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 558 5950
= 3178 758
imp 5952 89
all 5953
imp 5954 89
+ 763 3176
= 17 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
imp 5963 89
imp 5029 5964
imp 5965 89
imp 5966 89
imp 243 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 1753 5975
all 5976
spec 1248 112 1695
spec 5977 5 5978
spec 5951 1 5979
mp 454 5980 1695
mp 5896 5926 5981
subst 5838 798 267 5869 5982
mp 5811 5812 5983
intro 5984
mp 5782 1695 5985
intro 5986
imp 5665 400
imp 558 5684
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5670 5993
imp 495 5994
imp 5995 89
imp 5988 5996
imp 5997 89
imp 5998 89
imp 504 5999
imp 6000 89
spec 5780 5 1695
imp 5747 505
imp 1552 5766
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5752 6008
imp 1500 6009
imp 6010 89
imp 6003 6011
imp 6012 89
imp 6013 89
imp 1506 6014
imp 6015 89
imp 5680 6016
imp 5674 6017
imp 558 6018
imp 5752 6019
imp 1500 6020
= 311 4356
imp 6022 89
all 6023
imp 6024 89
= 756 0
imp 6026 400
= 8 3179
imp 6028 89
all 6029
imp 6030 89
s 3179
+ 6032 1
= 6033 317
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 1942 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6025 6046
imp 1911 6047
imp 6048 89
imp 6027 6049
imp 6050 89
imp 6051 89
imp 1907 6052
imp 6053 89
imp 5762 6054
imp 5756 6055
imp 1753 6056
imp 6025 6057
imp 1911 6058
all 6059
imp 2195 400
= 563 408
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 562 6066
imp 6067 89
imp 6068 89
imp 3660 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 499 6074
imp 2186 6075
imp 6076 89
imp 506 6077
imp 6078 89
imp 6079 89
imp 6061 6080
imp 6081 89
imp 2074 6082
imp 458 6083
imp 1978 6084
imp 499 6085
imp 2186 6086
all 6087
all 6088
spec 592 112 1695
spec 6089 267 6090
spec 6060 5 6091
spec 6021 1 6092
mp 495 6093 1695
spec 490 168 1695
mp 5670 6094 6095
mp 454 6096 1695
= 337 1264
imp 6098 89
all 6099
imp 6100 89
= 25 427
imp 6102 89
all 6103
imp 6104 89
imp 1586 108
imp 6105 6106
spec 125 1 1695
spec 124 168 6108
spec 6107 267 6109
mp 1263 6110 1695
spec 102 168 1695
mp 6101 6111 6112
mp 5576 6097 6113
mp 5582 6114 1695
mp 6001 6002 6115
intro 6116
mp 5782 1695 6117
intro 6118
mp 5583 5987 6119
intro 6120
dne 6121
intro 6122
mp 1269 1695 1695
intro 6124
intro 6125
mp 1271 1695 6126
intro 6127
dne 6128
mp 1269 6123 6129
intro 6130
mp 1263 1695 1695
intro 6132
intro 6133
mp 1271 1695 6134
intro 6135
dne 6136
mp 1263 6131 6137
intro 6138
mp 1272 1695 1695
intro 6140
intro 6141
mp 1274 1695 6142
intro 6143
dne 6144
mp 1272 6139 6145
intro 6146
mp 454 1695 1695
intro 6148
intro 6149
mp 1274 1695 6150
intro 6151
dne 6152
mp 454 6147 6153
intro 6154
mp 1275 6155 1695
mp 5782 1695 6156
intro 6157
gen 6158
mp 1277 5746 6159
intro 6160
dne 6161
mp 5700 1695 6162
intro 6163
gen 6164
mp 1288 1695 6165
intro 6166
dne 6167
intro 6168
gen 6169
mp 5604 5664 6170
intro 6171
gen 6172
mp 1292 5565 6173
intro 6174
* 127 402
s 6176
+ 6177 1
= 6178 4358
imp 6179 89
all 6180
imp 6181 89
+ 4363 6176
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 4882 6191
imp 6192 89
imp 6193 89
imp 243 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
* 263 316
s 6203
+ 6204 1
= 6205 3181
imp 6206 89
all 6207
imp 6208 89
+ 3186 6203
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 89
imp 4985 6218
imp 6219 89
imp 6220 89
imp 243 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
= 7 958
imp 6230 89
all 6231
imp 6232 89
* 1 958
+ 6234 5
= 402 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 262
imp 3172 6243
all 6244
all 6245
imp 6246 89
imp 6217 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 1084 262
imp 3215 6255
all 6256
all 6257
imp 6258 89
imp 5096 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
* 17 127
= 511 1154
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 1152 6273
imp 6274 89
imp 6275 262
imp 406 6276
all 6277
all 6278
imp 6279 89
imp 442 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
all 6288
all 6289
spec 1177 5 1695
spec 6290 1 6291
spec 1175 336 6292
spec 6267 6268 6293
* 402 407
s 6295
+ 6296 1
= 6297 3224
imp 6298 89
all 6299
imp 6300 89
+ 3229 6295
= 17 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
imp 6309 89
imp 5084 6310
imp 6311 89
imp 6312 89
imp 243 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 3266 1928
all 6322
all 6323
* 316 511
s 6325
+ 6326 1
= 6327 3272
imp 6328 89
all 6329
imp 6330 89
+ 3277 6325
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 89
imp 6324 6340
imp 6341 89
imp 6342 89
imp 243 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
= 112 236
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 234 6356
imp 6357 89
= 263 255
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 253 6363
imp 6364 89
= 263 1517
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 1516 6370
imp 6371 89
imp 6365 6372
imp 3215 6373
all 6374
all 6375
= 112 6302
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6301 6381
imp 6382 89
imp 6383 89
imp 6376 6384
imp 6385 89
imp 6386 89
imp 6358 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
spec 6349 5 1695
spec 6390 1 1695
* 51 112
s 6395
= 228 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 51
= 127 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
= 311 748
imp 6410 89
all 6411
imp 6412 89
= 311 2223
imp 6414 89
all 6415
imp 6416 89
* 51 127
s 6418
= 7 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 5
= 263 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
* 51 17
s 6433
= 7 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 5
= 112 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
imp 6432 6447
imp 6417 6448
spec 6245 0 1695
spec 6449 51 6450
spec 490 263 1695
mp 6413 6451 6452
mp 6409 6453 1695
mp 243 1695 6454
= 5 316
imp 6456 89
* 267 263
s 6458
= 514 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 512
= 402 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
+ 267 1
= 6473 2338
imp 6474 89
all 6475
imp 6476 89
= 1265 3211
imp 6478 89
all 6479
imp 6480 89
* 1264 402
s 6482
= 7 6483
imp 6484 89
all 6485
imp 6486 89
* 1 6483
+ 6488 5
= 316 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6487 6494
imp 6495 89
* 1264 127
s 6497
= 7 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 5
= 263 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
imp 6496 6511
imp 6481 6512
* 1 407
imp 1161 6242
imp 3266 6515
all 6516
spec 6517 6 1695
spec 6513 6514 6518
= 1265 6
imp 6520 89
all 6521
imp 6522 89
imp 1787 6523
spec 175 6 1695
spec 6524 316 6525
mp 1445 6526 1695
mp 6477 6519 6527
= 337 511
imp 6529 89
all 6530
imp 6531 89
* 336 402
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 316 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
= 1512 6483
imp 6548 89
all 6549
imp 6550 89
+ 6488 1510
= 316 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6551 6557
imp 6558 89
imp 6547 6559
imp 6532 6560
* 267 316
s 6562
= 1915 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 1913
= 407 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 1161 6576
imp 2570 6577
all 6578
spec 6579 5 1695
spec 6561 1 6580
mp 1445 6581 1695
all 6517
imp 3315 1194
all 6584
all 6585
= 337 3211
imp 6587 89
all 6588
imp 6589 89
imp 683 6547
imp 6590 6591
imp 6586 6592
s 2203
= 169 6594
imp 6595 89
all 6596
imp 6597 89
* 168 511
s 6599
= 7 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 5
= 1509 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
imp 6613 1161
imp 6598 6614
all 6615
all 6616
imp 6242 1161
imp 3266 6618
imp 6617 6619
all 6620
* 168 1509
s 6622
= 7 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 5
= 1912 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
imp 6636 1193
imp 1069 6637
all 6638
all 6639
imp 1084 1193
imp 1201 6641
imp 6640 6642
all 6643
all 6644
* 168 1912
s 6646
= 7 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 5
= 2203 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
= 1509 1077
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 1075 6665
imp 6666 89
imp 6660 6667
imp 1069 6668
all 6669
all 6670
= 407 1125
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 1123 6676
imp 6677 89
imp 6678 6613
imp 1201 6679
imp 6671 6680
all 6681
all 6682
all 6683
* 168 2203
s 6685
= 7 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 5
= 2303 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
imp 6699 1084
imp 1069 6700
all 6701
all 6702
imp 1208 6636
imp 1201 6704
imp 6703 6705
all 6706
all 6707
all 6708
all 6709
= 2396 1186
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 1184 6715
imp 6716 89
imp 6717 1084
imp 1069 6718
all 6719
all 6720
= 2203 1077
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 1075 6726
imp 6727 89
imp 1208 6728
imp 1201 6729
imp 6721 6730
all 6731
all 6732
all 6733
all 6734
all 6735
spec 1217 263 1695
spec 6736 127 6737
spec 6710 112 6738
spec 6684 17 6739
spec 6645 2223 6740
spec 6621 5 6741
spec 6593 1 6742
mp 6583 6743 1695
mp 3172 6744 1695
mp 262 6745 1695
mp 6242 6582 6746
mp 6472 6528 6747
intro 6748
= 25 407
imp 6750 89
all 6751
imp 6752 89
imp 2061 89
imp 6754 1787
imp 121 6755
spec 210 5 1695
spec 6756 316 6757
= 337 6
imp 6759 89
all 6760
imp 6761 89
imp 6762 121
spec 896 5 1695
spec 6763 316 6764
mp 3172 6765 1695
mp 6753 6758 6766
mp 6457 6767 1695
mp 1445 6749 6768
mp 526 1695 6769
intro 6770
* 17 1509
s 6772
+ 6773 1
* 5566 127
s 6775
= 6774 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 6772
= 263 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
subst 4503 5 316 1695 4505
* 3319 127
s 6791
= 1512 6792
imp 6793 89
all 6794
imp 6795 89
* 1 6792
+ 6797 1510
= 263 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6796 6803
imp 6804 89
* 2338 112
s 6806
= 7 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 5
= 127 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
= 2255 6807
imp 6821 89
all 6822
imp 6823 89
+ 6812 316
= 127 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
* 3211 127
s 6833
= 2339 6834
imp 6835 89
all 6836
imp 6837 89
* 1 6834
+ 6839 407
= 263 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6838 6845
imp 6846 89
= 7 6834
imp 6848 89
all 6849
imp 6850 89
+ 6839 5
= 263 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
= 316 1
imp 6859 6860
imp 6847 6861
* 3262 263
s 6863
= 169 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 17
= 402 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
= 7 6864
imp 6878 89
all 6879
imp 6880 89
+ 6869 5
= 402 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 104
imp 6877 6890
all 6891
= 169 6534
imp 6893 89
all 6894
imp 6895 89
+ 6539 17
= 316 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6896 6902
imp 6903 89
imp 6547 104
imp 6904 6905
all 6906
all 6907
= 407 664
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 662 6913
imp 6914 89
= 407 676
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 675 6920
imp 6921 89
imp 6922 104
imp 6915 6923
all 6924
all 6925
all 6926
spec 689 112 1695
spec 6927 17 6928
spec 6908 316 6929
spec 6892 402 6930
spec 6862 1 6931
* 2338 263
s 6933
= 2255 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 316
= 402 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
= 2339 2338
imp 6948 89
all 6949
imp 6950 89
+ 3211 1
= 6952 3211
imp 6953 89
all 6954
imp 6955 89
* 3211 402
s 6957
= 7 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 5
= 316 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 6971 6859
imp 6956 6972
spec 6517 316 1695
spec 6973 402 6974
spec 92 2223 1695
mp 6951 6975 6976
mp 6947 6977 1695
mp 6832 6932 6978
= 169 1002
imp 6980 89
all 6981
imp 6982 89
* 1 1002
+ 6984 17
= 263 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
subst 6992 5 316 1695 1695
mp 6820 6979 6993
subst 6805 402 1 6994 1695
subst 6789 316 5 6790 6995
mp 526 1695 6996
intro 6997
mp 6457 6771 6998
intro 6999
dne 7000
intro 7001
intro 7002
gen 7003
gen 7004
mp 4985 1695 7005
mp 6217 7006 1695
intro 7007
mp 6220 6455 7008
intro 7009
mp 6223 6394 7010
intro 7011
mp 6392 6393 7012
intro 7013
intro 7014
mp 6246 1695 1695
intro 7016
intro 7017
mp 6248 1695 7018
intro 7019
dne 7020
mp 6246 7015 7021
intro 7022
mp 6217 1695 1695
intro 7024
intro 7025
mp 6248 1695 7026
intro 7027
dne 7028
mp 6217 7023 7029
intro 7030
mp 6249 7031 1695
mp 6351 1695 7032
intro 7033
gen 7034
mp 6251 1695 7035
intro 7036
dne 7037
mp 6321 1695 7038
intro 7039
gen 7040
mp 6254 6294 7041
intro 7042
dne 7043
intro 7044
mp 442 1695 1695
intro 7046
intro 7047
mp 821 1695 7048
intro 7049
dne 7050
mp 442 7045 7051
intro 7052
mp 820 1695 1695
intro 7054
intro 7055
mp 821 1695 7056
intro 7057
dne 7058
mp 820 7053 7059
intro 7060
mp 822 1695 1695
intro 7062
intro 7063
mp 824 1695 7064
intro 7065
dne 7066
mp 822 7061 7067
intro 7068
mp 243 1695 1695
intro 7070
intro 7071
mp 824 1695 7072
intro 7073
dne 7074
mp 243 7069 7075
intro 7076
mp 825 7077 1695
mp 6229 1695 7078
intro 7079
gen 7080
mp 827 1695 7081
intro 7082
dne 7083
mp 6202 1695 7084
intro 7085
gen 7086
mp 830 1695 7087
intro 7088
dne 7089
intro 7090
gen 7091
gen 7092
gen 7093
mp 1249 6175 7094
intro 7095
* 336 316
s 7097
= 7 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 5
= 407 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 89
all 7112
imp 1193 89
all 7114
imp 7115 89
= 1509 255
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 253 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
all 7126
spec 746 402 1695
spec 7127 263 7128
spec 7116 5 7129
= 169 7098
imp 7131 89
all 7132
imp 7133 89
+ 7103 17
= 407 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
* 427 407
s 7143
= 7 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 5
= 511 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
= 169 961
imp 7158 89
all 7159
imp 7160 89
* 1 961
+ 7162 17
= 402 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
= 7 961
imp 7171 89
all 7172
imp 7173 89
+ 7162 5
= 402 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
* 427 402
s 7183
= 169 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 17
= 316 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
= 7 7184
imp 7198 89
all 7199
imp 7200 89
+ 7189 5
= 316 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
imp 7209 104
imp 7197 7210
* 531 316
s 7212
= 169 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 17
= 407 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
= 7 7213
imp 7227 89
all 7228
imp 7229 89
+ 7218 5
= 407 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 7238 104
imp 7226 7239
all 7240
* 336 407
s 7242
= 169 7243
imp 7244 89
all 7245
imp 7246 89
* 1 7243
+ 7248 17
= 511 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
= 7 7243
imp 7257 89
all 7258
imp 7259 89
+ 7248 5
= 511 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7260 7266
imp 7267 89
imp 7268 104
imp 7256 7269
all 7270
all 7271
= 1509 664
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 662 7277
imp 7278 89
= 1509 676
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 675 7284
imp 7285 89
imp 7286 104
imp 7279 7287
all 7288
all 7289
all 7290
spec 689 263 1695
spec 7291 127 7292
spec 7272 17 7293
spec 7241 1 7294
spec 7211 5 7295
= 563 263
imp 7297 89
all 7298
imp 7299 89
imp 7157 7209
imp 7300 7301
imp 406 6614
all 7303
spec 7304 17 1695
spec 7302 1 7305
mp 2177 7306 1695
mp 7111 7307 1695
mp 7182 7296 7308
mp 7170 7309 1695
subst 7157 1 5 7310 1695
mp 7142 1695 7311
intro 7312
gen 7313
mp 7113 7130 7314
intro 7315
dne 7316
intro 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
gen 7325
gen 7326
mp 1218 7096 7327
intro 7328
imp 562 908
imp 315 7330
all 7331
+ 263 17
+ 7333 1
= 7334 5
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 89
imp 315 7342
imp 7343 89
imp 7344 89
all 7345
+ 402 112
+ 7347 1
= 7348 5
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 911 7353
imp 7354 89
imp 7355 89
imp 315 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
spec 921 113 1695
spec 7361 5 7362
imp 1193 262
imp 510 7364
all 7365
all 7366
imp 7367 89
imp 1362 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 1161 1132
imp 406 7377
all 7378
all 7379
imp 7380 89
all 7381
imp 1556 908
imp 315 7383
all 7384
= 1902 5
imp 7386 89
all 7387
imp 7388 89
imp 1193 1132
imp 510 7390
all 7391
all 7392
imp 7393 89
all 7394
imp 7395 89
imp 7389 7396
imp 7385 7397
imp 315 7398
= 2191 5
imp 7400 89
all 7401
imp 7402 89
imp 6613 1132
imp 1069 7404
all 7405
all 7406
imp 7407 89
all 7408
imp 7409 89
imp 7403 7410
imp 911 7411
imp 315 7412
all 7413
= 2295 5
imp 7415 89
all 7416
imp 7417 89
= 1912 1077
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 1075 7423
imp 7424 89
imp 7425 1132
imp 1069 7426
all 7427
all 7428
imp 7429 89
all 7430
imp 7431 89
imp 7418 7432
imp 911 7433
imp 315 7434
all 7435
all 7436
spec 1145 127 1695
spec 7437 112 7438
spec 7414 17 7439
spec 7399 1 7440
mp 315 7441 1695
mp 7332 7442 1695
= 1501 7333
imp 7444 89
all 7445
imp 7446 89
= 1902 7347
imp 7448 89
all 7449
imp 7450 89
imp 7352 7389
imp 7451 7452
= 2191 17
imp 7454 89
all 7455
imp 7456 89
imp 108 7403
imp 7457 7458
all 7459
spec 125 127 1695
spec 7460 4669 7461
spec 7453 1 7462
= 4669 4669
spec 7445 5 1695
refl 4669
law 7466
mp 7464 7465 7467
intro 7468
mp 7447 7463 7469
mp 7338 7470 1695
mp 2682 7443 7471
= 1557 1450
imp 7473 89
all 7474
imp 7475 89
+ 1455 263
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
imp 6613 262
imp 1445 7485
all 7486
all 7487
imp 7488 89
imp 7484 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
* 531 112
s 7498
= 563 7499
imp 7500 89
all 7501
imp 7502 89
* 1 7499
+ 7504 127
= 5 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7503 7510
imp 7511 89
= 127 6235
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 6233 7517
imp 7518 89
= 112 6235
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 6233 7524
imp 7525 89
imp 7519 7526
imp 510 7527
all 7528
all 7529
imp 7530 89
imp 7512 7531
imp 7532 89
imp 7533 89
all 7534
imp 1556 993
imp 315 7536
all 7537
imp 2152 1055
imp 315 7539
all 7540
* 748 127
s 7542
= 169 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 17
= 5 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
= 263 1077
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 1075 7561
imp 7562 89
imp 7563 1091
imp 1445 7564
all 7565
all 7566
imp 7567 89
imp 7556 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 458 7573
imp 7541 7574
imp 499 7575
imp 458 949
imp 315 7577
all 7578
= 5 7163
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7161 7584
imp 7585 89
= 402 1154
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 1152 7591
imp 7592 89
= 112 1154
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 1152 7598
imp 7599 89
imp 7593 7600
imp 1069 7601
all 7602
all 7603
imp 7604 89
imp 7586 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 562 7610
imp 7579 7611
imp 945 7612
all 7613
spec 1107 1 1695
spec 1106 5 7615
spec 7614 112 7616
spec 7576 17 7617
mp 394 7618 1695
mp 7538 7619 1695
= 7348 17
imp 7621 89
all 7622
imp 7623 89
= 113 7347
imp 7625 89
all 7626
imp 7627 89
+ 316 127
= 128 7629
imp 7630 89
all 7631
imp 7632 89
+ 7629 1
= 7634 5
imp 7635 89
all 7636
imp 7637 89
imp 7638 1117
imp 7633 7639
spec 5363 7333 5364
spec 7640 5 7641
+ 17 263
= 7643 7333
spec 7626 263 1695
spec 4617 263 4618
mp 7644 7645 7646
intro 7647
mp 7628 7642 7648
mp 7624 7649 1695
mp 117 7620 7650
= 2117 2225
imp 7652 89
all 7653
imp 7654 89
+ 2230 402
= 17 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 6636 262
imp 2202 7664
all 7665
all 7666
imp 7667 89
imp 7663 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
spec 7674 1 1695
imp 1193 7526
imp 510 7678
all 7679
all 7680
imp 7681 89
imp 7512 7682
imp 7683 89
spec 7492 17 1695
mp 7512 1695 1695
= 337 407
imp 7687 89
all 7688
imp 7689 89
= 263 6540
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 6538 7695
imp 7696 89
= 127 6540
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 6538 7702
imp 7703 89
imp 7697 7704
imp 7690 7705
= 263 1154
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 1152 7711
imp 7712 89
imp 7593 7713
imp 2202 7714
all 7715
spec 7716 5 1695
spec 7706 1 7717
mp 510 7718 1695
* 336 511
s 7720
= 7 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 5
= 1509 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
imp 7734 7697
imp 7690 7735
imp 6636 7593
imp 2202 7737
all 7738
spec 7739 5 1695
spec 7736 1 7740
mp 510 7741 1695
mp 1193 7742 1695
mp 7519 7719 7743
intro 7744
intro 7745
gen 7746
gen 7747
mp 7681 7686 7748
intro 7749
mp 7684 7685 7750
intro 7751
mp 7494 7677 7752
intro 7753
intro 7754
mp 7530 1695 1695
intro 7756
intro 7757
mp 7532 1695 7758
intro 7759
dne 7760
mp 7530 7755 7761
intro 7762
intro 7686
intro 7764
mp 7532 1695 7765
intro 7766
dne 7767
mp 7512 7763 7768
intro 7769
mp 7533 7770 1695
mp 7676 1695 7771
intro 7772
gen 7773
mp 7535 7651 7774
intro 7775
dne 7776
mp 7497 1695 7777
intro 7778
gen 7779
mp 7382 7472 7780
intro 7781
dne 7782
intro 7783
mp 7338 1695 1695
intro 7785
intro 7786
mp 7340 1695 7787
intro 7788
dne 7789
mp 7338 7784 7790
intro 7791
mp 7332 1695 1695
intro 7793
intro 7794
mp 7340 1695 7795
intro 7796
dne 7797
mp 7332 7792 7798
intro 7799
mp 7341 1695 1695
intro 7801
intro 7802
mp 7343 1695 7803
intro 7804
dne 7805
mp 7341 7800 7806
intro 7807
mp 315 1695 1695
intro 7809
intro 7810
mp 7343 1695 7811
intro 7812
dne 7813
mp 315 7808 7814
intro 7815
mp 7344 7816 1695
mp 7376 1695 7817
intro 7818
gen 7819
mp 7346 7363 7820
intro 7821
dne 7822
gen 7823
gen 7824
gen 7825
gen 7826
mp 1178 7329 7827
intro 7828
= 169 127
imp 7830 89
all 7831
imp 7832 89
imp 1161 7526
imp 7833 7834
all 7835
all 7836
imp 7837 89
all 7838
imp 7839 89
imp 458 7840
all 7841
= 25 17
imp 7843 89
all 7844
imp 7845 89
spec 7841 5 1695
spec 92 5 1695
mp 7846 7847 7848
intro 7849
= 169 427
imp 7851 89
all 7852
imp 7853 89
imp 7854 7834
all 7855
all 7856
imp 7857 89
all 7858
imp 7859 89
imp 1000 7860
imp 7841 7861
all 7862
= 2 17
imp 7864 89
all 7865
imp 7866 89
imp 247 1133
all 7868
all 7869
imp 7870 89
all 7871
imp 7872 89
imp 7867 7873
ind 7841
= 0 255
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 253 7880
imp 7881 89
imp 6242 7882
imp 247 7883
all 7884
all 7885
spec 7871 0 1695
= 337 0
imp 7888 89
all 7889
imp 7890 89
imp 97 1787
imp 7891 7892
spec 2875 0 2876
spec 7893 5 7894
mp 247 7895 1695
spec 97 5 1695
mp 7867 7896 7897
mp 2869 2870 7898
intro 7899
dne 7900
intro 7901
intro 7902
gen 7903
gen 7904
mp 7886 7887 7905
intro 7906
intro 7907
mp 7874 7875 7908
mp 458 1695 1695
= 169 531
imp 7911 89
all 7912
imp 7913 89
imp 1193 1091
imp 7914 7915
all 7916
all 7917
imp 7918 89
all 7919
imp 7920 89
imp 6547 89
all 7922
imp 1161 89
all 7924
imp 7925 89
= 511 255
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 253 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
all 7936
spec 746 263 1695
spec 7937 127 7938
spec 7926 5 7939
imp 6613 7600
imp 752 7941
all 7942
all 7943
imp 7944 89
all 7945
imp 7946 89
* 427 263
s 7948
= 169 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 17
= 5 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
imp 7713 7600
imp 406 7963
all 7964
all 7965
imp 7966 89
imp 7962 7967
imp 7968 89
imp 7969 89
all 7970
= 59 402
imp 7972 89
all 7973
imp 7974 89
imp 1556 7975
imp 315 7976
all 7977
* 531 402
s 7979
= 169 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 17
= 5 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
= 402 1186
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 1184 7998
imp 7999 89
= 112 1186
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 1184 8005
imp 8006 89
imp 8000 8007
imp 510 8008
all 8009
all 8010
imp 8011 89
imp 7993 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 1556 8017
imp 7978 8018
imp 1487 8019
= 59 316
imp 8021 89
all 8022
imp 8023 89
imp 458 8024
imp 315 8025
all 8026
= 5 7135
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 7134 8032
imp 8033 89
= 316 6606
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 6604 8039
imp 8040 89
= 112 6606
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 6604 8046
imp 8047 89
imp 8041 8048
imp 1069 8049
all 8050
all 8051
imp 8052 89
imp 8034 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 2152 8058
imp 8027 8059
imp 2190 8060
all 8061
= 407 1077
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 1075 8067
imp 8068 89
imp 8069 1091
imp 1069 8070
all 8071
all 8072
imp 8073 89
imp 1065 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 458 8079
imp 1058 8080
imp 499 8081
all 8082
all 8083
spec 1107 5 1695
spec 8084 112 8085
spec 8062 17 8086
spec 8020 1 8087
mp 945 8088 1695
imp 2254 7975
imp 315 8090
spec 8091 1 1695
mp 315 8092 1695
= 128 402
imp 8094 89
all 8095
imp 8096 89
= 25 263
imp 8098 89
all 8099
imp 8100 89
imp 2682 108
imp 8101 8102
spec 124 112 6108
spec 8103 263 8104
mp 562 8105 1695
mp 8097 8106 1695
mp 2152 8093 8107
intro 8108
intro 8109
gen 8110
mp 952 8089 8111
= 2191 127
imp 8113 89
all 8114
imp 8115 89
imp 7418 108
imp 6753 8117
spec 124 402 6108
spec 8118 112 8119
* 427 316
s 8121
= 7 8122
imp 8123 89
all 8124
imp 8125 89
* 1 8122
+ 8127 5
= 407 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
imp 8135 2337
= 8 511
imp 8137 89
all 8138
imp 8139 89
imp 1193 8140
all 8141
= 8 1509
imp 8143 89
all 8144
imp 8145 89
imp 7123 8146
all 8147
all 8148
spec 1112 402 1695
spec 8149 263 8150
spec 8142 17 8151
spec 8136 1 8152
mp 6547 8153 1695
mp 2254 8120 8154
mp 8116 8155 1695
mp 562 8112 8156
imp 6636 8007
imp 4352 8158
all 8159
all 8160
imp 8161 89
all 8162
imp 8163 89
spec 8162 1 1695
= 5 263
imp 8166 89
= 337 316
imp 8168 89
all 8169
imp 8170 89
= 402 7261
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 7260 8176
imp 8177 89
= 127 7261
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 7260 8183
imp 8184 89
imp 8178 8185
imp 8171 8186
= 263 6606
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 6604 8192
imp 8193 89
imp 8041 8194
imp 1445 8195
all 8196
spec 8197 5 1695
spec 8187 1 8198
mp 406 8199 1695
* 336 1509
s 8201
= 7 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 5
= 1912 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 8178
imp 8171 8216
imp 6660 8041
imp 1445 8218
all 8219
spec 8220 5 1695
spec 8217 1 8221
mp 406 8222 1695
mp 6613 8223 1695
mp 7713 8200 8224
intro 8225
= 25 402
imp 8227 89
all 8228
imp 8229 89
spec 6756 263 6757
spec 6763 263 6764
mp 752 8232 1695
mp 8230 8231 8233
mp 8167 8234 1695
mp 406 8226 8235
mp 7600 1695 8236
intro 8237
* 6 407
s 8239
= 169 8240
imp 8241 89
all 8242
imp 8243 89
* 1 8240
+ 8245 17
= 127 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
subst 4503 5 263 1695 4505
* 748 511
s 8255
= 7 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 5
= 1509 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
* 2223 407
s 8270
= 7 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 5
= 127 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
= 563 8256
imp 8285 89
all 8286
imp 8287 89
+ 8261 127
= 1509 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8288 8294
imp 8295 89
* 2223 1509
s 8297
= 1557 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 263
= 1912 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
= 7 8298
imp 8312 89
all 8313
imp 8314 89
+ 8303 5
= 1912 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
imp 8323 5130
imp 8311 8324
* 2338 1912
s 8326
= 169 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 17
= 2203 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
= 7 8327
imp 8341 89
all 8342
imp 8343 89
+ 8332 5
= 2203 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8344 8350
imp 8351 89
imp 8352 104
imp 8340 8353
all 8354
* 336 2203
s 8356
= 169 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 17
= 2303 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
= 7 8357
imp 8371 89
all 8372
imp 8373 89
+ 8362 5
= 2303 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8374 8380
imp 8381 89
imp 8382 104
imp 8370 8383
all 8384
all 8385
= 2396 664
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 662 8391
imp 8392 89
= 2396 676
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 675 8398
imp 8399 89
imp 8400 104
imp 8393 8401
all 8402
all 8403
all 8404
spec 689 511 1695
spec 8405 407 8406
spec 8386 263 8407
spec 8355 112 8408
spec 8325 1 8409
mp 8296 8410 1695
mp 8269 8411 1695
subst 8284 112 1 8412 1695
intro 8413
* 6 1509
s 8415
= 169 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 17
= 1912 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
= 1 402
refl 263
law 8431
subst 8430 263 5 8254 8432
subst 8429 5 263 8433 1695
mp 8269 8414 8434
subst 8253 263 5 8254 8435
mp 7600 1695 8436
intro 8437
mp 8167 8238 8438
intro 8439
dne 8440
intro 8441
intro 8442
gen 8443
gen 8444
mp 7944 8165 8445
intro 8446
intro 8447
mp 7966 1695 1695
intro 8449
intro 8450
mp 7968 1695 8451
intro 8452
dne 8453
mp 7966 8448 8454
intro 8455
mp 7962 1695 1695
intro 8457
intro 8458
mp 7968 1695 8459
intro 8460
dne 8461
mp 7962 8456 8462
intro 8463
mp 7969 8464 1695
mp 8164 1695 8465
intro 8466
gen 8467
mp 7971 8157 8468
intro 8469
dne 8470
mp 7947 1695 8471
intro 8472
gen 8473
mp 7923 7940 8474
intro 8475
dne 8476
mp 7921 1695 8477
intro 8478
gen 8479
mp 7839 7910 8480
intro 8481
dne 8482
intro 8483
= 25 168
imp 8485 89
all 8486
imp 8487 89
imp 186 108
imp 8488 8489
spec 124 193 6108
spec 8490 17 8491
spec 102 1 1695
mp 102 8492 8493
mp 1000 8494 1695
mp 458 8484 8495
intro 8496
intro 8497
gen 8498
mp 7863 7909 8499
mp 7842 7850 8500
intro 8501
intro 8502
intro 8503
gen 8504
gen 8505
gen 8506
gen 8507
mp 1146 7829 8508
intro 8509
mp 259 1695 1695
intro 8511
intro 8512
mp 261 1695 8513
intro 8514
dne 8515
+ 5 254
= 8517 127
spec 8099 254 1695
* 5 658
+ 17 8520
= 8521 1
= 1 263
refl 127
law 8524
subst 8523 127 255 1695 8525
= 25 42
spec 15 5 1695
spec 8527 254 8528
subst 8522 255 127 8526 8529
mp 8518 8519 8530
intro 8531
mp 8101 1695 8532
intro 8533
gen 8534
mp 258 8516 8535
intro 8536
dne 8537
intro 8538
gen 8539
gen 8540
gen 8541
gen 8542
mp 1113 8510 8543
intro 8544
* 6 263
s 8546
* 8547 1
* 7949 17
s 8549
= 8548 8550
imp 8551 89
all 8552
imp 8553 89
imp 2004 8554
all 8555
imp 8556 89
all 8557
imp 204 949
imp 315 8559
all 8560
* 6 402
s 8562
* 8563 1
* 6534 17
s 8565
= 8564 8566
imp 8567 89
all 8568
imp 8569 89
imp 1000 8570
all 8571
imp 8572 89
all 8573
imp 8574 89
imp 8561 8575
imp 945 8576
spec 1017 17 1695
spec 8577 5 8578
mp 499 8579 1695
mp 1058 8580 1695
= 337 7949
imp 8582 89
all 8583
imp 8584 89
+ 7954 112
= 5 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 1161 7600
imp 406 8594
all 8595
all 8596
imp 8597 89
imp 8593 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
* 658 5
s 8604
* 657 263
+ 8606 17
* 8605 8607
+ 263 8608
= 8609 664
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 662 8614
imp 8615 89
* 7980 112
s 8617
* 7979 316
+ 8619 127
* 8618 8620
+ 316 8621
= 8622 1077
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 1075 8627
imp 8628 89
imp 1084 8629
imp 1069 8630
all 8631
all 8632
imp 8633 89
imp 8616 8634
imp 8635 89
s 643
* 248 127
+ 8638 5
* 8637 8639
+ 127 8640
spec 8601 8641 1695
= 25 657
imp 8643 89
all 8644
imp 8645 89
imp 121 6762
spec 175 5 1695
spec 8647 248 8648
= 128 657
imp 8650 89
all 8651
imp 8652 89
= 25 127
imp 8654 89
all 8655
imp 8656 89
= 113 263
imp 8658 89
all 8659
imp 8660 89
imp 2682 121
imp 8661 8662
= 128 17
imp 8664 89
all 8665
imp 8666 89
imp 108 1117
imp 8667 8668
all 8669
spec 125 5 1695
spec 8670 112 8671
spec 8663 248 8672
mp 8657 8673 1695
+ 6418 1
= 8675 657
imp 8676 89
all 8677
imp 8678 89
= 128 6418
imp 8680 89
all 8681
imp 8682 89
* 51 263
= 1501 8684
imp 8685 89
all 8686
imp 8687 89
+ 8684 1
= 8689 5
imp 8690 89
all 8691
imp 8692 89
imp 8693 2682
imp 8688 8694
= 1902 17
imp 8696 89
all 8697
imp 8698 89
imp 108 7389
imp 8699 8700
all 8701
spec 125 112 1695
spec 8702 6395 8703
spec 8695 248 8704
= 112 6395
imp 5130 2682
spec 110 112 1695
spec 8707 6395 8708
= 1 6418
spec 56 112 1695
refl 6395
law 8712
subst 8710 6395 112 8711 8713
mp 8706 8709 8714
mp 8683 8705 8715
= 128 127
imp 8717 89
all 8718
imp 8719 89
= 311 427
imp 8721 89
all 8722
imp 8723 89
= 8689 428
imp 8725 89
all 8726
imp 8727 89
imp 2682 8728
imp 8724 8729
= 311 531
imp 8731 89
all 8732
imp 8733 89
+ 6433 1
= 8735 532
imp 8736 89
all 8737
imp 8738 89
imp 108 8739
imp 8734 8740
all 8741
= 8735 148
imp 8743 89
all 8744
imp 8745 89
imp 108 8746
imp 499 8747
all 8748
all 8749
spec 157 51 1695
spec 8750 168 8751
spec 8742 112 8752
spec 8730 112 8753
spec 490 17 1695
mp 5704 8754 8755
spec 92 112 1695
mp 8720 8756 8757
mp 8679 8716 8758
mp 8653 8674 8759
mp 8646 8649 8760
mp 662 1695 8761
* 1 8639
+ 8763 127
* 8764 249
+ 8765 5
= 8641 8766
spec 8611 8764 1695
s 1032
* 8769 8607
+ 263 8770
* 1 8607
+ 8772 263
* 8773 658
+ 8774 17
= 8771 8775
* 7949 1
s 8777
* 7948 402
+ 8779 5
* 8778 8780
+ 402 8781
* 1 8780
+ 8783 402
* 8784 7949
+ 8785 5
= 8782 8786
all 8787
* 7980 1
s 8789
* 7979 17
+ 8791 5
* 8790 8792
+ 17 8793
* 1 8792
+ 8795 17
* 8796 7980
+ 8797 5
= 8794 8798
all 8799
all 8800
spec 1030 248 1695
spec 8801 127 8802
spec 8788 5 8803
spec 8776 1 8804
mp 8767 8768 8805
intro 8806
mp 8613 8762 8807
intro 8808
mp 8616 1695 8809
* 1071 1
= 8811 8621
imp 8812 89
all 8813
imp 8814 89
* 7098 1
= 8816 5
imp 8817 89
all 8818
imp 8819 89
+ 407 5
= 8821 7135
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 7134 8826
imp 8827 89
imp 8820 8828
imp 7142 8829
+ 8779 112
* 8550 8831
= 169 7144
imp 8833 89
all 8834
imp 8835 89
+ 7149 17
= 511 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
* 7144 1
= 8845 5
imp 8846 89
all 8847
imp 8848 89
+ 511 5
= 8850 8837
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8836 8855
imp 8856 89
imp 8849 8857
imp 8844 8858
all 8859
= 169 7721
imp 8861 89
all 8862
imp 8863 89
+ 7726 17
= 1509 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8864 8870
imp 8871 89
* 7721 1
= 8873 5
imp 8874 89
all 8875
imp 8876 89
+ 1509 5
= 8878 8865
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8864 8883
imp 8884 89
imp 8877 8885
imp 8872 8886
all 8887
all 8888
= 1912 664
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 662 8894
imp 8895 89
+ 1912 5
= 8897 664
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 662 8902
imp 8903 89
imp 1036 8904
imp 8896 8905
all 8906
all 8907
all 8908
spec 1050 402 1695
spec 8909 263 8910
spec 8889 5 8911
spec 8860 1 8912
spec 8830 8832 8913
mp 1084 8914 1695
= 8811 8618
imp 8916 89
all 8917
imp 8918 89
* 748 316
s 8920
* 8921 127
s 8922
= 8816 8923
imp 8924 89
all 8925
imp 8926 89
* 8923 5
= 8816 8928
imp 8929 89
all 8930
imp 8931 89
imp 8927 8932
= 8845 17
imp 8934 89
all 8935
imp 8936 89
= 8845 69
imp 8938 89
all 8939
imp 8940 89
imp 8937 8941
all 8942
spec 893 8547 1695
spec 8943 8550 8944
spec 8933 8831 8945
= 7 402
imp 8947 89
all 8948
imp 8949 89
* 6 316
s 8951
* 8952 1
= 8953 8923
imp 8954 89
all 8955
imp 8956 89
imp 8950 8957
spec 8958 5 1695
mp 1069 8959 1695
mp 8919 8946 8960
mp 8815 8915 8961
intro 8962
intro 8963
gen 8964
gen 8965
mp 8633 8810 8966
intro 8967
mp 8636 8642 8968
intro 8969
mp 8603 1695 8970
intro 8971
gen 8972
mp 8558 8581 8973
intro 8974
dne 8975
intro 8976
intro 8977
intro 8978
gen 8979
gen 8980
gen 8981
gen 8982
mp 1108 8545 8983
intro 8984
mp 662 1695 1695
intro 8986
intro 8987
mp 670 1695 8988
intro 8989
dne 8990
mp 662 1695 8991
mp 668 1695 1695
intro 8993
intro 8994
mp 670 1695 8995
intro 8996
dne 8997
+ 402 17
= 8999 8586
imp 9000 89
all 9001
imp 9002 89
= 8777 17
imp 9004 89
all 9005
+ 316 112
+ 7985 127
= 9007 9008
imp 9009 89
all 9010
imp 9011 89
* 8 7949
+ 9013 112
= 8999 9014
spec 9010 8 1695
* 18 7980
+ 9017 127
= 4616 9018
* 5 7949
+ 9020 112
= 1 316
refl 402
law 9023
subst 9022 402 9021 1695 9024
* 17 7980
+ 9026 127
+ 9027 1
= 9028 9018
* 7980 5
= 1 9030
refl 8777
law 9032
subst 9031 8777 17 1695 9033
subst 5133 17 8777 9034 5141
+ 9027 9030
= 9036 1
* 127 263
* 1 9038
* 5 9038
+ 264 112
+ 9040 9041
+ 5 9042
+ 3153 9043
+ 9039 9044
+ 1 9045
= 1 9018
= 9018 1
+ 9040 264
+ 5 9049
+ 3153 9050
+ 9039 9051
+ 1 9052
+ 9053 112
* 263 402
* 5 9055
* 17 9055
+ 9057 5131
+ 17 9058
+ 691 9059
+ 9056 9060
+ 5 9061
+ 9062 127
= 9063 1
+ 9052 112
+ 1 9065
+ 9061 127
+ 5 9067
= 9068 8
= 9067 1
+ 9051 112
+ 9039 9071
+ 9060 127
+ 9056 9073
+ 9056 1
= 9074 9075
= 9073 1
+ 9050 112
+ 3153 9078
+ 9059 127
+ 691 9080
= 9081 3129
= 9080 1
+ 9049 112
+ 5 9084
+ 9058 127
+ 17 9086
= 9087 25
+ 9058 1
+ 5131 1
+ 9057 9090
= 9089 9091
* 402 316
* 112 9093
+ 9094 5
+ 9095 1
+ 9094 8
= 9096 9097
all 9098
spec 23 9040 1695
spec 9099 264 9100
spec 9092 112 9101
refl 9085
law 9103
subst 9088 9084 9042 9102 9104
+ 9059 1
+ 17 9089
= 9106 9107
+ 112 8
= 159 9109
all 9110
spec 23 5 1695
spec 9111 9049 9112
spec 9108 112 9113
subst 9083 9085 9043 9105 9114
refl 9079
law 9116
subst 9082 9078 9043 9115 9117
+ 9060 1
+ 691 9106
= 9119 9120
+ 3134 5
+ 9122 1
+ 3134 8
= 9123 9124
all 9125
spec 23 3153 1695
spec 9126 9050 9127
spec 9121 112 9128
subst 9077 9079 9044 9118 9129
refl 9072
law 9131
subst 9076 9071 9044 9130 9132
+ 9061 1
+ 9056 9119
= 9134 9135
* 17 9093
+ 9137 5
+ 9138 1
+ 9137 8
= 9139 9140
all 9141
spec 23 9039 1695
spec 9142 9051 9143
spec 9136 112 9144
subst 9070 9072 9045 9133 9145
refl 9066
law 9147
subst 9069 9065 9045 9146 9148
+ 9062 1
+ 5 9134
= 9150 9151
spec 23 1 1695
spec 22 9052 9153
spec 9152 112 9154
subst 9064 9066 9046 9149 9155
+ 1 127
= 9018 9157
= 9017 1
+ 9038 263
+ 51 9160
* 13 9161
+ 5 17
+ 9055 402
+ 51 9164
* 9163 9165
= 9166 1
+ 9039 3153
+ 1 9168
+ 9169 9050
+ 9056 691
+ 5 9171
+ 9172 9059
= 9173 1
+ 9168 9050
+ 1 9175
+ 9171 9059
+ 5 9177
= 9178 8
+ 9171 1
+ 9056 3129
= 9180 9181
spec 9142 3153 9143
spec 9182 9050 9183
refl 9176
law 9185
subst 9179 9175 9052 9184 9186
+ 9172 1
+ 5 9180
= 9188 9189
spec 22 9168 9153
spec 9190 9050 9191
subst 9174 9176 9053 9187 9192
* 1 9161
* 5 9161
+ 9194 9195
* 5 9165
* 17 9165
+ 9197 9198
= 9199 1
+ 9169 9195
+ 9172 9198
= 9202 9188
= 9198 1
* 5 51
* 5 9160
+ 9205 9206
* 17 51
* 17 9164
+ 9208 9209
= 9210 1
+ 5 9206
+ 17 9209
= 9213 25
+ 9055 1
* 17 9215
+ 9057 70
= 9216 9217
* 112 8
+ 148 882
= 9219 9220
all 9221
spec 74 5 1695
spec 9222 9038 9223
spec 9218 263 9224
refl 9212
law 9226
subst 9214 9206 9049 9225 9227
+ 1 9209
= 9210 9229
refl 9207
law 9231
subst 9230 9205 5 4298 9232
subst 9211 9212 9050 9228 9233
* 17 311
+ 9208 70
= 9235 9236
spec 9222 51 9223
spec 9237 9160 9238
subst 9204 9207 9050 9234 9239
refl 9201
law 9241
subst 9203 9195 9050 9240 9242
+ 1 9198
= 9199 9244
= 9197 1
* 1 9160
+ 52 9247
* 5 9164
+ 9205 9249
= 9250 1
+ 1 9247
+ 5 9249
= 9253 8
* 5 9215
+ 9056 59
= 9255 9256
spec 74 1 1695
spec 73 9038 9258
spec 9257 263 9259
refl 9252
law 9261
subst 9254 9247 9168 9260 9262
+ 1 9249
= 9250 9264
spec 53 1 1695
refl 9248
law 9267
subst 9265 52 1 9266 9268
subst 9251 9252 9169 9263 9269
* 5 311
+ 9205 59
= 9271 9272
spec 73 51 9258
spec 9273 9160 9274
subst 9246 9248 9169 9270 9275
refl 9196
law 9277
subst 9245 9194 9169 9276 9278
subst 9200 9201 9170 9243 9279
* 9163 1
+ 59 70
= 9281 9282
spec 80 1 1695
spec 79 5 9284
spec 9283 9161 9285
subst 9167 9196 9170 9280 9286
subst 9167 9170 9053 9193 9287
* 13 7949
* 9163 7980
= 9290 9281
= 7980 1
+ 9160 51
+ 9164 51
= 9294 1
+ 51 263
+ 9038 9296
+ 9055 311
+ 51 9215
= 9298 9299
+ 9093 8
+ 9093 1
+ 5 9302
= 9301 9303
all 9304
spec 34 9038 1695
spec 9305 51 9306
spec 9300 263 9307
+ 9038 4659
+ 402 51
+ 9055 9310
= 9311 9215
+ 1 402
= 1902 9313
spec 15 263 1695
spec 9314 51 9315
refl 9309
law 9317
subst 9312 4659 9296 9316 9318
+ 9164 1
+ 9055 1902
= 9320 9321
+ 9093 5
+ 9323 1
= 9324 9301
all 9325
spec 23 9038 1695
spec 9326 263 9327
spec 9322 51 9328
subst 9295 9309 9297 9319 9329
subst 9295 9297 9161 9308 9330
s 9160
= 1 9294
+ 9160 0
s 9334
+ 9164 0
s 9336
= 9337 193
add0 9160
law 9339
refl 9335
law 9341
subst 9338 9334 9160 9340 9342
addS 9160 0
law 9344
subst 9295 9335 9332 9343 9345
refl 9293
law 9347
subst 9333 9293 9332 9346 9348
= 7980 193
= 7979 1
* 4645 263
* 9296 402
= 9353 1
+ 263 9038
spec 9314 9038 9315
+ 8684 9038
* 51 402
+ 9358 9055
+ 1 9055
= 9359 9360
spec 56 263 1695
refl 9357
law 9363
subst 9361 8684 263 9362 9364
* 9296 1
+ 55 3728
= 9366 9367
+ 51 5
* 9369 1
+ 55 59
= 9370 9371
all 9372
spec 80 51 1695
spec 9373 127 9374
spec 9368 263 9375
subst 9354 9357 9355 9365 9376
subst 9354 9355 9160 9356 9377
= 7979 4384
= 531 1
= 1 4659
= 4659 1
+ 127 0
s 9383
= 4223 193
add0 127
law 9386
refl 9384
law 9388
subst 9385 9383 127 9387 9389
addS 127 0
law 9391
subst 9382 9384 427 9390 9392
refl 4657
law 9394
subst 9381 4657 427 9393 9395
subst 9380 4657 4645 4662 9396
refl 7948
law 9398
subst 9379 427 4645 9397 9399
subst 9351 9352 9160 9378 9400
refl 7949
law 9402
subst 9350 7948 9160 9401 9403
subst 9292 9332 9293 9349 9404
subst 9292 9293 9161 9331 9405
refl 9289
law 9407
subst 9291 7949 9161 9406 9408
= 9017 7985
spec 8527 1 8528
refl 9013
law 9412
subst 9410 8 13 9411 9413
subst 9159 9289 9162 9409 9414
subst 9159 9162 9053 9288 9415
refl 9014
law 9417
subst 9158 9013 9053 9416 9418
subst 9048 9054 9046 9156 9419
subst 9047 9014 9046 9420 9418
+ 9043 9169
+ 5131 127
+ 9057 9423
+ 17 9424
+ 9425 9172
= 9426 1
+ 3153 9042
+ 9039 9428
+ 1 9429
+ 5 9430
+ 691 9424
+ 9056 9432
+ 5 9433
+ 17 9434
= 9435 1
+ 5 9429
+ 1 9437
+ 17 9433
+ 5 9439
= 9440 8
= 9439 1
+ 5 9428
+ 9039 9443
+ 17 9432
+ 9056 9445
= 9446 9075
+ 17 3129
+ 691 25
= 9448 9449
+ 5 113
= 9109 9451
all 9452
spec 34 5 1695
spec 9453 3153 9454
spec 9450 9042 9455
refl 9444
law 9457
subst 9447 9443 9044 9456 9458
+ 17 9075
+ 9056 25
= 9460 9461
spec 9453 9039 9454
spec 9462 9428 9463
subst 9442 9444 9045 9459 9464
refl 9438
law 9466
subst 9441 9437 9045 9465 9467
spec 9453 1 9454
spec 32 9429 9469
subst 9436 9438 9046 9468 9470
+ 9042 9169
+ 5 9472
+ 9424 9172
+ 17 9474
= 9475 25
= 9474 1
+ 3153 9041
+ 9039 9478
+ 1 9479
+ 9040 9480
+ 691 9423
+ 9056 9482
+ 5 9483
+ 9057 9484
= 9485 1
+ 9040 9479
+ 1 9487
+ 9057 9483
+ 5 9489
= 9490 8
= 9489 1
+ 9040 9478
+ 9039 9493
+ 9057 9482
+ 9056 9495
= 9496 9075
+ 9057 3129
+ 9057 1
+ 691 9499
= 9498 9500
+ 9094 1
+ 5 9502
= 9097 9503
all 9504
spec 34 9040 1695
spec 9505 3153 9506
spec 9501 9041 9507
refl 9494
law 9509
subst 9497 9493 9428 9508 9510
+ 9057 9075
+ 9056 9499
= 9512 9513
spec 9505 9039 9506
spec 9514 9478 9515
subst 9492 9494 9429 9511 9516
refl 9488
law 9518
subst 9491 9487 9429 9517 9519
+ 9057 8
+ 5 9499
= 9521 9522
spec 9505 1 9506
spec 9523 9479 9524
subst 9486 9488 9430 9520 9525
+ 9041 9169
+ 9040 9527
+ 9423 9172
+ 9057 9529
= 9530 9499
= 9529 1
+ 3153 112
+ 9039 9533
+ 1 9534
+ 264 9535
+ 691 127
+ 9056 9537
+ 5 9538
+ 5131 9539
= 9540 1
+ 264 9534
+ 1 9542
+ 5131 9538
+ 5 9544
= 9545 8
= 9544 1
+ 264 9533
+ 9039 9548
+ 5131 9537
+ 9056 9550
= 9551 9075
+ 5131 3129
+ 691 9090
= 9553 9554
+ 5295 8
+ 5295 1
+ 5 9557
= 9556 9558
all 9559
spec 34 264 1695
spec 9560 3153 9561
spec 9555 112 9562
refl 9549
law 9564
subst 9552 9548 9478 9563 9565
+ 5131 9075
+ 9056 9090
= 9567 9568
spec 9560 9039 9561
spec 9569 9533 9570
subst 9547 9549 9479 9566 9571
refl 9543
law 9573
subst 9546 9542 9479 9572 9574
+ 5131 8
+ 5 9090
= 9576 9577
spec 9560 1 9561
spec 9578 9534 9579
subst 9541 9543 9480 9575 9580
+ 112 9169
+ 264 9582
+ 127 9172
+ 5131 9584
= 9585 9090
= 9584 1
+ 112 9168
+ 1 9588
+ 127 9171
+ 5 9590
= 9591 8
= 9590 1
+ 112 3153
+ 9039 9594
+ 127 691
+ 9056 9596
= 9597 9075
= 128 9157
spec 15 112 1695
spec 9599 3153 9600
refl 9595
law 9602
subst 9598 9594 9533 9601 9603
+ 127 9075
+ 9056 128
= 9605 9606
+ 263 8
+ 5 1501
= 9608 9609
all 9610
spec 34 112 1695
spec 9611 9039 9612
spec 9607 3153 9613
subst 9593 9595 9534 9604 9614
refl 9589
law 9616
subst 9592 9588 9534 9615 9617
spec 9611 1 9612
spec 4652 9168 9619
subst 9587 9589 9535 9618 9620
refl 9583
law 9622
subst 9586 9582 9535 9621 9623
+ 9423 1
+ 5131 128
= 9625 9626
+ 5295 5
+ 9628 1
= 9629 9556
all 9630
spec 23 264 1695
spec 9631 112 9632
spec 9627 9169 9633
subst 9532 9583 9536 9624 9634
subst 9532 9536 9480 9581 9635
refl 9528
law 9637
subst 9531 9527 9480 9636 9638
+ 9424 1
+ 9057 9625
= 9640 9641
spec 9099 9041 9100
spec 9642 9169 9643
subst 9477 9528 9481 9639 9644
subst 9477 9481 9430 9526 9645
refl 9473
law 9647
subst 9476 9472 9430 9646 9648
+ 9425 1
+ 17 9640
= 9650 9651
spec 9111 9042 9112
spec 9652 9169 9653
subst 9427 9473 9431 9649 9654
subst 9427 9431 9046 9471 9655
+ 9043 8777
+ 9425 9030
= 9658 9650
= 9030 1
* 9161 1
* 9165 5
= 9662 1
* 9160 1
+ 55 9664
* 9164 5
+ 229 9666
= 9667 1
+ 1 9664
+ 5 9666
= 9670 8
= 9666 1
* 9038 1
+ 9673 3728
* 9055 5
* 402 5
+ 9675 9676
= 9677 1
+ 9039 3728
+ 9056 9676
= 9680 9075
* 402 1
= 9682 4384
spec 66 263 1695
spec 9683 1 9684
refl 9679
law 9686
subst 9681 3728 3153 9685 9687
+ 1 9676
= 9677 9689
= 9675 1
* 127 3153
* 263 691
= 9693 1
* 4521 263
* 264 1
* 5 3728
= 9696 9697
spec 85 127 4517
spec 9698 263 9699
* 3723 263
* 4532 402
= 9702 4384
= 3728 3153
spec 66 127 1695
spec 9704 1 9705
refl 9701
law 9707
subst 9703 3723 4521 9706 9708
= 1 9702
* 9676 1
* 402 59
= 9711 9712
all 9713
spec 86 127 1695
spec 9714 1 9715
spec 4535 263 9716
subst 9710 9701 9692 9717 9708
subst 9694 9701 9695 9709 9718
subst 9694 9695 9039 9700 9719
* 127 3728
* 263 9676
= 9722 3728
refl 9721
law 9724
subst 9723 3728 3153 9685 9725
* 9055 1
* 263 9682
= 9727 9728
spec 9714 263 9715
spec 9729 1 9730
subst 9691 9721 9692 9726 9731
subst 9691 9692 9039 9720 9732
refl 9674
law 9734
subst 9690 9673 9039 9733 9735
subst 9678 9679 9168 9688 9736
* 9164 1
+ 9727 9682
= 9738 9739
* 9323 1
* 9093 1
+ 9742 59
= 9741 9743
all 9744
spec 80 9038 1695
spec 9745 263 9746
spec 9740 1 9747
subst 9672 9674 9168 9737 9748
refl 9669
law 9750
subst 9671 9664 9168 9749 9751
+ 1 9666
= 9667 9753
refl 9665
law 9755
subst 9754 55 1 3042 9756
subst 9668 9669 9169 9752 9757
* 9165 1
+ 55 9738
= 9759 9760
spec 9373 9160 9374
spec 9761 1 9762
subst 9663 9665 9169 9758 9763
= 9030 64
subst 9765 7949 9161 9406 9033
subst 9660 9661 9169 9764 9766
refl 9657
law 9768
subst 9659 8777 9169 9767 9769
+ 1 9030
= 9036 9771
= 9027 1
= 9027 9157
= 9026 1
= 9026 70
refl 9020
law 9777
subst 9776 7949 9161 9406 9778
subst 9775 9195 9050 9240 9779
refl 9021
law 9781
subst 9774 9020 9050 9780 9782
subst 9773 9078 9043 9115 9783
+ 9021 8777
refl 9785
law 9786
subst 9772 9021 9043 9784 9787
subst 9037 9657 9422 9770 9788
subst 9037 9422 9046 9656 9789
subst 9037 9046 9014 9421 9790
subst 9029 8777 17 9035 9791
subst 9019 9021 402 9025 9792
mp 9015 9016 9793
intro 9794
mp 9012 1695 9795
intro 9796
gen 9797
mp 9006 1695 9798
intro 9799
dne 9800
mp 9003 1695 9801
intro 9802
gen 9803
mp 667 8998 9804
intro 9805
dne 9806
mp 1041 8992 9807
intro 9808
intro 9809
intro 9810
gen 9811
gen 9812
gen 9813
gen 9814
gen 9815
mp 1051 8985 9816
intro 9817
+ 4219 17
* 429 9819
+ 112 9820
= 9821 1
* 1 362
* 17 112
* 1 9824
* 112 112
* 17 9826
* 1 9827
+ 17 9824
+ 5 9829
+ 9828 9830
+ 9825 9831
+ 9823 9832
+ 64 9833
* 5 9819
+ 9835 112
* 9836 427
+ 9837 17
= 1 9838
= 9838 1
+ 9828 9829
+ 9825 9841
+ 9823 9842
+ 64 9843
+ 9844 5
* 5 6268
* 5 3043
* 127 127
* 112 9848
* 5 9849
+ 112 3043
+ 9850 9851
+ 9847 9852
+ 9846 9853
+ 1307 9854
+ 9855 17
= 9856 1
+ 9843 5
+ 64 9858
+ 9854 17
+ 1307 9860
+ 1307 1
= 9861 9862
= 9860 1
+ 9842 5
+ 9823 9865
+ 9853 17
+ 9846 9867
+ 9846 1
= 9868 9869
= 9867 1
+ 9841 5
+ 9825 9872
+ 9852 17
+ 9847 9874
+ 9847 1
= 9875 9876
= 9874 1
+ 9829 5
+ 9828 9879
+ 9851 17
+ 9850 9881
+ 9850 1
= 9882 9883
= 9881 1
+ 5 9824
+ 17 9886
+ 112 25
+ 17 113
= 9888 9889
spec 4653 5 4654
spec 9890 9824 9891
+ 9824 5
+ 17 9893
+ 3043 17
+ 112 9895
= 9896 113
+ 3043 1
+ 1 3043
= 9898 9899
spec 15 9824 1695
spec 9900 5 9901
refl 9894
law 9903
subst 9897 9893 9886 9902 9904
+ 9851 1
+ 112 9898
= 9906 9907
spec 4672 9824 4673
spec 9908 5 9909
subst 9885 9894 9887 9905 9910
subst 9885 9887 9830 9892 9911
refl 9880
law 9913
subst 9884 9879 9830 9912 9914
+ 9852 1
+ 9850 9906
= 9916 9917
* 263 263
* 127 9919
* 17 9920
+ 9921 5
+ 9922 1
+ 9921 8
= 9923 9924
all 9925
spec 23 9828 1695
spec 9926 9829 9927
spec 9918 5 9928
subst 9878 9880 9831 9915 9929
refl 9873
law 9931
subst 9877 9872 9831 9930 9932
+ 9853 1
+ 9847 9916
= 9934 9935
* 17 9038
+ 9937 5
+ 9938 1
+ 9937 8
= 9939 9940
all 9941
spec 23 9825 1695
spec 9942 9841 9943
spec 9936 5 9944
subst 9871 9873 9832 9933 9945
refl 9866
law 9947
subst 9870 9865 9832 9946 9948
+ 9854 1
+ 9846 9934
= 9950 9951
* 17 1219
+ 9953 5
+ 9954 1
+ 9953 8
= 9955 9956
all 9957
spec 23 9823 1695
spec 9958 9842 9959
spec 9952 5 9960
subst 9864 9866 9833 9949 9961
refl 9859
law 9963
subst 9863 9858 9833 9962 9964
+ 9855 1
+ 1307 9950
= 9966 9967
+ 9893 1
+ 9824 8
= 9969 9970
all 9971
spec 23 64 1695
spec 9972 9843 9973
spec 9968 5 9974
subst 9857 9859 9834 9965 9975
= 9838 42
= 9837 1
+ 9825 17
+ 64 9979
* 9980 4589
+ 9847 112
+ 1307 9982
* 9983 4645
= 9984 1
+ 64 9823
+ 9986 9842
+ 1307 9846
+ 9988 1
+ 1307 9869
= 9989 9990
spec 9972 9823 9973
spec 9991 9842 9992
* 64 4589
* 9979 4589
+ 9994 9995
* 1307 4645
* 9982 4645
+ 9997 9998
= 9999 1
+ 9986 9995
+ 9988 9998
= 10002 9989
= 9998 1
+ 9825 9828
+ 10005 9829
+ 9847 9850
+ 10007 1
+ 9847 9883
= 10008 10009
spec 9942 9828 9943
spec 10010 9829 10011
* 9825 4589
* 17 4589
+ 10013 10014
* 9847 4645
* 112 4645
+ 10016 10017
= 10018 1
+ 10005 10014
+ 10007 10017
= 10021 10008
= 10017 1
+ 9208 9824
* 112 51
+ 10025 3043
= 10026 9899
spec 53 17 1695
refl 10024
law 10029
subst 10027 9208 17 10028 10030
* 112 311
+ 10025 882
= 10032 10033
* 127 8
+ 3798 3723
= 10035 10036
all 10037
spec 74 17 1695
spec 10038 51 10039
spec 10034 112 10040
subst 10023 10024 9829 10031 10041
refl 10020
law 10043
subst 10022 10014 9829 10042 10044
+ 1 10017
= 10018 10046
= 10016 1
* 9825 51
* 9825 112
+ 10049 10050
* 9847 51
* 9847 127
+ 10052 10053
= 10054 1
+ 9825 10050
+ 9847 10053
= 10057 9876
= 10053 1
* 9824 112
* 1 10060
* 3043 127
* 5 10062
= 10063 59
* 3043 1
* 112 3723
= 10065 10066
all 4531
spec 86 17 1695
spec 10068 112 10069
spec 10067 112 10070
refl 10061
law 10072
subst 10064 10060 9827 10071 10073
* 9847 1
* 5 10065
= 10075 10076
spec 85 9824 4517
spec 10077 112 10078
subst 10059 10061 9828 10074 10079
refl 10056
law 10081
subst 10058 10050 9828 10080 10082
+ 1 10053
= 10054 10084
spec 53 9825 1695
refl 10051
law 10087
subst 10085 10049 9825 10086 10088
subst 10055 10056 10005 10083 10089
* 9847 311
+ 10052 10075
= 10091 10092
* 9937 8
* 9937 5
* 9937 1
+ 10095 10096
= 10094 10097
all 10098
spec 74 9825 1695
spec 10099 51 10100
spec 10093 112 10101
subst 10048 10051 10005 10090 10102
refl 10015
law 10104
subst 10047 10013 10005 10103 10105
subst 10019 10020 10006 10045 10106
* 9982 1
+ 10075 882
= 10108 10109
* 9938 1
+ 10096 59
= 10111 10112
all 10113
spec 80 9825 1695
spec 10114 17 10115
spec 10110 4589 10116
subst 10004 10015 10006 10107 10117
subst 10004 10006 9842 10012 10118
refl 10001
law 10120
subst 10003 9995 9842 10119 10121
+ 1 9998
= 9999 10123
= 9997 1
* 64 51
* 64 112
+ 10126 10127
* 1307 51
* 1307 127
+ 10129 10130
= 10131 1
+ 64 10127
+ 1307 10130
= 10134 9862
* 1307 1
* 5 70
= 10136 10137
spec 85 5 4517
spec 10138 112 10139
refl 10133
law 10141
subst 10135 10127 9823 10140 10142
+ 1 10130
= 10131 10144
spec 53 64 1695
refl 10128
law 10147
subst 10145 10126 64 10146 10148
subst 10132 10133 9986 10143 10149
* 1307 311
+ 10129 10136
= 10151 10152
* 9824 8
* 9824 5
* 9824 1
+ 10155 10156
= 10154 10157
all 10158
spec 74 64 1695
spec 10159 51 10160
spec 10153 112 10161
subst 10125 10128 9986 10150 10162
refl 9996
law 10164
subst 10124 9994 9986 10163 10165
subst 10000 10001 9987 10122 10166
* 9983 1
+ 10136 10108
= 10168 10169
* 9893 1
+ 10156 59
= 10171 10172
all 10173
spec 80 64 1695
spec 10174 9979 10175
spec 10170 4589 10176
subst 9985 9996 9987 10167 10177
subst 9985 9987 9844 9993 10178
* 9980 336
* 9983 427
= 10181 10168
= 427 1
spec 9599 51 9600
= 1 4657
= 4657 1
= 9384 193
add0 112
law 10188
refl 4624
law 10190
subst 10187 4331 112 10189 10191
addS 112 0
law 10193
subst 10186 4624 336 10192 10194
refl 4620
law 10196
subst 10185 4620 336 10195 10197
subst 10183 4620 4589 10184 10198
refl 10180
law 10200
subst 10182 336 4589 10199 10201
* 1 427
= 9837 10203
= 9836 1
+ 64 9825
+ 10206 17
+ 1307 9847
+ 10208 1
+ 1307 9876
= 10209 10210
spec 9972 9825 9973
spec 10211 17 10212
= 9836 4616
= 9835 1
* 1 9886
* 5 25
+ 1307 59
= 10217 10218
spec 73 5 9258
spec 10219 9824 10220
= 9835 59
= 9819 1
= 9819 42
spec 4522 17 4523
refl 1020
law 10226
subst 10224 934 9824 10225 10227
subst 10223 9893 9886 9902 10228
refl 1023
law 10230
subst 10222 1020 9886 10229 10231
subst 10215 10216 10206 10221 10232
refl 1024
law 10234
subst 10214 1023 10206 10233 10235
subst 10205 10207 9980 10213 10236
refl 1025
law 10238
subst 10204 1024 9980 10237 10239
subst 9978 10180 9981 10202 10240
subst 9978 9981 9844 10179 10241
refl 1026
law 10243
subst 9977 1025 9844 10242 10244
subst 9840 9845 9834 9976 10245
subst 9839 1026 9834 10246 10244
+ 9828 9886
+ 9825 10248
+ 9823 10249
+ 64 10250
+ 17 10251
+ 17 3043
+ 9850 10253
+ 9847 10254
+ 9846 10255
+ 1307 10256
+ 112 10257
= 10258 1
+ 17 10250
+ 64 10260
+ 112 10256
+ 1307 10262
= 10263 9862
= 10262 1
+ 17 10249
+ 9823 10266
+ 112 10255
+ 9846 10268
= 10269 9869
= 10268 1
+ 17 10248
+ 9825 10272
+ 112 10254
+ 9847 10274
= 10275 9876
= 10274 1
+ 9828 9887
+ 112 10253
+ 9850 10279
= 10280 9883
refl 10278
law 10282
subst 10281 9887 9830 9892 10283
+ 112 9883
+ 9850 113
= 10285 10286
spec 4653 9828 4654
spec 10287 9886 10288
subst 10277 10278 9831 10284 10289
refl 10273
law 10291
subst 10276 10272 9831 10290 10292
+ 112 9876
+ 9847 113
= 10294 10295
spec 4653 9825 4654
spec 10296 10248 10297
subst 10271 10273 9832 10293 10298
refl 10267
law 10300
subst 10270 10266 9832 10299 10301
+ 112 9869
+ 9846 113
= 10303 10304
spec 4653 9823 4654
spec 10305 10249 10306
subst 10265 10267 9833 10302 10307
refl 10261
law 10309
subst 10264 10260 9833 10308 10310
+ 112 9862
+ 1307 113
= 10312 10313
spec 4653 64 4654
spec 10314 10250 10315
subst 10259 10261 9834 10311 10316
= 9821 113
= 9820 1
+ 1 798
+ 51 10320
* 10321 9886
+ 5 459
+ 51 10323
* 10324 10253
= 10325 1
+ 9823 10005
+ 64 10327
+ 9886 10328
+ 9846 10007
+ 1307 10330
+ 10253 10331
= 10332 1
+ 9828 9824
+ 9825 10334
+ 9823 10335
+ 64 10336
+ 5 10337
+ 9850 3043
+ 9847 10339
+ 9846 10340
+ 1307 10341
+ 17 10342
= 10343 1
+ 5 10336
+ 64 10345
+ 17 10341
+ 1307 10347
= 10348 9862
= 10347 1
+ 5 10335
+ 9823 10351
+ 17 10340
+ 9846 10353
= 10354 9869
= 10353 1
+ 5 10334
+ 9825 10357
+ 17 10339
+ 9847 10359
= 10360 9876
+ 17 9883
+ 9850 25
= 10362 10363
spec 9453 9828 9454
spec 10364 9824 10365
refl 10358
law 10367
subst 10361 10357 10248 10366 10368
+ 17 9876
+ 9847 25
= 10370 10371
spec 9453 9825 9454
spec 10372 10334 10373
subst 10356 10358 10249 10369 10374
refl 10352
law 10376
subst 10355 10351 10249 10375 10377
+ 17 9869
+ 9846 25
= 10379 10380
spec 9453 9823 9454
spec 10381 10335 10382
subst 10350 10352 10250 10378 10383
refl 10346
law 10385
subst 10349 10345 10250 10384 10386
+ 17 9862
+ 1307 25
= 10388 10389
spec 9453 64 9454
spec 10390 10336 10391
subst 10344 10346 10251 10387 10392
+ 9824 10328
+ 5 10394
+ 3043 10331
+ 17 10396
= 10397 25
= 10396 1
+ 9824 10327
+ 64 10400
+ 3043 10330
+ 1307 10402
= 10403 9862
= 10402 1
+ 9824 10005
+ 9823 10406
+ 3043 10007
+ 9846 10408
= 10409 9869
= 10408 1
+ 9824 9828
+ 9825 10412
+ 3043 9850
+ 9847 10414
= 10415 9876
spec 9900 9828 9901
refl 10413
law 10418
subst 10416 10412 10334 10417 10419
+ 3043 9876
+ 9847 9898
= 10421 10422
+ 9038 8
+ 9038 1
+ 5 10425
= 10424 10426
all 10427
spec 34 9824 1695
spec 10428 9825 10429
spec 10423 9828 10430
subst 10411 10413 10335 10420 10431
refl 10407
law 10433
subst 10410 10406 10335 10432 10434
+ 3043 9869
+ 9846 9898
= 10436 10437
spec 10428 9823 10429
spec 10438 10005 10439
subst 10405 10407 10336 10435 10440
refl 10401
law 10442
subst 10404 10400 10336 10441 10443
+ 3043 9862
+ 1307 9898
= 10445 10446
spec 10428 64 10429
spec 10447 10327 10448
subst 10399 10401 10337 10444 10449
refl 10395
law 10451
subst 10398 10394 10337 10450 10452
+ 10253 1
+ 17 9898
= 10454 10455
spec 9111 9824 9112
spec 10456 10328 10457
subst 10333 10395 10338 10453 10458
subst 10333 10338 10251 10393 10459
* 51 9886
* 10320 9886
+ 10461 10462
* 51 10253
* 10323 10253
+ 10464 10465
= 10466 1
+ 9886 10462
+ 10253 10465
= 10469 10454
= 10465 1
+ 9823 9828
+ 10206 10472
+ 9846 9850
+ 10208 10474
= 10475 1
+ 9825 10472
+ 64 10477
+ 9847 10474
+ 1307 10479
= 10480 9862
+ 9847 9869
+ 9846 9876
= 10482 10483
+ 9937 1
+ 5 10485
= 9940 10486
all 10487
spec 34 9825 1695
spec 10488 9823 10489
spec 10484 9828 10490
refl 10478
law 10492
subst 10481 10477 10327 10491 10493
spec 10211 10472 10212
subst 10476 10478 10328 10494 10495
* 798 9886
+ 10216 10497
* 5 10253
* 459 10253
+ 10499 10500
= 10501 1
+ 10206 10497
+ 10208 10500
= 10504 10209
= 10500 1
* 798 5
* 798 9824
+ 10507 10508
* 459 17
* 459 3043
+ 10510 10511
= 10512 1
+ 9823 10508
+ 9846 10511
= 10515 9869
= 10511 1
* 112 9824
* 1 10518
* 127 3043
* 5 10520
= 10521 59
= 10520 1
* 934 112
* 4219 127
= 10525 4521
refl 10524
law 10527
subst 10526 934 9824 10225 10528
= 1 10525
* 4219 1
* 127 882
= 10531 10532
spec 4536 17 4537
spec 10533 112 10534
subst 10530 10524 10518 10535 10528
subst 10523 10524 10060 10529 10536
subst 10523 10060 9827 10071 10537
refl 10519
law 10539
subst 10522 10518 9827 10538 10540
spec 4516 9824 4518
subst 10517 10519 9828 10541 10542
refl 10514
law 10544
subst 10516 10508 9828 10543 10545
+ 1 10511
= 10512 10547
= 10510 1
* 1 148
* 5 146
= 10551 59
spec 4522 5 4523
refl 10550
law 10554
subst 10552 148 362 10553 10555
spec 4516 5 4518
subst 10549 10550 9823 10556 10557
refl 10509
law 10559
subst 10548 10507 9823 10558 10560
subst 10513 10514 10472 10546 10561
* 459 25
+ 10510 4514
= 10563 10564
* 5844 8
* 5844 5
* 5844 1
+ 10567 10568
= 10566 10569
all 10570
spec 74 798 1695
spec 10571 5 10572
spec 10565 9824 10573
subst 10506 10509 10472 10562 10574
refl 10503
law 10576
subst 10505 10497 10472 10575 10577
+ 1 10500
= 10501 10579
refl 10498
law 10581
subst 10580 10216 10206 10221 10582
subst 10502 10503 10473 10578 10583
* 10323 1
+ 59 4514
= 10585 10586
spec 79 798 9284
spec 10587 9886 10588
subst 10471 10498 10473 10584 10589
subst 10471 10473 10328 10496 10590
refl 10468
law 10592
subst 10470 10462 10328 10591 10593
+ 1 10465
= 10466 10595
= 10464 1
* 51 9824
+ 229 10598
* 51 3043
+ 6433 10600
= 10601 1
+ 5 10598
+ 17 10600
= 10604 25
spec 56 9824 1695
refl 10603
law 10607
subst 10605 10598 9824 10606 10608
+ 1 10600
= 10601 10610
spec 56 5 1695
refl 10599
law 10613
subst 10611 229 5 10612 10614
subst 10602 10603 9886 10609 10615
* 51 25
+ 6433 55
= 10617 10618
* 51 8
+ 229 55
= 10620 10621
all 10622
spec 74 51 1695
spec 10623 5 10624
spec 10619 9824 10625
subst 10597 10599 9886 10616 10626
refl 10463
law 10628
subst 10596 10461 9886 10627 10629
subst 10467 10468 10329 10594 10630
* 10324 1
+ 55 10585
= 10632 10633
spec 9373 10320 9374
spec 10634 9886 10635
subst 10326 10463 10329 10631 10636
subst 10326 10329 10251 10460 10637
* 10321 1020
* 10324 9819
= 10640 10632
refl 10639
law 10642
subst 10641 1020 9886 10229 10643
* 1 9819
= 9820 10645
= 429 1
+ 10320 51
+ 10323 51
= 10649 1
+ 51 798
+ 1 10651
+ 5 311
+ 51 8
= 10653 10654
spec 34 1 1695
spec 33 51 10656
spec 10655 798 10657
+ 798 51
+ 1 10659
+ 459 51
+ 5 10661
= 10662 8
+ 1 459
= 5839 10664
spec 15 798 1695
spec 10665 51 10666
refl 10660
law 10668
subst 10663 10659 10651 10667 10669
+ 10323 1
+ 5 5839
= 10671 10672
spec 22 798 9153
spec 10673 51 10674
subst 10650 10660 10652 10670 10675
subst 10650 10652 10321 10658 10676
s 10320
= 1 10649
+ 10320 0
s 10680
+ 10323 0
s 10682
= 10683 193
add0 10320
law 10685
refl 10681
law 10687
subst 10684 10680 10320 10686 10688
addS 10320 0
law 10690
subst 10650 10681 10678 10689 10691
refl 10648
law 10693
subst 10679 10648 10678 10692 10694
= 429 193
= 428 1
* 4589 1
* 4645 5
= 10699 1
+ 55 882
+ 229 3798
= 10702 1
+ 1 882
+ 5 3798
= 10705 8
refl 10704
law 10707
subst 10706 882 798 4524 10708
+ 1 3798
= 10702 10710
refl 10701
law 10712
subst 10711 55 1 3042 10713
subst 10703 10704 10320 10709 10714
* 4645 1
+ 55 3723
= 10716 10717
spec 9373 112 9374
spec 10718 1 10719
subst 10700 10701 10320 10715 10720
= 428 64
refl 616
law 10723
subst 10722 336 4589 10199 10724
subst 10697 10698 10320 10721 10725
refl 1019
law 10727
subst 10696 616 10320 10726 10728
subst 10647 10678 10648 10695 10729
subst 10647 10648 10321 10677 10730
refl 1021
law 10732
subst 10646 1019 10321 10731 10733
subst 10319 10639 10322 10644 10734
subst 10319 10322 10251 10638 10735
refl 1022
law 10737
subst 10318 1021 10251 10736 10738
subst 9822 10252 9834 10317 10739
subst 9822 9834 1026 10247 10740
gen 10741
gen 10742
gen 10743
gen 10744
mp 1031 9818 10745
intro 10746
imp 1000 8554
all 10748
imp 10749 89
all 10750
imp 10751 89
imp 204 10752
all 10753
spec 10753 1 1695
spec 92 1 1695
mp 92 10755 10756
intro 10757
imp 628 8554
all 10759
imp 10760 89
all 10761
imp 10762 89
imp 219 10763
imp 10753 10764
all 10765
= 7 0
imp 10767 89
all 10768
imp 10769 89
imp 10770 1009
all 10771
imp 10772 89
all 10773
imp 10774 89
imp 97 10775
ind 10753
* 6 112
s 10778
* 10779 1
* 249 0
s 10781
= 10780 10782
imp 10783 89
all 10784
imp 10785 89
imp 10770 10786
all 10787
spec 10773 0 1695
spec 181 1 1695
imp 97 186
imp 247 10791
imp 108 1787
imp 1582 10793
all 10794
spec 125 193 1695
spec 10795 0 10796
spec 10792 1 10797
mp 10770 10798 1695
mp 97 10799 5375
mp 180 10790 10800
intro 10801
dne 10802
intro 10803
gen 10804
mp 10788 10789 10805
intro 10806
intro 10807
mp 10776 10777 10808
spec 8490 5 8491
mp 102 10810 8493
mp 219 10811 1695
mp 204 1695 10812
= 7 427
imp 10814 89
all 10815
imp 10816 89
* 7980 17
s 10818
= 8564 10819
imp 10820 89
all 10821
imp 10822 89
imp 10817 10823
all 10824
imp 10825 89
all 10826
imp 10827 89
* 961 5
= 10829 8778
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
= 113 112
imp 10836 89
all 10837
imp 10838 89
* 1071 5
= 10840 8790
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 2004 10847
imp 8720 10848
imp 7978 10849
imp 1487 10850
imp 2152 8024
imp 315 10852
all 10853
* 1148 5
s 8816
= 10855 10856
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 219 10863
imp 8101 10864
imp 10854 10865
imp 2190 10866
all 10867
= 59 407
imp 10869 89
all 10870
imp 10871 89
imp 562 10872
imp 315 10873
all 10874
* 1180 5
* 7243 1
s 10877
= 10876 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 219 10885
imp 956 10886
imp 10875 10887
imp 2294 10888
all 10889
all 10890
spec 977 112 1695
spec 10891 17 10892
spec 10868 17 10893
spec 10851 5 10894
mp 945 10895 1695
mp 952 10896 1695
spec 92 17 1695
mp 10839 10897 10898
mp 1201 10899 1695
= 7 531
imp 10901 89
all 10902
imp 10903 89
* 8921 17
s 10905
= 8953 10906
imp 10907 89
all 10908
imp 10909 89
imp 10904 10910
all 10911
imp 10912 89
all 10913
imp 10914 89
= 7 748
imp 10916 89
all 10917
imp 10918 89
* 8240 1
* 8271 17
s 10921
= 10920 10922
imp 10923 89
all 10924
imp 10925 89
imp 10919 10926
all 10927
imp 10928 89
all 10929
imp 10930 89
* 127 10906
+ 10932 17
* 8921 10933
s 10934
= 8953 10935
imp 10936 89
all 10937
imp 10938 89
imp 10904 10939
all 10940
* 17 8778
+ 10942 1
spec 10929 10943 1695
* 1180 1
= 10945 5
imp 10946 89
all 10947
imp 10948 89
s 9030
* 8618 10950
* 112 10950
+ 10952 5
* 7980 10953
s 10954
= 1 10935
* 8921 1
s 10957
* 127 10958
+ 10959 1
* 8921 10960
s 10961
* 8923 10958
= 10962 10963
* 8271 1
s 10965
* 5 10966
+ 10967 1
* 8271 10968
s 10969
* 8271 5
s 10971
* 10972 10966
= 10970 10973
all 10974
spec 988 7980 1695
spec 10975 112 10976
spec 10964 5 10977
refl 10955
law 10979
subst 10956 10955 10951 10978 10980
= 1 127
imp 10982 89
* 8923 10906
= 8953 10984
imp 10985 89
all 10986
imp 10987 89
* 8271 263
s 10989
= 10945 10990
imp 10991 89
all 10992
imp 10993 89
* 10990 5
= 10945 10995
imp 10996 89
all 10997
imp 10998 89
imp 10994 10999
= 8873 17
imp 11001 89
all 11002
imp 11003 89
= 8873 69
imp 11005 89
all 11006
imp 11007 89
imp 11004 11008
all 11009
* 193 402
s 11011
spec 893 11012 1695
spec 11010 8618 11013
spec 11000 10950 11014
= 10920 10990
imp 11016 89
all 11017
imp 11018 89
imp 8950 11019
spec 11020 1 1695
spec 210 1 1695
spec 209 127 11022
spec 896 1 1695
spec 895 127 11024
mp 10904 11025 1695
mp 1556 11023 11026
mp 10983 11027 1695
mp 2687 11021 11028
mp 8957 11015 11029
mp 10988 1695 11030
intro 11031
* 8271 112
s 11033
* 10990 11034
= 10920 11035
imp 11036 89
all 11037
imp 11038 89
subst 1796 1 127 1695 1801
* 748 407
s 11041
* 11042 1
= 11043 5
imp 11044 89
all 11045
imp 11046 89
* 10950 8618
= 1 10984
* 8923 1
* 1 8923
= 11050 11051
spec 66 8618 1695
spec 11052 10950 11053
refl 10951
law 11055
subst 11049 10951 11048 11054 11056
* 7213 1
= 11058 10906
imp 11059 89
all 11060
imp 11061 89
= 11043 11034
imp 11063 89
all 11064
imp 11065 89
* 11034 5
= 11043 11067
imp 11068 89
all 11069
imp 11070 89
imp 11066 11071
* 2223 511
s 11073
* 11074 1
= 11075 17
imp 11076 89
all 11077
imp 11078 89
= 11075 69
imp 11080 89
all 11081
imp 11082 89
imp 11079 11083
all 11084
spec 893 7184 1695
spec 11085 10950 11086
spec 11072 8618 11087
* 7184 17
= 11089 10950
spec 11060 17 1695
mp 11090 11091 1695
intro 11092
mp 11062 11088 11093
subst 11047 11048 10951 11057 11094
subst 11039 127 1 11040 11095
mp 10988 1695 11096
intro 11097
mp 10983 11032 11098
intro 11099
dne 11100
subst 10949 10951 10955 10981 11101
intro 11102
gen 11103
mp 10941 10944 11104
intro 11105
mp 10931 1695 11106
intro 11107
gen 11108
mp 10832 1695 11109
intro 11110
dne 11111
mp 10915 1695 11112
intro 11113
gen 11114
mp 10835 10900 11115
intro 11116
dne 11117
mp 10828 1695 11118
intro 11119
gen 11120
mp 10751 10813 11121
intro 11122
dne 11123
intro 11124
intro 11125
gen 11126
mp 10766 10809 11127
mp 10754 10758 11128
intro 11129
intro 11130
gen 11131
gen 11132
mp 1018 10747 11133
intro 11134
s 148
* 17 11136
+ 11137 5
* 112 11138
s 11139
= 11140 1
* 17 17
* 5 11142
* 1 11143
+ 5265 1307
+ 11144 11145
+ 51 11146
s 934
* 11148 11136
= 1 11149
= 11149 1
+ 51 1307
+ 51 5265
* 11152 11153
+ 51 9824
+ 51 362
* 11155 11156
= 11157 1
+ 11144 1307
+ 11153 11159
* 5 9827
+ 11161 9824
+ 11156 11162
= 11163 1
+ 5265 11159
+ 51 11165
+ 362 11162
+ 51 11167
= 11168 311
+ 11161 1
+ 362 11170
+ 362 1
+ 11161 11172
= 11171 11173
+ 6268 8
+ 6268 1
+ 5 11176
= 11175 11177
all 11178
spec 34 5265 1695
spec 11179 11144 11180
spec 11174 1307 11181
refl 11166
law 11183
subst 11169 11165 11146 11182 11184
+ 11156 1
+ 51 11172
= 11186 11187
+ 9369 1
= 11189 10654
all 11190
spec 23 51 1695
spec 11191 5265 11192
spec 11188 11159 11193
subst 11164 11166 11147 11185 11194
* 51 11153
* 1307 11153
+ 11196 11197
* 51 11156
* 9824 11156
+ 11199 11200
= 11201 1
+ 11153 11197
+ 11156 11200
= 11204 11186
= 11200 1
+ 1307 11144
+ 9824 1
+ 1 9824
= 11208 11209
spec 15 1307 1695
spec 11210 11144 11211
* 1307 5265
+ 10129 11213
* 9824 51
* 9824 362
+ 11215 11216
= 11217 1
+ 1307 11213
+ 9824 11216
= 11220 11208
= 11216 1
* 1 11142
* 5 11223
* 5 9826
* 17 11225
= 11226 1
* 64 11142
spec 10138 11142 10139
* 59 11142
* 69 9826
* 1 9826
= 11231 11232
= 70 5265
spec 66 5 1695
spec 11234 1 11235
refl 11230
law 11237
subst 11233 59 64 11236 11238
= 1 11231
* 148 1
* 112 59
= 11241 11242
all 11243
spec 86 5 1695
spec 11244 1 11245
spec 84 11142 11246
subst 11240 11230 11224 11247 11238
subst 11227 11230 11228 11239 11248
subst 11227 11228 11144 11229 11249
* 17 5265
* 5 11251
* 112 362
* 17 11253
= 11254 70
= 11253 1
* 5265 17
* 362 1
* 5 882
= 11258 11259
spec 85 17 4517
spec 11260 17 11261
* 70 17
* 148 112
= 11264 798
= 882 798
spec 66 17 1695
spec 11266 1 11267
refl 11263
law 11269
subst 11265 70 5265 11268 11270
= 1 11264
spec 10068 1 10069
spec 11243 17 11273
subst 11272 11263 11251 11274 11270
subst 11256 11263 11257 11271 11275
subst 11256 11257 11223 11262 11276
refl 11252
law 11278
subst 11255 11251 11223 11277 11279
* 17 882
= 10156 11281
spec 11244 17 11245
spec 11282 5265 11283
subst 11222 11252 11224 11280 11284
subst 11222 11224 11144 11250 11285
refl 11219
law 11287
subst 11221 11213 11144 11286 11288
+ 1 11216
= 11217 11290
spec 53 1307 1695
refl 11214
law 11293
subst 11291 10129 1307 11292 11294
subst 11218 11219 11207 11289 11295
* 9824 311
+ 11215 10156
= 11297 11298
* 3043 8
* 3043 5
+ 11301 10065
= 11300 11302
all 11303
spec 74 1307 1695
spec 11304 51 11305
spec 11299 5265 11306
subst 11206 11214 11207 11296 11307
subst 11206 11207 11159 11212 11308
refl 11203
law 11310
subst 11205 11197 11159 11309 11311
+ 1 11200
= 11201 11313
= 11199 1
* 51 51
* 51 5265
+ 11316 11317
* 51 362
+ 11316 11319
= 11320 1
+ 51 11317
+ 51 11319
= 11323 311
spec 56 5265 1695
refl 11322
law 11326
subst 11324 11317 5265 11325 11327
+ 1 11319
= 11320 11329
spec 56 51 1695
refl 11318
law 11332
subst 11330 11316 51 11331 11333
subst 11321 11322 11153 11328 11334
* 51 311
+ 11316 55
= 11336 11337
spec 10623 51 10624
spec 11338 5265 11339
subst 11315 11318 11153 11335 11340
refl 11198
law 11342
subst 11314 11196 11153 11341 11343
subst 11202 11203 11160 11312 11344
* 11155 1
+ 55 10156
= 11346 11347
spec 9373 1307 9374
spec 11348 11153 11349
subst 11158 11198 11160 11345 11350
subst 11158 11160 11147 11195 11351
* 11152 979
* 11155 11136
= 11354 11346
= 11136 1
+ 5265 51
+ 1 362
= 11172 11358
spec 15 5265 1695
spec 11359 51 11360
s 5265
+ 362 51
= 1 11363
= 11363 1
+ 5265 0
s 11366
+ 362 0
s 11368
= 11369 193
add0 5265
law 11371
refl 11367
law 11373
subst 11370 11366 5265 11372 11374
addS 5265 0
law 11376
subst 11365 11367 11362 11375 11377
refl 11357
law 11379
subst 11364 11357 11362 11378 11380
= 11136 193
refl 979
law 11383
subst 11382 70 5265 11268 11384
subst 11356 11362 11357 11381 11385
subst 11356 11357 11153 11361 11386
refl 11353
law 11388
subst 11355 979 11153 11387 11389
* 1 11136
= 11149 11391
= 11148 1
+ 1307 51
spec 11210 51 11211
s 1307
+ 9824 51
= 1 11397
= 11397 1
+ 1307 0
s 11400
+ 9824 0
s 11402
= 11403 193
add0 1307
law 11405
refl 11401
law 11407
subst 11404 11400 1307 11406 11408
addS 1307 0
law 11410
subst 11399 11401 11396 11409 11411
refl 11394
law 11413
subst 11398 11394 11396 11412 11414
= 11148 193
spec 11266 5 11267
refl 984
law 11418
subst 11416 69 1307 11417 11419
subst 11393 11396 11394 11415 11420
subst 11393 11394 11152 11395 11421
refl 985
law 11423
subst 11392 984 11152 11422 11424
subst 11151 11353 11154 11390 11425
subst 11151 11154 11147 11352 11426
subst 11150 985 11147 11427 11424
+ 11146 51
+ 362 9824
+ 11161 11430
+ 11431 51
= 11432 1
+ 51 11145
+ 11144 11434
+ 11161 311
+ 51 11170
= 11436 11437
* 17 9849
+ 11439 8
+ 11439 1
+ 5 11441
= 11440 11442
all 11443
spec 34 11144 1695
spec 11444 51 11445
spec 11438 11145 11446
+ 11145 51
+ 11144 11448
+ 11430 51
+ 11161 11450
= 11451 11170
= 11450 1
+ 5265 11152
+ 362 311
= 11455 11187
spec 11179 51 11180
spec 11456 1307 11457
+ 5265 11394
+ 362 11397
= 11460 11172
refl 11459
law 11462
subst 11461 11394 11152 11395 11463
+ 11430 1
+ 362 11208
= 11465 11466
+ 6268 5
+ 11468 1
= 11469 11175
all 11470
spec 23 5265 1695
spec 11471 1307 11472
spec 11467 51 11473
subst 11453 11459 11454 11464 11474
subst 11453 11454 11434 11458 11475
refl 11449
law 11477
subst 11452 11448 11434 11476 11478
+ 11431 1
+ 11161 11465
= 11480 11481
+ 11439 5
+ 11483 1
= 11484 11440
all 11485
spec 23 11144 1695
spec 11486 11145 11487
spec 11482 51 11488
subst 11433 11449 11435 11479 11489
subst 11433 11435 11147 11447 11490
s 11146
= 1 11432
+ 11146 0
s 11494
+ 11431 0
s 11496
= 11497 193
add0 11146
law 11499
refl 11495
law 11501
subst 11498 11494 11146 11500 11502
addS 11146 0
law 11504
subst 11433 11495 11492 11503 11505
refl 11429
law 11507
subst 11493 11429 11492 11506 11508
= 11140 193
= 11139 1
* 1 1307
+ 11512 5
+ 1 11513
* 17 11514
* 5 9824
+ 11516 17
+ 5 11517
* 112 11518
= 11519 1
* 17 11513
+ 70 11521
* 112 11517
+ 148 11523
= 11524 1
+ 5265 11521
+ 362 11523
= 11527 11172
= 11523 1
* 17 11512
+ 11530 69
* 112 11516
+ 11532 934
= 11533 1
+ 11144 69
+ 11161 934
= 11536 11170
refl 11535
law 11538
subst 11537 69 1307 11417 11539
+ 1 934
= 11533 11541
= 11532 1
* 17 1307
* 1 11544
* 5 10518
= 11546 59
= 10518 1
* 1307 17
spec 11282 17 11283
* 69 17
= 10524 798
refl 11551
law 11553
subst 11552 69 1307 11417 11554
= 1 10524
* 934 1
* 112 70
= 11557 11558
spec 10068 5 10069
spec 11559 17 11560
subst 11556 11551 11544 11561 11554
subst 11548 11551 11549 11555 11562
subst 11548 11549 11143 11550 11563
refl 11545
law 11565
subst 11547 11544 11143 11564 11566
* 5265 1307
spec 11260 1307 11261
* 70 1307
* 148 9824
= 11571 9825
refl 11570
law 11573
subst 11572 70 5265 11268 11574
= 1 11571
spec 11243 1307 11273
subst 11576 11570 11530 11577 11574
subst 11543 11570 11568 11575 11578
subst 11543 11568 11545 11569 11579
subst 11543 11545 11144 11567 11580
refl 11531
law 11582
subst 11542 11530 11144 11581 11583
subst 11534 11535 11159 11540 11584
+ 11516 1
* 112 11586
+ 11532 882
= 11587 11588
spec 10038 11512 10039
spec 11589 5 11590
subst 11529 11531 11159 11585 11591
refl 11526
law 11593
subst 11528 11521 11159 11592 11594
+ 1 11523
= 11524 11596
refl 11522
law 11598
subst 11597 70 5265 11268 11599
subst 11525 11526 11165 11595 11600
spec 10038 1 10039
spec 9221 11513 11602
subst 11520 11522 11165 11601 11603
subst 11520 11165 11146 11182 11604
= 11139 882
= 11138 1
+ 11513 1
+ 11517 5
= 11609 1
+ 11512 13
+ 11516 8
+ 5 11586
= 11612 11613
* 17 3043
+ 11615 8
+ 11615 1
+ 5 11617
= 11616 11618
all 11619
spec 34 11512 1695
spec 11620 1 11621
spec 11614 5 11622
+ 11512 8
+ 11516 18
= 11625 11586
refl 11624
law 11627
subst 11626 8 13 9411 11628
+ 11517 1
+ 11516 25
= 11630 11631
+ 11615 5
+ 11633 1
= 11634 11616
all 11635
spec 23 11512 1695
spec 11636 5 11637
spec 11632 1 11638
subst 11610 11624 11611 11629 11639
subst 11610 11611 11514 11623 11640
= 11138 13
= 11137 1
* 5 11153
* 17 11156
= 11645 1
+ 5 11512
spec 8527 11512 8528
* 5 5265
+ 9205 11649
* 17 362
+ 9208 11651
= 11652 1
+ 5 11649
+ 17 11651
= 11655 25
= 11651 1
* 64 17
spec 10138 17 10139
* 59 17
* 69 112
= 11661 798
refl 11660
law 11663
subst 11662 59 64 11236 11664
= 1 11661
spec 84 17 11246
subst 11666 11660 11649 11667 11664
subst 11657 11660 11658 11665 11668
subst 11657 11658 11512 11659 11669
refl 11654
law 11671
subst 11656 11649 11512 11670 11672
+ 1 11651
= 11652 11674
refl 11650
law 11676
subst 11675 9205 5 4298 11677
subst 11653 11654 11647 11673 11678
spec 9237 5265 9238
subst 11646 11650 11647 11679 11680
subst 11646 11647 11513 11648 11681
= 11137 70
refl 980
law 11684
subst 11683 979 11153 11387 11685
subst 11643 11644 11513 11682 11686
refl 981
law 11688
subst 11642 980 11513 11687 11689
subst 11607 11608 11514 11641 11690
refl 982
law 11692
subst 11606 981 11514 11691 11693
subst 11511 11515 11146 11605 11694
refl 983
law 11696
subst 11510 982 11146 11695 11697
subst 11141 11492 11429 11509 11698
subst 11141 11429 11147 11491 11699
subst 11141 11147 985 11428 11700
gen 11701
gen 11702
gen 11703
mp 989 11135 11704
intro 11705
* 6534 5
* 7184 1
s 11708
= 11707 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
= 58 263
imp 11717 89
all 11718
spec 7977 193 1695
spec 490 1 1695
mp 490 11720 11721
= 113 127
imp 11723 89
all 11724
imp 11725 89
imp 1117 186
imp 7833 11727
spec 10795 17 10796
spec 11728 112 11729
+ 193 5
= 11731 17
spec 998 5 1695
+ 6 17
= 11734 1
+ 51 13
+ 168 5
= 1 11737
= 11737 1
+ 4587 5
= 11740 1
+ 51 18
= 11742 311
refl 10654
law 11744
subst 11743 8 13 9411 11745
+ 4587 1
+ 51 25
= 11747 11748
spec 11191 5 11192
spec 11749 1 11750
subst 11741 10654 11736 11746 11751
= 11737 13
= 168 1
+ 5 51
spec 8527 51 8528
= 1 4615
= 4615 1
+ 5 0
s 11759
= 4623 193
add0 5
law 11762
refl 11760
law 11764
subst 11761 11759 5 11763 11765
addS 5 0
law 11767
subst 11758 11760 6 11766 11768
refl 11755
law 11770
subst 11757 11755 6 11769 11771
subst 11754 11755 9369 11756 11772
refl 7
law 11774
subst 11753 6 9369 11773 11775
subst 11739 11189 11736 11752 11776
subst 11738 7 11736 11777 11775
+ 311 5
spec 11191 1 11192
spec 11190 5 11780
= 11734 42
= 6 1
+ 1 51
spec 15 1 1695
spec 14 51 11785
= 1 11755
= 11755 1
+ 1 0
s 11789
= 11760 193
add0 1
law 11792
refl 11790
law 11794
subst 11791 11789 1 11793 11795
addS 1 0
law 11797
subst 11788 11790 193 11796 11798
refl 11784
law 11800
subst 11787 11784 193 11799 11801
subst 11783 11784 311 11786 11802
refl 11731
law 11804
subst 11782 193 311 11803 11805
subst 11735 11779 11736 11781 11806
subst 11735 11736 7 11778 11807
subst 11735 7 17 1695 11808
mp 11732 11733 11809
intro 11810
mp 1000 11730 11811
mp 11726 11812 1695
mp 2004 11722 11813
* 8122 5
s 11058
= 11815 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
* 6534 1
* 6533 6533
* 6533 11825
s 11826
= 11824 11827
imp 11828 89
all 11829
= 311 6533
imp 11831 89
all 11832
imp 11833 89
spec 932 957 1695
= 311 428
imp 11836 89
all 11837
imp 11838 89
imp 315 11839
imp 8724 11840
spec 816 168 1695
spec 11841 263 11842
mp 5704 11843 8755
mp 2190 11844 1695
mp 11834 11835 11845
* 531 407
s 11847
* 11848 5
s 11043
= 11849 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
* 427 17
* 427 8121
* 11858 11859
+ 11860 5
* 8122 11861
= 11862 11816
imp 11863 89
all 11864
imp 11865 89
* 336 6533
* 3865 11867
+ 11868 1
spec 11855 11869 1695
* 6534 11869
* 7184 11868
s 11872
= 11871 11873
spec 11864 11868 1695
= 11862 1
* 6534 11868
+ 11877 11824
* 8122 11860
+ 11879 11815
= 11880 1
+ 11877 11827
* 8121 8121
* 8121 11883
s 11884
+ 11879 11885
= 11886 1
* 1070 11868
s 11888
+ 11877 11889
* 7097 11860
s 11891
+ 11879 11892
= 11893 1
+ 6534 1070
* 11895 11868
s 11896
+ 8122 7097
* 11898 11860
s 11899
* 1 11860
s 11901
= 11900 11902
= 1 7213
= 7213 1
+ 336 168
* 11906 402
s 11907
+ 427 336
* 11909 316
s 11910
= 11911 1
+ 6533 1070
s 11913
= 1 11898
+ 8122 1
+ 8121 1
s 11917
= 11916 11918
spec 11 6533 1695
spec 11919 1070 11920
refl 11895
law 11922
subst 11915 11895 11914 11921 11923
= 11911 193
* 11909 1
+ 600 616
= 11926 11927
+ 531 5
* 11929 1
* 531 1
+ 11931 59
= 11930 11932
all 11933
spec 80 336 1695
spec 11934 168 11935
spec 11928 402 11936
refl 11908
law 11938
subst 11925 11907 11913 11937 11939
subst 11912 11914 11895 11924 11940
s 4407
= 7213 11942
+ 336 17
s 11944
= 1 11909
addS 336 17
law 11947
refl 11906
law 11949
subst 11946 11906 11945 11948 11950
= 531 193
+ 427 112
= 1 11953
refl 11944
law 11955
subst 11954 11944 127 1695 11956
refl 427
law 11958
subst 11952 127 11944 11957 11959
subst 9380 11945 11906 11951 11960
refl 7184
law 11962
subst 11943 427 11906 11961 11963
subst 11905 11908 11895 11941 11964
subst 11904 7184 11895 11965 11963
refl 11897
law 11967
subst 11903 11895 7184 11966 11968
+ 11877 11888
s 11970
+ 11879 11891
s 11972
= 11973 193
= 1 11899
* 11898 1
* 8122 1
* 7097 1
+ 11977 11978
= 11976 11979
+ 11848 5
* 11981 1
* 11848 1
+ 11983 59
= 11982 11984
all 11985
spec 80 6534 1695
spec 11986 1070 11987
spec 11980 11868 11988
refl 11896
law 11990
subst 11975 11896 11970 11989 11991
refl 11971
law 11993
subst 11974 11970 11896 11992 11994
addS 11877 11888
law 11996
subst 11894 11971 11897 11995 11997
subst 11894 11897 11873 11969 11998
+ 11879 193
= 11886 12000
= 1 11891
= 11891 1
* 168 3865
* 402 11867
* 12004 12005
* 316 11859
* 1 12007
= 12008 11884
* 336 11858
= 1 12010
= 12010 1
* 168 5
* 336 12013
* 336 17
* 427 12015
= 12016 600
refl 12014
law 12018
subst 12017 12013 402 1695 12019
+ 11516 362
+ 1307 12021
+ 5 12022
= 1 12016
= 12016 1
+ 5 1307
* 4589 12026
* 4645 9829
= 12028 1
+ 12026 12021
+ 9829 1
+ 17 11208
= 12031 12032
spec 9111 1307 9112
spec 12033 12021 12034
* 51 12026
* 112 12026
+ 12036 12037
* 51 9829
* 127 9829
+ 12039 12040
= 12041 1
+ 12026 12037
+ 9829 12040
= 12044 12031
= 12040 1
+ 362 11516
+ 1 6268
= 11176 12048
spec 15 362 1695
spec 12049 11516 12050
* 112 1307
+ 148 12052
* 127 9824
+ 146 12054
= 12055 1
+ 362 12052
+ 6268 12054
= 12058 11176
= 12054 1
* 5 934
* 17 4219
= 12062 70
refl 12061
law 12064
subst 12063 934 9824 10225 12065
* 362 17
* 6268 1
* 17 3723
= 12068 12069
spec 11244 112 11245
spec 12070 17 12071
* 148 17
* 146 112
= 12074 798
refl 12073
law 12076
subst 12075 148 362 10553 12077
= 1 12074
* 146 1
* 127 70
= 12080 12081
spec 4536 5 4537
spec 12082 17 12083
subst 12079 12073 12052 12084 12077
subst 12060 12073 12067 12078 12085
subst 12060 12067 12061 12072 12086
subst 12060 12061 11516 12066 12087
refl 12057
law 12089
subst 12059 12052 11516 12088 12090
+ 1 12054
= 12055 12092
refl 12053
law 12094
subst 12093 148 362 10553 12095
subst 12056 12057 12047 12091 12096
* 127 25
+ 146 3723
= 12098 12099
* 263 8
+ 4532 3728
= 12101 12102
all 12103
spec 74 112 1695
spec 12104 5 12105
spec 12100 1307 12106
subst 12046 12053 12047 12097 12107
subst 12046 12047 12021 12051 12108
refl 12043
law 12110
subst 12045 12037 12021 12109 12111
+ 1 12040
= 12041 12113
= 12039 1
* 51 1307
+ 229 12116
+ 6433 10598
= 12118 1
+ 5 12116
+ 17 10598
= 12121 25
spec 56 1307 1695
refl 12120
law 12124
subst 12122 12116 1307 12123 12125
+ 1 10598
= 12118 12127
refl 12117
law 12129
subst 12128 229 5 10612 12130
subst 12119 12120 12026 12126 12131
spec 10619 1307 10625
subst 12115 12117 12026 12132 12133
refl 12038
law 12135
subst 12114 12036 12026 12134 12136
subst 12042 12043 12030 12112 12137
spec 10718 12026 10719
subst 12029 12038 12030 12138 12139
subst 12029 12030 12023 12035 12140
* 4589 12013
* 4645 12015
= 12143 10716
= 12015 1
* 4587 5
* 4589 17
= 12147 1
+ 229 69
+ 6433 934
= 12150 1
+ 5 69
+ 17 934
= 12153 25
refl 12152
law 12155
subst 12154 69 1307 11417 12156
= 12150 11541
refl 12149
law 12159
subst 12158 229 5 10612 12160
subst 12151 12152 12026 12157 12161
= 10698 10701
spec 9373 17 9374
spec 12163 5 12164
subst 12148 12149 12026 12162 12165
= 12015 5265
refl 12013
law 12168
subst 12167 168 4587 4635 12169
subst 12145 12146 12026 12166 12170
refl 12142
law 12172
subst 12144 12013 12026 12171 12173
* 1 12015
= 12016 12175
subst 12176 336 4589 10199 12019
subst 12025 12142 12027 12174 12177
subst 12025 12027 12023 12141 12178
subst 12024 12014 12023 12179 12019
+ 5 362
* 4587 12181
+ 17 6268
* 4589 12183
= 12184 1
+ 1307 11516
+ 12181 12186
+ 9824 11615
+ 12183 12188
= 12189 1
+ 362 12186
+ 5 12191
+ 6268 12188
+ 17 12193
= 12194 25
= 12193 1
+ 1307 12047
+ 6268 11615
+ 9824 12198
= 12199 11208
refl 12197
law 12201
subst 12200 12047 12021 12051 12202
+ 6268 11208
+ 9824 11176
= 12204 12205
+ 1219 8
+ 1219 1
+ 5 12208
= 12207 12209
all 12210
spec 34 362 1695
spec 12211 1307 12212
spec 12206 11516 12213
subst 12196 12197 12022 12203 12214
refl 12192
law 12216
subst 12195 12191 12022 12215 12217
+ 12183 1
+ 17 11176
= 12219 12220
spec 9111 362 9112
spec 12221 12186 12222
subst 12190 12192 12023 12218 12223
* 51 12181
* 17 12181
+ 12225 12226
* 51 12183
* 112 12183
+ 12228 12229
= 12230 1
+ 12181 12226
+ 12183 12229
= 12233 12219
= 12229 1
+ 69 11651
* 112 6268
+ 934 12237
= 12238 1
+ 1307 11651
+ 9824 12237
= 12241 11208
= 12237 1
* 1307 112
spec 11282 112 11283
* 934 127
= 12246 4521
refl 11661
law 12248
subst 12247 69 1307 11417 12249
= 1 12246
spec 11559 112 11560
subst 12251 11661 11651 12252 12249
subst 12243 11661 12244 12250 12253
subst 12243 12244 11516 12245 12254
refl 12240
law 12256
subst 12242 11651 11516 12255 12257
+ 1 12237
= 12238 12259
refl 12236
law 12261
subst 12260 69 1307 11417 12262
subst 12239 12240 12186 12258 12263
* 112 25
+ 934 882
= 12265 12266
spec 10038 5 10039
spec 12267 362 12268
subst 12235 12236 12186 12264 12269
refl 12232
law 12271
subst 12234 12226 12186 12270 12272
+ 1 12229
= 12230 12274
= 12228 1
+ 229 11319
* 51 6268
+ 6433 12278
= 12279 1
+ 5 11319
+ 17 12278
= 12282 25
spec 56 362 1695
refl 12281
law 12285
subst 12283 11319 362 12284 12286
+ 1 12278
= 12279 12288
refl 12277
law 12290
subst 12289 229 5 10612 12291
subst 12280 12281 12181 12287 12292
spec 10619 362 10625
subst 12276 12277 12181 12293 12294
refl 12227
law 12296
subst 12275 12225 12181 12295 12297
subst 12231 12232 12187 12273 12298
spec 12163 12181 12164
subst 12185 12227 12187 12299 12300
subst 12185 12187 12023 12224 12301
* 4587 3865
* 4589 11858
= 12304 10698
= 11858 1
* 4589 5
* 4645 17
= 12308 1
+ 229 148
+ 6433 146
= 12311 1
+ 5 148
+ 17 146
= 12314 25
refl 12313
law 12316
subst 12315 148 362 10553 12317
+ 1 146
= 12311 12319
refl 12310
law 12321
subst 12320 229 5 10612 12322
subst 12312 12313 12181 12318 12323
spec 10718 5 10719
subst 12309 12310 12181 12324 12325
= 11858 5265
refl 3865
law 12328
subst 12327 336 4589 10199 12329
subst 12306 12307 12181 12326 12330
refl 12303
law 12332
subst 12305 3865 12181 12331 12333
* 1 11858
= 12010 12335
refl 12004
law 12337
subst 12336 168 4587 4635 12338
subst 12012 12303 12182 12334 12339
subst 12012 12182 12023 12302 12340
subst 12012 12023 12014 12180 12341
subst 12012 12014 6533 12020 12342
subst 12011 12004 6533 12343 12338
* 8121 1
= 12345 11884
= 1 12007
= 12007 1
* 402 336
* 12349 6533
* 316 427
* 12351 8121
* 1 8121
= 12352 12353
* 316 1
= 12355 4407
spec 66 402 1695
spec 12356 336 12357
refl 12350
law 12359
subst 12354 12349 6533 12358 12360
= 1 12352
* 12351 1
* 316 600
= 12363 12364
* 407 5
* 12366 1
* 407 59
= 12367 12368
all 12369
spec 86 402 1695
spec 12370 336 12371
spec 12365 6533 12372
subst 12362 12350 12005 12373 12360
subst 12348 12350 11825 12361 12374
refl 12005
law 12376
subst 12347 12005 11825 12375 12377
refl 11826
law 12379
subst 12346 11825 12005 12378 12380
subst 12009 6533 12004 12344 12381
* 11858 1
* 7097 12383
* 12010 12355
= 12384 12385
* 7143 59
* 407 1
* 428 12388
= 12387 12389
all 12390
* 531 17
* 12392 59
* 532 70
= 12393 12394
all 12395
all 12396
spec 940 168 1695
spec 12397 402 12398
spec 12391 3865 12399
spec 12386 11867 12400
subst 12003 12006 11826 12382 12401
refl 11888
law 12403
subst 12002 11888 11826 12402 12404
refl 11882
law 12406
subst 12001 11826 11888 12405 12407
subst 11887 11890 11873 11999 12408
+ 11879 1
= 11880 12410
refl 11878
law 12412
subst 12411 11824 11827 1695 12413
subst 11881 11882 11873 12409 12414
+ 11860 1
* 8122 12416
+ 11879 11977
= 12417 12418
* 11848 8
+ 11849 11983
= 12420 12421
all 12422
spec 74 6534 1695
spec 12423 11868 12424
spec 12419 1 12425
subst 11876 11878 11873 12415 12426
mp 11874 11875 12427
intro 12428
mp 11866 11870 12429
intro 12430
mp 11857 1695 12431
intro 12432
gen 12433
mp 11830 11846 12434
intro 12435
dne 12436
mp 11823 1695 12437
intro 12438
gen 12439
mp 11719 11814 12440
intro 12441
dne 12442
mp 11716 1695 12443
intro 12444
gen 12445
mp 218 1695 12446
intro 12447
dne 12448
intro 12449
intro 12450
intro 12451
intro 12452
gen 12453
gen 12454
gen 12455
gen 12456
mp 978 11706 12457
intro 12458
* 4219 69
= 12460 1
* 112 83
* 112 69
* 127 12463
= 12464 1
* 112 10137
* 146 148
= 1 12467
spec 12082 70 12083
refl 936
law 12470
subst 12468 936 12466 12469 12471
= 12464 3723
= 12463 1
* 17 148
= 1 12475
= 12475 1
= 12475 70
refl 10137
law 12479
subst 12478 70 5265 11268 12480
subst 12477 11649 11512 11670 12481
subst 12476 10137 11512 12482 12480
* 17 64
= 12052 1
* 1 69
= 12061 59
refl 12486
law 12488
subst 12487 69 1307 11417 12489
* 5265 5
spec 11260 5 11261
* 70 5
= 12073 5265
refl 12493
law 12495
subst 12494 70 5265 11268 12496
= 1 12073
spec 11243 5 11273
subst 12498 12493 12484 12499 12496
subst 12485 12493 12491 12497 12500
subst 12485 12491 12486 12492 12501
subst 12485 12486 11512 12490 12502
= 12463 882
refl 83
law 12505
subst 12504 59 64 11236 12506
subst 12474 12484 11512 12503 12507
subst 12474 11512 10137 12483 12508
refl 12462
law 12510
subst 12473 83 10137 12509 12511
subst 12465 12466 936 12472 12512
spec 10533 59 10534
subst 12461 12462 936 12513 12514
gen 12515
gen 12516
gen 12517
gen 12518
mp 941 12459 12519
intro 12520
spec 923 1 1695
mp 315 12522 1695
* 168 1
* 17 11142
s 12525
= 12524 12526
imp 12527 89
all 12528
imp 12529 89
s 59
* 6 12531
= 12532 927
spec 12528 12531 1695
s 64
* 193 12535
* 1 1
* 1 12537
s 12538
= 12536 12539
* 6 5
s 12541
* 5566 12542
= 12543 1
+ 12537 12538
+ 12537 12545
+ 12537 12546
+ 1 12547
+ 1 12548
+ 1 12549
+ 51 12550
+ 51 12551
* 193 193
* 193 12553
s 12554
* 6 6
* 6 12556
s 12557
= 1 12558
= 12558 1
+ 12551 51
+ 925 926
+ 925 12562
+ 925 12563
+ 5 12564
+ 5 12565
+ 5 12566
+ 51 12567
+ 12568 51
= 12569 1
+ 12550 51
+ 51 12571
+ 12567 51
+ 51 12573
= 12574 311
= 12573 1
+ 51 12549
+ 1 12577
spec 10655 12549 10657
+ 12549 51
+ 1 12580
+ 12566 51
+ 5 12582
= 12583 8
= 12582 1
+ 51 12548
+ 1 12586
spec 10655 12548 10657
+ 12548 51
+ 1 12589
+ 12565 51
+ 5 12591
= 12592 8
= 12591 1
+ 51 12547
+ 1 12595
spec 10655 12547 10657
+ 12547 51
+ 1 12598
+ 12564 51
+ 5 12600
= 12601 8
= 12600 1
+ 51 12546
+ 12537 12604
+ 925 311
+ 925 1
+ 51 12607
= 12606 12608
+ 11142 8
+ 11142 1
+ 5 12611
= 12610 12612
all 12613
spec 34 12537 1695
spec 12614 51 12615
spec 12609 12546 12616
+ 12546 51
+ 12537 12618
+ 12563 51
+ 925 12620
= 12621 12607
= 12620 1
+ 51 12545
+ 12537 12624
spec 12609 12545 12616
+ 12545 51
+ 12537 12627
+ 12562 51
+ 925 12629
= 12630 12607
= 12629 1
+ 51 12538
+ 12537 12633
spec 12609 12538 12616
+ 12538 51
+ 12537 12636
+ 926 51
+ 925 12638
= 12639 12607
+ 926 1
+ 1 926
= 12641 12642
spec 15 12538 1695
spec 12643 51 12644
refl 12637
law 12646
subst 12640 12636 12633 12645 12647
+ 12562 1
+ 925 12641
= 12649 12650
+ 11142 5
+ 12652 1
= 12653 12610
all 12654
spec 23 12537 1695
spec 12655 12538 12656
spec 12651 51 12657
subst 12632 12637 12634 12648 12658
subst 12632 12634 12624 12635 12659
refl 12628
law 12661
subst 12631 12627 12624 12660 12662
+ 12563 1
+ 925 12649
= 12664 12665
spec 12655 12545 12656
spec 12666 51 12667
subst 12623 12628 12625 12663 12668
subst 12623 12625 12604 12626 12669
refl 12619
law 12671
subst 12622 12618 12604 12670 12672
+ 12564 1
+ 925 12664
= 12674 12675
spec 12655 12546 12656
spec 12676 51 12677
subst 12603 12619 12605 12673 12678
subst 12603 12605 12595 12617 12679
refl 12599
law 12681
subst 12602 12598 12595 12680 12682
+ 12565 1
+ 5 12674
= 12684 12685
spec 22 12547 9153
spec 12686 51 12687
subst 12594 12599 12596 12683 12688
subst 12594 12596 12586 12597 12689
refl 12590
law 12691
subst 12593 12589 12586 12690 12692
+ 12566 1
+ 5 12684
= 12694 12695
spec 22 12548 9153
spec 12696 51 12697
subst 12585 12590 12587 12693 12698
subst 12585 12587 12577 12588 12699
refl 12581
law 12701
subst 12584 12580 12577 12700 12702
+ 12567 1
+ 5 12694
= 12704 12705
spec 22 12549 9153
spec 12706 51 12707
subst 12576 12581 12578 12703 12708
subst 12576 12578 12551 12579 12709
refl 12572
law 12711
subst 12575 12571 12551 12710 12712
+ 12568 1
+ 51 12704
= 12714 12715
spec 11191 12550 11192
spec 12716 51 12717
subst 12570 12572 12552 12713 12718
s 12551
= 1 12569
+ 12551 0
s 12722
+ 12568 0
s 12724
= 12725 193
add0 12551
law 12727
refl 12723
law 12729
subst 12726 12722 12551 12728 12730
addS 12551 0
law 12732
subst 12570 12723 12720 12731 12733
refl 12561
law 12735
subst 12721 12561 12720 12734 12736
= 12558 193
= 12557 1
+ 1 12537
+ 1 12740
+ 51 12741
* 311 12742
+ 5 925
+ 5 12744
+ 51 12745
* 9369 12746
= 12747 1
+ 1 12546
+ 12742 12749
+ 5 12563
+ 12746 12751
= 12752 1
+ 12741 12749
+ 51 12754
+ 12745 12751
+ 51 12756
= 12757 311
= 12756 1
+ 12740 12749
+ 1 12760
+ 12744 12751
+ 5 12762
= 12763 8
= 12762 1
+ 12537 12749
+ 1 12766
+ 925 12751
+ 5 12768
= 12769 8
+ 925 8
+ 5 12607
= 12771 12772
spec 12614 1 12615
spec 12773 12546 12774
refl 12767
law 12776
subst 12770 12766 12548 12775 12777
+ 12744 1
= 12779 12772
spec 22 12537 9153
spec 12780 12749 12781
subst 12765 12767 12549 12778 12782
refl 12761
law 12784
subst 12764 12760 12549 12783 12785
+ 12745 1
+ 5 12779
= 12787 12788
spec 22 12740 9153
spec 12789 12749 12790
subst 12759 12761 12550 12786 12791
refl 12755
law 12793
subst 12758 12754 12550 12792 12794
+ 12746 1
+ 51 12787
= 12796 12797
spec 11191 12741 11192
spec 12798 12749 12799
subst 12753 12755 12551 12795 12800
* 51 12742
* 1 12742
+ 12802 12803
* 51 12746
* 5 12746
+ 12805 12806
= 12807 1
+ 12742 12803
+ 12746 12806
= 12810 12796
= 12806 1
* 1 12741
+ 52 12813
* 5 12745
+ 9205 12815
= 12816 1
+ 1 12813
+ 5 12815
= 12819 8
= 12815 1
* 1 12740
+ 12537 12822
* 5 12744
+ 925 12824
= 12825 12607
* 5 8
+ 925 59
= 12827 12828
spec 73 1 9258
spec 12829 12537 12830
refl 12823
law 12832
subst 12826 12822 12545 12831 12833
spec 12829 12740 12830
subst 12821 12823 12546 12834 12835
refl 12818
law 12837
subst 12820 12813 12546 12836 12838
+ 1 12815
= 12816 12840
refl 12814
law 12842
subst 12841 52 1 9266 12843
subst 12817 12818 12749 12839 12844
spec 9273 12741 9274
subst 12812 12814 12749 12845 12846
refl 12809
law 12848
subst 12811 12803 12749 12847 12849
+ 1 12806
= 12807 12851
= 12805 1
* 51 12741
+ 11316 12854
* 51 12745
+ 11316 12856
= 12857 1
+ 51 12854
+ 51 12856
= 12860 311
= 12856 1
* 51 12740
+ 55 12863
* 51 12744
+ 229 12865
= 12866 1
+ 1 12863
+ 5 12865
= 12869 8
= 12865 1
* 51 12537
+ 55 12872
* 51 925
+ 229 12874
= 12875 1
+ 1 12872
+ 5 12874
= 12878 8
spec 56 12537 1695
refl 12877
law 12881
subst 12879 12872 12537 12880 12882
+ 1 12874
= 12875 12884
refl 12873
law 12886
subst 12885 55 1 3042 12887
subst 12876 12877 12740 12883 12888
spec 10623 1 10624
spec 10622 12537 12890
subst 12871 12873 12740 12889 12891
refl 12868
law 12893
subst 12870 12863 12740 12892 12894
+ 1 12865
= 12866 12896
refl 12864
law 12898
subst 12897 55 1 3042 12899
subst 12867 12868 12741 12895 12900
spec 10622 12740 12890
subst 12862 12864 12741 12901 12902
refl 12859
law 12904
subst 12861 12854 12741 12903 12905
+ 1 12856
= 12857 12907
refl 12855
law 12909
subst 12908 11316 51 11331 12910
subst 12858 12859 12742 12906 12911
spec 11338 12741 11339
subst 12853 12855 12742 12912 12913
refl 12804
law 12915
subst 12852 12802 12742 12914 12916
subst 12808 12809 12750 12850 12917
spec 9373 1 9374
spec 9372 12742 12919
subst 12748 12804 12750 12918 12920
subst 12748 12750 12551 12801 12921
* 311 12553
* 9369 12556
= 12924 9370
= 12556 1
* 311 311
* 9369 9369
= 12928 1
+ 311 12740
spec 11190 12740 11780
* 1 311
+ 11336 12932
* 51 9369
* 5 9369
+ 12934 12935
= 12936 1
+ 311 12932
+ 9369 12935
= 12939 11189
= 12935 1
+ 52 12537
+ 9205 925
+ 1 925
= 12943 12944
refl 12942
law 12946
subst 12945 52 1 9266 12947
spec 9273 1 9274
subst 12941 12942 12740 12948 12949
refl 12938
law 12951
subst 12940 12932 12740 12950 12952
+ 1 12935
= 12936 12954
= 12934 1
+ 11316 229
= 12957 1
+ 51 55
+ 51 229
= 12960 311
refl 12959
law 12962
subst 12961 55 1 3042 12963
+ 1 229
= 12957 12965
refl 11337
law 12967
subst 12966 11316 51 11331 12968
subst 12958 12959 311 12964 12969
spec 11338 1 11339
subst 12956 11337 311 12970 12971
refl 12933
law 12973
subst 12955 11336 311 12972 12974
subst 12937 12938 12930 12953 12975
spec 9372 311 12919
subst 12929 12933 12930 12976 12977
subst 12929 12930 12742 12931 12978
* 311 193
* 9369 6
= 12981 9370
refl 12980
law 12983
subst 12982 193 311 11803 12984
* 1 6
= 12556 12986
refl 12553
law 12988
subst 12987 193 311 11803 12989
subst 12926 12980 12927 12985 12990
subst 12926 12927 12742 12979 12991
refl 12923
law 12993
subst 12925 12553 12742 12992 12994
* 1 12556
= 12557 12996
refl 12554
law 12998
subst 12997 193 311 11803 12999
subst 12739 12923 12743 12995 13000
subst 12739 12743 12551 12922 13001
refl 12555
law 13003
subst 12738 12554 12551 13002 13004
subst 12560 12720 12561 12737 13005
subst 12560 12561 12552 12719 13006
subst 12559 12555 12552 13007 13004
+ 51 311
+ 51 12740
* 13009 13010
+ 51 9369
+ 51 12744
* 13012 13013
= 13014 1
+ 1 12749
+ 51 13016
+ 13010 13017
+ 5 12751
+ 51 13019
+ 13013 13020
= 13021 1
+ 12740 13017
+ 51 13023
+ 12744 13020
+ 51 13025
= 13026 311
= 13025 1
+ 12537 13017
+ 1 13029
+ 925 13020
+ 5 13031
= 13032 8
= 13031 1
+ 12537 13016
+ 51 13035
+ 925 13019
+ 51 13037
= 13038 311
= 13037 1
spec 12773 12749 12774
subst 13040 12767 12549 12778 13041
refl 13036
law 13043
subst 13039 13035 12549 13042 13044
spec 12609 13016 12616
subst 13034 13036 12577 13045 13046
refl 13030
law 13048
subst 13033 13029 12577 13047 13049
spec 12780 13017 12781
subst 13028 13030 12578 13050 13051
subst 13028 12578 12551 12579 13052
refl 13024
law 13054
subst 13027 13023 12551 13053 13055
+ 13013 1
+ 51 12779
= 13057 13058
spec 11191 12740 11192
spec 13059 13017 13060
subst 13022 13024 12552 13056 13061
* 51 13010
* 311 13010
+ 13063 13064
* 51 13013
* 9369 13013
+ 13066 13067
= 13068 1
+ 13010 13064
+ 13013 13067
= 13071 13057
= 13067 1
+ 1 12545
+ 13010 13074
+ 5 12562
+ 13013 13076
= 13077 1
+ 12740 13074
+ 51 13079
+ 12744 13076
+ 51 13081
= 13082 311
= 13081 1
+ 12537 13074
+ 1 13085
+ 925 13076
+ 5 13087
= 13088 8
spec 12773 12545 12774
refl 13086
law 13091
subst 13089 13085 12749 13090 13092
spec 12780 13074 12781
subst 13084 13086 13016 13093 13094
refl 13080
law 13096
subst 13083 13079 13016 13095 13097
spec 13059 13074 13060
subst 13078 13080 13017 13098 13099
* 1 13010
+ 13063 13101
* 5 13013
+ 13066 13103
= 13104 1
+ 13010 13101
+ 13013 13103
= 13107 13057
= 13103 1
+ 52 12822
+ 9205 12824
= 13111 1
+ 1 12822
+ 5 12824
= 13114 8
refl 13113
law 13116
subst 13115 12822 12545 12831 13117
+ 1 12824
= 13111 13119
refl 13110
law 13121
subst 13120 52 1 9266 13122
subst 13112 13113 13074 13118 13123
spec 9273 12740 9274
subst 13109 13110 13074 13124 13125
refl 13106
law 13127
subst 13108 13101 13074 13126 13128
+ 1 13103
= 13104 13130
= 13066 1
+ 11316 12863
+ 11316 12865
= 13134 1
+ 51 12863
+ 51 12865
= 13137 311
refl 13136
law 13139
subst 13138 12863 12740 12892 13140
= 13134 12896
refl 13133
law 13143
subst 13142 11316 51 11331 13144
subst 13135 13136 13010 13141 13145
spec 11338 12740 11339
subst 13132 13133 13010 13146 13147
refl 13102
law 13149
subst 13131 13063 13010 13148 13150
subst 13105 13106 13075 13129 13151
spec 9372 13010 12919
subst 13073 13102 13075 13152 13153
subst 13073 13075 13017 13100 13154
refl 13070
law 13156
subst 13072 13064 13017 13155 13157
+ 1 13067
= 13068 13159
refl 13065
law 13161
subst 13160 13063 13010 13148 13162
subst 13069 13070 13018 13158 13163
* 13012 1
+ 55 9370
= 13165 13166
spec 9373 311 9374
spec 13167 13010 13168
subst 13015 13065 13018 13164 13169
subst 13015 13018 12552 13062 13170
* 193 1
s 13172
* 13009 13173
* 13012 12542
= 13175 13165
= 12542 1
+ 12740 51
+ 12744 51
= 13179 1
+ 51 12537
+ 1 13181
spec 10655 12537 10657
+ 12537 51
+ 1 13184
+ 925 51
+ 5 13186
= 13187 8
= 12607 12944
spec 15 12537 1695
spec 13189 51 13190
refl 13185
law 13192
subst 13188 13184 13181 13191 13193
spec 12780 51 12781
subst 13180 13185 13182 13194 13195
subst 13180 13182 13010 13183 13196
s 12740
= 1 13179
+ 12740 0
s 13200
+ 12744 0
s 13202
= 13203 193
add0 12740
law 13205
refl 13201
law 13207
subst 13204 13200 12740 13206 13208
addS 12740 0
law 13210
subst 13180 13201 13198 13209 13211
refl 13178
law 13213
subst 13199 13178 13198 13212 13214
= 12542 193
= 12541 1
* 311 1
* 9369 5
= 13219 1
+ 55 12537
+ 229 925
= 13222 12944
refl 13221
law 13224
subst 13223 55 1 3042 13225
spec 9372 1 12919
subst 13220 13221 12740 13226 13227
= 12541 64
refl 13172
law 13230
subst 13229 193 311 11803 13231
subst 13217 13218 12740 13228 13232
refl 13173
law 13234
subst 13216 13172 12740 13233 13235
subst 13177 13198 13178 13215 13236
subst 13177 13178 13010 13197 13237
refl 13174
law 13239
subst 13176 13173 13010 13238 13240
* 1 12542
= 12543 13242
s 193
= 5566 1
+ 311 51
+ 9369 51
= 13247 1
+ 51 11784
+ 51 11755
= 13250 311
refl 13249
law 13252
subst 13251 11784 311 11786 13253
spec 11190 51 11780
subst 13248 13249 13009 13254 13255
s 311
= 1 13247
+ 311 0
s 13259
+ 9369 0
s 13261
= 13262 193
add0 311
law 13264
refl 13260
law 13266
subst 13263 13259 311 13265 13267
addS 311 0
law 13269
subst 13248 13260 13257 13268 13270
refl 13246
law 13272
subst 13258 13246 13257 13271 13273
= 5566 193
refl 13244
law 13276
subst 13275 193 311 11803 13277
subst 13245 13257 13246 13274 13278
subst 13245 13246 13009 13256 13279
* 13244 13173
refl 13281
law 13282
subst 13243 13244 13009 13280 13283
subst 12544 13174 13011 13241 13284
subst 12544 13011 12552 13171 13285
subst 12544 12552 12555 13008 13286
subst 12540 193 5 5425 13287
mp 12533 12534 13288
intro 13289
mp 12530 1695 13290
intro 13291
gen 13292
mp 196 12523 13293
intro 13294
dne 13295
intro 13296
gen 13297
mp 933 12521 13298
intro 13299
mp 315 1731 1695
mp 1727 13301 3701
intro 13302
mp 192 5417 13303
intro 13304
gen 13305
mp 924 13300 13306
intro 13307
imp 1263 908
imp 315 13309
all 13310
imp 13311 912
imp 13312 89
imp 13313 89
imp 315 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 920 13319
all 13320
imp 1306 908
imp 315 13322
all 13323
imp 13324 200
imp 13325 89
imp 13326 89
imp 315 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
ind 920
= 59 168
imp 13334 89
all 13335
imp 13336 89
imp 1306 13337
imp 315 13338
all 13339
imp 102 89
imp 13340 13341
imp 13342 89
imp 13343 89
imp 490 13344
imp 13345 89
spec 13330 193 1695
mp 490 1695 11721
spec 2990 1 2991
spec 2989 0 13349
mp 315 13350 1695
mp 1306 13351 1695
mp 1302 5542 13352
intro 13353
dne 13354
intro 13355
intro 13356
gen 13357
mp 13340 1695 13358
mp 102 13359 8493
intro 13360
mp 13343 13348 13361
intro 13362
mp 13346 13347 13363
intro 13364
mp 13332 13333 13365
imp 5710 908
imp 315 13367
all 13368
imp 13369 5452
imp 13370 89
imp 13371 89
imp 315 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
* 5 168
= 311 13378
imp 13379 89
all 13380
imp 13381 89
* 17 336
= 59 13383
imp 13384 89
all 13385
imp 13386 89
imp 1263 13387
imp 315 13388
all 13389
= 113 13378
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13390 13395
imp 13396 89
imp 13397 89
imp 13382 13398
imp 13399 89
spec 13375 12986 1695
spec 816 1 1695
spec 815 6 13402
mp 315 13403 1695
mp 1259 13404 5744
mp 13382 1695 13405
= 1 168
imp 13407 89
= 70 112
imp 13409 89
all 13410
imp 13411 89
= 70 148
imp 13413 89
all 13414
imp 13415 89
imp 13412 13416
spec 893 1 1695
spec 892 5 13418
spec 13417 168 13419
imp 562 993
imp 315 13421
spec 13422 1 1695
mp 315 13423 1695
spec 895 17 11024
spec 209 168 11022
mp 1263 13426 1695
mp 13408 13427 1695
mp 628 13425 13428
mp 458 13424 13429
mp 908 13420 13430
mp 13387 1695 13431
intro 13432
= 64 13378
spec 13385 5 1695
= 5265 13383
subst 1796 1 168 1695 1801
* 1 336
= 616 13438
spec 66 168 1695
spec 13439 5 13440
subst 13436 168 1 13437 13441
mp 13434 13435 13442
intro 13443
mp 13387 1695 13444
intro 13445
mp 13408 13433 13446
intro 13447
dne 13448
intro 13449
intro 13450
gen 13451
mp 13390 1695 13452
= 8 13378
imp 13454 89
all 13455
imp 13456 89
spec 5363 1 5364
spec 8669 12986 13458
mp 121 13459 1695
spec 903 1 1695
spec 902 6 13461
mp 1259 13462 5744
mp 13457 13460 13463
mp 13394 13453 13464
intro 13465
mp 13397 13406 13466
intro 13467
mp 13400 13401 13468
intro 13469
intro 13470
mp 121 1695 1695
intro 13472
intro 13473
mp 913 1695 13474
intro 13475
dne 13476
mp 121 13471 13477
intro 13478
mp 911 1695 1695
intro 13480
intro 13481
mp 913 1695 13482
intro 13483
dne 13484
mp 911 13479 13485
intro 13486
mp 914 1695 1695
intro 13488
intro 13489
mp 916 1695 13490
intro 13491
dne 13492
mp 914 13487 13493
intro 13494
mp 916 1695 7811
intro 13496
dne 13497
mp 315 13495 13498
intro 13499
mp 917 13500 1695
mp 13377 1695 13501
intro 13502
gen 13503
mp 919 1695 13504
intro 13505
dne 13506
intro 13507
gen 13508
mp 13321 13366 13509
gen 13510
mp 922 13308 13511
intro 13512
+ 9208 1
= 13514 69
imp 13515 89
all 13516
imp 13517 89
= 25 9208
imp 13519 89
all 13520
imp 13521 89
= 113 10025
imp 13523 89
all 13524
imp 13525 89
+ 10025 1
= 13527 5
imp 13528 89
all 13529
imp 13530 89
imp 13531 121
imp 13526 13532
spec 8670 9205 8671
spec 13533 59 13534
= 5 9205
imp 2061 121
spec 110 5 1695
spec 13537 9205 13538
= 1 9208
refl 9205
law 13541
subst 13540 9205 5 4298 13542
mp 13536 13539 13543
mp 13522 13535 13544
= 13527 148
imp 13546 89
all 13547
imp 13548 89
imp 315 13549
imp 10839 13550
= 147 3798
imp 13552 89
all 13553
imp 13554 89
imp 108 13555
imp 8720 13556
all 13557
= 1501 112
imp 13559 89
all 13560
imp 13561 89
* 263 17
+ 13563 1
= 13564 148
imp 13565 89
all 13566
imp 13567 89
imp 108 13568
imp 13562 13569
all 13570
all 13571
spec 157 5 1695
spec 13572 5 13573
spec 13558 51 13574
spec 13551 1 13575
mp 7846 13576 7848
mp 315 13577 1695
mp 13518 13545 13578
intro 13579
gen 13580
gen 13581
mp 904 13513 13582
intro 13583
+ 4615 1
= 13585 11755
imp 13586 89
all 13587
imp 13588 89
= 4670 18
imp 13590 89
all 13591
imp 13592 89
imp 13593 8667
all 13594
spec 166 5 1695
spec 13595 1 13596
spec 164 51 13597
= 169 11755
imp 13599 89
all 13600
imp 13601 89
= 13585 168
imp 13603 89
all 13604
imp 13605 89
+ 4620 1
= 13607 336
imp 13608 89
all 13609
imp 13610 89
= 13607 5
imp 13612 89
all 13613
imp 13614 89
imp 1787 13615
imp 13611 13616
+ 4657 1
= 13618 17
imp 13619 89
all 13620
imp 13621 89
= 13618 5
imp 13623 89
all 13624
imp 13625 89
imp 108 13626
imp 13622 13627
all 13628
spec 125 11755 1695
spec 13629 6 13630
spec 13617 11784 13631
= 11755 6
imp 11758 13615
spec 110 11755 1695
spec 13634 6 13635
refl 6
law 13637
subst 13407 6 9369 11773 13638
subst 11758 9369 6 13639 11756
mp 13633 13636 13640
mp 13606 13632 13641
= 7 11755
imp 13643 89
all 13644
imp 13645 89
= 337 168
imp 13647 89
all 13648
imp 13649 89
imp 186 1787
imp 13650 13651
spec 2875 193 2876
spec 13652 11784 13653
mp 173 13654 1695
= 193 11784
imp 11783 186
spec 110 193 1695
spec 13657 11784 13658
subst 11787 11784 311 11786 11801
subst 11783 311 11784 13660 11803
mp 13656 13659 13661
mp 13646 13655 13662
mp 13602 13642 13663
mp 13589 13598 13664
intro 13665
gen 13666
gen 13667
mp 897 13584 13668
intro 13669
= 3723 934
imp 13671 89
all 13672
imp 13673 89
* 112 64
= 13675 69
spec 13672 64 1695
* 127 1307
= 13678 1
* 882 5
* 3798 17
= 13681 5265
refl 13680
law 13683
subst 13682 882 17 1695 13684
= 1 13681
spec 4531 5 4538
subst 13686 13680 13675 13687 13684
subst 13679 13680 69 13685 13688
mp 13676 13677 13689
intro 13690
mp 13674 1695 13691
intro 13692
gen 13693
mp 885 1695 13694
intro 13695
dne 13696
intro 13697
gen 13698
gen 13699
gen 13700
mp 894 13670 13701
intro 13702
= 7 362
imp 13704 89
all 13705
imp 13706 89
imp 503 505
imp 400 505
imp 4976 1708
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 394 13714
imp 495 13715
imp 13716 89
imp 13709 13717
imp 13718 89
imp 13719 89
imp 13708 13720
imp 13721 89
imp 859 13722
imp 204 13723
imp 797 13724
imp 394 13725
imp 495 13726
= 563 691
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 562 13732
imp 13733 89
imp 13734 89
imp 1871 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 499 13740
imp 1500 13741
imp 13742 89
imp 506 13743
imp 13744 89
imp 13745 89
imp 1856 13746
imp 13747 89
imp 1704 13748
imp 458 13749
imp 1394 13750
imp 499 13751
imp 1500 13752
all 13753
imp 1757 1963
imp 458 13755
imp 1753 13756
imp 499 13757
imp 1911 13758
all 13759
all 13760
spec 592 17 1695
spec 13761 1 13762
spec 13754 5 13763
spec 13727 1 13764
mp 390 13765 1695
imp 797 315
imp 1394 315
all 13768
spec 835 17 1695
mp 499 13770 3004
spec 13769 5 13771
spec 13767 1 13772
mp 831 13773 1695
mp 315 13766 13774
mp 831 13775 1695
mp 92 13776 10756
+ 230 1
= 13778 362
imp 13779 89
all 13780
imp 13781 89
= 7 230
imp 13783 89
all 13784
imp 13785 89
= 169 6434
imp 13787 89
all 13788
imp 13789 89
+ 6434 1
= 13791 5
imp 13792 89
all 13793
imp 13794 89
imp 13795 186
imp 13790 13796
s 55
spec 10795 13798 10796
spec 13797 5265 13799
= 193 13798
spec 13657 13798 13658
= 1 230
= 230 1
= 230 193
refl 13798
law 13806
subst 13805 55 1 3042 13807
subst 13804 193 11784 11802 13808
subst 13804 11784 311 11786 13809
subst 13803 13798 311 13810 13807
subst 11783 311 13798 13811 11803
mp 13801 13802 13812
mp 13786 13800 13813
= 5342 362
imp 13815 89
all 13816
imp 13817 89
= 13778 148
imp 13819 89
all 13820
imp 13821 89
= 13791 146
imp 13823 89
all 13824
imp 13825 89
imp 5358 13795
imp 13826 13827
+ 6396 1
= 13829 17
imp 13830 89
all 13831
imp 13832 89
= 13829 5
imp 13834 89
all 13835
imp 13836 89
imp 108 13837
imp 13833 13838
all 13839
spec 125 13798 1695
spec 13840 70 13841
spec 13828 5265 13842
= 13791 3798
imp 13844 89
all 13845
imp 13846 89
imp 108 13847
imp 394 13848
imp 495 13849
= 13791 4532
imp 13851 89
all 13852
imp 13853 89
imp 108 13854
imp 394 13855
imp 1500 13856
all 13857
= 13791 148
imp 13859 89
all 13860
imp 13861 89
imp 108 13862
imp 394 13863
imp 390 13864
all 13865
all 13866
spec 852 51 1695
spec 13867 17 13868
spec 13858 1 13869
spec 13850 1 13870
mp 390 13871 1695
mp 315 13872 13774
mp 92 13873 10756
mp 13822 13843 13874
spec 5384 5265 5385
mp 11234 13876 11268
mp 13818 13875 13877
mp 13782 13814 13878
mp 13707 13777 13879
intro 13880
intro 13881
gen 13882
gen 13883
gen 13884
mp 881 13703 13885
intro 13886
+ 11858 1
= 13888 148
imp 13889 89
all 13890
imp 13891 89
= 842 11858
imp 13893 89
all 13894
imp 13895 89
= 1405 7498
imp 13897 89
all 13898
imp 13899 89
+ 7498 1
= 13901 5
imp 13902 89
all 13903
imp 13904 89
= 1405 5
imp 13906 89
all 13907
imp 13908 89
imp 13905 13909
imp 13900 13910
= 4431 17
imp 13912 89
all 13913
imp 13914 89
= 4431 5
imp 13916 89
all 13917
imp 13918 89
imp 108 13919
imp 13915 13920
all 13921
spec 125 11136 1695
spec 13922 3865 13923
spec 13911 70 13924
+ 146 51
+ 13926 1
= 13927 11858
imp 13928 89
all 13929
imp 13930 89
= 842 13926
imp 13932 89
all 13933
imp 13934 89
+ 1403 51
= 1405 13936
imp 13937 89
all 13938
imp 13939 89
+ 13936 1
= 13941 5
imp 13942 89
all 13943
imp 13944 89
imp 13945 13909
imp 13940 13946
+ 148 51
spec 13922 13948 13923
spec 13947 3865 13949
= 11136 13948
= 841 1
imp 13952 13909
spec 110 11136 1695
spec 13953 13948 13954
= 1 13926
= 13926 1
spec 12049 51 12050
= 13926 11784
refl 13948
law 13960
subst 13959 148 362 10553 13961
subst 13957 11363 11156 13958 13962
subst 13956 13948 11156 13963 13961
s 362
+ 6268 51
= 1 13966
= 13966 1
+ 6268 0
s 13969
= 13970 193
add0 362
law 13972
refl 11369
law 13974
subst 13971 11368 362 13973 13975
addS 362 0
law 13977
subst 13968 11369 13965 13976 13978
refl 11363
law 13980
subst 13967 11363 13965 13979 13981
= 841 193
refl 11136
law 13984
subst 13983 148 362 10553 13985
subst 13952 13965 11363 13982 13986
subst 13952 11363 11156 13958 13987
subst 13952 11156 13948 13964 13988
mp 13951 13955 13989
mp 13935 13950 13990
+ 146 17
+ 13992 1
= 13993 11858
imp 13994 89
all 13995
imp 13996 89
= 13927 13992
imp 13998 89
all 13999
imp 14000 89
+ 1403 112
= 13941 14002
imp 14003 89
all 14004
imp 14005 89
+ 14002 1
= 14007 5
imp 14008 89
all 14009
imp 14010 89
imp 14011 13945
imp 14006 14012
+ 4429 51
+ 14014 1
= 14015 17
imp 14016 89
all 14017
imp 14018 89
= 14015 5
imp 14020 89
all 14021
imp 14022 89
imp 108 14023
imp 14019 14024
all 14025
+ 148 5
spec 125 13948 1695
spec 14026 14027 14028
spec 14013 3865 14029
= 147 146
imp 14031 89
all 14032
imp 14033 89
+ 1403 1
= 14035 1403
imp 14036 89
all 14037
imp 14038 89
+ 1403 5
= 13941 14040
imp 14041 89
all 14042
imp 14043 89
imp 315 14044
imp 14039 14045
+ 4429 1
= 14047 4429
imp 14048 89
all 14049
imp 14050 89
+ 4429 17
+ 14052 1
+ 4429 5
= 14053 14054
imp 14055 89
all 14056
imp 14057 89
imp 108 14058
imp 14051 14059
all 14060
* 316 263
+ 14062 1
= 14063 112
imp 14064 89
all 14065
imp 14066 89
+ 14062 17
+ 14068 1
= 14069 135
imp 14070 89
all 14071
imp 14072 89
imp 108 14073
imp 14067 14074
all 14075
all 14076
spec 144 148 1695
spec 14077 148 14078
spec 14061 51 14079
spec 14046 5 14080
spec 92 148 1695
mp 14034 14081 14082
mp 394 14083 1695
mp 14001 14030 14084
= 14027 3865
= 13992 1
imp 14087 14011
spec 110 14027 1695
spec 14088 3865 14089
= 1 11858
subst 14091 3865 12181 12331 12329
+ 362 5
spec 12049 5 12050
= 13992 42
refl 14027
law 14096
subst 14095 148 362 10553 14097
subst 14087 14093 12181 14094 14098
subst 14087 12181 3865 14092 14099
mp 14086 14090 14100
mp 13997 14085 14101
mp 13931 13991 14102
mp 13896 13925 14103
= 13901 3798
imp 14105 89
all 14106
imp 14107 89
imp 121 14108
imp 3210 14109
* 748 17
+ 14111 1
= 14112 4532
imp 14113 89
all 14114
imp 14115 89
imp 108 14116
imp 3261 14117
all 14118
* 2223 17
+ 14120 1
= 14121 148
imp 14122 89
all 14123
imp 14124 89
imp 108 14125
imp 3310 14126
all 14127
all 14128
spec 157 336 1695
spec 14129 17 14130
spec 14119 5 14131
spec 14110 1 14132
mp 840 14133 1695
mp 108 14134 1695
mp 13892 14104 14135
intro 14136
intro 14137
intro 14138
gen 14139
gen 14140
gen 14141
gen 14142
mp 853 13887 14143
intro 14144
imp 783 315
all 14146
imp 833 14147
all 14148
imp 720 315
all 14150
ind 833
imp 361 721
spec 723 5 1695
spec 14153 1 14154
mp 720 14155 1695
subst 1796 1 51 14156 1801
spec 92 51 1695
subst 315 51 1 14157 14158
intro 14159
gen 14160
mp 14151 14152 14161
= 5 4521
imp 14163 89
imp 4976 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 4917 14169
imp 4348 89
imp 4169 14171
all 14172
spec 808 17 1695
spec 14173 5 14174
spec 14170 1 14175
mp 783 14176 1695
mp 799 1695 1695
intro 14178
intro 14179
mp 801 1695 14180
intro 14181
dne 14182
subst 4503 5 798 14183 4505
spec 815 112 13402
imp 4976 315
spec 14186 1 1695
mp 797 1695 1695
intro 14188
intro 14189
mp 801 1695 14190
intro 14191
dne 14192
mp 797 14187 14193
mp 315 14185 14194
mp 945 14195 1695
subst 315 798 5 14184 14196
mp 394 1695 14197
intro 14198
gen 14199
mp 804 14177 14200
intro 14201
dne 14202
intro 14203
gen 14204
intro 14205
gen 14206
mp 14149 14162 14207
intro 14208
gen 14209
mp 836 14145 14210
intro 14211
+ 11316 1
= 14213 69
imp 14214 89
all 14215
imp 14216 89
= 311 11316
imp 14218 89
all 14219
imp 14220 89
= 14213 5
imp 14222 89
all 14223
imp 14224 89
imp 14225 315
imp 14221 14226
spec 2990 11316 2991
spec 14227 59 14228
= 51 11316
= 51 1
imp 14231 315
spec 110 51 1695
spec 14232 11316 14233
= 1 11316
refl 11316
law 14236
subst 14235 11316 51 11331 14237
mp 14230 14234 14238
mp 14221 14229 14239
= 14213 148
imp 14241 89
all 14242
imp 14243 89
imp 315 14244
imp 499 14245
= 8735 3798
imp 14247 89
all 14248
imp 14249 89
imp 108 14250
imp 945 14251
all 14252
spec 8750 5 8751
spec 14253 51 14254
spec 14246 1 14255
mp 394 14256 1695
mp 315 14257 1695
mp 14217 14240 14258
intro 14259
intro 14260
gen 14261
gen 14262
mp 817 14212 14263
intro 14264
imp 4982 89
= 112 3153
imp 14267 89
imp 5020 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
s 12392
= 7 14274
imp 14275 89
all 14276
imp 14277 89
* 1 14274
+ 14279 5
= 112 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14278 14285
imp 14286 89
imp 14287 89
all 14288
imp 6365 89
all 14290
imp 14291 89
all 14292
spec 746 5 1695
spec 14293 1 14294
spec 744 112 14295
= 127 4384
imp 14297 89
imp 5119 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
spec 14301 1 1695
= 127 236
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 234 14309
imp 14310 89
= 402 255
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 253 14316
imp 14317 89
= 402 519
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 518 14323
imp 14324 89
imp 14318 14325
imp 1445 14326
all 14327
all 14328
= 169 1450
imp 14330 89
all 14331
imp 14332 89
+ 1455 17
= 127 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
imp 14341 89
imp 14329 14342
imp 14343 89
imp 14344 89
imp 14311 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
spec 5018 17 1695
= 228 6434
imp 14352 89
all 14353
imp 14354 89
+ 6439 51
= 112 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
* 267 127
s 14364
= 410 14365
imp 14366 89
all 14367
imp 14368 89
* 1 14365
+ 14370 408
= 263 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14369 14376
imp 14377 89
imp 1208 14378
imp 510 14379
all 14380
all 14381
imp 14382 14288
imp 14383 89
imp 14384 89
imp 14363 14385
imp 14386 89
spec 14348 5 1695
mp 14363 1695 1695
= 337 2338
imp 14390 89
all 14391
imp 14392 89
* 1264 263
s 14394
= 514 14395
imp 14396 89
all 14397
imp 14398 89
* 1 14395
+ 14400 512
= 402 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14399 14406
imp 14407 89
imp 7182 14408
imp 14393 14409
* 267 402
s 14411
= 1512 14412
imp 14413 89
all 14414
imp 14415 89
* 1 14412
+ 14417 1510
= 316 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14416 14423
imp 14424 89
imp 1084 14425
imp 3215 14426
all 14427
spec 14428 5 1695
spec 14410 1 14429
= 2191 2223
imp 14431 89
all 14432
imp 14433 89
imp 7418 1787
imp 7690 14435
spec 2875 402 2876
spec 14436 748 14437
mp 510 14438 1695
spec 102 402 1695
mp 14434 14439 14440
mp 4352 14430 14441
mp 1208 14442 1695
intro 14443
intro 14444
gen 14445
gen 14446
mp 14382 1695 14447
mp 14287 14448 1695
intro 14449
mp 14384 14389 14450
intro 14451
mp 14387 14388 14452
intro 14453
mp 14350 14351 14454
intro 14455
mp 5020 1695 14456
* 4356 17
s 14458
= 693 14459
imp 14460 89
all 14461
imp 14462 89
* 1 14459
+ 14464 691
= 112 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14463 14470
imp 14471 89
= 563 14459
imp 14473 89
all 14474
imp 14475 89
+ 14464 127
= 112 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14476 14482
imp 14483 89
* 3179 112
s 14485
= 1557 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 263
= 127 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
= 7 14486
imp 14500 89
all 14501
imp 14502 89
+ 14491 5
= 127 14504
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 14503 14509
imp 14510 89
imp 14511 5130
imp 14499 14512
* 3222 127
s 14514
= 169 14515
imp 14516 89
all 14517
imp 14518 89
* 1 14515
+ 14520 17
= 263 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 14519 14526
imp 14527 89
= 7 14515
imp 14529 89
all 14530
imp 14531 89
+ 14520 5
= 263 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14532 14538
imp 14539 89
imp 14540 104
imp 14528 14541
all 14542
imp 7182 104
imp 7170 14544
all 14545
all 14546
= 316 664
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 662 14552
imp 14553 89
= 316 676
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 675 14559
imp 14560 89
imp 14561 104
imp 14554 14562
all 14563
all 14564
all 14565
spec 689 17 1695
spec 14566 5 14567
spec 14547 427 14568
spec 14543 112 14569
spec 14513 3153 14570
mp 14484 14571 1695
= 1557 531
imp 14573 89
all 14574
imp 14575 89
= 2117 748
imp 14577 89
all 14578
imp 14579 89
* 748 112
s 14581
= 7 14582
imp 14583 89
all 14584
imp 14585 89
* 1 14582
+ 14587 5
= 127 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14586 14593
imp 14594 89
= 319 14486
imp 14596 89
all 14597
imp 14598 89
+ 14491 317
= 127 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14595 14607
imp 14580 14608
imp 4352 14379
all 14610
spec 14611 127 1695
spec 14609 1 14612
spec 92 427 1695
mp 14576 14613 14614
mp 14287 14615 1695
mp 14472 14572 14616
mp 14267 14457 14617
intro 14618
mp 14270 14304 14619
intro 14620
mp 14303 1695 14621
intro 14622
gen 14623
mp 14289 14296 14624
intro 14625
dne 14626
intro 14627
mp 771 1695 1695
intro 14629
intro 14630
mp 773 1695 14631
intro 14632
dne 14633
mp 771 14628 14634
intro 14635
mp 755 1695 1695
intro 14637
intro 14638
mp 773 1695 14639
intro 14640
dne 14641
mp 755 14636 14642
intro 14643
mp 774 1695 1695
intro 14645
intro 14646
mp 776 1695 14647
intro 14648
dne 14649
mp 774 14644 14650
intro 14651
mp 776 1695 7072
intro 14653
dne 14654
mp 243 14652 14655
intro 14656
mp 777 14657 1695
mp 14273 1695 14658
intro 14659
gen 14660
mp 779 1695 14661
intro 14662
dne 14663
mp 14266 1695 14664
intro 14665
gen 14666
mp 782 1695 14667
intro 14668
dne 14669
intro 14670
gen 14671
gen 14672
gen 14673
mp 809 14265 14674
intro 14675
imp 651 89
all 14677
+ 1032 5
= 14679 17
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 675 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
* 193 5
spec 735 14690 1695
spec 14689 17 14691
imp 683 89
all 14693
imp 14694 89
spec 14693 1 1695
= 14679 263
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 675 14701
imp 14702 89
imp 14703 683
* 958 1
+ 14705 5
= 14706 402
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 6233 14711
imp 14712 89
imp 14713 6242
all 14714
= 644 316
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 253 14720
imp 14721 89
= 316 255
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 253 14727
imp 14728 89
imp 14722 14729
all 14730
all 14731
spec 740 112 1695
spec 14732 17 14733
spec 14715 5 14734
spec 14704 1 14735
mp 651 14736 1695
mp 262 14696 14737
intro 14738
mp 14695 1695 14739
intro 14740
gen 14741
mp 14678 14692 14742
intro 14743
dne 14744
gen 14745
gen 14746
gen 14747
mp 747 14676 14748
intro 14749
mp 253 1695 1695
intro 14751
intro 14752
mp 650 1695 14753
intro 14754
dne 14755
mp 253 1695 14756
mp 648 1695 1695
intro 14758
intro 14759
mp 650 1695 14760
intro 14761
dne 14762
spec 666 1 1695
= 263 1
+ 8604 17
= 14766 42
= 1032 663
spec 66 249 1695
spec 14768 1 14769
refl 644
law 14771
subst 14767 643 254 14770 14772
= 1 14766
subst 14774 644 127 1695 14772
subst 14765 644 255 14773 14775
mp 256 14764 14776
intro 14777
mp 668 1695 14778
intro 14779
gen 14780
mp 647 14763 14781
intro 14782
dne 14783
mp 259 14757 14784
intro 14785
intro 14786
gen 14787
gen 14788
gen 14789
gen 14790
mp 741 14750 14791
intro 14792
= 629 168
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 628 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 734 14803
all 14804
= 7 168
imp 14806 89
all 14807
imp 14808 89
+ 12524 5
= 14810 0
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
ind 734
+ 58 0
= 14822 0
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 490 14827
imp 14828 89
spec 14818 0 1695
* 193 0
+ 14831 0
= 14832 0
spec 14824 0 1695
* 6 0
+ 14835 0
= 14836 1
mul0 193
law 14838
add0 14831
law 14840
subst 14837 14831 0 14839 14841
mp 14833 14834 14842
intro 14843
mp 14826 13348 14844
intro 14845
mp 14829 14830 14846
intro 14847
mp 14820 14821 14848
+ 600 5
= 14850 336
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 10817 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
mp 728 1695 1695
intro 14861
intro 14862
mp 730 1695 14863
intro 14864
dne 14865
+ 11931 5
= 14867 427
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 10904 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
= 6 336
imp 14878 89
= 6473 427
imp 14880 89
all 14881
imp 14882 89
+ 600 168
= 14884 336
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14883 14889
imp 14890 89
spec 14875 6 1695
imp 11754 89
= 1265 5
imp 14894 89
all 14895
imp 14896 89
imp 14893 14897
imp 1787 14898
spec 210 6 1695
spec 14899 336 14900
mp 7854 14901 1695
mp 14879 14902 1695
mp 14883 1695 14903
+ 616 6
= 14905 168
spec 14886 1 1695
+ 428 168
= 14908 1
s 629
+ 428 17
s 14911
= 14912 193
refl 14910
law 14914
subst 14913 629 17 1695 14915
addS 616 5
law 14917
subst 14909 14910 168 14916 14918
mp 14906 14907 14919
intro 14920
mp 14888 14904 14921
intro 14922
mp 14891 14892 14923
intro 14924
mp 14877 1695 14925
intro 14926
+ 600 0
= 14928 336
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 8724 14933
imp 14934 89
spec 14875 0 1695
spec 490 112 1695
mp 8724 1695 14937
* 336 193
+ 14939 0
= 14940 168
spec 14930 193 1695
* 427 6
+ 14943 0
= 14944 1
+ 616 336
+ 428 427
= 14947 1
+ 64 1
+ 64 168
= 14949 14950
= 1 427
subst 13407 6 336 1695 13638
refl 336
law 14954
subst 14952 336 6 14953 14955
+ 58 6
refl 14957
law 14958
subst 14951 6 336 14956 14959
subst 14948 14905 168 14919 14960
mulS 336 1
law 14962
add0 14939
law 14964
subst 14945 14939 14946 14963 14965
subst 14945 14946 168 14961 14966
mp 14941 14942 14967
intro 14968
mp 14932 14938 14969
intro 14970
mp 14935 14936 14971
intro 14972
mp 14877 1695 14973
intro 14974
mp 14879 14927 14975
intro 14976
dne 14977
mp 14877 1695 14978
intro 14979
gen 14980
mp 727 14866 14981
intro 14982
dne 14983
intro 14984
mp 628 1695 1695
intro 14986
intro 14987
mp 730 1695 14988
intro 14989
dne 14990
mp 628 14985 14991
mp 14860 1695 14992
intro 14993
gen 14994
mp 733 1695 14995
intro 14996
dne 14997
intro 14998
gen 14999
mp 14805 14849 15000
gen 15001
mp 736 14793 15002
intro 15003
= 5 51
= 17 51
= 563 6434
imp 15007 89
all 15008
imp 15009 89
+ 6439 127
= 112 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
= 112 1
imp 6447 15019
imp 15018 15020
= 169 6396
imp 15022 89
all 15023
imp 15024 89
+ 6401 17
= 127 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
= 7 6396
imp 15034 89
all 15035
imp 15036 89
+ 6401 5
= 127 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 104
imp 15033 15046
all 15047
= 402 664
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 662 15053
imp 15054 89
= 402 676
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 675 15060
imp 15061 89
imp 15062 104
imp 15055 15063
all 15064
all 15065
all 15066
spec 689 5 1695
spec 15067 1 15068
spec 687 0 15069
spec 15048 17 15070
spec 15021 51 15071
mp 349 15072 1695
mp 243 15073 1695
intro 15074
mp 349 1695 1695
intro 15076
intro 15077
mp 710 1695 15078
intro 15079
dne 15080
mp 349 15075 15081
intro 15082
mp 709 1695 1695
intro 15084
intro 15085
mp 710 1695 15086
intro 15087
dne 15088
mp 709 15083 15089
intro 15090
mp 711 1695 1695
intro 15092
intro 15093
mp 713 1695 15094
intro 15095
dne 15096
mp 711 15091 15097
intro 15098
mp 713 1695 7072
intro 15100
dne 15101
mp 243 15099 15102
intro 15103
mp 714 15104 1695
mp 15006 1695 15105
intro 15106
gen 15107
mp 716 1695 15108
intro 15109
dne 15110
mp 15005 1695 15111
intro 15112
gen 15113
mp 719 1695 15114
intro 15115
dne 15116
intro 15117
gen 15118
gen 15119
mp 724 15004 15120
intro 15121
+ 1032 17
= 15123 263
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 662 15128
imp 15129 89
+ 8777 112
= 15131 402
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 8585 15136
imp 15137 89
= 7 7949
imp 15139 89
all 15140
imp 15141 89
+ 8777 5
= 15143 402
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15142 15148
imp 15149 89
imp 15150 2061
imp 15138 15151
+ 8789 17
= 15153 316
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 7984 15158
imp 15159 89
= 7 7980
imp 15161 89
all 15162
imp 15163 89
+ 8789 5
= 15165 316
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 15164 15170
imp 15171 89
imp 15172 104
imp 15160 15173
all 15174
= 617 407
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 615 15180
imp 15181 89
= 629 407
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 628 15187
imp 15188 89
imp 15189 104
imp 15182 15190
all 15191
all 15192
spec 641 127 1695
spec 15193 248 15194
spec 15175 5 15195
spec 15152 1 15196
+ 7954 5
= 402 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15142 15203
imp 15204 89
imp 15205 15150
+ 8811 5
= 15207 316
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 1075 15212
imp 15213 89
imp 1084 15214
all 15215
= 407 255
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 253 15221
imp 15222 89
= 644 407
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 253 15228
imp 15229 89
imp 15223 15230
all 15231
all 15232
spec 655 127 1695
spec 15233 112 15234
spec 15216 17 15235
spec 15206 5 15236
mp 671 15237 1695
mp 15130 15197 15238
spec 15206 1 15236
mp 683 15240 1695
mp 14703 15239 15241
intro 15242
intro 15243
gen 15244
gen 15245
gen 15246
gen 15247
gen 15248
mp 690 15122 15249
intro 15250
mp 261 1695 14753
intro 15252
dne 15253
mp 253 1695 15254
spec 15125 1 1695
= 14766 1
subst 15257 255 127 8526 14773
mp 645 15256 15258
intro 15259
mp 15127 1695 15260
intro 15261
gen 15262
mp 258 8516 15263
intro 15264
dne 15265
mp 648 15255 15266
intro 15267
intro 15268
gen 15269
gen 15270
gen 15271
gen 15272
mp 656 15251 15273
intro 15274
imp 602 89
all 15276
= 598 14911
= 9157 4616
= 127 112
imp 15279 15280
= 4595 13
= 263 5
imp 15282 15283
all 15284
spec 46 112 1695
spec 15285 17 15286
spec 15281 428 15287
+ 12392 127
= 15289 1
= 402 1
+ 11931 112
+ 12392 112
= 15292 15293
= 337 531
imp 15295 89
all 15296
imp 15297 89
= 563 748
imp 15299 89
all 15300
imp 15301 89
+ 532 112
= 15303 402
+ 11931 127
= 15305 402
imp 15306 204
imp 15304 15307
imp 15302 15308
= 1557 2223
imp 15310 89
all 15311
imp 15312 89
+ 1449 127
= 15314 316
* 748 1
+ 15316 263
= 15317 316
imp 15318 204
imp 15315 15319
imp 15313 15320
all 15321
= 2117 2338
imp 15323 89
all 15324
imp 15325 89
+ 2224 263
= 15327 407
* 2223 1
+ 15329 17
= 15330 407
imp 15331 204
imp 15328 15332
imp 15326 15333
all 15334
all 15335
= 563 3211
imp 15337 89
all 15338
imp 15339 89
+ 2574 112
= 15341 511
* 2338 1
+ 15343 17
= 15344 511
imp 15345 204
imp 15342 15346
imp 15340 15347
all 15348
all 15349
all 15350
= 598 1509
= 601 1509
imp 15353 204
imp 15352 15354
imp 597 15355
all 15356
all 15357
all 15358
all 15359
spec 610 263 1695
spec 15360 127 15361
spec 15351 17 15362
spec 15336 112 15363
spec 15322 1 15364
spec 15309 5 15365
mp 15298 15366 1695
mp 602 15367 1695
mp 599 15368 1695
mp 108 2065 15369
= 1557 748
imp 15371 89
all 15372
imp 15373 89
= 15289 402
= 15292 402
imp 15376 458
imp 15375 15377
imp 15374 15378
= 2117 2223
imp 15380 89
all 15381
imp 15382 89
+ 1449 263
= 15384 316
+ 15316 127
= 15386 316
imp 15387 204
imp 15385 15388
imp 15383 15389
all 15390
= 2255 2338
imp 15392 89
all 15393
imp 15394 89
+ 2224 402
= 15396 407
imp 15397 15332
imp 15395 15398
all 15399
all 15400
spec 15351 112 15362
spec 15401 17 15402
spec 15391 5 15403
spec 15379 1 15404
mp 597 15405 1695
mp 599 15406 1695
mp 602 15407 1695
mp 204 15370 15408
subst 4503 5 1 15409 4505
subst 1796 1 5 15410 1801
refl 14911
law 15412
subst 15294 5 1 15411 15413
= 1 15303
refl 601
law 15416
subst 15415 601 263 1695 15417
subst 15291 601 14911 15414 15418
subst 15290 263 14911 15419 1695
mp 15278 15288 15420
mp 5129 1695 15421
intro 15422
gen 15423
mp 15277 1695 15424
intro 15425
dne 15426
mp 37 1695 15427
intro 15428
gen 15429
mp 620 1695 15430
intro 15431
dne 15432
intro 15433
mp 633 1695 1695
intro 15435
intro 15436
mp 635 1695 15437
intro 15438
dne 15439
mp 633 15434 15440
intro 15441
mp 635 1695 14988
intro 15443
dne 15444
mp 628 15442 15445
intro 15446
mp 636 15447 1695
intro 15448
mp 621 1695 1695
intro 15450
intro 15451
mp 623 1695 15452
intro 15453
dne 15454
mp 621 15449 15455
intro 15456
mp 615 1695 1695
intro 15458
intro 15459
mp 623 1695 15460
intro 15461
dne 15462
mp 615 15457 15463
intro 15464
mp 624 15465 1695
intro 15466
intro 15467
gen 15468
gen 15469
gen 15470
gen 15471
mp 642 15275 15472
intro 15473
s 15289
+ 15475 1
= 15476 15289
imp 15477 89
all 15478
imp 15479 89
spec 181 598 1695
+ 15303 1
= 15482 15289
imp 15483 89
all 15484
imp 15485 89
= 15476 15303
imp 15487 89
all 15488
imp 15489 89
+ 14581 263
s 15491
+ 15492 1
+ 14111 127
= 15493 15494
imp 15495 89
all 15496
imp 15497 89
+ 15494 1
= 15499 5
imp 15500 89
all 15501
imp 15502 89
= 15493 5
imp 15504 89
all 15505
imp 15506 89
imp 15503 15507
imp 15498 15508
* 2223 127
+ 15510 402
s 15511
+ 15512 1
= 15513 17
imp 15514 89
all 15515
imp 15516 89
= 15513 5
imp 15518 89
all 15519
imp 15520 89
imp 108 15521
imp 15517 15522
all 15523
s 598
spec 125 15525 1695
spec 15524 601 15526
spec 15509 598 15527
+ 12392 531
+ 15529 1
= 15530 15303
imp 15531 89
all 15532
imp 15533 89
= 15476 15529
imp 15535 89
all 15536
imp 15537 89
+ 14581 748
= 15493 15539
imp 15540 89
all 15541
imp 15542 89
+ 15539 1
= 15544 5
imp 15545 89
all 15546
imp 15547 89
imp 15548 15507
imp 15543 15549
spec 15524 14947 15526
spec 15550 601 15551
+ 12392 427
+ 15553 1
= 15554 15529
imp 15555 89
all 15556
imp 15557 89
= 15476 15553
imp 15559 89
all 15560
imp 15561 89
+ 14581 531
= 15493 15563
imp 15564 89
all 15565
imp 15566 89
+ 15563 1
= 15568 5
imp 15569 89
all 15570
imp 15571 89
imp 15572 15507
imp 15567 15573
+ 428 336
spec 15524 15575 15526
spec 15574 14947 15576
= 15525 15575
= 15475 1
imp 15579 15507
spec 110 15525 1695
spec 15580 15575 15581
= 1 15553
addS 428 112
law 15584
refl 15575
law 15586
subst 15583 15575 15525 15585 15587
mp 15578 15582 15588
mp 15562 15577 15589
+ 12392 1
= 15591 12392
imp 15592 89
all 15593
imp 15594 89
+ 14581 1
= 15596 14581
imp 15597 89
all 15598
imp 15599 89
+ 14581 5
= 15568 15601
imp 15602 89
all 15603
imp 15604 89
imp 2114 15605
imp 15600 15606
+ 15510 1
= 15608 15510
imp 15609 89
all 15610
imp 15611 89
+ 15510 17
+ 15613 1
+ 15510 5
= 15614 15615
imp 15616 89
all 15617
imp 15618 89
imp 108 15619
imp 15612 15620
all 15621
+ 6933 1
= 15623 112
imp 15624 89
all 15625
imp 15626 89
+ 6933 17
+ 15628 1
= 15629 135
imp 15630 89
all 15631
imp 15632 89
imp 108 15633
imp 15627 15634
all 15635
all 15636
spec 144 428 1695
spec 15637 428 15638
spec 15622 336 15639
spec 15607 427 15640
spec 92 428 1695
mp 15595 15641 15642
mp 597 15643 1695
mp 15558 15590 15644
mp 15538 15552 15645
+ 532 1
= 15647 15303
imp 15648 89
all 15649
imp 15650 89
= 15530 532
imp 15652 89
all 15653
imp 15654 89
= 15544 14111
imp 15656 89
all 15657
imp 15658 89
= 14112 5
imp 15660 89
all 15661
imp 15662 89
imp 15663 15548
imp 15659 15664
+ 15510 2223
+ 15666 1
= 15667 17
imp 15668 89
all 15669
imp 15670 89
= 15667 5
imp 15672 89
all 15673
imp 15674 89
imp 108 15675
imp 15671 15676
all 15677
spec 125 14947 1695
spec 15678 600 15679
spec 15665 601 15680
* 531 168
+ 15682 1
= 15683 532
imp 15684 89
all 15685
imp 15686 89
= 15530 15682
imp 15688 89
all 15689
imp 15690 89
* 748 336
= 15544 15692
imp 15693 89
all 15694
imp 15695 89
+ 15692 1
= 15697 5
imp 15698 89
all 15699
imp 15700 89
imp 15701 15548
imp 15696 15702
spec 15678 14943 15679
spec 15703 600 15704
= 14947 14943
= 15529 1
imp 15707 15548
spec 110 14947 1695
spec 15708 14943 15709
= 1 15682
mulS 427 5
law 15712
refl 14943
law 15714
subst 15711 14943 14947 15713 15715
mp 15706 15710 15716
mp 15691 15705 15717
= 15697 1449
imp 15719 89
all 15720
imp 15721 89
imp 1787 15722
imp 14580 15723
= 2255 2223
imp 15725 89
all 15726
imp 15727 89
= 14121 2224
imp 15729 89
all 15730
imp 15731 89
imp 108 15732
imp 15728 15733
all 15734
= 2339 112
imp 15736 89
all 15737
imp 15738 89
* 2338 17
+ 15740 1
= 15741 148
imp 15742 89
all 15743
imp 15744 89
imp 108 15745
imp 15739 15746
all 15747
all 15748
spec 157 427 1695
spec 15749 427 15750
spec 15735 6 15751
spec 15724 1 15752
mp 14576 15753 14614
mp 186 15754 1695
mp 15687 15718 15755
mp 15655 15681 15756
= 601 601
spec 15649 17 1695
mp 15758 15759 15417
intro 15760
mp 15651 15757 15761
mp 15534 15646 15762
mp 15490 15528 15763
= 601 598
= 15303 1
imp 15766 15503
spec 110 601 1695
spec 15767 598 15768
= 1 15289
refl 598
law 15771
subst 15770 598 263 1695 15772
subst 15766 263 598 15773 1695
mp 15765 15769 15774
mp 15486 15764 15775
mp 15480 15481 15776
intro 15777
imp 204 89
spec 220 5 2864
mp 15779 15780 1695
mp 186 15778 15781
intro 15782
dne 15783
intro 15784
intro 15785
intro 15786
gen 15787
gen 15788
gen 15789
gen 15790
gen 15791
gen 15792
mp 611 15474 15793
intro 15794
imp 2682 1253
imp 1500 15796
spec 5520 112 5521
spec 15797 51 15798
mp 495 15799 1695
mp 503 15800 1695
mp 5514 5515 15801
intro 15802
dne 15803
intro 15804
mp 504 1695 15805
= 113 0
imp 15807 89
all 15808
imp 15809 89
spec 2987 0 2992
mp 499 15811 1695
imp 15019 1117
spec 110 17 1695
spec 15813 0 15814
mp 505 15815 1695
mp 15810 15812 15816
mp 1302 5542 15817
intro 15818
dne 15819
intro 15820
mp 506 1695 15821
spec 574 1 1695
mp 463 7910 1695
intro 15824
mp 466 6148 15825
intro 15826
mp 469 15823 15827
intro 15828
intro 15829
intro 15830
mp 578 15822 15831
intro 15832
mp 581 15806 15833
intro 15834
intro 15835
intro 15836
intro 15837
intro 15838
intro 15839
gen 15840
gen 15841
gen 15842
gen 15843
mp 593 15795 15844
intro 15845
imp 97 490
spec 175 0 1695
spec 15847 1 15848
mp 97 15849 5375
gen 15850
mp 491 15846 15851
intro 15852
mp 477 1695 1695
intro 15854
intro 15855
mp 479 1695 15856
intro 15857
dne 15858
mp 474 1695 1695
intro 15860
intro 15861
mp 476 15859 15862
intro 15863
dne 15864
mp 390 15865 1695
mp 394 15866 1695
intro 15867
intro 15868
intro 15869
gen 15870
gen 15871
gen 15872
mp 486 15853 15873
intro 15874
imp 709 287
imp 15876 89
imp 15877 89
imp 243 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
= 7 6433
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 315 15891
imp 15892 89
imp 15893 89
imp 15886 15894
imp 15895 89
spec 373 51 1695
spec 298 5 1695
mp 15886 1695 15898
= 1 6433
refl 229
law 15901
subst 15900 229 5 10612 15902
subst 186 5 229 15903 1695
mp 15890 7809 15904
intro 15905
mp 15893 15899 15906
intro 15907
mp 15896 15897 15908
intro 15909
intro 15910
intro 15911
mp 377 5510 15912
intro 15913
mp 380 5509 15914
intro 15915
intro 15916
gen 15917
gen 15918
mp 386 15875 15919
intro 15920
= 51 236
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 234 15926
imp 15927 89
= 51 255
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
imp 253 15933
imp 15934 89
s 459
+ 15936 1
= 15937 269
imp 15938 89
all 15939
imp 15940 89
+ 274 459
= 51 15942
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
imp 15941 15947
imp 15948 89
imp 15935 15949
imp 247 15950
all 15951
all 15952
imp 15928 89
imp 15953 15954
imp 15955 89
imp 15956 89
imp 15928 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
spec 296 51 1695
s 11316
= 228 15964
imp 15965 89
all 15966
imp 15967 89
* 1 15964
+ 15969 51
= 51 15970
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 15968 15975
imp 15976 89
* 168 51
s 15978
= 7 15979
imp 15980 89
all 15981
imp 15982 89
* 1 15979
+ 15984 5
= 51 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15983 15990
imp 15991 89
+ 13965 1
* 267 51
s 15994
= 15993 15995
imp 15996 89
all 15997
imp 15998 89
* 1 15995
+ 16000 362
= 51 16001
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 15999 16006
imp 16007 89
imp 15992 16008
imp 247 16009
all 16010
all 16011
imp 15977 89
imp 16012 16013
imp 16014 89
imp 16015 89
imp 15977 16016
imp 16017 89
spec 15960 51 1695
+ 227 0
= 16020 15964
spec 15966 0 1695
= 16020 1
+ 51 51
= 1 15964
= 15964 1
= 1 16024
= 16024 1
+ 51 0
s 16029
= 16030 193
add0 51
law 16032
refl 16030
law 16034
subst 16031 16029 51 16033 16035
addS 51 0
law 16037
subst 16028 16030 227 16036 16038
refl 16024
law 16040
subst 16027 16024 227 16039 16041
= 15964 193
refl 15964
law 16044
subst 16043 11316 51 11331 16045
subst 16026 227 16024 16042 16046
subst 16025 15964 16024 16047 16045
+ 16024 0
add0 16024
law 16050
= 16020 11789
refl 16020
law 16053
subst 16052 227 16024 16042 16054
subst 16023 16049 16024 16051 16055
subst 16023 16024 15964 16048 16056
mp 16021 16022 16057
intro 16058
mp 15968 1695 16059
* 0 15964
+ 16061 51
= 51 16062
spec 15972 0 1695
= 1 16062
= 16062 1
+ 0 51
spec 3 51 1695
= 16062 11784
= 16061 1
* 0 16024
spec 49 16024 1695
= 16061 48
refl 16061
law 16074
subst 16073 15964 16024 16047 16075
subst 16070 16071 0 16072 16076
refl 16062
law 16078
subst 16069 16061 0 16077 16079
subst 16066 16067 51 16068 16080
subst 16065 16062 51 16081 16079
mp 16063 16064 16082
intro 16083
mp 15974 16060 16084
intro 16085
mp 15977 1695 16086
mp 16012 1695 7905
mp 15977 16088 16086
intro 16089
mp 16015 16087 16090
intro 16091
mp 16018 16019 16092
intro 16093
mp 15962 15963 16094
intro 16095
gen 16096
mp 299 15921 16097
intro 16098
mp 186 1695 15781
intro 16100
dne 16101
intro 16102
gen 16103
gen 16104
mp 226 16099 16105
intro 16106
imp 1796 89
spec 209 5 11022
imp 912 458
spec 206 5 1695
spec 16110 1 16111
mp 200 16112 1695
mp 204 16109 16113
spec 13537 1 13538
subst 1796 1 5 1695 1801
mp 104 16115 16116
mp 108 1695 16117
intro 16118
mp 16108 16114 16119
intro 16120
gen 16121
gen 16122
mp 222 16107 16123
intro 16124
spec 2875 1 2876
spec 10794 5 16126
spec 6756 1 6757
mp 108 16128 1695
mp 187 16129 1695
mp 186 16127 16130
mp 204 16131 1695
mp 2869 2870 16132
intro 16133
dne 16134
intro 16135
intro 16136
gen 16137
gen 16138
mp 215 16125 16139
intro 16140
spec 838 1 1695
+ 427 5
= 16143 1
= 1 133
refl 135
law 16146
subst 16145 135 17 1695 16147
subst 5133 17 135 16148 5141
= 16143 128
+ 51 4616
+ 112 193
+ 127 6
= 1 16153
= 16153 1
+ 127 9369
= 16156 1
+ 51 4669
= 16158 311
spec 9599 1 9600
refl 4648
law 16161
subst 16159 113 4616 16160 16162
+ 127 311
+ 51 128
= 16164 16165
spec 9611 51 9612
spec 16166 1 16167
subst 16157 4648 16151 16163 16168
= 16153 128
refl 16152
law 16171
subst 16170 193 311 11803 16172
subst 16155 4647 16151 16169 16173
subst 16154 16152 16151 16174 16172
+ 4589 1
+ 4645 5
= 16177 1
+ 4645 1
= 16179 16165
spec 11191 112 11192
spec 16180 1 16181
subst 16178 4648 16151 16163 16182
= 16143 13
refl 337
law 16185
subst 16184 336 4589 10199 16186
subst 16144 16176 16151 16183 16187
subst 16144 16151 16152 16175 16188
subst 16150 193 5 5425 16189
subst 16144 135 17 16149 16190
mp 1579 16142 16191
intro 16192
mp 840 1695 16193
intro 16194
gen 16195
mp 196 5418 16196
intro 16197
dne 16198
mp 1582 1695 16199
intro 16200
= 112 113
subst 16202 0 1 3701 4337
subst 15019 25 5 1695 16203
mp 37 1695 16204
intro 16205
dne 16206
mp 1582 1695 16207
intro 16208
mp 192 16201 16209
intro 16210
dne 16211
mp 1582 1695 16212
intro 16213
gen 16214
mp 107 1695 16215
intro 16216
dne 16217
intro 16218
intro 16219
gen 16220
gen 16221
mp 211 16141 16222
intro 16223
= 8 168
imp 16225 89
all 16226
imp 16227 89
imp 223 16228
all 16229
imp 206 16230
all 16231
imp 97 89
imp 16233 1306
all 16234
ind 206
mp 97 1695 5375
intro 16237
dne 16238
intro 16239
gen 16240
mp 16235 16236 16241
= 25 336
imp 16243 89
all 16244
imp 16245 89
spec 174 17 3009
imp 5452 562
spec 16248 1 1695
= 563 6
imp 16250 89
all 16251
imp 16252 89
imp 1117 16253
spec 175 17 1695
spec 16254 1 16255
mp 121 16256 1695
subst 1586 193 5 5425 16257
mp 1582 1695 16258
intro 16259
mp 912 16249 16260
mp 458 16247 16261
subst 5710 193 5 5425 16262
mp 16246 1695 16263
intro 16264
gen 16265
mp 196 5418 16266
intro 16267
dne 16268
mp 16228 1695 16269
intro 16270
spec 97 6 1695
subst 1263 0 1 3701 16272
mp 16228 1695 16273
intro 16274
mp 192 16271 16275
intro 16276
dne 16277
intro 16278
gen 16279
intro 16280
gen 16281
mp 16232 16242 16282
mp 207 16224 16283
intro 16284
= 193 0
imp 16286 89
= 6 193
imp 16288 89
all 16289
imp 16290 89
imp 16287 16291
imp 198 16292
all 16293
imp 304 89
= 0 193
imp 16296 89
all 16297
imp 16298 89
imp 16295 16299
ind 198
mp 304 1695 2672
intro 16302
dne 16303
intro 16304
mp 16300 16301 16305
= 193 193
spec 16289 1 1695
refl 193
law 16309
mp 16307 16308 16310
intro 16311
intro 16312
intro 16313
gen 16314
mp 16294 16306 16315
mp 199 16285 16316
intro 16317
mp 186 16127 1695
spec 110 1 1695
spec 109 5 16320
subst 4503 5 1 1695 4505
mp 1796 16321 16322
mp 204 16319 16323
mp 2869 2870 16324
intro 16325
intro 16326
gen 16327
gen 16328
mp 190 16318 16329
intro 16330
nz 1
law 16332
+ 5 193
= 16334 11759
+ 1 6
= 16336 11789
imp 16337 1254
+ 1 168
= 16339 13
= 168 5
imp 16340 16341
all 16342
spec 46 193 1695
spec 16343 0 16344
spec 16338 5 16345
+ 17 6
= 16347 1
= 1 4330
refl 11759
law 16350
subst 16349 11759 5 11763 16351
subst 11739 5 11759 16352 1695
+ 17 9369
= 16354 1
+ 17 311
= 16356 11748
spec 9453 51 9454
spec 16357 1 16358
subst 16355 10654 11736 11746 16359
= 16347 25
refl 16334
law 16362
subst 16361 193 311 11803 16363
subst 16348 10653 11736 16360 16364
subst 16348 11736 7 11778 16365
subst 16348 7 11759 16353 16366
mp 16335 16346 16367
mp 16286 16333 16368
mp 89 1695 16369
intro 16370
gen 16371
mp 179 1695 16372
intro 16373
dne 16374
intro 16375
gen 16376
mp 182 16331 16377
intro 16378
spec 13648 1 1695
+ 336 5
= 16381 193
= 1 135
refl 25
law 16384
subst 16383 25 5 1695 16385
subst 4503 5 25 16386 4505
= 16381 1
+ 51 42
s 25
s 135
= 1 16391
= 16391 1
+ 42 51
+ 5 112
+ 16395 51
= 16396 1
+ 1 4587
spec 10655 17 10657
+ 1 4615
+ 5 4620
= 16401 8
refl 16400
law 16403
subst 16402 4615 4587 4619 16404
+ 16395 1
= 16406 9451
spec 22 17 9153
spec 16407 51 16408
subst 16397 16400 16398 16405 16409
subst 16397 16398 16389 16399 16410
s 42
= 1 16396
+ 42 0
s 16414
+ 16395 0
s 16416
= 16417 193
add0 42
law 16419
refl 16415
law 16421
subst 16418 16414 42 16420 16422
addS 42 0
law 16424
subst 16397 16415 16412 16423 16425
refl 16394
law 16427
subst 16413 16394 16412 16426 16428
= 16391 193
spec 4617 1 4618
refl 16390
law 16432
subst 16430 25 42 16431 16433
subst 16393 16412 16394 16429 16434
subst 16393 16394 16389 16411 16435
subst 16392 16390 16389 16436 16433
+ 4589 5
= 16438 1
+ 51 135
= 16440 311
refl 11748
law 16442
subst 16441 25 42 16431 16443
= 16176 4648
spec 11191 17 11192
spec 16445 1 16446
subst 16439 11748 16389 16444 16447
= 16381 13
refl 169
law 16450
subst 16449 168 4587 4635 16451
subst 16388 11747 16389 16448 16452
subst 16388 16389 16390 16437 16453
subst 16382 25 5 16387 16454
mp 170 16380 16455
intro 16456
mp 13650 1695 16457
intro 16458
gen 16459
mp 107 1695 16460
intro 16461
dne 16462
intro 16463
gen 16464
gen 16465
mp 176 16379 16466
intro 16467
spec 130 1 1695
+ 113 5
= 16470 18
= 4670 113
= 4669 112
imp 16472 16473
= 7334 8
= 7333 5
imp 16475 16476
all 16477
spec 40 113 1695
spec 16478 17 16479
spec 16474 5 16480
+ 4669 17
= 16482 1
+ 1 16395
+ 133 5
= 1 16485
= 16485 1
+ 4582 5
= 16488 1
+ 5 4616
spec 32 112 9469
+ 17 4669
= 16492 25
refl 9451
law 16494
subst 16493 113 4616 16160 16495
+ 4582 1
+ 17 128
= 16497 16498
spec 9111 112 9112
spec 16499 1 16500
subst 16489 9451 16490 16496 16501
subst 16489 16490 16484 16491 16502
= 16485 13
spec 9599 5 9600
refl 159
law 16506
subst 16504 135 16395 16505 16507
subst 16487 16406 16484 16503 16508
subst 16486 159 16484 16509 16507
+ 4616 5
+ 5 127
+ 16512 17
= 16513 1
+ 1 135
+ 5 133
= 16516 8
refl 16515
law 16518
subst 16517 135 16395 16505 16519
+ 16512 1
= 16521 4651
spec 22 112 9153
spec 16522 5 16523
subst 16514 16515 16484 16520 16524
= 16482 42
refl 16470
law 16527
subst 16526 113 4616 16160 16528
subst 16483 16511 16484 16525 16529
subst 16483 16484 159 16510 16530
subst 16483 159 18 1695 16531
mp 16471 16481 16532
mp 114 16469 16533
intro 16534
mp 132 1695 16535
intro 16536
gen 16537
mp 162 1695 16538
intro 16539
dne 16540
intro 16541
gen 16542
gen 16543
gen 16544
mp 167 16468 16545
intro 16546
= 14035 146
imp 16548 89
all 16549
imp 16550 89
= 14047 1403
imp 16552 89
all 16553
imp 16554 89
+ 362 3723
+ 1403 16556
= 16557 146
spec 16553 16556 1695
+ 6268 64
+ 4429 16560
= 16561 798
= 1 8999
refl 1037
law 16564
subst 16563 1037 127 1695 16565
subst 8523 127 1037 16566 8525
* 8999 5
+ 6268 16568
+ 4429 16569
* 8999 1
= 16570 16571
= 1 4669
refl 113
law 16574
subst 16573 113 17 1695 16575
subst 5133 17 113 16576 5141
= 16570 1
+ 362 1219
+ 3153 16579
+ 64 16580
* 1037 113
* 8999 4669
= 1 16583
= 16583 1
+ 5 263
* 16586 4616
+ 17 402
* 16588 16512
= 16589 1
+ 64 362
+ 3153 1219
+ 16591 16592
+ 1307 6268
+ 691 6176
+ 16594 16595
= 16596 1
+ 362 16592
+ 64 16598
+ 6268 16595
+ 1307 16600
= 16601 9862
+ 6268 3129
+ 691 11176
= 16603 16604
spec 12211 3153 12212
spec 16605 1219 16606
refl 16599
law 16608
subst 16602 16598 16580 16607 16609
+ 16594 1
+ 1307 11176
= 16611 16612
spec 9972 362 9973
spec 16613 16592 16614
subst 16597 16599 16581 16610 16615
* 5 4616
* 263 4616
+ 16617 16618
* 17 16512
* 402 16512
+ 16620 16621
= 16622 1
+ 16591 16618
+ 16594 16621
= 16625 16611
= 16621 1
+ 3728 1403
+ 9676 4429
= 16629 1
+ 3153 1403
+ 691 4429
= 16632 3129
spec 9683 112 9684
refl 16631
law 16635
subst 16633 1403 1219 16634 16636
+ 1 4429
= 16629 16638
refl 16628
law 16640
subst 16639 3728 3153 9685 16641
subst 16630 16631 16592 16637 16642
* 402 8
+ 9676 9682
= 16644 16645
* 316 8
* 316 5
+ 16648 12355
= 16647 16649
all 16650
spec 74 263 1695
spec 16651 1 16652
spec 16646 112 16653
subst 16627 16628 16592 16643 16654
refl 16624
law 16656
subst 16626 16618 16592 16655 16657
+ 1 16621
= 16622 16659
= 16620 1
+ 59 362
+ 69 6268
= 16663 12048
refl 16662
law 16665
subst 16664 59 64 11236 16666
spec 9222 1 9223
spec 72 112 16668
subst 16661 16662 16591 16667 16669
refl 16619
law 16671
subst 16660 16617 16591 16670 16672
subst 16623 16624 16593 16658 16673
* 16588 1
+ 70 9682
= 16675 16676
* 135 1
+ 882 59
= 16678 16679
all 16680
spec 80 5 1695
spec 16681 263 16682
spec 16677 4616 16683
subst 16590 16619 16593 16674 16684
subst 16590 16593 16581 16616 16685
* 16586 113
* 16588 4669
= 16688 16675
refl 16687
law 16690
subst 16689 113 4616 16160 16691
* 1 4669
= 16583 16693
spec 9314 5 9315
refl 16582
law 16696
subst 16694 1037 16586 16695 16697
subst 16585 16687 16587 16692 16698
subst 16585 16587 16581 16686 16699
subst 16584 16582 16581 16700 16697
+ 3153 362
+ 64 16702
+ 1219 16703
+ 691 6268
+ 1307 16705
+ 6176 16706
= 16707 1
+ 1219 16702
+ 64 16709
+ 6176 16705
+ 1307 16711
= 16712 9862
= 16711 1
+ 1219 362
+ 3153 16715
+ 6176 6268
+ 691 16717
= 16718 3129
+ 6176 1
+ 1 6176
= 16720 16721
spec 15 1219 1695
spec 16722 362 16723
refl 16716
law 16725
subst 16719 16715 16579 16724 16726
+ 6176 3129
+ 691 16720
= 16728 16729
+ 6203 8
+ 6203 1
+ 5 16732
= 16731 16733
all 16734
spec 34 1219 1695
spec 16735 3153 16736
spec 16730 362 16737
subst 16714 16716 16580 16727 16738
refl 16710
law 16740
subst 16713 16709 16580 16739 16741
+ 6176 9862
+ 1307 16720
= 16743 16744
spec 16735 64 16736
spec 16745 16702 16746
subst 16708 16710 16581 16742 16747
* 1037 1
+ 362 16749
+ 1219 16750
+ 6176 16569
= 16752 16720
= 16569 1
+ 64 3153
+ 362 16755
+ 1307 691
+ 6268 16757
= 16758 1
+ 362 3153
+ 64 16760
+ 6268 691
+ 1307 16762
= 16763 9862
spec 12049 3153 12050
refl 16761
law 16766
subst 16764 16760 16702 16765 16767
+ 6268 9862
= 16769 16612
spec 12211 64 12212
spec 16770 3153 16771
subst 16759 16761 16703 16768 16772
= 16569 11176
= 16568 1
* 16586 1
* 16588 5
= 16777 1
+ 59 3728
+ 69 9676
= 16780 1
+ 64 3728
+ 1307 9676
= 16783 9862
refl 16782
law 16785
subst 16784 3728 3153 9685 16786
= 16780 9689
refl 16779
law 16789
subst 16788 59 64 11236 16790
subst 16781 16782 16755 16787 16791
spec 16677 1 16683
subst 16778 16779 16755 16792 16793
= 16568 64
refl 16749
law 16796
subst 16795 1037 16586 16695 16797
subst 16775 16776 16755 16794 16798
refl 16750
law 16800
subst 16774 16749 16755 16799 16801
subst 16754 16756 16703 16773 16802
refl 16751
law 16804
subst 16753 16750 16703 16803 16805
+ 1 16569
= 16570 16807
+ 1403 16750
refl 16809
law 16810
subst 16808 1403 1219 16634 16811
subst 16578 16751 16704 16806 16812
subst 16578 16704 16581 16748 16813
subst 16578 16581 16582 16701 16814
subst 16572 113 17 16577 16815
subst 16562 1037 127 16567 16816
mp 16558 16559 16817
intro 16818
mp 16555 1695 16819
intro 16820
gen 16821
mp 116 1695 16822
intro 16823
dne 16824
mp 16551 1695 16825
intro 16826
gen 16827
mp 131 1695 16828
intro 16829
dne 16830
intro 16831
intro 16832
gen 16833
gen 16834
gen 16835
gen 16836
mp 158 16547 16837
intro 16838
+ 4579 1
= 16840 133
imp 16841 89
all 16842
imp 16843 89
+ 1406 1
= 16845 4579
imp 16846 89
all 16847
imp 16848 89
+ 4579 8
= 16850 133
spec 16847 8 1695
+ 1406 18
= 16853 4616
+ 8999 1
= 16853 16855
= 16853 1
+ 5 4642
+ 1 16858
+ 1037 113
+ 8999 4669
= 1 16861
= 16861 1
+ 16586 4616
+ 16588 16512
= 16865 1
+ 1 4642
+ 5 16867
spec 32 4642 9469
+ 263 4616
+ 5 16870
+ 402 16512
+ 17 16872
= 16873 25
= 16872 1
+ 1 4579
+ 5 1406
= 16877 8
spec 9314 112 9315
refl 16876
law 16880
subst 16878 4579 4642 16879 16881
+ 316 8
+ 5 2191
= 16883 16884
all 16885
spec 34 263 1695
spec 16886 1 16887
spec 4607 112 16888
subst 16875 16876 16867 16882 16889
refl 16871
law 16891
subst 16874 16870 16867 16890 16892
+ 16588 1
+ 17 1902
= 16894 16895
spec 9111 263 9112
spec 16896 4616 16897
subst 16866 16871 16868 16893 16898
subst 16866 16868 16859 16869 16899
+ 16586 113
+ 16588 4669
= 16902 16894
refl 16901
law 16904
subst 16903 113 4616 16160 16905
+ 1 4669
= 16861 16907
refl 16860
law 16909
subst 16908 1037 16586 16695 16910
subst 16863 16901 16864 16906 16911
subst 16863 16864 16859 16900 16912
subst 16862 16860 16859 16913 16910
+ 4642 13
+ 127 402
+ 16916 9163
= 16917 1
+ 1 16586
+ 112 16919
+ 5 16588
+ 127 16921
= 16922 1
+ 112 16586
+ 1 16924
+ 127 16588
+ 5 16926
= 16927 8
+ 127 25
= 16929 16498
spec 9611 5 9612
spec 16930 263 16931
refl 16925
law 16933
subst 16928 16924 16858 16932 16934
spec 4652 16586 9619
subst 16923 16925 16859 16935 16936
+ 263 13
+ 112 16938
+ 402 9163
+ 127 16940
= 16941 128
= 16940 1
+ 1 1037
+ 5 8999
= 16945 8
refl 16944
law 16947
subst 16946 1037 16586 16695 16948
spec 4607 5 16888
subst 16943 16944 16919 16949 16950
refl 16939
law 16952
subst 16942 16938 16919 16951 16953
+ 16916 1
+ 127 1902
= 16955 16956
+ 1037 1
= 16958 9608
all 16959
spec 23 112 1695
spec 16960 263 16961
spec 16957 13 16962
subst 16918 16939 16920 16954 16963
subst 16918 16920 16859 16937 16964
+ 4642 8
+ 16916 18
= 16967 16955
refl 16966
law 16969
subst 16968 8 13 9411 16970
+ 1 18
= 16853 16972
refl 16850
law 16974
subst 16973 4579 4642 16879 16975
subst 16857 16966 16915 16971 16976
subst 16857 16915 16859 16965 16977
subst 16857 16859 16860 16914 16978
subst 16856 113 17 16577 16979
subst 16854 1037 127 16567 16980
mp 16851 16852 16981
intro 16982
mp 16849 1695 16983
intro 16984
gen 16985
mp 116 1695 16986
intro 16987
dne 16988
mp 16844 1695 16989
intro 16990
gen 16991
mp 131 1695 16992
intro 16993
dne 16994
intro 16995
intro 16996
gen 16997
gen 16998
gen 16999
gen 17000
mp 145 16839 17001
intro 17002
= 4650 17
spec 13560 8 1695
+ 263 18
= 17006 1
= 17006 13
= 1 7333
subst 17009 4669 112 1695 7467
refl 112
law 17011
subst 10982 112 4669 17010 17012
+ 1 16512
+ 7333 5
= 1 17015
= 17015 1
+ 7643 5
= 17018 1
+ 5 9157
spec 32 127 9469
+ 17 1037
= 17022 25
spec 4596 1 4597
refl 4651
law 17025
subst 17023 128 9157 17024 17026
+ 7643 1
+ 17 1501
= 17028 17029
spec 9111 127 9112
spec 17030 1 17031
subst 17019 4651 17020 17027 17032
subst 17019 17020 17014 17021 17033
= 17015 13
spec 4596 5 4597
refl 4670
law 17037
subst 17035 4669 16512 17036 17038
subst 17017 16521 17014 17034 17039
subst 17016 4670 17014 17040 17038
+ 127 13
+ 263 9163
= 17043 1
+ 5 7333
= 17045 8
refl 16907
law 17047
subst 17046 4669 16512 17036 17048
spec 4608 1 4609
spec 9610 5 17050
subst 17044 16907 17014 17049 17051
= 17006 1501
refl 4650
law 17054
subst 17053 8 13 9411 17055
subst 17007 17042 17014 17052 17056
subst 17007 17014 4670 17041 17057
subst 17008 4669 112 17013 17058
subst 17007 113 17 16577 17059
mp 17004 17005 17060
intro 17061
mp 13562 1695 17062
intro 17063
gen 17064
mp 116 1695 17065
intro 17066
dne 17067
mp 8667 1695 17068
intro 17069
gen 17070
mp 116 1695 17071
intro 17072
dne 17073
intro 17074
intro 17075
gen 17076
gen 17077
gen 17078
mp 126 17003 17079
intro 17080
= 11759 1
spec 106 0 1695
= 4330 1
subst 17084 5 1 1695 11763
mp 17082 17083 17085
intro 17086
intro 17087
gen 17088
gen 17089
mp 111 17081 17090
intro 17091
= 11784 193
spec 100 51 1695
= 1 6
subst 17095 193 311 11803 16310
subst 11788 311 193 17096 11786
mp 17093 17094 17097
intro 17098
gen 17099
mp 103 17092 17100
intro 17101
spec 95 1 1695
spec 3 1 1695
mp 3 17103 17104
intro 17105
gen 17106
mp 98 17102 17107
intro 17108
= 11789 1
spec 90 0 1695
mp 17110 17111 11793
intro 17112
gen 17113
mp 93 17109 17114
intro 17115
* 69 193
* 5 193
* 17 17118
= 17117 17119
imp 84 17120
all 17121
* 59 0
* 1 0
* 5 17124
= 17123 17125
ind 84
* 69 0
= 17128 1
* 5 0
= 5390 70
= 1 17130
mul0 1
law 17133
refl 17124
law 17135
subst 17132 17124 0 17134 17136
refl 17130
law 17138
subst 17131 0 17124 17137 17139
= 1 5390
mul0 5
law 17142
subst 17141 17130 0 17143 17139
subst 1727 17130 17125 17140 17144
mul0 59
law 17146
subst 17129 0 17125 17145 17147
mp 17126 17127 17148
* 934 6
= 17150 1
+ 82 69
* 934 5
+ 17153 934
= 17154 1
+ 83 69
+ 12463 934
= 17157 1
+ 59 5
* 17 17159
+ 69 17
* 112 17161
= 17162 882
* 17 6
= 1 17164
mulS 5 1
law 17166
refl 17118
law 17168
subst 17165 17118 17159 17167 17169
refl 17160
law 17171
subst 17163 17159 17118 17170 17172
= 1 17162
+ 69 1
* 112 17175
+ 12463 882
= 17176 17177
spec 10038 59 10039
spec 17178 5 17179
subst 17174 17160 17156 17180 17172
subst 17158 17160 17119 17173 17181
= 17154 11541
refl 17152
law 17184
subst 17183 82 83 1695 17185
subst 17155 17156 17119 17182 17186
mulS 69 1
law 17188
subst 17151 17152 17119 17187 17189
intro 17190
gen 17191
mp 17122 17149 17192
gen 17193
gen 17194
mp 87 17116 17195
intro 17196
+ 112 17
* 17198 5
= 17199 1
* 1 18
* 5 17198
= 17202 1
+ 5265 64
+ 362 1307
= 17205 1
+ 70 64
+ 148 1307
= 17208 5342
spec 66 1 1695
spec 65 5 17210
refl 17207
law 17212
subst 17209 64 59 17211 17213
+ 1 1307
= 17205 17215
spec 65 17 17210
refl 17204
law 17218
subst 17216 5265 70 17217 17219
subst 17206 17207 77 17214 17220
* 5 113
+ 362 59
= 17222 17223
spec 73 17 9258
spec 17224 5 17225
subst 17203 17204 77 17221 17226
* 17198 1
* 1 17198
= 17228 17229
spec 66 18 1695
spec 17230 1 17231
subst 17200 17201 77 17227 17232
gen 17233
gen 17234
gen 17235
mp 81 17197 17236
intro 17237
* 17 16334
* 17 193
+ 69 17240
= 17239 17241
imp 72 17242
all 17243
* 5 11789
+ 59 17130
= 17245 17246
ind 72
* 17 11759
= 17249 1
= 69 1
+ 59 0
+ 69 0
= 17253 17175
refl 17252
law 17255
subst 17254 0 17130 17144 17256
= 1 17253
add0 59
law 17259
subst 17258 17252 59 17260 17256
subst 17251 17252 17246 17257 17261
= 17249 70
refl 17245
law 17264
subst 17263 11789 1 11793 17265
subst 17250 59 17246 17262 17266
mp 17247 17248 17267
* 112 16347
= 17269 1
* 17 9
s 18
* 112 17272
= 17273 1
+ 68 17
* 112 18
+ 17276 112
= 17277 1
+ 71 17
+ 934 148
+ 17280 112
= 17281 1
+ 70 17
+ 69 17283
+ 148 112
+ 934 17285
+ 934 1
= 17286 17287
* 112 6
= 1 17289
mulS 17 1
law 17291
refl 17240
law 17293
subst 17290 17240 17283 17292 17294
refl 17284
law 17296
subst 17288 17283 17240 17295 17297
+ 17280 1
+ 934 5342
= 17299 17300
+ 4219 5
+ 17302 1
+ 4219 8
= 17303 17304
all 17305
spec 23 69 1695
spec 17306 70 17307
spec 17301 17 17308
subst 17282 17284 17241 17298 17309
= 17277 4616
refl 17275
law 17312
subst 17311 68 71 1695 17313
subst 17278 17279 17241 17310 17314
mulS 17 8
law 17316
subst 17274 17275 17241 17315 17317
= 17269 882
addS 5 1
law 17320
refl 17239
law 17322
subst 17319 16334 9 17321 17323
subst 17270 17271 17241 17318 17324
intro 17325
gen 17326
mp 17244 17268 17327
gen 17328
gen 17329
mp 75 17238 17330
intro 17331
= 17118 14690
imp 65 17333
all 17334
= 17124 48
ind 65
= 17130 1
* 0 5
= 1 17339
spec 49 1 1695
refl 48
law 17342
subst 17340 48 0 17341 17343
subst 17338 0 48 17344 17134
mp 17336 17337 17345
= 17164 1
= 17161 1
+ 64 5
* 6 17
= 1 17350
spec 62 1 1695
spec 61 5 17352
refl 14690
law 17354
subst 17351 14690 17349 17353 17355
= 17161 42
refl 17159
law 17358
subst 17357 59 64 1695 17359
subst 17348 17349 14690 17356 17360
subst 17347 17159 14690 17361 17167
intro 17362
gen 17363
mp 17335 17346 17364
gen 17365
mp 67 17332 17366
intro 17367
* 6 193
+ 17118 193
= 17369 17370
imp 61 17371
all 17372
+ 17124 0
= 14831 17374
ind 61
= 14835 1
+ 17130 0
= 1 17378
add0 17124
law 17380
refl 17374
law 17382
subst 17379 17374 17124 17381 17383
subst 1727 17124 17374 17384 17137
subst 17377 0 17374 17385 14839
mp 17375 17376 17386
* 168 6
= 17388 1
+ 12013 168
= 17390 1
+ 60 6
+ 69 5
+ 17393 168
= 17394 1
+ 60 5
s 17396
+ 17393 17
s 17398
= 17399 1
+ 17159 1
s 17401
+ 17161 5
s 17403
= 17404 1
+ 17159 193
+ 17161 6
= 17407 16336
refl 17406
law 17409
subst 17408 17159 17118 17170 17410
= 1 17407
addS 17159 1
law 17413
subst 17412 17406 17402 17414 17410
subst 17405 17406 17370 17411 17415
= 17399 193
+ 17393 1
+ 17175 5
= 17418 17419
+ 1020 1
+ 17287 5
= 17421 17422
all 17423
spec 29 59 1695
spec 17424 1 17425
spec 17420 5 17426
refl 17397
law 17428
subst 17417 17396 17401 17427 17429
subst 17400 17402 17370 17416 17430
addS 60 5
law 17432
subst 17395 17397 17370 17431 17433
= 17390 16339
subst 17435 58 60 1695 14959
subst 17391 17392 17370 17434 17436
mulS 6 1
law 17438
subst 17389 14957 17370 17437 17439
intro 17440
gen 17441
mp 17373 17387 17442
gen 17443
mp 63 17368 17444
intro 17445
* 51 193
= 17447 193
imp 56 17448
all 17449
* 51 0
= 17451 0
ind 56
mul0 51
law 17454
mp 17452 17453 17455
* 51 6
= 17457 1
+ 55 51
+ 229 51
= 17460 1
+ 55 0
s 17462
+ 229 0
s 17464
= 17465 1
subst 13805 55 1 1695 13807
= 17465 193
add0 55
law 17469
refl 17463
law 17471
subst 17468 17462 55 17470 17472
subst 17466 13798 193 17467 17473
addS 55 0
law 17475
subst 17461 17463 193 17474 17476
mulS 51 1
law 17478
subst 17458 17459 193 17477 17479
intro 17480
gen 17481
mp 17450 17456 17482
mp 57 17446 17483
intro 17484
= 9205 1
+ 17124 1
+ 17130 5
= 17488 1
= 17488 13
refl 17487
law 17491
subst 17490 17124 0 17134 17492
subst 17489 2 1 17104 17493
mulS 1 0
law 17495
subst 17486 17487 1 17494 17496
gen 17497
mp 54 17485 17498
intro 17499
* 0 193
= 17501 0
imp 49 17502
all 17503
* 0 0
= 17505 0
ind 49
mul0 0
law 17508
mp 17506 17507 17509
* 0 6
= 17511 1
+ 48 0
+ 17339 0
= 17514 1
add0 48
law 17516
subst 17515 48 0 1695 17517
mulS 0 1
law 17519
subst 17512 17513 0 17518 17520
intro 17521
gen 17522
mp 17504 17510 17523
mp 50 17500 17524
intro 17525
= 113 25
imp 17527 5129
= 128 8
= 127 5
imp 17529 17530
all 17531
spec 40 17 1695
spec 17532 5 17533
spec 17528 1 17534
= 135 1
= 16395 1
spec 14 5 11785
subst 17537 13 8 17538 1695
subst 17536 42 8 17539 16431
mp 36 17535 17540
intro 17541
gen 17542
gen 17543
gen 17544
mp 47 17526 17545
intro 17546
+ 17 193
= 17548 16334
imp 17549 37
imp 38 17550
all 17551
= 11759 11789
imp 17553 104
ind 38
subst 17084 11789 1 11793 1695
subst 2061 11759 1 17556 16352
intro 17557
mp 17554 17555 17558
= 16390 9
inj 25 8
law 17561
+ 112 6
= 17563 1
subst 17564 16334 9 17321 1695
= 1 17563
addS 17 1
law 17567
refl 17548
law 17569
subst 17566 17548 16390 17568 17570
subst 16393 17548 9 17565 17571
mp 17560 17562 17572
mp 36 1695 17573
intro 17574
intro 17575
gen 17576
mp 17552 17559 17577
gen 17578
gen 17579
mp 41 17547 17580
intro 17581
+ 112 18
= 17583 1
+ 17198 5
= 17585 1
+ 9163 1
+ 17 112
+ 17588 1
= 17589 9889
spec 9111 17 9112
spec 17590 1 17591
= 17585 13
spec 4617 5 4618
refl 19
law 17595
subst 17593 18 9163 17594 17596
subst 17586 17587 31 17592 17597
= 1 17585
+ 17198 1
= 17600 9888
spec 4672 5 4673
spec 17601 1 17602
subst 17599 19 20 17603 17596
subst 17584 19 31 17598 17604
gen 17605
gen 17606
gen 17607
mp 35 17582 17608
intro 17609
+ 17 13
+ 135 17
= 1 17612
spec 4672 1 4673
spec 9110 5 17614
refl 26
law 17616
subst 17613 26 17611 17615 17617
= 17583 113
refl 20
law 17620
subst 17619 8 13 9411 17621
subst 17584 17611 26 17618 17622
subst 17586 20 26 17623 17603
gen 17624
gen 17625
gen 17626
mp 30 17610 17627
intro 17628
+ 18 193
+ 17 16334
= 17630 17631
imp 21 17632
all 17633
+ 8 0
+ 5 11789
= 17635 17636
ind 21
+ 18 0
= 17639 1
= 18 25
= 1 11759
refl 11789
law 17643
subst 17642 11789 1 11793 17644
refl 8
law 17646
subst 17641 1 11789 17645 17647
add0 8
law 17649
subst 17640 8 17636 17648 17650
mp 17637 17638 17651
+ 17198 6
= 17653 1
s 19
s 17585
= 17656 1
s 20
s 17583
= 17659 1
+ 17 9
+ 112 17272
= 17662 113
= 1 16347
subst 17664 16334 9 17321 16363
refl 17661
law 17666
subst 17663 9 16334 17665 17667
= 1 17662
addS 17 8
law 17670
subst 17669 17661 17658 17671 17667
subst 17660 17661 17631 17668 17672
= 17656 193
refl 17655
law 17675
subst 17674 19 20 1695 17676
subst 17657 17658 17631 17673 17677
addS 18 1
law 17679
subst 17654 17655 17631 17678 17680
intro 17681
gen 17682
mp 17634 17652 17683
gen 17684
gen 17685
mp 24 17629 17686
intro 17687
= 16334 11731
imp 14 17689
all 17690
= 11789 2
ind 14
+ 0 5
= 1 17694
refl 2
law 17696
subst 17695 2 1 17104 17697
subst 17082 1 2 17698 11793
mp 17692 17693 17699
= 17272 1
s 13
= 1 11734
spec 11 1 1695
spec 10 5 17704
subst 17703 11731 17702 17705 11805
= 17272 193
refl 9
law 17708
subst 17707 8 13 1695 17709
subst 17701 17702 11731 17706 17710
subst 16348 9 11731 17711 17321
intro 17712
gen 17713
mp 17691 17700 17714
gen 17715
mp 16 17688 17716
intro 17717
+ 6 193
s 16334
= 17719 17720
imp 10 17721
all 17722
+ 193 0
= 17724 11790
ind 10
+ 6 0
= 17727 1
subst 16288 1 11789 17645 16310
add0 193
law 17730
subst 17728 193 11790 17729 17731
mp 17725 17726 17732
+ 168 6
= 17734 1
s 7
s 11737
= 17737 1
s 9
s 17272
= 17740 193
refl 17739
law 17742
subst 17741 9 16334 17665 17743
= 17737 193
refl 17736
law 17746
subst 17745 7 9 1695 17747
subst 17738 17739 17720 17744 17748
addS 6 1
law 17750
subst 17735 17736 17720 17749 17751
intro 17752
gen 17753
mp 17723 17733 17754
gen 17755
mp 12 17718 17756
intro 17757
+ 0 193
= 17759 193
imp 3 17760
all 17761
+ 0 0
= 17763 0
ind 3
add0 0
law 17766
mp 17764 17765 17767
+ 0 6
= 17769 1
s 2
s 17694
= 17772 193
refl 17771
law 17774
subst 17773 2 1 1695 17775
addS 0 1
law 17777
subst 17770 17771 193 17776 17778
intro 17779
gen 17780
mp 17762 17768 17781
mp 4 17758 17782"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = 0))) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False))) → ((((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False)) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = 0))) → (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0)))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = 0))))))) :=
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
