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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
= 17 0
imp 18 6
all 19
imp 20 6
+ 4 1
v n3
= 22 23
imp 24 6
all 25
imp 26 6
* 4 10
s 28
= 17 29
imp 30 6
all 31
imp 32 6
* 1 29
+ 34 4
= 13 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 13
+ 43 1
v n7
= 44 45
imp 46 6
all 47
imp 48 6
s 10
+ 50 1
* 43 23
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 1 53
+ 58 10
= 0 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
v n9
* 10 67
s 68
+ 69 1
s 43
* 71 23
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 0 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 49 87
all 88
all 89
s 23
+ 91 1
v n5
s 93
* 94 10
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 1 96
+ 101 23
= 13 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 10 1
= 122 0
imp 123 6
all 124
imp 125 6
s 0
+ 127 1
* 10 93
= 128 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 126 134
imp 135 6
imp 136 6
imp 121 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 27 142
imp 21 143
imp 144 6
imp 15 145
imp 146 6
imp 147 6
imp 12 148
imp 149 6
= 1 3
imp 9 151
+ 23 1
= 153 4
imp 154 6
all 155
imp 156 6
imp 157 151
= 17 23
imp 159 6
all 160
imp 161 6
= 50 13
v n6
= 44 164
imp 165 6
all 166
imp 167 6
v n10
* 10 169
s 170
+ 171 1
= 172 73
imp 173 6
all 174
imp 175 6
+ 78 170
= 0 177
imp 178 6
all 179
imp 180 6
imp 181 6
imp 176 182
imp 183 6
imp 66 184
imp 168 185
all 186
all 187
* 127 10
s 189
= 92 190
imp 191 6
all 192
imp 193 6
* 1 190
+ 195 23
= 13 196
imp 197 6
all 198
imp 199 6
imp 200 6
imp 194 201
imp 202 6
imp 203 6
imp 188 204
imp 205 6
imp 206 6
imp 42 207
imp 208 6
imp 209 6
all 210
imp 211 6
imp 212 6
all 213
imp 214 6
= 51 93
imp 216 6
all 217
imp 218 6
+ 93 1
* 10 164
= 220 221
imp 222 6
all 223
imp 224 6
imp 225 6
imp 219 226
imp 227 6
imp 228 6
imp 215 229
imp 230 6
imp 231 6
imp 163 232
imp 233 6
imp 234 6
all 235
imp 236 6
imp 237 6
all 238
imp 239 6
imp 162 240
imp 21 241
imp 242 6
imp 158 243
imp 244 6
imp 245 6
imp 152 246
imp 247 6
+ 13 1
= 249 10
imp 250 6
all 251
imp 252 6
imp 248 253
imp 150 254
all 255
all 256
all 257
all 258"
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
+ 51 1
= 300 6
imp 301 89
all 302
imp 303 89
all 304
= 300 17
imp 306 89
all 307
imp 308 89
= 300 5
imp 310 89
all 311
imp 312 89
= 300 69
imp 314 89
all 315
imp 316 89
imp 313 317
imp 309 318
all 319
all 320
* 112 1
= 322 17
imp 323 89
all 324
imp 325 89
= 322 69
imp 327 89
all 328
imp 329 89
imp 326 330
all 331
all 332
all 333
imp 173 108
all 335
all 336
= 25 69
imp 338 89
all 339
imp 340 89
imp 313 341
all 342
all 343
= 8 112
imp 345 89
all 346
imp 347 89
= 59 17
imp 349 89
all 350
imp 351 89
imp 348 352
imp 313 353
all 354
imp 121 89
imp 355 356
imp 357 89
imp 358 89
imp 313 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
s 112
= 7 367
imp 368 89
all 369
imp 370 89
* 367 1
+ 372 5
= 373 17
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
* 249 1
+ 386 5
= 387 127
imp 388 89
all 389
imp 390 89
imp 391 89
imp 253 392
imp 393 89
imp 394 262
all 395
all 396
all 397
all 398
imp 262 89
all 400
imp 401 89
all 402
all 403
all 404
imp 313 197
all 406
* 5 5
* 5 408
s 409
= 58 410
imp 411 89
all 412
imp 413 89
imp 313 414
all 415
* 112 17
* 417 59
* 148 70
= 418 419
all 420
all 421
all 422
all 423
= 300 127
imp 425 89
all 426
imp 427 89
= 8 127
imp 429 89
all 430
imp 431 89
= 59 263
imp 433 89
all 434
imp 435 89
imp 432 436
imp 313 437
all 438
= 25 112
imp 440 89
all 441
imp 442 89
* 168 263
s 444
* 445 5
* 367 263
s 447
* 448 1
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 219 457
imp 443 458
imp 439 459
imp 428 460
all 461
all 462
all 463
all 464
s 70
* 5 466
+ 467 1
* 17 468
s 469
s 69
* 471 466
= 470 472
all 473
all 474
all 475
= 59 112
imp 477 89
all 478
imp 479 89
imp 204 480
imp 313 481
all 482
= 7 112
imp 484 89
all 485
imp 486 89
* 6 127
s 488
* 489 1
* 367 127
s 491
* 492 17
s 493
= 490 494
imp 495 89
all 496
imp 497 89
imp 487 498
all 499
imp 500 89
all 501
imp 502 89
imp 483 503
imp 309 504
all 505
all 506
s 372
+ 417 5
* 508 509
+ 17 510
* 1 509
+ 512 17
* 513 367
+ 514 5
= 511 515
all 516
all 517
all 518
all 519
= 169 492
imp 521 89
all 522
imp 523 89
* 1 492
+ 525 17
= 263 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
* 492 1
= 534 5
imp 535 89
all 536
imp 537 89
+ 263 5
= 539 526
imp 540 89
all 541
imp 542 89
imp 543 89
imp 524 544
imp 545 89
imp 538 546
imp 533 547
all 548
all 549
all 550
all 551
all 552
= 300 112
imp 554 89
all 555
imp 556 89
= 59 127
imp 558 89
all 559
imp 560 89
imp 348 561
imp 313 562
all 563
= 5 526
imp 565 89
all 566
imp 567 89
imp 568 89
imp 524 569
imp 570 89
= 169 263
imp 572 89
all 573
imp 574 89
v n6
* 168 576
s 577
= 7 578
imp 579 89
all 580
imp 581 89
v n7
* 1 578
+ 584 5
= 583 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 582 590
imp 591 89
= 112 585
imp 593 89
all 594
imp 595 89
imp 596 89
imp 582 597
imp 598 89
imp 592 599
imp 575 600
all 601
all 602
imp 603 89
imp 571 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 348 609
imp 564 610
imp 557 611
all 612
all 613
all 614
all 615
imp 262 432
all 617
all 618
all 619
all 620
s 127
+ 622 1
s 263
= 623 624
imp 625 89
all 626
imp 627 89
* 622 5
+ 629 112
= 630 263
* 622 1
+ 632 17
= 633 263
imp 634 204
imp 631 635
imp 628 636
all 637
all 638
all 639
all 640
all 641
all 642
= 169 367
imp 644 89
all 645
imp 646 89
+ 372 17
= 648 127
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
= 373 127
imp 656 89
all 657
imp 658 89
imp 659 89
imp 371 660
imp 661 89
imp 662 104
imp 655 663
all 664
all 665
all 666
all 667
imp 262 394
all 669
all 670
all 671
all 672
= 7 492
imp 674 89
all 675
imp 676 89
+ 525 5
= 263 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 533 686
all 687
all 688
all 689
all 690
all 691
= 128 5
imp 693 89
all 694
imp 695 89
* 168 127
s 697
= 7 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 5
= 112 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 592 711
imp 575 712
all 713
all 714
imp 715 89
all 716
imp 717 89
imp 696 718
imp 355 719
imp 313 720
all 721
all 722
all 723
all 724
+ 367 1
s 629
= 726 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 112
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 169 576
imp 741 89
all 742
imp 743 89
* 168 583
s 745
= 7 746
imp 747 89
all 748
imp 749 89
v n8
* 1 746
+ 752 5
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 750 758
imp 759 89
imp 760 262
imp 744 761
all 762
all 763
imp 764 89
imp 740 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
all 775
all 776
* 168 751
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n9
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 592
imp 575 794
all 795
all 796
= 169 112
imp 798 89
all 799
imp 800 89
= 263 704
imp 802 89
all 803
imp 804 89
imp 805 89
imp 702 806
imp 807 89
imp 808 592
imp 801 809
imp 797 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
* 5 583
s 819
+ 820 1
= 821 269
imp 822 89
all 823
imp 824 89
+ 274 819
= 127 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 825 831
imp 832 89
imp 262 833
imp 744 834
all 835
all 836
imp 740 89
imp 837 838
imp 839 89
imp 840 89
imp 243 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
s 576
= 169 850
imp 851 89
all 852
imp 853 89
imp 854 834
all 855
all 856
* 112 263
s 858
+ 859 1
s 622
* 861 5
s 862
= 860 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 858
= 17 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
imp 876 89
imp 857 877
imp 878 89
imp 879 89
imp 243 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 849 888
all 889
all 890
all 891
imp 849 89
all 893
imp 894 89
all 895
all 896
= 623 112
imp 898 89
all 899
imp 900 89
s 146
+ 902 1
= 903 148
imp 904 89
all 905
imp 906 89
imp 108 907
imp 309 908
imp 901 909
all 910
all 911
all 912
all 913
* 5 576
s 915
+ 916 1
= 917 269
imp 918 89
all 919
imp 920 89
+ 274 915
= 127 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 262 929
imp 247 930
all 931
all 932
= 726 230
imp 934 89
all 935
imp 936 89
+ 235 112
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 945 89
imp 933 946
imp 947 89
imp 948 89
imp 243 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
= 1 51
imp 957 958
all 959
all 960
= 726 863
imp 962 89
all 963
imp 964 89
+ 868 112
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 89
imp 857 974
imp 975 89
imp 976 89
imp 243 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 169 583
imp 986 89
all 987
imp 988 89
* 5 751
s 990
+ 991 1
= 992 269
imp 993 89
all 994
imp 995 89
+ 274 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 262 1004
imp 989 1005
all 1006
all 1007
* 624 5
s 1009
= 726 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 112
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1008 1024
imp 1025 89
imp 1026 89
imp 243 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
* 1 112
= 5 1036
imp 1037 89
imp 1035 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 985 1043
all 1044
all 1045
all 1046
imp 849 313
all 1048
all 1049
imp 313 1050
all 1051
= 70 5
imp 1053 89
all 1054
imp 1055 89
imp 192 108
imp 1056 1057
all 1058
all 1059
= 623 1010
imp 1061 89
all 1062
imp 1063 89
+ 1015 127
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 1072 89
imp 1008 1073
imp 1074 89
imp 1075 89
imp 243 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1035 104
imp 1084 1085
all 1086
all 1087
all 1088
all 1089
* 5 784
s 1091
+ 1092 1
= 1093 269
imp 1094 89
all 1095
imp 1096 89
+ 274 1091
= 127 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 262 1105
imp 744 1106
all 1107
all 1108
imp 1109 838
imp 1110 89
imp 1111 89
imp 243 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
+ 751 576
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 1106
all 1126
all 1127
* 263 112
s 1129
+ 1130 1
+ 576 127
s 1132
* 1133 5
s 1134
= 1131 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 1129
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 1128 1149
imp 1150 89
imp 1151 89
imp 243 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1120 1160
all 1161
all 1162
imp 849 1163
all 1164
all 1165
all 1166
= 169 751
imp 1168 89
all 1169
imp 1170 89
imp 1171 1106
all 1172
all 1173
* 850 5
s 1175
= 623 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 127
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1174 1190
imp 1191 89
imp 1192 89
imp 243 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 989 1106
all 1202
all 1203
imp 1204 1024
imp 1205 89
imp 1206 89
imp 243 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 1056
imp 1201 1216
imp 132 1217
all 1218
all 1219
all 1220
all 1221
all 1222
= 300 263
imp 1224 89
all 1225
imp 1226 89
imp 1215 108
imp 1201 1228
imp 132 1229
imp 1227 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 228 263
imp 1237 89
all 1238
imp 1239 89
imp 1215 186
imp 1201 1241
imp 901 1242
imp 1240 1243
all 1244
all 1245
all 1246
all 1247
all 1248
= 228 112
imp 1250 89
all 1251
imp 1252 89
= 113 51
imp 1254 89
all 1255
imp 1256 89
imp 1257 191
= 5 0
imp 1259 191
imp 744 1005
all 1261
all 1262
imp 1263 838
imp 1264 89
imp 1265 89
imp 243 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
* 5 127
= 726 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 348 1280
imp 1281 89
imp 1282 89
imp 1274 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 309 1288
imp 1253 1289
imp 1290 89
imp 1260 1291
imp 1292 89
imp 1293 89
imp 1258 1294
imp 1295 89
imp 1296 1288
imp 309 1297
imp 1253 1298
all 1299
all 1300
all 1301
+ 263 1
= 1303 51
imp 1304 89
all 1305
imp 1306 89
= 17 0
imp 1307 1308
= 112 0
imp 1310 1308
v n10
* 5 1312
s 1313
+ 1314 1
= 1315 269
imp 1316 89
all 1317
imp 1318 89
+ 274 1313
= 127 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 262 1327
imp 1171 1328
all 1329
all 1330
= 726 1176
imp 1332 89
all 1333
imp 1334 89
+ 1181 112
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1343 89
imp 1331 1344
imp 1345 89
imp 1346 89
imp 243 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
= 8 263
imp 1356 89
all 1357
imp 1358 89
+ 624 1
= 1360 915
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 89
imp 1355 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 428 1373
imp 1240 1374
imp 1375 89
imp 1311 1376
imp 1377 89
imp 1378 89
imp 1309 1379
imp 1380 89
imp 1120 432
imp 443 1382
imp 1381 1383
imp 428 1384
imp 1240 1385
all 1386
all 1387
all 1388
all 1389
all 1390
= 8 0
imp 1392 89
all 1393
imp 1394 89
imp 1395 191
all 1396
imp 1296 191
imp 1257 1398
all 1399
all 1400
all 1401
all 1385
all 1403
all 1404
all 1405
all 1406
= 228 17
imp 1408 89
all 1409
imp 1410 89
= 25 51
imp 1412 89
all 1413
imp 1414 89
imp 1415 191
= 6 17
= 7 127
imp 1418 89
all 1419
imp 1420 89
= 128 264
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1421 1426
imp 1427 89
imp 1428 89
imp 1120 1429
imp 1430 89
imp 1431 89
imp 1417 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1411 1440
imp 1253 1441
imp 1442 89
imp 1416 1443
imp 1444 89
imp 1445 89
imp 1258 1446
imp 1447 89
imp 1448 1440
imp 1411 1449
imp 1253 1450
all 1451
all 1452
all 1453
= 128 51
imp 1455 89
all 1456
imp 1457 89
imp 1458 1308
= 228 127
imp 1460 89
all 1461
imp 1462 89
= 6 127
v n11
* 5 1465
s 1466
+ 1467 1
= 1468 269
imp 1469 89
all 1470
imp 1471 89
+ 274 1466
= 127 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 262 1480
imp 744 1481
all 1482
all 1483
imp 1484 838
imp 1485 89
imp 1486 89
imp 243 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 7 576
imp 1496 89
all 1497
imp 1498 89
+ 576 1
= 1500 819
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 89
imp 1495 1508
imp 1509 89
imp 1510 89
imp 1464 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1463 1519
imp 1240 1520
imp 1521 89
imp 1459 1522
imp 1523 89
imp 1524 89
imp 1309 1525
imp 1526 89
imp 1120 696
imp 117 1528
imp 1527 1529
imp 1240 1530
all 1531
all 1532
all 1533
all 1534
all 1535
= 0 0
imp 1537 191
= 300 0
imp 1539 89
all 1540
imp 1541 89
* 5 112
= 300 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1395 1548
imp 1549 89
imp 1550 89
imp 849 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1542 1556
imp 1411 1557
imp 1558 89
imp 1538 1559
imp 1560 89
imp 1561 89
imp 1416 1562
imp 1563 89
imp 1564 191
all 1565
all 1566
imp 1458 89
hyp
imp 1308 89
imp 219 89
spec 225 1 1569
spec 224 5 1572
imp 1215 89
all 1574
imp 744 1328
all 1576
all 1577
imp 1578 838
imp 1579 89
imp 1580 89
imp 243 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
spec 896 112 1569
spec 1592 5 1593
imp 989 1328
all 1595
all 1596
imp 1597 1024
imp 1598 89
imp 1599 89
imp 243 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1495 89
all 1611
imp 1612 89
spec 896 127 1569
spec 1613 5 1614
spec 181 1 1569
imp 121 186
imp 801 1617
= 726 17
imp 1619 89
all 1620
imp 1621 89
= 726 5
imp 1623 89
all 1624
imp 1625 89
imp 108 1626
imp 1622 1627
all 1628
spec 125 193 1569
spec 1629 5 1630
spec 1618 1 1631
imp 1331 1190
imp 1633 89
imp 1634 89
imp 243 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
= 726 127
imp 1644 89
all 1645
imp 1646 89
= 228 576
imp 1648 89
all 1649
imp 1650 89
= 228 583
imp 1652 89
all 1653
imp 1654 89
= 623 263
imp 1656 89
all 1657
imp 1658 89
imp 1171 1481
all 1660
all 1661
imp 1662 1190
imp 1663 89
imp 1664 89
imp 243 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
= 169 784
imp 1674 89
all 1675
imp 1676 89
imp 1677 1481
all 1678
all 1679
s 583
* 1681 5
s 1682
= 726 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 112
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
imp 1680 1697
imp 1698 89
imp 1699 89
imp 243 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 186
imp 1673 1709
imp 1659 1710
imp 1655 1711
= 228 751
imp 1713 89
all 1714
imp 1715 89
= 1360 576
imp 1717 89
all 1718
imp 1719 89
v n12
* 5 1721
s 1722
+ 1723 1
= 1724 269
imp 1725 89
all 1726
imp 1727 89
+ 274 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 262 1736
imp 1677 1737
all 1738
all 1739
= 623 1683
imp 1741 89
all 1742
imp 1743 89
+ 1688 127
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 1752 89
imp 1740 1753
imp 1754 89
imp 1755 89
imp 243 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
= 169 1312
imp 1765 89
all 1766
imp 1767 89
imp 1768 1737
all 1769
all 1770
s 751
* 1772 5
s 1773
= 726 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 112
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1771 1788
imp 1789 89
imp 1790 89
imp 243 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 186
imp 1764 1800
imp 1720 1801
imp 1716 1802
all 1803
= 228 784
imp 1805 89
all 1806
imp 1807 89
+ 850 1
= 1809 112
imp 1810 89
all 1811
imp 1812 89
v n13
* 5 1814
s 1815
+ 1816 1
= 1817 269
imp 1818 89
all 1819
imp 1820 89
+ 274 1815
= 127 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 262 1829
imp 1768 1830
all 1831
all 1832
= 623 1774
imp 1834 89
all 1835
imp 1836 89
+ 1779 127
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1833 1846
imp 1847 89
imp 1848 89
imp 243 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 989 1830
all 1858
all 1859
imp 1860 1024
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
imp 1871 186
imp 1857 1872
imp 1813 1873
imp 1808 1874
all 1875
all 1876
= 228 1312
imp 1878 89
all 1879
imp 1880 89
v n14
* 5 1882
s 1883
+ 1884 1
= 1885 269
imp 1886 89
all 1887
imp 1888 89
+ 274 1883
= 127 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
imp 262 1897
imp 1171 1898
all 1899
all 1900
imp 1901 1190
imp 1902 89
imp 1903 89
imp 243 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 989 1898
all 1913
all 1914
imp 1915 1024
imp 1916 89
imp 1917 89
imp 243 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 186
imp 1912 1927
imp 901 1928
imp 1881 1929
all 1930
all 1931
all 1932
spec 1248 263 1569
spec 1933 17 1934
spec 1877 112 1935
spec 1804 1 1936
spec 1712 5 1937
= 1500 51
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
+ 583 1
= 1944 5
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
= 7 583
imp 1950 89
all 1951
imp 1952 89
imp 1949 1953
spec 221 263 1569
spec 1954 51 1955
mp 1943 1956 1569
mp 1651 1938 1957
mp 1647 1958 1569
mp 1608 1959 1569
mp 1643 1960 1569
mp 219 1632 1961
= 1303 5
imp 1963 89
all 1964
imp 1965 89
= 25 263
imp 1967 89
all 1968
imp 1969 89
= 113 576
imp 1971 89
all 1972
imp 1973 89
= 1500 5
imp 1975 89
all 1976
imp 1977 89
imp 1978 121
imp 1974 1979
= 128 17
imp 1981 89
all 1982
imp 1983 89
imp 108 696
imp 1984 1985
all 1986
spec 125 5 1569
spec 1987 127 1988
spec 1980 1 1989
= 128 127
imp 1991 89
all 1992
imp 1993 89
imp 1942 1310
= 127 0
imp 1996 1310
= 8 576
imp 1998 89
all 1999
imp 2000 89
= 1809 819
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2001 2006
imp 2007 89
imp 2008 89
imp 1708 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1227 2014
imp 1651 2015
imp 2016 89
imp 1997 2017
imp 2018 89
imp 2019 89
imp 1995 2020
imp 2021 89
= 300 576
imp 2023 89
all 2024
imp 2025 89
= 1944 51
imp 2027 89
all 2028
imp 2029 89
imp 2030 1996
= 263 0
imp 2032 1996
= 8 583
imp 2034 89
all 2035
imp 2036 89
+ 1681 1
= 2038 990
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 1799 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2026 2051
imp 1655 2052
imp 2053 89
imp 2033 2054
imp 2055 89
imp 2056 89
imp 2031 2057
imp 2058 89
= 1303 263
imp 2060 89
all 2061
imp 2062 89
imp 1708 2001
imp 2063 2064
imp 2059 2065
imp 2026 2066
= 300 583
imp 2068 89
all 2069
imp 2070 89
+ 751 1
= 2072 51
imp 2073 89
all 2074
imp 2075 89
imp 2076 2032
= 576 0
imp 2078 2032
= 169 1465
imp 2080 89
all 2081
imp 2082 89
imp 2083 1830
all 2084
all 2085
s 784
* 2087 5
s 2088
= 726 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 112
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
imp 2102 89
imp 2086 2103
imp 2104 89
imp 2105 89
imp 243 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
= 8 751
imp 2115 89
all 2116
imp 2117 89
+ 1772 1
= 2119 1091
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2118 2124
imp 2125 89
imp 2126 89
imp 2114 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2071 2132
imp 1716 2133
imp 2134 89
imp 2079 2135
imp 2136 89
imp 2137 89
imp 2077 2138
imp 2139 89
= 25 576
imp 2141 89
all 2142
imp 2143 89
imp 744 1737
all 2145
all 2146
imp 2147 838
imp 2148 89
imp 2149 89
imp 243 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 2037
imp 2144 2159
imp 2140 2160
imp 2071 2161
all 2162
= 300 751
imp 2164 89
all 2165
imp 2166 89
+ 784 1
= 2168 51
imp 2169 89
all 2170
imp 2171 89
imp 2172 1308
= 583 0
imp 2174 1308
imp 1901 1344
imp 2176 89
imp 2177 89
imp 243 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
= 8 784
imp 2187 89
all 2188
imp 2189 89
+ 2087 1
= 2191 1313
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 2198 89
imp 2186 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2167 2204
imp 1808 2205
imp 2206 89
imp 2175 2207
imp 2208 89
imp 2209 89
imp 2173 2210
imp 2211 89
imp 744 1830
all 2213
all 2214
imp 2215 838
imp 2216 89
imp 2217 89
imp 243 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 2118
imp 443 2227
imp 2212 2228
imp 2167 2229
all 2230
all 2231
+ 1312 1
= 2233 51
imp 2234 89
all 2235
imp 2236 89
imp 2237 1308
v n15
* 5 2239
s 2240
+ 2241 1
= 2242 269
imp 2243 89
all 2244
imp 2245 89
+ 274 2240
= 127 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 262 2254
imp 1171 2255
all 2256
all 2257
imp 2258 1344
imp 2259 89
imp 2260 89
imp 243 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 1360 1466
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 1359 2274
imp 2275 89
imp 2276 89
imp 2269 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 428 2282
imp 1881 2283
imp 2284 89
imp 1311 2285
imp 2286 89
imp 2287 89
imp 2238 2288
imp 2289 89
imp 744 1898
all 2291
all 2292
imp 2293 838
imp 2294 89
imp 2295 89
imp 243 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 432
imp 443 2305
imp 2290 2306
imp 428 2307
all 2308
all 2309
all 2310
spec 1406 263 1569
spec 2311 127 2312
spec 2232 112 2313
spec 2163 112 2314
spec 2067 5 2315
= 0 127
imp 2317 89
= 2 263
imp 2319 89
all 2320
imp 2321 89
= 0 1
imp 2323 89
imp 2324 313
imp 97 2325
spec 210 0 1569
spec 2326 127 2327
spec 97 127 1569
mp 2322 2328 2329
refl 0
law 2331
subst 191 0 127 1569 2332
mp 1996 1569 2333
intro 2334
mp 2318 2330 2335
mp 1227 2316 2336
mp 2022 2337 1569
spec 92 112 1569
mp 1994 2338 2339
mp 1643 2340 1569
mp 1970 1990 2341
= 113 112
imp 2343 89
all 2344
imp 2345 89
imp 1942 1308
= 1944 990
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 1953 2352
imp 2353 89
imp 2354 89
imp 2158 2355
imp 2356 89
imp 2357 89
imp 1464 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 1240 2366
imp 1651 2367
imp 2368 89
imp 1309 2369
imp 2370 89
imp 2371 89
imp 2347 2372
imp 2373 89
imp 2030 1310
= 6 263
= 7 751
imp 2377 89
all 2378
imp 2379 89
= 2072 1091
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2380 2385
imp 2386 89
imp 2387 89
imp 2226 2388
imp 2389 89
imp 2390 89
imp 2376 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 1651 2399
imp 1655 2400
imp 2401 89
imp 1995 2402
imp 2403 89
imp 2404 89
imp 2375 2405
imp 2406 89
imp 1662 1344
imp 2408 89
imp 2409 89
imp 243 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 1978
imp 1994 2419
imp 2407 2420
imp 1655 2421
imp 2076 1996
= 6 576
= 7 784
imp 2425 89
all 2426
imp 2427 89
= 2168 1313
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2428 2433
imp 2434 89
imp 2435 89
imp 2304 2436
imp 2437 89
imp 2438 89
imp 2424 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 1655 2447
imp 1716 2448
imp 2449 89
imp 2031 2450
imp 2451 89
imp 2452 89
imp 2423 2453
imp 2454 89
= 1303 17
imp 2456 89
all 2457
imp 2458 89
imp 2158 1948
imp 2459 2460
imp 2455 2461
imp 1716 2462
all 2463
imp 2076 1308
imp 744 2255
all 2466
all 2467
imp 2468 838
imp 2469 89
imp 2470 89
imp 243 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
= 7 1312
imp 2480 89
all 2481
imp 2482 89
= 2233 1466
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2483 2488
imp 2489 89
imp 2490 89
imp 2479 2491
imp 2492 89
imp 2493 89
imp 1464 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1716 2502
imp 1808 2503
imp 2504 89
imp 2465 2505
imp 2506 89
imp 2507 89
imp 2173 2508
imp 2509 89
= 2072 5
imp 2511 89
all 2512
imp 2513 89
imp 2226 2514
imp 117 2515
imp 2510 2516
imp 1808 2517
all 2518
all 2519
v n16
* 5 2521
s 2522
+ 2523 1
= 2524 269
imp 2525 89
all 2526
imp 2527 89
+ 274 2522
= 127 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 262 2536
imp 744 2537
all 2538
all 2539
imp 2540 838
imp 2541 89
imp 2542 89
imp 243 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
= 1500 1722
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 1499 2556
imp 2557 89
imp 2558 89
imp 2551 2559
imp 2560 89
imp 2561 89
imp 1464 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 1463 2570
imp 1881 2571
imp 2572 89
imp 1459 2573
imp 2574 89
imp 2575 89
imp 2238 2576
imp 2577 89
imp 2304 696
imp 117 2579
imp 2578 2580
imp 1881 2581
all 2582
all 2583
all 2584
spec 1535 263 1569
spec 2585 127 2586
spec 2520 17 2587
spec 2464 17 2588
spec 2422 1 2589
mp 1651 2590 1957
mp 2374 2591 1569
spec 92 17 1569
mp 2346 2592 2593
mp 1608 2594 1569
mp 1966 2342 2595
mp 108 1962 2596
mp 180 1616 2597
mp 89 1569 2598
intro 2599
gen 2600
mp 1610 1615 2601
intro 2602
dne 2603
mp 89 1569 2604
intro 2605
gen 2606
mp 1575 1594 2607
intro 2608
dne 2609
intro 2610
mp 1571 1573 2611
mp 108 1569 2612
intro 2613
= 1 17
imp 1458 1259
imp 1537 1259
= 300 264
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 1395 2622
imp 2623 89
imp 2624 89
imp 1215 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 1542 2630
imp 1463 2631
imp 2632 89
imp 2617 2633
imp 2634 89
imp 2635 89
imp 2616 2636
imp 2637 89
imp 1307 191
= 300 915
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 1395 2644
imp 2645 89
imp 2646 89
imp 1589 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 1542 2652
imp 1240 2653
imp 2654 89
imp 1538 2655
imp 2656 89
imp 2657 89
imp 2639 2658
imp 2659 89
imp 2660 191
spec 1566 112 1569
spec 2661 5 2662
imp 191 1308
= 169 915
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 204 2669
imp 2670 89
imp 2671 89
imp 1355 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 313 2677
imp 1240 2678
imp 2679 89
imp 2664 2680
imp 2681 89
imp 2682 89
imp 1309 2683
imp 2684 89
subst 2685 17 0 1569 1569
mp 2638 2663 2686
refl 5
law 2688
subst 2615 5 0 2687 2689
spec 97 1 1569
subst 204 0 5 2690 2691
mp 108 1569 2692
intro 2693
mp 1570 2614 2694
intro 2695
dne 2696
mp 108 1569 2697
intro 2698
imp 1308 1259
= 623 264
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 432 2705
imp 2706 89
imp 2707 89
imp 1215 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 557 2713
imp 1463 2714
imp 2715 89
imp 2700 2716
imp 2717 89
imp 2718 89
imp 2616 2719
imp 2720 89
imp 1310 191
imp 1589 1368
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 428 2727
imp 1240 2728
imp 2729 89
imp 2722 2730
imp 2731 89
imp 2732 89
imp 2639 2733
imp 2734 89
imp 2735 191
imp 1307 2736
imp 1942 191
= 726 819
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 348 2743
imp 2744 89
imp 2745 89
imp 1495 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 309 2751
imp 1651 2752
imp 2753 89
imp 1260 2754
imp 2755 89
imp 2756 89
imp 2738 2757
imp 2758 89
imp 2759 191
imp 1942 2760
all 2761
spec 1401 112 1569
spec 2762 17 2763
spec 2737 5 2764
mp 1458 2765 1569
mp 2721 2766 1569
subst 2615 5 0 2767 2689
subst 204 0 5 2768 2691
mp 108 1569 2769
intro 2770
mp 1568 2699 2771
intro 2772
dne 2773
intro 2774
intro 2775
gen 2776
gen 2777
gen 2778
gen 2779
intro 2780
mp 1561 1569 1569
intro 2782
intro 2783
mp 1563 1569 2784
intro 2785
dne 2786
mp 1538 1569 1569
intro 2788
intro 2789
mp 1560 2787 2790
intro 2791
dne 2792
mp 1537 2793 2332
intro 2794
gen 2795
gen 2796
mp 1567 2781 2797
intro 2798
imp 1417 2358
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 1240 2807
imp 1651 2808
imp 2809 89
imp 2639 2810
imp 2811 89
imp 2812 89
imp 2738 2813
imp 2814 89
imp 2815 2807
imp 1240 2816
imp 1651 2817
imp 2030 191
= 128 1091
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 1421 2824
imp 2825 89
imp 2826 89
imp 2226 2827
imp 2828 89
imp 2829 89
imp 1417 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 1411 2838
imp 1655 2839
imp 2840 89
imp 1416 2841
imp 2842 89
imp 2843 89
imp 2819 2844
imp 2845 89
imp 2846 2838
imp 1411 2847
imp 1655 2848
all 2849
spec 1453 127 1569
spec 2850 112 2851
spec 2818 17 2852
mp 1240 2853 1569
imp 1966 89
= 7 263
imp 2856 89
all 2857
imp 2858 89
imp 2855 2859
spec 221 112 1569
spec 2860 51 2861
mp 1568 2862 1569
mp 1463 2854 2863
mp 1527 2864 1569
= 1500 112
imp 2866 89
all 2867
imp 2868 89
+ 819 1
= 2870 112
imp 2871 89
all 2872
imp 2873 89
* 17 751
= 1944 2875
imp 2876 89
all 2877
imp 2878 89
+ 2875 1
= 2880 5
imp 2881 89
all 2882
imp 2883 89
imp 2884 1948
imp 2879 2885
= 2072 17
imp 2887 89
all 2888
imp 2889 89
imp 108 2514
imp 2890 2891
all 2892
* 1 576
spec 125 263 1569
spec 2893 2894 2895
spec 2886 17 2896
mp 1504 2897 1569
= 1360 1176
imp 2899 89
all 2900
imp 2901 89
+ 1181 263
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 1662 2911
imp 2912 89
imp 2913 89
imp 243 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 854 1481
all 2923
all 2924
* 112 784
s 2926
+ 2927 1
= 2928 863
imp 2929 89
all 2930
imp 2931 89
+ 868 2926
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 2925 2941
imp 2942 89
imp 2943 89
imp 243 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
= 169 127
imp 2953 89
all 2954
imp 2955 89
= 726 263
imp 2957 89
all 2958
imp 2959 89
= 169 1681
imp 2961 89
all 2962
imp 2963 89
imp 2964 1737
all 2965
all 2966
* 127 1312
s 2968
+ 2969 1
s 624
* 2971 5
s 2972
= 2970 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 2968
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2967 2987
imp 2988 89
imp 2989 89
imp 243 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 1740 1697
imp 2999 89
imp 3000 89
imp 243 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 2884
imp 2998 3010
imp 2960 3011
imp 2167 3012
= 300 784
imp 3014 89
all 3015
imp 3016 89
= 623 576
imp 3018 89
all 3019
imp 3020 89
= 169 1772
imp 3022 89
all 3023
imp 3024 89
imp 3025 1830
all 3026
all 3027
s 850
* 3029 5
s 3030
= 623 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 127
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 243 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 1833 1788
imp 3057 89
imp 3058 89
imp 243 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 108
imp 3056 3068
imp 3021 3069
imp 3017 3070
all 3071
= 300 1312
imp 3073 89
all 3074
imp 3075 89
= 1360 112
imp 3077 89
all 3078
imp 3079 89
= 169 2087
imp 3081 89
all 3082
imp 3083 89
imp 3084 1898
all 3085
all 3086
s 1681
* 3088 5
s 3089
= 623 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 127
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3087 3104
imp 3105 89
imp 3106 89
imp 243 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 1926 108
imp 3115 3116
imp 3080 3117
imp 3076 3118
all 3119
all 3120
= 300 1465
imp 3122 89
all 3123
imp 3124 89
imp 2258 1190
imp 3126 89
imp 3127 89
imp 243 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 989 2255
all 3137
all 3138
imp 3139 1024
imp 3140 89
imp 3141 89
imp 243 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 108
imp 3136 3151
imp 132 3152
imp 3125 3153
all 3154
all 3155
all 3156
spec 1235 576 1569
spec 3157 6 3158
spec 3121 112 3159
spec 3072 2894 3160
spec 3013 17 3161
= 300 227
imp 3163 89
all 3164
imp 3165 89
= 228 5
imp 3167 89
all 3168
imp 3169 89
imp 3170 313
imp 3166 3171
imp 108 313
imp 309 3173
all 3174
spec 125 51 1569
spec 3175 227 3176
spec 3172 576 3177
spec 102 51 1569
mp 3166 3178 3179
mp 1655 3180 1569
mp 2071 3162 3181
= 1 168
refl 6
law 3184
subst 3183 6 127 1569 3185
subst 1359 127 6 3186 1569
mp 2956 3182 3187
imp 989 1737
all 3189
all 3190
imp 3191 1024
imp 3192 89
imp 3193 89
imp 243 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
* 112 1312
s 3203
+ 3204 1
= 3205 2973
imp 3206 89
all 3207
imp 3208 89
+ 2978 3203
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 2967 3218
imp 3219 89
imp 3220 89
imp 243 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3202 3229
imp 854 1830
all 3231
all 3232
* 112 1465
s 3234
+ 3235 1
= 3236 863
imp 3237 89
all 3238
imp 3239 89
+ 868 3234
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3240 3246
imp 3247 89
imp 3248 89
imp 3233 3249
imp 3250 89
imp 3251 89
imp 243 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 2226 3260
all 3261
spec 891 576 1569
spec 3262 5 3263
spec 3230 1 3264
mp 1495 3265 1569
mp 2952 3188 3266
mp 2922 3267 1569
mp 2874 2898 3268
intro 3269
mp 1504 1569 1569
intro 3271
intro 3272
mp 1506 1569 3273
intro 3274
dne 3275
mp 1504 3270 3276
intro 3277
mp 1499 1569 1569
intro 3279
intro 3280
mp 1506 1569 3281
intro 3282
dne 3283
mp 1499 3278 3284
intro 3285
mp 1507 1569 1569
intro 3287
intro 3288
mp 1509 1569 3289
intro 3290
dne 3291
mp 1507 3286 3292
intro 3293
mp 1495 1569 1569
intro 3295
intro 3296
mp 1509 1569 3297
intro 3298
dne 3299
mp 1495 3294 3300
intro 3301
mp 1510 1569 1569
intro 3303
intro 3304
mp 1512 1569 3305
intro 3306
dne 3307
mp 1510 3302 3308
intro 3309
mp 1464 1569 1569
intro 3311
intro 3312
mp 1512 1569 3313
intro 3314
dne 3315
mp 1464 3310 3316
intro 3317
mp 1513 3318 1569
mp 2869 1569 3319
intro 3320
gen 3321
mp 1515 1569 3322
intro 3323
dne 3324
mp 2459 1569 3325
intro 3326
gen 3327
mp 1518 2865 3328
intro 3329
dne 3330
mp 696 1569 3331
intro 3332
imp 313 1966
imp 1307 3334
= 1500 17
imp 3336 89
all 3337
imp 3338 89
imp 108 1978
imp 3339 3340
all 3341
spec 125 112 1569
spec 3342 51 3343
spec 3335 1 3344
mp 1458 3345 1569
imp 1608 313
imp 1495 313
all 3348
spec 1051 127 1569
spec 3172 127 3177
mp 3166 3351 3179
mp 1240 3352 1569
mp 1227 3350 3353
spec 3349 5 3354
spec 3347 1 3355
mp 1120 3356 1569
mp 313 3346 3357
mp 696 1569 3358
intro 3359
mp 1568 3333 3360
intro 3361
dne 3362
intro 3363
intro 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
gen 3370
gen 3371
mp 1536 2799 3372
intro 3373
mp 1445 1569 1569
intro 3375
intro 3376
mp 1447 1569 3377
intro 3378
dne 3379
mp 1442 1569 1569
intro 3381
intro 3382
mp 1444 3380 3383
intro 3384
dne 3385
mp 1253 3386 1569
mp 1411 3387 1569
intro 3388
intro 3389
intro 3390
gen 3391
gen 3392
gen 3393
mp 1454 3374 3394
intro 3395
imp 1307 89
= 113 127
imp 3398 89
all 3399
imp 3400 89
imp 1608 1359
imp 3401 3402
imp 2022 3403
imp 1227 3404
imp 1651 3405
imp 1495 2001
imp 1970 3407
imp 2059 3408
imp 2026 3409
imp 1655 3410
all 3411
imp 2078 1308
imp 1171 1830
all 3414
all 3415
imp 3416 1344
imp 3417 89
imp 3418 89
imp 243 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 2127
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 2071 3432
imp 1716 3433
imp 3434 89
imp 3413 3435
imp 3436 89
imp 3437 89
imp 2465 3438
imp 3439 89
imp 443 2159
imp 3440 3441
imp 2071 3442
imp 1716 3443
all 3444
all 3445
= 1360 1313
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 1359 3451
imp 3452 89
imp 3453 89
imp 2186 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 428 3459
imp 1808 3460
imp 3461 89
imp 1311 3462
imp 3463 89
imp 3464 89
imp 2173 3465
imp 3466 89
imp 2226 432
imp 443 3468
imp 3467 3469
imp 428 3470
imp 1808 3471
all 3472
all 3473
all 3474
spec 1390 127 1569
spec 3475 112 3476
spec 3446 17 3477
spec 3412 5 3478
spec 3406 1 3479
imp 1978 89
imp 3481 1499
spec 221 127 1569
spec 3482 51 3483
mp 3397 3484 1569
mp 1240 3480 3485
mp 428 3486 1569
mp 1381 3487 1569
mp 443 3488 1569
mp 1120 3489 1569
mp 432 1569 3490
intro 3491
= 1 5
imp 247 1106
all 3494
all 3495
imp 3496 946
imp 3497 89
imp 3498 89
imp 243 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 247 1328
all 3508
all 3509
imp 3510 946
imp 3511 89
imp 3512 89
imp 243 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 958
spec 960 127 1569
spec 3522 1 3523
imp 575 1328
all 3525
all 3526
* 367 5
s 3528
= 623 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 127
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
imp 3527 3543
imp 3544 89
imp 3545 89
imp 243 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
= 25 0
imp 3555 89
all 3556
imp 3557 89
spec 1396 5 1569
imp 1996 191
imp 1495 2009
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 1227 3565
imp 1651 3566
imp 3567 89
imp 3560 3568
imp 3569 89
imp 3570 89
imp 2738 3571
imp 3572 89
imp 3573 191
imp 1942 3574
= 726 990
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 348 3580
imp 3581 89
imp 3582 89
imp 2158 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 309 3588
imp 1655 3589
imp 3590 89
imp 1260 3591
imp 3592 89
imp 3593 89
imp 2819 3594
imp 3595 89
imp 3596 191
imp 2030 3597
all 3598
spec 1401 127 1569
spec 3599 112 3600
spec 3575 17 3601
mp 1307 3602 1569
mp 1381 3603 1569
subst 121 17 0 3604 1569
mp 3558 3559 3605
subst 3554 5 0 3606 1569
mp 3507 3524 3607
refl 1
law 3609
subst 3493 1 51 3608 3610
subst 1359 51 1 3611 1569
mp 432 1569 3612
intro 3613
mp 3397 3492 3614
intro 3615
dne 3616
intro 3617
intro 3618
intro 3619
intro 3620
gen 3621
gen 3622
gen 3623
gen 3624
gen 3625
mp 1407 3396 3626
intro 3627
mp 1258 1569 1569
intro 3629
intro 3630
mp 1295 1569 3631
intro 3632
dne 3633
mp 1257 3634 1569
intro 3635
intro 3636
gen 3637
gen 3638
gen 3639
mp 1402 3628 3640
intro 3641
spec 214 1 1569
spec 213 0 3643
mp 1395 3644 1569
mp 97 3645 2691
intro 3646
gen 3647
mp 1397 3642 3648
intro 3649
imp 3573 3565
imp 1227 3651
imp 1651 3652
imp 3596 3588
imp 309 3654
imp 1655 3655
all 3656
spec 1301 127 1569
spec 3657 112 3658
spec 3653 17 3659
mp 1240 3660 1569
mp 428 3661 1569
mp 1381 3662 1569
spec 1987 1 1988
spec 123 127 3664
imp 1597 1073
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
= 128 263
imp 3677 89
all 3678
imp 3679 89
imp 1708 121
imp 2922 3681
imp 3680 3682
imp 2071 3683
= 1303 576
imp 3685 89
all 3686
imp 3687 89
imp 1799 108
imp 1764 3689
imp 3688 3690
imp 2167 3691
all 3692
imp 1871 108
imp 1857 3694
imp 2869 3695
imp 3017 3696
all 3697
all 3698
imp 1912 3116
imp 132 3700
imp 3076 3701
all 3702
all 3703
all 3704
spec 1235 263 1569
spec 3705 17 3706
spec 3699 112 3707
spec 3693 5 3708
spec 3684 1 3709
spec 3172 263 3177
mp 3166 3711 3179
mp 1651 3712 1569
mp 2026 3710 3713
mp 3401 3714 1569
mp 3676 3715 1569
mp 1355 3716 1569
mp 108 3665 3717
mp 1359 3718 1569
intro 3719
mp 1364 1569 1569
intro 3721
intro 3722
mp 1366 1569 3723
intro 3724
dne 3725
mp 1364 3720 3726
intro 3727
mp 1359 1569 1569
intro 3729
intro 3730
mp 1366 1569 3731
intro 3732
dne 3733
mp 1359 3728 3734
intro 3735
mp 1367 1569 1569
intro 3737
intro 3738
mp 1369 1569 3739
intro 3740
dne 3741
mp 1367 3736 3742
intro 3743
mp 1355 1569 1569
intro 3745
intro 3746
mp 1369 1569 3747
intro 3748
dne 3749
mp 1355 3744 3750
intro 3751
mp 1370 3752 1569
mp 1970 1569 3753
intro 3754
gen 3755
mp 1372 3663 3756
intro 3757
dne 3758
intro 3759
intro 3760
intro 3761
intro 3762
intro 3763
gen 3764
gen 3765
gen 3766
gen 3767
gen 3768
mp 1391 3650 3769
intro 3770
mp 1293 1569 1569
intro 3772
intro 3773
mp 1295 1569 3774
intro 3775
dne 3776
mp 1290 1569 1569
intro 3778
intro 3779
mp 1292 3777 3780
intro 3781
dne 3782
mp 1253 3783 1569
mp 309 3784 1569
intro 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
mp 1302 3771 3791
intro 3792
* 17 263
+ 3794 1
= 3795 5
imp 3796 89
all 3797
imp 3798 89
= 169 3794
imp 3800 89
all 3801
imp 3802 89
* 112 576
= 726 3804
imp 3805 89
all 3806
imp 3807 89
+ 3804 1
= 3809 5
imp 3810 89
all 3811
imp 3812 89
imp 3813 1626
imp 3808 3814
= 623 17
imp 3816 89
all 3817
imp 3818 89
= 623 5
imp 3820 89
all 3821
imp 3822 89
imp 108 3823
imp 3819 3824
all 3825
spec 125 6 1569
spec 3826 1275 3827
spec 3815 1 3828
* 51 17
s 3830
+ 3831 1
= 3832 3794
imp 3833 89
all 3834
imp 3835 89
= 169 3831
imp 3837 89
all 3838
imp 3839 89
* 51 112
s 3841
= 726 3842
imp 3843 89
all 3844
imp 3845 89
+ 3842 1
= 3847 5
imp 3848 89
all 3849
imp 3850 89
imp 3851 1626
imp 3846 3852
spec 3826 230 3827
spec 3853 1275 3854
= 6 230
= 168 1
imp 3857 1626
spec 110 6 1569
spec 3858 230 3859
+ 51 5
= 1 3831
= 3831 1
+ 5 51
= 25 42
spec 15 5 1569
spec 3865 51 3866
+ 17 51
= 1 3868
= 3868 1
+ 5 0
s 3871
+ 17 0
s 3873
= 3874 193
add0 5
law 3876
refl 3872
law 3878
subst 3875 3871 5 3877 3879
addS 5 0
law 3881
subst 3870 3872 6 3880 3882
refl 3864
law 3884
subst 3869 3864 6 3883 3885
= 3831 193
spec 56 5 1569
refl 230
law 3889
subst 3887 229 5 3888 3890
subst 3863 6 3864 3886 3891
subst 3863 3864 3861 3867 3892
subst 3862 230 3861 3893 3890
subst 3857 3864 3861 3867 3886
subst 3857 3861 230 3894 3895
mp 3856 3860 3896
mp 3840 3855 3897
* 263 17
+ 3899 1
= 3900 3794
imp 3901 89
all 3902
imp 3903 89
= 3832 3899
imp 3905 89
all 3906
imp 3907 89
* 576 112
= 3847 3909
imp 3910 89
all 3911
imp 3912 89
+ 3909 1
= 3914 5
imp 3915 89
all 3916
imp 3917 89
imp 3918 3851
imp 3913 3919
* 51 127
s 3921
+ 3922 1
= 3923 17
imp 3924 89
all 3925
imp 3926 89
= 3923 5
imp 3928 89
all 3929
imp 3930 89
imp 108 3931
imp 3927 3932
all 3933
* 127 5
spec 125 230 1569
spec 3934 3935 3936
spec 3920 1275 3937
= 25 17
imp 3939 89
all 3940
imp 3941 89
* 576 5
= 3847 3943
imp 3944 89
all 3945
imp 3946 89
imp 121 3947
imp 557 3948
imp 1651 3949
* 583 5
= 3832 3951
imp 3952 89
all 3953
imp 3954 89
imp 108 3955
imp 309 3956
imp 1655 3957
all 3958
= 3832 148
imp 3960 89
all 3961
imp 3962 89
imp 108 3963
imp 309 3964
imp 1253 3965
all 3966
all 3967
spec 913 51 1569
spec 3968 127 3969
spec 3959 5 3970
spec 3950 5 3971
mp 1240 3972 1569
imp 1677 1328
all 3974
all 3975
imp 3976 1697
imp 3977 89
imp 3978 89
imp 243 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 313
spec 3349 112 3354
spec 3988 5 3989
mp 1201 3990 1569
mp 309 3973 3991
spec 92 5 1569
mp 3942 3992 3993
mp 3908 3938 3994
= 3935 1275
= 3899 1
imp 3997 3918
spec 110 3935 1569
spec 3998 1275 3999
* 263 1
* 1 263
= 4001 4002
spec 66 127 1569
spec 4003 5 4004
mp 3996 4000 4005
mp 3904 3995 4006
mp 3836 3898 4007
mp 3803 3829 4008
imp 3025 1106
all 4010
all 4011
* 127 583
s 4013
+ 4014 1
= 4015 3031
imp 4016 89
all 4017
imp 4018 89
+ 3036 4013
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
imp 4027 89
imp 4012 4028
imp 4029 89
imp 4030 89
imp 243 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
= 1360 127
imp 4040 89
all 4041
imp 4042 89
imp 3084 1328
all 4044
all 4045
* 263 751
s 4047
+ 4048 1
= 4049 3090
imp 4050 89
all 4051
imp 4052 89
+ 3095 4047
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 4046 4062
imp 4063 89
imp 4064 89
imp 243 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 1355 3813
imp 4073 4074
imp 4043 4075
imp 2026 4076
= 1809 263
imp 4078 89
all 4079
imp 4080 89
s 1312
= 169 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 1481
all 4087
all 4088
s 1772
* 4090 5
s 4091
= 623 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 127
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 89
imp 4089 4106
imp 4107 89
imp 4108 89
imp 243 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 1708 108
imp 4117 4118
imp 4081 4119
imp 2071 4120
all 4121
= 2038 112
imp 4123 89
all 4124
imp 4125 89
s 1465
= 169 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 1737
all 4132
all 4133
s 2087
* 4135 5
s 4136
= 623 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 127
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4134 4151
imp 4152 89
imp 4153 89
imp 243 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3202 108
imp 4162 4163
imp 4126 4164
imp 2167 4165
all 4166
all 4167
imp 3416 1190
imp 4169 89
imp 4170 89
imp 243 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 3694
imp 132 4180
imp 3017 4181
all 4182
all 4183
all 4184
spec 1235 127 1569
spec 4185 367 4186
spec 4168 17 4187
spec 4122 1275 4188
spec 4077 1 4189
mp 1227 4190 3353
mp 901 4191 1569
* 112 751
s 4193
+ 4194 1
= 4195 3090
imp 4196 89
all 4197
imp 4198 89
+ 3095 4193
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4199 4205
imp 4206 89
imp 4207 89
imp 4046 4208
imp 4209 89
imp 4210 89
imp 243 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 3987 4219
imp 1495 2952
all 4221
spec 891 127 1569
spec 4222 112 4223
spec 4220 5 4224
mp 1201 4225 1569
mp 4039 4192 4226
mp 1215 4227 1569
mp 3799 4009 4228
intro 4229
intro 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
gen 4237
mp 1249 3793 4238
intro 4239
= 322 5
imp 4241 89
all 4242
imp 4243 89
imp 192 121
imp 4244 4245
spec 1059 5 1569
spec 4246 1 4247
= 1303 127
imp 4249 89
all 4250
imp 4251 89
= 1360 1683
imp 4253 89
all 4254
imp 4255 89
+ 1688 263
= 17 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4256 4262
imp 4263 89
imp 4264 89
imp 3976 4265
imp 4266 89
imp 4267 89
imp 243 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 1355 4244
imp 4276 4277
imp 4252 4278
= 1500 263
imp 4280 89
all 4281
imp 4282 89
imp 1768 1481
all 4284
all 4285
imp 4286 1846
imp 4287 89
imp 4288 89
imp 243 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 1708 1056
imp 4297 4298
imp 4283 4299
all 4300
= 1944 112
imp 4302 89
all 4303
imp 4304 89
imp 2083 1737
all 4306
all 4307
= 623 2089
imp 4309 89
all 4310
imp 4311 89
+ 2094 127
= 17 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4312 4318
imp 4319 89
imp 4320 89
imp 4308 4321
imp 4322 89
imp 4323 89
imp 243 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 3202 1056
imp 4332 4333
imp 4305 4334
all 4335
all 4336
imp 1871 1056
imp 4179 4338
imp 132 4339
all 4340
all 4341
all 4342
spec 1222 127 1569
spec 4343 112 4344
spec 4337 17 4345
spec 4301 5 4346
spec 4279 1 4347
mp 132 4348 1569
mp 1201 4349 1569
mp 1215 4350 1569
mp 1056 4248 4351
imp 313 2324
spec 189 0 1569
spec 4353 1 4354
imp 1355 313
mp 1227 3350 1569
spec 3349 17 4357
spec 4356 1 4358
mp 1215 4359 1569
mp 313 4355 4360
subst 3493 1 0 1569 3610
mp 2323 4361 4362
intro 4363
mp 192 4352 4364
intro 4365
intro 4366
intro 4367
intro 4368
gen 4369
gen 4370
gen 4371
gen 4372
gen 4373
mp 1236 4240 4374
intro 4375
imp 2158 89
all 4377
imp 4378 89
spec 896 263 1569
spec 4379 1 4380
* 127 1
= 4382 112
imp 4383 89
all 4384
imp 4385 89
= 4001 5
imp 4387 89
all 4388
imp 4389 89
imp 1680 4265
imp 4391 89
imp 4392 89
imp 243 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
s 3909
+ 4402 1
= 4403 1683
imp 4404 89
all 4405
imp 4406 89
+ 1688 3909
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4415 89
imp 1680 4416
imp 4417 89
imp 4418 89
imp 243 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
* 583 127
s 4428
+ 4429 1
= 4430 1774
imp 4431 89
all 4432
imp 4433 89
+ 1779 4428
= 17 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
imp 4442 89
imp 1771 4443
imp 4444 89
imp 4445 89
imp 243 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
= 3935 1
imp 1799 4455
imp 4454 4456
imp 2086 4321
imp 4458 89
imp 4459 89
imp 243 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 2114 104
imp 4468 4469
all 4470
imp 1915 1073
imp 4472 89
imp 4473 89
imp 243 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 1926 104
imp 4482 4483
all 4484
all 4485
spec 1089 576 1569
spec 4486 127 4487
spec 4471 322 4488
spec 4457 17 4489
imp 575 1737
all 4491
all 4492
= 4430 3529
imp 4494 89
all 4495
imp 4496 89
+ 3534 4428
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 89
imp 4493 4506
imp 4507 89
imp 4508 89
imp 243 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
+ 1465 583
= 169 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 1737
all 4523
all 4524
* 583 112
s 4526
+ 4527 1
+ 784 263
s 4529
* 4530 5
s 4531
= 4528 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 4526
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
imp 4545 89
imp 4525 4546
imp 4547 89
imp 4548 89
imp 243 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 3202 4557
+ 1721 576
= 169 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 1830
all 4564
all 4565
* 751 112
s 4567
+ 4568 1
+ 1312 127
s 4570
* 4571 5
s 4572
= 4569 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 4567
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
imp 4586 89
imp 4566 4587
imp 4588 89
imp 4589 89
imp 243 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 2226 4598
all 4599
= 1809 1774
imp 4601 89
all 4602
imp 4603 89
+ 1779 576
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 4286 4613
imp 4614 89
imp 4615 89
imp 243 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4308 2103
imp 4625 89
imp 4626 89
imp 243 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
+ 1814 576
= 169 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 1898
all 4641
all 4642
+ 1465 127
s 4644
* 4645 5
s 4646
= 1131 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 1129
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
imp 4660 89
imp 4643 4661
imp 4662 89
imp 4663 89
imp 243 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 2304 4672
all 4673
all 4674
imp 4635 4675
imp 1125 2255
all 4677
all 4678
imp 4679 1149
imp 4680 89
imp 4681 89
imp 243 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 2479 4690
all 4691
all 4692
imp 2226 4693
all 4694
spec 1166 576 1569
spec 4695 263 4696
spec 4676 112 4697
mp 4624 4698 1569
spec 4600 5 4699
spec 4558 1 4700
mp 1495 4701 1569
subst 4517 539 127 1569 4702
mp 4427 4490 4703
mp 4401 4704 1569
= 322 322
= 4382 3935
imp 4707 89
spec 4708 1 1569
refl 322
law 4710
mp 4706 4709 4711
intro 4712
subst 4390 322 17 4705 4713
mp 4386 1569 4714
intro 4715
gen 4716
mp 1612 4381 4717
intro 4718
dne 4719
mp 326 1569 4720
intro 4721
gen 4722
mp 131 1569 4723
intro 4724
dne 4725
intro 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
gen 4733
mp 1223 4376 4734
intro 4735
imp 854 1106
all 4737
all 4738
imp 4739 974
imp 4740 89
imp 4741 89
imp 243 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
+ 751 850
= 169 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 1106
all 4756
all 4757
+ 576 622
s 4759
* 4760 5
s 4761
= 1131 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 1129
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4758 4776
imp 4777 89
imp 4778 89
imp 243 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4750 4787
all 4788
imp 1162 4789
all 4790
imp 247 1005
all 4792
all 4793
imp 4794 946
imp 4795 89
imp 4796 89
imp 243 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
+ 583 0
= 169 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 1005
all 4811
all 4812
* 127 112
s 4814
+ 4815 1
+ 263 0
s 4817
* 4818 5
s 4819
= 4816 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 4814
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
imp 4833 89
imp 4813 4834
imp 4835 89
imp 4836 89
imp 243 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4805 4845
all 4846
ind 1162
+ 751 0
= 169 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 1106
all 4854
all 4855
+ 576 0
s 4857
* 4858 5
s 4859
= 726 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 112
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
imp 4873 89
imp 4856 4874
imp 4875 89
imp 4876 89
imp 243 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
= 1 69
= 70 17
imp 3507 958
spec 960 112 1569
spec 4888 1 4889
mp 4805 4890 1569
subst 3493 1 51 4891 3610
spec 53 5 1569
subst 4887 51 1 4892 4893
refl 59
law 4895
subst 4886 59 5 4894 4896
imp 575 1106
all 4898
all 4899
= 1360 3529
imp 4901 89
all 4902
imp 4903 89
+ 3534 263
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4904 4910
imp 4911 89
imp 4912 89
imp 4900 4913
imp 4914 89
imp 4915 89
imp 243 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
+ 112 0
= 1 4925
add0 17
law 4927
refl 3873
law 4929
subst 4926 3873 17 4928 4930
subst 4924 17 3873 4931 1569
subst 4885 5 59 4897 4932
intro 4933
gen 4934
mp 4847 4848 4935
= 5 4002
imp 4937 89
imp 1608 4938
imp 4939 89
imp 4940 89
all 4941
imp 2964 1328
all 4943
all 4944
= 726 2973
imp 4946 89
all 4947
imp 4948 89
+ 2978 112
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
imp 4957 89
imp 4945 4958
imp 4959 89
imp 4960 89
imp 243 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
= 5 2894
imp 4970 89
imp 2418 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4969 4976
imp 2925 974
imp 4978 89
imp 4979 89
imp 243 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
* 1 583
= 5 4989
imp 4990 89
imp 3202 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4988 4996
all 4997
spec 1046 127 1569
spec 4998 5 4999
spec 4977 1 5000
mp 4750 5001 1569
+ 784 1681
= 169 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 1328
all 5008
all 5009
* 576 127
s 5011
+ 5012 1
+ 583 624
s 5014
* 5015 5
s 5016
= 5013 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 5011
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
imp 5030 89
imp 5010 5031
imp 5032 89
imp 5033 89
imp 243 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
+ 1312 1772
= 169 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 1481
all 5048
all 5049
s 4751
* 5051 5
s 5052
= 726 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 112
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5066 89
imp 5050 5067
imp 5068 89
imp 5069 89
imp 243 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
* 322 263
* 3935 576
= 5080 1
* 112 4002
* 127 915
= 5083 4382
subst 2615 5 4002 1569 2689
refl 5082
law 5086
subst 5084 4002 5 5085 5087
* 1 858
= 1 5083
= 5083 1
* 1036 263
* 1275 1
* 5 4382
= 5093 5094
spec 86 1 1569
spec 85 112 5096
spec 5095 263 5097
= 5080 2894
* 1 127
= 4382 5100
spec 66 112 1569
spec 5101 1 5102
refl 5079
law 5104
subst 5099 322 1036 5103 5105
= 1 5080
* 3935 1
* 127 59
= 5108 5109
* 263 5
* 5111 1
* 263 59
= 5112 5113
all 5114
spec 86 112 1569
spec 5115 1 5116
spec 5110 263 5117
subst 5107 5079 5082 5118 5105
subst 5091 5079 5092 5106 5119
subst 5091 5092 5089 5098 5120
subst 5090 5082 5089 5121 5087
subst 5081 5092 5089 5098 5106
subst 5081 5089 5082 5122 5123
subst 5081 5082 148 5088 5124
imp 575 1481
all 5126
all 5127
* 4428 784
s 5129
+ 5130 1
= 5131 3529
imp 5132 89
all 5133
imp 5134 89
+ 3534 5129
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 5128 5144
imp 5145 89
imp 5146 89
imp 243 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
s 133
+ 127 168
+ 263 112
s 5158
= 5159 1
+ 17 127
+ 51 5161
+ 263 367
= 1 5163
= 5163 1
+ 51 17
+ 127 5166
+ 51 112
+ 263 5168
= 5169 1
+ 51 133
+ 51 5158
= 5172 300
+ 1 263
= 1303 5174
spec 15 127 1569
spec 5175 17 5176
refl 5171
law 5178
subst 5173 133 5161 5177 5179
+ 263 300
+ 51 1303
= 5181 5182
+ 576 8
+ 5 1500
= 5184 5185
all 5186
spec 34 127 1569
spec 5187 51 5188
spec 5183 17 5189
subst 5170 5171 5162 5180 5190
= 5163 1303
= 367 1
+ 1 112
= 113 5194
spec 15 17 1569
spec 5195 51 5196
+ 112 51
= 1 5198
= 5198 1
s 4925
= 5201 193
refl 3874
law 5203
subst 5202 3873 17 4928 5204
addS 17 0
law 5206
subst 5200 3874 168 5205 5207
refl 3868
law 5209
subst 5199 3868 168 5208 5210
subst 5193 3868 5166 5197 5211
refl 5157
law 5213
subst 5192 168 5166 5212 5214
subst 5165 5167 5162 5191 5215
subst 5164 5157 5162 5216 5214
+ 5161 51
+ 112 263
+ 5219 51
= 5220 1
+ 51 127
+ 17 5222
+ 112 300
+ 51 113
= 5224 5225
+ 127 8
+ 5 128
= 5227 5228
all 5229
spec 34 17 1569
spec 5230 51 5231
spec 5226 127 5232
+ 127 51
+ 17 5234
+ 263 51
+ 112 5236
= 5237 113
spec 5175 51 5176
refl 5235
law 5240
subst 5238 5234 5222 5239 5241
+ 5219 1
+ 112 1303
= 5243 5244
+ 127 5
+ 5246 1
= 5247 5227
all 5248
spec 23 17 1569
spec 5249 127 5250
spec 5245 51 5251
subst 5221 5235 5223 5242 5252
subst 5221 5223 5162 5233 5253
s 5161
= 1 5220
+ 5161 0
s 5257
+ 5219 0
s 5259
= 5260 193
add0 5161
law 5262
refl 5258
law 5264
subst 5261 5257 5161 5263 5265
addS 5161 0
law 5267
subst 5221 5258 5255 5266 5268
refl 5218
law 5270
subst 5256 5218 5255 5269 5271
= 5159 193
refl 5156
law 5274
subst 5273 133 5161 5177 5275
subst 5160 5255 5218 5272 5276
subst 5160 5218 5162 5254 5277
subst 5160 5162 5157 5217 5278
+ 784 583
= 169 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 1328
all 5285
all 5286
+ 583 263
s 5288
* 5289 5
s 5290
= 4403 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 3909
= 17 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
imp 5304 89
imp 5287 5305
imp 5306 89
imp 5307 89
imp 243 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
+ 1312 751
= 169 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 1481
all 5322
all 5323
s 1121
* 5325 5
s 5326
= 726 5327
imp 5328 89
all 5329
imp 5330 89
* 1 5327
+ 5332 112
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
imp 5340 89
imp 5324 5341
imp 5342 89
imp 5343 89
imp 243 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
s 5317
= 169 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 1481
all 5358
all 5359
s 5325
* 5361 5
s 5362
= 2928 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 2926
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
imp 5376 89
imp 5360 5377
imp 5378 89
imp 5379 89
imp 243 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5352 5388
imp 854 1737
all 5390
all 5391
= 3205 863
imp 5393 89
all 5394
imp 5395 89
+ 868 3203
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5404 89
imp 5392 5405
imp 5406 89
imp 5407 89
imp 243 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 2158 5416
all 5417
spec 891 263 1569
spec 5418 133 5419
spec 5389 322 5420
= 4528 5327
imp 5422 89
all 5423
imp 5424 89
+ 5332 4526
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 5324 5434
imp 5435 89
imp 5436 89
imp 243 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 2418 5445
spec 5446 1 1569
mp 1608 5447 1569
mp 5316 5421 5448
subst 5155 5156 5157 5279 5449
subst 5078 5079 148 5125 5450
intro 5451
mp 4937 1569 1569
intro 5453
intro 5454
mp 4939 1569 5455
intro 5456
dne 5457
mp 4937 5452 5458
intro 5459
mp 1608 1569 1569
intro 5461
intro 5462
mp 4939 1569 5463
intro 5464
dne 5465
mp 1608 5460 5466
intro 5467
mp 4940 5468 1569
mp 5042 1569 5469
intro 5470
gen 5471
mp 4942 5002 5472
intro 5473
dne 5474
intro 5475
gen 5476
intro 5477
gen 5478
mp 4791 4936 5479
intro 5480
gen 5481
gen 5482
gen 5483
mp 1167 4736 5484
intro 5485
imp 2964 1005
all 5487
all 5488
= 623 2973
imp 5490 89
all 5491
imp 5492 89
+ 2978 127
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 5489 5502
imp 5503 89
imp 5504 89
imp 243 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5489 4958
imp 5514 89
imp 5515 89
imp 243 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 104
imp 5513 5525
all 5526
all 5527
imp 1088 5528
all 5529
imp 247 834
all 5531
all 5532
= 623 230
imp 5534 89
all 5535
imp 5536 89
+ 235 127
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 89
imp 5533 5546
imp 5547 89
imp 5548 89
imp 243 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5533 946
imp 5558 89
imp 5559 89
imp 243 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 104
imp 5557 5569
all 5570
all 5571
ind 1088
= 17 1
imp 4805 958
spec 960 17 1569
spec 5575 1 5576
mp 5568 5577 1569
subst 3493 1 51 5578 3610
spec 5575 5 5576
mp 5557 5580 1569
subst 5574 51 1 5579 5581
intro 5582
intro 5583
gen 5584
gen 5585
mp 5572 5573 5586
imp 1174 1344
imp 5588 89
imp 5589 89
imp 243 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 17 5100
imp 5599 89
imp 5598 5600
imp 5601 89
imp 5602 89
all 5603
= 726 3031
imp 5605 89
all 5606
imp 5607 89
+ 3036 112
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 89
imp 4012 5617
imp 5618 89
imp 5619 89
imp 243 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 3987 4938
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5628 5633
imp 854 1328
all 5635
all 5636
imp 5637 974
imp 5638 89
imp 5639 89
imp 243 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 989 1481
all 5649
all 5650
imp 5651 1024
imp 5652 89
imp 5653 89
imp 243 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 4971
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5648 5667
all 5668
spec 1046 112 1569
spec 5669 17 5670
spec 5634 5 5671
mp 5513 5672 1569
= 17 4002
imp 5674 89
imp 3987 5675
imp 5676 89
imp 5677 89
all 5678
imp 4012 3045
imp 5680 89
imp 5681 89
imp 243 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
= 726 3090
imp 5691 89
all 5692
imp 5693 89
+ 3095 112
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5694 5700
imp 5701 89
imp 5702 89
imp 4046 5703
imp 5704 89
imp 5705 89
imp 243 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 4286 1788
imp 5715 89
imp 5716 89
imp 243 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 4971
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5714 5730
spec 4998 112 4999
spec 5731 5 5732
mp 5690 5733 1569
= 112 17
= 127 1
* 17 576
= 5737 1
= 1 112
mp 5674 1569 1569
intro 5740
intro 5741
mp 5676 1569 5742
intro 5743
dne 5744
refl 17
law 5746
subst 5739 17 4002 5745 5747
= 5737 2894
imp 3976 1753
imp 5750 89
imp 5751 89
imp 243 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
= 1360 1774
imp 5761 89
all 5762
imp 5763 89
+ 1779 263
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
imp 5772 89
imp 4286 5773
imp 5774 89
imp 5775 89
imp 243 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5725 5574
imp 5784 5785
imp 4635 104
imp 4332 5787
all 5788
spec 5789 5 1569
spec 5786 1 5790
= 112 264
imp 5792 89
imp 5760 5793
mp 5760 1569 1569
intro 5795
intro 5796
mp 5794 1569 5797
intro 5798
dne 5799
mp 5760 5791 5800
mp 3987 1569 1569
intro 5802
intro 5803
mp 5676 1569 5804
intro 5805
dne 5806
mp 3987 5801 5807
refl 264
law 5809
subst 5749 5 1 5808 5810
subst 5738 4002 17 5748 5811
mp 5792 1569 1569
intro 5813
intro 5814
mp 5794 1569 5815
intro 5816
dne 5817
subst 5736 264 17 5812 5818
mp 5735 1569 5819
intro 5820
gen 5821
mp 5679 5734 5822
intro 5823
dne 5824
mp 37 1569 5825
intro 5826
gen 5827
mp 5604 5673 5828
intro 5829
dne 5830
intro 5831
intro 5832
gen 5833
gen 5834
intro 5835
gen 5836
mp 5530 5587 5837
gen 5838
mp 1090 5486 5839
intro 5840
+ 148 1
= 5842 17
imp 5843 89
all 5844
imp 5845 89
= 113 148
imp 5847 89
all 5848
imp 5849 89
= 128 146
imp 5851 89
all 5852
imp 5853 89
= 147 5
imp 5855 89
all 5856
imp 5857 89
imp 5858 696
imp 5854 5859
imp 108 1966
imp 2459 5861
all 5862
spec 125 17 1569
spec 5863 70 5864
spec 5860 5 5865
= 128 3935
imp 5867 89
all 5868
imp 5869 89
imp 313 5870
spec 343 17 1569
spec 5871 1 5872
spec 2326 1 2327
mp 97 5874 2691
subst 191 0 1 1569 2332
mp 191 1569 5876
intro 5877
mp 2324 5875 5878
mp 313 5873 5879
mp 5850 5866 5880
= 148 1
imp 5882 5858
spec 110 70 1569
spec 5883 5 5884
mp 1053 5885 1569
mp 5846 5881 5886
intro 5887
* 17 0
mul0 17
law 5890
= 148 322
refl 70
law 5893
subst 5892 1 0 1569 5894
subst 5882 5889 0 5891 5895
= 1 148
subst 5897 70 5 1569 5894
subst 5574 70 0 5896 5898
mp 1259 1569 5899
intro 5900
mp 192 5888 5901
mp 117 1569 5902
intro 5903
gen 5904
mp 1055 1569 5905
intro 5906
dne 5907
intro 5908
intro 5909
gen 5910
gen 5911
mp 1060 5841 5912
intro 5913
imp 985 313
all 5915
imp 1049 5916
all 5917
imp 957 313
all 5919
ind 1049
imp 5568 958
spec 960 5 1569
spec 5922 1 5923
mp 957 5924 1569
subst 3493 1 51 5925 3610
spec 92 51 1569
subst 313 51 1 5926 5927
intro 5928
gen 5929
mp 5920 5921 5930
= 5 5100
imp 5932 89
imp 5598 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5524 5938
imp 4942 89
imp 4750 5940
all 5941
spec 1046 17 1569
spec 5942 5 5943
spec 5939 1 5944
mp 985 5945 1569
mp 1037 1569 1569
intro 5947
intro 5948
mp 1039 1569 5949
intro 5950
dne 5951
subst 2615 5 1036 5952 2689
spec 320 1 1569
spec 319 112 5954
imp 5598 313
spec 5956 1 1569
mp 1035 1569 1569
intro 5958
intro 5959
mp 1039 1569 5960
intro 5961
dne 5962
mp 1035 5957 5963
mp 313 5955 5964
mp 428 5965 1569
subst 313 1036 5 5953 5966
mp 309 1569 5967
intro 5968
gen 5969
mp 1042 5946 5970
intro 5971
dne 5972
intro 5973
gen 5974
intro 5975
gen 5976
mp 5918 5931 5977
intro 5978
gen 5979
mp 1052 5914 5980
intro 5981
imp 5604 89
= 112 4002
imp 5984 89
imp 3987 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
* 624 17
s 5991
= 7 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 5
= 112 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 89
all 6006
= 263 255
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 253 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
all 6017
spec 404 5 1569
spec 6018 1 6019
spec 402 112 6020
= 127 2894
imp 6022 89
imp 5725 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
spec 6026 1 1569
= 127 236
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 234 6034
imp 6035 89
= 576 255
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 253 6041
imp 6042 89
= 576 1098
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 1097 6048
imp 6049 89
imp 6043 6050
imp 1171 6051
all 6052
all 6053
= 169 1176
imp 6055 89
all 6056
imp 6057 89
+ 1181 17
= 127 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 6066 89
imp 6054 6067
imp 6068 89
imp 6069 89
imp 6036 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
spec 3985 17 1569
= 228 3831
imp 6077 89
all 6078
imp 6079 89
* 1 3831
+ 6081 51
= 112 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
* 267 127
s 6090
= 992 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 990
= 263 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
imp 808 6104
imp 989 6105
all 6106
all 6107
imp 6108 6006
imp 6109 89
imp 6110 89
imp 6089 6111
imp 6112 89
spec 6073 5 1569
mp 6089 1569 1569
= 726 1772
imp 6116 89
all 6117
imp 6118 89
= 7 448
imp 6120 89
all 6121
imp 6122 89
* 1 448
+ 6124 5
= 576 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
s 367
* 6133 263
s 6134
= 1093 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 1091
= 576 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6132 6148
imp 6119 6149
* 267 576
s 6151
= 1315 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 1313
= 583 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 592 6165
imp 3084 6166
all 6167
spec 6168 5 1569
spec 6150 1 6169
= 1944 1681
imp 6171 89
all 6172
imp 6173 89
= 726 751
imp 6175 89
all 6176
imp 6177 89
imp 2514 1626
imp 6178 6179
spec 3826 576 3827
spec 6180 850 6181
mp 989 6182 1569
spec 102 576 1569
mp 6174 6183 6184
mp 2964 6170 6185
mp 808 6186 1569
intro 6187
intro 6188
gen 6189
gen 6190
mp 6108 1569 6191
mp 6005 6192 1569
intro 6193
mp 6110 6115 6194
intro 6195
mp 6113 6114 6196
intro 6197
mp 6075 6076 6198
intro 6199
mp 3987 1569 6200
* 2971 17
s 6202
= 917 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 915
= 112 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
= 623 6203
imp 6217 89
all 6218
imp 6219 89
+ 6208 127
= 112 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
* 3029 112
s 6229
= 1360 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 263
= 127 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
= 7 6230
imp 6244 89
all 6245
imp 6246 89
+ 6235 5
= 127 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 5736
imp 6243 6256
* 3088 127
s 6258
= 169 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 17
= 263 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
= 7 6259
imp 6273 89
all 6274
imp 6275 89
+ 6264 5
= 263 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
imp 6284 104
imp 6272 6285
all 6286
= 169 448
imp 6288 89
all 6289
imp 6290 89
+ 6124 17
= 576 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6291 6297
imp 6298 89
imp 6132 104
imp 6299 6300
all 6301
all 6302
= 583 526
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 524 6308
imp 6309 89
= 583 678
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 677 6315
imp 6316 89
imp 6317 104
imp 6310 6318
all 6319
all 6320
all 6321
spec 691 17 1569
spec 6322 5 6323
spec 6303 622 6324
spec 6287 112 6325
spec 6257 4002 6326
mp 6228 6327 1569
= 1360 624
imp 6329 89
all 6330
imp 6331 89
= 1809 850
imp 6333 89
all 6334
imp 6335 89
* 850 112
s 6337
= 7 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 5
= 127 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
= 821 6230
imp 6352 89
all 6353
imp 6354 89
+ 6235 819
= 127 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6351 6363
imp 6336 6364
imp 2964 6105
all 6366
spec 6367 127 1569
spec 6365 1 6368
spec 92 622 1569
mp 6332 6369 6370
mp 6005 6371 1569
mp 6216 6328 6372
mp 5984 6201 6373
intro 6374
mp 5987 6029 6375
intro 6376
mp 6028 1569 6377
intro 6378
gen 6379
mp 6007 6021 6380
intro 6381
dne 6382
intro 6383
mp 973 1569 1569
intro 6385
intro 6386
mp 975 1569 6387
intro 6388
dne 6389
mp 973 6384 6390
intro 6391
mp 857 1569 1569
intro 6393
intro 6394
mp 975 1569 6395
intro 6396
dne 6397
mp 857 6392 6398
intro 6399
mp 976 1569 1569
intro 6401
intro 6402
mp 978 1569 6403
intro 6404
dne 6405
mp 976 6400 6406
intro 6407
mp 243 1569 1569
intro 6409
intro 6410
mp 978 1569 6411
intro 6412
dne 6413
mp 243 6408 6414
intro 6415
mp 979 6416 1569
mp 5990 1569 6417
intro 6418
gen 6419
mp 981 1569 6420
intro 6421
dne 6422
mp 5983 1569 6423
intro 6424
gen 6425
mp 984 1569 6426
intro 6427
dne 6428
intro 6429
gen 6430
gen 6431
gen 6432
mp 1047 5982 6433
intro 6434
= 5 51
= 17 51
= 623 3831
imp 6438 89
all 6439
imp 6440 89
+ 6081 127
= 112 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
= 7 3831
imp 6450 89
all 6451
imp 6452 89
+ 6081 5
= 112 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
= 112 1
imp 6461 6462
imp 6449 6463
= 169 3842
imp 6465 89
all 6466
imp 6467 89
* 1 3842
+ 6469 17
= 127 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
= 7 3842
imp 6478 89
all 6479
imp 6480 89
+ 6469 5
= 127 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
imp 6489 104
imp 6477 6490
all 6491
= 576 526
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 524 6497
imp 6498 89
= 576 678
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 677 6504
imp 6505 89
imp 6506 104
imp 6499 6507
all 6508
all 6509
all 6510
spec 691 5 1569
spec 6511 1 6512
spec 689 0 6513
spec 6492 17 6514
spec 6464 51 6515
mp 945 6516 1569
mp 243 6517 1569
intro 6518
mp 945 1569 1569
intro 6520
intro 6521
mp 947 1569 6522
intro 6523
dne 6524
mp 945 6519 6525
intro 6526
mp 933 1569 1569
intro 6528
intro 6529
mp 947 1569 6530
intro 6531
dne 6532
mp 933 6527 6533
intro 6534
mp 948 1569 1569
intro 6536
intro 6537
mp 950 1569 6538
intro 6539
dne 6540
mp 948 6535 6541
intro 6542
mp 950 1569 6411
intro 6544
dne 6545
mp 243 6543 6546
intro 6547
mp 951 6548 1569
mp 6437 1569 6549
intro 6550
gen 6551
mp 953 1569 6552
intro 6553
dne 6554
mp 6436 1569 6555
intro 6556
gen 6557
mp 956 1569 6558
intro 6559
dne 6560
intro 6561
gen 6562
gen 6563
mp 961 6435 6564
intro 6565
* 622 17
+ 6567 1
= 6568 148
imp 6569 89
all 6570
imp 6571 89
= 903 6567
imp 6573 89
all 6574
imp 6575 89
* 624 112
= 1131 6577
imp 6578 89
all 6579
imp 6580 89
+ 6577 1
= 6582 5
imp 6583 89
all 6584
imp 6585 89
= 1131 5
imp 6587 89
all 6588
imp 6589 89
imp 6586 6590
imp 6581 6591
= 5013 17
imp 6593 89
all 6594
imp 6595 89
= 5013 5
imp 6597 89
all 6598
imp 6599 89
imp 108 6600
imp 6596 6601
all 6602
s 148
spec 125 6604 1569
spec 6603 3528 6605
spec 6592 70 6606
+ 146 51
+ 6608 1
= 6609 6567
imp 6610 89
all 6611
imp 6612 89
= 903 6608
imp 6614 89
all 6615
imp 6616 89
+ 1129 51
= 1131 6618
imp 6619 89
all 6620
imp 6621 89
+ 6618 1
= 6623 5
imp 6624 89
all 6625
imp 6626 89
imp 6627 6590
imp 6622 6628
+ 148 51
spec 6603 6630 6605
spec 6629 3528 6631
= 6604 6630
= 902 1
imp 6634 6590
spec 110 6604 1569
spec 6635 6630 6636
+ 51 1543
= 1 6608
= 6608 1
+ 1543 51
* 17 127
+ 6642 1
+ 1 6642
= 6643 6644
spec 15 1543 1569
spec 6645 51 6646
+ 1 51
= 6608 6648
spec 5101 5 5102
refl 6630
law 6651
subst 6649 148 1543 6650 6652
subst 6640 6641 6638 6647 6653
subst 6639 6630 6638 6654 6652
s 1543
+ 6642 51
= 1 6657
= 6657 1
+ 1543 0
s 6660
+ 6642 0
s 6662
= 6663 193
add0 1543
law 6665
refl 6661
law 6667
subst 6664 6660 1543 6666 6668
addS 1543 0
law 6670
subst 6659 6661 6656 6669 6671
refl 6641
law 6673
subst 6658 6641 6656 6672 6674
= 902 193
refl 6604
law 6677
subst 6676 148 1543 6650 6678
subst 6634 6656 6641 6675 6679
subst 6634 6641 6638 6647 6680
subst 6634 6638 6630 6655 6681
mp 6633 6637 6682
mp 6617 6632 6683
+ 146 17
+ 6685 1
= 6686 6567
imp 6687 89
all 6688
imp 6689 89
= 6609 6685
imp 6691 89
all 6692
imp 6693 89
+ 1129 112
= 6623 6695
imp 6696 89
all 6697
imp 6698 89
+ 6695 1
= 6700 5
imp 6701 89
all 6702
imp 6703 89
imp 6704 6627
imp 6699 6705
+ 5011 51
+ 6707 1
= 6708 17
imp 6709 89
all 6710
imp 6711 89
= 6708 5
imp 6713 89
all 6714
imp 6715 89
imp 108 6716
imp 6712 6717
all 6718
+ 148 5
spec 125 6630 1569
spec 6719 6720 6721
spec 6706 3528 6722
= 147 146
imp 6724 89
all 6725
imp 6726 89
+ 1129 1
= 6728 1129
imp 6729 89
all 6730
imp 6731 89
+ 1129 5
= 6623 6733
imp 6734 89
all 6735
imp 6736 89
imp 313 6737
imp 6732 6738
+ 5011 1
= 6740 5011
imp 6741 89
all 6742
imp 6743 89
+ 5011 17
+ 6745 1
+ 5011 5
= 6746 6747
imp 6748 89
all 6749
imp 6750 89
imp 108 6751
imp 6744 6752
all 6753
* 583 263
+ 6755 1
= 6756 112
imp 6757 89
all 6758
imp 6759 89
+ 6755 17
+ 6761 1
= 6762 135
imp 6763 89
all 6764
imp 6765 89
imp 108 6766
imp 6760 6767
all 6768
all 6769
spec 144 148 1569
spec 6770 148 6771
spec 6754 51 6772
spec 6739 5 6773
spec 92 148 1569
mp 6727 6774 6775
mp 309 6776 1569
mp 6694 6723 6777
= 6720 3528
= 6685 1
imp 6780 6704
spec 110 6720 1569
spec 6781 3528 6782
+ 5 1543
= 1 6567
= 6567 1
* 5168 5
* 5222 17
= 6788 1
+ 229 148
+ 3830 146
= 6791 1
+ 5 148
+ 17 146
= 6794 25
refl 6793
law 6796
subst 6795 148 1543 6650 6797
+ 1 146
= 6791 6799
refl 6790
law 6801
subst 6800 229 5 3888 6802
subst 6792 6793 6784 6798 6803
* 5222 1
+ 55 4382
= 6805 6806
* 3861 1
+ 55 59
= 6808 6809
all 6810
spec 80 51 1569
spec 6811 112 6812
spec 6807 5 6813
subst 6789 6790 6784 6804 6814
* 1 17
= 6567 6816
= 622 1
+ 1 127
= 128 6819
spec 15 112 1569
spec 6820 51 6821
= 1 5234
= 5234 1
+ 127 0
s 6825
= 6826 193
add0 112
law 6828
refl 5201
law 6830
subst 6827 4925 112 6829 6831
addS 112 0
law 6833
subst 6824 5201 367 6832 6834
refl 5198
law 6836
subst 6823 5198 367 6835 6837
subst 6818 5198 5168 6822 6838
refl 3528
law 6840
subst 6817 367 5168 6839 6841
subst 6786 6787 6784 6815 6842
subst 6785 3528 6784 6843 6841
+ 1543 5
spec 6645 5 6646
= 6685 42
refl 6720
law 6848
subst 6847 148 1543 6650 6849
subst 6780 6845 6784 6846 6850
subst 6780 6784 3528 6844 6851
mp 6779 6783 6852
mp 6690 6778 6853
mp 6613 6684 6854
mp 6576 6607 6855
= 6582 3935
imp 6857 89
all 6858
imp 6859 89
imp 121 6860
imp 4043 6861
* 850 17
+ 6863 1
= 6864 5111
imp 6865 89
all 6866
imp 6867 89
imp 108 6868
imp 4081 6869
all 6870
* 1681 17
+ 6872 1
= 6873 148
imp 6874 89
all 6875
imp 6876 89
imp 108 6877
imp 4126 6878
all 6879
all 6880
spec 157 367 1569
spec 6881 17 6882
spec 6871 5 6883
spec 6862 1 6884
mp 901 6885 1569
mp 108 6886 1569
mp 6572 6856 6887
intro 6888
intro 6889
intro 6890
gen 6891
gen 6892
gen 6893
gen 6894
mp 914 6566 6895
intro 6896
imp 985 89
all 6898
imp 6899 89
imp 895 6900
all 6901
imp 957 89
all 6903
imp 6904 89
ind 895
spec 6903 51 1569
spec 298 1 1569
mp 298 6907 6908
intro 6909
mp 6905 6906 6910
imp 5524 89
all 6912
imp 6913 89
spec 6912 6816 1569
s 3804
+ 6916 1
= 6917 2973
imp 6918 89
all 6919
imp 6920 89
+ 2978 3804
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 5489 6930
imp 6931 89
imp 6932 89
imp 243 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 1035 6941
* 112 583
s 6943
+ 6944 1
= 6945 863
imp 6946 89
all 6947
imp 6948 89
+ 868 6943
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 89
imp 4739 6958
imp 6959 89
imp 6960 89
imp 243 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 1120 6969
all 6970
spec 891 17 1569
spec 6971 5 6972
spec 6942 1 6973
mp 849 6974 1569
mp 888 6915 6975
intro 6976
mp 6914 1569 6977
intro 6978
gen 6979
mp 894 1569 6980
intro 6981
dne 6982
intro 6983
gen 6984
mp 6902 6911 6985
gen 6986
mp 897 6897 6987
intro 6988
* 127 576
s 6990
+ 6991 1
= 6992 2973
imp 6993 89
all 6994
imp 6995 89
+ 2978 6990
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 7004 89
imp 5489 7005
imp 7006 89
imp 7007 89
imp 243 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
* 263 583
s 7017
+ 7018 1
= 7019 3031
imp 7020 89
all 7021
imp 7022 89
+ 3036 7017
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
imp 4012 7032
imp 7033 89
imp 7034 89
imp 243 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
= 7 445
imp 7044 89
all 7045
imp 7046 89
* 1 445
+ 7048 5
= 576 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
imp 7056 262
imp 3025 7057
all 7058
all 7059
imp 7060 89
imp 7031 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 592 262
imp 3084 7069
all 7070
all 7071
imp 7072 89
imp 5702 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
= 784 753
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 750 7086
imp 7087 89
imp 7088 262
imp 744 7089
all 7090
all 7091
imp 7092 89
imp 740 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
all 7101
all 7102
spec 776 5 1569
spec 7103 1 7104
spec 774 367 7105
spec 7081 6642 7106
* 576 751
s 7108
+ 7109 1
= 7110 3090
imp 7111 89
all 7112
imp 7113 89
+ 3095 7108
= 17 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7114 7120
imp 7121 89
imp 7122 89
imp 4046 7123
imp 7124 89
imp 7125 89
imp 243 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
* 583 784
s 7135
+ 7136 1
= 7137 4092
imp 7138 89
all 7139
imp 7140 89
+ 4097 7135
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 89
imp 4089 7150
imp 7151 89
imp 7152 89
imp 243 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 112 236
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 234 7166
imp 7167 89
= 263 1320
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 1319 7173
imp 7174 89
imp 6014 7175
imp 3084 7176
all 7177
all 7178
= 112 7115
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7114 7184
imp 7185 89
imp 7186 89
imp 7179 7187
imp 7188 89
imp 7189 89
imp 7168 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
spec 7159 5 1569
spec 7193 1 1569
= 228 3842
imp 7198 89
all 7199
imp 7200 89
+ 6469 51
= 127 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
= 300 850
imp 7210 89
all 7211
imp 7212 89
= 300 1681
imp 7214 89
all 7215
imp 7216 89
= 7 3922
imp 7218 89
all 7219
imp 7220 89
* 1 3922
+ 7222 5
= 263 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
imp 7230 6461
imp 7217 7231
spec 7059 0 1569
spec 7232 51 7233
spec 304 263 1569
mp 7213 7234 7235
mp 7209 7236 1569
mp 243 1569 7237
= 5 583
imp 7239 89
* 267 263
s 7241
= 1093 7242
imp 7243 89
all 7244
imp 7245 89
* 1 7242
+ 7247 1091
= 576 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
+ 267 1
= 7256 1772
imp 7257 89
all 7258
imp 7259 89
+ 6133 1
= 7261 2087
imp 7262 89
all 7263
imp 7264 89
* 6133 576
s 7266
= 7 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 5
= 583 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
* 6133 127
s 7281
= 7 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 5
= 263 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
imp 7280 7295
imp 7265 7296
* 1 751
imp 760 7056
imp 4086 7299
all 7300
spec 7301 6 1569
spec 7297 7298 7302
= 7261 6
imp 7304 89
all 7305
imp 7306 89
imp 1626 7307
spec 175 6 1569
spec 7308 583 7309
mp 1171 7310 1569
mp 7260 7303 7311
= 726 784
imp 7313 89
all 7314
imp 7315 89
* 367 576
s 7317
= 7 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 5
= 583 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
= 1315 7267
imp 7332 89
all 7333
imp 7334 89
+ 7272 1313
= 583 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7331 7343
imp 7316 7344
* 267 583
s 7346
= 1468 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 1466
= 751 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
imp 760 7360
imp 1768 7361
all 7362
spec 7363 5 1569
spec 7345 1 7364
mp 1171 7365 1569
all 7301
imp 4131 794
all 7368
all 7369
= 726 2087
imp 7371 89
all 7372
imp 7373 89
imp 685 7331
imp 7374 7375
imp 7370 7376
s 1721
= 169 7378
imp 7379 89
all 7380
imp 7381 89
* 168 784
s 7383
= 7 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 5
= 1312 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
imp 7397 760
imp 7382 7398
all 7399
all 7400
imp 7056 760
imp 4086 7402
imp 7401 7403
all 7404
* 168 1312
s 7406
= 7 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 5
= 1465 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 793
imp 575 7421
all 7422
all 7423
imp 592 793
imp 801 7425
imp 7424 7426
all 7427
all 7428
* 168 1465
s 7430
= 7 7431
imp 7432 89
all 7433
imp 7434 89
* 1 7431
+ 7436 5
= 1721 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7435 7442
imp 7443 89
= 1312 585
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 582 7449
imp 7450 89
imp 7444 7451
imp 575 7452
all 7453
all 7454
= 751 704
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 702 7460
imp 7461 89
imp 7462 7397
imp 801 7463
imp 7455 7464
all 7465
all 7466
all 7467
* 168 1721
s 7469
= 7 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 5
= 1814 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
imp 7483 592
imp 575 7484
all 7485
all 7486
imp 808 7420
imp 801 7488
imp 7487 7489
all 7490
all 7491
all 7492
all 7493
= 1882 786
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 783 7499
imp 7500 89
imp 7501 592
imp 575 7502
all 7503
all 7504
= 1721 585
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 582 7510
imp 7511 89
imp 808 7512
imp 801 7513
imp 7505 7514
all 7515
all 7516
all 7517
all 7518
all 7519
spec 817 263 1569
spec 7520 127 7521
spec 7494 112 7522
spec 7468 17 7523
spec 7429 1681 7524
spec 7405 5 7525
spec 7377 1 7526
mp 7367 7527 1569
mp 3025 7528 1569
mp 262 7529 1569
mp 7056 7366 7530
mp 7255 7312 7531
intro 7532
= 25 751
imp 7534 89
all 7535
imp 7536 89
imp 5574 89
imp 7538 1626
imp 121 7539
spec 210 5 1569
spec 7540 583 7541
= 726 6
imp 7543 89
all 7544
imp 7545 89
imp 7546 121
spec 336 5 1569
spec 7547 583 7548
mp 3025 7549 1569
mp 7537 7542 7550
mp 7240 7551 1569
mp 1171 7533 7552
mp 1105 1569 7553
intro 7554
* 17 1312
s 7556
+ 7557 1
s 6
* 7559 127
s 7560
= 7558 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 7556
= 263 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
subst 2615 5 583 1569 2689
* 4135 127
s 7576
= 1315 7577
imp 7578 89
all 7579
imp 7580 89
* 1 7577
+ 7582 1313
= 263 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7581 7588
imp 7589 89
* 1772 112
s 7591
= 7 7592
imp 7593 89
all 7594
imp 7595 89
* 1 7592
+ 7597 5
= 127 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7596 7603
imp 7604 89
= 2038 7592
imp 7606 89
all 7607
imp 7608 89
+ 7597 583
= 127 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7609 7615
imp 7616 89
* 2087 127
s 7618
= 2119 7619
imp 7620 89
all 7621
imp 7622 89
* 1 7619
+ 7624 751
= 263 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7623 7630
imp 7631 89
= 7 7619
imp 7633 89
all 7634
imp 7635 89
+ 7624 5
= 263 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
= 583 1
imp 7644 7645
imp 7632 7646
* 4082 263
s 7648
= 169 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 17
= 576 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
= 7 7649
imp 7663 89
all 7664
imp 7665 89
+ 7654 5
= 576 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 104
imp 7662 7675
all 7676
= 169 7318
imp 7678 89
all 7679
imp 7680 89
+ 7323 17
= 583 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 7331 104
imp 7689 7690
all 7691
all 7692
= 751 526
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 524 7698
imp 7699 89
= 751 678
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 677 7705
imp 7706 89
imp 7707 104
imp 7700 7708
all 7709
all 7710
all 7711
spec 691 112 1569
spec 7712 17 7713
spec 7693 583 7714
spec 7677 576 7715
spec 7647 1 7716
* 1772 263
s 7718
= 2038 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 583
= 576 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
= 2119 1772
imp 7733 89
all 7734
imp 7735 89
= 2191 2087
imp 7737 89
all 7738
imp 7739 89
* 2087 576
s 7741
= 7 7742
imp 7743 89
all 7744
imp 7745 89
* 1 7742
+ 7747 5
= 583 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7746 7753
imp 7754 89
imp 7755 7644
imp 7740 7756
spec 7301 583 1569
spec 7757 576 7758
spec 92 1681 1569
mp 7736 7759 7760
mp 7732 7761 1569
mp 7617 7717 7762
= 169 489
imp 7764 89
all 7765
imp 7766 89
* 1 489
+ 7768 17
= 263 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7767 7774
imp 7775 89
subst 7776 5 583 1569 1569
mp 7605 7763 7777
subst 7590 576 1 7778 1569
subst 7574 583 5 7575 7779
mp 1105 1569 7780
intro 7781
mp 7240 7555 7782
intro 7783
dne 7784
intro 7785
intro 7786
gen 7787
gen 7788
mp 4012 1569 7789
mp 7031 7790 1569
intro 7791
mp 7034 7238 7792
intro 7793
mp 7037 7197 7794
intro 7795
mp 7195 7196 7796
intro 7797
intro 7798
mp 7060 1569 1569
intro 7800
intro 7801
mp 7062 1569 7802
intro 7803
dne 7804
mp 7060 7799 7805
intro 7806
mp 7031 1569 1569
intro 7808
intro 7809
mp 7062 1569 7810
intro 7811
dne 7812
mp 7031 7807 7813
intro 7814
mp 7063 7815 1569
mp 7161 1569 7816
intro 7817
gen 7818
mp 7065 1569 7819
intro 7820
dne 7821
mp 7134 1569 7822
intro 7823
gen 7824
mp 7068 7107 7825
intro 7826
dne 7827
intro 7828
mp 740 1569 1569
intro 7830
intro 7831
mp 839 1569 7832
intro 7833
dne 7834
mp 740 7829 7835
intro 7836
mp 837 1569 1569
intro 7838
intro 7839
mp 839 1569 7840
intro 7841
dne 7842
mp 837 7837 7843
intro 7844
mp 840 1569 1569
intro 7846
intro 7847
mp 842 1569 7848
intro 7849
dne 7850
mp 840 7845 7851
intro 7852
mp 842 1569 6411
intro 7854
dne 7855
mp 243 7853 7856
intro 7857
mp 843 7858 1569
mp 7043 1569 7859
intro 7860
gen 7861
mp 845 1569 7862
intro 7863
dne 7864
mp 7016 1569 7865
intro 7866
gen 7867
mp 848 1569 7868
intro 7869
dne 7870
intro 7871
gen 7872
gen 7873
gen 7874
mp 892 6989 7875
intro 7876
* 367 583
s 7878
= 7 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 5
= 751 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 89
all 7893
imp 793 89
all 7895
imp 7896 89
= 1312 255
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 253 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
all 7907
spec 404 576 1569
spec 7908 263 7909
spec 7897 5 7910
= 169 7879
imp 7912 89
all 7913
imp 7914 89
+ 7884 17
= 751 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
* 622 751
s 7924
= 7 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 5
= 784 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
* 622 576
s 7939
= 169 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 17
= 583 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
= 7 7940
imp 7954 89
all 7955
imp 7956 89
+ 7945 5
= 583 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 104
imp 7953 7966
* 624 583
s 7968
= 169 7969
imp 7970 89
all 7971
imp 7972 89
* 1 7969
+ 7974 17
= 751 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7973 7980
imp 7981 89
= 7 7969
imp 7983 89
all 7984
imp 7985 89
+ 7974 5
= 751 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7986 7992
imp 7993 89
imp 7994 104
imp 7982 7995
all 7996
* 367 751
s 7998
= 169 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 17
= 784 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
= 7 7999
imp 8013 89
all 8014
imp 8015 89
+ 8004 5
= 784 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 104
imp 8012 8025
all 8026
all 8027
= 1312 526
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 524 8033
imp 8034 89
= 1312 678
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 677 8040
imp 8041 89
imp 8042 104
imp 8035 8043
all 8044
all 8045
all 8046
spec 691 263 1569
spec 8047 127 8048
spec 8028 17 8049
spec 7997 1 8050
spec 7967 5 8051
imp 7938 7965
imp 1659 8053
imp 744 7398
all 8055
spec 8056 17 1569
spec 8054 1 8057
mp 1647 8058 1569
mp 7892 8059 1569
mp 6132 8052 8060
mp 6299 8061 1569
subst 7938 1 5 8062 1569
mp 7923 1569 8063
intro 8064
gen 8065
mp 7894 7911 8066
intro 8067
dne 8068
intro 8069
intro 8070
intro 8071
gen 8072
gen 8073
gen 8074
gen 8075
gen 8076
gen 8077
gen 8078
mp 818 7877 8079
intro 8080
imp 432 352
imp 313 8082
all 8083
+ 263 17
+ 8085 1
= 8086 5
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
imp 8093 89
imp 313 8094
imp 8095 89
imp 8096 89
all 8097
+ 576 112
+ 8099 1
= 8100 5
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 355 8105
imp 8106 89
imp 8107 89
imp 313 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
spec 365 113 1569
spec 8113 5 8114
imp 793 262
imp 989 8116
all 8117
all 8118
imp 8119 89
imp 1072 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 760 711
imp 744 8129
all 8130
all 8131
imp 8132 89
all 8133
imp 1359 352
imp 313 8135
all 8136
imp 793 711
imp 989 8138
all 8139
all 8140
imp 8141 89
all 8142
imp 8143 89
imp 1978 8144
imp 8137 8145
imp 313 8146
imp 7397 711
imp 575 8148
all 8149
all 8150
imp 8151 89
all 8152
imp 8153 89
imp 1948 8154
imp 355 8155
imp 313 8156
all 8157
= 1465 585
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 582 8163
imp 8164 89
imp 8165 711
imp 575 8166
all 8167
all 8168
imp 8169 89
all 8170
imp 8171 89
imp 2514 8172
imp 355 8173
imp 313 8174
all 8175
all 8176
spec 724 127 1569
spec 8177 112 8178
spec 8158 17 8179
spec 8147 1 8180
mp 313 8181 1569
mp 8084 8182 1569
= 1303 8085
imp 8184 89
all 8185
imp 8186 89
= 1500 8099
imp 8188 89
all 8189
imp 8190 89
imp 8104 1978
imp 8191 8192
= 1944 17
imp 8194 89
all 8195
imp 8196 89
imp 108 1948
imp 8197 8198
all 8199
spec 125 127 1569
spec 8200 5246 8201
spec 8193 1 8202
= 5246 5246
spec 8185 5 1569
refl 5246
law 8206
mp 8204 8205 8207
intro 8208
mp 8187 8203 8209
mp 8090 8210 1569
mp 1966 8183 8211
imp 7397 262
imp 1171 8213
all 8214
all 8215
imp 8216 89
imp 2910 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
s 6577
= 623 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 127
= 5 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
= 127 7049
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 7047 8244
imp 8245 89
= 112 7049
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 7047 8251
imp 8252 89
imp 8246 8253
imp 989 8254
all 8255
all 8256
imp 8257 89
imp 8239 8258
imp 8259 89
imp 8260 89
all 8261
imp 1359 480
imp 313 8263
all 8264
imp 2001 561
imp 313 8266
all 8267
* 850 127
s 8269
= 169 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 17
= 5 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
= 263 585
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 582 8288
imp 8289 89
imp 8290 599
imp 1171 8291
all 8292
all 8293
imp 8294 89
imp 8283 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 348 8300
imp 8268 8301
imp 557 8302
imp 348 436
imp 313 8304
all 8305
= 5 6292
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 6291 8311
imp 8312 89
= 576 753
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 750 8318
imp 8319 89
= 112 753
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 750 8325
imp 8326 89
imp 8320 8327
imp 575 8328
all 8329
all 8330
imp 8331 89
imp 8313 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 432 8337
imp 8306 8338
imp 428 8339
all 8340
spec 615 1 1569
spec 614 5 8342
spec 8341 112 8343
spec 8303 17 8344
mp 309 8345 1569
mp 8265 8346 1569
= 8100 17
imp 8348 89
all 8349
imp 8350 89
= 113 8099
imp 8352 89
all 8353
imp 8354 89
+ 583 127
= 128 8356
imp 8357 89
all 8358
imp 8359 89
+ 8356 1
= 8361 5
imp 8362 89
all 8363
imp 8364 89
imp 8365 696
imp 8360 8366
spec 5863 8085 5864
spec 8367 5 8368
+ 17 263
= 8370 8085
spec 8353 263 1569
spec 5195 263 5196
mp 8371 8372 8373
intro 8374
mp 8355 8369 8375
mp 8351 8376 1569
mp 117 8347 8377
= 1809 1683
imp 8379 89
all 8380
imp 8381 89
+ 1688 576
= 17 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8382 8388
imp 8389 89
imp 7420 262
imp 1677 8391
all 8392
all 8393
imp 8394 89
imp 8390 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
spec 8401 1 1569
imp 793 8253
imp 989 8405
all 8406
all 8407
imp 8408 89
imp 8239 8409
imp 8410 89
spec 8220 17 1569
mp 8239 1569 1569
= 263 7324
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 7322 8418
imp 8419 89
= 127 7324
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 7322 8425
imp 8426 89
imp 8420 8427
imp 6178 8428
= 263 753
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 750 8434
imp 8435 89
imp 8320 8436
imp 1677 8437
all 8438
spec 8439 5 1569
spec 8429 1 8440
mp 989 8441 1569
* 367 784
s 8443
= 7 8444
imp 8445 89
all 8446
imp 8447 89
* 1 8444
+ 8449 5
= 1312 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
imp 8457 8420
imp 6178 8458
imp 7420 8320
imp 1677 8460
all 8461
spec 8462 5 1569
spec 8459 1 8463
mp 989 8464 1569
mp 793 8465 1569
mp 8246 8442 8466
intro 8467
intro 8468
gen 8469
gen 8470
mp 8408 8413 8471
intro 8472
mp 8411 8412 8473
intro 8474
mp 8222 8404 8475
intro 8476
intro 8477
mp 8257 1569 1569
intro 8479
intro 8480
mp 8259 1569 8481
intro 8482
dne 8483
mp 8257 8478 8484
intro 8485
intro 8413
intro 8487
mp 8259 1569 8488
intro 8489
dne 8490
mp 8239 8486 8491
intro 8492
mp 8260 8493 1569
mp 8403 1569 8494
intro 8495
gen 8496
mp 8262 8378 8497
intro 8498
dne 8499
mp 8225 1569 8500
intro 8501
gen 8502
mp 8134 8212 8503
intro 8504
dne 8505
intro 8506
mp 8090 1569 1569
intro 8508
intro 8509
mp 8092 1569 8510
intro 8511
dne 8512
mp 8090 8507 8513
intro 8514
mp 8084 1569 1569
intro 8516
intro 8517
mp 8092 1569 8518
intro 8519
dne 8520
mp 8084 8515 8521
intro 8522
mp 8093 1569 1569
intro 8524
intro 8525
mp 8095 1569 8526
intro 8527
dne 8528
mp 8093 8523 8529
intro 8530
mp 313 1569 1569
intro 8532
intro 8533
mp 8095 1569 8534
intro 8535
dne 8536
mp 313 8531 8537
intro 8538
mp 8096 8539 1569
mp 8128 1569 8540
intro 8541
gen 8542
mp 8098 8115 8543
intro 8544
dne 8545
gen 8546
gen 8547
gen 8548
gen 8549
mp 777 8081 8550
intro 8551
imp 760 8253
imp 2956 8553
all 8554
all 8555
imp 8556 89
all 8557
imp 8558 89
imp 348 8559
all 8560
spec 8560 5 1569
mp 3942 8562 3993
intro 8563
= 169 622
imp 8565 89
all 8566
imp 8567 89
imp 8568 8553
all 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
imp 487 8574
imp 8560 8575
all 8576
= 2 17
imp 8578 89
all 8579
imp 8580 89
imp 247 712
all 8582
all 8583
imp 8584 89
all 8585
imp 8586 89
imp 8581 8587
ind 8560
= 0 255
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 253 8594
imp 8595 89
imp 7056 8596
imp 247 8597
all 8598
all 8599
spec 8585 0 1569
= 169 17
imp 8602 89
all 8603
imp 8604 89
spec 181 5 1569
= 726 0
imp 8607 89
all 8608
imp 8609 89
imp 97 1626
imp 8610 8611
spec 3826 0 3827
spec 8612 5 8613
mp 247 8614 1569
spec 97 5 1569
mp 8581 8615 8616
mp 8605 8606 8617
intro 8618
dne 8619
intro 8620
intro 8621
gen 8622
gen 8623
mp 8600 8601 8624
intro 8625
intro 8626
mp 8588 8589 8627
mp 348 1569 1569
= 169 624
imp 8630 89
all 8631
imp 8632 89
imp 793 599
imp 8633 8634
all 8635
all 8636
imp 8637 89
all 8638
imp 8639 89
imp 7331 89
all 8641
imp 760 89
all 8643
imp 8644 89
= 784 255
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 253 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
all 8655
spec 404 263 1569
spec 8656 127 8657
spec 8645 5 8658
imp 7397 8327
imp 854 8660
all 8661
all 8662
imp 8663 89
all 8664
imp 8665 89
* 622 263
s 8667
= 169 8668
imp 8669 89
all 8670
imp 8671 89
* 1 8668
+ 8673 17
= 5 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8672 8679
imp 8680 89
imp 8436 8327
imp 744 8682
all 8683
all 8684
imp 8685 89
imp 8681 8686
imp 8687 89
imp 8688 89
all 8689
= 59 576
imp 8691 89
all 8692
imp 8693 89
imp 1359 8694
imp 313 8695
all 8696
* 624 576
s 8698
= 169 8699
imp 8700 89
all 8701
imp 8702 89
* 1 8699
+ 8704 17
= 5 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8703 8710
imp 8711 89
= 576 786
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 783 8717
imp 8718 89
= 112 786
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 783 8724
imp 8725 89
imp 8719 8726
imp 989 8727
all 8728
all 8729
imp 8730 89
imp 8712 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 1359 8736
imp 8697 8737
imp 1227 8738
= 59 583
imp 8740 89
all 8741
imp 8742 89
imp 348 8743
imp 313 8744
all 8745
= 5 7916
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 7915 8751
imp 8752 89
= 583 7390
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 7388 8758
imp 8759 89
= 112 7390
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 7388 8765
imp 8766 89
imp 8760 8767
imp 575 8768
all 8769
all 8770
imp 8771 89
imp 8753 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 2001 8777
imp 8746 8778
imp 2026 8779
all 8780
= 751 585
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 582 8786
imp 8787 89
imp 8788 599
imp 575 8789
all 8790
all 8791
imp 8792 89
imp 571 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 348 8798
imp 564 8799
imp 557 8800
all 8801
all 8802
spec 615 5 1569
spec 8803 112 8804
spec 8781 17 8805
spec 8739 1 8806
mp 428 8807 1569
imp 2037 8694
imp 313 8809
spec 8810 1 1569
mp 313 8811 1569
= 128 576
imp 8813 89
all 8814
imp 8815 89
imp 1966 108
imp 1970 8817
spec 125 1 1569
spec 124 112 8819
spec 8818 263 8820
mp 432 8821 1569
mp 8816 8822 1569
mp 2001 8812 8823
intro 8824
intro 8825
gen 8826
mp 439 8808 8827
= 1944 127
imp 8829 89
all 8830
imp 8831 89
imp 2514 108
imp 7537 8833
spec 124 576 8819
spec 8834 112 8835
* 622 583
s 8837
= 7 8838
imp 8839 89
all 8840
imp 8841 89
* 1 8838
+ 8843 5
= 751 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
imp 8851 2118
imp 793 2190
all 8853
= 8 1312
imp 8855 89
all 8856
imp 8857 89
imp 7904 8858
all 8859
all 8860
spec 620 576 1569
spec 8861 263 8862
spec 8854 17 8863
spec 8852 1 8864
mp 7331 8865 1569
mp 2037 8836 8866
mp 8832 8867 1569
mp 432 8828 8868
imp 7420 8726
imp 2964 8870
all 8871
all 8872
imp 8873 89
all 8874
imp 8875 89
spec 8874 1 1569
= 5 263
imp 8878 89
= 726 583
imp 8880 89
all 8881
imp 8882 89
= 576 8017
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8016 8888
imp 8889 89
= 127 8017
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8016 8895
imp 8896 89
imp 8890 8897
imp 8883 8898
= 263 7390
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 7388 8904
imp 8905 89
imp 8760 8906
imp 1171 8907
all 8908
spec 8909 5 1569
spec 8899 1 8910
mp 744 8911 1569
* 367 1312
s 8913
= 7 8914
imp 8915 89
all 8916
imp 8917 89
* 1 8914
+ 8919 5
= 1465 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 8918 8925
imp 8926 89
imp 8927 8890
imp 8883 8928
imp 7444 8760
imp 1171 8930
all 8931
spec 8932 5 1569
spec 8929 1 8933
mp 744 8934 1569
mp 7397 8935 1569
mp 8436 8912 8936
intro 8937
spec 7540 263 7541
spec 7547 263 7548
mp 854 8940 1569
mp 2144 8939 8941
mp 8879 8942 1569
mp 744 8938 8943
mp 8327 1569 8944
intro 8945
* 6 751
s 8947
= 169 8948
imp 8949 89
all 8950
imp 8951 89
* 1 8948
+ 8953 17
= 127 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8952 8959
imp 8960 89
subst 2615 5 263 1569 2689
* 850 784
s 8963
= 7 8964
imp 8965 89
all 8966
imp 8967 89
* 1 8964
+ 8969 5
= 1312 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8968 8975
imp 8976 89
* 1681 751
s 8978
= 7 8979
imp 8980 89
all 8981
imp 8982 89
* 1 8979
+ 8984 5
= 127 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
= 623 8964
imp 8993 89
all 8994
imp 8995 89
+ 8969 127
= 1312 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8996 9002
imp 9003 89
* 1681 1312
s 9005
= 1360 9006
imp 9007 89
all 9008
imp 9009 89
* 1 9006
+ 9011 263
= 1465 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9010 9017
imp 9018 89
= 7 9006
imp 9020 89
all 9021
imp 9022 89
+ 9011 5
= 1465 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9023 9029
imp 9030 89
imp 9031 5736
imp 9019 9032
* 1772 1465
s 9034
= 169 9035
imp 9036 89
all 9037
imp 9038 89
* 1 9035
+ 9040 17
= 1721 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9039 9046
imp 9047 89
= 7 9035
imp 9049 89
all 9050
imp 9051 89
+ 9040 5
= 1721 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
imp 9060 104
imp 9048 9061
all 9062
* 367 1721
s 9064
= 169 9065
imp 9066 89
all 9067
imp 9068 89
* 1 9065
+ 9070 17
= 1814 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9069 9076
imp 9077 89
= 7 9065
imp 9079 89
all 9080
imp 9081 89
+ 9070 5
= 1814 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 104
imp 9078 9091
all 9092
all 9093
= 1882 526
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 524 9099
imp 9100 89
= 1882 678
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 677 9106
imp 9107 89
imp 9108 104
imp 9101 9109
all 9110
all 9111
all 9112
spec 691 784 1569
spec 9113 751 9114
spec 9094 263 9115
spec 9063 112 9116
spec 9033 1 9117
mp 9004 9118 1569
mp 8977 9119 1569
subst 8992 112 1 9120 1569
intro 9121
* 6 1312
s 9123
= 169 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 17
= 1465 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
= 1 576
refl 263
law 9139
subst 9138 263 5 8962 9140
subst 9137 5 263 9141 1569
mp 8977 9122 9142
subst 8961 263 5 8962 9143
mp 8327 1569 9144
intro 9145
mp 8879 8946 9146
intro 9147
dne 9148
intro 9149
intro 9150
gen 9151
gen 9152
mp 8663 8877 9153
intro 9154
intro 9155
mp 8685 1569 1569
intro 9157
intro 9158
mp 8687 1569 9159
intro 9160
dne 9161
mp 8685 9156 9162
intro 9163
mp 8681 1569 1569
intro 9165
intro 9166
mp 8687 1569 9167
intro 9168
dne 9169
mp 8681 9164 9170
intro 9171
mp 8688 9172 1569
mp 8876 1569 9173
intro 9174
gen 9175
mp 8690 8869 9176
intro 9177
dne 9178
mp 8666 1569 9179
intro 9180
gen 9181
mp 8642 8659 9182
intro 9183
dne 9184
mp 8640 1569 9185
intro 9186
gen 9187
mp 8558 8629 9188
intro 9189
dne 9190
intro 9191
= 25 168
imp 9193 89
all 9194
imp 9195 89
imp 186 108
imp 9196 9197
spec 124 193 8819
spec 9198 17 9199
spec 102 1 1569
mp 102 9200 9201
mp 487 9202 1569
mp 348 9192 9203
intro 9204
intro 9205
gen 9206
mp 8577 8628 9207
mp 8561 8564 9208
intro 9209
intro 9210
intro 9211
gen 9212
gen 9213
gen 9214
gen 9215
mp 725 8552 9216
intro 9217
+ 534 5
= 9219 263
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 677 9224
imp 9225 89
+ 534 17
= 9227 263
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 524 9232
imp 9233 89
= 726 8668
imp 9235 89
all 9236
imp 9237 89
* 8668 1
+ 9239 112
= 9240 576
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
= 7 8668
imp 9248 89
all 9249
imp 9250 89
+ 9239 5
= 9252 576
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 5574
imp 9247 9260
* 8699 1
+ 9262 17
= 9263 583
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 8703 9268
imp 9269 89
= 7 8699
imp 9271 89
all 9272
imp 9273 89
+ 9262 5
= 9275 583
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 9282 104
imp 9270 9283
all 9284
= 648 751
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 647 9290
imp 9291 89
= 373 751
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 371 9297
imp 9298 89
imp 9299 104
imp 9292 9300
all 9301
all 9302
spec 667 127 1569
spec 9303 248 9304
spec 9285 5 9305
spec 9261 1 9306
+ 8673 5
= 576 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 9251 9313
imp 9314 89
imp 9315 9259
* 578 1
+ 9317 5
= 9318 583
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 582 9323
imp 9324 89
imp 592 9325
all 9326
= 751 255
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 253 9332
imp 9333 89
= 387 751
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 253 9339
imp 9340 89
imp 9334 9341
all 9342
all 9343
spec 672 127 1569
spec 9344 112 9345
spec 9327 17 9346
spec 9316 5 9347
mp 533 9348 1569
mp 9234 9307 9349
spec 9316 1 9347
mp 685 9351 1569
mp 9226 9350 9352
intro 9353
intro 9354
gen 9355
gen 9356
gen 9357
gen 9358
gen 9359
mp 692 9218 9360
intro 9361
mp 253 1569 1569
intro 9363
intro 9364
mp 261 1569 9365
intro 9366
dne 9367
mp 253 1569 9368
mp 259 1569 1569
intro 9370
intro 9371
mp 261 1569 9372
intro 9373
dne 9374
spec 9229 1 1569
* 492 5
+ 9377 17
= 9378 1
= 1 263
refl 127
law 9381
subst 9380 127 255 1569 9382
= 9378 42
= 534 525
spec 66 249 1569
spec 9385 1 9386
refl 387
law 9388
subst 9384 386 254 9387 9389
subst 9379 255 127 9383 9390
mp 388 9376 9391
intro 9392
mp 9231 1569 9393
intro 9394
gen 9395
mp 258 9375 9396
intro 9397
dne 9398
mp 391 9369 9399
intro 9400
intro 9401
gen 9402
gen 9403
gen 9404
gen 9405
mp 673 9362 9406
intro 9407
imp 634 89
all 9409
+ 629 17
= 630 9411
= 6819 5194
= 127 112
imp 9413 9414
= 5174 13
= 263 5
imp 9416 9417
all 9418
spec 46 112 1569
spec 9419 17 9420
spec 9415 629 9421
+ 5991 127
= 9423 1
= 576 1
* 624 1
+ 9426 112
+ 5991 112
= 9427 9428
imp 348 5574
imp 121 9430
spec 214 5 1569
spec 9431 1 9432
= 726 624
imp 9434 89
all 9435
imp 9436 89
= 623 850
imp 9438 89
all 9439
imp 9440 89
+ 1009 112
= 9442 576
+ 9426 127
= 9444 576
imp 9445 204
imp 9443 9446
imp 9441 9447
= 1360 1681
imp 9449 89
all 9450
imp 9451 89
+ 1175 127
= 9453 583
* 850 1
+ 9455 263
= 9456 583
imp 9457 204
imp 9454 9458
imp 9452 9459
all 9460
= 1809 1772
imp 9462 89
all 9463
imp 9464 89
+ 1682 263
= 9466 751
* 1681 1
+ 9468 17
= 9469 751
imp 9470 204
imp 9467 9471
imp 9465 9472
all 9473
all 9474
= 623 2087
imp 9476 89
all 9477
imp 9478 89
+ 1773 112
= 9480 784
* 1772 1
+ 9482 17
= 9483 784
imp 9484 204
imp 9481 9485
imp 9479 9486
all 9487
all 9488
all 9489
= 630 1312
= 633 1312
imp 9492 204
imp 9491 9493
imp 628 9494
all 9495
all 9496
all 9497
all 9498
spec 642 263 1569
spec 9499 127 9500
spec 9490 17 9501
spec 9475 112 9502
spec 9461 1 9503
spec 9448 5 9504
mp 9437 9505 1569
mp 634 9506 1569
mp 631 9507 1569
mp 108 9433 9508
= 1360 850
imp 9510 89
all 9511
imp 9512 89
= 9423 576
= 9427 576
imp 9515 348
imp 9514 9516
imp 9513 9517
= 1809 1681
imp 9519 89
all 9520
imp 9521 89
+ 1175 263
= 9523 583
+ 9455 127
= 9525 583
imp 9526 204
imp 9524 9527
imp 9522 9528
all 9529
= 2038 1772
imp 9531 89
all 9532
imp 9533 89
+ 1682 576
= 9535 751
imp 9536 9471
imp 9534 9537
all 9538
all 9539
spec 9490 112 9501
spec 9540 17 9541
spec 9530 5 9542
spec 9518 1 9543
mp 628 9544 1569
mp 631 9545 1569
mp 634 9546 1569
mp 204 9509 9547
subst 2615 5 1 9548 2689
subst 3493 1 5 9549 3610
refl 9411
law 9551
subst 9429 5 1 9550 9552
= 1 9442
refl 633
law 9555
subst 9554 633 263 1569 9556
subst 9425 633 9411 9553 9557
subst 9424 263 9411 9558 1569
mp 9412 9422 9559
mp 5735 1569 9560
intro 9561
gen 9562
mp 9410 1569 9563
intro 9564
dne 9565
mp 37 1569 9566
intro 9567
gen 9568
mp 651 1569 9569
intro 9570
dne 9571
intro 9572
mp 659 1569 1569
intro 9574
intro 9575
mp 661 1569 9576
intro 9577
dne 9578
mp 659 9573 9579
intro 9580
mp 371 1569 1569
intro 9582
intro 9583
mp 661 1569 9584
intro 9585
dne 9586
mp 371 9581 9587
intro 9588
mp 662 9589 1569
intro 9590
mp 652 1569 1569
intro 9592
intro 9593
mp 654 1569 9594
intro 9595
dne 9596
mp 652 9591 9597
intro 9598
mp 647 1569 1569
intro 9600
intro 9601
mp 654 1569 9602
intro 9603
dne 9604
mp 647 9599 9605
intro 9606
mp 655 9607 1569
intro 9608
intro 9609
gen 9610
gen 9611
gen 9612
gen 9613
mp 668 9408 9614
intro 9615
s 9423
+ 9617 1
= 9618 9423
imp 9619 89
all 9620
imp 9621 89
spec 181 630 1569
+ 9442 1
= 9624 9423
imp 9625 89
all 9626
imp 9627 89
= 9618 9442
imp 9629 89
all 9630
imp 9631 89
+ 6337 263
s 9633
+ 9634 1
+ 6863 127
= 9635 9636
imp 9637 89
all 9638
imp 9639 89
+ 9636 1
= 9641 5
imp 9642 89
all 9643
imp 9644 89
= 9635 5
imp 9646 89
all 9647
imp 9648 89
imp 9645 9649
imp 9640 9650
* 1681 127
+ 9652 576
s 9653
+ 9654 1
= 9655 17
imp 9656 89
all 9657
imp 9658 89
= 9655 5
imp 9660 89
all 9661
imp 9662 89
imp 108 9663
imp 9659 9664
all 9665
s 630
spec 125 9667 1569
spec 9666 633 9668
spec 9651 630 9669
+ 5991 624
+ 9671 1
= 9672 9442
imp 9673 89
all 9674
imp 9675 89
= 9618 9671
imp 9677 89
all 9678
imp 9679 89
+ 6337 850
= 9635 9681
imp 9682 89
all 9683
imp 9684 89
+ 9681 1
= 9686 5
imp 9687 89
all 9688
imp 9689 89
imp 9690 9649
imp 9685 9691
+ 629 622
spec 9666 9693 9668
spec 9692 633 9694
+ 5991 622
+ 9696 1
= 9697 9671
imp 9698 89
all 9699
imp 9700 89
= 9618 9696
imp 9702 89
all 9703
imp 9704 89
+ 6337 624
= 9635 9706
imp 9707 89
all 9708
imp 9709 89
+ 9706 1
= 9711 5
imp 9712 89
all 9713
imp 9714 89
imp 9715 9649
imp 9710 9716
+ 629 367
spec 9666 9718 9668
spec 9717 9693 9719
= 9667 9718
= 9617 1
imp 9722 9649
spec 110 9667 1569
spec 9723 9718 9724
= 1 9696
addS 629 112
law 9727
refl 9718
law 9729
subst 9726 9718 9667 9728 9730
mp 9721 9725 9731
mp 9705 9720 9732
+ 5991 1
= 9734 5991
imp 9735 89
all 9736
imp 9737 89
+ 6337 1
= 9739 6337
imp 9740 89
all 9741
imp 9742 89
= 1360 5
imp 9744 89
all 9745
imp 9746 89
+ 6337 5
= 9711 9748
imp 9749 89
all 9750
imp 9751 89
imp 9747 9752
imp 9743 9753
+ 9652 1
= 9755 9652
imp 9756 89
all 9757
imp 9758 89
+ 9652 17
+ 9760 1
+ 9652 5
= 9761 9762
imp 9763 89
all 9764
imp 9765 89
imp 108 9766
imp 9759 9767
all 9768
+ 7718 1
= 9770 112
imp 9771 89
all 9772
imp 9773 89
+ 7718 17
+ 9775 1
= 9776 135
imp 9777 89
all 9778
imp 9779 89
imp 108 9780
imp 9774 9781
all 9782
all 9783
spec 144 629 1569
spec 9784 629 9785
spec 9769 367 9786
spec 9754 622 9787
spec 92 629 1569
mp 9738 9788 9789
mp 628 9790 1569
mp 9701 9733 9791
mp 9680 9695 9792
+ 1009 1
= 9794 9442
imp 9795 89
all 9796
imp 9797 89
= 9672 1009
imp 9799 89
all 9800
imp 9801 89
= 9686 6863
imp 9803 89
all 9804
imp 9805 89
= 6864 5
imp 9807 89
all 9808
imp 9809 89
imp 9810 9690
imp 9806 9811
+ 9652 1681
+ 9813 1
= 9814 17
imp 9815 89
all 9816
imp 9817 89
= 9814 5
imp 9819 89
all 9820
imp 9821 89
imp 108 9822
imp 9818 9823
all 9824
spec 125 9693 1569
spec 9825 632 9826
spec 9812 633 9827
* 624 168
+ 9829 1
= 9830 1009
imp 9831 89
all 9832
imp 9833 89
= 9672 9829
imp 9835 89
all 9836
imp 9837 89
* 850 367
= 9686 9839
imp 9840 89
all 9841
imp 9842 89
+ 9839 1
= 9844 5
imp 9845 89
all 9846
imp 9847 89
imp 9848 9690
imp 9843 9849
* 622 6
spec 9825 9851 9826
spec 9850 632 9852
= 9693 9851
= 9671 1
imp 9855 9690
spec 110 9693 1569
spec 9856 9851 9857
= 1 9829
mulS 622 5
law 9860
refl 9851
law 9862
subst 9859 9851 9693 9861 9863
mp 9854 9858 9864
mp 9838 9853 9865
= 9844 1175
imp 9867 89
all 9868
imp 9869 89
imp 1626 9870
imp 6336 9871
= 2038 1681
imp 9873 89
all 9874
imp 9875 89
= 6873 1682
imp 9877 89
all 9878
imp 9879 89
imp 108 9880
imp 9876 9881
all 9882
= 2119 112
imp 9884 89
all 9885
imp 9886 89
* 1772 17
+ 9888 1
= 9889 148
imp 9890 89
all 9891
imp 9892 89
imp 108 9893
imp 9887 9894
all 9895
all 9896
spec 157 622 1569
spec 9897 622 9898
spec 9883 6 9899
spec 9872 1 9900
mp 6332 9901 6370
mp 186 9902 1569
mp 9834 9866 9903
mp 9802 9828 9904
= 633 633
spec 9796 17 1569
mp 9906 9907 9556
intro 9908
mp 9798 9905 9909
mp 9676 9793 9910
mp 9632 9670 9911
= 633 630
= 9442 1
imp 9914 9645
spec 110 633 1569
spec 9915 630 9916
= 1 9423
refl 630
law 9919
subst 9918 630 263 1569 9920
subst 9914 263 630 9921 1569
mp 9913 9917 9922
mp 9628 9912 9923
mp 9622 9623 9924
intro 9925
imp 204 89
spec 221 1 1569
spec 220 5 9928
mp 9927 9929 1569
mp 186 9926 9930
intro 9931
dne 9932
intro 9933
intro 9934
intro 9935
gen 9936
gen 9937
gen 9938
gen 9939
gen 9940
gen 9941
mp 643 9616 9942
intro 9943
+ 5 254
= 9945 127
spec 1968 254 1569
* 5 492
+ 17 9948
= 9949 1
spec 3865 254 3866
subst 9950 255 127 9383 9951
mp 9946 9947 9952
intro 9953
mp 1970 1569 9954
intro 9955
gen 9956
mp 258 9375 9957
intro 9958
dne 9959
intro 9960
gen 9961
gen 9962
gen 9963
gen 9964
mp 621 9944 9965
intro 9966
* 6 263
s 9968
* 9969 1
* 8668 17
s 9971
= 9970 9972
imp 9973 89
all 9974
imp 9975 89
imp 1421 9976
all 9977
imp 9978 89
all 9979
imp 204 436
imp 313 9981
all 9982
* 6 576
s 9984
* 9985 1
* 7318 17
s 9987
= 9986 9988
imp 9989 89
all 9990
imp 9991 89
imp 487 9992
all 9993
imp 9994 89
all 9995
imp 9996 89
imp 9983 9997
imp 428 9998
spec 506 17 1569
spec 9999 5 10000
mp 557 10001 1569
mp 564 10002 1569
+ 8673 112
= 5 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 9238 10009
imp 10010 89
imp 760 8327
imp 744 10012
all 10013
all 10014
imp 10015 89
imp 10011 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
s 9377
* 491 263
+ 10023 17
* 10022 10024
+ 263 10025
= 10026 526
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 524 10031
imp 10032 89
* 8699 112
s 10034
* 8698 583
+ 10036 127
* 10035 10037
+ 583 10038
= 10039 585
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 582 10044
imp 10045 89
imp 592 10046
imp 575 10047
all 10048
all 10049
imp 10050 89
imp 10033 10051
imp 10052 89
s 386
* 248 127
+ 10055 5
* 10054 10056
+ 127 10057
spec 10019 10058 1569
= 25 491
imp 10060 89
all 10061
imp 10062 89
imp 121 7546
spec 175 5 1569
spec 10064 248 10065
= 128 491
imp 10067 89
all 10068
imp 10069 89
= 25 127
imp 10071 89
all 10072
imp 10073 89
= 113 263
imp 10075 89
all 10076
imp 10077 89
imp 1966 121
imp 10078 10079
spec 1987 112 1988
spec 10080 248 10081
mp 10074 10082 1569
+ 3921 1
= 10084 491
imp 10085 89
all 10086
imp 10087 89
= 128 3921
imp 10089 89
all 10090
imp 10091 89
* 51 263
= 1303 10093
imp 10094 89
all 10095
imp 10096 89
+ 10093 1
= 10098 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 1966
imp 10097 10103
spec 3342 3841 3343
spec 10104 248 10105
= 112 3841
imp 5736 1966
spec 110 112 1569
spec 10108 3841 10109
= 1 3921
spec 56 112 1569
refl 3841
law 10113
subst 10111 3841 112 10112 10114
mp 10107 10110 10115
mp 10092 10106 10116
= 300 367
imp 10118 89
all 10119
imp 10120 89
= 300 622
imp 10122 89
all 10123
imp 10124 89
= 10098 629
imp 10126 89
all 10127
imp 10128 89
imp 1966 10129
imp 10125 10130
= 300 624
imp 10132 89
all 10133
imp 10134 89
+ 3830 1
= 10136 1009
imp 10137 89
all 10138
imp 10139 89
imp 108 10140
imp 10135 10141
all 10142
= 10136 148
imp 10144 89
all 10145
imp 10146 89
imp 108 10147
imp 557 10148
all 10149
all 10150
spec 157 51 1569
spec 10151 168 10152
spec 10143 112 10153
spec 10131 112 10154
spec 304 17 1569
mp 10121 10155 10156
mp 1994 10157 2339
mp 10088 10117 10158
mp 10070 10083 10159
mp 10063 10066 10160
mp 524 1569 10161
* 1 10056
+ 10163 127
* 10164 249
+ 10165 5
= 10058 10166
spec 10028 10164 1569
s 534
* 10169 10024
+ 263 10170
* 1 10024
+ 10172 263
* 10173 492
+ 10174 17
= 10171 10175
s 9239
* 8667 576
+ 10178 5
* 10177 10179
+ 576 10180
* 1 10179
+ 10182 576
* 10183 8668
+ 10184 5
= 10181 10185
all 10186
s 9262
* 8698 17
+ 10189 5
* 10188 10190
+ 17 10191
* 1 10190
+ 10193 17
* 10194 8699
+ 10195 5
= 10192 10196
all 10197
all 10198
spec 519 248 1569
spec 10199 127 10200
spec 10187 5 10201
spec 10176 1 10202
mp 10167 10168 10203
intro 10204
mp 10030 10162 10205
intro 10206
mp 10033 1569 10207
= 9317 10038
imp 10209 89
all 10210
imp 10211 89
* 7879 1
= 10213 5
imp 10214 89
all 10215
imp 10216 89
+ 751 5
= 10218 7916
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 7915 10223
imp 10224 89
imp 10217 10225
imp 7923 10226
+ 10178 112
* 9972 10228
= 169 7925
imp 10230 89
all 10231
imp 10232 89
+ 7930 17
= 784 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
* 7925 1
= 10242 5
imp 10243 89
all 10244
imp 10245 89
+ 784 5
= 10247 10234
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10233 10252
imp 10253 89
imp 10246 10254
imp 10241 10255
all 10256
= 169 8444
imp 10258 89
all 10259
imp 10260 89
+ 8449 17
= 1312 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
* 8444 1
= 10270 5
imp 10271 89
all 10272
imp 10273 89
+ 1312 5
= 10275 10262
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10261 10280
imp 10281 89
imp 10274 10282
imp 10269 10283
all 10284
all 10285
= 1465 526
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 524 10291
imp 10292 89
+ 1465 5
= 10294 526
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 524 10299
imp 10300 89
imp 538 10301
imp 10293 10302
all 10303
all 10304
all 10305
spec 552 576 1569
spec 10306 263 10307
spec 10286 5 10308
spec 10257 1 10309
spec 10227 10229 10310
mp 592 10311 1569
= 9317 10035
imp 10313 89
all 10314
imp 10315 89
* 850 583
s 10317
* 10318 127
s 10319
= 10213 10320
imp 10321 89
all 10322
imp 10323 89
* 10320 5
= 10213 10325
imp 10326 89
all 10327
imp 10328 89
imp 10324 10329
= 10242 17
imp 10331 89
all 10332
imp 10333 89
= 10242 69
imp 10335 89
all 10336
imp 10337 89
imp 10334 10338
all 10339
spec 333 9969 1569
spec 10340 9972 10341
spec 10330 10228 10342
* 6 583
s 10344
* 10345 1
= 10346 10320
imp 10347 89
all 10348
imp 10349 89
imp 1499 10350
spec 10351 5 1569
mp 575 10352 1569
mp 10316 10343 10353
mp 10212 10312 10354
intro 10355
intro 10356
gen 10357
gen 10358
mp 10050 10208 10359
intro 10360
mp 10053 10059 10361
intro 10362
mp 10021 1569 10363
intro 10364
gen 10365
mp 9980 10003 10366
intro 10367
dne 10368
intro 10369
intro 10370
intro 10371
gen 10372
gen 10373
gen 10374
gen 10375
mp 616 9967 10376
intro 10377
mp 524 1569 1569
intro 10379
intro 10380
mp 532 1569 10381
intro 10382
dne 10383
mp 524 1569 10384
mp 530 1569 1569
intro 10386
intro 10387
mp 532 1569 10388
intro 10389
dne 10390
+ 576 17
= 10392 10004
imp 10393 89
all 10394
imp 10395 89
= 9239 17
imp 10397 89
all 10398
+ 583 112
+ 8704 127
= 10400 10401
imp 10402 89
all 10403
imp 10404 89
* 8 8668
+ 10406 112
= 10392 10407
spec 10403 8 1569
* 18 8699
+ 10410 127
= 5194 10411
* 5 8668
+ 10413 112
= 1 583
refl 576
law 10416
subst 10415 576 10414 1569 10417
* 17 8699
+ 10419 127
+ 10420 1
= 10421 10411
* 8699 5
= 1 10423
refl 9239
law 10425
subst 10424 9239 17 1569 10426
subst 5739 17 9239 10427 5747
+ 10420 10423
= 10429 1
* 127 263
* 1 10431
* 5 10431
+ 264 112
+ 10433 10434
+ 5 10435
+ 4002 10436
+ 10432 10437
+ 1 10438
= 1 10411
= 10411 1
+ 10433 264
+ 5 10442
+ 4002 10443
+ 10432 10444
+ 1 10445
+ 10446 112
* 263 576
* 5 10448
* 17 10448
+ 10450 5737
+ 17 10451
+ 915 10452
+ 10449 10453
+ 5 10454
+ 10455 127
= 10456 1
+ 10445 112
+ 1 10458
+ 10454 127
+ 5 10460
= 10461 8
= 10460 1
+ 10444 112
+ 10432 10464
+ 10453 127
+ 10449 10466
+ 10449 1
= 10467 10468
= 10466 1
+ 10443 112
+ 4002 10471
+ 10452 127
+ 915 10473
+ 915 1
= 10474 10475
= 10473 1
+ 10442 112
+ 5 10478
+ 10451 127
+ 17 10480
= 10481 25
+ 10451 1
+ 5737 1
+ 10450 10484
= 10483 10485
* 576 583
* 112 10487
+ 10488 5
+ 10489 1
+ 10488 8
= 10490 10491
all 10492
spec 23 10433 1569
spec 10493 264 10494
spec 10486 112 10495
refl 10479
law 10497
subst 10482 10478 10435 10496 10498
+ 10452 1
+ 17 10483
= 10500 10501
+ 112 8
= 159 10503
all 10504
spec 23 5 1569
spec 10505 10442 10506
spec 10502 112 10507
subst 10477 10479 10436 10499 10508
refl 10472
law 10510
subst 10476 10471 10436 10509 10511
+ 10453 1
+ 915 10500
= 10513 10514
* 17 583
+ 10516 5
+ 10517 1
+ 10516 8
= 10518 10519
all 10520
spec 23 4002 1569
spec 10521 10443 10522
spec 10515 112 10523
subst 10470 10472 10437 10512 10524
refl 10465
law 10526
subst 10469 10464 10437 10525 10527
+ 10454 1
+ 10449 10513
= 10529 10530
* 17 10487
+ 10532 5
+ 10533 1
+ 10532 8
= 10534 10535
all 10536
spec 23 10432 1569
spec 10537 10444 10538
spec 10531 112 10539
subst 10463 10465 10438 10528 10540
refl 10459
law 10542
subst 10462 10458 10438 10541 10543
+ 10455 1
+ 5 10529
= 10545 10546
spec 23 1 1569
spec 22 10445 10548
spec 10547 112 10549
subst 10457 10459 10439 10544 10550
= 10411 6819
= 10410 1
+ 10431 263
+ 51 10554
* 13 10555
+ 5 17
+ 10448 576
+ 51 10558
* 10557 10559
= 10560 1
+ 10432 4002
+ 1 10562
+ 10563 10443
+ 10449 915
+ 5 10565
+ 10566 10452
= 10567 1
+ 10562 10443
+ 1 10569
+ 10565 10452
+ 5 10571
= 10572 8
+ 10565 1
+ 10449 10475
= 10574 10575
spec 10537 4002 10538
spec 10576 10443 10577
refl 10570
law 10579
subst 10573 10569 10445 10578 10580
+ 10566 1
+ 5 10574
= 10582 10583
spec 22 10562 10548
spec 10584 10443 10585
subst 10568 10570 10446 10581 10586
* 1 10555
* 5 10555
+ 10588 10589
* 5 10559
* 17 10559
+ 10591 10592
= 10593 1
+ 10563 10589
+ 10566 10592
= 10596 10582
= 10592 1
* 5 51
* 5 10554
+ 10599 10600
* 17 51
* 17 10558
+ 10602 10603
= 10604 1
+ 5 10600
+ 17 10603
= 10607 25
+ 10448 1
* 17 10609
+ 10450 70
= 10610 10611
* 112 8
+ 148 322
= 10613 10614
all 10615
spec 74 5 1569
spec 10616 10431 10617
spec 10612 263 10618
refl 10606
law 10620
subst 10608 10600 10442 10619 10621
+ 1 10603
= 10604 10623
refl 10601
law 10625
subst 10624 10599 5 4893 10626
subst 10605 10606 10443 10622 10627
* 17 300
+ 10602 70
= 10629 10630
spec 10616 51 10617
spec 10631 10554 10632
subst 10598 10601 10443 10628 10633
refl 10595
law 10635
subst 10597 10589 10443 10634 10636
+ 1 10592
= 10593 10638
= 10591 1
* 1 10554
+ 52 10641
* 5 10558
+ 10599 10643
= 10644 1
+ 1 10641
+ 5 10643
= 10647 8
* 5 10609
+ 10449 59
= 10649 10650
spec 74 1 1569
spec 73 10431 10652
spec 10651 263 10653
refl 10646
law 10655
subst 10648 10641 10562 10654 10656
+ 1 10643
= 10644 10658
spec 53 1 1569
refl 10642
law 10661
subst 10659 52 1 10660 10662
subst 10645 10646 10563 10657 10663
* 5 300
+ 10599 59
= 10665 10666
spec 73 51 10652
spec 10667 10554 10668
subst 10640 10642 10563 10664 10669
refl 10590
law 10671
subst 10639 10588 10563 10670 10672
subst 10594 10595 10564 10637 10673
* 10557 1
+ 59 70
= 10675 10676
spec 80 1 1569
spec 79 5 10678
spec 10677 10555 10679
subst 10561 10590 10564 10674 10680
subst 10561 10564 10446 10587 10681
* 13 8668
* 10557 8699
= 10684 10675
= 8699 1
+ 10554 51
+ 10558 51
= 10688 1
+ 51 263
+ 10431 10690
+ 10448 300
+ 51 10609
= 10692 10693
+ 10487 8
+ 10487 1
+ 5 10696
= 10695 10697
all 10698
spec 34 10431 1569
spec 10699 51 10700
spec 10694 263 10701
+ 10431 5236
+ 576 51
+ 10448 10704
= 10705 10609
+ 1 576
= 1500 10707
spec 15 263 1569
spec 10708 51 10709
refl 10703
law 10711
subst 10706 5236 10690 10710 10712
+ 10558 1
+ 10448 1500
= 10714 10715
+ 10487 5
+ 10717 1
= 10718 10695
all 10719
spec 23 10431 1569
spec 10720 263 10721
spec 10716 51 10722
subst 10689 10703 10691 10713 10723
subst 10689 10691 10555 10702 10724
s 10554
= 1 10688
+ 10554 0
s 10728
+ 10558 0
s 10730
= 10731 193
add0 10554
law 10733
refl 10729
law 10735
subst 10732 10728 10554 10734 10736
addS 10554 0
law 10738
subst 10689 10729 10726 10737 10739
refl 10687
law 10741
subst 10727 10687 10726 10740 10742
= 8699 193
= 8698 1
* 5222 263
* 10690 576
= 10747 1
+ 263 10431
spec 10708 10431 10709
+ 10093 10431
* 51 576
+ 10752 10448
+ 1 10448
= 10753 10754
spec 56 263 1569
refl 10751
law 10757
subst 10755 10093 263 10756 10758
* 10690 1
+ 55 4001
= 10760 10761
spec 6811 127 6812
spec 10762 263 10763
subst 10748 10751 10749 10759 10764
subst 10748 10749 10554 10750 10765
= 8698 2894
= 624 1
= 1 5236
= 5236 1
= 4818 193
add0 127
law 10772
refl 6826
law 10774
subst 10771 6825 127 10773 10775
addS 127 0
law 10777
subst 10770 6826 622 10776 10778
refl 5234
law 10780
subst 10769 5234 622 10779 10781
subst 10768 5234 5222 5239 10782
refl 8667
law 10784
subst 10767 622 5222 10783 10785
subst 10745 10746 10554 10766 10786
refl 8668
law 10788
subst 10744 8667 10554 10787 10789
subst 10686 10726 10687 10743 10790
subst 10686 10687 10555 10725 10791
refl 10683
law 10793
subst 10685 8668 10555 10792 10794
= 10410 8704
spec 3865 1 3866
refl 10406
law 10798
subst 10796 8 13 10797 10799
subst 10553 10683 10556 10795 10800
subst 10553 10556 10446 10682 10801
refl 10407
law 10803
subst 10552 10406 10446 10802 10804
subst 10441 10447 10439 10551 10805
subst 10440 10407 10439 10806 10804
+ 10436 10563
+ 5737 127
+ 10450 10809
+ 17 10810
+ 10811 10566
= 10812 1
+ 4002 10435
+ 10432 10814
+ 1 10815
+ 5 10816
+ 915 10810
+ 10449 10818
+ 5 10819
+ 17 10820
= 10821 1
+ 5 10815
+ 1 10823
+ 17 10819
+ 5 10825
= 10826 8
= 10825 1
+ 5 10814
+ 10432 10829
+ 17 10818
+ 10449 10831
= 10832 10468
+ 17 10475
+ 915 25
= 10834 10835
+ 5 113
= 10503 10837
all 10838
spec 34 5 1569
spec 10839 4002 10840
spec 10836 10435 10841
refl 10830
law 10843
subst 10833 10829 10437 10842 10844
+ 17 10468
+ 10449 25
= 10846 10847
spec 10839 10432 10840
spec 10848 10814 10849
subst 10828 10830 10438 10845 10850
refl 10824
law 10852
subst 10827 10823 10438 10851 10853
spec 10839 1 10840
spec 32 10815 10855
subst 10822 10824 10439 10854 10856
+ 10435 10563
+ 5 10858
+ 10810 10566
+ 17 10860
= 10861 25
= 10860 1
+ 4002 10434
+ 10432 10864
+ 1 10865
+ 10433 10866
+ 915 10809
+ 10449 10868
+ 5 10869
+ 10450 10870
= 10871 1
+ 10433 10865
+ 1 10873
+ 10450 10869
+ 5 10875
= 10876 8
= 10875 1
+ 10433 10864
+ 10432 10879
+ 10450 10868
+ 10449 10881
= 10882 10468
+ 10450 10475
+ 10450 1
+ 915 10885
= 10884 10886
+ 10488 1
+ 5 10888
= 10491 10889
all 10890
spec 34 10433 1569
spec 10891 4002 10892
spec 10887 10434 10893
refl 10880
law 10895
subst 10883 10879 10814 10894 10896
+ 10450 10468
+ 10449 10885
= 10898 10899
spec 10891 10432 10892
spec 10900 10864 10901
subst 10878 10880 10815 10897 10902
refl 10874
law 10904
subst 10877 10873 10815 10903 10905
+ 10450 8
+ 5 10885
= 10907 10908
spec 10891 1 10892
spec 10909 10865 10910
subst 10872 10874 10816 10906 10911
+ 10434 10563
+ 10433 10913
+ 10809 10566
+ 10450 10915
= 10916 10885
= 10915 1
+ 4002 112
+ 10432 10919
+ 1 10920
+ 264 10921
+ 915 127
+ 10449 10923
+ 5 10924
+ 5737 10925
= 10926 1
+ 264 10920
+ 1 10928
+ 5737 10924
+ 5 10930
= 10931 8
= 10930 1
+ 264 10919
+ 10432 10934
+ 5737 10923
+ 10449 10936
= 10937 10468
+ 5737 10475
+ 915 10484
= 10939 10940
+ 6943 8
+ 6943 1
+ 5 10943
= 10942 10944
all 10945
spec 34 264 1569
spec 10946 4002 10947
spec 10941 112 10948
refl 10935
law 10950
subst 10938 10934 10864 10949 10951
+ 5737 10468
+ 10449 10484
= 10953 10954
spec 10946 10432 10947
spec 10955 10919 10956
subst 10933 10935 10865 10952 10957
refl 10929
law 10959
subst 10932 10928 10865 10958 10960
+ 5737 8
+ 5 10484
= 10962 10963
spec 10946 1 10947
spec 10964 10920 10965
subst 10927 10929 10866 10961 10966
+ 112 10563
+ 264 10968
+ 127 10566
+ 5737 10970
= 10971 10484
= 10970 1
+ 112 10562
+ 1 10974
+ 127 10565
+ 5 10976
= 10977 8
= 10976 1
+ 112 4002
+ 10432 10980
+ 127 915
+ 10449 10982
= 10983 10468
spec 6820 4002 6821
refl 10981
law 10986
subst 10984 10980 10919 10985 10987
+ 127 10468
+ 10449 128
= 10989 10990
+ 263 8
+ 5 1303
= 10992 10993
all 10994
spec 34 112 1569
spec 10995 10432 10996
spec 10991 4002 10997
subst 10979 10981 10920 10988 10998
refl 10975
law 11000
subst 10978 10974 10920 10999 11001
spec 10995 1 10996
spec 5229 10562 11003
subst 10973 10975 10921 11002 11004
refl 10969
law 11006
subst 10972 10968 10921 11005 11007
+ 10809 1
+ 5737 128
= 11009 11010
+ 6943 5
+ 11012 1
= 11013 10942
all 11014
spec 23 264 1569
spec 11015 112 11016
spec 11011 10563 11017
subst 10918 10969 10922 11008 11018
subst 10918 10922 10866 10967 11019
refl 10914
law 11021
subst 10917 10913 10866 11020 11022
+ 10810 1
+ 10450 11009
= 11024 11025
spec 10493 10434 10494
spec 11026 10563 11027
subst 10863 10914 10867 11023 11028
subst 10863 10867 10816 10912 11029
refl 10859
law 11031
subst 10862 10858 10816 11030 11032
+ 10811 1
+ 17 11024
= 11034 11035
spec 10505 10435 10506
spec 11036 10563 11037
subst 10813 10859 10817 11033 11038
subst 10813 10817 10439 10857 11039
+ 10436 9239
+ 10811 10423
= 11042 11034
= 10423 1
* 10555 1
* 10559 5
= 11046 1
* 10554 1
+ 55 11048
* 10558 5
+ 229 11050
= 11051 1
+ 1 11048
+ 5 11050
= 11054 8
= 11050 1
* 10431 1
+ 11057 4001
* 10448 5
+ 11059 3943
= 11060 1
+ 10432 4001
+ 10449 3943
= 11063 10468
* 576 1
= 11065 2894
spec 66 263 1569
spec 11066 1 11067
refl 11062
law 11069
subst 11064 4001 4002 11068 11070
+ 1 3943
= 11060 11072
= 11059 1
* 127 4002
* 263 915
= 11076 1
* 5100 263
* 264 1
* 5 4001
= 11079 11080
spec 85 127 5096
spec 11081 263 11082
* 4382 263
* 5111 576
= 11085 2894
spec 4003 1 4004
refl 11084
law 11088
subst 11086 4382 5100 11087 11089
= 1 11085
* 3943 1
* 576 59
= 11092 11093
all 11094
spec 86 127 1569
spec 11095 1 11096
spec 5114 263 11097
subst 11091 11084 11075 11098 11089
subst 11077 11084 11078 11090 11099
subst 11077 11078 10432 11083 11100
* 127 4001
* 263 3943
= 11103 4001
refl 11102
law 11105
subst 11104 4001 4002 11068 11106
* 10448 1
* 263 11065
= 11108 11109
spec 11095 263 11096
spec 11110 1 11111
subst 11074 11102 11075 11107 11112
subst 11074 11075 10432 11101 11113
refl 11058
law 11115
subst 11073 11057 10432 11114 11116
subst 11061 11062 10562 11071 11117
* 10558 1
+ 11108 11065
= 11119 11120
* 10717 1
* 10487 1
+ 11123 59
= 11122 11124
all 11125
spec 80 10431 1569
spec 11126 263 11127
spec 11121 1 11128
subst 11056 11058 10562 11118 11129
refl 11053
law 11131
subst 11055 11048 10562 11130 11132
+ 1 11050
= 11051 11134
spec 56 1 1569
refl 11049
law 11137
subst 11135 55 1 11136 11138
subst 11052 11053 10563 11133 11139
* 10559 1
+ 55 11119
= 11141 11142
spec 6811 10554 6812
spec 11143 1 11144
subst 11047 11049 10563 11140 11145
= 10423 64
subst 11147 8668 10555 10792 10426
subst 11044 11045 10563 11146 11148
refl 11041
law 11150
subst 11043 9239 10563 11149 11151
+ 1 10423
= 10429 11153
= 10420 1
= 10420 6819
= 10419 1
= 10419 70
refl 10413
law 11159
subst 11158 8668 10555 10792 11160
subst 11157 10589 10443 10634 11161
refl 10414
law 11163
subst 11156 10413 10443 11162 11164
subst 11155 10471 10436 10509 11165
+ 10414 9239
refl 11167
law 11168
subst 11154 10414 10436 11166 11169
subst 10430 11041 10808 11152 11170
subst 10430 10808 10439 11040 11171
subst 10430 10439 10407 10807 11172
subst 10422 9239 17 10428 11173
subst 10412 10414 576 10418 11174
mp 10408 10409 11175
intro 11176
mp 10405 1569 11177
intro 11178
gen 11179
mp 10399 1569 11180
intro 11181
dne 11182
mp 10396 1569 11183
intro 11184
gen 11185
mp 529 10391 11186
intro 11187
dne 11188
mp 543 10385 11189
intro 11190
intro 11191
intro 11192
gen 11193
gen 11194
gen 11195
gen 11196
gen 11197
mp 553 10378 11198
intro 11199
+ 4814 17
* 727 11201
+ 112 11202
= 11203 1
* 1 1543
* 17 112
* 1 11206
* 112 112
* 17 11208
* 1 11209
+ 17 11206
+ 5 11211
+ 11210 11212
+ 11207 11213
+ 11205 11214
+ 64 11215
* 5 11201
+ 11217 112
* 11218 622
+ 11219 17
= 1 11220
= 11220 1
+ 11210 11211
+ 11207 11223
+ 11205 11224
+ 64 11225
+ 11226 5
* 5 17
* 5 6642
* 112 127
* 5 11230
* 127 127
* 112 11232
* 5 11233
+ 112 11230
+ 11234 11235
+ 11231 11236
+ 11229 11237
+ 11228 11238
+ 11239 17
= 11240 1
+ 11225 5
+ 64 11242
+ 11238 17
+ 11228 11244
+ 11228 1
= 11245 11246
= 11244 1
+ 11224 5
+ 11205 11249
+ 11237 17
+ 11229 11251
+ 11229 1
= 11252 11253
= 11251 1
+ 11223 5
+ 11207 11256
+ 11236 17
+ 11231 11258
+ 11231 1
= 11259 11260
= 11258 1
+ 11211 5
+ 11210 11263
+ 11235 17
+ 11234 11265
+ 11234 1
= 11266 11267
= 11265 1
+ 5 11206
+ 17 11270
+ 112 25
+ 17 113
= 11272 11273
spec 5230 5 5231
spec 11274 11206 11275
+ 11206 5
+ 17 11277
+ 11230 17
+ 112 11279
= 11280 113
+ 11230 1
+ 1 11230
= 11282 11283
spec 15 11206 1569
spec 11284 5 11285
refl 11278
law 11287
subst 11281 11277 11270 11286 11288
+ 11235 1
+ 112 11282
= 11290 11291
spec 5249 11206 5250
spec 11292 5 11293
subst 11269 11278 11271 11289 11294
subst 11269 11271 11212 11276 11295
refl 11264
law 11297
subst 11268 11263 11212 11296 11298
+ 11236 1
+ 11234 11290
= 11300 11301
* 263 263
* 127 11303
* 17 11304
+ 11305 5
+ 11306 1
+ 11305 8
= 11307 11308
all 11309
spec 23 11210 1569
spec 11310 11211 11311
spec 11302 5 11312
subst 11262 11264 11213 11299 11313
refl 11257
law 11315
subst 11261 11256 11213 11314 11316
+ 11237 1
+ 11231 11300
= 11318 11319
* 17 10431
+ 11321 5
+ 11322 1
+ 11321 8
= 11323 11324
all 11325
spec 23 11207 1569
spec 11326 11223 11327
spec 11320 5 11328
subst 11255 11257 11214 11317 11329
refl 11250
law 11331
subst 11254 11249 11214 11330 11332
+ 11238 1
+ 11229 11318
= 11334 11335
* 17 858
+ 11337 5
+ 11338 1
+ 11337 8
= 11339 11340
all 11341
spec 23 11205 1569
spec 11342 11224 11343
spec 11336 5 11344
subst 11248 11250 11215 11333 11345
refl 11243
law 11347
subst 11247 11242 11215 11346 11348
+ 11239 1
+ 11228 11334
= 11350 11351
+ 11277 1
+ 11206 8
= 11353 11354
all 11355
spec 23 64 1569
spec 11356 11225 11357
spec 11352 5 11358
subst 11241 11243 11216 11349 11359
= 11220 42
= 11219 1
+ 11207 17
+ 64 11363
* 11364 5168
+ 11231 112
+ 11228 11366
* 11367 5222
= 11368 1
+ 64 11205
+ 11370 11224
+ 11228 11229
+ 11372 1
+ 11228 11253
= 11373 11374
spec 11356 11205 11357
spec 11375 11224 11376
* 64 5168
* 11363 5168
+ 11378 11379
* 11228 5222
* 11366 5222
+ 11381 11382
= 11383 1
+ 11370 11379
+ 11372 11382
= 11386 11373
= 11382 1
+ 11207 11210
+ 11389 11211
+ 11231 11234
+ 11391 1
+ 11231 11267
= 11392 11393
spec 11326 11210 11327
spec 11394 11211 11395
* 11207 5168
* 17 5168
+ 11397 11398
* 11231 5222
* 112 5222
+ 11400 11401
= 11402 1
+ 11389 11398
+ 11391 11401
= 11405 11392
= 11401 1
+ 10602 11206
* 112 51
+ 11409 11230
= 11410 11283
spec 53 17 1569
refl 11408
law 11413
subst 11411 10602 17 11412 11414
* 112 300
+ 11409 322
= 11416 11417
* 127 8
+ 3935 4382
= 11419 11420
all 11421
spec 74 17 1569
spec 11422 51 11423
spec 11418 112 11424
subst 11407 11408 11211 11415 11425
refl 11404
law 11427
subst 11406 11398 11211 11426 11428
+ 1 11401
= 11402 11430
= 11400 1
* 11207 51
* 11207 112
+ 11433 11434
* 11231 51
* 11231 127
+ 11436 11437
= 11438 1
+ 11207 11434
+ 11231 11437
= 11441 11260
= 11437 1
* 11206 112
* 1 11444
* 11230 127
* 5 11446
= 11447 59
* 11230 1
* 112 4382
= 11449 11450
all 5110
spec 86 17 1569
spec 11452 112 11453
spec 11451 112 11454
refl 11445
law 11456
subst 11448 11444 11209 11455 11457
* 11231 1
* 5 11449
= 11459 11460
spec 85 11206 5096
spec 11461 112 11462
subst 11443 11445 11210 11458 11463
refl 11440
law 11465
subst 11442 11434 11210 11464 11466
+ 1 11437
= 11438 11468
spec 53 11207 1569
refl 11435
law 11471
subst 11469 11433 11207 11470 11472
subst 11439 11440 11389 11467 11473
* 11231 300
+ 11436 11459
= 11475 11476
* 11321 8
* 11321 5
* 11321 1
+ 11479 11480
= 11478 11481
all 11482
spec 74 11207 1569
spec 11483 51 11484
spec 11477 112 11485
subst 11432 11435 11389 11474 11486
refl 11399
law 11488
subst 11431 11397 11389 11487 11489
subst 11403 11404 11390 11429 11490
* 11366 1
+ 11459 322
= 11492 11493
* 11322 1
+ 11480 59
= 11495 11496
all 11497
spec 80 11207 1569
spec 11498 17 11499
spec 11494 5168 11500
subst 11388 11399 11390 11491 11501
subst 11388 11390 11224 11396 11502
refl 11385
law 11504
subst 11387 11379 11224 11503 11505
+ 1 11382
= 11383 11507
= 11381 1
* 64 51
* 64 112
+ 11510 11511
* 11228 51
* 11228 127
+ 11513 11514
= 11515 1
+ 64 11511
+ 11228 11514
= 11518 11246
* 11228 1
* 5 70
= 11520 11521
spec 85 5 5096
spec 11522 112 11523
refl 11517
law 11525
subst 11519 11511 11205 11524 11526
+ 1 11514
= 11515 11528
spec 53 64 1569
refl 11512
law 11531
subst 11529 11510 64 11530 11532
subst 11516 11517 11370 11527 11533
* 11228 300
+ 11513 11520
= 11535 11536
* 11206 8
* 11206 5
* 11206 1
+ 11539 11540
= 11538 11541
all 11542
spec 74 64 1569
spec 11543 51 11544
spec 11537 112 11545
subst 11509 11512 11370 11534 11546
refl 11380
law 11548
subst 11508 11378 11370 11547 11549
subst 11384 11385 11371 11506 11550
* 11367 1
+ 11520 11492
= 11552 11553
* 11277 1
+ 11540 59
= 11555 11556
all 11557
spec 80 64 1569
spec 11558 11363 11559
spec 11554 5168 11560
subst 11369 11380 11371 11551 11561
subst 11369 11371 11226 11377 11562
* 11364 367
* 11367 622
= 11565 11552
refl 11564
law 11567
subst 11566 367 5168 6839 11568
* 1 622
= 11219 11570
= 11218 1
+ 64 11207
+ 11573 17
+ 11228 11231
+ 11575 1
+ 11228 11260
= 11576 11577
spec 11356 11207 11357
spec 11578 17 11579
= 11218 5194
= 11217 1
* 1 11270
* 5 25
+ 11228 59
= 11584 11585
spec 73 5 10652
spec 11586 11206 11587
= 11217 59
= 11201 1
= 11201 42
spec 5101 17 5102
refl 509
law 11593
subst 11591 417 11206 11592 11594
subst 11590 11277 11270 11286 11595
refl 512
law 11597
subst 11589 509 11270 11596 11598
subst 11582 11583 11573 11588 11599
refl 513
law 11601
subst 11581 512 11573 11600 11602
subst 11572 11574 11364 11580 11603
refl 514
law 11605
subst 11571 513 11364 11604 11606
subst 11362 11564 11365 11569 11607
subst 11362 11365 11226 11563 11608
refl 515
law 11610
subst 11361 514 11226 11609 11611
subst 11222 11227 11216 11360 11612
subst 11221 515 11216 11613 11611
+ 11210 11270
+ 11207 11615
+ 11205 11616
+ 64 11617
+ 17 11618
+ 17 11230
+ 11234 11620
+ 11231 11621
+ 11229 11622
+ 11228 11623
+ 112 11624
= 11625 1
+ 17 11617
+ 64 11627
+ 112 11623
+ 11228 11629
= 11630 11246
= 11629 1
+ 17 11616
+ 11205 11633
+ 112 11622
+ 11229 11635
= 11636 11253
= 11635 1
+ 17 11615
+ 11207 11639
+ 112 11621
+ 11231 11641
= 11642 11260
= 11641 1
+ 11210 11271
+ 112 11620
+ 11234 11646
= 11647 11267
refl 11645
law 11649
subst 11648 11271 11212 11276 11650
+ 112 11267
+ 11234 113
= 11652 11653
spec 5230 11210 5231
spec 11654 11270 11655
subst 11644 11645 11213 11651 11656
refl 11640
law 11658
subst 11643 11639 11213 11657 11659
+ 112 11260
+ 11231 113
= 11661 11662
spec 5230 11207 5231
spec 11663 11615 11664
subst 11638 11640 11214 11660 11665
refl 11634
law 11667
subst 11637 11633 11214 11666 11668
+ 112 11253
+ 11229 113
= 11670 11671
spec 5230 11205 5231
spec 11672 11616 11673
subst 11632 11634 11215 11669 11674
refl 11628
law 11676
subst 11631 11627 11215 11675 11677
+ 112 11246
+ 11228 113
= 11679 11680
spec 5230 64 5231
spec 11681 11617 11682
subst 11626 11628 11216 11678 11683
= 11203 113
= 11202 1
+ 1 1036
+ 51 11687
* 11688 11270
+ 5 1275
+ 51 11690
* 11691 11620
= 11692 1
+ 11205 11389
+ 64 11694
+ 11270 11695
+ 11229 11391
+ 11228 11697
+ 11620 11698
= 11699 1
+ 11210 11206
+ 11207 11701
+ 11205 11702
+ 64 11703
+ 5 11704
+ 11234 11230
+ 11231 11706
+ 11229 11707
+ 11228 11708
+ 17 11709
= 11710 1
+ 5 11703
+ 64 11712
+ 17 11708
+ 11228 11714
= 11715 11246
= 11714 1
+ 5 11702
+ 11205 11718
+ 17 11707
+ 11229 11720
= 11721 11253
= 11720 1
+ 5 11701
+ 11207 11724
+ 17 11706
+ 11231 11726
= 11727 11260
+ 17 11267
+ 11234 25
= 11729 11730
spec 10839 11210 10840
spec 11731 11206 11732
refl 11725
law 11734
subst 11728 11724 11615 11733 11735
+ 17 11260
+ 11231 25
= 11737 11738
spec 10839 11207 10840
spec 11739 11701 11740
subst 11723 11725 11616 11736 11741
refl 11719
law 11743
subst 11722 11718 11616 11742 11744
+ 17 11253
+ 11229 25
= 11746 11747
spec 10839 11205 10840
spec 11748 11702 11749
subst 11717 11719 11617 11745 11750
refl 11713
law 11752
subst 11716 11712 11617 11751 11753
+ 17 11246
+ 11228 25
= 11755 11756
spec 10839 64 10840
spec 11757 11703 11758
subst 11711 11713 11618 11754 11759
+ 11206 11695
+ 5 11761
+ 11230 11698
+ 17 11763
= 11764 25
= 11763 1
+ 11206 11694
+ 64 11767
+ 11230 11697
+ 11228 11769
= 11770 11246
= 11769 1
+ 11206 11389
+ 11205 11773
+ 11230 11391
+ 11229 11775
= 11776 11253
= 11775 1
+ 11206 11210
+ 11207 11779
+ 11230 11234
+ 11231 11781
= 11782 11260
spec 11284 11210 11285
refl 11780
law 11785
subst 11783 11779 11701 11784 11786
+ 11230 11260
+ 11231 11282
= 11788 11789
+ 10431 8
+ 10431 1
+ 5 11792
= 11791 11793
all 11794
spec 34 11206 1569
spec 11795 11207 11796
spec 11790 11210 11797
subst 11778 11780 11702 11787 11798
refl 11774
law 11800
subst 11777 11773 11702 11799 11801
+ 11230 11253
+ 11229 11282
= 11803 11804
spec 11795 11205 11796
spec 11805 11389 11806
subst 11772 11774 11703 11802 11807
refl 11768
law 11809
subst 11771 11767 11703 11808 11810
+ 11230 11246
+ 11228 11282
= 11812 11813
spec 11795 64 11796
spec 11814 11694 11815
subst 11766 11768 11704 11811 11816
refl 11762
law 11818
subst 11765 11761 11704 11817 11819
+ 11620 1
+ 17 11282
= 11821 11822
spec 10505 11206 10506
spec 11823 11695 11824
subst 11700 11762 11705 11820 11825
subst 11700 11705 11618 11760 11826
* 51 11270
* 11687 11270
+ 11828 11829
* 51 11620
* 11690 11620
+ 11831 11832
= 11833 1
+ 11270 11829
+ 11620 11832
= 11836 11821
= 11832 1
+ 11205 11210
+ 11573 11839
+ 11229 11234
+ 11575 11841
= 11842 1
+ 11207 11839
+ 64 11844
+ 11231 11841
+ 11228 11846
= 11847 11246
+ 11231 11253
+ 11229 11260
= 11849 11850
+ 11321 1
+ 5 11852
= 11324 11853
all 11854
spec 34 11207 1569
spec 11855 11205 11856
spec 11851 11210 11857
refl 11845
law 11859
subst 11848 11844 11694 11858 11860
spec 11578 11839 11579
subst 11843 11845 11695 11861 11862
* 1036 11270
+ 11583 11864
* 5 11620
* 1275 11620
+ 11866 11867
= 11868 1
+ 11573 11864
+ 11575 11867
= 11871 11576
= 11867 1
* 1036 5
* 1036 11206
+ 11874 11875
* 1275 17
* 1275 11230
+ 11877 11878
= 11879 1
+ 11205 11875
+ 11229 11878
= 11882 11253
= 11878 1
* 112 11206
* 1 11885
* 127 11230
* 5 11887
= 11888 59
= 11887 1
* 417 112
* 4814 127
= 11892 5100
refl 11891
law 11894
subst 11893 417 11206 11592 11895
= 1 11892
* 4814 1
* 127 322
= 11898 11899
spec 5115 17 5116
spec 11900 112 11901
subst 11897 11891 11885 11902 11895
subst 11890 11891 11444 11896 11903
subst 11890 11444 11209 11455 11904
refl 11886
law 11906
subst 11889 11885 11209 11905 11907
spec 5095 11206 5097
subst 11884 11886 11210 11908 11909
refl 11881
law 11911
subst 11883 11875 11210 11910 11912
+ 1 11878
= 11879 11914
= 11877 1
* 1 148
* 5 146
= 11918 59
refl 11917
law 11920
subst 11919 148 1543 6650 11921
spec 5095 5 5097
subst 11916 11917 11205 11922 11923
refl 11876
law 11925
subst 11915 11874 11205 11924 11926
subst 11880 11881 11839 11913 11927
* 1275 25
+ 11877 5093
= 11929 11930
* 3794 8
* 3794 5
* 3794 1
+ 11933 11934
= 11932 11935
all 11936
spec 74 1036 1569
spec 11937 5 11938
spec 11931 11206 11939
subst 11873 11876 11839 11928 11940
refl 11870
law 11942
subst 11872 11864 11839 11941 11943
+ 1 11867
= 11868 11945
refl 11865
law 11947
subst 11946 11583 11573 11588 11948
subst 11869 11870 11840 11944 11949
* 11690 1
+ 59 5093
= 11951 11952
spec 79 1036 10678
spec 11953 11270 11954
subst 11838 11865 11840 11950 11955
subst 11838 11840 11695 11863 11956
refl 11835
law 11958
subst 11837 11829 11695 11957 11959
+ 1 11832
= 11833 11961
= 11831 1
* 51 11206
+ 229 11964
* 51 11230
+ 3830 11966
= 11967 1
+ 5 11964
+ 17 11966
= 11970 25
spec 56 11206 1569
refl 11969
law 11973
subst 11971 11964 11206 11972 11974
+ 1 11966
= 11967 11976
refl 11965
law 11978
subst 11977 229 5 3888 11979
subst 11968 11969 11270 11975 11980
* 51 25
+ 3830 55
= 11982 11983
* 51 8
+ 229 55
= 11985 11986
all 11987
spec 74 51 1569
spec 11988 5 11989
spec 11984 11206 11990
subst 11963 11965 11270 11981 11991
refl 11830
law 11993
subst 11962 11828 11270 11992 11994
subst 11834 11835 11696 11960 11995
* 11691 1
+ 55 11951
= 11997 11998
spec 6811 11687 6812
spec 11999 11270 12000
subst 11693 11830 11696 11996 12001
subst 11693 11696 11618 11827 12002
* 11688 509
* 11691 11201
= 12005 11997
refl 12004
law 12007
subst 12006 509 11270 11596 12008
* 1 11201
= 11202 12010
= 727 1
+ 11687 51
+ 11690 51
= 12014 1
+ 51 1036
+ 1 12016
+ 5 300
+ 51 8
= 12018 12019
spec 34 1 1569
spec 33 51 12021
spec 12020 1036 12022
+ 1036 51
+ 1 12024
+ 1275 51
+ 5 12026
= 12027 8
+ 1275 1
+ 1 1275
= 12029 12030
spec 15 1036 1569
spec 12031 51 12032
refl 12025
law 12034
subst 12028 12024 12016 12033 12035
+ 11690 1
+ 5 12029
= 12037 12038
spec 22 1036 10548
spec 12039 51 12040
subst 12015 12025 12017 12036 12041
subst 12015 12017 11688 12023 12042
s 11687
= 1 12014
+ 11687 0
s 12046
+ 11690 0
s 12048
= 12049 193
add0 11687
law 12051
refl 12047
law 12053
subst 12050 12046 11687 12052 12054
addS 11687 0
law 12056
subst 12015 12047 12044 12055 12057
refl 12013
law 12059
subst 12045 12013 12044 12058 12060
= 727 193
= 629 1
* 5168 1
* 5222 5
= 12065 1
+ 55 322
+ 229 3935
= 12068 1
+ 1 322
+ 5 3935
= 12071 8
refl 12070
law 12073
subst 12072 322 1036 5103 12074
+ 1 3935
= 12068 12076
refl 12067
law 12078
subst 12077 55 1 11136 12079
subst 12069 12070 11687 12075 12080
spec 6807 1 6813
subst 12066 12067 11687 12081 12082
= 629 64
refl 372
law 12085
subst 12084 367 5168 6839 12086
subst 12063 12064 11687 12083 12087
refl 508
law 12089
subst 12062 372 11687 12088 12090
subst 12012 12044 12013 12061 12091
subst 12012 12013 11688 12043 12092
refl 510
law 12094
subst 12011 508 11688 12093 12095
subst 11686 12004 11689 12009 12096
subst 11686 11689 11618 12003 12097
refl 511
law 12099
subst 11685 510 11618 12098 12100
subst 11204 11619 11216 11684 12101
subst 11204 11216 515 11614 12102
gen 12103
gen 12104
gen 12105
gen 12106
mp 520 11200 12107
intro 12108
imp 487 9976
all 12110
imp 12111 89
all 12112
imp 12113 89
imp 204 12114
all 12115
spec 12115 1 1569
spec 92 1 1569
mp 92 12117 12118
intro 12119
imp 371 9976
all 12121
imp 12122 89
all 12123
imp 12124 89
imp 219 12125
imp 12115 12126
all 12127
= 7 0
imp 12129 89
all 12130
imp 12131 89
imp 12132 498
all 12133
imp 12134 89
all 12135
imp 12136 89
imp 97 12137
ind 12115
* 6 112
s 12140
* 12141 1
* 249 0
s 12143
= 12142 12144
imp 12145 89
all 12146
imp 12147 89
imp 12132 12148
all 12149
spec 12135 0 1569
imp 97 186
imp 247 12152
spec 1629 0 1630
spec 12153 1 12154
mp 12132 12155 1569
mp 97 12156 2691
mp 180 1616 12157
intro 12158
dne 12159
intro 12160
gen 12161
mp 12150 12151 12162
intro 12163
intro 12164
mp 12138 12139 12165
spec 9198 5 9199
mp 102 12167 9201
mp 219 12168 1569
mp 204 1569 12169
= 7 622
imp 12171 89
all 12172
imp 12173 89
* 8699 17
s 12175
= 9986 12176
imp 12177 89
all 12178
imp 12179 89
imp 12174 12180
all 12181
imp 12182 89
all 12183
imp 12184 89
* 448 5
= 12186 10177
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
* 578 5
= 12193 10188
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 1421 12200
imp 1994 12201
imp 8697 12202
imp 1227 12203
imp 2001 8743
imp 313 12205
all 12206
* 746 5
s 10213
= 12208 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 219 12216
imp 1970 12217
imp 12207 12218
imp 2026 12219
all 12220
= 59 751
imp 12222 89
all 12223
imp 12224 89
imp 432 12225
imp 313 12226
all 12227
* 779 5
* 7999 1
s 12230
= 12229 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 219 12238
imp 443 12239
imp 12228 12240
imp 2071 12241
all 12242
all 12243
spec 464 112 1569
spec 12244 17 12245
spec 12221 17 12246
spec 12204 5 12247
mp 428 12248 1569
mp 439 12249 1569
mp 2346 12250 2593
mp 801 12251 1569
= 7 624
imp 12253 89
all 12254
imp 12255 89
* 10318 17
s 12257
= 10346 12258
imp 12259 89
all 12260
imp 12261 89
imp 12256 12262
all 12263
imp 12264 89
all 12265
imp 12266 89
= 7 850
imp 12268 89
all 12269
imp 12270 89
* 8948 1
* 8979 17
s 12273
= 12272 12274
imp 12275 89
all 12276
imp 12277 89
imp 12271 12278
all 12279
imp 12280 89
all 12281
imp 12282 89
* 127 12258
+ 12284 17
* 10318 12285
s 12286
= 10346 12287
imp 12288 89
all 12289
imp 12290 89
imp 12256 12291
all 12292
* 17 10177
+ 12294 1
spec 12281 12295 1569
* 779 1
= 12297 5
imp 12298 89
all 12299
imp 12300 89
s 10423
* 10035 12302
* 112 12302
+ 12304 5
* 8699 12305
s 12306
= 1 12287
* 10318 1
s 12309
* 127 12310
+ 12311 1
* 10318 12312
s 12313
* 10320 12310
= 12314 12315
* 8979 1
s 12317
* 5 12318
+ 12319 1
* 8979 12320
s 12321
* 8979 5
s 12323
* 12324 12318
= 12322 12325
all 12326
spec 475 8699 1569
spec 12327 112 12328
spec 12316 5 12329
refl 12307
law 12331
subst 12308 12307 12303 12330 12332
= 1 127
imp 12334 89
* 10320 12258
= 10346 12336
imp 12337 89
all 12338
imp 12339 89
* 8979 263
s 12341
= 12297 12342
imp 12343 89
all 12344
imp 12345 89
* 12342 5
= 12297 12347
imp 12348 89
all 12349
imp 12350 89
imp 12346 12351
= 10270 17
imp 12353 89
all 12354
imp 12355 89
= 10270 69
imp 12357 89
all 12358
imp 12359 89
imp 12356 12360
all 12361
* 193 576
s 12363
spec 333 12364 1569
spec 12362 10035 12365
spec 12352 12302 12366
= 12272 12342
imp 12368 89
all 12369
imp 12370 89
imp 1499 12371
spec 12372 1 1569
spec 210 1 1569
spec 209 127 12374
spec 336 1 1569
spec 335 127 12376
mp 12256 12377 1569
mp 1359 12375 12378
mp 12335 12379 1569
mp 2859 12373 12380
mp 10350 12367 12381
mp 12340 1569 12382
intro 12383
* 8979 112
s 12385
* 12342 12386
= 12272 12387
imp 12388 89
all 12389
imp 12390 89
subst 3493 1 127 1569 3610
* 850 751
s 12393
* 12394 1
= 12395 5
imp 12396 89
all 12397
imp 12398 89
* 12302 10035
= 1 12336
* 10320 1
* 1 10320
= 12402 12403
spec 66 10035 1569
spec 12404 12302 12405
refl 12303
law 12407
subst 12401 12303 12400 12406 12408
* 7969 1
= 12410 12258
imp 12411 89
all 12412
imp 12413 89
= 12395 12386
imp 12415 89
all 12416
imp 12417 89
* 12386 5
= 12395 12419
imp 12420 89
all 12421
imp 12422 89
imp 12418 12423
* 1681 784
s 12425
* 12426 1
= 12427 17
imp 12428 89
all 12429
imp 12430 89
= 12427 69
imp 12432 89
all 12433
imp 12434 89
imp 12431 12435
all 12436
spec 333 7940 1569
spec 12437 12302 12438
spec 12424 10035 12439
* 7940 17
= 12441 12302
spec 12412 17 1569
mp 12442 12443 1569
intro 12444
mp 12414 12440 12445
subst 12399 12400 12303 12409 12446
subst 12391 127 1 12392 12447
mp 12340 1569 12448
intro 12449
mp 12335 12384 12450
intro 12451
dne 12452
subst 12301 12303 12307 12333 12453
intro 12454
gen 12455
mp 12293 12296 12456
intro 12457
mp 12283 1569 12458
intro 12459
gen 12460
mp 12189 1569 12461
intro 12462
dne 12463
mp 12267 1569 12464
intro 12465
gen 12466
mp 12192 12252 12467
intro 12468
dne 12469
mp 12185 1569 12470
intro 12471
gen 12472
mp 12113 12170 12473
intro 12474
dne 12475
intro 12476
intro 12477
gen 12478
mp 12128 12166 12479
mp 12116 12120 12480
intro 12481
intro 12482
gen 12483
gen 12484
mp 507 12109 12485
intro 12486
* 17 6604
+ 12488 5
* 112 12489
s 12490
= 12491 1
* 17 17
* 5 12493
* 1 12494
+ 6816 11228
+ 12495 12496
+ 51 12497
s 417
* 12499 6604
= 1 12500
= 12500 1
+ 51 11228
+ 51 6816
* 12503 12504
+ 51 11206
* 12506 6638
= 12507 1
+ 12495 11228
+ 12504 12509
* 5 11209
+ 12511 11206
+ 6638 12512
= 12513 1
+ 6816 12509
+ 51 12515
+ 1543 12512
+ 51 12517
= 12518 300
+ 12511 1
+ 1543 12520
+ 1543 1
+ 12511 12522
= 12521 12523
+ 6642 8
+ 5 6643
= 12525 12526
all 12527
spec 34 6816 1569
spec 12528 12495 12529
spec 12524 11228 12530
refl 12516
law 12532
subst 12519 12515 12497 12531 12533
+ 6638 1
+ 51 12522
= 12535 12536
+ 3861 1
= 12538 12019
all 12539
spec 23 51 1569
spec 12540 6816 12541
spec 12537 12509 12542
subst 12514 12516 12498 12534 12543
* 51 12504
* 11228 12504
+ 12545 12546
* 51 6638
* 11206 6638
+ 12548 12549
= 12550 1
+ 12504 12546
+ 6638 12549
= 12553 12535
= 12549 1
+ 11228 12495
+ 11206 1
+ 1 11206
= 12557 12558
spec 15 11228 1569
spec 12559 12495 12560
* 11228 6816
+ 11513 12562
* 11206 51
* 11206 1543
+ 12564 12565
= 12566 1
+ 11228 12562
+ 11206 12565
= 12569 12557
= 12565 1
* 1 12493
* 5 12572
* 5 11208
* 17 12574
= 12575 1
* 64 12493
spec 11522 12493 11523
* 59 12493
* 69 11208
* 1 11208
= 12580 12581
= 70 6816
spec 66 5 1569
spec 12583 1 12584
refl 12579
law 12586
subst 12582 59 64 12585 12587
= 1 12580
* 148 1
* 112 59
= 12590 12591
all 12592
spec 86 5 1569
spec 12593 1 12594
spec 84 12493 12595
subst 12589 12579 12573 12596 12587
subst 12576 12579 12577 12588 12597
subst 12576 12577 12495 12578 12598
* 17 6816
* 5 12600
* 112 1543
* 17 12602
= 12603 70
= 12602 1
* 6816 17
* 1543 1
* 5 322
= 12607 12608
spec 85 17 5096
spec 12609 17 12610
* 70 17
* 148 112
= 12613 1036
= 322 1036
spec 66 17 1569
spec 12615 1 12616
refl 12612
law 12618
subst 12614 70 6816 12617 12619
= 1 12613
spec 11452 1 11453
spec 12592 17 12622
subst 12621 12612 12600 12623 12619
subst 12605 12612 12606 12620 12624
subst 12605 12606 12572 12611 12625
refl 12601
law 12627
subst 12604 12600 12572 12626 12628
* 17 322
= 11540 12630
spec 12593 17 12594
spec 12631 6816 12632
subst 12571 12601 12573 12629 12633
subst 12571 12573 12495 12599 12634
refl 12568
law 12636
subst 12570 12562 12495 12635 12637
+ 1 12565
= 12566 12639
spec 53 11228 1569
refl 12563
law 12642
subst 12640 11513 11228 12641 12643
subst 12567 12568 12556 12638 12644
* 11206 300
+ 12564 11540
= 12646 12647
* 11230 8
* 11230 5
+ 12650 11449
= 12649 12651
all 12652
spec 74 11228 1569
spec 12653 51 12654
spec 12648 6816 12655
subst 12555 12563 12556 12645 12656
subst 12555 12556 12509 12561 12657
refl 12552
law 12659
subst 12554 12546 12509 12658 12660
+ 1 12549
= 12550 12662
= 12548 1
* 51 51
* 51 6816
+ 12665 12666
* 51 1543
+ 12665 12668
= 12669 1
+ 51 12666
+ 51 12668
= 12672 300
spec 56 6816 1569
refl 12671
law 12675
subst 12673 12666 6816 12674 12676
+ 1 12668
= 12669 12678
spec 56 51 1569
refl 12667
law 12681
subst 12679 12665 51 12680 12682
subst 12670 12671 12504 12677 12683
* 51 300
+ 12665 55
= 12685 12686
spec 11988 51 11989
spec 12687 6816 12688
subst 12664 12667 12504 12684 12689
refl 12547
law 12691
subst 12663 12545 12504 12690 12692
subst 12551 12552 12510 12661 12693
* 12506 1
+ 55 11540
= 12695 12696
spec 6811 11228 6812
spec 12697 12504 12698
subst 12508 12547 12510 12694 12699
subst 12508 12510 12498 12544 12700
* 12503 466
* 12506 6604
= 12703 12695
= 6604 1
+ 6816 51
+ 1 1543
= 12522 12707
spec 15 6816 1569
spec 12708 51 12709
s 6816
= 1 6641
= 6641 1
+ 6816 0
s 12714
= 6661 193
add0 6816
law 12717
refl 12715
law 12719
subst 12716 12714 6816 12718 12720
addS 6816 0
law 12722
subst 12713 12715 12711 12721 12723
refl 12706
law 12725
subst 12712 12706 12711 12724 12726
= 6604 193
refl 466
law 12729
subst 12728 70 6816 12617 12730
subst 12705 12711 12706 12727 12731
subst 12705 12706 12504 12710 12732
refl 12702
law 12734
subst 12704 466 12504 12733 12735
* 1 6604
= 12500 12737
= 12499 1
+ 11228 51
spec 12559 51 12560
s 11228
+ 11206 51
= 1 12743
= 12743 1
+ 11228 0
s 12746
+ 11206 0
s 12748
= 12749 193
add0 11228
law 12751
refl 12747
law 12753
subst 12750 12746 11228 12752 12754
addS 11228 0
law 12756
subst 12745 12747 12742 12755 12757
refl 12740
law 12759
subst 12744 12740 12742 12758 12760
= 12499 193
spec 12615 5 12616
refl 471
law 12764
subst 12762 69 11228 12763 12765
subst 12739 12742 12740 12761 12766
subst 12739 12740 12503 12741 12767
refl 472
law 12769
subst 12738 471 12503 12768 12770
subst 12502 12702 12505 12736 12771
subst 12502 12505 12498 12701 12772
subst 12501 472 12498 12773 12770
+ 12497 51
+ 1543 11206
+ 12511 12776
+ 12777 51
= 12778 1
+ 51 12496
+ 12495 12780
+ 12511 300
+ 51 12520
= 12782 12783
* 17 11233
+ 12785 8
+ 12785 1
+ 5 12787
= 12786 12788
all 12789
spec 34 12495 1569
spec 12790 51 12791
spec 12784 12496 12792
+ 12496 51
+ 12495 12794
+ 12776 51
+ 12511 12796
= 12797 12520
= 12796 1
+ 6816 12503
+ 1543 300
= 12801 12536
spec 12528 51 12529
spec 12802 11228 12803
+ 6816 12740
+ 1543 12743
= 12806 12522
refl 12805
law 12808
subst 12807 12740 12503 12741 12809
+ 12776 1
+ 1543 12557
= 12811 12812
+ 6642 5
+ 12814 1
= 12815 12525
all 12816
spec 23 6816 1569
spec 12817 11228 12818
spec 12813 51 12819
subst 12799 12805 12800 12810 12820
subst 12799 12800 12780 12804 12821
refl 12795
law 12823
subst 12798 12794 12780 12822 12824
+ 12777 1
+ 12511 12811
= 12826 12827
+ 12785 5
+ 12829 1
= 12830 12786
all 12831
spec 23 12495 1569
spec 12832 12496 12833
spec 12828 51 12834
subst 12779 12795 12781 12825 12835
subst 12779 12781 12498 12793 12836
s 12497
= 1 12778
+ 12497 0
s 12840
+ 12777 0
s 12842
= 12843 193
add0 12497
law 12845
refl 12841
law 12847
subst 12844 12840 12497 12846 12848
addS 12497 0
law 12850
subst 12779 12841 12838 12849 12851
refl 12775
law 12853
subst 12839 12775 12838 12852 12854
= 12491 193
= 12490 1
* 1 11228
+ 12858 5
+ 1 12859
* 17 12860
* 5 11206
+ 12862 17
+ 5 12863
* 112 12864
= 12865 1
* 17 12859
+ 70 12867
* 112 12863
+ 148 12869
= 12870 1
+ 6816 12867
+ 1543 12869
= 12873 12522
= 12869 1
* 17 12858
+ 12876 69
* 112 12862
+ 12878 417
= 12879 1
+ 12495 69
+ 12511 417
= 12882 12520
refl 12881
law 12884
subst 12883 69 11228 12763 12885
+ 1 417
= 12879 12887
= 12878 1
* 17 11228
* 1 12890
* 5 11885
= 12892 59
= 11885 1
* 11228 17
spec 12631 17 12632
* 69 17
= 11891 1036
refl 12897
law 12899
subst 12898 69 11228 12763 12900
= 1 11891
* 417 1
* 112 70
= 12903 12904
spec 11452 5 11453
spec 12905 17 12906
subst 12902 12897 12890 12907 12900
subst 12894 12897 12895 12901 12908
subst 12894 12895 12494 12896 12909
refl 12891
law 12911
subst 12893 12890 12494 12910 12912
* 6816 11228
spec 12609 11228 12610
* 70 11228
* 148 11206
= 12917 11207
refl 12916
law 12919
subst 12918 70 6816 12617 12920
= 1 12917
spec 12592 11228 12622
subst 12922 12916 12876 12923 12920
subst 12889 12916 12914 12921 12924
subst 12889 12914 12891 12915 12925
subst 12889 12891 12495 12913 12926
refl 12877
law 12928
subst 12888 12876 12495 12927 12929
subst 12880 12881 12509 12886 12930
+ 12862 1
* 112 12932
+ 12878 322
= 12933 12934
spec 11422 12858 11423
spec 12935 5 12936
subst 12875 12877 12509 12931 12937
refl 12872
law 12939
subst 12874 12867 12509 12938 12940
+ 1 12869
= 12870 12942
refl 12868
law 12944
subst 12943 70 6816 12617 12945
subst 12871 12872 12515 12941 12946
spec 11422 1 11423
spec 10615 12859 12948
subst 12866 12868 12515 12947 12949
subst 12866 12515 12497 12531 12950
= 12490 322
= 12489 1
+ 12859 1
+ 12863 5
= 12955 1
+ 12858 13
+ 12862 8
+ 5 12932
= 12958 12959
* 17 11230
+ 12961 8
+ 12961 1
+ 5 12963
= 12962 12964
all 12965
spec 34 12858 1569
spec 12966 1 12967
spec 12960 5 12968
+ 12858 8
+ 12862 18
= 12971 12932
refl 12970
law 12973
subst 12972 8 13 10797 12974
+ 12863 1
+ 12862 25
= 12976 12977
+ 12961 5
+ 12979 1
= 12980 12962
all 12981
spec 23 12858 1569
spec 12982 5 12983
spec 12978 1 12984
subst 12956 12970 12957 12975 12985
subst 12956 12957 12860 12969 12986
= 12489 13
= 12488 1
* 5 12504
* 17 6638
= 12991 1
+ 5 12858
spec 3865 12858 3866
* 5 6816
+ 10599 12995
* 17 1543
+ 10602 12997
= 12998 1
+ 5 12995
+ 17 12997
= 13001 25
= 12997 1
* 64 17
spec 11522 17 11523
* 59 17
* 69 112
= 13007 1036
refl 13006
law 13009
subst 13008 59 64 12585 13010
= 1 13007
spec 84 17 12595
subst 13012 13006 12995 13013 13010
subst 13003 13006 13004 13011 13014
subst 13003 13004 12858 13005 13015
refl 13000
law 13017
subst 13002 12995 12858 13016 13018
+ 1 12997
= 12998 13020
refl 12996
law 13022
subst 13021 10599 5 4893 13023
subst 12999 13000 12993 13019 13024
spec 10631 6816 10632
subst 12992 12996 12993 13025 13026
subst 12992 12993 12859 12994 13027
= 12488 70
refl 467
law 13030
subst 13029 466 12504 12733 13031
subst 12989 12990 12859 13028 13032
refl 468
law 13034
subst 12988 467 12859 13033 13035
subst 12953 12954 12860 12987 13036
refl 469
law 13038
subst 12952 468 12860 13037 13039
subst 12857 12861 12497 12951 13040
refl 470
law 13042
subst 12856 469 12497 13041 13043
subst 12492 12838 12775 12855 13044
subst 12492 12775 12498 12837 13045
subst 12492 12498 472 12774 13046
gen 13047
gen 13048
gen 13049
mp 476 12487 13050
intro 13051
* 7318 5
* 7940 1
s 13054
= 13053 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
= 58 263
imp 13063 89
all 13064
spec 8696 193 1569
spec 304 1 1569
mp 304 13066 13067
imp 696 186
imp 2956 13069
spec 1629 17 1630
spec 13070 112 13071
+ 193 5
= 13073 17
spec 485 5 1569
+ 6 17
= 13076 1
+ 51 13
+ 168 5
= 1 13079
= 13079 1
+ 5166 5
= 13082 1
+ 51 18
= 13084 300
refl 12019
law 13086
subst 13085 8 13 10797 13087
+ 5166 1
+ 51 25
= 13089 13090
spec 12540 5 12541
spec 13091 1 13092
subst 13083 12019 13078 13088 13093
= 13079 13
refl 7
law 13096
subst 13095 6 3861 3895 13097
subst 13081 12538 13078 13094 13098
subst 13080 7 13078 13099 13097
+ 300 5
spec 12540 1 12541
spec 12539 5 13102
= 13076 42
= 6 1
spec 15 1 1569
spec 14 51 13106
= 1 3864
= 3864 1
+ 1 0
s 13110
= 3872 193
add0 1
law 13113
refl 13111
law 13115
subst 13112 13110 1 13114 13116
addS 1 0
law 13118
subst 13109 13111 193 13117 13119
refl 6648
law 13121
subst 13108 6648 193 13120 13122
subst 13105 6648 300 13107 13123
refl 13073
law 13125
subst 13104 193 300 13124 13126
subst 13077 13101 13078 13103 13127
subst 13077 13078 7 13100 13128
subst 13077 7 17 1569 13129
mp 13074 13075 13130
intro 13131
mp 487 13072 13132
mp 3401 13133 1569
mp 1421 13068 13134
* 8838 5
s 12410
= 13136 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
* 7318 1
* 7317 7317
* 7317 13146
s 13147
= 13145 13148
imp 13149 89
all 13150
= 300 7317
imp 13152 89
all 13153
imp 13154 89
spec 415 444 1569
= 300 629
imp 13157 89
all 13158
imp 13159 89
imp 313 13160
imp 10125 13161
spec 320 168 1569
spec 13162 263 13163
mp 10121 13164 10156
mp 2026 13165 1569
mp 13155 13156 13166
* 624 751
s 13168
* 13169 5
s 12395
= 13170 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
* 622 8837
* 6567 13179
+ 13180 5
* 8838 13181
= 13182 13137
imp 13183 89
all 13184
imp 13185 89
* 367 7317
* 3528 13187
+ 13188 1
spec 13176 13189 1569
* 7318 13189
* 7940 13188
s 13192
= 13191 13193
spec 13184 13188 1569
= 13182 1
* 7318 13188
+ 13197 13145
* 8838 13180
+ 13199 13136
= 13200 1
+ 13197 13148
* 8837 8837
* 8837 13203
s 13204
+ 13199 13205
= 13206 1
* 577 13188
s 13208
+ 13197 13209
* 7878 13180
s 13211
+ 13199 13212
= 13213 1
+ 7318 577
* 13215 13188
s 13216
+ 8838 7878
* 13218 13180
s 13219
* 1 13180
s 13221
= 13220 13222
= 1 7969
= 7969 1
+ 367 168
* 13226 576
s 13227
+ 622 367
* 13229 583
s 13230
= 13231 1
+ 7317 577
s 13233
= 1 13218
+ 8838 1
+ 8837 1
s 13237
= 13236 13238
spec 11 7317 1569
spec 13239 577 13240
refl 13215
law 13242
subst 13235 13215 13234 13241 13243
= 13231 193
* 13229 1
+ 632 372
= 13246 13247
+ 624 5
* 13249 1
+ 9426 59
= 13250 13251
all 13252
spec 80 367 1569
spec 13253 168 13254
spec 13248 576 13255
refl 13228
law 13257
subst 13245 13227 13233 13256 13258
subst 13232 13234 13215 13244 13259
s 4989
= 7969 13261
+ 367 17
s 13263
= 1 13229
addS 367 17
law 13266
refl 13226
law 13268
subst 13265 13226 13264 13267 13269
= 624 193
+ 622 112
= 1 13272
refl 13263
law 13274
subst 13273 13263 127 1569 13275
refl 622
law 13277
subst 13271 127 13263 13276 13278
subst 10768 13264 13226 13270 13279
refl 7940
law 13281
subst 13262 622 13226 13280 13282
subst 13225 13228 13215 13260 13283
subst 13224 7940 13215 13284 13282
refl 13217
law 13286
subst 13223 13215 7940 13285 13287
+ 13197 13208
s 13289
+ 13199 13211
s 13291
= 13292 193
= 1 13219
* 13218 1
* 8838 1
* 7878 1
+ 13296 13297
= 13295 13298
+ 13169 5
* 13300 1
* 13169 1
+ 13302 59
= 13301 13303
all 13304
spec 80 7318 1569
spec 13305 577 13306
spec 13299 13188 13307
refl 13216
law 13309
subst 13294 13216 13289 13308 13310
refl 13290
law 13312
subst 13293 13289 13216 13311 13313
addS 13197 13208
law 13315
subst 13214 13290 13217 13314 13316
subst 13214 13217 13193 13288 13317
+ 13199 193
= 13206 13319
= 1 13211
= 13211 1
* 168 3528
* 576 13187
* 13323 13324
* 583 13179
* 1 13326
= 13327 13204
* 367 6567
= 1 13329
= 13329 1
* 168 5
* 367 13332
* 367 17
* 622 13334
= 13335 632
refl 13333
law 13337
subst 13336 13332 576 1569 13338
+ 12862 1543
+ 11228 13340
+ 5 13341
= 1 13335
= 13335 1
+ 5 11228
* 5168 13345
* 5222 11211
= 13347 1
+ 13345 13340
+ 11211 1
+ 17 12557
= 13350 13351
spec 10505 11228 10506
spec 13352 13340 13353
* 51 13345
* 112 13345
+ 13355 13356
* 51 11211
* 127 11211
+ 13358 13359
= 13360 1
+ 13345 13356
+ 11211 13359
= 13363 13350
= 13359 1
+ 1543 12862
spec 6645 12862 6646
* 112 11228
+ 148 13368
* 127 11206
+ 146 13370
= 13371 1
+ 1543 13368
+ 6642 13370
= 13374 6643
= 13370 1
* 5 417
* 17 4814
= 13378 70
refl 13377
law 13380
subst 13379 417 11206 11592 13381
* 1543 17
* 6642 1
* 17 4382
= 13384 13385
spec 12593 112 12594
spec 13386 17 13387
* 148 17
* 146 112
= 13390 1036
refl 13389
law 13392
subst 13391 148 1543 6650 13393
= 1 13390
* 146 1
* 127 70
= 13396 13397
spec 5115 5 5116
spec 13398 17 13399
subst 13395 13389 13368 13400 13393
subst 13376 13389 13383 13394 13401
subst 13376 13383 13377 13388 13402
subst 13376 13377 12862 13382 13403
refl 13373
law 13405
subst 13375 13368 12862 13404 13406
+ 1 13370
= 13371 13408
refl 13369
law 13410
subst 13409 148 1543 6650 13411
subst 13372 13373 13366 13407 13412
* 127 25
+ 146 4382
= 13414 13415
* 263 8
+ 5111 4001
= 13417 13418
all 13419
spec 74 112 1569
spec 13420 5 13421
spec 13416 11228 13422
subst 13365 13369 13366 13413 13423
subst 13365 13366 13340 13367 13424
refl 13362
law 13426
subst 13364 13356 13340 13425 13427
+ 1 13359
= 13360 13429
= 13358 1
* 51 11228
+ 229 13432
+ 3830 11964
= 13434 1
+ 5 13432
+ 17 11964
= 13437 25
spec 56 11228 1569
refl 13436
law 13440
subst 13438 13432 11228 13439 13441
+ 1 11964
= 13434 13443
refl 13433
law 13445
subst 13444 229 5 3888 13446
subst 13435 13436 13345 13442 13447
spec 11984 11228 11990
subst 13431 13433 13345 13448 13449
refl 13357
law 13451
subst 13430 13355 13345 13450 13452
subst 13361 13362 13349 13428 13453
spec 6807 13345 6813
subst 13348 13357 13349 13454 13455
subst 13348 13349 13342 13354 13456
* 5168 13332
* 5222 13334
= 13459 6805
= 13334 1
* 5166 5
* 5168 17
= 13463 1
+ 229 69
+ 3830 417
= 13466 1
+ 5 69
+ 17 417
= 13469 25
refl 13468
law 13471
subst 13470 69 11228 12763 13472
= 13466 12887
refl 13465
law 13475
subst 13474 229 5 3888 13476
subst 13467 13468 13345 13473 13477
= 12064 12067
spec 6811 17 6812
spec 13479 5 13480
subst 13464 13465 13345 13478 13481
= 13334 6816
refl 13332
law 13484
subst 13483 168 5166 5212 13485
subst 13461 13462 13345 13482 13486
refl 13458
law 13488
subst 13460 13332 13345 13487 13489
* 1 13334
= 13335 13491
subst 13492 367 5168 6839 13338
subst 13344 13458 13346 13490 13493
subst 13344 13346 13342 13457 13494
subst 13343 13333 13342 13495 13338
* 5166 6784
+ 17 6642
* 5168 13498
= 13499 1
+ 11228 12862
+ 6784 13501
+ 11206 12961
+ 13498 13503
= 13504 1
+ 1543 13501
+ 5 13506
+ 6642 13503
+ 17 13508
= 13509 25
= 13508 1
+ 11228 13366
+ 6642 12961
+ 11206 13513
= 13514 12557
refl 13512
law 13516
subst 13515 13366 13340 13367 13517
+ 6642 12557
+ 11206 6643
= 13519 13520
+ 858 8
+ 858 1
+ 5 13523
= 13522 13524
all 13525
spec 34 1543 1569
spec 13526 11228 13527
spec 13521 12862 13528
subst 13511 13512 13341 13518 13529
refl 13507
law 13531
subst 13510 13506 13341 13530 13532
+ 13498 1
+ 17 6643
= 13534 13535
spec 10505 1543 10506
spec 13536 13501 13537
subst 13505 13507 13342 13533 13538
* 51 6784
* 17 6784
+ 13540 13541
* 51 13498
* 112 13498
+ 13543 13544
= 13545 1
+ 6784 13541
+ 13498 13544
= 13548 13534
= 13544 1
+ 69 12997
* 112 6642
+ 417 13552
= 13553 1
+ 11228 12997
+ 11206 13552
= 13556 12557
= 13552 1
* 11228 112
spec 12631 112 12632
* 417 127
= 13561 5100
refl 13007
law 13563
subst 13562 69 11228 12763 13564
= 1 13561
spec 12905 112 12906
subst 13566 13007 12997 13567 13564
subst 13558 13007 13559 13565 13568
subst 13558 13559 12862 13560 13569
refl 13555
law 13571
subst 13557 12997 12862 13570 13572
+ 1 13552
= 13553 13574
refl 13551
law 13576
subst 13575 69 11228 12763 13577
subst 13554 13555 13501 13573 13578
* 112 25
+ 417 322
= 13580 13581
spec 11422 5 11423
spec 13582 1543 13583
subst 13550 13551 13501 13579 13584
refl 13547
law 13586
subst 13549 13541 13501 13585 13587
+ 1 13544
= 13545 13589
= 13543 1
+ 229 12668
* 51 6642
+ 3830 13593
= 13594 1
+ 5 12668
+ 17 13593
= 13597 25
spec 56 1543 1569
refl 13596
law 13600
subst 13598 12668 1543 13599 13601
+ 1 13593
= 13594 13603
refl 13592
law 13605
subst 13604 229 5 3888 13606
subst 13595 13596 6784 13602 13607
spec 11984 1543 11990
subst 13591 13592 6784 13608 13609
refl 13542
law 13611
subst 13590 13540 6784 13610 13612
subst 13546 13547 13502 13588 13613
spec 13479 6784 13480
subst 13500 13542 13502 13614 13615
subst 13500 13502 13342 13539 13616
* 5166 3528
* 5168 6567
= 13619 12064
refl 13618
law 13621
subst 13620 3528 6784 6843 13622
* 1 6567
= 13329 13624
refl 13323
law 13626
subst 13625 168 5166 5212 13627
subst 13331 13618 13497 13623 13628
subst 13331 13497 13342 13617 13629
subst 13331 13342 13333 13496 13630
subst 13331 13333 7317 13339 13631
subst 13330 13323 7317 13632 13627
* 8837 1
= 13634 13204
= 1 13326
= 13326 1
* 576 367
* 13638 7317
* 583 622
* 13640 8837
* 1 8837
= 13641 13642
* 583 1
= 13644 4989
spec 66 576 1569
spec 13645 367 13646
refl 13639
law 13648
subst 13643 13638 7317 13647 13649
= 1 13641
* 13640 1
* 583 632
= 13652 13653
* 751 5
* 13655 1
* 751 59
= 13656 13657
all 13658
spec 86 576 1569
spec 13659 367 13660
spec 13654 7317 13661
subst 13651 13639 13324 13662 13649
subst 13637 13639 13146 13650 13663
refl 13324
law 13665
subst 13636 13324 13146 13664 13666
refl 13147
law 13668
subst 13635 13146 13324 13667 13669
subst 13328 7317 13323 13633 13670
* 6567 1
* 7878 13672
* 13329 13644
= 13673 13674
* 7924 59
* 751 1
* 629 13677
= 13676 13678
all 13679
* 5991 59
* 1009 70
= 13681 13682
all 13683
all 13684
spec 423 168 1569
spec 13685 576 13686
spec 13680 3528 13687
spec 13675 13187 13688
subst 13322 13325 13147 13671 13689
refl 13208
law 13691
subst 13321 13208 13147 13690 13692
refl 13202
law 13694
subst 13320 13147 13208 13693 13695
subst 13207 13210 13193 13318 13696
+ 13199 1
= 13200 13698
refl 13198
law 13700
subst 13699 13145 13148 1569 13701
subst 13201 13202 13193 13697 13702
+ 13180 1
* 8838 13704
+ 13199 13296
= 13705 13706
* 13169 8
+ 13170 13302
= 13708 13709
all 13710
spec 74 7318 1569
spec 13711 13188 13712
spec 13707 1 13713
subst 13196 13198 13193 13703 13714
mp 13194 13195 13715
intro 13716
mp 13186 13190 13717
intro 13718
mp 13178 1569 13719
intro 13720
gen 13721
mp 13151 13167 13722
intro 13723
dne 13724
mp 13144 1569 13725
intro 13726
gen 13727
mp 13065 13135 13728
intro 13729
dne 13730
mp 13062 1569 13731
intro 13732
gen 13733
mp 218 1569 13734
intro 13735
dne 13736
intro 13737
intro 13738
intro 13739
intro 13740
gen 13741
gen 13742
gen 13743
gen 13744
mp 465 13052 13745
intro 13746
* 4814 69
= 13748 1
* 112 83
* 112 69
* 127 13751
= 13752 1
* 112 11521
* 146 148
= 1 13755
spec 13398 70 13399
refl 419
law 13758
subst 13756 419 13754 13757 13759
= 13752 4382
= 13751 1
* 17 148
= 1 13763
= 13763 1
= 13763 70
refl 11521
law 13767
subst 13766 70 6816 12617 13768
subst 13765 12995 12858 13016 13769
subst 13764 11521 12858 13770 13768
* 17 64
= 13368 1
* 1 69
= 13377 59
refl 13774
law 13776
subst 13775 69 11228 12763 13777
* 6816 5
spec 12609 5 12610
* 70 5
= 13389 6816
refl 13781
law 13783
subst 13782 70 6816 12617 13784
= 1 13389
spec 12592 5 12622
subst 13786 13781 13772 13787 13784
subst 13773 13781 13779 13785 13788
subst 13773 13779 13774 13780 13789
subst 13773 13774 12858 13778 13790
= 13751 322
refl 83
law 13793
subst 13792 59 64 12585 13794
subst 13762 13772 12858 13791 13795
subst 13762 12858 11521 13771 13796
refl 13750
law 13798
subst 13761 83 11521 13797 13799
subst 13753 13754 419 13760 13800
spec 11900 59 11901
subst 13749 13750 419 13801 13802
gen 13803
gen 13804
gen 13805
gen 13806
mp 424 13747 13807
intro 13808
spec 406 1 1569
mp 313 13810 1569
* 168 1
* 17 12493
s 13813
= 13812 13814
imp 13815 89
all 13816
imp 13817 89
s 59
* 6 13819
= 13820 410
spec 13816 13819 1569
s 64
* 193 13823
* 1 1
* 1 13825
s 13826
= 13824 13827
subst 2615 5 193 1569 2689
* 6 5
s 13830
* 7559 13831
= 13832 1
+ 13825 13826
+ 13825 13834
+ 13825 13835
+ 1 13836
+ 1 13837
+ 1 13838
+ 51 13839
+ 51 13840
* 193 193
* 193 13842
s 13843
* 6 6
* 6 13845
s 13846
= 1 13847
= 13847 1
+ 13840 51
+ 408 409
+ 408 13851
+ 408 13852
+ 5 13853
+ 5 13854
+ 5 13855
+ 51 13856
+ 13857 51
= 13858 1
+ 13839 51
+ 51 13860
+ 13856 51
+ 51 13862
= 13863 300
= 13862 1
+ 51 13838
+ 1 13866
spec 12020 13838 12022
+ 13838 51
+ 1 13869
+ 13855 51
+ 5 13871
= 13872 8
= 13871 1
+ 51 13837
+ 1 13875
spec 12020 13837 12022
+ 13837 51
+ 1 13878
+ 13854 51
+ 5 13880
= 13881 8
= 13880 1
+ 51 13836
+ 1 13884
spec 12020 13836 12022
+ 13836 51
+ 1 13887
+ 13853 51
+ 5 13889
= 13890 8
= 13889 1
+ 51 13835
+ 13825 13893
+ 408 300
+ 408 1
+ 51 13896
= 13895 13897
+ 12493 8
+ 12493 1
+ 5 13900
= 13899 13901
all 13902
spec 34 13825 1569
spec 13903 51 13904
spec 13898 13835 13905
+ 13835 51
+ 13825 13907
+ 13852 51
+ 408 13909
= 13910 13896
= 13909 1
+ 51 13834
+ 13825 13913
spec 13898 13834 13905
+ 13834 51
+ 13825 13916
+ 13851 51
+ 408 13918
= 13919 13896
= 13918 1
+ 51 13826
+ 13825 13922
spec 13898 13826 13905
+ 13826 51
+ 13825 13925
+ 409 51
+ 408 13927
= 13928 13896
+ 409 1
+ 1 409
= 13930 13931
spec 15 13826 1569
spec 13932 51 13933
refl 13926
law 13935
subst 13929 13925 13922 13934 13936
+ 13851 1
+ 408 13930
= 13938 13939
+ 12493 5
+ 13941 1
= 13942 13899
all 13943
spec 23 13825 1569
spec 13944 13826 13945
spec 13940 51 13946
subst 13921 13926 13923 13937 13947
subst 13921 13923 13913 13924 13948
refl 13917
law 13950
subst 13920 13916 13913 13949 13951
+ 13852 1
+ 408 13938
= 13953 13954
spec 13944 13834 13945
spec 13955 51 13956
subst 13912 13917 13914 13952 13957
subst 13912 13914 13893 13915 13958
refl 13908
law 13960
subst 13911 13907 13893 13959 13961
+ 13853 1
+ 408 13953
= 13963 13964
spec 13944 13835 13945
spec 13965 51 13966
subst 13892 13908 13894 13962 13967
subst 13892 13894 13884 13906 13968
refl 13888
law 13970
subst 13891 13887 13884 13969 13971
+ 13854 1
+ 5 13963
= 13973 13974
spec 22 13836 10548
spec 13975 51 13976
subst 13883 13888 13885 13972 13977
subst 13883 13885 13875 13886 13978
refl 13879
law 13980
subst 13882 13878 13875 13979 13981
+ 13855 1
+ 5 13973
= 13983 13984
spec 22 13837 10548
spec 13985 51 13986
subst 13874 13879 13876 13982 13987
subst 13874 13876 13866 13877 13988
refl 13870
law 13990
subst 13873 13869 13866 13989 13991
+ 13856 1
+ 5 13983
= 13993 13994
spec 22 13838 10548
spec 13995 51 13996
subst 13865 13870 13867 13992 13997
subst 13865 13867 13840 13868 13998
refl 13861
law 14000
subst 13864 13860 13840 13999 14001
+ 13857 1
+ 51 13993
= 14003 14004
spec 12540 13839 12541
spec 14005 51 14006
subst 13859 13861 13841 14002 14007
s 13840
= 1 13858
+ 13840 0
s 14011
+ 13857 0
s 14013
= 14014 193
add0 13840
law 14016
refl 14012
law 14018
subst 14015 14011 13840 14017 14019
addS 13840 0
law 14021
subst 13859 14012 14009 14020 14022
refl 13850
law 14024
subst 14010 13850 14009 14023 14025
= 13847 193
= 13846 1
+ 1 13825
+ 1 14029
+ 51 14030
* 300 14031
+ 5 408
+ 5 14033
+ 51 14034
* 3861 14035
= 14036 1
+ 1 13835
+ 14031 14038
+ 5 13852
+ 14035 14040
= 14041 1
+ 14030 14038
+ 51 14043
+ 14034 14040
+ 51 14045
= 14046 300
= 14045 1
+ 14029 14038
+ 1 14049
+ 14033 14040
+ 5 14051
= 14052 8
= 14051 1
+ 13825 14038
+ 1 14055
+ 408 14040
+ 5 14057
= 14058 8
+ 408 8
+ 5 13896
= 14060 14061
spec 13903 1 13904
spec 14062 13835 14063
refl 14056
law 14065
subst 14059 14055 13837 14064 14066
+ 14033 1
= 14068 14061
spec 22 13825 10548
spec 14069 14038 14070
subst 14054 14056 13838 14067 14071
refl 14050
law 14073
subst 14053 14049 13838 14072 14074
+ 14034 1
+ 5 14068
= 14076 14077
spec 22 14029 10548
spec 14078 14038 14079
subst 14048 14050 13839 14075 14080
refl 14044
law 14082
subst 14047 14043 13839 14081 14083
+ 14035 1
+ 51 14076
= 14085 14086
spec 12540 14030 12541
spec 14087 14038 14088
subst 14042 14044 13840 14084 14089
* 51 14031
* 1 14031
+ 14091 14092
* 51 14035
* 5 14035
+ 14094 14095
= 14096 1
+ 14031 14092
+ 14035 14095
= 14099 14085
= 14095 1
* 1 14030
+ 52 14102
* 5 14034
+ 10599 14104
= 14105 1
+ 1 14102
+ 5 14104
= 14108 8
= 14104 1
* 1 14029
+ 13825 14111
* 5 14033
+ 408 14113
= 14114 13896
* 5 8
+ 408 59
= 14116 14117
spec 73 1 10652
spec 14118 13825 14119
refl 14112
law 14121
subst 14115 14111 13834 14120 14122
spec 14118 14029 14119
subst 14110 14112 13835 14123 14124
refl 14107
law 14126
subst 14109 14102 13835 14125 14127
+ 1 14104
= 14105 14129
refl 14103
law 14131
subst 14130 52 1 10660 14132
subst 14106 14107 14038 14128 14133
spec 10667 14030 10668
subst 14101 14103 14038 14134 14135
refl 14098
law 14137
subst 14100 14092 14038 14136 14138
+ 1 14095
= 14096 14140
= 14094 1
* 51 14030
+ 12665 14143
* 51 14034
+ 12665 14145
= 14146 1
+ 51 14143
+ 51 14145
= 14149 300
= 14145 1
* 51 14029
+ 55 14152
* 51 14033
+ 229 14154
= 14155 1
+ 1 14152
+ 5 14154
= 14158 8
= 14154 1
* 51 13825
+ 55 14161
* 51 408
+ 229 14163
= 14164 1
+ 1 14161
+ 5 14163
= 14167 8
spec 56 13825 1569
refl 14166
law 14170
subst 14168 14161 13825 14169 14171
+ 1 14163
= 14164 14173
refl 14162
law 14175
subst 14174 55 1 11136 14176
subst 14165 14166 14029 14172 14177
spec 11988 1 11989
spec 11987 13825 14179
subst 14160 14162 14029 14178 14180
refl 14157
law 14182
subst 14159 14152 14029 14181 14183
+ 1 14154
= 14155 14185
refl 14153
law 14187
subst 14186 55 1 11136 14188
subst 14156 14157 14030 14184 14189
spec 11987 14029 14179
subst 14151 14153 14030 14190 14191
refl 14148
law 14193
subst 14150 14143 14030 14192 14194
+ 1 14145
= 14146 14196
refl 14144
law 14198
subst 14197 12665 51 12680 14199
subst 14147 14148 14031 14195 14200
spec 12687 14030 12688
subst 14142 14144 14031 14201 14202
refl 14093
law 14204
subst 14141 14091 14031 14203 14205
subst 14097 14098 14039 14139 14206
spec 6811 1 6812
spec 6810 14031 14208
subst 14037 14093 14039 14207 14209
subst 14037 14039 13840 14090 14210
* 300 13842
* 3861 13845
= 14213 6808
= 13845 1
* 300 300
* 3861 3861
= 14217 1
+ 300 14029
spec 12539 14029 13102
* 1 300
+ 12685 14221
* 51 3861
* 5 3861
+ 14223 14224
= 14225 1
+ 300 14221
+ 3861 14224
= 14228 12538
= 14224 1
+ 52 13825
+ 10599 408
+ 1 408
= 14232 14233
refl 14231
law 14235
subst 14234 52 1 10660 14236
spec 10667 1 10668
subst 14230 14231 14029 14237 14238
refl 14227
law 14240
subst 14229 14221 14029 14239 14241
+ 1 14224
= 14225 14243
= 14223 1
+ 12665 229
= 14246 1
+ 51 55
+ 51 229
= 14249 300
refl 14248
law 14251
subst 14250 55 1 11136 14252
+ 1 229
= 14246 14254
refl 12686
law 14256
subst 14255 12665 51 12680 14257
subst 14247 14248 300 14253 14258
spec 12687 1 12688
subst 14245 12686 300 14259 14260
refl 14222
law 14262
subst 14244 12685 300 14261 14263
subst 14226 14227 14219 14242 14264
spec 6810 300 14208
subst 14218 14222 14219 14265 14266
subst 14218 14219 14031 14220 14267
* 300 193
* 3861 6
= 14270 6808
refl 14269
law 14272
subst 14271 193 300 13124 14273
* 1 6
= 13845 14275
refl 13842
law 14277
subst 14276 193 300 13124 14278
subst 14215 14269 14216 14274 14279
subst 14215 14216 14031 14268 14280
refl 14212
law 14282
subst 14214 13842 14031 14281 14283
* 1 13845
= 13846 14285
refl 13843
law 14287
subst 14286 193 300 13124 14288
subst 14028 14212 14032 14284 14289
subst 14028 14032 13840 14211 14290
refl 13844
law 14292
subst 14027 13843 13840 14291 14293
subst 13849 14009 13850 14026 14294
subst 13849 13850 13841 14008 14295
subst 13848 13844 13841 14296 14293
+ 51 300
+ 51 14029
* 14298 14299
+ 51 3861
+ 51 14033
* 14301 14302
= 14303 1
+ 1 14038
+ 51 14305
+ 14299 14306
+ 5 14040
+ 51 14308
+ 14302 14309
= 14310 1
+ 14029 14306
+ 51 14312
+ 14033 14309
+ 51 14314
= 14315 300
= 14314 1
+ 13825 14306
+ 1 14318
+ 408 14309
+ 5 14320
= 14321 8
= 14320 1
+ 13825 14305
+ 51 14324
+ 408 14308
+ 51 14326
= 14327 300
= 14326 1
spec 14062 14038 14063
subst 14329 14056 13838 14067 14330
refl 14325
law 14332
subst 14328 14324 13838 14331 14333
spec 13898 14305 13905
subst 14323 14325 13866 14334 14335
refl 14319
law 14337
subst 14322 14318 13866 14336 14338
spec 14069 14306 14070
subst 14317 14319 13867 14339 14340
subst 14317 13867 13840 13868 14341
refl 14313
law 14343
subst 14316 14312 13840 14342 14344
+ 14302 1
+ 51 14068
= 14346 14347
spec 12540 14029 12541
spec 14348 14306 14349
subst 14311 14313 13841 14345 14350
* 51 14299
* 300 14299
+ 14352 14353
* 51 14302
* 3861 14302
+ 14355 14356
= 14357 1
+ 14299 14353
+ 14302 14356
= 14360 14346
= 14356 1
+ 1 13834
+ 14299 14363
+ 5 13851
+ 14302 14365
= 14366 1
+ 14029 14363
+ 51 14368
+ 14033 14365
+ 51 14370
= 14371 300
= 14370 1
+ 13825 14363
+ 1 14374
+ 408 14365
+ 5 14376
= 14377 8
spec 14062 13834 14063
refl 14375
law 14380
subst 14378 14374 14038 14379 14381
spec 14069 14363 14070
subst 14373 14375 14305 14382 14383
refl 14369
law 14385
subst 14372 14368 14305 14384 14386
spec 14348 14363 14349
subst 14367 14369 14306 14387 14388
* 1 14299
+ 14352 14390
* 5 14302
+ 14355 14392
= 14393 1
+ 14299 14390
+ 14302 14392
= 14396 14346
= 14392 1
+ 52 14111
+ 10599 14113
= 14400 1
+ 1 14111
+ 5 14113
= 14403 8
refl 14402
law 14405
subst 14404 14111 13834 14120 14406
+ 1 14113
= 14400 14408
refl 14399
law 14410
subst 14409 52 1 10660 14411
subst 14401 14402 14363 14407 14412
spec 10667 14029 10668
subst 14398 14399 14363 14413 14414
refl 14395
law 14416
subst 14397 14390 14363 14415 14417
+ 1 14392
= 14393 14419
= 14355 1
+ 12665 14152
+ 12665 14154
= 14423 1
+ 51 14152
+ 51 14154
= 14426 300
refl 14425
law 14428
subst 14427 14152 14029 14181 14429
= 14423 14185
refl 14422
law 14432
subst 14431 12665 51 12680 14433
subst 14424 14425 14299 14430 14434
spec 12687 14029 12688
subst 14421 14422 14299 14435 14436
refl 14391
law 14438
subst 14420 14352 14299 14437 14439
subst 14394 14395 14364 14418 14440
spec 6810 14299 14208
subst 14362 14391 14364 14441 14442
subst 14362 14364 14306 14389 14443
refl 14359
law 14445
subst 14361 14353 14306 14444 14446
+ 1 14356
= 14357 14448
refl 14354
law 14450
subst 14449 14352 14299 14437 14451
subst 14358 14359 14307 14447 14452
* 14301 1
+ 55 6808
= 14454 14455
spec 6811 300 6812
spec 14456 14299 14457
subst 14304 14354 14307 14453 14458
subst 14304 14307 13841 14351 14459
* 193 1
s 14461
* 14298 14462
* 14301 13831
= 14464 14454
= 13831 1
+ 14029 51
+ 14033 51
= 14468 1
+ 51 13825
+ 1 14470
spec 12020 13825 12022
+ 13825 51
+ 1 14473
+ 408 51
+ 5 14475
= 14476 8
= 13896 14233
spec 15 13825 1569
spec 14478 51 14479
refl 14474
law 14481
subst 14477 14473 14470 14480 14482
spec 14069 51 14070
subst 14469 14474 14471 14483 14484
subst 14469 14471 14299 14472 14485
s 14029
= 1 14468
+ 14029 0
s 14489
+ 14033 0
s 14491
= 14492 193
add0 14029
law 14494
refl 14490
law 14496
subst 14493 14489 14029 14495 14497
addS 14029 0
law 14499
subst 14469 14490 14487 14498 14500
refl 14467
law 14502
subst 14488 14467 14487 14501 14503
= 13831 193
= 13830 1
* 300 1
* 3861 5
= 14508 1
+ 55 13825
+ 229 408
= 14511 14233
refl 14510
law 14513
subst 14512 55 1 11136 14514
spec 6810 1 14208
subst 14509 14510 14029 14515 14516
= 13830 64
refl 14461
law 14519
subst 14518 193 300 13124 14520
subst 14506 14507 14029 14517 14521
refl 14462
law 14523
subst 14505 14461 14029 14522 14524
subst 14466 14487 14467 14504 14525
subst 14466 14467 14299 14486 14526
refl 14463
law 14528
subst 14465 14462 14299 14527 14529
* 1 13831
= 13832 14531
s 193
= 7559 1
+ 300 51
+ 3861 51
= 14536 1
+ 51 6648
+ 51 3864
= 14539 300
refl 14538
law 14541
subst 14540 6648 300 13107 14542
spec 12539 51 13102
subst 14537 14538 14298 14543 14544
s 300
= 1 14536
+ 300 0
s 14548
+ 3861 0
s 14550
= 14551 193
add0 300
law 14553
refl 14549
law 14555
subst 14552 14548 300 14554 14556
addS 300 0
law 14558
subst 14537 14549 14546 14557 14559
refl 14535
law 14561
subst 14547 14535 14546 14560 14562
= 7559 193
refl 14533
law 14565
subst 14564 193 300 13124 14566
subst 14534 14546 14535 14563 14567
subst 14534 14535 14298 14545 14568
* 14533 14462
refl 14570
law 14571
subst 14532 14533 14298 14569 14572
subst 13833 14463 14300 14530 14573
subst 13833 14300 13841 14460 14574
subst 13833 13841 13844 14297 14575
subst 13828 193 5 13829 14576
mp 13821 13822 14577
intro 14578
mp 13818 1569 14579
intro 14580
gen 14581
mp 196 13811 14582
intro 14583
dne 14584
intro 14585
gen 14586
mp 416 13809 14587
intro 14588
spec 198 1 1569
mp 313 4355 1569
mp 2323 14591 4362
intro 14592
mp 192 14590 14593
intro 14594
gen 14595
mp 407 14589 14596
intro 14597
imp 394 89
all 14599
= 9219 17
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 677 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
* 193 5
spec 384 14611 1569
spec 14610 17 14612
imp 685 89
all 14614
imp 14615 89
spec 14614 1 1569
imp 9226 685
* 445 1
+ 14619 5
= 14620 576
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 7047 14625
imp 14626 89
imp 14627 7056
all 14628
= 387 583
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 253 14634
imp 14635 89
= 583 255
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 253 14641
imp 14642 89
imp 14636 14643
all 14644
all 14645
spec 398 112 1569
spec 14646 17 14647
spec 14629 5 14648
spec 14618 1 14649
mp 394 14650 1569
mp 262 14617 14651
intro 14652
mp 14616 1569 14653
intro 14654
gen 14655
mp 14600 14613 14656
intro 14657
dne 14658
gen 14659
gen 14660
gen 14661
mp 405 14598 14662
intro 14663
mp 393 1569 9365
intro 14665
dne 14666
mp 253 1569 14667
mp 391 1569 1569
intro 14669
intro 14670
mp 393 1569 14671
intro 14672
dne 14673
spec 528 1 1569
= 263 1
= 1 9378
subst 14677 387 127 1569 9389
subst 14676 387 255 9390 14678
mp 256 14675 14679
intro 14680
mp 530 1569 14681
intro 14682
gen 14683
mp 390 14674 14684
intro 14685
dne 14686
mp 259 14668 14687
intro 14688
intro 14689
gen 14690
gen 14691
gen 14692
gen 14693
mp 399 14664 14694
intro 14695
= 373 168
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 371 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 383 14706
all 14707
= 7 168
imp 14709 89
all 14710
imp 14711 89
+ 13812 5
= 14713 0
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14712 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
ind 383
+ 58 0
= 14725 0
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 304 14730
imp 14731 89
spec 14721 0 1569
mp 304 1569 13067
* 193 0
+ 14735 0
= 14736 0
spec 14727 0 1569
* 6 0
+ 14739 0
= 14740 1
mul0 193
law 14742
add0 14735
law 14744
subst 14741 14735 0 14743 14745
mp 14737 14738 14746
intro 14747
mp 14729 14734 14748
intro 14749
mp 14732 14733 14750
intro 14751
mp 14723 14724 14752
+ 632 5
= 14754 367
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 12174 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
mp 377 1569 1569
intro 14765
intro 14766
mp 379 1569 14767
intro 14768
dne 14769
+ 9426 5
= 14771 622
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 12256 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
= 6 367
imp 14782 89
= 7256 622
imp 14784 89
all 14785
imp 14786 89
+ 632 168
= 14788 367
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14787 14793
imp 14794 89
spec 14779 6 1569
imp 3857 89
= 7261 5
imp 14798 89
all 14799
imp 14800 89
imp 14797 14801
imp 1626 14802
spec 210 6 1569
spec 14803 367 14804
mp 8568 14805 1569
mp 14783 14806 1569
mp 14787 1569 14807
+ 372 6
= 14809 168
spec 14790 1 1569
+ 629 168
= 14812 1
s 373
s 9411
= 14815 193
refl 14814
law 14817
subst 14816 373 17 1569 14818
addS 372 5
law 14820
subst 14813 14814 168 14819 14821
mp 14810 14811 14822
intro 14823
mp 14792 14808 14824
intro 14825
mp 14795 14796 14826
intro 14827
mp 14781 1569 14828
intro 14829
+ 632 0
= 14831 367
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 10125 14836
imp 14837 89
spec 14779 0 1569
spec 304 112 1569
mp 10125 1569 14840
* 367 193
+ 14842 0
= 14843 168
spec 14833 193 1569
+ 9851 0
= 14846 1
+ 372 367
= 9693 1
+ 64 1
+ 64 168
= 14850 14851
= 1 622
subst 3183 6 367 1569 3185
refl 367
law 14855
subst 14853 367 6 14854 14856
+ 58 6
refl 14858
law 14859
subst 14852 6 367 14857 14860
subst 14849 14809 168 14822 14861
mulS 367 1
law 14863
add0 14842
law 14865
subst 14847 14842 14848 14864 14866
subst 14847 14848 168 14862 14867
mp 14844 14845 14868
intro 14869
mp 14835 14841 14870
intro 14871
mp 14838 14839 14872
intro 14873
mp 14781 1569 14874
intro 14875
mp 14783 14830 14876
intro 14877
dne 14878
mp 14781 1569 14879
intro 14880
gen 14881
mp 376 14770 14882
intro 14883
dne 14884
intro 14885
mp 379 1569 9584
intro 14887
dne 14888
mp 371 14886 14889
mp 14764 1569 14890
intro 14891
gen 14892
mp 382 1569 14893
intro 14894
dne 14895
intro 14896
gen 14897
mp 14708 14753 14898
gen 14899
mp 385 14696 14900
intro 14901
= 8 367
imp 14903 89
all 14904
imp 14905 89
imp 14906 352
imp 313 14907
all 14908
imp 14909 356
imp 14910 89
imp 14911 89
imp 313 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 364 14917
all 14918
imp 1395 352
imp 313 14920
all 14921
imp 14922 200
imp 14923 89
imp 14924 89
imp 313 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
ind 364
= 59 168
imp 14932 89
all 14933
imp 14934 89
imp 1395 14935
imp 313 14936
all 14937
imp 102 89
imp 14938 14939
imp 14940 89
imp 14941 89
imp 304 14942
imp 14943 89
spec 14928 193 1569
spec 181 0 1569
spec 3175 1 3176
spec 3174 0 14947
mp 313 14948 1569
mp 1395 14949 1569
mp 1542 14946 14950
intro 14951
dne 14952
intro 14953
intro 14954
gen 14955
mp 14938 1569 14956
mp 102 14957 9201
intro 14958
mp 14941 14734 14959
intro 14960
mp 14944 14945 14961
intro 14962
mp 14930 14931 14963
= 8 622
imp 14965 89
all 14966
imp 14967 89
imp 14968 352
imp 313 14969
all 14970
imp 696 89
imp 14971 14972
imp 14973 89
imp 14974 89
imp 313 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
* 5 168
= 300 14981
imp 14982 89
all 14983
imp 14984 89
* 17 367
= 59 14986
imp 14987 89
all 14988
imp 14989 89
imp 14906 14990
imp 313 14991
all 14992
= 113 14981
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14993 14998
imp 14999 89
imp 15000 89
imp 14985 15001
imp 15002 89
spec 14978 14275 1569
= 300 168
imp 15005 89
all 15006
imp 15007 89
spec 319 6 5954
mp 313 15009 1569
spec 304 5 1569
mp 15008 15010 15011
mp 14985 1569 15012
imp 3183 89
= 70 112
imp 15015 89
all 15016
imp 15017 89
= 70 148
imp 15019 89
all 15020
imp 15021 89
imp 15018 15022
spec 333 1 1569
spec 332 5 15024
spec 15023 168 15025
imp 432 480
imp 313 15027
spec 15028 1 1569
mp 313 15029 1569
spec 335 17 12376
spec 209 168 12374
mp 14906 15032 1569
mp 15014 15033 1569
mp 371 15031 15034
mp 348 15030 15035
mp 352 15026 15036
mp 14990 1569 15037
intro 15038
= 64 14981
spec 14988 5 1569
= 6816 14986
subst 3493 1 168 1569 3610
* 1 367
= 372 15044
spec 66 168 1569
spec 15045 5 15046
subst 15042 168 1 15043 15047
mp 15040 15041 15048
intro 15049
mp 14990 1569 15050
intro 15051
mp 15014 15039 15052
intro 15053
dne 15054
intro 15055
intro 15056
gen 15057
mp 14993 1569 15058
= 8 14981
imp 15060 89
all 15061
imp 15062 89
spec 5863 1 5864
spec 1986 14275 15064
mp 121 15065 1569
spec 343 1 1569
spec 342 6 15067
mp 15008 15068 15011
mp 15063 15066 15069
mp 14997 15059 15070
intro 15071
mp 15000 15013 15072
intro 15073
mp 15003 15004 15074
intro 15075
intro 15076
mp 121 1569 1569
intro 15078
intro 15079
mp 357 1569 15080
intro 15081
dne 15082
mp 121 15077 15083
intro 15084
mp 355 1569 1569
intro 15086
intro 15087
mp 357 1569 15088
intro 15089
dne 15090
mp 355 15085 15091
intro 15092
mp 358 1569 1569
intro 15094
intro 15095
mp 360 1569 15096
intro 15097
dne 15098
mp 358 15093 15099
intro 15100
mp 360 1569 8534
intro 15102
dne 15103
mp 313 15101 15104
intro 15105
mp 361 15106 1569
mp 14980 1569 15107
intro 15108
gen 15109
mp 363 1569 15110
intro 15111
dne 15112
intro 15113
gen 15114
mp 14919 14964 15115
gen 15116
mp 366 14902 15117
intro 15118
+ 10602 1
= 15120 69
imp 15121 89
all 15122
imp 15123 89
= 25 10602
imp 15125 89
all 15126
imp 15127 89
= 113 11409
imp 15129 89
all 15130
imp 15131 89
+ 11409 1
= 15133 5
imp 15134 89
all 15135
imp 15136 89
imp 15137 121
imp 15132 15138
spec 1987 10599 1988
spec 15139 59 15140
= 5 10599
imp 5574 121
spec 110 5 1569
spec 15143 10599 15144
= 1 10602
refl 10599
law 15147
subst 15146 10599 5 4893 15148
mp 15142 15145 15149
mp 15128 15141 15150
= 15133 148
imp 15152 89
all 15153
imp 15154 89
imp 313 15155
imp 2346 15156
= 147 3935
imp 15158 89
all 15159
imp 15160 89
imp 108 15161
imp 1994 15162
all 15163
= 1303 112
imp 15165 89
all 15166
imp 15167 89
= 3900 148
imp 15169 89
all 15170
imp 15171 89
imp 108 15172
imp 15168 15173
all 15174
all 15175
spec 157 5 1569
spec 15176 5 15177
spec 15164 51 15178
spec 15157 1 15179
mp 3942 15180 3993
mp 313 15181 1569
mp 15124 15151 15182
intro 15183
gen 15184
gen 15185
mp 344 15119 15186
intro 15187
+ 3868 1
= 15189 3864
imp 15190 89
all 15191
imp 15192 89
= 5247 18
imp 15194 89
all 15195
imp 15196 89
imp 15197 1984
all 15198
spec 166 5 1569
spec 15199 1 15200
spec 164 51 15201
= 169 3864
imp 15203 89
all 15204
imp 15205 89
= 15189 168
imp 15207 89
all 15208
imp 15209 89
+ 5198 1
= 15211 367
imp 15212 89
all 15213
imp 15214 89
= 15211 5
imp 15216 89
all 15217
imp 15218 89
imp 1626 15219
imp 15215 15220
+ 5234 1
= 15222 17
imp 15223 89
all 15224
imp 15225 89
= 15222 5
imp 15227 89
all 15228
imp 15229 89
imp 108 15230
imp 15226 15231
all 15232
spec 125 3864 1569
spec 15233 6 15234
spec 15221 6648 15235
= 3864 6
imp 3870 15219
spec 110 3864 1569
spec 15238 6 15239
subst 3183 6 3861 3895 3185
subst 3870 3861 6 15241 3867
mp 15237 15240 15242
mp 15210 15236 15243
= 7 3864
imp 15245 89
all 15246
imp 15247 89
= 726 168
imp 15249 89
all 15250
imp 15251 89
imp 186 1626
imp 15252 15253
spec 3826 193 3827
spec 15254 6648 15255
mp 173 15256 1569
= 193 6648
imp 13105 186
spec 110 193 1569
spec 15259 6648 15260
subst 13108 6648 300 13107 13122
subst 13105 300 6648 15262 13124
mp 15258 15261 15263
mp 15248 15257 15264
mp 15206 15244 15265
mp 15193 15202 15266
intro 15267
gen 15268
gen 15269
mp 337 15188 15270
intro 15271
= 4382 417
imp 15273 89
all 15274
imp 15275 89
* 112 64
= 15277 69
spec 15274 64 1569
* 127 11228
= 15280 1
* 322 5
* 3935 17
= 15283 6816
refl 15282
law 15285
subst 15284 322 17 1569 15286
= 1 15283
spec 5110 5 5117
subst 15288 15282 15277 15289 15286
subst 15281 15282 69 15287 15290
mp 15278 15279 15291
intro 15292
mp 15276 1569 15293
intro 15294
gen 15295
mp 325 1569 15296
intro 15297
dne 15298
intro 15299
gen 15300
gen 15301
gen 15302
mp 334 15272 15303
intro 15304
+ 12665 1
= 15306 69
imp 15307 89
all 15308
imp 15309 89
= 300 12665
imp 15311 89
all 15312
imp 15313 89
= 15306 5
imp 15315 89
all 15316
imp 15317 89
imp 15318 313
imp 15314 15319
spec 3175 12665 3176
spec 15320 59 15321
= 51 12665
= 51 1
imp 15324 313
spec 110 51 1569
spec 15325 12665 15326
= 1 12665
refl 12665
law 15329
subst 15328 12665 51 12680 15330
mp 15323 15327 15331
mp 15314 15322 15332
= 15306 148
imp 15334 89
all 15335
imp 15336 89
imp 313 15337
imp 557 15338
= 10136 3935
imp 15340 89
all 15341
imp 15342 89
imp 108 15343
imp 428 15344
all 15345
spec 10151 5 10152
spec 15346 51 15347
spec 15339 1 15348
mp 309 15349 1569
mp 313 15350 1569
mp 15310 15333 15351
intro 15352
intro 15353
gen 15354
gen 15355
mp 321 15305 15356
intro 15357
imp 97 304
spec 175 0 1569
spec 15359 1 15360
mp 97 15361 2691
gen 15362
mp 305 15358 15363
intro 15364
= 51 236
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 234 15370
imp 15371 89
= 51 255
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 253 15377
imp 15378 89
s 1275
+ 15380 1
= 15381 269
imp 15382 89
all 15383
imp 15384 89
+ 274 1275
= 51 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15385 15391
imp 15392 89
imp 15379 15393
imp 247 15394
all 15395
all 15396
imp 15372 89
imp 15397 15398
imp 15399 89
imp 15400 89
imp 15372 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
spec 296 51 1569
s 12665
= 228 15408
imp 15409 89
all 15410
imp 15411 89
* 1 15408
+ 15413 51
= 51 15414
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15412 15419
imp 15420 89
* 168 51
s 15422
= 7 15423
imp 15424 89
all 15425
imp 15426 89
* 1 15423
+ 15428 5
= 51 15429
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15427 15434
imp 15435 89
+ 6656 1
* 267 51
s 15438
= 15437 15439
imp 15440 89
all 15441
imp 15442 89
* 1 15439
+ 15444 1543
= 51 15445
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 15443 15450
imp 15451 89
imp 15436 15452
imp 247 15453
all 15454
all 15455
imp 15421 89
imp 15456 15457
imp 15458 89
imp 15459 89
imp 15421 15460
imp 15461 89
spec 15404 51 1569
+ 227 0
= 15464 15408
spec 15410 0 1569
= 15464 1
+ 51 51
= 1 15408
= 15408 1
= 1 15468
= 15468 1
+ 51 0
s 15473
= 15474 193
add0 51
law 15476
refl 15474
law 15478
subst 15475 15473 51 15477 15479
addS 51 0
law 15481
subst 15472 15474 227 15480 15482
refl 15468
law 15484
subst 15471 15468 227 15483 15485
= 15408 193
refl 15408
law 15488
subst 15487 12665 51 12680 15489
subst 15470 227 15468 15486 15490
subst 15469 15408 15468 15491 15489
+ 15468 0
add0 15468
law 15494
= 15464 13110
refl 15464
law 15497
subst 15496 227 15468 15486 15498
subst 15467 15493 15468 15495 15499
subst 15467 15468 15408 15492 15500
mp 15465 15466 15501
intro 15502
mp 15412 1569 15503
* 0 15408
+ 15505 51
= 51 15506
spec 15416 0 1569
= 1 15506
= 15506 1
+ 0 51
spec 3 51 1569
= 15506 6648
= 15505 1
* 0 15468
spec 49 15468 1569
= 15505 48
refl 15505
law 15518
subst 15517 15408 15468 15491 15519
subst 15514 15515 0 15516 15520
refl 15506
law 15522
subst 15513 15505 0 15521 15523
subst 15510 15511 51 15512 15524
subst 15509 15506 51 15525 15523
mp 15507 15508 15526
intro 15527
mp 15418 15504 15528
intro 15529
mp 15421 1569 15530
mp 15456 1569 8624
mp 15421 15532 15530
intro 15533
mp 15459 15531 15534
intro 15535
mp 15462 15463 15536
intro 15537
mp 15406 15407 15538
intro 15539
gen 15540
mp 299 15365 15541
intro 15542
mp 186 1569 9930
intro 15544
dne 15545
intro 15546
gen 15547
gen 15548
mp 226 15543 15549
intro 15550
imp 3493 89
spec 209 5 12374
imp 356 348
spec 206 5 1569
spec 15554 1 15555
mp 200 15556 1569
mp 204 15553 15557
spec 15143 1 15144
subst 3493 1 5 1569 3610
mp 104 15559 15560
mp 108 1569 15561
intro 15562
mp 15552 15558 15563
intro 15564
gen 15565
gen 15566
mp 222 15551 15567
intro 15568
spec 3826 1 3827
spec 1628 5 15570
spec 7540 1 7541
mp 108 15572 1569
mp 187 15573 1569
mp 186 15571 15574
mp 204 15575 1569
mp 8605 8606 15576
intro 15577
dne 15578
intro 15579
intro 15580
gen 15581
gen 15582
mp 215 15569 15583
intro 15584
mp 192 14590 1569
spec 899 1 1569
+ 622 5
= 15588 1
= 1 133
refl 135
law 15591
subst 15590 135 17 1569 15592
subst 5739 17 135 15593 5747
= 15588 128
+ 51 5194
+ 112 193
+ 127 6
= 1 15598
= 15598 1
+ 127 3861
= 15601 1
+ 51 5246
= 15603 300
spec 6820 1 6821
refl 5225
law 15606
subst 15604 113 5194 15605 15607
+ 127 300
+ 51 128
= 15609 15610
spec 10995 51 10996
spec 15611 1 15612
subst 15602 5225 15596 15608 15613
= 15598 128
refl 15597
law 15616
subst 15615 193 300 13124 15617
subst 15600 5224 15596 15614 15618
subst 15599 15597 15596 15619 15617
+ 5168 1
+ 5222 5
= 15622 1
+ 5222 1
= 15624 15610
spec 12540 112 12541
spec 15625 1 15626
subst 15623 5225 15596 15608 15627
= 15588 13
refl 726
law 15630
subst 15629 367 5168 6839 15631
subst 15589 15621 15596 15628 15632
subst 15589 15596 15597 15620 15633
subst 15595 193 5 13829 15634
subst 15589 135 17 15594 15635
mp 1619 15587 15636
intro 15637
mp 901 1569 15638
intro 15639
gen 15640
mp 196 15586 15641
intro 15642
dne 15643
mp 1622 1569 15644
intro 15645
= 112 113
subst 15647 0 1 4362 4931
subst 6462 25 5 1569 15648
mp 37 1569 15649
intro 15650
dne 15651
mp 1622 1569 15652
intro 15653
mp 192 15646 15654
intro 15655
dne 15656
mp 1622 1569 15657
intro 15658
gen 15659
mp 107 1569 15660
intro 15661
dne 15662
intro 15663
intro 15664
gen 15665
gen 15666
mp 211 15585 15667
intro 15668
= 8 168
imp 15670 89
all 15671
imp 15672 89
imp 223 15673
all 15674
imp 206 15675
all 15676
imp 97 89
imp 15678 1395
all 15679
ind 206
mp 97 1569 2691
intro 15682
dne 15683
intro 15684
gen 15685
mp 15680 15681 15686
= 25 367
imp 15688 89
all 15689
imp 15690 89
spec 175 1 1569
spec 174 17 15692
imp 14972 432
spec 15694 1 1569
= 623 6
imp 15696 89
all 15697
imp 15698 89
imp 696 15699
spec 175 17 1569
spec 15700 1 15701
mp 121 15702 1569
subst 3823 193 5 13829 15703
mp 1622 1569 15704
intro 15705
mp 356 15695 15706
mp 348 15693 15707
subst 14968 193 5 13829 15708
mp 15691 1569 15709
intro 15710
gen 15711
mp 196 15586 15712
intro 15713
dne 15714
mp 15673 1569 15715
intro 15716
spec 97 6 1569
subst 14906 0 1 4362 15718
mp 15673 1569 15719
intro 15720
mp 192 15717 15721
intro 15722
dne 15723
intro 15724
gen 15725
intro 15726
gen 15727
mp 15677 15687 15728
mp 207 15669 15729
intro 15730
= 193 0
imp 15732 89
= 6 193
imp 15734 89
all 15735
imp 15736 89
imp 15733 15737
imp 198 15738
all 15739
imp 1537 89
= 0 193
imp 15742 89
all 15743
imp 15744 89
imp 15741 15745
ind 198
mp 1537 1569 2332
intro 15748
dne 15749
intro 15750
mp 15746 15747 15751
= 193 193
spec 15735 1 1569
refl 193
law 15755
mp 15753 15754 15756
intro 15757
intro 15758
intro 15759
gen 15760
mp 15740 15752 15761
mp 199 15731 15762
intro 15763
mp 186 15571 1569
spec 110 1 1569
spec 109 5 15766
subst 2615 5 1 1569 2689
mp 3493 15767 15768
mp 204 15765 15769
mp 8605 8606 15770
intro 15771
intro 15772
gen 15773
gen 15774
mp 190 15764 15775
intro 15776
nz 1
law 15778
+ 5 193
= 15780 3871
+ 1 6
= 15782 13110
= 6 0
imp 15783 15784
+ 1 168
= 15786 13
= 168 5
imp 15787 15788
all 15789
spec 46 193 1569
spec 15790 0 15791
spec 15785 5 15792
+ 17 6
= 15794 1
= 1 3873
refl 3871
law 15797
subst 15796 3871 5 3877 15798
subst 13081 5 3871 15799 1569
+ 17 3861
= 15801 1
+ 17 300
= 15803 13090
spec 10839 51 10840
spec 15804 1 15805
subst 15802 12019 13078 13088 15806
= 15794 25
refl 15780
law 15809
subst 15808 193 300 13124 15810
subst 15795 12018 13078 15807 15811
subst 15795 13078 7 13100 15812
subst 15795 7 3871 15800 15813
mp 15781 15793 15814
mp 15732 15779 15815
mp 89 1569 15816
intro 15817
gen 15818
mp 179 1569 15819
intro 15820
dne 15821
intro 15822
gen 15823
mp 182 15777 15824
intro 15825
spec 15250 1 1569
+ 367 5
= 15828 193
= 1 135
refl 25
law 15831
subst 15830 25 5 1569 15832
subst 2615 5 25 15833 2689
= 15828 1
+ 51 42
s 25
s 135
= 1 15838
= 15838 1
+ 42 51
+ 5 112
+ 15842 51
= 15843 1
+ 1 5166
spec 12020 17 12022
+ 1 3868
+ 5 5198
= 15848 8
refl 15847
law 15850
subst 15849 3868 5166 5197 15851
+ 15842 1
= 15853 10837
spec 22 17 10548
spec 15854 51 15855
subst 15844 15847 15845 15852 15856
subst 15844 15845 15836 15846 15857
s 42
= 1 15843
+ 42 0
s 15861
+ 15842 0
s 15863
= 15864 193
add0 42
law 15866
refl 15862
law 15868
subst 15865 15861 42 15867 15869
addS 42 0
law 15871
subst 15844 15862 15859 15870 15872
refl 15841
law 15874
subst 15860 15841 15859 15873 15875
= 15838 193
spec 5195 1 5196
refl 15837
law 15879
subst 15877 25 42 15878 15880
subst 15840 15859 15841 15876 15881
subst 15840 15841 15836 15858 15882
subst 15839 15837 15836 15883 15880
+ 5168 5
= 15885 1
+ 51 135
= 15887 300
refl 13090
law 15889
subst 15888 25 42 15878 15890
= 15621 5225
spec 12540 17 12541
spec 15892 1 15893
subst 15886 13090 15836 15891 15894
= 15828 13
refl 169
law 15897
subst 15896 168 5166 5212 15898
subst 15835 13089 15836 15895 15899
subst 15835 15836 15837 15884 15900
subst 15829 25 5 15834 15901
mp 170 15827 15902
intro 15903
mp 15252 1569 15904
intro 15905
gen 15906
mp 107 1569 15907
intro 15908
dne 15909
intro 15910
gen 15911
gen 15912
mp 176 15826 15913
intro 15914
spec 130 1 1569
+ 113 5
= 15917 18
= 5247 113
= 5246 112
imp 15919 15920
= 8086 8
= 8085 5
imp 15922 15923
all 15924
spec 40 113 1569
spec 15925 17 15926
spec 15921 5 15927
+ 5246 17
= 15929 1
+ 1 15842
+ 133 5
= 1 15932
= 15932 1
+ 5161 5
= 15935 1
+ 5 5194
spec 32 112 10855
+ 17 5246
= 15939 25
refl 10837
law 15941
subst 15940 113 5194 15605 15942
+ 5161 1
+ 17 128
= 15944 15945
spec 10505 112 10506
spec 15946 1 15947
subst 15936 10837 15937 15943 15948
subst 15936 15937 15931 15938 15949
= 15932 13
spec 6820 5 6821
refl 159
law 15953
subst 15951 135 15842 15952 15954
subst 15934 15853 15931 15950 15955
subst 15933 159 15931 15956 15954
+ 5194 5
+ 5 127
+ 15959 17
= 15960 1
+ 1 135
+ 5 133
= 15963 8
refl 15962
law 15965
subst 15964 135 15842 15952 15966
+ 15959 1
= 15968 5228
spec 22 112 10548
spec 15969 5 15970
subst 15961 15962 15931 15967 15971
= 15929 42
refl 15917
law 15974
subst 15973 113 5194 15605 15975
subst 15930 15958 15931 15972 15976
subst 15930 15931 159 15957 15977
subst 15930 159 18 1569 15978
mp 15918 15928 15979
mp 114 15916 15980
intro 15981
mp 132 1569 15982
intro 15983
gen 15984
mp 162 1569 15985
intro 15986
dne 15987
intro 15988
gen 15989
gen 15990
gen 15991
mp 167 15915 15992
intro 15993
= 6728 146
imp 15995 89
all 15996
imp 15997 89
= 6740 1129
imp 15999 89
all 16000
imp 16001 89
+ 1543 4382
+ 1129 16003
= 16004 146
spec 16000 16003 1569
+ 6642 64
+ 5011 16007
= 16008 1036
= 1 10392
refl 539
law 16011
subst 16010 539 127 1569 16012
subst 9380 127 539 16013 9382
* 10392 5
+ 6642 16015
+ 5011 16016
* 10392 1
= 16017 16018
= 1 5246
refl 113
law 16021
subst 16020 113 17 1569 16022
subst 5739 17 113 16023 5747
= 16017 1
+ 1543 858
+ 4002 16026
+ 64 16027
* 539 113
* 10392 5246
= 1 16030
= 16030 1
+ 5 263
* 16033 5194
+ 17 576
* 16035 15959
= 16036 1
+ 64 1543
+ 4002 858
+ 16038 16039
+ 11228 6642
+ 915 6990
+ 16041 16042
= 16043 1
+ 1543 16039
+ 64 16045
+ 6642 16042
+ 11228 16047
= 16048 11246
+ 6642 10475
+ 915 6643
= 16050 16051
spec 13526 4002 13527
spec 16052 858 16053
refl 16046
law 16055
subst 16049 16045 16027 16054 16056
+ 16041 1
+ 11228 6643
= 16058 16059
spec 11356 1543 11357
spec 16060 16039 16061
subst 16044 16046 16028 16057 16062
* 5 5194
* 263 5194
+ 16064 16065
* 17 15959
* 576 15959
+ 16067 16068
= 16069 1
+ 16038 16065
+ 16041 16068
= 16072 16058
= 16068 1
+ 4001 1129
+ 3943 5011
= 16076 1
+ 4002 1129
+ 915 5011
= 16079 10475
spec 11066 112 11067
refl 16078
law 16082
subst 16080 1129 858 16081 16083
+ 1 5011
= 16076 16085
refl 16075
law 16087
subst 16086 4001 4002 11068 16088
subst 16077 16078 16039 16084 16089
* 576 8
+ 3943 11065
= 16091 16092
* 583 8
+ 3951 13644
= 16094 16095
all 16096
spec 74 263 1569
spec 16097 1 16098
spec 16093 112 16099
subst 16074 16075 16039 16090 16100
refl 16071
law 16102
subst 16073 16065 16039 16101 16103
+ 1 16068
= 16069 16105
= 16067 1
+ 59 1543
+ 69 6642
= 16109 6644
refl 16108
law 16111
subst 16110 59 64 12585 16112
spec 10616 1 10617
spec 72 112 16114
subst 16107 16108 16038 16113 16115
refl 16066
law 16117
subst 16106 16064 16038 16116 16118
subst 16070 16071 16040 16104 16119
* 16035 1
+ 70 11065
= 16121 16122
* 135 1
+ 322 59
= 16124 16125
all 16126
spec 80 5 1569
spec 16127 263 16128
spec 16123 5194 16129
subst 16037 16066 16040 16120 16130
subst 16037 16040 16028 16063 16131
* 16033 113
* 16035 5246
= 16134 16121
refl 16133
law 16136
subst 16135 113 5194 15605 16137
* 1 5246
= 16030 16139
spec 10708 5 10709
refl 16029
law 16142
subst 16140 539 16033 16141 16143
subst 16032 16133 16034 16138 16144
subst 16032 16034 16028 16132 16145
subst 16031 16029 16028 16146 16143
+ 4002 1543
+ 64 16148
+ 858 16149
+ 915 6642
+ 11228 16151
+ 6990 16152
= 16153 1
+ 858 16148
+ 64 16155
+ 6990 16151
+ 11228 16157
= 16158 11246
= 16157 1
+ 858 1543
+ 4002 16161
+ 6990 6642
+ 915 16163
= 16164 10475
+ 6990 1
+ 1 6990
= 16166 16167
spec 15 858 1569
spec 16168 1543 16169
refl 16162
law 16171
subst 16165 16161 16026 16170 16172
+ 6990 10475
+ 915 16166
= 16174 16175
+ 7017 8
+ 7017 1
+ 5 16178
= 16177 16179
all 16180
spec 34 858 1569
spec 16181 4002 16182
spec 16176 1543 16183
subst 16160 16162 16027 16173 16184
refl 16156
law 16186
subst 16159 16155 16027 16185 16187
+ 6990 11246
+ 11228 16166
= 16189 16190
spec 16181 64 16182
spec 16191 16148 16192
subst 16154 16156 16028 16188 16193
* 539 1
+ 1543 16195
+ 858 16196
+ 6990 16016
= 16198 16166
= 16016 1
+ 64 4002
+ 1543 16201
+ 11228 915
+ 6642 16203
= 16204 1
+ 1543 4002
+ 64 16206
+ 6642 915
+ 11228 16208
= 16209 11246
spec 6645 4002 6646
refl 16207
law 16212
subst 16210 16206 16148 16211 16213
+ 6642 11246
= 16215 16059
spec 13526 64 13527
spec 16216 4002 16217
subst 16205 16207 16149 16214 16218
= 16016 6643
= 16015 1
* 16033 1
* 16035 5
= 16223 1
+ 59 4001
+ 69 3943
= 16226 1
+ 64 4001
+ 11228 3943
= 16229 11246
refl 16228
law 16231
subst 16230 4001 4002 11068 16232
= 16226 11072
refl 16225
law 16235
subst 16234 59 64 12585 16236
subst 16227 16228 16201 16233 16237
spec 16123 1 16129
subst 16224 16225 16201 16238 16239
= 16015 64
refl 16195
law 16242
subst 16241 539 16033 16141 16243
subst 16221 16222 16201 16240 16244
refl 16196
law 16246
subst 16220 16195 16201 16245 16247
subst 16200 16202 16149 16219 16248
refl 16197
law 16250
subst 16199 16196 16149 16249 16251
+ 1 16016
= 16017 16253
+ 1129 16196
refl 16255
law 16256
subst 16254 1129 858 16081 16257
subst 16025 16197 16150 16252 16258
subst 16025 16150 16028 16194 16259
subst 16025 16028 16029 16147 16260
subst 16019 113 17 16024 16261
subst 16009 539 127 16014 16262
mp 16005 16006 16263
intro 16264
mp 16002 1569 16265
intro 16266
gen 16267
mp 116 1569 16268
intro 16269
dne 16270
mp 15998 1569 16271
intro 16272
gen 16273
mp 131 1569 16274
intro 16275
dne 16276
intro 16277
intro 16278
gen 16279
gen 16280
gen 16281
gen 16282
mp 158 15994 16283
intro 16284
+ 5158 1
= 16286 133
imp 16287 89
all 16288
imp 16289 89
+ 1132 1
= 16291 5158
imp 16292 89
all 16293
imp 16294 89
+ 5158 8
= 16296 133
spec 16293 8 1569
+ 1132 18
= 16299 5194
+ 10392 1
= 16299 16301
= 16299 1
+ 5 5219
+ 1 16304
+ 539 113
+ 10392 5246
= 1 16307
= 16307 1
+ 16033 5194
+ 16035 15959
= 16311 1
+ 1 5219
+ 5 16313
spec 32 5219 10855
+ 263 5194
+ 5 16316
+ 576 15959
+ 17 16318
= 16319 25
= 16318 1
+ 1 5158
+ 5 1132
= 16323 8
spec 10708 112 10709
refl 16322
law 16326
subst 16324 5158 5219 16325 16327
+ 583 8
+ 5 1944
= 16329 16330
all 16331
spec 34 263 1569
spec 16332 1 16333
spec 5186 112 16334
subst 16321 16322 16313 16328 16335
refl 16317
law 16337
subst 16320 16316 16313 16336 16338
+ 16035 1
+ 17 1500
= 16340 16341
spec 10505 263 10506
spec 16342 5194 16343
subst 16312 16317 16314 16339 16344
subst 16312 16314 16305 16315 16345
+ 16033 113
+ 16035 5246
= 16348 16340
refl 16347
law 16350
subst 16349 113 5194 15605 16351
+ 1 5246
= 16307 16353
refl 16306
law 16355
subst 16354 539 16033 16141 16356
subst 16309 16347 16310 16352 16357
subst 16309 16310 16305 16346 16358
subst 16308 16306 16305 16359 16356
+ 5219 13
+ 127 576
+ 16362 10557
= 16363 1
+ 1 16033
+ 112 16365
+ 5 16035
+ 127 16367
= 16368 1
+ 112 16033
+ 1 16370
+ 127 16035
+ 5 16372
= 16373 8
+ 127 25
= 16375 15945
spec 10995 5 10996
spec 16376 263 16377
refl 16371
law 16379
subst 16374 16370 16304 16378 16380
spec 5229 16033 11003
subst 16369 16371 16305 16381 16382
+ 263 13
+ 112 16384
+ 576 10557
+ 127 16386
= 16387 128
= 16386 1
+ 1 539
+ 5 10392
= 16391 8
refl 16390
law 16393
subst 16392 539 16033 16141 16394
spec 5186 5 16334
subst 16389 16390 16365 16395 16396
refl 16385
law 16398
subst 16388 16384 16365 16397 16399
+ 16362 1
+ 127 1500
= 16401 16402
+ 539 1
= 16404 10992
all 16405
spec 23 112 1569
spec 16406 263 16407
spec 16403 13 16408
subst 16364 16385 16366 16400 16409
subst 16364 16366 16305 16383 16410
+ 5219 8
+ 16362 18
= 16413 16401
refl 16412
law 16415
subst 16414 8 13 10797 16416
+ 1 18
= 16299 16418
refl 16296
law 16420
subst 16419 5158 5219 16325 16421
subst 16303 16412 16361 16417 16422
subst 16303 16361 16305 16411 16423
subst 16303 16305 16306 16360 16424
subst 16302 113 17 16024 16425
subst 16300 539 127 16014 16426
mp 16297 16298 16427
intro 16428
mp 16295 1569 16429
intro 16430
gen 16431
mp 116 1569 16432
intro 16433
dne 16434
mp 16290 1569 16435
intro 16436
gen 16437
mp 131 1569 16438
intro 16439
dne 16440
intro 16441
intro 16442
gen 16443
gen 16444
gen 16445
gen 16446
mp 145 16285 16447
intro 16448
= 5227 17
spec 15166 8 1569
+ 263 18
= 16452 1
= 16452 13
= 1 8085
subst 16455 5246 112 1569 8207
refl 112
law 16457
subst 12334 112 5246 16456 16458
+ 1 15959
+ 8085 5
= 1 16461
= 16461 1
+ 8370 5
= 16464 1
+ 5 6819
spec 32 127 10855
+ 17 539
= 16468 25
spec 5175 1 5176
refl 5228
law 16471
subst 16469 128 6819 16470 16472
+ 8370 1
+ 17 1303
= 16474 16475
spec 10505 127 10506
spec 16476 1 16477
subst 16465 5228 16466 16473 16478
subst 16465 16466 16460 16467 16479
= 16461 13
spec 5175 5 5176
refl 5247
law 16483
subst 16481 5246 15959 16482 16484
subst 16463 15968 16460 16480 16485
subst 16462 5247 16460 16486 16484
+ 127 13
+ 263 10557
= 16489 1
+ 5 8085
= 16491 8
refl 16353
law 16493
subst 16492 5246 15959 16482 16494
spec 5187 1 5188
spec 10994 5 16496
subst 16490 16353 16460 16495 16497
= 16452 1303
refl 5227
law 16500
subst 16499 8 13 10797 16501
subst 16453 16488 16460 16498 16502
subst 16453 16460 5247 16487 16503
subst 16454 5246 112 16459 16504
subst 16453 113 17 16024 16505
mp 16450 16451 16506
intro 16507
mp 15168 1569 16508
intro 16509
gen 16510
mp 116 1569 16511
intro 16512
dne 16513
mp 1984 1569 16514
intro 16515
gen 16516
mp 116 1569 16517
intro 16518
dne 16519
intro 16520
intro 16521
gen 16522
gen 16523
gen 16524
mp 126 16449 16525
intro 16526
= 3871 1
spec 106 0 1569
= 3873 1
subst 16530 5 1 1569 3877
mp 16528 16529 16531
intro 16532
intro 16533
gen 16534
gen 16535
mp 111 16527 16536
intro 16537
= 6648 193
spec 100 51 1569
= 1 6
subst 16541 193 300 13124 15756
subst 13109 300 193 16542 13107
mp 16539 16540 16543
intro 16544
gen 16545
mp 103 16538 16546
intro 16547
spec 95 1 1569
spec 3 1 1569
mp 3 16549 16550
intro 16551
gen 16552
mp 98 16548 16553
intro 16554
= 13110 1
spec 90 0 1569
mp 16556 16557 13114
intro 16558
gen 16559
mp 93 16555 16560
intro 16561
* 69 193
* 5 193
* 17 16564
= 16563 16565
imp 84 16566
all 16567
* 59 0
* 1 0
* 5 16570
= 16569 16571
ind 84
* 69 0
= 16574 1
* 5 0
= 5889 70
= 1 16576
mul0 1
law 16579
refl 16570
law 16581
subst 16578 16570 0 16580 16582
refl 16576
law 16584
subst 16577 0 16570 16583 16585
= 1 5889
mul0 5
law 16588
subst 16587 16576 0 16589 16585
subst 2323 16576 16571 16586 16590
mul0 59
law 16592
subst 16575 0 16571 16591 16593
mp 16572 16573 16594
* 417 6
= 16596 1
+ 82 69
* 417 5
+ 16599 417
= 16600 1
+ 83 69
+ 13751 417
= 16603 1
+ 59 5
* 17 16605
+ 69 17
* 112 16607
= 16608 322
* 17 6
= 1 16610
mulS 5 1
law 16612
refl 16564
law 16614
subst 16611 16564 16605 16613 16615
refl 16606
law 16617
subst 16609 16605 16564 16616 16618
= 1 16608
+ 69 1
* 112 16621
+ 13751 322
= 16622 16623
spec 11422 59 11423
spec 16624 5 16625
subst 16620 16606 16602 16626 16618
subst 16604 16606 16565 16619 16627
= 16600 12887
refl 16598
law 16630
subst 16629 82 83 1569 16631
subst 16601 16602 16565 16628 16632
mulS 69 1
law 16634
subst 16597 16598 16565 16633 16635
intro 16636
gen 16637
mp 16568 16595 16638
gen 16639
gen 16640
mp 87 16562 16641
intro 16642
+ 112 17
* 16644 5
= 16645 1
* 1 18
* 5 16644
= 16648 1
+ 6816 64
+ 1543 11228
= 16651 1
+ 70 64
+ 148 11228
= 16654 5842
spec 66 1 1569
spec 65 5 16656
refl 16653
law 16658
subst 16655 64 59 16657 16659
+ 1 11228
= 16651 16661
spec 65 17 16656
refl 16650
law 16664
subst 16662 6816 70 16663 16665
subst 16652 16653 77 16660 16666
* 5 113
+ 1543 59
= 16668 16669
spec 73 17 10652
spec 16670 5 16671
subst 16649 16650 77 16667 16672
* 16644 1
* 1 16644
= 16674 16675
spec 66 18 1569
spec 16676 1 16677
subst 16646 16647 77 16673 16678
gen 16679
gen 16680
gen 16681
mp 81 16643 16682
intro 16683
* 17 15780
* 17 193
+ 69 16686
= 16685 16687
imp 72 16688
all 16689
* 5 13110
+ 59 16576
= 16691 16692
ind 72
* 17 3871
= 16695 1
= 69 1
+ 59 0
+ 69 0
= 16699 16621
refl 16698
law 16701
subst 16700 0 16576 16590 16702
= 1 16699
add0 59
law 16705
subst 16704 16698 59 16706 16702
subst 16697 16698 16692 16703 16707
= 16695 70
refl 16691
law 16710
subst 16709 13110 1 13114 16711
subst 16696 59 16692 16708 16712
mp 16693 16694 16713
* 112 15794
= 16715 1
* 17 9
s 18
* 112 16718
= 16719 1
+ 68 17
* 112 18
+ 16722 112
= 16723 1
+ 71 17
+ 417 148
+ 16726 112
= 16727 1
+ 70 17
+ 69 16729
+ 148 112
+ 417 16731
+ 417 1
= 16732 16733
* 112 6
= 1 16735
mulS 17 1
law 16737
refl 16686
law 16739
subst 16736 16686 16729 16738 16740
refl 16730
law 16742
subst 16734 16729 16686 16741 16743
+ 16726 1
+ 417 5842
= 16745 16746
+ 4814 5
+ 16748 1
+ 4814 8
= 16749 16750
all 16751
spec 23 69 1569
spec 16752 70 16753
spec 16747 17 16754
subst 16728 16730 16687 16744 16755
= 16723 5194
refl 16721
law 16758
subst 16757 68 71 1569 16759
subst 16724 16725 16687 16756 16760
mulS 17 8
law 16762
subst 16720 16721 16687 16761 16763
= 16715 322
addS 5 1
law 16766
refl 16685
law 16768
subst 16765 15780 9 16767 16769
subst 16716 16717 16687 16764 16770
intro 16771
gen 16772
mp 16690 16714 16773
gen 16774
gen 16775
mp 75 16684 16776
intro 16777
= 16564 14611
imp 65 16779
all 16780
= 16570 48
ind 65
= 16576 1
* 0 5
= 1 16785
spec 49 1 1569
refl 48
law 16788
subst 16786 48 0 16787 16789
subst 16784 0 48 16790 16580
mp 16782 16783 16791
= 16610 1
= 16607 1
+ 64 5
* 6 17
= 1 16796
spec 62 1 1569
spec 61 5 16798
refl 14611
law 16800
subst 16797 14611 16795 16799 16801
= 16607 42
refl 16605
law 16804
subst 16803 59 64 1569 16805
subst 16794 16795 14611 16802 16806
subst 16793 16605 14611 16807 16613
intro 16808
gen 16809
mp 16781 16792 16810
gen 16811
mp 67 16778 16812
intro 16813
* 6 193
+ 16564 193
= 16815 16816
imp 61 16817
all 16818
+ 16570 0
= 14735 16820
ind 61
= 14739 1
+ 16576 0
= 1 16824
add0 16570
law 16826
refl 16820
law 16828
subst 16825 16820 16570 16827 16829
subst 2323 16570 16820 16830 16583
subst 16823 0 16820 16831 14743
mp 16821 16822 16832
* 168 6
= 16834 1
+ 13332 168
= 16836 1
+ 60 6
+ 69 5
+ 16839 168
= 16840 1
+ 60 5
s 16842
+ 16839 17
s 16844
= 16845 1
+ 16605 1
s 16847
+ 16607 5
s 16849
= 16850 1
+ 16605 193
+ 16607 6
= 16853 15782
refl 16852
law 16855
subst 16854 16605 16564 16616 16856
= 1 16853
addS 16605 1
law 16859
subst 16858 16852 16848 16860 16856
subst 16851 16852 16816 16857 16861
= 16845 193
+ 16839 1
+ 16621 5
= 16864 16865
+ 509 1
+ 16733 5
= 16867 16868
all 16869
spec 29 59 1569
spec 16870 1 16871
spec 16866 5 16872
refl 16843
law 16874
subst 16863 16842 16847 16873 16875
subst 16846 16848 16816 16862 16876
addS 60 5
law 16878
subst 16841 16843 16816 16877 16879
= 16836 15786
subst 16881 58 60 1569 14860
subst 16837 16838 16816 16880 16882
mulS 6 1
law 16884
subst 16835 14858 16816 16883 16885
intro 16886
gen 16887
mp 16819 16833 16888
gen 16889
mp 63 16814 16890
intro 16891
* 51 193
= 16893 193
imp 56 16894
all 16895
* 51 0
= 16897 0
ind 56
mul0 51
law 16900
mp 16898 16899 16901
* 51 6
= 16903 1
+ 55 51
+ 229 51
= 16906 1
+ 55 0
s 16908
+ 229 0
s 16910
= 16911 1
s 55
= 230 193
refl 16913
law 16915
subst 16914 55 1 1569 16916
= 16911 193
add0 55
law 16919
refl 16909
law 16921
subst 16918 16908 55 16920 16922
subst 16912 16913 193 16917 16923
addS 55 0
law 16925
subst 16907 16909 193 16924 16926
mulS 51 1
law 16928
subst 16904 16905 193 16927 16929
intro 16930
gen 16931
mp 16896 16902 16932
mp 57 16892 16933
intro 16934
= 10599 1
+ 16570 1
+ 16576 5
= 16938 1
= 16938 13
refl 16937
law 16941
subst 16940 16570 0 16580 16942
subst 16939 2 1 16550 16943
mulS 1 0
law 16945
subst 16936 16937 1 16944 16946
gen 16947
mp 54 16935 16948
intro 16949
* 0 193
= 16951 0
imp 49 16952
all 16953
* 0 0
= 16955 0
ind 49
mul0 0
law 16958
mp 16956 16957 16959
* 0 6
= 16961 1
+ 48 0
+ 16785 0
= 16964 1
add0 48
law 16966
subst 16965 48 0 1569 16967
mulS 0 1
law 16969
subst 16962 16963 0 16968 16970
intro 16971
gen 16972
mp 16954 16960 16973
mp 50 16950 16974
intro 16975
= 113 25
imp 16977 5735
= 128 8
= 127 5
imp 16979 16980
all 16981
spec 40 17 1569
spec 16982 5 16983
spec 16978 1 16984
= 135 1
= 15842 1
spec 14 5 13106
subst 16987 13 8 16988 1569
subst 16986 42 8 16989 15878
mp 36 16985 16990
intro 16991
gen 16992
gen 16993
gen 16994
mp 47 16976 16995
intro 16996
+ 17 193
= 16998 15780
imp 16999 37
imp 38 17000
all 17001
= 3871 13110
imp 17003 104
ind 38
subst 16530 13110 1 13114 1569
subst 5574 3871 1 17006 15799
intro 17007
mp 17004 17005 17008
= 15837 9
inj 25 8
law 17011
+ 112 6
= 17013 1
subst 17014 15780 9 16767 1569
= 1 17013
addS 17 1
law 17017
refl 16998
law 17019
subst 17016 16998 15837 17018 17020
subst 15840 16998 9 17015 17021
mp 17010 17012 17022
mp 36 1569 17023
intro 17024
intro 17025
gen 17026
mp 17002 17009 17027
gen 17028
gen 17029
mp 41 16997 17030
intro 17031
+ 112 18
= 17033 1
+ 16644 5
= 17035 1
+ 10557 1
+ 17 112
+ 17038 1
= 17039 11273
spec 10505 17 10506
spec 17040 1 17041
= 17035 13
spec 5195 5 5196
refl 19
law 17045
subst 17043 18 10557 17044 17046
subst 17036 17037 31 17042 17047
= 1 17035
+ 16644 1
= 17050 11272
spec 5249 5 5250
spec 17051 1 17052
subst 17049 19 20 17053 17046
subst 17034 19 31 17048 17054
gen 17055
gen 17056
gen 17057
mp 35 17032 17058
intro 17059
+ 17 13
+ 135 17
= 1 17062
spec 5249 1 5250
spec 10504 5 17064
refl 26
law 17066
subst 17063 26 17061 17065 17067
= 17033 113
refl 20
law 17070
subst 17069 8 13 10797 17071
subst 17034 17061 26 17068 17072
subst 17036 20 26 17073 17053
gen 17074
gen 17075
gen 17076
mp 30 17060 17077
intro 17078
+ 18 193
+ 17 15780
= 17080 17081
imp 21 17082
all 17083
+ 8 0
+ 5 13110
= 17085 17086
ind 21
+ 18 0
= 17089 1
= 18 25
= 1 3871
refl 13110
law 17093
subst 17092 13110 1 13114 17094
refl 8
law 17096
subst 17091 1 13110 17095 17097
add0 8
law 17099
subst 17090 8 17086 17098 17100
mp 17087 17088 17101
+ 16644 6
= 17103 1
s 19
s 17035
= 17106 1
s 20
s 17033
= 17109 1
+ 17 9
+ 112 16718
= 17112 113
= 1 15794
subst 17114 15780 9 16767 15810
refl 17111
law 17116
subst 17113 9 15780 17115 17117
= 1 17112
addS 17 8
law 17120
subst 17119 17111 17108 17121 17117
subst 17110 17111 17081 17118 17122
= 17106 193
refl 17105
law 17125
subst 17124 19 20 1569 17126
subst 17107 17108 17081 17123 17127
addS 18 1
law 17129
subst 17104 17105 17081 17128 17130
intro 17131
gen 17132
mp 17084 17102 17133
gen 17134
gen 17135
mp 24 17079 17136
intro 17137
= 15780 13073
imp 14 17139
all 17140
= 13110 2
ind 14
+ 0 5
= 1 17144
refl 2
law 17146
subst 17145 2 1 16550 17147
subst 16528 1 2 17148 13114
mp 17142 17143 17149
= 16718 1
s 13
= 1 13076
spec 11 1 1569
spec 10 5 17154
subst 17153 13073 17152 17155 13126
= 16718 193
refl 9
law 17158
subst 17157 8 13 1569 17159
subst 17151 17152 13073 17156 17160
subst 15795 9 13073 17161 16767
intro 17162
gen 17163
mp 17141 17150 17164
gen 17165
mp 16 17138 17166
intro 17167
+ 6 193
s 15780
= 17169 17170
imp 10 17171
all 17172
+ 193 0
= 17174 13111
ind 10
+ 6 0
= 17177 1
subst 15734 1 13110 17095 15756
add0 193
law 17180
subst 17178 193 13111 17179 17181
mp 17175 17176 17182
+ 168 6
= 17184 1
s 7
s 13079
= 17187 1
s 9
s 16718
= 17190 193
refl 17189
law 17192
subst 17191 9 15780 17115 17193
= 17187 193
refl 17186
law 17196
subst 17195 7 9 1569 17197
subst 17188 17189 17170 17194 17198
addS 6 1
law 17200
subst 17185 17186 17170 17199 17201
intro 17202
gen 17203
mp 17173 17183 17204
gen 17205
mp 12 17168 17206
intro 17207
+ 0 193
= 17209 193
imp 3 17210
all 17211
+ 0 0
= 17213 0
ind 3
add0 0
law 17216
mp 17214 17215 17217
+ 0 6
= 17219 1
s 2
s 17144
= 17222 193
refl 17221
law 17224
subst 17223 2 1 1569 17225
addS 0 1
law 17227
subst 17220 17221 193 17226 17228
intro 17229
gen 17230
mp 17212 17218 17231
mp 4 17208 17232"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
