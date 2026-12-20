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
v n1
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
imp 18 11
= 5 0
imp 20 11
= 4 13
imp 22 7
all 23
imp 24 7
+ 1 3
v n2
= 26 27
imp 28 7
all 29
imp 30 7
* 1 5
s 32
= 4 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 1
= 27 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
s 27
+ 47 3
v n6
= 48 49
imp 50 7
all 51
imp 52 7
s 5
+ 54 3
v n3
* 47 56
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 5
= 13 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n9
* 5 72
s 73
+ 74 3
s 47
* 76 56
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 13 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 53 92
all 93
all 94
s 56
+ 96 3
s 13
* 98 5
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 56
= 27 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 95 114
imp 115 7
imp 116 7
imp 46 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
+ 5 3
= 126 56
imp 127 7
all 128
imp 129 7
v n5
* 5 131
= 97 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 130 137
imp 138 7
imp 139 7
imp 125 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 31 145
imp 25 146
imp 147 7
imp 21 148
imp 149 7
imp 150 7
imp 19 151
imp 152 7
= 55 56
imp 154 7
all 155
imp 156 7
imp 153 157
all 158
v n7
= 48 160
imp 161 7
all 162
imp 163 7
v n8
* 5 165
s 166
+ 167 3
= 168 78
imp 169 7
all 170
imp 171 7
+ 83 166
= 13 173
imp 174 7
all 175
imp 176 7
imp 177 7
imp 172 178
imp 179 7
imp 71 180
imp 164 181
all 182
all 183
s 131
* 185 5
s 186
= 97 187
imp 188 7
all 189
imp 190 7
* 3 187
+ 192 56
= 27 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 191 198
imp 199 7
imp 200 7
imp 184 201
imp 202 7
imp 203 7
imp 46 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
= 48 5
imp 213 7
all 214
imp 215 7
imp 212 216
all 217
imp 159 218
imp 218 159
imp 220 7
imp 219 221
imp 222 7
imp 12 223
all 224
all 225
imp 10 226
all 227"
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
= 330 17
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
imp 562 956
imp 1394 1597
imp 1578 1598
imp 1500 1599
all 1600
all 1601
all 1602
all 1603
all 1604
imp 1500 1589
all 1606
all 1607
all 1608
all 1609
all 1610
imp 1394 562
imp 956 1612
imp 1578 1613
imp 945 1614
imp 1500 1615
all 1616
all 1617
all 1618
all 1619
all 1620
imp 1306 191
all 1622
imp 473 191
imp 391 1624
all 1625
all 1626
all 1627
all 1615
all 1629
all 1630
all 1631
all 1632
imp 1586 1582
imp 1394 1634
imp 1578 1635
imp 945 1636
all 1637
all 1638
all 1639
all 1640
all 1641
imp 797 186
all 1643
imp 503 191
= 330 253
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 451 1650
imp 1651 89
imp 1652 89
imp 1394 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 387 1658
imp 495 1659
imp 1660 89
imp 394 1661
imp 1662 89
imp 1663 89
imp 1645 1664
imp 1665 89
imp 1666 1000
all 1667
imp 1644 1668
imp 1668 1644
hyp
imp 1505 191
imp 505 191
imp 399 1525
all 1674
all 1675
imp 1676 436
imp 1677 89
imp 1678 89
imp 232 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 563 691
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 562 1692
imp 1693 89
imp 1694 89
imp 1687 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 499 1700
imp 1500 1701
imp 1702 89
imp 1673 1703
imp 1704 89
imp 1705 89
imp 1672 1706
imp 1707 89
imp 1708 89
all 1709
+ 395 1
= 1711 51
imp 1712 89
all 1713
imp 1714 89
imp 1715 191
= 217 395
imp 1717 89
all 1718
imp 1719 89
v n11
* 5 1721
s 1722
+ 1723 1
= 1724 258
imp 1725 89
all 1726
imp 1727 89
+ 263 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 251 1736
imp 399 1737
all 1738
all 1739
imp 1740 436
imp 1741 89
imp 1742 89
imp 232 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
= 330 310
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 451 1756
imp 1757 89
imp 1758 89
imp 1751 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 387 1764
imp 1720 1765
imp 1766 89
imp 394 1767
imp 1768 89
imp 1769 89
imp 1716 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
spec 1336 112 1671
spec 1775 5 1776
= 7 127
imp 1778 89
all 1779
imp 1780 89
imp 1715 393
imp 1507 393
imp 510 1737
all 1784
all 1785
imp 1786 547
imp 1787 89
imp 1788 89
imp 232 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
= 1557 310
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1556 1802
imp 1803 89
imp 1804 89
imp 1797 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 945 1810
imp 1720 1811
imp 1812 89
imp 1783 1813
imp 1814 89
imp 1815 89
imp 1782 1816
imp 1817 89
= 169 511
imp 1819 89
all 1820
imp 1821 89
imp 1822 1525
all 1823
all 1824
s 309
* 1826 5
s 1827
= 330 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 112
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 1841 89
imp 1825 1842
imp 1843 89
imp 1844 89
imp 232 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 1586
imp 1069 1854
imp 1818 1855
imp 1720 1856
= 217 309
imp 1858 89
all 1859
imp 1860 89
+ 309 1
= 1862 51
imp 1863 89
all 1864
imp 1865 89
imp 1866 505
= 127 0
imp 1868 505
v n12
* 5 1870
s 1871
+ 1872 1
= 1873 258
imp 1874 89
all 1875
imp 1876 89
+ 263 1871
= 127 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 251 1885
imp 1445 1886
all 1887
all 1888
imp 1889 1541
imp 1890 89
imp 1891 89
imp 232 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 8 395
imp 1901 89
all 1902
imp 1903 89
+ 748 1
= 1905 401
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1487 1918
imp 1861 1919
imp 1920 89
imp 1869 1921
imp 1922 89
imp 1923 89
imp 1867 1924
imp 1925 89
= 1557 5
imp 1927 89
all 1928
imp 1929 89
imp 1751 1930
imp 1582 1931
imp 1926 1932
imp 1861 1933
all 1934
= 217 400
imp 1936 89
all 1937
imp 1938 89
+ 400 1
= 1940 51
imp 1941 89
all 1942
imp 1943 89
imp 1944 505
= 252 0
imp 1946 505
= 304 395
imp 1948 89
all 1949
imp 1950 89
v n13
* 5 1952
s 1953
+ 1954 1
= 1955 258
imp 1956 89
all 1957
imp 1958 89
+ 263 1953
= 127 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
imp 251 1967
imp 1445 1968
all 1969
all 1970
imp 1971 1541
imp 1972 89
imp 1973 89
imp 232 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
= 8 309
imp 1983 89
all 1984
imp 1985 89
+ 1826 1
= 1987 512
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 89
imp 1982 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1951 2000
imp 1939 2001
imp 2002 89
imp 1947 2003
imp 2004 89
imp 2005 89
imp 1945 2006
imp 2007 89
imp 399 1886
all 2009
all 2010
imp 2011 436
imp 2012 89
imp 2013 89
imp 232 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 1905 5
imp 2023 89
all 2024
imp 2025 89
imp 2022 2026
imp 1582 2027
imp 2008 2028
imp 1939 2029
all 2030
all 2031
= 217 511
imp 2033 89
all 2034
imp 2035 89
+ 511 1
= 2037 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 505
v n14
* 5 2043
s 2044
+ 2045 1
= 2046 258
imp 2047 89
all 2048
imp 2049 89
+ 263 2044
= 127 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 251 2058
imp 1445 2059
all 2060
all 2061
imp 2062 1541
imp 2063 89
imp 2064 89
imp 232 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 1557 1510
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 1556 2078
imp 2079 89
imp 2080 89
imp 2073 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 945 2086
imp 2036 2087
imp 2088 89
imp 1508 2089
imp 2090 89
imp 2091 89
imp 2042 2092
imp 2093 89
imp 399 1968
all 2095
all 2096
imp 2097 436
imp 2098 89
imp 2099 89
imp 232 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 1586
imp 1582 2109
imp 2094 2110
imp 2036 2111
all 2112
all 2113
all 2114
spec 1610 127 1671
spec 2115 17 2116
spec 2032 1 2117
spec 1935 112 2118
spec 1857 5 2119
mp 1500 2120 1671
mp 1708 2121 1671
imp 1507 191
imp 1751 1805
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 945 2128
imp 1720 2129
imp 2130 89
imp 2123 2131
imp 2132 89
imp 2133 89
imp 1716 2134
imp 2135 89
= 7 252
imp 2137 89
all 2138
imp 2139 89
imp 2136 2140
spec 2141 1 1671
mp 1708 2142 1671
mp 1781 2122 2143
mp 1475 2144 1671
mp 1582 1671 2145
intro 2146
gen 2147
mp 1710 1777 2148
intro 2149
dne 2150
intro 2151
gen 2152
intro 2153
mp 1670 1671 2154
imp 1448 1541
imp 2156 89
imp 2157 89
imp 232 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 1687 89
all 2169
imp 2170 89
spec 1349 112 1671
spec 2171 17 2172
= 169 127
imp 2174 89
all 2175
imp 2176 89
= 330 5
imp 2178 89
all 2179
imp 2180 89
imp 1505 393
imp 510 1525
all 2183
all 2184
imp 2185 547
imp 2186 89
imp 2187 89
imp 232 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 1695
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 499 2201
imp 1500 2202
imp 2203 89
imp 506 2204
imp 2205 89
imp 2206 89
imp 2182 2207
imp 2208 89
imp 1715 505
imp 1445 1737
all 2211
all 2212
imp 2213 1541
imp 2214 89
imp 2215 89
imp 232 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 1805
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 945 2229
imp 1720 2230
imp 2231 89
imp 1508 2232
imp 2233 89
imp 2234 89
imp 2210 2235
imp 2236 89
= 330 252
imp 2238 89
all 2239
imp 2240 89
imp 1586 2241
imp 1853 2242
imp 2237 2243
imp 945 2244
imp 1866 1507
imp 1868 1507
imp 1822 1886
all 2248
all 2249
imp 2250 1842
imp 2251 89
imp 2252 89
imp 232 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1913
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1487 2266
imp 1861 2267
imp 2268 89
imp 2247 2269
imp 2270 89
imp 2271 89
imp 2246 2272
imp 2273 89
= 563 17
imp 2275 89
all 2276
imp 2277 89
imp 1930 2278
imp 1751 2279
imp 2274 2280
imp 1487 2281
all 2282
imp 2026 1582
imp 2022 2284
imp 2008 2285
imp 1951 2286
all 2287
all 2288
imp 2108 1634
imp 2094 2290
imp 945 2291
all 2292
all 2293
all 2294
spec 1641 127 1671
spec 2295 17 2296
spec 2289 5 2297
spec 2283 112 2298
spec 2245 1 2299
= 0 17
imp 2301 89
= 2 112
imp 2303 89
all 2304
imp 2305 89
= 0 1
imp 2307 89
imp 2308 308
imp 97 2309
spec 210 0 1671
spec 2310 17 2311
spec 97 17 1671
mp 2306 2312 2313
refl 0
law 2315
subst 191 0 17 1671 2316
mp 505 1671 2317
intro 2318
mp 2302 2314 2319
mp 499 2300 2320
mp 2209 2321 1671
mp 2166 2322 1671
spec 1854 1 1671
mp 2166 2324 1671
mp 2181 2323 2325
mp 2177 1671 2326
intro 2327
gen 2328
mp 2168 2173 2329
intro 2330
dne 2331
intro 2332
gen 2333
intro 2334
mp 1669 2155 2335
intro 2336
intro 2337
gen 2338
gen 2339
intro 2340
gen 2341
intro 2342
imp 956 89
imp 912 1000
spec 486 5 1671
spec 2345 17 2346
= 563 127
imp 2348 89
all 2349
imp 2350 89
spec 181 112 1671
= 1557 17
imp 2353 89
all 2354
imp 2355 89
imp 108 1930
imp 2356 2357
= 1905 17
imp 2359 89
all 2360
imp 2361 89
imp 108 2026
imp 2362 2363
all 2364
spec 125 329 1671
spec 2365 1 2366
spec 2358 112 2367
mp 1586 2368 1671
imp 1715 1507
imp 1822 1737
all 2371
all 2372
imp 2373 1842
imp 2374 89
imp 2375 89
imp 232 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
= 1905 310
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 1904 2389
imp 2390 89
imp 2391 89
imp 2384 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 1487 2397
imp 1720 2398
imp 2399 89
imp 2247 2400
imp 2401 89
imp 2402 89
imp 2370 2403
imp 2404 89
= 113 127
imp 2406 89
all 2407
imp 2408 89
imp 2196 1556
imp 2409 2410
imp 2405 2411
imp 1487 2412
imp 1866 1868
imp 1946 1868
= 169 1509
imp 2416 89
all 2417
imp 2418 89
imp 2419 1886
all 2420
all 2421
s 400
* 2423 5
s 2424
= 330 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 112
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 89
imp 2422 2439
imp 2440 89
imp 2441 89
imp 232 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
= 1987 401
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 1986 2455
imp 2456 89
imp 2457 89
imp 2450 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 1951 2463
imp 1861 2464
imp 2465 89
imp 2415 2466
imp 2467 89
imp 2468 89
imp 2414 2469
imp 2470 89
= 25 252
imp 2472 89
all 2473
imp 2474 89
imp 1751 1904
imp 2475 2476
imp 2471 2477
imp 1951 2478
all 2479
= 304 309
imp 2481 89
all 2482
imp 2483 89
= 395 0
imp 2485 505
= 8 400
imp 2487 89
all 2488
imp 2489 89
+ 2423 1
= 2491 512
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 1982 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2484 2504
imp 1939 2505
imp 2506 89
imp 2486 2507
imp 2508 89
imp 2509 89
imp 1945 2510
imp 2511 89
imp 2022 1986
imp 956 2513
imp 2512 2514
imp 2484 2515
all 2516
all 2517
imp 2108 562
imp 956 2519
imp 2094 2520
imp 945 2521
all 2522
all 2523
all 2524
spec 1632 127 1671
spec 2525 112 2526
spec 2518 17 2527
spec 2480 5 2528
spec 2413 1 2529
mp 945 2530 1671
mp 1578 2531 1671
mp 956 2532 1671
mp 1394 2533 1671
mp 562 2369 2534
mp 2351 2352 2535
intro 2536
mp 2344 2347 2537
intro 2538
intro 2539
intro 2540
intro 2541
gen 2542
gen 2543
gen 2544
gen 2545
gen 2546
mp 1642 2343 2547
intro 2548
imp 1505 89
imp 1720 2413
imp 1861 2479
all 2552
imp 1939 2516
all 2554
all 2555
imp 2036 2522
all 2557
all 2558
all 2559
spec 1620 127 1671
spec 2560 112 2561
spec 2556 17 2562
spec 2553 5 2563
spec 2551 1 2564
= 1711 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
= 7 395
imp 2571 89
all 2572
imp 2573 89
imp 2570 2574
spec 486 127 1671
spec 2575 51 2576
mp 2550 2577 1671
mp 1500 2565 2578
mp 945 2579 1671
mp 1578 2580 1671
mp 956 2581 1671
mp 1394 2582 1671
mp 562 1671 2583
intro 2584
= 1 5
imp 236 527
all 2587
all 2588
imp 2589 343
imp 2590 89
imp 2591 89
imp 232 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 236 1525
all 2601
all 2602
imp 2603 343
imp 2604 89
imp 2605 89
imp 232 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 721
spec 723 127 1671
spec 2615 1 2616
imp 1069 1525
all 2618
all 2619
* 329 5
s 2621
= 563 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 127
= 17 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
imp 2620 2636
imp 2637 89
imp 2638 89
imp 232 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
= 25 0
imp 2648 89
all 2649
imp 2650 89
spec 1622 5 1671
imp 1868 191
imp 1751 2392
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 1487 2658
imp 1720 2659
imp 2660 89
imp 2653 2661
imp 2662 89
imp 2663 89
imp 1716 2664
imp 2665 89
imp 2666 191
imp 1715 2667
imp 1866 191
= 330 401
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 451 2674
imp 2675 89
imp 2676 89
imp 2022 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 387 2682
imp 1861 2683
imp 2684 89
imp 394 2685
imp 2686 89
imp 2687 89
imp 2669 2688
imp 2689 89
imp 2690 191
imp 1866 2691
all 2692
spec 1627 127 1671
spec 2693 112 2694
spec 2668 17 2695
mp 1505 2696 1671
mp 1578 2697 1671
subst 121 17 0 2698 1671
mp 2651 2652 2699
subst 2647 5 0 2700 1671
mp 2600 2617 2701
refl 1
law 2703
subst 2586 1 51 2702 2704
subst 1556 51 1 2705 1671
mp 562 1671 2706
intro 2707
mp 2550 2585 2708
intro 2709
dne 2710
intro 2711
intro 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
mp 1633 2549 2720
intro 2721
mp 392 1671 1671
intro 2723
intro 2724
mp 472 1671 2725
intro 2726
dne 2727
mp 391 2728 1671
intro 2729
intro 2730
gen 2731
gen 2732
gen 2733
mp 1628 2722 2734
intro 2735
spec 214 1 1671
spec 213 0 2737
mp 1306 2738 1671
spec 97 1 1671
mp 97 2739 2740
intro 2741
gen 2742
mp 1623 2736 2743
intro 2744
imp 2666 2658
imp 1487 2746
imp 1720 2747
imp 2690 2682
imp 387 2749
imp 1861 2750
all 2751
spec 478 127 1671
spec 2752 112 2753
spec 2748 17 2754
mp 1500 2755 1671
mp 945 2756 1671
mp 1578 2757 1671
= 128 17
imp 2759 89
all 2760
imp 2761 89
imp 108 1117
imp 2762 2763
all 2764
spec 125 5 1671
spec 2765 1 2766
spec 123 127 2767
imp 2185 1363
imp 2769 89
imp 2770 89
imp 232 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 128 252
imp 2780 89
all 2781
imp 2782 89
= 1557 1450
imp 2784 89
all 2785
imp 2786 89
+ 1455 252
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 89
imp 2213 2796
imp 2797 89
imp 2798 89
imp 232 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2384 121
imp 2807 2808
imp 2783 2809
imp 2484 2810
= 304 400
imp 2812 89
all 2813
imp 2814 89
= 1501 395
imp 2816 89
all 2817
imp 2818 89
= 563 1828
imp 2820 89
all 2821
imp 2822 89
+ 1833 127
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 89
imp 2250 2832
imp 2833 89
imp 2834 89
imp 232 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2450 108
imp 2843 2844
imp 2819 2845
imp 2815 2846
all 2847
= 304 511
imp 2849 89
all 2850
imp 2851 89
= 1711 112
imp 2853 89
all 2854
imp 2855 89
imp 2419 1968
all 2857
all 2858
= 563 2425
imp 2860 89
all 2861
imp 2862 89
+ 2430 127
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 232 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 510 1968
all 2884
all 2885
imp 2886 547
imp 2887 89
imp 2888 89
imp 232 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 108
imp 2883 2898
imp 2856 2899
imp 2852 2900
all 2901
all 2902
= 304 1509
imp 2904 89
all 2905
imp 2906 89
imp 2062 1464
imp 2908 89
imp 2909 89
imp 232 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 510 2059
all 2919
all 2920
imp 2921 547
imp 2922 89
imp 2923 89
imp 232 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 108
imp 2918 2933
imp 132 2934
imp 2907 2935
all 2936
all 2937
all 2938
spec 1495 252 1671
spec 2939 17 2940
spec 2903 112 2941
spec 2848 5 2942
spec 2811 1 2943
= 304 216
imp 2945 89
all 2946
imp 2947 89
imp 1253 308
imp 2948 2949
imp 108 308
imp 387 2951
all 2952
spec 125 51 1671
spec 2953 216 2954
spec 2950 252 2955
spec 102 51 1671
mp 2948 2956 2957
mp 1720 2958 1671
mp 1951 2944 2959
mp 2409 2960 1671
mp 2779 2961 1671
mp 1552 2962 1671
mp 108 2768 2963
mp 1556 2964 1671
intro 2965
mp 1561 1671 1671
intro 2967
intro 2968
mp 1563 1671 2969
intro 2970
dne 2971
mp 1561 2966 2972
intro 2973
mp 1556 1671 1671
intro 2975
intro 2976
mp 1563 1671 2977
intro 2978
dne 2979
mp 1556 2974 2980
intro 2981
mp 1564 1671 1671
intro 2983
intro 2984
mp 1566 1671 2985
intro 2986
dne 2987
mp 1564 2982 2988
intro 2989
mp 1552 1671 1671
intro 2991
intro 2992
mp 1566 1671 2993
intro 2994
dne 2995
mp 1552 2990 2996
intro 2997
mp 1567 2998 1671
mp 2475 1671 2999
intro 3000
gen 3001
mp 1569 2758 3002
intro 3003
dne 3004
intro 3005
intro 3006
intro 3007
intro 3008
intro 3009
gen 3010
gen 3011
gen 3012
gen 3013
gen 3014
mp 1621 2745 3015
intro 3016
imp 562 89
spec 486 1 1671
spec 485 112 3019
= 330 112
imp 3021 89
all 3022
imp 3023 89
spec 181 17 1671
imp 121 1586
imp 840 3026
all 2358
spec 125 168 1671
spec 3028 5 3029
spec 3027 17 3030
mp 1582 3031 1671
imp 1556 2409
imp 2196 3033
imp 2405 3034
imp 1720 3035
imp 1904 2475
imp 1751 3037
imp 2471 3038
imp 1861 3039
all 3040
imp 1986 956
imp 2022 3042
imp 2512 3043
imp 1939 3044
all 3045
all 3046
imp 2108 1597
imp 2094 3048
imp 2036 3049
all 3050
all 3051
all 3052
spec 1604 127 1671
spec 3053 112 3054
spec 3047 17 3055
spec 3041 5 3056
spec 3036 1 3057
mp 1500 3058 1671
mp 1578 3059 1671
mp 1394 3060 1671
mp 562 3061 1671
mp 956 3032 3062
mp 3024 3025 3063
intro 3064
mp 3018 3020 3065
intro 3066
intro 3067
intro 3068
intro 3069
gen 3070
gen 3071
gen 3072
gen 3073
gen 3074
mp 1611 3017 3075
intro 3076
imp 1582 89
imp 1586 89
imp 3079 562
spec 490 17 1671
spec 3080 5 3081
imp 2196 1930
imp 840 3083
imp 2405 3084
imp 1487 3085
imp 1720 3086
imp 1751 2026
imp 2356 3088
imp 2471 3089
imp 1951 3090
imp 1861 3091
all 3092
= 1987 5
imp 3094 89
all 3095
imp 3096 89
imp 2022 3097
imp 1582 3098
imp 2512 3099
imp 2484 3100
imp 1939 3101
all 3102
all 3103
imp 945 2111
imp 2036 3105
all 3106
all 3107
all 3108
spec 1595 127 1671
spec 3109 112 3110
spec 3104 17 3111
spec 3093 5 3112
spec 3087 1 3113
mp 1500 3114 1671
spec 2953 1 2954
spec 2952 112 3116
imp 2196 308
imp 1751 308
all 3119
spec 835 127 1671
spec 2950 127 2955
mp 2948 3122 2957
mp 1500 3123 1671
mp 1487 3121 3124
spec 3120 5 3125
spec 3118 1 3126
mp 1394 3127 1671
mp 308 3117 3128
mp 562 3129 1671
mp 945 3115 3130
mp 1578 3131 1671
mp 1582 3132 1671
mp 1394 3133 1671
mp 1586 2368 3134
mp 562 3135 1671
mp 2351 2352 3136
intro 3137
mp 3078 3082 3138
intro 3139
intro 3140
intro 3141
intro 3142
gen 3143
gen 3144
gen 3145
gen 3146
gen 3147
mp 1605 3077 3148
intro 3149
+ 691 1
= 3151 17
imp 3152 89
all 3153
imp 3154 89
* 17 309
= 1905 3156
imp 3157 89
all 3158
imp 3159 89
+ 3156 1
= 3161 5
imp 3162 89
all 3163
imp 3164 89
imp 3165 2026
imp 3160 3166
= 1987 17
imp 3168 89
all 3169
imp 3170 89
imp 108 3097
imp 3171 3172
all 3173
* 1 252
spec 125 420 1671
spec 3174 3175 3176
spec 3167 5 3177
mp 1561 3178 1671
= 169 2423
imp 3180 89
all 3181
imp 3182 89
imp 3183 1525
all 3184
all 3185
* 112 400
s 3187
+ 3188 1
s 748
* 3190 5
s 3191
= 3189 3192
imp 3193 89
all 3194
imp 3195 89
* 1 3192
+ 3197 3187
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3196 3203
imp 3204 89
imp 3205 89
imp 3186 3206
imp 3207 89
imp 3208 89
imp 232 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
= 1557 127
imp 3218 89
all 3219
imp 3220 89
s 511
= 169 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 1737
all 3227
all 3228
* 127 511
s 3230
+ 3231 1
s 1826
* 3233 5
s 3234
= 3232 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 3230
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
imp 3229 3249
imp 3250 89
imp 3251 89
imp 232 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 2224 3165
imp 3260 3261
imp 3221 3262
imp 2484 3263
= 1905 252
imp 3265 89
all 3266
imp 3267 89
s 1509
= 169 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 1886
all 3274
all 3275
s 2423
* 3277 5
s 3278
= 563 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 127
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3276 3293
imp 3294 89
imp 3295 89
imp 232 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 2261 108
imp 3304 3305
imp 3268 3306
imp 2815 3307
all 3308
= 1987 112
imp 3310 89
all 3311
imp 3312 89
s 1721
= 169 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 1968
all 3319
all 3320
s 3222
* 3322 5
s 3323
= 563 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 127
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
imp 3321 3338
imp 3339 89
imp 3340 89
imp 232 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 2898
imp 3313 3350
imp 2852 3351
all 3352
all 3353
spec 2939 329 2940
spec 3354 17 3355
spec 3309 3175 3356
spec 3264 5 3357
mp 1951 3358 2959
mp 840 3359 1671
* 112 511
s 3361
+ 3362 1
= 3363 3235
imp 3364 89
all 3365
imp 3366 89
+ 3240 3361
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 89
imp 3229 3376
imp 3377 89
imp 3378 89
imp 232 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 2384 3387
imp 752 1886
all 3389
all 3390
* 112 1509
s 3392
+ 3393 1
= 3394 758
imp 3395 89
all 3396
imp 3397 89
+ 763 3392
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
imp 3406 89
imp 3391 3407
imp 3408 89
imp 3409 89
imp 232 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 2022 3418
all 3419
spec 1248 252 1671
spec 3420 112 3421
spec 3388 1 3422
mp 1552 3423 1671
mp 3217 3360 3424
mp 2779 3425 1671
mp 3155 3179 3426
intro 3427
mp 1561 3428 2972
intro 3429
mp 1556 3430 2980
intro 3431
mp 1564 3432 2988
intro 3433
mp 1552 3434 2996
intro 3435
mp 1567 3436 1671
mp 2356 1671 3437
intro 3438
gen 3439
mp 1569 2758 3440
intro 3441
dne 3442
intro 3443
intro 3444
intro 3445
intro 3446
intro 3447
gen 3448
gen 3449
gen 3450
gen 3451
gen 3452
mp 1596 3150 3453
intro 3454
= 882 5
imp 3456 89
all 3457
imp 3458 89
imp 192 121
imp 3459 3460
spec 1344 5 1671
spec 3461 1 3462
= 1501 127
imp 3464 89
all 3465
imp 3466 89
= 1557 1828
imp 3468 89
all 3469
imp 3470 89
+ 1833 252
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 1825 3480
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 1552 3459
imp 3491 3492
imp 3467 3493
= 1711 252
imp 3495 89
all 3496
imp 3497 89
imp 2419 1737
all 3499
all 3500
imp 3501 2872
imp 3502 89
imp 3503 89
imp 232 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 2384 1341
imp 3512 3513
imp 3498 3514
all 3515
= 1862 112
imp 3517 89
all 3518
imp 3519 89
= 169 1721
imp 3521 89
all 3522
imp 3523 89
imp 3524 1886
all 3525
all 3526
* 3222 5
s 3528
= 563 3529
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
imp 232 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 510 1886
all 3555
all 3556
imp 3557 547
imp 3558 89
imp 3559 89
imp 232 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 1341
imp 3554 3569
imp 3520 3570
all 3571
all 3572
imp 1971 1464
imp 3574 89
imp 3575 89
imp 232 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 2897 1341
imp 3584 3585
imp 132 3586
all 3587
all 3588
all 3589
spec 1482 127 1671
spec 3590 112 3591
spec 3573 17 3592
spec 3516 5 3593
spec 3494 1 3594
mp 132 3595 1671
mp 1475 3596 1671
mp 558 3597 1671
mp 1341 3463 3598
imp 308 2308
spec 189 0 1671
spec 3600 1 3601
imp 1552 308
mp 1487 3121 1671
spec 3120 17 3604
spec 3603 1 3605
mp 558 3606 1671
mp 308 3602 3607
subst 2586 1 0 1671 2704
mp 2307 3608 3609
intro 3610
mp 192 3599 3611
intro 3612
intro 3613
intro 3614
intro 3615
gen 3616
gen 3617
gen 3618
gen 3619
gen 3620
mp 1496 3455 3621
intro 3622
imp 1751 89
all 3624
imp 2022 89
all 3626
imp 3627 89
spec 1349 252 1671
spec 3628 1 3629
* 127 1
= 3631 112
imp 3632 89
all 3633
imp 3634 89
* 252 1
= 3636 5
imp 3637 89
all 3638
imp 3639 89
imp 2373 3480
imp 3641 89
imp 3642 89
imp 232 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
* 395 112
s 3652
+ 3653 1
= 3654 1828
imp 3655 89
all 3656
imp 3657 89
+ 1833 3652
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 3666 89
imp 2373 3667
imp 3668 89
imp 3669 89
imp 232 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
* 309 127
s 3679
+ 3680 1
= 3681 2425
imp 3682 89
all 3683
imp 3684 89
+ 2430 3679
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
imp 2422 3694
imp 3695 89
imp 3696 89
imp 232 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
* 127 5
= 3706 1
imp 2450 3707
imp 3705 3708
imp 3524 1968
all 3710
all 3711
imp 3712 3543
imp 3713 89
imp 3714 89
imp 232 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
= 330 3529
imp 3724 89
all 3725
imp 3726 89
+ 3534 112
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 3712 3736
imp 3737 89
imp 3738 89
imp 232 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 104
imp 3723 3748
all 3749
imp 2921 1363
imp 3751 89
imp 3752 89
imp 232 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 2932 104
imp 3761 3762
all 3763
all 3764
spec 1379 395 1671
spec 3765 127 3766
spec 3750 882 3767
spec 3709 17 3768
imp 1069 1886
all 3770
all 3771
= 3681 2622
imp 3773 89
all 3774
imp 3775 89
+ 2627 3679
= 17 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3776 3782
imp 3783 89
imp 3784 89
imp 3772 3785
imp 3786 89
imp 3787 89
imp 232 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 1721 309
= 169 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 1886
all 3802
all 3803
* 309 112
s 3805
+ 3806 1
+ 511 252
s 3808
* 3809 5
s 3810
= 3807 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 3805
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
imp 3824 89
imp 3804 3825
imp 3826 89
imp 3827 89
imp 232 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3568 3836
+ 1870 395
= 169 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 1968
all 3843
all 3844
* 400 112
s 3846
+ 3847 1
+ 1509 127
s 3849
* 3850 5
s 3851
= 3848 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 3846
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
imp 3845 3866
imp 3867 89
imp 3868 89
imp 232 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 2108 3877
all 3878
= 1905 2425
imp 3880 89
all 3881
imp 3882 89
+ 2430 395
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 3501 3892
imp 3893 89
imp 3894 89
imp 232 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3527 3736
imp 3904 89
imp 3905 89
imp 232 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 399 2059
all 3915
all 3916
imp 3917 436
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 1952 395
= 169 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 2059
all 3934
all 3935
+ 1721 127
s 3937
* 3938 5
s 3939
= 1405 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 1403
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3956 89
imp 232 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3928 3965
all 3966
all 3967
imp 3914 3968
v n15
* 5 3970
s 3971
+ 3972 1
= 3973 258
imp 3974 89
all 3975
imp 3976 89
+ 263 3971
= 127 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 251 3985
imp 399 3986
all 3987
all 3988
imp 3989 436
imp 3990 89
imp 3991 89
imp 232 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 1399 3986
all 4001
all 4002
imp 4003 1423
imp 4004 89
imp 4005 89
imp 232 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4000 4014
all 4015
all 4016
imp 2108 4017
all 4018
spec 1440 395 1671
spec 4019 252 4020
spec 3969 112 4021
mp 3903 4022 1671
spec 3879 5 4023
spec 3837 1 4024
mp 1751 4025 1671
subst 3796 1037 127 1671 4026
mp 3678 3769 4027
mp 3651 4028 1671
= 882 882
= 3631 3706
imp 4031 89
spec 4032 1 1671
refl 882
law 4034
mp 4030 4033 4035
intro 4036
subst 3640 882 17 4029 4037
mp 3635 1671 4038
intro 4039
gen 4040
mp 3625 3630 4041
intro 4042
dne 4043
mp 886 1671 4044
intro 4045
gen 4046
mp 131 1671 4047
intro 4048
dne 4049
intro 4050
intro 4051
intro 4052
gen 4053
gen 4054
gen 4055
gen 4056
gen 4057
mp 1483 3623 4058
intro 4059
imp 752 527
all 4061
all 4062
imp 4063 772
imp 4064 89
imp 4065 89
imp 232 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
+ 400 748
= 169 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 527
all 4080
all 4081
+ 395 420
s 4083
* 4084 5
s 4085
= 1405 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 1403
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 89
imp 4082 4100
imp 4101 89
imp 4102 89
imp 232 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4074 4111
all 4112
imp 1436 4113
all 4114
imp 236 416
all 4116
all 4117
imp 4118 343
imp 4119 89
imp 4120 89
imp 232 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 309 0
= 169 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 416
all 4135
all 4136
* 127 112
s 4138
+ 4139 1
+ 252 0
s 4141
* 4142 5
s 4143
= 4140 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 4138
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
imp 4157 89
imp 4137 4158
imp 4159 89
imp 4160 89
imp 232 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4129 4169
all 4170
ind 1436
+ 400 0
= 169 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 527
all 4178
all 4179
+ 395 0
s 4181
* 4182 5
s 4183
= 330 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 112
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4180 4198
imp 4199 89
imp 4200 89
imp 232 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 1 69
= 70 17
imp 2600 721
spec 723 112 1671
spec 4212 1 4213
mp 4129 4214 1671
subst 2586 1 51 4215 2704
spec 53 5 1671
subst 4211 51 1 4216 4217
refl 59
law 4219
subst 4210 59 5 4218 4220
imp 1069 527
all 4222
all 4223
= 1557 2622
imp 4225 89
all 4226
imp 4227 89
+ 2627 252
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 4236 89
imp 4224 4237
imp 4238 89
imp 4239 89
imp 232 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
+ 17 0
+ 112 0
= 1 4250
add0 17
law 4252
refl 4249
law 4254
subst 4251 4249 17 4253 4255
subst 4248 17 4249 4256 1671
subst 4209 5 59 4221 4257
intro 4258
gen 4259
mp 4171 4172 4260
= 5 3175
imp 4262 89
imp 2196 4263
imp 4264 89
imp 4265 89
all 4266
= 169 1826
imp 4268 89
all 4269
imp 4270 89
imp 4271 1525
all 4272
all 4273
s 531
* 4275 5
s 4276
= 330 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 112
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 89
imp 4274 4291
imp 4292 89
imp 4293 89
imp 232 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
* 1 395
= 5 4303
imp 4304 89
imp 2224 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4302 4310
imp 752 1737
all 4312
all 4313
imp 4314 772
imp 4315 89
imp 4316 89
imp 232 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
* 1 309
= 5 4326
imp 4327 89
imp 3568 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4325 4333
all 4334
spec 808 127 1671
spec 4335 5 4336
spec 4311 1 4337
mp 4074 4338 1671
+ 511 1826
= 169 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 1525
all 4345
all 4346
* 395 127
s 4348
+ 4349 1
+ 309 531
s 4351
* 4352 5
s 4353
= 4350 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 4348
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 89
imp 4347 4368
imp 4369 89
imp 4370 89
imp 232 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
+ 1509 2423
= 169 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 1737
all 4385
all 4386
s 4075
* 4388 5
s 4389
= 330 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 112
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
imp 4387 4404
imp 4405 89
imp 4406 89
imp 232 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
* 882 252
* 3706 395
= 4417 1
* 112 3175
* 127 691
= 4420 3631
= 1 17
refl 5
law 4423
subst 4422 5 3175 1671 4424
refl 4419
law 4426
subst 4421 3175 5 4425 4427
* 1 1219
= 1 4420
= 4420 1
* 798 252
* 452 1
* 5 3631
= 4433 4434
spec 86 1 1671
spec 85 112 4436
spec 4435 252 4437
= 4417 4303
* 1 127
= 3631 4440
spec 66 112 1671
spec 4441 1 4442
refl 4416
law 4444
subst 4439 882 798 4443 4445
= 1 4417
* 3706 1
* 127 59
= 4448 4449
* 252 5
* 4451 1
* 252 59
= 4452 4453
all 4454
spec 86 112 1671
spec 4455 1 4456
spec 4450 252 4457
subst 4447 4416 4419 4458 4445
subst 4431 4416 4432 4446 4459
subst 4431 4432 4429 4438 4460
subst 4430 4419 4429 4461 4427
subst 4418 4432 4429 4438 4446
subst 4418 4429 4419 4462 4463
subst 4418 4419 148 4428 4464
imp 1069 1737
all 4466
all 4467
* 3679 511
s 4469
+ 4470 1
= 4471 2622
imp 4472 89
all 4473
imp 4474 89
+ 2627 4469
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 4468 4484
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
s 133
+ 127 168
+ 252 112
s 4498
= 4499 1
+ 17 127
+ 51 4501
+ 252 329
= 1 4503
= 4503 1
+ 51 17
+ 127 4506
+ 51 112
+ 252 4508
= 4509 1
+ 51 133
+ 51 4498
= 4512 304
+ 1 252
= 1501 4514
spec 15 127 1671
spec 4515 17 4516
refl 4511
law 4518
subst 4513 133 4501 4517 4519
+ 252 304
+ 51 1501
= 4521 4522
+ 395 8
+ 5 1711
= 4524 4525
all 4526
spec 34 127 1671
spec 4527 51 4528
spec 4523 17 4529
subst 4510 4511 4502 4520 4530
= 4503 1501
= 329 1
+ 17 51
+ 1 112
= 113 4535
spec 15 17 1671
spec 4536 51 4537
+ 112 51
= 1 4539
= 4539 1
s 4249
s 4250
= 4543 193
refl 4542
law 4545
subst 4544 4249 17 4253 4546
addS 17 0
law 4548
subst 4541 4542 168 4547 4549
refl 4534
law 4551
subst 4540 4534 168 4550 4552
subst 4533 4534 4506 4538 4553
refl 4497
law 4555
subst 4532 168 4506 4554 4556
subst 4505 4507 4502 4531 4557
subst 4504 4497 4502 4558 4556
+ 4501 51
+ 112 252
+ 4561 51
= 4562 1
+ 51 127
+ 17 4564
+ 112 304
+ 51 113
= 4566 4567
+ 127 8
+ 5 128
= 4569 4570
all 4571
spec 34 17 1671
spec 4572 51 4573
spec 4568 127 4574
+ 127 51
+ 17 4576
+ 252 51
+ 112 4578
= 4579 113
spec 4515 51 4516
refl 4577
law 4582
subst 4580 4576 4564 4581 4583
+ 4561 1
+ 112 1501
= 4585 4586
+ 127 5
+ 4588 1
= 4589 4569
all 4590
spec 23 17 1671
spec 4591 127 4592
spec 4587 51 4593
subst 4563 4577 4565 4584 4594
subst 4563 4565 4502 4575 4595
s 4501
= 1 4562
+ 4501 0
s 4599
+ 4561 0
s 4601
= 4602 193
add0 4501
law 4604
refl 4600
law 4606
subst 4603 4599 4501 4605 4607
addS 4501 0
law 4609
subst 4563 4600 4597 4608 4610
refl 4560
law 4612
subst 4598 4560 4597 4611 4613
= 4499 193
refl 4496
law 4616
subst 4615 133 4501 4517 4617
subst 4500 4597 4560 4614 4618
subst 4500 4560 4502 4596 4619
subst 4500 4502 4497 4559 4620
+ 511 309
= 169 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 1525
all 4627
all 4628
+ 309 252
s 4630
* 4631 5
s 4632
= 3654 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 3652
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
imp 4646 89
imp 4629 4647
imp 4648 89
imp 4649 89
imp 232 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
+ 1509 400
= 169 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 1737
all 4664
all 4665
s 1395
* 4667 5
s 4668
= 330 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 112
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 89
imp 4666 4683
imp 4684 89
imp 4685 89
imp 232 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
s 4659
= 169 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 1737
all 4700
all 4701
s 4667
* 4703 5
s 4704
= 3363 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 3361
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 89
imp 4702 4719
imp 4720 89
imp 4721 89
imp 232 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4694 4730
spec 3420 133 3421
spec 4731 882 4732
= 3807 4669
imp 4734 89
all 4735
imp 4736 89
+ 4674 3805
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 4666 4746
imp 4747 89
imp 4748 89
imp 232 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 2224 4757
spec 4758 1 1671
mp 2196 4759 1671
mp 4658 4733 4760
subst 4495 4496 4497 4621 4761
subst 4415 4416 148 4465 4762
intro 4763
mp 4262 1671 1671
intro 4765
intro 4766
mp 4264 1671 4767
intro 4768
dne 4769
mp 4262 4764 4770
intro 4771
mp 2196 1671 1671
intro 4773
intro 4774
mp 4264 1671 4775
intro 4776
dne 4777
mp 2196 4772 4778
intro 4779
mp 4265 4780 1671
mp 4379 1671 4781
intro 4782
gen 4783
mp 4267 4339 4784
intro 4785
dne 4786
intro 4787
gen 4788
intro 4789
gen 4790
mp 4115 4261 4791
intro 4792
gen 4793
gen 4794
gen 4795
mp 1441 4060 4796
intro 4797
imp 4271 416
all 4799
all 4800
= 563 4277
imp 4802 89
all 4803
imp 4804 89
+ 4282 127
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 4801 4814
imp 4815 89
imp 4816 89
imp 232 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4801 4291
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
imp 4836 104
imp 4825 4837
all 4838
all 4839
imp 1378 4840
all 4841
= 563 219
imp 4843 89
all 4844
imp 4845 89
+ 224 127
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 89
imp 328 4855
imp 4856 89
imp 4857 89
imp 232 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 354 104
imp 4866 4867
all 4868
all 4869
ind 1378
= 17 1
imp 4129 721
spec 723 17 1671
spec 4873 1 4874
mp 354 4875 1671
subst 2586 1 51 4876 2704
spec 4873 5 4874
mp 4866 4878 1671
subst 4872 51 1 4877 4879
intro 4880
intro 4881
gen 4882
gen 4883
mp 4870 4871 4884
= 17 4440
imp 4886 89
imp 2166 4887
imp 4888 89
imp 4889 89
all 4890
imp 3183 527
all 4892
all 4893
= 330 3192
imp 4895 89
all 4896
imp 4897 89
+ 3197 112
= 17 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 89
imp 4894 4907
imp 4908 89
imp 4909 89
imp 232 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 1853 4263
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4918 4923
imp 752 1525
all 4925
all 4926
imp 4927 772
imp 4928 89
imp 4929 89
imp 232 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 1797 4305
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4938 4943
all 4944
spec 808 112 1671
spec 4945 17 4946
spec 4924 5 4947
mp 4825 4948 1671
= 17 3175
imp 4950 89
imp 1853 4951
imp 4952 89
imp 4953 89
all 4954
= 563 3192
imp 4956 89
all 4957
imp 4958 89
+ 3197 127
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 4894 4968
imp 4969 89
imp 4970 89
imp 232 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 3226 1525
all 4980
all 4981
= 330 3235
imp 4983 89
all 4984
imp 4985 89
+ 3240 112
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 89
imp 4982 4995
imp 4996 89
imp 4997 89
imp 232 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 3501 2439
imp 5007 89
imp 5008 89
imp 232 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 4305
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5006 5022
spec 4335 112 4336
spec 5023 5 5024
mp 4979 5025 1671
= 112 17
= 127 1
* 17 395
= 5029 1
= 1 112
mp 4950 1671 1671
intro 5032
intro 5033
mp 4952 1671 5034
intro 5035
dne 5036
refl 17
law 5038
subst 5031 17 3175 5037 5039
= 5029 4303
imp 1825 2832
imp 5042 89
imp 5043 89
imp 232 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
= 1557 2425
imp 5053 89
all 5054
imp 5055 89
+ 2430 252
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
imp 5064 89
imp 3501 5065
imp 5066 89
imp 5067 89
imp 232 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5017 4872
imp 5076 5077
imp 3914 104
imp 3554 5079
all 5080
spec 5081 5 1671
spec 5078 1 5082
= 112 253
imp 5084 89
imp 5052 5085
mp 5052 1671 1671
intro 5087
intro 5088
mp 5086 1671 5089
intro 5090
dne 5091
mp 5052 5083 5092
mp 1853 1671 1671
intro 5094
intro 5095
mp 4952 1671 5096
intro 5097
dne 5098
mp 1853 5093 5099
refl 253
law 5101
subst 5041 5 1 5100 5102
subst 5030 3175 17 5040 5103
mp 5084 1671 1671
intro 5105
intro 5106
mp 5086 1671 5107
intro 5108
dne 5109
subst 5028 253 17 5104 5110
mp 5027 1671 5111
intro 5112
gen 5113
mp 4955 5026 5114
intro 5115
dne 5116
mp 37 1671 5117
intro 5118
gen 5119
mp 4891 4949 5120
intro 5121
dne 5122
intro 5123
intro 5124
gen 5125
gen 5126
intro 5127
gen 5128
mp 4842 4885 5129
gen 5130
mp 1380 4798 5131
intro 5132
imp 783 89
all 5134
imp 5135 89
imp 1348 5136
all 5137
imp 720 89
all 5139
imp 5140 89
ind 1348
spec 5139 51 1671
spec 287 1 1671
mp 287 5143 5144
intro 5145
mp 5141 5142 5146
imp 4836 89
all 5148
imp 5149 89
* 1 17
spec 5148 5151 1671
* 112 395
s 5153
+ 5154 1
= 5155 4277
imp 5156 89
all 5157
imp 5158 89
+ 4282 5153
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 4801 5168
imp 5169 89
imp 5170 89
imp 232 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 797 5179
* 112 309
s 5181
+ 5182 1
= 5183 758
imp 5184 89
all 5185
imp 5186 89
+ 763 5181
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5187 5193
imp 5194 89
imp 5195 89
imp 4063 5196
imp 5197 89
imp 5198 89
imp 232 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 1394 5207
all 5208
spec 1248 17 1671
spec 5209 5 5210
spec 5180 1 5211
mp 831 5212 1671
mp 1245 5152 5213
intro 5214
mp 5150 1671 5215
intro 5216
gen 5217
mp 1347 1671 5218
intro 5219
dne 5220
intro 5221
gen 5222
mp 5138 5147 5223
gen 5224
mp 1350 5133 5225
intro 5226
+ 148 1
= 5228 17
imp 5229 89
all 5230
imp 5231 89
= 113 148
imp 5233 89
all 5234
imp 5235 89
= 128 146
imp 5237 89
all 5238
imp 5239 89
= 147 5
imp 5241 89
all 5242
imp 5243 89
imp 5244 1117
imp 5240 5245
= 1501 17
imp 5247 89
all 5248
imp 5249 89
= 1501 5
imp 5251 89
all 5252
imp 5253 89
imp 108 5254
imp 5250 5255
all 5256
spec 125 17 1671
spec 5257 70 5258
spec 5246 5 5259
= 128 3706
imp 5261 89
all 5262
imp 5263 89
imp 308 5264
spec 903 17 1671
spec 5265 1 5266
spec 2310 1 2311
mp 97 5268 2740
subst 191 0 1 1671 2316
mp 191 1671 5270
intro 5271
mp 2308 5269 5272
mp 308 5267 5273
mp 5236 5260 5274
= 148 1
imp 5276 5244
spec 110 70 1671
spec 5277 5 5278
mp 1338 5279 1671
mp 5232 5275 5280
intro 5281
* 17 0
mul0 17
law 5284
= 148 882
refl 70
law 5287
subst 5286 1 0 1671 5288
subst 5276 5283 0 5285 5289
= 1 148
subst 5291 70 5 1671 5288
subst 4872 70 0 5290 5292
mp 393 1671 5293
intro 5294
mp 192 5282 5295
mp 117 1671 5296
intro 5297
gen 5298
mp 1340 1671 5299
intro 5300
dne 5301
intro 5302
intro 5303
gen 5304
gen 5305
mp 1345 5227 5306
intro 5307
imp 296 89
spec 198 1 1671
mp 192 5310 1671
imp 1394 571
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 499 5316
imp 495 5317
imp 5318 89
imp 1673 5319
imp 5320 89
imp 5321 89
imp 1645 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
= 330 691
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 451 5332
imp 5333 89
imp 5334 89
imp 1687 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 387 5340
imp 1500 5341
imp 5342 89
imp 394 5343
imp 5344 89
imp 5345 89
imp 1672 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
subst 4422 5 193 1671 4424
= 1265 691
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 1263 5357
imp 5358 89
imp 5359 89
imp 1687 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 1259 5365
imp 1500 5366
imp 5367 89
imp 1255 5368
imp 5369 89
imp 5370 89
imp 1672 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
spec 1291 17 1671
imp 391 89
imp 1117 89
imp 5379 1781
spec 486 17 1671
spec 5380 51 5381
mp 5378 5382 1671
mp 383 5377 5383
spec 5376 1 5384
subst 5351 193 5 5352 5385
mp 5327 1671 5386
intro 5387
gen 5388
mp 196 5311 5389
intro 5390
dne 5391
mp 1335 1671 5392
intro 5393
spec 1333 0 1671
imp 391 297
imp 4129 863
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 308 5401
imp 383 5402
imp 5403 89
imp 299 5404
imp 5405 89
imp 5406 89
imp 5396 5407
imp 5408 89
spec 1328 5 1671
subst 5409 0 1 3609 5410
mp 376 5395 5411
intro 5412
mp 1335 1671 5413
intro 5414
mp 192 5394 5415
intro 5416
dne 5417
mp 1335 1671 5418
intro 5419
imp 391 5409
spec 1331 5 1671
spec 5421 1 5422
mp 296 5423 1671
mp 376 5395 5424
intro 5425
mp 1335 1671 5426
intro 5427
mp 5309 5420 5428
intro 5429
dne 5430
gen 5431
gen 5432
mp 1337 5308 5433
intro 5434
intro 2316
mp 298 1671 5436
mp 299 1671 5436
= 217 51
imp 5439 89
all 5440
imp 5441 89
spec 181 51 1671
imp 121 1253
imp 383 5444
imp 108 1253
imp 303 5446
all 5447
spec 125 216 1671
spec 5448 5 5449
spec 5445 51 5450
mp 303 5451 1671
mp 296 5452 1671
mp 5442 5443 5453
intro 5454
dne 5455
intro 5456
intro 5457
mp 370 5438 5458
intro 5459
mp 373 5437 5460
intro 5461
intro 5462
gen 5463
gen 5464
mp 1332 5435 5465
intro 5466
mp 1297 1671 5436
mp 1298 1671 5436
spec 181 0 1671
= 2 0
imp 5471 89
all 5472
imp 5473 89
imp 97 308
imp 1302 5475
spec 2953 0 2954
spec 5476 0 5477
mp 1302 5478 1671
spec 92 0 1671
mp 5474 5479 5480
mp 1302 5470 5481
intro 5482
dne 5483
intro 5484
intro 5485
mp 1322 5469 5486
intro 5487
mp 1325 5468 5488
intro 5489
gen 5490
mp 1329 5467 5491
intro 5492
s 6
= 5494 0
imp 5495 191
= 304 256
imp 5497 89
all 5498
imp 5499 89
= 8 1264
imp 5501 89
all 5502
imp 5503 89
s 1264
+ 5505 1
= 5506 452
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
imp 5513 89
imp 447 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5500 5519
imp 383 5520
imp 5521 89
imp 5496 5522
imp 5523 89
imp 5524 89
imp 392 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 1289 5530
all 5531
imp 296 191
= 51 0
imp 5534 191
= 304 51
imp 5536 89
all 5537
imp 5538 89
= 217 355
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 1296 5544
imp 5545 89
imp 5546 89
imp 831 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5539 5552
imp 303 5553
imp 5554 89
imp 5535 5555
imp 5556 89
imp 5557 89
imp 5533 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
ind 1289
imp 5534 297
= 217 1307
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 1296 5570
imp 5571 89
imp 5572 89
imp 720 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5539 5578
imp 1253 5579
imp 5580 89
imp 5565 5581
imp 5582 89
imp 5583 89
imp 1297 5584
imp 5585 89
spec 5561 0 1671
spec 378 1 1671
spec 377 51 5588
mp 1253 5589 1671
mp 5586 5587 5590
intro 5591
mp 5563 5564 5592
= 256 0
imp 5594 191
= 304 1264
imp 5596 89
all 5597
imp 5598 89
= 8 756
imp 5600 89
all 5601
imp 5602 89
s 756
+ 5604 1
= 5605 253
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 89
imp 1394 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5599 5618
imp 495 5619
imp 5620 89
imp 5595 5621
imp 5622 89
imp 5623 89
imp 1645 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 304 329
imp 5630 89
all 5631
imp 5632 89
= 168 0
imp 5634 191
= 8 420
imp 5636 89
all 5637
imp 5638 89
+ 756 1
= 5640 253
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5647 89
imp 1394 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5633 5653
imp 495 5654
imp 5655 89
imp 5635 5656
imp 5657 89
imp 5658 89
imp 1645 5659
imp 5660 89
imp 5661 5653
imp 5633 5662
imp 495 5663
imp 5348 5340
imp 387 5665
imp 1500 5666
all 5667
spec 478 17 1671
spec 5668 6 5669
spec 5664 1 5670
mp 383 5671 1671
spec 483 5 1671
mp 1259 5672 5673
mp 1286 5674 1671
= 1264 0
imp 5676 191
= 304 756
imp 5678 89
all 5679
imp 5680 89
= 8 4275
imp 5682 89
all 5683
imp 5684 89
s 4275
+ 5686 1
= 5687 691
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5685 5692
imp 5693 89
imp 5694 89
imp 1687 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5681 5700
imp 1500 5701
imp 5702 89
imp 5677 5703
imp 5704 89
imp 5705 89
imp 1672 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 503 1254
imp 5594 1254
imp 4271 527
all 5714
all 5715
imp 5716 4291
imp 5717 89
imp 5718 89
imp 232 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 5613
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5599 5732
imp 495 5733
imp 5734 89
imp 5713 5735
imp 5736 89
imp 5737 89
imp 5712 5738
imp 5739 89
spec 5709 6 1671
imp 1505 5634
imp 191 5634
imp 3186 4907
imp 5744 89
imp 5745 89
imp 232 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
= 169 691
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 204 5759
imp 5760 89
imp 5761 89
imp 5754 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 308 5767
imp 1500 5768
imp 5769 89
imp 5743 5770
imp 5771 89
imp 5772 89
imp 5742 5773
imp 5774 89
+ 452 1
= 5776 1264
imp 5777 89
all 5778
imp 5779 89
* 17 252
+ 5781 1
= 5782 5
imp 5783 89
all 5784
imp 5785 89
= 8 5781
imp 5787 89
all 5788
imp 5789 89
= 452 1
imp 5790 5791
imp 5786 5792
spec 214 798 1671
spec 5793 256 5794
= 5605 5
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5800 5603
spec 490 256 1671
spec 5801 798 5802
mp 5511 5803 1671
mp 5780 5795 5804
mp 1269 5805 1671
imp 752 416
all 5807
all 5808
= 5155 758
imp 5810 89
all 5811
imp 5812 89
+ 763 5153
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5821 89
imp 5809 5822
imp 5823 89
imp 5824 89
imp 232 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5727 5775
imp 1500 5834
= 169 310
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 204 5840
imp 5841 89
imp 5842 89
imp 1797 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 308 5848
imp 1720 5849
imp 5850 89
imp 855 5851
imp 5852 89
imp 5853 89
imp 1782 5854
imp 5855 89
imp 1687 5856
imp 1720 5857
all 5858
spec 880 112 1671
spec 5859 6 5860
spec 5835 798 5861
mp 495 5862 1671
= 5183 4277
imp 5864 89
all 5865
imp 5866 89
+ 4282 5181
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 5716 5876
imp 5877 89
imp 5878 89
imp 232 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 558 5887
= 3189 758
imp 5889 89
all 5890
imp 5891 89
+ 763 3187
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
imp 5900 89
imp 4927 5901
imp 5902 89
imp 5903 89
imp 232 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 1687 5912
all 5913
spec 1248 112 1671
spec 5914 5 5915
spec 5888 1 5916
mp 447 5917 1671
mp 5833 5863 5918
subst 5775 798 256 5806 5919
mp 5740 5741 5920
intro 5921
mp 5711 1671 5922
intro 5923
imp 5594 393
imp 558 5613
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5599 5930
imp 495 5931
imp 5932 89
imp 5925 5933
imp 5934 89
imp 5935 89
imp 504 5936
imp 5937 89
spec 5709 5 1671
imp 5676 505
imp 1552 5695
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5681 5945
imp 1500 5946
imp 5947 89
imp 5940 5948
imp 5949 89
imp 5950 89
imp 1506 5951
imp 5952 89
imp 5609 5953
imp 5603 5954
imp 558 5955
imp 5681 5956
imp 1500 5957
= 304 4275
imp 5959 89
all 5960
imp 5961 89
= 756 0
imp 5963 393
= 8 3190
imp 5965 89
all 5966
imp 5967 89
s 3190
+ 5969 1
= 5970 310
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 1797 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5962 5983
imp 1720 5984
imp 5985 89
imp 5964 5986
imp 5987 89
imp 5988 89
imp 1782 5989
imp 5990 89
imp 5691 5991
imp 5685 5992
imp 1687 5993
imp 5962 5994
imp 1720 5995
all 5996
imp 1866 393
= 563 401
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 562 6003
imp 6004 89
imp 6005 89
imp 3568 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 499 6011
imp 1861 6012
imp 6013 89
imp 506 6014
imp 6015 89
imp 6016 89
imp 5998 6017
imp 6018 89
imp 1755 6019
imp 451 6020
imp 1751 6021
imp 499 6022
imp 1861 6023
all 6024
all 6025
spec 592 112 1671
spec 6026 256 6027
spec 5997 5 6028
spec 5958 1 6029
mp 495 6030 1671
spec 483 168 1671
mp 5599 6031 6032
mp 447 6033 1671
= 330 1264
imp 6035 89
all 6036
imp 6037 89
= 25 420
imp 6039 89
all 6040
imp 6041 89
imp 1586 108
imp 6042 6043
spec 125 1 1671
spec 124 168 6045
spec 6044 256 6046
mp 1263 6047 1671
spec 102 168 1671
mp 6038 6048 6049
mp 5504 6034 6050
mp 5510 6051 1671
mp 5938 5939 6052
intro 6053
mp 5711 1671 6054
intro 6055
mp 5511 5924 6056
intro 6057
dne 6058
intro 6059
mp 1269 1671 1671
intro 6061
intro 6062
mp 1271 1671 6063
intro 6064
dne 6065
mp 1269 6060 6066
intro 6067
mp 1263 1671 1671
intro 6069
intro 6070
mp 1271 1671 6071
intro 6072
dne 6073
mp 1263 6068 6074
intro 6075
mp 1272 1671 1671
intro 6077
intro 6078
mp 1274 1671 6079
intro 6080
dne 6081
mp 1272 6076 6082
intro 6083
mp 447 1671 1671
intro 6085
intro 6086
mp 1274 1671 6087
intro 6088
dne 6089
mp 447 6084 6090
intro 6091
mp 1275 6092 1671
mp 5711 1671 6093
intro 6094
gen 6095
mp 1277 5675 6096
intro 6097
dne 6098
mp 5629 1671 6099
intro 6100
gen 6101
mp 1288 1671 6102
intro 6103
dne 6104
intro 6105
gen 6106
mp 5532 5593 6107
intro 6108
gen 6109
mp 1292 5493 6110
intro 6111
* 127 395
s 6113
+ 6114 1
= 6115 4277
imp 6116 89
all 6117
imp 6118 89
+ 4282 6113
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 4801 6128
imp 6129 89
imp 6130 89
imp 232 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
* 252 309
s 6140
+ 6141 1
= 6142 3192
imp 6143 89
all 6144
imp 6145 89
+ 3197 6140
= 17 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
imp 6154 89
imp 4894 6155
imp 6156 89
imp 6157 89
imp 232 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
= 7 958
imp 6167 89
all 6168
imp 6169 89
* 1 958
+ 6171 5
= 395 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
imp 6179 251
imp 3183 6180
all 6181
all 6182
imp 6183 89
imp 6154 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 1084 251
imp 3226 6192
all 6193
all 6194
imp 6195 89
imp 4994 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
* 17 127
= 511 1154
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 1152 6210
imp 6211 89
imp 6212 251
imp 399 6213
all 6214
all 6215
imp 6216 89
imp 435 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
all 6225
all 6226
spec 1177 5 1671
spec 6227 1 6228
spec 1175 329 6229
spec 6204 6205 6230
* 395 400
s 6232
+ 6233 1
= 6234 3235
imp 6235 89
all 6236
imp 6237 89
+ 3240 6232
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 89
imp 4982 6247
imp 6248 89
imp 6249 89
imp 232 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 3273 1737
all 6259
all 6260
* 309 511
s 6262
+ 6263 1
= 6264 3279
imp 6265 89
all 6266
imp 6267 89
+ 3284 6262
= 17 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
imp 6276 89
imp 6261 6277
imp 6278 89
imp 6279 89
imp 232 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
= 112 225
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 223 6293
imp 6294 89
= 252 244
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 242 6300
imp 6301 89
= 252 1517
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 1516 6307
imp 6308 89
imp 6302 6309
imp 3226 6310
all 6311
all 6312
= 112 6239
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6238 6318
imp 6319 89
imp 6320 89
imp 6313 6321
imp 6322 89
imp 6323 89
imp 6295 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
spec 6286 5 1671
spec 6327 1 1671
* 51 112
s 6332
= 217 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 51
= 127 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
= 304 748
imp 6347 89
all 6348
imp 6349 89
= 304 1826
imp 6351 89
all 6352
imp 6353 89
* 51 127
s 6355
= 7 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 5
= 252 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
* 51 17
s 6370
= 7 6371
imp 6372 89
all 6373
imp 6374 89
* 1 6371
+ 6376 5
= 112 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6375 6382
imp 6383 89
imp 6369 6384
imp 6354 6385
spec 6182 0 1671
spec 6386 51 6387
spec 483 252 1671
mp 6350 6388 6389
mp 6346 6390 1671
mp 232 1671 6391
= 5 309
imp 6393 89
* 256 252
s 6395
= 514 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 512
= 395 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
+ 256 1
= 6410 2423
imp 6411 89
all 6412
imp 6413 89
= 1265 3222
imp 6415 89
all 6416
imp 6417 89
* 1264 395
s 6419
= 7 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 5
= 309 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
* 1264 127
s 6434
= 7 6435
imp 6436 89
all 6437
imp 6438 89
* 1 6435
+ 6440 5
= 252 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6439 6446
imp 6447 89
imp 6433 6448
imp 6418 6449
* 1 400
imp 1161 6179
imp 3273 6452
all 6453
spec 6454 6 1671
spec 6450 6451 6455
= 1265 6
imp 6457 89
all 6458
imp 6459 89
imp 2181 6460
spec 175 6 1671
spec 6461 309 6462
mp 1445 6463 1671
mp 6414 6456 6464
= 330 511
imp 6466 89
all 6467
imp 6468 89
* 329 395
s 6470
= 7 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 5
= 309 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
= 1512 6420
imp 6485 89
all 6486
imp 6487 89
+ 6425 1510
= 309 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
imp 6484 6496
imp 6469 6497
* 256 309
s 6499
= 1724 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 1722
= 400 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 1161 6513
imp 2419 6514
all 6515
spec 6516 5 1671
spec 6498 1 6517
mp 1445 6518 1671
all 6454
imp 3318 1194
all 6521
all 6522
= 330 3222
imp 6524 89
all 6525
imp 6526 89
imp 683 6484
imp 6527 6528
imp 6523 6529
s 1870
= 169 6531
imp 6532 89
all 6533
imp 6534 89
* 168 511
s 6536
= 7 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 5
= 1509 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
imp 6550 1161
imp 6535 6551
all 6552
all 6553
imp 6179 1161
imp 3273 6555
imp 6554 6556
all 6557
* 168 1509
s 6559
= 7 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 5
= 1721 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
imp 6573 1193
imp 1069 6574
all 6575
all 6576
imp 1084 1193
imp 1201 6578
imp 6577 6579
all 6580
all 6581
* 168 1721
s 6583
= 7 6584
imp 6585 89
all 6586
imp 6587 89
* 1 6584
+ 6589 5
= 1870 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
= 1509 1077
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 1075 6602
imp 6603 89
imp 6597 6604
imp 1069 6605
all 6606
all 6607
= 400 1125
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 1123 6613
imp 6614 89
imp 6615 6550
imp 1201 6616
imp 6608 6617
all 6618
all 6619
all 6620
* 168 1870
s 6622
= 7 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 5
= 1952 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
imp 6636 1084
imp 1069 6637
all 6638
all 6639
imp 1208 6573
imp 1201 6641
imp 6640 6642
all 6643
all 6644
all 6645
all 6646
= 2043 1186
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 1184 6652
imp 6653 89
imp 6654 1084
imp 1069 6655
all 6656
all 6657
= 1870 1077
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 1075 6663
imp 6664 89
imp 1208 6665
imp 1201 6666
imp 6658 6667
all 6668
all 6669
all 6670
all 6671
all 6672
spec 1217 252 1671
spec 6673 127 6674
spec 6647 112 6675
spec 6621 17 6676
spec 6582 1826 6677
spec 6558 5 6678
spec 6530 1 6679
mp 6520 6680 1671
mp 3183 6681 1671
mp 251 6682 1671
mp 6179 6519 6683
mp 6409 6465 6684
intro 6685
= 25 400
imp 6687 89
all 6688
imp 6689 89
imp 4872 89
imp 6691 2181
imp 121 6692
spec 210 5 1671
spec 6693 309 6694
= 330 6
imp 6696 89
all 6697
imp 6698 89
imp 6699 121
spec 896 5 1671
spec 6700 309 6701
mp 3183 6702 1671
mp 6690 6695 6703
mp 6394 6704 1671
mp 1445 6686 6705
mp 526 1671 6706
intro 6707
* 17 1509
s 6709
+ 6710 1
* 5494 127
s 6712
= 6711 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 6709
= 252 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
subst 4422 5 309 1671 4424
* 3322 127
s 6728
= 1512 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 1510
= 252 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
* 2423 112
s 6743
= 7 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 5
= 127 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
= 1987 6744
imp 6758 89
all 6759
imp 6760 89
+ 6749 309
= 127 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
* 3222 127
s 6770
= 2491 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 400
= 252 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
= 7 6771
imp 6785 89
all 6786
imp 6787 89
+ 6776 5
= 252 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6788 6794
imp 6795 89
= 309 1
imp 6796 6797
imp 6784 6798
* 3269 252
s 6800
= 169 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 17
= 395 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
= 7 6801
imp 6815 89
all 6816
imp 6817 89
+ 6806 5
= 395 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6818 6824
imp 6825 89
imp 6826 104
imp 6814 6827
all 6828
= 169 6471
imp 6830 89
all 6831
imp 6832 89
+ 6476 17
= 309 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6833 6839
imp 6840 89
imp 6484 104
imp 6841 6842
all 6843
all 6844
= 400 664
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 662 6850
imp 6851 89
= 400 676
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 675 6857
imp 6858 89
imp 6859 104
imp 6852 6860
all 6861
all 6862
all 6863
spec 689 112 1671
spec 6864 17 6865
spec 6845 309 6866
spec 6829 395 6867
spec 6799 1 6868
* 2423 252
s 6870
= 1987 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 309
= 395 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 2491 2423
imp 6885 89
all 6886
imp 6887 89
+ 3222 1
= 6889 3222
imp 6890 89
all 6891
imp 6892 89
* 3222 395
s 6894
= 7 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 5
= 309 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
imp 6908 6796
imp 6893 6909
spec 6454 309 1671
spec 6910 395 6911
spec 92 1826 1671
mp 6888 6912 6913
mp 6884 6914 1671
mp 6769 6869 6915
= 169 1002
imp 6917 89
all 6918
imp 6919 89
* 1 1002
+ 6921 17
= 252 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
subst 6929 5 309 1671 1671
mp 6757 6916 6930
subst 6742 395 1 6931 1671
subst 6726 309 5 6727 6932
mp 526 1671 6933
intro 6934
mp 6394 6708 6935
intro 6936
dne 6937
intro 6938
intro 6939
gen 6940
gen 6941
mp 4894 1671 6942
mp 6154 6943 1671
intro 6944
mp 6157 6392 6945
intro 6946
mp 6160 6331 6947
intro 6948
mp 6329 6330 6949
intro 6950
intro 6951
mp 6183 1671 1671
intro 6953
intro 6954
mp 6185 1671 6955
intro 6956
dne 6957
mp 6183 6952 6958
intro 6959
mp 6154 1671 1671
intro 6961
intro 6962
mp 6185 1671 6963
intro 6964
dne 6965
mp 6154 6960 6966
intro 6967
mp 6186 6968 1671
mp 6288 1671 6969
intro 6970
gen 6971
mp 6188 1671 6972
intro 6973
dne 6974
mp 6258 1671 6975
intro 6976
gen 6977
mp 6191 6231 6978
intro 6979
dne 6980
intro 6981
mp 435 1671 1671
intro 6983
intro 6984
mp 821 1671 6985
intro 6986
dne 6987
mp 435 6982 6988
intro 6989
mp 820 1671 1671
intro 6991
intro 6992
mp 821 1671 6993
intro 6994
dne 6995
mp 820 6990 6996
intro 6997
mp 822 1671 1671
intro 6999
intro 7000
mp 824 1671 7001
intro 7002
dne 7003
mp 822 6998 7004
intro 7005
mp 232 1671 1671
intro 7007
intro 7008
mp 824 1671 7009
intro 7010
dne 7011
mp 232 7006 7012
intro 7013
mp 825 7014 1671
mp 6166 1671 7015
intro 7016
gen 7017
mp 827 1671 7018
intro 7019
dne 7020
mp 6139 1671 7021
intro 7022
gen 7023
mp 830 1671 7024
intro 7025
dne 7026
intro 7027
gen 7028
gen 7029
gen 7030
mp 1249 6112 7031
intro 7032
* 329 309
s 7034
= 7 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 5
= 400 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
imp 7048 89
all 7049
imp 1193 89
all 7051
imp 7052 89
= 1509 244
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 242 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
all 7063
spec 746 395 1671
spec 7064 252 7065
spec 7053 5 7066
= 169 7035
imp 7068 89
all 7069
imp 7070 89
+ 7040 17
= 400 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7071 7077
imp 7078 89
* 420 400
s 7080
= 7 7081
imp 7082 89
all 7083
imp 7084 89
* 1 7081
+ 7086 5
= 511 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7085 7092
imp 7093 89
= 169 961
imp 7095 89
all 7096
imp 7097 89
* 1 961
+ 7099 17
= 395 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
= 7 961
imp 7108 89
all 7109
imp 7110 89
+ 7099 5
= 395 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
* 420 395
s 7120
= 169 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 17
= 309 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
= 7 7121
imp 7135 89
all 7136
imp 7137 89
+ 7126 5
= 309 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 104
imp 7134 7147
* 531 309
s 7149
= 169 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 17
= 400 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
= 7 7150
imp 7164 89
all 7165
imp 7166 89
+ 7155 5
= 400 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 7175 104
imp 7163 7176
all 7177
* 329 400
s 7179
= 169 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 17
= 511 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
= 7 7180
imp 7194 89
all 7195
imp 7196 89
+ 7185 5
= 511 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7197 7203
imp 7204 89
imp 7205 104
imp 7193 7206
all 7207
all 7208
= 1509 664
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 662 7214
imp 7215 89
= 1509 676
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 675 7221
imp 7222 89
imp 7223 104
imp 7216 7224
all 7225
all 7226
all 7227
spec 689 252 1671
spec 7228 127 7229
spec 7209 17 7230
spec 7178 1 7231
spec 7148 5 7232
= 330 127
imp 7234 89
all 7235
imp 7236 89
= 563 252
imp 7238 89
all 7239
imp 7240 89
imp 7094 7146
imp 7241 7242
imp 399 6551
all 7244
spec 7245 17 1671
spec 7243 1 7246
mp 7237 7247 1671
mp 7048 7248 1671
mp 7119 7233 7249
mp 7107 7250 1671
subst 7094 1 5 7251 1671
mp 7079 1671 7252
intro 7253
gen 7254
mp 7050 7067 7255
intro 7256
dne 7257
intro 7258
intro 7259
intro 7260
gen 7261
gen 7262
gen 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 1218 7033 7268
intro 7269
imp 562 908
imp 308 7271
all 7272
+ 252 17
+ 7274 1
= 7275 5
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 89
imp 308 7283
imp 7284 89
imp 7285 89
all 7286
+ 395 112
+ 7288 1
= 7289 5
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 911 7294
imp 7295 89
imp 7296 89
imp 308 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
spec 921 113 1671
spec 7302 5 7303
imp 1193 251
imp 510 7305
all 7306
all 7307
imp 7308 89
imp 1362 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 1161 1132
imp 399 7318
all 7319
all 7320
imp 7321 89
all 7322
imp 1556 908
imp 308 7324
all 7325
imp 1193 1132
imp 510 7327
all 7328
all 7329
imp 7330 89
all 7331
imp 7332 89
imp 2569 7333
imp 7326 7334
imp 308 7335
= 1862 5
imp 7337 89
all 7338
imp 7339 89
imp 6550 1132
imp 1069 7341
all 7342
all 7343
imp 7344 89
all 7345
imp 7346 89
imp 7340 7347
imp 911 7348
imp 308 7349
all 7350
= 1940 5
imp 7352 89
all 7353
imp 7354 89
= 1721 1077
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 1075 7360
imp 7361 89
imp 7362 1132
imp 1069 7363
all 7364
all 7365
imp 7366 89
all 7367
imp 7368 89
imp 7355 7369
imp 911 7370
imp 308 7371
all 7372
all 7373
spec 1145 127 1671
spec 7374 112 7375
spec 7351 17 7376
spec 7336 1 7377
mp 308 7378 1671
mp 7273 7379 1671
= 1501 7274
imp 7381 89
all 7382
imp 7383 89
= 1711 7288
imp 7385 89
all 7386
imp 7387 89
imp 7293 2569
imp 7388 7389
= 1862 17
imp 7391 89
all 7392
imp 7393 89
imp 108 7340
imp 7394 7395
all 7396
spec 125 127 1671
spec 7397 4588 7398
spec 7390 1 7399
= 4588 4588
spec 7382 5 1671
refl 4588
law 7403
mp 7401 7402 7404
intro 7405
mp 7384 7400 7406
mp 7279 7407 1671
mp 5254 7380 7408
imp 6550 251
imp 1445 7410
all 7411
all 7412
imp 7413 89
imp 2795 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
* 531 112
s 7423
= 563 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 127
= 5 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
= 127 6172
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 6170 7442
imp 7443 89
= 112 6172
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 6170 7449
imp 7450 89
imp 7444 7451
imp 510 7452
all 7453
all 7454
imp 7455 89
imp 7437 7456
imp 7457 89
imp 7458 89
all 7459
imp 1556 993
imp 308 7461
all 7462
imp 1904 1055
imp 308 7464
all 7465
* 748 127
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 5 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
= 252 1077
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 1075 7486
imp 7487 89
imp 7488 1091
imp 1445 7489
all 7490
all 7491
imp 7492 89
imp 7481 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 451 7498
imp 7466 7499
imp 499 7500
imp 451 949
imp 308 7502
all 7503
= 5 7100
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7098 7509
imp 7510 89
= 395 1154
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 1152 7516
imp 7517 89
= 112 1154
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 1152 7523
imp 7524 89
imp 7518 7525
imp 1069 7526
all 7527
all 7528
imp 7529 89
imp 7511 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 562 7535
imp 7504 7536
imp 945 7537
all 7538
spec 1107 1 1671
spec 1106 5 7540
spec 7539 112 7541
spec 7501 17 7542
mp 387 7543 1671
mp 7463 7544 1671
= 7289 17
imp 7546 89
all 7547
imp 7548 89
= 113 7288
imp 7550 89
all 7551
imp 7552 89
+ 309 127
= 128 7554
imp 7555 89
all 7556
imp 7557 89
+ 7554 1
= 7559 5
imp 7560 89
all 7561
imp 7562 89
imp 7563 1117
imp 7558 7564
spec 5257 7274 5258
spec 7565 5 7566
+ 17 252
= 7568 7274
spec 7551 252 1671
spec 4536 252 4537
mp 7569 7570 7571
intro 7572
mp 7553 7567 7573
mp 7549 7574 1671
mp 117 7545 7575
= 1905 1828
imp 7577 89
all 7578
imp 7579 89
+ 1833 395
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 6573 251
imp 1822 7589
all 7590
all 7591
imp 7592 89
imp 7588 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
spec 7599 1 1671
imp 1193 7451
imp 510 7603
all 7604
all 7605
imp 7606 89
imp 7437 7607
imp 7608 89
spec 7417 17 1671
mp 7437 1671 1671
= 330 400
imp 7612 89
all 7613
imp 7614 89
= 252 6477
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 6475 7620
imp 7621 89
= 127 6477
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 6475 7627
imp 7628 89
imp 7622 7629
imp 7615 7630
= 252 1154
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 1152 7636
imp 7637 89
imp 7518 7638
imp 1822 7639
all 7640
spec 7641 5 1671
spec 7631 1 7642
mp 510 7643 1671
* 329 511
s 7645
= 7 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 5
= 1509 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
imp 7659 7622
imp 7615 7660
imp 6573 7518
imp 1822 7662
all 7663
spec 7664 5 1671
spec 7661 1 7665
mp 510 7666 1671
mp 1193 7667 1671
mp 7444 7644 7668
intro 7669
intro 7670
gen 7671
gen 7672
mp 7606 7611 7673
intro 7674
mp 7609 7610 7675
intro 7676
mp 7419 7602 7677
intro 7678
intro 7679
mp 7455 1671 1671
intro 7681
intro 7682
mp 7457 1671 7683
intro 7684
dne 7685
mp 7455 7680 7686
intro 7687
intro 7611
intro 7689
mp 7457 1671 7690
intro 7691
dne 7692
mp 7437 7688 7693
intro 7694
mp 7458 7695 1671
mp 7601 1671 7696
intro 7697
gen 7698
mp 7460 7576 7699
intro 7700
dne 7701
mp 7422 1671 7702
intro 7703
gen 7704
mp 7323 7409 7705
intro 7706
dne 7707
intro 7708
mp 7279 1671 1671
intro 7710
intro 7711
mp 7281 1671 7712
intro 7713
dne 7714
mp 7279 7709 7715
intro 7716
mp 7273 1671 1671
intro 7718
intro 7719
mp 7281 1671 7720
intro 7721
dne 7722
mp 7273 7717 7723
intro 7724
mp 7282 1671 1671
intro 7726
intro 7727
mp 7284 1671 7728
intro 7729
dne 7730
mp 7282 7725 7731
intro 7732
mp 308 1671 1671
intro 7734
intro 7735
mp 7284 1671 7736
intro 7737
dne 7738
mp 308 7733 7739
intro 7740
mp 7285 7741 1671
mp 7317 1671 7742
intro 7743
gen 7744
mp 7287 7304 7745
intro 7746
dne 7747
gen 7748
gen 7749
gen 7750
gen 7751
mp 1178 7270 7752
intro 7753
imp 1161 7451
imp 2177 7755
all 7756
all 7757
imp 7758 89
all 7759
imp 7760 89
imp 451 7761
all 7762
= 25 17
imp 7764 89
all 7765
imp 7766 89
spec 7762 5 1671
spec 92 5 1671
mp 7767 7768 7769
intro 7770
= 169 420
imp 7772 89
all 7773
imp 7774 89
imp 7775 7755
all 7776
all 7777
imp 7778 89
all 7779
imp 7780 89
imp 1000 7781
imp 7762 7782
all 7783
= 2 17
imp 7785 89
all 7786
imp 7787 89
imp 236 1133
all 7789
all 7790
imp 7791 89
all 7792
imp 7793 89
imp 7788 7794
ind 7762
= 0 244
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 242 7801
imp 7802 89
imp 6179 7803
imp 236 7804
all 7805
all 7806
spec 7792 0 1671
= 169 17
imp 7809 89
all 7810
imp 7811 89
spec 181 5 1671
= 330 0
imp 7814 89
all 7815
imp 7816 89
imp 97 2181
imp 7817 7818
imp 108 1586
imp 2278 7820
all 7821
spec 125 6 1671
spec 7822 0 7823
spec 7819 5 7824
mp 236 7825 1671
spec 97 5 1671
mp 7788 7826 7827
mp 7812 7813 7828
intro 7829
dne 7830
intro 7831
intro 7832
gen 7833
gen 7834
mp 7807 7808 7835
intro 7836
intro 7837
mp 7795 7796 7838
mp 451 1671 1671
= 169 531
imp 7841 89
all 7842
imp 7843 89
imp 1193 1091
imp 7844 7845
all 7846
all 7847
imp 7848 89
all 7849
imp 7850 89
imp 6484 89
all 7852
imp 1161 89
all 7854
imp 7855 89
= 511 244
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 242 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
all 7866
spec 746 252 1671
spec 7867 127 7868
spec 7856 5 7869
imp 6550 7525
imp 752 7871
all 7872
all 7873
imp 7874 89
all 7875
imp 7876 89
* 420 252
s 7878
= 169 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 17
= 5 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7638 7525
imp 399 7893
all 7894
all 7895
imp 7896 89
imp 7892 7897
imp 7898 89
imp 7899 89
all 7900
= 59 395
imp 7902 89
all 7903
imp 7904 89
imp 1556 7905
imp 308 7906
all 7907
* 531 395
s 7909
= 169 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 17
= 5 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
= 395 1186
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 1184 7928
imp 7929 89
= 112 1186
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 1184 7935
imp 7936 89
imp 7930 7937
imp 510 7938
all 7939
all 7940
imp 7941 89
imp 7923 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 1556 7947
imp 7908 7948
imp 1487 7949
= 59 309
imp 7951 89
all 7952
imp 7953 89
imp 451 7954
imp 308 7955
all 7956
= 5 7072
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7071 7962
imp 7963 89
= 309 6543
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 6541 7969
imp 7970 89
= 112 6543
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 6541 7976
imp 7977 89
imp 7971 7978
imp 1069 7979
all 7980
all 7981
imp 7982 89
imp 7964 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 1904 7988
imp 7957 7989
imp 1951 7990
all 7991
= 400 1077
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 1075 7997
imp 7998 89
imp 7999 1091
imp 1069 8000
all 8001
all 8002
imp 8003 89
imp 1065 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 451 8009
imp 1058 8010
imp 499 8011
all 8012
all 8013
spec 1107 5 1671
spec 8014 112 8015
spec 7992 17 8016
spec 7950 1 8017
mp 945 8018 1671
imp 1986 7905
imp 308 8020
spec 8021 1 1671
mp 308 8022 1671
= 128 395
imp 8024 89
all 8025
imp 8026 89
imp 5254 108
imp 2475 8028
spec 124 112 6045
spec 8029 252 8030
mp 562 8031 1671
mp 8027 8032 1671
mp 1904 8023 8033
intro 8034
intro 8035
gen 8036
mp 952 8019 8037
= 1862 127
imp 8039 89
all 8040
imp 8041 89
imp 7355 108
imp 6690 8043
spec 124 395 6045
spec 8044 112 8045
* 420 309
s 8047
= 7 8048
imp 8049 89
all 8050
imp 8051 89
* 1 8048
+ 8053 5
= 400 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
imp 8061 2490
= 8 511
imp 8063 89
all 8064
imp 8065 89
imp 1193 8066
all 8067
= 8 1509
imp 8069 89
all 8070
imp 8071 89
imp 7060 8072
all 8073
all 8074
spec 1112 395 1671
spec 8075 252 8076
spec 8068 17 8077
spec 8062 1 8078
mp 6484 8079 1671
mp 1986 8046 8080
mp 8042 8081 1671
mp 562 8038 8082
imp 6573 7937
imp 4271 8084
all 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
spec 8088 1 1671
= 5 252
imp 8092 89
= 330 309
imp 8094 89
all 8095
imp 8096 89
= 395 7198
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 7197 8102
imp 8103 89
= 127 7198
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 7197 8109
imp 8110 89
imp 8104 8111
imp 8097 8112
= 252 6543
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 6541 8118
imp 8119 89
imp 7971 8120
imp 1445 8121
all 8122
spec 8123 5 1671
spec 8113 1 8124
mp 399 8125 1671
* 329 1509
s 8127
= 7 8128
imp 8129 89
all 8130
imp 8131 89
* 1 8128
+ 8133 5
= 1721 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8132 8139
imp 8140 89
imp 8141 8104
imp 8097 8142
imp 6597 7971
imp 1445 8144
all 8145
spec 8146 5 1671
spec 8143 1 8147
mp 399 8148 1671
mp 6550 8149 1671
mp 7638 8126 8150
intro 8151
= 25 395
imp 8153 89
all 8154
imp 8155 89
spec 6693 252 6694
spec 6700 252 6701
mp 752 8158 1671
mp 8156 8157 8159
mp 8093 8160 1671
mp 399 8152 8161
mp 7525 1671 8162
intro 8163
* 6 400
s 8165
= 169 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 17
= 127 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
subst 4422 5 252 1671 4424
* 748 511
s 8181
= 7 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 5
= 1509 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
* 1826 400
s 8196
= 7 8197
imp 8198 89
all 8199
imp 8200 89
* 1 8197
+ 8202 5
= 127 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8201 8208
imp 8209 89
= 563 8182
imp 8211 89
all 8212
imp 8213 89
+ 8187 127
= 1509 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
* 1826 1509
s 8223
= 1557 8224
imp 8225 89
all 8226
imp 8227 89
* 1 8224
+ 8229 252
= 1721 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8228 8235
imp 8236 89
= 7 8224
imp 8238 89
all 8239
imp 8240 89
+ 8229 5
= 1721 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 5028
imp 8237 8250
* 2423 1721
s 8252
= 169 8253
imp 8254 89
all 8255
imp 8256 89
* 1 8253
+ 8258 17
= 1870 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8257 8264
imp 8265 89
= 7 8253
imp 8267 89
all 8268
imp 8269 89
+ 8258 5
= 1870 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8270 8276
imp 8277 89
imp 8278 104
imp 8266 8279
all 8280
* 329 1870
s 8282
= 169 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 17
= 1952 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 7 8283
imp 8297 89
all 8298
imp 8299 89
+ 8288 5
= 1952 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 104
imp 8296 8309
all 8310
all 8311
= 2043 664
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 662 8317
imp 8318 89
= 2043 676
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 675 8324
imp 8325 89
imp 8326 104
imp 8319 8327
all 8328
all 8329
all 8330
spec 689 511 1671
spec 8331 400 8332
spec 8312 252 8333
spec 8281 112 8334
spec 8251 1 8335
mp 8222 8336 1671
mp 8195 8337 1671
subst 8210 112 1 8338 1671
intro 8339
* 6 1509
s 8341
= 169 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 17
= 1721 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
= 1 395
refl 252
law 8357
subst 8356 252 5 8180 8358
subst 8355 5 252 8359 1671
mp 8195 8340 8360
subst 8179 252 5 8180 8361
mp 7525 1671 8362
intro 8363
mp 8093 8164 8364
intro 8365
dne 8366
intro 8367
intro 8368
gen 8369
gen 8370
mp 7874 8091 8371
intro 8372
intro 8373
mp 7896 1671 1671
intro 8375
intro 8376
mp 7898 1671 8377
intro 8378
dne 8379
mp 7896 8374 8380
intro 8381
mp 7892 1671 1671
intro 8383
intro 8384
mp 7898 1671 8385
intro 8386
dne 8387
mp 7892 8382 8388
intro 8389
mp 7899 8390 1671
mp 8090 1671 8391
intro 8392
gen 8393
mp 7901 8083 8394
intro 8395
dne 8396
mp 7877 1671 8397
intro 8398
gen 8399
mp 7853 7870 8400
intro 8401
dne 8402
mp 7851 1671 8403
intro 8404
gen 8405
mp 7760 7840 8406
intro 8407
dne 8408
intro 8409
= 25 168
imp 8411 89
all 8412
imp 8413 89
imp 186 108
imp 8414 8415
spec 124 193 6045
spec 8416 17 8417
spec 102 1 1671
mp 102 8418 8419
mp 1000 8420 1671
mp 451 8410 8421
intro 8422
intro 8423
gen 8424
mp 7784 7839 8425
mp 7763 7771 8426
intro 8427
intro 8428
intro 8429
gen 8430
gen 8431
gen 8432
gen 8433
mp 1146 7754 8434
intro 8435
mp 248 1671 1671
intro 8437
intro 8438
mp 250 1671 8439
intro 8440
dne 8441
+ 5 243
= 8443 127
spec 2473 243 1671
* 5 658
+ 17 8446
= 8447 1
= 1 252
refl 127
law 8450
subst 8449 127 244 1671 8451
= 25 42
spec 15 5 1671
spec 8453 243 8454
subst 8448 244 127 8452 8455
mp 8444 8445 8456
intro 8457
mp 2475 1671 8458
intro 8459
gen 8460
mp 247 8442 8461
intro 8462
dne 8463
intro 8464
gen 8465
gen 8466
gen 8467
gen 8468
mp 1113 8436 8469
intro 8470
* 6 252
s 8472
* 8473 1
* 7879 17
s 8475
= 8474 8476
imp 8477 89
all 8478
imp 8479 89
imp 1781 8480
all 8481
imp 8482 89
all 8483
imp 204 949
imp 308 8485
all 8486
* 6 395
s 8488
* 8489 1
* 6471 17
s 8491
= 8490 8492
imp 8493 89
all 8494
imp 8495 89
imp 1000 8496
all 8497
imp 8498 89
all 8499
imp 8500 89
imp 8487 8501
imp 945 8502
spec 1017 17 1671
spec 8503 5 8504
mp 499 8505 1671
mp 1058 8506 1671
= 330 7879
imp 8508 89
all 8509
imp 8510 89
+ 7884 112
= 5 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8511 8517
imp 8518 89
imp 1161 7525
imp 399 8520
all 8521
all 8522
imp 8523 89
imp 8519 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
* 658 5
s 8530
* 657 252
+ 8532 17
* 8531 8533
+ 252 8534
= 8535 664
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 662 8540
imp 8541 89
* 7910 112
s 8543
* 7909 309
+ 8545 127
* 8544 8546
+ 309 8547
= 8548 1077
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 1075 8553
imp 8554 89
imp 1084 8555
imp 1069 8556
all 8557
all 8558
imp 8559 89
imp 8542 8560
imp 8561 89
s 643
* 237 127
+ 8564 5
* 8563 8565
+ 127 8566
spec 8527 8567 1671
= 25 657
imp 8569 89
all 8570
imp 8571 89
imp 121 6699
spec 175 5 1671
spec 8573 237 8574
= 128 657
imp 8576 89
all 8577
imp 8578 89
= 25 127
imp 8580 89
all 8581
imp 8582 89
= 113 252
imp 8584 89
all 8585
imp 8586 89
imp 5254 121
imp 8587 8588
spec 2765 112 2766
spec 8589 237 8590
mp 8583 8591 1671
+ 6355 1
= 8593 657
imp 8594 89
all 8595
imp 8596 89
= 128 6355
imp 8598 89
all 8599
imp 8600 89
* 51 252
= 1501 8602
imp 8603 89
all 8604
imp 8605 89
+ 8602 1
= 8607 5
imp 8608 89
all 8609
imp 8610 89
imp 8611 5254
imp 8606 8612
= 1711 17
imp 8614 89
all 8615
imp 8616 89
imp 108 2569
imp 8617 8618
all 8619
spec 125 112 1671
spec 8620 6332 8621
spec 8613 237 8622
= 112 6332
imp 5028 5254
spec 110 112 1671
spec 8625 6332 8626
= 1 6355
spec 56 112 1671
refl 6332
law 8630
subst 8628 6332 112 8629 8631
mp 8624 8627 8632
mp 8601 8623 8633
= 128 127
imp 8635 89
all 8636
imp 8637 89
= 304 420
imp 8639 89
all 8640
imp 8641 89
= 8607 421
imp 8643 89
all 8644
imp 8645 89
imp 5254 8646
imp 8642 8647
= 304 531
imp 8649 89
all 8650
imp 8651 89
+ 6370 1
= 8653 532
imp 8654 89
all 8655
imp 8656 89
imp 108 8657
imp 8652 8658
all 8659
= 8653 148
imp 8661 89
all 8662
imp 8663 89
imp 108 8664
imp 499 8665
all 8666
all 8667
spec 157 51 1671
spec 8668 168 8669
spec 8660 112 8670
spec 8648 112 8671
spec 483 17 1671
mp 5633 8672 8673
spec 92 112 1671
mp 8638 8674 8675
mp 8597 8634 8676
mp 8579 8592 8677
mp 8572 8575 8678
mp 662 1671 8679
* 1 8565
+ 8681 127
* 8682 238
+ 8683 5
= 8567 8684
spec 8537 8682 1671
s 1032
* 8687 8533
+ 252 8688
* 1 8533
+ 8690 252
* 8691 658
+ 8692 17
= 8689 8693
* 7879 1
s 8695
* 7878 395
+ 8697 5
* 8696 8698
+ 395 8699
* 1 8698
+ 8701 395
* 8702 7879
+ 8703 5
= 8700 8704
all 8705
* 7910 1
s 8707
* 7909 17
+ 8709 5
* 8708 8710
+ 17 8711
* 1 8710
+ 8713 17
* 8714 7910
+ 8715 5
= 8712 8716
all 8717
all 8718
spec 1030 237 1671
spec 8719 127 8720
spec 8706 5 8721
spec 8694 1 8722
mp 8685 8686 8723
intro 8724
mp 8539 8680 8725
intro 8726
mp 8542 1671 8727
* 1071 1
= 8729 8547
imp 8730 89
all 8731
imp 8732 89
* 7035 1
= 8734 5
imp 8735 89
all 8736
imp 8737 89
+ 400 5
= 8739 7072
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 7071 8744
imp 8745 89
imp 8738 8746
imp 7079 8747
+ 8697 112
* 8476 8749
= 169 7081
imp 8751 89
all 8752
imp 8753 89
+ 7086 17
= 511 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
* 7081 1
= 8763 5
imp 8764 89
all 8765
imp 8766 89
+ 511 5
= 8768 8755
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8754 8773
imp 8774 89
imp 8767 8775
imp 8762 8776
all 8777
= 169 7646
imp 8779 89
all 8780
imp 8781 89
+ 7651 17
= 1509 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
* 7646 1
= 8791 5
imp 8792 89
all 8793
imp 8794 89
+ 1509 5
= 8796 8783
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8782 8801
imp 8802 89
imp 8795 8803
imp 8790 8804
all 8805
all 8806
= 1721 664
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 662 8812
imp 8813 89
+ 1721 5
= 8815 664
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 662 8820
imp 8821 89
imp 1036 8822
imp 8814 8823
all 8824
all 8825
all 8826
spec 1050 395 1671
spec 8827 252 8828
spec 8807 5 8829
spec 8778 1 8830
spec 8748 8750 8831
mp 1084 8832 1671
= 8729 8544
imp 8834 89
all 8835
imp 8836 89
* 748 309
s 8838
* 8839 127
s 8840
= 8734 8841
imp 8842 89
all 8843
imp 8844 89
* 8841 5
= 8734 8846
imp 8847 89
all 8848
imp 8849 89
imp 8845 8850
= 8763 17
imp 8852 89
all 8853
imp 8854 89
= 8763 69
imp 8856 89
all 8857
imp 8858 89
imp 8855 8859
all 8860
spec 893 8473 1671
spec 8861 8476 8862
spec 8851 8749 8863
* 6 309
s 8865
* 8866 1
= 8867 8841
imp 8868 89
all 8869
imp 8870 89
imp 2574 8871
spec 8872 5 1671
mp 1069 8873 1671
mp 8837 8864 8874
mp 8733 8833 8875
intro 8876
intro 8877
gen 8878
gen 8879
mp 8559 8728 8880
intro 8881
mp 8562 8568 8882
intro 8883
mp 8529 1671 8884
intro 8885
gen 8886
mp 8484 8507 8887
intro 8888
dne 8889
intro 8890
intro 8891
intro 8892
gen 8893
gen 8894
gen 8895
gen 8896
mp 1108 8471 8897
intro 8898
mp 662 1671 1671
intro 8900
intro 8901
mp 670 1671 8902
intro 8903
dne 8904
mp 662 1671 8905
mp 668 1671 1671
intro 8907
intro 8908
mp 670 1671 8909
intro 8910
dne 8911
+ 395 17
= 8913 8512
imp 8914 89
all 8915
imp 8916 89
= 8695 17
imp 8918 89
all 8919
+ 309 112
+ 7915 127
= 8921 8922
imp 8923 89
all 8924
imp 8925 89
* 8 7879
+ 8927 112
= 8913 8928
spec 8924 8 1671
* 18 7910
+ 8931 127
= 4535 8932
* 5 7879
+ 8934 112
= 1 309
refl 395
law 8937
subst 8936 395 8935 1671 8938
* 17 7910
+ 8940 127
+ 8941 1
= 8942 8932
* 7910 5
= 1 8944
refl 8695
law 8946
subst 8945 8695 17 1671 8947
subst 5031 17 8695 8948 5039
+ 8941 8944
= 8950 1
* 127 252
* 1 8952
* 5 8952
+ 253 112
+ 8954 8955
+ 5 8956
+ 3175 8957
+ 8953 8958
+ 1 8959
= 1 8932
= 8932 1
+ 8954 253
+ 5 8963
+ 3175 8964
+ 8953 8965
+ 1 8966
+ 8967 112
* 252 395
* 5 8969
* 17 8969
+ 8971 5029
+ 17 8972
+ 691 8973
+ 8970 8974
+ 5 8975
+ 8976 127
= 8977 1
+ 8966 112
+ 1 8979
+ 8975 127
+ 5 8981
= 8982 8
= 8981 1
+ 8965 112
+ 8953 8985
+ 8974 127
+ 8970 8987
+ 8970 1
= 8988 8989
= 8987 1
+ 8964 112
+ 3175 8992
+ 8973 127
+ 691 8994
= 8995 3151
= 8994 1
+ 8963 112
+ 5 8998
+ 8972 127
+ 17 9000
= 9001 25
+ 8972 1
+ 5029 1
+ 8971 9004
= 9003 9005
* 395 309
* 112 9007
+ 9008 5
+ 9009 1
+ 9008 8
= 9010 9011
all 9012
spec 23 8954 1671
spec 9013 253 9014
spec 9006 112 9015
refl 8999
law 9017
subst 9002 8998 8956 9016 9018
+ 8973 1
+ 17 9003
= 9020 9021
+ 112 8
= 159 9023
all 9024
spec 23 5 1671
spec 9025 8963 9026
spec 9022 112 9027
subst 8997 8999 8957 9019 9028
refl 8993
law 9030
subst 8996 8992 8957 9029 9031
+ 8974 1
+ 691 9020
= 9033 9034
+ 3156 5
+ 9036 1
+ 3156 8
= 9037 9038
all 9039
spec 23 3175 1671
spec 9040 8964 9041
spec 9035 112 9042
subst 8991 8993 8958 9032 9043
refl 8986
law 9045
subst 8990 8985 8958 9044 9046
+ 8975 1
+ 8970 9033
= 9048 9049
* 17 9007
+ 9051 5
+ 9052 1
+ 9051 8
= 9053 9054
all 9055
spec 23 8953 1671
spec 9056 8965 9057
spec 9050 112 9058
subst 8984 8986 8959 9047 9059
refl 8980
law 9061
subst 8983 8979 8959 9060 9062
+ 8976 1
+ 5 9048
= 9064 9065
spec 23 1 1671
spec 22 8966 9067
spec 9066 112 9068
subst 8978 8980 8960 9063 9069
+ 1 127
= 8932 9071
= 8931 1
+ 8952 252
+ 51 9074
* 13 9075
+ 5 17
+ 8969 395
+ 51 9078
* 9077 9079
= 9080 1
+ 8953 3175
+ 1 9082
+ 9083 8964
+ 8970 691
+ 5 9085
+ 9086 8973
= 9087 1
+ 9082 8964
+ 1 9089
+ 9085 8973
+ 5 9091
= 9092 8
+ 9085 1
+ 8970 3151
= 9094 9095
spec 9056 3175 9057
spec 9096 8964 9097
refl 9090
law 9099
subst 9093 9089 8966 9098 9100
+ 9086 1
+ 5 9094
= 9102 9103
spec 22 9082 9067
spec 9104 8964 9105
subst 9088 9090 8967 9101 9106
* 1 9075
* 5 9075
+ 9108 9109
* 5 9079
* 17 9079
+ 9111 9112
= 9113 1
+ 9083 9109
+ 9086 9112
= 9116 9102
= 9112 1
* 5 51
* 5 9074
+ 9119 9120
* 17 51
* 17 9078
+ 9122 9123
= 9124 1
+ 5 9120
+ 17 9123
= 9127 25
+ 8969 1
* 17 9129
+ 8971 70
= 9130 9131
* 112 8
+ 148 882
= 9133 9134
all 9135
spec 74 5 1671
spec 9136 8952 9137
spec 9132 252 9138
refl 9126
law 9140
subst 9128 9120 8963 9139 9141
+ 1 9123
= 9124 9143
refl 9121
law 9145
subst 9144 9119 5 4217 9146
subst 9125 9126 8964 9142 9147
* 17 304
+ 9122 70
= 9149 9150
spec 9136 51 9137
spec 9151 9074 9152
subst 9118 9121 8964 9148 9153
refl 9115
law 9155
subst 9117 9109 8964 9154 9156
+ 1 9112
= 9113 9158
= 9111 1
* 1 9074
+ 52 9161
* 5 9078
+ 9119 9163
= 9164 1
+ 1 9161
+ 5 9163
= 9167 8
* 5 9129
+ 8970 59
= 9169 9170
spec 74 1 1671
spec 73 8952 9172
spec 9171 252 9173
refl 9166
law 9175
subst 9168 9161 9082 9174 9176
+ 1 9163
= 9164 9178
spec 53 1 1671
refl 9162
law 9181
subst 9179 52 1 9180 9182
subst 9165 9166 9083 9177 9183
* 5 304
+ 9119 59
= 9185 9186
spec 73 51 9172
spec 9187 9074 9188
subst 9160 9162 9083 9184 9189
refl 9110
law 9191
subst 9159 9108 9083 9190 9192
subst 9114 9115 9084 9157 9193
* 9077 1
+ 59 70
= 9195 9196
spec 80 1 1671
spec 79 5 9198
spec 9197 9075 9199
subst 9081 9110 9084 9194 9200
subst 9081 9084 8967 9107 9201
* 13 7879
* 9077 7910
= 9204 9195
= 7910 1
+ 9074 51
+ 9078 51
= 9208 1
+ 51 252
+ 8952 9210
+ 8969 304
+ 51 9129
= 9212 9213
+ 9007 8
+ 9007 1
+ 5 9216
= 9215 9217
all 9218
spec 34 8952 1671
spec 9219 51 9220
spec 9214 252 9221
+ 8952 4578
+ 395 51
+ 8969 9224
= 9225 9129
+ 1 395
= 1711 9227
spec 15 252 1671
spec 9228 51 9229
refl 9223
law 9231
subst 9226 4578 9210 9230 9232
+ 9078 1
+ 8969 1711
= 9234 9235
+ 9007 5
+ 9237 1
= 9238 9215
all 9239
spec 23 8952 1671
spec 9240 252 9241
spec 9236 51 9242
subst 9209 9223 9211 9233 9243
subst 9209 9211 9075 9222 9244
s 9074
= 1 9208
+ 9074 0
s 9248
+ 9078 0
s 9250
= 9251 193
add0 9074
law 9253
refl 9249
law 9255
subst 9252 9248 9074 9254 9256
addS 9074 0
law 9258
subst 9209 9249 9246 9257 9259
refl 9207
law 9261
subst 9247 9207 9246 9260 9262
= 7910 193
= 7909 1
* 4564 252
* 9210 395
= 9267 1
+ 252 8952
spec 9228 8952 9229
+ 8602 8952
* 51 395
+ 9272 8969
+ 1 8969
= 9273 9274
spec 56 252 1671
refl 9271
law 9277
subst 9275 8602 252 9276 9278
* 9210 1
+ 55 3636
= 9280 9281
+ 51 5
* 9283 1
+ 55 59
= 9284 9285
all 9286
spec 80 51 1671
spec 9287 127 9288
spec 9282 252 9289
subst 9268 9271 9269 9279 9290
subst 9268 9269 9074 9270 9291
= 7909 4303
= 531 1
= 1 4578
= 4578 1
+ 127 0
s 9297
= 4142 193
add0 127
law 9300
refl 9298
law 9302
subst 9299 9297 127 9301 9303
addS 127 0
law 9305
subst 9296 9298 420 9304 9306
refl 4576
law 9308
subst 9295 4576 420 9307 9309
subst 9294 4576 4564 4581 9310
refl 7878
law 9312
subst 9293 420 4564 9311 9313
subst 9265 9266 9074 9292 9314
refl 7879
law 9316
subst 9264 7878 9074 9315 9317
subst 9206 9246 9207 9263 9318
subst 9206 9207 9075 9245 9319
refl 9203
law 9321
subst 9205 7879 9075 9320 9322
= 8931 7915
spec 8453 1 8454
refl 8927
law 9326
subst 9324 8 13 9325 9327
subst 9073 9203 9076 9323 9328
subst 9073 9076 8967 9202 9329
refl 8928
law 9331
subst 9072 8927 8967 9330 9332
subst 8962 8968 8960 9070 9333
subst 8961 8928 8960 9334 9332
+ 8957 9083
+ 5029 127
+ 8971 9337
+ 17 9338
+ 9339 9086
= 9340 1
+ 3175 8956
+ 8953 9342
+ 1 9343
+ 5 9344
+ 691 9338
+ 8970 9346
+ 5 9347
+ 17 9348
= 9349 1
+ 5 9343
+ 1 9351
+ 17 9347
+ 5 9353
= 9354 8
= 9353 1
+ 5 9342
+ 8953 9357
+ 17 9346
+ 8970 9359
= 9360 8989
+ 17 3151
+ 691 25
= 9362 9363
+ 5 113
= 9023 9365
all 9366
spec 34 5 1671
spec 9367 3175 9368
spec 9364 8956 9369
refl 9358
law 9371
subst 9361 9357 8958 9370 9372
+ 17 8989
+ 8970 25
= 9374 9375
spec 9367 8953 9368
spec 9376 9342 9377
subst 9356 9358 8959 9373 9378
refl 9352
law 9380
subst 9355 9351 8959 9379 9381
spec 9367 1 9368
spec 32 9343 9383
subst 9350 9352 8960 9382 9384
+ 8956 9083
+ 5 9386
+ 9338 9086
+ 17 9388
= 9389 25
= 9388 1
+ 3175 8955
+ 8953 9392
+ 1 9393
+ 8954 9394
+ 691 9337
+ 8970 9396
+ 5 9397
+ 8971 9398
= 9399 1
+ 8954 9393
+ 1 9401
+ 8971 9397
+ 5 9403
= 9404 8
= 9403 1
+ 8954 9392
+ 8953 9407
+ 8971 9396
+ 8970 9409
= 9410 8989
+ 8971 3151
+ 8971 1
+ 691 9413
= 9412 9414
+ 9008 1
+ 5 9416
= 9011 9417
all 9418
spec 34 8954 1671
spec 9419 3175 9420
spec 9415 8955 9421
refl 9408
law 9423
subst 9411 9407 9342 9422 9424
+ 8971 8989
+ 8970 9413
= 9426 9427
spec 9419 8953 9420
spec 9428 9392 9429
subst 9406 9408 9343 9425 9430
refl 9402
law 9432
subst 9405 9401 9343 9431 9433
+ 8971 8
+ 5 9413
= 9435 9436
spec 9419 1 9420
spec 9437 9393 9438
subst 9400 9402 9344 9434 9439
+ 8955 9083
+ 8954 9441
+ 9337 9086
+ 8971 9443
= 9444 9413
= 9443 1
+ 3175 112
+ 8953 9447
+ 1 9448
+ 253 9449
+ 691 127
+ 8970 9451
+ 5 9452
+ 5029 9453
= 9454 1
+ 253 9448
+ 1 9456
+ 5029 9452
+ 5 9458
= 9459 8
= 9458 1
+ 253 9447
+ 8953 9462
+ 5029 9451
+ 8970 9464
= 9465 8989
+ 5029 3151
+ 691 9004
= 9467 9468
+ 5181 8
+ 5181 1
+ 5 9471
= 9470 9472
all 9473
spec 34 253 1671
spec 9474 3175 9475
spec 9469 112 9476
refl 9463
law 9478
subst 9466 9462 9392 9477 9479
+ 5029 8989
+ 8970 9004
= 9481 9482
spec 9474 8953 9475
spec 9483 9447 9484
subst 9461 9463 9393 9480 9485
refl 9457
law 9487
subst 9460 9456 9393 9486 9488
+ 5029 8
+ 5 9004
= 9490 9491
spec 9474 1 9475
spec 9492 9448 9493
subst 9455 9457 9394 9489 9494
+ 112 9083
+ 253 9496
+ 127 9086
+ 5029 9498
= 9499 9004
= 9498 1
+ 112 9082
+ 1 9502
+ 127 9085
+ 5 9504
= 9505 8
= 9504 1
+ 112 3175
+ 8953 9508
+ 127 691
+ 8970 9510
= 9511 8989
= 128 9071
spec 15 112 1671
spec 9513 3175 9514
refl 9509
law 9516
subst 9512 9508 9447 9515 9517
+ 127 8989
+ 8970 128
= 9519 9520
+ 252 8
+ 5 1501
= 9522 9523
all 9524
spec 34 112 1671
spec 9525 8953 9526
spec 9521 3175 9527
subst 9507 9509 9448 9518 9528
refl 9503
law 9530
subst 9506 9502 9448 9529 9531
spec 9525 1 9526
spec 4571 9082 9533
subst 9501 9503 9449 9532 9534
refl 9497
law 9536
subst 9500 9496 9449 9535 9537
+ 9337 1
+ 5029 128
= 9539 9540
+ 5181 5
+ 9542 1
= 9543 9470
all 9544
spec 23 253 1671
spec 9545 112 9546
spec 9541 9083 9547
subst 9446 9497 9450 9538 9548
subst 9446 9450 9394 9495 9549
refl 9442
law 9551
subst 9445 9441 9394 9550 9552
+ 9338 1
+ 8971 9539
= 9554 9555
spec 9013 8955 9014
spec 9556 9083 9557
subst 9391 9442 9395 9553 9558
subst 9391 9395 9344 9440 9559
refl 9387
law 9561
subst 9390 9386 9344 9560 9562
+ 9339 1
+ 17 9554
= 9564 9565
spec 9025 8956 9026
spec 9566 9083 9567
subst 9341 9387 9345 9563 9568
subst 9341 9345 8960 9385 9569
+ 8957 8695
+ 9339 8944
= 9572 9564
= 8944 1
* 9075 1
* 9079 5
= 9576 1
* 9074 1
+ 55 9578
* 9078 5
+ 218 9580
= 9581 1
+ 1 9578
+ 5 9580
= 9584 8
= 9580 1
* 8952 1
+ 9587 3636
* 8969 5
* 395 5
+ 9589 9590
= 9591 1
+ 8953 3636
+ 8970 9590
= 9594 8989
* 395 1
= 9596 4303
spec 66 252 1671
spec 9597 1 9598
refl 9593
law 9600
subst 9595 3636 3175 9599 9601
+ 1 9590
= 9591 9603
= 9589 1
* 127 3175
* 252 691
= 9607 1
* 4440 252
* 253 1
* 5 3636
= 9610 9611
spec 85 127 4436
spec 9612 252 9613
* 3631 252
* 4451 395
= 9616 4303
= 3636 3175
spec 66 127 1671
spec 9618 1 9619
refl 9615
law 9621
subst 9617 3631 4440 9620 9622
= 1 9616
* 9590 1
* 395 59
= 9625 9626
all 9627
spec 86 127 1671
spec 9628 1 9629
spec 4454 252 9630
subst 9624 9615 9606 9631 9622
subst 9608 9615 9609 9623 9632
subst 9608 9609 8953 9614 9633
* 127 3636
* 252 9590
= 9636 3636
refl 9635
law 9638
subst 9637 3636 3175 9599 9639
* 8969 1
* 252 9596
= 9641 9642
spec 9628 252 9629
spec 9643 1 9644
subst 9605 9635 9606 9640 9645
subst 9605 9606 8953 9634 9646
refl 9588
law 9648
subst 9604 9587 8953 9647 9649
subst 9592 9593 9082 9602 9650
* 9078 1
+ 9641 9596
= 9652 9653
* 9237 1
* 9007 1
+ 9656 59
= 9655 9657
all 9658
spec 80 8952 1671
spec 9659 252 9660
spec 9654 1 9661
subst 9586 9588 9082 9651 9662
refl 9583
law 9664
subst 9585 9578 9082 9663 9665
+ 1 9580
= 9581 9667
spec 56 1 1671
refl 9579
law 9670
subst 9668 55 1 9669 9671
subst 9582 9583 9083 9666 9672
* 9079 1
+ 55 9652
= 9674 9675
spec 9287 9074 9288
spec 9676 1 9677
subst 9577 9579 9083 9673 9678
= 8944 64
subst 9680 7879 9075 9320 8947
subst 9574 9575 9083 9679 9681
refl 9571
law 9683
subst 9573 8695 9083 9682 9684
+ 1 8944
= 8950 9686
= 8941 1
= 8941 9071
= 8940 1
= 8940 70
refl 8934
law 9692
subst 9691 7879 9075 9320 9693
subst 9690 9109 8964 9154 9694
refl 8935
law 9696
subst 9689 8934 8964 9695 9697
subst 9688 8992 8957 9029 9698
+ 8935 8695
refl 9700
law 9701
subst 9687 8935 8957 9699 9702
subst 8951 9571 9336 9685 9703
subst 8951 9336 8960 9570 9704
subst 8951 8960 8928 9335 9705
subst 8943 8695 17 8949 9706
subst 8933 8935 395 8939 9707
mp 8929 8930 9708
intro 9709
mp 8926 1671 9710
intro 9711
gen 9712
mp 8920 1671 9713
intro 9714
dne 9715
mp 8917 1671 9716
intro 9717
gen 9718
mp 667 8912 9719
intro 9720
dne 9721
mp 1041 8906 9722
intro 9723
intro 9724
intro 9725
gen 9726
gen 9727
gen 9728
gen 9729
gen 9730
mp 1051 8899 9731
intro 9732
+ 4138 17
* 422 9734
+ 112 9735
= 9736 1
* 1 355
* 17 112
* 1 9739
* 112 112
* 17 9741
* 1 9742
+ 17 9739
+ 5 9744
+ 9743 9745
+ 9740 9746
+ 9738 9747
+ 64 9748
* 5 9734
+ 9750 112
* 9751 420
+ 9752 17
= 1 9753
= 9753 1
+ 9743 9744
+ 9740 9756
+ 9738 9757
+ 64 9758
+ 9759 5
* 5 6205
* 112 127
* 5 9762
* 127 127
* 112 9764
* 5 9765
+ 112 9762
+ 9766 9767
+ 9763 9768
+ 9761 9769
+ 1307 9770
+ 9771 17
= 9772 1
+ 9758 5
+ 64 9774
+ 9770 17
+ 1307 9776
+ 1307 1
= 9777 9778
= 9776 1
+ 9757 5
+ 9738 9781
+ 9769 17
+ 9761 9783
+ 9761 1
= 9784 9785
= 9783 1
+ 9756 5
+ 9740 9788
+ 9768 17
+ 9763 9790
+ 9763 1
= 9791 9792
= 9790 1
+ 9744 5
+ 9743 9795
+ 9767 17
+ 9766 9797
+ 9766 1
= 9798 9799
= 9797 1
+ 5 9739
+ 17 9802
+ 112 25
+ 17 113
= 9804 9805
spec 4572 5 4573
spec 9806 9739 9807
+ 9739 5
+ 17 9809
+ 9762 17
+ 112 9811
= 9812 113
+ 9762 1
+ 1 9762
= 9814 9815
spec 15 9739 1671
spec 9816 5 9817
refl 9810
law 9819
subst 9813 9809 9802 9818 9820
+ 9767 1
+ 112 9814
= 9822 9823
spec 4591 9739 4592
spec 9824 5 9825
subst 9801 9810 9803 9821 9826
subst 9801 9803 9745 9808 9827
refl 9796
law 9829
subst 9800 9795 9745 9828 9830
+ 9768 1
+ 9766 9822
= 9832 9833
* 252 252
* 127 9835
* 17 9836
+ 9837 5
+ 9838 1
+ 9837 8
= 9839 9840
all 9841
spec 23 9743 1671
spec 9842 9744 9843
spec 9834 5 9844
subst 9794 9796 9746 9831 9845
refl 9789
law 9847
subst 9793 9788 9746 9846 9848
+ 9769 1
+ 9763 9832
= 9850 9851
* 17 8952
+ 9853 5
+ 9854 1
+ 9853 8
= 9855 9856
all 9857
spec 23 9740 1671
spec 9858 9756 9859
spec 9852 5 9860
subst 9787 9789 9747 9849 9861
refl 9782
law 9863
subst 9786 9781 9747 9862 9864
+ 9770 1
+ 9761 9850
= 9866 9867
* 17 1219
+ 9869 5
+ 9870 1
+ 9869 8
= 9871 9872
all 9873
spec 23 9738 1671
spec 9874 9757 9875
spec 9868 5 9876
subst 9780 9782 9748 9865 9877
refl 9775
law 9879
subst 9779 9774 9748 9878 9880
+ 9771 1
+ 1307 9866
= 9882 9883
+ 9809 1
+ 9739 8
= 9885 9886
all 9887
spec 23 64 1671
spec 9888 9758 9889
spec 9884 5 9890
subst 9773 9775 9749 9881 9891
= 9753 42
= 9752 1
+ 9740 17
+ 64 9895
* 9896 4508
+ 9763 112
+ 1307 9898
* 9899 4564
= 9900 1
+ 64 9738
+ 9902 9757
+ 1307 9761
+ 9904 1
+ 1307 9785
= 9905 9906
spec 9888 9738 9889
spec 9907 9757 9908
* 64 4508
* 9895 4508
+ 9910 9911
* 1307 4564
* 9898 4564
+ 9913 9914
= 9915 1
+ 9902 9911
+ 9904 9914
= 9918 9905
= 9914 1
+ 9740 9743
+ 9921 9744
+ 9763 9766
+ 9923 1
+ 9763 9799
= 9924 9925
spec 9858 9743 9859
spec 9926 9744 9927
* 9740 4508
* 17 4508
+ 9929 9930
* 9763 4564
* 112 4564
+ 9932 9933
= 9934 1
+ 9921 9930
+ 9923 9933
= 9937 9924
= 9933 1
+ 9122 9739
* 112 51
+ 9941 9762
= 9942 9815
spec 53 17 1671
refl 9940
law 9945
subst 9943 9122 17 9944 9946
* 112 304
+ 9941 882
= 9948 9949
* 127 8
+ 3706 3631
= 9951 9952
all 9953
spec 74 17 1671
spec 9954 51 9955
spec 9950 112 9956
subst 9939 9940 9744 9947 9957
refl 9936
law 9959
subst 9938 9930 9744 9958 9960
+ 1 9933
= 9934 9962
= 9932 1
* 9740 51
* 9740 112
+ 9965 9966
* 9763 51
* 9763 127
+ 9968 9969
= 9970 1
+ 9740 9966
+ 9763 9969
= 9973 9792
= 9969 1
* 9739 112
* 1 9976
* 9762 127
* 5 9978
= 9979 59
* 9762 1
* 112 3631
= 9981 9982
all 4450
spec 86 17 1671
spec 9984 112 9985
spec 9983 112 9986
refl 9977
law 9988
subst 9980 9976 9742 9987 9989
* 9763 1
* 5 9981
= 9991 9992
spec 85 9739 4436
spec 9993 112 9994
subst 9975 9977 9743 9990 9995
refl 9972
law 9997
subst 9974 9966 9743 9996 9998
+ 1 9969
= 9970 10000
spec 53 9740 1671
refl 9967
law 10003
subst 10001 9965 9740 10002 10004
subst 9971 9972 9921 9999 10005
* 9763 304
+ 9968 9991
= 10007 10008
* 9853 8
* 9853 5
* 9853 1
+ 10011 10012
= 10010 10013
all 10014
spec 74 9740 1671
spec 10015 51 10016
spec 10009 112 10017
subst 9964 9967 9921 10006 10018
refl 9931
law 10020
subst 9963 9929 9921 10019 10021
subst 9935 9936 9922 9961 10022
* 9898 1
+ 9991 882
= 10024 10025
* 9854 1
+ 10012 59
= 10027 10028
all 10029
spec 80 9740 1671
spec 10030 17 10031
spec 10026 4508 10032
subst 9920 9931 9922 10023 10033
subst 9920 9922 9757 9928 10034
refl 9917
law 10036
subst 9919 9911 9757 10035 10037
+ 1 9914
= 9915 10039
= 9913 1
* 64 51
* 64 112
+ 10042 10043
* 1307 51
* 1307 127
+ 10045 10046
= 10047 1
+ 64 10043
+ 1307 10046
= 10050 9778
* 1307 1
* 5 70
= 10052 10053
spec 85 5 4436
spec 10054 112 10055
refl 10049
law 10057
subst 10051 10043 9738 10056 10058
+ 1 10046
= 10047 10060
spec 53 64 1671
refl 10044
law 10063
subst 10061 10042 64 10062 10064
subst 10048 10049 9902 10059 10065
* 1307 304
+ 10045 10052
= 10067 10068
* 9739 8
* 9739 5
* 9739 1
+ 10071 10072
= 10070 10073
all 10074
spec 74 64 1671
spec 10075 51 10076
spec 10069 112 10077
subst 10041 10044 9902 10066 10078
refl 9912
law 10080
subst 10040 9910 9902 10079 10081
subst 9916 9917 9903 10038 10082
* 9899 1
+ 10052 10024
= 10084 10085
* 9809 1
+ 10072 59
= 10087 10088
all 10089
spec 80 64 1671
spec 10090 9895 10091
spec 10086 4508 10092
subst 9901 9912 9903 10083 10093
subst 9901 9903 9759 9909 10094
* 9896 329
* 9899 420
= 10097 10084
= 420 1
spec 9513 51 9514
= 1 4576
= 4576 1
= 9298 193
add0 112
law 10104
refl 4543
law 10106
subst 10103 4250 112 10105 10107
addS 112 0
law 10109
subst 10102 4543 329 10108 10110
refl 4539
law 10112
subst 10101 4539 329 10111 10113
subst 10099 4539 4508 10100 10114
refl 10096
law 10116
subst 10098 329 4508 10115 10117
* 1 420
= 9752 10119
= 9751 1
+ 64 9740
+ 10122 17
+ 1307 9763
+ 10124 1
+ 1307 9792
= 10125 10126
spec 9888 9740 9889
spec 10127 17 10128
= 9751 4535
= 9750 1
* 1 9802
* 5 25
+ 1307 59
= 10133 10134
spec 73 5 9172
spec 10135 9739 10136
= 9750 59
= 9734 1
= 9734 42
spec 4441 17 4442
refl 1020
law 10142
subst 10140 934 9739 10141 10143
subst 10139 9809 9802 9818 10144
refl 1023
law 10146
subst 10138 1020 9802 10145 10147
subst 10131 10132 10122 10137 10148
refl 1024
law 10150
subst 10130 1023 10122 10149 10151
subst 10121 10123 9896 10129 10152
refl 1025
law 10154
subst 10120 1024 9896 10153 10155
subst 9894 10096 9897 10118 10156
subst 9894 9897 9759 10095 10157
refl 1026
law 10159
subst 9893 1025 9759 10158 10160
subst 9755 9760 9749 9892 10161
subst 9754 1026 9749 10162 10160
+ 9743 9802
+ 9740 10164
+ 9738 10165
+ 64 10166
+ 17 10167
+ 17 9762
+ 9766 10169
+ 9763 10170
+ 9761 10171
+ 1307 10172
+ 112 10173
= 10174 1
+ 17 10166
+ 64 10176
+ 112 10172
+ 1307 10178
= 10179 9778
= 10178 1
+ 17 10165
+ 9738 10182
+ 112 10171
+ 9761 10184
= 10185 9785
= 10184 1
+ 17 10164
+ 9740 10188
+ 112 10170
+ 9763 10190
= 10191 9792
= 10190 1
+ 9743 9803
+ 112 10169
+ 9766 10195
= 10196 9799
refl 10194
law 10198
subst 10197 9803 9745 9808 10199
+ 112 9799
+ 9766 113
= 10201 10202
spec 4572 9743 4573
spec 10203 9802 10204
subst 10193 10194 9746 10200 10205
refl 10189
law 10207
subst 10192 10188 9746 10206 10208
+ 112 9792
+ 9763 113
= 10210 10211
spec 4572 9740 4573
spec 10212 10164 10213
subst 10187 10189 9747 10209 10214
refl 10183
law 10216
subst 10186 10182 9747 10215 10217
+ 112 9785
+ 9761 113
= 10219 10220
spec 4572 9738 4573
spec 10221 10165 10222
subst 10181 10183 9748 10218 10223
refl 10177
law 10225
subst 10180 10176 9748 10224 10226
+ 112 9778
+ 1307 113
= 10228 10229
spec 4572 64 4573
spec 10230 10166 10231
subst 10175 10177 9749 10227 10232
= 9736 113
= 9735 1
+ 1 798
+ 51 10236
* 10237 9802
+ 5 452
+ 51 10239
* 10240 10169
= 10241 1
+ 9738 9921
+ 64 10243
+ 9802 10244
+ 9761 9923
+ 1307 10246
+ 10169 10247
= 10248 1
+ 9743 9739
+ 9740 10250
+ 9738 10251
+ 64 10252
+ 5 10253
+ 9766 9762
+ 9763 10255
+ 9761 10256
+ 1307 10257
+ 17 10258
= 10259 1
+ 5 10252
+ 64 10261
+ 17 10257
+ 1307 10263
= 10264 9778
= 10263 1
+ 5 10251
+ 9738 10267
+ 17 10256
+ 9761 10269
= 10270 9785
= 10269 1
+ 5 10250
+ 9740 10273
+ 17 10255
+ 9763 10275
= 10276 9792
+ 17 9799
+ 9766 25
= 10278 10279
spec 9367 9743 9368
spec 10280 9739 10281
refl 10274
law 10283
subst 10277 10273 10164 10282 10284
+ 17 9792
+ 9763 25
= 10286 10287
spec 9367 9740 9368
spec 10288 10250 10289
subst 10272 10274 10165 10285 10290
refl 10268
law 10292
subst 10271 10267 10165 10291 10293
+ 17 9785
+ 9761 25
= 10295 10296
spec 9367 9738 9368
spec 10297 10251 10298
subst 10266 10268 10166 10294 10299
refl 10262
law 10301
subst 10265 10261 10166 10300 10302
+ 17 9778
+ 1307 25
= 10304 10305
spec 9367 64 9368
spec 10306 10252 10307
subst 10260 10262 10167 10303 10308
+ 9739 10244
+ 5 10310
+ 9762 10247
+ 17 10312
= 10313 25
= 10312 1
+ 9739 10243
+ 64 10316
+ 9762 10246
+ 1307 10318
= 10319 9778
= 10318 1
+ 9739 9921
+ 9738 10322
+ 9762 9923
+ 9761 10324
= 10325 9785
= 10324 1
+ 9739 9743
+ 9740 10328
+ 9762 9766
+ 9763 10330
= 10331 9792
spec 9816 9743 9817
refl 10329
law 10334
subst 10332 10328 10250 10333 10335
+ 9762 9792
+ 9763 9814
= 10337 10338
+ 8952 8
+ 8952 1
+ 5 10341
= 10340 10342
all 10343
spec 34 9739 1671
spec 10344 9740 10345
spec 10339 9743 10346
subst 10327 10329 10251 10336 10347
refl 10323
law 10349
subst 10326 10322 10251 10348 10350
+ 9762 9785
+ 9761 9814
= 10352 10353
spec 10344 9738 10345
spec 10354 9921 10355
subst 10321 10323 10252 10351 10356
refl 10317
law 10358
subst 10320 10316 10252 10357 10359
+ 9762 9778
+ 1307 9814
= 10361 10362
spec 10344 64 10345
spec 10363 10243 10364
subst 10315 10317 10253 10360 10365
refl 10311
law 10367
subst 10314 10310 10253 10366 10368
+ 10169 1
+ 17 9814
= 10370 10371
spec 9025 9739 9026
spec 10372 10244 10373
subst 10249 10311 10254 10369 10374
subst 10249 10254 10167 10309 10375
* 51 9802
* 10236 9802
+ 10377 10378
* 51 10169
* 10239 10169
+ 10380 10381
= 10382 1
+ 9802 10378
+ 10169 10381
= 10385 10370
= 10381 1
+ 9738 9743
+ 10122 10388
+ 9761 9766
+ 10124 10390
= 10391 1
+ 9740 10388
+ 64 10393
+ 9763 10390
+ 1307 10395
= 10396 9778
+ 9763 9785
+ 9761 9792
= 10398 10399
+ 9853 1
+ 5 10401
= 9856 10402
all 10403
spec 34 9740 1671
spec 10404 9738 10405
spec 10400 9743 10406
refl 10394
law 10408
subst 10397 10393 10243 10407 10409
spec 10127 10388 10128
subst 10392 10394 10244 10410 10411
* 798 9802
+ 10132 10413
* 5 10169
* 452 10169
+ 10415 10416
= 10417 1
+ 10122 10413
+ 10124 10416
= 10420 10125
= 10416 1
* 798 5
* 798 9739
+ 10423 10424
* 452 17
* 452 9762
+ 10426 10427
= 10428 1
+ 9738 10424
+ 9761 10427
= 10431 9785
= 10427 1
* 112 9739
* 1 10434
* 127 9762
* 5 10436
= 10437 59
= 10436 1
* 934 112
* 4138 127
= 10441 4440
refl 10440
law 10443
subst 10442 934 9739 10141 10444
= 1 10441
* 4138 1
* 127 882
= 10447 10448
spec 4455 17 4456
spec 10449 112 10450
subst 10446 10440 10434 10451 10444
subst 10439 10440 9976 10445 10452
subst 10439 9976 9742 9987 10453
refl 10435
law 10455
subst 10438 10434 9742 10454 10456
spec 4435 9739 4437
subst 10433 10435 9743 10457 10458
refl 10430
law 10460
subst 10432 10424 9743 10459 10461
+ 1 10427
= 10428 10463
= 10426 1
* 1 148
* 5 146
= 10467 59
spec 4441 5 4442
refl 10466
law 10470
subst 10468 148 355 10469 10471
spec 4435 5 4437
subst 10465 10466 9738 10472 10473
refl 10425
law 10475
subst 10464 10423 9738 10474 10476
subst 10429 10430 10388 10462 10477
* 452 25
+ 10426 4433
= 10479 10480
* 5781 8
* 5781 5
* 5781 1
+ 10483 10484
= 10482 10485
all 10486
spec 74 798 1671
spec 10487 5 10488
spec 10481 9739 10489
subst 10422 10425 10388 10478 10490
refl 10419
law 10492
subst 10421 10413 10388 10491 10493
+ 1 10416
= 10417 10495
refl 10414
law 10497
subst 10496 10132 10122 10137 10498
subst 10418 10419 10389 10494 10499
* 10239 1
+ 59 4433
= 10501 10502
spec 79 798 9198
spec 10503 9802 10504
subst 10387 10414 10389 10500 10505
subst 10387 10389 10244 10412 10506
refl 10384
law 10508
subst 10386 10378 10244 10507 10509
+ 1 10381
= 10382 10511
= 10380 1
* 51 9739
+ 218 10514
* 51 9762
+ 6370 10516
= 10517 1
+ 5 10514
+ 17 10516
= 10520 25
spec 56 9739 1671
refl 10519
law 10523
subst 10521 10514 9739 10522 10524
+ 1 10516
= 10517 10526
spec 56 5 1671
refl 10515
law 10529
subst 10527 218 5 10528 10530
subst 10518 10519 9802 10525 10531
* 51 25
+ 6370 55
= 10533 10534
* 51 8
+ 218 55
= 10536 10537
all 10538
spec 74 51 1671
spec 10539 5 10540
spec 10535 9739 10541
subst 10513 10515 9802 10532 10542
refl 10379
law 10544
subst 10512 10377 9802 10543 10545
subst 10383 10384 10245 10510 10546
* 10240 1
+ 55 10501
= 10548 10549
spec 9287 10236 9288
spec 10550 9802 10551
subst 10242 10379 10245 10547 10552
subst 10242 10245 10167 10376 10553
* 10237 1020
* 10240 9734
= 10556 10548
refl 10555
law 10558
subst 10557 1020 9802 10145 10559
* 1 9734
= 9735 10561
= 422 1
+ 10236 51
+ 10239 51
= 10565 1
+ 51 798
+ 1 10567
+ 5 304
+ 51 8
= 10569 10570
spec 34 1 1671
spec 33 51 10572
spec 10571 798 10573
+ 798 51
+ 1 10575
+ 452 51
+ 5 10577
= 10578 8
+ 1 452
= 5776 10580
spec 15 798 1671
spec 10581 51 10582
refl 10576
law 10584
subst 10579 10575 10567 10583 10585
+ 10239 1
+ 5 5776
= 10587 10588
spec 22 798 9067
spec 10589 51 10590
subst 10566 10576 10568 10586 10591
subst 10566 10568 10237 10574 10592
s 10236
= 1 10565
+ 10236 0
s 10596
+ 10239 0
s 10598
= 10599 193
add0 10236
law 10601
refl 10597
law 10603
subst 10600 10596 10236 10602 10604
addS 10236 0
law 10606
subst 10566 10597 10594 10605 10607
refl 10564
law 10609
subst 10595 10564 10594 10608 10610
= 422 193
= 421 1
* 4508 1
* 4564 5
= 10615 1
+ 55 882
+ 218 3706
= 10618 1
+ 1 882
+ 5 3706
= 10621 8
refl 10620
law 10623
subst 10622 882 798 4443 10624
+ 1 3706
= 10618 10626
refl 10617
law 10628
subst 10627 55 1 9669 10629
subst 10619 10620 10236 10625 10630
* 4564 1
+ 55 3631
= 10632 10633
spec 9287 112 9288
spec 10634 1 10635
subst 10616 10617 10236 10631 10636
= 421 64
refl 616
law 10639
subst 10638 329 4508 10115 10640
subst 10613 10614 10236 10637 10641
refl 1019
law 10643
subst 10612 616 10236 10642 10644
subst 10563 10594 10564 10611 10645
subst 10563 10564 10237 10593 10646
refl 1021
law 10648
subst 10562 1019 10237 10647 10649
subst 10235 10555 10238 10560 10650
subst 10235 10238 10167 10554 10651
refl 1022
law 10653
subst 10234 1021 10167 10652 10654
subst 9737 10168 9749 10233 10655
subst 9737 9749 1026 10163 10656
gen 10657
gen 10658
gen 10659
gen 10660
mp 1031 9733 10661
intro 10662
imp 1000 8480
all 10664
imp 10665 89
all 10666
imp 10667 89
imp 204 10668
all 10669
spec 10669 1 1671
spec 92 1 1671
mp 92 10671 10672
intro 10673
imp 628 8480
all 10675
imp 10676 89
all 10677
imp 10678 89
imp 292 10679
imp 10669 10680
all 10681
= 7 0
imp 10683 89
all 10684
imp 10685 89
imp 10686 1009
all 10687
imp 10688 89
all 10689
imp 10690 89
imp 97 10691
ind 10669
* 6 112
s 10694
* 10695 1
* 238 0
s 10697
= 10696 10698
imp 10699 89
all 10700
imp 10701 89
imp 10686 10702
all 10703
spec 10689 0 1671
spec 181 1 1671
imp 97 186
imp 236 10707
imp 108 2181
imp 1582 10709
all 10710
spec 125 193 1671
spec 10711 0 10712
spec 10708 1 10713
mp 10686 10714 1671
mp 97 10715 2740
mp 180 10706 10716
intro 10717
dne 10718
intro 10719
gen 10720
mp 10704 10705 10721
intro 10722
intro 10723
mp 10692 10693 10724
spec 8416 5 8417
mp 102 10726 8419
mp 292 10727 1671
mp 204 1671 10728
= 7 420
imp 10730 89
all 10731
imp 10732 89
* 7910 17
s 10734
= 8490 10735
imp 10736 89
all 10737
imp 10738 89
imp 10733 10739
all 10740
imp 10741 89
all 10742
imp 10743 89
* 961 5
= 10745 8696
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
= 113 112
imp 10752 89
all 10753
imp 10754 89
* 1071 5
= 10756 8708
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 1781 10763
imp 8638 10764
imp 7908 10765
imp 1487 10766
imp 1904 7954
imp 308 10768
all 10769
* 1148 5
s 8734
= 10771 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 292 10779
imp 2475 10780
imp 10770 10781
imp 1951 10782
all 10783
= 59 400
imp 10785 89
all 10786
imp 10787 89
imp 562 10788
imp 308 10789
all 10790
* 1180 5
* 7180 1
s 10793
= 10792 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 292 10801
imp 956 10802
imp 10791 10803
imp 2484 10804
all 10805
all 10806
spec 977 112 1671
spec 10807 17 10808
spec 10784 17 10809
spec 10767 5 10810
mp 945 10811 1671
mp 952 10812 1671
spec 92 17 1671
mp 10755 10813 10814
mp 1201 10815 1671
= 7 531
imp 10817 89
all 10818
imp 10819 89
* 8839 17
s 10821
= 8867 10822
imp 10823 89
all 10824
imp 10825 89
imp 10820 10826
all 10827
imp 10828 89
all 10829
imp 10830 89
= 7 748
imp 10832 89
all 10833
imp 10834 89
* 8166 1
* 8197 17
s 10837
= 10836 10838
imp 10839 89
all 10840
imp 10841 89
imp 10835 10842
all 10843
imp 10844 89
all 10845
imp 10846 89
* 127 10822
+ 10848 17
* 8839 10849
s 10850
= 8867 10851
imp 10852 89
all 10853
imp 10854 89
imp 10820 10855
all 10856
* 17 8696
+ 10858 1
spec 10845 10859 1671
* 1180 1
= 10861 5
imp 10862 89
all 10863
imp 10864 89
s 8944
* 8544 10866
* 112 10866
+ 10868 5
* 7910 10869
s 10870
= 1 10851
* 8839 1
s 10873
* 127 10874
+ 10875 1
* 8839 10876
s 10877
* 8841 10874
= 10878 10879
* 8197 1
s 10881
* 5 10882
+ 10883 1
* 8197 10884
s 10885
* 8197 5
s 10887
* 10888 10882
= 10886 10889
all 10890
spec 988 7910 1671
spec 10891 112 10892
spec 10880 5 10893
refl 10871
law 10895
subst 10872 10871 10867 10894 10896
= 1 127
imp 10898 89
* 8841 10822
= 8867 10900
imp 10901 89
all 10902
imp 10903 89
* 8197 252
s 10905
= 10861 10906
imp 10907 89
all 10908
imp 10909 89
* 10906 5
= 10861 10911
imp 10912 89
all 10913
imp 10914 89
imp 10910 10915
= 8791 17
imp 10917 89
all 10918
imp 10919 89
= 8791 69
imp 10921 89
all 10922
imp 10923 89
imp 10920 10924
all 10925
* 193 395
s 10927
spec 893 10928 1671
spec 10926 8544 10929
spec 10916 10866 10930
= 10836 10906
imp 10932 89
all 10933
imp 10934 89
imp 2574 10935
spec 10936 1 1671
spec 210 1 1671
spec 209 127 10938
spec 896 1 1671
spec 895 127 10940
mp 10820 10941 1671
mp 1556 10939 10942
mp 10899 10943 1671
mp 2140 10937 10944
mp 8871 10931 10945
mp 10904 1671 10946
intro 10947
* 8197 112
s 10949
* 10906 10950
= 10836 10951
imp 10952 89
all 10953
imp 10954 89
subst 2586 1 127 1671 2704
* 748 400
s 10957
* 10958 1
= 10959 5
imp 10960 89
all 10961
imp 10962 89
* 10866 8544
= 1 10900
* 8841 1
* 1 8841
= 10966 10967
spec 66 8544 1671
spec 10968 10866 10969
refl 10867
law 10971
subst 10965 10867 10964 10970 10972
* 7150 1
= 10974 10822
imp 10975 89
all 10976
imp 10977 89
= 10959 10950
imp 10979 89
all 10980
imp 10981 89
* 10950 5
= 10959 10983
imp 10984 89
all 10985
imp 10986 89
imp 10982 10987
* 1826 511
s 10989
* 10990 1
= 10991 17
imp 10992 89
all 10993
imp 10994 89
= 10991 69
imp 10996 89
all 10997
imp 10998 89
imp 10995 10999
all 11000
spec 893 7121 1671
spec 11001 10866 11002
spec 10988 8544 11003
* 7121 17
= 11005 10866
spec 10976 17 1671
mp 11006 11007 1671
intro 11008
mp 10978 11004 11009
subst 10963 10964 10867 10973 11010
subst 10955 127 1 10956 11011
mp 10904 1671 11012
intro 11013
mp 10899 10948 11014
intro 11015
dne 11016
subst 10865 10867 10871 10897 11017
intro 11018
gen 11019
mp 10857 10860 11020
intro 11021
mp 10847 1671 11022
intro 11023
gen 11024
mp 10748 1671 11025
intro 11026
dne 11027
mp 10831 1671 11028
intro 11029
gen 11030
mp 10751 10816 11031
intro 11032
dne 11033
mp 10744 1671 11034
intro 11035
gen 11036
mp 10667 10729 11037
intro 11038
dne 11039
intro 11040
intro 11041
gen 11042
mp 10682 10725 11043
mp 10670 10674 11044
intro 11045
intro 11046
gen 11047
gen 11048
mp 1018 10663 11049
intro 11050
s 148
* 17 11052
+ 11053 5
* 112 11054
s 11055
= 11056 1
* 17 17
* 5 11058
* 1 11059
+ 5151 1307
+ 11060 11061
+ 51 11062
s 934
* 11064 11052
= 1 11065
= 11065 1
+ 51 1307
+ 51 5151
* 11068 11069
+ 51 9739
+ 51 355
* 11071 11072
= 11073 1
+ 11060 1307
+ 11069 11075
* 5 9742
+ 11077 9739
+ 11072 11078
= 11079 1
+ 5151 11075
+ 51 11081
+ 355 11078
+ 51 11083
= 11084 304
+ 11077 1
+ 355 11086
+ 355 1
+ 11077 11088
= 11087 11089
+ 6205 8
+ 6205 1
+ 5 11092
= 11091 11093
all 11094
spec 34 5151 1671
spec 11095 11060 11096
spec 11090 1307 11097
refl 11082
law 11099
subst 11085 11081 11062 11098 11100
+ 11072 1
+ 51 11088
= 11102 11103
+ 9283 1
= 11105 10570
all 11106
spec 23 51 1671
spec 11107 5151 11108
spec 11104 11075 11109
subst 11080 11082 11063 11101 11110
* 51 11069
* 1307 11069
+ 11112 11113
* 51 11072
* 9739 11072
+ 11115 11116
= 11117 1
+ 11069 11113
+ 11072 11116
= 11120 11102
= 11116 1
+ 1307 11060
+ 9739 1
+ 1 9739
= 11124 11125
spec 15 1307 1671
spec 11126 11060 11127
* 1307 5151
+ 10045 11129
* 9739 51
* 9739 355
+ 11131 11132
= 11133 1
+ 1307 11129
+ 9739 11132
= 11136 11124
= 11132 1
* 1 11058
* 5 11139
* 5 9741
* 17 11141
= 11142 1
* 64 11058
spec 10054 11058 10055
* 59 11058
* 69 9741
* 1 9741
= 11147 11148
= 70 5151
spec 66 5 1671
spec 11150 1 11151
refl 11146
law 11153
subst 11149 59 64 11152 11154
= 1 11147
* 148 1
* 112 59
= 11157 11158
all 11159
spec 86 5 1671
spec 11160 1 11161
spec 84 11058 11162
subst 11156 11146 11140 11163 11154
subst 11143 11146 11144 11155 11164
subst 11143 11144 11060 11145 11165
* 17 5151
* 5 11167
* 112 355
* 17 11169
= 11170 70
= 11169 1
* 5151 17
* 355 1
* 5 882
= 11174 11175
spec 85 17 4436
spec 11176 17 11177
* 70 17
* 148 112
= 11180 798
= 882 798
spec 66 17 1671
spec 11182 1 11183
refl 11179
law 11185
subst 11181 70 5151 11184 11186
= 1 11180
spec 9984 1 9985
spec 11159 17 11189
subst 11188 11179 11167 11190 11186
subst 11172 11179 11173 11187 11191
subst 11172 11173 11139 11178 11192
refl 11168
law 11194
subst 11171 11167 11139 11193 11195
* 17 882
= 10072 11197
spec 11160 17 11161
spec 11198 5151 11199
subst 11138 11168 11140 11196 11200
subst 11138 11140 11060 11166 11201
refl 11135
law 11203
subst 11137 11129 11060 11202 11204
+ 1 11132
= 11133 11206
spec 53 1307 1671
refl 11130
law 11209
subst 11207 10045 1307 11208 11210
subst 11134 11135 11123 11205 11211
* 9739 304
+ 11131 10072
= 11213 11214
* 9762 8
* 9762 5
+ 11217 9981
= 11216 11218
all 11219
spec 74 1307 1671
spec 11220 51 11221
spec 11215 5151 11222
subst 11122 11130 11123 11212 11223
subst 11122 11123 11075 11128 11224
refl 11119
law 11226
subst 11121 11113 11075 11225 11227
+ 1 11116
= 11117 11229
= 11115 1
* 51 51
* 51 5151
+ 11232 11233
* 51 355
+ 11232 11235
= 11236 1
+ 51 11233
+ 51 11235
= 11239 304
spec 56 5151 1671
refl 11238
law 11242
subst 11240 11233 5151 11241 11243
+ 1 11235
= 11236 11245
spec 56 51 1671
refl 11234
law 11248
subst 11246 11232 51 11247 11249
subst 11237 11238 11069 11244 11250
* 51 304
+ 11232 55
= 11252 11253
spec 10539 51 10540
spec 11254 5151 11255
subst 11231 11234 11069 11251 11256
refl 11114
law 11258
subst 11230 11112 11069 11257 11259
subst 11118 11119 11076 11228 11260
* 11071 1
+ 55 10072
= 11262 11263
spec 9287 1307 9288
spec 11264 11069 11265
subst 11074 11114 11076 11261 11266
subst 11074 11076 11063 11111 11267
* 11068 979
* 11071 11052
= 11270 11262
= 11052 1
+ 5151 51
+ 1 355
= 11088 11274
spec 15 5151 1671
spec 11275 51 11276
s 5151
+ 355 51
= 1 11279
= 11279 1
+ 5151 0
s 11282
+ 355 0
s 11284
= 11285 193
add0 5151
law 11287
refl 11283
law 11289
subst 11286 11282 5151 11288 11290
addS 5151 0
law 11292
subst 11281 11283 11278 11291 11293
refl 11273
law 11295
subst 11280 11273 11278 11294 11296
= 11052 193
refl 979
law 11299
subst 11298 70 5151 11184 11300
subst 11272 11278 11273 11297 11301
subst 11272 11273 11069 11277 11302
refl 11269
law 11304
subst 11271 979 11069 11303 11305
* 1 11052
= 11065 11307
= 11064 1
+ 1307 51
spec 11126 51 11127
s 1307
+ 9739 51
= 1 11313
= 11313 1
+ 1307 0
s 11316
+ 9739 0
s 11318
= 11319 193
add0 1307
law 11321
refl 11317
law 11323
subst 11320 11316 1307 11322 11324
addS 1307 0
law 11326
subst 11315 11317 11312 11325 11327
refl 11310
law 11329
subst 11314 11310 11312 11328 11330
= 11064 193
spec 11182 5 11183
refl 984
law 11334
subst 11332 69 1307 11333 11335
subst 11309 11312 11310 11331 11336
subst 11309 11310 11068 11311 11337
refl 985
law 11339
subst 11308 984 11068 11338 11340
subst 11067 11269 11070 11306 11341
subst 11067 11070 11063 11268 11342
subst 11066 985 11063 11343 11340
+ 11062 51
+ 355 9739
+ 11077 11346
+ 11347 51
= 11348 1
+ 51 11061
+ 11060 11350
+ 11077 304
+ 51 11086
= 11352 11353
* 17 9765
+ 11355 8
+ 11355 1
+ 5 11357
= 11356 11358
all 11359
spec 34 11060 1671
spec 11360 51 11361
spec 11354 11061 11362
+ 11061 51
+ 11060 11364
+ 11346 51
+ 11077 11366
= 11367 11086
= 11366 1
+ 5151 11068
+ 355 304
= 11371 11103
spec 11095 51 11096
spec 11372 1307 11373
+ 5151 11310
+ 355 11313
= 11376 11088
refl 11375
law 11378
subst 11377 11310 11068 11311 11379
+ 11346 1
+ 355 11124
= 11381 11382
+ 6205 5
+ 11384 1
= 11385 11091
all 11386
spec 23 5151 1671
spec 11387 1307 11388
spec 11383 51 11389
subst 11369 11375 11370 11380 11390
subst 11369 11370 11350 11374 11391
refl 11365
law 11393
subst 11368 11364 11350 11392 11394
+ 11347 1
+ 11077 11381
= 11396 11397
+ 11355 5
+ 11399 1
= 11400 11356
all 11401
spec 23 11060 1671
spec 11402 11061 11403
spec 11398 51 11404
subst 11349 11365 11351 11395 11405
subst 11349 11351 11063 11363 11406
s 11062
= 1 11348
+ 11062 0
s 11410
+ 11347 0
s 11412
= 11413 193
add0 11062
law 11415
refl 11411
law 11417
subst 11414 11410 11062 11416 11418
addS 11062 0
law 11420
subst 11349 11411 11408 11419 11421
refl 11345
law 11423
subst 11409 11345 11408 11422 11424
= 11056 193
= 11055 1
* 1 1307
+ 11428 5
+ 1 11429
* 17 11430
* 5 9739
+ 11432 17
+ 5 11433
* 112 11434
= 11435 1
* 17 11429
+ 70 11437
* 112 11433
+ 148 11439
= 11440 1
+ 5151 11437
+ 355 11439
= 11443 11088
= 11439 1
* 17 11428
+ 11446 69
* 112 11432
+ 11448 934
= 11449 1
+ 11060 69
+ 11077 934
= 11452 11086
refl 11451
law 11454
subst 11453 69 1307 11333 11455
+ 1 934
= 11449 11457
= 11448 1
* 17 1307
* 1 11460
* 5 10434
= 11462 59
= 10434 1
* 1307 17
spec 11198 17 11199
* 69 17
= 10440 798
refl 11467
law 11469
subst 11468 69 1307 11333 11470
= 1 10440
* 934 1
* 112 70
= 11473 11474
spec 9984 5 9985
spec 11475 17 11476
subst 11472 11467 11460 11477 11470
subst 11464 11467 11465 11471 11478
subst 11464 11465 11059 11466 11479
refl 11461
law 11481
subst 11463 11460 11059 11480 11482
* 5151 1307
spec 11176 1307 11177
* 70 1307
* 148 9739
= 11487 9740
refl 11486
law 11489
subst 11488 70 5151 11184 11490
= 1 11487
spec 11159 1307 11189
subst 11492 11486 11446 11493 11490
subst 11459 11486 11484 11491 11494
subst 11459 11484 11461 11485 11495
subst 11459 11461 11060 11483 11496
refl 11447
law 11498
subst 11458 11446 11060 11497 11499
subst 11450 11451 11075 11456 11500
+ 11432 1
* 112 11502
+ 11448 882
= 11503 11504
spec 9954 11428 9955
spec 11505 5 11506
subst 11445 11447 11075 11501 11507
refl 11442
law 11509
subst 11444 11437 11075 11508 11510
+ 1 11439
= 11440 11512
refl 11438
law 11514
subst 11513 70 5151 11184 11515
subst 11441 11442 11081 11511 11516
spec 9954 1 9955
spec 9135 11429 11518
subst 11436 11438 11081 11517 11519
subst 11436 11081 11062 11098 11520
= 11055 882
= 11054 1
+ 11429 1
+ 11433 5
= 11525 1
+ 11428 13
+ 11432 8
+ 5 11502
= 11528 11529
* 17 9762
+ 11531 8
+ 11531 1
+ 5 11533
= 11532 11534
all 11535
spec 34 11428 1671
spec 11536 1 11537
spec 11530 5 11538
+ 11428 8
+ 11432 18
= 11541 11502
refl 11540
law 11543
subst 11542 8 13 9325 11544
+ 11433 1
+ 11432 25
= 11546 11547
+ 11531 5
+ 11549 1
= 11550 11532
all 11551
spec 23 11428 1671
spec 11552 5 11553
spec 11548 1 11554
subst 11526 11540 11527 11545 11555
subst 11526 11527 11430 11539 11556
= 11054 13
= 11053 1
* 5 11069
* 17 11072
= 11561 1
+ 5 11428
spec 8453 11428 8454
* 5 5151
+ 9119 11565
* 17 355
+ 9122 11567
= 11568 1
+ 5 11565
+ 17 11567
= 11571 25
= 11567 1
* 64 17
spec 10054 17 10055
* 59 17
* 69 112
= 11577 798
refl 11576
law 11579
subst 11578 59 64 11152 11580
= 1 11577
spec 84 17 11162
subst 11582 11576 11565 11583 11580
subst 11573 11576 11574 11581 11584
subst 11573 11574 11428 11575 11585
refl 11570
law 11587
subst 11572 11565 11428 11586 11588
+ 1 11567
= 11568 11590
refl 11566
law 11592
subst 11591 9119 5 4217 11593
subst 11569 11570 11563 11589 11594
spec 9151 5151 9152
subst 11562 11566 11563 11595 11596
subst 11562 11563 11429 11564 11597
= 11053 70
refl 980
law 11600
subst 11599 979 11069 11303 11601
subst 11559 11560 11429 11598 11602
refl 981
law 11604
subst 11558 980 11429 11603 11605
subst 11523 11524 11430 11557 11606
refl 982
law 11608
subst 11522 981 11430 11607 11609
subst 11427 11431 11062 11521 11610
refl 983
law 11612
subst 11426 982 11062 11611 11613
subst 11057 11408 11345 11425 11614
subst 11057 11345 11063 11407 11615
subst 11057 11063 985 11344 11616
gen 11617
gen 11618
gen 11619
mp 989 11051 11620
intro 11621
* 6471 5
* 7121 1
s 11624
= 11623 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
= 58 252
imp 11633 89
all 11634
spec 7907 193 1671
spec 483 1 1671
mp 483 11636 11637
imp 1117 186
imp 2177 11639
spec 10711 17 10712
spec 11640 112 11641
+ 193 5
= 11643 17
spec 998 5 1671
+ 6 17
= 11646 1
+ 51 13
+ 168 5
= 1 11649
= 11649 1
+ 4506 5
= 11652 1
+ 51 18
= 11654 304
refl 10570
law 11656
subst 11655 8 13 9325 11657
+ 4506 1
+ 51 25
= 11659 11660
spec 11107 5 11108
spec 11661 1 11662
subst 11653 10570 11648 11658 11663
= 11649 13
= 168 1
+ 5 51
spec 8453 51 8454
= 1 4534
= 4534 1
+ 5 0
s 11671
= 4542 193
add0 5
law 11674
refl 11672
law 11676
subst 11673 11671 5 11675 11677
addS 5 0
law 11679
subst 11670 11672 6 11678 11680
refl 11667
law 11682
subst 11669 11667 6 11681 11683
subst 11666 11667 9283 11668 11684
refl 7
law 11686
subst 11665 6 9283 11685 11687
subst 11651 11105 11648 11664 11688
subst 11650 7 11648 11689 11687
+ 304 5
spec 11107 1 11108
spec 11106 5 11692
= 11646 42
= 6 1
+ 1 51
spec 15 1 1671
spec 14 51 11697
= 1 11667
= 11667 1
+ 1 0
s 11701
= 11672 193
add0 1
law 11704
refl 11702
law 11706
subst 11703 11701 1 11705 11707
addS 1 0
law 11709
subst 11700 11702 193 11708 11710
refl 11696
law 11712
subst 11699 11696 193 11711 11713
subst 11695 11696 304 11698 11714
refl 11643
law 11716
subst 11694 193 304 11715 11717
subst 11647 11691 11648 11693 11718
subst 11647 11648 7 11690 11719
subst 11647 7 17 1671 11720
mp 11644 11645 11721
intro 11722
mp 1000 11642 11723
mp 2409 11724 1671
mp 1781 11638 11725
* 8048 5
s 10974
= 11727 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
* 6471 1
* 6470 6470
* 6470 11737
s 11738
= 11736 11739
imp 11740 89
all 11741
= 304 6470
imp 11743 89
all 11744
imp 11745 89
spec 932 957 1671
= 304 421
imp 11748 89
all 11749
imp 11750 89
imp 308 11751
imp 8642 11752
spec 816 168 1671
spec 11753 252 11754
mp 5633 11755 8673
mp 1951 11756 1671
mp 11746 11747 11757
* 531 400
s 11759
* 11760 5
s 10959
= 11761 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
* 420 17
* 420 8047
* 11770 11771
+ 11772 5
* 8048 11773
= 11774 11728
imp 11775 89
all 11776
imp 11777 89
* 329 6470
* 2621 11779
+ 11780 1
spec 11767 11781 1671
* 6471 11781
* 7121 11780
s 11784
= 11783 11785
spec 11776 11780 1671
= 11774 1
* 6471 11780
+ 11789 11736
* 8048 11772
+ 11791 11727
= 11792 1
+ 11789 11739
* 8047 8047
* 8047 11795
s 11796
+ 11791 11797
= 11798 1
* 1070 11780
s 11800
+ 11789 11801
* 7034 11772
s 11803
+ 11791 11804
= 11805 1
+ 6471 1070
* 11807 11780
s 11808
+ 8048 7034
* 11810 11772
s 11811
* 1 11772
s 11813
= 11812 11814
= 1 7150
= 7150 1
+ 329 168
* 11818 395
s 11819
+ 420 329
* 11821 309
s 11822
= 11823 1
+ 6470 1070
s 11825
= 1 11810
+ 8048 1
+ 8047 1
s 11829
= 11828 11830
spec 11 6470 1671
spec 11831 1070 11832
refl 11807
law 11834
subst 11827 11807 11826 11833 11835
= 11823 193
* 11821 1
+ 600 616
= 11838 11839
+ 531 5
* 11841 1
* 531 1
+ 11843 59
= 11842 11844
all 11845
spec 80 329 1671
spec 11846 168 11847
spec 11840 395 11848
refl 11820
law 11850
subst 11837 11819 11825 11849 11851
subst 11824 11826 11807 11836 11852
s 4326
= 7150 11854
+ 329 17
s 11856
= 1 11821
addS 329 17
law 11859
refl 11818
law 11861
subst 11858 11818 11857 11860 11862
= 531 193
+ 420 112
= 1 11865
refl 11856
law 11867
subst 11866 11856 127 1671 11868
refl 420
law 11870
subst 11864 127 11856 11869 11871
subst 9294 11857 11818 11863 11872
refl 7121
law 11874
subst 11855 420 11818 11873 11875
subst 11817 11820 11807 11853 11876
subst 11816 7121 11807 11877 11875
refl 11809
law 11879
subst 11815 11807 7121 11878 11880
+ 11789 11800
s 11882
+ 11791 11803
s 11884
= 11885 193
= 1 11811
* 11810 1
* 8048 1
* 7034 1
+ 11889 11890
= 11888 11891
+ 11760 5
* 11893 1
* 11760 1
+ 11895 59
= 11894 11896
all 11897
spec 80 6471 1671
spec 11898 1070 11899
spec 11892 11780 11900
refl 11808
law 11902
subst 11887 11808 11882 11901 11903
refl 11883
law 11905
subst 11886 11882 11808 11904 11906
addS 11789 11800
law 11908
subst 11806 11883 11809 11907 11909
subst 11806 11809 11785 11881 11910
+ 11791 193
= 11798 11912
= 1 11803
= 11803 1
* 168 2621
* 395 11779
* 11916 11917
* 309 11771
* 1 11919
= 11920 11796
* 329 11770
= 1 11922
= 11922 1
* 168 5
* 329 11925
* 329 17
* 420 11927
= 11928 600
refl 11926
law 11930
subst 11929 11925 395 1671 11931
+ 11432 355
+ 1307 11933
+ 5 11934
= 1 11928
= 11928 1
+ 5 1307
* 4508 11938
* 4564 9744
= 11940 1
+ 11938 11933
+ 9744 1
+ 17 11124
= 11943 11944
spec 9025 1307 9026
spec 11945 11933 11946
* 51 11938
* 112 11938
+ 11948 11949
* 51 9744
* 127 9744
+ 11951 11952
= 11953 1
+ 11938 11949
+ 9744 11952
= 11956 11943
= 11952 1
+ 355 11432
+ 1 6205
= 11092 11960
spec 15 355 1671
spec 11961 11432 11962
* 112 1307
+ 148 11964
* 127 9739
+ 146 11966
= 11967 1
+ 355 11964
+ 6205 11966
= 11970 11092
= 11966 1
* 5 934
* 17 4138
= 11974 70
refl 11973
law 11976
subst 11975 934 9739 10141 11977
* 355 17
* 6205 1
* 17 3631
= 11980 11981
spec 11160 112 11161
spec 11982 17 11983
* 148 17
* 146 112
= 11986 798
refl 11985
law 11988
subst 11987 148 355 10469 11989
= 1 11986
* 146 1
* 127 70
= 11992 11993
spec 4455 5 4456
spec 11994 17 11995
subst 11991 11985 11964 11996 11989
subst 11972 11985 11979 11990 11997
subst 11972 11979 11973 11984 11998
subst 11972 11973 11432 11978 11999
refl 11969
law 12001
subst 11971 11964 11432 12000 12002
+ 1 11966
= 11967 12004
refl 11965
law 12006
subst 12005 148 355 10469 12007
subst 11968 11969 11959 12003 12008
* 127 25
+ 146 3631
= 12010 12011
* 252 8
+ 4451 3636
= 12013 12014
all 12015
spec 74 112 1671
spec 12016 5 12017
spec 12012 1307 12018
subst 11958 11965 11959 12009 12019
subst 11958 11959 11933 11963 12020
refl 11955
law 12022
subst 11957 11949 11933 12021 12023
+ 1 11952
= 11953 12025
= 11951 1
* 51 1307
+ 218 12028
+ 6370 10514
= 12030 1
+ 5 12028
+ 17 10514
= 12033 25
spec 56 1307 1671
refl 12032
law 12036
subst 12034 12028 1307 12035 12037
+ 1 10514
= 12030 12039
refl 12029
law 12041
subst 12040 218 5 10528 12042
subst 12031 12032 11938 12038 12043
spec 10535 1307 10541
subst 12027 12029 11938 12044 12045
refl 11950
law 12047
subst 12026 11948 11938 12046 12048
subst 11954 11955 11942 12024 12049
spec 10634 11938 10635
subst 11941 11950 11942 12050 12051
subst 11941 11942 11935 11947 12052
* 4508 11925
* 4564 11927
= 12055 10632
= 11927 1
* 4506 5
* 4508 17
= 12059 1
+ 218 69
+ 6370 934
= 12062 1
+ 5 69
+ 17 934
= 12065 25
refl 12064
law 12067
subst 12066 69 1307 11333 12068
= 12062 11457
refl 12061
law 12071
subst 12070 218 5 10528 12072
subst 12063 12064 11938 12069 12073
= 10614 10617
spec 9287 17 9288
spec 12075 5 12076
subst 12060 12061 11938 12074 12077
= 11927 5151
refl 11925
law 12080
subst 12079 168 4506 4554 12081
subst 12057 12058 11938 12078 12082
refl 12054
law 12084
subst 12056 11925 11938 12083 12085
* 1 11927
= 11928 12087
subst 12088 329 4508 10115 11931
subst 11937 12054 11939 12086 12089
subst 11937 11939 11935 12053 12090
subst 11936 11926 11935 12091 11931
+ 5 355
* 4506 12093
+ 17 6205
* 4508 12095
= 12096 1
+ 1307 11432
+ 12093 12098
+ 9739 11531
+ 12095 12100
= 12101 1
+ 355 12098
+ 5 12103
+ 6205 12100
+ 17 12105
= 12106 25
= 12105 1
+ 1307 11959
+ 6205 11531
+ 9739 12110
= 12111 11124
refl 12109
law 12113
subst 12112 11959 11933 11963 12114
+ 6205 11124
+ 9739 11092
= 12116 12117
+ 1219 8
+ 1219 1
+ 5 12120
= 12119 12121
all 12122
spec 34 355 1671
spec 12123 1307 12124
spec 12118 11432 12125
subst 12108 12109 11934 12115 12126
refl 12104
law 12128
subst 12107 12103 11934 12127 12129
+ 12095 1
+ 17 11092
= 12131 12132
spec 9025 355 9026
spec 12133 12098 12134
subst 12102 12104 11935 12130 12135
* 51 12093
* 17 12093
+ 12137 12138
* 51 12095
* 112 12095
+ 12140 12141
= 12142 1
+ 12093 12138
+ 12095 12141
= 12145 12131
= 12141 1
+ 69 11567
* 112 6205
+ 934 12149
= 12150 1
+ 1307 11567
+ 9739 12149
= 12153 11124
= 12149 1
* 1307 112
spec 11198 112 11199
* 934 127
= 12158 4440
refl 11577
law 12160
subst 12159 69 1307 11333 12161
= 1 12158
spec 11475 112 11476
subst 12163 11577 11567 12164 12161
subst 12155 11577 12156 12162 12165
subst 12155 12156 11432 12157 12166
refl 12152
law 12168
subst 12154 11567 11432 12167 12169
+ 1 12149
= 12150 12171
refl 12148
law 12173
subst 12172 69 1307 11333 12174
subst 12151 12152 12098 12170 12175
* 112 25
+ 934 882
= 12177 12178
spec 9954 5 9955
spec 12179 355 12180
subst 12147 12148 12098 12176 12181
refl 12144
law 12183
subst 12146 12138 12098 12182 12184
+ 1 12141
= 12142 12186
= 12140 1
+ 218 11235
* 51 6205
+ 6370 12190
= 12191 1
+ 5 11235
+ 17 12190
= 12194 25
spec 56 355 1671
refl 12193
law 12197
subst 12195 11235 355 12196 12198
+ 1 12190
= 12191 12200
refl 12189
law 12202
subst 12201 218 5 10528 12203
subst 12192 12193 12093 12199 12204
spec 10535 355 10541
subst 12188 12189 12093 12205 12206
refl 12139
law 12208
subst 12187 12137 12093 12207 12209
subst 12143 12144 12099 12185 12210
spec 12075 12093 12076
subst 12097 12139 12099 12211 12212
subst 12097 12099 11935 12136 12213
* 4506 2621
* 4508 11770
= 12216 10614
= 11770 1
* 4508 5
* 4564 17
= 12220 1
+ 218 148
+ 6370 146
= 12223 1
+ 5 148
+ 17 146
= 12226 25
refl 12225
law 12228
subst 12227 148 355 10469 12229
+ 1 146
= 12223 12231
refl 12222
law 12233
subst 12232 218 5 10528 12234
subst 12224 12225 12093 12230 12235
spec 10634 5 10635
subst 12221 12222 12093 12236 12237
= 11770 5151
refl 2621
law 12240
subst 12239 329 4508 10115 12241
subst 12218 12219 12093 12238 12242
refl 12215
law 12244
subst 12217 2621 12093 12243 12245
* 1 11770
= 11922 12247
refl 11916
law 12249
subst 12248 168 4506 4554 12250
subst 11924 12215 12094 12246 12251
subst 11924 12094 11935 12214 12252
subst 11924 11935 11926 12092 12253
subst 11924 11926 6470 11932 12254
subst 11923 11916 6470 12255 12250
* 8047 1
= 12257 11796
= 1 11919
= 11919 1
* 395 329
* 12261 6470
* 309 420
* 12263 8047
* 1 8047
= 12264 12265
* 309 1
= 12267 4326
spec 66 395 1671
spec 12268 329 12269
refl 12262
law 12271
subst 12266 12261 6470 12270 12272
= 1 12264
* 12263 1
* 309 600
= 12275 12276
* 400 5
* 12278 1
* 400 59
= 12279 12280
all 12281
spec 86 395 1671
spec 12282 329 12283
spec 12277 6470 12284
subst 12274 12262 11917 12285 12272
subst 12260 12262 11737 12273 12286
refl 11917
law 12288
subst 12259 11917 11737 12287 12289
refl 11738
law 12291
subst 12258 11737 11917 12290 12292
subst 11921 6470 11916 12256 12293
* 11770 1
* 7034 12295
* 11922 12267
= 12296 12297
* 7080 59
* 400 1
* 421 12300
= 12299 12301
all 12302
* 531 17
* 12304 59
* 532 70
= 12305 12306
all 12307
all 12308
spec 940 168 1671
spec 12309 395 12310
spec 12303 2621 12311
spec 12298 11779 12312
subst 11915 11918 11738 12294 12313
refl 11800
law 12315
subst 11914 11800 11738 12314 12316
refl 11794
law 12318
subst 11913 11738 11800 12317 12319
subst 11799 11802 11785 11911 12320
+ 11791 1
= 11792 12322
refl 11790
law 12324
subst 12323 11736 11739 1671 12325
subst 11793 11794 11785 12321 12326
+ 11772 1
* 8048 12328
+ 11791 11889
= 12329 12330
* 11760 8
+ 11761 11895
= 12332 12333
all 12334
spec 74 6471 1671
spec 12335 11780 12336
spec 12331 1 12337
subst 11788 11790 11785 12327 12338
mp 11786 11787 12339
intro 12340
mp 11778 11782 12341
intro 12342
mp 11769 1671 12343
intro 12344
gen 12345
mp 11742 11758 12346
intro 12347
dne 12348
mp 11735 1671 12349
intro 12350
gen 12351
mp 11635 11726 12352
intro 12353
dne 12354
mp 11632 1671 12355
intro 12356
gen 12357
mp 291 1671 12358
intro 12359
dne 12360
intro 12361
intro 12362
intro 12363
intro 12364
gen 12365
gen 12366
gen 12367
gen 12368
mp 978 11622 12369
intro 12370
* 4138 69
= 12372 1
* 112 83
* 112 69
* 127 12375
= 12376 1
* 112 10053
* 146 148
= 1 12379
spec 11994 70 11995
refl 936
law 12382
subst 12380 936 12378 12381 12383
= 12376 3631
= 12375 1
* 17 148
= 1 12387
= 12387 1
= 12387 70
refl 10053
law 12391
subst 12390 70 5151 11184 12392
subst 12389 11565 11428 11586 12393
subst 12388 10053 11428 12394 12392
* 17 64
= 11964 1
* 1 69
= 11973 59
refl 12398
law 12400
subst 12399 69 1307 11333 12401
* 5151 5
spec 11176 5 11177
* 70 5
= 11985 5151
refl 12405
law 12407
subst 12406 70 5151 11184 12408
= 1 11985
spec 11159 5 11189
subst 12410 12405 12396 12411 12408
subst 12397 12405 12403 12409 12412
subst 12397 12403 12398 12404 12413
subst 12397 12398 11428 12402 12414
= 12375 882
refl 83
law 12417
subst 12416 59 64 11152 12418
subst 12386 12396 11428 12415 12419
subst 12386 11428 10053 12395 12420
refl 12374
law 12422
subst 12385 83 10053 12421 12423
subst 12377 12378 936 12384 12424
spec 10449 59 10450
subst 12373 12374 936 12425 12426
gen 12427
gen 12428
gen 12429
gen 12430
mp 941 12371 12431
intro 12432
spec 923 1 1671
mp 308 12434 1671
* 168 1
* 17 11058
s 12437
= 12436 12438
imp 12439 89
all 12440
imp 12441 89
s 59
* 6 12443
= 12444 927
spec 12440 12443 1671
s 64
* 193 12447
* 1 1
* 1 12449
s 12450
= 12448 12451
* 6 5
s 12453
* 5494 12454
= 12455 1
+ 12449 12450
+ 12449 12457
+ 12449 12458
+ 1 12459
+ 1 12460
+ 1 12461
+ 51 12462
+ 51 12463
* 193 193
* 193 12465
s 12466
* 6 6
* 6 12468
s 12469
= 1 12470
= 12470 1
+ 12463 51
+ 925 926
+ 925 12474
+ 925 12475
+ 5 12476
+ 5 12477
+ 5 12478
+ 51 12479
+ 12480 51
= 12481 1
+ 12462 51
+ 51 12483
+ 12479 51
+ 51 12485
= 12486 304
= 12485 1
+ 51 12461
+ 1 12489
spec 10571 12461 10573
+ 12461 51
+ 1 12492
+ 12478 51
+ 5 12494
= 12495 8
= 12494 1
+ 51 12460
+ 1 12498
spec 10571 12460 10573
+ 12460 51
+ 1 12501
+ 12477 51
+ 5 12503
= 12504 8
= 12503 1
+ 51 12459
+ 1 12507
spec 10571 12459 10573
+ 12459 51
+ 1 12510
+ 12476 51
+ 5 12512
= 12513 8
= 12512 1
+ 51 12458
+ 12449 12516
+ 925 304
+ 925 1
+ 51 12519
= 12518 12520
+ 11058 8
+ 11058 1
+ 5 12523
= 12522 12524
all 12525
spec 34 12449 1671
spec 12526 51 12527
spec 12521 12458 12528
+ 12458 51
+ 12449 12530
+ 12475 51
+ 925 12532
= 12533 12519
= 12532 1
+ 51 12457
+ 12449 12536
spec 12521 12457 12528
+ 12457 51
+ 12449 12539
+ 12474 51
+ 925 12541
= 12542 12519
= 12541 1
+ 51 12450
+ 12449 12545
spec 12521 12450 12528
+ 12450 51
+ 12449 12548
+ 926 51
+ 925 12550
= 12551 12519
+ 926 1
+ 1 926
= 12553 12554
spec 15 12450 1671
spec 12555 51 12556
refl 12549
law 12558
subst 12552 12548 12545 12557 12559
+ 12474 1
+ 925 12553
= 12561 12562
+ 11058 5
+ 12564 1
= 12565 12522
all 12566
spec 23 12449 1671
spec 12567 12450 12568
spec 12563 51 12569
subst 12544 12549 12546 12560 12570
subst 12544 12546 12536 12547 12571
refl 12540
law 12573
subst 12543 12539 12536 12572 12574
+ 12475 1
+ 925 12561
= 12576 12577
spec 12567 12457 12568
spec 12578 51 12579
subst 12535 12540 12537 12575 12580
subst 12535 12537 12516 12538 12581
refl 12531
law 12583
subst 12534 12530 12516 12582 12584
+ 12476 1
+ 925 12576
= 12586 12587
spec 12567 12458 12568
spec 12588 51 12589
subst 12515 12531 12517 12585 12590
subst 12515 12517 12507 12529 12591
refl 12511
law 12593
subst 12514 12510 12507 12592 12594
+ 12477 1
+ 5 12586
= 12596 12597
spec 22 12459 9067
spec 12598 51 12599
subst 12506 12511 12508 12595 12600
subst 12506 12508 12498 12509 12601
refl 12502
law 12603
subst 12505 12501 12498 12602 12604
+ 12478 1
+ 5 12596
= 12606 12607
spec 22 12460 9067
spec 12608 51 12609
subst 12497 12502 12499 12605 12610
subst 12497 12499 12489 12500 12611
refl 12493
law 12613
subst 12496 12492 12489 12612 12614
+ 12479 1
+ 5 12606
= 12616 12617
spec 22 12461 9067
spec 12618 51 12619
subst 12488 12493 12490 12615 12620
subst 12488 12490 12463 12491 12621
refl 12484
law 12623
subst 12487 12483 12463 12622 12624
+ 12480 1
+ 51 12616
= 12626 12627
spec 11107 12462 11108
spec 12628 51 12629
subst 12482 12484 12464 12625 12630
s 12463
= 1 12481
+ 12463 0
s 12634
+ 12480 0
s 12636
= 12637 193
add0 12463
law 12639
refl 12635
law 12641
subst 12638 12634 12463 12640 12642
addS 12463 0
law 12644
subst 12482 12635 12632 12643 12645
refl 12473
law 12647
subst 12633 12473 12632 12646 12648
= 12470 193
= 12469 1
+ 1 12449
+ 1 12652
+ 51 12653
* 304 12654
+ 5 925
+ 5 12656
+ 51 12657
* 9283 12658
= 12659 1
+ 1 12458
+ 12654 12661
+ 5 12475
+ 12658 12663
= 12664 1
+ 12653 12661
+ 51 12666
+ 12657 12663
+ 51 12668
= 12669 304
= 12668 1
+ 12652 12661
+ 1 12672
+ 12656 12663
+ 5 12674
= 12675 8
= 12674 1
+ 12449 12661
+ 1 12678
+ 925 12663
+ 5 12680
= 12681 8
+ 925 8
+ 5 12519
= 12683 12684
spec 12526 1 12527
spec 12685 12458 12686
refl 12679
law 12688
subst 12682 12678 12460 12687 12689
+ 12656 1
= 12691 12684
spec 22 12449 9067
spec 12692 12661 12693
subst 12677 12679 12461 12690 12694
refl 12673
law 12696
subst 12676 12672 12461 12695 12697
+ 12657 1
+ 5 12691
= 12699 12700
spec 22 12652 9067
spec 12701 12661 12702
subst 12671 12673 12462 12698 12703
refl 12667
law 12705
subst 12670 12666 12462 12704 12706
+ 12658 1
+ 51 12699
= 12708 12709
spec 11107 12653 11108
spec 12710 12661 12711
subst 12665 12667 12463 12707 12712
* 51 12654
* 1 12654
+ 12714 12715
* 51 12658
* 5 12658
+ 12717 12718
= 12719 1
+ 12654 12715
+ 12658 12718
= 12722 12708
= 12718 1
* 1 12653
+ 52 12725
* 5 12657
+ 9119 12727
= 12728 1
+ 1 12725
+ 5 12727
= 12731 8
= 12727 1
* 1 12652
+ 12449 12734
* 5 12656
+ 925 12736
= 12737 12519
* 5 8
+ 925 59
= 12739 12740
spec 73 1 9172
spec 12741 12449 12742
refl 12735
law 12744
subst 12738 12734 12457 12743 12745
spec 12741 12652 12742
subst 12733 12735 12458 12746 12747
refl 12730
law 12749
subst 12732 12725 12458 12748 12750
+ 1 12727
= 12728 12752
refl 12726
law 12754
subst 12753 52 1 9180 12755
subst 12729 12730 12661 12751 12756
spec 9187 12653 9188
subst 12724 12726 12661 12757 12758
refl 12721
law 12760
subst 12723 12715 12661 12759 12761
+ 1 12718
= 12719 12763
= 12717 1
* 51 12653
+ 11232 12766
* 51 12657
+ 11232 12768
= 12769 1
+ 51 12766
+ 51 12768
= 12772 304
= 12768 1
* 51 12652
+ 55 12775
* 51 12656
+ 218 12777
= 12778 1
+ 1 12775
+ 5 12777
= 12781 8
= 12777 1
* 51 12449
+ 55 12784
* 51 925
+ 218 12786
= 12787 1
+ 1 12784
+ 5 12786
= 12790 8
spec 56 12449 1671
refl 12789
law 12793
subst 12791 12784 12449 12792 12794
+ 1 12786
= 12787 12796
refl 12785
law 12798
subst 12797 55 1 9669 12799
subst 12788 12789 12652 12795 12800
spec 10539 1 10540
spec 10538 12449 12802
subst 12783 12785 12652 12801 12803
refl 12780
law 12805
subst 12782 12775 12652 12804 12806
+ 1 12777
= 12778 12808
refl 12776
law 12810
subst 12809 55 1 9669 12811
subst 12779 12780 12653 12807 12812
spec 10538 12652 12802
subst 12774 12776 12653 12813 12814
refl 12771
law 12816
subst 12773 12766 12653 12815 12817
+ 1 12768
= 12769 12819
refl 12767
law 12821
subst 12820 11232 51 11247 12822
subst 12770 12771 12654 12818 12823
spec 11254 12653 11255
subst 12765 12767 12654 12824 12825
refl 12716
law 12827
subst 12764 12714 12654 12826 12828
subst 12720 12721 12662 12762 12829
spec 9287 1 9288
spec 9286 12654 12831
subst 12660 12716 12662 12830 12832
subst 12660 12662 12463 12713 12833
* 304 12465
* 9283 12468
= 12836 9284
= 12468 1
* 304 304
* 9283 9283
= 12840 1
+ 304 12652
spec 11106 12652 11692
* 1 304
+ 11252 12844
* 51 9283
* 5 9283
+ 12846 12847
= 12848 1
+ 304 12844
+ 9283 12847
= 12851 11105
= 12847 1
+ 52 12449
+ 9119 925
+ 1 925
= 12855 12856
refl 12854
law 12858
subst 12857 52 1 9180 12859
spec 9187 1 9188
subst 12853 12854 12652 12860 12861
refl 12850
law 12863
subst 12852 12844 12652 12862 12864
+ 1 12847
= 12848 12866
= 12846 1
+ 11232 218
= 12869 1
+ 51 55
+ 51 218
= 12872 304
refl 12871
law 12874
subst 12873 55 1 9669 12875
+ 1 218
= 12869 12877
refl 11253
law 12879
subst 12878 11232 51 11247 12880
subst 12870 12871 304 12876 12881
spec 11254 1 11255
subst 12868 11253 304 12882 12883
refl 12845
law 12885
subst 12867 11252 304 12884 12886
subst 12849 12850 12842 12865 12887
spec 9286 304 12831
subst 12841 12845 12842 12888 12889
subst 12841 12842 12654 12843 12890
* 304 193
* 9283 6
= 12893 9284
refl 12892
law 12895
subst 12894 193 304 11715 12896
* 1 6
= 12468 12898
refl 12465
law 12900
subst 12899 193 304 11715 12901
subst 12838 12892 12839 12897 12902
subst 12838 12839 12654 12891 12903
refl 12835
law 12905
subst 12837 12465 12654 12904 12906
* 1 12468
= 12469 12908
refl 12466
law 12910
subst 12909 193 304 11715 12911
subst 12651 12835 12655 12907 12912
subst 12651 12655 12463 12834 12913
refl 12467
law 12915
subst 12650 12466 12463 12914 12916
subst 12472 12632 12473 12649 12917
subst 12472 12473 12464 12631 12918
subst 12471 12467 12464 12919 12916
+ 51 304
+ 51 12652
* 12921 12922
+ 51 9283
+ 51 12656
* 12924 12925
= 12926 1
+ 1 12661
+ 51 12928
+ 12922 12929
+ 5 12663
+ 51 12931
+ 12925 12932
= 12933 1
+ 12652 12929
+ 51 12935
+ 12656 12932
+ 51 12937
= 12938 304
= 12937 1
+ 12449 12929
+ 1 12941
+ 925 12932
+ 5 12943
= 12944 8
= 12943 1
+ 12449 12928
+ 51 12947
+ 925 12931
+ 51 12949
= 12950 304
= 12949 1
spec 12685 12661 12686
subst 12952 12679 12461 12690 12953
refl 12948
law 12955
subst 12951 12947 12461 12954 12956
spec 12521 12928 12528
subst 12946 12948 12489 12957 12958
refl 12942
law 12960
subst 12945 12941 12489 12959 12961
spec 12692 12929 12693
subst 12940 12942 12490 12962 12963
subst 12940 12490 12463 12491 12964
refl 12936
law 12966
subst 12939 12935 12463 12965 12967
+ 12925 1
+ 51 12691
= 12969 12970
spec 11107 12652 11108
spec 12971 12929 12972
subst 12934 12936 12464 12968 12973
* 51 12922
* 304 12922
+ 12975 12976
* 51 12925
* 9283 12925
+ 12978 12979
= 12980 1
+ 12922 12976
+ 12925 12979
= 12983 12969
= 12979 1
+ 1 12457
+ 12922 12986
+ 5 12474
+ 12925 12988
= 12989 1
+ 12652 12986
+ 51 12991
+ 12656 12988
+ 51 12993
= 12994 304
= 12993 1
+ 12449 12986
+ 1 12997
+ 925 12988
+ 5 12999
= 13000 8
spec 12685 12457 12686
refl 12998
law 13003
subst 13001 12997 12661 13002 13004
spec 12692 12986 12693
subst 12996 12998 12928 13005 13006
refl 12992
law 13008
subst 12995 12991 12928 13007 13009
spec 12971 12986 12972
subst 12990 12992 12929 13010 13011
* 1 12922
+ 12975 13013
* 5 12925
+ 12978 13015
= 13016 1
+ 12922 13013
+ 12925 13015
= 13019 12969
= 13015 1
+ 52 12734
+ 9119 12736
= 13023 1
+ 1 12734
+ 5 12736
= 13026 8
refl 13025
law 13028
subst 13027 12734 12457 12743 13029
+ 1 12736
= 13023 13031
refl 13022
law 13033
subst 13032 52 1 9180 13034
subst 13024 13025 12986 13030 13035
spec 9187 12652 9188
subst 13021 13022 12986 13036 13037
refl 13018
law 13039
subst 13020 13013 12986 13038 13040
+ 1 13015
= 13016 13042
= 12978 1
+ 11232 12775
+ 11232 12777
= 13046 1
+ 51 12775
+ 51 12777
= 13049 304
refl 13048
law 13051
subst 13050 12775 12652 12804 13052
= 13046 12808
refl 13045
law 13055
subst 13054 11232 51 11247 13056
subst 13047 13048 12922 13053 13057
spec 11254 12652 11255
subst 13044 13045 12922 13058 13059
refl 13014
law 13061
subst 13043 12975 12922 13060 13062
subst 13017 13018 12987 13041 13063
spec 9286 12922 12831
subst 12985 13014 12987 13064 13065
subst 12985 12987 12929 13012 13066
refl 12982
law 13068
subst 12984 12976 12929 13067 13069
+ 1 12979
= 12980 13071
refl 12977
law 13073
subst 13072 12975 12922 13060 13074
subst 12981 12982 12930 13070 13075
* 12924 1
+ 55 9284
= 13077 13078
spec 9287 304 9288
spec 13079 12922 13080
subst 12927 12977 12930 13076 13081
subst 12927 12930 12464 12974 13082
* 193 1
s 13084
* 12921 13085
* 12924 12454
= 13087 13077
= 12454 1
+ 12652 51
+ 12656 51
= 13091 1
+ 51 12449
+ 1 13093
spec 10571 12449 10573
+ 12449 51
+ 1 13096
+ 925 51
+ 5 13098
= 13099 8
= 12519 12856
spec 15 12449 1671
spec 13101 51 13102
refl 13097
law 13104
subst 13100 13096 13093 13103 13105
spec 12692 51 12693
subst 13092 13097 13094 13106 13107
subst 13092 13094 12922 13095 13108
s 12652
= 1 13091
+ 12652 0
s 13112
+ 12656 0
s 13114
= 13115 193
add0 12652
law 13117
refl 13113
law 13119
subst 13116 13112 12652 13118 13120
addS 12652 0
law 13122
subst 13092 13113 13110 13121 13123
refl 13090
law 13125
subst 13111 13090 13110 13124 13126
= 12454 193
= 12453 1
* 304 1
* 9283 5
= 13131 1
+ 55 12449
+ 218 925
= 13134 12856
refl 13133
law 13136
subst 13135 55 1 9669 13137
spec 9286 1 12831
subst 13132 13133 12652 13138 13139
= 12453 64
refl 13084
law 13142
subst 13141 193 304 11715 13143
subst 13129 13130 12652 13140 13144
refl 13085
law 13146
subst 13128 13084 12652 13145 13147
subst 13089 13110 13090 13127 13148
subst 13089 13090 12922 13109 13149
refl 13086
law 13151
subst 13088 13085 12922 13150 13152
* 1 12454
= 12455 13154
s 193
= 5494 1
+ 304 51
+ 9283 51
= 13159 1
+ 51 11696
+ 51 11667
= 13162 304
refl 13161
law 13164
subst 13163 11696 304 11698 13165
spec 11106 51 11692
subst 13160 13161 12921 13166 13167
s 304
= 1 13159
+ 304 0
s 13171
+ 9283 0
s 13173
= 13174 193
add0 304
law 13176
refl 13172
law 13178
subst 13175 13171 304 13177 13179
addS 304 0
law 13181
subst 13160 13172 13169 13180 13182
refl 13158
law 13184
subst 13170 13158 13169 13183 13185
= 5494 193
refl 13156
law 13188
subst 13187 193 304 11715 13189
subst 13157 13169 13158 13186 13190
subst 13157 13158 12921 13168 13191
* 13156 13085
refl 13193
law 13194
subst 13155 13156 12921 13192 13195
subst 12456 13086 12923 13153 13196
subst 12456 12923 12464 13083 13197
subst 12456 12464 12467 12920 13198
subst 12452 193 5 5352 13199
mp 12445 12446 13200
intro 13201
mp 12442 1671 13202
intro 13203
gen 13204
mp 196 12435 13205
intro 13206
dne 13207
intro 13208
gen 13209
mp 933 12433 13210
intro 13211
mp 308 3602 1671
mp 2307 13213 3609
intro 13214
mp 192 5310 13215
intro 13216
gen 13217
mp 924 13212 13218
intro 13219
imp 1263 908
imp 308 13221
all 13222
imp 13223 912
imp 13224 89
imp 13225 89
imp 308 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 920 13231
all 13232
imp 1306 908
imp 308 13234
all 13235
imp 13236 200
imp 13237 89
imp 13238 89
imp 308 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
ind 920
= 59 168
imp 13246 89
all 13247
imp 13248 89
imp 1306 13249
imp 308 13250
all 13251
imp 102 89
imp 13252 13253
imp 13254 89
imp 13255 89
imp 483 13256
imp 13257 89
spec 13242 193 1671
mp 483 1671 11637
spec 2952 0 3116
mp 308 13261 1671
mp 1306 13262 1671
mp 1302 5470 13263
intro 13264
dne 13265
intro 13266
intro 13267
gen 13268
mp 13252 1671 13269
mp 102 13270 8419
intro 13271
mp 13255 13260 13272
intro 13273
mp 13258 13259 13274
intro 13275
mp 13244 13245 13276
imp 5639 908
imp 308 13278
all 13279
imp 13280 5379
imp 13281 89
imp 13282 89
imp 308 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
* 5 168
= 304 13289
imp 13290 89
all 13291
imp 13292 89
* 17 329
= 59 13294
imp 13295 89
all 13296
imp 13297 89
imp 1263 13298
imp 308 13299
all 13300
= 113 13289
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13301 13306
imp 13307 89
imp 13308 89
imp 13293 13309
imp 13310 89
spec 13286 12898 1671
spec 816 1 1671
spec 815 6 13313
mp 308 13314 1671
mp 1259 13315 5673
mp 13293 1671 13316
= 1 168
imp 13318 89
= 70 112
imp 13320 89
all 13321
imp 13322 89
= 70 148
imp 13324 89
all 13325
imp 13326 89
imp 13323 13327
spec 893 1 1671
spec 892 5 13329
spec 13328 168 13330
imp 562 993
imp 308 13332
spec 13333 1 1671
mp 308 13334 1671
spec 895 17 10940
spec 209 168 10938
mp 1263 13337 1671
mp 13319 13338 1671
mp 628 13336 13339
mp 451 13335 13340
mp 908 13331 13341
mp 13298 1671 13342
intro 13343
= 64 13289
spec 13296 5 1671
= 5151 13294
subst 2586 1 168 1671 2704
* 1 329
= 616 13349
spec 66 168 1671
spec 13350 5 13351
subst 13347 168 1 13348 13352
mp 13345 13346 13353
intro 13354
mp 13298 1671 13355
intro 13356
mp 13319 13344 13357
intro 13358
dne 13359
intro 13360
intro 13361
gen 13362
mp 13301 1671 13363
= 8 13289
imp 13365 89
all 13366
imp 13367 89
spec 5257 1 5258
spec 2764 12898 13369
mp 121 13370 1671
spec 903 1 1671
spec 902 6 13372
mp 1259 13373 5673
mp 13368 13371 13374
mp 13305 13364 13375
intro 13376
mp 13308 13317 13377
intro 13378
mp 13311 13312 13379
intro 13380
intro 13381
mp 121 1671 1671
intro 13383
intro 13384
mp 913 1671 13385
intro 13386
dne 13387
mp 121 13382 13388
intro 13389
mp 911 1671 1671
intro 13391
intro 13392
mp 913 1671 13393
intro 13394
dne 13395
mp 911 13390 13396
intro 13397
mp 914 1671 1671
intro 13399
intro 13400
mp 916 1671 13401
intro 13402
dne 13403
mp 914 13398 13404
intro 13405
mp 916 1671 7736
intro 13407
dne 13408
mp 308 13406 13409
intro 13410
mp 917 13411 1671
mp 13288 1671 13412
intro 13413
gen 13414
mp 919 1671 13415
intro 13416
dne 13417
intro 13418
gen 13419
mp 13233 13277 13420
gen 13421
mp 922 13220 13422
intro 13423
+ 9122 1
= 13425 69
imp 13426 89
all 13427
imp 13428 89
= 25 9122
imp 13430 89
all 13431
imp 13432 89
= 113 9941
imp 13434 89
all 13435
imp 13436 89
+ 9941 1
= 13438 5
imp 13439 89
all 13440
imp 13441 89
imp 13442 121
imp 13437 13443
spec 2765 9119 2766
spec 13444 59 13445
= 5 9119
imp 4872 121
spec 110 5 1671
spec 13448 9119 13449
= 1 9122
refl 9119
law 13452
subst 13451 9119 5 4217 13453
mp 13447 13450 13454
mp 13433 13446 13455
= 13438 148
imp 13457 89
all 13458
imp 13459 89
imp 308 13460
imp 10755 13461
= 147 3706
imp 13463 89
all 13464
imp 13465 89
imp 108 13466
imp 8638 13467
all 13468
= 1501 112
imp 13470 89
all 13471
imp 13472 89
* 252 17
+ 13474 1
= 13475 148
imp 13476 89
all 13477
imp 13478 89
imp 108 13479
imp 13473 13480
all 13481
all 13482
spec 157 5 1671
spec 13483 5 13484
spec 13469 51 13485
spec 13462 1 13486
mp 7767 13487 7769
mp 308 13488 1671
mp 13429 13456 13489
intro 13490
gen 13491
gen 13492
mp 904 13424 13493
intro 13494
+ 4534 1
= 13496 11667
imp 13497 89
all 13498
imp 13499 89
= 4589 18
imp 13501 89
all 13502
imp 13503 89
imp 13504 2762
all 13505
spec 166 5 1671
spec 13506 1 13507
spec 164 51 13508
= 169 11667
imp 13510 89
all 13511
imp 13512 89
= 13496 168
imp 13514 89
all 13515
imp 13516 89
+ 4539 1
= 13518 329
imp 13519 89
all 13520
imp 13521 89
= 13518 5
imp 13523 89
all 13524
imp 13525 89
imp 2181 13526
imp 13522 13527
+ 4576 1
= 13529 17
imp 13530 89
all 13531
imp 13532 89
= 13529 5
imp 13534 89
all 13535
imp 13536 89
imp 108 13537
imp 13533 13538
all 13539
spec 125 11667 1671
spec 13540 6 13541
spec 13528 11696 13542
= 11667 6
imp 11670 13526
spec 110 11667 1671
spec 13545 6 13546
refl 6
law 13548
subst 13318 6 9283 11685 13549
subst 11670 9283 6 13550 11668
mp 13544 13547 13551
mp 13517 13543 13552
= 7 11667
imp 13554 89
all 13555
imp 13556 89
= 330 168
imp 13558 89
all 13559
imp 13560 89
imp 186 2181
imp 13561 13562
spec 7822 193 7823
spec 13563 11696 13564
mp 173 13565 1671
= 193 11696
imp 11695 186
spec 110 193 1671
spec 13568 11696 13569
subst 11699 11696 304 11698 11713
subst 11695 304 11696 13571 11715
mp 13567 13570 13572
mp 13557 13566 13573
mp 13513 13553 13574
mp 13500 13509 13575
intro 13576
gen 13577
gen 13578
mp 897 13495 13579
intro 13580
= 3631 934
imp 13582 89
all 13583
imp 13584 89
* 112 64
= 13586 69
spec 13583 64 1671
* 127 1307
= 13589 1
* 882 5
* 3706 17
= 13592 5151
refl 13591
law 13594
subst 13593 882 17 1671 13595
= 1 13592
spec 4450 5 4457
subst 13597 13591 13586 13598 13595
subst 13590 13591 69 13596 13599
mp 13587 13588 13600
intro 13601
mp 13585 1671 13602
intro 13603
gen 13604
mp 885 1671 13605
intro 13606
dne 13607
intro 13608
gen 13609
gen 13610
gen 13611
mp 894 13581 13612
intro 13613
= 7 355
imp 13615 89
all 13616
imp 13617 89
imp 503 505
imp 393 505
imp 2166 1653
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 387 13625
imp 495 13626
imp 13627 89
imp 13620 13628
imp 13629 89
imp 13630 89
imp 13619 13631
imp 13632 89
imp 859 13633
imp 204 13634
imp 797 13635
imp 387 13636
imp 495 13637
imp 1649 2209
imp 451 13639
imp 1394 13640
imp 499 13641
imp 1500 13642
all 13643
= 563 310
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 562 13649
imp 13650 89
imp 13651 89
imp 1797 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 499 13657
imp 1720 13658
imp 13659 89
imp 506 13660
imp 13661 89
imp 13662 89
imp 1782 13663
imp 13664 89
imp 5331 13665
imp 451 13666
imp 1687 13667
imp 499 13668
imp 1720 13669
all 13670
all 13671
spec 592 17 1671
spec 13672 1 13673
spec 13644 5 13674
spec 13638 1 13675
mp 383 13676 1671
imp 797 308
imp 1394 308
all 13679
spec 835 17 1671
spec 2950 17 2955
mp 2948 13682 2957
mp 383 13683 1671
mp 499 13681 13684
spec 13680 5 13685
spec 13678 1 13686
mp 831 13687 1671
mp 308 13677 13688
mp 831 13689 1671
mp 92 13690 10672
+ 219 1
= 13692 355
imp 13693 89
all 13694
imp 13695 89
= 7 219
imp 13697 89
all 13698
imp 13699 89
= 169 6371
imp 13701 89
all 13702
imp 13703 89
+ 6371 1
= 13705 5
imp 13706 89
all 13707
imp 13708 89
imp 13709 186
imp 13704 13710
s 55
spec 10711 13712 10712
spec 13711 5151 13713
= 193 13712
spec 13568 13712 13569
= 1 219
= 219 1
= 219 193
refl 13712
law 13720
subst 13719 55 1 9669 13721
subst 13718 193 11696 11714 13722
subst 13718 11696 304 11698 13723
subst 13717 13712 304 13724 13721
subst 11695 304 13712 13725 11715
mp 13715 13716 13726
mp 13700 13714 13727
= 5228 355
imp 13729 89
all 13730
imp 13731 89
= 13692 148
imp 13733 89
all 13734
imp 13735 89
= 13705 146
imp 13737 89
all 13738
imp 13739 89
imp 5244 13709
imp 13740 13741
+ 6333 1
= 13743 17
imp 13744 89
all 13745
imp 13746 89
= 13743 5
imp 13748 89
all 13749
imp 13750 89
imp 108 13751
imp 13747 13752
all 13753
spec 125 13712 1671
spec 13754 70 13755
spec 13742 5151 13756
= 13705 3706
imp 13758 89
all 13759
imp 13760 89
imp 108 13761
imp 387 13762
imp 495 13763
= 13705 4451
imp 13765 89
all 13766
imp 13767 89
imp 108 13768
imp 387 13769
imp 1500 13770
all 13771
= 13705 148
imp 13773 89
all 13774
imp 13775 89
imp 108 13776
imp 387 13777
imp 383 13778
all 13779
all 13780
spec 852 51 1671
spec 13781 17 13782
spec 13772 1 13783
spec 13764 1 13784
mp 383 13785 1671
mp 308 13786 13688
mp 92 13787 10672
mp 13736 13757 13788
spec 5277 5151 5278
mp 11150 13790 11184
mp 13732 13789 13791
mp 13696 13728 13792
mp 13618 13691 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
mp 881 13614 13799
intro 13800
+ 11770 1
= 13802 148
imp 13803 89
all 13804
imp 13805 89
= 842 11770
imp 13807 89
all 13808
imp 13809 89
= 1405 7423
imp 13811 89
all 13812
imp 13813 89
+ 7423 1
= 13815 5
imp 13816 89
all 13817
imp 13818 89
= 1405 5
imp 13820 89
all 13821
imp 13822 89
imp 13819 13823
imp 13814 13824
= 4350 17
imp 13826 89
all 13827
imp 13828 89
= 4350 5
imp 13830 89
all 13831
imp 13832 89
imp 108 13833
imp 13829 13834
all 13835
spec 125 11052 1671
spec 13836 2621 13837
spec 13825 70 13838
+ 146 51
+ 13840 1
= 13841 11770
imp 13842 89
all 13843
imp 13844 89
= 842 13840
imp 13846 89
all 13847
imp 13848 89
+ 1403 51
= 1405 13850
imp 13851 89
all 13852
imp 13853 89
+ 13850 1
= 13855 5
imp 13856 89
all 13857
imp 13858 89
imp 13859 13823
imp 13854 13860
+ 148 51
spec 13836 13862 13837
spec 13861 2621 13863
= 11052 13862
= 841 1
imp 13866 13823
spec 110 11052 1671
spec 13867 13862 13868
= 1 13840
= 13840 1
spec 11961 51 11962
= 13840 11696
refl 13862
law 13874
subst 13873 148 355 10469 13875
subst 13871 11279 11072 13872 13876
subst 13870 13862 11072 13877 13875
s 355
+ 6205 51
= 1 13880
= 13880 1
+ 6205 0
s 13883
= 13884 193
add0 355
law 13886
refl 11285
law 13888
subst 13885 11284 355 13887 13889
addS 355 0
law 13891
subst 13882 11285 13879 13890 13892
refl 11279
law 13894
subst 13881 11279 13879 13893 13895
= 841 193
refl 11052
law 13898
subst 13897 148 355 10469 13899
subst 13866 13879 11279 13896 13900
subst 13866 11279 11072 13872 13901
subst 13866 11072 13862 13878 13902
mp 13865 13869 13903
mp 13849 13864 13904
+ 146 17
+ 13906 1
= 13907 11770
imp 13908 89
all 13909
imp 13910 89
= 13841 13906
imp 13912 89
all 13913
imp 13914 89
+ 1403 112
= 13855 13916
imp 13917 89
all 13918
imp 13919 89
+ 13916 1
= 13921 5
imp 13922 89
all 13923
imp 13924 89
imp 13925 13859
imp 13920 13926
+ 4348 51
+ 13928 1
= 13929 17
imp 13930 89
all 13931
imp 13932 89
= 13929 5
imp 13934 89
all 13935
imp 13936 89
imp 108 13937
imp 13933 13938
all 13939
+ 148 5
spec 125 13862 1671
spec 13940 13941 13942
spec 13927 2621 13943
= 147 146
imp 13945 89
all 13946
imp 13947 89
+ 1403 1
= 13949 1403
imp 13950 89
all 13951
imp 13952 89
+ 1403 5
= 13855 13954
imp 13955 89
all 13956
imp 13957 89
imp 308 13958
imp 13953 13959
+ 4348 1
= 13961 4348
imp 13962 89
all 13963
imp 13964 89
+ 4348 17
+ 13966 1
+ 4348 5
= 13967 13968
imp 13969 89
all 13970
imp 13971 89
imp 108 13972
imp 13965 13973
all 13974
* 309 252
+ 13976 1
= 13977 112
imp 13978 89
all 13979
imp 13980 89
+ 13976 17
+ 13982 1
= 13983 135
imp 13984 89
all 13985
imp 13986 89
imp 108 13987
imp 13981 13988
all 13989
all 13990
spec 144 148 1671
spec 13991 148 13992
spec 13975 51 13993
spec 13960 5 13994
spec 92 148 1671
mp 13948 13995 13996
mp 387 13997 1671
mp 13915 13944 13998
= 13941 2621
= 13906 1
imp 14001 13925
spec 110 13941 1671
spec 14002 2621 14003
= 1 11770
subst 14005 2621 12093 12243 12241
+ 355 5
spec 11961 5 11962
= 13906 42
refl 13941
law 14010
subst 14009 148 355 10469 14011
subst 14001 14007 12093 14008 14012
subst 14001 12093 2621 14006 14013
mp 14000 14004 14014
mp 13911 13999 14015
mp 13845 13905 14016
mp 13810 13839 14017
= 13815 3706
imp 14019 89
all 14020
imp 14021 89
imp 121 14022
imp 3221 14023
* 748 17
+ 14025 1
= 14026 4451
imp 14027 89
all 14028
imp 14029 89
imp 108 14030
imp 3268 14031
all 14032
* 1826 17
+ 14034 1
= 14035 148
imp 14036 89
all 14037
imp 14038 89
imp 108 14039
imp 3313 14040
all 14041
all 14042
spec 157 329 1671
spec 14043 17 14044
spec 14033 5 14045
spec 14024 1 14046
mp 840 14047 1671
mp 108 14048 1671
mp 13806 14018 14049
intro 14050
intro 14051
intro 14052
gen 14053
gen 14054
gen 14055
gen 14056
mp 853 13801 14057
intro 14058
imp 783 308
all 14060
imp 833 14061
all 14062
imp 720 308
all 14064
ind 833
imp 354 721
spec 723 5 1671
spec 14067 1 14068
mp 720 14069 1671
subst 2586 1 51 14070 2704
spec 92 51 1671
subst 308 51 1 14071 14072
intro 14073
gen 14074
mp 14065 14066 14075
= 5 4440
imp 14077 89
imp 2166 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 4836 14083
imp 4267 89
imp 4074 14085
all 14086
spec 808 17 1671
spec 14087 5 14088
spec 14084 1 14089
mp 783 14090 1671
mp 799 1671 1671
intro 14092
intro 14093
mp 801 1671 14094
intro 14095
dne 14096
subst 4422 5 798 14097 4424
spec 815 112 13313
imp 2166 308
spec 14100 1 1671
mp 797 1671 1671
intro 14102
intro 14103
mp 801 1671 14104
intro 14105
dne 14106
mp 797 14101 14107
mp 308 14099 14108
mp 945 14109 1671
subst 308 798 5 14098 14110
mp 387 1671 14111
intro 14112
gen 14113
mp 804 14091 14114
intro 14115
dne 14116
intro 14117
gen 14118
intro 14119
gen 14120
mp 14063 14076 14121
intro 14122
gen 14123
mp 836 14059 14124
intro 14125
+ 11232 1
= 14127 69
imp 14128 89
all 14129
imp 14130 89
= 304 11232
imp 14132 89
all 14133
imp 14134 89
= 14127 5
imp 14136 89
all 14137
imp 14138 89
imp 14139 308
imp 14135 14140
spec 2953 11232 2954
spec 14141 59 14142
= 51 11232
= 51 1
imp 14145 308
spec 110 51 1671
spec 14146 11232 14147
= 1 11232
refl 11232
law 14150
subst 14149 11232 51 11247 14151
mp 14144 14148 14152
mp 14135 14143 14153
= 14127 148
imp 14155 89
all 14156
imp 14157 89
imp 308 14158
imp 499 14159
= 8653 3706
imp 14161 89
all 14162
imp 14163 89
imp 108 14164
imp 945 14165
all 14166
spec 8668 5 8669
spec 14167 51 14168
spec 14160 1 14169
mp 387 14170 1671
mp 308 14171 1671
mp 14131 14154 14172
intro 14173
intro 14174
gen 14175
gen 14176
mp 817 14126 14177
intro 14178
imp 4891 89
= 112 3175
imp 14181 89
imp 1853 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
s 12304
= 7 14188
imp 14189 89
all 14190
imp 14191 89
* 1 14188
+ 14193 5
= 112 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14192 14199
imp 14200 89
imp 14201 89
all 14202
imp 6302 89
all 14204
imp 14205 89
all 14206
spec 746 5 1671
spec 14207 1 14208
spec 744 112 14209
= 127 4303
imp 14211 89
imp 5017 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
spec 14215 1 1671
= 127 225
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 223 14223
imp 14224 89
= 395 244
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 242 14230
imp 14231 89
= 395 519
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 518 14237
imp 14238 89
imp 14232 14239
imp 1445 14240
all 14241
all 14242
= 169 1450
imp 14244 89
all 14245
imp 14246 89
+ 1455 17
= 127 14248
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 14247 14253
imp 14254 89
imp 14255 89
imp 14243 14256
imp 14257 89
imp 14258 89
imp 14225 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
spec 1851 17 1671
= 217 6371
imp 14266 89
all 14267
imp 14268 89
+ 6376 51
= 112 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14269 14275
imp 14276 89
* 256 127
s 14278
= 403 14279
imp 14280 89
all 14281
imp 14282 89
* 1 14279
+ 14284 401
= 252 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14283 14290
imp 14291 89
imp 1208 14292
imp 510 14293
all 14294
all 14295
imp 14296 14202
imp 14297 89
imp 14298 89
imp 14277 14299
imp 14300 89
spec 14262 5 1671
mp 14277 1671 1671
= 330 2423
imp 14304 89
all 14305
imp 14306 89
* 1264 252
s 14308
= 514 14309
imp 14310 89
all 14311
imp 14312 89
* 1 14309
+ 14314 512
= 395 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14313 14320
imp 14321 89
imp 7119 14322
imp 14307 14323
* 256 395
s 14325
= 1512 14326
imp 14327 89
all 14328
imp 14329 89
* 1 14326
+ 14331 1510
= 309 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14330 14337
imp 14338 89
imp 1084 14339
imp 3226 14340
all 14341
spec 14342 5 1671
spec 14324 1 14343
= 1862 1826
imp 14345 89
all 14346
imp 14347 89
imp 7355 2181
imp 7615 14349
spec 7822 395 7823
spec 14350 748 14351
mp 510 14352 1671
spec 102 395 1671
mp 14348 14353 14354
mp 4271 14344 14355
mp 1208 14356 1671
intro 14357
intro 14358
gen 14359
gen 14360
mp 14296 1671 14361
mp 14201 14362 1671
intro 14363
mp 14298 14303 14364
intro 14365
mp 14301 14302 14366
intro 14367
mp 14264 14265 14368
intro 14369
mp 1853 1671 14370
* 4275 17
s 14372
= 693 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 691
= 112 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
= 563 14373
imp 14387 89
all 14388
imp 14389 89
+ 14378 127
= 112 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
* 3190 112
s 14399
= 1557 14400
imp 14401 89
all 14402
imp 14403 89
* 1 14400
+ 14405 252
= 127 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14404 14411
imp 14412 89
= 7 14400
imp 14414 89
all 14415
imp 14416 89
+ 14405 5
= 127 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14417 14423
imp 14424 89
imp 14425 5028
imp 14413 14426
* 3233 127
s 14428
= 169 14429
imp 14430 89
all 14431
imp 14432 89
* 1 14429
+ 14434 17
= 252 14435
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 14433 14440
imp 14441 89
= 7 14429
imp 14443 89
all 14444
imp 14445 89
+ 14434 5
= 252 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14446 14452
imp 14453 89
imp 14454 104
imp 14442 14455
all 14456
imp 7119 104
imp 7107 14458
all 14459
all 14460
= 309 664
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 662 14466
imp 14467 89
= 309 676
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 675 14473
imp 14474 89
imp 14475 104
imp 14468 14476
all 14477
all 14478
all 14479
spec 689 17 1671
spec 14480 5 14481
spec 14461 420 14482
spec 14457 112 14483
spec 14427 3175 14484
mp 14398 14485 1671
= 1557 531
imp 14487 89
all 14488
imp 14489 89
= 1905 748
imp 14491 89
all 14492
imp 14493 89
* 748 112
s 14495
= 7 14496
imp 14497 89
all 14498
imp 14499 89
* 1 14496
+ 14501 5
= 127 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14500 14507
imp 14508 89
= 312 14400
imp 14510 89
all 14511
imp 14512 89
+ 14405 310
= 127 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14513 14519
imp 14520 89
imp 14509 14521
imp 14494 14522
imp 4271 14293
all 14524
spec 14525 127 1671
spec 14523 1 14526
spec 92 420 1671
mp 14490 14527 14528
mp 14201 14529 1671
mp 14386 14486 14530
mp 14181 14371 14531
intro 14532
mp 14184 14218 14533
intro 14534
mp 14217 1671 14535
intro 14536
gen 14537
mp 14203 14210 14538
intro 14539
dne 14540
intro 14541
mp 771 1671 1671
intro 14543
intro 14544
mp 773 1671 14545
intro 14546
dne 14547
mp 771 14542 14548
intro 14549
mp 755 1671 1671
intro 14551
intro 14552
mp 773 1671 14553
intro 14554
dne 14555
mp 755 14550 14556
intro 14557
mp 774 1671 1671
intro 14559
intro 14560
mp 776 1671 14561
intro 14562
dne 14563
mp 774 14558 14564
intro 14565
mp 776 1671 7009
intro 14567
dne 14568
mp 232 14566 14569
intro 14570
mp 777 14571 1671
mp 14187 1671 14572
intro 14573
gen 14574
mp 779 1671 14575
intro 14576
dne 14577
mp 14180 1671 14578
intro 14579
gen 14580
mp 782 1671 14581
intro 14582
dne 14583
intro 14584
gen 14585
gen 14586
gen 14587
mp 809 14179 14588
intro 14589
imp 651 89
all 14591
+ 1032 5
= 14593 17
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 675 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
* 193 5
spec 735 14604 1671
spec 14603 17 14605
imp 683 89
all 14607
imp 14608 89
spec 14607 1 1671
= 14593 252
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 675 14615
imp 14616 89
imp 14617 683
* 958 1
+ 14619 5
= 14620 395
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 6170 14625
imp 14626 89
imp 14627 6179
all 14628
= 644 309
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 242 14634
imp 14635 89
= 309 244
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 242 14641
imp 14642 89
imp 14636 14643
all 14644
all 14645
spec 740 112 1671
spec 14646 17 14647
spec 14629 5 14648
spec 14618 1 14649
mp 651 14650 1671
mp 251 14610 14651
intro 14652
mp 14609 1671 14653
intro 14654
gen 14655
mp 14592 14606 14656
intro 14657
dne 14658
gen 14659
gen 14660
gen 14661
mp 747 14590 14662
intro 14663
mp 242 1671 1671
intro 14665
intro 14666
mp 650 1671 14667
intro 14668
dne 14669
mp 242 1671 14670
mp 648 1671 1671
intro 14672
intro 14673
mp 650 1671 14674
intro 14675
dne 14676
spec 666 1 1671
= 252 1
+ 8530 17
= 14680 42
= 1032 663
spec 66 238 1671
spec 14682 1 14683
refl 644
law 14685
subst 14681 643 243 14684 14686
= 1 14680
subst 14688 644 127 1671 14686
subst 14679 644 244 14687 14689
mp 245 14678 14690
intro 14691
mp 668 1671 14692
intro 14693
gen 14694
mp 647 14677 14695
intro 14696
dne 14697
mp 248 14671 14698
intro 14699
intro 14700
gen 14701
gen 14702
gen 14703
gen 14704
mp 741 14664 14705
intro 14706
= 629 168
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 628 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 734 14717
all 14718
= 7 168
imp 14720 89
all 14721
imp 14722 89
+ 12436 5
= 14724 0
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 14723 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
ind 734
+ 58 0
= 14736 0
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 483 14741
imp 14742 89
spec 14732 0 1671
* 193 0
+ 14745 0
= 14746 0
spec 14738 0 1671
* 6 0
+ 14749 0
= 14750 1
mul0 193
law 14752
add0 14745
law 14754
subst 14751 14745 0 14753 14755
mp 14747 14748 14756
intro 14757
mp 14740 13260 14758
intro 14759
mp 14743 14744 14760
intro 14761
mp 14734 14735 14762
+ 600 5
= 14764 329
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 10733 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
mp 728 1671 1671
intro 14775
intro 14776
mp 730 1671 14777
intro 14778
dne 14779
+ 11843 5
= 14781 420
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
imp 10820 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
= 6 329
imp 14792 89
= 6410 420
imp 14794 89
all 14795
imp 14796 89
+ 600 168
= 14798 329
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14797 14803
imp 14804 89
spec 14789 6 1671
imp 11666 89
= 1265 5
imp 14808 89
all 14809
imp 14810 89
imp 14807 14811
imp 2181 14812
spec 210 6 1671
spec 14813 329 14814
mp 7775 14815 1671
mp 14793 14816 1671
mp 14797 1671 14817
+ 616 6
= 14819 168
spec 14800 1 1671
+ 421 168
= 14822 1
s 629
+ 421 17
s 14825
= 14826 193
refl 14824
law 14828
subst 14827 629 17 1671 14829
addS 616 5
law 14831
subst 14823 14824 168 14830 14832
mp 14820 14821 14833
intro 14834
mp 14802 14818 14835
intro 14836
mp 14805 14806 14837
intro 14838
mp 14791 1671 14839
intro 14840
+ 600 0
= 14842 329
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 8642 14847
imp 14848 89
spec 14789 0 1671
spec 483 112 1671
mp 8642 1671 14851
* 329 193
+ 14853 0
= 14854 168
spec 14844 193 1671
* 420 6
+ 14857 0
= 14858 1
+ 616 329
+ 421 420
= 14861 1
+ 64 1
+ 64 168
= 14863 14864
= 1 420
subst 13318 6 329 1671 13549
refl 329
law 14868
subst 14866 329 6 14867 14869
+ 58 6
refl 14871
law 14872
subst 14865 6 329 14870 14873
subst 14862 14819 168 14833 14874
mulS 329 1
law 14876
add0 14853
law 14878
subst 14859 14853 14860 14877 14879
subst 14859 14860 168 14875 14880
mp 14855 14856 14881
intro 14882
mp 14846 14852 14883
intro 14884
mp 14849 14850 14885
intro 14886
mp 14791 1671 14887
intro 14888
mp 14793 14841 14889
intro 14890
dne 14891
mp 14791 1671 14892
intro 14893
gen 14894
mp 727 14780 14895
intro 14896
dne 14897
intro 14898
mp 628 1671 1671
intro 14900
intro 14901
mp 730 1671 14902
intro 14903
dne 14904
mp 628 14899 14905
mp 14774 1671 14906
intro 14907
gen 14908
mp 733 1671 14909
intro 14910
dne 14911
intro 14912
gen 14913
mp 14719 14763 14914
gen 14915
mp 736 14707 14916
intro 14917
= 5 51
= 17 51
= 563 6371
imp 14921 89
all 14922
imp 14923 89
+ 6376 127
= 112 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 14924 14930
imp 14931 89
= 112 1
imp 6384 14933
imp 14932 14934
= 169 6333
imp 14936 89
all 14937
imp 14938 89
+ 6338 17
= 127 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14939 14945
imp 14946 89
= 7 6333
imp 14948 89
all 14949
imp 14950 89
+ 6338 5
= 127 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14951 14957
imp 14958 89
imp 14959 104
imp 14947 14960
all 14961
= 395 664
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 662 14967
imp 14968 89
= 395 676
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 675 14974
imp 14975 89
imp 14976 104
imp 14969 14977
all 14978
all 14979
all 14980
spec 689 5 1671
spec 14981 1 14982
spec 687 0 14983
spec 14962 17 14984
spec 14935 51 14985
mp 342 14986 1671
mp 232 14987 1671
intro 14988
mp 342 1671 1671
intro 14990
intro 14991
mp 710 1671 14992
intro 14993
dne 14994
mp 342 14989 14995
intro 14996
mp 709 1671 1671
intro 14998
intro 14999
mp 710 1671 15000
intro 15001
dne 15002
mp 709 14997 15003
intro 15004
mp 711 1671 1671
intro 15006
intro 15007
mp 713 1671 15008
intro 15009
dne 15010
mp 711 15005 15011
intro 15012
mp 713 1671 7009
intro 15014
dne 15015
mp 232 15013 15016
intro 15017
mp 714 15018 1671
mp 14920 1671 15019
intro 15020
gen 15021
mp 716 1671 15022
intro 15023
dne 15024
mp 14919 1671 15025
intro 15026
gen 15027
mp 719 1671 15028
intro 15029
dne 15030
intro 15031
gen 15032
gen 15033
mp 724 14918 15034
intro 15035
+ 1032 17
= 15037 252
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 662 15042
imp 15043 89
+ 8695 112
= 15045 395
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 8511 15050
imp 15051 89
= 7 7879
imp 15053 89
all 15054
imp 15055 89
+ 8695 5
= 15057 395
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15056 15062
imp 15063 89
imp 15064 4872
imp 15052 15065
+ 8707 17
= 15067 309
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 7914 15072
imp 15073 89
= 7 7910
imp 15075 89
all 15076
imp 15077 89
+ 8707 5
= 15079 309
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15078 15084
imp 15085 89
imp 15086 104
imp 15074 15087
all 15088
= 617 400
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 615 15094
imp 15095 89
= 629 400
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 628 15101
imp 15102 89
imp 15103 104
imp 15096 15104
all 15105
all 15106
spec 641 127 1671
spec 15107 237 15108
spec 15089 5 15109
spec 15066 1 15110
+ 7884 5
= 395 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15056 15117
imp 15118 89
imp 15119 15064
+ 8729 5
= 15121 309
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 1075 15126
imp 15127 89
imp 1084 15128
all 15129
= 400 244
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 242 15135
imp 15136 89
= 644 400
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 242 15142
imp 15143 89
imp 15137 15144
all 15145
all 15146
spec 655 127 1671
spec 15147 112 15148
spec 15130 17 15149
spec 15120 5 15150
mp 671 15151 1671
mp 15044 15111 15152
spec 15120 1 15150
mp 683 15154 1671
mp 14617 15153 15155
intro 15156
intro 15157
gen 15158
gen 15159
gen 15160
gen 15161
gen 15162
mp 690 15036 15163
intro 15164
mp 250 1671 14667
intro 15166
dne 15167
mp 242 1671 15168
spec 15039 1 1671
= 14680 1
subst 15171 244 127 8452 14687
mp 645 15170 15172
intro 15173
mp 15041 1671 15174
intro 15175
gen 15176
mp 247 8442 15177
intro 15178
dne 15179
mp 648 15169 15180
intro 15181
intro 15182
gen 15183
gen 15184
gen 15185
gen 15186
mp 656 15165 15187
intro 15188
imp 602 89
all 15190
= 598 14825
= 9071 4535
= 127 112
imp 15193 15194
= 4514 13
= 252 5
imp 15196 15197
all 15198
spec 46 112 1671
spec 15199 17 15200
spec 15195 421 15201
+ 12304 127
= 15203 1
= 395 1
+ 11843 112
+ 12304 112
= 15206 15207
imp 451 4872
imp 121 15209
spec 214 5 1671
spec 15210 1 15211
= 330 531
imp 15213 89
all 15214
imp 15215 89
= 563 748
imp 15217 89
all 15218
imp 15219 89
+ 532 112
= 15221 395
+ 11843 127
= 15223 395
imp 15224 204
imp 15222 15225
imp 15220 15226
= 1557 1826
imp 15228 89
all 15229
imp 15230 89
+ 1449 127
= 15232 309
* 748 1
+ 15234 252
= 15235 309
imp 15236 204
imp 15233 15237
imp 15231 15238
all 15239
= 1905 2423
imp 15241 89
all 15242
imp 15243 89
+ 1827 252
= 15245 400
* 1826 1
+ 15247 17
= 15248 400
imp 15249 204
imp 15246 15250
imp 15244 15251
all 15252
all 15253
= 563 3222
imp 15255 89
all 15256
imp 15257 89
+ 2424 112
= 15259 511
* 2423 1
+ 15261 17
= 15262 511
imp 15263 204
imp 15260 15264
imp 15258 15265
all 15266
all 15267
all 15268
= 598 1509
= 601 1509
imp 15271 204
imp 15270 15272
imp 597 15273
all 15274
all 15275
all 15276
all 15277
spec 610 252 1671
spec 15278 127 15279
spec 15269 17 15280
spec 15254 112 15281
spec 15240 1 15282
spec 15227 5 15283
mp 15216 15284 1671
mp 602 15285 1671
mp 599 15286 1671
mp 108 15212 15287
= 1557 748
imp 15289 89
all 15290
imp 15291 89
= 15203 395
= 15206 395
imp 15294 451
imp 15293 15295
imp 15292 15296
= 1905 1826
imp 15298 89
all 15299
imp 15300 89
+ 1449 252
= 15302 309
+ 15234 127
= 15304 309
imp 15305 204
imp 15303 15306
imp 15301 15307
all 15308
= 1987 2423
imp 15310 89
all 15311
imp 15312 89
+ 1827 395
= 15314 400
imp 15315 15250
imp 15313 15316
all 15317
all 15318
spec 15269 112 15280
spec 15319 17 15320
spec 15309 5 15321
spec 15297 1 15322
mp 597 15323 1671
mp 599 15324 1671
mp 602 15325 1671
mp 204 15288 15326
subst 4422 5 1 15327 4424
subst 2586 1 5 15328 2704
refl 14825
law 15330
subst 15208 5 1 15329 15331
= 1 15221
refl 601
law 15334
subst 15333 601 252 1671 15335
subst 15205 601 14825 15332 15336
subst 15204 252 14825 15337 1671
mp 15192 15202 15338
mp 5027 1671 15339
intro 15340
gen 15341
mp 15191 1671 15342
intro 15343
dne 15344
mp 37 1671 15345
intro 15346
gen 15347
mp 620 1671 15348
intro 15349
dne 15350
intro 15351
mp 633 1671 1671
intro 15353
intro 15354
mp 635 1671 15355
intro 15356
dne 15357
mp 633 15352 15358
intro 15359
mp 635 1671 14902
intro 15361
dne 15362
mp 628 15360 15363
intro 15364
mp 636 15365 1671
intro 15366
mp 621 1671 1671
intro 15368
intro 15369
mp 623 1671 15370
intro 15371
dne 15372
mp 621 15367 15373
intro 15374
mp 615 1671 1671
intro 15376
intro 15377
mp 623 1671 15378
intro 15379
dne 15380
mp 615 15375 15381
intro 15382
mp 624 15383 1671
intro 15384
intro 15385
gen 15386
gen 15387
gen 15388
gen 15389
mp 642 15189 15390
intro 15391
s 15203
+ 15393 1
= 15394 15203
imp 15395 89
all 15396
imp 15397 89
spec 181 598 1671
+ 15221 1
= 15400 15203
imp 15401 89
all 15402
imp 15403 89
= 15394 15221
imp 15405 89
all 15406
imp 15407 89
+ 14495 252
s 15409
+ 15410 1
+ 14025 127
= 15411 15412
imp 15413 89
all 15414
imp 15415 89
+ 15412 1
= 15417 5
imp 15418 89
all 15419
imp 15420 89
= 15411 5
imp 15422 89
all 15423
imp 15424 89
imp 15421 15425
imp 15416 15426
* 1826 127
+ 15428 395
s 15429
+ 15430 1
= 15431 17
imp 15432 89
all 15433
imp 15434 89
= 15431 5
imp 15436 89
all 15437
imp 15438 89
imp 108 15439
imp 15435 15440
all 15441
s 598
spec 125 15443 1671
spec 15442 601 15444
spec 15427 598 15445
+ 12304 531
+ 15447 1
= 15448 15221
imp 15449 89
all 15450
imp 15451 89
= 15394 15447
imp 15453 89
all 15454
imp 15455 89
+ 14495 748
= 15411 15457
imp 15458 89
all 15459
imp 15460 89
+ 15457 1
= 15462 5
imp 15463 89
all 15464
imp 15465 89
imp 15466 15425
imp 15461 15467
spec 15442 14861 15444
spec 15468 601 15469
+ 12304 420
+ 15471 1
= 15472 15447
imp 15473 89
all 15474
imp 15475 89
= 15394 15471
imp 15477 89
all 15478
imp 15479 89
+ 14495 531
= 15411 15481
imp 15482 89
all 15483
imp 15484 89
+ 15481 1
= 15486 5
imp 15487 89
all 15488
imp 15489 89
imp 15490 15425
imp 15485 15491
+ 421 329
spec 15442 15493 15444
spec 15492 14861 15494
= 15443 15493
= 15393 1
imp 15497 15425
spec 110 15443 1671
spec 15498 15493 15499
= 1 15471
addS 421 112
law 15502
refl 15493
law 15504
subst 15501 15493 15443 15503 15505
mp 15496 15500 15506
mp 15480 15495 15507
+ 12304 1
= 15509 12304
imp 15510 89
all 15511
imp 15512 89
+ 14495 1
= 15514 14495
imp 15515 89
all 15516
imp 15517 89
+ 14495 5
= 15486 15519
imp 15520 89
all 15521
imp 15522 89
imp 1930 15523
imp 15518 15524
+ 15428 1
= 15526 15428
imp 15527 89
all 15528
imp 15529 89
+ 15428 17
+ 15531 1
+ 15428 5
= 15532 15533
imp 15534 89
all 15535
imp 15536 89
imp 108 15537
imp 15530 15538
all 15539
+ 6870 1
= 15541 112
imp 15542 89
all 15543
imp 15544 89
+ 6870 17
+ 15546 1
= 15547 135
imp 15548 89
all 15549
imp 15550 89
imp 108 15551
imp 15545 15552
all 15553
all 15554
spec 144 421 1671
spec 15555 421 15556
spec 15540 329 15557
spec 15525 420 15558
spec 92 421 1671
mp 15513 15559 15560
mp 597 15561 1671
mp 15476 15508 15562
mp 15456 15470 15563
+ 532 1
= 15565 15221
imp 15566 89
all 15567
imp 15568 89
= 15448 532
imp 15570 89
all 15571
imp 15572 89
= 15462 14025
imp 15574 89
all 15575
imp 15576 89
= 14026 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 15466
imp 15577 15582
+ 15428 1826
+ 15584 1
= 15585 17
imp 15586 89
all 15587
imp 15588 89
= 15585 5
imp 15590 89
all 15591
imp 15592 89
imp 108 15593
imp 15589 15594
all 15595
spec 125 14861 1671
spec 15596 600 15597
spec 15583 601 15598
* 531 168
+ 15600 1
= 15601 532
imp 15602 89
all 15603
imp 15604 89
= 15448 15600
imp 15606 89
all 15607
imp 15608 89
* 748 329
= 15462 15610
imp 15611 89
all 15612
imp 15613 89
+ 15610 1
= 15615 5
imp 15616 89
all 15617
imp 15618 89
imp 15619 15466
imp 15614 15620
spec 15596 14857 15597
spec 15621 600 15622
= 14861 14857
= 15447 1
imp 15625 15466
spec 110 14861 1671
spec 15626 14857 15627
= 1 15600
mulS 420 5
law 15630
refl 14857
law 15632
subst 15629 14857 14861 15631 15633
mp 15624 15628 15634
mp 15609 15623 15635
= 15615 1449
imp 15637 89
all 15638
imp 15639 89
imp 2181 15640
imp 14494 15641
= 1987 1826
imp 15643 89
all 15644
imp 15645 89
= 14035 1827
imp 15647 89
all 15648
imp 15649 89
imp 108 15650
imp 15646 15651
all 15652
= 2491 112
imp 15654 89
all 15655
imp 15656 89
* 2423 17
+ 15658 1
= 15659 148
imp 15660 89
all 15661
imp 15662 89
imp 108 15663
imp 15657 15664
all 15665
all 15666
spec 157 420 1671
spec 15667 420 15668
spec 15653 6 15669
spec 15642 1 15670
mp 14490 15671 14528
mp 186 15672 1671
mp 15605 15636 15673
mp 15573 15599 15674
= 601 601
spec 15567 17 1671
mp 15676 15677 15335
intro 15678
mp 15569 15675 15679
mp 15452 15564 15680
mp 15408 15446 15681
= 601 598
= 15221 1
imp 15684 15421
spec 110 601 1671
spec 15685 598 15686
= 1 15203
refl 598
law 15689
subst 15688 598 252 1671 15690
subst 15684 252 598 15691 1671
mp 15683 15687 15692
mp 15404 15682 15693
mp 15398 15399 15694
intro 15695
imp 204 89
spec 485 5 3019
mp 15697 15698 1671
mp 186 15696 15699
intro 15700
dne 15701
intro 15702
intro 15703
intro 15704
gen 15705
gen 15706
gen 15707
gen 15708
gen 15709
gen 15710
mp 611 15392 15711
intro 15712
imp 5254 1253
imp 1500 15714
spec 5448 112 5449
spec 15715 51 15716
mp 495 15717 1671
mp 503 15718 1671
mp 5442 5443 15719
intro 15720
dne 15721
intro 15722
mp 504 1671 15723
= 113 0
imp 15725 89
all 15726
imp 15727 89
imp 1117 308
imp 945 15729
spec 2953 17 2954
spec 15730 0 15731
mp 499 15732 1671
imp 14933 1117
spec 110 17 1671
spec 15734 0 15735
mp 505 15736 1671
mp 15728 15733 15737
mp 1302 5470 15738
intro 15739
dne 15740
intro 15741
mp 506 1671 15742
spec 574 1 1671
mp 456 7840 1671
intro 15745
mp 459 6085 15746
intro 15747
mp 462 15744 15748
intro 15749
intro 15750
intro 15751
mp 578 15743 15752
intro 15753
mp 581 15724 15754
intro 15755
intro 15756
intro 15757
intro 15758
intro 15759
intro 15760
gen 15761
gen 15762
gen 15763
gen 15764
mp 593 15713 15765
intro 15766
mp 186 1671 15699
intro 15768
dne 15769
intro 15770
gen 15771
gen 15772
mp 491 15767 15773
intro 15774
imp 2586 89
spec 209 5 10938
imp 912 451
spec 206 5 1671
spec 15778 1 15779
mp 200 15780 1671
mp 204 15777 15781
spec 13448 1 13449
subst 2586 1 5 1671 2704
mp 104 15783 15784
mp 108 1671 15785
intro 15786
mp 15776 15782 15787
intro 15788
gen 15789
gen 15790
mp 487 15775 15791
intro 15792
imp 97 483
spec 175 0 1671
spec 15794 1 15795
mp 97 15796 2740
gen 15797
mp 484 15793 15798
intro 15799
mp 470 1671 1671
intro 15801
intro 15802
mp 472 1671 15803
intro 15804
dne 15805
mp 467 1671 1671
intro 15807
intro 15808
mp 469 15806 15809
intro 15810
dne 15811
mp 383 15812 1671
mp 387 15813 1671
intro 15814
intro 15815
intro 15816
gen 15817
gen 15818
gen 15819
mp 479 15800 15820
intro 15821
imp 709 276
imp 15823 89
imp 15824 89
imp 232 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
= 7 6370
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 308 15838
imp 15839 89
imp 15840 89
imp 15833 15841
imp 15842 89
spec 366 51 1671
spec 287 5 1671
mp 15833 1671 15845
= 1 6370
refl 218
law 15848
subst 15847 218 5 10528 15849
subst 186 5 218 15850 1671
mp 15837 7734 15851
intro 15852
mp 15840 15846 15853
intro 15854
mp 15843 15844 15855
intro 15856
intro 15857
intro 15858
mp 370 5438 15859
intro 15860
mp 373 5437 15861
intro 15862
intro 15863
gen 15864
gen 15865
mp 379 15822 15866
intro 15867
= 51 225
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 223 15873
imp 15874 89
= 51 244
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 242 15880
imp 15881 89
s 452
+ 15883 1
= 15884 258
imp 15885 89
all 15886
imp 15887 89
+ 263 452
= 51 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15888 15894
imp 15895 89
imp 15882 15896
imp 236 15897
all 15898
all 15899
imp 15875 89
imp 15900 15901
imp 15902 89
imp 15903 89
imp 15875 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
spec 285 51 1671
s 11232
= 217 15911
imp 15912 89
all 15913
imp 15914 89
* 1 15911
+ 15916 51
= 51 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15915 15922
imp 15923 89
* 168 51
s 15925
= 7 15926
imp 15927 89
all 15928
imp 15929 89
* 1 15926
+ 15931 5
= 51 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15930 15937
imp 15938 89
+ 13879 1
* 256 51
s 15941
= 15940 15942
imp 15943 89
all 15944
imp 15945 89
* 1 15942
+ 15947 355
= 51 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15946 15953
imp 15954 89
imp 15939 15955
imp 236 15956
all 15957
all 15958
imp 15924 89
imp 15959 15960
imp 15961 89
imp 15962 89
imp 15924 15963
imp 15964 89
spec 15907 51 1671
+ 216 0
= 15967 15911
spec 15913 0 1671
= 15967 1
+ 51 51
= 1 15911
= 15911 1
= 1 15971
= 15971 1
+ 51 0
s 15976
= 15977 193
add0 51
law 15979
refl 15977
law 15981
subst 15978 15976 51 15980 15982
addS 51 0
law 15984
subst 15975 15977 216 15983 15985
refl 15971
law 15987
subst 15974 15971 216 15986 15988
= 15911 193
refl 15911
law 15991
subst 15990 11232 51 11247 15992
subst 15973 216 15971 15989 15993
subst 15972 15911 15971 15994 15992
+ 15971 0
add0 15971
law 15997
= 15967 11701
refl 15967
law 16000
subst 15999 216 15971 15989 16001
subst 15970 15996 15971 15998 16002
subst 15970 15971 15911 15995 16003
mp 15968 15969 16004
intro 16005
mp 15915 1671 16006
* 0 15911
+ 16008 51
= 51 16009
spec 15919 0 1671
= 1 16009
= 16009 1
+ 0 51
spec 3 51 1671
= 16009 11696
= 16008 1
* 0 15971
spec 49 15971 1671
= 16008 48
refl 16008
law 16021
subst 16020 15911 15971 15994 16022
subst 16017 16018 0 16019 16023
refl 16009
law 16025
subst 16016 16008 0 16024 16026
subst 16013 16014 51 16015 16027
subst 16012 16009 51 16028 16026
mp 16010 16011 16029
intro 16030
mp 15921 16007 16031
intro 16032
mp 15924 1671 16033
mp 15959 1671 7835
mp 15924 16035 16033
intro 16036
mp 15962 16034 16037
intro 16038
mp 15965 15966 16039
intro 16040
mp 15909 15910 16041
intro 16042
gen 16043
mp 288 15868 16044
intro 16045
spec 7822 1 7823
spec 10710 5 16047
spec 6693 1 6694
mp 108 16049 1671
mp 187 16050 1671
mp 186 16048 16051
mp 204 16052 1671
mp 7812 7813 16053
intro 16054
dne 16055
intro 16056
intro 16057
gen 16058
gen 16059
mp 215 16046 16060
intro 16061
spec 838 1 1671
+ 420 5
= 16064 1
= 1 133
refl 135
law 16067
subst 16066 135 17 1671 16068
subst 5031 17 135 16069 5039
= 16064 128
+ 51 4535
+ 112 193
+ 127 6
= 1 16074
= 16074 1
+ 127 9283
= 16077 1
+ 51 4588
= 16079 304
spec 9513 1 9514
refl 4567
law 16082
subst 16080 113 4535 16081 16083
+ 127 304
+ 51 128
= 16085 16086
spec 9525 51 9526
spec 16087 1 16088
subst 16078 4567 16072 16084 16089
= 16074 128
refl 16073
law 16092
subst 16091 193 304 11715 16093
subst 16076 4566 16072 16090 16094
subst 16075 16073 16072 16095 16093
+ 4508 1
+ 4564 5
= 16098 1
+ 4564 1
= 16100 16086
spec 11107 112 11108
spec 16101 1 16102
subst 16099 4567 16072 16084 16103
= 16064 13
refl 330
law 16106
subst 16105 329 4508 10115 16107
subst 16065 16097 16072 16104 16108
subst 16065 16072 16073 16096 16109
subst 16071 193 5 5352 16110
subst 16065 135 17 16070 16111
mp 1579 16063 16112
intro 16113
mp 840 1671 16114
intro 16115
gen 16116
mp 196 5311 16117
intro 16118
dne 16119
mp 1582 1671 16120
intro 16121
= 112 113
subst 16123 0 1 3609 4256
subst 14933 25 5 1671 16124
mp 37 1671 16125
intro 16126
dne 16127
mp 1582 1671 16128
intro 16129
mp 192 16122 16130
intro 16131
dne 16132
mp 1582 1671 16133
intro 16134
gen 16135
mp 107 1671 16136
intro 16137
dne 16138
intro 16139
intro 16140
gen 16141
gen 16142
mp 211 16062 16143
intro 16144
= 8 168
imp 16146 89
all 16147
imp 16148 89
imp 488 16149
all 16150
imp 206 16151
all 16152
imp 97 89
imp 16154 1306
all 16155
ind 206
mp 97 1671 2740
intro 16158
dne 16159
intro 16160
gen 16161
mp 16156 16157 16162
= 25 329
imp 16164 89
all 16165
imp 16166 89
spec 175 1 1671
spec 174 17 16168
imp 5379 562
spec 16170 1 1671
= 563 6
imp 16172 89
all 16173
imp 16174 89
imp 1117 16175
spec 175 17 1671
spec 16176 1 16177
mp 121 16178 1671
subst 1586 193 5 5352 16179
mp 1582 1671 16180
intro 16181
mp 912 16171 16182
mp 451 16169 16183
subst 5639 193 5 5352 16184
mp 16167 1671 16185
intro 16186
gen 16187
mp 196 5311 16188
intro 16189
dne 16190
mp 16149 1671 16191
intro 16192
spec 97 6 1671
subst 1263 0 1 3609 16194
mp 16149 1671 16195
intro 16196
mp 192 16193 16197
intro 16198
dne 16199
intro 16200
gen 16201
intro 16202
gen 16203
mp 16153 16163 16204
mp 207 16145 16205
intro 16206
= 193 0
imp 16208 89
= 6 193
imp 16210 89
all 16211
imp 16212 89
imp 16209 16213
imp 198 16214
all 16215
imp 297 89
= 0 193
imp 16218 89
all 16219
imp 16220 89
imp 16217 16221
ind 198
mp 297 1671 2316
intro 16224
dne 16225
intro 16226
mp 16222 16223 16227
= 193 193
spec 16211 1 1671
refl 193
law 16231
mp 16229 16230 16232
intro 16233
intro 16234
intro 16235
gen 16236
mp 16216 16228 16237
mp 199 16207 16238
intro 16239
mp 186 16048 1671
spec 110 1 1671
spec 109 5 16242
subst 4422 5 1 1671 4424
mp 2586 16243 16244
mp 204 16241 16245
mp 7812 7813 16246
intro 16247
intro 16248
gen 16249
gen 16250
mp 190 16240 16251
intro 16252
nz 1
law 16254
+ 5 193
= 16256 11671
+ 1 6
= 16258 11701
imp 16259 1254
+ 1 168
= 16261 13
= 168 5
imp 16262 16263
all 16264
spec 46 193 1671
spec 16265 0 16266
spec 16260 5 16267
+ 17 6
= 16269 1
= 1 4249
refl 11671
law 16272
subst 16271 11671 5 11675 16273
subst 11651 5 11671 16274 1671
+ 17 9283
= 16276 1
+ 17 304
= 16278 11660
spec 9367 51 9368
spec 16279 1 16280
subst 16277 10570 11648 11658 16281
= 16269 25
refl 16256
law 16284
subst 16283 193 304 11715 16285
subst 16270 10569 11648 16282 16286
subst 16270 11648 7 11690 16287
subst 16270 7 11671 16275 16288
mp 16257 16268 16289
mp 16208 16255 16290
mp 89 1671 16291
intro 16292
gen 16293
mp 179 1671 16294
intro 16295
dne 16296
intro 16297
gen 16298
mp 182 16253 16299
intro 16300
spec 13559 1 1671
+ 329 5
= 16303 193
= 1 135
refl 25
law 16306
subst 16305 25 5 1671 16307
subst 4422 5 25 16308 4424
= 16303 1
+ 51 42
s 25
s 135
= 1 16313
= 16313 1
+ 42 51
+ 5 112
+ 16317 51
= 16318 1
+ 1 4506
spec 10571 17 10573
+ 1 4534
+ 5 4539
= 16323 8
refl 16322
law 16325
subst 16324 4534 4506 4538 16326
+ 16317 1
= 16328 9365
spec 22 17 9067
spec 16329 51 16330
subst 16319 16322 16320 16327 16331
subst 16319 16320 16311 16321 16332
s 42
= 1 16318
+ 42 0
s 16336
+ 16317 0
s 16338
= 16339 193
add0 42
law 16341
refl 16337
law 16343
subst 16340 16336 42 16342 16344
addS 42 0
law 16346
subst 16319 16337 16334 16345 16347
refl 16316
law 16349
subst 16335 16316 16334 16348 16350
= 16313 193
spec 4536 1 4537
refl 16312
law 16354
subst 16352 25 42 16353 16355
subst 16315 16334 16316 16351 16356
subst 16315 16316 16311 16333 16357
subst 16314 16312 16311 16358 16355
+ 4508 5
= 16360 1
+ 51 135
= 16362 304
refl 11660
law 16364
subst 16363 25 42 16353 16365
= 16097 4567
spec 11107 17 11108
spec 16367 1 16368
subst 16361 11660 16311 16366 16369
= 16303 13
refl 169
law 16372
subst 16371 168 4506 4554 16373
subst 16310 11659 16311 16370 16374
subst 16310 16311 16312 16359 16375
subst 16304 25 5 16309 16376
mp 170 16302 16377
intro 16378
mp 13561 1671 16379
intro 16380
gen 16381
mp 107 1671 16382
intro 16383
dne 16384
intro 16385
gen 16386
gen 16387
mp 176 16301 16388
intro 16389
spec 130 1 1671
+ 113 5
= 16392 18
= 4589 113
= 4588 112
imp 16394 16395
= 7275 8
= 7274 5
imp 16397 16398
all 16399
spec 40 113 1671
spec 16400 17 16401
spec 16396 5 16402
+ 4588 17
= 16404 1
+ 1 16317
+ 133 5
= 1 16407
= 16407 1
+ 4501 5
= 16410 1
+ 5 4535
spec 32 112 9383
+ 17 4588
= 16414 25
refl 9365
law 16416
subst 16415 113 4535 16081 16417
+ 4501 1
+ 17 128
= 16419 16420
spec 9025 112 9026
spec 16421 1 16422
subst 16411 9365 16412 16418 16423
subst 16411 16412 16406 16413 16424
= 16407 13
spec 9513 5 9514
refl 159
law 16428
subst 16426 135 16317 16427 16429
subst 16409 16328 16406 16425 16430
subst 16408 159 16406 16431 16429
+ 4535 5
+ 5 127
+ 16434 17
= 16435 1
+ 1 135
+ 5 133
= 16438 8
refl 16437
law 16440
subst 16439 135 16317 16427 16441
+ 16434 1
= 16443 4570
spec 22 112 9067
spec 16444 5 16445
subst 16436 16437 16406 16442 16446
= 16404 42
refl 16392
law 16449
subst 16448 113 4535 16081 16450
subst 16405 16433 16406 16447 16451
subst 16405 16406 159 16432 16452
subst 16405 159 18 1671 16453
mp 16393 16403 16454
mp 114 16391 16455
intro 16456
mp 132 1671 16457
intro 16458
gen 16459
mp 162 1671 16460
intro 16461
dne 16462
intro 16463
gen 16464
gen 16465
gen 16466
mp 167 16390 16467
intro 16468
= 13949 146
imp 16470 89
all 16471
imp 16472 89
= 13961 1403
imp 16474 89
all 16475
imp 16476 89
+ 355 3631
+ 1403 16478
= 16479 146
spec 16475 16478 1671
+ 6205 64
+ 4348 16482
= 16483 798
= 1 8913
refl 1037
law 16486
subst 16485 1037 127 1671 16487
subst 8449 127 1037 16488 8451
* 8913 5
+ 6205 16490
+ 4348 16491
* 8913 1
= 16492 16493
= 1 4588
refl 113
law 16496
subst 16495 113 17 1671 16497
subst 5031 17 113 16498 5039
= 16492 1
+ 355 1219
+ 3175 16501
+ 64 16502
* 1037 113
* 8913 4588
= 1 16505
= 16505 1
+ 5 252
* 16508 4535
+ 17 395
* 16510 16434
= 16511 1
+ 64 355
+ 3175 1219
+ 16513 16514
+ 1307 6205
+ 691 6113
+ 16516 16517
= 16518 1
+ 355 16514
+ 64 16520
+ 6205 16517
+ 1307 16522
= 16523 9778
+ 6205 3151
+ 691 11092
= 16525 16526
spec 12123 3175 12124
spec 16527 1219 16528
refl 16521
law 16530
subst 16524 16520 16502 16529 16531
+ 16516 1
+ 1307 11092
= 16533 16534
spec 9888 355 9889
spec 16535 16514 16536
subst 16519 16521 16503 16532 16537
* 5 4535
* 252 4535
+ 16539 16540
* 17 16434
* 395 16434
+ 16542 16543
= 16544 1
+ 16513 16540
+ 16516 16543
= 16547 16533
= 16543 1
+ 3636 1403
+ 9590 4348
= 16551 1
+ 3175 1403
+ 691 4348
= 16554 3151
spec 9597 112 9598
refl 16553
law 16557
subst 16555 1403 1219 16556 16558
+ 1 4348
= 16551 16560
refl 16550
law 16562
subst 16561 3636 3175 9599 16563
subst 16552 16553 16514 16559 16564
* 395 8
+ 9590 9596
= 16566 16567
* 309 8
* 309 5
+ 16570 12267
= 16569 16571
all 16572
spec 74 252 1671
spec 16573 1 16574
spec 16568 112 16575
subst 16549 16550 16514 16565 16576
refl 16546
law 16578
subst 16548 16540 16514 16577 16579
+ 1 16543
= 16544 16581
= 16542 1
+ 59 355
+ 69 6205
= 16585 11960
refl 16584
law 16587
subst 16586 59 64 11152 16588
spec 9136 1 9137
spec 72 112 16590
subst 16583 16584 16513 16589 16591
refl 16541
law 16593
subst 16582 16539 16513 16592 16594
subst 16545 16546 16515 16580 16595
* 16510 1
+ 70 9596
= 16597 16598
* 135 1
+ 882 59
= 16600 16601
all 16602
spec 80 5 1671
spec 16603 252 16604
spec 16599 4535 16605
subst 16512 16541 16515 16596 16606
subst 16512 16515 16503 16538 16607
* 16508 113
* 16510 4588
= 16610 16597
refl 16609
law 16612
subst 16611 113 4535 16081 16613
* 1 4588
= 16505 16615
spec 9228 5 9229
refl 16504
law 16618
subst 16616 1037 16508 16617 16619
subst 16507 16609 16509 16614 16620
subst 16507 16509 16503 16608 16621
subst 16506 16504 16503 16622 16619
+ 3175 355
+ 64 16624
+ 1219 16625
+ 691 6205
+ 1307 16627
+ 6113 16628
= 16629 1
+ 1219 16624
+ 64 16631
+ 6113 16627
+ 1307 16633
= 16634 9778
= 16633 1
+ 1219 355
+ 3175 16637
+ 6113 6205
+ 691 16639
= 16640 3151
+ 6113 1
+ 1 6113
= 16642 16643
spec 15 1219 1671
spec 16644 355 16645
refl 16638
law 16647
subst 16641 16637 16501 16646 16648
+ 6113 3151
+ 691 16642
= 16650 16651
+ 6140 8
+ 6140 1
+ 5 16654
= 16653 16655
all 16656
spec 34 1219 1671
spec 16657 3175 16658
spec 16652 355 16659
subst 16636 16638 16502 16649 16660
refl 16632
law 16662
subst 16635 16631 16502 16661 16663
+ 6113 9778
+ 1307 16642
= 16665 16666
spec 16657 64 16658
spec 16667 16624 16668
subst 16630 16632 16503 16664 16669
* 1037 1
+ 355 16671
+ 1219 16672
+ 6113 16491
= 16674 16642
= 16491 1
+ 64 3175
+ 355 16677
+ 1307 691
+ 6205 16679
= 16680 1
+ 355 3175
+ 64 16682
+ 6205 691
+ 1307 16684
= 16685 9778
spec 11961 3175 11962
refl 16683
law 16688
subst 16686 16682 16624 16687 16689
+ 6205 9778
= 16691 16534
spec 12123 64 12124
spec 16692 3175 16693
subst 16681 16683 16625 16690 16694
= 16491 11092
= 16490 1
* 16508 1
* 16510 5
= 16699 1
+ 59 3636
+ 69 9590
= 16702 1
+ 64 3636
+ 1307 9590
= 16705 9778
refl 16704
law 16707
subst 16706 3636 3175 9599 16708
= 16702 9603
refl 16701
law 16711
subst 16710 59 64 11152 16712
subst 16703 16704 16677 16709 16713
spec 16599 1 16605
subst 16700 16701 16677 16714 16715
= 16490 64
refl 16671
law 16718
subst 16717 1037 16508 16617 16719
subst 16697 16698 16677 16716 16720
refl 16672
law 16722
subst 16696 16671 16677 16721 16723
subst 16676 16678 16625 16695 16724
refl 16673
law 16726
subst 16675 16672 16625 16725 16727
+ 1 16491
= 16492 16729
+ 1403 16672
refl 16731
law 16732
subst 16730 1403 1219 16556 16733
subst 16500 16673 16626 16728 16734
subst 16500 16626 16503 16670 16735
subst 16500 16503 16504 16623 16736
subst 16494 113 17 16499 16737
subst 16484 1037 127 16489 16738
mp 16480 16481 16739
intro 16740
mp 16477 1671 16741
intro 16742
gen 16743
mp 116 1671 16744
intro 16745
dne 16746
mp 16473 1671 16747
intro 16748
gen 16749
mp 131 1671 16750
intro 16751
dne 16752
intro 16753
intro 16754
gen 16755
gen 16756
gen 16757
gen 16758
mp 158 16469 16759
intro 16760
+ 4498 1
= 16762 133
imp 16763 89
all 16764
imp 16765 89
+ 1406 1
= 16767 4498
imp 16768 89
all 16769
imp 16770 89
+ 4498 8
= 16772 133
spec 16769 8 1671
+ 1406 18
= 16775 4535
+ 8913 1
= 16775 16777
= 16775 1
+ 5 4561
+ 1 16780
+ 1037 113
+ 8913 4588
= 1 16783
= 16783 1
+ 16508 4535
+ 16510 16434
= 16787 1
+ 1 4561
+ 5 16789
spec 32 4561 9383
+ 252 4535
+ 5 16792
+ 395 16434
+ 17 16794
= 16795 25
= 16794 1
+ 1 4498
+ 5 1406
= 16799 8
spec 9228 112 9229
refl 16798
law 16802
subst 16800 4498 4561 16801 16803
+ 309 8
+ 5 1862
= 16805 16806
all 16807
spec 34 252 1671
spec 16808 1 16809
spec 4526 112 16810
subst 16797 16798 16789 16804 16811
refl 16793
law 16813
subst 16796 16792 16789 16812 16814
+ 16510 1
+ 17 1711
= 16816 16817
spec 9025 252 9026
spec 16818 4535 16819
subst 16788 16793 16790 16815 16820
subst 16788 16790 16781 16791 16821
+ 16508 113
+ 16510 4588
= 16824 16816
refl 16823
law 16826
subst 16825 113 4535 16081 16827
+ 1 4588
= 16783 16829
refl 16782
law 16831
subst 16830 1037 16508 16617 16832
subst 16785 16823 16786 16828 16833
subst 16785 16786 16781 16822 16834
subst 16784 16782 16781 16835 16832
+ 4561 13
+ 127 395
+ 16838 9077
= 16839 1
+ 1 16508
+ 112 16841
+ 5 16510
+ 127 16843
= 16844 1
+ 112 16508
+ 1 16846
+ 127 16510
+ 5 16848
= 16849 8
+ 127 25
= 16851 16420
spec 9525 5 9526
spec 16852 252 16853
refl 16847
law 16855
subst 16850 16846 16780 16854 16856
spec 4571 16508 9533
subst 16845 16847 16781 16857 16858
+ 252 13
+ 112 16860
+ 395 9077
+ 127 16862
= 16863 128
= 16862 1
+ 1 1037
+ 5 8913
= 16867 8
refl 16866
law 16869
subst 16868 1037 16508 16617 16870
spec 4526 5 16810
subst 16865 16866 16841 16871 16872
refl 16861
law 16874
subst 16864 16860 16841 16873 16875
+ 16838 1
+ 127 1711
= 16877 16878
+ 1037 1
= 16880 9522
all 16881
spec 23 112 1671
spec 16882 252 16883
spec 16879 13 16884
subst 16840 16861 16842 16876 16885
subst 16840 16842 16781 16859 16886
+ 4561 8
+ 16838 18
= 16889 16877
refl 16888
law 16891
subst 16890 8 13 9325 16892
+ 1 18
= 16775 16894
refl 16772
law 16896
subst 16895 4498 4561 16801 16897
subst 16779 16888 16837 16893 16898
subst 16779 16837 16781 16887 16899
subst 16779 16781 16782 16836 16900
subst 16778 113 17 16499 16901
subst 16776 1037 127 16489 16902
mp 16773 16774 16903
intro 16904
mp 16771 1671 16905
intro 16906
gen 16907
mp 116 1671 16908
intro 16909
dne 16910
mp 16766 1671 16911
intro 16912
gen 16913
mp 131 1671 16914
intro 16915
dne 16916
intro 16917
intro 16918
gen 16919
gen 16920
gen 16921
gen 16922
mp 145 16761 16923
intro 16924
= 4569 17
spec 13471 8 1671
+ 252 18
= 16928 1
= 16928 13
= 1 7274
subst 16931 4588 112 1671 7404
refl 112
law 16933
subst 10898 112 4588 16932 16934
+ 1 16434
+ 7274 5
= 1 16937
= 16937 1
+ 7568 5
= 16940 1
+ 5 9071
spec 32 127 9383
+ 17 1037
= 16944 25
spec 4515 1 4516
refl 4570
law 16947
subst 16945 128 9071 16946 16948
+ 7568 1
+ 17 1501
= 16950 16951
spec 9025 127 9026
spec 16952 1 16953
subst 16941 4570 16942 16949 16954
subst 16941 16942 16936 16943 16955
= 16937 13
spec 4515 5 4516
refl 4589
law 16959
subst 16957 4588 16434 16958 16960
subst 16939 16443 16936 16956 16961
subst 16938 4589 16936 16962 16960
+ 127 13
+ 252 9077
= 16965 1
+ 5 7274
= 16967 8
refl 16829
law 16969
subst 16968 4588 16434 16958 16970
spec 4527 1 4528
spec 9524 5 16972
subst 16966 16829 16936 16971 16973
= 16928 1501
refl 4569
law 16976
subst 16975 8 13 9325 16977
subst 16929 16964 16936 16974 16978
subst 16929 16936 4589 16963 16979
subst 16930 4588 112 16935 16980
subst 16929 113 17 16499 16981
mp 16926 16927 16982
intro 16983
mp 13473 1671 16984
intro 16985
gen 16986
mp 116 1671 16987
intro 16988
dne 16989
mp 2762 1671 16990
intro 16991
gen 16992
mp 116 1671 16993
intro 16994
dne 16995
intro 16996
intro 16997
gen 16998
gen 16999
gen 17000
mp 126 16925 17001
intro 17002
= 11671 1
spec 106 0 1671
= 4249 1
subst 17006 5 1 1671 11675
mp 17004 17005 17007
intro 17008
intro 17009
gen 17010
gen 17011
mp 111 17003 17012
intro 17013
= 11696 193
spec 100 51 1671
= 1 6
subst 17017 193 304 11715 16232
subst 11700 304 193 17018 11698
mp 17015 17016 17019
intro 17020
gen 17021
mp 103 17014 17022
intro 17023
spec 95 1 1671
spec 3 1 1671
mp 3 17025 17026
intro 17027
gen 17028
mp 98 17024 17029
intro 17030
= 11701 1
spec 90 0 1671
mp 17032 17033 11705
intro 17034
gen 17035
mp 93 17031 17036
intro 17037
* 69 193
* 5 193
* 17 17040
= 17039 17041
imp 84 17042
all 17043
* 59 0
* 1 0
* 5 17046
= 17045 17047
ind 84
* 69 0
= 17050 1
* 5 0
= 5283 70
= 1 17052
mul0 1
law 17055
refl 17046
law 17057
subst 17054 17046 0 17056 17058
refl 17052
law 17060
subst 17053 0 17046 17059 17061
= 1 5283
mul0 5
law 17064
subst 17063 17052 0 17065 17061
subst 2307 17052 17047 17062 17066
mul0 59
law 17068
subst 17051 0 17047 17067 17069
mp 17048 17049 17070
* 934 6
= 17072 1
+ 82 69
* 934 5
+ 17075 934
= 17076 1
+ 83 69
+ 12375 934
= 17079 1
+ 59 5
* 17 17081
+ 69 17
* 112 17083
= 17084 882
* 17 6
= 1 17086
mulS 5 1
law 17088
refl 17040
law 17090
subst 17087 17040 17081 17089 17091
refl 17082
law 17093
subst 17085 17081 17040 17092 17094
= 1 17084
+ 69 1
* 112 17097
+ 12375 882
= 17098 17099
spec 9954 59 9955
spec 17100 5 17101
subst 17096 17082 17078 17102 17094
subst 17080 17082 17041 17095 17103
= 17076 11457
refl 17074
law 17106
subst 17105 82 83 1671 17107
subst 17077 17078 17041 17104 17108
mulS 69 1
law 17110
subst 17073 17074 17041 17109 17111
intro 17112
gen 17113
mp 17044 17071 17114
gen 17115
gen 17116
mp 87 17038 17117
intro 17118
+ 112 17
* 17120 5
= 17121 1
* 1 18
* 5 17120
= 17124 1
+ 5151 64
+ 355 1307
= 17127 1
+ 70 64
+ 148 1307
= 17130 5228
spec 66 1 1671
spec 65 5 17132
refl 17129
law 17134
subst 17131 64 59 17133 17135
+ 1 1307
= 17127 17137
spec 65 17 17132
refl 17126
law 17140
subst 17138 5151 70 17139 17141
subst 17128 17129 77 17136 17142
* 5 113
+ 355 59
= 17144 17145
spec 73 17 9172
spec 17146 5 17147
subst 17125 17126 77 17143 17148
* 17120 1
* 1 17120
= 17150 17151
spec 66 18 1671
spec 17152 1 17153
subst 17122 17123 77 17149 17154
gen 17155
gen 17156
gen 17157
mp 81 17119 17158
intro 17159
* 17 16256
* 17 193
+ 69 17162
= 17161 17163
imp 72 17164
all 17165
* 5 11701
+ 59 17052
= 17167 17168
ind 72
* 17 11671
= 17171 1
= 69 1
+ 59 0
+ 69 0
= 17175 17097
refl 17174
law 17177
subst 17176 0 17052 17066 17178
= 1 17175
add0 59
law 17181
subst 17180 17174 59 17182 17178
subst 17173 17174 17168 17179 17183
= 17171 70
refl 17167
law 17186
subst 17185 11701 1 11705 17187
subst 17172 59 17168 17184 17188
mp 17169 17170 17189
* 112 16269
= 17191 1
* 17 9
s 18
* 112 17194
= 17195 1
+ 68 17
* 112 18
+ 17198 112
= 17199 1
+ 71 17
+ 934 148
+ 17202 112
= 17203 1
+ 70 17
+ 69 17205
+ 148 112
+ 934 17207
+ 934 1
= 17208 17209
* 112 6
= 1 17211
mulS 17 1
law 17213
refl 17162
law 17215
subst 17212 17162 17205 17214 17216
refl 17206
law 17218
subst 17210 17205 17162 17217 17219
+ 17202 1
+ 934 5228
= 17221 17222
+ 4138 5
+ 17224 1
+ 4138 8
= 17225 17226
all 17227
spec 23 69 1671
spec 17228 70 17229
spec 17223 17 17230
subst 17204 17206 17163 17220 17231
= 17199 4535
refl 17197
law 17234
subst 17233 68 71 1671 17235
subst 17200 17201 17163 17232 17236
mulS 17 8
law 17238
subst 17196 17197 17163 17237 17239
= 17191 882
addS 5 1
law 17242
refl 17161
law 17244
subst 17241 16256 9 17243 17245
subst 17192 17193 17163 17240 17246
intro 17247
gen 17248
mp 17166 17190 17249
gen 17250
gen 17251
mp 75 17160 17252
intro 17253
= 17040 14604
imp 65 17255
all 17256
= 17046 48
ind 65
= 17052 1
* 0 5
= 1 17261
spec 49 1 1671
refl 48
law 17264
subst 17262 48 0 17263 17265
subst 17260 0 48 17266 17056
mp 17258 17259 17267
= 17086 1
= 17083 1
+ 64 5
* 6 17
= 1 17272
spec 62 1 1671
spec 61 5 17274
refl 14604
law 17276
subst 17273 14604 17271 17275 17277
= 17083 42
refl 17081
law 17280
subst 17279 59 64 1671 17281
subst 17270 17271 14604 17278 17282
subst 17269 17081 14604 17283 17089
intro 17284
gen 17285
mp 17257 17268 17286
gen 17287
mp 67 17254 17288
intro 17289
* 6 193
+ 17040 193
= 17291 17292
imp 61 17293
all 17294
+ 17046 0
= 14745 17296
ind 61
= 14749 1
+ 17052 0
= 1 17300
add0 17046
law 17302
refl 17296
law 17304
subst 17301 17296 17046 17303 17305
subst 2307 17046 17296 17306 17059
subst 17299 0 17296 17307 14753
mp 17297 17298 17308
* 168 6
= 17310 1
+ 11925 168
= 17312 1
+ 60 6
+ 69 5
+ 17315 168
= 17316 1
+ 60 5
s 17318
+ 17315 17
s 17320
= 17321 1
+ 17081 1
s 17323
+ 17083 5
s 17325
= 17326 1
+ 17081 193
+ 17083 6
= 17329 16258
refl 17328
law 17331
subst 17330 17081 17040 17092 17332
= 1 17329
addS 17081 1
law 17335
subst 17334 17328 17324 17336 17332
subst 17327 17328 17292 17333 17337
= 17321 193
+ 17315 1
+ 17097 5
= 17340 17341
+ 1020 1
+ 17209 5
= 17343 17344
all 17345
spec 29 59 1671
spec 17346 1 17347
spec 17342 5 17348
refl 17319
law 17350
subst 17339 17318 17323 17349 17351
subst 17322 17324 17292 17338 17352
addS 60 5
law 17354
subst 17317 17319 17292 17353 17355
= 17312 16261
subst 17357 58 60 1671 14873
subst 17313 17314 17292 17356 17358
mulS 6 1
law 17360
subst 17311 14871 17292 17359 17361
intro 17362
gen 17363
mp 17295 17309 17364
gen 17365
mp 63 17290 17366
intro 17367
* 51 193
= 17369 193
imp 56 17370
all 17371
* 51 0
= 17373 0
ind 56
mul0 51
law 17376
mp 17374 17375 17377
* 51 6
= 17379 1
+ 55 51
+ 218 51
= 17382 1
+ 55 0
s 17384
+ 218 0
s 17386
= 17387 1
subst 13719 55 1 1671 13721
= 17387 193
add0 55
law 17391
refl 17385
law 17393
subst 17390 17384 55 17392 17394
subst 17388 13712 193 17389 17395
addS 55 0
law 17397
subst 17383 17385 193 17396 17398
mulS 51 1
law 17400
subst 17380 17381 193 17399 17401
intro 17402
gen 17403
mp 17372 17378 17404
mp 57 17368 17405
intro 17406
= 9119 1
+ 17046 1
+ 17052 5
= 17410 1
= 17410 13
refl 17409
law 17413
subst 17412 17046 0 17056 17414
subst 17411 2 1 17026 17415
mulS 1 0
law 17417
subst 17408 17409 1 17416 17418
gen 17419
mp 54 17407 17420
intro 17421
* 0 193
= 17423 0
imp 49 17424
all 17425
* 0 0
= 17427 0
ind 49
mul0 0
law 17430
mp 17428 17429 17431
* 0 6
= 17433 1
+ 48 0
+ 17261 0
= 17436 1
add0 48
law 17438
subst 17437 48 0 1671 17439
mulS 0 1
law 17441
subst 17434 17435 0 17440 17442
intro 17443
gen 17444
mp 17426 17432 17445
mp 50 17422 17446
intro 17447
= 113 25
imp 17449 5027
= 128 8
= 127 5
imp 17451 17452
all 17453
spec 40 17 1671
spec 17454 5 17455
spec 17450 1 17456
= 135 1
= 16317 1
spec 14 5 11697
subst 17459 13 8 17460 1671
subst 17458 42 8 17461 16353
mp 36 17457 17462
intro 17463
gen 17464
gen 17465
gen 17466
mp 47 17448 17467
intro 17468
+ 17 193
= 17470 16256
imp 17471 37
imp 38 17472
all 17473
= 11671 11701
imp 17475 104
ind 38
subst 17006 11701 1 11705 1671
subst 4872 11671 1 17478 16274
intro 17479
mp 17476 17477 17480
= 16312 9
inj 25 8
law 17483
+ 112 6
= 17485 1
subst 17486 16256 9 17243 1671
= 1 17485
addS 17 1
law 17489
refl 17470
law 17491
subst 17488 17470 16312 17490 17492
subst 16315 17470 9 17487 17493
mp 17482 17484 17494
mp 36 1671 17495
intro 17496
intro 17497
gen 17498
mp 17474 17481 17499
gen 17500
gen 17501
mp 41 17469 17502
intro 17503
+ 112 18
= 17505 1
+ 17120 5
= 17507 1
+ 9077 1
+ 17 112
+ 17510 1
= 17511 9805
spec 9025 17 9026
spec 17512 1 17513
= 17507 13
spec 4536 5 4537
refl 19
law 17517
subst 17515 18 9077 17516 17518
subst 17508 17509 31 17514 17519
= 1 17507
+ 17120 1
= 17522 9804
spec 4591 5 4592
spec 17523 1 17524
subst 17521 19 20 17525 17518
subst 17506 19 31 17520 17526
gen 17527
gen 17528
gen 17529
mp 35 17504 17530
intro 17531
+ 17 13
+ 135 17
= 1 17534
spec 4591 1 4592
spec 9024 5 17536
refl 26
law 17538
subst 17535 26 17533 17537 17539
= 17505 113
refl 20
law 17542
subst 17541 8 13 9325 17543
subst 17506 17533 26 17540 17544
subst 17508 20 26 17545 17525
gen 17546
gen 17547
gen 17548
mp 30 17532 17549
intro 17550
+ 18 193
+ 17 16256
= 17552 17553
imp 21 17554
all 17555
+ 8 0
+ 5 11701
= 17557 17558
ind 21
+ 18 0
= 17561 1
= 18 25
= 1 11671
refl 11701
law 17565
subst 17564 11701 1 11705 17566
refl 8
law 17568
subst 17563 1 11701 17567 17569
add0 8
law 17571
subst 17562 8 17558 17570 17572
mp 17559 17560 17573
+ 17120 6
= 17575 1
s 19
s 17507
= 17578 1
s 20
s 17505
= 17581 1
+ 17 9
+ 112 17194
= 17584 113
= 1 16269
subst 17586 16256 9 17243 16285
refl 17583
law 17588
subst 17585 9 16256 17587 17589
= 1 17584
addS 17 8
law 17592
subst 17591 17583 17580 17593 17589
subst 17582 17583 17553 17590 17594
= 17578 193
refl 17577
law 17597
subst 17596 19 20 1671 17598
subst 17579 17580 17553 17595 17599
addS 18 1
law 17601
subst 17576 17577 17553 17600 17602
intro 17603
gen 17604
mp 17556 17574 17605
gen 17606
gen 17607
mp 24 17551 17608
intro 17609
= 16256 11643
imp 14 17611
all 17612
= 11701 2
ind 14
+ 0 5
= 1 17616
refl 2
law 17618
subst 17617 2 1 17026 17619
subst 17004 1 2 17620 11705
mp 17614 17615 17621
= 17194 1
s 13
= 1 11646
spec 11 1 1671
spec 10 5 17626
subst 17625 11643 17624 17627 11717
= 17194 193
refl 9
law 17630
subst 17629 8 13 1671 17631
subst 17623 17624 11643 17628 17632
subst 16270 9 11643 17633 17243
intro 17634
gen 17635
mp 17613 17622 17636
gen 17637
mp 16 17610 17638
intro 17639
+ 6 193
s 16256
= 17641 17642
imp 10 17643
all 17644
+ 193 0
= 17646 11702
ind 10
+ 6 0
= 17649 1
subst 16210 1 11701 17567 16232
add0 193
law 17652
subst 17650 193 11702 17651 17653
mp 17647 17648 17654
+ 168 6
= 17656 1
s 7
s 11649
= 17659 1
s 9
s 17194
= 17662 193
refl 17661
law 17664
subst 17663 9 16256 17587 17665
= 17659 193
refl 17658
law 17668
subst 17667 7 9 1671 17669
subst 17660 17661 17642 17666 17670
addS 6 1
law 17672
subst 17657 17658 17642 17671 17673
intro 17674
gen 17675
mp 17645 17655 17676
gen 17677
mp 12 17640 17678
intro 17679
+ 0 193
= 17681 193
imp 3 17682
all 17683
+ 0 0
= 17685 0
ind 3
add0 0
law 17688
mp 17686 17687 17689
+ 0 6
= 17691 1
s 2
s 17616
= 17694 193
refl 17693
law 17696
subst 17695 2 1 1671 17697
addS 0 1
law 17699
subst 17692 17693 193 17698 17700
intro 17701
gen 17702
mp 17684 17690 17703
mp 4 17680 17704"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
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
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))))) :=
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
