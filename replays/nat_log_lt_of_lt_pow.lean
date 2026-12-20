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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
v n2
* 0 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 0
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 0 36
+ 42 8
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n8
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 0 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 0
v n5
s 77
* 78 8
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 0 80
+ 85 34
= 15 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 74 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
= 26 8
imp 106 3
all 107
imp 108 3
imp 105 109
all 110
+ 41 0
= 112 5
imp 113 3
all 114
imp 115 3
imp 116 2
= 8 1
imp 118 2
= 7 41
imp 120 3
all 121
imp 122 3
+ 5 0
= 124 15
imp 125 3
all 126
imp 127 3
v n6
= 26 129
imp 130 3
all 131
imp 132 3
v n9
* 8 134
s 135
+ 136 0
= 137 57
imp 138 3
all 139
imp 140 3
+ 62 135
= 41 142
imp 143 3
all 144
imp 145 3
imp 146 3
imp 141 147
imp 148 3
imp 50 149
imp 133 150
all 151
all 152
s 41
* 154 8
s 155
= 76 156
imp 157 3
all 158
imp 159 3
* 0 156
+ 161 34
= 15 162
imp 163 3
all 164
imp 165 3
imp 166 3
imp 160 167
imp 168 3
imp 169 3
imp 153 170
imp 171 3
imp 172 3
imp 24 173
imp 174 3
imp 175 3
all 176
imp 177 3
imp 178 3
all 179
imp 180 3
+ 8 0
= 182 34
imp 183 3
all 184
imp 185 3
* 8 77
= 76 187
imp 188 3
all 189
imp 190 3
imp 191 3
imp 186 192
imp 193 3
imp 194 3
imp 181 195
imp 196 3
imp 197 3
all 198
imp 199 3
imp 128 200
imp 123 201
imp 202 3
imp 119 203
imp 204 3
imp 205 3
imp 117 206
imp 207 3
= 33 34
imp 209 3
all 210
imp 211 3
imp 208 212
all 213
imp 111 214
imp 4 215
all 216
all 217
all 218"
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
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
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
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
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
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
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
imp 756 251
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
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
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
imp 232 876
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
= 217 112
imp 894 89
all 895
imp 896 89
= 113 51
imp 898 89
all 899
imp 900 89
imp 901 191
= 5 0
imp 903 191
* 5 747
s 905
+ 906 1
= 907 258
imp 908 89
all 909
imp 910 89
+ 263 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 251 919
imp 740 920
all 921
all 922
imp 923 834
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 5 127
= 722 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 337 940
imp 941 89
imp 942 89
imp 934 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 298 948
imp 897 949
imp 950 89
imp 904 951
imp 952 89
imp 953 89
imp 902 954
imp 955 89
imp 956 948
imp 298 957
imp 897 958
all 959
all 960
all 961
= 70 5
imp 963 89
all 964
imp 965 89
imp 192 108
imp 966 967
all 968
all 969
* 5 569
s 971
+ 972 1
= 973 258
imp 974 89
all 975
imp 976 89
+ 263 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 251 985
imp 236 986
all 987
all 988
= 722 219
imp 990 89
all 991
imp 992 89
+ 224 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 232 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 722 859
imp 1018 89
all 1019
imp 1020 89
+ 864 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 853 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 576
imp 1042 89
all 1043
imp 1044 89
imp 1045 920
all 1046
all 1047
* 620 5
s 1049
= 722 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 232 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 619 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 232 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 780
s 1118
+ 1119 1
= 1120 258
imp 1121 89
all 1122
imp 1123 89
+ 263 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 251 1132
imp 740 1133
all 1134
all 1135
imp 1136 834
imp 1137 89
imp 1138 89
imp 232 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 747 569
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 252 112
s 1156
+ 1157 1
+ 569 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 232 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 845 1190
all 1191
all 1192
all 1193
= 169 747
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 846 5
s 1202
= 619 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 232 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 966
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 845 302
all 1251
all 1252
imp 302 1253
all 1254
= 289 252
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 252
imp 1269 89
all 1270
imp 1271 89
+ 252 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
+ 263 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 251 1297
imp 1198 1298
all 1299
all 1300
= 722 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 232 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 252
imp 1326 89
all 1327
imp 1328 89
+ 620 1
= 1330 971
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
all 1341
imp 1342 89
imp 417 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 421
imp 432 1352
imp 1351 1353
imp 417 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 956 191
imp 901 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 619 5
imp 1378 89
all 1379
imp 1380 89
= 722 17
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
imp 1147 1386
imp 1351 1387
imp 417 1388
all 1389
all 1390
all 1391
all 1392
all 1393
imp 1201 1314
imp 1395 89
imp 1396 89
imp 232 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 740 1298
all 1408
all 1409
imp 1410 834
imp 1411 89
imp 1412 89
imp 232 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
hyp
spec 892 112 1425
spec 1424 17 1426
= 169 127
imp 1428 89
all 1429
imp 1430 89
= 722 5
imp 1432 89
all 1433
imp 1434 89
imp 1277 903
imp 1278 903
imp 1045 1298
all 1438
all 1439
imp 1440 1064
imp 1441 89
imp 1442 89
imp 232 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 619 971
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 421 1456
imp 1457 89
imp 1458 89
imp 1451 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 550 1464
imp 1272 1465
imp 1466 89
imp 1437 1467
imp 1468 89
imp 1469 89
imp 1436 1470
imp 1471 89
+ 569 1
= 1473 51
imp 1474 89
all 1475
imp 1476 89
imp 1477 1278
= 217 569
imp 1479 89
all 1480
imp 1481 89
v n11
* 5 1483
s 1484
+ 1485 1
= 1486 258
imp 1487 89
all 1488
imp 1489 89
+ 263 1484
= 127 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 251 1498
imp 1198 1499
all 1500
all 1501
imp 1502 1314
imp 1503 89
imp 1504 89
imp 232 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 1330 815
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1329 1518
imp 1519 89
imp 1520 89
imp 1513 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 417 1526
imp 1482 1527
imp 1528 89
imp 1281 1529
imp 1530 89
imp 1531 89
imp 1478 1532
imp 1533 89
= 169 780
imp 1535 89
all 1536
imp 1537 89
imp 1538 1298
all 1539
all 1540
s 576
* 1542 5
s 1543
= 722 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 112
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1541 1558
imp 1559 89
imp 1560 89
imp 232 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 722 252
imp 1570 89
all 1571
imp 1572 89
imp 1381 1573
imp 1569 1574
imp 1534 1575
imp 417 1576
+ 576 1
= 1578 51
imp 1579 89
all 1580
imp 1581 89
imp 1582 1280
= 127 0
imp 1584 1280
= 217 576
imp 1586 89
all 1587
imp 1588 89
v n12
* 5 1590
s 1591
+ 1592 1
= 1593 258
imp 1594 89
all 1595
imp 1596 89
+ 263 1591
= 127 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
imp 251 1605
imp 1538 1606
all 1607
all 1608
imp 1609 1558
imp 1610 89
imp 1611 89
imp 232 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 8 569
imp 1621 89
all 1622
imp 1623 89
+ 846 1
= 1625 905
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
imp 1632 89
imp 1620 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1259 1638
imp 1589 1639
imp 1640 89
imp 1585 1641
imp 1642 89
imp 1643 89
imp 1583 1644
imp 1645 89
imp 740 1499
all 1647
all 1648
imp 1649 834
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
= 1330 5
imp 1661 89
all 1662
imp 1663 89
= 619 17
imp 1665 89
all 1666
imp 1667 89
imp 1664 1668
imp 1660 1669
imp 1646 1670
imp 1259 1671
all 1672
= 289 569
imp 1674 89
all 1675
imp 1676 89
+ 747 1
= 1678 51
imp 1679 89
all 1680
imp 1681 89
imp 1682 1278
= 252 0
imp 1684 1278
= 217 747
imp 1686 89
all 1687
imp 1688 89
v n13
* 5 1690
s 1691
+ 1692 1
= 1693 258
imp 1694 89
all 1695
imp 1696 89
+ 263 1691
= 127 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 251 1705
imp 1198 1706
all 1707
all 1708
imp 1709 1314
imp 1710 89
imp 1711 89
imp 232 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 8 576
imp 1721 89
all 1722
imp 1723 89
+ 1542 1
= 1725 1118
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 89
imp 1720 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1689 1739
imp 1740 89
imp 1685 1741
imp 1742 89
imp 1743 89
imp 1683 1744
imp 1745 89
imp 740 1606
all 1747
all 1748
imp 1749 834
imp 1750 89
imp 1751 89
imp 232 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
= 1625 5
imp 1761 89
all 1762
imp 1763 89
imp 1764 1385
imp 1760 1765
imp 1746 1766
imp 1677 1767
all 1768
all 1769
+ 780 1
= 1771 51
imp 1772 89
all 1773
imp 1774 89
imp 1775 1278
= 217 780
imp 1777 89
all 1778
imp 1779 89
v n14
* 5 1781
s 1782
+ 1783 1
= 1784 258
imp 1785 89
all 1786
imp 1787 89
+ 263 1782
= 127 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
imp 251 1796
imp 1198 1797
all 1798
all 1799
imp 1800 1314
imp 1801 89
imp 1802 89
imp 232 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 1330 1283
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1329 1816
imp 1817 89
imp 1818 89
imp 1811 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 417 1824
imp 1780 1825
imp 1826 89
imp 1281 1827
imp 1828 89
imp 1829 89
imp 1776 1830
imp 1831 89
imp 740 1706
all 1833
all 1834
imp 1835 834
imp 1836 89
imp 1837 89
imp 232 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 1386
imp 1832 1847
imp 417 1848
all 1849
all 1850
all 1851
spec 1393 127 1425
spec 1852 17 1853
spec 1770 5 1854
spec 1673 112 1855
spec 1577 1 1856
= 0 17
imp 1858 89
= 2 112
imp 1860 89
all 1861
imp 1862 89
= 0 1
imp 1864 89
imp 1865 302
imp 97 1866
spec 210 0 1425
spec 1867 17 1868
spec 97 17 1425
mp 1863 1869 1870
refl 0
law 1872
subst 191 0 17 1425 1873
mp 1278 1425 1874
intro 1875
mp 1859 1871 1876
mp 550 1857 1877
mp 1472 1878 1425
mp 1405 1879 1425
imp 1569 1381
spec 1881 1 1425
mp 1405 1882 1425
mp 1435 1880 1883
mp 1431 1425 1884
intro 1885
gen 1886
mp 1407 1427 1887
intro 1888
dne 1889
intro 1890
gen 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
intro 1897
imp 432 89
imp 345 480
spec 616 5 1425
spec 1900 17 1901
= 619 127
imp 1903 89
all 1904
imp 1905 89
spec 181 112 1425
= 1330 17
imp 1908 89
all 1909
imp 1910 89
imp 108 1664
imp 1911 1912
= 1625 17
imp 1914 89
all 1915
imp 1916 89
imp 108 1764
imp 1917 1918
all 1919
spec 125 356 1425
spec 1920 1 1921
spec 1913 112 1922
mp 1381 1923 1425
imp 1477 1280
imp 1538 1499
all 1926
all 1927
imp 1928 1558
imp 1929 89
imp 1930 89
imp 232 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 1625 815
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1624 1944
imp 1945 89
imp 1946 89
imp 1939 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1259 1952
imp 1482 1953
imp 1954 89
imp 1585 1955
imp 1956 89
imp 1957 89
imp 1925 1958
imp 1959 89
= 113 127
imp 1961 89
all 1962
imp 1963 89
imp 1451 1329
imp 1964 1965
imp 1960 1966
imp 1259 1967
imp 1582 1584
imp 1684 1584
= 169 1282
imp 1971 89
all 1972
imp 1973 89
imp 1974 1606
all 1975
all 1976
s 747
* 1978 5
s 1979
= 722 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 112
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 89
imp 1977 1994
imp 1995 89
imp 1996 89
imp 232 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
= 1725 905
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 1724 2010
imp 2011 89
imp 2012 89
imp 2005 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1677 2018
imp 1589 2019
imp 2020 89
imp 1970 2021
imp 2022 89
imp 2023 89
imp 1969 2024
imp 2025 89
= 25 252
imp 2027 89
all 2028
imp 2029 89
imp 1660 1624
imp 2030 2031
imp 2026 2032
imp 1677 2033
all 2034
= 289 576
imp 2036 89
all 2037
imp 2038 89
= 569 0
imp 2040 1278
= 8 747
imp 2042 89
all 2043
imp 2044 89
+ 1978 1
= 2046 1118
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 2053 89
imp 1720 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2039 2059
imp 1689 2060
imp 2061 89
imp 2041 2062
imp 2063 89
imp 2064 89
imp 1683 2065
imp 2066 89
imp 1760 1724
imp 432 2068
imp 2067 2069
imp 2039 2070
all 2071
all 2072
imp 1846 421
imp 432 2074
imp 1832 2075
imp 417 2076
all 2077
all 2078
all 2079
spec 1376 127 1425
spec 2080 112 2081
spec 2073 17 2082
spec 2035 5 2083
spec 1968 1 2084
mp 417 2085 1425
mp 1351 2086 1425
mp 432 2087 1425
mp 1147 2088 1425
mp 421 1924 2089
mp 1906 1907 2090
intro 2091
mp 1899 1902 2092
intro 2093
intro 2094
intro 2095
intro 2096
gen 2097
gen 2098
gen 2099
gen 2100
gen 2101
mp 1394 1898 2102
intro 2103
imp 1277 89
imp 1482 1968
imp 1589 2034
all 2107
imp 1689 2071
all 2109
all 2110
imp 1780 2077
all 2112
all 2113
all 2114
spec 1360 127 1425
spec 2115 112 2116
spec 2111 17 2117
spec 2108 5 2118
spec 2106 1 2119
= 1473 5
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
= 7 569
imp 2126 89
all 2127
imp 2128 89
imp 2125 2129
spec 616 127 1425
spec 2130 51 2131
mp 2105 2132 1425
mp 1272 2120 2133
mp 417 2134 1425
mp 1351 2135 1425
mp 432 2136 1425
mp 1147 2137 1425
mp 421 1425 2138
intro 2139
= 1 5
imp 236 1133
all 2142
all 2143
imp 2144 1002
imp 2145 89
imp 2146 89
imp 232 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 236 1298
all 2156
all 2157
imp 2158 1002
imp 2159 89
imp 2160 89
imp 232 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 1014
spec 1016 127 1425
spec 2170 1 2171
imp 568 1298
all 2173
all 2174
* 356 5
s 2176
= 619 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 127
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
imp 2190 89
imp 2175 2191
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
= 25 0
imp 2203 89
all 2204
imp 2205 89
spec 1366 5 1425
imp 1477 191
imp 1584 191
imp 1660 1947
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1259 2214
imp 1482 2215
imp 2216 89
imp 2209 2217
imp 2218 89
imp 2219 89
imp 2208 2220
imp 2221 89
imp 2222 191
imp 1477 2223
imp 1582 191
= 722 905
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 337 2230
imp 2231 89
imp 2232 89
imp 1760 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 298 2238
imp 1589 2239
imp 2240 89
imp 904 2241
imp 2242 89
imp 2243 89
imp 2225 2244
imp 2245 89
imp 2246 191
imp 1582 2247
all 2248
spec 1371 127 1425
spec 2249 112 2250
spec 2224 17 2251
mp 1277 2252 1425
mp 1351 2253 1425
subst 121 17 0 2254 1425
mp 2206 2207 2255
subst 2202 5 0 2256 1425
mp 2155 2172 2257
refl 1
law 2259
subst 2141 1 51 2258 2260
subst 1329 51 1 2261 1425
mp 421 1425 2262
intro 2263
mp 2105 2140 2264
intro 2265
dne 2266
intro 2267
intro 2268
intro 2269
intro 2270
gen 2271
gen 2272
gen 2273
gen 2274
gen 2275
mp 1377 2104 2276
intro 2277
mp 902 1425 1425
intro 2279
intro 2280
mp 955 1425 2281
intro 2282
dne 2283
mp 901 2284 1425
intro 2285
intro 2286
gen 2287
gen 2288
gen 2289
mp 1372 2278 2290
intro 2291
spec 214 1 1425
spec 213 0 2293
mp 1365 2294 1425
spec 97 1 1425
mp 97 2295 2296
intro 2297
gen 2298
mp 1367 2292 2299
intro 2300
imp 2222 2214
imp 1259 2302
imp 1482 2303
imp 2246 2238
imp 298 2305
imp 1589 2306
all 2307
spec 961 127 1425
spec 2308 112 2309
spec 2304 17 2310
mp 1272 2311 1425
mp 417 2312 1425
mp 1351 2313 1425
= 128 17
imp 2315 89
all 2316
imp 2317 89
imp 108 692
imp 2318 2319
all 2320
spec 125 5 1425
spec 2321 1 2322
spec 123 127 2323
imp 1440 1100
imp 2325 89
imp 2326 89
imp 232 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
= 128 252
imp 2336 89
all 2337
imp 2338 89
= 1330 1203
imp 2340 89
all 2341
imp 2342 89
+ 1208 252
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2343 2349
imp 2350 89
imp 2351 89
imp 1502 2352
imp 2353 89
imp 2354 89
imp 232 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 1939 121
imp 2363 2364
imp 2339 2365
imp 2039 2366
= 289 747
imp 2368 89
all 2369
imp 2370 89
= 1273 569
imp 2372 89
all 2373
imp 2374 89
= 619 1544
imp 2376 89
all 2377
imp 2378 89
+ 1549 127
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 1609 2388
imp 2389 89
imp 2390 89
imp 232 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2005 108
imp 2399 2400
imp 2375 2401
imp 2371 2402
all 2403
= 289 780
imp 2405 89
all 2406
imp 2407 89
= 1473 112
imp 2409 89
all 2410
imp 2411 89
imp 1974 1706
all 2413
all 2414
= 619 1980
imp 2416 89
all 2417
imp 2418 89
+ 1985 127
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2415 2428
imp 2429 89
imp 2430 89
imp 232 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 1045 1706
all 2440
all 2441
imp 2442 1064
imp 2443 89
imp 2444 89
imp 232 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 108
imp 2439 2454
imp 2412 2455
imp 2408 2456
all 2457
all 2458
= 289 1282
imp 2460 89
all 2461
imp 2462 89
imp 1800 1217
imp 2464 89
imp 2465 89
imp 232 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 1045 1797
all 2475
all 2476
imp 2477 1064
imp 2478 89
imp 2479 89
imp 232 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 108
imp 2474 2489
imp 132 2490
imp 2463 2491
all 2492
all 2493
all 2494
spec 1267 252 1425
spec 2495 17 2496
spec 2459 112 2497
spec 2404 5 2498
spec 2367 1 2499
= 289 216
imp 2501 89
all 2502
imp 2503 89
= 217 5
imp 2505 89
all 2506
imp 2507 89
imp 2508 302
imp 2504 2509
imp 108 302
imp 298 2511
all 2512
spec 125 51 1425
spec 2513 216 2514
spec 2510 252 2515
spec 102 51 1425
mp 2504 2516 2517
mp 1482 2518 1425
mp 1677 2500 2519
mp 1964 2520 1425
mp 2335 2521 1425
mp 1325 2522 1425
mp 108 2324 2523
mp 1329 2524 1425
intro 2525
mp 1334 1425 1425
intro 2527
intro 2528
mp 1336 1425 2529
intro 2530
dne 2531
mp 1334 2526 2532
intro 2533
mp 1329 1425 1425
intro 2535
intro 2536
mp 1336 1425 2537
intro 2538
dne 2539
mp 1329 2534 2540
intro 2541
mp 1337 1425 1425
intro 2543
intro 2544
mp 1339 1425 2545
intro 2546
dne 2547
mp 1337 2542 2548
intro 2549
mp 1325 1425 1425
intro 2551
intro 2552
mp 1339 1425 2553
intro 2554
dne 2555
mp 1325 2550 2556
intro 2557
mp 1340 2558 1425
mp 2030 1425 2559
intro 2560
gen 2561
mp 1342 2314 2562
intro 2563
dne 2564
intro 2565
intro 2566
intro 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
gen 2573
gen 2574
mp 1361 2301 2575
intro 2576
= 311 5
imp 2578 89
all 2579
imp 2580 89
imp 192 121
imp 2581 2582
spec 969 5 1425
spec 2583 1 2584
= 1273 127
imp 2586 89
all 2587
imp 2588 89
= 1330 1544
imp 2590 89
all 2591
imp 2592 89
+ 1549 252
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 1541 2602
imp 2603 89
imp 2604 89
imp 232 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 1325 2581
imp 2613 2614
imp 2589 2615
= 1473 252
imp 2617 89
all 2618
imp 2619 89
imp 1974 1499
all 2621
all 2622
imp 2623 2428
imp 2624 89
imp 2625 89
imp 232 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 1939 966
imp 2634 2635
imp 2620 2636
all 2637
= 1578 112
imp 2639 89
all 2640
imp 2641 89
= 169 1483
imp 2643 89
all 2644
imp 2645 89
imp 2646 1606
all 2647
all 2648
s 780
* 2650 5
s 2651
= 619 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 127
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2649 2666
imp 2667 89
imp 2668 89
imp 232 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 1045 1606
all 2678
all 2679
imp 2680 1064
imp 2681 89
imp 2682 89
imp 232 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 966
imp 2677 2692
imp 2642 2693
all 2694
all 2695
imp 1709 1217
imp 2697 89
imp 2698 89
imp 232 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2453 966
imp 2707 2708
imp 132 2709
all 2710
all 2711
all 2712
spec 1249 127 1425
spec 2713 112 2714
spec 2696 17 2715
spec 2638 5 2716
spec 2616 1 2717
mp 132 2718 1425
mp 1228 2719 1425
mp 1242 2720 1425
mp 966 2585 2721
imp 302 1865
spec 189 0 1425
spec 2723 1 2724
imp 1325 302
imp 1660 302
all 2727
spec 1254 127 1425
mp 1259 2729 1425
spec 2728 17 2730
spec 2726 1 2731
mp 1242 2732 1425
mp 302 2725 2733
subst 2141 1 0 1425 2260
mp 1864 2734 2735
intro 2736
mp 192 2722 2737
intro 2738
intro 2739
intro 2740
intro 2741
gen 2742
gen 2743
gen 2744
gen 2745
gen 2746
mp 1268 2577 2747
intro 2748
imp 1041 302
all 2750
imp 1252 2751
all 2752
imp 1013 302
all 2754
ind 1252
imp 236 830
all 2757
all 2758
imp 2759 1002
imp 2760 89
imp 2761 89
imp 232 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 1014
spec 1016 5 1425
spec 2771 1 2772
mp 1013 2773 1425
subst 2141 1 51 2774 2260
spec 92 51 1425
subst 302 51 1 2775 2776
intro 2777
gen 2778
mp 2755 2756 2779
= 169 1542
imp 2781 89
all 2782
imp 2783 89
imp 2784 920
all 2785
all 2786
s 620
* 2788 5
s 2789
= 722 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 112
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2787 2804
imp 2805 89
imp 2806 89
imp 232 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
* 1 127
= 5 2816
imp 2817 89
imp 1405 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2815 2823
imp 850 1133
all 2825
all 2826
imp 2827 1030
imp 2828 89
imp 2829 89
imp 232 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
* 1 252
= 5 2839
imp 2840 89
imp 1451 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2838 2846
all 2847
spec 1086 17 1425
spec 2848 5 2849
spec 2824 1 2850
mp 1041 2851 1425
= 1 17
mp 1077 1425 1425
intro 2854
intro 2855
mp 1079 1425 2856
intro 2857
dne 2858
refl 5
law 2860
subst 2853 5 1076 2859 2861
spec 309 1 1425
spec 308 112 2863
imp 1405 302
spec 2865 1 1425
mp 1075 1425 1425
intro 2867
intro 2868
mp 1079 1425 2869
intro 2870
dne 2871
mp 1075 2866 2872
mp 302 2864 2873
mp 417 2874 1425
subst 302 1076 5 2862 2875
mp 298 1425 2876
intro 2877
gen 2878
mp 1082 2852 2879
intro 2880
dne 2881
intro 2882
gen 2883
intro 2884
gen 2885
mp 2753 2780 2886
intro 2887
gen 2888
mp 1255 2749 2889
intro 2890
imp 1660 89
all 2892
imp 1760 89
all 2894
imp 2895 89
spec 892 252 1425
spec 2896 1 2897
* 127 1
= 2899 112
imp 2900 89
all 2901
imp 2902 89
* 252 1
= 2904 5
imp 2905 89
all 2906
imp 2907 89
imp 1928 2602
imp 2909 89
imp 2910 89
imp 232 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
* 569 112
s 2920
+ 2921 1
= 2922 1544
imp 2923 89
all 2924
imp 2925 89
+ 1549 2920
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 1928 2935
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
* 576 127
s 2947
+ 2948 1
= 2949 1980
imp 2950 89
all 2951
imp 2952 89
+ 1985 2947
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 1977 2962
imp 2963 89
imp 2964 89
imp 232 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 127 5
= 2974 1
imp 2005 2975
imp 2973 2976
imp 2646 1706
all 2978
all 2979
imp 2980 2666
imp 2981 89
imp 2982 89
imp 232 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
= 722 2652
imp 2992 89
all 2993
imp 2994 89
+ 2657 112
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 3003 89
imp 2980 3004
imp 3005 89
imp 3006 89
imp 232 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 104
imp 2991 3016
all 3017
imp 2477 1100
imp 3019 89
imp 3020 89
imp 232 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 2488 104
imp 3029 3030
all 3031
all 3032
spec 1116 569 1425
spec 3033 127 3034
spec 3018 311 3035
spec 2977 17 3036
imp 568 1606
all 3038
all 3039
= 2949 2177
imp 3041 89
all 3042
imp 3043 89
+ 2182 2947
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3044 3050
imp 3051 89
imp 3052 89
imp 3040 3053
imp 3054 89
imp 3055 89
imp 232 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 1483 576
= 169 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 1606
all 3070
all 3071
* 576 112
s 3073
+ 3074 1
+ 780 252
s 3076
* 3077 5
s 3078
= 3075 3079
imp 3080 89
all 3081
imp 3082 89
* 1 3079
+ 3084 3073
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
imp 3092 89
imp 3072 3093
imp 3094 89
imp 3095 89
imp 232 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 2691 3104
+ 1590 569
= 169 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 1706
all 3111
all 3112
* 747 112
s 3114
+ 3115 1
+ 1282 127
s 3117
* 3118 5
s 3119
= 3116 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 3114
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3113 3134
imp 3135 89
imp 3136 89
imp 232 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 1846 3145
all 3146
= 1625 1980
imp 3148 89
all 3149
imp 3150 89
+ 1985 569
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 2623 3160
imp 3161 89
imp 3162 89
imp 232 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2649 3004
imp 3172 89
imp 3173 89
imp 232 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 740 1797
all 3183
all 3184
imp 3185 834
imp 3186 89
imp 3187 89
imp 232 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
+ 1690 569
= 169 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 1797
all 3202
all 3203
+ 1483 127
s 3205
* 3206 5
s 3207
= 1158 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 1156
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 3221 89
imp 3204 3222
imp 3223 89
imp 3224 89
imp 232 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3196 3233
all 3234
all 3235
imp 3182 3236
v n15
* 5 3238
s 3239
+ 3240 1
= 3241 258
imp 3242 89
all 3243
imp 3244 89
+ 263 3239
= 127 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 251 3253
imp 740 3254
all 3255
all 3256
imp 3257 834
imp 3258 89
imp 3259 89
imp 232 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 1152 3254
all 3269
all 3270
imp 3271 1176
imp 3272 89
imp 3273 89
imp 232 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3268 3282
all 3283
all 3284
imp 1846 3285
all 3286
spec 1193 569 1425
spec 3287 252 3288
spec 3237 112 3289
mp 3171 3290 1425
spec 3147 5 3291
spec 3105 1 3292
mp 1660 3293 1425
subst 3064 532 127 1425 3294
mp 2946 3037 3295
mp 2919 3296 1425
= 311 311
= 2899 2974
imp 3299 89
spec 3300 1 1425
refl 311
law 3302
mp 3298 3301 3303
intro 3304
subst 2908 311 17 3297 3305
mp 2903 1425 3306
intro 3307
gen 3308
mp 2893 2898 3309
intro 3310
dne 3311
mp 315 1425 3312
intro 3313
gen 3314
mp 131 1425 3315
intro 3316
dne 3317
intro 3318
intro 3319
intro 3320
gen 3321
gen 3322
gen 3323
gen 3324
gen 3325
mp 1250 2891 3326
intro 3327
+ 747 846
= 169 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 1133
all 3334
all 3335
+ 569 618
s 3337
* 3338 5
s 3339
= 1158 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 1156
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3336 3354
imp 3355 89
imp 3356 89
imp 232 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 2838 3365
all 3366
imp 1189 3367
all 3368
imp 236 920
all 3370
all 3371
imp 3372 1002
imp 3373 89
imp 3374 89
imp 232 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
+ 576 0
= 169 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 920
all 3389
all 3390
* 127 112
s 3392
+ 3393 1
+ 252 0
s 3395
* 3396 5
s 3397
= 3394 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 3392
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 3391 3412
imp 3413 89
imp 3414 89
imp 232 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3383 3423
all 3424
ind 1189
+ 747 0
= 169 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 1133
all 3432
all 3433
+ 569 0
s 3435
* 3436 5
s 3437
= 722 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 112
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3434 3452
imp 3453 89
imp 3454 89
imp 232 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
= 1 69
= 70 17
imp 2155 1014
spec 1016 112 1425
spec 3466 1 3467
mp 3383 3468 1425
subst 2141 1 51 3469 2260
spec 53 5 1425
subst 3465 51 1 3470 3471
refl 59
law 3473
subst 3464 59 5 3472 3474
imp 568 1133
all 3476
all 3477
= 1330 2177
imp 3479 89
all 3480
imp 3481 89
+ 2182 252
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3478 3491
imp 3492 89
imp 3493 89
imp 232 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
+ 17 0
+ 112 0
= 1 3504
add0 17
law 3506
refl 3503
law 3508
subst 3505 3503 17 3507 3509
subst 3502 17 3503 3510 1425
subst 3463 5 59 3475 3511
intro 3512
gen 3513
mp 3425 3426 3514
imp 2784 1298
all 3516
all 3517
imp 3518 2804
imp 3519 89
imp 3520 89
imp 232 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
* 1 569
= 5 3530
imp 3531 89
imp 1513 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3529 3537
imp 850 1499
all 3539
all 3540
imp 3541 1030
imp 3542 89
imp 3543 89
imp 232 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
* 1 576
= 5 3553
imp 3554 89
imp 2691 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3552 3560
all 3561
spec 1086 127 1425
spec 3562 5 3563
spec 3538 1 3564
mp 2838 3565 1425
+ 780 1542
= 169 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 1298
all 3572
all 3573
* 569 127
s 3575
+ 3576 1
+ 576 620
s 3578
* 3579 5
s 3580
= 3577 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 3575
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3594 89
imp 3574 3595
imp 3596 89
imp 3597 89
imp 232 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
+ 1282 1978
= 169 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 1499
all 3612
all 3613
s 3329
* 3615 5
s 3616
= 722 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 112
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3614 3631
imp 3632 89
imp 3633 89
imp 232 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
* 311 252
* 2974 569
= 3644 1
* 112 2839
* 127 971
= 3647 2899
subst 2853 5 2839 1425 2861
refl 3646
law 3650
subst 3648 2839 5 3649 3651
* 1 854
= 1 3647
= 3647 1
* 1076 252
* 935 1
* 5 2899
= 3657 3658
spec 86 1 1425
spec 85 112 3660
spec 3659 252 3661
= 3644 3530
= 2899 2816
spec 66 112 1425
spec 3664 1 3665
refl 3643
law 3667
subst 3663 311 1076 3666 3668
= 1 3644
* 2974 1
* 127 59
= 3671 3672
* 252 5
* 3674 1
* 252 59
= 3675 3676
all 3677
spec 86 112 1425
spec 3678 1 3679
spec 3673 252 3680
subst 3670 3643 3646 3681 3668
subst 3655 3643 3656 3669 3682
subst 3655 3656 3653 3662 3683
subst 3654 3646 3653 3684 3651
subst 3645 3656 3653 3662 3669
subst 3645 3653 3646 3685 3686
subst 3645 3646 148 3652 3687
imp 568 1499
all 3689
all 3690
* 2947 780
s 3692
+ 3693 1
= 3694 2177
imp 3695 89
all 3696
imp 3697 89
+ 2182 3692
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 3706 89
imp 3691 3707
imp 3708 89
imp 3709 89
imp 232 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
s 133
+ 127 168
+ 252 112
s 3721
= 3722 1
+ 17 127
+ 51 3724
+ 252 356
= 1 3726
= 3726 1
+ 51 17
+ 127 3729
+ 51 112
+ 252 3731
= 3732 1
+ 51 133
+ 51 3721
= 3735 289
+ 1 252
= 1273 3737
spec 15 127 1425
spec 3738 17 3739
refl 3734
law 3741
subst 3736 133 3724 3740 3742
+ 252 289
+ 51 1273
= 3744 3745
+ 569 8
+ 5 1473
= 3747 3748
all 3749
spec 34 127 1425
spec 3750 51 3751
spec 3746 17 3752
subst 3733 3734 3725 3743 3753
= 3726 1273
= 356 1
+ 17 51
+ 1 112
= 113 3758
spec 15 17 1425
spec 3759 51 3760
+ 112 51
= 1 3762
= 3762 1
s 3503
s 3504
= 3766 193
refl 3765
law 3768
subst 3767 3503 17 3507 3769
addS 17 0
law 3771
subst 3764 3765 168 3770 3772
refl 3757
law 3774
subst 3763 3757 168 3773 3775
subst 3756 3757 3729 3761 3776
refl 3720
law 3778
subst 3755 168 3729 3777 3779
subst 3728 3730 3725 3754 3780
subst 3727 3720 3725 3781 3779
+ 3724 51
+ 112 252
+ 3784 51
= 3785 1
+ 51 127
+ 17 3787
+ 112 289
+ 51 113
= 3789 3790
+ 127 8
+ 5 128
= 3792 3793
all 3794
spec 34 17 1425
spec 3795 51 3796
spec 3791 127 3797
+ 127 51
+ 17 3799
+ 252 51
+ 112 3801
= 3802 113
spec 3738 51 3739
refl 3800
law 3805
subst 3803 3799 3787 3804 3806
+ 3784 1
+ 112 1273
= 3808 3809
+ 127 5
+ 3811 1
= 3812 3792
all 3813
spec 23 17 1425
spec 3814 127 3815
spec 3810 51 3816
subst 3786 3800 3788 3807 3817
subst 3786 3788 3725 3798 3818
s 3724
= 1 3785
+ 3724 0
s 3822
+ 3784 0
s 3824
= 3825 193
add0 3724
law 3827
refl 3823
law 3829
subst 3826 3822 3724 3828 3830
addS 3724 0
law 3832
subst 3786 3823 3820 3831 3833
refl 3783
law 3835
subst 3821 3783 3820 3834 3836
= 3722 193
refl 3719
law 3839
subst 3838 133 3724 3740 3840
subst 3723 3820 3783 3837 3841
subst 3723 3783 3725 3819 3842
subst 3723 3725 3720 3782 3843
+ 780 576
= 169 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 1298
all 3850
all 3851
+ 576 252
s 3853
* 3854 5
s 3855
= 2922 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 2920
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3852 3870
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
+ 1282 747
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 1499
all 3887
all 3888
s 1148
* 3890 5
s 3891
= 722 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 112
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 232 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
s 3882
= 169 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 1499
all 3923
all 3924
* 112 780
s 3926
+ 3927 1
s 3890
* 3929 5
s 3930
= 3928 3931
imp 3932 89
all 3933
imp 3934 89
* 1 3931
+ 3936 3926
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3935 3942
imp 3943 89
imp 3944 89
imp 3925 3945
imp 3946 89
imp 3947 89
imp 232 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3917 3956
imp 850 1606
all 3958
all 3959
* 112 1282
s 3961
+ 3962 1
= 3963 859
imp 3964 89
all 3965
imp 3966 89
+ 864 3961
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3967 3973
imp 3974 89
imp 3975 89
imp 3960 3976
imp 3977 89
imp 3978 89
imp 232 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 1760 3987
all 3988
spec 887 252 1425
spec 3989 133 3990
spec 3957 311 3991
= 3075 3892
imp 3993 89
all 3994
imp 3995 89
+ 3897 3073
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 3889 4005
imp 4006 89
imp 4007 89
imp 232 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 1513 4016
spec 4017 1 1425
mp 1451 4018 1425
mp 3881 3992 4019
subst 3718 3719 3720 3844 4020
subst 3642 3643 148 3688 4021
intro 4022
mp 2840 1425 1425
intro 4024
intro 4025
mp 2842 1425 4026
intro 4027
dne 4028
mp 2840 4023 4029
intro 4030
mp 1451 1425 1425
intro 4032
intro 4033
mp 2842 1425 4034
intro 4035
dne 4036
mp 1451 4031 4037
intro 4038
mp 2843 4039 1425
mp 3606 1425 4040
intro 4041
gen 4042
mp 2845 3566 4043
intro 4044
dne 4045
intro 4046
gen 4047
intro 4048
gen 4049
mp 3369 3515 4050
intro 4051
gen 4052
gen 4053
gen 4054
mp 1194 3328 4055
intro 4056
= 619 2790
imp 4058 89
all 4059
imp 4060 89
+ 2795 127
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 89
imp 2787 4070
imp 4071 89
imp 4072 89
imp 232 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 2815 104
imp 4081 4082
all 4083
all 4084
imp 1115 4085
all 4086
= 619 219
imp 4088 89
all 4089
imp 4090 89
+ 224 127
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 89
imp 2759 4100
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
imp 2770 104
imp 4111 4112
all 4113
all 4114
ind 1115
= 17 1
imp 3383 1014
spec 1016 17 1425
spec 4118 1 4119
mp 2770 4120 1425
subst 2141 1 51 4121 2260
spec 4118 5 4119
mp 4111 4123 1425
subst 4117 51 1 4122 4124
intro 4125
intro 4126
gen 4127
gen 4128
mp 4115 4116 4129
= 17 2816
imp 4131 89
imp 1405 4132
imp 4133 89
imp 4134 89
all 4135
= 169 1978
imp 4137 89
all 4138
imp 4139 89
imp 4140 1133
all 4141
all 4142
s 846
* 4144 5
s 4145
= 722 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 112
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
imp 4159 89
imp 4143 4160
imp 4161 89
imp 4162 89
imp 232 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 1569 2841
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4171 4176
imp 850 1298
all 4178
all 4179
imp 4180 1030
imp 4181 89
imp 4182 89
imp 232 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 1045 1499
all 4192
all 4193
imp 4194 1064
imp 4195 89
imp 4196 89
imp 232 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 3532
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4191 4210
all 4211
spec 1086 112 1425
spec 4212 17 4213
spec 4177 5 4214
mp 4081 4215 1425
= 17 2839
imp 4217 89
imp 1569 4218
imp 4219 89
imp 4220 89
all 4221
= 619 4146
imp 4223 89
all 4224
imp 4225 89
+ 4151 127
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 89
imp 4143 4235
imp 4236 89
imp 4237 89
imp 232 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
= 169 2650
imp 4247 89
all 4248
imp 4249 89
imp 4250 1298
all 4251
all 4252
s 1542
* 4254 5
s 4255
= 722 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 112
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 4269 89
imp 4253 4270
imp 4271 89
imp 4272 89
imp 232 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 2623 1994
imp 4282 89
imp 4283 89
imp 232 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 3532
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4281 4297
spec 3562 112 3563
spec 4298 5 4299
mp 4246 4300 1425
= 112 17
= 127 1
* 17 569
= 4304 1
= 1 112
mp 4217 1425 1425
intro 4307
intro 4308
mp 4219 1425 4309
intro 4310
dne 4311
refl 17
law 4313
subst 4306 17 2839 4312 4314
= 4304 3530
imp 1541 2388
imp 4317 89
imp 4318 89
imp 232 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 1330 1980
imp 4328 89
all 4329
imp 4330 89
+ 1985 252
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 89
imp 2623 4340
imp 4341 89
imp 4342 89
imp 232 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4292 4117
imp 4351 4352
imp 3182 104
imp 2677 4354
all 4355
spec 4356 5 1425
spec 4353 1 4357
= 112 253
imp 4359 89
imp 4327 4360
mp 4327 1425 1425
intro 4362
intro 4363
mp 4361 1425 4364
intro 4365
dne 4366
mp 4327 4358 4367
mp 1569 1425 1425
intro 4369
intro 4370
mp 4219 1425 4371
intro 4372
dne 4373
mp 1569 4368 4374
refl 253
law 4376
subst 4316 5 1 4375 4377
subst 4305 2839 17 4315 4378
mp 4359 1425 1425
intro 4380
intro 4381
mp 4361 1425 4382
intro 4383
dne 4384
subst 4303 253 17 4379 4385
mp 4302 1425 4386
intro 4387
gen 4388
mp 4222 4301 4389
intro 4390
dne 4391
mp 37 1425 4392
intro 4393
gen 4394
mp 4136 4216 4395
intro 4396
dne 4397
intro 4398
intro 4399
gen 4400
gen 4401
intro 4402
gen 4403
mp 4087 4130 4404
gen 4405
mp 1117 4057 4406
intro 4407
imp 4136 89
= 112 2839
imp 4410 89
imp 1569 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
* 620 17
s 4417
= 7 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 5
= 112 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
all 4432
= 252 244
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 242 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
all 4443
spec 393 5 1425
spec 4444 1 4445
spec 391 112 4446
= 127 3530
imp 4448 89
imp 4292 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
spec 4452 1 1425
= 127 225
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 223 4460
imp 4461 89
= 569 244
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 242 4467
imp 4468 89
= 569 1125
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 1124 4474
imp 4475 89
imp 4469 4476
imp 1198 4477
all 4478
all 4479
= 169 1203
imp 4481 89
all 4482
imp 4483 89
+ 1208 17
= 127 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 4480 4493
imp 4494 89
imp 4495 89
imp 4462 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
spec 1567 17 1425
* 51 17
s 4503
= 217 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 51
= 112 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
* 256 127
s 4518
= 907 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 905
= 252 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 804 4532
imp 1045 4533
all 4534
all 4535
imp 4536 4432
imp 4537 89
imp 4538 89
imp 4517 4539
imp 4540 89
spec 4499 5 1425
mp 4517 1425 1425
= 722 1978
imp 4544 89
all 4545
imp 4546 89
= 7 441
imp 4548 89
all 4549
imp 4550 89
* 1 441
+ 4552 5
= 569 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
s 356
* 4561 252
s 4562
= 1120 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 1118
= 569 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
imp 4560 4576
imp 4547 4577
* 256 569
s 4579
= 1285 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 1283
= 576 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 585 4593
imp 4250 4594
all 4595
spec 4596 5 1425
spec 4578 1 4597
= 1578 1542
imp 4599 89
all 4600
imp 4601 89
= 722 747
imp 4603 89
all 4604
imp 4605 89
= 1678 5
imp 4607 89
all 4608
imp 4609 89
imp 4610 1435
imp 4606 4611
imp 108 1381
imp 1668 4613
all 4614
spec 125 6 1425
spec 4615 569 4616
spec 4612 846 4617
mp 1045 4618 1425
spec 102 569 1425
mp 4602 4619 4620
mp 2784 4598 4621
mp 804 4622 1425
intro 4623
intro 4624
gen 4625
gen 4626
mp 4536 1425 4627
mp 4431 4628 1425
intro 4629
mp 4538 4543 4630
intro 4631
mp 4541 4542 4632
intro 4633
mp 4501 4502 4634
intro 4635
mp 1569 1425 4636
* 2788 17
s 4638
= 973 4639
imp 4640 89
all 4641
imp 4642 89
* 1 4639
+ 4644 971
= 112 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
= 619 4639
imp 4653 89
all 4654
imp 4655 89
+ 4644 127
= 112 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
* 4144 112
s 4665
= 1330 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 252
= 127 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
= 7 4666
imp 4680 89
all 4681
imp 4682 89
+ 4671 5
= 127 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 4691 4303
imp 4679 4692
* 4254 127
s 4694
= 169 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 17
= 252 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 7 4695
imp 4709 89
all 4710
imp 4711 89
+ 4700 5
= 252 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 104
imp 4708 4721
all 4722
= 169 441
imp 4724 89
all 4725
imp 4726 89
+ 4552 17
= 569 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4560 104
imp 4735 4736
all 4737
all 4738
= 576 519
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 517 4744
imp 4745 89
= 576 674
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 673 4751
imp 4752 89
imp 4753 104
imp 4746 4754
all 4755
all 4756
all 4757
spec 687 17 1425
spec 4758 5 4759
spec 4739 618 4760
spec 4723 112 4761
spec 4693 2839 4762
mp 4664 4763 1425
= 1330 620
imp 4765 89
all 4766
imp 4767 89
= 1625 846
imp 4769 89
all 4770
imp 4771 89
* 846 112
s 4773
= 7 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 5
= 127 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
= 817 4666
imp 4788 89
all 4789
imp 4790 89
+ 4671 815
= 127 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4787 4799
imp 4772 4800
imp 2784 4533
all 4802
spec 4803 127 1425
spec 4801 1 4804
spec 92 618 1425
mp 4768 4805 4806
mp 4431 4807 1425
mp 4652 4764 4808
mp 4410 4637 4809
intro 4810
mp 4413 4455 4811
intro 4812
mp 4454 1425 4813
intro 4814
gen 4815
mp 4433 4447 4816
intro 4817
dne 4818
intro 4819
mp 1029 1425 1425
intro 4821
intro 4822
mp 1031 1425 4823
intro 4824
dne 4825
mp 1029 4820 4826
intro 4827
mp 853 1425 1425
intro 4829
intro 4830
mp 1031 1425 4831
intro 4832
dne 4833
mp 853 4828 4834
intro 4835
mp 1032 1425 1425
intro 4837
intro 4838
mp 1034 1425 4839
intro 4840
dne 4841
mp 1032 4836 4842
intro 4843
mp 232 1425 1425
intro 4845
intro 4846
mp 1034 1425 4847
intro 4848
dne 4849
mp 232 4844 4850
intro 4851
mp 1035 4852 1425
mp 4416 1425 4853
intro 4854
gen 4855
mp 1037 1425 4856
intro 4857
dne 4858
mp 4409 1425 4859
intro 4860
gen 4861
mp 1040 1425 4862
intro 4863
dne 4864
intro 4865
gen 4866
gen 4867
gen 4868
mp 1087 4408 4869
intro 4870
= 5 51
= 17 51
= 619 4504
imp 4874 89
all 4875
imp 4876 89
+ 4509 127
= 112 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
= 7 4504
imp 4886 89
all 4887
imp 4888 89
+ 4509 5
= 112 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
= 112 1
imp 4897 4898
imp 4885 4899
* 51 112
s 4901
= 169 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 17
= 127 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
= 7 4902
imp 4916 89
all 4917
imp 4918 89
+ 4907 5
= 127 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 104
imp 4915 4928
all 4929
= 569 519
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 517 4935
imp 4936 89
= 569 674
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 673 4942
imp 4943 89
imp 4944 104
imp 4937 4945
all 4946
all 4947
all 4948
spec 687 5 1425
spec 4949 1 4950
spec 685 0 4951
spec 4930 17 4952
spec 4900 51 4953
mp 1001 4954 1425
mp 232 4955 1425
intro 4956
mp 1001 1425 1425
intro 4958
intro 4959
mp 1003 1425 4960
intro 4961
dne 4962
mp 1001 4957 4963
intro 4964
mp 989 1425 1425
intro 4966
intro 4967
mp 1003 1425 4968
intro 4969
dne 4970
mp 989 4965 4971
intro 4972
mp 1004 1425 1425
intro 4974
intro 4975
mp 1006 1425 4976
intro 4977
dne 4978
mp 1004 4973 4979
intro 4980
mp 1006 1425 4847
intro 4982
dne 4983
mp 232 4981 4984
intro 4985
mp 1007 4986 1425
mp 4873 1425 4987
intro 4988
gen 4989
mp 1009 1425 4990
intro 4991
dne 4992
mp 4872 1425 4993
intro 4994
gen 4995
mp 1012 1425 4996
intro 4997
dne 4998
intro 4999
gen 5000
gen 5001
mp 1017 4871 5002
intro 5003
+ 148 1
= 5005 17
imp 5006 89
all 5007
imp 5008 89
= 113 148
imp 5010 89
all 5011
imp 5012 89
= 128 146
imp 5014 89
all 5015
imp 5016 89
= 147 5
imp 5018 89
all 5019
imp 5020 89
imp 5021 692
imp 5017 5022
= 1273 17
imp 5024 89
all 5025
imp 5026 89
= 1273 5
imp 5028 89
all 5029
imp 5030 89
imp 108 5031
imp 5027 5032
all 5033
spec 125 17 1425
spec 5034 70 5035
spec 5023 5 5036
= 128 2974
imp 5038 89
all 5039
imp 5040 89
imp 302 5041
spec 332 17 1425
spec 5042 1 5043
spec 1867 1 1868
mp 97 5045 2296
subst 191 0 1 1425 1873
mp 191 1425 5047
intro 5048
mp 1865 5046 5049
mp 302 5044 5050
mp 5013 5037 5051
= 148 1
imp 5053 5021
spec 110 70 1425
spec 5054 5 5055
mp 963 5056 1425
mp 5009 5052 5057
intro 5058
* 17 0
mul0 17
law 5061
= 148 311
refl 70
law 5064
subst 5063 1 0 1425 5065
subst 5053 5060 0 5062 5066
= 1 148
subst 5068 70 5 1425 5065
subst 4117 70 0 5067 5069
mp 903 1425 5070
intro 5071
mp 192 5059 5072
mp 117 1425 5073
intro 5074
gen 5075
mp 965 1425 5076
intro 5077
dne 5078
intro 5079
intro 5080
gen 5081
gen 5082
mp 970 5004 5083
intro 5084
mp 953 1425 1425
intro 5086
intro 5087
mp 955 1425 5088
intro 5089
dne 5090
mp 950 1425 1425
intro 5092
intro 5093
mp 952 5091 5094
intro 5095
dne 5096
mp 897 5097 1425
mp 298 5098 1425
intro 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
mp 962 5085 5105
intro 5106
imp 1041 89
all 5108
imp 5109 89
imp 891 5110
all 5111
imp 1013 89
all 5113
imp 5114 89
ind 891
spec 5113 51 1425
spec 287 1 1425
mp 287 5117 5118
intro 5119
mp 5115 5116 5120
imp 2815 89
all 5122
imp 5123 89
* 1 17
spec 5122 5125 1425
* 112 569
s 5127
+ 5128 1
= 5129 2790
imp 5130 89
all 5131
imp 5132 89
+ 2795 5127
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 2787 5142
imp 5143 89
imp 5144 89
imp 232 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 1075 5153
* 112 576
s 5155
+ 5156 1
= 5157 859
imp 5158 89
all 5159
imp 5160 89
+ 864 5155
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 2827 5170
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
imp 1147 5181
all 5182
spec 887 17 1425
spec 5183 5 5184
spec 5154 1 5185
mp 845 5186 1425
mp 884 5126 5187
intro 5188
mp 5124 1425 5189
intro 5190
gen 5191
mp 890 1425 5192
intro 5193
dne 5194
intro 5195
gen 5196
mp 5112 5121 5197
gen 5198
mp 893 5107 5199
intro 5200
* 127 569
s 5202
+ 5203 1
= 5204 2790
imp 5205 89
all 5206
imp 5207 89
+ 2795 5202
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5216 89
imp 2787 5217
imp 5218 89
imp 5219 89
imp 232 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
* 252 576
s 5229
+ 5230 1
= 5231 4146
imp 5232 89
all 5233
imp 5234 89
+ 4151 5229
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 4143 5244
imp 5245 89
imp 5246 89
imp 232 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 7 438
imp 5256 89
all 5257
imp 5258 89
* 1 438
+ 5260 5
= 569 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
imp 5268 251
imp 4140 5269
all 5270
all 5271
imp 5272 89
imp 5243 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 585 251
imp 4250 5281
all 5282
all 5283
imp 5284 89
imp 4269 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
* 17 127
= 780 749
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 746 5299
imp 5300 89
imp 5301 251
imp 740 5302
all 5303
all 5304
imp 5305 89
imp 736 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
all 5314
all 5315
spec 772 5 1425
spec 5316 1 5317
spec 770 356 5318
spec 5293 5294 5319
* 569 747
s 5321
+ 5322 1
= 5323 4256
imp 5324 89
all 5325
imp 5326 89
+ 4261 5321
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 4253 5336
imp 5337 89
imp 5338 89
imp 232 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
s 1282
= 169 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 1499
all 5353
all 5354
* 576 780
s 5356
+ 5357 1
s 1978
* 5359 5
s 5360
= 5358 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 5356
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 5374 89
imp 5355 5375
imp 5376 89
imp 5377 89
imp 232 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
= 112 225
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 223 5391
imp 5392 89
= 252 1290
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 1289 5398
imp 5399 89
imp 4440 5400
imp 4250 5401
all 5402
all 5403
= 112 5328
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5327 5409
imp 5410 89
imp 5411 89
imp 5404 5412
imp 5413 89
imp 5414 89
imp 5393 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
spec 5384 5 1425
spec 5418 1 1425
= 217 4902
imp 5423 89
all 5424
imp 5425 89
+ 4907 51
= 127 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
= 289 846
imp 5435 89
all 5436
imp 5437 89
= 289 1542
imp 5439 89
all 5440
imp 5441 89
* 51 127
s 5443
= 7 5444
imp 5445 89
all 5446
imp 5447 89
* 1 5444
+ 5449 5
= 252 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
imp 5457 4897
imp 5442 5458
spec 5271 0 1425
spec 5459 51 5460
spec 293 252 1425
mp 5438 5461 5462
mp 5434 5463 1425
mp 232 1425 5464
= 5 576
imp 5466 89
* 256 252
s 5468
= 1120 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 1118
= 569 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
+ 256 1
= 5483 1978
imp 5484 89
all 5485
imp 5486 89
+ 4561 1
= 5488 2650
imp 5489 89
all 5490
imp 5491 89
* 4561 569
s 5493
= 7 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 5
= 576 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
* 4561 127
s 5508
= 7 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5
= 252 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5507 5522
imp 5492 5523
* 1 747
imp 756 5268
imp 5352 5526
all 5527
spec 5528 6 1425
spec 5524 5525 5529
= 5488 6
imp 5531 89
all 5532
imp 5533 89
imp 1435 5534
spec 175 6 1425
spec 5535 576 5536
mp 1198 5537 1425
mp 5487 5530 5538
= 722 780
imp 5540 89
all 5541
imp 5542 89
* 356 569
s 5544
= 7 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 5
= 576 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
= 1285 5494
imp 5559 89
all 5560
imp 5561 89
+ 5499 1283
= 576 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5558 5570
imp 5543 5571
* 256 576
s 5573
= 1486 5574
imp 5575 89
all 5576
imp 5577 89
* 1 5574
+ 5579 1484
= 747 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5578 5585
imp 5586 89
imp 756 5587
imp 1974 5588
all 5589
spec 5590 5 1425
spec 5572 1 5591
mp 1198 5592 1425
all 5528
s 1483
= 169 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 790
all 5600
all 5601
= 722 2650
imp 5603 89
all 5604
imp 5605 89
imp 681 5558
imp 5606 5607
imp 5602 5608
s 1590
= 169 5610
imp 5611 89
all 5612
imp 5613 89
* 168 780
s 5615
= 7 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 5
= 1282 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
imp 5629 756
imp 5614 5630
all 5631
all 5632
imp 5268 756
imp 5352 5634
imp 5633 5635
all 5636
* 168 1282
s 5638
= 7 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5
= 1483 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
imp 5652 789
imp 568 5653
all 5654
all 5655
imp 585 789
imp 797 5657
imp 5656 5658
all 5659
all 5660
* 168 1483
s 5662
= 7 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 5
= 1590 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
= 1282 578
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 575 5681
imp 5682 89
imp 5676 5683
imp 568 5684
all 5685
all 5686
= 747 700
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 698 5692
imp 5693 89
imp 5694 5629
imp 797 5695
imp 5687 5696
all 5697
all 5698
all 5699
* 168 1590
s 5701
= 7 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 5
= 1690 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 5715 585
imp 568 5716
all 5717
all 5718
imp 804 5652
imp 797 5720
imp 5719 5721
all 5722
all 5723
all 5724
all 5725
= 1781 782
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 779 5731
imp 5732 89
imp 5733 585
imp 568 5734
all 5735
all 5736
= 1590 578
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 575 5742
imp 5743 89
imp 804 5744
imp 797 5745
imp 5737 5746
all 5747
all 5748
all 5749
all 5750
all 5751
spec 813 252 1425
spec 5752 127 5753
spec 5726 112 5754
spec 5700 17 5755
spec 5661 1542 5756
spec 5637 5 5757
spec 5609 1 5758
mp 5594 5759 1425
mp 4140 5760 1425
mp 251 5761 1425
mp 5268 5593 5762
mp 5482 5539 5763
intro 5764
= 25 747
imp 5766 89
all 5767
imp 5768 89
imp 4117 89
imp 5770 1435
imp 121 5771
spec 210 5 1425
spec 5772 576 5773
= 722 6
imp 5775 89
all 5776
imp 5777 89
imp 5778 121
spec 325 5 1425
spec 5779 576 5780
mp 4140 5781 1425
mp 5769 5774 5782
mp 5467 5783 1425
mp 1198 5765 5784
mp 1132 1425 5785
intro 5786
* 17 1282
s 5788
+ 5789 1
s 6
* 5791 127
s 5792
= 5790 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 5788
= 252 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
subst 2853 5 576 1425 2861
s 2650
* 5808 127
s 5809
= 1285 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 1283
= 252 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
* 1978 112
s 5824
= 7 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 5
= 127 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
= 1725 5825
imp 5839 89
all 5840
imp 5841 89
+ 5830 576
= 127 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
* 2650 127
s 5851
= 2046 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 747
= 252 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
= 7 5852
imp 5866 89
all 5867
imp 5868 89
+ 5857 5
= 252 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5869 5875
imp 5876 89
= 576 1
imp 5877 5878
imp 5865 5879
* 5348 252
s 5881
= 169 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 17
= 569 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
= 7 5882
imp 5896 89
all 5897
imp 5898 89
+ 5887 5
= 569 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 104
imp 5895 5908
all 5909
= 169 5545
imp 5911 89
all 5912
imp 5913 89
+ 5550 17
= 576 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
imp 5558 104
imp 5922 5923
all 5924
all 5925
= 747 519
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 517 5931
imp 5932 89
= 747 674
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 673 5938
imp 5939 89
imp 5940 104
imp 5933 5941
all 5942
all 5943
all 5944
spec 687 112 1425
spec 5945 17 5946
spec 5926 576 5947
spec 5910 569 5948
spec 5880 1 5949
* 1978 252
s 5951
= 1725 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 576
= 569 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
= 2046 1978
imp 5966 89
all 5967
imp 5968 89
+ 2650 1
= 5970 2650
imp 5971 89
all 5972
imp 5973 89
* 2650 569
s 5975
= 7 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 5
= 576 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 5989 5877
imp 5974 5990
spec 5528 576 1425
spec 5991 569 5992
spec 92 1542 1425
mp 5969 5993 5994
mp 5965 5995 1425
mp 5850 5950 5996
= 169 482
imp 5998 89
all 5999
imp 6000 89
* 1 482
+ 6002 17
= 252 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
subst 6010 5 576 1425 1425
mp 5838 5997 6011
subst 5823 569 1 6012 1425
subst 5806 576 5 5807 6013
mp 1132 1425 6014
intro 6015
mp 5467 5787 6016
intro 6017
dne 6018
intro 6019
intro 6020
gen 6021
gen 6022
mp 4143 1425 6023
mp 5243 6024 1425
intro 6025
mp 5246 5465 6026
intro 6027
mp 5249 5422 6028
intro 6029
mp 5420 5421 6030
intro 6031
intro 6032
mp 5272 1425 1425
intro 6034
intro 6035
mp 5274 1425 6036
intro 6037
dne 6038
mp 5272 6033 6039
intro 6040
mp 5243 1425 1425
intro 6042
intro 6043
mp 5274 1425 6044
intro 6045
dne 6046
mp 5243 6041 6047
intro 6048
mp 5275 6049 1425
mp 5386 1425 6050
intro 6051
gen 6052
mp 5277 1425 6053
intro 6054
dne 6055
mp 5347 1425 6056
intro 6057
gen 6058
mp 5280 5320 6059
intro 6060
dne 6061
intro 6062
mp 736 1425 1425
intro 6064
intro 6065
mp 835 1425 6066
intro 6067
dne 6068
mp 736 6063 6069
intro 6070
mp 833 1425 1425
intro 6072
intro 6073
mp 835 1425 6074
intro 6075
dne 6076
mp 833 6071 6077
intro 6078
mp 836 1425 1425
intro 6080
intro 6081
mp 838 1425 6082
intro 6083
dne 6084
mp 836 6079 6085
intro 6086
mp 838 1425 4847
intro 6088
dne 6089
mp 232 6087 6090
intro 6091
mp 839 6092 1425
mp 5255 1425 6093
intro 6094
gen 6095
mp 841 1425 6096
intro 6097
dne 6098
mp 5228 1425 6099
intro 6100
gen 6101
mp 844 1425 6102
intro 6103
dne 6104
intro 6105
gen 6106
gen 6107
gen 6108
mp 888 5201 6109
intro 6110
* 356 576
s 6112
= 7 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 5
= 747 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
all 6127
imp 789 89
all 6129
imp 6130 89
= 1282 244
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 242 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
all 6141
spec 393 569 1425
spec 6142 252 6143
spec 6131 5 6144
= 169 6113
imp 6146 89
all 6147
imp 6148 89
+ 6118 17
= 747 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
* 618 747
s 6158
= 7 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 5
= 780 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
* 618 569
s 6173
= 169 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 17
= 576 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
= 7 6174
imp 6188 89
all 6189
imp 6190 89
+ 6179 5
= 576 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
imp 6199 104
imp 6187 6200
* 620 576
s 6202
= 169 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 17
= 747 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
= 7 6203
imp 6217 89
all 6218
imp 6219 89
+ 6208 5
= 747 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 104
imp 6216 6229
all 6230
* 356 747
s 6232
= 169 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 17
= 780 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
= 7 6233
imp 6247 89
all 6248
imp 6249 89
+ 6238 5
= 780 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 6258 104
imp 6246 6259
all 6260
all 6261
= 1282 519
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 517 6267
imp 6268 89
= 1282 674
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 673 6274
imp 6275 89
imp 6276 104
imp 6269 6277
all 6278
all 6279
all 6280
spec 687 252 1425
spec 6281 127 6282
spec 6262 17 6283
spec 6231 1 6284
spec 6201 5 6285
= 722 127
imp 6287 89
all 6288
imp 6289 89
= 619 252
imp 6291 89
all 6292
imp 6293 89
imp 6172 6199
imp 6294 6295
imp 740 5630
all 6297
spec 6298 17 1425
spec 6296 1 6299
mp 6290 6300 1425
mp 6126 6301 1425
mp 4560 6286 6302
mp 4735 6303 1425
subst 6172 1 5 6304 1425
mp 6157 1425 6305
intro 6306
gen 6307
mp 6128 6145 6308
intro 6309
dne 6310
intro 6311
intro 6312
intro 6313
gen 6314
gen 6315
gen 6316
gen 6317
gen 6318
gen 6319
gen 6320
mp 814 6111 6321
intro 6322
imp 421 341
imp 302 6324
all 6325
+ 252 17
+ 6327 1
= 6328 5
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 89
imp 302 6336
imp 6337 89
imp 6338 89
all 6339
+ 569 112
+ 6341 1
= 6342 5
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 344 6347
imp 6348 89
imp 6349 89
imp 302 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
spec 354 113 1425
spec 6355 5 6356
imp 789 251
imp 1045 6358
all 6359
all 6360
imp 6361 89
imp 1099 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 756 707
imp 740 6371
all 6372
all 6373
imp 6374 89
all 6375
imp 1329 341
imp 302 6377
all 6378
imp 789 707
imp 1045 6380
all 6381
all 6382
imp 6383 89
all 6384
imp 6385 89
imp 2124 6386
imp 6379 6387
imp 302 6388
= 1578 5
imp 6390 89
all 6391
imp 6392 89
imp 5629 707
imp 568 6394
all 6395
all 6396
imp 6397 89
all 6398
imp 6399 89
imp 6393 6400
imp 344 6401
imp 302 6402
all 6403
= 1483 578
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 575 6409
imp 6410 89
imp 6411 707
imp 568 6412
all 6413
all 6414
imp 6415 89
all 6416
imp 6417 89
imp 4610 6418
imp 344 6419
imp 302 6420
all 6421
all 6422
spec 720 127 1425
spec 6423 112 6424
spec 6404 17 6425
spec 6389 1 6426
mp 302 6427 1425
mp 6326 6428 1425
= 1273 6327
imp 6430 89
all 6431
imp 6432 89
= 1473 6341
imp 6434 89
all 6435
imp 6436 89
imp 6346 2124
imp 6437 6438
= 1578 17
imp 6440 89
all 6441
imp 6442 89
imp 108 6393
imp 6443 6444
all 6445
spec 125 127 1425
spec 6446 3811 6447
spec 6439 1 6448
= 3811 3811
spec 6431 5 1425
refl 3811
law 6452
mp 6450 6451 6453
intro 6454
mp 6433 6449 6455
mp 6332 6456 1425
mp 5031 6429 6457
imp 5629 251
imp 1198 6459
all 6460
all 6461
imp 6462 89
imp 2351 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
* 620 112
s 6472
= 619 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 127
= 5 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
= 127 5261
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 5259 6491
imp 6492 89
= 112 5261
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 5259 6498
imp 6499 89
imp 6493 6500
imp 1045 6501
all 6502
all 6503
imp 6504 89
imp 6486 6505
imp 6506 89
imp 6507 89
all 6508
imp 1329 473
imp 302 6510
all 6511
imp 1624 554
imp 302 6513
all 6514
* 846 127
s 6516
= 169 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 17
= 5 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
= 252 578
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 575 6535
imp 6536 89
imp 6537 592
imp 1198 6538
all 6539
all 6540
imp 6541 89
imp 6530 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 337 6547
imp 6515 6548
imp 550 6549
imp 337 425
imp 302 6551
all 6552
= 5 4728
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 4727 6558
imp 6559 89
= 569 749
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 746 6565
imp 6566 89
= 112 749
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 746 6572
imp 6573 89
imp 6567 6574
imp 568 6575
all 6576
all 6577
imp 6578 89
imp 6560 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 421 6584
imp 6553 6585
imp 417 6586
all 6587
spec 608 1 1425
spec 607 5 6589
spec 6588 112 6590
spec 6550 17 6591
mp 298 6592 1425
mp 6512 6593 1425
= 6342 17
imp 6595 89
all 6596
imp 6597 89
= 113 6341
imp 6599 89
all 6600
imp 6601 89
+ 576 127
= 128 6603
imp 6604 89
all 6605
imp 6606 89
+ 6603 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
imp 6612 692
imp 6607 6613
spec 5034 6327 5035
spec 6614 5 6615
+ 17 252
= 6617 6327
spec 6600 252 1425
spec 3759 252 3760
mp 6618 6619 6620
intro 6621
mp 6602 6616 6622
mp 6598 6623 1425
mp 117 6594 6624
= 1625 1544
imp 6626 89
all 6627
imp 6628 89
+ 1549 569
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 5652 251
imp 1538 6638
all 6639
all 6640
imp 6641 89
imp 6637 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
spec 6648 1 1425
imp 789 6500
imp 1045 6652
all 6653
all 6654
imp 6655 89
imp 6486 6656
imp 6657 89
spec 6466 17 1425
mp 6486 1425 1425
= 252 5551
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 5549 6665
imp 6666 89
= 127 5551
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 5549 6672
imp 6673 89
imp 6667 6674
imp 4606 6675
= 252 749
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 746 6681
imp 6682 89
imp 6567 6683
imp 1538 6684
all 6685
spec 6686 5 1425
spec 6676 1 6687
mp 1045 6688 1425
* 356 780
s 6690
= 7 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 5
= 1282 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
imp 6704 6667
imp 4606 6705
imp 5652 6567
imp 1538 6707
all 6708
spec 6709 5 1425
spec 6706 1 6710
mp 1045 6711 1425
mp 789 6712 1425
mp 6493 6689 6713
intro 6714
intro 6715
gen 6716
gen 6717
mp 6655 6660 6718
intro 6719
mp 6658 6659 6720
intro 6721
mp 6468 6651 6722
intro 6723
intro 6724
mp 6504 1425 1425
intro 6726
intro 6727
mp 6506 1425 6728
intro 6729
dne 6730
mp 6504 6725 6731
intro 6732
intro 6660
intro 6734
mp 6506 1425 6735
intro 6736
dne 6737
mp 6486 6733 6738
intro 6739
mp 6507 6740 1425
mp 6650 1425 6741
intro 6742
gen 6743
mp 6509 6625 6744
intro 6745
dne 6746
mp 6471 1425 6747
intro 6748
gen 6749
mp 6376 6458 6750
intro 6751
dne 6752
intro 6753
mp 6332 1425 1425
intro 6755
intro 6756
mp 6334 1425 6757
intro 6758
dne 6759
mp 6332 6754 6760
intro 6761
mp 6326 1425 1425
intro 6763
intro 6764
mp 6334 1425 6765
intro 6766
dne 6767
mp 6326 6762 6768
intro 6769
mp 6335 1425 1425
intro 6771
intro 6772
mp 6337 1425 6773
intro 6774
dne 6775
mp 6335 6770 6776
intro 6777
mp 302 1425 1425
intro 6779
intro 6780
mp 6337 1425 6781
intro 6782
dne 6783
mp 302 6778 6784
intro 6785
mp 6338 6786 1425
mp 6370 1425 6787
intro 6788
gen 6789
mp 6340 6357 6790
intro 6791
dne 6792
gen 6793
gen 6794
gen 6795
gen 6796
mp 773 6323 6797
intro 6798
imp 756 6500
imp 1431 6800
all 6801
all 6802
imp 6803 89
all 6804
imp 6805 89
imp 337 6806
all 6807
= 25 17
imp 6809 89
all 6810
imp 6811 89
spec 6807 5 1425
spec 92 5 1425
mp 6812 6813 6814
intro 6815
= 169 618
imp 6817 89
all 6818
imp 6819 89
imp 6820 6800
all 6821
all 6822
imp 6823 89
all 6824
imp 6825 89
imp 480 6826
imp 6807 6827
all 6828
= 2 17
imp 6830 89
all 6831
imp 6832 89
imp 236 708
all 6834
all 6835
imp 6836 89
all 6837
imp 6838 89
imp 6833 6839
ind 6807
= 0 244
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 242 6846
imp 6847 89
imp 5268 6848
imp 236 6849
all 6850
all 6851
spec 6837 0 1425
= 169 17
imp 6854 89
all 6855
imp 6856 89
spec 181 5 1425
= 722 0
imp 6859 89
all 6860
imp 6861 89
imp 97 1435
imp 6862 6863
spec 4615 0 4616
spec 6864 5 6865
mp 236 6866 1425
spec 97 5 1425
mp 6833 6867 6868
mp 6857 6858 6869
intro 6870
dne 6871
intro 6872
intro 6873
gen 6874
gen 6875
mp 6852 6853 6876
intro 6877
intro 6878
mp 6840 6841 6879
mp 337 1425 1425
= 169 620
imp 6882 89
all 6883
imp 6884 89
imp 789 592
imp 6885 6886
all 6887
all 6888
imp 6889 89
all 6890
imp 6891 89
imp 5558 89
all 6893
imp 756 89
all 6895
imp 6896 89
= 780 244
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 242 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
all 6907
spec 393 252 1425
spec 6908 127 6909
spec 6897 5 6910
imp 5629 6574
imp 850 6912
all 6913
all 6914
imp 6915 89
all 6916
imp 6917 89
* 618 252
s 6919
= 169 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 17
= 5 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
imp 6683 6574
imp 740 6934
all 6935
all 6936
imp 6937 89
imp 6933 6938
imp 6939 89
imp 6940 89
all 6941
= 59 569
imp 6943 89
all 6944
imp 6945 89
imp 1329 6946
imp 302 6947
all 6948
* 620 569
s 6950
= 169 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 17
= 5 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
= 569 782
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 779 6969
imp 6970 89
= 112 782
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 779 6976
imp 6977 89
imp 6971 6978
imp 1045 6979
all 6980
all 6981
imp 6982 89
imp 6964 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 1329 6988
imp 6949 6989
imp 1259 6990
= 59 576
imp 6992 89
all 6993
imp 6994 89
imp 337 6995
imp 302 6996
all 6997
= 5 6150
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6149 7003
imp 7004 89
= 576 5622
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 5620 7010
imp 7011 89
= 112 5622
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 5620 7017
imp 7018 89
imp 7012 7019
imp 568 7020
all 7021
all 7022
imp 7023 89
imp 7005 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 1624 7029
imp 6998 7030
imp 1677 7031
all 7032
= 747 578
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 575 7038
imp 7039 89
imp 7040 592
imp 568 7041
all 7042
all 7043
imp 7044 89
imp 564 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 337 7050
imp 557 7051
imp 550 7052
all 7053
all 7054
spec 608 5 1425
spec 7055 112 7056
spec 7033 17 7057
spec 6991 1 7058
mp 417 7059 1425
imp 1724 6946
imp 302 7061
spec 7062 1 1425
mp 302 7063 1425
= 128 569
imp 7065 89
all 7066
imp 7067 89
imp 5031 108
imp 2030 7069
spec 125 1 1425
spec 124 112 7071
spec 7070 252 7072
mp 421 7073 1425
mp 7068 7074 1425
mp 1624 7064 7075
intro 7076
intro 7077
gen 7078
mp 428 7060 7079
= 1578 127
imp 7081 89
all 7082
imp 7083 89
imp 4610 108
imp 5769 7085
spec 124 569 7071
spec 7086 112 7087
* 618 576
s 7089
= 7 7090
imp 7091 89
all 7092
imp 7093 89
* 1 7090
+ 7095 5
= 747 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
imp 7103 2045
= 8 780
imp 7105 89
all 7106
imp 7107 89
imp 789 7108
all 7109
= 8 1282
imp 7111 89
all 7112
imp 7113 89
imp 6138 7114
all 7115
all 7116
spec 613 569 1425
spec 7117 252 7118
spec 7110 17 7119
spec 7104 1 7120
mp 5558 7121 1425
mp 1724 7088 7122
mp 7084 7123 1425
mp 421 7080 7124
imp 5652 6978
imp 2784 7126
all 7127
all 7128
imp 7129 89
all 7130
imp 7131 89
spec 7130 1 1425
= 5 252
imp 7134 89
= 722 576
imp 7136 89
all 7137
imp 7138 89
= 569 6251
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 6250 7144
imp 7145 89
= 127 6251
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 6250 7151
imp 7152 89
imp 7146 7153
imp 7139 7154
= 252 5622
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 5620 7160
imp 7161 89
imp 7012 7162
imp 1198 7163
all 7164
spec 7165 5 1425
spec 7155 1 7166
mp 740 7167 1425
* 356 1282
s 7169
= 7 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 5
= 1483 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
imp 7183 7146
imp 7139 7184
imp 5676 7012
imp 1198 7186
all 7187
spec 7188 5 1425
spec 7185 1 7189
mp 740 7190 1425
mp 5629 7191 1425
mp 6683 7168 7192
intro 7193
= 25 569
imp 7195 89
all 7196
imp 7197 89
spec 5772 252 5773
spec 5779 252 5780
mp 850 7200 1425
mp 7198 7199 7201
mp 7135 7202 1425
mp 740 7194 7203
mp 6574 1425 7204
intro 7205
* 6 747
s 7207
= 169 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 17
= 127 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
subst 2853 5 252 1425 2861
* 846 780
s 7223
= 7 7224
imp 7225 89
all 7226
imp 7227 89
* 1 7224
+ 7229 5
= 1282 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
* 1542 747
s 7238
= 7 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 5
= 127 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
= 619 7224
imp 7253 89
all 7254
imp 7255 89
+ 7229 127
= 1282 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
* 1542 1282
s 7265
= 1330 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 252
= 1483 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 7 7266
imp 7280 89
all 7281
imp 7282 89
+ 7271 5
= 1483 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 4303
imp 7279 7292
* 1978 1483
s 7294
= 169 7295
imp 7296 89
all 7297
imp 7298 89
* 1 7295
+ 7300 17
= 1590 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
= 7 7295
imp 7309 89
all 7310
imp 7311 89
+ 7300 5
= 1590 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7312 7318
imp 7319 89
imp 7320 104
imp 7308 7321
all 7322
* 356 1590
s 7324
= 169 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 17
= 1690 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
= 7 7325
imp 7339 89
all 7340
imp 7341 89
+ 7330 5
= 1690 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
imp 7350 104
imp 7338 7351
all 7352
all 7353
= 1781 519
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 517 7359
imp 7360 89
= 1781 674
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 673 7366
imp 7367 89
imp 7368 104
imp 7361 7369
all 7370
all 7371
all 7372
spec 687 780 1425
spec 7373 747 7374
spec 7354 252 7375
spec 7323 112 7376
spec 7293 1 7377
mp 7264 7378 1425
mp 7237 7379 1425
subst 7252 112 1 7380 1425
intro 7381
* 6 1282
s 7383
= 169 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 17
= 1483 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
= 1 569
refl 252
law 7399
subst 7398 252 5 7222 7400
subst 7397 5 252 7401 1425
mp 7237 7382 7402
subst 7221 252 5 7222 7403
mp 6574 1425 7404
intro 7405
mp 7135 7206 7406
intro 7407
dne 7408
intro 7409
intro 7410
gen 7411
gen 7412
mp 6915 7133 7413
intro 7414
intro 7415
mp 6937 1425 1425
intro 7417
intro 7418
mp 6939 1425 7419
intro 7420
dne 7421
mp 6937 7416 7422
intro 7423
mp 6933 1425 1425
intro 7425
intro 7426
mp 6939 1425 7427
intro 7428
dne 7429
mp 6933 7424 7430
intro 7431
mp 6940 7432 1425
mp 7132 1425 7433
intro 7434
gen 7435
mp 6942 7125 7436
intro 7437
dne 7438
mp 6918 1425 7439
intro 7440
gen 7441
mp 6894 6911 7442
intro 7443
dne 7444
mp 6892 1425 7445
intro 7446
gen 7447
mp 6805 6881 7448
intro 7449
dne 7450
intro 7451
= 25 168
imp 7453 89
all 7454
imp 7455 89
imp 186 108
imp 7456 7457
spec 124 193 7071
spec 7458 17 7459
spec 102 1 1425
mp 102 7460 7461
mp 480 7462 1425
mp 337 7452 7463
intro 7464
intro 7465
gen 7466
mp 6829 6880 7467
mp 6808 6816 7468
intro 7469
intro 7470
intro 7471
gen 7472
gen 7473
gen 7474
gen 7475
mp 721 6799 7476
intro 7477
+ 527 5
= 7479 252
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 673 7484
imp 7485 89
+ 527 17
= 7487 252
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 517 7492
imp 7493 89
= 722 6920
imp 7495 89
all 7496
imp 7497 89
* 6920 1
+ 7499 112
= 7500 569
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
= 7 6920
imp 7508 89
all 7509
imp 7510 89
+ 7499 5
= 7512 569
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7511 7517
imp 7518 89
imp 7519 4117
imp 7507 7520
* 6951 1
+ 7522 17
= 7523 576
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 6955 7528
imp 7529 89
= 7 6951
imp 7531 89
all 7532
imp 7533 89
+ 7522 5
= 7535 576
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7534 7540
imp 7541 89
imp 7542 104
imp 7530 7543
all 7544
= 644 747
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 643 7550
imp 7551 89
= 362 747
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 360 7557
imp 7558 89
imp 7559 104
imp 7552 7560
all 7561
all 7562
spec 663 127 1425
spec 7563 237 7564
spec 7545 5 7565
spec 7521 1 7566
+ 6925 5
= 569 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7511 7573
imp 7574 89
imp 7575 7519
* 571 1
+ 7577 5
= 7578 576
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 575 7583
imp 7584 89
imp 585 7585
all 7586
= 747 244
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 242 7592
imp 7593 89
= 376 747
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 242 7599
imp 7600 89
imp 7594 7601
all 7602
all 7603
spec 668 127 1425
spec 7604 112 7605
spec 7587 17 7606
spec 7576 5 7607
mp 526 7608 1425
mp 7494 7567 7609
spec 7576 1 7607
mp 681 7611 1425
mp 7486 7610 7612
intro 7613
intro 7614
gen 7615
gen 7616
gen 7617
gen 7618
gen 7619
mp 688 7478 7620
intro 7621
mp 242 1425 1425
intro 7623
intro 7624
mp 250 1425 7625
intro 7626
dne 7627
mp 242 1425 7628
mp 248 1425 1425
intro 7630
intro 7631
mp 250 1425 7632
intro 7633
dne 7634
spec 7489 1 1425
* 485 5
+ 7637 17
= 7638 1
= 1 252
refl 127
law 7641
subst 7640 127 244 1425 7642
= 7638 42
= 527 518
spec 66 238 1425
spec 7645 1 7646
refl 376
law 7648
subst 7644 375 243 7647 7649
subst 7639 244 127 7643 7650
mp 377 7636 7651
intro 7652
mp 7491 1425 7653
intro 7654
gen 7655
mp 247 7635 7656
intro 7657
dne 7658
mp 380 7629 7659
intro 7660
intro 7661
gen 7662
gen 7663
gen 7664
gen 7665
mp 669 7622 7666
intro 7667
imp 630 89
all 7669
+ 625 17
= 626 7671
+ 1 127
= 7673 3758
= 127 112
imp 7674 7675
= 3737 13
= 252 5
imp 7677 7678
all 7679
spec 46 112 1425
spec 7680 17 7681
spec 7676 625 7682
+ 4417 127
= 7684 1
= 569 1
* 620 1
+ 7687 112
+ 4417 112
= 7688 7689
imp 337 4117
imp 121 7691
spec 214 5 1425
spec 7692 1 7693
= 722 620
imp 7695 89
all 7696
imp 7697 89
= 619 846
imp 7699 89
all 7700
imp 7701 89
+ 1049 112
= 7703 569
+ 7687 127
= 7705 569
imp 7706 204
imp 7704 7707
imp 7702 7708
= 1330 1542
imp 7710 89
all 7711
imp 7712 89
+ 1202 127
= 7714 576
* 846 1
+ 7716 252
= 7717 576
imp 7718 204
imp 7715 7719
imp 7713 7720
all 7721
= 1625 1978
imp 7723 89
all 7724
imp 7725 89
+ 1543 252
= 7727 747
* 1542 1
+ 7729 17
= 7730 747
imp 7731 204
imp 7728 7732
imp 7726 7733
all 7734
all 7735
= 619 2650
imp 7737 89
all 7738
imp 7739 89
+ 1979 112
= 7741 780
* 1978 1
+ 7743 17
= 7744 780
imp 7745 204
imp 7742 7746
imp 7740 7747
all 7748
all 7749
all 7750
= 626 1282
= 629 1282
imp 7753 204
imp 7752 7754
imp 624 7755
all 7756
all 7757
all 7758
all 7759
spec 638 252 1425
spec 7760 127 7761
spec 7751 17 7762
spec 7736 112 7763
spec 7722 1 7764
spec 7709 5 7765
mp 7698 7766 1425
mp 630 7767 1425
mp 627 7768 1425
mp 108 7694 7769
= 1330 846
imp 7771 89
all 7772
imp 7773 89
= 7684 569
= 7688 569
imp 7776 337
imp 7775 7777
imp 7774 7778
= 1625 1542
imp 7780 89
all 7781
imp 7782 89
+ 1202 252
= 7784 576
+ 7716 127
= 7786 576
imp 7787 204
imp 7785 7788
imp 7783 7789
all 7790
= 1725 1978
imp 7792 89
all 7793
imp 7794 89
+ 1543 569
= 7796 747
imp 7797 7732
imp 7795 7798
all 7799
all 7800
spec 7751 112 7762
spec 7801 17 7802
spec 7791 5 7803
spec 7779 1 7804
mp 624 7805 1425
mp 627 7806 1425
mp 630 7807 1425
mp 204 7770 7808
subst 2853 5 1 7809 2861
subst 2141 1 5 7810 2260
refl 7671
law 7812
subst 7690 5 1 7811 7813
= 1 7703
refl 629
law 7816
subst 7815 629 252 1425 7817
subst 7686 629 7671 7814 7818
subst 7685 252 7671 7819 1425
mp 7672 7683 7820
mp 4302 1425 7821
intro 7822
gen 7823
mp 7670 1425 7824
intro 7825
dne 7826
mp 37 1425 7827
intro 7828
gen 7829
mp 647 1425 7830
intro 7831
dne 7832
intro 7833
mp 655 1425 1425
intro 7835
intro 7836
mp 657 1425 7837
intro 7838
dne 7839
mp 655 7834 7840
intro 7841
mp 360 1425 1425
intro 7843
intro 7844
mp 657 1425 7845
intro 7846
dne 7847
mp 360 7842 7848
intro 7849
mp 658 7850 1425
intro 7851
mp 648 1425 1425
intro 7853
intro 7854
mp 650 1425 7855
intro 7856
dne 7857
mp 648 7852 7858
intro 7859
mp 643 1425 1425
intro 7861
intro 7862
mp 650 1425 7863
intro 7864
dne 7865
mp 643 7860 7866
intro 7867
mp 651 7868 1425
intro 7869
intro 7870
gen 7871
gen 7872
gen 7873
gen 7874
mp 664 7668 7875
intro 7876
s 7684
+ 7878 1
= 7879 7684
imp 7880 89
all 7881
imp 7882 89
spec 181 626 1425
+ 7703 1
= 7885 7684
imp 7886 89
all 7887
imp 7888 89
= 7879 7703
imp 7890 89
all 7891
imp 7892 89
+ 4773 252
s 7894
+ 7895 1
* 846 17
+ 7897 127
= 7896 7898
imp 7899 89
all 7900
imp 7901 89
+ 7898 1
= 7903 5
imp 7904 89
all 7905
imp 7906 89
= 7896 5
imp 7908 89
all 7909
imp 7910 89
imp 7907 7911
imp 7902 7912
* 1542 127
+ 7914 569
s 7915
+ 7916 1
= 7917 17
imp 7918 89
all 7919
imp 7920 89
= 7917 5
imp 7922 89
all 7923
imp 7924 89
imp 108 7925
imp 7921 7926
all 7927
s 626
spec 125 7929 1425
spec 7928 629 7930
spec 7913 626 7931
+ 4417 620
+ 7933 1
= 7934 7703
imp 7935 89
all 7936
imp 7937 89
= 7879 7933
imp 7939 89
all 7940
imp 7941 89
+ 4773 846
= 7896 7943
imp 7944 89
all 7945
imp 7946 89
+ 7943 1
= 7948 5
imp 7949 89
all 7950
imp 7951 89
imp 7952 7911
imp 7947 7953
+ 625 618
spec 7928 7955 7930
spec 7954 629 7956
+ 4417 618
+ 7958 1
= 7959 7933
imp 7960 89
all 7961
imp 7962 89
= 7879 7958
imp 7964 89
all 7965
imp 7966 89
+ 4773 620
= 7896 7968
imp 7969 89
all 7970
imp 7971 89
+ 7968 1
= 7973 5
imp 7974 89
all 7975
imp 7976 89
imp 7977 7911
imp 7972 7978
+ 625 356
spec 7928 7980 7930
spec 7979 7955 7981
= 7929 7980
= 7878 1
imp 7984 7911
spec 110 7929 1425
spec 7985 7980 7986
= 1 7958
addS 625 112
law 7989
refl 7980
law 7991
subst 7988 7980 7929 7990 7992
mp 7983 7987 7993
mp 7967 7982 7994
+ 4417 1
= 7996 4417
imp 7997 89
all 7998
imp 7999 89
+ 4773 1
= 8001 4773
imp 8002 89
all 8003
imp 8004 89
+ 4773 5
= 7973 8006
imp 8007 89
all 8008
imp 8009 89
imp 1664 8010
imp 8005 8011
+ 7914 1
= 8013 7914
imp 8014 89
all 8015
imp 8016 89
+ 7914 17
+ 8018 1
+ 7914 5
= 8019 8020
imp 8021 89
all 8022
imp 8023 89
imp 108 8024
imp 8017 8025
all 8026
+ 5951 1
= 8028 112
imp 8029 89
all 8030
imp 8031 89
+ 5951 17
+ 8033 1
= 8034 135
imp 8035 89
all 8036
imp 8037 89
imp 108 8038
imp 8032 8039
all 8040
all 8041
spec 144 625 1425
spec 8042 625 8043
spec 8027 356 8044
spec 8012 618 8045
spec 92 625 1425
mp 8000 8046 8047
mp 624 8048 1425
mp 7963 7995 8049
mp 7942 7957 8050
+ 1049 1
= 8052 7703
imp 8053 89
all 8054
imp 8055 89
= 7934 1049
imp 8057 89
all 8058
imp 8059 89
= 7948 7897
imp 8061 89
all 8062
imp 8063 89
+ 7897 1
= 8065 5
imp 8066 89
all 8067
imp 8068 89
imp 8069 7952
imp 8064 8070
+ 7914 1542
+ 8072 1
= 8073 17
imp 8074 89
all 8075
imp 8076 89
= 8073 5
imp 8078 89
all 8079
imp 8080 89
imp 108 8081
imp 8077 8082
all 8083
spec 125 7955 1425
spec 8084 628 8085
spec 8071 629 8086
* 620 168
+ 8088 1
= 8089 1049
imp 8090 89
all 8091
imp 8092 89
= 7934 8088
imp 8094 89
all 8095
imp 8096 89
* 846 356
= 7948 8098
imp 8099 89
all 8100
imp 8101 89
+ 8098 1
= 8103 5
imp 8104 89
all 8105
imp 8106 89
imp 8107 7952
imp 8102 8108
* 618 6
spec 8084 8110 8085
spec 8109 628 8111
= 7955 8110
= 7933 1
imp 8114 7952
spec 110 7955 1425
spec 8115 8110 8116
= 1 8088
mulS 618 5
law 8119
refl 8110
law 8121
subst 8118 8110 7955 8120 8122
mp 8113 8117 8123
mp 8097 8112 8124
= 8103 1202
imp 8126 89
all 8127
imp 8128 89
imp 1435 8129
imp 4772 8130
= 1725 1542
imp 8132 89
all 8133
imp 8134 89
* 1542 17
+ 8136 1
= 8137 1543
imp 8138 89
all 8139
imp 8140 89
imp 108 8141
imp 8135 8142
all 8143
= 2046 112
imp 8145 89
all 8146
imp 8147 89
* 1978 17
+ 8149 1
= 8150 148
imp 8151 89
all 8152
imp 8153 89
imp 108 8154
imp 8148 8155
all 8156
all 8157
spec 157 618 1425
spec 8158 618 8159
spec 8144 6 8160
spec 8131 1 8161
mp 4768 8162 4806
mp 186 8163 1425
mp 8093 8125 8164
mp 8060 8087 8165
= 629 629
spec 8054 17 1425
mp 8167 8168 7817
intro 8169
mp 8056 8166 8170
mp 7938 8051 8171
mp 7893 7932 8172
= 629 626
= 7703 1
imp 8175 7907
spec 110 629 1425
spec 8176 626 8177
= 1 7684
refl 626
law 8180
subst 8179 626 252 1425 8181
subst 8175 252 626 8182 1425
mp 8174 8178 8183
mp 7889 8173 8184
mp 7883 7884 8185
intro 8186
imp 204 89
spec 616 1 1425
spec 615 5 8189
mp 8188 8190 1425
mp 186 8187 8191
intro 8192
dne 8193
intro 8194
intro 8195
intro 8196
gen 8197
gen 8198
gen 8199
gen 8200
gen 8201
gen 8202
mp 639 7877 8203
intro 8204
imp 2141 89
spec 210 1 1425
spec 209 5 8207
imp 345 337
spec 206 5 1425
spec 8209 1 8210
mp 200 8211 1425
mp 204 8208 8212
imp 4117 121
spec 110 5 1425
spec 8214 1 8215
subst 2141 1 5 1425 2260
mp 104 8216 8217
mp 108 1425 8218
intro 8219
mp 8206 8213 8220
intro 8221
gen 8222
gen 8223
mp 617 8205 8224
intro 8225
+ 5 243
= 8227 127
spec 2028 243 1425
* 5 485
+ 17 8230
= 8231 1
= 25 42
spec 15 5 1425
spec 8233 243 8234
subst 8232 244 127 7643 8235
mp 8228 8229 8236
intro 8237
mp 2030 1425 8238
intro 8239
gen 8240
mp 247 7635 8241
intro 8242
dne 8243
intro 8244
gen 8245
gen 8246
gen 8247
gen 8248
mp 614 8226 8249
intro 8250
= 7 127
imp 8252 89
all 8253
imp 8254 89
* 6 252
s 8256
* 8257 1
* 6920 17
s 8259
= 8258 8260
imp 8261 89
all 8262
imp 8263 89
imp 8255 8264
all 8265
imp 8266 89
all 8267
imp 204 425
imp 302 8269
all 8270
* 6 569
s 8272
* 8273 1
* 5545 17
s 8275
= 8274 8276
imp 8277 89
all 8278
imp 8279 89
imp 480 8280
all 8281
imp 8282 89
all 8283
imp 8284 89
imp 8271 8285
imp 417 8286
spec 499 17 1425
spec 8287 5 8288
mp 550 8289 1425
mp 557 8290 1425
+ 6925 112
= 5 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 7498 8297
imp 8298 89
imp 756 6574
imp 740 8300
all 8301
all 8302
imp 8303 89
imp 8299 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
s 7637
* 484 252
+ 8311 17
* 8310 8312
+ 252 8313
= 8314 519
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 517 8319
imp 8320 89
* 6951 112
s 8322
* 6950 576
+ 8324 127
* 8323 8325
+ 576 8326
= 8327 578
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 575 8332
imp 8333 89
imp 585 8334
imp 568 8335
all 8336
all 8337
imp 8338 89
imp 8321 8339
imp 8340 89
s 375
* 237 127
+ 8343 5
* 8342 8344
+ 127 8345
spec 8307 8346 1425
= 25 484
imp 8348 89
all 8349
imp 8350 89
imp 121 5778
spec 175 5 1425
spec 8352 237 8353
= 128 484
imp 8355 89
all 8356
imp 8357 89
= 25 127
imp 8359 89
all 8360
imp 8361 89
= 113 252
imp 8363 89
all 8364
imp 8365 89
imp 5031 121
imp 8366 8367
spec 2321 112 2322
spec 8368 237 8369
mp 8362 8370 1425
+ 5443 1
= 8372 484
imp 8373 89
all 8374
imp 8375 89
= 128 5443
imp 8377 89
all 8378
imp 8379 89
* 51 252
= 1273 8381
imp 8382 89
all 8383
imp 8384 89
+ 8381 1
= 8386 5
imp 8387 89
all 8388
imp 8389 89
imp 8390 5031
imp 8385 8391
= 1473 17
imp 8393 89
all 8394
imp 8395 89
imp 108 2124
imp 8396 8397
all 8398
spec 125 112 1425
spec 8399 4901 8400
spec 8392 237 8401
= 112 4901
imp 4303 5031
spec 110 112 1425
spec 8404 4901 8405
= 1 5443
spec 56 112 1425
refl 4901
law 8409
subst 8407 4901 112 8408 8410
mp 8403 8406 8411
mp 8380 8402 8412
= 128 127
imp 8414 89
all 8415
imp 8416 89
= 289 356
imp 8418 89
all 8419
imp 8420 89
= 289 618
imp 8422 89
all 8423
imp 8424 89
= 8386 625
imp 8426 89
all 8427
imp 8428 89
imp 5031 8429
imp 8425 8430
= 289 620
imp 8432 89
all 8433
imp 8434 89
+ 4503 1
= 8436 1049
imp 8437 89
all 8438
imp 8439 89
imp 108 8440
imp 8435 8441
all 8442
= 8436 148
imp 8444 89
all 8445
imp 8446 89
imp 108 8447
imp 550 8448
all 8449
all 8450
spec 157 51 1425
spec 8451 168 8452
spec 8443 112 8453
spec 8431 112 8454
spec 293 17 1425
mp 8421 8455 8456
spec 92 112 1425
mp 8417 8457 8458
mp 8376 8413 8459
mp 8358 8371 8460
mp 8351 8354 8461
mp 517 1425 8462
* 1 8344
+ 8464 127
* 8465 238
+ 8466 5
= 8346 8467
spec 8316 8465 1425
s 527
* 8470 8312
+ 252 8471
* 1 8312
+ 8473 252
* 8474 485
+ 8475 17
= 8472 8476
s 7499
* 6919 569
+ 8479 5
* 8478 8480
+ 569 8481
* 1 8480
+ 8483 569
* 8484 6920
+ 8485 5
= 8482 8486
all 8487
s 7522
* 6950 17
+ 8490 5
* 8489 8491
+ 17 8492
* 1 8491
+ 8494 17
* 8495 6951
+ 8496 5
= 8493 8497
all 8498
all 8499
spec 512 237 1425
spec 8500 127 8501
spec 8488 5 8502
spec 8477 1 8503
mp 8468 8469 8504
intro 8505
mp 8318 8463 8506
intro 8507
mp 8321 1425 8508
= 7577 8326
imp 8510 89
all 8511
imp 8512 89
* 6113 1
= 8514 5
imp 8515 89
all 8516
imp 8517 89
+ 747 5
= 8519 6150
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 6149 8524
imp 8525 89
imp 8518 8526
imp 6157 8527
+ 8479 112
* 8260 8529
= 169 6159
imp 8531 89
all 8532
imp 8533 89
+ 6164 17
= 780 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
* 6159 1
= 8543 5
imp 8544 89
all 8545
imp 8546 89
+ 780 5
= 8548 8535
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8534 8553
imp 8554 89
imp 8547 8555
imp 8542 8556
all 8557
= 169 6691
imp 8559 89
all 8560
imp 8561 89
+ 6696 17
= 1282 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
* 6691 1
= 8571 5
imp 8572 89
all 8573
imp 8574 89
+ 1282 5
= 8576 8563
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8562 8581
imp 8582 89
imp 8575 8583
imp 8570 8584
all 8585
all 8586
= 1483 519
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 517 8592
imp 8593 89
+ 1483 5
= 8595 519
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 517 8600
imp 8601 89
imp 531 8602
imp 8594 8603
all 8604
all 8605
all 8606
spec 545 569 1425
spec 8607 252 8608
spec 8587 5 8609
spec 8558 1 8610
spec 8528 8530 8611
mp 585 8612 1425
= 7577 8323
imp 8614 89
all 8615
imp 8616 89
* 846 576
s 8618
* 8619 127
s 8620
= 8514 8621
imp 8622 89
all 8623
imp 8624 89
* 8621 5
= 8514 8626
imp 8627 89
all 8628
imp 8629 89
imp 8625 8630
= 8543 17
imp 8632 89
all 8633
imp 8634 89
= 8543 69
imp 8636 89
all 8637
imp 8638 89
imp 8635 8639
all 8640
spec 322 8257 1425
spec 8641 8260 8642
spec 8631 8529 8643
* 6 576
s 8645
* 8646 1
= 8647 8621
imp 8648 89
all 8649
imp 8650 89
imp 2129 8651
spec 8652 5 1425
mp 568 8653 1425
mp 8617 8644 8654
mp 8513 8613 8655
intro 8656
intro 8657
gen 8658
gen 8659
mp 8338 8509 8660
intro 8661
mp 8341 8347 8662
intro 8663
mp 8309 1425 8664
intro 8665
gen 8666
mp 8268 8291 8667
intro 8668
dne 8669
intro 8670
intro 8671
intro 8672
gen 8673
gen 8674
gen 8675
gen 8676
mp 609 8251 8677
intro 8678
mp 517 1425 1425
intro 8680
intro 8681
mp 525 1425 8682
intro 8683
dne 8684
mp 517 1425 8685
mp 523 1425 1425
intro 8687
intro 8688
mp 525 1425 8689
intro 8690
dne 8691
+ 569 17
= 8693 8292
imp 8694 89
all 8695
imp 8696 89
= 7499 17
imp 8698 89
all 8699
+ 576 112
+ 6956 127
= 8701 8702
imp 8703 89
all 8704
imp 8705 89
* 8 6920
+ 8707 112
= 8693 8708
spec 8704 8 1425
* 18 6951
+ 8711 127
= 3758 8712
* 5 6920
+ 8714 112
= 1 576
refl 569
law 8717
subst 8716 569 8715 1425 8718
* 17 6951
+ 8720 127
+ 8721 1
= 8722 8712
* 6951 5
= 1 8724
refl 7499
law 8726
subst 8725 7499 17 1425 8727
subst 4306 17 7499 8728 4314
+ 8721 8724
= 8730 1
* 127 252
* 1 8732
* 5 8732
+ 253 112
+ 8734 8735
+ 5 8736
+ 2839 8737
+ 8733 8738
+ 1 8739
= 1 8712
= 8712 1
+ 8734 253
+ 5 8743
+ 2839 8744
+ 8733 8745
+ 1 8746
+ 8747 112
* 252 569
* 5 8749
* 17 8749
+ 8751 4304
+ 17 8752
+ 971 8753
+ 8750 8754
+ 5 8755
+ 8756 127
= 8757 1
+ 8746 112
+ 1 8759
+ 8755 127
+ 5 8761
= 8762 8
= 8761 1
+ 8745 112
+ 8733 8765
+ 8754 127
+ 8750 8767
+ 8750 1
= 8768 8769
= 8767 1
+ 8744 112
+ 2839 8772
+ 8753 127
+ 971 8774
+ 971 1
= 8775 8776
= 8774 1
+ 8743 112
+ 5 8779
+ 8752 127
+ 17 8781
= 8782 25
+ 8752 1
+ 4304 1
+ 8751 8785
= 8784 8786
* 569 576
* 112 8788
+ 8789 5
+ 8790 1
+ 8789 8
= 8791 8792
all 8793
spec 23 8734 1425
spec 8794 253 8795
spec 8787 112 8796
refl 8780
law 8798
subst 8783 8779 8736 8797 8799
+ 8753 1
+ 17 8784
= 8801 8802
+ 112 8
= 159 8804
all 8805
spec 23 5 1425
spec 8806 8743 8807
spec 8803 112 8808
subst 8778 8780 8737 8800 8809
refl 8773
law 8811
subst 8777 8772 8737 8810 8812
+ 8754 1
+ 971 8801
= 8814 8815
* 17 576
+ 8817 5
+ 8818 1
+ 8817 8
= 8819 8820
all 8821
spec 23 2839 1425
spec 8822 8744 8823
spec 8816 112 8824
subst 8771 8773 8738 8813 8825
refl 8766
law 8827
subst 8770 8765 8738 8826 8828
+ 8755 1
+ 8750 8814
= 8830 8831
* 17 8788
+ 8833 5
+ 8834 1
+ 8833 8
= 8835 8836
all 8837
spec 23 8733 1425
spec 8838 8745 8839
spec 8832 112 8840
subst 8764 8766 8739 8829 8841
refl 8760
law 8843
subst 8763 8759 8739 8842 8844
+ 8756 1
+ 5 8830
= 8846 8847
spec 23 1 1425
spec 22 8746 8849
spec 8848 112 8850
subst 8758 8760 8740 8845 8851
= 8712 7673
= 8711 1
+ 8732 252
+ 51 8855
* 13 8856
+ 5 17
+ 8749 569
+ 51 8859
* 8858 8860
= 8861 1
+ 8733 2839
+ 1 8863
+ 8864 8744
+ 8750 971
+ 5 8866
+ 8867 8753
= 8868 1
+ 8863 8744
+ 1 8870
+ 8866 8753
+ 5 8872
= 8873 8
+ 8866 1
+ 8750 8776
= 8875 8876
spec 8838 2839 8839
spec 8877 8744 8878
refl 8871
law 8880
subst 8874 8870 8746 8879 8881
+ 8867 1
+ 5 8875
= 8883 8884
spec 22 8863 8849
spec 8885 8744 8886
subst 8869 8871 8747 8882 8887
* 1 8856
* 5 8856
+ 8889 8890
* 5 8860
* 17 8860
+ 8892 8893
= 8894 1
+ 8864 8890
+ 8867 8893
= 8897 8883
= 8893 1
* 5 51
* 5 8855
+ 8900 8901
* 17 51
* 17 8859
+ 8903 8904
= 8905 1
+ 5 8901
+ 17 8904
= 8908 25
+ 8749 1
* 17 8910
+ 8751 70
= 8911 8912
* 112 8
+ 148 311
= 8914 8915
all 8916
spec 74 5 1425
spec 8917 8732 8918
spec 8913 252 8919
refl 8907
law 8921
subst 8909 8901 8743 8920 8922
+ 1 8904
= 8905 8924
refl 8902
law 8926
subst 8925 8900 5 3471 8927
subst 8906 8907 8744 8923 8928
* 17 289
+ 8903 70
= 8930 8931
spec 8917 51 8918
spec 8932 8855 8933
subst 8899 8902 8744 8929 8934
refl 8896
law 8936
subst 8898 8890 8744 8935 8937
+ 1 8893
= 8894 8939
= 8892 1
* 1 8855
+ 52 8942
* 5 8859
+ 8900 8944
= 8945 1
+ 1 8942
+ 5 8944
= 8948 8
* 5 8910
+ 8750 59
= 8950 8951
spec 74 1 1425
spec 73 8732 8953
spec 8952 252 8954
refl 8947
law 8956
subst 8949 8942 8863 8955 8957
+ 1 8944
= 8945 8959
spec 53 1 1425
refl 8943
law 8962
subst 8960 52 1 8961 8963
subst 8946 8947 8864 8958 8964
* 5 289
+ 8900 59
= 8966 8967
spec 73 51 8953
spec 8968 8855 8969
subst 8941 8943 8864 8965 8970
refl 8891
law 8972
subst 8940 8889 8864 8971 8973
subst 8895 8896 8865 8938 8974
* 8858 1
+ 59 70
= 8976 8977
spec 80 1 1425
spec 79 5 8979
spec 8978 8856 8980
subst 8862 8891 8865 8975 8981
subst 8862 8865 8747 8888 8982
* 13 6920
* 8858 6951
= 8985 8976
= 6951 1
+ 8855 51
+ 8859 51
= 8989 1
+ 51 252
+ 8732 8991
+ 8749 289
+ 51 8910
= 8993 8994
+ 8788 8
+ 8788 1
+ 5 8997
= 8996 8998
all 8999
spec 34 8732 1425
spec 9000 51 9001
spec 8995 252 9002
+ 8732 3801
+ 569 51
+ 8749 9005
= 9006 8910
+ 1 569
= 1473 9008
spec 15 252 1425
spec 9009 51 9010
refl 9004
law 9012
subst 9007 3801 8991 9011 9013
+ 8859 1
+ 8749 1473
= 9015 9016
+ 8788 5
+ 9018 1
= 9019 8996
all 9020
spec 23 8732 1425
spec 9021 252 9022
spec 9017 51 9023
subst 8990 9004 8992 9014 9024
subst 8990 8992 8856 9003 9025
s 8855
= 1 8989
+ 8855 0
s 9029
+ 8859 0
s 9031
= 9032 193
add0 8855
law 9034
refl 9030
law 9036
subst 9033 9029 8855 9035 9037
addS 8855 0
law 9039
subst 8990 9030 9027 9038 9040
refl 8988
law 9042
subst 9028 8988 9027 9041 9043
= 6951 193
= 6950 1
* 3787 252
* 8991 569
= 9048 1
+ 252 8732
spec 9009 8732 9010
+ 8381 8732
* 51 569
+ 9053 8749
+ 1 8749
= 9054 9055
spec 56 252 1425
refl 9052
law 9058
subst 9056 8381 252 9057 9059
* 8991 1
+ 55 2904
= 9061 9062
+ 51 5
* 9064 1
+ 55 59
= 9065 9066
all 9067
spec 80 51 1425
spec 9068 127 9069
spec 9063 252 9070
subst 9049 9052 9050 9060 9071
subst 9049 9050 8855 9051 9072
= 6950 3530
= 620 1
= 1 3801
= 3801 1
+ 127 0
s 9078
= 3396 193
add0 127
law 9081
refl 9079
law 9083
subst 9080 9078 127 9082 9084
addS 127 0
law 9086
subst 9077 9079 618 9085 9087
refl 3799
law 9089
subst 9076 3799 618 9088 9090
subst 9075 3799 3787 3804 9091
refl 6919
law 9093
subst 9074 618 3787 9092 9094
subst 9046 9047 8855 9073 9095
refl 6920
law 9097
subst 9045 6919 8855 9096 9098
subst 8987 9027 8988 9044 9099
subst 8987 8988 8856 9026 9100
refl 8984
law 9102
subst 8986 6920 8856 9101 9103
= 8711 6956
spec 8233 1 8234
refl 8707
law 9107
subst 9105 8 13 9106 9108
subst 8854 8984 8857 9104 9109
subst 8854 8857 8747 8983 9110
refl 8708
law 9112
subst 8853 8707 8747 9111 9113
subst 8742 8748 8740 8852 9114
subst 8741 8708 8740 9115 9113
+ 8737 8864
+ 4304 127
+ 8751 9118
+ 17 9119
+ 9120 8867
= 9121 1
+ 2839 8736
+ 8733 9123
+ 1 9124
+ 5 9125
+ 971 9119
+ 8750 9127
+ 5 9128
+ 17 9129
= 9130 1
+ 5 9124
+ 1 9132
+ 17 9128
+ 5 9134
= 9135 8
= 9134 1
+ 5 9123
+ 8733 9138
+ 17 9127
+ 8750 9140
= 9141 8769
+ 17 8776
+ 971 25
= 9143 9144
+ 5 113
= 8804 9146
all 9147
spec 34 5 1425
spec 9148 2839 9149
spec 9145 8736 9150
refl 9139
law 9152
subst 9142 9138 8738 9151 9153
+ 17 8769
+ 8750 25
= 9155 9156
spec 9148 8733 9149
spec 9157 9123 9158
subst 9137 9139 8739 9154 9159
refl 9133
law 9161
subst 9136 9132 8739 9160 9162
spec 9148 1 9149
spec 32 9124 9164
subst 9131 9133 8740 9163 9165
+ 8736 8864
+ 5 9167
+ 9119 8867
+ 17 9169
= 9170 25
= 9169 1
+ 2839 8735
+ 8733 9173
+ 1 9174
+ 8734 9175
+ 971 9118
+ 8750 9177
+ 5 9178
+ 8751 9179
= 9180 1
+ 8734 9174
+ 1 9182
+ 8751 9178
+ 5 9184
= 9185 8
= 9184 1
+ 8734 9173
+ 8733 9188
+ 8751 9177
+ 8750 9190
= 9191 8769
+ 8751 8776
+ 8751 1
+ 971 9194
= 9193 9195
+ 8789 1
+ 5 9197
= 8792 9198
all 9199
spec 34 8734 1425
spec 9200 2839 9201
spec 9196 8735 9202
refl 9189
law 9204
subst 9192 9188 9123 9203 9205
+ 8751 8769
+ 8750 9194
= 9207 9208
spec 9200 8733 9201
spec 9209 9173 9210
subst 9187 9189 9124 9206 9211
refl 9183
law 9213
subst 9186 9182 9124 9212 9214
+ 8751 8
+ 5 9194
= 9216 9217
spec 9200 1 9201
spec 9218 9174 9219
subst 9181 9183 9125 9215 9220
+ 8735 8864
+ 8734 9222
+ 9118 8867
+ 8751 9224
= 9225 9194
= 9224 1
+ 2839 112
+ 8733 9228
+ 1 9229
+ 253 9230
+ 971 127
+ 8750 9232
+ 5 9233
+ 4304 9234
= 9235 1
+ 253 9229
+ 1 9237
+ 4304 9233
+ 5 9239
= 9240 8
= 9239 1
+ 253 9228
+ 8733 9243
+ 4304 9232
+ 8750 9245
= 9246 8769
+ 4304 8776
+ 971 8785
= 9248 9249
+ 5155 8
+ 5155 1
+ 5 9252
= 9251 9253
all 9254
spec 34 253 1425
spec 9255 2839 9256
spec 9250 112 9257
refl 9244
law 9259
subst 9247 9243 9173 9258 9260
+ 4304 8769
+ 8750 8785
= 9262 9263
spec 9255 8733 9256
spec 9264 9228 9265
subst 9242 9244 9174 9261 9266
refl 9238
law 9268
subst 9241 9237 9174 9267 9269
+ 4304 8
+ 5 8785
= 9271 9272
spec 9255 1 9256
spec 9273 9229 9274
subst 9236 9238 9175 9270 9275
+ 112 8864
+ 253 9277
+ 127 8867
+ 4304 9279
= 9280 8785
= 9279 1
+ 112 8863
+ 1 9283
+ 127 8866
+ 5 9285
= 9286 8
= 9285 1
+ 112 2839
+ 8733 9289
+ 127 971
+ 8750 9291
= 9292 8769
= 128 7673
spec 15 112 1425
spec 9294 2839 9295
refl 9290
law 9297
subst 9293 9289 9228 9296 9298
+ 127 8769
+ 8750 128
= 9300 9301
+ 252 8
+ 5 1273
= 9303 9304
all 9305
spec 34 112 1425
spec 9306 8733 9307
spec 9302 2839 9308
subst 9288 9290 9229 9299 9309
refl 9284
law 9311
subst 9287 9283 9229 9310 9312
spec 9306 1 9307
spec 3794 8863 9314
subst 9282 9284 9230 9313 9315
refl 9278
law 9317
subst 9281 9277 9230 9316 9318
+ 9118 1
+ 4304 128
= 9320 9321
+ 5155 5
+ 9323 1
= 9324 9251
all 9325
spec 23 253 1425
spec 9326 112 9327
spec 9322 8864 9328
subst 9227 9278 9231 9319 9329
subst 9227 9231 9175 9276 9330
refl 9223
law 9332
subst 9226 9222 9175 9331 9333
+ 9119 1
+ 8751 9320
= 9335 9336
spec 8794 8735 8795
spec 9337 8864 9338
subst 9172 9223 9176 9334 9339
subst 9172 9176 9125 9221 9340
refl 9168
law 9342
subst 9171 9167 9125 9341 9343
+ 9120 1
+ 17 9335
= 9345 9346
spec 8806 8736 8807
spec 9347 8864 9348
subst 9122 9168 9126 9344 9349
subst 9122 9126 8740 9166 9350
+ 8737 7499
+ 9120 8724
= 9353 9345
= 8724 1
* 8856 1
* 8860 5
= 9357 1
* 8855 1
+ 55 9359
* 8859 5
+ 218 9361
= 9362 1
+ 1 9359
+ 5 9361
= 9365 8
= 9361 1
* 8732 1
+ 9368 2904
* 8749 5
* 569 5
+ 9370 9371
= 9372 1
+ 8733 2904
+ 8750 9371
= 9375 8769
* 569 1
= 9377 3530
spec 66 252 1425
spec 9378 1 9379
refl 9374
law 9381
subst 9376 2904 2839 9380 9382
+ 1 9371
= 9372 9384
= 9370 1
* 127 2839
* 252 971
= 9388 1
* 2816 252
* 253 1
* 5 2904
= 9391 9392
spec 85 127 3660
spec 9393 252 9394
* 2899 252
* 3674 569
= 9397 3530
= 2904 2839
spec 66 127 1425
spec 9399 1 9400
refl 9396
law 9402
subst 9398 2899 2816 9401 9403
= 1 9397
* 9371 1
* 569 59
= 9406 9407
all 9408
spec 86 127 1425
spec 9409 1 9410
spec 3677 252 9411
subst 9405 9396 9387 9412 9403
subst 9389 9396 9390 9404 9413
subst 9389 9390 8733 9395 9414
* 127 2904
* 252 9371
= 9417 2904
refl 9416
law 9419
subst 9418 2904 2839 9380 9420
* 8749 1
* 252 9377
= 9422 9423
spec 9409 252 9410
spec 9424 1 9425
subst 9386 9416 9387 9421 9426
subst 9386 9387 8733 9415 9427
refl 9369
law 9429
subst 9385 9368 8733 9428 9430
subst 9373 9374 8863 9383 9431
* 8859 1
+ 9422 9377
= 9433 9434
* 9018 1
* 8788 1
+ 9437 59
= 9436 9438
all 9439
spec 80 8732 1425
spec 9440 252 9441
spec 9435 1 9442
subst 9367 9369 8863 9432 9443
refl 9364
law 9445
subst 9366 9359 8863 9444 9446
+ 1 9361
= 9362 9448
spec 56 1 1425
refl 9360
law 9451
subst 9449 55 1 9450 9452
subst 9363 9364 8864 9447 9453
* 8860 1
+ 55 9433
= 9455 9456
spec 9068 8855 9069
spec 9457 1 9458
subst 9358 9360 8864 9454 9459
= 8724 64
subst 9461 6920 8856 9101 8727
subst 9355 9356 8864 9460 9462
refl 9352
law 9464
subst 9354 7499 8864 9463 9465
+ 1 8724
= 8730 9467
= 8721 1
= 8721 7673
= 8720 1
= 8720 70
refl 8714
law 9473
subst 9472 6920 8856 9101 9474
subst 9471 8890 8744 8935 9475
refl 8715
law 9477
subst 9470 8714 8744 9476 9478
subst 9469 8772 8737 8810 9479
+ 8715 7499
refl 9481
law 9482
subst 9468 8715 8737 9480 9483
subst 8731 9352 9117 9466 9484
subst 8731 9117 8740 9351 9485
subst 8731 8740 8708 9116 9486
subst 8723 7499 17 8729 9487
subst 8713 8715 569 8719 9488
mp 8709 8710 9489
intro 9490
mp 8706 1425 9491
intro 9492
gen 9493
mp 8700 1425 9494
intro 9495
dne 9496
mp 8697 1425 9497
intro 9498
gen 9499
mp 522 8692 9500
intro 9501
dne 9502
mp 536 8686 9503
intro 9504
intro 9505
intro 9506
gen 9507
gen 9508
gen 9509
gen 9510
gen 9511
mp 546 8679 9512
intro 9513
+ 3392 17
* 723 9515
+ 112 9516
= 9517 1
* 5 112
* 1 9519
* 17 112
* 1 9521
* 112 112
* 17 9523
* 1 9524
+ 17 9521
+ 5 9526
+ 9525 9527
+ 9522 9528
+ 9520 9529
+ 64 9530
* 5 9515
+ 9532 112
* 9533 618
+ 9534 17
= 1 9535
= 9535 1
+ 9525 9526
+ 9522 9538
+ 9520 9539
+ 64 9540
+ 9541 5
* 5 17
* 5 5294
* 112 127
* 5 9545
* 127 127
* 112 9547
* 5 9548
+ 112 9545
+ 9549 9550
+ 9546 9551
+ 9544 9552
+ 9543 9553
+ 9554 17
= 9555 1
+ 9540 5
+ 64 9557
+ 9553 17
+ 9543 9559
+ 9543 1
= 9560 9561
= 9559 1
+ 9539 5
+ 9520 9564
+ 9552 17
+ 9544 9566
+ 9544 1
= 9567 9568
= 9566 1
+ 9538 5
+ 9522 9571
+ 9551 17
+ 9546 9573
+ 9546 1
= 9574 9575
= 9573 1
+ 9526 5
+ 9525 9578
+ 9550 17
+ 9549 9580
+ 9549 1
= 9581 9582
= 9580 1
+ 5 9521
+ 17 9585
+ 112 25
+ 17 113
= 9587 9588
spec 3795 5 3796
spec 9589 9521 9590
+ 9521 5
+ 17 9592
+ 9545 17
+ 112 9594
= 9595 113
+ 9545 1
+ 1 9545
= 9597 9598
spec 15 9521 1425
spec 9599 5 9600
refl 9593
law 9602
subst 9596 9592 9585 9601 9603
+ 9550 1
+ 112 9597
= 9605 9606
spec 3814 9521 3815
spec 9607 5 9608
subst 9584 9593 9586 9604 9609
subst 9584 9586 9527 9591 9610
refl 9579
law 9612
subst 9583 9578 9527 9611 9613
+ 9551 1
+ 9549 9605
= 9615 9616
* 252 252
* 127 9618
* 17 9619
+ 9620 5
+ 9621 1
+ 9620 8
= 9622 9623
all 9624
spec 23 9525 1425
spec 9625 9526 9626
spec 9617 5 9627
subst 9577 9579 9528 9614 9628
refl 9572
law 9630
subst 9576 9571 9528 9629 9631
+ 9552 1
+ 9546 9615
= 9633 9634
* 17 8732
+ 9636 5
+ 9637 1
+ 9636 8
= 9638 9639
all 9640
spec 23 9522 1425
spec 9641 9538 9642
spec 9635 5 9643
subst 9570 9572 9529 9632 9644
refl 9565
law 9646
subst 9569 9564 9529 9645 9647
+ 9553 1
+ 9544 9633
= 9649 9650
* 17 854
+ 9652 5
+ 9653 1
+ 9652 8
= 9654 9655
all 9656
spec 23 9520 1425
spec 9657 9539 9658
spec 9651 5 9659
subst 9563 9565 9530 9648 9660
refl 9558
law 9662
subst 9562 9557 9530 9661 9663
+ 9554 1
+ 9543 9649
= 9665 9666
+ 9592 1
+ 9521 8
= 9668 9669
all 9670
spec 23 64 1425
spec 9671 9540 9672
spec 9667 5 9673
subst 9556 9558 9531 9664 9674
= 9535 42
= 9534 1
+ 9522 17
+ 64 9678
* 9679 3731
+ 9546 112
+ 9543 9681
* 9682 3787
= 9683 1
+ 64 9520
+ 9685 9539
+ 9543 9544
+ 9687 1
+ 9543 9568
= 9688 9689
spec 9671 9520 9672
spec 9690 9539 9691
* 64 3731
* 9678 3731
+ 9693 9694
* 9543 3787
* 9681 3787
+ 9696 9697
= 9698 1
+ 9685 9694
+ 9687 9697
= 9701 9688
= 9697 1
+ 9522 9525
+ 9704 9526
+ 9546 9549
+ 9706 1
+ 9546 9582
= 9707 9708
spec 9641 9525 9642
spec 9709 9526 9710
* 9522 3731
* 17 3731
+ 9712 9713
* 9546 3787
* 112 3787
+ 9715 9716
= 9717 1
+ 9704 9713
+ 9706 9716
= 9720 9707
= 9716 1
+ 8903 9521
* 112 51
+ 9724 9545
= 9725 9598
spec 53 17 1425
refl 9723
law 9728
subst 9726 8903 17 9727 9729
* 112 289
+ 9724 311
= 9731 9732
* 127 8
+ 2974 2899
= 9734 9735
all 9736
spec 74 17 1425
spec 9737 51 9738
spec 9733 112 9739
subst 9722 9723 9526 9730 9740
refl 9719
law 9742
subst 9721 9713 9526 9741 9743
+ 1 9716
= 9717 9745
= 9715 1
* 9522 51
* 9522 112
+ 9748 9749
* 9546 51
* 9546 127
+ 9751 9752
= 9753 1
+ 9522 9749
+ 9546 9752
= 9756 9575
= 9752 1
* 9521 112
* 1 9759
* 9545 127
* 5 9761
= 9762 59
* 9545 1
* 112 2899
= 9764 9765
all 3673
spec 86 17 1425
spec 9767 112 9768
spec 9766 112 9769
refl 9760
law 9771
subst 9763 9759 9524 9770 9772
* 9546 1
* 5 9764
= 9774 9775
spec 85 9521 3660
spec 9776 112 9777
subst 9758 9760 9525 9773 9778
refl 9755
law 9780
subst 9757 9749 9525 9779 9781
+ 1 9752
= 9753 9783
spec 53 9522 1425
refl 9750
law 9786
subst 9784 9748 9522 9785 9787
subst 9754 9755 9704 9782 9788
* 9546 289
+ 9751 9774
= 9790 9791
* 9636 8
* 9636 5
* 9636 1
+ 9794 9795
= 9793 9796
all 9797
spec 74 9522 1425
spec 9798 51 9799
spec 9792 112 9800
subst 9747 9750 9704 9789 9801
refl 9714
law 9803
subst 9746 9712 9704 9802 9804
subst 9718 9719 9705 9744 9805
* 9681 1
+ 9774 311
= 9807 9808
* 9637 1
+ 9795 59
= 9810 9811
all 9812
spec 80 9522 1425
spec 9813 17 9814
spec 9809 3731 9815
subst 9703 9714 9705 9806 9816
subst 9703 9705 9539 9711 9817
refl 9700
law 9819
subst 9702 9694 9539 9818 9820
+ 1 9697
= 9698 9822
= 9696 1
* 64 51
* 64 112
+ 9825 9826
* 9543 51
* 9543 127
+ 9828 9829
= 9830 1
+ 64 9826
+ 9543 9829
= 9833 9561
* 9543 1
* 5 70
= 9835 9836
spec 85 5 3660
spec 9837 112 9838
refl 9832
law 9840
subst 9834 9826 9520 9839 9841
+ 1 9829
= 9830 9843
spec 53 64 1425
refl 9827
law 9846
subst 9844 9825 64 9845 9847
subst 9831 9832 9685 9842 9848
* 9543 289
+ 9828 9835
= 9850 9851
* 9521 8
* 9521 5
* 9521 1
+ 9854 9855
= 9853 9856
all 9857
spec 74 64 1425
spec 9858 51 9859
spec 9852 112 9860
subst 9824 9827 9685 9849 9861
refl 9695
law 9863
subst 9823 9693 9685 9862 9864
subst 9699 9700 9686 9821 9865
* 9682 1
+ 9835 9807
= 9867 9868
* 9592 1
+ 9855 59
= 9870 9871
all 9872
spec 80 64 1425
spec 9873 9678 9874
spec 9869 3731 9875
subst 9684 9695 9686 9866 9876
subst 9684 9686 9541 9692 9877
* 9679 356
* 9682 618
= 9880 9867
= 618 1
spec 9294 51 9295
= 1 3799
= 3799 1
= 9079 193
add0 112
law 9887
refl 3766
law 9889
subst 9886 3504 112 9888 9890
addS 112 0
law 9892
subst 9885 3766 356 9891 9893
refl 3762
law 9895
subst 9884 3762 356 9894 9896
subst 9882 3762 3731 9883 9897
refl 9879
law 9899
subst 9881 356 3731 9898 9900
* 1 618
= 9534 9902
= 9533 1
+ 64 9522
+ 9905 17
+ 9543 9546
+ 9907 1
+ 9543 9575
= 9908 9909
spec 9671 9522 9672
spec 9910 17 9911
= 9533 3758
= 9532 1
* 1 9585
* 5 25
+ 9543 59
= 9916 9917
spec 73 5 8953
spec 9918 9521 9919
= 9532 59
= 9515 1
= 9515 42
spec 3664 17 3665
refl 502
law 9925
subst 9923 406 9521 9924 9926
subst 9922 9592 9585 9601 9927
refl 505
law 9929
subst 9921 502 9585 9928 9930
subst 9914 9915 9905 9920 9931
refl 506
law 9933
subst 9913 505 9905 9932 9934
subst 9904 9906 9679 9912 9935
refl 507
law 9937
subst 9903 506 9679 9936 9938
subst 9677 9879 9680 9901 9939
subst 9677 9680 9541 9878 9940
refl 508
law 9942
subst 9676 507 9541 9941 9943
subst 9537 9542 9531 9675 9944
subst 9536 508 9531 9945 9943
+ 9525 9585
+ 9522 9947
+ 9520 9948
+ 64 9949
+ 17 9950
+ 17 9545
+ 9549 9952
+ 9546 9953
+ 9544 9954
+ 9543 9955
+ 112 9956
= 9957 1
+ 17 9949
+ 64 9959
+ 112 9955
+ 9543 9961
= 9962 9561
= 9961 1
+ 17 9948
+ 9520 9965
+ 112 9954
+ 9544 9967
= 9968 9568
= 9967 1
+ 17 9947
+ 9522 9971
+ 112 9953
+ 9546 9973
= 9974 9575
= 9973 1
+ 9525 9586
+ 112 9952
+ 9549 9978
= 9979 9582
refl 9977
law 9981
subst 9980 9586 9527 9591 9982
+ 112 9582
+ 9549 113
= 9984 9985
spec 3795 9525 3796
spec 9986 9585 9987
subst 9976 9977 9528 9983 9988
refl 9972
law 9990
subst 9975 9971 9528 9989 9991
+ 112 9575
+ 9546 113
= 9993 9994
spec 3795 9522 3796
spec 9995 9947 9996
subst 9970 9972 9529 9992 9997
refl 9966
law 9999
subst 9969 9965 9529 9998 10000
+ 112 9568
+ 9544 113
= 10002 10003
spec 3795 9520 3796
spec 10004 9948 10005
subst 9964 9966 9530 10001 10006
refl 9960
law 10008
subst 9963 9959 9530 10007 10009
+ 112 9561
+ 9543 113
= 10011 10012
spec 3795 64 3796
spec 10013 9949 10014
subst 9958 9960 9531 10010 10015
= 9517 113
= 9516 1
+ 1 1076
+ 51 10019
* 10020 9585
+ 5 935
+ 51 10022
* 10023 9952
= 10024 1
+ 9520 9704
+ 64 10026
+ 9585 10027
+ 9544 9706
+ 9543 10029
+ 9952 10030
= 10031 1
+ 9525 9521
+ 9522 10033
+ 9520 10034
+ 64 10035
+ 5 10036
+ 9549 9545
+ 9546 10038
+ 9544 10039
+ 9543 10040
+ 17 10041
= 10042 1
+ 5 10035
+ 64 10044
+ 17 10040
+ 9543 10046
= 10047 9561
= 10046 1
+ 5 10034
+ 9520 10050
+ 17 10039
+ 9544 10052
= 10053 9568
= 10052 1
+ 5 10033
+ 9522 10056
+ 17 10038
+ 9546 10058
= 10059 9575
+ 17 9582
+ 9549 25
= 10061 10062
spec 9148 9525 9149
spec 10063 9521 10064
refl 10057
law 10066
subst 10060 10056 9947 10065 10067
+ 17 9575
+ 9546 25
= 10069 10070
spec 9148 9522 9149
spec 10071 10033 10072
subst 10055 10057 9948 10068 10073
refl 10051
law 10075
subst 10054 10050 9948 10074 10076
+ 17 9568
+ 9544 25
= 10078 10079
spec 9148 9520 9149
spec 10080 10034 10081
subst 10049 10051 9949 10077 10082
refl 10045
law 10084
subst 10048 10044 9949 10083 10085
+ 17 9561
+ 9543 25
= 10087 10088
spec 9148 64 9149
spec 10089 10035 10090
subst 10043 10045 9950 10086 10091
+ 9521 10027
+ 5 10093
+ 9545 10030
+ 17 10095
= 10096 25
= 10095 1
+ 9521 10026
+ 64 10099
+ 9545 10029
+ 9543 10101
= 10102 9561
= 10101 1
+ 9521 9704
+ 9520 10105
+ 9545 9706
+ 9544 10107
= 10108 9568
= 10107 1
+ 9521 9525
+ 9522 10111
+ 9545 9549
+ 9546 10113
= 10114 9575
spec 9599 9525 9600
refl 10112
law 10117
subst 10115 10111 10033 10116 10118
+ 9545 9575
+ 9546 9597
= 10120 10121
+ 8732 8
+ 8732 1
+ 5 10124
= 10123 10125
all 10126
spec 34 9521 1425
spec 10127 9522 10128
spec 10122 9525 10129
subst 10110 10112 10034 10119 10130
refl 10106
law 10132
subst 10109 10105 10034 10131 10133
+ 9545 9568
+ 9544 9597
= 10135 10136
spec 10127 9520 10128
spec 10137 9704 10138
subst 10104 10106 10035 10134 10139
refl 10100
law 10141
subst 10103 10099 10035 10140 10142
+ 9545 9561
+ 9543 9597
= 10144 10145
spec 10127 64 10128
spec 10146 10026 10147
subst 10098 10100 10036 10143 10148
refl 10094
law 10150
subst 10097 10093 10036 10149 10151
+ 9952 1
+ 17 9597
= 10153 10154
spec 8806 9521 8807
spec 10155 10027 10156
subst 10032 10094 10037 10152 10157
subst 10032 10037 9950 10092 10158
* 51 9585
* 10019 9585
+ 10160 10161
* 51 9952
* 10022 9952
+ 10163 10164
= 10165 1
+ 9585 10161
+ 9952 10164
= 10168 10153
= 10164 1
+ 9520 9525
+ 9905 10171
+ 9544 9549
+ 9907 10173
= 10174 1
+ 9522 10171
+ 64 10176
+ 9546 10173
+ 9543 10178
= 10179 9561
+ 9546 9568
+ 9544 9575
= 10181 10182
+ 9636 1
+ 5 10184
= 9639 10185
all 10186
spec 34 9522 1425
spec 10187 9520 10188
spec 10183 9525 10189
refl 10177
law 10191
subst 10180 10176 10026 10190 10192
spec 9910 10171 9911
subst 10175 10177 10027 10193 10194
* 1076 9585
+ 9915 10196
* 5 9952
* 935 9952
+ 10198 10199
= 10200 1
+ 9905 10196
+ 9907 10199
= 10203 9908
= 10199 1
* 1076 5
* 1076 9521
+ 10206 10207
* 935 17
* 935 9545
+ 10209 10210
= 10211 1
+ 9520 10207
+ 9544 10210
= 10214 9568
= 10210 1
* 112 9521
* 1 10217
* 127 9545
* 5 10219
= 10220 59
= 10219 1
* 406 112
* 3392 127
= 10224 2816
refl 10223
law 10226
subst 10225 406 9521 9924 10227
= 1 10224
* 3392 1
* 127 311
= 10230 10231
spec 3678 17 3679
spec 10232 112 10233
subst 10229 10223 10217 10234 10227
subst 10222 10223 9759 10228 10235
subst 10222 9759 9524 9770 10236
refl 10218
law 10238
subst 10221 10217 9524 10237 10239
spec 3659 9521 3661
subst 10216 10218 9525 10240 10241
refl 10213
law 10243
subst 10215 10207 9525 10242 10244
+ 1 10210
= 10211 10246
= 10209 1
* 1 148
* 5 146
= 10250 59
spec 3664 5 3665
refl 10249
law 10253
subst 10251 148 9519 10252 10254
spec 3659 5 3661
subst 10248 10249 9520 10255 10256
refl 10208
law 10258
subst 10247 10206 9520 10257 10259
subst 10212 10213 10171 10245 10260
* 935 25
+ 10209 3657
= 10262 10263
* 17 252
* 10265 8
* 10265 5
* 10265 1
+ 10267 10268
= 10266 10269
all 10270
spec 74 1076 1425
spec 10271 5 10272
spec 10264 9521 10273
subst 10205 10208 10171 10261 10274
refl 10202
law 10276
subst 10204 10196 10171 10275 10277
+ 1 10199
= 10200 10279
refl 10197
law 10281
subst 10280 9915 9905 9920 10282
subst 10201 10202 10172 10278 10283
* 10022 1
+ 59 3657
= 10285 10286
spec 79 1076 8979
spec 10287 9585 10288
subst 10170 10197 10172 10284 10289
subst 10170 10172 10027 10195 10290
refl 10167
law 10292
subst 10169 10161 10027 10291 10293
+ 1 10164
= 10165 10295
= 10163 1
* 51 9521
+ 218 10298
* 51 9545
+ 4503 10300
= 10301 1
+ 5 10298
+ 17 10300
= 10304 25
spec 56 9521 1425
refl 10303
law 10307
subst 10305 10298 9521 10306 10308
+ 1 10300
= 10301 10310
spec 56 5 1425
refl 10299
law 10313
subst 10311 218 5 10312 10314
subst 10302 10303 9585 10309 10315
* 51 25
+ 4503 55
= 10317 10318
* 51 8
+ 218 55
= 10320 10321
all 10322
spec 74 51 1425
spec 10323 5 10324
spec 10319 9521 10325
subst 10297 10299 9585 10316 10326
refl 10162
law 10328
subst 10296 10160 9585 10327 10329
subst 10166 10167 10028 10294 10330
* 10023 1
+ 55 10285
= 10332 10333
spec 9068 10019 9069
spec 10334 9585 10335
subst 10025 10162 10028 10331 10336
subst 10025 10028 9950 10159 10337
* 10020 502
* 10023 9515
= 10340 10332
refl 10339
law 10342
subst 10341 502 9585 9928 10343
* 1 9515
= 9516 10345
= 723 1
+ 10019 51
+ 10022 51
= 10349 1
+ 51 1076
+ 1 10351
+ 5 289
+ 51 8
= 10353 10354
spec 34 1 1425
spec 33 51 10356
spec 10355 1076 10357
+ 1076 51
+ 1 10359
+ 935 51
+ 5 10361
= 10362 8
+ 935 1
+ 1 935
= 10364 10365
spec 15 1076 1425
spec 10366 51 10367
refl 10360
law 10369
subst 10363 10359 10351 10368 10370
+ 10022 1
+ 5 10364
= 10372 10373
spec 22 1076 8849
spec 10374 51 10375
subst 10350 10360 10352 10371 10376
subst 10350 10352 10020 10358 10377
s 10019
= 1 10349
+ 10019 0
s 10381
+ 10022 0
s 10383
= 10384 193
add0 10019
law 10386
refl 10382
law 10388
subst 10385 10381 10019 10387 10389
addS 10019 0
law 10391
subst 10350 10382 10379 10390 10392
refl 10348
law 10394
subst 10380 10348 10379 10393 10395
= 723 193
= 625 1
* 3731 1
* 3787 5
= 10400 1
+ 55 311
+ 218 2974
= 10403 1
+ 1 311
+ 5 2974
= 10406 8
refl 10405
law 10408
subst 10407 311 1076 3666 10409
+ 1 2974
= 10403 10411
refl 10402
law 10413
subst 10412 55 1 9450 10414
subst 10404 10405 10019 10410 10415
* 3787 1
+ 55 2899
= 10417 10418
spec 9068 112 9069
spec 10419 1 10420
subst 10401 10402 10019 10416 10421
= 625 64
refl 361
law 10424
subst 10423 356 3731 9898 10425
subst 10398 10399 10019 10422 10426
refl 501
law 10428
subst 10397 361 10019 10427 10429
subst 10347 10379 10348 10396 10430
subst 10347 10348 10020 10378 10431
refl 503
law 10433
subst 10346 501 10020 10432 10434
subst 10018 10339 10021 10344 10435
subst 10018 10021 9950 10338 10436
refl 504
law 10438
subst 10017 503 9950 10437 10439
subst 9518 9951 9531 10016 10440
subst 9518 9531 508 9946 10441
gen 10442
gen 10443
gen 10444
gen 10445
mp 513 9514 10446
intro 10447
imp 480 8264
all 10449
imp 10450 89
all 10451
imp 10452 89
imp 204 10453
all 10454
spec 10454 1 1425
spec 92 1 1425
mp 92 10456 10457
intro 10458
imp 360 8264
all 10460
imp 10461 89
all 10462
imp 10463 89
imp 436 10464
imp 10454 10465
all 10466
= 7 0
imp 10468 89
all 10469
imp 10470 89
imp 10471 491
all 10472
imp 10473 89
all 10474
imp 10475 89
imp 97 10476
ind 10454
* 6 112
s 10479
* 10480 1
* 238 0
s 10482
= 10481 10483
imp 10484 89
all 10485
imp 10486 89
imp 10471 10487
all 10488
spec 10474 0 1425
spec 181 1 1425
imp 97 186
imp 236 10492
imp 108 1435
imp 1385 10494
all 10495
spec 125 193 1425
spec 10496 0 10497
spec 10493 1 10498
mp 10471 10499 1425
mp 97 10500 2296
mp 180 10491 10501
intro 10502
dne 10503
intro 10504
gen 10505
mp 10489 10490 10506
intro 10507
intro 10508
mp 10477 10478 10509
spec 7458 5 7459
mp 102 10511 7461
mp 436 10512 1425
mp 204 1425 10513
= 7 618
imp 10515 89
all 10516
imp 10517 89
* 6951 17
s 10519
= 8274 10520
imp 10521 89
all 10522
imp 10523 89
imp 10518 10524
all 10525
imp 10526 89
all 10527
imp 10528 89
* 441 5
= 10530 8478
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
= 113 112
imp 10537 89
all 10538
imp 10539 89
* 571 5
= 10541 8489
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 8255 10548
imp 8417 10549
imp 6949 10550
imp 1259 10551
imp 1624 6995
imp 302 10553
all 10554
* 742 5
s 8514
= 10556 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 436 10564
imp 2030 10565
imp 10555 10566
imp 1677 10567
all 10568
= 59 747
imp 10570 89
all 10571
imp 10572 89
imp 421 10573
imp 302 10574
all 10575
* 775 5
* 6233 1
s 10578
= 10577 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 436 10586
imp 432 10587
imp 10576 10588
imp 2039 10589
all 10590
all 10591
spec 457 112 1425
spec 10592 17 10593
spec 10569 17 10594
spec 10552 5 10595
mp 417 10596 1425
mp 428 10597 1425
spec 92 17 1425
mp 10540 10598 10599
mp 797 10600 1425
= 7 620
imp 10602 89
all 10603
imp 10604 89
* 8619 17
s 10606
= 8647 10607
imp 10608 89
all 10609
imp 10610 89
imp 10605 10611
all 10612
imp 10613 89
all 10614
imp 10615 89
= 7 846
imp 10617 89
all 10618
imp 10619 89
* 7208 1
* 7239 17
s 10622
= 10621 10623
imp 10624 89
all 10625
imp 10626 89
imp 10620 10627
all 10628
imp 10629 89
all 10630
imp 10631 89
* 127 10607
+ 10633 17
* 8619 10634
s 10635
= 8647 10636
imp 10637 89
all 10638
imp 10639 89
imp 10605 10640
all 10641
* 17 8478
+ 10643 1
spec 10630 10644 1425
* 775 1
= 10646 5
imp 10647 89
all 10648
imp 10649 89
s 8724
* 8323 10651
* 112 10651
+ 10653 5
* 6951 10654
s 10655
= 1 10636
* 8619 1
s 10658
* 127 10659
+ 10660 1
* 8619 10661
s 10662
* 8621 10659
= 10663 10664
* 7239 1
s 10666
* 5 10667
+ 10668 1
* 7239 10669
s 10670
* 7239 5
s 10672
* 10673 10667
= 10671 10674
all 10675
spec 468 6951 1425
spec 10676 112 10677
spec 10665 5 10678
refl 10656
law 10680
subst 10657 10656 10652 10679 10681
= 1 127
imp 10683 89
* 8621 10607
= 8647 10685
imp 10686 89
all 10687
imp 10688 89
* 7239 252
s 10690
= 10646 10691
imp 10692 89
all 10693
imp 10694 89
* 10691 5
= 10646 10696
imp 10697 89
all 10698
imp 10699 89
imp 10695 10700
= 8571 17
imp 10702 89
all 10703
imp 10704 89
= 8571 69
imp 10706 89
all 10707
imp 10708 89
imp 10705 10709
all 10710
* 193 569
s 10712
spec 322 10713 1425
spec 10711 8323 10714
spec 10701 10651 10715
= 7 252
imp 10717 89
all 10718
imp 10719 89
= 10621 10691
imp 10721 89
all 10722
imp 10723 89
imp 2129 10724
spec 10725 1 1425
spec 209 127 8207
spec 325 1 1425
spec 324 127 10728
mp 10605 10729 1425
mp 1329 10727 10730
mp 10684 10731 1425
mp 10720 10726 10732
mp 8651 10716 10733
mp 10689 1425 10734
intro 10735
* 7239 112
s 10737
* 10691 10738
= 10621 10739
imp 10740 89
all 10741
imp 10742 89
subst 2141 1 127 1425 2260
* 846 747
s 10745
* 10746 1
= 10747 5
imp 10748 89
all 10749
imp 10750 89
* 10651 8323
= 1 10685
* 8621 1
* 1 8621
= 10754 10755
spec 66 8323 1425
spec 10756 10651 10757
refl 10652
law 10759
subst 10753 10652 10752 10758 10760
* 6203 1
= 10762 10607
imp 10763 89
all 10764
imp 10765 89
= 10747 10738
imp 10767 89
all 10768
imp 10769 89
* 10738 5
= 10747 10771
imp 10772 89
all 10773
imp 10774 89
imp 10770 10775
* 1542 780
s 10777
* 10778 1
= 10779 17
imp 10780 89
all 10781
imp 10782 89
= 10779 69
imp 10784 89
all 10785
imp 10786 89
imp 10783 10787
all 10788
spec 322 6174 1425
spec 10789 10651 10790
spec 10776 8323 10791
* 6174 17
= 10793 10651
spec 10764 17 1425
mp 10794 10795 1425
intro 10796
mp 10766 10792 10797
subst 10751 10752 10652 10761 10798
subst 10743 127 1 10744 10799
mp 10689 1425 10800
intro 10801
mp 10684 10736 10802
intro 10803
dne 10804
subst 10650 10652 10656 10682 10805
intro 10806
gen 10807
mp 10642 10645 10808
intro 10809
mp 10632 1425 10810
intro 10811
gen 10812
mp 10533 1425 10813
intro 10814
dne 10815
mp 10616 1425 10816
intro 10817
gen 10818
mp 10536 10601 10819
intro 10820
dne 10821
mp 10529 1425 10822
intro 10823
gen 10824
mp 10452 10514 10825
intro 10826
dne 10827
intro 10828
intro 10829
gen 10830
mp 10467 10510 10831
mp 10455 10459 10832
intro 10833
intro 10834
gen 10835
gen 10836
mp 500 10448 10837
intro 10838
s 148
* 17 10840
+ 10841 5
* 112 10842
s 10843
= 10844 1
* 17 17
* 5 10846
* 1 10847
+ 5125 9543
+ 10848 10849
+ 51 10850
s 406
* 10852 10840
= 1 10853
= 10853 1
+ 51 9543
+ 51 5125
* 10856 10857
+ 51 9521
+ 51 9519
* 10859 10860
= 10861 1
+ 10848 9543
+ 10857 10863
* 5 9524
+ 10865 9521
+ 10860 10866
= 10867 1
+ 5125 10863
+ 51 10869
+ 9519 10866
+ 51 10871
= 10872 289
+ 10865 1
+ 9519 10874
+ 9519 1
+ 10865 10876
= 10875 10877
+ 5294 8
+ 5294 1
+ 5 10880
= 10879 10881
all 10882
spec 34 5125 1425
spec 10883 10848 10884
spec 10878 9543 10885
refl 10870
law 10887
subst 10873 10869 10850 10886 10888
+ 10860 1
+ 51 10876
= 10890 10891
+ 9064 1
= 10893 10354
all 10894
spec 23 51 1425
spec 10895 5125 10896
spec 10892 10863 10897
subst 10868 10870 10851 10889 10898
* 51 10857
* 9543 10857
+ 10900 10901
* 51 10860
* 9521 10860
+ 10903 10904
= 10905 1
+ 10857 10901
+ 10860 10904
= 10908 10890
= 10904 1
+ 9543 10848
+ 9521 1
+ 1 9521
= 10912 10913
spec 15 9543 1425
spec 10914 10848 10915
* 9543 5125
+ 9828 10917
* 9521 51
* 9521 9519
+ 10919 10920
= 10921 1
+ 9543 10917
+ 9521 10920
= 10924 10912
= 10920 1
* 1 10846
* 5 10927
* 5 9523
* 17 10929
= 10930 1
* 64 10846
spec 9837 10846 9838
* 59 10846
* 69 9523
* 1 9523
= 10935 10936
= 70 5125
spec 66 5 1425
spec 10938 1 10939
refl 10934
law 10941
subst 10937 59 64 10940 10942
= 1 10935
* 148 1
* 112 59
= 10945 10946
all 10947
spec 86 5 1425
spec 10948 1 10949
spec 84 10846 10950
subst 10944 10934 10928 10951 10942
subst 10931 10934 10932 10943 10952
subst 10931 10932 10848 10933 10953
* 17 5125
* 5 10955
* 112 9519
* 17 10957
= 10958 70
= 10957 1
* 5125 17
* 9519 1
* 5 311
= 10962 10963
spec 85 17 3660
spec 10964 17 10965
* 70 17
* 148 112
= 10968 1076
= 311 1076
spec 66 17 1425
spec 10970 1 10971
refl 10967
law 10973
subst 10969 70 5125 10972 10974
= 1 10968
spec 9767 1 9768
spec 10947 17 10977
subst 10976 10967 10955 10978 10974
subst 10960 10967 10961 10975 10979
subst 10960 10961 10927 10966 10980
refl 10956
law 10982
subst 10959 10955 10927 10981 10983
* 17 311
= 9855 10985
spec 10948 17 10949
spec 10986 5125 10987
subst 10926 10956 10928 10984 10988
subst 10926 10928 10848 10954 10989
refl 10923
law 10991
subst 10925 10917 10848 10990 10992
+ 1 10920
= 10921 10994
spec 53 9543 1425
refl 10918
law 10997
subst 10995 9828 9543 10996 10998
subst 10922 10923 10911 10993 10999
* 9521 289
+ 10919 9855
= 11001 11002
* 9545 8
* 9545 5
+ 11005 9764
= 11004 11006
all 11007
spec 74 9543 1425
spec 11008 51 11009
spec 11003 5125 11010
subst 10910 10918 10911 11000 11011
subst 10910 10911 10863 10916 11012
refl 10907
law 11014
subst 10909 10901 10863 11013 11015
+ 1 10904
= 10905 11017
= 10903 1
* 51 51
* 51 5125
+ 11020 11021
* 51 9519
+ 11020 11023
= 11024 1
+ 51 11021
+ 51 11023
= 11027 289
spec 56 5125 1425
refl 11026
law 11030
subst 11028 11021 5125 11029 11031
+ 1 11023
= 11024 11033
spec 56 51 1425
refl 11022
law 11036
subst 11034 11020 51 11035 11037
subst 11025 11026 10857 11032 11038
* 51 289
+ 11020 55
= 11040 11041
spec 10323 51 10324
spec 11042 5125 11043
subst 11019 11022 10857 11039 11044
refl 10902
law 11046
subst 11018 10900 10857 11045 11047
subst 10906 10907 10864 11016 11048
* 10859 1
+ 55 9855
= 11050 11051
spec 9068 9543 9069
spec 11052 10857 11053
subst 10862 10902 10864 11049 11054
subst 10862 10864 10851 10899 11055
* 10856 459
* 10859 10840
= 11058 11050
= 10840 1
+ 5125 51
+ 1 9519
= 10876 11062
spec 15 5125 1425
spec 11063 51 11064
s 5125
+ 9519 51
= 1 11067
= 11067 1
+ 5125 0
s 11070
+ 9519 0
s 11072
= 11073 193
add0 5125
law 11075
refl 11071
law 11077
subst 11074 11070 5125 11076 11078
addS 5125 0
law 11080
subst 11069 11071 11066 11079 11081
refl 11061
law 11083
subst 11068 11061 11066 11082 11084
= 10840 193
refl 459
law 11087
subst 11086 70 5125 10972 11088
subst 11060 11066 11061 11085 11089
subst 11060 11061 10857 11065 11090
refl 11057
law 11092
subst 11059 459 10857 11091 11093
* 1 10840
= 10853 11095
= 10852 1
+ 9543 51
spec 10914 51 10915
s 9543
+ 9521 51
= 1 11101
= 11101 1
+ 9543 0
s 11104
+ 9521 0
s 11106
= 11107 193
add0 9543
law 11109
refl 11105
law 11111
subst 11108 11104 9543 11110 11112
addS 9543 0
law 11114
subst 11103 11105 11100 11113 11115
refl 11098
law 11117
subst 11102 11098 11100 11116 11118
= 10852 193
spec 10970 5 10971
refl 464
law 11122
subst 11120 69 9543 11121 11123
subst 11097 11100 11098 11119 11124
subst 11097 11098 10856 11099 11125
refl 465
law 11127
subst 11096 464 10856 11126 11128
subst 10855 11057 10858 11094 11129
subst 10855 10858 10851 11056 11130
subst 10854 465 10851 11131 11128
+ 10850 51
+ 9519 9521
+ 10865 11134
+ 11135 51
= 11136 1
+ 51 10849
+ 10848 11138
+ 10865 289
+ 51 10874
= 11140 11141
* 17 9548
+ 11143 8
+ 11143 1
+ 5 11145
= 11144 11146
all 11147
spec 34 10848 1425
spec 11148 51 11149
spec 11142 10849 11150
+ 10849 51
+ 10848 11152
+ 11134 51
+ 10865 11154
= 11155 10874
= 11154 1
+ 5125 10856
+ 9519 289
= 11159 10891
spec 10883 51 10884
spec 11160 9543 11161
+ 5125 11098
+ 9519 11101
= 11164 10876
refl 11163
law 11166
subst 11165 11098 10856 11099 11167
+ 11134 1
+ 9519 10912
= 11169 11170
+ 5294 5
+ 11172 1
= 11173 10879
all 11174
spec 23 5125 1425
spec 11175 9543 11176
spec 11171 51 11177
subst 11157 11163 11158 11168 11178
subst 11157 11158 11138 11162 11179
refl 11153
law 11181
subst 11156 11152 11138 11180 11182
+ 11135 1
+ 10865 11169
= 11184 11185
+ 11143 5
+ 11187 1
= 11188 11144
all 11189
spec 23 10848 1425
spec 11190 10849 11191
spec 11186 51 11192
subst 11137 11153 11139 11183 11193
subst 11137 11139 10851 11151 11194
s 10850
= 1 11136
+ 10850 0
s 11198
+ 11135 0
s 11200
= 11201 193
add0 10850
law 11203
refl 11199
law 11205
subst 11202 11198 10850 11204 11206
addS 10850 0
law 11208
subst 11137 11199 11196 11207 11209
refl 11133
law 11211
subst 11197 11133 11196 11210 11212
= 10844 193
= 10843 1
* 1 9543
+ 11216 5
+ 1 11217
* 17 11218
* 5 9521
+ 11220 17
+ 5 11221
* 112 11222
= 11223 1
* 17 11217
+ 70 11225
* 112 11221
+ 148 11227
= 11228 1
+ 5125 11225
+ 9519 11227
= 11231 10876
= 11227 1
* 17 11216
+ 11234 69
* 112 11220
+ 11236 406
= 11237 1
+ 10848 69
+ 10865 406
= 11240 10874
refl 11239
law 11242
subst 11241 69 9543 11121 11243
+ 1 406
= 11237 11245
= 11236 1
* 17 9543
* 1 11248
* 5 10217
= 11250 59
= 10217 1
* 9543 17
spec 10986 17 10987
* 69 17
= 10223 1076
refl 11255
law 11257
subst 11256 69 9543 11121 11258
= 1 10223
* 406 1
* 112 70
= 11261 11262
spec 9767 5 9768
spec 11263 17 11264
subst 11260 11255 11248 11265 11258
subst 11252 11255 11253 11259 11266
subst 11252 11253 10847 11254 11267
refl 11249
law 11269
subst 11251 11248 10847 11268 11270
* 5125 9543
spec 10964 9543 10965
* 70 9543
* 148 9521
= 11275 9522
refl 11274
law 11277
subst 11276 70 5125 10972 11278
= 1 11275
spec 10947 9543 10977
subst 11280 11274 11234 11281 11278
subst 11247 11274 11272 11279 11282
subst 11247 11272 11249 11273 11283
subst 11247 11249 10848 11271 11284
refl 11235
law 11286
subst 11246 11234 10848 11285 11287
subst 11238 11239 10863 11244 11288
+ 11220 1
* 112 11290
+ 11236 311
= 11291 11292
spec 9737 11216 9738
spec 11293 5 11294
subst 11233 11235 10863 11289 11295
refl 11230
law 11297
subst 11232 11225 10863 11296 11298
+ 1 11227
= 11228 11300
refl 11226
law 11302
subst 11301 70 5125 10972 11303
subst 11229 11230 10869 11299 11304
spec 9737 1 9738
spec 8916 11217 11306
subst 11224 11226 10869 11305 11307
subst 11224 10869 10850 10886 11308
= 10843 311
= 10842 1
+ 11217 1
+ 11221 5
= 11313 1
+ 11216 13
+ 11220 8
+ 5 11290
= 11316 11317
* 17 9545
+ 11319 8
+ 11319 1
+ 5 11321
= 11320 11322
all 11323
spec 34 11216 1425
spec 11324 1 11325
spec 11318 5 11326
+ 11216 8
+ 11220 18
= 11329 11290
refl 11328
law 11331
subst 11330 8 13 9106 11332
+ 11221 1
+ 11220 25
= 11334 11335
+ 11319 5
+ 11337 1
= 11338 11320
all 11339
spec 23 11216 1425
spec 11340 5 11341
spec 11336 1 11342
subst 11314 11328 11315 11333 11343
subst 11314 11315 11218 11327 11344
= 10842 13
= 10841 1
* 5 10857
* 17 10860
= 11349 1
+ 5 11216
spec 8233 11216 8234
* 5 5125
+ 8900 11353
* 17 9519
+ 8903 11355
= 11356 1
+ 5 11353
+ 17 11355
= 11359 25
= 11355 1
* 64 17
spec 9837 17 9838
* 59 17
* 69 112
= 11365 1076
refl 11364
law 11367
subst 11366 59 64 10940 11368
= 1 11365
spec 84 17 10950
subst 11370 11364 11353 11371 11368
subst 11361 11364 11362 11369 11372
subst 11361 11362 11216 11363 11373
refl 11358
law 11375
subst 11360 11353 11216 11374 11376
+ 1 11355
= 11356 11378
refl 11354
law 11380
subst 11379 8900 5 3471 11381
subst 11357 11358 11351 11377 11382
spec 8932 5125 8933
subst 11350 11354 11351 11383 11384
subst 11350 11351 11217 11352 11385
= 10841 70
refl 460
law 11388
subst 11387 459 10857 11091 11389
subst 11347 11348 11217 11386 11390
refl 461
law 11392
subst 11346 460 11217 11391 11393
subst 11311 11312 11218 11345 11394
refl 462
law 11396
subst 11310 461 11218 11395 11397
subst 11215 11219 10850 11309 11398
refl 463
law 11400
subst 11214 462 10850 11399 11401
subst 10845 11196 11133 11213 11402
subst 10845 11133 10851 11195 11403
subst 10845 10851 465 11132 11404
gen 11405
gen 11406
gen 11407
mp 469 10839 11408
intro 11409
* 5545 5
* 6174 1
s 11412
= 11411 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
= 58 252
imp 11421 89
all 11422
spec 6948 193 1425
spec 293 1 1425
mp 293 11424 11425
imp 692 186
imp 1431 11427
spec 10496 17 10497
spec 11428 112 11429
+ 193 5
= 11431 17
spec 478 5 1425
+ 6 17
= 11434 1
+ 51 13
+ 168 5
= 1 11437
= 11437 1
+ 3729 5
= 11440 1
+ 51 18
= 11442 289
refl 10354
law 11444
subst 11443 8 13 9106 11445
+ 3729 1
+ 51 25
= 11447 11448
spec 10895 5 10896
spec 11449 1 11450
subst 11441 10354 11436 11446 11451
= 11437 13
= 168 1
+ 5 51
spec 8233 51 8234
= 1 3757
= 3757 1
+ 5 0
s 11459
= 3765 193
add0 5
law 11462
refl 11460
law 11464
subst 11461 11459 5 11463 11465
addS 5 0
law 11467
subst 11458 11460 6 11466 11468
refl 11455
law 11470
subst 11457 11455 6 11469 11471
subst 11454 11455 9064 11456 11472
refl 7
law 11474
subst 11453 6 9064 11473 11475
subst 11439 10893 11436 11452 11476
subst 11438 7 11436 11477 11475
+ 289 5
spec 10895 1 10896
spec 10894 5 11480
= 11434 42
= 6 1
+ 1 51
spec 15 1 1425
spec 14 51 11485
= 1 11455
= 11455 1
+ 1 0
s 11489
= 11460 193
add0 1
law 11492
refl 11490
law 11494
subst 11491 11489 1 11493 11495
addS 1 0
law 11497
subst 11488 11490 193 11496 11498
refl 11484
law 11500
subst 11487 11484 193 11499 11501
subst 11483 11484 289 11486 11502
refl 11431
law 11504
subst 11482 193 289 11503 11505
subst 11435 11479 11436 11481 11506
subst 11435 11436 7 11478 11507
subst 11435 7 17 1425 11508
mp 11432 11433 11509
intro 11510
mp 480 11430 11511
mp 1964 11512 1425
mp 8255 11426 11513
* 7090 5
s 10762
= 11515 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
* 5545 1
* 5544 5544
* 5544 11525
s 11526
= 11524 11527
imp 11528 89
all 11529
= 289 5544
imp 11531 89
all 11532
imp 11533 89
spec 404 437 1425
= 289 625
imp 11536 89
all 11537
imp 11538 89
imp 302 11539
imp 8425 11540
spec 309 168 1425
spec 11541 252 11542
mp 8421 11543 8456
mp 1677 11544 1425
mp 11534 11535 11545
* 620 747
s 11547
* 11548 5
s 10747
= 11549 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
* 618 17
* 618 7089
* 11558 11559
+ 11560 5
* 7090 11561
= 11562 11516
imp 11563 89
all 11564
imp 11565 89
* 356 5544
* 2176 11567
+ 11568 1
spec 11555 11569 1425
* 5545 11569
* 6174 11568
s 11572
= 11571 11573
spec 11564 11568 1425
= 11562 1
* 5545 11568
+ 11577 11524
* 7090 11560
+ 11579 11515
= 11580 1
+ 11577 11527
* 7089 7089
* 7089 11583
s 11584
+ 11579 11585
= 11586 1
* 570 11568
s 11588
+ 11577 11589
* 6112 11560
s 11591
+ 11579 11592
= 11593 1
+ 5545 570
* 11595 11568
s 11596
+ 7090 6112
* 11598 11560
s 11599
* 1 11560
s 11601
= 11600 11602
= 1 6203
= 6203 1
+ 356 168
* 11606 569
s 11607
+ 618 356
* 11609 576
s 11610
= 11611 1
+ 5544 570
s 11613
= 1 11598
+ 7090 1
+ 7089 1
s 11617
= 11616 11618
spec 11 5544 1425
spec 11619 570 11620
refl 11595
law 11622
subst 11615 11595 11614 11621 11623
= 11611 193
* 11609 1
+ 628 361
= 11626 11627
+ 620 5
* 11629 1
+ 7687 59
= 11630 11631
all 11632
spec 80 356 1425
spec 11633 168 11634
spec 11628 569 11635
refl 11608
law 11637
subst 11625 11607 11613 11636 11638
subst 11612 11614 11595 11624 11639
s 3553
= 6203 11641
+ 356 17
s 11643
= 1 11609
addS 356 17
law 11646
refl 11606
law 11648
subst 11645 11606 11644 11647 11649
= 620 193
+ 618 112
= 1 11652
refl 11643
law 11654
subst 11653 11643 127 1425 11655
refl 618
law 11657
subst 11651 127 11643 11656 11658
subst 9075 11644 11606 11650 11659
refl 6174
law 11661
subst 11642 618 11606 11660 11662
subst 11605 11608 11595 11640 11663
subst 11604 6174 11595 11664 11662
refl 11597
law 11666
subst 11603 11595 6174 11665 11667
+ 11577 11588
s 11669
+ 11579 11591
s 11671
= 11672 193
= 1 11599
* 11598 1
* 7090 1
* 6112 1
+ 11676 11677
= 11675 11678
+ 11548 5
* 11680 1
* 11548 1
+ 11682 59
= 11681 11683
all 11684
spec 80 5545 1425
spec 11685 570 11686
spec 11679 11568 11687
refl 11596
law 11689
subst 11674 11596 11669 11688 11690
refl 11670
law 11692
subst 11673 11669 11596 11691 11693
addS 11577 11588
law 11695
subst 11594 11670 11597 11694 11696
subst 11594 11597 11573 11668 11697
+ 11579 193
= 11586 11699
= 1 11591
= 11591 1
* 168 2176
* 569 11567
* 11703 11704
* 576 11559
* 1 11706
= 11707 11584
* 356 11558
= 1 11709
= 11709 1
* 168 5
* 356 11712
* 356 17
* 618 11714
= 11715 628
refl 11713
law 11717
subst 11716 11712 569 1425 11718
+ 11220 9519
+ 9543 11720
+ 5 11721
= 1 11715
= 11715 1
+ 5 9543
* 3731 11725
* 3787 9526
= 11727 1
+ 11725 11720
+ 9526 1
+ 17 10912
= 11730 11731
spec 8806 9543 8807
spec 11732 11720 11733
* 51 11725
* 112 11725
+ 11735 11736
* 51 9526
* 127 9526
+ 11738 11739
= 11740 1
+ 11725 11736
+ 9526 11739
= 11743 11730
= 11739 1
+ 9519 11220
+ 1 5294
= 10880 11747
spec 15 9519 1425
spec 11748 11220 11749
* 112 9543
+ 148 11751
* 127 9521
+ 146 11753
= 11754 1
+ 9519 11751
+ 5294 11753
= 11757 10880
= 11753 1
* 5 406
* 17 3392
= 11761 70
refl 11760
law 11763
subst 11762 406 9521 9924 11764
* 9519 17
* 5294 1
* 17 2899
= 11767 11768
spec 10948 112 10949
spec 11769 17 11770
* 148 17
* 146 112
= 11773 1076
refl 11772
law 11775
subst 11774 148 9519 10252 11776
= 1 11773
* 146 1
* 127 70
= 11779 11780
spec 3678 5 3679
spec 11781 17 11782
subst 11778 11772 11751 11783 11776
subst 11759 11772 11766 11777 11784
subst 11759 11766 11760 11771 11785
subst 11759 11760 11220 11765 11786
refl 11756
law 11788
subst 11758 11751 11220 11787 11789
+ 1 11753
= 11754 11791
refl 11752
law 11793
subst 11792 148 9519 10252 11794
subst 11755 11756 11746 11790 11795
* 127 25
+ 146 2899
= 11797 11798
* 252 8
+ 3674 2904
= 11800 11801
all 11802
spec 74 112 1425
spec 11803 5 11804
spec 11799 9543 11805
subst 11745 11752 11746 11796 11806
subst 11745 11746 11720 11750 11807
refl 11742
law 11809
subst 11744 11736 11720 11808 11810
+ 1 11739
= 11740 11812
= 11738 1
* 51 9543
+ 218 11815
+ 4503 10298
= 11817 1
+ 5 11815
+ 17 10298
= 11820 25
spec 56 9543 1425
refl 11819
law 11823
subst 11821 11815 9543 11822 11824
+ 1 10298
= 11817 11826
refl 11816
law 11828
subst 11827 218 5 10312 11829
subst 11818 11819 11725 11825 11830
spec 10319 9543 10325
subst 11814 11816 11725 11831 11832
refl 11737
law 11834
subst 11813 11735 11725 11833 11835
subst 11741 11742 11729 11811 11836
spec 10419 11725 10420
subst 11728 11737 11729 11837 11838
subst 11728 11729 11722 11734 11839
* 3731 11712
* 3787 11714
= 11842 10417
= 11714 1
* 3729 5
* 3731 17
= 11846 1
+ 218 69
+ 4503 406
= 11849 1
+ 5 69
+ 17 406
= 11852 25
refl 11851
law 11854
subst 11853 69 9543 11121 11855
= 11849 11245
refl 11848
law 11858
subst 11857 218 5 10312 11859
subst 11850 11851 11725 11856 11860
= 10399 10402
spec 9068 17 9069
spec 11862 5 11863
subst 11847 11848 11725 11861 11864
= 11714 5125
refl 11712
law 11867
subst 11866 168 3729 3777 11868
subst 11844 11845 11725 11865 11869
refl 11841
law 11871
subst 11843 11712 11725 11870 11872
* 1 11714
= 11715 11874
subst 11875 356 3731 9898 11718
subst 11724 11841 11726 11873 11876
subst 11724 11726 11722 11840 11877
subst 11723 11713 11722 11878 11718
+ 5 9519
* 3729 11880
+ 17 5294
* 3731 11882
= 11883 1
+ 9543 11220
+ 11880 11885
+ 9521 11319
+ 11882 11887
= 11888 1
+ 9519 11885
+ 5 11890
+ 5294 11887
+ 17 11892
= 11893 25
= 11892 1
+ 9543 11746
+ 5294 11319
+ 9521 11897
= 11898 10912
refl 11896
law 11900
subst 11899 11746 11720 11750 11901
+ 5294 10912
+ 9521 10880
= 11903 11904
+ 854 8
+ 854 1
+ 5 11907
= 11906 11908
all 11909
spec 34 9519 1425
spec 11910 9543 11911
spec 11905 11220 11912
subst 11895 11896 11721 11902 11913
refl 11891
law 11915
subst 11894 11890 11721 11914 11916
+ 11882 1
+ 17 10880
= 11918 11919
spec 8806 9519 8807
spec 11920 11885 11921
subst 11889 11891 11722 11917 11922
* 51 11880
* 17 11880
+ 11924 11925
* 51 11882
* 112 11882
+ 11927 11928
= 11929 1
+ 11880 11925
+ 11882 11928
= 11932 11918
= 11928 1
+ 69 11355
* 112 5294
+ 406 11936
= 11937 1
+ 9543 11355
+ 9521 11936
= 11940 10912
= 11936 1
* 9543 112
spec 10986 112 10987
* 406 127
= 11945 2816
refl 11365
law 11947
subst 11946 69 9543 11121 11948
= 1 11945
spec 11263 112 11264
subst 11950 11365 11355 11951 11948
subst 11942 11365 11943 11949 11952
subst 11942 11943 11220 11944 11953
refl 11939
law 11955
subst 11941 11355 11220 11954 11956
+ 1 11936
= 11937 11958
refl 11935
law 11960
subst 11959 69 9543 11121 11961
subst 11938 11939 11885 11957 11962
* 112 25
+ 406 311
= 11964 11965
spec 9737 5 9738
spec 11966 9519 11967
subst 11934 11935 11885 11963 11968
refl 11931
law 11970
subst 11933 11925 11885 11969 11971
+ 1 11928
= 11929 11973
= 11927 1
+ 218 11023
* 51 5294
+ 4503 11977
= 11978 1
+ 5 11023
+ 17 11977
= 11981 25
spec 56 9519 1425
refl 11980
law 11984
subst 11982 11023 9519 11983 11985
+ 1 11977
= 11978 11987
refl 11976
law 11989
subst 11988 218 5 10312 11990
subst 11979 11980 11880 11986 11991
spec 10319 9519 10325
subst 11975 11976 11880 11992 11993
refl 11926
law 11995
subst 11974 11924 11880 11994 11996
subst 11930 11931 11886 11972 11997
spec 11862 11880 11863
subst 11884 11926 11886 11998 11999
subst 11884 11886 11722 11923 12000
* 3729 2176
* 3731 11558
= 12003 10399
= 11558 1
* 3731 5
* 3787 17
= 12007 1
+ 218 148
+ 4503 146
= 12010 1
+ 5 148
+ 17 146
= 12013 25
refl 12012
law 12015
subst 12014 148 9519 10252 12016
+ 1 146
= 12010 12018
refl 12009
law 12020
subst 12019 218 5 10312 12021
subst 12011 12012 11880 12017 12022
spec 10419 5 10420
subst 12008 12009 11880 12023 12024
= 11558 5125
refl 2176
law 12027
subst 12026 356 3731 9898 12028
subst 12005 12006 11880 12025 12029
refl 12002
law 12031
subst 12004 2176 11880 12030 12032
* 1 11558
= 11709 12034
refl 11703
law 12036
subst 12035 168 3729 3777 12037
subst 11711 12002 11881 12033 12038
subst 11711 11881 11722 12001 12039
subst 11711 11722 11713 11879 12040
subst 11711 11713 5544 11719 12041
subst 11710 11703 5544 12042 12037
* 7089 1
= 12044 11584
= 1 11706
= 11706 1
* 569 356
* 12048 5544
* 576 618
* 12050 7089
* 1 7089
= 12051 12052
* 576 1
= 12054 3553
spec 66 569 1425
spec 12055 356 12056
refl 12049
law 12058
subst 12053 12048 5544 12057 12059
= 1 12051
* 12050 1
* 576 628
= 12062 12063
* 747 5
* 12065 1
* 747 59
= 12066 12067
all 12068
spec 86 569 1425
spec 12069 356 12070
spec 12064 5544 12071
subst 12061 12049 11704 12072 12059
subst 12047 12049 11525 12060 12073
refl 11704
law 12075
subst 12046 11704 11525 12074 12076
refl 11526
law 12078
subst 12045 11525 11704 12077 12079
subst 11708 5544 11703 12043 12080
* 11558 1
* 6112 12082
* 11709 12054
= 12083 12084
* 6158 59
* 747 1
* 625 12087
= 12086 12088
all 12089
* 4417 59
* 1049 70
= 12091 12092
all 12093
all 12094
spec 412 168 1425
spec 12095 569 12096
spec 12090 2176 12097
spec 12085 11567 12098
subst 11702 11705 11526 12081 12099
refl 11588
law 12101
subst 11701 11588 11526 12100 12102
refl 11582
law 12104
subst 11700 11526 11588 12103 12105
subst 11587 11590 11573 11698 12106
+ 11579 1
= 11580 12108
refl 11578
law 12110
subst 12109 11524 11527 1425 12111
subst 11581 11582 11573 12107 12112
+ 11560 1
* 7090 12114
+ 11579 11676
= 12115 12116
* 11548 8
+ 11549 11682
= 12118 12119
all 12120
spec 74 5545 1425
spec 12121 11568 12122
spec 12117 1 12123
subst 11576 11578 11573 12113 12124
mp 11574 11575 12125
intro 12126
mp 11566 11570 12127
intro 12128
mp 11557 1425 12129
intro 12130
gen 12131
mp 11530 11546 12132
intro 12133
dne 12134
mp 11523 1425 12135
intro 12136
gen 12137
mp 11423 11514 12138
intro 12139
dne 12140
mp 11420 1425 12141
intro 12142
gen 12143
mp 435 1425 12144
intro 12145
dne 12146
intro 12147
intro 12148
intro 12149
intro 12150
gen 12151
gen 12152
gen 12153
gen 12154
mp 458 11410 12155
intro 12156
* 3392 69
= 12158 1
* 112 83
* 112 69
* 127 12161
= 12162 1
* 112 9836
* 146 148
= 1 12165
spec 11781 70 11782
refl 408
law 12168
subst 12166 408 12164 12167 12169
= 12162 2899
= 12161 1
* 17 148
= 1 12173
= 12173 1
= 12173 70
refl 9836
law 12177
subst 12176 70 5125 10972 12178
subst 12175 11353 11216 11374 12179
subst 12174 9836 11216 12180 12178
* 17 64
= 11751 1
* 1 69
= 11760 59
refl 12184
law 12186
subst 12185 69 9543 11121 12187
* 5125 5
spec 10964 5 10965
* 70 5
= 11772 5125
refl 12191
law 12193
subst 12192 70 5125 10972 12194
= 1 11772
spec 10947 5 10977
subst 12196 12191 12182 12197 12194
subst 12183 12191 12189 12195 12198
subst 12183 12189 12184 12190 12199
subst 12183 12184 11216 12188 12200
= 12161 311
refl 83
law 12203
subst 12202 59 64 10940 12204
subst 12172 12182 11216 12201 12205
subst 12172 11216 9836 12181 12206
refl 12160
law 12208
subst 12171 83 9836 12207 12209
subst 12163 12164 408 12170 12210
spec 10232 59 10233
subst 12159 12160 408 12211 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 413 12157 12217
intro 12218
spec 395 1 1425
mp 302 12220 1425
* 168 1
* 17 10846
s 12223
= 12222 12224
imp 12225 89
all 12226
imp 12227 89
s 59
* 6 12229
= 12230 399
spec 12226 12229 1425
s 64
* 193 12233
* 1 1
* 1 12235
s 12236
= 12234 12237
subst 2853 5 193 1425 2861
* 6 5
s 12240
* 5791 12241
= 12242 1
+ 12235 12236
+ 12235 12244
+ 12235 12245
+ 1 12246
+ 1 12247
+ 1 12248
+ 51 12249
+ 51 12250
* 193 193
* 193 12252
s 12253
* 6 6
* 6 12255
s 12256
= 1 12257
= 12257 1
+ 12250 51
+ 397 398
+ 397 12261
+ 397 12262
+ 5 12263
+ 5 12264
+ 5 12265
+ 51 12266
+ 12267 51
= 12268 1
+ 12249 51
+ 51 12270
+ 12266 51
+ 51 12272
= 12273 289
= 12272 1
+ 51 12248
+ 1 12276
spec 10355 12248 10357
+ 12248 51
+ 1 12279
+ 12265 51
+ 5 12281
= 12282 8
= 12281 1
+ 51 12247
+ 1 12285
spec 10355 12247 10357
+ 12247 51
+ 1 12288
+ 12264 51
+ 5 12290
= 12291 8
= 12290 1
+ 51 12246
+ 1 12294
spec 10355 12246 10357
+ 12246 51
+ 1 12297
+ 12263 51
+ 5 12299
= 12300 8
= 12299 1
+ 51 12245
+ 12235 12303
+ 397 289
+ 397 1
+ 51 12306
= 12305 12307
+ 10846 8
+ 10846 1
+ 5 12310
= 12309 12311
all 12312
spec 34 12235 1425
spec 12313 51 12314
spec 12308 12245 12315
+ 12245 51
+ 12235 12317
+ 12262 51
+ 397 12319
= 12320 12306
= 12319 1
+ 51 12244
+ 12235 12323
spec 12308 12244 12315
+ 12244 51
+ 12235 12326
+ 12261 51
+ 397 12328
= 12329 12306
= 12328 1
+ 51 12236
+ 12235 12332
spec 12308 12236 12315
+ 12236 51
+ 12235 12335
+ 398 51
+ 397 12337
= 12338 12306
+ 398 1
+ 1 398
= 12340 12341
spec 15 12236 1425
spec 12342 51 12343
refl 12336
law 12345
subst 12339 12335 12332 12344 12346
+ 12261 1
+ 397 12340
= 12348 12349
+ 10846 5
+ 12351 1
= 12352 12309
all 12353
spec 23 12235 1425
spec 12354 12236 12355
spec 12350 51 12356
subst 12331 12336 12333 12347 12357
subst 12331 12333 12323 12334 12358
refl 12327
law 12360
subst 12330 12326 12323 12359 12361
+ 12262 1
+ 397 12348
= 12363 12364
spec 12354 12244 12355
spec 12365 51 12366
subst 12322 12327 12324 12362 12367
subst 12322 12324 12303 12325 12368
refl 12318
law 12370
subst 12321 12317 12303 12369 12371
+ 12263 1
+ 397 12363
= 12373 12374
spec 12354 12245 12355
spec 12375 51 12376
subst 12302 12318 12304 12372 12377
subst 12302 12304 12294 12316 12378
refl 12298
law 12380
subst 12301 12297 12294 12379 12381
+ 12264 1
+ 5 12373
= 12383 12384
spec 22 12246 8849
spec 12385 51 12386
subst 12293 12298 12295 12382 12387
subst 12293 12295 12285 12296 12388
refl 12289
law 12390
subst 12292 12288 12285 12389 12391
+ 12265 1
+ 5 12383
= 12393 12394
spec 22 12247 8849
spec 12395 51 12396
subst 12284 12289 12286 12392 12397
subst 12284 12286 12276 12287 12398
refl 12280
law 12400
subst 12283 12279 12276 12399 12401
+ 12266 1
+ 5 12393
= 12403 12404
spec 22 12248 8849
spec 12405 51 12406
subst 12275 12280 12277 12402 12407
subst 12275 12277 12250 12278 12408
refl 12271
law 12410
subst 12274 12270 12250 12409 12411
+ 12267 1
+ 51 12403
= 12413 12414
spec 10895 12249 10896
spec 12415 51 12416
subst 12269 12271 12251 12412 12417
s 12250
= 1 12268
+ 12250 0
s 12421
+ 12267 0
s 12423
= 12424 193
add0 12250
law 12426
refl 12422
law 12428
subst 12425 12421 12250 12427 12429
addS 12250 0
law 12431
subst 12269 12422 12419 12430 12432
refl 12260
law 12434
subst 12420 12260 12419 12433 12435
= 12257 193
= 12256 1
+ 1 12235
+ 1 12439
+ 51 12440
* 289 12441
+ 5 397
+ 5 12443
+ 51 12444
* 9064 12445
= 12446 1
+ 1 12245
+ 12441 12448
+ 5 12262
+ 12445 12450
= 12451 1
+ 12440 12448
+ 51 12453
+ 12444 12450
+ 51 12455
= 12456 289
= 12455 1
+ 12439 12448
+ 1 12459
+ 12443 12450
+ 5 12461
= 12462 8
= 12461 1
+ 12235 12448
+ 1 12465
+ 397 12450
+ 5 12467
= 12468 8
+ 397 8
+ 5 12306
= 12470 12471
spec 12313 1 12314
spec 12472 12245 12473
refl 12466
law 12475
subst 12469 12465 12247 12474 12476
+ 12443 1
= 12478 12471
spec 22 12235 8849
spec 12479 12448 12480
subst 12464 12466 12248 12477 12481
refl 12460
law 12483
subst 12463 12459 12248 12482 12484
+ 12444 1
+ 5 12478
= 12486 12487
spec 22 12439 8849
spec 12488 12448 12489
subst 12458 12460 12249 12485 12490
refl 12454
law 12492
subst 12457 12453 12249 12491 12493
+ 12445 1
+ 51 12486
= 12495 12496
spec 10895 12440 10896
spec 12497 12448 12498
subst 12452 12454 12250 12494 12499
* 51 12441
* 1 12441
+ 12501 12502
* 51 12445
* 5 12445
+ 12504 12505
= 12506 1
+ 12441 12502
+ 12445 12505
= 12509 12495
= 12505 1
* 1 12440
+ 52 12512
* 5 12444
+ 8900 12514
= 12515 1
+ 1 12512
+ 5 12514
= 12518 8
= 12514 1
* 1 12439
+ 12235 12521
* 5 12443
+ 397 12523
= 12524 12306
* 5 8
+ 397 59
= 12526 12527
spec 73 1 8953
spec 12528 12235 12529
refl 12522
law 12531
subst 12525 12521 12244 12530 12532
spec 12528 12439 12529
subst 12520 12522 12245 12533 12534
refl 12517
law 12536
subst 12519 12512 12245 12535 12537
+ 1 12514
= 12515 12539
refl 12513
law 12541
subst 12540 52 1 8961 12542
subst 12516 12517 12448 12538 12543
spec 8968 12440 8969
subst 12511 12513 12448 12544 12545
refl 12508
law 12547
subst 12510 12502 12448 12546 12548
+ 1 12505
= 12506 12550
= 12504 1
* 51 12440
+ 11020 12553
* 51 12444
+ 11020 12555
= 12556 1
+ 51 12553
+ 51 12555
= 12559 289
= 12555 1
* 51 12439
+ 55 12562
* 51 12443
+ 218 12564
= 12565 1
+ 1 12562
+ 5 12564
= 12568 8
= 12564 1
* 51 12235
+ 55 12571
* 51 397
+ 218 12573
= 12574 1
+ 1 12571
+ 5 12573
= 12577 8
spec 56 12235 1425
refl 12576
law 12580
subst 12578 12571 12235 12579 12581
+ 1 12573
= 12574 12583
refl 12572
law 12585
subst 12584 55 1 9450 12586
subst 12575 12576 12439 12582 12587
spec 10323 1 10324
spec 10322 12235 12589
subst 12570 12572 12439 12588 12590
refl 12567
law 12592
subst 12569 12562 12439 12591 12593
+ 1 12564
= 12565 12595
refl 12563
law 12597
subst 12596 55 1 9450 12598
subst 12566 12567 12440 12594 12599
spec 10322 12439 12589
subst 12561 12563 12440 12600 12601
refl 12558
law 12603
subst 12560 12553 12440 12602 12604
+ 1 12555
= 12556 12606
refl 12554
law 12608
subst 12607 11020 51 11035 12609
subst 12557 12558 12441 12605 12610
spec 11042 12440 11043
subst 12552 12554 12441 12611 12612
refl 12503
law 12614
subst 12551 12501 12441 12613 12615
subst 12507 12508 12449 12549 12616
spec 9068 1 9069
spec 9067 12441 12618
subst 12447 12503 12449 12617 12619
subst 12447 12449 12250 12500 12620
* 289 12252
* 9064 12255
= 12623 9065
= 12255 1
* 289 289
* 9064 9064
= 12627 1
+ 289 12439
spec 10894 12439 11480
* 1 289
+ 11040 12631
* 51 9064
* 5 9064
+ 12633 12634
= 12635 1
+ 289 12631
+ 9064 12634
= 12638 10893
= 12634 1
+ 52 12235
+ 8900 397
+ 1 397
= 12642 12643
refl 12641
law 12645
subst 12644 52 1 8961 12646
spec 8968 1 8969
subst 12640 12641 12439 12647 12648
refl 12637
law 12650
subst 12639 12631 12439 12649 12651
+ 1 12634
= 12635 12653
= 12633 1
+ 11020 218
= 12656 1
+ 51 55
+ 51 218
= 12659 289
refl 12658
law 12661
subst 12660 55 1 9450 12662
+ 1 218
= 12656 12664
refl 11041
law 12666
subst 12665 11020 51 11035 12667
subst 12657 12658 289 12663 12668
spec 11042 1 11043
subst 12655 11041 289 12669 12670
refl 12632
law 12672
subst 12654 11040 289 12671 12673
subst 12636 12637 12629 12652 12674
spec 9067 289 12618
subst 12628 12632 12629 12675 12676
subst 12628 12629 12441 12630 12677
* 289 193
* 9064 6
= 12680 9065
refl 12679
law 12682
subst 12681 193 289 11503 12683
* 1 6
= 12255 12685
refl 12252
law 12687
subst 12686 193 289 11503 12688
subst 12625 12679 12626 12684 12689
subst 12625 12626 12441 12678 12690
refl 12622
law 12692
subst 12624 12252 12441 12691 12693
* 1 12255
= 12256 12695
refl 12253
law 12697
subst 12696 193 289 11503 12698
subst 12438 12622 12442 12694 12699
subst 12438 12442 12250 12621 12700
refl 12254
law 12702
subst 12437 12253 12250 12701 12703
subst 12259 12419 12260 12436 12704
subst 12259 12260 12251 12418 12705
subst 12258 12254 12251 12706 12703
+ 51 289
+ 51 12439
* 12708 12709
+ 51 9064
+ 51 12443
* 12711 12712
= 12713 1
+ 1 12448
+ 51 12715
+ 12709 12716
+ 5 12450
+ 51 12718
+ 12712 12719
= 12720 1
+ 12439 12716
+ 51 12722
+ 12443 12719
+ 51 12724
= 12725 289
= 12724 1
+ 12235 12716
+ 1 12728
+ 397 12719
+ 5 12730
= 12731 8
= 12730 1
+ 12235 12715
+ 51 12734
+ 397 12718
+ 51 12736
= 12737 289
= 12736 1
spec 12472 12448 12473
subst 12739 12466 12248 12477 12740
refl 12735
law 12742
subst 12738 12734 12248 12741 12743
spec 12308 12715 12315
subst 12733 12735 12276 12744 12745
refl 12729
law 12747
subst 12732 12728 12276 12746 12748
spec 12479 12716 12480
subst 12727 12729 12277 12749 12750
subst 12727 12277 12250 12278 12751
refl 12723
law 12753
subst 12726 12722 12250 12752 12754
+ 12712 1
+ 51 12478
= 12756 12757
spec 10895 12439 10896
spec 12758 12716 12759
subst 12721 12723 12251 12755 12760
* 51 12709
* 289 12709
+ 12762 12763
* 51 12712
* 9064 12712
+ 12765 12766
= 12767 1
+ 12709 12763
+ 12712 12766
= 12770 12756
= 12766 1
+ 1 12244
+ 12709 12773
+ 5 12261
+ 12712 12775
= 12776 1
+ 12439 12773
+ 51 12778
+ 12443 12775
+ 51 12780
= 12781 289
= 12780 1
+ 12235 12773
+ 1 12784
+ 397 12775
+ 5 12786
= 12787 8
spec 12472 12244 12473
refl 12785
law 12790
subst 12788 12784 12448 12789 12791
spec 12479 12773 12480
subst 12783 12785 12715 12792 12793
refl 12779
law 12795
subst 12782 12778 12715 12794 12796
spec 12758 12773 12759
subst 12777 12779 12716 12797 12798
* 1 12709
+ 12762 12800
* 5 12712
+ 12765 12802
= 12803 1
+ 12709 12800
+ 12712 12802
= 12806 12756
= 12802 1
+ 52 12521
+ 8900 12523
= 12810 1
+ 1 12521
+ 5 12523
= 12813 8
refl 12812
law 12815
subst 12814 12521 12244 12530 12816
+ 1 12523
= 12810 12818
refl 12809
law 12820
subst 12819 52 1 8961 12821
subst 12811 12812 12773 12817 12822
spec 8968 12439 8969
subst 12808 12809 12773 12823 12824
refl 12805
law 12826
subst 12807 12800 12773 12825 12827
+ 1 12802
= 12803 12829
= 12765 1
+ 11020 12562
+ 11020 12564
= 12833 1
+ 51 12562
+ 51 12564
= 12836 289
refl 12835
law 12838
subst 12837 12562 12439 12591 12839
= 12833 12595
refl 12832
law 12842
subst 12841 11020 51 11035 12843
subst 12834 12835 12709 12840 12844
spec 11042 12439 11043
subst 12831 12832 12709 12845 12846
refl 12801
law 12848
subst 12830 12762 12709 12847 12849
subst 12804 12805 12774 12828 12850
spec 9067 12709 12618
subst 12772 12801 12774 12851 12852
subst 12772 12774 12716 12799 12853
refl 12769
law 12855
subst 12771 12763 12716 12854 12856
+ 1 12766
= 12767 12858
refl 12764
law 12860
subst 12859 12762 12709 12847 12861
subst 12768 12769 12717 12857 12862
* 12711 1
+ 55 9065
= 12864 12865
spec 9068 289 9069
spec 12866 12709 12867
subst 12714 12764 12717 12863 12868
subst 12714 12717 12251 12761 12869
* 193 1
s 12871
* 12708 12872
* 12711 12241
= 12874 12864
= 12241 1
+ 12439 51
+ 12443 51
= 12878 1
+ 51 12235
+ 1 12880
spec 10355 12235 10357
+ 12235 51
+ 1 12883
+ 397 51
+ 5 12885
= 12886 8
= 12306 12643
spec 15 12235 1425
spec 12888 51 12889
refl 12884
law 12891
subst 12887 12883 12880 12890 12892
spec 12479 51 12480
subst 12879 12884 12881 12893 12894
subst 12879 12881 12709 12882 12895
s 12439
= 1 12878
+ 12439 0
s 12899
+ 12443 0
s 12901
= 12902 193
add0 12439
law 12904
refl 12900
law 12906
subst 12903 12899 12439 12905 12907
addS 12439 0
law 12909
subst 12879 12900 12897 12908 12910
refl 12877
law 12912
subst 12898 12877 12897 12911 12913
= 12241 193
= 12240 1
* 289 1
* 9064 5
= 12918 1
+ 55 12235
+ 218 397
= 12921 12643
refl 12920
law 12923
subst 12922 55 1 9450 12924
spec 9067 1 12618
subst 12919 12920 12439 12925 12926
= 12240 64
refl 12871
law 12929
subst 12928 193 289 11503 12930
subst 12916 12917 12439 12927 12931
refl 12872
law 12933
subst 12915 12871 12439 12932 12934
subst 12876 12897 12877 12914 12935
subst 12876 12877 12709 12896 12936
refl 12873
law 12938
subst 12875 12872 12709 12937 12939
* 1 12241
= 12242 12941
s 193
= 5791 1
+ 289 51
+ 9064 51
= 12946 1
+ 51 11484
+ 51 11455
= 12949 289
refl 12948
law 12951
subst 12950 11484 289 11486 12952
spec 10894 51 11480
subst 12947 12948 12708 12953 12954
s 289
= 1 12946
+ 289 0
s 12958
+ 9064 0
s 12960
= 12961 193
add0 289
law 12963
refl 12959
law 12965
subst 12962 12958 289 12964 12966
addS 289 0
law 12968
subst 12947 12959 12956 12967 12969
refl 12945
law 12971
subst 12957 12945 12956 12970 12972
= 5791 193
refl 12943
law 12975
subst 12974 193 289 11503 12976
subst 12944 12956 12945 12973 12977
subst 12944 12945 12708 12955 12978
* 12943 12872
refl 12980
law 12981
subst 12942 12943 12708 12979 12982
subst 12243 12873 12710 12940 12983
subst 12243 12710 12251 12870 12984
subst 12243 12251 12254 12707 12985
subst 12238 193 5 12239 12986
mp 12231 12232 12987
intro 12988
mp 12228 1425 12989
intro 12990
gen 12991
mp 196 12221 12992
intro 12993
dne 12994
intro 12995
gen 12996
mp 405 12219 12997
intro 12998
spec 198 1 1425
mp 302 2725 1425
mp 1864 13001 2735
intro 13002
mp 192 13000 13003
intro 13004
gen 13005
mp 396 12999 13006
intro 13007
imp 383 89
all 13009
= 7479 17
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 673 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
* 193 5
spec 373 13021 1425
spec 13020 17 13022
imp 681 89
all 13024
imp 13025 89
spec 13024 1 1425
imp 7486 681
* 438 1
+ 13029 5
= 13030 569
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 5259 13035
imp 13036 89
imp 13037 5268
all 13038
= 376 576
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 242 13044
imp 13045 89
= 576 244
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 242 13051
imp 13052 89
imp 13046 13053
all 13054
all 13055
spec 387 112 1425
spec 13056 17 13057
spec 13039 5 13058
spec 13028 1 13059
mp 383 13060 1425
mp 251 13027 13061
intro 13062
mp 13026 1425 13063
intro 13064
gen 13065
mp 13010 13023 13066
intro 13067
dne 13068
gen 13069
gen 13070
gen 13071
mp 394 13008 13072
intro 13073
mp 382 1425 7625
intro 13075
dne 13076
mp 242 1425 13077
mp 380 1425 1425
intro 13079
intro 13080
mp 382 1425 13081
intro 13082
dne 13083
spec 521 1 1425
= 252 1
= 1 7638
subst 13087 376 127 1425 7649
subst 13086 376 244 7650 13088
mp 245 13085 13089
intro 13090
mp 523 1425 13091
intro 13092
gen 13093
mp 379 13084 13094
intro 13095
dne 13096
mp 248 13078 13097
intro 13098
intro 13099
gen 13100
gen 13101
gen 13102
gen 13103
mp 388 13074 13104
intro 13105
= 362 168
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
imp 360 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 372 13116
all 13117
= 7 168
imp 13119 89
all 13120
imp 13121 89
+ 12222 5
= 13123 0
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
ind 372
+ 58 0
= 13135 0
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 293 13140
imp 13141 89
spec 13131 0 1425
mp 293 1425 11425
* 193 0
+ 13145 0
= 13146 0
spec 13137 0 1425
* 6 0
+ 13149 0
= 13150 1
mul0 193
law 13152
add0 13145
law 13154
subst 13151 13145 0 13153 13155
mp 13147 13148 13156
intro 13157
mp 13139 13144 13158
intro 13159
mp 13142 13143 13160
intro 13161
mp 13133 13134 13162
+ 628 5
= 13164 356
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 10518 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
mp 366 1425 1425
intro 13175
intro 13176
mp 368 1425 13177
intro 13178
dne 13179
+ 7687 5
= 13181 618
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 10605 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
= 6 356
imp 13192 89
= 5483 618
imp 13194 89
all 13195
imp 13196 89
+ 628 168
= 13198 356
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13197 13203
imp 13204 89
spec 13189 6 1425
imp 11454 89
= 5488 5
imp 13208 89
all 13209
imp 13210 89
imp 13207 13211
imp 1435 13212
spec 210 6 1425
spec 13213 356 13214
mp 6820 13215 1425
mp 13193 13216 1425
mp 13197 1425 13217
+ 361 6
= 13219 168
spec 13200 1 1425
+ 625 168
= 13222 1
s 362
s 7671
= 13225 193
refl 13224
law 13227
subst 13226 362 17 1425 13228
addS 361 5
law 13230
subst 13223 13224 168 13229 13231
mp 13220 13221 13232
intro 13233
mp 13202 13218 13234
intro 13235
mp 13205 13206 13236
intro 13237
mp 13191 1425 13238
intro 13239
+ 628 0
= 13241 356
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 8425 13246
imp 13247 89
spec 13189 0 1425
spec 293 112 1425
mp 8425 1425 13250
* 356 193
+ 13252 0
= 13253 168
spec 13243 193 1425
+ 8110 0
= 13256 1
+ 361 356
= 7955 1
+ 64 1
+ 64 168
= 13260 13261
= 1 618
= 1 168
refl 6
law 13265
subst 13264 6 356 1425 13266
refl 356
law 13268
subst 13263 356 6 13267 13269
+ 58 6
refl 13271
law 13272
subst 13262 6 356 13270 13273
subst 13259 13219 168 13232 13274
mulS 356 1
law 13276
add0 13252
law 13278
subst 13257 13252 13258 13277 13279
subst 13257 13258 168 13275 13280
mp 13254 13255 13281
intro 13282
mp 13245 13251 13283
intro 13284
mp 13248 13249 13285
intro 13286
mp 13191 1425 13287
intro 13288
mp 13193 13240 13289
intro 13290
dne 13291
mp 13191 1425 13292
intro 13293
gen 13294
mp 365 13180 13295
intro 13296
dne 13297
intro 13298
mp 368 1425 7845
intro 13300
dne 13301
mp 360 13299 13302
mp 13174 1425 13303
intro 13304
gen 13305
mp 371 1425 13306
intro 13307
dne 13308
intro 13309
gen 13310
mp 13118 13163 13311
gen 13312
mp 374 13106 13313
intro 13314
= 8 356
imp 13316 89
all 13317
imp 13318 89
imp 13319 341
imp 302 13320
all 13321
imp 13322 345
imp 13323 89
imp 13324 89
imp 302 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 353 13330
all 13331
imp 1365 341
imp 302 13333
all 13334
imp 13335 200
imp 13336 89
imp 13337 89
imp 302 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
ind 353
= 59 168
imp 13345 89
all 13346
imp 13347 89
imp 1365 13348
imp 302 13349
all 13350
imp 102 89
imp 13351 13352
imp 13353 89
imp 13354 89
imp 293 13355
imp 13356 89
spec 13341 193 1425
= 289 0
imp 13359 89
all 13360
imp 13361 89
spec 181 0 1425
spec 2513 1 2514
spec 2512 0 13364
mp 302 13365 1425
mp 1365 13366 1425
mp 13362 13363 13367
intro 13368
dne 13369
intro 13370
intro 13371
gen 13372
mp 13351 1425 13373
mp 102 13374 7461
intro 13375
mp 13354 13144 13376
intro 13377
mp 13357 13358 13378
intro 13379
mp 13343 13344 13380
= 8 618
imp 13382 89
all 13383
imp 13384 89
imp 13385 341
imp 302 13386
all 13387
imp 692 89
imp 13388 13389
imp 13390 89
imp 13391 89
imp 302 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
* 5 168
= 289 13398
imp 13399 89
all 13400
imp 13401 89
* 17 356
= 59 13403
imp 13404 89
all 13405
imp 13406 89
imp 13319 13407
imp 302 13408
all 13409
= 113 13398
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 13410 13415
imp 13416 89
imp 13417 89
imp 13402 13418
imp 13419 89
spec 13395 12685 1425
= 289 168
imp 13422 89
all 13423
imp 13424 89
spec 308 6 2863
mp 302 13426 1425
spec 293 5 1425
mp 13425 13427 13428
mp 13402 1425 13429
imp 13264 89
= 70 112
imp 13432 89
all 13433
imp 13434 89
= 70 148
imp 13436 89
all 13437
imp 13438 89
imp 13435 13439
spec 322 1 1425
spec 321 5 13441
spec 13440 168 13442
imp 421 473
imp 302 13444
spec 13445 1 1425
mp 302 13446 1425
spec 324 17 10728
spec 209 168 8207
mp 13319 13449 1425
mp 13431 13450 1425
mp 360 13448 13451
mp 337 13447 13452
mp 341 13443 13453
mp 13407 1425 13454
intro 13455
= 64 13398
spec 13405 5 1425
= 5125 13403
subst 2141 1 168 1425 2260
* 1 356
= 361 13461
spec 66 168 1425
spec 13462 5 13463
subst 13459 168 1 13460 13464
mp 13457 13458 13465
intro 13466
mp 13407 1425 13467
intro 13468
mp 13431 13456 13469
intro 13470
dne 13471
intro 13472
intro 13473
gen 13474
mp 13410 1425 13475
= 8 13398
imp 13477 89
all 13478
imp 13479 89
spec 5034 1 5035
spec 2320 12685 13481
mp 121 13482 1425
spec 332 1 1425
spec 331 6 13484
mp 13425 13485 13428
mp 13480 13483 13486
mp 13414 13476 13487
intro 13488
mp 13417 13430 13489
intro 13490
mp 13420 13421 13491
intro 13492
intro 13493
mp 121 1425 1425
intro 13495
intro 13496
mp 346 1425 13497
intro 13498
dne 13499
mp 121 13494 13500
intro 13501
mp 344 1425 1425
intro 13503
intro 13504
mp 346 1425 13505
intro 13506
dne 13507
mp 344 13502 13508
intro 13509
mp 347 1425 1425
intro 13511
intro 13512
mp 349 1425 13513
intro 13514
dne 13515
mp 347 13510 13516
intro 13517
mp 349 1425 6781
intro 13519
dne 13520
mp 302 13518 13521
intro 13522
mp 350 13523 1425
mp 13397 1425 13524
intro 13525
gen 13526
mp 352 1425 13527
intro 13528
dne 13529
intro 13530
gen 13531
mp 13332 13381 13532
gen 13533
mp 355 13315 13534
intro 13535
+ 8903 1
= 13537 69
imp 13538 89
all 13539
imp 13540 89
= 25 8903
imp 13542 89
all 13543
imp 13544 89
= 113 9724
imp 13546 89
all 13547
imp 13548 89
+ 9724 1
= 13550 5
imp 13551 89
all 13552
imp 13553 89
imp 13554 121
imp 13549 13555
spec 2321 8900 2322
spec 13556 59 13557
= 5 8900
spec 8214 8900 8215
= 1 8903
refl 8900
law 13562
subst 13561 8900 5 3471 13563
mp 13559 13560 13564
mp 13545 13558 13565
= 13550 148
imp 13567 89
all 13568
imp 13569 89
imp 302 13570
imp 10540 13571
= 147 2974
imp 13573 89
all 13574
imp 13575 89
imp 108 13576
imp 8417 13577
all 13578
= 1273 112
imp 13580 89
all 13581
imp 13582 89
* 252 17
+ 13584 1
= 13585 148
imp 13586 89
all 13587
imp 13588 89
imp 108 13589
imp 13583 13590
all 13591
all 13592
spec 157 5 1425
spec 13593 5 13594
spec 13579 51 13595
spec 13572 1 13596
mp 6812 13597 6814
mp 302 13598 1425
mp 13541 13566 13599
intro 13600
gen 13601
gen 13602
mp 333 13536 13603
intro 13604
+ 3757 1
= 13606 11455
imp 13607 89
all 13608
imp 13609 89
= 3812 18
imp 13611 89
all 13612
imp 13613 89
imp 13614 2318
all 13615
spec 166 5 1425
spec 13616 1 13617
spec 164 51 13618
= 169 11455
imp 13620 89
all 13621
imp 13622 89
= 13606 168
imp 13624 89
all 13625
imp 13626 89
+ 3762 1
= 13628 356
imp 13629 89
all 13630
imp 13631 89
= 13628 5
imp 13633 89
all 13634
imp 13635 89
imp 1435 13636
imp 13632 13637
+ 3799 1
= 13639 17
imp 13640 89
all 13641
imp 13642 89
= 13639 5
imp 13644 89
all 13645
imp 13646 89
imp 108 13647
imp 13643 13648
all 13649
spec 125 11455 1425
spec 13650 6 13651
spec 13638 11484 13652
= 11455 6
imp 11458 13636
spec 110 11455 1425
spec 13655 6 13656
subst 13264 6 9064 11473 13266
subst 11458 9064 6 13658 11456
mp 13654 13657 13659
mp 13627 13653 13660
= 7 11455
imp 13662 89
all 13663
imp 13664 89
= 722 168
imp 13666 89
all 13667
imp 13668 89
imp 186 1435
imp 13669 13670
spec 4615 193 4616
spec 13671 11484 13672
mp 173 13673 1425
= 193 11484
imp 11483 186
spec 110 193 1425
spec 13676 11484 13677
subst 11487 11484 289 11486 11501
subst 11483 289 11484 13679 11503
mp 13675 13678 13680
mp 13665 13674 13681
mp 13623 13661 13682
mp 13610 13619 13683
intro 13684
gen 13685
gen 13686
mp 326 13605 13687
intro 13688
= 2899 406
imp 13690 89
all 13691
imp 13692 89
* 112 64
= 13694 69
spec 13691 64 1425
* 127 9543
= 13697 1
* 311 5
* 2974 17
= 13700 5125
refl 13699
law 13702
subst 13701 311 17 1425 13703
= 1 13700
spec 3673 5 3680
subst 13705 13699 13694 13706 13703
subst 13698 13699 69 13704 13707
mp 13695 13696 13708
intro 13709
mp 13693 1425 13710
intro 13711
gen 13712
mp 314 1425 13713
intro 13714
dne 13715
intro 13716
gen 13717
gen 13718
gen 13719
mp 323 13689 13720
intro 13721
+ 11020 1
= 13723 69
imp 13724 89
all 13725
imp 13726 89
= 289 11020
imp 13728 89
all 13729
imp 13730 89
= 13723 5
imp 13732 89
all 13733
imp 13734 89
imp 13735 302
imp 13731 13736
spec 2513 11020 2514
spec 13737 59 13738
= 51 11020
= 51 1
imp 13741 302
spec 110 51 1425
spec 13742 11020 13743
= 1 11020
refl 11020
law 13746
subst 13745 11020 51 11035 13747
mp 13740 13744 13748
mp 13731 13739 13749
= 13723 148
imp 13751 89
all 13752
imp 13753 89
imp 302 13754
imp 550 13755
= 8436 2974
imp 13757 89
all 13758
imp 13759 89
imp 108 13760
imp 417 13761
all 13762
spec 8451 5 8452
spec 13763 51 13764
spec 13756 1 13765
mp 298 13766 1425
mp 302 13767 1425
mp 13727 13750 13768
intro 13769
intro 13770
gen 13771
gen 13772
mp 310 13722 13773
intro 13774
imp 97 293
spec 175 0 1425
spec 13776 1 13777
mp 97 13778 2296
gen 13779
mp 294 13775 13780
intro 13781
= 51 225
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 223 13787
imp 13788 89
= 51 244
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 242 13794
imp 13795 89
s 935
+ 13797 1
= 13798 258
imp 13799 89
all 13800
imp 13801 89
+ 263 935
= 51 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13796 13810
imp 236 13811
all 13812
all 13813
imp 13789 89
imp 13814 13815
imp 13816 89
imp 13817 89
imp 13789 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
spec 285 51 1425
s 11020
= 217 13825
imp 13826 89
all 13827
imp 13828 89
* 1 13825
+ 13830 51
= 51 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
* 168 51
s 13839
= 7 13840
imp 13841 89
all 13842
imp 13843 89
* 1 13840
+ 13845 5
= 51 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13844 13851
imp 13852 89
s 9519
+ 13854 1
* 256 51
s 13856
= 13855 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 9519
= 51 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13853 13870
imp 236 13871
all 13872
all 13873
imp 13838 89
imp 13874 13875
imp 13876 89
imp 13877 89
imp 13838 13878
imp 13879 89
spec 13821 51 1425
+ 216 0
= 13882 13825
spec 13827 0 1425
= 13882 1
+ 51 51
= 1 13825
= 13825 1
= 1 13886
= 13886 1
+ 51 0
s 13891
= 13892 193
add0 51
law 13894
refl 13892
law 13896
subst 13893 13891 51 13895 13897
addS 51 0
law 13899
subst 13890 13892 216 13898 13900
refl 13886
law 13902
subst 13889 13886 216 13901 13903
= 13825 193
refl 13825
law 13906
subst 13905 11020 51 11035 13907
subst 13888 216 13886 13904 13908
subst 13887 13825 13886 13909 13907
+ 13886 0
add0 13886
law 13912
= 13882 11489
refl 13882
law 13915
subst 13914 216 13886 13904 13916
subst 13885 13911 13886 13913 13917
subst 13885 13886 13825 13910 13918
mp 13883 13884 13919
intro 13920
mp 13829 1425 13921
* 0 13825
+ 13923 51
= 51 13924
spec 13833 0 1425
= 1 13924
= 13924 1
+ 0 51
spec 3 51 1425
= 13924 11484
= 13923 1
* 0 13886
spec 49 13886 1425
= 13923 48
refl 13923
law 13936
subst 13935 13825 13886 13909 13937
subst 13932 13933 0 13934 13938
refl 13924
law 13940
subst 13931 13923 0 13939 13941
subst 13928 13929 51 13930 13942
subst 13927 13924 51 13943 13941
mp 13925 13926 13944
intro 13945
mp 13835 13922 13946
intro 13947
mp 13838 1425 13948
mp 13874 1425 6876
mp 13838 13950 13948
intro 13951
mp 13877 13949 13952
intro 13953
mp 13880 13881 13954
intro 13955
mp 13823 13824 13956
intro 13957
gen 13958
mp 288 13782 13959
intro 13960
spec 4615 1 4616
spec 10495 5 13962
spec 5772 1 5773
mp 108 13964 1425
mp 187 13965 1425
mp 186 13963 13966
mp 204 13967 1425
mp 6857 6858 13968
intro 13969
dne 13970
intro 13971
intro 13972
gen 13973
gen 13974
mp 215 13961 13975
intro 13976
mp 192 13000 1425
= 619 112
imp 13979 89
all 13980
imp 13981 89
spec 13980 1 1425
+ 618 5
= 13984 1
= 1 133
refl 135
law 13987
subst 13986 135 17 1425 13988
subst 4306 17 135 13989 4314
= 13984 128
+ 51 3758
+ 112 193
+ 127 6
= 1 13994
= 13994 1
+ 127 9064
= 13997 1
+ 51 3811
= 13999 289
spec 9294 1 9295
refl 3790
law 14002
subst 14000 113 3758 14001 14003
+ 127 289
+ 51 128
= 14005 14006
spec 9306 51 9307
spec 14007 1 14008
subst 13998 3790 13992 14004 14009
= 13994 128
refl 13993
law 14012
subst 14011 193 289 11503 14013
subst 13996 3789 13992 14010 14014
subst 13995 13993 13992 14015 14013
+ 3731 1
+ 3787 5
= 14018 1
+ 3787 1
= 14020 14006
spec 10895 112 10896
spec 14021 1 14022
subst 14019 3790 13992 14004 14023
= 13984 13
refl 722
law 14026
subst 14025 356 3731 9898 14027
subst 13985 14017 13992 14024 14028
subst 13985 13992 13993 14016 14029
subst 13991 193 5 12239 14030
subst 13985 135 17 13990 14031
mp 1382 13983 14032
intro 14033
mp 13982 1425 14034
intro 14035
gen 14036
mp 196 13978 14037
intro 14038
dne 14039
mp 1385 1425 14040
intro 14041
= 112 113
subst 14043 0 1 2735 3510
subst 4898 25 5 1425 14044
mp 37 1425 14045
intro 14046
dne 14047
mp 1385 1425 14048
intro 14049
mp 192 14042 14050
intro 14051
dne 14052
mp 1385 1425 14053
intro 14054
gen 14055
mp 107 1425 14056
intro 14057
dne 14058
intro 14059
intro 14060
gen 14061
gen 14062
mp 211 13977 14063
intro 14064
imp 186 89
= 8 168
imp 14067 89
all 14068
imp 14069 89
imp 14066 14070
all 14071
imp 206 14072
all 14073
imp 97 89
imp 14075 1365
all 14076
ind 206
mp 97 1425 2296
intro 14079
dne 14080
intro 14081
gen 14082
mp 14077 14078 14083
= 25 356
imp 14085 89
all 14086
imp 14087 89
spec 175 1 1425
spec 174 17 14089
imp 13389 421
spec 14091 1 1425
= 619 6
imp 14093 89
all 14094
imp 14095 89
imp 692 14096
spec 175 17 1425
spec 14097 1 14098
mp 121 14099 1425
subst 1381 193 5 12239 14100
mp 1385 1425 14101
intro 14102
mp 345 14092 14103
mp 337 14090 14104
subst 13385 193 5 12239 14105
mp 14088 1425 14106
intro 14107
gen 14108
mp 196 13978 14109
intro 14110
dne 14111
mp 14070 1425 14112
intro 14113
spec 97 6 1425
subst 13319 0 1 2735 14115
mp 14070 1425 14116
intro 14117
mp 192 14114 14118
intro 14119
dne 14120
intro 14121
gen 14122
intro 14123
gen 14124
mp 14074 14084 14125
mp 207 14065 14126
intro 14127
= 193 0
imp 14129 89
= 6 193
imp 14131 89
all 14132
imp 14133 89
imp 14130 14134
imp 198 14135
all 14136
= 0 0
imp 14138 89
= 0 193
imp 14140 89
all 14141
imp 14142 89
imp 14139 14143
ind 198
mp 14138 1425 1873
intro 14146
dne 14147
intro 14148
mp 14144 14145 14149
= 193 193
spec 14132 1 1425
refl 193
law 14153
mp 14151 14152 14154
intro 14155
intro 14156
intro 14157
gen 14158
mp 14137 14150 14159
mp 199 14128 14160
intro 14161
mp 186 13963 1425
spec 110 1 1425
spec 109 5 14164
subst 2853 5 1 1425 2861
mp 2141 14165 14166
mp 204 14163 14167
mp 6857 6858 14168
intro 14169
intro 14170
gen 14171
gen 14172
mp 190 14162 14173
intro 14174
nz 1
law 14176
+ 5 193
= 14178 11459
+ 1 6
= 14180 11489
= 6 0
imp 14181 14182
+ 1 168
= 14184 13
= 168 5
imp 14185 14186
all 14187
spec 46 193 1425
spec 14188 0 14189
spec 14183 5 14190
+ 17 6
= 14192 1
= 1 3503
refl 11459
law 14195
subst 14194 11459 5 11463 14196
subst 11439 5 11459 14197 1425
+ 17 9064
= 14199 1
+ 17 289
= 14201 11448
spec 9148 51 9149
spec 14202 1 14203
subst 14200 10354 11436 11446 14204
= 14192 25
refl 14178
law 14207
subst 14206 193 289 11503 14208
subst 14193 10353 11436 14205 14209
subst 14193 11436 7 11478 14210
subst 14193 7 11459 14198 14211
mp 14179 14191 14212
mp 14129 14177 14213
mp 89 1425 14214
intro 14215
gen 14216
mp 179 1425 14217
intro 14218
dne 14219
intro 14220
gen 14221
mp 182 14175 14222
intro 14223
spec 13667 1 1425
+ 356 5
= 14226 193
= 1 135
refl 25
law 14229
subst 14228 25 5 1425 14230
subst 2853 5 25 14231 2861
= 14226 1
+ 51 42
s 25
s 135
= 1 14236
= 14236 1
+ 42 51
+ 5 112
+ 14240 51
= 14241 1
+ 1 3729
spec 10355 17 10357
+ 1 3757
+ 5 3762
= 14246 8
refl 14245
law 14248
subst 14247 3757 3729 3761 14249
+ 14240 1
= 14251 9146
spec 22 17 8849
spec 14252 51 14253
subst 14242 14245 14243 14250 14254
subst 14242 14243 14234 14244 14255
s 42
= 1 14241
+ 42 0
s 14259
+ 14240 0
s 14261
= 14262 193
add0 42
law 14264
refl 14260
law 14266
subst 14263 14259 42 14265 14267
addS 42 0
law 14269
subst 14242 14260 14257 14268 14270
refl 14239
law 14272
subst 14258 14239 14257 14271 14273
= 14236 193
spec 3759 1 3760
refl 14235
law 14277
subst 14275 25 42 14276 14278
subst 14238 14257 14239 14274 14279
subst 14238 14239 14234 14256 14280
subst 14237 14235 14234 14281 14278
+ 3731 5
= 14283 1
+ 51 135
= 14285 289
refl 11448
law 14287
subst 14286 25 42 14276 14288
= 14017 3790
spec 10895 17 10896
spec 14290 1 14291
subst 14284 11448 14234 14289 14292
= 14226 13
refl 169
law 14295
subst 14294 168 3729 3777 14296
subst 14233 11447 14234 14293 14297
subst 14233 14234 14235 14282 14298
subst 14227 25 5 14232 14299
mp 170 14225 14300
intro 14301
mp 13669 1425 14302
intro 14303
gen 14304
mp 107 1425 14305
intro 14306
dne 14307
intro 14308
gen 14309
gen 14310
mp 176 14224 14311
intro 14312
spec 130 1 1425
+ 113 5
= 14315 18
= 3812 113
= 3811 112
imp 14317 14318
= 6328 8
= 6327 5
imp 14320 14321
all 14322
spec 40 113 1425
spec 14323 17 14324
spec 14319 5 14325
+ 3811 17
= 14327 1
+ 1 14240
+ 133 5
= 1 14330
= 14330 1
+ 3724 5
= 14333 1
+ 5 3758
spec 32 112 9164
+ 17 3811
= 14337 25
refl 9146
law 14339
subst 14338 113 3758 14001 14340
+ 3724 1
+ 17 128
= 14342 14343
spec 8806 112 8807
spec 14344 1 14345
subst 14334 9146 14335 14341 14346
subst 14334 14335 14329 14336 14347
= 14330 13
spec 9294 5 9295
refl 159
law 14351
subst 14349 135 14240 14350 14352
subst 14332 14251 14329 14348 14353
subst 14331 159 14329 14354 14352
+ 3758 5
+ 5 127
+ 14357 17
= 14358 1
+ 1 135
+ 5 133
= 14361 8
refl 14360
law 14363
subst 14362 135 14240 14350 14364
+ 14357 1
= 14366 3793
spec 22 112 8849
spec 14367 5 14368
subst 14359 14360 14329 14365 14369
= 14327 42
refl 14315
law 14372
subst 14371 113 3758 14001 14373
subst 14328 14356 14329 14370 14374
subst 14328 14329 159 14355 14375
subst 14328 159 18 1425 14376
mp 14316 14326 14377
mp 114 14314 14378
intro 14379
mp 132 1425 14380
intro 14381
gen 14382
mp 162 1425 14383
intro 14384
dne 14385
intro 14386
gen 14387
gen 14388
gen 14389
mp 167 14313 14390
intro 14391
+ 1156 1
= 14393 146
imp 14394 89
all 14395
imp 14396 89
+ 3575 1
= 14398 1156
imp 14399 89
all 14400
imp 14401 89
+ 9519 2899
+ 1156 14403
= 14404 146
spec 14400 14403 1425
+ 5294 64
+ 3575 14407
= 14408 1076
= 1 8693
refl 532
law 14411
subst 14410 532 127 1425 14412
subst 7640 127 532 14413 7642
* 8693 5
+ 5294 14415
+ 3575 14416
* 8693 1
= 14417 14418
= 1 3811
refl 113
law 14421
subst 14420 113 17 1425 14422
subst 4306 17 113 14423 4314
= 14417 1
+ 9519 854
+ 2839 14426
+ 64 14427
* 532 113
* 8693 3811
= 1 14430
= 14430 1
+ 5 252
* 14433 3758
+ 17 569
* 14435 14357
= 14436 1
+ 64 9519
+ 2839 854
+ 14438 14439
+ 9543 5294
+ 971 5202
+ 14441 14442
= 14443 1
+ 9519 14439
+ 64 14445
+ 5294 14442
+ 9543 14447
= 14448 9561
+ 5294 8776
+ 971 10880
= 14450 14451
spec 11910 2839 11911
spec 14452 854 14453
refl 14446
law 14455
subst 14449 14445 14427 14454 14456
+ 14441 1
+ 9543 10880
= 14458 14459
spec 9671 9519 9672
spec 14460 14439 14461
subst 14444 14446 14428 14457 14462
* 5 3758
* 252 3758
+ 14464 14465
* 17 14357
* 569 14357
+ 14467 14468
= 14469 1
+ 14438 14465
+ 14441 14468
= 14472 14458
= 14468 1
+ 2904 1156
+ 9371 3575
= 14476 1
+ 2839 1156
+ 971 3575
= 14479 8776
spec 9378 112 9379
refl 14478
law 14482
subst 14480 1156 854 14481 14483
+ 1 3575
= 14476 14485
refl 14475
law 14487
subst 14486 2904 2839 9380 14488
subst 14477 14478 14439 14484 14489
* 569 8
+ 9371 9377
= 14491 14492
* 576 8
* 576 5
+ 14495 12054
= 14494 14496
all 14497
spec 74 252 1425
spec 14498 1 14499
spec 14493 112 14500
subst 14474 14475 14439 14490 14501
refl 14471
law 14503
subst 14473 14465 14439 14502 14504
+ 1 14468
= 14469 14506
= 14467 1
+ 59 9519
+ 69 5294
= 14510 11747
refl 14509
law 14512
subst 14511 59 64 10940 14513
spec 8917 1 8918
spec 72 112 14515
subst 14508 14509 14438 14514 14516
refl 14466
law 14518
subst 14507 14464 14438 14517 14519
subst 14470 14471 14440 14505 14520
* 14435 1
+ 70 9377
= 14522 14523
* 135 1
+ 311 59
= 14525 14526
all 14527
spec 80 5 1425
spec 14528 252 14529
spec 14524 3758 14530
subst 14437 14466 14440 14521 14531
subst 14437 14440 14428 14463 14532
* 14433 113
* 14435 3811
= 14535 14522
refl 14534
law 14537
subst 14536 113 3758 14001 14538
* 1 3811
= 14430 14540
spec 9009 5 9010
refl 14429
law 14543
subst 14541 532 14433 14542 14544
subst 14432 14534 14434 14539 14545
subst 14432 14434 14428 14533 14546
subst 14431 14429 14428 14547 14544
+ 2839 9519
+ 64 14549
+ 854 14550
+ 971 5294
+ 9543 14552
+ 5202 14553
= 14554 1
+ 854 14549
+ 64 14556
+ 5202 14552
+ 9543 14558
= 14559 9561
= 14558 1
+ 854 9519
+ 2839 14562
+ 5202 5294
+ 971 14564
= 14565 8776
+ 5202 1
+ 1 5202
= 14567 14568
spec 15 854 1425
spec 14569 9519 14570
refl 14563
law 14572
subst 14566 14562 14426 14571 14573
+ 5202 8776
+ 971 14567
= 14575 14576
+ 5229 8
+ 5229 1
+ 5 14579
= 14578 14580
all 14581
spec 34 854 1425
spec 14582 2839 14583
spec 14577 9519 14584
subst 14561 14563 14427 14574 14585
refl 14557
law 14587
subst 14560 14556 14427 14586 14588
+ 5202 9561
+ 9543 14567
= 14590 14591
spec 14582 64 14583
spec 14592 14549 14593
subst 14555 14557 14428 14589 14594
* 532 1
+ 9519 14596
+ 854 14597
+ 5202 14416
= 14599 14567
= 14416 1
+ 64 2839
+ 9519 14602
+ 9543 971
+ 5294 14604
= 14605 1
+ 9519 2839
+ 64 14607
+ 5294 971
+ 9543 14609
= 14610 9561
spec 11748 2839 11749
refl 14608
law 14613
subst 14611 14607 14549 14612 14614
+ 5294 9561
= 14616 14459
spec 11910 64 11911
spec 14617 2839 14618
subst 14606 14608 14550 14615 14619
= 14416 10880
= 14415 1
* 14433 1
* 14435 5
= 14624 1
+ 59 2904
+ 69 9371
= 14627 1
+ 64 2904
+ 9543 9371
= 14630 9561
refl 14629
law 14632
subst 14631 2904 2839 9380 14633
= 14627 9384
refl 14626
law 14636
subst 14635 59 64 10940 14637
subst 14628 14629 14602 14634 14638
spec 14524 1 14530
subst 14625 14626 14602 14639 14640
= 14415 64
refl 14596
law 14643
subst 14642 532 14433 14542 14644
subst 14622 14623 14602 14641 14645
refl 14597
law 14647
subst 14621 14596 14602 14646 14648
subst 14601 14603 14550 14620 14649
refl 14598
law 14651
subst 14600 14597 14550 14650 14652
+ 1 14416
= 14417 14654
+ 1156 14597
refl 14656
law 14657
subst 14655 1156 854 14481 14658
subst 14425 14598 14551 14653 14659
subst 14425 14551 14428 14595 14660
subst 14425 14428 14429 14548 14661
subst 14419 113 17 14424 14662
subst 14409 532 127 14414 14663
mp 14405 14406 14664
intro 14665
mp 14402 1425 14666
intro 14667
gen 14668
mp 116 1425 14669
intro 14670
dne 14671
mp 14397 1425 14672
intro 14673
gen 14674
mp 131 1425 14675
intro 14676
dne 14677
intro 14678
intro 14679
gen 14680
gen 14681
gen 14682
gen 14683
mp 158 14392 14684
intro 14685
+ 3721 1
= 14687 133
imp 14688 89
all 14689
imp 14690 89
+ 1159 1
= 14692 3721
imp 14693 89
all 14694
imp 14695 89
+ 3721 8
= 14697 133
spec 14694 8 1425
+ 1159 18
= 14700 3758
+ 8693 1
= 14700 14702
= 14700 1
+ 5 3784
+ 1 14705
+ 532 113
+ 8693 3811
= 1 14708
= 14708 1
+ 14433 3758
+ 14435 14357
= 14712 1
+ 1 3784
+ 5 14714
spec 32 3784 9164
+ 252 3758
+ 5 14717
+ 569 14357
+ 17 14719
= 14720 25
= 14719 1
+ 1 3721
+ 5 1159
= 14724 8
spec 9009 112 9010
refl 14723
law 14727
subst 14725 3721 3784 14726 14728
+ 576 8
+ 5 1578
= 14730 14731
all 14732
spec 34 252 1425
spec 14733 1 14734
spec 3749 112 14735
subst 14722 14723 14714 14729 14736
refl 14718
law 14738
subst 14721 14717 14714 14737 14739
+ 14435 1
+ 17 1473
= 14741 14742
spec 8806 252 8807
spec 14743 3758 14744
subst 14713 14718 14715 14740 14745
subst 14713 14715 14706 14716 14746
+ 14433 113
+ 14435 3811
= 14749 14741
refl 14748
law 14751
subst 14750 113 3758 14001 14752
+ 1 3811
= 14708 14754
refl 14707
law 14756
subst 14755 532 14433 14542 14757
subst 14710 14748 14711 14753 14758
subst 14710 14711 14706 14747 14759
subst 14709 14707 14706 14760 14757
+ 3784 13
+ 127 569
+ 14763 8858
= 14764 1
+ 1 14433
+ 112 14766
+ 5 14435
+ 127 14768
= 14769 1
+ 112 14433
+ 1 14771
+ 127 14435
+ 5 14773
= 14774 8
+ 127 25
= 14776 14343
spec 9306 5 9307
spec 14777 252 14778
refl 14772
law 14780
subst 14775 14771 14705 14779 14781
spec 3794 14433 9314
subst 14770 14772 14706 14782 14783
+ 252 13
+ 112 14785
+ 569 8858
+ 127 14787
= 14788 128
= 14787 1
+ 1 532
+ 5 8693
= 14792 8
refl 14791
law 14794
subst 14793 532 14433 14542 14795
spec 3749 5 14735
subst 14790 14791 14766 14796 14797
refl 14786
law 14799
subst 14789 14785 14766 14798 14800
+ 14763 1
+ 127 1473
= 14802 14803
+ 532 1
= 14805 9303
all 14806
spec 23 112 1425
spec 14807 252 14808
spec 14804 13 14809
subst 14765 14786 14767 14801 14810
subst 14765 14767 14706 14784 14811
+ 3784 8
+ 14763 18
= 14814 14802
refl 14813
law 14816
subst 14815 8 13 9106 14817
+ 1 18
= 14700 14819
refl 14697
law 14821
subst 14820 3721 3784 14726 14822
subst 14704 14813 14762 14818 14823
subst 14704 14762 14706 14812 14824
subst 14704 14706 14707 14761 14825
subst 14703 113 17 14424 14826
subst 14701 532 127 14414 14827
mp 14698 14699 14828
intro 14829
mp 14696 1425 14830
intro 14831
gen 14832
mp 116 1425 14833
intro 14834
dne 14835
mp 14691 1425 14836
intro 14837
gen 14838
mp 131 1425 14839
intro 14840
dne 14841
intro 14842
intro 14843
gen 14844
gen 14845
gen 14846
gen 14847
mp 145 14686 14848
intro 14849
= 3792 17
spec 13581 8 1425
+ 252 18
= 14853 1
= 14853 13
= 1 6327
subst 14856 3811 112 1425 6453
refl 112
law 14858
subst 10683 112 3811 14857 14859
+ 1 14357
+ 6327 5
= 1 14862
= 14862 1
+ 6617 5
= 14865 1
+ 5 7673
spec 32 127 9164
+ 17 532
= 14869 25
spec 3738 1 3739
refl 3793
law 14872
subst 14870 128 7673 14871 14873
+ 6617 1
+ 17 1273
= 14875 14876
spec 8806 127 8807
spec 14877 1 14878
subst 14866 3793 14867 14874 14879
subst 14866 14867 14861 14868 14880
= 14862 13
spec 3738 5 3739
refl 3812
law 14884
subst 14882 3811 14357 14883 14885
subst 14864 14366 14861 14881 14886
subst 14863 3812 14861 14887 14885
+ 127 13
+ 252 8858
= 14890 1
+ 5 6327
= 14892 8
refl 14754
law 14894
subst 14893 3811 14357 14883 14895
spec 3750 1 3751
spec 9305 5 14897
subst 14891 14754 14861 14896 14898
= 14853 1273
refl 3792
law 14901
subst 14900 8 13 9106 14902
subst 14854 14889 14861 14899 14903
subst 14854 14861 3812 14888 14904
subst 14855 3811 112 14860 14905
subst 14854 113 17 14424 14906
mp 14851 14852 14907
intro 14908
mp 13583 1425 14909
intro 14910
gen 14911
mp 116 1425 14912
intro 14913
dne 14914
mp 2318 1425 14915
intro 14916
gen 14917
mp 116 1425 14918
intro 14919
dne 14920
intro 14921
intro 14922
gen 14923
gen 14924
gen 14925
mp 126 14850 14926
intro 14927
= 11459 1
spec 106 0 1425
= 3503 1
subst 14931 5 1 1425 11463
mp 14929 14930 14932
intro 14933
intro 14934
gen 14935
gen 14936
mp 111 14928 14937
intro 14938
= 11484 193
spec 100 51 1425
= 1 6
subst 14942 193 289 11503 14154
subst 11488 289 193 14943 11486
mp 14940 14941 14944
intro 14945
gen 14946
mp 103 14939 14947
intro 14948
spec 95 1 1425
spec 3 1 1425
mp 3 14950 14951
intro 14952
gen 14953
mp 98 14949 14954
intro 14955
= 11489 1
spec 90 0 1425
mp 14957 14958 11493
intro 14959
gen 14960
mp 93 14956 14961
intro 14962
* 69 193
* 5 193
* 17 14965
= 14964 14966
imp 84 14967
all 14968
* 59 0
* 1 0
* 5 14971
= 14970 14972
ind 84
* 69 0
= 14975 1
* 5 0
= 5060 70
= 1 14977
mul0 1
law 14980
refl 14971
law 14982
subst 14979 14971 0 14981 14983
refl 14977
law 14985
subst 14978 0 14971 14984 14986
= 1 5060
mul0 5
law 14989
subst 14988 14977 0 14990 14986
subst 1864 14977 14972 14987 14991
mul0 59
law 14993
subst 14976 0 14972 14992 14994
mp 14973 14974 14995
* 406 6
= 14997 1
+ 82 69
* 406 5
+ 15000 406
= 15001 1
+ 83 69
+ 12161 406
= 15004 1
+ 59 5
* 17 15006
+ 69 17
* 112 15008
= 15009 311
* 17 6
= 1 15011
mulS 5 1
law 15013
refl 14965
law 15015
subst 15012 14965 15006 15014 15016
refl 15007
law 15018
subst 15010 15006 14965 15017 15019
= 1 15009
+ 69 1
* 112 15022
+ 12161 311
= 15023 15024
spec 9737 59 9738
spec 15025 5 15026
subst 15021 15007 15003 15027 15019
subst 15005 15007 14966 15020 15028
= 15001 11245
refl 14999
law 15031
subst 15030 82 83 1425 15032
subst 15002 15003 14966 15029 15033
mulS 69 1
law 15035
subst 14998 14999 14966 15034 15036
intro 15037
gen 15038
mp 14969 14996 15039
gen 15040
gen 15041
mp 87 14963 15042
intro 15043
+ 112 17
* 15045 5
= 15046 1
* 1 18
* 5 15045
= 15049 1
+ 5125 64
+ 9519 9543
= 15052 1
+ 70 64
+ 148 9543
= 15055 5005
spec 66 1 1425
spec 65 5 15057
refl 15054
law 15059
subst 15056 64 59 15058 15060
+ 1 9543
= 15052 15062
spec 65 17 15057
refl 15051
law 15065
subst 15063 5125 70 15064 15066
subst 15053 15054 77 15061 15067
* 5 113
+ 9519 59
= 15069 15070
spec 73 17 8953
spec 15071 5 15072
subst 15050 15051 77 15068 15073
* 15045 1
* 1 15045
= 15075 15076
spec 66 18 1425
spec 15077 1 15078
subst 15047 15048 77 15074 15079
gen 15080
gen 15081
gen 15082
mp 81 15044 15083
intro 15084
* 17 14178
* 17 193
+ 69 15087
= 15086 15088
imp 72 15089
all 15090
* 5 11489
+ 59 14977
= 15092 15093
ind 72
* 17 11459
= 15096 1
= 69 1
+ 59 0
+ 69 0
= 15100 15022
refl 15099
law 15102
subst 15101 0 14977 14991 15103
= 1 15100
add0 59
law 15106
subst 15105 15099 59 15107 15103
subst 15098 15099 15093 15104 15108
= 15096 70
refl 15092
law 15111
subst 15110 11489 1 11493 15112
subst 15097 59 15093 15109 15113
mp 15094 15095 15114
* 112 14192
= 15116 1
* 17 9
s 18
* 112 15119
= 15120 1
+ 68 17
* 112 18
+ 15123 112
= 15124 1
+ 71 17
+ 406 148
+ 15127 112
= 15128 1
+ 70 17
+ 69 15130
+ 148 112
+ 406 15132
+ 406 1
= 15133 15134
* 112 6
= 1 15136
mulS 17 1
law 15138
refl 15087
law 15140
subst 15137 15087 15130 15139 15141
refl 15131
law 15143
subst 15135 15130 15087 15142 15144
+ 15127 1
+ 406 5005
= 15146 15147
+ 3392 5
+ 15149 1
+ 3392 8
= 15150 15151
all 15152
spec 23 69 1425
spec 15153 70 15154
spec 15148 17 15155
subst 15129 15131 15088 15145 15156
= 15124 3758
refl 15122
law 15159
subst 15158 68 71 1425 15160
subst 15125 15126 15088 15157 15161
mulS 17 8
law 15163
subst 15121 15122 15088 15162 15164
= 15116 311
addS 5 1
law 15167
refl 15086
law 15169
subst 15166 14178 9 15168 15170
subst 15117 15118 15088 15165 15171
intro 15172
gen 15173
mp 15091 15115 15174
gen 15175
gen 15176
mp 75 15085 15177
intro 15178
= 14965 13021
imp 65 15180
all 15181
= 14971 48
ind 65
= 14977 1
* 0 5
= 1 15186
spec 49 1 1425
refl 48
law 15189
subst 15187 48 0 15188 15190
subst 15185 0 48 15191 14981
mp 15183 15184 15192
= 15011 1
= 15008 1
+ 64 5
* 6 17
= 1 15197
spec 62 1 1425
spec 61 5 15199
refl 13021
law 15201
subst 15198 13021 15196 15200 15202
= 15008 42
refl 15006
law 15205
subst 15204 59 64 1425 15206
subst 15195 15196 13021 15203 15207
subst 15194 15006 13021 15208 15014
intro 15209
gen 15210
mp 15182 15193 15211
gen 15212
mp 67 15179 15213
intro 15214
* 6 193
+ 14965 193
= 15216 15217
imp 61 15218
all 15219
+ 14971 0
= 13145 15221
ind 61
= 13149 1
+ 14977 0
= 1 15225
add0 14971
law 15227
refl 15221
law 15229
subst 15226 15221 14971 15228 15230
subst 1864 14971 15221 15231 14984
subst 15224 0 15221 15232 13153
mp 15222 15223 15233
* 168 6
= 15235 1
+ 11712 168
= 15237 1
+ 60 6
+ 69 5
+ 15240 168
= 15241 1
+ 60 5
s 15243
+ 15240 17
s 15245
= 15246 1
+ 15006 1
s 15248
+ 15008 5
s 15250
= 15251 1
+ 15006 193
+ 15008 6
= 15254 14180
refl 15253
law 15256
subst 15255 15006 14965 15017 15257
= 1 15254
addS 15006 1
law 15260
subst 15259 15253 15249 15261 15257
subst 15252 15253 15217 15258 15262
= 15246 193
+ 15240 1
+ 15022 5
= 15265 15266
+ 502 1
+ 15134 5
= 15268 15269
all 15270
spec 29 59 1425
spec 15271 1 15272
spec 15267 5 15273
refl 15244
law 15275
subst 15264 15243 15248 15274 15276
subst 15247 15249 15217 15263 15277
addS 60 5
law 15279
subst 15242 15244 15217 15278 15280
= 15237 14184
subst 15282 58 60 1425 13273
subst 15238 15239 15217 15281 15283
mulS 6 1
law 15285
subst 15236 13271 15217 15284 15286
intro 15287
gen 15288
mp 15220 15234 15289
gen 15290
mp 63 15215 15291
intro 15292
* 51 193
= 15294 193
imp 56 15295
all 15296
* 51 0
= 15298 0
ind 56
mul0 51
law 15301
mp 15299 15300 15302
* 51 6
= 15304 1
+ 55 51
+ 218 51
= 15307 1
+ 55 0
s 15309
+ 218 0
s 15311
= 15312 1
s 55
= 219 193
refl 15314
law 15316
subst 15315 55 1 1425 15317
= 15312 193
add0 55
law 15320
refl 15310
law 15322
subst 15319 15309 55 15321 15323
subst 15313 15314 193 15318 15324
addS 55 0
law 15326
subst 15308 15310 193 15325 15327
mulS 51 1
law 15329
subst 15305 15306 193 15328 15330
intro 15331
gen 15332
mp 15297 15303 15333
mp 57 15293 15334
intro 15335
= 8900 1
+ 14971 1
+ 14977 5
= 15339 1
= 15339 13
refl 15338
law 15342
subst 15341 14971 0 14981 15343
subst 15340 2 1 14951 15344
mulS 1 0
law 15346
subst 15337 15338 1 15345 15347
gen 15348
mp 54 15336 15349
intro 15350
* 0 193
= 15352 0
imp 49 15353
all 15354
* 0 0
= 15356 0
ind 49
mul0 0
law 15359
mp 15357 15358 15360
* 0 6
= 15362 1
+ 48 0
+ 15186 0
= 15365 1
add0 48
law 15367
subst 15366 48 0 1425 15368
mulS 0 1
law 15370
subst 15363 15364 0 15369 15371
intro 15372
gen 15373
mp 15355 15361 15374
mp 50 15351 15375
intro 15376
= 113 25
imp 15378 4302
= 128 8
= 127 5
imp 15380 15381
all 15382
spec 40 17 1425
spec 15383 5 15384
spec 15379 1 15385
= 135 1
= 14240 1
spec 14 5 11485
subst 15388 13 8 15389 1425
subst 15387 42 8 15390 14276
mp 36 15386 15391
intro 15392
gen 15393
gen 15394
gen 15395
mp 47 15377 15396
intro 15397
+ 17 193
= 15399 14178
imp 15400 37
imp 38 15401
all 15402
= 11459 11489
imp 15404 104
ind 38
subst 14931 11489 1 11493 1425
subst 4117 11459 1 15407 14197
intro 15408
mp 15405 15406 15409
= 14235 9
inj 25 8
law 15412
+ 112 6
= 15414 1
subst 15415 14178 9 15168 1425
= 1 15414
addS 17 1
law 15418
refl 15399
law 15420
subst 15417 15399 14235 15419 15421
subst 14238 15399 9 15416 15422
mp 15411 15413 15423
mp 36 1425 15424
intro 15425
intro 15426
gen 15427
mp 15403 15410 15428
gen 15429
gen 15430
mp 41 15398 15431
intro 15432
+ 112 18
= 15434 1
+ 15045 5
= 15436 1
+ 8858 1
+ 17 112
+ 15439 1
= 15440 9588
spec 8806 17 8807
spec 15441 1 15442
= 15436 13
spec 3759 5 3760
refl 19
law 15446
subst 15444 18 8858 15445 15447
subst 15437 15438 31 15443 15448
= 1 15436
+ 15045 1
= 15451 9587
spec 3814 5 3815
spec 15452 1 15453
subst 15450 19 20 15454 15447
subst 15435 19 31 15449 15455
gen 15456
gen 15457
gen 15458
mp 35 15433 15459
intro 15460
+ 17 13
+ 135 17
= 1 15463
spec 3814 1 3815
spec 8805 5 15465
refl 26
law 15467
subst 15464 26 15462 15466 15468
= 15434 113
refl 20
law 15471
subst 15470 8 13 9106 15472
subst 15435 15462 26 15469 15473
subst 15437 20 26 15474 15454
gen 15475
gen 15476
gen 15477
mp 30 15461 15478
intro 15479
+ 18 193
+ 17 14178
= 15481 15482
imp 21 15483
all 15484
+ 8 0
+ 5 11489
= 15486 15487
ind 21
+ 18 0
= 15490 1
= 18 25
= 1 11459
refl 11489
law 15494
subst 15493 11489 1 11493 15495
refl 8
law 15497
subst 15492 1 11489 15496 15498
add0 8
law 15500
subst 15491 8 15487 15499 15501
mp 15488 15489 15502
+ 15045 6
= 15504 1
s 19
s 15436
= 15507 1
s 20
s 15434
= 15510 1
+ 17 9
+ 112 15119
= 15513 113
= 1 14192
subst 15515 14178 9 15168 14208
refl 15512
law 15517
subst 15514 9 14178 15516 15518
= 1 15513
addS 17 8
law 15521
subst 15520 15512 15509 15522 15518
subst 15511 15512 15482 15519 15523
= 15507 193
refl 15506
law 15526
subst 15525 19 20 1425 15527
subst 15508 15509 15482 15524 15528
addS 18 1
law 15530
subst 15505 15506 15482 15529 15531
intro 15532
gen 15533
mp 15485 15503 15534
gen 15535
gen 15536
mp 24 15480 15537
intro 15538
= 14178 11431
imp 14 15540
all 15541
= 11489 2
ind 14
+ 0 5
= 1 15545
refl 2
law 15547
subst 15546 2 1 14951 15548
subst 14929 1 2 15549 11493
mp 15543 15544 15550
= 15119 1
s 13
= 1 11434
spec 11 1 1425
spec 10 5 15555
subst 15554 11431 15553 15556 11505
= 15119 193
refl 9
law 15559
subst 15558 8 13 1425 15560
subst 15552 15553 11431 15557 15561
subst 14193 9 11431 15562 15168
intro 15563
gen 15564
mp 15542 15551 15565
gen 15566
mp 16 15539 15567
intro 15568
+ 6 193
s 14178
= 15570 15571
imp 10 15572
all 15573
+ 193 0
= 15575 11490
ind 10
+ 6 0
= 15578 1
subst 14131 1 11489 15496 14154
add0 193
law 15581
subst 15579 193 11490 15580 15582
mp 15576 15577 15583
+ 168 6
= 15585 1
s 7
s 11437
= 15588 1
s 9
s 15119
= 15591 193
refl 15590
law 15593
subst 15592 9 14178 15516 15594
= 15588 193
refl 15587
law 15597
subst 15596 7 9 1425 15598
subst 15589 15590 15571 15595 15599
addS 6 1
law 15601
subst 15586 15587 15571 15600 15602
intro 15603
gen 15604
mp 15574 15584 15605
gen 15606
mp 12 15569 15607
intro 15608
+ 0 193
= 15610 193
imp 3 15611
all 15612
+ 0 0
= 15614 0
ind 3
add0 0
law 15617
mp 15615 15616 15618
+ 0 6
= 15620 1
s 2
s 15545
= 15623 193
refl 15622
law 15625
subst 15624 2 1 1425 15626
addS 0 1
law 15628
subst 15621 15622 193 15627 15629
intro 15630
gen 15631
mp 15613 15619 15632
mp 4 15609 15633"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))) :=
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
