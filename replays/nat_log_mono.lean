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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n4
= 11 12
imp 13 7
all 14
imp 15 7
v n2
+ 17 3
v n1
= 18 19
imp 20 7
all 21
imp 22 7
v n6
+ 24 3
= 25 1
imp 26 7
all 27
imp 28 7
= 19 0
imp 29 30
= 5 0
imp 32 30
= 4 24
imp 34 7
all 35
imp 36 7
+ 1 3
= 38 12
imp 39 7
all 40
imp 41 7
* 1 19
s 43
= 4 44
imp 45 7
all 46
imp 47 7
* 3 44
+ 49 1
= 17 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 48 55
imp 56 7
s 17
+ 58 3
v n7
= 59 60
imp 61 7
all 62
imp 63 7
s 19
+ 65 3
* 58 5
s 67
= 66 68
imp 69 7
all 70
imp 71 7
* 3 68
+ 73 19
= 12 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
v n11
* 19 82
s 83
+ 84 3
s 58
* 86 5
s 87
= 85 88
imp 89 7
all 90
imp 91 7
* 3 88
+ 93 83
= 12 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 92 99
imp 100 7
imp 81 101
imp 64 102
all 103
all 104
s 5
+ 106 3
v n5
s 108
* 109 19
s 110
= 107 111
imp 112 7
all 113
imp 114 7
* 3 111
+ 116 5
= 17 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 124 7
imp 105 125
imp 126 7
imp 127 7
imp 57 128
imp 129 7
imp 130 7
all 131
imp 132 7
imp 133 7
all 134
imp 135 7
+ 19 3
= 137 108
imp 138 7
all 139
imp 140 7
+ 109 3
* 19 60
= 142 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 141 148
imp 149 7
imp 150 7
imp 136 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 42 156
imp 37 157
imp 158 7
imp 33 159
imp 160 7
imp 161 7
imp 31 162
imp 163 7
+ 108 3
= 165 1
imp 166 7
all 167
imp 168 7
= 3 0
imp 169 170
= 17 0
imp 172 170
= 4 108
imp 174 7
all 175
imp 176 7
= 38 5
imp 178 7
all 179
imp 180 7
= 59 24
imp 182 7
all 183
imp 184 7
v n10
* 19 186
s 187
+ 188 3
= 189 88
imp 190 7
all 191
imp 192 7
+ 93 187
= 12 194
imp 195 7
all 196
imp 197 7
imp 198 7
imp 193 199
imp 200 7
imp 81 201
imp 185 202
all 203
all 204
s 12
* 206 19
s 207
= 107 208
imp 209 7
all 210
imp 211 7
* 3 208
+ 213 5
= 17 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 212 219
imp 220 7
imp 221 7
imp 205 222
imp 223 7
imp 224 7
imp 57 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
= 137 12
imp 234 7
all 235
imp 236 7
+ 206 3
* 19 24
= 238 239
imp 240 7
all 241
imp 242 7
imp 243 7
imp 237 244
imp 245 7
imp 246 7
imp 233 247
imp 248 7
imp 249 7
all 250
imp 251 7
imp 181 252
imp 177 253
imp 254 7
imp 173 255
imp 256 7
imp 257 7
imp 171 258
imp 259 7
imp 260 23
imp 164 261
all 262
all 263
imp 23 264
imp 16 265
imp 10 266
all 267
all 268
all 269
all 270"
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
imp 530 1363
imp 1606 89
imp 1607 89
imp 232 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 797 108
imp 1616 1617
all 1618
all 1619
all 1620
imp 108 1621
all 1622
all 1623
imp 1394 562
imp 956 1625
imp 1578 1626
imp 945 1627
imp 1500 1628
all 1629
all 1630
all 1631
all 1632
all 1633
imp 1306 191
all 1635
imp 473 191
imp 391 1637
all 1638
all 1639
all 1640
all 1628
all 1642
all 1643
all 1644
all 1645
imp 296 191
imp 297 191
= 304 355
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1306 1653
imp 1654 89
imp 1655 89
imp 831 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1302 1661
imp 303 1662
imp 1663 89
imp 1648 1664
imp 1665 89
imp 1666 89
imp 1647 1667
imp 1668 89
imp 1669 191
all 1670
all 1671
= 128 252
imp 1673 89
all 1674
imp 1675 89
imp 1505 393
imp 510 1525
all 1678
all 1679
imp 1680 547
imp 1681 89
imp 1682 89
imp 232 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 563 691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 562 1696
imp 1697 89
imp 1698 89
imp 1691 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 499 1704
imp 1500 1705
imp 1706 89
imp 506 1707
imp 1708 89
imp 1709 89
imp 1677 1710
imp 1711 89
imp 503 191
imp 505 191
imp 1394 571
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 499 1719
imp 495 1720
imp 1721 89
imp 1714 1722
imp 1723 89
imp 1724 89
imp 1713 1725
imp 1726 89
imp 1727 108
imp 1712 1728
imp 1676 1729
imp 495 1730
all 1731
all 1732
all 1733
all 1734
all 1735
imp 1507 393
imp 1691 1565
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 945 1742
imp 1500 1743
imp 1744 89
imp 1737 1745
imp 1746 89
imp 1747 89
imp 1677 1748
imp 1749 89
imp 1505 191
imp 399 1525
all 1752
all 1753
imp 1754 436
imp 1755 89
imp 1756 89
imp 232 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1699
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 499 1770
imp 1500 1771
imp 1772 89
imp 1714 1773
imp 1774 89
imp 1775 89
imp 1751 1776
imp 1777 89
imp 1778 108
imp 1750 1779
imp 132 1780
all 1781
all 1782
all 1783
all 1784
all 1785
+ 395 1
= 1787 51
imp 1788 89
all 1789
imp 1790 89
imp 1791 191
= 127 0
imp 1793 191
= 217 395
imp 1795 89
all 1796
imp 1797 89
v n11
* 5 1799
s 1800
+ 1801 1
= 1802 258
imp 1803 89
all 1804
imp 1805 89
+ 263 1800
= 127 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 251 1814
imp 399 1815
all 1816
all 1817
imp 1818 436
imp 1819 89
imp 1820 89
imp 232 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 8 395
imp 1830 89
all 1831
imp 1832 89
+ 748 1
= 1834 310
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1829 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1487 1847
imp 1798 1848
imp 1849 89
imp 1794 1850
imp 1851 89
imp 1852 89
imp 1792 1853
imp 1854 89
imp 1855 89
all 1856
+ 309 1
= 1858 51
imp 1859 89
all 1860
imp 1861 89
imp 1862 191
= 217 309
imp 1864 89
all 1865
imp 1866 89
v n12
* 5 1868
s 1869
+ 1870 1
= 1871 258
imp 1872 89
all 1873
imp 1874 89
+ 263 1869
= 127 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1875 1881
imp 1882 89
imp 251 1883
imp 399 1884
all 1885
all 1886
imp 1887 436
imp 1888 89
imp 1889 89
imp 232 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
= 330 401
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 451 1903
imp 1904 89
imp 1905 89
imp 1898 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 387 1911
imp 1867 1912
imp 1913 89
imp 394 1914
imp 1915 89
imp 1916 89
imp 1863 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
hyp
spec 1336 127 1923
spec 1922 112 1924
= 128 17
imp 1926 89
all 1927
imp 1928 89
imp 108 1117
imp 1929 1930
= 1501 17
imp 1932 89
all 1933
imp 1934 89
= 1501 5
imp 1936 89
all 1937
imp 1938 89
imp 108 1939
imp 1935 1940
all 1941
spec 125 17 1923
spec 1942 1 1943
spec 1931 5 1944
imp 1862 505
imp 1793 505
imp 1445 1884
all 1948
all 1949
imp 1950 1541
imp 1951 89
imp 1952 89
imp 232 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 1834 401
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1833 1966
imp 1967 89
imp 1968 89
imp 1961 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1487 1974
imp 1867 1975
imp 1976 89
imp 1947 1977
imp 1978 89
imp 1979 89
imp 1946 1980
imp 1981 89
= 1787 309
imp 1983 89
all 1984
imp 1985 89
= 1858 400
imp 1987 89
all 1988
imp 1989 89
+ 400 1
= 1991 51
imp 1992 89
all 1993
imp 1994 89
imp 1995 1507
= 252 0
imp 1997 1507
= 217 400
imp 1999 89
all 2000
imp 2001 89
= 304 395
imp 2003 89
all 2004
imp 2005 89
= 169 511
imp 2007 89
all 2008
imp 2009 89
v n13
* 5 2011
s 2012
+ 2013 1
= 2014 258
imp 2015 89
all 2016
imp 2017 89
+ 263 2012
= 127 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 251 2026
imp 2010 2027
all 2028
all 2029
s 309
* 2031 5
s 2032
= 330 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 112
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 232 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
= 8 309
imp 2059 89
all 2060
imp 2061 89
+ 2031 1
= 2063 512
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 2070 89
imp 2058 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2006 2076
imp 2002 2077
imp 2078 89
imp 1998 2079
imp 2080 89
imp 2081 89
imp 1996 2082
imp 2083 89
imp 1997 191
= 2063 401
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2062 2090
imp 2091 89
imp 2092 89
imp 1898 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2006 2098
imp 1867 2099
imp 2100 89
imp 2085 2101
imp 2102 89
imp 2103 89
imp 1863 2104
imp 2105 89
imp 2106 1117
imp 2084 2107
imp 1990 2108
imp 1867 2109
= 1991 511
imp 2111 89
all 2112
imp 2113 89
+ 511 1
= 2115 51
imp 2116 89
all 2117
imp 2118 89
imp 2119 393
= 395 0
imp 2121 393
= 217 511
imp 2123 89
all 2124
imp 2125 89
= 304 309
imp 2127 89
all 2128
imp 2129 89
v n14
* 5 2131
s 2132
+ 2133 1
= 2134 258
imp 2135 89
all 2136
imp 2137 89
+ 263 2132
= 127 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 251 2146
imp 510 2147
all 2148
all 2149
imp 2150 547
imp 2151 89
imp 2152 89
imp 232 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 8 400
imp 2162 89
all 2163
imp 2164 89
s 400
+ 2166 1
= 2167 1510
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
imp 2174 89
imp 2161 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2130 2180
imp 2126 2181
imp 2182 89
imp 2122 2183
imp 2184 89
imp 2185 89
imp 2120 2186
imp 2187 89
imp 1995 191
imp 2121 191
imp 399 2027
all 2191
all 2192
imp 2193 436
imp 2194 89
imp 2195 89
imp 232 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 2167 512
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2165 2209
imp 2210 89
imp 2211 89
imp 2204 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2130 2217
imp 2002 2218
imp 2219 89
imp 2190 2220
imp 2221 89
imp 2222 89
imp 2189 2223
imp 2224 89
imp 2225 108
imp 2188 2226
imp 2114 2227
imp 2002 2228
all 2229
= 2115 1509
imp 2231 89
all 2232
imp 2233 89
+ 1509 1
= 2235 51
imp 2236 89
all 2237
imp 2238 89
imp 2239 393
= 217 1509
imp 2241 89
all 2242
imp 2243 89
v n15
* 5 2245
s 2246
+ 2247 1
= 2248 258
imp 2249 89
all 2250
imp 2251 89
+ 263 2246
= 127 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 251 2260
imp 510 2261
all 2262
all 2263
imp 2264 547
imp 2265 89
imp 2266 89
imp 232 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 563 1800
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 562 2280
imp 2281 89
imp 2282 89
imp 2275 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 499 2288
imp 2244 2289
imp 2290 89
imp 506 2291
imp 2292 89
imp 2293 89
imp 2240 2294
imp 2295 89
imp 2119 191
imp 399 2147
all 2298
all 2299
imp 2300 436
imp 2301 89
imp 2302 89
imp 232 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 563 1510
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 562 2316
imp 2317 89
imp 2318 89
imp 2311 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 499 2324
imp 2126 2325
imp 2326 89
imp 1714 2327
imp 2328 89
imp 2329 89
imp 2297 2330
imp 2331 89
imp 2332 108
imp 2296 2333
imp 2234 2334
imp 2126 2335
all 2336
all 2337
= 128 1799
imp 2339 89
all 2340
imp 2341 89
+ 1799 1
= 2343 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 393
= 217 1799
imp 2349 89
all 2350
imp 2351 89
v n16
* 5 2353
s 2354
+ 2355 1
= 2356 258
imp 2357 89
all 2358
imp 2359 89
+ 263 2354
= 127 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 251 2368
imp 510 2369
all 2370
all 2371
imp 2372 547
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
= 563 1869
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 562 2388
imp 2389 89
imp 2390 89
imp 2383 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 499 2396
imp 2352 2397
imp 2398 89
imp 506 2399
imp 2400 89
imp 2401 89
imp 2348 2402
imp 2403 89
imp 2404 1728
imp 2342 2405
imp 495 2406
all 2407
all 2408
all 2409
spec 1735 395 1923
spec 2410 252 2411
spec 2338 127 2412
spec 2230 17 2413
spec 2110 1 2414
mp 1798 2415 1923
mp 1986 2416 1923
mp 1982 2417 1923
mp 1855 2418 1923
mp 121 1945 2419
imp 1791 393
imp 510 1815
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
= 1557 310
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 1556 2440
imp 2441 89
imp 2442 89
imp 2435 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 945 2448
imp 1798 2449
imp 2450 89
imp 1737 2451
imp 2452 89
imp 2453 89
imp 2421 2454
imp 2455 89
= 1501 127
imp 2457 89
all 2458
imp 2459 89
= 1787 252
imp 2461 89
all 2462
imp 2463 89
imp 1862 393
imp 1997 393
imp 510 1884
all 2467
all 2468
imp 2469 547
imp 2470 89
imp 2471 89
imp 232 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 2093
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2006 2485
imp 1867 2486
imp 2487 89
imp 2466 2488
imp 2489 89
imp 2490 89
imp 2465 2491
imp 2492 89
imp 1898 1969
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 1487 2498
imp 1867 2499
imp 2500 89
imp 1794 2501
imp 2502 89
imp 2503 89
imp 1863 2504
imp 2505 89
imp 2506 108
imp 2493 2507
imp 2464 2508
= 1858 395
imp 2510 89
all 2511
imp 2512 89
imp 1995 393
imp 510 2027
all 2515
all 2516
imp 2517 547
imp 2518 89
imp 2519 89
imp 232 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 2212
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2130 2533
imp 2002 2534
imp 2535 89
imp 2122 2536
imp 2537 89
imp 2538 89
imp 2514 2539
imp 2540 89
imp 2204 2071
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2006 2546
imp 2002 2547
imp 2548 89
imp 2085 2549
imp 2550 89
imp 2551 89
imp 2189 2552
imp 2553 89
imp 2554 108
imp 2541 2555
imp 2513 2556
all 2557
= 1991 112
imp 2559 89
all 2560
imp 2561 89
= 309 0
imp 2563 393
= 304 400
imp 2565 89
all 2566
imp 2567 89
= 8 511
imp 2569 89
all 2570
imp 2571 89
s 511
+ 2573 1
= 2574 1510
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2161 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2568 2587
imp 2126 2588
imp 2589 89
imp 2564 2590
imp 2591 89
imp 2592 89
imp 2120 2593
imp 2594 89
imp 2595 2333
imp 2562 2596
all 2597
all 2598
= 1557 1800
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 1556 2604
imp 2605 89
imp 2606 89
imp 2275 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 945 2612
imp 2244 2613
imp 2614 89
imp 1737 2615
imp 2616 89
imp 2617 89
imp 2240 2618
imp 2619 89
imp 2239 191
imp 399 2261
all 2622
all 2623
imp 2624 436
imp 2625 89
imp 2626 89
imp 232 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 2283
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 499 2640
imp 2244 2641
imp 2642 89
imp 1714 2643
imp 2644 89
imp 2645 89
imp 2621 2646
imp 2647 89
imp 2648 108
imp 2620 2649
imp 132 2650
all 2651
all 2652
all 2653
spec 1785 252 1923
spec 2654 127 2655
spec 2599 112 2656
spec 2558 1 2657
spec 2509 5 2658
mp 2460 2659 1923
mp 1855 2660 1923
mp 2456 2661 1923
mp 204 2420 2662
mp 117 1923 2663
intro 2664
gen 2665
mp 1857 1925 2666
intro 2667
dne 2668
intro 2669
intro 2670
gen 2671
gen 2672
intro 2673
intro 2674
intro 2675
gen 2676
gen 2677
gen 2678
gen 2679
intro 2680
imp 1507 89
imp 1505 89
imp 1691 89
all 2684
imp 1829 89
all 2686
imp 2687 89
spec 1341 127 1923
spec 2688 5 2689
imp 1445 1815
all 2691
all 2692
imp 2693 1541
imp 2694 89
imp 2695 89
imp 232 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1556 132
imp 2704 2705
imp 1982 2706
imp 1867 2707
= 25 127
imp 2709 89
all 2710
imp 2711 89
imp 1833 2712
imp 1898 2713
imp 2084 2714
imp 2002 2715
all 2716
imp 2119 505
imp 2121 505
imp 1445 2147
all 2720
all 2721
imp 2722 1541
imp 2723 89
imp 2724 89
imp 232 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 2175
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2130 2738
imp 2126 2739
imp 2740 89
imp 2719 2741
imp 2742 89
imp 2743 89
imp 2718 2744
imp 2745 89
imp 2062 956
imp 2204 2747
imp 2746 2748
imp 2126 2749
all 2750
all 2751
imp 2239 505
imp 1445 2261
all 2754
all 2755
imp 2756 1541
imp 2757 89
imp 2758 89
imp 232 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 2607
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 945 2772
imp 2244 2773
imp 2774 89
imp 1508 2775
imp 2776 89
imp 2777 89
imp 2753 2778
imp 2779 89
imp 2311 1597
imp 2780 2781
imp 2244 2782
all 2783
all 2784
all 2785
spec 1604 252 1923
spec 2786 112 2787
spec 2752 5 2788
spec 2717 17 2789
spec 2708 1 2790
imp 1791 89
= 1858 5
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
= 7 309
imp 2798 89
all 2799
imp 2800 89
imp 2797 2801
spec 486 252 1923
spec 2802 51 2803
mp 2792 2804 1923
mp 1798 2791 2805
mp 2456 2806 1923
mp 1691 2807 1923
= 25 395
imp 2809 89
all 2810
imp 2811 89
= 1787 5
imp 2813 89
all 2814
imp 2815 89
imp 2816 108
imp 2812 2817
spec 125 1 1923
spec 124 127 2819
spec 2818 112 2820
= 113 112
imp 2822 89
all 2823
imp 2824 89
imp 1791 505
imp 2704 1842
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 1487 2831
imp 1798 2832
imp 2833 89
imp 1947 2834
imp 2835 89
imp 2836 89
imp 2826 2837
imp 2838 89
imp 1862 1507
imp 2010 1884
all 2841
all 2842
imp 2843 2047
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 2093
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2006 2859
imp 1867 2860
imp 2861 89
imp 1998 2862
imp 2863 89
imp 2864 89
imp 2840 2865
imp 2866 89
= 128 127
imp 2868 89
all 2869
imp 2870 89
imp 2704 1833
imp 2871 2872
imp 2867 2873
imp 2006 2874
imp 1995 1793
imp 2121 1793
= 169 1509
imp 2878 89
all 2879
imp 2880 89
imp 2881 2027
all 2882
all 2883
* 2166 5
s 2885
= 330 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 112
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 89
imp 2884 2900
imp 2901 89
imp 2902 89
imp 232 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 2212
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2130 2916
imp 2002 2917
imp 2918 89
imp 2877 2919
imp 2920 89
imp 2921 89
imp 2876 2922
imp 2923 89
= 25 252
imp 2925 89
all 2926
imp 2927 89
imp 1898 2062
imp 2928 2929
imp 2924 2930
imp 2130 2931
all 2932
imp 2563 505
imp 2733 2582
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2568 2939
imp 2126 2940
imp 2941 89
imp 2934 2942
imp 2943 89
imp 2944 89
imp 2718 2945
imp 2946 89
imp 2204 2165
imp 956 2948
imp 2947 2949
imp 2568 2950
all 2951
all 2952
imp 2311 562
imp 956 2954
imp 2780 2955
imp 945 2956
all 2957
all 2958
all 2959
spec 1645 252 1923
spec 2960 127 2961
spec 2953 17 2962
spec 2933 17 2963
spec 2875 1 2964
= 0 127
imp 2966 89
= 2 252
imp 2968 89
all 2969
imp 2970 89
= 0 1
imp 2972 89
imp 2973 308
imp 97 2974
spec 210 0 1923
spec 2975 127 2976
spec 97 127 1923
mp 2971 2977 2978
refl 0
law 2980
subst 191 0 127 1923 2981
mp 1793 1923 2982
intro 2983
mp 2967 2979 2984
mp 1487 2965 2985
mp 2839 2986 1923
spec 92 17 1923
mp 2825 2987 2988
mp 1691 2989 1923
mp 1556 2821 2990
mp 2460 2991 1923
mp 562 2808 2992
mp 117 1923 2993
intro 2994
gen 2995
mp 2685 2690 2996
intro 2997
dne 2998
mp 108 1923 2999
intro 3000
= 1 17
imp 1855 191
imp 1791 3003
imp 1919 191
imp 1862 3005
all 3006
spec 1640 127 1923
spec 3007 112 3008
spec 3004 5 3009
mp 1505 3010 1923
mp 1750 3011 1923
refl 5
law 3013
subst 3002 5 0 3012 3014
spec 97 1 1923
subst 204 0 5 3015 3016
mp 108 1923 3017
intro 3018
mp 2683 3001 3019
intro 3020
dne 3021
mp 108 1923 3022
intro 3023
imp 297 393
= 304 691
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 1306 3030
imp 3031 89
imp 3032 89
imp 1691 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1302 3038
imp 1500 3039
imp 3040 89
imp 3025 3041
imp 3042 89
imp 3043 89
imp 1677 3044
imp 3045 89
= 304 310
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 1306 3051
imp 3052 89
imp 3053 89
imp 1829 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 1302 3059
imp 1798 3060
imp 3061 89
imp 1648 3062
imp 3063 89
imp 3064 89
imp 1792 3065
imp 3066 89
imp 3067 191
spec 1671 127 1923
spec 3068 5 3069
imp 191 505
= 169 310
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 204 3076
imp 3077 89
imp 3078 89
imp 2704 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 308 3084
imp 1798 3085
imp 3086 89
imp 3071 3087
imp 3088 89
imp 3089 89
imp 2826 3090
imp 3091 89
subst 3092 112 0 1923 1923
mp 3046 3070 3093
subst 3002 5 0 3094 3014
subst 204 0 5 3095 3016
mp 108 1923 3096
intro 3097
mp 2682 3024 3098
intro 3099
dne 3100
intro 3101
intro 3102
intro 3103
gen 3104
gen 3105
gen 3106
gen 3107
gen 3108
mp 1786 2681 3109
intro 3110
imp 505 89
imp 558 89
all 3113
imp 1765 89
all 3115
imp 3116 89
spec 1341 112 1923
spec 3117 5 3118
imp 2704 89
all 3120
imp 1898 89
all 3122
imp 3123 89
spec 1341 252 1923
spec 3124 17 3125
imp 1528 1464
imp 3127 89
imp 3128 89
imp 232 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 2010 1815
all 3138
all 3139
imp 3140 2047
imp 3141 89
imp 3142 89
imp 232 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 1833 2460
imp 3151 3152
imp 2867 3153
imp 1867 3154
imp 2062 2928
imp 1898 3156
imp 2924 3157
imp 2002 3158
all 3159
imp 2165 956
imp 2204 3161
imp 2947 3162
imp 2126 3163
all 3164
all 3165
spec 2786 127 2787
spec 3166 17 3167
spec 3160 112 3168
spec 3155 5 3169
mp 1798 3170 1923
mp 2839 3171 1923
mp 3137 3172 1923
all 1931
spec 125 5 1923
spec 3174 1 3175
spec 123 127 3176
= 1557 2033
imp 3178 89
all 3179
imp 3180 89
+ 2038 252
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 3140 3190
imp 3191 89
imp 3192 89
imp 232 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 2854 121
imp 3201 3202
imp 2881 1884
all 3204
all 3205
= 563 2886
imp 3207 89
all 3208
imp 3209 89
+ 2891 127
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3218 89
imp 3206 3219
imp 3220 89
imp 3221 89
imp 232 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2911 108
imp 3230 3231
all 3232
imp 2517 1363
imp 3234 89
imp 3235 89
imp 232 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 2161 108
imp 3244 3245
all 3246
all 3247
imp 2150 1363
imp 3249 89
imp 3250 89
imp 232 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 1617
all 3260
all 3261
all 3262
imp 2796 3263
spec 1623 252 1923
spec 3264 395 3265
mp 1986 3266 1923
spec 3248 112 3267
spec 3233 5 3268
spec 3203 1 3269
mp 3137 3270 1923
mp 2704 3271 1923
mp 108 3177 3272
imp 1793 1507
imp 2854 1969
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 1487 3279
imp 1867 3280
imp 3281 89
imp 3274 3282
imp 3283 89
imp 3284 89
imp 2840 3285
imp 3286 89
imp 1997 1793
imp 2911 2071
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 2006 3293
imp 2002 3294
imp 3295 89
imp 3288 3296
imp 3297 89
imp 3298 89
imp 2876 3299
imp 3300 89
= 1501 252
imp 3302 89
all 3303
imp 3304 89
imp 2854 1833
imp 3305 3306
imp 3301 3307
imp 2006 3308
imp 2119 1997
imp 2121 1997
= 169 1799
imp 3312 89
all 3313
imp 3314 89
imp 3315 2147
all 3316
all 3317
* 2573 5
s 3319
= 330 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 112
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3318 3334
imp 3335 89
imp 3336 89
imp 232 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 2175
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2130 3350
imp 2126 3351
imp 3352 89
imp 3311 3353
imp 3354 89
imp 3355 89
imp 3310 3356
imp 3357 89
imp 2204 2062
imp 2812 3359
imp 3358 3360
imp 2130 3361
all 3362
= 2574 1800
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 2572 3368
imp 3369 89
imp 3370 89
imp 2767 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 2568 3376
imp 2244 3377
imp 3378 89
imp 2934 3379
imp 3380 89
imp 3381 89
imp 2753 3382
imp 3383 89
imp 2311 2165
imp 956 3385
imp 3384 3386
imp 2568 3387
all 3388
all 3389
imp 2347 505
imp 1445 2369
all 3392
all 3393
imp 3394 1541
imp 3395 89
imp 3396 89
imp 232 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
= 1557 1869
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 1556 3410
imp 3411 89
imp 3412 89
imp 3405 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 945 3418
imp 2352 3419
imp 3420 89
imp 1508 3421
imp 3422 89
imp 3423 89
imp 3391 3424
imp 3425 89
imp 2635 562
imp 956 3427
imp 3426 3428
imp 945 3429
all 3430
all 3431
all 3432
spec 1645 395 1923
spec 3433 127 3434
spec 3390 112 3435
spec 3363 112 3436
spec 3309 1 3437
mp 1487 3438 2985
mp 3287 3439 1923
spec 92 112 1923
mp 2871 3440 3441
mp 2704 3442 1923
mp 1556 3273 3443
mp 2928 3173 3444
mp 132 1923 3445
intro 3446
gen 3447
mp 3121 3126 3448
intro 3449
dne 3450
mp 117 1923 3451
intro 3452
gen 3453
mp 3114 3119 3454
intro 3455
dne 3456
mp 108 1923 3457
intro 3458
subst 3092 17 0 1923 1923
mp 3046 3070 3460
subst 3002 5 0 3461 3014
subst 204 0 5 3462 3016
mp 108 1923 3463
intro 3464
mp 3112 3459 3465
intro 3466
dne 3467
intro 3468
intro 3469
intro 3470
intro 3471
gen 3472
gen 3473
gen 3474
gen 3475
gen 3476
mp 1736 3111 3477
intro 3478
mp 1666 1923 1923
intro 3480
intro 3481
mp 1668 1923 3482
intro 3483
dne 3484
mp 1648 1923 1923
intro 3486
intro 3487
mp 1665 3485 3488
intro 3489
dne 3490
mp 297 3491 2981
intro 3492
gen 3493
gen 3494
mp 1672 3479 3495
intro 3496
imp 1791 1507
imp 3151 1842
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 1487 3503
imp 1798 3504
imp 3505 89
imp 3274 3506
imp 3507 89
imp 3508 89
imp 3498 3509
imp 3510 89
= 113 127
imp 3512 89
all 3513
imp 3514 89
imp 1691 1556
imp 3515 3516
imp 3511 3517
imp 1487 3518
imp 1798 3519
imp 1862 1793
imp 3206 2900
imp 3522 89
imp 3523 89
imp 232 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 2093
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 2006 3537
imp 1867 3538
imp 3539 89
imp 3288 3540
imp 3541 89
imp 3542 89
imp 3521 3543
imp 3544 89
imp 1829 1833
imp 2928 3546
imp 3545 3547
imp 2006 3548
imp 1867 3549
all 3550
imp 1995 505
imp 1445 2027
all 3553
all 3554
imp 3555 1541
imp 3556 89
imp 3557 89
imp 232 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 2212
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 2130 3571
imp 2002 3572
imp 3573 89
imp 2719 3574
imp 3575 89
imp 3576 89
imp 3552 3577
imp 3578 89
imp 956 2929
imp 3579 3580
imp 2130 3581
imp 2002 3582
all 3583
all 3584
= 1557 1510
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 1556 3590
imp 3591 89
imp 3592 89
imp 2733 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 945 3598
imp 2126 3599
imp 3600 89
imp 1508 3601
imp 3602 89
imp 3603 89
imp 2718 3604
imp 3605 89
imp 2204 562
imp 956 3607
imp 3606 3608
imp 945 3609
imp 2126 3610
all 3611
all 3612
all 3613
spec 1633 127 1923
spec 3614 112 3615
spec 3585 17 3616
spec 3551 5 3617
spec 3520 1 3618
imp 2816 89
= 7 395
imp 3621 89
all 3622
imp 3623 89
imp 3620 3624
spec 486 127 1923
spec 3625 51 3626
mp 2683 3627 1923
mp 1500 3619 3628
mp 945 3629 1923
mp 1578 3630 1923
mp 956 3631 1923
mp 1394 3632 1923
mp 562 1923 3633
intro 3634
= 1 5
imp 236 527
all 3637
all 3638
imp 3639 343
imp 3640 89
imp 3641 89
imp 232 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 236 1525
all 3651
all 3652
imp 3653 343
imp 3654 89
imp 3655 89
imp 232 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 721
spec 723 127 1923
spec 3665 1 3666
imp 1069 1525
all 3668
all 3669
* 329 5
s 3671
= 563 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 127
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
imp 3685 89
imp 3670 3686
imp 3687 89
imp 3688 89
imp 232 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
= 25 0
imp 3698 89
all 3699
imp 3700 89
spec 1635 5 1923
spec 3004 17 3009
mp 1505 3703 1923
mp 1578 3704 1923
subst 121 17 0 3705 1923
mp 3701 3702 3706
subst 3697 5 0 3707 1923
mp 3650 3667 3708
refl 1
law 3710
subst 3636 1 51 3709 3711
subst 1556 51 1 3712 1923
mp 562 1923 3713
intro 3714
mp 2683 3635 3715
intro 3716
dne 3717
intro 3718
intro 3719
intro 3720
intro 3721
gen 3722
gen 3723
gen 3724
gen 3725
gen 3726
mp 1646 3497 3727
intro 3728
mp 392 1923 1923
intro 3730
intro 3731
mp 472 1923 3732
intro 3733
dne 3734
mp 391 3735 1923
intro 3736
intro 3737
gen 3738
gen 3739
gen 3740
mp 1641 3729 3741
intro 3742
spec 214 1 1923
spec 213 0 3744
mp 1306 3745 1923
mp 97 3746 3016
intro 3747
gen 3748
mp 1636 3743 3749
intro 3750
imp 1855 1847
imp 1487 3752
imp 1798 3753
imp 1919 1911
imp 387 3755
imp 1867 3756
all 3757
spec 478 127 1923
spec 3758 112 3759
spec 3754 17 3760
mp 1500 3761 1923
mp 945 3762 1923
mp 1578 3763 1923
imp 1680 1363
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 1557 1450
imp 3776 89
all 3777
imp 3778 89
+ 1455 252
= 17 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 89
imp 2693 3788
imp 3789 89
imp 3790 89
imp 232 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3151 121
imp 3799 3800
imp 1676 3801
imp 2130 3802
= 1501 395
imp 3804 89
all 3805
imp 3806 89
= 563 2033
imp 3808 89
all 3809
imp 3810 89
+ 2038 127
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3811 3817
imp 3818 89
imp 3819 89
imp 2843 3820
imp 3821 89
imp 3822 89
imp 232 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3532 108
imp 3831 3832
imp 3807 3833
imp 2568 3834
all 3835
= 304 511
imp 3837 89
all 3838
imp 3839 89
= 1787 112
imp 3841 89
all 3842
imp 3843 89
imp 2884 3219
imp 3845 89
imp 3846 89
imp 232 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 2528 108
imp 3855 3856
imp 3844 3857
imp 3840 3858
all 3859
all 3860
= 304 1509
imp 3862 89
all 3863
imp 3864 89
imp 2722 1464
imp 3866 89
imp 3867 89
imp 232 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 3245
imp 132 3877
imp 3865 3878
all 3879
all 3880
all 3881
spec 1495 252 1923
spec 3882 17 3883
spec 3861 112 3884
spec 3836 5 3885
spec 3803 1 3886
= 304 216
imp 3888 89
all 3889
imp 3890 89
imp 1253 308
imp 3891 3892
imp 108 308
imp 387 3894
all 3895
spec 125 51 1923
spec 3896 216 3897
spec 3893 252 3898
spec 102 51 1923
mp 3891 3899 3900
mp 1798 3901 1923
mp 2006 3887 3902
mp 3515 3903 1923
mp 3775 3904 1923
mp 1552 3905 1923
mp 108 3177 3906
mp 1556 3907 1923
intro 3908
mp 1561 1923 1923
intro 3910
intro 3911
mp 1563 1923 3912
intro 3913
dne 3914
mp 1561 3909 3915
intro 3916
mp 1556 1923 1923
intro 3918
intro 3919
mp 1563 1923 3920
intro 3921
dne 3922
mp 1556 3917 3923
intro 3924
mp 1564 1923 1923
intro 3926
intro 3927
mp 1566 1923 3928
intro 3929
dne 3930
mp 1564 3925 3931
intro 3932
mp 1552 1923 1923
intro 3934
intro 3935
mp 1566 1923 3936
intro 3937
dne 3938
mp 1552 3933 3939
intro 3940
mp 1567 3941 1923
mp 2928 1923 3942
intro 3943
gen 3944
mp 1569 3764 3945
intro 3946
dne 3947
intro 3948
intro 3949
intro 3950
intro 3951
intro 3952
gen 3953
gen 3954
gen 3955
gen 3956
gen 3957
mp 1634 3751 3958
intro 3959
= 169 2031
imp 3961 89
all 3962
imp 3963 89
imp 3964 527
all 3965
all 3966
s 531
* 3968 5
s 3969
= 563 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 127
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 89
imp 3967 3984
imp 3985 89
imp 3986 89
imp 232 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3964 416
all 3996
all 3997
= 330 3970
imp 3999 89
all 4000
imp 4001 89
+ 3975 112
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 4010 89
imp 3998 4011
imp 4012 89
imp 4013 89
imp 232 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 108
imp 3995 4023
all 4024
all 4025
imp 1620 4026
all 4027
imp 236 416
all 4029
all 4030
= 563 219
imp 4032 89
all 4033
imp 4034 89
+ 224 127
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
imp 4043 89
imp 4031 4044
imp 4045 89
imp 4046 89
imp 232 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 354 108
imp 4055 4056
all 4057
all 4058
ind 1620
= 17 1
imp 4061 121
spec 110 5 1923
spec 4062 1 4063
imp 3650 721
spec 723 112 1923
spec 4065 5 4066
mp 4055 4067 1923
subst 3002 5 51 4068 3014
= 51 1
imp 4031 343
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
imp 4081 721
spec 723 17 1923
spec 4082 1 4083
mp 354 4084 1923
subst 3636 1 51 4085 3711
refl 51
law 4087
subst 4070 51 1 4086 4088
subst 3636 51 5 4069 4089
mp 104 4064 4090
intro 4091
intro 4092
gen 4093
gen 4094
mp 4059 4060 4095
* 1 252
= 17 4097
imp 4098 89
imp 1552 4099
imp 4100 89
imp 4101 89
all 4102
= 169 2166
imp 4104 89
all 4105
imp 4106 89
imp 4107 1525
all 4108
all 4109
s 748
* 4111 5
s 4112
= 330 4113
imp 4114 89
all 4115
imp 4116 89
* 1 4113
+ 4118 112
= 17 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4117 4124
imp 4125 89
imp 4126 89
imp 4110 4127
imp 4128 89
imp 4129 89
imp 232 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
* 1 395
= 5 4139
imp 4140 89
imp 3151 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4138 4146
imp 752 1815
all 4148
all 4149
imp 4150 772
imp 4151 89
imp 4152 89
imp 232 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
* 1 309
= 5 4162
imp 4163 89
imp 2480 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4161 4169
all 4170
spec 808 127 1923
spec 4171 17 4172
spec 4147 5 4173
mp 3995 4174 1923
imp 2010 1525
all 4176
all 4177
imp 4178 2047
imp 4179 89
imp 4180 89
imp 232 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 4099
imp 4190 89
imp 4191 89
all 4192
imp 4107 527
all 4194
all 4195
= 563 4113
imp 4197 89
all 4198
imp 4199 89
+ 4118 127
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 4196 4209
imp 4210 89
imp 4211 89
imp 232 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
= 169 2573
imp 4221 89
all 4222
imp 4223 89
imp 4224 1525
all 4225
all 4226
s 2031
* 4228 5
s 4229
= 330 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 112
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4227 4244
imp 4245 89
imp 4246 89
imp 232 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 2881 1815
all 4256
all 4257
imp 4258 2900
imp 4259 89
imp 4260 89
imp 232 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 4141
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4255 4274
spec 4171 112 4172
spec 4275 5 4276
mp 4220 4277 1923
* 17 309
+ 4279 1
= 4280 112
imp 4281 89
all 4282
imp 4283 89
= 128 4279
imp 4285 89
all 4286
imp 4287 89
* 112 400
= 1501 4289
imp 4290 89
all 4291
imp 4292 89
+ 4289 1
= 4294 5
imp 4295 89
all 4296
imp 4297 89
imp 4298 1939
imp 4293 4299
= 1787 17
imp 4301 89
all 4302
imp 4303 89
imp 108 2816
imp 4304 4305
all 4306
spec 125 112 1923
spec 4307 691 4308
spec 4300 17 4309
= 112 691
= 127 1
imp 4312 1939
spec 110 112 1923
spec 4313 691 4314
mp 4311 4315 1923
mp 4288 4310 4316
+ 691 1
= 4318 112
imp 4319 89
all 4320
imp 4321 89
= 4280 691
imp 4323 89
all 4324
imp 4325 89
= 4294 4279
imp 4327 89
all 4328
imp 4329 89
= 4280 5
imp 4331 89
all 4332
imp 4333 89
imp 4334 4298
imp 4330 4335
* 127 511
+ 4337 1
= 4338 17
imp 4339 89
all 4340
imp 4341 89
= 4338 5
imp 4343 89
all 4344
imp 4345 89
imp 108 4346
imp 4342 4347
all 4348
spec 125 691 1923
spec 4349 4097 4350
spec 4336 17 4351
= 1991 5
imp 4353 89
all 4354
imp 4355 89
= 4294 69
imp 4357 89
all 4358
imp 4359 89
imp 4356 4360
imp 117 4361
= 1501 112
imp 4363 89
all 4364
imp 4365 89
* 252 17
+ 4367 1
= 4368 148
imp 4369 89
all 4370
imp 4371 89
imp 108 4372
imp 4366 4373
all 4374
all 4375
spec 157 5 1923
spec 4376 1 4377
spec 155 395 4378
spec 4362 252 4379
imp 3140 3820
imp 4381 89
imp 4382 89
imp 232 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 1557 2886
imp 4392 89
all 4393
imp 4394 89
+ 2891 252
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 89
imp 3206 4404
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
imp 4269 121
imp 4415 4416
imp 3315 2027
all 4418
all 4419
= 563 3320
imp 4421 89
all 4422
imp 4423 89
+ 3325 127
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 4420 4433
imp 4434 89
imp 4435 89
imp 232 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 3315 1884
all 4445
all 4446
imp 4447 3334
imp 4448 89
imp 4449 89
imp 232 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 108
imp 4444 4459
all 4460
spec 4461 5 1923
spec 4417 1 4462
mp 4391 4463 1923
mp 4189 4464 1923
mp 108 4380 4465
mp 2513 4466 1923
mp 4326 4352 4467
= 4097 17
= 691 1
imp 4470 4334
spec 110 4097 1923
spec 4471 17 4472
= 1 112
refl 17
law 4475
subst 4474 17 4097 1923 4476
mp 4469 4473 4477
mp 4322 4468 4478
mp 4284 4317 4479
intro 4480
mp 4098 1923 1923
intro 4482
intro 4483
mp 4190 1923 4484
intro 4485
dne 4486
mp 4098 4481 4487
intro 4488
mp 4189 1923 1923
intro 4490
intro 4491
mp 4190 1923 4492
intro 4493
dne 4494
mp 4189 4489 4495
intro 4496
mp 4191 4497 1923
mp 132 1923 4498
intro 4499
gen 4500
mp 4193 4278 4501
intro 4502
dne 4503
intro 4504
mp 4100 1923 4484
intro 4506
dne 4507
mp 4098 4505 4508
intro 4509
mp 4100 1923 3936
intro 4511
dne 4512
mp 1552 4510 4513
intro 4514
mp 4101 4515 1923
mp 117 1923 4516
intro 4517
gen 4518
mp 4103 4175 4519
intro 4520
dne 4521
intro 4522
intro 4523
gen 4524
gen 4525
intro 4526
gen 4527
mp 4028 4096 4528
intro 4529
gen 4530
gen 4531
mp 1624 3960 4532
intro 4533
imp 1582 89
imp 1586 89
imp 4536 562
spec 490 17 1923
spec 4537 5 4538
= 563 127
imp 4540 89
all 4541
imp 4542 89
spec 181 112 1923
= 1557 17
imp 4545 89
all 4546
imp 4547 89
= 1557 5
imp 4549 89
all 4550
imp 4551 89
imp 108 4552
imp 4548 4553
= 1834 17
imp 4555 89
all 4556
imp 4557 89
= 1834 5
imp 4559 89
all 4560
imp 4561 89
imp 108 4562
imp 4558 4563
all 4564
spec 125 329 1923
spec 4565 1 4566
spec 4554 112 4567
imp 1691 4552
imp 840 4569
imp 3511 4570
imp 1487 4571
imp 1798 4572
imp 1829 4562
imp 4548 4574
imp 3545 4575
imp 2006 4576
imp 1867 4577
all 4578
= 2063 5
imp 4580 89
all 4581
imp 4582 89
imp 1898 4583
imp 1582 4584
imp 3579 4585
imp 2130 4586
imp 2002 4587
all 4588
all 4589
imp 2204 1586
imp 1582 4591
imp 3606 4592
imp 945 4593
imp 2126 4594
all 4595
all 4596
all 4597
spec 1595 127 1923
spec 4598 112 4599
spec 4590 17 4600
spec 4579 5 4601
spec 4573 1 4602
mp 1500 4603 1923
spec 3896 1 3897
spec 3895 112 4605
imp 1691 308
imp 1829 308
all 4608
spec 835 127 1923
spec 3893 127 3898
mp 3891 4611 3900
mp 1500 4612 1923
mp 1487 4610 4613
spec 4609 5 4614
spec 4607 1 4615
mp 1394 4616 1923
mp 308 4606 4617
mp 562 4618 1923
mp 945 4604 4619
mp 1578 4620 1923
mp 1582 4621 1923
mp 1394 4622 1923
mp 1586 4568 4623
mp 562 4624 1923
mp 4543 4544 4625
intro 4626
mp 4535 4539 4627
intro 4628
intro 4629
intro 4630
intro 4631
gen 4632
gen 4633
gen 4634
gen 4635
gen 4636
mp 1605 4534 4637
intro 4638
= 4318 17
imp 4640 89
all 4641
imp 4642 89
= 1834 4279
imp 4644 89
all 4645
imp 4646 89
imp 4334 4562
imp 4647 4648
= 2063 17
imp 4650 89
all 4651
imp 4652 89
imp 108 4583
imp 4653 4654
all 4655
spec 125 420 1923
spec 4656 4097 4657
spec 4649 5 4658
mp 1561 4659 1923
s 4289
+ 4661 1
= 4662 4113
imp 4663 89
all 4664
imp 4665 89
+ 4118 4289
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
imp 4110 4675
imp 4676 89
imp 4677 89
imp 232 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
= 1557 127
imp 4687 89
all 4688
imp 4689 89
imp 4224 1815
all 4691
all 4692
s 4337
+ 4694 1
= 4695 4230
imp 4696 89
all 4697
imp 4698 89
+ 4235 4337
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
imp 4707 89
imp 4693 4708
imp 4709 89
imp 4710 89
imp 232 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 2704 4334
imp 4719 4720
imp 4690 4721
imp 2130 4722
= 1834 252
imp 4724 89
all 4725
imp 4726 89
s 1509
= 169 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 1884
all 4733
all 4734
s 2166
* 4736 5
s 4737
= 563 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 127
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 89
imp 4735 4752
imp 4753 89
imp 4754 89
imp 232 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 2854 108
imp 4763 4764
imp 4727 4765
imp 2568 4766
all 4767
= 2063 112
imp 4769 89
all 4770
imp 4771 89
s 1799
= 169 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 2027
all 4778
all 4779
s 2573
* 4781 5
s 4782
= 563 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 127
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4796 89
imp 4780 4797
imp 4798 89
imp 4799 89
imp 232 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 3856
imp 4772 4809
imp 3840 4810
all 4811
all 4812
spec 3882 329 3883
spec 4813 17 4814
spec 4768 4097 4815
spec 4723 5 4816
mp 2006 4817 3902
mp 840 4818 1923
* 112 511
s 4820
+ 4821 1
= 4822 4230
imp 4823 89
all 4824
imp 4825 89
+ 4235 4820
= 17 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4826 4832
imp 4833 89
imp 4834 89
imp 4693 4835
imp 4836 89
imp 4837 89
imp 232 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 3151 4846
imp 752 1884
all 4848
all 4849
* 112 1509
s 4851
+ 4852 1
= 4853 758
imp 4854 89
all 4855
imp 4856 89
+ 763 4851
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
imp 4865 89
imp 4850 4866
imp 4867 89
imp 4868 89
imp 232 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 1898 4877
all 4878
spec 1248 252 1923
spec 4879 112 4880
spec 4847 1 4881
mp 1552 4882 1923
mp 4686 4819 4883
mp 3775 4884 1923
mp 4643 4660 4885
intro 4886
mp 1561 4887 3915
intro 4888
mp 1556 4889 3923
intro 4890
mp 1564 4891 3931
intro 4892
mp 1552 4893 3939
intro 4894
mp 1567 4895 1923
mp 4548 1923 4896
intro 4897
gen 4898
mp 1569 3764 4899
intro 4900
dne 4901
intro 4902
intro 4903
intro 4904
intro 4905
intro 4906
gen 4907
gen 4908
gen 4909
gen 4910
gen 4911
mp 1596 4639 4912
intro 4913
= 882 5
imp 4915 89
all 4916
imp 4917 89
imp 192 121
imp 4918 4919
spec 1349 5 1923
spec 4920 1 4921
imp 4178 3190
imp 4923 89
imp 4924 89
imp 232 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 1552 4918
imp 4933 4934
imp 2460 4935
imp 4258 3219
imp 4937 89
imp 4938 89
imp 232 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 3151 1346
imp 4947 4948
imp 2464 4949
all 4950
= 1858 112
imp 4952 89
all 4953
imp 4954 89
imp 4447 4433
imp 4956 89
imp 4957 89
imp 232 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 2480 1346
imp 4966 4967
imp 4955 4968
all 4969
all 4970
imp 3555 1464
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2528 1346
imp 4982 4983
imp 132 4984
all 4985
all 4986
all 4987
spec 1482 127 1923
spec 4988 112 4989
spec 4971 17 4990
spec 4951 5 4991
spec 4936 1 4992
mp 132 4993 1923
mp 1475 4994 1923
mp 558 4995 1923
mp 1346 4922 4996
imp 308 2973
spec 189 0 1923
spec 4998 1 4999
imp 1552 308
mp 1487 4610 1923
spec 4609 17 5002
spec 5001 1 5003
mp 558 5004 1923
mp 308 5000 5005
subst 3636 1 0 1923 3711
mp 2972 5006 5007
intro 5008
mp 192 4997 5009
intro 5010
intro 5011
intro 5012
intro 5013
gen 5014
gen 5015
gen 5016
gen 5017
gen 5018
mp 1496 4914 5019
intro 5020
spec 3124 1 3125
* 127 1
= 5023 112
imp 5024 89
all 5025
imp 5026 89
* 252 1
= 5028 5
imp 5029 89
all 5030
imp 5031 89
* 395 112
s 5033
+ 5034 1
= 5035 2033
imp 5036 89
all 5037
imp 5038 89
+ 2038 5033
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
imp 5047 89
imp 3140 5048
imp 5049 89
imp 5050 89
imp 232 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
* 309 127
s 5060
+ 5061 1
= 5062 2886
imp 5063 89
all 5064
imp 5065 89
+ 2891 5060
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5066 5072
imp 5073 89
imp 5074 89
imp 3206 5075
imp 5076 89
imp 5077 89
imp 232 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
* 127 5
= 5087 1
imp 3532 5088
imp 5086 5089
imp 4420 3334
imp 5091 89
imp 5092 89
imp 232 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 104
imp 4444 5102
all 5103
imp 2161 104
imp 3259 5105
all 5106
all 5107
spec 1379 395 1923
spec 5108 127 5109
spec 5104 882 5110
spec 5090 17 5111
imp 1069 1884
all 5113
all 5114
= 5062 3672
imp 5116 89
all 5117
imp 5118 89
+ 3677 5060
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 5127 89
imp 5115 5128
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
+ 1799 309
= 169 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 1884
all 5145
all 5146
* 309 112
s 5148
+ 5149 1
+ 511 252
s 5151
* 5152 5
s 5153
= 5150 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 5148
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
imp 5167 89
imp 5147 5168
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
imp 2480 5179
+ 1868 395
= 169 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 2027
all 5186
all 5187
* 400 112
s 5189
+ 5190 1
+ 1509 127
s 5192
* 5193 5
s 5194
= 5191 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 5189
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
imp 5188 5209
imp 5210 89
imp 5211 89
imp 232 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 2204 5220
all 5221
= 1834 2886
imp 5223 89
all 5224
imp 5225 89
+ 2891 395
= 17 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5226 5232
imp 5233 89
imp 5234 89
imp 4258 5235
imp 5236 89
imp 5237 89
imp 232 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
+ 2011 395
= 169 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 2147
all 5252
all 5253
+ 1799 127
s 5255
* 5256 5
s 5257
= 1405 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 1403
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 89
imp 5254 5272
imp 5273 89
imp 5274 89
imp 232 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 2311 5283
all 5284
all 5285
imp 4458 5286
imp 1399 2261
all 5288
all 5289
imp 5290 1423
imp 5291 89
imp 5292 89
imp 232 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 2635 5301
all 5302
all 5303
imp 2204 5304
all 5305
spec 1440 395 1923
spec 5306 252 5307
spec 5287 112 5308
mp 5246 5309 1923
spec 5222 5 5310
spec 5180 1 5311
mp 1829 5312 1923
subst 5139 1037 127 1923 5313
mp 5059 5112 5314
mp 3201 5315 1923
= 882 882
= 5023 5087
imp 5318 89
spec 5319 1 1923
refl 882
law 5321
mp 5317 5320 5322
intro 5323
subst 5032 882 17 5316 5324
mp 5027 1923 5325
intro 5326
gen 5327
mp 2687 5022 5328
intro 5329
dne 5330
mp 886 1923 5331
intro 5332
gen 5333
mp 131 1923 5334
intro 5335
dne 5336
intro 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 1483 5021 5345
intro 5346
imp 752 527
all 5348
all 5349
imp 5350 772
imp 5351 89
imp 5352 89
imp 232 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
+ 400 748
= 169 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 527
all 5367
all 5368
+ 395 420
s 5370
* 5371 5
s 5372
= 1405 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 1403
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 89
imp 5369 5387
imp 5388 89
imp 5389 89
imp 232 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5361 5398
all 5399
imp 1436 5400
all 5401
+ 309 0
= 169 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 416
all 5408
all 5409
* 127 112
s 5411
+ 5412 1
+ 252 0
s 5414
* 5415 5
s 5416
= 5413 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 5411
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5430 89
imp 5410 5431
imp 5432 89
imp 5433 89
imp 232 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 4081 5442
all 5443
ind 1436
+ 400 0
= 169 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 527
all 5451
all 5452
+ 395 0
s 5454
* 5455 5
s 5456
= 330 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 112
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
imp 5453 5471
imp 5472 89
imp 5473 89
imp 232 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
= 1 69
= 70 17
spec 4065 1 4066
mp 4081 5485 1923
subst 3636 1 51 5486 3711
spec 53 5 1923
subst 5484 51 1 5487 5488
refl 59
law 5490
subst 5483 59 5 5489 5491
imp 1069 527
all 5493
all 5494
= 1557 3672
imp 5496 89
all 5497
imp 5498 89
+ 3677 252
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 5495 5508
imp 5509 89
imp 5510 89
imp 232 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
+ 17 0
+ 112 0
= 1 5521
add0 17
law 5523
refl 5520
law 5525
subst 5522 5520 17 5524 5526
subst 5519 17 5520 5527 1923
subst 5482 5 59 5492 5528
intro 5529
gen 5530
mp 5444 5445 5531
= 5 4097
imp 5533 89
imp 1691 5534
imp 5535 89
imp 5536 89
all 5537
imp 3964 1525
all 5539
all 5540
imp 5541 4011
imp 5542 89
imp 5543 89
imp 232 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 2704 4141
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5552 5557
spec 4171 5 4172
spec 5558 1 5559
mp 5361 5560 1923
+ 511 2031
= 169 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 1525
all 5567
all 5568
* 395 127
s 5570
+ 5571 1
+ 309 531
s 5573
* 5574 5
s 5575
= 5572 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 5570
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
imp 5589 89
imp 5569 5590
imp 5591 89
imp 5592 89
imp 232 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
+ 1509 2166
= 169 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 1815
all 5607
all 5608
s 5362
* 5610 5
s 5611
= 330 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 112
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
imp 5625 89
imp 5609 5626
imp 5627 89
imp 5628 89
imp 232 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
* 882 252
* 5087 395
= 5639 1
* 112 4097
* 127 691
= 5642 5023
subst 3002 5 4097 1923 3014
refl 5641
law 5645
subst 5643 4097 5 5644 5646
* 1 1219
= 1 5642
= 5642 1
* 798 252
* 452 1
* 5 5023
= 5652 5653
spec 86 1 1923
spec 85 112 5655
spec 5654 252 5656
= 5639 4139
* 1 127
= 5023 5659
spec 66 112 1923
spec 5660 1 5661
refl 5638
law 5663
subst 5658 882 798 5662 5664
= 1 5639
* 5087 1
* 127 59
= 5667 5668
* 252 5
* 5670 1
* 252 59
= 5671 5672
all 5673
spec 86 112 1923
spec 5674 1 5675
spec 5669 252 5676
subst 5666 5638 5641 5677 5664
subst 5650 5638 5651 5665 5678
subst 5650 5651 5648 5657 5679
subst 5649 5641 5648 5680 5646
subst 5640 5651 5648 5657 5665
subst 5640 5648 5641 5681 5682
subst 5640 5641 148 5647 5683
imp 1069 1815
all 5685
all 5686
* 5060 511
s 5688
+ 5689 1
= 5690 3672
imp 5691 89
all 5692
imp 5693 89
+ 3677 5688
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5694 5700
imp 5701 89
imp 5702 89
imp 5687 5703
imp 5704 89
imp 5705 89
imp 232 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
s 133
+ 127 168
+ 252 112
s 5717
= 5718 1
+ 17 127
+ 51 5720
+ 252 329
= 1 5722
= 5722 1
+ 51 17
+ 127 5725
+ 51 112
+ 252 5727
= 5728 1
+ 51 133
+ 51 5717
= 5731 304
+ 1 252
= 1501 5733
spec 15 127 1923
spec 5734 17 5735
refl 5730
law 5737
subst 5732 133 5720 5736 5738
+ 252 304
+ 51 1501
= 5740 5741
+ 395 8
+ 5 1787
= 5743 5744
all 5745
spec 34 127 1923
spec 5746 51 5747
spec 5742 17 5748
subst 5729 5730 5721 5739 5749
= 5722 1501
= 329 1
+ 17 51
+ 1 112
= 113 5754
spec 15 17 1923
spec 5755 51 5756
+ 112 51
= 1 5758
= 5758 1
s 5520
s 5521
= 5762 193
refl 5761
law 5764
subst 5763 5520 17 5524 5765
addS 17 0
law 5767
subst 5760 5761 168 5766 5768
refl 5753
law 5770
subst 5759 5753 168 5769 5771
subst 5752 5753 5725 5757 5772
refl 5716
law 5774
subst 5751 168 5725 5773 5775
subst 5724 5726 5721 5750 5776
subst 5723 5716 5721 5777 5775
+ 5720 51
+ 112 252
+ 5780 51
= 5781 1
+ 51 127
+ 17 5783
+ 112 304
+ 51 113
= 5785 5786
+ 127 8
+ 5 128
= 5788 5789
all 5790
spec 34 17 1923
spec 5791 51 5792
spec 5787 127 5793
+ 127 51
+ 17 5795
+ 252 51
+ 112 5797
= 5798 113
spec 5734 51 5735
refl 5796
law 5801
subst 5799 5795 5783 5800 5802
+ 5780 1
+ 112 1501
= 5804 5805
+ 127 5
+ 5807 1
= 5808 5788
all 5809
spec 23 17 1923
spec 5810 127 5811
spec 5806 51 5812
subst 5782 5796 5784 5803 5813
subst 5782 5784 5721 5794 5814
s 5720
= 1 5781
+ 5720 0
s 5818
+ 5780 0
s 5820
= 5821 193
add0 5720
law 5823
refl 5819
law 5825
subst 5822 5818 5720 5824 5826
addS 5720 0
law 5828
subst 5782 5819 5816 5827 5829
refl 5779
law 5831
subst 5817 5779 5816 5830 5832
= 5718 193
refl 5715
law 5835
subst 5834 133 5720 5736 5836
subst 5719 5816 5779 5833 5837
subst 5719 5779 5721 5815 5838
subst 5719 5721 5716 5778 5839
+ 511 309
= 169 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 1525
all 5846
all 5847
+ 309 252
s 5849
* 5850 5
s 5851
= 5035 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 5033
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 5865 89
imp 5848 5866
imp 5867 89
imp 5868 89
imp 232 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
+ 1509 400
= 169 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 1815
all 5883
all 5884
s 1395
* 5886 5
s 5887
= 330 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 112
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 89
imp 5885 5902
imp 5903 89
imp 5904 89
imp 232 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
s 5878
= 169 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 1815
all 5919
all 5920
s 5886
* 5922 5
s 5923
= 4822 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 4820
= 17 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 89
imp 5921 5938
imp 5939 89
imp 5940 89
imp 232 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5913 5949
spec 4879 133 4880
spec 5950 882 5951
= 5150 5888
imp 5953 89
all 5954
imp 5955 89
+ 5893 5148
= 17 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5956 5962
imp 5963 89
imp 5964 89
imp 5885 5965
imp 5966 89
imp 5967 89
imp 232 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 2704 5976
spec 5977 1 1923
mp 1691 5978 1923
mp 5877 5952 5979
subst 5714 5715 5716 5840 5980
subst 5637 5638 148 5684 5981
intro 5982
mp 5533 1923 1923
intro 5984
intro 5985
mp 5535 1923 5986
intro 5987
dne 5988
mp 5533 5983 5989
intro 5990
mp 1691 1923 1923
intro 5992
intro 5993
mp 5535 1923 5994
intro 5995
dne 5996
mp 1691 5991 5997
intro 5998
mp 5536 5999 1923
mp 5601 1923 6000
intro 6001
gen 6002
mp 5538 5561 6003
intro 6004
dne 6005
intro 6006
gen 6007
intro 6008
gen 6009
mp 5402 5532 6010
intro 6011
gen 6012
gen 6013
gen 6014
mp 1441 5347 6015
intro 6016
imp 3998 3984
imp 6018 89
imp 6019 89
imp 232 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 4022 104
imp 6028 6029
all 6030
all 6031
imp 1378 6032
all 6033
imp 328 4044
imp 6035 89
imp 6036 89
imp 232 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 354 104
imp 6045 6046
all 6047
all 6048
ind 1378
spec 4082 5 4083
mp 6045 6051 1923
subst 4061 51 1 4086 6052
intro 6053
intro 6054
gen 6055
gen 6056
mp 6049 6050 6057
imp 1448 1541
imp 6059 89
imp 6060 89
imp 232 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 17 5659
imp 6070 89
imp 6069 6071
imp 6072 89
imp 6073 89
all 6074
imp 4196 4127
imp 6076 89
imp 6077 89
imp 232 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 4189 5534
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6086 6091
imp 752 1525
all 6093
all 6094
imp 6095 772
imp 6096 89
imp 6097 89
imp 232 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 2435 4141
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6106 6111
all 6112
spec 808 112 1923
spec 6113 17 6114
spec 6092 5 6115
mp 6028 6116 1923
= 112 17
* 17 395
= 6119 1
subst 4474 17 4097 4487 4476
= 6119 4139
imp 4178 3820
imp 6123 89
imp 6124 89
imp 232 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 4258 4404
imp 6134 89
imp 6135 89
imp 232 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 4269 4061
imp 6144 6145
imp 4458 104
imp 4966 6147
all 6148
spec 6149 5 1923
spec 6146 1 6150
= 112 253
imp 6152 89
imp 6133 6153
mp 6133 1923 1923
intro 6155
intro 6156
mp 6154 1923 6157
intro 6158
dne 6159
mp 6133 6151 6160
mp 4189 6161 4495
refl 253
law 6163
subst 6122 5 1 6162 6164
subst 6120 4097 17 6121 6165
mp 6152 1923 1923
intro 6167
intro 6168
mp 6154 1923 6169
intro 6170
dne 6171
subst 4312 253 17 6166 6172
mp 6118 1923 6173
intro 6174
gen 6175
mp 4193 4278 6176
intro 6177
dne 6178
mp 37 1923 6179
intro 6180
gen 6181
mp 6075 6117 6182
intro 6183
dne 6184
intro 6185
intro 6186
gen 6187
gen 6188
intro 6189
gen 6190
mp 6034 6058 6191
gen 6192
mp 1380 6017 6193
intro 6194
+ 148 1
= 6196 17
imp 6197 89
all 6198
imp 6199 89
= 113 148
imp 6201 89
all 6202
imp 6203 89
= 128 146
imp 6205 89
all 6206
imp 6207 89
= 147 5
imp 6209 89
all 6210
imp 6211 89
imp 6212 1117
imp 6208 6213
spec 1942 70 1943
spec 6214 5 6215
= 128 5087
imp 6217 89
all 6218
imp 6219 89
imp 308 6220
spec 903 17 1923
spec 6221 1 6222
spec 2975 1 2976
mp 97 6224 3016
subst 191 0 1 1923 2981
mp 191 1923 6226
intro 6227
mp 2973 6225 6228
mp 308 6223 6229
mp 6204 6216 6230
= 148 1
imp 6232 6212
spec 110 70 1923
spec 6233 5 6234
mp 1343 6235 1923
mp 6200 6231 6236
intro 6237
* 17 0
mul0 17
law 6240
= 148 882
refl 70
law 6243
subst 6242 1 0 1923 6244
subst 6232 6239 0 6241 6245
= 1 148
subst 6247 70 5 1923 6244
subst 4061 70 0 6246 6248
mp 393 1923 6249
intro 6250
mp 192 6238 6251
mp 117 1923 6252
intro 6253
gen 6254
mp 1345 1923 6255
intro 6256
dne 6257
intro 6258
intro 6259
gen 6260
gen 6261
mp 1350 6195 6262
intro 6263
imp 783 89
all 6265
imp 6266 89
imp 1340 6267
all 6268
imp 720 89
all 6270
imp 6271 89
ind 1340
spec 6270 51 1923
spec 287 1 1923
mp 287 6274 6275
intro 6276
mp 6272 6273 6277
imp 4022 89
all 6279
imp 6280 89
* 1 17
spec 6279 6282 1923
* 112 395
s 6284
+ 6285 1
= 6286 3970
imp 6287 89
all 6288
imp 6289 89
+ 3975 6284
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 3998 6299
imp 6300 89
imp 6301 89
imp 232 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 797 6310
* 112 309
s 6312
+ 6313 1
= 6314 758
imp 6315 89
all 6316
imp 6317 89
+ 763 6312
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 89
imp 5350 6327
imp 6328 89
imp 6329 89
imp 232 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 1394 6338
all 6339
spec 1248 17 1923
spec 6340 5 6341
spec 6311 1 6342
mp 831 6343 1923
mp 1245 6283 6344
intro 6345
mp 6281 1923 6346
intro 6347
gen 6348
mp 1339 1923 6349
intro 6350
dne 6351
intro 6352
gen 6353
mp 6269 6278 6354
gen 6355
mp 1342 6264 6356
intro 6357
imp 296 89
spec 198 1 1923
mp 192 6360 1923
imp 1727 89
all 6362
imp 6363 89
= 330 691
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 451 6369
imp 6370 89
imp 6371 89
imp 1765 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 387 6377
imp 1500 6378
imp 6379 89
imp 394 6380
imp 6381 89
imp 6382 89
imp 1751 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
subst 3002 5 193 1923 3014
= 1265 691
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 1263 6394
imp 6395 89
imp 6396 89
imp 1765 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 1259 6402
imp 1500 6403
imp 6404 89
imp 1255 6405
imp 6406 89
imp 6407 89
imp 1751 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
spec 1291 17 1923
imp 391 89
imp 1117 89
= 7 127
imp 6417 89
all 6418
imp 6419 89
imp 6416 6420
spec 486 17 1923
spec 6421 51 6422
mp 6415 6423 1923
mp 383 6414 6424
spec 6413 1 6425
subst 6388 193 5 6389 6426
mp 6364 1923 6427
intro 6428
gen 6429
mp 196 6361 6430
intro 6431
dne 6432
mp 1335 1923 6433
intro 6434
spec 1333 0 1923
imp 391 297
imp 4081 863
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 308 6442
imp 383 6443
imp 6444 89
imp 299 6445
imp 6446 89
imp 6447 89
imp 6437 6448
imp 6449 89
spec 1328 5 1923
subst 6450 0 1 5007 6451
mp 376 6436 6452
intro 6453
mp 1335 1923 6454
intro 6455
mp 192 6435 6456
intro 6457
dne 6458
mp 1335 1923 6459
intro 6460
imp 391 6450
spec 1331 5 1923
spec 6462 1 6463
mp 296 6464 1923
mp 376 6436 6465
intro 6466
mp 1335 1923 6467
intro 6468
mp 6359 6461 6469
intro 6470
dne 6471
gen 6472
gen 6473
mp 1337 6358 6474
intro 6475
intro 2981
mp 298 1923 6477
mp 299 1923 6477
= 217 51
imp 6480 89
all 6481
imp 6482 89
spec 181 51 1923
imp 121 1253
imp 383 6485
imp 108 1253
imp 303 6487
all 6488
spec 125 216 1923
spec 6489 5 6490
spec 6486 51 6491
mp 303 6492 1923
mp 296 6493 1923
mp 6483 6484 6494
intro 6495
dne 6496
intro 6497
intro 6498
mp 370 6479 6499
intro 6500
mp 373 6478 6501
intro 6502
intro 6503
gen 6504
gen 6505
mp 1332 6476 6506
intro 6507
mp 1297 1923 6477
mp 1298 1923 6477
spec 181 0 1923
= 2 0
imp 6512 89
all 6513
imp 6514 89
imp 97 308
imp 1302 6516
spec 3896 0 3897
spec 6517 0 6518
mp 1302 6519 1923
spec 92 0 1923
mp 6515 6520 6521
mp 1302 6511 6522
intro 6523
dne 6524
intro 6525
intro 6526
mp 1322 6510 6527
intro 6528
mp 1325 6509 6529
intro 6530
gen 6531
mp 1329 6508 6532
intro 6533
s 6
= 6535 0
imp 6536 191
= 304 256
imp 6538 89
all 6539
imp 6540 89
= 8 1264
imp 6542 89
all 6543
imp 6544 89
s 1264
+ 6546 1
= 6547 452
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 6554 89
imp 447 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6541 6560
imp 383 6561
imp 6562 89
imp 6537 6563
imp 6564 89
imp 6565 89
imp 392 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 1289 6571
all 6572
= 51 0
imp 6574 191
= 304 51
imp 6576 89
all 6577
imp 6578 89
= 217 355
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 1296 6584
imp 6585 89
imp 6586 89
imp 831 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6579 6592
imp 303 6593
imp 6594 89
imp 6575 6595
imp 6596 89
imp 6597 89
imp 1647 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
ind 1289
imp 6574 297
= 217 1307
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 1296 6610
imp 6611 89
imp 6612 89
imp 720 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6579 6618
imp 1253 6619
imp 6620 89
imp 6605 6621
imp 6622 89
imp 6623 89
imp 1297 6624
imp 6625 89
spec 6601 0 1923
spec 378 1 1923
spec 377 51 6628
mp 1253 6629 1923
mp 6626 6627 6630
intro 6631
mp 6603 6604 6632
= 256 0
imp 6634 191
= 304 1264
imp 6636 89
all 6637
imp 6638 89
= 8 756
imp 6640 89
all 6641
imp 6642 89
s 756
+ 6644 1
= 6645 253
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 89
imp 1394 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6639 6658
imp 495 6659
imp 6660 89
imp 6635 6661
imp 6662 89
imp 6663 89
imp 1713 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
= 304 329
imp 6670 89
all 6671
imp 6672 89
= 168 0
imp 6674 191
= 8 420
imp 6676 89
all 6677
imp 6678 89
+ 756 1
= 6680 253
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
imp 6687 89
imp 1394 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6673 6693
imp 495 6694
imp 6695 89
imp 6675 6696
imp 6697 89
imp 6698 89
imp 1713 6699
imp 6700 89
imp 6701 6693
imp 6673 6702
imp 495 6703
imp 6385 6377
imp 387 6705
imp 1500 6706
all 6707
spec 478 17 1923
spec 6708 6 6709
spec 6704 1 6710
mp 383 6711 1923
spec 483 5 1923
mp 1259 6712 6713
mp 1286 6714 1923
= 1264 0
imp 6716 191
= 304 756
imp 6718 89
all 6719
imp 6720 89
= 8 3968
imp 6722 89
all 6723
imp 6724 89
s 3968
+ 6726 1
= 6727 691
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
imp 6734 89
imp 1765 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6721 6740
imp 1500 6741
imp 6742 89
imp 6717 6743
imp 6744 89
imp 6745 89
imp 1751 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 503 1254
imp 6634 1254
imp 3967 4011
imp 6754 89
imp 6755 89
imp 232 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 6653
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6639 6769
imp 495 6770
imp 6771 89
imp 6753 6772
imp 6773 89
imp 6774 89
imp 6752 6775
imp 6776 89
spec 6749 6 1923
imp 1505 6674
imp 191 6674
= 169 691
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 204 6785
imp 6786 89
imp 6787 89
imp 4138 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 308 6793
imp 1500 6794
imp 6795 89
imp 6780 6796
imp 6797 89
imp 6798 89
imp 6779 6799
imp 6800 89
+ 452 1
= 6802 1264
imp 6803 89
all 6804
imp 6805 89
* 17 252
+ 6807 1
= 6808 5
imp 6809 89
all 6810
imp 6811 89
= 8 6807
imp 6813 89
all 6814
imp 6815 89
= 452 1
imp 6816 6817
imp 6812 6818
spec 214 798 1923
spec 6819 256 6820
= 6645 5
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6826 6643
spec 490 256 1923
spec 6827 798 6828
mp 6552 6829 1923
mp 6806 6821 6830
mp 1269 6831 1923
imp 752 416
all 6833
all 6834
= 6286 758
imp 6836 89
all 6837
imp 6838 89
+ 763 6284
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
imp 6835 6848
imp 6849 89
imp 6850 89
imp 232 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6764 6801
imp 1500 6860
imp 2435 3079
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 308 6866
imp 1798 6867
imp 6868 89
imp 855 6869
imp 6870 89
imp 6871 89
imp 2421 6872
imp 6873 89
imp 1765 6874
imp 1798 6875
all 6876
spec 880 112 1923
spec 6877 6 6878
spec 6861 798 6879
mp 495 6880 1923
= 6314 3970
imp 6882 89
all 6883
imp 6884 89
+ 3975 6312
= 17 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6885 6891
imp 6892 89
imp 6893 89
imp 3967 6894
imp 6895 89
imp 6896 89
imp 232 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 558 6905
= 4662 758
imp 6907 89
all 6908
imp 6909 89
+ 763 4289
= 17 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
imp 6918 89
imp 6095 6919
imp 6920 89
imp 6921 89
imp 232 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 1765 6930
all 6931
spec 1248 112 1923
spec 6932 5 6933
spec 6906 1 6934
mp 447 6935 1923
mp 6859 6881 6936
subst 6801 798 256 6832 6937
mp 6777 6778 6938
intro 6939
mp 6751 1923 6940
intro 6941
imp 6634 393
imp 558 6653
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6639 6948
imp 495 6949
imp 6950 89
imp 6943 6951
imp 6952 89
imp 6953 89
imp 504 6954
imp 6955 89
spec 6749 5 1923
imp 6716 505
imp 1552 6735
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6721 6963
imp 1500 6964
imp 6965 89
imp 6958 6966
imp 6967 89
imp 6968 89
imp 1506 6969
imp 6970 89
imp 6649 6971
imp 6643 6972
imp 558 6973
imp 6721 6974
imp 1500 6975
= 304 3968
imp 6977 89
all 6978
imp 6979 89
= 756 0
imp 6981 393
= 8 4111
imp 6983 89
all 6984
imp 6985 89
s 4111
+ 6987 1
= 6988 310
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 89
imp 2435 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6980 7001
imp 1798 7002
imp 7003 89
imp 6982 7004
imp 7005 89
imp 7006 89
imp 2421 7007
imp 7008 89
imp 6731 7009
imp 6725 7010
imp 1765 7011
imp 6980 7012
imp 1798 7013
all 7014
= 330 310
imp 7016 89
all 7017
imp 7018 89
= 563 401
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 562 7024
imp 7025 89
imp 7026 89
imp 2480 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 499 7032
imp 1867 7033
imp 7034 89
imp 506 7035
imp 7036 89
imp 7037 89
imp 2465 7038
imp 7039 89
imp 7019 7040
imp 451 7041
imp 1829 7042
imp 499 7043
imp 1867 7044
all 7045
all 7046
spec 592 112 1923
spec 7047 256 7048
spec 7015 5 7049
spec 6976 1 7050
mp 495 7051 1923
spec 483 168 1923
mp 6639 7052 7053
mp 447 7054 1923
= 330 1264
imp 7056 89
all 7057
imp 7058 89
= 25 420
imp 7060 89
all 7061
imp 7062 89
imp 1586 108
imp 7063 7064
spec 124 168 2819
spec 7065 256 7066
mp 1263 7067 1923
spec 102 168 1923
mp 7059 7068 7069
mp 6545 7055 7070
mp 6551 7071 1923
mp 6956 6957 7072
intro 7073
mp 6751 1923 7074
intro 7075
mp 6552 6942 7076
intro 7077
dne 7078
intro 7079
mp 1269 1923 1923
intro 7081
intro 7082
mp 1271 1923 7083
intro 7084
dne 7085
mp 1269 7080 7086
intro 7087
mp 1263 1923 1923
intro 7089
intro 7090
mp 1271 1923 7091
intro 7092
dne 7093
mp 1263 7088 7094
intro 7095
mp 1272 1923 1923
intro 7097
intro 7098
mp 1274 1923 7099
intro 7100
dne 7101
mp 1272 7096 7102
intro 7103
mp 447 1923 1923
intro 7105
intro 7106
mp 1274 1923 7107
intro 7108
dne 7109
mp 447 7104 7110
intro 7111
mp 1275 7112 1923
mp 6751 1923 7113
intro 7114
gen 7115
mp 1277 6715 7116
intro 7117
dne 7118
mp 6669 1923 7119
intro 7120
gen 7121
mp 1288 1923 7122
intro 7123
dne 7124
intro 7125
gen 7126
mp 6573 6633 7127
intro 7128
gen 7129
mp 1292 6534 7130
intro 7131
* 127 395
s 7133
+ 7134 1
= 7135 3970
imp 7136 89
all 7137
imp 7138 89
+ 3975 7133
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
imp 7147 89
imp 3998 7148
imp 7149 89
imp 7150 89
imp 232 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
* 252 309
s 7160
+ 7161 1
= 7162 4113
imp 7163 89
all 7164
imp 7165 89
+ 4118 7160
= 17 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7166 7172
imp 7173 89
imp 7174 89
imp 4196 7175
imp 7176 89
imp 7177 89
imp 232 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
= 7 958
imp 7187 89
all 7188
imp 7189 89
* 1 958
+ 7191 5
= 395 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 251
imp 4107 7200
all 7201
all 7202
imp 7203 89
imp 7174 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 1084 251
imp 4224 7212
all 7213
all 7214
imp 7215 89
imp 4243 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
* 17 127
= 511 1154
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 1152 7230
imp 7231 89
imp 7232 251
imp 399 7233
all 7234
all 7235
imp 7236 89
imp 435 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
all 7245
all 7246
spec 1177 5 1923
spec 7247 1 7248
spec 1175 329 7249
spec 7224 7225 7250
* 395 400
s 7252
+ 7253 1
= 7254 4230
imp 7255 89
all 7256
imp 7257 89
+ 4235 7252
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 4227 7267
imp 7268 89
imp 7269 89
imp 232 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 4732 1815
all 7279
all 7280
* 309 511
s 7282
+ 7283 1
= 7284 4738
imp 7285 89
all 7286
imp 7287 89
+ 4743 7282
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 89
imp 7281 7297
imp 7298 89
imp 7299 89
imp 232 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 112 225
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 223 7313
imp 7314 89
= 252 244
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 242 7320
imp 7321 89
= 252 1517
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 1516 7327
imp 7328 89
imp 7322 7329
imp 4224 7330
all 7331
all 7332
= 112 7259
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7258 7338
imp 7339 89
imp 7340 89
imp 7333 7341
imp 7342 89
imp 7343 89
imp 7315 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
spec 7306 5 1923
spec 7347 1 1923
* 51 112
s 7352
= 217 7353
imp 7354 89
all 7355
imp 7356 89
* 1 7353
+ 7358 51
= 127 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7357 7364
imp 7365 89
= 304 748
imp 7367 89
all 7368
imp 7369 89
= 304 2031
imp 7371 89
all 7372
imp 7373 89
* 51 127
s 7375
= 7 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 5
= 252 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
* 51 17
s 7390
= 7 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 5
= 112 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
imp 7389 7404
imp 7374 7405
spec 7202 0 1923
spec 7406 51 7407
spec 483 252 1923
mp 7370 7408 7409
mp 7366 7410 1923
mp 232 1923 7411
= 5 309
imp 7413 89
* 256 252
s 7415
= 514 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 512
= 395 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
+ 256 1
= 7430 2166
imp 7431 89
all 7432
imp 7433 89
= 1265 2573
imp 7435 89
all 7436
imp 7437 89
* 1264 395
s 7439
= 7 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 5
= 309 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
* 1264 127
s 7454
= 7 7455
imp 7456 89
all 7457
imp 7458 89
* 1 7455
+ 7460 5
= 252 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7459 7466
imp 7467 89
imp 7453 7468
imp 7438 7469
* 1 400
imp 1161 7199
imp 4732 7472
all 7473
spec 7474 6 1923
spec 7470 7471 7475
= 330 5
imp 7477 89
all 7478
imp 7479 89
= 1265 6
imp 7481 89
all 7482
imp 7483 89
imp 7480 7484
spec 175 6 1923
spec 7485 309 7486
mp 1445 7487 1923
mp 7434 7476 7488
= 330 511
imp 7490 89
all 7491
imp 7492 89
* 329 395
s 7494
= 7 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 5
= 309 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
= 1512 7440
imp 7509 89
all 7510
imp 7511 89
+ 7445 1510
= 309 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7508 7520
imp 7493 7521
* 256 309
s 7523
= 1802 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 1800
= 400 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 1161 7537
imp 2881 7538
all 7539
spec 7540 5 1923
spec 7522 1 7541
mp 1445 7542 1923
all 7474
imp 4777 1194
all 7545
all 7546
= 330 2573
imp 7548 89
all 7549
imp 7550 89
imp 683 7508
imp 7551 7552
imp 7547 7553
s 1868
= 169 7555
imp 7556 89
all 7557
imp 7558 89
* 168 511
s 7560
= 7 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 5
= 1509 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
imp 7574 1161
imp 7559 7575
all 7576
all 7577
imp 7199 1161
imp 4732 7579
imp 7578 7580
all 7581
* 168 1509
s 7583
= 7 7584
imp 7585 89
all 7586
imp 7587 89
* 1 7584
+ 7589 5
= 1799 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7588 7595
imp 7596 89
imp 7597 1193
imp 1069 7598
all 7599
all 7600
imp 1084 1193
imp 1201 7602
imp 7601 7603
all 7604
all 7605
* 168 1799
s 7607
= 7 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 5
= 1868 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
= 1509 1077
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 1075 7626
imp 7627 89
imp 7621 7628
imp 1069 7629
all 7630
all 7631
= 400 1125
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 1123 7637
imp 7638 89
imp 7639 7574
imp 1201 7640
imp 7632 7641
all 7642
all 7643
all 7644
* 168 1868
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 2011 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
imp 7660 1084
imp 1069 7661
all 7662
all 7663
imp 1208 7597
imp 1201 7665
imp 7664 7666
all 7667
all 7668
all 7669
all 7670
= 2131 1186
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 1184 7676
imp 7677 89
imp 7678 1084
imp 1069 7679
all 7680
all 7681
= 1868 1077
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 1075 7687
imp 7688 89
imp 1208 7689
imp 1201 7690
imp 7682 7691
all 7692
all 7693
all 7694
all 7695
all 7696
spec 1217 252 1923
spec 7697 127 7698
spec 7671 112 7699
spec 7645 17 7700
spec 7606 2031 7701
spec 7582 5 7702
spec 7554 1 7703
mp 7544 7704 1923
mp 4107 7705 1923
mp 251 7706 1923
mp 7199 7543 7707
mp 7429 7489 7708
intro 7709
= 25 400
imp 7711 89
all 7712
imp 7713 89
imp 4061 89
imp 7715 7480
imp 121 7716
spec 210 5 1923
spec 7717 309 7718
= 330 6
imp 7720 89
all 7721
imp 7722 89
imp 7723 121
spec 896 5 1923
spec 7724 309 7725
mp 4107 7726 1923
mp 7714 7719 7727
mp 7414 7728 1923
mp 1445 7710 7729
mp 526 1923 7730
intro 7731
* 17 1509
s 7733
+ 7734 1
* 6535 127
s 7736
= 7735 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 7733
= 252 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
subst 3002 5 309 1923 3014
* 4781 127
s 7752
= 1512 7753
imp 7754 89
all 7755
imp 7756 89
* 1 7753
+ 7758 1510
= 252 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
* 2166 112
s 7767
= 7 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 5
= 127 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
= 2063 7768
imp 7782 89
all 7783
imp 7784 89
+ 7773 309
= 127 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
* 2573 127
s 7794
= 2167 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 400
= 252 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
= 7 7795
imp 7809 89
all 7810
imp 7811 89
+ 7800 5
= 252 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7812 7818
imp 7819 89
= 309 1
imp 7820 7821
imp 7808 7822
* 4728 252
s 7824
= 169 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 17
= 395 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
= 7 7825
imp 7839 89
all 7840
imp 7841 89
+ 7830 5
= 395 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 104
imp 7838 7851
all 7852
= 169 7495
imp 7854 89
all 7855
imp 7856 89
+ 7500 17
= 309 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7508 104
imp 7865 7866
all 7867
all 7868
= 400 664
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 662 7874
imp 7875 89
= 400 676
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 675 7881
imp 7882 89
imp 7883 104
imp 7876 7884
all 7885
all 7886
all 7887
spec 689 112 1923
spec 7888 17 7889
spec 7869 309 7890
spec 7853 395 7891
spec 7823 1 7892
* 2166 252
s 7894
= 2063 7895
imp 7896 89
all 7897
imp 7898 89
* 1 7895
+ 7900 309
= 395 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
= 2167 2166
imp 7909 89
all 7910
imp 7911 89
= 2574 2573
imp 7913 89
all 7914
imp 7915 89
* 2573 395
s 7917
= 7 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 5
= 309 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
imp 7931 7820
imp 7916 7932
spec 7474 309 1923
spec 7933 395 7934
spec 92 2031 1923
mp 7912 7935 7936
mp 7908 7937 1923
mp 7793 7893 7938
= 169 1002
imp 7940 89
all 7941
imp 7942 89
* 1 1002
+ 7944 17
= 252 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
subst 7952 5 309 1923 1923
mp 7781 7939 7953
subst 7766 395 1 7954 1923
subst 7750 309 5 7751 7955
mp 526 1923 7956
intro 7957
mp 7414 7732 7958
intro 7959
dne 7960
intro 7961
intro 7962
gen 7963
gen 7964
mp 4196 1923 7965
mp 7174 7966 1923
intro 7967
mp 7177 7412 7968
intro 7969
mp 7180 7351 7970
intro 7971
mp 7349 7350 7972
intro 7973
intro 7974
mp 7203 1923 1923
intro 7976
intro 7977
mp 7205 1923 7978
intro 7979
dne 7980
mp 7203 7975 7981
intro 7982
mp 7174 1923 1923
intro 7984
intro 7985
mp 7205 1923 7986
intro 7987
dne 7988
mp 7174 7983 7989
intro 7990
mp 7206 7991 1923
mp 7308 1923 7992
intro 7993
gen 7994
mp 7208 1923 7995
intro 7996
dne 7997
mp 7278 1923 7998
intro 7999
gen 8000
mp 7211 7251 8001
intro 8002
dne 8003
intro 8004
mp 435 1923 1923
intro 8006
intro 8007
mp 821 1923 8008
intro 8009
dne 8010
mp 435 8005 8011
intro 8012
mp 820 1923 1923
intro 8014
intro 8015
mp 821 1923 8016
intro 8017
dne 8018
mp 820 8013 8019
intro 8020
mp 822 1923 1923
intro 8022
intro 8023
mp 824 1923 8024
intro 8025
dne 8026
mp 822 8021 8027
intro 8028
mp 232 1923 1923
intro 8030
intro 8031
mp 824 1923 8032
intro 8033
dne 8034
mp 232 8029 8035
intro 8036
mp 825 8037 1923
mp 7186 1923 8038
intro 8039
gen 8040
mp 827 1923 8041
intro 8042
dne 8043
mp 7159 1923 8044
intro 8045
gen 8046
mp 830 1923 8047
intro 8048
dne 8049
intro 8050
gen 8051
gen 8052
gen 8053
mp 1249 7132 8054
intro 8055
* 329 309
s 8057
= 7 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 5
= 400 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
imp 8071 89
all 8072
imp 1193 89
all 8074
imp 8075 89
= 1509 244
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 242 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
all 8086
spec 746 395 1923
spec 8087 252 8088
spec 8076 5 8089
= 169 8058
imp 8091 89
all 8092
imp 8093 89
+ 8063 17
= 400 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
* 420 400
s 8103
= 7 8104
imp 8105 89
all 8106
imp 8107 89
* 1 8104
+ 8109 5
= 511 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8108 8115
imp 8116 89
= 169 961
imp 8118 89
all 8119
imp 8120 89
* 1 961
+ 8122 17
= 395 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
= 7 961
imp 8131 89
all 8132
imp 8133 89
+ 8122 5
= 395 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
* 420 395
s 8143
= 169 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 17
= 309 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
= 7 8144
imp 8158 89
all 8159
imp 8160 89
+ 8149 5
= 309 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 104
imp 8157 8170
* 531 309
s 8172
= 169 8173
imp 8174 89
all 8175
imp 8176 89
* 1 8173
+ 8178 17
= 400 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8177 8184
imp 8185 89
= 7 8173
imp 8187 89
all 8188
imp 8189 89
+ 8178 5
= 400 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8190 8196
imp 8197 89
imp 8198 104
imp 8186 8199
all 8200
* 329 400
s 8202
= 169 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 17
= 511 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 7 8203
imp 8217 89
all 8218
imp 8219 89
+ 8208 5
= 511 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8228 104
imp 8216 8229
all 8230
all 8231
= 1509 664
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 662 8237
imp 8238 89
= 1509 676
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 675 8244
imp 8245 89
imp 8246 104
imp 8239 8247
all 8248
all 8249
all 8250
spec 689 252 1923
spec 8251 127 8252
spec 8232 17 8253
spec 8201 1 8254
spec 8171 5 8255
= 330 127
imp 8257 89
all 8258
imp 8259 89
= 563 252
imp 8261 89
all 8262
imp 8263 89
imp 8117 8169
imp 8264 8265
imp 399 7575
all 8267
spec 8268 17 1923
spec 8266 1 8269
mp 8260 8270 1923
mp 8071 8271 1923
mp 8142 8256 8272
mp 8130 8273 1923
subst 8117 1 5 8274 1923
mp 8102 1923 8275
intro 8276
gen 8277
mp 8073 8090 8278
intro 8279
dne 8280
intro 8281
intro 8282
intro 8283
gen 8284
gen 8285
gen 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 1218 8056 8291
intro 8292
imp 562 908
imp 308 8294
all 8295
+ 252 17
+ 8297 1
= 8298 5
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8296 8303
imp 8304 89
imp 8305 89
imp 308 8306
imp 8307 89
imp 8308 89
all 8309
+ 395 112
+ 8311 1
= 8312 5
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 911 8317
imp 8318 89
imp 8319 89
imp 308 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
spec 921 113 1923
spec 8325 5 8326
imp 1193 251
imp 510 8328
all 8329
all 8330
imp 8331 89
imp 1362 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 1161 1132
imp 399 8341
all 8342
all 8343
imp 8344 89
all 8345
imp 1556 908
imp 308 8347
all 8348
imp 1193 1132
imp 510 8350
all 8351
all 8352
imp 8353 89
all 8354
imp 8355 89
imp 2816 8356
imp 8349 8357
imp 308 8358
imp 7574 1132
imp 1069 8360
all 8361
all 8362
imp 8363 89
all 8364
imp 8365 89
imp 2796 8366
imp 911 8367
imp 308 8368
all 8369
= 1799 1077
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 1075 8375
imp 8376 89
imp 8377 1132
imp 1069 8378
all 8379
all 8380
imp 8381 89
all 8382
imp 8383 89
imp 4356 8384
imp 911 8385
imp 308 8386
all 8387
all 8388
spec 1145 127 1923
spec 8389 112 8390
spec 8370 17 8391
spec 8359 1 8392
mp 308 8393 1923
mp 8296 8394 1923
= 1501 8297
imp 8396 89
all 8397
imp 8398 89
= 1787 8311
imp 8400 89
all 8401
imp 8402 89
imp 8316 2816
imp 8403 8404
= 1858 17
imp 8406 89
all 8407
imp 8408 89
imp 108 2796
imp 8409 8410
all 8411
spec 125 127 1923
spec 8412 5807 8413
spec 8405 1 8414
= 5807 5807
spec 8397 5 1923
refl 5807
law 8418
mp 8416 8417 8419
intro 8420
mp 8399 8415 8421
mp 8302 8422 1923
mp 1939 8395 8423
imp 7574 251
imp 1445 8425
all 8426
all 8427
imp 8428 89
imp 3787 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
* 531 112
s 8438
= 563 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 127
= 5 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
= 127 7192
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 7190 8457
imp 8458 89
= 112 7192
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 7190 8464
imp 8465 89
imp 8459 8466
imp 510 8467
all 8468
all 8469
imp 8470 89
imp 8452 8471
imp 8472 89
imp 8473 89
all 8474
imp 1556 993
imp 308 8476
all 8477
imp 1833 1055
imp 308 8479
all 8480
* 748 127
s 8482
= 169 8483
imp 8484 89
all 8485
imp 8486 89
* 1 8483
+ 8488 17
= 5 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8487 8494
imp 8495 89
= 252 1077
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 1075 8501
imp 8502 89
imp 8503 1091
imp 1445 8504
all 8505
all 8506
imp 8507 89
imp 8496 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 451 8513
imp 8481 8514
imp 499 8515
imp 451 949
imp 308 8517
all 8518
= 5 8123
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8121 8524
imp 8525 89
= 395 1154
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 1152 8531
imp 8532 89
= 112 1154
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 1152 8538
imp 8539 89
imp 8533 8540
imp 1069 8541
all 8542
all 8543
imp 8544 89
imp 8526 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 562 8550
imp 8519 8551
imp 945 8552
all 8553
spec 1107 1 1923
spec 1106 5 8555
spec 8554 112 8556
spec 8516 17 8557
mp 387 8558 1923
mp 8478 8559 1923
= 8312 17
imp 8561 89
all 8562
imp 8563 89
= 113 8311
imp 8565 89
all 8566
imp 8567 89
+ 309 127
= 128 8569
imp 8570 89
all 8571
imp 8572 89
+ 8569 1
= 8574 5
imp 8575 89
all 8576
imp 8577 89
imp 8578 1117
imp 8573 8579
spec 1942 8297 1943
spec 8580 5 8581
+ 17 252
= 8583 8297
spec 8566 252 1923
spec 5755 252 5756
mp 8584 8585 8586
intro 8587
mp 8568 8582 8588
mp 8564 8589 1923
mp 117 8560 8590
= 1834 2033
imp 8592 89
all 8593
imp 8594 89
+ 2038 395
= 17 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
imp 7597 251
imp 2010 8604
all 8605
all 8606
imp 8607 89
imp 8603 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
spec 8614 1 1923
imp 1193 8466
imp 510 8618
all 8619
all 8620
imp 8621 89
imp 8452 8622
imp 8623 89
spec 8432 17 1923
mp 8452 1923 1923
= 330 400
imp 8627 89
all 8628
imp 8629 89
= 252 7501
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 7499 8635
imp 8636 89
= 127 7501
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 7499 8642
imp 8643 89
imp 8637 8644
imp 8630 8645
= 252 1154
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 1152 8651
imp 8652 89
imp 8533 8653
imp 2010 8654
all 8655
spec 8656 5 1923
spec 8646 1 8657
mp 510 8658 1923
* 329 511
s 8660
= 7 8661
imp 8662 89
all 8663
imp 8664 89
* 1 8661
+ 8666 5
= 1509 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8665 8672
imp 8673 89
imp 8674 8637
imp 8630 8675
imp 7597 8533
imp 2010 8677
all 8678
spec 8679 5 1923
spec 8676 1 8680
mp 510 8681 1923
mp 1193 8682 1923
mp 8459 8659 8683
intro 8684
intro 8685
gen 8686
gen 8687
mp 8621 8626 8688
intro 8689
mp 8624 8625 8690
intro 8691
mp 8434 8617 8692
intro 8693
intro 8694
mp 8470 1923 1923
intro 8696
intro 8697
mp 8472 1923 8698
intro 8699
dne 8700
mp 8470 8695 8701
intro 8702
intro 8626
intro 8704
mp 8472 1923 8705
intro 8706
dne 8707
mp 8452 8703 8708
intro 8709
mp 8473 8710 1923
mp 8616 1923 8711
intro 8712
gen 8713
mp 8475 8591 8714
intro 8715
dne 8716
mp 8437 1923 8717
intro 8718
gen 8719
mp 8346 8424 8720
intro 8721
dne 8722
intro 8723
mp 8302 1923 1923
intro 8725
intro 8726
mp 8304 1923 8727
intro 8728
dne 8729
mp 8302 8724 8730
intro 8731
mp 8296 1923 1923
intro 8733
intro 8734
mp 8304 1923 8735
intro 8736
dne 8737
mp 8296 8732 8738
intro 8739
mp 8305 1923 1923
intro 8741
intro 8742
mp 8307 1923 8743
intro 8744
dne 8745
mp 8305 8740 8746
intro 8747
mp 308 1923 1923
intro 8749
intro 8750
mp 8307 1923 8751
intro 8752
dne 8753
mp 308 8748 8754
intro 8755
mp 8308 8756 1923
mp 8340 1923 8757
intro 8758
gen 8759
mp 8310 8327 8760
intro 8761
dne 8762
gen 8763
gen 8764
gen 8765
gen 8766
mp 1178 8293 8767
intro 8768
= 169 127
imp 8770 89
all 8771
imp 8772 89
imp 1161 8466
imp 8773 8774
all 8775
all 8776
imp 8777 89
all 8778
imp 8779 89
imp 451 8780
all 8781
= 25 17
imp 8783 89
all 8784
imp 8785 89
spec 8781 5 1923
spec 92 5 1923
mp 8786 8787 8788
intro 8789
= 169 420
imp 8791 89
all 8792
imp 8793 89
imp 8794 8774
all 8795
all 8796
imp 8797 89
all 8798
imp 8799 89
imp 1000 8800
imp 8781 8801
all 8802
= 2 17
imp 8804 89
all 8805
imp 8806 89
imp 236 1133
all 8808
all 8809
imp 8810 89
all 8811
imp 8812 89
imp 8807 8813
ind 8781
= 0 244
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 242 8820
imp 8821 89
imp 7199 8822
imp 236 8823
all 8824
all 8825
spec 8811 0 1923
= 169 17
imp 8828 89
all 8829
imp 8830 89
spec 181 5 1923
= 330 0
imp 8833 89
all 8834
imp 8835 89
imp 97 7480
imp 8836 8837
= 563 17
imp 8839 89
all 8840
imp 8841 89
imp 108 1586
imp 8842 8843
all 8844
spec 125 6 1923
spec 8845 0 8846
spec 8838 5 8847
mp 236 8848 1923
spec 97 5 1923
mp 8807 8849 8850
mp 8831 8832 8851
intro 8852
dne 8853
intro 8854
intro 8855
gen 8856
gen 8857
mp 8826 8827 8858
intro 8859
intro 8860
mp 8814 8815 8861
mp 451 1923 1923
= 169 531
imp 8864 89
all 8865
imp 8866 89
imp 1193 1091
imp 8867 8868
all 8869
all 8870
imp 8871 89
all 8872
imp 8873 89
imp 7508 89
all 8875
imp 1161 89
all 8877
imp 8878 89
= 511 244
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 242 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
all 8889
spec 746 252 1923
spec 8890 127 8891
spec 8879 5 8892
imp 7574 8540
imp 752 8894
all 8895
all 8896
imp 8897 89
all 8898
imp 8899 89
* 420 252
s 8901
= 169 8902
imp 8903 89
all 8904
imp 8905 89
* 1 8902
+ 8907 17
= 5 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8906 8913
imp 8914 89
imp 8653 8540
imp 399 8916
all 8917
all 8918
imp 8919 89
imp 8915 8920
imp 8921 89
imp 8922 89
all 8923
= 59 395
imp 8925 89
all 8926
imp 8927 89
imp 1556 8928
imp 308 8929
all 8930
* 531 395
s 8932
= 169 8933
imp 8934 89
all 8935
imp 8936 89
* 1 8933
+ 8938 17
= 5 8939
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8937 8944
imp 8945 89
= 395 1186
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 1184 8951
imp 8952 89
= 112 1186
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 1184 8958
imp 8959 89
imp 8953 8960
imp 510 8961
all 8962
all 8963
imp 8964 89
imp 8946 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 1556 8970
imp 8931 8971
imp 1487 8972
= 59 309
imp 8974 89
all 8975
imp 8976 89
imp 451 8977
imp 308 8978
all 8979
= 5 8095
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8094 8985
imp 8986 89
= 309 7567
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 7565 8992
imp 8993 89
= 112 7567
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 7565 8999
imp 9000 89
imp 8994 9001
imp 1069 9002
all 9003
all 9004
imp 9005 89
imp 8987 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 1833 9011
imp 8980 9012
imp 2006 9013
all 9014
= 400 1077
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 1075 9020
imp 9021 89
imp 9022 1091
imp 1069 9023
all 9024
all 9025
imp 9026 89
imp 1065 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 451 9032
imp 1058 9033
imp 499 9034
all 9035
all 9036
spec 1107 5 1923
spec 9037 112 9038
spec 9015 17 9039
spec 8973 1 9040
mp 945 9041 1923
imp 2062 8928
imp 308 9043
spec 9044 1 1923
mp 308 9045 1923
= 128 395
imp 9047 89
all 9048
imp 9049 89
imp 1939 108
imp 2928 9051
spec 124 112 2819
spec 9052 252 9053
mp 562 9054 1923
mp 9050 9055 1923
mp 1833 9046 9056
intro 9057
intro 9058
gen 9059
mp 952 9042 9060
= 1858 127
imp 9062 89
all 9063
imp 9064 89
imp 4356 108
imp 7714 9066
spec 124 395 2819
spec 9067 112 9068
* 420 309
s 9070
= 7 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 5
= 400 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
imp 9084 2165
imp 1193 2572
all 9086
= 8 1509
imp 9088 89
all 9089
imp 9090 89
imp 8083 9091
all 9092
all 9093
spec 1112 395 1923
spec 9094 252 9095
spec 9087 17 9096
spec 9085 1 9097
mp 7508 9098 1923
mp 2062 9069 9099
mp 9065 9100 1923
mp 562 9061 9101
imp 7597 8960
imp 3964 9103
all 9104
all 9105
imp 9106 89
all 9107
imp 9108 89
spec 9107 1 1923
= 5 252
imp 9111 89
= 330 309
imp 9113 89
all 9114
imp 9115 89
= 395 8221
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 8220 9121
imp 9122 89
= 127 8221
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 8220 9128
imp 9129 89
imp 9123 9130
imp 9116 9131
= 252 7567
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 7565 9137
imp 9138 89
imp 8994 9139
imp 1445 9140
all 9141
spec 9142 5 1923
spec 9132 1 9143
mp 399 9144 1923
* 329 1509
s 9146
= 7 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 5
= 1799 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
imp 9160 9123
imp 9116 9161
imp 7621 8994
imp 1445 9163
all 9164
spec 9165 5 1923
spec 9162 1 9166
mp 399 9167 1923
mp 7574 9168 1923
mp 8653 9145 9169
intro 9170
spec 7717 252 7718
spec 7724 252 7725
mp 752 9173 1923
mp 2812 9172 9174
mp 9112 9175 1923
mp 399 9171 9176
mp 8540 1923 9177
intro 9178
* 6 400
s 9180
= 169 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 17
= 127 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
subst 3002 5 252 1923 3014
* 748 511
s 9196
= 7 9197
imp 9198 89
all 9199
imp 9200 89
* 1 9197
+ 9202 5
= 1509 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9201 9208
imp 9209 89
* 2031 400
s 9211
= 7 9212
imp 9213 89
all 9214
imp 9215 89
* 1 9212
+ 9217 5
= 127 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9216 9223
imp 9224 89
= 563 9197
imp 9226 89
all 9227
imp 9228 89
+ 9202 127
= 1509 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9229 9235
imp 9236 89
* 2031 1509
s 9238
= 1557 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 252
= 1799 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
= 7 9239
imp 9253 89
all 9254
imp 9255 89
+ 9244 5
= 1799 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9256 9262
imp 9263 89
imp 9264 4312
imp 9252 9265
* 2166 1799
s 9267
= 169 9268
imp 9269 89
all 9270
imp 9271 89
* 1 9268
+ 9273 17
= 1868 9274
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 9272 9279
imp 9280 89
= 7 9268
imp 9282 89
all 9283
imp 9284 89
+ 9273 5
= 1868 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9285 9291
imp 9292 89
imp 9293 104
imp 9281 9294
all 9295
* 329 1868
s 9297
= 169 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 17
= 2011 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
= 7 9298
imp 9312 89
all 9313
imp 9314 89
+ 9303 5
= 2011 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
imp 9323 104
imp 9311 9324
all 9325
all 9326
= 2131 664
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 662 9332
imp 9333 89
= 2131 676
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 675 9339
imp 9340 89
imp 9341 104
imp 9334 9342
all 9343
all 9344
all 9345
spec 689 511 1923
spec 9346 400 9347
spec 9327 252 9348
spec 9296 112 9349
spec 9266 1 9350
mp 9237 9351 1923
mp 9210 9352 1923
subst 9225 112 1 9353 1923
intro 9354
* 6 1509
s 9356
= 169 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 17
= 1799 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
= 1 395
refl 252
law 9372
subst 9371 252 5 9195 9373
subst 9370 5 252 9374 1923
mp 9210 9355 9375
subst 9194 252 5 9195 9376
mp 8540 1923 9377
intro 9378
mp 9112 9179 9379
intro 9380
dne 9381
intro 9382
intro 9383
gen 9384
gen 9385
mp 8897 9110 9386
intro 9387
intro 9388
mp 8919 1923 1923
intro 9390
intro 9391
mp 8921 1923 9392
intro 9393
dne 9394
mp 8919 9389 9395
intro 9396
mp 8915 1923 1923
intro 9398
intro 9399
mp 8921 1923 9400
intro 9401
dne 9402
mp 8915 9397 9403
intro 9404
mp 8922 9405 1923
mp 9109 1923 9406
intro 9407
gen 9408
mp 8924 9102 9409
intro 9410
dne 9411
mp 8900 1923 9412
intro 9413
gen 9414
mp 8876 8893 9415
intro 9416
dne 9417
mp 8874 1923 9418
intro 9419
gen 9420
mp 8779 8863 9421
intro 9422
dne 9423
intro 9424
= 25 168
imp 9426 89
all 9427
imp 9428 89
imp 186 108
imp 9429 9430
spec 124 193 2819
spec 9431 17 9432
spec 102 1 1923
mp 102 9433 9434
mp 1000 9435 1923
mp 451 9425 9436
intro 9437
intro 9438
gen 9439
mp 8803 8862 9440
mp 8782 8790 9441
intro 9442
intro 9443
intro 9444
gen 9445
gen 9446
gen 9447
gen 9448
mp 1146 8769 9449
intro 9450
mp 248 1923 1923
intro 9452
intro 9453
mp 250 1923 9454
intro 9455
dne 9456
+ 5 243
= 9458 127
spec 2926 243 1923
* 5 658
+ 17 9461
= 9462 1
= 1 252
refl 127
law 9465
subst 9464 127 244 1923 9466
= 25 42
spec 15 5 1923
spec 9468 243 9469
subst 9463 244 127 9467 9470
mp 9459 9460 9471
intro 9472
mp 2928 1923 9473
intro 9474
gen 9475
mp 247 9457 9476
intro 9477
dne 9478
intro 9479
gen 9480
gen 9481
gen 9482
gen 9483
mp 1113 9451 9484
intro 9485
* 6 252
s 9487
* 9488 1
* 8902 17
s 9490
= 9489 9491
imp 9492 89
all 9493
imp 9494 89
imp 6420 9495
all 9496
imp 9497 89
all 9498
imp 204 949
imp 308 9500
all 9501
* 6 395
s 9503
* 9504 1
* 7495 17
s 9506
= 9505 9507
imp 9508 89
all 9509
imp 9510 89
imp 1000 9511
all 9512
imp 9513 89
all 9514
imp 9515 89
imp 9502 9516
imp 945 9517
spec 1017 17 1923
spec 9518 5 9519
mp 499 9520 1923
mp 1058 9521 1923
= 330 8902
imp 9523 89
all 9524
imp 9525 89
+ 8907 112
= 5 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9526 9532
imp 9533 89
imp 1161 8540
imp 399 9535
all 9536
all 9537
imp 9538 89
imp 9534 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
* 658 5
s 9545
* 657 252
+ 9547 17
* 9546 9548
+ 252 9549
= 9550 664
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 662 9555
imp 9556 89
* 8933 112
s 9558
* 8932 309
+ 9560 127
* 9559 9561
+ 309 9562
= 9563 1077
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 1075 9568
imp 9569 89
imp 1084 9570
imp 1069 9571
all 9572
all 9573
imp 9574 89
imp 9557 9575
imp 9576 89
s 643
* 237 127
+ 9579 5
* 9578 9580
+ 127 9581
spec 9542 9582 1923
= 25 657
imp 9584 89
all 9585
imp 9586 89
imp 121 7723
spec 175 5 1923
spec 9588 237 9589
= 128 657
imp 9591 89
all 9592
imp 9593 89
= 113 252
imp 9595 89
all 9596
imp 9597 89
imp 1939 121
imp 9598 9599
spec 3174 112 3175
spec 9600 237 9601
mp 2712 9602 1923
+ 7375 1
= 9604 657
imp 9605 89
all 9606
imp 9607 89
= 128 7375
imp 9609 89
all 9610
imp 9611 89
* 51 252
= 1501 9613
imp 9614 89
all 9615
imp 9616 89
+ 9613 1
= 9618 5
imp 9619 89
all 9620
imp 9621 89
imp 9622 1939
imp 9617 9623
spec 4307 7352 4308
spec 9624 237 9625
= 112 7352
spec 4313 7352 4314
= 1 7375
spec 56 112 1923
refl 7352
law 9631
subst 9629 7352 112 9630 9632
mp 9627 9628 9633
mp 9612 9626 9634
= 304 420
imp 9636 89
all 9637
imp 9638 89
= 9618 421
imp 9640 89
all 9641
imp 9642 89
imp 1939 9643
imp 9639 9644
= 304 531
imp 9646 89
all 9647
imp 9648 89
+ 7390 1
= 9650 532
imp 9651 89
all 9652
imp 9653 89
imp 108 9654
imp 9649 9655
all 9656
= 9650 148
imp 9658 89
all 9659
imp 9660 89
imp 108 9661
imp 499 9662
all 9663
all 9664
spec 157 51 1923
spec 9665 168 9666
spec 9657 112 9667
spec 9645 112 9668
spec 483 17 1923
mp 6673 9669 9670
mp 2871 9671 3441
mp 9608 9635 9672
mp 9594 9603 9673
mp 9587 9590 9674
mp 662 1923 9675
* 1 9580
+ 9677 127
* 9678 238
+ 9679 5
= 9582 9680
spec 9552 9678 1923
s 1032
* 9683 9548
+ 252 9684
* 1 9548
+ 9686 252
* 9687 658
+ 9688 17
= 9685 9689
* 8902 1
s 9691
* 8901 395
+ 9693 5
* 9692 9694
+ 395 9695
* 1 9694
+ 9697 395
* 9698 8902
+ 9699 5
= 9696 9700
all 9701
* 8933 1
s 9703
* 8932 17
+ 9705 5
* 9704 9706
+ 17 9707
* 1 9706
+ 9709 17
* 9710 8933
+ 9711 5
= 9708 9712
all 9713
all 9714
spec 1030 237 1923
spec 9715 127 9716
spec 9702 5 9717
spec 9690 1 9718
mp 9681 9682 9719
intro 9720
mp 9554 9676 9721
intro 9722
mp 9557 1923 9723
* 1071 1
= 9725 9562
imp 9726 89
all 9727
imp 9728 89
* 8058 1
= 9730 5
imp 9731 89
all 9732
imp 9733 89
+ 400 5
= 9735 8095
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 8094 9740
imp 9741 89
imp 9734 9742
imp 8102 9743
+ 9693 112
* 9491 9745
= 169 8104
imp 9747 89
all 9748
imp 9749 89
+ 8109 17
= 511 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
* 8104 1
= 9759 5
imp 9760 89
all 9761
imp 9762 89
+ 511 5
= 9764 9751
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9750 9769
imp 9770 89
imp 9763 9771
imp 9758 9772
all 9773
= 169 8661
imp 9775 89
all 9776
imp 9777 89
+ 8666 17
= 1509 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
* 8661 1
= 9787 5
imp 9788 89
all 9789
imp 9790 89
+ 1509 5
= 9792 9779
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9778 9797
imp 9798 89
imp 9791 9799
imp 9786 9800
all 9801
all 9802
= 1799 664
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 662 9808
imp 9809 89
+ 1799 5
= 9811 664
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 662 9816
imp 9817 89
imp 1036 9818
imp 9810 9819
all 9820
all 9821
all 9822
spec 1050 395 1923
spec 9823 252 9824
spec 9803 5 9825
spec 9774 1 9826
spec 9744 9746 9827
mp 1084 9828 1923
= 9725 9559
imp 9830 89
all 9831
imp 9832 89
* 748 309
s 9834
* 9835 127
s 9836
= 9730 9837
imp 9838 89
all 9839
imp 9840 89
* 9837 5
= 9730 9842
imp 9843 89
all 9844
imp 9845 89
imp 9841 9846
= 9759 17
imp 9848 89
all 9849
imp 9850 89
= 9759 69
imp 9852 89
all 9853
imp 9854 89
imp 9851 9855
all 9856
spec 893 9488 1923
spec 9857 9491 9858
spec 9847 9745 9859
* 6 309
s 9861
* 9862 1
= 9863 9837
imp 9864 89
all 9865
imp 9866 89
imp 3624 9867
spec 9868 5 1923
mp 1069 9869 1923
mp 9833 9860 9870
mp 9729 9829 9871
intro 9872
intro 9873
gen 9874
gen 9875
mp 9574 9724 9876
intro 9877
mp 9577 9583 9878
intro 9879
mp 9544 1923 9880
intro 9881
gen 9882
mp 9499 9522 9883
intro 9884
dne 9885
intro 9886
intro 9887
intro 9888
gen 9889
gen 9890
gen 9891
gen 9892
mp 1108 9486 9893
intro 9894
mp 662 1923 1923
intro 9896
intro 9897
mp 670 1923 9898
intro 9899
dne 9900
mp 662 1923 9901
mp 668 1923 1923
intro 9903
intro 9904
mp 670 1923 9905
intro 9906
dne 9907
+ 395 17
= 9909 9527
imp 9910 89
all 9911
imp 9912 89
= 9691 17
imp 9914 89
all 9915
+ 309 112
+ 8938 127
= 9917 9918
imp 9919 89
all 9920
imp 9921 89
* 8 8902
+ 9923 112
= 9909 9924
spec 9920 8 1923
* 18 8933
+ 9927 127
= 5754 9928
* 5 8902
+ 9930 112
= 1 309
refl 395
law 9933
subst 9932 395 9931 1923 9934
* 17 8933
+ 9936 127
+ 9937 1
= 9938 9928
* 8933 5
= 1 9940
refl 9691
law 9942
subst 9941 9691 17 1923 9943
subst 4474 17 9691 9944 4476
+ 9937 9940
= 9946 1
* 127 252
* 1 9948
* 5 9948
+ 253 112
+ 9950 9951
+ 5 9952
+ 4097 9953
+ 9949 9954
+ 1 9955
= 1 9928
= 9928 1
+ 9950 253
+ 5 9959
+ 4097 9960
+ 9949 9961
+ 1 9962
+ 9963 112
* 252 395
* 5 9965
* 17 9965
+ 9967 6119
+ 17 9968
+ 691 9969
+ 9966 9970
+ 5 9971
+ 9972 127
= 9973 1
+ 9962 112
+ 1 9975
+ 9971 127
+ 5 9977
= 9978 8
= 9977 1
+ 9961 112
+ 9949 9981
+ 9970 127
+ 9966 9983
+ 9966 1
= 9984 9985
= 9983 1
+ 9960 112
+ 4097 9988
+ 9969 127
+ 691 9990
= 9991 4318
= 9990 1
+ 9959 112
+ 5 9994
+ 9968 127
+ 17 9996
= 9997 25
+ 9968 1
+ 6119 1
+ 9967 10000
= 9999 10001
* 395 309
* 112 10003
+ 10004 5
+ 10005 1
+ 10004 8
= 10006 10007
all 10008
spec 23 9950 1923
spec 10009 253 10010
spec 10002 112 10011
refl 9995
law 10013
subst 9998 9994 9952 10012 10014
+ 9969 1
+ 17 9999
= 10016 10017
+ 112 8
= 159 10019
all 10020
spec 23 5 1923
spec 10021 9959 10022
spec 10018 112 10023
subst 9993 9995 9953 10015 10024
refl 9989
law 10026
subst 9992 9988 9953 10025 10027
+ 9970 1
+ 691 10016
= 10029 10030
+ 4279 5
+ 10032 1
+ 4279 8
= 10033 10034
all 10035
spec 23 4097 1923
spec 10036 9960 10037
spec 10031 112 10038
subst 9987 9989 9954 10028 10039
refl 9982
law 10041
subst 9986 9981 9954 10040 10042
+ 9971 1
+ 9966 10029
= 10044 10045
* 17 10003
+ 10047 5
+ 10048 1
+ 10047 8
= 10049 10050
all 10051
spec 23 9949 1923
spec 10052 9961 10053
spec 10046 112 10054
subst 9980 9982 9955 10043 10055
refl 9976
law 10057
subst 9979 9975 9955 10056 10058
+ 9972 1
+ 5 10044
= 10060 10061
spec 23 1 1923
spec 22 9962 10063
spec 10062 112 10064
subst 9974 9976 9956 10059 10065
+ 1 127
= 9928 10067
= 9927 1
+ 9948 252
+ 51 10070
* 13 10071
+ 5 17
+ 9965 395
+ 51 10074
* 10073 10075
= 10076 1
+ 9949 4097
+ 1 10078
+ 10079 9960
+ 9966 691
+ 5 10081
+ 10082 9969
= 10083 1
+ 10078 9960
+ 1 10085
+ 10081 9969
+ 5 10087
= 10088 8
+ 10081 1
+ 9966 4318
= 10090 10091
spec 10052 4097 10053
spec 10092 9960 10093
refl 10086
law 10095
subst 10089 10085 9962 10094 10096
+ 10082 1
+ 5 10090
= 10098 10099
spec 22 10078 10063
spec 10100 9960 10101
subst 10084 10086 9963 10097 10102
* 1 10071
* 5 10071
+ 10104 10105
* 5 10075
* 17 10075
+ 10107 10108
= 10109 1
+ 10079 10105
+ 10082 10108
= 10112 10098
= 10108 1
* 5 51
* 5 10070
+ 10115 10116
* 17 51
* 17 10074
+ 10118 10119
= 10120 1
+ 5 10116
+ 17 10119
= 10123 25
+ 9965 1
* 17 10125
+ 9967 70
= 10126 10127
* 112 8
+ 148 882
= 10129 10130
all 10131
spec 74 5 1923
spec 10132 9948 10133
spec 10128 252 10134
refl 10122
law 10136
subst 10124 10116 9959 10135 10137
+ 1 10119
= 10120 10139
refl 10117
law 10141
subst 10140 10115 5 5488 10142
subst 10121 10122 9960 10138 10143
* 17 304
+ 10118 70
= 10145 10146
spec 10132 51 10133
spec 10147 10070 10148
subst 10114 10117 9960 10144 10149
refl 10111
law 10151
subst 10113 10105 9960 10150 10152
+ 1 10108
= 10109 10154
= 10107 1
* 1 10070
+ 52 10157
* 5 10074
+ 10115 10159
= 10160 1
+ 1 10157
+ 5 10159
= 10163 8
* 5 10125
+ 9966 59
= 10165 10166
spec 74 1 1923
spec 73 9948 10168
spec 10167 252 10169
refl 10162
law 10171
subst 10164 10157 10078 10170 10172
+ 1 10159
= 10160 10174
spec 53 1 1923
refl 10158
law 10177
subst 10175 52 1 10176 10178
subst 10161 10162 10079 10173 10179
* 5 304
+ 10115 59
= 10181 10182
spec 73 51 10168
spec 10183 10070 10184
subst 10156 10158 10079 10180 10185
refl 10106
law 10187
subst 10155 10104 10079 10186 10188
subst 10110 10111 10080 10153 10189
* 10073 1
+ 59 70
= 10191 10192
spec 80 1 1923
spec 79 5 10194
spec 10193 10071 10195
subst 10077 10106 10080 10190 10196
subst 10077 10080 9963 10103 10197
* 13 8902
* 10073 8933
= 10200 10191
= 8933 1
+ 10070 51
+ 10074 51
= 10204 1
+ 51 252
+ 9948 10206
+ 9965 304
+ 51 10125
= 10208 10209
+ 10003 8
+ 10003 1
+ 5 10212
= 10211 10213
all 10214
spec 34 9948 1923
spec 10215 51 10216
spec 10210 252 10217
+ 9948 5797
+ 395 51
+ 9965 10220
= 10221 10125
+ 1 395
= 1787 10223
spec 15 252 1923
spec 10224 51 10225
refl 10219
law 10227
subst 10222 5797 10206 10226 10228
+ 10074 1
+ 9965 1787
= 10230 10231
+ 10003 5
+ 10233 1
= 10234 10211
all 10235
spec 23 9948 1923
spec 10236 252 10237
spec 10232 51 10238
subst 10205 10219 10207 10229 10239
subst 10205 10207 10071 10218 10240
s 10070
= 1 10204
+ 10070 0
s 10244
+ 10074 0
s 10246
= 10247 193
add0 10070
law 10249
refl 10245
law 10251
subst 10248 10244 10070 10250 10252
addS 10070 0
law 10254
subst 10205 10245 10242 10253 10255
refl 10203
law 10257
subst 10243 10203 10242 10256 10258
= 8933 193
= 8932 1
* 5783 252
* 10206 395
= 10263 1
+ 252 9948
spec 10224 9948 10225
+ 9613 9948
* 51 395
+ 10268 9965
+ 1 9965
= 10269 10270
spec 56 252 1923
refl 10267
law 10273
subst 10271 9613 252 10272 10274
* 10206 1
+ 55 5028
= 10276 10277
+ 51 5
* 10279 1
+ 55 59
= 10280 10281
all 10282
spec 80 51 1923
spec 10283 127 10284
spec 10278 252 10285
subst 10264 10267 10265 10275 10286
subst 10264 10265 10070 10266 10287
= 8932 4139
= 531 1
= 1 5797
= 5797 1
+ 127 0
s 10293
= 5415 193
add0 127
law 10296
refl 10294
law 10298
subst 10295 10293 127 10297 10299
addS 127 0
law 10301
subst 10292 10294 420 10300 10302
refl 5795
law 10304
subst 10291 5795 420 10303 10305
subst 10290 5795 5783 5800 10306
refl 8901
law 10308
subst 10289 420 5783 10307 10309
subst 10261 10262 10070 10288 10310
refl 8902
law 10312
subst 10260 8901 10070 10311 10313
subst 10202 10242 10203 10259 10314
subst 10202 10203 10071 10241 10315
refl 10199
law 10317
subst 10201 8902 10071 10316 10318
= 9927 8938
spec 9468 1 9469
refl 9923
law 10322
subst 10320 8 13 10321 10323
subst 10069 10199 10072 10319 10324
subst 10069 10072 9963 10198 10325
refl 9924
law 10327
subst 10068 9923 9963 10326 10328
subst 9958 9964 9956 10066 10329
subst 9957 9924 9956 10330 10328
+ 9953 10079
+ 6119 127
+ 9967 10333
+ 17 10334
+ 10335 10082
= 10336 1
+ 4097 9952
+ 9949 10338
+ 1 10339
+ 5 10340
+ 691 10334
+ 9966 10342
+ 5 10343
+ 17 10344
= 10345 1
+ 5 10339
+ 1 10347
+ 17 10343
+ 5 10349
= 10350 8
= 10349 1
+ 5 10338
+ 9949 10353
+ 17 10342
+ 9966 10355
= 10356 9985
+ 17 4318
+ 691 25
= 10358 10359
+ 5 113
= 10019 10361
all 10362
spec 34 5 1923
spec 10363 4097 10364
spec 10360 9952 10365
refl 10354
law 10367
subst 10357 10353 9954 10366 10368
+ 17 9985
+ 9966 25
= 10370 10371
spec 10363 9949 10364
spec 10372 10338 10373
subst 10352 10354 9955 10369 10374
refl 10348
law 10376
subst 10351 10347 9955 10375 10377
spec 10363 1 10364
spec 32 10339 10379
subst 10346 10348 9956 10378 10380
+ 9952 10079
+ 5 10382
+ 10334 10082
+ 17 10384
= 10385 25
= 10384 1
+ 4097 9951
+ 9949 10388
+ 1 10389
+ 9950 10390
+ 691 10333
+ 9966 10392
+ 5 10393
+ 9967 10394
= 10395 1
+ 9950 10389
+ 1 10397
+ 9967 10393
+ 5 10399
= 10400 8
= 10399 1
+ 9950 10388
+ 9949 10403
+ 9967 10392
+ 9966 10405
= 10406 9985
+ 9967 4318
+ 9967 1
+ 691 10409
= 10408 10410
+ 10004 1
+ 5 10412
= 10007 10413
all 10414
spec 34 9950 1923
spec 10415 4097 10416
spec 10411 9951 10417
refl 10404
law 10419
subst 10407 10403 10338 10418 10420
+ 9967 9985
+ 9966 10409
= 10422 10423
spec 10415 9949 10416
spec 10424 10388 10425
subst 10402 10404 10339 10421 10426
refl 10398
law 10428
subst 10401 10397 10339 10427 10429
+ 9967 8
+ 5 10409
= 10431 10432
spec 10415 1 10416
spec 10433 10389 10434
subst 10396 10398 10340 10430 10435
+ 9951 10079
+ 9950 10437
+ 10333 10082
+ 9967 10439
= 10440 10409
= 10439 1
+ 4097 112
+ 9949 10443
+ 1 10444
+ 253 10445
+ 691 127
+ 9966 10447
+ 5 10448
+ 6119 10449
= 10450 1
+ 253 10444
+ 1 10452
+ 6119 10448
+ 5 10454
= 10455 8
= 10454 1
+ 253 10443
+ 9949 10458
+ 6119 10447
+ 9966 10460
= 10461 9985
+ 6119 4318
+ 691 10000
= 10463 10464
+ 6312 8
+ 6312 1
+ 5 10467
= 10466 10468
all 10469
spec 34 253 1923
spec 10470 4097 10471
spec 10465 112 10472
refl 10459
law 10474
subst 10462 10458 10388 10473 10475
+ 6119 9985
+ 9966 10000
= 10477 10478
spec 10470 9949 10471
spec 10479 10443 10480
subst 10457 10459 10389 10476 10481
refl 10453
law 10483
subst 10456 10452 10389 10482 10484
+ 6119 8
+ 5 10000
= 10486 10487
spec 10470 1 10471
spec 10488 10444 10489
subst 10451 10453 10390 10485 10490
+ 112 10079
+ 253 10492
+ 127 10082
+ 6119 10494
= 10495 10000
= 10494 1
+ 112 10078
+ 1 10498
+ 127 10081
+ 5 10500
= 10501 8
= 10500 1
+ 112 4097
+ 9949 10504
+ 127 691
+ 9966 10506
= 10507 9985
= 128 10067
spec 15 112 1923
spec 10509 4097 10510
refl 10505
law 10512
subst 10508 10504 10443 10511 10513
+ 127 9985
+ 9966 128
= 10515 10516
+ 252 8
+ 5 1501
= 10518 10519
all 10520
spec 34 112 1923
spec 10521 9949 10522
spec 10517 4097 10523
subst 10503 10505 10444 10514 10524
refl 10499
law 10526
subst 10502 10498 10444 10525 10527
spec 10521 1 10522
spec 5790 10078 10529
subst 10497 10499 10445 10528 10530
refl 10493
law 10532
subst 10496 10492 10445 10531 10533
+ 10333 1
+ 6119 128
= 10535 10536
+ 6312 5
+ 10538 1
= 10539 10466
all 10540
spec 23 253 1923
spec 10541 112 10542
spec 10537 10079 10543
subst 10442 10493 10446 10534 10544
subst 10442 10446 10390 10491 10545
refl 10438
law 10547
subst 10441 10437 10390 10546 10548
+ 10334 1
+ 9967 10535
= 10550 10551
spec 10009 9951 10010
spec 10552 10079 10553
subst 10387 10438 10391 10549 10554
subst 10387 10391 10340 10436 10555
refl 10383
law 10557
subst 10386 10382 10340 10556 10558
+ 10335 1
+ 17 10550
= 10560 10561
spec 10021 9952 10022
spec 10562 10079 10563
subst 10337 10383 10341 10559 10564
subst 10337 10341 9956 10381 10565
+ 9953 9691
+ 10335 9940
= 10568 10560
= 9940 1
* 10071 1
* 10075 5
= 10572 1
* 10070 1
+ 55 10574
* 10074 5
+ 218 10576
= 10577 1
+ 1 10574
+ 5 10576
= 10580 8
= 10576 1
* 9948 1
+ 10583 5028
* 9965 5
* 395 5
+ 10585 10586
= 10587 1
+ 9949 5028
+ 9966 10586
= 10590 9985
* 395 1
= 10592 4139
spec 66 252 1923
spec 10593 1 10594
refl 10589
law 10596
subst 10591 5028 4097 10595 10597
+ 1 10586
= 10587 10599
= 10585 1
* 127 4097
* 252 691
= 10603 1
* 5659 252
* 253 1
* 5 5028
= 10606 10607
spec 85 127 5655
spec 10608 252 10609
* 5023 252
* 5670 395
= 10612 4139
= 5028 4097
spec 66 127 1923
spec 10614 1 10615
refl 10611
law 10617
subst 10613 5023 5659 10616 10618
= 1 10612
* 10586 1
* 395 59
= 10621 10622
all 10623
spec 86 127 1923
spec 10624 1 10625
spec 5673 252 10626
subst 10620 10611 10602 10627 10618
subst 10604 10611 10605 10619 10628
subst 10604 10605 9949 10610 10629
* 127 5028
* 252 10586
= 10632 5028
refl 10631
law 10634
subst 10633 5028 4097 10595 10635
* 9965 1
* 252 10592
= 10637 10638
spec 10624 252 10625
spec 10639 1 10640
subst 10601 10631 10602 10636 10641
subst 10601 10602 9949 10630 10642
refl 10584
law 10644
subst 10600 10583 9949 10643 10645
subst 10588 10589 10078 10598 10646
* 10074 1
+ 10637 10592
= 10648 10649
* 10233 1
* 10003 1
+ 10652 59
= 10651 10653
all 10654
spec 80 9948 1923
spec 10655 252 10656
spec 10650 1 10657
subst 10582 10584 10078 10647 10658
refl 10579
law 10660
subst 10581 10574 10078 10659 10661
+ 1 10576
= 10577 10663
spec 56 1 1923
refl 10575
law 10666
subst 10664 55 1 10665 10667
subst 10578 10579 10079 10662 10668
* 10075 1
+ 55 10648
= 10670 10671
spec 10283 10070 10284
spec 10672 1 10673
subst 10573 10575 10079 10669 10674
= 9940 64
subst 10676 8902 10071 10316 9943
subst 10570 10571 10079 10675 10677
refl 10567
law 10679
subst 10569 9691 10079 10678 10680
+ 1 9940
= 9946 10682
= 9937 1
= 9937 10067
= 9936 1
= 9936 70
refl 9930
law 10688
subst 10687 8902 10071 10316 10689
subst 10686 10105 9960 10150 10690
refl 9931
law 10692
subst 10685 9930 9960 10691 10693
subst 10684 9988 9953 10025 10694
+ 9931 9691
refl 10696
law 10697
subst 10683 9931 9953 10695 10698
subst 9947 10567 10332 10681 10699
subst 9947 10332 9956 10566 10700
subst 9947 9956 9924 10331 10701
subst 9939 9691 17 9945 10702
subst 9929 9931 395 9935 10703
mp 9925 9926 10704
intro 10705
mp 9922 1923 10706
intro 10707
gen 10708
mp 9916 1923 10709
intro 10710
dne 10711
mp 9913 1923 10712
intro 10713
gen 10714
mp 667 9908 10715
intro 10716
dne 10717
mp 1041 9902 10718
intro 10719
intro 10720
intro 10721
gen 10722
gen 10723
gen 10724
gen 10725
gen 10726
mp 1051 9895 10727
intro 10728
+ 5411 17
* 422 10730
+ 112 10731
= 10732 1
* 1 355
* 17 112
* 1 10735
* 112 112
* 17 10737
* 1 10738
+ 17 10735
+ 5 10740
+ 10739 10741
+ 10736 10742
+ 10734 10743
+ 64 10744
* 5 10730
+ 10746 112
* 10747 420
+ 10748 17
= 1 10749
= 10749 1
+ 10739 10740
+ 10736 10752
+ 10734 10753
+ 64 10754
+ 10755 5
* 5 7225
* 112 127
* 5 10758
* 127 127
* 112 10760
* 5 10761
+ 112 10758
+ 10762 10763
+ 10759 10764
+ 10757 10765
+ 1307 10766
+ 10767 17
= 10768 1
+ 10754 5
+ 64 10770
+ 10766 17
+ 1307 10772
+ 1307 1
= 10773 10774
= 10772 1
+ 10753 5
+ 10734 10777
+ 10765 17
+ 10757 10779
+ 10757 1
= 10780 10781
= 10779 1
+ 10752 5
+ 10736 10784
+ 10764 17
+ 10759 10786
+ 10759 1
= 10787 10788
= 10786 1
+ 10740 5
+ 10739 10791
+ 10763 17
+ 10762 10793
+ 10762 1
= 10794 10795
= 10793 1
+ 5 10735
+ 17 10798
+ 112 25
+ 17 113
= 10800 10801
spec 5791 5 5792
spec 10802 10735 10803
+ 10735 5
+ 17 10805
+ 10758 17
+ 112 10807
= 10808 113
+ 10758 1
+ 1 10758
= 10810 10811
spec 15 10735 1923
spec 10812 5 10813
refl 10806
law 10815
subst 10809 10805 10798 10814 10816
+ 10763 1
+ 112 10810
= 10818 10819
spec 5810 10735 5811
spec 10820 5 10821
subst 10797 10806 10799 10817 10822
subst 10797 10799 10741 10804 10823
refl 10792
law 10825
subst 10796 10791 10741 10824 10826
+ 10764 1
+ 10762 10818
= 10828 10829
* 252 252
* 127 10831
* 17 10832
+ 10833 5
+ 10834 1
+ 10833 8
= 10835 10836
all 10837
spec 23 10739 1923
spec 10838 10740 10839
spec 10830 5 10840
subst 10790 10792 10742 10827 10841
refl 10785
law 10843
subst 10789 10784 10742 10842 10844
+ 10765 1
+ 10759 10828
= 10846 10847
* 17 9948
+ 10849 5
+ 10850 1
+ 10849 8
= 10851 10852
all 10853
spec 23 10736 1923
spec 10854 10752 10855
spec 10848 5 10856
subst 10783 10785 10743 10845 10857
refl 10778
law 10859
subst 10782 10777 10743 10858 10860
+ 10766 1
+ 10757 10846
= 10862 10863
* 17 1219
+ 10865 5
+ 10866 1
+ 10865 8
= 10867 10868
all 10869
spec 23 10734 1923
spec 10870 10753 10871
spec 10864 5 10872
subst 10776 10778 10744 10861 10873
refl 10771
law 10875
subst 10775 10770 10744 10874 10876
+ 10767 1
+ 1307 10862
= 10878 10879
+ 10805 1
+ 10735 8
= 10881 10882
all 10883
spec 23 64 1923
spec 10884 10754 10885
spec 10880 5 10886
subst 10769 10771 10745 10877 10887
= 10749 42
= 10748 1
+ 10736 17
+ 64 10891
* 10892 5727
+ 10759 112
+ 1307 10894
* 10895 5783
= 10896 1
+ 64 10734
+ 10898 10753
+ 1307 10757
+ 10900 1
+ 1307 10781
= 10901 10902
spec 10884 10734 10885
spec 10903 10753 10904
* 64 5727
* 10891 5727
+ 10906 10907
* 1307 5783
* 10894 5783
+ 10909 10910
= 10911 1
+ 10898 10907
+ 10900 10910
= 10914 10901
= 10910 1
+ 10736 10739
+ 10917 10740
+ 10759 10762
+ 10919 1
+ 10759 10795
= 10920 10921
spec 10854 10739 10855
spec 10922 10740 10923
* 10736 5727
* 17 5727
+ 10925 10926
* 10759 5783
* 112 5783
+ 10928 10929
= 10930 1
+ 10917 10926
+ 10919 10929
= 10933 10920
= 10929 1
+ 10118 10735
* 112 51
+ 10937 10758
= 10938 10811
spec 53 17 1923
refl 10936
law 10941
subst 10939 10118 17 10940 10942
* 112 304
+ 10937 882
= 10944 10945
* 127 8
+ 5087 5023
= 10947 10948
all 10949
spec 74 17 1923
spec 10950 51 10951
spec 10946 112 10952
subst 10935 10936 10740 10943 10953
refl 10932
law 10955
subst 10934 10926 10740 10954 10956
+ 1 10929
= 10930 10958
= 10928 1
* 10736 51
* 10736 112
+ 10961 10962
* 10759 51
* 10759 127
+ 10964 10965
= 10966 1
+ 10736 10962
+ 10759 10965
= 10969 10788
= 10965 1
* 10735 112
* 1 10972
* 10758 127
* 5 10974
= 10975 59
* 10758 1
* 112 5023
= 10977 10978
all 5669
spec 86 17 1923
spec 10980 112 10981
spec 10979 112 10982
refl 10973
law 10984
subst 10976 10972 10738 10983 10985
* 10759 1
* 5 10977
= 10987 10988
spec 85 10735 5655
spec 10989 112 10990
subst 10971 10973 10739 10986 10991
refl 10968
law 10993
subst 10970 10962 10739 10992 10994
+ 1 10965
= 10966 10996
spec 53 10736 1923
refl 10963
law 10999
subst 10997 10961 10736 10998 11000
subst 10967 10968 10917 10995 11001
* 10759 304
+ 10964 10987
= 11003 11004
* 10849 8
* 10849 5
* 10849 1
+ 11007 11008
= 11006 11009
all 11010
spec 74 10736 1923
spec 11011 51 11012
spec 11005 112 11013
subst 10960 10963 10917 11002 11014
refl 10927
law 11016
subst 10959 10925 10917 11015 11017
subst 10931 10932 10918 10957 11018
* 10894 1
+ 10987 882
= 11020 11021
* 10850 1
+ 11008 59
= 11023 11024
all 11025
spec 80 10736 1923
spec 11026 17 11027
spec 11022 5727 11028
subst 10916 10927 10918 11019 11029
subst 10916 10918 10753 10924 11030
refl 10913
law 11032
subst 10915 10907 10753 11031 11033
+ 1 10910
= 10911 11035
= 10909 1
* 64 51
* 64 112
+ 11038 11039
* 1307 51
* 1307 127
+ 11041 11042
= 11043 1
+ 64 11039
+ 1307 11042
= 11046 10774
* 1307 1
* 5 70
= 11048 11049
spec 85 5 5655
spec 11050 112 11051
refl 11045
law 11053
subst 11047 11039 10734 11052 11054
+ 1 11042
= 11043 11056
spec 53 64 1923
refl 11040
law 11059
subst 11057 11038 64 11058 11060
subst 11044 11045 10898 11055 11061
* 1307 304
+ 11041 11048
= 11063 11064
* 10735 8
* 10735 5
* 10735 1
+ 11067 11068
= 11066 11069
all 11070
spec 74 64 1923
spec 11071 51 11072
spec 11065 112 11073
subst 11037 11040 10898 11062 11074
refl 10908
law 11076
subst 11036 10906 10898 11075 11077
subst 10912 10913 10899 11034 11078
* 10895 1
+ 11048 11020
= 11080 11081
* 10805 1
+ 11068 59
= 11083 11084
all 11085
spec 80 64 1923
spec 11086 10891 11087
spec 11082 5727 11088
subst 10897 10908 10899 11079 11089
subst 10897 10899 10755 10905 11090
* 10892 329
* 10895 420
= 11093 11080
= 420 1
spec 10509 51 10510
= 1 5795
= 5795 1
= 10294 193
add0 112
law 11100
refl 5762
law 11102
subst 11099 5521 112 11101 11103
addS 112 0
law 11105
subst 11098 5762 329 11104 11106
refl 5758
law 11108
subst 11097 5758 329 11107 11109
subst 11095 5758 5727 11096 11110
refl 11092
law 11112
subst 11094 329 5727 11111 11113
* 1 420
= 10748 11115
= 10747 1
+ 64 10736
+ 11118 17
+ 1307 10759
+ 11120 1
+ 1307 10788
= 11121 11122
spec 10884 10736 10885
spec 11123 17 11124
= 10747 5754
= 10746 1
* 1 10798
* 5 25
+ 1307 59
= 11129 11130
spec 73 5 10168
spec 11131 10735 11132
= 10746 59
= 10730 1
= 10730 42
spec 5660 17 5661
refl 1020
law 11138
subst 11136 934 10735 11137 11139
subst 11135 10805 10798 10814 11140
refl 1023
law 11142
subst 11134 1020 10798 11141 11143
subst 11127 11128 11118 11133 11144
refl 1024
law 11146
subst 11126 1023 11118 11145 11147
subst 11117 11119 10892 11125 11148
refl 1025
law 11150
subst 11116 1024 10892 11149 11151
subst 10890 11092 10893 11114 11152
subst 10890 10893 10755 11091 11153
refl 1026
law 11155
subst 10889 1025 10755 11154 11156
subst 10751 10756 10745 10888 11157
subst 10750 1026 10745 11158 11156
+ 10739 10798
+ 10736 11160
+ 10734 11161
+ 64 11162
+ 17 11163
+ 17 10758
+ 10762 11165
+ 10759 11166
+ 10757 11167
+ 1307 11168
+ 112 11169
= 11170 1
+ 17 11162
+ 64 11172
+ 112 11168
+ 1307 11174
= 11175 10774
= 11174 1
+ 17 11161
+ 10734 11178
+ 112 11167
+ 10757 11180
= 11181 10781
= 11180 1
+ 17 11160
+ 10736 11184
+ 112 11166
+ 10759 11186
= 11187 10788
= 11186 1
+ 10739 10799
+ 112 11165
+ 10762 11191
= 11192 10795
refl 11190
law 11194
subst 11193 10799 10741 10804 11195
+ 112 10795
+ 10762 113
= 11197 11198
spec 5791 10739 5792
spec 11199 10798 11200
subst 11189 11190 10742 11196 11201
refl 11185
law 11203
subst 11188 11184 10742 11202 11204
+ 112 10788
+ 10759 113
= 11206 11207
spec 5791 10736 5792
spec 11208 11160 11209
subst 11183 11185 10743 11205 11210
refl 11179
law 11212
subst 11182 11178 10743 11211 11213
+ 112 10781
+ 10757 113
= 11215 11216
spec 5791 10734 5792
spec 11217 11161 11218
subst 11177 11179 10744 11214 11219
refl 11173
law 11221
subst 11176 11172 10744 11220 11222
+ 112 10774
+ 1307 113
= 11224 11225
spec 5791 64 5792
spec 11226 11162 11227
subst 11171 11173 10745 11223 11228
= 10732 113
= 10731 1
+ 1 798
+ 51 11232
* 11233 10798
+ 5 452
+ 51 11235
* 11236 11165
= 11237 1
+ 10734 10917
+ 64 11239
+ 10798 11240
+ 10757 10919
+ 1307 11242
+ 11165 11243
= 11244 1
+ 10739 10735
+ 10736 11246
+ 10734 11247
+ 64 11248
+ 5 11249
+ 10762 10758
+ 10759 11251
+ 10757 11252
+ 1307 11253
+ 17 11254
= 11255 1
+ 5 11248
+ 64 11257
+ 17 11253
+ 1307 11259
= 11260 10774
= 11259 1
+ 5 11247
+ 10734 11263
+ 17 11252
+ 10757 11265
= 11266 10781
= 11265 1
+ 5 11246
+ 10736 11269
+ 17 11251
+ 10759 11271
= 11272 10788
+ 17 10795
+ 10762 25
= 11274 11275
spec 10363 10739 10364
spec 11276 10735 11277
refl 11270
law 11279
subst 11273 11269 11160 11278 11280
+ 17 10788
+ 10759 25
= 11282 11283
spec 10363 10736 10364
spec 11284 11246 11285
subst 11268 11270 11161 11281 11286
refl 11264
law 11288
subst 11267 11263 11161 11287 11289
+ 17 10781
+ 10757 25
= 11291 11292
spec 10363 10734 10364
spec 11293 11247 11294
subst 11262 11264 11162 11290 11295
refl 11258
law 11297
subst 11261 11257 11162 11296 11298
+ 17 10774
+ 1307 25
= 11300 11301
spec 10363 64 10364
spec 11302 11248 11303
subst 11256 11258 11163 11299 11304
+ 10735 11240
+ 5 11306
+ 10758 11243
+ 17 11308
= 11309 25
= 11308 1
+ 10735 11239
+ 64 11312
+ 10758 11242
+ 1307 11314
= 11315 10774
= 11314 1
+ 10735 10917
+ 10734 11318
+ 10758 10919
+ 10757 11320
= 11321 10781
= 11320 1
+ 10735 10739
+ 10736 11324
+ 10758 10762
+ 10759 11326
= 11327 10788
spec 10812 10739 10813
refl 11325
law 11330
subst 11328 11324 11246 11329 11331
+ 10758 10788
+ 10759 10810
= 11333 11334
+ 9948 8
+ 9948 1
+ 5 11337
= 11336 11338
all 11339
spec 34 10735 1923
spec 11340 10736 11341
spec 11335 10739 11342
subst 11323 11325 11247 11332 11343
refl 11319
law 11345
subst 11322 11318 11247 11344 11346
+ 10758 10781
+ 10757 10810
= 11348 11349
spec 11340 10734 11341
spec 11350 10917 11351
subst 11317 11319 11248 11347 11352
refl 11313
law 11354
subst 11316 11312 11248 11353 11355
+ 10758 10774
+ 1307 10810
= 11357 11358
spec 11340 64 11341
spec 11359 11239 11360
subst 11311 11313 11249 11356 11361
refl 11307
law 11363
subst 11310 11306 11249 11362 11364
+ 11165 1
+ 17 10810
= 11366 11367
spec 10021 10735 10022
spec 11368 11240 11369
subst 11245 11307 11250 11365 11370
subst 11245 11250 11163 11305 11371
* 51 10798
* 11232 10798
+ 11373 11374
* 51 11165
* 11235 11165
+ 11376 11377
= 11378 1
+ 10798 11374
+ 11165 11377
= 11381 11366
= 11377 1
+ 10734 10739
+ 11118 11384
+ 10757 10762
+ 11120 11386
= 11387 1
+ 10736 11384
+ 64 11389
+ 10759 11386
+ 1307 11391
= 11392 10774
+ 10759 10781
+ 10757 10788
= 11394 11395
+ 10849 1
+ 5 11397
= 10852 11398
all 11399
spec 34 10736 1923
spec 11400 10734 11401
spec 11396 10739 11402
refl 11390
law 11404
subst 11393 11389 11239 11403 11405
spec 11123 11384 11124
subst 11388 11390 11240 11406 11407
* 798 10798
+ 11128 11409
* 5 11165
* 452 11165
+ 11411 11412
= 11413 1
+ 11118 11409
+ 11120 11412
= 11416 11121
= 11412 1
* 798 5
* 798 10735
+ 11419 11420
* 452 17
* 452 10758
+ 11422 11423
= 11424 1
+ 10734 11420
+ 10757 11423
= 11427 10781
= 11423 1
* 112 10735
* 1 11430
* 127 10758
* 5 11432
= 11433 59
= 11432 1
* 934 112
* 5411 127
= 11437 5659
refl 11436
law 11439
subst 11438 934 10735 11137 11440
= 1 11437
* 5411 1
* 127 882
= 11443 11444
spec 5674 17 5675
spec 11445 112 11446
subst 11442 11436 11430 11447 11440
subst 11435 11436 10972 11441 11448
subst 11435 10972 10738 10983 11449
refl 11431
law 11451
subst 11434 11430 10738 11450 11452
spec 5654 10735 5656
subst 11429 11431 10739 11453 11454
refl 11426
law 11456
subst 11428 11420 10739 11455 11457
+ 1 11423
= 11424 11459
= 11422 1
* 1 148
* 5 146
= 11463 59
spec 5660 5 5661
refl 11462
law 11466
subst 11464 148 355 11465 11467
spec 5654 5 5656
subst 11461 11462 10734 11468 11469
refl 11421
law 11471
subst 11460 11419 10734 11470 11472
subst 11425 11426 11384 11458 11473
* 452 25
+ 11422 5652
= 11475 11476
* 6807 8
* 6807 5
* 6807 1
+ 11479 11480
= 11478 11481
all 11482
spec 74 798 1923
spec 11483 5 11484
spec 11477 10735 11485
subst 11418 11421 11384 11474 11486
refl 11415
law 11488
subst 11417 11409 11384 11487 11489
+ 1 11412
= 11413 11491
refl 11410
law 11493
subst 11492 11128 11118 11133 11494
subst 11414 11415 11385 11490 11495
* 11235 1
+ 59 5652
= 11497 11498
spec 79 798 10194
spec 11499 10798 11500
subst 11383 11410 11385 11496 11501
subst 11383 11385 11240 11408 11502
refl 11380
law 11504
subst 11382 11374 11240 11503 11505
+ 1 11377
= 11378 11507
= 11376 1
* 51 10735
+ 218 11510
* 51 10758
+ 7390 11512
= 11513 1
+ 5 11510
+ 17 11512
= 11516 25
spec 56 10735 1923
refl 11515
law 11519
subst 11517 11510 10735 11518 11520
+ 1 11512
= 11513 11522
spec 56 5 1923
refl 11511
law 11525
subst 11523 218 5 11524 11526
subst 11514 11515 10798 11521 11527
* 51 25
+ 7390 55
= 11529 11530
* 51 8
+ 218 55
= 11532 11533
all 11534
spec 74 51 1923
spec 11535 5 11536
spec 11531 10735 11537
subst 11509 11511 10798 11528 11538
refl 11375
law 11540
subst 11508 11373 10798 11539 11541
subst 11379 11380 11241 11506 11542
* 11236 1
+ 55 11497
= 11544 11545
spec 10283 11232 10284
spec 11546 10798 11547
subst 11238 11375 11241 11543 11548
subst 11238 11241 11163 11372 11549
* 11233 1020
* 11236 10730
= 11552 11544
refl 11551
law 11554
subst 11553 1020 10798 11141 11555
* 1 10730
= 10731 11557
= 422 1
+ 11232 51
+ 11235 51
= 11561 1
+ 51 798
+ 1 11563
+ 5 304
+ 51 8
= 11565 11566
spec 34 1 1923
spec 33 51 11568
spec 11567 798 11569
+ 798 51
+ 1 11571
+ 452 51
+ 5 11573
= 11574 8
+ 1 452
= 6802 11576
spec 15 798 1923
spec 11577 51 11578
refl 11572
law 11580
subst 11575 11571 11563 11579 11581
+ 11235 1
+ 5 6802
= 11583 11584
spec 22 798 10063
spec 11585 51 11586
subst 11562 11572 11564 11582 11587
subst 11562 11564 11233 11570 11588
s 11232
= 1 11561
+ 11232 0
s 11592
+ 11235 0
s 11594
= 11595 193
add0 11232
law 11597
refl 11593
law 11599
subst 11596 11592 11232 11598 11600
addS 11232 0
law 11602
subst 11562 11593 11590 11601 11603
refl 11560
law 11605
subst 11591 11560 11590 11604 11606
= 422 193
= 421 1
* 5727 1
* 5783 5
= 11611 1
+ 55 882
+ 218 5087
= 11614 1
+ 1 882
+ 5 5087
= 11617 8
refl 11616
law 11619
subst 11618 882 798 5662 11620
+ 1 5087
= 11614 11622
refl 11613
law 11624
subst 11623 55 1 10665 11625
subst 11615 11616 11232 11621 11626
* 5783 1
+ 55 5023
= 11628 11629
spec 10283 112 10284
spec 11630 1 11631
subst 11612 11613 11232 11627 11632
= 421 64
refl 616
law 11635
subst 11634 329 5727 11111 11636
subst 11609 11610 11232 11633 11637
refl 1019
law 11639
subst 11608 616 11232 11638 11640
subst 11559 11590 11560 11607 11641
subst 11559 11560 11233 11589 11642
refl 1021
law 11644
subst 11558 1019 11233 11643 11645
subst 11231 11551 11234 11556 11646
subst 11231 11234 11163 11550 11647
refl 1022
law 11649
subst 11230 1021 11163 11648 11650
subst 10733 11164 10745 11229 11651
subst 10733 10745 1026 11159 11652
gen 11653
gen 11654
gen 11655
gen 11656
mp 1031 10729 11657
intro 11658
imp 1000 9495
all 11660
imp 11661 89
all 11662
imp 11663 89
imp 204 11664
all 11665
spec 11665 1 1923
spec 92 1 1923
mp 92 11667 11668
intro 11669
imp 628 9495
all 11671
imp 11672 89
all 11673
imp 11674 89
imp 292 11675
imp 11665 11676
all 11677
= 7 0
imp 11679 89
all 11680
imp 11681 89
imp 11682 1009
all 11683
imp 11684 89
all 11685
imp 11686 89
imp 97 11687
ind 11665
* 6 112
s 11690
* 11691 1
* 238 0
s 11693
= 11692 11694
imp 11695 89
all 11696
imp 11697 89
imp 11682 11698
all 11699
spec 11685 0 1923
spec 181 1 1923
imp 97 186
imp 236 11703
imp 108 7480
imp 1582 11705
all 11706
spec 125 193 1923
spec 11707 0 11708
spec 11704 1 11709
mp 11682 11710 1923
mp 97 11711 3016
mp 180 11702 11712
intro 11713
dne 11714
intro 11715
gen 11716
mp 11700 11701 11717
intro 11718
intro 11719
mp 11688 11689 11720
spec 9431 5 9432
mp 102 11722 9434
mp 292 11723 1923
mp 204 1923 11724
= 7 420
imp 11726 89
all 11727
imp 11728 89
* 8933 17
s 11730
= 9505 11731
imp 11732 89
all 11733
imp 11734 89
imp 11729 11735
all 11736
imp 11737 89
all 11738
imp 11739 89
* 961 5
= 11741 9692
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
* 1071 5
= 11748 9704
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 6420 11755
imp 2871 11756
imp 8931 11757
imp 1487 11758
imp 1833 8977
imp 308 11760
all 11761
* 1148 5
s 9730
= 11763 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 292 11771
imp 2928 11772
imp 11762 11773
imp 2006 11774
all 11775
= 59 400
imp 11777 89
all 11778
imp 11779 89
imp 562 11780
imp 308 11781
all 11782
* 1180 5
* 8203 1
s 11785
= 11784 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 292 11793
imp 956 11794
imp 11783 11795
imp 2130 11796
all 11797
all 11798
spec 977 112 1923
spec 11799 17 11800
spec 11776 17 11801
spec 11759 5 11802
mp 945 11803 1923
mp 952 11804 1923
mp 2825 11805 2988
mp 1201 11806 1923
= 7 531
imp 11808 89
all 11809
imp 11810 89
* 9835 17
s 11812
= 9863 11813
imp 11814 89
all 11815
imp 11816 89
imp 11811 11817
all 11818
imp 11819 89
all 11820
imp 11821 89
= 7 748
imp 11823 89
all 11824
imp 11825 89
* 9181 1
* 9212 17
s 11828
= 11827 11829
imp 11830 89
all 11831
imp 11832 89
imp 11826 11833
all 11834
imp 11835 89
all 11836
imp 11837 89
* 127 11813
+ 11839 17
* 9835 11840
s 11841
= 9863 11842
imp 11843 89
all 11844
imp 11845 89
imp 11811 11846
all 11847
* 17 9692
+ 11849 1
spec 11836 11850 1923
* 1180 1
= 11852 5
imp 11853 89
all 11854
imp 11855 89
s 9940
* 9559 11857
* 112 11857
+ 11859 5
* 8933 11860
s 11861
= 1 11842
* 9835 1
s 11864
* 127 11865
+ 11866 1
* 9835 11867
s 11868
* 9837 11865
= 11869 11870
* 9212 1
s 11872
* 5 11873
+ 11874 1
* 9212 11875
s 11876
* 9212 5
s 11878
* 11879 11873
= 11877 11880
all 11881
spec 988 8933 1923
spec 11882 112 11883
spec 11871 5 11884
refl 11862
law 11886
subst 11863 11862 11858 11885 11887
= 1 127
imp 11889 89
* 9837 11813
= 9863 11891
imp 11892 89
all 11893
imp 11894 89
* 9212 252
s 11896
= 11852 11897
imp 11898 89
all 11899
imp 11900 89
* 11897 5
= 11852 11902
imp 11903 89
all 11904
imp 11905 89
imp 11901 11906
= 9787 17
imp 11908 89
all 11909
imp 11910 89
= 9787 69
imp 11912 89
all 11913
imp 11914 89
imp 11911 11915
all 11916
* 193 395
s 11918
spec 893 11919 1923
spec 11917 9559 11920
spec 11907 11857 11921
= 7 252
imp 11923 89
all 11924
imp 11925 89
= 11827 11897
imp 11927 89
all 11928
imp 11929 89
imp 3624 11930
spec 11931 1 1923
spec 210 1 1923
spec 209 127 11933
spec 896 1 1923
spec 895 127 11935
mp 11811 11936 1923
mp 1556 11934 11937
mp 11890 11938 1923
mp 11926 11932 11939
mp 9867 11922 11940
mp 11895 1923 11941
intro 11942
* 9212 112
s 11944
* 11897 11945
= 11827 11946
imp 11947 89
all 11948
imp 11949 89
subst 3636 1 127 1923 3711
* 748 400
s 11952
* 11953 1
= 11954 5
imp 11955 89
all 11956
imp 11957 89
* 11857 9559
= 1 11891
* 9837 1
* 1 9837
= 11961 11962
spec 66 9559 1923
spec 11963 11857 11964
refl 11858
law 11966
subst 11960 11858 11959 11965 11967
* 8173 1
= 11969 11813
imp 11970 89
all 11971
imp 11972 89
= 11954 11945
imp 11974 89
all 11975
imp 11976 89
* 11945 5
= 11954 11978
imp 11979 89
all 11980
imp 11981 89
imp 11977 11982
* 2031 511
s 11984
* 11985 1
= 11986 17
imp 11987 89
all 11988
imp 11989 89
= 11986 69
imp 11991 89
all 11992
imp 11993 89
imp 11990 11994
all 11995
spec 893 8144 1923
spec 11996 11857 11997
spec 11983 9559 11998
* 8144 17
= 12000 11857
spec 11971 17 1923
mp 12001 12002 1923
intro 12003
mp 11973 11999 12004
subst 11958 11959 11858 11968 12005
subst 11950 127 1 11951 12006
mp 11895 1923 12007
intro 12008
mp 11890 11943 12009
intro 12010
dne 12011
subst 11856 11858 11862 11888 12012
intro 12013
gen 12014
mp 11848 11851 12015
intro 12016
mp 11838 1923 12017
intro 12018
gen 12019
mp 11744 1923 12020
intro 12021
dne 12022
mp 11822 1923 12023
intro 12024
gen 12025
mp 11747 11807 12026
intro 12027
dne 12028
mp 11740 1923 12029
intro 12030
gen 12031
mp 11663 11725 12032
intro 12033
dne 12034
intro 12035
intro 12036
gen 12037
mp 11678 11721 12038
mp 11666 11670 12039
intro 12040
intro 12041
gen 12042
gen 12043
mp 1018 11659 12044
intro 12045
s 148
* 17 12047
+ 12048 5
* 112 12049
s 12050
= 12051 1
* 17 17
* 5 12053
* 1 12054
+ 6282 1307
+ 12055 12056
+ 51 12057
s 934
* 12059 12047
= 1 12060
= 12060 1
+ 51 1307
+ 51 6282
* 12063 12064
+ 51 10735
+ 51 355
* 12066 12067
= 12068 1
+ 12055 1307
+ 12064 12070
* 5 10738
+ 12072 10735
+ 12067 12073
= 12074 1
+ 6282 12070
+ 51 12076
+ 355 12073
+ 51 12078
= 12079 304
+ 12072 1
+ 355 12081
+ 355 1
+ 12072 12083
= 12082 12084
+ 7225 8
+ 7225 1
+ 5 12087
= 12086 12088
all 12089
spec 34 6282 1923
spec 12090 12055 12091
spec 12085 1307 12092
refl 12077
law 12094
subst 12080 12076 12057 12093 12095
+ 12067 1
+ 51 12083
= 12097 12098
+ 10279 1
= 12100 11566
all 12101
spec 23 51 1923
spec 12102 6282 12103
spec 12099 12070 12104
subst 12075 12077 12058 12096 12105
* 51 12064
* 1307 12064
+ 12107 12108
* 51 12067
* 10735 12067
+ 12110 12111
= 12112 1
+ 12064 12108
+ 12067 12111
= 12115 12097
= 12111 1
+ 1307 12055
+ 10735 1
+ 1 10735
= 12119 12120
spec 15 1307 1923
spec 12121 12055 12122
* 1307 6282
+ 11041 12124
* 10735 51
* 10735 355
+ 12126 12127
= 12128 1
+ 1307 12124
+ 10735 12127
= 12131 12119
= 12127 1
* 1 12053
* 5 12134
* 5 10737
* 17 12136
= 12137 1
* 64 12053
spec 11050 12053 11051
* 59 12053
* 69 10737
* 1 10737
= 12142 12143
= 70 6282
spec 66 5 1923
spec 12145 1 12146
refl 12141
law 12148
subst 12144 59 64 12147 12149
= 1 12142
* 148 1
* 112 59
= 12152 12153
all 12154
spec 86 5 1923
spec 12155 1 12156
spec 84 12053 12157
subst 12151 12141 12135 12158 12149
subst 12138 12141 12139 12150 12159
subst 12138 12139 12055 12140 12160
* 17 6282
* 5 12162
* 112 355
* 17 12164
= 12165 70
= 12164 1
* 6282 17
* 355 1
* 5 882
= 12169 12170
spec 85 17 5655
spec 12171 17 12172
* 70 17
* 148 112
= 12175 798
= 882 798
spec 66 17 1923
spec 12177 1 12178
refl 12174
law 12180
subst 12176 70 6282 12179 12181
= 1 12175
spec 10980 1 10981
spec 12154 17 12184
subst 12183 12174 12162 12185 12181
subst 12167 12174 12168 12182 12186
subst 12167 12168 12134 12173 12187
refl 12163
law 12189
subst 12166 12162 12134 12188 12190
* 17 882
= 11068 12192
spec 12155 17 12156
spec 12193 6282 12194
subst 12133 12163 12135 12191 12195
subst 12133 12135 12055 12161 12196
refl 12130
law 12198
subst 12132 12124 12055 12197 12199
+ 1 12127
= 12128 12201
spec 53 1307 1923
refl 12125
law 12204
subst 12202 11041 1307 12203 12205
subst 12129 12130 12118 12200 12206
* 10735 304
+ 12126 11068
= 12208 12209
* 10758 8
* 10758 5
+ 12212 10977
= 12211 12213
all 12214
spec 74 1307 1923
spec 12215 51 12216
spec 12210 6282 12217
subst 12117 12125 12118 12207 12218
subst 12117 12118 12070 12123 12219
refl 12114
law 12221
subst 12116 12108 12070 12220 12222
+ 1 12111
= 12112 12224
= 12110 1
* 51 51
* 51 6282
+ 12227 12228
* 51 355
+ 12227 12230
= 12231 1
+ 51 12228
+ 51 12230
= 12234 304
spec 56 6282 1923
refl 12233
law 12237
subst 12235 12228 6282 12236 12238
+ 1 12230
= 12231 12240
spec 56 51 1923
refl 12229
law 12243
subst 12241 12227 51 12242 12244
subst 12232 12233 12064 12239 12245
* 51 304
+ 12227 55
= 12247 12248
spec 11535 51 11536
spec 12249 6282 12250
subst 12226 12229 12064 12246 12251
refl 12109
law 12253
subst 12225 12107 12064 12252 12254
subst 12113 12114 12071 12223 12255
* 12066 1
+ 55 11068
= 12257 12258
spec 10283 1307 10284
spec 12259 12064 12260
subst 12069 12109 12071 12256 12261
subst 12069 12071 12058 12106 12262
* 12063 979
* 12066 12047
= 12265 12257
= 12047 1
+ 6282 51
+ 1 355
= 12083 12269
spec 15 6282 1923
spec 12270 51 12271
s 6282
+ 355 51
= 1 12274
= 12274 1
+ 6282 0
s 12277
+ 355 0
s 12279
= 12280 193
add0 6282
law 12282
refl 12278
law 12284
subst 12281 12277 6282 12283 12285
addS 6282 0
law 12287
subst 12276 12278 12273 12286 12288
refl 12268
law 12290
subst 12275 12268 12273 12289 12291
= 12047 193
refl 979
law 12294
subst 12293 70 6282 12179 12295
subst 12267 12273 12268 12292 12296
subst 12267 12268 12064 12272 12297
refl 12264
law 12299
subst 12266 979 12064 12298 12300
* 1 12047
= 12060 12302
= 12059 1
+ 1307 51
spec 12121 51 12122
s 1307
+ 10735 51
= 1 12308
= 12308 1
+ 1307 0
s 12311
+ 10735 0
s 12313
= 12314 193
add0 1307
law 12316
refl 12312
law 12318
subst 12315 12311 1307 12317 12319
addS 1307 0
law 12321
subst 12310 12312 12307 12320 12322
refl 12305
law 12324
subst 12309 12305 12307 12323 12325
= 12059 193
spec 12177 5 12178
refl 984
law 12329
subst 12327 69 1307 12328 12330
subst 12304 12307 12305 12326 12331
subst 12304 12305 12063 12306 12332
refl 985
law 12334
subst 12303 984 12063 12333 12335
subst 12062 12264 12065 12301 12336
subst 12062 12065 12058 12263 12337
subst 12061 985 12058 12338 12335
+ 12057 51
+ 355 10735
+ 12072 12341
+ 12342 51
= 12343 1
+ 51 12056
+ 12055 12345
+ 12072 304
+ 51 12081
= 12347 12348
* 17 10761
+ 12350 8
+ 12350 1
+ 5 12352
= 12351 12353
all 12354
spec 34 12055 1923
spec 12355 51 12356
spec 12349 12056 12357
+ 12056 51
+ 12055 12359
+ 12341 51
+ 12072 12361
= 12362 12081
= 12361 1
+ 6282 12063
+ 355 304
= 12366 12098
spec 12090 51 12091
spec 12367 1307 12368
+ 6282 12305
+ 355 12308
= 12371 12083
refl 12370
law 12373
subst 12372 12305 12063 12306 12374
+ 12341 1
+ 355 12119
= 12376 12377
+ 7225 5
+ 12379 1
= 12380 12086
all 12381
spec 23 6282 1923
spec 12382 1307 12383
spec 12378 51 12384
subst 12364 12370 12365 12375 12385
subst 12364 12365 12345 12369 12386
refl 12360
law 12388
subst 12363 12359 12345 12387 12389
+ 12342 1
+ 12072 12376
= 12391 12392
+ 12350 5
+ 12394 1
= 12395 12351
all 12396
spec 23 12055 1923
spec 12397 12056 12398
spec 12393 51 12399
subst 12344 12360 12346 12390 12400
subst 12344 12346 12058 12358 12401
s 12057
= 1 12343
+ 12057 0
s 12405
+ 12342 0
s 12407
= 12408 193
add0 12057
law 12410
refl 12406
law 12412
subst 12409 12405 12057 12411 12413
addS 12057 0
law 12415
subst 12344 12406 12403 12414 12416
refl 12340
law 12418
subst 12404 12340 12403 12417 12419
= 12051 193
= 12050 1
* 1 1307
+ 12423 5
+ 1 12424
* 17 12425
* 5 10735
+ 12427 17
+ 5 12428
* 112 12429
= 12430 1
* 17 12424
+ 70 12432
* 112 12428
+ 148 12434
= 12435 1
+ 6282 12432
+ 355 12434
= 12438 12083
= 12434 1
* 17 12423
+ 12441 69
* 112 12427
+ 12443 934
= 12444 1
+ 12055 69
+ 12072 934
= 12447 12081
refl 12446
law 12449
subst 12448 69 1307 12328 12450
+ 1 934
= 12444 12452
= 12443 1
* 17 1307
* 1 12455
* 5 11430
= 12457 59
= 11430 1
* 1307 17
spec 12193 17 12194
* 69 17
= 11436 798
refl 12462
law 12464
subst 12463 69 1307 12328 12465
= 1 11436
* 934 1
* 112 70
= 12468 12469
spec 10980 5 10981
spec 12470 17 12471
subst 12467 12462 12455 12472 12465
subst 12459 12462 12460 12466 12473
subst 12459 12460 12054 12461 12474
refl 12456
law 12476
subst 12458 12455 12054 12475 12477
* 6282 1307
spec 12171 1307 12172
* 70 1307
* 148 10735
= 12482 10736
refl 12481
law 12484
subst 12483 70 6282 12179 12485
= 1 12482
spec 12154 1307 12184
subst 12487 12481 12441 12488 12485
subst 12454 12481 12479 12486 12489
subst 12454 12479 12456 12480 12490
subst 12454 12456 12055 12478 12491
refl 12442
law 12493
subst 12453 12441 12055 12492 12494
subst 12445 12446 12070 12451 12495
+ 12427 1
* 112 12497
+ 12443 882
= 12498 12499
spec 10950 12423 10951
spec 12500 5 12501
subst 12440 12442 12070 12496 12502
refl 12437
law 12504
subst 12439 12432 12070 12503 12505
+ 1 12434
= 12435 12507
refl 12433
law 12509
subst 12508 70 6282 12179 12510
subst 12436 12437 12076 12506 12511
spec 10950 1 10951
spec 10131 12424 12513
subst 12431 12433 12076 12512 12514
subst 12431 12076 12057 12093 12515
= 12050 882
= 12049 1
+ 12424 1
+ 12428 5
= 12520 1
+ 12423 13
+ 12427 8
+ 5 12497
= 12523 12524
* 17 10758
+ 12526 8
+ 12526 1
+ 5 12528
= 12527 12529
all 12530
spec 34 12423 1923
spec 12531 1 12532
spec 12525 5 12533
+ 12423 8
+ 12427 18
= 12536 12497
refl 12535
law 12538
subst 12537 8 13 10321 12539
+ 12428 1
+ 12427 25
= 12541 12542
+ 12526 5
+ 12544 1
= 12545 12527
all 12546
spec 23 12423 1923
spec 12547 5 12548
spec 12543 1 12549
subst 12521 12535 12522 12540 12550
subst 12521 12522 12425 12534 12551
= 12049 13
= 12048 1
* 5 12064
* 17 12067
= 12556 1
+ 5 12423
spec 9468 12423 9469
* 5 6282
+ 10115 12560
* 17 355
+ 10118 12562
= 12563 1
+ 5 12560
+ 17 12562
= 12566 25
= 12562 1
* 64 17
spec 11050 17 11051
* 59 17
* 69 112
= 12572 798
refl 12571
law 12574
subst 12573 59 64 12147 12575
= 1 12572
spec 84 17 12157
subst 12577 12571 12560 12578 12575
subst 12568 12571 12569 12576 12579
subst 12568 12569 12423 12570 12580
refl 12565
law 12582
subst 12567 12560 12423 12581 12583
+ 1 12562
= 12563 12585
refl 12561
law 12587
subst 12586 10115 5 5488 12588
subst 12564 12565 12558 12584 12589
spec 10147 6282 10148
subst 12557 12561 12558 12590 12591
subst 12557 12558 12424 12559 12592
= 12048 70
refl 980
law 12595
subst 12594 979 12064 12298 12596
subst 12554 12555 12424 12593 12597
refl 981
law 12599
subst 12553 980 12424 12598 12600
subst 12518 12519 12425 12552 12601
refl 982
law 12603
subst 12517 981 12425 12602 12604
subst 12422 12426 12057 12516 12605
refl 983
law 12607
subst 12421 982 12057 12606 12608
subst 12052 12403 12340 12420 12609
subst 12052 12340 12058 12402 12610
subst 12052 12058 985 12339 12611
gen 12612
gen 12613
gen 12614
mp 989 12046 12615
intro 12616
* 7495 5
* 8144 1
s 12619
= 12618 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
= 58 252
imp 12628 89
all 12629
spec 8930 193 1923
spec 483 1 1923
mp 483 12631 12632
imp 1117 186
imp 8773 12634
spec 11707 17 11708
spec 12635 112 12636
+ 193 5
= 12638 17
spec 998 5 1923
+ 6 17
= 12641 1
+ 51 13
+ 168 5
= 1 12644
= 12644 1
+ 5725 5
= 12647 1
+ 51 18
= 12649 304
refl 11566
law 12651
subst 12650 8 13 10321 12652
+ 5725 1
+ 51 25
= 12654 12655
spec 12102 5 12103
spec 12656 1 12657
subst 12648 11566 12643 12653 12658
= 12644 13
= 168 1
+ 5 51
spec 9468 51 9469
= 1 5753
= 5753 1
+ 5 0
s 12666
= 5761 193
add0 5
law 12669
refl 12667
law 12671
subst 12668 12666 5 12670 12672
addS 5 0
law 12674
subst 12665 12667 6 12673 12675
refl 12662
law 12677
subst 12664 12662 6 12676 12678
subst 12661 12662 10279 12663 12679
refl 7
law 12681
subst 12660 6 10279 12680 12682
subst 12646 12100 12643 12659 12683
subst 12645 7 12643 12684 12682
+ 304 5
spec 12102 1 12103
spec 12101 5 12687
= 12641 42
= 6 1
+ 1 51
spec 15 1 1923
spec 14 51 12692
= 1 12662
= 12662 1
+ 1 0
s 12696
= 12667 193
add0 1
law 12699
refl 12697
law 12701
subst 12698 12696 1 12700 12702
addS 1 0
law 12704
subst 12695 12697 193 12703 12705
refl 12691
law 12707
subst 12694 12691 193 12706 12708
subst 12690 12691 304 12693 12709
refl 12638
law 12711
subst 12689 193 304 12710 12712
subst 12642 12686 12643 12688 12713
subst 12642 12643 7 12685 12714
subst 12642 7 17 1923 12715
mp 12639 12640 12716
intro 12717
mp 1000 12637 12718
mp 3515 12719 1923
mp 6420 12633 12720
* 9071 5
s 11969
= 12722 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
* 7495 1
* 7494 7494
* 7494 12732
s 12733
= 12731 12734
imp 12735 89
all 12736
= 304 7494
imp 12738 89
all 12739
imp 12740 89
spec 932 957 1923
= 304 421
imp 12743 89
all 12744
imp 12745 89
imp 308 12746
imp 9639 12747
spec 816 168 1923
spec 12748 252 12749
mp 6673 12750 9670
mp 2006 12751 1923
mp 12741 12742 12752
* 531 400
s 12754
* 12755 5
s 11954
= 12756 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
* 420 17
* 420 9070
* 12765 12766
+ 12767 5
* 9071 12768
= 12769 12723
imp 12770 89
all 12771
imp 12772 89
* 329 7494
* 3671 12774
+ 12775 1
spec 12762 12776 1923
* 7495 12776
* 8144 12775
s 12779
= 12778 12780
spec 12771 12775 1923
= 12769 1
* 7495 12775
+ 12784 12731
* 9071 12767
+ 12786 12722
= 12787 1
+ 12784 12734
* 9070 9070
* 9070 12790
s 12791
+ 12786 12792
= 12793 1
* 1070 12775
s 12795
+ 12784 12796
* 8057 12767
s 12798
+ 12786 12799
= 12800 1
+ 7495 1070
* 12802 12775
s 12803
+ 9071 8057
* 12805 12767
s 12806
* 1 12767
s 12808
= 12807 12809
= 1 8173
= 8173 1
+ 329 168
* 12813 395
s 12814
+ 420 329
* 12816 309
s 12817
= 12818 1
+ 7494 1070
s 12820
= 1 12805
+ 9071 1
+ 9070 1
s 12824
= 12823 12825
spec 11 7494 1923
spec 12826 1070 12827
refl 12802
law 12829
subst 12822 12802 12821 12828 12830
= 12818 193
* 12816 1
+ 600 616
= 12833 12834
+ 531 5
* 12836 1
* 531 1
+ 12838 59
= 12837 12839
all 12840
spec 80 329 1923
spec 12841 168 12842
spec 12835 395 12843
refl 12815
law 12845
subst 12832 12814 12820 12844 12846
subst 12819 12821 12802 12831 12847
s 4162
= 8173 12849
+ 329 17
s 12851
= 1 12816
addS 329 17
law 12854
refl 12813
law 12856
subst 12853 12813 12852 12855 12857
= 531 193
+ 420 112
= 1 12860
refl 12851
law 12862
subst 12861 12851 127 1923 12863
refl 420
law 12865
subst 12859 127 12851 12864 12866
subst 10290 12852 12813 12858 12867
refl 8144
law 12869
subst 12850 420 12813 12868 12870
subst 12812 12815 12802 12848 12871
subst 12811 8144 12802 12872 12870
refl 12804
law 12874
subst 12810 12802 8144 12873 12875
+ 12784 12795
s 12877
+ 12786 12798
s 12879
= 12880 193
= 1 12806
* 12805 1
* 9071 1
* 8057 1
+ 12884 12885
= 12883 12886
+ 12755 5
* 12888 1
* 12755 1
+ 12890 59
= 12889 12891
all 12892
spec 80 7495 1923
spec 12893 1070 12894
spec 12887 12775 12895
refl 12803
law 12897
subst 12882 12803 12877 12896 12898
refl 12878
law 12900
subst 12881 12877 12803 12899 12901
addS 12784 12795
law 12903
subst 12801 12878 12804 12902 12904
subst 12801 12804 12780 12876 12905
+ 12786 193
= 12793 12907
= 1 12798
= 12798 1
* 168 3671
* 395 12774
* 12911 12912
* 309 12766
* 1 12914
= 12915 12791
* 329 12765
= 1 12917
= 12917 1
* 168 5
* 329 12920
* 329 17
* 420 12922
= 12923 600
refl 12921
law 12925
subst 12924 12920 395 1923 12926
+ 12427 355
+ 1307 12928
+ 5 12929
= 1 12923
= 12923 1
+ 5 1307
* 5727 12933
* 5783 10740
= 12935 1
+ 12933 12928
+ 10740 1
+ 17 12119
= 12938 12939
spec 10021 1307 10022
spec 12940 12928 12941
* 51 12933
* 112 12933
+ 12943 12944
* 51 10740
* 127 10740
+ 12946 12947
= 12948 1
+ 12933 12944
+ 10740 12947
= 12951 12938
= 12947 1
+ 355 12427
+ 1 7225
= 12087 12955
spec 15 355 1923
spec 12956 12427 12957
* 112 1307
+ 148 12959
* 127 10735
+ 146 12961
= 12962 1
+ 355 12959
+ 7225 12961
= 12965 12087
= 12961 1
* 5 934
* 17 5411
= 12969 70
refl 12968
law 12971
subst 12970 934 10735 11137 12972
* 355 17
* 7225 1
* 17 5023
= 12975 12976
spec 12155 112 12156
spec 12977 17 12978
* 148 17
* 146 112
= 12981 798
refl 12980
law 12983
subst 12982 148 355 11465 12984
= 1 12981
* 146 1
* 127 70
= 12987 12988
spec 5674 5 5675
spec 12989 17 12990
subst 12986 12980 12959 12991 12984
subst 12967 12980 12974 12985 12992
subst 12967 12974 12968 12979 12993
subst 12967 12968 12427 12973 12994
refl 12964
law 12996
subst 12966 12959 12427 12995 12997
+ 1 12961
= 12962 12999
refl 12960
law 13001
subst 13000 148 355 11465 13002
subst 12963 12964 12954 12998 13003
* 127 25
+ 146 5023
= 13005 13006
* 252 8
+ 5670 5028
= 13008 13009
all 13010
spec 74 112 1923
spec 13011 5 13012
spec 13007 1307 13013
subst 12953 12960 12954 13004 13014
subst 12953 12954 12928 12958 13015
refl 12950
law 13017
subst 12952 12944 12928 13016 13018
+ 1 12947
= 12948 13020
= 12946 1
* 51 1307
+ 218 13023
+ 7390 11510
= 13025 1
+ 5 13023
+ 17 11510
= 13028 25
spec 56 1307 1923
refl 13027
law 13031
subst 13029 13023 1307 13030 13032
+ 1 11510
= 13025 13034
refl 13024
law 13036
subst 13035 218 5 11524 13037
subst 13026 13027 12933 13033 13038
spec 11531 1307 11537
subst 13022 13024 12933 13039 13040
refl 12945
law 13042
subst 13021 12943 12933 13041 13043
subst 12949 12950 12937 13019 13044
spec 11630 12933 11631
subst 12936 12945 12937 13045 13046
subst 12936 12937 12930 12942 13047
* 5727 12920
* 5783 12922
= 13050 11628
= 12922 1
* 5725 5
* 5727 17
= 13054 1
+ 218 69
+ 7390 934
= 13057 1
+ 5 69
+ 17 934
= 13060 25
refl 13059
law 13062
subst 13061 69 1307 12328 13063
= 13057 12452
refl 13056
law 13066
subst 13065 218 5 11524 13067
subst 13058 13059 12933 13064 13068
= 11610 11613
spec 10283 17 10284
spec 13070 5 13071
subst 13055 13056 12933 13069 13072
= 12922 6282
refl 12920
law 13075
subst 13074 168 5725 5773 13076
subst 13052 13053 12933 13073 13077
refl 13049
law 13079
subst 13051 12920 12933 13078 13080
* 1 12922
= 12923 13082
subst 13083 329 5727 11111 12926
subst 12932 13049 12934 13081 13084
subst 12932 12934 12930 13048 13085
subst 12931 12921 12930 13086 12926
+ 5 355
* 5725 13088
+ 17 7225
* 5727 13090
= 13091 1
+ 1307 12427
+ 13088 13093
+ 10735 12526
+ 13090 13095
= 13096 1
+ 355 13093
+ 5 13098
+ 7225 13095
+ 17 13100
= 13101 25
= 13100 1
+ 1307 12954
+ 7225 12526
+ 10735 13105
= 13106 12119
refl 13104
law 13108
subst 13107 12954 12928 12958 13109
+ 7225 12119
+ 10735 12087
= 13111 13112
+ 1219 8
+ 1219 1
+ 5 13115
= 13114 13116
all 13117
spec 34 355 1923
spec 13118 1307 13119
spec 13113 12427 13120
subst 13103 13104 12929 13110 13121
refl 13099
law 13123
subst 13102 13098 12929 13122 13124
+ 13090 1
+ 17 12087
= 13126 13127
spec 10021 355 10022
spec 13128 13093 13129
subst 13097 13099 12930 13125 13130
* 51 13088
* 17 13088
+ 13132 13133
* 51 13090
* 112 13090
+ 13135 13136
= 13137 1
+ 13088 13133
+ 13090 13136
= 13140 13126
= 13136 1
+ 69 12562
* 112 7225
+ 934 13144
= 13145 1
+ 1307 12562
+ 10735 13144
= 13148 12119
= 13144 1
* 1307 112
spec 12193 112 12194
* 934 127
= 13153 5659
refl 12572
law 13155
subst 13154 69 1307 12328 13156
= 1 13153
spec 12470 112 12471
subst 13158 12572 12562 13159 13156
subst 13150 12572 13151 13157 13160
subst 13150 13151 12427 13152 13161
refl 13147
law 13163
subst 13149 12562 12427 13162 13164
+ 1 13144
= 13145 13166
refl 13143
law 13168
subst 13167 69 1307 12328 13169
subst 13146 13147 13093 13165 13170
* 112 25
+ 934 882
= 13172 13173
spec 10950 5 10951
spec 13174 355 13175
subst 13142 13143 13093 13171 13176
refl 13139
law 13178
subst 13141 13133 13093 13177 13179
+ 1 13136
= 13137 13181
= 13135 1
+ 218 12230
* 51 7225
+ 7390 13185
= 13186 1
+ 5 12230
+ 17 13185
= 13189 25
spec 56 355 1923
refl 13188
law 13192
subst 13190 12230 355 13191 13193
+ 1 13185
= 13186 13195
refl 13184
law 13197
subst 13196 218 5 11524 13198
subst 13187 13188 13088 13194 13199
spec 11531 355 11537
subst 13183 13184 13088 13200 13201
refl 13134
law 13203
subst 13182 13132 13088 13202 13204
subst 13138 13139 13094 13180 13205
spec 13070 13088 13071
subst 13092 13134 13094 13206 13207
subst 13092 13094 12930 13131 13208
* 5725 3671
* 5727 12765
= 13211 11610
= 12765 1
* 5727 5
* 5783 17
= 13215 1
+ 218 148
+ 7390 146
= 13218 1
+ 5 148
+ 17 146
= 13221 25
refl 13220
law 13223
subst 13222 148 355 11465 13224
+ 1 146
= 13218 13226
refl 13217
law 13228
subst 13227 218 5 11524 13229
subst 13219 13220 13088 13225 13230
spec 11630 5 11631
subst 13216 13217 13088 13231 13232
= 12765 6282
refl 3671
law 13235
subst 13234 329 5727 11111 13236
subst 13213 13214 13088 13233 13237
refl 13210
law 13239
subst 13212 3671 13088 13238 13240
* 1 12765
= 12917 13242
refl 12911
law 13244
subst 13243 168 5725 5773 13245
subst 12919 13210 13089 13241 13246
subst 12919 13089 12930 13209 13247
subst 12919 12930 12921 13087 13248
subst 12919 12921 7494 12927 13249
subst 12918 12911 7494 13250 13245
* 9070 1
= 13252 12791
= 1 12914
= 12914 1
* 395 329
* 13256 7494
* 309 420
* 13258 9070
* 1 9070
= 13259 13260
* 309 1
= 13262 4162
spec 66 395 1923
spec 13263 329 13264
refl 13257
law 13266
subst 13261 13256 7494 13265 13267
= 1 13259
* 13258 1
* 309 600
= 13270 13271
* 400 5
* 13273 1
* 400 59
= 13274 13275
all 13276
spec 86 395 1923
spec 13277 329 13278
spec 13272 7494 13279
subst 13269 13257 12912 13280 13267
subst 13255 13257 12732 13268 13281
refl 12912
law 13283
subst 13254 12912 12732 13282 13284
refl 12733
law 13286
subst 13253 12732 12912 13285 13287
subst 12916 7494 12911 13251 13288
* 12765 1
* 8057 13290
* 12917 13262
= 13291 13292
* 8103 59
* 400 1
* 421 13295
= 13294 13296
all 13297
* 531 17
* 13299 59
* 532 70
= 13300 13301
all 13302
all 13303
spec 940 168 1923
spec 13304 395 13305
spec 13298 3671 13306
spec 13293 12774 13307
subst 12910 12913 12733 13289 13308
refl 12795
law 13310
subst 12909 12795 12733 13309 13311
refl 12789
law 13313
subst 12908 12733 12795 13312 13314
subst 12794 12797 12780 12906 13315
+ 12786 1
= 12787 13317
refl 12785
law 13319
subst 13318 12731 12734 1923 13320
subst 12788 12789 12780 13316 13321
+ 12767 1
* 9071 13323
+ 12786 12884
= 13324 13325
* 12755 8
+ 12756 12890
= 13327 13328
all 13329
spec 74 7495 1923
spec 13330 12775 13331
spec 13326 1 13332
subst 12783 12785 12780 13322 13333
mp 12781 12782 13334
intro 13335
mp 12773 12777 13336
intro 13337
mp 12764 1923 13338
intro 13339
gen 13340
mp 12737 12753 13341
intro 13342
dne 13343
mp 12730 1923 13344
intro 13345
gen 13346
mp 12630 12721 13347
intro 13348
dne 13349
mp 12627 1923 13350
intro 13351
gen 13352
mp 291 1923 13353
intro 13354
dne 13355
intro 13356
intro 13357
intro 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 978 12617 13364
intro 13365
* 5411 69
= 13367 1
* 112 83
* 112 69
* 127 13370
= 13371 1
* 112 11049
* 146 148
= 1 13374
spec 12989 70 12990
refl 936
law 13377
subst 13375 936 13373 13376 13378
= 13371 5023
= 13370 1
* 17 148
= 1 13382
= 13382 1
= 13382 70
refl 11049
law 13386
subst 13385 70 6282 12179 13387
subst 13384 12560 12423 12581 13388
subst 13383 11049 12423 13389 13387
* 17 64
= 12959 1
* 1 69
= 12968 59
refl 13393
law 13395
subst 13394 69 1307 12328 13396
* 6282 5
spec 12171 5 12172
* 70 5
= 12980 6282
refl 13400
law 13402
subst 13401 70 6282 12179 13403
= 1 12980
spec 12154 5 12184
subst 13405 13400 13391 13406 13403
subst 13392 13400 13398 13404 13407
subst 13392 13398 13393 13399 13408
subst 13392 13393 12423 13397 13409
= 13370 882
refl 83
law 13412
subst 13411 59 64 12147 13413
subst 13381 13391 12423 13410 13414
subst 13381 12423 11049 13390 13415
refl 13369
law 13417
subst 13380 83 11049 13416 13418
subst 13372 13373 936 13379 13419
spec 11445 59 11446
subst 13368 13369 936 13420 13421
gen 13422
gen 13423
gen 13424
gen 13425
mp 941 13366 13426
intro 13427
spec 923 1 1923
mp 308 13429 1923
* 168 1
* 17 12053
s 13432
= 13431 13433
imp 13434 89
all 13435
imp 13436 89
s 59
* 6 13438
= 13439 927
spec 13435 13438 1923
s 64
* 193 13442
* 1 1
* 1 13444
s 13445
= 13443 13446
* 6 5
s 13448
* 6535 13449
= 13450 1
+ 13444 13445
+ 13444 13452
+ 13444 13453
+ 1 13454
+ 1 13455
+ 1 13456
+ 51 13457
+ 51 13458
* 193 193
* 193 13460
s 13461
* 6 6
* 6 13463
s 13464
= 1 13465
= 13465 1
+ 13458 51
+ 925 926
+ 925 13469
+ 925 13470
+ 5 13471
+ 5 13472
+ 5 13473
+ 51 13474
+ 13475 51
= 13476 1
+ 13457 51
+ 51 13478
+ 13474 51
+ 51 13480
= 13481 304
= 13480 1
+ 51 13456
+ 1 13484
spec 11567 13456 11569
+ 13456 51
+ 1 13487
+ 13473 51
+ 5 13489
= 13490 8
= 13489 1
+ 51 13455
+ 1 13493
spec 11567 13455 11569
+ 13455 51
+ 1 13496
+ 13472 51
+ 5 13498
= 13499 8
= 13498 1
+ 51 13454
+ 1 13502
spec 11567 13454 11569
+ 13454 51
+ 1 13505
+ 13471 51
+ 5 13507
= 13508 8
= 13507 1
+ 51 13453
+ 13444 13511
+ 925 304
+ 925 1
+ 51 13514
= 13513 13515
+ 12053 8
+ 12053 1
+ 5 13518
= 13517 13519
all 13520
spec 34 13444 1923
spec 13521 51 13522
spec 13516 13453 13523
+ 13453 51
+ 13444 13525
+ 13470 51
+ 925 13527
= 13528 13514
= 13527 1
+ 51 13452
+ 13444 13531
spec 13516 13452 13523
+ 13452 51
+ 13444 13534
+ 13469 51
+ 925 13536
= 13537 13514
= 13536 1
+ 51 13445
+ 13444 13540
spec 13516 13445 13523
+ 13445 51
+ 13444 13543
+ 926 51
+ 925 13545
= 13546 13514
+ 926 1
+ 1 926
= 13548 13549
spec 15 13445 1923
spec 13550 51 13551
refl 13544
law 13553
subst 13547 13543 13540 13552 13554
+ 13469 1
+ 925 13548
= 13556 13557
+ 12053 5
+ 13559 1
= 13560 13517
all 13561
spec 23 13444 1923
spec 13562 13445 13563
spec 13558 51 13564
subst 13539 13544 13541 13555 13565
subst 13539 13541 13531 13542 13566
refl 13535
law 13568
subst 13538 13534 13531 13567 13569
+ 13470 1
+ 925 13556
= 13571 13572
spec 13562 13452 13563
spec 13573 51 13574
subst 13530 13535 13532 13570 13575
subst 13530 13532 13511 13533 13576
refl 13526
law 13578
subst 13529 13525 13511 13577 13579
+ 13471 1
+ 925 13571
= 13581 13582
spec 13562 13453 13563
spec 13583 51 13584
subst 13510 13526 13512 13580 13585
subst 13510 13512 13502 13524 13586
refl 13506
law 13588
subst 13509 13505 13502 13587 13589
+ 13472 1
+ 5 13581
= 13591 13592
spec 22 13454 10063
spec 13593 51 13594
subst 13501 13506 13503 13590 13595
subst 13501 13503 13493 13504 13596
refl 13497
law 13598
subst 13500 13496 13493 13597 13599
+ 13473 1
+ 5 13591
= 13601 13602
spec 22 13455 10063
spec 13603 51 13604
subst 13492 13497 13494 13600 13605
subst 13492 13494 13484 13495 13606
refl 13488
law 13608
subst 13491 13487 13484 13607 13609
+ 13474 1
+ 5 13601
= 13611 13612
spec 22 13456 10063
spec 13613 51 13614
subst 13483 13488 13485 13610 13615
subst 13483 13485 13458 13486 13616
refl 13479
law 13618
subst 13482 13478 13458 13617 13619
+ 13475 1
+ 51 13611
= 13621 13622
spec 12102 13457 12103
spec 13623 51 13624
subst 13477 13479 13459 13620 13625
s 13458
= 1 13476
+ 13458 0
s 13629
+ 13475 0
s 13631
= 13632 193
add0 13458
law 13634
refl 13630
law 13636
subst 13633 13629 13458 13635 13637
addS 13458 0
law 13639
subst 13477 13630 13627 13638 13640
refl 13468
law 13642
subst 13628 13468 13627 13641 13643
= 13465 193
= 13464 1
+ 1 13444
+ 1 13647
+ 51 13648
* 304 13649
+ 5 925
+ 5 13651
+ 51 13652
* 10279 13653
= 13654 1
+ 1 13453
+ 13649 13656
+ 5 13470
+ 13653 13658
= 13659 1
+ 13648 13656
+ 51 13661
+ 13652 13658
+ 51 13663
= 13664 304
= 13663 1
+ 13647 13656
+ 1 13667
+ 13651 13658
+ 5 13669
= 13670 8
= 13669 1
+ 13444 13656
+ 1 13673
+ 925 13658
+ 5 13675
= 13676 8
+ 925 8
+ 5 13514
= 13678 13679
spec 13521 1 13522
spec 13680 13453 13681
refl 13674
law 13683
subst 13677 13673 13455 13682 13684
+ 13651 1
= 13686 13679
spec 22 13444 10063
spec 13687 13656 13688
subst 13672 13674 13456 13685 13689
refl 13668
law 13691
subst 13671 13667 13456 13690 13692
+ 13652 1
+ 5 13686
= 13694 13695
spec 22 13647 10063
spec 13696 13656 13697
subst 13666 13668 13457 13693 13698
refl 13662
law 13700
subst 13665 13661 13457 13699 13701
+ 13653 1
+ 51 13694
= 13703 13704
spec 12102 13648 12103
spec 13705 13656 13706
subst 13660 13662 13458 13702 13707
* 51 13649
* 1 13649
+ 13709 13710
* 51 13653
* 5 13653
+ 13712 13713
= 13714 1
+ 13649 13710
+ 13653 13713
= 13717 13703
= 13713 1
* 1 13648
+ 52 13720
* 5 13652
+ 10115 13722
= 13723 1
+ 1 13720
+ 5 13722
= 13726 8
= 13722 1
* 1 13647
+ 13444 13729
* 5 13651
+ 925 13731
= 13732 13514
* 5 8
+ 925 59
= 13734 13735
spec 73 1 10168
spec 13736 13444 13737
refl 13730
law 13739
subst 13733 13729 13452 13738 13740
spec 13736 13647 13737
subst 13728 13730 13453 13741 13742
refl 13725
law 13744
subst 13727 13720 13453 13743 13745
+ 1 13722
= 13723 13747
refl 13721
law 13749
subst 13748 52 1 10176 13750
subst 13724 13725 13656 13746 13751
spec 10183 13648 10184
subst 13719 13721 13656 13752 13753
refl 13716
law 13755
subst 13718 13710 13656 13754 13756
+ 1 13713
= 13714 13758
= 13712 1
* 51 13648
+ 12227 13761
* 51 13652
+ 12227 13763
= 13764 1
+ 51 13761
+ 51 13763
= 13767 304
= 13763 1
* 51 13647
+ 55 13770
* 51 13651
+ 218 13772
= 13773 1
+ 1 13770
+ 5 13772
= 13776 8
= 13772 1
* 51 13444
+ 55 13779
* 51 925
+ 218 13781
= 13782 1
+ 1 13779
+ 5 13781
= 13785 8
spec 56 13444 1923
refl 13784
law 13788
subst 13786 13779 13444 13787 13789
+ 1 13781
= 13782 13791
refl 13780
law 13793
subst 13792 55 1 10665 13794
subst 13783 13784 13647 13790 13795
spec 11535 1 11536
spec 11534 13444 13797
subst 13778 13780 13647 13796 13798
refl 13775
law 13800
subst 13777 13770 13647 13799 13801
+ 1 13772
= 13773 13803
refl 13771
law 13805
subst 13804 55 1 10665 13806
subst 13774 13775 13648 13802 13807
spec 11534 13647 13797
subst 13769 13771 13648 13808 13809
refl 13766
law 13811
subst 13768 13761 13648 13810 13812
+ 1 13763
= 13764 13814
refl 13762
law 13816
subst 13815 12227 51 12242 13817
subst 13765 13766 13649 13813 13818
spec 12249 13648 12250
subst 13760 13762 13649 13819 13820
refl 13711
law 13822
subst 13759 13709 13649 13821 13823
subst 13715 13716 13657 13757 13824
spec 10283 1 10284
spec 10282 13649 13826
subst 13655 13711 13657 13825 13827
subst 13655 13657 13458 13708 13828
* 304 13460
* 10279 13463
= 13831 10280
= 13463 1
* 304 304
* 10279 10279
= 13835 1
+ 304 13647
spec 12101 13647 12687
* 1 304
+ 12247 13839
* 51 10279
* 5 10279
+ 13841 13842
= 13843 1
+ 304 13839
+ 10279 13842
= 13846 12100
= 13842 1
+ 52 13444
+ 10115 925
+ 1 925
= 13850 13851
refl 13849
law 13853
subst 13852 52 1 10176 13854
spec 10183 1 10184
subst 13848 13849 13647 13855 13856
refl 13845
law 13858
subst 13847 13839 13647 13857 13859
+ 1 13842
= 13843 13861
= 13841 1
+ 12227 218
= 13864 1
+ 51 55
+ 51 218
= 13867 304
refl 13866
law 13869
subst 13868 55 1 10665 13870
+ 1 218
= 13864 13872
refl 12248
law 13874
subst 13873 12227 51 12242 13875
subst 13865 13866 304 13871 13876
spec 12249 1 12250
subst 13863 12248 304 13877 13878
refl 13840
law 13880
subst 13862 12247 304 13879 13881
subst 13844 13845 13837 13860 13882
spec 10282 304 13826
subst 13836 13840 13837 13883 13884
subst 13836 13837 13649 13838 13885
* 304 193
* 10279 6
= 13888 10280
refl 13887
law 13890
subst 13889 193 304 12710 13891
* 1 6
= 13463 13893
refl 13460
law 13895
subst 13894 193 304 12710 13896
subst 13833 13887 13834 13892 13897
subst 13833 13834 13649 13886 13898
refl 13830
law 13900
subst 13832 13460 13649 13899 13901
* 1 13463
= 13464 13903
refl 13461
law 13905
subst 13904 193 304 12710 13906
subst 13646 13830 13650 13902 13907
subst 13646 13650 13458 13829 13908
refl 13462
law 13910
subst 13645 13461 13458 13909 13911
subst 13467 13627 13468 13644 13912
subst 13467 13468 13459 13626 13913
subst 13466 13462 13459 13914 13911
+ 51 304
+ 51 13647
* 13916 13917
+ 51 10279
+ 51 13651
* 13919 13920
= 13921 1
+ 1 13656
+ 51 13923
+ 13917 13924
+ 5 13658
+ 51 13926
+ 13920 13927
= 13928 1
+ 13647 13924
+ 51 13930
+ 13651 13927
+ 51 13932
= 13933 304
= 13932 1
+ 13444 13924
+ 1 13936
+ 925 13927
+ 5 13938
= 13939 8
= 13938 1
+ 13444 13923
+ 51 13942
+ 925 13926
+ 51 13944
= 13945 304
= 13944 1
spec 13680 13656 13681
subst 13947 13674 13456 13685 13948
refl 13943
law 13950
subst 13946 13942 13456 13949 13951
spec 13516 13923 13523
subst 13941 13943 13484 13952 13953
refl 13937
law 13955
subst 13940 13936 13484 13954 13956
spec 13687 13924 13688
subst 13935 13937 13485 13957 13958
subst 13935 13485 13458 13486 13959
refl 13931
law 13961
subst 13934 13930 13458 13960 13962
+ 13920 1
+ 51 13686
= 13964 13965
spec 12102 13647 12103
spec 13966 13924 13967
subst 13929 13931 13459 13963 13968
* 51 13917
* 304 13917
+ 13970 13971
* 51 13920
* 10279 13920
+ 13973 13974
= 13975 1
+ 13917 13971
+ 13920 13974
= 13978 13964
= 13974 1
+ 1 13452
+ 13917 13981
+ 5 13469
+ 13920 13983
= 13984 1
+ 13647 13981
+ 51 13986
+ 13651 13983
+ 51 13988
= 13989 304
= 13988 1
+ 13444 13981
+ 1 13992
+ 925 13983
+ 5 13994
= 13995 8
spec 13680 13452 13681
refl 13993
law 13998
subst 13996 13992 13656 13997 13999
spec 13687 13981 13688
subst 13991 13993 13923 14000 14001
refl 13987
law 14003
subst 13990 13986 13923 14002 14004
spec 13966 13981 13967
subst 13985 13987 13924 14005 14006
* 1 13917
+ 13970 14008
* 5 13920
+ 13973 14010
= 14011 1
+ 13917 14008
+ 13920 14010
= 14014 13964
= 14010 1
+ 52 13729
+ 10115 13731
= 14018 1
+ 1 13729
+ 5 13731
= 14021 8
refl 14020
law 14023
subst 14022 13729 13452 13738 14024
+ 1 13731
= 14018 14026
refl 14017
law 14028
subst 14027 52 1 10176 14029
subst 14019 14020 13981 14025 14030
spec 10183 13647 10184
subst 14016 14017 13981 14031 14032
refl 14013
law 14034
subst 14015 14008 13981 14033 14035
+ 1 14010
= 14011 14037
= 13973 1
+ 12227 13770
+ 12227 13772
= 14041 1
+ 51 13770
+ 51 13772
= 14044 304
refl 14043
law 14046
subst 14045 13770 13647 13799 14047
= 14041 13803
refl 14040
law 14050
subst 14049 12227 51 12242 14051
subst 14042 14043 13917 14048 14052
spec 12249 13647 12250
subst 14039 14040 13917 14053 14054
refl 14009
law 14056
subst 14038 13970 13917 14055 14057
subst 14012 14013 13982 14036 14058
spec 10282 13917 13826
subst 13980 14009 13982 14059 14060
subst 13980 13982 13924 14007 14061
refl 13977
law 14063
subst 13979 13971 13924 14062 14064
+ 1 13974
= 13975 14066
refl 13972
law 14068
subst 14067 13970 13917 14055 14069
subst 13976 13977 13925 14065 14070
* 13919 1
+ 55 10280
= 14072 14073
spec 10283 304 10284
spec 14074 13917 14075
subst 13922 13972 13925 14071 14076
subst 13922 13925 13459 13969 14077
* 193 1
s 14079
* 13916 14080
* 13919 13449
= 14082 14072
= 13449 1
+ 13647 51
+ 13651 51
= 14086 1
+ 51 13444
+ 1 14088
spec 11567 13444 11569
+ 13444 51
+ 1 14091
+ 925 51
+ 5 14093
= 14094 8
= 13514 13851
spec 15 13444 1923
spec 14096 51 14097
refl 14092
law 14099
subst 14095 14091 14088 14098 14100
spec 13687 51 13688
subst 14087 14092 14089 14101 14102
subst 14087 14089 13917 14090 14103
s 13647
= 1 14086
+ 13647 0
s 14107
+ 13651 0
s 14109
= 14110 193
add0 13647
law 14112
refl 14108
law 14114
subst 14111 14107 13647 14113 14115
addS 13647 0
law 14117
subst 14087 14108 14105 14116 14118
refl 14085
law 14120
subst 14106 14085 14105 14119 14121
= 13449 193
= 13448 1
* 304 1
* 10279 5
= 14126 1
+ 55 13444
+ 218 925
= 14129 13851
refl 14128
law 14131
subst 14130 55 1 10665 14132
spec 10282 1 13826
subst 14127 14128 13647 14133 14134
= 13448 64
refl 14079
law 14137
subst 14136 193 304 12710 14138
subst 14124 14125 13647 14135 14139
refl 14080
law 14141
subst 14123 14079 13647 14140 14142
subst 14084 14105 14085 14122 14143
subst 14084 14085 13917 14104 14144
refl 14081
law 14146
subst 14083 14080 13917 14145 14147
* 1 13449
= 13450 14149
s 193
= 6535 1
+ 304 51
+ 10279 51
= 14154 1
+ 51 12691
+ 51 12662
= 14157 304
refl 14156
law 14159
subst 14158 12691 304 12693 14160
spec 12101 51 12687
subst 14155 14156 13916 14161 14162
s 304
= 1 14154
+ 304 0
s 14166
+ 10279 0
s 14168
= 14169 193
add0 304
law 14171
refl 14167
law 14173
subst 14170 14166 304 14172 14174
addS 304 0
law 14176
subst 14155 14167 14164 14175 14177
refl 14153
law 14179
subst 14165 14153 14164 14178 14180
= 6535 193
refl 14151
law 14183
subst 14182 193 304 12710 14184
subst 14152 14164 14153 14181 14185
subst 14152 14153 13916 14163 14186
* 14151 14080
refl 14188
law 14189
subst 14150 14151 13916 14187 14190
subst 13451 14081 13918 14148 14191
subst 13451 13918 13459 14078 14192
subst 13451 13459 13462 13915 14193
subst 13447 193 5 6389 14194
mp 13440 13441 14195
intro 14196
mp 13437 1923 14197
intro 14198
gen 14199
mp 196 13430 14200
intro 14201
dne 14202
intro 14203
gen 14204
mp 933 13428 14205
intro 14206
mp 308 5000 1923
mp 2972 14208 5007
intro 14209
mp 192 6360 14210
intro 14211
gen 14212
mp 924 14207 14213
intro 14214
imp 1263 908
imp 308 14216
all 14217
imp 14218 912
imp 14219 89
imp 14220 89
imp 308 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 920 14226
all 14227
imp 1306 908
imp 308 14229
all 14230
imp 14231 200
imp 14232 89
imp 14233 89
imp 308 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
ind 920
= 59 168
imp 14241 89
all 14242
imp 14243 89
imp 1306 14244
imp 308 14245
all 14246
imp 102 89
imp 14247 14248
imp 14249 89
imp 14250 89
imp 483 14251
imp 14252 89
spec 14237 193 1923
mp 483 1923 12632
spec 3895 0 4605
mp 308 14256 1923
mp 1306 14257 1923
mp 1302 6511 14258
intro 14259
dne 14260
intro 14261
intro 14262
gen 14263
mp 14247 1923 14264
mp 102 14265 9434
intro 14266
mp 14250 14255 14267
intro 14268
mp 14253 14254 14269
intro 14270
mp 14239 14240 14271
imp 6679 908
imp 308 14273
all 14274
imp 14275 6416
imp 14276 89
imp 14277 89
imp 308 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
* 5 168
= 304 14284
imp 14285 89
all 14286
imp 14287 89
* 17 329
= 59 14289
imp 14290 89
all 14291
imp 14292 89
imp 1263 14293
imp 308 14294
all 14295
= 113 14284
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14296 14301
imp 14302 89
imp 14303 89
imp 14288 14304
imp 14305 89
spec 14281 13893 1923
spec 816 1 1923
spec 815 6 14308
mp 308 14309 1923
mp 1259 14310 6713
mp 14288 1923 14311
= 1 168
imp 14313 89
= 70 112
imp 14315 89
all 14316
imp 14317 89
= 70 148
imp 14319 89
all 14320
imp 14321 89
imp 14318 14322
spec 893 1 1923
spec 892 5 14324
spec 14323 168 14325
imp 562 993
imp 308 14327
spec 14328 1 1923
mp 308 14329 1923
spec 895 17 11935
spec 209 168 11933
mp 1263 14332 1923
mp 14314 14333 1923
mp 628 14331 14334
mp 451 14330 14335
mp 908 14326 14336
mp 14293 1923 14337
intro 14338
= 64 14284
spec 14291 5 1923
= 6282 14289
subst 3636 1 168 1923 3711
* 1 329
= 616 14344
spec 66 168 1923
spec 14345 5 14346
subst 14342 168 1 14343 14347
mp 14340 14341 14348
intro 14349
mp 14293 1923 14350
intro 14351
mp 14314 14339 14352
intro 14353
dne 14354
intro 14355
intro 14356
gen 14357
mp 14296 1923 14358
= 8 14284
imp 14360 89
all 14361
imp 14362 89
spec 1931 13893 1944
mp 121 14364 1923
spec 903 1 1923
spec 902 6 14366
mp 1259 14367 6713
mp 14363 14365 14368
mp 14300 14359 14369
intro 14370
mp 14303 14312 14371
intro 14372
mp 14306 14307 14373
intro 14374
intro 14375
mp 121 1923 1923
intro 14377
intro 14378
mp 913 1923 14379
intro 14380
dne 14381
mp 121 14376 14382
intro 14383
mp 911 1923 1923
intro 14385
intro 14386
mp 913 1923 14387
intro 14388
dne 14389
mp 911 14384 14390
intro 14391
mp 914 1923 1923
intro 14393
intro 14394
mp 916 1923 14395
intro 14396
dne 14397
mp 914 14392 14398
intro 14399
mp 916 1923 8751
intro 14401
dne 14402
mp 308 14400 14403
intro 14404
mp 917 14405 1923
mp 14283 1923 14406
intro 14407
gen 14408
mp 919 1923 14409
intro 14410
dne 14411
intro 14412
gen 14413
mp 14228 14272 14414
gen 14415
mp 922 14215 14416
intro 14417
+ 10118 1
= 14419 69
imp 14420 89
all 14421
imp 14422 89
= 25 10118
imp 14424 89
all 14425
imp 14426 89
= 113 10937
imp 14428 89
all 14429
imp 14430 89
+ 10937 1
= 14432 5
imp 14433 89
all 14434
imp 14435 89
imp 14436 121
imp 14431 14437
spec 3174 10115 3175
spec 14438 59 14439
= 5 10115
spec 4062 10115 4063
= 1 10118
refl 10115
law 14444
subst 14443 10115 5 5488 14445
mp 14441 14442 14446
mp 14427 14440 14447
= 14432 148
imp 14449 89
all 14450
imp 14451 89
imp 308 14452
imp 2825 14453
= 147 5087
imp 14455 89
all 14456
imp 14457 89
imp 108 14458
imp 2871 14459
all 14460
spec 4376 5 4377
spec 14461 51 14462
spec 14454 1 14463
mp 8786 14464 8788
mp 308 14465 1923
mp 14423 14448 14466
intro 14467
gen 14468
gen 14469
mp 904 14418 14470
intro 14471
+ 5753 1
= 14473 12662
imp 14474 89
all 14475
imp 14476 89
= 5808 18
imp 14478 89
all 14479
imp 14480 89
imp 14481 1929
all 14482
spec 166 5 1923
spec 14483 1 14484
spec 164 51 14485
= 169 12662
imp 14487 89
all 14488
imp 14489 89
= 14473 168
imp 14491 89
all 14492
imp 14493 89
+ 5758 1
= 14495 329
imp 14496 89
all 14497
imp 14498 89
= 14495 5
imp 14500 89
all 14501
imp 14502 89
imp 7480 14503
imp 14499 14504
+ 5795 1
= 14506 17
imp 14507 89
all 14508
imp 14509 89
= 14506 5
imp 14511 89
all 14512
imp 14513 89
imp 108 14514
imp 14510 14515
all 14516
spec 125 12662 1923
spec 14517 6 14518
spec 14505 12691 14519
= 12662 6
imp 12665 14503
spec 110 12662 1923
spec 14522 6 14523
refl 6
law 14525
subst 14313 6 10279 12680 14526
subst 12665 10279 6 14527 12663
mp 14521 14524 14528
mp 14494 14520 14529
= 7 12662
imp 14531 89
all 14532
imp 14533 89
= 330 168
imp 14535 89
all 14536
imp 14537 89
imp 186 7480
imp 14538 14539
spec 8845 193 8846
spec 14540 12691 14541
mp 173 14542 1923
= 193 12691
imp 12690 186
spec 110 193 1923
spec 14545 12691 14546
subst 12694 12691 304 12693 12708
subst 12690 304 12691 14548 12710
mp 14544 14547 14549
mp 14534 14543 14550
mp 14490 14530 14551
mp 14477 14486 14552
intro 14553
gen 14554
gen 14555
mp 897 14472 14556
intro 14557
= 5023 934
imp 14559 89
all 14560
imp 14561 89
* 112 64
= 14563 69
spec 14560 64 1923
* 127 1307
= 14566 1
* 882 5
* 5087 17
= 14569 6282
refl 14568
law 14571
subst 14570 882 17 1923 14572
= 1 14569
spec 5669 5 5676
subst 14574 14568 14563 14575 14572
subst 14567 14568 69 14573 14576
mp 14564 14565 14577
intro 14578
mp 14562 1923 14579
intro 14580
gen 14581
mp 885 1923 14582
intro 14583
dne 14584
intro 14585
gen 14586
gen 14587
gen 14588
mp 894 14558 14589
intro 14590
= 7 355
imp 14592 89
all 14593
imp 14594 89
imp 503 505
imp 393 505
= 330 253
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 451 14602
imp 14603 89
imp 14604 89
imp 6069 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 387 14610
imp 495 14611
imp 14612 89
imp 14597 14613
imp 14614 89
imp 14615 89
imp 14596 14616
imp 14617 89
imp 859 14618
imp 204 14619
imp 797 14620
imp 387 14621
imp 495 14622
imp 14601 1712
imp 451 14624
imp 1394 14625
imp 499 14626
imp 1500 14627
all 14628
= 563 310
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 562 14634
imp 14635 89
imp 14636 89
imp 2435 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 499 14642
imp 1798 14643
imp 14644 89
imp 506 14645
imp 14646 89
imp 14647 89
imp 2421 14648
imp 14649 89
imp 6368 14650
imp 451 14651
imp 1765 14652
imp 499 14653
imp 1798 14654
all 14655
all 14656
spec 592 17 1923
spec 14657 1 14658
spec 14629 5 14659
spec 14623 1 14660
mp 383 14661 1923
imp 797 308
imp 1394 308
all 14664
spec 835 17 1923
spec 3893 17 3898
mp 3891 14667 3900
mp 383 14668 1923
mp 499 14666 14669
spec 14665 5 14670
spec 14663 1 14671
mp 831 14672 1923
mp 308 14662 14673
mp 831 14674 1923
mp 92 14675 11668
+ 219 1
= 14677 355
imp 14678 89
all 14679
imp 14680 89
= 7 219
imp 14682 89
all 14683
imp 14684 89
= 169 7391
imp 14686 89
all 14687
imp 14688 89
+ 7391 1
= 14690 5
imp 14691 89
all 14692
imp 14693 89
imp 14694 186
imp 14689 14695
s 55
spec 11707 14697 11708
spec 14696 6282 14698
= 193 14697
spec 14545 14697 14546
= 1 219
= 219 1
= 219 193
refl 14697
law 14705
subst 14704 55 1 10665 14706
subst 14703 193 12691 12709 14707
subst 14703 12691 304 12693 14708
subst 14702 14697 304 14709 14706
subst 12690 304 14697 14710 12710
mp 14700 14701 14711
mp 14685 14699 14712
= 6196 355
imp 14714 89
all 14715
imp 14716 89
= 14677 148
imp 14718 89
all 14719
imp 14720 89
= 14690 146
imp 14722 89
all 14723
imp 14724 89
imp 6212 14694
imp 14725 14726
+ 7353 1
= 14728 17
imp 14729 89
all 14730
imp 14731 89
= 14728 5
imp 14733 89
all 14734
imp 14735 89
imp 108 14736
imp 14732 14737
all 14738
spec 125 14697 1923
spec 14739 70 14740
spec 14727 6282 14741
= 14690 5087
imp 14743 89
all 14744
imp 14745 89
imp 108 14746
imp 387 14747
imp 495 14748
= 14690 5670
imp 14750 89
all 14751
imp 14752 89
imp 108 14753
imp 387 14754
imp 1500 14755
all 14756
= 14690 148
imp 14758 89
all 14759
imp 14760 89
imp 108 14761
imp 387 14762
imp 383 14763
all 14764
all 14765
spec 852 51 1923
spec 14766 17 14767
spec 14757 1 14768
spec 14749 1 14769
mp 383 14770 1923
mp 308 14771 14673
mp 92 14772 11668
mp 14721 14742 14773
spec 6233 6282 6234
mp 12145 14775 12179
mp 14717 14774 14776
mp 14681 14713 14777
mp 14595 14676 14778
intro 14779
intro 14780
gen 14781
gen 14782
gen 14783
mp 881 14591 14784
intro 14785
+ 12765 1
= 14787 148
imp 14788 89
all 14789
imp 14790 89
= 842 12765
imp 14792 89
all 14793
imp 14794 89
= 1405 8438
imp 14796 89
all 14797
imp 14798 89
+ 8438 1
= 14800 5
imp 14801 89
all 14802
imp 14803 89
= 1405 5
imp 14805 89
all 14806
imp 14807 89
imp 14804 14808
imp 14799 14809
= 5572 17
imp 14811 89
all 14812
imp 14813 89
= 5572 5
imp 14815 89
all 14816
imp 14817 89
imp 108 14818
imp 14814 14819
all 14820
spec 125 12047 1923
spec 14821 3671 14822
spec 14810 70 14823
+ 146 51
+ 14825 1
= 14826 12765
imp 14827 89
all 14828
imp 14829 89
= 842 14825
imp 14831 89
all 14832
imp 14833 89
+ 1403 51
= 1405 14835
imp 14836 89
all 14837
imp 14838 89
+ 14835 1
= 14840 5
imp 14841 89
all 14842
imp 14843 89
imp 14844 14808
imp 14839 14845
+ 148 51
spec 14821 14847 14822
spec 14846 3671 14848
= 12047 14847
= 841 1
imp 14851 14808
spec 110 12047 1923
spec 14852 14847 14853
= 1 14825
= 14825 1
spec 12956 51 12957
= 14825 12691
refl 14847
law 14859
subst 14858 148 355 11465 14860
subst 14856 12274 12067 14857 14861
subst 14855 14847 12067 14862 14860
s 355
+ 7225 51
= 1 14865
= 14865 1
+ 7225 0
s 14868
= 14869 193
add0 355
law 14871
refl 12280
law 14873
subst 14870 12279 355 14872 14874
addS 355 0
law 14876
subst 14867 12280 14864 14875 14877
refl 12274
law 14879
subst 14866 12274 14864 14878 14880
= 841 193
refl 12047
law 14883
subst 14882 148 355 11465 14884
subst 14851 14864 12274 14881 14885
subst 14851 12274 12067 14857 14886
subst 14851 12067 14847 14863 14887
mp 14850 14854 14888
mp 14834 14849 14889
+ 146 17
+ 14891 1
= 14892 12765
imp 14893 89
all 14894
imp 14895 89
= 14826 14891
imp 14897 89
all 14898
imp 14899 89
+ 1403 112
= 14840 14901
imp 14902 89
all 14903
imp 14904 89
+ 14901 1
= 14906 5
imp 14907 89
all 14908
imp 14909 89
imp 14910 14844
imp 14905 14911
+ 5570 51
+ 14913 1
= 14914 17
imp 14915 89
all 14916
imp 14917 89
= 14914 5
imp 14919 89
all 14920
imp 14921 89
imp 108 14922
imp 14918 14923
all 14924
+ 148 5
spec 125 14847 1923
spec 14925 14926 14927
spec 14912 3671 14928
= 147 146
imp 14930 89
all 14931
imp 14932 89
+ 1403 1
= 14934 1403
imp 14935 89
all 14936
imp 14937 89
+ 1403 5
= 14840 14939
imp 14940 89
all 14941
imp 14942 89
imp 308 14943
imp 14938 14944
+ 5570 1
= 14946 5570
imp 14947 89
all 14948
imp 14949 89
+ 5570 17
+ 14951 1
+ 5570 5
= 14952 14953
imp 14954 89
all 14955
imp 14956 89
imp 108 14957
imp 14950 14958
all 14959
* 309 252
+ 14961 1
= 14962 112
imp 14963 89
all 14964
imp 14965 89
+ 14961 17
+ 14967 1
= 14968 135
imp 14969 89
all 14970
imp 14971 89
imp 108 14972
imp 14966 14973
all 14974
all 14975
spec 144 148 1923
spec 14976 148 14977
spec 14960 51 14978
spec 14945 5 14979
spec 92 148 1923
mp 14933 14980 14981
mp 387 14982 1923
mp 14900 14929 14983
= 14926 3671
= 14891 1
imp 14986 14910
spec 110 14926 1923
spec 14987 3671 14988
= 1 12765
subst 14990 3671 13088 13238 13236
+ 355 5
spec 12956 5 12957
= 14891 42
refl 14926
law 14995
subst 14994 148 355 11465 14996
subst 14986 14992 13088 14993 14997
subst 14986 13088 3671 14991 14998
mp 14985 14989 14999
mp 14896 14984 15000
mp 14830 14890 15001
mp 14795 14824 15002
= 14800 5087
imp 15004 89
all 15005
imp 15006 89
imp 121 15007
imp 4690 15008
* 748 17
+ 15010 1
= 15011 5670
imp 15012 89
all 15013
imp 15014 89
imp 108 15015
imp 4727 15016
all 15017
* 2031 17
+ 15019 1
= 15020 148
imp 15021 89
all 15022
imp 15023 89
imp 108 15024
imp 4772 15025
all 15026
all 15027
spec 157 329 1923
spec 15028 17 15029
spec 15018 5 15030
spec 15009 1 15031
mp 840 15032 1923
mp 108 15033 1923
mp 14791 15003 15034
intro 15035
intro 15036
intro 15037
gen 15038
gen 15039
gen 15040
gen 15041
mp 853 14786 15042
intro 15043
imp 783 308
all 15045
imp 833 15046
all 15047
imp 720 308
all 15049
ind 833
imp 354 721
spec 723 5 1923
spec 15052 1 15053
mp 720 15054 1923
subst 3636 1 51 15055 3711
spec 92 51 1923
subst 308 51 1 15056 15057
intro 15058
gen 15059
mp 15050 15051 15060
= 5 5659
imp 15062 89
imp 6069 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 4022 15068
imp 5538 89
imp 5361 15070
all 15071
spec 808 17 1923
spec 15072 5 15073
spec 15069 1 15074
mp 783 15075 1923
mp 799 1923 1923
intro 15077
intro 15078
mp 801 1923 15079
intro 15080
dne 15081
subst 3002 5 798 15082 3014
spec 815 112 14308
imp 6069 308
spec 15085 1 1923
mp 797 1923 1923
intro 15087
intro 15088
mp 801 1923 15089
intro 15090
dne 15091
mp 797 15086 15092
mp 308 15084 15093
mp 945 15094 1923
subst 308 798 5 15083 15095
mp 387 1923 15096
intro 15097
gen 15098
mp 804 15076 15099
intro 15100
dne 15101
intro 15102
gen 15103
intro 15104
gen 15105
mp 15048 15061 15106
intro 15107
gen 15108
mp 836 15044 15109
intro 15110
+ 12227 1
= 15112 69
imp 15113 89
all 15114
imp 15115 89
= 304 12227
imp 15117 89
all 15118
imp 15119 89
= 15112 5
imp 15121 89
all 15122
imp 15123 89
imp 15124 308
imp 15120 15125
spec 3896 12227 3897
spec 15126 59 15127
= 51 12227
imp 4070 308
spec 110 51 1923
spec 15130 12227 15131
= 1 12227
refl 12227
law 15134
subst 15133 12227 51 12242 15135
mp 15129 15132 15136
mp 15120 15128 15137
= 15112 148
imp 15139 89
all 15140
imp 15141 89
imp 308 15142
imp 499 15143
= 9650 5087
imp 15145 89
all 15146
imp 15147 89
imp 108 15148
imp 945 15149
all 15150
spec 9665 5 9666
spec 15151 51 15152
spec 15144 1 15153
mp 387 15154 1923
mp 308 15155 1923
mp 15116 15138 15156
intro 15157
intro 15158
gen 15159
gen 15160
mp 817 15111 15161
intro 15162
imp 6075 89
= 112 4097
imp 15165 89
imp 4189 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
s 13299
= 7 15172
imp 15173 89
all 15174
imp 15175 89
* 1 15172
+ 15177 5
= 112 15178
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 15176 15183
imp 15184 89
imp 15185 89
all 15186
imp 7322 89
all 15188
imp 15189 89
all 15190
spec 746 5 1923
spec 15191 1 15192
spec 744 112 15193
= 127 4139
imp 15195 89
imp 4269 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
spec 15199 1 1923
= 127 225
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 223 15207
imp 15208 89
= 395 244
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 242 15214
imp 15215 89
= 395 519
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 518 15221
imp 15222 89
imp 15216 15223
imp 1445 15224
all 15225
all 15226
= 169 1450
imp 15228 89
all 15229
imp 15230 89
+ 1455 17
= 127 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 15239 89
imp 15227 15240
imp 15241 89
imp 15242 89
imp 15209 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
spec 4187 17 1923
= 217 7391
imp 15250 89
all 15251
imp 15252 89
+ 7396 51
= 112 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 15253 15259
imp 15260 89
* 256 127
s 15262
= 403 15263
imp 15264 89
all 15265
imp 15266 89
* 1 15263
+ 15268 401
= 252 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15267 15274
imp 15275 89
imp 1208 15276
imp 510 15277
all 15278
all 15279
imp 15280 15186
imp 15281 89
imp 15282 89
imp 15261 15283
imp 15284 89
spec 15246 5 1923
mp 15261 1923 1923
= 330 2166
imp 15288 89
all 15289
imp 15290 89
* 1264 252
s 15292
= 514 15293
imp 15294 89
all 15295
imp 15296 89
* 1 15293
+ 15298 512
= 395 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15297 15304
imp 15305 89
imp 8142 15306
imp 15291 15307
* 256 395
s 15309
= 1512 15310
imp 15311 89
all 15312
imp 15313 89
* 1 15310
+ 15315 1510
= 309 15316
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 15314 15321
imp 15322 89
imp 1084 15323
imp 4224 15324
all 15325
spec 15326 5 1923
spec 15308 1 15327
= 1858 2031
imp 15329 89
all 15330
imp 15331 89
imp 4356 7480
imp 8630 15333
spec 8845 395 8846
spec 15334 748 15335
mp 510 15336 1923
spec 102 395 1923
mp 15332 15337 15338
mp 3964 15328 15339
mp 1208 15340 1923
intro 15341
intro 15342
gen 15343
gen 15344
mp 15280 1923 15345
mp 15185 15346 1923
intro 15347
mp 15282 15287 15348
intro 15349
mp 15285 15286 15350
intro 15351
mp 15248 15249 15352
intro 15353
mp 4189 1923 15354
* 3968 17
s 15356
= 693 15357
imp 15358 89
all 15359
imp 15360 89
* 1 15357
+ 15362 691
= 112 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
= 563 15357
imp 15371 89
all 15372
imp 15373 89
+ 15362 127
= 112 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15374 15380
imp 15381 89
* 4111 112
s 15383
= 1557 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 252
= 127 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
= 7 15384
imp 15398 89
all 15399
imp 15400 89
+ 15389 5
= 127 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
imp 15409 4312
imp 15397 15410
* 4228 127
s 15412
= 169 15413
imp 15414 89
all 15415
imp 15416 89
* 1 15413
+ 15418 17
= 252 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 15417 15424
imp 15425 89
= 7 15413
imp 15427 89
all 15428
imp 15429 89
+ 15418 5
= 252 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 104
imp 15426 15439
all 15440
imp 8142 104
imp 8130 15442
all 15443
all 15444
= 309 664
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 662 15450
imp 15451 89
= 309 676
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
imp 675 15457
imp 15458 89
imp 15459 104
imp 15452 15460
all 15461
all 15462
all 15463
spec 689 17 1923
spec 15464 5 15465
spec 15445 420 15466
spec 15441 112 15467
spec 15411 4097 15468
mp 15382 15469 1923
= 1557 531
imp 15471 89
all 15472
imp 15473 89
= 1834 748
imp 15475 89
all 15476
imp 15477 89
* 748 112
s 15479
= 7 15480
imp 15481 89
all 15482
imp 15483 89
* 1 15480
+ 15485 5
= 127 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15484 15491
imp 15492 89
= 312 15384
imp 15494 89
all 15495
imp 15496 89
+ 15389 310
= 127 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
imp 15493 15505
imp 15478 15506
imp 3964 15277
all 15508
spec 15509 127 1923
spec 15507 1 15510
spec 92 420 1923
mp 15474 15511 15512
mp 15185 15513 1923
mp 15370 15470 15514
mp 15165 15355 15515
intro 15516
mp 15168 15202 15517
intro 15518
mp 15201 1923 15519
intro 15520
gen 15521
mp 15187 15194 15522
intro 15523
dne 15524
intro 15525
mp 771 1923 1923
intro 15527
intro 15528
mp 773 1923 15529
intro 15530
dne 15531
mp 771 15526 15532
intro 15533
mp 755 1923 1923
intro 15535
intro 15536
mp 773 1923 15537
intro 15538
dne 15539
mp 755 15534 15540
intro 15541
mp 774 1923 1923
intro 15543
intro 15544
mp 776 1923 15545
intro 15546
dne 15547
mp 774 15542 15548
intro 15549
mp 776 1923 8032
intro 15551
dne 15552
mp 232 15550 15553
intro 15554
mp 777 15555 1923
mp 15171 1923 15556
intro 15557
gen 15558
mp 779 1923 15559
intro 15560
dne 15561
mp 15164 1923 15562
intro 15563
gen 15564
mp 782 1923 15565
intro 15566
dne 15567
intro 15568
gen 15569
gen 15570
gen 15571
mp 809 15163 15572
intro 15573
imp 651 89
all 15575
+ 1032 5
= 15577 17
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 675 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
* 193 5
spec 735 15588 1923
spec 15587 17 15589
imp 683 89
all 15591
imp 15592 89
spec 15591 1 1923
= 15577 252
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 675 15599
imp 15600 89
imp 15601 683
* 958 1
+ 15603 5
= 15604 395
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 7190 15609
imp 15610 89
imp 15611 7199
all 15612
= 644 309
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 242 15618
imp 15619 89
= 309 244
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 242 15625
imp 15626 89
imp 15620 15627
all 15628
all 15629
spec 740 112 1923
spec 15630 17 15631
spec 15613 5 15632
spec 15602 1 15633
mp 651 15634 1923
mp 251 15594 15635
intro 15636
mp 15593 1923 15637
intro 15638
gen 15639
mp 15576 15590 15640
intro 15641
dne 15642
gen 15643
gen 15644
gen 15645
mp 747 15574 15646
intro 15647
mp 242 1923 1923
intro 15649
intro 15650
mp 650 1923 15651
intro 15652
dne 15653
mp 242 1923 15654
mp 648 1923 1923
intro 15656
intro 15657
mp 650 1923 15658
intro 15659
dne 15660
spec 666 1 1923
= 252 1
+ 9545 17
= 15664 42
= 1032 663
spec 66 238 1923
spec 15666 1 15667
refl 644
law 15669
subst 15665 643 243 15668 15670
= 1 15664
subst 15672 644 127 1923 15670
subst 15663 644 244 15671 15673
mp 245 15662 15674
intro 15675
mp 668 1923 15676
intro 15677
gen 15678
mp 647 15661 15679
intro 15680
dne 15681
mp 248 15655 15682
intro 15683
intro 15684
gen 15685
gen 15686
gen 15687
gen 15688
mp 741 15648 15689
intro 15690
= 629 168
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 628 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 734 15701
all 15702
= 7 168
imp 15704 89
all 15705
imp 15706 89
+ 13431 5
= 15708 0
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 15707 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
ind 734
+ 58 0
= 15720 0
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 483 15725
imp 15726 89
spec 15716 0 1923
* 193 0
+ 15729 0
= 15730 0
spec 15722 0 1923
* 6 0
+ 15733 0
= 15734 1
mul0 193
law 15736
add0 15729
law 15738
subst 15735 15729 0 15737 15739
mp 15731 15732 15740
intro 15741
mp 15724 14255 15742
intro 15743
mp 15727 15728 15744
intro 15745
mp 15718 15719 15746
+ 600 5
= 15748 329
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 11729 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
mp 728 1923 1923
intro 15759
intro 15760
mp 730 1923 15761
intro 15762
dne 15763
+ 12838 5
= 15765 420
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 11811 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
= 6 329
imp 15776 89
= 7430 420
imp 15778 89
all 15779
imp 15780 89
+ 600 168
= 15782 329
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15781 15787
imp 15788 89
spec 15773 6 1923
imp 12661 89
= 1265 5
imp 15792 89
all 15793
imp 15794 89
imp 15791 15795
imp 7480 15796
spec 210 6 1923
spec 15797 329 15798
mp 8794 15799 1923
mp 15777 15800 1923
mp 15781 1923 15801
+ 616 6
= 15803 168
spec 15784 1 1923
+ 421 168
= 15806 1
s 629
+ 421 17
s 15809
= 15810 193
refl 15808
law 15812
subst 15811 629 17 1923 15813
addS 616 5
law 15815
subst 15807 15808 168 15814 15816
mp 15804 15805 15817
intro 15818
mp 15786 15802 15819
intro 15820
mp 15789 15790 15821
intro 15822
mp 15775 1923 15823
intro 15824
+ 600 0
= 15826 329
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 9639 15831
imp 15832 89
spec 15773 0 1923
spec 483 112 1923
mp 9639 1923 15835
* 329 193
+ 15837 0
= 15838 168
spec 15828 193 1923
* 420 6
+ 15841 0
= 15842 1
+ 616 329
+ 421 420
= 15845 1
+ 64 1
+ 64 168
= 15847 15848
= 1 420
subst 14313 6 329 1923 14526
refl 329
law 15852
subst 15850 329 6 15851 15853
+ 58 6
refl 15855
law 15856
subst 15849 6 329 15854 15857
subst 15846 15803 168 15817 15858
mulS 329 1
law 15860
add0 15837
law 15862
subst 15843 15837 15844 15861 15863
subst 15843 15844 168 15859 15864
mp 15839 15840 15865
intro 15866
mp 15830 15836 15867
intro 15868
mp 15833 15834 15869
intro 15870
mp 15775 1923 15871
intro 15872
mp 15777 15825 15873
intro 15874
dne 15875
mp 15775 1923 15876
intro 15877
gen 15878
mp 727 15764 15879
intro 15880
dne 15881
intro 15882
mp 628 1923 1923
intro 15884
intro 15885
mp 730 1923 15886
intro 15887
dne 15888
mp 628 15883 15889
mp 15758 1923 15890
intro 15891
gen 15892
mp 733 1923 15893
intro 15894
dne 15895
intro 15896
gen 15897
mp 15703 15747 15898
gen 15899
mp 736 15691 15900
intro 15901
= 5 51
= 17 51
= 563 7391
imp 15905 89
all 15906
imp 15907 89
+ 7396 127
= 112 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15908 15914
imp 15915 89
= 112 1
imp 7404 15917
imp 15916 15918
= 169 7353
imp 15920 89
all 15921
imp 15922 89
+ 7358 17
= 127 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15923 15929
imp 15930 89
= 7 7353
imp 15932 89
all 15933
imp 15934 89
+ 7358 5
= 127 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15935 15941
imp 15942 89
imp 15943 104
imp 15931 15944
all 15945
= 395 664
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 662 15951
imp 15952 89
= 395 676
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 675 15958
imp 15959 89
imp 15960 104
imp 15953 15961
all 15962
all 15963
all 15964
spec 689 5 1923
spec 15965 1 15966
spec 687 0 15967
spec 15946 17 15968
spec 15919 51 15969
mp 342 15970 1923
mp 232 15971 1923
intro 15972
mp 342 1923 1923
intro 15974
intro 15975
mp 710 1923 15976
intro 15977
dne 15978
mp 342 15973 15979
intro 15980
mp 709 1923 1923
intro 15982
intro 15983
mp 710 1923 15984
intro 15985
dne 15986
mp 709 15981 15987
intro 15988
mp 711 1923 1923
intro 15990
intro 15991
mp 713 1923 15992
intro 15993
dne 15994
mp 711 15989 15995
intro 15996
mp 713 1923 8032
intro 15998
dne 15999
mp 232 15997 16000
intro 16001
mp 714 16002 1923
mp 15904 1923 16003
intro 16004
gen 16005
mp 716 1923 16006
intro 16007
dne 16008
mp 15903 1923 16009
intro 16010
gen 16011
mp 719 1923 16012
intro 16013
dne 16014
intro 16015
gen 16016
gen 16017
mp 724 15902 16018
intro 16019
+ 1032 17
= 16021 252
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 662 16026
imp 16027 89
+ 9691 112
= 16029 395
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 9526 16034
imp 16035 89
= 7 8902
imp 16037 89
all 16038
imp 16039 89
+ 9691 5
= 16041 395
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16040 16046
imp 16047 89
imp 16048 4061
imp 16036 16049
+ 9703 17
= 16051 309
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 8937 16056
imp 16057 89
= 7 8933
imp 16059 89
all 16060
imp 16061 89
+ 9703 5
= 16063 309
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 16062 16068
imp 16069 89
imp 16070 104
imp 16058 16071
all 16072
= 617 400
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 615 16078
imp 16079 89
= 629 400
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 628 16085
imp 16086 89
imp 16087 104
imp 16080 16088
all 16089
all 16090
spec 641 127 1923
spec 16091 237 16092
spec 16073 5 16093
spec 16050 1 16094
+ 8907 5
= 395 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16040 16101
imp 16102 89
imp 16103 16048
+ 9725 5
= 16105 309
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 1075 16110
imp 16111 89
imp 1084 16112
all 16113
= 400 244
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 242 16119
imp 16120 89
= 644 400
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 242 16126
imp 16127 89
imp 16121 16128
all 16129
all 16130
spec 655 127 1923
spec 16131 112 16132
spec 16114 17 16133
spec 16104 5 16134
mp 671 16135 1923
mp 16028 16095 16136
spec 16104 1 16134
mp 683 16138 1923
mp 15601 16137 16139
intro 16140
intro 16141
gen 16142
gen 16143
gen 16144
gen 16145
gen 16146
mp 690 16020 16147
intro 16148
mp 250 1923 15651
intro 16150
dne 16151
mp 242 1923 16152
spec 16023 1 1923
= 15664 1
subst 16155 244 127 9467 15671
mp 645 16154 16156
intro 16157
mp 16025 1923 16158
intro 16159
gen 16160
mp 247 9457 16161
intro 16162
dne 16163
mp 648 16153 16164
intro 16165
intro 16166
gen 16167
gen 16168
gen 16169
gen 16170
mp 656 16149 16171
intro 16172
imp 602 89
all 16174
= 598 15809
= 10067 5754
= 127 112
imp 16177 16178
= 5733 13
= 252 5
imp 16180 16181
all 16182
spec 46 112 1923
spec 16183 17 16184
spec 16179 421 16185
+ 13299 127
= 16187 1
= 395 1
+ 12838 112
+ 13299 112
= 16190 16191
imp 451 4061
imp 121 16193
spec 214 5 1923
spec 16194 1 16195
= 330 531
imp 16197 89
all 16198
imp 16199 89
= 563 748
imp 16201 89
all 16202
imp 16203 89
+ 532 112
= 16205 395
+ 12838 127
= 16207 395
imp 16208 204
imp 16206 16209
imp 16204 16210
= 1557 2031
imp 16212 89
all 16213
imp 16214 89
+ 1449 127
= 16216 309
* 748 1
+ 16218 252
= 16219 309
imp 16220 204
imp 16217 16221
imp 16215 16222
all 16223
= 1834 2166
imp 16225 89
all 16226
imp 16227 89
+ 2032 252
= 16229 400
* 2031 1
+ 16231 17
= 16232 400
imp 16233 204
imp 16230 16234
imp 16228 16235
all 16236
all 16237
= 563 2573
imp 16239 89
all 16240
imp 16241 89
+ 2885 112
= 16243 511
* 2166 1
+ 16245 17
= 16246 511
imp 16247 204
imp 16244 16248
imp 16242 16249
all 16250
all 16251
all 16252
= 598 1509
= 601 1509
imp 16255 204
imp 16254 16256
imp 597 16257
all 16258
all 16259
all 16260
all 16261
spec 610 252 1923
spec 16262 127 16263
spec 16253 17 16264
spec 16238 112 16265
spec 16224 1 16266
spec 16211 5 16267
mp 16200 16268 1923
mp 602 16269 1923
mp 599 16270 1923
mp 108 16196 16271
= 1557 748
imp 16273 89
all 16274
imp 16275 89
= 16187 395
= 16190 395
imp 16278 451
imp 16277 16279
imp 16276 16280
= 1834 2031
imp 16282 89
all 16283
imp 16284 89
+ 1449 252
= 16286 309
+ 16218 127
= 16288 309
imp 16289 204
imp 16287 16290
imp 16285 16291
all 16292
= 2063 2166
imp 16294 89
all 16295
imp 16296 89
+ 2032 395
= 16298 400
imp 16299 16234
imp 16297 16300
all 16301
all 16302
spec 16253 112 16264
spec 16303 17 16304
spec 16293 5 16305
spec 16281 1 16306
mp 597 16307 1923
mp 599 16308 1923
mp 602 16309 1923
mp 204 16272 16310
subst 3002 5 1 16311 3014
subst 3636 1 5 16312 3711
refl 15809
law 16314
subst 16192 5 1 16313 16315
= 1 16205
refl 601
law 16318
subst 16317 601 252 1923 16319
subst 16189 601 15809 16316 16320
subst 16188 252 15809 16321 1923
mp 16176 16186 16322
mp 6118 1923 16323
intro 16324
gen 16325
mp 16175 1923 16326
intro 16327
dne 16328
mp 37 1923 16329
intro 16330
gen 16331
mp 620 1923 16332
intro 16333
dne 16334
intro 16335
mp 633 1923 1923
intro 16337
intro 16338
mp 635 1923 16339
intro 16340
dne 16341
mp 633 16336 16342
intro 16343
mp 635 1923 15886
intro 16345
dne 16346
mp 628 16344 16347
intro 16348
mp 636 16349 1923
intro 16350
mp 621 1923 1923
intro 16352
intro 16353
mp 623 1923 16354
intro 16355
dne 16356
mp 621 16351 16357
intro 16358
mp 615 1923 1923
intro 16360
intro 16361
mp 623 1923 16362
intro 16363
dne 16364
mp 615 16359 16365
intro 16366
mp 624 16367 1923
intro 16368
intro 16369
gen 16370
gen 16371
gen 16372
gen 16373
mp 642 16173 16374
intro 16375
s 16187
+ 16377 1
= 16378 16187
imp 16379 89
all 16380
imp 16381 89
spec 181 598 1923
+ 16205 1
= 16384 16187
imp 16385 89
all 16386
imp 16387 89
= 16378 16205
imp 16389 89
all 16390
imp 16391 89
+ 15479 252
s 16393
+ 16394 1
+ 15010 127
= 16395 16396
imp 16397 89
all 16398
imp 16399 89
+ 16396 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
= 16395 5
imp 16406 89
all 16407
imp 16408 89
imp 16405 16409
imp 16400 16410
* 2031 127
+ 16412 395
s 16413
+ 16414 1
= 16415 17
imp 16416 89
all 16417
imp 16418 89
= 16415 5
imp 16420 89
all 16421
imp 16422 89
imp 108 16423
imp 16419 16424
all 16425
s 598
spec 125 16427 1923
spec 16426 601 16428
spec 16411 598 16429
+ 13299 531
+ 16431 1
= 16432 16205
imp 16433 89
all 16434
imp 16435 89
= 16378 16431
imp 16437 89
all 16438
imp 16439 89
+ 15479 748
= 16395 16441
imp 16442 89
all 16443
imp 16444 89
+ 16441 1
= 16446 5
imp 16447 89
all 16448
imp 16449 89
imp 16450 16409
imp 16445 16451
spec 16426 15845 16428
spec 16452 601 16453
+ 13299 420
+ 16455 1
= 16456 16431
imp 16457 89
all 16458
imp 16459 89
= 16378 16455
imp 16461 89
all 16462
imp 16463 89
+ 15479 531
= 16395 16465
imp 16466 89
all 16467
imp 16468 89
+ 16465 1
= 16470 5
imp 16471 89
all 16472
imp 16473 89
imp 16474 16409
imp 16469 16475
+ 421 329
spec 16426 16477 16428
spec 16476 15845 16478
= 16427 16477
= 16377 1
imp 16481 16409
spec 110 16427 1923
spec 16482 16477 16483
= 1 16455
addS 421 112
law 16486
refl 16477
law 16488
subst 16485 16477 16427 16487 16489
mp 16480 16484 16490
mp 16464 16479 16491
+ 13299 1
= 16493 13299
imp 16494 89
all 16495
imp 16496 89
+ 15479 1
= 16498 15479
imp 16499 89
all 16500
imp 16501 89
+ 15479 5
= 16470 16503
imp 16504 89
all 16505
imp 16506 89
imp 4552 16507
imp 16502 16508
+ 16412 1
= 16510 16412
imp 16511 89
all 16512
imp 16513 89
+ 16412 17
+ 16515 1
+ 16412 5
= 16516 16517
imp 16518 89
all 16519
imp 16520 89
imp 108 16521
imp 16514 16522
all 16523
+ 7894 1
= 16525 112
imp 16526 89
all 16527
imp 16528 89
+ 7894 17
+ 16530 1
= 16531 135
imp 16532 89
all 16533
imp 16534 89
imp 108 16535
imp 16529 16536
all 16537
all 16538
spec 144 421 1923
spec 16539 421 16540
spec 16524 329 16541
spec 16509 420 16542
spec 92 421 1923
mp 16497 16543 16544
mp 597 16545 1923
mp 16460 16492 16546
mp 16440 16454 16547
+ 532 1
= 16549 16205
imp 16550 89
all 16551
imp 16552 89
= 16432 532
imp 16554 89
all 16555
imp 16556 89
= 16446 15010
imp 16558 89
all 16559
imp 16560 89
= 15011 5
imp 16562 89
all 16563
imp 16564 89
imp 16565 16450
imp 16561 16566
+ 16412 2031
+ 16568 1
= 16569 17
imp 16570 89
all 16571
imp 16572 89
= 16569 5
imp 16574 89
all 16575
imp 16576 89
imp 108 16577
imp 16573 16578
all 16579
spec 125 15845 1923
spec 16580 600 16581
spec 16567 601 16582
* 531 168
+ 16584 1
= 16585 532
imp 16586 89
all 16587
imp 16588 89
= 16432 16584
imp 16590 89
all 16591
imp 16592 89
* 748 329
= 16446 16594
imp 16595 89
all 16596
imp 16597 89
+ 16594 1
= 16599 5
imp 16600 89
all 16601
imp 16602 89
imp 16603 16450
imp 16598 16604
spec 16580 15841 16581
spec 16605 600 16606
= 15845 15841
= 16431 1
imp 16609 16450
spec 110 15845 1923
spec 16610 15841 16611
= 1 16584
mulS 420 5
law 16614
refl 15841
law 16616
subst 16613 15841 15845 16615 16617
mp 16608 16612 16618
mp 16593 16607 16619
= 16599 1449
imp 16621 89
all 16622
imp 16623 89
imp 7480 16624
imp 15478 16625
= 2063 2031
imp 16627 89
all 16628
imp 16629 89
= 15020 2032
imp 16631 89
all 16632
imp 16633 89
imp 108 16634
imp 16630 16635
all 16636
= 2167 112
imp 16638 89
all 16639
imp 16640 89
* 2166 17
+ 16642 1
= 16643 148
imp 16644 89
all 16645
imp 16646 89
imp 108 16647
imp 16641 16648
all 16649
all 16650
spec 157 420 1923
spec 16651 420 16652
spec 16637 6 16653
spec 16626 1 16654
mp 15474 16655 15512
mp 186 16656 1923
mp 16589 16620 16657
mp 16557 16583 16658
= 601 601
spec 16551 17 1923
mp 16660 16661 16319
intro 16662
mp 16553 16659 16663
mp 16436 16548 16664
mp 16392 16430 16665
= 601 598
= 16205 1
imp 16668 16405
spec 110 601 1923
spec 16669 598 16670
= 1 16187
refl 598
law 16673
subst 16672 598 252 1923 16674
subst 16668 252 598 16675 1923
mp 16667 16671 16676
mp 16388 16666 16677
mp 16382 16383 16678
intro 16679
imp 204 89
spec 486 1 1923
spec 485 5 16682
mp 16681 16683 1923
mp 186 16680 16684
intro 16685
dne 16686
intro 16687
intro 16688
intro 16689
gen 16690
gen 16691
gen 16692
gen 16693
gen 16694
gen 16695
mp 611 16376 16696
intro 16697
imp 1939 1253
imp 1500 16699
spec 6489 112 6490
spec 16700 51 16701
mp 495 16702 1923
mp 503 16703 1923
mp 6483 6484 16704
intro 16705
dne 16706
intro 16707
mp 504 1923 16708
= 113 0
imp 16710 89
all 16711
imp 16712 89
imp 1117 308
imp 945 16714
spec 3896 17 3897
spec 16715 0 16716
mp 499 16717 1923
imp 15917 1117
spec 110 17 1923
spec 16719 0 16720
mp 505 16721 1923
mp 16713 16718 16722
mp 1302 6511 16723
intro 16724
dne 16725
intro 16726
mp 506 1923 16727
spec 574 1 1923
mp 456 8863 1923
intro 16730
mp 459 7105 16731
intro 16732
mp 462 16729 16733
intro 16734
intro 16735
intro 16736
mp 578 16728 16737
intro 16738
mp 581 16709 16739
intro 16740
intro 16741
intro 16742
intro 16743
intro 16744
intro 16745
gen 16746
gen 16747
gen 16748
gen 16749
mp 593 16698 16750
intro 16751
mp 186 1923 16684
intro 16753
dne 16754
intro 16755
gen 16756
gen 16757
mp 491 16752 16758
intro 16759
imp 3636 89
spec 209 5 11933
imp 912 451
spec 206 5 1923
spec 16763 1 16764
mp 200 16765 1923
mp 204 16762 16766
subst 3636 1 5 1923 3711
mp 104 4064 16768
mp 108 1923 16769
intro 16770
mp 16761 16767 16771
intro 16772
gen 16773
gen 16774
mp 487 16760 16775
intro 16776
imp 97 483
spec 175 0 1923
spec 16778 1 16779
mp 97 16780 3016
gen 16781
mp 484 16777 16782
intro 16783
mp 470 1923 1923
intro 16785
intro 16786
mp 472 1923 16787
intro 16788
dne 16789
mp 467 1923 1923
intro 16791
intro 16792
mp 469 16790 16793
intro 16794
dne 16795
mp 383 16796 1923
mp 387 16797 1923
intro 16798
intro 16799
intro 16800
gen 16801
gen 16802
gen 16803
mp 479 16784 16804
intro 16805
imp 709 276
imp 16807 89
imp 16808 89
imp 232 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
= 7 7390
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 308 16822
imp 16823 89
imp 16824 89
imp 16817 16825
imp 16826 89
spec 366 51 1923
spec 287 5 1923
mp 16817 1923 16829
= 1 7390
refl 218
law 16832
subst 16831 218 5 11524 16833
subst 186 5 218 16834 1923
mp 16821 8749 16835
intro 16836
mp 16824 16830 16837
intro 16838
mp 16827 16828 16839
intro 16840
intro 16841
intro 16842
mp 370 6479 16843
intro 16844
mp 373 6478 16845
intro 16846
intro 16847
gen 16848
gen 16849
mp 379 16806 16850
intro 16851
= 51 225
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 223 16857
imp 16858 89
= 51 244
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 242 16864
imp 16865 89
s 452
+ 16867 1
= 16868 258
imp 16869 89
all 16870
imp 16871 89
+ 263 452
= 51 16873
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 16872 16878
imp 16879 89
imp 16866 16880
imp 236 16881
all 16882
all 16883
imp 16859 89
imp 16884 16885
imp 16886 89
imp 16887 89
imp 16859 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
spec 285 51 1923
s 12227
= 217 16895
imp 16896 89
all 16897
imp 16898 89
* 1 16895
+ 16900 51
= 51 16901
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 16899 16906
imp 16907 89
* 168 51
s 16909
= 7 16910
imp 16911 89
all 16912
imp 16913 89
* 1 16910
+ 16915 5
= 51 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16914 16921
imp 16922 89
+ 14864 1
* 256 51
s 16925
= 16924 16926
imp 16927 89
all 16928
imp 16929 89
* 1 16926
+ 16931 355
= 51 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16930 16937
imp 16938 89
imp 16923 16939
imp 236 16940
all 16941
all 16942
imp 16908 89
imp 16943 16944
imp 16945 89
imp 16946 89
imp 16908 16947
imp 16948 89
spec 16891 51 1923
+ 216 0
= 16951 16895
spec 16897 0 1923
= 16951 1
+ 51 51
= 1 16895
= 16895 1
= 1 16955
= 16955 1
+ 51 0
s 16960
= 16961 193
add0 51
law 16963
refl 16961
law 16965
subst 16962 16960 51 16964 16966
addS 51 0
law 16968
subst 16959 16961 216 16967 16969
refl 16955
law 16971
subst 16958 16955 216 16970 16972
= 16895 193
refl 16895
law 16975
subst 16974 12227 51 12242 16976
subst 16957 216 16955 16973 16977
subst 16956 16895 16955 16978 16976
+ 16955 0
add0 16955
law 16981
= 16951 12696
refl 16951
law 16984
subst 16983 216 16955 16973 16985
subst 16954 16980 16955 16982 16986
subst 16954 16955 16895 16979 16987
mp 16952 16953 16988
intro 16989
mp 16899 1923 16990
* 0 16895
+ 16992 51
= 51 16993
spec 16903 0 1923
= 1 16993
= 16993 1
+ 0 51
spec 3 51 1923
= 16993 12691
= 16992 1
* 0 16955
spec 49 16955 1923
= 16992 48
refl 16992
law 17005
subst 17004 16895 16955 16978 17006
subst 17001 17002 0 17003 17007
refl 16993
law 17009
subst 17000 16992 0 17008 17010
subst 16997 16998 51 16999 17011
subst 16996 16993 51 17012 17010
mp 16994 16995 17013
intro 17014
mp 16905 16991 17015
intro 17016
mp 16908 1923 17017
mp 16943 1923 8858
mp 16908 17019 17017
intro 17020
mp 16946 17018 17021
intro 17022
mp 16949 16950 17023
intro 17024
mp 16893 16894 17025
intro 17026
gen 17027
mp 288 16852 17028
intro 17029
spec 8845 1 8846
spec 11706 5 17031
spec 7717 1 7718
mp 108 17033 1923
mp 187 17034 1923
mp 186 17032 17035
mp 204 17036 1923
mp 8831 8832 17037
intro 17038
dne 17039
intro 17040
intro 17041
gen 17042
gen 17043
mp 215 17030 17044
intro 17045
spec 838 1 1923
+ 420 5
= 17048 1
= 1 133
refl 135
law 17051
subst 17050 135 17 1923 17052
subst 4474 17 135 17053 4476
= 17048 128
+ 51 5754
+ 112 193
+ 127 6
= 1 17058
= 17058 1
+ 127 10279
= 17061 1
+ 51 5807
= 17063 304
spec 10509 1 10510
refl 5786
law 17066
subst 17064 113 5754 17065 17067
+ 127 304
+ 51 128
= 17069 17070
spec 10521 51 10522
spec 17071 1 17072
subst 17062 5786 17056 17068 17073
= 17058 128
refl 17057
law 17076
subst 17075 193 304 12710 17077
subst 17060 5785 17056 17074 17078
subst 17059 17057 17056 17079 17077
+ 5727 1
+ 5783 5
= 17082 1
+ 5783 1
= 17084 17070
spec 12102 112 12103
spec 17085 1 17086
subst 17083 5786 17056 17068 17087
= 17048 13
refl 330
law 17090
subst 17089 329 5727 11111 17091
subst 17049 17081 17056 17088 17092
subst 17049 17056 17057 17080 17093
subst 17055 193 5 6389 17094
subst 17049 135 17 17054 17095
mp 1579 17047 17096
intro 17097
mp 840 1923 17098
intro 17099
gen 17100
mp 196 6361 17101
intro 17102
dne 17103
mp 1582 1923 17104
intro 17105
= 112 113
subst 17107 0 1 5007 5527
subst 15917 25 5 1923 17108
mp 37 1923 17109
intro 17110
dne 17111
mp 1582 1923 17112
intro 17113
mp 192 17106 17114
intro 17115
dne 17116
mp 1582 1923 17117
intro 17118
gen 17119
mp 107 1923 17120
intro 17121
dne 17122
intro 17123
intro 17124
gen 17125
gen 17126
mp 211 17046 17127
intro 17128
= 8 168
imp 17130 89
all 17131
imp 17132 89
imp 488 17133
all 17134
imp 206 17135
all 17136
imp 97 89
imp 17138 1306
all 17139
ind 206
mp 97 1923 3016
intro 17142
dne 17143
intro 17144
gen 17145
mp 17140 17141 17146
= 25 329
imp 17148 89
all 17149
imp 17150 89
spec 175 1 1923
spec 174 17 17152
imp 6416 562
spec 17154 1 1923
= 563 6
imp 17156 89
all 17157
imp 17158 89
imp 1117 17159
spec 175 17 1923
spec 17160 1 17161
mp 121 17162 1923
subst 1586 193 5 6389 17163
mp 1582 1923 17164
intro 17165
mp 912 17155 17166
mp 451 17153 17167
subst 6679 193 5 6389 17168
mp 17151 1923 17169
intro 17170
gen 17171
mp 196 6361 17172
intro 17173
dne 17174
mp 17133 1923 17175
intro 17176
spec 97 6 1923
subst 1263 0 1 5007 17178
mp 17133 1923 17179
intro 17180
mp 192 17177 17181
intro 17182
dne 17183
intro 17184
gen 17185
intro 17186
gen 17187
mp 17137 17147 17188
mp 207 17129 17189
intro 17190
= 193 0
imp 17192 89
= 6 193
imp 17194 89
all 17195
imp 17196 89
imp 17193 17197
imp 198 17198
all 17199
imp 297 89
= 0 193
imp 17202 89
all 17203
imp 17204 89
imp 17201 17205
ind 198
mp 297 1923 2981
intro 17208
dne 17209
intro 17210
mp 17206 17207 17211
= 193 193
spec 17195 1 1923
refl 193
law 17215
mp 17213 17214 17216
intro 17217
intro 17218
intro 17219
gen 17220
mp 17200 17212 17221
mp 199 17191 17222
intro 17223
mp 186 17032 1923
spec 110 1 1923
spec 109 5 17226
subst 3002 5 1 1923 3014
mp 3636 17227 17228
mp 204 17225 17229
mp 8831 8832 17230
intro 17231
intro 17232
gen 17233
gen 17234
mp 190 17224 17235
intro 17236
nz 1
law 17238
+ 5 193
= 17240 12666
+ 1 6
= 17242 12696
imp 17243 1254
+ 1 168
= 17245 13
= 168 5
imp 17246 17247
all 17248
spec 46 193 1923
spec 17249 0 17250
spec 17244 5 17251
+ 17 6
= 17253 1
= 1 5520
refl 12666
law 17256
subst 17255 12666 5 12670 17257
subst 12646 5 12666 17258 1923
+ 17 10279
= 17260 1
+ 17 304
= 17262 12655
spec 10363 51 10364
spec 17263 1 17264
subst 17261 11566 12643 12653 17265
= 17253 25
refl 17240
law 17268
subst 17267 193 304 12710 17269
subst 17254 11565 12643 17266 17270
subst 17254 12643 7 12685 17271
subst 17254 7 12666 17259 17272
mp 17241 17252 17273
mp 17192 17239 17274
mp 89 1923 17275
intro 17276
gen 17277
mp 179 1923 17278
intro 17279
dne 17280
intro 17281
gen 17282
mp 182 17237 17283
intro 17284
spec 14536 1 1923
+ 329 5
= 17287 193
= 1 135
refl 25
law 17290
subst 17289 25 5 1923 17291
subst 3002 5 25 17292 3014
= 17287 1
+ 51 42
s 25
s 135
= 1 17297
= 17297 1
+ 42 51
+ 5 112
+ 17301 51
= 17302 1
+ 1 5725
spec 11567 17 11569
+ 1 5753
+ 5 5758
= 17307 8
refl 17306
law 17309
subst 17308 5753 5725 5757 17310
+ 17301 1
= 17312 10361
spec 22 17 10063
spec 17313 51 17314
subst 17303 17306 17304 17311 17315
subst 17303 17304 17295 17305 17316
s 42
= 1 17302
+ 42 0
s 17320
+ 17301 0
s 17322
= 17323 193
add0 42
law 17325
refl 17321
law 17327
subst 17324 17320 42 17326 17328
addS 42 0
law 17330
subst 17303 17321 17318 17329 17331
refl 17300
law 17333
subst 17319 17300 17318 17332 17334
= 17297 193
spec 5755 1 5756
refl 17296
law 17338
subst 17336 25 42 17337 17339
subst 17299 17318 17300 17335 17340
subst 17299 17300 17295 17317 17341
subst 17298 17296 17295 17342 17339
+ 5727 5
= 17344 1
+ 51 135
= 17346 304
refl 12655
law 17348
subst 17347 25 42 17337 17349
= 17081 5786
spec 12102 17 12103
spec 17351 1 17352
subst 17345 12655 17295 17350 17353
= 17287 13
refl 169
law 17356
subst 17355 168 5725 5773 17357
subst 17294 12654 17295 17354 17358
subst 17294 17295 17296 17343 17359
subst 17288 25 5 17293 17360
mp 170 17286 17361
intro 17362
mp 14538 1923 17363
intro 17364
gen 17365
mp 107 1923 17366
intro 17367
dne 17368
intro 17369
gen 17370
gen 17371
mp 176 17285 17372
intro 17373
spec 130 1 1923
+ 113 5
= 17376 18
= 5808 113
= 5807 112
imp 17378 17379
= 8298 8
= 8297 5
imp 17381 17382
all 17383
spec 40 113 1923
spec 17384 17 17385
spec 17380 5 17386
+ 5807 17
= 17388 1
+ 1 17301
+ 133 5
= 1 17391
= 17391 1
+ 5720 5
= 17394 1
+ 5 5754
spec 32 112 10379
+ 17 5807
= 17398 25
refl 10361
law 17400
subst 17399 113 5754 17065 17401
+ 5720 1
+ 17 128
= 17403 17404
spec 10021 112 10022
spec 17405 1 17406
subst 17395 10361 17396 17402 17407
subst 17395 17396 17390 17397 17408
= 17391 13
spec 10509 5 10510
refl 159
law 17412
subst 17410 135 17301 17411 17413
subst 17393 17312 17390 17409 17414
subst 17392 159 17390 17415 17413
+ 5754 5
+ 5 127
+ 17418 17
= 17419 1
+ 1 135
+ 5 133
= 17422 8
refl 17421
law 17424
subst 17423 135 17301 17411 17425
+ 17418 1
= 17427 5789
spec 22 112 10063
spec 17428 5 17429
subst 17420 17421 17390 17426 17430
= 17388 42
refl 17376
law 17433
subst 17432 113 5754 17065 17434
subst 17389 17417 17390 17431 17435
subst 17389 17390 159 17416 17436
subst 17389 159 18 1923 17437
mp 17377 17387 17438
mp 114 17375 17439
intro 17440
mp 132 1923 17441
intro 17442
gen 17443
mp 162 1923 17444
intro 17445
dne 17446
intro 17447
gen 17448
gen 17449
gen 17450
mp 167 17374 17451
intro 17452
= 14934 146
imp 17454 89
all 17455
imp 17456 89
= 14946 1403
imp 17458 89
all 17459
imp 17460 89
+ 355 5023
+ 1403 17462
= 17463 146
spec 17459 17462 1923
+ 7225 64
+ 5570 17466
= 17467 798
= 1 9909
refl 1037
law 17470
subst 17469 1037 127 1923 17471
subst 9464 127 1037 17472 9466
* 9909 5
+ 7225 17474
+ 5570 17475
* 9909 1
= 17476 17477
= 1 5807
refl 113
law 17480
subst 17479 113 17 1923 17481
subst 4474 17 113 17482 4476
= 17476 1
+ 355 1219
+ 4097 17485
+ 64 17486
* 1037 113
* 9909 5807
= 1 17489
= 17489 1
+ 5 252
* 17492 5754
+ 17 395
* 17494 17418
= 17495 1
+ 64 355
+ 4097 1219
+ 17497 17498
+ 1307 7225
+ 691 7133
+ 17500 17501
= 17502 1
+ 355 17498
+ 64 17504
+ 7225 17501
+ 1307 17506
= 17507 10774
+ 7225 4318
+ 691 12087
= 17509 17510
spec 13118 4097 13119
spec 17511 1219 17512
refl 17505
law 17514
subst 17508 17504 17486 17513 17515
+ 17500 1
+ 1307 12087
= 17517 17518
spec 10884 355 10885
spec 17519 17498 17520
subst 17503 17505 17487 17516 17521
* 5 5754
* 252 5754
+ 17523 17524
* 17 17418
* 395 17418
+ 17526 17527
= 17528 1
+ 17497 17524
+ 17500 17527
= 17531 17517
= 17527 1
+ 5028 1403
+ 10586 5570
= 17535 1
+ 4097 1403
+ 691 5570
= 17538 4318
spec 10593 112 10594
refl 17537
law 17541
subst 17539 1403 1219 17540 17542
+ 1 5570
= 17535 17544
refl 17534
law 17546
subst 17545 5028 4097 10595 17547
subst 17536 17537 17498 17543 17548
* 395 8
+ 10586 10592
= 17550 17551
* 309 8
* 309 5
+ 17554 13262
= 17553 17555
all 17556
spec 74 252 1923
spec 17557 1 17558
spec 17552 112 17559
subst 17533 17534 17498 17549 17560
refl 17530
law 17562
subst 17532 17524 17498 17561 17563
+ 1 17527
= 17528 17565
= 17526 1
+ 59 355
+ 69 7225
= 17569 12955
refl 17568
law 17571
subst 17570 59 64 12147 17572
spec 10132 1 10133
spec 72 112 17574
subst 17567 17568 17497 17573 17575
refl 17525
law 17577
subst 17566 17523 17497 17576 17578
subst 17529 17530 17499 17564 17579
* 17494 1
+ 70 10592
= 17581 17582
* 135 1
+ 882 59
= 17584 17585
all 17586
spec 80 5 1923
spec 17587 252 17588
spec 17583 5754 17589
subst 17496 17525 17499 17580 17590
subst 17496 17499 17487 17522 17591
* 17492 113
* 17494 5807
= 17594 17581
refl 17593
law 17596
subst 17595 113 5754 17065 17597
* 1 5807
= 17489 17599
spec 10224 5 10225
refl 17488
law 17602
subst 17600 1037 17492 17601 17603
subst 17491 17593 17493 17598 17604
subst 17491 17493 17487 17592 17605
subst 17490 17488 17487 17606 17603
+ 4097 355
+ 64 17608
+ 1219 17609
+ 691 7225
+ 1307 17611
+ 7133 17612
= 17613 1
+ 1219 17608
+ 64 17615
+ 7133 17611
+ 1307 17617
= 17618 10774
= 17617 1
+ 1219 355
+ 4097 17621
+ 7133 7225
+ 691 17623
= 17624 4318
+ 7133 1
+ 1 7133
= 17626 17627
spec 15 1219 1923
spec 17628 355 17629
refl 17622
law 17631
subst 17625 17621 17485 17630 17632
+ 7133 4318
+ 691 17626
= 17634 17635
+ 7160 8
+ 7160 1
+ 5 17638
= 17637 17639
all 17640
spec 34 1219 1923
spec 17641 4097 17642
spec 17636 355 17643
subst 17620 17622 17486 17633 17644
refl 17616
law 17646
subst 17619 17615 17486 17645 17647
+ 7133 10774
+ 1307 17626
= 17649 17650
spec 17641 64 17642
spec 17651 17608 17652
subst 17614 17616 17487 17648 17653
* 1037 1
+ 355 17655
+ 1219 17656
+ 7133 17475
= 17658 17626
= 17475 1
+ 64 4097
+ 355 17661
+ 1307 691
+ 7225 17663
= 17664 1
+ 355 4097
+ 64 17666
+ 7225 691
+ 1307 17668
= 17669 10774
spec 12956 4097 12957
refl 17667
law 17672
subst 17670 17666 17608 17671 17673
+ 7225 10774
= 17675 17518
spec 13118 64 13119
spec 17676 4097 17677
subst 17665 17667 17609 17674 17678
= 17475 12087
= 17474 1
* 17492 1
* 17494 5
= 17683 1
+ 59 5028
+ 69 10586
= 17686 1
+ 64 5028
+ 1307 10586
= 17689 10774
refl 17688
law 17691
subst 17690 5028 4097 10595 17692
= 17686 10599
refl 17685
law 17695
subst 17694 59 64 12147 17696
subst 17687 17688 17661 17693 17697
spec 17583 1 17589
subst 17684 17685 17661 17698 17699
= 17474 64
refl 17655
law 17702
subst 17701 1037 17492 17601 17703
subst 17681 17682 17661 17700 17704
refl 17656
law 17706
subst 17680 17655 17661 17705 17707
subst 17660 17662 17609 17679 17708
refl 17657
law 17710
subst 17659 17656 17609 17709 17711
+ 1 17475
= 17476 17713
+ 1403 17656
refl 17715
law 17716
subst 17714 1403 1219 17540 17717
subst 17484 17657 17610 17712 17718
subst 17484 17610 17487 17654 17719
subst 17484 17487 17488 17607 17720
subst 17478 113 17 17483 17721
subst 17468 1037 127 17473 17722
mp 17464 17465 17723
intro 17724
mp 17461 1923 17725
intro 17726
gen 17727
mp 116 1923 17728
intro 17729
dne 17730
mp 17457 1923 17731
intro 17732
gen 17733
mp 131 1923 17734
intro 17735
dne 17736
intro 17737
intro 17738
gen 17739
gen 17740
gen 17741
gen 17742
mp 158 17453 17743
intro 17744
+ 5717 1
= 17746 133
imp 17747 89
all 17748
imp 17749 89
+ 1406 1
= 17751 5717
imp 17752 89
all 17753
imp 17754 89
+ 5717 8
= 17756 133
spec 17753 8 1923
+ 1406 18
= 17759 5754
+ 9909 1
= 17759 17761
= 17759 1
+ 5 5780
+ 1 17764
+ 1037 113
+ 9909 5807
= 1 17767
= 17767 1
+ 17492 5754
+ 17494 17418
= 17771 1
+ 1 5780
+ 5 17773
spec 32 5780 10379
+ 252 5754
+ 5 17776
+ 395 17418
+ 17 17778
= 17779 25
= 17778 1
+ 1 5717
+ 5 1406
= 17783 8
spec 10224 112 10225
refl 17782
law 17786
subst 17784 5717 5780 17785 17787
+ 309 8
+ 5 1858
= 17789 17790
all 17791
spec 34 252 1923
spec 17792 1 17793
spec 5745 112 17794
subst 17781 17782 17773 17788 17795
refl 17777
law 17797
subst 17780 17776 17773 17796 17798
+ 17494 1
+ 17 1787
= 17800 17801
spec 10021 252 10022
spec 17802 5754 17803
subst 17772 17777 17774 17799 17804
subst 17772 17774 17765 17775 17805
+ 17492 113
+ 17494 5807
= 17808 17800
refl 17807
law 17810
subst 17809 113 5754 17065 17811
+ 1 5807
= 17767 17813
refl 17766
law 17815
subst 17814 1037 17492 17601 17816
subst 17769 17807 17770 17812 17817
subst 17769 17770 17765 17806 17818
subst 17768 17766 17765 17819 17816
+ 5780 13
+ 127 395
+ 17822 10073
= 17823 1
+ 1 17492
+ 112 17825
+ 5 17494
+ 127 17827
= 17828 1
+ 112 17492
+ 1 17830
+ 127 17494
+ 5 17832
= 17833 8
+ 127 25
= 17835 17404
spec 10521 5 10522
spec 17836 252 17837
refl 17831
law 17839
subst 17834 17830 17764 17838 17840
spec 5790 17492 10529
subst 17829 17831 17765 17841 17842
+ 252 13
+ 112 17844
+ 395 10073
+ 127 17846
= 17847 128
= 17846 1
+ 1 1037
+ 5 9909
= 17851 8
refl 17850
law 17853
subst 17852 1037 17492 17601 17854
spec 5745 5 17794
subst 17849 17850 17825 17855 17856
refl 17845
law 17858
subst 17848 17844 17825 17857 17859
+ 17822 1
+ 127 1787
= 17861 17862
+ 1037 1
= 17864 10518
all 17865
spec 23 112 1923
spec 17866 252 17867
spec 17863 13 17868
subst 17824 17845 17826 17860 17869
subst 17824 17826 17765 17843 17870
+ 5780 8
+ 17822 18
= 17873 17861
refl 17872
law 17875
subst 17874 8 13 10321 17876
+ 1 18
= 17759 17878
refl 17756
law 17880
subst 17879 5717 5780 17785 17881
subst 17763 17872 17821 17877 17882
subst 17763 17821 17765 17871 17883
subst 17763 17765 17766 17820 17884
subst 17762 113 17 17483 17885
subst 17760 1037 127 17473 17886
mp 17757 17758 17887
intro 17888
mp 17755 1923 17889
intro 17890
gen 17891
mp 116 1923 17892
intro 17893
dne 17894
mp 17750 1923 17895
intro 17896
gen 17897
mp 131 1923 17898
intro 17899
dne 17900
intro 17901
intro 17902
gen 17903
gen 17904
gen 17905
gen 17906
mp 145 17745 17907
intro 17908
= 5788 17
spec 4364 8 1923
+ 252 18
= 17912 1
= 17912 13
= 1 8297
subst 17915 5807 112 1923 8419
refl 112
law 17917
subst 11889 112 5807 17916 17918
+ 1 17418
+ 8297 5
= 1 17921
= 17921 1
+ 8583 5
= 17924 1
+ 5 10067
spec 32 127 10379
+ 17 1037
= 17928 25
spec 5734 1 5735
refl 5789
law 17931
subst 17929 128 10067 17930 17932
+ 8583 1
+ 17 1501
= 17934 17935
spec 10021 127 10022
spec 17936 1 17937
subst 17925 5789 17926 17933 17938
subst 17925 17926 17920 17927 17939
= 17921 13
spec 5734 5 5735
refl 5808
law 17943
subst 17941 5807 17418 17942 17944
subst 17923 17427 17920 17940 17945
subst 17922 5808 17920 17946 17944
+ 127 13
+ 252 10073
= 17949 1
+ 5 8297
= 17951 8
refl 17813
law 17953
subst 17952 5807 17418 17942 17954
spec 5746 1 5747
spec 10520 5 17956
subst 17950 17813 17920 17955 17957
= 17912 1501
refl 5788
law 17960
subst 17959 8 13 10321 17961
subst 17913 17948 17920 17958 17962
subst 17913 17920 5808 17947 17963
subst 17914 5807 112 17919 17964
subst 17913 113 17 17483 17965
mp 17910 17911 17966
intro 17967
mp 4366 1923 17968
intro 17969
gen 17970
mp 116 1923 17971
intro 17972
dne 17973
mp 1929 1923 17974
intro 17975
gen 17976
mp 116 1923 17977
intro 17978
dne 17979
intro 17980
intro 17981
gen 17982
gen 17983
gen 17984
mp 126 17909 17985
intro 17986
= 12666 1
spec 106 0 1923
= 5520 1
subst 17990 5 1 1923 12670
mp 17988 17989 17991
intro 17992
intro 17993
gen 17994
gen 17995
mp 111 17987 17996
intro 17997
= 12691 193
spec 100 51 1923
= 1 6
subst 18001 193 304 12710 17216
subst 12695 304 193 18002 12693
mp 17999 18000 18003
intro 18004
gen 18005
mp 103 17998 18006
intro 18007
spec 95 1 1923
spec 3 1 1923
mp 3 18009 18010
intro 18011
gen 18012
mp 98 18008 18013
intro 18014
= 12696 1
spec 90 0 1923
mp 18016 18017 12700
intro 18018
gen 18019
mp 93 18015 18020
intro 18021
* 69 193
* 5 193
* 17 18024
= 18023 18025
imp 84 18026
all 18027
* 59 0
* 1 0
* 5 18030
= 18029 18031
ind 84
* 69 0
= 18034 1
* 5 0
= 6239 70
= 1 18036
mul0 1
law 18039
refl 18030
law 18041
subst 18038 18030 0 18040 18042
refl 18036
law 18044
subst 18037 0 18030 18043 18045
= 1 6239
mul0 5
law 18048
subst 18047 18036 0 18049 18045
subst 2972 18036 18031 18046 18050
mul0 59
law 18052
subst 18035 0 18031 18051 18053
mp 18032 18033 18054
* 934 6
= 18056 1
+ 82 69
* 934 5
+ 18059 934
= 18060 1
+ 83 69
+ 13370 934
= 18063 1
+ 59 5
* 17 18065
+ 69 17
* 112 18067
= 18068 882
* 17 6
= 1 18070
mulS 5 1
law 18072
refl 18024
law 18074
subst 18071 18024 18065 18073 18075
refl 18066
law 18077
subst 18069 18065 18024 18076 18078
= 1 18068
+ 69 1
* 112 18081
+ 13370 882
= 18082 18083
spec 10950 59 10951
spec 18084 5 18085
subst 18080 18066 18062 18086 18078
subst 18064 18066 18025 18079 18087
= 18060 12452
refl 18058
law 18090
subst 18089 82 83 1923 18091
subst 18061 18062 18025 18088 18092
mulS 69 1
law 18094
subst 18057 18058 18025 18093 18095
intro 18096
gen 18097
mp 18028 18055 18098
gen 18099
gen 18100
mp 87 18022 18101
intro 18102
+ 112 17
* 18104 5
= 18105 1
* 1 18
* 5 18104
= 18108 1
+ 6282 64
+ 355 1307
= 18111 1
+ 70 64
+ 148 1307
= 18114 6196
spec 66 1 1923
spec 65 5 18116
refl 18113
law 18118
subst 18115 64 59 18117 18119
+ 1 1307
= 18111 18121
spec 65 17 18116
refl 18110
law 18124
subst 18122 6282 70 18123 18125
subst 18112 18113 77 18120 18126
* 5 113
+ 355 59
= 18128 18129
spec 73 17 10168
spec 18130 5 18131
subst 18109 18110 77 18127 18132
* 18104 1
* 1 18104
= 18134 18135
spec 66 18 1923
spec 18136 1 18137
subst 18106 18107 77 18133 18138
gen 18139
gen 18140
gen 18141
mp 81 18103 18142
intro 18143
* 17 17240
* 17 193
+ 69 18146
= 18145 18147
imp 72 18148
all 18149
* 5 12696
+ 59 18036
= 18151 18152
ind 72
* 17 12666
= 18155 1
= 69 1
+ 59 0
+ 69 0
= 18159 18081
refl 18158
law 18161
subst 18160 0 18036 18050 18162
= 1 18159
add0 59
law 18165
subst 18164 18158 59 18166 18162
subst 18157 18158 18152 18163 18167
= 18155 70
refl 18151
law 18170
subst 18169 12696 1 12700 18171
subst 18156 59 18152 18168 18172
mp 18153 18154 18173
* 112 17253
= 18175 1
* 17 9
s 18
* 112 18178
= 18179 1
+ 68 17
* 112 18
+ 18182 112
= 18183 1
+ 71 17
+ 934 148
+ 18186 112
= 18187 1
+ 70 17
+ 69 18189
+ 148 112
+ 934 18191
+ 934 1
= 18192 18193
* 112 6
= 1 18195
mulS 17 1
law 18197
refl 18146
law 18199
subst 18196 18146 18189 18198 18200
refl 18190
law 18202
subst 18194 18189 18146 18201 18203
+ 18186 1
+ 934 6196
= 18205 18206
+ 5411 5
+ 18208 1
+ 5411 8
= 18209 18210
all 18211
spec 23 69 1923
spec 18212 70 18213
spec 18207 17 18214
subst 18188 18190 18147 18204 18215
= 18183 5754
refl 18181
law 18218
subst 18217 68 71 1923 18219
subst 18184 18185 18147 18216 18220
mulS 17 8
law 18222
subst 18180 18181 18147 18221 18223
= 18175 882
addS 5 1
law 18226
refl 18145
law 18228
subst 18225 17240 9 18227 18229
subst 18176 18177 18147 18224 18230
intro 18231
gen 18232
mp 18150 18174 18233
gen 18234
gen 18235
mp 75 18144 18236
intro 18237
= 18024 15588
imp 65 18239
all 18240
= 18030 48
ind 65
= 18036 1
* 0 5
= 1 18245
spec 49 1 1923
refl 48
law 18248
subst 18246 48 0 18247 18249
subst 18244 0 48 18250 18040
mp 18242 18243 18251
= 18070 1
= 18067 1
+ 64 5
* 6 17
= 1 18256
spec 62 1 1923
spec 61 5 18258
refl 15588
law 18260
subst 18257 15588 18255 18259 18261
= 18067 42
refl 18065
law 18264
subst 18263 59 64 1923 18265
subst 18254 18255 15588 18262 18266
subst 18253 18065 15588 18267 18073
intro 18268
gen 18269
mp 18241 18252 18270
gen 18271
mp 67 18238 18272
intro 18273
* 6 193
+ 18024 193
= 18275 18276
imp 61 18277
all 18278
+ 18030 0
= 15729 18280
ind 61
= 15733 1
+ 18036 0
= 1 18284
add0 18030
law 18286
refl 18280
law 18288
subst 18285 18280 18030 18287 18289
subst 2972 18030 18280 18290 18043
subst 18283 0 18280 18291 15737
mp 18281 18282 18292
* 168 6
= 18294 1
+ 12920 168
= 18296 1
+ 60 6
+ 69 5
+ 18299 168
= 18300 1
+ 60 5
s 18302
+ 18299 17
s 18304
= 18305 1
+ 18065 1
s 18307
+ 18067 5
s 18309
= 18310 1
+ 18065 193
+ 18067 6
= 18313 17242
refl 18312
law 18315
subst 18314 18065 18024 18076 18316
= 1 18313
addS 18065 1
law 18319
subst 18318 18312 18308 18320 18316
subst 18311 18312 18276 18317 18321
= 18305 193
+ 18299 1
+ 18081 5
= 18324 18325
+ 1020 1
+ 18193 5
= 18327 18328
all 18329
spec 29 59 1923
spec 18330 1 18331
spec 18326 5 18332
refl 18303
law 18334
subst 18323 18302 18307 18333 18335
subst 18306 18308 18276 18322 18336
addS 60 5
law 18338
subst 18301 18303 18276 18337 18339
= 18296 17245
subst 18341 58 60 1923 15857
subst 18297 18298 18276 18340 18342
mulS 6 1
law 18344
subst 18295 15855 18276 18343 18345
intro 18346
gen 18347
mp 18279 18293 18348
gen 18349
mp 63 18274 18350
intro 18351
* 51 193
= 18353 193
imp 56 18354
all 18355
* 51 0
= 18357 0
ind 56
mul0 51
law 18360
mp 18358 18359 18361
* 51 6
= 18363 1
+ 55 51
+ 218 51
= 18366 1
+ 55 0
s 18368
+ 218 0
s 18370
= 18371 1
subst 14704 55 1 1923 14706
= 18371 193
add0 55
law 18375
refl 18369
law 18377
subst 18374 18368 55 18376 18378
subst 18372 14697 193 18373 18379
addS 55 0
law 18381
subst 18367 18369 193 18380 18382
mulS 51 1
law 18384
subst 18364 18365 193 18383 18385
intro 18386
gen 18387
mp 18356 18362 18388
mp 57 18352 18389
intro 18390
= 10115 1
+ 18030 1
+ 18036 5
= 18394 1
= 18394 13
refl 18393
law 18397
subst 18396 18030 0 18040 18398
subst 18395 2 1 18010 18399
mulS 1 0
law 18401
subst 18392 18393 1 18400 18402
gen 18403
mp 54 18391 18404
intro 18405
* 0 193
= 18407 0
imp 49 18408
all 18409
* 0 0
= 18411 0
ind 49
mul0 0
law 18414
mp 18412 18413 18415
* 0 6
= 18417 1
+ 48 0
+ 18245 0
= 18420 1
add0 48
law 18422
subst 18421 48 0 1923 18423
mulS 0 1
law 18425
subst 18418 18419 0 18424 18426
intro 18427
gen 18428
mp 18410 18416 18429
mp 50 18406 18430
intro 18431
= 113 25
imp 18433 6118
= 128 8
= 127 5
imp 18435 18436
all 18437
spec 40 17 1923
spec 18438 5 18439
spec 18434 1 18440
= 135 1
= 17301 1
spec 14 5 12692
subst 18443 13 8 18444 1923
subst 18442 42 8 18445 17337
mp 36 18441 18446
intro 18447
gen 18448
gen 18449
gen 18450
mp 47 18432 18451
intro 18452
+ 17 193
= 18454 17240
imp 18455 37
imp 38 18456
all 18457
= 12666 12696
imp 18459 104
ind 38
subst 17990 12696 1 12700 1923
subst 4061 12666 1 18462 17258
intro 18463
mp 18460 18461 18464
= 17296 9
inj 25 8
law 18467
+ 112 6
= 18469 1
subst 18470 17240 9 18227 1923
= 1 18469
addS 17 1
law 18473
refl 18454
law 18475
subst 18472 18454 17296 18474 18476
subst 17299 18454 9 18471 18477
mp 18466 18468 18478
mp 36 1923 18479
intro 18480
intro 18481
gen 18482
mp 18458 18465 18483
gen 18484
gen 18485
mp 41 18453 18486
intro 18487
+ 112 18
= 18489 1
+ 18104 5
= 18491 1
+ 10073 1
+ 17 112
+ 18494 1
= 18495 10801
spec 10021 17 10022
spec 18496 1 18497
= 18491 13
spec 5755 5 5756
refl 19
law 18501
subst 18499 18 10073 18500 18502
subst 18492 18493 31 18498 18503
= 1 18491
+ 18104 1
= 18506 10800
spec 5810 5 5811
spec 18507 1 18508
subst 18505 19 20 18509 18502
subst 18490 19 31 18504 18510
gen 18511
gen 18512
gen 18513
mp 35 18488 18514
intro 18515
+ 17 13
+ 135 17
= 1 18518
spec 5810 1 5811
spec 10020 5 18520
refl 26
law 18522
subst 18519 26 18517 18521 18523
= 18489 113
refl 20
law 18526
subst 18525 8 13 10321 18527
subst 18490 18517 26 18524 18528
subst 18492 20 26 18529 18509
gen 18530
gen 18531
gen 18532
mp 30 18516 18533
intro 18534
+ 18 193
+ 17 17240
= 18536 18537
imp 21 18538
all 18539
+ 8 0
+ 5 12696
= 18541 18542
ind 21
+ 18 0
= 18545 1
= 18 25
= 1 12666
refl 12696
law 18549
subst 18548 12696 1 12700 18550
refl 8
law 18552
subst 18547 1 12696 18551 18553
add0 8
law 18555
subst 18546 8 18542 18554 18556
mp 18543 18544 18557
+ 18104 6
= 18559 1
s 19
s 18491
= 18562 1
s 20
s 18489
= 18565 1
+ 17 9
+ 112 18178
= 18568 113
= 1 17253
subst 18570 17240 9 18227 17269
refl 18567
law 18572
subst 18569 9 17240 18571 18573
= 1 18568
addS 17 8
law 18576
subst 18575 18567 18564 18577 18573
subst 18566 18567 18537 18574 18578
= 18562 193
refl 18561
law 18581
subst 18580 19 20 1923 18582
subst 18563 18564 18537 18579 18583
addS 18 1
law 18585
subst 18560 18561 18537 18584 18586
intro 18587
gen 18588
mp 18540 18558 18589
gen 18590
gen 18591
mp 24 18535 18592
intro 18593
= 17240 12638
imp 14 18595
all 18596
= 12696 2
ind 14
+ 0 5
= 1 18600
refl 2
law 18602
subst 18601 2 1 18010 18603
subst 17988 1 2 18604 12700
mp 18598 18599 18605
= 18178 1
s 13
= 1 12641
spec 11 1 1923
spec 10 5 18610
subst 18609 12638 18608 18611 12712
= 18178 193
refl 9
law 18614
subst 18613 8 13 1923 18615
subst 18607 18608 12638 18612 18616
subst 17254 9 12638 18617 18227
intro 18618
gen 18619
mp 18597 18606 18620
gen 18621
mp 16 18594 18622
intro 18623
+ 6 193
s 17240
= 18625 18626
imp 10 18627
all 18628
+ 193 0
= 18630 12697
ind 10
+ 6 0
= 18633 1
subst 17194 1 12696 18551 17216
add0 193
law 18636
subst 18634 193 12697 18635 18637
mp 18631 18632 18638
+ 168 6
= 18640 1
s 7
s 12644
= 18643 1
s 9
s 18178
= 18646 193
refl 18645
law 18648
subst 18647 9 17240 18571 18649
= 18643 193
refl 18642
law 18652
subst 18651 7 9 1923 18653
subst 18644 18645 18626 18650 18654
addS 6 1
law 18656
subst 18641 18642 18626 18655 18657
intro 18658
gen 18659
mp 18629 18639 18660
gen 18661
mp 12 18624 18662
intro 18663
+ 0 193
= 18665 193
imp 3 18666
all 18667
+ 0 0
= 18669 0
ind 3
add0 0
law 18672
mp 18670 18671 18673
+ 0 6
= 18675 1
s 2
s 18600
= 18678 193
refl 18677
law 18680
subst 18679 2 1 1923 18681
addS 0 1
law 18683
subst 18676 18677 193 18682 18684
intro 18685
gen 18686
mp 18668 18674 18687
mp 4 18664 18688"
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
    (link Peanis.Theory.pa target part9.rest 10 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (n6 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n2)) ∧ (∃ n7 : Nat, (((Nat.succ n2) + n7) = (n6 * n0)))))))))) → ((((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n3)) ∧ (∃ n7 : Nat, (((Nat.succ n3) + n7) = (n6 * n1)))))))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))))) :=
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
