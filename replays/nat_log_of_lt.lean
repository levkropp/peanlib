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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
+ 10 2
z
s 12
= 11 13
imp 14 6
all 15
imp 16 6
= 2 12
imp 17 18
= 0 12
imp 20 18
s 13
+ 22 2
= 23 10
imp 24 6
all 25
imp 26 6
+ 13 2
= 28 4
imp 29 6
all 30
imp 31 6
* 13 0
s 33
= 23 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 13
= 4 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 4
+ 48 2
v n6
= 49 50
imp 51 6
all 52
imp 53 6
* 48 10
s 55
= 3 56
imp 57 6
all 58
imp 59 6
v n4
* 2 56
+ 62 0
= 61 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 60 68
imp 69 6
v n8
* 0 71
s 72
+ 73 2
s 48
* 75 10
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 2 77
+ 82 72
= 61 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 70 90
imp 54 91
all 92
all 93
s 10
+ 95 2
s 61
* 97 0
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 10
= 4 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
imp 112 6
imp 94 113
imp 114 6
imp 115 6
imp 47 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
+ 0 2
= 125 10
imp 126 6
all 127
imp 128 6
* 0 61
= 96 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 129 135
imp 136 6
imp 137 6
imp 124 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 32 143
imp 27 144
imp 145 6
imp 21 146
imp 147 6
imp 148 6
imp 19 149
imp 150 6
imp 151 18
all 152
imp 9 153
all 154
all 155"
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
imp 1377 1379
imp 191 1379
imp 388 912
all 1477
all 1478
imp 1479 1006
imp 1480 89
imp 1481 89
imp 259 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 169 1393
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 204 1495
imp 1496 89
imp 1497 89
imp 1490 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 369 1503
imp 1384 1504
imp 1505 89
imp 1476 1506
imp 1507 89
imp 1508 89
imp 1475 1509
imp 1510 89
imp 219 1511
all 1512
all 1513
imp 241 1379
imp 243 1379
imp 388 300
all 1517
all 1518
imp 1519 1006
imp 1520 89
imp 1521 89
imp 259 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 346
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 237 1535
imp 232 1536
imp 1537 89
imp 1516 1538
imp 1539 89
imp 1540 89
imp 1515 1541
imp 1542 89
imp 1281 243
imp 1284 243
imp 1049 1302
all 1546
all 1547
imp 1548 1068
imp 1549 89
imp 1550 89
imp 259 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 1342
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 529 1564
imp 1276 1565
imp 1566 89
imp 1545 1567
imp 1568 89
imp 1569 89
imp 1544 1570
imp 1571 89
imp 1281 191
imp 1284 191
imp 264 1302
all 1575
all 1576
imp 1577 322
imp 1578 89
imp 1579 89
imp 259 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 1342
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 529 1593
imp 1276 1594
imp 1595 89
imp 1574 1596
imp 1597 89
imp 1598 89
imp 1573 1599
imp 1600 89
imp 1601 104
imp 1572 1602
all 1603
+ 260 1
= 1605 51
imp 1606 89
all 1607
imp 1608 89
imp 1609 243
= 228 260
imp 1611 89
all 1612
imp 1613 89
v n11
* 5 1615
s 1616
+ 1617 1
= 1618 286
imp 1619 89
all 1620
imp 1621 89
+ 291 1616
= 127 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 279 1630
imp 1049 1631
all 1632
all 1633
imp 1634 1068
imp 1635 89
imp 1636 89
imp 259 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 722 897
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 533 1650
imp 1651 89
imp 1652 89
imp 1645 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 658 1658
imp 1614 1659
imp 1660 89
imp 1428 1661
imp 1662 89
imp 1663 89
imp 1610 1664
imp 1665 89
imp 1609 191
imp 264 1631
all 1668
all 1669
imp 1670 322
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
imp 1681 1653
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 658 1686
imp 1614 1687
imp 1688 89
imp 1455 1689
imp 1690 89
imp 1691 89
imp 1667 1692
imp 1693 89
imp 1694 104
imp 1666 1695
all 1696
all 1697
hyp
spec 1473 17 1699
spec 1698 5 1700
spec 1604 1 1701
spec 1470 0 1702
mp 359 1703 1699
= 7 127
imp 1705 89
all 1706
imp 1707 89
imp 1426 1379
imp 388 1137
all 1710
all 1711
imp 1712 1006
imp 1713 89
imp 1714 89
imp 259 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
= 169 390
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 204 1728
imp 1729 89
imp 1730 89
imp 1723 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 369 1736
imp 1432 1737
imp 1738 89
imp 1476 1739
imp 1740 89
imp 1741 89
imp 1709 1742
imp 1743 89
imp 1708 1744
spec 1513 17 1699
spec 1745 5 1746
mp 879 1747 1699
mp 1543 1704 1748
intro 1749
gen 1750
intro 1751
gen 1752
gen 1753
intro 1754
refl 0
law 1756
intro 1757
mp 1475 1699 1758
mp 1476 1699 1758
imp 993 409
imp 1761 89
imp 1762 89
imp 259 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 51 17
= 7 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 369 1777
imp 1778 89
imp 1779 89
imp 1771 1780
imp 1781 89
spec 1501 51 1699
spec 420 5 1699
mp 1771 1699 1784
mp 369 1699 1699
= 1 1772
spec 56 5 1699
refl 245
law 1789
subst 1787 245 5 1788 1790
subst 186 5 245 1791 1699
mp 1776 1786 1792
intro 1793
mp 1779 1785 1794
intro 1795
mp 1782 1783 1796
intro 1797
intro 1798
intro 1799
mp 1505 1760 1800
intro 1801
mp 1508 1759 1802
intro 1803
intro 1804
gen 1805
gen 1806
mp 1514 1755 1807
intro 1808
imp 1426 89
imp 1282 89
= 17 1
imp 337 1812
imp 121 1813
spec 214 5 1699
spec 1814 1 1815
imp 219 89
spec 225 1 1699
spec 224 5 1818
imp 1601 1593
imp 529 1820
imp 1276 1821
= 305 897
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 337 1827
imp 1828 89
imp 1829 89
imp 1681 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 237 1835
imp 1614 1836
imp 1837 89
imp 244 1838
imp 1839 89
imp 1840 89
imp 1667 1841
imp 1842 89
imp 1843 1835
imp 237 1844
imp 1614 1845
all 1846
spec 364 112 1699
spec 1847 17 1848
spec 1822 5 1849
mp 1432 1850 1699
mp 658 1851 1699
mp 1453 1852 1699
= 722 127
imp 1854 89
all 1855
imp 1856 89
spec 181 112 1699
= 1334 17
imp 1859 89
all 1860
imp 1861 89
= 1334 5
imp 1863 89
all 1864
imp 1865 89
imp 108 1866
imp 1862 1867
+ 927 1
= 1869 17
imp 1870 89
all 1871
imp 1872 89
= 1869 5
imp 1874 89
all 1875
imp 1876 89
imp 108 1877
imp 1873 1878
all 1879
spec 125 304 1699
spec 1880 1 1881
spec 1868 112 1882
imp 1609 1282
= 127 0
imp 1885 1282
imp 1202 1631
all 1887
all 1888
imp 1889 1318
imp 1890 89
imp 1891 89
imp 259 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 8 260
imp 1901 89
all 1902
imp 1903 89
= 1869 897
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1904 1909
imp 1910 89
imp 1911 89
imp 1900 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1263 1917
imp 1614 1918
imp 1919 89
imp 1886 1920
imp 1921 89
imp 1922 89
imp 1884 1923
imp 1924 89
= 305 127
imp 1926 89
all 1927
imp 1928 89
imp 1329 1866
imp 1929 1930
imp 1925 1931
imp 1263 1932
imp 1614 1933
= 228 683
imp 1935 89
all 1936
imp 1937 89
= 233 260
imp 1939 89
all 1940
imp 1941 89
+ 683 1
= 1943 51
imp 1944 89
all 1945
imp 1946 89
imp 1947 1284
= 389 0
imp 1949 1284
= 169 862
imp 1951 89
all 1952
imp 1953 89
v n12
* 5 1955
s 1956
+ 1957 1
= 1958 286
imp 1959 89
all 1960
imp 1961 89
+ 291 1956
= 127 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 279 1970
imp 1954 1971
all 1972
all 1973
s 683
* 1975 5
s 1976
= 305 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 112
= 17 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 89
imp 1974 1991
imp 1992 89
imp 1993 89
imp 259 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 8 683
imp 2003 89
all 2004
imp 2005 89
+ 1975 1
= 2007 281
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2006 2012
imp 2013 89
imp 2014 89
imp 2002 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1942 2020
imp 1938 2021
imp 2022 89
imp 1950 2023
imp 2024 89
imp 2025 89
imp 1948 2026
imp 2027 89
= 722 17
imp 2029 89
all 2030
imp 2031 89
imp 1681 1877
imp 2032 2033
imp 2028 2034
imp 1942 2035
imp 1938 2036
all 2037
= 228 280
imp 2039 89
all 2040
imp 2041 89
= 233 683
imp 2043 89
all 2044
imp 2045 89
+ 280 1
= 2047 51
imp 2048 89
all 2049
imp 2050 89
imp 2051 1282
= 260 0
imp 2053 1282
v n13
* 5 2055
s 2056
+ 2057 1
= 2058 286
imp 2059 89
all 2060
imp 2061 89
+ 291 2056
= 127 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 279 2070
imp 1202 2071
all 2072
all 2073
imp 2074 1318
imp 2075 89
imp 2076 89
imp 259 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 8 280
imp 2086 89
all 2087
imp 2088 89
s 280
+ 2090 1
= 2091 1122
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
imp 2098 89
imp 2085 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2046 2104
imp 2042 2105
imp 2106 89
imp 2054 2107
imp 2108 89
imp 2109 89
imp 2052 2110
imp 2111 89
imp 264 1971
all 2113
all 2114
imp 2115 322
imp 2116 89
imp 2117 89
imp 259 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
= 2007 5
imp 2127 89
all 2128
imp 2129 89
imp 2126 2130
imp 1359 2131
imp 2112 2132
imp 2046 2133
imp 2042 2134
all 2135
all 2136
= 228 862
imp 2138 89
all 2139
imp 2140 89
+ 862 1
= 2142 51
imp 2143 89
all 2144
imp 2145 89
imp 2146 1282
v n14
* 5 2148
s 2149
+ 2150 1
= 2151 286
imp 2152 89
all 2153
imp 2154 89
+ 291 2149
= 127 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 279 2163
imp 1202 2164
all 2165
all 2166
imp 2167 1318
imp 2168 89
imp 2169 89
imp 259 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
= 1334 1287
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 1333 2183
imp 2184 89
imp 2185 89
imp 2178 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 529 2191
imp 2141 2192
imp 2193 89
imp 1285 2194
imp 2195 89
imp 2196 89
imp 2147 2197
imp 2198 89
imp 264 2071
all 2200
all 2201
imp 2202 322
imp 2203 89
imp 2204 89
imp 259 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 1363
imp 1359 2214
imp 2199 2215
imp 529 2216
imp 2141 2217
all 2218
all 2219
all 2220
spec 1372 127 1699
spec 2221 112 2222
spec 2137 5 2223
spec 2038 17 2224
spec 1934 1 2225
mp 1276 2226 1699
mp 529 2227 1699
mp 1572 2228 1699
mp 879 2229 1699
mp 1246 2230 1699
mp 1363 1883 2231
mp 533 2232 1699
mp 1857 1858 2233
intro 2234
mp 1436 1699 1699
intro 2236
intro 2237
mp 1438 1699 2238
intro 2239
dne 2240
mp 1436 2235 2241
intro 2242
mp 533 1699 1699
intro 2244
intro 2245
mp 1438 1699 2246
intro 2247
dne 2248
mp 533 2243 2249
intro 2250
mp 1439 1699 1699
intro 2252
intro 2253
mp 1441 1699 2254
intro 2255
dne 2256
mp 1439 2251 2257
intro 2258
mp 1246 1699 1699
intro 2260
intro 2261
mp 1441 1699 2262
intro 2263
dne 2264
mp 1246 2259 2265
intro 2266
mp 1442 2267 1699
mp 89 1699 2268
intro 2269
gen 2270
mp 1444 1853 2271
intro 2272
dne 2273
intro 2274
mp 1817 1819 2275
mp 108 1816 2276
= 305 5
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2282 337
spec 225 5 1699
spec 2283 1 2284
spec 1822 1 1849
mp 1432 2286 1699
mp 658 2287 1699
mp 1468 2288 1699
imp 1609 1284
imp 1885 1284
imp 1954 1631
all 2292
all 2293
imp 2294 1991
imp 2295 89
imp 2296 89
imp 259 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 1912
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 1263 2310
imp 1614 2311
imp 2312 89
imp 2291 2313
imp 2314 89
imp 2315 89
imp 2290 2316
imp 2317 89
= 722 112
imp 2319 89
all 2320
imp 2321 89
imp 1559 1866
imp 2322 2323
imp 2318 2324
imp 1263 2325
imp 1614 2326
imp 1947 1885
imp 1949 1885
= 169 1286
imp 2330 89
all 2331
imp 2332 89
imp 2333 1971
all 2334
all 2335
* 2090 5
s 2337
= 305 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 112
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 89
imp 2336 2352
imp 2353 89
imp 2354 89
imp 259 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 2015
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 1942 2368
imp 1938 2369
imp 2370 89
imp 2329 2371
imp 2372 89
imp 2373 89
imp 2328 2374
imp 2375 89
imp 1862 2033
imp 2376 2377
imp 1942 2378
imp 1938 2379
all 2380
spec 2137 17 2223
spec 2381 5 2382
spec 2327 1 2383
mp 1276 2384 1699
mp 529 2385 1699
mp 1355 2386 1699
mp 1359 2387 1699
mp 1151 2388 1699
mp 1363 1883 2389
mp 533 2390 1699
mp 1857 1858 2391
intro 2392
mp 1436 2393 2241
intro 2394
mp 533 2395 2249
intro 2396
mp 1456 1699 2254
intro 2398
dne 2399
mp 1439 2397 2400
intro 2401
mp 1151 1699 1699
intro 2403
intro 2404
mp 1456 1699 2405
intro 2406
dne 2407
mp 1151 2402 2408
intro 2409
mp 1457 2410 1699
mp 89 1699 2411
intro 2412
gen 2413
mp 1459 2289 2414
intro 2415
dne 2416
intro 2417
mp 223 2285 2418
mp 204 2277 2419
intro 2420
= 0 17
imp 2422 89
= 2 112
imp 2424 89
all 2425
imp 2426 89
= 0 1
imp 2428 89
imp 2429 369
imp 97 2430
spec 210 0 1699
spec 2431 17 2432
spec 97 17 1699
mp 2427 2433 2434
subst 191 0 17 1699 1757
mp 1282 1699 2436
intro 2437
mp 2423 2435 2438
mp 658 2421 2439
intro 2440
= 1277 5
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
= 7 389
imp 2447 89
all 2448
imp 2449 89
imp 2446 2450
spec 221 112 1699
spec 2451 51 2452
mp 1810 2453 1699
mp 1432 2441 2454
mp 104 1699 2455
intro 2456
= 1 5
= 233 390
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 1392 2463
imp 2464 89
imp 2465 89
imp 1151 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 1388 2471
imp 1432 2472
imp 2473 89
imp 1380 2474
imp 2475 89
imp 2476 89
imp 1454 2477
imp 2478 89
= 233 975
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 1392 2484
imp 2485 89
imp 2486 89
imp 1588 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 1388 2492
imp 1276 2493
imp 2494 89
imp 1380 2495
imp 2496 89
imp 2497 89
imp 1573 2498
imp 2499 89
imp 2500 191
spec 1416 112 1699
spec 2501 1 2502
imp 191 243
= 169 975
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 204 2509
imp 2510 89
imp 2511 89
imp 1559 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 369 2517
imp 1276 2518
imp 2519 89
imp 2504 2520
imp 2521 89
imp 2522 89
imp 1544 2523
imp 2524 89
subst 2525 17 0 1699 1699
mp 2479 2503 2526
refl 1
law 2528
subst 2458 1 0 2527 2529
imp 1379 243
imp 1246 2466
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 1388 2536
imp 1432 2537
imp 2538 89
imp 2531 2539
imp 2540 89
imp 2541 89
imp 1427 2542
imp 2543 89
spec 2501 5 2502
imp 191 1282
imp 1329 2512
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 369 2551
imp 1276 2552
imp 2553 89
imp 2546 2554
imp 2555 89
imp 2556 89
imp 1283 2557
imp 2558 89
subst 2559 17 0 1699 1699
mp 2544 2545 2560
subst 1812 0 1 2530 2561
mp 104 1699 2562
intro 2563
mp 1811 2457 2564
intro 2565
dne 2566
mp 104 1699 2567
intro 2568
imp 1601 191
imp 1281 2570
imp 1843 191
imp 1609 2572
all 2573
spec 1421 112 1699
spec 2574 17 2575
spec 2571 1 2576
mp 1426 2577 1699
mp 1468 2578 1699
subst 2458 1 0 2579 2529
spec 2571 5 2576
mp 1426 2581 1699
mp 1453 2582 1699
subst 1812 0 1 2580 2583
mp 104 1699 2584
intro 2585
mp 1810 2569 2586
intro 2587
dne 2588
intro 2589
intro 2590
gen 2591
gen 2592
gen 2593
gen 2594
mp 1474 1809 2595
intro 2596
mp 242 1699 1699
intro 2598
intro 2599
mp 358 1699 2600
intro 2601
dne 2602
mp 241 2603 1699
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
mp 1422 2597 2609
intro 2610
mp 1411 1699 1699
intro 2612
intro 2613
mp 1413 1699 2614
intro 2615
dne 2616
mp 1380 1699 1699
intro 2618
intro 2619
mp 1410 2617 2620
intro 2621
dne 2622
mp 1379 2623 1757
intro 2624
gen 2625
gen 2626
mp 1417 2611 2627
intro 2628
imp 1885 191
imp 1681 1912
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 1263 2635
imp 1614 2636
imp 2637 89
imp 2630 2638
imp 2639 89
imp 2640 89
imp 1667 2641
imp 2642 89
imp 2643 2635
imp 1263 2644
imp 1614 2645
imp 1947 191
= 305 281
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 337 2652
imp 2653 89
imp 2654 89
imp 2126 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 237 2660
imp 1938 2661
imp 2662 89
imp 244 2663
imp 2664 89
imp 2665 89
imp 2647 2666
imp 2667 89
imp 2668 2660
imp 237 2669
imp 1938 2670
all 2671
spec 364 127 1699
spec 2672 112 2673
spec 2646 17 2674
mp 1276 2675 1699
mp 529 2676 1699
mp 1355 2677 1699
+ 975 1
= 2679 17
imp 2680 89
all 2681
imp 2682 89
* 17 683
= 1869 2684
imp 2685 89
all 2686
imp 2687 89
+ 2684 1
= 2689 5
imp 2690 89
all 2691
imp 2692 89
imp 2693 1877
imp 2688 2694
= 2007 17
imp 2696 89
all 2697
imp 2698 89
imp 108 2130
imp 2699 2700
all 2701
* 1 389
spec 125 306 1699
spec 2702 2703 2704
spec 2695 5 2705
mp 1338 2706 1699
imp 1548 1104
imp 2708 89
imp 2709 89
imp 259 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 169 2090
imp 2719 89
all 2720
imp 2721 89
imp 2722 1302
all 2723
all 2724
* 112 280
s 2726
+ 2727 1
s 927
* 2729 5
s 2730
= 2728 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 2726
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2725 2745
imp 2746 89
imp 2747 89
imp 259 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
= 1334 127
imp 2757 89
all 2758
imp 2759 89
s 862
= 169 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 1631
all 2766
all 2767
* 127 862
s 2769
+ 2770 1
s 1975
* 2772 5
s 2773
= 2771 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 2769
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2768 2788
imp 2789 89
imp 2790 89
imp 259 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 1900 2693
imp 2799 2800
imp 2760 2801
imp 2046 2802
= 233 280
imp 2804 89
all 2805
imp 2806 89
= 1869 389
imp 2808 89
all 2809
imp 2810 89
s 1286
= 169 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 1971
all 2817
all 2818
s 2090
* 2820 5
s 2821
= 722 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 127
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 89
imp 2819 2836
imp 2837 89
imp 2838 89
imp 259 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2002 108
imp 2847 2848
imp 2811 2849
imp 2807 2850
all 2851
= 233 862
imp 2853 89
all 2854
imp 2855 89
= 2007 112
imp 2857 89
all 2858
imp 2859 89
s 1615
= 169 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 2071
all 2866
all 2867
s 2761
* 2869 5
s 2870
= 722 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 127
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 89
imp 2868 2885
imp 2886 89
imp 2887 89
imp 259 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 1049 2071
all 2897
all 2898
imp 2899 1068
imp 2900 89
imp 2901 89
imp 259 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 108
imp 2896 2911
imp 2860 2912
imp 2856 2913
all 2914
all 2915
= 233 1286
imp 2917 89
all 2918
imp 2919 89
imp 2167 1221
imp 2921 89
imp 2922 89
imp 259 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 1049 2164
all 2932
all 2933
imp 2934 1068
imp 2935 89
imp 2936 89
imp 259 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 108
imp 2931 2946
imp 132 2947
imp 2920 2948
all 2949
all 2950
all 2951
spec 1271 389 1699
spec 2952 304 2953
spec 2916 17 2954
spec 2852 2703 2955
spec 2803 5 2956
= 233 227
imp 2958 89
all 2959
imp 2960 89
= 228 5
imp 2962 89
all 2963
imp 2964 89
imp 2965 369
imp 2961 2966
imp 108 369
imp 237 2968
all 2969
spec 125 51 1699
spec 2970 227 2971
spec 2967 389 2972
spec 102 51 1699
mp 2961 2973 2974
mp 1614 2975 1699
mp 1942 2957 2976
mp 2322 2977 1699
* 112 862
s 2979
+ 2980 1
= 2981 2774
imp 2982 89
all 2983
imp 2984 89
+ 2779 2979
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 2768 2994
imp 2995 89
imp 2996 89
imp 259 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2305 3005
imp 931 1971
all 3007
all 3008
* 112 1286
s 3010
+ 3011 1
= 3012 940
imp 3013 89
all 3014
imp 3015 89
+ 945 3010
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 3024 89
imp 3009 3025
imp 3026 89
imp 3027 89
imp 259 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2126 3036
all 3037
spec 968 389 1699
spec 3038 112 3039
spec 3006 1 3040
mp 1329 3041 1699
mp 2756 2978 3042
mp 2718 3043 1699
mp 2683 2707 3044
intro 3045
mp 1338 1699 1699
intro 3047
intro 3048
mp 1340 1699 3049
intro 3050
dne 3051
mp 1338 3046 3052
intro 3053
mp 1333 1699 1699
intro 3055
intro 3056
mp 1340 1699 3057
intro 3058
dne 3059
mp 1333 3054 3060
intro 3061
mp 1341 1699 1699
intro 3063
intro 3064
mp 1343 1699 3065
intro 3066
dne 3067
mp 1341 3062 3068
intro 3069
mp 1329 1699 1699
intro 3071
intro 3072
mp 1343 1699 3073
intro 3074
dne 3075
mp 1329 3070 3076
intro 3077
mp 1344 3078 1699
mp 1862 1699 3079
intro 3080
gen 3081
mp 1346 2678 3082
intro 3083
dne 3084
intro 3085
intro 3086
intro 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
gen 3094
mp 1373 2629 3095
intro 3096
= 435 5
imp 3098 89
all 3099
imp 3100 89
imp 192 121
imp 3101 3102
spec 383 5 1699
spec 3103 1 3104
= 1277 127
imp 3106 89
all 3107
imp 3108 89
imp 1954 1302
all 3110
all 3111
= 1334 1977
imp 3113 89
all 3114
imp 3115 89
+ 1982 389
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 3112 3125
imp 3126 89
imp 3127 89
imp 259 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 1329 3101
imp 3136 3137
imp 3109 3138
= 1605 389
imp 3140 89
all 3141
imp 3142 89
imp 2333 1631
all 3144
all 3145
= 722 2338
imp 3147 89
all 3148
imp 3149 89
+ 2343 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 3146 3159
imp 3160 89
imp 3161 89
imp 259 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 2305 380
imp 3170 3171
imp 3143 3172
all 3173
= 1943 112
imp 3175 89
all 3176
imp 3177 89
= 169 1615
imp 3179 89
all 3180
imp 3181 89
imp 3182 1971
all 3183
all 3184
* 2761 5
s 3186
= 722 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 127
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 89
imp 3185 3201
imp 3202 89
imp 3203 89
imp 259 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 1049 1971
all 3213
all 3214
imp 3215 1068
imp 3216 89
imp 3217 89
imp 259 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 380
imp 3212 3227
imp 3178 3228
all 3229
all 3230
imp 2074 1221
imp 3232 89
imp 3233 89
imp 259 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 2910 380
imp 3242 3243
imp 132 3244
all 3245
all 3246
all 3247
spec 1253 127 1699
spec 3248 112 3249
spec 3231 17 3250
spec 3174 5 3251
spec 3139 1 3252
mp 132 3253 1699
mp 1232 3254 1699
mp 1246 3255 1699
mp 380 3105 3256
imp 369 2429
spec 189 0 1699
spec 3258 1 3259
imp 1329 369
imp 1681 369
all 3262
spec 1258 127 1699
mp 1263 3264 1699
spec 3263 17 3265
spec 3261 1 3266
mp 1246 3267 1699
mp 369 3260 3268
subst 2458 1 0 1699 2529
mp 2428 3269 3270
intro 3271
mp 192 3257 3272
intro 3273
intro 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 1272 3097 3282
intro 3283
imp 1045 369
all 3285
imp 1256 3286
all 3287
imp 1017 369
all 3289
ind 1256
imp 1490 1018
spec 1020 5 1699
spec 3292 1 3293
mp 1017 3294 1699
subst 2458 1 51 3295 2529
spec 92 51 1699
subst 369 51 1 3296 3297
intro 3298
gen 3299
mp 3290 3291 3300
= 169 1975
imp 3302 89
all 3303
imp 3304 89
imp 3305 300
all 3306
all 3307
s 723
* 3309 5
s 3310
= 305 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 112
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3308 3325
imp 3326 89
imp 3327 89
imp 259 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 1205 1318
imp 3337 89
imp 3338 89
imp 259 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
* 1 127
= 5 3348
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3336 3355
imp 931 1137
all 3357
all 3358
imp 3359 1034
imp 3360 89
imp 3361 89
imp 259 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
= 5 2703
imp 3371 89
imp 1559 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3370 3377
all 3378
spec 1090 17 1699
spec 3379 5 3380
spec 3356 1 3381
mp 1045 3382 1699
= 1 17
mp 1081 1699 1699
intro 3385
intro 3386
mp 1083 1699 3387
intro 3388
dne 3389
refl 5
law 3391
subst 3384 5 1080 3390 3392
spec 433 1 1699
spec 432 112 3394
imp 3347 369
spec 3396 1 1699
mp 1079 1699 1699
intro 3398
intro 3399
mp 1083 1699 3400
intro 3401
dne 3402
mp 1079 3397 3403
mp 369 3395 3404
mp 529 3405 1699
subst 369 1080 5 3393 3406
mp 237 1699 3407
intro 3408
gen 3409
mp 1086 3383 3410
intro 3411
dne 3412
intro 3413
gen 3414
intro 3415
gen 3416
mp 3288 3301 3417
intro 3418
gen 3419
mp 1259 3284 3420
intro 3421
imp 1681 89
all 3423
imp 2126 89
all 3425
imp 3426 89
spec 973 389 1699
spec 3427 1 3428
* 127 1
= 3430 112
imp 3431 89
all 3432
imp 3433 89
* 389 1
= 3435 5
imp 3436 89
all 3437
imp 3438 89
imp 2294 3125
imp 3440 89
imp 3441 89
imp 259 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
* 260 112
s 3451
+ 3452 1
= 3453 1977
imp 3454 89
all 3455
imp 3456 89
+ 1982 3451
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 3465 89
imp 2294 3466
imp 3467 89
imp 3468 89
imp 259 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
* 683 127
s 3478
+ 3479 1
= 3480 2338
imp 3481 89
all 3482
imp 3483 89
+ 2343 3478
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3484 3490
imp 3491 89
imp 3492 89
imp 2336 3493
imp 3494 89
imp 3495 89
imp 259 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
* 127 5
= 3505 1
imp 2363 3506
imp 3504 3507
imp 3182 2071
all 3509
all 3510
imp 3511 3201
imp 3512 89
imp 3513 89
imp 259 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
= 305 3187
imp 3523 89
all 3524
imp 3525 89
+ 3192 112
= 17 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
imp 3534 89
imp 3511 3535
imp 3536 89
imp 3537 89
imp 259 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 104
imp 3522 3547
all 3548
imp 2934 1104
imp 3550 89
imp 3551 89
imp 259 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 2945 104
imp 3560 3561
all 3562
all 3563
spec 1120 260 1699
spec 3564 127 3565
spec 3549 435 3566
spec 3508 17 3567
imp 676 1971
all 3569
all 3570
* 304 5
s 3572
= 3480 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 3478
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3571 3587
imp 3588 89
imp 3589 89
imp 259 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
+ 1615 683
= 169 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 1971
all 3604
all 3605
* 683 112
s 3607
+ 3608 1
+ 862 389
s 3610
* 3611 5
s 3612
= 3609 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 3607
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3606 3627
imp 3628 89
imp 3629 89
imp 259 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3226 3638
+ 1955 260
= 169 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 2071
all 3645
all 3646
* 280 112
s 3648
+ 3649 1
+ 1286 127
s 3651
* 3652 5
s 3653
= 3650 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 3648
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 89
imp 3647 3668
imp 3669 89
imp 3670 89
imp 259 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2213 3679
all 3680
= 1869 2338
imp 3682 89
all 3683
imp 3684 89
+ 2343 260
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
imp 3146 3694
imp 3695 89
imp 3696 89
imp 259 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3185 3535
imp 3706 89
imp 3707 89
imp 259 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 264 2164
all 3717
all 3718
imp 3719 322
imp 3720 89
imp 3721 89
imp 259 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
+ 2055 260
= 169 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 2164
all 3736
all 3737
+ 1615 127
s 3739
* 3740 5
s 3741
= 1162 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 1160
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
imp 3755 89
imp 3738 3756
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
imp 3730 3767
all 3768
all 3769
imp 3716 3770
v n15
* 5 3772
s 3773
+ 3774 1
= 3775 286
imp 3776 89
all 3777
imp 3778 89
+ 291 3773
= 127 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 279 3787
imp 264 3788
all 3789
all 3790
imp 3791 322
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
imp 1156 3788
all 3803
all 3804
imp 3805 1180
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
imp 3802 3816
all 3817
all 3818
imp 2213 3819
all 3820
spec 1197 260 1699
spec 3821 389 3822
spec 3771 112 3823
mp 3705 3824 1699
spec 3681 5 3825
spec 3639 1 3826
mp 1681 3827 1699
subst 3598 640 127 1699 3828
mp 3477 3568 3829
mp 3450 3830 1699
= 435 435
= 3430 3505
imp 3833 89
spec 3834 1 1699
refl 435
law 3836
mp 3832 3835 3837
intro 3838
subst 3439 435 17 3831 3839
mp 3434 1699 3840
intro 3841
gen 3842
mp 3424 3429 3843
intro 3844
dne 3845
mp 439 1699 3846
intro 3847
gen 3848
mp 131 1699 3849
intro 3850
dne 3851
intro 3852
intro 3853
intro 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
mp 1254 3422 3860
intro 3861
+ 280 927
= 169 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 1137
all 3868
all 3869
+ 260 306
s 3871
* 3872 5
s 3873
= 1162 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 1160
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3870 3888
imp 3889 89
imp 3890 89
imp 259 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3370 3899
all 3900
imp 1193 3901
all 3902
+ 683 0
= 169 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 300
all 3909
all 3910
* 127 112
s 3912
+ 3913 1
+ 389 0
s 3915
* 3916 5
s 3917
= 3914 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 3912
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 89
imp 3911 3932
imp 3933 89
imp 3934 89
imp 259 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 1530 3943
all 3944
ind 1193
+ 280 0
= 169 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 1137
all 3952
all 3953
+ 260 0
s 3955
* 3956 5
s 3957
= 305 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 112
= 17 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
imp 3971 89
imp 3954 3972
imp 3973 89
imp 3974 89
imp 259 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
= 1 69
= 70 17
imp 1723 1018
spec 1020 112 1699
spec 3986 1 3987
mp 1530 3988 1699
subst 2458 1 51 3989 2529
spec 53 5 1699
subst 3985 51 1 3990 3991
refl 59
law 3993
subst 3984 59 5 3992 3994
imp 676 1137
all 3996
all 3997
= 1334 3573
imp 3999 89
all 4000
imp 4001 89
+ 3578 389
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
imp 259 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
+ 17 0
+ 112 0
= 1 4024
add0 17
law 4026
refl 4023
law 4028
subst 4025 4023 17 4027 4029
subst 4022 17 4023 4030 1699
subst 3983 5 59 3995 4031
intro 4032
gen 4033
mp 3945 3946 4034
imp 3305 1302
all 4036
all 4037
imp 4038 3325
imp 4039 89
imp 4040 89
imp 259 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
* 1 260
= 5 4050
imp 4051 89
imp 1900 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4049 4057
imp 931 1631
all 4059
all 4060
imp 4061 1034
imp 4062 89
imp 4063 89
imp 259 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
* 1 683
= 5 4073
imp 4074 89
imp 3226 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4072 4080
all 4081
spec 1090 127 1699
spec 4082 5 4083
spec 4058 1 4084
mp 3370 4085 1699
+ 862 1975
= 169 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 1302
all 4092
all 4093
* 260 127
s 4095
+ 4096 1
+ 683 723
s 4098
* 4099 5
s 4100
= 4097 4101
imp 4102 89
all 4103
imp 4104 89
* 1 4101
+ 4106 4095
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4105 4112
imp 4113 89
imp 4114 89
imp 4094 4115
imp 4116 89
imp 4117 89
imp 259 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
+ 1286 2090
= 169 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 1631
all 4132
all 4133
s 3863
* 4135 5
s 4136
= 305 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 112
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
imp 259 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
* 435 389
* 3505 260
= 4164 1
* 112 2703
* 127 975
= 4167 3430
subst 3384 5 2703 1699 3392
refl 4166
law 4170
subst 4168 2703 5 4169 4171
* 1 935
= 1 4167
= 4167 1
* 1080 389
* 338 1
* 5 3430
= 4177 4178
spec 86 1 1699
spec 85 112 4180
spec 4179 389 4181
= 4164 4050
= 3430 3348
spec 66 112 1699
spec 4184 1 4185
refl 4163
law 4187
subst 4183 435 1080 4186 4188
= 1 4164
* 3505 1
* 127 59
= 4191 4192
* 389 5
* 4194 1
* 389 59
= 4195 4196
all 4197
spec 86 112 1699
spec 4198 1 4199
spec 4193 389 4200
subst 4190 4163 4166 4201 4188
subst 4175 4163 4176 4189 4202
subst 4175 4176 4173 4182 4203
subst 4174 4166 4173 4204 4171
subst 4165 4176 4173 4182 4189
subst 4165 4173 4166 4205 4206
subst 4165 4166 148 4172 4207
imp 676 1631
all 4209
all 4210
* 3478 862
s 4212
+ 4213 1
= 4214 3573
imp 4215 89
all 4216
imp 4217 89
+ 3578 4212
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4211 4227
imp 4228 89
imp 4229 89
imp 259 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
s 133
+ 127 168
+ 389 112
s 4241
= 4242 1
+ 17 127
+ 51 4244
+ 389 304
= 1 4246
= 4246 1
+ 51 17
+ 127 4249
+ 51 112
+ 389 4251
= 4252 1
+ 51 133
+ 51 4241
= 4255 233
+ 1 389
= 1277 4257
spec 15 127 1699
spec 4258 17 4259
refl 4254
law 4261
subst 4256 133 4244 4260 4262
+ 389 233
+ 51 1277
= 4264 4265
+ 260 8
+ 5 1605
= 4267 4268
all 4269
spec 34 127 1699
spec 4270 51 4271
spec 4266 17 4272
subst 4253 4254 4245 4263 4273
= 4246 1277
= 304 1
+ 17 51
+ 1 112
= 113 4278
spec 15 17 1699
spec 4279 51 4280
+ 112 51
= 1 4282
= 4282 1
s 4023
s 4024
= 4286 193
refl 4285
law 4288
subst 4287 4023 17 4027 4289
addS 17 0
law 4291
subst 4284 4285 168 4290 4292
refl 4277
law 4294
subst 4283 4277 168 4293 4295
subst 4276 4277 4249 4281 4296
refl 4240
law 4298
subst 4275 168 4249 4297 4299
subst 4248 4250 4245 4274 4300
subst 4247 4240 4245 4301 4299
+ 4244 51
+ 112 389
+ 4304 51
= 4305 1
+ 51 127
+ 17 4307
+ 112 233
+ 51 113
= 4309 4310
+ 127 8
+ 5 128
= 4312 4313
all 4314
spec 34 17 1699
spec 4315 51 4316
spec 4311 127 4317
+ 127 51
+ 17 4319
+ 389 51
+ 112 4321
= 4322 113
spec 4258 51 4259
refl 4320
law 4325
subst 4323 4319 4307 4324 4326
+ 4304 1
+ 112 1277
= 4328 4329
+ 127 5
+ 4331 1
= 4332 4312
all 4333
spec 23 17 1699
spec 4334 127 4335
spec 4330 51 4336
subst 4306 4320 4308 4327 4337
subst 4306 4308 4245 4318 4338
s 4244
= 1 4305
+ 4244 0
s 4342
+ 4304 0
s 4344
= 4345 193
add0 4244
law 4347
refl 4343
law 4349
subst 4346 4342 4244 4348 4350
addS 4244 0
law 4352
subst 4306 4343 4340 4351 4353
refl 4303
law 4355
subst 4341 4303 4340 4354 4356
= 4242 193
refl 4239
law 4359
subst 4358 133 4244 4260 4360
subst 4243 4340 4303 4357 4361
subst 4243 4303 4245 4339 4362
subst 4243 4245 4240 4302 4363
+ 862 683
= 169 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 1302
all 4370
all 4371
+ 683 389
s 4373
* 4374 5
s 4375
= 3453 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 3451
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
imp 4389 89
imp 4372 4390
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
+ 1286 280
= 169 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 1631
all 4407
all 4408
s 1152
* 4410 5
s 4411
= 305 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 112
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
imp 4425 89
imp 4409 4426
imp 4427 89
imp 4428 89
imp 259 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
s 4402
= 169 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 1631
all 4443
all 4444
s 4410
* 4446 5
s 4447
= 2981 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 2979
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4445 4462
imp 4463 89
imp 4464 89
imp 259 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4437 4473
spec 3038 133 3039
spec 4474 435 4475
= 3609 4412
imp 4477 89
all 4478
imp 4479 89
+ 4417 3607
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 4409 4489
imp 4490 89
imp 4491 89
imp 259 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 1900 4500
spec 4501 1 1699
mp 1559 4502 1699
mp 4401 4476 4503
subst 4238 4239 4240 4364 4504
subst 4162 4163 148 4208 4505
intro 4506
mp 3371 1699 1699
intro 4508
intro 4509
mp 3373 1699 4510
intro 4511
dne 4512
mp 3371 4507 4513
intro 4514
mp 1559 1699 1699
intro 4516
intro 4517
mp 3373 1699 4518
intro 4519
dne 4520
mp 1559 4515 4521
intro 4522
mp 3374 4523 1699
mp 4126 1699 4524
intro 4525
gen 4526
mp 3376 4086 4527
intro 4528
dne 4529
intro 4530
gen 4531
intro 4532
gen 4533
mp 3903 4035 4534
intro 4535
gen 4536
gen 4537
gen 4538
mp 1198 3862 4539
intro 4540
= 722 3311
imp 4542 89
all 4543
imp 4544 89
+ 3316 127
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 4553 89
imp 3308 4554
imp 4555 89
imp 4556 89
imp 259 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 3336 104
imp 4565 4566
all 4567
all 4568
imp 1119 4569
all 4570
= 722 246
imp 4572 89
all 4573
imp 4574 89
+ 251 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 1479 4584
imp 4585 89
imp 4586 89
imp 259 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 1490 104
imp 4595 4596
all 4597
all 4598
ind 1119
imp 1530 1018
spec 1020 17 1699
spec 4601 1 4602
mp 1490 4603 1699
subst 2458 1 51 4604 2529
spec 4601 5 4602
mp 4595 4606 1699
subst 1812 51 1 4605 4607
intro 4608
intro 4609
gen 4610
gen 4611
mp 4599 4600 4612
= 17 3348
imp 4614 89
imp 3347 4615
imp 4616 89
imp 4617 89
all 4618
imp 2722 1137
all 4620
all 4621
= 305 2731
imp 4623 89
all 4624
imp 4625 89
+ 2736 112
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
imp 4622 4635
imp 4636 89
imp 4637 89
imp 259 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 3112 1991
imp 4647 89
imp 4648 89
imp 259 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 3372
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4646 4662
imp 931 1302
all 4664
all 4665
imp 4666 1034
imp 4667 89
imp 4668 89
imp 259 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 1645 4052
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4677 4682
all 4683
spec 1090 112 1699
spec 4684 17 4685
spec 4663 5 4686
mp 4565 4687 1699
= 17 2703
imp 4689 89
imp 4657 4690
imp 4691 89
imp 4692 89
all 4693
= 722 2731
imp 4695 89
all 4696
imp 4697 89
+ 2736 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 4706 89
imp 4622 4707
imp 4708 89
imp 4709 89
imp 259 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 2765 1302
all 4719
all 4720
= 305 2774
imp 4722 89
all 4723
imp 4724 89
+ 2779 112
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 4721 4734
imp 4735 89
imp 4736 89
imp 259 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 3146 2352
imp 4746 89
imp 4747 89
imp 259 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 4052
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4745 4761
spec 4082 112 4083
spec 4762 5 4763
mp 4718 4764 1699
= 112 17
= 127 1
* 17 260
= 4768 1
= 1 112
mp 4689 1699 1699
intro 4771
intro 4772
mp 4691 1699 4773
intro 4774
dne 4775
refl 17
law 4777
subst 4770 17 2703 4776 4778
= 4768 4050
= 722 1977
imp 4781 89
all 4782
imp 4783 89
+ 1982 127
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 89
imp 3112 4793
imp 4794 89
imp 4795 89
imp 259 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
= 1334 2338
imp 4805 89
all 4806
imp 4807 89
+ 2343 389
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4808 4814
imp 4815 89
imp 4816 89
imp 3146 4817
imp 4818 89
imp 4819 89
imp 259 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4756 1812
imp 4828 4829
imp 3716 104
imp 3212 4831
all 4832
spec 4833 5 1699
spec 4830 1 4834
= 112 390
imp 4836 89
imp 4804 4837
mp 4804 1699 1699
intro 4839
intro 4840
mp 4838 1699 4841
intro 4842
dne 4843
mp 4804 4835 4844
mp 4657 1699 1699
intro 4846
intro 4847
mp 4691 1699 4848
intro 4849
dne 4850
mp 4657 4845 4851
refl 390
law 4853
subst 4780 5 1 4852 4854
subst 4769 2703 17 4779 4855
mp 4836 1699 1699
intro 4857
intro 4858
mp 4838 1699 4859
intro 4860
dne 4861
subst 4767 390 17 4856 4862
mp 4766 1699 4863
intro 4864
gen 4865
mp 4694 4765 4866
intro 4867
dne 4868
mp 37 1699 4869
intro 4870
gen 4871
mp 4619 4688 4872
intro 4873
dne 4874
intro 4875
intro 4876
gen 4877
gen 4878
intro 4879
gen 4880
mp 4571 4613 4881
gen 4882
mp 1121 4541 4883
intro 4884
imp 4619 89
= 112 2703
imp 4887 89
imp 4657 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
* 723 17
s 4894
= 7 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 5
= 112 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
imp 4908 89
all 4909
= 389 272
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 270 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
all 4920
spec 505 5 1699
spec 4921 1 4922
spec 503 112 4923
= 127 4050
imp 4925 89
imp 4756 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
spec 4929 1 1699
= 127 252
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 250 4937
imp 4938 89
= 260 272
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 270 4944
imp 4945 89
= 260 1129
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 1128 4951
imp 4952 89
imp 4946 4953
imp 1202 4954
all 4955
all 4956
= 169 1207
imp 4958 89
all 4959
imp 4960 89
+ 1212 17
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4957 4970
imp 4971 89
imp 4972 89
imp 4939 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
spec 4655 17 1699
s 1772
= 228 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 51
= 112 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
* 284 127
s 4994
= 283 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 281
= 389 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
imp 886 5008
imp 1049 5009
all 5010
all 5011
imp 5012 4909
imp 5013 89
imp 5014 89
imp 4993 5015
imp 5016 89
spec 4976 5 1699
mp 4993 1699 1699
= 305 2090
imp 5020 89
all 5021
imp 5022 89
= 7 549
imp 5024 89
all 5025
imp 5026 89
* 1 549
+ 5028 5
= 260 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
s 304
* 5037 389
s 5038
= 1124 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 1122
= 260 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5036 5052
imp 5023 5053
* 284 260
s 5055
= 1289 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 1287
= 683 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 692 5069
imp 2765 5070
all 5071
spec 5072 5 1699
spec 5054 1 5073
= 1943 1975
imp 5075 89
all 5076
imp 5077 89
= 305 280
imp 5079 89
all 5080
imp 5081 89
= 2047 5
imp 5083 89
all 5084
imp 5085 89
imp 5086 2281
imp 5082 5087
imp 108 1363
imp 2032 5089
all 5090
spec 125 6 1699
spec 5091 260 5092
spec 5088 927 5093
mp 1049 5094 1699
spec 102 260 1699
mp 5078 5095 5096
mp 3305 5074 5097
mp 886 5098 1699
intro 5099
intro 5100
gen 5101
gen 5102
mp 5012 1699 5103
mp 4908 5104 1699
intro 5105
mp 5014 5019 5106
intro 5107
mp 5017 5018 5108
intro 5109
mp 4978 4979 5110
intro 5111
mp 4657 1699 5112
* 3309 17
s 5114
= 977 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 975
= 112 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
= 722 5115
imp 5129 89
all 5130
imp 5131 89
+ 5120 127
= 112 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
* 2729 112
s 5141
= 1334 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 389
= 127 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
= 7 5142
imp 5156 89
all 5157
imp 5158 89
+ 5147 5
= 127 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 4767
imp 5155 5168
* 2772 127
s 5170
= 169 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 17
= 389 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
= 7 5171
imp 5185 89
all 5186
imp 5187 89
+ 5176 5
= 389 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 104
imp 5184 5197
all 5198
= 169 549
imp 5200 89
all 5201
imp 5202 89
+ 5028 17
= 260 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5036 104
imp 5211 5212
all 5213
all 5214
= 683 627
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 625 5220
imp 5221 89
= 683 776
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 775 5227
imp 5228 89
imp 5229 104
imp 5222 5230
all 5231
all 5232
all 5233
spec 789 17 1699
spec 5234 5 5235
spec 5215 306 5236
spec 5199 112 5237
spec 5169 2703 5238
mp 5140 5239 1699
= 1334 723
imp 5241 89
all 5242
imp 5243 89
= 1869 927
imp 5245 89
all 5246
imp 5247 89
* 927 112
s 5249
= 7 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 5
= 127 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
= 899 5142
imp 5264 89
all 5265
imp 5266 89
+ 5147 897
= 127 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
imp 5263 5275
imp 5248 5276
imp 3305 5009
all 5278
spec 5279 127 1699
spec 5277 1 5280
spec 92 306 1699
mp 5244 5281 5282
mp 4908 5283 1699
mp 5128 5240 5284
mp 4887 5113 5285
intro 5286
mp 4890 4932 5287
intro 5288
mp 4931 1699 5289
intro 5290
gen 5291
mp 4910 4924 5292
intro 5293
dne 5294
intro 5295
mp 1033 1699 1699
intro 5297
intro 5298
mp 1035 1699 5299
intro 5300
dne 5301
mp 1033 5296 5302
intro 5303
mp 934 1699 1699
intro 5305
intro 5306
mp 1035 1699 5307
intro 5308
dne 5309
mp 934 5304 5310
intro 5311
mp 1036 1699 1699
intro 5313
intro 5314
mp 1038 1699 5315
intro 5316
dne 5317
mp 1036 5312 5318
intro 5319
mp 259 1699 1699
intro 5321
intro 5322
mp 1038 1699 5323
intro 5324
dne 5325
mp 259 5320 5326
intro 5327
mp 1039 5328 1699
mp 4893 1699 5329
intro 5330
gen 5331
mp 1041 1699 5332
intro 5333
dne 5334
mp 4886 1699 5335
intro 5336
gen 5337
mp 1044 1699 5338
intro 5339
dne 5340
intro 5341
gen 5342
gen 5343
gen 5344
mp 1091 4885 5345
intro 5346
= 5 51
= 17 51
= 722 4980
imp 5350 89
all 5351
imp 5352 89
+ 4985 127
= 112 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
= 7 4980
imp 5362 89
all 5363
imp 5364 89
+ 4985 5
= 112 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
= 112 1
imp 5373 5374
imp 5361 5375
* 51 112
s 5377
= 169 5378
imp 5379 89
all 5380
imp 5381 89
* 1 5378
+ 5383 17
= 127 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
= 7 5378
imp 5392 89
all 5393
imp 5394 89
+ 5383 5
= 127 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 104
imp 5391 5404
all 5405
= 260 627
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 625 5411
imp 5412 89
= 260 776
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 775 5418
imp 5419 89
imp 5420 104
imp 5413 5421
all 5422
all 5423
all 5424
spec 789 5 1699
spec 5425 1 5426
spec 787 0 5427
spec 5406 17 5428
spec 5376 51 5429
mp 1005 5430 1699
mp 259 5431 1699
intro 5432
mp 1005 1699 1699
intro 5434
intro 5435
mp 1007 1699 5436
intro 5437
dne 5438
mp 1005 5433 5439
intro 5440
mp 993 1699 1699
intro 5442
intro 5443
mp 1007 1699 5444
intro 5445
dne 5446
mp 993 5441 5447
intro 5448
mp 1008 1699 1699
intro 5450
intro 5451
mp 1010 1699 5452
intro 5453
dne 5454
mp 1008 5449 5455
intro 5456
mp 1010 1699 5323
intro 5458
dne 5459
mp 259 5457 5460
intro 5461
mp 1011 5462 1699
mp 5349 1699 5463
intro 5464
gen 5465
mp 1013 1699 5466
intro 5467
dne 5468
mp 5348 1699 5469
intro 5470
gen 5471
mp 1016 1699 5472
intro 5473
dne 5474
intro 5475
gen 5476
gen 5477
mp 1021 5347 5478
intro 5479
imp 1045 89
all 5481
imp 5482 89
imp 972 5483
all 5484
imp 1017 89
all 5486
imp 5487 89
ind 972
spec 5486 51 1699
spec 420 1 1699
mp 420 5490 5491
intro 5492
mp 5488 5489 5493
imp 3336 89
all 5495
imp 5496 89
* 1 17
spec 5495 5498 1699
* 112 260
s 5500
+ 5501 1
= 5502 3311
imp 5503 89
all 5504
imp 5505 89
+ 3316 5500
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 3308 5515
imp 5516 89
imp 5517 89
imp 259 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 1079 5526
* 112 683
s 5528
+ 5529 1
= 5530 940
imp 5531 89
all 5532
imp 5533 89
+ 945 5528
= 17 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5534 5540
imp 5541 89
imp 5542 89
imp 3359 5543
imp 5544 89
imp 5545 89
imp 259 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 1151 5554
all 5555
spec 968 17 1699
spec 5556 5 5557
spec 5527 1 5558
mp 926 5559 1699
mp 965 5499 5560
intro 5561
mp 5497 1699 5562
intro 5563
gen 5564
mp 971 1699 5565
intro 5566
dne 5567
intro 5568
gen 5569
mp 5485 5494 5570
gen 5571
mp 974 5480 5572
intro 5573
* 127 260
s 5575
+ 5576 1
= 5577 3311
imp 5578 89
all 5579
imp 5580 89
+ 3316 5575
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 3308 5590
imp 5591 89
imp 5592 89
imp 259 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
* 389 683
s 5602
+ 5603 1
= 5604 2731
imp 5605 89
all 5606
imp 5607 89
+ 2736 5602
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 89
imp 4622 5617
imp 5618 89
imp 5619 89
imp 259 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 7 546
imp 5629 89
all 5630
imp 5631 89
* 1 546
+ 5633 5
= 260 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
imp 5641 279
imp 2722 5642
all 5643
all 5644
imp 5645 89
imp 5616 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 692 279
imp 2765 5654
all 5655
all 5656
imp 5657 89
imp 4733 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
* 17 127
= 862 831
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 829 5672
imp 5673 89
imp 5674 279
imp 264 5675
all 5676
all 5677
imp 5678 89
imp 321 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
all 5687
all 5688
spec 854 5 1699
spec 5689 1 5690
spec 852 304 5691
spec 5666 5667 5692
* 260 280
s 5694
+ 5695 1
= 5696 2774
imp 5697 89
all 5698
imp 5699 89
+ 2779 5694
= 17 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5700 5706
imp 5707 89
imp 5708 89
imp 4721 5709
imp 5710 89
imp 5711 89
imp 259 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 2816 1631
all 5721
all 5722
* 683 862
s 5724
+ 5725 1
= 5726 2822
imp 5727 89
all 5728
imp 5729 89
+ 2827 5724
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 89
imp 5723 5739
imp 5740 89
imp 5741 89
imp 259 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
= 112 252
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 250 5755
imp 5756 89
= 389 1294
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 1293 5762
imp 5763 89
imp 4917 5764
imp 2765 5765
all 5766
all 5767
= 112 5701
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5700 5773
imp 5774 89
imp 5775 89
imp 5768 5776
imp 5777 89
imp 5778 89
imp 5757 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
spec 5748 5 1699
spec 5782 1 1699
= 228 5378
imp 5787 89
all 5788
imp 5789 89
+ 5383 51
= 127 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
= 233 927
imp 5799 89
all 5800
imp 5801 89
= 233 1975
imp 5803 89
all 5804
imp 5805 89
* 51 127
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 389 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 5373
imp 5806 5822
spec 5644 0 1699
spec 5823 51 5824
spec 425 389 1699
mp 5802 5825 5826
mp 5798 5827 1699
mp 259 1699 5828
= 5 683
imp 5830 89
* 284 389
s 5832
= 1124 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 1122
= 260 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
+ 284 1
= 5847 2090
imp 5848 89
all 5849
imp 5850 89
+ 5037 1
= 5852 2761
imp 5853 89
all 5854
imp 5855 89
* 5037 260
s 5857
= 7 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 5
= 683 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
* 5037 127
s 5872
= 7 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 5
= 389 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5871 5886
imp 5856 5887
* 1 280
imp 838 5641
imp 2816 5890
all 5891
spec 5892 6 1699
spec 5888 5889 5893
= 5852 6
imp 5895 89
all 5896
imp 5897 89
imp 2281 5898
spec 175 6 1699
spec 5899 683 5900
mp 1202 5901 1699
mp 5851 5894 5902
= 305 862
imp 5904 89
all 5905
imp 5906 89
* 304 260
s 5908
= 7 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 5
= 683 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
= 1289 5858
imp 5923 89
all 5924
imp 5925 89
+ 5863 1287
= 683 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5922 5934
imp 5907 5935
* 284 683
s 5937
= 1618 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 1616
= 280 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
imp 838 5951
imp 2333 5952
all 5953
spec 5954 5 1699
spec 5936 1 5955
mp 1202 5956 1699
all 5892
imp 2865 872
all 5959
all 5960
= 305 2761
imp 5962 89
all 5963
imp 5964 89
imp 783 5922
imp 5965 5966
imp 5961 5967
s 1955
= 169 5969
imp 5970 89
all 5971
imp 5972 89
* 168 862
s 5974
= 7 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 5
= 1286 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
imp 5988 838
imp 5973 5989
all 5990
all 5991
imp 5641 838
imp 2816 5993
imp 5992 5994
all 5995
* 168 1286
s 5997
= 7 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 5
= 1615 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 871
imp 676 6012
all 6013
all 6014
imp 692 871
imp 879 6016
imp 6015 6017
all 6018
all 6019
* 168 1615
s 6021
= 7 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 5
= 1955 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
= 1286 685
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 682 6040
imp 6041 89
imp 6035 6042
imp 676 6043
all 6044
all 6045
= 280 802
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 800 6051
imp 6052 89
imp 6053 5988
imp 879 6054
imp 6046 6055
all 6056
all 6057
all 6058
* 168 1955
s 6060
= 7 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 5
= 2055 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6074 692
imp 676 6075
all 6076
all 6077
imp 886 6011
imp 879 6079
imp 6078 6080
all 6081
all 6082
all 6083
all 6084
= 2148 864
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 861 6090
imp 6091 89
imp 6092 692
imp 676 6093
all 6094
all 6095
= 1955 685
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 682 6101
imp 6102 89
imp 886 6103
imp 879 6104
imp 6096 6105
all 6106
all 6107
all 6108
all 6109
all 6110
spec 895 389 1699
spec 6111 127 6112
spec 6085 112 6113
spec 6059 17 6114
spec 6020 1975 6115
spec 5996 5 6116
spec 5968 1 6117
mp 5958 6118 1699
mp 2722 6119 1699
mp 279 6120 1699
mp 5641 5957 6121
mp 5846 5903 6122
intro 6123
= 25 280
imp 6125 89
all 6126
imp 6127 89
imp 1812 89
imp 6129 2281
imp 121 6130
spec 210 5 1699
spec 6131 683 6132
= 305 6
imp 6134 89
all 6135
imp 6136 89
imp 6137 121
spec 449 5 1699
spec 6138 683 6139
mp 2722 6140 1699
mp 6128 6133 6141
mp 5831 6142 1699
mp 1202 6124 6143
mp 1136 1699 6144
intro 6145
* 17 1286
s 6147
+ 6148 1
s 6
* 6150 127
s 6151
= 6149 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 6147
= 389 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
subst 3384 5 683 1699 3392
* 2869 127
s 6167
= 1289 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 1287
= 389 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
* 2090 112
s 6182
= 7 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 5
= 127 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
= 2007 6183
imp 6197 89
all 6198
imp 6199 89
+ 6188 683
= 127 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
* 2761 127
s 6209
= 2091 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 280
= 389 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
= 7 6210
imp 6224 89
all 6225
imp 6226 89
+ 6215 5
= 389 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
= 683 1
imp 6235 6236
imp 6223 6237
* 2812 389
s 6239
= 169 6240
imp 6241 89
all 6242
imp 6243 89
* 1 6240
+ 6245 17
= 260 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6244 6251
imp 6252 89
= 7 6240
imp 6254 89
all 6255
imp 6256 89
+ 6245 5
= 260 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6257 6263
imp 6264 89
imp 6265 104
imp 6253 6266
all 6267
= 169 5909
imp 6269 89
all 6270
imp 6271 89
+ 5914 17
= 683 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6272 6278
imp 6279 89
imp 5922 104
imp 6280 6281
all 6282
all 6283
= 280 627
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 625 6289
imp 6290 89
= 280 776
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 775 6296
imp 6297 89
imp 6298 104
imp 6291 6299
all 6300
all 6301
all 6302
spec 789 112 1699
spec 6303 17 6304
spec 6284 683 6305
spec 6268 260 6306
spec 6238 1 6307
* 2090 389
s 6309
= 2007 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 683
= 260 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
= 2091 2090
imp 6324 89
all 6325
imp 6326 89
+ 2761 1
= 6328 2761
imp 6329 89
all 6330
imp 6331 89
* 2761 260
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 683 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
imp 6347 6235
imp 6332 6348
spec 5892 683 1699
spec 6349 260 6350
spec 92 1975 1699
mp 6327 6351 6352
mp 6323 6353 1699
mp 6208 6308 6354
= 169 590
imp 6356 89
all 6357
imp 6358 89
* 1 590
+ 6360 17
= 389 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
subst 6368 5 683 1699 1699
mp 6196 6355 6369
subst 6181 260 1 6370 1699
subst 6165 683 5 6166 6371
mp 1136 1699 6372
intro 6373
mp 5831 6146 6374
intro 6375
dne 6376
intro 6377
intro 6378
gen 6379
gen 6380
mp 4622 1699 6381
mp 5616 6382 1699
intro 6383
mp 5619 5829 6384
intro 6385
mp 5622 5786 6386
intro 6387
mp 5784 5785 6388
intro 6389
intro 6390
mp 5645 1699 1699
intro 6392
intro 6393
mp 5647 1699 6394
intro 6395
dne 6396
mp 5645 6391 6397
intro 6398
mp 5616 1699 1699
intro 6400
intro 6401
mp 5647 1699 6402
intro 6403
dne 6404
mp 5616 6399 6405
intro 6406
mp 5648 6407 1699
mp 5750 1699 6408
intro 6409
gen 6410
mp 5650 1699 6411
intro 6412
dne 6413
mp 5720 1699 6414
intro 6415
gen 6416
mp 5653 5693 6417
intro 6418
dne 6419
intro 6420
mp 321 1699 1699
intro 6422
intro 6423
mp 916 1699 6424
intro 6425
dne 6426
mp 321 6421 6427
intro 6428
mp 915 1699 1699
intro 6430
intro 6431
mp 916 1699 6432
intro 6433
dne 6434
mp 915 6429 6435
intro 6436
mp 917 1699 1699
intro 6438
intro 6439
mp 919 1699 6440
intro 6441
dne 6442
mp 917 6437 6443
intro 6444
mp 919 1699 5323
intro 6446
dne 6447
mp 259 6445 6448
intro 6449
mp 920 6450 1699
mp 5628 1699 6451
intro 6452
gen 6453
mp 922 1699 6454
intro 6455
dne 6456
mp 5601 1699 6457
intro 6458
gen 6459
mp 925 1699 6460
intro 6461
dne 6462
intro 6463
gen 6464
gen 6465
gen 6466
mp 969 5574 6467
intro 6468
* 304 683
s 6470
= 7 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 5
= 280 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
imp 6484 89
all 6485
imp 871 89
all 6487
imp 6488 89
= 1286 272
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 270 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
all 6499
spec 505 260 1699
spec 6500 389 6501
spec 6489 5 6502
= 169 6471
imp 6504 89
all 6505
imp 6506 89
+ 6476 17
= 280 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
* 306 280
s 6516
= 7 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 5
= 862 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
* 306 260
s 6531
= 169 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 17
= 683 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
= 7 6532
imp 6546 89
all 6547
imp 6548 89
+ 6537 5
= 683 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 104
imp 6545 6558
* 723 683
s 6560
= 169 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 17
= 280 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
= 7 6561
imp 6575 89
all 6576
imp 6577 89
+ 6566 5
= 280 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 104
imp 6574 6587
all 6588
* 304 280
s 6590
= 169 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 17
= 862 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
= 7 6591
imp 6605 89
all 6606
imp 6607 89
+ 6596 5
= 862 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6608 6614
imp 6615 89
imp 6616 104
imp 6604 6617
all 6618
all 6619
= 1286 627
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 625 6625
imp 6626 89
= 1286 776
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 775 6632
imp 6633 89
imp 6634 104
imp 6627 6635
all 6636
all 6637
all 6638
spec 789 389 1699
spec 6639 127 6640
spec 6620 17 6641
spec 6589 1 6642
spec 6559 5 6643
= 722 389
imp 6645 89
all 6646
imp 6647 89
imp 6530 6557
imp 6648 6649
imp 264 5989
all 6651
spec 6652 17 1699
spec 6650 1 6653
mp 1929 6654 1699
mp 6484 6655 1699
mp 5036 6644 6656
mp 5211 6657 1699
subst 6530 1 5 6658 1699
mp 6515 1699 6659
intro 6660
gen 6661
mp 6486 6503 6662
intro 6663
dne 6664
intro 6665
intro 6666
intro 6667
gen 6668
gen 6669
gen 6670
gen 6671
gen 6672
gen 6673
gen 6674
mp 896 6469 6675
intro 6676
imp 533 454
imp 369 6678
all 6679
+ 389 17
+ 6681 1
= 6682 5
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
imp 6689 89
imp 369 6690
imp 6691 89
imp 6692 89
all 6693
+ 260 112
+ 6695 1
= 6696 5
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 457 6701
imp 6702 89
imp 6703 89
imp 369 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
spec 467 113 1699
spec 6709 5 6710
imp 871 279
imp 1049 6712
all 6713
all 6714
imp 6715 89
imp 1103 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 838 809
imp 264 6725
all 6726
all 6727
imp 6728 89
all 6729
imp 1333 454
imp 369 6731
all 6732
= 1605 5
imp 6734 89
all 6735
imp 6736 89
imp 871 809
imp 1049 6738
all 6739
all 6740
imp 6741 89
all 6742
imp 6743 89
imp 6737 6744
imp 6733 6745
imp 369 6746
= 1943 5
imp 6748 89
all 6749
imp 6750 89
imp 5988 809
imp 676 6752
all 6753
all 6754
imp 6755 89
all 6756
imp 6757 89
imp 6751 6758
imp 457 6759
imp 369 6760
all 6761
= 1615 685
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 682 6767
imp 6768 89
imp 6769 809
imp 676 6770
all 6771
all 6772
imp 6773 89
all 6774
imp 6775 89
imp 5086 6776
imp 457 6777
imp 369 6778
all 6779
all 6780
spec 822 127 1699
spec 6781 112 6782
spec 6762 17 6783
spec 6747 1 6784
mp 369 6785 1699
mp 6680 6786 1699
= 1277 6681
imp 6788 89
all 6789
imp 6790 89
= 1605 6695
imp 6792 89
all 6793
imp 6794 89
imp 6700 6737
imp 6795 6796
= 1943 17
imp 6798 89
all 6799
imp 6800 89
imp 108 6751
imp 6801 6802
all 6803
spec 125 127 1699
spec 6804 4331 6805
spec 6797 1 6806
= 4331 4331
spec 6789 5 1699
refl 4331
law 6810
mp 6808 6809 6811
intro 6812
mp 6791 6807 6813
mp 6686 6814 1699
mp 2445 6787 6815
= 1334 1207
imp 6817 89
all 6818
imp 6819 89
+ 1212 389
= 17 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 5988 279
imp 1202 6829
all 6830
all 6831
imp 6832 89
imp 6828 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
* 723 112
s 6842
= 722 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 127
= 5 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
= 127 5634
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 5632 6861
imp 6862 89
= 112 5634
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 5632 6868
imp 6869 89
imp 6863 6870
imp 1049 6871
all 6872
all 6873
imp 6874 89
imp 6856 6875
imp 6876 89
imp 6877 89
all 6878
imp 1333 581
imp 369 6880
all 6881
imp 1904 662
imp 369 6883
all 6884
* 927 127
s 6886
= 169 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 17
= 5 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
= 389 685
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 682 6905
imp 6906 89
imp 6907 699
imp 1202 6908
all 6909
all 6910
imp 6911 89
imp 6900 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 337 6917
imp 6885 6918
imp 658 6919
imp 337 537
imp 369 6921
all 6922
= 5 5204
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 5203 6928
imp 6929 89
= 260 831
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 829 6935
imp 6936 89
= 112 831
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 829 6942
imp 6943 89
imp 6937 6944
imp 676 6945
all 6946
all 6947
imp 6948 89
imp 6930 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 533 6954
imp 6923 6955
imp 529 6956
all 6957
spec 715 1 1699
spec 714 5 6959
spec 6958 112 6960
spec 6920 17 6961
mp 237 6962 1699
mp 6882 6963 1699
= 6696 17
imp 6965 89
all 6966
imp 6967 89
= 113 6695
imp 6969 89
all 6970
imp 6971 89
+ 683 127
= 128 6973
imp 6974 89
all 6975
imp 6976 89
+ 6973 1
= 6978 5
imp 6979 89
all 6980
imp 6981 89
imp 6982 794
imp 6977 6983
= 1277 17
imp 6985 89
all 6986
imp 6987 89
imp 108 2445
imp 6988 6989
all 6990
spec 125 17 1699
spec 6991 6681 6992
spec 6984 5 6993
+ 17 389
= 6995 6681
spec 6970 389 1699
spec 4279 389 4280
mp 6996 6997 6998
intro 6999
mp 6972 6994 7000
mp 6968 7001 1699
mp 117 6964 7002
= 1869 1977
imp 7004 89
all 7005
imp 7006 89
+ 1982 260
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 6011 279
imp 1954 7016
all 7017
all 7018
imp 7019 89
imp 7015 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
spec 7026 1 1699
imp 871 6870
imp 1049 7030
all 7031
all 7032
imp 7033 89
imp 6856 7034
imp 7035 89
spec 6836 17 1699
mp 6856 1699 1699
= 389 5915
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 5913 7043
imp 7044 89
= 127 5915
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 5913 7050
imp 7051 89
imp 7045 7052
imp 5082 7053
= 389 831
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 829 7059
imp 7060 89
imp 6937 7061
imp 1954 7062
all 7063
spec 7064 5 1699
spec 7054 1 7065
mp 1049 7066 1699
* 304 862
s 7068
= 7 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 5
= 1286 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 7045
imp 5082 7083
imp 6011 6937
imp 1954 7085
all 7086
spec 7087 5 1699
spec 7084 1 7088
mp 1049 7089 1699
mp 871 7090 1699
mp 6863 7067 7091
intro 7092
intro 7093
gen 7094
gen 7095
mp 7033 7038 7096
intro 7097
mp 7036 7037 7098
intro 7099
mp 6838 7029 7100
intro 7101
intro 7102
mp 6874 1699 1699
intro 7104
intro 7105
mp 6876 1699 7106
intro 7107
dne 7108
mp 6874 7103 7109
intro 7110
intro 7038
intro 7112
mp 6876 1699 7113
intro 7114
dne 7115
mp 6856 7111 7116
intro 7117
mp 6877 7118 1699
mp 7028 1699 7119
intro 7120
gen 7121
mp 6879 7003 7122
intro 7123
dne 7124
mp 6841 1699 7125
intro 7126
gen 7127
mp 6730 6816 7128
intro 7129
dne 7130
intro 7131
mp 6686 1699 1699
intro 7133
intro 7134
mp 6688 1699 7135
intro 7136
dne 7137
mp 6686 7132 7138
intro 7139
mp 6680 1699 1699
intro 7141
intro 7142
mp 6688 1699 7143
intro 7144
dne 7145
mp 6680 7140 7146
intro 7147
mp 6689 1699 1699
intro 7149
intro 7150
mp 6691 1699 7151
intro 7152
dne 7153
mp 6689 7148 7154
intro 7155
intro 1786
intro 7157
mp 6691 1699 7158
intro 7159
dne 7160
mp 369 7156 7161
intro 7162
mp 6692 7163 1699
mp 6724 1699 7164
intro 7165
gen 7166
mp 6694 6711 7167
intro 7168
dne 7169
gen 7170
gen 7171
gen 7172
gen 7173
mp 855 6677 7174
intro 7175
= 169 127
imp 7177 89
all 7178
imp 7179 89
imp 838 6870
imp 7180 7181
all 7182
all 7183
imp 7184 89
all 7185
imp 7186 89
imp 337 7187
all 7188
= 25 17
imp 7190 89
all 7191
imp 7192 89
spec 7188 5 1699
spec 92 5 1699
mp 7193 7194 7195
intro 7196
= 169 306
imp 7198 89
all 7199
imp 7200 89
imp 7201 7181
all 7202
all 7203
imp 7204 89
all 7205
imp 7206 89
imp 588 7207
imp 7188 7208
all 7209
= 2 17
imp 7211 89
all 7212
imp 7213 89
imp 388 810
all 7215
all 7216
imp 7217 89
all 7218
imp 7219 89
imp 7214 7220
ind 7188
= 0 272
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 270 7227
imp 7228 89
imp 5641 7229
imp 388 7230
all 7231
all 7232
spec 7218 0 1699
= 169 17
imp 7235 89
all 7236
imp 7237 89
spec 181 5 1699
= 305 0
imp 7240 89
all 7241
imp 7242 89
imp 97 2281
imp 7243 7244
spec 5091 0 5092
spec 7245 5 7246
mp 388 7247 1699
spec 97 5 1699
mp 7214 7248 7249
mp 7238 7239 7250
intro 7251
dne 7252
intro 7253
intro 7254
gen 7255
gen 7256
mp 7233 7234 7257
intro 7258
intro 7259
mp 7221 7222 7260
mp 337 1699 1699
= 169 723
imp 7263 89
all 7264
imp 7265 89
imp 871 699
imp 7266 7267
all 7268
all 7269
imp 7270 89
all 7271
imp 7272 89
imp 5922 89
all 7274
imp 838 89
all 7276
imp 7277 89
= 862 272
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 270 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
all 7288
spec 505 389 1699
spec 7289 127 7290
spec 7278 5 7291
imp 5988 6944
imp 931 7293
all 7294
all 7295
imp 7296 89
all 7297
imp 7298 89
* 306 389
s 7300
= 169 7301
imp 7302 89
all 7303
imp 7304 89
* 1 7301
+ 7306 17
= 5 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7305 7312
imp 7313 89
imp 7061 6944
imp 264 7315
all 7316
all 7317
imp 7318 89
imp 7314 7319
imp 7320 89
imp 7321 89
all 7322
= 59 260
imp 7324 89
all 7325
imp 7326 89
imp 1333 7327
imp 369 7328
all 7329
* 723 260
s 7331
= 169 7332
imp 7333 89
all 7334
imp 7335 89
* 1 7332
+ 7337 17
= 5 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
= 260 864
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 861 7350
imp 7351 89
= 112 864
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 861 7357
imp 7358 89
imp 7352 7359
imp 1049 7360
all 7361
all 7362
imp 7363 89
imp 7345 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 1333 7369
imp 7330 7370
imp 1263 7371
= 59 683
imp 7373 89
all 7374
imp 7375 89
imp 337 7376
imp 369 7377
all 7378
= 5 6508
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 6507 7384
imp 7385 89
= 683 5981
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 5979 7391
imp 7392 89
= 112 5981
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 5979 7398
imp 7399 89
imp 7393 7400
imp 676 7401
all 7402
all 7403
imp 7404 89
imp 7386 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 1904 7410
imp 7379 7411
imp 1942 7412
all 7413
= 280 685
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 682 7419
imp 7420 89
imp 7421 699
imp 676 7422
all 7423
all 7424
imp 7425 89
imp 672 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 337 7431
imp 665 7432
imp 658 7433
all 7434
all 7435
spec 715 5 1699
spec 7436 112 7437
spec 7414 17 7438
spec 7372 1 7439
mp 529 7440 1699
imp 2006 7327
imp 369 7442
spec 7443 1 1699
mp 369 7444 1699
= 128 260
imp 7446 89
all 7447
imp 7448 89
= 25 389
imp 7450 89
all 7451
imp 7452 89
imp 2445 108
imp 7453 7454
spec 125 1 1699
spec 124 112 7456
spec 7455 389 7457
mp 533 7458 1699
mp 7449 7459 1699
mp 1904 7445 7460
intro 7461
intro 7462
gen 7463
mp 540 7441 7464
= 1943 127
imp 7466 89
all 7467
imp 7468 89
imp 5086 108
imp 6128 7470
spec 124 260 7456
spec 7471 112 7472
* 306 683
s 7474
= 7 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 5
= 280 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
imp 7488 2089
= 8 862
imp 7490 89
all 7491
imp 7492 89
imp 871 7493
all 7494
= 8 1286
imp 7496 89
all 7497
imp 7498 89
imp 6496 7499
all 7500
all 7501
spec 720 260 1699
spec 7502 389 7503
spec 7495 17 7504
spec 7489 1 7505
mp 5922 7506 1699
mp 2006 7473 7507
mp 7469 7508 1699
mp 533 7465 7509
imp 6011 7359
imp 3305 7511
all 7512
all 7513
imp 7514 89
all 7515
imp 7516 89
spec 7515 1 1699
= 5 389
imp 7519 89
= 305 683
imp 7521 89
all 7522
imp 7523 89
= 260 6609
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 6608 7529
imp 7530 89
= 127 6609
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 6608 7536
imp 7537 89
imp 7531 7538
imp 7524 7539
= 389 5981
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 5979 7545
imp 7546 89
imp 7393 7547
imp 1202 7548
all 7549
spec 7550 5 1699
spec 7540 1 7551
mp 264 7552 1699
* 304 1286
s 7554
= 7 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 5
= 1615 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
imp 7568 7531
imp 7524 7569
imp 6035 7393
imp 1202 7571
all 7572
spec 7573 5 1699
spec 7570 1 7574
mp 264 7575 1699
mp 5988 7576 1699
mp 7061 7553 7577
intro 7578
= 25 260
imp 7580 89
all 7581
imp 7582 89
spec 6131 389 6132
spec 6138 389 6139
mp 931 7585 1699
mp 7583 7584 7586
mp 7520 7587 1699
mp 264 7579 7588
mp 6944 1699 7589
intro 7590
* 6 280
s 7592
= 169 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 17
= 127 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
subst 3384 5 389 1699 3392
* 927 862
s 7608
= 7 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 5
= 1286 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
* 1975 280
s 7623
= 7 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 5
= 127 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
= 722 7609
imp 7638 89
all 7639
imp 7640 89
+ 7614 127
= 1286 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
* 1975 1286
s 7650
= 1334 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 389
= 1615 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
= 7 7651
imp 7665 89
all 7666
imp 7667 89
+ 7656 5
= 1615 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
imp 7676 4767
imp 7664 7677
* 2090 1615
s 7679
= 169 7680
imp 7681 89
all 7682
imp 7683 89
* 1 7680
+ 7685 17
= 1955 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
= 7 7680
imp 7694 89
all 7695
imp 7696 89
+ 7685 5
= 1955 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
imp 7705 104
imp 7693 7706
all 7707
* 304 1955
s 7709
= 169 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 2055 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 7 7710
imp 7724 89
all 7725
imp 7726 89
+ 7715 5
= 2055 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 104
imp 7723 7736
all 7737
all 7738
= 2148 627
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 625 7744
imp 7745 89
= 2148 776
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 775 7751
imp 7752 89
imp 7753 104
imp 7746 7754
all 7755
all 7756
all 7757
spec 789 862 1699
spec 7758 280 7759
spec 7739 389 7760
spec 7708 112 7761
spec 7678 1 7762
mp 7649 7763 1699
mp 7622 7764 1699
subst 7637 112 1 7765 1699
intro 7766
* 6 1286
s 7768
= 169 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 17
= 1615 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
= 1 260
refl 389
law 7784
subst 7783 389 5 7607 7785
subst 7782 5 389 7786 1699
mp 7622 7767 7787
subst 7606 389 5 7607 7788
mp 6944 1699 7789
intro 7790
mp 7520 7591 7791
intro 7792
dne 7793
intro 7794
intro 7795
gen 7796
gen 7797
mp 7296 7518 7798
intro 7799
intro 7800
mp 7318 1699 1699
intro 7802
intro 7803
mp 7320 1699 7804
intro 7805
dne 7806
mp 7318 7801 7807
intro 7808
mp 7314 1699 1699
intro 7810
intro 7811
mp 7320 1699 7812
intro 7813
dne 7814
mp 7314 7809 7815
intro 7816
mp 7321 7817 1699
mp 7517 1699 7818
intro 7819
gen 7820
mp 7323 7510 7821
intro 7822
dne 7823
mp 7299 1699 7824
intro 7825
gen 7826
mp 7275 7292 7827
intro 7828
dne 7829
mp 7273 1699 7830
intro 7831
gen 7832
mp 7186 7262 7833
intro 7834
dne 7835
intro 7836
= 25 168
imp 7838 89
all 7839
imp 7840 89
imp 186 108
imp 7841 7842
spec 124 193 7456
spec 7843 17 7844
spec 102 1 1699
mp 102 7845 7846
mp 588 7847 1699
mp 337 7837 7848
intro 7849
intro 7850
gen 7851
mp 7210 7261 7852
mp 7189 7197 7853
intro 7854
intro 7855
intro 7856
gen 7857
gen 7858
gen 7859
gen 7860
mp 823 7176 7861
intro 7862
+ 635 5
= 7864 389
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 775 7869
imp 7870 89
+ 635 17
= 7872 389
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 625 7877
imp 7878 89
= 305 7301
imp 7880 89
all 7881
imp 7882 89
* 7301 1
+ 7884 112
= 7885 260
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
= 7 7301
imp 7893 89
all 7894
imp 7895 89
+ 7884 5
= 7897 260
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
imp 7904 1812
imp 7892 7905
* 7332 1
+ 7907 17
= 7908 683
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7336 7913
imp 7914 89
= 7 7332
imp 7916 89
all 7917
imp 7918 89
+ 7907 5
= 7920 683
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 104
imp 7915 7928
all 7929
= 746 280
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 745 7935
imp 7936 89
= 474 280
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 472 7942
imp 7943 89
imp 7944 104
imp 7937 7945
all 7946
all 7947
spec 765 127 1699
spec 7948 265 7949
spec 7930 5 7950
spec 7906 1 7951
+ 7306 5
= 260 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7896 7958
imp 7959 89
imp 7960 7904
* 678 1
+ 7962 5
= 7963 683
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 682 7968
imp 7969 89
imp 692 7970
all 7971
= 280 272
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 270 7977
imp 7978 89
= 488 280
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 270 7984
imp 7985 89
imp 7979 7986
all 7987
all 7988
spec 770 127 1699
spec 7989 112 7990
spec 7972 17 7991
spec 7961 5 7992
mp 634 7993 1699
mp 7879 7952 7994
spec 7961 1 7992
mp 783 7996 1699
mp 7871 7995 7997
intro 7998
intro 7999
gen 8000
gen 8001
gen 8002
gen 8003
gen 8004
mp 790 7863 8005
intro 8006
mp 270 1699 1699
intro 8008
intro 8009
mp 278 1699 8010
intro 8011
dne 8012
mp 270 1699 8013
mp 276 1699 1699
intro 8015
intro 8016
mp 278 1699 8017
intro 8018
dne 8019
spec 7874 1 1699
* 593 5
+ 8022 17
= 8023 1
= 1 389
refl 127
law 8026
subst 8025 127 272 1699 8027
= 8023 42
= 635 626
spec 66 266 1699
spec 8030 1 8031
refl 488
law 8033
subst 8029 487 271 8032 8034
subst 8024 272 127 8028 8035
mp 489 8021 8036
intro 8037
mp 7876 1699 8038
intro 8039
gen 8040
mp 275 8020 8041
intro 8042
dne 8043
mp 492 8014 8044
intro 8045
intro 8046
gen 8047
gen 8048
gen 8049
gen 8050
mp 771 8007 8051
intro 8052
imp 732 89
all 8054
+ 307 17
= 728 8056
+ 1 127
= 8058 4278
= 127 112
imp 8059 8060
= 4257 13
= 389 5
imp 8062 8063
all 8064
spec 46 112 1699
spec 8065 17 8066
spec 8061 307 8067
+ 4894 127
= 8069 1
= 260 1
* 723 1
+ 8072 112
+ 4894 112
= 8073 8074
= 305 723
imp 8076 89
all 8077
imp 8078 89
= 722 927
imp 8080 89
all 8081
imp 8082 89
+ 1053 112
= 8084 260
+ 8072 127
= 8086 260
imp 8087 204
imp 8085 8088
imp 8083 8089
= 1334 1975
imp 8091 89
all 8092
imp 8093 89
+ 1206 127
= 8095 683
* 927 1
+ 8097 389
= 8098 683
imp 8099 204
imp 8096 8100
imp 8094 8101
all 8102
= 1869 2090
imp 8104 89
all 8105
imp 8106 89
+ 1976 389
= 8108 280
* 1975 1
+ 8110 17
= 8111 280
imp 8112 204
imp 8109 8113
imp 8107 8114
all 8115
all 8116
= 722 2761
imp 8118 89
all 8119
imp 8120 89
+ 2337 112
= 8122 862
* 2090 1
+ 8124 17
= 8125 862
imp 8126 204
imp 8123 8127
imp 8121 8128
all 8129
all 8130
all 8131
= 728 1286
= 731 1286
imp 8134 204
imp 8133 8135
imp 727 8136
all 8137
all 8138
all 8139
all 8140
spec 740 389 1699
spec 8141 127 8142
spec 8132 17 8143
spec 8117 112 8144
spec 8103 1 8145
spec 8090 5 8146
mp 8079 8147 1699
mp 732 8148 1699
mp 729 8149 1699
mp 108 1816 8150
= 1334 927
imp 8152 89
all 8153
imp 8154 89
= 8069 260
= 8073 260
imp 8157 337
imp 8156 8158
imp 8155 8159
= 1869 1975
imp 8161 89
all 8162
imp 8163 89
+ 1206 389
= 8165 683
+ 8097 127
= 8167 683
imp 8168 204
imp 8166 8169
imp 8164 8170
all 8171
= 2007 2090
imp 8173 89
all 8174
imp 8175 89
+ 1976 260
= 8177 280
imp 8178 8113
imp 8176 8179
all 8180
all 8181
spec 8132 112 8143
spec 8182 17 8183
spec 8172 5 8184
spec 8160 1 8185
mp 727 8186 1699
mp 729 8187 1699
mp 732 8188 1699
mp 204 8151 8189
subst 3384 5 1 8190 3392
subst 2458 1 5 8191 2529
refl 8056
law 8193
subst 8075 5 1 8192 8194
= 1 8084
refl 731
law 8197
subst 8196 731 389 1699 8198
subst 8071 731 8056 8195 8199
subst 8070 389 8056 8200 1699
mp 8057 8068 8201
mp 4766 1699 8202
intro 8203
gen 8204
mp 8055 1699 8205
intro 8206
dne 8207
mp 37 1699 8208
intro 8209
gen 8210
mp 749 1699 8211
intro 8212
dne 8213
intro 8214
mp 757 1699 1699
intro 8216
intro 8217
mp 759 1699 8218
intro 8219
dne 8220
mp 757 8215 8221
intro 8222
mp 472 1699 1699
intro 8224
intro 8225
mp 759 1699 8226
intro 8227
dne 8228
mp 472 8223 8229
intro 8230
mp 760 8231 1699
intro 8232
mp 750 1699 1699
intro 8234
intro 8235
mp 752 1699 8236
intro 8237
dne 8238
mp 750 8233 8239
intro 8240
mp 745 1699 1699
intro 8242
intro 8243
mp 752 1699 8244
intro 8245
dne 8246
mp 745 8241 8247
intro 8248
mp 753 8249 1699
intro 8250
intro 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 766 8053 8256
intro 8257
s 8069
+ 8259 1
= 8260 8069
imp 8261 89
all 8262
imp 8263 89
spec 181 728 1699
+ 8084 1
= 8266 8069
imp 8267 89
all 8268
imp 8269 89
= 8260 8084
imp 8271 89
all 8272
imp 8273 89
+ 5249 389
s 8275
+ 8276 1
* 927 17
+ 8278 127
= 8277 8279
imp 8280 89
all 8281
imp 8282 89
+ 8279 1
= 8284 5
imp 8285 89
all 8286
imp 8287 89
= 8277 5
imp 8289 89
all 8290
imp 8291 89
imp 8288 8292
imp 8283 8293
* 1975 127
+ 8295 260
s 8296
+ 8297 1
= 8298 17
imp 8299 89
all 8300
imp 8301 89
= 8298 5
imp 8303 89
all 8304
imp 8305 89
imp 108 8306
imp 8302 8307
all 8308
s 728
spec 125 8310 1699
spec 8309 731 8311
spec 8294 728 8312
+ 4894 723
+ 8314 1
= 8315 8084
imp 8316 89
all 8317
imp 8318 89
= 8260 8314
imp 8320 89
all 8321
imp 8322 89
+ 5249 927
= 8277 8324
imp 8325 89
all 8326
imp 8327 89
+ 8324 1
= 8329 5
imp 8330 89
all 8331
imp 8332 89
imp 8333 8292
imp 8328 8334
+ 307 306
spec 8309 8336 8311
spec 8335 731 8337
+ 4894 306
+ 8339 1
= 8340 8314
imp 8341 89
all 8342
imp 8343 89
= 8260 8339
imp 8345 89
all 8346
imp 8347 89
+ 5249 723
= 8277 8349
imp 8350 89
all 8351
imp 8352 89
+ 8349 1
= 8354 5
imp 8355 89
all 8356
imp 8357 89
imp 8358 8292
imp 8353 8359
+ 307 304
spec 8309 8361 8311
spec 8360 8336 8362
= 8310 8361
= 8259 1
imp 8365 8292
spec 110 8310 1699
spec 8366 8361 8367
= 1 8339
addS 307 112
law 8370
refl 8361
law 8372
subst 8369 8361 8310 8371 8373
mp 8364 8368 8374
mp 8348 8363 8375
+ 4894 1
= 8377 4894
imp 8378 89
all 8379
imp 8380 89
+ 5249 1
= 8382 5249
imp 8383 89
all 8384
imp 8385 89
+ 5249 5
= 8354 8387
imp 8388 89
all 8389
imp 8390 89
imp 1866 8391
imp 8386 8392
+ 8295 1
= 8394 8295
imp 8395 89
all 8396
imp 8397 89
+ 8295 17
+ 8399 1
+ 8295 5
= 8400 8401
imp 8402 89
all 8403
imp 8404 89
imp 108 8405
imp 8398 8406
all 8407
+ 6309 1
= 8409 112
imp 8410 89
all 8411
imp 8412 89
+ 6309 17
+ 8414 1
= 8415 135
imp 8416 89
all 8417
imp 8418 89
imp 108 8419
imp 8413 8420
all 8421
all 8422
spec 144 307 1699
spec 8423 307 8424
spec 8408 304 8425
spec 8393 306 8426
spec 92 307 1699
mp 8381 8427 8428
mp 727 8429 1699
mp 8344 8376 8430
mp 8323 8338 8431
+ 1053 1
= 8433 8084
imp 8434 89
all 8435
imp 8436 89
= 8315 1053
imp 8438 89
all 8439
imp 8440 89
= 8329 8278
imp 8442 89
all 8443
imp 8444 89
+ 8278 1
= 8446 5
imp 8447 89
all 8448
imp 8449 89
imp 8450 8333
imp 8445 8451
+ 8295 1975
+ 8453 1
= 8454 17
imp 8455 89
all 8456
imp 8457 89
= 8454 5
imp 8459 89
all 8460
imp 8461 89
imp 108 8462
imp 8458 8463
all 8464
spec 125 8336 1699
spec 8465 730 8466
spec 8452 731 8467
* 723 168
+ 8469 1
= 8470 1053
imp 8471 89
all 8472
imp 8473 89
= 8315 8469
imp 8475 89
all 8476
imp 8477 89
* 927 304
= 8329 8479
imp 8480 89
all 8481
imp 8482 89
+ 8479 1
= 8484 5
imp 8485 89
all 8486
imp 8487 89
imp 8488 8333
imp 8483 8489
* 306 6
spec 8465 8491 8466
spec 8490 730 8492
= 8336 8491
= 8314 1
imp 8495 8333
spec 110 8336 1699
spec 8496 8491 8497
= 1 8469
mulS 306 5
law 8500
refl 8491
law 8502
subst 8499 8491 8336 8501 8503
mp 8494 8498 8504
mp 8478 8493 8505
= 8484 1206
imp 8507 89
all 8508
imp 8509 89
imp 2281 8510
imp 5248 8511
= 2007 1975
imp 8513 89
all 8514
imp 8515 89
* 1975 17
+ 8517 1
= 8518 1976
imp 8519 89
all 8520
imp 8521 89
imp 108 8522
imp 8516 8523
all 8524
= 2091 112
imp 8526 89
all 8527
imp 8528 89
* 2090 17
+ 8530 1
= 8531 148
imp 8532 89
all 8533
imp 8534 89
imp 108 8535
imp 8529 8536
all 8537
all 8538
spec 157 306 1699
spec 8539 306 8540
spec 8525 6 8541
spec 8512 1 8542
mp 5244 8543 5282
mp 186 8544 1699
mp 8474 8506 8545
mp 8441 8468 8546
= 731 731
spec 8435 17 1699
mp 8548 8549 8198
intro 8550
mp 8437 8547 8551
mp 8319 8432 8552
mp 8274 8313 8553
= 731 728
= 8084 1
imp 8556 8288
spec 110 731 1699
spec 8557 728 8558
= 1 8069
refl 728
law 8561
subst 8560 728 389 1699 8562
subst 8556 389 728 8563 1699
mp 8555 8559 8564
mp 8270 8554 8565
mp 8264 8265 8566
intro 8567
imp 204 89
spec 221 1 1699
spec 220 5 8570
mp 8569 8571 1699
mp 186 8568 8572
intro 8573
dne 8574
intro 8575
intro 8576
intro 8577
gen 8578
gen 8579
gen 8580
gen 8581
gen 8582
gen 8583
mp 741 8258 8584
intro 8585
+ 5 271
= 8587 127
spec 7451 271 1699
* 5 593
+ 17 8590
= 8591 1
= 25 42
spec 15 5 1699
spec 8593 271 8594
subst 8592 272 127 8028 8595
mp 8588 8589 8596
intro 8597
mp 7453 1699 8598
intro 8599
gen 8600
mp 275 8020 8601
intro 8602
dne 8603
intro 8604
gen 8605
gen 8606
gen 8607
gen 8608
mp 721 8586 8609
intro 8610
* 6 389
s 8612
* 8613 1
* 7301 17
s 8615
= 8614 8616
imp 8617 89
all 8618
imp 8619 89
imp 1708 8620
all 8621
imp 8622 89
all 8623
imp 204 537
imp 369 8625
all 8626
* 6 260
s 8628
* 8629 1
* 5909 17
s 8631
= 8630 8632
imp 8633 89
all 8634
imp 8635 89
imp 588 8636
all 8637
imp 8638 89
all 8639
imp 8640 89
imp 8627 8641
imp 529 8642
spec 607 17 1699
spec 8643 5 8644
mp 658 8645 1699
mp 665 8646 1699
+ 7306 112
= 5 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 7883 8653
imp 8654 89
imp 838 6944
imp 264 8656
all 8657
all 8658
imp 8659 89
imp 8655 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
s 8022
* 592 389
+ 8667 17
* 8666 8668
+ 389 8669
= 8670 627
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 625 8675
imp 8676 89
* 7332 112
s 8678
* 7331 683
+ 8680 127
* 8679 8681
+ 683 8682
= 8683 685
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 682 8688
imp 8689 89
imp 692 8690
imp 676 8691
all 8692
all 8693
imp 8694 89
imp 8677 8695
imp 8696 89
s 487
* 265 127
+ 8699 5
* 8698 8700
+ 127 8701
spec 8663 8702 1699
= 25 592
imp 8704 89
all 8705
imp 8706 89
imp 121 6137
spec 175 5 1699
spec 8708 265 8709
= 128 592
imp 8711 89
all 8712
imp 8713 89
= 25 127
imp 8715 89
all 8716
imp 8717 89
= 113 389
imp 8719 89
all 8720
imp 8721 89
imp 2445 121
imp 8722 8723
= 128 17
imp 8725 89
all 8726
imp 8727 89
imp 108 794
imp 8728 8729
all 8730
spec 125 5 1699
spec 8731 112 8732
spec 8724 265 8733
mp 8718 8734 1699
+ 5807 1
= 8736 592
imp 8737 89
all 8738
imp 8739 89
= 128 5807
imp 8741 89
all 8742
imp 8743 89
* 51 389
= 1277 8745
imp 8746 89
all 8747
imp 8748 89
+ 8745 1
= 8750 5
imp 8751 89
all 8752
imp 8753 89
imp 8754 2445
imp 8749 8755
= 1605 17
imp 8757 89
all 8758
imp 8759 89
imp 108 6737
imp 8760 8761
all 8762
spec 125 112 1699
spec 8763 5377 8764
spec 8756 265 8765
= 112 5377
imp 4767 2445
spec 110 112 1699
spec 8768 5377 8769
= 1 5807
spec 56 112 1699
refl 5377
law 8773
subst 8771 5377 112 8772 8774
mp 8767 8770 8775
mp 8744 8766 8776
= 128 127
imp 8778 89
all 8779
imp 8780 89
= 233 304
imp 8782 89
all 8783
imp 8784 89
= 233 306
imp 8786 89
all 8787
imp 8788 89
= 8750 307
imp 8790 89
all 8791
imp 8792 89
imp 2445 8793
imp 8789 8794
= 233 723
imp 8796 89
all 8797
imp 8798 89
+ 1772 1
= 8800 1053
imp 8801 89
all 8802
imp 8803 89
imp 108 8804
imp 8799 8805
all 8806
= 8800 148
imp 8808 89
all 8809
imp 8810 89
imp 108 8811
imp 658 8812
all 8813
all 8814
spec 157 51 1699
spec 8815 168 8816
spec 8807 112 8817
spec 8795 112 8818
spec 425 17 1699
mp 8785 8819 8820
spec 92 112 1699
mp 8781 8821 8822
mp 8740 8777 8823
mp 8714 8735 8824
mp 8707 8710 8825
mp 625 1699 8826
* 1 8700
+ 8828 127
* 8829 266
+ 8830 5
= 8702 8831
spec 8672 8829 1699
s 635
* 8834 8668
+ 389 8835
* 1 8668
+ 8837 389
* 8838 593
+ 8839 17
= 8836 8840
s 7884
* 7300 260
+ 8843 5
* 8842 8844
+ 260 8845
* 1 8844
+ 8847 260
* 8848 7301
+ 8849 5
= 8846 8850
all 8851
s 7907
* 7331 17
+ 8854 5
* 8853 8855
+ 17 8856
* 1 8855
+ 8858 17
* 8859 7332
+ 8860 5
= 8857 8861
all 8862
all 8863
spec 620 265 1699
spec 8864 127 8865
spec 8852 5 8866
spec 8841 1 8867
mp 8832 8833 8868
intro 8869
mp 8674 8827 8870
intro 8871
mp 8677 1699 8872
= 7962 8682
imp 8874 89
all 8875
imp 8876 89
* 6471 1
= 8878 5
imp 8879 89
all 8880
imp 8881 89
+ 280 5
= 8883 6508
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 6507 8888
imp 8889 89
imp 8882 8890
imp 6515 8891
+ 8843 112
* 8616 8893
= 169 6517
imp 8895 89
all 8896
imp 8897 89
+ 6522 17
= 862 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8898 8904
imp 8905 89
* 6517 1
= 8907 5
imp 8908 89
all 8909
imp 8910 89
+ 862 5
= 8912 8899
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8898 8917
imp 8918 89
imp 8911 8919
imp 8906 8920
all 8921
= 169 7069
imp 8923 89
all 8924
imp 8925 89
+ 7074 17
= 1286 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
* 7069 1
= 8935 5
imp 8936 89
all 8937
imp 8938 89
+ 1286 5
= 8940 8927
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8926 8945
imp 8946 89
imp 8939 8947
imp 8934 8948
all 8949
all 8950
= 1615 627
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 625 8956
imp 8957 89
+ 1615 5
= 8959 627
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 625 8964
imp 8965 89
imp 639 8966
imp 8958 8967
all 8968
all 8969
all 8970
spec 653 260 1699
spec 8971 389 8972
spec 8951 5 8973
spec 8922 1 8974
spec 8892 8894 8975
mp 692 8976 1699
= 7962 8679
imp 8978 89
all 8979
imp 8980 89
* 927 683
s 8982
* 8983 127
s 8984
= 8878 8985
imp 8986 89
all 8987
imp 8988 89
* 8985 5
= 8878 8990
imp 8991 89
all 8992
imp 8993 89
imp 8989 8994
= 8907 17
imp 8996 89
all 8997
imp 8998 89
= 8907 69
imp 9000 89
all 9001
imp 9002 89
imp 8999 9003
all 9004
spec 446 8613 1699
spec 9005 8616 9006
spec 8995 8893 9007
= 7 260
imp 9009 89
all 9010
imp 9011 89
* 6 683
s 9013
* 9014 1
= 9015 8985
imp 9016 89
all 9017
imp 9018 89
imp 9012 9019
spec 9020 5 1699
mp 676 9021 1699
mp 8981 9008 9022
mp 8877 8977 9023
intro 9024
intro 9025
gen 9026
gen 9027
mp 8694 8873 9028
intro 9029
mp 8697 8703 9030
intro 9031
mp 8665 1699 9032
intro 9033
gen 9034
mp 8624 8647 9035
intro 9036
dne 9037
intro 9038
intro 9039
intro 9040
gen 9041
gen 9042
gen 9043
gen 9044
mp 716 8611 9045
intro 9046
mp 625 1699 1699
intro 9048
intro 9049
mp 633 1699 9050
intro 9051
dne 9052
mp 625 1699 9053
mp 631 1699 1699
intro 9055
intro 9056
mp 633 1699 9057
intro 9058
dne 9059
+ 260 17
= 9061 8648
imp 9062 89
all 9063
imp 9064 89
= 7884 17
imp 9066 89
all 9067
+ 683 112
+ 7337 127
= 9069 9070
imp 9071 89
all 9072
imp 9073 89
* 8 7301
+ 9075 112
= 9061 9076
spec 9072 8 1699
* 18 7332
+ 9079 127
= 4278 9080
* 5 7301
+ 9082 112
= 1 683
refl 260
law 9085
subst 9084 260 9083 1699 9086
* 17 7332
+ 9088 127
+ 9089 1
= 9090 9080
* 7332 5
= 1 9092
refl 7884
law 9094
subst 9093 7884 17 1699 9095
subst 4770 17 7884 9096 4778
+ 9089 9092
= 9098 1
* 127 389
* 1 9100
* 5 9100
+ 390 112
+ 9102 9103
+ 5 9104
+ 2703 9105
+ 9101 9106
+ 1 9107
= 1 9080
= 9080 1
+ 9102 390
+ 5 9111
+ 2703 9112
+ 9101 9113
+ 1 9114
+ 9115 112
* 389 260
* 5 9117
* 17 9117
+ 9119 4768
+ 17 9120
+ 975 9121
+ 9118 9122
+ 5 9123
+ 9124 127
= 9125 1
+ 9114 112
+ 1 9127
+ 9123 127
+ 5 9129
= 9130 8
= 9129 1
+ 9113 112
+ 9101 9133
+ 9122 127
+ 9118 9135
+ 9118 1
= 9136 9137
= 9135 1
+ 9112 112
+ 2703 9140
+ 9121 127
+ 975 9142
= 9143 2679
= 9142 1
+ 9111 112
+ 5 9146
+ 9120 127
+ 17 9148
= 9149 25
+ 9120 1
+ 4768 1
+ 9119 9152
= 9151 9153
* 260 683
* 112 9155
+ 9156 5
+ 9157 1
+ 9156 8
= 9158 9159
all 9160
spec 23 9102 1699
spec 9161 390 9162
spec 9154 112 9163
refl 9147
law 9165
subst 9150 9146 9104 9164 9166
+ 9121 1
+ 17 9151
= 9168 9169
+ 112 8
= 159 9171
all 9172
spec 23 5 1699
spec 9173 9111 9174
spec 9170 112 9175
subst 9145 9147 9105 9167 9176
refl 9141
law 9178
subst 9144 9140 9105 9177 9179
+ 9122 1
+ 975 9168
= 9181 9182
+ 2684 5
+ 9184 1
+ 2684 8
= 9185 9186
all 9187
spec 23 2703 1699
spec 9188 9112 9189
spec 9183 112 9190
subst 9139 9141 9106 9180 9191
refl 9134
law 9193
subst 9138 9133 9106 9192 9194
+ 9123 1
+ 9118 9181
= 9196 9197
* 17 9155
+ 9199 5
+ 9200 1
+ 9199 8
= 9201 9202
all 9203
spec 23 9101 1699
spec 9204 9113 9205
spec 9198 112 9206
subst 9132 9134 9107 9195 9207
refl 9128
law 9209
subst 9131 9127 9107 9208 9210
+ 9124 1
+ 5 9196
= 9212 9213
spec 23 1 1699
spec 22 9114 9215
spec 9214 112 9216
subst 9126 9128 9108 9211 9217
= 9080 8058
= 9079 1
+ 9100 389
+ 51 9221
* 13 9222
+ 5 17
+ 9117 260
+ 51 9225
* 9224 9226
= 9227 1
+ 9101 2703
+ 1 9229
+ 9230 9112
+ 9118 975
+ 5 9232
+ 9233 9121
= 9234 1
+ 9229 9112
+ 1 9236
+ 9232 9121
+ 5 9238
= 9239 8
+ 9232 1
+ 9118 2679
= 9241 9242
spec 9204 2703 9205
spec 9243 9112 9244
refl 9237
law 9246
subst 9240 9236 9114 9245 9247
+ 9233 1
+ 5 9241
= 9249 9250
spec 22 9229 9215
spec 9251 9112 9252
subst 9235 9237 9115 9248 9253
* 1 9222
* 5 9222
+ 9255 9256
* 5 9226
* 17 9226
+ 9258 9259
= 9260 1
+ 9230 9256
+ 9233 9259
= 9263 9249
= 9259 1
* 5 51
* 5 9221
+ 9266 9267
* 17 51
* 17 9225
+ 9269 9270
= 9271 1
+ 5 9267
+ 17 9270
= 9274 25
+ 9117 1
* 17 9276
+ 9119 70
= 9277 9278
* 112 8
+ 148 435
= 9280 9281
all 9282
spec 74 5 1699
spec 9283 9100 9284
spec 9279 389 9285
refl 9273
law 9287
subst 9275 9267 9111 9286 9288
+ 1 9270
= 9271 9290
refl 9268
law 9292
subst 9291 9266 5 3991 9293
subst 9272 9273 9112 9289 9294
* 17 233
+ 9269 70
= 9296 9297
spec 9283 51 9284
spec 9298 9221 9299
subst 9265 9268 9112 9295 9300
refl 9262
law 9302
subst 9264 9256 9112 9301 9303
+ 1 9259
= 9260 9305
= 9258 1
* 1 9221
+ 52 9308
* 5 9225
+ 9266 9310
= 9311 1
+ 1 9308
+ 5 9310
= 9314 8
* 5 9276
+ 9118 59
= 9316 9317
spec 74 1 1699
spec 73 9100 9319
spec 9318 389 9320
refl 9313
law 9322
subst 9315 9308 9229 9321 9323
+ 1 9310
= 9311 9325
spec 53 1 1699
refl 9309
law 9328
subst 9326 52 1 9327 9329
subst 9312 9313 9230 9324 9330
* 5 233
+ 9266 59
= 9332 9333
spec 73 51 9319
spec 9334 9221 9335
subst 9307 9309 9230 9331 9336
refl 9257
law 9338
subst 9306 9255 9230 9337 9339
subst 9261 9262 9231 9304 9340
* 9224 1
+ 59 70
= 9342 9343
spec 80 1 1699
spec 79 5 9345
spec 9344 9222 9346
subst 9228 9257 9231 9341 9347
subst 9228 9231 9115 9254 9348
* 13 7301
* 9224 7332
= 9351 9342
= 7332 1
+ 9221 51
+ 9225 51
= 9355 1
+ 51 389
+ 9100 9357
+ 9117 233
+ 51 9276
= 9359 9360
+ 9155 8
+ 9155 1
+ 5 9363
= 9362 9364
all 9365
spec 34 9100 1699
spec 9366 51 9367
spec 9361 389 9368
+ 9100 4321
+ 260 51
+ 9117 9371
= 9372 9276
+ 1 260
= 1605 9374
spec 15 389 1699
spec 9375 51 9376
refl 9370
law 9378
subst 9373 4321 9357 9377 9379
+ 9225 1
+ 9117 1605
= 9381 9382
+ 9155 5
+ 9384 1
= 9385 9362
all 9386
spec 23 9100 1699
spec 9387 389 9388
spec 9383 51 9389
subst 9356 9370 9358 9380 9390
subst 9356 9358 9222 9369 9391
s 9221
= 1 9355
+ 9221 0
s 9395
+ 9225 0
s 9397
= 9398 193
add0 9221
law 9400
refl 9396
law 9402
subst 9399 9395 9221 9401 9403
addS 9221 0
law 9405
subst 9356 9396 9393 9404 9406
refl 9354
law 9408
subst 9394 9354 9393 9407 9409
= 7332 193
= 7331 1
* 4307 389
* 9357 260
= 9414 1
+ 389 9100
spec 9375 9100 9376
+ 8745 9100
* 51 260
+ 9419 9117
+ 1 9117
= 9420 9421
spec 56 389 1699
refl 9418
law 9424
subst 9422 8745 389 9423 9425
* 9357 1
+ 55 3435
= 9427 9428
+ 51 5
* 9430 1
+ 55 59
= 9431 9432
all 9433
spec 80 51 1699
spec 9434 127 9435
spec 9429 389 9436
subst 9415 9418 9416 9426 9437
subst 9415 9416 9221 9417 9438
= 7331 4050
= 723 1
= 1 4321
= 4321 1
+ 127 0
s 9444
= 3916 193
add0 127
law 9447
refl 9445
law 9449
subst 9446 9444 127 9448 9450
addS 127 0
law 9452
subst 9443 9445 306 9451 9453
refl 4319
law 9455
subst 9442 4319 306 9454 9456
subst 9441 4319 4307 4324 9457
refl 7300
law 9459
subst 9440 306 4307 9458 9460
subst 9412 9413 9221 9439 9461
refl 7301
law 9463
subst 9411 7300 9221 9462 9464
subst 9353 9393 9354 9410 9465
subst 9353 9354 9222 9392 9466
refl 9350
law 9468
subst 9352 7301 9222 9467 9469
= 9079 7337
spec 8593 1 8594
refl 9075
law 9473
subst 9471 8 13 9472 9474
subst 9220 9350 9223 9470 9475
subst 9220 9223 9115 9349 9476
refl 9076
law 9478
subst 9219 9075 9115 9477 9479
subst 9110 9116 9108 9218 9480
subst 9109 9076 9108 9481 9479
+ 9105 9230
+ 4768 127
+ 9119 9484
+ 17 9485
+ 9486 9233
= 9487 1
+ 2703 9104
+ 9101 9489
+ 1 9490
+ 5 9491
+ 975 9485
+ 9118 9493
+ 5 9494
+ 17 9495
= 9496 1
+ 5 9490
+ 1 9498
+ 17 9494
+ 5 9500
= 9501 8
= 9500 1
+ 5 9489
+ 9101 9504
+ 17 9493
+ 9118 9506
= 9507 9137
+ 17 2679
+ 975 25
= 9509 9510
+ 5 113
= 9171 9512
all 9513
spec 34 5 1699
spec 9514 2703 9515
spec 9511 9104 9516
refl 9505
law 9518
subst 9508 9504 9106 9517 9519
+ 17 9137
+ 9118 25
= 9521 9522
spec 9514 9101 9515
spec 9523 9489 9524
subst 9503 9505 9107 9520 9525
refl 9499
law 9527
subst 9502 9498 9107 9526 9528
spec 9514 1 9515
spec 32 9490 9530
subst 9497 9499 9108 9529 9531
+ 9104 9230
+ 5 9533
+ 9485 9233
+ 17 9535
= 9536 25
= 9535 1
+ 2703 9103
+ 9101 9539
+ 1 9540
+ 9102 9541
+ 975 9484
+ 9118 9543
+ 5 9544
+ 9119 9545
= 9546 1
+ 9102 9540
+ 1 9548
+ 9119 9544
+ 5 9550
= 9551 8
= 9550 1
+ 9102 9539
+ 9101 9554
+ 9119 9543
+ 9118 9556
= 9557 9137
+ 9119 2679
+ 9119 1
+ 975 9560
= 9559 9561
+ 9156 1
+ 5 9563
= 9159 9564
all 9565
spec 34 9102 1699
spec 9566 2703 9567
spec 9562 9103 9568
refl 9555
law 9570
subst 9558 9554 9489 9569 9571
+ 9119 9137
+ 9118 9560
= 9573 9574
spec 9566 9101 9567
spec 9575 9539 9576
subst 9553 9555 9490 9572 9577
refl 9549
law 9579
subst 9552 9548 9490 9578 9580
+ 9119 8
+ 5 9560
= 9582 9583
spec 9566 1 9567
spec 9584 9540 9585
subst 9547 9549 9491 9581 9586
+ 9103 9230
+ 9102 9588
+ 9484 9233
+ 9119 9590
= 9591 9560
= 9590 1
+ 2703 112
+ 9101 9594
+ 1 9595
+ 390 9596
+ 975 127
+ 9118 9598
+ 5 9599
+ 4768 9600
= 9601 1
+ 390 9595
+ 1 9603
+ 4768 9599
+ 5 9605
= 9606 8
= 9605 1
+ 390 9594
+ 9101 9609
+ 4768 9598
+ 9118 9611
= 9612 9137
+ 4768 2679
+ 975 9152
= 9614 9615
+ 5528 8
+ 5528 1
+ 5 9618
= 9617 9619
all 9620
spec 34 390 1699
spec 9621 2703 9622
spec 9616 112 9623
refl 9610
law 9625
subst 9613 9609 9539 9624 9626
+ 4768 9137
+ 9118 9152
= 9628 9629
spec 9621 9101 9622
spec 9630 9594 9631
subst 9608 9610 9540 9627 9632
refl 9604
law 9634
subst 9607 9603 9540 9633 9635
+ 4768 8
+ 5 9152
= 9637 9638
spec 9621 1 9622
spec 9639 9595 9640
subst 9602 9604 9541 9636 9641
+ 112 9230
+ 390 9643
+ 127 9233
+ 4768 9645
= 9646 9152
= 9645 1
+ 112 9229
+ 1 9649
+ 127 9232
+ 5 9651
= 9652 8
= 9651 1
+ 112 2703
+ 9101 9655
+ 127 975
+ 9118 9657
= 9658 9137
= 128 8058
spec 15 112 1699
spec 9660 2703 9661
refl 9656
law 9663
subst 9659 9655 9594 9662 9664
+ 127 9137
+ 9118 128
= 9666 9667
+ 389 8
+ 5 1277
= 9669 9670
all 9671
spec 34 112 1699
spec 9672 9101 9673
spec 9668 2703 9674
subst 9654 9656 9595 9665 9675
refl 9650
law 9677
subst 9653 9649 9595 9676 9678
spec 9672 1 9673
spec 4314 9229 9680
subst 9648 9650 9596 9679 9681
refl 9644
law 9683
subst 9647 9643 9596 9682 9684
+ 9484 1
+ 4768 128
= 9686 9687
+ 5528 5
+ 9689 1
= 9690 9617
all 9691
spec 23 390 1699
spec 9692 112 9693
spec 9688 9230 9694
subst 9593 9644 9597 9685 9695
subst 9593 9597 9541 9642 9696
refl 9589
law 9698
subst 9592 9588 9541 9697 9699
+ 9485 1
+ 9119 9686
= 9701 9702
spec 9161 9103 9162
spec 9703 9230 9704
subst 9538 9589 9542 9700 9705
subst 9538 9542 9491 9587 9706
refl 9534
law 9708
subst 9537 9533 9491 9707 9709
+ 9486 1
+ 17 9701
= 9711 9712
spec 9173 9104 9174
spec 9713 9230 9714
subst 9488 9534 9492 9710 9715
subst 9488 9492 9108 9532 9716
+ 9105 7884
+ 9486 9092
= 9719 9711
= 9092 1
* 9222 1
* 9226 5
= 9723 1
* 9221 1
+ 55 9725
* 9225 5
+ 245 9727
= 9728 1
+ 1 9725
+ 5 9727
= 9731 8
= 9727 1
* 9100 1
+ 9734 3435
* 9117 5
* 260 5
+ 9736 9737
= 9738 1
+ 9101 3435
+ 9118 9737
= 9741 9137
* 260 1
= 9743 4050
spec 66 389 1699
spec 9744 1 9745
refl 9740
law 9747
subst 9742 3435 2703 9746 9748
+ 1 9737
= 9738 9750
= 9736 1
* 127 2703
* 389 975
= 9754 1
* 3348 389
* 390 1
* 5 3435
= 9757 9758
spec 85 127 4180
spec 9759 389 9760
* 3430 389
* 4194 260
= 9763 4050
= 3435 2703
spec 66 127 1699
spec 9765 1 9766
refl 9762
law 9768
subst 9764 3430 3348 9767 9769
= 1 9763
* 9737 1
* 260 59
= 9772 9773
all 9774
spec 86 127 1699
spec 9775 1 9776
spec 4197 389 9777
subst 9771 9762 9753 9778 9769
subst 9755 9762 9756 9770 9779
subst 9755 9756 9101 9761 9780
* 127 3435
* 389 9737
= 9783 3435
refl 9782
law 9785
subst 9784 3435 2703 9746 9786
* 9117 1
* 389 9743
= 9788 9789
spec 9775 389 9776
spec 9790 1 9791
subst 9752 9782 9753 9787 9792
subst 9752 9753 9101 9781 9793
refl 9735
law 9795
subst 9751 9734 9101 9794 9796
subst 9739 9740 9229 9749 9797
* 9225 1
+ 9788 9743
= 9799 9800
* 9384 1
* 9155 1
+ 9803 59
= 9802 9804
all 9805
spec 80 9100 1699
spec 9806 389 9807
spec 9801 1 9808
subst 9733 9735 9229 9798 9809
refl 9730
law 9811
subst 9732 9725 9229 9810 9812
+ 1 9727
= 9728 9814
spec 56 1 1699
refl 9726
law 9817
subst 9815 55 1 9816 9818
subst 9729 9730 9230 9813 9819
* 9226 1
+ 55 9799
= 9821 9822
spec 9434 9221 9435
spec 9823 1 9824
subst 9724 9726 9230 9820 9825
= 9092 64
subst 9827 7301 9222 9467 9095
subst 9721 9722 9230 9826 9828
refl 9718
law 9830
subst 9720 7884 9230 9829 9831
+ 1 9092
= 9098 9833
= 9089 1
= 9089 8058
= 9088 1
= 9088 70
refl 9082
law 9839
subst 9838 7301 9222 9467 9840
subst 9837 9256 9112 9301 9841
refl 9083
law 9843
subst 9836 9082 9112 9842 9844
subst 9835 9140 9105 9177 9845
+ 9083 7884
refl 9847
law 9848
subst 9834 9083 9105 9846 9849
subst 9099 9718 9483 9832 9850
subst 9099 9483 9108 9717 9851
subst 9099 9108 9076 9482 9852
subst 9091 7884 17 9097 9853
subst 9081 9083 260 9087 9854
mp 9077 9078 9855
intro 9856
mp 9074 1699 9857
intro 9858
gen 9859
mp 9068 1699 9860
intro 9861
dne 9862
mp 9065 1699 9863
intro 9864
gen 9865
mp 630 9060 9866
intro 9867
dne 9868
mp 644 9054 9869
intro 9870
intro 9871
intro 9872
gen 9873
gen 9874
gen 9875
gen 9876
gen 9877
mp 654 9047 9878
intro 9879
+ 3912 17
* 308 9881
+ 112 9882
= 9883 1
* 1 1393
* 17 112
* 1 9886
* 112 112
* 17 9888
* 1 9889
+ 17 9886
+ 5 9891
+ 9890 9892
+ 9887 9893
+ 9885 9894
+ 64 9895
* 5 9881
+ 9897 112
* 9898 306
+ 9899 17
= 1 9900
= 9900 1
+ 9890 9891
+ 9887 9903
+ 9885 9904
+ 64 9905
+ 9906 5
* 5 17
* 5 5667
* 112 127
* 5 9910
* 127 127
* 112 9912
* 5 9913
+ 112 9910
+ 9914 9915
+ 9911 9916
+ 9909 9917
+ 9908 9918
+ 9919 17
= 9920 1
+ 9905 5
+ 64 9922
+ 9918 17
+ 9908 9924
+ 9908 1
= 9925 9926
= 9924 1
+ 9904 5
+ 9885 9929
+ 9917 17
+ 9909 9931
+ 9909 1
= 9932 9933
= 9931 1
+ 9903 5
+ 9887 9936
+ 9916 17
+ 9911 9938
+ 9911 1
= 9939 9940
= 9938 1
+ 9891 5
+ 9890 9943
+ 9915 17
+ 9914 9945
+ 9914 1
= 9946 9947
= 9945 1
+ 5 9886
+ 17 9950
+ 112 25
+ 17 113
= 9952 9953
spec 4315 5 4316
spec 9954 9886 9955
+ 9886 5
+ 17 9957
+ 9910 17
+ 112 9959
= 9960 113
+ 9910 1
+ 1 9910
= 9962 9963
spec 15 9886 1699
spec 9964 5 9965
refl 9958
law 9967
subst 9961 9957 9950 9966 9968
+ 9915 1
+ 112 9962
= 9970 9971
spec 4334 9886 4335
spec 9972 5 9973
subst 9949 9958 9951 9969 9974
subst 9949 9951 9892 9956 9975
refl 9944
law 9977
subst 9948 9943 9892 9976 9978
+ 9916 1
+ 9914 9970
= 9980 9981
* 389 389
* 127 9983
* 17 9984
+ 9985 5
+ 9986 1
+ 9985 8
= 9987 9988
all 9989
spec 23 9890 1699
spec 9990 9891 9991
spec 9982 5 9992
subst 9942 9944 9893 9979 9993
refl 9937
law 9995
subst 9941 9936 9893 9994 9996
+ 9917 1
+ 9911 9980
= 9998 9999
* 17 9100
+ 10001 5
+ 10002 1
+ 10001 8
= 10003 10004
all 10005
spec 23 9887 1699
spec 10006 9903 10007
spec 10000 5 10008
subst 9935 9937 9894 9997 10009
refl 9930
law 10011
subst 9934 9929 9894 10010 10012
+ 9918 1
+ 9909 9998
= 10014 10015
* 17 935
+ 10017 5
+ 10018 1
+ 10017 8
= 10019 10020
all 10021
spec 23 9885 1699
spec 10022 9904 10023
spec 10016 5 10024
subst 9928 9930 9895 10013 10025
refl 9923
law 10027
subst 9927 9922 9895 10026 10028
+ 9919 1
+ 9908 10014
= 10030 10031
+ 9957 1
+ 9886 8
= 10033 10034
all 10035
spec 23 64 1699
spec 10036 9905 10037
spec 10032 5 10038
subst 9921 9923 9896 10029 10039
= 9900 42
= 9899 1
+ 9887 17
+ 64 10043
* 10044 4251
+ 9911 112
+ 9908 10046
* 10047 4307
= 10048 1
+ 64 9885
+ 10050 9904
+ 9908 9909
+ 10052 1
+ 9908 9933
= 10053 10054
spec 10036 9885 10037
spec 10055 9904 10056
* 64 4251
* 10043 4251
+ 10058 10059
* 9908 4307
* 10046 4307
+ 10061 10062
= 10063 1
+ 10050 10059
+ 10052 10062
= 10066 10053
= 10062 1
+ 9887 9890
+ 10069 9891
+ 9911 9914
+ 10071 1
+ 9911 9947
= 10072 10073
spec 10006 9890 10007
spec 10074 9891 10075
* 9887 4251
* 17 4251
+ 10077 10078
* 9911 4307
* 112 4307
+ 10080 10081
= 10082 1
+ 10069 10078
+ 10071 10081
= 10085 10072
= 10081 1
+ 9269 9886
* 112 51
+ 10089 9910
= 10090 9963
spec 53 17 1699
refl 10088
law 10093
subst 10091 9269 17 10092 10094
* 112 233
+ 10089 435
= 10096 10097
* 127 8
+ 3505 3430
= 10099 10100
all 10101
spec 74 17 1699
spec 10102 51 10103
spec 10098 112 10104
subst 10087 10088 9891 10095 10105
refl 10084
law 10107
subst 10086 10078 9891 10106 10108
+ 1 10081
= 10082 10110
= 10080 1
* 9887 51
* 9887 112
+ 10113 10114
* 9911 51
* 9911 127
+ 10116 10117
= 10118 1
+ 9887 10114
+ 9911 10117
= 10121 9940
= 10117 1
* 9886 112
* 1 10124
* 9910 127
* 5 10126
= 10127 59
* 9910 1
* 112 3430
= 10129 10130
all 4193
spec 86 17 1699
spec 10132 112 10133
spec 10131 112 10134
refl 10125
law 10136
subst 10128 10124 9889 10135 10137
* 9911 1
* 5 10129
= 10139 10140
spec 85 9886 4180
spec 10141 112 10142
subst 10123 10125 9890 10138 10143
refl 10120
law 10145
subst 10122 10114 9890 10144 10146
+ 1 10117
= 10118 10148
spec 53 9887 1699
refl 10115
law 10151
subst 10149 10113 9887 10150 10152
subst 10119 10120 10069 10147 10153
* 9911 233
+ 10116 10139
= 10155 10156
* 10001 8
* 10001 5
* 10001 1
+ 10159 10160
= 10158 10161
all 10162
spec 74 9887 1699
spec 10163 51 10164
spec 10157 112 10165
subst 10112 10115 10069 10154 10166
refl 10079
law 10168
subst 10111 10077 10069 10167 10169
subst 10083 10084 10070 10109 10170
* 10046 1
+ 10139 435
= 10172 10173
* 10002 1
+ 10160 59
= 10175 10176
all 10177
spec 80 9887 1699
spec 10178 17 10179
spec 10174 4251 10180
subst 10068 10079 10070 10171 10181
subst 10068 10070 9904 10076 10182
refl 10065
law 10184
subst 10067 10059 9904 10183 10185
+ 1 10062
= 10063 10187
= 10061 1
* 64 51
* 64 112
+ 10190 10191
* 9908 51
* 9908 127
+ 10193 10194
= 10195 1
+ 64 10191
+ 9908 10194
= 10198 9926
* 9908 1
* 5 70
= 10200 10201
spec 85 5 4180
spec 10202 112 10203
refl 10197
law 10205
subst 10199 10191 9885 10204 10206
+ 1 10194
= 10195 10208
spec 53 64 1699
refl 10192
law 10211
subst 10209 10190 64 10210 10212
subst 10196 10197 10050 10207 10213
* 9908 233
+ 10193 10200
= 10215 10216
* 9886 8
* 9886 5
* 9886 1
+ 10219 10220
= 10218 10221
all 10222
spec 74 64 1699
spec 10223 51 10224
spec 10217 112 10225
subst 10189 10192 10050 10214 10226
refl 10060
law 10228
subst 10188 10058 10050 10227 10229
subst 10064 10065 10051 10186 10230
* 10047 1
+ 10200 10172
= 10232 10233
* 9957 1
+ 10220 59
= 10235 10236
all 10237
spec 80 64 1699
spec 10238 10043 10239
spec 10234 4251 10240
subst 10049 10060 10051 10231 10241
subst 10049 10051 9906 10057 10242
* 10044 304
* 10047 306
= 10245 10232
= 306 1
spec 9660 51 9661
= 1 4319
= 4319 1
= 9445 193
add0 112
law 10252
refl 4286
law 10254
subst 10251 4024 112 10253 10255
addS 112 0
law 10257
subst 10250 4286 304 10256 10258
refl 4282
law 10260
subst 10249 4282 304 10259 10261
subst 10247 4282 4251 10248 10262
refl 10244
law 10264
subst 10246 304 4251 10263 10265
* 1 306
= 9899 10267
= 9898 1
+ 64 9887
+ 10270 17
+ 9908 9911
+ 10272 1
+ 9908 9940
= 10273 10274
spec 10036 9887 10037
spec 10275 17 10276
= 9898 4278
= 9897 1
* 1 9950
* 5 25
+ 9908 59
= 10281 10282
spec 73 5 9319
spec 10283 9886 10284
= 9897 59
= 9881 1
= 9881 42
spec 4184 17 4185
refl 610
law 10290
subst 10288 518 9886 10289 10291
subst 10287 9957 9950 9966 10292
refl 613
law 10294
subst 10286 610 9950 10293 10295
subst 10279 10280 10270 10285 10296
refl 614
law 10298
subst 10278 613 10270 10297 10299
subst 10269 10271 10044 10277 10300
refl 615
law 10302
subst 10268 614 10044 10301 10303
subst 10042 10244 10045 10266 10304
subst 10042 10045 9906 10243 10305
refl 616
law 10307
subst 10041 615 9906 10306 10308
subst 9902 9907 9896 10040 10309
subst 9901 616 9896 10310 10308
+ 9890 9950
+ 9887 10312
+ 9885 10313
+ 64 10314
+ 17 10315
+ 17 9910
+ 9914 10317
+ 9911 10318
+ 9909 10319
+ 9908 10320
+ 112 10321
= 10322 1
+ 17 10314
+ 64 10324
+ 112 10320
+ 9908 10326
= 10327 9926
= 10326 1
+ 17 10313
+ 9885 10330
+ 112 10319
+ 9909 10332
= 10333 9933
= 10332 1
+ 17 10312
+ 9887 10336
+ 112 10318
+ 9911 10338
= 10339 9940
= 10338 1
+ 9890 9951
+ 112 10317
+ 9914 10343
= 10344 9947
refl 10342
law 10346
subst 10345 9951 9892 9956 10347
+ 112 9947
+ 9914 113
= 10349 10350
spec 4315 9890 4316
spec 10351 9950 10352
subst 10341 10342 9893 10348 10353
refl 10337
law 10355
subst 10340 10336 9893 10354 10356
+ 112 9940
+ 9911 113
= 10358 10359
spec 4315 9887 4316
spec 10360 10312 10361
subst 10335 10337 9894 10357 10362
refl 10331
law 10364
subst 10334 10330 9894 10363 10365
+ 112 9933
+ 9909 113
= 10367 10368
spec 4315 9885 4316
spec 10369 10313 10370
subst 10329 10331 9895 10366 10371
refl 10325
law 10373
subst 10328 10324 9895 10372 10374
+ 112 9926
+ 9908 113
= 10376 10377
spec 4315 64 4316
spec 10378 10314 10379
subst 10323 10325 9896 10375 10380
= 9883 113
= 9882 1
+ 1 1080
+ 51 10384
* 10385 9950
+ 5 338
+ 51 10387
* 10388 10317
= 10389 1
+ 9885 10069
+ 64 10391
+ 9950 10392
+ 9909 10071
+ 9908 10394
+ 10317 10395
= 10396 1
+ 9890 9886
+ 9887 10398
+ 9885 10399
+ 64 10400
+ 5 10401
+ 9914 9910
+ 9911 10403
+ 9909 10404
+ 9908 10405
+ 17 10406
= 10407 1
+ 5 10400
+ 64 10409
+ 17 10405
+ 9908 10411
= 10412 9926
= 10411 1
+ 5 10399
+ 9885 10415
+ 17 10404
+ 9909 10417
= 10418 9933
= 10417 1
+ 5 10398
+ 9887 10421
+ 17 10403
+ 9911 10423
= 10424 9940
+ 17 9947
+ 9914 25
= 10426 10427
spec 9514 9890 9515
spec 10428 9886 10429
refl 10422
law 10431
subst 10425 10421 10312 10430 10432
+ 17 9940
+ 9911 25
= 10434 10435
spec 9514 9887 9515
spec 10436 10398 10437
subst 10420 10422 10313 10433 10438
refl 10416
law 10440
subst 10419 10415 10313 10439 10441
+ 17 9933
+ 9909 25
= 10443 10444
spec 9514 9885 9515
spec 10445 10399 10446
subst 10414 10416 10314 10442 10447
refl 10410
law 10449
subst 10413 10409 10314 10448 10450
+ 17 9926
+ 9908 25
= 10452 10453
spec 9514 64 9515
spec 10454 10400 10455
subst 10408 10410 10315 10451 10456
+ 9886 10392
+ 5 10458
+ 9910 10395
+ 17 10460
= 10461 25
= 10460 1
+ 9886 10391
+ 64 10464
+ 9910 10394
+ 9908 10466
= 10467 9926
= 10466 1
+ 9886 10069
+ 9885 10470
+ 9910 10071
+ 9909 10472
= 10473 9933
= 10472 1
+ 9886 9890
+ 9887 10476
+ 9910 9914
+ 9911 10478
= 10479 9940
spec 9964 9890 9965
refl 10477
law 10482
subst 10480 10476 10398 10481 10483
+ 9910 9940
+ 9911 9962
= 10485 10486
+ 9100 8
+ 9100 1
+ 5 10489
= 10488 10490
all 10491
spec 34 9886 1699
spec 10492 9887 10493
spec 10487 9890 10494
subst 10475 10477 10399 10484 10495
refl 10471
law 10497
subst 10474 10470 10399 10496 10498
+ 9910 9933
+ 9909 9962
= 10500 10501
spec 10492 9885 10493
spec 10502 10069 10503
subst 10469 10471 10400 10499 10504
refl 10465
law 10506
subst 10468 10464 10400 10505 10507
+ 9910 9926
+ 9908 9962
= 10509 10510
spec 10492 64 10493
spec 10511 10391 10512
subst 10463 10465 10401 10508 10513
refl 10459
law 10515
subst 10462 10458 10401 10514 10516
+ 10317 1
+ 17 9962
= 10518 10519
spec 9173 9886 9174
spec 10520 10392 10521
subst 10397 10459 10402 10517 10522
subst 10397 10402 10315 10457 10523
* 51 9950
* 10384 9950
+ 10525 10526
* 51 10317
* 10387 10317
+ 10528 10529
= 10530 1
+ 9950 10526
+ 10317 10529
= 10533 10518
= 10529 1
+ 9885 9890
+ 10270 10536
+ 9909 9914
+ 10272 10538
= 10539 1
+ 9887 10536
+ 64 10541
+ 9911 10538
+ 9908 10543
= 10544 9926
+ 9911 9933
+ 9909 9940
= 10546 10547
+ 10001 1
+ 5 10549
= 10004 10550
all 10551
spec 34 9887 1699
spec 10552 9885 10553
spec 10548 9890 10554
refl 10542
law 10556
subst 10545 10541 10391 10555 10557
spec 10275 10536 10276
subst 10540 10542 10392 10558 10559
* 1080 9950
+ 10280 10561
* 5 10317
* 338 10317
+ 10563 10564
= 10565 1
+ 10270 10561
+ 10272 10564
= 10568 10273
= 10564 1
* 1080 5
* 1080 9886
+ 10571 10572
* 338 17
* 338 9910
+ 10574 10575
= 10576 1
+ 9885 10572
+ 9909 10575
= 10579 9933
= 10575 1
* 112 9886
* 1 10582
* 127 9910
* 5 10584
= 10585 59
= 10584 1
* 518 112
* 3912 127
= 10589 3348
refl 10588
law 10591
subst 10590 518 9886 10289 10592
= 1 10589
* 3912 1
* 127 435
= 10595 10596
spec 4198 17 4199
spec 10597 112 10598
subst 10594 10588 10582 10599 10592
subst 10587 10588 10124 10593 10600
subst 10587 10124 9889 10135 10601
refl 10583
law 10603
subst 10586 10582 9889 10602 10604
spec 4179 9886 4181
subst 10581 10583 9890 10605 10606
refl 10578
law 10608
subst 10580 10572 9890 10607 10609
+ 1 10575
= 10576 10611
= 10574 1
* 1 148
* 5 146
= 10615 59
spec 4184 5 4185
refl 10614
law 10618
subst 10616 148 1393 10617 10619
spec 4179 5 4181
subst 10613 10614 9885 10620 10621
refl 10573
law 10623
subst 10612 10571 9885 10622 10624
subst 10577 10578 10536 10610 10625
* 338 25
+ 10574 4177
= 10627 10628
* 17 389
* 10630 8
* 10630 5
* 10630 1
+ 10632 10633
= 10631 10634
all 10635
spec 74 1080 1699
spec 10636 5 10637
spec 10629 9886 10638
subst 10570 10573 10536 10626 10639
refl 10567
law 10641
subst 10569 10561 10536 10640 10642
+ 1 10564
= 10565 10644
refl 10562
law 10646
subst 10645 10280 10270 10285 10647
subst 10566 10567 10537 10643 10648
* 10387 1
+ 59 4177
= 10650 10651
spec 79 1080 9345
spec 10652 9950 10653
subst 10535 10562 10537 10649 10654
subst 10535 10537 10392 10560 10655
refl 10532
law 10657
subst 10534 10526 10392 10656 10658
+ 1 10529
= 10530 10660
= 10528 1
* 51 9886
+ 245 10663
* 51 9910
+ 1772 10665
= 10666 1
+ 5 10663
+ 17 10665
= 10669 25
spec 56 9886 1699
refl 10668
law 10672
subst 10670 10663 9886 10671 10673
+ 1 10665
= 10666 10675
refl 10664
law 10677
subst 10676 245 5 1788 10678
subst 10667 10668 9950 10674 10679
* 51 25
+ 1772 55
= 10681 10682
* 51 8
+ 245 55
= 10684 10685
all 10686
spec 74 51 1699
spec 10687 5 10688
spec 10683 9886 10689
subst 10662 10664 9950 10680 10690
refl 10527
law 10692
subst 10661 10525 9950 10691 10693
subst 10531 10532 10393 10659 10694
* 10388 1
+ 55 10650
= 10696 10697
spec 9434 10384 9435
spec 10698 9950 10699
subst 10390 10527 10393 10695 10700
subst 10390 10393 10315 10524 10701
* 10385 610
* 10388 9881
= 10704 10696
refl 10703
law 10706
subst 10705 610 9950 10293 10707
* 1 9881
= 9882 10709
= 308 1
+ 10384 51
+ 10387 51
= 10713 1
+ 51 1080
+ 1 10715
+ 5 233
+ 51 8
= 10717 10718
spec 34 1 1699
spec 33 51 10720
spec 10719 1080 10721
+ 1080 51
+ 1 10723
+ 338 51
+ 5 10725
= 10726 8
+ 338 1
+ 1 338
= 10728 10729
spec 15 1080 1699
spec 10730 51 10731
refl 10724
law 10733
subst 10727 10723 10715 10732 10734
+ 10387 1
+ 5 10728
= 10736 10737
spec 22 1080 9215
spec 10738 51 10739
subst 10714 10724 10716 10735 10740
subst 10714 10716 10385 10722 10741
s 10384
= 1 10713
+ 10384 0
s 10745
+ 10387 0
s 10747
= 10748 193
add0 10384
law 10750
refl 10746
law 10752
subst 10749 10745 10384 10751 10753
addS 10384 0
law 10755
subst 10714 10746 10743 10754 10756
refl 10712
law 10758
subst 10744 10712 10743 10757 10759
= 308 193
= 307 1
* 4251 1
* 4307 5
= 10764 1
+ 55 435
+ 245 3505
= 10767 1
+ 1 435
+ 5 3505
= 10770 8
refl 10769
law 10772
subst 10771 435 1080 4186 10773
+ 1 3505
= 10767 10775
refl 10766
law 10777
subst 10776 55 1 9816 10778
subst 10768 10769 10384 10774 10779
* 4307 1
+ 55 3430
= 10781 10782
spec 9434 112 9435
spec 10783 1 10784
subst 10765 10766 10384 10780 10785
= 307 64
refl 473
law 10788
subst 10787 304 4251 10263 10789
subst 10762 10763 10384 10786 10790
refl 609
law 10792
subst 10761 473 10384 10791 10793
subst 10711 10743 10712 10760 10794
subst 10711 10712 10385 10742 10795
refl 611
law 10797
subst 10710 609 10385 10796 10798
subst 10383 10703 10386 10708 10799
subst 10383 10386 10315 10702 10800
refl 612
law 10802
subst 10382 611 10315 10801 10803
subst 9884 10316 9896 10381 10804
subst 9884 9896 616 10311 10805
gen 10806
gen 10807
gen 10808
gen 10809
mp 621 9880 10810
intro 10811
imp 588 8620
all 10813
imp 10814 89
all 10815
imp 10816 89
imp 204 10817
all 10818
spec 10818 1 1699
spec 92 1 1699
mp 92 10820 10821
intro 10822
imp 472 8620
all 10824
imp 10825 89
all 10826
imp 10827 89
imp 219 10828
imp 10818 10829
all 10830
= 7 0
imp 10832 89
all 10833
imp 10834 89
imp 10835 599
all 10836
imp 10837 89
all 10838
imp 10839 89
imp 97 10840
ind 10818
* 6 112
s 10843
* 10844 1
* 266 0
s 10846
= 10845 10847
imp 10848 89
all 10849
imp 10850 89
imp 10835 10851
all 10852
spec 10838 0 1699
spec 181 1 1699
imp 97 186
imp 388 10856
imp 108 2281
imp 1359 10858
all 10859
spec 125 193 1699
spec 10860 0 10861
spec 10857 1 10862
mp 10835 10863 1699
spec 97 1 1699
mp 97 10864 10865
mp 180 10855 10866
intro 10867
dne 10868
intro 10869
gen 10870
mp 10853 10854 10871
intro 10872
intro 10873
mp 10841 10842 10874
spec 7843 5 7844
mp 102 10876 7846
mp 219 10877 1699
mp 204 1699 10878
= 7 306
imp 10880 89
all 10881
imp 10882 89
* 7332 17
s 10884
= 8630 10885
imp 10886 89
all 10887
imp 10888 89
imp 10883 10889
all 10890
imp 10891 89
all 10892
imp 10893 89
* 549 5
= 10895 8842
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
= 113 112
imp 10902 89
all 10903
imp 10904 89
* 678 5
= 10906 8853
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 1708 10913
imp 8781 10914
imp 7330 10915
imp 1263 10916
imp 1904 7376
imp 369 10918
all 10919
* 825 5
s 8878
= 10921 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 219 10929
imp 7453 10930
imp 10920 10931
imp 1942 10932
all 10933
= 59 280
imp 10935 89
all 10936
imp 10937 89
imp 533 10938
imp 369 10939
all 10940
* 857 5
* 6591 1
s 10943
= 10942 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 219 10951
imp 544 10952
imp 10941 10953
imp 2046 10954
all 10955
all 10956
spec 565 112 1699
spec 10957 17 10958
spec 10934 17 10959
spec 10917 5 10960
mp 529 10961 1699
mp 540 10962 1699
spec 92 17 1699
mp 10905 10963 10964
mp 879 10965 1699
= 7 723
imp 10967 89
all 10968
imp 10969 89
* 8983 17
s 10971
= 9015 10972
imp 10973 89
all 10974
imp 10975 89
imp 10970 10976
all 10977
imp 10978 89
all 10979
imp 10980 89
= 7 927
imp 10982 89
all 10983
imp 10984 89
* 7593 1
* 7624 17
s 10987
= 10986 10988
imp 10989 89
all 10990
imp 10991 89
imp 10985 10992
all 10993
imp 10994 89
all 10995
imp 10996 89
* 127 10972
+ 10998 17
* 8983 10999
s 11000
= 9015 11001
imp 11002 89
all 11003
imp 11004 89
imp 10970 11005
all 11006
* 17 8842
+ 11008 1
spec 10995 11009 1699
* 857 1
= 11011 5
imp 11012 89
all 11013
imp 11014 89
s 9092
* 8679 11016
* 112 11016
+ 11018 5
* 7332 11019
s 11020
= 1 11001
* 8983 1
s 11023
* 127 11024
+ 11025 1
* 8983 11026
s 11027
* 8985 11024
= 11028 11029
* 7624 1
s 11031
* 5 11032
+ 11033 1
* 7624 11034
s 11035
* 7624 5
s 11037
* 11038 11032
= 11036 11039
all 11040
spec 576 7332 1699
spec 11041 112 11042
spec 11030 5 11043
refl 11021
law 11045
subst 11022 11021 11017 11044 11046
= 1 127
imp 11048 89
* 8985 10972
= 9015 11050
imp 11051 89
all 11052
imp 11053 89
* 7624 389
s 11055
= 11011 11056
imp 11057 89
all 11058
imp 11059 89
* 11056 5
= 11011 11061
imp 11062 89
all 11063
imp 11064 89
imp 11060 11065
= 8935 17
imp 11067 89
all 11068
imp 11069 89
= 8935 69
imp 11071 89
all 11072
imp 11073 89
imp 11070 11074
all 11075
* 193 260
s 11077
spec 446 11078 1699
spec 11076 8679 11079
spec 11066 11016 11080
= 10986 11056
imp 11082 89
all 11083
imp 11084 89
imp 9012 11085
spec 11086 1 1699
spec 210 1 1699
spec 209 127 11088
spec 449 1 1699
spec 448 127 11090
mp 10970 11091 1699
mp 1333 11089 11092
mp 11049 11093 1699
mp 2450 11087 11094
mp 9019 11081 11095
mp 11054 1699 11096
intro 11097
* 7624 112
s 11099
* 11056 11100
= 10986 11101
imp 11102 89
all 11103
imp 11104 89
subst 2458 1 127 1699 2529
* 927 280
s 11107
* 11108 1
= 11109 5
imp 11110 89
all 11111
imp 11112 89
* 11016 8679
= 1 11050
* 8985 1
* 1 8985
= 11116 11117
spec 66 8679 1699
spec 11118 11016 11119
refl 11017
law 11121
subst 11115 11017 11114 11120 11122
* 6561 1
= 11124 10972
imp 11125 89
all 11126
imp 11127 89
= 11109 11100
imp 11129 89
all 11130
imp 11131 89
* 11100 5
= 11109 11133
imp 11134 89
all 11135
imp 11136 89
imp 11132 11137
* 1975 862
s 11139
* 11140 1
= 11141 17
imp 11142 89
all 11143
imp 11144 89
= 11141 69
imp 11146 89
all 11147
imp 11148 89
imp 11145 11149
all 11150
spec 446 6532 1699
spec 11151 11016 11152
spec 11138 8679 11153
* 6532 17
= 11155 11016
spec 11126 17 1699
mp 11156 11157 1699
intro 11158
mp 11128 11154 11159
subst 11113 11114 11017 11123 11160
subst 11105 127 1 11106 11161
mp 11054 1699 11162
intro 11163
mp 11049 11098 11164
intro 11165
dne 11166
subst 11015 11017 11021 11047 11167
intro 11168
gen 11169
mp 11007 11010 11170
intro 11171
mp 10997 1699 11172
intro 11173
gen 11174
mp 10898 1699 11175
intro 11176
dne 11177
mp 10981 1699 11178
intro 11179
gen 11180
mp 10901 10966 11181
intro 11182
dne 11183
mp 10894 1699 11184
intro 11185
gen 11186
mp 10816 10879 11187
intro 11188
dne 11189
intro 11190
intro 11191
gen 11192
mp 10831 10875 11193
mp 10819 10823 11194
intro 11195
intro 11196
gen 11197
gen 11198
mp 608 10812 11199
intro 11200
s 148
* 17 11202
+ 11203 5
* 112 11204
s 11205
= 11206 1
* 17 17
* 5 11208
* 1 11209
+ 5498 9908
+ 11210 11211
+ 51 11212
s 518
* 11214 11202
= 1 11215
= 11215 1
+ 51 9908
+ 51 5498
* 11218 11219
+ 51 9886
+ 51 1393
* 11221 11222
= 11223 1
+ 11210 9908
+ 11219 11225
* 5 9889
+ 11227 9886
+ 11222 11228
= 11229 1
+ 5498 11225
+ 51 11231
+ 1393 11228
+ 51 11233
= 11234 233
+ 11227 1
+ 1393 11236
+ 1393 1
+ 11227 11238
= 11237 11239
+ 5667 8
+ 5667 1
+ 5 11242
= 11241 11243
all 11244
spec 34 5498 1699
spec 11245 11210 11246
spec 11240 9908 11247
refl 11232
law 11249
subst 11235 11231 11212 11248 11250
+ 11222 1
+ 51 11238
= 11252 11253
+ 9430 1
= 11255 10718
all 11256
spec 23 51 1699
spec 11257 5498 11258
spec 11254 11225 11259
subst 11230 11232 11213 11251 11260
* 51 11219
* 9908 11219
+ 11262 11263
* 51 11222
* 9886 11222
+ 11265 11266
= 11267 1
+ 11219 11263
+ 11222 11266
= 11270 11252
= 11266 1
+ 9908 11210
+ 9886 1
+ 1 9886
= 11274 11275
spec 15 9908 1699
spec 11276 11210 11277
* 9908 5498
+ 10193 11279
* 9886 51
* 9886 1393
+ 11281 11282
= 11283 1
+ 9908 11279
+ 9886 11282
= 11286 11274
= 11282 1
* 1 11208
* 5 11289
* 5 9888
* 17 11291
= 11292 1
* 64 11208
spec 10202 11208 10203
* 59 11208
* 69 9888
* 1 9888
= 11297 11298
= 70 5498
spec 66 5 1699
spec 11300 1 11301
refl 11296
law 11303
subst 11299 59 64 11302 11304
= 1 11297
* 148 1
* 112 59
= 11307 11308
all 11309
spec 86 5 1699
spec 11310 1 11311
spec 84 11208 11312
subst 11306 11296 11290 11313 11304
subst 11293 11296 11294 11305 11314
subst 11293 11294 11210 11295 11315
* 17 5498
* 5 11317
* 112 1393
* 17 11319
= 11320 70
= 11319 1
* 5498 17
* 1393 1
* 5 435
= 11324 11325
spec 85 17 4180
spec 11326 17 11327
* 70 17
* 148 112
= 11330 1080
= 435 1080
spec 66 17 1699
spec 11332 1 11333
refl 11329
law 11335
subst 11331 70 5498 11334 11336
= 1 11330
spec 10132 1 10133
spec 11309 17 11339
subst 11338 11329 11317 11340 11336
subst 11322 11329 11323 11337 11341
subst 11322 11323 11289 11328 11342
refl 11318
law 11344
subst 11321 11317 11289 11343 11345
* 17 435
= 10220 11347
spec 11310 17 11311
spec 11348 5498 11349
subst 11288 11318 11290 11346 11350
subst 11288 11290 11210 11316 11351
refl 11285
law 11353
subst 11287 11279 11210 11352 11354
+ 1 11282
= 11283 11356
spec 53 9908 1699
refl 11280
law 11359
subst 11357 10193 9908 11358 11360
subst 11284 11285 11273 11355 11361
* 9886 233
+ 11281 10220
= 11363 11364
* 9910 8
* 9910 5
+ 11367 10129
= 11366 11368
all 11369
spec 74 9908 1699
spec 11370 51 11371
spec 11365 5498 11372
subst 11272 11280 11273 11362 11373
subst 11272 11273 11225 11278 11374
refl 11269
law 11376
subst 11271 11263 11225 11375 11377
+ 1 11266
= 11267 11379
= 11265 1
* 51 51
* 51 5498
+ 11382 11383
* 51 1393
+ 11382 11385
= 11386 1
+ 51 11383
+ 51 11385
= 11389 233
spec 56 5498 1699
refl 11388
law 11392
subst 11390 11383 5498 11391 11393
+ 1 11385
= 11386 11395
spec 56 51 1699
refl 11384
law 11398
subst 11396 11382 51 11397 11399
subst 11387 11388 11219 11394 11400
* 51 233
+ 11382 55
= 11402 11403
spec 10687 51 10688
spec 11404 5498 11405
subst 11381 11384 11219 11401 11406
refl 11264
law 11408
subst 11380 11262 11219 11407 11409
subst 11268 11269 11226 11378 11410
* 11221 1
+ 55 10220
= 11412 11413
spec 9434 9908 9435
spec 11414 11219 11415
subst 11224 11264 11226 11411 11416
subst 11224 11226 11213 11261 11417
* 11218 567
* 11221 11202
= 11420 11412
= 11202 1
+ 5498 51
+ 1 1393
= 11238 11424
spec 15 5498 1699
spec 11425 51 11426
s 5498
+ 1393 51
= 1 11429
= 11429 1
+ 5498 0
s 11432
+ 1393 0
s 11434
= 11435 193
add0 5498
law 11437
refl 11433
law 11439
subst 11436 11432 5498 11438 11440
addS 5498 0
law 11442
subst 11431 11433 11428 11441 11443
refl 11423
law 11445
subst 11430 11423 11428 11444 11446
= 11202 193
refl 567
law 11449
subst 11448 70 5498 11334 11450
subst 11422 11428 11423 11447 11451
subst 11422 11423 11219 11427 11452
refl 11419
law 11454
subst 11421 567 11219 11453 11455
* 1 11202
= 11215 11457
= 11214 1
+ 9908 51
spec 11276 51 11277
s 9908
+ 9886 51
= 1 11463
= 11463 1
+ 9908 0
s 11466
+ 9886 0
s 11468
= 11469 193
add0 9908
law 11471
refl 11467
law 11473
subst 11470 11466 9908 11472 11474
addS 9908 0
law 11476
subst 11465 11467 11462 11475 11477
refl 11460
law 11479
subst 11464 11460 11462 11478 11480
= 11214 193
spec 11332 5 11333
refl 572
law 11484
subst 11482 69 9908 11483 11485
subst 11459 11462 11460 11481 11486
subst 11459 11460 11218 11461 11487
refl 573
law 11489
subst 11458 572 11218 11488 11490
subst 11217 11419 11220 11456 11491
subst 11217 11220 11213 11418 11492
subst 11216 573 11213 11493 11490
+ 11212 51
+ 1393 9886
+ 11227 11496
+ 11497 51
= 11498 1
+ 51 11211
+ 11210 11500
+ 11227 233
+ 51 11236
= 11502 11503
* 17 9913
+ 11505 8
+ 11505 1
+ 5 11507
= 11506 11508
all 11509
spec 34 11210 1699
spec 11510 51 11511
spec 11504 11211 11512
+ 11211 51
+ 11210 11514
+ 11496 51
+ 11227 11516
= 11517 11236
= 11516 1
+ 5498 11218
+ 1393 233
= 11521 11253
spec 11245 51 11246
spec 11522 9908 11523
+ 5498 11460
+ 1393 11463
= 11526 11238
refl 11525
law 11528
subst 11527 11460 11218 11461 11529
+ 11496 1
+ 1393 11274
= 11531 11532
+ 5667 5
+ 11534 1
= 11535 11241
all 11536
spec 23 5498 1699
spec 11537 9908 11538
spec 11533 51 11539
subst 11519 11525 11520 11530 11540
subst 11519 11520 11500 11524 11541
refl 11515
law 11543
subst 11518 11514 11500 11542 11544
+ 11497 1
+ 11227 11531
= 11546 11547
+ 11505 5
+ 11549 1
= 11550 11506
all 11551
spec 23 11210 1699
spec 11552 11211 11553
spec 11548 51 11554
subst 11499 11515 11501 11545 11555
subst 11499 11501 11213 11513 11556
s 11212
= 1 11498
+ 11212 0
s 11560
+ 11497 0
s 11562
= 11563 193
add0 11212
law 11565
refl 11561
law 11567
subst 11564 11560 11212 11566 11568
addS 11212 0
law 11570
subst 11499 11561 11558 11569 11571
refl 11495
law 11573
subst 11559 11495 11558 11572 11574
= 11206 193
= 11205 1
* 1 9908
+ 11578 5
+ 1 11579
* 17 11580
* 5 9886
+ 11582 17
+ 5 11583
* 112 11584
= 11585 1
* 17 11579
+ 70 11587
* 112 11583
+ 148 11589
= 11590 1
+ 5498 11587
+ 1393 11589
= 11593 11238
= 11589 1
* 17 11578
+ 11596 69
* 112 11582
+ 11598 518
= 11599 1
+ 11210 69
+ 11227 518
= 11602 11236
refl 11601
law 11604
subst 11603 69 9908 11483 11605
+ 1 518
= 11599 11607
= 11598 1
* 17 9908
* 1 11610
* 5 10582
= 11612 59
= 10582 1
* 9908 17
spec 11348 17 11349
* 69 17
= 10588 1080
refl 11617
law 11619
subst 11618 69 9908 11483 11620
= 1 10588
* 518 1
* 112 70
= 11623 11624
spec 10132 5 10133
spec 11625 17 11626
subst 11622 11617 11610 11627 11620
subst 11614 11617 11615 11621 11628
subst 11614 11615 11209 11616 11629
refl 11611
law 11631
subst 11613 11610 11209 11630 11632
* 5498 9908
spec 11326 9908 11327
* 70 9908
* 148 9886
= 11637 9887
refl 11636
law 11639
subst 11638 70 5498 11334 11640
= 1 11637
spec 11309 9908 11339
subst 11642 11636 11596 11643 11640
subst 11609 11636 11634 11641 11644
subst 11609 11634 11611 11635 11645
subst 11609 11611 11210 11633 11646
refl 11597
law 11648
subst 11608 11596 11210 11647 11649
subst 11600 11601 11225 11606 11650
+ 11582 1
* 112 11652
+ 11598 435
= 11653 11654
spec 10102 11578 10103
spec 11655 5 11656
subst 11595 11597 11225 11651 11657
refl 11592
law 11659
subst 11594 11587 11225 11658 11660
+ 1 11589
= 11590 11662
refl 11588
law 11664
subst 11663 70 5498 11334 11665
subst 11591 11592 11231 11661 11666
spec 10102 1 10103
spec 9282 11579 11668
subst 11586 11588 11231 11667 11669
subst 11586 11231 11212 11248 11670
= 11205 435
= 11204 1
+ 11579 1
+ 11583 5
= 11675 1
+ 11578 13
+ 11582 8
+ 5 11652
= 11678 11679
* 17 9910
+ 11681 8
+ 11681 1
+ 5 11683
= 11682 11684
all 11685
spec 34 11578 1699
spec 11686 1 11687
spec 11680 5 11688
+ 11578 8
+ 11582 18
= 11691 11652
refl 11690
law 11693
subst 11692 8 13 9472 11694
+ 11583 1
+ 11582 25
= 11696 11697
+ 11681 5
+ 11699 1
= 11700 11682
all 11701
spec 23 11578 1699
spec 11702 5 11703
spec 11698 1 11704
subst 11676 11690 11677 11695 11705
subst 11676 11677 11580 11689 11706
= 11204 13
= 11203 1
* 5 11219
* 17 11222
= 11711 1
+ 5 11578
spec 8593 11578 8594
* 5 5498
+ 9266 11715
* 17 1393
+ 9269 11717
= 11718 1
+ 5 11715
+ 17 11717
= 11721 25
= 11717 1
* 64 17
spec 10202 17 10203
* 59 17
* 69 112
= 11727 1080
refl 11726
law 11729
subst 11728 59 64 11302 11730
= 1 11727
spec 84 17 11312
subst 11732 11726 11715 11733 11730
subst 11723 11726 11724 11731 11734
subst 11723 11724 11578 11725 11735
refl 11720
law 11737
subst 11722 11715 11578 11736 11738
+ 1 11717
= 11718 11740
refl 11716
law 11742
subst 11741 9266 5 3991 11743
subst 11719 11720 11713 11739 11744
spec 9298 5498 9299
subst 11712 11716 11713 11745 11746
subst 11712 11713 11579 11714 11747
= 11203 70
refl 568
law 11750
subst 11749 567 11219 11453 11751
subst 11709 11710 11579 11748 11752
refl 569
law 11754
subst 11708 568 11579 11753 11755
subst 11673 11674 11580 11707 11756
refl 570
law 11758
subst 11672 569 11580 11757 11759
subst 11577 11581 11212 11671 11760
refl 571
law 11762
subst 11576 570 11212 11761 11763
subst 11207 11558 11495 11575 11764
subst 11207 11495 11213 11557 11765
subst 11207 11213 573 11494 11766
gen 11767
gen 11768
gen 11769
mp 577 11201 11770
intro 11771
* 5909 5
* 6532 1
s 11774
= 11773 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
= 58 389
imp 11783 89
all 11784
spec 7329 193 1699
spec 425 1 1699
mp 425 11786 11787
= 113 127
imp 11789 89
all 11790
imp 11791 89
imp 794 186
imp 7180 11793
spec 10860 17 10861
spec 11794 112 11795
+ 193 5
= 11797 17
spec 586 5 1699
+ 6 17
= 11800 1
+ 51 13
+ 168 5
= 1 11803
= 11803 1
+ 4249 5
= 11806 1
+ 51 18
= 11808 233
refl 10718
law 11810
subst 11809 8 13 9472 11811
+ 4249 1
+ 51 25
= 11813 11814
spec 11257 5 11258
spec 11815 1 11816
subst 11807 10718 11802 11812 11817
= 11803 13
= 168 1
+ 5 51
spec 8593 51 8594
= 1 4277
= 4277 1
+ 5 0
s 11825
= 4285 193
add0 5
law 11828
refl 11826
law 11830
subst 11827 11825 5 11829 11831
addS 5 0
law 11833
subst 11824 11826 6 11832 11834
refl 11821
law 11836
subst 11823 11821 6 11835 11837
subst 11820 11821 9430 11822 11838
refl 7
law 11840
subst 11819 6 9430 11839 11841
subst 11805 11255 11802 11818 11842
subst 11804 7 11802 11843 11841
+ 233 5
spec 11257 1 11258
spec 11256 5 11846
= 11800 42
= 6 1
+ 1 51
spec 15 1 1699
spec 14 51 11851
= 1 11821
= 11821 1
+ 1 0
s 11855
= 11826 193
add0 1
law 11858
refl 11856
law 11860
subst 11857 11855 1 11859 11861
addS 1 0
law 11863
subst 11854 11856 193 11862 11864
refl 11850
law 11866
subst 11853 11850 193 11865 11867
subst 11849 11850 233 11852 11868
refl 11797
law 11870
subst 11848 193 233 11869 11871
subst 11801 11845 11802 11847 11872
subst 11801 11802 7 11844 11873
subst 11801 7 17 1699 11874
mp 11798 11799 11875
intro 11876
mp 588 11796 11877
mp 11792 11878 1699
mp 1708 11788 11879
* 7475 5
s 11124
= 11881 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
* 5909 1
* 5908 5908
* 5908 11891
s 11892
= 11890 11893
imp 11894 89
all 11895
= 233 5908
imp 11897 89
all 11898
imp 11899 89
spec 516 545 1699
= 233 307
imp 11902 89
all 11903
imp 11904 89
imp 369 11905
imp 8789 11906
spec 433 168 1699
spec 11907 389 11908
mp 8785 11909 8820
mp 1942 11910 1699
mp 11900 11901 11911
* 723 280
s 11913
* 11914 5
s 11109
= 11915 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
* 306 17
* 306 7474
* 11924 11925
+ 11926 5
* 7475 11927
= 11928 11882
imp 11929 89
all 11930
imp 11931 89
* 304 5908
* 3572 11933
+ 11934 1
spec 11921 11935 1699
* 5909 11935
* 6532 11934
s 11938
= 11937 11939
spec 11930 11934 1699
= 11928 1
* 5909 11934
+ 11943 11890
* 7475 11926
+ 11945 11881
= 11946 1
+ 11943 11893
* 7474 7474
* 7474 11949
s 11950
+ 11945 11951
= 11952 1
* 677 11934
s 11954
+ 11943 11955
* 6470 11926
s 11957
+ 11945 11958
= 11959 1
+ 5909 677
* 11961 11934
s 11962
+ 7475 6470
* 11964 11926
s 11965
* 1 11926
s 11967
= 11966 11968
= 1 6561
= 6561 1
+ 304 168
* 11972 260
s 11973
+ 306 304
* 11975 683
s 11976
= 11977 1
+ 5908 677
s 11979
= 1 11964
+ 7475 1
+ 7474 1
s 11983
= 11982 11984
spec 11 5908 1699
spec 11985 677 11986
refl 11961
law 11988
subst 11981 11961 11980 11987 11989
= 11977 193
* 11975 1
+ 730 473
= 11992 11993
+ 723 5
* 11995 1
+ 8072 59
= 11996 11997
all 11998
spec 80 304 1699
spec 11999 168 12000
spec 11994 260 12001
refl 11974
law 12003
subst 11991 11973 11979 12002 12004
subst 11978 11980 11961 11990 12005
s 4073
= 6561 12007
+ 304 17
s 12009
= 1 11975
addS 304 17
law 12012
refl 11972
law 12014
subst 12011 11972 12010 12013 12015
= 723 193
+ 306 112
= 1 12018
refl 12009
law 12020
subst 12019 12009 127 1699 12021
refl 306
law 12023
subst 12017 127 12009 12022 12024
subst 9441 12010 11972 12016 12025
refl 6532
law 12027
subst 12008 306 11972 12026 12028
subst 11971 11974 11961 12006 12029
subst 11970 6532 11961 12030 12028
refl 11963
law 12032
subst 11969 11961 6532 12031 12033
+ 11943 11954
s 12035
+ 11945 11957
s 12037
= 12038 193
= 1 11965
* 11964 1
* 7475 1
* 6470 1
+ 12042 12043
= 12041 12044
+ 11914 5
* 12046 1
* 11914 1
+ 12048 59
= 12047 12049
all 12050
spec 80 5909 1699
spec 12051 677 12052
spec 12045 11934 12053
refl 11962
law 12055
subst 12040 11962 12035 12054 12056
refl 12036
law 12058
subst 12039 12035 11962 12057 12059
addS 11943 11954
law 12061
subst 11960 12036 11963 12060 12062
subst 11960 11963 11939 12034 12063
+ 11945 193
= 11952 12065
= 1 11957
= 11957 1
* 168 3572
* 260 11933
* 12069 12070
* 683 11925
* 1 12072
= 12073 11950
* 304 11924
= 1 12075
= 12075 1
* 168 5
* 304 12078
* 304 17
* 306 12080
= 12081 730
refl 12079
law 12083
subst 12082 12078 260 1699 12084
+ 11582 1393
+ 9908 12086
+ 5 12087
= 1 12081
= 12081 1
+ 5 9908
* 4251 12091
* 4307 9891
= 12093 1
+ 12091 12086
+ 9891 1
+ 17 11274
= 12096 12097
spec 9173 9908 9174
spec 12098 12086 12099
* 51 12091
* 112 12091
+ 12101 12102
* 51 9891
* 127 9891
+ 12104 12105
= 12106 1
+ 12091 12102
+ 9891 12105
= 12109 12096
= 12105 1
+ 1393 11582
+ 1 5667
= 11242 12113
spec 15 1393 1699
spec 12114 11582 12115
* 112 9908
+ 148 12117
* 127 9886
+ 146 12119
= 12120 1
+ 1393 12117
+ 5667 12119
= 12123 11242
= 12119 1
* 5 518
* 17 3912
= 12127 70
refl 12126
law 12129
subst 12128 518 9886 10289 12130
* 1393 17
* 5667 1
* 17 3430
= 12133 12134
spec 11310 112 11311
spec 12135 17 12136
* 148 17
* 146 112
= 12139 1080
refl 12138
law 12141
subst 12140 148 1393 10617 12142
= 1 12139
* 146 1
* 127 70
= 12145 12146
spec 4198 5 4199
spec 12147 17 12148
subst 12144 12138 12117 12149 12142
subst 12125 12138 12132 12143 12150
subst 12125 12132 12126 12137 12151
subst 12125 12126 11582 12131 12152
refl 12122
law 12154
subst 12124 12117 11582 12153 12155
+ 1 12119
= 12120 12157
refl 12118
law 12159
subst 12158 148 1393 10617 12160
subst 12121 12122 12112 12156 12161
* 127 25
+ 146 3430
= 12163 12164
* 389 8
+ 4194 3435
= 12166 12167
all 12168
spec 74 112 1699
spec 12169 5 12170
spec 12165 9908 12171
subst 12111 12118 12112 12162 12172
subst 12111 12112 12086 12116 12173
refl 12108
law 12175
subst 12110 12102 12086 12174 12176
+ 1 12105
= 12106 12178
= 12104 1
* 51 9908
+ 245 12181
+ 1772 10663
= 12183 1
+ 5 12181
+ 17 10663
= 12186 25
spec 56 9908 1699
refl 12185
law 12189
subst 12187 12181 9908 12188 12190
+ 1 10663
= 12183 12192
refl 12182
law 12194
subst 12193 245 5 1788 12195
subst 12184 12185 12091 12191 12196
spec 10683 9908 10689
subst 12180 12182 12091 12197 12198
refl 12103
law 12200
subst 12179 12101 12091 12199 12201
subst 12107 12108 12095 12177 12202
spec 10783 12091 10784
subst 12094 12103 12095 12203 12204
subst 12094 12095 12088 12100 12205
* 4251 12078
* 4307 12080
= 12208 10781
= 12080 1
* 4249 5
* 4251 17
= 12212 1
+ 245 69
+ 1772 518
= 12215 1
+ 5 69
+ 17 518
= 12218 25
refl 12217
law 12220
subst 12219 69 9908 11483 12221
= 12215 11607
refl 12214
law 12224
subst 12223 245 5 1788 12225
subst 12216 12217 12091 12222 12226
= 10763 10766
spec 9434 17 9435
spec 12228 5 12229
subst 12213 12214 12091 12227 12230
= 12080 5498
refl 12078
law 12233
subst 12232 168 4249 4297 12234
subst 12210 12211 12091 12231 12235
refl 12207
law 12237
subst 12209 12078 12091 12236 12238
* 1 12080
= 12081 12240
subst 12241 304 4251 10263 12084
subst 12090 12207 12092 12239 12242
subst 12090 12092 12088 12206 12243
subst 12089 12079 12088 12244 12084
+ 5 1393
* 4249 12246
+ 17 5667
* 4251 12248
= 12249 1
+ 9908 11582
+ 12246 12251
+ 9886 11681
+ 12248 12253
= 12254 1
+ 1393 12251
+ 5 12256
+ 5667 12253
+ 17 12258
= 12259 25
= 12258 1
+ 9908 12112
+ 5667 11681
+ 9886 12263
= 12264 11274
refl 12262
law 12266
subst 12265 12112 12086 12116 12267
+ 5667 11274
+ 9886 11242
= 12269 12270
+ 935 8
+ 935 1
+ 5 12273
= 12272 12274
all 12275
spec 34 1393 1699
spec 12276 9908 12277
spec 12271 11582 12278
subst 12261 12262 12087 12268 12279
refl 12257
law 12281
subst 12260 12256 12087 12280 12282
+ 12248 1
+ 17 11242
= 12284 12285
spec 9173 1393 9174
spec 12286 12251 12287
subst 12255 12257 12088 12283 12288
* 51 12246
* 17 12246
+ 12290 12291
* 51 12248
* 112 12248
+ 12293 12294
= 12295 1
+ 12246 12291
+ 12248 12294
= 12298 12284
= 12294 1
+ 69 11717
* 112 5667
+ 518 12302
= 12303 1
+ 9908 11717
+ 9886 12302
= 12306 11274
= 12302 1
* 9908 112
spec 11348 112 11349
* 518 127
= 12311 3348
refl 11727
law 12313
subst 12312 69 9908 11483 12314
= 1 12311
spec 11625 112 11626
subst 12316 11727 11717 12317 12314
subst 12308 11727 12309 12315 12318
subst 12308 12309 11582 12310 12319
refl 12305
law 12321
subst 12307 11717 11582 12320 12322
+ 1 12302
= 12303 12324
refl 12301
law 12326
subst 12325 69 9908 11483 12327
subst 12304 12305 12251 12323 12328
* 112 25
+ 518 435
= 12330 12331
spec 10102 5 10103
spec 12332 1393 12333
subst 12300 12301 12251 12329 12334
refl 12297
law 12336
subst 12299 12291 12251 12335 12337
+ 1 12294
= 12295 12339
= 12293 1
+ 245 11385
* 51 5667
+ 1772 12343
= 12344 1
+ 5 11385
+ 17 12343
= 12347 25
spec 56 1393 1699
refl 12346
law 12350
subst 12348 11385 1393 12349 12351
+ 1 12343
= 12344 12353
refl 12342
law 12355
subst 12354 245 5 1788 12356
subst 12345 12346 12246 12352 12357
spec 10683 1393 10689
subst 12341 12342 12246 12358 12359
refl 12292
law 12361
subst 12340 12290 12246 12360 12362
subst 12296 12297 12252 12338 12363
spec 12228 12246 12229
subst 12250 12292 12252 12364 12365
subst 12250 12252 12088 12289 12366
* 4249 3572
* 4251 11924
= 12369 10763
= 11924 1
* 4251 5
* 4307 17
= 12373 1
+ 245 148
+ 1772 146
= 12376 1
+ 5 148
+ 17 146
= 12379 25
refl 12378
law 12381
subst 12380 148 1393 10617 12382
+ 1 146
= 12376 12384
refl 12375
law 12386
subst 12385 245 5 1788 12387
subst 12377 12378 12246 12383 12388
spec 10783 5 10784
subst 12374 12375 12246 12389 12390
= 11924 5498
refl 3572
law 12393
subst 12392 304 4251 10263 12394
subst 12371 12372 12246 12391 12395
refl 12368
law 12397
subst 12370 3572 12246 12396 12398
* 1 11924
= 12075 12400
refl 12069
law 12402
subst 12401 168 4249 4297 12403
subst 12077 12368 12247 12399 12404
subst 12077 12247 12088 12367 12405
subst 12077 12088 12079 12245 12406
subst 12077 12079 5908 12085 12407
subst 12076 12069 5908 12408 12403
* 7474 1
= 12410 11950
= 1 12072
= 12072 1
* 260 304
* 12414 5908
* 683 306
* 12416 7474
* 1 7474
= 12417 12418
* 683 1
= 12420 4073
spec 66 260 1699
spec 12421 304 12422
refl 12415
law 12424
subst 12419 12414 5908 12423 12425
= 1 12417
* 12416 1
* 683 730
= 12428 12429
* 280 5
* 12431 1
* 280 59
= 12432 12433
all 12434
spec 86 260 1699
spec 12435 304 12436
spec 12430 5908 12437
subst 12427 12415 12070 12438 12425
subst 12413 12415 11891 12426 12439
refl 12070
law 12441
subst 12412 12070 11891 12440 12442
refl 11892
law 12444
subst 12411 11891 12070 12443 12445
subst 12074 5908 12069 12409 12446
* 11924 1
* 6470 12448
* 12075 12420
= 12449 12450
* 6516 59
* 280 1
* 307 12453
= 12452 12454
all 12455
* 4894 59
* 1053 70
= 12457 12458
all 12459
all 12460
spec 524 168 1699
spec 12461 260 12462
spec 12456 3572 12463
spec 12451 11933 12464
subst 12068 12071 11892 12447 12465
refl 11954
law 12467
subst 12067 11954 11892 12466 12468
refl 11948
law 12470
subst 12066 11892 11954 12469 12471
subst 11953 11956 11939 12064 12472
+ 11945 1
= 11946 12474
refl 11944
law 12476
subst 12475 11890 11893 1699 12477
subst 11947 11948 11939 12473 12478
+ 11926 1
* 7475 12480
+ 11945 12042
= 12481 12482
* 11914 8
+ 11915 12048
= 12484 12485
all 12486
spec 74 5909 1699
spec 12487 11934 12488
spec 12483 1 12489
subst 11942 11944 11939 12479 12490
mp 11940 11941 12491
intro 12492
mp 11932 11936 12493
intro 12494
mp 11923 1699 12495
intro 12496
gen 12497
mp 11896 11912 12498
intro 12499
dne 12500
mp 11889 1699 12501
intro 12502
gen 12503
mp 11785 11880 12504
intro 12505
dne 12506
mp 11782 1699 12507
intro 12508
gen 12509
mp 218 1699 12510
intro 12511
dne 12512
intro 12513
intro 12514
intro 12515
intro 12516
gen 12517
gen 12518
gen 12519
gen 12520
mp 566 11772 12521
intro 12522
* 3912 69
= 12524 1
* 112 83
* 112 69
* 127 12527
= 12528 1
* 112 10201
* 146 148
= 1 12531
spec 12147 70 12148
refl 520
law 12534
subst 12532 520 12530 12533 12535
= 12528 3430
= 12527 1
* 17 148
= 1 12539
= 12539 1
= 12539 70
refl 10201
law 12543
subst 12542 70 5498 11334 12544
subst 12541 11715 11578 11736 12545
subst 12540 10201 11578 12546 12544
* 17 64
= 12117 1
* 1 69
= 12126 59
refl 12550
law 12552
subst 12551 69 9908 11483 12553
* 5498 5
spec 11326 5 11327
* 70 5
= 12138 5498
refl 12557
law 12559
subst 12558 70 5498 11334 12560
= 1 12138
spec 11309 5 11339
subst 12562 12557 12548 12563 12560
subst 12549 12557 12555 12561 12564
subst 12549 12555 12550 12556 12565
subst 12549 12550 11578 12554 12566
= 12527 435
refl 83
law 12569
subst 12568 59 64 11302 12570
subst 12538 12548 11578 12567 12571
subst 12538 11578 10201 12547 12572
refl 12526
law 12574
subst 12537 83 10201 12573 12575
subst 12529 12530 520 12536 12576
spec 10597 59 10598
subst 12525 12526 520 12577 12578
gen 12579
gen 12580
gen 12581
gen 12582
mp 525 12523 12583
intro 12584
spec 507 1 1699
mp 369 12586 1699
* 168 1
* 17 11208
s 12589
= 12588 12590
imp 12591 89
all 12592
imp 12593 89
s 59
* 6 12595
= 12596 511
spec 12592 12595 1699
s 64
* 193 12599
* 1 1
* 1 12601
s 12602
= 12600 12603
subst 3384 5 193 1699 3392
* 6 5
s 12606
* 6150 12607
= 12608 1
+ 12601 12602
+ 12601 12610
+ 12601 12611
+ 1 12612
+ 1 12613
+ 1 12614
+ 51 12615
+ 51 12616
* 193 193
* 193 12618
s 12619
* 6 6
* 6 12621
s 12622
= 1 12623
= 12623 1
+ 12616 51
+ 509 510
+ 509 12627
+ 509 12628
+ 5 12629
+ 5 12630
+ 5 12631
+ 51 12632
+ 12633 51
= 12634 1
+ 12615 51
+ 51 12636
+ 12632 51
+ 51 12638
= 12639 233
= 12638 1
+ 51 12614
+ 1 12642
spec 10719 12614 10721
+ 12614 51
+ 1 12645
+ 12631 51
+ 5 12647
= 12648 8
= 12647 1
+ 51 12613
+ 1 12651
spec 10719 12613 10721
+ 12613 51
+ 1 12654
+ 12630 51
+ 5 12656
= 12657 8
= 12656 1
+ 51 12612
+ 1 12660
spec 10719 12612 10721
+ 12612 51
+ 1 12663
+ 12629 51
+ 5 12665
= 12666 8
= 12665 1
+ 51 12611
+ 12601 12669
+ 509 233
+ 509 1
+ 51 12672
= 12671 12673
+ 11208 8
+ 11208 1
+ 5 12676
= 12675 12677
all 12678
spec 34 12601 1699
spec 12679 51 12680
spec 12674 12611 12681
+ 12611 51
+ 12601 12683
+ 12628 51
+ 509 12685
= 12686 12672
= 12685 1
+ 51 12610
+ 12601 12689
spec 12674 12610 12681
+ 12610 51
+ 12601 12692
+ 12627 51
+ 509 12694
= 12695 12672
= 12694 1
+ 51 12602
+ 12601 12698
spec 12674 12602 12681
+ 12602 51
+ 12601 12701
+ 510 51
+ 509 12703
= 12704 12672
+ 510 1
+ 1 510
= 12706 12707
spec 15 12602 1699
spec 12708 51 12709
refl 12702
law 12711
subst 12705 12701 12698 12710 12712
+ 12627 1
+ 509 12706
= 12714 12715
+ 11208 5
+ 12717 1
= 12718 12675
all 12719
spec 23 12601 1699
spec 12720 12602 12721
spec 12716 51 12722
subst 12697 12702 12699 12713 12723
subst 12697 12699 12689 12700 12724
refl 12693
law 12726
subst 12696 12692 12689 12725 12727
+ 12628 1
+ 509 12714
= 12729 12730
spec 12720 12610 12721
spec 12731 51 12732
subst 12688 12693 12690 12728 12733
subst 12688 12690 12669 12691 12734
refl 12684
law 12736
subst 12687 12683 12669 12735 12737
+ 12629 1
+ 509 12729
= 12739 12740
spec 12720 12611 12721
spec 12741 51 12742
subst 12668 12684 12670 12738 12743
subst 12668 12670 12660 12682 12744
refl 12664
law 12746
subst 12667 12663 12660 12745 12747
+ 12630 1
+ 5 12739
= 12749 12750
spec 22 12612 9215
spec 12751 51 12752
subst 12659 12664 12661 12748 12753
subst 12659 12661 12651 12662 12754
refl 12655
law 12756
subst 12658 12654 12651 12755 12757
+ 12631 1
+ 5 12749
= 12759 12760
spec 22 12613 9215
spec 12761 51 12762
subst 12650 12655 12652 12758 12763
subst 12650 12652 12642 12653 12764
refl 12646
law 12766
subst 12649 12645 12642 12765 12767
+ 12632 1
+ 5 12759
= 12769 12770
spec 22 12614 9215
spec 12771 51 12772
subst 12641 12646 12643 12768 12773
subst 12641 12643 12616 12644 12774
refl 12637
law 12776
subst 12640 12636 12616 12775 12777
+ 12633 1
+ 51 12769
= 12779 12780
spec 11257 12615 11258
spec 12781 51 12782
subst 12635 12637 12617 12778 12783
s 12616
= 1 12634
+ 12616 0
s 12787
+ 12633 0
s 12789
= 12790 193
add0 12616
law 12792
refl 12788
law 12794
subst 12791 12787 12616 12793 12795
addS 12616 0
law 12797
subst 12635 12788 12785 12796 12798
refl 12626
law 12800
subst 12786 12626 12785 12799 12801
= 12623 193
= 12622 1
+ 1 12601
+ 1 12805
+ 51 12806
* 233 12807
+ 5 509
+ 5 12809
+ 51 12810
* 9430 12811
= 12812 1
+ 1 12611
+ 12807 12814
+ 5 12628
+ 12811 12816
= 12817 1
+ 12806 12814
+ 51 12819
+ 12810 12816
+ 51 12821
= 12822 233
= 12821 1
+ 12805 12814
+ 1 12825
+ 12809 12816
+ 5 12827
= 12828 8
= 12827 1
+ 12601 12814
+ 1 12831
+ 509 12816
+ 5 12833
= 12834 8
+ 509 8
+ 5 12672
= 12836 12837
spec 12679 1 12680
spec 12838 12611 12839
refl 12832
law 12841
subst 12835 12831 12613 12840 12842
+ 12809 1
= 12844 12837
spec 22 12601 9215
spec 12845 12814 12846
subst 12830 12832 12614 12843 12847
refl 12826
law 12849
subst 12829 12825 12614 12848 12850
+ 12810 1
+ 5 12844
= 12852 12853
spec 22 12805 9215
spec 12854 12814 12855
subst 12824 12826 12615 12851 12856
refl 12820
law 12858
subst 12823 12819 12615 12857 12859
+ 12811 1
+ 51 12852
= 12861 12862
spec 11257 12806 11258
spec 12863 12814 12864
subst 12818 12820 12616 12860 12865
* 51 12807
* 1 12807
+ 12867 12868
* 51 12811
* 5 12811
+ 12870 12871
= 12872 1
+ 12807 12868
+ 12811 12871
= 12875 12861
= 12871 1
* 1 12806
+ 52 12878
* 5 12810
+ 9266 12880
= 12881 1
+ 1 12878
+ 5 12880
= 12884 8
= 12880 1
* 1 12805
+ 12601 12887
* 5 12809
+ 509 12889
= 12890 12672
* 5 8
+ 509 59
= 12892 12893
spec 73 1 9319
spec 12894 12601 12895
refl 12888
law 12897
subst 12891 12887 12610 12896 12898
spec 12894 12805 12895
subst 12886 12888 12611 12899 12900
refl 12883
law 12902
subst 12885 12878 12611 12901 12903
+ 1 12880
= 12881 12905
refl 12879
law 12907
subst 12906 52 1 9327 12908
subst 12882 12883 12814 12904 12909
spec 9334 12806 9335
subst 12877 12879 12814 12910 12911
refl 12874
law 12913
subst 12876 12868 12814 12912 12914
+ 1 12871
= 12872 12916
= 12870 1
* 51 12806
+ 11382 12919
* 51 12810
+ 11382 12921
= 12922 1
+ 51 12919
+ 51 12921
= 12925 233
= 12921 1
* 51 12805
+ 55 12928
* 51 12809
+ 245 12930
= 12931 1
+ 1 12928
+ 5 12930
= 12934 8
= 12930 1
* 51 12601
+ 55 12937
* 51 509
+ 245 12939
= 12940 1
+ 1 12937
+ 5 12939
= 12943 8
spec 56 12601 1699
refl 12942
law 12946
subst 12944 12937 12601 12945 12947
+ 1 12939
= 12940 12949
refl 12938
law 12951
subst 12950 55 1 9816 12952
subst 12941 12942 12805 12948 12953
spec 10687 1 10688
spec 10686 12601 12955
subst 12936 12938 12805 12954 12956
refl 12933
law 12958
subst 12935 12928 12805 12957 12959
+ 1 12930
= 12931 12961
refl 12929
law 12963
subst 12962 55 1 9816 12964
subst 12932 12933 12806 12960 12965
spec 10686 12805 12955
subst 12927 12929 12806 12966 12967
refl 12924
law 12969
subst 12926 12919 12806 12968 12970
+ 1 12921
= 12922 12972
refl 12920
law 12974
subst 12973 11382 51 11397 12975
subst 12923 12924 12807 12971 12976
spec 11404 12806 11405
subst 12918 12920 12807 12977 12978
refl 12869
law 12980
subst 12917 12867 12807 12979 12981
subst 12873 12874 12815 12915 12982
spec 9434 1 9435
spec 9433 12807 12984
subst 12813 12869 12815 12983 12985
subst 12813 12815 12616 12866 12986
* 233 12618
* 9430 12621
= 12989 9431
= 12621 1
* 233 233
* 9430 9430
= 12993 1
+ 233 12805
spec 11256 12805 11846
* 1 233
+ 11402 12997
* 51 9430
* 5 9430
+ 12999 13000
= 13001 1
+ 233 12997
+ 9430 13000
= 13004 11255
= 13000 1
+ 52 12601
+ 9266 509
+ 1 509
= 13008 13009
refl 13007
law 13011
subst 13010 52 1 9327 13012
spec 9334 1 9335
subst 13006 13007 12805 13013 13014
refl 13003
law 13016
subst 13005 12997 12805 13015 13017
+ 1 13000
= 13001 13019
= 12999 1
+ 11382 245
= 13022 1
+ 51 55
+ 51 245
= 13025 233
refl 13024
law 13027
subst 13026 55 1 9816 13028
+ 1 245
= 13022 13030
refl 11403
law 13032
subst 13031 11382 51 11397 13033
subst 13023 13024 233 13029 13034
spec 11404 1 11405
subst 13021 11403 233 13035 13036
refl 12998
law 13038
subst 13020 11402 233 13037 13039
subst 13002 13003 12995 13018 13040
spec 9433 233 12984
subst 12994 12998 12995 13041 13042
subst 12994 12995 12807 12996 13043
* 233 193
* 9430 6
= 13046 9431
refl 13045
law 13048
subst 13047 193 233 11869 13049
* 1 6
= 12621 13051
refl 12618
law 13053
subst 13052 193 233 11869 13054
subst 12991 13045 12992 13050 13055
subst 12991 12992 12807 13044 13056
refl 12988
law 13058
subst 12990 12618 12807 13057 13059
* 1 12621
= 12622 13061
refl 12619
law 13063
subst 13062 193 233 11869 13064
subst 12804 12988 12808 13060 13065
subst 12804 12808 12616 12987 13066
refl 12620
law 13068
subst 12803 12619 12616 13067 13069
subst 12625 12785 12626 12802 13070
subst 12625 12626 12617 12784 13071
subst 12624 12620 12617 13072 13069
+ 51 233
+ 51 12805
* 13074 13075
+ 51 9430
+ 51 12809
* 13077 13078
= 13079 1
+ 1 12814
+ 51 13081
+ 13075 13082
+ 5 12816
+ 51 13084
+ 13078 13085
= 13086 1
+ 12805 13082
+ 51 13088
+ 12809 13085
+ 51 13090
= 13091 233
= 13090 1
+ 12601 13082
+ 1 13094
+ 509 13085
+ 5 13096
= 13097 8
= 13096 1
+ 12601 13081
+ 51 13100
+ 509 13084
+ 51 13102
= 13103 233
= 13102 1
spec 12838 12814 12839
subst 13105 12832 12614 12843 13106
refl 13101
law 13108
subst 13104 13100 12614 13107 13109
spec 12674 13081 12681
subst 13099 13101 12642 13110 13111
refl 13095
law 13113
subst 13098 13094 12642 13112 13114
spec 12845 13082 12846
subst 13093 13095 12643 13115 13116
subst 13093 12643 12616 12644 13117
refl 13089
law 13119
subst 13092 13088 12616 13118 13120
+ 13078 1
+ 51 12844
= 13122 13123
spec 11257 12805 11258
spec 13124 13082 13125
subst 13087 13089 12617 13121 13126
* 51 13075
* 233 13075
+ 13128 13129
* 51 13078
* 9430 13078
+ 13131 13132
= 13133 1
+ 13075 13129
+ 13078 13132
= 13136 13122
= 13132 1
+ 1 12610
+ 13075 13139
+ 5 12627
+ 13078 13141
= 13142 1
+ 12805 13139
+ 51 13144
+ 12809 13141
+ 51 13146
= 13147 233
= 13146 1
+ 12601 13139
+ 1 13150
+ 509 13141
+ 5 13152
= 13153 8
spec 12838 12610 12839
refl 13151
law 13156
subst 13154 13150 12814 13155 13157
spec 12845 13139 12846
subst 13149 13151 13081 13158 13159
refl 13145
law 13161
subst 13148 13144 13081 13160 13162
spec 13124 13139 13125
subst 13143 13145 13082 13163 13164
* 1 13075
+ 13128 13166
* 5 13078
+ 13131 13168
= 13169 1
+ 13075 13166
+ 13078 13168
= 13172 13122
= 13168 1
+ 52 12887
+ 9266 12889
= 13176 1
+ 1 12887
+ 5 12889
= 13179 8
refl 13178
law 13181
subst 13180 12887 12610 12896 13182
+ 1 12889
= 13176 13184
refl 13175
law 13186
subst 13185 52 1 9327 13187
subst 13177 13178 13139 13183 13188
spec 9334 12805 9335
subst 13174 13175 13139 13189 13190
refl 13171
law 13192
subst 13173 13166 13139 13191 13193
+ 1 13168
= 13169 13195
= 13131 1
+ 11382 12928
+ 11382 12930
= 13199 1
+ 51 12928
+ 51 12930
= 13202 233
refl 13201
law 13204
subst 13203 12928 12805 12957 13205
= 13199 12961
refl 13198
law 13208
subst 13207 11382 51 11397 13209
subst 13200 13201 13075 13206 13210
spec 11404 12805 11405
subst 13197 13198 13075 13211 13212
refl 13167
law 13214
subst 13196 13128 13075 13213 13215
subst 13170 13171 13140 13194 13216
spec 9433 13075 12984
subst 13138 13167 13140 13217 13218
subst 13138 13140 13082 13165 13219
refl 13135
law 13221
subst 13137 13129 13082 13220 13222
+ 1 13132
= 13133 13224
refl 13130
law 13226
subst 13225 13128 13075 13213 13227
subst 13134 13135 13083 13223 13228
* 13077 1
+ 55 9431
= 13230 13231
spec 9434 233 9435
spec 13232 13075 13233
subst 13080 13130 13083 13229 13234
subst 13080 13083 12617 13127 13235
* 193 1
s 13237
* 13074 13238
* 13077 12607
= 13240 13230
= 12607 1
+ 12805 51
+ 12809 51
= 13244 1
+ 51 12601
+ 1 13246
spec 10719 12601 10721
+ 12601 51
+ 1 13249
+ 509 51
+ 5 13251
= 13252 8
= 12672 13009
spec 15 12601 1699
spec 13254 51 13255
refl 13250
law 13257
subst 13253 13249 13246 13256 13258
spec 12845 51 12846
subst 13245 13250 13247 13259 13260
subst 13245 13247 13075 13248 13261
s 12805
= 1 13244
+ 12805 0
s 13265
+ 12809 0
s 13267
= 13268 193
add0 12805
law 13270
refl 13266
law 13272
subst 13269 13265 12805 13271 13273
addS 12805 0
law 13275
subst 13245 13266 13263 13274 13276
refl 13243
law 13278
subst 13264 13243 13263 13277 13279
= 12607 193
= 12606 1
* 233 1
* 9430 5
= 13284 1
+ 55 12601
+ 245 509
= 13287 13009
refl 13286
law 13289
subst 13288 55 1 9816 13290
spec 9433 1 12984
subst 13285 13286 12805 13291 13292
= 12606 64
refl 13237
law 13295
subst 13294 193 233 11869 13296
subst 13282 13283 12805 13293 13297
refl 13238
law 13299
subst 13281 13237 12805 13298 13300
subst 13242 13263 13243 13280 13301
subst 13242 13243 13075 13262 13302
refl 13239
law 13304
subst 13241 13238 13075 13303 13305
* 1 12607
= 12608 13307
s 193
= 6150 1
+ 233 51
+ 9430 51
= 13312 1
+ 51 11850
+ 51 11821
= 13315 233
refl 13314
law 13317
subst 13316 11850 233 11852 13318
spec 11256 51 11846
subst 13313 13314 13074 13319 13320
s 233
= 1 13312
+ 233 0
s 13324
+ 9430 0
s 13326
= 13327 193
add0 233
law 13329
refl 13325
law 13331
subst 13328 13324 233 13330 13332
addS 233 0
law 13334
subst 13313 13325 13322 13333 13335
refl 13311
law 13337
subst 13323 13311 13322 13336 13338
= 6150 193
refl 13309
law 13341
subst 13340 193 233 11869 13342
subst 13310 13322 13311 13339 13343
subst 13310 13311 13074 13321 13344
* 13309 13238
refl 13346
law 13347
subst 13308 13309 13074 13345 13348
subst 12609 13239 13076 13306 13349
subst 12609 13076 12617 13236 13350
subst 12609 12617 12620 13073 13351
subst 12604 193 5 12605 13352
mp 12597 12598 13353
intro 13354
mp 12594 1699 13355
intro 13356
gen 13357
mp 196 12587 13358
intro 13359
dne 13360
intro 13361
gen 13362
mp 517 12585 13363
intro 13364
spec 198 1 1699
mp 369 3260 1699
mp 2428 13367 3270
intro 13368
mp 192 13366 13369
intro 13370
gen 13371
mp 508 13365 13372
intro 13373
imp 495 89
all 13375
= 7864 17
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 775 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
* 193 5
spec 485 13387 1699
spec 13386 17 13388
imp 783 89
all 13390
imp 13391 89
spec 13390 1 1699
imp 7871 783
* 546 1
+ 13395 5
= 13396 260
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 5632 13401
imp 13402 89
imp 13403 5641
all 13404
= 488 683
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 270 13410
imp 13411 89
= 683 272
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 270 13417
imp 13418 89
imp 13412 13419
all 13420
all 13421
spec 499 112 1699
spec 13422 17 13423
spec 13405 5 13424
spec 13394 1 13425
mp 495 13426 1699
mp 279 13393 13427
intro 13428
mp 13392 1699 13429
intro 13430
gen 13431
mp 13376 13389 13432
intro 13433
dne 13434
gen 13435
gen 13436
gen 13437
mp 506 13374 13438
intro 13439
mp 494 1699 8010
intro 13441
dne 13442
mp 270 1699 13443
mp 492 1699 1699
intro 13445
intro 13446
mp 494 1699 13447
intro 13448
dne 13449
spec 629 1 1699
= 389 1
= 1 8023
subst 13453 488 127 1699 8034
subst 13452 488 272 8035 13454
mp 273 13451 13455
intro 13456
mp 631 1699 13457
intro 13458
gen 13459
mp 491 13450 13460
intro 13461
dne 13462
mp 276 13444 13463
intro 13464
intro 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 500 13440 13470
intro 13471
= 474 168
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 472 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 484 13482
all 13483
= 7 168
imp 13485 89
all 13486
imp 13487 89
+ 12588 5
= 13489 0
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
ind 484
+ 58 0
= 13501 0
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 425 13506
imp 13507 89
spec 13497 0 1699
mp 425 1699 11787
* 193 0
+ 13511 0
= 13512 0
spec 13503 0 1699
* 6 0
+ 13515 0
= 13516 1
mul0 193
law 13518
add0 13511
law 13520
subst 13517 13511 0 13519 13521
mp 13513 13514 13522
intro 13523
mp 13505 13510 13524
intro 13525
mp 13508 13509 13526
intro 13527
mp 13499 13500 13528
+ 730 5
= 13530 304
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 10883 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
mp 478 1699 1699
intro 13541
intro 13542
mp 480 1699 13543
intro 13544
dne 13545
+ 8072 5
= 13547 306
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 10970 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
= 6 304
imp 13558 89
= 5847 306
imp 13560 89
all 13561
imp 13562 89
+ 730 168
= 13564 304
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13563 13569
imp 13570 89
spec 13555 6 1699
imp 11820 89
= 5852 5
imp 13574 89
all 13575
imp 13576 89
imp 13573 13577
imp 2281 13578
spec 210 6 1699
spec 13579 304 13580
mp 7201 13581 1699
mp 13559 13582 1699
mp 13563 1699 13583
+ 473 6
= 13585 168
spec 13566 1 1699
+ 307 168
= 13588 1
s 474
s 8056
= 13591 193
refl 13590
law 13593
subst 13592 474 17 1699 13594
addS 473 5
law 13596
subst 13589 13590 168 13595 13597
mp 13586 13587 13598
intro 13599
mp 13568 13584 13600
intro 13601
mp 13571 13572 13602
intro 13603
mp 13557 1699 13604
intro 13605
+ 730 0
= 13607 304
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 8789 13612
imp 13613 89
spec 13555 0 1699
spec 425 112 1699
mp 8789 1699 13616
* 304 193
+ 13618 0
= 13619 168
spec 13609 193 1699
+ 8491 0
= 13622 1
+ 473 304
= 8336 1
+ 64 1
+ 64 168
= 13626 13627
= 1 306
= 1 168
refl 6
law 13631
subst 13630 6 304 1699 13632
refl 304
law 13634
subst 13629 304 6 13633 13635
+ 58 6
refl 13637
law 13638
subst 13628 6 304 13636 13639
subst 13625 13585 168 13598 13640
mulS 304 1
law 13642
add0 13618
law 13644
subst 13623 13618 13624 13643 13645
subst 13623 13624 168 13641 13646
mp 13620 13621 13647
intro 13648
mp 13611 13617 13649
intro 13650
mp 13614 13615 13651
intro 13652
mp 13557 1699 13653
intro 13654
mp 13559 13606 13655
intro 13656
dne 13657
mp 13557 1699 13658
intro 13659
gen 13660
mp 477 13546 13661
intro 13662
dne 13663
intro 13664
mp 480 1699 8226
intro 13666
dne 13667
mp 472 13665 13668
mp 13540 1699 13669
intro 13670
gen 13671
mp 483 1699 13672
intro 13673
dne 13674
intro 13675
gen 13676
mp 13484 13529 13677
gen 13678
mp 486 13472 13679
intro 13680
= 8 304
imp 13682 89
all 13683
imp 13684 89
imp 13685 454
imp 369 13686
all 13687
imp 13688 458
imp 13689 89
imp 13690 89
imp 369 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 466 13696
all 13697
imp 1392 454
imp 369 13699
all 13700
imp 13701 200
imp 13702 89
imp 13703 89
imp 369 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
ind 466
= 59 168
imp 13711 89
all 13712
imp 13713 89
imp 1392 13714
imp 369 13715
all 13716
imp 102 89
imp 13717 13718
imp 13719 89
imp 13720 89
imp 425 13721
imp 13722 89
spec 13707 193 1699
spec 181 0 1699
spec 2970 1 2971
spec 2969 0 13726
mp 369 13727 1699
mp 1392 13728 1699
mp 1388 13725 13729
intro 13730
dne 13731
intro 13732
intro 13733
gen 13734
mp 13717 1699 13735
mp 102 13736 7846
intro 13737
mp 13720 13510 13738
intro 13739
mp 13723 13724 13740
intro 13741
mp 13709 13710 13742
= 8 306
imp 13744 89
all 13745
imp 13746 89
imp 13747 454
imp 369 13748
all 13749
imp 794 89
imp 13750 13751
imp 13752 89
imp 13753 89
imp 369 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
* 5 168
= 233 13760
imp 13761 89
all 13762
imp 13763 89
* 17 304
= 59 13765
imp 13766 89
all 13767
imp 13768 89
imp 13685 13769
imp 369 13770
all 13771
= 113 13760
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13772 13777
imp 13778 89
imp 13779 89
imp 13764 13780
imp 13781 89
spec 13757 13051 1699
= 233 168
imp 13784 89
all 13785
imp 13786 89
spec 432 6 3394
mp 369 13788 1699
spec 425 5 1699
mp 13787 13789 13790
mp 13764 1699 13791
imp 13630 89
= 70 112
imp 13794 89
all 13795
imp 13796 89
= 70 148
imp 13798 89
all 13799
imp 13800 89
imp 13797 13801
spec 446 1 1699
spec 445 5 13803
spec 13802 168 13804
imp 533 581
imp 369 13806
spec 13807 1 1699
mp 369 13808 1699
spec 448 17 11090
spec 209 168 11088
mp 13685 13811 1699
mp 13793 13812 1699
mp 472 13810 13813
mp 337 13809 13814
mp 454 13805 13815
mp 13769 1699 13816
intro 13817
= 64 13760
spec 13767 5 1699
= 5498 13765
subst 2458 1 168 1699 2529
* 1 304
= 473 13823
spec 66 168 1699
spec 13824 5 13825
subst 13821 168 1 13822 13826
mp 13819 13820 13827
intro 13828
mp 13769 1699 13829
intro 13830
mp 13793 13818 13831
intro 13832
dne 13833
intro 13834
intro 13835
gen 13836
mp 13772 1699 13837
= 8 13760
imp 13839 89
all 13840
imp 13841 89
spec 6991 1 6992
spec 8730 13051 13843
mp 121 13844 1699
spec 375 1 1699
spec 374 6 13846
mp 13787 13847 13790
mp 13842 13845 13848
mp 13776 13838 13849
intro 13850
mp 13779 13792 13851
intro 13852
mp 13782 13783 13853
intro 13854
intro 13855
mp 121 1699 1699
intro 13857
intro 13858
mp 459 1699 13859
intro 13860
dne 13861
mp 121 13856 13862
intro 13863
mp 457 1699 1699
intro 13865
intro 13866
mp 459 1699 13867
intro 13868
dne 13869
mp 457 13864 13870
intro 13871
mp 460 1699 1699
intro 13873
intro 13874
mp 462 1699 13875
intro 13876
dne 13877
mp 460 13872 13878
intro 13879
mp 462 1699 7158
intro 13881
dne 13882
mp 369 13880 13883
intro 13884
mp 463 13885 1699
mp 13759 1699 13886
intro 13887
gen 13888
mp 465 1699 13889
intro 13890
dne 13891
intro 13892
gen 13893
mp 13698 13743 13894
gen 13895
mp 468 13681 13896
intro 13897
+ 4277 1
= 13899 11821
imp 13900 89
all 13901
imp 13902 89
= 4332 18
imp 13904 89
all 13905
imp 13906 89
imp 13907 8728
all 13908
spec 166 5 1699
spec 13909 1 13910
spec 164 51 13911
= 169 11821
imp 13913 89
all 13914
imp 13915 89
= 13899 168
imp 13917 89
all 13918
imp 13919 89
+ 4282 1
= 13921 304
imp 13922 89
all 13923
imp 13924 89
= 13921 5
imp 13926 89
all 13927
imp 13928 89
imp 2281 13929
imp 13925 13930
+ 4319 1
= 13932 17
imp 13933 89
all 13934
imp 13935 89
= 13932 5
imp 13937 89
all 13938
imp 13939 89
imp 108 13940
imp 13936 13941
all 13942
spec 125 11821 1699
spec 13943 6 13944
spec 13931 11850 13945
= 11821 6
imp 11824 13929
spec 110 11821 1699
spec 13948 6 13949
subst 13630 6 9430 11839 13632
subst 11824 9430 6 13951 11822
mp 13947 13950 13952
mp 13920 13946 13953
= 7 11821
imp 13955 89
all 13956
imp 13957 89
= 305 168
imp 13959 89
all 13960
imp 13961 89
imp 186 2281
imp 13962 13963
spec 5091 193 5092
spec 13964 11850 13965
mp 173 13966 1699
= 193 11850
imp 11849 186
spec 110 193 1699
spec 13969 11850 13970
subst 11853 11850 233 11852 11867
subst 11849 233 11850 13972 11869
mp 13968 13971 13973
mp 13958 13967 13974
mp 13916 13954 13975
mp 13903 13912 13976
intro 13977
gen 13978
gen 13979
mp 450 13898 13980
intro 13981
= 3430 518
imp 13983 89
all 13984
imp 13985 89
* 112 64
= 13987 69
spec 13984 64 1699
* 127 9908
= 13990 1
* 435 5
* 3505 17
= 13993 5498
refl 13992
law 13995
subst 13994 435 17 1699 13996
= 1 13993
spec 4193 5 4200
subst 13998 13992 13987 13999 13996
subst 13991 13992 69 13997 14000
mp 13988 13989 14001
intro 14002
mp 13986 1699 14003
intro 14004
gen 14005
mp 438 1699 14006
intro 14007
dne 14008
intro 14009
gen 14010
gen 14011
gen 14012
mp 447 13982 14013
intro 14014
+ 11382 1
= 14016 69
imp 14017 89
all 14018
imp 14019 89
= 233 11382
imp 14021 89
all 14022
imp 14023 89
= 14016 5
imp 14025 89
all 14026
imp 14027 89
imp 14028 369
imp 14024 14029
spec 2970 11382 2971
spec 14030 59 14031
= 51 11382
= 51 1
imp 14034 369
spec 110 51 1699
spec 14035 11382 14036
= 1 11382
refl 11382
law 14039
subst 14038 11382 51 11397 14040
mp 14033 14037 14041
mp 14024 14032 14042
= 14016 148
imp 14044 89
all 14045
imp 14046 89
imp 369 14047
imp 658 14048
= 8800 3505
imp 14050 89
all 14051
imp 14052 89
imp 108 14053
imp 529 14054
all 14055
spec 8815 5 8816
spec 14056 51 14057
spec 14049 1 14058
mp 237 14059 1699
mp 369 14060 1699
mp 14020 14043 14061
intro 14062
intro 14063
gen 14064
gen 14065
mp 434 14015 14066
intro 14067
imp 97 425
spec 175 0 1699
spec 14069 1 14070
mp 97 14071 10865
gen 14072
mp 426 14068 14073
intro 14074
= 51 252
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 250 14080
imp 14081 89
= 51 272
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 270 14087
imp 14088 89
s 338
+ 14090 1
= 14091 286
imp 14092 89
all 14093
imp 14094 89
+ 291 338
= 51 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14095 14101
imp 14102 89
imp 14089 14103
imp 388 14104
all 14105
all 14106
imp 14082 89
imp 14107 14108
imp 14109 89
imp 14110 89
imp 14082 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
spec 418 51 1699
s 11382
= 228 14118
imp 14119 89
all 14120
imp 14121 89
* 1 14118
+ 14123 51
= 51 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14122 14129
imp 14130 89
* 168 51
s 14132
= 7 14133
imp 14134 89
all 14135
imp 14136 89
* 1 14133
+ 14138 5
= 51 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14137 14144
imp 14145 89
s 1393
+ 14147 1
* 284 51
s 14149
= 14148 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 1393
= 51 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
imp 14146 14163
imp 388 14164
all 14165
all 14166
imp 14131 89
imp 14167 14168
imp 14169 89
imp 14170 89
imp 14131 14171
imp 14172 89
spec 14114 51 1699
+ 227 0
= 14175 14118
spec 14120 0 1699
= 14175 1
+ 51 51
= 1 14118
= 14118 1
= 1 14179
= 14179 1
+ 51 0
s 14184
= 14185 193
add0 51
law 14187
refl 14185
law 14189
subst 14186 14184 51 14188 14190
addS 51 0
law 14192
subst 14183 14185 227 14191 14193
refl 14179
law 14195
subst 14182 14179 227 14194 14196
= 14118 193
refl 14118
law 14199
subst 14198 11382 51 11397 14200
subst 14181 227 14179 14197 14201
subst 14180 14118 14179 14202 14200
+ 14179 0
add0 14179
law 14205
= 14175 11855
refl 14175
law 14208
subst 14207 227 14179 14197 14209
subst 14178 14204 14179 14206 14210
subst 14178 14179 14118 14203 14211
mp 14176 14177 14212
intro 14213
mp 14122 1699 14214
* 0 14118
+ 14216 51
= 51 14217
spec 14126 0 1699
= 1 14217
= 14217 1
+ 0 51
spec 3 51 1699
= 14217 11850
= 14216 1
* 0 14179
spec 49 14179 1699
= 14216 48
refl 14216
law 14229
subst 14228 14118 14179 14202 14230
subst 14225 14226 0 14227 14231
refl 14217
law 14233
subst 14224 14216 0 14232 14234
subst 14221 14222 51 14223 14235
subst 14220 14217 51 14236 14234
mp 14218 14219 14237
intro 14238
mp 14128 14215 14239
intro 14240
mp 14131 1699 14241
mp 14167 1699 7257
mp 14131 14243 14241
intro 14244
mp 14170 14242 14245
intro 14246
mp 14173 14174 14247
intro 14248
mp 14116 14117 14249
intro 14250
gen 14251
mp 421 14075 14252
intro 14253
+ 148 1
= 14255 17
imp 14256 89
all 14257
imp 14258 89
= 113 148
imp 14260 89
all 14261
imp 14262 89
= 128 146
imp 14264 89
all 14265
imp 14266 89
= 147 5
imp 14268 89
all 14269
imp 14270 89
imp 14271 794
imp 14267 14272
spec 6991 70 6992
spec 14273 5 14274
= 128 3505
imp 14276 89
all 14277
imp 14278 89
imp 369 14279
spec 375 17 1699
spec 14280 1 14281
spec 2431 1 2432
mp 97 14283 10865
subst 191 0 1 1699 1757
mp 191 1699 14285
intro 14286
mp 2429 14284 14287
mp 369 14282 14288
mp 14263 14275 14289
= 148 1
imp 14291 14271
spec 110 70 1699
spec 14292 5 14293
mp 377 14294 1699
mp 14259 14290 14295
intro 14296
* 17 0
mul0 17
law 14299
= 148 435
refl 70
law 14302
subst 14301 1 0 1699 14303
subst 14291 14298 0 14300 14304
= 1 148
subst 14306 70 5 1699 14303
subst 1812 70 0 14305 14307
mp 243 1699 14308
intro 14309
mp 192 14297 14310
mp 117 1699 14311
intro 14312
gen 14313
mp 379 1699 14314
intro 14315
dne 14316
intro 14317
intro 14318
gen 14319
gen 14320
mp 384 14254 14321
intro 14322
+ 9269 1
= 14324 69
imp 14325 89
all 14326
imp 14327 89
= 25 9269
imp 14329 89
all 14330
imp 14331 89
= 113 10089
imp 14333 89
all 14334
imp 14335 89
+ 10089 1
= 14337 5
imp 14338 89
all 14339
imp 14340 89
imp 14341 121
imp 14336 14342
spec 8731 9266 8732
spec 14343 59 14344
= 5 9266
imp 1812 121
spec 110 5 1699
spec 14347 9266 14348
= 1 9269
refl 9266
law 14351
subst 14350 9266 5 3991 14352
mp 14346 14349 14353
mp 14332 14345 14354
= 14337 148
imp 14356 89
all 14357
imp 14358 89
imp 369 14359
imp 10905 14360
= 147 3505
imp 14362 89
all 14363
imp 14364 89
imp 108 14365
imp 8781 14366
all 14367
= 1277 112
imp 14369 89
all 14370
imp 14371 89
* 389 17
+ 14373 1
= 14374 148
imp 14375 89
all 14376
imp 14377 89
imp 108 14378
imp 14372 14379
all 14380
all 14381
spec 157 5 1699
spec 14382 5 14383
spec 14368 51 14384
spec 14361 1 14385
mp 7193 14386 7195
mp 369 14387 1699
mp 14328 14355 14388
intro 14389
gen 14390
gen 14391
mp 376 14323 14392
intro 14393
mp 356 1699 1699
intro 14395
intro 14396
mp 358 1699 14397
intro 14398
dne 14399
mp 353 1699 1699
intro 14401
intro 14402
mp 355 14400 14403
intro 14404
dne 14405
mp 232 14406 1699
mp 237 14407 1699
intro 14408
intro 14409
intro 14410
gen 14411
gen 14412
gen 14413
mp 365 14394 14414
intro 14415
mp 186 1699 8572
intro 14417
dne 14418
intro 14419
gen 14420
gen 14421
mp 226 14416 14422
intro 14423
imp 2458 89
spec 209 5 11088
imp 458 337
spec 206 5 1699
spec 14427 1 14428
mp 200 14429 1699
mp 204 14426 14430
spec 14347 1 14348
subst 2458 1 5 1699 2529
mp 104 14432 14433
mp 108 1699 14434
intro 14435
mp 14425 14431 14436
intro 14437
gen 14438
gen 14439
mp 222 14424 14440
intro 14441
spec 5091 1 5092
spec 10859 5 14443
spec 6131 1 6132
mp 108 14445 1699
mp 187 14446 1699
mp 186 14444 14447
mp 204 14448 1699
mp 7238 7239 14449
intro 14450
dne 14451
intro 14452
intro 14453
gen 14454
gen 14455
mp 215 14442 14456
intro 14457
mp 192 13366 1699
spec 2320 1 1699
+ 306 5
= 14461 1
= 1 133
refl 135
law 14464
subst 14463 135 17 1699 14465
subst 4770 17 135 14466 4778
= 14461 128
+ 51 4278
+ 112 193
+ 127 6
= 1 14471
= 14471 1
+ 127 9430
= 14474 1
+ 51 4331
= 14476 233
spec 9660 1 9661
refl 4310
law 14479
subst 14477 113 4278 14478 14480
+ 127 233
+ 51 128
= 14482 14483
spec 9672 51 9673
spec 14484 1 14485
subst 14475 4310 14469 14481 14486
= 14471 128
refl 14470
law 14489
subst 14488 193 233 11869 14490
subst 14473 4309 14469 14487 14491
subst 14472 14470 14469 14492 14490
+ 4251 1
+ 4307 5
= 14495 1
+ 4307 1
= 14497 14483
spec 11257 112 11258
spec 14498 1 14499
subst 14496 4310 14469 14481 14500
= 14461 13
refl 305
law 14503
subst 14502 304 4251 10263 14504
subst 14462 14494 14469 14501 14505
subst 14462 14469 14470 14493 14506
subst 14468 193 5 12605 14507
subst 14462 135 17 14467 14508
mp 1356 14460 14509
intro 14510
mp 2322 1699 14511
intro 14512
gen 14513
mp 196 14459 14514
intro 14515
dne 14516
mp 1359 1699 14517
intro 14518
= 112 113
subst 14520 0 1 3270 4030
subst 5374 25 5 1699 14521
mp 37 1699 14522
intro 14523
dne 14524
mp 1359 1699 14525
intro 14526
mp 192 14519 14527
intro 14528
dne 14529
mp 1359 1699 14530
intro 14531
gen 14532
mp 107 1699 14533
intro 14534
dne 14535
intro 14536
intro 14537
gen 14538
gen 14539
mp 211 14458 14540
intro 14541
= 8 168
imp 14543 89
all 14544
imp 14545 89
imp 223 14546
all 14547
imp 206 14548
all 14549
imp 97 89
imp 14551 1392
all 14552
ind 206
mp 97 1699 10865
intro 14555
dne 14556
intro 14557
gen 14558
mp 14553 14554 14559
= 25 304
imp 14561 89
all 14562
imp 14563 89
spec 175 1 1699
spec 174 17 14565
imp 13751 533
spec 14567 1 1699
= 722 6
imp 14569 89
all 14570
imp 14571 89
imp 794 14572
spec 175 17 1699
spec 14573 1 14574
mp 121 14575 1699
subst 1363 193 5 12605 14576
mp 1359 1699 14577
intro 14578
mp 458 14568 14579
mp 337 14566 14580
subst 13747 193 5 12605 14581
mp 14564 1699 14582
intro 14583
gen 14584
mp 196 14459 14585
intro 14586
dne 14587
mp 14546 1699 14588
intro 14589
spec 97 6 1699
subst 13685 0 1 3270 14591
mp 14546 1699 14592
intro 14593
mp 192 14590 14594
intro 14595
dne 14596
intro 14597
gen 14598
intro 14599
gen 14600
mp 14550 14560 14601
mp 207 14542 14602
intro 14603
= 193 0
imp 14605 89
= 6 193
imp 14607 89
all 14608
imp 14609 89
imp 14606 14610
imp 198 14611
all 14612
imp 1379 89
= 0 193
imp 14615 89
all 14616
imp 14617 89
imp 14614 14618
ind 198
mp 1379 1699 1757
intro 14621
dne 14622
intro 14623
mp 14619 14620 14624
= 193 193
spec 14608 1 1699
refl 193
law 14628
mp 14626 14627 14629
intro 14630
intro 14631
intro 14632
gen 14633
mp 14613 14625 14634
mp 199 14604 14635
intro 14636
mp 186 14444 1699
spec 110 1 1699
spec 109 5 14639
subst 3384 5 1 1699 3392
mp 2458 14640 14641
mp 204 14638 14642
mp 7238 7239 14643
intro 14644
intro 14645
gen 14646
gen 14647
mp 190 14637 14648
intro 14649
nz 1
law 14651
+ 5 193
= 14653 11825
+ 1 6
= 14655 11855
= 6 0
imp 14656 14657
+ 1 168
= 14659 13
= 168 5
imp 14660 14661
all 14662
spec 46 193 1699
spec 14663 0 14664
spec 14658 5 14665
+ 17 6
= 14667 1
= 1 4023
refl 11825
law 14670
subst 14669 11825 5 11829 14671
subst 11805 5 11825 14672 1699
+ 17 9430
= 14674 1
+ 17 233
= 14676 11814
spec 9514 51 9515
spec 14677 1 14678
subst 14675 10718 11802 11812 14679
= 14667 25
refl 14653
law 14682
subst 14681 193 233 11869 14683
subst 14668 10717 11802 14680 14684
subst 14668 11802 7 11844 14685
subst 14668 7 11825 14673 14686
mp 14654 14666 14687
mp 14605 14652 14688
mp 89 1699 14689
intro 14690
gen 14691
mp 179 1699 14692
intro 14693
dne 14694
intro 14695
gen 14696
mp 182 14650 14697
intro 14698
spec 13960 1 1699
+ 304 5
= 14701 193
= 1 135
refl 25
law 14704
subst 14703 25 5 1699 14705
subst 3384 5 25 14706 3392
= 14701 1
+ 51 42
s 25
s 135
= 1 14711
= 14711 1
+ 42 51
+ 5 112
+ 14715 51
= 14716 1
+ 1 4249
spec 10719 17 10721
+ 1 4277
+ 5 4282
= 14721 8
refl 14720
law 14723
subst 14722 4277 4249 4281 14724
+ 14715 1
= 14726 9512
spec 22 17 9215
spec 14727 51 14728
subst 14717 14720 14718 14725 14729
subst 14717 14718 14709 14719 14730
s 42
= 1 14716
+ 42 0
s 14734
+ 14715 0
s 14736
= 14737 193
add0 42
law 14739
refl 14735
law 14741
subst 14738 14734 42 14740 14742
addS 42 0
law 14744
subst 14717 14735 14732 14743 14745
refl 14714
law 14747
subst 14733 14714 14732 14746 14748
= 14711 193
spec 4279 1 4280
refl 14710
law 14752
subst 14750 25 42 14751 14753
subst 14713 14732 14714 14749 14754
subst 14713 14714 14709 14731 14755
subst 14712 14710 14709 14756 14753
+ 4251 5
= 14758 1
+ 51 135
= 14760 233
refl 11814
law 14762
subst 14761 25 42 14751 14763
= 14494 4310
spec 11257 17 11258
spec 14765 1 14766
subst 14759 11814 14709 14764 14767
= 14701 13
refl 169
law 14770
subst 14769 168 4249 4297 14771
subst 14708 11813 14709 14768 14772
subst 14708 14709 14710 14757 14773
subst 14702 25 5 14707 14774
mp 170 14700 14775
intro 14776
mp 13962 1699 14777
intro 14778
gen 14779
mp 107 1699 14780
intro 14781
dne 14782
intro 14783
gen 14784
gen 14785
mp 176 14699 14786
intro 14787
spec 130 1 1699
+ 113 5
= 14790 18
= 4332 113
= 4331 112
imp 14792 14793
= 6682 8
= 6681 5
imp 14795 14796
all 14797
spec 40 113 1699
spec 14798 17 14799
spec 14794 5 14800
+ 4331 17
= 14802 1
+ 1 14715
+ 133 5
= 1 14805
= 14805 1
+ 4244 5
= 14808 1
+ 5 4278
spec 32 112 9530
+ 17 4331
= 14812 25
refl 9512
law 14814
subst 14813 113 4278 14478 14815
+ 4244 1
+ 17 128
= 14817 14818
spec 9173 112 9174
spec 14819 1 14820
subst 14809 9512 14810 14816 14821
subst 14809 14810 14804 14811 14822
= 14805 13
spec 9660 5 9661
refl 159
law 14826
subst 14824 135 14715 14825 14827
subst 14807 14726 14804 14823 14828
subst 14806 159 14804 14829 14827
+ 4278 5
+ 5 127
+ 14832 17
= 14833 1
+ 1 135
+ 5 133
= 14836 8
refl 14835
law 14838
subst 14837 135 14715 14825 14839
+ 14832 1
= 14841 4313
spec 22 112 9215
spec 14842 5 14843
subst 14834 14835 14804 14840 14844
= 14802 42
refl 14790
law 14847
subst 14846 113 4278 14478 14848
subst 14803 14831 14804 14845 14849
subst 14803 14804 159 14830 14850
subst 14803 159 18 1699 14851
mp 14791 14801 14852
mp 114 14789 14853
intro 14854
mp 132 1699 14855
intro 14856
gen 14857
mp 162 1699 14858
intro 14859
dne 14860
intro 14861
gen 14862
gen 14863
gen 14864
mp 167 14788 14865
intro 14866
+ 1160 1
= 14868 146
imp 14869 89
all 14870
imp 14871 89
+ 4095 1
= 14873 1160
imp 14874 89
all 14875
imp 14876 89
+ 1393 3430
+ 1160 14878
= 14879 146
spec 14875 14878 1699
+ 5667 64
+ 4095 14882
= 14883 1080
= 1 9061
refl 640
law 14886
subst 14885 640 127 1699 14887
subst 8025 127 640 14888 8027
* 9061 5
+ 5667 14890
+ 4095 14891
* 9061 1
= 14892 14893
= 1 4331
refl 113
law 14896
subst 14895 113 17 1699 14897
subst 4770 17 113 14898 4778
= 14892 1
+ 1393 935
+ 2703 14901
+ 64 14902
* 640 113
* 9061 4331
= 1 14905
= 14905 1
+ 5 389
* 14908 4278
+ 17 260
* 14910 14832
= 14911 1
+ 64 1393
+ 2703 935
+ 14913 14914
+ 9908 5667
+ 975 5575
+ 14916 14917
= 14918 1
+ 1393 14914
+ 64 14920
+ 5667 14917
+ 9908 14922
= 14923 9926
+ 5667 2679
+ 975 11242
= 14925 14926
spec 12276 2703 12277
spec 14927 935 14928
refl 14921
law 14930
subst 14924 14920 14902 14929 14931
+ 14916 1
+ 9908 11242
= 14933 14934
spec 10036 1393 10037
spec 14935 14914 14936
subst 14919 14921 14903 14932 14937
* 5 4278
* 389 4278
+ 14939 14940
* 17 14832
* 260 14832
+ 14942 14943
= 14944 1
+ 14913 14940
+ 14916 14943
= 14947 14933
= 14943 1
+ 3435 1160
+ 9737 4095
= 14951 1
+ 2703 1160
+ 975 4095
= 14954 2679
spec 9744 112 9745
refl 14953
law 14957
subst 14955 1160 935 14956 14958
+ 1 4095
= 14951 14960
refl 14950
law 14962
subst 14961 3435 2703 9746 14963
subst 14952 14953 14914 14959 14964
* 260 8
+ 9737 9743
= 14966 14967
* 683 8
* 683 5
+ 14970 12420
= 14969 14971
all 14972
spec 74 389 1699
spec 14973 1 14974
spec 14968 112 14975
subst 14949 14950 14914 14965 14976
refl 14946
law 14978
subst 14948 14940 14914 14977 14979
+ 1 14943
= 14944 14981
= 14942 1
+ 59 1393
+ 69 5667
= 14985 12113
refl 14984
law 14987
subst 14986 59 64 11302 14988
spec 9283 1 9284
spec 72 112 14990
subst 14983 14984 14913 14989 14991
refl 14941
law 14993
subst 14982 14939 14913 14992 14994
subst 14945 14946 14915 14980 14995
* 14910 1
+ 70 9743
= 14997 14998
* 135 1
+ 435 59
= 15000 15001
all 15002
spec 80 5 1699
spec 15003 389 15004
spec 14999 4278 15005
subst 14912 14941 14915 14996 15006
subst 14912 14915 14903 14938 15007
* 14908 113
* 14910 4331
= 15010 14997
refl 15009
law 15012
subst 15011 113 4278 14478 15013
* 1 4331
= 14905 15015
spec 9375 5 9376
refl 14904
law 15018
subst 15016 640 14908 15017 15019
subst 14907 15009 14909 15014 15020
subst 14907 14909 14903 15008 15021
subst 14906 14904 14903 15022 15019
+ 2703 1393
+ 64 15024
+ 935 15025
+ 975 5667
+ 9908 15027
+ 5575 15028
= 15029 1
+ 935 15024
+ 64 15031
+ 5575 15027
+ 9908 15033
= 15034 9926
= 15033 1
+ 935 1393
+ 2703 15037
+ 5575 5667
+ 975 15039
= 15040 2679
+ 5575 1
+ 1 5575
= 15042 15043
spec 15 935 1699
spec 15044 1393 15045
refl 15038
law 15047
subst 15041 15037 14901 15046 15048
+ 5575 2679
+ 975 15042
= 15050 15051
+ 5602 8
+ 5602 1
+ 5 15054
= 15053 15055
all 15056
spec 34 935 1699
spec 15057 2703 15058
spec 15052 1393 15059
subst 15036 15038 14902 15049 15060
refl 15032
law 15062
subst 15035 15031 14902 15061 15063
+ 5575 9926
+ 9908 15042
= 15065 15066
spec 15057 64 15058
spec 15067 15024 15068
subst 15030 15032 14903 15064 15069
* 640 1
+ 1393 15071
+ 935 15072
+ 5575 14891
= 15074 15042
= 14891 1
+ 64 2703
+ 1393 15077
+ 9908 975
+ 5667 15079
= 15080 1
+ 1393 2703
+ 64 15082
+ 5667 975
+ 9908 15084
= 15085 9926
spec 12114 2703 12115
refl 15083
law 15088
subst 15086 15082 15024 15087 15089
+ 5667 9926
= 15091 14934
spec 12276 64 12277
spec 15092 2703 15093
subst 15081 15083 15025 15090 15094
= 14891 11242
= 14890 1
* 14908 1
* 14910 5
= 15099 1
+ 59 3435
+ 69 9737
= 15102 1
+ 64 3435
+ 9908 9737
= 15105 9926
refl 15104
law 15107
subst 15106 3435 2703 9746 15108
= 15102 9750
refl 15101
law 15111
subst 15110 59 64 11302 15112
subst 15103 15104 15077 15109 15113
spec 14999 1 15005
subst 15100 15101 15077 15114 15115
= 14890 64
refl 15071
law 15118
subst 15117 640 14908 15017 15119
subst 15097 15098 15077 15116 15120
refl 15072
law 15122
subst 15096 15071 15077 15121 15123
subst 15076 15078 15025 15095 15124
refl 15073
law 15126
subst 15075 15072 15025 15125 15127
+ 1 14891
= 14892 15129
+ 1160 15072
refl 15131
law 15132
subst 15130 1160 935 14956 15133
subst 14900 15073 15026 15128 15134
subst 14900 15026 14903 15070 15135
subst 14900 14903 14904 15023 15136
subst 14894 113 17 14899 15137
subst 14884 640 127 14889 15138
mp 14880 14881 15139
intro 15140
mp 14877 1699 15141
intro 15142
gen 15143
mp 116 1699 15144
intro 15145
dne 15146
mp 14872 1699 15147
intro 15148
gen 15149
mp 131 1699 15150
intro 15151
dne 15152
intro 15153
intro 15154
gen 15155
gen 15156
gen 15157
gen 15158
mp 158 14867 15159
intro 15160
+ 4241 1
= 15162 133
imp 15163 89
all 15164
imp 15165 89
+ 1163 1
= 15167 4241
imp 15168 89
all 15169
imp 15170 89
+ 4241 8
= 15172 133
spec 15169 8 1699
+ 1163 18
= 15175 4278
+ 9061 1
= 15175 15177
= 15175 1
+ 5 4304
+ 1 15180
+ 640 113
+ 9061 4331
= 1 15183
= 15183 1
+ 14908 4278
+ 14910 14832
= 15187 1
+ 1 4304
+ 5 15189
spec 32 4304 9530
+ 389 4278
+ 5 15192
+ 260 14832
+ 17 15194
= 15195 25
= 15194 1
+ 1 4241
+ 5 1163
= 15199 8
spec 9375 112 9376
refl 15198
law 15202
subst 15200 4241 4304 15201 15203
+ 683 8
+ 5 1943
= 15205 15206
all 15207
spec 34 389 1699
spec 15208 1 15209
spec 4269 112 15210
subst 15197 15198 15189 15204 15211
refl 15193
law 15213
subst 15196 15192 15189 15212 15214
+ 14910 1
+ 17 1605
= 15216 15217
spec 9173 389 9174
spec 15218 4278 15219
subst 15188 15193 15190 15215 15220
subst 15188 15190 15181 15191 15221
+ 14908 113
+ 14910 4331
= 15224 15216
refl 15223
law 15226
subst 15225 113 4278 14478 15227
+ 1 4331
= 15183 15229
refl 15182
law 15231
subst 15230 640 14908 15017 15232
subst 15185 15223 15186 15228 15233
subst 15185 15186 15181 15222 15234
subst 15184 15182 15181 15235 15232
+ 4304 13
+ 127 260
+ 15238 9224
= 15239 1
+ 1 14908
+ 112 15241
+ 5 14910
+ 127 15243
= 15244 1
+ 112 14908
+ 1 15246
+ 127 14910
+ 5 15248
= 15249 8
+ 127 25
= 15251 14818
spec 9672 5 9673
spec 15252 389 15253
refl 15247
law 15255
subst 15250 15246 15180 15254 15256
spec 4314 14908 9680
subst 15245 15247 15181 15257 15258
+ 389 13
+ 112 15260
+ 260 9224
+ 127 15262
= 15263 128
= 15262 1
+ 1 640
+ 5 9061
= 15267 8
refl 15266
law 15269
subst 15268 640 14908 15017 15270
spec 4269 5 15210
subst 15265 15266 15241 15271 15272
refl 15261
law 15274
subst 15264 15260 15241 15273 15275
+ 15238 1
+ 127 1605
= 15277 15278
+ 640 1
= 15280 9669
all 15281
spec 23 112 1699
spec 15282 389 15283
spec 15279 13 15284
subst 15240 15261 15242 15276 15285
subst 15240 15242 15181 15259 15286
+ 4304 8
+ 15238 18
= 15289 15277
refl 15288
law 15291
subst 15290 8 13 9472 15292
+ 1 18
= 15175 15294
refl 15172
law 15296
subst 15295 4241 4304 15201 15297
subst 15179 15288 15237 15293 15298
subst 15179 15237 15181 15287 15299
subst 15179 15181 15182 15236 15300
subst 15178 113 17 14899 15301
subst 15176 640 127 14889 15302
mp 15173 15174 15303
intro 15304
mp 15171 1699 15305
intro 15306
gen 15307
mp 116 1699 15308
intro 15309
dne 15310
mp 15166 1699 15311
intro 15312
gen 15313
mp 131 1699 15314
intro 15315
dne 15316
intro 15317
intro 15318
gen 15319
gen 15320
gen 15321
gen 15322
mp 145 15161 15323
intro 15324
= 4312 17
spec 14370 8 1699
+ 389 18
= 15328 1
= 15328 13
= 1 6681
subst 15331 4331 112 1699 6811
refl 112
law 15333
subst 11048 112 4331 15332 15334
+ 1 14832
+ 6681 5
= 1 15337
= 15337 1
+ 6995 5
= 15340 1
+ 5 8058
spec 32 127 9530
+ 17 640
= 15344 25
spec 4258 1 4259
refl 4313
law 15347
subst 15345 128 8058 15346 15348
+ 6995 1
+ 17 1277
= 15350 15351
spec 9173 127 9174
spec 15352 1 15353
subst 15341 4313 15342 15349 15354
subst 15341 15342 15336 15343 15355
= 15337 13
spec 4258 5 4259
refl 4332
law 15359
subst 15357 4331 14832 15358 15360
subst 15339 14841 15336 15356 15361
subst 15338 4332 15336 15362 15360
+ 127 13
+ 389 9224
= 15365 1
+ 5 6681
= 15367 8
refl 15229
law 15369
subst 15368 4331 14832 15358 15370
spec 4270 1 4271
spec 9671 5 15372
subst 15366 15229 15336 15371 15373
= 15328 1277
refl 4312
law 15376
subst 15375 8 13 9472 15377
subst 15329 15364 15336 15374 15378
subst 15329 15336 4332 15363 15379
subst 15330 4331 112 15335 15380
subst 15329 113 17 14899 15381
mp 15326 15327 15382
intro 15383
mp 14372 1699 15384
intro 15385
gen 15386
mp 116 1699 15387
intro 15388
dne 15389
mp 8728 1699 15390
intro 15391
gen 15392
mp 116 1699 15393
intro 15394
dne 15395
intro 15396
intro 15397
gen 15398
gen 15399
gen 15400
mp 126 15325 15401
intro 15402
= 11825 1
spec 106 0 1699
= 4023 1
subst 15406 5 1 1699 11829
mp 15404 15405 15407
intro 15408
intro 15409
gen 15410
gen 15411
mp 111 15403 15412
intro 15413
= 11850 193
spec 100 51 1699
= 1 6
subst 15417 193 233 11869 14629
subst 11854 233 193 15418 11852
mp 15415 15416 15419
intro 15420
gen 15421
mp 103 15414 15422
intro 15423
spec 95 1 1699
spec 3 1 1699
mp 3 15425 15426
intro 15427
gen 15428
mp 98 15424 15429
intro 15430
= 11855 1
spec 90 0 1699
mp 15432 15433 11859
intro 15434
gen 15435
mp 93 15431 15436
intro 15437
* 69 193
* 5 193
* 17 15440
= 15439 15441
imp 84 15442
all 15443
* 59 0
* 1 0
* 5 15446
= 15445 15447
ind 84
* 69 0
= 15450 1
* 5 0
= 14298 70
= 1 15452
mul0 1
law 15455
refl 15446
law 15457
subst 15454 15446 0 15456 15458
refl 15452
law 15460
subst 15453 0 15446 15459 15461
= 1 14298
mul0 5
law 15464
subst 15463 15452 0 15465 15461
subst 2428 15452 15447 15462 15466
mul0 59
law 15468
subst 15451 0 15447 15467 15469
mp 15448 15449 15470
* 518 6
= 15472 1
+ 82 69
* 518 5
+ 15475 518
= 15476 1
+ 83 69
+ 12527 518
= 15479 1
+ 59 5
* 17 15481
+ 69 17
* 112 15483
= 15484 435
* 17 6
= 1 15486
mulS 5 1
law 15488
refl 15440
law 15490
subst 15487 15440 15481 15489 15491
refl 15482
law 15493
subst 15485 15481 15440 15492 15494
= 1 15484
+ 69 1
* 112 15497
+ 12527 435
= 15498 15499
spec 10102 59 10103
spec 15500 5 15501
subst 15496 15482 15478 15502 15494
subst 15480 15482 15441 15495 15503
= 15476 11607
refl 15474
law 15506
subst 15505 82 83 1699 15507
subst 15477 15478 15441 15504 15508
mulS 69 1
law 15510
subst 15473 15474 15441 15509 15511
intro 15512
gen 15513
mp 15444 15471 15514
gen 15515
gen 15516
mp 87 15438 15517
intro 15518
+ 112 17
* 15520 5
= 15521 1
* 1 18
* 5 15520
= 15524 1
+ 5498 64
+ 1393 9908
= 15527 1
+ 70 64
+ 148 9908
= 15530 14255
spec 66 1 1699
spec 65 5 15532
refl 15529
law 15534
subst 15531 64 59 15533 15535
+ 1 9908
= 15527 15537
spec 65 17 15532
refl 15526
law 15540
subst 15538 5498 70 15539 15541
subst 15528 15529 77 15536 15542
* 5 113
+ 1393 59
= 15544 15545
spec 73 17 9319
spec 15546 5 15547
subst 15525 15526 77 15543 15548
* 15520 1
* 1 15520
= 15550 15551
spec 66 18 1699
spec 15552 1 15553
subst 15522 15523 77 15549 15554
gen 15555
gen 15556
gen 15557
mp 81 15519 15558
intro 15559
* 17 14653
* 17 193
+ 69 15562
= 15561 15563
imp 72 15564
all 15565
* 5 11855
+ 59 15452
= 15567 15568
ind 72
* 17 11825
= 15571 1
= 69 1
+ 59 0
+ 69 0
= 15575 15497
refl 15574
law 15577
subst 15576 0 15452 15466 15578
= 1 15575
add0 59
law 15581
subst 15580 15574 59 15582 15578
subst 15573 15574 15568 15579 15583
= 15571 70
refl 15567
law 15586
subst 15585 11855 1 11859 15587
subst 15572 59 15568 15584 15588
mp 15569 15570 15589
* 112 14667
= 15591 1
* 17 9
s 18
* 112 15594
= 15595 1
+ 68 17
* 112 18
+ 15598 112
= 15599 1
+ 71 17
+ 518 148
+ 15602 112
= 15603 1
+ 70 17
+ 69 15605
+ 148 112
+ 518 15607
+ 518 1
= 15608 15609
* 112 6
= 1 15611
mulS 17 1
law 15613
refl 15562
law 15615
subst 15612 15562 15605 15614 15616
refl 15606
law 15618
subst 15610 15605 15562 15617 15619
+ 15602 1
+ 518 14255
= 15621 15622
+ 3912 5
+ 15624 1
+ 3912 8
= 15625 15626
all 15627
spec 23 69 1699
spec 15628 70 15629
spec 15623 17 15630
subst 15604 15606 15563 15620 15631
= 15599 4278
refl 15597
law 15634
subst 15633 68 71 1699 15635
subst 15600 15601 15563 15632 15636
mulS 17 8
law 15638
subst 15596 15597 15563 15637 15639
= 15591 435
addS 5 1
law 15642
refl 15561
law 15644
subst 15641 14653 9 15643 15645
subst 15592 15593 15563 15640 15646
intro 15647
gen 15648
mp 15566 15590 15649
gen 15650
gen 15651
mp 75 15560 15652
intro 15653
= 15440 13387
imp 65 15655
all 15656
= 15446 48
ind 65
= 15452 1
* 0 5
= 1 15661
spec 49 1 1699
refl 48
law 15664
subst 15662 48 0 15663 15665
subst 15660 0 48 15666 15456
mp 15658 15659 15667
= 15486 1
= 15483 1
+ 64 5
* 6 17
= 1 15672
spec 62 1 1699
spec 61 5 15674
refl 13387
law 15676
subst 15673 13387 15671 15675 15677
= 15483 42
refl 15481
law 15680
subst 15679 59 64 1699 15681
subst 15670 15671 13387 15678 15682
subst 15669 15481 13387 15683 15489
intro 15684
gen 15685
mp 15657 15668 15686
gen 15687
mp 67 15654 15688
intro 15689
* 6 193
+ 15440 193
= 15691 15692
imp 61 15693
all 15694
+ 15446 0
= 13511 15696
ind 61
= 13515 1
+ 15452 0
= 1 15700
add0 15446
law 15702
refl 15696
law 15704
subst 15701 15696 15446 15703 15705
subst 2428 15446 15696 15706 15459
subst 15699 0 15696 15707 13519
mp 15697 15698 15708
* 168 6
= 15710 1
+ 12078 168
= 15712 1
+ 60 6
+ 69 5
+ 15715 168
= 15716 1
+ 60 5
s 15718
+ 15715 17
s 15720
= 15721 1
+ 15481 1
s 15723
+ 15483 5
s 15725
= 15726 1
+ 15481 193
+ 15483 6
= 15729 14655
refl 15728
law 15731
subst 15730 15481 15440 15492 15732
= 1 15729
addS 15481 1
law 15735
subst 15734 15728 15724 15736 15732
subst 15727 15728 15692 15733 15737
= 15721 193
+ 15715 1
+ 15497 5
= 15740 15741
+ 610 1
+ 15609 5
= 15743 15744
all 15745
spec 29 59 1699
spec 15746 1 15747
spec 15742 5 15748
refl 15719
law 15750
subst 15739 15718 15723 15749 15751
subst 15722 15724 15692 15738 15752
addS 60 5
law 15754
subst 15717 15719 15692 15753 15755
= 15712 14659
subst 15757 58 60 1699 13639
subst 15713 15714 15692 15756 15758
mulS 6 1
law 15760
subst 15711 13637 15692 15759 15761
intro 15762
gen 15763
mp 15695 15709 15764
gen 15765
mp 63 15690 15766
intro 15767
* 51 193
= 15769 193
imp 56 15770
all 15771
* 51 0
= 15773 0
ind 56
mul0 51
law 15776
mp 15774 15775 15777
* 51 6
= 15779 1
+ 55 51
+ 245 51
= 15782 1
+ 55 0
s 15784
+ 245 0
s 15786
= 15787 1
s 55
= 246 193
refl 15789
law 15791
subst 15790 55 1 1699 15792
= 15787 193
add0 55
law 15795
refl 15785
law 15797
subst 15794 15784 55 15796 15798
subst 15788 15789 193 15793 15799
addS 55 0
law 15801
subst 15783 15785 193 15800 15802
mulS 51 1
law 15804
subst 15780 15781 193 15803 15805
intro 15806
gen 15807
mp 15772 15778 15808
mp 57 15768 15809
intro 15810
= 9266 1
+ 15446 1
+ 15452 5
= 15814 1
= 15814 13
refl 15813
law 15817
subst 15816 15446 0 15456 15818
subst 15815 2 1 15426 15819
mulS 1 0
law 15821
subst 15812 15813 1 15820 15822
gen 15823
mp 54 15811 15824
intro 15825
* 0 193
= 15827 0
imp 49 15828
all 15829
* 0 0
= 15831 0
ind 49
mul0 0
law 15834
mp 15832 15833 15835
* 0 6
= 15837 1
+ 48 0
+ 15661 0
= 15840 1
add0 48
law 15842
subst 15841 48 0 1699 15843
mulS 0 1
law 15845
subst 15838 15839 0 15844 15846
intro 15847
gen 15848
mp 15830 15836 15849
mp 50 15826 15850
intro 15851
= 113 25
imp 15853 4766
= 128 8
= 127 5
imp 15855 15856
all 15857
spec 40 17 1699
spec 15858 5 15859
spec 15854 1 15860
= 135 1
= 14715 1
spec 14 5 11851
subst 15863 13 8 15864 1699
subst 15862 42 8 15865 14751
mp 36 15861 15866
intro 15867
gen 15868
gen 15869
gen 15870
mp 47 15852 15871
intro 15872
+ 17 193
= 15874 14653
imp 15875 37
imp 38 15876
all 15877
= 11825 11855
imp 15879 104
ind 38
subst 15406 11855 1 11859 1699
subst 1812 11825 1 15882 14672
intro 15883
mp 15880 15881 15884
= 14710 9
inj 25 8
law 15887
+ 112 6
= 15889 1
subst 15890 14653 9 15643 1699
= 1 15889
addS 17 1
law 15893
refl 15874
law 15895
subst 15892 15874 14710 15894 15896
subst 14713 15874 9 15891 15897
mp 15886 15888 15898
mp 36 1699 15899
intro 15900
intro 15901
gen 15902
mp 15878 15885 15903
gen 15904
gen 15905
mp 41 15873 15906
intro 15907
+ 112 18
= 15909 1
+ 15520 5
= 15911 1
+ 9224 1
+ 17 112
+ 15914 1
= 15915 9953
spec 9173 17 9174
spec 15916 1 15917
= 15911 13
spec 4279 5 4280
refl 19
law 15921
subst 15919 18 9224 15920 15922
subst 15912 15913 31 15918 15923
= 1 15911
+ 15520 1
= 15926 9952
spec 4334 5 4335
spec 15927 1 15928
subst 15925 19 20 15929 15922
subst 15910 19 31 15924 15930
gen 15931
gen 15932
gen 15933
mp 35 15908 15934
intro 15935
+ 17 13
+ 135 17
= 1 15938
spec 4334 1 4335
spec 9172 5 15940
refl 26
law 15942
subst 15939 26 15937 15941 15943
= 15909 113
refl 20
law 15946
subst 15945 8 13 9472 15947
subst 15910 15937 26 15944 15948
subst 15912 20 26 15949 15929
gen 15950
gen 15951
gen 15952
mp 30 15936 15953
intro 15954
+ 18 193
+ 17 14653
= 15956 15957
imp 21 15958
all 15959
+ 8 0
+ 5 11855
= 15961 15962
ind 21
+ 18 0
= 15965 1
= 18 25
= 1 11825
refl 11855
law 15969
subst 15968 11855 1 11859 15970
refl 8
law 15972
subst 15967 1 11855 15971 15973
add0 8
law 15975
subst 15966 8 15962 15974 15976
mp 15963 15964 15977
+ 15520 6
= 15979 1
s 19
s 15911
= 15982 1
s 20
s 15909
= 15985 1
+ 17 9
+ 112 15594
= 15988 113
= 1 14667
subst 15990 14653 9 15643 14683
refl 15987
law 15992
subst 15989 9 14653 15991 15993
= 1 15988
addS 17 8
law 15996
subst 15995 15987 15984 15997 15993
subst 15986 15987 15957 15994 15998
= 15982 193
refl 15981
law 16001
subst 16000 19 20 1699 16002
subst 15983 15984 15957 15999 16003
addS 18 1
law 16005
subst 15980 15981 15957 16004 16006
intro 16007
gen 16008
mp 15960 15978 16009
gen 16010
gen 16011
mp 24 15955 16012
intro 16013
= 14653 11797
imp 14 16015
all 16016
= 11855 2
ind 14
+ 0 5
= 1 16020
refl 2
law 16022
subst 16021 2 1 15426 16023
subst 15404 1 2 16024 11859
mp 16018 16019 16025
= 15594 1
s 13
= 1 11800
spec 11 1 1699
spec 10 5 16030
subst 16029 11797 16028 16031 11871
= 15594 193
refl 9
law 16034
subst 16033 8 13 1699 16035
subst 16027 16028 11797 16032 16036
subst 14668 9 11797 16037 15643
intro 16038
gen 16039
mp 16017 16026 16040
gen 16041
mp 16 16014 16042
intro 16043
+ 6 193
s 14653
= 16045 16046
imp 10 16047
all 16048
+ 193 0
= 16050 11856
ind 10
+ 6 0
= 16053 1
subst 14607 1 11855 15971 14629
add0 193
law 16056
subst 16054 193 11856 16055 16057
mp 16051 16052 16058
+ 168 6
= 16060 1
s 7
s 11803
= 16063 1
s 9
s 15594
= 16066 193
refl 16065
law 16068
subst 16067 9 14653 15991 16069
= 16063 193
refl 16062
law 16072
subst 16071 7 9 1699 16073
subst 16064 16065 16046 16070 16074
addS 6 1
law 16076
subst 16061 16062 16046 16075 16077
intro 16078
gen 16079
mp 16049 16059 16080
gen 16081
mp 12 16044 16082
intro 16083
+ 0 193
= 16085 193
imp 3 16086
all 16087
+ 0 0
= 16089 0
ind 3
add0 0
law 16092
mp 16090 16091 16093
+ 0 6
= 16095 1
s 2
s 16020
= 16098 193
refl 16097
law 16100
subst 16099 2 1 1699 16101
addS 0 1
law 16103
subst 16096 16097 193 16102 16104
intro 16105
gen 16106
mp 16088 16094 16107
mp 4 16084 16108"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = 0)))))) :=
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
