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
+ 5 3
v n1
= 11 12
imp 13 7
all 14
imp 15 7
v n3
+ 17 3
= 18 1
imp 19 7
all 20
imp 21 7
= 3 0
imp 22 23
= 12 0
imp 25 23
= 4 17
imp 27 7
all 28
imp 29 7
+ 1 3
= 31 5
imp 32 7
all 33
imp 34 7
* 1 12
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n6
= 52 53
imp 54 7
all 55
imp 56 7
s 12
+ 58 3
* 51 17
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 12
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n8
* 12 76
s 77
+ 78 3
s 51
* 80 17
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 66 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 57 96
all 97
all 98
s 17
+ 100 3
s 66
* 102 12
s 103
= 101 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 17
= 5 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 117 7
imp 99 118
imp 119 7
imp 120 7
imp 50 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
all 127
imp 128 7
+ 12 3
= 130 17
imp 131 7
all 132
imp 133 7
* 12 66
= 101 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 134 140
imp 141 7
imp 142 7
imp 129 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 35 148
imp 30 149
imp 150 7
imp 26 151
imp 152 7
imp 153 7
imp 24 154
imp 155 7
= 31 12
imp 157 7
all 158
imp 159 7
imp 156 160
all 161
imp 16 162
imp 10 163
all 164
all 165"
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
= 224 112
imp 225 89
all 226
imp 227 89
+ 51 1
= 229 17
imp 230 89
all 231
imp 232 89
= 113 51
imp 234 89
all 235
imp 236 89
imp 237 191
= 5 0
imp 239 191
* 51 5
s 241
= 224 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 169 256
imp 257 89
all 258
imp 259 89
* 168 112
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 127 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
v n8
* 5 276
s 277
+ 278 1
s 168
* 280 112
s 281
= 279 282
imp 283 89
all 284
imp 285 89
* 1 282
+ 287 277
= 127 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
imp 275 295
imp 260 296
all 297
all 298
s 112
+ 300 1
s 127
* 302 5
s 303
= 301 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 112
= 17 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
imp 317 89
imp 299 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
= 8 112
imp 330 89
all 331
imp 332 89
* 5 127
= 301 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 333 339
imp 340 89
imp 341 89
imp 329 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 233 347
imp 228 348
imp 349 89
imp 240 350
imp 351 89
imp 352 89
imp 238 353
imp 354 89
imp 355 347
imp 233 356
imp 228 357
all 358
all 359
all 360
= 229 5
imp 362 89
all 363
imp 364 89
= 25 69
imp 366 89
all 367
imp 368 89
imp 365 369
all 370
all 371
= 70 5
imp 373 89
all 374
imp 375 89
imp 192 108
imp 376 377
all 378
all 379
= 169 0
imp 381 89
all 382
imp 383 89
v n5
* 5 385
s 386
+ 387 1
= 388 282
imp 389 89
all 390
imp 391 89
+ 287 386
= 127 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
imp 275 400
imp 384 401
all 402
all 403
imp 255 89
imp 404 405
imp 406 89
imp 407 89
imp 255 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
= 229 6
imp 418 89
all 419
imp 420 89
all 421
= 229 69
imp 423 89
all 424
imp 425 89
imp 365 426
imp 233 427
all 428
all 429
* 112 1
= 431 17
imp 432 89
all 433
imp 434 89
= 431 69
imp 436 89
all 437
imp 438 89
imp 435 439
all 440
all 441
all 442
imp 173 108
all 444
all 445
= 59 17
imp 447 89
all 448
imp 449 89
imp 333 450
imp 365 451
all 452
imp 121 89
imp 453 454
imp 455 89
imp 456 89
imp 365 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
= 7 300
imp 465 89
all 466
imp 467 89
* 300 1
+ 469 5
= 470 17
imp 471 89
all 472
imp 473 89
imp 474 89
imp 468 475
imp 476 89
imp 477 89
all 478
imp 479 89
all 480
all 481
* 262 1
+ 483 5
= 484 127
imp 485 89
all 486
imp 487 89
imp 488 89
imp 266 489
imp 490 89
imp 491 275
all 492
all 493
all 494
all 495
imp 275 89
all 497
imp 498 89
all 499
all 500
all 501
imp 365 197
all 503
* 5 5
* 5 505
s 506
= 58 507
imp 508 89
all 509
imp 510 89
imp 365 511
all 512
* 112 17
* 514 59
* 148 70
= 515 516
all 517
all 518
all 519
all 520
= 229 127
imp 522 89
all 523
imp 524 89
= 8 127
imp 526 89
all 527
imp 528 89
= 59 385
imp 530 89
all 531
imp 532 89
imp 529 533
imp 365 534
all 535
= 25 112
imp 537 89
all 538
imp 539 89
* 168 385
s 541
* 542 5
* 300 385
s 544
* 545 1
s 546
= 543 547
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 219 554
imp 540 555
imp 536 556
imp 525 557
all 558
all 559
all 560
all 561
s 70
* 5 563
+ 564 1
* 17 565
s 566
s 69
* 568 563
= 567 569
all 570
all 571
all 572
= 59 112
imp 574 89
all 575
imp 576 89
imp 204 577
imp 365 578
all 579
= 7 112
imp 581 89
all 582
imp 583 89
* 6 127
s 585
* 586 1
* 300 127
s 588
* 589 17
s 590
= 587 591
imp 592 89
all 593
imp 594 89
imp 584 595
all 596
imp 597 89
all 598
imp 599 89
imp 580 600
imp 233 601
all 602
all 603
s 469
+ 514 5
* 605 606
+ 17 607
* 1 606
+ 609 17
* 610 300
+ 611 5
= 608 612
all 613
all 614
all 615
all 616
= 169 589
imp 618 89
all 619
imp 620 89
* 1 589
+ 622 17
= 385 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 621 628
imp 629 89
* 589 1
= 631 5
imp 632 89
all 633
imp 634 89
+ 385 5
= 636 623
imp 637 89
all 638
imp 639 89
imp 640 89
imp 621 641
imp 642 89
imp 635 643
imp 630 644
all 645
all 646
all 647
all 648
all 649
= 229 112
imp 651 89
all 652
imp 653 89
= 59 127
imp 655 89
all 656
imp 657 89
imp 333 658
imp 365 659
all 660
= 5 623
imp 662 89
all 663
imp 664 89
imp 665 89
imp 621 666
imp 667 89
= 169 385
imp 669 89
all 670
imp 671 89
* 168 256
s 673
= 7 674
imp 675 89
all 676
imp 677 89
v n7
* 1 674
+ 680 5
= 679 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 678 686
imp 687 89
= 112 681
imp 689 89
all 690
imp 691 89
imp 692 89
imp 678 693
imp 694 89
imp 688 695
imp 672 696
all 697
all 698
imp 699 89
imp 668 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 333 705
imp 661 706
imp 654 707
all 708
all 709
all 710
all 711
imp 275 529
all 713
all 714
all 715
all 716
+ 302 1
s 385
= 718 719
imp 720 89
all 721
imp 722 89
+ 303 112
= 724 385
* 302 1
+ 726 17
= 727 385
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 300
imp 738 89
all 739
imp 740 89
+ 469 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 470 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 468 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 275 491
all 763
all 764
all 765
all 766
= 7 589
imp 768 89
all 769
imp 770 89
+ 622 5
= 385 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 630 780
all 781
all 782
all 783
all 784
all 785
= 128 5
imp 787 89
all 788
imp 789 89
* 168 127
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 112 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 688 805
imp 672 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 453 813
imp 365 814
all 815
all 816
all 817
all 818
* 168 679
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 276 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 275
imp 260 835
all 836
all 837
imp 838 89
imp 317 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
all 849
all 850
* 168 276
s 852
= 7 853
imp 854 89
all 855
imp 856 89
v n9
* 1 853
+ 859 5
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 857 865
imp 866 89
imp 867 688
imp 672 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 385 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 688
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 679
s 893
+ 894 1
= 895 282
imp 896 89
all 897
imp 898 89
+ 287 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 275 907
imp 260 908
all 909
all 910
imp 911 318
imp 912 89
imp 913 89
imp 255 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 256
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 385
s 931
+ 932 1
s 302
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 255 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
all 964
imp 922 89
all 966
imp 967 89
all 968
all 969
* 5 256
s 971
+ 972 1
= 973 282
imp 974 89
all 975
imp 976 89
+ 287 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 275 985
imp 384 986
all 987
all 988
= 301 242
imp 990 89
all 991
imp 992 89
+ 247 112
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
imp 255 1005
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
= 301 936
imp 1018 89
all 1019
imp 1020 89
+ 941 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 930 1030
imp 1031 89
imp 1032 89
imp 255 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 679
imp 1042 89
all 1043
imp 1044 89
imp 1045 296
all 1046
all 1047
* 719 5
s 1049
= 301 1050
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
imp 255 1067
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
= 718 1050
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
imp 255 1103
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
* 5 858
s 1118
+ 1119 1
= 1120 282
imp 1121 89
all 1122
imp 1123 89
+ 287 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 275 1132
imp 260 1133
all 1134
all 1135
imp 1136 318
imp 1137 89
imp 1138 89
imp 255 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 276 256
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 385 112
s 1156
+ 1157 1
+ 256 127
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
imp 255 1179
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
imp 922 1190
all 1191
all 1192
all 1193
= 169 276
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 923 5
s 1202
= 718 1203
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
imp 255 1220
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
imp 255 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 376
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 365
all 1251
all 1252
imp 365 1253
all 1254
= 229 385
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
= 224 385
imp 1269 89
all 1270
imp 1271 89
+ 385 1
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
= 1285 282
imp 1286 89
all 1287
imp 1288 89
+ 287 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 275 1297
imp 1198 1298
all 1299
all 1300
= 301 1203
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
imp 255 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 385
imp 1326 89
all 1327
imp 1328 89
+ 719 1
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
imp 525 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
= 301 17
imp 1352 89
all 1353
imp 1354 89
= 718 5
imp 1356 89
all 1357
imp 1358 89
imp 1147 1359
imp 1355 1360
imp 1351 1361
imp 525 1362
imp 1272 1363
all 1364
all 1365
all 1366
all 1367
all 1368
= 169 51
imp 1370 89
all 1371
imp 1372 89
imp 1373 401
all 1374
all 1375
* 223 5
s 1377
= 301 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 112
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
imp 1391 89
imp 1376 1392
imp 1393 89
imp 1394 89
imp 255 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
all 1403
imp 355 365
imp 117 1405
imp 228 1406
all 1407
all 1408
all 1409
= 224 127
imp 1411 89
all 1412
imp 1413 89
= 128 51
imp 1415 89
all 1416
imp 1417 89
imp 1418 191
imp 1278 191
= 718 386
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 529 1425
imp 1426 89
imp 1427 89
imp 1147 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 654 1433
imp 1414 1434
imp 1435 89
imp 1420 1436
imp 1437 89
imp 1438 89
imp 1419 1439
imp 1440 89
imp 1441 365
imp 132 1442
imp 1414 1443
= 1273 17
imp 1445 89
all 1446
imp 1447 89
imp 1277 191
imp 260 1298
all 1450
all 1451
imp 1452 318
imp 1453 89
imp 1454 89
imp 255 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
= 301 971
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 333 1468
imp 1469 89
imp 1470 89
imp 1463 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 233 1476
imp 1272 1477
imp 1478 89
imp 240 1479
imp 1480 89
imp 1481 89
imp 1449 1482
imp 1483 89
imp 1484 365
imp 1448 1485
imp 1272 1486
all 1487
hyp
spec 1409 17 1489
spec 1488 5 1490
spec 1444 1 1491
mp 228 1492 1489
mp 117 1493 1489
mp 355 1494 1489
intro 1495
gen 1496
intro 1497
intro 1498
gen 1499
gen 1500
intro 1501
= 8 0
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
spec 221 1 1489
spec 220 0 1508
= 169 17
imp 1510 89
all 1511
imp 1512 89
spec 181 5 1489
= 301 127
imp 1515 89
all 1516
imp 1517 89
= 301 5
imp 1519 89
all 1520
imp 1521 89
imp 790 1522
imp 1518 1523
= 718 17
imp 1525 89
all 1526
imp 1527 89
imp 108 1359
imp 1528 1529
all 1530
spec 125 6 1489
spec 1531 17 1532
spec 1524 5 1533
imp 1373 908
all 1535
all 1536
= 1330 1378
imp 1538 89
all 1539
imp 1540 89
+ 1383 385
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1541 1547
imp 1548 89
imp 1549 89
imp 1537 1550
imp 1551 89
imp 1552 89
imp 255 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 7 51
imp 1562 89
all 1563
imp 1564 89
imp 1418 239
imp 1278 239
imp 1242 1428
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 654 1572
imp 1414 1573
imp 1574 89
imp 1567 1575
imp 1576 89
imp 1577 89
imp 1566 1578
imp 1579 89
imp 1373 296
all 1581
all 1582
imp 1583 1392
imp 1584 89
imp 1585 89
imp 255 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 1522
imp 1373 1595
imp 1580 1596
imp 654 1597
imp 1414 1598
= 224 256
imp 1600 89
all 1601
imp 1602 89
+ 256 1
= 1604 51
imp 1605 89
all 1606
imp 1607 89
imp 1608 1278
= 127 0
imp 1610 1278
v n11
* 5 1612
s 1613
+ 1614 1
= 1615 282
imp 1616 89
all 1617
imp 1618 89
+ 287 1613
= 127 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 275 1627
imp 1198 1628
all 1629
all 1630
imp 1631 1314
imp 1632 89
imp 1633 89
imp 255 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 8 256
imp 1643 89
all 1644
imp 1645 89
+ 923 1
= 1647 893
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1642 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1259 1660
imp 1603 1661
imp 1662 89
imp 1611 1663
imp 1664 89
imp 1665 89
imp 1609 1666
imp 1667 89
= 1330 5
imp 1669 89
all 1670
imp 1671 89
imp 1463 1672
imp 1355 1673
imp 1668 1674
imp 1259 1675
imp 1603 1676
all 1677
all 1678
= 224 679
imp 1680 89
all 1681
imp 1682 89
+ 679 1
= 1684 51
imp 1685 89
all 1686
imp 1687 89
imp 1688 1278
v n12
* 5 1690
s 1691
+ 1692 1
= 1693 282
imp 1694 89
all 1695
imp 1696 89
+ 287 1691
= 127 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 275 1705
imp 1198 1706
all 1707
all 1708
imp 1709 1314
imp 1710 89
imp 1711 89
imp 255 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 1330 277
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1329 1725
imp 1726 89
imp 1727 89
imp 1720 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 525 1733
imp 1683 1734
imp 1735 89
imp 1281 1736
imp 1737 89
imp 1738 89
imp 1689 1739
imp 1740 89
imp 260 1628
all 1742
all 1743
imp 1744 318
imp 1745 89
imp 1746 89
imp 255 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 1359
imp 1355 1756
imp 1741 1757
imp 525 1758
imp 1683 1759
all 1760
all 1761
all 1762
spec 1368 17 1489
spec 1763 5 1764
spec 1679 1 1765
spec 1365 51 1766
spec 1599 17 1767
mp 228 1768 1489
imp 790 365
imp 525 1770
imp 108 365
imp 233 1772
all 1773
spec 125 51 1489
spec 1774 17 1775
spec 1771 5 1776
= 229 223
imp 1778 89
all 1779
imp 1780 89
= 224 5
imp 1782 89
all 1783
imp 1784 89
imp 1785 365
imp 1781 1786
spec 1774 223 1775
spec 1787 17 1788
spec 102 51 1489
mp 1781 1789 1790
mp 228 1791 1489
mp 654 1777 1792
mp 117 1793 1489
mp 233 1769 1794
mp 355 1795 1489
spec 175 1 1489
spec 174 0 1797
mp 1506 1798 1489
mp 1565 1796 1799
spec 1403 17 1489
mp 1561 1800 1801
mp 875 1534 1802
mp 117 1803 1489
mp 1513 1514 1804
intro 1805
mp 1507 1509 1806
intro 1807
intro 1808
intro 1809
gen 1810
gen 1811
gen 1812
mp 1410 1502 1813
intro 1814
imp 1373 986
all 1816
all 1817
imp 1818 1392
imp 1819 89
imp 1820 89
imp 255 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
spec 56 1 1489
* 112 127
s 1831
+ 1832 1
= 1833 1378
imp 1834 89
all 1835
imp 1836 89
+ 1383 1831
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1818 1846
imp 1847 89
imp 1848 89
imp 255 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1013 1857
spec 964 1 1489
spec 963 0 1859
spec 1858 51 1860
spec 416 1 1489
mp 416 1861 1862
subst 1829 55 1 1830 1863
gen 1864
mp 1404 1815 1865
intro 1866
imp 1608 191
imp 1610 191
imp 1755 1655
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1259 1874
imp 1603 1875
imp 1876 89
imp 1869 1877
imp 1878 89
imp 1879 89
imp 1868 1880
imp 1881 89
imp 1882 1874
imp 1259 1883
imp 1603 1884
imp 1688 191
imp 260 1706
all 1887
all 1888
imp 1889 318
imp 1890 89
imp 1891 89
imp 255 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 301 277
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 333 1905
imp 1906 89
imp 1907 89
imp 1900 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 233 1913
imp 1683 1914
imp 1915 89
imp 240 1916
imp 1917 89
imp 1918 89
imp 1886 1919
imp 1920 89
imp 1921 1913
imp 233 1922
imp 1683 1923
all 1924
spec 360 127 1489
spec 1925 112 1926
spec 1885 17 1927
mp 1272 1928 1489
mp 525 1929 1489
mp 1351 1930 1489
= 1330 17
imp 1932 89
all 1933
imp 1934 89
+ 971 1
= 1936 17
imp 1937 89
all 1938
imp 1939 89
* 17 679
= 1647 1941
imp 1942 89
all 1943
imp 1944 89
+ 1941 1
= 1946 5
imp 1947 89
all 1948
imp 1949 89
= 1647 5
imp 1951 89
all 1952
imp 1953 89
imp 1950 1954
imp 1945 1955
s 679
+ 1957 1
= 1958 17
imp 1959 89
all 1960
imp 1961 89
= 1958 5
imp 1963 89
all 1964
imp 1965 89
imp 108 1966
imp 1962 1967
all 1968
* 1 385
spec 125 302 1489
spec 1969 1970 1971
spec 1956 5 1972
mp 1334 1973 1489
imp 1045 1298
all 1975
all 1976
imp 1977 1100
imp 1978 89
imp 1979 89
imp 255 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
s 276
= 169 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 1298
all 1994
all 1995
* 112 276
s 1997
+ 1998 1
s 923
* 2000 5
s 2001
= 1999 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 1997
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 1996 2016
imp 2017 89
imp 2018 89
imp 255 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
= 718 112
imp 2028 89
all 2029
imp 2030 89
= 229 256
imp 2032 89
all 2033
imp 2034 89
= 229 679
imp 2036 89
all 2037
imp 2038 89
= 1330 127
imp 2040 89
all 2041
imp 2042 89
s 858
= 169 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 1628
all 2049
all 2050
* 127 858
s 2052
+ 2053 1
s 1957
* 2055 5
s 2056
= 2054 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 2052
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
imp 2051 2071
imp 2072 89
imp 2073 89
imp 255 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1642 1950
imp 2082 2083
imp 2043 2084
imp 2039 2085
= 229 276
imp 2087 89
all 2088
imp 2089 89
= 1647 385
imp 2091 89
all 2092
imp 2093 89
s 1282
= 169 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 1706
all 2100
all 2101
s 1989
* 2103 5
s 2104
= 718 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
imp 2118 89
imp 2102 2119
imp 2120 89
imp 2121 89
imp 255 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
= 169 858
imp 2131 89
all 2132
imp 2133 89
imp 2134 1706
all 2135
all 2136
* 1957 5
s 2138
= 301 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 112
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2137 2153
imp 2154 89
imp 2155 89
imp 255 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 108
imp 2130 2165
imp 2094 2166
imp 2090 2167
all 2168
= 229 858
imp 2170 89
all 2171
imp 2172 89
= 1958 112
imp 2174 89
all 2175
imp 2176 89
s 1612
= 169 2178
imp 2179 89
all 2180
imp 2181 89
v n13
* 5 2183
s 2184
+ 2185 1
= 2186 282
imp 2187 89
all 2188
imp 2189 89
+ 287 2184
= 127 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 275 2198
imp 2182 2199
all 2200
all 2201
s 2044
* 2203 5
s 2204
= 718 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 127
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2218 89
imp 2202 2219
imp 2220 89
imp 2221 89
imp 255 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 1045 2199
all 2231
all 2232
imp 2233 1064
imp 2234 89
imp 2235 89
imp 255 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 108
imp 2230 2245
imp 2177 2246
imp 2173 2247
all 2248
all 2249
= 229 1282
imp 2251 89
all 2252
imp 2253 89
v n14
* 5 2255
s 2256
+ 2257 1
= 2258 282
imp 2259 89
all 2260
imp 2261 89
+ 287 2256
= 127 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 275 2270
imp 1198 2271
all 2272
all 2273
imp 2274 1217
imp 2275 89
imp 2276 89
imp 255 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1045 2271
all 2286
all 2287
imp 2288 1064
imp 2289 89
imp 2290 89
imp 255 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 108
imp 2285 2300
imp 132 2301
imp 2254 2302
all 2303
all 2304
all 2305
spec 1267 385 1489
spec 2306 300 2307
spec 2250 17 2308
spec 2169 1970 2309
spec 2086 5 2310
spec 1787 385 1788
mp 1781 2312 1790
mp 1603 2313 1489
mp 2035 2311 2314
mp 2031 2315 1489
imp 2134 1628
all 2317
all 2318
imp 2319 2153
imp 2320 89
imp 2321 89
imp 255 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
* 112 858
s 2331
+ 2332 1
= 2333 2057
imp 2334 89
all 2335
imp 2336 89
+ 2062 2331
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 2051 2346
imp 2347 89
imp 2348 89
imp 255 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2330 2357
imp 927 1706
all 2359
all 2360
* 112 1282
s 2362
+ 2363 1
= 2364 936
imp 2365 89
all 2366
imp 2367 89
+ 941 2362
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 2361 2377
imp 2378 89
imp 2379 89
imp 255 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 1900 2388
all 2389
spec 964 385 1489
spec 2390 112 2391
spec 2358 1 2392
mp 1325 2393 1489
mp 2027 2316 2394
mp 1988 2395 1489
mp 1940 1974 2396
intro 2397
mp 1334 1489 1489
intro 2399
intro 2400
mp 1336 1489 2401
intro 2402
dne 2403
mp 1334 2398 2404
intro 2405
mp 1329 1489 1489
intro 2407
intro 2408
mp 1336 1489 2409
intro 2410
dne 2411
mp 1329 2406 2412
intro 2413
mp 1337 1489 1489
intro 2415
intro 2416
mp 1339 1489 2417
intro 2418
dne 2419
mp 1337 2414 2420
intro 2421
mp 1325 1489 1489
intro 2423
intro 2424
mp 1339 1489 2425
intro 2426
dne 2427
mp 1325 2422 2428
intro 2429
mp 1340 2430 1489
mp 1935 1489 2431
intro 2432
gen 2433
mp 1342 1931 2434
intro 2435
dne 2436
intro 2437
intro 2438
intro 2439
intro 2440
intro 2441
gen 2442
gen 2443
gen 2444
gen 2445
gen 2446
mp 1369 1867 2447
intro 2448
= 431 5
imp 2450 89
all 2451
imp 2452 89
imp 192 121
imp 2453 2454
spec 379 5 1489
spec 2455 1 2456
= 1273 127
imp 2458 89
all 2459
imp 2460 89
imp 2134 1298
all 2462
all 2463
= 1330 2139
imp 2465 89
all 2466
imp 2467 89
+ 2144 385
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 2464 2477
imp 2478 89
imp 2479 89
imp 255 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 1325 2453
imp 2488 2489
imp 2461 2490
= 1604 385
imp 2492 89
all 2493
imp 2494 89
= 169 1282
imp 2496 89
all 2497
imp 2498 89
imp 2499 1628
all 2500
all 2501
* 1989 5
s 2503
= 718 2504
imp 2505 89
all 2506
imp 2507 89
* 1 2504
+ 2509 127
= 17 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2508 2515
imp 2516 89
imp 2517 89
imp 2502 2518
imp 2519 89
imp 2520 89
imp 255 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2330 376
imp 2529 2530
imp 2495 2531
all 2532
= 1684 112
imp 2534 89
all 2535
imp 2536 89
= 169 1612
imp 2538 89
all 2539
imp 2540 89
imp 2541 1706
all 2542
all 2543
* 2044 5
s 2545
= 718 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 127
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
imp 2559 89
imp 2544 2560
imp 2561 89
imp 2562 89
imp 255 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1045 1706
all 2572
all 2573
imp 2574 1064
imp 2575 89
imp 2576 89
imp 255 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 376
imp 2571 2586
imp 2537 2587
all 2588
all 2589
imp 1198 2199
all 2591
all 2592
imp 2593 1217
imp 2594 89
imp 2595 89
imp 255 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2244 376
imp 2604 2605
imp 132 2606
all 2607
all 2608
all 2609
spec 1249 127 1489
spec 2610 112 2611
spec 2590 17 2612
spec 2533 5 2613
spec 2491 1 2614
mp 132 2615 1489
mp 1228 2616 1489
mp 1242 2617 1489
mp 376 2457 2618
= 0 1
imp 2620 89
imp 365 2621
spec 189 0 1489
spec 2622 1 2623
imp 1325 365
imp 1755 365
all 2626
spec 1254 127 1489
mp 1259 2628 1489
spec 2627 17 2629
spec 2625 1 2630
mp 1242 2631 1489
mp 365 2624 2632
= 1 5
refl 1
law 2635
subst 2634 1 0 1489 2636
mp 2620 2633 2637
intro 2638
mp 192 2619 2639
intro 2640
intro 2641
intro 2642
intro 2643
gen 2644
gen 2645
gen 2646
gen 2647
gen 2648
mp 1268 2449 2649
intro 2650
imp 1041 365
all 2652
imp 1252 2653
all 2654
imp 1013 365
all 2656
ind 1252
imp 384 908
all 2659
all 2660
imp 2661 1002
imp 2662 89
imp 2663 89
imp 255 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 1014
spec 1016 5 1489
spec 2673 1 2674
mp 1013 2675 1489
subst 2634 1 51 2676 2636
spec 92 51 1489
subst 365 51 1 2677 2678
intro 2679
gen 2680
mp 2657 2658 2681
= 169 1957
imp 2683 89
all 2684
imp 2685 89
imp 2686 296
all 2687
all 2688
s 719
* 2690 5
s 2691
= 301 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 112
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2689 2706
imp 2707 89
imp 2708 89
imp 255 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 1201 1314
imp 2718 89
imp 2719 89
imp 255 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
* 1 127
= 5 2729
imp 2730 89
imp 2728 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2717 2736
imp 927 1133
all 2738
all 2739
imp 2740 1030
imp 2741 89
imp 2742 89
imp 255 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 1977 1064
imp 2752 89
imp 2753 89
imp 255 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 5 1970
imp 2763 89
imp 2762 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2751 2769
all 2770
spec 1086 17 1489
spec 2771 5 2772
spec 2737 1 2773
mp 1041 2774 1489
= 1 17
mp 1077 1489 1489
intro 2777
intro 2778
mp 1079 1489 2779
intro 2780
dne 2781
refl 5
law 2783
subst 2776 5 1076 2782 2784
spec 429 1 1489
spec 428 112 2786
imp 2728 365
spec 2788 1 1489
mp 1075 1489 1489
intro 2790
intro 2791
mp 1079 1489 2792
intro 2793
dne 2794
mp 1075 2789 2795
mp 365 2787 2796
mp 525 2797 1489
subst 365 1076 5 2785 2798
mp 233 1489 2799
intro 2800
gen 2801
mp 1082 2775 2802
intro 2803
dne 2804
intro 2805
gen 2806
intro 2807
gen 2808
mp 2655 2682 2809
intro 2810
gen 2811
mp 1255 2651 2812
intro 2813
imp 1755 89
all 2815
imp 1900 89
all 2817
imp 2818 89
spec 969 385 1489
spec 2819 1 2820
* 127 1
= 2822 112
imp 2823 89
all 2824
imp 2825 89
* 385 1
= 2827 5
imp 2828 89
all 2829
imp 2830 89
imp 2319 2477
imp 2832 89
imp 2833 89
imp 255 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
* 256 112
s 2843
+ 2844 1
= 2845 2139
imp 2846 89
all 2847
imp 2848 89
+ 2144 2843
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2319 2858
imp 2859 89
imp 2860 89
imp 255 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2499 1706
all 2870
all 2871
* 679 127
s 2873
+ 2874 1
= 2875 2504
imp 2876 89
all 2877
imp 2878 89
+ 2509 2873
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 2872 2888
imp 2889 89
imp 2890 89
imp 255 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
= 301 2504
imp 2900 89
all 2901
imp 2902 89
+ 2509 112
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2872 2912
imp 2913 89
imp 2914 89
imp 255 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
* 127 5
= 2924 1
imp 2923 2925
imp 2899 2926
imp 2541 2199
all 2928
all 2929
imp 2930 2560
imp 2931 89
imp 2932 89
imp 255 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
= 301 2546
imp 2942 89
all 2943
imp 2944 89
+ 2551 112
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 2930 2954
imp 2955 89
imp 2956 89
imp 255 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 104
imp 2941 2966
all 2967
imp 2288 1100
imp 2969 89
imp 2970 89
imp 255 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2299 104
imp 2979 2980
all 2981
all 2982
spec 1116 256 1489
spec 2983 127 2984
spec 2968 431 2985
spec 2927 17 2986
imp 672 1706
all 2988
all 2989
* 300 5
s 2991
= 2875 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 2873
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 89
imp 2990 3006
imp 3007 89
imp 3008 89
imp 255 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
+ 1612 679
= 169 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 1706
all 3023
all 3024
* 679 112
s 3026
+ 3027 1
+ 858 385
s 3029
* 3030 5
s 3031
= 3028 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 3026
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3025 3046
imp 3047 89
imp 3048 89
imp 255 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 2585 3057
imp 260 2199
all 3059
all 3060
imp 3061 318
imp 3062 89
imp 3063 89
imp 255 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
+ 1690 256
= 169 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 2199
all 3078
all 3079
* 276 112
s 3081
+ 3082 1
+ 1282 127
s 3084
* 3085 5
s 3086
= 3083 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 3081
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3080 3101
imp 3102 89
imp 3103 89
imp 255 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3072 3112
all 3113
= 1647 2504
imp 3115 89
all 3116
imp 3117 89
+ 2509 256
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 2502 3127
imp 3128 89
imp 3129 89
imp 255 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 2544 2954
imp 3139 89
imp 3140 89
imp 255 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 260 2271
all 3150
all 3151
imp 3152 318
imp 3153 89
imp 3154 89
imp 255 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
+ 2183 256
= 169 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 2271
all 3169
all 3170
+ 1612 127
s 3172
* 3173 5
s 3174
= 1158 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 1156
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3171 3189
imp 3190 89
imp 3191 89
imp 255 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3163 3200
all 3201
all 3202
imp 3149 3203
v n15
* 5 3205
s 3206
+ 3207 1
= 3208 282
imp 3209 89
all 3210
imp 3211 89
+ 287 3206
= 127 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 275 3220
imp 260 3221
all 3222
all 3223
imp 3224 318
imp 3225 89
imp 3226 89
imp 255 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 1152 3221
all 3236
all 3237
imp 3238 1176
imp 3239 89
imp 3240 89
imp 255 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3235 3249
all 3250
all 3251
imp 3072 3252
all 3253
spec 1193 256 1489
spec 3254 385 3255
spec 3204 112 3256
mp 3138 3257 1489
spec 3114 5 3258
spec 3058 1 3259
mp 1755 3260 1489
subst 3017 636 127 1489 3261
mp 2869 2987 3262
mp 2842 3263 1489
= 431 431
= 2822 2924
imp 3266 89
spec 3267 1 1489
refl 431
law 3269
mp 3265 3268 3270
intro 3271
subst 2831 431 17 3264 3272
mp 2826 1489 3273
intro 3274
gen 3275
mp 2816 2821 3276
intro 3277
dne 3278
mp 435 1489 3279
intro 3280
gen 3281
mp 131 1489 3282
intro 3283
dne 3284
intro 3285
intro 3286
intro 3287
gen 3288
gen 3289
gen 3290
gen 3291
gen 3292
mp 1250 2814 3293
intro 3294
+ 276 923
= 169 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 1133
all 3301
all 3302
+ 256 302
s 3304
* 3305 5
s 3306
= 1158 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 1156
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3303 3321
imp 3322 89
imp 3323 89
imp 255 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 2751 3332
all 3333
imp 1189 3334
all 3335
imp 384 296
all 3337
all 3338
imp 3339 1002
imp 3340 89
imp 3341 89
imp 255 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
+ 679 0
= 169 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 296
all 3356
all 3357
* 127 112
s 3359
+ 3360 1
+ 385 0
s 3362
* 3363 5
s 3364
= 3361 3365
imp 3366 89
all 3367
imp 3368 89
* 1 3365
+ 3370 3359
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
imp 3378 89
imp 3358 3379
imp 3380 89
imp 3381 89
imp 255 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3350 3390
all 3391
ind 1189
+ 276 0
= 169 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 1133
all 3399
all 3400
+ 256 0
s 3402
* 3403 5
s 3404
= 301 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 112
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3401 3419
imp 3420 89
imp 3421 89
imp 255 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 1 69
= 70 17
imp 384 1133
all 3433
all 3434
imp 3435 1002
imp 3436 89
imp 3437 89
imp 255 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 1014
spec 1016 112 1489
spec 3447 1 3448
mp 3350 3449 1489
subst 2634 1 51 3450 2636
spec 53 5 1489
subst 3432 51 1 3451 3452
refl 59
law 3454
subst 3431 59 5 3453 3455
imp 672 1133
all 3457
all 3458
= 1330 2992
imp 3460 89
all 3461
imp 3462 89
+ 2997 385
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
imp 3459 3472
imp 3473 89
imp 3474 89
imp 255 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
+ 17 0
+ 112 0
= 1 3485
add0 17
law 3487
refl 3484
law 3489
subst 3486 3484 17 3488 3490
subst 3483 17 3484 3491 1489
subst 3430 5 59 3456 3492
intro 3493
gen 3494
mp 3392 3393 3495
imp 2686 1298
all 3497
all 3498
imp 3499 2706
imp 3500 89
imp 3501 89
imp 255 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 1 256
= 5 3511
imp 3512 89
imp 1642 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3510 3518
imp 927 1628
all 3520
all 3521
imp 3522 1030
imp 3523 89
imp 3524 89
imp 255 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
* 1 679
= 5 3534
imp 3535 89
imp 2585 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3533 3541
all 3542
spec 1086 127 1489
spec 3543 5 3544
spec 3519 1 3545
mp 2751 3546 1489
+ 858 1957
= 169 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 1298
all 3553
all 3554
* 256 127
s 3556
+ 3557 1
+ 679 719
s 3559
* 3560 5
s 3561
= 3558 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 3556
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3575 89
imp 3555 3576
imp 3577 89
imp 3578 89
imp 255 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
+ 1282 1989
= 169 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 1628
all 3593
all 3594
s 3296
* 3596 5
s 3597
= 301 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 112
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3595 3612
imp 3613 89
imp 3614 89
imp 255 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
* 431 385
* 2924 256
= 3625 1
* 112 1970
* 127 971
= 3628 2822
subst 2776 5 1970 1489 2784
refl 3627
law 3631
subst 3629 1970 5 3630 3632
* 1 931
= 1 3628
= 3628 1
* 1076 385
* 334 1
* 5 2822
= 3638 3639
spec 86 1 1489
spec 85 112 3641
spec 3640 385 3642
= 3625 3511
= 2822 2729
spec 66 112 1489
spec 3645 1 3646
refl 3624
law 3648
subst 3644 431 1076 3647 3649
= 1 3625
* 2924 1
* 127 59
= 3652 3653
* 385 5
* 3655 1
* 385 59
= 3656 3657
all 3658
spec 86 112 1489
spec 3659 1 3660
spec 3654 385 3661
subst 3651 3624 3627 3662 3649
subst 3636 3624 3637 3650 3663
subst 3636 3637 3634 3643 3664
subst 3635 3627 3634 3665 3632
subst 3626 3637 3634 3643 3650
subst 3626 3634 3627 3666 3667
subst 3626 3627 148 3633 3668
imp 672 1628
all 3670
all 3671
* 2873 858
s 3673
+ 3674 1
= 3675 2992
imp 3676 89
all 3677
imp 3678 89
+ 2997 3673
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 3672 3688
imp 3689 89
imp 3690 89
imp 255 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
s 133
+ 127 168
+ 385 112
s 3702
= 3703 1
+ 17 127
+ 51 3705
+ 385 300
= 1 3707
= 3707 1
+ 51 17
+ 127 3710
+ 51 112
+ 385 3712
= 3713 1
+ 51 133
+ 51 3702
= 3716 229
+ 1 385
= 1273 3718
spec 15 127 1489
spec 3719 17 3720
refl 3715
law 3722
subst 3717 133 3705 3721 3723
+ 385 229
+ 51 1273
= 3725 3726
+ 256 8
+ 5 1604
= 3728 3729
all 3730
spec 34 127 1489
spec 3731 51 3732
spec 3727 17 3733
subst 3714 3715 3706 3724 3734
= 3707 1273
= 300 1
+ 17 51
+ 1 112
= 113 3739
spec 15 17 1489
spec 3740 51 3741
+ 112 51
= 1 3743
= 3743 1
s 3484
s 3485
= 3747 193
refl 3746
law 3749
subst 3748 3484 17 3488 3750
addS 17 0
law 3752
subst 3745 3746 168 3751 3753
refl 3738
law 3755
subst 3744 3738 168 3754 3756
subst 3737 3738 3710 3742 3757
refl 3701
law 3759
subst 3736 168 3710 3758 3760
subst 3709 3711 3706 3735 3761
subst 3708 3701 3706 3762 3760
+ 3705 51
+ 112 385
+ 3765 51
= 3766 1
+ 51 127
+ 17 3768
+ 112 229
+ 51 113
= 3770 3771
+ 127 8
+ 5 128
= 3773 3774
all 3775
spec 34 17 1489
spec 3776 51 3777
spec 3772 127 3778
+ 127 51
+ 17 3780
+ 385 51
+ 112 3782
= 3783 113
spec 3719 51 3720
refl 3781
law 3786
subst 3784 3780 3768 3785 3787
+ 3765 1
+ 112 1273
= 3789 3790
+ 127 5
+ 3792 1
= 3793 3773
all 3794
spec 23 17 1489
spec 3795 127 3796
spec 3791 51 3797
subst 3767 3781 3769 3788 3798
subst 3767 3769 3706 3779 3799
s 3705
= 1 3766
+ 3705 0
s 3803
+ 3765 0
s 3805
= 3806 193
add0 3705
law 3808
refl 3804
law 3810
subst 3807 3803 3705 3809 3811
addS 3705 0
law 3813
subst 3767 3804 3801 3812 3814
refl 3764
law 3816
subst 3802 3764 3801 3815 3817
= 3703 193
refl 3700
law 3820
subst 3819 133 3705 3721 3821
subst 3704 3801 3764 3818 3822
subst 3704 3764 3706 3800 3823
subst 3704 3706 3701 3763 3824
+ 858 679
= 169 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 1298
all 3831
all 3832
+ 679 385
s 3834
* 3835 5
s 3836
= 2845 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 2843
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3850 89
imp 3833 3851
imp 3852 89
imp 3853 89
imp 255 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
+ 1282 276
= 169 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 1628
all 3868
all 3869
s 1148
* 3871 5
s 3872
= 301 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 112
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 89
imp 3870 3887
imp 3888 89
imp 3889 89
imp 255 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
s 3863
= 169 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 1628
all 3904
all 3905
s 3871
* 3907 5
s 3908
= 2333 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 2331
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
imp 3922 89
imp 3906 3923
imp 3924 89
imp 3925 89
imp 255 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3898 3934
spec 2390 133 2391
spec 3935 431 3936
= 3028 3873
imp 3938 89
all 3939
imp 3940 89
+ 3878 3026
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
imp 3949 89
imp 3870 3950
imp 3951 89
imp 3952 89
imp 255 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 1642 3961
spec 3962 1 1489
mp 2762 3963 1489
mp 3862 3937 3964
subst 3699 3700 3701 3825 3965
subst 3623 3624 148 3669 3966
intro 3967
mp 2763 1489 1489
intro 3969
intro 3970
mp 2765 1489 3971
intro 3972
dne 3973
mp 2763 3968 3974
intro 3975
mp 2762 1489 1489
intro 3977
intro 3978
mp 2765 1489 3979
intro 3980
dne 3981
mp 2762 3976 3982
intro 3983
mp 2766 3984 1489
mp 3587 1489 3985
intro 3986
gen 3987
mp 2768 3547 3988
intro 3989
dne 3990
intro 3991
gen 3992
intro 3993
gen 3994
mp 3336 3496 3995
intro 3996
gen 3997
gen 3998
gen 3999
mp 1194 3295 4000
intro 4001
= 718 2692
imp 4003 89
all 4004
imp 4005 89
+ 2697 127
= 17 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4006 4012
imp 4013 89
imp 4014 89
imp 2689 4015
imp 4016 89
imp 4017 89
imp 255 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 2717 104
imp 4026 4027
all 4028
all 4029
imp 1115 4030
all 4031
= 718 242
imp 4033 89
all 4034
imp 4035 89
+ 247 127
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
imp 2661 4045
imp 4046 89
imp 4047 89
imp 255 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 2672 104
imp 4056 4057
all 4058
all 4059
ind 1115
= 17 1
imp 3350 1014
spec 1016 17 1489
spec 4063 1 4064
mp 2672 4065 1489
subst 2634 1 51 4066 2636
spec 4063 5 4064
mp 4056 4068 1489
subst 4062 51 1 4067 4069
intro 4070
intro 4071
gen 4072
gen 4073
mp 4060 4061 4074
= 17 2729
imp 4076 89
imp 2728 4077
imp 4078 89
imp 4079 89
all 4080
imp 1993 1133
all 4082
all 4083
= 301 2002
imp 4085 89
all 4086
imp 4087 89
+ 2007 112
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 4084 4097
imp 4098 89
imp 4099 89
imp 255 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 2464 2153
imp 4109 89
imp 4110 89
imp 255 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 2764
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4108 4124
imp 927 1298
all 4126
all 4127
imp 4128 1030
imp 4129 89
imp 4130 89
imp 255 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 1045 1628
all 4140
all 4141
imp 4142 1064
imp 4143 89
imp 4144 89
imp 255 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 3513
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4139 4158
all 4159
spec 1086 112 1489
spec 4160 17 4161
spec 4125 5 4162
mp 4026 4163 1489
= 17 1970
imp 4165 89
imp 4119 4166
imp 4167 89
imp 4168 89
all 4169
= 718 2002
imp 4171 89
all 4172
imp 4173 89
+ 2007 127
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 4084 4183
imp 4184 89
imp 4185 89
imp 255 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 2048 1298
all 4195
all 4196
= 301 2057
imp 4198 89
all 4199
imp 4200 89
+ 2062 112
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 4209 89
imp 4197 4210
imp 4211 89
imp 4212 89
imp 255 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 2502 2912
imp 4222 89
imp 4223 89
imp 255 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 3513
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4221 4237
spec 3543 112 3544
spec 4238 5 4239
mp 4194 4240 1489
= 112 17
= 127 1
* 17 256
= 4244 1
= 1 112
mp 4165 1489 1489
intro 4247
intro 4248
mp 4167 1489 4249
intro 4250
dne 4251
refl 17
law 4253
subst 4246 17 1970 4252 4254
= 4244 3511
= 718 2139
imp 4257 89
all 4258
imp 4259 89
+ 2144 127
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 89
imp 2464 4269
imp 4270 89
imp 4271 89
imp 255 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 1330 2504
imp 4281 89
all 4282
imp 4283 89
+ 2509 385
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 2502 4293
imp 4294 89
imp 4295 89
imp 255 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4232 4062
imp 4304 4305
imp 3149 104
imp 2571 4307
all 4308
spec 4309 5 1489
spec 4306 1 4310
= 112 386
imp 4312 89
imp 4280 4313
mp 4280 1489 1489
intro 4315
intro 4316
mp 4314 1489 4317
intro 4318
dne 4319
mp 4280 4311 4320
mp 4119 1489 1489
intro 4322
intro 4323
mp 4167 1489 4324
intro 4325
dne 4326
mp 4119 4321 4327
refl 386
law 4329
subst 4256 5 1 4328 4330
subst 4245 1970 17 4255 4331
mp 4312 1489 1489
intro 4333
intro 4334
mp 4314 1489 4335
intro 4336
dne 4337
subst 4243 386 17 4332 4338
mp 4242 1489 4339
intro 4340
gen 4341
mp 4170 4241 4342
intro 4343
dne 4344
mp 37 1489 4345
intro 4346
gen 4347
mp 4081 4164 4348
intro 4349
dne 4350
intro 4351
intro 4352
gen 4353
gen 4354
intro 4355
gen 4356
mp 4032 4075 4357
gen 4358
mp 1117 4002 4359
intro 4360
imp 4081 89
= 112 1970
imp 4363 89
imp 4119 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
* 719 17
s 4370
= 7 4371
imp 4372 89
all 4373
imp 4374 89
* 1 4371
+ 4376 5
= 112 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4375 4382
imp 4383 89
imp 4384 89
all 4385
= 385 268
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 266 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
all 4396
spec 501 5 1489
spec 4397 1 4398
spec 499 112 4399
= 127 3511
imp 4401 89
imp 4232 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
spec 4405 1 1489
= 127 248
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 246 4413
imp 4414 89
= 256 268
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 266 4420
imp 4421 89
= 256 1125
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 1124 4427
imp 4428 89
imp 4422 4429
imp 1198 4430
all 4431
all 4432
= 169 1203
imp 4434 89
all 4435
imp 4436 89
+ 1208 17
= 127 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 4445 89
imp 4433 4446
imp 4447 89
imp 4448 89
imp 4415 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
spec 4117 17 1489
* 51 17
s 4456
= 224 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 51
= 112 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
* 280 127
s 4471
= 279 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 277
= 385 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
imp 882 4485
imp 1045 4486
all 4487
all 4488
imp 4489 4385
imp 4490 89
imp 4491 89
imp 4470 4492
imp 4493 89
spec 4452 5 1489
mp 4470 1489 1489
= 301 1989
imp 4497 89
all 4498
imp 4499 89
= 7 545
imp 4501 89
all 4502
imp 4503 89
* 1 545
+ 4505 5
= 256 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
s 300
* 4514 385
s 4515
= 1120 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 1118
= 256 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4513 4529
imp 4500 4530
* 280 256
s 4532
= 1285 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 1283
= 679 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
imp 688 4546
imp 2048 4547
all 4548
spec 4549 5 1489
spec 4531 1 4550
= 1684 1957
imp 4552 89
all 4553
imp 4554 89
= 301 276
imp 4556 89
all 4557
imp 4558 89
+ 276 1
= 4560 5
imp 4561 89
all 4562
imp 4563 89
imp 4564 1522
imp 4559 4565
spec 1531 256 1532
spec 4566 923 4567
mp 1045 4568 1489
spec 102 256 1489
mp 4555 4569 4570
mp 2686 4551 4571
mp 882 4572 1489
intro 4573
intro 4574
gen 4575
gen 4576
mp 4489 1489 4577
mp 4384 4578 1489
intro 4579
mp 4491 4496 4580
intro 4581
mp 4494 4495 4582
intro 4583
mp 4454 4455 4584
intro 4585
mp 4119 1489 4586
* 2690 17
s 4588
= 973 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 971
= 112 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
= 718 4589
imp 4603 89
all 4604
imp 4605 89
+ 4594 127
= 112 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
* 2000 112
s 4615
= 1330 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 385
= 127 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
= 7 4616
imp 4630 89
all 4631
imp 4632 89
+ 4621 5
= 127 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 4243
imp 4629 4642
* 2055 127
s 4644
= 169 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 17
= 385 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
= 7 4645
imp 4659 89
all 4660
imp 4661 89
+ 4650 5
= 385 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4670 104
imp 4658 4671
all 4672
= 169 545
imp 4674 89
all 4675
imp 4676 89
+ 4505 17
= 256 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4513 104
imp 4685 4686
all 4687
all 4688
= 679 623
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 621 4694
imp 4695 89
= 679 772
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 771 4701
imp 4702 89
imp 4703 104
imp 4696 4704
all 4705
all 4706
all 4707
spec 785 17 1489
spec 4708 5 4709
spec 4689 302 4710
spec 4673 112 4711
spec 4643 1970 4712
mp 4614 4713 1489
= 1330 719
imp 4715 89
all 4716
imp 4717 89
= 1647 923
imp 4719 89
all 4720
imp 4721 89
* 923 112
s 4723
= 7 4724
imp 4725 89
all 4726
imp 4727 89
* 1 4724
+ 4729 5
= 127 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4728 4735
imp 4736 89
= 895 4616
imp 4738 89
all 4739
imp 4740 89
+ 4621 893
= 127 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4737 4749
imp 4722 4750
imp 2686 4486
all 4752
spec 4753 127 1489
spec 4751 1 4754
spec 92 302 1489
mp 4718 4755 4756
mp 4384 4757 1489
mp 4602 4714 4758
mp 4363 4587 4759
intro 4760
mp 4366 4408 4761
intro 4762
mp 4407 1489 4763
intro 4764
gen 4765
mp 4386 4400 4766
intro 4767
dne 4768
intro 4769
mp 1029 1489 1489
intro 4771
intro 4772
mp 1031 1489 4773
intro 4774
dne 4775
mp 1029 4770 4776
intro 4777
mp 930 1489 1489
intro 4779
intro 4780
mp 1031 1489 4781
intro 4782
dne 4783
mp 930 4778 4784
intro 4785
mp 1032 1489 1489
intro 4787
intro 4788
mp 1034 1489 4789
intro 4790
dne 4791
mp 1032 4786 4792
intro 4793
mp 255 1489 1489
intro 4795
intro 4796
mp 1034 1489 4797
intro 4798
dne 4799
mp 255 4794 4800
intro 4801
mp 1035 4802 1489
mp 4369 1489 4803
intro 4804
gen 4805
mp 1037 1489 4806
intro 4807
dne 4808
mp 4362 1489 4809
intro 4810
gen 4811
mp 1040 1489 4812
intro 4813
dne 4814
intro 4815
gen 4816
gen 4817
gen 4818
mp 1087 4361 4819
intro 4820
= 5 51
= 17 51
= 718 4457
imp 4824 89
all 4825
imp 4826 89
+ 4462 127
= 112 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
= 7 4457
imp 4836 89
all 4837
imp 4838 89
+ 4462 5
= 112 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
= 112 1
imp 4847 4848
imp 4835 4849
* 51 112
s 4851
= 169 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 17
= 127 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
= 7 4852
imp 4866 89
all 4867
imp 4868 89
+ 4857 5
= 127 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 104
imp 4865 4878
all 4879
= 256 623
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 621 4885
imp 4886 89
= 256 772
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 771 4892
imp 4893 89
imp 4894 104
imp 4887 4895
all 4896
all 4897
all 4898
spec 785 5 1489
spec 4899 1 4900
spec 783 0 4901
spec 4880 17 4902
spec 4850 51 4903
mp 1001 4904 1489
mp 255 4905 1489
intro 4906
mp 1001 1489 1489
intro 4908
intro 4909
mp 1003 1489 4910
intro 4911
dne 4912
mp 1001 4907 4913
intro 4914
mp 989 1489 1489
intro 4916
intro 4917
mp 1003 1489 4918
intro 4919
dne 4920
mp 989 4915 4921
intro 4922
mp 1004 1489 1489
intro 4924
intro 4925
mp 1006 1489 4926
intro 4927
dne 4928
mp 1004 4923 4929
intro 4930
mp 1006 1489 4797
intro 4932
dne 4933
mp 255 4931 4934
intro 4935
mp 1007 4936 1489
mp 4823 1489 4937
intro 4938
gen 4939
mp 1009 1489 4940
intro 4941
dne 4942
mp 4822 1489 4943
intro 4944
gen 4945
mp 1012 1489 4946
intro 4947
dne 4948
intro 4949
gen 4950
gen 4951
mp 1017 4821 4952
intro 4953
imp 1041 89
all 4955
imp 4956 89
imp 968 4957
all 4958
imp 1013 89
all 4960
imp 4961 89
ind 968
spec 4960 51 1489
mp 416 4964 1862
intro 4965
mp 4962 4963 4966
imp 2717 89
all 4968
imp 4969 89
* 1 17
spec 4968 4971 1489
* 112 256
s 4973
+ 4974 1
= 4975 2692
imp 4976 89
all 4977
imp 4978 89
+ 2697 4973
= 17 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 4987 89
imp 2689 4988
imp 4989 89
imp 4990 89
imp 255 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 1075 4999
* 112 679
s 5001
+ 5002 1
= 5003 936
imp 5004 89
all 5005
imp 5006 89
+ 941 5001
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 89
imp 2740 5016
imp 5017 89
imp 5018 89
imp 255 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 1147 5027
all 5028
spec 964 17 1489
spec 5029 5 5030
spec 5000 1 5031
mp 922 5032 1489
mp 961 4972 5033
intro 5034
mp 4970 1489 5035
intro 5036
gen 5037
mp 967 1489 5038
intro 5039
dne 5040
intro 5041
gen 5042
mp 4959 4967 5043
gen 5044
mp 970 4954 5045
intro 5046
* 127 256
s 5048
+ 5049 1
= 5050 2692
imp 5051 89
all 5052
imp 5053 89
+ 2697 5048
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5054 5060
imp 5061 89
imp 5062 89
imp 2689 5063
imp 5064 89
imp 5065 89
imp 255 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
* 385 679
s 5075
+ 5076 1
= 5077 2002
imp 5078 89
all 5079
imp 5080 89
+ 2007 5075
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 4084 5090
imp 5091 89
imp 5092 89
imp 255 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 7 542
imp 5102 89
all 5103
imp 5104 89
* 1 542
+ 5106 5
= 256 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 275
imp 1993 5115
all 5116
all 5117
imp 5118 89
imp 5089 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 688 275
imp 2048 5127
all 5128
all 5129
imp 5130 89
imp 4209 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
* 17 127
= 858 827
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 825 5145
imp 5146 89
imp 5147 275
imp 260 5148
all 5149
all 5150
imp 5151 89
imp 317 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
all 5160
all 5161
spec 850 5 1489
spec 5162 1 5163
spec 848 300 5164
spec 5139 5140 5165
* 256 276
s 5167
+ 5168 1
= 5169 2057
imp 5170 89
all 5171
imp 5172 89
+ 2062 5167
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 4197 5182
imp 5183 89
imp 5184 89
imp 255 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 2099 1628
all 5194
all 5195
* 679 858
s 5197
+ 5198 1
= 5199 2105
imp 5200 89
all 5201
imp 5202 89
+ 2110 5197
= 17 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 5196 5212
imp 5213 89
imp 5214 89
imp 255 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
= 112 248
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 246 5228
imp 5229 89
= 385 1290
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 1289 5235
imp 5236 89
imp 4393 5237
imp 2048 5238
all 5239
all 5240
= 112 5174
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5173 5246
imp 5247 89
imp 5248 89
imp 5241 5249
imp 5250 89
imp 5251 89
imp 5230 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
spec 5221 5 1489
spec 5255 1 1489
= 224 4852
imp 5260 89
all 5261
imp 5262 89
+ 4857 51
= 127 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
= 229 923
imp 5272 89
all 5273
imp 5274 89
= 229 1957
imp 5276 89
all 5277
imp 5278 89
* 51 127
s 5280
= 7 5281
imp 5282 89
all 5283
imp 5284 89
* 1 5281
+ 5286 5
= 385 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5285 5292
imp 5293 89
imp 5294 4847
imp 5279 5295
spec 5117 0 1489
spec 5296 51 5297
spec 421 385 1489
mp 5275 5298 5299
mp 5271 5300 1489
mp 255 1489 5301
= 5 679
imp 5303 89
* 280 385
s 5305
= 1120 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 1118
= 256 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
+ 280 1
= 5320 1989
imp 5321 89
all 5322
imp 5323 89
+ 4514 1
= 5325 2044
imp 5326 89
all 5327
imp 5328 89
* 4514 256
s 5330
= 7 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 5
= 679 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
* 4514 127
s 5345
= 7 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 5
= 385 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
imp 5344 5359
imp 5329 5360
* 1 276
imp 834 5114
imp 2099 5363
all 5364
spec 5365 6 1489
spec 5361 5362 5366
= 5325 6
imp 5368 89
all 5369
imp 5370 89
imp 1522 5371
spec 175 6 1489
spec 5372 679 5373
mp 1198 5374 1489
mp 5324 5367 5375
= 301 858
imp 5377 89
all 5378
imp 5379 89
* 300 256
s 5381
= 7 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 5
= 679 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
= 1285 5331
imp 5396 89
all 5397
imp 5398 89
+ 5336 1283
= 679 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
imp 5395 5407
imp 5380 5408
* 280 679
s 5410
= 1615 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 1613
= 276 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 834 5424
imp 2499 5425
all 5426
spec 5427 5 1489
spec 5409 1 5428
mp 1198 5429 1489
all 5365
imp 2182 868
all 5432
all 5433
= 301 2044
imp 5435 89
all 5436
imp 5437 89
imp 779 5395
imp 5438 5439
imp 5434 5440
s 1690
= 169 5442
imp 5443 89
all 5444
imp 5445 89
* 168 858
s 5447
= 7 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 5
= 1282 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
imp 5461 834
imp 5446 5462
all 5463
all 5464
imp 5114 834
imp 2099 5466
imp 5465 5467
all 5468
* 168 1282
s 5470
= 7 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 5
= 1612 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 867
imp 672 5485
all 5486
all 5487
imp 688 867
imp 875 5489
imp 5488 5490
all 5491
all 5492
* 168 1612
s 5494
= 7 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 5
= 1690 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
= 1282 681
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 678 5513
imp 5514 89
imp 5508 5515
imp 672 5516
all 5517
all 5518
= 276 798
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 796 5524
imp 5525 89
imp 5526 5461
imp 875 5527
imp 5519 5528
all 5529
all 5530
all 5531
* 168 1690
s 5533
= 7 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 5
= 2183 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 688
imp 672 5548
all 5549
all 5550
imp 882 5484
imp 875 5552
imp 5551 5553
all 5554
all 5555
all 5556
all 5557
= 2255 860
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 857 5563
imp 5564 89
imp 5565 688
imp 672 5566
all 5567
all 5568
= 1690 681
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 678 5574
imp 5575 89
imp 882 5576
imp 875 5577
imp 5569 5578
all 5579
all 5580
all 5581
all 5582
all 5583
spec 891 385 1489
spec 5584 127 5585
spec 5558 112 5586
spec 5532 17 5587
spec 5493 1957 5588
spec 5469 5 5589
spec 5441 1 5590
mp 5431 5591 1489
mp 1993 5592 1489
mp 275 5593 1489
mp 5114 5430 5594
mp 5319 5376 5595
intro 5596
= 25 276
imp 5598 89
all 5599
imp 5600 89
imp 4062 89
imp 5602 1522
imp 121 5603
spec 210 5 1489
spec 5604 679 5605
= 301 6
imp 5607 89
all 5608
imp 5609 89
imp 5610 121
spec 445 5 1489
spec 5611 679 5612
mp 1993 5613 1489
mp 5601 5606 5614
mp 5304 5615 1489
mp 1198 5597 5616
mp 1132 1489 5617
intro 5618
* 17 1282
s 5620
+ 5621 1
s 6
* 5623 127
s 5624
= 5622 5625
imp 5626 89
all 5627
imp 5628 89
* 1 5625
+ 5630 5620
= 385 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5629 5636
imp 5637 89
subst 2776 5 679 1489 2784
* 2203 127
s 5640
= 1285 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 1283
= 385 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
* 1989 112
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 127 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
= 1958 5656
imp 5670 89
all 5671
imp 5672 89
+ 5661 679
= 127 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
+ 1989 1
* 2044 127
s 5683
= 5682 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 276
= 385 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
= 7 5684
imp 5698 89
all 5699
imp 5700 89
+ 5689 5
= 385 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
= 679 1
imp 5709 5710
imp 5697 5711
* 2095 385
s 5713
= 169 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 17
= 256 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
= 7 5714
imp 5728 89
all 5729
imp 5730 89
+ 5719 5
= 256 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5739 104
imp 5727 5740
all 5741
= 169 5382
imp 5743 89
all 5744
imp 5745 89
+ 5387 17
= 679 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5395 104
imp 5754 5755
all 5756
all 5757
= 276 623
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 621 5763
imp 5764 89
= 276 772
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 771 5770
imp 5771 89
imp 5772 104
imp 5765 5773
all 5774
all 5775
all 5776
spec 785 112 1489
spec 5777 17 5778
spec 5758 679 5779
spec 5742 256 5780
spec 5712 1 5781
* 1989 385
s 5783
= 1958 5784
imp 5785 89
all 5786
imp 5787 89
* 1 5784
+ 5789 679
= 256 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5788 5795
imp 5796 89
= 5682 1989
imp 5798 89
all 5799
imp 5800 89
+ 2044 1
= 5802 2044
imp 5803 89
all 5804
imp 5805 89
* 2044 256
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 679 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 5709
imp 5806 5822
spec 5365 679 1489
spec 5823 256 5824
spec 92 1957 1489
mp 5801 5825 5826
mp 5797 5827 1489
mp 5681 5782 5828
= 169 586
imp 5830 89
all 5831
imp 5832 89
* 1 586
+ 5834 17
= 385 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
subst 5842 5 679 1489 1489
mp 5669 5829 5843
subst 5654 256 1 5844 1489
subst 5638 679 5 5639 5845
mp 1132 1489 5846
intro 5847
mp 5304 5619 5848
intro 5849
dne 5850
intro 5851
intro 5852
gen 5853
gen 5854
mp 4084 1489 5855
mp 5089 5856 1489
intro 5857
mp 5092 5302 5858
intro 5859
mp 5095 5259 5860
intro 5861
mp 5257 5258 5862
intro 5863
intro 5864
mp 5118 1489 1489
intro 5866
intro 5867
mp 5120 1489 5868
intro 5869
dne 5870
mp 5118 5865 5871
intro 5872
mp 5089 1489 1489
intro 5874
intro 5875
mp 5120 1489 5876
intro 5877
dne 5878
mp 5089 5873 5879
intro 5880
mp 5121 5881 1489
mp 5223 1489 5882
intro 5883
gen 5884
mp 5123 1489 5885
intro 5886
dne 5887
mp 5193 1489 5888
intro 5889
gen 5890
mp 5126 5166 5891
intro 5892
dne 5893
intro 5894
mp 317 1489 1489
intro 5896
intro 5897
mp 912 1489 5898
intro 5899
dne 5900
mp 317 5895 5901
intro 5902
mp 911 1489 1489
intro 5904
intro 5905
mp 912 1489 5906
intro 5907
dne 5908
mp 911 5903 5909
intro 5910
mp 913 1489 1489
intro 5912
intro 5913
mp 915 1489 5914
intro 5915
dne 5916
mp 913 5911 5917
intro 5918
mp 915 1489 4797
intro 5920
dne 5921
mp 255 5919 5922
intro 5923
mp 916 5924 1489
mp 5101 1489 5925
intro 5926
gen 5927
mp 918 1489 5928
intro 5929
dne 5930
mp 5074 1489 5931
intro 5932
gen 5933
mp 921 1489 5934
intro 5935
dne 5936
intro 5937
gen 5938
gen 5939
gen 5940
mp 965 5047 5941
intro 5942
* 300 679
s 5944
= 7 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 5
= 276 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 89
all 5959
imp 867 89
all 5961
imp 5962 89
= 1282 268
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 266 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
all 5973
spec 501 256 1489
spec 5974 385 5975
spec 5963 5 5976
= 169 5945
imp 5978 89
all 5979
imp 5980 89
+ 5950 17
= 276 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
* 302 276
s 5990
= 7 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 5
= 858 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
* 302 256
s 6005
= 169 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 17
= 679 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
= 7 6006
imp 6020 89
all 6021
imp 6022 89
+ 6011 5
= 679 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 104
imp 6019 6032
* 719 679
s 6034
= 169 6035
imp 6036 89
all 6037
imp 6038 89
* 1 6035
+ 6040 17
= 276 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6039 6046
imp 6047 89
= 7 6035
imp 6049 89
all 6050
imp 6051 89
+ 6040 5
= 276 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 104
imp 6048 6061
all 6062
* 300 276
s 6064
= 169 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 17
= 858 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
= 7 6065
imp 6079 89
all 6080
imp 6081 89
+ 6070 5
= 858 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
imp 6090 104
imp 6078 6091
all 6092
all 6093
= 1282 623
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 621 6099
imp 6100 89
= 1282 772
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 771 6106
imp 6107 89
imp 6108 104
imp 6101 6109
all 6110
all 6111
all 6112
spec 785 385 1489
spec 6113 127 6114
spec 6094 17 6115
spec 6063 1 6116
spec 6033 5 6117
= 718 385
imp 6119 89
all 6120
imp 6121 89
imp 6004 6031
imp 6122 6123
imp 260 5462
all 6125
spec 6126 17 1489
spec 6124 1 6127
mp 1518 6128 1489
mp 5958 6129 1489
mp 4513 6118 6130
mp 4685 6131 1489
subst 6004 1 5 6132 1489
mp 5989 1489 6133
intro 6134
gen 6135
mp 5960 5977 6136
intro 6137
dne 6138
intro 6139
intro 6140
intro 6141
gen 6142
gen 6143
gen 6144
gen 6145
gen 6146
gen 6147
gen 6148
mp 892 5943 6149
intro 6150
imp 529 450
imp 365 6152
all 6153
+ 385 17
+ 6155 1
= 6156 5
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 365 6164
imp 6165 89
imp 6166 89
all 6167
+ 256 112
+ 6169 1
= 6170 5
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 453 6175
imp 6176 89
imp 6177 89
imp 365 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
spec 463 113 1489
spec 6183 5 6184
imp 867 275
imp 1045 6186
all 6187
all 6188
imp 6189 89
imp 1099 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 834 805
imp 260 6199
all 6200
all 6201
imp 6202 89
all 6203
= 1273 5
imp 6205 89
all 6206
imp 6207 89
imp 1329 450
imp 365 6209
all 6210
= 1604 5
imp 6212 89
all 6213
imp 6214 89
imp 867 805
imp 1045 6216
all 6217
all 6218
imp 6219 89
all 6220
imp 6221 89
imp 6215 6222
imp 6211 6223
imp 365 6224
= 1684 5
imp 6226 89
all 6227
imp 6228 89
imp 5461 805
imp 672 6230
all 6231
all 6232
imp 6233 89
all 6234
imp 6235 89
imp 6229 6236
imp 453 6237
imp 365 6238
all 6239
= 1612 681
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 678 6245
imp 6246 89
imp 6247 805
imp 672 6248
all 6249
all 6250
imp 6251 89
all 6252
imp 6253 89
imp 4564 6254
imp 453 6255
imp 365 6256
all 6257
all 6258
spec 818 127 1489
spec 6259 112 6260
spec 6240 17 6261
spec 6225 1 6262
mp 365 6263 1489
mp 6154 6264 1489
= 1273 6155
imp 6266 89
all 6267
imp 6268 89
= 1604 6169
imp 6270 89
all 6271
imp 6272 89
imp 6174 6215
imp 6273 6274
= 1684 17
imp 6276 89
all 6277
imp 6278 89
imp 108 6229
imp 6279 6280
all 6281
spec 125 127 1489
spec 6282 3792 6283
spec 6275 1 6284
= 3792 3792
spec 6267 5 1489
refl 3792
law 6288
mp 6286 6287 6289
intro 6290
mp 6269 6285 6291
mp 6160 6292 1489
mp 6208 6265 6293
= 1330 1203
imp 6295 89
all 6296
imp 6297 89
+ 1208 385
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 5461 275
imp 1198 6307
all 6308
all 6309
imp 6310 89
imp 6306 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
* 719 112
s 6320
= 718 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 127
= 5 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
= 127 5107
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 5105 6339
imp 6340 89
= 112 5107
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 5105 6346
imp 6347 89
imp 6341 6348
imp 1045 6349
all 6350
all 6351
imp 6352 89
imp 6334 6353
imp 6354 89
imp 6355 89
all 6356
imp 1329 577
imp 365 6358
all 6359
imp 1646 658
imp 365 6361
all 6362
* 923 127
s 6364
= 169 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 17
= 5 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
= 385 681
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 678 6383
imp 6384 89
imp 6385 695
imp 1198 6386
all 6387
all 6388
imp 6389 89
imp 6378 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 333 6395
imp 6363 6396
imp 654 6397
imp 333 533
imp 365 6399
all 6400
= 5 4678
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 4677 6406
imp 6407 89
= 256 827
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 825 6413
imp 6414 89
= 112 827
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 825 6420
imp 6421 89
imp 6415 6422
imp 672 6423
all 6424
all 6425
imp 6426 89
imp 6408 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 529 6432
imp 6401 6433
imp 525 6434
all 6435
spec 711 1 1489
spec 710 5 6437
spec 6436 112 6438
spec 6398 17 6439
mp 233 6440 1489
mp 6360 6441 1489
= 6170 17
imp 6443 89
all 6444
imp 6445 89
= 113 6169
imp 6447 89
all 6448
imp 6449 89
+ 679 127
= 128 6451
imp 6452 89
all 6453
imp 6454 89
+ 6451 1
= 6456 5
imp 6457 89
all 6458
imp 6459 89
imp 6460 790
imp 6455 6461
imp 108 6208
imp 1448 6463
all 6464
spec 125 17 1489
spec 6465 6155 6466
spec 6462 5 6467
+ 17 385
= 6469 6155
spec 6448 385 1489
spec 3740 385 3741
mp 6470 6471 6472
intro 6473
mp 6450 6468 6474
mp 6446 6475 1489
mp 117 6442 6476
= 1647 2139
imp 6478 89
all 6479
imp 6480 89
+ 2144 256
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
imp 5484 275
imp 2134 6490
all 6491
all 6492
imp 6493 89
imp 6489 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
spec 6500 1 1489
imp 867 6348
imp 1045 6504
all 6505
all 6506
imp 6507 89
imp 6334 6508
imp 6509 89
spec 6314 17 1489
mp 6334 1489 1489
= 385 5388
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 5386 6517
imp 6518 89
= 127 5388
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 5386 6524
imp 6525 89
imp 6519 6526
imp 4559 6527
= 385 827
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 825 6533
imp 6534 89
imp 6415 6535
imp 2134 6536
all 6537
spec 6538 5 1489
spec 6528 1 6539
mp 1045 6540 1489
* 300 858
s 6542
= 7 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 5
= 1282 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
imp 6556 6519
imp 4559 6557
imp 5484 6415
imp 2134 6559
all 6560
spec 6561 5 1489
spec 6558 1 6562
mp 1045 6563 1489
mp 867 6564 1489
mp 6341 6541 6565
intro 6566
intro 6567
gen 6568
gen 6569
mp 6507 6512 6570
intro 6571
mp 6510 6511 6572
intro 6573
mp 6316 6503 6574
intro 6575
intro 6576
mp 6352 1489 1489
intro 6578
intro 6579
mp 6354 1489 6580
intro 6581
dne 6582
mp 6352 6577 6583
intro 6584
intro 6512
intro 6586
mp 6354 1489 6587
intro 6588
dne 6589
mp 6334 6585 6590
intro 6591
mp 6355 6592 1489
mp 6502 1489 6593
intro 6594
gen 6595
mp 6357 6477 6596
intro 6597
dne 6598
mp 6319 1489 6599
intro 6600
gen 6601
mp 6204 6294 6602
intro 6603
dne 6604
intro 6605
mp 6160 1489 1489
intro 6607
intro 6608
mp 6162 1489 6609
intro 6610
dne 6611
mp 6160 6606 6612
intro 6613
mp 6154 1489 1489
intro 6615
intro 6616
mp 6162 1489 6617
intro 6618
dne 6619
mp 6154 6614 6620
intro 6621
mp 6163 1489 1489
intro 6623
intro 6624
mp 6165 1489 6625
intro 6626
dne 6627
mp 6163 6622 6628
intro 6629
mp 365 1489 1489
intro 6631
intro 6632
mp 6165 1489 6633
intro 6634
dne 6635
mp 365 6630 6636
intro 6637
mp 6166 6638 1489
mp 6198 1489 6639
intro 6640
gen 6641
mp 6168 6185 6642
intro 6643
dne 6644
gen 6645
gen 6646
gen 6647
gen 6648
mp 851 6151 6649
intro 6650
= 169 127
imp 6652 89
all 6653
imp 6654 89
imp 834 6348
imp 6655 6656
all 6657
all 6658
imp 6659 89
all 6660
imp 6661 89
imp 333 6662
all 6663
= 25 17
imp 6665 89
all 6666
imp 6667 89
spec 6663 5 1489
spec 92 5 1489
mp 6668 6669 6670
intro 6671
= 169 302
imp 6673 89
all 6674
imp 6675 89
imp 6676 6656
all 6677
all 6678
imp 6679 89
all 6680
imp 6681 89
imp 584 6682
imp 6663 6683
all 6684
= 2 17
imp 6686 89
all 6687
imp 6688 89
imp 384 806
all 6690
all 6691
imp 6692 89
all 6693
imp 6694 89
imp 6689 6695
ind 6663
= 0 268
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 266 6702
imp 6703 89
imp 5114 6704
imp 384 6705
all 6706
all 6707
spec 6693 0 1489
= 301 0
imp 6710 89
all 6711
imp 6712 89
imp 97 1522
imp 6713 6714
spec 1531 0 1532
spec 6715 5 6716
mp 384 6717 1489
spec 97 5 1489
mp 6689 6718 6719
mp 1513 1514 6720
intro 6721
dne 6722
intro 6723
intro 6724
gen 6725
gen 6726
mp 6708 6709 6727
intro 6728
intro 6729
mp 6696 6697 6730
mp 333 1489 1489
= 169 719
imp 6733 89
all 6734
imp 6735 89
imp 867 695
imp 6736 6737
all 6738
all 6739
imp 6740 89
all 6741
imp 6742 89
imp 5395 89
all 6744
imp 834 89
all 6746
imp 6747 89
= 858 268
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 266 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
all 6758
spec 501 385 1489
spec 6759 127 6760
spec 6748 5 6761
imp 5461 6422
imp 927 6763
all 6764
all 6765
imp 6766 89
all 6767
imp 6768 89
* 302 385
s 6770
= 169 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 17
= 5 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
imp 6535 6422
imp 260 6785
all 6786
all 6787
imp 6788 89
imp 6784 6789
imp 6790 89
imp 6791 89
all 6792
= 59 256
imp 6794 89
all 6795
imp 6796 89
imp 1329 6797
imp 365 6798
all 6799
* 719 256
s 6801
= 169 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 17
= 5 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
= 256 860
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 857 6820
imp 6821 89
= 112 860
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 857 6827
imp 6828 89
imp 6822 6829
imp 1045 6830
all 6831
all 6832
imp 6833 89
imp 6815 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 1329 6839
imp 6800 6840
imp 1259 6841
= 59 679
imp 6843 89
all 6844
imp 6845 89
imp 333 6846
imp 365 6847
all 6848
= 5 5982
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 5981 6854
imp 6855 89
= 679 5454
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 5452 6861
imp 6862 89
= 112 5454
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 5452 6868
imp 6869 89
imp 6863 6870
imp 672 6871
all 6872
all 6873
imp 6874 89
imp 6856 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 1646 6880
imp 6849 6881
imp 2035 6882
all 6883
= 276 681
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 678 6889
imp 6890 89
imp 6891 695
imp 672 6892
all 6893
all 6894
imp 6895 89
imp 668 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 333 6901
imp 661 6902
imp 654 6903
all 6904
all 6905
spec 711 5 1489
spec 6906 112 6907
spec 6884 17 6908
spec 6842 1 6909
mp 525 6910 1489
= 8 679
imp 6912 89
all 6913
imp 6914 89
imp 6915 6797
imp 365 6916
spec 6917 1 1489
mp 365 6918 1489
= 128 256
imp 6920 89
all 6921
imp 6922 89
= 25 385
imp 6924 89
all 6925
imp 6926 89
imp 6208 108
imp 6927 6928
spec 125 1 1489
spec 124 112 6930
spec 6929 385 6931
mp 529 6932 1489
mp 6923 6933 1489
mp 1646 6919 6934
intro 6935
intro 6936
gen 6937
mp 536 6911 6938
= 1684 127
imp 6940 89
all 6941
imp 6942 89
imp 4564 108
imp 5601 6944
spec 124 256 6930
spec 6945 112 6946
* 302 679
s 6948
= 7 6949
imp 6950 89
all 6951
imp 6952 89
* 1 6949
+ 6954 5
= 276 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
= 8 276
imp 6963 89
all 6964
imp 6965 89
imp 6962 6966
= 8 858
imp 6968 89
all 6969
imp 6970 89
imp 867 6971
all 6972
= 8 1282
imp 6974 89
all 6975
imp 6976 89
imp 5970 6977
all 6978
all 6979
spec 716 256 1489
spec 6980 385 6981
spec 6973 17 6982
spec 6967 1 6983
mp 5395 6984 1489
mp 6915 6947 6985
mp 6943 6986 1489
mp 529 6939 6987
imp 5484 6829
imp 2686 6989
all 6990
all 6991
imp 6992 89
all 6993
imp 6994 89
spec 6993 1 1489
= 5 385
imp 6997 89
= 301 679
imp 6999 89
all 7000
imp 7001 89
= 256 6083
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 6082 7007
imp 7008 89
= 127 6083
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 6082 7014
imp 7015 89
imp 7009 7016
imp 7002 7017
= 385 5454
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 5452 7023
imp 7024 89
imp 6863 7025
imp 1198 7026
all 7027
spec 7028 5 1489
spec 7018 1 7029
mp 260 7030 1489
* 300 1282
s 7032
= 7 7033
imp 7034 89
all 7035
imp 7036 89
* 1 7033
+ 7038 5
= 1612 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7037 7044
imp 7045 89
imp 7046 7009
imp 7002 7047
imp 5508 6863
imp 1198 7049
all 7050
spec 7051 5 1489
spec 7048 1 7052
mp 260 7053 1489
mp 5461 7054 1489
mp 6535 7031 7055
intro 7056
= 25 256
imp 7058 89
all 7059
imp 7060 89
spec 5604 385 5605
spec 5611 385 5612
mp 927 7063 1489
mp 7061 7062 7064
mp 6998 7065 1489
mp 260 7057 7066
mp 6422 1489 7067
intro 7068
* 6 276
s 7070
= 169 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 17
= 127 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
subst 2776 5 385 1489 2784
* 923 858
s 7086
= 7 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 5
= 1282 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
* 1957 276
s 7101
= 7 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 5
= 127 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 718 7087
imp 7116 89
all 7117
imp 7118 89
+ 7092 127
= 1282 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
* 1957 1282
s 7128
= 1330 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 385
= 1612 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
= 7 7129
imp 7143 89
all 7144
imp 7145 89
+ 7134 5
= 1612 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 4243
imp 7142 7155
* 1989 1612
s 7157
= 169 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 17
= 1690 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
= 7 7158
imp 7172 89
all 7173
imp 7174 89
+ 7163 5
= 1690 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 104
imp 7171 7184
all 7185
* 300 1690
s 7187
= 169 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 17
= 2183 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
= 7 7188
imp 7202 89
all 7203
imp 7204 89
+ 7193 5
= 2183 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 7213 104
imp 7201 7214
all 7215
all 7216
= 2255 623
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 621 7222
imp 7223 89
= 2255 772
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 771 7229
imp 7230 89
imp 7231 104
imp 7224 7232
all 7233
all 7234
all 7235
spec 785 858 1489
spec 7236 276 7237
spec 7217 385 7238
spec 7186 112 7239
spec 7156 1 7240
mp 7127 7241 1489
mp 7100 7242 1489
subst 7115 112 1 7243 1489
intro 7244
* 6 1282
s 7246
= 169 7247
imp 7248 89
all 7249
imp 7250 89
* 1 7247
+ 7252 17
= 1612 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7251 7258
imp 7259 89
= 1 256
refl 385
law 7262
subst 7261 385 5 7085 7263
subst 7260 5 385 7264 1489
mp 7100 7245 7265
subst 7084 385 5 7085 7266
mp 6422 1489 7267
intro 7268
mp 6998 7069 7269
intro 7270
dne 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 6766 6996 7276
intro 7277
intro 7278
mp 6788 1489 1489
intro 7280
intro 7281
mp 6790 1489 7282
intro 7283
dne 7284
mp 6788 7279 7285
intro 7286
mp 6784 1489 1489
intro 7288
intro 7289
mp 6790 1489 7290
intro 7291
dne 7292
mp 6784 7287 7293
intro 7294
mp 6791 7295 1489
mp 6995 1489 7296
intro 7297
gen 7298
mp 6793 6988 7299
intro 7300
dne 7301
mp 6769 1489 7302
intro 7303
gen 7304
mp 6745 6762 7305
intro 7306
dne 7307
mp 6743 1489 7308
intro 7309
gen 7310
mp 6661 6732 7311
intro 7312
dne 7313
intro 7314
= 25 168
imp 7316 89
all 7317
imp 7318 89
imp 186 108
imp 7319 7320
spec 124 193 6930
spec 7321 17 7322
spec 102 1 1489
mp 102 7323 7324
mp 584 7325 1489
mp 333 7315 7326
intro 7327
intro 7328
gen 7329
mp 6685 6731 7330
mp 6664 6672 7331
intro 7332
intro 7333
intro 7334
gen 7335
gen 7336
gen 7337
gen 7338
mp 819 6651 7339
intro 7340
+ 631 5
= 7342 385
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 771 7347
imp 7348 89
+ 631 17
= 7350 385
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 621 7355
imp 7356 89
= 301 6771
imp 7358 89
all 7359
imp 7360 89
* 6771 1
+ 7362 112
= 7363 256
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
= 7 6771
imp 7371 89
all 7372
imp 7373 89
+ 7362 5
= 7375 256
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 7382 4062
imp 7370 7383
* 6802 1
+ 7385 17
= 7386 679
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 6806 7391
imp 7392 89
= 7 6802
imp 7394 89
all 7395
imp 7396 89
+ 7385 5
= 7398 679
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7397 7403
imp 7404 89
imp 7405 104
imp 7393 7406
all 7407
= 742 276
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 741 7413
imp 7414 89
= 470 276
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 468 7420
imp 7421 89
imp 7422 104
imp 7415 7423
all 7424
all 7425
spec 761 127 1489
spec 7426 261 7427
spec 7408 5 7428
spec 7384 1 7429
+ 6776 5
= 256 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7374 7436
imp 7437 89
imp 7438 7382
* 674 1
+ 7440 5
= 7441 679
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 678 7446
imp 7447 89
imp 688 7448
all 7449
= 276 268
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 266 7455
imp 7456 89
= 484 276
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 266 7462
imp 7463 89
imp 7457 7464
all 7465
all 7466
spec 766 127 1489
spec 7467 112 7468
spec 7450 17 7469
spec 7439 5 7470
mp 630 7471 1489
mp 7357 7430 7472
spec 7439 1 7470
mp 779 7474 1489
mp 7349 7473 7475
intro 7476
intro 7477
gen 7478
gen 7479
gen 7480
gen 7481
gen 7482
mp 786 7341 7483
intro 7484
mp 266 1489 1489
intro 7486
intro 7487
mp 274 1489 7488
intro 7489
dne 7490
mp 266 1489 7491
mp 272 1489 1489
intro 7493
intro 7494
mp 274 1489 7495
intro 7496
dne 7497
spec 7352 1 1489
* 589 5
+ 7500 17
= 7501 1
= 1 385
refl 127
law 7504
subst 7503 127 268 1489 7505
= 7501 42
= 631 622
spec 66 262 1489
spec 7508 1 7509
refl 484
law 7511
subst 7507 483 267 7510 7512
subst 7502 268 127 7506 7513
mp 485 7499 7514
intro 7515
mp 7354 1489 7516
intro 7517
gen 7518
mp 271 7498 7519
intro 7520
dne 7521
mp 488 7492 7522
intro 7523
intro 7524
gen 7525
gen 7526
gen 7527
gen 7528
mp 767 7485 7529
intro 7530
imp 728 89
all 7532
+ 303 17
= 724 7534
+ 1 127
= 7536 3739
= 127 112
imp 7537 7538
= 3718 13
= 385 5
imp 7540 7541
all 7542
spec 46 112 1489
spec 7543 17 7544
spec 7539 303 7545
+ 4370 127
= 7547 1
= 256 1
* 719 1
+ 7550 112
+ 4370 112
= 7551 7552
imp 333 4062
imp 121 7554
spec 214 5 1489
spec 7555 1 7556
= 301 719
imp 7558 89
all 7559
imp 7560 89
= 718 923
imp 7562 89
all 7563
imp 7564 89
+ 1049 112
= 7566 256
+ 7550 127
= 7568 256
imp 7569 204
imp 7567 7570
imp 7565 7571
= 1330 1957
imp 7573 89
all 7574
imp 7575 89
+ 1202 127
= 7577 679
* 923 1
+ 7579 385
= 7580 679
imp 7581 204
imp 7578 7582
imp 7576 7583
all 7584
= 1647 1989
imp 7586 89
all 7587
imp 7588 89
+ 2138 385
= 7590 276
* 1957 1
+ 7592 17
= 7593 276
imp 7594 204
imp 7591 7595
imp 7589 7596
all 7597
all 7598
= 718 2044
imp 7600 89
all 7601
imp 7602 89
+ 2503 112
= 7604 858
* 1989 1
+ 7606 17
= 7607 858
imp 7608 204
imp 7605 7609
imp 7603 7610
all 7611
all 7612
all 7613
= 724 1282
= 727 1282
imp 7616 204
imp 7615 7617
imp 723 7618
all 7619
all 7620
all 7621
all 7622
spec 736 385 1489
spec 7623 127 7624
spec 7614 17 7625
spec 7599 112 7626
spec 7585 1 7627
spec 7572 5 7628
mp 7561 7629 1489
mp 728 7630 1489
mp 725 7631 1489
mp 108 7557 7632
= 1330 923
imp 7634 89
all 7635
imp 7636 89
= 7547 256
= 7551 256
imp 7639 333
imp 7638 7640
imp 7637 7641
= 1647 1957
imp 7643 89
all 7644
imp 7645 89
+ 1202 385
= 7647 679
+ 7579 127
= 7649 679
imp 7650 204
imp 7648 7651
imp 7646 7652
all 7653
= 1958 1989
imp 7655 89
all 7656
imp 7657 89
+ 2138 256
= 7659 276
imp 7660 7595
imp 7658 7661
all 7662
all 7663
spec 7614 112 7625
spec 7664 17 7665
spec 7654 5 7666
spec 7642 1 7667
mp 723 7668 1489
mp 725 7669 1489
mp 728 7670 1489
mp 204 7633 7671
subst 2776 5 1 7672 2784
subst 2634 1 5 7673 2636
refl 7534
law 7675
subst 7553 5 1 7674 7676
= 1 7566
refl 727
law 7679
subst 7678 727 385 1489 7680
subst 7549 727 7534 7677 7681
subst 7548 385 7534 7682 1489
mp 7535 7546 7683
mp 4242 1489 7684
intro 7685
gen 7686
mp 7533 1489 7687
intro 7688
dne 7689
mp 37 1489 7690
intro 7691
gen 7692
mp 745 1489 7693
intro 7694
dne 7695
intro 7696
mp 753 1489 1489
intro 7698
intro 7699
mp 755 1489 7700
intro 7701
dne 7702
mp 753 7697 7703
intro 7704
mp 468 1489 1489
intro 7706
intro 7707
mp 755 1489 7708
intro 7709
dne 7710
mp 468 7705 7711
intro 7712
mp 756 7713 1489
intro 7714
mp 746 1489 1489
intro 7716
intro 7717
mp 748 1489 7718
intro 7719
dne 7720
mp 746 7715 7721
intro 7722
mp 741 1489 1489
intro 7724
intro 7725
mp 748 1489 7726
intro 7727
dne 7728
mp 741 7723 7729
intro 7730
mp 749 7731 1489
intro 7732
intro 7733
gen 7734
gen 7735
gen 7736
gen 7737
mp 762 7531 7738
intro 7739
s 7547
+ 7741 1
= 7742 7547
imp 7743 89
all 7744
imp 7745 89
spec 181 724 1489
+ 7566 1
= 7748 7547
imp 7749 89
all 7750
imp 7751 89
= 7742 7566
imp 7753 89
all 7754
imp 7755 89
+ 4723 385
s 7757
+ 7758 1
* 923 17
+ 7760 127
= 7759 7761
imp 7762 89
all 7763
imp 7764 89
+ 7761 1
= 7766 5
imp 7767 89
all 7768
imp 7769 89
= 7759 5
imp 7771 89
all 7772
imp 7773 89
imp 7770 7774
imp 7765 7775
* 1957 127
+ 7777 256
s 7778
+ 7779 1
= 7780 17
imp 7781 89
all 7782
imp 7783 89
= 7780 5
imp 7785 89
all 7786
imp 7787 89
imp 108 7788
imp 7784 7789
all 7790
s 724
spec 125 7792 1489
spec 7791 727 7793
spec 7776 724 7794
+ 4370 719
+ 7796 1
= 7797 7566
imp 7798 89
all 7799
imp 7800 89
= 7742 7796
imp 7802 89
all 7803
imp 7804 89
+ 4723 923
= 7759 7806
imp 7807 89
all 7808
imp 7809 89
+ 7806 1
= 7811 5
imp 7812 89
all 7813
imp 7814 89
imp 7815 7774
imp 7810 7816
+ 303 302
spec 7791 7818 7793
spec 7817 727 7819
+ 4370 302
+ 7821 1
= 7822 7796
imp 7823 89
all 7824
imp 7825 89
= 7742 7821
imp 7827 89
all 7828
imp 7829 89
+ 4723 719
= 7759 7831
imp 7832 89
all 7833
imp 7834 89
+ 7831 1
= 7836 5
imp 7837 89
all 7838
imp 7839 89
imp 7840 7774
imp 7835 7841
+ 303 300
spec 7791 7843 7793
spec 7842 7818 7844
= 7792 7843
= 7741 1
imp 7847 7774
spec 110 7792 1489
spec 7848 7843 7849
= 1 7821
addS 303 112
law 7852
refl 7843
law 7854
subst 7851 7843 7792 7853 7855
mp 7846 7850 7856
mp 7830 7845 7857
+ 4370 1
= 7859 4370
imp 7860 89
all 7861
imp 7862 89
+ 4723 1
= 7864 4723
imp 7865 89
all 7866
imp 7867 89
+ 4723 5
= 7836 7869
imp 7870 89
all 7871
imp 7872 89
imp 1672 7873
imp 7868 7874
+ 7777 1
= 7876 7777
imp 7877 89
all 7878
imp 7879 89
+ 7777 17
+ 7881 1
+ 7777 5
= 7882 7883
imp 7884 89
all 7885
imp 7886 89
imp 108 7887
imp 7880 7888
all 7889
+ 5783 1
= 7891 112
imp 7892 89
all 7893
imp 7894 89
+ 5783 17
+ 7896 1
= 7897 135
imp 7898 89
all 7899
imp 7900 89
imp 108 7901
imp 7895 7902
all 7903
all 7904
spec 144 303 1489
spec 7905 303 7906
spec 7890 300 7907
spec 7875 302 7908
spec 92 303 1489
mp 7863 7909 7910
mp 723 7911 1489
mp 7826 7858 7912
mp 7805 7820 7913
+ 1049 1
= 7915 7566
imp 7916 89
all 7917
imp 7918 89
= 7797 1049
imp 7920 89
all 7921
imp 7922 89
= 7811 7760
imp 7924 89
all 7925
imp 7926 89
+ 7760 1
= 7928 5
imp 7929 89
all 7930
imp 7931 89
imp 7932 7815
imp 7927 7933
+ 7777 1957
+ 7935 1
= 7936 17
imp 7937 89
all 7938
imp 7939 89
= 7936 5
imp 7941 89
all 7942
imp 7943 89
imp 108 7944
imp 7940 7945
all 7946
spec 125 7818 1489
spec 7947 726 7948
spec 7934 727 7949
* 719 168
+ 7951 1
= 7952 1049
imp 7953 89
all 7954
imp 7955 89
= 7797 7951
imp 7957 89
all 7958
imp 7959 89
* 923 300
= 7811 7961
imp 7962 89
all 7963
imp 7964 89
+ 7961 1
= 7966 5
imp 7967 89
all 7968
imp 7969 89
imp 7970 7815
imp 7965 7971
* 302 6
spec 7947 7973 7948
spec 7972 726 7974
= 7818 7973
= 7796 1
imp 7977 7815
spec 110 7818 1489
spec 7978 7973 7979
= 1 7951
mulS 302 5
law 7982
refl 7973
law 7984
subst 7981 7973 7818 7983 7985
mp 7976 7980 7986
mp 7960 7975 7987
= 7966 1202
imp 7989 89
all 7990
imp 7991 89
imp 1522 7992
imp 4722 7993
= 1958 1957
imp 7995 89
all 7996
imp 7997 89
* 1957 17
+ 7999 1
= 8000 2138
imp 8001 89
all 8002
imp 8003 89
imp 108 8004
imp 7998 8005
all 8006
= 5682 112
imp 8008 89
all 8009
imp 8010 89
* 1989 17
+ 8012 1
= 8013 148
imp 8014 89
all 8015
imp 8016 89
imp 108 8017
imp 8011 8018
all 8019
all 8020
spec 157 302 1489
spec 8021 302 8022
spec 8007 6 8023
spec 7994 1 8024
mp 4718 8025 4756
mp 186 8026 1489
mp 7956 7988 8027
mp 7923 7950 8028
= 727 727
spec 7917 17 1489
mp 8030 8031 7680
intro 8032
mp 7919 8029 8033
mp 7801 7914 8034
mp 7756 7795 8035
= 727 724
= 7566 1
imp 8038 7770
spec 110 727 1489
spec 8039 724 8040
= 1 7547
refl 724
law 8043
subst 8042 724 385 1489 8044
subst 8038 385 724 8045 1489
mp 8037 8041 8046
mp 7752 8036 8047
mp 7746 7747 8048
intro 8049
imp 204 89
spec 220 5 1508
mp 8051 8052 1489
mp 186 8050 8053
intro 8054
dne 8055
intro 8056
intro 8057
intro 8058
gen 8059
gen 8060
gen 8061
gen 8062
gen 8063
gen 8064
mp 737 7740 8065
intro 8066
+ 5 267
= 8068 127
spec 6925 267 1489
* 5 589
+ 17 8071
= 8072 1
= 25 42
spec 15 5 1489
spec 8074 267 8075
subst 8073 268 127 7506 8076
mp 8069 8070 8077
intro 8078
mp 6927 1489 8079
intro 8080
gen 8081
mp 271 7498 8082
intro 8083
dne 8084
intro 8085
gen 8086
gen 8087
gen 8088
gen 8089
mp 717 8067 8090
intro 8091
= 7 127
imp 8093 89
all 8094
imp 8095 89
* 6 385
s 8097
* 8098 1
* 6771 17
s 8100
= 8099 8101
imp 8102 89
all 8103
imp 8104 89
imp 8096 8105
all 8106
imp 8107 89
all 8108
imp 204 533
imp 365 8110
all 8111
* 6 256
s 8113
* 8114 1
* 5382 17
s 8116
= 8115 8117
imp 8118 89
all 8119
imp 8120 89
imp 584 8121
all 8122
imp 8123 89
all 8124
imp 8125 89
imp 8112 8126
imp 525 8127
spec 603 17 1489
spec 8128 5 8129
mp 654 8130 1489
mp 661 8131 1489
+ 6776 112
= 5 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 7361 8138
imp 8139 89
imp 834 6422
imp 260 8141
all 8142
all 8143
imp 8144 89
imp 8140 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
s 7500
* 588 385
+ 8152 17
* 8151 8153
+ 385 8154
= 8155 623
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 621 8160
imp 8161 89
* 6802 112
s 8163
* 6801 679
+ 8165 127
* 8164 8166
+ 679 8167
= 8168 681
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 678 8173
imp 8174 89
imp 688 8175
imp 672 8176
all 8177
all 8178
imp 8179 89
imp 8162 8180
imp 8181 89
s 483
* 261 127
+ 8184 5
* 8183 8185
+ 127 8186
spec 8148 8187 1489
= 25 588
imp 8189 89
all 8190
imp 8191 89
imp 121 5610
spec 175 5 1489
spec 8193 261 8194
= 128 588
imp 8196 89
all 8197
imp 8198 89
= 25 127
imp 8200 89
all 8201
imp 8202 89
= 113 385
imp 8204 89
all 8205
imp 8206 89
imp 6208 121
imp 8207 8208
= 128 17
imp 8210 89
all 8211
imp 8212 89
imp 108 790
imp 8213 8214
all 8215
spec 125 5 1489
spec 8216 112 8217
spec 8209 261 8218
mp 8203 8219 1489
+ 5280 1
= 8221 588
imp 8222 89
all 8223
imp 8224 89
= 128 5280
imp 8226 89
all 8227
imp 8228 89
* 51 385
= 1273 8230
imp 8231 89
all 8232
imp 8233 89
+ 8230 1
= 8235 5
imp 8236 89
all 8237
imp 8238 89
imp 8239 6208
imp 8234 8240
= 1604 17
imp 8242 89
all 8243
imp 8244 89
imp 108 6215
imp 8245 8246
all 8247
spec 125 112 1489
spec 8248 4851 8249
spec 8241 261 8250
= 112 4851
imp 4243 6208
spec 110 112 1489
spec 8253 4851 8254
= 1 5280
spec 56 112 1489
refl 4851
law 8258
subst 8256 4851 112 8257 8259
mp 8252 8255 8260
mp 8229 8251 8261
= 128 127
imp 8263 89
all 8264
imp 8265 89
= 229 300
imp 8267 89
all 8268
imp 8269 89
= 229 302
imp 8271 89
all 8272
imp 8273 89
= 8235 303
imp 8275 89
all 8276
imp 8277 89
imp 6208 8278
imp 8274 8279
= 229 719
imp 8281 89
all 8282
imp 8283 89
+ 4456 1
= 8285 1049
imp 8286 89
all 8287
imp 8288 89
imp 108 8289
imp 8284 8290
all 8291
= 8285 148
imp 8293 89
all 8294
imp 8295 89
imp 108 8296
imp 654 8297
all 8298
all 8299
spec 157 51 1489
spec 8300 168 8301
spec 8292 112 8302
spec 8280 112 8303
spec 421 17 1489
mp 8270 8304 8305
spec 92 112 1489
mp 8266 8306 8307
mp 8225 8262 8308
mp 8199 8220 8309
mp 8192 8195 8310
mp 621 1489 8311
* 1 8185
+ 8313 127
* 8314 262
+ 8315 5
= 8187 8316
spec 8157 8314 1489
s 631
* 8319 8153
+ 385 8320
* 1 8153
+ 8322 385
* 8323 589
+ 8324 17
= 8321 8325
s 7362
* 6770 256
+ 8328 5
* 8327 8329
+ 256 8330
* 1 8329
+ 8332 256
* 8333 6771
+ 8334 5
= 8331 8335
all 8336
s 7385
* 6801 17
+ 8339 5
* 8338 8340
+ 17 8341
* 1 8340
+ 8343 17
* 8344 6802
+ 8345 5
= 8342 8346
all 8347
all 8348
spec 616 261 1489
spec 8349 127 8350
spec 8337 5 8351
spec 8326 1 8352
mp 8317 8318 8353
intro 8354
mp 8159 8312 8355
intro 8356
mp 8162 1489 8357
= 7440 8167
imp 8359 89
all 8360
imp 8361 89
* 5945 1
= 8363 5
imp 8364 89
all 8365
imp 8366 89
+ 276 5
= 8368 5982
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 5981 8373
imp 8374 89
imp 8367 8375
imp 5989 8376
+ 8328 112
* 8101 8378
= 169 5991
imp 8380 89
all 8381
imp 8382 89
+ 5996 17
= 858 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
* 5991 1
= 8392 5
imp 8393 89
all 8394
imp 8395 89
+ 858 5
= 8397 8384
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8383 8402
imp 8403 89
imp 8396 8404
imp 8391 8405
all 8406
= 169 6543
imp 8408 89
all 8409
imp 8410 89
+ 6548 17
= 1282 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8411 8417
imp 8418 89
* 6543 1
= 8420 5
imp 8421 89
all 8422
imp 8423 89
+ 1282 5
= 8425 8412
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8411 8430
imp 8431 89
imp 8424 8432
imp 8419 8433
all 8434
all 8435
= 1612 623
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 621 8441
imp 8442 89
+ 1612 5
= 8444 623
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 621 8449
imp 8450 89
imp 635 8451
imp 8443 8452
all 8453
all 8454
all 8455
spec 649 256 1489
spec 8456 385 8457
spec 8436 5 8458
spec 8407 1 8459
spec 8377 8379 8460
mp 688 8461 1489
= 7440 8164
imp 8463 89
all 8464
imp 8465 89
* 923 679
s 8467
* 8468 127
s 8469
= 8363 8470
imp 8471 89
all 8472
imp 8473 89
* 8470 5
= 8363 8475
imp 8476 89
all 8477
imp 8478 89
imp 8474 8479
= 8392 17
imp 8481 89
all 8482
imp 8483 89
= 8392 69
imp 8485 89
all 8486
imp 8487 89
imp 8484 8488
all 8489
spec 442 8098 1489
spec 8490 8101 8491
spec 8480 8378 8492
= 7 256
imp 8494 89
all 8495
imp 8496 89
* 6 679
s 8498
* 8499 1
= 8500 8470
imp 8501 89
all 8502
imp 8503 89
imp 8497 8504
spec 8505 5 1489
mp 672 8506 1489
mp 8466 8493 8507
mp 8362 8462 8508
intro 8509
intro 8510
gen 8511
gen 8512
mp 8179 8358 8513
intro 8514
mp 8182 8188 8515
intro 8516
mp 8150 1489 8517
intro 8518
gen 8519
mp 8109 8132 8520
intro 8521
dne 8522
intro 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
gen 8529
mp 712 8092 8530
intro 8531
mp 621 1489 1489
intro 8533
intro 8534
mp 629 1489 8535
intro 8536
dne 8537
mp 621 1489 8538
mp 627 1489 1489
intro 8540
intro 8541
mp 629 1489 8542
intro 8543
dne 8544
+ 256 17
= 8546 8133
imp 8547 89
all 8548
imp 8549 89
= 7362 17
imp 8551 89
all 8552
+ 679 112
+ 6807 127
= 8554 8555
imp 8556 89
all 8557
imp 8558 89
* 8 6771
+ 8560 112
= 8546 8561
spec 8557 8 1489
* 18 6802
+ 8564 127
= 3739 8565
* 5 6771
+ 8567 112
= 1 679
refl 256
law 8570
subst 8569 256 8568 1489 8571
* 17 6802
+ 8573 127
+ 8574 1
= 8575 8565
* 6802 5
= 1 8577
refl 7362
law 8579
subst 8578 7362 17 1489 8580
subst 4246 17 7362 8581 4254
+ 8574 8577
= 8583 1
* 127 385
* 1 8585
* 5 8585
+ 386 112
+ 8587 8588
+ 5 8589
+ 1970 8590
+ 8586 8591
+ 1 8592
= 1 8565
= 8565 1
+ 8587 386
+ 5 8596
+ 1970 8597
+ 8586 8598
+ 1 8599
+ 8600 112
* 385 256
* 5 8602
* 17 8602
+ 8604 4244
+ 17 8605
+ 971 8606
+ 8603 8607
+ 5 8608
+ 8609 127
= 8610 1
+ 8599 112
+ 1 8612
+ 8608 127
+ 5 8614
= 8615 8
= 8614 1
+ 8598 112
+ 8586 8618
+ 8607 127
+ 8603 8620
+ 8603 1
= 8621 8622
= 8620 1
+ 8597 112
+ 1970 8625
+ 8606 127
+ 971 8627
= 8628 1936
= 8627 1
+ 8596 112
+ 5 8631
+ 8605 127
+ 17 8633
= 8634 25
+ 8605 1
+ 4244 1
+ 8604 8637
= 8636 8638
* 256 679
* 112 8640
+ 8641 5
+ 8642 1
+ 8641 8
= 8643 8644
all 8645
spec 23 8587 1489
spec 8646 386 8647
spec 8639 112 8648
refl 8632
law 8650
subst 8635 8631 8589 8649 8651
+ 8606 1
+ 17 8636
= 8653 8654
+ 112 8
= 159 8656
all 8657
spec 23 5 1489
spec 8658 8596 8659
spec 8655 112 8660
subst 8630 8632 8590 8652 8661
refl 8626
law 8663
subst 8629 8625 8590 8662 8664
+ 8607 1
+ 971 8653
= 8666 8667
+ 1941 5
+ 8669 1
+ 1941 8
= 8670 8671
all 8672
spec 23 1970 1489
spec 8673 8597 8674
spec 8668 112 8675
subst 8624 8626 8591 8665 8676
refl 8619
law 8678
subst 8623 8618 8591 8677 8679
+ 8608 1
+ 8603 8666
= 8681 8682
* 17 8640
+ 8684 5
+ 8685 1
+ 8684 8
= 8686 8687
all 8688
spec 23 8586 1489
spec 8689 8598 8690
spec 8683 112 8691
subst 8617 8619 8592 8680 8692
refl 8613
law 8694
subst 8616 8612 8592 8693 8695
+ 8609 1
+ 5 8681
= 8697 8698
spec 23 1 1489
spec 22 8599 8700
spec 8699 112 8701
subst 8611 8613 8593 8696 8702
= 8565 7536
= 8564 1
+ 8585 385
+ 51 8706
* 13 8707
+ 5 17
+ 8602 256
+ 51 8710
* 8709 8711
= 8712 1
+ 8586 1970
+ 1 8714
+ 8715 8597
+ 8603 971
+ 5 8717
+ 8718 8606
= 8719 1
+ 8714 8597
+ 1 8721
+ 8717 8606
+ 5 8723
= 8724 8
+ 8717 1
+ 8603 1936
= 8726 8727
spec 8689 1970 8690
spec 8728 8597 8729
refl 8722
law 8731
subst 8725 8721 8599 8730 8732
+ 8718 1
+ 5 8726
= 8734 8735
spec 22 8714 8700
spec 8736 8597 8737
subst 8720 8722 8600 8733 8738
* 1 8707
* 5 8707
+ 8740 8741
* 5 8711
* 17 8711
+ 8743 8744
= 8745 1
+ 8715 8741
+ 8718 8744
= 8748 8734
= 8744 1
* 5 51
* 5 8706
+ 8751 8752
* 17 51
* 17 8710
+ 8754 8755
= 8756 1
+ 5 8752
+ 17 8755
= 8759 25
+ 8602 1
* 17 8761
+ 8604 70
= 8762 8763
* 112 8
+ 148 431
= 8765 8766
all 8767
spec 74 5 1489
spec 8768 8585 8769
spec 8764 385 8770
refl 8758
law 8772
subst 8760 8752 8596 8771 8773
+ 1 8755
= 8756 8775
refl 8753
law 8777
subst 8776 8751 5 3452 8778
subst 8757 8758 8597 8774 8779
* 17 229
+ 8754 70
= 8781 8782
spec 8768 51 8769
spec 8783 8706 8784
subst 8750 8753 8597 8780 8785
refl 8747
law 8787
subst 8749 8741 8597 8786 8788
+ 1 8744
= 8745 8790
= 8743 1
* 1 8706
+ 52 8793
* 5 8710
+ 8751 8795
= 8796 1
+ 1 8793
+ 5 8795
= 8799 8
* 5 8761
+ 8603 59
= 8801 8802
spec 74 1 1489
spec 73 8585 8804
spec 8803 385 8805
refl 8798
law 8807
subst 8800 8793 8714 8806 8808
+ 1 8795
= 8796 8810
spec 53 1 1489
refl 8794
law 8813
subst 8811 52 1 8812 8814
subst 8797 8798 8715 8809 8815
* 5 229
+ 8751 59
= 8817 8818
spec 73 51 8804
spec 8819 8706 8820
subst 8792 8794 8715 8816 8821
refl 8742
law 8823
subst 8791 8740 8715 8822 8824
subst 8746 8747 8716 8789 8825
* 8709 1
+ 59 70
= 8827 8828
spec 80 1 1489
spec 79 5 8830
spec 8829 8707 8831
subst 8713 8742 8716 8826 8832
subst 8713 8716 8600 8739 8833
* 13 6771
* 8709 6802
= 8836 8827
= 6802 1
+ 8706 51
+ 8710 51
= 8840 1
+ 51 385
+ 8585 8842
+ 8602 229
+ 51 8761
= 8844 8845
+ 8640 8
+ 8640 1
+ 5 8848
= 8847 8849
all 8850
spec 34 8585 1489
spec 8851 51 8852
spec 8846 385 8853
+ 8585 3782
+ 256 51
+ 8602 8856
= 8857 8761
+ 1 256
= 1604 8859
spec 15 385 1489
spec 8860 51 8861
refl 8855
law 8863
subst 8858 3782 8842 8862 8864
+ 8710 1
+ 8602 1604
= 8866 8867
+ 8640 5
+ 8869 1
= 8870 8847
all 8871
spec 23 8585 1489
spec 8872 385 8873
spec 8868 51 8874
subst 8841 8855 8843 8865 8875
subst 8841 8843 8707 8854 8876
s 8706
= 1 8840
+ 8706 0
s 8880
+ 8710 0
s 8882
= 8883 193
add0 8706
law 8885
refl 8881
law 8887
subst 8884 8880 8706 8886 8888
addS 8706 0
law 8890
subst 8841 8881 8878 8889 8891
refl 8839
law 8893
subst 8879 8839 8878 8892 8894
= 6802 193
= 6801 1
* 3768 385
* 8842 256
= 8899 1
+ 385 8585
spec 8860 8585 8861
+ 8230 8585
* 51 256
+ 8904 8602
+ 1 8602
= 8905 8906
spec 56 385 1489
refl 8903
law 8909
subst 8907 8230 385 8908 8910
* 8842 1
+ 55 2827
= 8912 8913
+ 51 5
* 8915 1
+ 55 59
= 8916 8917
all 8918
spec 80 51 1489
spec 8919 127 8920
spec 8914 385 8921
subst 8900 8903 8901 8911 8922
subst 8900 8901 8706 8902 8923
= 6801 3511
= 719 1
= 1 3782
= 3782 1
+ 127 0
s 8929
= 3363 193
add0 127
law 8932
refl 8930
law 8934
subst 8931 8929 127 8933 8935
addS 127 0
law 8937
subst 8928 8930 302 8936 8938
refl 3780
law 8940
subst 8927 3780 302 8939 8941
subst 8926 3780 3768 3785 8942
refl 6770
law 8944
subst 8925 302 3768 8943 8945
subst 8897 8898 8706 8924 8946
refl 6771
law 8948
subst 8896 6770 8706 8947 8949
subst 8838 8878 8839 8895 8950
subst 8838 8839 8707 8877 8951
refl 8835
law 8953
subst 8837 6771 8707 8952 8954
= 8564 6807
spec 8074 1 8075
refl 8560
law 8958
subst 8956 8 13 8957 8959
subst 8705 8835 8708 8955 8960
subst 8705 8708 8600 8834 8961
refl 8561
law 8963
subst 8704 8560 8600 8962 8964
subst 8595 8601 8593 8703 8965
subst 8594 8561 8593 8966 8964
+ 8590 8715
+ 4244 127
+ 8604 8969
+ 17 8970
+ 8971 8718
= 8972 1
+ 1970 8589
+ 8586 8974
+ 1 8975
+ 5 8976
+ 971 8970
+ 8603 8978
+ 5 8979
+ 17 8980
= 8981 1
+ 5 8975
+ 1 8983
+ 17 8979
+ 5 8985
= 8986 8
= 8985 1
+ 5 8974
+ 8586 8989
+ 17 8978
+ 8603 8991
= 8992 8622
+ 17 1936
+ 971 25
= 8994 8995
+ 5 113
= 8656 8997
all 8998
spec 34 5 1489
spec 8999 1970 9000
spec 8996 8589 9001
refl 8990
law 9003
subst 8993 8989 8591 9002 9004
+ 17 8622
+ 8603 25
= 9006 9007
spec 8999 8586 9000
spec 9008 8974 9009
subst 8988 8990 8592 9005 9010
refl 8984
law 9012
subst 8987 8983 8592 9011 9013
spec 8999 1 9000
spec 32 8975 9015
subst 8982 8984 8593 9014 9016
+ 8589 8715
+ 5 9018
+ 8970 8718
+ 17 9020
= 9021 25
= 9020 1
+ 1970 8588
+ 8586 9024
+ 1 9025
+ 8587 9026
+ 971 8969
+ 8603 9028
+ 5 9029
+ 8604 9030
= 9031 1
+ 8587 9025
+ 1 9033
+ 8604 9029
+ 5 9035
= 9036 8
= 9035 1
+ 8587 9024
+ 8586 9039
+ 8604 9028
+ 8603 9041
= 9042 8622
+ 8604 1936
+ 8604 1
+ 971 9045
= 9044 9046
+ 8641 1
+ 5 9048
= 8644 9049
all 9050
spec 34 8587 1489
spec 9051 1970 9052
spec 9047 8588 9053
refl 9040
law 9055
subst 9043 9039 8974 9054 9056
+ 8604 8622
+ 8603 9045
= 9058 9059
spec 9051 8586 9052
spec 9060 9024 9061
subst 9038 9040 8975 9057 9062
refl 9034
law 9064
subst 9037 9033 8975 9063 9065
+ 8604 8
+ 5 9045
= 9067 9068
spec 9051 1 9052
spec 9069 9025 9070
subst 9032 9034 8976 9066 9071
+ 8588 8715
+ 8587 9073
+ 8969 8718
+ 8604 9075
= 9076 9045
= 9075 1
+ 1970 112
+ 8586 9079
+ 1 9080
+ 386 9081
+ 971 127
+ 8603 9083
+ 5 9084
+ 4244 9085
= 9086 1
+ 386 9080
+ 1 9088
+ 4244 9084
+ 5 9090
= 9091 8
= 9090 1
+ 386 9079
+ 8586 9094
+ 4244 9083
+ 8603 9096
= 9097 8622
+ 4244 1936
+ 971 8637
= 9099 9100
+ 5001 8
+ 5001 1
+ 5 9103
= 9102 9104
all 9105
spec 34 386 1489
spec 9106 1970 9107
spec 9101 112 9108
refl 9095
law 9110
subst 9098 9094 9024 9109 9111
+ 4244 8622
+ 8603 8637
= 9113 9114
spec 9106 8586 9107
spec 9115 9079 9116
subst 9093 9095 9025 9112 9117
refl 9089
law 9119
subst 9092 9088 9025 9118 9120
+ 4244 8
+ 5 8637
= 9122 9123
spec 9106 1 9107
spec 9124 9080 9125
subst 9087 9089 9026 9121 9126
+ 112 8715
+ 386 9128
+ 127 8718
+ 4244 9130
= 9131 8637
= 9130 1
+ 112 8714
+ 1 9134
+ 127 8717
+ 5 9136
= 9137 8
= 9136 1
+ 112 1970
+ 8586 9140
+ 127 971
+ 8603 9142
= 9143 8622
= 128 7536
spec 15 112 1489
spec 9145 1970 9146
refl 9141
law 9148
subst 9144 9140 9079 9147 9149
+ 127 8622
+ 8603 128
= 9151 9152
+ 385 8
+ 5 1273
= 9154 9155
all 9156
spec 34 112 1489
spec 9157 8586 9158
spec 9153 1970 9159
subst 9139 9141 9080 9150 9160
refl 9135
law 9162
subst 9138 9134 9080 9161 9163
spec 9157 1 9158
spec 3775 8714 9165
subst 9133 9135 9081 9164 9166
refl 9129
law 9168
subst 9132 9128 9081 9167 9169
+ 8969 1
+ 4244 128
= 9171 9172
+ 5001 5
+ 9174 1
= 9175 9102
all 9176
spec 23 386 1489
spec 9177 112 9178
spec 9173 8715 9179
subst 9078 9129 9082 9170 9180
subst 9078 9082 9026 9127 9181
refl 9074
law 9183
subst 9077 9073 9026 9182 9184
+ 8970 1
+ 8604 9171
= 9186 9187
spec 8646 8588 8647
spec 9188 8715 9189
subst 9023 9074 9027 9185 9190
subst 9023 9027 8976 9072 9191
refl 9019
law 9193
subst 9022 9018 8976 9192 9194
+ 8971 1
+ 17 9186
= 9196 9197
spec 8658 8589 8659
spec 9198 8715 9199
subst 8973 9019 8977 9195 9200
subst 8973 8977 8593 9017 9201
+ 8590 7362
+ 8971 8577
= 9204 9196
= 8577 1
* 8707 1
* 8711 5
= 9208 1
* 8706 1
+ 55 9210
* 8710 5
+ 241 9212
= 9213 1
+ 1 9210
+ 5 9212
= 9216 8
= 9212 1
* 8585 1
+ 9219 2827
* 8602 5
* 256 5
+ 9221 9222
= 9223 1
+ 8586 2827
+ 8603 9222
= 9226 8622
* 256 1
= 9228 3511
spec 66 385 1489
spec 9229 1 9230
refl 9225
law 9232
subst 9227 2827 1970 9231 9233
+ 1 9222
= 9223 9235
= 9221 1
* 127 1970
* 385 971
= 9239 1
* 2729 385
* 386 1
* 5 2827
= 9242 9243
spec 85 127 3641
spec 9244 385 9245
* 2822 385
* 3655 256
= 9248 3511
= 2827 1970
spec 66 127 1489
spec 9250 1 9251
refl 9247
law 9253
subst 9249 2822 2729 9252 9254
= 1 9248
* 9222 1
* 256 59
= 9257 9258
all 9259
spec 86 127 1489
spec 9260 1 9261
spec 3658 385 9262
subst 9256 9247 9238 9263 9254
subst 9240 9247 9241 9255 9264
subst 9240 9241 8586 9246 9265
* 127 2827
* 385 9222
= 9268 2827
refl 9267
law 9270
subst 9269 2827 1970 9231 9271
* 8602 1
* 385 9228
= 9273 9274
spec 9260 385 9261
spec 9275 1 9276
subst 9237 9267 9238 9272 9277
subst 9237 9238 8586 9266 9278
refl 9220
law 9280
subst 9236 9219 8586 9279 9281
subst 9224 9225 8714 9234 9282
* 8710 1
+ 9273 9228
= 9284 9285
* 8869 1
* 8640 1
+ 9288 59
= 9287 9289
all 9290
spec 80 8585 1489
spec 9291 385 9292
spec 9286 1 9293
subst 9218 9220 8714 9283 9294
refl 9215
law 9296
subst 9217 9210 8714 9295 9297
+ 1 9212
= 9213 9299
refl 9211
law 9301
subst 9300 55 1 1830 9302
subst 9214 9215 8715 9298 9303
* 8711 1
+ 55 9284
= 9305 9306
spec 8919 8706 8920
spec 9307 1 9308
subst 9209 9211 8715 9304 9309
= 8577 64
subst 9311 6771 8707 8952 8580
subst 9206 9207 8715 9310 9312
refl 9203
law 9314
subst 9205 7362 8715 9313 9315
+ 1 8577
= 8583 9317
= 8574 1
= 8574 7536
= 8573 1
= 8573 70
refl 8567
law 9323
subst 9322 6771 8707 8952 9324
subst 9321 8741 8597 8786 9325
refl 8568
law 9327
subst 9320 8567 8597 9326 9328
subst 9319 8625 8590 8662 9329
+ 8568 7362
refl 9331
law 9332
subst 9318 8568 8590 9330 9333
subst 8584 9203 8968 9316 9334
subst 8584 8968 8593 9202 9335
subst 8584 8593 8561 8967 9336
subst 8576 7362 17 8582 9337
subst 8566 8568 256 8572 9338
mp 8562 8563 9339
intro 9340
mp 8559 1489 9341
intro 9342
gen 9343
mp 8553 1489 9344
intro 9345
dne 9346
mp 8550 1489 9347
intro 9348
gen 9349
mp 626 8545 9350
intro 9351
dne 9352
mp 640 8539 9353
intro 9354
intro 9355
intro 9356
gen 9357
gen 9358
gen 9359
gen 9360
gen 9361
mp 650 8532 9362
intro 9363
+ 3359 17
* 304 9365
+ 112 9366
= 9367 1
* 5 112
* 1 9369
* 17 112
* 1 9371
* 112 112
* 17 9373
* 1 9374
+ 17 9371
+ 5 9376
+ 9375 9377
+ 9372 9378
+ 9370 9379
+ 64 9380
* 5 9365
+ 9382 112
* 9383 302
+ 9384 17
= 1 9385
= 9385 1
+ 9375 9376
+ 9372 9388
+ 9370 9389
+ 64 9390
+ 9391 5
* 5 17
* 5 5140
* 5 1831
* 127 127
* 112 9396
* 5 9397
+ 112 1831
+ 9398 9399
+ 9395 9400
+ 9394 9401
+ 9393 9402
+ 9403 17
= 9404 1
+ 9390 5
+ 64 9406
+ 9402 17
+ 9393 9408
+ 9393 1
= 9409 9410
= 9408 1
+ 9389 5
+ 9370 9413
+ 9401 17
+ 9394 9415
+ 9394 1
= 9416 9417
= 9415 1
+ 9388 5
+ 9372 9420
+ 9400 17
+ 9395 9422
+ 9395 1
= 9423 9424
= 9422 1
+ 9376 5
+ 9375 9427
+ 9399 17
+ 9398 9429
+ 9398 1
= 9430 9431
= 9429 1
+ 5 9371
+ 17 9434
+ 112 25
+ 17 113
= 9436 9437
spec 3776 5 3777
spec 9438 9371 9439
+ 9371 5
+ 17 9441
+ 1831 17
+ 112 9443
= 9444 113
+ 1831 1
+ 1 1831
= 9446 9447
spec 15 9371 1489
spec 9448 5 9449
refl 9442
law 9451
subst 9445 9441 9434 9450 9452
+ 9399 1
+ 112 9446
= 9454 9455
spec 3795 9371 3796
spec 9456 5 9457
subst 9433 9442 9435 9453 9458
subst 9433 9435 9377 9440 9459
refl 9428
law 9461
subst 9432 9427 9377 9460 9462
+ 9400 1
+ 9398 9454
= 9464 9465
* 385 385
* 127 9467
* 17 9468
+ 9469 5
+ 9470 1
+ 9469 8
= 9471 9472
all 9473
spec 23 9375 1489
spec 9474 9376 9475
spec 9466 5 9476
subst 9426 9428 9378 9463 9477
refl 9421
law 9479
subst 9425 9420 9378 9478 9480
+ 9401 1
+ 9395 9464
= 9482 9483
* 17 8585
+ 9485 5
+ 9486 1
+ 9485 8
= 9487 9488
all 9489
spec 23 9372 1489
spec 9490 9388 9491
spec 9484 5 9492
subst 9419 9421 9379 9481 9493
refl 9414
law 9495
subst 9418 9413 9379 9494 9496
+ 9402 1
+ 9394 9482
= 9498 9499
* 17 931
+ 9501 5
+ 9502 1
+ 9501 8
= 9503 9504
all 9505
spec 23 9370 1489
spec 9506 9389 9507
spec 9500 5 9508
subst 9412 9414 9380 9497 9509
refl 9407
law 9511
subst 9411 9406 9380 9510 9512
+ 9403 1
+ 9393 9498
= 9514 9515
+ 9441 1
+ 9371 8
= 9517 9518
all 9519
spec 23 64 1489
spec 9520 9390 9521
spec 9516 5 9522
subst 9405 9407 9381 9513 9523
= 9385 42
= 9384 1
+ 9372 17
+ 64 9527
* 9528 3712
+ 9395 112
+ 9393 9530
* 9531 3768
= 9532 1
+ 64 9370
+ 9534 9389
+ 9393 9394
+ 9536 1
+ 9393 9417
= 9537 9538
spec 9520 9370 9521
spec 9539 9389 9540
* 64 3712
* 9527 3712
+ 9542 9543
* 9393 3768
* 9530 3768
+ 9545 9546
= 9547 1
+ 9534 9543
+ 9536 9546
= 9550 9537
= 9546 1
+ 9372 9375
+ 9553 9376
+ 9395 9398
+ 9555 1
+ 9395 9431
= 9556 9557
spec 9490 9375 9491
spec 9558 9376 9559
* 9372 3712
* 17 3712
+ 9561 9562
* 9395 3768
* 112 3768
+ 9564 9565
= 9566 1
+ 9553 9562
+ 9555 9565
= 9569 9556
= 9565 1
+ 8754 9371
* 112 51
+ 9573 1831
= 9574 9447
spec 53 17 1489
refl 9572
law 9577
subst 9575 8754 17 9576 9578
* 112 229
+ 9573 431
= 9580 9581
* 127 8
+ 2924 2822
= 9583 9584
all 9585
spec 74 17 1489
spec 9586 51 9587
spec 9582 112 9588
subst 9571 9572 9376 9579 9589
refl 9568
law 9591
subst 9570 9562 9376 9590 9592
+ 1 9565
= 9566 9594
= 9564 1
* 9372 51
* 9372 112
+ 9597 9598
* 9395 51
* 9395 127
+ 9600 9601
= 9602 1
+ 9372 9598
+ 9395 9601
= 9605 9424
= 9601 1
* 9371 112
* 1 9608
* 1831 127
* 5 9610
= 9611 59
* 1831 1
* 112 2822
= 9613 9614
all 3654
spec 86 17 1489
spec 9616 112 9617
spec 9615 112 9618
refl 9609
law 9620
subst 9612 9608 9374 9619 9621
* 9395 1
* 5 9613
= 9623 9624
spec 85 9371 3641
spec 9625 112 9626
subst 9607 9609 9375 9622 9627
refl 9604
law 9629
subst 9606 9598 9375 9628 9630
+ 1 9601
= 9602 9632
spec 53 9372 1489
refl 9599
law 9635
subst 9633 9597 9372 9634 9636
subst 9603 9604 9553 9631 9637
* 9395 229
+ 9600 9623
= 9639 9640
* 9485 8
* 9485 5
* 9485 1
+ 9643 9644
= 9642 9645
all 9646
spec 74 9372 1489
spec 9647 51 9648
spec 9641 112 9649
subst 9596 9599 9553 9638 9650
refl 9563
law 9652
subst 9595 9561 9553 9651 9653
subst 9567 9568 9554 9593 9654
* 9530 1
+ 9623 431
= 9656 9657
* 9486 1
+ 9644 59
= 9659 9660
all 9661
spec 80 9372 1489
spec 9662 17 9663
spec 9658 3712 9664
subst 9552 9563 9554 9655 9665
subst 9552 9554 9389 9560 9666
refl 9549
law 9668
subst 9551 9543 9389 9667 9669
+ 1 9546
= 9547 9671
= 9545 1
* 64 51
* 64 112
+ 9674 9675
* 9393 51
* 9393 127
+ 9677 9678
= 9679 1
+ 64 9675
+ 9393 9678
= 9682 9410
* 9393 1
* 5 70
= 9684 9685
spec 85 5 3641
spec 9686 112 9687
refl 9681
law 9689
subst 9683 9675 9370 9688 9690
+ 1 9678
= 9679 9692
spec 53 64 1489
refl 9676
law 9695
subst 9693 9674 64 9694 9696
subst 9680 9681 9534 9691 9697
* 9393 229
+ 9677 9684
= 9699 9700
* 9371 8
* 9371 5
* 9371 1
+ 9703 9704
= 9702 9705
all 9706
spec 74 64 1489
spec 9707 51 9708
spec 9701 112 9709
subst 9673 9676 9534 9698 9710
refl 9544
law 9712
subst 9672 9542 9534 9711 9713
subst 9548 9549 9535 9670 9714
* 9531 1
+ 9684 9656
= 9716 9717
* 9441 1
+ 9704 59
= 9719 9720
all 9721
spec 80 64 1489
spec 9722 9527 9723
spec 9718 3712 9724
subst 9533 9544 9535 9715 9725
subst 9533 9535 9391 9541 9726
* 9528 300
* 9531 302
= 9729 9716
= 302 1
spec 9145 51 9146
= 1 3780
= 3780 1
= 8930 193
add0 112
law 9736
refl 3747
law 9738
subst 9735 3485 112 9737 9739
addS 112 0
law 9741
subst 9734 3747 300 9740 9742
refl 3743
law 9744
subst 9733 3743 300 9743 9745
subst 9731 3743 3712 9732 9746
refl 9728
law 9748
subst 9730 300 3712 9747 9749
* 1 302
= 9384 9751
= 9383 1
+ 64 9372
+ 9754 17
+ 9393 9395
+ 9756 1
+ 9393 9424
= 9757 9758
spec 9520 9372 9521
spec 9759 17 9760
= 9383 3739
= 9382 1
* 1 9434
* 5 25
+ 9393 59
= 9765 9766
spec 73 5 8804
spec 9767 9371 9768
= 9382 59
= 9365 1
= 9365 42
spec 3645 17 3646
refl 606
law 9774
subst 9772 514 9371 9773 9775
subst 9771 9441 9434 9450 9776
refl 609
law 9778
subst 9770 606 9434 9777 9779
subst 9763 9764 9754 9769 9780
refl 610
law 9782
subst 9762 609 9754 9781 9783
subst 9753 9755 9528 9761 9784
refl 611
law 9786
subst 9752 610 9528 9785 9787
subst 9526 9728 9529 9750 9788
subst 9526 9529 9391 9727 9789
refl 612
law 9791
subst 9525 611 9391 9790 9792
subst 9387 9392 9381 9524 9793
subst 9386 612 9381 9794 9792
+ 9375 9434
+ 9372 9796
+ 9370 9797
+ 64 9798
+ 17 9799
+ 17 1831
+ 9398 9801
+ 9395 9802
+ 9394 9803
+ 9393 9804
+ 112 9805
= 9806 1
+ 17 9798
+ 64 9808
+ 112 9804
+ 9393 9810
= 9811 9410
= 9810 1
+ 17 9797
+ 9370 9814
+ 112 9803
+ 9394 9816
= 9817 9417
= 9816 1
+ 17 9796
+ 9372 9820
+ 112 9802
+ 9395 9822
= 9823 9424
= 9822 1
+ 9375 9435
+ 112 9801
+ 9398 9827
= 9828 9431
refl 9826
law 9830
subst 9829 9435 9377 9440 9831
+ 112 9431
+ 9398 113
= 9833 9834
spec 3776 9375 3777
spec 9835 9434 9836
subst 9825 9826 9378 9832 9837
refl 9821
law 9839
subst 9824 9820 9378 9838 9840
+ 112 9424
+ 9395 113
= 9842 9843
spec 3776 9372 3777
spec 9844 9796 9845
subst 9819 9821 9379 9841 9846
refl 9815
law 9848
subst 9818 9814 9379 9847 9849
+ 112 9417
+ 9394 113
= 9851 9852
spec 3776 9370 3777
spec 9853 9797 9854
subst 9813 9815 9380 9850 9855
refl 9809
law 9857
subst 9812 9808 9380 9856 9858
+ 112 9410
+ 9393 113
= 9860 9861
spec 3776 64 3777
spec 9862 9798 9863
subst 9807 9809 9381 9859 9864
= 9367 113
= 9366 1
+ 1 1076
+ 51 9868
* 9869 9434
+ 5 334
+ 51 9871
* 9872 9801
= 9873 1
+ 9370 9553
+ 64 9875
+ 9434 9876
+ 9394 9555
+ 9393 9878
+ 9801 9879
= 9880 1
+ 9375 9371
+ 9372 9882
+ 9370 9883
+ 64 9884
+ 5 9885
+ 9398 1831
+ 9395 9887
+ 9394 9888
+ 9393 9889
+ 17 9890
= 9891 1
+ 5 9884
+ 64 9893
+ 17 9889
+ 9393 9895
= 9896 9410
= 9895 1
+ 5 9883
+ 9370 9899
+ 17 9888
+ 9394 9901
= 9902 9417
= 9901 1
+ 5 9882
+ 9372 9905
+ 17 9887
+ 9395 9907
= 9908 9424
+ 17 9431
+ 9398 25
= 9910 9911
spec 8999 9375 9000
spec 9912 9371 9913
refl 9906
law 9915
subst 9909 9905 9796 9914 9916
+ 17 9424
+ 9395 25
= 9918 9919
spec 8999 9372 9000
spec 9920 9882 9921
subst 9904 9906 9797 9917 9922
refl 9900
law 9924
subst 9903 9899 9797 9923 9925
+ 17 9417
+ 9394 25
= 9927 9928
spec 8999 9370 9000
spec 9929 9883 9930
subst 9898 9900 9798 9926 9931
refl 9894
law 9933
subst 9897 9893 9798 9932 9934
+ 17 9410
+ 9393 25
= 9936 9937
spec 8999 64 9000
spec 9938 9884 9939
subst 9892 9894 9799 9935 9940
+ 9371 9876
+ 5 9942
+ 1831 9879
+ 17 9944
= 9945 25
= 9944 1
+ 9371 9875
+ 64 9948
+ 1831 9878
+ 9393 9950
= 9951 9410
= 9950 1
+ 9371 9553
+ 9370 9954
+ 1831 9555
+ 9394 9956
= 9957 9417
= 9956 1
+ 9371 9375
+ 9372 9960
+ 1831 9398
+ 9395 9962
= 9963 9424
spec 9448 9375 9449
refl 9961
law 9966
subst 9964 9960 9882 9965 9967
+ 1831 9424
+ 9395 9446
= 9969 9970
+ 8585 8
+ 8585 1
+ 5 9973
= 9972 9974
all 9975
spec 34 9371 1489
spec 9976 9372 9977
spec 9971 9375 9978
subst 9959 9961 9883 9968 9979
refl 9955
law 9981
subst 9958 9954 9883 9980 9982
+ 1831 9417
+ 9394 9446
= 9984 9985
spec 9976 9370 9977
spec 9986 9553 9987
subst 9953 9955 9884 9983 9988
refl 9949
law 9990
subst 9952 9948 9884 9989 9991
+ 1831 9410
+ 9393 9446
= 9993 9994
spec 9976 64 9977
spec 9995 9875 9996
subst 9947 9949 9885 9992 9997
refl 9943
law 9999
subst 9946 9942 9885 9998 10000
+ 9801 1
+ 17 9446
= 10002 10003
spec 8658 9371 8659
spec 10004 9876 10005
subst 9881 9943 9886 10001 10006
subst 9881 9886 9799 9941 10007
* 51 9434
* 9868 9434
+ 10009 10010
* 51 9801
* 9871 9801
+ 10012 10013
= 10014 1
+ 9434 10010
+ 9801 10013
= 10017 10002
= 10013 1
+ 9370 9375
+ 9754 10020
+ 9394 9398
+ 9756 10022
= 10023 1
+ 9372 10020
+ 64 10025
+ 9395 10022
+ 9393 10027
= 10028 9410
+ 9395 9417
+ 9394 9424
= 10030 10031
+ 9485 1
+ 5 10033
= 9488 10034
all 10035
spec 34 9372 1489
spec 10036 9370 10037
spec 10032 9375 10038
refl 10026
law 10040
subst 10029 10025 9875 10039 10041
spec 9759 10020 9760
subst 10024 10026 9876 10042 10043
* 1076 9434
+ 9764 10045
* 5 9801
* 334 9801
+ 10047 10048
= 10049 1
+ 9754 10045
+ 9756 10048
= 10052 9757
= 10048 1
* 1076 5
* 1076 9371
+ 10055 10056
* 334 17
* 334 1831
+ 10058 10059
= 10060 1
+ 9370 10056
+ 9394 10059
= 10063 9417
= 10059 1
* 112 9371
* 1 10066
* 127 1831
* 5 10068
= 10069 59
= 10068 1
* 514 112
* 3359 127
= 10073 2729
refl 10072
law 10075
subst 10074 514 9371 9773 10076
= 1 10073
* 3359 1
* 127 431
= 10079 10080
spec 3659 17 3660
spec 10081 112 10082
subst 10078 10072 10066 10083 10076
subst 10071 10072 9608 10077 10084
subst 10071 9608 9374 9619 10085
refl 10067
law 10087
subst 10070 10066 9374 10086 10088
spec 3640 9371 3642
subst 10065 10067 9375 10089 10090
refl 10062
law 10092
subst 10064 10056 9375 10091 10093
+ 1 10059
= 10060 10095
= 10058 1
* 1 148
* 5 146
= 10099 59
spec 3645 5 3646
refl 10098
law 10102
subst 10100 148 9369 10101 10103
spec 3640 5 3642
subst 10097 10098 9370 10104 10105
refl 10057
law 10107
subst 10096 10055 9370 10106 10108
subst 10061 10062 10020 10094 10109
* 334 25
+ 10058 3638
= 10111 10112
* 17 385
* 10114 8
* 10114 5
* 10114 1
+ 10116 10117
= 10115 10118
all 10119
spec 74 1076 1489
spec 10120 5 10121
spec 10113 9371 10122
subst 10054 10057 10020 10110 10123
refl 10051
law 10125
subst 10053 10045 10020 10124 10126
+ 1 10048
= 10049 10128
refl 10046
law 10130
subst 10129 9764 9754 9769 10131
subst 10050 10051 10021 10127 10132
* 9871 1
+ 59 3638
= 10134 10135
spec 79 1076 8830
spec 10136 9434 10137
subst 10019 10046 10021 10133 10138
subst 10019 10021 9876 10044 10139
refl 10016
law 10141
subst 10018 10010 9876 10140 10142
+ 1 10013
= 10014 10144
= 10012 1
* 51 9371
+ 241 10147
* 51 1831
+ 4456 10149
= 10150 1
+ 5 10147
+ 17 10149
= 10153 25
spec 56 9371 1489
refl 10152
law 10156
subst 10154 10147 9371 10155 10157
+ 1 10149
= 10150 10159
spec 56 5 1489
refl 10148
law 10162
subst 10160 241 5 10161 10163
subst 10151 10152 9434 10158 10164
* 51 25
+ 4456 55
= 10166 10167
* 51 8
+ 241 55
= 10169 10170
all 10171
spec 74 51 1489
spec 10172 5 10173
spec 10168 9371 10174
subst 10146 10148 9434 10165 10175
refl 10011
law 10177
subst 10145 10009 9434 10176 10178
subst 10015 10016 9877 10143 10179
* 9872 1
+ 55 10134
= 10181 10182
spec 8919 9868 8920
spec 10183 9434 10184
subst 9874 10011 9877 10180 10185
subst 9874 9877 9799 10008 10186
* 9869 606
* 9872 9365
= 10189 10181
refl 10188
law 10191
subst 10190 606 9434 9777 10192
* 1 9365
= 9366 10194
= 304 1
+ 9868 51
+ 9871 51
= 10198 1
+ 51 1076
+ 1 10200
+ 5 229
+ 51 8
= 10202 10203
spec 34 1 1489
spec 33 51 10205
spec 10204 1076 10206
+ 1076 51
+ 1 10208
+ 334 51
+ 5 10210
= 10211 8
+ 334 1
+ 1 334
= 10213 10214
spec 15 1076 1489
spec 10215 51 10216
refl 10209
law 10218
subst 10212 10208 10200 10217 10219
+ 9871 1
+ 5 10213
= 10221 10222
spec 22 1076 8700
spec 10223 51 10224
subst 10199 10209 10201 10220 10225
subst 10199 10201 9869 10207 10226
s 9868
= 1 10198
+ 9868 0
s 10230
+ 9871 0
s 10232
= 10233 193
add0 9868
law 10235
refl 10231
law 10237
subst 10234 10230 9868 10236 10238
addS 9868 0
law 10240
subst 10199 10231 10228 10239 10241
refl 10197
law 10243
subst 10229 10197 10228 10242 10244
= 304 193
= 303 1
* 3712 1
* 3768 5
= 10249 1
+ 55 431
+ 241 2924
= 10252 1
+ 1 431
+ 5 2924
= 10255 8
refl 10254
law 10257
subst 10256 431 1076 3647 10258
+ 1 2924
= 10252 10260
refl 10251
law 10262
subst 10261 55 1 1830 10263
subst 10253 10254 9868 10259 10264
* 3768 1
+ 55 2822
= 10266 10267
spec 8919 112 8920
spec 10268 1 10269
subst 10250 10251 9868 10265 10270
= 303 64
refl 469
law 10273
subst 10272 300 3712 9747 10274
subst 10247 10248 9868 10271 10275
refl 605
law 10277
subst 10246 469 9868 10276 10278
subst 10196 10228 10197 10245 10279
subst 10196 10197 9869 10227 10280
refl 607
law 10282
subst 10195 605 9869 10281 10283
subst 9867 10188 9870 10193 10284
subst 9867 9870 9799 10187 10285
refl 608
law 10287
subst 9866 607 9799 10286 10288
subst 9368 9800 9381 9865 10289
subst 9368 9381 612 9795 10290
gen 10291
gen 10292
gen 10293
gen 10294
mp 617 9364 10295
intro 10296
imp 584 8105
all 10298
imp 10299 89
all 10300
imp 10301 89
imp 204 10302
all 10303
spec 10303 1 1489
spec 92 1 1489
mp 92 10305 10306
intro 10307
imp 468 8105
all 10309
imp 10310 89
all 10311
imp 10312 89
imp 219 10313
imp 10303 10314
all 10315
= 7 0
imp 10317 89
all 10318
imp 10319 89
imp 10320 595
all 10321
imp 10322 89
all 10323
imp 10324 89
imp 97 10325
ind 10303
* 6 112
s 10328
* 10329 1
* 262 0
s 10331
= 10330 10332
imp 10333 89
all 10334
imp 10335 89
imp 10320 10336
all 10337
spec 10323 0 1489
spec 181 1 1489
imp 97 186
imp 384 10341
imp 108 1522
imp 1355 10343
all 10344
spec 125 193 1489
spec 10345 0 10346
spec 10342 1 10347
mp 10320 10348 1489
spec 97 1 1489
mp 97 10349 10350
mp 180 10340 10351
intro 10352
dne 10353
intro 10354
gen 10355
mp 10338 10339 10356
intro 10357
intro 10358
mp 10326 10327 10359
spec 7321 5 7322
mp 102 10361 7324
mp 219 10362 1489
mp 204 1489 10363
= 7 302
imp 10365 89
all 10366
imp 10367 89
* 6802 17
s 10369
= 8115 10370
imp 10371 89
all 10372
imp 10373 89
imp 10368 10374
all 10375
imp 10376 89
all 10377
imp 10378 89
* 545 5
= 10380 8327
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
= 113 112
imp 10387 89
all 10388
imp 10389 89
* 674 5
= 10391 8338
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 8096 10398
imp 8266 10399
imp 6800 10400
imp 1259 10401
imp 1646 6846
imp 365 10403
all 10404
* 821 5
s 8363
= 10406 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 219 10414
imp 6927 10415
imp 10405 10416
imp 2035 10417
all 10418
= 59 276
imp 10420 89
all 10421
imp 10422 89
imp 529 10423
imp 365 10424
all 10425
* 853 5
* 6065 1
s 10428
= 10427 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 219 10436
imp 540 10437
imp 10426 10438
imp 2039 10439
all 10440
all 10441
spec 561 112 1489
spec 10442 17 10443
spec 10419 17 10444
spec 10402 5 10445
mp 525 10446 1489
mp 536 10447 1489
spec 92 17 1489
mp 10390 10448 10449
mp 875 10450 1489
= 7 719
imp 10452 89
all 10453
imp 10454 89
* 8468 17
s 10456
= 8500 10457
imp 10458 89
all 10459
imp 10460 89
imp 10455 10461
all 10462
imp 10463 89
all 10464
imp 10465 89
= 7 923
imp 10467 89
all 10468
imp 10469 89
* 7071 1
* 7102 17
s 10472
= 10471 10473
imp 10474 89
all 10475
imp 10476 89
imp 10470 10477
all 10478
imp 10479 89
all 10480
imp 10481 89
* 127 10457
+ 10483 17
* 8468 10484
s 10485
= 8500 10486
imp 10487 89
all 10488
imp 10489 89
imp 10455 10490
all 10491
* 17 8327
+ 10493 1
spec 10480 10494 1489
* 853 1
= 10496 5
imp 10497 89
all 10498
imp 10499 89
s 8577
* 8164 10501
* 112 10501
+ 10503 5
* 6802 10504
s 10505
= 1 10486
* 8468 1
s 10508
* 127 10509
+ 10510 1
* 8468 10511
s 10512
* 8470 10509
= 10513 10514
* 7102 1
s 10516
* 5 10517
+ 10518 1
* 7102 10519
s 10520
* 7102 5
s 10522
* 10523 10517
= 10521 10524
all 10525
spec 572 6802 1489
spec 10526 112 10527
spec 10515 5 10528
refl 10506
law 10530
subst 10507 10506 10502 10529 10531
= 1 127
imp 10533 89
* 8470 10457
= 8500 10535
imp 10536 89
all 10537
imp 10538 89
* 7102 385
s 10540
= 10496 10541
imp 10542 89
all 10543
imp 10544 89
* 10541 5
= 10496 10546
imp 10547 89
all 10548
imp 10549 89
imp 10545 10550
= 8420 17
imp 10552 89
all 10553
imp 10554 89
= 8420 69
imp 10556 89
all 10557
imp 10558 89
imp 10555 10559
all 10560
* 193 256
s 10562
spec 442 10563 1489
spec 10561 8164 10564
spec 10551 10501 10565
= 7 385
imp 10567 89
all 10568
imp 10569 89
= 10471 10541
imp 10571 89
all 10572
imp 10573 89
imp 8497 10574
spec 10575 1 1489
spec 210 1 1489
spec 209 127 10577
spec 445 1 1489
spec 444 127 10579
mp 10455 10580 1489
mp 1329 10578 10581
mp 10534 10582 1489
mp 10570 10576 10583
mp 8504 10566 10584
mp 10539 1489 10585
intro 10586
* 7102 112
s 10588
* 10541 10589
= 10471 10590
imp 10591 89
all 10592
imp 10593 89
subst 2634 1 127 1489 2636
* 923 276
s 10596
* 10597 1
= 10598 5
imp 10599 89
all 10600
imp 10601 89
* 10501 8164
= 1 10535
* 8470 1
* 1 8470
= 10605 10606
spec 66 8164 1489
spec 10607 10501 10608
refl 10502
law 10610
subst 10604 10502 10603 10609 10611
* 6035 1
= 10613 10457
imp 10614 89
all 10615
imp 10616 89
= 10598 10589
imp 10618 89
all 10619
imp 10620 89
* 10589 5
= 10598 10622
imp 10623 89
all 10624
imp 10625 89
imp 10621 10626
* 1957 858
s 10628
* 10629 1
= 10630 17
imp 10631 89
all 10632
imp 10633 89
= 10630 69
imp 10635 89
all 10636
imp 10637 89
imp 10634 10638
all 10639
spec 442 6006 1489
spec 10640 10501 10641
spec 10627 8164 10642
* 6006 17
= 10644 10501
spec 10615 17 1489
mp 10645 10646 1489
intro 10647
mp 10617 10643 10648
subst 10602 10603 10502 10612 10649
subst 10594 127 1 10595 10650
mp 10539 1489 10651
intro 10652
mp 10534 10587 10653
intro 10654
dne 10655
subst 10500 10502 10506 10532 10656
intro 10657
gen 10658
mp 10492 10495 10659
intro 10660
mp 10482 1489 10661
intro 10662
gen 10663
mp 10383 1489 10664
intro 10665
dne 10666
mp 10466 1489 10667
intro 10668
gen 10669
mp 10386 10451 10670
intro 10671
dne 10672
mp 10379 1489 10673
intro 10674
gen 10675
mp 10301 10364 10676
intro 10677
dne 10678
intro 10679
intro 10680
gen 10681
mp 10316 10360 10682
mp 10304 10308 10683
intro 10684
intro 10685
gen 10686
gen 10687
mp 604 10297 10688
intro 10689
s 148
* 17 10691
+ 10692 5
* 112 10693
s 10694
= 10695 1
* 17 17
* 5 10697
* 1 10698
+ 4971 9393
+ 10699 10700
+ 51 10701
s 514
* 10703 10691
= 1 10704
= 10704 1
+ 51 9393
+ 51 4971
* 10707 10708
+ 51 9371
+ 51 9369
* 10710 10711
= 10712 1
+ 10699 9393
+ 10708 10714
* 5 9374
+ 10716 9371
+ 10711 10717
= 10718 1
+ 4971 10714
+ 51 10720
+ 9369 10717
+ 51 10722
= 10723 229
+ 10716 1
+ 9369 10725
+ 9369 1
+ 10716 10727
= 10726 10728
+ 5140 8
+ 5140 1
+ 5 10731
= 10730 10732
all 10733
spec 34 4971 1489
spec 10734 10699 10735
spec 10729 9393 10736
refl 10721
law 10738
subst 10724 10720 10701 10737 10739
+ 10711 1
+ 51 10727
= 10741 10742
+ 8915 1
= 10744 10203
all 10745
spec 23 51 1489
spec 10746 4971 10747
spec 10743 10714 10748
subst 10719 10721 10702 10740 10749
* 51 10708
* 9393 10708
+ 10751 10752
* 51 10711
* 9371 10711
+ 10754 10755
= 10756 1
+ 10708 10752
+ 10711 10755
= 10759 10741
= 10755 1
+ 9393 10699
+ 9371 1
+ 1 9371
= 10763 10764
spec 15 9393 1489
spec 10765 10699 10766
* 9393 4971
+ 9677 10768
* 9371 51
* 9371 9369
+ 10770 10771
= 10772 1
+ 9393 10768
+ 9371 10771
= 10775 10763
= 10771 1
* 1 10697
* 5 10778
* 5 9373
* 17 10780
= 10781 1
* 64 10697
spec 9686 10697 9687
* 59 10697
* 69 9373
* 1 9373
= 10786 10787
= 70 4971
spec 66 5 1489
spec 10789 1 10790
refl 10785
law 10792
subst 10788 59 64 10791 10793
= 1 10786
* 148 1
* 112 59
= 10796 10797
all 10798
spec 86 5 1489
spec 10799 1 10800
spec 84 10697 10801
subst 10795 10785 10779 10802 10793
subst 10782 10785 10783 10794 10803
subst 10782 10783 10699 10784 10804
* 17 4971
* 5 10806
* 112 9369
* 17 10808
= 10809 70
= 10808 1
* 4971 17
* 9369 1
* 5 431
= 10813 10814
spec 85 17 3641
spec 10815 17 10816
* 70 17
* 148 112
= 10819 1076
= 431 1076
spec 66 17 1489
spec 10821 1 10822
refl 10818
law 10824
subst 10820 70 4971 10823 10825
= 1 10819
spec 9616 1 9617
spec 10798 17 10828
subst 10827 10818 10806 10829 10825
subst 10811 10818 10812 10826 10830
subst 10811 10812 10778 10817 10831
refl 10807
law 10833
subst 10810 10806 10778 10832 10834
* 17 431
= 9704 10836
spec 10799 17 10800
spec 10837 4971 10838
subst 10777 10807 10779 10835 10839
subst 10777 10779 10699 10805 10840
refl 10774
law 10842
subst 10776 10768 10699 10841 10843
+ 1 10771
= 10772 10845
spec 53 9393 1489
refl 10769
law 10848
subst 10846 9677 9393 10847 10849
subst 10773 10774 10762 10844 10850
* 9371 229
+ 10770 9704
= 10852 10853
* 1831 8
* 1831 5
+ 10856 9613
= 10855 10857
all 10858
spec 74 9393 1489
spec 10859 51 10860
spec 10854 4971 10861
subst 10761 10769 10762 10851 10862
subst 10761 10762 10714 10767 10863
refl 10758
law 10865
subst 10760 10752 10714 10864 10866
+ 1 10755
= 10756 10868
= 10754 1
* 51 51
* 51 4971
+ 10871 10872
* 51 9369
+ 10871 10874
= 10875 1
+ 51 10872
+ 51 10874
= 10878 229
spec 56 4971 1489
refl 10877
law 10881
subst 10879 10872 4971 10880 10882
+ 1 10874
= 10875 10884
spec 56 51 1489
refl 10873
law 10887
subst 10885 10871 51 10886 10888
subst 10876 10877 10708 10883 10889
* 51 229
+ 10871 55
= 10891 10892
spec 10172 51 10173
spec 10893 4971 10894
subst 10870 10873 10708 10890 10895
refl 10753
law 10897
subst 10869 10751 10708 10896 10898
subst 10757 10758 10715 10867 10899
* 10710 1
+ 55 9704
= 10901 10902
spec 8919 9393 8920
spec 10903 10708 10904
subst 10713 10753 10715 10900 10905
subst 10713 10715 10702 10750 10906
* 10707 563
* 10710 10691
= 10909 10901
= 10691 1
+ 4971 51
+ 1 9369
= 10727 10913
spec 15 4971 1489
spec 10914 51 10915
s 4971
+ 9369 51
= 1 10918
= 10918 1
+ 4971 0
s 10921
+ 9369 0
s 10923
= 10924 193
add0 4971
law 10926
refl 10922
law 10928
subst 10925 10921 4971 10927 10929
addS 4971 0
law 10931
subst 10920 10922 10917 10930 10932
refl 10912
law 10934
subst 10919 10912 10917 10933 10935
= 10691 193
refl 563
law 10938
subst 10937 70 4971 10823 10939
subst 10911 10917 10912 10936 10940
subst 10911 10912 10708 10916 10941
refl 10908
law 10943
subst 10910 563 10708 10942 10944
* 1 10691
= 10704 10946
= 10703 1
+ 9393 51
spec 10765 51 10766
s 9393
+ 9371 51
= 1 10952
= 10952 1
+ 9393 0
s 10955
+ 9371 0
s 10957
= 10958 193
add0 9393
law 10960
refl 10956
law 10962
subst 10959 10955 9393 10961 10963
addS 9393 0
law 10965
subst 10954 10956 10951 10964 10966
refl 10949
law 10968
subst 10953 10949 10951 10967 10969
= 10703 193
spec 10821 5 10822
refl 568
law 10973
subst 10971 69 9393 10972 10974
subst 10948 10951 10949 10970 10975
subst 10948 10949 10707 10950 10976
refl 569
law 10978
subst 10947 568 10707 10977 10979
subst 10706 10908 10709 10945 10980
subst 10706 10709 10702 10907 10981
subst 10705 569 10702 10982 10979
+ 10701 51
+ 9369 9371
+ 10716 10985
+ 10986 51
= 10987 1
+ 51 10700
+ 10699 10989
+ 10716 229
+ 51 10725
= 10991 10992
* 17 9397
+ 10994 8
+ 10994 1
+ 5 10996
= 10995 10997
all 10998
spec 34 10699 1489
spec 10999 51 11000
spec 10993 10700 11001
+ 10700 51
+ 10699 11003
+ 10985 51
+ 10716 11005
= 11006 10725
= 11005 1
+ 4971 10707
+ 9369 229
= 11010 10742
spec 10734 51 10735
spec 11011 9393 11012
+ 4971 10949
+ 9369 10952
= 11015 10727
refl 11014
law 11017
subst 11016 10949 10707 10950 11018
+ 10985 1
+ 9369 10763
= 11020 11021
+ 5140 5
+ 11023 1
= 11024 10730
all 11025
spec 23 4971 1489
spec 11026 9393 11027
spec 11022 51 11028
subst 11008 11014 11009 11019 11029
subst 11008 11009 10989 11013 11030
refl 11004
law 11032
subst 11007 11003 10989 11031 11033
+ 10986 1
+ 10716 11020
= 11035 11036
+ 10994 5
+ 11038 1
= 11039 10995
all 11040
spec 23 10699 1489
spec 11041 10700 11042
spec 11037 51 11043
subst 10988 11004 10990 11034 11044
subst 10988 10990 10702 11002 11045
s 10701
= 1 10987
+ 10701 0
s 11049
+ 10986 0
s 11051
= 11052 193
add0 10701
law 11054
refl 11050
law 11056
subst 11053 11049 10701 11055 11057
addS 10701 0
law 11059
subst 10988 11050 11047 11058 11060
refl 10984
law 11062
subst 11048 10984 11047 11061 11063
= 10695 193
= 10694 1
* 1 9393
+ 11067 5
+ 1 11068
* 17 11069
* 5 9371
+ 11071 17
+ 5 11072
* 112 11073
= 11074 1
* 17 11068
+ 70 11076
* 112 11072
+ 148 11078
= 11079 1
+ 4971 11076
+ 9369 11078
= 11082 10727
= 11078 1
* 17 11067
+ 11085 69
* 112 11071
+ 11087 514
= 11088 1
+ 10699 69
+ 10716 514
= 11091 10725
refl 11090
law 11093
subst 11092 69 9393 10972 11094
+ 1 514
= 11088 11096
= 11087 1
* 17 9393
* 1 11099
* 5 10066
= 11101 59
= 10066 1
* 9393 17
spec 10837 17 10838
* 69 17
= 10072 1076
refl 11106
law 11108
subst 11107 69 9393 10972 11109
= 1 10072
* 514 1
* 112 70
= 11112 11113
spec 9616 5 9617
spec 11114 17 11115
subst 11111 11106 11099 11116 11109
subst 11103 11106 11104 11110 11117
subst 11103 11104 10698 11105 11118
refl 11100
law 11120
subst 11102 11099 10698 11119 11121
* 4971 9393
spec 10815 9393 10816
* 70 9393
* 148 9371
= 11126 9372
refl 11125
law 11128
subst 11127 70 4971 10823 11129
= 1 11126
spec 10798 9393 10828
subst 11131 11125 11085 11132 11129
subst 11098 11125 11123 11130 11133
subst 11098 11123 11100 11124 11134
subst 11098 11100 10699 11122 11135
refl 11086
law 11137
subst 11097 11085 10699 11136 11138
subst 11089 11090 10714 11095 11139
+ 11071 1
* 112 11141
+ 11087 431
= 11142 11143
spec 9586 11067 9587
spec 11144 5 11145
subst 11084 11086 10714 11140 11146
refl 11081
law 11148
subst 11083 11076 10714 11147 11149
+ 1 11078
= 11079 11151
refl 11077
law 11153
subst 11152 70 4971 10823 11154
subst 11080 11081 10720 11150 11155
spec 9586 1 9587
spec 8767 11068 11157
subst 11075 11077 10720 11156 11158
subst 11075 10720 10701 10737 11159
= 10694 431
= 10693 1
+ 11068 1
+ 11072 5
= 11164 1
+ 11067 13
+ 11071 8
+ 5 11141
= 11167 11168
* 17 1831
+ 11170 8
+ 11170 1
+ 5 11172
= 11171 11173
all 11174
spec 34 11067 1489
spec 11175 1 11176
spec 11169 5 11177
+ 11067 8
+ 11071 18
= 11180 11141
refl 11179
law 11182
subst 11181 8 13 8957 11183
+ 11072 1
+ 11071 25
= 11185 11186
+ 11170 5
+ 11188 1
= 11189 11171
all 11190
spec 23 11067 1489
spec 11191 5 11192
spec 11187 1 11193
subst 11165 11179 11166 11184 11194
subst 11165 11166 11069 11178 11195
= 10693 13
= 10692 1
* 5 10708
* 17 10711
= 11200 1
+ 5 11067
spec 8074 11067 8075
* 5 4971
+ 8751 11204
* 17 9369
+ 8754 11206
= 11207 1
+ 5 11204
+ 17 11206
= 11210 25
= 11206 1
* 64 17
spec 9686 17 9687
* 59 17
* 69 112
= 11216 1076
refl 11215
law 11218
subst 11217 59 64 10791 11219
= 1 11216
spec 84 17 10801
subst 11221 11215 11204 11222 11219
subst 11212 11215 11213 11220 11223
subst 11212 11213 11067 11214 11224
refl 11209
law 11226
subst 11211 11204 11067 11225 11227
+ 1 11206
= 11207 11229
refl 11205
law 11231
subst 11230 8751 5 3452 11232
subst 11208 11209 11202 11228 11233
spec 8783 4971 8784
subst 11201 11205 11202 11234 11235
subst 11201 11202 11068 11203 11236
= 10692 70
refl 564
law 11239
subst 11238 563 10708 10942 11240
subst 11198 11199 11068 11237 11241
refl 565
law 11243
subst 11197 564 11068 11242 11244
subst 11162 11163 11069 11196 11245
refl 566
law 11247
subst 11161 565 11069 11246 11248
subst 11066 11070 10701 11160 11249
refl 567
law 11251
subst 11065 566 10701 11250 11252
subst 10696 11047 10984 11064 11253
subst 10696 10984 10702 11046 11254
subst 10696 10702 569 10983 11255
gen 11256
gen 11257
gen 11258
mp 573 10690 11259
intro 11260
* 5382 5
* 6006 1
s 11263
= 11262 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
= 58 385
imp 11272 89
all 11273
spec 6799 193 1489
spec 421 1 1489
mp 421 11275 11276
= 113 127
imp 11278 89
all 11279
imp 11280 89
imp 790 186
imp 6655 11282
spec 10345 17 10346
spec 11283 112 11284
+ 193 5
= 11286 17
spec 582 5 1489
+ 6 17
= 11289 1
+ 51 13
+ 168 5
= 1 11292
= 11292 1
+ 3710 5
= 11295 1
+ 51 18
= 11297 229
refl 10203
law 11299
subst 11298 8 13 8957 11300
+ 3710 1
+ 51 25
= 11302 11303
spec 10746 5 10747
spec 11304 1 11305
subst 11296 10203 11291 11301 11306
= 11292 13
= 168 1
+ 5 51
spec 8074 51 8075
= 1 3738
= 3738 1
+ 5 0
s 11314
= 3746 193
add0 5
law 11317
refl 11315
law 11319
subst 11316 11314 5 11318 11320
addS 5 0
law 11322
subst 11313 11315 6 11321 11323
refl 11310
law 11325
subst 11312 11310 6 11324 11326
subst 11309 11310 8915 11311 11327
refl 7
law 11329
subst 11308 6 8915 11328 11330
subst 11294 10744 11291 11307 11331
subst 11293 7 11291 11332 11330
+ 229 5
spec 10746 1 10747
spec 10745 5 11335
= 11289 42
= 6 1
+ 1 51
spec 15 1 1489
spec 14 51 11340
= 1 11310
= 11310 1
+ 1 0
s 11344
= 11315 193
add0 1
law 11347
refl 11345
law 11349
subst 11346 11344 1 11348 11350
addS 1 0
law 11352
subst 11343 11345 193 11351 11353
refl 11339
law 11355
subst 11342 11339 193 11354 11356
subst 11338 11339 229 11341 11357
refl 11286
law 11359
subst 11337 193 229 11358 11360
subst 11290 11334 11291 11336 11361
subst 11290 11291 7 11333 11362
subst 11290 7 17 1489 11363
mp 11287 11288 11364
intro 11365
mp 584 11285 11366
mp 11281 11367 1489
mp 8096 11277 11368
* 6949 5
s 10613
= 11370 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
* 5382 1
* 5381 5381
* 5381 11380
s 11381
= 11379 11382
imp 11383 89
all 11384
= 229 5381
imp 11386 89
all 11387
imp 11388 89
spec 512 541 1489
= 229 303
imp 11391 89
all 11392
imp 11393 89
imp 365 11394
imp 8274 11395
spec 429 168 1489
spec 11396 385 11397
mp 8270 11398 8305
mp 2035 11399 1489
mp 11389 11390 11400
* 719 276
s 11402
* 11403 5
s 10598
= 11404 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
* 302 17
* 302 6948
* 11413 11414
+ 11415 5
* 6949 11416
= 11417 11371
imp 11418 89
all 11419
imp 11420 89
* 300 5381
* 2991 11422
+ 11423 1
spec 11410 11424 1489
* 5382 11424
* 6006 11423
s 11427
= 11426 11428
spec 11419 11423 1489
= 11417 1
* 5382 11423
+ 11432 11379
* 6949 11415
+ 11434 11370
= 11435 1
+ 11432 11382
* 6948 6948
* 6948 11438
s 11439
+ 11434 11440
= 11441 1
* 673 11423
s 11443
+ 11432 11444
* 5944 11415
s 11446
+ 11434 11447
= 11448 1
+ 5382 673
* 11450 11423
s 11451
+ 6949 5944
* 11453 11415
s 11454
* 1 11415
s 11456
= 11455 11457
= 1 6035
= 6035 1
+ 300 168
* 11461 256
s 11462
+ 302 300
* 11464 679
s 11465
= 11466 1
+ 5381 673
s 11468
= 1 11453
+ 6949 1
+ 6948 1
s 11472
= 11471 11473
spec 11 5381 1489
spec 11474 673 11475
refl 11450
law 11477
subst 11470 11450 11469 11476 11478
= 11466 193
* 11464 1
+ 726 469
= 11481 11482
+ 719 5
* 11484 1
+ 7550 59
= 11485 11486
all 11487
spec 80 300 1489
spec 11488 168 11489
spec 11483 256 11490
refl 11463
law 11492
subst 11480 11462 11468 11491 11493
subst 11467 11469 11450 11479 11494
s 3534
= 6035 11496
+ 300 17
s 11498
= 1 11464
addS 300 17
law 11501
refl 11461
law 11503
subst 11500 11461 11499 11502 11504
= 719 193
+ 302 112
= 1 11507
refl 11498
law 11509
subst 11508 11498 127 1489 11510
refl 302
law 11512
subst 11506 127 11498 11511 11513
subst 8926 11499 11461 11505 11514
refl 6006
law 11516
subst 11497 302 11461 11515 11517
subst 11460 11463 11450 11495 11518
subst 11459 6006 11450 11519 11517
refl 11452
law 11521
subst 11458 11450 6006 11520 11522
+ 11432 11443
s 11524
+ 11434 11446
s 11526
= 11527 193
= 1 11454
* 11453 1
* 6949 1
* 5944 1
+ 11531 11532
= 11530 11533
+ 11403 5
* 11535 1
* 11403 1
+ 11537 59
= 11536 11538
all 11539
spec 80 5382 1489
spec 11540 673 11541
spec 11534 11423 11542
refl 11451
law 11544
subst 11529 11451 11524 11543 11545
refl 11525
law 11547
subst 11528 11524 11451 11546 11548
addS 11432 11443
law 11550
subst 11449 11525 11452 11549 11551
subst 11449 11452 11428 11523 11552
+ 11434 193
= 11441 11554
= 1 11446
= 11446 1
* 168 2991
* 256 11422
* 11558 11559
* 679 11414
* 1 11561
= 11562 11439
* 300 11413
= 1 11564
= 11564 1
* 168 5
* 300 11567
* 300 17
* 302 11569
= 11570 726
refl 11568
law 11572
subst 11571 11567 256 1489 11573
+ 11071 9369
+ 9393 11575
+ 5 11576
= 1 11570
= 11570 1
+ 5 9393
* 3712 11580
* 3768 9376
= 11582 1
+ 11580 11575
+ 9376 1
+ 17 10763
= 11585 11586
spec 8658 9393 8659
spec 11587 11575 11588
* 51 11580
* 112 11580
+ 11590 11591
* 51 9376
* 127 9376
+ 11593 11594
= 11595 1
+ 11580 11591
+ 9376 11594
= 11598 11585
= 11594 1
+ 9369 11071
+ 1 5140
= 10731 11602
spec 15 9369 1489
spec 11603 11071 11604
* 112 9393
+ 148 11606
* 127 9371
+ 146 11608
= 11609 1
+ 9369 11606
+ 5140 11608
= 11612 10731
= 11608 1
* 5 514
* 17 3359
= 11616 70
refl 11615
law 11618
subst 11617 514 9371 9773 11619
* 9369 17
* 5140 1
* 17 2822
= 11622 11623
spec 10799 112 10800
spec 11624 17 11625
* 148 17
* 146 112
= 11628 1076
refl 11627
law 11630
subst 11629 148 9369 10101 11631
= 1 11628
* 146 1
* 127 70
= 11634 11635
spec 3659 5 3660
spec 11636 17 11637
subst 11633 11627 11606 11638 11631
subst 11614 11627 11621 11632 11639
subst 11614 11621 11615 11626 11640
subst 11614 11615 11071 11620 11641
refl 11611
law 11643
subst 11613 11606 11071 11642 11644
+ 1 11608
= 11609 11646
refl 11607
law 11648
subst 11647 148 9369 10101 11649
subst 11610 11611 11601 11645 11650
* 127 25
+ 146 2822
= 11652 11653
* 385 8
+ 3655 2827
= 11655 11656
all 11657
spec 74 112 1489
spec 11658 5 11659
spec 11654 9393 11660
subst 11600 11607 11601 11651 11661
subst 11600 11601 11575 11605 11662
refl 11597
law 11664
subst 11599 11591 11575 11663 11665
+ 1 11594
= 11595 11667
= 11593 1
* 51 9393
+ 241 11670
+ 4456 10147
= 11672 1
+ 5 11670
+ 17 10147
= 11675 25
spec 56 9393 1489
refl 11674
law 11678
subst 11676 11670 9393 11677 11679
+ 1 10147
= 11672 11681
refl 11671
law 11683
subst 11682 241 5 10161 11684
subst 11673 11674 11580 11680 11685
spec 10168 9393 10174
subst 11669 11671 11580 11686 11687
refl 11592
law 11689
subst 11668 11590 11580 11688 11690
subst 11596 11597 11584 11666 11691
spec 10268 11580 10269
subst 11583 11592 11584 11692 11693
subst 11583 11584 11577 11589 11694
* 3712 11567
* 3768 11569
= 11697 10266
= 11569 1
* 3710 5
* 3712 17
= 11701 1
+ 241 69
+ 4456 514
= 11704 1
+ 5 69
+ 17 514
= 11707 25
refl 11706
law 11709
subst 11708 69 9393 10972 11710
= 11704 11096
refl 11703
law 11713
subst 11712 241 5 10161 11714
subst 11705 11706 11580 11711 11715
= 10248 10251
spec 8919 17 8920
spec 11717 5 11718
subst 11702 11703 11580 11716 11719
= 11569 4971
refl 11567
law 11722
subst 11721 168 3710 3758 11723
subst 11699 11700 11580 11720 11724
refl 11696
law 11726
subst 11698 11567 11580 11725 11727
* 1 11569
= 11570 11729
subst 11730 300 3712 9747 11573
subst 11579 11696 11581 11728 11731
subst 11579 11581 11577 11695 11732
subst 11578 11568 11577 11733 11573
+ 5 9369
* 3710 11735
+ 17 5140
* 3712 11737
= 11738 1
+ 9393 11071
+ 11735 11740
+ 9371 11170
+ 11737 11742
= 11743 1
+ 9369 11740
+ 5 11745
+ 5140 11742
+ 17 11747
= 11748 25
= 11747 1
+ 9393 11601
+ 5140 11170
+ 9371 11752
= 11753 10763
refl 11751
law 11755
subst 11754 11601 11575 11605 11756
+ 5140 10763
+ 9371 10731
= 11758 11759
+ 931 8
+ 931 1
+ 5 11762
= 11761 11763
all 11764
spec 34 9369 1489
spec 11765 9393 11766
spec 11760 11071 11767
subst 11750 11751 11576 11757 11768
refl 11746
law 11770
subst 11749 11745 11576 11769 11771
+ 11737 1
+ 17 10731
= 11773 11774
spec 8658 9369 8659
spec 11775 11740 11776
subst 11744 11746 11577 11772 11777
* 51 11735
* 17 11735
+ 11779 11780
* 51 11737
* 112 11737
+ 11782 11783
= 11784 1
+ 11735 11780
+ 11737 11783
= 11787 11773
= 11783 1
+ 69 11206
* 112 5140
+ 514 11791
= 11792 1
+ 9393 11206
+ 9371 11791
= 11795 10763
= 11791 1
* 9393 112
spec 10837 112 10838
* 514 127
= 11800 2729
refl 11216
law 11802
subst 11801 69 9393 10972 11803
= 1 11800
spec 11114 112 11115
subst 11805 11216 11206 11806 11803
subst 11797 11216 11798 11804 11807
subst 11797 11798 11071 11799 11808
refl 11794
law 11810
subst 11796 11206 11071 11809 11811
+ 1 11791
= 11792 11813
refl 11790
law 11815
subst 11814 69 9393 10972 11816
subst 11793 11794 11740 11812 11817
* 112 25
+ 514 431
= 11819 11820
spec 9586 5 9587
spec 11821 9369 11822
subst 11789 11790 11740 11818 11823
refl 11786
law 11825
subst 11788 11780 11740 11824 11826
+ 1 11783
= 11784 11828
= 11782 1
+ 241 10874
* 51 5140
+ 4456 11832
= 11833 1
+ 5 10874
+ 17 11832
= 11836 25
spec 56 9369 1489
refl 11835
law 11839
subst 11837 10874 9369 11838 11840
+ 1 11832
= 11833 11842
refl 11831
law 11844
subst 11843 241 5 10161 11845
subst 11834 11835 11735 11841 11846
spec 10168 9369 10174
subst 11830 11831 11735 11847 11848
refl 11781
law 11850
subst 11829 11779 11735 11849 11851
subst 11785 11786 11741 11827 11852
spec 11717 11735 11718
subst 11739 11781 11741 11853 11854
subst 11739 11741 11577 11778 11855
* 3710 2991
* 3712 11413
= 11858 10248
= 11413 1
* 3712 5
* 3768 17
= 11862 1
+ 241 148
+ 4456 146
= 11865 1
+ 5 148
+ 17 146
= 11868 25
refl 11867
law 11870
subst 11869 148 9369 10101 11871
+ 1 146
= 11865 11873
refl 11864
law 11875
subst 11874 241 5 10161 11876
subst 11866 11867 11735 11872 11877
spec 10268 5 10269
subst 11863 11864 11735 11878 11879
= 11413 4971
refl 2991
law 11882
subst 11881 300 3712 9747 11883
subst 11860 11861 11735 11880 11884
refl 11857
law 11886
subst 11859 2991 11735 11885 11887
* 1 11413
= 11564 11889
refl 11558
law 11891
subst 11890 168 3710 3758 11892
subst 11566 11857 11736 11888 11893
subst 11566 11736 11577 11856 11894
subst 11566 11577 11568 11734 11895
subst 11566 11568 5381 11574 11896
subst 11565 11558 5381 11897 11892
* 6948 1
= 11899 11439
= 1 11561
= 11561 1
* 256 300
* 11903 5381
* 679 302
* 11905 6948
* 1 6948
= 11906 11907
* 679 1
= 11909 3534
spec 66 256 1489
spec 11910 300 11911
refl 11904
law 11913
subst 11908 11903 5381 11912 11914
= 1 11906
* 11905 1
* 679 726
= 11917 11918
* 276 5
* 11920 1
* 276 59
= 11921 11922
all 11923
spec 86 256 1489
spec 11924 300 11925
spec 11919 5381 11926
subst 11916 11904 11559 11927 11914
subst 11902 11904 11380 11915 11928
refl 11559
law 11930
subst 11901 11559 11380 11929 11931
refl 11381
law 11933
subst 11900 11380 11559 11932 11934
subst 11563 5381 11558 11898 11935
* 11413 1
* 5944 11937
* 11564 11909
= 11938 11939
* 5990 59
* 276 1
* 303 11942
= 11941 11943
all 11944
* 4370 59
* 1049 70
= 11946 11947
all 11948
all 11949
spec 520 168 1489
spec 11950 256 11951
spec 11945 2991 11952
spec 11940 11422 11953
subst 11557 11560 11381 11936 11954
refl 11443
law 11956
subst 11556 11443 11381 11955 11957
refl 11437
law 11959
subst 11555 11381 11443 11958 11960
subst 11442 11445 11428 11553 11961
+ 11434 1
= 11435 11963
refl 11433
law 11965
subst 11964 11379 11382 1489 11966
subst 11436 11437 11428 11962 11967
+ 11415 1
* 6949 11969
+ 11434 11531
= 11970 11971
* 11403 8
+ 11404 11537
= 11973 11974
all 11975
spec 74 5382 1489
spec 11976 11423 11977
spec 11972 1 11978
subst 11431 11433 11428 11968 11979
mp 11429 11430 11980
intro 11981
mp 11421 11425 11982
intro 11983
mp 11412 1489 11984
intro 11985
gen 11986
mp 11385 11401 11987
intro 11988
dne 11989
mp 11378 1489 11990
intro 11991
gen 11992
mp 11274 11369 11993
intro 11994
dne 11995
mp 11271 1489 11996
intro 11997
gen 11998
mp 218 1489 11999
intro 12000
dne 12001
intro 12002
intro 12003
intro 12004
intro 12005
gen 12006
gen 12007
gen 12008
gen 12009
mp 562 11261 12010
intro 12011
* 3359 69
= 12013 1
* 112 83
* 112 69
* 127 12016
= 12017 1
* 112 9685
* 146 148
= 1 12020
spec 11636 70 11637
refl 516
law 12023
subst 12021 516 12019 12022 12024
= 12017 2822
= 12016 1
* 17 148
= 1 12028
= 12028 1
= 12028 70
refl 9685
law 12032
subst 12031 70 4971 10823 12033
subst 12030 11204 11067 11225 12034
subst 12029 9685 11067 12035 12033
* 17 64
= 11606 1
* 1 69
= 11615 59
refl 12039
law 12041
subst 12040 69 9393 10972 12042
* 4971 5
spec 10815 5 10816
* 70 5
= 11627 4971
refl 12046
law 12048
subst 12047 70 4971 10823 12049
= 1 11627
spec 10798 5 10828
subst 12051 12046 12037 12052 12049
subst 12038 12046 12044 12050 12053
subst 12038 12044 12039 12045 12054
subst 12038 12039 11067 12043 12055
= 12016 431
refl 83
law 12058
subst 12057 59 64 10791 12059
subst 12027 12037 11067 12056 12060
subst 12027 11067 9685 12036 12061
refl 12015
law 12063
subst 12026 83 9685 12062 12064
subst 12018 12019 516 12025 12065
spec 10081 59 10082
subst 12014 12015 516 12066 12067
gen 12068
gen 12069
gen 12070
gen 12071
mp 521 12012 12072
intro 12073
spec 503 1 1489
mp 365 12075 1489
* 168 1
* 17 10697
s 12078
= 12077 12079
imp 12080 89
all 12081
imp 12082 89
s 59
* 6 12084
= 12085 507
spec 12081 12084 1489
s 64
* 193 12088
* 1 1
* 1 12090
s 12091
= 12089 12092
subst 2776 5 193 1489 2784
* 6 5
s 12095
* 5623 12096
= 12097 1
+ 12090 12091
+ 12090 12099
+ 12090 12100
+ 1 12101
+ 1 12102
+ 1 12103
+ 51 12104
+ 51 12105
* 193 193
* 193 12107
s 12108
* 6 6
* 6 12110
s 12111
= 1 12112
= 12112 1
+ 12105 51
+ 505 506
+ 505 12116
+ 505 12117
+ 5 12118
+ 5 12119
+ 5 12120
+ 51 12121
+ 12122 51
= 12123 1
+ 12104 51
+ 51 12125
+ 12121 51
+ 51 12127
= 12128 229
= 12127 1
+ 51 12103
+ 1 12131
spec 10204 12103 10206
+ 12103 51
+ 1 12134
+ 12120 51
+ 5 12136
= 12137 8
= 12136 1
+ 51 12102
+ 1 12140
spec 10204 12102 10206
+ 12102 51
+ 1 12143
+ 12119 51
+ 5 12145
= 12146 8
= 12145 1
+ 51 12101
+ 1 12149
spec 10204 12101 10206
+ 12101 51
+ 1 12152
+ 12118 51
+ 5 12154
= 12155 8
= 12154 1
+ 51 12100
+ 12090 12158
+ 505 229
+ 505 1
+ 51 12161
= 12160 12162
+ 10697 8
+ 10697 1
+ 5 12165
= 12164 12166
all 12167
spec 34 12090 1489
spec 12168 51 12169
spec 12163 12100 12170
+ 12100 51
+ 12090 12172
+ 12117 51
+ 505 12174
= 12175 12161
= 12174 1
+ 51 12099
+ 12090 12178
spec 12163 12099 12170
+ 12099 51
+ 12090 12181
+ 12116 51
+ 505 12183
= 12184 12161
= 12183 1
+ 51 12091
+ 12090 12187
spec 12163 12091 12170
+ 12091 51
+ 12090 12190
+ 506 51
+ 505 12192
= 12193 12161
+ 506 1
+ 1 506
= 12195 12196
spec 15 12091 1489
spec 12197 51 12198
refl 12191
law 12200
subst 12194 12190 12187 12199 12201
+ 12116 1
+ 505 12195
= 12203 12204
+ 10697 5
+ 12206 1
= 12207 12164
all 12208
spec 23 12090 1489
spec 12209 12091 12210
spec 12205 51 12211
subst 12186 12191 12188 12202 12212
subst 12186 12188 12178 12189 12213
refl 12182
law 12215
subst 12185 12181 12178 12214 12216
+ 12117 1
+ 505 12203
= 12218 12219
spec 12209 12099 12210
spec 12220 51 12221
subst 12177 12182 12179 12217 12222
subst 12177 12179 12158 12180 12223
refl 12173
law 12225
subst 12176 12172 12158 12224 12226
+ 12118 1
+ 505 12218
= 12228 12229
spec 12209 12100 12210
spec 12230 51 12231
subst 12157 12173 12159 12227 12232
subst 12157 12159 12149 12171 12233
refl 12153
law 12235
subst 12156 12152 12149 12234 12236
+ 12119 1
+ 5 12228
= 12238 12239
spec 22 12101 8700
spec 12240 51 12241
subst 12148 12153 12150 12237 12242
subst 12148 12150 12140 12151 12243
refl 12144
law 12245
subst 12147 12143 12140 12244 12246
+ 12120 1
+ 5 12238
= 12248 12249
spec 22 12102 8700
spec 12250 51 12251
subst 12139 12144 12141 12247 12252
subst 12139 12141 12131 12142 12253
refl 12135
law 12255
subst 12138 12134 12131 12254 12256
+ 12121 1
+ 5 12248
= 12258 12259
spec 22 12103 8700
spec 12260 51 12261
subst 12130 12135 12132 12257 12262
subst 12130 12132 12105 12133 12263
refl 12126
law 12265
subst 12129 12125 12105 12264 12266
+ 12122 1
+ 51 12258
= 12268 12269
spec 10746 12104 10747
spec 12270 51 12271
subst 12124 12126 12106 12267 12272
s 12105
= 1 12123
+ 12105 0
s 12276
+ 12122 0
s 12278
= 12279 193
add0 12105
law 12281
refl 12277
law 12283
subst 12280 12276 12105 12282 12284
addS 12105 0
law 12286
subst 12124 12277 12274 12285 12287
refl 12115
law 12289
subst 12275 12115 12274 12288 12290
= 12112 193
= 12111 1
+ 1 12090
+ 1 12294
+ 51 12295
* 229 12296
+ 5 505
+ 5 12298
+ 51 12299
* 8915 12300
= 12301 1
+ 1 12100
+ 12296 12303
+ 5 12117
+ 12300 12305
= 12306 1
+ 12295 12303
+ 51 12308
+ 12299 12305
+ 51 12310
= 12311 229
= 12310 1
+ 12294 12303
+ 1 12314
+ 12298 12305
+ 5 12316
= 12317 8
= 12316 1
+ 12090 12303
+ 1 12320
+ 505 12305
+ 5 12322
= 12323 8
+ 505 8
+ 5 12161
= 12325 12326
spec 12168 1 12169
spec 12327 12100 12328
refl 12321
law 12330
subst 12324 12320 12102 12329 12331
+ 12298 1
= 12333 12326
spec 22 12090 8700
spec 12334 12303 12335
subst 12319 12321 12103 12332 12336
refl 12315
law 12338
subst 12318 12314 12103 12337 12339
+ 12299 1
+ 5 12333
= 12341 12342
spec 22 12294 8700
spec 12343 12303 12344
subst 12313 12315 12104 12340 12345
refl 12309
law 12347
subst 12312 12308 12104 12346 12348
+ 12300 1
+ 51 12341
= 12350 12351
spec 10746 12295 10747
spec 12352 12303 12353
subst 12307 12309 12105 12349 12354
* 51 12296
* 1 12296
+ 12356 12357
* 51 12300
* 5 12300
+ 12359 12360
= 12361 1
+ 12296 12357
+ 12300 12360
= 12364 12350
= 12360 1
* 1 12295
+ 52 12367
* 5 12299
+ 8751 12369
= 12370 1
+ 1 12367
+ 5 12369
= 12373 8
= 12369 1
* 1 12294
+ 12090 12376
* 5 12298
+ 505 12378
= 12379 12161
* 5 8
+ 505 59
= 12381 12382
spec 73 1 8804
spec 12383 12090 12384
refl 12377
law 12386
subst 12380 12376 12099 12385 12387
spec 12383 12294 12384
subst 12375 12377 12100 12388 12389
refl 12372
law 12391
subst 12374 12367 12100 12390 12392
+ 1 12369
= 12370 12394
refl 12368
law 12396
subst 12395 52 1 8812 12397
subst 12371 12372 12303 12393 12398
spec 8819 12295 8820
subst 12366 12368 12303 12399 12400
refl 12363
law 12402
subst 12365 12357 12303 12401 12403
+ 1 12360
= 12361 12405
= 12359 1
* 51 12295
+ 10871 12408
* 51 12299
+ 10871 12410
= 12411 1
+ 51 12408
+ 51 12410
= 12414 229
= 12410 1
* 51 12294
+ 55 12417
* 51 12298
+ 241 12419
= 12420 1
+ 1 12417
+ 5 12419
= 12423 8
= 12419 1
* 51 12090
+ 55 12426
* 51 505
+ 241 12428
= 12429 1
+ 1 12426
+ 5 12428
= 12432 8
spec 56 12090 1489
refl 12431
law 12435
subst 12433 12426 12090 12434 12436
+ 1 12428
= 12429 12438
refl 12427
law 12440
subst 12439 55 1 1830 12441
subst 12430 12431 12294 12437 12442
spec 10172 1 10173
spec 10171 12090 12444
subst 12425 12427 12294 12443 12445
refl 12422
law 12447
subst 12424 12417 12294 12446 12448
+ 1 12419
= 12420 12450
refl 12418
law 12452
subst 12451 55 1 1830 12453
subst 12421 12422 12295 12449 12454
spec 10171 12294 12444
subst 12416 12418 12295 12455 12456
refl 12413
law 12458
subst 12415 12408 12295 12457 12459
+ 1 12410
= 12411 12461
refl 12409
law 12463
subst 12462 10871 51 10886 12464
subst 12412 12413 12296 12460 12465
spec 10893 12295 10894
subst 12407 12409 12296 12466 12467
refl 12358
law 12469
subst 12406 12356 12296 12468 12470
subst 12362 12363 12304 12404 12471
spec 8919 1 8920
spec 8918 12296 12473
subst 12302 12358 12304 12472 12474
subst 12302 12304 12105 12355 12475
* 229 12107
* 8915 12110
= 12478 8916
= 12110 1
* 229 229
* 8915 8915
= 12482 1
+ 229 12294
spec 10745 12294 11335
* 1 229
+ 10891 12486
* 51 8915
* 5 8915
+ 12488 12489
= 12490 1
+ 229 12486
+ 8915 12489
= 12493 10744
= 12489 1
+ 52 12090
+ 8751 505
+ 1 505
= 12497 12498
refl 12496
law 12500
subst 12499 52 1 8812 12501
spec 8819 1 8820
subst 12495 12496 12294 12502 12503
refl 12492
law 12505
subst 12494 12486 12294 12504 12506
+ 1 12489
= 12490 12508
= 12488 1
+ 10871 241
= 12511 1
+ 51 55
+ 51 241
= 12514 229
refl 12513
law 12516
subst 12515 55 1 1830 12517
+ 1 241
= 12511 12519
refl 10892
law 12521
subst 12520 10871 51 10886 12522
subst 12512 12513 229 12518 12523
spec 10893 1 10894
subst 12510 10892 229 12524 12525
refl 12487
law 12527
subst 12509 10891 229 12526 12528
subst 12491 12492 12484 12507 12529
spec 8918 229 12473
subst 12483 12487 12484 12530 12531
subst 12483 12484 12296 12485 12532
* 229 193
* 8915 6
= 12535 8916
refl 12534
law 12537
subst 12536 193 229 11358 12538
* 1 6
= 12110 12540
refl 12107
law 12542
subst 12541 193 229 11358 12543
subst 12480 12534 12481 12539 12544
subst 12480 12481 12296 12533 12545
refl 12477
law 12547
subst 12479 12107 12296 12546 12548
* 1 12110
= 12111 12550
refl 12108
law 12552
subst 12551 193 229 11358 12553
subst 12293 12477 12297 12549 12554
subst 12293 12297 12105 12476 12555
refl 12109
law 12557
subst 12292 12108 12105 12556 12558
subst 12114 12274 12115 12291 12559
subst 12114 12115 12106 12273 12560
subst 12113 12109 12106 12561 12558
+ 51 229
+ 51 12294
* 12563 12564
+ 51 8915
+ 51 12298
* 12566 12567
= 12568 1
+ 1 12303
+ 51 12570
+ 12564 12571
+ 5 12305
+ 51 12573
+ 12567 12574
= 12575 1
+ 12294 12571
+ 51 12577
+ 12298 12574
+ 51 12579
= 12580 229
= 12579 1
+ 12090 12571
+ 1 12583
+ 505 12574
+ 5 12585
= 12586 8
= 12585 1
+ 12090 12570
+ 51 12589
+ 505 12573
+ 51 12591
= 12592 229
= 12591 1
spec 12327 12303 12328
subst 12594 12321 12103 12332 12595
refl 12590
law 12597
subst 12593 12589 12103 12596 12598
spec 12163 12570 12170
subst 12588 12590 12131 12599 12600
refl 12584
law 12602
subst 12587 12583 12131 12601 12603
spec 12334 12571 12335
subst 12582 12584 12132 12604 12605
subst 12582 12132 12105 12133 12606
refl 12578
law 12608
subst 12581 12577 12105 12607 12609
+ 12567 1
+ 51 12333
= 12611 12612
spec 10746 12294 10747
spec 12613 12571 12614
subst 12576 12578 12106 12610 12615
* 51 12564
* 229 12564
+ 12617 12618
* 51 12567
* 8915 12567
+ 12620 12621
= 12622 1
+ 12564 12618
+ 12567 12621
= 12625 12611
= 12621 1
+ 1 12099
+ 12564 12628
+ 5 12116
+ 12567 12630
= 12631 1
+ 12294 12628
+ 51 12633
+ 12298 12630
+ 51 12635
= 12636 229
= 12635 1
+ 12090 12628
+ 1 12639
+ 505 12630
+ 5 12641
= 12642 8
spec 12327 12099 12328
refl 12640
law 12645
subst 12643 12639 12303 12644 12646
spec 12334 12628 12335
subst 12638 12640 12570 12647 12648
refl 12634
law 12650
subst 12637 12633 12570 12649 12651
spec 12613 12628 12614
subst 12632 12634 12571 12652 12653
* 1 12564
+ 12617 12655
* 5 12567
+ 12620 12657
= 12658 1
+ 12564 12655
+ 12567 12657
= 12661 12611
= 12657 1
+ 52 12376
+ 8751 12378
= 12665 1
+ 1 12376
+ 5 12378
= 12668 8
refl 12667
law 12670
subst 12669 12376 12099 12385 12671
+ 1 12378
= 12665 12673
refl 12664
law 12675
subst 12674 52 1 8812 12676
subst 12666 12667 12628 12672 12677
spec 8819 12294 8820
subst 12663 12664 12628 12678 12679
refl 12660
law 12681
subst 12662 12655 12628 12680 12682
+ 1 12657
= 12658 12684
= 12620 1
+ 10871 12417
+ 10871 12419
= 12688 1
+ 51 12417
+ 51 12419
= 12691 229
refl 12690
law 12693
subst 12692 12417 12294 12446 12694
= 12688 12450
refl 12687
law 12697
subst 12696 10871 51 10886 12698
subst 12689 12690 12564 12695 12699
spec 10893 12294 10894
subst 12686 12687 12564 12700 12701
refl 12656
law 12703
subst 12685 12617 12564 12702 12704
subst 12659 12660 12629 12683 12705
spec 8918 12564 12473
subst 12627 12656 12629 12706 12707
subst 12627 12629 12571 12654 12708
refl 12624
law 12710
subst 12626 12618 12571 12709 12711
+ 1 12621
= 12622 12713
refl 12619
law 12715
subst 12714 12617 12564 12702 12716
subst 12623 12624 12572 12712 12717
* 12566 1
+ 55 8916
= 12719 12720
spec 8919 229 8920
spec 12721 12564 12722
subst 12569 12619 12572 12718 12723
subst 12569 12572 12106 12616 12724
* 193 1
s 12726
* 12563 12727
* 12566 12096
= 12729 12719
= 12096 1
+ 12294 51
+ 12298 51
= 12733 1
+ 51 12090
+ 1 12735
spec 10204 12090 10206
+ 12090 51
+ 1 12738
+ 505 51
+ 5 12740
= 12741 8
= 12161 12498
spec 15 12090 1489
spec 12743 51 12744
refl 12739
law 12746
subst 12742 12738 12735 12745 12747
spec 12334 51 12335
subst 12734 12739 12736 12748 12749
subst 12734 12736 12564 12737 12750
s 12294
= 1 12733
+ 12294 0
s 12754
+ 12298 0
s 12756
= 12757 193
add0 12294
law 12759
refl 12755
law 12761
subst 12758 12754 12294 12760 12762
addS 12294 0
law 12764
subst 12734 12755 12752 12763 12765
refl 12732
law 12767
subst 12753 12732 12752 12766 12768
= 12096 193
= 12095 1
* 229 1
* 8915 5
= 12773 1
+ 55 12090
+ 241 505
= 12776 12498
refl 12775
law 12778
subst 12777 55 1 1830 12779
spec 8918 1 12473
subst 12774 12775 12294 12780 12781
= 12095 64
refl 12726
law 12784
subst 12783 193 229 11358 12785
subst 12771 12772 12294 12782 12786
refl 12727
law 12788
subst 12770 12726 12294 12787 12789
subst 12731 12752 12732 12769 12790
subst 12731 12732 12564 12751 12791
refl 12728
law 12793
subst 12730 12727 12564 12792 12794
* 1 12096
= 12097 12796
s 193
= 5623 1
+ 229 51
+ 8915 51
= 12801 1
+ 51 11339
+ 51 11310
= 12804 229
refl 12803
law 12806
subst 12805 11339 229 11341 12807
spec 10745 51 11335
subst 12802 12803 12563 12808 12809
s 229
= 1 12801
+ 229 0
s 12813
+ 8915 0
s 12815
= 12816 193
add0 229
law 12818
refl 12814
law 12820
subst 12817 12813 229 12819 12821
addS 229 0
law 12823
subst 12802 12814 12811 12822 12824
refl 12800
law 12826
subst 12812 12800 12811 12825 12827
= 5623 193
refl 12798
law 12830
subst 12829 193 229 11358 12831
subst 12799 12811 12800 12828 12832
subst 12799 12800 12563 12810 12833
* 12798 12727
refl 12835
law 12836
subst 12797 12798 12563 12834 12837
subst 12098 12728 12565 12795 12838
subst 12098 12565 12106 12725 12839
subst 12098 12106 12109 12562 12840
subst 12093 193 5 12094 12841
mp 12086 12087 12842
intro 12843
mp 12083 1489 12844
intro 12845
gen 12846
mp 196 12076 12847
intro 12848
dne 12849
intro 12850
gen 12851
mp 513 12074 12852
intro 12853
spec 198 1 1489
mp 365 2624 1489
mp 2620 12856 2637
intro 12857
mp 192 12855 12858
intro 12859
gen 12860
mp 504 12854 12861
intro 12862
imp 491 89
all 12864
= 7342 17
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 771 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
* 193 5
spec 481 12876 1489
spec 12875 17 12877
imp 779 89
all 12879
imp 12880 89
spec 12879 1 1489
imp 7349 779
* 542 1
+ 12884 5
= 12885 256
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 5105 12890
imp 12891 89
imp 12892 5114
all 12893
= 484 679
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 266 12899
imp 12900 89
= 679 268
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 266 12906
imp 12907 89
imp 12901 12908
all 12909
all 12910
spec 495 112 1489
spec 12911 17 12912
spec 12894 5 12913
spec 12883 1 12914
mp 491 12915 1489
mp 275 12882 12916
intro 12917
mp 12881 1489 12918
intro 12919
gen 12920
mp 12865 12878 12921
intro 12922
dne 12923
gen 12924
gen 12925
gen 12926
mp 502 12863 12927
intro 12928
mp 490 1489 7488
intro 12930
dne 12931
mp 266 1489 12932
mp 488 1489 1489
intro 12934
intro 12935
mp 490 1489 12936
intro 12937
dne 12938
spec 625 1 1489
= 385 1
= 1 7501
subst 12942 484 127 1489 7512
subst 12941 484 268 7513 12943
mp 269 12940 12944
intro 12945
mp 627 1489 12946
intro 12947
gen 12948
mp 487 12939 12949
intro 12950
dne 12951
mp 272 12933 12952
intro 12953
intro 12954
gen 12955
gen 12956
gen 12957
gen 12958
mp 496 12929 12959
intro 12960
= 470 168
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 468 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 480 12971
all 12972
= 7 168
imp 12974 89
all 12975
imp 12976 89
+ 12077 5
= 12978 0
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12977 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
ind 480
+ 58 0
= 12990 0
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 421 12995
imp 12996 89
spec 12986 0 1489
mp 421 1489 11276
* 193 0
+ 13000 0
= 13001 0
spec 12992 0 1489
* 6 0
+ 13004 0
= 13005 1
mul0 193
law 13007
add0 13000
law 13009
subst 13006 13000 0 13008 13010
mp 13002 13003 13011
intro 13012
mp 12994 12999 13013
intro 13014
mp 12997 12998 13015
intro 13016
mp 12988 12989 13017
+ 726 5
= 13019 300
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 10368 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
mp 474 1489 1489
intro 13030
intro 13031
mp 476 1489 13032
intro 13033
dne 13034
+ 7550 5
= 13036 302
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 10455 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
= 6 300
imp 13047 89
= 5320 302
imp 13049 89
all 13050
imp 13051 89
+ 726 168
= 13053 300
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13052 13058
imp 13059 89
spec 13044 6 1489
imp 11309 89
= 5325 5
imp 13063 89
all 13064
imp 13065 89
imp 13062 13066
imp 1522 13067
spec 210 6 1489
spec 13068 300 13069
mp 6676 13070 1489
mp 13048 13071 1489
mp 13052 1489 13072
+ 469 6
= 13074 168
spec 13055 1 1489
+ 303 168
= 13077 1
s 470
s 7534
= 13080 193
refl 13079
law 13082
subst 13081 470 17 1489 13083
addS 469 5
law 13085
subst 13078 13079 168 13084 13086
mp 13075 13076 13087
intro 13088
mp 13057 13073 13089
intro 13090
mp 13060 13061 13091
intro 13092
mp 13046 1489 13093
intro 13094
+ 726 0
= 13096 300
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 8274 13101
imp 13102 89
spec 13044 0 1489
spec 421 112 1489
mp 8274 1489 13105
* 300 193
+ 13107 0
= 13108 168
spec 13098 193 1489
+ 7973 0
= 13111 1
+ 469 300
= 7818 1
+ 64 1
+ 64 168
= 13115 13116
= 1 302
= 1 168
refl 6
law 13120
subst 13119 6 300 1489 13121
refl 300
law 13123
subst 13118 300 6 13122 13124
+ 58 6
refl 13126
law 13127
subst 13117 6 300 13125 13128
subst 13114 13074 168 13087 13129
mulS 300 1
law 13131
add0 13107
law 13133
subst 13112 13107 13113 13132 13134
subst 13112 13113 168 13130 13135
mp 13109 13110 13136
intro 13137
mp 13100 13106 13138
intro 13139
mp 13103 13104 13140
intro 13141
mp 13046 1489 13142
intro 13143
mp 13048 13095 13144
intro 13145
dne 13146
mp 13046 1489 13147
intro 13148
gen 13149
mp 473 13035 13150
intro 13151
dne 13152
intro 13153
mp 476 1489 7708
intro 13155
dne 13156
mp 468 13154 13157
mp 13029 1489 13158
intro 13159
gen 13160
mp 479 1489 13161
intro 13162
dne 13163
intro 13164
gen 13165
mp 12973 13018 13166
gen 13167
mp 482 12961 13168
intro 13169
= 8 300
imp 13171 89
all 13172
imp 13173 89
imp 13174 450
imp 365 13175
all 13176
imp 13177 454
imp 13178 89
imp 13179 89
imp 365 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 462 13185
all 13186
imp 1506 450
imp 365 13188
all 13189
imp 13190 200
imp 13191 89
imp 13192 89
imp 365 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
ind 462
= 59 168
imp 13200 89
all 13201
imp 13202 89
imp 1506 13203
imp 365 13204
all 13205
imp 102 89
imp 13206 13207
imp 13208 89
imp 13209 89
imp 421 13210
imp 13211 89
spec 13196 193 1489
= 229 0
imp 13214 89
all 13215
imp 13216 89
spec 181 0 1489
spec 1774 1 1775
spec 1773 0 13219
mp 365 13220 1489
mp 1506 13221 1489
mp 13217 13218 13222
intro 13223
dne 13224
intro 13225
intro 13226
gen 13227
mp 13206 1489 13228
mp 102 13229 7324
intro 13230
mp 13209 12999 13231
intro 13232
mp 13212 13213 13233
intro 13234
mp 13198 13199 13235
= 8 302
imp 13237 89
all 13238
imp 13239 89
imp 13240 450
imp 365 13241
all 13242
imp 790 89
imp 13243 13244
imp 13245 89
imp 13246 89
imp 365 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
* 5 168
= 229 13253
imp 13254 89
all 13255
imp 13256 89
* 17 300
= 59 13258
imp 13259 89
all 13260
imp 13261 89
imp 13174 13262
imp 365 13263
all 13264
= 113 13253
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13265 13270
imp 13271 89
imp 13272 89
imp 13257 13273
imp 13274 89
spec 13250 12540 1489
= 229 168
imp 13277 89
all 13278
imp 13279 89
spec 428 6 2786
mp 365 13281 1489
spec 421 5 1489
mp 13280 13282 13283
mp 13257 1489 13284
imp 13119 89
= 70 112
imp 13287 89
all 13288
imp 13289 89
= 70 148
imp 13291 89
all 13292
imp 13293 89
imp 13290 13294
spec 442 1 1489
spec 441 5 13296
spec 13295 168 13297
imp 529 577
imp 365 13299
spec 13300 1 1489
mp 365 13301 1489
spec 444 17 10579
spec 209 168 10577
mp 13174 13304 1489
mp 13286 13305 1489
mp 468 13303 13306
mp 333 13302 13307
mp 450 13298 13308
mp 13262 1489 13309
intro 13310
= 64 13253
spec 13260 5 1489
= 4971 13258
subst 2634 1 168 1489 2636
* 1 300
= 469 13316
spec 66 168 1489
spec 13317 5 13318
subst 13314 168 1 13315 13319
mp 13312 13313 13320
intro 13321
mp 13262 1489 13322
intro 13323
mp 13286 13311 13324
intro 13325
dne 13326
intro 13327
intro 13328
gen 13329
mp 13265 1489 13330
= 8 13253
imp 13332 89
all 13333
imp 13334 89
spec 6465 1 6466
spec 8215 12540 13336
mp 121 13337 1489
spec 371 1 1489
spec 370 6 13339
mp 13280 13340 13283
mp 13335 13338 13341
mp 13269 13331 13342
intro 13343
mp 13272 13285 13344
intro 13345
mp 13275 13276 13346
intro 13347
intro 13348
mp 121 1489 1489
intro 13350
intro 13351
mp 455 1489 13352
intro 13353
dne 13354
mp 121 13349 13355
intro 13356
mp 453 1489 1489
intro 13358
intro 13359
mp 455 1489 13360
intro 13361
dne 13362
mp 453 13357 13363
intro 13364
mp 456 1489 1489
intro 13366
intro 13367
mp 458 1489 13368
intro 13369
dne 13370
mp 456 13365 13371
intro 13372
mp 458 1489 6633
intro 13374
dne 13375
mp 365 13373 13376
intro 13377
mp 459 13378 1489
mp 13252 1489 13379
intro 13380
gen 13381
mp 461 1489 13382
intro 13383
dne 13384
intro 13385
gen 13386
mp 13187 13236 13387
gen 13388
mp 464 13170 13389
intro 13390
+ 3738 1
= 13392 11310
imp 13393 89
all 13394
imp 13395 89
= 3793 18
imp 13397 89
all 13398
imp 13399 89
imp 13400 8213
all 13401
spec 166 5 1489
spec 13402 1 13403
spec 164 51 13404
= 169 11310
imp 13406 89
all 13407
imp 13408 89
= 13392 168
imp 13410 89
all 13411
imp 13412 89
+ 3743 1
= 13414 300
imp 13415 89
all 13416
imp 13417 89
= 13414 5
imp 13419 89
all 13420
imp 13421 89
imp 1522 13422
imp 13418 13423
+ 3780 1
= 13425 17
imp 13426 89
all 13427
imp 13428 89
= 13425 5
imp 13430 89
all 13431
imp 13432 89
imp 108 13433
imp 13429 13434
all 13435
spec 125 11310 1489
spec 13436 6 13437
spec 13424 11339 13438
= 11310 6
imp 11313 13422
spec 110 11310 1489
spec 13441 6 13442
subst 13119 6 8915 11328 13121
subst 11313 8915 6 13444 11311
mp 13440 13443 13445
mp 13413 13439 13446
= 7 11310
imp 13448 89
all 13449
imp 13450 89
= 301 168
imp 13452 89
all 13453
imp 13454 89
imp 186 1522
imp 13455 13456
spec 1531 193 1532
spec 13457 11339 13458
mp 173 13459 1489
= 193 11339
imp 11338 186
spec 110 193 1489
spec 13462 11339 13463
subst 11342 11339 229 11341 11356
subst 11338 229 11339 13465 11358
mp 13461 13464 13466
mp 13451 13460 13467
mp 13409 13447 13468
mp 13396 13405 13469
intro 13470
gen 13471
gen 13472
mp 446 13391 13473
intro 13474
= 2822 514
imp 13476 89
all 13477
imp 13478 89
* 112 64
= 13480 69
spec 13477 64 1489
* 127 9393
= 13483 1
* 431 5
* 2924 17
= 13486 4971
refl 13485
law 13488
subst 13487 431 17 1489 13489
= 1 13486
spec 3654 5 3661
subst 13491 13485 13480 13492 13489
subst 13484 13485 69 13490 13493
mp 13481 13482 13494
intro 13495
mp 13479 1489 13496
intro 13497
gen 13498
mp 434 1489 13499
intro 13500
dne 13501
intro 13502
gen 13503
gen 13504
gen 13505
mp 443 13475 13506
intro 13507
+ 10871 1
= 13509 69
imp 13510 89
all 13511
imp 13512 89
= 229 10871
imp 13514 89
all 13515
imp 13516 89
= 13509 5
imp 13518 89
all 13519
imp 13520 89
imp 13521 365
imp 13517 13522
spec 1774 10871 1775
spec 13523 59 13524
= 51 10871
= 51 1
imp 13527 365
spec 110 51 1489
spec 13528 10871 13529
= 1 10871
refl 10871
law 13532
subst 13531 10871 51 10886 13533
mp 13526 13530 13534
mp 13517 13525 13535
= 13509 148
imp 13537 89
all 13538
imp 13539 89
imp 365 13540
imp 654 13541
= 8285 2924
imp 13543 89
all 13544
imp 13545 89
imp 108 13546
imp 525 13547
all 13548
spec 8300 5 8301
spec 13549 51 13550
spec 13542 1 13551
mp 233 13552 1489
mp 365 13553 1489
mp 13513 13536 13554
intro 13555
intro 13556
gen 13557
gen 13558
mp 430 13508 13559
intro 13560
imp 97 421
spec 175 0 1489
spec 13562 1 13563
mp 97 13564 10350
gen 13565
mp 422 13561 13566
intro 13567
= 51 248
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 246 13573
imp 13574 89
= 51 268
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 266 13580
imp 13581 89
s 334
+ 13583 1
= 13584 282
imp 13585 89
all 13586
imp 13587 89
+ 287 334
= 51 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 13582 13596
imp 384 13597
all 13598
all 13599
imp 13575 89
imp 13600 13601
imp 13602 89
imp 13603 89
imp 13575 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
spec 414 51 1489
s 10871
= 224 13611
imp 13612 89
all 13613
imp 13614 89
* 1 13611
+ 13616 51
= 51 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13615 13622
imp 13623 89
* 168 51
s 13625
= 7 13626
imp 13627 89
all 13628
imp 13629 89
* 1 13626
+ 13631 5
= 51 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13630 13637
imp 13638 89
s 9369
+ 13640 1
* 280 51
s 13642
= 13641 13643
imp 13644 89
all 13645
imp 13646 89
* 1 13643
+ 13648 9369
= 51 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13647 13654
imp 13655 89
imp 13639 13656
imp 384 13657
all 13658
all 13659
imp 13624 89
imp 13660 13661
imp 13662 89
imp 13663 89
imp 13624 13664
imp 13665 89
spec 13607 51 1489
+ 223 0
= 13668 13611
spec 13613 0 1489
= 13668 1
+ 51 51
= 1 13611
= 13611 1
= 1 13672
= 13672 1
+ 51 0
s 13677
= 13678 193
add0 51
law 13680
refl 13678
law 13682
subst 13679 13677 51 13681 13683
addS 51 0
law 13685
subst 13676 13678 223 13684 13686
refl 13672
law 13688
subst 13675 13672 223 13687 13689
= 13611 193
refl 13611
law 13692
subst 13691 10871 51 10886 13693
subst 13674 223 13672 13690 13694
subst 13673 13611 13672 13695 13693
+ 13672 0
add0 13672
law 13698
= 13668 11344
refl 13668
law 13701
subst 13700 223 13672 13690 13702
subst 13671 13697 13672 13699 13703
subst 13671 13672 13611 13696 13704
mp 13669 13670 13705
intro 13706
mp 13615 1489 13707
* 0 13611
+ 13709 51
= 51 13710
spec 13619 0 1489
= 1 13710
= 13710 1
+ 0 51
spec 3 51 1489
= 13710 11339
= 13709 1
* 0 13672
spec 49 13672 1489
= 13709 48
refl 13709
law 13722
subst 13721 13611 13672 13695 13723
subst 13718 13719 0 13720 13724
refl 13710
law 13726
subst 13717 13709 0 13725 13727
subst 13714 13715 51 13716 13728
subst 13713 13710 51 13729 13727
mp 13711 13712 13730
intro 13731
mp 13621 13708 13732
intro 13733
mp 13624 1489 13734
mp 13660 1489 6727
mp 13624 13736 13734
intro 13737
mp 13663 13735 13738
intro 13739
mp 13666 13667 13740
intro 13741
mp 13609 13610 13742
intro 13743
gen 13744
mp 417 13568 13745
intro 13746
+ 148 1
= 13748 17
imp 13749 89
all 13750
imp 13751 89
= 113 148
imp 13753 89
all 13754
imp 13755 89
= 128 146
imp 13757 89
all 13758
imp 13759 89
= 147 5
imp 13761 89
all 13762
imp 13763 89
imp 13764 790
imp 13760 13765
spec 6465 70 6466
spec 13766 5 13767
= 128 2924
imp 13769 89
all 13770
imp 13771 89
imp 365 13772
spec 371 17 1489
spec 13773 1 13774
imp 2621 365
imp 97 13776
spec 210 0 1489
spec 13777 1 13778
mp 97 13779 10350
refl 0
law 13781
subst 191 0 1 1489 13782
mp 191 1489 13783
intro 13784
mp 2621 13780 13785
mp 365 13775 13786
mp 13756 13768 13787
= 148 1
imp 13789 13764
spec 110 70 1489
spec 13790 5 13791
mp 373 13792 1489
mp 13752 13788 13793
intro 13794
* 17 0
mul0 17
law 13797
= 148 431
refl 70
law 13800
subst 13799 1 0 1489 13801
subst 13789 13796 0 13798 13802
= 1 148
subst 13804 70 5 1489 13801
subst 4062 70 0 13803 13805
mp 239 1489 13806
intro 13807
mp 192 13795 13808
mp 117 1489 13809
intro 13810
gen 13811
mp 375 1489 13812
intro 13813
dne 13814
intro 13815
intro 13816
gen 13817
gen 13818
mp 380 13747 13819
intro 13820
+ 8754 1
= 13822 69
imp 13823 89
all 13824
imp 13825 89
= 25 8754
imp 13827 89
all 13828
imp 13829 89
= 113 9573
imp 13831 89
all 13832
imp 13833 89
+ 9573 1
= 13835 5
imp 13836 89
all 13837
imp 13838 89
imp 13839 121
imp 13834 13840
spec 8216 8751 8217
spec 13841 59 13842
= 5 8751
imp 4062 121
spec 110 5 1489
spec 13845 8751 13846
= 1 8754
refl 8751
law 13849
subst 13848 8751 5 3452 13850
mp 13844 13847 13851
mp 13830 13843 13852
= 13835 148
imp 13854 89
all 13855
imp 13856 89
imp 365 13857
imp 10390 13858
= 147 2924
imp 13860 89
all 13861
imp 13862 89
imp 108 13863
imp 8266 13864
all 13865
= 1273 112
imp 13867 89
all 13868
imp 13869 89
* 385 17
+ 13871 1
= 13872 148
imp 13873 89
all 13874
imp 13875 89
imp 108 13876
imp 13870 13877
all 13878
all 13879
spec 157 5 1489
spec 13880 5 13881
spec 13866 51 13882
spec 13859 1 13883
mp 6668 13884 6670
mp 365 13885 1489
mp 13826 13853 13886
intro 13887
gen 13888
gen 13889
mp 372 13821 13890
intro 13891
mp 352 1489 1489
intro 13893
intro 13894
mp 354 1489 13895
intro 13896
dne 13897
mp 349 1489 1489
intro 13899
intro 13900
mp 351 13898 13901
intro 13902
dne 13903
mp 228 13904 1489
mp 233 13905 1489
intro 13906
intro 13907
intro 13908
gen 13909
gen 13910
gen 13911
mp 361 13892 13912
intro 13913
imp 2634 89
spec 209 5 10577
imp 454 333
spec 206 5 1489
spec 13917 1 13918
mp 200 13919 1489
mp 204 13916 13920
spec 13845 1 13846
subst 2634 1 5 1489 2636
mp 104 13922 13923
mp 108 1489 13924
intro 13925
mp 13915 13921 13926
intro 13927
gen 13928
gen 13929
mp 222 13914 13930
intro 13931
spec 1531 1 1532
spec 10344 5 13933
spec 5604 1 5605
mp 108 13935 1489
mp 187 13936 1489
mp 186 13934 13937
mp 204 13938 1489
mp 1513 1514 13939
intro 13940
dne 13941
intro 13942
intro 13943
gen 13944
gen 13945
mp 215 13932 13946
intro 13947
mp 192 12855 1489
spec 2029 1 1489
+ 302 5
= 13951 1
= 1 133
refl 135
law 13954
subst 13953 135 17 1489 13955
subst 4246 17 135 13956 4254
= 13951 128
+ 51 3739
+ 112 193
+ 127 6
= 1 13961
= 13961 1
+ 127 8915
= 13964 1
+ 51 3792
= 13966 229
spec 9145 1 9146
refl 3771
law 13969
subst 13967 113 3739 13968 13970
+ 127 229
+ 51 128
= 13972 13973
spec 9157 51 9158
spec 13974 1 13975
subst 13965 3771 13959 13971 13976
= 13961 128
refl 13960
law 13979
subst 13978 193 229 11358 13980
subst 13963 3770 13959 13977 13981
subst 13962 13960 13959 13982 13980
+ 3712 1
+ 3768 5
= 13985 1
+ 3768 1
= 13987 13973
spec 10746 112 10747
spec 13988 1 13989
subst 13986 3771 13959 13971 13990
= 13951 13
refl 301
law 13993
subst 13992 300 3712 9747 13994
subst 13952 13984 13959 13991 13995
subst 13952 13959 13960 13983 13996
subst 13958 193 5 12094 13997
subst 13952 135 17 13957 13998
mp 1352 13950 13999
intro 14000
mp 2031 1489 14001
intro 14002
gen 14003
mp 196 13949 14004
intro 14005
dne 14006
mp 1355 1489 14007
intro 14008
= 112 113
subst 14010 0 1 2637 3491
subst 4848 25 5 1489 14011
mp 37 1489 14012
intro 14013
dne 14014
mp 1355 1489 14015
intro 14016
mp 192 14009 14017
intro 14018
dne 14019
mp 1355 1489 14020
intro 14021
gen 14022
mp 107 1489 14023
intro 14024
dne 14025
intro 14026
intro 14027
gen 14028
gen 14029
mp 211 13948 14030
intro 14031
imp 186 89
= 8 168
imp 14034 89
all 14035
imp 14036 89
imp 14033 14037
all 14038
imp 206 14039
all 14040
imp 97 89
imp 14042 1506
all 14043
ind 206
mp 97 1489 10350
intro 14046
dne 14047
intro 14048
gen 14049
mp 14044 14045 14050
= 25 300
imp 14052 89
all 14053
imp 14054 89
spec 174 17 1797
imp 13244 529
spec 14057 1 1489
= 718 6
imp 14059 89
all 14060
imp 14061 89
imp 790 14062
spec 175 17 1489
spec 14063 1 14064
mp 121 14065 1489
subst 1359 193 5 12094 14066
mp 1355 1489 14067
intro 14068
mp 454 14058 14069
mp 333 14056 14070
subst 13240 193 5 12094 14071
mp 14055 1489 14072
intro 14073
gen 14074
mp 196 13949 14075
intro 14076
dne 14077
mp 14037 1489 14078
intro 14079
spec 97 6 1489
subst 13174 0 1 2637 14081
mp 14037 1489 14082
intro 14083
mp 192 14080 14084
intro 14085
dne 14086
intro 14087
gen 14088
intro 14089
gen 14090
mp 14041 14051 14091
mp 207 14032 14092
intro 14093
= 193 0
imp 14095 89
= 6 193
imp 14097 89
all 14098
imp 14099 89
imp 14096 14100
imp 198 14101
all 14102
= 0 0
imp 14104 89
= 0 193
imp 14106 89
all 14107
imp 14108 89
imp 14105 14109
ind 198
mp 14104 1489 13782
intro 14112
dne 14113
intro 14114
mp 14110 14111 14115
= 193 193
spec 14098 1 1489
refl 193
law 14119
mp 14117 14118 14120
intro 14121
intro 14122
intro 14123
gen 14124
mp 14103 14116 14125
mp 199 14094 14126
intro 14127
mp 186 13934 1489
spec 110 1 1489
spec 109 5 14130
subst 2776 5 1 1489 2784
mp 2634 14131 14132
mp 204 14129 14133
mp 1513 1514 14134
intro 14135
intro 14136
gen 14137
gen 14138
mp 190 14128 14139
intro 14140
nz 1
law 14142
+ 5 193
= 14144 11314
+ 1 6
= 14146 11344
= 6 0
imp 14147 14148
+ 1 168
= 14150 13
= 168 5
imp 14151 14152
all 14153
spec 46 193 1489
spec 14154 0 14155
spec 14149 5 14156
+ 17 6
= 14158 1
= 1 3484
refl 11314
law 14161
subst 14160 11314 5 11318 14162
subst 11294 5 11314 14163 1489
+ 17 8915
= 14165 1
+ 17 229
= 14167 11303
spec 8999 51 9000
spec 14168 1 14169
subst 14166 10203 11291 11301 14170
= 14158 25
refl 14144
law 14173
subst 14172 193 229 11358 14174
subst 14159 10202 11291 14171 14175
subst 14159 11291 7 11333 14176
subst 14159 7 11314 14164 14177
mp 14145 14157 14178
mp 14095 14143 14179
mp 89 1489 14180
intro 14181
gen 14182
mp 179 1489 14183
intro 14184
dne 14185
intro 14186
gen 14187
mp 182 14141 14188
intro 14189
spec 13453 1 1489
+ 300 5
= 14192 193
= 1 135
refl 25
law 14195
subst 14194 25 5 1489 14196
subst 2776 5 25 14197 2784
= 14192 1
+ 51 42
s 25
s 135
= 1 14202
= 14202 1
+ 42 51
+ 5 112
+ 14206 51
= 14207 1
+ 1 3710
spec 10204 17 10206
+ 1 3738
+ 5 3743
= 14212 8
refl 14211
law 14214
subst 14213 3738 3710 3742 14215
+ 14206 1
= 14217 8997
spec 22 17 8700
spec 14218 51 14219
subst 14208 14211 14209 14216 14220
subst 14208 14209 14200 14210 14221
s 42
= 1 14207
+ 42 0
s 14225
+ 14206 0
s 14227
= 14228 193
add0 42
law 14230
refl 14226
law 14232
subst 14229 14225 42 14231 14233
addS 42 0
law 14235
subst 14208 14226 14223 14234 14236
refl 14205
law 14238
subst 14224 14205 14223 14237 14239
= 14202 193
spec 3740 1 3741
refl 14201
law 14243
subst 14241 25 42 14242 14244
subst 14204 14223 14205 14240 14245
subst 14204 14205 14200 14222 14246
subst 14203 14201 14200 14247 14244
+ 3712 5
= 14249 1
+ 51 135
= 14251 229
refl 11303
law 14253
subst 14252 25 42 14242 14254
= 13984 3771
spec 10746 17 10747
spec 14256 1 14257
subst 14250 11303 14200 14255 14258
= 14192 13
refl 169
law 14261
subst 14260 168 3710 3758 14262
subst 14199 11302 14200 14259 14263
subst 14199 14200 14201 14248 14264
subst 14193 25 5 14198 14265
mp 170 14191 14266
intro 14267
mp 13455 1489 14268
intro 14269
gen 14270
mp 107 1489 14271
intro 14272
dne 14273
intro 14274
gen 14275
gen 14276
mp 176 14190 14277
intro 14278
spec 130 1 1489
+ 113 5
= 14281 18
= 3793 113
= 3792 112
imp 14283 14284
= 6156 8
= 6155 5
imp 14286 14287
all 14288
spec 40 113 1489
spec 14289 17 14290
spec 14285 5 14291
+ 3792 17
= 14293 1
+ 1 14206
+ 133 5
= 1 14296
= 14296 1
+ 3705 5
= 14299 1
+ 5 3739
spec 32 112 9015
+ 17 3792
= 14303 25
refl 8997
law 14305
subst 14304 113 3739 13968 14306
+ 3705 1
+ 17 128
= 14308 14309
spec 8658 112 8659
spec 14310 1 14311
subst 14300 8997 14301 14307 14312
subst 14300 14301 14295 14302 14313
= 14296 13
spec 9145 5 9146
refl 159
law 14317
subst 14315 135 14206 14316 14318
subst 14298 14217 14295 14314 14319
subst 14297 159 14295 14320 14318
+ 3739 5
+ 5 127
+ 14323 17
= 14324 1
+ 1 135
+ 5 133
= 14327 8
refl 14326
law 14329
subst 14328 135 14206 14316 14330
+ 14323 1
= 14332 3774
spec 22 112 8700
spec 14333 5 14334
subst 14325 14326 14295 14331 14335
= 14293 42
refl 14281
law 14338
subst 14337 113 3739 13968 14339
subst 14294 14322 14295 14336 14340
subst 14294 14295 159 14321 14341
subst 14294 159 18 1489 14342
mp 14282 14292 14343
mp 114 14280 14344
intro 14345
mp 132 1489 14346
intro 14347
gen 14348
mp 162 1489 14349
intro 14350
dne 14351
intro 14352
gen 14353
gen 14354
gen 14355
mp 167 14279 14356
intro 14357
+ 1156 1
= 14359 146
imp 14360 89
all 14361
imp 14362 89
+ 3556 1
= 14364 1156
imp 14365 89
all 14366
imp 14367 89
+ 9369 2822
+ 1156 14369
= 14370 146
spec 14366 14369 1489
+ 5140 64
+ 3556 14373
= 14374 1076
= 1 8546
refl 636
law 14377
subst 14376 636 127 1489 14378
subst 7503 127 636 14379 7505
* 8546 5
+ 5140 14381
+ 3556 14382
* 8546 1
= 14383 14384
= 1 3792
refl 113
law 14387
subst 14386 113 17 1489 14388
subst 4246 17 113 14389 4254
= 14383 1
+ 9369 931
+ 1970 14392
+ 64 14393
* 636 113
* 8546 3792
= 1 14396
= 14396 1
+ 5 385
* 14399 3739
+ 17 256
* 14401 14323
= 14402 1
+ 64 9369
+ 1970 931
+ 14404 14405
+ 9393 5140
+ 971 5048
+ 14407 14408
= 14409 1
+ 9369 14405
+ 64 14411
+ 5140 14408
+ 9393 14413
= 14414 9410
+ 5140 1936
+ 971 10731
= 14416 14417
spec 11765 1970 11766
spec 14418 931 14419
refl 14412
law 14421
subst 14415 14411 14393 14420 14422
+ 14407 1
+ 9393 10731
= 14424 14425
spec 9520 9369 9521
spec 14426 14405 14427
subst 14410 14412 14394 14423 14428
* 5 3739
* 385 3739
+ 14430 14431
* 17 14323
* 256 14323
+ 14433 14434
= 14435 1
+ 14404 14431
+ 14407 14434
= 14438 14424
= 14434 1
+ 2827 1156
+ 9222 3556
= 14442 1
+ 1970 1156
+ 971 3556
= 14445 1936
spec 9229 112 9230
refl 14444
law 14448
subst 14446 1156 931 14447 14449
+ 1 3556
= 14442 14451
refl 14441
law 14453
subst 14452 2827 1970 9231 14454
subst 14443 14444 14405 14450 14455
* 256 8
+ 9222 9228
= 14457 14458
* 679 8
* 679 5
+ 14461 11909
= 14460 14462
all 14463
spec 74 385 1489
spec 14464 1 14465
spec 14459 112 14466
subst 14440 14441 14405 14456 14467
refl 14437
law 14469
subst 14439 14431 14405 14468 14470
+ 1 14434
= 14435 14472
= 14433 1
+ 59 9369
+ 69 5140
= 14476 11602
refl 14475
law 14478
subst 14477 59 64 10791 14479
spec 8768 1 8769
spec 72 112 14481
subst 14474 14475 14404 14480 14482
refl 14432
law 14484
subst 14473 14430 14404 14483 14485
subst 14436 14437 14406 14471 14486
* 14401 1
+ 70 9228
= 14488 14489
* 135 1
+ 431 59
= 14491 14492
all 14493
spec 80 5 1489
spec 14494 385 14495
spec 14490 3739 14496
subst 14403 14432 14406 14487 14497
subst 14403 14406 14394 14429 14498
* 14399 113
* 14401 3792
= 14501 14488
refl 14500
law 14503
subst 14502 113 3739 13968 14504
* 1 3792
= 14396 14506
spec 8860 5 8861
refl 14395
law 14509
subst 14507 636 14399 14508 14510
subst 14398 14500 14400 14505 14511
subst 14398 14400 14394 14499 14512
subst 14397 14395 14394 14513 14510
+ 1970 9369
+ 64 14515
+ 931 14516
+ 971 5140
+ 9393 14518
+ 5048 14519
= 14520 1
+ 931 14515
+ 64 14522
+ 5048 14518
+ 9393 14524
= 14525 9410
= 14524 1
+ 931 9369
+ 1970 14528
+ 5048 5140
+ 971 14530
= 14531 1936
+ 5048 1
+ 1 5048
= 14533 14534
spec 15 931 1489
spec 14535 9369 14536
refl 14529
law 14538
subst 14532 14528 14392 14537 14539
+ 5048 1936
+ 971 14533
= 14541 14542
+ 5075 8
+ 5075 1
+ 5 14545
= 14544 14546
all 14547
spec 34 931 1489
spec 14548 1970 14549
spec 14543 9369 14550
subst 14527 14529 14393 14540 14551
refl 14523
law 14553
subst 14526 14522 14393 14552 14554
+ 5048 9410
+ 9393 14533
= 14556 14557
spec 14548 64 14549
spec 14558 14515 14559
subst 14521 14523 14394 14555 14560
* 636 1
+ 9369 14562
+ 931 14563
+ 5048 14382
= 14565 14533
= 14382 1
+ 64 1970
+ 9369 14568
+ 9393 971
+ 5140 14570
= 14571 1
+ 9369 1970
+ 64 14573
+ 5140 971
+ 9393 14575
= 14576 9410
spec 11603 1970 11604
refl 14574
law 14579
subst 14577 14573 14515 14578 14580
+ 5140 9410
= 14582 14425
spec 11765 64 11766
spec 14583 1970 14584
subst 14572 14574 14516 14581 14585
= 14382 10731
= 14381 1
* 14399 1
* 14401 5
= 14590 1
+ 59 2827
+ 69 9222
= 14593 1
+ 64 2827
+ 9393 9222
= 14596 9410
refl 14595
law 14598
subst 14597 2827 1970 9231 14599
= 14593 9235
refl 14592
law 14602
subst 14601 59 64 10791 14603
subst 14594 14595 14568 14600 14604
spec 14490 1 14496
subst 14591 14592 14568 14605 14606
= 14381 64
refl 14562
law 14609
subst 14608 636 14399 14508 14610
subst 14588 14589 14568 14607 14611
refl 14563
law 14613
subst 14587 14562 14568 14612 14614
subst 14567 14569 14516 14586 14615
refl 14564
law 14617
subst 14566 14563 14516 14616 14618
+ 1 14382
= 14383 14620
+ 1156 14563
refl 14622
law 14623
subst 14621 1156 931 14447 14624
subst 14391 14564 14517 14619 14625
subst 14391 14517 14394 14561 14626
subst 14391 14394 14395 14514 14627
subst 14385 113 17 14390 14628
subst 14375 636 127 14380 14629
mp 14371 14372 14630
intro 14631
mp 14368 1489 14632
intro 14633
gen 14634
mp 116 1489 14635
intro 14636
dne 14637
mp 14363 1489 14638
intro 14639
gen 14640
mp 131 1489 14641
intro 14642
dne 14643
intro 14644
intro 14645
gen 14646
gen 14647
gen 14648
gen 14649
mp 158 14358 14650
intro 14651
+ 3702 1
= 14653 133
imp 14654 89
all 14655
imp 14656 89
+ 1159 1
= 14658 3702
imp 14659 89
all 14660
imp 14661 89
+ 3702 8
= 14663 133
spec 14660 8 1489
+ 1159 18
= 14666 3739
+ 8546 1
= 14666 14668
= 14666 1
+ 5 3765
+ 1 14671
+ 636 113
+ 8546 3792
= 1 14674
= 14674 1
+ 14399 3739
+ 14401 14323
= 14678 1
+ 1 3765
+ 5 14680
spec 32 3765 9015
+ 385 3739
+ 5 14683
+ 256 14323
+ 17 14685
= 14686 25
= 14685 1
+ 1 3702
+ 5 1159
= 14690 8
spec 8860 112 8861
refl 14689
law 14693
subst 14691 3702 3765 14692 14694
+ 679 8
+ 5 1684
= 14696 14697
all 14698
spec 34 385 1489
spec 14699 1 14700
spec 3730 112 14701
subst 14688 14689 14680 14695 14702
refl 14684
law 14704
subst 14687 14683 14680 14703 14705
+ 14401 1
+ 17 1604
= 14707 14708
spec 8658 385 8659
spec 14709 3739 14710
subst 14679 14684 14681 14706 14711
subst 14679 14681 14672 14682 14712
+ 14399 113
+ 14401 3792
= 14715 14707
refl 14714
law 14717
subst 14716 113 3739 13968 14718
+ 1 3792
= 14674 14720
refl 14673
law 14722
subst 14721 636 14399 14508 14723
subst 14676 14714 14677 14719 14724
subst 14676 14677 14672 14713 14725
subst 14675 14673 14672 14726 14723
+ 3765 13
+ 127 256
+ 14729 8709
= 14730 1
+ 1 14399
+ 112 14732
+ 5 14401
+ 127 14734
= 14735 1
+ 112 14399
+ 1 14737
+ 127 14401
+ 5 14739
= 14740 8
+ 127 25
= 14742 14309
spec 9157 5 9158
spec 14743 385 14744
refl 14738
law 14746
subst 14741 14737 14671 14745 14747
spec 3775 14399 9165
subst 14736 14738 14672 14748 14749
+ 385 13
+ 112 14751
+ 256 8709
+ 127 14753
= 14754 128
= 14753 1
+ 1 636
+ 5 8546
= 14758 8
refl 14757
law 14760
subst 14759 636 14399 14508 14761
spec 3730 5 14701
subst 14756 14757 14732 14762 14763
refl 14752
law 14765
subst 14755 14751 14732 14764 14766
+ 14729 1
+ 127 1604
= 14768 14769
+ 636 1
= 14771 9154
all 14772
spec 23 112 1489
spec 14773 385 14774
spec 14770 13 14775
subst 14731 14752 14733 14767 14776
subst 14731 14733 14672 14750 14777
+ 3765 8
+ 14729 18
= 14780 14768
refl 14779
law 14782
subst 14781 8 13 8957 14783
+ 1 18
= 14666 14785
refl 14663
law 14787
subst 14786 3702 3765 14692 14788
subst 14670 14779 14728 14784 14789
subst 14670 14728 14672 14778 14790
subst 14670 14672 14673 14727 14791
subst 14669 113 17 14390 14792
subst 14667 636 127 14380 14793
mp 14664 14665 14794
intro 14795
mp 14662 1489 14796
intro 14797
gen 14798
mp 116 1489 14799
intro 14800
dne 14801
mp 14657 1489 14802
intro 14803
gen 14804
mp 131 1489 14805
intro 14806
dne 14807
intro 14808
intro 14809
gen 14810
gen 14811
gen 14812
gen 14813
mp 145 14652 14814
intro 14815
= 3773 17
spec 13868 8 1489
+ 385 18
= 14819 1
= 14819 13
= 1 6155
subst 14822 3792 112 1489 6289
refl 112
law 14824
subst 10533 112 3792 14823 14825
+ 1 14323
+ 6155 5
= 1 14828
= 14828 1
+ 6469 5
= 14831 1
+ 5 7536
spec 32 127 9015
+ 17 636
= 14835 25
spec 3719 1 3720
refl 3774
law 14838
subst 14836 128 7536 14837 14839
+ 6469 1
+ 17 1273
= 14841 14842
spec 8658 127 8659
spec 14843 1 14844
subst 14832 3774 14833 14840 14845
subst 14832 14833 14827 14834 14846
= 14828 13
spec 3719 5 3720
refl 3793
law 14850
subst 14848 3792 14323 14849 14851
subst 14830 14332 14827 14847 14852
subst 14829 3793 14827 14853 14851
+ 127 13
+ 385 8709
= 14856 1
+ 5 6155
= 14858 8
refl 14720
law 14860
subst 14859 3792 14323 14849 14861
spec 3731 1 3732
spec 9156 5 14863
subst 14857 14720 14827 14862 14864
= 14819 1273
refl 3773
law 14867
subst 14866 8 13 8957 14868
subst 14820 14855 14827 14865 14869
subst 14820 14827 3793 14854 14870
subst 14821 3792 112 14826 14871
subst 14820 113 17 14390 14872
mp 14817 14818 14873
intro 14874
mp 13870 1489 14875
intro 14876
gen 14877
mp 116 1489 14878
intro 14879
dne 14880
mp 8213 1489 14881
intro 14882
gen 14883
mp 116 1489 14884
intro 14885
dne 14886
intro 14887
intro 14888
gen 14889
gen 14890
gen 14891
mp 126 14816 14892
intro 14893
= 11314 1
spec 106 0 1489
= 3484 1
subst 14897 5 1 1489 11318
mp 14895 14896 14898
intro 14899
intro 14900
gen 14901
gen 14902
mp 111 14894 14903
intro 14904
= 11339 193
spec 100 51 1489
= 1 6
subst 14908 193 229 11358 14120
subst 11343 229 193 14909 11341
mp 14906 14907 14910
intro 14911
gen 14912
mp 103 14905 14913
intro 14914
spec 95 1 1489
spec 3 1 1489
mp 3 14916 14917
intro 14918
gen 14919
mp 98 14915 14920
intro 14921
= 11344 1
spec 90 0 1489
mp 14923 14924 11348
intro 14925
gen 14926
mp 93 14922 14927
intro 14928
* 69 193
* 5 193
* 17 14931
= 14930 14932
imp 84 14933
all 14934
* 59 0
* 1 0
* 5 14937
= 14936 14938
ind 84
* 69 0
= 14941 1
* 5 0
= 13796 70
= 1 14943
mul0 1
law 14946
refl 14937
law 14948
subst 14945 14937 0 14947 14949
refl 14943
law 14951
subst 14944 0 14937 14950 14952
= 1 13796
mul0 5
law 14955
subst 14954 14943 0 14956 14952
subst 2620 14943 14938 14953 14957
mul0 59
law 14959
subst 14942 0 14938 14958 14960
mp 14939 14940 14961
* 514 6
= 14963 1
+ 82 69
* 514 5
+ 14966 514
= 14967 1
+ 83 69
+ 12016 514
= 14970 1
+ 59 5
* 17 14972
+ 69 17
* 112 14974
= 14975 431
* 17 6
= 1 14977
mulS 5 1
law 14979
refl 14931
law 14981
subst 14978 14931 14972 14980 14982
refl 14973
law 14984
subst 14976 14972 14931 14983 14985
= 1 14975
+ 69 1
* 112 14988
+ 12016 431
= 14989 14990
spec 9586 59 9587
spec 14991 5 14992
subst 14987 14973 14969 14993 14985
subst 14971 14973 14932 14986 14994
= 14967 11096
refl 14965
law 14997
subst 14996 82 83 1489 14998
subst 14968 14969 14932 14995 14999
mulS 69 1
law 15001
subst 14964 14965 14932 15000 15002
intro 15003
gen 15004
mp 14935 14962 15005
gen 15006
gen 15007
mp 87 14929 15008
intro 15009
+ 112 17
* 15011 5
= 15012 1
* 1 18
* 5 15011
= 15015 1
+ 4971 64
+ 9369 9393
= 15018 1
+ 70 64
+ 148 9393
= 15021 13748
spec 66 1 1489
spec 65 5 15023
refl 15020
law 15025
subst 15022 64 59 15024 15026
+ 1 9393
= 15018 15028
spec 65 17 15023
refl 15017
law 15031
subst 15029 4971 70 15030 15032
subst 15019 15020 77 15027 15033
* 5 113
+ 9369 59
= 15035 15036
spec 73 17 8804
spec 15037 5 15038
subst 15016 15017 77 15034 15039
* 15011 1
* 1 15011
= 15041 15042
spec 66 18 1489
spec 15043 1 15044
subst 15013 15014 77 15040 15045
gen 15046
gen 15047
gen 15048
mp 81 15010 15049
intro 15050
* 17 14144
* 17 193
+ 69 15053
= 15052 15054
imp 72 15055
all 15056
* 5 11344
+ 59 14943
= 15058 15059
ind 72
* 17 11314
= 15062 1
= 69 1
+ 59 0
+ 69 0
= 15066 14988
refl 15065
law 15068
subst 15067 0 14943 14957 15069
= 1 15066
add0 59
law 15072
subst 15071 15065 59 15073 15069
subst 15064 15065 15059 15070 15074
= 15062 70
refl 15058
law 15077
subst 15076 11344 1 11348 15078
subst 15063 59 15059 15075 15079
mp 15060 15061 15080
* 112 14158
= 15082 1
* 17 9
s 18
* 112 15085
= 15086 1
+ 68 17
* 112 18
+ 15089 112
= 15090 1
+ 71 17
+ 514 148
+ 15093 112
= 15094 1
+ 70 17
+ 69 15096
+ 148 112
+ 514 15098
+ 514 1
= 15099 15100
* 112 6
= 1 15102
mulS 17 1
law 15104
refl 15053
law 15106
subst 15103 15053 15096 15105 15107
refl 15097
law 15109
subst 15101 15096 15053 15108 15110
+ 15093 1
+ 514 13748
= 15112 15113
+ 3359 5
+ 15115 1
+ 3359 8
= 15116 15117
all 15118
spec 23 69 1489
spec 15119 70 15120
spec 15114 17 15121
subst 15095 15097 15054 15111 15122
= 15090 3739
refl 15088
law 15125
subst 15124 68 71 1489 15126
subst 15091 15092 15054 15123 15127
mulS 17 8
law 15129
subst 15087 15088 15054 15128 15130
= 15082 431
addS 5 1
law 15133
refl 15052
law 15135
subst 15132 14144 9 15134 15136
subst 15083 15084 15054 15131 15137
intro 15138
gen 15139
mp 15057 15081 15140
gen 15141
gen 15142
mp 75 15051 15143
intro 15144
= 14931 12876
imp 65 15146
all 15147
= 14937 48
ind 65
= 14943 1
* 0 5
= 1 15152
spec 49 1 1489
refl 48
law 15155
subst 15153 48 0 15154 15156
subst 15151 0 48 15157 14947
mp 15149 15150 15158
= 14977 1
= 14974 1
+ 64 5
* 6 17
= 1 15163
spec 62 1 1489
spec 61 5 15165
refl 12876
law 15167
subst 15164 12876 15162 15166 15168
= 14974 42
refl 14972
law 15171
subst 15170 59 64 1489 15172
subst 15161 15162 12876 15169 15173
subst 15160 14972 12876 15174 14980
intro 15175
gen 15176
mp 15148 15159 15177
gen 15178
mp 67 15145 15179
intro 15180
* 6 193
+ 14931 193
= 15182 15183
imp 61 15184
all 15185
+ 14937 0
= 13000 15187
ind 61
= 13004 1
+ 14943 0
= 1 15191
add0 14937
law 15193
refl 15187
law 15195
subst 15192 15187 14937 15194 15196
subst 2620 14937 15187 15197 14950
subst 15190 0 15187 15198 13008
mp 15188 15189 15199
* 168 6
= 15201 1
+ 11567 168
= 15203 1
+ 60 6
+ 69 5
+ 15206 168
= 15207 1
+ 60 5
s 15209
+ 15206 17
s 15211
= 15212 1
+ 14972 1
s 15214
+ 14974 5
s 15216
= 15217 1
+ 14972 193
+ 14974 6
= 15220 14146
refl 15219
law 15222
subst 15221 14972 14931 14983 15223
= 1 15220
addS 14972 1
law 15226
subst 15225 15219 15215 15227 15223
subst 15218 15219 15183 15224 15228
= 15212 193
+ 15206 1
+ 14988 5
= 15231 15232
+ 606 1
+ 15100 5
= 15234 15235
all 15236
spec 29 59 1489
spec 15237 1 15238
spec 15233 5 15239
refl 15210
law 15241
subst 15230 15209 15214 15240 15242
subst 15213 15215 15183 15229 15243
addS 60 5
law 15245
subst 15208 15210 15183 15244 15246
= 15203 14150
subst 15248 58 60 1489 13128
subst 15204 15205 15183 15247 15249
mulS 6 1
law 15251
subst 15202 13126 15183 15250 15252
intro 15253
gen 15254
mp 15186 15200 15255
gen 15256
mp 63 15181 15257
intro 15258
* 51 193
= 15260 193
imp 56 15261
all 15262
* 51 0
= 15264 0
ind 56
mul0 51
law 15267
mp 15265 15266 15268
* 51 6
= 15270 1
+ 55 51
+ 241 51
= 15273 1
+ 55 0
s 15275
+ 241 0
s 15277
= 15278 1
s 55
= 242 193
refl 15280
law 15282
subst 15281 55 1 1489 15283
= 15278 193
add0 55
law 15286
refl 15276
law 15288
subst 15285 15275 55 15287 15289
subst 15279 15280 193 15284 15290
addS 55 0
law 15292
subst 15274 15276 193 15291 15293
mulS 51 1
law 15295
subst 15271 15272 193 15294 15296
intro 15297
gen 15298
mp 15263 15269 15299
mp 57 15259 15300
intro 15301
= 8751 1
+ 14937 1
+ 14943 5
= 15305 1
= 15305 13
refl 15304
law 15308
subst 15307 14937 0 14947 15309
subst 15306 2 1 14917 15310
mulS 1 0
law 15312
subst 15303 15304 1 15311 15313
gen 15314
mp 54 15302 15315
intro 15316
* 0 193
= 15318 0
imp 49 15319
all 15320
* 0 0
= 15322 0
ind 49
mul0 0
law 15325
mp 15323 15324 15326
* 0 6
= 15328 1
+ 48 0
+ 15152 0
= 15331 1
add0 48
law 15333
subst 15332 48 0 1489 15334
mulS 0 1
law 15336
subst 15329 15330 0 15335 15337
intro 15338
gen 15339
mp 15321 15327 15340
mp 50 15317 15341
intro 15342
= 113 25
imp 15344 4242
= 128 8
= 127 5
imp 15346 15347
all 15348
spec 40 17 1489
spec 15349 5 15350
spec 15345 1 15351
= 135 1
= 14206 1
spec 14 5 11340
subst 15354 13 8 15355 1489
subst 15353 42 8 15356 14242
mp 36 15352 15357
intro 15358
gen 15359
gen 15360
gen 15361
mp 47 15343 15362
intro 15363
+ 17 193
= 15365 14144
imp 15366 37
imp 38 15367
all 15368
= 11314 11344
imp 15370 104
ind 38
subst 14897 11344 1 11348 1489
subst 4062 11314 1 15373 14163
intro 15374
mp 15371 15372 15375
= 14201 9
inj 25 8
law 15378
+ 112 6
= 15380 1
subst 15381 14144 9 15134 1489
= 1 15380
addS 17 1
law 15384
refl 15365
law 15386
subst 15383 15365 14201 15385 15387
subst 14204 15365 9 15382 15388
mp 15377 15379 15389
mp 36 1489 15390
intro 15391
intro 15392
gen 15393
mp 15369 15376 15394
gen 15395
gen 15396
mp 41 15364 15397
intro 15398
+ 112 18
= 15400 1
+ 15011 5
= 15402 1
+ 8709 1
+ 17 112
+ 15405 1
= 15406 9437
spec 8658 17 8659
spec 15407 1 15408
= 15402 13
spec 3740 5 3741
refl 19
law 15412
subst 15410 18 8709 15411 15413
subst 15403 15404 31 15409 15414
= 1 15402
+ 15011 1
= 15417 9436
spec 3795 5 3796
spec 15418 1 15419
subst 15416 19 20 15420 15413
subst 15401 19 31 15415 15421
gen 15422
gen 15423
gen 15424
mp 35 15399 15425
intro 15426
+ 17 13
+ 135 17
= 1 15429
spec 3795 1 3796
spec 8657 5 15431
refl 26
law 15433
subst 15430 26 15428 15432 15434
= 15400 113
refl 20
law 15437
subst 15436 8 13 8957 15438
subst 15401 15428 26 15435 15439
subst 15403 20 26 15440 15420
gen 15441
gen 15442
gen 15443
mp 30 15427 15444
intro 15445
+ 18 193
+ 17 14144
= 15447 15448
imp 21 15449
all 15450
+ 8 0
+ 5 11344
= 15452 15453
ind 21
+ 18 0
= 15456 1
= 18 25
= 1 11314
refl 11344
law 15460
subst 15459 11344 1 11348 15461
refl 8
law 15463
subst 15458 1 11344 15462 15464
add0 8
law 15466
subst 15457 8 15453 15465 15467
mp 15454 15455 15468
+ 15011 6
= 15470 1
s 19
s 15402
= 15473 1
s 20
s 15400
= 15476 1
+ 17 9
+ 112 15085
= 15479 113
= 1 14158
subst 15481 14144 9 15134 14174
refl 15478
law 15483
subst 15480 9 14144 15482 15484
= 1 15479
addS 17 8
law 15487
subst 15486 15478 15475 15488 15484
subst 15477 15478 15448 15485 15489
= 15473 193
refl 15472
law 15492
subst 15491 19 20 1489 15493
subst 15474 15475 15448 15490 15494
addS 18 1
law 15496
subst 15471 15472 15448 15495 15497
intro 15498
gen 15499
mp 15451 15469 15500
gen 15501
gen 15502
mp 24 15446 15503
intro 15504
= 14144 11286
imp 14 15506
all 15507
= 11344 2
ind 14
+ 0 5
= 1 15511
refl 2
law 15513
subst 15512 2 1 14917 15514
subst 14895 1 2 15515 11348
mp 15509 15510 15516
= 15085 1
s 13
= 1 11289
spec 11 1 1489
spec 10 5 15521
subst 15520 11286 15519 15522 11360
= 15085 193
refl 9
law 15525
subst 15524 8 13 1489 15526
subst 15518 15519 11286 15523 15527
subst 14159 9 11286 15528 15134
intro 15529
gen 15530
mp 15508 15517 15531
gen 15532
mp 16 15505 15533
intro 15534
+ 6 193
s 14144
= 15536 15537
imp 10 15538
all 15539
+ 193 0
= 15541 11345
ind 10
+ 6 0
= 15544 1
subst 14097 1 11344 15462 14120
add0 193
law 15547
subst 15545 193 11345 15546 15548
mp 15542 15543 15549
+ 168 6
= 15551 1
s 7
s 11292
= 15554 1
s 9
s 15085
= 15557 193
refl 15556
law 15559
subst 15558 9 14144 15482 15560
= 15554 193
refl 15553
law 15563
subst 15562 7 9 1489 15564
subst 15555 15556 15537 15561 15565
addS 6 1
law 15567
subst 15552 15553 15537 15566 15568
intro 15569
gen 15570
mp 15540 15550 15571
gen 15572
mp 12 15535 15573
intro 15574
+ 0 193
= 15576 193
imp 3 15577
all 15578
+ 0 0
= 15580 0
ind 3
add0 0
law 15583
mp 15581 15582 15584
+ 0 6
= 15586 1
s 2
s 15511
= 15589 193
refl 15588
law 15591
subst 15590 2 1 1489 15592
addS 0 1
law 15594
subst 15587 15588 193 15593 15595
intro 15596
gen 15597
mp 15579 15585 15598
mp 4 15575 15599"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
