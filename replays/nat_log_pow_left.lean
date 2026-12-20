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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n11
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
v n6
s 73
+ 74 3
v n8
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 73
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 39 3
= 105 1
imp 106 9
all 107
imp 108 9
= 13 0
imp 109 110
= 39 0
imp 112 110
= 4 39
imp 114 9
all 115
imp 116 9
+ 1 3
v n5
= 118 119
imp 120 9
all 121
imp 122 9
= 24 76
imp 124 9
all 125
imp 126 9
v n9
* 5 128
s 129
+ 130 3
= 131 55
imp 132 9
all 133
imp 134 9
+ 60 129
= 39 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 135 141
imp 142 9
imp 48 143
imp 127 144
all 145
all 146
s 32
+ 148 3
* 74 5
s 150
= 149 151
imp 152 9
all 153
imp 154 9
* 3 151
+ 156 32
= 13 157
imp 158 9
all 159
imp 160 9
imp 161 9
imp 155 162
imp 163 9
imp 164 9
imp 147 165
imp 166 9
imp 167 9
imp 22 168
imp 169 9
imp 170 9
all 171
imp 172 9
imp 173 9
all 174
imp 175 9
+ 5 3
= 177 73
imp 178 9
all 179
imp 180 9
* 5 119
= 75 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 181 187
imp 188 9
imp 189 9
imp 176 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 123 195
imp 117 196
imp 197 9
imp 113 198
imp 199 9
imp 200 9
imp 111 201
imp 202 9
v n7
+ 204 3
= 205 1
imp 206 9
all 207
imp 208 9
= 5 0
imp 209 210
imp 112 210
= 4 204
imp 213 9
all 214
imp 215 9
= 24 204
imp 217 9
all 218
imp 219 9
v n12
* 5 221
s 222
+ 223 3
= 224 55
imp 225 9
all 226
imp 227 9
+ 60 222
= 39 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 228 234
imp 235 9
imp 48 236
imp 220 237
all 238
all 239
s 119
* 241 5
s 242
= 149 243
imp 244 9
all 245
imp 246 9
* 3 243
+ 248 32
= 13 249
imp 250 9
all 251
imp 252 9
imp 253 9
imp 247 254
imp 255 9
imp 256 9
imp 240 257
imp 258 9
imp 259 9
imp 22 260
imp 261 9
imp 262 9
all 263
imp 264 9
imp 265 9
all 266
imp 267 9
* 5 76
= 75 269
imp 270 9
all 271
imp 272 9
imp 273 9
imp 181 274
imp 275 9
imp 276 9
imp 268 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 123 282
imp 216 283
imp 284 9
imp 212 285
imp 286 9
imp 287 9
imp 211 288
imp 289 9
= 119 0
= 3 0
imp 291 292
= 118 73
imp 294 9
all 295
imp 296 9
= 31 204
imp 298 9
all 299
imp 300 9
* 73 5
+ 302 3
= 303 13
imp 304 9
imp 301 305
imp 306 9
imp 307 9
all 308
imp 309 9
imp 297 310
imp 311 9
imp 293 312
imp 313 9
= 13 3
imp 314 315
imp 290 316
imp 203 317
imp 104 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325"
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
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
* 168 259
s 440
* 441 5
* 363 259
s 443
* 444 1
s 445
= 442 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 219 453
imp 439 454
imp 435 455
imp 424 456
all 457
all 458
all 459
all 460
s 70
* 5 462
+ 463 1
* 17 464
s 465
s 69
* 467 462
= 466 468
all 469
all 470
all 471
= 59 112
imp 473 89
all 474
imp 475 89
imp 204 476
imp 309 477
all 478
= 7 112
imp 480 89
all 481
imp 482 89
* 6 127
s 484
* 485 1
* 363 127
s 487
* 488 17
s 489
= 486 490
imp 491 89
all 492
imp 493 89
imp 483 494
all 495
imp 496 89
all 497
imp 498 89
imp 479 499
imp 305 500
all 501
all 502
s 368
+ 413 5
* 504 505
+ 17 506
* 1 505
+ 508 17
* 509 363
+ 510 5
= 507 511
all 512
all 513
all 514
all 515
= 169 488
imp 517 89
all 518
imp 519 89
* 1 488
+ 521 17
= 259 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
* 488 1
= 530 5
imp 531 89
all 532
imp 533 89
+ 259 5
= 535 522
imp 536 89
all 537
imp 538 89
imp 539 89
imp 520 540
imp 541 89
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 296 112
imp 550 89
all 551
imp 552 89
= 59 127
imp 554 89
all 555
imp 556 89
imp 344 557
imp 309 558
all 559
= 5 522
imp 561 89
all 562
imp 563 89
imp 564 89
imp 520 565
imp 566 89
= 169 259
imp 568 89
all 569
imp 570 89
v n6
* 168 572
s 573
= 7 574
imp 575 89
all 576
imp 577 89
v n7
* 1 574
+ 580 5
= 579 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
= 112 581
imp 589 89
all 590
imp 591 89
imp 592 89
imp 578 593
imp 594 89
imp 588 595
imp 571 596
all 597
all 598
imp 599 89
imp 567 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 344 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 258 428
all 613
all 614
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 363
imp 640 89
all 641
imp 642 89
+ 368 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 369 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 367 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 390
all 665
all 666
all 667
all 668
= 7 488
imp 670 89
all 671
imp 672 89
+ 521 5
= 259 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 529 682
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
imp 588 707
imp 571 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 351 715
imp 309 716
all 717
all 718
all 719
all 720
+ 363 1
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
= 169 572
imp 737 89
all 738
imp 739 89
* 168 579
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
imp 756 258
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
imp 789 588
imp 571 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 259 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 588
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 579
s 815
+ 816 1
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 572
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 259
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
imp 239 876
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
+ 69 1
= 894 112
imp 895 89
imp 483 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 309 904
all 905
all 906
= 17 0
= 1 112
imp 908 909
+ 318 5
= 911 127
imp 912 89
all 913
imp 914 89
imp 915 89
imp 483 916
imp 917 89
imp 553 918
imp 919 89
imp 910 920
imp 921 89
imp 898 922
all 923
all 924
all 925
all 926
= 5 0
= 1 17
imp 928 929
+ 70 5
= 931 112
imp 932 89
all 933
imp 934 89
imp 935 89
imp 219 936
imp 937 89
imp 305 938
imp 939 89
imp 930 940
imp 941 89
imp 942 89
all 943
imp 944 89
all 945
all 946
= 722 259
imp 948 89
all 949
imp 950 89
* 127 112
+ 952 17
= 953 259
imp 954 89
imp 951 955
imp 956 89
= 7 259
imp 958 89
all 959
imp 960 89
* 127 5
+ 962 1
= 963 259
imp 964 89
imp 961 965
imp 966 89
= 112 5
= 17 1
imp 969 89
imp 968 970
imp 971 89
imp 967 972
imp 957 973
all 974
all 975
all 976
all 977
all 978
all 979
imp 908 928
= 7 127
imp 982 89
all 983
imp 984 89
+ 413 1
= 986 127
imp 987 89
imp 985 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 553 993
imp 994 89
imp 981 995
imp 996 89
imp 922 898
imp 997 998
imp 553 999
all 1000
all 1001
all 1002
all 1003
imp 922 895
imp 997 1005
all 1006
all 1007
all 1008
all 1009
imp 928 191
imp 305 901
imp 1012 89
imp 1011 1013
imp 1014 89
all 896
imp 1016 89
imp 1015 1017
all 1018
all 1019
all 1020
= 619 112
imp 1022 89
all 1023
imp 1024 89
s 133
+ 1026 1
= 1027 135
imp 1028 89
all 1029
imp 1030 89
imp 108 1031
imp 1025 1032
all 1033
all 1034
all 1035
all 1036
* 17 6
= 722 1038
imp 1039 89
all 1040
imp 1041 89
imp 1015 1042
imp 305 1043
all 1044
all 1045
all 1046
+ 148 1
= 1048 127
imp 1049 89
all 1050
imp 1051 89
imp 204 1052
imp 1052 204
imp 1054 89
imp 1053 1055
imp 1056 89
imp 997 1057
imp 553 1058
all 1059
all 1060
all 1061
all 1062
imp 186 89
imp 1064 204
all 1065
all 1066
= 224 112
imp 1068 89
all 1069
imp 1070 89
= 113 51
imp 1072 89
all 1073
imp 1074 89
imp 1075 191
* 5 747
s 1077
+ 1078 1
= 1079 265
imp 1080 89
all 1081
imp 1082 89
+ 270 1077
= 127 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 258 1091
imp 740 1092
all 1093
all 1094
imp 1095 834
imp 1096 89
imp 1097 89
imp 239 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
* 5 127
= 722 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 344 1112
imp 1113 89
imp 1114 89
imp 1106 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 305 1120
imp 1071 1121
imp 1122 89
imp 1011 1123
imp 1124 89
imp 1125 89
imp 1076 1126
imp 1127 89
imp 1128 1120
imp 305 1129
imp 1071 1130
all 1131
all 1132
all 1133
= 70 5
imp 1135 89
all 1136
imp 1137 89
imp 192 108
imp 1138 1139
all 1140
all 1141
* 5 572
s 1143
+ 1144 1
= 1145 265
imp 1146 89
all 1147
imp 1148 89
+ 270 1143
= 127 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
imp 258 1157
imp 243 1158
all 1159
all 1160
= 722 226
imp 1162 89
all 1163
imp 1164 89
+ 231 112
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1161 1174
imp 1175 89
imp 1176 89
imp 239 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 1 51
imp 1185 1186
all 1187
all 1188
= 722 859
imp 1190 89
all 1191
imp 1192 89
+ 864 112
= 17 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
imp 1201 89
imp 853 1202
imp 1203 89
imp 1204 89
imp 239 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 169 579
imp 1214 89
all 1215
imp 1216 89
imp 1217 1092
all 1218
all 1219
* 620 5
s 1221
= 722 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 112
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1220 1236
imp 1237 89
imp 1238 89
imp 239 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
* 1 112
= 5 1248
imp 1249 89
imp 1247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1213 1255
all 1256
all 1257
all 1258
= 619 1222
imp 1260 89
all 1261
imp 1262 89
+ 1227 127
= 17 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 1271 89
imp 1220 1272
imp 1273 89
imp 1274 89
imp 239 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1247 104
imp 1283 1284
all 1285
all 1286
all 1287
all 1288
* 5 780
s 1290
+ 1291 1
= 1292 265
imp 1293 89
all 1294
imp 1295 89
+ 270 1290
= 127 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 258 1304
imp 740 1305
all 1306
all 1307
imp 1308 834
imp 1309 89
imp 1310 89
imp 239 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 747 572
= 169 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 1305
all 1325
all 1326
* 259 112
s 1328
+ 1329 1
+ 572 127
s 1331
* 1332 5
s 1333
= 1330 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 1328
= 17 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
imp 1347 89
imp 1327 1348
imp 1349 89
imp 1350 89
imp 239 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1319 1359
all 1360
all 1361
imp 845 1362
all 1363
all 1364
all 1365
= 169 747
imp 1367 89
all 1368
imp 1369 89
imp 1370 1305
all 1371
all 1372
* 846 5
s 1374
= 619 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 127
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1373 1389
imp 1390 89
imp 1391 89
imp 239 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1217 1305
all 1401
all 1402
imp 1403 1236
imp 1404 89
imp 1405 89
imp 239 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 1138
imp 1400 1415
imp 132 1416
all 1417
all 1418
all 1419
all 1420
all 1421
imp 845 309
all 1423
all 1424
imp 309 1425
all 1426
= 296 259
imp 1428 89
all 1429
imp 1430 89
imp 1414 108
imp 1400 1432
imp 132 1433
imp 1431 1434
all 1435
all 1436
all 1437
all 1438
all 1439
= 224 259
imp 1441 89
all 1442
imp 1443 89
+ 259 1
= 1445 51
imp 1446 89
all 1447
imp 1448 89
imp 1449 908
= 112 0
imp 1451 908
v n10
* 5 1453
s 1454
+ 1455 1
= 1456 265
imp 1457 89
all 1458
imp 1459 89
+ 270 1454
= 127 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
imp 258 1468
imp 1370 1469
all 1470
all 1471
= 722 1375
imp 1473 89
all 1474
imp 1475 89
+ 1380 112
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1472 1485
imp 1486 89
imp 1487 89
imp 239 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
= 8 259
imp 1497 89
all 1498
imp 1499 89
+ 620 1
= 1501 1143
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1496 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 424 1514
imp 1444 1515
imp 1516 89
imp 1452 1517
imp 1518 89
imp 1519 89
imp 1450 1520
imp 1521 89
= 722 17
imp 1523 89
all 1524
imp 1525 89
= 619 5
imp 1527 89
all 1528
imp 1529 89
imp 1319 1530
imp 1526 1531
imp 1522 1532
imp 424 1533
imp 1444 1534
all 1535
all 1536
all 1537
all 1538
all 1539
imp 428 439
imp 1319 1541
imp 1522 1542
imp 1444 1543
all 1544
all 1545
all 1546
all 1547
all 1548
* 747 572
= 169 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 1305
all 1555
all 1556
* 572 127
s 1558
* 1559 5
s 1560
= 722 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 112
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1557 1575
imp 1576 89
imp 1577 89
imp 239 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 845 1586
all 1587
all 1588
imp 845 1589
all 1590
all 1591
all 1592
imp 1319 428
imp 439 1594
imp 1522 1595
imp 424 1596
imp 1444 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 8 0
imp 1604 89
all 1605
imp 1606 89
imp 1607 191
all 1608
imp 1128 191
imp 1075 1610
all 1611
all 1612
all 1613
all 1597
all 1615
all 1616
all 1617
all 1618
s 146
+ 1620 1
= 1621 148
imp 1622 89
all 1623
imp 1624 89
imp 108 1625
imp 305 1626
imp 1025 1627
all 1628
all 1629
all 1630
all 1631
imp 1414 186
imp 1400 1633
imp 1025 1634
imp 1444 1635
all 1636
all 1637
all 1638
all 1639
all 1640
imp 1403 1272
imp 1642 89
imp 1643 89
imp 239 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1247 108
imp 1652 1653
all 1654
all 1655
all 1656
imp 108 1657
all 1658
all 1659
* 5 51
s 1661
+ 1662 1
= 1663 265
imp 1664 89
all 1665
imp 1666 89
+ 270 1661
= 127 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 258 1675
imp 571 1676
all 1677
all 1678
* 363 5
s 1680
= 224 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 51
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1679 1695
imp 1696 89
imp 1697 89
imp 239 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
all 1706
imp 908 191
imp 985 1050
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 553 1713
imp 1714 89
imp 1708 1715
imp 1716 89
imp 1717 104
imp 997 1718
all 1719
all 1720
all 1721
all 1722
= 894 0
imp 1724 89
imp 483 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 305 1730
imp 1731 89
imp 1011 1732
imp 1733 89
imp 1734 191
all 1735
all 1736
= 25 51
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
= 0 0
imp 1743 191
= 224 17
imp 1745 89
all 1746
imp 1747 89
= 296 0
imp 1749 89
all 1750
imp 1751 89
* 5 112
= 296 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1607 1758
imp 1759 89
imp 1760 89
imp 845 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1752 1766
imp 1748 1767
imp 1768 89
imp 1744 1769
imp 1770 89
imp 1771 89
imp 1742 1772
imp 1773 89
imp 1774 191
all 1775
all 1776
= 259 0
imp 1778 89
hyp
= 127 0
imp 1781 89
+ 579 1
= 1783 51
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
= 224 579
imp 1789 89
all 1790
imp 1791 89
= 112 1
imp 428 1793
imp 692 1794
spec 214 17 1780
spec 1795 1 1796
imp 1373 1485
imp 1798 89
imp 1799 89
imp 239 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 740 1469
all 1811
all 1812
imp 1813 834
imp 1814 89
imp 1815 89
imp 239 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
spec 892 112 1780
spec 1827 17 1828
= 128 17
imp 1830 89
all 1831
imp 1832 89
* 579 127
+ 1834 1
= 1835 112
imp 1836 89
all 1837
imp 1838 89
imp 1833 1839
imp 1839 1833
imp 1841 89
imp 1840 1842
= 572 0
imp 1844 928
= 296 579
imp 1846 89
all 1847
imp 1848 89
= 7 747
imp 1850 89
all 1851
imp 1852 89
* 579 17
+ 1854 1
= 1855 112
imp 1856 89
imp 1853 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1849 1862
imp 1863 89
imp 1845 1864
imp 1865 89
= 296 747
imp 1867 89
all 1868
imp 1869 89
= 579 0
imp 1871 908
= 7 780
imp 1873 89
all 1874
imp 1875 89
* 747 112
+ 1877 1
= 1878 127
imp 1879 89
imp 1876 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1870 1885
imp 1886 89
imp 1872 1887
imp 1888 89
* 747 5
+ 1890 1
= 1891 127
imp 1892 89
all 1893
imp 1894 89
imp 344 1895
imp 1895 344
imp 1897 89
imp 1896 1898
imp 1899 89
imp 1889 1900
imp 1870 1901
= 296 780
imp 1903 89
all 1904
imp 1905 89
= 747 0
imp 1907 928
= 7 1453
imp 1909 89
all 1910
imp 1911 89
* 780 17
+ 1913 1
= 1914 259
imp 1915 89
imp 1912 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1906 1921
imp 1922 89
imp 1908 1923
imp 1924 89
* 780 5
+ 1926 1
= 1927 259
imp 1928 89
all 1929
imp 1930 89
imp 204 1931
imp 1931 204
imp 1933 89
imp 1932 1934
imp 1935 89
imp 1925 1936
imp 1906 1937
all 1938
= 986 572
imp 1940 89
imp 985 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 553 1946
imp 1947 89
imp 981 1948
imp 1949 89
= 1048 572
imp 1951 89
all 1952
imp 1953 89
imp 204 1954
imp 1954 204
imp 1956 89
imp 1955 1957
imp 1958 89
imp 1950 1959
imp 553 1960
all 1961
all 1962
spec 1062 17 1780
spec 1963 572 1964
spec 1939 5 1965
spec 1902 112 1966
= 0 572
imp 1968 89
= 2 579
imp 1970 89
all 1971
imp 1972 89
= 0 1
imp 1974 89
imp 1975 309
imp 97 1976
spec 210 0 1780
spec 1977 572 1978
spec 97 572 1780
mp 1973 1979 1980
refl 0
law 1982
subst 191 0 572 1780 1983
mp 1844 1780 1984
intro 1985
mp 1969 1981 1986
mp 1849 1967 1987
mp 1866 1988 1780
mp 1841 1780 1780
intro 1990
intro 1991
mp 1843 1989 1992
intro 1993
dne 1994
= 8 572
imp 1996 89
all 1997
imp 1998 89
v n11
* 2000 747
= 169 2001
imp 2002 89
all 2003
imp 2004 89
v n12
* 5 2006
s 2007
+ 2008 1
= 2009 265
imp 2010 89
all 2011
imp 2012 89
+ 270 2007
= 127 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 258 2021
imp 2005 2022
all 2023
all 2024
* 780 572
s 2026
* 2027 5
s 2028
= 722 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 112
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2025 2043
imp 2044 89
imp 2045 89
imp 239 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
+ 747 1
= 2055 51
imp 2056 89
all 2057
imp 2058 89
imp 2059 908
imp 1778 908
= 224 747
imp 2062 89
all 2063
imp 2064 89
= 296 572
imp 2066 89
all 2067
imp 2068 89
v n13
* 5 2070
s 2071
+ 2072 1
= 2073 265
imp 2074 89
all 2075
imp 2076 89
+ 270 2071
= 127 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 258 2085
imp 1370 2086
all 2087
all 2088
imp 2089 1485
imp 2090 89
imp 2091 89
imp 239 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 8 579
imp 2101 89
all 2102
imp 2103 89
s 579
+ 2105 1
= 2106 1290
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2100 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2069 2119
imp 2065 2120
imp 2121 89
imp 2061 2122
imp 2123 89
imp 2124 89
imp 2060 2125
imp 2126 89
= 224 780
imp 2128 89
all 2129
imp 2130 89
+ 780 1
= 2132 51
imp 2133 89
all 2134
imp 2135 89
imp 2136 1451
imp 1844 1451
= 169 780
imp 2139 89
all 2140
imp 2141 89
v n14
* 5 2143
s 2144
+ 2145 1
= 2146 265
imp 2147 89
all 2148
imp 2149 89
+ 270 2144
= 127 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 258 2158
imp 2142 2159
all 2160
all 2161
* 2105 5
s 2163
= 722 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 112
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
imp 2177 89
imp 2162 2178
imp 2179 89
imp 2180 89
imp 239 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
= 8 747
imp 2190 89
all 2191
imp 2192 89
s 747
+ 2194 1
= 2195 1454
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2189 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1849 2208
imp 2131 2209
imp 2210 89
imp 2138 2211
imp 2212 89
imp 2213 89
imp 2137 2214
imp 2215 89
* 2006 780
= 169 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 2086
all 2222
all 2223
* 1453 579
s 2225
* 2226 5
s 2227
= 722 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 112
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2224 2242
imp 2243 89
imp 2244 89
imp 239 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
* 747 259
+ 2254 1
= 2255 127
imp 2256 89
all 2257
imp 2258 89
imp 2104 2259
imp 2253 2260
imp 2216 2261
imp 2131 2262
= 224 1453
imp 2264 89
all 2265
imp 2266 89
+ 1453 1
= 2268 51
imp 2269 89
all 2270
imp 2271 89
imp 2272 1781
imp 1871 1781
= 169 1453
imp 2275 89
all 2276
imp 2277 89
v n15
* 5 2279
s 2280
+ 2281 1
= 2282 265
imp 2283 89
all 2284
imp 2285 89
+ 270 2280
= 127 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 258 2294
imp 2278 2295
all 2296
all 2297
* 2194 5
s 2299
= 722 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 112
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 89
imp 2298 2314
imp 2315 89
imp 2316 89
imp 239 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 8 780
imp 2326 89
all 2327
imp 2328 89
s 780
+ 2330 1
* 5 2000
= 2331 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2329 2337
imp 2338 89
imp 2339 89
imp 2325 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 1870 2345
imp 2267 2346
imp 2347 89
imp 2274 2348
imp 2349 89
imp 2350 89
imp 2273 2351
imp 2352 89
imp 740 2159
all 2354
all 2355
imp 2356 834
imp 2357 89
imp 2358 89
imp 239 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 25 259
imp 2368 89
all 2369
imp 2370 89
imp 2193 2371
imp 2367 2372
imp 2353 2373
imp 2267 2374
all 2375
* 572 112
= 224 2000
imp 2378 89
all 2379
imp 2380 89
+ 2000 1
= 2382 51
imp 2383 89
all 2384
imp 2385 89
imp 2386 908
imp 1907 908
v n16
* 5 2389
s 2390
+ 2391 1
= 2392 265
imp 2393 89
all 2394
imp 2395 89
+ 270 2390
= 127 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 258 2404
imp 1370 2405
all 2406
all 2407
imp 2408 1485
imp 2409 89
imp 2410 89
imp 239 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
= 8 1453
imp 2420 89
all 2421
imp 2422 89
s 1453
+ 2424 1
= 2425 2007
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
imp 2432 89
imp 2419 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 1906 2438
imp 2381 2439
imp 2440 89
imp 2388 2441
imp 2442 89
imp 2443 89
imp 2387 2444
imp 2445 89
imp 740 2295
all 2447
all 2448
imp 2449 834
imp 2450 89
imp 2451 89
imp 239 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2329 439
imp 2460 2461
imp 2446 2462
imp 2381 2463
all 2464
all 2465
= 224 2006
imp 2467 89
all 2468
imp 2469 89
+ 2006 1
= 2471 51
imp 2472 89
all 2473
imp 2474 89
imp 2475 908
v n17
* 5 2477
s 2478
+ 2479 1
= 2480 265
imp 2481 89
all 2482
imp 2483 89
+ 270 2478
= 127 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 258 2492
imp 1370 2493
all 2494
all 2495
imp 2496 1485
imp 2497 89
imp 2498 89
imp 239 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
= 1501 2071
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 1500 2512
imp 2513 89
imp 2514 89
imp 2507 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 424 2520
imp 2470 2521
imp 2522 89
imp 1452 2523
imp 2524 89
imp 2525 89
imp 2476 2526
imp 2527 89
imp 740 2405
all 2529
all 2530
imp 2531 834
imp 2532 89
imp 2533 89
imp 239 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 1541
imp 2528 2543
imp 2470 2544
all 2545
all 2546
all 2547
spec 1548 579 1780
spec 2548 259 2549
spec 2466 17 2550
spec 2376 2377 2551
spec 2263 1 2552
mp 2065 2553 1780
mp 2127 2554 1780
imp 2142 1469
all 2556
all 2557
imp 2558 2178
imp 2559 89
imp 2560 89
imp 239 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 2253
s 2332
+ 2571 1
= 2572 265
imp 2573 89
all 2574
imp 2575 89
+ 270 2332
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 258 2584
imp 740 2585
all 2586
all 2587
imp 2588 834
imp 2589 89
imp 2590 89
imp 239 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
* 2070 572
= 169 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 2159
all 2605
all 2606
* 2000 127
s 2608
* 2609 5
s 2610
= 722 2611
imp 2612 89
all 2613
imp 2614 89
* 1 2611
+ 2616 112
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
imp 2624 89
imp 2607 2625
imp 2626 89
imp 2627 89
imp 239 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2599 2636
all 2637
= 169 2000
imp 2639 89
all 2640
imp 2641 89
imp 2642 2022
all 2643
all 2644
* 2330 5
s 2646
= 2106 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 579
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2645 2661
imp 2662 89
imp 2663 89
imp 239 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 169 2006
imp 2673 89
all 2674
imp 2675 89
imp 2676 2086
all 2677
all 2678
* 2424 5
s 2680
= 722 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 112
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 89
imp 2679 2695
imp 2696 89
imp 2697 89
imp 239 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
* 2143 572
= 169 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 2295
all 2712
all 2713
* 2006 127
s 2715
* 2716 5
s 2717
= 722 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 112
= 17 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
imp 2731 89
imp 2714 2732
imp 2733 89
imp 2734 89
imp 239 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 845 2743
all 2744
all 2745
imp 2706 2746
imp 1554 2405
all 2748
all 2749
imp 2750 1575
imp 2751 89
imp 2752 89
imp 239 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 845 2761
all 2762
all 2763
imp 2367 2764
all 2765
spec 1592 579 1780
spec 2766 572 2767
spec 2747 127 2768
mp 2672 2769 1780
spec 2638 112 2770
spec 2570 1 2771
mp 1808 2772 1780
mp 2054 2555 2773
= 128 127
imp 2775 89
all 2776
imp 2777 89
imp 1449 1451
imp 1778 1451
= 2106 1143
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2104 2785
imp 2786 89
imp 2787 89
imp 2569 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2069 2793
imp 1444 2794
imp 2795 89
imp 2780 2796
imp 2797 89
imp 2798 89
imp 2779 2799
imp 2800 89
+ 572 1
= 2802 51
imp 2803 89
all 2804
imp 2805 89
imp 2806 1781
imp 1844 1781
= 224 572
imp 2809 89
all 2810
imp 2811 89
imp 2278 2585
all 2813
all 2814
imp 2815 2314
imp 2816 89
imp 2817 89
imp 239 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 2195 815
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2193 2831
imp 2832 89
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 1849 2839
imp 2812 2840
imp 2841 89
imp 2808 2842
imp 2843 89
imp 2844 89
imp 2807 2845
imp 2846 89
= 1445 259
imp 2848 89
all 2849
imp 2850 89
imp 2569 2104
imp 2851 2852
imp 2847 2853
imp 1849 2854
imp 1787 1778
imp 1871 1778
= 722 2647
imp 2858 89
all 2859
imp 2860 89
+ 2652 112
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 89
imp 2645 2870
imp 2871 89
imp 2872 89
imp 239 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
= 2331 1077
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2329 2886
imp 2887 89
imp 2888 89
imp 2881 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 1870 2894
imp 1792 2895
imp 2896 89
imp 2857 2897
imp 2898 89
imp 2899 89
imp 2856 2900
imp 2901 89
= 25 572
imp 2903 89
all 2904
imp 2905 89
imp 2599 2193
imp 2906 2907
imp 2902 2908
imp 1870 2909
all 2910
= 2425 1290
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2423 2916
imp 2917 89
imp 2918 89
imp 2100 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 1906 2924
imp 2065 2925
imp 2926 89
imp 2388 2927
imp 2928 89
imp 2929 89
imp 2060 2930
imp 2931 89
imp 740 2022
all 2933
all 2934
imp 2935 834
imp 2936 89
imp 2937 89
imp 239 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 2329
imp 439 2947
imp 2932 2948
imp 1906 2949
all 2950
all 2951
imp 2136 908
imp 1370 2159
all 2954
all 2955
imp 2956 1485
imp 2957 89
imp 2958 89
imp 239 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 1501 1454
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 1500 2972
imp 2973 89
imp 2974 89
imp 2967 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 424 2980
imp 2131 2981
imp 2982 89
imp 1452 2983
imp 2984 89
imp 2985 89
imp 2953 2986
imp 2987 89
imp 740 2086
all 2989
all 2990
imp 2991 834
imp 2992 89
imp 2993 89
imp 239 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 428
imp 439 3003
imp 2988 3004
imp 424 3005
all 3006
all 3007
all 3008
spec 1618 127 1780
spec 3009 259 3010
spec 2952 112 3011
spec 2911 112 3012
spec 2855 1 3013
= 0 259
imp 3015 89
= 2 572
imp 3017 89
all 3018
imp 3019 89
spec 1977 259 1978
spec 97 259 1780
mp 3020 3021 3022
subst 191 0 259 1780 1983
mp 1778 1780 3024
intro 3025
mp 3016 3023 3026
mp 2069 3014 3027
mp 2801 3028 1780
spec 92 112 1780
mp 2778 3029 3030
mp 1808 3031 1780
mp 1999 2774 3032
mp 1839 1995 3033
mp 1833 1780 3034
intro 3035
gen 3036
mp 1810 1829 3037
intro 3038
dne 3039
mp 121 1797 3040
imp 1319 89
all 3042
spec 1827 1 1828
= 25 127
imp 3045 89
all 3046
imp 3047 89
imp 1217 1469
all 3049
all 3050
imp 3051 1236
imp 3052 89
imp 3053 89
imp 239 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
= 113 259
imp 3063 89
all 3064
imp 3065 89
imp 2104 3066
imp 3062 3067
imp 2847 3068
imp 2812 3069
imp 2193 2906
imp 2599 3071
imp 2902 3072
imp 1792 3073
all 3074
imp 2946 2461
imp 2932 3076
imp 2065 3077
all 3078
all 3079
imp 3002 1541
imp 2988 3081
imp 2131 3082
all 3083
all 3084
all 3085
spec 1548 127 1780
spec 3086 259 3087
spec 3080 112 3088
spec 3075 5 3089
spec 3070 1 3090
imp 243 2022
all 3092
all 3093
imp 3094 283
imp 3095 89
imp 3096 89
imp 239 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 243 2086
all 3106
all 3107
imp 3108 283
imp 3109 89
imp 3110 89
imp 239 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 224 5
imp 3120 89
all 3121
imp 3122 89
imp 2706 3123
imp 3119 3124
imp 1870 3125
imp 2131 3126
imp 243 2159
all 3128
all 3129
= 619 226
imp 3131 89
all 3132
imp 3133 89
+ 231 127
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 3130 3143
imp 3144 89
imp 3145 89
imp 239 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 169 2070
imp 3155 89
all 3156
imp 3157 89
imp 3158 2159
all 3159
all 3160
s 2000
* 3162 5
s 3163
= 722 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 112
= 17 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
imp 3177 89
imp 3161 3178
imp 3179 89
imp 3180 89
imp 239 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 186
imp 3154 3190
imp 1906 3191
imp 2267 3192
all 3193
imp 243 2295
all 3195
all 3196
imp 3197 3143
imp 3198 89
imp 3199 89
imp 239 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 1217 2295
all 3209
all 3210
imp 3211 1236
imp 3212 89
imp 3213 89
imp 239 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 186
imp 3208 3223
imp 553 3224
imp 2381 3225
all 3226
all 3227
imp 2408 1389
imp 3229 89
imp 3230 89
imp 239 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 1217 2405
all 3240
all 3241
imp 3242 1236
imp 3243 89
imp 3244 89
imp 239 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 186
imp 3239 3254
imp 1025 3255
imp 2470 3256
all 3257
all 3258
all 3259
spec 1640 579 1780
spec 3260 0 3261
spec 3228 572 3262
spec 3194 51 3263
spec 3127 127 3264
mp 2065 3265 1780
mp 1849 3266 1987
spec 294 579 1780
mp 3105 3267 3268
mp 2672 3269 1780
mp 1444 3091 3270
mp 2801 3271 1780
mp 1319 3272 1780
* 2000 572
= 169 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 2022
all 3279
all 3280
* 780 127
s 3282
* 3283 5
s 3284
= 722 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 112
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3281 3299
imp 3300 89
imp 3301 89
imp 239 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
all 1857
imp 3311 89
all 1880
imp 3313 89
* 2006 579
= 169 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 2086
all 3320
all 3321
* 1453 259
s 3323
* 3324 5
s 3325
= 722 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 112
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3322 3340
imp 3341 89
imp 3342 89
imp 239 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 2104
imp 3314 3352
imp 2216 3353
imp 1849 3354
imp 2367 2193
imp 2371 3356
imp 2353 3357
imp 1870 3358
all 3359
* 572 5
imp 2460 2329
imp 439 3362
imp 2446 3363
imp 1906 3364
all 3365
all 3366
imp 2542 428
imp 439 3368
imp 2528 3369
imp 424 3370
all 3371
all 3372
all 3373
spec 1618 579 1780
spec 3374 259 3375
spec 3367 17 3376
spec 3360 3361 3377
spec 3355 1 3378
mp 2069 3379 3027
mp 2127 3380 1780
imp 1871 191
imp 1876 1893
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 1870 3387
imp 3388 89
imp 3382 3389
imp 3390 89
imp 3391 1895
= 894 259
imp 3393 89
imp 483 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 305 3399
imp 3400 89
imp 1011 3401
imp 3402 89
all 3394
imp 3404 89
imp 3403 3405
all 3406
spec 1020 17 1780
spec 3407 572 3408
spec 3392 5 3409
mp 1866 3410 1780
mp 3312 3381 3411
imp 3062 3351
spec 2638 5 2770
spec 3413 1 3414
mp 1319 3415 1780
mp 3310 3412 3416
mp 1999 3273 3417
mp 3048 1780 3418
intro 3419
gen 3420
mp 3043 3044 3421
intro 3422
dne 3423
mp 344 3041 3424
intro 3425
= 2055 5
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3431 1853
spec 221 572 1780
spec 3432 51 3433
mp 1788 3434 1780
mp 1792 3426 3435
mp 969 1780 3436
intro 3437
= 1 5
imp 1778 191
= 7 579
imp 3441 89
all 3442
imp 3443 89
+ 3361 1
= 3445 0
imp 3446 89
imp 3444 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 2069 3452
imp 3453 89
imp 3440 3454
imp 3455 89
imp 1844 191
* 579 5
+ 3458 1
= 3459 0
imp 3460 89
imp 1853 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 1849 3466
imp 3467 89
imp 3457 3468
imp 3469 89
imp 3470 191
spec 1736 259 1780
spec 3471 1 3472
= 1855 5
imp 3474 89
imp 1853 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 1849 3480
imp 3481 89
imp 1845 3482
imp 3483 89
imp 1787 928
imp 1781 928
imp 1217 2022
all 3487
all 3488
imp 3489 1236
imp 3490 89
imp 3491 89
imp 239 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
+ 846 1
= 3501 1077
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 1999 3506
imp 3507 89
imp 3508 89
imp 3500 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 1431 3514
imp 1792 3515
imp 3516 89
imp 3486 3517
imp 3518 89
imp 3519 89
imp 3485 3520
imp 3521 89
imp 2059 191
imp 3002 2114
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 2069 3528
imp 2065 3529
imp 3530 89
imp 3440 3531
imp 3532 89
imp 3533 89
imp 3523 3534
imp 3535 89
imp 3536 191
imp 2059 3537
imp 2136 191
= 722 1454
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 344 3544
imp 3545 89
imp 3546 89
imp 2367 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 305 3552
imp 2131 3553
imp 3554 89
imp 1011 3555
imp 3556 89
imp 3557 89
imp 3539 3558
imp 3559 89
imp 3560 191
imp 2136 3561
all 3562
spec 1613 572 1780
spec 3563 127 3564
spec 3538 5 3565
mp 1787 3566 1780
mp 3522 3567 1780
subst 3484 5 0 3568 1780
mp 3456 3473 3569
refl 1
law 3571
subst 3439 1 0 3570 3572
= 128 51
imp 3574 89
all 3575
imp 3576 89
imp 3577 908
imp 1781 908
= 224 127
imp 3580 89
all 3581
imp 3582 89
= 3501 260
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 1999 3588
imp 3589 89
imp 3590 89
imp 1808 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 1431 3596
imp 3583 3597
imp 3598 89
imp 3579 3599
imp 3600 89
imp 3601 89
imp 3578 3602
imp 3603 89
imp 1449 191
imp 1824 2788
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 2069 3610
imp 1444 3611
imp 3612 89
imp 3440 3613
imp 3614 89
imp 3615 89
imp 3605 3616
imp 3617 89
imp 3618 191
imp 1449 3619
imp 2806 191
= 722 815
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 344 3626
imp 3627 89
imp 3628 89
imp 2599 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 305 3634
imp 2812 3635
imp 3636 89
imp 1011 3637
imp 3638 89
imp 3639 89
imp 3621 3640
imp 3641 89
imp 3642 191
imp 2806 3643
all 3644
spec 1613 112 1780
spec 3645 127 3646
spec 3620 17 3647
imp 2278 1676
all 3649
all 3650
= 224 2300
imp 3652 89
all 3653
imp 3654 89
+ 2305 51
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 3651 3664
imp 3665 89
imp 3666 89
imp 239 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 3501 2300
imp 3676 89
all 3677
imp 3678 89
+ 2305 572
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 2815 3688
imp 3689 89
imp 3690 89
imp 239 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 2642 1676
all 3700
all 3701
imp 3702 2870
imp 3703 89
imp 3704 89
imp 239 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
= 1445 5
imp 3714 89
all 3715
imp 3716 89
imp 3713 3717
imp 2672 3718
= 619 2681
imp 3720 89
all 3721
imp 3722 89
+ 2686 127
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 2679 3732
imp 3733 89
imp 3734 89
imp 239 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 2676 1676
all 3744
all 3745
imp 3746 2695
imp 3747 89
imp 3748 89
imp 239 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 108
imp 3743 3758
all 3759
imp 1217 2159
all 3761
all 3762
imp 3763 1272
imp 3764 89
imp 3765 89
imp 239 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 1217 1676
all 3775
all 3776
imp 3777 1236
imp 3778 89
imp 3779 89
imp 239 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 108
imp 3774 3789
all 3790
all 3791
imp 3211 1272
imp 3793 89
imp 3794 89
imp 239 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 1653
all 3804
all 3805
all 3806
imp 3430 3807
spec 1659 572 1780
spec 3808 51 3809
mp 1787 3810 1780
spec 3792 259 3811
spec 3760 112 3812
spec 3719 51 3813
mp 3699 3814 1780
spec 1706 259 1780
mp 3675 3815 3816
mp 3577 3648 3817
mp 3604 3818 1780
subst 1793 0 1 3573 3819
mp 969 1780 3820
intro 3821
mp 1788 3438 3822
intro 3823
dne 3824
mp 969 1780 3825
intro 3826
imp 1743 928
= 296 1077
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 1607 3833
imp 3834 89
imp 3835 89
imp 3500 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 1752 3841
imp 1792 3842
imp 3843 89
imp 3828 3844
imp 3845 89
imp 3846 89
imp 3485 3847
imp 3848 89
= 296 1290
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 1607 3854
imp 3855 89
imp 3856 89
imp 3002 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 1752 3862
imp 2065 3863
imp 3864 89
imp 1744 3865
imp 3866 89
imp 3867 89
imp 3523 3868
imp 3869 89
imp 3870 191
spec 1776 572 1780
spec 3871 5 3872
imp 191 908
= 169 1290
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 204 3879
imp 3880 89
imp 3881 89
imp 2100 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 309 3887
imp 2065 3888
imp 3889 89
imp 3874 3890
imp 3891 89
imp 3892 89
imp 2060 3893
imp 3894 89
subst 3895 127 0 1780 1780
mp 3849 3873 3896
subst 3484 5 0 3897 1780
mp 3456 3473 3898
subst 3439 1 0 3899 3572
imp 1743 908
= 296 260
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 1607 3906
imp 3907 89
imp 3908 89
imp 1808 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 1752 3914
imp 3583 3915
imp 3916 89
imp 3901 3917
imp 3918 89
imp 3919 89
imp 3578 3920
imp 3921 89
= 296 1143
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 1607 3927
imp 3928 89
imp 3929 89
imp 1824 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 1752 3935
imp 1444 3936
imp 3937 89
imp 1744 3938
imp 3939 89
imp 3940 89
imp 3605 3941
imp 3942 89
imp 3943 191
spec 1776 112 1780
spec 3944 17 3945
imp 191 1451
= 169 1143
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 204 3952
imp 3953 89
imp 3954 89
imp 2569 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 309 3960
imp 1444 3961
imp 3962 89
imp 3947 3963
imp 3964 89
imp 3965 89
imp 2779 3966
imp 3967 89
subst 3968 127 0 1780 1780
mp 3922 3946 3969
subst 1793 0 1 3900 3970
mp 969 1780 3971
intro 3972
mp 1782 3827 3973
intro 3974
dne 3975
mp 969 1780 3976
intro 3977
= 3445 17
imp 3979 89
imp 3444 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 2069 3985
imp 3986 89
imp 3440 3987
mp 3440 1780 1780
intro 3989
intro 3990
mp 3988 1780 3991
intro 3992
dne 3993
mp 1778 3994 1780
subst 3439 1 0 3995 3572
= 112 51
= 127 1
imp 3998 3717
spec 110 112 1780
spec 3999 51 4000
imp 243 2585
all 4002
all 4003
= 3501 226
imp 4005 89
all 4006
imp 4007 89
+ 231 572
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 89
imp 4004 4017
imp 4018 89
imp 4019 89
imp 239 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 3094 1174
imp 4029 89
imp 4030 89
imp 239 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 1186
spec 1188 572 1780
spec 4040 112 4041
imp 571 2022
all 4043
all 4044
= 2106 1681
imp 4046 89
all 4047
imp 4048 89
+ 1686 579
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 4045 4058
imp 4059 89
imp 4060 89
imp 239 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
subst 4069 259 0 1780 1780
mp 4028 4042 4070
mp 3997 4001 4071
mp 3577 3648 4072
mp 3604 4073 1780
subst 1793 0 1 3996 4074
mp 969 1780 4075
intro 4076
mp 1779 3978 4077
intro 4078
dne 4079
intro 4080
intro 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
gen 4087
gen 4088
gen 4089
gen 4090
intro 4091
mp 1771 1780 1780
intro 4093
intro 4094
mp 1773 1780 4095
intro 4096
dne 4097
mp 1744 1780 1780
intro 4099
intro 4100
mp 1770 4098 4101
intro 4102
dne 4103
mp 1743 4104 1983
intro 4105
gen 4106
gen 4107
mp 1777 4092 4108
intro 4109
imp 928 1743
* 17 0
+ 4112 1
= 4113 0
imp 4114 89
imp 483 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 305 4120
imp 4121 89
imp 4111 4122
imp 4123 89
= 986 0
imp 4125 89
imp 985 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 553 4131
imp 4132 89
imp 981 4133
imp 4134 89
= 1048 0
imp 4136 89
imp 985 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 553 4142
imp 4143 89
imp 1708 4144
imp 4145 89
imp 4146 104
imp 4135 4147
imp 1451 928
= 147 0
imp 4150 89
imp 961 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 424 4156
imp 4157 89
imp 4149 4158
imp 4159 89
imp 1451 191
= 963 0
imp 4162 89
imp 961 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 424 4168
imp 4169 89
imp 4161 4170
imp 4171 89
imp 4172 104
imp 4160 4173
all 4174
all 4148
all 4176
spec 1722 0 1780
spec 4177 5 4178
spec 4175 1 4179
spec 4148 0 4180
mp 1734 4181 1780
intro 1983
mp 4111 1780 4183
* 5 0
+ 4185 0
= 4186 0
imp 4187 89
imp 305 4188
imp 4189 89
spec 4118 0 1780
mp 305 1780 1780
+ 4112 0
= 4193 1
+ 0 0
add0 0
law 4196
+ 1 0
= 4193 4198
mul0 5
law 4200
refl 4186
law 4202
subst 4199 4185 0 4201 4203
subst 4194 4195 0 4197 4204
mp 4187 4192 4205
intro 4206
mp 4190 4191 4207
intro 4208
intro 4209
mp 4121 4184 4210
intro 4211
mp 4124 4182 4212
intro 4213
gen 4214
gen 4215
mp 1737 4110 4216
intro 4217
imp 908 89
mp 994 1780 1780
intro 4220
intro 4221
mp 996 1780 4222
intro 4223
dne 4224
= 0 17
imp 4226 89
= 2 112
imp 4228 89
all 4229
imp 4230 89
spec 1977 17 1978
spec 97 17 1780
mp 4231 4232 4233
subst 191 0 17 1780 1983
mp 908 1780 4235
intro 4236
mp 4227 4234 4237
mp 553 4225 4238
= 147 259
imp 4240 89
imp 961 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 424 4246
imp 4247 89
imp 4149 4248
mp 4247 1780 1780
intro 4250
intro 4251
mp 4249 1780 4252
intro 4253
dne 4254
= 0 112
imp 4256 89
= 2 127
imp 4258 89
all 4259
imp 4260 89
spec 1977 112 1978
spec 97 112 1780
mp 4261 4262 4263
subst 191 0 112 1780 1983
mp 1451 1780 4265
intro 4266
mp 4257 4264 4267
mp 424 4255 4268
= 112 17
imp 4270 187
+ 952 5
= 4272 259
imp 4273 89
imp 571 4274
imp 4275 89
= 722 572
imp 4277 89
all 4278
imp 4279 89
* 259 127
+ 4281 17
= 4282 572
imp 4283 89
imp 4280 4284
imp 4285 89
= 7 572
imp 4287 89
all 4288
imp 4289 89
+ 1328 1
= 4291 572
imp 4292 89
imp 4290 4293
imp 4294 89
= 127 112
imp 4296 970
imp 4297 89
imp 4295 4298
imp 4286 4299
= 619 579
imp 4301 89
all 4302
imp 4303 89
* 572 259
+ 4305 112
= 4306 579
imp 4307 89
imp 4304 4308
imp 4309 89
= 3445 579
imp 4311 89
imp 3444 4312
imp 4313 89
= 259 5
imp 1793 89
imp 4315 4316
imp 4317 89
imp 4314 4318
imp 4310 4319
all 4320
= 722 747
imp 4322 89
all 4323
imp 4324 89
* 579 572
+ 4326 17
= 4327 747
imp 4328 89
imp 4325 4329
imp 4330 89
= 3459 747
imp 4332 89
imp 1853 4333
imp 4334 89
= 572 5
imp 4336 970
imp 4337 89
imp 4335 4338
imp 4331 4339
all 4340
all 4341
= 722 780
imp 4343 89
all 4344
imp 4345 89
+ 1877 17
= 4347 780
imp 4348 89
imp 4346 4349
imp 4350 89
= 1891 780
imp 4352 89
imp 1876 4353
imp 4354 89
imp 4355 972
imp 4351 4356
all 4357
all 4358
all 4359
= 953 1453
imp 4361 89
imp 951 4362
imp 4363 89
= 963 1453
imp 4365 89
imp 961 4366
imp 4367 89
imp 4368 972
imp 4364 4369
all 4370
all 4371
all 4372
all 4373
spec 979 259 1780
spec 4374 127 4375
spec 4360 112 4376
spec 4342 5 4377
spec 4321 17 4378
spec 4300 1 4379
mp 4276 4380 1780
mp 4243 4381 1780
mp 4270 1780 1780
intro 4383
intro 4384
mp 4271 4382 4385
intro 4386
dne 4387
intro 4388
mp 4240 1780 1780
intro 4390
intro 4391
mp 4242 1780 4392
intro 4393
dne 4394
mp 4240 4389 4395
intro 4396
mp 961 1780 1780
intro 4398
intro 4399
mp 4242 1780 4400
intro 4401
dne 4402
mp 961 4397 4403
intro 4404
mp 4243 4405 1780
mp 4270 1780 4406
intro 4407
gen 4408
mp 4245 4269 4409
intro 4410
dne 4411
intro 4412
mp 987 1780 1780
intro 4414
intro 4415
mp 989 1780 4416
intro 4417
dne 4418
mp 987 4413 4419
intro 4420
mp 985 1780 1780
intro 4422
intro 4423
mp 989 1780 4424
intro 4425
dne 4426
mp 985 4421 4427
intro 4428
mp 990 4429 1780
mp 37 1780 4430
intro 4431
gen 4432
mp 992 4239 4433
intro 4434
dne 4435
mp 104 1780 4436
intro 4437
mp 1708 1780 1780
intro 4439
intro 4440
mp 1716 1780 4441
intro 4442
dne 4443
mp 908 4444 1780
subst 3439 1 0 4445 3572
mp 981 1780 1780
intro 4447
intro 4448
mp 996 1780 4449
intro 4450
dne 4451
mp 908 4452 1780
subst 969 0 1 4446 4453
mp 104 1780 4454
intro 4455
mp 4219 4438 4456
intro 4457
dne 4458
intro 4459
intro 4460
gen 4461
gen 4462
gen 4463
gen 4464
mp 1723 4218 4465
intro 4466
= 169 620
imp 4468 89
all 4469
imp 4470 89
imp 4471 1676
all 4472
all 4473
s 363
* 4475 5
s 4476
= 224 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 51
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
imp 4474 4491
imp 4492 89
imp 4493 89
imp 239 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 1706 4502
all 4503
imp 243 1676
all 4505
all 4506
imp 4507 283
imp 4508 89
imp 4509 89
imp 239 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
ind 1706
spec 294 51 1780
mp 4518 4519 4520
imp 850 1676
all 4522
all 4523
imp 4524 1202
imp 4525 89
imp 4526 89
imp 239 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
* 51 51
spec 56 51 1780
imp 740 1676
all 4538
all 4539
imp 4540 834
imp 4541 89
imp 4542 89
imp 239 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
* 112 51
s 4552
+ 4553 1
= 4554 859
imp 4555 89
all 4556
imp 4557 89
+ 864 4552
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
imp 4566 89
imp 4524 4567
imp 4568 89
imp 4569 89
imp 239 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4551 4578
all 4579
spec 887 51 1780
spec 4580 1 4581
spec 4579 51 4582
mp 1706 4583 1780
subst 4535 4536 51 4537 4584
intro 4585
gen 4586
mp 4504 4521 4587
mp 1707 4467 4588
intro 4589
= 169 2105
imp 4591 89
all 4592
imp 4593 89
imp 4594 1305
all 4595
all 4596
s 620
* 4598 5
s 4599
= 619 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 127
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
imp 4613 89
imp 4597 4614
imp 4615 89
imp 4616 89
imp 239 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4594 1092
all 4626
all 4627
= 722 4600
imp 4629 89
all 4630
imp 4631 89
+ 4605 112
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 4628 4641
imp 4642 89
imp 4643 89
imp 239 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 108
imp 4625 4653
all 4654
all 4655
imp 1656 4656
all 4657
imp 243 1092
all 4659
all 4660
imp 4661 3143
imp 4662 89
imp 4663 89
imp 239 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 243 830
all 4673
all 4674
imp 4675 1174
imp 4676 89
imp 4677 89
imp 239 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 108
imp 4672 4687
all 4688
all 4689
ind 1656
imp 969 121
spec 110 5 1780
spec 4692 1 4693
imp 243 1305
all 4695
all 4696
imp 4697 1174
imp 4698 89
imp 4699 89
imp 239 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 1186
spec 1188 112 1780
spec 4709 5 4710
mp 4672 4711 1780
refl 5
law 4713
subst 929 5 51 4712 4714
= 51 1
imp 4661 1174
imp 4717 89
imp 4718 89
imp 239 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 1186
spec 1188 17 1780
spec 4728 1 4729
mp 4686 4730 1780
subst 3439 1 51 4731 3572
refl 51
law 4733
subst 4716 51 1 4732 4734
subst 3439 51 5 4715 4735
mp 104 4694 4736
intro 4737
intro 4738
gen 4739
gen 4740
mp 4690 4691 4741
* 1 259
= 17 4743
imp 4744 89
imp 1496 4745
imp 4746 89
imp 4747 89
all 4748
= 169 2194
imp 4750 89
all 4751
imp 4752 89
imp 4753 1469
all 4754
all 4755
s 846
* 4757 5
s 4758
= 722 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 112
= 17 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
imp 4772 89
imp 4756 4773
imp 4774 89
imp 4775 89
imp 239 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 2142 2585
all 4785
all 4786
imp 4787 2178
imp 4788 89
imp 4789 89
imp 239 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
* 1 572
= 5 4799
imp 4800 89
imp 4798 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4784 4806
imp 850 2585
all 4808
all 4809
imp 4810 1202
imp 4811 89
imp 4812 89
imp 239 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
* 1 579
= 5 4822
imp 4823 89
imp 3500 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4821 4829
all 4830
spec 1258 127 1780
spec 4831 17 4832
spec 4807 5 4833
mp 4625 4834 1780
imp 2569 4745
imp 4836 89
imp 4837 89
all 4838
imp 4753 1305
all 4840
all 4841
= 619 4759
imp 4843 89
all 4844
imp 4845 89
+ 4764 127
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 89
imp 4842 4855
imp 4856 89
imp 4857 89
imp 239 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 169 2330
imp 4867 89
all 4868
imp 4869 89
imp 4870 1469
all 4871
all 4872
s 2105
* 4874 5
s 4875
= 722 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 112
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 89
imp 4873 4890
imp 4891 89
imp 4892 89
imp 239 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 2826 4801
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4901 4906
spec 4831 112 4832
spec 4907 5 4908
mp 4866 4909 1780
* 17 579
+ 4911 1
= 4912 112
imp 4913 89
all 4914
imp 4915 89
= 128 4911
imp 4917 89
all 4918
imp 4919 89
* 112 747
= 1445 4921
imp 4922 89
all 4923
imp 4924 89
+ 4921 1
= 4926 5
imp 4927 89
all 4928
imp 4929 89
imp 4930 3717
imp 4925 4931
= 2802 17
imp 4933 89
all 4934
imp 4935 89
= 2802 5
imp 4937 89
all 4938
imp 4939 89
imp 108 4940
imp 4936 4941
all 4942
spec 125 112 1780
spec 4943 1143 4944
spec 4932 17 4945
= 112 1143
spec 3999 1143 4000
mp 4947 4948 1780
mp 4920 4946 4949
+ 1143 1
= 4951 112
imp 4952 89
all 4953
imp 4954 89
= 4912 1143
imp 4956 89
all 4957
imp 4958 89
= 4926 4911
imp 4960 89
all 4961
imp 4962 89
= 4912 5
imp 4964 89
all 4965
imp 4966 89
imp 4967 4930
imp 4963 4968
* 127 780
+ 4970 1
= 4971 17
imp 4972 89
all 4973
imp 4974 89
= 4971 5
imp 4976 89
all 4977
imp 4978 89
imp 108 4979
imp 4975 4980
all 4981
spec 125 1143 1780
spec 4982 4743 4983
spec 4969 17 4984
= 1783 572
imp 4986 89
all 4987
imp 4988 89
= 4926 69
imp 4990 89
all 4991
imp 4992 89
imp 3430 4993
imp 117 4994
= 1445 112
imp 4996 89
all 4997
imp 4998 89
* 259 17
+ 5000 1
= 5001 148
imp 5002 89
all 5003
imp 5004 89
imp 108 5005
imp 4999 5006
all 5007
all 5008
spec 157 5 1780
spec 5009 1 5010
spec 155 572 5011
spec 4995 259 5012
= 619 2164
imp 5014 89
all 5015
imp 5016 89
+ 2169 127
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 4787 5026
imp 5027 89
imp 5028 89
imp 239 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 2278 2022
all 5038
all 5039
= 1501 2300
imp 5041 89
all 5042
imp 5043 89
+ 2305 259
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 5040 5053
imp 5054 89
imp 5055 89
imp 239 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 2826 121
imp 5064 5065
imp 2642 2086
all 5067
all 5068
= 619 2647
imp 5070 89
all 5071
imp 5072 89
+ 2652 127
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 5069 5082
imp 5083 89
imp 5084 89
imp 239 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 2881 108
imp 5093 5094
all 5095
spec 5096 5 1780
spec 5066 1 5097
mp 5037 5098 1780
mp 2569 5099 1780
mp 108 5013 5100
mp 4989 5101 1780
mp 4959 4985 5102
= 4743 17
= 1143 1
imp 5105 4967
spec 110 4743 1780
spec 5106 17 5107
refl 17
law 5109
subst 909 17 4743 1780 5110
mp 5104 5108 5111
mp 4955 5103 5112
mp 4916 4950 5113
intro 5114
mp 4744 1780 1780
intro 5116
intro 5117
mp 4836 1780 5118
intro 5119
dne 5120
mp 4744 5115 5121
intro 5122
mp 2569 1780 1780
intro 5124
intro 5125
mp 4836 1780 5126
intro 5127
dne 5128
mp 2569 5123 5129
intro 5130
mp 4837 5131 1780
mp 132 1780 5132
intro 5133
gen 5134
mp 4839 4910 5135
intro 5136
dne 5137
intro 5138
mp 4746 1780 5118
intro 5140
dne 5141
mp 4744 5139 5142
intro 5143
mp 1496 1780 1780
intro 5145
intro 5146
mp 4746 1780 5147
intro 5148
dne 5149
mp 1496 5144 5150
intro 5151
mp 4747 5152 1780
mp 117 1780 5153
intro 5154
gen 5155
mp 4749 4835 5156
intro 5157
dne 5158
intro 5159
intro 5160
gen 5161
gen 5162
intro 5163
gen 5164
mp 4658 4742 5165
intro 5166
gen 5167
gen 5168
mp 1660 4590 5169
intro 5170
* 17 259
+ 5172 1
= 5173 5
imp 5174 89
all 5175
imp 5176 89
= 169 5172
imp 5178 89
all 5179
imp 5180 89
* 112 572
= 722 5182
imp 5183 89
all 5184
imp 5185 89
+ 5182 1
= 5187 5
imp 5188 89
all 5189
imp 5190 89
= 722 5
imp 5192 89
all 5193
imp 5194 89
imp 5191 5195
imp 5186 5196
= 619 17
imp 5198 89
all 5199
imp 5200 89
imp 108 1530
imp 5201 5202
all 5203
spec 125 6 1780
spec 5204 1107 5205
spec 5197 1 5206
* 51 17
s 5208
+ 5209 1
= 5210 5172
imp 5211 89
all 5212
imp 5213 89
= 169 5209
imp 5215 89
all 5216
imp 5217 89
* 51 112
s 5219
= 722 5220
imp 5221 89
all 5222
imp 5223 89
+ 5220 1
= 5225 5
imp 5226 89
all 5227
imp 5228 89
imp 5229 5195
imp 5224 5230
spec 5204 226 5205
spec 5231 1107 5232
= 6 226
= 168 1
imp 5235 5195
spec 110 6 1780
spec 5236 226 5237
+ 51 5
= 1 5209
= 5209 1
+ 5 51
= 25 42
spec 15 5 1780
spec 5243 51 5244
+ 17 51
= 1 5246
= 5246 1
+ 5 0
s 5249
+ 17 0
s 5251
= 5252 193
add0 5
law 5254
refl 5250
law 5256
subst 5253 5249 5 5255 5257
addS 5 0
law 5259
subst 5248 5250 6 5258 5260
refl 5242
law 5262
subst 5247 5242 6 5261 5263
= 5209 193
spec 56 5 1780
refl 226
law 5267
subst 5265 225 5 5266 5268
subst 5241 6 5242 5264 5269
subst 5241 5242 5239 5245 5270
subst 5240 226 5239 5271 5268
subst 5235 5242 5239 5245 5264
subst 5235 5239 226 5272 5273
mp 5234 5238 5274
mp 5218 5233 5275
= 5001 5172
imp 5277 89
all 5278
imp 5279 89
= 5210 5000
imp 5281 89
all 5282
imp 5283 89
= 5225 2377
imp 5285 89
all 5286
imp 5287 89
+ 2377 1
= 5289 5
imp 5290 89
all 5291
imp 5292 89
imp 5293 5229
imp 5288 5294
* 51 127
s 5296
+ 5297 1
= 5298 17
imp 5299 89
all 5300
imp 5301 89
= 5298 5
imp 5303 89
all 5304
imp 5305 89
imp 108 5306
imp 5302 5307
all 5308
spec 125 226 1780
spec 5309 962 5310
spec 5295 1107 5311
= 25 17
imp 5313 89
all 5314
imp 5315 89
= 5225 3361
imp 5317 89
all 5318
imp 5319 89
imp 121 5320
imp 553 5321
imp 2812 5322
= 5210 3458
imp 5324 89
all 5325
imp 5326 89
imp 108 5327
imp 305 5328
imp 1792 5329
all 5330
= 5210 148
imp 5332 89
all 5333
imp 5334 89
imp 108 5335
imp 305 5336
imp 1071 5337
all 5338
all 5339
spec 1631 51 1780
spec 5340 127 5341
spec 5331 5 5342
spec 5323 5 5343
mp 1444 5344 1780
imp 2569 309
imp 2599 309
all 5347
spec 1426 127 1780
= 296 223
imp 5350 89
all 5351
imp 5352 89
imp 3123 309
imp 5353 5354
imp 108 309
imp 305 5356
all 5357
spec 125 51 1780
spec 5358 223 5359
spec 5355 127 5360
spec 102 51 1780
mp 5353 5361 5362
mp 1444 5363 1780
mp 1431 5349 5364
spec 5348 112 5365
spec 5346 5 5366
mp 1400 5367 1780
mp 305 5345 5368
spec 92 5 1780
mp 5316 5369 5370
mp 5284 5312 5371
= 962 1107
= 5000 1
imp 5374 5293
spec 110 962 1780
spec 5375 1107 5376
* 259 1
= 5378 4743
spec 66 127 1780
spec 5379 5 5380
mp 5373 5377 5381
mp 5280 5372 5382
mp 5214 5276 5383
mp 5181 5207 5384
* 127 579
s 5386
+ 5387 1
= 5388 4759
imp 5389 89
all 5390
imp 5391 89
+ 4764 5386
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
imp 4842 5401
imp 5402 89
imp 5403 89
imp 239 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
= 1501 127
imp 5413 89
all 5414
imp 5415 89
* 259 747
s 5417
+ 5418 1
= 5419 4876
imp 5420 89
all 5421
imp 5422 89
+ 4881 5417
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 4873 5432
imp 5433 89
imp 5434 89
imp 239 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 1496 5191
imp 5443 5444
imp 5416 5445
imp 2069 5446
= 3501 259
imp 5448 89
all 5449
imp 5450 89
= 169 2424
imp 5452 89
all 5453
imp 5454 89
imp 5455 2585
all 5456
all 5457
s 2194
* 5459 5
s 5460
= 619 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 127
= 17 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
imp 5458 5475
imp 5476 89
imp 5477 89
imp 239 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 4798 108
imp 5486 5487
imp 5451 5488
imp 1849 5489
all 5490
= 2106 112
imp 5492 89
all 5493
imp 5494 89
= 169 3162
imp 5496 89
all 5497
imp 5498 89
imp 5499 2022
all 5500
all 5501
s 2330
* 5503 5
s 5504
= 619 5505
imp 5506 89
all 5507
imp 5508 89
* 1 5505
+ 5510 127
= 17 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5509 5516
imp 5517 89
imp 5518 89
imp 5502 5519
imp 5520 89
imp 5521 89
imp 239 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 3500 108
imp 5530 5531
imp 5495 5532
imp 1870 5533
all 5534
all 5535
imp 2089 1389
imp 5537 89
imp 5538 89
imp 239 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 1217 2086
all 5548
all 5549
imp 5550 1236
imp 5551 89
imp 5552 89
imp 239 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 108
imp 5547 5562
imp 132 5563
imp 1906 5564
all 5565
all 5566
all 5567
spec 1439 127 1780
spec 5568 363 5569
spec 5536 17 5570
spec 5491 1107 5571
spec 5447 1 5572
mp 1431 5573 5364
mp 1025 5574 1780
s 4921
+ 5576 1
= 5577 4876
imp 5578 89
all 5579
imp 5580 89
+ 4881 4921
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 4873 5590
imp 5591 89
imp 5592 89
imp 239 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 2569 5601
* 112 780
s 5603
+ 5604 1
= 5605 859
imp 5606 89
all 5607
imp 5608 89
+ 864 5603
= 17 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 5617 89
imp 4810 5618
imp 5619 89
imp 5620 89
imp 239 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 2599 5629
all 5630
spec 887 127 1780
spec 5631 112 5632
spec 5602 5 5633
mp 1400 5634 1780
mp 5412 5575 5635
mp 1414 5636 1780
mp 5177 5385 5637
intro 5638
intro 5639
intro 5640
intro 5641
gen 5642
gen 5643
gen 5644
gen 5645
gen 5646
mp 1641 5171 5647
intro 5648
* 618 17
+ 5650 1
= 5651 148
imp 5652 89
all 5653
imp 5654 89
= 1621 5650
imp 5656 89
all 5657
imp 5658 89
* 620 112
= 1330 5660
imp 5661 89
all 5662
imp 5663 89
+ 5660 1
= 5665 5
imp 5666 89
all 5667
imp 5668 89
= 1330 5
imp 5670 89
all 5671
imp 5672 89
imp 5669 5673
imp 5664 5674
+ 1559 1
= 5676 17
imp 5677 89
all 5678
imp 5679 89
= 5676 5
imp 5681 89
all 5682
imp 5683 89
imp 108 5684
imp 5680 5685
all 5686
s 148
spec 125 5688 1780
spec 5687 1680 5689
spec 5675 70 5690
+ 146 51
+ 5692 1
= 5693 5650
imp 5694 89
all 5695
imp 5696 89
= 1621 5692
imp 5698 89
all 5699
imp 5700 89
+ 1328 51
= 1330 5702
imp 5703 89
all 5704
imp 5705 89
+ 5702 1
= 5707 5
imp 5708 89
all 5709
imp 5710 89
imp 5711 5673
imp 5706 5712
+ 148 51
spec 5687 5714 5689
spec 5713 1680 5715
= 5688 5714
= 1620 1
imp 5718 5673
spec 110 5688 1780
spec 5719 5714 5720
+ 51 1753
= 1 5692
= 5692 1
+ 1753 51
* 17 127
+ 5726 1
+ 1 5726
= 5727 5728
spec 15 1753 1780
spec 5729 51 5730
+ 1 51
= 5692 5732
* 127 1
* 1 127
= 5734 5735
spec 66 112 1780
spec 5736 5 5737
refl 5714
law 5739
subst 5733 148 1753 5738 5740
subst 5724 5725 5722 5731 5741
subst 5723 5714 5722 5742 5740
s 1753
+ 5726 51
= 1 5745
= 5745 1
+ 1753 0
s 5748
+ 5726 0
s 5750
= 5751 193
add0 1753
law 5753
refl 5749
law 5755
subst 5752 5748 1753 5754 5756
addS 1753 0
law 5758
subst 5747 5749 5744 5757 5759
refl 5725
law 5761
subst 5746 5725 5744 5760 5762
= 1620 193
refl 5688
law 5765
subst 5764 148 1753 5738 5766
subst 5718 5744 5725 5763 5767
subst 5718 5725 5722 5731 5768
subst 5718 5722 5714 5743 5769
mp 5717 5721 5770
mp 5701 5716 5771
+ 146 17
+ 5773 1
= 5774 5650
imp 5775 89
all 5776
imp 5777 89
= 5693 5773
imp 5779 89
all 5780
imp 5781 89
+ 1328 112
= 5707 5783
imp 5784 89
all 5785
imp 5786 89
+ 5783 1
= 5788 5
imp 5789 89
all 5790
imp 5791 89
imp 5792 5711
imp 5787 5793
+ 1558 51
+ 5795 1
= 5796 17
imp 5797 89
all 5798
imp 5799 89
= 5796 5
imp 5801 89
all 5802
imp 5803 89
imp 108 5804
imp 5800 5805
all 5806
+ 148 5
spec 125 5714 1780
spec 5807 5808 5809
spec 5794 1680 5810
= 147 146
imp 5812 89
all 5813
imp 5814 89
= 4291 1328
imp 5816 89
all 5817
imp 5818 89
+ 1328 5
= 5707 5820
imp 5821 89
all 5822
imp 5823 89
imp 309 5824
imp 5819 5825
+ 1558 1
= 5827 1558
imp 5828 89
all 5829
imp 5830 89
+ 1558 17
+ 5832 1
+ 1558 5
= 5833 5834
imp 5835 89
all 5836
imp 5837 89
imp 108 5838
imp 5831 5839
all 5840
* 579 259
+ 5842 1
= 5843 112
imp 5844 89
all 5845
imp 5846 89
+ 5842 17
+ 5848 1
= 5849 135
imp 5850 89
all 5851
imp 5852 89
imp 108 5853
imp 5847 5854
all 5855
all 5856
spec 144 148 1780
spec 5857 148 5858
spec 5841 51 5859
spec 5826 5 5860
spec 92 148 1780
mp 5815 5861 5862
mp 305 5863 1780
mp 5782 5811 5864
= 5808 1680
= 5773 1
imp 5867 5792
spec 110 5808 1780
spec 5868 1680 5869
+ 5 1753
= 1 5650
= 5650 1
+ 51 112
* 5874 5
+ 51 127
* 5876 17
= 5877 1
+ 225 148
+ 5208 146
= 5880 1
+ 5 148
+ 17 146
= 5883 25
refl 5882
law 5885
subst 5884 148 1753 5738 5886
+ 1 146
= 5880 5888
refl 5879
law 5890
subst 5889 225 5 5266 5891
subst 5881 5882 5871 5887 5892
* 5876 1
+ 55 5734
= 5894 5895
* 5239 1
+ 55 59
= 5897 5898
all 5899
spec 80 51 1780
spec 5900 112 5901
spec 5896 5 5902
subst 5878 5879 5871 5893 5903
* 1 17
= 5650 5905
= 618 1
+ 112 51
+ 1 127
= 128 5909
spec 15 112 1780
spec 5910 51 5911
+ 127 51
= 1 5913
= 5913 1
+ 112 0
s 5916
+ 127 0
s 5918
= 5919 193
add0 112
law 5921
refl 5917
law 5923
subst 5920 5916 112 5922 5924
addS 112 0
law 5926
subst 5915 5917 363 5925 5927
refl 5908
law 5929
subst 5914 5908 363 5928 5930
subst 5907 5908 5874 5912 5931
refl 1680
law 5933
subst 5906 363 5874 5932 5934
subst 5873 5875 5871 5904 5935
subst 5872 1680 5871 5936 5934
+ 1753 5
spec 5729 5 5730
= 5773 42
refl 5808
law 5941
subst 5940 148 1753 5738 5942
subst 5867 5938 5871 5939 5943
subst 5867 5871 1680 5937 5944
mp 5866 5870 5945
mp 5778 5865 5946
mp 5697 5772 5947
mp 5659 5691 5948
= 5665 962
imp 5950 89
all 5951
imp 5952 89
imp 121 5953
imp 5416 5954
* 846 17
+ 5956 1
* 259 5
= 5957 5958
imp 5959 89
all 5960
imp 5961 89
imp 108 5962
imp 5451 5963
all 5964
* 2105 17
+ 5966 1
= 5967 148
imp 5968 89
all 5969
imp 5970 89
imp 108 5971
imp 5495 5972
all 5973
all 5974
spec 157 363 1780
spec 5975 17 5976
spec 5965 5 5977
spec 5955 1 5978
mp 1025 5979 1780
mp 108 5980 1780
mp 5655 5949 5981
intro 5982
intro 5983
intro 5984
gen 5985
gen 5986
gen 5987
gen 5988
mp 1632 5649 5989
intro 5990
imp 1449 89
imp 2806 1451
imp 1781 1451
= 3501 815
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 1999 5999
imp 6000 89
imp 6001 89
imp 4798 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 1431 6007
imp 2812 6008
imp 6009 89
imp 5994 6010
imp 6011 89
imp 6012 89
imp 5993 6013
imp 6014 89
= 113 127
imp 6016 89
all 6017
imp 6018 89
imp 3062 1500
imp 6019 6020
imp 6015 6021
imp 1431 6022
imp 2812 6023
imp 1787 1781
imp 1778 1781
imp 5040 2314
imp 6027 89
imp 6028 89
imp 239 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
= 2106 1077
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 2104 6042
imp 6043 89
imp 6044 89
imp 6037 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 2069 6050
imp 1792 6051
imp 6052 89
imp 6026 6053
imp 6054 89
imp 6055 89
imp 6025 6056
imp 6057 89
imp 2599 1999
imp 2371 6059
imp 6058 6060
imp 2069 6061
imp 1792 6062
all 6063
imp 1844 908
= 2195 1290
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 2193 6070
imp 6071 89
imp 6072 89
imp 2100 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 1849 6078
imp 2065 6079
imp 6080 89
imp 6065 6081
imp 6082 89
imp 6083 89
imp 2060 6084
imp 6085 89
imp 2946 2104
imp 439 6087
imp 6086 6088
imp 1849 6089
imp 2065 6090
all 6091
all 6092
imp 2131 3006
all 6094
all 6095
all 6096
spec 1602 127 1780
spec 6097 112 6098
spec 6093 17 6099
spec 6064 5 6100
spec 6024 1 6101
imp 4940 89
imp 6103 4290
spec 221 127 1780
spec 6104 51 6105
mp 5992 6106 1780
mp 1444 6102 6107
mp 424 6108 1780
mp 1522 6109 1780
mp 439 6110 1780
mp 1319 6111 1780
mp 428 1780 6112
intro 6113
imp 243 1469
all 6115
all 6116
imp 6117 1174
imp 6118 89
imp 6119 89
imp 239 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 1186
spec 1188 127 1780
spec 6129 1 6130
imp 571 1469
all 6132
all 6133
= 619 1681
imp 6135 89
all 6136
imp 6137 89
+ 1686 127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 6146 89
imp 6134 6147
imp 6148 89
imp 6149 89
imp 239 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
= 25 0
imp 6159 89
all 6160
imp 6161 89
spec 1608 5 1780
imp 1781 191
imp 2599 6002
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 1431 6169
imp 2812 6170
imp 6171 89
imp 6164 6172
imp 6173 89
imp 6174 89
imp 3621 6175
imp 6176 89
imp 6177 191
imp 2806 6178
imp 1787 191
= 722 1077
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 344 6185
imp 6186 89
imp 6187 89
imp 2946 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 305 6193
imp 1792 6194
imp 6195 89
imp 1011 6196
imp 6197 89
imp 6198 89
imp 6180 6199
imp 6200 89
imp 6201 191
imp 1787 6202
all 6203
spec 1613 127 1780
spec 6204 112 6205
spec 6179 17 6206
mp 1449 6207 1780
mp 1522 6208 1780
subst 121 17 0 6209 1780
mp 6162 6163 6210
subst 6158 5 0 6211 1780
mp 4708 6131 6212
subst 3439 1 51 6213 3572
subst 1500 51 1 6214 1780
mp 428 1780 6215
intro 6216
mp 5992 6114 6217
intro 6218
dne 6219
intro 6220
intro 6221
intro 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
gen 6228
mp 1619 5991 6229
intro 6230
mp 1076 1780 1780
intro 6232
intro 6233
mp 1127 1780 6234
intro 6235
dne 6236
mp 1075 6237 1780
intro 6238
intro 6239
gen 6240
gen 6241
gen 6242
mp 1614 6231 6243
intro 6244
spec 214 1 1780
spec 213 0 6246
mp 1607 6247 1780
spec 97 1 1780
mp 97 6248 6249
intro 6250
gen 6251
mp 1609 6245 6252
intro 6253
imp 6177 6169
imp 1431 6255
imp 2812 6256
imp 6201 6193
imp 305 6258
imp 1792 6259
all 6260
spec 1133 127 1780
spec 6261 112 6262
spec 6257 17 6263
mp 1444 6264 1780
mp 424 6265 1780
mp 1522 6266 1780
imp 108 692
imp 1833 6268
all 6269
spec 125 5 1780
spec 6270 1 6271
spec 123 127 6272
imp 3051 1272
imp 6274 89
imp 6275 89
imp 239 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
= 128 259
imp 6285 89
all 6286
imp 6287 89
imp 1370 2585
all 6289
all 6290
= 1501 1375
imp 6292 89
all 6293
imp 6294 89
+ 1380 259
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 6291 6304
imp 6305 89
imp 6306 89
imp 239 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 4798 121
imp 6315 6316
imp 6288 6317
imp 1849 6318
= 1445 572
imp 6320 89
all 6321
imp 6322 89
imp 2142 2022
all 6324
all 6325
imp 6326 5026
imp 6327 89
imp 6328 89
imp 239 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6037 108
imp 6337 6338
imp 6323 6339
imp 1870 6340
all 6341
= 2802 112
imp 6343 89
all 6344
imp 6345 89
imp 2278 2086
all 6347
all 6348
= 619 2300
imp 6350 89
all 6351
imp 6352 89
+ 2305 127
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 6349 6362
imp 6363 89
imp 6364 89
imp 239 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 5562
imp 6346 6374
imp 1906 6375
all 6376
all 6377
= 296 1453
imp 6379 89
all 6380
imp 6381 89
imp 2956 1389
imp 6383 89
imp 6384 89
imp 239 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 3763 1236
imp 6394 89
imp 6395 89
imp 239 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 108
imp 6393 6405
imp 132 6406
imp 6382 6407
all 6408
all 6409
all 6410
spec 1439 259 1780
spec 6411 17 6412
spec 6378 112 6413
spec 6342 5 6414
spec 6319 1 6415
spec 5355 259 5360
mp 5353 6417 5362
mp 2812 6418 1780
mp 2069 6416 6419
mp 6019 6420 1780
mp 6284 6421 1780
mp 1496 6422 1780
mp 108 6273 6423
mp 1500 6424 1780
intro 6425
mp 1505 1780 1780
intro 6427
intro 6428
mp 1507 1780 6429
intro 6430
dne 6431
mp 1505 6426 6432
intro 6433
mp 1500 1780 1780
intro 6435
intro 6436
mp 1507 1780 6437
intro 6438
dne 6439
mp 1500 6434 6440
intro 6441
mp 1508 1780 1780
intro 6443
intro 6444
mp 1510 1780 6445
intro 6446
dne 6447
mp 1508 6442 6448
intro 6449
mp 1510 1780 5147
intro 6451
dne 6452
mp 1496 6450 6453
intro 6454
mp 1511 6455 1780
mp 2371 1780 6456
intro 6457
gen 6458
mp 1513 6267 6459
intro 6460
dne 6461
intro 6462
intro 6463
intro 6464
intro 6465
intro 6466
gen 6467
gen 6468
gen 6469
gen 6470
gen 6471
mp 1603 6254 6472
intro 6473
* 747 846
= 169 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 1305
all 6480
all 6481
* 572 618
s 6483
* 6484 5
s 6485
= 722 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 112
= 17 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
imp 6499 89
imp 6482 6500
imp 6501 89
imp 6502 89
imp 239 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 1213 6511
all 6512
imp 1588 6513
all 6514
* 579 0
= 169 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 1092
all 6521
all 6522
* 259 0
s 6524
* 6525 5
s 6526
= 722 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 112
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
imp 6540 89
imp 6523 6541
imp 6542 89
imp 6543 89
imp 239 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 1185 6552
all 6553
ind 1588
* 747 0
= 169 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 1305
all 6561
all 6562
* 572 0
s 6564
* 6565 5
s 6566
= 722 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 112
= 17 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
imp 6580 89
imp 6563 6581
imp 6582 89
imp 6583 89
imp 239 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 4686 1186
spec 1188 5 1780
spec 6593 1 6594
mp 1185 6595 1780
subst 3439 1 51 6596 3572
imp 571 1305
all 6598
all 6599
imp 6600 1695
imp 6601 89
imp 6602 89
imp 239 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
* 112 0
= 1 6612
mul0 17
law 6614
refl 4112
law 6616
subst 6613 4112 0 6615 6617
spec 294 112 1780
subst 6611 0 4112 6618 6619
subst 6592 51 1 6597 6620
intro 6621
gen 6622
mp 6554 6555 6623
= 5 5735
imp 6625 89
imp 1808 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 4652 6631
imp 850 1305
all 6633
all 6634
imp 6635 1202
imp 6636 89
imp 6637 89
imp 239 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
= 5 4743
imp 6647 89
imp 3062 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6646 6653
all 6654
spec 1258 17 1780
spec 6655 5 6656
spec 6632 1 6657
mp 1213 6658 1780
* 780 2105
= 169 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 1469
all 6665
all 6666
* 579 620
s 6668
* 6669 5
s 6670
= 619 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 127
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 89
imp 6667 6685
imp 6686 89
imp 6687 89
imp 239 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
* 1453 2194
= 169 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 2585
all 6702
all 6703
s 6475
* 6705 5
s 6706
= 722 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 112
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6720 89
imp 6704 6721
imp 6722 89
imp 6723 89
imp 239 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
subst 929 5 1248 1780 4714
imp 571 2585
all 6734
all 6735
= 5388 1681
imp 6737 89
all 6738
imp 6739 89
+ 1686 5386
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 6736 6749
imp 6750 89
imp 6751 89
imp 239 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
+ 146 127
* 127 168
+ 1328 259
= 6763 1
+ 5726 127
* 259 363
= 1 6766
= 6766 1
+ 51 17
* 127 6769
* 259 5874
= 6771 1
+ 127 5726
+ 1 259
= 1445 6774
spec 15 127 1780
spec 6775 5726 6776
* 127 51
+ 6778 146
* 259 51
+ 6780 1328
= 6781 1
+ 127 146
+ 259 1328
= 6784 1445
spec 5379 17 5380
refl 6783
law 6787
subst 6785 146 5726 6786 6788
+ 1 1328
= 6781 6790
spec 53 127 1780
refl 6779
law 6793
subst 6791 6778 127 6792 6794
subst 6782 6783 6773 6789 6795
* 259 296
+ 6780 5378
= 6797 6798
* 572 8
* 572 1
+ 3361 6801
= 6800 6802
all 6803
spec 74 127 1780
spec 6804 51 6805
spec 6799 17 6806
subst 6772 6779 6773 6796 6807
subst 6772 6773 6765 6777 6808
= 6766 5378
= 363 1
+ 1 112
= 113 6812
spec 15 17 1780
spec 6813 51 6814
= 1 5908
= 5908 1
= 5917 193
add0 17
law 6819
refl 5252
law 6821
subst 6818 5251 17 6820 6822
addS 17 0
law 6824
subst 6817 5252 168 6823 6825
refl 5246
law 6827
subst 6816 5246 168 6826 6828
subst 6811 5246 6769 6815 6829
refl 6762
law 6831
subst 6810 168 6769 6830 6832
subst 6768 6770 6765 6809 6833
subst 6767 6762 6765 6834 6832
= 6763 6774
refl 6761
law 6837
subst 6836 146 5726 6786 6838
subst 6764 6765 6762 6835 6839
= 3501 2164
imp 6841 89
all 6842
imp 6843 89
+ 2169 572
= 17 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6844 6850
imp 6851 89
imp 6852 89
imp 2558 6853
imp 6854 89
imp 6855 89
imp 239 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
* 1453 747
+ 6865 1453
= 169 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 2585
all 6871
all 6872
s 952
+ 6874 1
+ 1550 747
s 6876
* 6877 5
s 6878
= 6875 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 952
= 17 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
imp 6892 89
imp 6873 6893
imp 6894 89
imp 6895 89
imp 239 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 2826 6904
* 2000 780
+ 6906 572
= 169 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 2022
all 6912
all 6913
* 780 579
+ 6915 127
s 6916
* 6917 5
s 6918
= 1330 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 1328
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 89
imp 6914 6933
imp 6934 89
imp 6935 89
imp 239 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 2946 6944
all 6945
= 169 6915
imp 6947 89
all 6948
imp 6949 89
imp 6950 1469
all 6951
all 6952
s 5842
* 6954 5
s 6955
= 722 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 112
= 17 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
imp 6969 89
imp 6953 6970
imp 6971 89
imp 6972 89
imp 239 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
= 169 6865
imp 6982 89
all 6983
imp 6984 89
imp 6985 2585
all 6986
all 6987
s 1550
* 6989 5
s 6990
= 722 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 112
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
imp 7004 89
imp 6988 7005
imp 7006 89
imp 7007 89
imp 239 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
* 2006 1453
+ 7017 572
= 169 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 2086
all 7023
all 7024
+ 6865 127
s 7026
* 7027 5
s 7028
= 1330 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 1328
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
imp 7042 89
imp 7025 7043
imp 7044 89
imp 7045 89
imp 239 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 3002 7054
all 7055
all 7056
imp 7016 7057
imp 1324 2159
all 7059
all 7060
imp 7061 1348
imp 7062 89
imp 7063 89
imp 239 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 2367 7072
all 7073
all 7074
imp 2946 7075
all 7076
spec 1365 259 1780
spec 7077 146 7078
spec 7058 1 7079
imp 1808 7016
spec 7081 1 1780
mp 1247 7082 1780
mp 6981 7080 7083
spec 6946 127 7084
spec 6905 112 7085
mp 6864 7086 1780
subst 6760 6761 6762 6840 7087
subst 6732 1248 5 6733 7088
intro 7089
mp 1249 1780 1780
intro 7091
intro 7092
mp 1251 1780 7093
intro 7094
dne 7095
mp 1249 7090 7096
intro 7097
mp 1247 1780 1780
intro 7099
intro 7100
mp 1251 1780 7101
intro 7102
dne 7103
mp 1247 7098 7104
intro 7105
mp 1252 7106 1780
mp 6696 1780 7107
intro 7108
gen 7109
mp 1254 6659 7110
intro 7111
dne 7112
intro 7113
gen 7114
intro 7115
gen 7116
mp 6515 6624 7117
intro 7118
gen 7119
gen 7120
gen 7121
mp 1593 6474 7122
intro 7123
imp 1526 89
imp 1530 89
imp 7126 428
spec 1066 17 1780
spec 7127 5 7128
= 619 127
imp 7130 89
all 7131
imp 7132 89
spec 181 112 1780
= 1501 17
imp 7135 89
all 7136
imp 7137 89
= 1501 5
imp 7139 89
all 7140
imp 7141 89
imp 108 7142
imp 7138 7143
= 3501 17
imp 7145 89
all 7146
imp 7147 89
= 3501 5
imp 7149 89
all 7150
imp 7151 89
imp 108 7152
imp 7148 7153
all 7154
spec 125 363 1780
spec 7155 1 7156
spec 7144 112 7157
imp 3062 7142
imp 1025 7159
imp 6015 7160
imp 1431 7161
imp 2812 7162
imp 2599 7152
imp 7138 7164
imp 6058 7165
imp 2069 7166
imp 1792 7167
all 7168
= 2106 5
imp 7170 89
all 7171
imp 7172 89
imp 2946 7173
imp 1526 7174
imp 6086 7175
imp 1849 7176
imp 2065 7177
all 7178
all 7179
imp 3002 1530
imp 1526 7181
imp 2988 7182
imp 424 7183
imp 2131 7184
all 7185
all 7186
all 7187
spec 1539 127 1780
spec 7188 112 7189
spec 7180 17 7190
spec 7169 5 7191
spec 7163 1 7192
mp 1444 7193 1780
spec 5358 1 5359
spec 5357 112 7195
imp 3062 309
spec 5348 5 5365
spec 7197 1 7198
mp 1319 7199 1780
mp 309 7196 7200
mp 428 7201 1780
mp 424 7194 7202
mp 1522 7203 1780
mp 1526 7204 1780
mp 1319 7205 1780
mp 1530 7158 7206
mp 428 7207 1780
mp 7133 7134 7208
intro 7209
mp 7125 7129 7210
intro 7211
intro 7212
intro 7213
intro 7214
gen 7215
gen 7216
gen 7217
gen 7218
gen 7219
mp 1549 7124 7220
intro 7221
= 4951 17
imp 7223 89
all 7224
imp 7225 89
= 3501 4911
imp 7227 89
all 7228
imp 7229 89
imp 4967 7152
imp 7230 7231
= 2106 17
imp 7233 89
all 7234
imp 7235 89
imp 108 7173
imp 7236 7237
all 7238
spec 125 618 1780
spec 7239 4743 7240
spec 7232 5 7241
mp 1505 7242 1780
= 5577 4759
imp 7244 89
all 7245
imp 7246 89
+ 4764 4921
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 4756 7256
imp 7257 89
imp 7258 89
imp 239 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 4870 2585
all 7268
all 7269
s 4970
+ 7271 1
= 7272 4876
imp 7273 89
all 7274
imp 7275 89
+ 4881 4970
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
imp 7284 89
imp 7270 7285
imp 7286 89
imp 7287 89
imp 239 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 6291 1485
imp 7297 89
imp 7298 89
imp 239 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 4967
imp 7296 7308
imp 5416 7309
imp 1849 7310
imp 5455 2022
all 7312
all 7313
imp 7314 5475
imp 7315 89
imp 7316 89
imp 239 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 6326 2178
imp 7326 89
imp 7327 89
imp 239 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 108
imp 7325 7337
imp 5451 7338
imp 1870 7339
all 7340
imp 5499 2086
all 7342
all 7343
imp 7344 5519
imp 7345 89
imp 7346 89
imp 239 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 5562
imp 5495 7356
imp 1906 7357
all 7358
all 7359
spec 6411 363 6412
spec 7360 17 7361
spec 7341 4743 7362
spec 7311 5 7363
mp 2069 7364 6419
mp 1025 7365 1780
= 5605 4876
imp 7367 89
all 7368
imp 7369 89
+ 4881 5603
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
imp 7378 89
imp 7270 7379
imp 7380 89
imp 7381 89
imp 239 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 4798 7390
imp 850 2022
all 7392
all 7393
* 112 1453
s 7395
+ 7396 1
= 7397 859
imp 7398 89
all 7399
imp 7400 89
+ 864 7395
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 7394 7410
imp 7411 89
imp 7412 89
imp 239 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 2946 7421
all 7422
spec 887 259 1780
spec 7423 112 7424
spec 7391 1 7425
mp 1496 7426 1780
mp 7267 7366 7427
mp 6284 7428 1780
mp 7226 7243 7429
intro 7430
mp 1505 7431 6432
intro 7432
mp 1500 7433 6440
intro 7434
mp 1508 7435 6448
intro 7436
mp 1496 7437 6453
intro 7438
mp 1511 7439 1780
mp 7138 1780 7440
intro 7441
gen 7442
mp 1513 6267 7443
intro 7444
dne 7445
intro 7446
intro 7447
intro 7448
intro 7449
intro 7450
gen 7451
gen 7452
gen 7453
gen 7454
gen 7455
mp 1540 7222 7456
intro 7457
= 318 5
imp 7459 89
all 7460
imp 7461 89
imp 192 121
imp 7462 7463
spec 1141 5 1780
spec 7464 1 7465
= 1445 127
imp 7467 89
all 7468
imp 7469 89
= 1501 2164
imp 7471 89
all 7472
imp 7473 89
+ 2169 259
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 89
imp 2558 7483
imp 7484 89
imp 7485 89
imp 239 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 1496 7462
imp 7494 7495
imp 7470 7496
= 2802 259
imp 7498 89
all 7499
imp 7500 89
imp 2815 6362
imp 7502 89
imp 7503 89
imp 239 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 4798 1138
imp 7512 7513
imp 7501 7514
all 7515
= 1783 112
imp 7517 89
all 7518
imp 7519 89
imp 2645 5082
imp 7521 89
imp 7522 89
imp 239 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 3500 1138
imp 7531 7532
imp 7520 7533
all 7534
all 7535
imp 5561 1138
imp 5547 7537
imp 132 7538
all 7539
all 7540
all 7541
spec 1421 127 1780
spec 7542 112 7543
spec 7536 17 7544
spec 7516 5 7545
spec 7497 1 7546
mp 132 7547 1780
mp 1400 7548 1780
mp 1414 7549 1780
mp 1138 7466 7550
imp 309 1975
spec 189 0 1780
spec 7552 1 7553
imp 1496 309
mp 1431 5349 1780
spec 5348 17 7556
spec 7555 1 7557
mp 1414 7558 1780
mp 309 7554 7559
subst 3439 1 0 1780 3572
mp 1974 7560 7561
intro 7562
mp 192 7551 7563
intro 7564
intro 7565
intro 7566
intro 7567
gen 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 1440 7458 7573
intro 7574
imp 1213 309
all 7576
imp 1424 7577
all 7578
imp 1185 309
all 7580
ind 1424
spec 92 51 1780
subst 309 51 1 6597 7583
intro 7584
gen 7585
mp 7581 7582 7586
subst 929 5 1248 7096 4714
spec 316 1 1780
spec 315 112 7589
imp 1808 309
spec 7591 1 1780
mp 1247 7592 7104
mp 309 7590 7593
mp 424 7594 1780
subst 309 1248 5 7588 7595
mp 305 1780 7596
intro 7597
gen 7598
mp 1254 6659 7599
intro 7600
dne 7601
intro 7602
gen 7603
intro 7604
gen 7605
mp 7579 7587 7606
intro 7607
gen 7608
mp 1427 7575 7609
intro 7610
imp 2599 89
all 7612
imp 2946 89
all 7614
imp 7615 89
spec 892 259 1780
spec 7616 1 7617
= 5734 112
imp 7619 89
all 7620
imp 7621 89
= 5378 5
imp 7623 89
all 7624
imp 7625 89
imp 4787 7483
imp 7627 89
imp 7628 89
imp 239 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
s 2377
+ 7638 1
= 7639 2164
imp 7640 89
all 7641
imp 7642 89
+ 2169 2377
= 17 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7643 7649
imp 7650 89
imp 7651 89
imp 4787 7652
imp 7653 89
imp 7654 89
imp 239 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
s 1834
+ 7664 1
= 7665 2300
imp 7666 89
all 7667
imp 7668 89
+ 2305 1834
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
imp 7677 89
imp 5040 7678
imp 7679 89
imp 7680 89
imp 239 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
= 962 1
imp 6037 7690
imp 7689 7691
imp 5069 2870
imp 7693 89
imp 7694 89
imp 239 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 104
imp 5093 7704
all 7705
imp 6404 104
imp 3774 7707
all 7708
all 7709
spec 1288 572 1780
spec 7710 127 7711
spec 7706 318 7712
spec 7692 17 7713
= 7665 1681
imp 7715 89
all 7716
imp 7717 89
+ 1686 1834
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 89
imp 4045 7727
imp 7728 89
imp 7729 89
imp 239 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
+ 2000 579
= 169 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 2022
all 7744
all 7745
* 579 112
s 7747
+ 7748 1
+ 780 259
s 7750
* 7751 5
s 7752
= 7749 7753
imp 7754 89
all 7755
imp 7756 89
* 1 7753
+ 7758 7747
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
imp 7766 89
imp 7746 7767
imp 7768 89
imp 7769 89
imp 239 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 3500 7778
+ 2006 572
= 169 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 2086
all 7785
all 7786
s 1877
+ 7788 1
+ 1453 127
s 7790
* 7791 5
s 7792
= 7789 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 1877
= 17 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
imp 7806 89
imp 7787 7807
imp 7808 89
imp 7809 89
imp 239 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 3002 7818
all 7819
+ 2070 572
= 169 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 2159
all 7826
all 7827
+ 2000 127
s 7829
* 7830 5
s 7831
= 1330 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 1328
= 17 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
imp 7845 89
imp 7828 7846
imp 7847 89
imp 7848 89
imp 239 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 2367 7857
all 7858
all 7859
imp 2881 7860
imp 1324 2295
all 7862
all 7863
imp 7864 1348
imp 7865 89
imp 7866 89
imp 239 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 2460 7875
all 7876
all 7877
imp 3002 7878
all 7879
spec 1365 572 1780
spec 7880 259 7881
spec 7861 112 7882
mp 3699 7883 1780
spec 7820 5 7884
spec 7779 1 7885
mp 2599 7886 1780
subst 7738 535 127 1780 7887
mp 7663 7714 7888
mp 7637 7889 1780
= 318 318
= 5734 962
imp 7892 89
spec 7893 1 1780
refl 318
law 7895
mp 7891 7894 7896
intro 7897
subst 7626 318 17 7890 7898
mp 7622 1780 7899
intro 7900
gen 7901
mp 7613 7618 7902
intro 7903
dne 7904
mp 322 1780 7905
intro 7906
gen 7907
mp 131 1780 7908
intro 7909
dne 7910
intro 7911
intro 7912
intro 7913
gen 7914
gen 7915
gen 7916
gen 7917
gen 7918
mp 1422 7611 7919
intro 7920
+ 747 846
= 169 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 1305
all 7927
all 7928
+ 572 618
s 7930
* 7931 5
s 7932
= 1330 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 1328
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
imp 7946 89
imp 7929 7947
imp 7948 89
imp 7949 89
imp 239 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 6646 7958
all 7959
imp 1361 7960
all 7961
+ 579 0
= 169 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 1092
all 7968
all 7969
+ 259 0
s 7971
* 7972 5
s 7973
= 6875 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 952
= 17 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
imp 7987 89
imp 7970 7988
imp 7989 89
imp 7990 89
imp 239 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 4727 7999
all 8000
ind 1361
+ 747 0
= 169 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 1305
all 8008
all 8009
+ 572 0
s 8011
* 8012 5
s 8013
= 722 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 112
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
imp 8027 89
imp 8010 8028
imp 8029 89
imp 8030 89
imp 239 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
= 1 69
= 70 17
spec 4709 1 4710
mp 4727 8042 1780
subst 3439 1 51 8043 3572
spec 53 5 1780
subst 8041 51 1 8044 8045
refl 59
law 8047
subst 8040 59 5 8046 8048
= 1501 1681
imp 8050 89
all 8051
imp 8052 89
+ 1686 259
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 89
imp 6600 8062
imp 8063 89
imp 8064 89
imp 239 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
= 1 5916
refl 5251
law 8075
subst 8074 5251 17 6820 8076
subst 8073 17 5251 8077 1780
subst 8039 5 59 8049 8078
intro 8079
gen 8080
mp 8001 8002 8081
imp 4594 1469
all 8083
all 8084
imp 8085 4641
imp 8086 89
imp 8087 89
imp 239 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 7307 4801
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8096 8101
spec 4831 5 4832
spec 8102 1 8103
mp 6646 8104 1780
+ 780 2105
= 169 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 1469
all 8111
all 8112
+ 579 620
s 8114
* 8115 5
s 8116
= 5676 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 1558
= 17 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
imp 8130 89
imp 8113 8131
imp 8132 89
imp 8133 89
imp 239 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
+ 1453 2194
= 169 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 2585
all 8148
all 8149
s 7922
* 8151 5
s 8152
= 722 8153
imp 8154 89
all 8155
imp 8156 89
* 1 8153
+ 8158 112
= 17 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
imp 8166 89
imp 8150 8167
imp 8168 89
imp 8169 89
imp 239 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
* 318 259
* 962 572
= 8180 1
* 112 4743
* 127 1143
= 8183 5734
subst 929 5 4743 1780 4714
refl 8182
law 8186
subst 8184 4743 5 8185 8187
* 1 854
= 1 8183
= 8183 1
* 1248 259
* 1107 1
* 5 5734
= 8193 8194
spec 86 1 1780
spec 85 112 8196
spec 8195 259 8197
= 8180 4799
spec 5736 1 5737
refl 8179
law 8201
subst 8199 318 1248 8200 8202
= 1 8180
* 962 1
* 127 59
= 8205 8206
* 5958 1
* 259 59
= 8208 8209
all 8210
spec 86 112 1780
spec 8211 1 8212
spec 8207 259 8213
subst 8204 8179 8182 8214 8202
subst 8191 8179 8192 8203 8215
subst 8191 8192 8189 8198 8216
subst 8190 8182 8189 8217 8187
subst 8181 8192 8189 8198 8203
subst 8181 8189 8182 8218 8219
subst 8181 8182 148 8188 8220
* 1834 780
s 8222
+ 8223 1
= 8224 1681
imp 8225 89
all 8226
imp 8227 89
+ 1686 8222
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 6736 8237
imp 8238 89
imp 8239 89
imp 239 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
+ 127 168
+ 259 112
s 8250
= 8251 1
+ 17 127
+ 51 8253
+ 259 363
= 1 8255
= 8255 1
+ 127 6769
+ 259 5874
= 8259 1
+ 51 133
+ 51 8250
= 8262 296
spec 6775 17 6776
refl 8261
law 8265
subst 8263 133 8253 8264 8266
+ 259 296
+ 51 1445
= 8268 8269
+ 572 8
+ 5 2802
= 8271 8272
all 8273
spec 34 127 1780
spec 8274 51 8275
spec 8270 17 8276
subst 8260 8261 8254 8267 8277
= 8255 1445
refl 8249
law 8280
subst 8279 168 6769 6830 8281
subst 8257 8258 8254 8278 8282
subst 8256 8249 8254 8283 8281
+ 8253 51
+ 112 259
+ 8286 51
= 8287 1
+ 17 5876
+ 112 296
+ 51 113
= 8290 8291
+ 127 8
+ 5 128
= 8293 8294
all 8295
spec 34 17 1780
spec 8296 51 8297
spec 8292 127 8298
+ 17 5913
+ 259 51
+ 112 8301
= 8302 113
spec 6775 51 6776
refl 8300
law 8305
subst 8303 5913 5876 8304 8306
+ 8286 1
+ 112 1445
= 8308 8309
+ 127 5
+ 8311 1
= 8312 8293
all 8313
spec 23 17 1780
spec 8314 127 8315
spec 8310 51 8316
subst 8288 8300 8289 8307 8317
subst 8288 8289 8254 8299 8318
s 8253
= 1 8287
+ 8253 0
s 8322
+ 8286 0
s 8324
= 8325 193
add0 8253
law 8327
refl 8323
law 8329
subst 8326 8322 8253 8328 8330
addS 8253 0
law 8332
subst 8288 8323 8320 8331 8333
refl 8285
law 8335
subst 8321 8285 8320 8334 8336
= 8251 193
refl 1026
law 8339
subst 8338 133 8253 8264 8340
subst 8252 8320 8285 8337 8341
subst 8252 8285 8254 8319 8342
subst 8252 8254 8249 8284 8343
+ 780 579
= 169 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 1469
all 8350
all 8351
+ 579 259
s 8353
* 8354 5
s 8355
= 7639 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 2377
= 17 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
imp 8369 89
imp 8352 8370
imp 8371 89
imp 8372 89
imp 239 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
+ 1453 747
= 169 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 2585
all 8387
all 8388
s 1320
* 8390 5
s 8391
= 722 8392
imp 8393 89
all 8394
imp 8395 89
* 1 8392
+ 8397 112
= 17 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8396 8403
imp 8404 89
imp 8405 89
imp 8389 8406
imp 8407 89
imp 8408 89
imp 239 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
s 8382
= 169 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 2585
all 8423
all 8424
s 8390
* 8426 5
s 8427
= 5605 8428
imp 8429 89
all 8430
imp 8431 89
* 1 8428
+ 8433 5603
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8432 8439
imp 8440 89
imp 8441 89
imp 8425 8442
imp 8443 89
imp 8444 89
imp 239 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8417 8453
spec 7423 133 7424
spec 8454 318 8455
= 7749 8392
imp 8457 89
all 8458
imp 8459 89
+ 8397 7747
= 17 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8460 8466
imp 8467 89
imp 8468 89
imp 8389 8469
imp 8470 89
imp 8471 89
imp 239 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 7307 8480
spec 8481 1 1780
mp 3062 8482 1780
mp 8381 8456 8483
subst 8248 1026 8249 8344 8484
subst 8178 8179 148 8221 8485
intro 8486
mp 6647 1780 1780
intro 8488
intro 8489
mp 6649 1780 8490
intro 8491
dne 8492
mp 6647 8487 8493
intro 8494
mp 3062 1780 1780
intro 8496
intro 8497
mp 6649 1780 8498
intro 8499
dne 8500
mp 3062 8495 8501
intro 8502
mp 6650 8503 1780
mp 8142 1780 8504
intro 8505
gen 8506
mp 6652 8105 8507
intro 8508
dne 8509
intro 8510
gen 8511
intro 8512
gen 8513
mp 7962 8082 8514
intro 8515
gen 8516
gen 8517
gen 8518
mp 1366 7921 8519
intro 8520
imp 4628 4614
imp 8522 89
imp 8523 89
imp 239 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 4652 104
imp 8532 8533
all 8534
all 8535
imp 1287 8536
all 8537
imp 4675 3143
imp 8539 89
imp 8540 89
imp 239 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 4686 104
imp 8549 8550
all 8551
all 8552
ind 1287
spec 4728 5 4729
mp 8549 8555 1780
subst 969 51 1 4732 8556
intro 8557
intro 8558
gen 8559
gen 8560
mp 8553 8554 8561
= 17 5735
imp 8563 89
imp 1808 8564
imp 8565 89
imp 8566 89
all 8567
imp 4842 4773
imp 8569 89
imp 8570 89
imp 239 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 2569 6648
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8579 8584
imp 850 1469
all 8586
all 8587
imp 8588 1202
imp 8589 89
imp 8590 89
imp 239 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 1217 2585
all 8600
all 8601
imp 8602 1236
imp 8603 89
imp 8604 89
imp 239 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 4801
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8599 8618
all 8619
spec 1258 112 1780
spec 8620 17 8621
spec 8585 5 8622
mp 8532 8623 1780
* 17 572
= 8625 1
subst 909 17 4743 5121 5110
= 8625 4799
imp 2558 5026
imp 8629 89
imp 8630 89
imp 239 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 2815 5053
imp 8640 89
imp 8641 89
imp 239 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 2826 969
imp 8650 8651
imp 2881 104
imp 7531 8653
all 8654
spec 8655 5 1780
spec 8652 1 8656
= 112 260
imp 8658 89
imp 8639 8659
mp 8639 1780 1780
intro 8661
intro 8662
mp 8660 1780 8663
intro 8664
dne 8665
mp 8639 8657 8666
mp 2569 8667 5129
refl 260
law 8669
subst 8628 5 1 8668 8670
subst 8626 4743 17 8627 8671
mp 8658 1780 1780
intro 8673
intro 8674
mp 8660 1780 8675
intro 8676
dne 8677
subst 3998 260 17 8672 8678
mp 4270 1780 8679
intro 8680
gen 8681
mp 4839 4910 8682
intro 8683
dne 8684
mp 37 1780 8685
intro 8686
gen 8687
mp 8568 8624 8688
intro 8689
dne 8690
intro 8691
intro 8692
gen 8693
gen 8694
intro 8695
gen 8696
mp 8538 8562 8697
gen 8698
mp 1289 8521 8699
intro 8700
imp 8568 89
= 112 4743
imp 8703 89
imp 2569 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
* 620 17
s 8710
= 7 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 5
= 112 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
imp 8724 89
all 8725
= 259 251
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 249 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
all 8736
spec 400 5 1780
spec 8737 1 8738
spec 398 112 8739
= 127 4799
imp 8741 89
imp 2826 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
spec 8745 1 1780
= 127 232
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 230 8753
imp 8754 89
= 572 251
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 249 8760
imp 8761 89
= 572 1297
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 1296 8767
imp 8768 89
imp 8762 8769
imp 1370 8770
all 8771
all 8772
= 169 1375
imp 8774 89
all 8775
imp 8776 89
+ 1380 17
= 127 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
imp 8785 89
imp 8773 8786
imp 8787 89
imp 8788 89
imp 8755 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
spec 2567 17 1780
= 224 5209
imp 8796 89
all 8797
imp 8798 89
* 1 5209
+ 8800 51
= 112 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8799 8806
imp 8807 89
* 263 127
s 8809
= 1079 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 1077
= 259 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
imp 804 8823
imp 1217 8824
all 8825
all 8826
imp 8827 8725
imp 8828 89
imp 8829 89
imp 8808 8830
imp 8831 89
spec 8792 5 1780
mp 8808 1780 1780
= 722 2194
imp 8835 89
all 8836
imp 8837 89
= 7 444
imp 8839 89
all 8840
imp 8841 89
* 1 444
+ 8843 5
= 572 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
* 4475 259
s 8852
= 1292 8853
imp 8854 89
all 8855
imp 8856 89
* 1 8853
+ 8858 1290
= 572 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
imp 8851 8866
imp 8838 8867
* 263 572
s 8869
= 1456 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 1454
= 579 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 588 8883
imp 4870 8884
all 8885
spec 8886 5 1780
spec 8868 1 8887
= 1783 2105
imp 8889 89
all 8890
imp 8891 89
imp 3430 5195
imp 4325 8893
spec 5204 572 5205
spec 8894 846 8895
mp 1217 8896 1780
spec 102 572 1780
mp 8892 8897 8898
mp 4594 8888 8899
mp 804 8900 1780
intro 8901
intro 8902
gen 8903
gen 8904
mp 8827 1780 8905
mp 8724 8906 1780
intro 8907
mp 8829 8834 8908
intro 8909
mp 8832 8833 8910
intro 8911
mp 8794 8795 8912
intro 8913
mp 2569 1780 8914
* 4598 17
s 8916
= 1145 8917
imp 8918 89
all 8919
imp 8920 89
* 1 8917
+ 8922 1143
= 112 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8921 8928
imp 8929 89
= 619 8917
imp 8931 89
all 8932
imp 8933 89
+ 8922 127
= 112 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8934 8940
imp 8941 89
* 4757 112
s 8943
= 1501 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 259
= 127 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
= 7 8944
imp 8958 89
all 8959
imp 8960 89
+ 8949 5
= 127 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 8969 3998
imp 8957 8970
* 4874 127
s 8972
= 169 8973
imp 8974 89
all 8975
imp 8976 89
* 1 8973
+ 8978 17
= 259 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8977 8984
imp 8985 89
= 7 8973
imp 8987 89
all 8988
imp 8989 89
+ 8978 5
= 259 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8990 8996
imp 8997 89
imp 8998 104
imp 8986 8999
all 9000
= 169 444
imp 9002 89
all 9003
imp 9004 89
+ 8843 17
= 572 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 8851 104
imp 9013 9014
all 9015
all 9016
= 579 522
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 520 9022
imp 9023 89
= 579 674
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 673 9029
imp 9030 89
imp 9031 104
imp 9024 9032
all 9033
all 9034
all 9035
spec 687 17 1780
spec 9036 5 9037
spec 9017 618 9038
spec 9001 112 9039
spec 8971 4743 9040
mp 8942 9041 1780
= 1501 620
imp 9043 89
all 9044
imp 9045 89
= 3501 846
imp 9047 89
all 9048
imp 9049 89
* 846 112
s 9051
= 7 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 5
= 127 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
= 817 8944
imp 9066 89
all 9067
imp 9068 89
+ 8949 815
= 127 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9065 9077
imp 9050 9078
imp 4594 8824
all 9080
spec 9081 127 1780
spec 9079 1 9082
spec 92 618 1780
mp 9046 9083 9084
mp 8724 9085 1780
mp 8930 9042 9086
mp 8703 8915 9087
intro 9088
mp 8706 8748 9089
intro 9090
mp 8747 1780 9091
intro 9092
gen 9093
mp 8726 8740 9094
intro 9095
dne 9096
intro 9097
mp 1201 1780 1780
intro 9099
intro 9100
mp 1203 1780 9101
intro 9102
dne 9103
mp 1201 9098 9104
intro 9105
mp 853 1780 1780
intro 9107
intro 9108
mp 1203 1780 9109
intro 9110
dne 9111
mp 853 9106 9112
intro 9113
mp 1204 1780 1780
intro 9115
intro 9116
mp 1206 1780 9117
intro 9118
dne 9119
mp 1204 9114 9120
intro 9121
mp 239 1780 1780
intro 9123
intro 9124
mp 1206 1780 9125
intro 9126
dne 9127
mp 239 9122 9128
intro 9129
mp 1207 9130 1780
mp 8709 1780 9131
intro 9132
gen 9133
mp 1209 1780 9134
intro 9135
dne 9136
mp 8702 1780 9137
intro 9138
gen 9139
mp 1212 1780 9140
intro 9141
dne 9142
intro 9143
gen 9144
gen 9145
gen 9146
mp 1259 8701 9147
intro 9148
= 5 51
= 17 51
= 619 5209
imp 9152 89
all 9153
imp 9154 89
+ 8800 127
= 112 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
= 7 5209
imp 9164 89
all 9165
imp 9166 89
+ 8800 5
= 112 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
imp 9175 1793
imp 9163 9176
= 169 5220
imp 9178 89
all 9179
imp 9180 89
* 1 5220
+ 9182 17
= 127 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9181 9188
imp 9189 89
= 7 5220
imp 9191 89
all 9192
imp 9193 89
+ 9182 5
= 127 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 9202 104
imp 9190 9203
all 9204
= 572 522
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 520 9210
imp 9211 89
= 572 674
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 673 9217
imp 9218 89
imp 9219 104
imp 9212 9220
all 9221
all 9222
all 9223
spec 687 5 1780
spec 9224 1 9225
spec 685 0 9226
spec 9205 17 9227
spec 9177 51 9228
mp 1173 9229 1780
mp 239 9230 1780
intro 9231
mp 1173 1780 1780
intro 9233
intro 9234
mp 1175 1780 9235
intro 9236
dne 9237
mp 1173 9232 9238
intro 9239
mp 1161 1780 1780
intro 9241
intro 9242
mp 1175 1780 9243
intro 9244
dne 9245
mp 1161 9240 9246
intro 9247
mp 1176 1780 1780
intro 9249
intro 9250
mp 1178 1780 9251
intro 9252
dne 9253
mp 1176 9248 9254
intro 9255
mp 1178 1780 9125
intro 9257
dne 9258
mp 239 9256 9259
intro 9260
mp 1179 9261 1780
mp 9151 1780 9262
intro 9263
gen 9264
mp 1181 1780 9265
intro 9266
dne 9267
mp 9150 1780 9268
intro 9269
gen 9270
mp 1184 1780 9271
intro 9272
dne 9273
intro 9274
gen 9275
gen 9276
mp 1189 9149 9277
intro 9278
= 1048 17
imp 9280 89
all 9281
imp 9282 89
= 113 148
imp 9284 89
all 9285
imp 9286 89
= 128 146
imp 9288 89
all 9289
imp 9290 89
= 147 5
imp 9292 89
all 9293
imp 9294 89
imp 9295 692
imp 9291 9296
= 1445 17
imp 9298 89
all 9299
imp 9300 89
imp 108 3717
imp 9301 9302
all 9303
spec 125 17 1780
spec 9304 70 9305
spec 9297 5 9306
= 128 962
imp 9308 89
all 9309
imp 9310 89
imp 309 9311
spec 339 17 1780
spec 9312 1 9313
spec 1977 1 1978
mp 97 9315 6249
subst 191 0 1 1780 1983
mp 191 1780 9317
intro 9318
mp 1975 9316 9319
mp 309 9314 9320
mp 9287 9307 9321
= 148 1
imp 9323 9295
spec 110 70 1780
spec 9324 5 9325
mp 1135 9326 1780
mp 9283 9322 9327
intro 9328
= 148 318
refl 70
law 9331
subst 9330 1 0 1780 9332
subst 9323 4112 0 6615 9333
= 1 148
subst 9335 70 5 1780 9332
subst 969 70 0 9334 9336
mp 928 1780 9337
intro 9338
mp 192 9329 9339
mp 117 1780 9340
intro 9341
gen 9342
mp 1137 1780 9343
intro 9344
dne 9345
intro 9346
intro 9347
gen 9348
gen 9349
mp 1142 9279 9350
intro 9351
mp 1125 1780 1780
intro 9353
intro 9354
mp 1127 1780 9355
intro 9356
dne 9357
mp 1122 1780 1780
intro 9359
intro 9360
mp 1124 9358 9361
intro 9362
dne 9363
mp 1071 9364 1780
mp 305 9365 1780
intro 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
mp 1134 9352 9372
intro 9373
imp 204 89
spec 221 1 1780
spec 220 5 9376
mp 9375 9377 1780
mp 186 1780 9378
intro 9379
dne 9380
intro 9381
gen 9382
gen 9383
mp 1067 9374 9384
intro 9385
all 988
imp 9387 89
= 1048 413
imp 9389 89
all 9390
imp 9391 89
= 147 952
imp 9393 89
all 9394
imp 9395 89
+ 952 1
= 9397 5
imp 9398 89
all 9399
imp 9400 89
imp 9401 9295
imp 9396 9402
= 4291 17
imp 9404 89
all 9405
imp 9406 89
= 4291 5
imp 9408 89
all 9409
imp 9410 89
imp 108 9411
imp 9407 9412
all 9413
spec 125 70 1780
spec 9414 69 9415
spec 9403 112 9416
= 113 112
imp 9418 89
all 9419
imp 9420 89
= 147 962
imp 9422 89
all 9423
imp 9424 89
imp 108 9425
imp 2778 9426
= 5001 5958
imp 9428 89
all 9429
imp 9430 89
imp 108 9431
imp 2851 9432
all 9433
* 572 17
+ 9435 1
= 9436 148
imp 9437 89
all 9438
imp 9439 89
imp 108 9440
imp 6346 9441
all 9442
all 9443
spec 157 17 1780
spec 9444 17 9445
spec 9434 1 9446
spec 9427 5 9447
spec 92 17 1780
mp 9421 9448 9449
mp 204 9450 1780
mp 9392 9417 9451
imp 967 89
all 9453
imp 9454 89
imp 424 9455
imp 9456 89
imp 4161 9457
imp 9458 89
all 965
imp 9460 89
imp 9459 9461
= 894 572
imp 9463 89
imp 483 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 305 9469
imp 9470 89
imp 1011 9471
imp 9472 89
all 9464
imp 9474 89
imp 9473 9475
all 9476
spec 1020 112 1780
spec 9477 17 9478
spec 9462 5 9479
mp 997 9480 1780
mp 9388 9452 9481
intro 9482
mp 1053 1780 9483
= 619 148
imp 9485 89
all 9486
imp 9487 89
= 1501 146
imp 9489 89
all 9490
imp 9491 89
imp 9295 7142
imp 9492 9493
spec 7155 70 7156
spec 9494 112 9495
* 112 168
+ 9497 1
= 9498 148
imp 9499 89
all 9500
imp 9501 89
= 619 9497
imp 9503 89
all 9504
imp 9505 89
* 127 363
= 1501 9507
imp 9508 89
all 9509
imp 9510 89
+ 9507 1
= 9512 5
imp 9513 89
all 9514
imp 9515 89
imp 9516 7142
imp 9511 9517
spec 7155 1038 7156
spec 9518 70 9519
* 127 6
= 1501 9521
imp 9522 89
all 9523
imp 9524 89
imp 9459 9525
imp 424 9526
= 3501 1038
imp 9528 89
all 9529
imp 9530 89
imp 9473 9531
imp 305 9532
all 9533
spec 1046 112 1780
spec 9534 17 9535
spec 9527 5 9536
mp 553 9537 1780
mp 997 9538 1780
mp 9506 9520 9539
= 9512 962
imp 9541 89
all 9542
imp 9543 89
imp 5195 9544
imp 2778 9545
spec 9434 6 9446
spec 9546 1 9547
mp 9421 9548 9449
mp 186 9549 9378
mp 9502 9540 9550
mp 9488 9496 9551
mp 1052 9552 1780
mp 7133 7134 9553
intro 9554
dne 9555
intro 9556
mp 1054 9484 9557
intro 9558
intro 9559
intro 9560
gen 9561
gen 9562
gen 9563
gen 9564
mp 1063 9386 9565
intro 9566
mp 1012 1780 1780
intro 9568
intro 9569
mp 1014 1780 9570
intro 9571
dne 9572
mp 305 9573 1780
+ 5 413
s 9575
+ 9576 1
= 9577 9497
imp 9578 89
all 9579
imp 9580 89
= 619 9576
imp 9582 89
all 9583
imp 9584 89
+ 17 952
s 9586
= 1501 9587
imp 9588 89
all 9589
imp 9590 89
+ 9587 1
= 9592 5
imp 9593 89
all 9594
imp 9595 89
imp 9596 7142
imp 9591 9597
+ 1 69
s 9599
spec 7155 9600 7156
spec 9598 1038 9601
= 363 9600
imp 5907 7142
spec 110 363 1780
spec 9604 9600 9605
= 618 193
= 505 1
* 5 17
+ 1 9609
= 1 9575
= 9575 8
= 318 1248
spec 66 17 1780
spec 9613 5 9614
refl 9599
law 9616
subst 9612 69 9609 9615 9617
subst 9611 9599 9610 9618 9617
+ 9609 1
* 17 112
+ 9621 1
+ 1 9621
= 9622 9623
spec 15 9609 1780
spec 9624 1 9625
= 505 13
refl 894
law 9628
subst 9627 69 9609 9615 9629
subst 9608 9620 9610 9626 9630
subst 9608 9610 9599 9619 9631
= 1 505
subst 9633 894 112 1780 9629
subst 3998 894 9599 9632 9634
refl 363
law 9636
subst 9607 112 9599 9635 9637
mp 9603 9606 9638
mp 9585 9602 9639
+ 112 413
+ 9641 1
= 9642 9497
imp 9643 89
all 9644
imp 9645 89
= 9577 9641
imp 9647 89
all 9648
imp 9649 89
+ 127 952
= 9592 9651
imp 9652 89
all 9653
imp 9654 89
+ 9651 1
= 9656 5
imp 9657 89
all 9658
imp 9659 89
imp 9660 9596
imp 9655 9661
+ 112 4281
s 9663
+ 9664 1
= 9665 17
imp 9666 89
all 9667
imp 9668 89
= 9665 5
imp 9670 89
all 9671
imp 9672 89
imp 108 9673
imp 9669 9674
all 9675
+ 17 69
spec 125 9600 1780
spec 9676 9677 9678
spec 9662 1038 9679
= 986 413
imp 9681 89
all 9682
imp 9683 89
= 169 127
imp 9685 89
all 9686
imp 9687 89
= 9592 8311
imp 9689 89
all 9690
imp 9691 89
imp 9401 9692
imp 9688 9693
+ 112 17
s 9695
+ 9696 1
= 9697 535
imp 9698 89
all 9699
imp 9700 89
imp 108 9701
imp 951 9702
all 9703
spec 1036 1 1780
spec 1035 17 9705
spec 9704 69 9706
spec 9694 69 9707
mp 483 9708 1780
spec 92 69 1780
mp 9684 9709 9710
mp 9650 9680 9711
= 9677 1038
= 9641 1
imp 9714 9660
spec 110 9677 1780
spec 9715 1038 9716
+ 9609 17
= 1 9497
= 9497 1
* 17 5239
* 112 6769
= 9722 1
+ 17 9609
spec 6813 9609 6814
* 17 51
+ 9726 69
+ 4552 413
= 9728 1
= 9641 113
refl 9677
law 9731
subst 9730 69 9609 9615 9732
+ 1 413
= 9728 9734
spec 53 17 1780
refl 9727
law 9737
subst 9735 9726 17 9736 9738
subst 9729 9677 9724 9733 9739
* 112 296
+ 4552 318
= 9741 9742
* 127 8
+ 962 5734
= 9744 9745
all 9746
spec 74 17 1780
spec 9747 51 9748
spec 9743 5 9749
subst 9723 9727 9724 9740 9750
subst 9723 9724 9718 9725 9751
= 9497 318
refl 1038
law 9754
subst 9753 6 5239 5273 9755
subst 9720 9721 9718 9752 9756
subst 9719 1038 9718 9757 9755
subst 9714 9724 9718 9725 9733
subst 9714 9718 1038 9758 9759
mp 9713 9717 9760
mp 9646 9712 9761
mp 9581 9640 9762
intro 9763
mp 895 1780 1780
intro 9765
intro 9766
mp 897 1780 9767
intro 9768
dne 9769
mp 895 9764 9770
intro 9771
mp 483 1780 1780
intro 9773
intro 9774
mp 897 1780 9775
intro 9776
dne 9777
mp 483 9772 9778
intro 9779
mp 898 9780 1780
mp 9506 1780 9781
intro 9782
gen 9783
mp 900 9574 9784
intro 9785
dne 9786
intro 9787
intro 9788
gen 9789
gen 9790
gen 9791
mp 1047 9567 9792
intro 9793
+ 618 17
+ 9795 1
= 9796 135
imp 9797 89
all 9798
imp 9799 89
= 1027 9795
imp 9801 89
all 9802
imp 9803 89
+ 8251 1
+ 620 112
= 9805 9806
imp 9807 89
all 9808
imp 9809 89
+ 9806 1
= 9811 5
imp 9812 89
all 9813
imp 9814 89
= 9805 5
imp 9816 89
all 9817
imp 9818 89
imp 9815 9819
imp 9810 9820
+ 1332 1
= 9822 17
imp 9823 89
all 9824
imp 9825 89
= 9822 5
imp 9827 89
all 9828
imp 9829 89
imp 108 9830
imp 9826 9831
all 9832
+ 363 5
s 135
spec 125 9835 1780
spec 9833 9834 9836
spec 9821 25 9837
= 9835 9834
= 1026 1
imp 9840 9819
spec 110 9835 1780
spec 9841 9834 9842
= 1 9795
s 128
= 619 9845
spec 11 112 1780
spec 9846 5 9847
refl 9834
law 9849
subst 9844 9834 9835 9848 9850
mp 9839 9843 9851
mp 9804 9838 9852
= 9811 8311
imp 9854 89
all 9855
imp 9856 89
imp 121 9857
imp 5416 9858
+ 846 17
+ 9860 1
= 9861 535
imp 9862 89
all 9863
imp 9864 89
imp 108 9865
imp 5451 9866
all 9867
+ 2105 17
+ 9869 1
= 9870 135
imp 9871 89
all 9872
imp 9873 89
imp 108 9874
imp 5495 9875
all 9876
all 9877
spec 144 363 1780
spec 9878 17 9879
spec 9868 5 9880
spec 9859 1 9881
mp 1025 9882 1780
mp 108 9883 1780
mp 9800 9853 9884
intro 9885
intro 9886
gen 9887
gen 9888
gen 9889
gen 9890
mp 1037 9794 9891
intro 9892
imp 922 89
all 9894
= 1 127
imp 928 9896
= 931 259
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 219 9902
imp 9903 89
imp 305 9904
imp 9905 89
imp 9897 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
spec 946 17 1780
spec 9911 5 9912
spec 988 1 1780
= 9397 259
imp 9915 89
imp 961 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 424 9921
imp 9922 89
imp 1452 9923
imp 9924 89
imp 1451 9896
+ 5734 5
= 9927 259
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 985 9932
imp 9933 89
imp 424 9934
imp 9935 89
imp 9926 9936
imp 9937 89
imp 9938 987
imp 9925 9939
= 5001 572
imp 9941 89
imp 4290 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 1431 9947
imp 9948 89
imp 3486 9949
imp 9950 89
= 1 259
imp 1781 9952
+ 5378 5
= 9954 572
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 961 9959
imp 9960 89
imp 1431 9961
imp 9962 89
imp 9953 9963
imp 9964 89
imp 9965 964
imp 9951 9966
all 9967
= 986 579
imp 9969 89
imp 985 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 553 9975
imp 9976 89
imp 981 9977
imp 9978 89
= 1 572
imp 908 9980
= 911 579
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 483 9986
imp 9987 89
imp 553 9988
imp 9989 89
imp 9981 9990
imp 9991 89
imp 9992 9463
imp 9979 9993
all 9994
all 9995
spec 1009 112 1780
spec 9996 17 9997
spec 9968 5 9998
spec 9940 1 9999
mp 997 10000 1780
mp 922 10001 1780
mp 895 9914 10002
intro 10003
mp 9388 1780 10004
intro 10005
gen 10006
mp 9895 9913 10007
intro 10008
dne 10009
intro 10010
gen 10011
gen 10012
gen 10013
mp 1021 9893 10014
intro 10015
imp 9938 990
imp 9925 10017
imp 424 10018
imp 9965 967
imp 9951 10020
imp 1431 10021
all 10022
imp 9992 9466
imp 9979 10024
imp 553 10025
all 10026
all 10027
spec 1003 112 1780
spec 10028 17 10029
spec 10023 5 10030
spec 10019 1 10031
mp 553 10032 4238
mp 997 10033 1780
mp 922 10034 1780
mp 897 10035 9767
intro 10036
dne 10037
mp 895 1780 10038
intro 10039
mp 910 1780 1780
intro 10041
intro 10042
mp 921 1780 10043
intro 10044
dne 10045
mp 908 10046 1780
spec 3 1 1780
= 413 1
* 0 5
spec 49 5 1780
= 413 5905
refl 69
law 10053
subst 10052 17 0 1780 10054
subst 10049 10050 0 10051 10055
subst 9627 69 0 10056 9629
subst 9608 2 1 10048 10057
subst 9608 1 112 10047 10058
mp 895 1780 10059
intro 10060
mp 4219 10040 10061
intro 10062
dne 10063
intro 10064
intro 10065
gen 10066
gen 10067
gen 10068
gen 10069
mp 1010 10016 10070
intro 10071
mp 553 4225 1780
= 505 127
imp 10074 89
imp 9688 10075
imp 10076 89
+ 5734 17
= 10078 259
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 9688 10083
imp 10084 89
imp 951 10080
imp 10086 89
+ 4281 1
= 10088 572
imp 10089 89
imp 4290 10090
imp 10091 89
= 5 17
imp 10093 89
imp 1793 10094
+ 5958 1
= 10096 572
imp 10097 89
imp 4290 10098
imp 10099 89
= 127 5
imp 10101 970
imp 10102 89
imp 10100 10103
imp 4286 10104
spec 4321 1 4378
spec 10105 17 10106
mp 4276 10107 1780
mp 10087 10108 1780
mp 10093 1780 1780
intro 10110
intro 10111
mp 10095 10109 10112
intro 10113
dne 10114
subst 10092 5 17 10115 1780
intro 10116
mp 951 1780 1780
mp 10079 10118 1780
intro 10119
mp 10087 10117 10120
mp 957 1780 10121
intro 10122
gen 10123
mp 10081 1780 10124
intro 10125
dne 10126
intro 10127
mp 10082 1780 1780
intro 10129
intro 10130
mp 10084 1780 10131
intro 10132
dne 10133
mp 10082 10128 10134
intro 10135
mp 9688 1780 1780
intro 10137
intro 10138
mp 10084 1780 10139
intro 10140
dne 10141
mp 9688 10136 10142
intro 10143
= 5 127
imp 1451 10145
imp 424 10085
imp 10147 89
imp 10146 10148
mp 10147 1780 1780
intro 10150
intro 10151
mp 10149 1780 10152
intro 10153
dne 10154
mp 424 10155 1780
mp 10085 10144 10156
intro 10157
mp 987 10158 4419
intro 10159
mp 985 10160 4427
intro 10161
mp 990 10162 1780
mp 10077 1780 10163
intro 10164
gen 10165
mp 992 10073 10166
intro 10167
dne 10168
intro 10169
intro 10170
intro 10171
gen 10172
gen 10173
gen 10174
gen 10175
mp 1004 10072 10176
intro 10177
= 259 193
imp 10179 89
all 10180
spec 402 127 1780
= 296 363
imp 10183 89
all 10184
imp 10185 89
= 296 618
imp 10187 89
all 10188
imp 10189 89
imp 1530 309
imp 10190 10191
spec 5358 168 5359
spec 10192 127 10193
imp 97 300
spec 175 0 1780
spec 10195 17 10196
mp 4231 10197 4233
mp 10186 10194 10198
intro 10118
intro 10200
mp 956 1780 10201
intro 10202
dne 10203
mp 951 10199 10204
mp 1431 10182 10205
= 127 17
imp 968 89
imp 10207 10208
imp 10209 89
= 619 6
imp 10211 89
all 10212
imp 10213 89
* 193 127
+ 10215 112
= 10216 572
imp 10217 89
imp 10214 10218
imp 10219 89
* 193 17
+ 10221 5
= 10222 572
imp 10223 89
imp 173 10224
imp 10225 89
= 259 1
imp 1999 10227
imp 4940 10228
spec 214 127 1780
spec 10229 17 10230
= 722 168
imp 10232 89
all 10233
imp 10234 89
* 6 112
+ 10236 17
= 10237 579
+ 58 127
= 10239 579
imp 10240 428
imp 10238 10241
imp 10235 10242
= 619 363
imp 10244 89
all 10245
imp 10246 89
* 168 5
+ 10248 112
= 10249 747
* 168 1
+ 10251 259
= 10252 747
imp 10253 204
imp 10250 10254
imp 10247 10255
all 10256
= 1501 618
imp 10258 89
all 10259
imp 10260 89
+ 1680 127
= 10262 780
= 644 780
imp 10264 204
imp 10263 10265
imp 10261 10266
all 10267
all 10268
= 626 1453
= 629 1453
imp 10271 204
imp 10270 10272
imp 624 10273
all 10274
all 10275
all 10276
= 626 2000
= 629 2000
imp 10279 204
imp 10278 10280
imp 624 10281
all 10282
all 10283
all 10284
all 10285
spec 638 572 1780
spec 10286 1 10287
spec 10277 5 10288
spec 10269 112 10289
spec 10257 17 10290
spec 10243 127 10291
mp 173 10292 1780
mp 10223 10293 1780
mp 10217 10294 1780
mp 4999 10231 10295
= 1501 168
imp 10297 89
all 10298
imp 10299 89
* 6 259
+ 10301 127
= 10302 579
+ 58 17
= 10304 579
imp 10305 1999
imp 10303 10306
imp 10300 10307
= 3501 363
imp 10309 89
all 10310
imp 10311 89
+ 10248 259
= 10313 747
+ 10251 112
= 10315 747
imp 10316 204
imp 10314 10317
imp 10312 10318
all 10319
= 2106 618
imp 10321 89
all 10322
imp 10323 89
+ 1680 572
= 10325 780
imp 10326 10265
imp 10324 10327
all 10328
all 10329
spec 10277 112 10288
spec 10330 5 10331
spec 10320 127 10332
spec 10308 17 10333
mp 10214 10334 1780
mp 10217 10335 1780
mp 10223 10336 1780
mp 3066 10296 10337
mp 10207 1780 10338
+ 10215 5
= 10216 10340
= 5909 42
imp 10342 10207
= 6774 13
imp 10344 4315
all 10345
spec 46 112 1780
spec 10346 5 10347
spec 10343 10215 10348
= 10302 1
= 579 1
= 10237 10304
refl 127
law 10353
subst 9952 127 17 10338 10354
refl 10222
law 10356
subst 10352 17 127 10355 10357
= 1 10237
subst 10359 10222 572 1780 10357
subst 10351 10222 10340 10358 10360
subst 10350 572 10340 10361 1780
mp 10341 10349 10362
mp 968 10339 10363
intro 10364
intro 10365
mp 10223 1780 1780
intro 10367
intro 10368
mp 10225 1780 10369
intro 10370
dne 10371
mp 10223 10366 10372
intro 10373
mp 173 1780 1780
intro 10375
intro 10376
mp 10225 1780 10377
intro 10378
dne 10379
mp 173 10374 10380
intro 10381
+ 1248 17
= 10383 579
imp 10384 89
imp 5195 10385
imp 10386 89
subst 10387 259 193 1780 1780
mp 10226 10382 10388
intro 10389
mp 10217 1780 1780
intro 10391
intro 10392
mp 10219 1780 10393
intro 10394
dne 10395
mp 10217 10390 10396
intro 10397
mp 10214 1780 1780
intro 10399
intro 10400
mp 10219 1780 10401
intro 10402
dne 10403
mp 10214 10398 10404
intro 10405
+ 4743 127
= 10407 579
imp 10408 89
imp 7142 10409
imp 10410 89
subst 10411 259 193 1780 1780
mp 10220 10406 10412
mp 10210 1780 10413
intro 10414
gen 10415
mp 10181 10206 10416
intro 10417
dne 10418
intro 10419
intro 10420
gen 10421
gen 10422
gen 10423
gen 10424
gen 10425
gen 10426
mp 980 10178 10427
intro 10428
= 894 127
imp 10430 89
imp 483 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 309 10439
spec 906 5 1780
spec 10440 1 10441
mp 309 10442 9320
imp 9895 89
imp 9938 89
all 10445
imp 10446 89
spec 10445 1 1780
imp 990 9938
imp 967 9965
all 10450
imp 9466 9992
all 10452
all 10453
spec 926 112 1780
spec 10454 17 10455
spec 10451 5 10456
spec 10449 1 10457
mp 898 10458 1780
mp 922 10448 10459
intro 10460
mp 10447 1780 10461
intro 10462
gen 10463
mp 900 1780 10464
intro 10465
dne 10466
mp 10444 1780 10467
intro 10468
gen 10469
mp 903 10443 10470
intro 10471
dne 10472
mp 945 1780 10473
intro 10474
= 5 5
imp 191 10476
+ 59 17
= 10478 17
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 186 10483
imp 10484 89
imp 309 10485
imp 10486 89
imp 10477 10487
imp 10488 89
spec 943 5 1780
intro 4714
mp 10477 1780 10491
mp 309 7554 1780
mp 1974 10493 7561
intro 10494
dne 10495
intro 10496
mp 10486 10492 10497
intro 10498
mp 10489 10490 10499
intro 10500
mp 945 1780 10501
intro 10502
mp 192 10475 10503
intro 10504
dne 10505
gen 10506
gen 10507
mp 947 10429 10508
intro 10509
spec 7552 17 7553
= 296 168
imp 10512 89
all 10513
imp 10514 89
imp 186 309
imp 10515 10516
spec 5358 193 5359
spec 10517 17 10518
spec 10195 1 10196
mp 97 10520 6249
mp 300 10519 10521
mp 483 10522 9778
mp 553 10511 10523
subst 909 17 0 1780 5110
mp 4226 10524 10525
intro 10526
dne 10527
intro 10528
mp 910 1780 10529
mp 483 1780 9778
spec 913 5 1780
mp 895 10532 9770
intro 10533
mp 915 10531 10534
intro 10535
intro 10536
mp 919 10530 10537
intro 10538
intro 10539
gen 10540
gen 10541
gen 10542
gen 10543
mp 927 10510 10544
intro 10545
spec 402 1 1780
mp 309 10547 1780
imp 1713 89
all 10549
imp 10550 89
imp 3399 89
all 10552
imp 10553 89
subst 929 5 193 1780 4714
= 7 168
imp 10556 89
all 10557
imp 10558 89
+ 10251 5
= 10560 127
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10559 10565
imp 10566 89
imp 10567 89
all 10568
spec 380 1 1780
spec 379 17 10570
= 7 618
imp 10572 89
all 10573
imp 10574 89
+ 1680 1
= 10576 259
imp 10577 89
imp 10575 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
= 7 620
imp 10587 89
all 10588
imp 10589 89
+ 625 1
= 10591 572
imp 10592 89
imp 10590 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
spec 10599 1 1780
imp 643 10562
imp 10603 89
spec 10581 5 1780
mp 643 1780 1780
mp 10561 10606 1780
intro 10607
mp 10604 10605 10608
intro 10609
mp 10583 10602 10610
intro 10611
mp 10601 1780 10612
intro 10613
gen 10614
mp 10563 1780 10615
intro 10616
dne 10617
intro 10618
mp 10564 1780 1780
intro 10620
intro 10621
mp 10566 1780 10622
intro 10623
dne 10624
mp 10564 10619 10625
intro 10626
mp 10559 1780 1780
intro 10628
intro 10629
mp 10566 1780 10630
intro 10631
dne 10632
mp 10559 10627 10633
intro 10634
mp 10567 10635 1780
mp 10586 1780 10636
intro 10637
gen 10638
mp 10569 10571 10639
intro 10640
dne 10641
subst 10554 193 5 10555 10642
mp 10551 1780 10643
intro 10644
gen 10645
mp 196 10548 10646
intro 10647
dne 10648
intro 10649
gen 10650
gen 10651
mp 907 10546 10652
intro 10653
imp 1213 89
all 10655
imp 10656 89
imp 891 10657
all 10658
imp 1185 89
all 10660
imp 10661 89
ind 891
spec 10660 51 1780
spec 294 1 1780
mp 294 10664 10665
intro 10666
mp 10662 10663 10667
imp 4652 89
all 10669
imp 10670 89
spec 10669 5905 1780
s 5182
+ 10673 1
= 10674 4600
imp 10675 89
all 10676
imp 10677 89
+ 4605 5182
= 17 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
imp 10686 89
imp 4628 10687
imp 10688 89
imp 10689 89
imp 239 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 1247 10698
* 112 579
s 10700
+ 10701 1
= 10702 859
imp 10703 89
all 10704
imp 10705 89
+ 864 10700
= 17 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 10714 89
imp 6635 10715
imp 10716 89
imp 10717 89
imp 239 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 1319 10726
all 10727
spec 887 17 1780
spec 10728 5 10729
spec 10699 1 10730
mp 845 10731 1780
mp 884 10672 10732
intro 10733
mp 10671 1780 10734
intro 10735
gen 10736
mp 890 1780 10737
intro 10738
dne 10739
intro 10740
gen 10741
mp 10659 10668 10742
gen 10743
mp 893 10654 10744
intro 10745
* 127 572
s 10747
+ 10748 1
= 10749 4600
imp 10750 89
all 10751
imp 10752 89
+ 4605 10747
= 17 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 10761 89
imp 4628 10762
imp 10763 89
imp 10764 89
imp 239 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
* 259 579
s 10774
+ 10775 1
= 10776 4759
imp 10777 89
all 10778
imp 10779 89
+ 4764 10774
= 17 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
imp 10788 89
imp 4842 10789
imp 10790 89
imp 10791 89
imp 239 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
= 7 441
imp 10801 89
all 10802
imp 10803 89
* 1 441
+ 10805 5
= 572 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
imp 10813 258
imp 4753 10814
all 10815
all 10816
imp 10817 89
imp 10788 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 588 258
imp 4870 10826
all 10827
all 10828
imp 10829 89
imp 4889 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
= 780 749
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 746 10843
imp 10844 89
imp 10845 258
imp 740 10846
all 10847
all 10848
imp 10849 89
imp 736 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
all 10858
all 10859
spec 772 5 1780
spec 10860 1 10861
spec 770 363 10862
spec 10838 5726 10863
* 572 747
s 10865
+ 10866 1
= 10867 4876
imp 10868 89
all 10869
imp 10870 89
+ 4881 10865
= 17 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 89
imp 4873 10880
imp 10881 89
imp 10882 89
imp 239 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
* 579 780
s 10892
+ 10893 1
= 10894 5461
imp 10895 89
all 10896
imp 10897 89
+ 5466 10892
= 17 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10898 10904
imp 10905 89
imp 10906 89
imp 5458 10907
imp 10908 89
imp 10909 89
imp 239 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
= 112 232
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
imp 230 10923
imp 10924 89
= 259 1461
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 1460 10930
imp 10931 89
imp 8733 10932
imp 4870 10933
all 10934
all 10935
= 112 10872
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10871 10941
imp 10942 89
imp 10943 89
imp 10936 10944
imp 10945 89
imp 10946 89
imp 10925 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
spec 10916 5 1780
spec 10950 1 1780
= 224 5220
imp 10955 89
all 10956
imp 10957 89
+ 9182 51
= 127 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10958 10964
imp 10965 89
= 296 846
imp 10967 89
all 10968
imp 10969 89
= 296 2105
imp 10971 89
all 10972
imp 10973 89
= 7 5297
imp 10975 89
all 10976
imp 10977 89
* 1 5297
+ 10979 5
= 259 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10978 10985
imp 10986 89
imp 10987 9175
imp 10974 10988
spec 10816 0 1780
spec 10989 51 10990
spec 300 259 1780
mp 10970 10991 10992
mp 10966 10993 1780
mp 239 1780 10994
= 5 579
imp 10996 89
* 263 259
s 10998
= 1292 10999
imp 11000 89
all 11001
imp 11002 89
* 1 10999
+ 11004 1290
= 572 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11003 11010
imp 11011 89
+ 263 1
= 11013 2194
imp 11014 89
all 11015
imp 11016 89
+ 4475 1
= 11018 2330
imp 11019 89
all 11020
imp 11021 89
* 4475 572
s 11023
= 7 11024
imp 11025 89
all 11026
imp 11027 89
* 1 11024
+ 11029 5
= 579 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
* 4475 127
s 11038
= 7 11039
imp 11040 89
all 11041
imp 11042 89
* 1 11039
+ 11044 5
= 259 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11043 11050
imp 11051 89
imp 11037 11052
imp 11022 11053
* 1 747
imp 756 10813
imp 5455 11056
all 11057
spec 11058 6 1780
spec 11054 11055 11059
= 11018 6
imp 11061 89
all 11062
imp 11063 89
imp 5195 11064
spec 175 6 1780
spec 11065 579 11066
mp 1370 11067 1780
mp 11017 11060 11068
* 363 572
s 11070
= 7 11071
imp 11072 89
all 11073
imp 11074 89
* 1 11071
+ 11076 5
= 579 11077
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 11075 11082
imp 11083 89
= 1456 11024
imp 11085 89
all 11086
imp 11087 89
+ 11029 1454
= 579 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11084 11096
imp 4346 11097
* 263 579
s 11099
= 2572 11100
imp 11101 89
all 11102
imp 11103 89
* 1 11100
+ 11105 2332
= 747 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11104 11111
imp 11112 89
imp 756 11113
imp 2278 11114
all 11115
spec 11116 5 1780
spec 11098 1 11117
mp 1370 11118 1780
all 11058
imp 5499 790
all 11121
all 11122
= 722 2330
imp 11124 89
all 11125
imp 11126 89
imp 681 11084
imp 11127 11128
imp 11123 11129
s 2006
= 169 11131
imp 11132 89
all 11133
imp 11134 89
* 168 780
s 11136
= 7 11137
imp 11138 89
all 11139
imp 11140 89
* 1 11137
+ 11142 5
= 1453 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
imp 11150 756
imp 11135 11151
all 11152
all 11153
imp 10813 756
imp 5455 11155
imp 11154 11156
all 11157
* 168 1453
s 11159
= 7 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 5
= 2000 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
imp 11173 789
imp 571 11174
all 11175
all 11176
imp 588 789
imp 797 11178
imp 11177 11179
all 11180
all 11181
* 168 2000
s 11183
= 7 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 5
= 2006 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
= 1453 581
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 578 11202
imp 11203 89
imp 11197 11204
imp 571 11205
all 11206
all 11207
= 747 700
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 698 11213
imp 11214 89
imp 11215 11150
imp 797 11216
imp 11208 11217
all 11218
all 11219
all 11220
* 168 2006
s 11222
= 7 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 5
= 2070 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
imp 11236 588
imp 571 11237
all 11238
all 11239
imp 804 11173
imp 797 11241
imp 11240 11242
all 11243
all 11244
all 11245
all 11246
= 2143 782
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 779 11252
imp 11253 89
imp 11254 588
imp 571 11255
all 11256
all 11257
= 2006 581
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 578 11263
imp 11264 89
imp 804 11265
imp 797 11266
imp 11258 11267
all 11268
all 11269
all 11270
all 11271
all 11272
spec 813 259 1780
spec 11273 127 11274
spec 11247 112 11275
spec 11221 17 11276
spec 11182 2105 11277
spec 11158 5 11278
spec 11130 1 11279
mp 11120 11280 1780
mp 4753 11281 1780
mp 258 11282 1780
mp 10813 11119 11283
mp 11012 11069 11284
intro 11285
= 25 747
imp 11287 89
all 11288
imp 11289 89
imp 970 5195
imp 121 11291
spec 210 5 1780
spec 11292 579 11293
= 722 6
imp 11295 89
all 11296
imp 11297 89
imp 11298 121
spec 332 5 1780
spec 11299 579 11300
mp 4753 11301 1780
mp 11290 11294 11302
mp 10997 11303 1780
mp 1370 11286 11304
mp 1304 1780 11305
intro 11306
* 17 1453
s 11308
+ 11309 1
s 6
* 11311 127
s 11312
= 11310 11313
imp 11314 89
all 11315
imp 11316 89
* 1 11313
+ 11318 11308
= 259 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11317 11324
imp 11325 89
subst 929 5 579 1780 4714
* 5503 127
s 11328
= 1456 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 1454
= 259 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
* 2194 112
s 11343
= 7 11344
imp 11345 89
all 11346
imp 11347 89
* 1 11344
+ 11349 5
= 127 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11348 11355
imp 11356 89
= 2106 11344
imp 11358 89
all 11359
imp 11360 89
+ 11349 579
= 127 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
* 2330 127
s 11370
= 2195 11371
imp 11372 89
all 11373
imp 11374 89
* 1 11371
+ 11376 747
= 259 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11375 11382
imp 11383 89
= 7 11371
imp 11385 89
all 11386
imp 11387 89
+ 11376 5
= 259 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11396 10351
imp 11384 11397
* 2424 259
s 11399
= 169 11400
imp 11401 89
all 11402
imp 11403 89
* 1 11400
+ 11405 17
= 572 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11404 11411
imp 11412 89
= 7 11400
imp 11414 89
all 11415
imp 11416 89
+ 11405 5
= 572 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11417 11423
imp 11424 89
imp 11425 104
imp 11413 11426
all 11427
= 169 11071
imp 11429 89
all 11430
imp 11431 89
+ 11076 17
= 579 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
imp 11084 104
imp 11440 11441
all 11442
all 11443
= 747 522
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 520 11449
imp 11450 89
= 747 674
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 673 11456
imp 11457 89
imp 11458 104
imp 11451 11459
all 11460
all 11461
all 11462
spec 687 112 1780
spec 11463 17 11464
spec 11444 579 11465
spec 11428 572 11466
spec 11398 1 11467
* 2194 259
s 11469
= 2106 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 579
= 572 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
= 2195 2194
imp 11484 89
all 11485
imp 11486 89
= 2331 2330
imp 11488 89
all 11489
imp 11490 89
* 2330 572
s 11492
= 7 11493
imp 11494 89
all 11495
imp 11496 89
* 1 11493
+ 11498 5
= 579 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11497 11504
imp 11505 89
imp 11506 11396
imp 11491 11507
spec 11058 579 1780
spec 11508 572 11509
spec 92 2105 1780
mp 11487 11510 11511
mp 11483 11512 1780
mp 11369 11468 11513
= 169 485
imp 11515 89
all 11516
imp 11517 89
* 1 485
+ 11519 17
= 259 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 11518 11525
imp 11526 89
subst 11527 5 579 1780 1780
mp 11357 11514 11528
subst 11342 572 1 11529 1780
subst 11326 579 5 11327 11530
mp 1304 1780 11531
intro 11532
mp 10997 11307 11533
intro 11534
dne 11535
intro 11536
intro 11537
gen 11538
gen 11539
mp 4842 1780 11540
mp 10788 11541 1780
intro 11542
mp 10791 10995 11543
intro 11544
mp 10794 10954 11545
intro 11546
mp 10952 10953 11547
intro 11548
intro 11549
mp 10817 1780 1780
intro 11551
intro 11552
mp 10819 1780 11553
intro 11554
dne 11555
mp 10817 11550 11556
intro 11557
mp 10788 1780 1780
intro 11559
intro 11560
mp 10819 1780 11561
intro 11562
dne 11563
mp 10788 11558 11564
intro 11565
mp 10820 11566 1780
mp 10918 1780 11567
intro 11568
gen 11569
mp 10822 1780 11570
intro 11571
dne 11572
mp 10891 1780 11573
intro 11574
gen 11575
mp 10825 10864 11576
intro 11577
dne 11578
intro 11579
mp 736 1780 1780
intro 11581
intro 11582
mp 835 1780 11583
intro 11584
dne 11585
mp 736 11580 11586
intro 11587
mp 833 1780 1780
intro 11589
intro 11590
mp 835 1780 11591
intro 11592
dne 11593
mp 833 11588 11594
intro 11595
mp 836 1780 1780
intro 11597
intro 11598
mp 838 1780 11599
intro 11600
dne 11601
mp 836 11596 11602
intro 11603
mp 838 1780 9125
intro 11605
dne 11606
mp 239 11604 11607
intro 11608
mp 839 11609 1780
mp 10800 1780 11610
intro 11611
gen 11612
mp 841 1780 11613
intro 11614
dne 11615
mp 10773 1780 11616
intro 11617
gen 11618
mp 844 1780 11619
intro 11620
dne 11621
intro 11622
gen 11623
gen 11624
gen 11625
mp 888 10746 11626
intro 11627
* 363 579
s 11629
= 7 11630
imp 11631 89
all 11632
imp 11633 89
* 1 11630
+ 11635 5
= 747 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11634 11641
imp 11642 89
imp 11643 89
all 11644
imp 789 89
all 11646
imp 11647 89
= 1453 251
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 249 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
all 11658
spec 400 572 1780
spec 11659 259 11660
spec 11648 5 11661
= 169 11630
imp 11663 89
all 11664
imp 11665 89
+ 11635 17
= 747 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11666 11672
imp 11673 89
* 618 747
s 11675
= 7 11676
imp 11677 89
all 11678
imp 11679 89
* 1 11676
+ 11681 5
= 780 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11680 11687
imp 11688 89
* 618 572
s 11690
= 169 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 17
= 579 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
= 7 11691
imp 11705 89
all 11706
imp 11707 89
+ 11696 5
= 579 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11708 11714
imp 11715 89
imp 11716 104
imp 11704 11717
* 620 579
s 11719
= 169 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 17
= 747 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
= 7 11720
imp 11734 89
all 11735
imp 11736 89
+ 11725 5
= 747 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
imp 11745 104
imp 11733 11746
all 11747
* 363 747
s 11749
= 169 11750
imp 11751 89
all 11752
imp 11753 89
* 1 11750
+ 11755 17
= 780 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11754 11761
imp 11762 89
= 7 11750
imp 11764 89
all 11765
imp 11766 89
+ 11755 5
= 780 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11767 11773
imp 11774 89
imp 11775 104
imp 11763 11776
all 11777
all 11778
= 1453 522
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 520 11784
imp 11785 89
= 1453 674
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 673 11791
imp 11792 89
imp 11793 104
imp 11786 11794
all 11795
all 11796
all 11797
spec 687 259 1780
spec 11798 127 11799
spec 11779 17 11800
spec 11748 1 11801
spec 11718 5 11802
= 722 127
imp 11804 89
all 11805
imp 11806 89
= 619 259
imp 11808 89
all 11809
imp 11810 89
imp 11689 11716
imp 11811 11812
imp 740 11151
all 11814
spec 11815 17 1780
spec 11813 1 11816
mp 11807 11817 1780
mp 11643 11818 1780
mp 8851 11803 11819
mp 9013 11820 1780
subst 11689 1 5 11821 1780
mp 11674 1780 11822
intro 11823
gen 11824
mp 11645 11662 11825
intro 11826
dne 11827
intro 11828
intro 11829
intro 11830
gen 11831
gen 11832
gen 11833
gen 11834
gen 11835
gen 11836
gen 11837
mp 814 11628 11838
intro 11839
imp 428 348
imp 309 11841
all 11842
+ 259 17
+ 11844 1
= 11845 5
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
imp 11852 89
imp 309 11853
imp 11854 89
imp 11855 89
all 11856
+ 572 112
+ 11858 1
= 11859 5
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 351 11864
imp 11865 89
imp 11866 89
imp 309 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
spec 361 113 1780
spec 11872 5 11873
imp 789 258
imp 1217 11875
all 11876
all 11877
imp 11878 89
imp 1271 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 756 707
imp 740 11888
all 11889
all 11890
imp 11891 89
all 11892
imp 1500 348
imp 309 11894
all 11895
imp 789 707
imp 1217 11897
all 11898
all 11899
imp 11900 89
all 11901
imp 11902 89
imp 4940 11903
imp 11896 11904
imp 309 11905
= 1783 5
imp 11907 89
all 11908
imp 11909 89
imp 11150 707
imp 571 11911
all 11912
all 11913
imp 11914 89
all 11915
imp 11916 89
imp 11910 11917
imp 351 11918
imp 309 11919
all 11920
= 2000 581
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 578 11926
imp 11927 89
imp 11928 707
imp 571 11929
all 11930
all 11931
imp 11932 89
all 11933
imp 11934 89
imp 3430 11935
imp 351 11936
imp 309 11937
all 11938
all 11939
spec 720 127 1780
spec 11940 112 11941
spec 11921 17 11942
spec 11906 1 11943
mp 309 11944 1780
mp 11843 11945 1780
= 1445 11844
imp 11947 89
all 11948
imp 11949 89
= 2802 11858
imp 11951 89
all 11952
imp 11953 89
imp 11863 4940
imp 11954 11955
= 1783 17
imp 11957 89
all 11958
imp 11959 89
imp 108 11910
imp 11960 11961
all 11962
spec 125 127 1780
spec 11963 8311 11964
spec 11956 1 11965
= 8311 8311
spec 11948 5 1780
refl 8311
law 11969
mp 11967 11968 11970
intro 11971
mp 11950 11966 11972
mp 11849 11973 1780
mp 3717 11946 11974
imp 11150 258
imp 1370 11976
all 11977
all 11978
imp 11979 89
imp 6303 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
s 5660
= 619 11989
imp 11990 89
all 11991
imp 11992 89
* 1 11989
+ 11994 127
= 5 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
= 127 10806
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 10804 12007
imp 12008 89
= 112 10806
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 10804 12014
imp 12015 89
imp 12009 12016
imp 1217 12017
all 12018
all 12019
imp 12020 89
imp 12002 12021
imp 12022 89
imp 12023 89
all 12024
imp 1500 476
imp 309 12026
all 12027
imp 1999 557
imp 309 12029
all 12030
* 846 127
s 12032
= 169 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 17
= 5 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
= 259 581
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 578 12051
imp 12052 89
imp 12053 595
imp 1370 12054
all 12055
all 12056
imp 12057 89
imp 12046 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 344 12063
imp 12031 12064
imp 553 12065
imp 344 432
imp 309 12067
all 12068
= 5 9006
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 9005 12074
imp 12075 89
= 572 749
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 746 12081
imp 12082 89
= 112 749
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
imp 746 12088
imp 12089 89
imp 12083 12090
imp 571 12091
all 12092
all 12093
imp 12094 89
imp 12076 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 428 12100
imp 12069 12101
imp 424 12102
all 12103
spec 611 1 1780
spec 610 5 12105
spec 12104 112 12106
spec 12066 17 12107
mp 305 12108 1780
mp 12028 12109 1780
= 11859 17
imp 12111 89
all 12112
imp 12113 89
= 113 11858
imp 12115 89
all 12116
imp 12117 89
+ 579 127
= 128 12119
imp 12120 89
all 12121
imp 12122 89
+ 12119 1
= 12124 5
imp 12125 89
all 12126
imp 12127 89
imp 12128 692
imp 12123 12129
spec 9304 11844 9305
spec 12130 5 12131
+ 17 259
= 12133 11844
spec 12116 259 1780
spec 6813 259 6814
mp 12134 12135 12136
intro 12137
mp 12118 12132 12138
mp 12114 12139 1780
mp 117 12110 12140
imp 11173 258
imp 2142 12142
all 12143
all 12144
imp 12145 89
imp 6852 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
spec 12152 1 1780
imp 789 12016
imp 1217 12156
all 12157
all 12158
imp 12159 89
imp 12002 12160
imp 12161 89
spec 11983 17 1780
mp 12002 1780 1780
= 259 11077
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 11075 12169
imp 12170 89
= 127 11077
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 11075 12176
imp 12177 89
imp 12171 12178
imp 4325 12179
= 259 749
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 746 12185
imp 12186 89
imp 12083 12187
imp 2142 12188
all 12189
spec 12190 5 1780
spec 12180 1 12191
mp 1217 12192 1780
* 363 780
s 12194
= 7 12195
imp 12196 89
all 12197
imp 12198 89
* 1 12195
+ 12200 5
= 1453 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12199 12206
imp 12207 89
imp 12208 12171
imp 4325 12209
imp 11173 12083
imp 2142 12211
all 12212
spec 12213 5 1780
spec 12210 1 12214
mp 1217 12215 1780
mp 789 12216 1780
mp 12009 12193 12217
intro 12218
intro 12219
gen 12220
gen 12221
mp 12159 12164 12222
intro 12223
mp 12162 12163 12224
intro 12225
mp 11985 12155 12226
intro 12227
intro 12228
mp 12020 1780 1780
intro 12230
intro 12231
mp 12022 1780 12232
intro 12233
dne 12234
mp 12020 12229 12235
intro 12236
intro 12164
intro 12238
mp 12022 1780 12239
intro 12240
dne 12241
mp 12002 12237 12242
intro 12243
mp 12023 12244 1780
mp 12154 1780 12245
intro 12246
gen 12247
mp 12025 12141 12248
intro 12249
dne 12250
mp 11988 1780 12251
intro 12252
gen 12253
mp 11893 11975 12254
intro 12255
dne 12256
intro 12257
mp 11849 1780 1780
intro 12259
intro 12260
mp 11851 1780 12261
intro 12262
dne 12263
mp 11849 12258 12264
intro 12265
mp 11843 1780 1780
intro 12267
intro 12268
mp 11851 1780 12269
intro 12270
dne 12271
mp 11843 12266 12272
intro 12273
mp 11852 1780 1780
intro 12275
intro 12276
mp 11854 1780 12277
intro 12278
dne 12279
mp 11852 12274 12280
intro 12281
mp 309 1780 1780
intro 12283
intro 12284
mp 11854 1780 12285
intro 12286
dne 12287
mp 309 12282 12288
intro 12289
mp 11855 12290 1780
mp 11887 1780 12291
intro 12292
gen 12293
mp 11857 11874 12294
intro 12295
dne 12296
gen 12297
gen 12298
gen 12299
gen 12300
mp 773 11840 12301
intro 12302
imp 756 12016
imp 9688 12304
all 12305
all 12306
imp 12307 89
all 12308
imp 12309 89
imp 344 12310
all 12311
spec 12311 5 1780
mp 5316 12313 5370
intro 12314
= 169 618
imp 12316 89
all 12317
imp 12318 89
imp 12319 12304
all 12320
all 12321
imp 12322 89
all 12323
imp 12324 89
imp 483 12325
imp 12311 12326
all 12327
= 2 17
imp 12329 89
all 12330
imp 12331 89
imp 243 708
all 12333
all 12334
imp 12335 89
all 12336
imp 12337 89
imp 12332 12338
ind 12311
= 0 251
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 249 12345
imp 12346 89
imp 10813 12347
imp 243 12348
all 12349
all 12350
spec 12336 0 1780
= 169 17
imp 12353 89
all 12354
imp 12355 89
spec 181 5 1780
= 722 0
imp 12358 89
all 12359
imp 12360 89
imp 97 5195
imp 12361 12362
spec 5204 0 5205
spec 12363 5 12364
mp 243 12365 1780
spec 97 5 1780
mp 12332 12366 12367
mp 12356 12357 12368
intro 12369
dne 12370
intro 12371
intro 12372
gen 12373
gen 12374
mp 12351 12352 12375
intro 12376
intro 12377
mp 12339 12340 12378
mp 344 1780 1780
imp 789 595
imp 4471 12381
all 12382
all 12383
imp 12384 89
all 12385
imp 12386 89
imp 11084 89
all 12388
imp 756 89
all 12390
imp 12391 89
= 780 251
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 249 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
all 12402
spec 400 259 1780
spec 12403 127 12404
spec 12392 5 12405
imp 11150 12090
imp 850 12407
all 12408
all 12409
imp 12410 89
all 12411
imp 12412 89
* 618 259
s 12414
= 169 12415
imp 12416 89
all 12417
imp 12418 89
* 1 12415
+ 12420 17
= 5 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
imp 12187 12090
imp 740 12429
all 12430
all 12431
imp 12432 89
imp 12428 12433
imp 12434 89
imp 12435 89
all 12436
= 59 572
imp 12438 89
all 12439
imp 12440 89
imp 1500 12441
imp 309 12442
all 12443
* 620 572
s 12445
= 169 12446
imp 12447 89
all 12448
imp 12449 89
* 1 12446
+ 12451 17
= 5 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12450 12457
imp 12458 89
= 572 782
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 779 12464
imp 12465 89
= 112 782
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 779 12471
imp 12472 89
imp 12466 12473
imp 1217 12474
all 12475
all 12476
imp 12477 89
imp 12459 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 1500 12483
imp 12444 12484
imp 1431 12485
= 59 579
imp 12487 89
all 12488
imp 12489 89
imp 344 12490
imp 309 12491
all 12492
= 5 11667
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 11666 12498
imp 12499 89
= 579 11143
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 11141 12505
imp 12506 89
= 112 11143
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 11141 12512
imp 12513 89
imp 12507 12514
imp 571 12515
all 12516
all 12517
imp 12518 89
imp 12500 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 1999 12524
imp 12493 12525
imp 2069 12526
all 12527
= 747 581
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 578 12533
imp 12534 89
imp 12535 595
imp 571 12536
all 12537
all 12538
imp 12539 89
imp 567 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 344 12545
imp 560 12546
imp 553 12547
all 12548
all 12549
spec 611 5 1780
spec 12550 112 12551
spec 12528 17 12552
spec 12486 1 12553
mp 424 12554 1780
imp 2104 12441
imp 309 12556
spec 12557 1 1780
mp 309 12558 1780
= 128 572
imp 12560 89
all 12561
imp 12562 89
imp 3717 108
imp 2371 12564
spec 125 1 1780
spec 124 112 12566
spec 12565 259 12567
mp 428 12568 1780
mp 12563 12569 1780
mp 1999 12559 12570
intro 12571
intro 12572
gen 12573
mp 435 12555 12574
= 1783 127
imp 12576 89
all 12577
imp 12578 89
imp 3430 108
imp 11290 12580
spec 124 572 12566
spec 12581 112 12582
* 618 579
s 12584
= 7 12585
imp 12586 89
all 12587
imp 12588 89
* 1 12585
+ 12590 5
= 747 12591
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 12589 12596
imp 12597 89
imp 12598 2193
imp 789 2329
all 12600
imp 11655 2423
all 12602
all 12603
spec 616 572 1780
spec 12604 259 12605
spec 12601 17 12606
spec 12599 1 12607
mp 11084 12608 1780
mp 2104 12583 12609
mp 12579 12610 1780
mp 428 12575 12611
imp 11173 12473
imp 4594 12613
all 12614
all 12615
imp 12616 89
all 12617
imp 12618 89
spec 12617 1 1780
= 5 259
imp 12621 89
= 722 579
imp 12623 89
all 12624
imp 12625 89
= 572 11768
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 11767 12631
imp 12632 89
= 127 11768
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 11767 12638
imp 12639 89
imp 12633 12640
imp 12626 12641
= 259 11143
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 11141 12647
imp 12648 89
imp 12507 12649
imp 1370 12650
all 12651
spec 12652 5 1780
spec 12642 1 12653
mp 740 12654 1780
* 363 1453
s 12656
= 7 12657
imp 12658 89
all 12659
imp 12660 89
* 1 12657
+ 12662 5
= 2000 12663
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 12661 12668
imp 12669 89
imp 12670 12633
imp 12626 12671
imp 11197 12507
imp 1370 12673
all 12674
spec 12675 5 1780
spec 12672 1 12676
mp 740 12677 1780
mp 11150 12678 1780
mp 12187 12655 12679
intro 12680
spec 11292 259 11293
spec 11299 259 11300
mp 850 12683 1780
mp 2906 12682 12684
mp 12622 12685 1780
mp 740 12681 12686
mp 12090 1780 12687
intro 12688
* 6 747
s 12690
= 169 12691
imp 12692 89
all 12693
imp 12694 89
* 1 12691
+ 12696 17
= 127 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12695 12702
imp 12703 89
subst 929 5 259 1780 4714
* 846 780
s 12706
= 7 12707
imp 12708 89
all 12709
imp 12710 89
* 1 12707
+ 12712 5
= 1453 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12711 12718
imp 12719 89
* 2105 747
s 12721
= 7 12722
imp 12723 89
all 12724
imp 12725 89
* 1 12722
+ 12727 5
= 127 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12726 12733
imp 12734 89
= 619 12707
imp 12736 89
all 12737
imp 12738 89
+ 12712 127
= 1453 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12739 12745
imp 12746 89
* 2105 1453
s 12748
= 1501 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 259
= 2000 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
= 7 12749
imp 12763 89
all 12764
imp 12765 89
+ 12754 5
= 2000 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12766 12772
imp 12773 89
imp 12774 3998
imp 12762 12775
* 2194 2000
s 12777
= 169 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 17
= 2006 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
= 7 12778
imp 12792 89
all 12793
imp 12794 89
+ 12783 5
= 2006 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12795 12801
imp 12802 89
imp 12803 104
imp 12791 12804
all 12805
* 363 2006
s 12807
= 169 12808
imp 12809 89
all 12810
imp 12811 89
* 1 12808
+ 12813 17
= 2070 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12812 12819
imp 12820 89
= 7 12808
imp 12822 89
all 12823
imp 12824 89
+ 12813 5
= 2070 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12825 12831
imp 12832 89
imp 12833 104
imp 12821 12834
all 12835
all 12836
= 2143 522
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 520 12842
imp 12843 89
= 2143 674
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 673 12849
imp 12850 89
imp 12851 104
imp 12844 12852
all 12853
all 12854
all 12855
spec 687 780 1780
spec 12856 747 12857
spec 12837 259 12858
spec 12806 112 12859
spec 12776 1 12860
mp 12747 12861 1780
mp 12720 12862 1780
subst 12735 112 1 12863 1780
intro 12864
* 6 1453
s 12866
= 169 12867
imp 12868 89
all 12869
imp 12870 89
* 1 12867
+ 12872 17
= 2000 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12871 12878
imp 12879 89
refl 259
law 12881
subst 9980 259 5 12705 12882
subst 12880 5 259 12883 1780
mp 12720 12865 12884
subst 12704 259 5 12705 12885
mp 12090 1780 12886
intro 12887
mp 12622 12689 12888
intro 12889
dne 12890
intro 12891
intro 12892
gen 12893
gen 12894
mp 12410 12620 12895
intro 12896
intro 12897
mp 12432 1780 1780
intro 12899
intro 12900
mp 12434 1780 12901
intro 12902
dne 12903
mp 12432 12898 12904
intro 12905
mp 12428 1780 1780
intro 12907
intro 12908
mp 12434 1780 12909
intro 12910
dne 12911
mp 12428 12906 12912
intro 12913
mp 12435 12914 1780
mp 12619 1780 12915
intro 12916
gen 12917
mp 12437 12612 12918
intro 12919
dne 12920
mp 12413 1780 12921
intro 12922
gen 12923
mp 12389 12406 12924
intro 12925
dne 12926
mp 12387 1780 12927
intro 12928
gen 12929
mp 12309 12380 12930
intro 12931
dne 12932
intro 12933
= 25 168
imp 12935 89
all 12936
imp 12937 89
imp 186 108
imp 12938 12939
spec 124 193 12566
spec 12940 17 12941
spec 102 1 1780
mp 102 12942 12943
mp 483 12944 1780
mp 344 12934 12945
intro 12946
intro 12947
gen 12948
mp 12328 12379 12949
mp 12312 12315 12950
intro 12951
intro 12952
intro 12953
gen 12954
gen 12955
gen 12956
gen 12957
mp 721 12303 12958
intro 12959
+ 530 5
= 12961 259
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 673 12966
imp 12967 89
+ 530 17
= 12969 259
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 520 12974
imp 12975 89
= 722 12415
imp 12977 89
all 12978
imp 12979 89
* 12415 1
+ 12981 112
= 12982 572
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
= 7 12415
imp 12990 89
all 12991
imp 12992 89
+ 12981 5
= 12994 572
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 969
imp 12989 13002
* 12446 1
+ 13004 17
= 13005 579
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 12450 13010
imp 13011 89
= 7 12446
imp 13013 89
all 13014
imp 13015 89
+ 13004 5
= 13017 579
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13016 13022
imp 13023 89
imp 13024 104
imp 13012 13025
all 13026
= 644 747
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 643 13032
imp 13033 89
= 369 747
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 367 13039
imp 13040 89
imp 13041 104
imp 13034 13042
all 13043
all 13044
spec 663 127 1780
spec 13045 244 13046
spec 13027 5 13047
spec 13003 1 13048
+ 12420 5
= 572 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 12993 13055
imp 13056 89
imp 13057 13001
* 574 1
+ 13059 5
= 13060 579
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 578 13065
imp 13066 89
imp 588 13067
all 13068
= 747 251
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 249 13074
imp 13075 89
= 383 747
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 249 13081
imp 13082 89
imp 13076 13083
all 13084
all 13085
spec 668 127 1780
spec 13086 112 13087
spec 13069 17 13088
spec 13058 5 13089
mp 529 13090 1780
mp 12976 13049 13091
spec 13058 1 13089
mp 681 13093 1780
mp 12968 13092 13094
intro 13095
intro 13096
gen 13097
gen 13098
gen 13099
gen 13100
gen 13101
mp 688 12960 13102
intro 13103
mp 249 1780 1780
intro 13105
intro 13106
mp 257 1780 13107
intro 13108
dne 13109
mp 249 1780 13110
mp 255 1780 1780
intro 13112
intro 13113
mp 257 1780 13114
intro 13115
dne 13116
spec 12971 1 1780
* 488 5
+ 13119 17
= 13120 1
subst 9952 127 251 1780 10354
= 13120 42
= 530 521
spec 66 245 1780
spec 13124 1 13125
refl 383
law 13127
subst 13123 382 250 13126 13128
subst 13121 251 127 13122 13129
mp 384 13118 13130
intro 13131
mp 12973 1780 13132
intro 13133
gen 13134
mp 254 13117 13135
intro 13136
dne 13137
mp 387 13111 13138
intro 13139
intro 13140
gen 13141
gen 13142
gen 13143
gen 13144
mp 669 13104 13145
intro 13146
imp 630 89
all 13148
+ 625 17
= 626 13150
= 5909 6812
imp 13152 4296
spec 10346 17 10347
spec 13153 625 13154
+ 8710 127
= 13156 1
= 572 1
* 620 1
+ 13159 112
+ 8710 112
= 13160 13161
imp 344 969
imp 121 13163
spec 214 5 1780
spec 13164 1 13165
= 722 620
imp 13167 89
all 13168
imp 13169 89
= 619 846
imp 13171 89
all 13172
imp 13173 89
+ 1221 112
= 13175 572
+ 13159 127
= 13177 572
imp 13178 204
imp 13176 13179
imp 13174 13180
= 1501 2105
imp 13182 89
all 13183
imp 13184 89
+ 1374 127
= 13186 579
* 846 1
+ 13188 259
= 13189 579
imp 13190 204
imp 13187 13191
imp 13185 13192
all 13193
= 3501 2194
imp 13195 89
all 13196
imp 13197 89
+ 2163 259
= 13199 747
* 2105 1
+ 13201 17
= 13202 747
imp 13203 204
imp 13200 13204
imp 13198 13205
all 13206
all 13207
= 619 2330
imp 13209 89
all 13210
imp 13211 89
+ 2299 112
= 13213 780
* 2194 1
+ 13215 17
= 13216 780
imp 13217 204
imp 13214 13218
imp 13212 13219
all 13220
all 13221
all 13222
all 10277
spec 638 259 1780
spec 13224 127 13225
spec 13223 17 13226
spec 13208 112 13227
spec 13194 1 13228
spec 13181 5 13229
mp 13170 13230 1780
mp 630 13231 1780
mp 627 13232 1780
mp 108 13166 13233
= 1501 846
imp 13235 89
all 13236
imp 13237 89
= 13156 572
= 13160 572
imp 13240 344
imp 13239 13241
imp 13238 13242
= 3501 2105
imp 13244 89
all 13245
imp 13246 89
+ 1374 259
= 13248 579
+ 13188 127
= 13250 579
imp 13251 204
imp 13249 13252
imp 13247 13253
all 13254
= 2106 2194
imp 13256 89
all 13257
imp 13258 89
+ 2163 572
= 13260 747
imp 13261 13204
imp 13259 13262
all 13263
all 13264
spec 13223 112 13226
spec 13265 17 13266
spec 13255 5 13267
spec 13243 1 13268
mp 624 13269 1780
mp 627 13270 1780
mp 630 13271 1780
mp 204 13234 13272
subst 929 5 1 13273 4714
subst 3439 1 5 13274 3572
refl 13150
law 13276
subst 13162 5 1 13275 13277
= 1 13175
refl 629
law 13280
subst 13279 629 259 1780 13281
subst 13158 629 13150 13278 13282
subst 13157 259 13150 13283 1780
mp 13151 13155 13284
mp 4270 1780 13285
intro 13286
gen 13287
mp 13149 1780 13288
intro 13289
dne 13290
mp 37 1780 13291
intro 13292
gen 13293
mp 647 1780 13294
intro 13295
dne 13296
intro 13297
mp 655 1780 1780
intro 13299
intro 13300
mp 657 1780 13301
intro 13302
dne 13303
mp 655 13298 13304
intro 13305
mp 367 1780 1780
intro 13307
intro 13308
mp 657 1780 13309
intro 13310
dne 13311
mp 367 13306 13312
intro 13313
mp 658 13314 1780
intro 13315
mp 648 1780 1780
intro 13317
intro 13318
mp 650 1780 13319
intro 13320
dne 13321
mp 648 13316 13322
intro 13323
intro 10606
intro 13325
mp 650 1780 13326
intro 13327
dne 13328
mp 643 13324 13329
intro 13330
mp 651 13331 1780
intro 13332
intro 13333
gen 13334
gen 13335
gen 13336
gen 13337
mp 664 13147 13338
intro 13339
s 13156
+ 13341 1
= 13342 13156
imp 13343 89
all 13344
imp 13345 89
spec 181 626 1780
+ 13175 1
= 13348 13156
imp 13349 89
all 13350
imp 13351 89
= 13342 13175
imp 13353 89
all 13354
imp 13355 89
+ 9051 259
s 13357
+ 13358 1
+ 5956 127
= 13359 13360
imp 13361 89
all 13362
imp 13363 89
+ 13360 1
= 13365 5
imp 13366 89
all 13367
imp 13368 89
= 13359 5
imp 13370 89
all 13371
imp 13372 89
imp 13369 13373
imp 13364 13374
* 2105 127
+ 13376 572
s 13377
+ 13378 1
= 13379 17
imp 13380 89
all 13381
imp 13382 89
= 13379 5
imp 13384 89
all 13385
imp 13386 89
imp 108 13387
imp 13383 13388
all 13389
s 626
spec 125 13391 1780
spec 13390 629 13392
spec 13375 626 13393
+ 8710 620
+ 13395 1
= 13396 13175
imp 13397 89
all 13398
imp 13399 89
= 13342 13395
imp 13401 89
all 13402
imp 13403 89
+ 9051 846
= 13359 13405
imp 13406 89
all 13407
imp 13408 89
+ 13405 1
= 13410 5
imp 13411 89
all 13412
imp 13413 89
imp 13414 13373
imp 13409 13415
+ 625 618
spec 13390 13417 13392
spec 13416 629 13418
+ 8710 618
+ 13420 1
= 13421 13395
imp 13422 89
all 13423
imp 13424 89
= 13342 13420
imp 13426 89
all 13427
imp 13428 89
+ 9051 620
= 13359 13430
imp 13431 89
all 13432
imp 13433 89
+ 13430 1
= 13435 5
imp 13436 89
all 13437
imp 13438 89
imp 13439 13373
imp 13434 13440
+ 625 363
spec 13390 13442 13392
spec 13441 13417 13443
= 13391 13442
= 13341 1
imp 13446 13373
spec 110 13391 1780
spec 13447 13442 13448
= 1 13420
addS 625 112
law 13451
refl 13442
law 13453
subst 13450 13442 13391 13452 13454
mp 13445 13449 13455
mp 13429 13444 13456
+ 8710 1
= 13458 8710
imp 13459 89
all 13460
imp 13461 89
+ 9051 1
= 13463 9051
imp 13464 89
all 13465
imp 13466 89
+ 9051 5
= 13435 13468
imp 13469 89
all 13470
imp 13471 89
imp 7142 13472
imp 13467 13473
+ 13376 1
= 13475 13376
imp 13476 89
all 13477
imp 13478 89
+ 13376 17
+ 13480 1
+ 13376 5
= 13481 13482
imp 13483 89
all 13484
imp 13485 89
imp 108 13486
imp 13479 13487
all 13488
+ 11469 1
= 13490 112
imp 13491 89
all 13492
imp 13493 89
+ 11469 17
+ 13495 1
= 13496 135
imp 13497 89
all 13498
imp 13499 89
imp 108 13500
imp 13494 13501
all 13502
all 13503
spec 144 625 1780
spec 13504 625 13505
spec 13489 363 13506
spec 13474 618 13507
spec 92 625 1780
mp 13462 13508 13509
mp 624 13510 1780
mp 13425 13457 13511
mp 13404 13419 13512
+ 1221 1
= 13514 13175
imp 13515 89
all 13516
imp 13517 89
= 13396 1221
imp 13519 89
all 13520
imp 13521 89
= 13410 5956
imp 13523 89
all 13524
imp 13525 89
= 5957 5
imp 13527 89
all 13528
imp 13529 89
imp 13530 13414
imp 13526 13531
+ 13376 2105
+ 13533 1
= 13534 17
imp 13535 89
all 13536
imp 13537 89
= 13534 5
imp 13539 89
all 13540
imp 13541 89
imp 108 13542
imp 13538 13543
all 13544
spec 125 13417 1780
spec 13545 628 13546
spec 13532 629 13547
* 620 168
+ 13549 1
= 13550 1221
imp 13551 89
all 13552
imp 13553 89
= 13396 13549
imp 13555 89
all 13556
imp 13557 89
* 846 363
= 13410 13559
imp 13560 89
all 13561
imp 13562 89
+ 13559 1
= 13564 5
imp 13565 89
all 13566
imp 13567 89
imp 13568 13414
imp 13563 13569
* 618 6
spec 13545 13571 13546
spec 13570 628 13572
= 13417 13571
= 13395 1
imp 13575 13414
spec 110 13417 1780
spec 13576 13571 13577
= 1 13549
mulS 618 5
law 13580
refl 13571
law 13582
subst 13579 13571 13417 13581 13583
mp 13574 13578 13584
mp 13558 13573 13585
= 13564 1374
imp 13587 89
all 13588
imp 13589 89
imp 5195 13590
imp 9050 13591
= 2106 2105
imp 13593 89
all 13594
imp 13595 89
= 5967 2163
imp 13597 89
all 13598
imp 13599 89
imp 108 13600
imp 13596 13601
all 13602
= 2195 112
imp 13604 89
all 13605
imp 13606 89
* 2194 17
+ 13608 1
= 13609 148
imp 13610 89
all 13611
imp 13612 89
imp 108 13613
imp 13607 13614
all 13615
all 13616
spec 157 618 1780
spec 13617 618 13618
spec 13603 6 13619
spec 13592 1 13620
mp 9046 13621 9084
mp 186 13622 1780
mp 13554 13586 13623
mp 13522 13548 13624
= 629 629
spec 13516 17 1780
mp 13626 13627 13281
intro 13628
mp 13518 13625 13629
mp 13400 13513 13630
mp 13356 13394 13631
= 629 626
= 13175 1
imp 13634 13369
spec 110 629 1780
spec 13635 626 13636
= 1 13156
refl 626
law 13639
subst 13638 626 259 1780 13640
subst 13634 259 626 13641 1780
mp 13633 13637 13642
mp 13352 13632 13643
mp 13346 13347 13644
intro 13645
mp 186 13646 9378
intro 13647
dne 13648
intro 13649
intro 13650
intro 13651
gen 13652
gen 13653
gen 13654
gen 13655
gen 13656
gen 13657
mp 639 13340 13658
intro 13659
+ 5 250
= 13661 127
spec 2369 250 1780
* 5 488
+ 17 13664
= 13665 1
spec 5243 250 5244
subst 13666 251 127 13122 13667
mp 13662 13663 13668
intro 13669
mp 2371 1780 13670
intro 13671
gen 13672
mp 254 13117 13673
intro 13674
dne 13675
intro 13676
gen 13677
gen 13678
gen 13679
gen 13680
mp 617 13660 13681
intro 13682
s 10301
* 13684 1
* 12415 17
s 13686
= 13685 13687
imp 13688 89
all 13689
imp 13690 89
imp 985 13691
all 13692
imp 13693 89
all 13694
imp 204 432
imp 309 13696
all 13697
* 6 572
s 13699
* 13700 1
* 11071 17
s 13702
= 13701 13703
imp 13704 89
all 13705
imp 13706 89
imp 483 13707
all 13708
imp 13709 89
all 13710
imp 13711 89
imp 13698 13712
imp 424 13713
spec 502 17 1780
spec 13714 5 13715
mp 553 13716 1780
mp 560 13717 1780
+ 12420 112
= 5 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 12980 13724
imp 13725 89
imp 756 12090
imp 740 13727
all 13728
all 13729
imp 13730 89
imp 13726 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
s 13119
* 487 259
+ 13738 17
* 13737 13739
+ 259 13740
= 13741 522
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 520 13746
imp 13747 89
* 12446 112
s 13749
* 12445 579
+ 13751 127
* 13750 13752
+ 579 13753
= 13754 581
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 578 13759
imp 13760 89
imp 588 13761
imp 571 13762
all 13763
all 13764
imp 13765 89
imp 13748 13766
imp 13767 89
s 382
* 244 127
+ 13770 5
* 13769 13771
+ 127 13772
spec 13734 13773 1780
= 25 487
imp 13775 89
all 13776
imp 13777 89
imp 121 11298
spec 175 5 1780
spec 13779 244 13780
= 128 487
imp 13782 89
all 13783
imp 13784 89
imp 3717 121
imp 3066 13786
spec 6270 112 6271
spec 13787 244 13788
mp 3048 13789 1780
+ 5296 1
= 13791 487
imp 13792 89
all 13793
imp 13794 89
= 128 5296
imp 13796 89
all 13797
imp 13798 89
* 51 259
= 1445 13800
imp 13801 89
all 13802
imp 13803 89
+ 13800 1
= 13805 5
imp 13806 89
all 13807
imp 13808 89
imp 13809 3717
imp 13804 13810
spec 4943 5219 4944
spec 13811 244 13812
= 112 5219
spec 3999 5219 4000
= 1 5296
spec 56 112 1780
refl 5219
law 13818
subst 13816 5219 112 13817 13819
mp 13814 13815 13820
mp 13799 13813 13821
= 13805 625
imp 13823 89
all 13824
imp 13825 89
imp 3717 13826
imp 10190 13827
= 296 620
imp 13829 89
all 13830
imp 13831 89
+ 5208 1
= 13833 1221
imp 13834 89
all 13835
imp 13836 89
imp 108 13837
imp 13832 13838
all 13839
= 13833 148
imp 13841 89
all 13842
imp 13843 89
imp 108 13844
imp 553 13845
all 13846
all 13847
spec 157 51 1780
spec 13848 168 13849
spec 13840 112 13850
spec 13828 112 13851
spec 300 17 1780
mp 10186 13852 13853
mp 2778 13854 3030
mp 13795 13822 13855
mp 13785 13790 13856
mp 13778 13781 13857
mp 520 1780 13858
* 1 13771
+ 13860 127
* 13861 245
+ 13862 5
= 13773 13863
spec 13743 13861 1780
s 530
* 13866 13739
+ 259 13867
* 1 13739
+ 13869 259
* 13870 488
+ 13871 17
= 13868 13872
s 12981
* 12414 572
+ 13875 5
* 13874 13876
+ 572 13877
* 1 13876
+ 13879 572
* 13880 12415
+ 13881 5
= 13878 13882
all 13883
s 13004
* 12445 17
+ 13886 5
* 13885 13887
+ 17 13888
* 1 13887
+ 13890 17
* 13891 12446
+ 13892 5
= 13889 13893
all 13894
all 13895
spec 515 244 1780
spec 13896 127 13897
spec 13884 5 13898
spec 13873 1 13899
mp 13864 13865 13900
intro 13901
mp 13745 13859 13902
intro 13903
mp 13748 1780 13904
= 13059 13753
imp 13906 89
all 13907
imp 13908 89
* 11630 1
= 13910 5
imp 13911 89
all 13912
imp 13913 89
+ 747 5
= 13915 11667
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 11666 13920
imp 13921 89
imp 13914 13922
imp 11674 13923
+ 13875 112
* 13687 13925
= 169 11676
imp 13927 89
all 13928
imp 13929 89
+ 11681 17
= 780 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13930 13936
imp 13937 89
* 11676 1
= 13939 5
imp 13940 89
all 13941
imp 13942 89
+ 780 5
= 13944 13931
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13930 13949
imp 13950 89
imp 13943 13951
imp 13938 13952
all 13953
= 169 12195
imp 13955 89
all 13956
imp 13957 89
+ 12200 17
= 1453 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13958 13964
imp 13965 89
* 12195 1
= 13967 5
imp 13968 89
all 13969
imp 13970 89
+ 1453 5
= 13972 13959
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13958 13977
imp 13978 89
imp 13971 13979
imp 13966 13980
all 13981
all 13982
= 2000 522
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 520 13988
imp 13989 89
+ 2000 5
= 13991 522
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 520 13996
imp 13997 89
imp 534 13998
imp 13990 13999
all 14000
all 14001
all 14002
spec 548 572 1780
spec 14003 259 14004
spec 13983 5 14005
spec 13954 1 14006
spec 13924 13926 14007
mp 588 14008 1780
= 13059 13750
imp 14010 89
all 14011
imp 14012 89
* 846 579
s 14014
* 14015 127
s 14016
= 13910 14017
imp 14018 89
all 14019
imp 14020 89
* 14017 5
= 13910 14022
imp 14023 89
all 14024
imp 14025 89
imp 14021 14026
= 13939 17
imp 14028 89
all 14029
imp 14030 89
= 13939 69
imp 14032 89
all 14033
imp 14034 89
imp 14031 14035
all 14036
spec 329 13684 1780
spec 14037 13687 14038
spec 14027 13925 14039
* 6 579
s 14041
* 14042 1
= 14043 14017
imp 14044 89
all 14045
imp 14046 89
imp 4290 14047
spec 14048 5 1780
mp 571 14049 1780
mp 14013 14040 14050
mp 13909 14009 14051
intro 14052
intro 14053
gen 14054
gen 14055
mp 13765 13905 14056
intro 14057
mp 13768 13774 14058
intro 14059
mp 13736 1780 14060
intro 14061
gen 14062
mp 13695 13718 14063
intro 14064
dne 14065
intro 14066
intro 14067
intro 14068
gen 14069
gen 14070
gen 14071
gen 14072
mp 612 13683 14073
intro 14074
mp 520 1780 1780
intro 14076
intro 14077
mp 528 1780 14078
intro 14079
dne 14080
mp 520 1780 14081
mp 526 1780 1780
intro 14083
intro 14084
mp 528 1780 14085
intro 14086
dne 14087
+ 572 17
= 14089 13719
imp 14090 89
all 14091
imp 14092 89
= 12981 17
imp 14094 89
all 14095
+ 579 112
+ 12451 127
= 14097 14098
imp 14099 89
all 14100
imp 14101 89
* 8 12415
+ 14103 112
= 14089 14104
spec 14100 8 1780
* 18 12446
+ 14107 127
= 6812 14108
* 5 12415
+ 14110 112
= 1 579
refl 572
law 14113
subst 14112 572 14111 1780 14114
* 17 12446
+ 14116 127
+ 14117 1
= 14118 14108
* 12446 5
= 1 14120
refl 12981
law 14122
subst 14121 12981 17 1780 14123
subst 909 17 12981 14124 5110
+ 14117 14120
= 14126 1
* 127 259
* 1 14128
* 5 14128
+ 260 112
+ 14130 14131
+ 5 14132
+ 4743 14133
+ 14129 14134
+ 1 14135
= 1 14108
= 14108 1
+ 14130 260
+ 5 14139
+ 4743 14140
+ 14129 14141
+ 1 14142
+ 14143 112
* 259 572
* 5 14145
* 17 14145
+ 14147 8625
+ 17 14148
+ 1143 14149
+ 14146 14150
+ 5 14151
+ 14152 127
= 14153 1
+ 14142 112
+ 1 14155
+ 14151 127
+ 5 14157
= 14158 8
= 14157 1
+ 14141 112
+ 14129 14161
+ 14150 127
+ 14146 14163
+ 14146 1
= 14164 14165
= 14163 1
+ 14140 112
+ 4743 14168
+ 14149 127
+ 1143 14170
= 14171 4951
= 14170 1
+ 14139 112
+ 5 14174
+ 14148 127
+ 17 14176
= 14177 25
+ 14148 1
+ 8625 1
+ 14147 14180
= 14179 14181
* 572 579
* 112 14183
+ 14184 5
+ 14185 1
+ 14184 8
= 14186 14187
all 14188
spec 23 14130 1780
spec 14189 260 14190
spec 14182 112 14191
refl 14175
law 14193
subst 14178 14174 14132 14192 14194
+ 14149 1
+ 17 14179
= 14196 14197
+ 112 8
= 159 14199
all 14200
spec 23 5 1780
spec 14201 14139 14202
spec 14198 112 14203
subst 14173 14175 14133 14195 14204
refl 14169
law 14206
subst 14172 14168 14133 14205 14207
+ 14150 1
+ 1143 14196
= 14209 14210
+ 4911 5
+ 14212 1
+ 4911 8
= 14213 14214
all 14215
spec 23 4743 1780
spec 14216 14140 14217
spec 14211 112 14218
subst 14167 14169 14134 14208 14219
refl 14162
law 14221
subst 14166 14161 14134 14220 14222
+ 14151 1
+ 14146 14209
= 14224 14225
* 17 14183
+ 14227 5
+ 14228 1
+ 14227 8
= 14229 14230
all 14231
spec 23 14129 1780
spec 14232 14141 14233
spec 14226 112 14234
subst 14160 14162 14135 14223 14235
refl 14156
law 14237
subst 14159 14155 14135 14236 14238
+ 14152 1
+ 5 14224
= 14240 14241
spec 23 1 1780
spec 22 14142 14243
spec 14242 112 14244
subst 14154 14156 14136 14239 14245
= 14108 5909
= 14107 1
+ 14128 259
+ 51 14249
* 13 14250
+ 5 17
+ 14145 572
+ 51 14253
* 14252 14254
= 14255 1
+ 14129 4743
+ 1 14257
+ 14258 14140
+ 14146 1143
+ 5 14260
+ 14261 14149
= 14262 1
+ 14257 14140
+ 1 14264
+ 14260 14149
+ 5 14266
= 14267 8
+ 14260 1
+ 14146 4951
= 14269 14270
spec 14232 4743 14233
spec 14271 14140 14272
refl 14265
law 14274
subst 14268 14264 14142 14273 14275
+ 14261 1
+ 5 14269
= 14277 14278
spec 22 14257 14243
spec 14279 14140 14280
subst 14263 14265 14143 14276 14281
* 1 14250
* 5 14250
+ 14283 14284
* 5 14254
* 17 14254
+ 14286 14287
= 14288 1
+ 14258 14284
+ 14261 14287
= 14291 14277
= 14287 1
* 5 14249
+ 1661 14294
* 17 14253
+ 9726 14296
= 14297 1
+ 5 14294
+ 17 14296
= 14300 25
+ 14145 1
* 17 14302
+ 14147 70
= 14303 14304
* 112 8
+ 148 318
= 14306 14307
all 14308
spec 74 5 1780
spec 14309 14128 14310
spec 14305 259 14311
refl 14299
law 14313
subst 14301 14294 14139 14312 14314
+ 1 14296
= 14297 14316
refl 14295
law 14318
subst 14317 1661 5 8045 14319
subst 14298 14299 14140 14315 14320
* 17 296
+ 9726 70
= 14322 14323
spec 14309 51 14310
spec 14324 14249 14325
subst 14293 14295 14140 14321 14326
refl 14290
law 14328
subst 14292 14284 14140 14327 14329
+ 1 14287
= 14288 14331
= 14286 1
* 1 14249
+ 52 14334
* 5 14253
+ 1661 14336
= 14337 1
+ 1 14334
+ 5 14336
= 14340 8
* 5 14302
+ 14146 59
= 14342 14343
spec 74 1 1780
spec 73 14128 14345
spec 14344 259 14346
refl 14339
law 14348
subst 14341 14334 14257 14347 14349
+ 1 14336
= 14337 14351
spec 53 1 1780
refl 14335
law 14354
subst 14352 52 1 14353 14355
subst 14338 14339 14258 14350 14356
* 5 296
+ 1661 59
= 14358 14359
spec 73 51 14345
spec 14360 14249 14361
subst 14333 14335 14258 14357 14362
refl 14285
law 14364
subst 14332 14283 14258 14363 14365
subst 14289 14290 14259 14330 14366
* 14252 1
+ 59 70
= 14368 14369
spec 80 1 1780
spec 79 5 14371
spec 14370 14250 14372
subst 14256 14285 14259 14367 14373
subst 14256 14259 14143 14282 14374
* 13 12415
* 14252 12446
= 14377 14368
= 12446 1
+ 14249 51
+ 14253 51
= 14381 1
+ 51 259
+ 14128 14383
+ 14145 296
+ 51 14302
= 14385 14386
+ 14183 8
+ 14183 1
+ 5 14389
= 14388 14390
all 14391
spec 34 14128 1780
spec 14392 51 14393
spec 14387 259 14394
+ 14128 8301
+ 572 51
+ 14145 14397
= 14398 14302
+ 1 572
= 2802 14400
spec 15 259 1780
spec 14401 51 14402
refl 14396
law 14404
subst 14399 8301 14383 14403 14405
+ 14253 1
+ 14145 2802
= 14407 14408
+ 14183 5
+ 14410 1
= 14411 14388
all 14412
spec 23 14128 1780
spec 14413 259 14414
spec 14409 51 14415
subst 14382 14396 14384 14406 14416
subst 14382 14384 14250 14395 14417
s 14249
= 1 14381
+ 14249 0
s 14421
+ 14253 0
s 14423
= 14424 193
add0 14249
law 14426
refl 14422
law 14428
subst 14425 14421 14249 14427 14429
addS 14249 0
law 14431
subst 14382 14422 14419 14430 14432
refl 14380
law 14434
subst 14420 14380 14419 14433 14435
= 12446 193
= 12445 1
* 5876 259
* 14383 572
= 14440 1
+ 259 14128
spec 14401 14128 14402
+ 13800 14128
* 51 572
+ 14445 14145
+ 1 14145
= 14446 14447
spec 56 259 1780
refl 14444
law 14450
subst 14448 13800 259 14449 14451
* 14383 1
+ 55 5378
= 14453 14454
spec 5900 127 5901
spec 14455 259 14456
subst 14441 14444 14442 14452 14457
subst 14441 14442 14249 14443 14458
= 12445 4799
= 620 1
= 1 8301
= 8301 1
= 7972 193
add0 127
law 14465
refl 5919
law 14467
subst 14464 5918 127 14466 14468
addS 127 0
law 14470
subst 14463 5919 618 14469 14471
refl 5913
law 14473
subst 14462 5913 618 14472 14474
subst 14461 5913 5876 8304 14475
refl 12414
law 14477
subst 14460 618 5876 14476 14478
subst 14438 14439 14249 14459 14479
refl 12415
law 14481
subst 14437 12414 14249 14480 14482
subst 14379 14419 14380 14436 14483
subst 14379 14380 14250 14418 14484
refl 14376
law 14486
subst 14378 12415 14250 14485 14487
= 14107 12451
spec 5243 1 5244
refl 14103
law 14491
subst 14489 8 13 14490 14492
subst 14248 14376 14251 14488 14493
subst 14248 14251 14143 14375 14494
refl 14104
law 14496
subst 14247 14103 14143 14495 14497
subst 14138 14144 14136 14246 14498
subst 14137 14104 14136 14499 14497
+ 14133 14258
+ 8625 127
+ 14147 14502
+ 17 14503
+ 14504 14261
= 14505 1
+ 4743 14132
+ 14129 14507
+ 1 14508
+ 5 14509
+ 1143 14503
+ 14146 14511
+ 5 14512
+ 17 14513
= 14514 1
+ 5 14508
+ 1 14516
+ 17 14512
+ 5 14518
= 14519 8
= 14518 1
+ 5 14507
+ 14129 14522
+ 17 14511
+ 14146 14524
= 14525 14165
+ 17 4951
+ 1143 25
= 14527 14528
+ 5 113
= 14199 14530
all 14531
spec 34 5 1780
spec 14532 4743 14533
spec 14529 14132 14534
refl 14523
law 14536
subst 14526 14522 14134 14535 14537
+ 17 14165
+ 14146 25
= 14539 14540
spec 14532 14129 14533
spec 14541 14507 14542
subst 14521 14523 14135 14538 14543
refl 14517
law 14545
subst 14520 14516 14135 14544 14546
spec 14532 1 14533
spec 32 14508 14548
subst 14515 14517 14136 14547 14549
+ 14132 14258
+ 5 14551
+ 14503 14261
+ 17 14553
= 14554 25
= 14553 1
+ 4743 14131
+ 14129 14557
+ 1 14558
+ 14130 14559
+ 1143 14502
+ 14146 14561
+ 5 14562
+ 14147 14563
= 14564 1
+ 14130 14558
+ 1 14566
+ 14147 14562
+ 5 14568
= 14569 8
= 14568 1
+ 14130 14557
+ 14129 14572
+ 14147 14561
+ 14146 14574
= 14575 14165
+ 14147 4951
+ 14147 1
+ 1143 14578
= 14577 14579
+ 14184 1
+ 5 14581
= 14187 14582
all 14583
spec 34 14130 1780
spec 14584 4743 14585
spec 14580 14131 14586
refl 14573
law 14588
subst 14576 14572 14507 14587 14589
+ 14147 14165
+ 14146 14578
= 14591 14592
spec 14584 14129 14585
spec 14593 14557 14594
subst 14571 14573 14508 14590 14595
refl 14567
law 14597
subst 14570 14566 14508 14596 14598
+ 14147 8
+ 5 14578
= 14600 14601
spec 14584 1 14585
spec 14602 14558 14603
subst 14565 14567 14509 14599 14604
+ 14131 14258
+ 14130 14606
+ 14502 14261
+ 14147 14608
= 14609 14578
= 14608 1
+ 4743 112
+ 14129 14612
+ 1 14613
+ 260 14614
+ 1143 127
+ 14146 14616
+ 5 14617
+ 8625 14618
= 14619 1
+ 260 14613
+ 1 14621
+ 8625 14617
+ 5 14623
= 14624 8
= 14623 1
+ 260 14612
+ 14129 14627
+ 8625 14616
+ 14146 14629
= 14630 14165
+ 8625 4951
+ 1143 14180
= 14632 14633
+ 10700 8
+ 10700 1
+ 5 14636
= 14635 14637
all 14638
spec 34 260 1780
spec 14639 4743 14640
spec 14634 112 14641
refl 14628
law 14643
subst 14631 14627 14557 14642 14644
+ 8625 14165
+ 14146 14180
= 14646 14647
spec 14639 14129 14640
spec 14648 14612 14649
subst 14626 14628 14558 14645 14650
refl 14622
law 14652
subst 14625 14621 14558 14651 14653
+ 8625 8
+ 5 14180
= 14655 14656
spec 14639 1 14640
spec 14657 14613 14658
subst 14620 14622 14559 14654 14659
+ 112 14258
+ 260 14661
+ 127 14261
+ 8625 14663
= 14664 14180
= 14663 1
+ 112 14257
+ 1 14667
+ 127 14260
+ 5 14669
= 14670 8
= 14669 1
+ 112 4743
+ 14129 14673
+ 127 1143
+ 14146 14675
= 14676 14165
spec 5910 4743 5911
refl 14674
law 14679
subst 14677 14673 14612 14678 14680
+ 127 14165
+ 14146 128
= 14682 14683
+ 259 8
+ 5 1445
= 14685 14686
all 14687
spec 34 112 1780
spec 14688 14129 14689
spec 14684 4743 14690
subst 14672 14674 14613 14681 14691
refl 14668
law 14693
subst 14671 14667 14613 14692 14694
spec 14688 1 14689
spec 8295 14257 14696
subst 14666 14668 14614 14695 14697
refl 14662
law 14699
subst 14665 14661 14614 14698 14700
+ 14502 1
+ 8625 128
= 14702 14703
+ 10700 5
+ 14705 1
= 14706 14635
all 14707
spec 23 260 1780
spec 14708 112 14709
spec 14704 14258 14710
subst 14611 14662 14615 14701 14711
subst 14611 14615 14559 14660 14712
refl 14607
law 14714
subst 14610 14606 14559 14713 14715
+ 14503 1
+ 14147 14702
= 14717 14718
spec 14189 14131 14190
spec 14719 14258 14720
subst 14556 14607 14560 14716 14721
subst 14556 14560 14509 14605 14722
refl 14552
law 14724
subst 14555 14551 14509 14723 14725
+ 14504 1
+ 17 14717
= 14727 14728
spec 14201 14132 14202
spec 14729 14258 14730
subst 14506 14552 14510 14726 14731
subst 14506 14510 14136 14550 14732
+ 14133 12981
+ 14504 14120
= 14735 14727
= 14120 1
* 14250 1
* 14254 5
= 14739 1
* 14249 1
+ 55 14741
* 14253 5
+ 225 14743
= 14744 1
+ 1 14741
+ 5 14743
= 14747 8
= 14743 1
* 14128 1
+ 14750 5378
* 14145 5
+ 14752 3361
= 14753 1
+ 14129 5378
+ 14146 3361
= 14756 14165
= 6801 4799
spec 66 259 1780
spec 14758 1 14759
refl 14755
law 14761
subst 14757 5378 4743 14760 14762
+ 1 3361
= 14753 14764
= 14752 1
* 127 4743
* 259 1143
= 14768 1
* 5735 259
* 260 1
* 5 5378
= 14771 14772
spec 85 127 8196
spec 14773 259 14774
* 5734 259
* 5958 572
= 14777 4799
spec 5379 1 5380
refl 14776
law 14780
subst 14778 5734 5735 14779 14781
= 1 14777
* 3361 1
* 572 59
= 14784 14785
all 14786
spec 86 127 1780
spec 14787 1 14788
spec 8210 259 14789
subst 14783 14776 14767 14790 14781
subst 14769 14776 14770 14782 14791
subst 14769 14770 14129 14775 14792
* 127 5378
* 259 3361
= 14795 5378
refl 14794
law 14797
subst 14796 5378 4743 14760 14798
* 14145 1
* 259 6801
= 14800 14801
spec 14787 259 14788
spec 14802 1 14803
subst 14766 14794 14767 14799 14804
subst 14766 14767 14129 14793 14805
refl 14751
law 14807
subst 14765 14750 14129 14806 14808
subst 14754 14755 14257 14763 14809
* 14253 1
+ 14800 6801
= 14811 14812
* 14410 1
* 14183 1
+ 14815 59
= 14814 14816
all 14817
spec 80 14128 1780
spec 14818 259 14819
spec 14813 1 14820
subst 14749 14751 14257 14810 14821
refl 14746
law 14823
subst 14748 14741 14257 14822 14824
+ 1 14743
= 14744 14826
spec 56 1 1780
refl 14742
law 14829
subst 14827 55 1 14828 14830
subst 14745 14746 14258 14825 14831
* 14254 1
+ 55 14811
= 14833 14834
spec 5900 14249 5901
spec 14835 1 14836
subst 14740 14742 14258 14832 14837
= 14120 64
subst 14839 12415 14250 14485 14123
subst 14737 14738 14258 14838 14840
refl 14734
law 14842
subst 14736 12981 14258 14841 14843
+ 1 14120
= 14126 14845
= 14117 1
= 14117 5909
= 14116 1
= 14116 70
refl 14110
law 14851
subst 14850 12415 14250 14485 14852
subst 14849 14284 14140 14327 14853
refl 14111
law 14855
subst 14848 14110 14140 14854 14856
subst 14847 14168 14133 14205 14857
+ 14111 12981
refl 14859
law 14860
subst 14846 14111 14133 14858 14861
subst 14127 14734 14501 14844 14862
subst 14127 14501 14136 14733 14863
subst 14127 14136 14104 14500 14864
subst 14119 12981 17 14125 14865
subst 14109 14111 572 14115 14866
mp 14105 14106 14867
intro 14868
mp 14102 1780 14869
intro 14870
gen 14871
mp 14096 1780 14872
intro 14873
dne 14874
mp 14093 1780 14875
intro 14876
gen 14877
mp 525 14088 14878
intro 14879
dne 14880
mp 539 14082 14881
intro 14882
intro 14883
intro 14884
gen 14885
gen 14886
gen 14887
gen 14888
gen 14889
mp 549 14075 14890
intro 14891
* 723 953
+ 112 14893
= 14894 1
* 1 1753
* 1 9621
* 112 112
* 17 14898
* 1 14899
+ 17 9621
+ 5 14901
+ 14900 14902
+ 14897 14903
+ 14896 14904
+ 64 14905
* 5 953
+ 14907 112
* 14908 618
+ 14909 17
= 1 14910
= 14910 1
+ 14900 14901
+ 14897 14913
+ 14896 14914
+ 64 14915
+ 14916 5
* 5 5726
* 112 127
* 5 14919
* 127 127
* 112 14921
* 5 14922
+ 112 14919
+ 14923 14924
+ 14920 14925
+ 14918 14926
+ 9609 14927
+ 14928 17
= 14929 1
+ 14915 5
+ 64 14931
+ 14927 17
+ 9609 14933
= 14934 9620
= 14933 1
+ 14914 5
+ 14896 14937
+ 14926 17
+ 14918 14939
+ 14918 1
= 14940 14941
= 14939 1
+ 14913 5
+ 14897 14944
+ 14925 17
+ 14920 14946
+ 14920 1
= 14947 14948
= 14946 1
+ 14901 5
+ 14900 14951
+ 14924 17
+ 14923 14953
+ 14923 1
= 14954 14955
= 14953 1
+ 5 9621
+ 17 14958
+ 112 25
+ 17 113
= 14960 14961
spec 8296 5 8297
spec 14962 9621 14963
+ 9621 5
+ 17 14965
+ 14919 17
+ 112 14967
= 14968 113
+ 14919 1
+ 1 14919
= 14970 14971
spec 15 9621 1780
spec 14972 5 14973
refl 14966
law 14975
subst 14969 14965 14958 14974 14976
+ 14924 1
+ 112 14970
= 14978 14979
spec 8314 9621 8315
spec 14980 5 14981
subst 14957 14966 14959 14977 14982
subst 14957 14959 14902 14964 14983
refl 14952
law 14985
subst 14956 14951 14902 14984 14986
+ 14925 1
+ 14923 14978
= 14988 14989
* 259 259
* 127 14991
* 17 14992
+ 14993 5
+ 14994 1
+ 14993 8
= 14995 14996
all 14997
spec 23 14900 1780
spec 14998 14901 14999
spec 14990 5 15000
subst 14950 14952 14903 14987 15001
refl 14945
law 15003
subst 14949 14944 14903 15002 15004
+ 14926 1
+ 14920 14988
= 15006 15007
* 17 14128
+ 15009 5
+ 15010 1
+ 15009 8
= 15011 15012
all 15013
spec 23 14897 1780
spec 15014 14913 15015
spec 15008 5 15016
subst 14943 14945 14904 15005 15017
refl 14938
law 15019
subst 14942 14937 14904 15018 15020
+ 14927 1
+ 14918 15006
= 15022 15023
* 17 854
+ 15025 5
+ 15026 1
+ 15025 8
= 15027 15028
all 15029
spec 23 14896 1780
spec 15030 14914 15031
spec 15024 5 15032
subst 14936 14938 14905 15021 15033
refl 14932
law 15035
subst 14935 14931 14905 15034 15036
+ 14928 1
+ 9609 15022
= 15038 15039
+ 14965 1
+ 9621 8
= 15041 15042
all 15043
spec 23 64 1780
spec 15044 14915 15045
spec 15040 5 15046
subst 14930 14932 14906 15037 15047
= 14910 42
= 14909 1
+ 14897 17
+ 64 15051
* 15052 5874
+ 14920 112
+ 9609 15054
* 15055 5876
= 15056 1
+ 64 14896
+ 15058 14914
+ 9609 14918
+ 15060 1
+ 9609 14941
= 15061 15062
spec 15044 14896 15045
spec 15063 14914 15064
* 64 5874
* 15051 5874
+ 15066 15067
* 9609 5876
* 15054 5876
+ 15069 15070
= 15071 1
+ 15058 15067
+ 15060 15070
= 15074 15061
= 15070 1
+ 14897 14900
+ 15077 14901
+ 14920 14923
+ 15079 1
+ 14920 14955
= 15080 15081
spec 15014 14900 15015
spec 15082 14901 15083
* 14897 5874
* 17 5874
+ 15085 15086
* 14920 5876
* 112 5876
+ 15088 15089
= 15090 1
+ 15077 15086
+ 15079 15089
= 15093 15080
= 15089 1
+ 9726 9621
+ 4552 14919
= 15097 14971
refl 15096
law 15099
subst 15098 9726 17 9736 15100
spec 9743 112 9749
subst 15095 15096 14901 15101 15102
refl 15092
law 15104
subst 15094 15086 14901 15103 15105
+ 1 15089
= 15090 15107
= 15088 1
* 14897 51
* 14897 112
+ 15110 15111
* 14920 51
* 14920 127
+ 15113 15114
= 15115 1
+ 14897 15111
+ 14920 15114
= 15118 14948
= 15114 1
* 9621 112
* 1 15121
* 14919 127
* 5 15123
= 15124 59
* 14919 1
* 112 5734
= 15126 15127
all 8207
spec 86 17 1780
spec 15129 112 15130
spec 15128 112 15131
refl 15122
law 15133
subst 15125 15121 14899 15132 15134
* 14920 1
* 5 15126
= 15136 15137
spec 85 9621 8196
spec 15138 112 15139
subst 15120 15122 14900 15135 15140
refl 15117
law 15142
subst 15119 15111 14900 15141 15143
+ 1 15114
= 15115 15145
spec 53 14897 1780
refl 15112
law 15148
subst 15146 15110 14897 15147 15149
subst 15116 15117 15077 15144 15150
* 14920 296
+ 15113 15136
= 15152 15153
* 15009 8
* 15009 5
* 15009 1
+ 15156 15157
= 15155 15158
all 15159
spec 74 14897 1780
spec 15160 51 15161
spec 15154 112 15162
subst 15109 15112 15077 15151 15163
refl 15087
law 15165
subst 15108 15085 15077 15164 15166
subst 15091 15092 15078 15106 15167
* 15054 1
+ 15136 318
= 15169 15170
* 15010 1
+ 15157 59
= 15172 15173
all 15174
spec 80 14897 1780
spec 15175 17 15176
spec 15171 5874 15177
subst 15076 15087 15078 15168 15178
subst 15076 15078 14914 15084 15179
refl 15073
law 15181
subst 15075 15067 14914 15180 15182
+ 1 15070
= 15071 15184
= 15069 1
* 64 51
* 64 112
+ 15187 15188
* 9609 51
* 9609 127
+ 15190 15191
= 15192 1
+ 64 15188
+ 9609 15191
= 15195 9620
* 9609 1
* 5 70
= 15197 15198
spec 85 5 8196
spec 15199 112 15200
refl 15194
law 15202
subst 15196 15188 14896 15201 15203
+ 1 15191
= 15192 15205
spec 53 64 1780
refl 15189
law 15208
subst 15206 15187 64 15207 15209
subst 15193 15194 15058 15204 15210
* 9609 296
+ 15190 15197
= 15212 15213
* 9621 8
* 9621 5
* 9621 1
+ 15216 15217
= 15215 15218
all 15219
spec 74 64 1780
spec 15220 51 15221
spec 15214 112 15222
subst 15186 15189 15058 15211 15223
refl 15068
law 15225
subst 15185 15066 15058 15224 15226
subst 15072 15073 15059 15183 15227
* 15055 1
+ 15197 15169
= 15229 15230
* 14965 1
+ 15217 59
= 15232 15233
all 15234
spec 80 64 1780
spec 15235 15051 15236
spec 15231 5874 15237
subst 15057 15068 15059 15228 15238
subst 15057 15059 14916 15065 15239
* 15052 363
* 15055 618
= 15242 15229
refl 15241
law 15244
subst 15243 363 5874 5932 15245
* 1 618
= 14909 15247
= 14908 1
+ 64 14897
+ 15250 17
+ 9609 14920
+ 15252 1
+ 9609 14948
= 15253 15254
spec 15044 14897 15045
spec 15255 17 15256
= 14908 6812
= 14907 1
* 1 14958
* 5 25
+ 9609 59
= 15261 15262
spec 73 5 14345
spec 15263 9621 15264
= 14907 59
= 953 1
= 953 42
spec 5736 17 5737
refl 505
law 15270
subst 15268 413 9621 15269 15271
subst 15267 14965 14958 14974 15272
refl 508
law 15274
subst 15266 505 14958 15273 15275
subst 15259 15260 15250 15265 15276
refl 509
law 15278
subst 15258 508 15250 15277 15279
subst 15249 15251 15052 15257 15280
refl 510
law 15282
subst 15248 509 15052 15281 15283
subst 15050 15241 15053 15246 15284
subst 15050 15053 14916 15240 15285
refl 511
law 15287
subst 15049 510 14916 15286 15288
subst 14912 14917 14906 15048 15289
subst 14911 511 14906 15290 15288
+ 14900 14958
+ 14897 15292
+ 14896 15293
+ 64 15294
+ 17 15295
+ 17 14919
+ 14923 15297
+ 14920 15298
+ 14918 15299
+ 9609 15300
+ 112 15301
= 15302 1
+ 17 15294
+ 64 15304
+ 112 15300
+ 9609 15306
= 15307 9620
= 15306 1
+ 17 15293
+ 14896 15310
+ 112 15299
+ 14918 15312
= 15313 14941
= 15312 1
+ 17 15292
+ 14897 15316
+ 112 15298
+ 14920 15318
= 15319 14948
= 15318 1
+ 14900 14959
+ 112 15297
+ 14923 15323
= 15324 14955
refl 15322
law 15326
subst 15325 14959 14902 14964 15327
+ 112 14955
+ 14923 113
= 15329 15330
spec 8296 14900 8297
spec 15331 14958 15332
subst 15321 15322 14903 15328 15333
refl 15317
law 15335
subst 15320 15316 14903 15334 15336
+ 112 14948
+ 14920 113
= 15338 15339
spec 8296 14897 8297
spec 15340 15292 15341
subst 15315 15317 14904 15337 15342
refl 15311
law 15344
subst 15314 15310 14904 15343 15345
+ 112 14941
+ 14918 113
= 15347 15348
spec 8296 14896 8297
spec 15349 15293 15350
subst 15309 15311 14905 15346 15351
refl 15305
law 15353
subst 15308 15304 14905 15352 15354
+ 112 9620
+ 9609 113
= 15356 15357
spec 8296 64 8297
spec 15358 15294 15359
subst 15303 15305 14906 15355 15360
= 14894 113
= 14893 1
+ 1 1248
+ 51 15364
* 15365 14958
+ 5 1107
+ 51 15367
* 15368 15297
= 15369 1
+ 14896 15077
+ 64 15371
+ 14958 15372
+ 14918 15079
+ 9609 15374
+ 15297 15375
= 15376 1
+ 14900 9621
+ 14897 15378
+ 14896 15379
+ 64 15380
+ 5 15381
+ 14923 14919
+ 14920 15383
+ 14918 15384
+ 9609 15385
+ 17 15386
= 15387 1
+ 5 15380
+ 64 15389
+ 17 15385
+ 9609 15391
= 15392 9620
= 15391 1
+ 5 15379
+ 14896 15395
+ 17 15384
+ 14918 15397
= 15398 14941
= 15397 1
+ 5 15378
+ 14897 15401
+ 17 15383
+ 14920 15403
= 15404 14948
+ 17 14955
+ 14923 25
= 15406 15407
spec 14532 14900 14533
spec 15408 9621 15409
refl 15402
law 15411
subst 15405 15401 15292 15410 15412
+ 17 14948
+ 14920 25
= 15414 15415
spec 14532 14897 14533
spec 15416 15378 15417
subst 15400 15402 15293 15413 15418
refl 15396
law 15420
subst 15399 15395 15293 15419 15421
+ 17 14941
+ 14918 25
= 15423 15424
spec 14532 14896 14533
spec 15425 15379 15426
subst 15394 15396 15294 15422 15427
refl 15390
law 15429
subst 15393 15389 15294 15428 15430
+ 17 9620
+ 9609 25
= 15432 15433
spec 14532 64 14533
spec 15434 15380 15435
subst 15388 15390 15295 15431 15436
+ 9621 15372
+ 5 15438
+ 14919 15375
+ 17 15440
= 15441 25
= 15440 1
+ 9621 15371
+ 64 15444
+ 14919 15374
+ 9609 15446
= 15447 9620
= 15446 1
+ 9621 15077
+ 14896 15450
+ 14919 15079
+ 14918 15452
= 15453 14941
= 15452 1
+ 9621 14900
+ 14897 15456
+ 14919 14923
+ 14920 15458
= 15459 14948
spec 14972 14900 14973
refl 15457
law 15462
subst 15460 15456 15378 15461 15463
+ 14919 14948
+ 14920 14970
= 15465 15466
+ 14128 8
+ 14128 1
+ 5 15469
= 15468 15470
all 15471
spec 34 9621 1780
spec 15472 14897 15473
spec 15467 14900 15474
subst 15455 15457 15379 15464 15475
refl 15451
law 15477
subst 15454 15450 15379 15476 15478
+ 14919 14941
+ 14918 14970
= 15480 15481
spec 15472 14896 15473
spec 15482 15077 15483
subst 15449 15451 15380 15479 15484
refl 15445
law 15486
subst 15448 15444 15380 15485 15487
+ 14919 9620
+ 9609 14970
= 15489 15490
spec 15472 64 15473
spec 15491 15371 15492
subst 15443 15445 15381 15488 15493
refl 15439
law 15495
subst 15442 15438 15381 15494 15496
+ 15297 1
+ 17 14970
= 15498 15499
spec 14201 9621 14202
spec 15500 15372 15501
subst 15377 15439 15382 15497 15502
subst 15377 15382 15295 15437 15503
* 51 14958
* 15364 14958
+ 15505 15506
* 51 15297
* 15367 15297
+ 15508 15509
= 15510 1
+ 14958 15506
+ 15297 15509
= 15513 15498
= 15509 1
+ 14896 14900
+ 15250 15516
+ 14918 14923
+ 15252 15518
= 15519 1
+ 14897 15516
+ 64 15521
+ 14920 15518
+ 9609 15523
= 15524 9620
+ 14920 14941
+ 14918 14948
= 15526 15527
+ 15009 1
+ 5 15529
= 15012 15530
all 15531
spec 34 14897 1780
spec 15532 14896 15533
spec 15528 14900 15534
refl 15522
law 15536
subst 15525 15521 15371 15535 15537
spec 15255 15516 15256
subst 15520 15522 15372 15538 15539
* 1248 14958
+ 15260 15541
* 5 15297
* 1107 15297
+ 15543 15544
= 15545 1
+ 15250 15541
+ 15252 15544
= 15548 15253
= 15544 1
* 1248 5
* 1248 9621
+ 15551 15552
* 1107 17
* 1107 14919
+ 15554 15555
= 15556 1
+ 14896 15552
+ 14918 15555
= 15559 14941
= 15555 1
* 112 9621
* 1 15562
* 127 14919
* 5 15564
= 15565 59
= 15564 1
* 413 112
* 952 127
= 15569 5735
refl 15568
law 15571
subst 15570 413 9621 15269 15572
= 1 15569
* 952 1
* 127 318
= 15575 15576
spec 8211 17 8212
spec 15577 112 15578
subst 15574 15568 15562 15579 15572
subst 15567 15568 15121 15573 15580
subst 15567 15121 14899 15132 15581
refl 15563
law 15583
subst 15566 15562 14899 15582 15584
spec 8195 9621 8197
subst 15561 15563 14900 15585 15586
refl 15558
law 15588
subst 15560 15552 14900 15587 15589
+ 1 15555
= 15556 15591
= 15554 1
* 1 148
* 5 146
= 15595 59
refl 15594
law 15597
subst 15596 148 1753 5738 15598
spec 8195 5 8197
subst 15593 15594 14896 15599 15600
refl 15553
law 15602
subst 15592 15551 14896 15601 15603
subst 15557 15558 15516 15590 15604
* 1107 25
+ 15554 8193
= 15606 15607
* 5172 8
* 5172 5
* 5172 1
+ 15610 15611
= 15609 15612
all 15613
spec 74 1248 1780
spec 15614 5 15615
spec 15608 9621 15616
subst 15550 15553 15516 15605 15617
refl 15547
law 15619
subst 15549 15541 15516 15618 15620
+ 1 15544
= 15545 15622
refl 15542
law 15624
subst 15623 15260 15250 15265 15625
subst 15546 15547 15517 15621 15626
* 15367 1
+ 59 8193
= 15628 15629
spec 79 1248 14371
spec 15630 14958 15631
subst 15515 15542 15517 15627 15632
subst 15515 15517 15372 15540 15633
refl 15512
law 15635
subst 15514 15506 15372 15634 15636
+ 1 15509
= 15510 15638
= 15508 1
* 51 9621
+ 225 15641
* 51 14919
+ 5208 15643
= 15644 1
+ 5 15641
+ 17 15643
= 15647 25
spec 56 9621 1780
refl 15646
law 15650
subst 15648 15641 9621 15649 15651
+ 1 15643
= 15644 15653
refl 15642
law 15655
subst 15654 225 5 5266 15656
subst 15645 15646 14958 15652 15657
* 51 25
+ 5208 55
= 15659 15660
* 51 8
+ 225 55
= 15662 15663
all 15664
spec 74 51 1780
spec 15665 5 15666
spec 15661 9621 15667
subst 15640 15642 14958 15658 15668
refl 15507
law 15670
subst 15639 15505 14958 15669 15671
subst 15511 15512 15373 15637 15672
* 15368 1
+ 55 15628
= 15674 15675
spec 5900 15364 5901
spec 15676 14958 15677
subst 15370 15507 15373 15673 15678
subst 15370 15373 15295 15504 15679
* 15365 505
* 15368 953
= 15682 15674
refl 15681
law 15684
subst 15683 505 14958 15273 15685
* 1 953
= 14893 15687
= 723 1
+ 15364 51
+ 15367 51
= 15691 1
+ 51 1248
+ 1 15693
+ 5 296
+ 51 8
= 15695 15696
spec 34 1 1780
spec 33 51 15698
spec 15697 1248 15699
+ 1248 51
+ 1 15701
+ 1107 51
+ 5 15703
= 15704 8
+ 1107 1
+ 1 1107
= 15706 15707
spec 15 1248 1780
spec 15708 51 15709
refl 15702
law 15711
subst 15705 15701 15693 15710 15712
+ 15367 1
+ 5 15706
= 15714 15715
spec 22 1248 14243
spec 15716 51 15717
subst 15692 15702 15694 15713 15718
subst 15692 15694 15365 15700 15719
s 15364
= 1 15691
+ 15364 0
s 15723
+ 15367 0
s 15725
= 15726 193
add0 15364
law 15728
refl 15724
law 15730
subst 15727 15723 15364 15729 15731
addS 15364 0
law 15733
subst 15692 15724 15721 15732 15734
refl 15690
law 15736
subst 15722 15690 15721 15735 15737
= 723 193
= 625 1
* 5874 1
* 5876 5
= 15742 1
+ 55 318
+ 225 962
= 15745 1
+ 1 318
+ 5 962
= 15748 8
refl 15747
law 15750
subst 15749 318 1248 8200 15751
+ 1 962
= 15745 15753
refl 15744
law 15755
subst 15754 55 1 14828 15756
subst 15746 15747 15364 15752 15757
spec 5896 1 5902
subst 15743 15744 15364 15758 15759
= 625 64
refl 368
law 15762
subst 15761 363 5874 5932 15763
subst 15740 15741 15364 15760 15764
refl 504
law 15766
subst 15739 368 15364 15765 15767
subst 15689 15721 15690 15738 15768
subst 15689 15690 15365 15720 15769
refl 506
law 15771
subst 15688 504 15365 15770 15772
subst 15363 15681 15366 15686 15773
subst 15363 15366 15295 15680 15774
refl 507
law 15776
subst 15362 506 15295 15775 15777
subst 14895 15296 14906 15361 15778
subst 14895 14906 511 15291 15779
gen 15780
gen 15781
gen 15782
gen 15783
mp 516 14892 15784
intro 15785
imp 483 13691
all 15787
imp 15788 89
all 15789
imp 15790 89
imp 204 15791
all 15792
spec 15792 1 1780
spec 92 1 1780
mp 92 15794 15795
intro 15796
imp 367 13691
all 15798
imp 15799 89
all 15800
imp 15801 89
imp 219 15802
imp 15792 15803
all 15804
= 7 0
imp 15806 89
all 15807
imp 15808 89
imp 15809 494
all 15810
imp 15811 89
all 15812
imp 15813 89
imp 97 15814
ind 15792
s 10236
* 15817 1
* 245 0
s 15819
= 15818 15820
imp 15821 89
all 15822
imp 15823 89
imp 15809 15824
all 15825
spec 15812 0 1780
spec 181 1 1780
imp 97 186
imp 243 15829
imp 108 5195
imp 1526 15831
all 15832
spec 125 193 1780
spec 15833 0 15834
spec 15830 1 15835
mp 15809 15836 1780
mp 97 15837 6249
mp 180 15828 15838
intro 15839
dne 15840
intro 15841
gen 15842
mp 15826 15827 15843
intro 15844
intro 15845
mp 15815 15816 15846
spec 12940 5 12941
mp 102 15848 12943
mp 219 15849 1780
mp 204 1780 15850
* 12446 17
s 15852
= 13701 15853
imp 15854 89
all 15855
imp 15856 89
imp 10575 15857
all 15858
imp 15859 89
all 15860
imp 15861 89
* 444 5
= 15863 13874
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
* 574 5
= 15870 13885
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 985 15877
imp 2778 15878
imp 12444 15879
imp 1431 15880
imp 1999 12490
imp 309 15882
all 15883
* 742 5
s 13910
= 15885 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 219 15893
imp 2371 15894
imp 15884 15895
imp 2069 15896
all 15897
= 59 747
imp 15899 89
all 15900
imp 15901 89
imp 428 15902
imp 309 15903
all 15904
* 775 5
* 11750 1
s 15907
= 15906 15908
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 219 15915
imp 439 15916
imp 15905 15917
imp 1849 15918
all 15919
all 15920
spec 460 112 1780
spec 15921 17 15922
spec 15898 17 15923
spec 15881 5 15924
mp 424 15925 1780
mp 435 15926 1780
mp 9421 15927 9449
mp 797 15928 1780
* 14015 17
s 15930
= 14043 15931
imp 15932 89
all 15933
imp 15934 89
imp 10590 15935
all 15936
imp 15937 89
all 15938
imp 15939 89
= 7 846
imp 15941 89
all 15942
imp 15943 89
* 12691 1
* 12722 17
s 15946
= 15945 15947
imp 15948 89
all 15949
imp 15950 89
imp 15944 15951
all 15952
imp 15953 89
all 15954
imp 15955 89
* 127 15931
+ 15957 17
* 14015 15958
s 15959
= 14043 15960
imp 15961 89
all 15962
imp 15963 89
imp 10590 15964
all 15965
* 17 13874
+ 15967 1
spec 15954 15968 1780
* 775 1
= 15970 5
imp 15971 89
all 15972
imp 15973 89
s 14120
* 13750 15975
* 112 15975
+ 15977 5
* 12446 15978
s 15979
= 1 15960
* 14015 1
s 15982
* 127 15983
+ 15984 1
* 14015 15985
s 15986
* 14017 15983
= 15987 15988
* 12722 1
s 15990
* 5 15991
+ 15992 1
* 12722 15993
s 15994
* 12722 5
s 15996
* 15997 15991
= 15995 15998
all 15999
spec 471 12446 1780
spec 16000 112 16001
spec 15989 5 16002
refl 15980
law 16004
subst 15981 15980 15976 16003 16005
imp 9896 89
* 14017 15931
= 14043 16008
imp 16009 89
all 16010
imp 16011 89
* 12722 259
s 16013
= 15970 16014
imp 16015 89
all 16016
imp 16017 89
* 16014 5
= 15970 16019
imp 16020 89
all 16021
imp 16022 89
imp 16018 16023
= 13967 17
imp 16025 89
all 16026
imp 16027 89
= 13967 69
imp 16029 89
all 16030
imp 16031 89
imp 16028 16032
all 16033
* 193 572
s 16035
spec 329 16036 1780
spec 16034 13750 16037
spec 16024 15975 16038
= 15945 16014
imp 16040 89
all 16041
imp 16042 89
imp 4290 16043
spec 16044 1 1780
spec 210 1 1780
spec 209 127 16046
spec 332 1 1780
spec 331 127 16048
mp 10590 16049 1780
mp 1500 16047 16050
mp 16007 16051 1780
mp 961 16045 16052
mp 14047 16039 16053
mp 16012 1780 16054
intro 16055
* 12722 112
s 16057
* 16014 16058
= 15945 16059
imp 16060 89
all 16061
imp 16062 89
subst 3439 1 127 1780 3572
* 846 747
s 16065
* 16066 1
= 16067 5
imp 16068 89
all 16069
imp 16070 89
* 15975 13750
= 1 16008
* 14017 1
* 1 14017
= 16074 16075
spec 66 13750 1780
spec 16076 15975 16077
refl 15976
law 16079
subst 16073 15976 16072 16078 16080
* 11720 1
= 16082 15931
imp 16083 89
all 16084
imp 16085 89
= 16067 16058
imp 16087 89
all 16088
imp 16089 89
* 16058 5
= 16067 16091
imp 16092 89
all 16093
imp 16094 89
imp 16090 16095
* 2105 780
s 16097
* 16098 1
= 16099 17
imp 16100 89
all 16101
imp 16102 89
= 16099 69
imp 16104 89
all 16105
imp 16106 89
imp 16103 16107
all 16108
spec 329 11691 1780
spec 16109 15975 16110
spec 16096 13750 16111
* 11691 17
= 16113 15975
spec 16084 17 1780
mp 16114 16115 1780
intro 16116
mp 16086 16112 16117
subst 16071 16072 15976 16081 16118
subst 16063 127 1 16064 16119
mp 16012 1780 16120
intro 16121
mp 16007 16056 16122
intro 16123
dne 16124
subst 15974 15976 15980 16006 16125
intro 16126
gen 16127
mp 15966 15969 16128
intro 16129
mp 15956 1780 16130
intro 16131
gen 16132
mp 15866 1780 16133
intro 16134
dne 16135
mp 15940 1780 16136
intro 16137
gen 16138
mp 15869 15929 16139
intro 16140
dne 16141
mp 15862 1780 16142
intro 16143
gen 16144
mp 15790 15851 16145
intro 16146
dne 16147
intro 16148
intro 16149
gen 16150
mp 15805 15847 16151
mp 15793 15797 16152
intro 16153
intro 16154
gen 16155
gen 16156
mp 503 15786 16157
intro 16158
* 17 5688
+ 16160 5
* 112 16161
s 16162
= 16163 1
* 17 17
* 5 16165
* 1 16166
+ 5905 9609
+ 16167 16168
+ 51 16169
s 413
* 16171 5688
= 1 16172
= 16172 1
+ 51 9609
+ 51 5905
* 16175 16176
+ 51 9621
* 16178 5722
= 16179 1
+ 16167 9609
+ 16176 16181
* 5 14899
+ 16183 9621
+ 5722 16184
= 16185 1
+ 5905 16181
+ 51 16187
+ 1753 16184
+ 51 16189
= 16190 296
+ 16183 1
+ 1753 16192
+ 1753 1
+ 16183 16194
= 16193 16195
+ 5726 8
+ 5 5727
= 16197 16198
all 16199
spec 34 5905 1780
spec 16200 16167 16201
spec 16196 9609 16202
refl 16188
law 16204
subst 16191 16187 16169 16203 16205
+ 5722 1
+ 51 16194
= 16207 16208
+ 5239 1
= 16210 15696
all 16211
spec 23 51 1780
spec 16212 5905 16213
spec 16209 16181 16214
subst 16186 16188 16170 16206 16215
* 51 16176
* 9609 16176
+ 16217 16218
* 51 5722
* 9621 5722
+ 16220 16221
= 16222 1
+ 16176 16218
+ 5722 16221
= 16225 16207
= 16221 1
+ 9609 16167
spec 9624 16167 9625
* 9609 5905
+ 15190 16230
* 9621 51
* 9621 1753
+ 16232 16233
= 16234 1
+ 9609 16230
+ 9621 16233
= 16237 9622
= 16233 1
* 1 16165
* 5 16240
* 5 14898
* 17 16242
= 16243 1
* 64 16165
spec 15199 16165 15200
* 59 16165
* 69 14898
* 1 14898
= 16248 16249
= 70 5905
spec 66 5 1780
spec 16251 1 16252
refl 16247
law 16254
subst 16250 59 64 16253 16255
= 1 16248
* 148 1
* 112 59
= 16258 16259
all 16260
spec 86 5 1780
spec 16261 1 16262
spec 84 16165 16263
subst 16257 16247 16241 16264 16255
subst 16244 16247 16245 16256 16265
subst 16244 16245 16167 16246 16266
* 17 5905
* 5 16268
* 112 1753
* 17 16270
= 16271 70
= 16270 1
* 5905 17
* 1753 1
* 5 318
= 16275 16276
spec 85 17 8196
spec 16277 17 16278
* 70 17
* 148 112
= 16281 1248
spec 9613 1 9614
refl 16280
law 16284
subst 16282 70 5905 16283 16285
= 1 16281
spec 15129 1 15130
spec 16260 17 16288
subst 16287 16280 16268 16289 16285
subst 16273 16280 16274 16286 16290
subst 16273 16274 16240 16279 16291
refl 16269
law 16293
subst 16272 16268 16240 16292 16294
* 17 318
= 15217 16296
spec 16261 17 16262
spec 16297 5905 16298
subst 16239 16269 16241 16295 16299
subst 16239 16241 16167 16267 16300
refl 16236
law 16302
subst 16238 16230 16167 16301 16303
+ 1 16233
= 16234 16305
spec 53 9609 1780
refl 16231
law 16308
subst 16306 15190 9609 16307 16309
subst 16235 16236 16228 16304 16310
* 9621 296
+ 16232 15217
= 16312 16313
* 14919 8
* 14919 5
+ 16316 15126
= 16315 16317
all 16318
spec 74 9609 1780
spec 16319 51 16320
spec 16314 5905 16321
subst 16227 16231 16228 16311 16322
subst 16227 16228 16181 16229 16323
refl 16224
law 16325
subst 16226 16218 16181 16324 16326
+ 1 16221
= 16222 16328
= 16220 1
* 51 5905
+ 4536 16331
* 51 1753
+ 4536 16333
= 16334 1
+ 51 16331
+ 51 16333
= 16337 296
spec 56 5905 1780
refl 16336
law 16340
subst 16338 16331 5905 16339 16341
+ 1 16333
= 16334 16343
refl 16332
law 16345
subst 16344 4536 51 4537 16346
subst 16335 16336 16176 16342 16347
* 51 296
+ 4536 55
= 16349 16350
spec 15665 51 15666
spec 16351 5905 16352
subst 16330 16332 16176 16348 16353
refl 16219
law 16355
subst 16329 16217 16176 16354 16356
subst 16223 16224 16182 16327 16357
* 16178 1
+ 55 15217
= 16359 16360
spec 5900 9609 5901
spec 16361 16176 16362
subst 16180 16219 16182 16358 16363
subst 16180 16182 16170 16216 16364
* 16175 462
* 16178 5688
= 16367 16359
= 5688 1
+ 5905 51
+ 1 1753
= 16194 16371
spec 15 5905 1780
spec 16372 51 16373
s 5905
= 1 5725
= 5725 1
+ 5905 0
s 16378
= 5749 193
add0 5905
law 16381
refl 16379
law 16383
subst 16380 16378 5905 16382 16384
addS 5905 0
law 16386
subst 16377 16379 16375 16385 16387
refl 16370
law 16389
subst 16376 16370 16375 16388 16390
= 5688 193
refl 462
law 16393
subst 16392 70 5905 16283 16394
subst 16369 16375 16370 16391 16395
subst 16369 16370 16176 16374 16396
refl 16366
law 16398
subst 16368 462 16176 16397 16399
* 1 5688
= 16172 16401
= 16171 1
+ 9609 51
spec 9624 51 9625
s 9609
+ 9621 51
= 1 16407
= 16407 1
+ 9609 0
s 16410
+ 9621 0
s 16412
= 16413 193
add0 9609
law 16415
refl 16411
law 16417
subst 16414 16410 9609 16416 16418
addS 9609 0
law 16420
subst 16409 16411 16406 16419 16421
refl 16404
law 16423
subst 16408 16404 16406 16422 16424
= 16171 193
refl 467
law 16427
subst 16426 69 9609 9615 16428
subst 16403 16406 16404 16425 16429
subst 16403 16404 16175 16405 16430
refl 468
law 16432
subst 16402 467 16175 16431 16433
subst 16174 16366 16177 16400 16434
subst 16174 16177 16170 16365 16435
subst 16173 468 16170 16436 16433
+ 16169 51
+ 1753 9621
+ 16183 16439
+ 16440 51
= 16441 1
+ 51 16168
+ 16167 16443
+ 16183 296
+ 51 16192
= 16445 16446
* 17 14922
+ 16448 8
+ 16448 1
+ 5 16450
= 16449 16451
all 16452
spec 34 16167 1780
spec 16453 51 16454
spec 16447 16168 16455
+ 16168 51
+ 16167 16457
+ 16439 51
+ 16183 16459
= 16460 16192
= 16459 1
+ 5905 16175
+ 1753 296
= 16464 16208
spec 16200 51 16201
spec 16465 9609 16466
+ 5905 16404
+ 1753 16407
= 16469 16194
refl 16468
law 16471
subst 16470 16404 16175 16405 16472
+ 16439 1
+ 1753 9622
= 16474 16475
+ 5726 5
+ 16477 1
= 16478 16197
all 16479
spec 23 5905 1780
spec 16480 9609 16481
spec 16476 51 16482
subst 16462 16468 16463 16473 16483
subst 16462 16463 16443 16467 16484
refl 16458
law 16486
subst 16461 16457 16443 16485 16487
+ 16440 1
+ 16183 16474
= 16489 16490
+ 16448 5
+ 16492 1
= 16493 16449
all 16494
spec 23 16167 1780
spec 16495 16168 16496
spec 16491 51 16497
subst 16442 16458 16444 16488 16498
subst 16442 16444 16170 16456 16499
s 16169
= 1 16441
+ 16169 0
s 16503
+ 16440 0
s 16505
= 16506 193
add0 16169
law 16508
refl 16504
law 16510
subst 16507 16503 16169 16509 16511
addS 16169 0
law 16513
subst 16442 16504 16501 16512 16514
refl 16438
law 16516
subst 16502 16438 16501 16515 16517
= 16163 193
= 16162 1
* 1 9609
+ 16521 5
+ 1 16522
* 17 16523
* 5 9621
+ 16525 17
+ 5 16526
* 112 16527
= 16528 1
* 17 16522
+ 70 16530
* 112 16526
+ 148 16532
= 16533 1
+ 5905 16530
+ 1753 16532
= 16536 16194
= 16532 1
* 17 16521
+ 16539 69
* 112 16525
+ 16541 413
= 16542 1
+ 16167 69
+ 16183 413
= 16545 16192
refl 16544
law 16547
subst 16546 69 9609 9615 16548
= 16542 9734
= 16541 1
* 17 9609
* 1 16552
* 5 15562
= 16554 59
= 15562 1
* 9609 17
spec 16297 17 16298
* 69 17
= 15568 1248
refl 16559
law 16561
subst 16560 69 9609 9615 16562
= 1 15568
* 413 1
* 112 70
= 16565 16566
spec 15129 5 15130
spec 16567 17 16568
subst 16564 16559 16552 16569 16562
subst 16556 16559 16557 16563 16570
subst 16556 16557 16166 16558 16571
refl 16553
law 16573
subst 16555 16552 16166 16572 16574
* 5905 9609
spec 16277 9609 16278
* 70 9609
* 148 9621
= 16579 14897
refl 16578
law 16581
subst 16580 70 5905 16283 16582
= 1 16579
spec 16260 9609 16288
subst 16584 16578 16539 16585 16582
subst 16551 16578 16576 16583 16586
subst 16551 16576 16553 16577 16587
subst 16551 16553 16167 16575 16588
refl 16540
law 16590
subst 16550 16539 16167 16589 16591
subst 16543 16544 16181 16549 16592
+ 16525 1
* 112 16594
+ 16541 318
= 16595 16596
spec 9747 16521 9748
spec 16597 5 16598
subst 16538 16540 16181 16593 16599
refl 16535
law 16601
subst 16537 16530 16181 16600 16602
+ 1 16532
= 16533 16604
refl 16531
law 16606
subst 16605 70 5905 16283 16607
subst 16534 16535 16187 16603 16608
spec 9747 1 9748
spec 14308 16522 16610
subst 16529 16531 16187 16609 16611
subst 16529 16187 16169 16203 16612
= 16162 318
= 16161 1
+ 16522 1
+ 16526 5
= 16617 1
+ 16521 13
+ 16525 8
+ 5 16594
= 16620 16621
* 17 14919
+ 16623 8
+ 16623 1
+ 5 16625
= 16624 16626
all 16627
spec 34 16521 1780
spec 16628 1 16629
spec 16622 5 16630
+ 16521 8
+ 16525 18
= 16633 16594
refl 16632
law 16635
subst 16634 8 13 14490 16636
+ 16526 1
+ 16525 25
= 16638 16639
+ 16623 5
+ 16641 1
= 16642 16624
all 16643
spec 23 16521 1780
spec 16644 5 16645
spec 16640 1 16646
subst 16618 16632 16619 16637 16647
subst 16618 16619 16523 16631 16648
= 16161 13
= 16160 1
* 5 16176
* 17 5722
= 16653 1
+ 5 16521
spec 5243 16521 5244
* 5 5905
+ 1661 16657
* 17 1753
+ 9726 16659
= 16660 1
+ 5 16657
+ 17 16659
= 16663 25
= 16659 1
* 64 17
spec 15199 17 15200
* 59 17
* 69 112
= 16669 1248
refl 16668
law 16671
subst 16670 59 64 16253 16672
= 1 16669
spec 84 17 16263
subst 16674 16668 16657 16675 16672
subst 16665 16668 16666 16673 16676
subst 16665 16666 16521 16667 16677
refl 16662
law 16679
subst 16664 16657 16521 16678 16680
+ 1 16659
= 16660 16682
refl 16658
law 16684
subst 16683 1661 5 8045 16685
subst 16661 16662 16655 16681 16686
spec 14324 5905 14325
subst 16654 16658 16655 16687 16688
subst 16654 16655 16522 16656 16689
= 16160 70
refl 463
law 16692
subst 16691 462 16176 16397 16693
subst 16651 16652 16522 16690 16694
refl 464
law 16696
subst 16650 463 16522 16695 16697
subst 16615 16616 16523 16649 16698
refl 465
law 16700
subst 16614 464 16523 16699 16701
subst 16520 16524 16169 16613 16702
refl 466
law 16704
subst 16519 465 16169 16703 16705
subst 16164 16501 16438 16518 16706
subst 16164 16438 16170 16500 16707
subst 16164 16170 468 16437 16708
gen 16709
gen 16710
gen 16711
mp 472 16159 16712
intro 16713
* 11071 5
* 11691 1
s 16716
= 16715 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
= 58 259
imp 16725 89
all 16726
spec 12443 193 1780
spec 300 1 1780
mp 300 16728 16729
imp 692 186
imp 9688 16731
spec 15833 17 15834
spec 16732 112 16733
+ 193 5
= 16735 17
spec 481 5 1780
+ 6 17
= 16738 1
+ 51 13
+ 168 5
= 1 16741
= 16741 1
+ 6769 5
= 16744 1
+ 51 18
= 16746 296
refl 15696
law 16748
subst 16747 8 13 14490 16749
+ 6769 1
+ 51 25
= 16751 16752
spec 16212 5 16213
spec 16753 1 16754
subst 16745 15696 16740 16750 16755
= 16741 13
refl 7
law 16758
subst 16757 6 5239 5273 16759
subst 16743 16210 16740 16756 16760
subst 16742 7 16740 16761 16759
+ 296 5
spec 16212 1 16213
spec 16211 5 16764
= 16738 42
= 6 1
spec 15 1 1780
spec 14 51 16768
= 1 5242
= 5242 1
s 4198
= 5250 193
add0 1
law 16774
refl 16772
law 16776
subst 16773 4198 1 16775 16777
addS 1 0
law 16779
subst 16771 16772 193 16778 16780
refl 5732
law 16782
subst 16770 5732 193 16781 16783
subst 16767 5732 296 16769 16784
refl 16735
law 16786
subst 16766 193 296 16785 16787
subst 16739 16763 16740 16765 16788
subst 16739 16740 7 16762 16789
subst 16739 7 17 1780 16790
mp 16736 16737 16791
intro 16792
mp 483 16734 16793
mp 6019 16794 1780
mp 985 16730 16795
* 12585 5
s 16082
= 16797 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
* 11071 1
* 11070 11070
* 11070 16807
s 16808
= 16806 16809
imp 16810 89
all 16811
= 296 11070
imp 16813 89
all 16814
imp 16815 89
spec 411 440 1780
= 296 625
imp 16818 89
all 16819
imp 16820 89
imp 309 16821
imp 10190 16822
spec 316 168 1780
spec 16823 259 16824
mp 10186 16825 13853
mp 2069 16826 1780
mp 16816 16817 16827
* 620 747
s 16829
* 16830 5
s 16067
= 16831 16832
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
* 618 12584
* 5650 16840
+ 16841 5
* 12585 16842
= 16843 16798
imp 16844 89
all 16845
imp 16846 89
* 363 11070
* 1680 16848
+ 16849 1
spec 16837 16850 1780
* 11071 16850
* 11691 16849
s 16853
= 16852 16854
spec 16845 16849 1780
= 16843 1
* 11071 16849
+ 16858 16806
* 12585 16841
+ 16860 16797
= 16861 1
+ 16858 16809
* 12584 12584
* 12584 16864
s 16865
+ 16860 16866
= 16867 1
* 573 16849
s 16869
+ 16858 16870
* 11629 16841
s 16872
+ 16860 16873
= 16874 1
+ 11071 573
* 16876 16849
s 16877
+ 12585 11629
* 16879 16841
s 16880
* 1 16841
s 16882
= 16881 16883
= 1 11720
= 11720 1
+ 363 168
* 16887 572
s 16888
+ 618 363
* 16890 579
s 16891
= 16892 1
+ 11070 573
s 16894
= 1 16879
+ 12585 1
+ 12584 1
s 16898
= 16897 16899
spec 11 11070 1780
spec 16900 573 16901
refl 16876
law 16903
subst 16896 16876 16895 16902 16904
= 16892 193
* 16890 1
+ 628 368
= 16907 16908
+ 620 5
* 16910 1
+ 13159 59
= 16911 16912
all 16913
spec 80 363 1780
spec 16914 168 16915
spec 16909 572 16916
refl 16889
law 16918
subst 16906 16888 16894 16917 16919
subst 16893 16895 16876 16905 16920
s 4822
= 11720 16922
+ 363 17
s 16924
= 1 16890
addS 363 17
law 16927
refl 16887
law 16929
subst 16926 16887 16925 16928 16930
= 620 193
+ 618 112
= 1 16933
refl 16924
law 16935
subst 16934 16924 127 1780 16936
refl 618
law 16938
subst 16932 127 16924 16937 16939
subst 14461 16925 16887 16931 16940
refl 11691
law 16942
subst 16923 618 16887 16941 16943
subst 16886 16889 16876 16921 16944
subst 16885 11691 16876 16945 16943
refl 16878
law 16947
subst 16884 16876 11691 16946 16948
+ 16858 16869
s 16950
+ 16860 16872
s 16952
= 16953 193
= 1 16880
* 16879 1
* 12585 1
* 11629 1
+ 16957 16958
= 16956 16959
+ 16830 5
* 16961 1
* 16830 1
+ 16963 59
= 16962 16964
all 16965
spec 80 11071 1780
spec 16966 573 16967
spec 16960 16849 16968
refl 16877
law 16970
subst 16955 16877 16950 16969 16971
refl 16951
law 16973
subst 16954 16950 16877 16972 16974
addS 16858 16869
law 16976
subst 16875 16951 16878 16975 16977
subst 16875 16878 16854 16949 16978
+ 16860 193
= 16867 16980
= 1 16872
= 16872 1
* 168 1680
* 572 16848
* 16984 16985
* 579 16840
* 1 16987
= 16988 16865
* 363 5650
= 1 16990
= 16990 1
* 363 10248
* 363 17
* 618 16994
= 16995 628
refl 16993
law 16997
subst 16996 10248 572 1780 16998
+ 16525 1753
+ 9609 17000
+ 5 17001
= 1 16995
= 16995 1
+ 5 9609
* 5874 17005
* 5876 14901
= 17007 1
+ 17005 17000
+ 14901 1
+ 17 9622
= 17010 17011
spec 14201 9609 14202
spec 17012 17000 17013
* 51 17005
* 112 17005
+ 17015 17016
* 51 14901
* 127 14901
+ 17018 17019
= 17020 1
+ 17005 17016
+ 14901 17019
= 17023 17010
= 17019 1
+ 1753 16525
spec 5729 16525 5730
* 112 9609
+ 148 17028
* 127 9621
+ 146 17030
= 17031 1
+ 1753 17028
+ 5726 17030
= 17034 5727
= 17030 1
* 5 413
* 17 952
= 17038 70
refl 17037
law 17040
subst 17039 413 9621 15269 17041
* 1753 17
* 5726 1
* 17 5734
= 17044 17045
spec 16261 112 16262
spec 17046 17 17047
* 148 17
* 146 112
= 17050 1248
refl 17049
law 17052
subst 17051 148 1753 5738 17053
= 1 17050
* 146 1
* 127 70
= 17056 17057
spec 8211 5 8212
spec 17058 17 17059
subst 17055 17049 17028 17060 17053
subst 17036 17049 17043 17054 17061
subst 17036 17043 17037 17048 17062
subst 17036 17037 16525 17042 17063
refl 17033
law 17065
subst 17035 17028 16525 17064 17066
+ 1 17030
= 17031 17068
refl 17029
law 17070
subst 17069 148 1753 5738 17071
subst 17032 17033 17026 17067 17072
* 127 25
+ 146 5734
= 17074 17075
* 259 8
+ 5958 5378
= 17077 17078
all 17079
spec 74 112 1780
spec 17080 5 17081
spec 17076 9609 17082
subst 17025 17029 17026 17073 17083
subst 17025 17026 17000 17027 17084
refl 17022
law 17086
subst 17024 17016 17000 17085 17087
+ 1 17019
= 17020 17089
= 17018 1
* 51 9609
+ 225 17092
+ 5208 15641
= 17094 1
+ 5 17092
+ 17 15641
= 17097 25
spec 56 9609 1780
refl 17096
law 17100
subst 17098 17092 9609 17099 17101
+ 1 15641
= 17094 17103
refl 17093
law 17105
subst 17104 225 5 5266 17106
subst 17095 17096 17005 17102 17107
spec 15661 9609 15667
subst 17091 17093 17005 17108 17109
refl 17017
law 17111
subst 17090 17015 17005 17110 17112
subst 17021 17022 17009 17088 17113
spec 5896 17005 5902
subst 17008 17017 17009 17114 17115
subst 17008 17009 17002 17014 17116
* 5874 10248
* 5876 16994
= 17119 5894
= 16994 1
* 6769 5
* 5874 17
= 17123 1
+ 225 69
+ 5208 413
= 17126 1
+ 5 69
+ 17 413
= 17129 25
refl 17128
law 17131
subst 17130 69 9609 9615 17132
= 17126 9734
refl 17125
law 17135
subst 17134 225 5 5266 17136
subst 17127 17128 17005 17133 17137
= 15741 15744
spec 5900 17 5901
spec 17139 5 17140
subst 17124 17125 17005 17138 17141
= 16994 5905
refl 10248
law 17144
subst 17143 168 6769 6830 17145
subst 17121 17122 17005 17142 17146
refl 17118
law 17148
subst 17120 10248 17005 17147 17149
* 1 16994
= 16995 17151
subst 17152 363 5874 5932 16998
subst 17004 17118 17006 17150 17153
subst 17004 17006 17002 17117 17154
subst 17003 16993 17002 17155 16998
* 6769 5871
+ 17 5726
* 5874 17158
= 17159 1
+ 9609 16525
+ 5871 17161
+ 9621 16623
+ 17158 17163
= 17164 1
+ 1753 17161
+ 5 17166
+ 5726 17163
+ 17 17168
= 17169 25
= 17168 1
+ 9609 17026
+ 5726 16623
+ 9621 17173
= 17174 9622
refl 17172
law 17176
subst 17175 17026 17000 17027 17177
+ 5726 9622
+ 9621 5727
= 17179 17180
+ 854 8
+ 854 1
+ 5 17183
= 17182 17184
all 17185
spec 34 1753 1780
spec 17186 9609 17187
spec 17181 16525 17188
subst 17171 17172 17001 17178 17189
refl 17167
law 17191
subst 17170 17166 17001 17190 17192
+ 17158 1
+ 17 5727
= 17194 17195
spec 14201 1753 14202
spec 17196 17161 17197
subst 17165 17167 17002 17193 17198
* 51 5871
* 17 5871
+ 17200 17201
* 51 17158
* 112 17158
+ 17203 17204
= 17205 1
+ 5871 17201
+ 17158 17204
= 17208 17194
= 17204 1
+ 69 16659
* 112 5726
+ 413 17212
= 17213 1
+ 9609 16659
+ 9621 17212
= 17216 9622
= 17212 1
* 9609 112
spec 16297 112 16298
* 413 127
= 17221 5735
refl 16669
law 17223
subst 17222 69 9609 9615 17224
= 1 17221
spec 16567 112 16568
subst 17226 16669 16659 17227 17224
subst 17218 16669 17219 17225 17228
subst 17218 17219 16525 17220 17229
refl 17215
law 17231
subst 17217 16659 16525 17230 17232
+ 1 17212
= 17213 17234
refl 17211
law 17236
subst 17235 69 9609 9615 17237
subst 17214 17215 17161 17233 17238
* 112 25
+ 413 318
= 17240 17241
spec 9747 5 9748
spec 17242 1753 17243
subst 17210 17211 17161 17239 17244
refl 17207
law 17246
subst 17209 17201 17161 17245 17247
+ 1 17204
= 17205 17249
= 17203 1
+ 225 16333
* 51 5726
+ 5208 17253
= 17254 1
+ 5 16333
+ 17 17253
= 17257 25
spec 56 1753 1780
refl 17256
law 17260
subst 17258 16333 1753 17259 17261
+ 1 17253
= 17254 17263
refl 17252
law 17265
subst 17264 225 5 5266 17266
subst 17255 17256 5871 17262 17267
spec 15661 1753 15667
subst 17251 17252 5871 17268 17269
refl 17202
law 17271
subst 17250 17200 5871 17270 17272
subst 17206 17207 17162 17248 17273
spec 17139 5871 17140
subst 17160 17202 17162 17274 17275
subst 17160 17162 17002 17199 17276
* 6769 1680
* 5874 5650
= 17279 15741
refl 17278
law 17281
subst 17280 1680 5871 5936 17282
* 1 5650
= 16990 17284
refl 16984
law 17286
subst 17285 168 6769 6830 17287
subst 16992 17278 17157 17283 17288
subst 16992 17157 17002 17277 17289
subst 16992 17002 16993 17156 17290
subst 16992 16993 11070 16999 17291
subst 16991 16984 11070 17292 17287
* 12584 1
= 17294 16865
= 1 16987
= 16987 1
* 572 363
* 17298 11070
* 579 618
* 17300 12584
* 1 12584
= 17301 17302
* 579 1
= 17304 4822
spec 66 572 1780
spec 17305 363 17306
refl 17299
law 17308
subst 17303 17298 11070 17307 17309
= 1 17301
* 17300 1
* 579 628
= 17312 17313
* 1890 1
* 747 59
= 17315 17316
all 17317
spec 86 572 1780
spec 17318 363 17319
spec 17314 11070 17320
subst 17311 17299 16985 17321 17309
subst 17297 17299 16807 17310 17322
refl 16985
law 17324
subst 17296 16985 16807 17323 17325
refl 16808
law 17327
subst 17295 16807 16985 17326 17328
subst 16989 11070 16984 17293 17329
* 5650 1
* 11629 17331
* 16990 17304
= 17332 17333
* 11675 59
* 747 1
* 625 17336
= 17335 17337
all 17338
* 8710 59
* 1221 70
= 17340 17341
all 17342
all 17343
spec 419 168 1780
spec 17344 572 17345
spec 17339 1680 17346
spec 17334 16848 17347
subst 16983 16986 16808 17330 17348
refl 16869
law 17350
subst 16982 16869 16808 17349 17351
refl 16863
law 17353
subst 16981 16808 16869 17352 17354
subst 16868 16871 16854 16979 17355
+ 16860 1
= 16861 17357
refl 16859
law 17359
subst 17358 16806 16809 1780 17360
subst 16862 16863 16854 17356 17361
+ 16841 1
* 12585 17363
+ 16860 16957
= 17364 17365
* 16830 8
+ 16831 16963
= 17367 17368
all 17369
spec 74 11071 1780
spec 17370 16849 17371
spec 17366 1 17372
subst 16857 16859 16854 17362 17373
mp 16855 16856 17374
intro 17375
mp 16847 16851 17376
intro 17377
mp 16839 1780 17378
intro 17379
gen 17380
mp 16812 16828 17381
intro 17382
dne 17383
mp 16805 1780 17384
intro 17385
gen 17386
mp 16727 16796 17387
intro 17388
dne 17389
mp 16724 1780 17390
intro 17391
gen 17392
mp 218 1780 17393
intro 17394
dne 17395
intro 17396
intro 17397
intro 17398
intro 17399
gen 17400
gen 17401
gen 17402
gen 17403
mp 461 16714 17404
intro 17405
* 952 69
= 17407 1
* 112 83
* 112 69
* 127 17410
= 17411 1
* 112 15198
* 146 148
= 1 17414
spec 17058 70 17059
refl 415
law 17417
subst 17415 415 17413 17416 17418
= 17411 5734
= 17410 1
* 17 148
= 1 17422
= 17422 1
= 17422 70
refl 15198
law 17426
subst 17425 70 5905 16283 17427
subst 17424 16657 16521 16678 17428
subst 17423 15198 16521 17429 17427
* 17 64
= 17028 1
* 1 69
= 17037 59
refl 17433
law 17435
subst 17434 69 9609 9615 17436
* 5905 5
spec 16277 5 16278
* 70 5
= 17049 5905
refl 17440
law 17442
subst 17441 70 5905 16283 17443
= 1 17049
spec 16260 5 16288
subst 17445 17440 17431 17446 17443
subst 17432 17440 17438 17444 17447
subst 17432 17438 17433 17439 17448
subst 17432 17433 16521 17437 17449
= 17410 318
refl 83
law 17452
subst 17451 59 64 16253 17453
subst 17421 17431 16521 17450 17454
subst 17421 16521 15198 17430 17455
refl 17409
law 17457
subst 17420 83 15198 17456 17458
subst 17412 17413 415 17419 17459
spec 15577 59 15578
subst 17408 17409 415 17460 17461
gen 17462
gen 17463
gen 17464
gen 17465
mp 420 17406 17466
intro 17467
* 17 16165
s 17469
= 10251 17470
imp 17471 89
all 17472
imp 17473 89
s 59
* 6 17475
= 17476 406
spec 17472 17475 1780
s 64
* 193 17479
* 1 1
* 1 17481
s 17482
= 17480 17483
* 6 5
s 17485
* 11311 17486
= 17487 1
+ 17481 17482
+ 17481 17489
+ 17481 17490
+ 1 17491
+ 1 17492
+ 1 17493
+ 51 17494
+ 51 17495
* 193 193
* 193 17497
s 17498
* 6 6
* 6 17500
s 17501
= 1 17502
= 17502 1
+ 17495 51
+ 404 405
+ 404 17506
+ 404 17507
+ 5 17508
+ 5 17509
+ 5 17510
+ 51 17511
+ 17512 51
= 17513 1
+ 17494 51
+ 51 17515
+ 17511 51
+ 51 17517
= 17518 296
= 17517 1
+ 51 17493
+ 1 17521
spec 15697 17493 15699
+ 17493 51
+ 1 17524
+ 17510 51
+ 5 17526
= 17527 8
= 17526 1
+ 51 17492
+ 1 17530
spec 15697 17492 15699
+ 17492 51
+ 1 17533
+ 17509 51
+ 5 17535
= 17536 8
= 17535 1
+ 51 17491
+ 1 17539
spec 15697 17491 15699
+ 17491 51
+ 1 17542
+ 17508 51
+ 5 17544
= 17545 8
= 17544 1
+ 51 17490
+ 17481 17548
+ 404 296
+ 404 1
+ 51 17551
= 17550 17552
+ 16165 8
+ 16165 1
+ 5 17555
= 17554 17556
all 17557
spec 34 17481 1780
spec 17558 51 17559
spec 17553 17490 17560
+ 17490 51
+ 17481 17562
+ 17507 51
+ 404 17564
= 17565 17551
= 17564 1
+ 51 17489
+ 17481 17568
spec 17553 17489 17560
+ 17489 51
+ 17481 17571
+ 17506 51
+ 404 17573
= 17574 17551
= 17573 1
+ 51 17482
+ 17481 17577
spec 17553 17482 17560
+ 17482 51
+ 17481 17580
+ 405 51
+ 404 17582
= 17583 17551
+ 405 1
+ 1 405
= 17585 17586
spec 15 17482 1780
spec 17587 51 17588
refl 17581
law 17590
subst 17584 17580 17577 17589 17591
+ 17506 1
+ 404 17585
= 17593 17594
+ 16165 5
+ 17596 1
= 17597 17554
all 17598
spec 23 17481 1780
spec 17599 17482 17600
spec 17595 51 17601
subst 17576 17581 17578 17592 17602
subst 17576 17578 17568 17579 17603
refl 17572
law 17605
subst 17575 17571 17568 17604 17606
+ 17507 1
+ 404 17593
= 17608 17609
spec 17599 17489 17600
spec 17610 51 17611
subst 17567 17572 17569 17607 17612
subst 17567 17569 17548 17570 17613
refl 17563
law 17615
subst 17566 17562 17548 17614 17616
+ 17508 1
+ 404 17608
= 17618 17619
spec 17599 17490 17600
spec 17620 51 17621
subst 17547 17563 17549 17617 17622
subst 17547 17549 17539 17561 17623
refl 17543
law 17625
subst 17546 17542 17539 17624 17626
+ 17509 1
+ 5 17618
= 17628 17629
spec 22 17491 14243
spec 17630 51 17631
subst 17538 17543 17540 17627 17632
subst 17538 17540 17530 17541 17633
refl 17534
law 17635
subst 17537 17533 17530 17634 17636
+ 17510 1
+ 5 17628
= 17638 17639
spec 22 17492 14243
spec 17640 51 17641
subst 17529 17534 17531 17637 17642
subst 17529 17531 17521 17532 17643
refl 17525
law 17645
subst 17528 17524 17521 17644 17646
+ 17511 1
+ 5 17638
= 17648 17649
spec 22 17493 14243
spec 17650 51 17651
subst 17520 17525 17522 17647 17652
subst 17520 17522 17495 17523 17653
refl 17516
law 17655
subst 17519 17515 17495 17654 17656
+ 17512 1
+ 51 17648
= 17658 17659
spec 16212 17494 16213
spec 17660 51 17661
subst 17514 17516 17496 17657 17662
s 17495
= 1 17513
+ 17495 0
s 17666
+ 17512 0
s 17668
= 17669 193
add0 17495
law 17671
refl 17667
law 17673
subst 17670 17666 17495 17672 17674
addS 17495 0
law 17676
subst 17514 17667 17664 17675 17677
refl 17505
law 17679
subst 17665 17505 17664 17678 17680
= 17502 193
= 17501 1
+ 1 17481
+ 1 17684
+ 51 17685
* 296 17686
+ 5 404
+ 5 17688
+ 51 17689
* 5239 17690
= 17691 1
+ 1 17490
+ 17686 17693
+ 5 17507
+ 17690 17695
= 17696 1
+ 17685 17693
+ 51 17698
+ 17689 17695
+ 51 17700
= 17701 296
= 17700 1
+ 17684 17693
+ 1 17704
+ 17688 17695
+ 5 17706
= 17707 8
= 17706 1
+ 17481 17693
+ 1 17710
+ 404 17695
+ 5 17712
= 17713 8
+ 404 8
+ 5 17551
= 17715 17716
spec 17558 1 17559
spec 17717 17490 17718
refl 17711
law 17720
subst 17714 17710 17492 17719 17721
+ 17688 1
= 17723 17716
spec 22 17481 14243
spec 17724 17693 17725
subst 17709 17711 17493 17722 17726
refl 17705
law 17728
subst 17708 17704 17493 17727 17729
+ 17689 1
+ 5 17723
= 17731 17732
spec 22 17684 14243
spec 17733 17693 17734
subst 17703 17705 17494 17730 17735
refl 17699
law 17737
subst 17702 17698 17494 17736 17738
+ 17690 1
+ 51 17731
= 17740 17741
spec 16212 17685 16213
spec 17742 17693 17743
subst 17697 17699 17495 17739 17744
* 51 17686
* 1 17686
+ 17746 17747
* 51 17690
* 5 17690
+ 17749 17750
= 17751 1
+ 17686 17747
+ 17690 17750
= 17754 17740
= 17750 1
* 1 17685
+ 52 17757
* 5 17689
+ 1661 17759
= 17760 1
+ 1 17757
+ 5 17759
= 17763 8
= 17759 1
* 1 17684
+ 17481 17766
* 5 17688
+ 404 17768
= 17769 17551
* 5 8
+ 404 59
= 17771 17772
spec 73 1 14345
spec 17773 17481 17774
refl 17767
law 17776
subst 17770 17766 17489 17775 17777
spec 17773 17684 17774
subst 17765 17767 17490 17778 17779
refl 17762
law 17781
subst 17764 17757 17490 17780 17782
+ 1 17759
= 17760 17784
refl 17758
law 17786
subst 17785 52 1 14353 17787
subst 17761 17762 17693 17783 17788
spec 14360 17685 14361
subst 17756 17758 17693 17789 17790
refl 17753
law 17792
subst 17755 17747 17693 17791 17793
+ 1 17750
= 17751 17795
= 17749 1
* 51 17685
+ 4536 17798
* 51 17689
+ 4536 17800
= 17801 1
+ 51 17798
+ 51 17800
= 17804 296
= 17800 1
* 51 17684
+ 55 17807
* 51 17688
+ 225 17809
= 17810 1
+ 1 17807
+ 5 17809
= 17813 8
= 17809 1
* 51 17481
+ 55 17816
* 51 404
+ 225 17818
= 17819 1
+ 1 17816
+ 5 17818
= 17822 8
spec 56 17481 1780
refl 17821
law 17825
subst 17823 17816 17481 17824 17826
+ 1 17818
= 17819 17828
refl 17817
law 17830
subst 17829 55 1 14828 17831
subst 17820 17821 17684 17827 17832
spec 15665 1 15666
spec 15664 17481 17834
subst 17815 17817 17684 17833 17835
refl 17812
law 17837
subst 17814 17807 17684 17836 17838
+ 1 17809
= 17810 17840
refl 17808
law 17842
subst 17841 55 1 14828 17843
subst 17811 17812 17685 17839 17844
spec 15664 17684 17834
subst 17806 17808 17685 17845 17846
refl 17803
law 17848
subst 17805 17798 17685 17847 17849
+ 1 17800
= 17801 17851
refl 17799
law 17853
subst 17852 4536 51 4537 17854
subst 17802 17803 17686 17850 17855
spec 16351 17685 16352
subst 17797 17799 17686 17856 17857
refl 17748
law 17859
subst 17796 17746 17686 17858 17860
subst 17752 17753 17694 17794 17861
spec 5900 1 5901
spec 5899 17686 17863
subst 17692 17748 17694 17862 17864
subst 17692 17694 17495 17745 17865
* 296 17497
* 5239 17500
= 17868 5897
= 17500 1
* 296 296
* 5239 5239
= 17872 1
+ 296 17684
spec 16211 17684 16764
* 1 296
+ 16349 17876
* 51 5239
* 5 5239
+ 17878 17879
= 17880 1
+ 296 17876
+ 5239 17879
= 17883 16210
= 17879 1
+ 52 17481
+ 1661 404
+ 1 404
= 17887 17888
refl 17886
law 17890
subst 17889 52 1 14353 17891
spec 14360 1 14361
subst 17885 17886 17684 17892 17893
refl 17882
law 17895
subst 17884 17876 17684 17894 17896
+ 1 17879
= 17880 17898
= 17878 1
+ 4536 225
= 17901 1
+ 51 55
+ 51 225
= 17904 296
refl 17903
law 17906
subst 17905 55 1 14828 17907
+ 1 225
= 17901 17909
refl 16350
law 17911
subst 17910 4536 51 4537 17912
subst 17902 17903 296 17908 17913
spec 16351 1 16352
subst 17900 16350 296 17914 17915
refl 17877
law 17917
subst 17899 16349 296 17916 17918
subst 17881 17882 17874 17897 17919
spec 5899 296 17863
subst 17873 17877 17874 17920 17921
subst 17873 17874 17686 17875 17922
* 296 193
* 5239 6
= 17925 5897
refl 17924
law 17927
subst 17926 193 296 16785 17928
* 1 6
= 17500 17930
refl 17497
law 17932
subst 17931 193 296 16785 17933
subst 17870 17924 17871 17929 17934
subst 17870 17871 17686 17923 17935
refl 17867
law 17937
subst 17869 17497 17686 17936 17938
* 1 17500
= 17501 17940
refl 17498
law 17942
subst 17941 193 296 16785 17943
subst 17683 17867 17687 17939 17944
subst 17683 17687 17495 17866 17945
refl 17499
law 17947
subst 17682 17498 17495 17946 17948
subst 17504 17664 17505 17681 17949
subst 17504 17505 17496 17663 17950
subst 17503 17499 17496 17951 17948
+ 51 296
+ 51 17684
* 17953 17954
+ 51 5239
+ 51 17688
* 17956 17957
= 17958 1
+ 1 17693
+ 51 17960
+ 17954 17961
+ 5 17695
+ 51 17963
+ 17957 17964
= 17965 1
+ 17684 17961
+ 51 17967
+ 17688 17964
+ 51 17969
= 17970 296
= 17969 1
+ 17481 17961
+ 1 17973
+ 404 17964
+ 5 17975
= 17976 8
= 17975 1
+ 17481 17960
+ 51 17979
+ 404 17963
+ 51 17981
= 17982 296
= 17981 1
spec 17717 17693 17718
subst 17984 17711 17493 17722 17985
refl 17980
law 17987
subst 17983 17979 17493 17986 17988
spec 17553 17960 17560
subst 17978 17980 17521 17989 17990
refl 17974
law 17992
subst 17977 17973 17521 17991 17993
spec 17724 17961 17725
subst 17972 17974 17522 17994 17995
subst 17972 17522 17495 17523 17996
refl 17968
law 17998
subst 17971 17967 17495 17997 17999
+ 17957 1
+ 51 17723
= 18001 18002
spec 16212 17684 16213
spec 18003 17961 18004
subst 17966 17968 17496 18000 18005
* 51 17954
* 296 17954
+ 18007 18008
* 51 17957
* 5239 17957
+ 18010 18011
= 18012 1
+ 17954 18008
+ 17957 18011
= 18015 18001
= 18011 1
+ 1 17489
+ 17954 18018
+ 5 17506
+ 17957 18020
= 18021 1
+ 17684 18018
+ 51 18023
+ 17688 18020
+ 51 18025
= 18026 296
= 18025 1
+ 17481 18018
+ 1 18029
+ 404 18020
+ 5 18031
= 18032 8
spec 17717 17489 17718
refl 18030
law 18035
subst 18033 18029 17693 18034 18036
spec 17724 18018 17725
subst 18028 18030 17960 18037 18038
refl 18024
law 18040
subst 18027 18023 17960 18039 18041
spec 18003 18018 18004
subst 18022 18024 17961 18042 18043
* 1 17954
+ 18007 18045
* 5 17957
+ 18010 18047
= 18048 1
+ 17954 18045
+ 17957 18047
= 18051 18001
= 18047 1
+ 52 17766
+ 1661 17768
= 18055 1
+ 1 17766
+ 5 17768
= 18058 8
refl 18057
law 18060
subst 18059 17766 17489 17775 18061
+ 1 17768
= 18055 18063
refl 18054
law 18065
subst 18064 52 1 14353 18066
subst 18056 18057 18018 18062 18067
spec 14360 17684 14361
subst 18053 18054 18018 18068 18069
refl 18050
law 18071
subst 18052 18045 18018 18070 18072
+ 1 18047
= 18048 18074
= 18010 1
+ 4536 17807
+ 4536 17809
= 18078 1
+ 51 17807
+ 51 17809
= 18081 296
refl 18080
law 18083
subst 18082 17807 17684 17836 18084
= 18078 17840
refl 18077
law 18087
subst 18086 4536 51 4537 18088
subst 18079 18080 17954 18085 18089
spec 16351 17684 16352
subst 18076 18077 17954 18090 18091
refl 18046
law 18093
subst 18075 18007 17954 18092 18094
subst 18049 18050 18019 18073 18095
spec 5899 17954 17863
subst 18017 18046 18019 18096 18097
subst 18017 18019 17961 18044 18098
refl 18014
law 18100
subst 18016 18008 17961 18099 18101
+ 1 18011
= 18012 18103
refl 18009
law 18105
subst 18104 18007 17954 18092 18106
subst 18013 18014 17962 18102 18107
* 17956 1
+ 55 5897
= 18109 18110
spec 5900 296 5901
spec 18111 17954 18112
subst 17959 18009 17962 18108 18113
subst 17959 17962 17496 18006 18114
* 193 1
s 18116
* 17953 18117
* 17956 17486
= 18119 18109
= 17486 1
+ 17684 51
+ 17688 51
= 18123 1
+ 51 17481
+ 1 18125
spec 15697 17481 15699
+ 17481 51
+ 1 18128
+ 404 51
+ 5 18130
= 18131 8
= 17551 17888
spec 15 17481 1780
spec 18133 51 18134
refl 18129
law 18136
subst 18132 18128 18125 18135 18137
spec 17724 51 17725
subst 18124 18129 18126 18138 18139
subst 18124 18126 17954 18127 18140
s 17684
= 1 18123
+ 17684 0
s 18144
+ 17688 0
s 18146
= 18147 193
add0 17684
law 18149
refl 18145
law 18151
subst 18148 18144 17684 18150 18152
addS 17684 0
law 18154
subst 18124 18145 18142 18153 18155
refl 18122
law 18157
subst 18143 18122 18142 18156 18158
= 17486 193
= 17485 1
* 296 1
* 5239 5
= 18163 1
+ 55 17481
+ 225 404
= 18166 17888
refl 18165
law 18168
subst 18167 55 1 14828 18169
spec 5899 1 17863
subst 18164 18165 17684 18170 18171
= 17485 64
refl 18116
law 18174
subst 18173 193 296 16785 18175
subst 18161 18162 17684 18172 18176
refl 18117
law 18178
subst 18160 18116 17684 18177 18179
subst 18121 18142 18122 18159 18180
subst 18121 18122 17954 18141 18181
refl 18118
law 18183
subst 18120 18117 17954 18182 18184
* 1 17486
= 17487 18186
s 193
= 11311 1
+ 296 51
+ 5239 51
= 18191 1
+ 51 5732
+ 51 5242
= 18194 296
refl 18193
law 18196
subst 18195 5732 296 16769 18197
spec 16211 51 16764
subst 18192 18193 17953 18198 18199
s 296
= 1 18191
+ 296 0
s 18203
+ 5239 0
s 18205
= 18206 193
add0 296
law 18208
refl 18204
law 18210
subst 18207 18203 296 18209 18211
addS 296 0
law 18213
subst 18192 18204 18201 18212 18214
refl 18190
law 18216
subst 18202 18190 18201 18215 18217
= 11311 193
refl 18188
law 18220
subst 18219 193 296 16785 18221
subst 18189 18201 18190 18218 18222
subst 18189 18190 17953 18200 18223
* 18188 18117
refl 18225
law 18226
subst 18187 18188 17953 18224 18227
subst 17488 18118 17955 18185 18228
subst 17488 17955 17496 18115 18229
subst 17488 17496 17499 17952 18230
subst 17484 193 5 10555 18231
mp 17477 17478 18232
intro 18233
mp 17474 1780 18234
intro 18235
gen 18236
mp 196 10548 18237
intro 18238
dne 18239
intro 18240
gen 18241
mp 412 17468 18242
intro 18243
spec 198 1 1780
mp 192 18245 10495
intro 18246
gen 18247
mp 403 18244 18248
intro 18249
imp 390 89
all 18251
= 12961 17
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 673 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
* 193 5
spec 380 18263 1780
spec 18262 17 18264
imp 681 89
all 18266
imp 18267 89
spec 18266 1 1780
imp 12968 681
* 441 1
+ 18271 5
= 18272 572
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 10804 18277
imp 18278 89
imp 18279 10813
all 18280
= 383 579
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
imp 249 18286
imp 18287 89
= 579 251
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 249 18293
imp 18294 89
imp 18288 18295
all 18296
all 18297
spec 394 112 1780
spec 18298 17 18299
spec 18281 5 18300
spec 18270 1 18301
mp 390 18302 1780
mp 258 18269 18303
intro 18304
mp 18268 1780 18305
intro 18306
gen 18307
mp 18252 18265 18308
intro 18309
dne 18310
gen 18311
gen 18312
gen 18313
mp 401 18250 18314
intro 18315
mp 389 1780 13107
intro 18317
dne 18318
mp 249 1780 18319
mp 387 1780 1780
intro 18321
intro 18322
mp 389 1780 18323
intro 18324
dne 18325
spec 524 1 1780
= 1 13120
subst 18328 383 127 1780 13128
subst 10227 383 251 13129 18329
mp 252 18327 18330
intro 18331
mp 526 1780 18332
intro 18333
gen 18334
mp 386 18326 18335
intro 18336
dne 18337
mp 255 18320 18338
intro 18339
intro 18340
gen 18341
gen 18342
gen 18343
gen 18344
mp 395 18316 18345
intro 18346
= 369 168
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 367 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 379 18357
all 18358
= 10560 0
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 10559 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
ind 379
+ 58 0
= 18371 0
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 300 18376
imp 18377 89
spec 18367 0 1780
mp 300 1780 16729
* 193 0
+ 18381 0
= 18382 0
spec 18373 0 1780
* 6 0
+ 18385 0
= 18386 1
mul0 193
law 18388
add0 18381
law 18390
subst 18387 18381 0 18389 18391
mp 18383 18384 18392
intro 18393
mp 18375 18380 18394
intro 18395
mp 18378 18379 18396
intro 18397
mp 18369 18370 18398
+ 628 5
= 18400 363
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 10575 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
mp 373 1780 1780
intro 18411
intro 18412
mp 375 1780 18413
intro 18414
dne 18415
+ 13159 5
= 18417 618
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 10590 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
= 6 363
imp 18428 89
= 11013 618
imp 18430 89
all 18431
imp 18432 89
+ 628 168
= 18434 363
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 18433 18439
imp 18440 89
spec 18425 6 1780
imp 5235 89
= 11018 5
imp 18444 89
all 18445
imp 18446 89
imp 18443 18447
imp 5195 18448
spec 210 6 1780
spec 18449 363 18450
mp 12319 18451 1780
mp 18429 18452 1780
mp 18433 1780 18453
+ 368 6
= 18455 168
spec 18436 1 1780
+ 625 168
= 18458 1
s 369
s 13150
= 18461 193
refl 18460
law 18463
subst 18462 369 17 1780 18464
addS 368 5
law 18466
subst 18459 18460 168 18465 18467
mp 18456 18457 18468
intro 18469
mp 18438 18454 18470
intro 18471
mp 18441 18442 18472
intro 18473
mp 18427 1780 18474
intro 18475
+ 628 0
= 18477 363
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 10190 18482
imp 18483 89
spec 18425 0 1780
spec 300 112 1780
mp 10190 1780 18486
* 363 193
+ 18488 0
= 18489 168
spec 18479 193 1780
+ 13571 0
= 18492 1
+ 368 363
= 13417 1
+ 64 1
+ 64 168
= 18496 18497
= 1 618
= 1 168
refl 6
law 18501
subst 18500 6 363 1780 18502
subst 18499 363 6 18503 9637
+ 58 6
refl 18505
law 18506
subst 18498 6 363 18504 18507
subst 18495 18455 168 18468 18508
mulS 363 1
law 18510
add0 18488
law 18512
subst 18493 18488 18494 18511 18513
subst 18493 18494 168 18509 18514
mp 18490 18491 18515
intro 18516
mp 18481 18487 18517
intro 18518
mp 18484 18485 18519
intro 18520
mp 18427 1780 18521
intro 18522
mp 18429 18476 18523
intro 18524
dne 18525
mp 18427 1780 18526
intro 18527
gen 18528
mp 372 18416 18529
intro 18530
dne 18531
intro 18532
mp 375 1780 13309
intro 18534
dne 18535
mp 367 18533 18536
mp 18410 1780 18537
intro 18538
gen 18539
mp 378 1780 18540
intro 18541
dne 18542
intro 18543
gen 18544
mp 18359 18399 18545
gen 18546
mp 381 18347 18547
intro 18548
= 8 363
imp 18550 89
all 18551
imp 18552 89
imp 18553 348
imp 309 18554
all 18555
imp 18556 352
imp 18557 89
imp 18558 89
imp 309 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 360 18564
all 18565
imp 1607 348
imp 309 18567
all 18568
imp 18569 200
imp 18570 89
imp 18571 89
imp 309 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
ind 360
= 59 168
imp 18579 89
all 18580
imp 18581 89
imp 1607 18582
imp 309 18583
all 18584
imp 102 89
imp 18585 18586
imp 18587 89
imp 18588 89
imp 300 18589
imp 18590 89
spec 18575 193 1780
spec 181 0 1780
spec 5357 0 7195
mp 309 18594 1780
mp 1607 18595 1780
mp 1752 18593 18596
intro 18597
dne 18598
intro 18599
intro 18600
gen 18601
mp 18585 1780 18602
mp 102 18603 12943
intro 18604
mp 18588 18380 18605
intro 18606
mp 18591 18592 18607
intro 18608
mp 18577 18578 18609
= 8 618
imp 18611 89
all 18612
imp 18613 89
imp 18614 348
imp 309 18615
all 18616
imp 692 89
imp 18617 18618
imp 18619 89
imp 18620 89
imp 309 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
* 5 168
= 296 18627
imp 18628 89
all 18629
imp 18630 89
* 17 363
= 59 18632
imp 18633 89
all 18634
imp 18635 89
imp 18553 18636
imp 309 18637
all 18638
= 113 18627
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18639 18644
imp 18645 89
imp 18646 89
imp 18631 18647
imp 18648 89
spec 18624 17930 1780
spec 315 6 7589
mp 309 18651 1780
spec 300 5 1780
mp 10515 18652 18653
mp 18631 1780 18654
imp 18500 89
= 70 112
imp 18657 89
all 18658
imp 18659 89
= 70 148
imp 18661 89
all 18662
imp 18663 89
imp 18660 18664
spec 329 1 1780
spec 328 5 18666
spec 18665 168 18667
imp 428 476
imp 309 18669
spec 18670 1 1780
mp 309 18671 1780
spec 331 17 16048
spec 209 168 16046
mp 18553 18674 1780
mp 18656 18675 1780
mp 367 18673 18676
mp 344 18672 18677
mp 348 18668 18678
mp 18636 1780 18679
intro 18680
= 64 18627
spec 18634 5 1780
= 5905 18632
subst 3439 1 168 1780 3572
* 1 363
= 368 18686
spec 66 168 1780
spec 18687 5 18688
subst 18684 168 1 18685 18689
mp 18682 18683 18690
intro 18691
mp 18636 1780 18692
intro 18693
mp 18656 18681 18694
intro 18695
dne 18696
intro 18697
intro 18698
gen 18699
mp 18639 1780 18700
= 8 18627
imp 18702 89
all 18703
imp 18704 89
spec 9304 1 9305
spec 6269 17930 18706
mp 121 18707 1780
spec 339 1 1780
spec 338 6 18709
mp 10515 18710 18653
mp 18705 18708 18711
mp 18643 18701 18712
intro 18713
mp 18646 18655 18714
intro 18715
mp 18649 18650 18716
intro 18717
intro 18718
mp 121 1780 1780
intro 18720
intro 18721
mp 353 1780 18722
intro 18723
dne 18724
mp 121 18719 18725
intro 18726
mp 351 1780 1780
intro 18728
intro 18729
mp 353 1780 18730
intro 18731
dne 18732
mp 351 18727 18733
intro 18734
mp 354 1780 1780
intro 18736
intro 18737
mp 356 1780 18738
intro 18739
dne 18740
mp 354 18735 18741
intro 18742
mp 356 1780 12285
intro 18744
dne 18745
mp 309 18743 18746
intro 18747
mp 357 18748 1780
mp 18626 1780 18749
intro 18750
gen 18751
mp 359 1780 18752
intro 18753
dne 18754
intro 18755
gen 18756
mp 18566 18610 18757
gen 18758
mp 362 18549 18759
intro 18760
+ 9726 1
= 18762 69
imp 18763 89
all 18764
imp 18765 89
= 25 9726
imp 18767 89
all 18768
imp 18769 89
= 113 4552
imp 18771 89
all 18772
imp 18773 89
+ 4552 1
= 18775 5
imp 18776 89
all 18777
imp 18778 89
imp 18779 121
imp 18774 18780
spec 6270 1661 6271
spec 18781 59 18782
= 5 1661
spec 4692 1661 4693
= 1 9726
refl 1661
law 18787
subst 18786 1661 5 8045 18788
mp 18784 18785 18789
mp 18770 18783 18790
= 18775 148
imp 18792 89
all 18793
imp 18794 89
imp 309 18795
imp 9421 18796
all 9427
spec 5009 5 5010
spec 18798 51 18799
spec 18797 1 18800
mp 5316 18801 5370
mp 309 18802 1780
mp 18766 18791 18803
intro 18804
gen 18805
gen 18806
mp 340 18761 18807
intro 18808
+ 5246 1
= 18810 5242
imp 18811 89
all 18812
imp 18813 89
= 8312 18
imp 18815 89
all 18816
imp 18817 89
imp 18818 1833
all 18819
spec 166 5 1780
spec 18820 1 18821
spec 164 51 18822
= 169 5242
imp 18824 89
all 18825
imp 18826 89
= 18810 168
imp 18828 89
all 18829
imp 18830 89
+ 5908 1
= 18832 363
imp 18833 89
all 18834
imp 18835 89
= 18832 5
imp 18837 89
all 18838
imp 18839 89
imp 5195 18840
imp 18836 18841
+ 5913 1
= 18843 17
imp 18844 89
all 18845
imp 18846 89
= 18843 5
imp 18848 89
all 18849
imp 18850 89
imp 108 18851
imp 18847 18852
all 18853
spec 125 5242 1780
spec 18854 6 18855
spec 18842 5732 18856
= 5242 6
imp 5248 18840
spec 110 5242 1780
spec 18859 6 18860
subst 18500 6 5239 5273 18502
subst 5248 5239 6 18862 5245
mp 18858 18861 18863
mp 18831 18857 18864
= 7 5242
imp 18866 89
all 18867
imp 18868 89
imp 186 5195
imp 10235 18870
spec 5204 193 5205
spec 18871 5732 18872
mp 173 18873 1780
= 193 5732
imp 16767 186
spec 110 193 1780
spec 18876 5732 18877
subst 16770 5732 296 16769 16783
subst 16767 296 5732 18879 16785
mp 18875 18878 18880
mp 18869 18874 18881
mp 18827 18865 18882
mp 18814 18823 18883
intro 18884
gen 18885
gen 18886
mp 333 18809 18887
intro 18888
= 5734 413
imp 18890 89
all 18891
imp 18892 89
* 112 64
= 18894 69
spec 18891 64 1780
* 127 9609
= 18897 1
* 318 5
* 962 17
= 18900 5905
refl 18899
law 18902
subst 18901 318 17 1780 18903
= 1 18900
spec 8207 5 8213
subst 18905 18899 18894 18906 18903
subst 18898 18899 69 18904 18907
mp 18895 18896 18908
intro 18909
mp 18893 1780 18910
intro 18911
gen 18912
mp 321 1780 18913
intro 18914
dne 18915
intro 18916
gen 18917
gen 18918
gen 18919
mp 330 18889 18920
intro 18921
+ 4536 1
= 18923 69
imp 18924 89
all 18925
imp 18926 89
= 296 4536
imp 18928 89
all 18929
imp 18930 89
= 18923 5
imp 18932 89
all 18933
imp 18934 89
imp 18935 309
imp 18931 18936
spec 5358 4536 5359
spec 18937 59 18938
= 51 4536
imp 4716 309
spec 110 51 1780
spec 18941 4536 18942
= 1 4536
refl 4536
law 18945
subst 18944 4536 51 4537 18946
mp 18940 18943 18947
mp 18931 18939 18948
= 18923 148
imp 18950 89
all 18951
imp 18952 89
imp 309 18953
imp 553 18954
= 13833 962
imp 18956 89
all 18957
imp 18958 89
imp 108 18959
imp 424 18960
all 18961
spec 13848 5 13849
spec 18962 51 18963
spec 18955 1 18964
mp 305 18965 1780
mp 309 18966 1780
mp 18927 18949 18967
intro 18968
intro 18969
gen 18970
gen 18971
mp 317 18922 18972
intro 18973
gen 10521
mp 301 18974 18975
intro 18976
= 51 232
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 230 18982
imp 18983 89
= 51 251
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 249 18989
imp 18990 89
s 1107
+ 18992 1
= 18993 265
imp 18994 89
all 18995
imp 18996 89
+ 270 1107
= 51 18998
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
imp 18991 19005
imp 243 19006
all 19007
all 19008
imp 18984 89
imp 19009 19010
imp 19011 89
imp 19012 89
imp 18984 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
spec 292 51 1780
s 4536
= 224 19020
imp 19021 89
all 19022
imp 19023 89
* 1 19020
+ 19025 51
= 51 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 19024 19031
imp 19032 89
* 168 51
s 19034
= 7 19035
imp 19036 89
all 19037
imp 19038 89
* 1 19035
+ 19040 5
= 51 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 19039 19046
imp 19047 89
+ 5744 1
* 263 51
s 19050
= 19049 19051
imp 19052 89
all 19053
imp 19054 89
* 1 19051
+ 19056 1753
= 51 19057
imp 19058 89
all 19059
imp 19060 89
imp 19061 89
imp 19055 19062
imp 19063 89
imp 19048 19064
imp 243 19065
all 19066
all 19067
imp 19033 89
imp 19068 19069
imp 19070 89
imp 19071 89
imp 19033 19072
imp 19073 89
spec 19016 51 1780
+ 223 0
= 19076 19020
spec 19022 0 1780
= 19076 1
+ 51 51
= 1 19020
= 19020 1
= 1 19080
= 19080 1
+ 51 0
s 19085
= 19086 193
add0 51
law 19088
refl 19086
law 19090
subst 19087 19085 51 19089 19091
addS 51 0
law 19093
subst 19084 19086 223 19092 19094
refl 19080
law 19096
subst 19083 19080 223 19095 19097
= 19020 193
refl 19020
law 19100
subst 19099 4536 51 4537 19101
subst 19082 223 19080 19098 19102
subst 19081 19020 19080 19103 19101
+ 19080 0
add0 19080
law 19106
= 19076 4198
refl 19076
law 19109
subst 19108 223 19080 19098 19110
subst 19079 19105 19080 19107 19111
subst 19079 19080 19020 19104 19112
mp 19077 19078 19113
intro 19114
mp 19024 1780 19115
* 0 19020
+ 19117 51
= 51 19118
spec 19028 0 1780
= 1 19118
= 19118 1
+ 0 51
spec 3 51 1780
= 19118 5732
= 19117 1
* 0 19080
spec 49 19080 1780
= 19117 48
refl 19117
law 19130
subst 19129 19020 19080 19103 19131
subst 19126 19127 0 19128 19132
refl 19118
law 19134
subst 19125 19117 0 19133 19135
subst 19122 19123 51 19124 19136
subst 19121 19118 51 19137 19135
mp 19119 19120 19138
intro 19139
mp 19030 19116 19140
intro 19141
mp 19033 1780 19142
mp 19068 1780 12375
mp 19033 19144 19142
intro 19145
mp 19071 19143 19146
intro 19147
mp 19074 19075 19148
intro 19149
mp 19018 19019 19150
intro 19151
gen 19152
mp 295 18977 19153
intro 19154
imp 3439 89
spec 209 5 16046
imp 352 344
spec 206 5 1780
spec 19158 1 19159
mp 200 19160 1780
mp 204 19157 19161
subst 3439 1 5 1780 3572
mp 104 4694 19163
mp 108 1780 19164
intro 19165
mp 19156 19162 19166
intro 19167
gen 19168
gen 19169
mp 222 19155 19170
intro 19171
spec 5204 1 5205
spec 15832 5 19173
spec 11292 1 11293
mp 108 19175 1780
mp 187 19176 1780
mp 186 19174 19177
mp 204 19178 1780
mp 12356 12357 19179
intro 19180
dne 19181
intro 19182
intro 19183
gen 19184
gen 19185
mp 215 19172 19186
intro 19187
mp 192 18245 1780
spec 1023 1 1780
+ 618 5
= 19191 1
= 1 133
refl 135
law 19194
subst 19193 135 17 1780 19195
subst 909 17 135 19196 5110
= 19191 128
+ 51 6812
+ 112 193
+ 127 6
= 1 19201
= 19201 1
+ 127 5239
= 19204 1
+ 51 8311
= 19206 296
spec 5910 1 5911
refl 8291
law 19209
subst 19207 113 6812 19208 19210
+ 127 296
+ 51 128
= 19212 19213
spec 14688 51 14689
spec 19214 1 19215
subst 19205 8291 19199 19211 19216
= 19201 128
refl 19200
law 19219
subst 19218 193 296 16785 19220
subst 19203 8290 19199 19217 19221
subst 19202 19200 19199 19222 19220
+ 5874 1
+ 5876 5
= 19225 1
+ 5876 1
= 19227 19213
spec 16212 112 16213
spec 19228 1 19229
subst 19226 8291 19199 19211 19230
= 19191 13
refl 722
law 19233
subst 19232 363 5874 5932 19234
subst 19192 19224 19199 19231 19235
subst 19192 19199 19200 19223 19236
subst 19198 193 5 10555 19237
subst 19192 135 17 19197 19238
mp 1523 19190 19239
intro 19240
mp 1025 1780 19241
intro 19242
gen 19243
mp 196 19189 19244
intro 19245
dne 19246
mp 1526 1780 19247
intro 19248
= 112 113
subst 19250 0 1 7561 8077
subst 1793 25 5 1780 19251
mp 37 1780 19252
intro 19253
dne 19254
mp 1526 1780 19255
intro 19256
mp 192 19249 19257
intro 19258
dne 19259
mp 1526 1780 19260
intro 19261
gen 19262
mp 107 1780 19263
intro 19264
dne 19265
intro 19266
intro 19267
gen 19268
gen 19269
mp 211 19188 19270
intro 19271
= 8 168
imp 19273 89
all 19274
imp 19275 89
imp 1064 19276
all 19277
imp 206 19278
all 19279
imp 97 89
imp 19281 1607
all 19282
ind 206
mp 97 1780 6249
intro 19285
dne 19286
intro 19287
gen 19288
mp 19283 19284 19289
= 25 363
imp 19291 89
all 19292
imp 19293 89
spec 175 1 1780
spec 174 17 19295
imp 18618 428
spec 19297 1 1780
imp 692 10214
spec 175 17 1780
spec 19299 1 19300
mp 121 19301 1780
subst 1530 193 5 10555 19302
mp 1526 1780 19303
intro 19304
mp 352 19298 19305
mp 344 19296 19306
subst 18614 193 5 10555 19307
mp 19294 1780 19308
intro 19309
gen 19310
mp 196 19189 19311
intro 19312
dne 19313
mp 19276 1780 19314
intro 19315
spec 97 6 1780
subst 18553 0 1 7561 19317
mp 19276 1780 19318
intro 19319
mp 192 19316 19320
intro 19321
dne 19322
intro 19323
gen 19324
intro 19325
gen 19326
mp 19280 19290 19327
mp 207 19272 19328
intro 19329
= 193 0
imp 19331 89
= 6 193
imp 19333 89
all 19334
imp 19335 89
imp 19332 19336
imp 198 19337
all 19338
imp 1743 89
= 0 193
imp 19341 89
all 19342
imp 19343 89
imp 19340 19344
ind 198
mp 1743 1780 1983
intro 19347
dne 19348
intro 19349
mp 19345 19346 19350
= 193 193
spec 19334 1 1780
refl 193
law 19354
mp 19352 19353 19355
intro 19356
intro 19357
intro 19358
gen 19359
mp 19339 19351 19360
mp 199 19330 19361
intro 19362
mp 186 19174 1780
spec 110 1 1780
spec 109 5 19365
subst 929 5 1 1780 4714
mp 3439 19366 19367
mp 204 19364 19368
mp 12356 12357 19369
intro 19370
intro 19371
gen 19372
gen 19373
mp 190 19363 19374
intro 19375
nz 1
law 19377
+ 5 193
= 19379 5249
+ 1 6
= 19381 4198
= 6 0
imp 19382 19383
+ 1 168
= 19385 13
= 168 5
imp 19386 19387
all 19388
spec 46 193 1780
spec 19389 0 19390
spec 19384 5 19391
+ 17 6
= 19393 1
= 1 5251
refl 5249
law 19396
subst 19395 5249 5 5255 19397
subst 16743 5 5249 19398 1780
+ 17 5239
= 19400 1
+ 17 296
= 19402 16752
spec 14532 51 14533
spec 19403 1 19404
subst 19401 15696 16740 16750 19405
= 19393 25
refl 19379
law 19408
subst 19407 193 296 16785 19409
subst 19394 15695 16740 19406 19410
subst 19394 16740 7 16762 19411
subst 19394 7 5249 19399 19412
mp 19380 19392 19413
mp 19331 19378 19414
mp 89 1780 19415
intro 19416
gen 19417
mp 179 1780 19418
intro 19419
dne 19420
intro 19421
gen 19422
mp 182 19376 19423
intro 19424
spec 10233 1 1780
= 9834 193
= 1 135
refl 25
law 19429
subst 19428 25 5 1780 19430
subst 929 5 25 19431 4714
= 9834 1
+ 51 42
s 25
= 1 9835
= 9835 1
+ 42 51
+ 5 112
+ 19439 51
= 19440 1
+ 1 6769
spec 15697 17 15699
+ 1 5246
+ 5 5908
= 19445 8
refl 19444
law 19447
subst 19446 5246 6769 6815 19448
+ 19439 1
= 19450 14530
spec 22 17 14243
spec 19451 51 19452
subst 19441 19444 19442 19449 19453
subst 19441 19442 19434 19443 19454
s 42
= 1 19440
+ 42 0
s 19458
+ 19439 0
s 19460
= 19461 193
add0 42
law 19463
refl 19459
law 19465
subst 19462 19458 42 19464 19466
addS 42 0
law 19468
subst 19441 19459 19456 19467 19469
refl 19438
law 19471
subst 19457 19438 19456 19470 19472
= 9835 193
spec 6813 1 6814
refl 19435
law 19476
subst 19474 25 42 19475 19477
subst 19437 19456 19438 19473 19478
subst 19437 19438 19434 19455 19479
subst 19436 19435 19434 19480 19477
+ 5874 5
= 19482 1
+ 51 135
= 19484 296
refl 16752
law 19486
subst 19485 25 42 19475 19487
= 19224 8291
spec 16212 17 16213
spec 19489 1 19490
subst 19483 16752 19434 19488 19491
= 9834 13
refl 169
law 19494
subst 19493 168 6769 6830 19495
subst 19433 16751 19434 19492 19496
subst 19433 19434 19435 19481 19497
subst 19427 25 5 19432 19498
mp 170 19426 19499
intro 19500
mp 10235 1780 19501
intro 19502
gen 19503
mp 107 1780 19504
intro 19505
dne 19506
intro 19507
gen 19508
gen 19509
mp 176 19425 19510
intro 19511
spec 130 1 1780
+ 113 5
= 19514 18
= 8312 113
= 8311 112
imp 19516 19517
= 11845 8
= 11844 5
imp 19519 19520
all 19521
spec 40 113 1780
spec 19522 17 19523
spec 19518 5 19524
+ 8311 17
= 19526 1
+ 1 19439
+ 133 5
= 1 19529
= 19529 1
+ 8253 5
= 19532 1
+ 5 6812
spec 32 112 14548
+ 17 8311
= 19536 25
refl 14530
law 19538
subst 19537 113 6812 19208 19539
+ 8253 1
+ 17 128
= 19541 19542
spec 14201 112 14202
spec 19543 1 19544
subst 19533 14530 19534 19540 19545
subst 19533 19534 19528 19535 19546
= 19529 13
spec 5910 5 5911
refl 159
law 19550
subst 19548 135 19439 19549 19551
subst 19531 19450 19528 19547 19552
subst 19530 159 19528 19553 19551
+ 6812 5
+ 5 127
+ 19556 17
= 19557 1
+ 1 135
+ 5 133
= 19560 8
refl 19559
law 19562
subst 19561 135 19439 19549 19563
+ 19556 1
= 19565 8294
spec 22 112 14243
spec 19566 5 19567
subst 19558 19559 19528 19564 19568
= 19526 42
refl 19514
law 19571
subst 19570 113 6812 19208 19572
subst 19527 19555 19528 19569 19573
subst 19527 19528 159 19554 19574
subst 19527 159 18 1780 19575
mp 19515 19525 19576
mp 114 19513 19577
intro 19578
mp 132 1780 19579
intro 19580
gen 19581
mp 162 1780 19582
intro 19583
dne 19584
intro 19585
gen 19586
gen 19587
gen 19588
mp 167 19512 19589
intro 19590
= 4291 146
imp 19592 89
all 19593
imp 19594 89
= 5827 1328
imp 19596 89
all 19597
imp 19598 89
+ 1753 5734
+ 1328 19600
= 19601 146
spec 19597 19600 1780
+ 5726 64
+ 1558 19604
= 19605 1248
= 1 14089
refl 535
law 19608
subst 19607 535 127 1780 19609
subst 9952 127 535 19610 10354
* 14089 5
+ 5726 19612
+ 1558 19613
* 14089 1
= 19614 19615
= 1 8311
refl 113
law 19618
subst 19617 113 17 1780 19619
subst 909 17 113 19620 5110
= 19614 1
+ 1753 854
+ 4743 19623
+ 64 19624
* 535 113
* 14089 8311
= 1 19627
= 19627 1
+ 5 259
* 19630 6812
+ 17 572
* 19632 19556
= 19633 1
+ 64 1753
+ 4743 854
+ 19635 19636
+ 9609 5726
+ 1143 10747
+ 19638 19639
= 19640 1
+ 1753 19636
+ 64 19642
+ 5726 19639
+ 9609 19644
= 19645 9620
+ 5726 4951
+ 1143 5727
= 19647 19648
spec 17186 4743 17187
spec 19649 854 19650
refl 19643
law 19652
subst 19646 19642 19624 19651 19653
+ 19638 1
+ 9609 5727
= 19655 19656
spec 15044 1753 15045
spec 19657 19636 19658
subst 19641 19643 19625 19654 19659
* 5 6812
* 259 6812
+ 19661 19662
* 17 19556
* 572 19556
+ 19664 19665
= 19666 1
+ 19635 19662
+ 19638 19665
= 19669 19655
= 19665 1
+ 5378 1328
+ 3361 1558
= 19673 1
+ 4743 1328
+ 1143 1558
= 19676 4951
spec 14758 112 14759
refl 19675
law 19679
subst 19677 1328 854 19678 19680
+ 1 1558
= 19673 19682
refl 19672
law 19684
subst 19683 5378 4743 14760 19685
subst 19674 19675 19636 19681 19686
* 579 8
+ 3458 17304
= 19688 19689
all 19690
spec 74 259 1780
spec 19691 1 19692
spec 6803 112 19693
subst 19671 19672 19636 19687 19694
refl 19668
law 19696
subst 19670 19662 19636 19695 19697
+ 1 19665
= 19666 19699
= 19664 1
+ 59 1753
+ 69 5726
= 19703 5728
refl 19702
law 19705
subst 19704 59 64 16253 19706
spec 14309 1 14310
spec 72 112 19708
subst 19701 19702 19635 19707 19709
refl 19663
law 19711
subst 19700 19661 19635 19710 19712
subst 19667 19668 19637 19698 19713
* 19632 1
+ 70 6801
= 19715 19716
* 135 1
+ 318 59
= 19718 19719
all 19720
spec 80 5 1780
spec 19721 259 19722
spec 19717 6812 19723
subst 19634 19663 19637 19714 19724
subst 19634 19637 19625 19660 19725
* 19630 113
* 19632 8311
= 19728 19715
refl 19727
law 19730
subst 19729 113 6812 19208 19731
* 1 8311
= 19627 19733
spec 14401 5 14402
refl 19626
law 19736
subst 19734 535 19630 19735 19737
subst 19629 19727 19631 19732 19738
subst 19629 19631 19625 19726 19739
subst 19628 19626 19625 19740 19737
+ 4743 1753
+ 64 19742
+ 854 19743
+ 1143 5726
+ 9609 19745
+ 10747 19746
= 19747 1
+ 854 19742
+ 64 19749
+ 10747 19745
+ 9609 19751
= 19752 9620
= 19751 1
+ 854 1753
+ 4743 19755
+ 10747 5726
+ 1143 19757
= 19758 4951
+ 10747 1
+ 1 10747
= 19760 19761
spec 15 854 1780
spec 19762 1753 19763
refl 19756
law 19765
subst 19759 19755 19623 19764 19766
+ 10747 4951
+ 1143 19760
= 19768 19769
+ 10774 8
+ 10774 1
+ 5 19772
= 19771 19773
all 19774
spec 34 854 1780
spec 19775 4743 19776
spec 19770 1753 19777
subst 19754 19756 19624 19767 19778
refl 19750
law 19780
subst 19753 19749 19624 19779 19781
+ 10747 9620
+ 9609 19760
= 19783 19784
spec 19775 64 19776
spec 19785 19742 19786
subst 19748 19750 19625 19782 19787
* 535 1
+ 1753 19789
+ 854 19790
+ 10747 19613
= 19792 19760
= 19613 1
+ 64 4743
+ 1753 19795
+ 9609 1143
+ 5726 19797
= 19798 1
+ 1753 4743
+ 64 19800
+ 5726 1143
+ 9609 19802
= 19803 9620
spec 5729 4743 5730
refl 19801
law 19806
subst 19804 19800 19742 19805 19807
+ 5726 9620
= 19809 19656
spec 17186 64 17187
spec 19810 4743 19811
subst 19799 19801 19743 19808 19812
= 19613 5727
= 19612 1
* 19630 1
* 19632 5
= 19817 1
+ 59 5378
+ 69 3361
= 19820 1
+ 64 5378
+ 9609 3361
= 19823 9620
refl 19822
law 19825
subst 19824 5378 4743 14760 19826
= 19820 14764
refl 19819
law 19829
subst 19828 59 64 16253 19830
subst 19821 19822 19795 19827 19831
spec 19717 1 19723
subst 19818 19819 19795 19832 19833
= 19612 64
refl 19789
law 19836
subst 19835 535 19630 19735 19837
subst 19815 19816 19795 19834 19838
refl 19790
law 19840
subst 19814 19789 19795 19839 19841
subst 19794 19796 19743 19813 19842
refl 19791
law 19844
subst 19793 19790 19743 19843 19845
+ 1 19613
= 19614 19847
+ 1328 19790
refl 19849
law 19850
subst 19848 1328 854 19678 19851
subst 19622 19791 19744 19846 19852
subst 19622 19744 19625 19788 19853
subst 19622 19625 19626 19741 19854
subst 19616 113 17 19621 19855
subst 19606 535 127 19611 19856
mp 19602 19603 19857
intro 19858
mp 19599 1780 19859
intro 19860
gen 19861
mp 116 1780 19862
intro 19863
dne 19864
mp 19595 1780 19865
intro 19866
gen 19867
mp 131 1780 19868
intro 19869
dne 19870
intro 19871
intro 19872
gen 19873
gen 19874
gen 19875
gen 19876
mp 158 19591 19877
intro 19878
+ 8250 1
= 19880 133
imp 19881 89
all 19882
imp 19883 89
+ 1331 1
= 19885 8250
imp 19886 89
all 19887
imp 19888 89
+ 8250 8
= 19890 133
spec 19887 8 1780
+ 1331 18
= 19893 6812
+ 14089 1
= 19893 19895
= 19893 1
+ 5 8286
+ 1 19898
+ 535 113
+ 14089 8311
= 1 19901
= 19901 1
+ 19630 6812
+ 19632 19556
= 19905 1
+ 1 8286
+ 5 19907
spec 32 8286 14548
+ 259 6812
+ 5 19910
+ 572 19556
+ 17 19912
= 19913 25
= 19912 1
+ 1 8250
+ 5 1331
= 19917 8
spec 14401 112 14402
refl 19916
law 19920
subst 19918 8250 8286 19919 19921
+ 579 8
+ 5 1783
= 19923 19924
all 19925
spec 34 259 1780
spec 19926 1 19927
spec 8273 112 19928
subst 19915 19916 19907 19922 19929
refl 19911
law 19931
subst 19914 19910 19907 19930 19932
+ 19632 1
+ 17 2802
= 19934 19935
spec 14201 259 14202
spec 19936 6812 19937
subst 19906 19911 19908 19933 19938
subst 19906 19908 19899 19909 19939
+ 19630 113
+ 19632 8311
= 19942 19934
refl 19941
law 19944
subst 19943 113 6812 19208 19945
+ 1 8311
= 19901 19947
refl 19900
law 19949
subst 19948 535 19630 19735 19950
subst 19903 19941 19904 19946 19951
subst 19903 19904 19899 19940 19952
subst 19902 19900 19899 19953 19950
+ 8286 13
+ 127 572
+ 19956 14252
= 19957 1
+ 1 19630
+ 112 19959
+ 5 19632
+ 127 19961
= 19962 1
+ 112 19630
+ 1 19964
+ 127 19632
+ 5 19966
= 19967 8
+ 127 25
= 19969 19542
spec 14688 5 14689
spec 19970 259 19971
refl 19965
law 19973
subst 19968 19964 19898 19972 19974
spec 8295 19630 14696
subst 19963 19965 19899 19975 19976
+ 259 13
+ 112 19978
+ 572 14252
+ 127 19980
= 19981 128
= 19980 1
+ 1 535
+ 5 14089
= 19985 8
refl 19984
law 19987
subst 19986 535 19630 19735 19988
spec 8273 5 19928
subst 19983 19984 19959 19989 19990
refl 19979
law 19992
subst 19982 19978 19959 19991 19993
+ 19956 1
+ 127 2802
= 19995 19996
+ 535 1
= 19998 14685
all 19999
spec 23 112 1780
spec 20000 259 20001
spec 19997 13 20002
subst 19958 19979 19960 19994 20003
subst 19958 19960 19899 19977 20004
+ 8286 8
+ 19956 18
= 20007 19995
refl 20006
law 20009
subst 20008 8 13 14490 20010
+ 1 18
= 19893 20012
refl 19890
law 20014
subst 20013 8250 8286 19919 20015
subst 19897 20006 19955 20011 20016
subst 19897 19955 19899 20005 20017
subst 19897 19899 19900 19954 20018
subst 19896 113 17 19621 20019
subst 19894 535 127 19611 20020
mp 19891 19892 20021
intro 20022
mp 19889 1780 20023
intro 20024
gen 20025
mp 116 1780 20026
intro 20027
dne 20028
mp 19884 1780 20029
intro 20030
gen 20031
mp 131 1780 20032
intro 20033
dne 20034
intro 20035
intro 20036
gen 20037
gen 20038
gen 20039
gen 20040
mp 145 19879 20041
intro 20042
= 8293 17
spec 4997 8 1780
+ 259 18
= 20046 1
= 20046 13
= 1 11844
subst 20049 8311 112 1780 11970
refl 112
law 20051
subst 9896 112 8311 20050 20052
+ 1 19556
+ 11844 5
= 1 20055
= 20055 1
+ 12133 5
= 20058 1
+ 5 5909
spec 32 127 14548
+ 17 535
= 20062 25
spec 6775 1 6776
refl 8294
law 20065
subst 20063 128 5909 20064 20066
+ 12133 1
+ 17 1445
= 20068 20069
spec 14201 127 14202
spec 20070 1 20071
subst 20059 8294 20060 20067 20072
subst 20059 20060 20054 20061 20073
= 20055 13
spec 6775 5 6776
refl 8312
law 20077
subst 20075 8311 19556 20076 20078
subst 20057 19565 20054 20074 20079
subst 20056 8312 20054 20080 20078
+ 127 13
+ 259 14252
= 20083 1
+ 5 11844
= 20085 8
refl 19947
law 20087
subst 20086 8311 19556 20076 20088
spec 8274 1 8275
spec 14687 5 20090
subst 20084 19947 20054 20089 20091
= 20046 1445
refl 8293
law 20094
subst 20093 8 13 14490 20095
subst 20047 20082 20054 20092 20096
subst 20047 20054 8312 20081 20097
subst 20048 8311 112 20053 20098
subst 20047 113 17 19621 20099
mp 20044 20045 20100
intro 20101
mp 4999 1780 20102
intro 20103
gen 20104
mp 116 1780 20105
intro 20106
dne 20107
mp 1833 1780 20108
intro 20109
gen 20110
mp 116 1780 20111
intro 20112
dne 20113
intro 20114
intro 20115
gen 20116
gen 20117
gen 20118
mp 126 20043 20119
intro 20120
= 5249 1
spec 106 0 1780
= 5251 1
subst 20124 5 1 1780 5255
mp 20122 20123 20125
intro 20126
intro 20127
gen 20128
gen 20129
mp 111 20121 20130
intro 20131
= 5732 193
spec 100 51 1780
= 1 6
subst 20135 193 296 16785 19355
subst 16771 296 193 20136 16769
mp 20133 20134 20137
intro 20138
gen 20139
mp 103 20132 20140
intro 20141
spec 95 1 1780
mp 3 20143 10048
intro 20144
gen 20145
mp 98 20142 20146
intro 20147
= 4198 1
spec 90 0 1780
mp 20149 20150 16775
intro 20151
gen 20152
mp 93 20148 20153
intro 20154
* 69 193
* 5 193
* 17 20157
= 20156 20158
imp 84 20159
all 20160
* 59 0
* 1 0
* 5 20163
= 20162 20164
ind 84
* 69 0
= 20167 1
= 4112 70
= 1 4185
mul0 1
law 20171
refl 20163
law 20173
subst 20170 20163 0 20172 20174
refl 4185
law 20176
subst 20169 0 20163 20175 20177
= 1 4112
subst 20179 4185 0 4201 20177
subst 1974 4185 20164 20178 20180
mul0 59
law 20182
subst 20168 0 20164 20181 20183
mp 20165 20166 20184
* 413 6
= 20186 1
+ 82 69
* 413 5
+ 20189 413
= 20190 1
+ 83 69
+ 17410 413
= 20193 1
+ 59 5
* 17 20195
+ 69 17
* 112 20197
= 20198 318
= 1 1038
mulS 5 1
law 20201
refl 20157
law 20203
subst 20200 20157 20195 20202 20204
refl 20196
law 20206
subst 20199 20195 20157 20205 20207
= 1 20198
* 112 894
+ 17410 318
= 20210 20211
spec 9747 59 9748
spec 20212 5 20213
subst 20209 20196 20192 20214 20207
subst 20194 20196 20158 20208 20215
= 20190 9734
refl 20188
law 20218
subst 20217 82 83 1780 20219
subst 20191 20192 20158 20216 20220
mulS 69 1
law 20222
subst 20187 20188 20158 20221 20223
intro 20224
gen 20225
mp 20161 20185 20226
gen 20227
gen 20228
mp 87 20155 20229
intro 20230
* 9695 5
= 20232 1
* 1 18
* 5 9695
= 20235 1
+ 5905 64
+ 1753 9609
= 20238 1
+ 70 64
+ 148 9609
= 20241 1048
spec 66 1 1780
spec 65 5 20243
refl 20240
law 20245
subst 20242 64 59 20244 20246
= 20238 9610
spec 65 17 20243
refl 20237
law 20250
subst 20248 5905 70 20249 20251
subst 20239 20240 77 20247 20252
* 5 113
+ 1753 59
= 20254 20255
spec 73 17 14345
spec 20256 5 20257
subst 20236 20237 77 20253 20258
* 9695 1
* 1 9695
= 20260 20261
spec 66 18 1780
spec 20262 1 20263
subst 20233 20234 77 20259 20264
gen 20265
gen 20266
gen 20267
mp 81 20231 20268
intro 20269
* 17 19379
* 17 193
+ 69 20272
= 20271 20273
imp 72 20274
all 20275
* 5 4198
+ 59 4185
= 20277 20278
ind 72
* 17 5249
= 20281 1
= 69 1
+ 59 0
+ 69 0
= 20285 894
refl 20284
law 20287
subst 20286 0 4185 20180 20288
= 1 20285
add0 59
law 20291
subst 20290 20284 59 20292 20288
subst 20283 20284 20278 20289 20293
= 20281 70
refl 20277
law 20296
subst 20295 4198 1 16775 20297
subst 20282 59 20278 20294 20298
mp 20279 20280 20299
* 112 19393
= 20301 1
* 17 9
s 18
* 112 20304
= 20305 1
+ 68 17
* 112 18
+ 20308 112
= 20309 1
+ 71 17
+ 413 148
+ 20312 112
= 20313 1
+ 70 17
+ 69 20315
+ 148 112
+ 413 20317
= 20318 986
* 112 6
= 1 20320
mulS 17 1
law 20322
refl 20272
law 20324
subst 20321 20272 20315 20323 20325
refl 20316
law 20327
subst 20319 20315 20272 20326 20328
+ 20312 1
+ 413 1048
= 20330 20331
+ 4272 1
+ 952 8
= 20333 20334
all 20335
spec 23 69 1780
spec 20336 70 20337
spec 20332 17 20338
subst 20314 20316 20273 20329 20339
= 20309 6812
refl 20307
law 20342
subst 20341 68 71 1780 20343
subst 20310 20311 20273 20340 20344
mulS 17 8
law 20346
subst 20306 20307 20273 20345 20347
= 20301 318
addS 5 1
law 20350
refl 20271
law 20352
subst 20349 19379 9 20351 20353
subst 20302 20303 20273 20348 20354
intro 20355
gen 20356
mp 20276 20300 20357
gen 20358
gen 20359
mp 75 20270 20360
intro 20361
= 20157 18263
imp 65 20363
all 20364
= 20163 48
ind 65
= 4185 1
= 1 10050
spec 49 1 1780
refl 48
law 20371
subst 20369 48 0 20370 20372
subst 20368 0 48 20373 20172
mp 20366 20367 20374
= 1038 1
= 20197 1
+ 64 5
* 6 17
= 1 20379
spec 62 1 1780
spec 61 5 20381
refl 18263
law 20383
subst 20380 18263 20378 20382 20384
= 20197 42
refl 20195
law 20387
subst 20386 59 64 1780 20388
subst 20377 20378 18263 20385 20389
subst 20376 20195 18263 20390 20202
intro 20391
gen 20392
mp 20365 20375 20393
gen 20394
mp 67 20362 20395
intro 20396
* 6 193
+ 20157 193
= 20398 20399
imp 61 20400
all 20401
+ 20163 0
= 18381 20403
ind 61
= 18385 1
= 1 4186
add0 20163
law 20408
refl 20403
law 20410
subst 20407 20403 20163 20409 20411
subst 1974 20163 20403 20412 20175
subst 20406 0 20403 20413 18389
mp 20404 20405 20414
* 168 6
= 20416 1
+ 10248 168
= 20418 1
+ 60 6
+ 69 5
+ 20421 168
= 20422 1
+ 60 5
s 20424
+ 20421 17
s 20426
= 20427 1
+ 20195 1
s 20429
+ 20197 5
s 20431
= 20432 1
+ 20195 193
+ 20197 6
= 20435 19381
refl 20434
law 20437
subst 20436 20195 20157 20205 20438
= 1 20435
addS 20195 1
law 20441
subst 20440 20434 20430 20442 20438
subst 20433 20434 20399 20439 20443
= 20427 193
+ 20421 1
+ 894 5
= 20446 20447
+ 505 1
+ 986 5
= 20449 20450
all 20451
spec 29 59 1780
spec 20452 1 20453
spec 20448 5 20454
refl 20425
law 20456
subst 20445 20424 20429 20455 20457
subst 20428 20430 20399 20444 20458
addS 60 5
law 20460
subst 20423 20425 20399 20459 20461
= 20418 19385
subst 20463 58 60 1780 18507
subst 20419 20420 20399 20462 20464
mulS 6 1
law 20466
subst 20417 18505 20399 20465 20467
intro 20468
gen 20469
mp 20402 20415 20470
gen 20471
mp 63 20397 20472
intro 20473
* 51 193
= 20475 193
imp 56 20476
all 20477
* 51 0
= 20479 0
ind 56
mul0 51
law 20482
mp 20480 20481 20483
* 51 6
= 20485 1
+ 55 51
+ 225 51
= 20488 1
+ 55 0
s 20490
+ 225 0
s 20492
= 20493 1
s 55
= 226 193
refl 20495
law 20497
subst 20496 55 1 1780 20498
= 20493 193
add0 55
law 20501
refl 20491
law 20503
subst 20500 20490 55 20502 20504
subst 20494 20495 193 20499 20505
addS 55 0
law 20507
subst 20489 20491 193 20506 20508
mulS 51 1
law 20510
subst 20486 20487 193 20509 20511
intro 20512
gen 20513
mp 20478 20484 20514
mp 57 20474 20515
intro 20516
= 1661 1
+ 20163 1
+ 4185 5
= 20520 1
= 20520 13
refl 20519
law 20523
subst 20522 20163 0 20172 20524
subst 20521 2 1 10048 20525
mulS 1 0
law 20527
subst 20518 20519 1 20526 20528
gen 20529
mp 54 20517 20530
intro 20531
* 0 193
= 20533 0
imp 49 20534
all 20535
* 0 0
= 20537 0
ind 49
mul0 0
law 20540
mp 20538 20539 20541
* 0 6
= 20543 1
+ 48 0
+ 10050 0
= 20546 1
add0 48
law 20548
subst 20547 48 0 1780 20549
mulS 0 1
law 20551
subst 20544 20545 0 20550 20552
intro 20553
gen 20554
mp 20536 20542 20555
mp 50 20532 20556
intro 20557
= 113 25
imp 20559 4270
= 128 8
imp 20561 10101
all 20562
spec 40 17 1780
spec 20563 5 20564
spec 20560 1 20565
= 135 1
= 19439 1
spec 14 5 16768
subst 20568 13 8 20569 1780
subst 20567 42 8 20570 19475
mp 36 20566 20571
intro 20572
gen 20573
gen 20574
gen 20575
mp 47 20558 20576
intro 20577
+ 17 193
= 20579 19379
imp 20580 37
imp 38 20581
all 20582
= 5249 4198
imp 20584 104
ind 38
subst 20124 4198 1 16775 1780
subst 969 5249 1 20587 19398
intro 20588
mp 20585 20586 20589
= 19435 9
inj 25 8
law 20592
+ 112 6
= 20594 1
subst 20595 19379 9 20351 1780
= 1 20594
addS 17 1
law 20598
refl 20579
law 20600
subst 20597 20579 19435 20599 20601
subst 19437 20579 9 20596 20602
mp 20591 20593 20603
mp 36 1780 20604
intro 20605
intro 20606
gen 20607
mp 20583 20590 20608
gen 20609
gen 20610
mp 41 20578 20611
intro 20612
+ 112 18
= 20614 1
+ 9695 5
= 20616 1
+ 14252 1
+ 17 112
+ 20619 1
= 20620 14961
spec 14201 17 14202
spec 20621 1 20622
= 20616 13
spec 6813 5 6814
refl 19
law 20626
subst 20624 18 14252 20625 20627
subst 20617 20618 31 20623 20628
= 1 20616
+ 9695 1
= 20631 14960
spec 8314 5 8315
spec 20632 1 20633
subst 20630 19 20 20634 20627
subst 20615 19 31 20629 20635
gen 20636
gen 20637
gen 20638
mp 35 20613 20639
intro 20640
+ 17 13
+ 135 17
= 1 20643
spec 8314 1 8315
spec 14200 5 20645
refl 26
law 20647
subst 20644 26 20642 20646 20648
= 20614 113
refl 20
law 20651
subst 20650 8 13 14490 20652
subst 20615 20642 26 20649 20653
subst 20617 20 26 20654 20634
gen 20655
gen 20656
gen 20657
mp 30 20641 20658
intro 20659
+ 18 193
+ 17 19379
= 20661 20662
imp 21 20663
all 20664
+ 8 0
+ 5 4198
= 20666 20667
ind 21
+ 18 0
= 20670 1
= 18 25
= 1 5249
refl 4198
law 20674
subst 20673 4198 1 16775 20675
refl 8
law 20677
subst 20672 1 4198 20676 20678
add0 8
law 20680
subst 20671 8 20667 20679 20681
mp 20668 20669 20682
+ 9695 6
= 20684 1
s 19
s 20616
= 20687 1
s 20
s 20614
= 20690 1
+ 17 9
+ 112 20304
= 20693 113
= 1 19393
subst 20695 19379 9 20351 19409
refl 20692
law 20697
subst 20694 9 19379 20696 20698
= 1 20693
addS 17 8
law 20701
subst 20700 20692 20689 20702 20698
subst 20691 20692 20662 20699 20703
= 20687 193
refl 20686
law 20706
subst 20705 19 20 1780 20707
subst 20688 20689 20662 20704 20708
addS 18 1
law 20710
subst 20685 20686 20662 20709 20711
intro 20712
gen 20713
mp 20665 20683 20714
gen 20715
gen 20716
mp 24 20660 20717
intro 20718
= 19379 16735
imp 14 20720
all 20721
= 4198 2
ind 14
+ 0 5
= 1 20725
refl 2
law 20727
subst 20726 2 1 10048 20728
subst 20122 1 2 20729 16775
mp 20723 20724 20730
= 20304 1
s 13
= 1 16738
spec 11 1 1780
spec 10 5 20735
subst 20734 16735 20733 20736 16787
= 20304 193
refl 9
law 20739
subst 20738 8 13 1780 20740
subst 20732 20733 16735 20737 20741
subst 19394 9 16735 20742 20351
intro 20743
gen 20744
mp 20722 20731 20745
gen 20746
mp 16 20719 20747
intro 20748
+ 6 193
s 19379
= 20750 20751
imp 10 20752
all 20753
+ 193 0
= 20755 16772
ind 10
+ 6 0
= 20758 1
subst 19333 1 4198 20676 19355
add0 193
law 20761
subst 20759 193 16772 20760 20762
mp 20756 20757 20763
+ 168 6
= 20765 1
s 7
s 16741
= 20768 1
s 9
s 20304
= 20771 193
refl 20770
law 20773
subst 20772 9 19379 20696 20774
= 20768 193
refl 20767
law 20777
subst 20776 7 9 1780 20778
subst 20769 20770 20751 20775 20779
addS 6 1
law 20781
subst 20766 20767 20751 20780 20782
intro 20783
gen 20784
mp 20754 20764 20785
gen 20786
mp 12 20749 20787
intro 20788
+ 0 193
= 20790 193
imp 3 20791
all 20792
= 4195 0
ind 3
mp 20794 20795 4197
+ 0 6
= 20797 1
s 2
s 20725
= 20800 193
refl 20799
law 20802
subst 20801 2 1 1780 20803
addS 0 1
law 20805
subst 20798 20799 193 20804 20806
intro 20807
gen 20808
mp 20793 20796 20809
mp 4 20789 20810"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n3 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (n7 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((n1 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n6) + n7) = n5) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n6)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)))))))) → ((((∃ n7 : Nat, ((n3 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, ((n7 + n8) = n2)) ∧ (∃ n8 : Nat, (((Nat.succ n2) + n8) = (n7 * n3)))))))))) → ((((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, ((n7 + n8) = n2)) ∧ (∃ n8 : Nat, (((Nat.succ n2) + n8) = (n7 * n0)))))))))) → ((((n1 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n6) + n7) = n5))))) → (n4 = n6)))))))))))) :=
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
