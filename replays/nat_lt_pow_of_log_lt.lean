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
v n4
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 3 0
imp 16 17
v n1
= 19 0
imp 20 17
= 4 11
imp 22 7
all 23
imp 24 7
+ 1 3
v n2
= 26 27
imp 28 7
all 29
imp 30 7
* 1 19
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
s 19
+ 54 3
* 47 5
s 56
= 55 57
imp 58 7
all 59
imp 60 7
* 3 57
+ 62 19
= 11 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
v n9
* 19 71
s 72
+ 73 3
s 47
* 75 5
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 72
= 11 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 70 90
imp 53 91
all 92
all 93
s 5
+ 95 3
s 11
* 97 19
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 5
= 27 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 112 7
imp 94 113
imp 114 7
imp 115 7
imp 46 116
imp 117 7
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
+ 19 3
= 125 5
imp 126 7
all 127
imp 128 7
v n5
* 19 130
= 96 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 124 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 31 144
imp 25 145
imp 146 7
imp 21 147
imp 148 7
imp 149 7
imp 18 150
imp 151 7
= 55 5
imp 153 7
all 154
imp 155 7
imp 152 156
all 157
v n7
= 48 159
imp 160 7
all 161
imp 162 7
v n8
* 19 164
s 165
+ 166 3
= 167 77
imp 168 7
all 169
imp 170 7
+ 82 165
= 11 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 171 177
imp 178 7
imp 70 179
imp 163 180
all 181
all 182
s 130
* 184 19
s 185
= 96 186
imp 187 7
all 188
imp 189 7
* 3 186
+ 191 5
= 27 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
imp 199 7
imp 183 200
imp 201 7
imp 202 7
imp 46 203
imp 204 7
imp 205 7
all 206
imp 207 7
imp 208 7
all 209
imp 210 7
= 48 19
imp 212 7
all 213
imp 214 7
imp 211 215
all 216
imp 158 217
imp 10 218
all 219
all 220
all 221"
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
imp 1505 191
imp 505 191
imp 399 1525
all 1614
all 1615
imp 1616 436
imp 1617 89
imp 1618 89
imp 232 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
= 563 691
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 562 1632
imp 1633 89
imp 1634 89
imp 1627 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 499 1640
imp 1500 1641
imp 1642 89
imp 1613 1643
imp 1644 89
imp 1645 89
imp 1612 1646
imp 1647 89
imp 1648 89
all 1649
+ 395 1
= 1651 51
imp 1652 89
all 1653
imp 1654 89
imp 1655 191
= 217 395
imp 1657 89
all 1658
imp 1659 89
v n11
* 5 1661
s 1662
+ 1663 1
= 1664 258
imp 1665 89
all 1666
imp 1667 89
+ 263 1662
= 127 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 251 1676
imp 399 1677
all 1678
all 1679
imp 1680 436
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
= 330 310
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 451 1696
imp 1697 89
imp 1698 89
imp 1691 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 387 1704
imp 1660 1705
imp 1706 89
imp 394 1707
imp 1708 89
imp 1709 89
imp 1656 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
hyp
spec 1336 112 1716
spec 1715 5 1717
= 7 127
imp 1719 89
all 1720
imp 1721 89
imp 1655 393
imp 1507 393
imp 510 1677
all 1725
all 1726
imp 1727 547
imp 1728 89
imp 1729 89
imp 232 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 1557 310
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1556 1743
imp 1744 89
imp 1745 89
imp 1738 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 945 1751
imp 1660 1752
imp 1753 89
imp 1724 1754
imp 1755 89
imp 1756 89
imp 1723 1757
imp 1758 89
= 169 511
imp 1760 89
all 1761
imp 1762 89
imp 1763 1525
all 1764
all 1765
s 309
* 1767 5
s 1768
= 330 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 112
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
imp 1782 89
imp 1766 1783
imp 1784 89
imp 1785 89
imp 232 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 1586
imp 1069 1795
imp 1759 1796
imp 1660 1797
= 217 309
imp 1799 89
all 1800
imp 1801 89
+ 309 1
= 1803 51
imp 1804 89
all 1805
imp 1806 89
imp 1807 505
= 127 0
imp 1809 505
v n12
* 5 1811
s 1812
+ 1813 1
= 1814 258
imp 1815 89
all 1816
imp 1817 89
+ 263 1812
= 127 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 251 1826
imp 1445 1827
all 1828
all 1829
imp 1830 1541
imp 1831 89
imp 1832 89
imp 232 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
= 8 395
imp 1842 89
all 1843
imp 1844 89
+ 748 1
= 1846 401
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1841 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1487 1859
imp 1802 1860
imp 1861 89
imp 1810 1862
imp 1863 89
imp 1864 89
imp 1808 1865
imp 1866 89
= 1557 5
imp 1868 89
all 1869
imp 1870 89
imp 1691 1871
imp 1582 1872
imp 1867 1873
imp 1802 1874
all 1875
= 217 400
imp 1877 89
all 1878
imp 1879 89
+ 400 1
= 1881 51
imp 1882 89
all 1883
imp 1884 89
imp 1885 505
= 252 0
imp 1887 505
= 304 395
imp 1889 89
all 1890
imp 1891 89
v n13
* 5 1893
s 1894
+ 1895 1
= 1896 258
imp 1897 89
all 1898
imp 1899 89
+ 263 1894
= 127 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 251 1908
imp 1445 1909
all 1910
all 1911
imp 1912 1541
imp 1913 89
imp 1914 89
imp 232 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 8 309
imp 1924 89
all 1925
imp 1926 89
+ 1767 1
= 1928 512
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1923 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1892 1941
imp 1880 1942
imp 1943 89
imp 1888 1944
imp 1945 89
imp 1946 89
imp 1886 1947
imp 1948 89
imp 399 1827
all 1950
all 1951
imp 1952 436
imp 1953 89
imp 1954 89
imp 232 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 1846 5
imp 1964 89
all 1965
imp 1966 89
imp 1963 1967
imp 1582 1968
imp 1949 1969
imp 1880 1970
all 1971
all 1972
= 217 511
imp 1974 89
all 1975
imp 1976 89
+ 511 1
= 1978 51
imp 1979 89
all 1980
imp 1981 89
imp 1982 505
v n14
* 5 1984
s 1985
+ 1986 1
= 1987 258
imp 1988 89
all 1989
imp 1990 89
+ 263 1985
= 127 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 251 1999
imp 1445 2000
all 2001
all 2002
imp 2003 1541
imp 2004 89
imp 2005 89
imp 232 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1557 1510
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 1556 2019
imp 2020 89
imp 2021 89
imp 2014 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 945 2027
imp 1977 2028
imp 2029 89
imp 1508 2030
imp 2031 89
imp 2032 89
imp 1983 2033
imp 2034 89
imp 399 1909
all 2036
all 2037
imp 2038 436
imp 2039 89
imp 2040 89
imp 232 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 1586
imp 1582 2050
imp 2035 2051
imp 1977 2052
all 2053
all 2054
all 2055
spec 1610 127 1716
spec 2056 17 2057
spec 1973 1 2058
spec 1876 112 2059
spec 1798 5 2060
mp 1500 2061 1716
mp 1648 2062 1716
imp 1507 191
imp 1691 1746
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 945 2069
imp 1660 2070
imp 2071 89
imp 2064 2072
imp 2073 89
imp 2074 89
imp 1656 2075
imp 2076 89
= 7 252
imp 2078 89
all 2079
imp 2080 89
imp 2077 2081
spec 2082 1 1716
mp 1648 2083 1716
mp 1722 2063 2084
mp 1475 2085 1716
mp 1582 1716 2086
intro 2087
gen 2088
mp 1650 1718 2089
intro 2090
dne 2091
intro 2092
gen 2093
intro 2094
intro 2095
gen 2096
gen 2097
gen 2098
intro 2099
imp 562 89
spec 486 1 1716
spec 485 112 2102
= 330 112
imp 2104 89
all 2105
imp 2106 89
spec 181 17 1716
imp 121 1586
imp 840 2109
= 1557 17
imp 2111 89
all 2112
imp 2113 89
imp 108 1871
imp 2114 2115
all 2116
spec 125 168 1716
spec 2117 5 2118
spec 2110 17 2119
mp 1582 2120 1716
imp 1655 1507
imp 1809 1507
imp 1763 1677
all 2124
all 2125
imp 2126 1783
imp 2127 89
imp 2128 89
imp 232 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 1846 310
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 1845 2142
imp 2143 89
imp 2144 89
imp 2137 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 1487 2150
imp 1660 2151
imp 2152 89
imp 2123 2153
imp 2154 89
imp 2155 89
imp 2122 2156
imp 2157 89
imp 510 1525
all 2159
all 2160
imp 2161 547
imp 2162 89
imp 2163 89
imp 232 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 113 127
imp 2173 89
all 2174
imp 2175 89
imp 1556 2176
imp 2172 2177
imp 2158 2178
imp 1660 2179
imp 1807 1809
imp 1887 1809
= 169 1509
imp 2183 89
all 2184
imp 2185 89
imp 2186 1827
all 2187
all 2188
s 400
* 2190 5
s 2191
= 330 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 112
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2189 2206
imp 2207 89
imp 2208 89
imp 232 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 1928 401
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 1927 2222
imp 2223 89
imp 2224 89
imp 2217 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 1892 2230
imp 1802 2231
imp 2232 89
imp 2182 2233
imp 2234 89
imp 2235 89
imp 2181 2236
imp 2237 89
= 25 252
imp 2239 89
all 2240
imp 2241 89
imp 1845 2242
imp 1691 2243
imp 2238 2244
imp 1802 2245
all 2246
= 395 0
imp 2248 505
= 304 309
imp 2250 89
all 2251
imp 2252 89
= 8 400
imp 2254 89
all 2255
imp 2256 89
+ 2190 1
= 2258 512
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 89
imp 1923 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2253 2271
imp 1880 2272
imp 2273 89
imp 2249 2274
imp 2275 89
imp 2276 89
imp 1886 2277
imp 2278 89
imp 1927 956
imp 1963 2280
imp 2279 2281
imp 1880 2282
all 2283
all 2284
imp 2049 1597
imp 2035 2286
imp 1977 2287
all 2288
all 2289
all 2290
spec 1604 127 1716
spec 2291 112 2292
spec 2285 17 2293
spec 2247 5 2294
spec 2180 1 2295
mp 1500 2296 1716
mp 1578 2297 1716
mp 1394 2298 1716
mp 562 2299 1716
mp 956 2121 2300
mp 2107 2108 2301
intro 2302
mp 2101 2103 2303
intro 2304
intro 2305
intro 2306
intro 2307
gen 2308
gen 2309
gen 2310
gen 2311
gen 2312
mp 1611 2100 2313
intro 2314
imp 1582 89
imp 1586 89
imp 2317 562
spec 490 17 1716
spec 2318 5 2319
= 563 127
imp 2321 89
all 2322
imp 2323 89
spec 181 112 1716
= 1846 17
imp 2326 89
all 2327
imp 2328 89
imp 108 1967
imp 2329 2330
all 2331
spec 125 329 1716
spec 2332 1 2333
spec 2116 112 2334
imp 2172 1871
imp 840 2336
imp 2158 2337
imp 1487 2338
imp 1660 2339
imp 1691 1967
imp 2114 2341
imp 2238 2342
imp 1892 2343
imp 1802 2344
all 2345
= 1928 5
imp 2347 89
all 2348
imp 2349 89
imp 1963 2350
imp 1582 2351
imp 2279 2352
imp 2253 2353
imp 1880 2354
all 2355
all 2356
imp 945 2052
imp 1977 2358
all 2359
all 2360
all 2361
spec 1595 127 1716
spec 2362 112 2363
spec 2357 17 2364
spec 2346 5 2365
spec 2340 1 2366
mp 1500 2367 1716
imp 108 308
imp 387 2369
all 2370
spec 125 51 1716
spec 2371 1 2372
spec 2370 112 2373
imp 2172 308
imp 1691 308
all 2376
spec 835 127 1716
= 304 216
imp 2379 89
all 2380
imp 2381 89
imp 1253 308
imp 2382 2383
spec 2371 216 2372
spec 2384 127 2385
spec 102 51 1716
mp 2382 2386 2387
mp 1500 2388 1716
mp 1487 2378 2389
spec 2377 5 2390
spec 2375 1 2391
mp 1394 2392 1716
mp 308 2374 2393
mp 562 2394 1716
mp 945 2368 2395
mp 1578 2396 1716
mp 1582 2397 1716
mp 1394 2398 1716
mp 1586 2335 2399
mp 562 2400 1716
mp 2324 2325 2401
intro 2402
mp 2316 2320 2403
intro 2404
intro 2405
intro 2406
intro 2407
gen 2408
gen 2409
gen 2410
gen 2411
gen 2412
mp 1605 2315 2413
intro 2414
imp 1809 191
imp 1691 2145
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 1487 2421
imp 1660 2422
imp 2423 89
imp 2416 2424
imp 2425 89
imp 2426 89
imp 1656 2427
imp 2428 89
imp 2429 2421
imp 1487 2430
imp 1660 2431
imp 1807 191
= 330 401
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 451 2438
imp 2439 89
imp 2440 89
imp 1963 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 387 2446
imp 1802 2447
imp 2448 89
imp 394 2449
imp 2450 89
imp 2451 89
imp 2433 2452
imp 2453 89
imp 2454 2446
imp 387 2455
imp 1802 2456
all 2457
spec 478 127 1716
spec 2458 112 2459
spec 2432 17 2460
mp 1500 2461 1716
mp 945 2462 1716
mp 1578 2463 1716
+ 691 1
= 2465 17
imp 2466 89
all 2467
imp 2468 89
* 17 309
= 1846 2470
imp 2471 89
all 2472
imp 2473 89
+ 2470 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
imp 2479 1967
imp 2474 2480
= 1928 17
imp 2482 89
all 2483
imp 2484 89
imp 108 2350
imp 2485 2486
all 2487
* 1 252
spec 125 420 1716
spec 2488 2489 2490
spec 2481 5 2491
mp 1561 2492 1716
imp 2161 1363
imp 2494 89
imp 2495 89
imp 232 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
= 169 2190
imp 2505 89
all 2506
imp 2507 89
imp 2508 1525
all 2509
all 2510
* 112 400
s 2512
+ 2513 1
s 748
* 2515 5
s 2516
= 2514 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 2512
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2511 2531
imp 2532 89
imp 2533 89
imp 232 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
= 1557 127
imp 2543 89
all 2544
imp 2545 89
s 511
= 169 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 1677
all 2552
all 2553
* 127 511
s 2555
+ 2556 1
s 1767
* 2558 5
s 2559
= 2557 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 2555
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
imp 2554 2574
imp 2575 89
imp 2576 89
imp 232 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 1445 1677
all 2586
all 2587
imp 2588 1541
imp 2589 89
imp 2590 89
imp 232 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 2479
imp 2585 2600
imp 2546 2601
imp 2253 2602
= 304 400
imp 2604 89
all 2605
imp 2606 89
= 1846 252
imp 2608 89
all 2609
imp 2610 89
s 1509
= 169 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 1827
all 2617
all 2618
s 2190
* 2620 5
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
imp 2619 2636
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
imp 1763 1827
all 2648
all 2649
imp 2650 1783
imp 2651 89
imp 2652 89
imp 232 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 108
imp 2647 2662
imp 2611 2663
imp 2607 2664
all 2665
= 304 511
imp 2667 89
all 2668
imp 2669 89
= 1928 112
imp 2671 89
all 2672
imp 2673 89
s 1661
= 169 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 1909
all 2680
all 2681
s 2547
* 2683 5
s 2684
= 563 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 127
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2682 2699
imp 2700 89
imp 2701 89
imp 232 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 510 1909
all 2711
all 2712
imp 2713 547
imp 2714 89
imp 2715 89
imp 232 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 108
imp 2710 2725
imp 2674 2726
imp 2670 2727
all 2728
all 2729
= 304 1509
imp 2731 89
all 2732
imp 2733 89
imp 2003 1464
imp 2735 89
imp 2736 89
imp 232 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 510 2000
all 2746
all 2747
imp 2748 547
imp 2749 89
imp 2750 89
imp 232 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 108
imp 2745 2760
imp 132 2761
imp 2734 2762
all 2763
all 2764
all 2765
spec 1495 252 1716
spec 2766 329 2767
spec 2730 17 2768
spec 2666 2489 2769
spec 2603 5 2770
spec 2384 252 2385
mp 2382 2772 2387
mp 1660 2773 1716
mp 1892 2771 2774
mp 840 2775 1716
* 112 511
s 2777
+ 2778 1
= 2779 2560
imp 2780 89
all 2781
imp 2782 89
+ 2565 2777
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 2554 2792
imp 2793 89
imp 2794 89
imp 232 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2137 2803
imp 752 1827
all 2805
all 2806
* 112 1509
s 2808
+ 2809 1
= 2810 758
imp 2811 89
all 2812
imp 2813 89
+ 763 2808
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 232 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 1963 2834
all 2835
spec 1248 252 1716
spec 2836 112 2837
spec 2804 1 2838
mp 1552 2839 1716
mp 2542 2776 2840
mp 2504 2841 1716
mp 2469 2493 2842
intro 2843
mp 1561 1716 1716
intro 2845
intro 2846
mp 1563 1716 2847
intro 2848
dne 2849
mp 1561 2844 2850
intro 2851
mp 1556 1716 1716
intro 2853
intro 2854
mp 1563 1716 2855
intro 2856
dne 2857
mp 1556 2852 2858
intro 2859
mp 1564 1716 1716
intro 2861
intro 2862
mp 1566 1716 2863
intro 2864
dne 2865
mp 1564 2860 2866
intro 2867
mp 1552 1716 1716
intro 2869
intro 2870
mp 1566 1716 2871
intro 2872
dne 2873
mp 1552 2868 2874
intro 2875
mp 1567 2876 1716
mp 2114 1716 2877
intro 2878
gen 2879
mp 1569 2464 2880
intro 2881
dne 2882
intro 2883
intro 2884
intro 2885
intro 2886
intro 2887
gen 2888
gen 2889
gen 2890
gen 2891
gen 2892
mp 1596 2415 2893
intro 2894
= 882 5
imp 2896 89
all 2897
imp 2898 89
imp 192 121
imp 2899 2900
spec 1344 5 1716
spec 2901 1 2902
= 1501 127
imp 2904 89
all 2905
imp 2906 89
= 1557 1769
imp 2908 89
all 2909
imp 2910 89
+ 1774 252
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
imp 1766 2920
imp 2921 89
imp 2922 89
imp 232 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 1552 2899
imp 2931 2932
imp 2907 2933
= 1651 252
imp 2935 89
all 2936
imp 2937 89
imp 2186 1677
all 2939
all 2940
= 563 2192
imp 2942 89
all 2943
imp 2944 89
+ 2197 127
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 2941 2954
imp 2955 89
imp 2956 89
imp 232 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2137 1341
imp 2965 2966
imp 2938 2967
all 2968
= 1803 112
imp 2970 89
all 2971
imp 2972 89
= 169 1661
imp 2974 89
all 2975
imp 2976 89
imp 2977 1827
all 2978
all 2979
* 2547 5
s 2981
= 563 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 127
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
imp 2980 2996
imp 2997 89
imp 2998 89
imp 232 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 510 1827
all 3008
all 3009
imp 3010 547
imp 3011 89
imp 3012 89
imp 232 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 1341
imp 3007 3022
imp 2973 3023
all 3024
all 3025
imp 1912 1464
imp 3027 89
imp 3028 89
imp 232 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 2724 1341
imp 3037 3038
imp 132 3039
all 3040
all 3041
all 3042
spec 1482 127 1716
spec 3043 112 3044
spec 3026 17 3045
spec 2969 5 3046
spec 2934 1 3047
mp 132 3048 1716
mp 1475 3049 1716
mp 558 3050 1716
mp 1341 2903 3051
= 0 1
imp 3053 89
imp 308 3054
spec 189 0 1716
spec 3055 1 3056
imp 1552 308
mp 1487 2378 1716
spec 2377 17 3059
spec 3058 1 3060
mp 558 3061 1716
mp 308 3057 3062
= 1 5
refl 1
law 3065
subst 3064 1 0 1716 3066
mp 3053 3063 3067
intro 3068
mp 192 3052 3069
intro 3070
intro 3071
intro 3072
intro 3073
gen 3074
gen 3075
gen 3076
gen 3077
gen 3078
mp 1496 2895 3079
intro 3080
imp 1691 89
all 3082
imp 1963 89
all 3084
imp 3085 89
spec 1349 252 1716
spec 3086 1 3087
* 127 1
= 3089 112
imp 3090 89
all 3091
imp 3092 89
* 252 1
= 3094 5
imp 3095 89
all 3096
imp 3097 89
imp 2126 2920
imp 3099 89
imp 3100 89
imp 232 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
* 395 112
s 3110
+ 3111 1
= 3112 1769
imp 3113 89
all 3114
imp 3115 89
+ 1774 3110
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 2126 3125
imp 3126 89
imp 3127 89
imp 232 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
* 309 127
s 3137
+ 3138 1
= 3139 2192
imp 3140 89
all 3141
imp 3142 89
+ 2197 3137
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 89
imp 2189 3152
imp 3153 89
imp 3154 89
imp 232 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
* 127 5
= 3164 1
imp 2217 3165
imp 3163 3166
imp 2977 1909
all 3168
all 3169
imp 3170 2996
imp 3171 89
imp 3172 89
imp 232 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 330 2982
imp 3182 89
all 3183
imp 3184 89
+ 2987 112
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 3170 3194
imp 3195 89
imp 3196 89
imp 232 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 104
imp 3181 3206
all 3207
imp 2748 1363
imp 3209 89
imp 3210 89
imp 232 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 2759 104
imp 3219 3220
all 3221
all 3222
spec 1379 395 1716
spec 3223 127 3224
spec 3208 882 3225
spec 3167 17 3226
imp 1069 1827
all 3228
all 3229
* 329 5
s 3231
= 3139 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 3137
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 89
imp 3230 3246
imp 3247 89
imp 3248 89
imp 232 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
+ 1661 309
= 169 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 1827
all 3263
all 3264
* 309 112
s 3266
+ 3267 1
+ 511 252
s 3269
* 3270 5
s 3271
= 3268 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 3266
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3265 3286
imp 3287 89
imp 3288 89
imp 232 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3021 3297
+ 1811 395
= 169 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 1909
all 3304
all 3305
* 400 112
s 3307
+ 3308 1
+ 1509 127
s 3310
* 3311 5
s 3312
= 3309 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 3307
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
imp 3326 89
imp 3306 3327
imp 3328 89
imp 3329 89
imp 232 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 2049 3338
all 3339
= 1846 2192
imp 3341 89
all 3342
imp 3343 89
+ 2197 395
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 2941 3353
imp 3354 89
imp 3355 89
imp 232 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 2980 3194
imp 3365 89
imp 3366 89
imp 232 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 399 2000
all 3376
all 3377
imp 3378 436
imp 3379 89
imp 3380 89
imp 232 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 1893 395
= 169 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 2000
all 3395
all 3396
+ 1661 127
s 3398
* 3399 5
s 3400
= 1405 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 1403
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
imp 3414 89
imp 3397 3415
imp 3416 89
imp 3417 89
imp 232 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3389 3426
all 3427
all 3428
imp 3375 3429
v n15
* 5 3431
s 3432
+ 3433 1
= 3434 258
imp 3435 89
all 3436
imp 3437 89
+ 263 3432
= 127 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 251 3446
imp 399 3447
all 3448
all 3449
imp 3450 436
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 1399 3447
all 3462
all 3463
imp 3464 1423
imp 3465 89
imp 3466 89
imp 232 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3461 3475
all 3476
all 3477
imp 2049 3478
all 3479
spec 1440 395 1716
spec 3480 252 3481
spec 3430 112 3482
mp 3364 3483 1716
spec 3340 5 3484
spec 3298 1 3485
mp 1691 3486 1716
subst 3257 1037 127 1716 3487
mp 3136 3227 3488
mp 3109 3489 1716
= 882 882
= 3089 3164
imp 3492 89
spec 3493 1 1716
refl 882
law 3495
mp 3491 3494 3496
intro 3497
subst 3098 882 17 3490 3498
mp 3093 1716 3499
intro 3500
gen 3501
mp 3083 3088 3502
intro 3503
dne 3504
mp 886 1716 3505
intro 3506
gen 3507
mp 131 1716 3508
intro 3509
dne 3510
intro 3511
intro 3512
intro 3513
gen 3514
gen 3515
gen 3516
gen 3517
gen 3518
mp 1483 3081 3519
intro 3520
imp 752 527
all 3522
all 3523
imp 3524 772
imp 3525 89
imp 3526 89
imp 232 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
+ 400 748
= 169 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 527
all 3541
all 3542
+ 395 420
s 3544
* 3545 5
s 3546
= 1405 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 1403
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 89
imp 3543 3561
imp 3562 89
imp 3563 89
imp 232 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3535 3572
all 3573
imp 1436 3574
all 3575
imp 236 416
all 3577
all 3578
imp 3579 343
imp 3580 89
imp 3581 89
imp 232 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
+ 309 0
= 169 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 416
all 3596
all 3597
* 127 112
s 3599
+ 3600 1
+ 252 0
s 3602
* 3603 5
s 3604
= 3601 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 3599
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
imp 3618 89
imp 3598 3619
imp 3620 89
imp 3621 89
imp 232 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3590 3630
all 3631
ind 1436
+ 400 0
= 169 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 527
all 3639
all 3640
+ 395 0
s 3642
* 3643 5
s 3644
= 330 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 112
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
imp 3658 89
imp 3641 3659
imp 3660 89
imp 3661 89
imp 232 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 1 69
= 70 17
imp 236 527
all 3673
all 3674
imp 3675 343
imp 3676 89
imp 3677 89
imp 232 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 721
spec 723 112 1716
spec 3687 1 3688
mp 3590 3689 1716
subst 3064 1 51 3690 3066
spec 53 5 1716
subst 3672 51 1 3691 3692
refl 59
law 3694
subst 3671 59 5 3693 3695
imp 1069 527
all 3697
all 3698
= 1557 3232
imp 3700 89
all 3701
imp 3702 89
+ 3237 252
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 3711 89
imp 3699 3712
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
+ 17 0
+ 112 0
= 1 3725
add0 17
law 3727
refl 3724
law 3729
subst 3726 3724 17 3728 3730
subst 3723 17 3724 3731 1716
subst 3670 5 59 3696 3732
intro 3733
gen 3734
mp 3632 3633 3735
= 5 2489
imp 3737 89
imp 2172 3738
imp 3739 89
imp 3740 89
all 3741
= 169 1767
imp 3743 89
all 3744
imp 3745 89
imp 3746 1525
all 3747
all 3748
s 531
* 3750 5
s 3751
= 330 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 112
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
imp 3765 89
imp 3749 3766
imp 3767 89
imp 3768 89
imp 232 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
* 1 395
= 5 3778
imp 3779 89
imp 2599 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3777 3785
imp 752 1677
all 3787
all 3788
imp 3789 772
imp 3790 89
imp 3791 89
imp 232 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
* 1 309
= 5 3801
imp 3802 89
imp 3021 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3800 3808
all 3809
spec 808 127 1716
spec 3810 5 3811
spec 3786 1 3812
mp 3535 3813 1716
+ 511 1767
= 169 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 1525
all 3820
all 3821
* 395 127
s 3823
+ 3824 1
+ 309 531
s 3826
* 3827 5
s 3828
= 3825 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 3823
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
imp 3842 89
imp 3822 3843
imp 3844 89
imp 3845 89
imp 232 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
+ 1509 2190
= 169 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 1677
all 3860
all 3861
s 3536
* 3863 5
s 3864
= 330 3865
imp 3866 89
all 3867
imp 3868 89
* 1 3865
+ 3870 112
= 17 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
imp 3878 89
imp 3862 3879
imp 3880 89
imp 3881 89
imp 232 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
* 882 252
* 3164 395
= 3892 1
* 112 2489
* 127 691
= 3895 3089
= 1 17
refl 5
law 3898
subst 3897 5 2489 1716 3899
refl 3894
law 3901
subst 3896 2489 5 3900 3902
* 1 1219
= 1 3895
= 3895 1
* 798 252
* 452 1
* 5 3089
= 3908 3909
spec 86 1 1716
spec 85 112 3911
spec 3910 252 3912
= 3892 3778
* 1 127
= 3089 3915
spec 66 112 1716
spec 3916 1 3917
refl 3891
law 3919
subst 3914 882 798 3918 3920
= 1 3892
* 3164 1
* 127 59
= 3923 3924
* 252 5
* 3926 1
* 252 59
= 3927 3928
all 3929
spec 86 112 1716
spec 3930 1 3931
spec 3925 252 3932
subst 3922 3891 3894 3933 3920
subst 3906 3891 3907 3921 3934
subst 3906 3907 3904 3913 3935
subst 3905 3894 3904 3936 3902
subst 3893 3907 3904 3913 3921
subst 3893 3904 3894 3937 3938
subst 3893 3894 148 3903 3939
imp 1069 1677
all 3941
all 3942
* 3137 511
s 3944
+ 3945 1
= 3946 3232
imp 3947 89
all 3948
imp 3949 89
+ 3237 3944
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 89
imp 3943 3959
imp 3960 89
imp 3961 89
imp 232 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
s 133
+ 127 168
+ 252 112
s 3973
= 3974 1
+ 17 127
+ 51 3976
+ 252 329
= 1 3978
= 3978 1
+ 51 17
+ 127 3981
+ 51 112
+ 252 3983
= 3984 1
+ 51 133
+ 51 3973
= 3987 304
+ 1 252
= 1501 3989
spec 15 127 1716
spec 3990 17 3991
refl 3986
law 3993
subst 3988 133 3976 3992 3994
+ 252 304
+ 51 1501
= 3996 3997
+ 395 8
+ 5 1651
= 3999 4000
all 4001
spec 34 127 1716
spec 4002 51 4003
spec 3998 17 4004
subst 3985 3986 3977 3995 4005
= 3978 1501
= 329 1
+ 17 51
+ 1 112
= 113 4010
spec 15 17 1716
spec 4011 51 4012
+ 112 51
= 1 4014
= 4014 1
s 3724
s 3725
= 4018 193
refl 4017
law 4020
subst 4019 3724 17 3728 4021
addS 17 0
law 4023
subst 4016 4017 168 4022 4024
refl 4009
law 4026
subst 4015 4009 168 4025 4027
subst 4008 4009 3981 4013 4028
refl 3972
law 4030
subst 4007 168 3981 4029 4031
subst 3980 3982 3977 4006 4032
subst 3979 3972 3977 4033 4031
+ 3976 51
+ 112 252
+ 4036 51
= 4037 1
+ 51 127
+ 17 4039
+ 112 304
+ 51 113
= 4041 4042
+ 127 8
+ 5 128
= 4044 4045
all 4046
spec 34 17 1716
spec 4047 51 4048
spec 4043 127 4049
+ 127 51
+ 17 4051
+ 252 51
+ 112 4053
= 4054 113
spec 3990 51 3991
refl 4052
law 4057
subst 4055 4051 4039 4056 4058
+ 4036 1
+ 112 1501
= 4060 4061
+ 127 5
+ 4063 1
= 4064 4044
all 4065
spec 23 17 1716
spec 4066 127 4067
spec 4062 51 4068
subst 4038 4052 4040 4059 4069
subst 4038 4040 3977 4050 4070
s 3976
= 1 4037
+ 3976 0
s 4074
+ 4036 0
s 4076
= 4077 193
add0 3976
law 4079
refl 4075
law 4081
subst 4078 4074 3976 4080 4082
addS 3976 0
law 4084
subst 4038 4075 4072 4083 4085
refl 4035
law 4087
subst 4073 4035 4072 4086 4088
= 3974 193
refl 3971
law 4091
subst 4090 133 3976 3992 4092
subst 3975 4072 4035 4089 4093
subst 3975 4035 3977 4071 4094
subst 3975 3977 3972 4034 4095
+ 511 309
= 169 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 1525
all 4102
all 4103
+ 309 252
s 4105
* 4106 5
s 4107
= 3112 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 3110
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
imp 4121 89
imp 4104 4122
imp 4123 89
imp 4124 89
imp 232 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
+ 1509 400
= 169 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 1677
all 4139
all 4140
s 1395
* 4142 5
s 4143
= 330 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 112
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
imp 4157 89
imp 4141 4158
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
s 4134
= 169 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 1677
all 4175
all 4176
s 4142
* 4178 5
s 4179
= 2779 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 2777
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 4193 89
imp 4177 4194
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
imp 4169 4205
spec 2836 133 2837
spec 4206 882 4207
= 3268 4144
imp 4209 89
all 4210
imp 4211 89
+ 4149 3266
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 4141 4221
imp 4222 89
imp 4223 89
imp 232 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 2599 4232
spec 4233 1 1716
mp 2172 4234 1716
mp 4133 4208 4235
subst 3970 3971 3972 4096 4236
subst 3890 3891 148 3940 4237
intro 4238
mp 3737 1716 1716
intro 4240
intro 4241
mp 3739 1716 4242
intro 4243
dne 4244
mp 3737 4239 4245
intro 4246
mp 2172 1716 1716
intro 4248
intro 4249
mp 3739 1716 4250
intro 4251
dne 4252
mp 2172 4247 4253
intro 4254
mp 3740 4255 1716
mp 3854 1716 4256
intro 4257
gen 4258
mp 3742 3814 4259
intro 4260
dne 4261
intro 4262
gen 4263
intro 4264
gen 4265
mp 3576 3736 4266
intro 4267
gen 4268
gen 4269
gen 4270
mp 1441 3521 4271
intro 4272
imp 3746 416
all 4274
all 4275
= 563 3752
imp 4277 89
all 4278
imp 4279 89
+ 3757 127
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4280 4286
imp 4287 89
imp 4288 89
imp 4276 4289
imp 4290 89
imp 4291 89
imp 232 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4276 3766
imp 4301 89
imp 4302 89
imp 232 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 104
imp 4300 4312
all 4313
all 4314
imp 1378 4315
all 4316
= 563 219
imp 4318 89
all 4319
imp 4320 89
+ 224 127
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 328 4330
imp 4331 89
imp 4332 89
imp 232 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 354 104
imp 4341 4342
all 4343
all 4344
ind 1378
= 17 1
imp 3590 721
spec 723 17 1716
spec 4348 1 4349
mp 354 4350 1716
subst 3064 1 51 4351 3066
spec 4348 5 4349
mp 4341 4353 1716
subst 4347 51 1 4352 4354
intro 4355
intro 4356
gen 4357
gen 4358
mp 4345 4346 4359
imp 1448 1541
imp 4361 89
imp 4362 89
imp 232 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
= 17 3915
imp 4372 89
imp 4371 4373
imp 4374 89
imp 4375 89
all 4376
imp 2508 527
all 4378
all 4379
= 330 2517
imp 4381 89
all 4382
imp 4383 89
+ 2522 112
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 4380 4393
imp 4394 89
imp 4395 89
imp 232 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 1794 3738
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4404 4409
imp 752 1525
all 4411
all 4412
imp 4413 772
imp 4414 89
imp 4415 89
imp 232 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 1738 3780
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4424 4429
all 4430
spec 808 112 1716
spec 4431 17 4432
spec 4410 5 4433
mp 4300 4434 1716
= 17 2489
imp 4436 89
imp 1794 4437
imp 4438 89
imp 4439 89
all 4440
= 563 2517
imp 4442 89
all 4443
imp 4444 89
+ 2522 127
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4380 4454
imp 4455 89
imp 4456 89
imp 232 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 2551 1525
all 4466
all 4467
= 330 2560
imp 4469 89
all 4470
imp 4471 89
+ 2565 112
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 89
imp 4468 4481
imp 4482 89
imp 4483 89
imp 232 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 2941 2206
imp 4493 89
imp 4494 89
imp 232 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 3780
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4492 4508
spec 3810 112 3811
spec 4509 5 4510
mp 4465 4511 1716
= 112 17
= 127 1
* 17 395
= 4515 1
= 1 112
mp 4436 1716 1716
intro 4518
intro 4519
mp 4438 1716 4520
intro 4521
dne 4522
refl 17
law 4524
subst 4517 17 2489 4523 4525
= 4515 3778
= 563 1769
imp 4528 89
all 4529
imp 4530 89
+ 1774 127
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 89
imp 1766 4540
imp 4541 89
imp 4542 89
imp 232 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
= 1557 2192
imp 4552 89
all 4553
imp 4554 89
+ 2197 252
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 4563 89
imp 2941 4564
imp 4565 89
imp 4566 89
imp 232 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4503 4347
imp 4575 4576
imp 3375 104
imp 3007 4578
all 4579
spec 4580 5 1716
spec 4577 1 4581
= 112 253
imp 4583 89
imp 4551 4584
mp 4551 1716 1716
intro 4586
intro 4587
mp 4585 1716 4588
intro 4589
dne 4590
mp 4551 4582 4591
mp 1794 1716 1716
intro 4593
intro 4594
mp 4438 1716 4595
intro 4596
dne 4597
mp 1794 4592 4598
refl 253
law 4600
subst 4527 5 1 4599 4601
subst 4516 2489 17 4526 4602
mp 4583 1716 1716
intro 4604
intro 4605
mp 4585 1716 4606
intro 4607
dne 4608
subst 4514 253 17 4603 4609
mp 4513 1716 4610
intro 4611
gen 4612
mp 4441 4512 4613
intro 4614
dne 4615
mp 37 1716 4616
intro 4617
gen 4618
mp 4377 4435 4619
intro 4620
dne 4621
intro 4622
intro 4623
gen 4624
gen 4625
intro 4626
gen 4627
mp 4317 4360 4628
gen 4629
mp 1380 4273 4630
intro 4631
imp 783 89
all 4633
imp 4634 89
imp 1348 4635
all 4636
imp 720 89
all 4638
imp 4639 89
ind 1348
spec 4638 51 1716
spec 287 1 1716
mp 287 4642 4643
intro 4644
mp 4640 4641 4645
imp 4311 89
all 4647
imp 4648 89
* 1 17
spec 4647 4650 1716
* 112 395
s 4652
+ 4653 1
= 4654 3752
imp 4655 89
all 4656
imp 4657 89
+ 3757 4652
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 4276 4667
imp 4668 89
imp 4669 89
imp 232 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 797 4678
* 112 309
s 4680
+ 4681 1
= 4682 758
imp 4683 89
all 4684
imp 4685 89
+ 763 4680
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 3524 4695
imp 4696 89
imp 4697 89
imp 232 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 1394 4706
all 4707
spec 1248 17 1716
spec 4708 5 4709
spec 4679 1 4710
mp 831 4711 1716
mp 1245 4651 4712
intro 4713
mp 4649 1716 4714
intro 4715
gen 4716
mp 1347 1716 4717
intro 4718
dne 4719
intro 4720
gen 4721
mp 4637 4646 4722
gen 4723
mp 1350 4632 4724
intro 4725
+ 148 1
= 4727 17
imp 4728 89
all 4729
imp 4730 89
= 113 148
imp 4732 89
all 4733
imp 4734 89
= 128 146
imp 4736 89
all 4737
imp 4738 89
= 147 5
imp 4740 89
all 4741
imp 4742 89
imp 4743 1117
imp 4739 4744
= 1501 17
imp 4746 89
all 4747
imp 4748 89
= 1501 5
imp 4750 89
all 4751
imp 4752 89
imp 108 4753
imp 4749 4754
all 4755
spec 125 17 1716
spec 4756 70 4757
spec 4745 5 4758
= 128 3164
imp 4760 89
all 4761
imp 4762 89
imp 308 4763
spec 903 17 1716
spec 4764 1 4765
imp 3054 308
imp 97 4767
spec 210 0 1716
spec 4768 1 4769
spec 97 1 1716
mp 97 4770 4771
refl 0
law 4773
subst 191 0 1 1716 4774
mp 191 1716 4775
intro 4776
mp 3054 4772 4777
mp 308 4766 4778
mp 4735 4759 4779
= 148 1
imp 4781 4743
spec 110 70 1716
spec 4782 5 4783
mp 1338 4784 1716
mp 4731 4780 4785
intro 4786
* 17 0
mul0 17
law 4789
= 148 882
refl 70
law 4792
subst 4791 1 0 1716 4793
subst 4781 4788 0 4790 4794
= 1 148
subst 4796 70 5 1716 4793
subst 4347 70 0 4795 4797
mp 393 1716 4798
intro 4799
mp 192 4787 4800
mp 117 1716 4801
intro 4802
gen 4803
mp 1340 1716 4804
intro 4805
dne 4806
intro 4807
intro 4808
gen 4809
gen 4810
mp 1345 4726 4811
intro 4812
imp 296 89
spec 198 1 1716
mp 192 4815 1716
imp 503 191
imp 1394 571
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 499 4822
imp 495 4823
imp 4824 89
imp 1613 4825
imp 4826 89
imp 4827 89
imp 4817 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
= 330 691
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 451 4838
imp 4839 89
imp 4840 89
imp 1627 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 387 4846
imp 1500 4847
imp 4848 89
imp 394 4849
imp 4850 89
imp 4851 89
imp 1612 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
subst 3897 5 193 1716 3899
= 1265 691
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 1263 4863
imp 4864 89
imp 4865 89
imp 1627 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 1259 4871
imp 1500 4872
imp 4873 89
imp 1255 4874
imp 4875 89
imp 4876 89
imp 1612 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
spec 1291 17 1716
imp 391 89
imp 1117 89
imp 4885 1722
spec 486 17 1716
spec 4886 51 4887
mp 4884 4888 1716
mp 383 4883 4889
spec 4882 1 4890
subst 4857 193 5 4858 4891
mp 4833 1716 4892
intro 4893
gen 4894
mp 196 4816 4895
intro 4896
dne 4897
mp 1335 1716 4898
intro 4899
spec 1333 0 1716
imp 391 297
imp 3590 863
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 308 4907
imp 383 4908
imp 4909 89
imp 299 4910
imp 4911 89
imp 4912 89
imp 4902 4913
imp 4914 89
spec 1328 5 1716
subst 4915 0 1 3067 4916
mp 376 4901 4917
intro 4918
mp 1335 1716 4919
intro 4920
mp 192 4900 4921
intro 4922
dne 4923
mp 1335 1716 4924
intro 4925
imp 391 4915
spec 1331 5 1716
spec 4927 1 4928
mp 296 4929 1716
mp 376 4901 4930
intro 4931
mp 1335 1716 4932
intro 4933
mp 4814 4926 4934
intro 4935
dne 4936
gen 4937
gen 4938
mp 1337 4813 4939
intro 4940
intro 4774
mp 298 1716 4942
mp 299 1716 4942
= 217 51
imp 4945 89
all 4946
imp 4947 89
spec 181 51 1716
imp 121 1253
imp 383 4950
imp 108 1253
imp 303 4952
all 4953
spec 125 216 1716
spec 4954 5 4955
spec 4951 51 4956
mp 303 4957 1716
mp 296 4958 1716
mp 4948 4949 4959
intro 4960
dne 4961
intro 4962
intro 4963
mp 370 4944 4964
intro 4965
mp 373 4943 4966
intro 4967
intro 4968
gen 4969
gen 4970
mp 1332 4941 4971
intro 4972
mp 1297 1716 4942
mp 1298 1716 4942
spec 181 0 1716
= 2 0
imp 4977 89
all 4978
imp 4979 89
imp 97 308
imp 1302 4981
spec 2371 0 2372
spec 4982 0 4983
mp 1302 4984 1716
spec 92 0 1716
mp 4980 4985 4986
mp 1302 4976 4987
intro 4988
dne 4989
intro 4990
intro 4991
mp 1322 4975 4992
intro 4993
mp 1325 4974 4994
intro 4995
gen 4996
mp 1329 4973 4997
intro 4998
s 6
= 5000 0
imp 5001 191
= 304 256
imp 5003 89
all 5004
imp 5005 89
= 8 1264
imp 5007 89
all 5008
imp 5009 89
s 1264
+ 5011 1
= 5012 452
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 5019 89
imp 447 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5006 5025
imp 383 5026
imp 5027 89
imp 5002 5028
imp 5029 89
imp 5030 89
imp 392 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 1289 5036
all 5037
imp 296 191
= 51 0
imp 5040 191
= 304 51
imp 5042 89
all 5043
imp 5044 89
= 217 355
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 1296 5050
imp 5051 89
imp 5052 89
imp 831 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5045 5058
imp 303 5059
imp 5060 89
imp 5041 5061
imp 5062 89
imp 5063 89
imp 5039 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
ind 1289
imp 5040 297
= 217 1307
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 1296 5076
imp 5077 89
imp 5078 89
imp 720 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5045 5084
imp 1253 5085
imp 5086 89
imp 5071 5087
imp 5088 89
imp 5089 89
imp 1297 5090
imp 5091 89
spec 5067 0 1716
spec 378 1 1716
spec 377 51 5094
mp 1253 5095 1716
mp 5092 5093 5096
intro 5097
mp 5069 5070 5098
= 256 0
imp 5100 191
= 304 1264
imp 5102 89
all 5103
imp 5104 89
= 8 756
imp 5106 89
all 5107
imp 5108 89
s 756
+ 5110 1
= 5111 253
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
imp 5118 89
imp 1394 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5105 5124
imp 495 5125
imp 5126 89
imp 5101 5127
imp 5128 89
imp 5129 89
imp 4817 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
= 304 329
imp 5136 89
all 5137
imp 5138 89
= 168 0
imp 5140 191
= 8 420
imp 5142 89
all 5143
imp 5144 89
+ 756 1
= 5146 253
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 1394 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5139 5159
imp 495 5160
imp 5161 89
imp 5141 5162
imp 5163 89
imp 5164 89
imp 4817 5165
imp 5166 89
imp 5167 5159
imp 5139 5168
imp 495 5169
imp 4854 4846
imp 387 5171
imp 1500 5172
all 5173
spec 478 17 1716
spec 5174 6 5175
spec 5170 1 5176
mp 383 5177 1716
spec 483 5 1716
mp 1259 5178 5179
mp 1286 5180 1716
= 1264 0
imp 5182 191
= 304 756
imp 5184 89
all 5185
imp 5186 89
= 8 3750
imp 5188 89
all 5189
imp 5190 89
s 3750
+ 5192 1
= 5193 691
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5191 5198
imp 5199 89
imp 5200 89
imp 1627 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5187 5206
imp 1500 5207
imp 5208 89
imp 5183 5209
imp 5210 89
imp 5211 89
imp 1612 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 503 1254
imp 5100 1254
imp 3746 527
all 5220
all 5221
imp 5222 3766
imp 5223 89
imp 5224 89
imp 232 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 5119
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5105 5238
imp 495 5239
imp 5240 89
imp 5219 5241
imp 5242 89
imp 5243 89
imp 5218 5244
imp 5245 89
spec 5215 6 1716
imp 1505 5140
imp 191 5140
imp 2511 4393
imp 5250 89
imp 5251 89
imp 232 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
= 169 691
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 204 5265
imp 5266 89
imp 5267 89
imp 5260 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 308 5273
imp 1500 5274
imp 5275 89
imp 5249 5276
imp 5277 89
imp 5278 89
imp 5248 5279
imp 5280 89
+ 452 1
= 5282 1264
imp 5283 89
all 5284
imp 5285 89
* 17 252
+ 5287 1
= 5288 5
imp 5289 89
all 5290
imp 5291 89
= 8 5287
imp 5293 89
all 5294
imp 5295 89
= 452 1
imp 5296 5297
imp 5292 5298
spec 214 798 1716
spec 5299 256 5300
= 5111 5
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5306 5109
spec 490 256 1716
spec 5307 798 5308
mp 5017 5309 1716
mp 5286 5301 5310
mp 1269 5311 1716
imp 752 416
all 5313
all 5314
= 4654 758
imp 5316 89
all 5317
imp 5318 89
+ 763 4652
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5327 89
imp 5315 5328
imp 5329 89
imp 5330 89
imp 232 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5233 5281
imp 1500 5340
= 169 310
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 204 5346
imp 5347 89
imp 5348 89
imp 1738 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 308 5354
imp 1660 5355
imp 5356 89
imp 855 5357
imp 5358 89
imp 5359 89
imp 1723 5360
imp 5361 89
imp 1627 5362
imp 1660 5363
all 5364
spec 880 112 1716
spec 5365 6 5366
spec 5341 798 5367
mp 495 5368 1716
= 4682 3752
imp 5370 89
all 5371
imp 5372 89
+ 3757 4680
= 17 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
imp 5381 89
imp 5222 5382
imp 5383 89
imp 5384 89
imp 232 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 558 5393
= 2514 758
imp 5395 89
all 5396
imp 5397 89
+ 763 2512
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5406 89
imp 4413 5407
imp 5408 89
imp 5409 89
imp 232 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 1627 5418
all 5419
spec 1248 112 1716
spec 5420 5 5421
spec 5394 1 5422
mp 447 5423 1716
mp 5339 5369 5424
subst 5281 798 256 5312 5425
mp 5246 5247 5426
intro 5427
mp 5217 1716 5428
intro 5429
imp 5100 393
imp 558 5119
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5105 5436
imp 495 5437
imp 5438 89
imp 5431 5439
imp 5440 89
imp 5441 89
imp 504 5442
imp 5443 89
spec 5215 5 1716
imp 5182 505
imp 1552 5201
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5187 5451
imp 1500 5452
imp 5453 89
imp 5446 5454
imp 5455 89
imp 5456 89
imp 1506 5457
imp 5458 89
imp 5115 5459
imp 5109 5460
imp 558 5461
imp 5187 5462
imp 1500 5463
= 304 3750
imp 5465 89
all 5466
imp 5467 89
= 756 0
imp 5469 393
= 8 2515
imp 5471 89
all 5472
imp 5473 89
s 2515
+ 5475 1
= 5476 310
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 1738 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5468 5489
imp 1660 5490
imp 5491 89
imp 5470 5492
imp 5493 89
imp 5494 89
imp 1723 5495
imp 5496 89
imp 5197 5497
imp 5191 5498
imp 1627 5499
imp 5468 5500
imp 1660 5501
all 5502
imp 1807 393
= 563 401
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 562 5509
imp 5510 89
imp 5511 89
imp 3021 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 499 5517
imp 1802 5518
imp 5519 89
imp 506 5520
imp 5521 89
imp 5522 89
imp 5504 5523
imp 5524 89
imp 1695 5525
imp 451 5526
imp 1691 5527
imp 499 5528
imp 1802 5529
all 5530
all 5531
spec 592 112 1716
spec 5532 256 5533
spec 5503 5 5534
spec 5464 1 5535
mp 495 5536 1716
spec 483 168 1716
mp 5105 5537 5538
mp 447 5539 1716
= 330 1264
imp 5541 89
all 5542
imp 5543 89
= 25 420
imp 5545 89
all 5546
imp 5547 89
imp 1586 108
imp 5548 5549
spec 125 1 1716
spec 124 168 5551
spec 5550 256 5552
mp 1263 5553 1716
spec 102 168 1716
mp 5544 5554 5555
mp 5010 5540 5556
mp 5016 5557 1716
mp 5444 5445 5558
intro 5559
mp 5217 1716 5560
intro 5561
mp 5017 5430 5562
intro 5563
dne 5564
intro 5565
mp 1269 1716 1716
intro 5567
intro 5568
mp 1271 1716 5569
intro 5570
dne 5571
mp 1269 5566 5572
intro 5573
mp 1263 1716 1716
intro 5575
intro 5576
mp 1271 1716 5577
intro 5578
dne 5579
mp 1263 5574 5580
intro 5581
mp 1272 1716 1716
intro 5583
intro 5584
mp 1274 1716 5585
intro 5586
dne 5587
mp 1272 5582 5588
intro 5589
mp 447 1716 1716
intro 5591
intro 5592
mp 1274 1716 5593
intro 5594
dne 5595
mp 447 5590 5596
intro 5597
mp 1275 5598 1716
mp 5217 1716 5599
intro 5600
gen 5601
mp 1277 5181 5602
intro 5603
dne 5604
mp 5135 1716 5605
intro 5606
gen 5607
mp 1288 1716 5608
intro 5609
dne 5610
intro 5611
gen 5612
mp 5038 5099 5613
intro 5614
gen 5615
mp 1292 4999 5616
intro 5617
* 127 395
s 5619
+ 5620 1
= 5621 3752
imp 5622 89
all 5623
imp 5624 89
+ 3757 5619
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 4276 5634
imp 5635 89
imp 5636 89
imp 232 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
* 252 309
s 5646
+ 5647 1
= 5648 2517
imp 5649 89
all 5650
imp 5651 89
+ 2522 5646
= 17 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
imp 5660 89
imp 4380 5661
imp 5662 89
imp 5663 89
imp 232 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 7 958
imp 5673 89
all 5674
imp 5675 89
* 1 958
+ 5677 5
= 395 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
imp 5685 251
imp 2508 5686
all 5687
all 5688
imp 5689 89
imp 5660 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 1084 251
imp 2551 5698
all 5699
all 5700
imp 5701 89
imp 4480 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
* 17 127
= 511 1154
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 1152 5716
imp 5717 89
imp 5718 251
imp 399 5719
all 5720
all 5721
imp 5722 89
imp 435 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
all 5731
all 5732
spec 1177 5 1716
spec 5733 1 5734
spec 1175 329 5735
spec 5710 5711 5736
* 395 400
s 5738
+ 5739 1
= 5740 2560
imp 5741 89
all 5742
imp 5743 89
+ 2565 5738
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 4468 5753
imp 5754 89
imp 5755 89
imp 232 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 2616 1677
all 5765
all 5766
* 309 511
s 5768
+ 5769 1
= 5770 2622
imp 5771 89
all 5772
imp 5773 89
+ 2627 5768
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 89
imp 5767 5783
imp 5784 89
imp 5785 89
imp 232 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
= 112 225
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 223 5799
imp 5800 89
= 252 244
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 242 5806
imp 5807 89
= 252 1517
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 1516 5813
imp 5814 89
imp 5808 5815
imp 2551 5816
all 5817
all 5818
= 112 5745
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5744 5824
imp 5825 89
imp 5826 89
imp 5819 5827
imp 5828 89
imp 5829 89
imp 5801 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
spec 5792 5 1716
spec 5833 1 1716
* 51 112
s 5838
= 217 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 51
= 127 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
= 304 748
imp 5853 89
all 5854
imp 5855 89
= 304 1767
imp 5857 89
all 5858
imp 5859 89
* 51 127
s 5861
= 7 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5
= 252 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
* 51 17
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 112 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5875 5890
imp 5860 5891
spec 5688 0 1716
spec 5892 51 5893
spec 483 252 1716
mp 5856 5894 5895
mp 5852 5896 1716
mp 232 1716 5897
= 5 309
imp 5899 89
* 256 252
s 5901
= 514 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 512
= 395 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
+ 256 1
= 5916 2190
imp 5917 89
all 5918
imp 5919 89
= 1265 2547
imp 5921 89
all 5922
imp 5923 89
* 1264 395
s 5925
= 7 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 5
= 309 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
* 1264 127
s 5940
= 7 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 5
= 252 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
imp 5939 5954
imp 5924 5955
* 1 400
imp 1161 5685
imp 2616 5958
all 5959
spec 5960 6 1716
spec 5956 5957 5961
= 330 5
imp 5963 89
all 5964
imp 5965 89
= 1265 6
imp 5967 89
all 5968
imp 5969 89
imp 5966 5970
spec 175 6 1716
spec 5971 309 5972
mp 1445 5973 1716
mp 5920 5962 5974
= 330 511
imp 5976 89
all 5977
imp 5978 89
* 329 395
s 5980
= 7 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 5
= 309 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
= 1512 5926
imp 5995 89
all 5996
imp 5997 89
+ 5931 1510
= 309 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 5994 6006
imp 5979 6007
* 256 309
s 6009
= 1664 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 1662
= 400 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 1161 6023
imp 2186 6024
all 6025
spec 6026 5 1716
spec 6008 1 6027
mp 1445 6028 1716
all 5960
imp 2679 1194
all 6031
all 6032
= 330 2547
imp 6034 89
all 6035
imp 6036 89
imp 683 5994
imp 6037 6038
imp 6033 6039
s 1811
= 169 6041
imp 6042 89
all 6043
imp 6044 89
* 168 511
s 6046
= 7 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 5
= 1509 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
imp 6060 1161
imp 6045 6061
all 6062
all 6063
imp 5685 1161
imp 2616 6065
imp 6064 6066
all 6067
* 168 1509
s 6069
= 7 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 5
= 1661 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 1193
imp 1069 6084
all 6085
all 6086
imp 1084 1193
imp 1201 6088
imp 6087 6089
all 6090
all 6091
* 168 1661
s 6093
= 7 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 5
= 1811 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
= 1509 1077
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 1075 6112
imp 6113 89
imp 6107 6114
imp 1069 6115
all 6116
all 6117
= 400 1125
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 1123 6123
imp 6124 89
imp 6125 6060
imp 1201 6126
imp 6118 6127
all 6128
all 6129
all 6130
* 168 1811
s 6132
= 7 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 5
= 1893 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 1084
imp 1069 6147
all 6148
all 6149
imp 1208 6083
imp 1201 6151
imp 6150 6152
all 6153
all 6154
all 6155
all 6156
= 1984 1186
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 1184 6162
imp 6163 89
imp 6164 1084
imp 1069 6165
all 6166
all 6167
= 1811 1077
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 1075 6173
imp 6174 89
imp 1208 6175
imp 1201 6176
imp 6168 6177
all 6178
all 6179
all 6180
all 6181
all 6182
spec 1217 252 1716
spec 6183 127 6184
spec 6157 112 6185
spec 6131 17 6186
spec 6092 1767 6187
spec 6068 5 6188
spec 6040 1 6189
mp 6030 6190 1716
mp 2508 6191 1716
mp 251 6192 1716
mp 5685 6029 6193
mp 5915 5975 6194
intro 6195
= 25 400
imp 6197 89
all 6198
imp 6199 89
imp 4347 89
imp 6201 5966
imp 121 6202
spec 210 5 1716
spec 6203 309 6204
= 330 6
imp 6206 89
all 6207
imp 6208 89
imp 6209 121
spec 896 5 1716
spec 6210 309 6211
mp 2508 6212 1716
mp 6200 6205 6213
mp 5900 6214 1716
mp 1445 6196 6215
mp 526 1716 6216
intro 6217
* 17 1509
s 6219
+ 6220 1
* 5000 127
s 6222
= 6221 6223
imp 6224 89
all 6225
imp 6226 89
* 1 6223
+ 6228 6219
= 252 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6227 6234
imp 6235 89
subst 3897 5 309 1716 3899
* 2683 127
s 6238
= 1512 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 1510
= 252 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
* 2190 112
s 6253
= 7 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 5
= 127 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
= 1928 6254
imp 6268 89
all 6269
imp 6270 89
+ 6259 309
= 127 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
* 2547 127
s 6280
= 2258 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 400
= 252 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
= 7 6281
imp 6295 89
all 6296
imp 6297 89
+ 6286 5
= 252 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
= 309 1
imp 6306 6307
imp 6294 6308
* 2612 252
s 6310
= 169 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 17
= 395 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
= 7 6311
imp 6325 89
all 6326
imp 6327 89
+ 6316 5
= 395 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 104
imp 6324 6337
all 6338
= 169 5981
imp 6340 89
all 6341
imp 6342 89
+ 5986 17
= 309 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 5994 104
imp 6351 6352
all 6353
all 6354
= 400 664
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 662 6360
imp 6361 89
= 400 676
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 675 6367
imp 6368 89
imp 6369 104
imp 6362 6370
all 6371
all 6372
all 6373
spec 689 112 1716
spec 6374 17 6375
spec 6355 309 6376
spec 6339 395 6377
spec 6309 1 6378
* 2190 252
s 6380
= 1928 6381
imp 6382 89
all 6383
imp 6384 89
* 1 6381
+ 6386 309
= 395 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6385 6392
imp 6393 89
= 2258 2190
imp 6395 89
all 6396
imp 6397 89
+ 2547 1
= 6399 2547
imp 6400 89
all 6401
imp 6402 89
* 2547 395
s 6404
= 7 6405
imp 6406 89
all 6407
imp 6408 89
* 1 6405
+ 6410 5
= 309 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6409 6416
imp 6417 89
imp 6418 6306
imp 6403 6419
spec 5960 309 1716
spec 6420 395 6421
spec 92 1767 1716
mp 6398 6422 6423
mp 6394 6424 1716
mp 6279 6379 6425
= 169 1002
imp 6427 89
all 6428
imp 6429 89
* 1 1002
+ 6431 17
= 252 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6430 6437
imp 6438 89
subst 6439 5 309 1716 1716
mp 6267 6426 6440
subst 6252 395 1 6441 1716
subst 6236 309 5 6237 6442
mp 526 1716 6443
intro 6444
mp 5900 6218 6445
intro 6446
dne 6447
intro 6448
intro 6449
gen 6450
gen 6451
mp 4380 1716 6452
mp 5660 6453 1716
intro 6454
mp 5663 5898 6455
intro 6456
mp 5666 5837 6457
intro 6458
mp 5835 5836 6459
intro 6460
intro 6461
mp 5689 1716 1716
intro 6463
intro 6464
mp 5691 1716 6465
intro 6466
dne 6467
mp 5689 6462 6468
intro 6469
mp 5660 1716 1716
intro 6471
intro 6472
mp 5691 1716 6473
intro 6474
dne 6475
mp 5660 6470 6476
intro 6477
mp 5692 6478 1716
mp 5794 1716 6479
intro 6480
gen 6481
mp 5694 1716 6482
intro 6483
dne 6484
mp 5764 1716 6485
intro 6486
gen 6487
mp 5697 5737 6488
intro 6489
dne 6490
intro 6491
mp 435 1716 1716
intro 6493
intro 6494
mp 821 1716 6495
intro 6496
dne 6497
mp 435 6492 6498
intro 6499
mp 820 1716 1716
intro 6501
intro 6502
mp 821 1716 6503
intro 6504
dne 6505
mp 820 6500 6506
intro 6507
mp 822 1716 1716
intro 6509
intro 6510
mp 824 1716 6511
intro 6512
dne 6513
mp 822 6508 6514
intro 6515
mp 232 1716 1716
intro 6517
intro 6518
mp 824 1716 6519
intro 6520
dne 6521
mp 232 6516 6522
intro 6523
mp 825 6524 1716
mp 5672 1716 6525
intro 6526
gen 6527
mp 827 1716 6528
intro 6529
dne 6530
mp 5645 1716 6531
intro 6532
gen 6533
mp 830 1716 6534
intro 6535
dne 6536
intro 6537
gen 6538
gen 6539
gen 6540
mp 1249 5618 6541
intro 6542
* 329 309
s 6544
= 7 6545
imp 6546 89
all 6547
imp 6548 89
* 1 6545
+ 6550 5
= 400 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6549 6556
imp 6557 89
imp 6558 89
all 6559
imp 1193 89
all 6561
imp 6562 89
= 1509 244
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 242 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
all 6573
spec 746 395 1716
spec 6574 252 6575
spec 6563 5 6576
= 169 6545
imp 6578 89
all 6579
imp 6580 89
+ 6550 17
= 400 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
* 420 400
s 6590
= 7 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 5
= 511 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
= 169 961
imp 6605 89
all 6606
imp 6607 89
* 1 961
+ 6609 17
= 395 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6608 6615
imp 6616 89
= 7 961
imp 6618 89
all 6619
imp 6620 89
+ 6609 5
= 395 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
* 420 395
s 6630
= 169 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 17
= 309 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
= 7 6631
imp 6645 89
all 6646
imp 6647 89
+ 6636 5
= 309 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
imp 6656 104
imp 6644 6657
* 531 309
s 6659
= 169 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 17
= 400 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
= 7 6660
imp 6674 89
all 6675
imp 6676 89
+ 6665 5
= 400 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 104
imp 6673 6686
all 6687
* 329 400
s 6689
= 169 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 17
= 511 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 7 6690
imp 6704 89
all 6705
imp 6706 89
+ 6695 5
= 511 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 104
imp 6703 6716
all 6717
all 6718
= 1509 664
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 662 6724
imp 6725 89
= 1509 676
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 675 6731
imp 6732 89
imp 6733 104
imp 6726 6734
all 6735
all 6736
all 6737
spec 689 252 1716
spec 6738 127 6739
spec 6719 17 6740
spec 6688 1 6741
spec 6658 5 6742
= 330 127
imp 6744 89
all 6745
imp 6746 89
= 563 252
imp 6748 89
all 6749
imp 6750 89
imp 6604 6656
imp 6751 6752
imp 399 6061
all 6754
spec 6755 17 1716
spec 6753 1 6756
mp 6747 6757 1716
mp 6558 6758 1716
mp 6629 6743 6759
mp 6617 6760 1716
subst 6604 1 5 6761 1716
mp 6589 1716 6762
intro 6763
gen 6764
mp 6560 6577 6765
intro 6766
dne 6767
intro 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
gen 6774
gen 6775
gen 6776
gen 6777
mp 1218 6543 6778
intro 6779
imp 562 908
imp 308 6781
all 6782
+ 252 17
+ 6784 1
= 6785 5
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6792 89
imp 308 6793
imp 6794 89
imp 6795 89
all 6796
+ 395 112
+ 6798 1
= 6799 5
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 911 6804
imp 6805 89
imp 6806 89
imp 308 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
spec 921 113 1716
spec 6812 5 6813
imp 1193 251
imp 510 6815
all 6816
all 6817
imp 6818 89
imp 1362 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 1161 1132
imp 399 6828
all 6829
all 6830
imp 6831 89
all 6832
imp 1556 908
imp 308 6834
all 6835
= 1651 5
imp 6837 89
all 6838
imp 6839 89
imp 1193 1132
imp 510 6841
all 6842
all 6843
imp 6844 89
all 6845
imp 6846 89
imp 6840 6847
imp 6836 6848
imp 308 6849
= 1803 5
imp 6851 89
all 6852
imp 6853 89
imp 6060 1132
imp 1069 6855
all 6856
all 6857
imp 6858 89
all 6859
imp 6860 89
imp 6854 6861
imp 911 6862
imp 308 6863
all 6864
= 1881 5
imp 6866 89
all 6867
imp 6868 89
= 1661 1077
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 1075 6874
imp 6875 89
imp 6876 1132
imp 1069 6877
all 6878
all 6879
imp 6880 89
all 6881
imp 6882 89
imp 6869 6883
imp 911 6884
imp 308 6885
all 6886
all 6887
spec 1145 127 1716
spec 6888 112 6889
spec 6865 17 6890
spec 6850 1 6891
mp 308 6892 1716
mp 6783 6893 1716
= 1501 6784
imp 6895 89
all 6896
imp 6897 89
= 1651 6798
imp 6899 89
all 6900
imp 6901 89
imp 6803 6840
imp 6902 6903
= 1803 17
imp 6905 89
all 6906
imp 6907 89
imp 108 6854
imp 6908 6909
all 6910
spec 125 127 1716
spec 6911 4063 6912
spec 6904 1 6913
= 4063 4063
spec 6896 5 1716
refl 4063
law 6917
mp 6915 6916 6918
intro 6919
mp 6898 6914 6920
mp 6789 6921 1716
mp 4753 6894 6922
= 1557 1450
imp 6924 89
all 6925
imp 6926 89
+ 1455 252
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6060 251
imp 1445 6936
all 6937
all 6938
imp 6939 89
imp 6935 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
* 531 112
s 6949
= 563 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 127
= 5 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
= 127 5678
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 5676 6968
imp 6969 89
= 112 5678
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 5676 6975
imp 6976 89
imp 6970 6977
imp 510 6978
all 6979
all 6980
imp 6981 89
imp 6963 6982
imp 6983 89
imp 6984 89
all 6985
imp 1556 993
imp 308 6987
all 6988
imp 1845 1055
imp 308 6990
all 6991
* 748 127
s 6993
= 169 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 17
= 5 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
= 252 1077
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 1075 7012
imp 7013 89
imp 7014 1091
imp 1445 7015
all 7016
all 7017
imp 7018 89
imp 7007 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 451 7024
imp 6992 7025
imp 499 7026
imp 451 949
imp 308 7028
all 7029
= 5 6610
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 6608 7035
imp 7036 89
= 395 1154
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 1152 7042
imp 7043 89
= 112 1154
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 1152 7049
imp 7050 89
imp 7044 7051
imp 1069 7052
all 7053
all 7054
imp 7055 89
imp 7037 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 562 7061
imp 7030 7062
imp 945 7063
all 7064
spec 1107 1 1716
spec 1106 5 7066
spec 7065 112 7067
spec 7027 17 7068
mp 387 7069 1716
mp 6989 7070 1716
= 6799 17
imp 7072 89
all 7073
imp 7074 89
= 113 6798
imp 7076 89
all 7077
imp 7078 89
+ 309 127
= 128 7080
imp 7081 89
all 7082
imp 7083 89
+ 7080 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
imp 7089 1117
imp 7084 7090
spec 4756 6784 4757
spec 7091 5 7092
+ 17 252
= 7094 6784
spec 7077 252 1716
spec 4011 252 4012
mp 7095 7096 7097
intro 7098
mp 7079 7093 7099
mp 7075 7100 1716
mp 117 7071 7101
= 1846 1769
imp 7103 89
all 7104
imp 7105 89
+ 1774 395
= 17 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7106 7112
imp 7113 89
imp 6083 251
imp 1763 7115
all 7116
all 7117
imp 7118 89
imp 7114 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
spec 7125 1 1716
imp 1193 6977
imp 510 7129
all 7130
all 7131
imp 7132 89
imp 6963 7133
imp 7134 89
spec 6943 17 1716
mp 6963 1716 1716
= 330 400
imp 7138 89
all 7139
imp 7140 89
= 252 5987
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 5985 7146
imp 7147 89
= 127 5987
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 5985 7153
imp 7154 89
imp 7148 7155
imp 7141 7156
= 252 1154
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 1152 7162
imp 7163 89
imp 7044 7164
imp 1763 7165
all 7166
spec 7167 5 1716
spec 7157 1 7168
mp 510 7169 1716
* 329 511
s 7171
= 7 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 5
= 1509 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 7148
imp 7141 7186
imp 6083 7044
imp 1763 7188
all 7189
spec 7190 5 1716
spec 7187 1 7191
mp 510 7192 1716
mp 1193 7193 1716
mp 6970 7170 7194
intro 7195
intro 7196
gen 7197
gen 7198
mp 7132 7137 7199
intro 7200
mp 7135 7136 7201
intro 7202
mp 6945 7128 7203
intro 7204
intro 7205
mp 6981 1716 1716
intro 7207
intro 7208
mp 6983 1716 7209
intro 7210
dne 7211
mp 6981 7206 7212
intro 7213
intro 7137
intro 7215
mp 6983 1716 7216
intro 7217
dne 7218
mp 6963 7214 7219
intro 7220
mp 6984 7221 1716
mp 7127 1716 7222
intro 7223
gen 7224
mp 6986 7102 7225
intro 7226
dne 7227
mp 6948 1716 7228
intro 7229
gen 7230
mp 6833 6923 7231
intro 7232
dne 7233
intro 7234
mp 6789 1716 1716
intro 7236
intro 7237
mp 6791 1716 7238
intro 7239
dne 7240
mp 6789 7235 7241
intro 7242
mp 6783 1716 1716
intro 7244
intro 7245
mp 6791 1716 7246
intro 7247
dne 7248
mp 6783 7243 7249
intro 7250
mp 6792 1716 1716
intro 7252
intro 7253
mp 6794 1716 7254
intro 7255
dne 7256
mp 6792 7251 7257
intro 7258
mp 308 1716 1716
intro 7260
intro 7261
mp 6794 1716 7262
intro 7263
dne 7264
mp 308 7259 7265
intro 7266
mp 6795 7267 1716
mp 6827 1716 7268
intro 7269
gen 7270
mp 6797 6814 7271
intro 7272
dne 7273
gen 7274
gen 7275
gen 7276
gen 7277
mp 1178 6780 7278
intro 7279
= 169 127
imp 7281 89
all 7282
imp 7283 89
imp 1161 6977
imp 7284 7285
all 7286
all 7287
imp 7288 89
all 7289
imp 7290 89
imp 451 7291
all 7292
= 25 17
imp 7294 89
all 7295
imp 7296 89
spec 7292 5 1716
spec 92 5 1716
mp 7297 7298 7299
intro 7300
= 169 420
imp 7302 89
all 7303
imp 7304 89
imp 7305 7285
all 7306
all 7307
imp 7308 89
all 7309
imp 7310 89
imp 1000 7311
imp 7292 7312
all 7313
= 2 17
imp 7315 89
all 7316
imp 7317 89
imp 236 1133
all 7319
all 7320
imp 7321 89
all 7322
imp 7323 89
imp 7318 7324
ind 7292
= 0 244
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 242 7331
imp 7332 89
imp 5685 7333
imp 236 7334
all 7335
all 7336
spec 7322 0 1716
= 169 17
imp 7339 89
all 7340
imp 7341 89
spec 181 5 1716
= 330 0
imp 7344 89
all 7345
imp 7346 89
imp 97 5966
imp 7347 7348
= 563 17
imp 7350 89
all 7351
imp 7352 89
imp 108 1586
imp 7353 7354
all 7355
spec 125 6 1716
spec 7356 0 7357
spec 7349 5 7358
mp 236 7359 1716
spec 97 5 1716
mp 7318 7360 7361
mp 7342 7343 7362
intro 7363
dne 7364
intro 7365
intro 7366
gen 7367
gen 7368
mp 7337 7338 7369
intro 7370
intro 7371
mp 7325 7326 7372
mp 451 1716 1716
= 169 531
imp 7375 89
all 7376
imp 7377 89
imp 1193 1091
imp 7378 7379
all 7380
all 7381
imp 7382 89
all 7383
imp 7384 89
imp 5994 89
all 7386
imp 1161 89
all 7388
imp 7389 89
= 511 244
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 242 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
all 7400
spec 746 252 1716
spec 7401 127 7402
spec 7390 5 7403
imp 6060 7051
imp 752 7405
all 7406
all 7407
imp 7408 89
all 7409
imp 7410 89
* 420 252
s 7412
= 169 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 17
= 5 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
imp 7164 7051
imp 399 7427
all 7428
all 7429
imp 7430 89
imp 7426 7431
imp 7432 89
imp 7433 89
all 7434
= 59 395
imp 7436 89
all 7437
imp 7438 89
imp 1556 7439
imp 308 7440
all 7441
* 531 395
s 7443
= 169 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 17
= 5 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
= 395 1186
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 1184 7462
imp 7463 89
= 112 1186
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 1184 7469
imp 7470 89
imp 7464 7471
imp 510 7472
all 7473
all 7474
imp 7475 89
imp 7457 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 1556 7481
imp 7442 7482
imp 1487 7483
= 59 309
imp 7485 89
all 7486
imp 7487 89
imp 451 7488
imp 308 7489
all 7490
= 5 6582
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 6581 7496
imp 7497 89
= 309 6053
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 6051 7503
imp 7504 89
= 112 6053
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 6051 7510
imp 7511 89
imp 7505 7512
imp 1069 7513
all 7514
all 7515
imp 7516 89
imp 7498 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 1845 7522
imp 7491 7523
imp 1892 7524
all 7525
= 400 1077
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 1075 7531
imp 7532 89
imp 7533 1091
imp 1069 7534
all 7535
all 7536
imp 7537 89
imp 1065 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 451 7543
imp 1058 7544
imp 499 7545
all 7546
all 7547
spec 1107 5 1716
spec 7548 112 7549
spec 7526 17 7550
spec 7484 1 7551
mp 945 7552 1716
imp 1927 7439
imp 308 7554
spec 7555 1 1716
mp 308 7556 1716
= 128 395
imp 7558 89
all 7559
imp 7560 89
imp 4753 108
imp 2242 7562
spec 124 112 5551
spec 7563 252 7564
mp 562 7565 1716
mp 7561 7566 1716
mp 1845 7557 7567
intro 7568
intro 7569
gen 7570
mp 952 7553 7571
= 1803 127
imp 7573 89
all 7574
imp 7575 89
imp 6869 108
imp 6200 7577
spec 124 395 5551
spec 7578 112 7579
* 420 309
s 7581
= 7 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 5
= 400 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
imp 7595 2257
= 8 511
imp 7597 89
all 7598
imp 7599 89
imp 1193 7600
all 7601
= 8 1509
imp 7603 89
all 7604
imp 7605 89
imp 6570 7606
all 7607
all 7608
spec 1112 395 1716
spec 7609 252 7610
spec 7602 17 7611
spec 7596 1 7612
mp 5994 7613 1716
mp 1927 7580 7614
mp 7576 7615 1716
mp 562 7572 7616
imp 6083 7471
imp 3746 7618
all 7619
all 7620
imp 7621 89
all 7622
imp 7623 89
spec 7622 1 1716
= 5 252
imp 7626 89
= 330 309
imp 7628 89
all 7629
imp 7630 89
= 395 6708
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 6707 7636
imp 7637 89
= 127 6708
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 6707 7643
imp 7644 89
imp 7638 7645
imp 7631 7646
= 252 6053
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 6051 7652
imp 7653 89
imp 7505 7654
imp 1445 7655
all 7656
spec 7657 5 1716
spec 7647 1 7658
mp 399 7659 1716
* 329 1509
s 7661
= 7 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 5
= 1661 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
imp 7675 7638
imp 7631 7676
imp 6107 7505
imp 1445 7678
all 7679
spec 7680 5 1716
spec 7677 1 7681
mp 399 7682 1716
mp 6060 7683 1716
mp 7164 7660 7684
intro 7685
= 25 395
imp 7687 89
all 7688
imp 7689 89
spec 6203 252 6204
spec 6210 252 6211
mp 752 7692 1716
mp 7690 7691 7693
mp 7627 7694 1716
mp 399 7686 7695
mp 7051 1716 7696
intro 7697
* 6 400
s 7699
= 169 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 17
= 127 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
subst 3897 5 252 1716 3899
* 748 511
s 7715
= 7 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 5
= 1509 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
* 1767 400
s 7730
= 7 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 5
= 127 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
= 563 7716
imp 7745 89
all 7746
imp 7747 89
+ 7721 127
= 1509 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7748 7754
imp 7755 89
* 1767 1509
s 7757
= 1557 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 252
= 1661 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
= 7 7758
imp 7772 89
all 7773
imp 7774 89
+ 7763 5
= 1661 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
imp 7783 4514
imp 7771 7784
* 2190 1661
s 7786
= 169 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 17
= 1811 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 7 7787
imp 7801 89
all 7802
imp 7803 89
+ 7792 5
= 1811 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 104
imp 7800 7813
all 7814
* 329 1811
s 7816
= 169 7817
imp 7818 89
all 7819
imp 7820 89
* 1 7817
+ 7822 17
= 1893 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7821 7828
imp 7829 89
= 7 7817
imp 7831 89
all 7832
imp 7833 89
+ 7822 5
= 1893 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
imp 7842 104
imp 7830 7843
all 7844
all 7845
= 1984 664
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 662 7851
imp 7852 89
= 1984 676
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 675 7858
imp 7859 89
imp 7860 104
imp 7853 7861
all 7862
all 7863
all 7864
spec 689 511 1716
spec 7865 400 7866
spec 7846 252 7867
spec 7815 112 7868
spec 7785 1 7869
mp 7756 7870 1716
mp 7729 7871 1716
subst 7744 112 1 7872 1716
intro 7873
* 6 1509
s 7875
= 169 7876
imp 7877 89
all 7878
imp 7879 89
* 1 7876
+ 7881 17
= 1661 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7880 7887
imp 7888 89
= 1 395
refl 252
law 7891
subst 7890 252 5 7714 7892
subst 7889 5 252 7893 1716
mp 7729 7874 7894
subst 7713 252 5 7714 7895
mp 7051 1716 7896
intro 7897
mp 7627 7698 7898
intro 7899
dne 7900
intro 7901
intro 7902
gen 7903
gen 7904
mp 7408 7625 7905
intro 7906
intro 7907
mp 7430 1716 1716
intro 7909
intro 7910
mp 7432 1716 7911
intro 7912
dne 7913
mp 7430 7908 7914
intro 7915
mp 7426 1716 1716
intro 7917
intro 7918
mp 7432 1716 7919
intro 7920
dne 7921
mp 7426 7916 7922
intro 7923
mp 7433 7924 1716
mp 7624 1716 7925
intro 7926
gen 7927
mp 7435 7617 7928
intro 7929
dne 7930
mp 7411 1716 7931
intro 7932
gen 7933
mp 7387 7404 7934
intro 7935
dne 7936
mp 7385 1716 7937
intro 7938
gen 7939
mp 7290 7374 7940
intro 7941
dne 7942
intro 7943
= 25 168
imp 7945 89
all 7946
imp 7947 89
imp 186 108
imp 7948 7949
spec 124 193 5551
spec 7950 17 7951
spec 102 1 1716
mp 102 7952 7953
mp 1000 7954 1716
mp 451 7944 7955
intro 7956
intro 7957
gen 7958
mp 7314 7373 7959
mp 7293 7301 7960
intro 7961
intro 7962
intro 7963
gen 7964
gen 7965
gen 7966
gen 7967
mp 1146 7280 7968
intro 7969
mp 248 1716 1716
intro 7971
intro 7972
mp 250 1716 7973
intro 7974
dne 7975
+ 5 243
= 7977 127
spec 2240 243 1716
* 5 658
+ 17 7980
= 7981 1
= 1 252
refl 127
law 7984
subst 7983 127 244 1716 7985
= 25 42
spec 15 5 1716
spec 7987 243 7988
subst 7982 244 127 7986 7989
mp 7978 7979 7990
intro 7991
mp 2242 1716 7992
intro 7993
gen 7994
mp 247 7976 7995
intro 7996
dne 7997
intro 7998
gen 7999
gen 8000
gen 8001
gen 8002
mp 1113 7970 8003
intro 8004
* 6 252
s 8006
* 8007 1
* 7413 17
s 8009
= 8008 8010
imp 8011 89
all 8012
imp 8013 89
imp 1722 8014
all 8015
imp 8016 89
all 8017
imp 204 949
imp 308 8019
all 8020
* 6 395
s 8022
* 8023 1
* 5981 17
s 8025
= 8024 8026
imp 8027 89
all 8028
imp 8029 89
imp 1000 8030
all 8031
imp 8032 89
all 8033
imp 8034 89
imp 8021 8035
imp 945 8036
spec 1017 17 1716
spec 8037 5 8038
mp 499 8039 1716
mp 1058 8040 1716
= 330 7413
imp 8042 89
all 8043
imp 8044 89
+ 7418 112
= 5 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 1161 7051
imp 399 8054
all 8055
all 8056
imp 8057 89
imp 8053 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
* 658 5
s 8064
* 657 252
+ 8066 17
* 8065 8067
+ 252 8068
= 8069 664
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 662 8074
imp 8075 89
* 7444 112
s 8077
* 7443 309
+ 8079 127
* 8078 8080
+ 309 8081
= 8082 1077
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 1075 8087
imp 8088 89
imp 1084 8089
imp 1069 8090
all 8091
all 8092
imp 8093 89
imp 8076 8094
imp 8095 89
s 643
* 237 127
+ 8098 5
* 8097 8099
+ 127 8100
spec 8061 8101 1716
= 25 657
imp 8103 89
all 8104
imp 8105 89
imp 121 6209
spec 175 5 1716
spec 8107 237 8108
= 128 657
imp 8110 89
all 8111
imp 8112 89
= 25 127
imp 8114 89
all 8115
imp 8116 89
= 113 252
imp 8118 89
all 8119
imp 8120 89
imp 4753 121
imp 8121 8122
= 128 17
imp 8124 89
all 8125
imp 8126 89
imp 108 1117
imp 8127 8128
all 8129
spec 125 5 1716
spec 8130 112 8131
spec 8123 237 8132
mp 8117 8133 1716
+ 5861 1
= 8135 657
imp 8136 89
all 8137
imp 8138 89
= 128 5861
imp 8140 89
all 8141
imp 8142 89
* 51 252
= 1501 8144
imp 8145 89
all 8146
imp 8147 89
+ 8144 1
= 8149 5
imp 8150 89
all 8151
imp 8152 89
imp 8153 4753
imp 8148 8154
= 1651 17
imp 8156 89
all 8157
imp 8158 89
imp 108 6840
imp 8159 8160
all 8161
spec 125 112 1716
spec 8162 5838 8163
spec 8155 237 8164
= 112 5838
imp 4514 4753
spec 110 112 1716
spec 8167 5838 8168
= 1 5861
spec 56 112 1716
refl 5838
law 8172
subst 8170 5838 112 8171 8173
mp 8166 8169 8174
mp 8143 8165 8175
= 128 127
imp 8177 89
all 8178
imp 8179 89
= 304 420
imp 8181 89
all 8182
imp 8183 89
= 8149 421
imp 8185 89
all 8186
imp 8187 89
imp 4753 8188
imp 8184 8189
= 304 531
imp 8191 89
all 8192
imp 8193 89
+ 5876 1
= 8195 532
imp 8196 89
all 8197
imp 8198 89
imp 108 8199
imp 8194 8200
all 8201
= 8195 148
imp 8203 89
all 8204
imp 8205 89
imp 108 8206
imp 499 8207
all 8208
all 8209
spec 157 51 1716
spec 8210 168 8211
spec 8202 112 8212
spec 8190 112 8213
spec 483 17 1716
mp 5139 8214 8215
spec 92 112 1716
mp 8180 8216 8217
mp 8139 8176 8218
mp 8113 8134 8219
mp 8106 8109 8220
mp 662 1716 8221
* 1 8099
+ 8223 127
* 8224 238
+ 8225 5
= 8101 8226
spec 8071 8224 1716
s 1032
* 8229 8067
+ 252 8230
* 1 8067
+ 8232 252
* 8233 658
+ 8234 17
= 8231 8235
* 7413 1
s 8237
* 7412 395
+ 8239 5
* 8238 8240
+ 395 8241
* 1 8240
+ 8243 395
* 8244 7413
+ 8245 5
= 8242 8246
all 8247
* 7444 1
s 8249
* 7443 17
+ 8251 5
* 8250 8252
+ 17 8253
* 1 8252
+ 8255 17
* 8256 7444
+ 8257 5
= 8254 8258
all 8259
all 8260
spec 1030 237 1716
spec 8261 127 8262
spec 8248 5 8263
spec 8236 1 8264
mp 8227 8228 8265
intro 8266
mp 8073 8222 8267
intro 8268
mp 8076 1716 8269
* 1071 1
= 8271 8081
imp 8272 89
all 8273
imp 8274 89
* 6545 1
= 8276 5
imp 8277 89
all 8278
imp 8279 89
+ 400 5
= 8281 6582
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 6581 8286
imp 8287 89
imp 8280 8288
imp 6589 8289
+ 8239 112
* 8010 8291
= 169 6591
imp 8293 89
all 8294
imp 8295 89
+ 6596 17
= 511 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8296 8302
imp 8303 89
* 6591 1
= 8305 5
imp 8306 89
all 8307
imp 8308 89
+ 511 5
= 8310 8297
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8296 8315
imp 8316 89
imp 8309 8317
imp 8304 8318
all 8319
= 169 7172
imp 8321 89
all 8322
imp 8323 89
+ 7177 17
= 1509 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8324 8330
imp 8331 89
* 7172 1
= 8333 5
imp 8334 89
all 8335
imp 8336 89
+ 1509 5
= 8338 8325
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8324 8343
imp 8344 89
imp 8337 8345
imp 8332 8346
all 8347
all 8348
= 1661 664
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 662 8354
imp 8355 89
+ 1661 5
= 8357 664
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 662 8362
imp 8363 89
imp 1036 8364
imp 8356 8365
all 8366
all 8367
all 8368
spec 1050 395 1716
spec 8369 252 8370
spec 8349 5 8371
spec 8320 1 8372
spec 8290 8292 8373
mp 1084 8374 1716
= 8271 8078
imp 8376 89
all 8377
imp 8378 89
* 748 309
s 8380
* 8381 127
s 8382
= 8276 8383
imp 8384 89
all 8385
imp 8386 89
* 8383 5
= 8276 8388
imp 8389 89
all 8390
imp 8391 89
imp 8387 8392
= 8305 17
imp 8394 89
all 8395
imp 8396 89
= 8305 69
imp 8398 89
all 8399
imp 8400 89
imp 8397 8401
all 8402
spec 893 8007 1716
spec 8403 8010 8404
spec 8393 8291 8405
= 7 395
imp 8407 89
all 8408
imp 8409 89
* 6 309
s 8411
* 8412 1
= 8413 8383
imp 8414 89
all 8415
imp 8416 89
imp 8410 8417
spec 8418 5 1716
mp 1069 8419 1716
mp 8379 8406 8420
mp 8275 8375 8421
intro 8422
intro 8423
gen 8424
gen 8425
mp 8093 8270 8426
intro 8427
mp 8096 8102 8428
intro 8429
mp 8063 1716 8430
intro 8431
gen 8432
mp 8018 8041 8433
intro 8434
dne 8435
intro 8436
intro 8437
intro 8438
gen 8439
gen 8440
gen 8441
gen 8442
mp 1108 8005 8443
intro 8444
mp 662 1716 1716
intro 8446
intro 8447
mp 670 1716 8448
intro 8449
dne 8450
mp 662 1716 8451
mp 668 1716 1716
intro 8453
intro 8454
mp 670 1716 8455
intro 8456
dne 8457
+ 395 17
= 8459 8046
imp 8460 89
all 8461
imp 8462 89
= 8237 17
imp 8464 89
all 8465
+ 309 112
+ 7449 127
= 8467 8468
imp 8469 89
all 8470
imp 8471 89
* 8 7413
+ 8473 112
= 8459 8474
spec 8470 8 1716
* 18 7444
+ 8477 127
= 4010 8478
* 5 7413
+ 8480 112
= 1 309
refl 395
law 8483
subst 8482 395 8481 1716 8484
* 17 7444
+ 8486 127
+ 8487 1
= 8488 8478
* 7444 5
= 1 8490
refl 8237
law 8492
subst 8491 8237 17 1716 8493
subst 4517 17 8237 8494 4525
+ 8487 8490
= 8496 1
* 127 252
* 1 8498
* 5 8498
+ 253 112
+ 8500 8501
+ 5 8502
+ 2489 8503
+ 8499 8504
+ 1 8505
= 1 8478
= 8478 1
+ 8500 253
+ 5 8509
+ 2489 8510
+ 8499 8511
+ 1 8512
+ 8513 112
* 252 395
* 5 8515
* 17 8515
+ 8517 4515
+ 17 8518
+ 691 8519
+ 8516 8520
+ 5 8521
+ 8522 127
= 8523 1
+ 8512 112
+ 1 8525
+ 8521 127
+ 5 8527
= 8528 8
= 8527 1
+ 8511 112
+ 8499 8531
+ 8520 127
+ 8516 8533
+ 8516 1
= 8534 8535
= 8533 1
+ 8510 112
+ 2489 8538
+ 8519 127
+ 691 8540
= 8541 2465
= 8540 1
+ 8509 112
+ 5 8544
+ 8518 127
+ 17 8546
= 8547 25
+ 8518 1
+ 4515 1
+ 8517 8550
= 8549 8551
* 395 309
* 112 8553
+ 8554 5
+ 8555 1
+ 8554 8
= 8556 8557
all 8558
spec 23 8500 1716
spec 8559 253 8560
spec 8552 112 8561
refl 8545
law 8563
subst 8548 8544 8502 8562 8564
+ 8519 1
+ 17 8549
= 8566 8567
+ 112 8
= 159 8569
all 8570
spec 23 5 1716
spec 8571 8509 8572
spec 8568 112 8573
subst 8543 8545 8503 8565 8574
refl 8539
law 8576
subst 8542 8538 8503 8575 8577
+ 8520 1
+ 691 8566
= 8579 8580
+ 2470 5
+ 8582 1
+ 2470 8
= 8583 8584
all 8585
spec 23 2489 1716
spec 8586 8510 8587
spec 8581 112 8588
subst 8537 8539 8504 8578 8589
refl 8532
law 8591
subst 8536 8531 8504 8590 8592
+ 8521 1
+ 8516 8579
= 8594 8595
* 17 8553
+ 8597 5
+ 8598 1
+ 8597 8
= 8599 8600
all 8601
spec 23 8499 1716
spec 8602 8511 8603
spec 8596 112 8604
subst 8530 8532 8505 8593 8605
refl 8526
law 8607
subst 8529 8525 8505 8606 8608
+ 8522 1
+ 5 8594
= 8610 8611
spec 23 1 1716
spec 22 8512 8613
spec 8612 112 8614
subst 8524 8526 8506 8609 8615
+ 1 127
= 8478 8617
= 8477 1
+ 8498 252
+ 51 8620
* 13 8621
+ 5 17
+ 8515 395
+ 51 8624
* 8623 8625
= 8626 1
+ 8499 2489
+ 1 8628
+ 8629 8510
+ 8516 691
+ 5 8631
+ 8632 8519
= 8633 1
+ 8628 8510
+ 1 8635
+ 8631 8519
+ 5 8637
= 8638 8
+ 8631 1
+ 8516 2465
= 8640 8641
spec 8602 2489 8603
spec 8642 8510 8643
refl 8636
law 8645
subst 8639 8635 8512 8644 8646
+ 8632 1
+ 5 8640
= 8648 8649
spec 22 8628 8613
spec 8650 8510 8651
subst 8634 8636 8513 8647 8652
* 1 8621
* 5 8621
+ 8654 8655
* 5 8625
* 17 8625
+ 8657 8658
= 8659 1
+ 8629 8655
+ 8632 8658
= 8662 8648
= 8658 1
* 5 51
* 5 8620
+ 8665 8666
* 17 51
* 17 8624
+ 8668 8669
= 8670 1
+ 5 8666
+ 17 8669
= 8673 25
+ 8515 1
* 17 8675
+ 8517 70
= 8676 8677
* 112 8
+ 148 882
= 8679 8680
all 8681
spec 74 5 1716
spec 8682 8498 8683
spec 8678 252 8684
refl 8672
law 8686
subst 8674 8666 8509 8685 8687
+ 1 8669
= 8670 8689
refl 8667
law 8691
subst 8690 8665 5 3692 8692
subst 8671 8672 8510 8688 8693
* 17 304
+ 8668 70
= 8695 8696
spec 8682 51 8683
spec 8697 8620 8698
subst 8664 8667 8510 8694 8699
refl 8661
law 8701
subst 8663 8655 8510 8700 8702
+ 1 8658
= 8659 8704
= 8657 1
* 1 8620
+ 52 8707
* 5 8624
+ 8665 8709
= 8710 1
+ 1 8707
+ 5 8709
= 8713 8
* 5 8675
+ 8516 59
= 8715 8716
spec 74 1 1716
spec 73 8498 8718
spec 8717 252 8719
refl 8712
law 8721
subst 8714 8707 8628 8720 8722
+ 1 8709
= 8710 8724
spec 53 1 1716
refl 8708
law 8727
subst 8725 52 1 8726 8728
subst 8711 8712 8629 8723 8729
* 5 304
+ 8665 59
= 8731 8732
spec 73 51 8718
spec 8733 8620 8734
subst 8706 8708 8629 8730 8735
refl 8656
law 8737
subst 8705 8654 8629 8736 8738
subst 8660 8661 8630 8703 8739
* 8623 1
+ 59 70
= 8741 8742
spec 80 1 1716
spec 79 5 8744
spec 8743 8621 8745
subst 8627 8656 8630 8740 8746
subst 8627 8630 8513 8653 8747
* 13 7413
* 8623 7444
= 8750 8741
= 7444 1
+ 8620 51
+ 8624 51
= 8754 1
+ 51 252
+ 8498 8756
+ 8515 304
+ 51 8675
= 8758 8759
+ 8553 8
+ 8553 1
+ 5 8762
= 8761 8763
all 8764
spec 34 8498 1716
spec 8765 51 8766
spec 8760 252 8767
+ 8498 4053
+ 395 51
+ 8515 8770
= 8771 8675
+ 1 395
= 1651 8773
spec 15 252 1716
spec 8774 51 8775
refl 8769
law 8777
subst 8772 4053 8756 8776 8778
+ 8624 1
+ 8515 1651
= 8780 8781
+ 8553 5
+ 8783 1
= 8784 8761
all 8785
spec 23 8498 1716
spec 8786 252 8787
spec 8782 51 8788
subst 8755 8769 8757 8779 8789
subst 8755 8757 8621 8768 8790
s 8620
= 1 8754
+ 8620 0
s 8794
+ 8624 0
s 8796
= 8797 193
add0 8620
law 8799
refl 8795
law 8801
subst 8798 8794 8620 8800 8802
addS 8620 0
law 8804
subst 8755 8795 8792 8803 8805
refl 8753
law 8807
subst 8793 8753 8792 8806 8808
= 7444 193
= 7443 1
* 4039 252
* 8756 395
= 8813 1
+ 252 8498
spec 8774 8498 8775
+ 8144 8498
* 51 395
+ 8818 8515
+ 1 8515
= 8819 8820
spec 56 252 1716
refl 8817
law 8823
subst 8821 8144 252 8822 8824
* 8756 1
+ 55 3094
= 8826 8827
+ 51 5
* 8829 1
+ 55 59
= 8830 8831
all 8832
spec 80 51 1716
spec 8833 127 8834
spec 8828 252 8835
subst 8814 8817 8815 8825 8836
subst 8814 8815 8620 8816 8837
= 7443 3778
= 531 1
= 1 4053
= 4053 1
+ 127 0
s 8843
= 3603 193
add0 127
law 8846
refl 8844
law 8848
subst 8845 8843 127 8847 8849
addS 127 0
law 8851
subst 8842 8844 420 8850 8852
refl 4051
law 8854
subst 8841 4051 420 8853 8855
subst 8840 4051 4039 4056 8856
refl 7412
law 8858
subst 8839 420 4039 8857 8859
subst 8811 8812 8620 8838 8860
refl 7413
law 8862
subst 8810 7412 8620 8861 8863
subst 8752 8792 8753 8809 8864
subst 8752 8753 8621 8791 8865
refl 8749
law 8867
subst 8751 7413 8621 8866 8868
= 8477 7449
spec 7987 1 7988
refl 8473
law 8872
subst 8870 8 13 8871 8873
subst 8619 8749 8622 8869 8874
subst 8619 8622 8513 8748 8875
refl 8474
law 8877
subst 8618 8473 8513 8876 8878
subst 8508 8514 8506 8616 8879
subst 8507 8474 8506 8880 8878
+ 8503 8629
+ 4515 127
+ 8517 8883
+ 17 8884
+ 8885 8632
= 8886 1
+ 2489 8502
+ 8499 8888
+ 1 8889
+ 5 8890
+ 691 8884
+ 8516 8892
+ 5 8893
+ 17 8894
= 8895 1
+ 5 8889
+ 1 8897
+ 17 8893
+ 5 8899
= 8900 8
= 8899 1
+ 5 8888
+ 8499 8903
+ 17 8892
+ 8516 8905
= 8906 8535
+ 17 2465
+ 691 25
= 8908 8909
+ 5 113
= 8569 8911
all 8912
spec 34 5 1716
spec 8913 2489 8914
spec 8910 8502 8915
refl 8904
law 8917
subst 8907 8903 8504 8916 8918
+ 17 8535
+ 8516 25
= 8920 8921
spec 8913 8499 8914
spec 8922 8888 8923
subst 8902 8904 8505 8919 8924
refl 8898
law 8926
subst 8901 8897 8505 8925 8927
spec 8913 1 8914
spec 32 8889 8929
subst 8896 8898 8506 8928 8930
+ 8502 8629
+ 5 8932
+ 8884 8632
+ 17 8934
= 8935 25
= 8934 1
+ 2489 8501
+ 8499 8938
+ 1 8939
+ 8500 8940
+ 691 8883
+ 8516 8942
+ 5 8943
+ 8517 8944
= 8945 1
+ 8500 8939
+ 1 8947
+ 8517 8943
+ 5 8949
= 8950 8
= 8949 1
+ 8500 8938
+ 8499 8953
+ 8517 8942
+ 8516 8955
= 8956 8535
+ 8517 2465
+ 8517 1
+ 691 8959
= 8958 8960
+ 8554 1
+ 5 8962
= 8557 8963
all 8964
spec 34 8500 1716
spec 8965 2489 8966
spec 8961 8501 8967
refl 8954
law 8969
subst 8957 8953 8888 8968 8970
+ 8517 8535
+ 8516 8959
= 8972 8973
spec 8965 8499 8966
spec 8974 8938 8975
subst 8952 8954 8889 8971 8976
refl 8948
law 8978
subst 8951 8947 8889 8977 8979
+ 8517 8
+ 5 8959
= 8981 8982
spec 8965 1 8966
spec 8983 8939 8984
subst 8946 8948 8890 8980 8985
+ 8501 8629
+ 8500 8987
+ 8883 8632
+ 8517 8989
= 8990 8959
= 8989 1
+ 2489 112
+ 8499 8993
+ 1 8994
+ 253 8995
+ 691 127
+ 8516 8997
+ 5 8998
+ 4515 8999
= 9000 1
+ 253 8994
+ 1 9002
+ 4515 8998
+ 5 9004
= 9005 8
= 9004 1
+ 253 8993
+ 8499 9008
+ 4515 8997
+ 8516 9010
= 9011 8535
+ 4515 2465
+ 691 8550
= 9013 9014
+ 4680 8
+ 4680 1
+ 5 9017
= 9016 9018
all 9019
spec 34 253 1716
spec 9020 2489 9021
spec 9015 112 9022
refl 9009
law 9024
subst 9012 9008 8938 9023 9025
+ 4515 8535
+ 8516 8550
= 9027 9028
spec 9020 8499 9021
spec 9029 8993 9030
subst 9007 9009 8939 9026 9031
refl 9003
law 9033
subst 9006 9002 8939 9032 9034
+ 4515 8
+ 5 8550
= 9036 9037
spec 9020 1 9021
spec 9038 8994 9039
subst 9001 9003 8940 9035 9040
+ 112 8629
+ 253 9042
+ 127 8632
+ 4515 9044
= 9045 8550
= 9044 1
+ 112 8628
+ 1 9048
+ 127 8631
+ 5 9050
= 9051 8
= 9050 1
+ 112 2489
+ 8499 9054
+ 127 691
+ 8516 9056
= 9057 8535
= 128 8617
spec 15 112 1716
spec 9059 2489 9060
refl 9055
law 9062
subst 9058 9054 8993 9061 9063
+ 127 8535
+ 8516 128
= 9065 9066
+ 252 8
+ 5 1501
= 9068 9069
all 9070
spec 34 112 1716
spec 9071 8499 9072
spec 9067 2489 9073
subst 9053 9055 8994 9064 9074
refl 9049
law 9076
subst 9052 9048 8994 9075 9077
spec 9071 1 9072
spec 4046 8628 9079
subst 9047 9049 8995 9078 9080
refl 9043
law 9082
subst 9046 9042 8995 9081 9083
+ 8883 1
+ 4515 128
= 9085 9086
+ 4680 5
+ 9088 1
= 9089 9016
all 9090
spec 23 253 1716
spec 9091 112 9092
spec 9087 8629 9093
subst 8992 9043 8996 9084 9094
subst 8992 8996 8940 9041 9095
refl 8988
law 9097
subst 8991 8987 8940 9096 9098
+ 8884 1
+ 8517 9085
= 9100 9101
spec 8559 8501 8560
spec 9102 8629 9103
subst 8937 8988 8941 9099 9104
subst 8937 8941 8890 8986 9105
refl 8933
law 9107
subst 8936 8932 8890 9106 9108
+ 8885 1
+ 17 9100
= 9110 9111
spec 8571 8502 8572
spec 9112 8629 9113
subst 8887 8933 8891 9109 9114
subst 8887 8891 8506 8931 9115
+ 8503 8237
+ 8885 8490
= 9118 9110
= 8490 1
* 8621 1
* 8625 5
= 9122 1
* 8620 1
+ 55 9124
* 8624 5
+ 218 9126
= 9127 1
+ 1 9124
+ 5 9126
= 9130 8
= 9126 1
* 8498 1
+ 9133 3094
* 8515 5
* 395 5
+ 9135 9136
= 9137 1
+ 8499 3094
+ 8516 9136
= 9140 8535
* 395 1
= 9142 3778
spec 66 252 1716
spec 9143 1 9144
refl 9139
law 9146
subst 9141 3094 2489 9145 9147
+ 1 9136
= 9137 9149
= 9135 1
* 127 2489
* 252 691
= 9153 1
* 3915 252
* 253 1
* 5 3094
= 9156 9157
spec 85 127 3911
spec 9158 252 9159
* 3089 252
* 3926 395
= 9162 3778
= 3094 2489
spec 66 127 1716
spec 9164 1 9165
refl 9161
law 9167
subst 9163 3089 3915 9166 9168
= 1 9162
* 9136 1
* 395 59
= 9171 9172
all 9173
spec 86 127 1716
spec 9174 1 9175
spec 3929 252 9176
subst 9170 9161 9152 9177 9168
subst 9154 9161 9155 9169 9178
subst 9154 9155 8499 9160 9179
* 127 3094
* 252 9136
= 9182 3094
refl 9181
law 9184
subst 9183 3094 2489 9145 9185
* 8515 1
* 252 9142
= 9187 9188
spec 9174 252 9175
spec 9189 1 9190
subst 9151 9181 9152 9186 9191
subst 9151 9152 8499 9180 9192
refl 9134
law 9194
subst 9150 9133 8499 9193 9195
subst 9138 9139 8628 9148 9196
* 8624 1
+ 9187 9142
= 9198 9199
* 8783 1
* 8553 1
+ 9202 59
= 9201 9203
all 9204
spec 80 8498 1716
spec 9205 252 9206
spec 9200 1 9207
subst 9132 9134 8628 9197 9208
refl 9129
law 9210
subst 9131 9124 8628 9209 9211
+ 1 9126
= 9127 9213
spec 56 1 1716
refl 9125
law 9216
subst 9214 55 1 9215 9217
subst 9128 9129 8629 9212 9218
* 8625 1
+ 55 9198
= 9220 9221
spec 8833 8620 8834
spec 9222 1 9223
subst 9123 9125 8629 9219 9224
= 8490 64
subst 9226 7413 8621 8866 8493
subst 9120 9121 8629 9225 9227
refl 9117
law 9229
subst 9119 8237 8629 9228 9230
+ 1 8490
= 8496 9232
= 8487 1
= 8487 8617
= 8486 1
= 8486 70
refl 8480
law 9238
subst 9237 7413 8621 8866 9239
subst 9236 8655 8510 8700 9240
refl 8481
law 9242
subst 9235 8480 8510 9241 9243
subst 9234 8538 8503 8575 9244
+ 8481 8237
refl 9246
law 9247
subst 9233 8481 8503 9245 9248
subst 8497 9117 8882 9231 9249
subst 8497 8882 8506 9116 9250
subst 8497 8506 8474 8881 9251
subst 8489 8237 17 8495 9252
subst 8479 8481 395 8485 9253
mp 8475 8476 9254
intro 9255
mp 8472 1716 9256
intro 9257
gen 9258
mp 8466 1716 9259
intro 9260
dne 9261
mp 8463 1716 9262
intro 9263
gen 9264
mp 667 8458 9265
intro 9266
dne 9267
mp 1041 8452 9268
intro 9269
intro 9270
intro 9271
gen 9272
gen 9273
gen 9274
gen 9275
gen 9276
mp 1051 8445 9277
intro 9278
+ 3599 17
* 422 9280
+ 112 9281
= 9282 1
* 1 355
* 17 112
* 1 9285
* 112 112
* 17 9287
* 1 9288
+ 17 9285
+ 5 9290
+ 9289 9291
+ 9286 9292
+ 9284 9293
+ 64 9294
* 5 9280
+ 9296 112
* 9297 420
+ 9298 17
= 1 9299
= 9299 1
+ 9289 9290
+ 9286 9302
+ 9284 9303
+ 64 9304
+ 9305 5
* 5 5711
* 112 127
* 5 9308
* 127 127
* 112 9310
* 5 9311
+ 112 9308
+ 9312 9313
+ 9309 9314
+ 9307 9315
+ 1307 9316
+ 9317 17
= 9318 1
+ 9304 5
+ 64 9320
+ 9316 17
+ 1307 9322
+ 1307 1
= 9323 9324
= 9322 1
+ 9303 5
+ 9284 9327
+ 9315 17
+ 9307 9329
+ 9307 1
= 9330 9331
= 9329 1
+ 9302 5
+ 9286 9334
+ 9314 17
+ 9309 9336
+ 9309 1
= 9337 9338
= 9336 1
+ 9290 5
+ 9289 9341
+ 9313 17
+ 9312 9343
+ 9312 1
= 9344 9345
= 9343 1
+ 5 9285
+ 17 9348
+ 112 25
+ 17 113
= 9350 9351
spec 4047 5 4048
spec 9352 9285 9353
+ 9285 5
+ 17 9355
+ 9308 17
+ 112 9357
= 9358 113
+ 9308 1
+ 1 9308
= 9360 9361
spec 15 9285 1716
spec 9362 5 9363
refl 9356
law 9365
subst 9359 9355 9348 9364 9366
+ 9313 1
+ 112 9360
= 9368 9369
spec 4066 9285 4067
spec 9370 5 9371
subst 9347 9356 9349 9367 9372
subst 9347 9349 9291 9354 9373
refl 9342
law 9375
subst 9346 9341 9291 9374 9376
+ 9314 1
+ 9312 9368
= 9378 9379
* 252 252
* 127 9381
* 17 9382
+ 9383 5
+ 9384 1
+ 9383 8
= 9385 9386
all 9387
spec 23 9289 1716
spec 9388 9290 9389
spec 9380 5 9390
subst 9340 9342 9292 9377 9391
refl 9335
law 9393
subst 9339 9334 9292 9392 9394
+ 9315 1
+ 9309 9378
= 9396 9397
* 17 8498
+ 9399 5
+ 9400 1
+ 9399 8
= 9401 9402
all 9403
spec 23 9286 1716
spec 9404 9302 9405
spec 9398 5 9406
subst 9333 9335 9293 9395 9407
refl 9328
law 9409
subst 9332 9327 9293 9408 9410
+ 9316 1
+ 9307 9396
= 9412 9413
* 17 1219
+ 9415 5
+ 9416 1
+ 9415 8
= 9417 9418
all 9419
spec 23 9284 1716
spec 9420 9303 9421
spec 9414 5 9422
subst 9326 9328 9294 9411 9423
refl 9321
law 9425
subst 9325 9320 9294 9424 9426
+ 9317 1
+ 1307 9412
= 9428 9429
+ 9355 1
+ 9285 8
= 9431 9432
all 9433
spec 23 64 1716
spec 9434 9304 9435
spec 9430 5 9436
subst 9319 9321 9295 9427 9437
= 9299 42
= 9298 1
+ 9286 17
+ 64 9441
* 9442 3983
+ 9309 112
+ 1307 9444
* 9445 4039
= 9446 1
+ 64 9284
+ 9448 9303
+ 1307 9307
+ 9450 1
+ 1307 9331
= 9451 9452
spec 9434 9284 9435
spec 9453 9303 9454
* 64 3983
* 9441 3983
+ 9456 9457
* 1307 4039
* 9444 4039
+ 9459 9460
= 9461 1
+ 9448 9457
+ 9450 9460
= 9464 9451
= 9460 1
+ 9286 9289
+ 9467 9290
+ 9309 9312
+ 9469 1
+ 9309 9345
= 9470 9471
spec 9404 9289 9405
spec 9472 9290 9473
* 9286 3983
* 17 3983
+ 9475 9476
* 9309 4039
* 112 4039
+ 9478 9479
= 9480 1
+ 9467 9476
+ 9469 9479
= 9483 9470
= 9479 1
+ 8668 9285
* 112 51
+ 9487 9308
= 9488 9361
spec 53 17 1716
refl 9486
law 9491
subst 9489 8668 17 9490 9492
* 112 304
+ 9487 882
= 9494 9495
* 127 8
+ 3164 3089
= 9497 9498
all 9499
spec 74 17 1716
spec 9500 51 9501
spec 9496 112 9502
subst 9485 9486 9290 9493 9503
refl 9482
law 9505
subst 9484 9476 9290 9504 9506
+ 1 9479
= 9480 9508
= 9478 1
* 9286 51
* 9286 112
+ 9511 9512
* 9309 51
* 9309 127
+ 9514 9515
= 9516 1
+ 9286 9512
+ 9309 9515
= 9519 9338
= 9515 1
* 9285 112
* 1 9522
* 9308 127
* 5 9524
= 9525 59
* 9308 1
* 112 3089
= 9527 9528
all 3925
spec 86 17 1716
spec 9530 112 9531
spec 9529 112 9532
refl 9523
law 9534
subst 9526 9522 9288 9533 9535
* 9309 1
* 5 9527
= 9537 9538
spec 85 9285 3911
spec 9539 112 9540
subst 9521 9523 9289 9536 9541
refl 9518
law 9543
subst 9520 9512 9289 9542 9544
+ 1 9515
= 9516 9546
spec 53 9286 1716
refl 9513
law 9549
subst 9547 9511 9286 9548 9550
subst 9517 9518 9467 9545 9551
* 9309 304
+ 9514 9537
= 9553 9554
* 9399 8
* 9399 5
* 9399 1
+ 9557 9558
= 9556 9559
all 9560
spec 74 9286 1716
spec 9561 51 9562
spec 9555 112 9563
subst 9510 9513 9467 9552 9564
refl 9477
law 9566
subst 9509 9475 9467 9565 9567
subst 9481 9482 9468 9507 9568
* 9444 1
+ 9537 882
= 9570 9571
* 9400 1
+ 9558 59
= 9573 9574
all 9575
spec 80 9286 1716
spec 9576 17 9577
spec 9572 3983 9578
subst 9466 9477 9468 9569 9579
subst 9466 9468 9303 9474 9580
refl 9463
law 9582
subst 9465 9457 9303 9581 9583
+ 1 9460
= 9461 9585
= 9459 1
* 64 51
* 64 112
+ 9588 9589
* 1307 51
* 1307 127
+ 9591 9592
= 9593 1
+ 64 9589
+ 1307 9592
= 9596 9324
* 1307 1
* 5 70
= 9598 9599
spec 85 5 3911
spec 9600 112 9601
refl 9595
law 9603
subst 9597 9589 9284 9602 9604
+ 1 9592
= 9593 9606
spec 53 64 1716
refl 9590
law 9609
subst 9607 9588 64 9608 9610
subst 9594 9595 9448 9605 9611
* 1307 304
+ 9591 9598
= 9613 9614
* 9285 8
* 9285 5
* 9285 1
+ 9617 9618
= 9616 9619
all 9620
spec 74 64 1716
spec 9621 51 9622
spec 9615 112 9623
subst 9587 9590 9448 9612 9624
refl 9458
law 9626
subst 9586 9456 9448 9625 9627
subst 9462 9463 9449 9584 9628
* 9445 1
+ 9598 9570
= 9630 9631
* 9355 1
+ 9618 59
= 9633 9634
all 9635
spec 80 64 1716
spec 9636 9441 9637
spec 9632 3983 9638
subst 9447 9458 9449 9629 9639
subst 9447 9449 9305 9455 9640
* 9442 329
* 9445 420
= 9643 9630
= 420 1
spec 9059 51 9060
= 1 4051
= 4051 1
= 8844 193
add0 112
law 9650
refl 4018
law 9652
subst 9649 3725 112 9651 9653
addS 112 0
law 9655
subst 9648 4018 329 9654 9656
refl 4014
law 9658
subst 9647 4014 329 9657 9659
subst 9645 4014 3983 9646 9660
refl 9642
law 9662
subst 9644 329 3983 9661 9663
* 1 420
= 9298 9665
= 9297 1
+ 64 9286
+ 9668 17
+ 1307 9309
+ 9670 1
+ 1307 9338
= 9671 9672
spec 9434 9286 9435
spec 9673 17 9674
= 9297 4010
= 9296 1
* 1 9348
* 5 25
+ 1307 59
= 9679 9680
spec 73 5 8718
spec 9681 9285 9682
= 9296 59
= 9280 1
= 9280 42
spec 3916 17 3917
refl 1020
law 9688
subst 9686 934 9285 9687 9689
subst 9685 9355 9348 9364 9690
refl 1023
law 9692
subst 9684 1020 9348 9691 9693
subst 9677 9678 9668 9683 9694
refl 1024
law 9696
subst 9676 1023 9668 9695 9697
subst 9667 9669 9442 9675 9698
refl 1025
law 9700
subst 9666 1024 9442 9699 9701
subst 9440 9642 9443 9664 9702
subst 9440 9443 9305 9641 9703
refl 1026
law 9705
subst 9439 1025 9305 9704 9706
subst 9301 9306 9295 9438 9707
subst 9300 1026 9295 9708 9706
+ 9289 9348
+ 9286 9710
+ 9284 9711
+ 64 9712
+ 17 9713
+ 17 9308
+ 9312 9715
+ 9309 9716
+ 9307 9717
+ 1307 9718
+ 112 9719
= 9720 1
+ 17 9712
+ 64 9722
+ 112 9718
+ 1307 9724
= 9725 9324
= 9724 1
+ 17 9711
+ 9284 9728
+ 112 9717
+ 9307 9730
= 9731 9331
= 9730 1
+ 17 9710
+ 9286 9734
+ 112 9716
+ 9309 9736
= 9737 9338
= 9736 1
+ 9289 9349
+ 112 9715
+ 9312 9741
= 9742 9345
refl 9740
law 9744
subst 9743 9349 9291 9354 9745
+ 112 9345
+ 9312 113
= 9747 9748
spec 4047 9289 4048
spec 9749 9348 9750
subst 9739 9740 9292 9746 9751
refl 9735
law 9753
subst 9738 9734 9292 9752 9754
+ 112 9338
+ 9309 113
= 9756 9757
spec 4047 9286 4048
spec 9758 9710 9759
subst 9733 9735 9293 9755 9760
refl 9729
law 9762
subst 9732 9728 9293 9761 9763
+ 112 9331
+ 9307 113
= 9765 9766
spec 4047 9284 4048
spec 9767 9711 9768
subst 9727 9729 9294 9764 9769
refl 9723
law 9771
subst 9726 9722 9294 9770 9772
+ 112 9324
+ 1307 113
= 9774 9775
spec 4047 64 4048
spec 9776 9712 9777
subst 9721 9723 9295 9773 9778
= 9282 113
= 9281 1
+ 1 798
+ 51 9782
* 9783 9348
+ 5 452
+ 51 9785
* 9786 9715
= 9787 1
+ 9284 9467
+ 64 9789
+ 9348 9790
+ 9307 9469
+ 1307 9792
+ 9715 9793
= 9794 1
+ 9289 9285
+ 9286 9796
+ 9284 9797
+ 64 9798
+ 5 9799
+ 9312 9308
+ 9309 9801
+ 9307 9802
+ 1307 9803
+ 17 9804
= 9805 1
+ 5 9798
+ 64 9807
+ 17 9803
+ 1307 9809
= 9810 9324
= 9809 1
+ 5 9797
+ 9284 9813
+ 17 9802
+ 9307 9815
= 9816 9331
= 9815 1
+ 5 9796
+ 9286 9819
+ 17 9801
+ 9309 9821
= 9822 9338
+ 17 9345
+ 9312 25
= 9824 9825
spec 8913 9289 8914
spec 9826 9285 9827
refl 9820
law 9829
subst 9823 9819 9710 9828 9830
+ 17 9338
+ 9309 25
= 9832 9833
spec 8913 9286 8914
spec 9834 9796 9835
subst 9818 9820 9711 9831 9836
refl 9814
law 9838
subst 9817 9813 9711 9837 9839
+ 17 9331
+ 9307 25
= 9841 9842
spec 8913 9284 8914
spec 9843 9797 9844
subst 9812 9814 9712 9840 9845
refl 9808
law 9847
subst 9811 9807 9712 9846 9848
+ 17 9324
+ 1307 25
= 9850 9851
spec 8913 64 8914
spec 9852 9798 9853
subst 9806 9808 9713 9849 9854
+ 9285 9790
+ 5 9856
+ 9308 9793
+ 17 9858
= 9859 25
= 9858 1
+ 9285 9789
+ 64 9862
+ 9308 9792
+ 1307 9864
= 9865 9324
= 9864 1
+ 9285 9467
+ 9284 9868
+ 9308 9469
+ 9307 9870
= 9871 9331
= 9870 1
+ 9285 9289
+ 9286 9874
+ 9308 9312
+ 9309 9876
= 9877 9338
spec 9362 9289 9363
refl 9875
law 9880
subst 9878 9874 9796 9879 9881
+ 9308 9338
+ 9309 9360
= 9883 9884
+ 8498 8
+ 8498 1
+ 5 9887
= 9886 9888
all 9889
spec 34 9285 1716
spec 9890 9286 9891
spec 9885 9289 9892
subst 9873 9875 9797 9882 9893
refl 9869
law 9895
subst 9872 9868 9797 9894 9896
+ 9308 9331
+ 9307 9360
= 9898 9899
spec 9890 9284 9891
spec 9900 9467 9901
subst 9867 9869 9798 9897 9902
refl 9863
law 9904
subst 9866 9862 9798 9903 9905
+ 9308 9324
+ 1307 9360
= 9907 9908
spec 9890 64 9891
spec 9909 9789 9910
subst 9861 9863 9799 9906 9911
refl 9857
law 9913
subst 9860 9856 9799 9912 9914
+ 9715 1
+ 17 9360
= 9916 9917
spec 8571 9285 8572
spec 9918 9790 9919
subst 9795 9857 9800 9915 9920
subst 9795 9800 9713 9855 9921
* 51 9348
* 9782 9348
+ 9923 9924
* 51 9715
* 9785 9715
+ 9926 9927
= 9928 1
+ 9348 9924
+ 9715 9927
= 9931 9916
= 9927 1
+ 9284 9289
+ 9668 9934
+ 9307 9312
+ 9670 9936
= 9937 1
+ 9286 9934
+ 64 9939
+ 9309 9936
+ 1307 9941
= 9942 9324
+ 9309 9331
+ 9307 9338
= 9944 9945
+ 9399 1
+ 5 9947
= 9402 9948
all 9949
spec 34 9286 1716
spec 9950 9284 9951
spec 9946 9289 9952
refl 9940
law 9954
subst 9943 9939 9789 9953 9955
spec 9673 9934 9674
subst 9938 9940 9790 9956 9957
* 798 9348
+ 9678 9959
* 5 9715
* 452 9715
+ 9961 9962
= 9963 1
+ 9668 9959
+ 9670 9962
= 9966 9671
= 9962 1
* 798 5
* 798 9285
+ 9969 9970
* 452 17
* 452 9308
+ 9972 9973
= 9974 1
+ 9284 9970
+ 9307 9973
= 9977 9331
= 9973 1
* 112 9285
* 1 9980
* 127 9308
* 5 9982
= 9983 59
= 9982 1
* 934 112
* 3599 127
= 9987 3915
refl 9986
law 9989
subst 9988 934 9285 9687 9990
= 1 9987
* 3599 1
* 127 882
= 9993 9994
spec 3930 17 3931
spec 9995 112 9996
subst 9992 9986 9980 9997 9990
subst 9985 9986 9522 9991 9998
subst 9985 9522 9288 9533 9999
refl 9981
law 10001
subst 9984 9980 9288 10000 10002
spec 3910 9285 3912
subst 9979 9981 9289 10003 10004
refl 9976
law 10006
subst 9978 9970 9289 10005 10007
+ 1 9973
= 9974 10009
= 9972 1
* 1 148
* 5 146
= 10013 59
spec 3916 5 3917
refl 10012
law 10016
subst 10014 148 355 10015 10017
spec 3910 5 3912
subst 10011 10012 9284 10018 10019
refl 9971
law 10021
subst 10010 9969 9284 10020 10022
subst 9975 9976 9934 10008 10023
* 452 25
+ 9972 3908
= 10025 10026
* 5287 8
* 5287 5
* 5287 1
+ 10029 10030
= 10028 10031
all 10032
spec 74 798 1716
spec 10033 5 10034
spec 10027 9285 10035
subst 9968 9971 9934 10024 10036
refl 9965
law 10038
subst 9967 9959 9934 10037 10039
+ 1 9962
= 9963 10041
refl 9960
law 10043
subst 10042 9678 9668 9683 10044
subst 9964 9965 9935 10040 10045
* 9785 1
+ 59 3908
= 10047 10048
spec 79 798 8744
spec 10049 9348 10050
subst 9933 9960 9935 10046 10051
subst 9933 9935 9790 9958 10052
refl 9930
law 10054
subst 9932 9924 9790 10053 10055
+ 1 9927
= 9928 10057
= 9926 1
* 51 9285
+ 218 10060
* 51 9308
+ 5876 10062
= 10063 1
+ 5 10060
+ 17 10062
= 10066 25
spec 56 9285 1716
refl 10065
law 10069
subst 10067 10060 9285 10068 10070
+ 1 10062
= 10063 10072
spec 56 5 1716
refl 10061
law 10075
subst 10073 218 5 10074 10076
subst 10064 10065 9348 10071 10077
* 51 25
+ 5876 55
= 10079 10080
* 51 8
+ 218 55
= 10082 10083
all 10084
spec 74 51 1716
spec 10085 5 10086
spec 10081 9285 10087
subst 10059 10061 9348 10078 10088
refl 9925
law 10090
subst 10058 9923 9348 10089 10091
subst 9929 9930 9791 10056 10092
* 9786 1
+ 55 10047
= 10094 10095
spec 8833 9782 8834
spec 10096 9348 10097
subst 9788 9925 9791 10093 10098
subst 9788 9791 9713 9922 10099
* 9783 1020
* 9786 9280
= 10102 10094
refl 10101
law 10104
subst 10103 1020 9348 9691 10105
* 1 9280
= 9281 10107
= 422 1
+ 9782 51
+ 9785 51
= 10111 1
+ 51 798
+ 1 10113
+ 5 304
+ 51 8
= 10115 10116
spec 34 1 1716
spec 33 51 10118
spec 10117 798 10119
+ 798 51
+ 1 10121
+ 452 51
+ 5 10123
= 10124 8
+ 1 452
= 5282 10126
spec 15 798 1716
spec 10127 51 10128
refl 10122
law 10130
subst 10125 10121 10113 10129 10131
+ 9785 1
+ 5 5282
= 10133 10134
spec 22 798 8613
spec 10135 51 10136
subst 10112 10122 10114 10132 10137
subst 10112 10114 9783 10120 10138
s 9782
= 1 10111
+ 9782 0
s 10142
+ 9785 0
s 10144
= 10145 193
add0 9782
law 10147
refl 10143
law 10149
subst 10146 10142 9782 10148 10150
addS 9782 0
law 10152
subst 10112 10143 10140 10151 10153
refl 10110
law 10155
subst 10141 10110 10140 10154 10156
= 422 193
= 421 1
* 3983 1
* 4039 5
= 10161 1
+ 55 882
+ 218 3164
= 10164 1
+ 1 882
+ 5 3164
= 10167 8
refl 10166
law 10169
subst 10168 882 798 3918 10170
+ 1 3164
= 10164 10172
refl 10163
law 10174
subst 10173 55 1 9215 10175
subst 10165 10166 9782 10171 10176
* 4039 1
+ 55 3089
= 10178 10179
spec 8833 112 8834
spec 10180 1 10181
subst 10162 10163 9782 10177 10182
= 421 64
refl 616
law 10185
subst 10184 329 3983 9661 10186
subst 10159 10160 9782 10183 10187
refl 1019
law 10189
subst 10158 616 9782 10188 10190
subst 10109 10140 10110 10157 10191
subst 10109 10110 9783 10139 10192
refl 1021
law 10194
subst 10108 1019 9783 10193 10195
subst 9781 10101 9784 10106 10196
subst 9781 9784 9713 10100 10197
refl 1022
law 10199
subst 9780 1021 9713 10198 10200
subst 9283 9714 9295 9779 10201
subst 9283 9295 1026 9709 10202
gen 10203
gen 10204
gen 10205
gen 10206
mp 1031 9279 10207
intro 10208
imp 1000 8014
all 10210
imp 10211 89
all 10212
imp 10213 89
imp 204 10214
all 10215
spec 10215 1 1716
spec 92 1 1716
mp 92 10217 10218
intro 10219
imp 628 8014
all 10221
imp 10222 89
all 10223
imp 10224 89
imp 292 10225
imp 10215 10226
all 10227
= 7 0
imp 10229 89
all 10230
imp 10231 89
imp 10232 1009
all 10233
imp 10234 89
all 10235
imp 10236 89
imp 97 10237
ind 10215
* 6 112
s 10240
* 10241 1
* 238 0
s 10243
= 10242 10244
imp 10245 89
all 10246
imp 10247 89
imp 10232 10248
all 10249
spec 10235 0 1716
spec 181 1 1716
imp 97 186
imp 236 10253
imp 108 5966
imp 1582 10255
all 10256
spec 125 193 1716
spec 10257 0 10258
spec 10254 1 10259
mp 10232 10260 1716
mp 97 10261 4771
mp 180 10252 10262
intro 10263
dne 10264
intro 10265
gen 10266
mp 10250 10251 10267
intro 10268
intro 10269
mp 10238 10239 10270
spec 7950 5 7951
mp 102 10272 7953
mp 292 10273 1716
mp 204 1716 10274
= 7 420
imp 10276 89
all 10277
imp 10278 89
* 7444 17
s 10280
= 8024 10281
imp 10282 89
all 10283
imp 10284 89
imp 10279 10285
all 10286
imp 10287 89
all 10288
imp 10289 89
* 961 5
= 10291 8238
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
= 113 112
imp 10298 89
all 10299
imp 10300 89
* 1071 5
= 10302 8250
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 1722 10309
imp 8180 10310
imp 7442 10311
imp 1487 10312
imp 1845 7488
imp 308 10314
all 10315
* 1148 5
s 8276
= 10317 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 292 10325
imp 2242 10326
imp 10316 10327
imp 1892 10328
all 10329
= 59 400
imp 10331 89
all 10332
imp 10333 89
imp 562 10334
imp 308 10335
all 10336
* 1180 5
* 6690 1
s 10339
= 10338 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 292 10347
imp 956 10348
imp 10337 10349
imp 2253 10350
all 10351
all 10352
spec 977 112 1716
spec 10353 17 10354
spec 10330 17 10355
spec 10313 5 10356
mp 945 10357 1716
mp 952 10358 1716
spec 92 17 1716
mp 10301 10359 10360
mp 1201 10361 1716
= 7 531
imp 10363 89
all 10364
imp 10365 89
* 8381 17
s 10367
= 8413 10368
imp 10369 89
all 10370
imp 10371 89
imp 10366 10372
all 10373
imp 10374 89
all 10375
imp 10376 89
= 7 748
imp 10378 89
all 10379
imp 10380 89
* 7700 1
* 7731 17
s 10383
= 10382 10384
imp 10385 89
all 10386
imp 10387 89
imp 10381 10388
all 10389
imp 10390 89
all 10391
imp 10392 89
* 127 10368
+ 10394 17
* 8381 10395
s 10396
= 8413 10397
imp 10398 89
all 10399
imp 10400 89
imp 10366 10401
all 10402
* 17 8238
+ 10404 1
spec 10391 10405 1716
* 1180 1
= 10407 5
imp 10408 89
all 10409
imp 10410 89
s 8490
* 8078 10412
* 112 10412
+ 10414 5
* 7444 10415
s 10416
= 1 10397
* 8381 1
s 10419
* 127 10420
+ 10421 1
* 8381 10422
s 10423
* 8383 10420
= 10424 10425
* 7731 1
s 10427
* 5 10428
+ 10429 1
* 7731 10430
s 10431
* 7731 5
s 10433
* 10434 10428
= 10432 10435
all 10436
spec 988 7444 1716
spec 10437 112 10438
spec 10426 5 10439
refl 10417
law 10441
subst 10418 10417 10413 10440 10442
= 1 127
imp 10444 89
* 8383 10368
= 8413 10446
imp 10447 89
all 10448
imp 10449 89
* 7731 252
s 10451
= 10407 10452
imp 10453 89
all 10454
imp 10455 89
* 10452 5
= 10407 10457
imp 10458 89
all 10459
imp 10460 89
imp 10456 10461
= 8333 17
imp 10463 89
all 10464
imp 10465 89
= 8333 69
imp 10467 89
all 10468
imp 10469 89
imp 10466 10470
all 10471
* 193 395
s 10473
spec 893 10474 1716
spec 10472 8078 10475
spec 10462 10412 10476
= 10382 10452
imp 10478 89
all 10479
imp 10480 89
imp 8410 10481
spec 10482 1 1716
spec 210 1 1716
spec 209 127 10484
spec 896 1 1716
spec 895 127 10486
mp 10366 10487 1716
mp 1556 10485 10488
mp 10445 10489 1716
mp 2081 10483 10490
mp 8417 10477 10491
mp 10450 1716 10492
intro 10493
* 7731 112
s 10495
* 10452 10496
= 10382 10497
imp 10498 89
all 10499
imp 10500 89
subst 3064 1 127 1716 3066
* 748 400
s 10503
* 10504 1
= 10505 5
imp 10506 89
all 10507
imp 10508 89
* 10412 8078
= 1 10446
* 8383 1
* 1 8383
= 10512 10513
spec 66 8078 1716
spec 10514 10412 10515
refl 10413
law 10517
subst 10511 10413 10510 10516 10518
* 6660 1
= 10520 10368
imp 10521 89
all 10522
imp 10523 89
= 10505 10496
imp 10525 89
all 10526
imp 10527 89
* 10496 5
= 10505 10529
imp 10530 89
all 10531
imp 10532 89
imp 10528 10533
* 1767 511
s 10535
* 10536 1
= 10537 17
imp 10538 89
all 10539
imp 10540 89
= 10537 69
imp 10542 89
all 10543
imp 10544 89
imp 10541 10545
all 10546
spec 893 6631 1716
spec 10547 10412 10548
spec 10534 8078 10549
* 6631 17
= 10551 10412
spec 10522 17 1716
mp 10552 10553 1716
intro 10554
mp 10524 10550 10555
subst 10509 10510 10413 10519 10556
subst 10501 127 1 10502 10557
mp 10450 1716 10558
intro 10559
mp 10445 10494 10560
intro 10561
dne 10562
subst 10411 10413 10417 10443 10563
intro 10564
gen 10565
mp 10403 10406 10566
intro 10567
mp 10393 1716 10568
intro 10569
gen 10570
mp 10294 1716 10571
intro 10572
dne 10573
mp 10377 1716 10574
intro 10575
gen 10576
mp 10297 10362 10577
intro 10578
dne 10579
mp 10290 1716 10580
intro 10581
gen 10582
mp 10213 10275 10583
intro 10584
dne 10585
intro 10586
intro 10587
gen 10588
mp 10228 10271 10589
mp 10216 10220 10590
intro 10591
intro 10592
gen 10593
gen 10594
mp 1018 10209 10595
intro 10596
s 148
* 17 10598
+ 10599 5
* 112 10600
s 10601
= 10602 1
* 17 17
* 5 10604
* 1 10605
+ 4650 1307
+ 10606 10607
+ 51 10608
s 934
* 10610 10598
= 1 10611
= 10611 1
+ 51 1307
+ 51 4650
* 10614 10615
+ 51 9285
+ 51 355
* 10617 10618
= 10619 1
+ 10606 1307
+ 10615 10621
* 5 9288
+ 10623 9285
+ 10618 10624
= 10625 1
+ 4650 10621
+ 51 10627
+ 355 10624
+ 51 10629
= 10630 304
+ 10623 1
+ 355 10632
+ 355 1
+ 10623 10634
= 10633 10635
+ 5711 8
+ 5711 1
+ 5 10638
= 10637 10639
all 10640
spec 34 4650 1716
spec 10641 10606 10642
spec 10636 1307 10643
refl 10628
law 10645
subst 10631 10627 10608 10644 10646
+ 10618 1
+ 51 10634
= 10648 10649
+ 8829 1
= 10651 10116
all 10652
spec 23 51 1716
spec 10653 4650 10654
spec 10650 10621 10655
subst 10626 10628 10609 10647 10656
* 51 10615
* 1307 10615
+ 10658 10659
* 51 10618
* 9285 10618
+ 10661 10662
= 10663 1
+ 10615 10659
+ 10618 10662
= 10666 10648
= 10662 1
+ 1307 10606
+ 9285 1
+ 1 9285
= 10670 10671
spec 15 1307 1716
spec 10672 10606 10673
* 1307 4650
+ 9591 10675
* 9285 51
* 9285 355
+ 10677 10678
= 10679 1
+ 1307 10675
+ 9285 10678
= 10682 10670
= 10678 1
* 1 10604
* 5 10685
* 5 9287
* 17 10687
= 10688 1
* 64 10604
spec 9600 10604 9601
* 59 10604
* 69 9287
* 1 9287
= 10693 10694
= 70 4650
spec 66 5 1716
spec 10696 1 10697
refl 10692
law 10699
subst 10695 59 64 10698 10700
= 1 10693
* 148 1
* 112 59
= 10703 10704
all 10705
spec 86 5 1716
spec 10706 1 10707
spec 84 10604 10708
subst 10702 10692 10686 10709 10700
subst 10689 10692 10690 10701 10710
subst 10689 10690 10606 10691 10711
* 17 4650
* 5 10713
* 112 355
* 17 10715
= 10716 70
= 10715 1
* 4650 17
* 355 1
* 5 882
= 10720 10721
spec 85 17 3911
spec 10722 17 10723
* 70 17
* 148 112
= 10726 798
= 882 798
spec 66 17 1716
spec 10728 1 10729
refl 10725
law 10731
subst 10727 70 4650 10730 10732
= 1 10726
spec 9530 1 9531
spec 10705 17 10735
subst 10734 10725 10713 10736 10732
subst 10718 10725 10719 10733 10737
subst 10718 10719 10685 10724 10738
refl 10714
law 10740
subst 10717 10713 10685 10739 10741
* 17 882
= 9618 10743
spec 10706 17 10707
spec 10744 4650 10745
subst 10684 10714 10686 10742 10746
subst 10684 10686 10606 10712 10747
refl 10681
law 10749
subst 10683 10675 10606 10748 10750
+ 1 10678
= 10679 10752
spec 53 1307 1716
refl 10676
law 10755
subst 10753 9591 1307 10754 10756
subst 10680 10681 10669 10751 10757
* 9285 304
+ 10677 9618
= 10759 10760
* 9308 8
* 9308 5
+ 10763 9527
= 10762 10764
all 10765
spec 74 1307 1716
spec 10766 51 10767
spec 10761 4650 10768
subst 10668 10676 10669 10758 10769
subst 10668 10669 10621 10674 10770
refl 10665
law 10772
subst 10667 10659 10621 10771 10773
+ 1 10662
= 10663 10775
= 10661 1
* 51 51
* 51 4650
+ 10778 10779
* 51 355
+ 10778 10781
= 10782 1
+ 51 10779
+ 51 10781
= 10785 304
spec 56 4650 1716
refl 10784
law 10788
subst 10786 10779 4650 10787 10789
+ 1 10781
= 10782 10791
spec 56 51 1716
refl 10780
law 10794
subst 10792 10778 51 10793 10795
subst 10783 10784 10615 10790 10796
* 51 304
+ 10778 55
= 10798 10799
spec 10085 51 10086
spec 10800 4650 10801
subst 10777 10780 10615 10797 10802
refl 10660
law 10804
subst 10776 10658 10615 10803 10805
subst 10664 10665 10622 10774 10806
* 10617 1
+ 55 9618
= 10808 10809
spec 8833 1307 8834
spec 10810 10615 10811
subst 10620 10660 10622 10807 10812
subst 10620 10622 10609 10657 10813
* 10614 979
* 10617 10598
= 10816 10808
= 10598 1
+ 4650 51
+ 1 355
= 10634 10820
spec 15 4650 1716
spec 10821 51 10822
s 4650
+ 355 51
= 1 10825
= 10825 1
+ 4650 0
s 10828
+ 355 0
s 10830
= 10831 193
add0 4650
law 10833
refl 10829
law 10835
subst 10832 10828 4650 10834 10836
addS 4650 0
law 10838
subst 10827 10829 10824 10837 10839
refl 10819
law 10841
subst 10826 10819 10824 10840 10842
= 10598 193
refl 979
law 10845
subst 10844 70 4650 10730 10846
subst 10818 10824 10819 10843 10847
subst 10818 10819 10615 10823 10848
refl 10815
law 10850
subst 10817 979 10615 10849 10851
* 1 10598
= 10611 10853
= 10610 1
+ 1307 51
spec 10672 51 10673
s 1307
+ 9285 51
= 1 10859
= 10859 1
+ 1307 0
s 10862
+ 9285 0
s 10864
= 10865 193
add0 1307
law 10867
refl 10863
law 10869
subst 10866 10862 1307 10868 10870
addS 1307 0
law 10872
subst 10861 10863 10858 10871 10873
refl 10856
law 10875
subst 10860 10856 10858 10874 10876
= 10610 193
spec 10728 5 10729
refl 984
law 10880
subst 10878 69 1307 10879 10881
subst 10855 10858 10856 10877 10882
subst 10855 10856 10614 10857 10883
refl 985
law 10885
subst 10854 984 10614 10884 10886
subst 10613 10815 10616 10852 10887
subst 10613 10616 10609 10814 10888
subst 10612 985 10609 10889 10886
+ 10608 51
+ 355 9285
+ 10623 10892
+ 10893 51
= 10894 1
+ 51 10607
+ 10606 10896
+ 10623 304
+ 51 10632
= 10898 10899
* 17 9311
+ 10901 8
+ 10901 1
+ 5 10903
= 10902 10904
all 10905
spec 34 10606 1716
spec 10906 51 10907
spec 10900 10607 10908
+ 10607 51
+ 10606 10910
+ 10892 51
+ 10623 10912
= 10913 10632
= 10912 1
+ 4650 10614
+ 355 304
= 10917 10649
spec 10641 51 10642
spec 10918 1307 10919
+ 4650 10856
+ 355 10859
= 10922 10634
refl 10921
law 10924
subst 10923 10856 10614 10857 10925
+ 10892 1
+ 355 10670
= 10927 10928
+ 5711 5
+ 10930 1
= 10931 10637
all 10932
spec 23 4650 1716
spec 10933 1307 10934
spec 10929 51 10935
subst 10915 10921 10916 10926 10936
subst 10915 10916 10896 10920 10937
refl 10911
law 10939
subst 10914 10910 10896 10938 10940
+ 10893 1
+ 10623 10927
= 10942 10943
+ 10901 5
+ 10945 1
= 10946 10902
all 10947
spec 23 10606 1716
spec 10948 10607 10949
spec 10944 51 10950
subst 10895 10911 10897 10941 10951
subst 10895 10897 10609 10909 10952
s 10608
= 1 10894
+ 10608 0
s 10956
+ 10893 0
s 10958
= 10959 193
add0 10608
law 10961
refl 10957
law 10963
subst 10960 10956 10608 10962 10964
addS 10608 0
law 10966
subst 10895 10957 10954 10965 10967
refl 10891
law 10969
subst 10955 10891 10954 10968 10970
= 10602 193
= 10601 1
* 1 1307
+ 10974 5
+ 1 10975
* 17 10976
* 5 9285
+ 10978 17
+ 5 10979
* 112 10980
= 10981 1
* 17 10975
+ 70 10983
* 112 10979
+ 148 10985
= 10986 1
+ 4650 10983
+ 355 10985
= 10989 10634
= 10985 1
* 17 10974
+ 10992 69
* 112 10978
+ 10994 934
= 10995 1
+ 10606 69
+ 10623 934
= 10998 10632
refl 10997
law 11000
subst 10999 69 1307 10879 11001
+ 1 934
= 10995 11003
= 10994 1
* 17 1307
* 1 11006
* 5 9980
= 11008 59
= 9980 1
* 1307 17
spec 10744 17 10745
* 69 17
= 9986 798
refl 11013
law 11015
subst 11014 69 1307 10879 11016
= 1 9986
* 934 1
* 112 70
= 11019 11020
spec 9530 5 9531
spec 11021 17 11022
subst 11018 11013 11006 11023 11016
subst 11010 11013 11011 11017 11024
subst 11010 11011 10605 11012 11025
refl 11007
law 11027
subst 11009 11006 10605 11026 11028
* 4650 1307
spec 10722 1307 10723
* 70 1307
* 148 9285
= 11033 9286
refl 11032
law 11035
subst 11034 70 4650 10730 11036
= 1 11033
spec 10705 1307 10735
subst 11038 11032 10992 11039 11036
subst 11005 11032 11030 11037 11040
subst 11005 11030 11007 11031 11041
subst 11005 11007 10606 11029 11042
refl 10993
law 11044
subst 11004 10992 10606 11043 11045
subst 10996 10997 10621 11002 11046
+ 10978 1
* 112 11048
+ 10994 882
= 11049 11050
spec 9500 10974 9501
spec 11051 5 11052
subst 10991 10993 10621 11047 11053
refl 10988
law 11055
subst 10990 10983 10621 11054 11056
+ 1 10985
= 10986 11058
refl 10984
law 11060
subst 11059 70 4650 10730 11061
subst 10987 10988 10627 11057 11062
spec 9500 1 9501
spec 8681 10975 11064
subst 10982 10984 10627 11063 11065
subst 10982 10627 10608 10644 11066
= 10601 882
= 10600 1
+ 10975 1
+ 10979 5
= 11071 1
+ 10974 13
+ 10978 8
+ 5 11048
= 11074 11075
* 17 9308
+ 11077 8
+ 11077 1
+ 5 11079
= 11078 11080
all 11081
spec 34 10974 1716
spec 11082 1 11083
spec 11076 5 11084
+ 10974 8
+ 10978 18
= 11087 11048
refl 11086
law 11089
subst 11088 8 13 8871 11090
+ 10979 1
+ 10978 25
= 11092 11093
+ 11077 5
+ 11095 1
= 11096 11078
all 11097
spec 23 10974 1716
spec 11098 5 11099
spec 11094 1 11100
subst 11072 11086 11073 11091 11101
subst 11072 11073 10976 11085 11102
= 10600 13
= 10599 1
* 5 10615
* 17 10618
= 11107 1
+ 5 10974
spec 7987 10974 7988
* 5 4650
+ 8665 11111
* 17 355
+ 8668 11113
= 11114 1
+ 5 11111
+ 17 11113
= 11117 25
= 11113 1
* 64 17
spec 9600 17 9601
* 59 17
* 69 112
= 11123 798
refl 11122
law 11125
subst 11124 59 64 10698 11126
= 1 11123
spec 84 17 10708
subst 11128 11122 11111 11129 11126
subst 11119 11122 11120 11127 11130
subst 11119 11120 10974 11121 11131
refl 11116
law 11133
subst 11118 11111 10974 11132 11134
+ 1 11113
= 11114 11136
refl 11112
law 11138
subst 11137 8665 5 3692 11139
subst 11115 11116 11109 11135 11140
spec 8697 4650 8698
subst 11108 11112 11109 11141 11142
subst 11108 11109 10975 11110 11143
= 10599 70
refl 980
law 11146
subst 11145 979 10615 10849 11147
subst 11105 11106 10975 11144 11148
refl 981
law 11150
subst 11104 980 10975 11149 11151
subst 11069 11070 10976 11103 11152
refl 982
law 11154
subst 11068 981 10976 11153 11155
subst 10973 10977 10608 11067 11156
refl 983
law 11158
subst 10972 982 10608 11157 11159
subst 10603 10954 10891 10971 11160
subst 10603 10891 10609 10953 11161
subst 10603 10609 985 10890 11162
gen 11163
gen 11164
gen 11165
mp 989 10597 11166
intro 11167
* 5981 5
* 6631 1
s 11170
= 11169 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
= 58 252
imp 11179 89
all 11180
spec 7441 193 1716
spec 483 1 1716
mp 483 11182 11183
imp 1117 186
imp 7284 11185
spec 10257 17 10258
spec 11186 112 11187
+ 193 5
= 11189 17
spec 998 5 1716
+ 6 17
= 11192 1
+ 51 13
+ 168 5
= 1 11195
= 11195 1
+ 3981 5
= 11198 1
+ 51 18
= 11200 304
refl 10116
law 11202
subst 11201 8 13 8871 11203
+ 3981 1
+ 51 25
= 11205 11206
spec 10653 5 10654
spec 11207 1 11208
subst 11199 10116 11194 11204 11209
= 11195 13
= 168 1
+ 5 51
spec 7987 51 7988
= 1 4009
= 4009 1
+ 5 0
s 11217
= 4017 193
add0 5
law 11220
refl 11218
law 11222
subst 11219 11217 5 11221 11223
addS 5 0
law 11225
subst 11216 11218 6 11224 11226
refl 11213
law 11228
subst 11215 11213 6 11227 11229
subst 11212 11213 8829 11214 11230
refl 7
law 11232
subst 11211 6 8829 11231 11233
subst 11197 10651 11194 11210 11234
subst 11196 7 11194 11235 11233
+ 304 5
spec 10653 1 10654
spec 10652 5 11238
= 11192 42
= 6 1
+ 1 51
spec 15 1 1716
spec 14 51 11243
= 1 11213
= 11213 1
+ 1 0
s 11247
= 11218 193
add0 1
law 11250
refl 11248
law 11252
subst 11249 11247 1 11251 11253
addS 1 0
law 11255
subst 11246 11248 193 11254 11256
refl 11242
law 11258
subst 11245 11242 193 11257 11259
subst 11241 11242 304 11244 11260
refl 11189
law 11262
subst 11240 193 304 11261 11263
subst 11193 11237 11194 11239 11264
subst 11193 11194 7 11236 11265
subst 11193 7 17 1716 11266
mp 11190 11191 11267
intro 11268
mp 1000 11188 11269
mp 2176 11270 1716
mp 1722 11184 11271
* 7582 5
s 10520
= 11273 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
* 5981 1
* 5980 5980
* 5980 11283
s 11284
= 11282 11285
imp 11286 89
all 11287
= 304 5980
imp 11289 89
all 11290
imp 11291 89
spec 932 957 1716
= 304 421
imp 11294 89
all 11295
imp 11296 89
imp 308 11297
imp 8184 11298
spec 816 168 1716
spec 11299 252 11300
mp 5139 11301 8215
mp 1892 11302 1716
mp 11292 11293 11303
* 531 400
s 11305
* 11306 5
s 10505
= 11307 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
* 420 17
* 420 7581
* 11316 11317
+ 11318 5
* 7582 11319
= 11320 11274
imp 11321 89
all 11322
imp 11323 89
* 329 5980
* 3231 11325
+ 11326 1
spec 11313 11327 1716
* 5981 11327
* 6631 11326
s 11330
= 11329 11331
spec 11322 11326 1716
= 11320 1
* 5981 11326
+ 11335 11282
* 7582 11318
+ 11337 11273
= 11338 1
+ 11335 11285
* 7581 7581
* 7581 11341
s 11342
+ 11337 11343
= 11344 1
* 1070 11326
s 11346
+ 11335 11347
* 6544 11318
s 11349
+ 11337 11350
= 11351 1
+ 5981 1070
* 11353 11326
s 11354
+ 7582 6544
* 11356 11318
s 11357
* 1 11318
s 11359
= 11358 11360
= 1 6660
= 6660 1
+ 329 168
* 11364 395
s 11365
+ 420 329
* 11367 309
s 11368
= 11369 1
+ 5980 1070
s 11371
= 1 11356
+ 7582 1
+ 7581 1
s 11375
= 11374 11376
spec 11 5980 1716
spec 11377 1070 11378
refl 11353
law 11380
subst 11373 11353 11372 11379 11381
= 11369 193
* 11367 1
+ 600 616
= 11384 11385
+ 531 5
* 11387 1
* 531 1
+ 11389 59
= 11388 11390
all 11391
spec 80 329 1716
spec 11392 168 11393
spec 11386 395 11394
refl 11366
law 11396
subst 11383 11365 11371 11395 11397
subst 11370 11372 11353 11382 11398
s 3801
= 6660 11400
+ 329 17
s 11402
= 1 11367
addS 329 17
law 11405
refl 11364
law 11407
subst 11404 11364 11403 11406 11408
= 531 193
+ 420 112
= 1 11411
refl 11402
law 11413
subst 11412 11402 127 1716 11414
refl 420
law 11416
subst 11410 127 11402 11415 11417
subst 8840 11403 11364 11409 11418
refl 6631
law 11420
subst 11401 420 11364 11419 11421
subst 11363 11366 11353 11399 11422
subst 11362 6631 11353 11423 11421
refl 11355
law 11425
subst 11361 11353 6631 11424 11426
+ 11335 11346
s 11428
+ 11337 11349
s 11430
= 11431 193
= 1 11357
* 11356 1
* 7582 1
* 6544 1
+ 11435 11436
= 11434 11437
+ 11306 5
* 11439 1
* 11306 1
+ 11441 59
= 11440 11442
all 11443
spec 80 5981 1716
spec 11444 1070 11445
spec 11438 11326 11446
refl 11354
law 11448
subst 11433 11354 11428 11447 11449
refl 11429
law 11451
subst 11432 11428 11354 11450 11452
addS 11335 11346
law 11454
subst 11352 11429 11355 11453 11455
subst 11352 11355 11331 11427 11456
+ 11337 193
= 11344 11458
= 1 11349
= 11349 1
* 168 3231
* 395 11325
* 11462 11463
* 309 11317
* 1 11465
= 11466 11342
* 329 11316
= 1 11468
= 11468 1
* 168 5
* 329 11471
* 329 17
* 420 11473
= 11474 600
refl 11472
law 11476
subst 11475 11471 395 1716 11477
+ 10978 355
+ 1307 11479
+ 5 11480
= 1 11474
= 11474 1
+ 5 1307
* 3983 11484
* 4039 9290
= 11486 1
+ 11484 11479
+ 9290 1
+ 17 10670
= 11489 11490
spec 8571 1307 8572
spec 11491 11479 11492
* 51 11484
* 112 11484
+ 11494 11495
* 51 9290
* 127 9290
+ 11497 11498
= 11499 1
+ 11484 11495
+ 9290 11498
= 11502 11489
= 11498 1
+ 355 10978
+ 1 5711
= 10638 11506
spec 15 355 1716
spec 11507 10978 11508
* 112 1307
+ 148 11510
* 127 9285
+ 146 11512
= 11513 1
+ 355 11510
+ 5711 11512
= 11516 10638
= 11512 1
* 5 934
* 17 3599
= 11520 70
refl 11519
law 11522
subst 11521 934 9285 9687 11523
* 355 17
* 5711 1
* 17 3089
= 11526 11527
spec 10706 112 10707
spec 11528 17 11529
* 148 17
* 146 112
= 11532 798
refl 11531
law 11534
subst 11533 148 355 10015 11535
= 1 11532
* 146 1
* 127 70
= 11538 11539
spec 3930 5 3931
spec 11540 17 11541
subst 11537 11531 11510 11542 11535
subst 11518 11531 11525 11536 11543
subst 11518 11525 11519 11530 11544
subst 11518 11519 10978 11524 11545
refl 11515
law 11547
subst 11517 11510 10978 11546 11548
+ 1 11512
= 11513 11550
refl 11511
law 11552
subst 11551 148 355 10015 11553
subst 11514 11515 11505 11549 11554
* 127 25
+ 146 3089
= 11556 11557
* 252 8
+ 3926 3094
= 11559 11560
all 11561
spec 74 112 1716
spec 11562 5 11563
spec 11558 1307 11564
subst 11504 11511 11505 11555 11565
subst 11504 11505 11479 11509 11566
refl 11501
law 11568
subst 11503 11495 11479 11567 11569
+ 1 11498
= 11499 11571
= 11497 1
* 51 1307
+ 218 11574
+ 5876 10060
= 11576 1
+ 5 11574
+ 17 10060
= 11579 25
spec 56 1307 1716
refl 11578
law 11582
subst 11580 11574 1307 11581 11583
+ 1 10060
= 11576 11585
refl 11575
law 11587
subst 11586 218 5 10074 11588
subst 11577 11578 11484 11584 11589
spec 10081 1307 10087
subst 11573 11575 11484 11590 11591
refl 11496
law 11593
subst 11572 11494 11484 11592 11594
subst 11500 11501 11488 11570 11595
spec 10180 11484 10181
subst 11487 11496 11488 11596 11597
subst 11487 11488 11481 11493 11598
* 3983 11471
* 4039 11473
= 11601 10178
= 11473 1
* 3981 5
* 3983 17
= 11605 1
+ 218 69
+ 5876 934
= 11608 1
+ 5 69
+ 17 934
= 11611 25
refl 11610
law 11613
subst 11612 69 1307 10879 11614
= 11608 11003
refl 11607
law 11617
subst 11616 218 5 10074 11618
subst 11609 11610 11484 11615 11619
= 10160 10163
spec 8833 17 8834
spec 11621 5 11622
subst 11606 11607 11484 11620 11623
= 11473 4650
refl 11471
law 11626
subst 11625 168 3981 4029 11627
subst 11603 11604 11484 11624 11628
refl 11600
law 11630
subst 11602 11471 11484 11629 11631
* 1 11473
= 11474 11633
subst 11634 329 3983 9661 11477
subst 11483 11600 11485 11632 11635
subst 11483 11485 11481 11599 11636
subst 11482 11472 11481 11637 11477
+ 5 355
* 3981 11639
+ 17 5711
* 3983 11641
= 11642 1
+ 1307 10978
+ 11639 11644
+ 9285 11077
+ 11641 11646
= 11647 1
+ 355 11644
+ 5 11649
+ 5711 11646
+ 17 11651
= 11652 25
= 11651 1
+ 1307 11505
+ 5711 11077
+ 9285 11656
= 11657 10670
refl 11655
law 11659
subst 11658 11505 11479 11509 11660
+ 5711 10670
+ 9285 10638
= 11662 11663
+ 1219 8
+ 1219 1
+ 5 11666
= 11665 11667
all 11668
spec 34 355 1716
spec 11669 1307 11670
spec 11664 10978 11671
subst 11654 11655 11480 11661 11672
refl 11650
law 11674
subst 11653 11649 11480 11673 11675
+ 11641 1
+ 17 10638
= 11677 11678
spec 8571 355 8572
spec 11679 11644 11680
subst 11648 11650 11481 11676 11681
* 51 11639
* 17 11639
+ 11683 11684
* 51 11641
* 112 11641
+ 11686 11687
= 11688 1
+ 11639 11684
+ 11641 11687
= 11691 11677
= 11687 1
+ 69 11113
* 112 5711
+ 934 11695
= 11696 1
+ 1307 11113
+ 9285 11695
= 11699 10670
= 11695 1
* 1307 112
spec 10744 112 10745
* 934 127
= 11704 3915
refl 11123
law 11706
subst 11705 69 1307 10879 11707
= 1 11704
spec 11021 112 11022
subst 11709 11123 11113 11710 11707
subst 11701 11123 11702 11708 11711
subst 11701 11702 10978 11703 11712
refl 11698
law 11714
subst 11700 11113 10978 11713 11715
+ 1 11695
= 11696 11717
refl 11694
law 11719
subst 11718 69 1307 10879 11720
subst 11697 11698 11644 11716 11721
* 112 25
+ 934 882
= 11723 11724
spec 9500 5 9501
spec 11725 355 11726
subst 11693 11694 11644 11722 11727
refl 11690
law 11729
subst 11692 11684 11644 11728 11730
+ 1 11687
= 11688 11732
= 11686 1
+ 218 10781
* 51 5711
+ 5876 11736
= 11737 1
+ 5 10781
+ 17 11736
= 11740 25
spec 56 355 1716
refl 11739
law 11743
subst 11741 10781 355 11742 11744
+ 1 11736
= 11737 11746
refl 11735
law 11748
subst 11747 218 5 10074 11749
subst 11738 11739 11639 11745 11750
spec 10081 355 10087
subst 11734 11735 11639 11751 11752
refl 11685
law 11754
subst 11733 11683 11639 11753 11755
subst 11689 11690 11645 11731 11756
spec 11621 11639 11622
subst 11643 11685 11645 11757 11758
subst 11643 11645 11481 11682 11759
* 3981 3231
* 3983 11316
= 11762 10160
= 11316 1
* 3983 5
* 4039 17
= 11766 1
+ 218 148
+ 5876 146
= 11769 1
+ 5 148
+ 17 146
= 11772 25
refl 11771
law 11774
subst 11773 148 355 10015 11775
+ 1 146
= 11769 11777
refl 11768
law 11779
subst 11778 218 5 10074 11780
subst 11770 11771 11639 11776 11781
spec 10180 5 10181
subst 11767 11768 11639 11782 11783
= 11316 4650
refl 3231
law 11786
subst 11785 329 3983 9661 11787
subst 11764 11765 11639 11784 11788
refl 11761
law 11790
subst 11763 3231 11639 11789 11791
* 1 11316
= 11468 11793
refl 11462
law 11795
subst 11794 168 3981 4029 11796
subst 11470 11761 11640 11792 11797
subst 11470 11640 11481 11760 11798
subst 11470 11481 11472 11638 11799
subst 11470 11472 5980 11478 11800
subst 11469 11462 5980 11801 11796
* 7581 1
= 11803 11342
= 1 11465
= 11465 1
* 395 329
* 11807 5980
* 309 420
* 11809 7581
* 1 7581
= 11810 11811
* 309 1
= 11813 3801
spec 66 395 1716
spec 11814 329 11815
refl 11808
law 11817
subst 11812 11807 5980 11816 11818
= 1 11810
* 11809 1
* 309 600
= 11821 11822
* 400 5
* 11824 1
* 400 59
= 11825 11826
all 11827
spec 86 395 1716
spec 11828 329 11829
spec 11823 5980 11830
subst 11820 11808 11463 11831 11818
subst 11806 11808 11283 11819 11832
refl 11463
law 11834
subst 11805 11463 11283 11833 11835
refl 11284
law 11837
subst 11804 11283 11463 11836 11838
subst 11467 5980 11462 11802 11839
* 11316 1
* 6544 11841
* 11468 11813
= 11842 11843
* 6590 59
* 400 1
* 421 11846
= 11845 11847
all 11848
* 531 17
* 11850 59
* 532 70
= 11851 11852
all 11853
all 11854
spec 940 168 1716
spec 11855 395 11856
spec 11849 3231 11857
spec 11844 11325 11858
subst 11461 11464 11284 11840 11859
refl 11346
law 11861
subst 11460 11346 11284 11860 11862
refl 11340
law 11864
subst 11459 11284 11346 11863 11865
subst 11345 11348 11331 11457 11866
+ 11337 1
= 11338 11868
refl 11336
law 11870
subst 11869 11282 11285 1716 11871
subst 11339 11340 11331 11867 11872
+ 11318 1
* 7582 11874
+ 11337 11435
= 11875 11876
* 11306 8
+ 11307 11441
= 11878 11879
all 11880
spec 74 5981 1716
spec 11881 11326 11882
spec 11877 1 11883
subst 11334 11336 11331 11873 11884
mp 11332 11333 11885
intro 11886
mp 11324 11328 11887
intro 11888
mp 11315 1716 11889
intro 11890
gen 11891
mp 11288 11304 11892
intro 11893
dne 11894
mp 11281 1716 11895
intro 11896
gen 11897
mp 11181 11272 11898
intro 11899
dne 11900
mp 11178 1716 11901
intro 11902
gen 11903
mp 291 1716 11904
intro 11905
dne 11906
intro 11907
intro 11908
intro 11909
intro 11910
gen 11911
gen 11912
gen 11913
gen 11914
mp 978 11168 11915
intro 11916
* 3599 69
= 11918 1
* 112 83
* 112 69
* 127 11921
= 11922 1
* 112 9599
* 146 148
= 1 11925
spec 11540 70 11541
refl 936
law 11928
subst 11926 936 11924 11927 11929
= 11922 3089
= 11921 1
* 17 148
= 1 11933
= 11933 1
= 11933 70
refl 9599
law 11937
subst 11936 70 4650 10730 11938
subst 11935 11111 10974 11132 11939
subst 11934 9599 10974 11940 11938
* 17 64
= 11510 1
* 1 69
= 11519 59
refl 11944
law 11946
subst 11945 69 1307 10879 11947
* 4650 5
spec 10722 5 10723
* 70 5
= 11531 4650
refl 11951
law 11953
subst 11952 70 4650 10730 11954
= 1 11531
spec 10705 5 10735
subst 11956 11951 11942 11957 11954
subst 11943 11951 11949 11955 11958
subst 11943 11949 11944 11950 11959
subst 11943 11944 10974 11948 11960
= 11921 882
refl 83
law 11963
subst 11962 59 64 10698 11964
subst 11932 11942 10974 11961 11965
subst 11932 10974 9599 11941 11966
refl 11920
law 11968
subst 11931 83 9599 11967 11969
subst 11923 11924 936 11930 11970
spec 9995 59 9996
subst 11919 11920 936 11971 11972
gen 11973
gen 11974
gen 11975
gen 11976
mp 941 11917 11977
intro 11978
spec 923 1 1716
mp 308 11980 1716
* 168 1
* 17 10604
s 11983
= 11982 11984
imp 11985 89
all 11986
imp 11987 89
s 59
* 6 11989
= 11990 927
spec 11986 11989 1716
s 64
* 193 11993
* 1 1
* 1 11995
s 11996
= 11994 11997
* 6 5
s 11999
* 5000 12000
= 12001 1
+ 11995 11996
+ 11995 12003
+ 11995 12004
+ 1 12005
+ 1 12006
+ 1 12007
+ 51 12008
+ 51 12009
* 193 193
* 193 12011
s 12012
* 6 6
* 6 12014
s 12015
= 1 12016
= 12016 1
+ 12009 51
+ 925 926
+ 925 12020
+ 925 12021
+ 5 12022
+ 5 12023
+ 5 12024
+ 51 12025
+ 12026 51
= 12027 1
+ 12008 51
+ 51 12029
+ 12025 51
+ 51 12031
= 12032 304
= 12031 1
+ 51 12007
+ 1 12035
spec 10117 12007 10119
+ 12007 51
+ 1 12038
+ 12024 51
+ 5 12040
= 12041 8
= 12040 1
+ 51 12006
+ 1 12044
spec 10117 12006 10119
+ 12006 51
+ 1 12047
+ 12023 51
+ 5 12049
= 12050 8
= 12049 1
+ 51 12005
+ 1 12053
spec 10117 12005 10119
+ 12005 51
+ 1 12056
+ 12022 51
+ 5 12058
= 12059 8
= 12058 1
+ 51 12004
+ 11995 12062
+ 925 304
+ 925 1
+ 51 12065
= 12064 12066
+ 10604 8
+ 10604 1
+ 5 12069
= 12068 12070
all 12071
spec 34 11995 1716
spec 12072 51 12073
spec 12067 12004 12074
+ 12004 51
+ 11995 12076
+ 12021 51
+ 925 12078
= 12079 12065
= 12078 1
+ 51 12003
+ 11995 12082
spec 12067 12003 12074
+ 12003 51
+ 11995 12085
+ 12020 51
+ 925 12087
= 12088 12065
= 12087 1
+ 51 11996
+ 11995 12091
spec 12067 11996 12074
+ 11996 51
+ 11995 12094
+ 926 51
+ 925 12096
= 12097 12065
+ 926 1
+ 1 926
= 12099 12100
spec 15 11996 1716
spec 12101 51 12102
refl 12095
law 12104
subst 12098 12094 12091 12103 12105
+ 12020 1
+ 925 12099
= 12107 12108
+ 10604 5
+ 12110 1
= 12111 12068
all 12112
spec 23 11995 1716
spec 12113 11996 12114
spec 12109 51 12115
subst 12090 12095 12092 12106 12116
subst 12090 12092 12082 12093 12117
refl 12086
law 12119
subst 12089 12085 12082 12118 12120
+ 12021 1
+ 925 12107
= 12122 12123
spec 12113 12003 12114
spec 12124 51 12125
subst 12081 12086 12083 12121 12126
subst 12081 12083 12062 12084 12127
refl 12077
law 12129
subst 12080 12076 12062 12128 12130
+ 12022 1
+ 925 12122
= 12132 12133
spec 12113 12004 12114
spec 12134 51 12135
subst 12061 12077 12063 12131 12136
subst 12061 12063 12053 12075 12137
refl 12057
law 12139
subst 12060 12056 12053 12138 12140
+ 12023 1
+ 5 12132
= 12142 12143
spec 22 12005 8613
spec 12144 51 12145
subst 12052 12057 12054 12141 12146
subst 12052 12054 12044 12055 12147
refl 12048
law 12149
subst 12051 12047 12044 12148 12150
+ 12024 1
+ 5 12142
= 12152 12153
spec 22 12006 8613
spec 12154 51 12155
subst 12043 12048 12045 12151 12156
subst 12043 12045 12035 12046 12157
refl 12039
law 12159
subst 12042 12038 12035 12158 12160
+ 12025 1
+ 5 12152
= 12162 12163
spec 22 12007 8613
spec 12164 51 12165
subst 12034 12039 12036 12161 12166
subst 12034 12036 12009 12037 12167
refl 12030
law 12169
subst 12033 12029 12009 12168 12170
+ 12026 1
+ 51 12162
= 12172 12173
spec 10653 12008 10654
spec 12174 51 12175
subst 12028 12030 12010 12171 12176
s 12009
= 1 12027
+ 12009 0
s 12180
+ 12026 0
s 12182
= 12183 193
add0 12009
law 12185
refl 12181
law 12187
subst 12184 12180 12009 12186 12188
addS 12009 0
law 12190
subst 12028 12181 12178 12189 12191
refl 12019
law 12193
subst 12179 12019 12178 12192 12194
= 12016 193
= 12015 1
+ 1 11995
+ 1 12198
+ 51 12199
* 304 12200
+ 5 925
+ 5 12202
+ 51 12203
* 8829 12204
= 12205 1
+ 1 12004
+ 12200 12207
+ 5 12021
+ 12204 12209
= 12210 1
+ 12199 12207
+ 51 12212
+ 12203 12209
+ 51 12214
= 12215 304
= 12214 1
+ 12198 12207
+ 1 12218
+ 12202 12209
+ 5 12220
= 12221 8
= 12220 1
+ 11995 12207
+ 1 12224
+ 925 12209
+ 5 12226
= 12227 8
+ 925 8
+ 5 12065
= 12229 12230
spec 12072 1 12073
spec 12231 12004 12232
refl 12225
law 12234
subst 12228 12224 12006 12233 12235
+ 12202 1
= 12237 12230
spec 22 11995 8613
spec 12238 12207 12239
subst 12223 12225 12007 12236 12240
refl 12219
law 12242
subst 12222 12218 12007 12241 12243
+ 12203 1
+ 5 12237
= 12245 12246
spec 22 12198 8613
spec 12247 12207 12248
subst 12217 12219 12008 12244 12249
refl 12213
law 12251
subst 12216 12212 12008 12250 12252
+ 12204 1
+ 51 12245
= 12254 12255
spec 10653 12199 10654
spec 12256 12207 12257
subst 12211 12213 12009 12253 12258
* 51 12200
* 1 12200
+ 12260 12261
* 51 12204
* 5 12204
+ 12263 12264
= 12265 1
+ 12200 12261
+ 12204 12264
= 12268 12254
= 12264 1
* 1 12199
+ 52 12271
* 5 12203
+ 8665 12273
= 12274 1
+ 1 12271
+ 5 12273
= 12277 8
= 12273 1
* 1 12198
+ 11995 12280
* 5 12202
+ 925 12282
= 12283 12065
* 5 8
+ 925 59
= 12285 12286
spec 73 1 8718
spec 12287 11995 12288
refl 12281
law 12290
subst 12284 12280 12003 12289 12291
spec 12287 12198 12288
subst 12279 12281 12004 12292 12293
refl 12276
law 12295
subst 12278 12271 12004 12294 12296
+ 1 12273
= 12274 12298
refl 12272
law 12300
subst 12299 52 1 8726 12301
subst 12275 12276 12207 12297 12302
spec 8733 12199 8734
subst 12270 12272 12207 12303 12304
refl 12267
law 12306
subst 12269 12261 12207 12305 12307
+ 1 12264
= 12265 12309
= 12263 1
* 51 12199
+ 10778 12312
* 51 12203
+ 10778 12314
= 12315 1
+ 51 12312
+ 51 12314
= 12318 304
= 12314 1
* 51 12198
+ 55 12321
* 51 12202
+ 218 12323
= 12324 1
+ 1 12321
+ 5 12323
= 12327 8
= 12323 1
* 51 11995
+ 55 12330
* 51 925
+ 218 12332
= 12333 1
+ 1 12330
+ 5 12332
= 12336 8
spec 56 11995 1716
refl 12335
law 12339
subst 12337 12330 11995 12338 12340
+ 1 12332
= 12333 12342
refl 12331
law 12344
subst 12343 55 1 9215 12345
subst 12334 12335 12198 12341 12346
spec 10085 1 10086
spec 10084 11995 12348
subst 12329 12331 12198 12347 12349
refl 12326
law 12351
subst 12328 12321 12198 12350 12352
+ 1 12323
= 12324 12354
refl 12322
law 12356
subst 12355 55 1 9215 12357
subst 12325 12326 12199 12353 12358
spec 10084 12198 12348
subst 12320 12322 12199 12359 12360
refl 12317
law 12362
subst 12319 12312 12199 12361 12363
+ 1 12314
= 12315 12365
refl 12313
law 12367
subst 12366 10778 51 10793 12368
subst 12316 12317 12200 12364 12369
spec 10800 12199 10801
subst 12311 12313 12200 12370 12371
refl 12262
law 12373
subst 12310 12260 12200 12372 12374
subst 12266 12267 12208 12308 12375
spec 8833 1 8834
spec 8832 12200 12377
subst 12206 12262 12208 12376 12378
subst 12206 12208 12009 12259 12379
* 304 12011
* 8829 12014
= 12382 8830
= 12014 1
* 304 304
* 8829 8829
= 12386 1
+ 304 12198
spec 10652 12198 11238
* 1 304
+ 10798 12390
* 51 8829
* 5 8829
+ 12392 12393
= 12394 1
+ 304 12390
+ 8829 12393
= 12397 10651
= 12393 1
+ 52 11995
+ 8665 925
+ 1 925
= 12401 12402
refl 12400
law 12404
subst 12403 52 1 8726 12405
spec 8733 1 8734
subst 12399 12400 12198 12406 12407
refl 12396
law 12409
subst 12398 12390 12198 12408 12410
+ 1 12393
= 12394 12412
= 12392 1
+ 10778 218
= 12415 1
+ 51 55
+ 51 218
= 12418 304
refl 12417
law 12420
subst 12419 55 1 9215 12421
+ 1 218
= 12415 12423
refl 10799
law 12425
subst 12424 10778 51 10793 12426
subst 12416 12417 304 12422 12427
spec 10800 1 10801
subst 12414 10799 304 12428 12429
refl 12391
law 12431
subst 12413 10798 304 12430 12432
subst 12395 12396 12388 12411 12433
spec 8832 304 12377
subst 12387 12391 12388 12434 12435
subst 12387 12388 12200 12389 12436
* 304 193
* 8829 6
= 12439 8830
refl 12438
law 12441
subst 12440 193 304 11261 12442
* 1 6
= 12014 12444
refl 12011
law 12446
subst 12445 193 304 11261 12447
subst 12384 12438 12385 12443 12448
subst 12384 12385 12200 12437 12449
refl 12381
law 12451
subst 12383 12011 12200 12450 12452
* 1 12014
= 12015 12454
refl 12012
law 12456
subst 12455 193 304 11261 12457
subst 12197 12381 12201 12453 12458
subst 12197 12201 12009 12380 12459
refl 12013
law 12461
subst 12196 12012 12009 12460 12462
subst 12018 12178 12019 12195 12463
subst 12018 12019 12010 12177 12464
subst 12017 12013 12010 12465 12462
+ 51 304
+ 51 12198
* 12467 12468
+ 51 8829
+ 51 12202
* 12470 12471
= 12472 1
+ 1 12207
+ 51 12474
+ 12468 12475
+ 5 12209
+ 51 12477
+ 12471 12478
= 12479 1
+ 12198 12475
+ 51 12481
+ 12202 12478
+ 51 12483
= 12484 304
= 12483 1
+ 11995 12475
+ 1 12487
+ 925 12478
+ 5 12489
= 12490 8
= 12489 1
+ 11995 12474
+ 51 12493
+ 925 12477
+ 51 12495
= 12496 304
= 12495 1
spec 12231 12207 12232
subst 12498 12225 12007 12236 12499
refl 12494
law 12501
subst 12497 12493 12007 12500 12502
spec 12067 12474 12074
subst 12492 12494 12035 12503 12504
refl 12488
law 12506
subst 12491 12487 12035 12505 12507
spec 12238 12475 12239
subst 12486 12488 12036 12508 12509
subst 12486 12036 12009 12037 12510
refl 12482
law 12512
subst 12485 12481 12009 12511 12513
+ 12471 1
+ 51 12237
= 12515 12516
spec 10653 12198 10654
spec 12517 12475 12518
subst 12480 12482 12010 12514 12519
* 51 12468
* 304 12468
+ 12521 12522
* 51 12471
* 8829 12471
+ 12524 12525
= 12526 1
+ 12468 12522
+ 12471 12525
= 12529 12515
= 12525 1
+ 1 12003
+ 12468 12532
+ 5 12020
+ 12471 12534
= 12535 1
+ 12198 12532
+ 51 12537
+ 12202 12534
+ 51 12539
= 12540 304
= 12539 1
+ 11995 12532
+ 1 12543
+ 925 12534
+ 5 12545
= 12546 8
spec 12231 12003 12232
refl 12544
law 12549
subst 12547 12543 12207 12548 12550
spec 12238 12532 12239
subst 12542 12544 12474 12551 12552
refl 12538
law 12554
subst 12541 12537 12474 12553 12555
spec 12517 12532 12518
subst 12536 12538 12475 12556 12557
* 1 12468
+ 12521 12559
* 5 12471
+ 12524 12561
= 12562 1
+ 12468 12559
+ 12471 12561
= 12565 12515
= 12561 1
+ 52 12280
+ 8665 12282
= 12569 1
+ 1 12280
+ 5 12282
= 12572 8
refl 12571
law 12574
subst 12573 12280 12003 12289 12575
+ 1 12282
= 12569 12577
refl 12568
law 12579
subst 12578 52 1 8726 12580
subst 12570 12571 12532 12576 12581
spec 8733 12198 8734
subst 12567 12568 12532 12582 12583
refl 12564
law 12585
subst 12566 12559 12532 12584 12586
+ 1 12561
= 12562 12588
= 12524 1
+ 10778 12321
+ 10778 12323
= 12592 1
+ 51 12321
+ 51 12323
= 12595 304
refl 12594
law 12597
subst 12596 12321 12198 12350 12598
= 12592 12354
refl 12591
law 12601
subst 12600 10778 51 10793 12602
subst 12593 12594 12468 12599 12603
spec 10800 12198 10801
subst 12590 12591 12468 12604 12605
refl 12560
law 12607
subst 12589 12521 12468 12606 12608
subst 12563 12564 12533 12587 12609
spec 8832 12468 12377
subst 12531 12560 12533 12610 12611
subst 12531 12533 12475 12558 12612
refl 12528
law 12614
subst 12530 12522 12475 12613 12615
+ 1 12525
= 12526 12617
refl 12523
law 12619
subst 12618 12521 12468 12606 12620
subst 12527 12528 12476 12616 12621
* 12470 1
+ 55 8830
= 12623 12624
spec 8833 304 8834
spec 12625 12468 12626
subst 12473 12523 12476 12622 12627
subst 12473 12476 12010 12520 12628
* 193 1
s 12630
* 12467 12631
* 12470 12000
= 12633 12623
= 12000 1
+ 12198 51
+ 12202 51
= 12637 1
+ 51 11995
+ 1 12639
spec 10117 11995 10119
+ 11995 51
+ 1 12642
+ 925 51
+ 5 12644
= 12645 8
= 12065 12402
spec 15 11995 1716
spec 12647 51 12648
refl 12643
law 12650
subst 12646 12642 12639 12649 12651
spec 12238 51 12239
subst 12638 12643 12640 12652 12653
subst 12638 12640 12468 12641 12654
s 12198
= 1 12637
+ 12198 0
s 12658
+ 12202 0
s 12660
= 12661 193
add0 12198
law 12663
refl 12659
law 12665
subst 12662 12658 12198 12664 12666
addS 12198 0
law 12668
subst 12638 12659 12656 12667 12669
refl 12636
law 12671
subst 12657 12636 12656 12670 12672
= 12000 193
= 11999 1
* 304 1
* 8829 5
= 12677 1
+ 55 11995
+ 218 925
= 12680 12402
refl 12679
law 12682
subst 12681 55 1 9215 12683
spec 8832 1 12377
subst 12678 12679 12198 12684 12685
= 11999 64
refl 12630
law 12688
subst 12687 193 304 11261 12689
subst 12675 12676 12198 12686 12690
refl 12631
law 12692
subst 12674 12630 12198 12691 12693
subst 12635 12656 12636 12673 12694
subst 12635 12636 12468 12655 12695
refl 12632
law 12697
subst 12634 12631 12468 12696 12698
* 1 12000
= 12001 12700
s 193
= 5000 1
+ 304 51
+ 8829 51
= 12705 1
+ 51 11242
+ 51 11213
= 12708 304
refl 12707
law 12710
subst 12709 11242 304 11244 12711
spec 10652 51 11238
subst 12706 12707 12467 12712 12713
s 304
= 1 12705
+ 304 0
s 12717
+ 8829 0
s 12719
= 12720 193
add0 304
law 12722
refl 12718
law 12724
subst 12721 12717 304 12723 12725
addS 304 0
law 12727
subst 12706 12718 12715 12726 12728
refl 12704
law 12730
subst 12716 12704 12715 12729 12731
= 5000 193
refl 12702
law 12734
subst 12733 193 304 11261 12735
subst 12703 12715 12704 12732 12736
subst 12703 12704 12467 12714 12737
* 12702 12631
refl 12739
law 12740
subst 12701 12702 12467 12738 12741
subst 12002 12632 12469 12699 12742
subst 12002 12469 12010 12629 12743
subst 12002 12010 12013 12466 12744
subst 11998 193 5 4858 12745
mp 11991 11992 12746
intro 12747
mp 11988 1716 12748
intro 12749
gen 12750
mp 196 11981 12751
intro 12752
dne 12753
intro 12754
gen 12755
mp 933 11979 12756
intro 12757
mp 308 3057 1716
mp 3053 12759 3067
intro 12760
mp 192 4815 12761
intro 12762
gen 12763
mp 924 12758 12764
intro 12765
imp 1263 908
imp 308 12767
all 12768
imp 12769 912
imp 12770 89
imp 12771 89
imp 308 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 920 12777
all 12778
imp 1306 908
imp 308 12780
all 12781
imp 12782 200
imp 12783 89
imp 12784 89
imp 308 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
ind 920
= 59 168
imp 12792 89
all 12793
imp 12794 89
imp 1306 12795
imp 308 12796
all 12797
imp 102 89
imp 12798 12799
imp 12800 89
imp 12801 89
imp 483 12802
imp 12803 89
spec 12788 193 1716
mp 483 1716 11183
spec 2370 0 2373
mp 308 12807 1716
mp 1306 12808 1716
mp 1302 4976 12809
intro 12810
dne 12811
intro 12812
intro 12813
gen 12814
mp 12798 1716 12815
mp 102 12816 7953
intro 12817
mp 12801 12806 12818
intro 12819
mp 12804 12805 12820
intro 12821
mp 12790 12791 12822
imp 5145 908
imp 308 12824
all 12825
imp 12826 4885
imp 12827 89
imp 12828 89
imp 308 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
* 5 168
= 304 12835
imp 12836 89
all 12837
imp 12838 89
* 17 329
= 59 12840
imp 12841 89
all 12842
imp 12843 89
imp 1263 12844
imp 308 12845
all 12846
= 113 12835
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12847 12852
imp 12853 89
imp 12854 89
imp 12839 12855
imp 12856 89
spec 12832 12444 1716
spec 816 1 1716
spec 815 6 12859
mp 308 12860 1716
mp 1259 12861 5179
mp 12839 1716 12862
= 1 168
imp 12864 89
= 70 112
imp 12866 89
all 12867
imp 12868 89
= 70 148
imp 12870 89
all 12871
imp 12872 89
imp 12869 12873
spec 893 1 1716
spec 892 5 12875
spec 12874 168 12876
imp 562 993
imp 308 12878
spec 12879 1 1716
mp 308 12880 1716
spec 895 17 10486
spec 209 168 10484
mp 1263 12883 1716
mp 12865 12884 1716
mp 628 12882 12885
mp 451 12881 12886
mp 908 12877 12887
mp 12844 1716 12888
intro 12889
= 64 12835
spec 12842 5 1716
= 4650 12840
subst 3064 1 168 1716 3066
* 1 329
= 616 12895
spec 66 168 1716
spec 12896 5 12897
subst 12893 168 1 12894 12898
mp 12891 12892 12899
intro 12900
mp 12844 1716 12901
intro 12902
mp 12865 12890 12903
intro 12904
dne 12905
intro 12906
intro 12907
gen 12908
mp 12847 1716 12909
= 8 12835
imp 12911 89
all 12912
imp 12913 89
spec 4756 1 4757
spec 8129 12444 12915
mp 121 12916 1716
spec 903 1 1716
spec 902 6 12918
mp 1259 12919 5179
mp 12914 12917 12920
mp 12851 12910 12921
intro 12922
mp 12854 12863 12923
intro 12924
mp 12857 12858 12925
intro 12926
intro 12927
mp 121 1716 1716
intro 12929
intro 12930
mp 913 1716 12931
intro 12932
dne 12933
mp 121 12928 12934
intro 12935
mp 911 1716 1716
intro 12937
intro 12938
mp 913 1716 12939
intro 12940
dne 12941
mp 911 12936 12942
intro 12943
mp 914 1716 1716
intro 12945
intro 12946
mp 916 1716 12947
intro 12948
dne 12949
mp 914 12944 12950
intro 12951
mp 916 1716 7262
intro 12953
dne 12954
mp 308 12952 12955
intro 12956
mp 917 12957 1716
mp 12834 1716 12958
intro 12959
gen 12960
mp 919 1716 12961
intro 12962
dne 12963
intro 12964
gen 12965
mp 12779 12823 12966
gen 12967
mp 922 12766 12968
intro 12969
+ 8668 1
= 12971 69
imp 12972 89
all 12973
imp 12974 89
= 25 8668
imp 12976 89
all 12977
imp 12978 89
= 113 9487
imp 12980 89
all 12981
imp 12982 89
+ 9487 1
= 12984 5
imp 12985 89
all 12986
imp 12987 89
imp 12988 121
imp 12983 12989
spec 8130 8665 8131
spec 12990 59 12991
= 5 8665
imp 4347 121
spec 110 5 1716
spec 12994 8665 12995
= 1 8668
refl 8665
law 12998
subst 12997 8665 5 3692 12999
mp 12993 12996 13000
mp 12979 12992 13001
= 12984 148
imp 13003 89
all 13004
imp 13005 89
imp 308 13006
imp 10301 13007
= 147 3164
imp 13009 89
all 13010
imp 13011 89
imp 108 13012
imp 8180 13013
all 13014
= 1501 112
imp 13016 89
all 13017
imp 13018 89
* 252 17
+ 13020 1
= 13021 148
imp 13022 89
all 13023
imp 13024 89
imp 108 13025
imp 13019 13026
all 13027
all 13028
spec 157 5 1716
spec 13029 5 13030
spec 13015 51 13031
spec 13008 1 13032
mp 7297 13033 7299
mp 308 13034 1716
mp 12975 13002 13035
intro 13036
gen 13037
gen 13038
mp 904 12970 13039
intro 13040
+ 4009 1
= 13042 11213
imp 13043 89
all 13044
imp 13045 89
= 4064 18
imp 13047 89
all 13048
imp 13049 89
imp 13050 8127
all 13051
spec 166 5 1716
spec 13052 1 13053
spec 164 51 13054
= 169 11213
imp 13056 89
all 13057
imp 13058 89
= 13042 168
imp 13060 89
all 13061
imp 13062 89
+ 4014 1
= 13064 329
imp 13065 89
all 13066
imp 13067 89
= 13064 5
imp 13069 89
all 13070
imp 13071 89
imp 5966 13072
imp 13068 13073
+ 4051 1
= 13075 17
imp 13076 89
all 13077
imp 13078 89
= 13075 5
imp 13080 89
all 13081
imp 13082 89
imp 108 13083
imp 13079 13084
all 13085
spec 125 11213 1716
spec 13086 6 13087
spec 13074 11242 13088
= 11213 6
imp 11216 13072
spec 110 11213 1716
spec 13091 6 13092
refl 6
law 13094
subst 12864 6 8829 11231 13095
subst 11216 8829 6 13096 11214
mp 13090 13093 13097
mp 13063 13089 13098
= 7 11213
imp 13100 89
all 13101
imp 13102 89
= 330 168
imp 13104 89
all 13105
imp 13106 89
imp 186 5966
imp 13107 13108
spec 7356 193 7357
spec 13109 11242 13110
mp 173 13111 1716
= 193 11242
imp 11241 186
spec 110 193 1716
spec 13114 11242 13115
subst 11245 11242 304 11244 11259
subst 11241 304 11242 13117 11261
mp 13113 13116 13118
mp 13103 13112 13119
mp 13059 13099 13120
mp 13046 13055 13121
intro 13122
gen 13123
gen 13124
mp 897 13041 13125
intro 13126
= 3089 934
imp 13128 89
all 13129
imp 13130 89
* 112 64
= 13132 69
spec 13129 64 1716
* 127 1307
= 13135 1
* 882 5
* 3164 17
= 13138 4650
refl 13137
law 13140
subst 13139 882 17 1716 13141
= 1 13138
spec 3925 5 3932
subst 13143 13137 13132 13144 13141
subst 13136 13137 69 13142 13145
mp 13133 13134 13146
intro 13147
mp 13131 1716 13148
intro 13149
gen 13150
mp 885 1716 13151
intro 13152
dne 13153
intro 13154
gen 13155
gen 13156
gen 13157
mp 894 13127 13158
intro 13159
= 7 355
imp 13161 89
all 13162
imp 13163 89
imp 503 505
imp 393 505
= 330 253
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 451 13171
imp 13172 89
imp 13173 89
imp 4371 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 387 13179
imp 495 13180
imp 13181 89
imp 13166 13182
imp 13183 89
imp 13184 89
imp 13165 13185
imp 13186 89
imp 859 13187
imp 204 13188
imp 797 13189
imp 387 13190
imp 495 13191
imp 1505 393
imp 2172 1635
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 499 13198
imp 1500 13199
imp 13200 89
imp 506 13201
imp 13202 89
imp 13203 89
imp 13193 13204
imp 13205 89
imp 13170 13206
imp 451 13207
imp 1394 13208
imp 499 13209
imp 1500 13210
all 13211
= 563 310
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 562 13217
imp 13218 89
imp 13219 89
imp 1738 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 499 13225
imp 1660 13226
imp 13227 89
imp 506 13228
imp 13229 89
imp 13230 89
imp 1723 13231
imp 13232 89
imp 4837 13233
imp 451 13234
imp 1627 13235
imp 499 13236
imp 1660 13237
all 13238
all 13239
spec 592 17 1716
spec 13240 1 13241
spec 13212 5 13242
spec 13192 1 13243
mp 383 13244 1716
imp 797 308
imp 1394 308
all 13247
spec 835 17 1716
spec 2384 17 2385
mp 2382 13250 2387
mp 383 13251 1716
mp 499 13249 13252
spec 13248 5 13253
spec 13246 1 13254
mp 831 13255 1716
mp 308 13245 13256
mp 831 13257 1716
mp 92 13258 10218
+ 219 1
= 13260 355
imp 13261 89
all 13262
imp 13263 89
= 7 219
imp 13265 89
all 13266
imp 13267 89
= 169 5877
imp 13269 89
all 13270
imp 13271 89
+ 5877 1
= 13273 5
imp 13274 89
all 13275
imp 13276 89
imp 13277 186
imp 13272 13278
s 55
spec 10257 13280 10258
spec 13279 4650 13281
= 193 13280
spec 13114 13280 13115
= 1 219
= 219 1
= 219 193
refl 13280
law 13288
subst 13287 55 1 9215 13289
subst 13286 193 11242 11260 13290
subst 13286 11242 304 11244 13291
subst 13285 13280 304 13292 13289
subst 11241 304 13280 13293 11261
mp 13283 13284 13294
mp 13268 13282 13295
= 4727 355
imp 13297 89
all 13298
imp 13299 89
= 13260 148
imp 13301 89
all 13302
imp 13303 89
= 13273 146
imp 13305 89
all 13306
imp 13307 89
imp 4743 13277
imp 13308 13309
+ 5839 1
= 13311 17
imp 13312 89
all 13313
imp 13314 89
= 13311 5
imp 13316 89
all 13317
imp 13318 89
imp 108 13319
imp 13315 13320
all 13321
spec 125 13280 1716
spec 13322 70 13323
spec 13310 4650 13324
= 13273 3164
imp 13326 89
all 13327
imp 13328 89
imp 108 13329
imp 387 13330
imp 495 13331
= 13273 3926
imp 13333 89
all 13334
imp 13335 89
imp 108 13336
imp 387 13337
imp 1500 13338
all 13339
= 13273 148
imp 13341 89
all 13342
imp 13343 89
imp 108 13344
imp 387 13345
imp 383 13346
all 13347
all 13348
spec 852 51 1716
spec 13349 17 13350
spec 13340 1 13351
spec 13332 1 13352
mp 383 13353 1716
mp 308 13354 13256
mp 92 13355 10218
mp 13304 13325 13356
spec 4782 4650 4783
mp 10696 13358 10730
mp 13300 13357 13359
mp 13264 13296 13360
mp 13164 13259 13361
intro 13362
intro 13363
gen 13364
gen 13365
gen 13366
mp 881 13160 13367
intro 13368
+ 11316 1
= 13370 148
imp 13371 89
all 13372
imp 13373 89
= 842 11316
imp 13375 89
all 13376
imp 13377 89
= 1405 6949
imp 13379 89
all 13380
imp 13381 89
+ 6949 1
= 13383 5
imp 13384 89
all 13385
imp 13386 89
= 1405 5
imp 13388 89
all 13389
imp 13390 89
imp 13387 13391
imp 13382 13392
= 3825 17
imp 13394 89
all 13395
imp 13396 89
= 3825 5
imp 13398 89
all 13399
imp 13400 89
imp 108 13401
imp 13397 13402
all 13403
spec 125 10598 1716
spec 13404 3231 13405
spec 13393 70 13406
+ 146 51
+ 13408 1
= 13409 11316
imp 13410 89
all 13411
imp 13412 89
= 842 13408
imp 13414 89
all 13415
imp 13416 89
+ 1403 51
= 1405 13418
imp 13419 89
all 13420
imp 13421 89
+ 13418 1
= 13423 5
imp 13424 89
all 13425
imp 13426 89
imp 13427 13391
imp 13422 13428
+ 148 51
spec 13404 13430 13405
spec 13429 3231 13431
= 10598 13430
= 841 1
imp 13434 13391
spec 110 10598 1716
spec 13435 13430 13436
= 1 13408
= 13408 1
spec 11507 51 11508
= 13408 11242
refl 13430
law 13442
subst 13441 148 355 10015 13443
subst 13439 10825 10618 13440 13444
subst 13438 13430 10618 13445 13443
s 355
+ 5711 51
= 1 13448
= 13448 1
+ 5711 0
s 13451
= 13452 193
add0 355
law 13454
refl 10831
law 13456
subst 13453 10830 355 13455 13457
addS 355 0
law 13459
subst 13450 10831 13447 13458 13460
refl 10825
law 13462
subst 13449 10825 13447 13461 13463
= 841 193
refl 10598
law 13466
subst 13465 148 355 10015 13467
subst 13434 13447 10825 13464 13468
subst 13434 10825 10618 13440 13469
subst 13434 10618 13430 13446 13470
mp 13433 13437 13471
mp 13417 13432 13472
+ 146 17
+ 13474 1
= 13475 11316
imp 13476 89
all 13477
imp 13478 89
= 13409 13474
imp 13480 89
all 13481
imp 13482 89
+ 1403 112
= 13423 13484
imp 13485 89
all 13486
imp 13487 89
+ 13484 1
= 13489 5
imp 13490 89
all 13491
imp 13492 89
imp 13493 13427
imp 13488 13494
+ 3823 51
+ 13496 1
= 13497 17
imp 13498 89
all 13499
imp 13500 89
= 13497 5
imp 13502 89
all 13503
imp 13504 89
imp 108 13505
imp 13501 13506
all 13507
+ 148 5
spec 125 13430 1716
spec 13508 13509 13510
spec 13495 3231 13511
= 147 146
imp 13513 89
all 13514
imp 13515 89
+ 1403 1
= 13517 1403
imp 13518 89
all 13519
imp 13520 89
+ 1403 5
= 13423 13522
imp 13523 89
all 13524
imp 13525 89
imp 308 13526
imp 13521 13527
+ 3823 1
= 13529 3823
imp 13530 89
all 13531
imp 13532 89
+ 3823 17
+ 13534 1
+ 3823 5
= 13535 13536
imp 13537 89
all 13538
imp 13539 89
imp 108 13540
imp 13533 13541
all 13542
* 309 252
+ 13544 1
= 13545 112
imp 13546 89
all 13547
imp 13548 89
+ 13544 17
+ 13550 1
= 13551 135
imp 13552 89
all 13553
imp 13554 89
imp 108 13555
imp 13549 13556
all 13557
all 13558
spec 144 148 1716
spec 13559 148 13560
spec 13543 51 13561
spec 13528 5 13562
spec 92 148 1716
mp 13516 13563 13564
mp 387 13565 1716
mp 13483 13512 13566
= 13509 3231
= 13474 1
imp 13569 13493
spec 110 13509 1716
spec 13570 3231 13571
= 1 11316
subst 13573 3231 11639 11789 11787
+ 355 5
spec 11507 5 11508
= 13474 42
refl 13509
law 13578
subst 13577 148 355 10015 13579
subst 13569 13575 11639 13576 13580
subst 13569 11639 3231 13574 13581
mp 13568 13572 13582
mp 13479 13567 13583
mp 13413 13473 13584
mp 13378 13407 13585
= 13383 3164
imp 13587 89
all 13588
imp 13589 89
imp 121 13590
imp 2546 13591
* 748 17
+ 13593 1
= 13594 3926
imp 13595 89
all 13596
imp 13597 89
imp 108 13598
imp 2611 13599
all 13600
* 1767 17
+ 13602 1
= 13603 148
imp 13604 89
all 13605
imp 13606 89
imp 108 13607
imp 2674 13608
all 13609
all 13610
spec 157 329 1716
spec 13611 17 13612
spec 13601 5 13613
spec 13592 1 13614
mp 840 13615 1716
mp 108 13616 1716
mp 13374 13586 13617
intro 13618
intro 13619
intro 13620
gen 13621
gen 13622
gen 13623
gen 13624
mp 853 13369 13625
intro 13626
imp 783 308
all 13628
imp 833 13629
all 13630
imp 720 308
all 13632
ind 833
imp 354 721
spec 723 5 1716
spec 13635 1 13636
mp 720 13637 1716
subst 3064 1 51 13638 3066
spec 92 51 1716
subst 308 51 1 13639 13640
intro 13641
gen 13642
mp 13633 13634 13643
= 5 3915
imp 13645 89
imp 4371 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 4311 13651
imp 3742 89
imp 3535 13653
all 13654
spec 808 17 1716
spec 13655 5 13656
spec 13652 1 13657
mp 783 13658 1716
mp 799 1716 1716
intro 13660
intro 13661
mp 801 1716 13662
intro 13663
dne 13664
subst 3897 5 798 13665 3899
spec 815 112 12859
imp 4371 308
spec 13668 1 1716
mp 797 1716 1716
intro 13670
intro 13671
mp 801 1716 13672
intro 13673
dne 13674
mp 797 13669 13675
mp 308 13667 13676
mp 945 13677 1716
subst 308 798 5 13666 13678
mp 387 1716 13679
intro 13680
gen 13681
mp 804 13659 13682
intro 13683
dne 13684
intro 13685
gen 13686
intro 13687
gen 13688
mp 13631 13644 13689
intro 13690
gen 13691
mp 836 13627 13692
intro 13693
+ 10778 1
= 13695 69
imp 13696 89
all 13697
imp 13698 89
= 304 10778
imp 13700 89
all 13701
imp 13702 89
= 13695 5
imp 13704 89
all 13705
imp 13706 89
imp 13707 308
imp 13703 13708
spec 2371 10778 2372
spec 13709 59 13710
= 51 10778
= 51 1
imp 13713 308
spec 110 51 1716
spec 13714 10778 13715
= 1 10778
refl 10778
law 13718
subst 13717 10778 51 10793 13719
mp 13712 13716 13720
mp 13703 13711 13721
= 13695 148
imp 13723 89
all 13724
imp 13725 89
imp 308 13726
imp 499 13727
= 8195 3164
imp 13729 89
all 13730
imp 13731 89
imp 108 13732
imp 945 13733
all 13734
spec 8210 5 8211
spec 13735 51 13736
spec 13728 1 13737
mp 387 13738 1716
mp 308 13739 1716
mp 13699 13722 13740
intro 13741
intro 13742
gen 13743
gen 13744
mp 817 13694 13745
intro 13746
imp 4377 89
= 112 2489
imp 13749 89
imp 1794 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
s 11850
= 7 13756
imp 13757 89
all 13758
imp 13759 89
* 1 13756
+ 13761 5
= 112 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13760 13767
imp 13768 89
imp 13769 89
all 13770
imp 5808 89
all 13772
imp 13773 89
all 13774
spec 746 5 1716
spec 13775 1 13776
spec 744 112 13777
= 127 3778
imp 13779 89
imp 4503 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
spec 13783 1 1716
= 127 225
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 223 13791
imp 13792 89
= 395 244
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 242 13798
imp 13799 89
= 395 519
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 518 13805
imp 13806 89
imp 13800 13807
imp 1445 13808
all 13809
all 13810
= 169 1450
imp 13812 89
all 13813
imp 13814 89
+ 1455 17
= 127 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
imp 13823 89
imp 13811 13824
imp 13825 89
imp 13826 89
imp 13793 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
spec 1792 17 1716
= 217 5877
imp 13834 89
all 13835
imp 13836 89
+ 5882 51
= 112 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13837 13843
imp 13844 89
* 256 127
s 13846
= 403 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 401
= 252 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
imp 1208 13860
imp 510 13861
all 13862
all 13863
imp 13864 13770
imp 13865 89
imp 13866 89
imp 13845 13867
imp 13868 89
spec 13830 5 1716
mp 13845 1716 1716
= 330 2190
imp 13872 89
all 13873
imp 13874 89
* 1264 252
s 13876
= 514 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 512
= 395 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 6629 13890
imp 13875 13891
* 256 395
s 13893
= 1512 13894
imp 13895 89
all 13896
imp 13897 89
* 1 13894
+ 13899 1510
= 309 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 13898 13905
imp 13906 89
imp 1084 13907
imp 2551 13908
all 13909
spec 13910 5 1716
spec 13892 1 13911
= 1803 1767
imp 13913 89
all 13914
imp 13915 89
imp 6869 5966
imp 7141 13917
spec 7356 395 7357
spec 13918 748 13919
mp 510 13920 1716
spec 102 395 1716
mp 13916 13921 13922
mp 3746 13912 13923
mp 1208 13924 1716
intro 13925
intro 13926
gen 13927
gen 13928
mp 13864 1716 13929
mp 13769 13930 1716
intro 13931
mp 13866 13871 13932
intro 13933
mp 13869 13870 13934
intro 13935
mp 13832 13833 13936
intro 13937
mp 1794 1716 13938
* 3750 17
s 13940
= 693 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 691
= 112 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
= 563 13941
imp 13955 89
all 13956
imp 13957 89
+ 13946 127
= 112 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13958 13964
imp 13965 89
* 2515 112
s 13967
= 1557 13968
imp 13969 89
all 13970
imp 13971 89
* 1 13968
+ 13973 252
= 127 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13972 13979
imp 13980 89
= 7 13968
imp 13982 89
all 13983
imp 13984 89
+ 13973 5
= 127 13986
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 13985 13991
imp 13992 89
imp 13993 4514
imp 13981 13994
* 2558 127
s 13996
= 169 13997
imp 13998 89
all 13999
imp 14000 89
* 1 13997
+ 14002 17
= 252 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14001 14008
imp 14009 89
= 7 13997
imp 14011 89
all 14012
imp 14013 89
+ 14002 5
= 252 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 14022 104
imp 14010 14023
all 14024
imp 6629 104
imp 6617 14026
all 14027
all 14028
= 309 664
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 662 14034
imp 14035 89
= 309 676
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 675 14041
imp 14042 89
imp 14043 104
imp 14036 14044
all 14045
all 14046
all 14047
spec 689 17 1716
spec 14048 5 14049
spec 14029 420 14050
spec 14025 112 14051
spec 13995 2489 14052
mp 13966 14053 1716
= 1557 531
imp 14055 89
all 14056
imp 14057 89
= 1846 748
imp 14059 89
all 14060
imp 14061 89
* 748 112
s 14063
= 7 14064
imp 14065 89
all 14066
imp 14067 89
* 1 14064
+ 14069 5
= 127 14070
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14068 14075
imp 14076 89
= 312 13968
imp 14078 89
all 14079
imp 14080 89
+ 13973 310
= 127 14082
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14077 14089
imp 14062 14090
imp 3746 13861
all 14092
spec 14093 127 1716
spec 14091 1 14094
spec 92 420 1716
mp 14058 14095 14096
mp 13769 14097 1716
mp 13954 14054 14098
mp 13749 13939 14099
intro 14100
mp 13752 13786 14101
intro 14102
mp 13785 1716 14103
intro 14104
gen 14105
mp 13771 13778 14106
intro 14107
dne 14108
intro 14109
mp 771 1716 1716
intro 14111
intro 14112
mp 773 1716 14113
intro 14114
dne 14115
mp 771 14110 14116
intro 14117
mp 755 1716 1716
intro 14119
intro 14120
mp 773 1716 14121
intro 14122
dne 14123
mp 755 14118 14124
intro 14125
mp 774 1716 1716
intro 14127
intro 14128
mp 776 1716 14129
intro 14130
dne 14131
mp 774 14126 14132
intro 14133
mp 776 1716 6519
intro 14135
dne 14136
mp 232 14134 14137
intro 14138
mp 777 14139 1716
mp 13755 1716 14140
intro 14141
gen 14142
mp 779 1716 14143
intro 14144
dne 14145
mp 13748 1716 14146
intro 14147
gen 14148
mp 782 1716 14149
intro 14150
dne 14151
intro 14152
gen 14153
gen 14154
gen 14155
mp 809 13747 14156
intro 14157
imp 651 89
all 14159
+ 1032 5
= 14161 17
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 675 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
* 193 5
spec 735 14172 1716
spec 14171 17 14173
imp 683 89
all 14175
imp 14176 89
spec 14175 1 1716
= 14161 252
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 675 14183
imp 14184 89
imp 14185 683
* 958 1
+ 14187 5
= 14188 395
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 5676 14193
imp 14194 89
imp 14195 5685
all 14196
= 644 309
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 242 14202
imp 14203 89
= 309 244
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 242 14209
imp 14210 89
imp 14204 14211
all 14212
all 14213
spec 740 112 1716
spec 14214 17 14215
spec 14197 5 14216
spec 14186 1 14217
mp 651 14218 1716
mp 251 14178 14219
intro 14220
mp 14177 1716 14221
intro 14222
gen 14223
mp 14160 14174 14224
intro 14225
dne 14226
gen 14227
gen 14228
gen 14229
mp 747 14158 14230
intro 14231
mp 242 1716 1716
intro 14233
intro 14234
mp 650 1716 14235
intro 14236
dne 14237
mp 242 1716 14238
mp 648 1716 1716
intro 14240
intro 14241
mp 650 1716 14242
intro 14243
dne 14244
spec 666 1 1716
= 252 1
+ 8064 17
= 14248 42
= 1032 663
spec 66 238 1716
spec 14250 1 14251
refl 644
law 14253
subst 14249 643 243 14252 14254
= 1 14248
subst 14256 644 127 1716 14254
subst 14247 644 244 14255 14257
mp 245 14246 14258
intro 14259
mp 668 1716 14260
intro 14261
gen 14262
mp 647 14245 14263
intro 14264
dne 14265
mp 248 14239 14266
intro 14267
intro 14268
gen 14269
gen 14270
gen 14271
gen 14272
mp 741 14232 14273
intro 14274
= 629 168
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 628 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 734 14285
all 14286
= 7 168
imp 14288 89
all 14289
imp 14290 89
+ 11982 5
= 14292 0
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
ind 734
+ 58 0
= 14304 0
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 483 14309
imp 14310 89
spec 14300 0 1716
* 193 0
+ 14313 0
= 14314 0
spec 14306 0 1716
* 6 0
+ 14317 0
= 14318 1
mul0 193
law 14320
add0 14313
law 14322
subst 14319 14313 0 14321 14323
mp 14315 14316 14324
intro 14325
mp 14308 12806 14326
intro 14327
mp 14311 14312 14328
intro 14329
mp 14302 14303 14330
+ 600 5
= 14332 329
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 10279 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
mp 728 1716 1716
intro 14343
intro 14344
mp 730 1716 14345
intro 14346
dne 14347
+ 11389 5
= 14349 420
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 10366 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
= 6 329
imp 14360 89
= 5916 420
imp 14362 89
all 14363
imp 14364 89
+ 600 168
= 14366 329
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14365 14371
imp 14372 89
spec 14357 6 1716
imp 11212 89
= 1265 5
imp 14376 89
all 14377
imp 14378 89
imp 14375 14379
imp 5966 14380
spec 210 6 1716
spec 14381 329 14382
mp 7305 14383 1716
mp 14361 14384 1716
mp 14365 1716 14385
+ 616 6
= 14387 168
spec 14368 1 1716
+ 421 168
= 14390 1
s 629
+ 421 17
s 14393
= 14394 193
refl 14392
law 14396
subst 14395 629 17 1716 14397
addS 616 5
law 14399
subst 14391 14392 168 14398 14400
mp 14388 14389 14401
intro 14402
mp 14370 14386 14403
intro 14404
mp 14373 14374 14405
intro 14406
mp 14359 1716 14407
intro 14408
+ 600 0
= 14410 329
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 8184 14415
imp 14416 89
spec 14357 0 1716
spec 483 112 1716
mp 8184 1716 14419
* 329 193
+ 14421 0
= 14422 168
spec 14412 193 1716
* 420 6
+ 14425 0
= 14426 1
+ 616 329
+ 421 420
= 14429 1
+ 64 1
+ 64 168
= 14431 14432
= 1 420
subst 12864 6 329 1716 13095
refl 329
law 14436
subst 14434 329 6 14435 14437
+ 58 6
refl 14439
law 14440
subst 14433 6 329 14438 14441
subst 14430 14387 168 14401 14442
mulS 329 1
law 14444
add0 14421
law 14446
subst 14427 14421 14428 14445 14447
subst 14427 14428 168 14443 14448
mp 14423 14424 14449
intro 14450
mp 14414 14420 14451
intro 14452
mp 14417 14418 14453
intro 14454
mp 14359 1716 14455
intro 14456
mp 14361 14409 14457
intro 14458
dne 14459
mp 14359 1716 14460
intro 14461
gen 14462
mp 727 14348 14463
intro 14464
dne 14465
intro 14466
mp 628 1716 1716
intro 14468
intro 14469
mp 730 1716 14470
intro 14471
dne 14472
mp 628 14467 14473
mp 14342 1716 14474
intro 14475
gen 14476
mp 733 1716 14477
intro 14478
dne 14479
intro 14480
gen 14481
mp 14287 14331 14482
gen 14483
mp 736 14275 14484
intro 14485
= 5 51
= 17 51
= 563 5877
imp 14489 89
all 14490
imp 14491 89
+ 5882 127
= 112 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14492 14498
imp 14499 89
= 112 1
imp 5890 14501
imp 14500 14502
= 169 5839
imp 14504 89
all 14505
imp 14506 89
+ 5844 17
= 127 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14507 14513
imp 14514 89
= 7 5839
imp 14516 89
all 14517
imp 14518 89
+ 5844 5
= 127 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14519 14525
imp 14526 89
imp 14527 104
imp 14515 14528
all 14529
= 395 664
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 662 14535
imp 14536 89
= 395 676
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 675 14542
imp 14543 89
imp 14544 104
imp 14537 14545
all 14546
all 14547
all 14548
spec 689 5 1716
spec 14549 1 14550
spec 687 0 14551
spec 14530 17 14552
spec 14503 51 14553
mp 342 14554 1716
mp 232 14555 1716
intro 14556
mp 342 1716 1716
intro 14558
intro 14559
mp 710 1716 14560
intro 14561
dne 14562
mp 342 14557 14563
intro 14564
mp 709 1716 1716
intro 14566
intro 14567
mp 710 1716 14568
intro 14569
dne 14570
mp 709 14565 14571
intro 14572
mp 711 1716 1716
intro 14574
intro 14575
mp 713 1716 14576
intro 14577
dne 14578
mp 711 14573 14579
intro 14580
mp 713 1716 6519
intro 14582
dne 14583
mp 232 14581 14584
intro 14585
mp 714 14586 1716
mp 14488 1716 14587
intro 14588
gen 14589
mp 716 1716 14590
intro 14591
dne 14592
mp 14487 1716 14593
intro 14594
gen 14595
mp 719 1716 14596
intro 14597
dne 14598
intro 14599
gen 14600
gen 14601
mp 724 14486 14602
intro 14603
+ 1032 17
= 14605 252
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 662 14610
imp 14611 89
+ 8237 112
= 14613 395
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 8045 14618
imp 14619 89
= 7 7413
imp 14621 89
all 14622
imp 14623 89
+ 8237 5
= 14625 395
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 14624 14630
imp 14631 89
imp 14632 4347
imp 14620 14633
+ 8249 17
= 14635 309
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 7448 14640
imp 14641 89
= 7 7444
imp 14643 89
all 14644
imp 14645 89
+ 8249 5
= 14647 309
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
imp 14654 104
imp 14642 14655
all 14656
= 617 400
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 615 14662
imp 14663 89
= 629 400
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 628 14669
imp 14670 89
imp 14671 104
imp 14664 14672
all 14673
all 14674
spec 641 127 1716
spec 14675 237 14676
spec 14657 5 14677
spec 14634 1 14678
+ 7418 5
= 395 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14624 14685
imp 14686 89
imp 14687 14632
+ 8271 5
= 14689 309
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 1075 14694
imp 14695 89
imp 1084 14696
all 14697
= 400 244
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 242 14703
imp 14704 89
= 644 400
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 242 14710
imp 14711 89
imp 14705 14712
all 14713
all 14714
spec 655 127 1716
spec 14715 112 14716
spec 14698 17 14717
spec 14688 5 14718
mp 671 14719 1716
mp 14612 14679 14720
spec 14688 1 14718
mp 683 14722 1716
mp 14185 14721 14723
intro 14724
intro 14725
gen 14726
gen 14727
gen 14728
gen 14729
gen 14730
mp 690 14604 14731
intro 14732
mp 250 1716 14235
intro 14734
dne 14735
mp 242 1716 14736
spec 14607 1 1716
= 14248 1
subst 14739 244 127 7986 14255
mp 645 14738 14740
intro 14741
mp 14609 1716 14742
intro 14743
gen 14744
mp 247 7976 14745
intro 14746
dne 14747
mp 648 14737 14748
intro 14749
intro 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 656 14733 14755
intro 14756
imp 602 89
all 14758
= 598 14393
= 8617 4010
= 127 112
imp 14761 14762
= 3989 13
= 252 5
imp 14764 14765
all 14766
spec 46 112 1716
spec 14767 17 14768
spec 14763 421 14769
+ 11850 127
= 14771 1
= 395 1
+ 11389 112
+ 11850 112
= 14774 14775
imp 451 4347
imp 121 14777
spec 214 5 1716
spec 14778 1 14779
= 330 531
imp 14781 89
all 14782
imp 14783 89
= 563 748
imp 14785 89
all 14786
imp 14787 89
+ 532 112
= 14789 395
+ 11389 127
= 14791 395
imp 14792 204
imp 14790 14793
imp 14788 14794
= 1557 1767
imp 14796 89
all 14797
imp 14798 89
+ 1449 127
= 14800 309
* 748 1
+ 14802 252
= 14803 309
imp 14804 204
imp 14801 14805
imp 14799 14806
all 14807
= 1846 2190
imp 14809 89
all 14810
imp 14811 89
+ 1768 252
= 14813 400
* 1767 1
+ 14815 17
= 14816 400
imp 14817 204
imp 14814 14818
imp 14812 14819
all 14820
all 14821
= 563 2547
imp 14823 89
all 14824
imp 14825 89
+ 2191 112
= 14827 511
* 2190 1
+ 14829 17
= 14830 511
imp 14831 204
imp 14828 14832
imp 14826 14833
all 14834
all 14835
all 14836
= 598 1509
= 601 1509
imp 14839 204
imp 14838 14840
imp 597 14841
all 14842
all 14843
all 14844
all 14845
spec 610 252 1716
spec 14846 127 14847
spec 14837 17 14848
spec 14822 112 14849
spec 14808 1 14850
spec 14795 5 14851
mp 14784 14852 1716
mp 602 14853 1716
mp 599 14854 1716
mp 108 14780 14855
= 1557 748
imp 14857 89
all 14858
imp 14859 89
= 14771 395
= 14774 395
imp 14862 451
imp 14861 14863
imp 14860 14864
= 1846 1767
imp 14866 89
all 14867
imp 14868 89
+ 1449 252
= 14870 309
+ 14802 127
= 14872 309
imp 14873 204
imp 14871 14874
imp 14869 14875
all 14876
= 1928 2190
imp 14878 89
all 14879
imp 14880 89
+ 1768 395
= 14882 400
imp 14883 14818
imp 14881 14884
all 14885
all 14886
spec 14837 112 14848
spec 14887 17 14888
spec 14877 5 14889
spec 14865 1 14890
mp 597 14891 1716
mp 599 14892 1716
mp 602 14893 1716
mp 204 14856 14894
subst 3897 5 1 14895 3899
subst 3064 1 5 14896 3066
refl 14393
law 14898
subst 14776 5 1 14897 14899
= 1 14789
refl 601
law 14902
subst 14901 601 252 1716 14903
subst 14773 601 14393 14900 14904
subst 14772 252 14393 14905 1716
mp 14760 14770 14906
mp 4513 1716 14907
intro 14908
gen 14909
mp 14759 1716 14910
intro 14911
dne 14912
mp 37 1716 14913
intro 14914
gen 14915
mp 620 1716 14916
intro 14917
dne 14918
intro 14919
mp 633 1716 1716
intro 14921
intro 14922
mp 635 1716 14923
intro 14924
dne 14925
mp 633 14920 14926
intro 14927
mp 635 1716 14470
intro 14929
dne 14930
mp 628 14928 14931
intro 14932
mp 636 14933 1716
intro 14934
mp 621 1716 1716
intro 14936
intro 14937
mp 623 1716 14938
intro 14939
dne 14940
mp 621 14935 14941
intro 14942
mp 615 1716 1716
intro 14944
intro 14945
mp 623 1716 14946
intro 14947
dne 14948
mp 615 14943 14949
intro 14950
mp 624 14951 1716
intro 14952
intro 14953
gen 14954
gen 14955
gen 14956
gen 14957
mp 642 14757 14958
intro 14959
s 14771
+ 14961 1
= 14962 14771
imp 14963 89
all 14964
imp 14965 89
spec 181 598 1716
+ 14789 1
= 14968 14771
imp 14969 89
all 14970
imp 14971 89
= 14962 14789
imp 14973 89
all 14974
imp 14975 89
+ 14063 252
s 14977
+ 14978 1
+ 13593 127
= 14979 14980
imp 14981 89
all 14982
imp 14983 89
+ 14980 1
= 14985 5
imp 14986 89
all 14987
imp 14988 89
= 14979 5
imp 14990 89
all 14991
imp 14992 89
imp 14989 14993
imp 14984 14994
* 1767 127
+ 14996 395
s 14997
+ 14998 1
= 14999 17
imp 15000 89
all 15001
imp 15002 89
= 14999 5
imp 15004 89
all 15005
imp 15006 89
imp 108 15007
imp 15003 15008
all 15009
s 598
spec 125 15011 1716
spec 15010 601 15012
spec 14995 598 15013
+ 11850 531
+ 15015 1
= 15016 14789
imp 15017 89
all 15018
imp 15019 89
= 14962 15015
imp 15021 89
all 15022
imp 15023 89
+ 14063 748
= 14979 15025
imp 15026 89
all 15027
imp 15028 89
+ 15025 1
= 15030 5
imp 15031 89
all 15032
imp 15033 89
imp 15034 14993
imp 15029 15035
spec 15010 14429 15012
spec 15036 601 15037
+ 11850 420
+ 15039 1
= 15040 15015
imp 15041 89
all 15042
imp 15043 89
= 14962 15039
imp 15045 89
all 15046
imp 15047 89
+ 14063 531
= 14979 15049
imp 15050 89
all 15051
imp 15052 89
+ 15049 1
= 15054 5
imp 15055 89
all 15056
imp 15057 89
imp 15058 14993
imp 15053 15059
+ 421 329
spec 15010 15061 15012
spec 15060 14429 15062
= 15011 15061
= 14961 1
imp 15065 14993
spec 110 15011 1716
spec 15066 15061 15067
= 1 15039
addS 421 112
law 15070
refl 15061
law 15072
subst 15069 15061 15011 15071 15073
mp 15064 15068 15074
mp 15048 15063 15075
+ 11850 1
= 15077 11850
imp 15078 89
all 15079
imp 15080 89
+ 14063 1
= 15082 14063
imp 15083 89
all 15084
imp 15085 89
+ 14063 5
= 15054 15087
imp 15088 89
all 15089
imp 15090 89
imp 1871 15091
imp 15086 15092
+ 14996 1
= 15094 14996
imp 15095 89
all 15096
imp 15097 89
+ 14996 17
+ 15099 1
+ 14996 5
= 15100 15101
imp 15102 89
all 15103
imp 15104 89
imp 108 15105
imp 15098 15106
all 15107
+ 6380 1
= 15109 112
imp 15110 89
all 15111
imp 15112 89
+ 6380 17
+ 15114 1
= 15115 135
imp 15116 89
all 15117
imp 15118 89
imp 108 15119
imp 15113 15120
all 15121
all 15122
spec 144 421 1716
spec 15123 421 15124
spec 15108 329 15125
spec 15093 420 15126
spec 92 421 1716
mp 15081 15127 15128
mp 597 15129 1716
mp 15044 15076 15130
mp 15024 15038 15131
+ 532 1
= 15133 14789
imp 15134 89
all 15135
imp 15136 89
= 15016 532
imp 15138 89
all 15139
imp 15140 89
= 15030 13593
imp 15142 89
all 15143
imp 15144 89
= 13594 5
imp 15146 89
all 15147
imp 15148 89
imp 15149 15034
imp 15145 15150
+ 14996 1767
+ 15152 1
= 15153 17
imp 15154 89
all 15155
imp 15156 89
= 15153 5
imp 15158 89
all 15159
imp 15160 89
imp 108 15161
imp 15157 15162
all 15163
spec 125 14429 1716
spec 15164 600 15165
spec 15151 601 15166
* 531 168
+ 15168 1
= 15169 532
imp 15170 89
all 15171
imp 15172 89
= 15016 15168
imp 15174 89
all 15175
imp 15176 89
* 748 329
= 15030 15178
imp 15179 89
all 15180
imp 15181 89
+ 15178 1
= 15183 5
imp 15184 89
all 15185
imp 15186 89
imp 15187 15034
imp 15182 15188
spec 15164 14425 15165
spec 15189 600 15190
= 14429 14425
= 15015 1
imp 15193 15034
spec 110 14429 1716
spec 15194 14425 15195
= 1 15168
mulS 420 5
law 15198
refl 14425
law 15200
subst 15197 14425 14429 15199 15201
mp 15192 15196 15202
mp 15177 15191 15203
= 15183 1449
imp 15205 89
all 15206
imp 15207 89
imp 5966 15208
imp 14062 15209
= 1928 1767
imp 15211 89
all 15212
imp 15213 89
= 13603 1768
imp 15215 89
all 15216
imp 15217 89
imp 108 15218
imp 15214 15219
all 15220
= 2258 112
imp 15222 89
all 15223
imp 15224 89
* 2190 17
+ 15226 1
= 15227 148
imp 15228 89
all 15229
imp 15230 89
imp 108 15231
imp 15225 15232
all 15233
all 15234
spec 157 420 1716
spec 15235 420 15236
spec 15221 6 15237
spec 15210 1 15238
mp 14058 15239 14096
mp 186 15240 1716
mp 15173 15204 15241
mp 15141 15167 15242
= 601 601
spec 15135 17 1716
mp 15244 15245 14903
intro 15246
mp 15137 15243 15247
mp 15020 15132 15248
mp 14976 15014 15249
= 601 598
= 14789 1
imp 15252 14989
spec 110 601 1716
spec 15253 598 15254
= 1 14771
refl 598
law 15257
subst 15256 598 252 1716 15258
subst 15252 252 598 15259 1716
mp 15251 15255 15260
mp 14972 15250 15261
mp 14966 14967 15262
intro 15263
imp 204 89
spec 485 5 2102
mp 15265 15266 1716
mp 186 15264 15267
intro 15268
dne 15269
intro 15270
intro 15271
intro 15272
gen 15273
gen 15274
gen 15275
gen 15276
gen 15277
gen 15278
mp 611 14960 15279
intro 15280
imp 4753 1253
imp 1500 15282
spec 4954 112 4955
spec 15283 51 15284
mp 495 15285 1716
mp 503 15286 1716
mp 4948 4949 15287
intro 15288
dne 15289
intro 15290
mp 504 1716 15291
= 113 0
imp 15293 89
all 15294
imp 15295 89
imp 1117 308
imp 945 15297
spec 2371 17 2372
spec 15298 0 15299
mp 499 15300 1716
imp 14501 1117
spec 110 17 1716
spec 15302 0 15303
mp 505 15304 1716
mp 15296 15301 15305
mp 1302 4976 15306
intro 15307
dne 15308
intro 15309
mp 506 1716 15310
spec 574 1 1716
mp 456 7374 1716
intro 15313
mp 459 5591 15314
intro 15315
mp 462 15312 15316
intro 15317
intro 15318
intro 15319
mp 578 15311 15320
intro 15321
mp 581 15292 15322
intro 15323
intro 15324
intro 15325
intro 15326
intro 15327
intro 15328
gen 15329
gen 15330
gen 15331
gen 15332
mp 593 15281 15333
intro 15334
mp 186 1716 15267
intro 15336
dne 15337
intro 15338
gen 15339
gen 15340
mp 491 15335 15341
intro 15342
imp 3064 89
spec 209 5 10484
imp 912 451
spec 206 5 1716
spec 15346 1 15347
mp 200 15348 1716
mp 204 15345 15349
spec 12994 1 12995
subst 3064 1 5 1716 3066
mp 104 15351 15352
mp 108 1716 15353
intro 15354
mp 15344 15350 15355
intro 15356
gen 15357
gen 15358
mp 487 15343 15359
intro 15360
imp 97 483
spec 175 0 1716
spec 15362 1 15363
mp 97 15364 4771
gen 15365
mp 484 15361 15366
intro 15367
mp 470 1716 1716
intro 15369
intro 15370
mp 472 1716 15371
intro 15372
dne 15373
mp 467 1716 1716
intro 15375
intro 15376
mp 469 15374 15377
intro 15378
dne 15379
mp 383 15380 1716
mp 387 15381 1716
intro 15382
intro 15383
intro 15384
gen 15385
gen 15386
gen 15387
mp 479 15368 15388
intro 15389
imp 709 276
imp 15391 89
imp 15392 89
imp 232 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
= 7 5876
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 308 15406
imp 15407 89
imp 15408 89
imp 15401 15409
imp 15410 89
spec 366 51 1716
spec 287 5 1716
mp 15401 1716 15413
= 1 5876
refl 218
law 15416
subst 15415 218 5 10074 15417
subst 186 5 218 15418 1716
mp 15405 7260 15419
intro 15420
mp 15408 15414 15421
intro 15422
mp 15411 15412 15423
intro 15424
intro 15425
intro 15426
mp 370 4944 15427
intro 15428
mp 373 4943 15429
intro 15430
intro 15431
gen 15432
gen 15433
mp 379 15390 15434
intro 15435
= 51 225
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 223 15441
imp 15442 89
= 51 244
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 242 15448
imp 15449 89
s 452
+ 15451 1
= 15452 258
imp 15453 89
all 15454
imp 15455 89
+ 263 452
= 51 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
imp 15450 15464
imp 236 15465
all 15466
all 15467
imp 15443 89
imp 15468 15469
imp 15470 89
imp 15471 89
imp 15443 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
spec 285 51 1716
s 10778
= 217 15479
imp 15480 89
all 15481
imp 15482 89
* 1 15479
+ 15484 51
= 51 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15483 15490
imp 15491 89
* 168 51
s 15493
= 7 15494
imp 15495 89
all 15496
imp 15497 89
* 1 15494
+ 15499 5
= 51 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15498 15505
imp 15506 89
+ 13447 1
* 256 51
s 15509
= 15508 15510
imp 15511 89
all 15512
imp 15513 89
* 1 15510
+ 15515 355
= 51 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
imp 15507 15523
imp 236 15524
all 15525
all 15526
imp 15492 89
imp 15527 15528
imp 15529 89
imp 15530 89
imp 15492 15531
imp 15532 89
spec 15475 51 1716
+ 216 0
= 15535 15479
spec 15481 0 1716
= 15535 1
+ 51 51
= 1 15479
= 15479 1
= 1 15539
= 15539 1
+ 51 0
s 15544
= 15545 193
add0 51
law 15547
refl 15545
law 15549
subst 15546 15544 51 15548 15550
addS 51 0
law 15552
subst 15543 15545 216 15551 15553
refl 15539
law 15555
subst 15542 15539 216 15554 15556
= 15479 193
refl 15479
law 15559
subst 15558 10778 51 10793 15560
subst 15541 216 15539 15557 15561
subst 15540 15479 15539 15562 15560
+ 15539 0
add0 15539
law 15565
= 15535 11247
refl 15535
law 15568
subst 15567 216 15539 15557 15569
subst 15538 15564 15539 15566 15570
subst 15538 15539 15479 15563 15571
mp 15536 15537 15572
intro 15573
mp 15483 1716 15574
* 0 15479
+ 15576 51
= 51 15577
spec 15487 0 1716
= 1 15577
= 15577 1
+ 0 51
spec 3 51 1716
= 15577 11242
= 15576 1
* 0 15539
spec 49 15539 1716
= 15576 48
refl 15576
law 15589
subst 15588 15479 15539 15562 15590
subst 15585 15586 0 15587 15591
refl 15577
law 15593
subst 15584 15576 0 15592 15594
subst 15581 15582 51 15583 15595
subst 15580 15577 51 15596 15594
mp 15578 15579 15597
intro 15598
mp 15489 15575 15599
intro 15600
mp 15492 1716 15601
mp 15527 1716 7369
mp 15492 15603 15601
intro 15604
mp 15530 15602 15605
intro 15606
mp 15533 15534 15607
intro 15608
mp 15477 15478 15609
intro 15610
gen 15611
mp 288 15436 15612
intro 15613
spec 7356 1 7357
spec 10256 5 15615
spec 6203 1 6204
mp 108 15617 1716
mp 187 15618 1716
mp 186 15616 15619
mp 204 15620 1716
mp 7342 7343 15621
intro 15622
dne 15623
intro 15624
intro 15625
gen 15626
gen 15627
mp 215 15614 15628
intro 15629
spec 838 1 1716
+ 420 5
= 15632 1
= 1 133
refl 135
law 15635
subst 15634 135 17 1716 15636
subst 4517 17 135 15637 4525
= 15632 128
+ 51 4010
+ 112 193
+ 127 6
= 1 15642
= 15642 1
+ 127 8829
= 15645 1
+ 51 4063
= 15647 304
spec 9059 1 9060
refl 4042
law 15650
subst 15648 113 4010 15649 15651
+ 127 304
+ 51 128
= 15653 15654
spec 9071 51 9072
spec 15655 1 15656
subst 15646 4042 15640 15652 15657
= 15642 128
refl 15641
law 15660
subst 15659 193 304 11261 15661
subst 15644 4041 15640 15658 15662
subst 15643 15641 15640 15663 15661
+ 3983 1
+ 4039 5
= 15666 1
+ 4039 1
= 15668 15654
spec 10653 112 10654
spec 15669 1 15670
subst 15667 4042 15640 15652 15671
= 15632 13
refl 330
law 15674
subst 15673 329 3983 9661 15675
subst 15633 15665 15640 15672 15676
subst 15633 15640 15641 15664 15677
subst 15639 193 5 4858 15678
subst 15633 135 17 15638 15679
mp 1579 15631 15680
intro 15681
mp 840 1716 15682
intro 15683
gen 15684
mp 196 4816 15685
intro 15686
dne 15687
mp 1582 1716 15688
intro 15689
= 112 113
subst 15691 0 1 3067 3731
subst 14501 25 5 1716 15692
mp 37 1716 15693
intro 15694
dne 15695
mp 1582 1716 15696
intro 15697
mp 192 15690 15698
intro 15699
dne 15700
mp 1582 1716 15701
intro 15702
gen 15703
mp 107 1716 15704
intro 15705
dne 15706
intro 15707
intro 15708
gen 15709
gen 15710
mp 211 15630 15711
intro 15712
= 8 168
imp 15714 89
all 15715
imp 15716 89
imp 488 15717
all 15718
imp 206 15719
all 15720
imp 97 89
imp 15722 1306
all 15723
ind 206
mp 97 1716 4771
intro 15726
dne 15727
intro 15728
gen 15729
mp 15724 15725 15730
= 25 329
imp 15732 89
all 15733
imp 15734 89
spec 175 1 1716
spec 174 17 15736
imp 4885 562
spec 15738 1 1716
= 563 6
imp 15740 89
all 15741
imp 15742 89
imp 1117 15743
spec 175 17 1716
spec 15744 1 15745
mp 121 15746 1716
subst 1586 193 5 4858 15747
mp 1582 1716 15748
intro 15749
mp 912 15739 15750
mp 451 15737 15751
subst 5145 193 5 4858 15752
mp 15735 1716 15753
intro 15754
gen 15755
mp 196 4816 15756
intro 15757
dne 15758
mp 15717 1716 15759
intro 15760
spec 97 6 1716
subst 1263 0 1 3067 15762
mp 15717 1716 15763
intro 15764
mp 192 15761 15765
intro 15766
dne 15767
intro 15768
gen 15769
intro 15770
gen 15771
mp 15721 15731 15772
mp 207 15713 15773
intro 15774
= 193 0
imp 15776 89
= 6 193
imp 15778 89
all 15779
imp 15780 89
imp 15777 15781
imp 198 15782
all 15783
imp 297 89
= 0 193
imp 15786 89
all 15787
imp 15788 89
imp 15785 15789
ind 198
mp 297 1716 4774
intro 15792
dne 15793
intro 15794
mp 15790 15791 15795
= 193 193
spec 15779 1 1716
refl 193
law 15799
mp 15797 15798 15800
intro 15801
intro 15802
intro 15803
gen 15804
mp 15784 15796 15805
mp 199 15775 15806
intro 15807
mp 186 15616 1716
spec 110 1 1716
spec 109 5 15810
subst 3897 5 1 1716 3899
mp 3064 15811 15812
mp 204 15809 15813
mp 7342 7343 15814
intro 15815
intro 15816
gen 15817
gen 15818
mp 190 15808 15819
intro 15820
nz 1
law 15822
+ 5 193
= 15824 11217
+ 1 6
= 15826 11247
imp 15827 1254
+ 1 168
= 15829 13
= 168 5
imp 15830 15831
all 15832
spec 46 193 1716
spec 15833 0 15834
spec 15828 5 15835
+ 17 6
= 15837 1
= 1 3724
refl 11217
law 15840
subst 15839 11217 5 11221 15841
subst 11197 5 11217 15842 1716
+ 17 8829
= 15844 1
+ 17 304
= 15846 11206
spec 8913 51 8914
spec 15847 1 15848
subst 15845 10116 11194 11204 15849
= 15837 25
refl 15824
law 15852
subst 15851 193 304 11261 15853
subst 15838 10115 11194 15850 15854
subst 15838 11194 7 11236 15855
subst 15838 7 11217 15843 15856
mp 15825 15836 15857
mp 15776 15823 15858
mp 89 1716 15859
intro 15860
gen 15861
mp 179 1716 15862
intro 15863
dne 15864
intro 15865
gen 15866
mp 182 15821 15867
intro 15868
spec 13105 1 1716
+ 329 5
= 15871 193
= 1 135
refl 25
law 15874
subst 15873 25 5 1716 15875
subst 3897 5 25 15876 3899
= 15871 1
+ 51 42
s 25
s 135
= 1 15881
= 15881 1
+ 42 51
+ 5 112
+ 15885 51
= 15886 1
+ 1 3981
spec 10117 17 10119
+ 1 4009
+ 5 4014
= 15891 8
refl 15890
law 15893
subst 15892 4009 3981 4013 15894
+ 15885 1
= 15896 8911
spec 22 17 8613
spec 15897 51 15898
subst 15887 15890 15888 15895 15899
subst 15887 15888 15879 15889 15900
s 42
= 1 15886
+ 42 0
s 15904
+ 15885 0
s 15906
= 15907 193
add0 42
law 15909
refl 15905
law 15911
subst 15908 15904 42 15910 15912
addS 42 0
law 15914
subst 15887 15905 15902 15913 15915
refl 15884
law 15917
subst 15903 15884 15902 15916 15918
= 15881 193
spec 4011 1 4012
refl 15880
law 15922
subst 15920 25 42 15921 15923
subst 15883 15902 15884 15919 15924
subst 15883 15884 15879 15901 15925
subst 15882 15880 15879 15926 15923
+ 3983 5
= 15928 1
+ 51 135
= 15930 304
refl 11206
law 15932
subst 15931 25 42 15921 15933
= 15665 4042
spec 10653 17 10654
spec 15935 1 15936
subst 15929 11206 15879 15934 15937
= 15871 13
refl 169
law 15940
subst 15939 168 3981 4029 15941
subst 15878 11205 15879 15938 15942
subst 15878 15879 15880 15927 15943
subst 15872 25 5 15877 15944
mp 170 15870 15945
intro 15946
mp 13107 1716 15947
intro 15948
gen 15949
mp 107 1716 15950
intro 15951
dne 15952
intro 15953
gen 15954
gen 15955
mp 176 15869 15956
intro 15957
spec 130 1 1716
+ 113 5
= 15960 18
= 4064 113
= 4063 112
imp 15962 15963
= 6785 8
= 6784 5
imp 15965 15966
all 15967
spec 40 113 1716
spec 15968 17 15969
spec 15964 5 15970
+ 4063 17
= 15972 1
+ 1 15885
+ 133 5
= 1 15975
= 15975 1
+ 3976 5
= 15978 1
+ 5 4010
spec 32 112 8929
+ 17 4063
= 15982 25
refl 8911
law 15984
subst 15983 113 4010 15649 15985
+ 3976 1
+ 17 128
= 15987 15988
spec 8571 112 8572
spec 15989 1 15990
subst 15979 8911 15980 15986 15991
subst 15979 15980 15974 15981 15992
= 15975 13
spec 9059 5 9060
refl 159
law 15996
subst 15994 135 15885 15995 15997
subst 15977 15896 15974 15993 15998
subst 15976 159 15974 15999 15997
+ 4010 5
+ 5 127
+ 16002 17
= 16003 1
+ 1 135
+ 5 133
= 16006 8
refl 16005
law 16008
subst 16007 135 15885 15995 16009
+ 16002 1
= 16011 4045
spec 22 112 8613
spec 16012 5 16013
subst 16004 16005 15974 16010 16014
= 15972 42
refl 15960
law 16017
subst 16016 113 4010 15649 16018
subst 15973 16001 15974 16015 16019
subst 15973 15974 159 16000 16020
subst 15973 159 18 1716 16021
mp 15961 15971 16022
mp 114 15959 16023
intro 16024
mp 132 1716 16025
intro 16026
gen 16027
mp 162 1716 16028
intro 16029
dne 16030
intro 16031
gen 16032
gen 16033
gen 16034
mp 167 15958 16035
intro 16036
= 13517 146
imp 16038 89
all 16039
imp 16040 89
= 13529 1403
imp 16042 89
all 16043
imp 16044 89
+ 355 3089
+ 1403 16046
= 16047 146
spec 16043 16046 1716
+ 5711 64
+ 3823 16050
= 16051 798
= 1 8459
refl 1037
law 16054
subst 16053 1037 127 1716 16055
subst 7983 127 1037 16056 7985
* 8459 5
+ 5711 16058
+ 3823 16059
* 8459 1
= 16060 16061
= 1 4063
refl 113
law 16064
subst 16063 113 17 1716 16065
subst 4517 17 113 16066 4525
= 16060 1
+ 355 1219
+ 2489 16069
+ 64 16070
* 1037 113
* 8459 4063
= 1 16073
= 16073 1
+ 5 252
* 16076 4010
+ 17 395
* 16078 16002
= 16079 1
+ 64 355
+ 2489 1219
+ 16081 16082
+ 1307 5711
+ 691 5619
+ 16084 16085
= 16086 1
+ 355 16082
+ 64 16088
+ 5711 16085
+ 1307 16090
= 16091 9324
+ 5711 2465
+ 691 10638
= 16093 16094
spec 11669 2489 11670
spec 16095 1219 16096
refl 16089
law 16098
subst 16092 16088 16070 16097 16099
+ 16084 1
+ 1307 10638
= 16101 16102
spec 9434 355 9435
spec 16103 16082 16104
subst 16087 16089 16071 16100 16105
* 5 4010
* 252 4010
+ 16107 16108
* 17 16002
* 395 16002
+ 16110 16111
= 16112 1
+ 16081 16108
+ 16084 16111
= 16115 16101
= 16111 1
+ 3094 1403
+ 9136 3823
= 16119 1
+ 2489 1403
+ 691 3823
= 16122 2465
spec 9143 112 9144
refl 16121
law 16125
subst 16123 1403 1219 16124 16126
+ 1 3823
= 16119 16128
refl 16118
law 16130
subst 16129 3094 2489 9145 16131
subst 16120 16121 16082 16127 16132
* 395 8
+ 9136 9142
= 16134 16135
* 309 8
* 309 5
+ 16138 11813
= 16137 16139
all 16140
spec 74 252 1716
spec 16141 1 16142
spec 16136 112 16143
subst 16117 16118 16082 16133 16144
refl 16114
law 16146
subst 16116 16108 16082 16145 16147
+ 1 16111
= 16112 16149
= 16110 1
+ 59 355
+ 69 5711
= 16153 11506
refl 16152
law 16155
subst 16154 59 64 10698 16156
spec 8682 1 8683
spec 72 112 16158
subst 16151 16152 16081 16157 16159
refl 16109
law 16161
subst 16150 16107 16081 16160 16162
subst 16113 16114 16083 16148 16163
* 16078 1
+ 70 9142
= 16165 16166
* 135 1
+ 882 59
= 16168 16169
all 16170
spec 80 5 1716
spec 16171 252 16172
spec 16167 4010 16173
subst 16080 16109 16083 16164 16174
subst 16080 16083 16071 16106 16175
* 16076 113
* 16078 4063
= 16178 16165
refl 16177
law 16180
subst 16179 113 4010 15649 16181
* 1 4063
= 16073 16183
spec 8774 5 8775
refl 16072
law 16186
subst 16184 1037 16076 16185 16187
subst 16075 16177 16077 16182 16188
subst 16075 16077 16071 16176 16189
subst 16074 16072 16071 16190 16187
+ 2489 355
+ 64 16192
+ 1219 16193
+ 691 5711
+ 1307 16195
+ 5619 16196
= 16197 1
+ 1219 16192
+ 64 16199
+ 5619 16195
+ 1307 16201
= 16202 9324
= 16201 1
+ 1219 355
+ 2489 16205
+ 5619 5711
+ 691 16207
= 16208 2465
+ 5619 1
+ 1 5619
= 16210 16211
spec 15 1219 1716
spec 16212 355 16213
refl 16206
law 16215
subst 16209 16205 16069 16214 16216
+ 5619 2465
+ 691 16210
= 16218 16219
+ 5646 8
+ 5646 1
+ 5 16222
= 16221 16223
all 16224
spec 34 1219 1716
spec 16225 2489 16226
spec 16220 355 16227
subst 16204 16206 16070 16217 16228
refl 16200
law 16230
subst 16203 16199 16070 16229 16231
+ 5619 9324
+ 1307 16210
= 16233 16234
spec 16225 64 16226
spec 16235 16192 16236
subst 16198 16200 16071 16232 16237
* 1037 1
+ 355 16239
+ 1219 16240
+ 5619 16059
= 16242 16210
= 16059 1
+ 64 2489
+ 355 16245
+ 1307 691
+ 5711 16247
= 16248 1
+ 355 2489
+ 64 16250
+ 5711 691
+ 1307 16252
= 16253 9324
spec 11507 2489 11508
refl 16251
law 16256
subst 16254 16250 16192 16255 16257
+ 5711 9324
= 16259 16102
spec 11669 64 11670
spec 16260 2489 16261
subst 16249 16251 16193 16258 16262
= 16059 10638
= 16058 1
* 16076 1
* 16078 5
= 16267 1
+ 59 3094
+ 69 9136
= 16270 1
+ 64 3094
+ 1307 9136
= 16273 9324
refl 16272
law 16275
subst 16274 3094 2489 9145 16276
= 16270 9149
refl 16269
law 16279
subst 16278 59 64 10698 16280
subst 16271 16272 16245 16277 16281
spec 16167 1 16173
subst 16268 16269 16245 16282 16283
= 16058 64
refl 16239
law 16286
subst 16285 1037 16076 16185 16287
subst 16265 16266 16245 16284 16288
refl 16240
law 16290
subst 16264 16239 16245 16289 16291
subst 16244 16246 16193 16263 16292
refl 16241
law 16294
subst 16243 16240 16193 16293 16295
+ 1 16059
= 16060 16297
+ 1403 16240
refl 16299
law 16300
subst 16298 1403 1219 16124 16301
subst 16068 16241 16194 16296 16302
subst 16068 16194 16071 16238 16303
subst 16068 16071 16072 16191 16304
subst 16062 113 17 16067 16305
subst 16052 1037 127 16057 16306
mp 16048 16049 16307
intro 16308
mp 16045 1716 16309
intro 16310
gen 16311
mp 116 1716 16312
intro 16313
dne 16314
mp 16041 1716 16315
intro 16316
gen 16317
mp 131 1716 16318
intro 16319
dne 16320
intro 16321
intro 16322
gen 16323
gen 16324
gen 16325
gen 16326
mp 158 16037 16327
intro 16328
+ 3973 1
= 16330 133
imp 16331 89
all 16332
imp 16333 89
+ 1406 1
= 16335 3973
imp 16336 89
all 16337
imp 16338 89
+ 3973 8
= 16340 133
spec 16337 8 1716
+ 1406 18
= 16343 4010
+ 8459 1
= 16343 16345
= 16343 1
+ 5 4036
+ 1 16348
+ 1037 113
+ 8459 4063
= 1 16351
= 16351 1
+ 16076 4010
+ 16078 16002
= 16355 1
+ 1 4036
+ 5 16357
spec 32 4036 8929
+ 252 4010
+ 5 16360
+ 395 16002
+ 17 16362
= 16363 25
= 16362 1
+ 1 3973
+ 5 1406
= 16367 8
spec 8774 112 8775
refl 16366
law 16370
subst 16368 3973 4036 16369 16371
+ 309 8
+ 5 1803
= 16373 16374
all 16375
spec 34 252 1716
spec 16376 1 16377
spec 4001 112 16378
subst 16365 16366 16357 16372 16379
refl 16361
law 16381
subst 16364 16360 16357 16380 16382
+ 16078 1
+ 17 1651
= 16384 16385
spec 8571 252 8572
spec 16386 4010 16387
subst 16356 16361 16358 16383 16388
subst 16356 16358 16349 16359 16389
+ 16076 113
+ 16078 4063
= 16392 16384
refl 16391
law 16394
subst 16393 113 4010 15649 16395
+ 1 4063
= 16351 16397
refl 16350
law 16399
subst 16398 1037 16076 16185 16400
subst 16353 16391 16354 16396 16401
subst 16353 16354 16349 16390 16402
subst 16352 16350 16349 16403 16400
+ 4036 13
+ 127 395
+ 16406 8623
= 16407 1
+ 1 16076
+ 112 16409
+ 5 16078
+ 127 16411
= 16412 1
+ 112 16076
+ 1 16414
+ 127 16078
+ 5 16416
= 16417 8
+ 127 25
= 16419 15988
spec 9071 5 9072
spec 16420 252 16421
refl 16415
law 16423
subst 16418 16414 16348 16422 16424
spec 4046 16076 9079
subst 16413 16415 16349 16425 16426
+ 252 13
+ 112 16428
+ 395 8623
+ 127 16430
= 16431 128
= 16430 1
+ 1 1037
+ 5 8459
= 16435 8
refl 16434
law 16437
subst 16436 1037 16076 16185 16438
spec 4001 5 16378
subst 16433 16434 16409 16439 16440
refl 16429
law 16442
subst 16432 16428 16409 16441 16443
+ 16406 1
+ 127 1651
= 16445 16446
+ 1037 1
= 16448 9068
all 16449
spec 23 112 1716
spec 16450 252 16451
spec 16447 13 16452
subst 16408 16429 16410 16444 16453
subst 16408 16410 16349 16427 16454
+ 4036 8
+ 16406 18
= 16457 16445
refl 16456
law 16459
subst 16458 8 13 8871 16460
+ 1 18
= 16343 16462
refl 16340
law 16464
subst 16463 3973 4036 16369 16465
subst 16347 16456 16405 16461 16466
subst 16347 16405 16349 16455 16467
subst 16347 16349 16350 16404 16468
subst 16346 113 17 16067 16469
subst 16344 1037 127 16057 16470
mp 16341 16342 16471
intro 16472
mp 16339 1716 16473
intro 16474
gen 16475
mp 116 1716 16476
intro 16477
dne 16478
mp 16334 1716 16479
intro 16480
gen 16481
mp 131 1716 16482
intro 16483
dne 16484
intro 16485
intro 16486
gen 16487
gen 16488
gen 16489
gen 16490
mp 145 16329 16491
intro 16492
= 4044 17
spec 13017 8 1716
+ 252 18
= 16496 1
= 16496 13
= 1 6784
subst 16499 4063 112 1716 6918
refl 112
law 16501
subst 10444 112 4063 16500 16502
+ 1 16002
+ 6784 5
= 1 16505
= 16505 1
+ 7094 5
= 16508 1
+ 5 8617
spec 32 127 8929
+ 17 1037
= 16512 25
spec 3990 1 3991
refl 4045
law 16515
subst 16513 128 8617 16514 16516
+ 7094 1
+ 17 1501
= 16518 16519
spec 8571 127 8572
spec 16520 1 16521
subst 16509 4045 16510 16517 16522
subst 16509 16510 16504 16511 16523
= 16505 13
spec 3990 5 3991
refl 4064
law 16527
subst 16525 4063 16002 16526 16528
subst 16507 16011 16504 16524 16529
subst 16506 4064 16504 16530 16528
+ 127 13
+ 252 8623
= 16533 1
+ 5 6784
= 16535 8
refl 16397
law 16537
subst 16536 4063 16002 16526 16538
spec 4002 1 4003
spec 9070 5 16540
subst 16534 16397 16504 16539 16541
= 16496 1501
refl 4044
law 16544
subst 16543 8 13 8871 16545
subst 16497 16532 16504 16542 16546
subst 16497 16504 4064 16531 16547
subst 16498 4063 112 16503 16548
subst 16497 113 17 16067 16549
mp 16494 16495 16550
intro 16551
mp 13019 1716 16552
intro 16553
gen 16554
mp 116 1716 16555
intro 16556
dne 16557
mp 8127 1716 16558
intro 16559
gen 16560
mp 116 1716 16561
intro 16562
dne 16563
intro 16564
intro 16565
gen 16566
gen 16567
gen 16568
mp 126 16493 16569
intro 16570
= 11217 1
spec 106 0 1716
= 3724 1
subst 16574 5 1 1716 11221
mp 16572 16573 16575
intro 16576
intro 16577
gen 16578
gen 16579
mp 111 16571 16580
intro 16581
= 11242 193
spec 100 51 1716
= 1 6
subst 16585 193 304 11261 15800
subst 11246 304 193 16586 11244
mp 16583 16584 16587
intro 16588
gen 16589
mp 103 16582 16590
intro 16591
spec 95 1 1716
spec 3 1 1716
mp 3 16593 16594
intro 16595
gen 16596
mp 98 16592 16597
intro 16598
= 11247 1
spec 90 0 1716
mp 16600 16601 11251
intro 16602
gen 16603
mp 93 16599 16604
intro 16605
* 69 193
* 5 193
* 17 16608
= 16607 16609
imp 84 16610
all 16611
* 59 0
* 1 0
* 5 16614
= 16613 16615
ind 84
* 69 0
= 16618 1
* 5 0
= 4788 70
= 1 16620
mul0 1
law 16623
refl 16614
law 16625
subst 16622 16614 0 16624 16626
refl 16620
law 16628
subst 16621 0 16614 16627 16629
= 1 4788
mul0 5
law 16632
subst 16631 16620 0 16633 16629
subst 3053 16620 16615 16630 16634
mul0 59
law 16636
subst 16619 0 16615 16635 16637
mp 16616 16617 16638
* 934 6
= 16640 1
+ 82 69
* 934 5
+ 16643 934
= 16644 1
+ 83 69
+ 11921 934
= 16647 1
+ 59 5
* 17 16649
+ 69 17
* 112 16651
= 16652 882
* 17 6
= 1 16654
mulS 5 1
law 16656
refl 16608
law 16658
subst 16655 16608 16649 16657 16659
refl 16650
law 16661
subst 16653 16649 16608 16660 16662
= 1 16652
+ 69 1
* 112 16665
+ 11921 882
= 16666 16667
spec 9500 59 9501
spec 16668 5 16669
subst 16664 16650 16646 16670 16662
subst 16648 16650 16609 16663 16671
= 16644 11003
refl 16642
law 16674
subst 16673 82 83 1716 16675
subst 16645 16646 16609 16672 16676
mulS 69 1
law 16678
subst 16641 16642 16609 16677 16679
intro 16680
gen 16681
mp 16612 16639 16682
gen 16683
gen 16684
mp 87 16606 16685
intro 16686
+ 112 17
* 16688 5
= 16689 1
* 1 18
* 5 16688
= 16692 1
+ 4650 64
+ 355 1307
= 16695 1
+ 70 64
+ 148 1307
= 16698 4727
spec 66 1 1716
spec 65 5 16700
refl 16697
law 16702
subst 16699 64 59 16701 16703
+ 1 1307
= 16695 16705
spec 65 17 16700
refl 16694
law 16708
subst 16706 4650 70 16707 16709
subst 16696 16697 77 16704 16710
* 5 113
+ 355 59
= 16712 16713
spec 73 17 8718
spec 16714 5 16715
subst 16693 16694 77 16711 16716
* 16688 1
* 1 16688
= 16718 16719
spec 66 18 1716
spec 16720 1 16721
subst 16690 16691 77 16717 16722
gen 16723
gen 16724
gen 16725
mp 81 16687 16726
intro 16727
* 17 15824
* 17 193
+ 69 16730
= 16729 16731
imp 72 16732
all 16733
* 5 11247
+ 59 16620
= 16735 16736
ind 72
* 17 11217
= 16739 1
= 69 1
+ 59 0
+ 69 0
= 16743 16665
refl 16742
law 16745
subst 16744 0 16620 16634 16746
= 1 16743
add0 59
law 16749
subst 16748 16742 59 16750 16746
subst 16741 16742 16736 16747 16751
= 16739 70
refl 16735
law 16754
subst 16753 11247 1 11251 16755
subst 16740 59 16736 16752 16756
mp 16737 16738 16757
* 112 15837
= 16759 1
* 17 9
s 18
* 112 16762
= 16763 1
+ 68 17
* 112 18
+ 16766 112
= 16767 1
+ 71 17
+ 934 148
+ 16770 112
= 16771 1
+ 70 17
+ 69 16773
+ 148 112
+ 934 16775
+ 934 1
= 16776 16777
* 112 6
= 1 16779
mulS 17 1
law 16781
refl 16730
law 16783
subst 16780 16730 16773 16782 16784
refl 16774
law 16786
subst 16778 16773 16730 16785 16787
+ 16770 1
+ 934 4727
= 16789 16790
+ 3599 5
+ 16792 1
+ 3599 8
= 16793 16794
all 16795
spec 23 69 1716
spec 16796 70 16797
spec 16791 17 16798
subst 16772 16774 16731 16788 16799
= 16767 4010
refl 16765
law 16802
subst 16801 68 71 1716 16803
subst 16768 16769 16731 16800 16804
mulS 17 8
law 16806
subst 16764 16765 16731 16805 16807
= 16759 882
addS 5 1
law 16810
refl 16729
law 16812
subst 16809 15824 9 16811 16813
subst 16760 16761 16731 16808 16814
intro 16815
gen 16816
mp 16734 16758 16817
gen 16818
gen 16819
mp 75 16728 16820
intro 16821
= 16608 14172
imp 65 16823
all 16824
= 16614 48
ind 65
= 16620 1
* 0 5
= 1 16829
spec 49 1 1716
refl 48
law 16832
subst 16830 48 0 16831 16833
subst 16828 0 48 16834 16624
mp 16826 16827 16835
= 16654 1
= 16651 1
+ 64 5
* 6 17
= 1 16840
spec 62 1 1716
spec 61 5 16842
refl 14172
law 16844
subst 16841 14172 16839 16843 16845
= 16651 42
refl 16649
law 16848
subst 16847 59 64 1716 16849
subst 16838 16839 14172 16846 16850
subst 16837 16649 14172 16851 16657
intro 16852
gen 16853
mp 16825 16836 16854
gen 16855
mp 67 16822 16856
intro 16857
* 6 193
+ 16608 193
= 16859 16860
imp 61 16861
all 16862
+ 16614 0
= 14313 16864
ind 61
= 14317 1
+ 16620 0
= 1 16868
add0 16614
law 16870
refl 16864
law 16872
subst 16869 16864 16614 16871 16873
subst 3053 16614 16864 16874 16627
subst 16867 0 16864 16875 14321
mp 16865 16866 16876
* 168 6
= 16878 1
+ 11471 168
= 16880 1
+ 60 6
+ 69 5
+ 16883 168
= 16884 1
+ 60 5
s 16886
+ 16883 17
s 16888
= 16889 1
+ 16649 1
s 16891
+ 16651 5
s 16893
= 16894 1
+ 16649 193
+ 16651 6
= 16897 15826
refl 16896
law 16899
subst 16898 16649 16608 16660 16900
= 1 16897
addS 16649 1
law 16903
subst 16902 16896 16892 16904 16900
subst 16895 16896 16860 16901 16905
= 16889 193
+ 16883 1
+ 16665 5
= 16908 16909
+ 1020 1
+ 16777 5
= 16911 16912
all 16913
spec 29 59 1716
spec 16914 1 16915
spec 16910 5 16916
refl 16887
law 16918
subst 16907 16886 16891 16917 16919
subst 16890 16892 16860 16906 16920
addS 60 5
law 16922
subst 16885 16887 16860 16921 16923
= 16880 15829
subst 16925 58 60 1716 14441
subst 16881 16882 16860 16924 16926
mulS 6 1
law 16928
subst 16879 14439 16860 16927 16929
intro 16930
gen 16931
mp 16863 16877 16932
gen 16933
mp 63 16858 16934
intro 16935
* 51 193
= 16937 193
imp 56 16938
all 16939
* 51 0
= 16941 0
ind 56
mul0 51
law 16944
mp 16942 16943 16945
* 51 6
= 16947 1
+ 55 51
+ 218 51
= 16950 1
+ 55 0
s 16952
+ 218 0
s 16954
= 16955 1
subst 13287 55 1 1716 13289
= 16955 193
add0 55
law 16959
refl 16953
law 16961
subst 16958 16952 55 16960 16962
subst 16956 13280 193 16957 16963
addS 55 0
law 16965
subst 16951 16953 193 16964 16966
mulS 51 1
law 16968
subst 16948 16949 193 16967 16969
intro 16970
gen 16971
mp 16940 16946 16972
mp 57 16936 16973
intro 16974
= 8665 1
+ 16614 1
+ 16620 5
= 16978 1
= 16978 13
refl 16977
law 16981
subst 16980 16614 0 16624 16982
subst 16979 2 1 16594 16983
mulS 1 0
law 16985
subst 16976 16977 1 16984 16986
gen 16987
mp 54 16975 16988
intro 16989
* 0 193
= 16991 0
imp 49 16992
all 16993
* 0 0
= 16995 0
ind 49
mul0 0
law 16998
mp 16996 16997 16999
* 0 6
= 17001 1
+ 48 0
+ 16829 0
= 17004 1
add0 48
law 17006
subst 17005 48 0 1716 17007
mulS 0 1
law 17009
subst 17002 17003 0 17008 17010
intro 17011
gen 17012
mp 16994 17000 17013
mp 50 16990 17014
intro 17015
= 113 25
imp 17017 4513
= 128 8
= 127 5
imp 17019 17020
all 17021
spec 40 17 1716
spec 17022 5 17023
spec 17018 1 17024
= 135 1
= 15885 1
spec 14 5 11243
subst 17027 13 8 17028 1716
subst 17026 42 8 17029 15921
mp 36 17025 17030
intro 17031
gen 17032
gen 17033
gen 17034
mp 47 17016 17035
intro 17036
+ 17 193
= 17038 15824
imp 17039 37
imp 38 17040
all 17041
= 11217 11247
imp 17043 104
ind 38
subst 16574 11247 1 11251 1716
subst 4347 11217 1 17046 15842
intro 17047
mp 17044 17045 17048
= 15880 9
inj 25 8
law 17051
+ 112 6
= 17053 1
subst 17054 15824 9 16811 1716
= 1 17053
addS 17 1
law 17057
refl 17038
law 17059
subst 17056 17038 15880 17058 17060
subst 15883 17038 9 17055 17061
mp 17050 17052 17062
mp 36 1716 17063
intro 17064
intro 17065
gen 17066
mp 17042 17049 17067
gen 17068
gen 17069
mp 41 17037 17070
intro 17071
+ 112 18
= 17073 1
+ 16688 5
= 17075 1
+ 8623 1
+ 17 112
+ 17078 1
= 17079 9351
spec 8571 17 8572
spec 17080 1 17081
= 17075 13
spec 4011 5 4012
refl 19
law 17085
subst 17083 18 8623 17084 17086
subst 17076 17077 31 17082 17087
= 1 17075
+ 16688 1
= 17090 9350
spec 4066 5 4067
spec 17091 1 17092
subst 17089 19 20 17093 17086
subst 17074 19 31 17088 17094
gen 17095
gen 17096
gen 17097
mp 35 17072 17098
intro 17099
+ 17 13
+ 135 17
= 1 17102
spec 4066 1 4067
spec 8570 5 17104
refl 26
law 17106
subst 17103 26 17101 17105 17107
= 17073 113
refl 20
law 17110
subst 17109 8 13 8871 17111
subst 17074 17101 26 17108 17112
subst 17076 20 26 17113 17093
gen 17114
gen 17115
gen 17116
mp 30 17100 17117
intro 17118
+ 18 193
+ 17 15824
= 17120 17121
imp 21 17122
all 17123
+ 8 0
+ 5 11247
= 17125 17126
ind 21
+ 18 0
= 17129 1
= 18 25
= 1 11217
refl 11247
law 17133
subst 17132 11247 1 11251 17134
refl 8
law 17136
subst 17131 1 11247 17135 17137
add0 8
law 17139
subst 17130 8 17126 17138 17140
mp 17127 17128 17141
+ 16688 6
= 17143 1
s 19
s 17075
= 17146 1
s 20
s 17073
= 17149 1
+ 17 9
+ 112 16762
= 17152 113
= 1 15837
subst 17154 15824 9 16811 15853
refl 17151
law 17156
subst 17153 9 15824 17155 17157
= 1 17152
addS 17 8
law 17160
subst 17159 17151 17148 17161 17157
subst 17150 17151 17121 17158 17162
= 17146 193
refl 17145
law 17165
subst 17164 19 20 1716 17166
subst 17147 17148 17121 17163 17167
addS 18 1
law 17169
subst 17144 17145 17121 17168 17170
intro 17171
gen 17172
mp 17124 17142 17173
gen 17174
gen 17175
mp 24 17119 17176
intro 17177
= 15824 11189
imp 14 17179
all 17180
= 11247 2
ind 14
+ 0 5
= 1 17184
refl 2
law 17186
subst 17185 2 1 16594 17187
subst 16572 1 2 17188 11251
mp 17182 17183 17189
= 16762 1
s 13
= 1 11192
spec 11 1 1716
spec 10 5 17194
subst 17193 11189 17192 17195 11263
= 16762 193
refl 9
law 17198
subst 17197 8 13 1716 17199
subst 17191 17192 11189 17196 17200
subst 15838 9 11189 17201 16811
intro 17202
gen 17203
mp 17181 17190 17204
gen 17205
mp 16 17178 17206
intro 17207
+ 6 193
s 15824
= 17209 17210
imp 10 17211
all 17212
+ 193 0
= 17214 11248
ind 10
+ 6 0
= 17217 1
subst 15778 1 11247 17135 15800
add0 193
law 17220
subst 17218 193 11248 17219 17221
mp 17215 17216 17222
+ 168 6
= 17224 1
s 7
s 11195
= 17227 1
s 9
s 16762
= 17230 193
refl 17229
law 17232
subst 17231 9 15824 17155 17233
= 17227 193
refl 17226
law 17236
subst 17235 7 9 1716 17237
subst 17228 17229 17210 17234 17238
addS 6 1
law 17240
subst 17225 17226 17210 17239 17241
intro 17242
gen 17243
mp 17213 17223 17244
gen 17245
mp 12 17208 17246
intro 17247
+ 0 193
= 17249 193
imp 3 17250
all 17251
+ 0 0
= 17253 0
ind 3
add0 0
law 17256
mp 17254 17255 17257
+ 0 6
= 17259 1
s 2
s 17184
= 17262 193
refl 17261
law 17264
subst 17263 2 1 1716 17265
addS 0 1
law 17267
subst 17260 17261 193 17266 17268
intro 17269
gen 17270
mp 17252 17258 17271
mp 4 17248 17272"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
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
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
