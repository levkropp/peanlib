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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
* 4 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
v n4
* 12 12
+ 13 2
v n6
= 14 15
imp 16 7
all 17
imp 18 7
s 15
+ 20 2
s 12
* 22 22
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 19 28
imp 29 7
v n5
+ 31 2
= 32 12
imp 33 7
all 34
imp 35 7
+ 12 0
v n3
= 37 38
imp 36 39
+ 12 2
= 41 31
imp 42 7
all 43
imp 44 7
z
= 0 46
imp 45 47
imp 48 7
imp 40 49
imp 50 7
* 0 0
+ 52 2
= 53 15
imp 54 7
all 55
imp 56 7
* 1 1
= 21 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 57 63
imp 64 7
s 46
s 66
+ 0 67
= 32 68
imp 69 7
all 70
imp 71 7
+ 4 67
= 41 73
imp 72 74
+ 68 2
= 76 31
imp 77 7
all 78
imp 79 7
= 2 46
imp 80 81
imp 82 7
imp 75 83
imp 84 7
s 38
+ 86 2
= 87 4
imp 88 7
all 89
imp 90 7
imp 85 91
imp 65 92
imp 51 93
imp 30 94
all 95
all 96
all 97
all 98
imp 11 99
all 100
all 101"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 2 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 5 1
= 25 5
imp 82 76
all 83
imp 84 76
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 76
all 92
imp 93 76
= 90 5
imp 95 76
all 96
imp 97 76
imp 85 98
imp 94 99
all 100
all 101
all 102
v n4
+ 104 1
= 105 89
imp 106 76
all 107
imp 108 76
* 104 17
+ 110 1
* 89 5
= 111 112
imp 113 76
all 114
imp 115 76
imp 85 116
imp 109 117
all 118
all 119
all 120
all 121
+ 89 5
+ 123 1
= 124 18
imp 125 76
all 126
imp 127 76
imp 128 94
all 129
all 130
all 131
s 17
+ 133 1
= 134 6
imp 135 76
all 136
imp 137 76
imp 85 138
all 139
all 140
= 7 5
imp 142 76
all 143
imp 144 76
imp 145 76
all 146
= 1 0
imp 148 76
s 1
= 5 150
imp 151 76
all 152
imp 153 76
imp 149 154
all 155
imp 85 76
= 8 17
imp 158 76
all 159
imp 160 76
imp 157 161
all 162
all 163
imp 81 76
= 134 5
imp 166 76
all 167
imp 168 76
imp 165 169
imp 85 170
all 171
all 172
imp 161 81
imp 85 174
all 175
all 176
s 123
+ 178 1
= 179 18
imp 180 76
all 181
imp 182 76
s 89
+ 184 1
= 185 17
imp 186 76
all 187
imp 188 76
imp 183 189
all 190
all 191
all 192
= 7 17
imp 194 76
all 195
imp 196 76
imp 157 197
all 198
all 199
imp 169 76
imp 201 161
all 202
all 203
* 17 17
+ 205 1
= 206 89
imp 207 76
all 208
imp 209 76
* 5 5
+ 211 1
= 212 89
imp 213 76
all 214
imp 215 76
* 6 6
= 185 217
imp 218 76
all 219
imp 220 76
imp 221 76
imp 216 222
imp 223 76
imp 224 85
imp 210 225
all 226
all 227
all 228
* 133 133
= 185 230
imp 231 76
all 232
imp 233 76
imp 234 76
imp 210 235
imp 236 76
imp 224 81
imp 237 238
all 239
all 240
all 241
v n5
+ 89 243
s 244
+ 245 1
+ 5 243
= 246 247
imp 248 76
all 249
imp 250 76
+ 104 5
s 252
+ 253 1
= 254 18
imp 255 76
all 256
imp 257 76
s 104
+ 259 1
= 260 17
imp 261 76
all 262
imp 263 76
imp 258 264
+ 243 5
s 266
+ 267 1
= 268 18
imp 269 76
all 270
imp 271 76
s 243
+ 273 1
= 274 17
imp 275 76
all 276
imp 277 76
imp 272 278
all 279
hyp
spec 192 17 281
spec 280 1 282
spec 265 104 283
= 260 247
imp 285 76
all 286
imp 287 76
= 246 259
imp 289 76
all 290
imp 291 76
v n6
+ 104 293
s 294
+ 295 1
= 296 273
imp 297 76
all 298
imp 299 76
= 274 5
imp 301 76
all 302
imp 303 76
= 296 5
imp 305 76
all 306
imp 307 76
imp 304 308
imp 300 309
+ 1 104
v n7
+ 243 312
s 313
+ 314 1
= 315 17
imp 316 76
all 317
imp 318 76
= 315 5
imp 320 76
all 321
imp 322 76
imp 85 323
imp 319 324
all 325
+ 17 104
s 327
spec 102 328 281
spec 326 184 329
spec 310 311 330
= 328 184
= 245 1
imp 333 308
spec 87 328 281
spec 334 184 335
= 245 150
= 244 1
+ 104 17
+ 243 1
= 340 104
imp 341 76
all 342
imp 343 76
= 339 89
imp 344 345
= 105 243
imp 347 76
all 348
imp 349 76
= 17 0
imp 350 351
imp 352 76
imp 346 353
mp 346 281 281
intro 355
intro 356
mp 354 281 357
intro 358
dne 359
* 104 104
+ 361 1
= 362 293
imp 363 76
all 364
imp 365 76
s 293
+ 367 1
* 259 259
= 368 369
imp 370 76
all 371
imp 372 76
imp 373 76
imp 366 374
imp 375 76
* 243 243
+ 377 1
= 378 293
imp 379 76
all 380
imp 381 76
* 293 293
+ 383 1
= 384 312
imp 385 76
all 386
imp 387 76
= 212 312
imp 389 76
all 390
imp 391 76
s 312
+ 393 1
= 394 217
imp 395 76
all 396
imp 397 76
imp 398 76
imp 392 399
imp 400 76
+ 293 1
= 402 5
imp 403 76
all 404
imp 405 76
imp 401 406
imp 388 407
v n8
= 206 409
imp 410 76
all 411
imp 412 76
= 212 409
imp 414 76
all 415
imp 416 76
s 409
+ 418 1
= 419 217
imp 420 76
all 421
imp 422 76
imp 423 76
imp 417 424
imp 425 76
imp 426 85
imp 413 427
all 428
spec 228 243 281
spec 429 104 430
spec 408 89 431
= 368 377
imp 433 76
all 434
imp 435 76
imp 436 76
= 394 5
imp 438 76
all 439
imp 440 76
imp 441 76
= 8 312
imp 443 76
all 444
imp 445 76
imp 442 446
spec 203 243 281
spec 447 361 448
mp 437 449 281
mp 382 432 450
mp 376 451 281
mp 344 360 452
+ 243 89
= 1 454
+ 1 243
= 340 456
spec 15 104 281
spec 457 17 458
refl 339
law 460
subst 455 339 327 459 461
subst 338 339 89 453 462
refl 328
law 464
subst 337 327 89 463 465
mp 332 336 466
mp 292 331 467
s 0
s 469
+ 17 470
+ 471 1
= 472 247
imp 473 76
all 474
imp 475 76
= 260 471
imp 477 76
all 478
imp 479 76
+ 89 470
= 274 481
imp 482 76
all 483
imp 484 76
+ 481 1
= 486 5
imp 487 76
all 488
imp 489 76
imp 490 304
imp 485 491
= 368 17
imp 493 76
all 494
imp 495 76
= 368 5
imp 497 76
all 498
imp 499 76
imp 85 500
imp 496 501
all 502
+ 5 470
spec 102 184 281
spec 503 504 505
spec 492 311 506
= 7 481
imp 508 76
all 509
imp 510 76
= 206 293
imp 512 76
all 513
imp 514 76
= 368 230
imp 516 76
all 517
imp 518 76
imp 519 76
imp 515 520
imp 521 76
* 89 89
+ 523 1
= 524 312
imp 525 76
all 526
imp 527 76
* 184 184
= 394 529
imp 530 76
all 531
imp 532 76
imp 533 76
imp 528 534
imp 535 76
= 17 1
imp 401 537
imp 536 538
= 419 230
imp 540 76
all 541
imp 542 76
imp 543 76
imp 413 544
imp 545 76
imp 426 81
imp 546 547
all 548
spec 241 243 281
spec 549 5 550
spec 539 89 551
mp 522 552 281
mp 376 553 281
+ 6 469
= 555 504
= 134 471
imp 557 76
spec 558 469 281
+ 133 469
= 560 1
+ 469 5
+ 469 562
= 1 471
= 471 1
+ 469 469
+ 5 566
+ 17 566
= 568 1
+ 5 469
+ 469 570
+ 17 469
+ 469 572
+ 469 1
= 573 574
= 25 42
spec 15 5 281
spec 576 469 577
refl 571
law 579
subst 575 570 562 578 580
+ 17 574
+ 469 25
= 582 583
+ 89 8
+ 5 90
= 585 586
all 587
spec 34 5 281
spec 588 469 589
spec 584 469 590
subst 569 571 563 581 591
= 471 25
= 1 566
= 566 1
+ 469 0
s 596
= 597 150
add0 469
law 599
refl 597
law 601
subst 598 596 469 600 602
addS 469 0
law 604
subst 595 597 470 603 605
refl 566
law 607
subst 594 566 470 606 608
refl 504
law 610
subst 593 470 566 609 611
subst 565 567 563 592 612
subst 564 504 563 613 611
+ 562 469
+ 469 17
+ 616 469
= 617 1
+ 616 1
= 619 583
+ 562 1
+ 469 8
= 621 622
all 623
spec 23 469 281
spec 624 5 625
spec 620 469 626
subst 618 571 563 581 627
+ 1 469
= 560 629
= 133 1
= 1 572
= 572 1
+ 5 0
s 634
+ 17 0
s 636
= 637 150
add0 5
law 639
refl 635
law 641
subst 638 634 5 640 642
addS 5 0
law 644
subst 633 635 6 643 645
refl 570
law 647
subst 632 570 6 646 648
subst 631 570 562 578 649
refl 555
law 651
subst 630 6 562 650 652
subst 561 615 563 628 653
subst 561 563 504 614 654
mp 556 559 655
intro 656
subst 511 5 89 554 657
mp 480 507 658
= 504 311
imp 565 490
spec 87 504 281
spec 661 311 662
spec 457 1 458
= 1 266
= 340 471
imp 666 76
all 667
imp 668 76
= 105 504
imp 669 670
= 472 243
imp 672 76
all 673
imp 674 76
imp 675 148
imp 676 76
imp 671 677
mp 671 281 281
intro 679
intro 680
mp 678 281 681
intro 682
dne 683
= 25 471
imp 685 76
all 686
imp 687 76
= 340 17
imp 689 76
all 690
imp 691 76
= 402 89
imp 693 76
all 694
imp 695 76
imp 98 406
imp 696 697
+ 312 1
= 699 17
imp 700 76
all 701
imp 702 76
= 699 5
imp 704 76
all 705
imp 706 76
imp 85 707
imp 703 708
all 709
spec 102 104 281
spec 710 5 711
spec 698 504 712
spec 408 5 431
mp 382 714 450
mp 522 715 281
mp 692 713 716
= 504 504
spec 686 470 281
mp 718 719 611
intro 720
mp 688 717 721
mp 669 684 722
refl 105
law 724
subst 665 105 504 723 725
subst 565 105 311 664 726
mp 660 663 727
mp 476 659 728
mp 288 468 729
mp 251 284 730
intro 731
intro 732
intro 733
intro 734
gen 735
gen 736
gen 737
gen 738
intro 739
gen 740
gen 741
intro 742
= 8 89
imp 744 76
all 745
imp 746 76
imp 747 537
imp 98 748
spec 176 5 281
spec 749 1 750
= 524 104
imp 752 76
all 753
imp 754 76
= 212 104
imp 756 76
all 757
imp 758 76
= 260 217
imp 760 76
all 761
imp 762 76
imp 763 76
imp 759 764
imp 765 76
imp 766 98
imp 755 767
= 206 243
imp 769 76
all 770
imp 771 76
= 212 243
imp 773 76
all 774
imp 775 76
= 274 217
imp 777 76
all 778
imp 779 76
imp 780 76
imp 776 781
imp 782 76
imp 783 85
imp 772 784
all 785
spec 228 17 281
spec 786 5 787
spec 768 1 788
mp 210 281 281
intro 790
intro 791
mp 236 281 792
intro 793
dne 794
mp 210 789 795
mp 224 796 281
mp 85 751 797
= 206 104
imp 799 76
all 800
imp 801 76
imp 766 85
imp 802 803
spec 786 1 787
spec 804 5 805
mp 216 281 281
intro 807
intro 808
mp 223 281 809
intro 810
dne 811
mp 216 806 812
mp 237 813 281
mp 161 798 814
intro 815
intro 816
gen 817
gen 818
gen 819
mp 242 743 820
intro 821
imp 197 76
spec 203 1 281
spec 202 5 824
= 185 89
imp 826 76
all 827
imp 828 76
spec 146 17 281
+ 217 1
= 831 89
imp 832 76
all 833
imp 834 76
= 260 230
imp 836 76
all 837
imp 838 76
+ 230 1
= 840 5
imp 841 76
all 842
imp 843 76
= 260 5
imp 845 76
all 846
imp 847 76
imp 844 848
imp 839 849
imp 85 304
imp 278 851
all 852
* 150 150
spec 102 133 281
spec 853 854 855
spec 850 17 856
mp 221 281 281
intro 858
intro 859
mp 223 281 860
intro 861
dne 862
mp 221 857 863
= 831 205
imp 865 76
all 866
imp 867 76
= 840 523
imp 869 76
all 870
imp 871 76
= 524 5
imp 873 76
all 874
imp 875 76
imp 876 844
imp 872 877
+ 529 1
= 879 17
imp 880 76
all 881
imp 882 76
= 879 5
imp 884 76
all 885
imp 886 76
imp 85 887
imp 883 888
all 889
spec 102 854 281
spec 890 211 891
spec 878 17 892
= 134 89
imp 894 76
all 895
imp 896 76
= 840 112
imp 898 76
all 899
imp 900 76
imp 169 901
imp 897 902
= 185 104
imp 904 76
all 905
imp 906 76
* 184 17
+ 908 1
* 104 5
= 909 910
imp 911 76
all 912
imp 913 76
imp 85 914
imp 907 915
all 916
= 260 89
imp 918 76
all 919
imp 920 76
* 259 17
+ 922 1
= 923 112
imp 924 76
all 925
imp 926 76
imp 85 927
imp 921 928
all 929
all 930
spec 121 150 281
spec 931 5 932
spec 917 150 933
spec 903 5 934
mp 197 935 281
mp 197 936 281
mp 868 893 937
mp 210 938 281
mp 835 864 939
mp 829 830 940
intro 941
mp 823 825 942
intro 943
intro 944
gen 945
gen 946
gen 947
mp 229 822 948
intro 949
imp 161 76
spec 199 1 281
spec 198 5 952
mp 951 953 281
mp 169 281 954
intro 955
dne 956
intro 957
gen 958
gen 959
mp 204 950 960
intro 961
= 1 5
imp 963 76
spec 172 1 281
spec 171 5 965
imp 98 76
imp 967 747
spec 163 5 281
spec 968 1 969
mp 157 970 281
mp 161 966 971
imp 537 98
spec 87 5 281
spec 973 1 974
refl 1
law 976
subst 963 1 5 281 977
mp 81 975 978
mp 85 281 979
intro 980
mp 964 972 981
intro 982
gen 983
gen 984
mp 200 962 985
intro 986
+ 184 5
+ 988 1
= 989 18
imp 990 76
all 991
imp 992 76
+ 259 5
+ 994 1
= 995 123
imp 996 76
all 997
imp 998 76
imp 999 921
+ 273 5
+ 1001 1
= 1002 18
imp 1003 76
all 1004
imp 1005 76
imp 1006 278
all 1007
spec 131 133 281
spec 1008 5 1009
spec 1000 1 1010
= 989 178
imp 1012 76
all 1013
imp 1014 76
+ 259 17
+ 1016 1
s 339
= 1017 1018
imp 1019 76
all 1020
imp 1021 76
+ 1018 1
= 1023 5
imp 1024 76
all 1025
imp 1026 76
= 1017 5
imp 1028 76
all 1029
imp 1030 76
imp 1027 1031
imp 1022 1032
+ 273 89
+ 1034 1
= 1035 17
imp 1036 76
all 1037
imp 1038 76
= 1035 5
imp 1040 76
all 1041
imp 1042 76
imp 85 1043
imp 1039 1044
all 1045
s 25
spec 102 134 281
spec 1046 1047 1048
spec 1033 8 1049
= 134 1047
= 988 1
imp 1052 1031
spec 87 134 281
spec 1053 1047 1054
s 90
= 185 1056
spec 11 17 281
spec 1057 1 1058
mp 1051 1055 1059
mp 1015 1050 1060
mp 183 1061 281
mp 993 1011 1062
intro 1063
gen 1064
gen 1065
gen 1066
mp 193 987 1067
intro 1068
= 134 17
imp 1070 76
all 1071
imp 1072 76
spec 146 5 281
= 185 5
imp 1075 76
all 1076
imp 1077 76
imp 85 1078
imp 189 1079
imp 85 848
imp 264 1081
all 1082
spec 102 6 281
spec 1083 1 1084
spec 1080 5 1085
imp 537 76
imp 1087 1078
imp 98 1088
spec 172 5 281
spec 1089 1 1090
mp 85 1091 281
mp 165 1092 281
mp 169 1086 1093
mp 161 1094 281
mp 1073 1074 1095
intro 1096
dne 1097
intro 1098
intro 1099
gen 1100
gen 1101
mp 177 1069 1102
intro 1103
spec 155 1 281
mp 149 1105 281
spec 919 1 281
= 994 1
= 1 89
= 1 339
refl 123
law 1111
subst 1110 123 17 281 1112
refl 17
law 1114
subst 1109 17 123 1113 1115
= 994 105
= 1 17
refl 5
law 1119
subst 1118 5 150 281 1120
+ 1 89
+ 469 1122
+ 89 150
+ 104 6
= 1 1125
= 1125 1
+ 89 574
+ 104 562
= 1129 1
+ 469 90
+ 469 252
= 1132 574
= 105 311
spec 15 89 281
spec 1134 1 1135
refl 1131
law 1137
subst 1133 90 1122 1136 1138
+ 104 574
+ 469 105
= 1140 1141
+ 243 8
+ 5 340
= 1143 1144
all 1145
spec 34 89 281
spec 1146 469 1147
spec 1142 1 1148
subst 1130 1131 1123 1139 1149
= 1125 105
= 6 1
spec 15 1 281
spec 14 469 1153
= 1 570
= 570 1
+ 1 0
s 1157
= 635 150
add0 1
law 1160
refl 1158
law 1162
subst 1159 1157 1 1161 1163
addS 1 0
law 1165
subst 1156 1158 150 1164 1166
refl 629
law 1168
subst 1155 629 150 1167 1169
subst 1152 629 574 1154 1170
refl 1124
law 1172
subst 1151 150 574 1171 1173
subst 1127 1128 1123 1150 1174
subst 1126 1124 1123 1175 1173
+ 469 89
+ 1177 1
+ 469 104
+ 1179 5
= 1180 1
+ 1179 1
= 1182 1141
spec 624 89 625
spec 1183 1 1184
subst 1181 1131 1123 1139 1185
= 994 13
= 259 1
+ 89 469
spec 1134 469 1135
+ 104 469
= 1 1191
= 1191 1
+ 89 0
s 1194
+ 104 0
s 1196
= 1197 150
add0 89
law 1199
refl 1195
law 1201
subst 1198 1194 89 1200 1202
addS 89 0
law 1204
subst 1193 1195 184 1203 1205
refl 1189
law 1207
subst 1192 1189 184 1206 1208
subst 1188 1189 1177 1190 1209
refl 185
law 1211
subst 1187 184 1177 1210 1212
subst 1108 1178 1123 1186 1213
subst 1108 1123 1124 1176 1214
subst 1117 150 5 1121 1215
subst 1108 123 17 1116 1216
mp 186 1107 1217
intro 1218
mp 921 281 1219
intro 1220
gen 1221
mp 153 1106 1222
intro 1223
dne 1224
mp 189 281 1225
intro 1226
= 89 1
= 89 90
subst 963 1 0 281 977
= 1 1194
add0 17
law 1232
refl 636
law 1234
subst 1231 636 17 1233 1235
subst 1229 0 1 1230 1236
subst 1228 25 5 281 1237
mp 37 281 1238
intro 1239
dne 1240
mp 189 281 1241
intro 1242
mp 149 1227 1243
intro 1244
dne 1245
mp 189 281 1246
intro 1247
gen 1248
mp 84 281 1249
intro 1250
dne 1251
intro 1252
intro 1253
gen 1254
gen 1255
mp 173 1104 1256
intro 1257
= 8 133
imp 1259 76
all 1260
imp 1261 76
imp 201 1262
all 1263
imp 163 1264
all 1265
imp 79 76
= 8 0
imp 1268 76
all 1269
imp 1270 76
imp 1267 1271
all 1272
ind 163
spec 79 1 281
mp 79 281 1275
intro 1276
dne 1277
intro 1278
gen 1279
mp 1273 1274 1280
= 25 184
imp 1282 76
all 1283
imp 1284 76
= 8 259
imp 1286 76
all 1287
imp 1288 76
spec 140 1 281
spec 139 17 1290
= 105 5
imp 1292 76
all 1293
imp 1294 76
imp 1295 76
= 8 104
imp 1297 76
all 1298
imp 1299 76
imp 1296 1300
spec 1301 1 281
= 260 6
imp 1303 76
all 1304
imp 1305 76
imp 1295 1306
spec 140 17 281
spec 1307 1 1308
mp 98 1309 281
subst 848 150 5 1121 1310
mp 189 281 1311
intro 1312
mp 967 1302 1313
mp 747 1291 1314
subst 1289 150 5 1121 1315
mp 1285 281 1316
intro 1317
gen 1318
mp 153 1106 1319
intro 1320
dne 1321
mp 1262 281 1322
intro 1323
= 8 184
imp 1325 76
all 1326
imp 1327 76
spec 79 6 281
subst 1328 0 1 1230 1329
mp 1262 281 1330
intro 1331
mp 149 1324 1332
intro 1333
dne 1334
intro 1335
gen 1336
intro 1337
gen 1338
mp 1266 1281 1339
mp 164 1258 1340
intro 1341
= 150 0
imp 1343 76
= 6 150
imp 1345 76
all 1346
imp 1347 76
imp 1344 1348
imp 155 1349
all 1350
= 0 0
imp 1352 76
= 0 150
imp 1354 76
all 1355
imp 1356 76
imp 1353 1357
ind 155
refl 0
law 1360
mp 1352 281 1361
intro 1362
dne 1363
intro 1364
mp 1358 1359 1365
= 150 150
spec 1346 1 281
refl 150
law 1369
mp 1367 1368 1370
intro 1371
intro 1372
intro 1373
gen 1374
mp 1351 1366 1375
mp 156 1342 1376
intro 1377
nz 1
law 1379
+ 5 150
= 1381 634
+ 1 6
= 1383 1157
= 6 0
imp 1384 1385
+ 1 133
= 1387 13
= 133 5
imp 1388 1389
all 1390
spec 46 150 281
spec 1391 0 1392
spec 1386 5 1393
+ 17 6
= 1395 1
+ 133 5
= 1397 1
= 1 636
refl 634
law 1400
subst 1399 634 5 640 1401
subst 1398 5 634 1402 281
+ 469 13
= 1 1397
+ 616 5
= 1406 1
+ 469 18
= 1408 574
spec 576 1 577
refl 622
law 1411
subst 1409 8 13 1410 1412
spec 620 1 626
subst 1407 622 1404 1413 1414
= 1397 13
refl 7
law 1417
subst 1416 6 562 650 1418
subst 1398 621 1404 1415 1419
subst 1405 7 1404 1420 1418
+ 5 574
+ 17 562
= 1423 1
spec 584 1 590
subst 1424 622 1404 1413 1425
= 1395 25
refl 1381
law 1428
subst 1427 150 574 1171 1429
subst 1396 1422 1404 1426 1430
subst 1396 1404 7 1421 1431
subst 1396 7 634 1403 1432
mp 1382 1394 1433
mp 1343 1380 1434
mp 76 281 1435
intro 1436
gen 1437
mp 144 281 1438
intro 1439
dne 1440
intro 1441
gen 1442
mp 147 1378 1443
intro 1444
= 185 133
imp 1446 76
all 1447
imp 1448 76
spec 1447 1 281
= 988 150
= 1 123
refl 25
law 1453
subst 1452 25 5 281 1454
subst 1118 5 25 1455 1120
+ 469 42
= 1 178
= 178 1
+ 42 469
+ 5 89
+ 1461 469
= 1462 1
+ 1 616
= 1422 622
spec 34 1 281
spec 33 469 1466
spec 1465 17 1467
+ 1 572
+ 5 1189
= 1470 8
= 90 1122
spec 15 17 281
spec 1472 469 1473
refl 1469
law 1475
subst 1471 572 616 1474 1476
+ 1461 1
= 1478 586
spec 23 1 281
spec 22 17 1480
spec 1479 469 1481
subst 1463 1469 1464 1477 1482
subst 1463 1464 1457 1468 1483
s 42
= 1 1462
+ 42 0
s 1487
+ 1461 0
s 1489
= 1490 150
add0 42
law 1492
refl 1488
law 1494
subst 1491 1487 42 1493 1495
addS 42 0
law 1497
subst 1463 1488 1485 1496 1498
refl 1460
law 1500
subst 1486 1460 1485 1499 1501
= 178 150
spec 1472 1 1473
refl 1047
law 1505
subst 1503 25 42 1504 1506
subst 1459 1485 1460 1502 1507
subst 1459 1460 1457 1484 1508
subst 1458 1047 1457 1509 1506
+ 1177 5
= 1511 1
+ 469 123
= 1513 574
refl 583
law 1515
subst 1514 25 42 1504 1516
= 1178 1131
spec 624 17 625
spec 1518 1 1519
subst 1512 583 1457 1517 1520
= 988 13
= 184 1
= 1 1189
= 1189 1
= 1195 150
refl 637
law 1527
subst 1526 636 17 1233 1528
addS 17 0
law 1530
subst 1525 637 133 1529 1531
refl 572
law 1533
subst 1524 572 133 1532 1534
subst 1523 572 616 1474 1535
refl 134
law 1537
subst 1522 133 616 1536 1538
subst 1052 619 1457 1521 1539
subst 1052 1457 1047 1510 1540
subst 1451 25 5 1456 1541
mp 135 1450 1542
intro 1543
mp 1449 281 1544
intro 1545
gen 1546
mp 84 281 1547
intro 1548
dne 1549
intro 1550
gen 1551
gen 1552
mp 141 1445 1553
intro 1554
spec 107 1 281
+ 90 5
= 1557 18
+ 252 1
= 1559 90
= 252 89
imp 1560 1561
+ 243 17
+ 1563 1
= 1564 8
= 1563 5
imp 1565 1566
all 1567
spec 40 90 281
spec 1568 17 1569
spec 1562 5 1570
+ 252 17
= 1572 1
+ 1 1461
+ 339 5
= 1 1575
= 1575 1
+ 327 5
= 1578 1
+ 5 1122
spec 588 1 589
spec 32 89 1581
+ 17 252
= 1583 25
refl 586
law 1585
subst 1584 90 1122 1136 1586
+ 327 1
+ 17 105
= 1588 1589
= 124 585
all 1591
spec 23 5 281
spec 1592 89 1593
spec 1590 1 1594
subst 1579 586 1580 1587 1595
subst 1579 1580 1574 1582 1596
= 1575 13
spec 1134 5 1135
refl 124
law 1600
subst 1598 123 1461 1599 1601
subst 1577 1478 1574 1597 1602
subst 1576 124 1574 1603 1601
+ 1122 5
+ 5 104
+ 1606 17
= 1607 1
+ 1 123
+ 5 339
= 1610 8
refl 1609
law 1612
subst 1611 123 1461 1599 1613
+ 1606 1
+ 5 105
= 1615 1616
spec 22 89 1480
spec 1617 5 1618
subst 1608 1609 1574 1614 1619
= 1572 42
refl 1557
law 1622
subst 1621 90 1122 1136 1623
subst 1573 1605 1574 1620 1624
subst 1573 1574 124 1604 1625
subst 1573 124 18 281 1626
mp 1558 1571 1627
mp 91 1556 1628
intro 1629
mp 109 281 1630
intro 1631
gen 1632
mp 127 281 1633
intro 1634
dne 1635
intro 1636
gen 1637
gen 1638
gen 1639
mp 132 1555 1640
intro 1641
* 243 89
+ 1643 1
= 1644 110
imp 1645 76
all 1646
imp 1647 76
* 293 104
+ 1649 1
= 1650 1643
imp 1651 76
all 1652
imp 1653 76
* 5 89
* 104 1
+ 1655 1656
+ 1643 1657
= 1658 110
spec 1652 1657 281
* 17 104
+ 1661 57
+ 1649 1662
* 1 89
= 1663 1664
= 1 243
+ 293 17
= 1 1667
refl 266
law 1669
subst 1668 266 104 281 1670
refl 104
law 1672
subst 1666 104 266 1671 1673
* 1667 5
+ 1661 1675
+ 1649 1676
* 1667 1
= 1677 1678
= 1 252
refl 90
law 1681
subst 1680 90 17 281 1682
subst 1109 17 90 1683 1115
= 1677 1
* 1 243
* 89 243
+ 1655 1687
+ 1686 1688
+ 57 1689
* 266 90
* 1667 252
= 1 1692
= 1692 1
* 247 1122
+ 17 293
* 1696 1606
= 1697 1
+ 57 1655
+ 1686 1687
+ 1699 1700
* 5 17
+ 1702 1661
* 5 293
* 104 293
+ 1704 1705
+ 1703 1706
= 1707 1
+ 1655 1700
+ 57 1709
+ 1661 1706
+ 1702 1711
+ 1702 1
= 1712 1713
+ 1704 1
+ 1661 1715
+ 1661 1
+ 1704 1717
= 1716 1718
+ 1687 8
+ 1687 1
+ 5 1721
= 1720 1722
all 1723
spec 34 1655 281
spec 1724 1686 1725
spec 1719 1687 1726
refl 1710
law 1728
subst 1714 1709 1689 1727 1729
+ 1703 1
+ 1702 1717
= 1731 1732
* 17 89
+ 1734 5
+ 1735 1
+ 1734 8
= 1736 1737
all 1738
spec 23 57 281
spec 1739 1655 1740
spec 1733 1700 1741
subst 1708 1710 1690 1730 1742
* 5 1122
* 243 1122
+ 1744 1745
* 17 1606
* 293 1606
+ 1747 1748
= 1749 1
+ 1699 1745
+ 1703 1748
= 1752 1731
= 1748 1
* 243 1
+ 1755 1643
* 293 5
+ 1757 1649
= 1758 1
+ 1686 1643
+ 1704 1649
= 1761 1715
* 293 1
* 1 293
= 1763 1764
spec 59 243 281
spec 1765 89 1766
refl 1760
law 1768
subst 1762 1643 1687 1767 1769
+ 1 1649
= 1758 1771
spec 1765 1 1766
refl 1756
law 1774
subst 1772 1755 1686 1773 1775
subst 1759 1760 1700 1770 1776
* 293 8
+ 1757 1763
= 1778 1779
* 312 8
* 312 5
* 312 1
+ 1782 1783
= 1781 1784
all 1785
spec 67 243 281
spec 1786 1 1787
spec 1780 89 1788
subst 1754 1756 1700 1777 1789
refl 1751
law 1791
subst 1753 1745 1700 1790 1792
+ 1 1748
= 1749 1794
= 1747 1
+ 52 1655
+ 62 1661
+ 1 1661
= 1798 1799
* 1 17
= 63 1801
spec 59 5 281
spec 1802 1 1803
refl 1797
law 1805
subst 1800 52 57 1804 1806
* 89 8
* 89 1
+ 112 1809
= 1808 1810
all 1811
spec 67 5 281
spec 1812 1 1813
spec 65 89 1814
subst 1796 1797 1699 1807 1815
refl 1746
law 1817
subst 1795 1744 1699 1816 1818
subst 1750 1751 1701 1793 1819
* 1696 1
+ 63 1763
= 1821 1822
* 123 1
+ 1809 52
= 1824 1825
all 1826
spec 73 5 281
spec 1827 243 1828
spec 1823 1122 1829
subst 1698 1746 1701 1820 1830
subst 1698 1701 1690 1743 1831
* 247 90
* 1696 252
= 1834 1821
refl 1833
law 1836
subst 1835 90 1122 1136 1837
* 1 252
= 1692 1839
+ 1 293
= 402 1841
spec 15 243 281
spec 1842 5 1843
refl 1691
law 1845
subst 1840 266 247 1844 1846
subst 1694 1833 1695 1838 1847
subst 1694 1695 1690 1832 1848
subst 1693 1691 1690 1849 1846
+ 1686 1655
+ 57 1851
+ 1687 1852
+ 1704 1661
+ 1702 1854
+ 1705 1855
= 1856 1
+ 1687 1851
+ 57 1858
+ 1705 1854
+ 1702 1860
= 1861 1713
= 1860 1
+ 1687 1655
+ 1686 1864
+ 1705 1661
+ 1704 1866
= 1867 1715
+ 1705 1
+ 1 1705
= 1869 1870
spec 15 1687 281
spec 1871 1655 1872
refl 1865
law 1874
subst 1868 1864 1688 1873 1875
+ 1705 1715
+ 1704 1869
= 1877 1878
* 243 312
+ 1880 8
+ 1880 1
+ 5 1882
= 1881 1883
all 1884
spec 34 1687 281
spec 1885 1686 1886
spec 1879 1655 1887
subst 1863 1865 1689 1876 1888
refl 1859
law 1890
subst 1862 1858 1689 1889 1891
+ 1705 1713
+ 1702 1869
= 1893 1894
spec 1885 57 1886
spec 1895 1851 1896
subst 1857 1859 1690 1892 1897
* 266 1
+ 1655 1899
+ 1687 1900
+ 1705 1676
= 1902 1869
= 1676 1
+ 57 1686
+ 1655 1905
+ 1702 1704
+ 1661 1907
= 1908 1
+ 1655 1686
+ 57 1910
+ 1661 1704
+ 1702 1912
= 1913 1713
= 1717 1799
spec 15 1655 281
spec 1915 1686 1916
refl 1911
law 1918
subst 1914 1910 1851 1917 1919
+ 1661 1713
= 1921 1732
spec 1724 57 1725
spec 1922 1686 1923
subst 1909 1911 1852 1920 1924
= 1676 1717
= 1675 1
* 247 1
* 1696 5
= 1929 1
+ 52 1755
+ 62 1757
= 1932 1
+ 57 1755
+ 1702 1757
= 1935 1713
refl 1934
law 1937
subst 1936 1755 1686 1773 1938
+ 1 1757
= 1932 1940
refl 1931
law 1942
subst 1941 52 57 1804 1943
subst 1933 1934 1905 1939 1944
spec 1823 1 1829
subst 1930 1931 1905 1945 1946
= 1675 57
refl 1899
law 1949
subst 1948 266 247 1844 1950
subst 1927 1928 1905 1947 1951
refl 1900
law 1953
subst 1926 1899 1905 1952 1954
subst 1904 1906 1852 1925 1955
refl 1901
law 1957
subst 1903 1900 1852 1956 1958
+ 1 1676
= 1677 1960
+ 1643 1900
refl 1962
law 1963
subst 1961 1643 1687 1767 1964
subst 1685 1901 1853 1959 1965
subst 1685 1853 1690 1898 1966
subst 1685 1690 1691 1850 1967
subst 1679 90 17 1684 1968
subst 1665 266 104 1674 1969
mp 1659 1660 1970
intro 1971
mp 1654 281 1972
intro 1973
gen 1974
mp 93 281 1975
intro 1976
dne 1977
mp 1648 281 1978
intro 1979
gen 1980
mp 108 281 1981
intro 1982
dne 1983
intro 1984
intro 1985
gen 1986
gen 1987
gen 1988
gen 1989
mp 122 1642 1990
intro 1991
= 105 17
imp 1993 76
all 1994
imp 1995 76
= 340 89
imp 1997 76
all 1998
imp 1999 76
+ 104 8
= 2001 17
spec 1998 8 281
+ 243 18
= 2004 1
= 2004 13
= 1 104
= 1 1563
refl 252
law 2009
subst 2008 252 89 281 2010
refl 89
law 2012
subst 2007 89 252 2011 2013
+ 1 1606
+ 1563 5
= 1 2016
= 2016 1
+ 17 243
+ 2019 5
= 2020 1
+ 5 311
spec 32 104 1581
+ 17 266
= 2024 25
refl 1616
law 2026
subst 2025 105 311 664 2027
+ 2019 1
+ 17 340
= 2029 2030
spec 1592 104 1593
spec 2031 1 2032
subst 2021 1616 2022 2028 2033
subst 2021 2022 2015 2023 2034
= 2016 13
spec 457 5 458
refl 1559
law 2038
subst 2036 252 1606 2037 2039
subst 2018 1615 2015 2035 2040
subst 2017 1559 2015 2041 2039
+ 104 13
+ 5 17
+ 243 2044
= 2045 1
+ 1 252
+ 5 1563
= 2048 8
refl 2047
law 2050
subst 2049 252 1606 2037 2051
+ 293 8
+ 5 402
= 2053 2054
all 2055
spec 34 104 281
spec 2056 1 2057
spec 1145 5 2058
subst 2046 2047 2015 2052 2059
= 2004 340
refl 2001
law 2062
subst 2061 8 13 1410 2063
subst 2005 2043 2015 2060 2064
subst 2005 2015 1559 2042 2065
subst 2006 252 89 2014 2066
subst 2005 90 17 1684 2067
mp 2002 2003 2068
intro 2069
mp 2000 281 2070
intro 2071
gen 2072
mp 93 281 2073
intro 2074
dne 2075
mp 1996 281 2076
intro 2077
gen 2078
mp 93 281 2079
intro 2080
dne 2081
intro 2082
intro 2083
gen 2084
gen 2085
gen 2086
mp 103 1992 2087
intro 2088
= 634 1
spec 83 0 281
= 636 1
subst 2092 5 1 281 640
mp 2090 2091 2093
intro 2094
intro 2095
gen 2096
gen 2097
mp 88 2089 2098
intro 2099
spec 77 1 281
spec 3 1 281
mp 3 2101 2102
intro 2103
gen 2104
mp 80 2100 2105
intro 2106
+ 89 17
* 2108 5
= 2109 1
* 1 18
* 5 2108
= 2112 1
+ 1801 57
+ 1655 1702
= 2115 1
+ 63 57
+ 112 1702
+ 112 1
= 2118 2119
spec 59 1 281
spec 58 5 2121
refl 2117
law 2123
subst 2120 57 52 2122 2124
+ 1 1702
= 2115 2126
spec 58 17 2121
refl 2114
law 2129
subst 2127 1801 63 2128 2130
subst 2116 2117 70 2125 2131
* 5 90
+ 1655 52
= 2133 2134
spec 67 1 281
spec 66 17 2136
spec 2135 5 2137
subst 2113 2114 70 2132 2138
* 2108 1
* 1 2108
= 2140 2141
spec 59 18 281
spec 2142 1 2143
subst 2110 2111 70 2139 2144
gen 2145
gen 2146
gen 2147
mp 74 2107 2148
intro 2149
* 17 1381
* 17 150
+ 62 2152
= 2151 2153
imp 65 2154
all 2155
* 5 1157
* 5 0
+ 52 2158
= 2157 2159
ind 65
* 17 634
= 2162 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2166 2167
* 17 0
= 1 2169
mul0 5
law 2171
refl 2158
law 2173
subst 2170 2158 0 2172 2174
refl 2165
law 2176
subst 2168 0 2158 2175 2177
= 1 2166
add0 52
law 2180
subst 2179 2165 52 2181 2177
subst 2164 2165 2159 2178 2182
= 2162 63
refl 2157
law 2185
subst 2184 1157 1 1161 2186
subst 2163 52 2159 2183 2187
mp 2160 2161 2188
* 89 1395
= 2190 1
* 17 9
s 18
* 89 2193
= 2194 1
+ 61 17
* 89 18
+ 2197 89
= 2198 1
+ 64 17
* 89 17
+ 2201 112
+ 2202 89
= 2203 1
+ 63 17
+ 62 2205
+ 112 89
+ 2201 2207
+ 2201 1
= 2208 2209
* 89 6
= 1 2211
mulS 17 1
law 2213
refl 2152
law 2215
subst 2212 2152 2205 2214 2216
refl 2206
law 2218
subst 2210 2205 2152 2217 2219
+ 2202 1
+ 2201 2119
= 2221 2222
* 104 89
+ 2224 5
+ 2225 1
+ 2224 8
= 2226 2227
all 2228
spec 23 62 281
spec 2229 63 2230
spec 2223 17 2231
subst 2204 2206 2153 2220 2232
= 2198 1122
refl 2196
law 2235
subst 2234 61 64 281 2236
subst 2199 2200 2153 2233 2237
mulS 17 8
law 2239
subst 2195 2196 2153 2238 2240
= 2190 1809
addS 5 1
law 2243
refl 2151
law 2245
subst 2242 1381 9 2244 2246
subst 2191 2192 2153 2241 2247
intro 2248
gen 2249
mp 2156 2189 2250
gen 2251
gen 2252
mp 68 2150 2253
intro 2254
* 5 150
* 150 5
= 2256 2257
imp 58 2258
all 2259
* 1 0
= 2261 48
ind 58
= 2158 1
* 0 5
= 1 2265
spec 49 1 281
refl 48
law 2268
subst 2266 48 0 2267 2269
mul0 1
law 2271
subst 2264 0 48 2270 2272
mp 2262 2263 2273
* 17 6
= 2275 1
+ 52 5
+ 62 17
= 2278 1
+ 57 5
* 6 17
= 1 2281
spec 55 1 281
spec 54 5 2283
refl 2257
law 2285
subst 2282 2257 2280 2284 2286
= 2278 42
refl 2277
law 2289
subst 2288 52 57 281 2290
subst 2279 2280 2257 2287 2291
mulS 5 1
law 2293
subst 2276 2277 2257 2292 2294
intro 2295
gen 2296
mp 2260 2274 2297
gen 2298
mp 60 2255 2299
intro 2300
* 6 150
+ 2256 150
= 2302 2303
imp 54 2304
all 2305
* 150 0
+ 2261 0
= 2307 2308
ind 54
* 6 0
= 2311 1
= 0 1
+ 2158 0
= 1 2314
add0 2261
law 2316
refl 2308
law 2318
subst 2315 2308 2261 2317 2319
= 1 2158
refl 2261
law 2322
subst 2321 2261 0 2272 2323
subst 2313 2261 2308 2320 2324
mul0 150
law 2326
subst 2312 0 2308 2325 2327
mp 2309 2310 2328
* 133 6
= 2330 1
+ 51 6
* 133 5
+ 2333 133
= 2334 1
+ 53 6
+ 62 5
+ 2337 133
= 2338 1
+ 53 5
s 2340
+ 2337 17
s 2342
= 2343 1
+ 2277 1
s 2345
+ 2278 5
s 2347
= 2348 1
+ 2277 150
+ 2278 6
= 2351 1383
= 1 2275
refl 2256
law 2354
subst 2353 2256 2277 2294 2355
refl 2350
law 2357
subst 2352 2277 2256 2356 2358
= 1 2351
addS 2277 1
law 2361
subst 2360 2350 2346 2362 2358
subst 2349 2350 2303 2359 2363
= 2343 150
+ 2337 1
+ 2167 5
= 2366 2367
+ 2201 5
+ 2369 1
+ 2209 5
= 2370 2371
all 2372
spec 29 52 281
spec 2373 1 2374
spec 2368 5 2375
refl 2341
law 2377
subst 2365 2340 2345 2376 2378
subst 2344 2346 2303 2364 2379
addS 53 5
law 2381
subst 2339 2341 2303 2380 2382
= 2334 1387
refl 2332
law 2385
subst 2384 51 53 281 2386
subst 2335 2336 2303 2383 2387
mulS 6 1
law 2389
subst 2331 2332 2303 2388 2390
intro 2391
gen 2392
mp 2306 2329 2393
gen 2394
mp 56 2301 2395
intro 2396
* 0 150
= 2398 0
imp 49 2399
all 2400
* 0 0
= 2402 0
ind 49
mul0 0
law 2405
mp 2403 2404 2406
* 0 6
= 2408 1
+ 48 0
+ 2265 0
= 2411 1
add0 48
law 2413
subst 2412 48 0 281 2414
mulS 0 1
law 2416
subst 2409 2410 0 2415 2417
intro 2418
gen 2419
mp 2401 2407 2420
mp 50 2397 2421
intro 2422
= 90 25
= 89 17
imp 2424 2425
= 105 8
= 104 5
imp 2427 2428
all 2429
spec 40 17 281
spec 2430 5 2431
spec 2426 1 2432
= 123 1
= 1461 1
spec 14 5 1153
subst 2435 13 8 2436 281
subst 2434 42 8 2437 1504
mp 36 2433 2438
intro 2439
gen 2440
gen 2441
gen 2442
mp 47 2423 2443
intro 2444
+ 17 150
= 2446 1381
imp 2447 37
imp 38 2448
all 2449
= 634 1157
imp 2451 81
ind 38
subst 2092 1157 1 1161 281
subst 537 634 1 2454 1402
intro 2455
mp 2452 2453 2456
= 1047 9
inj 25 8
law 2459
+ 89 6
= 2461 1
subst 2462 1381 9 2244 281
= 1 2461
addS 17 1
law 2465
refl 2446
law 2467
subst 2464 2446 1047 2466 2468
subst 1459 2446 9 2463 2469
mp 2458 2460 2470
mp 36 281 2471
intro 2472
intro 2473
gen 2474
mp 2450 2457 2475
gen 2476
gen 2477
mp 41 2445 2478
intro 2479
+ 89 18
= 2481 1
+ 2108 5
= 2483 1
+ 2044 1
+ 17 89
+ 2486 1
+ 17 90
= 2487 2488
spec 1592 17 1593
spec 2489 1 2490
= 2483 13
spec 1472 5 1473
refl 19
law 2494
subst 2492 18 2044 2493 2495
subst 2484 2485 31 2491 2496
= 1 2483
+ 2108 1
+ 89 25
= 2499 2500
= 1559 2001
all 2502
spec 23 17 281
spec 2503 5 2504
spec 2501 1 2505
subst 2498 19 20 2506 2495
subst 2482 19 31 2497 2507
gen 2508
gen 2509
gen 2510
mp 35 2480 2511
intro 2512
+ 17 13
+ 123 17
= 1 2515
spec 2503 1 2504
spec 1591 5 2517
refl 26
law 2519
subst 2516 26 2514 2518 2520
= 2481 90
refl 20
law 2523
subst 2522 8 13 1410 2524
subst 2482 2514 26 2521 2525
subst 2484 20 26 2526 2506
gen 2527
gen 2528
gen 2529
mp 30 2513 2530
intro 2531
+ 18 150
+ 17 1381
= 2533 2534
imp 21 2535
all 2536
+ 8 0
+ 5 1157
= 2538 2539
ind 21
+ 18 0
= 2542 1
= 18 25
= 1 634
refl 1157
law 2546
subst 2545 1157 1 1161 2547
refl 8
law 2549
subst 2544 1 1157 2548 2550
add0 8
law 2552
subst 2543 8 2539 2551 2553
mp 2540 2541 2554
+ 2108 6
= 2556 1
s 19
s 2483
= 2559 1
s 20
s 2481
= 2562 1
+ 17 9
+ 89 2193
= 2565 90
= 1 1395
subst 2567 1381 9 2244 1429
refl 2564
law 2569
subst 2566 9 1381 2568 2570
= 1 2565
addS 17 8
law 2573
subst 2572 2564 2561 2574 2570
subst 2563 2564 2534 2571 2575
= 2559 150
refl 2558
law 2578
subst 2577 19 20 281 2579
subst 2560 2561 2534 2576 2580
addS 18 1
law 2582
subst 2557 2558 2534 2581 2583
intro 2584
gen 2585
mp 2537 2555 2586
gen 2587
gen 2588
mp 24 2532 2589
intro 2590
+ 150 5
= 1381 2592
imp 14 2593
all 2594
= 1157 2
ind 14
+ 0 5
= 1 2598
refl 2
law 2600
subst 2599 2 1 2102 2601
subst 2090 1 2 2602 1161
mp 2596 2597 2603
= 2193 1
s 13
+ 6 17
= 1 2607
spec 11 1 281
spec 10 5 2609
refl 2592
law 2611
subst 2608 2592 2606 2610 2612
= 2193 150
refl 9
law 2615
subst 2614 8 13 281 2616
subst 2605 2606 2592 2613 2617
subst 1396 9 2592 2618 2244
intro 2619
gen 2620
mp 2595 2604 2621
gen 2622
mp 16 2591 2623
intro 2624
+ 6 150
s 1381
= 2626 2627
imp 10 2628
all 2629
+ 150 0
= 2631 1158
ind 10
+ 6 0
= 2634 1
subst 1345 1 1157 2548 1370
add0 150
law 2637
subst 2635 150 1158 2636 2638
mp 2632 2633 2639
+ 133 6
= 2641 1
s 7
s 1397
= 2644 1
s 9
s 2193
= 2647 150
refl 2646
law 2649
subst 2648 9 1381 2568 2650
= 2644 150
refl 2643
law 2653
subst 2652 7 9 281 2654
subst 2645 2646 2627 2651 2655
addS 6 1
law 2657
subst 2642 2643 2627 2656 2658
intro 2659
gen 2660
mp 2630 2640 2661
gen 2662
mp 12 2625 2663
intro 2664
+ 0 150
= 2666 150
imp 3 2667
all 2668
+ 0 0
= 2670 0
ind 3
add0 0
law 2673
mp 2671 2672 2674
+ 0 6
= 2676 1
s 2
s 2598
= 2679 150
refl 2678
law 2681
subst 2680 2 1 281 2682
addS 0 1
law 2684
subst 2677 2678 150 2683 2685
intro 2686
gen 2687
mp 2669 2675 2688
mp 4 2665 2689"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((n2 * n2) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n6 : Nat, ((((n4 * n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = ((Nat.succ n4) * (Nat.succ n4))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = (n4 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n1 + n5) = (n4 + (Nat.succ (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((n4 + (Nat.succ (Nat.succ 0))) + n6) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((n2 * n2) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = ((Nat.succ n2) * (Nat.succ n2))))) → ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n3 = 0))) → (((∃ n6 : Nat, (((n4 * n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = ((Nat.succ n4) * (Nat.succ n4))))) → ((((∃ n6 : Nat, ((n1 + n6) = (n4 + (Nat.succ (Nat.succ 0))))) → ((n1 + n5) = (n4 + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((n4 + (Nat.succ (Nat.succ 0))) + n6) = n1)) → (n5 = 0))) → (∃ n6 : Nat, (((Nat.succ n3) + n6) = n5))))))))))))) :=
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
