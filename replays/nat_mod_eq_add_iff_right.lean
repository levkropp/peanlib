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
v n6
v n1
* 1 2
+ 0 3
v n2
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
v n5
+ 17 0
+ 18 3
v n4
+ 20 5
+ 21 7
= 19 22
imp 23 10
all 24
imp 25 10
imp 26 10
all 27
imp 28 10
+ 17 3
+ 20 7
= 30 31
imp 32 10
all 33
imp 34 10
imp 35 10
all 36
imp 37 10
imp 29 38
imp 38 29
imp 40 10
imp 39 41
imp 42 10
imp 16 43
all 44
all 45
all 46
all 47
all 48"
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
v n4
+ 69 17
v n5
* 71 5
+ 70 72
v n3
+ 74 17
* 71 1
+ 75 76
= 73 77
bot
imp 78 79
all 80
imp 81 79
imp 82 79
all 83
imp 84 79
+ 69 72
+ 74 76
= 86 87
imp 88 79
all 89
imp 90 79
imp 91 79
all 92
imp 93 79
imp 85 94
all 95
all 96
all 97
all 98
+ 74 72
+ 17 76
= 100 101
imp 102 79
all 103
imp 104 79
imp 105 79
all 106
imp 107 79
= 86 101
imp 109 79
all 110
imp 111 79
imp 112 79
all 113
imp 114 79
imp 108 115
imp 94 116
all 117
all 118
all 119
all 120
+ 17 69
+ 122 72
+ 17 74
+ 124 76
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 94 132
all 133
all 134
all 135
all 136
* 69 5
+ 74 138
* 69 1
+ 17 140
= 139 141
imp 142 79
all 143
imp 144 79
imp 145 79
all 146
imp 147 79
+ 17 138
+ 74 140
= 149 150
imp 151 79
all 152
imp 153 79
imp 154 79
all 155
imp 156 79
imp 148 157
all 158
all 159
all 160
v n6
* 162 5
+ 74 163
* 162 1
+ 17 165
= 164 166
imp 167 79
all 168
imp 169 79
imp 170 79
all 171
imp 172 79
+ 71 74
+ 174 163
+ 70 165
= 175 176
imp 177 79
all 178
imp 179 79
imp 180 79
all 181
imp 182 79
+ 71 163
+ 69 165
= 184 185
imp 186 79
all 187
imp 188 79
imp 189 79
all 190
imp 191 79
imp 183 192
imp 173 193
all 194
all 195
all 196
all 197
all 198
imp 94 85
all 200
all 201
all 202
all 203
imp 173 183
imp 192 205
all 206
all 207
all 208
all 209
all 210
imp 192 183
hyp
v n7
* 214 5
+ 69 215
* 214 1
+ 17 217
= 216 218
imp 219 79
all 220
imp 221 79
imp 222 79
all 223
imp 224 79
+ 162 69
+ 226 215
+ 71 17
+ 228 217
= 227 229
imp 230 79
all 231
imp 232 79
imp 233 79
all 234
imp 235 79
+ 162 215
+ 71 217
= 237 238
imp 239 79
all 240
imp 241 79
imp 242 79
all 243
imp 244 79
imp 236 245
imp 225 246
v n8
* 248 5
+ 74 249
* 248 1
+ 17 251
= 250 252
imp 253 79
all 254
imp 255 79
imp 256 79
all 257
imp 258 79
+ 214 74
+ 260 249
+ 162 17
+ 262 251
= 261 263
imp 264 79
all 265
imp 266 79
imp 267 79
all 268
imp 269 79
+ 214 249
+ 162 251
= 271 272
imp 273 79
all 274
imp 275 79
imp 276 79
all 277
imp 278 79
imp 270 279
imp 259 280
all 281
v n9
* 283 5
+ 74 284
* 283 1
+ 17 286
= 285 287
imp 288 79
all 289
imp 290 79
imp 291 79
all 292
imp 293 79
+ 248 74
+ 295 284
+ 70 286
= 296 297
imp 298 79
all 299
imp 300 79
imp 301 79
all 302
imp 303 79
+ 248 284
+ 69 286
= 305 306
imp 307 79
all 308
imp 309 79
imp 310 79
all 311
imp 312 79
imp 304 313
imp 294 314
all 315
all 316
v n10
* 318 5
+ 74 319
* 318 1
+ 17 321
= 320 322
imp 323 79
all 324
imp 325 79
imp 326 79
all 327
imp 328 79
+ 174 319
+ 70 321
= 330 331
imp 332 79
all 333
imp 334 79
imp 335 79
all 336
imp 337 79
+ 71 319
+ 69 321
= 339 340
imp 341 79
all 342
imp 343 79
imp 344 79
all 345
imp 346 79
imp 338 347
imp 329 348
all 349
all 350
all 351
spec 198 69 213
spec 352 74 353
spec 317 17 354
spec 282 5 355
spec 247 1 356
mp 173 357 213
mp 183 358 213
intro 359
mp 193 213 360
imp 225 236
imp 245 362
imp 259 270
imp 279 364
all 365
imp 294 304
imp 313 367
all 368
all 369
imp 329 338
imp 347 371
all 372
all 373
all 374
spec 210 69 213
spec 375 74 376
spec 370 17 377
spec 366 5 378
spec 363 1 379
mp 192 380 213
mp 173 381 213
intro 382
mp 212 361 383
intro 384
intro 385
gen 386
gen 387
gen 388
gen 389
gen 390
intro 391
+ 69 74
+ 393 163
= 394 176
imp 395 79
all 396
imp 397 79
imp 398 79
all 399
imp 400 79
+ 393 165
= 175 402
imp 403 79
all 404
imp 405 79
imp 406 79
all 407
imp 408 79
+ 71 69
+ 410 217
= 227 411
imp 412 79
all 413
imp 414 79
imp 415 79
all 416
imp 417 79
+ 410 215
= 419 218
imp 420 79
all 421
imp 422 79
imp 423 79
all 424
imp 425 79
= 227 218
imp 427 79
all 428
imp 429 79
imp 430 79
all 431
imp 432 79
imp 426 433
imp 418 434
+ 214 71
+ 436 249
+ 74 251
= 437 438
imp 439 79
all 440
imp 441 79
imp 442 79
all 443
imp 444 79
= 437 252
imp 446 79
all 447
imp 448 79
imp 449 79
all 450
imp 451 79
imp 259 452
imp 445 453
all 454
+ 69 284
+ 74 286
= 456 457
imp 458 79
all 459
imp 460 79
imp 461 79
all 462
imp 463 79
= 456 287
imp 465 79
all 466
imp 467 79
imp 468 79
all 469
imp 470 79
imp 294 471
imp 464 472
all 473
all 474
+ 74 5
spec 120 69 213
spec 475 476 477
spec 455 18 478
spec 435 25 479
+ 262 215
= 481 229
imp 482 79
all 483
imp 484 79
imp 485 79
all 486
imp 487 79
imp 245 488
= 271 438
imp 490 79
all 491
imp 492 79
imp 493 79
all 494
imp 495 79
+ 214 17
+ 497 249
+ 75 251
= 498 499
imp 500 79
all 501
imp 502 79
imp 503 79
all 504
imp 505 79
imp 496 506
all 507
+ 70 284
+ 75 286
= 509 510
imp 511 79
all 512
imp 513 79
imp 514 79
all 515
imp 516 79
imp 464 517
all 518
all 519
spec 203 69 213
spec 520 74 521
spec 508 17 522
spec 489 5 523
mp 192 524 213
mp 409 480 525
+ 74 217
= 216 527
imp 528 79
all 529
imp 530 79
imp 531 79
all 532
imp 533 79
+ 122 215
+ 124 217
= 535 536
imp 537 79
all 538
imp 539 79
imp 540 79
all 541
imp 542 79
imp 534 543
+ 71 249
= 545 438
imp 546 79
all 547
imp 548 79
imp 549 79
all 550
imp 551 79
+ 17 71
+ 553 249
+ 124 251
= 554 555
imp 556 79
all 557
imp 558 79
imp 559 79
all 560
imp 561 79
imp 552 562
all 563
+ 122 284
+ 124 286
= 565 566
imp 567 79
all 568
imp 569 79
imp 570 79
all 571
imp 572 79
imp 464 573
all 574
all 575
spec 136 69 213
spec 576 5 577
spec 564 1 578
spec 544 17 579
mp 173 580 213
mp 401 526 581
intro 582
intro 583
gen 584
gen 585
gen 586
gen 587
gen 588
mp 211 392 589
intro 590
* 162 17
+ 174 592
= 593 402
imp 594 79
all 595
imp 596 79
spec 416 5 213
spec 595 1 213
= 593 1
+ 86 17
+ 71 592
+ 602 74
= 603 1
+ 87 17
+ 69 163
+ 606 74
= 607 1
* 1 71
+ 609 124
= 1 394
= 394 1
+ 124 609
+ 74 69
* 5 162
+ 614 615
= 616 1
+ 609 74
+ 17 618
+ 615 1
+ 74 620
+ 74 1
+ 615 622
= 621 623
+ 69 8
+ 69 1
+ 5 626
= 625 627
all 628
spec 34 17 213
spec 629 609 630
spec 624 74 631
+ 74 609
+ 17 633
+ 69 615
+ 74 635
= 636 622
+ 1 69
= 626 638
spec 15 74 213
spec 639 609 640
refl 634
law 642
subst 637 633 618 641 643
+ 614 1
+ 74 626
= 645 646
+ 69 5
+ 648 1
= 649 625
all 650
spec 23 17 213
spec 651 74 652
spec 647 609 653
subst 617 634 619 644 654
subst 617 619 610 632 655
+ 614 163
= 657 645
* 1 162
= 165 659
spec 59 71 213
spec 660 1 661
refl 125
law 663
subst 658 76 609 662 664
+ 1 163
= 394 666
spec 639 17 640
refl 77
law 669
subst 667 75 124 668 670
subst 612 125 613 665 671
subst 612 613 610 656 672
subst 611 77 610 673 670
+ 618 17
+ 615 69
+ 676 74
= 677 1
+ 609 75
+ 615 393
= 680 620
refl 679
law 682
subst 681 75 124 668 683
+ 676 1
+ 615 626
= 685 686
* 17 214
+ 688 5
+ 689 1
+ 688 8
= 690 691
all 692
spec 23 609 213
spec 693 74 694
spec 687 17 695
subst 678 679 610 684 696
+ 1 74
= 607 698
= 606 1
= 606 626
refl 87
law 702
subst 701 76 609 662 703
subst 700 633 618 641 704
refl 605
law 706
subst 699 87 618 705 707
subst 608 675 610 697 708
subst 608 610 77 674 709
= 603 698
refl 601
law 712
subst 711 86 87 213 713
subst 604 605 77 710 714
* 5 71
+ 716 122
= 1 603
+ 716 69
+ 719 17
* 17 162
+ 721 71
+ 722 74
= 723 1
+ 716 70
+ 721 174
+ 721 1
= 726 727
+ 71 1
+ 1 71
= 729 730
spec 15 69 213
spec 731 17 732
refl 725
law 734
subst 728 70 122 733 735
+ 722 1
+ 721 729
= 737 738
* 74 214
+ 740 5
+ 741 1
+ 740 8
= 742 743
all 744
spec 23 716 213
spec 745 69 746
spec 739 17 747
subst 724 725 717 736 748
= 602 1
+ 69 716
spec 731 716 732
= 602 729
spec 660 5 661
refl 86
law 755
subst 753 72 716 754 756
subst 750 751 719 752 757
subst 711 86 719 758 713
subst 604 720 717 749 759
subst 718 601 717 760 713
+ 122 716
+ 74 71
+ 763 721
= 764 1
+ 17 719
+ 74 727
+ 721 622
= 767 768
spec 629 716 630
spec 769 69 770
+ 17 751
+ 71 721
+ 74 773
= 774 622
refl 772
law 776
subst 775 751 719 752 777
+ 763 1
+ 74 729
= 779 780
spec 651 69 652
spec 781 716 782
subst 765 772 766 778 783
subst 765 766 717 771 784
+ 763 592
= 786 779
refl 123
law 788
subst 787 72 716 754 789
+ 1 592
= 593 791
refl 73
law 793
subst 792 70 122 733 794
subst 600 123 762 790 795
subst 600 762 717 785 796
subst 600 717 601 761 797
subst 600 601 77 715 798
mp 78 599 799
intro 800
mp 597 598 801
intro 802
mp 418 213 803
intro 804
gen 805
mp 90 213 806
intro 807
dne 808
mp 409 213 809
intro 810
gen 811
mp 93 213 812
intro 813
dne 814
intro 815
gen 816
gen 817
gen 818
gen 819
mp 204 591 820
intro 821
+ 228 163
= 823 176
imp 824 79
all 825
imp 826 79
imp 827 79
all 828
imp 829 79
imp 488 245
imp 506 496
all 832
imp 517 464
all 834
all 835
spec 98 69 213
spec 836 74 837
spec 833 17 838
spec 831 1 839
+ 174 165
= 823 841
imp 842 79
all 843
imp 844 79
imp 845 79
all 846
imp 847 79
+ 162 74
+ 849 215
+ 226 217
= 850 851
imp 852 79
all 853
imp 854 79
imp 855 79
all 856
imp 857 79
= 850 218
imp 859 79
all 860
imp 861 79
imp 862 79
all 863
imp 864 79
imp 433 865
imp 858 866
+ 214 69
+ 868 249
= 869 438
imp 870 79
all 871
imp 872 79
imp 873 79
all 874
imp 875 79
= 869 252
imp 877 79
all 878
imp 879 79
imp 880 79
all 881
imp 882 79
imp 259 883
imp 876 884
all 885
spec 475 622 477
spec 886 476 887
spec 867 25 888
+ 17 163
+ 74 165
= 890 891
imp 892 79
all 893
imp 894 79
imp 895 79
all 896
imp 897 79
+ 74 215
+ 69 217
= 899 900
imp 901 79
all 902
imp 903 79
imp 904 79
all 905
imp 906 79
+ 124 215
+ 122 217
= 908 909
imp 910 79
all 911
imp 912 79
imp 913 79
all 914
imp 915 79
imp 907 916
+ 69 249
= 918 438
imp 919 79
all 920
imp 921 79
imp 922 79
all 923
imp 924 79
+ 122 249
= 926 555
imp 927 79
all 928
imp 929 79
imp 930 79
all 931
imp 932 79
imp 925 933
all 934
spec 576 1 577
spec 935 5 936
spec 917 74 937
+ 17 215
= 939 900
imp 940 79
all 941
imp 942 79
imp 943 79
all 944
imp 945 79
imp 225 946
+ 17 249
= 948 438
imp 949 79
all 950
imp 951 79
imp 952 79
all 953
imp 954 79
imp 259 955
all 956
spec 160 69 213
spec 957 5 958
spec 947 1 959
mp 173 960 213
mp 898 938 961
mp 848 889 962
mp 183 963 213
mp 830 840 964
intro 965
intro 966
gen 967
gen 968
gen 969
gen 970
gen 971
mp 199 822 972
intro 973
+ 69 76
= 100 975
imp 976 79
all 977
imp 978 79
imp 979 79
all 980
imp 981 79
+ 71 165
= 606 983
imp 984 79
all 985
imp 986 79
imp 987 79
all 988
imp 989 79
spec 988 1 213
= 141 139
spec 977 5 213
* 71 17
+ 69 994
= 1 995
refl 139
law 997
subst 996 139 141 213 998
mp 992 993 999
intro 1000
mp 979 991 1001
intro 1002
mp 990 213 1003
intro 1004
gen 1005
mp 144 213 1006
intro 1007
dne 1008
mp 982 213 1009
intro 1010
gen 1011
mp 147 213 1012
intro 1013
dne 1014
intro 1015
gen 1016
gen 1017
gen 1018
mp 161 974 1019
intro 1020
+ 763 163
+ 614 165
= 1022 1023
imp 1024 79
all 1025
imp 1026 79
imp 1027 79
all 1028
imp 1029 79
+ 69 162
+ 1031 215
+ 69 71
+ 1033 217
= 1032 1034
imp 1035 79
all 1036
imp 1037 79
imp 1038 79
all 1039
imp 1040 79
= 786 1023
imp 1042 79
all 1043
imp 1044 79
spec 1039 5 213
spec 1043 1 213
= 786 1
+ 17 86
+ 74 602
= 1050 1
+ 17 87
+ 74 606
= 1053 1
= 1 657
= 657 1
subst 1056 613 610 656 665
subst 1055 125 610 1057 664
= 1053 622
refl 1052
law 1060
subst 1059 87 618 705 1061
subst 1054 619 610 632 1062
subst 1054 610 125 1058 1063
= 1050 622
refl 1049
law 1066
subst 1065 86 87 213 1067
subst 1051 1052 125 1064 1068
= 1 1050
subst 1065 86 719 758 1067
subst 1051 766 717 771 1071
subst 1070 1049 717 1072 1067
subst 1048 762 717 785 790
subst 1048 717 1049 1073 1074
subst 1048 1049 125 1069 1075
mp 126 1047 1076
intro 1077
mp 1045 1046 1078
intro 1079
mp 1041 213 1080
intro 1081
gen 1082
mp 90 213 1083
intro 1084
dne 1085
mp 1030 213 1086
intro 1087
gen 1088
mp 93 213 1089
intro 1090
dne 1091
intro 1092
gen 1093
gen 1094
gen 1095
gen 1096
mp 137 1021 1097
intro 1098
= 184 891
imp 1100 79
all 1101
imp 1102 79
imp 1103 79
all 1104
imp 1105 79
= 237 900
imp 1107 79
all 1108
imp 1109 79
imp 1110 79
all 1111
imp 1112 79
+ 71 215
= 1114 900
imp 1115 79
all 1116
imp 1117 79
imp 1118 79
all 1119
+ 71 251
= 271 1121
imp 1122 79
all 1123
imp 1124 79
imp 1125 79
all 1126
imp 1127 79
+ 162 286
= 305 1129
imp 1130 79
all 1131
imp 1132 79
imp 1133 79
all 1134
imp 1135 79
* 248 70
+ 214 1137
= 1138 1121
imp 1139 79
all 1140
imp 1141 79
spec 1134 476 213
* 214 476
+ 162 1144
* 214 25
+ 69 1146
= 1145 1147
spec 1140 25 213
= 1138 1
* 214 74
+ 162 1151
+ 1152 215
* 248 69
+ 214 1154
* 248 17
+ 1155 1156
= 1157 1
* 214 17
+ 71 1159
+ 1160 215
* 248 74
+ 162 1162
+ 1163 1156
= 1164 1
+ 1114 1159
+ 162 1156
+ 1167 1162
= 1168 1
+ 900 1159
+ 545 1162
= 1171 1
* 1 214
+ 688 69
+ 1173 1174
* 248 476
+ 71 1176
= 1 1177
= 1177 1
+ 1173 688
+ 69 1180
* 5 248
* 74 248
+ 1182 1183
+ 71 1184
= 1185 1
+ 69 688
+ 1173 1187
+ 71 1183
+ 1182 1189
+ 1182 1
= 1190 1191
spec 731 688 732
refl 1188
law 1194
subst 1192 1187 1174 1193 1195
+ 71 1191
+ 1182 729
= 1197 1198
+ 162 8
+ 162 1
+ 5 1201
= 1200 1202
all 1203
spec 34 69 213
spec 1204 1173 1205
spec 1199 688 1206
subst 1186 1188 1175 1196 1207
= 1177 729
= 1176 1
* 214 42
+ 5 74
* 248 1212
= 1213 1
+ 217 1159
+ 249 1162
= 1216 1
+ 1173 1159
+ 1182 1162
= 1219 1191
* 1 248
= 251 1221
spec 59 214 213
spec 1222 17 1223
refl 1218
law 1225
subst 1220 1159 688 1224 1226
+ 1 1162
= 1216 1228
spec 1222 1 1223
refl 1215
law 1231
subst 1229 217 1173 1230 1232
subst 1217 1218 1180 1227 1233
* 248 8
+ 249 251
= 1235 1236
* 283 8
+ 284 286
= 1238 1239
all 1240
spec 67 214 213
spec 1241 1 1242
spec 1237 17 1243
subst 1214 1215 1180 1234 1244
= 1176 251
= 622 698
spec 15 17 213
spec 1247 1 1248
refl 1146
law 1250
subst 1246 25 42 1249 1251
subst 1210 1211 1180 1245 1252
refl 1147
law 1254
subst 1209 1146 1180 1253 1255
subst 1179 1181 1175 1208 1256
subst 1178 1147 1175 1257 1255
+ 1173 69
+ 1259 688
+ 1182 71
+ 1261 1183
= 1262 1
+ 1261 1
= 1264 1198
* 17 283
+ 1266 5
+ 1267 1
+ 1266 8
= 1268 1269
all 1270
spec 23 1173 213
spec 1271 69 1272
spec 1265 688 1273
subst 1263 1188 1175 1196 1274
+ 1259 1159
+ 1261 1162
= 1277 1264
refl 1276
law 1279
subst 1278 1159 688 1224 1280
= 1171 1228
= 545 1
+ 69 1173
spec 731 1173 732
= 545 729
refl 900
law 1287
subst 1286 217 1173 1230 1288
subst 1283 1284 1259 1285 1289
refl 1170
law 1291
subst 1282 900 1259 1290 1292
subst 1172 1276 1260 1281 1293
subst 1172 1260 1175 1275 1294
subst 1172 1175 1147 1258 1295
= 1168 1228
refl 1166
law 1298
subst 1297 1114 900 213 1299
subst 1169 1170 1147 1296 1300
* 5 214
+ 688 71
+ 1302 1303
= 1 1168
+ 1302 71
+ 1306 688
* 17 248
+ 1308 162
+ 1309 1183
= 1310 1
+ 71 688
+ 1302 1312
+ 162 1183
+ 1308 1314
+ 1308 1
= 1315 1316
+ 1 162
= 1201 1318
spec 15 71 213
spec 1319 688 1320
refl 1313
law 1322
subst 1317 1312 1303 1321 1323
+ 1309 1
+ 1308 1201
= 1325 1326
* 74 283
+ 1328 5
+ 1329 1
+ 1328 8
= 1330 1331
all 1332
spec 23 1302 213
spec 1333 71 1334
spec 1327 688 1335
subst 1311 1313 1304 1324 1336
+ 1306 1159
+ 1309 1162
= 1339 1325
refl 1338
law 1341
subst 1340 1159 688 1224 1342
= 1167 1
+ 71 1302
spec 1319 1302 1320
= 1167 1201
spec 1222 5 1223
refl 1114
law 1349
subst 1347 215 1302 1348 1350
subst 1344 1345 1306 1346 1351
subst 1297 1114 1306 1352 1299
subst 1169 1338 1307 1343 1353
subst 1169 1307 1304 1337 1354
subst 1305 1166 1304 1355 1299
+ 1303 1302
+ 1183 162
+ 1358 1308
= 1359 1
+ 688 1306
+ 1183 1316
+ 1183 1
+ 1308 1363
= 1362 1364
* 69 283
+ 1366 8
+ 1366 1
+ 5 1368
= 1367 1369
all 1370
spec 34 688 213
spec 1371 1302 1372
spec 1365 71 1373
+ 688 1345
+ 162 1308
+ 1183 1376
= 1377 1363
refl 1375
law 1379
subst 1378 1345 1306 1346 1380
+ 1358 1
+ 1183 1201
= 1382 1383
+ 1366 5
+ 1385 1
= 1386 1367
all 1387
spec 23 688 213
spec 1388 71 1389
spec 1384 1302 1390
subst 1360 1375 1361 1381 1391
subst 1360 1361 1304 1374 1392
+ 1303 215
+ 1358 1156
= 1395 1382
refl 1394
law 1397
subst 1396 215 1302 1348 1398
+ 1 1156
= 1164 1400
= 1163 1
= 1163 1201
refl 1160
law 1404
subst 1403 1159 688 1224 1405
subst 1402 1312 1303 1321 1406
refl 1161
law 1408
subst 1401 1160 1303 1407 1409
subst 1165 1394 1357 1399 1410
subst 1165 1357 1304 1393 1411
subst 1165 1304 1166 1356 1412
subst 1165 1166 1147 1301 1413
= 1157 1400
refl 1153
law 1416
subst 1415 1152 1160 213 1417
subst 1158 1161 1147 1414 1418
+ 740 162
+ 1302 1420
= 1 1157
+ 1420 1302
* 69 248
+ 1424 214
+ 1425 1308
= 1426 1
+ 1302 162
+ 740 1428
+ 1424 1316
+ 1424 1
+ 1308 1431
= 1430 1432
* 71 283
+ 1434 8
+ 1434 1
+ 5 1436
= 1435 1437
all 1438
spec 34 740 213
spec 1439 1302 1440
spec 1433 162 1441
+ 162 1302
+ 740 1443
+ 214 1308
+ 1424 1445
= 1446 1431
+ 214 1
+ 1 214
= 1448 1449
spec 15 162 213
spec 1450 1302 1451
refl 1444
law 1453
subst 1447 1443 1428 1452 1454
+ 1425 1
+ 1424 1448
= 1456 1457
+ 1434 5
+ 1459 1
= 1460 1435
all 1461
spec 23 740 213
spec 1462 162 1463
spec 1458 1302 1464
subst 1427 1444 1429 1455 1465
subst 1427 1429 1421 1442 1466
+ 1420 215
+ 1425 1156
= 1469 1456
refl 1468
law 1471
subst 1470 215 1302 1348 1472
= 1155 1
+ 162 740
spec 1450 740 1451
= 1155 1448
spec 1222 74 1223
refl 1152
law 1479
subst 1477 1151 740 1478 1480
subst 1474 1475 1420 1476 1481
subst 1415 1152 1420 1482 1417
subst 1158 1468 1423 1473 1483
subst 1158 1423 1421 1467 1484
subst 1422 1153 1421 1485 1417
+ 1302 740
+ 162 1487
+ 1308 1424
+ 214 1489
= 1490 1
+ 1302 1475
+ 214 1424
+ 1308 1493
= 1494 1316
refl 1492
law 1496
subst 1495 1475 1420 1476 1497
+ 214 1316
+ 1308 1448
= 1499 1500
+ 248 8
+ 248 1
+ 5 1503
= 1502 1504
all 1505
spec 34 162 213
spec 1506 1302 1507
spec 1501 740 1508
subst 1491 1492 1421 1498 1509
= 1138 1448
= 1137 1
* 214 1212
* 248 122
= 1514 1
+ 215 1151
+ 1156 1154
= 1517 1
+ 1302 1151
+ 1308 1154
= 1520 1316
refl 1519
law 1522
subst 1521 1151 740 1478 1523
+ 1 1154
= 1517 1525
refl 1516
law 1527
subst 1526 215 1302 1348 1528
subst 1518 1519 1487 1524 1529
* 248 25
+ 1156 251
= 1531 1532
spec 1241 5 1242
spec 1533 74 1534
subst 1515 1516 1487 1530 1535
= 1137 251
spec 639 5 640
refl 1144
law 1539
subst 1537 476 1212 1538 1540
subst 1512 1513 1487 1536 1541
refl 1145
law 1543
subst 1511 1144 1487 1542 1544
subst 1150 1488 1421 1510 1545
subst 1150 1421 1153 1486 1546
subst 1150 1153 1147 1419 1547
mp 1148 1149 1548
intro 1549
mp 1142 1143 1550
intro 1551
mp 1136 213 1552
intro 1553
gen 1554
mp 1117 213 1555
intro 1556
dne 1557
mp 1128 213 1558
intro 1559
gen 1560
mp 1120 213 1561
intro 1562
dne 1563
mp 1113 213 1564
intro 1565
gen 1566
mp 90 213 1567
intro 1568
dne 1569
mp 1106 213 1570
intro 1571
gen 1572
mp 93 213 1573
intro 1574
dne 1575
intro 1576
intro 1577
gen 1578
gen 1579
gen 1580
gen 1581
mp 121 1099 1582
intro 1583
= 602 185
imp 1585 79
all 1586
imp 1587 79
spec 243 5 213
spec 1586 1 213
= 1049 1052
+ 1 602
+ 1 606
= 1592 1593
= 602 606
imp 1594 1595
+ 1 1152
= 1597 13
= 1152 5
imp 1598 1599
all 1600
spec 46 86 213
spec 1601 87 1602
spec 1596 17 1603
= 1 1053
subst 1605 1052 610 1063 1061
subst 612 610 1052 1606 673
subst 600 77 1052 1607 213
= 1 593
subst 1609 73 717 797 794
subst 1051 717 73 1610 1072
subst 1051 73 1052 1608 1611
mp 1591 1604 1612
mp 88 1590 1613
intro 1614
mp 1588 1589 1615
intro 1616
mp 245 213 1617
intro 1618
gen 1619
mp 81 213 1620
intro 1621
dne 1622
mp 192 213 1623
intro 1624
gen 1625
mp 84 213 1626
intro 1627
dne 1628
intro 1629
gen 1630
gen 1631
gen 1632
gen 1633
mp 99 1584 1634
intro 1635
s 1
+ 5 1637
* 17 1638
* 17 1637
+ 62 1640
= 1639 1641
imp 65 1642
all 1643
+ 1 0
* 5 1645
* 5 0
+ 52 1647
= 1646 1648
ind 65
+ 5 0
* 17 1651
= 1652 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1656 1657
* 17 0
= 1 1659
mul0 5
law 1661
refl 1647
law 1663
subst 1660 1647 0 1662 1664
refl 1655
law 1666
subst 1658 0 1647 1665 1667
= 1 1656
add0 52
law 1670
subst 1669 1655 52 1671 1667
subst 1654 1655 1648 1668 1672
= 1652 63
add0 1
law 1675
refl 1646
law 1677
subst 1674 1645 1 1676 1678
subst 1653 52 1648 1673 1679
mp 1649 1650 1680
+ 17 6
* 74 1682
= 1683 1
* 17 9
s 18
* 74 1686
= 1687 1
+ 61 17
* 74 18
+ 1690 74
= 1691 1
+ 64 17
* 74 17
* 74 5
+ 1694 1695
+ 1696 74
= 1697 1
+ 63 17
+ 62 1699
+ 1695 74
+ 1694 1701
+ 1694 1
= 1702 1703
* 74 6
= 1 1705
mulS 17 1
law 1707
refl 1640
law 1709
subst 1706 1640 1699 1708 1710
refl 1700
law 1712
subst 1704 1699 1640 1711 1713
+ 1696 1
+ 1695 1
+ 1694 1716
= 1715 1717
* 69 74
+ 1719 5
+ 1720 1
+ 1719 8
= 1721 1722
all 1723
spec 23 62 213
spec 1724 63 1725
spec 1718 17 1726
subst 1698 1700 1641 1714 1727
= 1691 698
refl 1689
law 1730
subst 1729 61 64 213 1731
subst 1692 1693 1641 1728 1732
mulS 17 8
law 1734
subst 1688 1689 1641 1733 1735
* 74 1
= 1683 1737
addS 5 1
law 1739
refl 1639
law 1741
subst 1738 1638 9 1740 1742
subst 1684 1685 1641 1736 1743
intro 1744
gen 1745
mp 1644 1681 1746
gen 1747
gen 1748
mp 68 1636 1749
intro 1750
* 5 1637
* 1637 5
= 1752 1753
imp 58 1754
all 1755
* 1 0
= 1757 48
ind 58
= 1647 1
* 0 5
= 1 1761
spec 49 1 213
refl 48
law 1764
subst 1762 48 0 1763 1765
mul0 1
law 1767
subst 1760 0 48 1766 1768
mp 1758 1759 1769
* 17 6
= 1771 1
+ 52 5
+ 62 17
= 1774 1
+ 57 5
* 6 17
= 1 1777
spec 55 1 213
spec 54 5 1779
refl 1753
law 1781
subst 1778 1753 1776 1780 1782
= 1774 42
refl 1773
law 1785
subst 1784 52 57 213 1786
subst 1775 1776 1753 1783 1787
mulS 5 1
law 1789
subst 1772 1773 1753 1788 1790
intro 1791
gen 1792
mp 1756 1770 1793
gen 1794
mp 60 1751 1795
intro 1796
* 6 1637
+ 1752 1637
= 1798 1799
imp 54 1800
all 1801
* 1637 0
+ 1757 0
= 1803 1804
ind 54
* 6 0
= 1807 1
= 0 1
+ 1647 0
= 1 1810
add0 1757
law 1812
refl 1804
law 1814
subst 1811 1804 1757 1813 1815
= 1 1647
refl 1757
law 1818
subst 1817 1757 0 1768 1819
subst 1809 1757 1804 1816 1820
mul0 1637
law 1822
subst 1808 0 1804 1821 1823
mp 1805 1806 1824
s 17
* 1826 6
= 1827 1
+ 51 6
* 1826 5
+ 1830 1826
= 1831 1
+ 53 6
+ 62 5
+ 1834 1826
= 1835 1
+ 53 5
s 1837
+ 1834 17
s 1839
= 1840 1
+ 1773 1
s 1842
+ 1774 5
s 1844
= 1845 1
+ 1773 1637
+ 1774 6
+ 1 6
= 1848 1849
= 1 1771
refl 1752
law 1852
subst 1851 1752 1773 1790 1853
refl 1847
law 1855
subst 1850 1773 1752 1854 1856
= 1 1848
addS 1773 1
law 1859
subst 1858 1847 1843 1860 1856
subst 1846 1847 1799 1857 1861
= 1840 1637
+ 1834 1
+ 1657 5
= 1864 1865
+ 1694 5
+ 1867 1
+ 1703 5
= 1868 1869
all 1870
spec 29 52 213
spec 1871 1 1872
spec 1866 5 1873
refl 1838
law 1875
subst 1863 1837 1842 1874 1876
subst 1841 1843 1799 1862 1877
addS 53 5
law 1879
subst 1836 1838 1799 1878 1880
+ 1 1826
= 1831 1882
refl 1829
law 1884
subst 1883 51 53 213 1885
subst 1832 1833 1799 1881 1886
mulS 6 1
law 1888
subst 1828 1829 1799 1887 1889
intro 1890
gen 1891
mp 1802 1825 1892
gen 1893
mp 56 1797 1894
intro 1895
* 0 1637
= 1897 0
imp 49 1898
all 1899
* 0 0
= 1901 0
ind 49
mul0 0
law 1904
mp 1902 1903 1905
* 0 6
= 1907 1
+ 48 0
+ 1761 0
= 1910 1
add0 48
law 1912
subst 1911 48 0 213 1913
mulS 0 1
law 1915
subst 1908 1909 0 1914 1916
intro 1917
gen 1918
mp 1900 1906 1919
mp 50 1896 1920
intro 1921
= 622 25
= 74 17
imp 1923 1924
= 626 8
= 69 5
imp 1926 1927
all 1928
spec 40 17 213
spec 1929 5 1930
spec 1925 1 1931
= 476 1
= 1212 1
spec 15 1 213
spec 14 5 1935
subst 1934 13 8 1936 213
subst 1933 42 8 1937 1249
mp 36 1932 1938
intro 1939
gen 1940
gen 1941
gen 1942
mp 47 1922 1943
intro 1944
+ 17 1637
= 1946 1638
imp 1947 37
imp 38 1948
all 1949
= 1651 1645
= 5 1
imp 1951 1952
ind 38
= 17 1
+ 17 0
= 1956 1
subst 1957 1645 1 1676 213
= 1 1956
add0 5
law 1960
refl 1651
law 1962
subst 1959 1651 5 1961 1963
subst 1955 1651 1 1958 1964
intro 1965
mp 1953 1954 1966
s 25
= 1968 9
inj 25 8
law 1970
s 476
= 1972 1
+ 74 6
= 1974 1
subst 1975 1638 9 1740 213
= 1 1974
addS 17 1
law 1978
refl 1946
law 1980
subst 1977 1946 1968 1979 1981
subst 1973 1946 9 1976 1982
mp 1969 1971 1983
mp 36 213 1984
intro 1985
intro 1986
gen 1987
mp 1950 1967 1988
gen 1989
gen 1990
mp 41 1945 1991
intro 1992
+ 74 18
= 1994 1
+ 75 5
= 1996 1
+ 5 17
+ 1998 1
+ 124 1
+ 17 622
= 2000 2001
+ 476 1
+ 74 8
= 2003 2004
all 2005
spec 23 5 213
spec 2006 17 2007
spec 2002 1 2008
= 1996 13
spec 1247 5 1248
refl 19
law 2012
subst 2010 18 1998 2011 2013
subst 1997 1999 31 2009 2014
= 1 1996
+ 75 1
+ 74 25
= 2017 2018
spec 651 5 652
spec 2019 1 2020
subst 2016 19 20 2021 2013
subst 1995 19 31 2015 2022
gen 2023
gen 2024
gen 2025
mp 35 1993 2026
intro 2027
+ 17 13
+ 476 17
= 1 2030
spec 651 1 652
spec 2005 5 2032
refl 26
law 2034
subst 2031 26 2029 2033 2035
= 1994 622
= 25 42
spec 15 5 213
spec 2038 1 2039
refl 20
law 2041
subst 2037 8 13 2040 2042
subst 1995 2029 26 2036 2043
subst 1997 20 26 2044 2021
gen 2045
gen 2046
gen 2047
mp 30 2028 2048
intro 2049
+ 18 1637
+ 17 1638
= 2051 2052
imp 21 2053
all 2054
+ 8 0
+ 5 1645
= 2056 2057
ind 21
+ 18 0
= 2060 1
= 18 25
= 1 1651
refl 1645
law 2064
subst 2063 1645 1 1676 2065
refl 8
law 2067
subst 2062 1 1645 2066 2068
add0 8
law 2070
subst 2061 8 2057 2069 2071
mp 2058 2059 2072
+ 75 6
= 2074 1
s 19
s 1996
= 2077 1
s 20
s 1994
= 2080 1
+ 17 9
+ 74 1686
= 2083 622
= 1 1682
refl 1638
law 2086
subst 2085 1638 9 1740 2087
refl 2082
law 2089
subst 2084 9 1638 2088 2090
= 1 2083
addS 17 8
law 2093
subst 2092 2082 2079 2094 2090
subst 2081 2082 2052 2091 2095
= 2077 1637
refl 2076
law 2098
subst 2097 19 20 213 2099
subst 2078 2079 2052 2096 2100
addS 18 1
law 2102
subst 2075 2076 2052 2101 2103
intro 2104
gen 2105
mp 2055 2073 2106
gen 2107
gen 2108
mp 24 2050 2109
intro 2110
+ 1637 5
= 1638 2112
imp 14 2113
all 2114
= 1645 2
ind 14
= 1651 1
+ 0 5
= 1 2119
spec 3 1 213
refl 2
law 2122
subst 2120 2 1 2121 2123
subst 2118 1 2 2124 1676
mp 2116 2117 2125
= 1682 1
= 1686 1
s 13
+ 6 17
= 1 2130
spec 11 1 213
spec 10 5 2132
refl 2112
law 2134
subst 2131 2112 2129 2133 2135
= 1686 1637
refl 9
law 2138
subst 2137 8 13 213 2139
subst 2128 2129 2112 2136 2140
subst 2127 9 2112 2141 1740
intro 2142
gen 2143
mp 2115 2126 2144
gen 2145
mp 16 2111 2146
intro 2147
+ 6 1637
s 1638
= 2149 2150
imp 10 2151
all 2152
+ 1637 0
s 1645
= 2154 2155
ind 10
+ 6 0
= 2158 1
= 6 1637
refl 1637
law 2161
subst 2160 1 1645 2066 2162
add0 1637
law 2164
subst 2159 1637 2155 2163 2165
mp 2156 2157 2166
+ 1826 6
= 2168 1
s 7
+ 1826 5
s 2171
= 2172 1
s 9
s 1686
= 2175 1637
refl 2174
law 2177
subst 2176 9 1638 2088 2178
= 2172 1637
refl 2170
law 2181
subst 2180 7 9 213 2182
subst 2173 2174 2150 2179 2183
addS 6 1
law 2185
subst 2169 2170 2150 2184 2186
intro 2187
gen 2188
mp 2153 2167 2189
gen 2190
mp 12 2148 2191
intro 2192
+ 0 1637
= 2194 1637
imp 3 2195
all 2196
+ 0 0
= 2198 0
ind 3
add0 0
law 2201
mp 2199 2200 2202
+ 0 6
= 2204 1
s 2
s 2119
= 2207 1637
refl 2206
law 2209
subst 2208 2 1 213 2210
addS 0 1
law 2212
subst 2205 2206 1637 2211 2213
intro 2214
gen 2215
mp 2197 2203 2216
mp 4 2193 2217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))))))))))) :=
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
