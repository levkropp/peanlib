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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
+ 5 1
v n0
* 1 7
+ 6 8
= 4 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
+ 5 8
= 4 18
imp 19 11
all 20
imp 21 11
imp 22 11
all 23
imp 24 11
imp 17 25
imp 25 17
imp 27 11
imp 26 28
imp 29 11
all 30
all 31
all 32"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n4
v n5
* 62 5
+ 61 63
v n3
* 62 1
+ 65 66
= 64 67
bot
imp 68 69
all 70
imp 71 69
imp 72 69
all 73
imp 74 69
+ 65 63
+ 17 66
= 76 77
imp 78 69
all 79
imp 80 69
imp 81 69
all 82
imp 83 69
= 64 77
imp 85 69
all 86
imp 87 69
imp 88 69
all 89
imp 90 69
imp 84 91
imp 75 92
all 93
all 94
all 95
all 96
* 61 5
+ 65 98
* 61 1
+ 17 100
= 99 101
imp 102 69
all 103
imp 104 69
imp 105 69
all 106
imp 107 69
+ 17 98
+ 65 100
= 109 110
imp 111 69
all 112
imp 113 69
imp 114 69
all 115
imp 116 69
imp 108 117
all 118
all 119
all 120
+ 17 61
+ 122 100
= 99 123
imp 124 69
all 125
imp 126 69
imp 127 69
all 128
imp 129 69
imp 108 130
imp 130 108
hyp
+ 122 98
= 134 101
imp 135 69
all 136
imp 137 69
imp 138 69
all 139
imp 140 69
+ 65 62
+ 142 66
= 64 143
imp 144 69
all 145
imp 146 69
imp 147 69
all 148
imp 149 69
+ 142 63
= 151 77
imp 152 69
all 153
imp 154 69
imp 155 69
all 156
imp 157 69
imp 158 91
imp 150 159
v n6
* 161 5
+ 62 162
* 161 1
+ 65 164
= 163 165
imp 166 69
all 167
imp 168 69
imp 169 69
all 170
imp 171 69
+ 65 162
+ 17 164
= 173 174
imp 175 69
all 176
imp 177 69
imp 178 69
all 179
imp 180 69
= 163 174
imp 182 69
all 183
imp 184 69
imp 185 69
all 186
imp 187 69
imp 181 188
imp 172 189
all 190
+ 1 17
v n7
* 193 5
+ 61 194
* 193 1
+ 65 196
= 195 197
imp 198 69
all 199
imp 200 69
imp 201 69
all 202
imp 203 69
+ 65 194
+ 17 196
= 205 206
imp 207 69
all 208
imp 209 69
imp 210 69
all 211
imp 212 69
= 195 206
imp 214 69
all 215
imp 216 69
imp 217 69
all 218
imp 219 69
imp 213 220
imp 204 221
all 222
all 223
spec 96 17 133
spec 224 5 225
spec 191 192 226
spec 160 1 227
mp 130 228 133
+ 5 65
* 65 0
+ 230 231
* 65 1
+ 5 233
= 232 234
imp 235 69
all 236
imp 237 69
spec 139 0 133
* 17 0
+ 192 240
* 17 39
+ 1 242
= 241 243
spec 236 39 133
= 232 1
* 65 39
+ 5 247
= 1 248
= 248 8
spec 41 17 133
refl 243
law 252
subst 250 242 17 251 253
subst 249 243 192 254 253
+ 192 0
add0 192
law 257
+ 230 1
= 232 259
mul0 17
law 261
refl 241
law 263
subst 260 240 0 262 264
subst 246 256 192 258 265
subst 246 192 243 255 266
mp 244 245 267
intro 268
mp 238 239 269
intro 270
mp 141 229 271
intro 272
mp 132 133 273
= 109 123
imp 275 69
all 276
imp 277 69
imp 278 69
all 279
imp 280 69
spec 191 1 226
spec 93 192 282
mp 108 283 133
+ 17 63
= 285 143
imp 286 69
all 287
imp 288 69
imp 289 69
all 290
imp 291 69
imp 158 292
+ 17 162
= 294 165
imp 295 69
all 296
imp 297 69
imp 298 69
all 299
imp 300 69
imp 181 301
all 302
spec 120 17 133
spec 303 192 304
spec 293 1 305
mp 141 306 271
mp 281 284 307
intro 308
mp 131 274 309
intro 310
gen 311
gen 312
gen 313
intro 314
+ 61 66
= 76 316
imp 317 69
all 318
imp 319 69
imp 320 69
all 321
imp 322 69
+ 61 162
+ 62 164
= 324 325
imp 326 69
all 327
imp 328 69
imp 329 69
all 330
imp 331 69
spec 330 1 133
= 101 99
spec 318 5 133
* 62 17
+ 61 336
= 1 337
refl 99
law 339
subst 338 99 101 133 340
mp 334 335 341
intro 342
mp 320 333 343
intro 344
mp 332 133 345
intro 346
gen 347
mp 104 133 348
intro 349
dne 350
mp 323 133 351
intro 352
gen 353
mp 107 133 354
intro 355
dne 356
intro 357
gen 358
gen 359
gen 360
mp 121 315 361
intro 362
+ 161 194
+ 61 196
= 364 365
imp 366 69
all 367
imp 368 69
imp 369 69
all 370
imp 371 69
+ 62 194
= 373 365
imp 374 69
all 375
imp 376 69
imp 377 69
all 378
v n8
* 380 5
+ 193 381
* 380 1
+ 62 383
= 382 384
imp 385 69
all 386
imp 387 69
imp 388 69
all 389
imp 390 69
v n9
* 392 5
+ 380 393
* 392 1
+ 161 395
= 394 396
imp 397 69
all 398
imp 399 69
imp 400 69
all 401
imp 402 69
+ 61 17
* 380 404
+ 193 405
= 406 384
imp 407 69
all 408
imp 409 69
+ 65 5
spec 401 411 133
* 193 411
+ 161 413
* 193 25
+ 61 415
= 414 416
spec 408 25 133
= 406 1
* 193 65
+ 161 420
+ 421 194
* 380 61
+ 193 423
* 380 17
+ 424 425
= 426 1
* 193 17
+ 62 428
+ 429 194
* 380 65
+ 161 431
+ 432 425
= 433 1
+ 373 428
+ 161 425
+ 436 431
= 437 1
+ 365 428
+ 62 381
+ 440 431
= 441 1
* 1 193
* 17 193
+ 444 61
+ 443 445
* 380 411
+ 62 447
= 1 448
= 448 1
+ 443 444
+ 61 451
* 5 380
* 65 380
+ 453 454
+ 62 455
= 456 1
+ 61 444
+ 443 458
+ 62 454
+ 453 460
+ 453 1
= 461 462
+ 62 1
+ 1 62
= 464 465
spec 15 61 133
spec 466 444 467
refl 459
law 469
subst 463 458 445 468 470
+ 62 462
+ 453 464
= 472 473
+ 161 8
+ 161 1
+ 5 476
= 475 477
all 478
spec 34 61 133
spec 479 443 480
spec 474 444 481
subst 457 459 446 471 482
= 448 464
= 447 1
* 193 192
* 380 230
= 487 1
+ 196 428
+ 381 431
= 490 1
+ 443 428
+ 453 431
= 493 462
* 1 380
= 383 495
spec 51 193 133
spec 496 17 497
refl 492
law 499
subst 494 428 444 498 500
+ 1 431
= 490 502
spec 496 1 497
refl 489
law 505
subst 503 196 443 504 506
subst 491 492 451 501 507
* 380 8
+ 381 383
= 509 510
* 392 8
+ 393 395
= 512 513
all 514
spec 59 193 133
spec 515 1 516
spec 511 17 517
subst 488 489 451 508 518
= 447 383
+ 65 1
+ 1 65
= 521 522
spec 15 17 133
spec 523 1 524
refl 415
law 526
subst 520 25 192 525 527
subst 485 486 451 519 528
refl 416
law 530
subst 484 415 451 529 531
subst 450 452 446 483 532
subst 449 416 446 533 531
+ 443 61
+ 535 444
+ 453 62
+ 537 454
= 538 1
+ 537 1
= 540 473
* 17 392
+ 542 5
+ 543 1
+ 542 8
= 544 545
all 546
spec 23 443 133
spec 547 61 548
spec 541 444 549
subst 539 459 446 471 550
+ 535 428
+ 537 431
= 553 540
refl 552
law 555
subst 554 428 444 498 556
= 441 502
= 440 1
+ 61 443
spec 466 443 467
= 440 464
refl 365
law 563
subst 562 196 443 504 564
subst 559 560 535 561 565
refl 439
law 567
subst 558 365 535 566 568
subst 442 552 536 557 569
subst 442 536 446 551 570
subst 442 446 416 534 571
= 437 502
refl 435
law 574
subst 573 373 365 133 575
subst 438 439 416 572 576
* 5 193
+ 444 62
+ 578 579
= 1 437
+ 578 62
+ 582 444
* 17 380
+ 584 161
+ 585 454
= 586 1
+ 62 444
+ 578 588
+ 161 454
+ 584 590
+ 584 1
= 591 592
+ 1 161
= 476 594
spec 15 62 133
spec 595 444 596
refl 589
law 598
subst 593 588 579 597 599
+ 585 1
+ 584 476
= 601 602
* 65 392
+ 604 5
+ 605 1
+ 604 8
= 606 607
all 608
spec 23 578 133
spec 609 62 610
spec 603 444 611
subst 587 589 580 600 612
+ 582 428
+ 585 431
= 615 601
refl 614
law 617
subst 616 428 444 498 618
= 436 1
+ 62 578
spec 595 578 596
= 436 476
spec 496 5 497
refl 373
law 625
subst 623 194 578 624 626
subst 620 621 582 622 627
subst 573 373 582 628 575
subst 438 614 583 619 629
subst 438 583 580 613 630
subst 581 435 580 631 575
+ 579 578
+ 454 161
+ 634 584
= 635 1
+ 444 582
+ 454 592
+ 454 1
+ 584 639
= 638 640
* 61 392
+ 642 8
+ 642 1
+ 5 644
= 643 645
all 646
spec 34 444 133
spec 647 578 648
spec 641 62 649
+ 444 621
+ 161 584
+ 454 652
= 653 639
refl 651
law 655
subst 654 621 582 622 656
+ 634 1
+ 454 476
= 658 659
+ 642 5
+ 661 1
= 662 643
all 663
spec 23 444 133
spec 664 62 665
spec 660 578 666
subst 636 651 637 657 667
subst 636 637 580 650 668
+ 579 194
+ 634 425
= 671 658
refl 670
law 673
subst 672 194 578 624 674
+ 1 425
= 433 676
= 432 1
= 432 476
refl 429
law 680
subst 679 428 444 498 681
subst 678 588 579 597 682
refl 430
law 684
subst 677 429 579 683 685
subst 434 670 633 675 686
subst 434 633 580 669 687
subst 434 580 435 632 688
subst 434 435 416 577 689
= 426 676
refl 422
law 692
subst 691 421 429 133 693
subst 427 430 416 690 694
* 65 193
+ 696 161
+ 578 697
= 1 426
+ 697 578
* 61 380
+ 701 193
+ 702 584
= 703 1
+ 578 161
+ 696 705
+ 701 592
+ 701 1
+ 584 708
= 707 709
* 62 392
+ 711 8
+ 711 1
+ 5 713
= 712 714
all 715
spec 34 696 133
spec 716 578 717
spec 710 161 718
+ 161 578
+ 696 720
+ 193 584
+ 701 722
= 723 708
+ 193 1
+ 1 193
= 725 726
spec 15 161 133
spec 727 578 728
refl 721
law 730
subst 724 720 705 729 731
+ 702 1
+ 701 725
= 733 734
+ 711 5
+ 736 1
= 737 712
all 738
spec 23 696 133
spec 739 161 740
spec 735 578 741
subst 704 721 706 732 742
subst 704 706 698 719 743
+ 697 194
+ 702 425
= 746 733
refl 745
law 748
subst 747 194 578 624 749
= 424 1
+ 161 696
spec 727 696 728
= 424 725
spec 496 65 497
refl 421
law 756
subst 754 420 696 755 757
subst 751 752 697 753 758
subst 691 421 697 759 693
subst 427 745 700 750 760
subst 427 700 698 744 761
subst 699 422 698 762 693
+ 578 696
+ 161 764
+ 584 701
+ 193 766
= 767 1
+ 578 752
+ 193 701
+ 584 770
= 771 592
refl 769
law 773
subst 772 752 697 753 774
+ 193 592
+ 584 725
= 776 777
+ 380 8
+ 380 1
+ 5 780
= 779 781
all 782
spec 34 161 133
spec 783 578 784
spec 778 696 785
subst 768 769 698 775 786
= 406 725
= 405 1
* 193 230
* 380 122
= 791 1
+ 194 420
+ 425 423
= 794 1
+ 578 420
+ 584 423
= 797 592
refl 796
law 799
subst 798 420 696 755 800
+ 1 423
= 794 802
refl 793
law 804
subst 803 194 578 624 805
subst 795 796 764 801 806
* 380 25
+ 425 383
= 808 809
spec 515 5 516
spec 810 65 811
subst 792 793 764 807 812
= 405 383
+ 61 1
+ 1 61
= 815 816
spec 15 65 133
spec 817 5 818
refl 413
law 820
subst 814 411 230 819 821
subst 789 790 764 813 822
refl 414
law 824
subst 788 413 764 823 825
subst 419 765 698 787 826
subst 419 698 422 763 827
subst 419 422 416 695 828
mp 417 418 829
intro 830
mp 410 412 831
intro 832
mp 403 133 833
intro 834
gen 835
mp 376 133 836
intro 837
dne 838
mp 391 133 839
intro 840
gen 841
mp 379 133 842
intro 843
dne 844
mp 372 133 845
intro 846
gen 847
mp 71 133 848
intro 849
dne 850
mp 172 133 851
intro 852
gen 853
mp 74 133 854
intro 855
dne 856
intro 857
intro 858
gen 859
gen 860
gen 861
gen 862
mp 97 363 863
intro 864
s 1
+ 5 866
* 17 867
* 17 866
+ 54 869
= 868 870
imp 57 871
all 872
+ 1 0
* 5 874
* 5 0
+ 44 876
= 875 877
ind 57
+ 5 0
* 17 880
= 881 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 885 886
= 1 240
mul0 5
law 889
refl 876
law 891
subst 888 876 0 890 892
refl 884
law 894
subst 887 0 876 893 895
= 1 885
add0 44
law 898
subst 897 884 44 899 895
subst 883 884 877 896 900
= 881 55
add0 1
law 903
refl 875
law 905
subst 902 874 1 904 906
subst 882 44 877 901 907
mp 878 879 908
+ 17 6
* 65 910
= 911 1
* 17 9
s 18
* 65 914
= 915 1
+ 53 17
* 65 18
+ 918 65
= 919 1
+ 56 17
* 65 17
* 65 5
+ 922 923
+ 924 65
= 925 1
+ 55 17
+ 54 927
+ 923 65
+ 922 929
+ 922 1
= 930 931
* 65 6
= 1 933
mulS 17 1
law 935
refl 869
law 937
subst 934 869 927 936 938
refl 928
law 940
subst 932 927 869 939 941
+ 924 1
+ 923 1
+ 922 944
= 943 945
* 61 65
+ 947 5
+ 948 1
+ 947 8
= 949 950
all 951
spec 23 54 133
spec 952 55 953
spec 946 17 954
subst 926 928 870 942 955
= 919 522
refl 917
law 958
subst 957 53 56 133 959
subst 920 921 870 956 960
mulS 17 8
law 962
subst 916 917 870 961 963
= 911 233
addS 5 1
law 966
refl 868
law 968
subst 965 867 9 967 969
subst 912 913 870 964 970
intro 971
gen 972
mp 873 909 973
gen 974
gen 975
mp 60 865 976
intro 977
* 5 866
* 866 5
= 979 980
imp 50 981
all 982
* 1 0
= 984 36
ind 50
= 876 1
* 0 5
= 1 988
spec 37 1 133
refl 36
law 991
subst 989 36 0 990 992
mul0 1
law 994
subst 987 0 36 993 995
mp 985 986 996
* 17 6
= 998 1
+ 44 5
+ 54 17
= 1001 1
+ 49 5
* 6 17
= 1 1004
spec 47 1 133
spec 46 5 1006
refl 980
law 1008
subst 1005 980 1003 1007 1009
= 1001 192
refl 1000
law 1012
subst 1011 44 49 133 1013
subst 1002 1003 980 1010 1014
mulS 5 1
law 1016
subst 999 1000 980 1015 1017
intro 1018
gen 1019
mp 983 997 1020
gen 1021
mp 52 978 1022
intro 1023
* 6 866
+ 979 866
= 1025 1026
imp 46 1027
all 1028
* 866 0
+ 984 0
= 1030 1031
ind 46
* 6 0
= 1034 1
= 0 1
+ 876 0
= 1 1037
add0 984
law 1039
refl 1031
law 1041
subst 1038 1031 984 1040 1042
= 1 876
refl 984
law 1045
subst 1044 984 0 995 1046
subst 1036 984 1031 1043 1047
mul0 866
law 1049
subst 1035 0 1031 1048 1050
mp 1032 1033 1051
s 17
* 1053 6
= 1054 1
+ 43 6
* 1053 5
+ 1057 1053
= 1058 1
+ 45 6
+ 54 5
+ 1061 1053
= 1062 1
+ 45 5
s 1064
+ 1061 17
s 1066
= 1067 1
+ 1000 1
s 1069
+ 1001 5
s 1071
= 1072 1
+ 1000 866
+ 1001 6
+ 1 6
= 1075 1076
= 1 998
refl 979
law 1079
subst 1078 979 1000 1017 1080
refl 1074
law 1082
subst 1077 1000 979 1081 1083
= 1 1075
addS 1000 1
law 1086
subst 1085 1074 1070 1087 1083
subst 1073 1074 1026 1084 1088
= 1067 866
+ 1061 1
+ 886 5
= 1091 1092
+ 922 5
+ 1094 1
+ 931 5
= 1095 1096
all 1097
spec 29 44 133
spec 1098 1 1099
spec 1093 5 1100
refl 1065
law 1102
subst 1090 1064 1069 1101 1103
subst 1068 1070 1026 1089 1104
addS 45 5
law 1106
subst 1063 1065 1026 1105 1107
+ 1 1053
= 1058 1109
refl 1056
law 1111
subst 1110 43 45 133 1112
subst 1059 1060 1026 1108 1113
mulS 6 1
law 1115
subst 1055 1056 1026 1114 1116
intro 1117
gen 1118
mp 1029 1052 1119
gen 1120
mp 48 1024 1121
intro 1122
* 5 39
= 1124 1
+ 984 1
+ 876 5
= 1127 1
spec 3 1 133
= 1127 13
refl 1126
law 1131
subst 1130 984 0 995 1132
subst 1128 2 1 1129 1133
mulS 1 0
law 1135
subst 1125 1126 1 1134 1136
gen 1137
mp 42 1123 1138
intro 1139
* 0 866
= 1141 0
imp 37 1142
all 1143
* 0 0
= 1145 0
ind 37
mul0 0
law 1148
mp 1146 1147 1149
* 0 6
= 1151 1
+ 36 0
+ 988 0
= 1154 1
add0 36
law 1156
subst 1155 36 0 133 1157
mulS 0 1
law 1159
subst 1152 1153 0 1158 1160
intro 1161
gen 1162
mp 1144 1150 1163
mp 38 1140 1164
intro 1165
+ 65 18
= 1167 1
+ 65 17
+ 1169 5
= 1170 1
+ 5 17
+ 1172 1
+ 17 65
+ 1174 1
+ 17 521
= 1175 1176
+ 411 1
+ 65 8
= 1178 1179
all 1180
spec 23 5 133
spec 1181 17 1182
spec 1177 1 1183
= 1170 13
spec 523 5 524
refl 19
law 1187
subst 1185 18 1172 1186 1188
subst 1171 1173 31 1184 1189
= 1 1170
+ 1169 1
+ 65 25
= 1192 1193
+ 61 5
+ 1195 1
+ 61 8
= 1196 1197
all 1198
spec 23 17 133
spec 1199 5 1200
spec 1194 1 1201
subst 1191 19 20 1202 1188
subst 1168 19 31 1190 1203
gen 1204
gen 1205
gen 1206
mp 35 1166 1207
intro 1208
+ 17 13
+ 411 17
= 1 1211
spec 1199 1 1200
spec 1180 5 1213
refl 26
law 1215
subst 1212 26 1210 1214 1216
= 1167 521
= 25 192
spec 15 5 133
spec 1219 1 1220
refl 20
law 1222
subst 1218 8 13 1221 1223
subst 1168 1210 26 1217 1224
subst 1171 20 26 1225 1202
gen 1226
gen 1227
gen 1228
mp 30 1209 1229
intro 1230
+ 18 866
+ 17 867
= 1232 1233
imp 21 1234
all 1235
+ 8 0
+ 5 874
= 1237 1238
ind 21
+ 18 0
= 1241 1
= 18 25
= 1 880
refl 874
law 1245
subst 1244 874 1 904 1246
refl 8
law 1248
subst 1243 1 874 1247 1249
add0 8
law 1251
subst 1242 8 1238 1250 1252
mp 1239 1240 1253
+ 1169 6
= 1255 1
s 19
s 1170
= 1258 1
s 20
s 1167
= 1261 1
+ 17 9
+ 65 914
= 1264 521
= 1 910
refl 867
law 1267
subst 1266 867 9 967 1268
refl 1263
law 1270
subst 1265 9 867 1269 1271
= 1 1264
addS 17 8
law 1274
subst 1273 1263 1260 1275 1271
subst 1262 1263 1233 1272 1276
= 1258 866
refl 1257
law 1279
subst 1278 19 20 133 1280
subst 1259 1260 1233 1277 1281
addS 18 1
law 1283
subst 1256 1257 1233 1282 1284
intro 1285
gen 1286
mp 1236 1254 1287
gen 1288
gen 1289
mp 24 1231 1290
intro 1291
+ 866 5
= 867 1293
imp 14 1294
all 1295
= 874 2
ind 14
= 880 1
+ 0 5
= 1 1300
refl 2
law 1302
subst 1301 2 1 1129 1303
subst 1299 1 2 1304 904
mp 1297 1298 1305
= 910 1
= 914 1
s 13
+ 6 17
= 1 1310
spec 11 1 133
spec 10 5 1312
refl 1293
law 1314
subst 1311 1293 1309 1313 1315
= 914 866
refl 9
law 1318
subst 1317 8 13 133 1319
subst 1308 1309 1293 1316 1320
subst 1307 9 1293 1321 967
intro 1322
gen 1323
mp 1296 1306 1324
gen 1325
mp 16 1292 1326
intro 1327
+ 6 866
s 867
= 1329 1330
imp 10 1331
all 1332
+ 866 0
s 874
= 1334 1335
ind 10
+ 6 0
= 1338 1
= 6 866
refl 866
law 1341
subst 1340 1 874 1247 1342
add0 866
law 1344
subst 1339 866 1335 1343 1345
mp 1336 1337 1346
+ 1053 6
= 1348 1
s 7
+ 1053 5
s 1351
= 1352 1
s 9
s 914
= 1355 866
refl 1354
law 1357
subst 1356 9 867 1269 1358
= 1352 866
refl 1350
law 1361
subst 1360 7 9 133 1362
subst 1353 1354 1330 1359 1363
addS 6 1
law 1365
subst 1349 1350 1330 1364 1366
intro 1367
gen 1368
mp 1333 1347 1369
gen 1370
mp 12 1328 1371
intro 1372
+ 0 866
= 1374 866
imp 3 1375
all 1376
+ 0 0
= 1378 0
ind 3
add0 0
law 1381
mp 1379 1380 1382
+ 0 6
= 1384 1
s 2
s 1300
= 1387 866
refl 1386
law 1389
subst 1388 2 1 133 1390
addS 0 1
law 1392
subst 1385 1386 866 1391 1393
intro 1394
gen 1395
mp 1377 1383 1396
mp 4 1373 1397"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n2 + n0) + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n2 + n0) + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n2 + n0) + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n2 + n0) + (n0 * n4)))))))))) :=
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
