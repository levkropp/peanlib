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
imp 16 39
all 40
all 41
all 42
all 43
all 44"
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
+ 71 17
v n6
* 163 5
+ 162 164
* 163 1
+ 70 166
= 165 167
imp 168 79
all 169
imp 170 79
imp 171 79
all 172
imp 173 79
+ 163 17
v n7
* 176 5
+ 175 177
* 176 1
+ 162 179
= 178 180
imp 181 79
all 182
imp 183 79
imp 184 79
all 185
imp 186 79
+ 163 177
+ 71 179
= 188 189
imp 190 79
all 191
imp 192 79
imp 193 79
all 194
imp 195 79
imp 187 196
+ 176 17
v n8
* 199 5
+ 198 200
* 199 1
+ 75 202
= 201 203
imp 204 79
all 205
imp 206 79
imp 207 79
all 208
imp 209 79
+ 176 200
+ 74 202
= 211 212
imp 213 79
all 214
imp 215 79
imp 216 79
all 217
imp 218 79
imp 210 219
all 220
v n9
* 222 5
+ 70 223
* 222 1
+ 75 225
= 224 226
imp 227 79
all 228
imp 229 79
imp 230 79
all 231
imp 232 79
+ 69 223
+ 74 225
= 234 235
imp 236 79
all 237
imp 238 79
imp 239 79
all 240
imp 241 79
imp 233 242
all 243
all 244
hyp
spec 98 69 246
spec 245 74 247
spec 221 17 248
spec 197 1 249
+ 71 74
+ 251 164
= 252 167
imp 253 79
all 254
imp 255 79
imp 256 79
all 257
imp 258 79
+ 251 166
= 165 260
imp 261 79
all 262
imp 263 79
imp 264 79
all 265
imp 266 79
+ 163 74
+ 268 177
+ 163 69
+ 270 179
= 269 271
imp 272 79
all 273
imp 274 79
imp 275 79
all 276
imp 277 79
+ 270 177
+ 17 179
= 279 280
imp 281 79
all 282
imp 283 79
imp 284 79
all 285
imp 286 79
= 269 280
imp 288 79
all 289
imp 290 79
imp 291 79
all 292
imp 293 79
imp 287 294
imp 278 295
+ 176 69
+ 297 200
= 298 212
imp 299 79
all 300
imp 301 79
imp 302 79
all 303
imp 304 79
+ 74 200
+ 17 202
= 306 307
imp 308 79
all 309
imp 310 79
imp 311 79
all 312
imp 313 79
= 298 307
imp 315 79
all 316
imp 317 79
imp 318 79
all 319
imp 320 79
imp 314 321
imp 305 322
all 323
+ 74 5
+ 74 223
+ 17 225
= 326 327
imp 328 79
all 329
imp 330 79
imp 331 79
all 332
imp 333 79
= 234 327
imp 335 79
all 336
imp 337 79
imp 338 79
all 339
imp 340 79
imp 334 341
imp 242 342
all 343
all 344
+ 74 1
spec 120 69 246
spec 345 346 347
spec 324 325 348
spec 296 25 349
+ 17 164
+ 74 166
= 351 352
imp 353 79
all 354
imp 355 79
imp 356 79
all 357
imp 358 79
+ 74 177
+ 69 179
= 360 361
imp 362 79
all 363
imp 364 79
imp 365 79
all 366
imp 367 79
+ 124 177
+ 122 179
= 369 370
imp 371 79
all 372
imp 373 79
imp 374 79
all 375
imp 376 79
imp 368 377
+ 69 200
= 379 212
imp 380 79
all 381
imp 382 79
imp 383 79
all 384
imp 385 79
+ 122 200
+ 124 202
= 387 388
imp 389 79
all 390
imp 391 79
imp 392 79
all 393
imp 394 79
imp 386 395
all 396
+ 122 223
+ 124 225
= 398 399
imp 400 79
all 401
imp 402 79
imp 403 79
all 404
imp 405 79
imp 242 406
all 407
all 408
spec 136 69 246
spec 409 1 410
spec 397 5 411
spec 378 74 412
+ 74 164
+ 17 166
= 414 415
imp 416 79
all 417
imp 418 79
imp 419 79
all 420
imp 421 79
+ 69 177
= 423 280
imp 424 79
all 425
imp 426 79
imp 427 79
all 428
imp 429 79
+ 17 177
= 431 361
imp 432 79
all 433
imp 434 79
imp 435 79
all 436
imp 437 79
imp 430 438
+ 17 200
= 440 212
imp 441 79
all 442
imp 443 79
imp 444 79
all 445
imp 446 79
imp 314 447
all 448
spec 160 69 246
spec 449 5 450
spec 439 1 451
mp 422 452 246
mp 359 413 453
mp 267 350 454
mp 259 455 246
mp 174 250 456
intro 457
intro 458
gen 459
gen 460
gen 461
gen 462
gen 463
intro 464
+ 69 76
= 100 466
imp 467 79
all 468
imp 469 79
imp 470 79
all 471
imp 472 79
+ 69 164
+ 71 166
= 474 475
imp 476 79
all 477
imp 478 79
imp 479 79
all 480
imp 481 79
spec 480 1 246
= 141 139
spec 468 5 246
* 71 17
+ 69 486
= 1 487
refl 139
law 489
subst 488 139 141 246 490
mp 484 485 491
intro 492
mp 470 483 493
intro 494
mp 482 246 495
intro 496
gen 497
mp 144 246 498
intro 499
dne 500
mp 473 246 501
intro 502
gen 503
mp 147 246 504
intro 505
dne 506
intro 507
gen 508
gen 509
gen 510
mp 161 465 511
intro 512
+ 74 71
+ 514 164
+ 74 69
+ 516 166
= 515 517
imp 518 79
all 519
imp 520 79
imp 521 79
all 522
imp 523 79
+ 69 163
+ 525 177
+ 69 71
+ 527 179
= 526 528
imp 529 79
all 530
imp 531 79
imp 532 79
all 533
imp 534 79
* 163 17
+ 514 536
= 537 517
imp 538 79
all 539
imp 540 79
spec 533 5 246
spec 539 1 246
= 537 1
+ 17 86
+ 71 536
+ 74 546
= 547 1
+ 17 87
+ 74 474
= 550 1
* 1 71
+ 552 124
+ 516 164
= 1 554
= 554 1
+ 124 552
* 5 163
+ 516 558
= 559 1
+ 552 74
+ 17 561
+ 558 1
+ 74 563
+ 558 346
= 564 565
+ 69 8
+ 69 1
+ 5 568
= 567 569
all 570
spec 34 17 246
spec 571 552 572
spec 566 74 573
+ 74 552
+ 17 575
+ 69 558
+ 74 577
= 578 346
+ 1 69
= 568 580
spec 15 74 246
spec 581 552 582
refl 576
law 584
subst 579 575 561 583 585
+ 516 1
+ 74 568
= 587 588
+ 69 5
+ 590 1
= 591 567
all 592
spec 23 17 246
spec 593 74 594
spec 589 552 595
subst 560 576 562 586 596
subst 560 562 553 574 597
= 554 587
* 1 163
= 166 600
spec 59 71 246
spec 601 1 602
refl 125
law 604
subst 599 76 552 603 605
subst 556 557 553 598 606
subst 555 125 553 607 605
= 550 346
= 474 1
= 474 568
refl 87
law 612
subst 611 76 552 603 613
subst 610 575 561 583 614
refl 549
law 616
subst 609 87 561 615 617
subst 551 562 553 574 618
subst 551 553 125 608 619
= 547 346
refl 545
law 622
subst 621 86 87 246 623
subst 548 549 125 620 624
* 5 71
+ 626 122
= 1 547
+ 626 69
+ 17 629
* 17 163
+ 631 1
+ 74 632
+ 631 346
= 633 634
spec 571 626 572
spec 635 69 636
= 546 1
+ 69 626
+ 71 1
+ 1 71
= 640 641
spec 15 69 246
spec 642 626 643
= 546 640
spec 601 5 602
refl 86
law 647
subst 645 72 626 646 648
subst 638 639 629 644 649
subst 621 86 629 650 623
subst 548 630 627 637 651
subst 628 545 627 652 623
+ 122 626
+ 514 631
= 655 1
+ 17 639
+ 71 631
+ 74 658
= 659 346
refl 657
law 661
subst 660 639 629 644 662
+ 514 1
+ 74 640
= 664 665
spec 593 69 594
spec 666 626 667
subst 656 657 630 663 668
subst 656 630 627 637 669
= 537 664
refl 123
law 672
subst 671 72 626 646 673
subst 544 654 627 670 674
subst 544 627 545 653 675
subst 544 545 125 625 676
mp 126 543 677
intro 678
mp 541 542 679
intro 680
mp 535 246 681
intro 682
gen 683
mp 90 246 684
intro 685
dne 686
mp 524 246 687
intro 688
gen 689
mp 93 246 690
intro 691
dne 692
intro 693
gen 694
gen 695
gen 696
gen 697
mp 137 513 698
intro 699
+ 71 164
= 701 352
imp 702 79
all 703
imp 704 79
imp 705 79
all 706
imp 707 79
= 188 361
imp 709 79
all 710
imp 711 79
imp 712 79
all 713
imp 714 79
+ 71 177
= 716 361
imp 717 79
all 718
imp 719 79
imp 720 79
all 721
+ 71 202
= 211 723
imp 724 79
all 725
imp 726 79
imp 727 79
all 728
imp 729 79
+ 199 223
+ 163 225
= 731 732
imp 733 79
all 734
imp 735 79
imp 736 79
all 737
imp 738 79
* 199 70
+ 176 740
= 741 723
imp 742 79
all 743
imp 744 79
spec 737 325 246
* 176 325
+ 163 747
* 176 25
+ 69 749
= 748 750
spec 743 25 246
= 741 1
* 176 74
+ 163 754
+ 755 177
* 199 69
+ 176 757
* 199 17
+ 758 759
= 760 1
* 176 17
+ 71 762
+ 763 177
* 199 74
+ 163 765
+ 766 759
= 767 1
+ 716 762
+ 163 759
+ 770 765
= 771 1
+ 361 762
+ 71 200
+ 774 765
= 775 1
* 1 176
* 17 176
+ 778 69
+ 777 779
* 199 325
+ 71 781
= 1 782
= 782 1
+ 777 778
+ 69 785
* 5 199
* 74 199
+ 787 788
+ 71 789
= 790 1
+ 69 778
+ 777 792
+ 71 788
+ 787 794
+ 787 1
= 795 796
spec 642 778 643
refl 793
law 799
subst 797 792 779 798 800
+ 71 796
+ 787 640
= 802 803
+ 163 8
+ 163 1
+ 5 806
= 805 807
all 808
spec 34 69 246
spec 809 777 810
spec 804 778 811
subst 791 793 780 801 812
= 782 640
= 781 1
* 176 42
+ 5 74
* 199 817
= 818 1
+ 179 762
+ 200 765
= 821 1
+ 777 762
+ 787 765
= 824 796
* 1 199
= 202 826
spec 59 176 246
spec 827 17 828
refl 823
law 830
subst 825 762 778 829 831
+ 1 765
= 821 833
spec 827 1 828
refl 820
law 836
subst 834 179 777 835 837
subst 822 823 785 832 838
* 199 8
+ 200 202
= 840 841
* 222 8
+ 223 225
= 843 844
all 845
spec 67 176 246
spec 846 1 847
spec 842 17 848
subst 819 820 785 839 849
= 781 202
+ 1 74
= 346 852
spec 15 17 246
spec 853 1 854
refl 749
law 856
subst 851 25 42 855 857
subst 815 816 785 850 858
refl 750
law 860
subst 814 749 785 859 861
subst 784 786 780 813 862
subst 783 750 780 863 861
+ 777 69
+ 865 778
+ 787 71
+ 867 788
= 868 1
+ 867 1
= 870 803
* 17 222
+ 872 5
+ 873 1
+ 872 8
= 874 875
all 876
spec 23 777 246
spec 877 69 878
spec 871 778 879
subst 869 793 780 801 880
+ 865 762
+ 867 765
= 883 870
refl 882
law 885
subst 884 762 778 829 886
= 775 833
= 774 1
+ 69 777
spec 642 777 643
= 774 640
refl 361
law 893
subst 892 179 777 835 894
subst 889 890 865 891 895
refl 773
law 897
subst 888 361 865 896 898
subst 776 882 866 887 899
subst 776 866 780 881 900
subst 776 780 750 864 901
= 771 833
refl 769
law 904
subst 903 716 361 246 905
subst 772 773 750 902 906
* 5 176
+ 778 71
+ 908 909
= 1 771
+ 908 71
+ 912 778
* 17 199
+ 914 163
+ 915 788
= 916 1
+ 71 778
+ 908 918
+ 163 788
+ 914 920
+ 914 1
= 921 922
+ 1 163
= 806 924
spec 15 71 246
spec 925 778 926
refl 919
law 928
subst 923 918 909 927 929
+ 915 1
+ 914 806
= 931 932
* 74 222
+ 934 5
+ 935 1
+ 934 8
= 936 937
all 938
spec 23 908 246
spec 939 71 940
spec 933 778 941
subst 917 919 910 930 942
+ 912 762
+ 915 765
= 945 931
refl 944
law 947
subst 946 762 778 829 948
= 770 1
+ 71 908
spec 925 908 926
= 770 806
spec 827 5 828
refl 716
law 955
subst 953 177 908 954 956
subst 950 951 912 952 957
subst 903 716 912 958 905
subst 772 944 913 949 959
subst 772 913 910 943 960
subst 911 769 910 961 905
+ 909 908
+ 788 163
+ 964 914
= 965 1
+ 778 912
+ 788 922
+ 788 1
+ 914 969
= 968 970
* 69 222
+ 972 8
+ 972 1
+ 5 974
= 973 975
all 976
spec 34 778 246
spec 977 908 978
spec 971 71 979
+ 778 951
+ 163 914
+ 788 982
= 983 969
refl 981
law 985
subst 984 951 912 952 986
+ 964 1
+ 788 806
= 988 989
+ 972 5
+ 991 1
= 992 973
all 993
spec 23 778 246
spec 994 71 995
spec 990 908 996
subst 966 981 967 987 997
subst 966 967 910 980 998
+ 909 177
+ 964 759
= 1001 988
refl 1000
law 1003
subst 1002 177 908 954 1004
+ 1 759
= 767 1006
= 766 1
= 766 806
refl 763
law 1010
subst 1009 762 778 829 1011
subst 1008 918 909 927 1012
refl 764
law 1014
subst 1007 763 909 1013 1015
subst 768 1000 963 1005 1016
subst 768 963 910 999 1017
subst 768 910 769 962 1018
subst 768 769 750 907 1019
= 760 1006
refl 756
law 1022
subst 1021 755 763 246 1023
subst 761 764 750 1020 1024
* 74 176
+ 1026 163
+ 908 1027
= 1 760
+ 1027 908
* 69 199
+ 1031 176
+ 1032 914
= 1033 1
+ 908 163
+ 1026 1035
+ 1031 922
+ 1031 1
+ 914 1038
= 1037 1039
* 71 222
+ 1041 8
+ 1041 1
+ 5 1043
= 1042 1044
all 1045
spec 34 1026 246
spec 1046 908 1047
spec 1040 163 1048
+ 163 908
+ 1026 1050
+ 176 914
+ 1031 1052
= 1053 1038
+ 176 1
+ 1 176
= 1055 1056
spec 15 163 246
spec 1057 908 1058
refl 1051
law 1060
subst 1054 1050 1035 1059 1061
+ 1032 1
+ 1031 1055
= 1063 1064
+ 1041 5
+ 1066 1
= 1067 1042
all 1068
spec 23 1026 246
spec 1069 163 1070
spec 1065 908 1071
subst 1034 1051 1036 1062 1072
subst 1034 1036 1028 1049 1073
+ 1027 177
+ 1032 759
= 1076 1063
refl 1075
law 1078
subst 1077 177 908 954 1079
= 758 1
+ 163 1026
spec 1057 1026 1058
= 758 1055
spec 827 74 828
refl 755
law 1086
subst 1084 754 1026 1085 1087
subst 1081 1082 1027 1083 1088
subst 1021 755 1027 1089 1023
subst 761 1075 1030 1080 1090
subst 761 1030 1028 1074 1091
subst 1029 756 1028 1092 1023
+ 908 1026
+ 163 1094
+ 914 1031
+ 176 1096
= 1097 1
+ 908 1082
+ 176 1031
+ 914 1100
= 1101 922
refl 1099
law 1103
subst 1102 1082 1027 1083 1104
+ 176 922
+ 914 1055
= 1106 1107
+ 199 8
+ 199 1
+ 5 1110
= 1109 1111
all 1112
spec 34 163 246
spec 1113 908 1114
spec 1108 1026 1115
subst 1098 1099 1028 1105 1116
= 741 1055
= 740 1
* 176 817
* 199 122
= 1121 1
+ 177 754
+ 759 757
= 1124 1
+ 908 754
+ 914 757
= 1127 922
refl 1126
law 1129
subst 1128 754 1026 1085 1130
+ 1 757
= 1124 1132
refl 1123
law 1134
subst 1133 177 908 954 1135
subst 1125 1126 1094 1131 1136
* 199 25
+ 759 202
= 1138 1139
spec 846 5 847
spec 1140 74 1141
subst 1122 1123 1094 1137 1142
= 740 202
spec 581 5 582
refl 747
law 1146
subst 1144 325 817 1145 1147
subst 1119 1120 1094 1143 1148
refl 748
law 1150
subst 1118 747 1094 1149 1151
subst 753 1095 1028 1117 1152
subst 753 1028 756 1093 1153
subst 753 756 750 1025 1154
mp 751 752 1155
intro 1156
mp 745 746 1157
intro 1158
mp 739 246 1159
intro 1160
gen 1161
mp 719 246 1162
intro 1163
dne 1164
mp 730 246 1165
intro 1166
gen 1167
mp 722 246 1168
intro 1169
dne 1170
mp 715 246 1171
intro 1172
gen 1173
mp 90 246 1174
intro 1175
dne 1176
mp 708 246 1177
intro 1178
gen 1179
mp 93 246 1180
intro 1181
dne 1182
intro 1183
intro 1184
gen 1185
gen 1186
gen 1187
gen 1188
mp 121 700 1189
intro 1190
+ 69 166
= 701 1192
imp 1193 79
all 1194
imp 1195 79
imp 1196 79
all 1197
imp 1198 79
= 546 1192
imp 1200 79
all 1201
imp 1202 79
spec 194 5 246
spec 1201 1 246
= 545 549
+ 1 546
+ 1 474
= 1207 1208
= 546 474
imp 1209 1210
+ 1 755
= 1212 13
= 755 5
imp 1213 1214
all 1215
spec 46 86 246
spec 1216 87 1217
spec 1211 17 1218
+ 251 536
= 1220 1
+ 69 74
+ 1222 164
= 1223 1
= 1 550
subst 1225 549 553 619 617
+ 1 164
= 1223 1227
spec 581 17 582
refl 77
law 1230
subst 1228 75 124 1229 1231
subst 1224 125 557 606 1232
subst 1224 557 553 598 1233
subst 1224 553 549 1226 1234
subst 1221 77 549 1235 246
= 1 1220
+ 1 536
= 1220 1238
spec 642 17 643
refl 73
law 1241
subst 1239 70 122 1240 1242
subst 1221 123 654 674 1243
subst 1221 654 627 670 1244
subst 1237 73 627 1245 1242
subst 548 627 73 1246 652
subst 548 73 549 1236 1247
mp 1206 1219 1248
mp 88 1205 1249
intro 1250
mp 1203 1204 1251
intro 1252
mp 196 246 1253
intro 1254
gen 1255
mp 81 246 1256
intro 1257
dne 1258
mp 1199 246 1259
intro 1260
gen 1261
mp 84 246 1262
intro 1263
dne 1264
intro 1265
gen 1266
gen 1267
gen 1268
gen 1269
mp 99 1191 1270
intro 1271
s 1
+ 5 1273
* 17 1274
* 17 1273
+ 62 1276
= 1275 1277
imp 65 1278
all 1279
+ 1 0
* 5 1281
* 5 0
+ 52 1283
= 1282 1284
ind 65
+ 5 0
* 17 1287
= 1288 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1292 1293
* 17 0
= 1 1295
mul0 5
law 1297
refl 1283
law 1299
subst 1296 1283 0 1298 1300
refl 1291
law 1302
subst 1294 0 1283 1301 1303
= 1 1292
add0 52
law 1306
subst 1305 1291 52 1307 1303
subst 1290 1291 1284 1304 1308
= 1288 63
add0 1
law 1311
refl 1282
law 1313
subst 1310 1281 1 1312 1314
subst 1289 52 1284 1309 1315
mp 1285 1286 1316
+ 17 6
* 74 1318
= 1319 1
* 17 9
s 18
* 74 1322
= 1323 1
+ 61 17
* 74 18
+ 1326 74
= 1327 1
+ 64 17
* 74 17
* 74 5
+ 1330 1331
+ 1332 74
= 1333 1
+ 63 17
+ 62 1335
+ 1331 74
+ 1330 1337
+ 1330 1
= 1338 1339
* 74 6
= 1 1341
mulS 17 1
law 1343
refl 1276
law 1345
subst 1342 1276 1335 1344 1346
refl 1336
law 1348
subst 1340 1335 1276 1347 1349
+ 1332 1
+ 1331 1
+ 1330 1352
= 1351 1353
* 69 74
+ 1355 5
+ 1356 1
+ 1355 8
= 1357 1358
all 1359
spec 23 62 246
spec 1360 63 1361
spec 1354 17 1362
subst 1334 1336 1277 1350 1363
= 1327 852
refl 1325
law 1366
subst 1365 61 64 246 1367
subst 1328 1329 1277 1364 1368
mulS 17 8
law 1370
subst 1324 1325 1277 1369 1371
* 74 1
= 1319 1373
addS 5 1
law 1375
refl 1275
law 1377
subst 1374 1274 9 1376 1378
subst 1320 1321 1277 1372 1379
intro 1380
gen 1381
mp 1280 1317 1382
gen 1383
gen 1384
mp 68 1272 1385
intro 1386
* 5 1273
* 1273 5
= 1388 1389
imp 58 1390
all 1391
* 1 0
= 1393 48
ind 58
= 1283 1
* 0 5
= 1 1397
spec 49 1 246
refl 48
law 1400
subst 1398 48 0 1399 1401
mul0 1
law 1403
subst 1396 0 48 1402 1404
mp 1394 1395 1405
* 17 6
= 1407 1
+ 52 5
+ 62 17
= 1410 1
+ 57 5
* 6 17
= 1 1413
spec 55 1 246
spec 54 5 1415
refl 1389
law 1417
subst 1414 1389 1412 1416 1418
= 1410 42
refl 1409
law 1421
subst 1420 52 57 246 1422
subst 1411 1412 1389 1419 1423
mulS 5 1
law 1425
subst 1408 1409 1389 1424 1426
intro 1427
gen 1428
mp 1392 1406 1429
gen 1430
mp 60 1387 1431
intro 1432
* 6 1273
+ 1388 1273
= 1434 1435
imp 54 1436
all 1437
* 1273 0
+ 1393 0
= 1439 1440
ind 54
* 6 0
= 1443 1
= 0 1
+ 1283 0
= 1 1446
add0 1393
law 1448
refl 1440
law 1450
subst 1447 1440 1393 1449 1451
= 1 1283
refl 1393
law 1454
subst 1453 1393 0 1404 1455
subst 1445 1393 1440 1452 1456
mul0 1273
law 1458
subst 1444 0 1440 1457 1459
mp 1441 1442 1460
s 17
* 1462 6
= 1463 1
+ 51 6
* 1462 5
+ 1466 1462
= 1467 1
+ 53 6
+ 62 5
+ 1470 1462
= 1471 1
+ 53 5
s 1473
+ 1470 17
s 1475
= 1476 1
+ 1409 1
s 1478
+ 1410 5
s 1480
= 1481 1
+ 1409 1273
+ 1410 6
+ 1 6
= 1484 1485
= 1 1407
refl 1388
law 1488
subst 1487 1388 1409 1426 1489
refl 1483
law 1491
subst 1486 1409 1388 1490 1492
= 1 1484
addS 1409 1
law 1495
subst 1494 1483 1479 1496 1492
subst 1482 1483 1435 1493 1497
= 1476 1273
+ 1470 1
+ 1293 5
= 1500 1501
+ 1330 5
+ 1503 1
+ 1339 5
= 1504 1505
all 1506
spec 29 52 246
spec 1507 1 1508
spec 1502 5 1509
refl 1474
law 1511
subst 1499 1473 1478 1510 1512
subst 1477 1479 1435 1498 1513
addS 53 5
law 1515
subst 1472 1474 1435 1514 1516
+ 1 1462
= 1467 1518
refl 1465
law 1520
subst 1519 51 53 246 1521
subst 1468 1469 1435 1517 1522
mulS 6 1
law 1524
subst 1464 1465 1435 1523 1525
intro 1526
gen 1527
mp 1438 1461 1528
gen 1529
mp 56 1433 1530
intro 1531
* 0 1273
= 1533 0
imp 49 1534
all 1535
* 0 0
= 1537 0
ind 49
mul0 0
law 1540
mp 1538 1539 1541
* 0 6
= 1543 1
+ 48 0
+ 1397 0
= 1546 1
add0 48
law 1548
subst 1547 48 0 246 1549
mulS 0 1
law 1551
subst 1544 1545 0 1550 1552
intro 1553
gen 1554
mp 1536 1542 1555
mp 50 1532 1556
intro 1557
= 346 25
= 74 17
imp 1559 1560
= 568 8
= 69 5
imp 1562 1563
all 1564
spec 40 17 246
spec 1565 5 1566
spec 1561 1 1567
= 325 1
= 817 1
spec 15 1 246
spec 14 5 1571
subst 1570 13 8 1572 246
subst 1569 42 8 1573 855
mp 36 1568 1574
intro 1575
gen 1576
gen 1577
gen 1578
mp 47 1558 1579
intro 1580
+ 17 1273
= 1582 1274
imp 1583 37
imp 38 1584
all 1585
= 1287 1281
= 5 1
imp 1587 1588
ind 38
= 17 1
+ 17 0
= 1592 1
subst 1593 1281 1 1312 246
= 1 1592
add0 5
law 1596
refl 1287
law 1598
subst 1595 1287 5 1597 1599
subst 1591 1287 1 1594 1600
intro 1601
mp 1589 1590 1602
s 25
= 1604 9
inj 25 8
law 1606
s 325
= 1608 1
+ 74 6
= 1610 1
subst 1611 1274 9 1376 246
= 1 1610
addS 17 1
law 1614
refl 1582
law 1616
subst 1613 1582 1604 1615 1617
subst 1609 1582 9 1612 1618
mp 1605 1607 1619
mp 36 246 1620
intro 1621
intro 1622
gen 1623
mp 1586 1603 1624
gen 1625
gen 1626
mp 41 1581 1627
intro 1628
+ 74 18
= 1630 1
+ 75 5
= 1632 1
+ 5 17
+ 1634 1
+ 124 1
+ 17 346
= 1636 1637
+ 325 1
+ 74 8
= 1639 1640
all 1641
spec 23 5 246
spec 1642 17 1643
spec 1638 1 1644
= 1632 13
spec 853 5 854
refl 19
law 1648
subst 1646 18 1634 1647 1649
subst 1633 1635 31 1645 1650
= 1 1632
+ 75 1
+ 74 25
= 1653 1654
spec 593 5 594
spec 1655 1 1656
subst 1652 19 20 1657 1649
subst 1631 19 31 1651 1658
gen 1659
gen 1660
gen 1661
mp 35 1629 1662
intro 1663
+ 17 13
+ 325 17
= 1 1666
spec 593 1 594
spec 1641 5 1668
refl 26
law 1670
subst 1667 26 1665 1669 1671
= 1630 346
= 25 42
spec 15 5 246
spec 1674 1 1675
refl 20
law 1677
subst 1673 8 13 1676 1678
subst 1631 1665 26 1672 1679
subst 1633 20 26 1680 1657
gen 1681
gen 1682
gen 1683
mp 30 1664 1684
intro 1685
+ 18 1273
+ 17 1274
= 1687 1688
imp 21 1689
all 1690
+ 8 0
+ 5 1281
= 1692 1693
ind 21
+ 18 0
= 1696 1
= 18 25
= 1 1287
refl 1281
law 1700
subst 1699 1281 1 1312 1701
refl 8
law 1703
subst 1698 1 1281 1702 1704
add0 8
law 1706
subst 1697 8 1693 1705 1707
mp 1694 1695 1708
+ 75 6
= 1710 1
s 19
s 1632
= 1713 1
s 20
s 1630
= 1716 1
+ 17 9
+ 74 1322
= 1719 346
= 1 1318
refl 1274
law 1722
subst 1721 1274 9 1376 1723
refl 1718
law 1725
subst 1720 9 1274 1724 1726
= 1 1719
addS 17 8
law 1729
subst 1728 1718 1715 1730 1726
subst 1717 1718 1688 1727 1731
= 1713 1273
refl 1712
law 1734
subst 1733 19 20 246 1735
subst 1714 1715 1688 1732 1736
addS 18 1
law 1738
subst 1711 1712 1688 1737 1739
intro 1740
gen 1741
mp 1691 1709 1742
gen 1743
gen 1744
mp 24 1686 1745
intro 1746
+ 1273 5
= 1274 1748
imp 14 1749
all 1750
= 1281 2
ind 14
= 1287 1
+ 0 5
= 1 1755
spec 3 1 246
refl 2
law 1758
subst 1756 2 1 1757 1759
subst 1754 1 2 1760 1312
mp 1752 1753 1761
= 1318 1
= 1322 1
s 13
+ 6 17
= 1 1766
spec 11 1 246
spec 10 5 1768
refl 1748
law 1770
subst 1767 1748 1765 1769 1771
= 1322 1273
refl 9
law 1774
subst 1773 8 13 246 1775
subst 1764 1765 1748 1772 1776
subst 1763 9 1748 1777 1376
intro 1778
gen 1779
mp 1751 1762 1780
gen 1781
mp 16 1747 1782
intro 1783
+ 6 1273
s 1274
= 1785 1786
imp 10 1787
all 1788
+ 1273 0
s 1281
= 1790 1791
ind 10
+ 6 0
= 1794 1
= 6 1273
refl 1273
law 1797
subst 1796 1 1281 1702 1798
add0 1273
law 1800
subst 1795 1273 1791 1799 1801
mp 1792 1793 1802
+ 1462 6
= 1804 1
s 7
+ 1462 5
s 1807
= 1808 1
s 9
s 1322
= 1811 1273
refl 1810
law 1813
subst 1812 9 1274 1724 1814
= 1808 1273
refl 1806
law 1817
subst 1816 7 9 246 1818
subst 1809 1810 1786 1815 1819
addS 6 1
law 1821
subst 1805 1806 1786 1820 1822
intro 1823
gen 1824
mp 1789 1803 1825
gen 1826
mp 12 1784 1827
intro 1828
+ 0 1273
= 1830 1273
imp 3 1831
all 1832
+ 0 0
= 1834 0
ind 3
add0 0
law 1837
mp 1835 1836 1838
+ 0 6
= 1840 1
s 2
s 1755
= 1843 1273
refl 1842
law 1845
subst 1844 2 1 246 1846
addS 0 1
law 1848
subst 1841 1842 1273 1847 1849
intro 1850
gen 1851
mp 1833 1839 1852
mp 4 1829 1853"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))) :=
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
