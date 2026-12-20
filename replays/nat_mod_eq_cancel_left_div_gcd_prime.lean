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
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
v n6
v n1
* 11 12
+ 10 13
v n2
* 11 2
+ 15 16
= 14 17
imp 18 6
all 19
imp 20 6
imp 21 6
all 22
imp 23 6
* 10 4
+ 25 13
v n4
* 15 27
+ 28 16
= 26 29
imp 30 6
all 31
imp 32 6
imp 33 6
all 34
imp 35 6
* 15 2
v n7
= 37 38
imp 39 6
all 40
imp 41 6
= 37 27
imp 43 6
all 44
imp 45 6
* 12 2
v n8
= 47 48
imp 49 6
all 50
imp 51 6
= 47 4
imp 53 6
all 54
imp 55 6
= 47 10
imp 57 6
all 58
imp 59 6
imp 56 60
imp 52 61
all 62
imp 63 6
imp 46 64
imp 65 6
imp 66 6
imp 42 67
imp 68 6
= 12 0
= 2 0
imp 70 71
= 3 15
imp 73 6
all 74
imp 75 6
s 12
+ 77 2
= 78 10
imp 79 6
all 80
imp 81 6
* 15 12
+ 83 2
= 84 38
imp 85 6
imp 82 86
imp 87 6
imp 88 6
all 89
imp 90 6
imp 76 91
imp 92 6
imp 72 93
imp 94 6
+ 38 83
+ 11 37
= 96 97
imp 98 6
all 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 95 104
imp 69 105
all 106
all 107
imp 36 108
imp 24 109
imp 9 110
all 111
all 112
all 113
all 114
all 115"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
* 129 5
+ 114 233
* 129 1
+ 17 235
= 234 236
imp 237 86
all 238
imp 239 86
imp 240 86
all 241
imp 242 86
+ 17 233
+ 114 235
= 244 245
imp 246 86
all 247
imp 248 86
imp 249 86
all 250
imp 251 86
imp 243 252
all 253
all 254
all 255
imp 218 86
all 257
imp 258 86
imp 259 193
all 260
* 114 1
= 262 17
imp 263 86
all 264
imp 265 86
= 262 18
imp 267 86
all 268
imp 269 86
= 262 5
imp 271 86
all 272
imp 273 86
imp 270 274
imp 266 275
all 276
all 277
all 278
imp 270 266
imp 274 280
all 281
all 282
all 283
+ 17 150
+ 0 262
= 285 286
imp 287 86
all 288
imp 289 86
imp 290 86
all 291
imp 292 86
= 67 5
imp 294 86
all 295
imp 296 86
imp 293 297
all 298
all 299
+ 17 129
v n5
* 302 5
+ 301 303
+ 17 114
* 302 1
+ 305 306
= 304 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
+ 129 303
+ 114 306
= 315 316
imp 317 86
all 318
imp 319 86
imp 320 86
all 321
imp 322 86
imp 314 323
all 324
all 325
all 326
all 327
imp 323 314
all 329
all 330
all 331
all 332
imp 297 293
all 334
all 335
+ 114 17
+ 337 235
= 234 338
imp 339 86
all 340
imp 341 86
imp 342 86
all 343
imp 344 86
imp 345 274
imp 274 345
imp 347 86
imp 346 348
imp 349 86
all 350
all 351
all 352
= 235 5
imp 354 86
all 355
imp 356 86
imp 323 357
imp 357 323
imp 359 86
imp 358 360
imp 361 86
imp 107 362
all 363
all 364
all 365
all 366
* 114 302
v n6
* 369 5
+ 368 370
* 114 129
* 369 1
+ 372 373
= 371 374
imp 375 86
all 376
imp 377 86
imp 378 86
all 379
imp 380 86
= 373 150
imp 382 86
all 383
imp 384 86
imp 385 297
all 386
+ 302 66
+ 129 67
= 388 389
imp 390 86
all 391
imp 392 86
imp 393 86
all 394
imp 395 86
imp 387 396
imp 381 397
all 398
all 399
all 400
all 401
all 402
= 17 0
imp 404 86
* 114 17
* 406 1
= 407 150
imp 408 86
all 409
imp 410 86
imp 411 297
imp 405 412
all 413
all 414
all 415
= 48 5
imp 417 86
all 418
imp 419 86
imp 420 193
all 421
+ 51 1
= 423 5
imp 424 86
all 425
imp 426 86
imp 427 199
all 428
= 7 17
imp 430 86
all 431
imp 432 86
imp 202 433
all 434
all 435
s 129
+ 437 1
s 302
= 438 439
imp 440 86
all 441
imp 442 86
* 437 5
+ 444 114
= 445 302
* 437 1
+ 447 17
= 448 302
imp 449 206
imp 446 450
imp 443 451
all 452
all 453
all 454
all 455
all 456
all 457
s 114
+ 459 1
= 460 302
imp 461 86
all 462
imp 463 86
* 129 114
+ 465 17
= 466 302
imp 467 86
imp 464 468
imp 469 86
= 7 302
imp 471 86
all 472
imp 473 86
+ 233 1
= 475 302
imp 476 86
imp 474 477
imp 478 86
= 114 5
= 17 1
imp 481 86
imp 480 482
imp 483 86
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 5 0
imp 404 493
= 423 114
imp 495 86
all 496
imp 497 86
= 7 129
imp 499 86
all 500
imp 501 86
+ 406 1
= 503 129
imp 504 86
imp 502 505
imp 506 86
imp 507 86
all 508
imp 509 86
imp 498 510
imp 511 86
imp 494 512
imp 513 86
imp 404 193
+ 150 1
= 516 129
imp 517 86
imp 502 518
imp 519 86
imp 520 86
all 521
imp 522 86
imp 498 523
imp 524 86
imp 515 525
imp 526 86
imp 527 106
imp 514 528
all 529
all 530
all 531
all 532
= 7 114
imp 534 86
all 535
imp 536 86
+ 66 1
= 538 114
imp 539 86
imp 537 540
imp 541 86
imp 542 514
all 543
all 544
all 545
all 546
= 516 17
imp 548 86
imp 502 549
imp 550 86
imp 551 86
all 552
imp 553 86
imp 498 554
imp 555 86
imp 515 556
imp 557 86
imp 558 294
imp 266 559
all 560
all 561
all 562
= 56 17
imp 564 86
all 565
imp 566 86
imp 567 567
imp 94 568
all 569
imp 570 86
imp 89 571
imp 572 86
imp 573 86
imp 94 574
imp 575 86
all 576
= 423 6
imp 578 86
all 579
imp 580 86
all 581
= 7 459
imp 583 86
all 584
imp 585 86
* 459 1
+ 587 5
= 588 17
imp 589 86
all 590
imp 591 86
imp 592 86
imp 586 593
imp 594 86
imp 595 86
all 596
imp 597 86
all 598
all 599
imp 542 86
all 601
imp 602 86
imp 603 86
all 604
imp 605 86
imp 427 606
all 607
all 608
= 1 114
imp 404 610
+ 262 5
= 612 129
imp 613 86
all 614
imp 615 86
imp 616 86
imp 537 617
imp 618 86
imp 498 619
imp 620 86
imp 611 621
imp 622 86
imp 542 623
all 624
all 625
all 626
all 627
= 1 17
imp 493 629
= 423 17
imp 631 86
all 632
imp 633 86
+ 67 5
= 635 114
imp 636 86
all 637
imp 638 86
imp 639 86
imp 433 640
imp 641 86
imp 634 642
imp 643 86
imp 630 644
imp 645 86
imp 646 86
all 647
imp 648 86
all 649
all 650
imp 175 110
all 652
all 653
= 56 114
imp 655 86
all 656
imp 657 86
= 56 129
imp 659 86
all 660
imp 661 86
imp 658 567
imp 662 663
all 664
imp 665 86
imp 567 666
imp 667 86
imp 668 86
imp 658 669
imp 670 86
imp 662 567
imp 658 672
all 673
imp 674 86
imp 658 675
imp 676 86
imp 677 86
imp 567 678
imp 679 86
imp 671 680
all 681
all 682
all 683
+ 114 303
+ 17 306
= 685 686
imp 687 86
all 688
imp 689 86
imp 690 86
all 691
imp 692 86
= 315 686
imp 694 86
all 695
imp 696 86
imp 697 86
all 698
imp 699 86
imp 693 700
imp 323 701
all 702
all 703
all 704
all 705
= 235 114
imp 707 86
all 708
imp 709 86
imp 243 693
imp 710 711
all 712
all 713
all 714
all 715
= 56 302
imp 717 86
all 718
imp 719 86
imp 720 567
imp 662 721
all 722
imp 723 86
imp 662 724
imp 725 86
imp 726 86
imp 658 727
imp 728 86
imp 658 721
all 730
imp 731 86
imp 662 732
imp 733 86
imp 734 86
imp 567 735
imp 736 86
imp 729 737
imp 323 738
all 739
all 740
all 741
all 742
imp 493 193
imp 634 603
imp 745 86
imp 744 746
imp 747 86
imp 748 86
all 749
imp 750 86
all 751
all 752
imp 623 542
imp 514 754
imp 498 755
all 756
all 757
all 758
all 759
imp 623 539
imp 514 761
all 762
all 763
all 764
all 765
+ 129 262
= 285 767
imp 768 86
all 769
imp 770 86
imp 771 86
all 772
imp 773 86
imp 646 774
all 775
all 776
all 777
= 114 0
= 5 17
imp 779 780
= 423 129
imp 782 86
all 783
imp 784 86
= 171 129
imp 786 86
all 787
imp 788 86
+ 235 17
= 790 114
imp 791 86
all 792
imp 793 86
imp 794 86
imp 789 795
imp 796 86
imp 785 797
imp 798 86
imp 781 799
imp 800 86
imp 720 672
all 802
imp 803 86
imp 658 804
imp 805 86
imp 806 86
imp 662 807
imp 808 86
imp 737 809
imp 801 810
all 811
all 812
all 813
all 814
= 25 114
imp 816 86
all 817
imp 818 86
imp 671 86
all 820
imp 821 86
imp 819 822
all 823
all 824
all 825
all 822
all 827
imp 297 274
imp 266 829
all 830
all 831
all 832
imp 297 411
all 834
all 835
all 836
= 262 302
imp 838 86
all 839
imp 840 86
= 262 129
imp 842 86
all 843
imp 844 86
= 56 369
imp 846 86
all 847
imp 848 86
imp 720 662
imp 849 850
all 851
imp 852 86
imp 845 853
imp 854 86
imp 855 86
imp 841 856
imp 857 86
* 17 302
= 56 859
imp 860 86
all 861
imp 862 86
* 17 129
= 56 864
imp 865 86
all 866
imp 867 86
* 17 114
= 56 869
imp 870 86
all 871
imp 872 86
imp 868 873
imp 863 874
imp 858 875
all 876
all 877
all 878
all 879
all 880
= 423 302
imp 882 86
all 883
imp 884 86
= 503 302
imp 886 86
imp 502 887
imp 888 86
imp 889 86
all 890
imp 891 86
imp 498 892
imp 893 86
imp 494 894
imp 895 86
= 306 233
imp 897 86
all 898
imp 899 86
imp 900 297
imp 896 901
imp 858 902
imp 885 903
all 904
all 905
all 906
all 907
all 908
= 423 369
imp 910 86
all 911
imp 912 86
* 129 369
v n7
* 915 5
+ 914 916
* 129 302
* 915 1
+ 918 919
= 917 920
imp 921 86
all 922
imp 923 86
imp 924 86
all 925
imp 926 86
= 67 369
imp 928 86
all 929
imp 930 86
= 67 114
imp 932 86
all 933
imp 934 86
= 56 915
imp 936 86
all 937
imp 938 86
imp 662 658
imp 939 940
all 941
imp 942 86
imp 935 943
imp 944 86
imp 945 86
imp 931 946
imp 947 86
= 538 369
imp 949 86
imp 537 950
imp 951 86
imp 952 86
all 953
imp 954 86
imp 634 955
imp 956 86
imp 744 957
imp 958 86
+ 369 66
+ 302 67
= 960 961
imp 962 86
all 963
imp 964 86
imp 965 86
all 966
imp 967 86
imp 959 968
imp 948 969
imp 927 970
imp 913 971
all 972
all 973
all 974
all 975
all 976
all 977
+ 148 303
+ 406 306
= 979 980
imp 981 86
all 982
imp 983 86
imp 984 86
all 985
imp 986 86
imp 323 987
all 988
all 989
all 990
all 991
= 538 915
imp 993 86
imp 537 994
imp 995 86
imp 996 86
all 997
imp 998 86
imp 634 999
imp 1000 86
imp 744 1001
imp 1002 86
= 67 915
imp 1004 86
all 1005
imp 1006 86
= 67 129
imp 1008 86
all 1009
imp 1010 86
v n8
= 56 1012
imp 1013 86
all 1014
imp 1015 86
imp 720 658
imp 1016 1017
all 1018
imp 1019 86
imp 1011 1020
imp 1021 86
imp 1022 86
imp 1007 1023
imp 1024 86
* 302 915
* 1012 5
+ 1026 1027
* 302 369
* 1012 1
+ 1029 1030
= 1028 1031
imp 1032 86
all 1033
imp 1034 86
imp 1035 86
all 1036
imp 1037 86
= 423 915
imp 1039 86
all 1040
imp 1041 86
= 423 1012
imp 1043 86
all 1044
imp 1045 86
* 369 1012
v n9
* 1048 5
+ 1047 1049
* 369 915
* 1048 1
+ 1051 1052
= 1050 1053
imp 1054 86
all 1055
imp 1056 86
imp 1057 86
all 1058
imp 1059 86
= 262 1012
imp 1061 86
all 1062
imp 1063 86
= 56 1048
imp 1065 86
all 1066
imp 1067 86
imp 849 662
imp 1068 1069
all 1070
imp 1071 86
imp 841 1072
imp 1073 86
imp 1074 86
imp 1064 1075
imp 1076 86
= 516 1012
imp 1078 86
imp 502 1079
imp 1080 86
imp 1081 86
all 1082
imp 1083 86
imp 498 1084
imp 1085 86
imp 515 1086
imp 1087 86
+ 1012 66
+ 915 67
= 1089 1090
imp 1091 86
all 1092
imp 1093 86
imp 1094 86
all 1095
imp 1096 86
imp 1088 1097
imp 1077 1098
imp 1060 1099
imp 1046 1100
= 423 1048
imp 1102 86
all 1103
imp 1104 86
* 915 1048
v n10
* 1107 5
+ 1106 1108
* 915 1012
* 1107 1
+ 1110 1111
= 1109 1112
imp 1113 86
all 1114
imp 1115 86
imp 1116 86
all 1117
imp 1118 86
= 67 1048
imp 1120 86
all 1121
imp 1122 86
= 56 1107
imp 1124 86
all 1125
imp 1126 86
imp 939 658
imp 1127 1128
all 1129
imp 1130 86
imp 931 1131
imp 1132 86
imp 1133 86
imp 1123 1134
imp 1135 86
= 538 1048
imp 1137 86
imp 537 1138
imp 1139 86
imp 1140 86
all 1141
imp 1142 86
imp 634 1143
imp 1144 86
imp 744 1145
imp 1146 86
+ 1048 66
+ 1012 67
= 1148 1149
imp 1150 86
all 1151
imp 1152 86
imp 1153 86
all 1154
imp 1155 86
imp 1147 1156
imp 1136 1157
imp 1119 1158
imp 1105 1159
all 1160
= 423 1107
imp 1162 86
all 1163
imp 1164 86
* 129 1107
v n11
* 1167 5
+ 1166 1168
* 129 1048
* 1167 1
+ 1170 1171
= 1169 1172
imp 1173 86
all 1174
imp 1175 86
imp 1176 86
all 1177
imp 1178 86
= 67 1107
imp 1180 86
all 1181
imp 1182 86
= 56 1167
imp 1184 86
all 1185
imp 1186 86
imp 1187 940
all 1188
imp 1189 86
imp 935 1190
imp 1191 86
imp 1192 86
imp 1183 1193
imp 1194 86
= 538 1107
imp 1196 86
imp 537 1197
imp 1198 86
imp 1199 86
all 1200
imp 1201 86
imp 634 1202
imp 1203 86
imp 744 1204
imp 1205 86
+ 1107 66
+ 1048 67
= 1207 1208
imp 1209 86
all 1210
imp 1211 86
imp 1212 86
all 1213
imp 1214 86
imp 1206 1215
imp 1195 1216
imp 1179 1217
imp 1165 1218
all 1219
all 1220
= 423 1167
imp 1222 86
all 1223
imp 1224 86
* 129 1167
v n12
* 1227 5
+ 1226 1228
* 1227 1
+ 918 1230
= 1229 1231
imp 1232 86
all 1233
imp 1234 86
imp 1235 86
all 1236
imp 1237 86
= 67 1167
imp 1239 86
all 1240
imp 1241 86
= 56 1227
imp 1243 86
all 1244
imp 1245 86
imp 1246 940
all 1247
imp 1248 86
imp 935 1249
imp 1250 86
imp 1251 86
imp 1242 1252
imp 1253 86
= 538 1167
imp 1255 86
imp 537 1256
imp 1257 86
imp 1258 86
all 1259
imp 1260 86
imp 634 1261
imp 1262 86
imp 744 1263
imp 1264 86
+ 1167 66
= 1266 961
imp 1267 86
all 1268
imp 1269 86
imp 1270 86
all 1271
imp 1272 86
imp 1265 1273
imp 1254 1274
imp 1238 1275
imp 1225 1276
all 1277
all 1278
all 1279
= 423 1227
imp 1281 86
all 1282
imp 1283 86
v n13
* 1285 5
+ 914 1286
* 1285 1
+ 918 1288
= 1287 1289
imp 1290 86
all 1291
imp 1292 86
imp 1293 86
all 1294
imp 1295 86
= 67 1227
imp 1297 86
all 1298
imp 1299 86
= 56 1285
imp 1301 86
all 1302
imp 1303 86
imp 1304 940
all 1305
imp 1306 86
imp 935 1307
imp 1308 86
imp 1309 86
imp 1300 1310
imp 1311 86
= 538 1227
imp 1313 86
imp 537 1314
imp 1315 86
imp 1316 86
all 1317
imp 1318 86
imp 634 1319
imp 1320 86
imp 744 1321
imp 1322 86
imp 1323 968
imp 1312 1324
imp 1296 1325
imp 1284 1326
all 1327
all 1328
all 1329
all 1330
hyp
spec 977 369 1332
spec 1331 302 1333
spec 1280 129 1334
spec 1221 114 1335
spec 1161 5 1336
spec 1101 1 1337
mp 1042 1338 1332
+ 17 1052
= 1050 1340
imp 1341 86
all 1342
imp 1343 86
imp 1344 86
all 1345
imp 1346 86
refl 372
law 1348
+ 17 1049
= 1350 1053
imp 1351 86
all 1352
imp 1353 86
imp 1354 86
all 1355
imp 1356 86
refl 368
law 1358
+ 914 1027
= 1360 1031
imp 1361 86
all 1362
imp 1363 86
imp 1364 86
all 1365
imp 1366 86
+ 914 1030
= 1028 1368
imp 1369 86
all 1370
imp 1371 86
imp 1372 86
all 1373
imp 1374 86
+ 1026 1052
= 1050 1376
imp 1377 86
all 1378
imp 1379 86
imp 1380 86
all 1381
imp 1382 86
+ 1026 1049
= 1384 1340
imp 1385 86
all 1386
imp 1387 86
imp 1388 86
all 1389
imp 1390 86
imp 1391 1347
imp 1383 1392
+ 114 1111
= 1109 1394
imp 1395 86
all 1396
imp 1397 86
imp 1398 86
all 1399
imp 1400 86
+ 114 1108
+ 17 1111
= 1402 1403
imp 1404 86
all 1405
imp 1406 86
imp 1407 86
all 1408
imp 1409 86
= 1109 1403
imp 1411 86
all 1412
imp 1413 86
imp 1414 86
all 1415
imp 1416 86
imp 1410 1417
imp 1401 1418
all 1419
+ 129 1168
+ 114 1171
= 1421 1422
imp 1423 86
all 1424
imp 1425 86
imp 1426 86
all 1427
imp 1428 86
+ 114 1168
+ 17 1171
= 1430 1431
imp 1432 86
all 1433
imp 1434 86
imp 1435 86
all 1436
imp 1437 86
= 1421 1431
imp 1439 86
all 1440
imp 1441 86
imp 1442 86
all 1443
imp 1444 86
imp 1438 1445
imp 1429 1446
all 1447
all 1448
spec 705 369 1332
spec 1449 368 1450
spec 1420 864 1451
spec 1393 372 1452
mp 1375 1453 1332
+ 129 1027
+ 302 1030
= 1455 1456
imp 1457 86
all 1458
imp 1459 86
imp 1460 86
all 1461
imp 1462 86
+ 302 1049
+ 369 1052
= 1464 1465
imp 1466 86
all 1467
imp 1468 86
imp 1469 86
all 1470
imp 1471 86
* 302 17
+ 1473 1049
* 369 17
+ 1475 1052
= 1474 1476
imp 1477 86
all 1478
imp 1479 86
imp 1480 86
all 1481
imp 1482 86
imp 1472 1483
+ 369 1108
= 1485 1394
imp 1486 86
all 1487
imp 1488 86
imp 1489 86
all 1490
imp 1491 86
+ 1475 1108
+ 406 1111
= 1493 1494
imp 1495 86
all 1496
imp 1497 86
imp 1498 86
all 1499
imp 1500 86
imp 1492 1501
all 1502
+ 148 1168
+ 406 1171
= 1504 1505
imp 1506 86
all 1507
imp 1508 86
imp 1509 86
all 1510
imp 1511 86
imp 1429 1512
all 1513
all 1514
spec 991 369 1332
spec 1515 17 1516
spec 1503 114 1517
spec 1484 129 1518
+ 302 1027
+ 129 1030
= 1520 1521
imp 1522 86
all 1523
imp 1524 86
imp 1525 86
all 1526
imp 1527 86
+ 369 1049
= 1529 1340
imp 1530 86
all 1531
imp 1532 86
imp 1533 86
all 1534
imp 1535 86
= 1350 1465
imp 1537 86
all 1538
imp 1539 86
imp 1540 86
all 1541
imp 1542 86
imp 1536 1543
+ 17 1108
= 1545 1394
imp 1546 86
all 1547
imp 1548 86
imp 1549 86
all 1550
imp 1551 86
imp 1410 1552
all 1553
spec 255 369 1332
spec 1554 114 1555
spec 1544 17 1556
mp 1528 1557 1332
mp 1463 1519 1558
mp 1367 1454 1559
subst 1357 368 368 1359 1560
subst 1347 372 372 1349 1561
mp 1038 1339 1562
mp 1025 1563 1332
mp 1003 1564 1332
intro 1565
intro 1566
gen 1567
gen 1568
intro 1569
intro 1570
intro 1571
gen 1572
gen 1573
gen 1574
gen 1575
gen 1576
intro 1577
* 302 114
+ 1579 370
+ 465 373
= 1580 1581
imp 1582 86
all 1583
imp 1584 86
imp 1585 86
all 1586
imp 1587 86
* 369 129
+ 1589 916
* 302 129
+ 1591 919
= 1590 1592
imp 1593 86
all 1594
imp 1595 86
imp 1596 86
all 1597
imp 1598 86
* 369 406
+ 1579 1600
= 1601 1581
imp 1602 86
all 1603
imp 1604 86
spec 1597 66 1332
* 302 66
+ 148 1607
* 302 67
+ 406 1609
= 1608 1610
spec 1603 67 1332
= 1601 1
* 315 17
+ 302 1475
* 1615 114
= 1616 1
* 316 17
+ 129 370
* 1619 114
= 1620 1
* 1 859
+ 1622 869
* 369 150
+ 465 1624
= 1 1625
= 1625 1
+ 869 1622
+ 372 1
+ 1 372
= 1629 1630
spec 15 869 1332
spec 1631 1622 1632
+ 869 1609
+ 372 1624
= 1635 1629
= 1624 1
* 1 17
* 302 1638
* 5 114
* 369 1640
= 1641 1
* 1 1473
* 369 114
* 5 1644
= 1645 56
* 1 369
= 373 1647
spec 63 302 1332
spec 1648 17 1649
refl 1643
law 1651
subst 1646 1473 859 1650 1652
* 1 302
* 1654 17
* 5 369
* 1656 1
* 5 373
= 1657 1658
spec 83 1 1332
spec 82 302 1660
spec 1659 17 1661
* 306 17
* 370 114
* 1 114
= 1664 1665
spec 1648 1 1649
refl 1663
law 1668
subst 1666 306 1654 1667 1669
= 1 1664
* 370 1
* 369 56
= 1672 1673
* 916 1
* 915 56
= 1675 1676
all 1677
spec 83 302 1332
spec 1678 1 1679
spec 1674 17 1680
subst 1671 1663 1639 1681 1669
subst 1642 1663 1655 1670 1682
subst 1642 1655 1643 1662 1683
subst 1642 1643 1622 1653 1684
= 1624 373
= 262 1665
spec 63 17 1332
spec 1687 1 1688
refl 1609
law 1690
subst 1686 67 1638 1689 1691
subst 1637 1639 1622 1685 1692
refl 1634
law 1694
subst 1636 1609 1622 1693 1695
+ 1 1624
= 1625 1697
* 1 129
= 235 1699
spec 63 114 1332
spec 1700 17 1701
refl 1610
law 1703
subst 1698 406 869 1702 1704
subst 1627 1634 1628 1696 1705
subst 1627 1628 1623 1633 1706
subst 1626 1610 1623 1707 1704
+ 1654 114
* 1709 17
+ 1656 129
* 1711 114
= 1712 1
+ 1655 406
* 1656 114
+ 1715 465
= 1716 1
+ 1622 406
* 114 369
* 5 1719
+ 1720 465
+ 1720 1
= 1721 1722
refl 1718
law 1724
subst 1723 406 869 1702 1725
+ 1 465
= 1716 1727
= 1715 1
subst 1729 1643 1622 1653 1662
refl 1714
law 1731
subst 1728 1655 1622 1730 1732
subst 1717 1718 1623 1726 1733
* 1711 1
+ 1657 235
= 1735 1736
* 17 915
+ 1738 5
* 1739 1
* 1738 1
+ 1741 56
= 1740 1742
all 1743
spec 77 1654 1332
spec 1744 114 1745
spec 1737 17 1746
subst 1713 1714 1623 1734 1747
= 1620 1665
= 1619 1
+ 114 1654
+ 1 129
= 130 1752
spec 15 114 1332
spec 1753 1654 1754
= 1619 130
refl 316
law 1757
subst 1756 306 1654 1667 1758
subst 1750 1751 1709 1755 1759
refl 1618
law 1761
subst 1749 316 1709 1760 1762
subst 1621 1710 1623 1748 1763
subst 1621 1623 1610 1708 1764
= 1616 1665
refl 1614
law 1767
subst 1766 315 316 1332 1768
subst 1617 1618 1610 1765 1769
* 5 859
+ 1771 864
= 1 1616
* 5 302
+ 1774 129
* 1775 17
* 17 369
+ 1777 302
* 1778 114
= 1779 1
* 1774 17
+ 1781 148
* 1777 114
+ 1783 1579
= 1784 1
+ 1771 148
* 17 1719
+ 1787 1579
+ 1787 1
= 1788 1789
= 306 1654
spec 63 129 1332
spec 1791 17 1792
refl 1786
law 1794
subst 1790 148 864 1793 1795
+ 1 1579
= 1784 1797
= 1783 1
* 5 1473
* 17 1644
= 1801 67
refl 1800
law 1803
subst 1802 1473 859 1650 1804
* 1777 1
* 17 373
= 1806 1807
* 150 1
* 114 56
= 1809 1810
all 1811
spec 83 5 1332
spec 1812 302 1813
spec 1808 17 1814
subst 1799 1800 1771 1805 1815
refl 1782
law 1817
subst 1798 1781 1771 1816 1818
subst 1785 1786 1772 1796 1819
* 1778 1
+ 1806 306
= 1821 1822
* 114 915
+ 1824 5
* 1825 1
* 1824 1
+ 1827 56
= 1826 1828
all 1829
spec 77 1774 1332
spec 1830 129 1831
spec 1823 17 1832
subst 1780 1782 1772 1820 1833
= 1615 1
+ 129 1774
+ 302 1
+ 1 302
= 1837 1838
spec 15 129 1332
spec 1839 1774 1840
= 1615 1837
spec 1648 5 1649
refl 315
law 1844
subst 1842 303 1774 1843 1845
subst 1835 1836 1775 1841 1846
subst 1766 315 1775 1847 1768
subst 1617 1776 1772 1834 1848
subst 1773 1614 1772 1849 1768
+ 864 1771
+ 368 1
+ 1 368
= 1852 1853
spec 15 864 1332
spec 1854 1771 1855
+ 864 1607
+ 368 1600
= 1858 1852
= 1600 1
* 5 17
* 302 1861
* 369 869
= 1863 1
* 303 17
* 1475 114
= 1866 1665
refl 1865
law 1868
subst 1867 303 1774 1843 1869
= 1 1866
* 1475 1
* 369 67
= 1872 1873
spec 1678 5 1679
spec 1874 17 1875
subst 1871 1865 1862 1876 1869
subst 1864 1865 1781 1870 1877
subst 1864 1781 1800 1815 1878
subst 1864 1800 1771 1805 1879
= 1600 373
spec 1687 5 1688
refl 1607
law 1883
subst 1881 66 1861 1882 1884
subst 1860 1862 1771 1880 1885
refl 1857
law 1887
subst 1859 1607 1771 1886 1888
+ 1 1600
= 1601 1890
refl 1608
law 1892
subst 1891 148 864 1793 1893
subst 1613 1857 1851 1889 1894
subst 1613 1851 1772 1856 1895
subst 1613 1772 1614 1850 1896
subst 1613 1614 1610 1770 1897
mp 1611 1612 1898
intro 1899
mp 1605 1606 1900
intro 1901
mp 1599 1332 1902
intro 1903
gen 1904
mp 319 1332 1905
intro 1906
dne 1907
mp 1588 1332 1908
intro 1909
gen 1910
mp 322 1332 1911
intro 1912
dne 1913
intro 1914
gen 1915
gen 1916
gen 1917
gen 1918
mp 992 1578 1919
intro 1920
= 919 233
imp 1922 86
all 1923
imp 1924 86
imp 1925 297
all 1926
= 1030 303
imp 1928 86
all 1929
imp 1930 86
imp 1931 297
all 1932
+ 915 66
+ 369 67
= 1934 1935
imp 1936 86
all 1937
imp 1938 86
imp 1939 86
all 1940
imp 1941 86
imp 1933 1942
imp 1038 1943
* 114 1012
+ 1945 1049
+ 1824 1052
= 1946 1947
imp 1948 86
all 1949
imp 1950 86
imp 1951 86
all 1952
imp 1953 86
= 1052 150
imp 1955 86
all 1956
imp 1957 86
imp 1958 297
all 1959
imp 1960 1097
imp 1954 1961
all 1962
* 114 1048
+ 1964 1108
+ 372 1111
= 1965 1966
imp 1967 86
all 1968
imp 1969 86
imp 1970 86
all 1971
imp 1972 86
= 1111 150
imp 1974 86
all 1975
imp 1976 86
imp 1977 297
all 1978
= 1148 389
imp 1980 86
all 1981
imp 1982 86
imp 1983 86
all 1984
imp 1985 86
imp 1979 1986
imp 1973 1987
all 1988
all 1989
+ 368 1168
+ 372 1171
= 1991 1992
imp 1993 86
all 1994
imp 1995 86
imp 1996 86
all 1997
imp 1998 86
= 1171 150
imp 2000 86
all 2001
imp 2002 86
imp 2003 297
all 2004
imp 2005 396
imp 1999 2006
all 2007
all 2008
all 2009
spec 402 302 1332
spec 2010 129 2011
spec 1990 114 2012
spec 1963 17 2013
spec 1944 1 2014
mp 927 2015 1332
= 503 915
imp 2017 86
imp 502 2018
imp 2019 86
imp 2020 86
all 2021
imp 2022 86
imp 498 2023
imp 2024 86
imp 494 2025
imp 2026 86
= 262 915
imp 2028 86
all 2029
imp 2030 86
imp 1016 850
all 2032
imp 2033 86
imp 845 2034
imp 2035 86
imp 2036 86
imp 2031 2037
imp 2038 86
= 235 1012
imp 2040 86
all 2041
imp 2042 86
= 235 302
imp 2044 86
all 2045
imp 2046 86
imp 849 720
imp 1068 2048
all 2049
imp 2050 86
imp 2047 2051
imp 2052 86
imp 2053 86
imp 2043 2054
imp 2055 86
imp 779 404
+ 465 1
= 2058 1012
imp 2059 86
imp 474 2060
imp 2061 86
imp 2062 86
all 2063
imp 2064 86
imp 785 2065
imp 2066 86
imp 2057 2067
imp 2068 86
imp 1931 274
imp 2069 2070
imp 2056 2071
imp 1046 2072
= 306 1048
imp 2074 86
all 2075
imp 2076 86
= 306 369
imp 2078 86
all 2079
imp 2080 86
imp 939 849
imp 1127 2082
all 2083
imp 2084 86
imp 2081 2085
imp 2086 86
imp 2087 86
imp 2077 2088
imp 2089 86
= 129 0
imp 2091 493
= 7 369
imp 2093 86
all 2094
imp 2095 86
+ 1473 1
= 2097 1048
imp 2098 86
imp 2096 2099
imp 2100 86
imp 2101 86
all 2102
imp 2103 86
imp 885 2104
imp 2105 86
imp 2092 2106
imp 2107 86
= 1052 370
imp 2109 86
all 2110
imp 2111 86
imp 2112 297
imp 2108 2113
imp 2090 2114
imp 1105 2115
all 2116
= 262 1107
imp 2118 86
all 2119
imp 2120 86
imp 1016 662
imp 1187 2122
all 2123
imp 2124 86
imp 2031 2125
imp 2126 86
imp 2127 86
imp 2121 2128
imp 2129 86
= 503 1107
imp 2131 86
imp 502 2132
imp 2133 86
imp 2134 86
all 2135
imp 2136 86
imp 498 2137
imp 2138 86
imp 494 2139
imp 2140 86
= 1111 916
imp 2142 86
all 2143
imp 2144 86
imp 2145 297
imp 2141 2146
imp 2130 2147
imp 1165 2148
all 2149
all 2150
= 262 1167
imp 2152 86
all 2153
imp 2154 86
imp 1246 850
all 2156
imp 2157 86
imp 845 2158
imp 2159 86
imp 2160 86
imp 2155 2161
imp 2162 86
= 503 1167
imp 2164 86
imp 502 2165
imp 2166 86
imp 2167 86
all 2168
imp 2169 86
imp 498 2170
imp 2171 86
imp 494 2172
imp 2173 86
= 1171 233
imp 2175 86
all 2176
imp 2177 86
imp 2178 297
imp 2174 2179
imp 2163 2180
imp 1225 2181
all 2182
all 2183
all 2184
spec 908 369 1332
spec 2185 114 2186
spec 2151 17 2187
spec 2117 5 2188
spec 2073 1 2189
mp 1042 2190 1332
mp 2039 2191 1332
mp 2027 2192 1332
mp 1925 2193 1332
intro 2194
gen 2195
mp 1927 2016 2196
intro 2197
intro 2198
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
gen 2204
gen 2205
gen 2206
mp 978 1921 2207
intro 2208
imp 779 86
* 465 1
= 2211 233
imp 2212 86
all 2213
imp 2214 86
imp 2215 274
imp 2210 2216
imp 2091 86
* 1473 1
= 2219 303
imp 2220 86
all 2221
imp 2222 86
imp 2223 297
imp 2218 2224
all 2225
spec 415 17 1332
spec 2226 5 2227
spec 2217 1 2228
= 0 129
= 0 1
imp 2231 86
imp 427 2232
spec 191 0 1332
spec 2233 129 2234
mp 885 2235 1332
= 1 302
= 48 302
imp 2238 86
all 2239
imp 2240 86
spec 421 129 1332
mp 841 1332 1332
intro 2243
intro 2244
mp 857 1332 2245
intro 2246
dne 2247
subst 849 17 0 1332 2248
mp 2241 2242 2249
refl 129
law 2251
subst 2237 129 0 2250 2252
mp 2230 2236 2253
intro 2254
mp 405 2229 2255
= 56 148
imp 2257 86
all 2258
imp 2259 86
= 1 406
= 235 369
imp 2262 86
all 2263
imp 2264 86
imp 779 193
= 475 369
imp 2267 86
imp 474 2268
imp 2269 86
imp 2270 86
all 2271
imp 2272 86
imp 785 2273
imp 2274 86
imp 2266 2275
imp 2276 86
imp 2277 838
imp 2265 2278
= 306 17
imp 2280 86
all 2281
imp 2282 86
imp 2091 193
+ 303 1
= 2285 17
imp 2286 86
imp 2096 2287
imp 2288 86
imp 2289 86
all 2290
imp 2291 86
imp 885 2292
imp 2293 86
imp 2284 2294
imp 2295 86
imp 2296 354
imp 2283 2297
all 2298
spec 562 17 1332
spec 2299 129 2300
spec 2279 5 2301
mp 841 2302 2248
mp 896 2303 1332
refl 66
law 2305
subst 2261 66 129 2304 2306
= 373 5
imp 2308 86
all 2309
imp 2310 86
= 1 150
refl 67
law 2313
subst 2312 67 1638 1689 2314
* 5 129
= 306 2316
imp 2317 86
all 2318
imp 2319 86
= 306 1774
imp 2321 86
all 2322
imp 2323 86
imp 939 2048
all 2325
imp 2326 86
imp 2047 2327
imp 2328 86
imp 2329 86
imp 2265 2330
imp 2331 86
= 56 1777
imp 2333 86
all 2334
imp 2335 86
imp 863 868
imp 2336 2337
imp 2332 2338
= 306 915
imp 2340 86
all 2341
imp 2342 86
imp 1016 2082
all 2344
imp 2345 86
imp 2081 2346
imp 2347 86
imp 2348 86
imp 2343 2349
imp 2350 86
= 56 1738
imp 2352 86
all 2353
imp 2354 86
imp 2336 863
imp 2355 2356
imp 2351 2357
all 2358
imp 1068 2122
all 2360
imp 2361 86
imp 2031 2362
imp 2363 86
imp 2364 86
imp 1064 2365
imp 2366 86
* 17 1012
= 56 2368
imp 2369 86
all 2370
imp 2371 86
imp 2355 873
imp 2372 2373
imp 2367 2374
all 2375
all 2376
= 262 1048
imp 2378 86
all 2379
imp 2380 86
imp 1127 850
all 2382
imp 2383 86
imp 845 2384
imp 2385 86
imp 2386 86
imp 2381 2387
imp 2388 86
* 17 1048
= 56 2390
imp 2391 86
all 2392
imp 2393 86
imp 2394 874
imp 2389 2395
all 2396
all 2397
all 2398
spec 880 129 1332
spec 2399 114 2400
spec 2377 17 2401
spec 2359 1 2402
spec 2339 129 2403
mp 858 2404 1332
spec 2322 1 1332
spec 1791 1 1792
mp 1700 2406 2407
intro 2408
mp 2324 2405 2409
spec 1700 1 1701
subst 2311 262 1665 2411 1332
mp 2320 2410 2412
subst 2311 1638 67 2315 2413
subst 2260 129 66 2307 2414
mp 411 2256 2415
intro 2416
intro 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
gen 2424
mp 909 2209 2425
intro 2426
imp 493 86
= 56 1719
imp 2429 86
all 2430
imp 2431 86
= 56 368
imp 2433 86
all 2434
imp 2435 86
* 129 915
= 56 2437
imp 2438 86
all 2439
imp 2440 86
= 56 914
imp 2442 86
all 2443
imp 2444 86
imp 2445 567
imp 2441 2446
all 2447
imp 2448 86
imp 2436 2449
imp 2450 86
imp 2451 86
imp 2432 2452
imp 2453 86
imp 2454 86
all 2455
* 302 1012
= 56 2457
imp 2458 86
all 2459
imp 2460 86
imp 2461 663
all 2462
imp 2463 86
imp 567 2464
imp 2465 86
imp 2466 86
imp 2441 2467
imp 2468 86
imp 2469 86
all 2470
imp 2471 86
spec 827 2316 1332
spec 2472 1640 2473
= 67 372
imp 2475 86
all 2476
imp 2477 86
= 262 368
imp 2479 86
all 2480
imp 2481 86
= 262 1719
imp 2483 86
all 2484
imp 2485 86
mp 2451 1332 1332
intro 2487
intro 2488
mp 2453 1332 2489
intro 2490
dne 2491
mp 2448 1332 1332
intro 2493
intro 2494
mp 2450 2492 2495
intro 2496
dne 2497
spec 2447 17 2498
= 859 859
spec 2484 302 1332
refl 859
law 2502
mp 2500 2501 2503
intro 2504
mp 2486 2499 2505
= 864 864
spec 2480 129 1332
refl 864
law 2509
mp 2507 2508 2510
intro 2511
mp 2482 2506 2512
= 262 918
imp 2514 86
all 2515
imp 2516 86
= 67 918
imp 2518 86
all 2519
imp 2520 86
imp 274 357
imp 710 2522
= 306 5
imp 2524 86
all 2525
imp 2526 86
imp 297 2527
imp 2283 2528
all 2529
spec 832 17 1332
spec 2530 5 2531
spec 2523 372 2532
= 262 914
imp 2534 86
all 2535
imp 2536 86
= 262 2437
imp 2538 86
all 2539
imp 2540 86
= 56 1026
imp 2542 86
all 2543
imp 2544 86
imp 2545 658
imp 2461 2546
= 67 914
imp 2548 86
all 2549
imp 2550 86
all 2547
imp 2552 86
imp 2551 2553
= 67 2437
imp 2555 86
all 2556
imp 2557 86
imp 2554 86
imp 2559 86
imp 2558 2560
mp 2559 1332 1332
intro 2562
intro 2563
mp 2561 1332 2564
intro 2565
dne 2566
mp 2552 1332 1332
intro 2568
intro 2569
mp 2554 2567 2570
intro 2571
dne 2572
spec 2547 17 2573
mp 2541 2574 1332
mp 2537 2575 1332
mp 266 2533 2576
= 56 1029
imp 2578 86
all 2579
imp 2580 86
imp 297 2223
= 1872 370
imp 2583 86
all 2584
imp 2585 86
imp 297 2586
all 2587
spec 836 114 1332
spec 2588 1 2589
spec 2582 129 2590
mp 2348 1332 1332
intro 2592
intro 2593
mp 2350 1332 2594
intro 2595
dne 2596
mp 2345 1332 1332
intro 2598
intro 2599
mp 2347 2597 2600
intro 2601
dne 2602
spec 2344 1 2603
* 233 1
= 2605 2437
imp 2606 86
all 2607
imp 2608 86
= 302 0
imp 2610 86
imp 2586 297
imp 2611 2612
all 2613
spec 415 114 1332
spec 2614 1 2615
spec 2225 369 2616
mp 2210 2617 1332
= 1 233
refl 262
law 2620
subst 2619 262 5 1332 2621
mp 2558 1332 1332
intro 2623
intro 2624
mp 2561 1332 2625
intro 2626
dne 2627
subst 2461 5 262 2622 2628
mp 2609 2618 2629
mp 939 2604 2630
= 2605 914
imp 2632 86
all 2633
imp 2634 86
spec 2225 302 2616
mp 2210 2636 1332
mp 2551 1332 1332
intro 2638
intro 2639
mp 2554 2567 2640
intro 2641
dne 2642
subst 2545 5 262 2622 2643
mp 2635 2637 2644
mp 849 2631 2645
mp 720 2591 2646
subst 2581 262 5 1332 2647
mp 2521 2577 2648
mp 2517 1332 2649
intro 2650
gen 2651
mp 273 2513 2652
intro 2653
dne 2654
mp 2478 1332 2655
intro 2656
gen 2657
mp 2456 2474 2658
intro 2659
dne 2660
mp 873 1332 2661
intro 2662
= 1 869
= 1665 0
refl 5
law 2666
subst 629 5 0 1332 2667
spec 49 17 1332
subst 2665 0 5 2668 2669
refl 1861
law 2671
subst 2664 1861 0 2670 2672
spec 94 1 1332
subst 297 0 1861 2673 2674
mp 873 1332 2675
intro 2676
mp 2428 2663 2677
intro 2678
dne 2679
intro 2680
intro 2681
intro 2682
gen 2683
gen 2684
gen 2685
gen 2686
gen 2687
mp 881 2427 2688
intro 2689
= 2211 148
imp 2691 86
all 2692
imp 2693 86
spec 2692 1 1332
* 465 5
= 2696 1
* 114 67
* 129 150
= 2699 235
refl 2698
law 2701
subst 2700 67 5 1332 2702
* 1 869
= 1 2699
= 2699 1
* 114 1638
* 129 1640
= 2708 1
* 1 406
* 5 465
= 2711 56
refl 2710
law 2713
subst 2712 406 869 1702 2714
* 1665 17
* 2316 1
* 5 235
= 2717 2718
spec 82 114 1660
spec 2719 17 2720
* 262 17
* 233 114
= 2723 1665
refl 2722
law 2725
subst 2724 262 1665 2411 2726
= 1 2723
* 129 56
= 2605 2729
* 303 1
* 302 56
= 2731 2732
all 2733
spec 83 114 1332
spec 2734 1 2735
spec 2730 17 2736
subst 2728 2722 2707 2737 2726
subst 2709 2722 2716 2727 2738
subst 2709 2716 2710 2721 2739
subst 2709 2710 2704 2715 2740
subst 2700 67 1638 1689 2702
subst 2706 2707 2704 2741 2742
subst 2705 2698 2704 2743 2702
* 869 1
* 372 5
= 2746 1
* 17 1665
* 114 2316
= 2749 1
* 1638 114
* 1640 1
* 5 262
= 2752 2753
spec 82 17 1660
spec 2754 114 2755
* 67 114
* 150 129
= 2758 1699
refl 2757
law 2760
subst 2759 67 1638 1689 2761
= 1 2758
all 2730
spec 83 17 1332
spec 2764 1 2765
spec 1811 114 2766
subst 2763 2757 2748 2767 2761
subst 2750 2757 2751 2762 2768
subst 2750 2751 2704 2756 2769
* 17 262
* 114 233
= 2772 262
refl 2771
law 2774
subst 2773 262 1665 2411 2775
* 372 1
* 114 235
= 2777 2778
spec 2764 114 2765
spec 2779 1 2780
subst 2747 2771 2748 2776 2781
subst 2747 2748 2704 2770 2782
= 2696 61
refl 407
law 2785
subst 2784 406 869 1702 2786
subst 2697 2745 2704 2783 2787
subst 2697 2704 2698 2744 2788
subst 2697 2698 150 2703 2789
mp 408 2695 2790
intro 2791
mp 2694 1332 2792
intro 2793
gen 2794
mp 296 1332 2795
intro 2796
dne 2797
intro 2798
gen 2799
gen 2800
gen 2801
mp 837 2690 2802
intro 2803
= 235 17
imp 2805 86
all 2806
imp 2807 86
= 306 114
imp 2809 86
all 2810
imp 2811 86
= 2729 17
spec 2810 56 1332
= 1607 1
* 1473 5
= 2816 1
= 2816 61
refl 2605
law 2819
subst 2818 233 114 1332 2820
subst 2817 262 17 1332 2821
= 1 2816
= 2219 1609
all 1674
spec 83 129 1332
spec 2825 5 2826
spec 2824 1 2827
subst 2823 2605 2729 2828 2820
subst 2815 2605 17 2822 2829
mp 2813 2814 2830
intro 2831
mp 2812 1332 2832
intro 2833
gen 2834
mp 265 1332 2835
intro 2836
dne 2837
mp 2808 1332 2838
intro 2839
gen 2840
mp 265 1332 2841
intro 2842
dne 2843
intro 2844
intro 2845
gen 2846
gen 2847
gen 2848
mp 833 2804 2849
intro 2850
= 25 17
imp 2852 86
all 2853
imp 2854 86
= 115 114
imp 2856 86
all 2857
imp 2858 86
imp 720 663
all 2860
imp 2861 86
imp 567 2862
imp 2863 86
imp 2864 86
imp 662 2865
imp 2866 86
imp 2867 86
all 2868
imp 2869 86
imp 2859 2870
= 25 129
imp 2872 86
all 2873
imp 2874 86
imp 2875 822
all 2876
spec 825 5 1332
spec 2877 5 2878
spec 2871 1 2879
spec 99 5 1332
mp 2855 2880 2881
gen 2882
gen 2883
mp 828 2851 2884
intro 2885
= 25 459
imp 2887 86
all 2888
imp 2889 86
imp 2890 822
all 2891
all 2892
imp 825 2893
all 2894
= 25 0
imp 2896 86
all 2897
imp 2898 86
imp 2899 822
all 2900
all 2901
ind 825
imp 658 568
all 2904
imp 2905 86
imp 89 2906
imp 2907 86
imp 2908 86
imp 567 2909
imp 2910 86
spec 820 1 1332
= 67 17
imp 2913 86
all 2914
imp 2915 86
imp 658 658
imp 567 2917
all 2918
imp 2919 86
imp 2916 2920
imp 2921 86
imp 2922 86
imp 297 2923
imp 2924 86
spec 260 5 1332
mp 2899 2926 1332
subst 629 5 0 2927 2667
spec 576 1 1332
subst 2925 0 5 2928 2929
mp 2911 2912 2930
intro 2931
intro 2932
gen 2933
gen 2934
mp 2902 2903 2935
= 1 5
imp 404 2937
= 612 17
imp 2939 86
all 2940
imp 2941 86
imp 2942 86
imp 537 2943
imp 2944 86
imp 498 2945
imp 2946 86
imp 2938 2947
imp 2948 86
imp 2949 86
all 2950
spec 650 1 1332
spec 649 5 2952
imp 809 86
all 2954
imp 2955 86
imp 737 86
all 2957
= 8 129
imp 2959 86
all 2960
imp 2961 86
= 25 302
imp 2963 86
all 2964
imp 2965 86
imp 2966 822
= 25 369
imp 2968 86
all 2969
imp 2970 86
imp 2971 822
all 2972
spec 2973 1 1332
spec 2967 17 2974
= 7 437
imp 2976 86
all 2977
imp 2978 86
spec 653 1 1332
spec 652 114 2980
= 115 437
imp 2982 86
all 2983
imp 2984 86
= 130 5
imp 2986 86
all 2987
imp 2988 86
imp 2989 188
imp 789 2990
= 460 17
imp 2992 86
all 2993
imp 2994 86
= 460 5
imp 2996 86
all 2997
imp 2998 86
imp 110 2999
imp 2995 3000
all 3001
spec 127 195 1332
spec 3002 17 3003
spec 2991 459 3004
mp 2946 1332 1332
intro 3006
intro 3007
mp 2948 1332 3008
intro 3009
dne 3010
= 0 17
imp 3012 86
= 2 114
imp 3014 86
all 3015
imp 3016 86
imp 2232 427
imp 104 3018
spec 212 0 1332
spec 3019 17 3020
spec 104 17 1332
mp 3017 3021 3022
refl 0
law 3024
subst 193 0 17 1332 3025
mp 404 1332 3026
intro 3027
mp 3013 3023 3028
mp 498 3011 3029
mp 537 1332 1332
intro 3031
intro 3032
mp 2944 3030 3033
intro 3034
dne 3035
mp 537 3005 3036
mp 2985 3037 1332
mp 2979 2981 3038
mp 2962 2975 3039
imp 849 721
all 3041
imp 3042 86
imp 662 3043
imp 3044 86
imp 3045 86
imp 720 3046
imp 3047 86
imp 3048 86
all 3049
imp 3050 86
spec 3049 1 1332
= 17 114
imp 2091 3053
+ 306 114
= 3055 129
imp 3056 86
all 3057
imp 3058 86
imp 3059 86
imp 464 3060
imp 3061 86
imp 885 3062
imp 3063 86
imp 3054 3064
imp 3065 86
imp 849 567
imp 662 3067
all 3068
imp 3069 86
imp 720 3070
imp 3071 86
imp 3072 86
imp 658 3073
imp 3074 86
imp 3075 3048
imp 3066 3076
= 5 129
imp 2610 3078
= 171 369
imp 3080 86
all 3081
imp 3082 86
+ 373 17
= 3084 302
imp 3085 86
all 3086
imp 3087 86
imp 3088 86
imp 3083 3089
imp 3090 86
imp 913 3091
imp 3092 86
imp 3079 3093
imp 3094 86
imp 939 567
imp 658 3096
all 3097
imp 3098 86
imp 849 3099
imp 3100 86
imp 3101 86
imp 567 3102
imp 3103 86
imp 939 3067
all 3105
imp 3106 86
imp 720 3107
imp 3108 86
imp 3109 86
imp 849 3110
imp 3111 86
imp 3104 3112
imp 3095 3113
all 3114
= 369 0
imp 3116 780
= 171 915
imp 3118 86
all 3119
imp 3120 86
+ 919 17
= 3122 114
imp 3123 86
all 3124
imp 3125 86
imp 3126 86
imp 3121 3127
imp 3128 86
imp 1042 3129
imp 3130 86
imp 3117 3131
imp 3132 86
imp 1016 567
imp 658 3134
all 3135
imp 3136 86
imp 939 3137
imp 3138 86
imp 3139 86
imp 567 3140
imp 3141 86
imp 1016 672
all 3143
imp 3144 86
imp 658 3145
imp 3146 86
imp 3147 86
imp 939 3148
imp 3149 86
imp 3142 3150
imp 3133 3151
all 3152
all 3153
spec 814 114 1332
spec 3154 17 3155
spec 3115 5 3156
spec 3077 1 3157
mp 801 3158 1332
mp 737 3159 1332
mp 809 3052 3160
intro 3161
mp 3051 1332 3162
intro 3163
gen 3164
mp 2958 3040 3165
intro 3166
dne 3167
mp 2956 1332 3168
intro 3169
gen 3170
mp 2951 2953 3171
intro 3172
dne 3173
mp 822 1332 3174
intro 3175
subst 2925 0 5 2668 2929
mp 2911 2912 3177
intro 3178
mp 822 1332 3179
intro 3180
mp 2428 3176 3181
intro 3182
dne 3183
intro 3184
gen 3185
gen 3186
intro 3187
gen 3188
mp 2895 2936 3189
mp 826 2886 3190
intro 3191
imp 720 3067
all 3193
imp 3194 86
imp 720 3195
imp 3196 86
imp 3197 86
imp 662 3198
imp 3199 86
imp 3200 3048
imp 849 663
all 3202
imp 3203 86
imp 567 3204
imp 3205 86
imp 3206 86
imp 720 3207
imp 3208 86
imp 658 3067
all 3210
imp 3211 86
imp 720 3212
imp 3213 86
imp 3214 86
imp 567 3215
imp 3216 86
imp 3209 3217
all 3218
spec 683 17 1332
spec 3219 114 3220
spec 3201 1 3221
+ 129 306
= 685 3223
imp 3224 86
all 3225
imp 3226 86
imp 3227 86
all 3228
imp 3229 86
+ 302 373
= 1619 3231
imp 3232 86
all 3233
imp 3234 86
imp 3235 86
all 3236
imp 3237 86
imp 3075 3200
imp 3238 3239
+ 302 916
+ 114 919
= 3241 3242
imp 3243 86
all 3244
imp 3245 86
imp 3246 86
all 3247
imp 3248 86
imp 720 3096
all 3250
imp 3251 86
imp 849 3252
imp 3253 86
imp 3254 86
imp 662 3255
imp 3256 86
imp 3257 3104
imp 3249 3258
all 3259
+ 114 1030
= 1455 3261
imp 3262 86
all 3263
imp 3264 86
imp 3265 86
all 3266
imp 3267 86
imp 662 3134
all 3269
imp 3270 86
imp 939 3271
imp 3272 86
imp 3273 86
imp 658 3274
imp 3275 86
imp 3276 3142
imp 3268 3277
all 3278
all 3279
spec 742 114 1332
spec 3280 5 3281
spec 3260 17 3282
spec 3240 1 3283
imp 2091 610
+ 306 5
= 3286 129
imp 3287 86
all 3288
imp 3289 86
imp 3290 86
imp 474 3291
imp 3292 86
imp 885 3293
imp 3294 86
imp 3285 3295
imp 3296 86
+ 17 370
= 3298 3231
imp 3299 86
all 3300
imp 3301 86
imp 3302 86
all 3303
imp 3304 86
imp 3297 3305
= 1 129
imp 493 3307
= 635 302
imp 3309 86
all 3310
imp 3311 86
imp 3312 86
imp 433 3313
imp 3314 86
imp 634 3315
imp 3316 86
imp 3308 3317
imp 3318 86
+ 369 262
= 285 3320
imp 3321 86
all 3322
imp 3323 86
imp 3324 86
all 3325
imp 3326 86
imp 3319 3327
all 3328
spec 777 17 1332
spec 3329 114 3330
spec 3306 5 3331
mp 801 3332 1332
mp 3230 3284 3333
mp 737 3334 1332
mp 729 3222 3335
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
gen 3341
mp 815 3192 3342
intro 3343
imp 527 86
all 3345
= 538 302
imp 3347 86
imp 537 3348
imp 3349 86
imp 3350 86
all 3351
imp 3352 86
imp 634 3353
imp 3354 86
imp 744 3355
imp 3356 86
imp 3357 86
all 3358
imp 3359 86
spec 752 17 1332
spec 3360 5 3361
+ 302 235
= 234 3363
imp 3364 86
all 3365
imp 3366 86
imp 3367 86
all 3368
imp 3369 86
spec 3368 1 1332
+ 5 67
* 17 0
+ 114 3373
= 3372 3374
spec 769 0 1332
= 285 1
+ 150 17
= 3378 1
* 114 0
+ 129 3380
= 1 3381
= 3381 1
+ 114 0
add0 114
law 3385
= 3381 130
mul0 17
law 3388
refl 3374
law 3390
subst 3387 3373 0 3389 3391
subst 3383 3384 114 3386 3392
subst 3382 3374 114 3393 3391
= 5 114
imp 404 3395
= 171 114
imp 3397 86
all 3398
imp 3399 86
+ 262 17
= 3401 129
imp 3402 86
all 3403
imp 3404 86
imp 3405 86
imp 3400 3406
imp 3407 86
imp 498 3408
imp 3409 86
imp 3396 3410
imp 3411 86
imp 779 493
= 149 302
imp 3414 86
imp 474 3415
imp 3416 86
imp 3417 86
all 3418
imp 3419 86
imp 785 3420
imp 3421 86
imp 3413 3422
imp 3423 86
imp 779 3307
+ 235 5
= 3426 302
imp 3427 86
all 3428
imp 3429 86
imp 3430 86
imp 502 3431
imp 3432 86
imp 785 3433
imp 3434 86
imp 3425 3435
imp 3436 86
imp 3437 517
imp 3424 3438
= 2097 369
imp 3440 86
imp 2096 3441
imp 3442 86
imp 3443 86
all 3444
imp 3445 86
imp 885 3446
imp 3447 86
imp 2092 3448
imp 3449 86
imp 2091 2237
= 3286 369
imp 3452 86
all 3453
imp 3454 86
imp 3455 86
imp 474 3456
imp 3457 86
imp 885 3458
imp 3459 86
imp 3451 3460
imp 3461 86
imp 3462 476
imp 3450 3463
all 3464
= 1 369
imp 404 3466
= 612 915
imp 3468 86
all 3469
imp 3470 86
imp 3471 86
imp 537 3472
imp 3473 86
imp 498 3474
imp 3475 86
imp 3467 3476
imp 3477 86
imp 3478 949
imp 2027 3479
all 3480
all 3481
spec 765 114 1332
spec 3482 17 3483
spec 3465 1 3484
spec 3439 5 3485
mp 527 3486 1332
mp 3412 3487 1332
subst 3379 114 3374 3394 3488
+ 1638 5
= 1 3378
= 3378 42
refl 635
law 3493
subst 3492 67 1638 1689 3494
subst 3491 635 3490 3495 3494
+ 5 1638
= 25 42
spec 15 5 1332
spec 3498 1638 3499
= 285 25
refl 3372
law 3502
subst 3501 67 1638 1689 3503
subst 3377 3497 3490 3500 3504
subst 3377 3490 635 3496 3505
subst 3377 635 3374 3489 3506
mp 3375 3376 3507
intro 3508
mp 771 3371 3509
intro 3510
mp 3370 1332 3511
intro 3512
gen 3513
mp 3346 3362 3514
intro 3515
dne 3516
intro 3517
gen 3518
gen 3519
gen 3520
mp 778 3344 3521
intro 3522
= 2058 302
imp 3524 86
imp 474 3525
imp 3526 86
imp 3527 86
all 3528
imp 3529 86
imp 785 3530
imp 3531 86
imp 2057 3532
imp 3533 86
imp 3437 507
imp 3534 3535
imp 785 3536
imp 3462 479
imp 3450 3538
imp 885 3539
all 3540
imp 3478 952
imp 2027 3542
imp 498 3543
all 3544
all 3545
spec 759 114 1332
spec 3546 17 3547
spec 3541 5 3548
spec 3537 1 3549
mp 498 3550 3029
mp 514 3551 1332
mp 623 3552 1332
mp 539 1332 1332
intro 3554
intro 3555
mp 541 3553 3556
intro 3557
dne 3558
mp 539 1332 3559
intro 3560
+ 406 5
= 3562 1
mp 611 1332 1332
intro 3564
intro 3565
mp 622 1332 3566
intro 3567
dne 3568
mp 404 3569 1332
spec 3 1 1332
= 3562 13
= 406 1
* 0 5
spec 49 5 1332
= 406 1638
subst 3576 17 0 1332 2306
subst 3573 3574 0 3575 3577
refl 538
law 3579
subst 3572 66 0 3578 3580
subst 3563 2 1 3571 3581
subst 3563 1 114 3570 3582
mp 539 1332 3583
intro 3584
mp 405 3561 3585
intro 3586
dne 3587
intro 3588
intro 3589
gen 3590
gen 3591
gen 3592
gen 3593
mp 766 3523 3594
intro 3595
mp 511 1332 1332
intro 3597
intro 3598
mp 513 1332 3599
intro 3600
dne 3601
mp 498 3602 1332
= 3562 129
imp 3604 86
imp 789 3605
imp 3606 86
= 790 302
imp 3608 86
all 3609
imp 3610 86
imp 3611 86
imp 789 3612
imp 3613 86
imp 464 3609
imp 3615 86
+ 1591 1
= 3617 369
imp 3618 86
imp 2096 3619
imp 3620 86
= 114 1
imp 780 86
imp 3622 3623
= 171 302
imp 3625 86
all 3626
imp 3627 86
+ 465 5
= 3629 302
imp 3630 86
imp 3628 3631
imp 3632 86
= 460 369
imp 3634 86
all 3635
imp 3636 86
+ 1591 17
= 3638 369
imp 3639 86
imp 3637 3640
imp 3641 86
= 2285 369
imp 3643 86
imp 2096 3644
imp 3645 86
= 129 5
imp 3647 482
imp 3648 86
imp 3646 3649
imp 3642 3650
= 438 915
imp 3652 86
all 3653
imp 3654 86
* 369 302
+ 3656 114
= 3657 915
imp 3658 86
imp 3655 3659
imp 3660 86
= 7 915
imp 3662 86
all 3663
imp 3664 86
+ 370 1
= 3666 915
imp 3667 86
imp 3665 3668
imp 3669 86
= 302 5
imp 3622 86
imp 3671 3672
imp 3673 86
imp 3670 3674
imp 3661 3675
all 3676
= 460 1012
imp 3678 86
all 3679
imp 3680 86
* 915 369
+ 3682 17
= 3683 1012
imp 3684 86
imp 3681 3685
imp 3686 86
= 7 1012
imp 3688 86
all 3689
imp 3690 86
+ 916 1
= 3692 1012
imp 3693 86
imp 3691 3694
imp 3695 86
= 369 5
imp 3697 482
imp 3698 86
imp 3696 3699
imp 3687 3700
all 3701
all 3702
= 460 1048
imp 3704 86
all 3705
imp 3706 86
* 1012 114
+ 3708 17
= 3709 1048
imp 3710 86
imp 3707 3711
imp 3712 86
= 7 1048
imp 3714 86
all 3715
imp 3716 86
+ 1027 1
= 3718 1048
imp 3719 86
imp 3717 3720
imp 3721 86
imp 3722 484
imp 3713 3723
all 3724
all 3725
all 3726
= 466 1107
imp 3728 86
imp 464 3729
imp 3730 86
= 475 1107
imp 3732 86
imp 474 3733
imp 3734 86
imp 3735 484
imp 3731 3736
all 3737
all 3738
all 3739
all 3740
spec 491 302 1332
spec 3741 129 3742
spec 3727 114 3743
spec 3703 5 3744
spec 3677 1 3745
spec 3651 17 3746
mp 3633 3747 1332
mp 3616 3748 1332
mp 780 1332 1332
intro 3750
intro 3751
mp 3624 3749 3752
intro 3753
dne 3754
subst 3621 5 17 3755 1332
intro 3756
mp 464 1332 1332
mp 3608 3758 1332
intro 3759
mp 3616 3757 3760
mp 470 1332 3761
intro 3762
gen 3763
mp 3610 1332 3764
intro 3765
dne 3766
intro 3767
mp 3611 1332 1332
intro 3769
intro 3770
mp 3613 1332 3771
intro 3772
dne 3773
mp 3611 3768 3774
intro 3775
mp 789 1332 1332
intro 3777
intro 3778
mp 3613 1332 3779
intro 3780
dne 3781
mp 789 3776 3782
intro 3783
imp 779 3078
imp 785 3614
imp 3786 86
imp 3785 3787
mp 3786 1332 1332
intro 3789
intro 3790
mp 3788 1332 3791
intro 3792
dne 3793
mp 785 3794 1332
mp 3614 3784 3795
intro 3796
mp 504 1332 1332
intro 3798
intro 3799
mp 506 1332 3800
intro 3801
dne 3802
mp 504 3797 3803
intro 3804
mp 502 1332 1332
intro 3806
intro 3807
mp 506 1332 3808
intro 3809
dne 3810
mp 502 3805 3811
intro 3812
mp 507 3813 1332
mp 3607 1332 3814
intro 3815
gen 3816
mp 509 3603 3817
intro 3818
dne 3819
intro 3820
intro 3821
intro 3822
gen 3823
gen 3824
gen 3825
gen 3826
mp 760 3596 3827
intro 3828
= 538 129
imp 3830 86
imp 537 3831
imp 3832 86
imp 3833 86
all 3834
imp 3835 86
imp 3836 86
all 3837
imp 3838 86
imp 427 3839
spec 608 5 1332
spec 3840 1 3841
spec 3019 1 3020
spec 104 1 1332
mp 104 3843 3844
subst 193 0 1 1332 3025
mp 193 1332 3846
intro 3847
mp 2232 3845 3848
mp 427 3842 3849
imp 3346 86
imp 479 86
all 3852
imp 3853 86
imp 785 3854
imp 3855 86
imp 2266 3856
imp 3857 86
imp 3858 86
all 3859
imp 3860 86
spec 3859 5 1332
imp 507 3534
imp 479 3450
all 3864
imp 952 2027
all 3866
all 3867
spec 546 114 1332
spec 3868 17 3869
spec 3865 5 3870
spec 3863 1 3871
mp 542 3872 1332
mp 514 3862 3873
intro 3874
mp 3861 1332 3875
intro 3876
gen 3877
mp 602 1332 3878
intro 3879
dne 3880
mp 3851 1332 3881
intro 3882
gen 3883
mp 605 3850 3884
intro 3885
dne 3886
mp 751 1332 3887
intro 3888
= 0 0
imp 193 3890
* 5 0
+ 3892 1
= 3893 17
imp 3894 86
imp 433 3895
imp 3896 86
imp 3897 86
all 3898
imp 3899 86
imp 427 3900
imp 3901 86
imp 3891 3902
imp 3903 86
spec 749 0 1332
intro 3025
mp 3891 1332 3906
spec 2233 1 2234
mp 427 3908 1332
refl 1
law 3910
subst 2937 1 0 1332 3911
mp 2231 3909 3912
intro 3913
dne 3914
intro 3915
mp 3901 3907 3916
intro 3917
mp 3904 3905 3918
intro 3919
mp 751 1332 3920
intro 3921
mp 194 3889 3922
intro 3923
dne 3924
gen 3925
gen 3926
mp 753 3829 3927
intro 3928
+ 114 66
+ 0 67
= 3930 3931
imp 3932 86
all 3933
imp 3934 86
imp 3935 86
all 3936
imp 3937 86
spec 299 1 1332
spec 298 5 3939
+ 129 66
= 3941 3931
imp 3942 86
all 3943
imp 3944 86
imp 3945 86
all 3946
imp 3947 86
= 3930 389
imp 3949 86
all 3950
imp 3951 86
imp 3952 86
all 3953
imp 3954 86
+ 129 150
+ 302 262
= 3956 3957
imp 3958 86
all 3959
imp 3960 86
imp 3961 86
all 3962
imp 3963 86
+ 302 150
+ 17 262
= 3965 3966
imp 3967 86
all 3968
imp 3969 86
imp 3970 86
all 3971
imp 3972 86
= 3956 3966
imp 3974 86
all 3975
imp 3976 86
imp 3977 86
all 3978
imp 3979 86
imp 3973 3980
imp 3964 3981
+ 302 233
= 3983 245
imp 3984 86
all 3985
imp 3986 86
imp 3987 86
all 3988
imp 3989 86
= 3983 236
imp 3991 86
all 3992
imp 3993 86
imp 3994 86
all 3995
imp 3996 86
imp 243 3997
imp 3990 3998
all 3999
spec 705 1 1332
spec 704 5 4001
spec 4000 17 4002
spec 3982 0 4003
+ 114 67
= 3941 4005
imp 4006 86
all 4007
imp 4008 86
imp 4009 86
all 4010
imp 4011 86
= 285 3957
imp 4013 86
all 4014
imp 4015 86
imp 4016 86
all 4017
imp 4018 86
imp 3973 4019
spec 255 1 1332
spec 254 17 4021
spec 4020 5 4022
= 67 302
imp 4024 86
all 4025
imp 4026 86
+ 302 370
+ 17 373
= 4028 4029
imp 4030 86
all 4031
imp 4032 86
imp 4033 86
all 4034
imp 4035 86
imp 4036 3973
imp 4027 4037
= 262 369
imp 4039 86
all 4040
imp 4041 86
+ 114 916
+ 17 919
= 4043 4044
imp 4045 86
all 4046
imp 4047 86
imp 4048 86
all 4049
imp 4050 86
imp 4051 243
imp 4042 4052
all 4053
spec 715 1 1332
spec 714 114 4055
spec 4054 17 4056
spec 4038 5 4057
mp 726 1332 1332
intro 4059
intro 4060
mp 728 1332 4061
intro 4062
dne 4063
mp 662 1332 1332
intro 4065
intro 4066
mp 725 4064 4067
intro 4068
dne 4069
mp 662 4058 4070
mp 323 4071 1332
mp 4012 4023 4072
mp 3955 4004 4073
spec 335 1 1332
spec 334 17 4075
mp 658 1332 1332
intro 4077
intro 4078
mp 728 1332 4079
intro 4080
dne 4081
mp 658 4076 4082
mp 3948 4074 4083
mp 3938 3940 4084
mp 567 1332 4085
mp 662 1332 4070
imp 849 658
imp 720 4088
all 4089
imp 4090 86
imp 4027 4091
imp 4092 86
imp 4093 86
imp 1011 4094
mp 4093 1332 1332
intro 4096
intro 4097
mp 4095 1332 4098
intro 4099
dne 4100
mp 4090 1332 1332
intro 4102
intro 4103
mp 4092 4101 4104
intro 4105
dne 4106
spec 4089 1 4107
= 388 3931
imp 4109 86
all 4110
imp 4111 86
imp 4112 86
all 4113
imp 4114 86
spec 298 114 3939
+ 369 150
= 4117 3957
imp 4118 86
all 4119
imp 4120 86
imp 4121 86
all 4122
imp 4123 86
= 4117 3966
imp 4125 86
all 4126
imp 4127 86
imp 4128 86
all 4129
imp 4130 86
imp 3973 4131
imp 4124 4132
+ 915 233
= 4134 245
imp 4135 86
all 4136
imp 4137 86
imp 4138 86
all 4139
imp 4140 86
= 4134 236
imp 4142 86
all 4143
imp 4144 86
imp 4145 86
all 4146
imp 4147 86
imp 243 4148
imp 4141 4149
all 4150
spec 704 114 4001
spec 4151 17 4152
spec 4133 0 4153
= 3941 961
imp 4155 86
all 4156
imp 4157 86
imp 4158 86
all 4159
imp 4160 86
spec 4020 114 4022
= 3241 4044
imp 4163 86
all 4164
imp 4165 86
imp 4166 86
all 4167
imp 4168 86
imp 4169 3973
imp 931 4170
+ 114 1027
+ 17 1030
= 4172 4173
imp 4174 86
all 4175
imp 4176 86
imp 4177 86
all 4178
imp 4179 86
imp 4180 243
imp 2031 4181
all 4182
spec 714 129 4055
spec 4183 17 4184
spec 4171 114 4185
mp 720 4186 1332
+ 129 373
= 4028 4188
imp 4189 86
all 4190
imp 4191 86
imp 4192 86
all 4193
imp 4194 86
+ 369 916
= 4196 4044
imp 4197 86
all 4198
imp 4199 86
imp 4200 86
all 4201
imp 4202 86
+ 17 916
+ 369 919
= 4204 4205
imp 4206 86
all 4207
imp 4208 86
imp 4209 86
all 4210
imp 4211 86
imp 4203 4212
+ 17 1027
= 4214 3261
imp 4215 86
all 4216
imp 4217 86
imp 4218 86
all 4219
imp 4220 86
imp 4180 4221
all 4222
spec 255 129 1332
spec 4223 114 4224
spec 4213 17 4225
mp 4195 4226 1332
mp 3238 4187 4227
mp 4161 4162 4228
mp 396 4154 4229
mp 658 4076 1332
mp 3948 4230 4231
mp 4115 4116 4232
mp 662 4108 4233
mp 720 4234 1332
intro 4235
intro 4236
gen 4237
mp 731 4087 4238
intro 4239
mp 734 4086 4240
intro 4241
intro 4242
intro 4243
gen 4244
gen 4245
gen 4246
gen 4247
mp 743 3929 4248
intro 4249
+ 114 373
= 1619 4251
imp 4252 86
all 4253
imp 4254 86
imp 4255 86
all 4256
imp 4257 86
+ 129 919
= 3241 4259
imp 4260 86
all 4261
imp 4262 86
imp 4263 86
all 4264
imp 4265 86
+ 369 1027
= 4267 1456
imp 4268 86
all 4269
imp 4270 86
imp 4271 86
all 4272
imp 4273 86
* 915 406
+ 302 4275
= 4276 4259
imp 4277 86
all 4278
imp 4279 86
spec 4272 66 1332
* 369 66
+ 129 4282
+ 114 1873
= 4283 4284
spec 4278 67 1332
= 4276 1
* 1475 5
+ 129 4288
* 915 114
* 4290 17
+ 302 4291
= 4292 1
+ 114 1872
* 4290 5
+ 129 4295
= 4296 1
* 1 1777
+ 4298 114
* 915 150
+ 129 4300
= 1 4301
= 4301 1
+ 114 4298
spec 1753 4298 1754
= 4301 130
= 4300 1
* 369 1638
* 915 1640
= 4309 1
* 1 1475
* 5 4290
= 4312 56
* 1 915
= 919 4314
spec 63 369 1332
spec 4315 17 4316
refl 4311
law 4318
subst 4313 1475 1777 4317 4319
* 1647 17
* 5 915
* 4322 1
* 5 919
= 4323 4324
spec 82 369 1660
spec 4325 17 4326
* 373 17
* 916 114
= 4329 1665
spec 4315 1 4316
refl 4328
law 4332
subst 4330 373 1647 4331 4333
= 1 4329
* 1027 1
* 1012 56
= 4336 4337
all 4338
spec 83 369 1332
spec 4339 1 4340
spec 1677 17 4341
subst 4335 4328 4308 4342 4333
subst 4310 4328 4321 4334 4343
subst 4310 4321 4311 4327 4344
subst 4310 4311 4298 4320 4345
= 4300 919
refl 1873
law 4348
subst 4347 67 1638 1689 4349
subst 4307 4308 4298 4346 4350
refl 4284
law 4352
subst 4306 1873 4298 4351 4353
subst 4303 4304 4299 4305 4354
subst 4302 4284 4299 4355 4353
= 4296 130
= 4295 1
* 1824 5
= 4359 1
* 17 1647
* 114 4322
= 4362 1
* 1638 369
spec 2754 369 2755
* 67 369
* 150 915
= 4367 4314
refl 4366
law 4369
subst 4368 67 1638 1689 4370
= 1 4367
spec 1811 369 2766
subst 4372 4366 4361 4373 4370
subst 4363 4366 4364 4371 4374
subst 4363 4364 4298 4365 4375
* 114 916
= 4377 262
refl 1807
law 4379
subst 4378 373 1647 4331 4380
* 114 919
= 1827 4382
spec 2764 369 2765
spec 4383 1 4384
subst 4360 1807 4361 4381 4385
subst 4360 4361 4298 4376 4386
= 4295 61
refl 1872
law 4389
subst 4388 1475 1777 4317 4390
subst 4358 1806 4298 4387 4391
refl 4294
law 4393
subst 4357 1872 4298 4392 4394
subst 4297 4304 4299 4305 4395
subst 4297 4299 4284 4356 4396
+ 129 61
= 1619 4398
= 1 4290
refl 1475
law 4401
subst 4400 1475 302 1332 4402
subst 4399 302 1475 4403 1758
subst 1750 4294 4284 4397 4404
subst 1835 316 4284 4405 1332
+ 302 1638
= 4292 4407
refl 4289
law 4409
subst 4408 1475 302 1332 4410
subst 4293 315 4284 4406 4411
* 5 1777
+ 4413 129
= 1 4292
+ 129 4413
spec 1839 4413 1840
= 4292 1837
= 4291 1
* 1777 5
* 1824 17
= 4421 1
* 17 1656
* 114 1738
= 4424 1
* 1861 369
= 2745 2771
spec 1812 17 1813
spec 4427 369 4428
* 66 369
* 406 915
= 4431 4314
refl 4430
law 4433
subst 4432 66 1861 1882 4434
= 1 4431
= 407 2698
spec 2764 5 2765
spec 4437 369 4438
subst 4436 4430 4423 4439 4434
subst 4425 4430 4426 4435 4440
subst 4425 4426 4413 4429 4441
* 17 370
* 915 17
* 114 4444
= 4445 262
spec 4315 5 4316
refl 4443
law 4448
subst 4446 370 1656 4447 4449
spec 4383 5 4384
subst 4422 4443 4423 4450 4451
subst 4422 4423 4413 4442 4452
= 4291 1638
refl 4288
law 4455
subst 4454 1475 1777 4317 4456
subst 4419 4420 4413 4453 4457
subst 4418 4288 4413 4458 4410
subst 4293 4416 4414 4417 4459
subst 4415 4289 4414 4460 4410
= 4276 1837
= 4275 1
* 369 1861
* 915 869
= 4465 1
* 5 1475
* 17 4290
= 4468 67
refl 4467
law 4470
subst 4469 1475 1777 4317 4471
* 1656 17
* 17 919
= 1741 4474
spec 1812 369 1813
spec 4475 17 4476
* 370 17
* 4444 114
= 4479 1665
refl 4478
law 4481
subst 4480 370 1656 4447 4482
= 1 4479
* 4444 1
* 915 67
= 4485 4486
spec 4339 5 4340
spec 4487 17 4488
subst 4484 4478 4464 4489 4482
subst 4466 4478 4473 4483 4490
subst 4466 4473 4467 4477 4491
subst 4466 4467 4413 4472 4492
= 4275 919
refl 4282
law 4495
subst 4494 66 1861 1882 4496
subst 4463 4464 4413 4493 4497
refl 4283
law 4499
subst 4462 4282 4413 4498 4500
subst 4287 4416 4414 4417 4501
subst 4287 4414 4289 4461 4502
subst 4287 4289 4284 4412 4503
mp 4285 4286 4504
intro 4505
mp 4280 4281 4506
intro 4507
mp 4274 1332 4508
intro 4509
gen 4510
mp 319 1332 4511
intro 4512
dne 4513
mp 4266 1332 4514
intro 4515
gen 4516
mp 322 1332 4517
intro 4518
dne 4519
mp 4258 1332 4520
intro 4521
gen 4522
mp 709 1332 4523
intro 4524
dne 4525
intro 4526
intro 4527
gen 4528
gen 4529
gen 4530
gen 4531
mp 716 4250 4532
intro 4533
= 4028 4251
imp 4535 86
all 4536
imp 4537 86
imp 4538 86
all 4539
imp 4540 86
= 4196 4259
imp 4542 86
all 4543
imp 4544 86
imp 4545 86
all 4546
imp 4547 86
+ 915 1027
= 4549 1456
imp 4550 86
all 4551
imp 4552 86
imp 4553 86
all 4554
imp 4555 86
+ 1012 1049
= 4557 1465
imp 4558 86
all 4559
imp 4560 86
imp 4561 86
all 4562
imp 4563 86
* 1012 135
+ 915 4565
= 4566 1456
imp 4567 86
all 4568
imp 4569 86
spec 4562 137 1332
* 915 137
+ 369 4572
* 915 25
+ 129 4574
= 4573 4575
spec 4568 25 1332
= 4566 1
+ 369 4290
+ 4579 916
* 1012 129
+ 915 4581
* 1012 17
+ 4582 4583
= 4584 1
+ 302 4444
+ 4586 916
+ 369 3708
+ 4588 4583
= 4589 1
+ 3241 4444
+ 369 4583
+ 4592 3708
= 4593 1
+ 4259 4444
+ 1520 3708
= 4596 1
+ 1738 129
+ 4314 4598
* 1012 137
+ 302 4600
= 1 4601
= 4601 1
+ 4314 1738
+ 129 4604
* 5 1012
+ 4606 1945
+ 302 4607
= 4608 1
+ 129 1738
+ 4314 4610
+ 302 1945
+ 4606 4612
+ 4606 1
= 4613 4614
spec 1839 1738 1840
refl 4611
law 4617
subst 4615 4610 4598 4616 4618
+ 302 4614
+ 4606 1837
= 4620 4621
+ 369 8
+ 369 1
+ 5 4624
= 4623 4625
all 4626
spec 34 129 1332
spec 4627 4314 4628
spec 4622 1738 4629
subst 4609 4611 4599 4619 4630
= 4601 1837
= 4600 1
* 915 42
+ 5 114
* 1012 4635
= 4636 1
+ 919 4444
+ 1027 3708
= 4639 1
+ 4314 4444
+ 4606 3708
= 4642 4614
* 1 1012
= 1030 4644
spec 63 915 1332
spec 4645 17 4646
refl 4641
law 4648
subst 4643 4444 1738 4647 4649
+ 1 3708
= 4639 4651
spec 4645 1 4646
refl 4638
law 4654
subst 4652 919 4314 4653 4655
subst 4640 4641 4604 4650 4656
* 1012 8
+ 1027 1030
= 4658 4659
* 1048 8
+ 1049 1052
= 4661 4662
all 4663
spec 71 915 1332
spec 4664 1 4665
spec 4660 17 4666
subst 4637 4638 4604 4657 4667
= 4600 1030
+ 1 114
= 115 4670
spec 15 17 1332
spec 4671 1 4672
refl 4574
law 4674
subst 4669 25 42 4673 4675
subst 4633 4634 4604 4668 4676
refl 4575
law 4678
subst 4632 4574 4604 4677 4679
subst 4603 4605 4599 4631 4680
subst 4602 4575 4599 4681 4679
+ 4314 129
+ 4683 1738
+ 4606 302
+ 4685 1945
= 4686 1
+ 4685 1
= 4688 4621
+ 2390 5
+ 4690 1
+ 2390 8
= 4691 4692
all 4693
spec 23 4314 1332
spec 4694 129 4695
spec 4689 1738 4696
subst 4687 4611 4599 4619 4697
+ 4683 4444
+ 4685 3708
= 4700 4688
refl 4699
law 4702
subst 4701 4444 1738 4647 4703
= 4596 4651
= 1520 1
+ 129 4314
spec 1839 4314 1840
= 1520 1837
refl 4259
law 4710
subst 4709 919 4314 4653 4711
subst 4706 4707 4683 4708 4712
refl 4595
law 4714
subst 4705 4259 4683 4713 4715
subst 4597 4699 4684 4704 4716
subst 4597 4684 4599 4698 4717
subst 4597 4599 4575 4682 4718
= 4593 4651
refl 4591
law 4721
subst 4720 3241 4259 1332 4722
subst 4594 4595 4575 4719 4723
+ 1738 302
+ 4322 4725
= 1 4593
+ 4322 302
+ 4728 1738
+ 2368 369
+ 4730 1945
= 4731 1
+ 302 1738
+ 4322 4733
+ 369 1945
+ 2368 4735
+ 2368 1
= 4736 4737
+ 1 369
= 4624 4739
spec 15 302 1332
spec 4740 1738 4741
refl 4734
law 4743
subst 4738 4733 4725 4742 4744
+ 4730 1
+ 2368 4624
= 4746 4747
+ 1964 5
+ 4749 1
+ 1964 8
= 4750 4751
all 4752
spec 23 4322 1332
spec 4753 302 4754
spec 4748 1738 4755
subst 4732 4734 4726 4745 4756
+ 4728 4444
+ 4730 3708
= 4759 4746
refl 4758
law 4761
subst 4760 4444 1738 4647 4762
= 4592 1
+ 302 4322
spec 4740 4322 4741
= 4592 4624
spec 4645 5 4646
refl 3241
law 4769
subst 4767 916 4322 4768 4770
subst 4764 4765 4728 4766 4771
subst 4720 3241 4728 4772 4722
subst 4594 4758 4729 4763 4773
subst 4594 4729 4726 4757 4774
subst 4727 4591 4726 4775 4722
+ 4725 4322
+ 1945 369
+ 4778 2368
= 4779 1
+ 1738 4728
+ 1945 4737
+ 1945 1
+ 2368 4783
= 4782 4784
+ 1170 8
+ 1170 1
+ 5 4787
= 4786 4788
all 4789
spec 34 1738 1332
spec 4790 4322 4791
spec 4785 302 4792
+ 1738 4765
+ 369 2368
+ 1945 4795
= 4796 4783
refl 4794
law 4798
subst 4797 4765 4728 4766 4799
+ 4778 1
+ 1945 4624
= 4801 4802
+ 1170 5
+ 4804 1
= 4805 4786
all 4806
spec 23 1738 1332
spec 4807 302 4808
spec 4803 4322 4809
subst 4780 4794 4781 4800 4810
subst 4780 4781 4726 4793 4811
+ 4725 916
+ 4778 4583
= 4814 4801
refl 4813
law 4816
subst 4815 916 4322 4768 4817
+ 1 4583
= 4589 4819
= 4588 1
= 4588 4624
refl 4586
law 4823
subst 4822 4444 1738 4647 4824
subst 4821 4733 4725 4742 4825
refl 4587
law 4827
subst 4820 4586 4725 4826 4828
subst 4590 4813 4777 4818 4829
subst 4590 4777 4726 4812 4830
subst 4590 4726 4591 4776 4831
subst 4590 4591 4575 4724 4832
= 4584 4819
refl 4580
law 4835
subst 4834 4579 4586 1332 4836
subst 4585 4587 4575 4833 4837
+ 1824 369
+ 4322 4839
= 1 4584
+ 4839 4322
* 129 1012
+ 4843 915
+ 4844 2368
= 4845 1
+ 4322 369
+ 1824 4847
+ 4843 4737
+ 4843 1
+ 2368 4850
= 4849 4851
* 302 1048
+ 4853 8
+ 4853 1
+ 5 4855
= 4854 4856
all 4857
spec 34 1824 1332
spec 4858 4322 4859
spec 4852 369 4860
+ 369 4322
+ 1824 4862
+ 915 2368
+ 4843 4864
= 4865 4850
+ 915 1
+ 1 915
= 4867 4868
spec 15 369 1332
spec 4869 4322 4870
refl 4863
law 4872
subst 4866 4862 4847 4871 4873
+ 4844 1
+ 4843 4867
= 4875 4876
+ 4853 5
+ 4878 1
= 4879 4854
all 4880
spec 23 1824 1332
spec 4881 369 4882
spec 4877 4322 4883
subst 4846 4863 4848 4874 4884
subst 4846 4848 4840 4861 4885
+ 4839 916
+ 4844 4583
= 4888 4875
refl 4887
law 4890
subst 4889 916 4322 4768 4891
= 4582 1
+ 369 1824
spec 4869 1824 4870
= 4582 4867
spec 4645 114 4646
refl 4579
law 4898
subst 4896 4290 1824 4897 4899
subst 4893 4894 4839 4895 4900
subst 4834 4579 4839 4901 4836
subst 4585 4887 4842 4892 4902
subst 4585 4842 4840 4886 4903
subst 4841 4580 4840 4904 4836
+ 4322 1824
+ 369 4906
+ 2368 4843
+ 915 4908
= 4909 1
+ 4322 4894
+ 915 4843
+ 2368 4912
= 4913 4737
refl 4911
law 4915
subst 4914 4894 4839 4895 4916
+ 915 4737
+ 2368 4867
= 4918 4919
+ 1012 8
+ 1012 1
+ 5 4922
= 4921 4923
all 4924
spec 34 369 1332
spec 4925 4322 4926
spec 4920 1824 4927
subst 4910 4911 4840 4917 4928
= 4566 4867
= 4565 1
* 915 4635
* 1012 301
= 4933 1
+ 916 4290
+ 4583 4581
= 4936 1
+ 4322 4290
+ 2368 4581
= 4939 4737
refl 4938
law 4941
subst 4940 4290 1824 4897 4942
+ 1 4581
= 4936 4944
refl 4935
law 4946
subst 4945 916 4322 4768 4947
subst 4937 4938 4906 4943 4948
* 1012 25
+ 4583 1030
= 4950 4951
spec 4664 5 4665
spec 4952 114 4953
subst 4934 4935 4906 4949 4954
= 4565 1030
spec 1753 5 1754
refl 4572
law 4958
subst 4956 137 4635 4957 4959
subst 4931 4932 4906 4955 4960
refl 4573
law 4962
subst 4930 4572 4906 4961 4963
subst 4578 4907 4840 4929 4964
subst 4578 4840 4580 4905 4965
subst 4578 4580 4575 4838 4966
mp 4576 4577 4967
intro 4968
mp 4570 4571 4969
intro 4970
mp 4564 1332 4971
intro 4972
gen 4973
mp 4262 1332 4974
intro 4975
dne 4976
mp 4556 1332 4977
intro 4978
gen 4979
mp 4265 1332 4980
intro 4981
dne 4982
mp 4548 1332 4983
intro 4984
gen 4985
mp 319 1332 4986
intro 4987
dne 4988
mp 4541 1332 4989
intro 4990
gen 4991
mp 322 1332 4992
intro 4993
dne 4994
intro 4995
intro 4996
gen 4997
gen 4998
gen 4999
gen 5000
mp 706 4534 5001
intro 5002
mp 668 1332 1332
intro 5004
intro 5005
mp 670 1332 5006
intro 5007
dne 5008
mp 567 1332 1332
intro 5010
intro 5011
mp 667 5009 5012
intro 5013
dne 5014
mp 567 1332 5015
mp 670 1332 4079
intro 5017
dne 5018
mp 658 1332 5019
imp 720 940
all 5021
imp 5022 86
imp 935 5023
imp 5024 86
imp 5025 86
imp 1011 5026
mp 5025 1332 1332
intro 5028
intro 5029
mp 5027 1332 5030
intro 5031
dne 5032
mp 5022 1332 1332
intro 5034
intro 5035
mp 5024 5033 5036
intro 5037
dne 5038
spec 5021 1 5039
mp 662 5040 1332
mp 658 5041 1332
intro 5042
intro 5043
gen 5044
mp 674 5020 5045
intro 5046
mp 677 5016 5047
intro 5048
intro 5049
gen 5050
gen 5051
gen 5052
mp 684 5003 5053
intro 5054
+ 17 51
+ 5056 1
+ 5 51
= 5057 5058
imp 5059 86
all 5060
imp 5061 86
+ 129 5
+ 5063 1
= 5064 18
imp 5065 86
all 5066
imp 5067 86
= 130 17
imp 5069 86
all 5070
imp 5071 86
imp 5068 5072
all 5073
spec 168 5 1332
spec 5074 1 5075
spec 166 51 5076
= 171 5058
imp 5078 86
all 5079
imp 5080 86
= 5057 170
imp 5082 86
all 5083
imp 5084 86
+ 114 51
+ 5086 1
= 5087 459
imp 5088 86
all 5089
imp 5090 86
= 5087 5
imp 5092 86
all 5093
imp 5094 86
imp 2999 5095
imp 5091 5096
+ 1 51
+ 129 51
+ 5099 1
= 5100 17
imp 5101 86
all 5102
imp 5103 86
= 5100 5
imp 5105 86
all 5106
imp 5107 86
imp 110 5108
imp 5104 5109
all 5110
spec 127 5058 1332
spec 5111 6 5112
spec 5097 5098 5113
= 5058 6
= 5056 1
imp 5116 5095
spec 112 5058 1332
spec 5117 6 5118
+ 51 5
= 1 170
= 170 1
spec 3498 51 3499
= 1 5056
+ 5 0
s 5125
+ 17 0
s 5127
= 5128 195
add0 5
law 5130
refl 5126
law 5132
subst 5129 5125 5 5131 5133
addS 5 0
law 5135
subst 5116 5126 6 5134 5136
refl 5058
law 5138
subst 5124 5058 6 5137 5139
subst 5122 5058 5120 5123 5140
refl 6
law 5142
subst 5121 6 5120 5141 5143
subst 5116 5120 6 5144 5123
mp 5115 5119 5145
mp 5085 5114 5146
= 7 5058
imp 5148 86
all 5149
imp 5150 86
= 460 170
imp 5152 86
all 5153
imp 5154 86
imp 188 2999
imp 5155 5156
= 438 17
imp 5158 86
all 5159
imp 5160 86
= 438 5
imp 5162 86
all 5163
imp 5164 86
imp 110 5165
imp 5161 5166
all 5167
spec 127 6 1332
spec 5168 195 5169
spec 5157 5098 5170
mp 175 5171 1332
= 195 5098
= 6 1
imp 5174 188
spec 112 195 1332
spec 5175 5098 5176
= 1 5058
spec 15 1 1332
spec 14 51 5179
refl 5098
law 5181
subst 5178 5098 423 5180 5182
= 5058 1
+ 1 0
s 5185
= 5126 195
add0 1
law 5188
refl 5186
law 5190
subst 5187 5185 1 5189 5191
addS 1 0
law 5193
subst 5184 5186 195 5192 5194
subst 5178 5098 195 5195 5182
subst 5174 5098 423 5180 5196
subst 5174 423 5098 5183 5197
mp 5173 5177 5198
mp 5151 5172 5199
mp 5081 5147 5200
mp 5062 5077 5201
intro 5202
gen 5203
gen 5204
mp 654 5055 5205
intro 5206
imp 623 86
all 5208
imp 5209 86
imp 3437 86
all 5211
imp 5212 86
spec 5211 1 1332
imp 507 3437
imp 479 3462
all 5216
imp 952 3478
all 5218
all 5219
spec 627 114 1332
spec 5220 17 5221
spec 5217 5 5222
spec 5215 1 5223
mp 542 5224 1332
mp 623 5214 5225
intro 5226
mp 5213 1332 5227
intro 5228
gen 5229
mp 602 1332 5230
intro 5231
dne 5232
mp 5210 1332 5233
intro 5234
gen 5235
mp 605 3850 5236
intro 5237
dne 5238
mp 649 1332 5239
intro 5240
= 5 5
imp 193 5242
+ 56 17
= 5244 17
imp 5245 86
all 5246
imp 5247 86
imp 5248 86
imp 188 5249
imp 5250 86
imp 427 5251
imp 5252 86
imp 5243 5253
imp 5254 86
spec 647 5 1332
intro 2667
mp 5243 1332 5257
mp 5252 5258 3916
intro 5259
mp 5255 5256 5260
intro 5261
mp 649 1332 5262
intro 5263
mp 194 5241 5264
intro 5265
dne 5266
gen 5267
gen 5268
mp 651 5207 5269
intro 5270
spec 2233 17 2234
= 423 170
imp 5273 86
all 5274
imp 5275 86
imp 188 427
imp 5276 5277
imp 110 427
imp 634 5279
all 5280
spec 127 51 1332
spec 5281 195 5282
spec 5278 17 5283
imp 104 581
spec 177 0 1332
spec 5285 1 5286
mp 104 5287 3844
mp 581 5284 5288
mp 541 1332 3033
intro 5290
dne 5291
mp 537 5289 5292
mp 498 5272 5293
refl 17
law 5295
subst 610 17 0 1332 5296
mp 3012 5294 5297
intro 5298
dne 5299
intro 5300
mp 611 1332 5301
mp 537 1332 5292
spec 614 5 1332
mp 541 1332 3556
intro 5305
dne 5306
mp 539 5304 5307
intro 5308
mp 616 5303 5309
intro 5310
intro 5311
mp 620 5302 5312
intro 5313
intro 5314
gen 5315
gen 5316
gen 5317
gen 5318
mp 628 5271 5319
intro 5320
spec 428 1 1332
mp 427 5322 1332
imp 523 86
all 5324
imp 5325 86
imp 3353 86
all 5327
imp 5328 86
subst 629 5 195 1332 2667
= 7 170
imp 5331 86
all 5332
imp 5333 86
* 170 1
+ 5335 5
= 5336 129
imp 5337 86
all 5338
imp 5339 86
imp 5340 86
imp 5334 5341
imp 5342 86
imp 5343 86
all 5344
spec 599 1 1332
spec 598 17 5346
* 459 5
+ 5348 1
= 5349 302
imp 5350 86
imp 2979 5351
imp 5352 86
imp 5353 86
all 5354
imp 5355 86
imp 5356 86
all 5357
imp 5358 86
= 7 439
imp 5360 86
all 5361
imp 5362 86
+ 444 1
= 5364 369
imp 5365 86
imp 5363 5366
imp 5367 86
imp 5368 86
all 5369
imp 5370 86
imp 5371 86
all 5372
imp 5373 86
spec 5372 1 1332
= 171 459
imp 5376 86
all 5377
imp 5378 86
imp 5379 5338
imp 5380 86
spec 5354 5 1332
mp 5379 1332 1332
mp 5337 5383 1332
intro 5384
mp 5381 5382 5385
intro 5386
mp 5356 5375 5387
intro 5388
mp 5374 1332 5389
intro 5390
gen 5391
mp 5339 1332 5392
intro 5393
dne 5394
intro 5395
mp 5340 1332 1332
intro 5397
intro 5398
mp 5342 1332 5399
intro 5400
dne 5401
mp 5340 5396 5402
intro 5403
mp 5334 1332 1332
intro 5405
intro 5406
mp 5342 1332 5407
intro 5408
dne 5409
mp 5334 5404 5410
intro 5411
mp 5343 5412 1332
mp 5359 1332 5413
intro 5414
gen 5415
mp 5345 5347 5416
intro 5417
dne 5418
subst 5329 195 5 5330 5419
mp 5326 1332 5420
intro 5421
gen 5422
mp 198 5323 5423
intro 5424
dne 5425
intro 5426
gen 5427
gen 5428
mp 609 5321 5429
intro 5430
= 588 170
imp 5432 86
all 5433
imp 5434 86
imp 5435 86
imp 586 5436
imp 5437 86
imp 5438 86
all 5439
imp 5440 86
imp 598 5441
all 5442
= 5336 0
imp 5444 86
all 5445
imp 5446 86
imp 5447 86
imp 5334 5448
imp 5449 86
imp 5450 86
all 5451
imp 5452 86
ind 598
+ 55 0
= 5455 0
imp 5456 86
all 5457
imp 5458 86
imp 5459 86
imp 581 5460
imp 5461 86
spec 5451 0 1332
spec 581 1 1332
mp 581 1332 5464
* 195 0
+ 5466 0
= 5467 0
spec 5457 0 1332
* 6 0
+ 5470 0
= 5471 1
mul0 195
law 5473
add0 5466
law 5475
subst 5472 5466 0 5474 5476
mp 5468 5469 5477
intro 5478
mp 5459 5465 5479
intro 5480
mp 5462 5463 5481
intro 5482
mp 5453 5454 5483
+ 447 5
= 5485 459
imp 5486 86
all 5487
imp 5488 86
imp 5489 86
imp 2979 5490
imp 5491 86
imp 5492 86
all 5493
imp 5494 86
mp 592 1332 1332
intro 5496
intro 5497
mp 594 1332 5498
intro 5499
dne 5500
* 439 1
+ 5502 5
= 5503 437
imp 5504 86
all 5505
imp 5506 86
imp 5507 86
imp 5363 5508
imp 5509 86
imp 5510 86
all 5511
imp 5512 86
= 6 459
imp 5514 86
s 170
+ 5516 1
= 5517 437
imp 5518 86
all 5519
imp 5520 86
+ 447 170
= 5522 459
imp 5523 86
all 5524
imp 5525 86
imp 5526 86
imp 5521 5527
imp 5528 86
spec 5511 6 1332
= 171 437
imp 5531 86
all 5532
imp 5533 86
imp 5122 86
s 459
+ 5536 1
= 5537 5
imp 5538 86
all 5539
imp 5540 86
imp 5535 5541
imp 2999 5542
spec 212 6 1332
spec 5543 459 5544
mp 5534 5545 1332
mp 5515 5546 1332
mp 5521 1332 5547
+ 587 6
= 5549 170
spec 5524 1 1332
+ 444 170
= 5552 1
s 588
+ 444 17
s 5555
= 5556 195
refl 5554
law 5558
subst 5557 588 17 1332 5559
addS 587 5
law 5561
subst 5553 5554 170 5560 5562
mp 5550 5551 5563
intro 5564
mp 5526 5548 5565
intro 5566
mp 5529 5530 5567
intro 5568
mp 5513 1332 5569
intro 5570
= 423 437
imp 5572 86
all 5573
imp 5574 86
+ 447 0
= 5576 459
imp 5577 86
all 5578
imp 5579 86
imp 5580 86
imp 5575 5581
imp 5582 86
spec 5511 0 1332
spec 581 114 1332
mp 5575 1332 5585
* 459 195
+ 5587 0
= 5588 170
spec 5578 195 1332
* 437 6
+ 5591 0
= 5592 1
+ 587 459
+ 444 437
= 5595 1
+ 61 1
+ 61 170
= 5597 5598
= 1 437
subst 5121 6 459 1332 5143
refl 459
law 5602
subst 5600 459 6 5601 5603
+ 55 6
refl 5605
law 5606
subst 5599 6 459 5604 5607
subst 5596 5549 170 5563 5608
mulS 459 1
law 5610
add0 5587
law 5612
subst 5593 5587 5594 5611 5613
subst 5593 5594 170 5609 5614
mp 5589 5590 5615
intro 5616
mp 5580 5586 5617
intro 5618
mp 5583 5584 5619
intro 5620
mp 5513 1332 5621
intro 5622
mp 5515 5571 5623
intro 5624
dne 5625
mp 5513 1332 5626
intro 5627
gen 5628
mp 591 5501 5629
intro 5630
dne 5631
intro 5632
mp 586 1332 1332
intro 5634
intro 5635
mp 594 1332 5636
intro 5637
dne 5638
mp 586 5633 5639
mp 5495 1332 5640
intro 5641
gen 5642
mp 597 1332 5643
intro 5644
dne 5645
intro 5646
gen 5647
mp 5443 5484 5648
gen 5649
mp 600 5431 5650
intro 5651
gen 5288
mp 582 5652 5653
intro 5654
mp 94 1332 2674
spec 89 1 1332
mp 89 1332 5657
intro 1332
intro 5659
gen 5660
mp 570 5658 5661
intro 5662
mp 573 5656 5663
intro 5664
gen 5665
mp 577 5655 5666
intro 5667
= 150 17
= 148 1
= 148 235
= 475 114
imp 5672 86
imp 474 5673
imp 5674 86
imp 5675 86
all 5676
imp 5677 86
imp 785 5678
imp 5679 86
imp 2266 5680
imp 5681 86
= 149 114
imp 5683 86
imp 474 5684
imp 5685 86
imp 5686 86
all 5687
imp 5688 86
imp 785 5689
imp 5690 86
imp 3413 5691
imp 5692 86
imp 2091 404
+ 1579 1
= 5695 129
imp 5696 86
imp 2096 5697
imp 5698 86
imp 5699 86
all 5700
imp 5701 86
imp 885 5702
imp 5703 86
imp 5694 5704
imp 5705 86
= 2285 129
imp 5707 86
imp 2096 5708
imp 5709 86
imp 5710 86
all 5711
imp 5712 86
imp 885 5713
imp 5714 86
imp 2284 5715
imp 5716 86
imp 5717 481
imp 5706 5718
imp 2610 493
+ 1475 1
= 5721 302
imp 5722 86
imp 3665 5723
imp 5724 86
imp 5725 86
all 5726
imp 5727 86
imp 913 5728
imp 5729 86
imp 5720 5730
imp 5731 86
imp 2610 193
= 3666 302
imp 5734 86
imp 3665 5735
imp 5736 86
imp 5737 86
all 5738
imp 5739 86
imp 913 5740
imp 5741 86
imp 5733 5742
imp 5743 86
imp 5744 106
imp 5732 5745
all 5746
= 503 369
imp 5748 86
imp 502 5749
imp 5750 86
imp 5751 86
all 5752
imp 5753 86
imp 498 5754
imp 5755 86
imp 494 5756
imp 5757 86
= 516 369
imp 5759 86
imp 502 5760
imp 5761 86
imp 5762 86
all 5763
imp 5764 86
imp 498 5765
imp 5766 86
imp 515 5767
imp 5768 86
imp 5769 106
imp 5758 5770
all 5771
all 5772
spec 532 17 1332
spec 5773 114 5774
spec 5747 5 5775
spec 5719 1 5776
mp 5693 5777 1332
+ 262 0
= 5779 17
imp 5780 86
imp 785 5781
imp 5782 86
= 2097 129
imp 5784 86
imp 2096 5785
imp 5786 86
imp 5787 86
all 5788
imp 5789 86
imp 885 5790
imp 5791 86
imp 2092 5792
imp 5793 86
imp 5675 5794
imp 5710 5732
all 5796
imp 3350 5758
all 5798
all 5799
spec 546 17 1332
spec 5800 114 5801
spec 5797 1 5802
spec 5795 0 5803
= 0 114
imp 5805 86
= 2 129
imp 5807 86
all 5808
imp 5809 86
spec 3019 114 3020
spec 104 114 1332
mp 5810 5811 5812
subst 193 0 114 1332 3025
mp 779 1332 5814
intro 5815
mp 5806 5813 5816
mp 785 1332 5817
+ 233 0
= 5819 1
subst 2619 262 1665 2411 2621
+ 1665 0
add0 1665
law 5823
= 5819 5185
refl 5779
law 5826
subst 5825 262 1665 2411 5827
subst 5820 5822 1665 5824 5828
subst 5820 1665 262 5821 5829
subst 5820 262 17 1332 5830
mp 5780 5818 5831
intro 5832
mp 5783 5804 5833
mp 5682 5778 5834
refl 150
law 5836
subst 5671 5 1 5835 5837
subst 5670 262 17 1332 5838
mp 5669 1332 5839
intro 5840
* 0 17
= 5842 1
= 3574 1
= 3574 61
refl 114
law 5846
subst 3307 114 0 1332 5847
refl 48
law 5849
subst 5845 0 114 5848 5850
subst 5844 262 17 1332 5851
= 1 3574
spec 49 1 1332
subst 5853 48 0 5854 5850
subst 5843 0 48 5855 3575
subst 5843 48 17 5852 5856
= 148 1638
subst 5858 114 0 1332 5837
subst 5670 3574 17 5857 5859
mp 5669 1332 5860
intro 5861
mp 2210 5841 5862
intro 5863
dne 5864
mp 5669 1332 5865
intro 5866
gen 5867
mp 265 1332 5868
intro 5869
dne 5870
intro 5871
intro 5872
gen 5873
gen 5874
gen 5875
mp 563 5668 5876
intro 5877
mp 494 1332 5301
spec 508 1 1332
mp 542 5880 1332
intro 5881
intro 5882
mp 511 5879 5883
intro 5884
intro 5885
gen 5886
gen 5887
gen 5888
gen 5889
mp 547 5878 5890
intro 5891
mp 498 3602 3029
mp 3421 1332 1332
intro 5894
intro 5895
mp 3423 1332 5896
intro 5897
dne 5898
mp 785 5899 5817
= 114 17
imp 5901 189
= 5695 369
imp 5903 86
imp 2096 5904
imp 5905 86
= 129 114
imp 5907 482
imp 5908 86
imp 5906 5909
imp 3642 5910
spec 3677 17 3745
spec 5911 1 5912
mp 3633 5913 1332
mp 3417 5914 1332
mp 5901 1332 1332
intro 5916
intro 5917
mp 5902 5915 5918
intro 5919
dne 5920
intro 5921
mp 3414 1332 1332
intro 5923
intro 5924
mp 3416 1332 5925
intro 5926
dne 5927
mp 3414 5922 5928
intro 5929
mp 474 1332 1332
intro 5931
intro 5932
mp 3416 1332 5933
intro 5934
dne 5935
mp 474 5930 5936
intro 5937
mp 3417 5938 1332
mp 5901 1332 5939
intro 5940
gen 5941
mp 3419 5900 5942
intro 5943
dne 5944
intro 5945
mp 504 5946 3803
intro 5947
mp 502 5948 3811
intro 5949
mp 507 5950 1332
mp 37 1332 5951
intro 5952
gen 5953
mp 509 5893 5954
intro 5955
dne 5956
mp 106 1332 5957
intro 5958
mp 515 1332 1332
intro 5960
intro 5961
mp 526 1332 5962
intro 5963
dne 5964
mp 404 5965 1332
subst 2937 1 0 5966 3911
mp 494 1332 1332
intro 5968
intro 5969
mp 513 1332 5970
intro 5971
dne 5972
mp 404 5973 1332
subst 481 0 1 5967 5974
mp 106 1332 5975
intro 5976
mp 405 5959 5977
intro 5978
dne 5979
intro 5980
intro 5981
gen 5982
gen 5983
gen 5984
gen 5985
mp 533 5892 5986
intro 5987
= 302 195
imp 5989 86
all 5990
spec 428 129 1332
= 423 459
imp 5993 86
all 5994
imp 5995 86
imp 5165 427
imp 5575 5997
spec 5281 170 5282
spec 5998 129 5999
spec 5285 17 5286
mp 3017 6001 3022
mp 5996 6000 6002
intro 3758
intro 6004
mp 469 1332 6005
intro 6006
dne 6007
mp 464 6003 6008
mp 885 5992 6009
= 129 17
imp 480 86
imp 6011 6012
imp 6013 86
= 438 6
imp 6015 86
all 6016
imp 6017 86
* 195 129
+ 6019 114
= 6020 369
imp 6021 86
imp 6018 6022
imp 6023 86
* 195 17
+ 6025 5
= 6026 369
imp 6027 86
imp 175 6028
imp 6029 86
= 115 302
imp 6031 86
all 6032
imp 6033 86
= 1837 114
imp 6035 86
all 6036
imp 6037 86
= 4624 5
imp 6039 86
all 6040
imp 6041 86
= 8 369
imp 6043 86
all 6044
imp 6045 86
= 302 1
imp 6046 6047
imp 6042 6048
spec 216 129 1332
spec 6049 17 6050
* 6 114
+ 6052 17
= 6053 915
+ 55 129
= 6055 915
imp 6056 2962
imp 6054 6057
imp 5155 6058
= 438 459
imp 6060 86
all 6061
imp 6062 86
* 170 5
+ 6064 114
= 6065 1012
+ 5335 302
= 6067 1012
imp 6068 206
imp 6066 6069
imp 6063 6070
all 6071
+ 439 1
= 6073 437
imp 6074 86
all 6075
imp 6076 86
+ 5348 129
= 6078 1048
+ 587 17
= 6080 1048
imp 6081 206
imp 6079 6082
imp 6077 6083
all 6084
all 6085
= 445 1107
= 448 1107
imp 6088 206
imp 6087 6089
imp 443 6090
all 6091
all 6092
all 6093
= 445 1167
= 448 1167
imp 6096 206
imp 6095 6097
imp 443 6098
all 6099
all 6100
all 6101
all 6102
spec 457 369 1332
spec 6103 1 6104
spec 6094 5 6105
spec 6086 114 6106
spec 6072 17 6107
spec 6059 129 6108
mp 175 6109 1332
mp 6027 6110 1332
mp 6021 6111 1332
mp 6038 6051 6112
= 6073 170
imp 6114 86
all 6115
imp 6116 86
* 6 302
+ 6118 129
= 6119 915
+ 55 17
= 6121 915
imp 6122 6046
imp 6120 6123
imp 6117 6124
s 369
+ 6126 1
= 6127 459
imp 6128 86
all 6129
imp 6130 86
+ 6064 302
= 6132 1012
+ 5335 114
= 6134 1012
imp 6135 206
imp 6133 6136
imp 6131 6137
all 6138
s 915
+ 6140 1
= 6141 437
imp 6142 86
all 6143
imp 6144 86
+ 5348 369
= 6146 1048
imp 6147 6082
imp 6145 6148
all 6149
all 6150
spec 6094 114 6105
spec 6151 5 6152
spec 6139 129 6153
spec 6125 17 6154
mp 6018 6155 1332
mp 6021 6156 1332
mp 6027 6157 1332
mp 6034 6113 6158
mp 6011 1332 6159
+ 6019 5
= 6020 6161
= 1752 42
imp 6163 6011
= 1838 13
imp 6165 3671
all 6166
spec 46 114 1332
spec 6167 5 6168
spec 6164 6019 6169
= 6119 1
= 915 1
= 6053 6121
subst 2237 129 17 6159 2252
refl 6026
law 6175
subst 6173 17 129 6174 6176
= 1 6053
subst 6178 6026 369 1332 6176
subst 6172 6026 6161 6177 6179
subst 6171 369 6161 6180 1332
mp 6162 6170 6181
mp 480 6160 6182
intro 6183
intro 6184
mp 6027 1332 1332
intro 6186
intro 6187
mp 6029 1332 6188
intro 6189
dne 6190
mp 6027 6185 6191
intro 6192
mp 175 1332 1332
intro 6194
intro 6195
mp 6029 1332 6196
intro 6197
dne 6198
mp 175 6193 6199
intro 6200
+ 1665 17
= 6202 915
imp 6203 86
imp 2999 6204
imp 6205 86
subst 6206 302 195 1332 1332
mp 6030 6201 6207
intro 6208
mp 6021 1332 1332
intro 6210
intro 6211
mp 6023 1332 6212
intro 6213
dne 6214
mp 6021 6209 6215
intro 6216
mp 6018 1332 1332
intro 6218
intro 6219
mp 6023 1332 6220
intro 6221
dne 6222
mp 6018 6217 6223
intro 6224
= 6073 5
imp 6226 86
all 6227
imp 6228 86
+ 1654 129
= 6230 915
imp 6231 86
imp 6229 6232
imp 6233 86
subst 6234 302 195 1332 1332
mp 6024 6225 6235
mp 6014 1332 6236
intro 6237
gen 6238
mp 5991 6010 6239
intro 6240
dne 6241
intro 6242
intro 6243
gen 6244
gen 6245
gen 6246
gen 6247
gen 6248
gen 6249
mp 492 5988 6250
intro 6251
* 439 17
+ 6253 129
s 6254
+ 6255 1
= 6256 6254
imp 6257 86
all 6258
imp 6259 86
spec 183 445 1332
* 439 5
+ 6262 114
+ 6263 1
= 6264 6254
imp 6265 86
all 6266
imp 6267 86
= 6256 6263
imp 6269 86
all 6270
imp 6271 86
* 6126 114
+ 6273 302
s 6274
+ 6275 1
* 6126 17
+ 6277 129
= 6276 6278
imp 6279 86
all 6280
imp 6281 86
+ 6278 1
= 6283 5
imp 6284 86
all 6285
imp 6286 86
= 6276 5
imp 6288 86
all 6289
imp 6290 86
imp 6287 6291
imp 6282 6292
* 6140 129
+ 6294 369
s 6295
+ 6296 1
= 6297 17
imp 6298 86
all 6299
imp 6300 86
= 6297 5
imp 6302 86
all 6303
imp 6304 86
imp 110 6305
imp 6301 6306
all 6307
s 445
spec 127 6309 1332
spec 6308 448 6310
spec 6293 445 6311
+ 6253 439
+ 6313 1
= 6314 6263
imp 6315 86
all 6316
imp 6317 86
= 6256 6313
imp 6319 86
all 6320
imp 6321 86
+ 6273 6126
= 6276 6323
imp 6324 86
all 6325
imp 6326 86
+ 6323 1
= 6328 5
imp 6329 86
all 6330
imp 6331 86
imp 6332 6291
imp 6327 6333
spec 6308 5595 6310
spec 6334 448 6335
+ 6253 437
+ 6337 1
= 6338 6313
imp 6339 86
all 6340
imp 6341 86
= 6256 6337
imp 6343 86
all 6344
imp 6345 86
+ 6273 439
= 6276 6347
imp 6348 86
all 6349
imp 6350 86
+ 6347 1
= 6352 5
imp 6353 86
all 6354
imp 6355 86
imp 6356 6291
imp 6351 6357
+ 444 459
spec 6308 6359 6310
spec 6358 5595 6360
= 6309 6359
= 6255 1
imp 6363 6291
spec 112 6309 1332
spec 6364 6359 6365
= 1 6337
addS 444 114
law 6368
refl 6359
law 6370
subst 6367 6359 6309 6369 6371
mp 6362 6366 6372
mp 6346 6361 6373
+ 6253 1
= 6375 6253
imp 6376 86
all 6377
imp 6378 86
+ 6273 1
= 6380 6273
imp 6381 86
all 6382
imp 6383 86
+ 6273 5
= 6352 6385
imp 6386 86
all 6387
imp 6388 86
imp 6229 6389
imp 6384 6390
+ 6294 1
= 6392 6294
imp 6393 86
all 6394
imp 6395 86
+ 6294 17
+ 6397 1
+ 6294 5
= 6398 6399
imp 6400 86
all 6401
imp 6402 86
imp 110 6403
imp 6396 6404
all 6405
s 1012
* 6407 302
+ 6408 1
= 6409 114
imp 6410 86
all 6411
imp 6412 86
+ 6408 17
+ 6414 1
= 6415 137
imp 6416 86
all 6417
imp 6418 86
imp 110 6419
imp 6413 6420
all 6421
all 6422
spec 146 444 1332
spec 6423 444 6424
spec 6406 459 6425
spec 6391 437 6426
spec 99 444 1332
mp 6379 6427 6428
mp 443 6429 1332
mp 6342 6374 6430
mp 6322 6336 6431
+ 6262 1
= 6433 6263
imp 6434 86
all 6435
imp 6436 86
= 6314 6262
imp 6438 86
all 6439
imp 6440 86
= 6328 6277
imp 6442 86
all 6443
imp 6444 86
+ 6277 1
= 6446 5
imp 6447 86
all 6448
imp 6449 86
imp 6450 6332
imp 6445 6451
+ 6294 6140
+ 6453 1
= 6454 17
imp 6455 86
all 6456
imp 6457 86
= 6454 5
imp 6459 86
all 6460
imp 6461 86
imp 110 6462
imp 6458 6463
all 6464
spec 127 5595 1332
spec 6465 447 6466
spec 6452 448 6467
* 439 170
+ 6469 1
= 6470 6262
imp 6471 86
all 6472
imp 6473 86
= 6314 6469
imp 6475 86
all 6476
imp 6477 86
* 6126 459
= 6328 6479
imp 6480 86
all 6481
imp 6482 86
+ 6479 1
= 6484 5
imp 6485 86
all 6486
imp 6487 86
imp 6488 6332
imp 6483 6489
spec 6465 5591 6466
spec 6490 447 6491
= 5595 5591
= 6313 1
imp 6494 6332
spec 112 5595 1332
spec 6495 5591 6496
= 1 6469
mulS 437 5
law 6499
refl 5591
law 6501
subst 6498 5591 5595 6500 6502
mp 6493 6497 6503
mp 6478 6492 6504
= 6073 439
imp 6506 86
all 6507
imp 6508 86
= 6127 6126
imp 6510 86
all 6511
imp 6512 86
* 6126 5
= 6484 6514
imp 6515 86
all 6516
imp 6517 86
imp 2999 6518
imp 6513 6519
= 6141 6140
imp 6521 86
all 6522
imp 6523 86
* 6140 17
+ 6525 1
* 6140 5
= 6526 6527
imp 6528 86
all 6529
imp 6530 86
imp 110 6531
imp 6524 6532
all 6533
+ 6407 1
= 6535 114
imp 6536 86
all 6537
imp 6538 86
* 6407 17
+ 6540 1
= 6541 150
imp 6542 86
all 6543
imp 6544 86
imp 110 6545
imp 6539 6546
all 6547
all 6548
spec 159 437 1332
spec 6549 437 6550
spec 6534 6 6551
spec 6520 1 6552
spec 99 437 1332
mp 6509 6553 6554
mp 188 6555 1332
mp 6474 6505 6556
mp 6441 6468 6557
= 448 448
spec 6435 17 1332
refl 448
law 6561
mp 6559 6560 6562
intro 6563
mp 6437 6558 6564
mp 6318 6432 6565
mp 6272 6312 6566
= 448 445
= 6263 1
imp 6569 6287
spec 112 448 1332
spec 6570 445 6571
= 1 6254
refl 445
law 6574
subst 6573 445 302 1332 6575
subst 6569 302 445 6576 1332
mp 6568 6572 6577
mp 6268 6567 6578
mp 6260 6261 6579
intro 6580
imp 206 86
spec 435 1 1332
spec 434 5 6583
mp 6582 6584 1332
mp 188 6581 6585
intro 6586
dne 6587
intro 6588
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
gen 6594
gen 6595
gen 6596
mp 458 6252 6597
intro 6598
imp 2937 86
spec 212 1 1332
spec 211 5 6601
imp 123 86
= 8 114
imp 6604 86
all 6605
imp 6606 86
imp 6603 6607
spec 208 5 1332
spec 6608 1 6609
mp 202 6610 1332
mp 206 6602 6611
imp 481 123
spec 112 5 1332
spec 6613 1 6614
subst 2937 1 5 1332 3911
mp 106 6615 6616
mp 110 1332 6617
intro 6618
mp 6600 6612 6619
intro 6620
gen 6621
gen 6622
mp 436 6599 6623
intro 6624
spec 200 1 1332
mp 194 6626 3914
intro 6627
gen 6628
mp 429 6625 6629
intro 6630
subst 5853 48 5 1332 5850
subst 481 48 0 5854 6632
mp 493 1332 6633
intro 6634
gen 6635
mp 419 1332 6636
intro 6637
dne 6638
intro 6639
gen 6640
mp 422 6631 6641
intro 6642
spec 264 1 1332
= 129 195
imp 6645 86
all 6646
spec 200 114 1332
mp 2210 6648 1332
* 150 195
= 6650 222
* 148 195
* 114 195
= 6652 6653
= 148 114
imp 6654 6655
* 1579 195
= 6657 223
= 1579 5
imp 6658 6659
all 6660
spec 231 150 1332
spec 6661 17 6662
spec 6656 1 6663
* 148 1
= 6665 262
* 148 302
= 6667 1
* 1591 17
= 6669 1
subst 6670 148 864 1793 1332
* 5 372
= 1 6669
* 918 17
= 6674 1
* 129 859
= 6676 1
* 1640 129
* 864 1
* 17 235
= 6679 6680
spec 1812 114 1813
spec 6681 129 6682
= 6667 1654
spec 1700 5 1701
refl 2758
law 6686
subst 6684 150 1640 6685 6687
= 1 6667
* 129 67
= 6665 6690
spec 2734 5 2735
spec 6691 129 6692
subst 6689 2758 2749 6693 6687
subst 6677 2758 6678 6688 6694
subst 6677 6678 6672 6683 6695
* 129 1473
= 6697 235
spec 1791 5 1792
refl 2772
law 6700
subst 6698 233 2316 6699 6701
* 918 1
* 129 306
= 6703 6704
spec 2734 129 2735
spec 6705 5 6706
subst 6675 2772 2749 6702 6707
subst 6675 2749 6672 6696 6708
= 6669 1638
spec 1791 114 1792
refl 2696
law 6712
subst 6710 465 372 6711 6713
subst 6670 2746 6672 6709 6714
subst 6673 2696 6672 6715 6713
subst 6668 6678 6672 6683 6688
subst 6668 6672 2696 6716 6717
subst 6668 2696 864 6671 6718
subst 6666 129 195 1332 6719
mp 6651 6664 6720
mp 5669 1332 6721
intro 6722
gen 6723
mp 6647 6649 6724
intro 6725
dne 6726
mp 294 6644 6727
intro 6728
mp 266 1332 6729
intro 6730
gen 6731
mp 410 1332 6732
intro 6733
dne 6734
intro 6735
intro 6736
gen 6737
gen 6738
gen 6739
mp 416 6643 6740
intro 6741
imp 134 86
= 115 129
imp 6744 86
all 6745
= 1837 5
imp 6747 86
all 6748
imp 6749 86
imp 6750 86
= 8 302
imp 6752 86
all 6753
imp 6754 86
imp 6751 6755
spec 208 114 1332
spec 6756 17 6757
mp 6743 6758 1332
= 3965 3320
imp 6760 86
all 6761
imp 6762 86
imp 6763 86
all 6764
imp 6765 86
imp 6766 297
imp 297 6766
imp 6768 86
imp 6767 6769
= 130 302
+ 369 233
+ 915 235
= 6772 6773
imp 6774 86
all 6775
imp 6776 86
imp 6777 86
all 6778
imp 6779 86
imp 6780 274
imp 274 6780
imp 6782 86
imp 6781 6783
imp 6784 86
imp 6771 6785
+ 915 303
= 6787 316
imp 6788 86
all 6789
imp 6790 86
imp 6791 86
all 6792
imp 6793 86
imp 6794 357
imp 357 6794
imp 6796 86
imp 6795 6797
imp 6798 86
imp 6747 6799
all 6800
imp 4258 2527
imp 2527 4258
imp 6803 86
imp 6802 6804
imp 6805 86
imp 107 6806
all 6807
all 6808
spec 366 5 1332
spec 6809 114 6810
spec 6801 129 6811
spec 6786 1 6812
mp 6744 6813 1332
mp 6768 1332 1332
intro 6815
intro 6816
mp 6770 6814 6817
intro 6818
dne 6819
imp 1925 274
spec 6821 1 1332
+ 918 916
+ 914 919
= 6823 6824
imp 6825 86
all 6826
imp 6827 86
imp 6828 86
all 6829
imp 6830 86
imp 6831 385
imp 385 6831
imp 6833 86
imp 6832 6834
+ 869 67
= 6836 864
= 1629 368
+ 1029 1027
+ 1026 1030
= 6839 6840
imp 6841 86
all 6842
imp 6843 86
imp 6844 86
all 6845
imp 6846 86
= 919 5
imp 6848 86
all 6849
imp 6850 86
imp 6847 6851
imp 6851 6847
imp 6853 86
imp 6852 6854
imp 6855 86
imp 6838 6856
+ 918 1
= 6858 5
+ 1051 1049
+ 114 1052
= 6860 6861
imp 6862 86
all 6863
imp 6864 86
imp 6865 86
all 6866
imp 6867 86
= 1030 5
imp 6869 86
all 6870
imp 6871 86
imp 6868 6872
imp 6872 6868
imp 6874 86
imp 6873 6875
imp 6876 86
imp 6859 6877
all 6878
+ 129 1108
= 6880 1394
imp 6881 86
all 6882
imp 6883 86
imp 6884 86
all 6885
imp 6886 86
= 1052 5
imp 6888 86
all 6889
imp 6890 86
imp 6887 6891
imp 6891 6887
imp 6893 86
imp 6892 6894
imp 6895 86
imp 107 6896
all 6897
all 6898
spec 366 302 1332
spec 6899 869 6900
spec 6879 864 6901
spec 6857 67 6902
+ 372 150
= 6904 1
* 17 115
* 114 5063
= 6907 262
refl 6906
law 6909
subst 6908 115 129 1332 6910
+ 1638 869
= 1 6907
= 6907 1
* 17 4670
+ 5 129
* 114 6916
= 6917 1
+ 67 869
+ 150 372
= 6920 1630
refl 6919
law 6922
subst 6921 67 1638 1689 6923
* 114 8
+ 150 262
= 6925 6926
* 129 8
+ 233 235
= 6928 6929
all 6930
spec 71 17 1332
spec 6931 1 6932
spec 6927 114 6933
subst 6918 6919 6912 6924 6934
spec 1753 1 1754
subst 6908 115 4670 6936 6910
subst 6914 6915 6912 6935 6937
subst 6913 6906 6912 6938 6910
+ 869 1638
spec 1631 1638 1632
= 6904 1629
refl 6836
law 6943
subst 6942 67 1638 1689 6944
subst 6905 6940 6912 6941 6945
subst 6905 6912 6906 6939 6946
subst 6905 6906 864 6911 6947
mp 6837 6903 6948
mp 6832 1332 1332
intro 6950
intro 6951
mp 6835 6949 6952
intro 6953
dne 6954
= 1028 4173
imp 6956 86
all 6957
imp 6958 86
imp 6959 86
all 6960
imp 6961 86
= 4214 6840
imp 6963 86
all 6964
imp 6965 86
imp 6966 86
all 6967
imp 6968 86
imp 6962 6969
+ 114 1049
= 6971 1340
imp 6972 86
all 6973
imp 6974 86
imp 6975 86
all 6976
imp 6977 86
= 1350 6861
imp 6979 86
all 6980
imp 6981 86
imp 6982 86
all 6983
imp 6984 86
imp 6978 6985
all 6986
spec 255 302 1332
spec 6987 864 6988
spec 6970 869 6989
mp 927 6990 1332
mp 6831 6955 6991
mp 385 6822 6992
mp 297 6820 6993
mp 6766 1332 6994
intro 6995
gen 6996
mp 6746 6759 6997
intro 6998
dne 6999
mp 4161 4162 7000
mp 396 1332 7001
intro 7002
imp 4124 297
imp 297 4124
imp 7005 86
imp 7004 7006
= 1837 129
+ 369 235
= 4134 7009
imp 7010 86
all 7011
imp 7012 86
imp 7013 86
all 7014
imp 7015 86
imp 7016 274
imp 274 7016
imp 7018 86
imp 7017 7019
imp 7020 86
imp 7008 7021
+ 1012 303
= 7023 316
imp 7024 86
all 7025
imp 7026 86
imp 7027 86
all 7028
imp 7029 86
imp 7030 357
imp 357 7030
imp 7032 86
imp 7031 7033
imp 7034 86
imp 6039 7035
all 7036
spec 6809 129 6810
spec 7037 114 7038
spec 7022 1 7039
mp 131 7040 1332
mp 7005 1332 1332
intro 7042
intro 7043
mp 7007 7041 7044
intro 7045
dne 7046
imp 927 385
imp 385 927
imp 7049 86
imp 7048 7050
+ 864 67
= 7052 869
= 1852 372
imp 1038 6851
imp 6851 1038
imp 7056 86
imp 7055 7057
imp 7058 86
imp 7054 7059
+ 914 1
= 7061 5
= 1050 6861
imp 7063 86
all 7064
imp 7065 86
imp 7066 86
all 7067
imp 7068 86
imp 7069 6872
imp 6872 7069
imp 7071 86
imp 7070 7072
imp 7073 86
imp 7062 7074
all 7075
spec 6899 864 6900
spec 7076 869 7077
spec 7060 67 7078
+ 368 150
= 7080 1
* 17 130
+ 302 5
* 114 7083
= 7084 262
refl 7082
law 7086
subst 7085 130 114 1332 7087
+ 1638 864
= 1 7084
= 7084 1
* 17 1752
+ 5 302
* 114 7093
= 7094 1
+ 67 864
+ 150 368
= 7097 1853
refl 7096
law 7099
subst 7098 67 1638 1689 7100
spec 6927 129 6933
subst 7095 7096 7089 7101 7102
spec 1839 1 1840
subst 7085 130 1752 7104 7087
subst 7091 7092 7089 7103 7105
subst 7090 7082 7089 7106 7087
+ 864 1638
spec 1854 1638 1855
= 7080 1852
refl 7052
law 7111
subst 7110 67 1638 1689 7112
subst 7081 7108 7089 7109 7113
subst 7081 7089 7082 7107 7114
subst 7081 7082 869 7088 7115
mp 7053 7079 7116
mp 7048 1332 1332
intro 7118
intro 7119
mp 7051 7117 7120
intro 7121
dne 7122
mp 927 7123 1332
mp 385 6822 7124
mp 297 7047 7125
mp 4124 1332 7126
intro 7127
gen 7128
mp 133 1332 7129
intro 7130
dne 7131
mp 396 1332 7132
intro 7133
mp 6743 7003 7134
intro 7135
dne 7136
intro 7137
intro 7138
gen 7139
gen 7140
gen 7141
gen 7142
gen 7143
mp 403 6742 7144
intro 7145
+ 135 306
= 315 7147
imp 7148 86
all 7149
imp 7150 86
imp 7151 86
all 7152
imp 7153 86
imp 7154 357
imp 357 7154
imp 7156 86
imp 7155 7157
+ 302 17
+ 7159 373
= 4028 7160
imp 7161 86
all 7162
imp 7163 86
imp 7164 86
all 7165
imp 7166 86
imp 7167 2527
imp 2527 7167
imp 7169 86
imp 7168 7170
imp 7171 86
+ 337 919
= 4043 7173
imp 7174 86
all 7175
imp 7176 86
imp 7177 86
all 7178
imp 7179 86
imp 7180 2311
imp 2311 7180
imp 7182 86
imp 7181 7183
imp 7184 86
all 7185
spec 352 114 1332
spec 7186 17 7187
spec 7172 1 7188
mp 7155 1332 1332
intro 7190
intro 7191
mp 7158 7189 7192
intro 7193
dne 7194
= 1 137
refl 25
law 7197
subst 7196 25 5 1332 7198
subst 4036 5 25 7199 1332
mp 7154 7195 7200
intro 7201
mp 358 1332 7202
mp 7156 1332 1332
intro 7204
intro 7205
mp 7158 7189 7206
intro 7207
dne 7208
mp 357 7209 1332
subst 4036 25 5 1332 7210
intro 7211
mp 359 7203 7212
intro 7213
intro 7214
gen 7215
gen 7216
gen 7217
gen 7218
mp 367 7146 7219
intro 7220
+ 0 235
= 244 7222
imp 7223 86
all 7224
imp 7225 86
imp 7226 86
all 7227
imp 7228 86
+ 17 303
+ 0 306
= 7230 7231
imp 7232 86
all 7233
imp 7234 86
imp 7235 86
all 7236
imp 7237 86
imp 7238 357
spec 299 17 1332
spec 7239 1 7240
+ 337 233
+ 3384 235
= 7242 7243
imp 7244 86
all 7245
imp 7246 86
imp 7247 86
all 7248
imp 7249 86
+ 305 303
+ 5127 306
= 7251 7252
imp 7253 86
all 7254
imp 7255 86
imp 7256 86
all 7257
imp 7258 86
= 685 7231
imp 7260 86
all 7261
imp 7262 86
imp 7263 86
all 7264
imp 7265 86
imp 7259 7266
+ 301 370
+ 305 373
= 7268 7269
imp 7270 86
all 7271
imp 7272 86
imp 7273 86
all 7274
imp 7275 86
imp 7276 4258
all 7277
+ 301 916
+ 305 919
= 7279 7280
imp 7281 86
all 7282
imp 7283 86
imp 7284 86
all 7285
imp 7286 86
+ 129 916
= 7288 3242
imp 7289 86
all 7290
imp 7291 86
imp 7292 86
all 7293
imp 7294 86
imp 7287 7295
all 7296
all 7297
spec 327 17 1332
spec 7298 1 7299
spec 7278 0 7300
spec 7267 5 7301
+ 129 114
+ 7303 303
= 7304 686
imp 7305 86
all 7306
imp 7307 86
imp 7308 86
all 7309
imp 7310 86
= 1 5127
refl 5125
law 7313
subst 7312 5125 5 5131 7314
= 7230 3223
imp 7316 86
all 7317
imp 7318 86
imp 7319 86
all 7320
imp 7321 86
refl 8
law 7323
imp 700 7322
+ 114 370
= 7326 4029
imp 7327 86
all 7328
imp 7329 86
imp 7330 86
all 7331
imp 7332 86
= 3298 4251
imp 7334 86
all 7335
imp 7336 86
imp 7337 86
all 7338
imp 7339 86
imp 7333 7340
all 7341
spec 255 17 1332
spec 7342 5 7343
spec 7325 8 7344
mp 345 7345 1332
subst 7322 8 8 7324 7346
subst 7311 5 5125 7315 7347
mp 7250 7302 7348
mp 7229 7241 7349
intro 7350
mp 346 1332 7351
= 7242 245
imp 7353 86
all 7354
imp 7355 86
imp 7356 86
all 7357
imp 7358 86
+ 7303 306
= 7230 7360
imp 7361 86
all 7362
imp 7363 86
imp 7364 86
all 7365
imp 7366 86
imp 7311 7367
spec 7342 8 7343
spec 7368 5 7369
+ 129 0
+ 7371 306
= 7230 7372
imp 7373 86
all 7374
imp 7375 86
imp 7376 86
all 7377
imp 7378 86
imp 7266 7259
imp 4258 7276
all 7381
imp 7295 7287
all 7383
all 7384
spec 332 17 1332
spec 7385 1 7386
spec 7382 0 7387
spec 7380 5 7388
imp 357 7238
spec 335 17 1332
spec 7390 1 7391
mp 274 7392 1332
mp 7229 7389 7393
subst 7379 8 8 7324 7394
subst 7311 5125 5 5131 7395
mp 7359 7370 7396
intro 7397
mp 347 7352 7398
intro 7399
gen 7400
gen 7401
gen 7402
mp 353 7221 7403
intro 7404
= 234 7222
imp 7406 86
all 7407
imp 7408 86
imp 7409 86
all 7410
imp 7411 86
+ 17 3380
= 7413 286
imp 7414 86
all 7415
imp 7416 86
spec 7410 0 1332
+ 5 3373
= 7419 3931
spec 7415 1 1332
= 7413 1
= 150 1
+ 0 150
= 1 7424
= 7424 1
+ 0 1638
spec 3 1638 1332
= 7424 2
refl 3931
law 7430
subst 7429 67 1638 1689 7431
subst 7426 7427 1638 7428 7432
subst 7425 3931 1638 7433 7431
subst 7423 1638 3931 7434 1689
subst 2312 67 5 1332 2314
subst 481 67 3931 7435 7436
= 7413 25
refl 7419
law 7439
subst 7438 3373 0 3389 7440
subst 7422 5125 5 5131 7441
subst 7422 5 3931 7437 7442
mp 7420 7421 7443
intro 7444
mp 7417 7418 7445
intro 7446
mp 7412 1332 7447
intro 7448
gen 7449
mp 296 1332 7450
intro 7451
dne 7452
intro 7453
gen 7454
gen 7455
mp 336 7405 7456
intro 7457
+ 114 302
+ 7459 370
+ 114 129
+ 7461 373
= 7460 7462
imp 7463 86
all 7464
imp 7465 86
imp 7466 86
all 7467
imp 7468 86
+ 129 369
+ 7470 916
+ 129 302
+ 7472 919
= 7471 7473
imp 7474 86
all 7475
imp 7476 86
imp 7477 86
all 7478
imp 7479 86
+ 7459 1475
= 7481 7462
imp 7482 86
all 7483
imp 7484 86
spec 7478 5 1332
spec 7483 1 1332
= 7481 1
+ 17 315
+ 114 1615
= 7490 1
+ 17 316
+ 114 1619
= 7493 1
+ 1654 305
+ 7461 370
= 1 7496
= 7496 1
+ 305 1654
+ 7461 1656
= 7500 1
+ 17 1709
+ 1656 1
+ 114 7503
+ 1656 115
= 7504 7505
+ 129 8
+ 5 130
= 7507 7508
all 7509
spec 34 17 1332
spec 7510 1654 7511
spec 7506 114 7512
+ 17 1751
+ 129 1656
+ 114 7515
= 7516 115
refl 7514
law 7518
subst 7517 1751 1709 1755 7519
+ 7461 1
+ 114 130
= 7521 7522
= 5064 7507
all 7524
spec 23 17 1332
spec 7525 114 7526
spec 7523 1654 7527
subst 7501 7514 7502 7520 7528
subst 7501 7502 7495 7513 7529
= 7496 7521
refl 307
law 7532
subst 7531 306 1654 1667 7533
subst 7498 7499 7495 7530 7534
subst 7497 307 7495 7535 7533
= 7493 115
refl 7492
law 7538
subst 7537 316 1709 1760 7539
subst 7494 7502 7495 7513 7540
subst 7494 7495 307 7536 7541
= 7490 115
refl 7489
law 7544
subst 7543 315 316 1332 7545
subst 7491 7492 307 7542 7546
+ 1774 301
= 1 7490
+ 17 1775
+ 1777 1
+ 114 7551
+ 1777 115
= 7552 7553
spec 7510 1774 7511
spec 7554 129 7555
subst 7543 315 1775 1847 7545
subst 7491 7550 7548 7556 7557
subst 7549 7489 7548 7558 7545
+ 301 1774
+ 7459 1777
= 7561 1
+ 17 1836
+ 302 1777
+ 114 7564
= 7565 115
refl 7563
law 7567
subst 7566 1836 1775 1841 7568
+ 7459 1
+ 114 1837
= 7570 7571
spec 7525 129 7526
spec 7572 1774 7573
subst 7562 7563 7550 7569 7574
subst 7562 7550 7548 7556 7575
= 7481 7570
refl 304
law 7578
subst 7577 303 1774 1843 7579
subst 7488 7560 7548 7576 7580
subst 7488 7548 7489 7559 7581
subst 7488 7489 307 7547 7582
mp 308 7487 7583
intro 7584
mp 7485 7486 7585
intro 7586
mp 7480 1332 7587
intro 7588
gen 7589
mp 319 1332 7590
intro 7591
dne 7592
mp 7469 1332 7593
intro 7594
gen 7595
mp 322 1332 7596
intro 7597
dne 7598
intro 7599
gen 7600
gen 7601
gen 7602
gen 7603
mp 333 7458 7604
intro 7605
+ 302 919
= 4196 7607
imp 7608 86
all 7609
imp 7610 86
imp 7611 86
all 7612
imp 7613 86
= 1615 4188
imp 7615 86
all 7616
imp 7617 86
spec 7612 5 1332
spec 7616 1 1332
= 7489 7492
+ 1 1615
+ 1 1619
= 7622 7623
= 1615 1619
imp 7624 7625
+ 1 4579
= 7627 13
= 4579 5
imp 7628 7629
all 7630
spec 46 315 1332
spec 7631 316 7632
spec 7626 17 7633
= 1 7493
subst 7635 7492 7495 7541 7539
subst 7498 7495 7492 7636 7535
subst 7488 307 7492 7637 1332
= 1 7481
subst 7639 304 7548 7581 7579
subst 7491 7548 304 7640 7558
subst 7491 304 7492 7638 7641
mp 7621 7634 7642
mp 317 7620 7643
intro 7644
mp 7618 7619 7645
intro 7646
mp 7614 1332 7647
intro 7648
gen 7649
mp 310 1332 7650
intro 7651
dne 7652
mp 4195 1332 7653
intro 7654
gen 7655
mp 313 1332 7656
intro 7657
dne 7658
intro 7659
gen 7660
gen 7661
gen 7662
gen 7663
mp 328 7606 7664
intro 7665
+ 114 148
= 235 7667
imp 7668 86
all 7669
imp 7670 86
= 235 148
imp 7672 86
all 7673
imp 7674 86
= 306 5063
imp 7676 86
all 7677
imp 7678 86
= 306 129
imp 7680 86
all 7681
imp 7682 86
imp 7679 7683
imp 2527 7684
= 373 18
imp 7686 86
all 7687
imp 7688 86
= 373 17
imp 7690 86
all 7691
imp 7692 86
imp 7689 7693
imp 2311 7694
all 7695
spec 283 114 1332
spec 7696 17 7697
spec 7685 150 7698
= 150 150
spec 7673 5 1332
mp 7700 7701 5837
intro 7702
mp 7675 7699 7703
= 262 285
spec 7669 1 1332
= 233 1
= 1 7667
refl 285
law 7709
subst 7708 285 286 1332 7710
+ 0 233
= 1 7712
= 7712 1
+ 0 1665
spec 3 1665 1332
= 7712 2
refl 286
law 7718
subst 7717 262 1665 2411 7719
subst 7714 7715 1665 7716 7720
subst 7713 286 1665 7721 7719
subst 7707 1665 286 7722 2411
subst 7707 286 285 7711 7723
mp 7705 7706 7724
intro 7725
mp 7671 7704 7726
mp 710 1332 7727
intro 7728
gen 7729
mp 289 1332 7730
intro 7731
dne 7732
mp 266 1332 7733
intro 7734
gen 7735
mp 292 1332 7736
intro 7737
dne 7738
intro 7739
gen 7740
gen 7741
mp 300 7666 7742
intro 7743
+ 5 17
= 262 7745
imp 7746 86
all 7747
imp 7748 86
= 235 18
imp 7750 86
all 7751
imp 7752 86
imp 7753 357
imp 2808 7754
= 306 18
imp 7756 86
all 7757
imp 7758 86
imp 7759 2527
imp 2283 7760
all 7761
spec 278 17 1332
spec 7762 1 7763
spec 7755 5 7764
mp 274 7765 1332
spec 3498 1 3499
subst 357 8 13 7767 1332
mp 7749 7766 7768
intro 7769
intro 7770
gen 7771
gen 7772
gen 7773
mp 284 7744 7774
intro 7775
= 235 337
imp 7777 86
all 7778
+ 7303 1
= 7780 129
imp 7781 86
all 7782
imp 7783 86
spec 94 129 1332
subst 2311 0 17 5297 7785
intro 7786
= 115 0
imp 7788 86
all 7789
imp 7790 86
spec 260 17 1332
+ 0 129
= 7521 7793
imp 7794 86
all 7795
imp 7796 86
+ 0 5
= 5064 7798
imp 7799 86
all 7800
imp 7801 86
= 130 0
imp 7803 86
all 7804
imp 7805 86
imp 7802 7806
+ 7083 1
= 7808 18
imp 7809 86
all 7810
imp 7811 86
= 1837 17
imp 7813 86
all 7814
imp 7815 86
imp 7812 7816
all 7817
spec 168 17 1332
spec 7818 0 7819
spec 7807 114 7820
= 7780 7793
imp 7822 86
all 7823
imp 7824 86
= 7521 7303
imp 7826 86
all 7827
imp 7828 86
+ 7472 1
+ 302 129
= 7830 7831
imp 7832 86
all 7833
imp 7834 86
+ 7831 1
= 7836 5
imp 7837 86
all 7838
imp 7839 86
= 7830 5
imp 7841 86
all 7842
imp 7843 86
imp 7840 7844
imp 7835 7845
+ 0 114
+ 302 369
+ 7848 1
= 7849 17
imp 7850 86
all 7851
imp 7852 86
= 7849 5
imp 7854 86
all 7855
imp 7856 86
imp 110 7857
imp 7853 7858
all 7859
spec 127 305 1332
spec 7860 337 7861
spec 7846 7847 7862
= 305 337
= 7461 1
imp 7865 7844
spec 112 305 1332
spec 7866 337 7867
= 1 7303
spec 1753 17 1754
refl 337
law 7871
subst 7869 337 305 7870 7872
mp 7864 7868 7873
mp 7829 7863 7874
= 130 7793
imp 7876 86
all 7877
imp 7878 86
= 7836 302
imp 7880 86
all 7881
imp 7882 86
imp 6750 7840
imp 7883 7884
+ 369 302
+ 7886 1
= 7887 17
imp 7888 86
all 7889
imp 7890 86
= 7887 5
imp 7892 86
all 7893
imp 7894 86
imp 110 7895
imp 7891 7896
all 7897
spec 127 337 1332
spec 7898 114 7899
spec 7885 7847 7900
mp 7784 7901 1332
= 114 7847
= 129 1
imp 7904 6750
spec 112 114 1332
spec 7905 7847 7906
= 1 7793
spec 3 114 1332
refl 7847
law 7910
subst 7908 7847 114 7909 7911
mp 7903 7907 7912
mp 7879 7902 7913
mp 7825 7875 7914
mp 7797 7821 7915
mp 7791 7792 7916
mp 404 7787 7917
intro 7918
all 5708
imp 7920 86
= 7780 303
imp 7922 86
all 7923
imp 7924 86
= 7836 1475
imp 7926 86
all 7927
imp 7928 86
= 5721 5
imp 7930 86
all 7931
imp 7932 86
imp 7933 7840
imp 7929 7934
spec 7898 235 7899
spec 7935 114 7936
= 337 235
= 7303 1
imp 7939 7840
spec 112 337 1332
spec 7940 235 7941
= 1 303
refl 235
law 7944
subst 7943 235 337 1332 7945
mp 7938 7942 7946
mp 7925 7937 7947
all 5785
imp 7949 86
= 2285 1473
imp 7951 86
all 7952
imp 7953 86
= 5721 1644
imp 7955 86
all 7956
imp 7957 86
+ 1644 1
= 7959 5
imp 7960 86
all 7961
imp 7962 86
imp 7963 7933
imp 7958 7964
+ 4290 1
= 7966 17
imp 7967 86
all 7968
imp 7969 86
= 7966 5
imp 7971 86
all 7972
imp 7973 86
imp 110 7974
imp 7970 7975
all 7976
spec 127 235 1332
spec 7977 233 7978
spec 7965 114 7979
= 1837 302
imp 7981 86
all 7982
imp 7983 86
= 4624 369
imp 7985 86
all 7986
imp 7987 86
= 5721 370
imp 7989 86
all 7990
imp 7991 86
imp 110 7992
imp 7988 7993
= 4867 915
imp 7995 86
all 7996
imp 7997 86
+ 4444 1
= 7999 916
imp 8000 86
all 8001
imp 8002 86
imp 110 8003
imp 7998 8004
all 8005
= 4922 114
imp 8007 86
all 8008
imp 8009 86
+ 4583 1
= 8011 150
imp 8012 86
all 8013
imp 8014 86
imp 110 8015
imp 8010 8016
all 8017
all 8018
spec 159 129 1332
spec 8019 129 8020
spec 8006 1 8021
spec 7994 5 8022
spec 99 129 1332
mp 7984 8023 8024
mp 206 8025 6611
mp 7954 7980 8026
= 233 114
= 1473 1
imp 8029 7963
spec 112 233 1332
spec 8030 114 8031
mp 8028 8032 1332
mp 7950 8027 8033
mp 7921 7948 8034
mp 7784 7919 8035
mp 2812 1332 8036
intro 8037
= 373 129
imp 8039 86
all 8040
imp 8041 86
spec 8040 1 1332
= 3223 7303
+ 1 370
= 8045 1752
= 370 129
imp 8046 8047
+ 1 4444
= 8049 13
= 4444 5
imp 8050 8051
all 8052
spec 46 306 1332
spec 8053 114 8054
spec 8048 129 8055
= 4028 1
+ 1473 306
+ 1644 370
= 8059 1
* 302 25
* 369 137
= 8062 1
= 8062 373
refl 8061
law 8065
subst 8064 25 5 1332 8066
subst 8063 303 7303 1332 8067
= 1 8062
* 369 115
+ 1644 373
= 8070 8071
* 915 8
+ 916 919
= 8073 8074
all 8075
spec 71 302 1332
spec 8076 17 8077
spec 8072 1 8078
subst 8069 8061 8058 8079 8066
subst 8060 8061 7303 8068 8080
= 4028 8045
= 1 1644
refl 1473
law 8084
subst 8083 1473 129 1332 8085
refl 3223
law 8087
subst 8082 129 1473 8086 8088
subst 8057 8058 7303 8081 8089
mp 8044 8056 8090
mp 2809 8043 8091
intro 8092
mp 8042 1332 8093
intro 8094
gen 8095
mp 109 1332 8096
intro 8097
dne 8098
mp 2812 1332 8099
intro 8100
mp 202 8038 8101
intro 8102
dne 8103
mp 2812 1332 8104
intro 8105
gen 8106
mp 7779 1332 8107
intro 8108
dne 8109
mp 2808 1332 8110
intro 8111
gen 8112
mp 265 1332 8113
intro 8114
dne 8115
intro 8116
intro 8117
gen 8118
gen 8119
gen 8120
mp 279 7776 8121
intro 8122
spec 216 1 1332
spec 215 0 8124
mp 259 8125 1332
mp 104 8126 3844
intro 8127
gen 8128
mp 261 8123 8129
intro 8130
spec 3236 1 1332
= 236 234
spec 3225 5 1332
+ 129 1473
= 1 8135
refl 234
law 8137
subst 8136 234 236 1332 8138
mp 8133 8134 8139
intro 8140
mp 3227 8132 8141
intro 8142
mp 3238 1332 8143
intro 8144
gen 8145
mp 239 1332 8146
intro 8147
dne 8148
mp 3230 1332 8149
intro 8150
gen 8151
mp 242 1332 8152
intro 8153
dne 8154
intro 8155
gen 8156
gen 8157
gen 8158
mp 256 8131 8159
intro 8160
imp 119 86
= 223 222
imp 6746 86
= 222 6653
imp 8165 3053
imp 8164 8166
= 6653 223
imp 8168 480
imp 5072 8169
all 8170
spec 228 5 1332
spec 8171 17 8172
spec 8167 1 8173
imp 2989 86
imp 8175 2962
spec 208 17 1332
spec 8176 5 8177
mp 8162 8178 1332
mp 819 8174 8179
* 114 6
= 1 8181
refl 222
law 8183
subst 8182 222 223 1332 8184
mp 8163 8180 8185
subst 629 5 17 8186 2667
mp 37 1332 8187
intro 8188
= 6653 222
imp 8190 5901
imp 134 8191
* 129 195
= 8193 223
imp 8194 3647
imp 7816 8195
all 8196
spec 228 17 1332
spec 8197 5 8198
spec 8192 1 8199
mp 119 8200 1332
mp 224 8201 1332
mp 37 1332 8202
intro 8203
mp 8162 8189 8204
intro 8205
dne 8206
intro 8207
gen 8208
gen 8209
gen 8210
mp 232 8161 8211
intro 8212
* 1 6
= 8214 0
= 129 130
= 1 7371
refl 3384
law 8218
subst 8217 3384 114 3386 8219
subst 8216 0 1 3912 8220
subst 7904 115 17 1332 8221
intro 8222
= 5597 0
+ 1861 1
= 8225 0
imp 8226 193
spec 220 61 1332
spec 8227 1 8228
+ 1861 5
= 8230 1
* 5 170
= 1 8232
mulS 1 5
law 8234
refl 8214
law 8236
subst 8233 8214 5597 8235 8237
subst 8231 8214 0 1332 8238
mp 8224 8229 8239
mp 193 8223 8240
intro 8241
+ 8181 8214
+ 8181 0
= 8243 8244
+ 1 8232
= 8246 5185
= 8232 0
imp 8247 8248
* 17 459
+ 1 8250
= 8251 13
= 8250 5
imp 8252 8253
all 8254
spec 46 8214 1332
spec 8255 0 8256
spec 8249 8181 8257
* 129 170
+ 8259 8232
= 8260 1
* 115 6
* 5063 170
= 8263 1
* 17 6
* 114 170
= 8266 1
+ 8259 0
= 1 8268
add0 8181
law 8270
refl 8244
law 8272
subst 8269 8244 8181 8271 8273
= 1 8259
refl 8181
law 8276
subst 8275 8181 8265 1332 8277
subst 8267 8181 8244 8274 8278
* 1 170
= 8263 8280
refl 8262
law 8282
subst 8281 115 17 1332 8283
subst 8264 8265 8244 8279 8284
+ 1640 114
+ 61 8286
+ 1 8287
= 1 8263
* 4670 5120
+ 51 17
* 6916 8291
= 8292 1
+ 1 61
+ 8294 8286
+ 5 1861
+ 8296 1
+ 5 8225
= 8297 8298
spec 23 1 1332
spec 22 61 8300
spec 8299 8286 8301
* 1 5120
* 114 5120
+ 8303 8304
* 5 8291
* 129 8291
+ 8306 8307
= 8308 1
+ 8294 8304
+ 8296 8307
= 8311 8297
= 8307 1
+ 114 1640
spec 1753 1640 1754
* 114 51
+ 8316 150
* 129 51
+ 8318 148
= 8319 1
+ 114 150
+ 129 148
= 8322 130
refl 8321
law 8324
subst 8323 150 1640 6685 8325
+ 1 148
= 8319 8327
spec 53 114 1332
refl 8317
law 8330
subst 8328 8316 114 8329 8331
subst 8320 8321 8314 8326 8332
* 129 423
+ 8318 235
= 8334 8335
* 302 8
+ 303 306
= 8337 8338
all 8339
spec 71 114 1332
spec 8340 51 8341
spec 8336 5 8342
subst 8313 8317 8314 8333 8343
subst 8313 8314 8286 8315 8344
refl 8310
law 8346
subst 8312 8304 8286 8345 8347
+ 1 8307
= 8308 8349
= 8306 1
+ 52 61
* 5 51
+ 8353 1861
+ 1 1861
= 8354 8355
spec 53 1 1332
refl 8352
law 8358
subst 8356 52 1 8357 8359
* 5 423
+ 8353 56
= 8361 8362
spec 71 1 1332
spec 70 51 8364
spec 8363 5 8365
subst 8351 8352 8294 8360 8366
refl 8305
law 8368
subst 8350 8303 8294 8367 8369
subst 8309 8310 8295 8348 8370
* 6916 1
+ 56 235
= 8372 8373
spec 77 1 1332
spec 76 114 8375
spec 8374 5120 8376
subst 8293 8305 8295 8371 8377
subst 8293 8295 8288 8302 8378
* 4670 6
* 6916 170
= 8381 8372
refl 8380
law 8383
subst 8382 6 5120 5141 8384
subst 8281 115 4670 6936 8283
subst 8264 8380 8290 8385 8386
subst 8264 8290 8288 8379 8387
subst 8289 8262 8288 8388 8283
+ 8286 8294
+ 864 129
+ 8391 8296
= 8392 1
+ 61 114
+ 1 8394
+ 1640 8395
+ 1861 129
+ 5 8397
+ 864 8398
= 8399 1
+ 1640 8394
+ 1 8401
+ 864 8397
+ 5 8403
= 8404 8
+ 864 8225
+ 864 1
+ 1861 8407
= 8406 8408
+ 368 8
+ 5 1852
= 8410 8411
all 8412
spec 34 1640 1332
spec 8413 61 8414
spec 8409 114 8415
refl 8402
law 8417
subst 8405 8401 8287 8416 8418
+ 864 8
+ 5 8407
= 8420 8421
spec 8413 1 8414
spec 8422 8394 8423
subst 8400 8402 8288 8419 8424
+ 114 8294
+ 1640 8426
+ 129 8296
+ 864 8428
= 8429 8407
= 8428 1
+ 114 61
+ 1 8432
+ 129 1861
+ 5 8434
= 8435 8
spec 1753 61 1754
refl 8433
law 8438
subst 8436 8432 8394 8437 8439
+ 302 8
+ 5 1837
= 8441 8442
all 8443
spec 34 114 1332
spec 8444 1 8445
spec 7509 61 8446
subst 8431 8433 8395 8440 8447
refl 8427
law 8449
subst 8430 8426 8395 8448 8450
+ 8391 1
+ 864 130
= 8452 8453
+ 368 5
+ 8455 1
= 8456 8410
all 8457
spec 23 1640 1332
spec 8458 114 8459
spec 8454 8294 8460
subst 8393 8427 8396 8451 8461
subst 8393 8396 8288 8425 8462
+ 8286 8214
+ 8391 8232
= 8465 8452
= 8232 1
= 8232 56
subst 8468 6 5120 5141 8237
subst 8467 8303 8294 8367 8469
refl 8464
law 8471
subst 8466 8214 8294 8470 8472
= 8260 8246
= 8259 1
= 8259 235
subst 8476 6 5120 5141 8277
subst 8475 8304 8286 8345 8477
refl 8243
law 8479
subst 8474 8181 8286 8478 8480
subst 8261 8464 8390 8473 8481
subst 8261 8390 8288 8463 8482
subst 8261 8288 8262 8389 8483
subst 8261 8262 8244 8285 8484
mp 8245 8258 8485
mp 8215 8242 8486
mp 5901 1332 8487
intro 8488
gen 8489
mp 118 1332 8490
intro 8491
dne 8492
intro 8493
intro 8494
gen 8495
gen 8496
gen 8497
mp 229 8213 8498
intro 8499
+ 5 195
= 8501 0
= 195 0
imp 8502 8503
imp 219 8504
all 8505
= 5185 0
imp 8507 3890
ind 219
mp 8508 8509 3906
= 9 0
nz 8
law 8512
s 18
= 8514 1
+ 17 6
= 1 8516
addS 5 1
law 8518
refl 8501
law 8520
subst 8517 8501 9 8519 8521
subst 8515 8501 0 1332 8522
mp 8511 8513 8523
intro 8524
dne 8525
intro 8526
intro 8527
gen 8528
mp 8506 8510 8529
gen 8530
mp 221 8500 8531
intro 8532
= 171 17
imp 8534 86
all 8535
imp 8536 86
spec 183 5 1332
spec 5168 1 5169
spec 3001 5 8539
imp 482 2999
imp 123 8541
spec 212 5 1332
spec 8542 1 8543
mp 110 8544 1332
mp 189 8545 1332
mp 188 8540 8546
mp 206 8547 1332
mp 8537 8538 8548
intro 8549
dne 8550
intro 8551
intro 8552
gen 8553
gen 8554
mp 217 8533 8555
intro 8556
mp 194 6626 1332
= 438 114
imp 8559 86
all 8560
imp 8561 86
spec 8560 1 1332
+ 437 5
= 8564 1
= 1 135
refl 137
law 8567
subst 8566 137 17 1332 8568
subst 610 17 137 8569 5296
= 8564 130
+ 51 4670
+ 114 195
+ 129 6
= 1 8574
= 8574 1
+ 114 423
+ 129 5120
= 8578 1
+ 51 115
+ 51 5063
= 8581 423
refl 8580
law 8583
subst 8582 115 4670 6936 8584
+ 129 423
+ 51 130
= 8586 8587
spec 8444 51 8445
spec 8588 1 8589
subst 8579 8580 8572 8585 8590
= 8574 130
refl 8573
law 8593
subst 8592 195 423 5197 8594
subst 8576 8577 8572 8591 8595
subst 8575 8573 8572 8596 8594
+ 51 114
+ 8598 1
+ 51 129
+ 8600 5
= 8601 1
+ 8600 1
= 8603 8587
+ 5120 1
+ 51 8
= 8605 8606
all 8607
spec 23 51 1332
spec 8608 114 8609
spec 8604 1 8610
subst 8602 8580 8572 8585 8611
= 8564 13
= 437 1
spec 1753 51 1754
= 1 5099
= 5099 1
s 3384
s 7371
= 8619 195
refl 8618
law 8621
subst 8620 3384 114 3386 8622
addS 114 0
law 8624
subst 8617 8618 459 8623 8625
refl 5086
law 8627
subst 8616 5086 459 8626 8628
subst 8614 5086 8598 8615 8629
refl 460
law 8631
subst 8613 459 8598 8630 8632
subst 8565 8599 8572 8612 8633
subst 8565 8572 8573 8597 8634
subst 8571 195 5 5330 8635
subst 8565 137 17 8570 8636
mp 2992 8563 8637
intro 8638
mp 8562 1332 8639
intro 8640
gen 8641
mp 198 8558 8642
intro 8643
dne 8644
mp 2995 1332 8645
intro 8646
= 114 115
= 1 3384
add0 17
law 8650
refl 5127
law 8652
subst 8649 5127 17 8651 8653
subst 8648 0 1 3912 8654
subst 3622 25 5 1332 8655
mp 37 1332 8656
intro 8657
dne 8658
mp 2995 1332 8659
intro 8660
mp 194 8647 8661
intro 8662
dne 8663
mp 2995 1332 8664
intro 8665
gen 8666
mp 109 1332 8667
intro 8668
dne 8669
intro 8670
intro 8671
gen 8672
gen 8673
mp 213 8557 8674
intro 8675
imp 188 86
= 8 170
imp 8678 86
all 8679
imp 8680 86
imp 8677 8681
all 8682
imp 208 8683
all 8684
imp 104 86
imp 8686 259
all 8687
ind 208
mp 104 1332 3844
intro 8690
dne 8691
intro 8692
gen 8693
mp 8688 8689 8694
= 8 437
imp 8696 86
all 8697
imp 8698 86
spec 177 1 1332
spec 176 17 8700
spec 8176 1 1332
imp 2989 6018
spec 177 17 1332
spec 8703 1 8704
mp 123 8705 1332
subst 5165 195 5 5330 8706
mp 2995 1332 8707
intro 8708
mp 6603 8702 8709
mp 6607 8701 8710
subst 8699 195 5 5330 8711
mp 2890 1332 8712
intro 8713
gen 8714
mp 198 8558 8715
intro 8716
dne 8717
mp 8681 1332 8718
intro 8719
= 8 459
imp 8721 86
all 8722
imp 8723 86
spec 104 6 1332
subst 8724 0 1 3912 8725
mp 8681 1332 8726
intro 8727
mp 194 8720 8728
intro 8729
dne 8730
intro 8731
gen 8732
intro 8733
gen 8734
mp 8685 8695 8735
mp 209 8676 8736
intro 8737
imp 8503 86
= 6 195
imp 8740 86
all 8741
imp 8742 86
imp 8739 8743
imp 200 8744
all 8745
imp 3890 86
= 0 195
imp 8748 86
all 8749
imp 8750 86
imp 8747 8751
ind 200
mp 3890 1332 3025
intro 8754
dne 8755
intro 8756
mp 8752 8753 8757
= 195 195
spec 8741 1 1332
refl 195
law 8761
mp 8759 8760 8762
intro 8763
intro 8764
intro 8765
gen 8766
mp 8746 8758 8767
mp 201 8738 8768
intro 8769
mp 188 8540 1332
spec 112 1 1332
spec 111 5 8772
subst 629 5 1 1332 2667
mp 2937 8773 8774
mp 206 8771 8775
mp 8537 8538 8776
intro 8777
intro 8778
gen 8779
gen 8780
mp 192 8770 8781
intro 8782
nz 1
law 8784
= 8501 5125
+ 1 6
= 8787 5185
= 6 0
imp 8788 8789
+ 1 170
= 8791 13
= 170 5
imp 8792 8793
all 8794
spec 46 195 1332
spec 8795 0 8796
spec 8790 5 8797
= 8516 1
+ 170 5
= 8800 1
subst 8801 5 5125 7315 1332
+ 51 13
= 1 8800
+ 8291 5
= 8805 1
+ 51 18
= 8807 423
refl 8606
law 8809
subst 8808 8 13 7767 8810
+ 8291 1
+ 51 25
= 8812 8813
spec 8608 5 8609
spec 8814 1 8815
subst 8806 8606 8803 8811 8816
= 8800 13
refl 7
law 8819
subst 8818 6 5120 5141 8820
subst 8801 8605 8803 8817 8821
subst 8804 7 8803 8822 8820
+ 5 423
+ 17 5120
= 8825 1
+ 17 423
= 8827 8813
+ 114 8
+ 5 115
= 8829 8830
all 8831
spec 34 5 1332
spec 8832 51 8833
spec 8828 1 8834
subst 8826 8606 8803 8811 8835
= 8516 25
subst 8837 195 423 5197 8521
subst 8799 8824 8803 8836 8838
subst 8799 8803 7 8823 8839
subst 8799 7 5125 8802 8840
mp 8786 8798 8841
mp 8503 8785 8842
mp 86 1332 8843
intro 8844
gen 8845
mp 181 1332 8846
intro 8847
dne 8848
intro 8849
gen 8850
mp 184 8783 8851
intro 8852
spec 5153 1 1332
+ 459 5
= 8855 195
subst 629 5 25 7199 2667
= 8855 1
+ 51 42
s 25
s 137
= 1 8861
= 8861 1
+ 42 51
+ 4635 51
= 8865 1
+ 1 8291
= 8824 8606
spec 34 1 1332
spec 33 51 8869
spec 8868 17 8870
+ 1 5056
+ 5 5086
= 8873 8
spec 4671 51 4672
refl 8872
law 8876
subst 8874 5056 8291 8875 8877
+ 4635 1
= 8879 8830
spec 22 17 8300
spec 8880 51 8881
subst 8866 8872 8867 8878 8882
subst 8866 8867 8859 8871 8883
s 42
= 1 8865
+ 42 0
s 8887
+ 4635 0
s 8889
= 8890 195
add0 42
law 8892
refl 8888
law 8894
subst 8891 8887 42 8893 8895
addS 42 0
law 8897
subst 8866 8888 8885 8896 8898
refl 8864
law 8900
subst 8886 8864 8885 8899 8901
= 8861 195
refl 8860
law 8904
subst 8903 25 42 4673 8905
subst 8863 8885 8864 8902 8906
subst 8863 8864 8859 8884 8907
subst 8862 8860 8859 8908 8905
+ 8598 5
= 8910 1
+ 51 137
= 8912 423
refl 8813
law 8914
subst 8913 25 42 4673 8915
= 8599 8580
spec 8608 17 8609
spec 8917 1 8918
subst 8911 8813 8859 8916 8919
= 8855 13
= 459 1
= 1 5086
= 5086 1
= 8618 195
refl 5128
law 8926
subst 8925 5127 17 8651 8927
addS 17 0
law 8929
subst 8924 5128 170 8928 8930
refl 5056
law 8932
subst 8923 5056 170 8931 8933
subst 8922 5056 8291 8875 8934
refl 171
law 8936
subst 8921 170 8291 8935 8937
subst 8858 8812 8859 8920 8938
subst 8858 8859 8860 8909 8939
subst 8856 25 5 8857 8940
mp 172 8854 8941
intro 8942
mp 5155 1332 8943
intro 8944
gen 8945
mp 109 1332 8946
intro 8947
dne 8948
intro 8949
gen 8950
gen 8951
mp 178 8853 8952
intro 8953
spec 132 1 1332
+ 115 5
= 8956 18
= 5064 115
= 5063 114
imp 8958 8959
+ 7159 1
= 8961 8
= 7159 5
imp 8962 8963
all 8964
spec 40 115 1332
spec 8965 17 8966
spec 8960 5 8967
+ 5063 17
= 8969 1
+ 1 4635
+ 135 5
= 1 8972
= 8972 1
+ 301 5
= 8975 1
+ 5 4670
spec 8832 1 8833
spec 32 114 8978
+ 17 5063
= 8980 25
refl 8830
law 8982
subst 8981 115 4670 6936 8983
+ 301 1
+ 17 130
= 8985 8986
= 161 8829
all 8988
spec 23 5 1332
spec 8989 114 8990
spec 8987 1 8991
subst 8976 8830 8977 8984 8992
subst 8976 8977 8971 8979 8993
= 8972 13
refl 161
law 8996
subst 8995 137 4635 4957 8997
subst 8974 8879 8971 8994 8998
subst 8973 161 8971 8999 8997
+ 4670 5
+ 6916 17
= 9002 1
+ 1 137
+ 5 135
= 9005 8
refl 9004
law 9007
subst 9006 137 4635 4957 9008
+ 6916 1
= 9010 7508
spec 22 114 8300
spec 9011 5 9012
subst 9003 9004 8971 9009 9013
= 8969 42
refl 8956
law 9016
subst 9015 115 4670 6936 9017
subst 8970 9001 8971 9014 9018
subst 8970 8971 161 9000 9019
subst 8970 161 18 1332 9020
mp 8957 8968 9021
mp 116 8955 9022
intro 9023
mp 134 1332 9024
intro 9025
gen 9026
mp 164 1332 9027
intro 9028
dne 9029
intro 9030
gen 9031
gen 9032
gen 9033
mp 169 8954 9034
intro 9035
= 5695 148
imp 9037 86
all 9038
imp 9039 86
+ 1589 1
= 9041 1579
imp 9042 86
all 9043
imp 9044 86
+ 1640 235
+ 1579 9046
= 9047 148
spec 9043 9046 1332
+ 864 61
+ 1589 9050
= 9051 1665
+ 369 17
= 1 9053
refl 7083
law 9055
subst 9054 7083 129 1332 9056
subst 2237 129 7083 9057 2252
* 9053 5
+ 864 9059
+ 1589 9060
* 9053 1
= 9061 9062
= 1 5063
refl 115
law 9065
subst 9064 115 17 1332 9066
subst 610 17 115 9067 5296
= 9061 1
+ 1640 368
+ 1654 9070
+ 61 9071
* 7083 115
* 9053 5063
= 1 9074
= 9074 1
* 7093 4670
+ 17 369
* 9078 6916
= 9079 1
+ 61 1640
+ 1654 368
+ 9081 9082
+ 1861 864
+ 1656 914
+ 9084 9085
= 9086 1
+ 1640 9082
+ 61 9088
+ 864 9085
+ 1861 9090
= 9091 8225
+ 864 7503
+ 1656 8407
= 9093 9094
spec 8413 1654 8414
spec 9095 368 9096
refl 9089
law 9098
subst 9092 9088 9071 9097 9099
+ 9084 1
= 9101 8408
+ 869 5
+ 9103 1
+ 869 8
= 9104 9105
all 9106
spec 23 61 1332
spec 9107 1640 9108
spec 9102 9082 9109
subst 9087 9089 9072 9100 9110
* 5 4670
* 302 4670
+ 9112 9113
* 17 6916
* 369 6916
+ 9115 9116
= 9117 1
+ 9081 9113
+ 9084 9116
= 9120 9101
= 9116 1
+ 306 1579
+ 370 1589
= 9124 1
+ 1654 1579
+ 1656 1589
= 9127 7503
spec 1648 114 1649
refl 9126
law 9130
subst 9128 1579 368 9129 9131
+ 1 1589
= 9124 9133
refl 9123
law 9135
subst 9134 306 1654 1667 9136
subst 9125 9126 9082 9132 9137
* 369 8
+ 370 373
= 9139 9140
spec 8076 1 8077
spec 9141 114 9142
subst 9122 9123 9082 9138 9143
refl 9119
law 9145
subst 9121 9113 9082 9144 9146
+ 1 9116
= 9117 9148
= 9115 1
+ 56 1640
+ 66 864
+ 1 864
= 9152 9153
= 67 1638
spec 63 5 1332
spec 9155 1 9156
refl 9151
law 9158
subst 9154 56 61 9157 9159
all 6927
spec 71 5 1332
spec 9161 1 9162
spec 69 114 9163
subst 9150 9151 9081 9160 9164
refl 9114
law 9166
subst 9149 9112 9081 9165 9167
subst 9118 9119 9083 9147 9168
* 9078 1
+ 67 373
= 9170 9171
* 137 1
+ 262 56
= 9173 9174
all 9175
spec 77 5 1332
spec 9176 302 9177
spec 9172 4670 9178
subst 9080 9114 9083 9169 9179
subst 9080 9083 9072 9111 9180
* 7093 115
* 9078 5063
= 9183 9170
refl 9182
law 9185
subst 9184 115 4670 6936 9186
* 1 5063
= 9074 9188
spec 4740 5 4741
refl 9073
law 9191
subst 9189 7083 7093 9190 9192
subst 9076 9182 9077 9187 9193
subst 9076 9077 9072 9181 9194
subst 9075 9073 9072 9195 9192
+ 1654 1640
+ 61 9197
+ 368 9198
+ 1656 864
+ 1861 9200
+ 914 9201
= 9202 1
+ 368 9197
+ 61 9204
+ 914 9200
+ 1861 9206
= 9207 8225
= 9206 1
+ 368 1640
+ 1654 9210
+ 914 864
+ 1656 9212
= 9213 7503
+ 1 914
= 7061 9215
spec 15 368 1332
spec 9216 1640 9217
refl 9211
law 9219
subst 9214 9210 9070 9218 9220
+ 914 7503
+ 1656 7061
= 9222 9223
+ 1026 8
+ 1026 1
+ 5 9226
= 9225 9227
all 9228
spec 34 368 1332
spec 9229 1654 9230
spec 9224 1640 9231
subst 9209 9211 9071 9221 9232
refl 9205
law 9234
subst 9208 9204 9071 9233 9235
+ 914 8225
+ 1861 7061
= 9237 9238
spec 9229 61 9230
spec 9239 9197 9240
subst 9203 9205 9072 9236 9241
* 7083 1
+ 1640 9243
+ 368 9244
+ 914 9060
= 9246 7061
= 9060 1
+ 61 1654
+ 1640 9249
+ 1861 1656
+ 864 9251
= 9252 1
+ 1640 1654
+ 61 9254
+ 864 1656
+ 1861 9256
= 9257 8225
= 8407 9153
spec 15 1640 1332
spec 9259 1654 9260
refl 9255
law 9262
subst 9258 9254 9197 9261 9263
spec 8409 1654 8415
subst 9253 9255 9198 9264 9265
= 9060 8407
= 9059 1
* 7093 1
* 9078 5
= 9270 1
+ 56 306
+ 66 370
= 9273 1
+ 61 306
+ 1861 370
= 9276 8225
refl 9275
law 9278
subst 9277 306 1654 1667 9279
= 9273 8045
refl 9272
law 9282
subst 9281 56 61 9157 9283
subst 9274 9275 9249 9280 9284
spec 9172 1 9178
subst 9271 9272 9249 9285 9286
= 9059 61
refl 9243
law 9289
subst 9288 7083 7093 9190 9290
subst 9268 9269 9249 9287 9291
refl 9244
law 9293
subst 9267 9243 9249 9292 9294
subst 9248 9250 9198 9266 9295
refl 9245
law 9297
subst 9247 9244 9198 9296 9298
+ 1 9060
= 9061 9300
+ 1579 9244
refl 9302
law 9303
subst 9301 1579 368 9129 9304
subst 9069 9245 9199 9299 9305
subst 9069 9199 9072 9242 9306
subst 9069 9072 9073 9196 9307
subst 9063 115 17 9068 9308
subst 9052 7083 129 9058 9309
mp 9048 9049 9310
intro 9311
mp 9045 1332 9312
intro 9313
gen 9314
mp 118 1332 9315
intro 9316
dne 9317
mp 9040 1332 9318
intro 9319
gen 9320
mp 133 1332 9321
intro 9322
dne 9323
intro 9324
intro 9325
gen 9326
gen 9327
gen 9328
gen 9329
mp 160 9036 9330
intro 9331
+ 302 114
+ 9333 1
= 9334 135
imp 9335 86
all 9336
imp 9337 86
+ 369 129
+ 9339 1
= 9340 9333
imp 9341 86
all 9342
imp 9343 86
+ 9333 8
= 9345 135
spec 9342 8 1332
+ 9339 18
= 9348 4670
+ 9053 1
= 9348 9350
= 9348 1
+ 5 7459
+ 1 9353
+ 7083 115
+ 9053 5063
= 1 9356
= 9356 1
+ 7093 4670
+ 9078 6916
= 9360 1
+ 1 7459
+ 5 9362
spec 32 7459 8978
+ 302 4670
+ 5 9365
+ 369 6916
+ 17 9367
= 9368 25
= 9367 1
+ 1 9333
+ 5 9339
= 9372 8
spec 4740 114 4741
refl 9371
law 9375
subst 9373 9333 7459 9374 9376
+ 915 8
+ 5 4867
= 9378 9379
all 9380
spec 34 302 1332
spec 9381 1 9382
spec 4626 114 9383
subst 9370 9371 9362 9377 9384
refl 9366
law 9386
subst 9369 9365 9362 9385 9387
+ 9078 1
+ 17 4624
= 9389 9390
spec 8989 302 8990
spec 9391 4670 9392
subst 9361 9366 9363 9388 9393
subst 9361 9363 9354 9364 9394
+ 7093 115
+ 9078 5063
= 9397 9389
refl 9396
law 9399
subst 9398 115 4670 6936 9400
+ 1 5063
= 9356 9402
refl 9355
law 9404
subst 9403 7083 7093 9190 9405
subst 9358 9396 9359 9401 9406
subst 9358 9359 9354 9395 9407
subst 9357 9355 9354 9408 9405
+ 7459 13
+ 7470 7745
= 9411 1
+ 1 7093
+ 114 9413
+ 5 9078
+ 129 9415
= 9416 1
+ 114 7093
+ 1 9418
+ 129 9078
+ 5 9420
= 9421 8
+ 129 25
= 9423 8986
spec 8444 5 8445
spec 9424 302 9425
refl 9419
law 9427
subst 9422 9418 9353 9426 9428
spec 7509 7093 8446
subst 9417 9419 9354 9429 9430
+ 302 13
+ 114 9432
+ 369 7745
+ 129 9434
= 9435 130
= 9434 1
+ 1 7083
+ 5 9053
= 9439 8
refl 9438
law 9441
subst 9440 7083 7093 9190 9442
spec 4626 5 9383
subst 9437 9438 9413 9443 9444
refl 9433
law 9446
subst 9436 9432 9413 9445 9447
+ 7470 1
+ 129 4624
= 9449 9450
= 7808 8441
all 9452
spec 23 114 1332
spec 9453 302 9454
spec 9451 13 9455
subst 9412 9433 9414 9448 9456
subst 9412 9414 9354 9431 9457
+ 7459 8
+ 7470 18
= 9460 9449
refl 9459
law 9462
subst 9461 8 13 7767 9463
+ 1 18
= 9348 9465
refl 9345
law 9467
subst 9466 9333 7459 9374 9468
subst 9352 9459 9410 9464 9469
subst 9352 9410 9354 9458 9470
subst 9352 9354 9355 9409 9471
subst 9351 115 17 9068 9472
subst 9349 7083 129 9058 9473
mp 9346 9347 9474
intro 9475
mp 9344 1332 9476
intro 9477
gen 9478
mp 118 1332 9479
intro 9480
dne 9481
mp 9338 1332 9482
intro 9483
gen 9484
mp 133 1332 9485
intro 9486
dne 9487
intro 9488
intro 9489
gen 9490
gen 9491
gen 9492
gen 9493
mp 147 9332 9494
intro 9495
= 7507 17
spec 6036 8 1332
+ 302 18
= 9499 1
= 9499 13
= 1 7159
refl 5063
law 9503
subst 9502 5063 114 1332 9504
subst 3307 114 5063 9505 5847
+ 1 6916
+ 7159 5
= 1 9508
= 9508 1
+ 17 302
+ 9511 5
= 9512 1
+ 5 1752
spec 32 129 8978
+ 17 7083
= 9516 25
refl 7508
law 9518
subst 9517 130 1752 7104 9519
+ 9511 1
+ 17 1837
= 9521 9522
spec 8989 129 8990
spec 9523 1 9524
subst 9513 7508 9514 9520 9525
subst 9513 9514 9507 9515 9526
= 9508 13
spec 1839 5 1840
refl 5064
law 9530
subst 9528 5063 6916 9529 9531
subst 9510 9010 9507 9527 9532
subst 9509 5064 9507 9533 9531
+ 129 13
+ 302 7745
= 9536 1
+ 5 7159
= 9538 8
refl 9402
law 9540
subst 9539 5063 6916 9529 9541
spec 4627 1 4628
spec 8443 5 9543
subst 9537 9402 9507 9542 9544
= 9499 1837
refl 7507
law 9547
subst 9546 8 13 7767 9548
subst 9500 9535 9507 9545 9549
subst 9500 9507 5064 9534 9550
subst 9501 5063 114 9506 9551
subst 9500 115 17 9068 9552
mp 9497 9498 9553
intro 9554
mp 6038 1332 9555
intro 9556
gen 9557
mp 118 1332 9558
intro 9559
dne 9560
mp 5072 1332 9561
intro 9562
gen 9563
mp 118 1332 9564
intro 9565
dne 9566
intro 9567
intro 9568
gen 9569
gen 9570
gen 9571
mp 128 9496 9572
intro 9573
= 5125 1
spec 108 0 1332
= 5127 1
subst 9577 5 1 1332 5131
mp 9575 9576 9578
intro 9579
intro 9580
gen 9581
gen 9582
mp 113 9574 9583
intro 9584
spec 102 1 1332
mp 3 9586 3571
intro 9587
gen 9588
mp 105 9585 9589
intro 9590
= 5185 1
spec 97 0 1332
mp 9592 9593 5189
intro 9594
gen 9595
mp 100 9591 9596
intro 9597
* 1 0
= 9599 0
spec 92 0 1332
mul0 1
law 9602
mp 9600 9601 9603
intro 9604
gen 9605
mp 95 9598 9606
intro 9607
spec 87 51 1332
mp 53 9609 8357
intro 9610
gen 9611
mp 90 9608 9612
intro 9613
* 66 195
* 17 223
= 9615 9616
imp 81 9617
all 9618
* 56 0
* 5 9599
= 9620 9621
ind 81
* 66 0
= 9624 1
= 3373 67
= 1 3892
refl 9599
law 9628
subst 9627 9599 0 9603 9629
refl 3892
law 9631
subst 9626 0 9599 9630 9632
= 1 3373
mul0 5
law 9635
subst 9634 3892 0 9636 9632
subst 2231 3892 9621 9633 9637
mul0 56
law 9639
subst 9625 0 9621 9638 9640
mp 9622 9623 9641
* 406 6
= 9643 1
+ 79 66
* 406 5
+ 9646 406
= 9647 1
+ 80 66
* 114 66
+ 9650 406
= 9651 1
+ 56 5
* 17 9653
+ 66 17
* 114 9655
= 9656 262
= 1 8265
mulS 5 1
law 9659
refl 223
law 9661
subst 9658 223 9653 9660 9662
refl 9654
law 9664
subst 9657 9653 223 9663 9665
= 1 9656
* 114 538
+ 9650 262
= 9668 9669
spec 6931 56 6932
spec 9670 5 9671
subst 9667 9654 9649 9672 9665
subst 9652 9654 9616 9666 9673
+ 1 406
= 9647 9675
refl 9645
law 9677
subst 9676 79 80 1332 9678
subst 9648 9649 9616 9674 9679
mulS 66 1
law 9681
subst 9644 9645 9616 9680 9682
intro 9683
gen 9684
mp 9619 9642 9685
gen 9686
gen 9687
mp 84 9614 9688
intro 9689
* 337 5
= 9691 1
* 1 18
* 5 337
= 9694 1
+ 1638 61
+ 1640 1861
= 9697 1
+ 67 61
+ 150 1861
= 9700 516
spec 63 1 1332
spec 62 5 9702
refl 9699
law 9704
subst 9701 61 56 9703 9705
= 9697 8355
spec 62 17 9702
refl 9696
law 9709
subst 9707 1638 67 9708 9710
subst 9698 9699 74 9706 9711
* 5 115
+ 1640 56
= 9713 9714
spec 70 17 8364
spec 9715 5 9716
subst 9695 9696 74 9712 9717
* 337 1
* 1 337
= 9719 9720
spec 63 18 1332
spec 9721 1 9722
subst 9692 9693 74 9718 9723
gen 9724
gen 9725
gen 9726
mp 78 9690 9727
intro 9728
* 17 8501
+ 66 222
= 9730 9731
imp 69 9732
all 9733
* 5 5185
+ 56 3892
= 9735 9736
ind 69
* 17 5125
= 9739 1
= 66 1
+ 56 0
+ 66 0
= 9743 538
refl 9742
law 9745
subst 9744 0 3892 9637 9746
= 1 9743
add0 56
law 9749
subst 9748 9742 56 9750 9746
subst 9741 9742 9736 9747 9751
= 9739 67
refl 9735
law 9754
subst 9753 5185 1 5189 9755
subst 9740 56 9736 9752 9756
mp 9737 9738 9757
* 114 8516
= 9759 1
* 17 9
* 114 8514
= 9762 1
+ 65 17
* 114 18
+ 9765 114
= 9766 1
+ 68 17
+ 406 150
+ 9769 114
= 9770 1
+ 67 17
+ 66 9772
+ 150 114
+ 406 9774
= 9775 503
mulS 17 1
law 9777
subst 8182 222 9772 9778 8184
refl 9773
law 9780
subst 9776 9772 222 9779 9781
+ 9769 1
+ 406 516
= 9783 9784
+ 3629 1
+ 465 8
= 9786 9787
all 9788
spec 23 66 1332
spec 9789 67 9790
spec 9785 17 9791
subst 9771 9773 9731 9782 9792
= 9766 4670
refl 9764
law 9795
subst 9794 65 68 1332 9796
subst 9767 9768 9731 9793 9797
mulS 17 8
law 9799
subst 9763 9764 9731 9798 9800
= 9759 262
refl 9730
law 9803
subst 9802 8501 9 8519 9804
subst 9760 9761 9731 9801 9805
intro 9806
gen 9807
mp 9734 9758 9808
gen 9809
gen 9810
mp 72 9729 9811
intro 9812
* 195 5
= 223 9814
imp 62 9815
all 9816
= 9599 48
ind 62
= 3892 1
subst 9820 0 48 5855 9603
mp 9818 9819 9821
= 8265 1
= 9655 1
+ 61 5
* 6 17
= 1 9826
spec 59 1 1332
spec 58 5 9828
refl 9814
law 9830
subst 9827 9814 9825 9829 9831
= 9655 42
refl 9653
law 9834
subst 9833 56 61 1332 9835
subst 9824 9825 9814 9832 9836
subst 9823 9653 9814 9837 9660
intro 9838
gen 9839
mp 9817 9822 9840
gen 9841
mp 64 9813 9842
intro 9843
* 6 195
+ 223 195
= 9845 9846
imp 58 9847
all 9848
+ 9599 0
= 5466 9850
ind 58
= 5470 1
+ 3892 0
= 1 9854
add0 9599
law 9856
refl 9850
law 9858
subst 9855 9850 9599 9857 9859
subst 2231 9599 9850 9860 9630
subst 9853 0 9850 9861 5474
mp 9851 9852 9862
* 170 6
= 9864 1
+ 6064 170
= 9866 1
+ 57 6
+ 66 5
+ 9869 170
= 9870 1
+ 57 5
s 9872
+ 9869 17
s 9874
= 9875 1
+ 9653 1
s 9877
+ 9655 5
s 9879
= 9880 1
+ 9653 195
+ 9655 6
= 9883 8787
refl 9882
law 9885
subst 9884 9653 223 9663 9886
= 1 9883
addS 9653 1
law 9889
subst 9888 9882 9878 9890 9886
subst 9881 9882 9846 9887 9891
= 9875 195
+ 9869 1
+ 538 5
= 9894 9895
+ 3562 1
+ 503 5
= 9897 9898
all 9899
spec 29 56 1332
spec 9900 1 9901
spec 9896 5 9902
refl 9873
law 9904
subst 9893 9872 9877 9903 9905
subst 9876 9878 9846 9892 9906
addS 57 5
law 9908
subst 9871 9873 9846 9907 9909
= 9866 8791
subst 9911 55 57 1332 5607
subst 9867 9868 9846 9910 9912
mulS 6 1
law 9914
subst 9865 5605 9846 9913 9915
intro 9916
gen 9917
mp 9849 9863 9918
gen 9919
mp 60 9844 9920
intro 9921
= 8353 1
+ 9599 1
+ 3892 5
= 9925 1
= 9925 13
refl 9924
law 9928
subst 9927 9599 0 9603 9929
subst 9926 2 1 3571 9930
mulS 1 0
law 9932
subst 9923 9924 1 9931 9933
gen 9934
mp 54 9922 9935
intro 9936
* 0 195
= 9938 0
imp 49 9939
all 9940
* 0 0
= 9942 0
ind 49
mul0 0
law 9945
mp 9943 9944 9946
* 0 6
= 9948 1
+ 48 0
+ 3574 0
= 9951 1
add0 48
law 9953
subst 9952 48 0 1332 9954
mulS 0 1
law 9956
subst 9949 9950 0 9955 9957
intro 9958
gen 9959
mp 9941 9947 9960
mp 50 9937 9961
intro 9962
= 115 25
imp 9964 5901
= 130 8
imp 9966 3647
all 9967
spec 40 17 1332
spec 9968 5 9969
spec 9965 1 9970
= 137 1
= 4635 1
spec 14 5 5179
subst 9973 13 8 9974 1332
subst 9972 42 8 9975 4673
mp 36 9971 9976
intro 9977
gen 9978
gen 9979
gen 9980
mp 47 9963 9981
intro 9982
+ 17 195
= 9984 8501
imp 9985 37
imp 38 9986
all 9987
= 5125 5185
imp 9989 106
ind 38
subst 9577 5185 1 5189 1332
subst 481 5125 1 9992 7315
intro 9993
mp 9990 9991 9994
= 8860 9
inj 25 8
law 9997
+ 114 6
= 9999 1
subst 10000 8501 9 8519 1332
= 1 9999
addS 17 1
law 10003
refl 9984
law 10005
subst 10002 9984 8860 10004 10006
subst 8863 9984 9 10001 10007
mp 9996 9998 10008
mp 36 1332 10009
intro 10010
intro 10011
gen 10012
mp 9988 9995 10013
gen 10014
gen 10015
mp 41 9983 10016
intro 10017
+ 114 18
= 10019 1
+ 337 5
= 10021 1
+ 7745 1
+ 305 1
+ 17 115
= 10024 10025
spec 8989 17 8990
spec 10026 1 10027
= 10021 13
spec 4671 5 4672
refl 19
law 10031
subst 10029 18 7745 10030 10032
subst 10022 10023 31 10028 10033
= 1 10021
+ 337 1
+ 114 25
= 10036 10037
spec 7525 5 7526
spec 10038 1 10039
subst 10035 19 20 10040 10032
subst 10020 19 31 10034 10041
gen 10042
gen 10043
gen 10044
mp 35 10018 10045
intro 10046
+ 17 13
+ 137 17
= 1 10049
spec 7525 1 7526
spec 8988 5 10051
refl 26
law 10053
subst 10050 26 10048 10052 10054
= 10019 115
refl 20
law 10057
subst 10056 8 13 7767 10058
subst 10020 10048 26 10055 10059
subst 10022 20 26 10060 10040
gen 10061
gen 10062
gen 10063
mp 30 10047 10064
intro 10065
+ 18 195
+ 17 8501
= 10067 10068
imp 21 10069
all 10070
+ 8 0
+ 5 5185
= 10072 10073
ind 21
+ 18 0
= 10076 1
= 18 25
= 1 5125
refl 5185
law 10080
subst 10079 5185 1 5189 10081
subst 10078 1 5185 10082 7324
add0 8
law 10084
subst 10077 8 10073 10083 10085
mp 10074 10075 10086
+ 337 6
= 10088 1
s 19
s 10021
= 10091 1
s 20
s 10019
= 10094 1
+ 17 9
+ 114 8514
= 10097 115
refl 10096
law 10099
subst 10098 9 8501 8522 10100
= 1 10097
addS 17 8
law 10103
subst 10102 10096 10093 10104 10100
subst 10095 10096 10068 10101 10105
= 10091 195
refl 10090
law 10108
subst 10107 19 20 1332 10109
subst 10092 10093 10068 10106 10110
addS 18 1
law 10112
subst 10089 10090 10068 10111 10113
intro 10114
gen 10115
mp 10071 10087 10116
gen 10117
gen 10118
mp 24 10066 10119
intro 10120
+ 195 5
= 8501 10122
imp 14 10123
all 10124
= 5185 2
ind 14
= 1 7798
refl 2
law 10129
subst 10128 2 1 3571 10130
subst 9575 1 2 10131 5189
mp 10126 10127 10132
s 13
+ 6 17
= 1 10135
spec 11 1 1332
spec 10 5 10137
refl 10122
law 10139
subst 10136 10122 10134 10138 10140
= 8514 195
refl 9
law 10143
subst 10142 8 13 1332 10144
subst 8515 10134 10122 10141 10145
subst 8799 9 10122 10146 8519
intro 10147
gen 10148
mp 10125 10133 10149
gen 10150
mp 16 10121 10151
intro 10152
+ 6 195
s 8501
= 10154 10155
imp 10 10156
all 10157
+ 195 0
= 10159 5186
ind 10
+ 6 0
= 10162 1
subst 8740 1 5185 10082 8762
add0 195
law 10165
subst 10163 195 5186 10164 10166
mp 10160 10161 10167
+ 170 6
= 10169 1
s 7
s 8800
= 10172 1
s 9
s 8514
= 10175 195
refl 10174
law 10177
subst 10176 9 8501 8522 10178
= 10172 195
refl 10171
law 10181
subst 10180 7 9 1332 10182
subst 10173 10174 10155 10179 10183
addS 6 1
law 10185
subst 10170 10171 10155 10184 10186
intro 10187
gen 10188
mp 10158 10168 10189
gen 10190
mp 12 10153 10191
intro 10192
+ 0 195
= 10194 195
imp 3 10195
all 10196
+ 0 0
= 10198 0
ind 3
add0 0
law 10201
mp 10199 10200 10202
+ 0 6
= 10204 1
s 2
s 7798
= 10207 195
refl 10206
law 10209
subst 10208 2 1 1332 10210
addS 0 1
law 10212
subst 10205 10206 195 10211 10213
intro 10214
gen 10215
mp 10197 10203 10216
mp 4 10193 10217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 8
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 8 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n1) + (n0 * n5)) = ((n4 * n2) + (n0 * n6))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n5 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n5 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n1 + (n6 * n7)) = (n2 + (n6 * n8))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n1) + (n0 * n5)) = ((n4 * n2) + (n0 * n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n5 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n5 * n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n3)) → (∃ n8 : Nat, ((n7 * n8) = n5))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n0))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n1 + (n6 * n7)) = (n2 + (n6 * n8))))))))))))))))) :=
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
