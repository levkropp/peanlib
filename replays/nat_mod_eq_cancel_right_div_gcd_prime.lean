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
* 4 10
+ 25 13
v n4
* 27 15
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
+ 864 303
+ 869 306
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
* 1 302
= 306 1348
spec 63 129 1332
spec 1349 114 1350
+ 17 1049
* 915 369
+ 1353 1052
= 1352 1354
imp 1355 86
all 1356
imp 1357 86
imp 1358 86
all 1359
imp 1360 86
* 302 114
* 1 369
= 373 1363
spec 63 302 1332
spec 1364 114 1365
* 369 129
+ 1367 1027
* 369 302
+ 1369 1030
= 1368 1370
imp 1371 86
all 1372
imp 1373 86
imp 1374 86
all 1375
imp 1376 86
* 915 302
+ 1378 1027
+ 1367 1030
= 1379 1380
imp 1381 86
all 1382
imp 1383 86
imp 1384 86
all 1385
imp 1386 86
* 1012 369
+ 1388 1049
+ 1378 1052
= 1389 1390
imp 1391 86
all 1392
imp 1393 86
imp 1394 86
all 1395
imp 1396 86
+ 1378 1049
= 1398 1340
imp 1399 86
all 1400
imp 1401 86
imp 1402 86
all 1403
imp 1404 86
= 1389 1340
imp 1406 86
all 1407
imp 1408 86
imp 1409 86
all 1410
imp 1411 86
imp 1405 1412
imp 1397 1413
* 1048 915
+ 1415 1108
+ 114 1111
= 1416 1417
imp 1418 86
all 1419
imp 1420 86
imp 1421 86
all 1422
imp 1423 86
+ 114 1108
+ 17 1111
= 1425 1426
imp 1427 86
all 1428
imp 1429 86
imp 1430 86
all 1431
imp 1432 86
= 1416 1426
imp 1434 86
all 1435
imp 1436 86
imp 1437 86
all 1438
imp 1439 86
imp 1433 1440
imp 1424 1441
all 1442
+ 129 1168
+ 114 1171
= 1444 1445
imp 1446 86
all 1447
imp 1448 86
imp 1449 86
all 1450
imp 1451 86
+ 114 1168
+ 17 1171
= 1453 1454
imp 1455 86
all 1456
imp 1457 86
imp 1458 86
all 1459
imp 1460 86
= 1444 1454
imp 1462 86
all 1463
imp 1464 86
imp 1465 86
all 1466
imp 1467 86
imp 1461 1468
imp 1452 1469
all 1470
all 1471
spec 705 369 1332
spec 1472 1362 1473
spec 1443 148 1474
spec 1414 465 1475
mp 1387 1476 1332
+ 129 1027
+ 302 1030
= 1478 1479
imp 1480 86
all 1481
imp 1482 86
imp 1483 86
all 1484
imp 1485 86
+ 302 1049
+ 369 1052
= 1487 1488
imp 1489 86
all 1490
imp 1491 86
imp 1492 86
all 1493
imp 1494 86
+ 859 1049
* 17 369
+ 1497 1052
= 1496 1498
imp 1499 86
all 1500
imp 1501 86
imp 1502 86
all 1503
imp 1504 86
imp 1495 1505
+ 369 1108
= 1507 1417
imp 1508 86
all 1509
imp 1510 86
imp 1511 86
all 1512
imp 1513 86
+ 1497 1108
+ 869 1111
= 1515 1516
imp 1517 86
all 1518
imp 1519 86
imp 1520 86
all 1521
imp 1522 86
imp 1514 1523
all 1524
+ 864 1168
+ 869 1171
= 1526 1527
imp 1528 86
all 1529
imp 1530 86
imp 1531 86
all 1532
imp 1533 86
imp 1452 1534
all 1535
all 1536
spec 991 369 1332
spec 1537 17 1538
spec 1525 114 1539
spec 1506 129 1540
+ 302 1027
+ 129 1030
= 1542 1543
imp 1544 86
all 1545
imp 1546 86
imp 1547 86
all 1548
imp 1549 86
+ 369 1049
= 1551 1340
imp 1552 86
all 1553
imp 1554 86
imp 1555 86
all 1556
imp 1557 86
= 1352 1488
imp 1559 86
all 1560
imp 1561 86
imp 1562 86
all 1563
imp 1564 86
imp 1558 1565
+ 17 1108
= 1567 1417
imp 1568 86
all 1569
imp 1570 86
imp 1571 86
all 1572
imp 1573 86
imp 1433 1574
all 1575
spec 255 369 1332
spec 1576 114 1577
spec 1566 17 1578
mp 1550 1579 1332
mp 1486 1541 1580
mp 1377 1477 1581
subst 1361 1362 368 1366 1582
subst 1347 465 372 1351 1583
mp 1038 1339 1584
mp 1025 1585 1332
mp 1003 1586 1332
intro 1587
intro 1588
gen 1589
gen 1590
intro 1591
intro 1592
intro 1593
gen 1594
gen 1595
gen 1596
gen 1597
gen 1598
intro 1599
* 369 406
+ 368 1601
= 1602 374
imp 1603 86
all 1604
imp 1605 86
spec 925 66 1332
* 302 66
+ 864 1608
* 302 67
+ 869 1610
= 1609 1611
spec 1604 67 1332
= 1602 1
* 17 315
* 369 17
+ 302 1616
* 114 1617
= 1618 1
* 17 316
+ 129 370
* 114 1621
= 1622 1
* 1 859
+ 1624 869
* 369 150
+ 372 1626
= 1 1627
= 1627 1
+ 869 1624
+ 372 1
+ 1 372
= 1631 1632
spec 15 869 1332
spec 1633 1624 1634
= 1627 1631
= 1626 1
* 1 17
* 302 1638
* 5 114
* 369 1640
= 1641 1
* 302 17
* 1 1643
* 369 114
* 5 1645
= 1646 56
spec 1364 17 1365
refl 1644
law 1649
subst 1647 1643 859 1648 1650
* 1348 17
* 5 369
* 1653 1
* 5 373
= 1654 1655
spec 83 1 1332
spec 82 302 1657
spec 1656 17 1658
* 306 17
* 370 114
* 1 114
= 1661 1662
spec 1364 1 1365
refl 1660
law 1665
subst 1663 306 1348 1664 1666
= 1 1661
* 370 1
* 369 56
= 1669 1670
* 916 1
* 915 56
= 1672 1673
all 1674
spec 83 302 1332
spec 1675 1 1676
spec 1671 17 1677
subst 1668 1660 1639 1678 1666
subst 1642 1660 1652 1667 1679
subst 1642 1652 1644 1659 1680
subst 1642 1644 1624 1651 1681
= 1626 373
= 262 1662
spec 63 17 1332
spec 1684 1 1685
refl 1610
law 1687
subst 1683 67 1638 1686 1688
subst 1637 1639 1624 1682 1689
refl 1611
law 1691
subst 1636 1610 1624 1690 1692
subst 1629 1630 1625 1635 1693
subst 1628 1611 1625 1694 1692
+ 1348 114
* 17 1696
+ 1653 129
* 114 1698
= 1699 1
* 17 1348
+ 1701 869
* 114 1653
+ 1703 372
= 1704 1632
= 1703 1
* 1638 302
* 1640 1
* 5 262
= 1708 1709
spec 82 17 1657
spec 1710 302 1711
* 67 302
* 150 369
= 1714 1363
refl 1713
law 1716
subst 1715 67 1638 1686 1717
= 1 1714
* 150 1
* 114 56
= 1720 1721
* 233 1
* 129 56
= 1723 1724
all 1725
spec 83 17 1332
spec 1726 1 1727
spec 1722 302 1728
subst 1719 1713 1701 1729 1717
subst 1706 1713 1707 1718 1730
subst 1706 1707 1624 1712 1731
refl 1702
law 1733
subst 1705 1701 1624 1732 1734
+ 1653 1
* 114 1736
+ 1703 262
= 1737 1738
* 129 8
+ 233 235
= 1740 1741
all 1742
spec 71 17 1332
spec 1743 1348 1744
spec 1739 114 1745
subst 1700 1702 1625 1735 1746
= 1622 262
= 1621 1
+ 114 1348
+ 1 129
= 130 1751
spec 15 114 1332
spec 1752 1348 1753
= 1621 130
refl 316
law 1756
subst 1755 306 1348 1664 1757
subst 1749 1750 1696 1754 1758
refl 1620
law 1760
subst 1748 316 1696 1759 1761
subst 1623 1697 1625 1747 1762
subst 1623 1625 1611 1695 1763
= 1618 262
refl 1615
law 1766
subst 1765 315 316 1332 1767
subst 1619 1620 1611 1764 1768
* 5 859
+ 1770 864
= 1 1618
* 5 302
+ 1773 129
* 17 1774
+ 1497 302
* 114 1776
= 1777 1
* 17 1773
+ 1779 864
* 114 1497
+ 1781 368
+ 1 368
= 1782 1783
= 1781 1
* 5 17
* 1786 302
* 869 1
* 17 262
= 1788 1789
all 1722
spec 83 5 1332
spec 1791 17 1792
spec 1790 302 1793
* 66 302
* 406 369
= 1796 1363
spec 1684 5 1685
refl 1795
law 1799
subst 1797 66 1786 1798 1800
= 1 1796
* 114 67
= 407 1803
spec 1726 5 1727
spec 1804 302 1805
subst 1802 1795 1779 1806 1800
subst 1785 1795 1787 1801 1807
subst 1785 1787 1770 1794 1808
refl 1780
law 1810
subst 1784 1779 1770 1809 1811
+ 1497 1
* 114 1813
+ 1781 262
= 1814 1815
spec 1743 1773 1744
spec 1816 129 1817
subst 1778 1780 1771 1812 1818
= 1617 1
+ 129 1773
+ 302 1
+ 1 302
= 1822 1823
spec 15 129 1332
spec 1824 1773 1825
= 1617 1822
spec 1364 5 1365
refl 315
law 1829
subst 1827 303 1773 1828 1830
subst 1820 1821 1774 1826 1831
subst 1765 315 1774 1832 1767
subst 1619 1775 1771 1819 1833
subst 1772 1615 1771 1834 1767
+ 864 1770
+ 368 1
= 1837 1783
spec 15 864 1332
spec 1838 1770 1839
= 1602 1837
= 1601 1
* 302 1786
* 369 869
= 1844 1
* 5 1643
* 17 1645
= 1847 67
refl 1846
law 1849
subst 1848 1643 859 1648 1850
* 1773 17
* 1497 1
* 17 373
= 1853 1854
spec 1791 302 1792
spec 1855 17 1856
* 303 17
* 1616 114
= 1859 1662
refl 1858
law 1861
subst 1860 303 1773 1828 1862
= 1 1859
* 1616 1
* 369 67
= 1865 1866
spec 1675 5 1676
spec 1867 17 1868
subst 1864 1858 1843 1869 1862
subst 1845 1858 1852 1863 1870
subst 1845 1852 1846 1857 1871
subst 1845 1846 1770 1851 1872
= 1601 373
refl 1608
law 1875
subst 1874 66 1786 1798 1876
subst 1842 1843 1770 1873 1877
refl 1609
law 1879
subst 1841 1608 1770 1878 1880
subst 1614 1836 1771 1840 1881
subst 1614 1771 1615 1835 1882
subst 1614 1615 1611 1769 1883
mp 1612 1613 1884
intro 1885
mp 1606 1607 1886
intro 1887
mp 927 1332 1888
intro 1889
gen 1890
mp 319 1332 1891
intro 1892
dne 1893
mp 381 1332 1894
intro 1895
gen 1896
mp 322 1332 1897
intro 1898
dne 1899
intro 1900
gen 1901
gen 1902
gen 1903
gen 1904
mp 992 1600 1905
intro 1906
= 919 233
imp 1908 86
all 1909
imp 1910 86
imp 1911 297
all 1912
= 1030 303
imp 1914 86
all 1915
imp 1916 86
imp 1917 297
all 1918
+ 915 66
+ 369 67
= 1920 1921
imp 1922 86
all 1923
imp 1924 86
imp 1925 86
all 1926
imp 1927 86
imp 1919 1928
imp 1038 1929
* 114 1012
+ 1931 1049
* 114 915
+ 1933 1052
= 1932 1934
imp 1935 86
all 1936
imp 1937 86
imp 1938 86
all 1939
imp 1940 86
= 1052 150
imp 1942 86
all 1943
imp 1944 86
imp 1945 297
all 1946
imp 1947 1097
imp 1941 1948
all 1949
* 114 1048
+ 1951 1108
+ 372 1111
= 1952 1953
imp 1954 86
all 1955
imp 1956 86
imp 1957 86
all 1958
imp 1959 86
= 1111 150
imp 1961 86
all 1962
imp 1963 86
imp 1964 297
all 1965
= 1148 389
imp 1967 86
all 1968
imp 1969 86
imp 1970 86
all 1971
imp 1972 86
imp 1966 1973
imp 1960 1974
all 1975
all 1976
+ 368 1168
+ 372 1171
= 1978 1979
imp 1980 86
all 1981
imp 1982 86
imp 1983 86
all 1984
imp 1985 86
= 1171 150
imp 1987 86
all 1988
imp 1989 86
imp 1990 297
all 1991
imp 1992 396
imp 1986 1993
all 1994
all 1995
all 1996
spec 402 302 1332
spec 1997 129 1998
spec 1977 114 1999
spec 1950 17 2000
spec 1930 1 2001
mp 927 2002 1332
= 503 915
imp 2004 86
imp 502 2005
imp 2006 86
imp 2007 86
all 2008
imp 2009 86
imp 498 2010
imp 2011 86
imp 494 2012
imp 2013 86
= 262 915
imp 2015 86
all 2016
imp 2017 86
imp 1016 850
all 2019
imp 2020 86
imp 845 2021
imp 2022 86
imp 2023 86
imp 2018 2024
imp 2025 86
= 235 1012
imp 2027 86
all 2028
imp 2029 86
= 235 302
imp 2031 86
all 2032
imp 2033 86
imp 849 720
imp 1068 2035
all 2036
imp 2037 86
imp 2034 2038
imp 2039 86
imp 2040 86
imp 2030 2041
imp 2042 86
imp 779 404
+ 465 1
= 2045 1012
imp 2046 86
imp 474 2047
imp 2048 86
imp 2049 86
all 2050
imp 2051 86
imp 785 2052
imp 2053 86
imp 2044 2054
imp 2055 86
imp 1917 274
imp 2056 2057
imp 2043 2058
imp 1046 2059
= 306 1048
imp 2061 86
all 2062
imp 2063 86
= 306 369
imp 2065 86
all 2066
imp 2067 86
imp 939 849
imp 1127 2069
all 2070
imp 2071 86
imp 2068 2072
imp 2073 86
imp 2074 86
imp 2064 2075
imp 2076 86
= 129 0
imp 2078 493
= 7 369
imp 2080 86
all 2081
imp 2082 86
+ 1643 1
= 2084 1048
imp 2085 86
imp 2083 2086
imp 2087 86
imp 2088 86
all 2089
imp 2090 86
imp 885 2091
imp 2092 86
imp 2079 2093
imp 2094 86
= 1052 370
imp 2096 86
all 2097
imp 2098 86
imp 2099 297
imp 2095 2100
imp 2077 2101
imp 1105 2102
all 2103
= 262 1107
imp 2105 86
all 2106
imp 2107 86
imp 1016 662
imp 1187 2109
all 2110
imp 2111 86
imp 2018 2112
imp 2113 86
imp 2114 86
imp 2108 2115
imp 2116 86
= 503 1107
imp 2118 86
imp 502 2119
imp 2120 86
imp 2121 86
all 2122
imp 2123 86
imp 498 2124
imp 2125 86
imp 494 2126
imp 2127 86
= 1111 916
imp 2129 86
all 2130
imp 2131 86
imp 2132 297
imp 2128 2133
imp 2117 2134
imp 1165 2135
all 2136
all 2137
= 262 1167
imp 2139 86
all 2140
imp 2141 86
imp 1246 850
all 2143
imp 2144 86
imp 845 2145
imp 2146 86
imp 2147 86
imp 2142 2148
imp 2149 86
= 503 1167
imp 2151 86
imp 502 2152
imp 2153 86
imp 2154 86
all 2155
imp 2156 86
imp 498 2157
imp 2158 86
imp 494 2159
imp 2160 86
= 1171 233
imp 2162 86
all 2163
imp 2164 86
imp 2165 297
imp 2161 2166
imp 2150 2167
imp 1225 2168
all 2169
all 2170
all 2171
spec 908 369 1332
spec 2172 114 2173
spec 2138 17 2174
spec 2104 5 2175
spec 2060 1 2176
mp 1042 2177 1332
mp 2026 2178 1332
mp 2014 2179 1332
mp 1911 2180 1332
intro 2181
gen 2182
mp 1913 2003 2183
intro 2184
intro 2185
intro 2186
intro 2187
gen 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
mp 978 1907 2194
intro 2195
imp 779 86
* 465 1
= 2198 233
imp 2199 86
all 2200
imp 2201 86
imp 2202 274
imp 2197 2203
imp 2078 86
* 1643 1
= 2206 303
imp 2207 86
all 2208
imp 2209 86
imp 2210 297
imp 2205 2211
all 2212
spec 415 17 1332
spec 2213 5 2214
spec 2204 1 2215
= 0 129
= 0 1
imp 2218 86
imp 427 2219
spec 191 0 1332
spec 2220 129 2221
mp 885 2222 1332
= 1 302
= 48 302
imp 2225 86
all 2226
imp 2227 86
spec 421 129 1332
mp 841 1332 1332
intro 2230
intro 2231
mp 857 1332 2232
intro 2233
dne 2234
subst 849 17 0 1332 2235
mp 2228 2229 2236
refl 129
law 2238
subst 2224 129 0 2237 2239
mp 2217 2223 2240
intro 2241
mp 405 2216 2242
= 56 148
imp 2244 86
all 2245
imp 2246 86
= 1 406
= 235 369
imp 2249 86
all 2250
imp 2251 86
imp 779 193
= 475 369
imp 2254 86
imp 474 2255
imp 2256 86
imp 2257 86
all 2258
imp 2259 86
imp 785 2260
imp 2261 86
imp 2253 2262
imp 2263 86
imp 2264 838
imp 2252 2265
= 306 17
imp 2267 86
all 2268
imp 2269 86
imp 2078 193
+ 303 1
= 2272 17
imp 2273 86
imp 2083 2274
imp 2275 86
imp 2276 86
all 2277
imp 2278 86
imp 885 2279
imp 2280 86
imp 2271 2281
imp 2282 86
imp 2283 354
imp 2270 2284
all 2285
spec 562 17 1332
spec 2286 129 2287
spec 2266 5 2288
mp 841 2289 2235
mp 896 2290 1332
refl 66
law 2292
subst 2248 66 129 2291 2293
= 373 5
imp 2295 86
all 2296
imp 2297 86
= 1 150
refl 67
law 2300
subst 2299 67 1638 1686 2301
* 5 129
= 306 2303
imp 2304 86
all 2305
imp 2306 86
= 306 1773
imp 2308 86
all 2309
imp 2310 86
imp 939 2035
all 2312
imp 2313 86
imp 2034 2314
imp 2315 86
imp 2316 86
imp 2252 2317
imp 2318 86
= 56 1497
imp 2320 86
all 2321
imp 2322 86
imp 863 868
imp 2323 2324
imp 2319 2325
= 306 915
imp 2327 86
all 2328
imp 2329 86
imp 1016 2069
all 2331
imp 2332 86
imp 2068 2333
imp 2334 86
imp 2335 86
imp 2330 2336
imp 2337 86
* 17 915
= 56 2339
imp 2340 86
all 2341
imp 2342 86
imp 2323 863
imp 2343 2344
imp 2338 2345
all 2346
imp 1068 2109
all 2348
imp 2349 86
imp 2018 2350
imp 2351 86
imp 2352 86
imp 1064 2353
imp 2354 86
* 17 1012
= 56 2356
imp 2357 86
all 2358
imp 2359 86
imp 2343 873
imp 2360 2361
imp 2355 2362
all 2363
all 2364
= 262 1048
imp 2366 86
all 2367
imp 2368 86
imp 1127 850
all 2370
imp 2371 86
imp 845 2372
imp 2373 86
imp 2374 86
imp 2369 2375
imp 2376 86
* 17 1048
= 56 2378
imp 2379 86
all 2380
imp 2381 86
imp 2382 874
imp 2377 2383
all 2384
all 2385
all 2386
spec 880 129 1332
spec 2387 114 2388
spec 2365 17 2389
spec 2347 1 2390
spec 2326 129 2391
mp 858 2392 1332
* 1 129
= 235 2394
spec 2309 1 1332
spec 1349 1 1350
mp 2395 2396 2397
intro 2398
mp 2311 2393 2399
spec 63 114 1332
spec 2395 1 2401
subst 2298 262 1662 2402 1332
mp 2307 2400 2403
subst 2298 1638 67 2302 2404
subst 2247 129 66 2294 2405
mp 411 2243 2406
intro 2407
intro 2408
intro 2409
intro 2410
gen 2411
gen 2412
gen 2413
gen 2414
gen 2415
mp 909 2196 2416
intro 2417
imp 493 86
* 114 369
= 56 2420
imp 2421 86
all 2422
imp 2423 86
= 56 368
imp 2425 86
all 2426
imp 2427 86
* 129 915
= 56 2429
imp 2430 86
all 2431
imp 2432 86
= 56 914
imp 2434 86
all 2435
imp 2436 86
imp 2437 567
imp 2433 2438
all 2439
imp 2440 86
imp 2428 2441
imp 2442 86
imp 2443 86
imp 2424 2444
imp 2445 86
imp 2446 86
all 2447
* 302 1012
= 56 2449
imp 2450 86
all 2451
imp 2452 86
imp 2453 663
all 2454
imp 2455 86
imp 567 2456
imp 2457 86
imp 2458 86
imp 2433 2459
imp 2460 86
imp 2461 86
all 2462
imp 2463 86
spec 827 2303 1332
spec 2464 1640 2465
= 67 372
imp 2467 86
all 2468
imp 2469 86
= 262 368
imp 2471 86
all 2472
imp 2473 86
= 262 2420
imp 2475 86
all 2476
imp 2477 86
mp 2443 1332 1332
intro 2479
intro 2480
mp 2445 1332 2481
intro 2482
dne 2483
mp 2440 1332 1332
intro 2485
intro 2486
mp 2442 2484 2487
intro 2488
dne 2489
spec 2439 17 2490
= 859 859
spec 2476 302 1332
refl 859
law 2494
mp 2492 2493 2495
intro 2496
mp 2478 2491 2497
= 864 864
spec 2472 129 1332
refl 864
law 2501
mp 2499 2500 2502
intro 2503
mp 2474 2498 2504
= 262 918
imp 2506 86
all 2507
imp 2508 86
= 67 918
imp 2510 86
all 2511
imp 2512 86
imp 274 357
imp 710 2514
= 306 5
imp 2516 86
all 2517
imp 2518 86
imp 297 2519
imp 2270 2520
all 2521
spec 832 17 1332
spec 2522 5 2523
spec 2515 372 2524
= 262 914
imp 2526 86
all 2527
imp 2528 86
= 262 2429
imp 2530 86
all 2531
imp 2532 86
= 56 1026
imp 2534 86
all 2535
imp 2536 86
imp 2537 658
imp 2453 2538
= 67 914
imp 2540 86
all 2541
imp 2542 86
all 2539
imp 2544 86
imp 2543 2545
= 67 2429
imp 2547 86
all 2548
imp 2549 86
imp 2546 86
imp 2551 86
imp 2550 2552
mp 2551 1332 1332
intro 2554
intro 2555
mp 2553 1332 2556
intro 2557
dne 2558
mp 2544 1332 1332
intro 2560
intro 2561
mp 2546 2559 2562
intro 2563
dne 2564
spec 2539 17 2565
mp 2533 2566 1332
mp 2529 2567 1332
mp 266 2525 2568
= 56 1029
imp 2570 86
all 2571
imp 2572 86
imp 297 2210
= 1865 370
imp 2575 86
all 2576
imp 2577 86
imp 297 2578
all 2579
spec 836 114 1332
spec 2580 1 2581
spec 2574 129 2582
mp 2335 1332 1332
intro 2584
intro 2585
mp 2337 1332 2586
intro 2587
dne 2588
mp 2332 1332 1332
intro 2590
intro 2591
mp 2334 2589 2592
intro 2593
dne 2594
spec 2331 1 2595
= 1723 2429
imp 2597 86
all 2598
imp 2599 86
= 302 0
imp 2601 86
imp 2578 297
imp 2602 2603
all 2604
spec 415 114 1332
spec 2605 1 2606
spec 2212 369 2607
mp 2197 2608 1332
= 1 233
refl 262
law 2611
subst 2610 262 5 1332 2612
mp 2550 1332 1332
intro 2614
intro 2615
mp 2553 1332 2616
intro 2617
dne 2618
subst 2453 5 262 2613 2619
mp 2600 2609 2620
mp 939 2596 2621
= 1723 914
imp 2623 86
all 2624
imp 2625 86
spec 2212 302 2607
mp 2197 2627 1332
mp 2543 1332 1332
intro 2629
intro 2630
mp 2546 2559 2631
intro 2632
dne 2633
subst 2537 5 262 2613 2634
mp 2626 2628 2635
mp 849 2622 2636
mp 720 2583 2637
subst 2573 262 5 1332 2638
mp 2513 2569 2639
mp 2509 1332 2640
intro 2641
gen 2642
mp 273 2505 2643
intro 2644
dne 2645
mp 2470 1332 2646
intro 2647
gen 2648
mp 2448 2466 2649
intro 2650
dne 2651
mp 873 1332 2652
intro 2653
= 1 869
= 1662 0
refl 5
law 2657
subst 629 5 0 1332 2658
spec 49 17 1332
subst 2656 0 5 2659 2660
refl 1786
law 2662
subst 2655 1786 0 2661 2663
spec 94 1 1332
subst 297 0 1786 2664 2665
mp 873 1332 2666
intro 2667
mp 2419 2654 2668
intro 2669
dne 2670
intro 2671
intro 2672
intro 2673
gen 2674
gen 2675
gen 2676
gen 2677
gen 2678
mp 881 2418 2679
intro 2680
= 2198 148
imp 2682 86
all 2683
imp 2684 86
spec 2683 1 1332
* 465 5
= 2687 1
* 129 150
= 2689 235
refl 1803
law 2691
subst 2690 67 5 1332 2692
* 1 869
= 1 2689
= 2689 1
* 114 1638
* 129 1640
= 2698 1
* 1 406
* 5 465
= 2701 56
spec 2395 17 2401
refl 2700
law 2704
subst 2702 406 869 2703 2705
* 1662 17
* 2303 1
* 5 235
= 2708 2709
spec 82 114 1657
spec 2710 17 2711
* 262 17
* 233 114
= 2714 1662
refl 2713
law 2716
subst 2715 262 1662 2402 2717
= 1 2714
* 303 1
* 302 56
= 2720 2721
all 2722
spec 83 114 1332
spec 2723 1 2724
spec 1725 17 2725
subst 2719 2713 2697 2726 2717
subst 2699 2713 2707 2718 2727
subst 2699 2707 2700 2712 2728
subst 2699 2700 2694 2706 2729
subst 2690 67 1638 1686 2692
subst 2696 2697 2694 2730 2731
subst 2695 1803 2694 2732 2692
* 372 5
= 2734 1
* 17 1662
* 114 2303
= 2737 1
* 1638 114
spec 1710 114 1711
* 67 114
* 150 129
= 2742 2394
refl 2741
law 2744
subst 2743 67 1638 1686 2745
= 1 2742
spec 1722 114 1728
subst 2747 2741 2736 2748 2745
subst 2738 2741 2739 2746 2749
subst 2738 2739 2694 2740 2750
* 114 233
= 2752 262
refl 1789
law 2754
subst 2753 262 1662 2402 2755
* 372 1
* 114 235
= 2757 2758
spec 1726 114 1727
spec 2759 1 2760
subst 2735 1789 2736 2756 2761
subst 2735 2736 2694 2751 2762
= 2687 61
refl 407
law 2765
subst 2764 406 869 2703 2766
subst 2688 1788 2694 2763 2767
subst 2688 2694 1803 2733 2768
subst 2688 1803 150 2693 2769
mp 408 2686 2770
intro 2771
mp 2685 1332 2772
intro 2773
gen 2774
mp 296 1332 2775
intro 2776
dne 2777
intro 2778
gen 2779
gen 2780
gen 2781
mp 837 2681 2782
intro 2783
= 235 17
imp 2785 86
all 2786
imp 2787 86
= 306 114
imp 2789 86
all 2790
imp 2791 86
= 1724 17
spec 2790 56 1332
= 1608 1
* 1643 5
= 2796 1
= 2796 61
refl 1723
law 2799
subst 2798 233 114 1332 2800
subst 2797 262 17 1332 2801
= 1 2796
= 2206 1610
all 1671
spec 83 129 1332
spec 2805 5 2806
spec 2804 1 2807
subst 2803 1723 1724 2808 2800
subst 2795 1723 17 2802 2809
mp 2793 2794 2810
intro 2811
mp 2792 1332 2812
intro 2813
gen 2814
mp 265 1332 2815
intro 2816
dne 2817
mp 2788 1332 2818
intro 2819
gen 2820
mp 265 1332 2821
intro 2822
dne 2823
intro 2824
intro 2825
gen 2826
gen 2827
gen 2828
mp 833 2784 2829
intro 2830
= 25 17
imp 2832 86
all 2833
imp 2834 86
= 115 114
imp 2836 86
all 2837
imp 2838 86
imp 720 663
all 2840
imp 2841 86
imp 567 2842
imp 2843 86
imp 2844 86
imp 662 2845
imp 2846 86
imp 2847 86
all 2848
imp 2849 86
imp 2839 2850
= 25 129
imp 2852 86
all 2853
imp 2854 86
imp 2855 822
all 2856
spec 825 5 1332
spec 2857 5 2858
spec 2851 1 2859
spec 99 5 1332
mp 2835 2860 2861
gen 2862
gen 2863
mp 828 2831 2864
intro 2865
= 25 459
imp 2867 86
all 2868
imp 2869 86
imp 2870 822
all 2871
all 2872
imp 825 2873
all 2874
= 25 0
imp 2876 86
all 2877
imp 2878 86
imp 2879 822
all 2880
all 2881
ind 825
imp 658 568
all 2884
imp 2885 86
imp 89 2886
imp 2887 86
imp 2888 86
imp 567 2889
imp 2890 86
spec 820 1 1332
= 67 17
imp 2893 86
all 2894
imp 2895 86
imp 658 658
imp 567 2897
all 2898
imp 2899 86
imp 2896 2900
imp 2901 86
imp 2902 86
imp 297 2903
imp 2904 86
spec 260 5 1332
mp 2879 2906 1332
subst 629 5 0 2907 2658
spec 576 1 1332
subst 2905 0 5 2908 2909
mp 2891 2892 2910
intro 2911
intro 2912
gen 2913
gen 2914
mp 2882 2883 2915
= 1 5
imp 404 2917
= 612 17
imp 2919 86
all 2920
imp 2921 86
imp 2922 86
imp 537 2923
imp 2924 86
imp 498 2925
imp 2926 86
imp 2918 2927
imp 2928 86
imp 2929 86
all 2930
spec 650 1 1332
spec 649 5 2932
imp 809 86
all 2934
imp 2935 86
imp 737 86
all 2937
= 8 129
imp 2939 86
all 2940
imp 2941 86
= 25 302
imp 2943 86
all 2944
imp 2945 86
imp 2946 822
= 25 369
imp 2948 86
all 2949
imp 2950 86
imp 2951 822
all 2952
spec 2953 1 1332
spec 2947 17 2954
= 7 437
imp 2956 86
all 2957
imp 2958 86
spec 653 1 1332
spec 652 114 2960
= 115 437
imp 2962 86
all 2963
imp 2964 86
= 130 5
imp 2966 86
all 2967
imp 2968 86
imp 2969 188
imp 789 2970
= 460 17
imp 2972 86
all 2973
imp 2974 86
= 460 5
imp 2976 86
all 2977
imp 2978 86
imp 110 2979
imp 2975 2980
all 2981
spec 127 195 1332
spec 2982 17 2983
spec 2971 459 2984
mp 2926 1332 1332
intro 2986
intro 2987
mp 2928 1332 2988
intro 2989
dne 2990
= 0 17
imp 2992 86
= 2 114
imp 2994 86
all 2995
imp 2996 86
imp 2219 427
imp 104 2998
spec 212 0 1332
spec 2999 17 3000
spec 104 17 1332
mp 2997 3001 3002
refl 0
law 3004
subst 193 0 17 1332 3005
mp 404 1332 3006
intro 3007
mp 2993 3003 3008
mp 498 2991 3009
mp 537 1332 1332
intro 3011
intro 3012
mp 2924 3010 3013
intro 3014
dne 3015
mp 537 2985 3016
mp 2965 3017 1332
mp 2959 2961 3018
mp 2942 2955 3019
imp 849 721
all 3021
imp 3022 86
imp 662 3023
imp 3024 86
imp 3025 86
imp 720 3026
imp 3027 86
imp 3028 86
all 3029
imp 3030 86
spec 3029 1 1332
= 17 114
imp 2078 3033
+ 306 114
= 3035 129
imp 3036 86
all 3037
imp 3038 86
imp 3039 86
imp 464 3040
imp 3041 86
imp 885 3042
imp 3043 86
imp 3034 3044
imp 3045 86
imp 849 567
imp 662 3047
all 3048
imp 3049 86
imp 720 3050
imp 3051 86
imp 3052 86
imp 658 3053
imp 3054 86
imp 3055 3028
imp 3046 3056
= 5 129
imp 2601 3058
= 171 369
imp 3060 86
all 3061
imp 3062 86
+ 373 17
= 3064 302
imp 3065 86
all 3066
imp 3067 86
imp 3068 86
imp 3063 3069
imp 3070 86
imp 913 3071
imp 3072 86
imp 3059 3073
imp 3074 86
imp 939 567
imp 658 3076
all 3077
imp 3078 86
imp 849 3079
imp 3080 86
imp 3081 86
imp 567 3082
imp 3083 86
imp 939 3047
all 3085
imp 3086 86
imp 720 3087
imp 3088 86
imp 3089 86
imp 849 3090
imp 3091 86
imp 3084 3092
imp 3075 3093
all 3094
= 369 0
imp 3096 780
= 171 915
imp 3098 86
all 3099
imp 3100 86
+ 919 17
= 3102 114
imp 3103 86
all 3104
imp 3105 86
imp 3106 86
imp 3101 3107
imp 3108 86
imp 1042 3109
imp 3110 86
imp 3097 3111
imp 3112 86
imp 1016 567
imp 658 3114
all 3115
imp 3116 86
imp 939 3117
imp 3118 86
imp 3119 86
imp 567 3120
imp 3121 86
imp 1016 672
all 3123
imp 3124 86
imp 658 3125
imp 3126 86
imp 3127 86
imp 939 3128
imp 3129 86
imp 3122 3130
imp 3113 3131
all 3132
all 3133
spec 814 114 1332
spec 3134 17 3135
spec 3095 5 3136
spec 3057 1 3137
mp 801 3138 1332
mp 737 3139 1332
mp 809 3032 3140
intro 3141
mp 3031 1332 3142
intro 3143
gen 3144
mp 2938 3020 3145
intro 3146
dne 3147
mp 2936 1332 3148
intro 3149
gen 3150
mp 2931 2933 3151
intro 3152
dne 3153
mp 822 1332 3154
intro 3155
subst 2905 0 5 2659 2909
mp 2891 2892 3157
intro 3158
mp 822 1332 3159
intro 3160
mp 2419 3156 3161
intro 3162
dne 3163
intro 3164
gen 3165
gen 3166
intro 3167
gen 3168
mp 2875 2916 3169
mp 826 2866 3170
intro 3171
imp 720 3047
all 3173
imp 3174 86
imp 720 3175
imp 3176 86
imp 3177 86
imp 662 3178
imp 3179 86
imp 3180 3028
imp 849 663
all 3182
imp 3183 86
imp 567 3184
imp 3185 86
imp 3186 86
imp 720 3187
imp 3188 86
imp 658 3047
all 3190
imp 3191 86
imp 720 3192
imp 3193 86
imp 3194 86
imp 567 3195
imp 3196 86
imp 3189 3197
all 3198
spec 683 17 1332
spec 3199 114 3200
spec 3181 1 3201
+ 129 306
= 685 3203
imp 3204 86
all 3205
imp 3206 86
imp 3207 86
all 3208
imp 3209 86
+ 302 373
= 1621 3211
imp 3212 86
all 3213
imp 3214 86
imp 3215 86
all 3216
imp 3217 86
imp 3055 3180
imp 3218 3219
+ 302 916
+ 114 919
= 3221 3222
imp 3223 86
all 3224
imp 3225 86
imp 3226 86
all 3227
imp 3228 86
imp 720 3076
all 3230
imp 3231 86
imp 849 3232
imp 3233 86
imp 3234 86
imp 662 3235
imp 3236 86
imp 3237 3084
imp 3229 3238
all 3239
+ 114 1030
= 1478 3241
imp 3242 86
all 3243
imp 3244 86
imp 3245 86
all 3246
imp 3247 86
imp 662 3114
all 3249
imp 3250 86
imp 939 3251
imp 3252 86
imp 3253 86
imp 658 3254
imp 3255 86
imp 3256 3122
imp 3248 3257
all 3258
all 3259
spec 742 114 1332
spec 3260 5 3261
spec 3240 17 3262
spec 3220 1 3263
imp 2078 610
+ 306 5
= 3266 129
imp 3267 86
all 3268
imp 3269 86
imp 3270 86
imp 474 3271
imp 3272 86
imp 885 3273
imp 3274 86
imp 3265 3275
imp 3276 86
+ 17 370
= 3278 3211
imp 3279 86
all 3280
imp 3281 86
imp 3282 86
all 3283
imp 3284 86
imp 3277 3285
= 1 129
imp 493 3287
= 635 302
imp 3289 86
all 3290
imp 3291 86
imp 3292 86
imp 433 3293
imp 3294 86
imp 634 3295
imp 3296 86
imp 3288 3297
imp 3298 86
+ 369 262
= 285 3300
imp 3301 86
all 3302
imp 3303 86
imp 3304 86
all 3305
imp 3306 86
imp 3299 3307
all 3308
spec 777 17 1332
spec 3309 114 3310
spec 3286 5 3311
mp 801 3312 1332
mp 3210 3264 3313
mp 737 3314 1332
mp 729 3202 3315
intro 3316
intro 3317
gen 3318
gen 3319
gen 3320
gen 3321
mp 815 3172 3322
intro 3323
imp 527 86
all 3325
= 538 302
imp 3327 86
imp 537 3328
imp 3329 86
imp 3330 86
all 3331
imp 3332 86
imp 634 3333
imp 3334 86
imp 744 3335
imp 3336 86
imp 3337 86
all 3338
imp 3339 86
spec 752 17 1332
spec 3340 5 3341
+ 302 235
= 234 3343
imp 3344 86
all 3345
imp 3346 86
imp 3347 86
all 3348
imp 3349 86
spec 3348 1 1332
+ 5 67
* 17 0
+ 114 3353
= 3352 3354
spec 769 0 1332
= 285 1
+ 150 17
= 3358 1
* 114 0
+ 129 3360
= 1 3361
= 3361 1
+ 114 0
add0 114
law 3365
= 3361 130
mul0 17
law 3368
refl 3354
law 3370
subst 3367 3353 0 3369 3371
subst 3363 3364 114 3366 3372
subst 3362 3354 114 3373 3371
= 5 114
imp 404 3375
= 171 114
imp 3377 86
all 3378
imp 3379 86
+ 262 17
= 3381 129
imp 3382 86
all 3383
imp 3384 86
imp 3385 86
imp 3380 3386
imp 3387 86
imp 498 3388
imp 3389 86
imp 3376 3390
imp 3391 86
imp 779 493
= 149 302
imp 3394 86
imp 474 3395
imp 3396 86
imp 3397 86
all 3398
imp 3399 86
imp 785 3400
imp 3401 86
imp 3393 3402
imp 3403 86
imp 779 3287
+ 235 5
= 3406 302
imp 3407 86
all 3408
imp 3409 86
imp 3410 86
imp 502 3411
imp 3412 86
imp 785 3413
imp 3414 86
imp 3405 3415
imp 3416 86
imp 3417 517
imp 3404 3418
= 2084 369
imp 3420 86
imp 2083 3421
imp 3422 86
imp 3423 86
all 3424
imp 3425 86
imp 885 3426
imp 3427 86
imp 2079 3428
imp 3429 86
imp 2078 2224
= 3266 369
imp 3432 86
all 3433
imp 3434 86
imp 3435 86
imp 474 3436
imp 3437 86
imp 885 3438
imp 3439 86
imp 3431 3440
imp 3441 86
imp 3442 476
imp 3430 3443
all 3444
= 1 369
imp 404 3446
= 612 915
imp 3448 86
all 3449
imp 3450 86
imp 3451 86
imp 537 3452
imp 3453 86
imp 498 3454
imp 3455 86
imp 3447 3456
imp 3457 86
imp 3458 949
imp 2014 3459
all 3460
all 3461
spec 765 114 1332
spec 3462 17 3463
spec 3445 1 3464
spec 3419 5 3465
mp 527 3466 1332
mp 3392 3467 1332
subst 3359 114 3354 3374 3468
+ 1638 5
= 1 3358
= 3358 42
refl 635
law 3473
subst 3472 67 1638 1686 3474
subst 3471 635 3470 3475 3474
+ 5 1638
= 25 42
spec 15 5 1332
spec 3478 1638 3479
= 285 25
refl 3352
law 3482
subst 3481 67 1638 1686 3483
subst 3357 3477 3470 3480 3484
subst 3357 3470 635 3476 3485
subst 3357 635 3354 3469 3486
mp 3355 3356 3487
intro 3488
mp 771 3351 3489
intro 3490
mp 3350 1332 3491
intro 3492
gen 3493
mp 3326 3342 3494
intro 3495
dne 3496
intro 3497
gen 3498
gen 3499
gen 3500
mp 778 3324 3501
intro 3502
= 2045 302
imp 3504 86
imp 474 3505
imp 3506 86
imp 3507 86
all 3508
imp 3509 86
imp 785 3510
imp 3511 86
imp 2044 3512
imp 3513 86
imp 3417 507
imp 3514 3515
imp 785 3516
imp 3442 479
imp 3430 3518
imp 885 3519
all 3520
imp 3458 952
imp 2014 3522
imp 498 3523
all 3524
all 3525
spec 759 114 1332
spec 3526 17 3527
spec 3521 5 3528
spec 3517 1 3529
mp 498 3530 3009
mp 514 3531 1332
mp 623 3532 1332
mp 539 1332 1332
intro 3534
intro 3535
mp 541 3533 3536
intro 3537
dne 3538
mp 539 1332 3539
intro 3540
+ 406 5
= 3542 1
mp 611 1332 1332
intro 3544
intro 3545
mp 622 1332 3546
intro 3547
dne 3548
mp 404 3549 1332
spec 3 1 1332
= 3542 13
= 406 1
* 0 5
spec 49 5 1332
= 406 1638
subst 3556 17 0 1332 2293
subst 3553 3554 0 3555 3557
refl 538
law 3559
subst 3552 66 0 3558 3560
subst 3543 2 1 3551 3561
subst 3543 1 114 3550 3562
mp 539 1332 3563
intro 3564
mp 405 3541 3565
intro 3566
dne 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 766 3503 3574
intro 3575
mp 511 1332 1332
intro 3577
intro 3578
mp 513 1332 3579
intro 3580
dne 3581
mp 498 3582 1332
= 3542 129
imp 3584 86
imp 789 3585
imp 3586 86
= 790 302
imp 3588 86
all 3589
imp 3590 86
imp 3591 86
imp 789 3592
imp 3593 86
imp 464 3589
imp 3595 86
* 302 129
+ 3597 1
= 3598 369
imp 3599 86
imp 2083 3600
imp 3601 86
= 114 1
imp 780 86
imp 3603 3604
= 171 302
imp 3606 86
all 3607
imp 3608 86
+ 465 5
= 3610 302
imp 3611 86
imp 3609 3612
imp 3613 86
= 460 369
imp 3615 86
all 3616
imp 3617 86
+ 3597 17
= 3619 369
imp 3620 86
imp 3618 3621
imp 3622 86
= 2272 369
imp 3624 86
imp 2083 3625
imp 3626 86
= 129 5
imp 3628 482
imp 3629 86
imp 3627 3630
imp 3623 3631
= 438 915
imp 3633 86
all 3634
imp 3635 86
+ 1369 114
= 3637 915
imp 3638 86
imp 3636 3639
imp 3640 86
= 7 915
imp 3642 86
all 3643
imp 3644 86
+ 370 1
= 3646 915
imp 3647 86
imp 3645 3648
imp 3649 86
= 302 5
imp 3603 86
imp 3651 3652
imp 3653 86
imp 3650 3654
imp 3641 3655
all 3656
= 460 1012
imp 3658 86
all 3659
imp 3660 86
+ 1353 17
= 3662 1012
imp 3663 86
imp 3661 3664
imp 3665 86
= 7 1012
imp 3667 86
all 3668
imp 3669 86
+ 916 1
= 3671 1012
imp 3672 86
imp 3670 3673
imp 3674 86
= 369 5
imp 3676 482
imp 3677 86
imp 3675 3678
imp 3666 3679
all 3680
all 3681
= 460 1048
imp 3683 86
all 3684
imp 3685 86
* 1012 114
+ 3687 17
= 3688 1048
imp 3689 86
imp 3686 3690
imp 3691 86
= 7 1048
imp 3693 86
all 3694
imp 3695 86
+ 1027 1
= 3697 1048
imp 3698 86
imp 3696 3699
imp 3700 86
imp 3701 484
imp 3692 3702
all 3703
all 3704
all 3705
= 466 1107
imp 3707 86
imp 464 3708
imp 3709 86
= 475 1107
imp 3711 86
imp 474 3712
imp 3713 86
imp 3714 484
imp 3710 3715
all 3716
all 3717
all 3718
all 3719
spec 491 302 1332
spec 3720 129 3721
spec 3706 114 3722
spec 3682 5 3723
spec 3657 1 3724
spec 3632 17 3725
mp 3614 3726 1332
mp 3596 3727 1332
mp 780 1332 1332
intro 3729
intro 3730
mp 3605 3728 3731
intro 3732
dne 3733
subst 3602 5 17 3734 1332
intro 3735
mp 464 1332 1332
mp 3588 3737 1332
intro 3738
mp 3596 3736 3739
mp 470 1332 3740
intro 3741
gen 3742
mp 3590 1332 3743
intro 3744
dne 3745
intro 3746
mp 3591 1332 1332
intro 3748
intro 3749
mp 3593 1332 3750
intro 3751
dne 3752
mp 3591 3747 3753
intro 3754
mp 789 1332 1332
intro 3756
intro 3757
mp 3593 1332 3758
intro 3759
dne 3760
mp 789 3755 3761
intro 3762
imp 779 3058
imp 785 3594
imp 3765 86
imp 3764 3766
mp 3765 1332 1332
intro 3768
intro 3769
mp 3767 1332 3770
intro 3771
dne 3772
mp 785 3773 1332
mp 3594 3763 3774
intro 3775
mp 504 1332 1332
intro 3777
intro 3778
mp 506 1332 3779
intro 3780
dne 3781
mp 504 3776 3782
intro 3783
mp 502 1332 1332
intro 3785
intro 3786
mp 506 1332 3787
intro 3788
dne 3789
mp 502 3784 3790
intro 3791
mp 507 3792 1332
mp 3587 1332 3793
intro 3794
gen 3795
mp 509 3583 3796
intro 3797
dne 3798
intro 3799
intro 3800
intro 3801
gen 3802
gen 3803
gen 3804
gen 3805
mp 760 3576 3806
intro 3807
= 538 129
imp 3809 86
imp 537 3810
imp 3811 86
imp 3812 86
all 3813
imp 3814 86
imp 3815 86
all 3816
imp 3817 86
imp 427 3818
spec 608 5 1332
spec 3819 1 3820
spec 2999 1 3000
spec 104 1 1332
mp 104 3822 3823
subst 193 0 1 1332 3005
mp 193 1332 3825
intro 3826
mp 2219 3824 3827
mp 427 3821 3828
imp 3326 86
imp 479 86
all 3831
imp 3832 86
imp 785 3833
imp 3834 86
imp 2253 3835
imp 3836 86
imp 3837 86
all 3838
imp 3839 86
spec 3838 5 1332
imp 507 3514
imp 479 3430
all 3843
imp 952 2014
all 3845
all 3846
spec 546 114 1332
spec 3847 17 3848
spec 3844 5 3849
spec 3842 1 3850
mp 542 3851 1332
mp 514 3841 3852
intro 3853
mp 3840 1332 3854
intro 3855
gen 3856
mp 602 1332 3857
intro 3858
dne 3859
mp 3830 1332 3860
intro 3861
gen 3862
mp 605 3829 3863
intro 3864
dne 3865
mp 751 1332 3866
intro 3867
= 0 0
imp 193 3869
* 5 0
+ 3871 1
= 3872 17
imp 3873 86
imp 433 3874
imp 3875 86
imp 3876 86
all 3877
imp 3878 86
imp 427 3879
imp 3880 86
imp 3870 3881
imp 3882 86
spec 749 0 1332
intro 3005
mp 3870 1332 3885
spec 2220 1 2221
mp 427 3887 1332
refl 1
law 3889
subst 2917 1 0 1332 3890
mp 2218 3888 3891
intro 3892
dne 3893
intro 3894
mp 3880 3886 3895
intro 3896
mp 3883 3884 3897
intro 3898
mp 751 1332 3899
intro 3900
mp 194 3868 3901
intro 3902
dne 3903
gen 3904
gen 3905
mp 753 3808 3906
intro 3907
+ 114 66
+ 0 67
= 3909 3910
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
spec 299 1 1332
spec 298 5 3918
+ 129 66
= 3920 3910
imp 3921 86
all 3922
imp 3923 86
imp 3924 86
all 3925
imp 3926 86
= 3909 389
imp 3928 86
all 3929
imp 3930 86
imp 3931 86
all 3932
imp 3933 86
+ 129 150
+ 302 262
= 3935 3936
imp 3937 86
all 3938
imp 3939 86
imp 3940 86
all 3941
imp 3942 86
+ 302 150
+ 17 262
= 3944 3945
imp 3946 86
all 3947
imp 3948 86
imp 3949 86
all 3950
imp 3951 86
= 3935 3945
imp 3953 86
all 3954
imp 3955 86
imp 3956 86
all 3957
imp 3958 86
imp 3952 3959
imp 3943 3960
+ 302 233
= 3962 245
imp 3963 86
all 3964
imp 3965 86
imp 3966 86
all 3967
imp 3968 86
= 3962 236
imp 3970 86
all 3971
imp 3972 86
imp 3973 86
all 3974
imp 3975 86
imp 243 3976
imp 3969 3977
all 3978
spec 705 1 1332
spec 704 5 3980
spec 3979 17 3981
spec 3961 0 3982
+ 114 67
= 3920 3984
imp 3985 86
all 3986
imp 3987 86
imp 3988 86
all 3989
imp 3990 86
= 285 3936
imp 3992 86
all 3993
imp 3994 86
imp 3995 86
all 3996
imp 3997 86
imp 3952 3998
spec 255 1 1332
spec 254 17 4000
spec 3999 5 4001
= 67 302
imp 4003 86
all 4004
imp 4005 86
+ 302 370
+ 17 373
= 4007 4008
imp 4009 86
all 4010
imp 4011 86
imp 4012 86
all 4013
imp 4014 86
imp 4015 3952
imp 4006 4016
= 262 369
imp 4018 86
all 4019
imp 4020 86
+ 114 916
+ 17 919
= 4022 4023
imp 4024 86
all 4025
imp 4026 86
imp 4027 86
all 4028
imp 4029 86
imp 4030 243
imp 4021 4031
all 4032
spec 715 1 1332
spec 714 114 4034
spec 4033 17 4035
spec 4017 5 4036
mp 726 1332 1332
intro 4038
intro 4039
mp 728 1332 4040
intro 4041
dne 4042
mp 662 1332 1332
intro 4044
intro 4045
mp 725 4043 4046
intro 4047
dne 4048
mp 662 4037 4049
mp 323 4050 1332
mp 3991 4002 4051
mp 3934 3983 4052
spec 335 1 1332
spec 334 17 4054
mp 658 1332 1332
intro 4056
intro 4057
mp 728 1332 4058
intro 4059
dne 4060
mp 658 4055 4061
mp 3927 4053 4062
mp 3917 3919 4063
mp 567 1332 4064
mp 662 1332 4049
imp 849 658
imp 720 4067
all 4068
imp 4069 86
imp 4006 4070
imp 4071 86
imp 4072 86
imp 1011 4073
mp 4072 1332 1332
intro 4075
intro 4076
mp 4074 1332 4077
intro 4078
dne 4079
mp 4069 1332 1332
intro 4081
intro 4082
mp 4071 4080 4083
intro 4084
dne 4085
spec 4068 1 4086
= 388 3910
imp 4088 86
all 4089
imp 4090 86
imp 4091 86
all 4092
imp 4093 86
spec 298 114 3918
+ 369 150
= 4096 3936
imp 4097 86
all 4098
imp 4099 86
imp 4100 86
all 4101
imp 4102 86
= 4096 3945
imp 4104 86
all 4105
imp 4106 86
imp 4107 86
all 4108
imp 4109 86
imp 3952 4110
imp 4103 4111
+ 915 233
= 4113 245
imp 4114 86
all 4115
imp 4116 86
imp 4117 86
all 4118
imp 4119 86
= 4113 236
imp 4121 86
all 4122
imp 4123 86
imp 4124 86
all 4125
imp 4126 86
imp 243 4127
imp 4120 4128
all 4129
spec 704 114 3980
spec 4130 17 4131
spec 4112 0 4132
= 3920 961
imp 4134 86
all 4135
imp 4136 86
imp 4137 86
all 4138
imp 4139 86
spec 3999 114 4001
= 3221 4023
imp 4142 86
all 4143
imp 4144 86
imp 4145 86
all 4146
imp 4147 86
imp 4148 3952
imp 931 4149
+ 114 1027
+ 17 1030
= 4151 4152
imp 4153 86
all 4154
imp 4155 86
imp 4156 86
all 4157
imp 4158 86
imp 4159 243
imp 2018 4160
all 4161
spec 714 129 4034
spec 4162 17 4163
spec 4150 114 4164
mp 720 4165 1332
+ 129 373
= 4007 4167
imp 4168 86
all 4169
imp 4170 86
imp 4171 86
all 4172
imp 4173 86
+ 369 916
= 4175 4023
imp 4176 86
all 4177
imp 4178 86
imp 4179 86
all 4180
imp 4181 86
+ 17 916
+ 369 919
= 4183 4184
imp 4185 86
all 4186
imp 4187 86
imp 4188 86
all 4189
imp 4190 86
imp 4182 4191
+ 17 1027
= 4193 3241
imp 4194 86
all 4195
imp 4196 86
imp 4197 86
all 4198
imp 4199 86
imp 4159 4200
all 4201
spec 255 129 1332
spec 4202 114 4203
spec 4192 17 4204
mp 4174 4205 1332
mp 3218 4166 4206
mp 4140 4141 4207
mp 396 4133 4208
mp 658 4055 1332
mp 3927 4209 4210
mp 4094 4095 4211
mp 662 4087 4212
mp 720 4213 1332
intro 4214
intro 4215
gen 4216
mp 731 4066 4217
intro 4218
mp 734 4065 4219
intro 4220
intro 4221
intro 4222
gen 4223
gen 4224
gen 4225
gen 4226
mp 743 3908 4227
intro 4228
+ 114 373
= 1621 4230
imp 4231 86
all 4232
imp 4233 86
imp 4234 86
all 4235
imp 4236 86
+ 129 919
= 3221 4238
imp 4239 86
all 4240
imp 4241 86
imp 4242 86
all 4243
imp 4244 86
+ 369 1027
= 4246 1479
imp 4247 86
all 4248
imp 4249 86
imp 4250 86
all 4251
imp 4252 86
* 915 406
+ 302 4254
= 4255 4238
imp 4256 86
all 4257
imp 4258 86
spec 4251 66 1332
* 369 66
+ 129 4261
+ 114 1866
= 4262 4263
spec 4257 67 1332
= 4255 1
* 1616 5
+ 129 4267
* 915 114
* 4269 17
+ 302 4270
= 4271 1
+ 114 1865
* 4269 5
+ 129 4274
= 4275 1
* 1 1497
+ 4277 114
* 915 150
+ 129 4279
= 1 4280
= 4280 1
+ 114 4277
spec 1752 4277 1753
= 4280 130
= 4279 1
* 369 1638
* 915 1640
= 4288 1
* 1 1616
* 5 4269
= 4291 56
* 1 915
= 919 4293
spec 63 369 1332
spec 4294 17 4295
refl 4290
law 4297
subst 4292 1616 1497 4296 4298
* 1363 17
* 5 915
* 4301 1
* 5 919
= 4302 4303
spec 82 369 1657
spec 4304 17 4305
* 373 17
* 916 114
= 4308 1662
spec 4294 1 4295
refl 4307
law 4311
subst 4309 373 1363 4310 4312
= 1 4308
* 1027 1
* 1012 56
= 4315 4316
all 4317
spec 83 369 1332
spec 4318 1 4319
spec 1674 17 4320
subst 4314 4307 4287 4321 4312
subst 4289 4307 4300 4313 4322
subst 4289 4300 4290 4306 4323
subst 4289 4290 4277 4299 4324
= 4279 919
refl 1866
law 4327
subst 4326 67 1638 1686 4328
subst 4286 4287 4277 4325 4329
refl 4263
law 4331
subst 4285 1866 4277 4330 4332
subst 4282 4283 4278 4284 4333
subst 4281 4263 4278 4334 4332
= 4275 130
= 4274 1
* 1933 5
= 4338 1
* 17 1363
* 114 4301
= 4341 1
* 1638 369
spec 1710 369 1711
* 67 369
* 150 915
= 4346 4293
refl 4345
law 4348
subst 4347 67 1638 1686 4349
= 1 4346
spec 1722 369 1728
subst 4351 4345 4340 4352 4349
subst 4342 4345 4343 4350 4353
subst 4342 4343 4277 4344 4354
* 114 916
= 4356 262
refl 1854
law 4358
subst 4357 373 1363 4310 4359
* 1933 1
* 114 919
= 4361 4362
spec 1726 369 1727
spec 4363 1 4364
subst 4339 1854 4340 4360 4365
subst 4339 4340 4277 4355 4366
= 4274 61
refl 1865
law 4369
subst 4368 1616 1497 4296 4370
subst 4337 1853 4277 4367 4371
refl 4273
law 4373
subst 4336 1865 4277 4372 4374
subst 4276 4283 4278 4284 4375
subst 4276 4278 4263 4335 4376
+ 129 61
= 1621 4378
= 1 4269
refl 1616
law 4381
subst 4380 1616 302 1332 4382
subst 4379 302 1616 4383 1757
subst 1749 4273 4263 4377 4384
subst 1820 316 4263 4385 1332
+ 302 1638
= 4271 4387
refl 4268
law 4389
subst 4388 1616 302 1332 4390
subst 4272 315 4263 4386 4391
* 5 1497
+ 4393 129
= 1 4271
+ 129 4393
spec 1824 4393 1825
= 4271 1822
= 4270 1
* 1497 5
* 1933 17
= 4401 1
* 17 1653
* 114 2339
= 4404 1
* 1786 369
spec 1790 369 1793
* 66 369
* 406 915
= 4409 4293
refl 4408
law 4411
subst 4410 66 1786 1798 4412
= 1 4409
spec 1804 369 1805
subst 4414 4408 4403 4415 4412
subst 4405 4408 4406 4413 4416
subst 4405 4406 4393 4407 4417
* 17 370
* 915 17
* 114 4420
= 4421 262
spec 4294 5 4295
refl 4419
law 4424
subst 4422 370 1653 4423 4425
spec 4363 5 4364
subst 4402 4419 4403 4426 4427
subst 4402 4403 4393 4418 4428
= 4270 1638
refl 4267
law 4431
subst 4430 1616 1497 4296 4432
subst 4399 4400 4393 4429 4433
subst 4398 4267 4393 4434 4390
subst 4272 4396 4394 4397 4435
subst 4395 4268 4394 4436 4390
= 4255 1822
= 4254 1
* 369 1786
* 915 869
= 4441 1
* 5 1616
* 17 4269
= 4444 67
refl 4443
law 4446
subst 4445 1616 1497 4296 4447
* 1653 17
* 2339 1
* 17 919
= 4450 4451
spec 1791 369 1792
spec 4452 17 4453
* 370 17
* 4420 114
= 4456 1662
refl 4455
law 4458
subst 4457 370 1653 4423 4459
= 1 4456
* 4420 1
* 915 67
= 4462 4463
spec 4318 5 4319
spec 4464 17 4465
subst 4461 4455 4440 4466 4459
subst 4442 4455 4449 4460 4467
subst 4442 4449 4443 4454 4468
subst 4442 4443 4393 4448 4469
= 4254 919
refl 4261
law 4472
subst 4471 66 1786 1798 4473
subst 4439 4440 4393 4470 4474
refl 4262
law 4476
subst 4438 4261 4393 4475 4477
subst 4266 4396 4394 4397 4478
subst 4266 4394 4268 4437 4479
subst 4266 4268 4263 4392 4480
mp 4264 4265 4481
intro 4482
mp 4259 4260 4483
intro 4484
mp 4253 1332 4485
intro 4486
gen 4487
mp 319 1332 4488
intro 4489
dne 4490
mp 4245 1332 4491
intro 4492
gen 4493
mp 322 1332 4494
intro 4495
dne 4496
mp 4237 1332 4497
intro 4498
gen 4499
mp 709 1332 4500
intro 4501
dne 4502
intro 4503
intro 4504
gen 4505
gen 4506
gen 4507
gen 4508
mp 716 4229 4509
intro 4510
= 4007 4230
imp 4512 86
all 4513
imp 4514 86
imp 4515 86
all 4516
imp 4517 86
= 4175 4238
imp 4519 86
all 4520
imp 4521 86
imp 4522 86
all 4523
imp 4524 86
+ 915 1027
= 4526 1479
imp 4527 86
all 4528
imp 4529 86
imp 4530 86
all 4531
imp 4532 86
+ 1012 1049
= 4534 1488
imp 4535 86
all 4536
imp 4537 86
imp 4538 86
all 4539
imp 4540 86
* 1012 135
+ 915 4542
= 4543 1479
imp 4544 86
all 4545
imp 4546 86
spec 4539 137 1332
* 915 137
+ 369 4549
* 915 25
+ 129 4551
= 4550 4552
spec 4545 25 1332
= 4543 1
+ 369 4269
+ 4556 916
* 1012 129
+ 915 4558
* 1012 17
+ 4559 4560
= 4561 1
+ 302 4420
+ 4563 916
+ 369 3687
+ 4565 4560
= 4566 1
+ 3221 4420
+ 369 4560
+ 4569 3687
= 4570 1
+ 4238 4420
+ 1542 3687
= 4573 1
+ 2339 129
+ 4293 4575
* 1012 137
+ 302 4577
= 1 4578
= 4578 1
+ 4293 2339
+ 129 4581
* 5 1012
+ 4583 1931
+ 302 4584
= 4585 1
+ 129 2339
+ 4293 4587
+ 302 1931
+ 4583 4589
+ 4583 1
= 4590 4591
spec 1824 2339 1825
refl 4588
law 4594
subst 4592 4587 4575 4593 4595
+ 302 4591
+ 4583 1822
= 4597 4598
+ 369 8
+ 369 1
+ 5 4601
= 4600 4602
all 4603
spec 34 129 1332
spec 4604 4293 4605
spec 4599 2339 4606
subst 4586 4588 4576 4596 4607
= 4578 1822
= 4577 1
* 915 42
+ 5 114
* 1012 4612
= 4613 1
+ 919 4420
+ 1027 3687
= 4616 1
+ 4293 4420
+ 4583 3687
= 4619 4591
* 1 1012
= 1030 4621
spec 63 915 1332
spec 4622 17 4623
refl 4618
law 4625
subst 4620 4420 2339 4624 4626
+ 1 3687
= 4616 4628
spec 4622 1 4623
refl 4615
law 4631
subst 4629 919 4293 4630 4632
subst 4617 4618 4581 4627 4633
* 1012 8
+ 1027 1030
= 4635 4636
* 1048 8
+ 1049 1052
= 4638 4639
all 4640
spec 71 915 1332
spec 4641 1 4642
spec 4637 17 4643
subst 4614 4615 4581 4634 4644
= 4577 1030
+ 1 114
= 115 4647
spec 15 17 1332
spec 4648 1 4649
refl 4551
law 4651
subst 4646 25 42 4650 4652
subst 4610 4611 4581 4645 4653
refl 4552
law 4655
subst 4609 4551 4581 4654 4656
subst 4580 4582 4576 4608 4657
subst 4579 4552 4576 4658 4656
+ 4293 129
+ 4660 2339
+ 4583 302
+ 4662 1931
= 4663 1
+ 4662 1
= 4665 4598
+ 2378 5
+ 4667 1
+ 2378 8
= 4668 4669
all 4670
spec 23 4293 1332
spec 4671 129 4672
spec 4666 2339 4673
subst 4664 4588 4576 4596 4674
+ 4660 4420
+ 4662 3687
= 4677 4665
refl 4676
law 4679
subst 4678 4420 2339 4624 4680
= 4573 4628
= 1542 1
+ 129 4293
spec 1824 4293 1825
= 1542 1822
refl 4238
law 4687
subst 4686 919 4293 4630 4688
subst 4683 4684 4660 4685 4689
refl 4572
law 4691
subst 4682 4238 4660 4690 4692
subst 4574 4676 4661 4681 4693
subst 4574 4661 4576 4675 4694
subst 4574 4576 4552 4659 4695
= 4570 4628
refl 4568
law 4698
subst 4697 3221 4238 1332 4699
subst 4571 4572 4552 4696 4700
+ 2339 302
+ 4301 4702
= 1 4570
+ 4301 302
+ 4705 2339
+ 2356 369
+ 4707 1931
= 4708 1
+ 302 2339
+ 4301 4710
+ 369 1931
+ 2356 4712
+ 2356 1
= 4713 4714
+ 1 369
= 4601 4716
spec 15 302 1332
spec 4717 2339 4718
refl 4711
law 4720
subst 4715 4710 4702 4719 4721
+ 4707 1
+ 2356 4601
= 4723 4724
+ 1951 5
+ 4726 1
+ 1951 8
= 4727 4728
all 4729
spec 23 4301 1332
spec 4730 302 4731
spec 4725 2339 4732
subst 4709 4711 4703 4722 4733
+ 4705 4420
+ 4707 3687
= 4736 4723
refl 4735
law 4738
subst 4737 4420 2339 4624 4739
= 4569 1
+ 302 4301
spec 4717 4301 4718
= 4569 4601
spec 4622 5 4623
refl 3221
law 4746
subst 4744 916 4301 4745 4747
subst 4741 4742 4705 4743 4748
subst 4697 3221 4705 4749 4699
subst 4571 4735 4706 4740 4750
subst 4571 4706 4703 4734 4751
subst 4704 4568 4703 4752 4699
+ 4702 4301
+ 1931 369
+ 4755 2356
= 4756 1
+ 2339 4705
+ 1931 4714
+ 1931 1
+ 2356 4760
= 4759 4761
+ 1170 8
+ 1170 1
+ 5 4764
= 4763 4765
all 4766
spec 34 2339 1332
spec 4767 4301 4768
spec 4762 302 4769
+ 2339 4742
+ 369 2356
+ 1931 4772
= 4773 4760
refl 4771
law 4775
subst 4774 4742 4705 4743 4776
+ 4755 1
+ 1931 4601
= 4778 4779
+ 1170 5
+ 4781 1
= 4782 4763
all 4783
spec 23 2339 1332
spec 4784 302 4785
spec 4780 4301 4786
subst 4757 4771 4758 4777 4787
subst 4757 4758 4703 4770 4788
+ 4702 916
+ 4755 4560
= 4791 4778
refl 4790
law 4793
subst 4792 916 4301 4745 4794
+ 1 4560
= 4566 4796
= 4565 1
= 4565 4601
refl 4563
law 4800
subst 4799 4420 2339 4624 4801
subst 4798 4710 4702 4719 4802
refl 4564
law 4804
subst 4797 4563 4702 4803 4805
subst 4567 4790 4754 4795 4806
subst 4567 4754 4703 4789 4807
subst 4567 4703 4568 4753 4808
subst 4567 4568 4552 4701 4809
= 4561 4796
refl 4557
law 4812
subst 4811 4556 4563 1332 4813
subst 4562 4564 4552 4810 4814
+ 1933 369
+ 4301 4816
= 1 4561
+ 4816 4301
* 129 1012
+ 4820 915
+ 4821 2356
= 4822 1
+ 4301 369
+ 1933 4824
+ 4820 4714
+ 4820 1
+ 2356 4827
= 4826 4828
* 302 1048
+ 4830 8
+ 4830 1
+ 5 4832
= 4831 4833
all 4834
spec 34 1933 1332
spec 4835 4301 4836
spec 4829 369 4837
+ 369 4301
+ 1933 4839
+ 915 2356
+ 4820 4841
= 4842 4827
+ 915 1
+ 1 915
= 4844 4845
spec 15 369 1332
spec 4846 4301 4847
refl 4840
law 4849
subst 4843 4839 4824 4848 4850
+ 4821 1
+ 4820 4844
= 4852 4853
+ 4830 5
+ 4855 1
= 4856 4831
all 4857
spec 23 1933 1332
spec 4858 369 4859
spec 4854 4301 4860
subst 4823 4840 4825 4851 4861
subst 4823 4825 4817 4838 4862
+ 4816 916
+ 4821 4560
= 4865 4852
refl 4864
law 4867
subst 4866 916 4301 4745 4868
= 4559 1
+ 369 1933
spec 4846 1933 4847
= 4559 4844
spec 4622 114 4623
refl 4556
law 4875
subst 4873 4269 1933 4874 4876
subst 4870 4871 4816 4872 4877
subst 4811 4556 4816 4878 4813
subst 4562 4864 4819 4869 4879
subst 4562 4819 4817 4863 4880
subst 4818 4557 4817 4881 4813
+ 4301 1933
+ 369 4883
+ 2356 4820
+ 915 4885
= 4886 1
+ 4301 4871
+ 915 4820
+ 2356 4889
= 4890 4714
refl 4888
law 4892
subst 4891 4871 4816 4872 4893
+ 915 4714
+ 2356 4844
= 4895 4896
+ 1012 8
+ 1012 1
+ 5 4899
= 4898 4900
all 4901
spec 34 369 1332
spec 4902 4301 4903
spec 4897 1933 4904
subst 4887 4888 4817 4894 4905
= 4543 4844
= 4542 1
* 915 4612
* 1012 301
= 4910 1
+ 916 4269
+ 4560 4558
= 4913 1
+ 4301 4269
+ 2356 4558
= 4916 4714
refl 4915
law 4918
subst 4917 4269 1933 4874 4919
+ 1 4558
= 4913 4921
refl 4912
law 4923
subst 4922 916 4301 4745 4924
subst 4914 4915 4883 4920 4925
* 1012 25
+ 4560 1030
= 4927 4928
spec 4641 5 4642
spec 4929 114 4930
subst 4911 4912 4883 4926 4931
= 4542 1030
spec 1752 5 1753
refl 4549
law 4935
subst 4933 137 4612 4934 4936
subst 4908 4909 4883 4932 4937
refl 4550
law 4939
subst 4907 4549 4883 4938 4940
subst 4555 4884 4817 4906 4941
subst 4555 4817 4557 4882 4942
subst 4555 4557 4552 4815 4943
mp 4553 4554 4944
intro 4945
mp 4547 4548 4946
intro 4947
mp 4541 1332 4948
intro 4949
gen 4950
mp 4241 1332 4951
intro 4952
dne 4953
mp 4533 1332 4954
intro 4955
gen 4956
mp 4244 1332 4957
intro 4958
dne 4959
mp 4525 1332 4960
intro 4961
gen 4962
mp 319 1332 4963
intro 4964
dne 4965
mp 4518 1332 4966
intro 4967
gen 4968
mp 322 1332 4969
intro 4970
dne 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
gen 4977
mp 706 4511 4978
intro 4979
mp 668 1332 1332
intro 4981
intro 4982
mp 670 1332 4983
intro 4984
dne 4985
mp 567 1332 1332
intro 4987
intro 4988
mp 667 4986 4989
intro 4990
dne 4991
mp 567 1332 4992
mp 670 1332 4058
intro 4994
dne 4995
mp 658 1332 4996
imp 720 940
all 4998
imp 4999 86
imp 935 5000
imp 5001 86
imp 5002 86
imp 1011 5003
mp 5002 1332 1332
intro 5005
intro 5006
mp 5004 1332 5007
intro 5008
dne 5009
mp 4999 1332 1332
intro 5011
intro 5012
mp 5001 5010 5013
intro 5014
dne 5015
spec 4998 1 5016
mp 662 5017 1332
mp 658 5018 1332
intro 5019
intro 5020
gen 5021
mp 674 4997 5022
intro 5023
mp 677 4993 5024
intro 5025
intro 5026
gen 5027
gen 5028
gen 5029
mp 684 4980 5030
intro 5031
+ 17 51
+ 5033 1
+ 5 51
= 5034 5035
imp 5036 86
all 5037
imp 5038 86
+ 129 5
+ 5040 1
= 5041 18
imp 5042 86
all 5043
imp 5044 86
= 130 17
imp 5046 86
all 5047
imp 5048 86
imp 5045 5049
all 5050
spec 168 5 1332
spec 5051 1 5052
spec 166 51 5053
= 171 5035
imp 5055 86
all 5056
imp 5057 86
= 5034 170
imp 5059 86
all 5060
imp 5061 86
+ 114 51
+ 5063 1
= 5064 459
imp 5065 86
all 5066
imp 5067 86
= 5064 5
imp 5069 86
all 5070
imp 5071 86
imp 2979 5072
imp 5068 5073
+ 1 51
+ 129 51
+ 5076 1
= 5077 17
imp 5078 86
all 5079
imp 5080 86
= 5077 5
imp 5082 86
all 5083
imp 5084 86
imp 110 5085
imp 5081 5086
all 5087
spec 127 5035 1332
spec 5088 6 5089
spec 5074 5075 5090
= 5035 6
= 5033 1
imp 5093 5072
spec 112 5035 1332
spec 5094 6 5095
+ 51 5
= 1 170
= 170 1
spec 3478 51 3479
= 1 5033
+ 5 0
s 5102
+ 17 0
s 5104
= 5105 195
add0 5
law 5107
refl 5103
law 5109
subst 5106 5102 5 5108 5110
addS 5 0
law 5112
subst 5093 5103 6 5111 5113
refl 5035
law 5115
subst 5101 5035 6 5114 5116
subst 5099 5035 5097 5100 5117
refl 6
law 5119
subst 5098 6 5097 5118 5120
subst 5093 5097 6 5121 5100
mp 5092 5096 5122
mp 5062 5091 5123
= 7 5035
imp 5125 86
all 5126
imp 5127 86
= 460 170
imp 5129 86
all 5130
imp 5131 86
imp 188 2979
imp 5132 5133
= 438 17
imp 5135 86
all 5136
imp 5137 86
= 438 5
imp 5139 86
all 5140
imp 5141 86
imp 110 5142
imp 5138 5143
all 5144
spec 127 6 1332
spec 5145 195 5146
spec 5134 5075 5147
mp 175 5148 1332
= 195 5075
= 6 1
imp 5151 188
spec 112 195 1332
spec 5152 5075 5153
= 1 5035
spec 15 1 1332
spec 14 51 5156
refl 5075
law 5158
subst 5155 5075 423 5157 5159
= 5035 1
+ 1 0
s 5162
= 5103 195
add0 1
law 5165
refl 5163
law 5167
subst 5164 5162 1 5166 5168
addS 1 0
law 5170
subst 5161 5163 195 5169 5171
subst 5155 5075 195 5172 5159
subst 5151 5075 423 5157 5173
subst 5151 423 5075 5160 5174
mp 5150 5154 5175
mp 5128 5149 5176
mp 5058 5124 5177
mp 5039 5054 5178
intro 5179
gen 5180
gen 5181
mp 654 5032 5182
intro 5183
imp 623 86
all 5185
imp 5186 86
imp 3417 86
all 5188
imp 5189 86
spec 5188 1 1332
imp 507 3417
imp 479 3442
all 5193
imp 952 3458
all 5195
all 5196
spec 627 114 1332
spec 5197 17 5198
spec 5194 5 5199
spec 5192 1 5200
mp 542 5201 1332
mp 623 5191 5202
intro 5203
mp 5190 1332 5204
intro 5205
gen 5206
mp 602 1332 5207
intro 5208
dne 5209
mp 5187 1332 5210
intro 5211
gen 5212
mp 605 3829 5213
intro 5214
dne 5215
mp 649 1332 5216
intro 5217
= 5 5
imp 193 5219
+ 56 17
= 5221 17
imp 5222 86
all 5223
imp 5224 86
imp 5225 86
imp 188 5226
imp 5227 86
imp 427 5228
imp 5229 86
imp 5220 5230
imp 5231 86
spec 647 5 1332
intro 2658
mp 5220 1332 5234
mp 5229 5235 3895
intro 5236
mp 5232 5233 5237
intro 5238
mp 649 1332 5239
intro 5240
mp 194 5218 5241
intro 5242
dne 5243
gen 5244
gen 5245
mp 651 5184 5246
intro 5247
spec 2220 17 2221
= 423 170
imp 5250 86
all 5251
imp 5252 86
imp 188 427
imp 5253 5254
imp 110 427
imp 634 5256
all 5257
spec 127 51 1332
spec 5258 195 5259
spec 5255 17 5260
imp 104 581
spec 177 0 1332
spec 5262 1 5263
mp 104 5264 3823
mp 581 5261 5265
mp 541 1332 3013
intro 5267
dne 5268
mp 537 5266 5269
mp 498 5249 5270
refl 17
law 5272
subst 610 17 0 1332 5273
mp 2992 5271 5274
intro 5275
dne 5276
intro 5277
mp 611 1332 5278
mp 537 1332 5269
spec 614 5 1332
mp 541 1332 3536
intro 5282
dne 5283
mp 539 5281 5284
intro 5285
mp 616 5280 5286
intro 5287
intro 5288
mp 620 5279 5289
intro 5290
intro 5291
gen 5292
gen 5293
gen 5294
gen 5295
mp 628 5248 5296
intro 5297
spec 428 1 1332
mp 427 5299 1332
imp 523 86
all 5301
imp 5302 86
imp 3333 86
all 5304
imp 5305 86
subst 629 5 195 1332 2658
= 7 170
imp 5308 86
all 5309
imp 5310 86
* 170 1
+ 5312 5
= 5313 129
imp 5314 86
all 5315
imp 5316 86
imp 5317 86
imp 5311 5318
imp 5319 86
imp 5320 86
all 5321
spec 599 1 1332
spec 598 17 5323
* 459 5
+ 5325 1
= 5326 302
imp 5327 86
imp 2959 5328
imp 5329 86
imp 5330 86
all 5331
imp 5332 86
imp 5333 86
all 5334
imp 5335 86
= 7 439
imp 5337 86
all 5338
imp 5339 86
+ 444 1
= 5341 369
imp 5342 86
imp 5340 5343
imp 5344 86
imp 5345 86
all 5346
imp 5347 86
imp 5348 86
all 5349
imp 5350 86
spec 5349 1 1332
= 171 459
imp 5353 86
all 5354
imp 5355 86
imp 5356 5315
imp 5357 86
spec 5331 5 1332
mp 5356 1332 1332
mp 5314 5360 1332
intro 5361
mp 5358 5359 5362
intro 5363
mp 5333 5352 5364
intro 5365
mp 5351 1332 5366
intro 5367
gen 5368
mp 5316 1332 5369
intro 5370
dne 5371
intro 5372
mp 5317 1332 1332
intro 5374
intro 5375
mp 5319 1332 5376
intro 5377
dne 5378
mp 5317 5373 5379
intro 5380
mp 5311 1332 1332
intro 5382
intro 5383
mp 5319 1332 5384
intro 5385
dne 5386
mp 5311 5381 5387
intro 5388
mp 5320 5389 1332
mp 5336 1332 5390
intro 5391
gen 5392
mp 5322 5324 5393
intro 5394
dne 5395
subst 5306 195 5 5307 5396
mp 5303 1332 5397
intro 5398
gen 5399
mp 198 5300 5400
intro 5401
dne 5402
intro 5403
gen 5404
gen 5405
mp 609 5298 5406
intro 5407
= 588 170
imp 5409 86
all 5410
imp 5411 86
imp 5412 86
imp 586 5413
imp 5414 86
imp 5415 86
all 5416
imp 5417 86
imp 598 5418
all 5419
= 5313 0
imp 5421 86
all 5422
imp 5423 86
imp 5424 86
imp 5311 5425
imp 5426 86
imp 5427 86
all 5428
imp 5429 86
ind 598
+ 55 0
= 5432 0
imp 5433 86
all 5434
imp 5435 86
imp 5436 86
imp 581 5437
imp 5438 86
spec 5428 0 1332
spec 581 1 1332
mp 581 1332 5441
* 195 0
+ 5443 0
= 5444 0
spec 5434 0 1332
* 6 0
+ 5447 0
= 5448 1
mul0 195
law 5450
add0 5443
law 5452
subst 5449 5443 0 5451 5453
mp 5445 5446 5454
intro 5455
mp 5436 5442 5456
intro 5457
mp 5439 5440 5458
intro 5459
mp 5430 5431 5460
+ 447 5
= 5462 459
imp 5463 86
all 5464
imp 5465 86
imp 5466 86
imp 2959 5467
imp 5468 86
imp 5469 86
all 5470
imp 5471 86
mp 592 1332 1332
intro 5473
intro 5474
mp 594 1332 5475
intro 5476
dne 5477
* 439 1
+ 5479 5
= 5480 437
imp 5481 86
all 5482
imp 5483 86
imp 5484 86
imp 5340 5485
imp 5486 86
imp 5487 86
all 5488
imp 5489 86
= 6 459
imp 5491 86
s 170
+ 5493 1
= 5494 437
imp 5495 86
all 5496
imp 5497 86
+ 447 170
= 5499 459
imp 5500 86
all 5501
imp 5502 86
imp 5503 86
imp 5498 5504
imp 5505 86
spec 5488 6 1332
= 171 437
imp 5508 86
all 5509
imp 5510 86
imp 5099 86
s 459
+ 5513 1
= 5514 5
imp 5515 86
all 5516
imp 5517 86
imp 5512 5518
imp 2979 5519
spec 212 6 1332
spec 5520 459 5521
mp 5511 5522 1332
mp 5492 5523 1332
mp 5498 1332 5524
+ 587 6
= 5526 170
spec 5501 1 1332
+ 444 170
= 5529 1
s 588
+ 444 17
s 5532
= 5533 195
refl 5531
law 5535
subst 5534 588 17 1332 5536
addS 587 5
law 5538
subst 5530 5531 170 5537 5539
mp 5527 5528 5540
intro 5541
mp 5503 5525 5542
intro 5543
mp 5506 5507 5544
intro 5545
mp 5490 1332 5546
intro 5547
= 423 437
imp 5549 86
all 5550
imp 5551 86
+ 447 0
= 5553 459
imp 5554 86
all 5555
imp 5556 86
imp 5557 86
imp 5552 5558
imp 5559 86
spec 5488 0 1332
spec 581 114 1332
mp 5552 1332 5562
* 459 195
+ 5564 0
= 5565 170
spec 5555 195 1332
* 437 6
+ 5568 0
= 5569 1
+ 587 459
+ 444 437
= 5572 1
+ 61 1
+ 61 170
= 5574 5575
= 1 437
subst 5098 6 459 1332 5120
refl 459
law 5579
subst 5577 459 6 5578 5580
+ 55 6
refl 5582
law 5583
subst 5576 6 459 5581 5584
subst 5573 5526 170 5540 5585
mulS 459 1
law 5587
add0 5564
law 5589
subst 5570 5564 5571 5588 5590
subst 5570 5571 170 5586 5591
mp 5566 5567 5592
intro 5593
mp 5557 5563 5594
intro 5595
mp 5560 5561 5596
intro 5597
mp 5490 1332 5598
intro 5599
mp 5492 5548 5600
intro 5601
dne 5602
mp 5490 1332 5603
intro 5604
gen 5605
mp 591 5478 5606
intro 5607
dne 5608
intro 5609
mp 586 1332 1332
intro 5611
intro 5612
mp 594 1332 5613
intro 5614
dne 5615
mp 586 5610 5616
mp 5472 1332 5617
intro 5618
gen 5619
mp 597 1332 5620
intro 5621
dne 5622
intro 5623
gen 5624
mp 5420 5461 5625
gen 5626
mp 600 5408 5627
intro 5628
gen 5265
mp 582 5629 5630
intro 5631
mp 94 1332 2665
spec 89 1 1332
mp 89 1332 5634
intro 1332
intro 5636
gen 5637
mp 570 5635 5638
intro 5639
mp 573 5633 5640
intro 5641
gen 5642
mp 577 5632 5643
intro 5644
= 150 17
= 148 1
= 148 235
= 475 114
imp 5649 86
imp 474 5650
imp 5651 86
imp 5652 86
all 5653
imp 5654 86
imp 785 5655
imp 5656 86
imp 2253 5657
imp 5658 86
= 149 114
imp 5660 86
imp 474 5661
imp 5662 86
imp 5663 86
all 5664
imp 5665 86
imp 785 5666
imp 5667 86
imp 3393 5668
imp 5669 86
imp 2078 404
+ 1362 1
= 5672 129
imp 5673 86
imp 2083 5674
imp 5675 86
imp 5676 86
all 5677
imp 5678 86
imp 885 5679
imp 5680 86
imp 5671 5681
imp 5682 86
= 2272 129
imp 5684 86
imp 2083 5685
imp 5686 86
imp 5687 86
all 5688
imp 5689 86
imp 885 5690
imp 5691 86
imp 2271 5692
imp 5693 86
imp 5694 481
imp 5683 5695
imp 2601 493
+ 1616 1
= 5698 302
imp 5699 86
imp 3645 5700
imp 5701 86
imp 5702 86
all 5703
imp 5704 86
imp 913 5705
imp 5706 86
imp 5697 5707
imp 5708 86
imp 2601 193
= 3646 302
imp 5711 86
imp 3645 5712
imp 5713 86
imp 5714 86
all 5715
imp 5716 86
imp 913 5717
imp 5718 86
imp 5710 5719
imp 5720 86
imp 5721 106
imp 5709 5722
all 5723
= 503 369
imp 5725 86
imp 502 5726
imp 5727 86
imp 5728 86
all 5729
imp 5730 86
imp 498 5731
imp 5732 86
imp 494 5733
imp 5734 86
= 516 369
imp 5736 86
imp 502 5737
imp 5738 86
imp 5739 86
all 5740
imp 5741 86
imp 498 5742
imp 5743 86
imp 515 5744
imp 5745 86
imp 5746 106
imp 5735 5747
all 5748
all 5749
spec 532 17 1332
spec 5750 114 5751
spec 5724 5 5752
spec 5696 1 5753
mp 5670 5754 1332
+ 262 0
= 5756 17
imp 5757 86
imp 785 5758
imp 5759 86
= 2084 129
imp 5761 86
imp 2083 5762
imp 5763 86
imp 5764 86
all 5765
imp 5766 86
imp 885 5767
imp 5768 86
imp 2079 5769
imp 5770 86
imp 5652 5771
imp 5687 5709
all 5773
imp 3330 5735
all 5775
all 5776
spec 546 17 1332
spec 5777 114 5778
spec 5774 1 5779
spec 5772 0 5780
= 0 114
imp 5782 86
= 2 129
imp 5784 86
all 5785
imp 5786 86
spec 2999 114 3000
spec 104 114 1332
mp 5787 5788 5789
subst 193 0 114 1332 3005
mp 779 1332 5791
intro 5792
mp 5783 5790 5793
mp 785 1332 5794
+ 233 0
= 5796 1
subst 2610 262 1662 2402 2612
+ 1662 0
add0 1662
law 5800
= 5796 5162
refl 5756
law 5803
subst 5802 262 1662 2402 5804
subst 5797 5799 1662 5801 5805
subst 5797 1662 262 5798 5806
subst 5797 262 17 1332 5807
mp 5757 5795 5808
intro 5809
mp 5760 5781 5810
mp 5659 5755 5811
refl 150
law 5813
subst 5648 5 1 5812 5814
subst 5647 262 17 1332 5815
mp 5646 1332 5816
intro 5817
* 0 17
= 5819 1
= 3554 1
= 3554 61
refl 114
law 5823
subst 3287 114 0 1332 5824
refl 48
law 5826
subst 5822 0 114 5825 5827
subst 5821 262 17 1332 5828
= 1 3554
spec 49 1 1332
subst 5830 48 0 5831 5827
subst 5820 0 48 5832 3555
subst 5820 48 17 5829 5833
= 148 1638
subst 5835 114 0 1332 5814
subst 5647 3554 17 5834 5836
mp 5646 1332 5837
intro 5838
mp 2197 5818 5839
intro 5840
dne 5841
mp 5646 1332 5842
intro 5843
gen 5844
mp 265 1332 5845
intro 5846
dne 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
mp 563 5645 5853
intro 5854
mp 494 1332 5278
spec 508 1 1332
mp 542 5857 1332
intro 5858
intro 5859
mp 511 5856 5860
intro 5861
intro 5862
gen 5863
gen 5864
gen 5865
gen 5866
mp 547 5855 5867
intro 5868
mp 498 3582 3009
mp 3401 1332 1332
intro 5871
intro 5872
mp 3403 1332 5873
intro 5874
dne 5875
mp 785 5876 5794
= 114 17
imp 5878 189
= 5672 369
imp 5880 86
imp 2083 5881
imp 5882 86
= 129 114
imp 5884 482
imp 5885 86
imp 5883 5886
imp 3623 5887
spec 3657 17 3724
spec 5888 1 5889
mp 3614 5890 1332
mp 3397 5891 1332
mp 5878 1332 1332
intro 5893
intro 5894
mp 5879 5892 5895
intro 5896
dne 5897
intro 5898
mp 3394 1332 1332
intro 5900
intro 5901
mp 3396 1332 5902
intro 5903
dne 5904
mp 3394 5899 5905
intro 5906
mp 474 1332 1332
intro 5908
intro 5909
mp 3396 1332 5910
intro 5911
dne 5912
mp 474 5907 5913
intro 5914
mp 3397 5915 1332
mp 5878 1332 5916
intro 5917
gen 5918
mp 3399 5877 5919
intro 5920
dne 5921
intro 5922
mp 504 5923 3782
intro 5924
mp 502 5925 3790
intro 5926
mp 507 5927 1332
mp 37 1332 5928
intro 5929
gen 5930
mp 509 5870 5931
intro 5932
dne 5933
mp 106 1332 5934
intro 5935
mp 515 1332 1332
intro 5937
intro 5938
mp 526 1332 5939
intro 5940
dne 5941
mp 404 5942 1332
subst 2917 1 0 5943 3890
mp 494 1332 1332
intro 5945
intro 5946
mp 513 1332 5947
intro 5948
dne 5949
mp 404 5950 1332
subst 481 0 1 5944 5951
mp 106 1332 5952
intro 5953
mp 405 5936 5954
intro 5955
dne 5956
intro 5957
intro 5958
gen 5959
gen 5960
gen 5961
gen 5962
mp 533 5869 5963
intro 5964
= 302 195
imp 5966 86
all 5967
spec 428 129 1332
= 423 459
imp 5970 86
all 5971
imp 5972 86
imp 5142 427
imp 5552 5974
spec 5258 170 5259
spec 5975 129 5976
spec 5262 17 5263
mp 2997 5978 3002
mp 5973 5977 5979
intro 3737
intro 5981
mp 469 1332 5982
intro 5983
dne 5984
mp 464 5980 5985
mp 885 5969 5986
= 129 17
imp 480 86
imp 5988 5989
imp 5990 86
= 438 6
imp 5992 86
all 5993
imp 5994 86
* 195 129
+ 5996 114
= 5997 369
imp 5998 86
imp 5995 5999
imp 6000 86
* 195 17
+ 6002 5
= 6003 369
imp 6004 86
imp 175 6005
imp 6006 86
= 115 302
imp 6008 86
all 6009
imp 6010 86
= 1822 114
imp 6012 86
all 6013
imp 6014 86
= 4601 5
imp 6016 86
all 6017
imp 6018 86
= 8 369
imp 6020 86
all 6021
imp 6022 86
= 302 1
imp 6023 6024
imp 6019 6025
spec 216 129 1332
spec 6026 17 6027
* 6 114
+ 6029 17
= 6030 915
+ 55 129
= 6032 915
imp 6033 2942
imp 6031 6034
imp 5132 6035
= 438 459
imp 6037 86
all 6038
imp 6039 86
* 170 5
+ 6041 114
= 6042 1012
+ 5312 302
= 6044 1012
imp 6045 206
imp 6043 6046
imp 6040 6047
all 6048
+ 439 1
= 6050 437
imp 6051 86
all 6052
imp 6053 86
+ 5325 129
= 6055 1048
+ 587 17
= 6057 1048
imp 6058 206
imp 6056 6059
imp 6054 6060
all 6061
all 6062
= 445 1107
= 448 1107
imp 6065 206
imp 6064 6066
imp 443 6067
all 6068
all 6069
all 6070
= 445 1167
= 448 1167
imp 6073 206
imp 6072 6074
imp 443 6075
all 6076
all 6077
all 6078
all 6079
spec 457 369 1332
spec 6080 1 6081
spec 6071 5 6082
spec 6063 114 6083
spec 6049 17 6084
spec 6036 129 6085
mp 175 6086 1332
mp 6004 6087 1332
mp 5998 6088 1332
mp 6015 6028 6089
= 6050 170
imp 6091 86
all 6092
imp 6093 86
* 6 302
+ 6095 129
= 6096 915
+ 55 17
= 6098 915
imp 6099 6023
imp 6097 6100
imp 6094 6101
s 369
+ 6103 1
= 6104 459
imp 6105 86
all 6106
imp 6107 86
+ 6041 302
= 6109 1012
+ 5312 114
= 6111 1012
imp 6112 206
imp 6110 6113
imp 6108 6114
all 6115
s 915
+ 6117 1
= 6118 437
imp 6119 86
all 6120
imp 6121 86
+ 5325 369
= 6123 1048
imp 6124 6059
imp 6122 6125
all 6126
all 6127
spec 6071 114 6082
spec 6128 5 6129
spec 6116 129 6130
spec 6102 17 6131
mp 5995 6132 1332
mp 5998 6133 1332
mp 6004 6134 1332
mp 6011 6090 6135
mp 5988 1332 6136
+ 5996 5
= 5997 6138
= 1751 42
imp 6140 5988
= 1823 13
imp 6142 3651
all 6143
spec 46 114 1332
spec 6144 5 6145
spec 6141 5996 6146
= 6096 1
= 915 1
= 6030 6098
subst 2224 129 17 6136 2239
refl 6003
law 6152
subst 6150 17 129 6151 6153
= 1 6030
subst 6155 6003 369 1332 6153
subst 6149 6003 6138 6154 6156
subst 6148 369 6138 6157 1332
mp 6139 6147 6158
mp 480 6137 6159
intro 6160
intro 6161
mp 6004 1332 1332
intro 6163
intro 6164
mp 6006 1332 6165
intro 6166
dne 6167
mp 6004 6162 6168
intro 6169
mp 175 1332 1332
intro 6171
intro 6172
mp 6006 1332 6173
intro 6174
dne 6175
mp 175 6170 6176
intro 6177
+ 1662 17
= 6179 915
imp 6180 86
imp 2979 6181
imp 6182 86
subst 6183 302 195 1332 1332
mp 6007 6178 6184
intro 6185
mp 5998 1332 1332
intro 6187
intro 6188
mp 6000 1332 6189
intro 6190
dne 6191
mp 5998 6186 6192
intro 6193
mp 5995 1332 1332
intro 6195
intro 6196
mp 6000 1332 6197
intro 6198
dne 6199
mp 5995 6194 6200
intro 6201
= 6050 5
imp 6203 86
all 6204
imp 6205 86
+ 1348 129
= 6207 915
imp 6208 86
imp 6206 6209
imp 6210 86
subst 6211 302 195 1332 1332
mp 6001 6202 6212
mp 5991 1332 6213
intro 6214
gen 6215
mp 5968 5987 6216
intro 6217
dne 6218
intro 6219
intro 6220
gen 6221
gen 6222
gen 6223
gen 6224
gen 6225
gen 6226
mp 492 5965 6227
intro 6228
* 439 17
+ 6230 129
s 6231
+ 6232 1
= 6233 6231
imp 6234 86
all 6235
imp 6236 86
spec 183 445 1332
* 439 5
+ 6239 114
+ 6240 1
= 6241 6231
imp 6242 86
all 6243
imp 6244 86
= 6233 6240
imp 6246 86
all 6247
imp 6248 86
* 6103 114
+ 6250 302
s 6251
+ 6252 1
* 6103 17
+ 6254 129
= 6253 6255
imp 6256 86
all 6257
imp 6258 86
+ 6255 1
= 6260 5
imp 6261 86
all 6262
imp 6263 86
= 6253 5
imp 6265 86
all 6266
imp 6267 86
imp 6264 6268
imp 6259 6269
* 6117 129
+ 6271 369
s 6272
+ 6273 1
= 6274 17
imp 6275 86
all 6276
imp 6277 86
= 6274 5
imp 6279 86
all 6280
imp 6281 86
imp 110 6282
imp 6278 6283
all 6284
s 445
spec 127 6286 1332
spec 6285 448 6287
spec 6270 445 6288
+ 6230 439
+ 6290 1
= 6291 6240
imp 6292 86
all 6293
imp 6294 86
= 6233 6290
imp 6296 86
all 6297
imp 6298 86
+ 6250 6103
= 6253 6300
imp 6301 86
all 6302
imp 6303 86
+ 6300 1
= 6305 5
imp 6306 86
all 6307
imp 6308 86
imp 6309 6268
imp 6304 6310
spec 6285 5572 6287
spec 6311 448 6312
+ 6230 437
+ 6314 1
= 6315 6290
imp 6316 86
all 6317
imp 6318 86
= 6233 6314
imp 6320 86
all 6321
imp 6322 86
+ 6250 439
= 6253 6324
imp 6325 86
all 6326
imp 6327 86
+ 6324 1
= 6329 5
imp 6330 86
all 6331
imp 6332 86
imp 6333 6268
imp 6328 6334
+ 444 459
spec 6285 6336 6287
spec 6335 5572 6337
= 6286 6336
= 6232 1
imp 6340 6268
spec 112 6286 1332
spec 6341 6336 6342
= 1 6314
addS 444 114
law 6345
refl 6336
law 6347
subst 6344 6336 6286 6346 6348
mp 6339 6343 6349
mp 6323 6338 6350
+ 6230 1
= 6352 6230
imp 6353 86
all 6354
imp 6355 86
+ 6250 1
= 6357 6250
imp 6358 86
all 6359
imp 6360 86
+ 6250 5
= 6329 6362
imp 6363 86
all 6364
imp 6365 86
imp 6206 6366
imp 6361 6367
+ 6271 1
= 6369 6271
imp 6370 86
all 6371
imp 6372 86
+ 6271 17
+ 6374 1
+ 6271 5
= 6375 6376
imp 6377 86
all 6378
imp 6379 86
imp 110 6380
imp 6373 6381
all 6382
s 1012
* 6384 302
+ 6385 1
= 6386 114
imp 6387 86
all 6388
imp 6389 86
+ 6385 17
+ 6391 1
= 6392 137
imp 6393 86
all 6394
imp 6395 86
imp 110 6396
imp 6390 6397
all 6398
all 6399
spec 146 444 1332
spec 6400 444 6401
spec 6383 459 6402
spec 6368 437 6403
spec 99 444 1332
mp 6356 6404 6405
mp 443 6406 1332
mp 6319 6351 6407
mp 6299 6313 6408
+ 6239 1
= 6410 6240
imp 6411 86
all 6412
imp 6413 86
= 6291 6239
imp 6415 86
all 6416
imp 6417 86
= 6305 6254
imp 6419 86
all 6420
imp 6421 86
+ 6254 1
= 6423 5
imp 6424 86
all 6425
imp 6426 86
imp 6427 6309
imp 6422 6428
+ 6271 6117
+ 6430 1
= 6431 17
imp 6432 86
all 6433
imp 6434 86
= 6431 5
imp 6436 86
all 6437
imp 6438 86
imp 110 6439
imp 6435 6440
all 6441
spec 127 5572 1332
spec 6442 447 6443
spec 6429 448 6444
* 439 170
+ 6446 1
= 6447 6239
imp 6448 86
all 6449
imp 6450 86
= 6291 6446
imp 6452 86
all 6453
imp 6454 86
* 6103 459
= 6305 6456
imp 6457 86
all 6458
imp 6459 86
+ 6456 1
= 6461 5
imp 6462 86
all 6463
imp 6464 86
imp 6465 6309
imp 6460 6466
spec 6442 5568 6443
spec 6467 447 6468
= 5572 5568
= 6290 1
imp 6471 6309
spec 112 5572 1332
spec 6472 5568 6473
= 1 6446
mulS 437 5
law 6476
refl 5568
law 6478
subst 6475 5568 5572 6477 6479
mp 6470 6474 6480
mp 6455 6469 6481
= 6050 439
imp 6483 86
all 6484
imp 6485 86
= 6104 6103
imp 6487 86
all 6488
imp 6489 86
* 6103 5
= 6461 6491
imp 6492 86
all 6493
imp 6494 86
imp 2979 6495
imp 6490 6496
= 6118 6117
imp 6498 86
all 6499
imp 6500 86
* 6117 17
+ 6502 1
* 6117 5
= 6503 6504
imp 6505 86
all 6506
imp 6507 86
imp 110 6508
imp 6501 6509
all 6510
+ 6384 1
= 6512 114
imp 6513 86
all 6514
imp 6515 86
* 6384 17
+ 6517 1
= 6518 150
imp 6519 86
all 6520
imp 6521 86
imp 110 6522
imp 6516 6523
all 6524
all 6525
spec 159 437 1332
spec 6526 437 6527
spec 6511 6 6528
spec 6497 1 6529
spec 99 437 1332
mp 6486 6530 6531
mp 188 6532 1332
mp 6451 6482 6533
mp 6418 6445 6534
= 448 448
spec 6412 17 1332
refl 448
law 6538
mp 6536 6537 6539
intro 6540
mp 6414 6535 6541
mp 6295 6409 6542
mp 6249 6289 6543
= 448 445
= 6240 1
imp 6546 6264
spec 112 448 1332
spec 6547 445 6548
= 1 6231
refl 445
law 6551
subst 6550 445 302 1332 6552
subst 6546 302 445 6553 1332
mp 6545 6549 6554
mp 6245 6544 6555
mp 6237 6238 6556
intro 6557
imp 206 86
spec 435 1 1332
spec 434 5 6560
mp 6559 6561 1332
mp 188 6558 6562
intro 6563
dne 6564
intro 6565
intro 6566
intro 6567
gen 6568
gen 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 458 6229 6574
intro 6575
imp 2917 86
spec 212 1 1332
spec 211 5 6578
imp 123 86
= 8 114
imp 6581 86
all 6582
imp 6583 86
imp 6580 6584
spec 208 5 1332
spec 6585 1 6586
mp 202 6587 1332
mp 206 6579 6588
imp 481 123
spec 112 5 1332
spec 6590 1 6591
subst 2917 1 5 1332 3890
mp 106 6592 6593
mp 110 1332 6594
intro 6595
mp 6577 6589 6596
intro 6597
gen 6598
gen 6599
mp 436 6576 6600
intro 6601
spec 200 1 1332
mp 194 6603 3893
intro 6604
gen 6605
mp 429 6602 6606
intro 6607
subst 5830 48 5 1332 5827
subst 481 48 0 5831 6609
mp 493 1332 6610
intro 6611
gen 6612
mp 419 1332 6613
intro 6614
dne 6615
intro 6616
gen 6617
mp 422 6608 6618
intro 6619
spec 264 1 1332
= 129 195
imp 6622 86
all 6623
spec 200 114 1332
mp 2197 6625 1332
* 150 195
= 6627 222
* 148 195
* 114 195
= 6629 6630
= 148 114
imp 6631 6632
* 1362 195
= 6634 223
= 1362 5
imp 6635 6636
all 6637
spec 231 150 1332
spec 6638 17 6639
spec 6633 1 6640
* 148 1
= 6642 262
* 148 302
= 6644 1
* 3597 17
= 6646 1
spec 1349 17 1350
subst 6647 148 864 6648 1332
* 5 372
= 1 6646
* 918 17
= 6652 1
* 129 859
= 6654 1
* 1640 129
* 864 1
* 17 235
= 6657 6658
spec 1791 114 1792
spec 6659 129 6660
= 6644 1348
spec 2395 5 2401
refl 2742
law 6664
subst 6662 150 1640 6663 6665
= 1 6644
* 129 67
= 6642 6668
spec 2723 5 2724
spec 6669 129 6670
subst 6667 2742 2737 6671 6665
subst 6655 2742 6656 6666 6672
subst 6655 6656 6650 6661 6673
* 129 1643
= 6675 235
spec 1349 5 1350
refl 2752
law 6678
subst 6676 233 2303 6677 6679
* 918 1
* 129 306
= 6681 6682
spec 2723 129 2724
spec 6683 5 6684
subst 6653 2752 2737 6680 6685
subst 6653 2737 6650 6674 6686
= 6646 1638
refl 2687
law 6689
subst 6688 465 372 1351 6690
subst 6647 2734 6650 6687 6691
subst 6651 2687 6650 6692 6690
subst 6645 6656 6650 6661 6666
subst 6645 6650 2687 6693 6694
subst 6645 2687 864 6649 6695
subst 6643 129 195 1332 6696
mp 6628 6641 6697
mp 5646 1332 6698
intro 6699
gen 6700
mp 6624 6626 6701
intro 6702
dne 6703
mp 294 6621 6704
intro 6705
mp 266 1332 6706
intro 6707
gen 6708
mp 410 1332 6709
intro 6710
dne 6711
intro 6712
intro 6713
gen 6714
gen 6715
gen 6716
mp 416 6620 6717
intro 6718
imp 134 86
= 115 129
imp 6721 86
all 6722
= 1822 5
imp 6724 86
all 6725
imp 6726 86
imp 6727 86
= 8 302
imp 6729 86
all 6730
imp 6731 86
imp 6728 6732
spec 208 114 1332
spec 6733 17 6734
mp 6720 6735 1332
= 3944 3300
imp 6737 86
all 6738
imp 6739 86
imp 6740 86
all 6741
imp 6742 86
imp 6743 297
imp 297 6743
imp 6745 86
imp 6744 6746
= 130 302
+ 369 233
+ 915 235
= 6749 6750
imp 6751 86
all 6752
imp 6753 86
imp 6754 86
all 6755
imp 6756 86
imp 6757 274
imp 274 6757
imp 6759 86
imp 6758 6760
imp 6761 86
imp 6748 6762
+ 915 303
= 6764 316
imp 6765 86
all 6766
imp 6767 86
imp 6768 86
all 6769
imp 6770 86
imp 6771 357
imp 357 6771
imp 6773 86
imp 6772 6774
imp 6775 86
imp 6724 6776
all 6777
imp 4237 2519
imp 2519 4237
imp 6780 86
imp 6779 6781
imp 6782 86
imp 107 6783
all 6784
all 6785
spec 366 5 1332
spec 6786 114 6787
spec 6778 129 6788
spec 6763 1 6789
mp 6721 6790 1332
mp 6745 1332 1332
intro 6792
intro 6793
mp 6747 6791 6794
intro 6795
dne 6796
imp 1911 274
spec 6798 1 1332
+ 918 916
+ 914 919
= 6800 6801
imp 6802 86
all 6803
imp 6804 86
imp 6805 86
all 6806
imp 6807 86
imp 6808 385
imp 385 6808
imp 6810 86
imp 6809 6811
+ 869 67
= 6813 864
= 1631 368
+ 1029 1027
+ 1026 1030
= 6816 6817
imp 6818 86
all 6819
imp 6820 86
imp 6821 86
all 6822
imp 6823 86
= 919 5
imp 6825 86
all 6826
imp 6827 86
imp 6824 6828
imp 6828 6824
imp 6830 86
imp 6829 6831
imp 6832 86
imp 6815 6833
+ 918 1
= 6835 5
+ 1051 1049
+ 114 1052
= 6837 6838
imp 6839 86
all 6840
imp 6841 86
imp 6842 86
all 6843
imp 6844 86
= 1030 5
imp 6846 86
all 6847
imp 6848 86
imp 6845 6849
imp 6849 6845
imp 6851 86
imp 6850 6852
imp 6853 86
imp 6836 6854
all 6855
+ 129 1108
= 6857 1417
imp 6858 86
all 6859
imp 6860 86
imp 6861 86
all 6862
imp 6863 86
= 1052 5
imp 6865 86
all 6866
imp 6867 86
imp 6864 6868
imp 6868 6864
imp 6870 86
imp 6869 6871
imp 6872 86
imp 107 6873
all 6874
all 6875
spec 366 302 1332
spec 6876 869 6877
spec 6856 864 6878
spec 6834 67 6879
+ 372 150
= 6881 1
* 17 115
* 114 5040
= 6884 262
refl 6883
law 6886
subst 6885 115 129 1332 6887
+ 1638 869
= 1 6884
= 6884 1
* 17 4647
+ 5 129
* 114 6893
= 6894 1
+ 67 869
+ 150 372
= 6897 1632
refl 6896
law 6899
subst 6898 67 1638 1686 6900
* 114 8
+ 150 262
= 6902 6903
spec 1743 1 1744
spec 6904 114 6905
subst 6895 6896 6889 6901 6906
spec 1752 1 1753
subst 6885 115 4647 6908 6887
subst 6891 6892 6889 6907 6909
subst 6890 6883 6889 6910 6887
+ 869 1638
spec 1633 1638 1634
= 6881 1631
refl 6813
law 6915
subst 6914 67 1638 1686 6916
subst 6882 6912 6889 6913 6917
subst 6882 6889 6883 6911 6918
subst 6882 6883 864 6888 6919
mp 6814 6880 6920
mp 6809 1332 1332
intro 6922
intro 6923
mp 6812 6921 6924
intro 6925
dne 6926
= 1028 4152
imp 6928 86
all 6929
imp 6930 86
imp 6931 86
all 6932
imp 6933 86
= 4193 6817
imp 6935 86
all 6936
imp 6937 86
imp 6938 86
all 6939
imp 6940 86
imp 6934 6941
+ 114 1049
= 6943 1340
imp 6944 86
all 6945
imp 6946 86
imp 6947 86
all 6948
imp 6949 86
= 1352 6838
imp 6951 86
all 6952
imp 6953 86
imp 6954 86
all 6955
imp 6956 86
imp 6950 6957
all 6958
spec 255 302 1332
spec 6959 864 6960
spec 6942 869 6961
mp 927 6962 1332
mp 6808 6927 6963
mp 385 6799 6964
mp 297 6797 6965
mp 6743 1332 6966
intro 6967
gen 6968
mp 6723 6736 6969
intro 6970
dne 6971
mp 4140 4141 6972
mp 396 1332 6973
intro 6974
imp 4103 297
imp 297 4103
imp 6977 86
imp 6976 6978
= 1822 129
+ 369 235
= 4113 6981
imp 6982 86
all 6983
imp 6984 86
imp 6985 86
all 6986
imp 6987 86
imp 6988 274
imp 274 6988
imp 6990 86
imp 6989 6991
imp 6992 86
imp 6980 6993
+ 1012 303
= 6995 316
imp 6996 86
all 6997
imp 6998 86
imp 6999 86
all 7000
imp 7001 86
imp 7002 357
imp 357 7002
imp 7004 86
imp 7003 7005
imp 7006 86
imp 6016 7007
all 7008
spec 6786 129 6787
spec 7009 114 7010
spec 6994 1 7011
mp 131 7012 1332
mp 6977 1332 1332
intro 7014
intro 7015
mp 6979 7013 7016
intro 7017
dne 7018
imp 927 385
imp 385 927
imp 7021 86
imp 7020 7022
+ 864 67
= 7024 869
= 1837 372
imp 1038 6828
imp 6828 1038
imp 7028 86
imp 7027 7029
imp 7030 86
imp 7026 7031
+ 914 1
= 7033 5
= 1050 6838
imp 7035 86
all 7036
imp 7037 86
imp 7038 86
all 7039
imp 7040 86
imp 7041 6849
imp 6849 7041
imp 7043 86
imp 7042 7044
imp 7045 86
imp 7034 7046
all 7047
spec 6876 864 6877
spec 7048 869 7049
spec 7032 67 7050
+ 368 150
= 7052 1
* 17 130
+ 302 5
* 114 7055
= 7056 262
refl 7054
law 7058
subst 7057 130 114 1332 7059
+ 1638 864
= 1 7056
= 7056 1
* 17 1751
+ 5 302
* 114 7065
= 7066 1
+ 67 864
+ 150 368
= 7069 1783
refl 7068
law 7071
subst 7070 67 1638 1686 7072
spec 6904 129 6905
subst 7067 7068 7061 7073 7074
spec 1824 1 1825
subst 7057 130 1751 7076 7059
subst 7063 7064 7061 7075 7077
subst 7062 7054 7061 7078 7059
+ 864 1638
spec 1838 1638 1839
= 7052 1837
refl 7024
law 7083
subst 7082 67 1638 1686 7084
subst 7053 7080 7061 7081 7085
subst 7053 7061 7054 7079 7086
subst 7053 7054 869 7060 7087
mp 7025 7051 7088
mp 7020 1332 1332
intro 7090
intro 7091
mp 7023 7089 7092
intro 7093
dne 7094
mp 927 7095 1332
mp 385 6799 7096
mp 297 7019 7097
mp 4103 1332 7098
intro 7099
gen 7100
mp 133 1332 7101
intro 7102
dne 7103
mp 396 1332 7104
intro 7105
mp 6720 6975 7106
intro 7107
dne 7108
intro 7109
intro 7110
gen 7111
gen 7112
gen 7113
gen 7114
gen 7115
mp 403 6719 7116
intro 7117
+ 135 306
= 315 7119
imp 7120 86
all 7121
imp 7122 86
imp 7123 86
all 7124
imp 7125 86
imp 7126 357
imp 357 7126
imp 7128 86
imp 7127 7129
+ 302 17
+ 7131 373
= 4007 7132
imp 7133 86
all 7134
imp 7135 86
imp 7136 86
all 7137
imp 7138 86
imp 7139 2519
imp 2519 7139
imp 7141 86
imp 7140 7142
imp 7143 86
+ 337 919
= 4022 7145
imp 7146 86
all 7147
imp 7148 86
imp 7149 86
all 7150
imp 7151 86
imp 7152 2298
imp 2298 7152
imp 7154 86
imp 7153 7155
imp 7156 86
all 7157
spec 352 114 1332
spec 7158 17 7159
spec 7144 1 7160
mp 7127 1332 1332
intro 7162
intro 7163
mp 7130 7161 7164
intro 7165
dne 7166
= 1 137
refl 25
law 7169
subst 7168 25 5 1332 7170
subst 4015 5 25 7171 1332
mp 7126 7167 7172
intro 7173
mp 358 1332 7174
mp 7128 1332 1332
intro 7176
intro 7177
mp 7130 7161 7178
intro 7179
dne 7180
mp 357 7181 1332
subst 4015 25 5 1332 7182
intro 7183
mp 359 7175 7184
intro 7185
intro 7186
gen 7187
gen 7188
gen 7189
gen 7190
mp 367 7118 7191
intro 7192
+ 0 235
= 244 7194
imp 7195 86
all 7196
imp 7197 86
imp 7198 86
all 7199
imp 7200 86
+ 17 303
+ 0 306
= 7202 7203
imp 7204 86
all 7205
imp 7206 86
imp 7207 86
all 7208
imp 7209 86
imp 7210 357
spec 299 17 1332
spec 7211 1 7212
+ 337 233
+ 3364 235
= 7214 7215
imp 7216 86
all 7217
imp 7218 86
imp 7219 86
all 7220
imp 7221 86
+ 305 303
+ 5104 306
= 7223 7224
imp 7225 86
all 7226
imp 7227 86
imp 7228 86
all 7229
imp 7230 86
= 685 7203
imp 7232 86
all 7233
imp 7234 86
imp 7235 86
all 7236
imp 7237 86
imp 7231 7238
+ 301 370
+ 305 373
= 7240 7241
imp 7242 86
all 7243
imp 7244 86
imp 7245 86
all 7246
imp 7247 86
imp 7248 4237
all 7249
+ 301 916
+ 305 919
= 7251 7252
imp 7253 86
all 7254
imp 7255 86
imp 7256 86
all 7257
imp 7258 86
+ 129 916
= 7260 3222
imp 7261 86
all 7262
imp 7263 86
imp 7264 86
all 7265
imp 7266 86
imp 7259 7267
all 7268
all 7269
spec 327 17 1332
spec 7270 1 7271
spec 7250 0 7272
spec 7239 5 7273
+ 129 114
+ 7275 303
= 7276 686
imp 7277 86
all 7278
imp 7279 86
imp 7280 86
all 7281
imp 7282 86
= 1 5104
refl 5102
law 7285
subst 7284 5102 5 5108 7286
= 7202 3203
imp 7288 86
all 7289
imp 7290 86
imp 7291 86
all 7292
imp 7293 86
refl 8
law 7295
imp 700 7294
+ 114 370
= 7298 4008
imp 7299 86
all 7300
imp 7301 86
imp 7302 86
all 7303
imp 7304 86
= 3278 4230
imp 7306 86
all 7307
imp 7308 86
imp 7309 86
all 7310
imp 7311 86
imp 7305 7312
all 7313
spec 255 17 1332
spec 7314 5 7315
spec 7297 8 7316
mp 345 7317 1332
subst 7294 8 8 7296 7318
subst 7283 5 5102 7287 7319
mp 7222 7274 7320
mp 7201 7213 7321
intro 7322
mp 346 1332 7323
= 7214 245
imp 7325 86
all 7326
imp 7327 86
imp 7328 86
all 7329
imp 7330 86
+ 7275 306
= 7202 7332
imp 7333 86
all 7334
imp 7335 86
imp 7336 86
all 7337
imp 7338 86
imp 7283 7339
spec 7314 8 7315
spec 7340 5 7341
+ 129 0
+ 7343 306
= 7202 7344
imp 7345 86
all 7346
imp 7347 86
imp 7348 86
all 7349
imp 7350 86
imp 7238 7231
imp 4237 7248
all 7353
imp 7267 7259
all 7355
all 7356
spec 332 17 1332
spec 7357 1 7358
spec 7354 0 7359
spec 7352 5 7360
imp 357 7210
spec 335 17 1332
spec 7362 1 7363
mp 274 7364 1332
mp 7201 7361 7365
subst 7351 8 8 7296 7366
subst 7283 5102 5 5108 7367
mp 7331 7342 7368
intro 7369
mp 347 7324 7370
intro 7371
gen 7372
gen 7373
gen 7374
mp 353 7193 7375
intro 7376
= 234 7194
imp 7378 86
all 7379
imp 7380 86
imp 7381 86
all 7382
imp 7383 86
+ 17 3360
= 7385 286
imp 7386 86
all 7387
imp 7388 86
spec 7382 0 1332
+ 5 3353
= 7391 3910
spec 7387 1 1332
= 7385 1
= 150 1
+ 0 150
= 1 7396
= 7396 1
+ 0 1638
spec 3 1638 1332
= 7396 2
refl 3910
law 7402
subst 7401 67 1638 1686 7403
subst 7398 7399 1638 7400 7404
subst 7397 3910 1638 7405 7403
subst 7395 1638 3910 7406 1686
subst 2299 67 5 1332 2301
subst 481 67 3910 7407 7408
= 7385 25
refl 7391
law 7411
subst 7410 3353 0 3369 7412
subst 7394 5102 5 5108 7413
subst 7394 5 3910 7409 7414
mp 7392 7393 7415
intro 7416
mp 7389 7390 7417
intro 7418
mp 7384 1332 7419
intro 7420
gen 7421
mp 296 1332 7422
intro 7423
dne 7424
intro 7425
gen 7426
gen 7427
mp 336 7377 7428
intro 7429
+ 114 302
+ 7431 370
+ 114 129
+ 7433 373
= 7432 7434
imp 7435 86
all 7436
imp 7437 86
imp 7438 86
all 7439
imp 7440 86
+ 129 369
+ 7442 916
+ 129 302
+ 7444 919
= 7443 7445
imp 7446 86
all 7447
imp 7448 86
imp 7449 86
all 7450
imp 7451 86
+ 7431 1616
= 7453 7434
imp 7454 86
all 7455
imp 7456 86
spec 7450 5 1332
spec 7455 1 1332
= 7453 1
+ 17 315
+ 114 1617
= 7462 1
+ 17 316
+ 114 1621
= 7465 1
+ 1348 305
+ 7433 370
= 1 7468
= 7468 1
+ 305 1348
+ 7433 1653
= 7472 1
+ 17 1696
+ 114 1736
+ 1653 115
= 7475 7476
+ 129 8
+ 5 130
= 7478 7479
all 7480
spec 34 17 1332
spec 7481 1348 7482
spec 7477 114 7483
+ 17 1750
+ 129 1653
+ 114 7486
= 7487 115
refl 7485
law 7489
subst 7488 1750 1696 1754 7490
+ 7433 1
+ 114 130
= 7492 7493
= 5041 7478
all 7495
spec 23 17 1332
spec 7496 114 7497
spec 7494 1348 7498
subst 7473 7485 7474 7491 7499
subst 7473 7474 7467 7484 7500
= 7468 7492
refl 307
law 7503
subst 7502 306 1348 1664 7504
subst 7470 7471 7467 7501 7505
subst 7469 307 7467 7506 7504
= 7465 115
refl 7464
law 7509
subst 7508 316 1696 1759 7510
subst 7466 7474 7467 7484 7511
subst 7466 7467 307 7507 7512
= 7462 115
refl 7461
law 7515
subst 7514 315 316 1332 7516
subst 7463 7464 307 7513 7517
+ 1773 301
= 1 7462
+ 17 1774
+ 114 1813
+ 1497 115
= 7522 7523
spec 7481 1773 7482
spec 7524 129 7525
subst 7514 315 1774 1832 7516
subst 7463 7521 7519 7526 7527
subst 7520 7461 7519 7528 7516
+ 301 1773
+ 7431 1497
= 7531 1
+ 17 1821
+ 302 1497
+ 114 7534
= 7535 115
refl 7533
law 7537
subst 7536 1821 1774 1826 7538
+ 7431 1
+ 114 1822
= 7540 7541
spec 7496 129 7497
spec 7542 1773 7543
subst 7532 7533 7521 7539 7544
subst 7532 7521 7519 7526 7545
= 7453 7540
refl 304
law 7548
subst 7547 303 1773 1828 7549
subst 7460 7530 7519 7546 7550
subst 7460 7519 7461 7529 7551
subst 7460 7461 307 7518 7552
mp 308 7459 7553
intro 7554
mp 7457 7458 7555
intro 7556
mp 7452 1332 7557
intro 7558
gen 7559
mp 319 1332 7560
intro 7561
dne 7562
mp 7441 1332 7563
intro 7564
gen 7565
mp 322 1332 7566
intro 7567
dne 7568
intro 7569
gen 7570
gen 7571
gen 7572
gen 7573
mp 333 7430 7574
intro 7575
+ 302 919
= 4175 7577
imp 7578 86
all 7579
imp 7580 86
imp 7581 86
all 7582
imp 7583 86
= 1617 4167
imp 7585 86
all 7586
imp 7587 86
spec 7582 5 1332
spec 7586 1 1332
= 7461 7464
+ 1 1617
+ 1 1621
= 7592 7593
= 1617 1621
imp 7594 7595
+ 1 4556
= 7597 13
= 4556 5
imp 7598 7599
all 7600
spec 46 315 1332
spec 7601 316 7602
spec 7596 17 7603
= 1 7465
subst 7605 7464 7467 7512 7510
subst 7470 7467 7464 7606 7506
subst 7460 307 7464 7607 1332
= 1 7453
subst 7609 304 7519 7551 7549
subst 7463 7519 304 7610 7528
subst 7463 304 7464 7608 7611
mp 7591 7604 7612
mp 317 7590 7613
intro 7614
mp 7588 7589 7615
intro 7616
mp 7584 1332 7617
intro 7618
gen 7619
mp 310 1332 7620
intro 7621
dne 7622
mp 4174 1332 7623
intro 7624
gen 7625
mp 313 1332 7626
intro 7627
dne 7628
intro 7629
gen 7630
gen 7631
gen 7632
gen 7633
mp 328 7576 7634
intro 7635
+ 114 148
= 235 7637
imp 7638 86
all 7639
imp 7640 86
= 235 148
imp 7642 86
all 7643
imp 7644 86
= 306 5040
imp 7646 86
all 7647
imp 7648 86
= 306 129
imp 7650 86
all 7651
imp 7652 86
imp 7649 7653
imp 2519 7654
= 373 18
imp 7656 86
all 7657
imp 7658 86
= 373 17
imp 7660 86
all 7661
imp 7662 86
imp 7659 7663
imp 2298 7664
all 7665
spec 283 114 1332
spec 7666 17 7667
spec 7655 150 7668
= 150 150
spec 7643 5 1332
mp 7670 7671 5814
intro 7672
mp 7645 7669 7673
= 262 285
spec 7639 1 1332
= 233 1
= 1 7637
refl 285
law 7679
subst 7678 285 286 1332 7680
+ 0 233
= 1 7682
= 7682 1
+ 0 1662
spec 3 1662 1332
= 7682 2
refl 286
law 7688
subst 7687 262 1662 2402 7689
subst 7684 7685 1662 7686 7690
subst 7683 286 1662 7691 7689
subst 7677 1662 286 7692 2402
subst 7677 286 285 7681 7693
mp 7675 7676 7694
intro 7695
mp 7641 7674 7696
mp 710 1332 7697
intro 7698
gen 7699
mp 289 1332 7700
intro 7701
dne 7702
mp 266 1332 7703
intro 7704
gen 7705
mp 292 1332 7706
intro 7707
dne 7708
intro 7709
gen 7710
gen 7711
mp 300 7636 7712
intro 7713
+ 5 17
= 262 7715
imp 7716 86
all 7717
imp 7718 86
= 235 18
imp 7720 86
all 7721
imp 7722 86
imp 7723 357
imp 2788 7724
= 306 18
imp 7726 86
all 7727
imp 7728 86
imp 7729 2519
imp 2270 7730
all 7731
spec 278 17 1332
spec 7732 1 7733
spec 7725 5 7734
mp 274 7735 1332
spec 3478 1 3479
subst 357 8 13 7737 1332
mp 7719 7736 7738
intro 7739
intro 7740
gen 7741
gen 7742
gen 7743
mp 284 7714 7744
intro 7745
= 235 337
imp 7747 86
all 7748
+ 7275 1
= 7750 129
imp 7751 86
all 7752
imp 7753 86
spec 94 129 1332
subst 2298 0 17 5274 7755
intro 7756
= 115 0
imp 7758 86
all 7759
imp 7760 86
spec 260 17 1332
+ 0 129
= 7492 7763
imp 7764 86
all 7765
imp 7766 86
+ 0 5
= 5041 7768
imp 7769 86
all 7770
imp 7771 86
= 130 0
imp 7773 86
all 7774
imp 7775 86
imp 7772 7776
+ 7055 1
= 7778 18
imp 7779 86
all 7780
imp 7781 86
= 1822 17
imp 7783 86
all 7784
imp 7785 86
imp 7782 7786
all 7787
spec 168 17 1332
spec 7788 0 7789
spec 7777 114 7790
= 7750 7763
imp 7792 86
all 7793
imp 7794 86
= 7492 7275
imp 7796 86
all 7797
imp 7798 86
+ 7444 1
+ 302 129
= 7800 7801
imp 7802 86
all 7803
imp 7804 86
+ 7801 1
= 7806 5
imp 7807 86
all 7808
imp 7809 86
= 7800 5
imp 7811 86
all 7812
imp 7813 86
imp 7810 7814
imp 7805 7815
+ 0 114
+ 302 369
+ 7818 1
= 7819 17
imp 7820 86
all 7821
imp 7822 86
= 7819 5
imp 7824 86
all 7825
imp 7826 86
imp 110 7827
imp 7823 7828
all 7829
spec 127 305 1332
spec 7830 337 7831
spec 7816 7817 7832
= 305 337
= 7433 1
imp 7835 7814
spec 112 305 1332
spec 7836 337 7837
= 1 7275
spec 1752 17 1753
refl 337
law 7841
subst 7839 337 305 7840 7842
mp 7834 7838 7843
mp 7799 7833 7844
= 130 7763
imp 7846 86
all 7847
imp 7848 86
= 7806 302
imp 7850 86
all 7851
imp 7852 86
imp 6727 7810
imp 7853 7854
+ 369 302
+ 7856 1
= 7857 17
imp 7858 86
all 7859
imp 7860 86
= 7857 5
imp 7862 86
all 7863
imp 7864 86
imp 110 7865
imp 7861 7866
all 7867
spec 127 337 1332
spec 7868 114 7869
spec 7855 7817 7870
mp 7754 7871 1332
= 114 7817
= 129 1
imp 7874 6727
spec 112 114 1332
spec 7875 7817 7876
= 1 7763
spec 3 114 1332
refl 7817
law 7880
subst 7878 7817 114 7879 7881
mp 7873 7877 7882
mp 7849 7872 7883
mp 7795 7845 7884
mp 7767 7791 7885
mp 7761 7762 7886
mp 404 7757 7887
intro 7888
all 5685
imp 7890 86
= 7750 303
imp 7892 86
all 7893
imp 7894 86
= 7806 1616
imp 7896 86
all 7897
imp 7898 86
= 5698 5
imp 7900 86
all 7901
imp 7902 86
imp 7903 7810
imp 7899 7904
spec 7868 235 7869
spec 7905 114 7906
= 337 235
= 7275 1
imp 7909 7810
spec 112 337 1332
spec 7910 235 7911
= 1 303
refl 235
law 7914
subst 7913 235 337 1332 7915
mp 7908 7912 7916
mp 7895 7907 7917
all 5762
imp 7919 86
= 2272 1643
imp 7921 86
all 7922
imp 7923 86
= 5698 1645
imp 7925 86
all 7926
imp 7927 86
+ 1645 1
= 7929 5
imp 7930 86
all 7931
imp 7932 86
imp 7933 7903
imp 7928 7934
+ 4269 1
= 7936 17
imp 7937 86
all 7938
imp 7939 86
= 7936 5
imp 7941 86
all 7942
imp 7943 86
imp 110 7944
imp 7940 7945
all 7946
spec 127 235 1332
spec 7947 233 7948
spec 7935 114 7949
= 1822 302
imp 7951 86
all 7952
imp 7953 86
= 4601 369
imp 7955 86
all 7956
imp 7957 86
= 5698 370
imp 7959 86
all 7960
imp 7961 86
imp 110 7962
imp 7958 7963
= 4844 915
imp 7965 86
all 7966
imp 7967 86
+ 4420 1
= 7969 916
imp 7970 86
all 7971
imp 7972 86
imp 110 7973
imp 7968 7974
all 7975
= 4899 114
imp 7977 86
all 7978
imp 7979 86
+ 4560 1
= 7981 150
imp 7982 86
all 7983
imp 7984 86
imp 110 7985
imp 7980 7986
all 7987
all 7988
spec 159 129 1332
spec 7989 129 7990
spec 7976 1 7991
spec 7964 5 7992
spec 99 129 1332
mp 7954 7993 7994
mp 206 7995 6588
mp 7924 7950 7996
= 233 114
= 1643 1
imp 7999 7933
spec 112 233 1332
spec 8000 114 8001
mp 7998 8002 1332
mp 7920 7997 8003
mp 7891 7918 8004
mp 7754 7889 8005
mp 2792 1332 8006
intro 8007
= 373 129
imp 8009 86
all 8010
imp 8011 86
spec 8010 1 1332
= 3203 7275
+ 1 370
= 8015 1751
= 370 129
imp 8016 8017
+ 1 4420
= 8019 13
= 4420 5
imp 8020 8021
all 8022
spec 46 306 1332
spec 8023 114 8024
spec 8018 129 8025
= 4007 1
+ 1643 306
+ 1645 370
= 8029 1
* 302 25
* 369 137
= 8032 1
= 8032 373
refl 8031
law 8035
subst 8034 25 5 1332 8036
subst 8033 303 7275 1332 8037
= 1 8032
* 369 115
+ 1645 373
= 8040 8041
* 915 8
+ 916 919
= 8043 8044
all 8045
spec 71 302 1332
spec 8046 17 8047
spec 8042 1 8048
subst 8039 8031 8028 8049 8036
subst 8030 8031 7275 8038 8050
= 4007 8015
= 1 1645
refl 1643
law 8054
subst 8053 1643 129 1332 8055
refl 3203
law 8057
subst 8052 129 1643 8056 8058
subst 8027 8028 7275 8051 8059
mp 8014 8026 8060
mp 2789 8013 8061
intro 8062
mp 8012 1332 8063
intro 8064
gen 8065
mp 109 1332 8066
intro 8067
dne 8068
mp 2792 1332 8069
intro 8070
mp 202 8008 8071
intro 8072
dne 8073
mp 2792 1332 8074
intro 8075
gen 8076
mp 7749 1332 8077
intro 8078
dne 8079
mp 2788 1332 8080
intro 8081
gen 8082
mp 265 1332 8083
intro 8084
dne 8085
intro 8086
intro 8087
gen 8088
gen 8089
gen 8090
mp 279 7746 8091
intro 8092
spec 216 1 1332
spec 215 0 8094
mp 259 8095 1332
mp 104 8096 3823
intro 8097
gen 8098
mp 261 8093 8099
intro 8100
spec 3216 1 1332
= 236 234
spec 3205 5 1332
+ 129 1643
= 1 8105
refl 234
law 8107
subst 8106 234 236 1332 8108
mp 8103 8104 8109
intro 8110
mp 3207 8102 8111
intro 8112
mp 3218 1332 8113
intro 8114
gen 8115
mp 239 1332 8116
intro 8117
dne 8118
mp 3210 1332 8119
intro 8120
gen 8121
mp 242 1332 8122
intro 8123
dne 8124
intro 8125
gen 8126
gen 8127
gen 8128
mp 256 8101 8129
intro 8130
imp 119 86
= 223 222
imp 6723 86
= 222 6630
imp 8135 3033
imp 8134 8136
= 6630 223
imp 8138 480
imp 5049 8139
all 8140
spec 228 5 1332
spec 8141 17 8142
spec 8137 1 8143
imp 2969 86
imp 8145 2942
spec 208 17 1332
spec 8146 5 8147
mp 8132 8148 1332
mp 819 8144 8149
* 114 6
= 1 8151
refl 222
law 8153
subst 8152 222 223 1332 8154
mp 8133 8150 8155
subst 629 5 17 8156 2658
mp 37 1332 8157
intro 8158
= 6630 222
imp 8160 5878
imp 134 8161
* 129 195
= 8163 223
imp 8164 3628
imp 7786 8165
all 8166
spec 228 17 1332
spec 8167 5 8168
spec 8162 1 8169
mp 119 8170 1332
mp 224 8171 1332
mp 37 1332 8172
intro 8173
mp 8132 8159 8174
intro 8175
dne 8176
intro 8177
gen 8178
gen 8179
gen 8180
mp 232 8131 8181
intro 8182
* 1 6
= 8184 0
= 129 130
= 1 7343
refl 3364
law 8188
subst 8187 3364 114 3366 8189
subst 8186 0 1 3891 8190
subst 7874 115 17 1332 8191
intro 8192
= 5574 0
+ 1786 1
= 8195 0
imp 8196 193
spec 220 61 1332
spec 8197 1 8198
+ 1786 5
= 8200 1
* 5 170
= 1 8202
mulS 1 5
law 8204
refl 8184
law 8206
subst 8203 8184 5574 8205 8207
subst 8201 8184 0 1332 8208
mp 8194 8199 8209
mp 193 8193 8210
intro 8211
+ 8151 8184
+ 8151 0
= 8213 8214
+ 1 8202
= 8216 5162
= 8202 0
imp 8217 8218
* 17 459
+ 1 8220
= 8221 13
= 8220 5
imp 8222 8223
all 8224
spec 46 8184 1332
spec 8225 0 8226
spec 8219 8151 8227
* 129 170
+ 8229 8202
= 8230 1
* 115 6
* 5040 170
= 8233 1
* 17 6
* 114 170
= 8236 1
+ 8229 0
= 1 8238
add0 8151
law 8240
refl 8214
law 8242
subst 8239 8214 8151 8241 8243
= 1 8229
refl 8151
law 8246
subst 8245 8151 8235 1332 8247
subst 8237 8151 8214 8244 8248
* 1 170
= 8233 8250
refl 8232
law 8252
subst 8251 115 17 1332 8253
subst 8234 8235 8214 8249 8254
+ 1640 114
+ 61 8256
+ 1 8257
= 1 8233
* 4647 5097
+ 51 17
* 6893 8261
= 8262 1
+ 1 61
+ 8264 8256
+ 5 1786
+ 8266 1
+ 5 8195
= 8267 8268
spec 23 1 1332
spec 22 61 8270
spec 8269 8256 8271
* 1 5097
* 114 5097
+ 8273 8274
* 5 8261
* 129 8261
+ 8276 8277
= 8278 1
+ 8264 8274
+ 8266 8277
= 8281 8267
= 8277 1
+ 114 1640
spec 1752 1640 1753
* 114 51
+ 8286 150
* 129 51
+ 8288 148
= 8289 1
+ 114 150
+ 129 148
= 8292 130
refl 8291
law 8294
subst 8293 150 1640 6663 8295
+ 1 148
= 8289 8297
spec 53 114 1332
refl 8287
law 8300
subst 8298 8286 114 8299 8301
subst 8290 8291 8284 8296 8302
* 129 423
+ 8288 235
= 8304 8305
* 302 8
+ 303 306
= 8307 8308
all 8309
spec 71 114 1332
spec 8310 51 8311
spec 8306 5 8312
subst 8283 8287 8284 8303 8313
subst 8283 8284 8256 8285 8314
refl 8280
law 8316
subst 8282 8274 8256 8315 8317
+ 1 8277
= 8278 8319
= 8276 1
+ 52 61
* 5 51
+ 8323 1786
+ 1 1786
= 8324 8325
spec 53 1 1332
refl 8322
law 8328
subst 8326 52 1 8327 8329
* 5 423
+ 8323 56
= 8331 8332
spec 71 1 1332
spec 70 51 8334
spec 8333 5 8335
subst 8321 8322 8264 8330 8336
refl 8275
law 8338
subst 8320 8273 8264 8337 8339
subst 8279 8280 8265 8318 8340
* 6893 1
+ 56 235
= 8342 8343
spec 77 1 1332
spec 76 114 8345
spec 8344 5097 8346
subst 8263 8275 8265 8341 8347
subst 8263 8265 8258 8272 8348
* 4647 6
* 6893 170
= 8351 8342
refl 8350
law 8353
subst 8352 6 5097 5118 8354
subst 8251 115 4647 6908 8253
subst 8234 8350 8260 8355 8356
subst 8234 8260 8258 8349 8357
subst 8259 8232 8258 8358 8253
+ 8256 8264
+ 864 129
+ 8361 8266
= 8362 1
+ 61 114
+ 1 8364
+ 1640 8365
+ 1786 129
+ 5 8367
+ 864 8368
= 8369 1
+ 1640 8364
+ 1 8371
+ 864 8367
+ 5 8373
= 8374 8
+ 864 8195
+ 864 1
+ 1786 8377
= 8376 8378
+ 368 8
+ 5 1837
= 8380 8381
all 8382
spec 34 1640 1332
spec 8383 61 8384
spec 8379 114 8385
refl 8372
law 8387
subst 8375 8371 8257 8386 8388
+ 864 8
+ 5 8377
= 8390 8391
spec 8383 1 8384
spec 8392 8364 8393
subst 8370 8372 8258 8389 8394
+ 114 8264
+ 1640 8396
+ 129 8266
+ 864 8398
= 8399 8377
= 8398 1
+ 114 61
+ 1 8402
+ 129 1786
+ 5 8404
= 8405 8
spec 1752 61 1753
refl 8403
law 8408
subst 8406 8402 8364 8407 8409
+ 302 8
+ 5 1822
= 8411 8412
all 8413
spec 34 114 1332
spec 8414 1 8415
spec 7480 61 8416
subst 8401 8403 8365 8410 8417
refl 8397
law 8419
subst 8400 8396 8365 8418 8420
+ 8361 1
+ 864 130
= 8422 8423
+ 368 5
+ 8425 1
= 8426 8380
all 8427
spec 23 1640 1332
spec 8428 114 8429
spec 8424 8264 8430
subst 8363 8397 8366 8421 8431
subst 8363 8366 8258 8395 8432
+ 8256 8184
+ 8361 8202
= 8435 8422
= 8202 1
= 8202 56
subst 8438 6 5097 5118 8207
subst 8437 8273 8264 8337 8439
refl 8434
law 8441
subst 8436 8184 8264 8440 8442
= 8230 8216
= 8229 1
= 8229 235
subst 8446 6 5097 5118 8247
subst 8445 8274 8256 8315 8447
refl 8213
law 8449
subst 8444 8151 8256 8448 8450
subst 8231 8434 8360 8443 8451
subst 8231 8360 8258 8433 8452
subst 8231 8258 8232 8359 8453
subst 8231 8232 8214 8255 8454
mp 8215 8228 8455
mp 8185 8212 8456
mp 5878 1332 8457
intro 8458
gen 8459
mp 118 1332 8460
intro 8461
dne 8462
intro 8463
intro 8464
gen 8465
gen 8466
gen 8467
mp 229 8183 8468
intro 8469
+ 5 195
= 8471 0
= 195 0
imp 8472 8473
imp 219 8474
all 8475
= 5162 0
imp 8477 3869
ind 219
mp 8478 8479 3885
= 9 0
nz 8
law 8482
s 18
= 8484 1
+ 17 6
= 1 8486
addS 5 1
law 8488
refl 8471
law 8490
subst 8487 8471 9 8489 8491
subst 8485 8471 0 1332 8492
mp 8481 8483 8493
intro 8494
dne 8495
intro 8496
intro 8497
gen 8498
mp 8476 8480 8499
gen 8500
mp 221 8470 8501
intro 8502
= 171 17
imp 8504 86
all 8505
imp 8506 86
spec 183 5 1332
spec 5145 1 5146
spec 2981 5 8509
imp 482 2979
imp 123 8511
spec 212 5 1332
spec 8512 1 8513
mp 110 8514 1332
mp 189 8515 1332
mp 188 8510 8516
mp 206 8517 1332
mp 8507 8508 8518
intro 8519
dne 8520
intro 8521
intro 8522
gen 8523
gen 8524
mp 217 8503 8525
intro 8526
mp 194 6603 1332
= 438 114
imp 8529 86
all 8530
imp 8531 86
spec 8530 1 1332
+ 437 5
= 8534 1
= 1 135
refl 137
law 8537
subst 8536 137 17 1332 8538
subst 610 17 137 8539 5273
= 8534 130
+ 51 4647
+ 114 195
+ 129 6
= 1 8544
= 8544 1
+ 114 423
+ 129 5097
= 8548 1
+ 51 115
+ 51 5040
= 8551 423
refl 8550
law 8553
subst 8552 115 4647 6908 8554
+ 129 423
+ 51 130
= 8556 8557
spec 8414 51 8415
spec 8558 1 8559
subst 8549 8550 8542 8555 8560
= 8544 130
refl 8543
law 8563
subst 8562 195 423 5174 8564
subst 8546 8547 8542 8561 8565
subst 8545 8543 8542 8566 8564
+ 51 114
+ 8568 1
+ 51 129
+ 8570 5
= 8571 1
+ 8570 1
= 8573 8557
+ 5097 1
+ 51 8
= 8575 8576
all 8577
spec 23 51 1332
spec 8578 114 8579
spec 8574 1 8580
subst 8572 8550 8542 8555 8581
= 8534 13
= 437 1
spec 1752 51 1753
= 1 5076
= 5076 1
s 3364
s 7343
= 8589 195
refl 8588
law 8591
subst 8590 3364 114 3366 8592
addS 114 0
law 8594
subst 8587 8588 459 8593 8595
refl 5063
law 8597
subst 8586 5063 459 8596 8598
subst 8584 5063 8568 8585 8599
refl 460
law 8601
subst 8583 459 8568 8600 8602
subst 8535 8569 8542 8582 8603
subst 8535 8542 8543 8567 8604
subst 8541 195 5 5307 8605
subst 8535 137 17 8540 8606
mp 2972 8533 8607
intro 8608
mp 8532 1332 8609
intro 8610
gen 8611
mp 198 8528 8612
intro 8613
dne 8614
mp 2975 1332 8615
intro 8616
= 114 115
= 1 3364
add0 17
law 8620
refl 5104
law 8622
subst 8619 5104 17 8621 8623
subst 8618 0 1 3891 8624
subst 3603 25 5 1332 8625
mp 37 1332 8626
intro 8627
dne 8628
mp 2975 1332 8629
intro 8630
mp 194 8617 8631
intro 8632
dne 8633
mp 2975 1332 8634
intro 8635
gen 8636
mp 109 1332 8637
intro 8638
dne 8639
intro 8640
intro 8641
gen 8642
gen 8643
mp 213 8527 8644
intro 8645
imp 188 86
= 8 170
imp 8648 86
all 8649
imp 8650 86
imp 8647 8651
all 8652
imp 208 8653
all 8654
imp 104 86
imp 8656 259
all 8657
ind 208
mp 104 1332 3823
intro 8660
dne 8661
intro 8662
gen 8663
mp 8658 8659 8664
= 8 437
imp 8666 86
all 8667
imp 8668 86
spec 177 1 1332
spec 176 17 8670
spec 8146 1 1332
imp 2969 5995
spec 177 17 1332
spec 8673 1 8674
mp 123 8675 1332
subst 5142 195 5 5307 8676
mp 2975 1332 8677
intro 8678
mp 6580 8672 8679
mp 6584 8671 8680
subst 8669 195 5 5307 8681
mp 2870 1332 8682
intro 8683
gen 8684
mp 198 8528 8685
intro 8686
dne 8687
mp 8651 1332 8688
intro 8689
= 8 459
imp 8691 86
all 8692
imp 8693 86
spec 104 6 1332
subst 8694 0 1 3891 8695
mp 8651 1332 8696
intro 8697
mp 194 8690 8698
intro 8699
dne 8700
intro 8701
gen 8702
intro 8703
gen 8704
mp 8655 8665 8705
mp 209 8646 8706
intro 8707
imp 8473 86
= 6 195
imp 8710 86
all 8711
imp 8712 86
imp 8709 8713
imp 200 8714
all 8715
imp 3869 86
= 0 195
imp 8718 86
all 8719
imp 8720 86
imp 8717 8721
ind 200
mp 3869 1332 3005
intro 8724
dne 8725
intro 8726
mp 8722 8723 8727
= 195 195
spec 8711 1 1332
refl 195
law 8731
mp 8729 8730 8732
intro 8733
intro 8734
intro 8735
gen 8736
mp 8716 8728 8737
mp 201 8708 8738
intro 8739
mp 188 8510 1332
spec 112 1 1332
spec 111 5 8742
subst 629 5 1 1332 2658
mp 2917 8743 8744
mp 206 8741 8745
mp 8507 8508 8746
intro 8747
intro 8748
gen 8749
gen 8750
mp 192 8740 8751
intro 8752
nz 1
law 8754
= 8471 5102
+ 1 6
= 8757 5162
= 6 0
imp 8758 8759
+ 1 170
= 8761 13
= 170 5
imp 8762 8763
all 8764
spec 46 195 1332
spec 8765 0 8766
spec 8760 5 8767
= 8486 1
+ 170 5
= 8770 1
subst 8771 5 5102 7287 1332
+ 51 13
= 1 8770
+ 8261 5
= 8775 1
+ 51 18
= 8777 423
refl 8576
law 8779
subst 8778 8 13 7737 8780
+ 8261 1
+ 51 25
= 8782 8783
spec 8578 5 8579
spec 8784 1 8785
subst 8776 8576 8773 8781 8786
= 8770 13
refl 7
law 8789
subst 8788 6 5097 5118 8790
subst 8771 8575 8773 8787 8791
subst 8774 7 8773 8792 8790
+ 5 423
+ 17 5097
= 8795 1
+ 17 423
= 8797 8783
+ 114 8
+ 5 115
= 8799 8800
all 8801
spec 34 5 1332
spec 8802 51 8803
spec 8798 1 8804
subst 8796 8576 8773 8781 8805
= 8486 25
subst 8807 195 423 5174 8491
subst 8769 8794 8773 8806 8808
subst 8769 8773 7 8793 8809
subst 8769 7 5102 8772 8810
mp 8756 8768 8811
mp 8473 8755 8812
mp 86 1332 8813
intro 8814
gen 8815
mp 181 1332 8816
intro 8817
dne 8818
intro 8819
gen 8820
mp 184 8753 8821
intro 8822
spec 5130 1 1332
+ 459 5
= 8825 195
subst 629 5 25 7171 2658
= 8825 1
+ 51 42
s 25
s 137
= 1 8831
= 8831 1
+ 42 51
+ 4612 51
= 8835 1
+ 1 8261
= 8794 8576
spec 34 1 1332
spec 33 51 8839
spec 8838 17 8840
+ 1 5033
+ 5 5063
= 8843 8
spec 4648 51 4649
refl 8842
law 8846
subst 8844 5033 8261 8845 8847
+ 4612 1
= 8849 8800
spec 22 17 8270
spec 8850 51 8851
subst 8836 8842 8837 8848 8852
subst 8836 8837 8829 8841 8853
s 42
= 1 8835
+ 42 0
s 8857
+ 4612 0
s 8859
= 8860 195
add0 42
law 8862
refl 8858
law 8864
subst 8861 8857 42 8863 8865
addS 42 0
law 8867
subst 8836 8858 8855 8866 8868
refl 8834
law 8870
subst 8856 8834 8855 8869 8871
= 8831 195
refl 8830
law 8874
subst 8873 25 42 4650 8875
subst 8833 8855 8834 8872 8876
subst 8833 8834 8829 8854 8877
subst 8832 8830 8829 8878 8875
+ 8568 5
= 8880 1
+ 51 137
= 8882 423
refl 8783
law 8884
subst 8883 25 42 4650 8885
= 8569 8550
spec 8578 17 8579
spec 8887 1 8888
subst 8881 8783 8829 8886 8889
= 8825 13
= 459 1
= 1 5063
= 5063 1
= 8588 195
refl 5105
law 8896
subst 8895 5104 17 8621 8897
addS 17 0
law 8899
subst 8894 5105 170 8898 8900
refl 5033
law 8902
subst 8893 5033 170 8901 8903
subst 8892 5033 8261 8845 8904
refl 171
law 8906
subst 8891 170 8261 8905 8907
subst 8828 8782 8829 8890 8908
subst 8828 8829 8830 8879 8909
subst 8826 25 5 8827 8910
mp 172 8824 8911
intro 8912
mp 5132 1332 8913
intro 8914
gen 8915
mp 109 1332 8916
intro 8917
dne 8918
intro 8919
gen 8920
gen 8921
mp 178 8823 8922
intro 8923
spec 132 1 1332
+ 115 5
= 8926 18
= 5041 115
= 5040 114
imp 8928 8929
+ 7131 1
= 8931 8
= 7131 5
imp 8932 8933
all 8934
spec 40 115 1332
spec 8935 17 8936
spec 8930 5 8937
+ 5040 17
= 8939 1
+ 1 4612
+ 135 5
= 1 8942
= 8942 1
+ 301 5
= 8945 1
+ 5 4647
spec 8802 1 8803
spec 32 114 8948
+ 17 5040
= 8950 25
refl 8800
law 8952
subst 8951 115 4647 6908 8953
+ 301 1
+ 17 130
= 8955 8956
= 161 8799
all 8958
spec 23 5 1332
spec 8959 114 8960
spec 8957 1 8961
subst 8946 8800 8947 8954 8962
subst 8946 8947 8941 8949 8963
= 8942 13
refl 161
law 8966
subst 8965 137 4612 4934 8967
subst 8944 8849 8941 8964 8968
subst 8943 161 8941 8969 8967
+ 4647 5
+ 6893 17
= 8972 1
+ 1 137
+ 5 135
= 8975 8
refl 8974
law 8977
subst 8976 137 4612 4934 8978
+ 6893 1
= 8980 7479
spec 22 114 8270
spec 8981 5 8982
subst 8973 8974 8941 8979 8983
= 8939 42
refl 8926
law 8986
subst 8985 115 4647 6908 8987
subst 8940 8971 8941 8984 8988
subst 8940 8941 161 8970 8989
subst 8940 161 18 1332 8990
mp 8927 8938 8991
mp 116 8925 8992
intro 8993
mp 134 1332 8994
intro 8995
gen 8996
mp 164 1332 8997
intro 8998
dne 8999
intro 9000
gen 9001
gen 9002
gen 9003
mp 169 8924 9004
intro 9005
= 5672 148
imp 9007 86
all 9008
imp 9009 86
+ 1367 1
= 9011 1362
imp 9012 86
all 9013
imp 9014 86
+ 1640 235
+ 1362 9016
= 9017 148
spec 9013 9016 1332
+ 864 61
+ 1367 9020
= 9021 1662
+ 369 17
= 1 9023
refl 7055
law 9025
subst 9024 7055 129 1332 9026
subst 2224 129 7055 9027 2239
* 9023 5
+ 864 9029
+ 1367 9030
* 9023 1
= 9031 9032
= 1 5040
refl 115
law 9035
subst 9034 115 17 1332 9036
subst 610 17 115 9037 5273
= 9031 1
+ 1640 368
+ 1348 9040
+ 61 9041
* 7055 115
* 9023 5040
= 1 9044
= 9044 1
* 7065 4647
+ 17 369
* 9048 6893
= 9049 1
+ 61 1640
+ 1348 368
+ 9051 9052
+ 1786 864
+ 1653 914
+ 9054 9055
= 9056 1
+ 1640 9052
+ 61 9058
+ 864 9055
+ 1786 9060
= 9061 8195
+ 864 1736
+ 1653 8377
= 9063 9064
spec 8383 1348 8384
spec 9065 368 9066
refl 9059
law 9068
subst 9062 9058 9041 9067 9069
+ 9054 1
= 9071 8378
+ 869 5
+ 9073 1
+ 869 8
= 9074 9075
all 9076
spec 23 61 1332
spec 9077 1640 9078
spec 9072 9052 9079
subst 9057 9059 9042 9070 9080
* 5 4647
* 302 4647
+ 9082 9083
* 17 6893
* 369 6893
+ 9085 9086
= 9087 1
+ 9051 9083
+ 9054 9086
= 9090 9071
= 9086 1
+ 306 1362
+ 370 1367
= 9094 1
+ 1348 1362
+ 1653 1367
= 9097 1736
refl 9096
law 9099
subst 9098 1362 368 1366 9100
+ 1 1367
= 9094 9102
refl 9093
law 9104
subst 9103 306 1348 1664 9105
subst 9095 9096 9052 9101 9106
* 369 8
+ 370 373
= 9108 9109
spec 8046 1 8047
spec 9110 114 9111
subst 9092 9093 9052 9107 9112
refl 9089
law 9114
subst 9091 9083 9052 9113 9115
+ 1 9086
= 9087 9117
= 9085 1
+ 56 1640
+ 66 864
+ 1 864
= 9121 9122
= 67 1638
spec 63 5 1332
spec 9124 1 9125
refl 9120
law 9127
subst 9123 56 61 9126 9128
all 6904
spec 71 5 1332
spec 9130 1 9131
spec 69 114 9132
subst 9119 9120 9051 9129 9133
refl 9084
law 9135
subst 9118 9082 9051 9134 9136
subst 9088 9089 9053 9116 9137
* 9048 1
+ 67 373
= 9139 9140
* 137 1
+ 262 56
= 9142 9143
all 9144
spec 77 5 1332
spec 9145 302 9146
spec 9141 4647 9147
subst 9050 9084 9053 9138 9148
subst 9050 9053 9042 9081 9149
* 7065 115
* 9048 5040
= 9152 9139
refl 9151
law 9154
subst 9153 115 4647 6908 9155
* 1 5040
= 9044 9157
spec 4717 5 4718
refl 9043
law 9160
subst 9158 7055 7065 9159 9161
subst 9046 9151 9047 9156 9162
subst 9046 9047 9042 9150 9163
subst 9045 9043 9042 9164 9161
+ 1348 1640
+ 61 9166
+ 368 9167
+ 1653 864
+ 1786 9169
+ 914 9170
= 9171 1
+ 368 9166
+ 61 9173
+ 914 9169
+ 1786 9175
= 9176 8195
= 9175 1
+ 368 1640
+ 1348 9179
+ 914 864
+ 1653 9181
= 9182 1736
+ 1 914
= 7033 9184
spec 15 368 1332
spec 9185 1640 9186
refl 9180
law 9188
subst 9183 9179 9040 9187 9189
+ 914 1736
+ 1653 7033
= 9191 9192
+ 1026 8
+ 1026 1
+ 5 9195
= 9194 9196
all 9197
spec 34 368 1332
spec 9198 1348 9199
spec 9193 1640 9200
subst 9178 9180 9041 9190 9201
refl 9174
law 9203
subst 9177 9173 9041 9202 9204
+ 914 8195
+ 1786 7033
= 9206 9207
spec 9198 61 9199
spec 9208 9166 9209
subst 9172 9174 9042 9205 9210
* 7055 1
+ 1640 9212
+ 368 9213
+ 914 9030
= 9215 7033
= 9030 1
+ 61 1348
+ 1640 9218
+ 1786 1653
+ 864 9220
= 9221 1
+ 1640 1348
+ 61 9223
+ 864 1653
+ 1786 9225
= 9226 8195
= 8377 9122
spec 15 1640 1332
spec 9228 1348 9229
refl 9224
law 9231
subst 9227 9223 9166 9230 9232
spec 8379 1348 8385
subst 9222 9224 9167 9233 9234
= 9030 8377
= 9029 1
* 7065 1
* 9048 5
= 9239 1
+ 56 306
+ 66 370
= 9242 1
+ 61 306
+ 1786 370
= 9245 8195
refl 9244
law 9247
subst 9246 306 1348 1664 9248
= 9242 8015
refl 9241
law 9251
subst 9250 56 61 9126 9252
subst 9243 9244 9218 9249 9253
spec 9141 1 9147
subst 9240 9241 9218 9254 9255
= 9029 61
refl 9212
law 9258
subst 9257 7055 7065 9159 9259
subst 9237 9238 9218 9256 9260
refl 9213
law 9262
subst 9236 9212 9218 9261 9263
subst 9217 9219 9167 9235 9264
refl 9214
law 9266
subst 9216 9213 9167 9265 9267
+ 1 9030
= 9031 9269
+ 1362 9213
refl 9271
law 9272
subst 9270 1362 368 1366 9273
subst 9039 9214 9168 9268 9274
subst 9039 9168 9042 9211 9275
subst 9039 9042 9043 9165 9276
subst 9033 115 17 9038 9277
subst 9022 7055 129 9028 9278
mp 9018 9019 9279
intro 9280
mp 9015 1332 9281
intro 9282
gen 9283
mp 118 1332 9284
intro 9285
dne 9286
mp 9010 1332 9287
intro 9288
gen 9289
mp 133 1332 9290
intro 9291
dne 9292
intro 9293
intro 9294
gen 9295
gen 9296
gen 9297
gen 9298
mp 160 9006 9299
intro 9300
+ 302 114
+ 9302 1
= 9303 135
imp 9304 86
all 9305
imp 9306 86
+ 369 129
+ 9308 1
= 9309 9302
imp 9310 86
all 9311
imp 9312 86
+ 9302 8
= 9314 135
spec 9311 8 1332
+ 9308 18
= 9317 4647
+ 9023 1
= 9317 9319
= 9317 1
+ 5 7431
+ 1 9322
+ 7055 115
+ 9023 5040
= 1 9325
= 9325 1
+ 7065 4647
+ 9048 6893
= 9329 1
+ 1 7431
+ 5 9331
spec 32 7431 8948
+ 302 4647
+ 5 9334
+ 369 6893
+ 17 9336
= 9337 25
= 9336 1
+ 1 9302
+ 5 9308
= 9341 8
spec 4717 114 4718
refl 9340
law 9344
subst 9342 9302 7431 9343 9345
+ 915 8
+ 5 4844
= 9347 9348
all 9349
spec 34 302 1332
spec 9350 1 9351
spec 4603 114 9352
subst 9339 9340 9331 9346 9353
refl 9335
law 9355
subst 9338 9334 9331 9354 9356
+ 9048 1
+ 17 4601
= 9358 9359
spec 8959 302 8960
spec 9360 4647 9361
subst 9330 9335 9332 9357 9362
subst 9330 9332 9323 9333 9363
+ 7065 115
+ 9048 5040
= 9366 9358
refl 9365
law 9368
subst 9367 115 4647 6908 9369
+ 1 5040
= 9325 9371
refl 9324
law 9373
subst 9372 7055 7065 9159 9374
subst 9327 9365 9328 9370 9375
subst 9327 9328 9323 9364 9376
subst 9326 9324 9323 9377 9374
+ 7431 13
+ 7442 7715
= 9380 1
+ 1 7065
+ 114 9382
+ 5 9048
+ 129 9384
= 9385 1
+ 114 7065
+ 1 9387
+ 129 9048
+ 5 9389
= 9390 8
+ 129 25
= 9392 8956
spec 8414 5 8415
spec 9393 302 9394
refl 9388
law 9396
subst 9391 9387 9322 9395 9397
spec 7480 7065 8416
subst 9386 9388 9323 9398 9399
+ 302 13
+ 114 9401
+ 369 7715
+ 129 9403
= 9404 130
= 9403 1
+ 1 7055
+ 5 9023
= 9408 8
refl 9407
law 9410
subst 9409 7055 7065 9159 9411
spec 4603 5 9352
subst 9406 9407 9382 9412 9413
refl 9402
law 9415
subst 9405 9401 9382 9414 9416
+ 7442 1
+ 129 4601
= 9418 9419
= 7778 8411
all 9421
spec 23 114 1332
spec 9422 302 9423
spec 9420 13 9424
subst 9381 9402 9383 9417 9425
subst 9381 9383 9323 9400 9426
+ 7431 8
+ 7442 18
= 9429 9418
refl 9428
law 9431
subst 9430 8 13 7737 9432
+ 1 18
= 9317 9434
refl 9314
law 9436
subst 9435 9302 7431 9343 9437
subst 9321 9428 9379 9433 9438
subst 9321 9379 9323 9427 9439
subst 9321 9323 9324 9378 9440
subst 9320 115 17 9038 9441
subst 9318 7055 129 9028 9442
mp 9315 9316 9443
intro 9444
mp 9313 1332 9445
intro 9446
gen 9447
mp 118 1332 9448
intro 9449
dne 9450
mp 9307 1332 9451
intro 9452
gen 9453
mp 133 1332 9454
intro 9455
dne 9456
intro 9457
intro 9458
gen 9459
gen 9460
gen 9461
gen 9462
mp 147 9301 9463
intro 9464
= 7478 17
spec 6013 8 1332
+ 302 18
= 9468 1
= 9468 13
= 1 7131
refl 5040
law 9472
subst 9471 5040 114 1332 9473
subst 3287 114 5040 9474 5824
+ 1 6893
+ 7131 5
= 1 9477
= 9477 1
+ 17 302
+ 9480 5
= 9481 1
+ 5 1751
spec 32 129 8948
+ 17 7055
= 9485 25
refl 7479
law 9487
subst 9486 130 1751 7076 9488
+ 9480 1
+ 17 1822
= 9490 9491
spec 8959 129 8960
spec 9492 1 9493
subst 9482 7479 9483 9489 9494
subst 9482 9483 9476 9484 9495
= 9477 13
spec 1824 5 1825
refl 5041
law 9499
subst 9497 5040 6893 9498 9500
subst 9479 8980 9476 9496 9501
subst 9478 5041 9476 9502 9500
+ 129 13
+ 302 7715
= 9505 1
+ 5 7131
= 9507 8
refl 9371
law 9509
subst 9508 5040 6893 9498 9510
spec 4604 1 4605
spec 8413 5 9512
subst 9506 9371 9476 9511 9513
= 9468 1822
refl 7478
law 9516
subst 9515 8 13 7737 9517
subst 9469 9504 9476 9514 9518
subst 9469 9476 5041 9503 9519
subst 9470 5040 114 9475 9520
subst 9469 115 17 9038 9521
mp 9466 9467 9522
intro 9523
mp 6015 1332 9524
intro 9525
gen 9526
mp 118 1332 9527
intro 9528
dne 9529
mp 5049 1332 9530
intro 9531
gen 9532
mp 118 1332 9533
intro 9534
dne 9535
intro 9536
intro 9537
gen 9538
gen 9539
gen 9540
mp 128 9465 9541
intro 9542
= 5102 1
spec 108 0 1332
= 5104 1
subst 9546 5 1 1332 5108
mp 9544 9545 9547
intro 9548
intro 9549
gen 9550
gen 9551
mp 113 9543 9552
intro 9553
spec 102 1 1332
mp 3 9555 3551
intro 9556
gen 9557
mp 105 9554 9558
intro 9559
= 5162 1
spec 97 0 1332
mp 9561 9562 5166
intro 9563
gen 9564
mp 100 9560 9565
intro 9566
* 1 0
= 9568 0
spec 92 0 1332
mul0 1
law 9571
mp 9569 9570 9572
intro 9573
gen 9574
mp 95 9567 9575
intro 9576
spec 87 51 1332
mp 53 9578 8327
intro 9579
gen 9580
mp 90 9577 9581
intro 9582
* 66 195
* 17 223
= 9584 9585
imp 81 9586
all 9587
* 56 0
* 5 9568
= 9589 9590
ind 81
* 66 0
= 9593 1
= 3353 67
= 1 3871
refl 9568
law 9597
subst 9596 9568 0 9572 9598
refl 3871
law 9600
subst 9595 0 9568 9599 9601
= 1 3353
mul0 5
law 9604
subst 9603 3871 0 9605 9601
subst 2218 3871 9590 9602 9606
mul0 56
law 9608
subst 9594 0 9590 9607 9609
mp 9591 9592 9610
* 406 6
= 9612 1
+ 79 66
* 406 5
+ 9615 406
= 9616 1
+ 80 66
* 114 66
+ 9619 406
= 9620 1
+ 56 5
* 17 9622
+ 66 17
* 114 9624
= 9625 262
= 1 8235
mulS 5 1
law 9628
refl 223
law 9630
subst 9627 223 9622 9629 9631
refl 9623
law 9633
subst 9626 9622 223 9632 9634
= 1 9625
* 114 538
+ 9619 262
= 9637 9638
spec 1743 56 1744
spec 9639 5 9640
subst 9636 9623 9618 9641 9634
subst 9621 9623 9585 9635 9642
+ 1 406
= 9616 9644
refl 9614
law 9646
subst 9645 79 80 1332 9647
subst 9617 9618 9585 9643 9648
mulS 66 1
law 9650
subst 9613 9614 9585 9649 9651
intro 9652
gen 9653
mp 9588 9611 9654
gen 9655
gen 9656
mp 84 9583 9657
intro 9658
* 337 5
= 9660 1
* 1 18
* 5 337
= 9663 1
+ 1638 61
+ 1640 1786
= 9666 1
+ 67 61
+ 150 1786
= 9669 516
spec 63 1 1332
spec 62 5 9671
refl 9668
law 9673
subst 9670 61 56 9672 9674
= 9666 8325
spec 62 17 9671
refl 9665
law 9678
subst 9676 1638 67 9677 9679
subst 9667 9668 74 9675 9680
* 5 115
+ 1640 56
= 9682 9683
spec 70 17 8334
spec 9684 5 9685
subst 9664 9665 74 9681 9686
* 337 1
* 1 337
= 9688 9689
spec 63 18 1332
spec 9690 1 9691
subst 9661 9662 74 9687 9692
gen 9693
gen 9694
gen 9695
mp 78 9659 9696
intro 9697
* 17 8471
+ 66 222
= 9699 9700
imp 69 9701
all 9702
* 5 5162
+ 56 3871
= 9704 9705
ind 69
* 17 5102
= 9708 1
= 66 1
+ 56 0
+ 66 0
= 9712 538
refl 9711
law 9714
subst 9713 0 3871 9606 9715
= 1 9712
add0 56
law 9718
subst 9717 9711 56 9719 9715
subst 9710 9711 9705 9716 9720
= 9708 67
refl 9704
law 9723
subst 9722 5162 1 5166 9724
subst 9709 56 9705 9721 9725
mp 9706 9707 9726
* 114 8486
= 9728 1
* 17 9
* 114 8484
= 9731 1
+ 65 17
* 114 18
+ 9734 114
= 9735 1
+ 68 17
+ 406 150
+ 9738 114
= 9739 1
+ 67 17
+ 66 9741
+ 150 114
+ 406 9743
= 9744 503
mulS 17 1
law 9746
subst 8152 222 9741 9747 8154
refl 9742
law 9749
subst 9745 9741 222 9748 9750
+ 9738 1
+ 406 516
= 9752 9753
+ 3610 1
+ 465 8
= 9755 9756
all 9757
spec 23 66 1332
spec 9758 67 9759
spec 9754 17 9760
subst 9740 9742 9700 9751 9761
= 9735 4647
refl 9733
law 9764
subst 9763 65 68 1332 9765
subst 9736 9737 9700 9762 9766
mulS 17 8
law 9768
subst 9732 9733 9700 9767 9769
= 9728 262
refl 9699
law 9772
subst 9771 8471 9 8489 9773
subst 9729 9730 9700 9770 9774
intro 9775
gen 9776
mp 9703 9727 9777
gen 9778
gen 9779
mp 72 9698 9780
intro 9781
* 195 5
= 223 9783
imp 62 9784
all 9785
= 9568 48
ind 62
= 3871 1
subst 9789 0 48 5832 9572
mp 9787 9788 9790
= 8235 1
= 9624 1
+ 61 5
* 6 17
= 1 9795
spec 59 1 1332
spec 58 5 9797
refl 9783
law 9799
subst 9796 9783 9794 9798 9800
= 9624 42
refl 9622
law 9803
subst 9802 56 61 1332 9804
subst 9793 9794 9783 9801 9805
subst 9792 9622 9783 9806 9629
intro 9807
gen 9808
mp 9786 9791 9809
gen 9810
mp 64 9782 9811
intro 9812
* 6 195
+ 223 195
= 9814 9815
imp 58 9816
all 9817
+ 9568 0
= 5443 9819
ind 58
= 5447 1
+ 3871 0
= 1 9823
add0 9568
law 9825
refl 9819
law 9827
subst 9824 9819 9568 9826 9828
subst 2218 9568 9819 9829 9599
subst 9822 0 9819 9830 5451
mp 9820 9821 9831
* 170 6
= 9833 1
+ 6041 170
= 9835 1
+ 57 6
+ 66 5
+ 9838 170
= 9839 1
+ 57 5
s 9841
+ 9838 17
s 9843
= 9844 1
+ 9622 1
s 9846
+ 9624 5
s 9848
= 9849 1
+ 9622 195
+ 9624 6
= 9852 8757
refl 9851
law 9854
subst 9853 9622 223 9632 9855
= 1 9852
addS 9622 1
law 9858
subst 9857 9851 9847 9859 9855
subst 9850 9851 9815 9856 9860
= 9844 195
+ 9838 1
+ 538 5
= 9863 9864
+ 3542 1
+ 503 5
= 9866 9867
all 9868
spec 29 56 1332
spec 9869 1 9870
spec 9865 5 9871
refl 9842
law 9873
subst 9862 9841 9846 9872 9874
subst 9845 9847 9815 9861 9875
addS 57 5
law 9877
subst 9840 9842 9815 9876 9878
= 9835 8761
subst 9880 55 57 1332 5584
subst 9836 9837 9815 9879 9881
mulS 6 1
law 9883
subst 9834 5582 9815 9882 9884
intro 9885
gen 9886
mp 9818 9832 9887
gen 9888
mp 60 9813 9889
intro 9890
= 8323 1
+ 9568 1
+ 3871 5
= 9894 1
= 9894 13
refl 9893
law 9897
subst 9896 9568 0 9572 9898
subst 9895 2 1 3551 9899
mulS 1 0
law 9901
subst 9892 9893 1 9900 9902
gen 9903
mp 54 9891 9904
intro 9905
* 0 195
= 9907 0
imp 49 9908
all 9909
* 0 0
= 9911 0
ind 49
mul0 0
law 9914
mp 9912 9913 9915
* 0 6
= 9917 1
+ 48 0
+ 3554 0
= 9920 1
add0 48
law 9922
subst 9921 48 0 1332 9923
mulS 0 1
law 9925
subst 9918 9919 0 9924 9926
intro 9927
gen 9928
mp 9910 9916 9929
mp 50 9906 9930
intro 9931
= 115 25
imp 9933 5878
= 130 8
imp 9935 3628
all 9936
spec 40 17 1332
spec 9937 5 9938
spec 9934 1 9939
= 137 1
= 4612 1
spec 14 5 5156
subst 9942 13 8 9943 1332
subst 9941 42 8 9944 4650
mp 36 9940 9945
intro 9946
gen 9947
gen 9948
gen 9949
mp 47 9932 9950
intro 9951
+ 17 195
= 9953 8471
imp 9954 37
imp 38 9955
all 9956
= 5102 5162
imp 9958 106
ind 38
subst 9546 5162 1 5166 1332
subst 481 5102 1 9961 7287
intro 9962
mp 9959 9960 9963
= 8830 9
inj 25 8
law 9966
+ 114 6
= 9968 1
subst 9969 8471 9 8489 1332
= 1 9968
addS 17 1
law 9972
refl 9953
law 9974
subst 9971 9953 8830 9973 9975
subst 8833 9953 9 9970 9976
mp 9965 9967 9977
mp 36 1332 9978
intro 9979
intro 9980
gen 9981
mp 9957 9964 9982
gen 9983
gen 9984
mp 41 9952 9985
intro 9986
+ 114 18
= 9988 1
+ 337 5
= 9990 1
+ 7715 1
+ 305 1
+ 17 115
= 9993 9994
spec 8959 17 8960
spec 9995 1 9996
= 9990 13
spec 4648 5 4649
refl 19
law 10000
subst 9998 18 7715 9999 10001
subst 9991 9992 31 9997 10002
= 1 9990
+ 337 1
+ 114 25
= 10005 10006
spec 7496 5 7497
spec 10007 1 10008
subst 10004 19 20 10009 10001
subst 9989 19 31 10003 10010
gen 10011
gen 10012
gen 10013
mp 35 9987 10014
intro 10015
+ 17 13
+ 137 17
= 1 10018
spec 7496 1 7497
spec 8958 5 10020
refl 26
law 10022
subst 10019 26 10017 10021 10023
= 9988 115
refl 20
law 10026
subst 10025 8 13 7737 10027
subst 9989 10017 26 10024 10028
subst 9991 20 26 10029 10009
gen 10030
gen 10031
gen 10032
mp 30 10016 10033
intro 10034
+ 18 195
+ 17 8471
= 10036 10037
imp 21 10038
all 10039
+ 8 0
+ 5 5162
= 10041 10042
ind 21
+ 18 0
= 10045 1
= 18 25
= 1 5102
refl 5162
law 10049
subst 10048 5162 1 5166 10050
subst 10047 1 5162 10051 7296
add0 8
law 10053
subst 10046 8 10042 10052 10054
mp 10043 10044 10055
+ 337 6
= 10057 1
s 19
s 9990
= 10060 1
s 20
s 9988
= 10063 1
+ 17 9
+ 114 8484
= 10066 115
refl 10065
law 10068
subst 10067 9 8471 8492 10069
= 1 10066
addS 17 8
law 10072
subst 10071 10065 10062 10073 10069
subst 10064 10065 10037 10070 10074
= 10060 195
refl 10059
law 10077
subst 10076 19 20 1332 10078
subst 10061 10062 10037 10075 10079
addS 18 1
law 10081
subst 10058 10059 10037 10080 10082
intro 10083
gen 10084
mp 10040 10056 10085
gen 10086
gen 10087
mp 24 10035 10088
intro 10089
+ 195 5
= 8471 10091
imp 14 10092
all 10093
= 5162 2
ind 14
= 1 7768
refl 2
law 10098
subst 10097 2 1 3551 10099
subst 9544 1 2 10100 5166
mp 10095 10096 10101
s 13
+ 6 17
= 1 10104
spec 11 1 1332
spec 10 5 10106
refl 10091
law 10108
subst 10105 10091 10103 10107 10109
= 8484 195
refl 9
law 10112
subst 10111 8 13 1332 10113
subst 8485 10103 10091 10110 10114
subst 8769 9 10091 10115 8489
intro 10116
gen 10117
mp 10094 10102 10118
gen 10119
mp 16 10090 10120
intro 10121
+ 6 195
s 8471
= 10123 10124
imp 10 10125
all 10126
+ 195 0
= 10128 5163
ind 10
+ 6 0
= 10131 1
subst 8710 1 5162 10051 8732
add0 195
law 10134
subst 10132 195 5163 10133 10135
mp 10129 10130 10136
+ 170 6
= 10138 1
s 7
s 8770
= 10141 1
s 9
s 8484
= 10144 195
refl 10143
law 10146
subst 10145 9 8471 8492 10147
= 10141 195
refl 10140
law 10150
subst 10149 7 9 1332 10151
subst 10142 10143 10124 10148 10152
addS 6 1
law 10154
subst 10139 10140 10124 10153 10155
intro 10156
gen 10157
mp 10127 10137 10158
gen 10159
mp 12 10122 10160
intro 10161
+ 0 195
= 10163 195
imp 3 10164
all 10165
+ 0 0
= 10167 0
ind 3
add0 0
law 10170
mp 10168 10169 10171
+ 0 6
= 10173 1
s 2
s 7768
= 10176 195
refl 10175
law 10178
subst 10177 2 1 1332 10179
addS 0 1
law 10181
subst 10174 10175 195 10180 10182
intro 10183
gen 10184
mp 10166 10172 10185
mp 4 10162 10186"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n3) + (n0 * n5)) = ((n2 * n4) + (n0 * n6))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n5 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n5 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n1 + (n6 * n7)) = (n2 + (n6 * n8))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n3) + (n0 * n5)) = ((n2 * n4) + (n0 * n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n5 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n5 * n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n3)) → (∃ n8 : Nat, ((n7 * n8) = n5))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n0))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n1 + (n6 * n7)) = (n2 + (n6 * n8))))))))))))))))) :=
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
