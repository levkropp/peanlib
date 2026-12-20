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
v n4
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
+ 0 6
= 17 5
imp 18 10
all 19
imp 20 10
+ 5 6
= 22 2
imp 21 23
= 22 0
imp 25 10
all 26
imp 27 10
z
= 6 29
imp 28 30
imp 31 10
imp 24 32
imp 33 10
= 7 2
imp 35 10
all 36
imp 37 10
imp 34 38
all 39
imp 16 40
all 41
all 42
all 43"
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
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 17 114
v n5
* 234 5
+ 233 235
+ 17 99
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
* 114 5
+ 99 261
* 114 1
+ 17 263
= 262 264
imp 265 76
all 266
imp 267 76
imp 268 76
all 269
imp 270 76
+ 17 261
+ 99 263
= 272 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 271 280
all 281
all 282
all 283
imp 255 246
all 285
all 286
all 287
all 288
imp 229 225
all 290
all 291
+ 99 17
+ 293 263
= 262 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 301 206
imp 206 301
imp 303 76
imp 302 304
imp 305 76
all 306
all 307
all 308
imp 104 76
= 263 5
imp 311 76
all 312
imp 313 76
hyp
= 238 5
imp 316 76
all 317
imp 318 76
= 1 5
= 25 99
imp 321 76
all 322
imp 323 76
imp 104 92
imp 324 158
imp 326 76
imp 325 327
mp 326 315 315
intro 329
intro 330
mp 328 315 331
intro 332
dne 333
= 115 5
imp 335 76
all 336
imp 337 76
imp 338 76
= 8 114
imp 340 76
all 341
imp 342 76
imp 339 343
spec 173 17 315
spec 344 5 345
mp 310 346 315
mp 324 334 347
refl 1
law 349
subst 320 1 0 348 350
spec 79 99 315
subst 319 0 1 351 352
mp 314 315 353
intro 354
+ 114 17
+ 356 238
= 247 357
imp 358 76
all 359
imp 360 76
imp 361 76
all 362
imp 363 76
imp 364 314
imp 314 364
imp 366 76
imp 365 367
v n6
* 369 5
+ 234 370
+ 234 17
* 369 1
+ 372 373
= 371 374
imp 375 76
all 376
imp 377 76
imp 378 76
all 379
imp 380 76
imp 381 319
imp 319 381
imp 383 76
imp 382 384
imp 385 76
v n7
* 387 5
+ 99 388
* 387 1
+ 293 390
= 389 391
imp 392 76
all 393
imp 394 76
imp 395 76
all 396
imp 397 76
= 373 5
imp 399 76
all 400
imp 401 76
imp 398 402
imp 402 398
imp 404 76
imp 403 405
imp 406 76
all 407
spec 308 99 315
spec 408 17 409
spec 386 1 410
mp 365 315 315
intro 412
intro 413
mp 368 411 414
intro 415
dne 416
+ 17 373
= 371 418
imp 419 76
all 420
imp 421 76
imp 422 76
all 423
imp 424 76
= 1 133
mp 325 315 315
intro 427
intro 428
mp 328 315 429
intro 430
dne 431
mp 104 432 315
refl 25
law 434
subst 426 25 5 433 435
subst 425 5 25 436 315
mp 364 417 437
mp 314 315 438
intro 439
mp 310 355 440
intro 441
dne 442
intro 443
gen 444
intro 445
gen 446
gen 447
gen 448
intro 449
+ 0 263
= 272 451
imp 452 76
all 453
imp 454 76
imp 455 76
all 456
imp 457 76
+ 17 235
+ 0 238
= 459 460
imp 461 76
all 462
imp 463 76
imp 464 76
all 465
imp 466 76
imp 467 314
spec 231 17 315
spec 468 1 469
+ 293 261
+ 99 0
+ 472 263
= 471 473
imp 474 76
all 475
imp 476 76
imp 477 76
all 478
imp 479 76
+ 237 235
+ 17 0
+ 482 238
= 481 483
imp 484 76
all 485
imp 486 76
imp 487 76
all 488
imp 489 76
+ 99 235
= 491 460
imp 492 76
all 493
imp 494 76
imp 495 76
all 496
imp 497 76
imp 490 498
+ 233 370
+ 237 373
= 500 501
imp 502 76
all 503
imp 504 76
imp 505 76
all 506
imp 507 76
+ 114 370
+ 99 373
= 509 510
imp 511 76
all 512
imp 513 76
imp 514 76
all 515
imp 516 76
imp 508 517
all 518
+ 233 388
+ 237 390
= 520 521
imp 522 76
all 523
imp 524 76
imp 525 76
all 526
imp 527 76
+ 114 388
+ 99 390
= 529 530
imp 531 76
all 532
imp 533 76
imp 534 76
all 535
imp 536 76
imp 528 537
all 538
all 539
spec 259 17 315
spec 540 1 541
spec 519 0 542
spec 499 5 543
+ 114 99
+ 545 235
+ 17 238
= 546 547
imp 548 76
all 549
imp 550 76
imp 551 76
all 552
imp 553 76
+ 5 0
= 1 482
add0 5
law 557
refl 555
law 559
subst 556 555 5 558 560
+ 114 238
= 459 562
imp 563 76
all 564
imp 565 76
imp 566 76
all 567
imp 568 76
refl 8
law 570
= 247 547
imp 572 76
all 573
imp 574 76
imp 575 76
all 576
imp 577 76
imp 578 569
+ 99 370
= 580 418
imp 581 76
all 582
imp 583 76
imp 584 76
all 585
imp 586 76
+ 17 370
= 588 510
imp 589 76
all 590
imp 591 76
imp 592 76
all 593
imp 594 76
imp 587 595
all 596
spec 283 17 315
spec 597 5 598
spec 579 8 599
mp 301 600 315
subst 569 8 8 571 601
subst 554 5 555 561 602
mp 480 544 603
mp 458 470 604
intro 605
mp 302 315 606
= 471 273
imp 608 76
all 609
imp 610 76
imp 611 76
all 612
imp 613 76
+ 545 238
= 459 615
imp 616 76
all 617
imp 618 76
imp 619 76
all 620
imp 621 76
imp 554 622
spec 597 8 598
spec 623 5 624
+ 114 0
+ 626 238
= 459 627
imp 628 76
all 629
imp 630 76
imp 631 76
all 632
imp 633 76
imp 498 490
imp 517 508
all 636
imp 537 528
all 638
all 639
spec 288 17 315
spec 640 1 641
spec 637 0 642
spec 635 5 643
imp 314 467
spec 291 17 315
spec 645 1 646
mp 206 647 315
mp 458 644 648
subst 634 8 8 571 649
subst 554 555 5 558 650
mp 614 625 651
intro 652
mp 303 607 653
intro 654
gen 655
gen 656
gen 657
mp 309 450 658
intro 659
= 262 451
imp 661 76
all 662
imp 663 76
imp 664 76
all 665
imp 666 76
* 99 0
+ 17 668
= 669 218
imp 670 76
all 671
imp 672 76
spec 665 0 315
* 17 0
+ 5 675
+ 0 63
= 676 677
spec 671 1 315
= 669 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 684
= 684 1
+ 0 683
spec 3 683 315
= 684 2
* 1 99
= 194 690
spec 59 17 315
spec 691 1 692
refl 677
law 694
subst 689 63 683 693 695
subst 686 687 683 688 696
subst 685 677 683 697 695
subst 682 683 677 698 693
= 1 122
refl 63
law 701
subst 700 63 5 315 702
subst 681 63 677 699 703
= 669 25
mul0 17
law 706
refl 676
law 708
subst 705 675 0 707 709
subst 680 555 5 558 710
subst 680 5 677 704 711
mp 678 679 712
intro 713
mp 673 674 714
intro 715
mp 667 315 716
intro 717
gen 718
mp 228 315 719
intro 720
dne 721
intro 722
gen 723
gen 724
mp 292 660 725
intro 726
+ 99 234
+ 728 370
+ 99 114
+ 730 373
= 729 731
imp 732 76
all 733
imp 734 76
imp 735 76
all 736
imp 737 76
+ 114 369
+ 739 388
+ 114 234
+ 741 390
= 740 742
imp 743 76
all 744
imp 745 76
imp 746 76
all 747
imp 748 76
* 369 17
+ 728 750
= 751 731
imp 752 76
all 753
imp 754 76
spec 747 5 315
spec 753 1 315
= 751 1
+ 17 247
+ 234 750
+ 99 760
= 761 1
+ 17 248
+ 99 509
= 764 1
* 1 234
+ 766 237
+ 730 370
= 1 768
= 768 1
+ 237 766
* 5 369
+ 730 772
= 773 1
+ 766 99
+ 17 775
+ 772 1
+ 99 777
+ 772 100
= 778 779
+ 114 8
+ 5 115
= 781 782
all 783
spec 34 17 315
spec 784 766 785
spec 780 99 786
+ 99 766
+ 17 788
+ 114 772
+ 99 790
= 791 100
+ 1 114
= 115 793
spec 15 99 315
spec 794 766 795
refl 789
law 797
subst 792 788 775 796 798
+ 730 1
+ 99 115
= 800 801
+ 114 5
+ 803 1
= 804 781
all 805
spec 23 17 315
spec 806 99 807
spec 802 766 808
subst 774 789 776 799 809
subst 774 776 767 787 810
= 768 800
* 1 369
= 373 813
spec 59 234 315
spec 814 1 815
refl 239
law 817
subst 812 238 766 816 818
subst 770 771 767 811 819
subst 769 239 767 820 818
= 764 100
= 509 1
= 509 115
refl 248
law 825
subst 824 238 766 816 826
subst 823 788 775 796 827
refl 763
law 829
subst 822 248 775 828 830
subst 765 776 767 787 831
subst 765 767 239 821 832
= 761 100
refl 759
law 835
subst 834 247 248 315 836
subst 762 763 239 833 837
* 5 234
+ 839 233
= 1 761
+ 839 114
+ 17 842
* 17 369
+ 844 1
+ 99 845
+ 844 100
= 846 847
spec 784 839 785
spec 848 114 849
= 760 1
+ 114 839
+ 234 1
+ 1 234
= 853 854
spec 15 114 315
spec 855 839 856
= 760 853
spec 814 5 815
refl 247
law 860
subst 858 235 839 859 861
subst 851 852 842 857 862
subst 834 247 842 863 836
subst 762 843 840 850 864
subst 841 759 840 865 836
+ 233 839
+ 728 844
= 868 1
+ 17 852
+ 234 844
+ 99 871
= 872 100
refl 870
law 874
subst 873 852 842 857 875
+ 728 1
+ 99 853
= 877 878
spec 806 114 807
spec 879 839 880
subst 869 870 843 876 881
subst 869 843 840 850 882
= 751 877
refl 236
law 885
subst 884 235 839 859 886
subst 758 867 840 883 887
subst 758 840 759 866 888
subst 758 759 239 838 889
mp 240 757 890
intro 891
mp 755 756 892
intro 893
mp 749 315 894
intro 895
gen 896
mp 251 315 897
intro 898
dne 899
mp 738 315 900
intro 901
gen 902
mp 254 315 903
intro 904
dne 905
intro 906
gen 907
gen 908
gen 909
gen 910
mp 289 727 911
intro 912
= 491 562
imp 914 76
all 915
imp 916 76
imp 917 76
all 918
imp 919 76
+ 234 373
= 509 921
imp 922 76
all 923
imp 924 76
imp 925 76
all 926
imp 927 76
spec 926 1 315
= 264 262
spec 915 5 315
* 234 17
+ 114 932
= 1 933
refl 262
law 935
subst 934 262 264 315 936
mp 930 931 937
intro 938
mp 917 929 939
intro 940
mp 928 315 941
intro 942
gen 943
mp 267 315 944
intro 945
dne 946
mp 920 315 947
intro 948
gen 949
mp 270 315 950
intro 951
dne 952
intro 953
gen 954
gen 955
gen 956
mp 284 913 957
intro 958
+ 114 373
= 371 960
imp 961 76
all 962
imp 963 76
imp 964 76
all 965
imp 966 76
+ 369 388
+ 234 390
= 968 969
imp 970 76
all 971
imp 972 76
imp 973 76
all 974
imp 975 76
= 760 960
imp 977 76
all 978
imp 979 76
spec 974 5 315
spec 978 1 315
= 759 763
+ 1 760
+ 1 509
= 984 985
= 760 509
imp 986 987
* 387 99
+ 369 989
+ 1 990
= 991 13
= 990 5
imp 992 993
all 994
spec 46 247 315
spec 995 248 996
spec 988 17 997
= 1 764
subst 999 763 767 832 830
subst 770 767 763 1000 820
subst 758 239 763 1001 315
= 1 751
subst 1003 236 840 888 886
subst 762 840 236 1004 865
subst 762 236 763 1002 1005
mp 983 998 1006
mp 249 982 1007
intro 1008
mp 980 981 1009
intro 1010
mp 976 315 1011
intro 1012
gen 1013
mp 242 315 1014
intro 1015
dne 1016
mp 967 315 1017
intro 1018
gen 1019
mp 245 315 1020
intro 1021
dne 1022
intro 1023
gen 1024
gen 1025
gen 1026
gen 1027
mp 260 959 1028
intro 1029
= 263 99
imp 1031 76
all 1032
imp 1033 76
+ 99 120
= 263 1035
imp 1036 76
all 1037
imp 1038 76
= 263 120
imp 1040 76
all 1041
imp 1042 76
= 238 803
imp 1044 76
all 1045
imp 1046 76
= 238 114
imp 1048 76
all 1049
imp 1050 76
imp 1047 1051
imp 319 1052
= 373 18
imp 1054 76
all 1055
imp 1056 76
= 373 17
imp 1058 76
all 1059
imp 1060 76
imp 1057 1061
imp 402 1062
all 1063
spec 215 99 315
spec 1064 17 1065
spec 1053 122 1066
= 122 122
spec 1041 5 315
refl 122
law 1070
mp 1068 1069 1071
intro 1072
mp 1043 1067 1073
= 194 217
spec 1037 1 315
= 261 1
= 1 1035
refl 217
law 1079
subst 1078 217 218 315 1080
+ 0 261
= 1 1082
= 1082 1
+ 0 690
spec 3 690 315
= 1082 2
* 1 114
= 263 1088
spec 59 99 315
spec 1089 1 1090
refl 218
law 1092
subst 1087 194 690 1091 1093
subst 1084 1085 690 1086 1094
subst 1083 218 690 1095 1093
subst 1077 690 218 1096 1091
subst 1077 218 217 1081 1097
mp 1075 1076 1098
intro 1099
mp 1039 1074 1100
mp 1034 315 1101
intro 1102
gen 1103
mp 221 315 1104
intro 1105
dne 1106
mp 198 315 1107
intro 1108
gen 1109
mp 224 315 1110
intro 1111
dne 1112
intro 1113
gen 1114
gen 1115
mp 232 1030 1116
intro 1117
+ 5 17
= 194 1119
imp 1120 76
all 1121
imp 1122 76
= 263 17
imp 1124 76
all 1125
imp 1126 76
= 263 18
imp 1128 76
all 1129
imp 1130 76
imp 1131 314
imp 1127 1132
= 238 17
imp 1134 76
all 1135
imp 1136 76
= 238 18
imp 1138 76
all 1139
imp 1140 76
imp 1141 319
imp 1137 1142
all 1143
spec 210 17 315
spec 1144 1 1145
spec 1133 5 1146
mp 206 1147 315
= 25 42
spec 15 5 315
spec 1149 1 1150
subst 314 8 13 1151 315
mp 1123 1148 1152
intro 1153
intro 1154
gen 1155
gen 1156
gen 1157
mp 216 1118 1158
intro 1159
= 263 293
imp 1161 76
all 1162
= 238 99
imp 1164 76
all 1165
imp 1166 76
+ 545 1
= 1168 114
imp 1169 76
all 1170
imp 1171 76
= 17 0
= 1 99
refl 17
law 1175
subst 1174 17 0 315 1176
spec 79 114 315
subst 402 0 17 1177 1178
intro 1179
= 100 0
imp 1181 76
all 1182
imp 1183 76
spec 192 17 315
+ 0 114
= 800 1186
imp 1187 76
all 1188
imp 1189 76
+ 0 5
= 804 1191
imp 1192 76
all 1193
imp 1194 76
= 115 0
imp 1196 76
all 1197
imp 1198 76
imp 1195 1199
+ 234 5
+ 1201 1
= 1202 18
imp 1203 76
all 1204
imp 1205 76
= 853 17
imp 1207 76
all 1208
imp 1209 76
imp 1206 1210
all 1211
spec 141 17 315
spec 1212 0 1213
spec 1200 99 1214
= 1168 1186
imp 1216 76
all 1217
imp 1218 76
= 800 545
imp 1220 76
all 1221
imp 1222 76
+ 741 1
+ 234 114
= 1224 1225
imp 1226 76
all 1227
imp 1228 76
+ 1225 1
= 1230 5
imp 1231 76
all 1232
imp 1233 76
= 1224 5
imp 1235 76
all 1236
imp 1237 76
imp 1234 1238
imp 1229 1239
+ 0 99
+ 234 369
+ 1242 1
= 1243 17
imp 1244 76
all 1245
imp 1246 76
= 1243 5
imp 1248 76
all 1249
imp 1250 76
imp 95 1251
imp 1247 1252
all 1253
spec 112 237 315
spec 1254 293 1255
spec 1240 1241 1256
= 237 293
= 730 1
imp 1259 1238
spec 97 237 315
spec 1260 293 1261
= 1 545
spec 794 17 795
refl 293
law 1265
subst 1263 293 237 1264 1266
mp 1258 1262 1267
mp 1223 1257 1268
= 115 1186
imp 1270 76
all 1271
imp 1272 76
= 1230 234
imp 1274 76
all 1275
imp 1276 76
= 853 5
imp 1278 76
all 1279
imp 1280 76
imp 1281 1234
imp 1277 1282
+ 369 234
+ 1284 1
= 1285 17
imp 1286 76
all 1287
imp 1288 76
= 1285 5
imp 1290 76
all 1291
imp 1292 76
imp 95 1293
imp 1289 1294
all 1295
spec 112 293 315
spec 1296 99 1297
spec 1283 1241 1298
mp 1172 1299 315
= 99 1241
= 114 1
imp 1302 1281
spec 97 99 315
spec 1303 1241 1304
= 1 1186
spec 3 99 315
refl 1241
law 1308
subst 1306 1241 99 1307 1309
mp 1301 1305 1310
mp 1273 1300 1311
mp 1219 1269 1312
mp 1190 1215 1313
mp 1184 1185 1314
mp 1173 1180 1315
intro 1316
+ 235 1
= 1318 114
imp 1319 76
all 1320
imp 1321 76
= 1168 235
imp 1323 76
all 1324
imp 1325 76
= 1230 750
imp 1327 76
all 1328
imp 1329 76
+ 750 1
= 1331 5
imp 1332 76
all 1333
imp 1334 76
imp 1335 1234
imp 1330 1336
spec 1296 263 1297
spec 1337 99 1338
= 293 263
= 545 1
imp 1341 1234
spec 97 293 315
spec 1342 263 1343
= 1 235
refl 263
law 1346
subst 1345 263 293 315 1347
mp 1340 1344 1348
mp 1326 1339 1349
+ 932 1
= 1351 114
imp 1352 76
all 1353
imp 1354 76
= 1318 932
imp 1356 76
all 1357
imp 1358 76
* 369 99
= 1331 1360
imp 1361 76
all 1362
imp 1363 76
+ 1360 1
= 1365 5
imp 1366 76
all 1367
imp 1368 76
imp 1369 1335
imp 1364 1370
+ 989 1
= 1372 17
imp 1373 76
all 1374
imp 1375 76
= 1372 5
imp 1377 76
all 1378
imp 1379 76
imp 95 1380
imp 1376 1381
all 1382
spec 112 263 315
spec 1383 261 1384
spec 1371 99 1385
= 853 234
imp 1387 76
all 1388
imp 1389 76
+ 369 1
= 1391 369
imp 1392 76
all 1393
imp 1394 76
= 1331 370
imp 1396 76
all 1397
imp 1398 76
imp 95 1399
imp 1395 1400
+ 387 1
= 1402 387
imp 1403 76
all 1404
imp 1405 76
* 387 17
+ 1407 1
= 1408 388
imp 1409 76
all 1410
imp 1411 76
imp 95 1412
imp 1406 1413
all 1414
v n8
+ 1416 1
= 1417 99
imp 1418 76
all 1419
imp 1420 76
* 1416 17
+ 1422 1
= 1423 122
imp 1424 76
all 1425
imp 1426 76
imp 95 1427
imp 1421 1428
all 1429
all 1430
spec 131 114 315
spec 1431 114 1432
spec 1415 1 1433
spec 1401 5 1434
spec 84 114 315
mp 1390 1435 1436
imp 108 76
= 8 99
imp 1439 76
all 1440
imp 1441 76
imp 1438 1442
spec 173 5 315
spec 1443 1 1444
mp 167 1445 315
mp 171 1437 1446
mp 1359 1386 1447
= 261 99
= 932 1
imp 1450 1369
spec 97 261 315
spec 1451 99 1452
mp 1449 1453 315
mp 1355 1448 1454
mp 1322 1350 1455
mp 1172 1317 1456
mp 1167 315 1457
intro 1458
= 373 114
imp 1460 76
all 1461
imp 1462 76
spec 1461 1 315
= 562 545
+ 1 370
= 1466 793
= 370 114
imp 1467 1468
+ 1 1407
= 1470 13
= 1407 5
imp 1471 1472
all 1473
spec 46 238 315
spec 1474 99 1475
spec 1469 114 1476
= 371 1
+ 932 238
+ 1360 370
= 1480 1
* 234 25
* 369 133
= 1483 1
= 1483 373
refl 1482
law 1486
subst 1485 25 5 315 1487
subst 1484 235 545 315 1488
= 1 1483
* 369 100
+ 1360 373
= 1491 1492
* 387 8
+ 388 390
= 1494 1495
all 1496
spec 67 234 315
spec 1497 17 1498
spec 1493 1 1499
subst 1490 1482 1479 1500 1487
subst 1481 1482 545 1489 1501
= 371 1466
= 1 1360
refl 932
law 1505
subst 1504 932 114 315 1506
refl 562
law 1508
subst 1503 114 932 1507 1509
subst 1478 1479 545 1502 1510
mp 1465 1477 1511
mp 1164 1464 1512
intro 1513
mp 1463 315 1514
intro 1515
gen 1516
mp 94 315 1517
intro 1518
dne 1519
mp 1167 315 1520
intro 1521
mp 167 1459 1522
intro 1523
dne 1524
mp 1167 315 1525
intro 1526
gen 1527
mp 1163 315 1528
intro 1529
dne 1530
mp 1127 315 1531
intro 1532
gen 1533
mp 197 315 1534
intro 1535
dne 1536
intro 1537
intro 1538
gen 1539
gen 1540
gen 1541
mp 211 1160 1542
intro 1543
spec 186 1 315
spec 185 0 1545
mp 191 1546 315
spec 89 1 315
mp 89 1547 1548
intro 1549
gen 1550
mp 193 1544 1551
intro 1552
= 144 17
imp 1554 76
all 1555
imp 1556 76
spec 156 5 315
s 99
+ 1559 1
= 1560 17
imp 1561 76
all 1562
imp 1563 76
= 1560 5
imp 1565 76
all 1566
imp 1567 76
imp 95 1568
imp 1564 1569
s 114
+ 1571 1
= 1572 17
imp 1573 76
all 1574
imp 1575 76
= 1572 5
imp 1577 76
all 1578
imp 1579 76
imp 95 1580
imp 1576 1581
all 1582
spec 112 6 315
spec 1583 1 1584
spec 1570 5 1585
imp 681 76
imp 1587 1568
imp 108 1588
spec 182 5 315
spec 1589 1 1590
mp 95 1591 315
mp 175 1592 315
mp 179 1586 1593
mp 171 1594 315
mp 1557 1558 1595
intro 1596
dne 1597
intro 1598
intro 1599
gen 1600
gen 1601
mp 187 1553 1602
intro 1603
spec 165 1 315
mp 159 1605 315
= 1572 99
imp 1607 76
all 1608
imp 1609 76
spec 1608 1 315
+ 1571 5
= 1612 1
= 1 356
refl 133
law 1615
subst 1614 133 17 315 1616
subst 1174 17 133 1617 1176
= 1612 115
= 1 17
refl 5
law 1621
subst 1620 5 160 315 1622
s 0
+ 1 99
+ 1624 1625
+ 99 160
+ 114 6
= 1 1628
= 1628 1
+ 1624 1
+ 99 1631
+ 1624 5
+ 114 1633
= 1634 1
+ 1624 100
+ 1624 803
= 1637 1631
spec 794 1 795
refl 1636
law 1640
subst 1638 100 1625 1639 1641
+ 114 1631
+ 1624 115
= 1643 1644
+ 234 8
+ 5 853
= 1646 1647
all 1648
spec 34 99 315
spec 1649 1624 1650
spec 1645 1 1651
subst 1635 1636 1626 1642 1652
= 1628 115
= 6 1
+ 1 1624
spec 15 1 315
spec 14 1624 1657
+ 5 1624
= 1 1659
= 1659 1
+ 1 0
s 1662
s 555
= 1664 160
add0 1
law 1666
refl 1663
law 1668
subst 1665 1662 1 1667 1669
addS 1 0
law 1671
subst 1661 1663 160 1670 1672
refl 1656
law 1674
subst 1660 1656 160 1673 1675
subst 1655 1656 1631 1658 1676
refl 1627
law 1678
subst 1654 160 1631 1677 1679
subst 1630 1632 1626 1653 1680
subst 1629 1627 1626 1681 1679
+ 1624 99
+ 1683 1
+ 1624 114
+ 1685 5
= 1686 1
+ 1685 1
= 1688 1644
+ 1633 1
+ 1624 8
= 1690 1691
all 1692
spec 23 1624 315
spec 1693 99 1694
spec 1689 1 1695
subst 1687 1636 1626 1642 1696
= 1612 13
= 1571 1
+ 99 1624
spec 794 1624 795
+ 114 1624
= 1 1702
= 1702 1
s 472
s 626
= 1706 160
add0 99
law 1708
refl 1705
law 1710
subst 1707 472 99 1709 1711
addS 99 0
law 1713
subst 1704 1705 1559 1712 1714
refl 1700
law 1716
subst 1703 1700 1559 1715 1717
subst 1699 1700 1683 1701 1718
refl 1560
law 1720
subst 1698 1559 1683 1719 1721
subst 1613 1684 1626 1697 1722
subst 1613 1626 1627 1682 1723
subst 1619 160 5 1623 1724
subst 1613 133 17 1618 1725
mp 1561 1611 1726
intro 1727
mp 1610 315 1728
intro 1729
gen 1730
mp 163 1606 1731
intro 1732
dne 1733
mp 1564 315 1734
intro 1735
= 99 1
= 99 100
subst 320 1 0 315 350
= 1 472
add0 17
law 1741
refl 482
law 1743
subst 1740 482 17 1742 1744
subst 1738 0 1 1739 1745
subst 1737 25 5 315 1746
mp 37 315 1747
intro 1748
dne 1749
mp 1564 315 1750
intro 1751
mp 159 1736 1752
intro 1753
dne 1754
mp 1564 315 1755
intro 1756
gen 1757
mp 94 315 1758
intro 1759
dne 1760
intro 1761
intro 1762
gen 1763
gen 1764
mp 183 1604 1765
intro 1766
imp 179 76
= 8 143
imp 1769 76
all 1770
imp 1771 76
imp 1768 1772
all 1773
imp 173 1774
all 1775
imp 89 76
imp 1777 191
all 1778
ind 173
mp 89 315 1548
intro 1781
dne 1782
intro 1783
gen 1784
mp 1779 1780 1785
= 25 1559
imp 1787 76
all 1788
imp 1789 76
= 8 1571
imp 1791 76
all 1792
imp 1793 76
spec 150 1 315
spec 149 17 1795
spec 344 1 315
= 1572 6
imp 1798 76
all 1799
imp 1800 76
imp 338 1801
spec 150 17 315
spec 1802 1 1803
mp 108 1804 315
subst 1580 160 5 1623 1805
mp 1564 315 1806
intro 1807
mp 1438 1797 1808
mp 1442 1796 1809
subst 1794 160 5 1623 1810
mp 1790 315 1811
intro 1812
gen 1813
mp 163 1606 1814
intro 1815
dne 1816
mp 1772 315 1817
intro 1818
= 8 1559
imp 1820 76
all 1821
imp 1822 76
spec 89 6 315
subst 1823 0 1 1739 1824
mp 1772 315 1825
intro 1826
mp 159 1819 1827
intro 1828
dne 1829
intro 1830
gen 1831
intro 1832
gen 1833
mp 1776 1786 1834
mp 174 1767 1835
intro 1836
= 160 0
imp 1838 76
= 6 160
imp 1840 76
all 1841
imp 1842 76
imp 1839 1843
imp 165 1844
all 1845
= 0 0
imp 1847 76
= 0 160
imp 1849 76
all 1850
imp 1851 76
imp 1848 1852
ind 165
refl 0
law 1855
mp 1847 315 1856
intro 1857
dne 1858
intro 1859
mp 1853 1854 1860
= 160 160
spec 1841 1 315
refl 160
law 1864
mp 1862 1863 1865
intro 1866
intro 1867
intro 1868
gen 1869
mp 1846 1861 1870
mp 166 1837 1871
intro 1872
nz 1
law 1874
+ 5 160
= 1876 555
+ 1 6
= 1878 1662
= 6 0
imp 1879 1880
+ 1 143
= 1882 13
= 143 5
imp 1883 1884
all 1885
spec 46 160 315
spec 1886 0 1887
spec 1881 5 1888
+ 17 6
= 1890 1
+ 143 5
= 1892 1
subst 1893 5 555 561 315
+ 1624 13
= 1 1892
+ 1624 17
+ 1897 5
= 1898 1
+ 1624 18
= 1900 1631
refl 1691
law 1902
subst 1901 8 13 1151 1903
+ 1897 1
+ 1624 25
= 1905 1906
spec 1693 5 1694
spec 1907 1 1908
subst 1899 1691 1895 1904 1909
= 1892 13
= 143 1
spec 1149 1624 1150
+ 17 1624
= 1 1914
= 1914 1
s 482
= 1917 160
refl 1664
law 1919
subst 1918 555 5 558 1920
addS 5 0
law 1922
subst 1916 1664 6 1921 1923
refl 1659
law 1925
subst 1915 1659 6 1924 1926
subst 1912 1659 1633 1913 1927
refl 7
law 1929
subst 1911 6 1633 1928 1930
subst 1893 1690 1895 1910 1931
subst 1896 7 1895 1932 1930
+ 5 1631
+ 17 1633
= 1935 1
+ 17 1631
= 1937 1906
+ 99 8
+ 5 100
= 1939 1940
all 1941
spec 34 5 315
spec 1942 1624 1943
spec 1938 1 1944
subst 1936 1691 1895 1904 1945
= 1890 25
refl 1876
law 1948
subst 1947 160 1631 1677 1949
subst 1891 1934 1895 1946 1950
subst 1891 1895 7 1933 1951
subst 1891 7 555 1894 1952
mp 1877 1889 1953
mp 1838 1875 1954
mp 76 315 1955
intro 1956
gen 1957
mp 154 315 1958
intro 1959
dne 1960
intro 1961
gen 1962
mp 157 1873 1963
intro 1964
= 1560 143
imp 1966 76
all 1967
imp 1968 76
spec 1967 1 315
+ 1559 5
= 1971 160
subst 426 25 5 315 435
subst 1620 5 25 1973 1622
= 1971 1
+ 1624 42
s 25
s 133
= 1 1978
= 1978 1
+ 42 1624
+ 5 99
+ 1982 1624
= 1983 1
+ 1 1897
= 1934 1691
spec 34 1 315
spec 33 1624 1987
spec 1986 17 1988
+ 1 1914
+ 5 1700
= 1991 8
= 100 1625
spec 15 17 315
spec 1993 1624 1994
refl 1990
law 1996
subst 1992 1914 1897 1995 1997
+ 1982 1
= 1999 1940
spec 23 1 315
spec 22 17 2001
spec 2000 1624 2002
subst 1984 1990 1985 1998 2003
subst 1984 1985 1976 1989 2004
s 42
= 1 1983
+ 42 0
s 2008
+ 1982 0
s 2010
= 2011 160
add0 42
law 2013
refl 2009
law 2015
subst 2012 2008 42 2014 2016
addS 42 0
law 2018
subst 1984 2009 2006 2017 2019
refl 1981
law 2021
subst 2007 1981 2006 2020 2022
= 1978 160
spec 1993 1 1994
refl 1977
law 2026
subst 2024 25 42 2025 2027
subst 1980 2006 1981 2023 2028
subst 1980 1981 1976 2005 2029
subst 1979 1977 1976 2030 2027
+ 1683 5
= 2032 1
+ 1624 133
= 2034 1631
refl 1906
law 2036
subst 2035 25 42 2025 2037
= 1684 1636
spec 1693 17 1694
spec 2039 1 2040
subst 2033 1906 1976 2038 2041
= 1971 13
= 1559 1
= 1 1700
= 1700 1
= 1705 160
refl 1917
law 2048
subst 2047 482 17 1742 2049
addS 17 0
law 2051
subst 2046 1917 143 2050 2052
refl 1914
law 2054
subst 2045 1914 143 2053 2055
subst 2044 1914 1897 1995 2056
refl 144
law 2058
subst 2043 143 1897 2057 2059
subst 1975 1905 1976 2042 2060
subst 1975 1976 1977 2031 2061
subst 1972 25 5 1974 2062
mp 145 1970 2063
intro 2064
mp 1969 315 2065
intro 2066
gen 2067
mp 94 315 2068
intro 2069
dne 2070
intro 2071
gen 2072
gen 2073
mp 151 1965 2074
intro 2075
spec 117 1 315
+ 100 5
= 2078 18
= 804 100
= 803 99
imp 2080 2081
+ 372 1
= 2083 8
= 372 5
imp 2084 2085
all 2086
spec 40 100 315
spec 2087 17 2088
spec 2082 5 2089
+ 803 17
= 2091 1
+ 1 1982
+ 356 5
= 1 2094
= 2094 1
+ 233 5
= 2097 1
+ 5 1625
spec 1942 1 1943
spec 32 99 2100
+ 17 803
= 2102 25
refl 1940
law 2104
subst 2103 100 1625 1639 2105
+ 233 1
+ 17 115
= 2107 2108
= 134 1939
all 2110
spec 23 5 315
spec 2111 99 2112
spec 2109 1 2113
subst 2098 1940 2099 2106 2114
subst 2098 2099 2093 2101 2115
= 2094 13
spec 794 5 795
refl 134
law 2119
subst 2117 133 1982 2118 2120
subst 2096 1999 2093 2116 2121
subst 2095 134 2093 2122 2120
+ 1625 5
+ 5 114
+ 2125 17
= 2126 1
+ 1 133
+ 5 356
= 2129 8
refl 2128
law 2131
subst 2130 133 1982 2118 2132
+ 2125 1
= 2134 782
spec 22 99 2001
spec 2135 5 2136
subst 2127 2128 2093 2133 2137
= 2091 42
refl 2078
law 2140
subst 2139 100 1625 1639 2141
subst 2092 2124 2093 2138 2142
subst 2092 2093 134 2123 2143
subst 2092 134 18 315 2144
mp 2079 2090 2145
mp 101 2077 2146
intro 2147
mp 119 315 2148
intro 2149
gen 2150
mp 137 315 2151
intro 2152
dne 2153
intro 2154
gen 2155
gen 2156
gen 2157
mp 142 2076 2158
intro 2159
* 234 99
+ 2161 1
= 2162 120
imp 2163 76
all 2164
imp 2165 76
* 369 114
+ 2167 1
= 2168 2161
imp 2169 76
all 2170
imp 2171 76
* 5 99
+ 2173 263
+ 2161 2174
= 2175 120
spec 2170 2174 315
* 17 114
+ 2178 57
+ 2167 2179
= 2180 690
= 1 234
+ 369 17
= 1 2183
refl 1201
law 2185
subst 2184 1201 114 315 2186
refl 114
law 2188
subst 2182 114 1201 2187 2189
* 2183 5
+ 2178 2191
+ 2167 2192
* 2183 1
= 2193 2194
= 1 803
refl 100
law 2197
subst 2196 100 17 315 2198
subst 1174 17 100 2199 1176
= 2193 1
* 99 234
+ 2173 2202
+ 766 2203
+ 57 2204
* 1201 100
* 2183 803
= 1 2207
= 2207 1
+ 5 234
* 2210 1625
+ 17 369
* 2212 2125
= 2213 1
+ 57 2173
+ 766 2202
+ 2215 2216
* 5 17
+ 2218 2178
* 114 369
+ 772 2220
+ 2219 2221
= 2222 1
+ 2173 2216
+ 57 2224
+ 2178 2221
+ 2218 2226
+ 2218 1
= 2227 2228
+ 2178 777
+ 2178 1
+ 772 2231
= 2230 2232
+ 2202 8
+ 2202 1
+ 5 2235
= 2234 2236
all 2237
spec 34 2173 315
spec 2238 766 2239
spec 2233 2202 2240
refl 2225
law 2242
subst 2229 2224 2204 2241 2243
+ 2219 1
+ 2218 2231
= 2245 2246
* 17 99
+ 2248 5
+ 2249 1
+ 2248 8
= 2250 2251
all 2252
spec 23 57 315
spec 2253 2173 2254
spec 2247 2216 2255
subst 2223 2225 2205 2244 2256
* 5 1625
* 234 1625
+ 2258 2259
* 17 2125
* 369 2125
+ 2261 2262
= 2263 1
+ 2215 2259
+ 2219 2262
= 2266 2245
= 2262 1
+ 238 2161
+ 370 2167
= 2270 1
+ 766 2161
+ 772 2167
= 2273 777
spec 814 99 815
refl 2272
law 2276
subst 2274 2161 2202 2275 2277
+ 1 2167
= 2270 2279
refl 2269
law 2281
subst 2280 238 766 816 2282
subst 2271 2272 2216 2278 2283
* 369 8
+ 370 373
= 2285 2286
spec 1497 1 1498
spec 2287 99 2288
subst 2268 2269 2216 2284 2289
refl 2265
law 2291
subst 2267 2259 2216 2290 2292
+ 1 2262
= 2263 2294
= 2261 1
+ 52 2173
+ 62 2178
+ 1 2178
= 2298 2299
= 63 683
spec 59 5 315
spec 2301 1 2302
refl 2297
law 2304
subst 2300 52 57 2303 2305
* 99 8
+ 122 194
= 2307 2308
all 2309
spec 67 5 315
spec 2310 1 2311
spec 65 99 2312
subst 2296 2297 2215 2306 2313
refl 2260
law 2315
subst 2295 2258 2215 2314 2316
subst 2264 2265 2217 2293 2317
* 2212 1
+ 63 373
= 2319 2320
* 133 1
+ 194 52
= 2322 2323
all 2324
spec 73 5 315
spec 2325 234 2326
spec 2321 1625 2327
subst 2214 2260 2217 2318 2328
subst 2214 2217 2205 2257 2329
* 2210 100
* 2212 803
= 2332 2319
refl 2331
law 2334
subst 2333 100 1625 1639 2335
* 1 803
= 2207 2337
+ 1 369
= 1391 2339
spec 15 234 315
spec 2340 5 2341
refl 2206
law 2343
subst 2338 1201 2210 2342 2344
subst 2209 2331 2211 2336 2345
subst 2209 2211 2205 2330 2346
subst 2208 2206 2205 2347 2344
+ 766 2173
+ 57 2349
+ 2202 2350
+ 772 2178
+ 2218 2352
+ 2220 2353
= 2354 1
+ 2202 2349
+ 57 2356
+ 2220 2352
+ 2218 2358
= 2359 2228
= 2358 1
+ 2202 2173
+ 766 2362
+ 2220 2178
+ 772 2364
= 2365 777
+ 2220 1
+ 1 2220
= 2367 2368
spec 15 2202 315
spec 2369 2173 2370
refl 2363
law 2372
subst 2366 2362 2203 2371 2373
+ 2220 777
+ 772 2367
= 2375 2376
* 234 387
+ 2378 8
+ 2378 1
+ 5 2380
= 2379 2381
all 2382
spec 34 2202 315
spec 2383 766 2384
spec 2377 2173 2385
subst 2361 2363 2204 2374 2386
refl 2357
law 2388
subst 2360 2356 2204 2387 2389
+ 2220 2228
+ 2218 2367
= 2391 2392
spec 2383 57 2384
spec 2393 2349 2394
subst 2355 2357 2205 2390 2395
* 1201 1
+ 2173 2397
+ 2202 2398
+ 2220 2192
= 2400 2367
= 2192 1
+ 57 766
+ 2173 2403
+ 2218 772
+ 2178 2405
= 2406 1
+ 2173 766
+ 57 2408
+ 2178 772
+ 2218 2410
= 2411 2228
= 2231 2299
spec 15 2173 315
spec 2413 766 2414
refl 2409
law 2416
subst 2412 2408 2349 2415 2417
+ 2178 2228
= 2419 2246
spec 2238 57 2239
spec 2420 766 2421
subst 2407 2409 2350 2418 2422
= 2192 2231
= 2191 1
* 2210 1
* 2212 5
= 2427 1
+ 52 238
+ 62 370
= 2430 1
+ 57 238
+ 2218 370
= 2433 2228
refl 2432
law 2435
subst 2434 238 766 816 2436
= 2430 1466
refl 2429
law 2439
subst 2438 52 57 2303 2440
subst 2431 2432 2403 2437 2441
spec 2321 1 2327
subst 2428 2429 2403 2442 2443
= 2191 57
refl 2397
law 2446
subst 2445 1201 2210 2342 2447
subst 2425 2426 2403 2444 2448
refl 2398
law 2450
subst 2424 2397 2403 2449 2451
subst 2402 2404 2350 2423 2452
refl 2399
law 2454
subst 2401 2398 2350 2453 2455
+ 1 2192
= 2193 2457
+ 2161 2398
refl 2459
law 2460
subst 2458 2161 2202 2275 2461
subst 2201 2399 2351 2456 2462
subst 2201 2351 2205 2396 2463
subst 2201 2205 2206 2348 2464
subst 2195 100 17 2200 2465
subst 2181 1201 114 2190 2466
mp 2176 2177 2467
intro 2468
mp 2172 315 2469
intro 2470
gen 2471
mp 103 315 2472
intro 2473
dne 2474
mp 2166 315 2475
intro 2476
gen 2477
mp 118 315 2478
intro 2479
dne 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
gen 2486
mp 132 2160 2487
intro 2488
= 115 17
imp 2490 76
all 2491
imp 2492 76
= 853 99
imp 2494 76
all 2495
imp 2496 76
= 781 17
spec 2495 8 315
+ 234 18
= 2500 1
= 2500 13
= 1 114
= 1 372
refl 803
law 2505
subst 2504 803 99 315 2506
refl 99
law 2508
subst 2503 99 803 2507 2509
+ 1 2125
+ 372 5
= 1 2512
= 2512 1
+ 17 234
+ 2515 5
= 2516 1
+ 5 793
spec 32 114 2100
+ 17 1201
= 2520 25
spec 855 1 856
refl 782
law 2523
subst 2521 115 793 2522 2524
+ 2515 1
+ 17 853
= 2526 2527
spec 2111 114 2112
spec 2528 1 2529
subst 2517 782 2518 2525 2530
subst 2517 2518 2511 2519 2531
= 2512 13
spec 855 5 856
refl 804
law 2535
subst 2533 803 2125 2534 2536
subst 2514 2134 2511 2532 2537
subst 2513 804 2511 2538 2536
+ 114 13
+ 234 1119
= 2541 1
+ 1 803
+ 5 372
= 2544 8
refl 2543
law 2546
subst 2545 803 2125 2534 2547
+ 369 8
+ 5 1391
= 2549 2550
all 2551
spec 34 114 315
spec 2552 1 2553
spec 1648 5 2554
subst 2542 2543 2511 2548 2555
= 2500 853
refl 781
law 2558
subst 2557 8 13 1151 2559
subst 2501 2540 2511 2556 2560
subst 2501 2511 804 2539 2561
subst 2502 803 99 2510 2562
subst 2501 100 17 2200 2563
mp 2498 2499 2564
intro 2565
mp 2497 315 2566
intro 2567
gen 2568
mp 103 315 2569
intro 2570
dne 2571
mp 2493 315 2572
intro 2573
gen 2574
mp 103 315 2575
intro 2576
dne 2577
intro 2578
intro 2579
gen 2580
gen 2581
gen 2582
mp 113 2489 2583
intro 2584
= 555 1
spec 93 0 315
= 482 1
subst 2588 5 1 315 558
mp 2586 2587 2589
intro 2590
intro 2591
gen 2592
gen 2593
mp 98 2585 2594
intro 2595
spec 87 1 315
spec 3 1 315
mp 3 2597 2598
intro 2599
gen 2600
mp 90 2596 2601
intro 2602
= 1662 1
spec 82 0 315
mp 2604 2605 1667
intro 2606
gen 2607
mp 85 2603 2608
intro 2609
* 1 0
= 2611 0
spec 77 0 315
mul0 1
law 2614
mp 2612 2613 2615
intro 2616
gen 2617
mp 80 2610 2618
intro 2619
* 293 5
= 2621 1
* 1 18
* 5 293
= 2624 1
+ 683 57
+ 2173 2218
= 2627 1
+ 63 57
+ 122 2218
+ 122 1
= 2630 2631
spec 59 1 315
spec 58 5 2633
refl 2629
law 2635
subst 2632 57 52 2634 2636
+ 1 2218
= 2627 2638
spec 58 17 2633
refl 2626
law 2641
subst 2639 683 63 2640 2642
subst 2628 2629 70 2637 2643
* 5 100
+ 2173 52
= 2645 2646
spec 67 1 315
spec 66 17 2648
spec 2647 5 2649
subst 2625 2626 70 2644 2650
* 293 1
* 1 293
= 2652 2653
spec 59 18 315
spec 2654 1 2655
subst 2622 2623 70 2651 2656
gen 2657
gen 2658
gen 2659
mp 74 2620 2660
intro 2661
* 17 1876
* 17 160
+ 62 2664
= 2663 2665
imp 65 2666
all 2667
* 5 1662
* 5 0
+ 52 2670
= 2669 2671
ind 65
* 17 555
= 2674 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2678 2679
= 1 675
mul0 5
law 2682
refl 2670
law 2684
subst 2681 2670 0 2683 2685
refl 2677
law 2687
subst 2680 0 2670 2686 2688
= 1 2678
add0 52
law 2691
subst 2690 2677 52 2692 2688
subst 2676 2677 2671 2689 2693
= 2674 63
refl 2669
law 2696
subst 2695 1662 1 1667 2697
subst 2675 52 2671 2694 2698
mp 2672 2673 2699
* 99 1890
= 2701 1
* 17 9
s 18
* 99 2704
= 2705 1
+ 61 17
* 99 18
+ 2708 99
= 2709 1
+ 64 17
* 99 17
+ 2712 122
+ 2713 99
= 2714 1
+ 63 17
+ 62 2716
+ 122 99
+ 2712 2718
+ 2712 1
= 2719 2720
* 99 6
= 1 2722
mulS 17 1
law 2724
refl 2664
law 2726
subst 2723 2664 2716 2725 2727
refl 2717
law 2729
subst 2721 2716 2664 2728 2730
+ 2713 1
+ 2712 2631
= 2732 2733
* 114 99
+ 2735 5
+ 2736 1
+ 2735 8
= 2737 2738
all 2739
spec 23 62 315
spec 2740 63 2741
spec 2734 17 2742
subst 2715 2717 2665 2731 2743
= 2709 1625
refl 2707
law 2746
subst 2745 61 64 315 2747
subst 2710 2711 2665 2744 2748
mulS 17 8
law 2750
subst 2706 2707 2665 2749 2751
= 2701 194
addS 5 1
law 2754
refl 2663
law 2756
subst 2753 1876 9 2755 2757
subst 2702 2703 2665 2752 2758
intro 2759
gen 2760
mp 2668 2700 2761
gen 2762
gen 2763
mp 68 2662 2764
intro 2765
* 5 160
* 160 5
= 2767 2768
imp 58 2769
all 2770
= 2611 48
ind 58
= 2670 1
* 0 5
= 1 2775
spec 49 1 315
refl 48
law 2778
subst 2776 48 0 2777 2779
subst 2774 0 48 2780 2615
mp 2772 2773 2781
* 17 6
= 2783 1
+ 52 5
+ 62 17
= 2786 1
+ 57 5
* 6 17
= 1 2789
spec 55 1 315
spec 54 5 2791
refl 2768
law 2793
subst 2790 2768 2788 2792 2794
= 2786 42
refl 2785
law 2797
subst 2796 52 57 315 2798
subst 2787 2788 2768 2795 2799
mulS 5 1
law 2801
subst 2784 2785 2768 2800 2802
intro 2803
gen 2804
mp 2771 2782 2805
gen 2806
mp 60 2766 2807
intro 2808
* 6 160
+ 2767 160
= 2810 2811
imp 54 2812
all 2813
* 160 0
+ 2611 0
= 2815 2816
ind 54
* 6 0
= 2819 1
= 0 1
+ 2670 0
= 1 2822
add0 2611
law 2824
refl 2816
law 2826
subst 2823 2816 2611 2825 2827
= 1 2670
refl 2611
law 2830
subst 2829 2611 0 2615 2831
subst 2821 2611 2816 2828 2832
mul0 160
law 2834
subst 2820 0 2816 2833 2835
mp 2817 2818 2836
* 143 6
= 2838 1
+ 51 6
* 143 5
+ 2841 143
= 2842 1
+ 53 6
+ 62 5
+ 2845 143
= 2846 1
+ 53 5
s 2848
+ 2845 17
s 2850
= 2851 1
+ 2785 1
s 2853
+ 2786 5
s 2855
= 2856 1
+ 2785 160
+ 2786 6
= 2859 1878
= 1 2783
refl 2767
law 2862
subst 2861 2767 2785 2802 2863
refl 2858
law 2865
subst 2860 2785 2767 2864 2866
= 1 2859
addS 2785 1
law 2869
subst 2868 2858 2854 2870 2866
subst 2857 2858 2811 2867 2871
= 2851 160
+ 2845 1
+ 2679 5
= 2874 2875
+ 2712 5
+ 2877 1
+ 2720 5
= 2878 2879
all 2880
spec 29 52 315
spec 2881 1 2882
spec 2876 5 2883
refl 2849
law 2885
subst 2873 2848 2853 2884 2886
subst 2852 2854 2811 2872 2887
addS 53 5
law 2889
subst 2847 2849 2811 2888 2890
= 2842 1882
refl 2840
law 2893
subst 2892 51 53 315 2894
subst 2843 2844 2811 2891 2895
mulS 6 1
law 2897
subst 2839 2840 2811 2896 2898
intro 2899
gen 2900
mp 2814 2837 2901
gen 2902
mp 56 2809 2903
intro 2904
* 0 160
= 2906 0
imp 49 2907
all 2908
* 0 0
= 2910 0
ind 49
mul0 0
law 2913
mp 2911 2912 2914
* 0 6
= 2916 1
+ 48 0
+ 2775 0
= 2919 1
add0 48
law 2921
subst 2920 48 0 315 2922
mulS 0 1
law 2924
subst 2917 2918 0 2923 2925
intro 2926
gen 2927
mp 2909 2915 2928
mp 50 2905 2929
intro 2930
= 100 25
= 99 17
imp 2932 2933
= 115 8
= 114 5
imp 2935 2936
all 2937
spec 40 17 315
spec 2938 5 2939
spec 2934 1 2940
= 133 1
= 1982 1
spec 14 5 1657
subst 2943 13 8 2944 315
subst 2942 42 8 2945 2025
mp 36 2941 2946
intro 2947
gen 2948
gen 2949
gen 2950
mp 47 2931 2951
intro 2952
+ 17 160
= 2954 1876
imp 2955 37
imp 38 2956
all 2957
= 555 1662
imp 2959 91
ind 38
subst 2588 1662 1 1667 315
subst 681 555 1 2962 561
intro 2963
mp 2960 2961 2964
= 1977 9
inj 25 8
law 2967
+ 99 6
= 2969 1
subst 2970 1876 9 2755 315
= 1 2969
addS 17 1
law 2973
refl 2954
law 2975
subst 2972 2954 1977 2974 2976
subst 1980 2954 9 2971 2977
mp 2966 2968 2978
mp 36 315 2979
intro 2980
intro 2981
gen 2982
mp 2958 2965 2983
gen 2984
gen 2985
mp 41 2953 2986
intro 2987
+ 99 18
= 2989 1
+ 293 5
= 2991 1
+ 1119 1
+ 237 1
+ 17 100
= 2994 2995
spec 2111 17 2112
spec 2996 1 2997
= 2991 13
spec 1993 5 1994
refl 19
law 3001
subst 2999 18 1119 3000 3002
subst 2992 2993 31 2998 3003
= 1 2991
+ 293 1
+ 99 25
= 3006 3007
spec 806 5 807
spec 3008 1 3009
subst 3005 19 20 3010 3002
subst 2990 19 31 3004 3011
gen 3012
gen 3013
gen 3014
mp 35 2988 3015
intro 3016
+ 17 13
+ 133 17
= 1 3019
spec 806 1 807
spec 2110 5 3021
refl 26
law 3023
subst 3020 26 3018 3022 3024
= 2989 100
refl 20
law 3027
subst 3026 8 13 1151 3028
subst 2990 3018 26 3025 3029
subst 2992 20 26 3030 3010
gen 3031
gen 3032
gen 3033
mp 30 3017 3034
intro 3035
+ 18 160
+ 17 1876
= 3037 3038
imp 21 3039
all 3040
+ 8 0
+ 5 1662
= 3042 3043
ind 21
+ 18 0
= 3046 1
= 18 25
= 1 555
refl 1662
law 3050
subst 3049 1662 1 1667 3051
subst 3048 1 1662 3052 571
add0 8
law 3054
subst 3047 8 3043 3053 3055
mp 3044 3045 3056
+ 293 6
= 3058 1
s 19
s 2991
= 3061 1
s 20
s 2989
= 3064 1
+ 17 9
+ 99 2704
= 3067 100
= 1 1890
subst 3069 1876 9 2755 1949
refl 3066
law 3071
subst 3068 9 1876 3070 3072
= 1 3067
addS 17 8
law 3075
subst 3074 3066 3063 3076 3072
subst 3065 3066 3038 3073 3077
= 3061 160
refl 3060
law 3080
subst 3079 19 20 315 3081
subst 3062 3063 3038 3078 3082
addS 18 1
law 3084
subst 3059 3060 3038 3083 3085
intro 3086
gen 3087
mp 3041 3057 3088
gen 3089
gen 3090
mp 24 3036 3091
intro 3092
+ 160 5
= 1876 3094
imp 14 3095
all 3096
= 1662 2
ind 14
= 1 1191
refl 2
law 3101
subst 3100 2 1 2598 3102
subst 2586 1 2 3103 1667
mp 3098 3099 3104
= 2704 1
s 13
+ 6 17
= 1 3108
spec 11 1 315
spec 10 5 3110
refl 3094
law 3112
subst 3109 3094 3107 3111 3113
= 2704 160
refl 9
law 3116
subst 3115 8 13 315 3117
subst 3106 3107 3094 3114 3118
subst 1891 9 3094 3119 2755
intro 3120
gen 3121
mp 3097 3105 3122
gen 3123
mp 16 3093 3124
intro 3125
+ 6 160
s 1876
= 3127 3128
imp 10 3129
all 3130
+ 160 0
= 3132 1663
ind 10
+ 6 0
= 3135 1
subst 1840 1 1662 3052 1865
add0 160
law 3138
subst 3136 160 1663 3137 3139
mp 3133 3134 3140
+ 143 6
= 3142 1
s 7
s 1892
= 3145 1
s 9
s 2704
= 3148 160
refl 3147
law 3150
subst 3149 9 1876 3070 3151
= 3145 160
refl 3144
law 3154
subst 3153 7 9 315 3155
subst 3146 3147 3128 3152 3156
addS 6 1
law 3158
subst 3143 3144 3128 3157 3159
intro 3160
gen 3161
mp 3131 3141 3162
gen 3163
mp 12 3126 3164
intro 3165
+ 0 160
= 3167 160
imp 3 3168
all 3169
+ 0 0
= 3171 0
ind 3
add0 0
law 3174
mp 3172 3173 3175
+ 0 6
= 3177 1
s 2
s 1191
= 3180 160
refl 3179
law 3182
subst 3181 2 1 315 3183
addS 0 1
law 3185
subst 3178 3179 160 3184 3186
intro 3187
gen 3188
mp 3170 3176 3189
mp 4 3166 3190"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))) :=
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
