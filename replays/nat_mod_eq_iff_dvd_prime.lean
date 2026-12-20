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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n4
* 10 3
+ 9 11
* 10 1
+ 0 13
= 12 14
imp 15 5
all 16
imp 17 5
imp 18 5
all 19
imp 20 5
+ 9 1
= 22 0
imp 23 5
all 24
imp 25 5
imp 26 4
= 2 9
imp 28 5
all 29
imp 30 5
z
= 1 32
imp 31 33
imp 34 5
imp 27 35
imp 36 5
= 13 3
imp 38 5
all 39
imp 40 5
imp 37 41
all 42
imp 21 43
imp 43 21
imp 45 5
imp 44 46
imp 47 5
imp 8 48
all 49
all 50
all 51"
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
imp 104 92
= 25 99
imp 311 76
all 312
imp 313 76
imp 314 158
imp 315 76
imp 310 316
imp 317 76
= 263 5
imp 319 76
all 320
imp 321 76
imp 318 322
all 323
imp 271 324
all 325
all 326
all 327
imp 314 168
imp 104 158
imp 330 76
imp 329 331
imp 332 76
imp 333 76
all 334
imp 335 76
all 336
all 337
imp 324 271
hyp
+ 17 238
= 247 341
imp 342 76
all 343
imp 344 76
imp 345 76
all 346
imp 347 76
= 115 17
imp 349 76
all 350
imp 351 76
imp 352 105
= 25 114
imp 354 76
all 355
imp 356 76
imp 357 158
imp 358 76
imp 353 359
imp 360 76
= 238 5
imp 362 76
all 363
imp 364 76
imp 361 365
all 366
imp 348 367
v n6
* 369 5
+ 99 370
* 369 1
+ 17 372
= 371 373
imp 374 76
all 375
imp 376 76
imp 377 76
all 378
imp 379 76
= 372 5
imp 381 76
all 382
imp 383 76
imp 318 384
all 385
imp 380 386
all 387
spec 327 17 340
spec 388 5 389
spec 368 1 390
mp 325 340 391
imp 318 76
all 393
spec 337 1 340
spec 336 5 395
+ 234 370
= 397 373
imp 398 76
all 399
imp 400 76
imp 401 76
all 402
imp 403 76
mp 310 340 340
intro 405
intro 406
mp 317 340 407
intro 408
dne 409
mp 104 410 340
+ 114 17
+ 412 238
= 247 413
imp 414 76
all 415
imp 416 76
imp 417 76
all 418
imp 419 76
imp 420 322
imp 322 420
imp 422 76
imp 421 423
+ 234 17
+ 425 372
= 397 426
imp 427 76
all 428
imp 429 76
imp 430 76
all 431
imp 432 76
imp 433 365
imp 365 433
imp 435 76
imp 434 436
imp 437 76
v n7
* 439 5
+ 99 440
* 439 1
+ 293 442
= 441 443
imp 444 76
all 445
imp 446 76
imp 447 76
all 448
imp 449 76
imp 450 384
imp 384 450
imp 452 76
imp 451 453
imp 454 76
all 455
spec 308 99 340
spec 456 17 457
spec 438 1 458
mp 422 340 340
intro 460
intro 461
mp 424 459 462
intro 463
dne 464
imp 119 101
= 100 114
imp 467 76
all 468
imp 469 76
imp 470 158
imp 471 76
imp 466 472
imp 473 76
imp 474 365
spec 475 1 340
mp 318 476 340
mp 322 465 477
subst 404 25 5 411 478
mp 255 340 479
intro 480
gen 481
mp 394 396 482
intro 483
dne 484
intro 485
mp 339 392 486
intro 487
intro 488
gen 489
gen 490
gen 491
intro 492
imp 108 76
= 8 99
imp 495 76
all 496
imp 497 76
imp 494 498
spec 173 5 340
spec 499 1 500
mp 167 501 340
imp 470 311
imp 119 158
imp 504 76
imp 503 505
imp 506 76
imp 507 76
all 508
imp 509 76
spec 508 1 340
intro 340
mp 329 340 512
mp 104 340 340
intro 514
dne 515
intro 516
mp 330 513 517
intro 518
mp 333 511 519
intro 520
mp 510 340 521
intro 522
gen 523
mp 170 502 524
intro 525
dne 526
mp 336 340 527
intro 528
+ 1 0
= 530 5
imp 171 531
= 0 0
imp 95 533
imp 534 76
imp 532 535
imp 536 76
spec 334 0 340
+ 5 0
= 539 1
spec 186 1 340
spec 185 5 541
mp 171 542 340
mp 95 543 340
add0 1
law 545
subst 540 1 5 544 546
intro 547
mp 532 340 548
refl 0
law 550
intro 551
mp 534 549 552
intro 553
mp 537 538 554
intro 555
mp 336 340 556
intro 557
mp 167 529 558
intro 559
dne 560
gen 561
gen 562
mp 338 493 563
intro 564
imp 104 76
= 1 5
mp 315 340 340
intro 568
intro 569
mp 317 340 570
intro 571
dne 572
= 115 5
imp 574 76
all 575
imp 576 76
imp 577 76
= 8 114
imp 579 76
all 580
imp 581 76
imp 578 582
spec 173 17 340
spec 583 5 584
mp 566 585 340
mp 314 573 586
refl 1
law 588
subst 567 1 0 587 589
spec 79 99 340
subst 365 0 1 590 591
mp 322 340 592
intro 593
mp 421 340 340
intro 595
intro 596
mp 424 459 597
intro 598
dne 599
= 1 133
refl 25
law 602
subst 601 25 5 411 603
subst 404 5 25 604 340
mp 420 600 605
mp 322 340 606
intro 607
mp 566 594 608
intro 609
dne 610
intro 611
gen 612
intro 613
gen 614
gen 615
gen 616
mp 328 565 617
intro 618
+ 0 263
= 272 620
imp 621 76
all 622
imp 623 76
imp 624 76
all 625
imp 626 76
+ 17 235
+ 0 238
= 628 629
imp 630 76
all 631
imp 632 76
imp 633 76
all 634
imp 635 76
imp 636 322
spec 231 17 340
spec 637 1 638
+ 293 261
+ 99 0
+ 641 263
= 640 642
imp 643 76
all 644
imp 645 76
imp 646 76
all 647
imp 648 76
+ 237 235
+ 17 0
+ 651 238
= 650 652
imp 653 76
all 654
imp 655 76
imp 656 76
all 657
imp 658 76
+ 99 235
= 660 629
imp 661 76
all 662
imp 663 76
imp 664 76
all 665
imp 666 76
imp 659 667
+ 233 370
+ 237 372
= 669 670
imp 671 76
all 672
imp 673 76
imp 674 76
all 675
imp 676 76
+ 114 370
+ 99 372
= 678 679
imp 680 76
all 681
imp 682 76
imp 683 76
all 684
imp 685 76
imp 677 686
all 687
+ 233 440
+ 237 442
= 689 690
imp 691 76
all 692
imp 693 76
imp 694 76
all 695
imp 696 76
+ 114 440
+ 99 442
= 698 699
imp 700 76
all 701
imp 702 76
imp 703 76
all 704
imp 705 76
imp 697 706
all 707
all 708
spec 259 17 340
spec 709 1 710
spec 688 0 711
spec 668 5 712
+ 114 99
+ 714 235
= 715 341
imp 716 76
all 717
imp 718 76
imp 719 76
all 720
imp 721 76
= 1 651
add0 5
law 724
refl 539
law 726
subst 723 539 5 725 727
+ 114 238
= 628 729
imp 730 76
all 731
imp 732 76
imp 733 76
all 734
imp 735 76
refl 8
law 737
imp 348 736
+ 17 370
= 740 679
imp 741 76
all 742
imp 743 76
imp 744 76
all 745
imp 746 76
imp 380 747
all 748
spec 283 17 340
spec 749 5 750
spec 739 8 751
mp 301 752 340
subst 736 8 8 738 753
subst 722 5 539 728 754
mp 649 713 755
mp 627 639 756
intro 757
mp 302 340 758
= 640 273
imp 760 76
all 761
imp 762 76
imp 763 76
all 764
imp 765 76
+ 714 238
= 628 767
imp 768 76
all 769
imp 770 76
imp 771 76
all 772
imp 773 76
imp 722 774
spec 749 8 750
spec 775 5 776
+ 114 0
+ 778 238
= 628 779
imp 780 76
all 781
imp 782 76
imp 783 76
all 784
imp 785 76
imp 667 659
imp 686 677
all 788
imp 706 697
all 790
all 791
spec 288 17 340
spec 792 1 793
spec 789 0 794
spec 787 5 795
imp 322 636
spec 291 17 340
spec 797 1 798
mp 206 799 340
mp 627 796 800
subst 786 8 8 738 801
subst 722 539 5 725 802
mp 766 777 803
intro 804
mp 303 759 805
intro 806
gen 807
gen 808
gen 809
mp 309 619 810
intro 811
= 262 620
imp 813 76
all 814
imp 815 76
imp 816 76
all 817
imp 818 76
* 99 0
+ 17 820
= 821 218
imp 822 76
all 823
imp 824 76
spec 817 0 340
* 17 0
+ 5 827
+ 0 63
= 828 829
spec 823 1 340
= 821 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 836
= 836 1
+ 0 835
spec 3 835 340
= 836 2
* 1 99
= 194 842
spec 59 17 340
spec 843 1 844
refl 829
law 846
subst 841 63 835 845 847
subst 838 839 835 840 848
subst 837 829 835 849 847
subst 834 835 829 850 845
= 1 122
refl 63
law 853
subst 852 63 5 340 854
subst 833 63 829 851 855
= 821 25
mul0 17
law 858
refl 828
law 860
subst 857 827 0 859 861
subst 832 539 5 725 862
subst 832 5 829 856 863
mp 830 831 864
intro 865
mp 825 826 866
intro 867
mp 819 340 868
intro 869
gen 870
mp 228 340 871
intro 872
dne 873
intro 874
gen 875
gen 876
mp 292 812 877
intro 878
+ 99 234
+ 880 370
+ 99 114
+ 882 372
= 881 883
imp 884 76
all 885
imp 886 76
imp 887 76
all 888
imp 889 76
+ 114 369
+ 891 440
+ 114 234
+ 893 442
= 892 894
imp 895 76
all 896
imp 897 76
imp 898 76
all 899
imp 900 76
* 369 17
+ 880 902
= 903 883
imp 904 76
all 905
imp 906 76
spec 899 5 340
spec 905 1 340
= 903 1
+ 17 247
+ 234 902
+ 99 912
= 913 1
+ 17 248
+ 99 678
= 916 1
* 1 234
+ 918 237
+ 882 370
= 1 920
= 920 1
+ 237 918
* 5 369
+ 882 924
= 925 1
+ 918 99
+ 17 927
+ 924 1
+ 99 929
+ 924 100
= 930 931
+ 114 8
+ 5 115
= 933 934
all 935
spec 34 17 340
spec 936 918 937
spec 932 99 938
+ 99 918
+ 17 940
+ 114 924
+ 99 942
= 943 100
+ 1 114
= 115 945
spec 15 99 340
spec 946 918 947
refl 941
law 949
subst 944 940 927 948 950
+ 882 1
+ 99 115
= 952 953
+ 114 5
+ 955 1
= 956 933
all 957
spec 23 17 340
spec 958 99 959
spec 954 918 960
subst 926 941 928 951 961
subst 926 928 919 939 962
= 920 952
* 1 369
= 372 965
spec 59 234 340
spec 966 1 967
refl 239
law 969
subst 964 238 918 968 970
subst 922 923 919 963 971
subst 921 239 919 972 970
= 916 100
= 678 1
= 678 115
refl 248
law 977
subst 976 238 918 968 978
subst 975 940 927 948 979
refl 915
law 981
subst 974 248 927 980 982
subst 917 928 919 939 983
subst 917 919 239 973 984
= 913 100
refl 911
law 987
subst 986 247 248 340 988
subst 914 915 239 985 989
* 5 234
+ 991 233
= 1 913
+ 991 114
+ 17 994
* 17 369
+ 996 1
+ 99 997
+ 996 100
= 998 999
spec 936 991 937
spec 1000 114 1001
= 912 1
+ 114 991
+ 234 1
+ 1 234
= 1005 1006
spec 15 114 340
spec 1007 991 1008
= 912 1005
spec 966 5 967
refl 247
law 1012
subst 1010 235 991 1011 1013
subst 1003 1004 994 1009 1014
subst 986 247 994 1015 988
subst 914 995 992 1002 1016
subst 993 911 992 1017 988
+ 233 991
+ 880 996
= 1020 1
+ 17 1004
+ 234 996
+ 99 1023
= 1024 100
refl 1022
law 1026
subst 1025 1004 994 1009 1027
+ 880 1
+ 99 1005
= 1029 1030
spec 958 114 959
spec 1031 991 1032
subst 1021 1022 995 1028 1033
subst 1021 995 992 1002 1034
= 903 1029
refl 236
law 1037
subst 1036 235 991 1011 1038
subst 910 1019 992 1035 1039
subst 910 992 911 1018 1040
subst 910 911 239 990 1041
mp 240 909 1042
intro 1043
mp 907 908 1044
intro 1045
mp 901 340 1046
intro 1047
gen 1048
mp 251 340 1049
intro 1050
dne 1051
mp 890 340 1052
intro 1053
gen 1054
mp 254 340 1055
intro 1056
dne 1057
intro 1058
gen 1059
gen 1060
gen 1061
gen 1062
mp 289 879 1063
intro 1064
= 660 729
imp 1066 76
all 1067
imp 1068 76
imp 1069 76
all 1070
imp 1071 76
+ 234 372
= 678 1073
imp 1074 76
all 1075
imp 1076 76
imp 1077 76
all 1078
imp 1079 76
spec 1078 1 340
= 264 262
spec 1067 5 340
* 234 17
+ 114 1084
= 1 1085
refl 262
law 1087
subst 1086 262 264 340 1088
mp 1082 1083 1089
intro 1090
mp 1069 1081 1091
intro 1092
mp 1080 340 1093
intro 1094
gen 1095
mp 267 340 1096
intro 1097
dne 1098
mp 1072 340 1099
intro 1100
gen 1101
mp 270 340 1102
intro 1103
dne 1104
intro 1105
gen 1106
gen 1107
gen 1108
mp 284 1065 1109
intro 1110
+ 114 372
= 397 1112
imp 1113 76
all 1114
imp 1115 76
imp 1116 76
all 1117
imp 1118 76
+ 369 440
+ 234 442
= 1120 1121
imp 1122 76
all 1123
imp 1124 76
imp 1125 76
all 1126
imp 1127 76
= 912 1112
imp 1129 76
all 1130
imp 1131 76
spec 1126 5 340
spec 1130 1 340
= 911 915
+ 1 912
+ 1 678
= 1136 1137
= 912 678
imp 1138 1139
* 439 99
+ 369 1141
+ 1 1142
= 1143 13
= 1142 5
imp 1144 1145
all 1146
spec 46 247 340
spec 1147 248 1148
spec 1140 17 1149
= 1 916
subst 1151 915 919 984 982
subst 922 919 915 1152 972
subst 910 239 915 1153 340
= 1 903
subst 1155 236 992 1040 1038
subst 914 992 236 1156 1017
subst 914 236 915 1154 1157
mp 1135 1150 1158
mp 249 1134 1159
intro 1160
mp 1132 1133 1161
intro 1162
mp 1128 340 1163
intro 1164
gen 1165
mp 242 340 1166
intro 1167
dne 1168
mp 1119 340 1169
intro 1170
gen 1171
mp 245 340 1172
intro 1173
dne 1174
intro 1175
gen 1176
gen 1177
gen 1178
gen 1179
mp 260 1111 1180
intro 1181
= 263 99
imp 1183 76
all 1184
imp 1185 76
+ 99 120
= 263 1187
imp 1188 76
all 1189
imp 1190 76
= 263 120
imp 1192 76
all 1193
imp 1194 76
= 238 955
imp 1196 76
all 1197
imp 1198 76
= 238 114
imp 1200 76
all 1201
imp 1202 76
imp 1199 1203
imp 365 1204
= 372 18
imp 1206 76
all 1207
imp 1208 76
= 372 17
imp 1210 76
all 1211
imp 1212 76
imp 1209 1213
imp 384 1214
all 1215
spec 215 99 340
spec 1216 17 1217
spec 1205 122 1218
= 122 122
spec 1193 5 340
refl 122
law 1222
mp 1220 1221 1223
intro 1224
mp 1195 1219 1225
= 194 217
spec 1189 1 340
= 261 1
= 1 1187
refl 217
law 1231
subst 1230 217 218 340 1232
+ 0 261
= 1 1234
= 1234 1
+ 0 842
spec 3 842 340
= 1234 2
* 1 114
= 263 1240
spec 59 99 340
spec 1241 1 1242
refl 218
law 1244
subst 1239 194 842 1243 1245
subst 1236 1237 842 1238 1246
subst 1235 218 842 1247 1245
subst 1229 842 218 1248 1243
subst 1229 218 217 1233 1249
mp 1227 1228 1250
intro 1251
mp 1191 1226 1252
mp 1186 340 1253
intro 1254
gen 1255
mp 221 340 1256
intro 1257
dne 1258
mp 198 340 1259
intro 1260
gen 1261
mp 224 340 1262
intro 1263
dne 1264
intro 1265
gen 1266
gen 1267
mp 232 1182 1268
intro 1269
+ 5 17
= 194 1271
imp 1272 76
all 1273
imp 1274 76
= 263 17
imp 1276 76
all 1277
imp 1278 76
= 263 18
imp 1280 76
all 1281
imp 1282 76
imp 1283 322
imp 1279 1284
= 238 17
imp 1286 76
all 1287
imp 1288 76
= 238 18
imp 1290 76
all 1291
imp 1292 76
imp 1293 365
imp 1289 1294
all 1295
spec 210 17 340
spec 1296 1 1297
spec 1285 5 1298
mp 206 1299 340
= 25 42
spec 15 5 340
spec 1301 1 1302
subst 322 8 13 1303 340
mp 1275 1300 1304
intro 1305
intro 1306
gen 1307
gen 1308
gen 1309
mp 216 1270 1310
intro 1311
= 263 293
imp 1313 76
all 1314
= 238 99
imp 1316 76
all 1317
imp 1318 76
+ 714 1
= 1320 114
imp 1321 76
all 1322
imp 1323 76
= 17 0
= 1 99
refl 17
law 1327
subst 1326 17 0 340 1328
spec 79 114 340
subst 384 0 17 1329 1330
intro 1331
= 100 0
imp 1333 76
all 1334
imp 1335 76
spec 192 17 340
+ 0 114
= 952 1338
imp 1339 76
all 1340
imp 1341 76
+ 0 5
= 956 1343
imp 1344 76
all 1345
imp 1346 76
= 115 0
imp 1348 76
all 1349
imp 1350 76
imp 1347 1351
+ 234 5
+ 1353 1
= 1354 18
imp 1355 76
all 1356
imp 1357 76
= 1005 17
imp 1359 76
all 1360
imp 1361 76
imp 1358 1362
all 1363
spec 141 17 340
spec 1364 0 1365
spec 1352 99 1366
= 1320 1338
imp 1368 76
all 1369
imp 1370 76
= 952 714
imp 1372 76
all 1373
imp 1374 76
+ 893 1
+ 234 114
= 1376 1377
imp 1378 76
all 1379
imp 1380 76
+ 1377 1
= 1382 5
imp 1383 76
all 1384
imp 1385 76
= 1376 5
imp 1387 76
all 1388
imp 1389 76
imp 1386 1390
imp 1381 1391
+ 0 99
+ 234 369
+ 1394 1
= 1395 17
imp 1396 76
all 1397
imp 1398 76
= 1395 5
imp 1400 76
all 1401
imp 1402 76
imp 95 1403
imp 1399 1404
all 1405
spec 112 237 340
spec 1406 293 1407
spec 1392 1393 1408
= 237 293
= 882 1
imp 1411 1390
spec 97 237 340
spec 1412 293 1413
= 1 714
spec 946 17 947
refl 293
law 1417
subst 1415 293 237 1416 1418
mp 1410 1414 1419
mp 1375 1409 1420
= 115 1338
imp 1422 76
all 1423
imp 1424 76
= 1382 234
imp 1426 76
all 1427
imp 1428 76
= 1005 5
imp 1430 76
all 1431
imp 1432 76
imp 1433 1386
imp 1429 1434
+ 369 234
+ 1436 1
= 1437 17
imp 1438 76
all 1439
imp 1440 76
= 1437 5
imp 1442 76
all 1443
imp 1444 76
imp 95 1445
imp 1441 1446
all 1447
spec 112 293 340
spec 1448 99 1449
spec 1435 1393 1450
mp 1324 1451 340
= 99 1393
= 114 1
imp 1454 1433
spec 97 99 340
spec 1455 1393 1456
= 1 1338
spec 3 99 340
refl 1393
law 1460
subst 1458 1393 99 1459 1461
mp 1453 1457 1462
mp 1425 1452 1463
mp 1371 1421 1464
mp 1342 1367 1465
mp 1336 1337 1466
mp 1325 1332 1467
intro 1468
+ 235 1
= 1470 114
imp 1471 76
all 1472
imp 1473 76
= 1320 235
imp 1475 76
all 1476
imp 1477 76
= 1382 902
imp 1479 76
all 1480
imp 1481 76
+ 902 1
= 1483 5
imp 1484 76
all 1485
imp 1486 76
imp 1487 1386
imp 1482 1488
spec 1448 263 1449
spec 1489 99 1490
= 293 263
= 714 1
imp 1493 1386
spec 97 293 340
spec 1494 263 1495
= 1 235
refl 263
law 1498
subst 1497 263 293 340 1499
mp 1492 1496 1500
mp 1478 1491 1501
+ 1084 1
= 1503 114
imp 1504 76
all 1505
imp 1506 76
= 1470 1084
imp 1508 76
all 1509
imp 1510 76
* 369 99
= 1483 1512
imp 1513 76
all 1514
imp 1515 76
+ 1512 1
= 1517 5
imp 1518 76
all 1519
imp 1520 76
imp 1521 1487
imp 1516 1522
+ 1141 1
= 1524 17
imp 1525 76
all 1526
imp 1527 76
= 1524 5
imp 1529 76
all 1530
imp 1531 76
imp 95 1532
imp 1528 1533
all 1534
spec 112 263 340
spec 1535 261 1536
spec 1523 99 1537
= 1005 234
imp 1539 76
all 1540
imp 1541 76
+ 369 1
= 1543 369
imp 1544 76
all 1545
imp 1546 76
= 1483 370
imp 1548 76
all 1549
imp 1550 76
imp 95 1551
imp 1547 1552
+ 439 1
= 1554 439
imp 1555 76
all 1556
imp 1557 76
* 439 17
+ 1559 1
= 1560 440
imp 1561 76
all 1562
imp 1563 76
imp 95 1564
imp 1558 1565
all 1566
v n8
+ 1568 1
= 1569 99
imp 1570 76
all 1571
imp 1572 76
* 1568 17
+ 1574 1
= 1575 122
imp 1576 76
all 1577
imp 1578 76
imp 95 1579
imp 1573 1580
all 1581
all 1582
spec 131 114 340
spec 1583 114 1584
spec 1567 1 1585
spec 1553 5 1586
spec 84 114 340
mp 1542 1587 1588
mp 171 1589 502
mp 1511 1538 1590
= 261 99
= 1084 1
imp 1593 1521
spec 97 261 340
spec 1594 99 1595
mp 1592 1596 340
mp 1507 1591 1597
mp 1474 1502 1598
mp 1324 1469 1599
mp 1319 340 1600
intro 1601
= 372 114
imp 1603 76
all 1604
imp 1605 76
spec 1604 1 340
= 729 714
+ 1 370
= 1609 945
= 370 114
imp 1610 1611
+ 1 1559
= 1613 13
= 1559 5
imp 1614 1615
all 1616
spec 46 238 340
spec 1617 99 1618
spec 1612 114 1619
= 397 1
+ 1084 238
+ 1512 370
= 1623 1
* 234 25
* 369 133
= 1626 1
= 1626 372
refl 1625
law 1629
subst 1628 25 5 340 1630
subst 1627 235 714 340 1631
= 1 1626
* 369 100
+ 1512 372
= 1634 1635
* 439 8
+ 440 442
= 1637 1638
all 1639
spec 67 234 340
spec 1640 17 1641
spec 1636 1 1642
subst 1633 1625 1622 1643 1630
subst 1624 1625 714 1632 1644
= 397 1609
= 1 1512
refl 1084
law 1648
subst 1647 1084 114 340 1649
refl 729
law 1651
subst 1646 114 1084 1650 1652
subst 1621 1622 714 1645 1653
mp 1608 1620 1654
mp 1316 1607 1655
intro 1656
mp 1606 340 1657
intro 1658
gen 1659
mp 94 340 1660
intro 1661
dne 1662
mp 1319 340 1663
intro 1664
mp 167 1602 1665
intro 1666
dne 1667
mp 1319 340 1668
intro 1669
gen 1670
mp 1315 340 1671
intro 1672
dne 1673
mp 1279 340 1674
intro 1675
gen 1676
mp 197 340 1677
intro 1678
dne 1679
intro 1680
intro 1681
gen 1682
gen 1683
gen 1684
mp 211 1312 1685
intro 1686
spec 185 0 541
mp 191 1688 340
spec 89 1 340
mp 89 1689 1690
intro 1691
gen 1692
mp 193 1687 1693
intro 1694
= 144 17
imp 1696 76
all 1697
imp 1698 76
spec 156 5 340
s 99
+ 1701 1
= 1702 17
imp 1703 76
all 1704
imp 1705 76
= 1702 5
imp 1707 76
all 1708
imp 1709 76
imp 95 1710
imp 1706 1711
s 114
+ 1713 1
= 1714 17
imp 1715 76
all 1716
imp 1717 76
= 1714 5
imp 1719 76
all 1720
imp 1721 76
imp 95 1722
imp 1718 1723
all 1724
spec 112 6 340
spec 1725 1 1726
spec 1712 5 1727
imp 833 76
imp 1729 1710
imp 108 1730
spec 182 5 340
spec 1731 1 1732
mp 95 1733 340
mp 175 1734 340
mp 179 1728 1735
mp 171 1736 340
mp 1699 1700 1737
intro 1738
dne 1739
intro 1740
intro 1741
gen 1742
gen 1743
mp 187 1695 1744
intro 1745
spec 165 1 340
mp 159 1747 340
= 1714 99
imp 1749 76
all 1750
imp 1751 76
spec 1750 1 340
+ 1713 5
= 1754 1
= 1 412
refl 133
law 1757
subst 1756 133 17 340 1758
subst 1326 17 133 1759 1328
= 1754 115
= 1 17
refl 5
law 1763
subst 1762 5 160 340 1764
s 0
+ 1 99
+ 1766 1767
+ 99 160
+ 114 6
= 1 1770
= 1770 1
+ 1766 1
+ 99 1773
+ 1766 5
+ 114 1775
= 1776 1
+ 1766 100
+ 1766 955
= 1779 1773
spec 946 1 947
refl 1778
law 1782
subst 1780 100 1767 1781 1783
+ 114 1773
+ 1766 115
= 1785 1786
+ 234 8
+ 5 1005
= 1788 1789
all 1790
spec 34 99 340
spec 1791 1766 1792
spec 1787 1 1793
subst 1777 1778 1768 1784 1794
= 1770 115
= 6 1
+ 1 1766
spec 15 1 340
spec 14 1766 1799
+ 5 1766
= 1 1801
= 1801 1
s 530
s 539
= 1805 160
refl 1804
law 1807
subst 1806 530 1 546 1808
addS 1 0
law 1810
subst 1803 1804 160 1809 1811
refl 1798
law 1813
subst 1802 1798 160 1812 1814
subst 1797 1798 1773 1800 1815
refl 1769
law 1817
subst 1796 160 1773 1816 1818
subst 1772 1774 1768 1795 1819
subst 1771 1769 1768 1820 1818
+ 1766 99
+ 1822 1
+ 1766 114
+ 1824 5
= 1825 1
+ 1824 1
= 1827 1786
+ 1775 1
+ 1766 8
= 1829 1830
all 1831
spec 23 1766 340
spec 1832 99 1833
spec 1828 1 1834
subst 1826 1778 1768 1784 1835
= 1754 13
= 1713 1
+ 99 1766
spec 946 1766 947
+ 114 1766
= 1 1841
= 1841 1
s 641
s 778
= 1845 160
add0 99
law 1847
refl 1844
law 1849
subst 1846 641 99 1848 1850
addS 99 0
law 1852
subst 1843 1844 1701 1851 1853
refl 1839
law 1855
subst 1842 1839 1701 1854 1856
subst 1838 1839 1822 1840 1857
refl 1702
law 1859
subst 1837 1701 1822 1858 1860
subst 1755 1823 1768 1836 1861
subst 1755 1768 1769 1821 1862
subst 1761 160 5 1765 1863
subst 1755 133 17 1760 1864
mp 1703 1753 1865
intro 1866
mp 1752 340 1867
intro 1868
gen 1869
mp 163 1748 1870
intro 1871
dne 1872
mp 1706 340 1873
intro 1874
= 99 1
= 99 100
subst 567 1 0 340 589
= 1 641
add0 17
law 1880
refl 651
law 1882
subst 1879 651 17 1881 1883
subst 1877 0 1 1878 1884
subst 1876 25 5 340 1885
mp 37 340 1886
intro 1887
dne 1888
mp 1706 340 1889
intro 1890
mp 159 1875 1891
intro 1892
dne 1893
mp 1706 340 1894
intro 1895
gen 1896
mp 94 340 1897
intro 1898
dne 1899
intro 1900
intro 1901
gen 1902
gen 1903
mp 183 1746 1904
intro 1905
imp 179 76
= 8 143
imp 1908 76
all 1909
imp 1910 76
imp 1907 1911
all 1912
imp 173 1913
all 1914
imp 89 76
imp 1916 191
all 1917
ind 173
mp 89 340 1690
intro 1920
dne 1921
intro 1922
gen 1923
mp 1918 1919 1924
= 25 1701
imp 1926 76
all 1927
imp 1928 76
= 8 1713
imp 1930 76
all 1931
imp 1932 76
spec 150 1 340
spec 149 17 1934
spec 583 1 340
= 1714 6
imp 1937 76
all 1938
imp 1939 76
imp 577 1940
spec 150 17 340
spec 1941 1 1942
mp 108 1943 340
subst 1722 160 5 1765 1944
mp 1706 340 1945
intro 1946
mp 494 1936 1947
mp 498 1935 1948
subst 1933 160 5 1765 1949
mp 1929 340 1950
intro 1951
gen 1952
mp 163 1748 1953
intro 1954
dne 1955
mp 1911 340 1956
intro 1957
= 8 1701
imp 1959 76
all 1960
imp 1961 76
spec 89 6 340
subst 1962 0 1 1878 1963
mp 1911 340 1964
intro 1965
mp 159 1958 1966
intro 1967
dne 1968
intro 1969
gen 1970
intro 1971
gen 1972
mp 1915 1925 1973
mp 174 1906 1974
intro 1975
= 160 0
imp 1977 76
= 6 160
imp 1979 76
all 1980
imp 1981 76
imp 1978 1982
imp 165 1983
all 1984
imp 533 76
= 0 160
imp 1987 76
all 1988
imp 1989 76
imp 1986 1990
ind 165
mp 533 340 551
intro 1993
dne 1994
intro 1995
mp 1991 1992 1996
= 160 160
spec 1980 1 340
refl 160
law 2000
mp 1998 1999 2001
intro 2002
intro 2003
intro 2004
gen 2005
mp 1985 1997 2006
mp 166 1976 2007
intro 2008
nz 1
law 2010
+ 5 160
= 2012 539
+ 1 6
= 2014 530
= 6 0
imp 2015 2016
+ 1 143
= 2018 13
= 143 5
imp 2019 2020
all 2021
spec 46 160 340
spec 2022 0 2023
spec 2017 5 2024
+ 17 6
= 2026 1
+ 143 5
= 2028 1
subst 2029 5 539 728 340
+ 1766 13
= 1 2028
+ 1766 17
+ 2033 5
= 2034 1
+ 1766 18
= 2036 1773
refl 1830
law 2038
subst 2037 8 13 1303 2039
+ 2033 1
+ 1766 25
= 2041 2042
spec 1832 5 1833
spec 2043 1 2044
subst 2035 1830 2031 2040 2045
= 2028 13
= 143 1
spec 1301 1766 1302
+ 17 1766
= 1 2050
= 2050 1
s 651
= 2053 160
refl 1805
law 2055
subst 2054 539 5 725 2056
addS 5 0
law 2058
subst 2052 1805 6 2057 2059
refl 1801
law 2061
subst 2051 1801 6 2060 2062
subst 2048 1801 1775 2049 2063
refl 7
law 2065
subst 2047 6 1775 2064 2066
subst 2029 1829 2031 2046 2067
subst 2032 7 2031 2068 2066
+ 5 1773
+ 17 1775
= 2071 1
+ 17 1773
= 2073 2042
+ 99 8
+ 5 100
= 2075 2076
all 2077
spec 34 5 340
spec 2078 1766 2079
spec 2074 1 2080
subst 2072 1830 2031 2040 2081
= 2026 25
refl 2012
law 2084
subst 2083 160 1773 1816 2085
subst 2027 2070 2031 2082 2086
subst 2027 2031 7 2069 2087
subst 2027 7 539 2030 2088
mp 2013 2025 2089
mp 1977 2011 2090
mp 76 340 2091
intro 2092
gen 2093
mp 154 340 2094
intro 2095
dne 2096
intro 2097
gen 2098
mp 157 2009 2099
intro 2100
= 1702 143
imp 2102 76
all 2103
imp 2104 76
spec 2103 1 340
+ 1701 5
= 2107 160
subst 601 25 5 340 603
subst 1762 5 25 2109 1764
= 2107 1
+ 1766 42
s 25
s 133
= 1 2114
= 2114 1
+ 42 1766
+ 5 99
+ 2118 1766
= 2119 1
+ 1 2033
= 2070 1830
spec 34 1 340
spec 33 1766 2123
spec 2122 17 2124
+ 1 2050
+ 5 1839
= 2127 8
= 100 1767
spec 15 17 340
spec 2129 1766 2130
refl 2126
law 2132
subst 2128 2050 2033 2131 2133
+ 2118 1
= 2135 2076
spec 23 1 340
spec 22 17 2137
spec 2136 1766 2138
subst 2120 2126 2121 2134 2139
subst 2120 2121 2112 2125 2140
s 42
= 1 2119
+ 42 0
s 2144
+ 2118 0
s 2146
= 2147 160
add0 42
law 2149
refl 2145
law 2151
subst 2148 2144 42 2150 2152
addS 42 0
law 2154
subst 2120 2145 2142 2153 2155
refl 2117
law 2157
subst 2143 2117 2142 2156 2158
= 2114 160
spec 2129 1 2130
refl 2113
law 2162
subst 2160 25 42 2161 2163
subst 2116 2142 2117 2159 2164
subst 2116 2117 2112 2141 2165
subst 2115 2113 2112 2166 2163
+ 1822 5
= 2168 1
+ 1766 133
= 2170 1773
refl 2042
law 2172
subst 2171 25 42 2161 2173
= 1823 1778
spec 1832 17 1833
spec 2175 1 2176
subst 2169 2042 2112 2174 2177
= 2107 13
= 1701 1
= 1 1839
= 1839 1
= 1844 160
refl 2053
law 2184
subst 2183 651 17 1881 2185
addS 17 0
law 2187
subst 2182 2053 143 2186 2188
refl 2050
law 2190
subst 2181 2050 143 2189 2191
subst 2180 2050 2033 2131 2192
refl 144
law 2194
subst 2179 143 2033 2193 2195
subst 2111 2041 2112 2178 2196
subst 2111 2112 2113 2167 2197
subst 2108 25 5 2110 2198
mp 145 2106 2199
intro 2200
mp 2105 340 2201
intro 2202
gen 2203
mp 94 340 2204
intro 2205
dne 2206
intro 2207
gen 2208
gen 2209
mp 151 2101 2210
intro 2211
spec 117 1 340
+ 100 5
= 2214 18
= 956 100
= 955 99
imp 2216 2217
+ 425 1
= 2219 8
= 425 5
imp 2220 2221
all 2222
spec 40 100 340
spec 2223 17 2224
spec 2218 5 2225
+ 955 17
= 2227 1
+ 1 2118
+ 412 5
= 1 2230
= 2230 1
+ 233 5
= 2233 1
+ 5 1767
spec 2078 1 2079
spec 32 99 2236
+ 17 955
= 2238 25
refl 2076
law 2240
subst 2239 100 1767 1781 2241
+ 233 1
+ 17 115
= 2243 2244
= 134 2075
all 2246
spec 23 5 340
spec 2247 99 2248
spec 2245 1 2249
subst 2234 2076 2235 2242 2250
subst 2234 2235 2229 2237 2251
= 2230 13
spec 946 5 947
refl 134
law 2255
subst 2253 133 2118 2254 2256
subst 2232 2135 2229 2252 2257
subst 2231 134 2229 2258 2256
+ 1767 5
+ 5 114
+ 2261 17
= 2262 1
+ 1 133
+ 5 412
= 2265 8
refl 2264
law 2267
subst 2266 133 2118 2254 2268
+ 2261 1
= 2270 934
spec 22 99 2137
spec 2271 5 2272
subst 2263 2264 2229 2269 2273
= 2227 42
refl 2214
law 2276
subst 2275 100 1767 1781 2277
subst 2228 2260 2229 2274 2278
subst 2228 2229 134 2259 2279
subst 2228 134 18 340 2280
mp 2215 2226 2281
mp 101 2213 2282
intro 2283
mp 119 340 2284
intro 2285
gen 2286
mp 137 340 2287
intro 2288
dne 2289
intro 2290
gen 2291
gen 2292
gen 2293
mp 142 2212 2294
intro 2295
* 234 99
+ 2297 1
= 2298 120
imp 2299 76
all 2300
imp 2301 76
* 369 114
+ 2303 1
= 2304 2297
imp 2305 76
all 2306
imp 2307 76
* 5 99
+ 2309 263
+ 2297 2310
= 2311 120
spec 2306 2310 340
* 17 114
+ 2314 57
+ 2303 2315
= 2316 842
= 1 234
+ 369 17
= 1 2319
refl 1353
law 2321
subst 2320 1353 114 340 2322
refl 114
law 2324
subst 2318 114 1353 2323 2325
* 2319 5
+ 2314 2327
+ 2303 2328
* 2319 1
= 2329 2330
= 1 955
refl 100
law 2333
subst 2332 100 17 340 2334
subst 1326 17 100 2335 1328
= 2329 1
* 99 234
+ 2309 2338
+ 918 2339
+ 57 2340
* 1353 100
* 2319 955
= 1 2343
= 2343 1
+ 5 234
* 2346 1767
+ 17 369
* 2348 2261
= 2349 1
+ 57 2309
+ 918 2338
+ 2351 2352
* 5 17
+ 2354 2314
* 114 369
+ 924 2356
+ 2355 2357
= 2358 1
+ 2309 2352
+ 57 2360
+ 2314 2357
+ 2354 2362
+ 2354 1
= 2363 2364
+ 2314 929
+ 2314 1
+ 924 2367
= 2366 2368
+ 2338 8
+ 2338 1
+ 5 2371
= 2370 2372
all 2373
spec 34 2309 340
spec 2374 918 2375
spec 2369 2338 2376
refl 2361
law 2378
subst 2365 2360 2340 2377 2379
+ 2355 1
+ 2354 2367
= 2381 2382
* 17 99
+ 2384 5
+ 2385 1
+ 2384 8
= 2386 2387
all 2388
spec 23 57 340
spec 2389 2309 2390
spec 2383 2352 2391
subst 2359 2361 2341 2380 2392
* 5 1767
* 234 1767
+ 2394 2395
* 17 2261
* 369 2261
+ 2397 2398
= 2399 1
+ 2351 2395
+ 2355 2398
= 2402 2381
= 2398 1
+ 238 2297
+ 370 2303
= 2406 1
+ 918 2297
+ 924 2303
= 2409 929
spec 966 99 967
refl 2408
law 2412
subst 2410 2297 2338 2411 2413
+ 1 2303
= 2406 2415
refl 2405
law 2417
subst 2416 238 918 968 2418
subst 2407 2408 2352 2414 2419
* 369 8
+ 370 372
= 2421 2422
spec 1640 1 1641
spec 2423 99 2424
subst 2404 2405 2352 2420 2425
refl 2401
law 2427
subst 2403 2395 2352 2426 2428
+ 1 2398
= 2399 2430
= 2397 1
+ 52 2309
+ 62 2314
+ 1 2314
= 2434 2435
= 63 835
spec 59 5 340
spec 2437 1 2438
refl 2433
law 2440
subst 2436 52 57 2439 2441
* 99 8
+ 122 194
= 2443 2444
all 2445
spec 67 5 340
spec 2446 1 2447
spec 65 99 2448
subst 2432 2433 2351 2442 2449
refl 2396
law 2451
subst 2431 2394 2351 2450 2452
subst 2400 2401 2353 2429 2453
* 2348 1
+ 63 372
= 2455 2456
* 133 1
+ 194 52
= 2458 2459
all 2460
spec 73 5 340
spec 2461 234 2462
spec 2457 1767 2463
subst 2350 2396 2353 2454 2464
subst 2350 2353 2341 2393 2465
* 2346 100
* 2348 955
= 2468 2455
refl 2467
law 2470
subst 2469 100 1767 1781 2471
* 1 955
= 2343 2473
+ 1 369
= 1543 2475
spec 15 234 340
spec 2476 5 2477
refl 2342
law 2479
subst 2474 1353 2346 2478 2480
subst 2345 2467 2347 2472 2481
subst 2345 2347 2341 2466 2482
subst 2344 2342 2341 2483 2480
+ 918 2309
+ 57 2485
+ 2338 2486
+ 924 2314
+ 2354 2488
+ 2356 2489
= 2490 1
+ 2338 2485
+ 57 2492
+ 2356 2488
+ 2354 2494
= 2495 2364
= 2494 1
+ 2338 2309
+ 918 2498
+ 2356 2314
+ 924 2500
= 2501 929
+ 2356 1
+ 1 2356
= 2503 2504
spec 15 2338 340
spec 2505 2309 2506
refl 2499
law 2508
subst 2502 2498 2339 2507 2509
+ 2356 929
+ 924 2503
= 2511 2512
* 234 439
+ 2514 8
+ 2514 1
+ 5 2516
= 2515 2517
all 2518
spec 34 2338 340
spec 2519 918 2520
spec 2513 2309 2521
subst 2497 2499 2340 2510 2522
refl 2493
law 2524
subst 2496 2492 2340 2523 2525
+ 2356 2364
+ 2354 2503
= 2527 2528
spec 2519 57 2520
spec 2529 2485 2530
subst 2491 2493 2341 2526 2531
* 1353 1
+ 2309 2533
+ 2338 2534
+ 2356 2328
= 2536 2503
= 2328 1
+ 57 918
+ 2309 2539
+ 2354 924
+ 2314 2541
= 2542 1
+ 2309 918
+ 57 2544
+ 2314 924
+ 2354 2546
= 2547 2364
= 2367 2435
spec 15 2309 340
spec 2549 918 2550
refl 2545
law 2552
subst 2548 2544 2485 2551 2553
+ 2314 2364
= 2555 2382
spec 2374 57 2375
spec 2556 918 2557
subst 2543 2545 2486 2554 2558
= 2328 2367
= 2327 1
* 2346 1
* 2348 5
= 2563 1
+ 52 238
+ 62 370
= 2566 1
+ 57 238
+ 2354 370
= 2569 2364
refl 2568
law 2571
subst 2570 238 918 968 2572
= 2566 1609
refl 2565
law 2575
subst 2574 52 57 2439 2576
subst 2567 2568 2539 2573 2577
spec 2457 1 2463
subst 2564 2565 2539 2578 2579
= 2327 57
refl 2533
law 2582
subst 2581 1353 2346 2478 2583
subst 2561 2562 2539 2580 2584
refl 2534
law 2586
subst 2560 2533 2539 2585 2587
subst 2538 2540 2486 2559 2588
refl 2535
law 2590
subst 2537 2534 2486 2589 2591
+ 1 2328
= 2329 2593
+ 2297 2534
refl 2595
law 2596
subst 2594 2297 2338 2411 2597
subst 2337 2535 2487 2592 2598
subst 2337 2487 2341 2532 2599
subst 2337 2341 2342 2484 2600
subst 2331 100 17 2336 2601
subst 2317 1353 114 2326 2602
mp 2312 2313 2603
intro 2604
mp 2308 340 2605
intro 2606
gen 2607
mp 103 340 2608
intro 2609
dne 2610
mp 2302 340 2611
intro 2612
gen 2613
mp 118 340 2614
intro 2615
dne 2616
intro 2617
intro 2618
gen 2619
gen 2620
gen 2621
gen 2622
mp 132 2296 2623
intro 2624
= 1005 99
imp 2626 76
all 2627
imp 2628 76
= 933 17
spec 2627 8 340
+ 234 18
= 2632 1
= 2632 13
= 1 114
= 1 425
refl 955
law 2637
subst 2636 955 99 340 2638
refl 99
law 2640
subst 2635 99 955 2639 2641
+ 1 2261
+ 425 5
= 1 2644
= 2644 1
+ 17 234
+ 2647 5
= 2648 1
+ 5 945
spec 32 114 2236
+ 17 1353
= 2652 25
spec 1007 1 1008
refl 934
law 2655
subst 2653 115 945 2654 2656
+ 2647 1
+ 17 1005
= 2658 2659
spec 2247 114 2248
spec 2660 1 2661
subst 2649 934 2650 2657 2662
subst 2649 2650 2643 2651 2663
= 2644 13
spec 1007 5 1008
refl 956
law 2667
subst 2665 955 2261 2666 2668
subst 2646 2270 2643 2664 2669
subst 2645 956 2643 2670 2668
+ 114 13
+ 234 1271
= 2673 1
+ 1 955
+ 5 425
= 2676 8
refl 2675
law 2678
subst 2677 955 2261 2666 2679
+ 369 8
+ 5 1543
= 2681 2682
all 2683
spec 34 114 340
spec 2684 1 2685
spec 1790 5 2686
subst 2674 2675 2643 2680 2687
= 2632 1005
refl 933
law 2690
subst 2689 8 13 1303 2691
subst 2633 2672 2643 2688 2692
subst 2633 2643 956 2671 2693
subst 2634 955 99 2642 2694
subst 2633 100 17 2336 2695
mp 2630 2631 2696
intro 2697
mp 2629 340 2698
intro 2699
gen 2700
mp 103 340 2701
intro 2702
dne 2703
mp 352 340 2704
intro 2705
gen 2706
mp 103 340 2707
intro 2708
dne 2709
intro 2710
intro 2711
gen 2712
gen 2713
gen 2714
mp 113 2625 2715
intro 2716
spec 93 0 340
= 651 1
subst 2719 5 1 340 725
mp 540 2718 2720
intro 2721
intro 2722
gen 2723
gen 2724
mp 98 2717 2725
intro 2726
spec 87 1 340
spec 3 1 340
mp 3 2728 2729
intro 2730
gen 2731
mp 90 2727 2732
intro 2733
= 530 1
spec 82 0 340
mp 2735 2736 546
intro 2737
gen 2738
mp 85 2734 2739
intro 2740
* 1 0
= 2742 0
spec 77 0 340
mul0 1
law 2745
mp 2743 2744 2746
intro 2747
gen 2748
mp 80 2741 2749
intro 2750
* 293 5
= 2752 1
* 1 18
* 5 293
= 2755 1
+ 835 57
+ 2309 2354
= 2758 1
+ 63 57
+ 122 2354
+ 122 1
= 2761 2762
spec 59 1 340
spec 58 5 2764
refl 2760
law 2766
subst 2763 57 52 2765 2767
+ 1 2354
= 2758 2769
spec 58 17 2764
refl 2757
law 2772
subst 2770 835 63 2771 2773
subst 2759 2760 70 2768 2774
* 5 100
+ 2309 52
= 2776 2777
spec 67 1 340
spec 66 17 2779
spec 2778 5 2780
subst 2756 2757 70 2775 2781
* 293 1
* 1 293
= 2783 2784
spec 59 18 340
spec 2785 1 2786
subst 2753 2754 70 2782 2787
gen 2788
gen 2789
gen 2790
mp 74 2751 2791
intro 2792
* 17 2012
* 17 160
+ 62 2795
= 2794 2796
imp 65 2797
all 2798
* 5 530
* 5 0
+ 52 2801
= 2800 2802
ind 65
* 17 539
= 2805 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2809 2810
= 1 827
mul0 5
law 2813
refl 2801
law 2815
subst 2812 2801 0 2814 2816
refl 2808
law 2818
subst 2811 0 2801 2817 2819
= 1 2809
add0 52
law 2822
subst 2821 2808 52 2823 2819
subst 2807 2808 2802 2820 2824
= 2805 63
refl 2800
law 2827
subst 2826 530 1 546 2828
subst 2806 52 2802 2825 2829
mp 2803 2804 2830
* 99 2026
= 2832 1
* 17 9
s 18
* 99 2835
= 2836 1
+ 61 17
* 99 18
+ 2839 99
= 2840 1
+ 64 17
* 99 17
+ 2843 122
+ 2844 99
= 2845 1
+ 63 17
+ 62 2847
+ 122 99
+ 2843 2849
+ 2843 1
= 2850 2851
* 99 6
= 1 2853
mulS 17 1
law 2855
refl 2795
law 2857
subst 2854 2795 2847 2856 2858
refl 2848
law 2860
subst 2852 2847 2795 2859 2861
+ 2844 1
+ 2843 2762
= 2863 2864
* 114 99
+ 2866 5
+ 2867 1
+ 2866 8
= 2868 2869
all 2870
spec 23 62 340
spec 2871 63 2872
spec 2865 17 2873
subst 2846 2848 2796 2862 2874
= 2840 1767
refl 2838
law 2877
subst 2876 61 64 340 2878
subst 2841 2842 2796 2875 2879
mulS 17 8
law 2881
subst 2837 2838 2796 2880 2882
= 2832 194
addS 5 1
law 2885
refl 2794
law 2887
subst 2884 2012 9 2886 2888
subst 2833 2834 2796 2883 2889
intro 2890
gen 2891
mp 2799 2831 2892
gen 2893
gen 2894
mp 68 2793 2895
intro 2896
* 5 160
* 160 5
= 2898 2899
imp 58 2900
all 2901
= 2742 48
ind 58
= 2801 1
* 0 5
= 1 2906
spec 49 1 340
refl 48
law 2909
subst 2907 48 0 2908 2910
subst 2905 0 48 2911 2746
mp 2903 2904 2912
* 17 6
= 2914 1
+ 52 5
+ 62 17
= 2917 1
+ 57 5
* 6 17
= 1 2920
spec 55 1 340
spec 54 5 2922
refl 2899
law 2924
subst 2921 2899 2919 2923 2925
= 2917 42
refl 2916
law 2928
subst 2927 52 57 340 2929
subst 2918 2919 2899 2926 2930
mulS 5 1
law 2932
subst 2915 2916 2899 2931 2933
intro 2934
gen 2935
mp 2902 2913 2936
gen 2937
mp 60 2897 2938
intro 2939
* 6 160
+ 2898 160
= 2941 2942
imp 54 2943
all 2944
* 160 0
+ 2742 0
= 2946 2947
ind 54
* 6 0
= 2950 1
= 0 1
+ 2801 0
= 1 2953
add0 2742
law 2955
refl 2947
law 2957
subst 2954 2947 2742 2956 2958
= 1 2801
refl 2742
law 2961
subst 2960 2742 0 2746 2962
subst 2952 2742 2947 2959 2963
mul0 160
law 2965
subst 2951 0 2947 2964 2966
mp 2948 2949 2967
* 143 6
= 2969 1
+ 51 6
* 143 5
+ 2972 143
= 2973 1
+ 53 6
+ 62 5
+ 2976 143
= 2977 1
+ 53 5
s 2979
+ 2976 17
s 2981
= 2982 1
+ 2916 1
s 2984
+ 2917 5
s 2986
= 2987 1
+ 2916 160
+ 2917 6
= 2990 2014
= 1 2914
refl 2898
law 2993
subst 2992 2898 2916 2933 2994
refl 2989
law 2996
subst 2991 2916 2898 2995 2997
= 1 2990
addS 2916 1
law 3000
subst 2999 2989 2985 3001 2997
subst 2988 2989 2942 2998 3002
= 2982 160
+ 2976 1
+ 2810 5
= 3005 3006
+ 2843 5
+ 3008 1
+ 2851 5
= 3009 3010
all 3011
spec 29 52 340
spec 3012 1 3013
spec 3007 5 3014
refl 2980
law 3016
subst 3004 2979 2984 3015 3017
subst 2983 2985 2942 3003 3018
addS 53 5
law 3020
subst 2978 2980 2942 3019 3021
= 2973 2018
refl 2971
law 3024
subst 3023 51 53 340 3025
subst 2974 2975 2942 3022 3026
mulS 6 1
law 3028
subst 2970 2971 2942 3027 3029
intro 3030
gen 3031
mp 2945 2968 3032
gen 3033
mp 56 2940 3034
intro 3035
* 0 160
= 3037 0
imp 49 3038
all 3039
* 0 0
= 3041 0
ind 49
mul0 0
law 3044
mp 3042 3043 3045
* 0 6
= 3047 1
+ 48 0
+ 2906 0
= 3050 1
add0 48
law 3052
subst 3051 48 0 340 3053
mulS 0 1
law 3055
subst 3048 3049 0 3054 3056
intro 3057
gen 3058
mp 3040 3046 3059
mp 50 3036 3060
intro 3061
= 100 25
= 99 17
imp 3063 3064
= 115 8
= 114 5
imp 3066 3067
all 3068
spec 40 17 340
spec 3069 5 3070
spec 3065 1 3071
= 133 1
= 2118 1
spec 14 5 1799
subst 3074 13 8 3075 340
subst 3073 42 8 3076 2161
mp 36 3072 3077
intro 3078
gen 3079
gen 3080
gen 3081
mp 47 3062 3082
intro 3083
+ 17 160
= 3085 2012
imp 3086 37
imp 38 3087
all 3088
= 539 530
imp 3090 91
ind 38
subst 2719 530 1 546 340
subst 833 539 1 3093 728
intro 3094
mp 3091 3092 3095
= 2113 9
inj 25 8
law 3098
+ 99 6
= 3100 1
subst 3101 2012 9 2886 340
= 1 3100
addS 17 1
law 3104
refl 3085
law 3106
subst 3103 3085 2113 3105 3107
subst 2116 3085 9 3102 3108
mp 3097 3099 3109
mp 36 340 3110
intro 3111
intro 3112
gen 3113
mp 3089 3096 3114
gen 3115
gen 3116
mp 41 3084 3117
intro 3118
+ 99 18
= 3120 1
+ 293 5
= 3122 1
+ 1271 1
+ 237 1
+ 17 100
= 3125 3126
spec 2247 17 2248
spec 3127 1 3128
= 3122 13
spec 2129 5 2130
refl 19
law 3132
subst 3130 18 1271 3131 3133
subst 3123 3124 31 3129 3134
= 1 3122
+ 293 1
+ 99 25
= 3137 3138
spec 958 5 959
spec 3139 1 3140
subst 3136 19 20 3141 3133
subst 3121 19 31 3135 3142
gen 3143
gen 3144
gen 3145
mp 35 3119 3146
intro 3147
+ 17 13
+ 133 17
= 1 3150
spec 958 1 959
spec 2246 5 3152
refl 26
law 3154
subst 3151 26 3149 3153 3155
= 3120 100
refl 20
law 3158
subst 3157 8 13 1303 3159
subst 3121 3149 26 3156 3160
subst 3123 20 26 3161 3141
gen 3162
gen 3163
gen 3164
mp 30 3148 3165
intro 3166
+ 18 160
+ 17 2012
= 3168 3169
imp 21 3170
all 3171
+ 8 0
+ 5 530
= 3173 3174
ind 21
+ 18 0
= 3177 1
= 18 25
= 1 539
refl 530
law 3181
subst 3180 530 1 546 3182
subst 3179 1 530 3183 738
add0 8
law 3185
subst 3178 8 3174 3184 3186
mp 3175 3176 3187
+ 293 6
= 3189 1
s 19
s 3122
= 3192 1
s 20
s 3120
= 3195 1
+ 17 9
+ 99 2835
= 3198 100
= 1 2026
subst 3200 2012 9 2886 2085
refl 3197
law 3202
subst 3199 9 2012 3201 3203
= 1 3198
addS 17 8
law 3206
subst 3205 3197 3194 3207 3203
subst 3196 3197 3169 3204 3208
= 3192 160
refl 3191
law 3211
subst 3210 19 20 340 3212
subst 3193 3194 3169 3209 3213
addS 18 1
law 3215
subst 3190 3191 3169 3214 3216
intro 3217
gen 3218
mp 3172 3188 3219
gen 3220
gen 3221
mp 24 3167 3222
intro 3223
+ 160 5
= 2012 3225
imp 14 3226
all 3227
= 530 2
ind 14
= 1 1343
refl 2
law 3232
subst 3231 2 1 2729 3233
subst 540 1 2 3234 546
mp 3229 3230 3235
= 2835 1
s 13
+ 6 17
= 1 3239
spec 11 1 340
spec 10 5 3241
refl 3225
law 3243
subst 3240 3225 3238 3242 3244
= 2835 160
refl 9
law 3247
subst 3246 8 13 340 3248
subst 3237 3238 3225 3245 3249
subst 2027 9 3225 3250 2886
intro 3251
gen 3252
mp 3228 3236 3253
gen 3254
mp 16 3224 3255
intro 3256
+ 6 160
s 2012
= 3258 3259
imp 10 3260
all 3261
+ 160 0
= 3263 1804
ind 10
+ 6 0
= 3266 1
subst 1979 1 530 3183 2001
add0 160
law 3269
subst 3267 160 1804 3268 3270
mp 3264 3265 3271
+ 143 6
= 3273 1
s 7
s 2028
= 3276 1
s 9
s 2835
= 3279 160
refl 3278
law 3281
subst 3280 9 2012 3201 3282
= 3276 160
refl 3275
law 3285
subst 3284 7 9 340 3286
subst 3277 3278 3259 3283 3287
addS 6 1
law 3289
subst 3274 3275 3259 3288 3290
intro 3291
gen 3292
mp 3262 3272 3293
gen 3294
mp 12 3257 3295
intro 3296
+ 0 160
= 3298 160
imp 3 3299
all 3300
+ 0 0
= 3302 0
ind 3
add0 0
law 3305
mp 3303 3304 3306
+ 0 6
= 3308 1
s 2
s 1343
= 3311 160
refl 3310
law 3313
subst 3312 2 1 340 3314
addS 0 1
law 3316
subst 3309 3310 160 3315 3317
intro 3318
gen 3319
mp 3301 3307 3320
mp 4 3297 3321"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3))))) ∧ ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))))))))) :=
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
