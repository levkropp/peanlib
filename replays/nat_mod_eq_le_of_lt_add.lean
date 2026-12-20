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
s 5
+ 17 6
+ 2 0
= 18 19
imp 20 10
all 21
imp 22 10
+ 5 6
= 24 2
imp 25 10
all 26
imp 27 10
imp 23 28
imp 16 29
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
= 165 17
imp 367 80
all 368
imp 369 80
hyp
spec 177 5 371
+ 5 108
+ 373 1
= 374 17
imp 375 80
all 376
imp 377 80
= 165 373
imp 379 80
all 380
imp 381 80
s 108
+ 383 1
= 384 273
imp 385 80
all 386
imp 387 80
+ 273 1
= 389 5
imp 390 80
all 391
imp 392 80
= 384 5
imp 394 80
all 395
imp 396 80
imp 393 397
imp 388 398
s 123
+ 400 1
= 401 17
imp 402 80
all 403
imp 404 80
= 401 5
imp 406 80
all 407
imp 408 80
imp 104 409
imp 405 410
all 411
spec 121 6 371
spec 412 42 413
spec 399 5 414
mp 382 415 371
+ 108 275
+ 17 278
= 417 418
imp 419 80
all 420
imp 421 80
imp 422 80
all 423
imp 424 80
imp 182 393
imp 425 426
v n6
* 428 5
+ 108 429
* 428 1
+ 17 431
= 430 432
imp 433 80
all 434
imp 435 80
imp 436 80
all 437
imp 438 80
+ 17 274
+ 440 1
= 441 5
imp 442 80
all 443
imp 444 80
imp 182 445
imp 439 446
all 447
spec 358 17 371
spec 448 1 449
spec 427 5 450
= 287 418
imp 452 80
all 453
imp 454 80
imp 455 80
all 456
imp 457 80
+ 17 275
+ 123 278
= 459 460
imp 461 80
all 462
imp 463 80
imp 464 80
all 465
imp 466 80
imp 458 467
+ 17 429
+ 108 431
= 469 470
imp 471 80
all 472
imp 473 80
imp 474 80
all 475
imp 476 80
imp 439 477
all 478
spec 323 17 371
spec 479 5 480
spec 468 1 481
mp 311 482 371
mp 320 451 483
imp 117 80
= 7 108
imp 486 80
all 487
imp 488 80
imp 485 489
spec 365 5 371
spec 490 1 491
mp 196 492 371
mp 363 484 493
mp 378 416 494
mp 370 372 495
intro 496
dne 497
intro 498
intro 499
gen 500
gen 501
gen 502
intro 503
= 1 5
imp 505 80
spec 206 1 371
spec 205 5 507
= 8 108
imp 509 80
all 510
imp 511 80
imp 485 512
spec 202 5 371
spec 513 1 514
mp 196 515 371
mp 200 508 516
= 17 1
imp 518 117
spec 106 5 371
spec 519 1 520
refl 1
law 522
subst 505 1 5 371 523
mp 100 521 524
mp 104 371 525
intro 526
mp 506 517 527
intro 528
gen 529
gen 530
mp 366 504 531
intro 532
= 25 164
imp 534 80
all 535
imp 536 80
= 109 383
imp 538 80
all 539
imp 540 80
imp 397 117
imp 541 542
= 124 17
imp 544 80
all 545
imp 546 80
= 124 5
imp 548 80
all 549
imp 550 80
imp 104 551
imp 547 552
all 553
spec 121 5 371
spec 554 6 555
spec 543 1 556
spec 98 5 371
mp 537 557 558
mp 182 559 371
+ 108 123
+ 561 1
= 562 17
imp 563 80
all 564
imp 565 80
= 155 17
imp 567 80
all 568
imp 569 80
= 562 131
imp 571 80
all 572
imp 573 80
+ 123 274
+ 575 1
= 576 129
imp 577 80
all 578
imp 579 80
= 130 5
imp 581 80
all 582
imp 583 80
= 576 5
imp 585 80
all 586
imp 587 80
imp 584 588
imp 580 589
+ 274 428
+ 591 1
= 592 17
imp 593 80
all 594
imp 595 80
= 592 5
imp 597 80
all 598
imp 599 80
imp 104 600
imp 596 601
all 602
spec 121 277 371
spec 603 25 604
spec 590 5 605
= 109 108
imp 607 80
all 608
imp 609 80
= 124 123
imp 611 80
all 612
imp 613 80
+ 274 1
= 615 5
imp 616 80
all 617
imp 618 80
+ 123 5
= 576 620
imp 621 80
all 622
imp 623 80
imp 619 624
imp 614 625
= 615 274
imp 627 80
all 628
imp 629 80
+ 274 17
+ 631 1
+ 274 5
= 632 633
imp 634 80
all 635
imp 636 80
imp 104 637
imp 630 638
all 639
+ 428 1
= 641 108
imp 642 80
all 643
imp 644 80
+ 428 17
+ 646 1
= 647 131
imp 648 80
all 649
imp 650 80
imp 104 651
imp 645 652
all 653
all 654
spec 140 17 371
spec 655 17 656
spec 640 108 657
spec 626 1 658
spec 88 17 371
mp 610 659 660
= 303 5
imp 662 80
all 663
imp 664 80
= 278 5
imp 666 80
all 667
imp 668 80
imp 188 619
imp 669 670
spec 230 108 371
spec 671 1 672
+ 129 278
= 287 674
imp 675 80
all 676
imp 677 80
imp 678 80
all 679
imp 680 80
imp 681 665
imp 665 681
imp 683 80
imp 682 684
+ 274 429
+ 631 431
= 686 687
imp 688 80
all 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 669
imp 669 694
imp 696 80
imp 695 697
imp 698 80
v n7
* 700 5
+ 108 701
* 700 1
+ 333 703
= 702 704
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
= 431 5
imp 712 80
all 713
imp 714 80
imp 711 715
imp 715 711
imp 717 80
imp 716 718
imp 719 80
all 720
spec 348 108 371
spec 721 17 722
spec 699 1 723
mp 682 371 371
intro 725
intro 726
mp 685 724 727
intro 728
dne 729
= 686 432
imp 731 80
all 732
imp 733 80
imp 734 80
all 735
imp 736 80
= 1 131
refl 25
law 739
subst 738 25 5 371 740
subst 737 5 25 741 371
mp 681 730 742
mp 665 673 743
mp 188 744 371
mp 551 661 745
mp 574 606 746
= 131 1
imp 748 584
spec 106 25 371
spec 749 5 750
mp 101 751 371
mp 570 747 752
intro 753
= 384 17
imp 755 80
all 756
imp 757 80
= 108 1
imp 759 80
imp 409 760
spec 185 17 371
spec 761 5 762
mp 758 763 371
+ 17 0
+ 108 0
= 766 1
= 766 109
subst 505 1 0 371 523
refl 765
law 770
subst 768 0 1 769 771
subst 767 25 5 371 772
= 1 766
add0 17
law 775
subst 774 765 17 776 771
subst 759 765 5 773 777
mp 37 764 778
intro 779
mp 188 754 780
mp 566 371 781
intro 782
gen 783
mp 103 560 784
intro 785
dne 786
intro 787
intro 788
gen 789
gen 790
gen 791
mp 359 533 792
intro 793
+ 0 303
= 312 795
imp 796 80
all 797
imp 798 80
imp 799 80
all 800
imp 801 80
+ 0 278
= 459 803
imp 804 80
all 805
imp 806 80
imp 807 80
all 808
imp 809 80
imp 810 665
spec 271 17 371
spec 811 1 812
+ 333 301
+ 766 303
= 814 815
imp 816 80
all 817
imp 818 80
imp 819 80
all 820
imp 821 80
+ 277 275
+ 765 278
= 823 824
imp 825 80
all 826
imp 827 80
imp 828 80
all 829
imp 830 80
= 417 803
imp 832 80
all 833
imp 834 80
imp 835 80
all 836
imp 837 80
imp 831 838
+ 273 429
+ 277 431
= 840 841
imp 842 80
all 843
imp 844 80
imp 845 80
all 846
imp 847 80
+ 123 429
= 849 470
imp 850 80
all 851
imp 852 80
imp 853 80
all 854
imp 855 80
imp 848 856
all 857
+ 273 701
+ 277 703
= 859 860
imp 861 80
all 862
imp 863 80
imp 864 80
all 865
imp 866 80
+ 123 701
+ 108 703
= 868 869
imp 870 80
all 871
imp 872 80
imp 873 80
all 874
imp 875 80
imp 867 876
all 877
all 878
spec 299 17 371
spec 879 1 880
spec 858 0 881
spec 839 5 882
+ 123 108
+ 884 275
= 885 418
imp 886 80
all 887
imp 888 80
imp 889 80
all 890
imp 891 80
+ 5 0
= 1 765
add0 5
law 895
refl 893
law 897
subst 894 893 5 896 898
refl 8
law 900
spec 468 8 481
mp 341 902 371
subst 467 8 8 901 903
subst 892 5 893 899 904
mp 822 883 905
mp 802 813 906
intro 907
mp 342 371 908
= 814 313
imp 910 80
all 911
imp 912 80
imp 913 80
all 914
imp 915 80
+ 884 278
= 459 917
imp 918 80
all 919
imp 920 80
imp 921 80
all 922
imp 923 80
imp 892 924
spec 479 8 480
spec 925 5 926
+ 123 0
+ 928 278
= 459 929
imp 930 80
all 931
imp 932 80
imp 933 80
all 934
imp 935 80
imp 838 831
imp 856 848
all 938
imp 876 867
all 940
all 941
spec 328 17 371
spec 942 1 943
spec 939 0 944
spec 937 5 945
imp 665 810
spec 331 17 371
spec 947 1 948
mp 250 949 371
mp 802 946 950
subst 936 8 8 901 951
subst 892 893 5 896 952
mp 916 927 953
intro 954
mp 343 909 955
intro 956
gen 957
gen 958
gen 959
mp 349 794 960
intro 961
= 302 795
imp 963 80
all 964
imp 965 80
imp 966 80
all 967
imp 968 80
* 108 0
+ 17 970
= 971 262
imp 972 80
all 973
imp 974 80
spec 967 0 371
* 17 0
+ 5 977
+ 0 67
= 978 979
spec 973 1 371
= 971 1
= 144 1
* 1 17
+ 0 144
= 1 985
= 985 1
+ 0 984
spec 3 984 371
= 985 2
* 1 108
= 238 991
spec 63 17 371
spec 992 1 993
refl 979
law 995
subst 990 67 984 994 996
subst 987 988 984 989 997
subst 986 979 984 998 996
subst 983 984 979 999 994
= 1 144
refl 67
law 1002
subst 1001 67 5 371 1003
subst 518 67 979 1000 1004
= 971 25
mul0 17
law 1007
refl 978
law 1009
subst 1006 977 0 1008 1010
subst 982 893 5 896 1011
subst 982 5 979 1005 1012
mp 980 981 1013
intro 1014
mp 975 976 1015
intro 1016
mp 969 371 1017
intro 1018
gen 1019
mp 226 371 1020
intro 1021
dne 1022
intro 1023
gen 1024
gen 1025
mp 332 962 1026
intro 1027
+ 108 274
+ 1029 429
+ 561 431
= 1030 1031
imp 1032 80
all 1033
imp 1034 80
imp 1035 80
all 1036
imp 1037 80
+ 123 428
+ 1039 701
+ 575 703
= 1040 1041
imp 1042 80
all 1043
imp 1044 80
imp 1045 80
all 1046
imp 1047 80
* 428 17
+ 1029 1049
= 1050 1031
imp 1051 80
all 1052
imp 1053 80
spec 1046 5 371
spec 1052 1 371
= 1050 1
+ 17 287
+ 274 1049
+ 108 1059
= 1060 1
+ 17 288
+ 108 849
= 1063 1
* 1 274
+ 1065 277
+ 561 429
= 1 1067
= 1067 1
+ 277 1065
* 5 428
+ 561 1071
= 1072 1
+ 1065 108
+ 17 1074
+ 1071 1
+ 108 1076
+ 1071 109
= 1077 1078
+ 123 8
+ 5 124
= 1080 1081
all 1082
spec 34 17 371
spec 1083 1065 1084
spec 1079 108 1085
+ 108 1065
+ 17 1087
+ 123 1071
+ 108 1089
= 1090 109
+ 1 123
= 124 1092
spec 15 108 371
spec 1093 1065 1094
refl 1088
law 1096
subst 1091 1087 1074 1095 1097
+ 108 124
= 562 1099
+ 620 1
= 1101 1080
all 1102
spec 23 17 371
spec 1103 108 1104
spec 1100 1065 1105
subst 1073 1088 1075 1098 1106
subst 1073 1075 1066 1086 1107
= 1067 562
* 1 428
= 431 1110
spec 63 274 371
spec 1111 1 1112
refl 279
law 1114
subst 1109 278 1065 1113 1115
subst 1069 1070 1066 1108 1116
subst 1068 279 1066 1117 1115
= 1063 109
= 849 1
= 849 124
refl 288
law 1122
subst 1121 278 1065 1113 1123
subst 1120 1087 1074 1095 1124
refl 1062
law 1126
subst 1119 288 1074 1125 1127
subst 1064 1075 1066 1086 1128
subst 1064 1066 279 1118 1129
= 1060 109
refl 1058
law 1132
subst 1131 287 288 371 1133
subst 1061 1062 279 1130 1134
* 5 274
+ 1136 273
= 1 1060
+ 1136 123
+ 17 1139
* 17 428
+ 1141 1
+ 108 1142
+ 1141 109
= 1143 1144
spec 1083 1136 1084
spec 1145 123 1146
= 1059 1
+ 123 1136
+ 1 274
= 615 1150
spec 15 123 371
spec 1151 1136 1152
= 1059 615
spec 1111 5 1112
refl 287
law 1156
subst 1154 275 1136 1155 1157
subst 1148 1149 1139 1153 1158
subst 1131 287 1139 1159 1133
subst 1061 1140 1137 1147 1160
subst 1138 1058 1137 1161 1133
+ 273 1136
+ 1029 1141
= 1164 1
+ 17 1149
+ 274 1141
+ 108 1167
= 1168 109
refl 1166
law 1170
subst 1169 1149 1139 1153 1171
+ 1029 1
+ 108 615
= 1173 1174
spec 1103 123 1104
spec 1175 1136 1176
subst 1165 1166 1140 1172 1177
subst 1165 1140 1137 1147 1178
= 1050 1173
refl 276
law 1181
subst 1180 275 1136 1155 1182
subst 1057 1163 1137 1179 1183
subst 1057 1137 1058 1162 1184
subst 1057 1058 279 1135 1185
mp 280 1056 1186
intro 1187
mp 1054 1055 1188
intro 1189
mp 1048 371 1190
intro 1191
gen 1192
mp 291 371 1193
intro 1194
dne 1195
mp 1038 371 1196
intro 1197
gen 1198
mp 294 371 1199
intro 1200
dne 1201
intro 1202
gen 1203
gen 1204
gen 1205
gen 1206
mp 329 1028 1207
intro 1208
= 417 460
imp 1210 80
all 1211
imp 1212 80
imp 1213 80
all 1214
imp 1215 80
+ 274 431
= 849 1217
imp 1218 80
all 1219
imp 1220 80
imp 1221 80
all 1222
imp 1223 80
spec 1222 1 371
= 304 302
spec 1211 5 371
* 274 17
+ 123 1228
= 1 1229
refl 302
law 1231
subst 1230 302 304 371 1232
mp 1226 1227 1233
intro 1234
mp 1213 1225 1235
intro 1236
mp 1224 371 1237
intro 1238
gen 1239
mp 307 371 1240
intro 1241
dne 1242
mp 1216 371 1243
intro 1244
gen 1245
mp 310 371 1246
intro 1247
dne 1248
intro 1249
gen 1250
gen 1251
gen 1252
mp 324 1209 1253
intro 1254
+ 123 431
= 686 1256
imp 1257 80
all 1258
imp 1259 80
imp 1260 80
all 1261
imp 1262 80
+ 428 701
+ 274 703
= 1264 1265
imp 1266 80
all 1267
imp 1268 80
imp 1269 80
all 1270
imp 1271 80
= 1059 1256
imp 1273 80
all 1274
imp 1275 80
spec 1270 5 371
spec 1274 1 371
= 1058 1062
+ 1 1059
+ 1 849
= 1280 1281
= 1059 849
imp 1282 1283
* 700 108
+ 428 1285
+ 1 1286
= 1287 13
= 1286 5
imp 1288 1289
all 1290
spec 46 287 371
spec 1291 288 1292
spec 1284 17 1293
= 1 1063
subst 1295 1062 1066 1129 1127
subst 1069 1066 1062 1296 1117
subst 1057 279 1062 1297 371
= 1 1050
subst 1299 276 1137 1184 1182
subst 1061 1137 276 1300 1161
subst 1061 276 1062 1298 1301
mp 1279 1294 1302
mp 289 1278 1303
intro 1304
mp 1276 1277 1305
intro 1306
mp 1272 371 1307
intro 1308
gen 1309
mp 282 371 1310
intro 1311
dne 1312
mp 1263 371 1313
intro 1314
gen 1315
mp 285 371 1316
intro 1317
dne 1318
intro 1319
gen 1320
gen 1321
gen 1322
gen 1323
mp 300 1255 1324
intro 1325
= 303 108
imp 1327 80
all 1328
imp 1329 80
+ 108 142
= 303 1331
imp 1332 80
all 1333
imp 1334 80
= 303 142
imp 1336 80
all 1337
imp 1338 80
= 278 620
imp 1340 80
all 1341
imp 1342 80
= 278 123
imp 1344 80
all 1345
imp 1346 80
imp 1343 1347
imp 669 1348
= 431 18
imp 1350 80
all 1351
imp 1352 80
= 431 17
imp 1354 80
all 1355
imp 1356 80
imp 1353 1357
imp 715 1358
all 1359
spec 259 108 371
spec 1360 17 1361
spec 1349 144 1362
= 144 144
spec 1337 5 371
refl 144
law 1366
mp 1364 1365 1367
intro 1368
mp 1339 1363 1369
= 238 261
spec 1333 1 371
= 301 1
= 1 1331
refl 261
law 1375
subst 1374 261 262 371 1376
+ 0 301
= 1 1378
= 1378 1
+ 0 991
spec 3 991 371
= 1378 2
* 1 123
= 303 1384
spec 63 108 371
spec 1385 1 1386
refl 262
law 1388
subst 1383 238 991 1387 1389
subst 1380 1381 991 1382 1390
subst 1379 262 991 1391 1389
subst 1373 991 262 1392 1387
subst 1373 262 261 1377 1393
mp 1371 1372 1394
intro 1395
mp 1335 1370 1396
mp 1330 371 1397
intro 1398
gen 1399
mp 265 371 1400
intro 1401
dne 1402
mp 242 371 1403
intro 1404
gen 1405
mp 268 371 1406
intro 1407
dne 1408
intro 1409
gen 1410
gen 1411
mp 272 1326 1412
intro 1413
+ 5 17
= 238 1415
imp 1416 80
all 1417
imp 1418 80
= 303 17
imp 1420 80
all 1421
imp 1422 80
= 303 18
imp 1424 80
all 1425
imp 1426 80
imp 1427 665
imp 1423 1428
= 278 17
imp 1430 80
all 1431
imp 1432 80
= 278 18
imp 1434 80
all 1435
imp 1436 80
imp 1437 669
imp 1433 1438
all 1439
spec 254 17 371
spec 1440 1 1441
spec 1429 5 1442
mp 250 1443 371
= 25 42
spec 15 5 371
spec 1445 1 1446
subst 665 8 13 1447 371
mp 1419 1444 1448
intro 1449
intro 1450
gen 1451
gen 1452
gen 1453
mp 260 1414 1454
intro 1455
= 303 333
imp 1457 80
all 1458
= 278 108
imp 1460 80
all 1461
imp 1462 80
+ 884 1
= 1464 123
imp 1465 80
all 1466
imp 1467 80
= 17 0
= 1 108
refl 17
law 1471
subst 1470 17 0 371 1472
spec 83 123 371
subst 715 0 17 1473 1474
intro 1475
= 109 0
imp 1477 80
all 1478
imp 1479 80
spec 236 17 371
+ 0 123
= 562 1482
imp 1483 80
all 1484
imp 1485 80
+ 0 5
= 1101 1487
imp 1488 80
all 1489
imp 1490 80
= 124 0
imp 1492 80
all 1493
imp 1494 80
imp 1491 1495
+ 633 1
= 1497 18
imp 1498 80
all 1499
imp 1500 80
= 615 17
imp 1502 80
all 1503
imp 1504 80
imp 1501 1505
all 1506
spec 162 17 371
spec 1507 0 1508
spec 1496 108 1509
= 1464 1482
imp 1511 80
all 1512
imp 1513 80
= 562 884
imp 1515 80
all 1516
imp 1517 80
+ 274 123
= 576 1519
imp 1520 80
all 1521
imp 1522 80
+ 1519 1
= 1524 5
imp 1525 80
all 1526
imp 1527 80
imp 1528 588
imp 1523 1529
+ 0 108
spec 603 333 604
spec 1530 1531 1532
= 277 333
= 561 1
imp 1535 588
spec 106 277 371
spec 1536 333 1537
= 1 884
spec 1093 17 1094
refl 333
law 1541
subst 1539 333 277 1540 1542
mp 1534 1538 1543
mp 1518 1533 1544
= 124 1482
imp 1546 80
all 1547
imp 1548 80
= 1524 274
imp 1550 80
all 1551
imp 1552 80
imp 619 1528
imp 1553 1554
+ 428 274
+ 1556 1
= 1557 17
imp 1558 80
all 1559
imp 1560 80
= 1557 5
imp 1562 80
all 1563
imp 1564 80
imp 104 1565
imp 1561 1566
all 1567
spec 121 333 371
spec 1568 108 1569
spec 1555 1531 1570
mp 1468 1571 371
= 108 1531
= 123 1
imp 1574 619
spec 106 108 371
spec 1575 1531 1576
= 1 1482
spec 3 108 371
refl 1531
law 1580
subst 1578 1531 108 1579 1581
mp 1573 1577 1582
mp 1549 1572 1583
mp 1514 1545 1584
mp 1486 1510 1585
mp 1480 1481 1586
mp 1469 1476 1587
intro 1588
+ 275 1
= 1590 123
imp 1591 80
all 1592
imp 1593 80
= 1464 275
imp 1595 80
all 1596
imp 1597 80
= 1524 1049
imp 1599 80
all 1600
imp 1601 80
+ 1049 1
= 1603 5
imp 1604 80
all 1605
imp 1606 80
imp 1607 1528
imp 1602 1608
spec 1568 303 1569
spec 1609 108 1610
= 333 303
= 884 1
imp 1613 1528
spec 106 333 371
spec 1614 303 1615
= 1 275
refl 303
law 1618
subst 1617 303 333 371 1619
mp 1612 1616 1620
mp 1598 1611 1621
+ 1228 1
= 1623 123
imp 1624 80
all 1625
imp 1626 80
= 1590 1228
imp 1628 80
all 1629
imp 1630 80
* 428 108
= 1603 1632
imp 1633 80
all 1634
imp 1635 80
+ 1632 1
= 1637 5
imp 1638 80
all 1639
imp 1640 80
imp 1641 1607
imp 1636 1642
+ 1285 1
= 1644 17
imp 1645 80
all 1646
imp 1647 80
= 1644 5
imp 1649 80
all 1650
imp 1651 80
imp 104 1652
imp 1648 1653
all 1654
spec 121 303 371
spec 1655 301 1656
spec 1643 108 1657
= 641 428
imp 1659 80
all 1660
imp 1661 80
= 1603 429
imp 1663 80
all 1664
imp 1665 80
imp 104 1666
imp 1662 1667
+ 700 1
= 1669 700
imp 1670 80
all 1671
imp 1672 80
* 700 17
+ 1674 1
= 1675 701
imp 1676 80
all 1677
imp 1678 80
imp 104 1679
imp 1673 1680
all 1681
v n8
+ 1683 1
= 1684 108
imp 1685 80
all 1686
imp 1687 80
* 1683 17
+ 1689 1
= 1690 144
imp 1691 80
all 1692
imp 1693 80
imp 104 1694
imp 1688 1695
all 1696
all 1697
spec 153 123 371
spec 1698 123 1699
spec 1682 1 1700
spec 1668 5 1701
spec 88 123 371
mp 630 1702 1703
mp 200 1704 516
mp 1631 1658 1705
= 301 108
= 1228 1
imp 1708 1641
spec 106 301 371
spec 1709 108 1710
mp 1707 1711 371
mp 1627 1706 1712
mp 1594 1622 1713
mp 1468 1589 1714
mp 1463 371 1715
intro 1716
= 431 123
imp 1718 80
all 1719
imp 1720 80
spec 1719 1 371
= 460 884
+ 1 429
= 1724 1092
= 429 123
imp 1725 1726
+ 1 1674
= 1728 13
= 1674 5
imp 1729 1730
all 1731
spec 46 278 371
spec 1732 108 1733
spec 1727 123 1734
= 686 1
+ 1228 278
+ 1632 429
= 1738 1
* 274 25
* 428 131
= 1741 1
= 1741 431
refl 1740
law 1744
subst 1743 25 5 371 1745
subst 1742 275 884 371 1746
= 1 1741
* 428 109
+ 1632 431
= 1749 1750
* 700 8
+ 701 703
= 1752 1753
all 1754
spec 71 274 371
spec 1755 17 1756
spec 1751 1 1757
subst 1748 1740 1737 1758 1745
subst 1739 1740 884 1747 1759
= 686 1724
= 1 1632
refl 1228
law 1763
subst 1762 1228 123 371 1764
refl 460
law 1766
subst 1761 123 1228 1765 1767
subst 1736 1737 884 1760 1768
mp 1723 1735 1769
mp 1460 1722 1770
intro 1771
mp 1721 371 1772
intro 1773
gen 1774
mp 103 371 1775
intro 1776
dne 1777
mp 1463 371 1778
intro 1779
mp 196 1717 1780
intro 1781
dne 1782
mp 1463 371 1783
intro 1784
gen 1785
mp 1459 371 1786
intro 1787
dne 1788
mp 1423 371 1789
intro 1790
gen 1791
mp 241 371 1792
intro 1793
dne 1794
intro 1795
intro 1796
gen 1797
gen 1798
gen 1799
mp 255 1456 1800
intro 1801
spec 210 1 371
spec 209 0 1803
mp 235 1804 371
spec 93 1 371
mp 93 1805 1806
intro 1807
gen 1808
mp 237 1802 1809
intro 1810
+ 144 1
= 1812 17
imp 1813 80
all 1814
imp 1815 80
= 109 144
imp 1817 80
all 1818
imp 1819 80
= 124 142
imp 1821 80
all 1822
imp 1823 80
= 143 5
imp 1825 80
all 1826
imp 1827 80
imp 1828 551
imp 1824 1829
imp 104 619
imp 1505 1831
all 1832
spec 121 17 371
spec 1833 67 1834
spec 1830 5 1835
= 124 301
imp 1837 80
all 1838
imp 1839 80
imp 216 1840
spec 222 17 371
spec 1841 1 1842
= 0 1
imp 1844 80
imp 1845 216
imp 93 1846
spec 206 0 371
spec 1847 1 1848
mp 93 1849 1806
refl 0
law 1851
subst 187 0 1 371 1852
mp 187 371 1853
intro 1854
mp 1845 1850 1855
mp 216 1843 1856
mp 1820 1836 1857
imp 983 1828
spec 106 67 371
spec 1859 5 1860
mp 224 1861 371
mp 1816 1858 1862
intro 1863
= 5 0
= 144 238
subst 1866 1 0 371 1003
subst 983 977 0 1008 1867
subst 518 67 0 1868 1004
mp 1865 371 1869
intro 1870
mp 188 1864 1871
mp 113 371 1872
intro 1873
gen 1874
mp 226 371 1875
intro 1876
dne 1877
intro 1878
intro 1879
gen 1880
gen 1881
mp 231 1811 1882
intro 1883
* 17 51
+ 1885 1
= 1886 66
imp 1887 80
all 1888
imp 1889 80
= 25 1885
imp 1891 80
all 1892
imp 1893 80
* 108 51
= 109 1895
imp 1896 80
all 1897
imp 1898 80
+ 1895 1
= 1900 5
imp 1901 80
all 1902
imp 1903 80
imp 1904 117
imp 1899 1905
* 5 51
spec 554 1907 555
spec 1906 56 1908
= 5 1907
spec 519 1907 520
= 1 1885
spec 53 5 371
refl 1907
law 1914
subst 1912 1907 5 1913 1915
mp 1910 1911 1916
mp 1894 1909 1917
= 25 17
imp 1919 80
all 1920
imp 1921 80
= 1900 144
imp 1923 80
all 1924
imp 1925 80
imp 216 1926
imp 610 1927
= 143 301
imp 1929 80
all 1930
imp 1931 80
imp 104 1932
imp 614 1933
all 1934
= 615 108
imp 1936 80
all 1937
imp 1938 80
= 1623 144
imp 1940 80
all 1941
imp 1942 80
imp 104 1943
imp 1939 1944
all 1945
all 1946
spec 153 5 371
spec 1947 5 1948
spec 1935 51 1949
spec 1928 1 1950
spec 88 5 371
mp 1922 1951 1952
mp 216 1953 371
mp 1890 1918 1954
intro 1955
gen 1956
gen 1957
mp 223 1884 1958
intro 1959
imp 104 397
imp 758 1961
spec 412 1 413
spec 1962 5 1963
imp 518 80
imp 1965 397
imp 117 1966
spec 206 5 371
spec 1967 1 1968
mp 104 1969 371
mp 183 1970 371
mp 182 1964 1971
mp 200 1972 371
mp 370 372 1973
intro 1974
dne 1975
intro 1976
intro 1977
gen 1978
gen 1979
mp 211 1960 1980
intro 1981
spec 194 1 371
mp 188 1983 371
= 401 108
imp 1985 80
all 1986
imp 1987 80
spec 1986 1 371
+ 400 5
= 1990 1
= 1 129
refl 131
law 1993
subst 1992 131 17 371 1994
subst 1470 17 131 1995 1472
= 1990 124
= 1 17
refl 5
law 1999
subst 1998 5 189 371 2000
+ 1 108
+ 51 2002
+ 108 189
+ 123 6
= 1 2005
= 2005 1
+ 108 212
+ 51 5
+ 123 2009
= 2010 1
+ 51 109
+ 51 620
= 2013 212
spec 1093 1 1094
refl 2012
law 2016
subst 2014 109 2002 2015 2017
+ 123 212
+ 51 124
= 2019 2020
+ 274 8
+ 5 615
= 2022 2023
all 2024
spec 34 108 371
spec 2025 51 2026
spec 2021 1 2027
subst 2011 2012 2003 2018 2028
= 2005 124
= 6 1
+ 1 51
spec 15 1 371
spec 14 51 2033
+ 5 51
= 1 2035
= 2035 1
+ 1 0
s 2038
s 893
= 2040 189
add0 1
law 2042
refl 2039
law 2044
subst 2041 2038 1 2043 2045
addS 1 0
law 2047
subst 2037 2039 189 2046 2048
refl 2032
law 2050
subst 2036 2032 189 2049 2051
subst 2031 2032 212 2034 2052
refl 2004
law 2054
subst 2030 189 212 2053 2055
subst 2007 2008 2003 2029 2056
subst 2006 2004 2003 2057 2055
+ 51 108
+ 2059 1
+ 51 123
+ 2061 5
= 2062 1
+ 2061 1
= 2064 2020
+ 2009 1
+ 51 8
= 2066 2067
all 2068
spec 23 51 371
spec 2069 108 2070
spec 2065 1 2071
subst 2063 2012 2003 2018 2072
= 1990 13
= 400 1
+ 108 51
spec 1093 51 1094
+ 123 51
= 1 2078
= 2078 1
s 766
s 928
= 2082 189
add0 108
law 2084
refl 2081
law 2086
subst 2083 766 108 2085 2087
addS 108 0
law 2089
subst 2080 2081 383 2088 2090
refl 2076
law 2092
subst 2079 2076 383 2091 2093
subst 2075 2076 2059 2077 2094
refl 384
law 2096
subst 2074 383 2059 2095 2097
subst 1991 2060 2003 2073 2098
subst 1991 2003 2004 2058 2099
subst 1997 189 5 2001 2100
subst 1991 131 17 1996 2101
mp 755 1989 2102
intro 2103
mp 1988 371 2104
intro 2105
gen 2106
mp 192 1984 2107
intro 2108
dne 2109
mp 758 371 2110
intro 2111
= 108 109
subst 2113 0 1 769 777
subst 759 25 5 371 2114
mp 37 371 2115
intro 2116
dne 2117
mp 758 371 2118
intro 2119
mp 188 2112 2120
intro 2121
dne 2122
mp 758 371 2123
intro 2124
gen 2125
mp 103 371 2126
intro 2127
dne 2128
intro 2129
intro 2130
gen 2131
gen 2132
mp 207 1982 2133
intro 2134
imp 182 80
= 8 164
imp 2137 80
all 2138
imp 2139 80
imp 2136 2140
all 2141
imp 202 2142
all 2143
imp 93 80
imp 2145 235
all 2146
ind 202
mp 93 371 1806
intro 2149
dne 2150
intro 2151
gen 2152
mp 2147 2148 2153
= 25 383
imp 2155 80
all 2156
imp 2157 80
= 8 400
imp 2159 80
all 2160
imp 2161 80
spec 171 1 371
spec 170 17 2163
imp 551 80
= 8 123
imp 2166 80
all 2167
imp 2168 80
imp 2165 2169
spec 2170 1 371
= 401 6
imp 2172 80
all 2173
imp 2174 80
imp 551 2175
spec 171 17 371
spec 2176 1 2177
mp 117 2178 371
subst 409 189 5 2001 2179
mp 758 371 2180
intro 2181
mp 485 2171 2182
mp 512 2164 2183
subst 2162 189 5 2001 2184
mp 2158 371 2185
intro 2186
gen 2187
mp 192 1984 2188
intro 2189
dne 2190
mp 2140 371 2191
intro 2192
= 8 383
imp 2194 80
all 2195
imp 2196 80
spec 93 6 371
subst 2197 0 1 769 2198
mp 2140 371 2199
intro 2200
mp 188 2193 2201
intro 2202
dne 2203
intro 2204
gen 2205
intro 2206
gen 2207
mp 2144 2154 2208
mp 203 2135 2209
intro 2210
= 189 0
imp 2212 80
= 6 189
imp 2214 80
all 2215
imp 2216 80
imp 2213 2217
imp 194 2218
all 2219
= 0 0
imp 2221 80
= 0 189
imp 2223 80
all 2224
imp 2225 80
imp 2222 2226
ind 194
mp 2221 371 1852
intro 2229
dne 2230
intro 2231
mp 2227 2228 2232
= 189 189
spec 2215 1 371
refl 189
law 2236
mp 2234 2235 2237
intro 2238
intro 2239
intro 2240
gen 2241
mp 2220 2233 2242
mp 195 2211 2243
intro 2244
mp 182 1964 371
spec 106 1 371
spec 105 5 2247
subst 1998 5 1 371 2000
mp 505 2248 2249
mp 200 2246 2250
mp 370 372 2251
intro 2252
intro 2253
gen 2254
gen 2255
mp 186 2245 2256
intro 2257
nz 1
law 2259
+ 5 189
= 2261 893
+ 1 6
= 2263 2038
= 6 0
imp 2264 2265
+ 1 164
= 2267 13
= 164 5
imp 2268 2269
all 2270
spec 46 189 371
spec 2271 0 2272
spec 2266 5 2273
+ 17 6
= 2275 1
+ 164 5
= 2277 1
subst 2278 5 893 899 371
+ 51 13
= 1 2277
+ 51 17
+ 2282 5
= 2283 1
+ 51 18
= 2285 212
refl 2067
law 2287
subst 2286 8 13 1447 2288
+ 2282 1
+ 51 25
= 2290 2291
spec 2069 5 2070
spec 2292 1 2293
subst 2284 2067 2280 2289 2294
= 2277 13
= 164 1
spec 1445 51 1446
+ 17 51
= 1 2299
= 2299 1
s 765
= 2302 189
refl 2040
law 2304
subst 2303 893 5 896 2305
addS 5 0
law 2307
subst 2301 2040 6 2306 2308
refl 2035
law 2310
subst 2300 2035 6 2309 2311
subst 2297 2035 2009 2298 2312
refl 7
law 2314
subst 2296 6 2009 2313 2315
subst 2278 2066 2280 2295 2316
subst 2281 7 2280 2317 2315
+ 5 212
+ 17 2009
= 2320 1
+ 17 212
= 2322 2291
+ 108 8
+ 5 109
= 2324 2325
all 2326
spec 34 5 371
spec 2327 51 2328
spec 2323 1 2329
subst 2321 2067 2280 2289 2330
= 2275 25
refl 2261
law 2333
subst 2332 189 212 2053 2334
subst 2276 2319 2280 2331 2335
subst 2276 2280 7 2318 2336
subst 2276 7 893 2279 2337
mp 2262 2274 2338
mp 2212 2260 2339
mp 80 371 2340
intro 2341
gen 2342
mp 175 371 2343
intro 2344
dne 2345
intro 2346
gen 2347
mp 178 2258 2348
intro 2349
= 384 164
imp 2351 80
all 2352
imp 2353 80
spec 2352 1 371
+ 383 5
= 2356 189
subst 1998 5 25 741 2000
= 2356 1
+ 51 42
s 25
s 131
= 1 2362
= 2362 1
+ 42 51
+ 373 51
= 2366 1
+ 1 2282
= 2319 2067
spec 34 1 371
spec 33 51 2370
spec 2369 17 2371
+ 1 2299
+ 5 2076
= 2374 8
= 109 2002
spec 15 17 371
spec 2376 51 2377
refl 2373
law 2379
subst 2375 2299 2282 2378 2380
= 374 2325
spec 23 1 371
spec 22 17 2383
spec 2382 51 2384
subst 2367 2373 2368 2381 2385
subst 2367 2368 2360 2372 2386
s 42
= 1 2366
+ 42 0
s 2390
+ 373 0
s 2392
= 2393 189
add0 42
law 2395
refl 2391
law 2397
subst 2394 2390 42 2396 2398
addS 42 0
law 2400
subst 2367 2391 2388 2399 2401
refl 2365
law 2403
subst 2389 2365 2388 2402 2404
= 2362 189
spec 2376 1 2377
refl 2361
law 2408
subst 2406 25 42 2407 2409
subst 2364 2388 2365 2405 2410
subst 2364 2365 2360 2387 2411
subst 2363 2361 2360 2412 2409
+ 2059 5
= 2414 1
+ 51 131
= 2416 212
refl 2291
law 2418
subst 2417 25 42 2407 2419
= 2060 2012
spec 2069 17 2070
spec 2421 1 2422
subst 2415 2291 2360 2420 2423
= 2356 13
= 383 1
= 1 2076
= 2076 1
= 2081 189
refl 2302
law 2430
subst 2429 765 17 776 2431
addS 17 0
law 2433
subst 2428 2302 164 2432 2434
refl 2299
law 2436
subst 2427 2299 164 2435 2437
subst 2426 2299 2282 2378 2438
refl 165
law 2440
subst 2425 164 2282 2439 2441
subst 2359 2290 2360 2424 2442
subst 2359 2360 2361 2413 2443
subst 2357 25 5 2358 2444
mp 166 2355 2445
intro 2446
mp 2354 371 2447
intro 2448
gen 2449
mp 103 371 2450
intro 2451
dne 2452
intro 2453
gen 2454
gen 2455
mp 172 2350 2456
intro 2457
spec 126 1 371
+ 109 5
= 2460 18
= 1101 109
= 620 108
imp 2462 2463
= 632 8
= 631 5
imp 2465 2466
all 2467
spec 40 109 371
spec 2468 17 2469
spec 2464 5 2470
+ 620 17
= 2472 1
+ 1 373
+ 129 5
= 1 2475
= 2475 1
+ 273 5
= 2478 1
+ 5 2002
spec 2327 1 2328
spec 32 108 2481
+ 17 620
= 2483 25
refl 2325
law 2485
subst 2484 109 2002 2015 2486
+ 17 124
= 389 2488
= 155 2324
all 2490
spec 23 5 371
spec 2491 108 2492
spec 2489 1 2493
subst 2479 2325 2480 2487 2494
subst 2479 2480 2474 2482 2495
= 2475 13
spec 1093 5 1094
refl 155
law 2499
subst 2497 131 373 2498 2500
subst 2477 374 2474 2496 2501
subst 2476 155 2474 2502 2500
+ 2002 5
+ 5 123
+ 2505 17
= 2506 1
+ 1 131
+ 5 129
= 2509 8
refl 2508
law 2511
subst 2510 131 373 2498 2512
+ 2505 1
= 2514 1081
spec 22 108 2383
spec 2515 5 2516
subst 2507 2508 2474 2513 2517
= 2472 42
refl 2460
law 2520
subst 2519 109 2002 2015 2521
subst 2473 2504 2474 2518 2522
subst 2473 2474 155 2503 2523
subst 2473 155 18 371 2524
mp 2461 2471 2525
mp 110 2459 2526
intro 2527
mp 128 371 2528
intro 2529
gen 2530
mp 158 371 2531
intro 2532
dne 2533
intro 2534
gen 2535
gen 2536
gen 2537
mp 163 2458 2538
intro 2539
* 274 108
+ 2541 1
= 2542 142
imp 2543 80
all 2544
imp 2545 80
* 428 123
+ 2547 1
= 2548 2541
imp 2549 80
all 2550
imp 2551 80
* 5 108
+ 2553 303
+ 2541 2554
= 2555 142
spec 2550 2554 371
* 17 123
+ 2558 61
+ 2547 2559
= 2560 991
= 1 274
= 1 646
refl 633
law 2564
subst 2563 633 123 371 2565
refl 123
law 2567
subst 2562 123 633 2566 2568
* 646 5
+ 2558 2570
+ 2547 2571
* 646 1
= 2572 2573
= 1 620
refl 109
law 2576
subst 2575 109 17 371 2577
subst 1470 17 109 2578 1472
= 2572 1
* 108 274
+ 2553 2581
+ 1065 2582
+ 61 2583
* 633 109
* 646 620
= 1 2586
= 2586 1
+ 5 274
* 2589 2002
+ 17 428
* 2591 2505
= 2592 1
+ 61 2553
+ 1065 2581
+ 2594 2595
* 5 17
+ 2597 2558
* 123 428
+ 1071 2599
+ 2598 2600
= 2601 1
+ 2553 2595
+ 61 2603
+ 2558 2600
+ 2597 2605
+ 2597 1
= 2606 2607
+ 2558 1076
+ 2558 1
+ 1071 2610
= 2609 2611
+ 2581 8
+ 2581 1
+ 5 2614
= 2613 2615
all 2616
spec 34 2553 371
spec 2617 1065 2618
spec 2612 2581 2619
refl 2604
law 2621
subst 2608 2603 2583 2620 2622
+ 2598 1
+ 2597 2610
= 2624 2625
* 17 108
+ 2627 5
+ 2628 1
+ 2627 8
= 2629 2630
all 2631
spec 23 61 371
spec 2632 2553 2633
spec 2626 2595 2634
subst 2602 2604 2584 2623 2635
* 5 2002
* 274 2002
+ 2637 2638
* 17 2505
* 428 2505
+ 2640 2641
= 2642 1
+ 2594 2638
+ 2598 2641
= 2645 2624
= 2641 1
+ 278 2541
+ 429 2547
= 2649 1
+ 1065 2541
+ 1071 2547
= 2652 1076
spec 1111 108 1112
refl 2651
law 2655
subst 2653 2541 2581 2654 2656
+ 1 2547
= 2649 2658
refl 2648
law 2660
subst 2659 278 1065 1113 2661
subst 2650 2651 2595 2657 2662
* 428 8
+ 429 431
= 2664 2665
spec 1755 1 1756
spec 2666 108 2667
subst 2647 2648 2595 2663 2668
refl 2644
law 2670
subst 2646 2638 2595 2669 2671
+ 1 2641
= 2642 2673
= 2640 1
+ 56 2553
+ 66 2558
+ 1 2558
= 2677 2678
= 67 984
spec 63 5 371
spec 2680 1 2681
refl 2676
law 2683
subst 2679 56 61 2682 2684
* 108 8
+ 144 238
= 2686 2687
all 2688
spec 71 5 371
spec 2689 1 2690
spec 69 108 2691
subst 2675 2676 2594 2685 2692
refl 2639
law 2694
subst 2674 2637 2594 2693 2695
subst 2643 2644 2596 2672 2696
* 2591 1
+ 67 431
= 2698 2699
* 131 1
+ 238 56
= 2701 2702
all 2703
spec 77 5 371
spec 2704 274 2705
spec 2700 2002 2706
subst 2593 2639 2596 2697 2707
subst 2593 2596 2584 2636 2708
* 2589 109
* 2591 620
= 2711 2698
refl 2710
law 2713
subst 2712 109 2002 2015 2714
* 1 620
= 2586 2716
+ 1 428
= 641 2718
spec 15 274 371
spec 2719 5 2720
refl 2585
law 2722
subst 2717 633 2589 2721 2723
subst 2588 2710 2590 2715 2724
subst 2588 2590 2584 2709 2725
subst 2587 2585 2584 2726 2723
+ 1065 2553
+ 61 2728
+ 2581 2729
+ 1071 2558
+ 2597 2731
+ 2599 2732
= 2733 1
+ 2581 2728
+ 61 2735
+ 2599 2731
+ 2597 2737
= 2738 2607
= 2737 1
+ 2581 2553
+ 1065 2741
+ 2599 2558
+ 1071 2743
= 2744 1076
+ 2599 1
+ 1 2599
= 2746 2747
spec 15 2581 371
spec 2748 2553 2749
refl 2742
law 2751
subst 2745 2741 2582 2750 2752
+ 2599 1076
+ 1071 2746
= 2754 2755
* 274 700
+ 2757 8
+ 2757 1
+ 5 2759
= 2758 2760
all 2761
spec 34 2581 371
spec 2762 1065 2763
spec 2756 2553 2764
subst 2740 2742 2583 2753 2765
refl 2736
law 2767
subst 2739 2735 2583 2766 2768
+ 2599 2607
+ 2597 2746
= 2770 2771
spec 2762 61 2763
spec 2772 2728 2773
subst 2734 2736 2584 2769 2774
* 633 1
+ 2553 2776
+ 2581 2777
+ 2599 2571
= 2779 2746
= 2571 1
+ 61 1065
+ 2553 2782
+ 2597 1071
+ 2558 2784
= 2785 1
+ 2553 1065
+ 61 2787
+ 2558 1071
+ 2597 2789
= 2790 2607
= 2610 2678
spec 15 2553 371
spec 2792 1065 2793
refl 2788
law 2795
subst 2791 2787 2728 2794 2796
+ 2558 2607
= 2798 2625
spec 2617 61 2618
spec 2799 1065 2800
subst 2786 2788 2729 2797 2801
= 2571 2610
= 2570 1
* 2589 1
* 2591 5
= 2806 1
+ 56 278
+ 66 429
= 2809 1
+ 61 278
+ 2597 429
= 2812 2607
refl 2811
law 2814
subst 2813 278 1065 1113 2815
= 2809 1724
refl 2808
law 2818
subst 2817 56 61 2682 2819
subst 2810 2811 2782 2816 2820
spec 2700 1 2706
subst 2807 2808 2782 2821 2822
= 2570 61
refl 2776
law 2825
subst 2824 633 2589 2721 2826
subst 2804 2805 2782 2823 2827
refl 2777
law 2829
subst 2803 2776 2782 2828 2830
subst 2781 2783 2729 2802 2831
refl 2778
law 2833
subst 2780 2777 2729 2832 2834
+ 1 2571
= 2572 2836
+ 2541 2777
refl 2838
law 2839
subst 2837 2541 2581 2654 2840
subst 2580 2778 2730 2835 2841
subst 2580 2730 2584 2775 2842
subst 2580 2584 2585 2727 2843
subst 2574 109 17 2579 2844
subst 2561 633 123 2569 2845
mp 2556 2557 2846
intro 2847
mp 2552 371 2848
intro 2849
gen 2850
mp 112 371 2851
intro 2852
dne 2853
mp 2546 371 2854
intro 2855
gen 2856
mp 127 371 2857
intro 2858
dne 2859
intro 2860
intro 2861
gen 2862
gen 2863
gen 2864
gen 2865
mp 154 2540 2866
intro 2867
+ 274 108
+ 2869 1
= 2870 129
imp 2871 80
all 2872
imp 2873 80
+ 428 123
+ 2875 1
= 2876 2869
imp 2877 80
all 2878
imp 2879 80
+ 2869 8
= 2881 129
spec 2878 8 371
+ 2875 18
= 2884 2002
= 2884 647
= 2884 1
+ 5 1029
+ 1 2888
+ 633 109
+ 646 620
= 1 2891
= 2891 1
+ 2589 2002
+ 2591 2505
= 2895 1
+ 1 1029
+ 5 2897
spec 32 1029 2481
+ 274 2002
+ 5 2900
+ 428 2505
+ 17 2902
= 2903 25
= 2902 1
+ 1 2869
+ 5 2875
= 2907 8
spec 2719 108 2720
refl 2906
law 2910
subst 2908 2869 1029 2909 2911
+ 428 8
+ 5 641
= 2913 2914
+ 700 8
+ 5 1669
= 2916 2917
all 2918
spec 34 274 371
spec 2919 1 2920
spec 2915 108 2921
subst 2905 2906 2897 2912 2922
refl 2901
law 2924
subst 2904 2900 2897 2923 2925
+ 2591 1
+ 17 641
= 2927 2928
spec 2491 274 2492
spec 2929 2002 2930
subst 2896 2901 2898 2926 2931
subst 2896 2898 2889 2899 2932
+ 2589 109
+ 2591 620
= 2935 2927
refl 2934
law 2937
subst 2936 109 2002 2015 2938
+ 1 620
= 2891 2940
refl 2890
law 2942
subst 2941 633 2589 2721 2943
subst 2893 2934 2894 2939 2944
subst 2893 2894 2889 2933 2945
subst 2892 2890 2889 2946 2943
+ 1029 13
+ 1039 1415
= 2949 1
+ 1 2589
+ 108 2951
+ 5 2591
+ 123 2953
= 2954 1
+ 108 2589
+ 1 2956
+ 123 2591
+ 5 2958
= 2959 8
+ 123 25
= 2961 2488
spec 2025 5 2026
spec 2962 274 2963
refl 2957
law 2965
subst 2960 2956 2888 2964 2966
spec 2025 1 2026
spec 1082 2589 2968
subst 2955 2957 2889 2967 2969
+ 274 13
+ 108 2971
+ 428 1415
+ 123 2973
= 2974 124
= 2973 1
+ 1 633
+ 5 646
= 2978 8
refl 2977
law 2980
subst 2979 633 2589 2721 2981
spec 2915 5 2921
subst 2976 2977 2951 2982 2983
refl 2972
law 2985
subst 2975 2971 2951 2984 2986
+ 1039 1
+ 123 641
= 2988 2989
= 1497 2022
all 2991
spec 23 108 371
spec 2992 274 2993
spec 2990 13 2994
subst 2950 2972 2952 2987 2995
subst 2950 2952 2889 2970 2996
+ 1029 8
+ 1039 18
= 2999 2988
refl 2998
law 3001
subst 3000 8 13 1447 3002
+ 1 18
= 2884 3004
refl 2881
law 3006
subst 3005 2869 1029 2909 3007
subst 2887 2998 2948 3003 3008
subst 2887 2948 2889 2997 3009
subst 2887 2889 2890 2947 3010
subst 2886 109 17 2579 3011
subst 2885 633 123 2569 3012
mp 2882 2883 3013
intro 3014
mp 2880 371 3015
intro 3016
gen 3017
mp 112 371 3018
intro 3019
dne 3020
mp 2874 371 3021
intro 3022
gen 3023
mp 127 371 3024
intro 3025
dne 3026
intro 3027
intro 3028
gen 3029
gen 3030
gen 3031
gen 3032
mp 141 2868 3033
intro 3034
= 1080 17
spec 1937 8 371
+ 274 18
= 3038 1
= 3038 13
= 1 123
= 1 631
refl 620
law 3043
subst 3042 620 108 371 3044
refl 108
law 3046
subst 3041 108 620 3045 3047
+ 1 2505
+ 631 5
= 1 3050
= 3050 1
+ 440 5
= 3053 1
+ 5 1092
spec 32 123 2481
+ 17 633
= 3057 25
spec 1151 1 1152
refl 1081
law 3060
subst 3058 124 1092 3059 3061
+ 17 615
= 441 3063
spec 2491 123 2492
spec 3064 1 3065
subst 3054 1081 3055 3062 3066
subst 3054 3055 3049 3056 3067
= 3050 13
spec 1151 5 1152
refl 1101
law 3071
subst 3069 620 2505 3070 3072
subst 3052 2514 3049 3068 3073
subst 3051 1101 3049 3074 3072
+ 123 13
+ 274 1415
= 3077 1
+ 5 631
= 3079 8
refl 2940
law 3081
subst 3080 620 2505 3070 3082
all 2915
spec 34 123 371
spec 3084 1 3085
spec 2024 5 3086
subst 3078 2940 3049 3083 3087
= 3038 615
refl 1080
law 3090
subst 3089 8 13 1447 3091
subst 3039 3076 3049 3088 3092
subst 3039 3049 1101 3075 3093
subst 3040 620 108 3048 3094
subst 3039 109 17 2579 3095
mp 3036 3037 3096
intro 3097
mp 1939 371 3098
intro 3099
gen 3100
mp 112 371 3101
intro 3102
dne 3103
mp 547 371 3104
intro 3105
gen 3106
mp 112 371 3107
intro 3108
dne 3109
intro 3110
intro 3111
gen 3112
gen 3113
gen 3114
mp 122 3035 3115
intro 3116
= 893 1
spec 102 0 371
= 765 1
subst 3120 5 1 371 896
mp 3118 3119 3121
intro 3122
intro 3123
gen 3124
gen 3125
mp 107 3117 3126
intro 3127
= 2032 189
spec 96 51 371
= 1 6
subst 3131 189 212 2053 2237
subst 2037 212 189 3132 2034
mp 3129 3130 3133
intro 3134
gen 3135
mp 99 3128 3136
intro 3137
spec 91 1 371
spec 3 1 371
mp 3 3139 3140
intro 3141
gen 3142
mp 94 3138 3143
intro 3144
= 2038 1
spec 86 0 371
mp 3146 3147 2043
intro 3148
gen 3149
mp 89 3145 3150
intro 3151
* 1 0
= 3153 0
spec 81 0 371
mul0 1
law 3156
mp 3154 3155 3157
intro 3158
gen 3159
mp 84 3152 3160
intro 3161
* 333 5
= 3163 1
* 1 18
* 5 333
= 3166 1
+ 984 61
+ 2553 2597
= 3169 1
+ 67 61
+ 144 2597
= 3172 1812
spec 63 1 371
spec 62 5 3174
refl 3171
law 3176
subst 3173 61 56 3175 3177
+ 1 2597
= 3169 3179
spec 62 17 3174
refl 3168
law 3182
subst 3180 984 67 3181 3183
subst 3170 3171 74 3178 3184
* 5 109
+ 2553 56
= 3186 3187
spec 71 1 371
spec 70 17 3189
spec 3188 5 3190
subst 3167 3168 74 3185 3191
* 333 1
* 1 333
= 3193 3194
spec 63 18 371
spec 3195 1 3196
subst 3164 3165 74 3192 3197
gen 3198
gen 3199
gen 3200
mp 78 3162 3201
intro 3202
* 17 2261
* 17 189
+ 66 3205
= 3204 3206
imp 69 3207
all 3208
* 5 2038
* 5 0
+ 56 3211
= 3210 3212
ind 69
* 17 893
= 3215 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3219 3220
= 1 977
mul0 5
law 3223
refl 3211
law 3225
subst 3222 3211 0 3224 3226
refl 3218
law 3228
subst 3221 0 3211 3227 3229
= 1 3219
add0 56
law 3232
subst 3231 3218 56 3233 3229
subst 3217 3218 3212 3230 3234
= 3215 67
refl 3210
law 3237
subst 3236 2038 1 2043 3238
subst 3216 56 3212 3235 3239
mp 3213 3214 3240
* 108 2275
= 3242 1
* 17 9
s 18
* 108 3245
= 3246 1
+ 65 17
* 108 18
+ 3249 108
= 3250 1
+ 68 17
* 108 17
+ 3253 144
+ 3254 108
= 3255 1
+ 67 17
+ 66 3257
+ 144 108
+ 3253 3259
+ 3253 1
= 3260 3261
* 108 6
= 1 3263
mulS 17 1
law 3265
refl 3205
law 3267
subst 3264 3205 3257 3266 3268
refl 3258
law 3270
subst 3262 3257 3205 3269 3271
+ 3254 1
+ 3253 1812
= 3273 3274
* 123 108
+ 3276 5
+ 3277 1
+ 3276 8
= 3278 3279
all 3280
spec 23 66 371
spec 3281 67 3282
spec 3275 17 3283
subst 3256 3258 3206 3272 3284
= 3250 2002
refl 3248
law 3287
subst 3286 65 68 371 3288
subst 3251 3252 3206 3285 3289
mulS 17 8
law 3291
subst 3247 3248 3206 3290 3292
= 3242 238
addS 5 1
law 3295
refl 3204
law 3297
subst 3294 2261 9 3296 3298
subst 3243 3244 3206 3293 3299
intro 3300
gen 3301
mp 3209 3241 3302
gen 3303
gen 3304
mp 72 3203 3305
intro 3306
* 5 189
* 189 5
= 3308 3309
imp 62 3310
all 3311
= 3153 48
ind 62
= 3211 1
* 0 5
= 1 3316
spec 49 1 371
refl 48
law 3319
subst 3317 48 0 3318 3320
subst 3315 0 48 3321 3157
mp 3313 3314 3322
* 17 6
= 3324 1
+ 56 5
+ 66 17
= 3327 1
+ 61 5
* 6 17
= 1 3330
spec 59 1 371
spec 58 5 3332
refl 3309
law 3334
subst 3331 3309 3329 3333 3335
= 3327 42
refl 3326
law 3338
subst 3337 56 61 371 3339
subst 3328 3329 3309 3336 3340
mulS 5 1
law 3342
subst 3325 3326 3309 3341 3343
intro 3344
gen 3345
mp 3312 3323 3346
gen 3347
mp 64 3307 3348
intro 3349
* 6 189
+ 3308 189
= 3351 3352
imp 58 3353
all 3354
* 189 0
+ 3153 0
= 3356 3357
ind 58
* 6 0
= 3360 1
+ 3211 0
= 1 3362
add0 3153
law 3364
refl 3357
law 3366
subst 3363 3357 3153 3365 3367
= 1 3211
refl 3153
law 3370
subst 3369 3153 0 3157 3371
subst 1844 3153 3357 3368 3372
mul0 189
law 3374
subst 3361 0 3357 3373 3375
mp 3358 3359 3376
* 164 6
= 3378 1
+ 55 6
* 164 5
+ 3381 164
= 3382 1
+ 57 6
+ 66 5
+ 3385 164
= 3386 1
+ 57 5
s 3388
+ 3385 17
s 3390
= 3391 1
+ 3326 1
s 3393
+ 3327 5
s 3395
= 3396 1
+ 3326 189
+ 3327 6
= 3399 2263
= 1 3324
refl 3308
law 3402
subst 3401 3308 3326 3343 3403
refl 3398
law 3405
subst 3400 3326 3308 3404 3406
= 1 3399
addS 3326 1
law 3409
subst 3408 3398 3394 3410 3406
subst 3397 3398 3352 3407 3411
= 3391 189
+ 3385 1
+ 3220 5
= 3414 3415
+ 3253 5
+ 3417 1
+ 3261 5
= 3418 3419
all 3420
spec 29 56 371
spec 3421 1 3422
spec 3416 5 3423
refl 3389
law 3425
subst 3413 3388 3393 3424 3426
subst 3392 3394 3352 3412 3427
addS 57 5
law 3429
subst 3387 3389 3352 3428 3430
= 3382 2267
refl 3380
law 3433
subst 3432 55 57 371 3434
subst 3383 3384 3352 3431 3435
mulS 6 1
law 3437
subst 3379 3380 3352 3436 3438
intro 3439
gen 3440
mp 3355 3377 3441
gen 3442
mp 60 3350 3443
intro 3444
= 1907 1
+ 3153 1
+ 3211 5
= 3448 1
= 3448 13
refl 3447
law 3451
subst 3450 3153 0 3157 3452
subst 3449 2 1 3140 3453
mulS 1 0
law 3455
subst 3446 3447 1 3454 3456
gen 3457
mp 54 3445 3458
intro 3459
* 0 189
= 3461 0
imp 49 3462
all 3463
* 0 0
= 3465 0
ind 49
mul0 0
law 3468
mp 3466 3467 3469
* 0 6
= 3471 1
+ 48 0
+ 3316 0
= 3474 1
add0 48
law 3476
subst 3475 48 0 371 3477
mulS 0 1
law 3479
subst 3472 3473 0 3478 3480
intro 3481
gen 3482
mp 3464 3470 3483
mp 50 3460 3484
intro 3485
= 109 25
= 108 17
imp 3487 3488
= 124 8
= 123 5
imp 3490 3491
all 3492
spec 40 17 371
spec 3493 5 3494
spec 3489 1 3495
= 373 1
spec 14 5 2033
subst 3497 13 8 3498 371
subst 748 42 8 3499 2407
mp 36 3496 3500
intro 3501
gen 3502
gen 3503
gen 3504
mp 47 3486 3505
intro 3506
+ 17 189
= 3508 2261
imp 3509 37
imp 38 3510
all 3511
= 893 2038
imp 3513 100
ind 38
subst 3120 2038 1 2043 371
subst 518 893 1 3516 899
intro 3517
mp 3514 3515 3518
= 2361 9
inj 25 8
law 3521
+ 108 6
= 3523 1
subst 3524 2261 9 3296 371
= 1 3523
addS 17 1
law 3527
refl 3508
law 3529
subst 3526 3508 2361 3528 3530
subst 2364 3508 9 3525 3531
mp 3520 3522 3532
mp 36 371 3533
intro 3534
intro 3535
gen 3536
mp 3512 3519 3537
gen 3538
gen 3539
mp 41 3507 3540
intro 3541
+ 108 18
= 3543 1
+ 333 5
= 3545 1
+ 1415 1
+ 17 109
= 350 3548
spec 2491 17 2492
spec 3549 1 3550
= 3545 13
spec 2376 5 2377
refl 19
law 3554
subst 3552 18 1415 3553 3555
subst 3546 3547 31 3551 3556
= 1 3545
+ 333 1
+ 108 25
= 3559 3560
spec 1103 5 1104
spec 3561 1 3562
subst 3558 19 20 3563 3555
subst 3544 19 31 3557 3564
gen 3565
gen 3566
gen 3567
mp 35 3542 3568
intro 3569
+ 17 13
+ 131 17
= 1 3572
spec 1103 1 1104
spec 2490 5 3574
refl 26
law 3576
subst 3573 26 3571 3575 3577
= 3543 109
refl 20
law 3580
subst 3579 8 13 1447 3581
subst 3544 3571 26 3578 3582
subst 3546 20 26 3583 3563
gen 3584
gen 3585
gen 3586
mp 30 3570 3587
intro 3588
+ 18 189
+ 17 2261
= 3590 3591
imp 21 3592
all 3593
+ 8 0
+ 5 2038
= 3595 3596
ind 21
+ 18 0
= 3599 1
= 18 25
= 1 893
refl 2038
law 3603
subst 3602 2038 1 2043 3604
subst 3601 1 2038 3605 901
add0 8
law 3607
subst 3600 8 3596 3606 3608
mp 3597 3598 3609
+ 333 6
= 3611 1
s 19
s 3545
= 3614 1
s 20
s 3543
= 3617 1
+ 17 9
+ 108 3245
= 3620 109
= 1 2275
subst 3622 2261 9 3296 2334
refl 3619
law 3624
subst 3621 9 2261 3623 3625
= 1 3620
addS 17 8
law 3628
subst 3627 3619 3616 3629 3625
subst 3618 3619 3591 3626 3630
= 3614 189
refl 3613
law 3633
subst 3632 19 20 371 3634
subst 3615 3616 3591 3631 3635
addS 18 1
law 3637
subst 3612 3613 3591 3636 3638
intro 3639
gen 3640
mp 3594 3610 3641
gen 3642
gen 3643
mp 24 3589 3644
intro 3645
+ 189 5
= 2261 3647
imp 14 3648
all 3649
= 2038 2
ind 14
= 1 1487
refl 2
law 3654
subst 3653 2 1 3140 3655
subst 3118 1 2 3656 2043
mp 3651 3652 3657
= 3245 1
s 13
+ 6 17
= 1 3661
spec 11 1 371
spec 10 5 3663
refl 3647
law 3665
subst 3662 3647 3660 3664 3666
= 3245 189
refl 9
law 3669
subst 3668 8 13 371 3670
subst 3659 3660 3647 3667 3671
subst 2276 9 3647 3672 3296
intro 3673
gen 3674
mp 3650 3658 3675
gen 3676
mp 16 3646 3677
intro 3678
+ 6 189
s 2261
= 3680 3681
imp 10 3682
all 3683
+ 189 0
= 3685 2039
ind 10
+ 6 0
= 3688 1
subst 2214 1 2038 3605 2237
add0 189
law 3691
subst 3689 189 2039 3690 3692
mp 3686 3687 3693
+ 164 6
= 3695 1
s 7
s 2277
= 3698 1
s 9
s 3245
= 3701 189
refl 3700
law 3703
subst 3702 9 2261 3623 3704
= 3698 189
refl 3697
law 3707
subst 3706 7 9 371 3708
subst 3699 3700 3681 3705 3709
addS 6 1
law 3711
subst 3696 3697 3681 3710 3712
intro 3713
gen 3714
mp 3684 3694 3715
gen 3716
mp 12 3679 3717
intro 3718
+ 0 189
= 3720 189
imp 3 3721
all 3722
+ 0 0
= 3724 0
ind 3
add0 0
law 3727
mp 3725 3726 3728
+ 0 6
= 3730 1
s 2
s 1487
= 3733 189
refl 3732
law 3735
subst 3734 2 1 371 3736
addS 0 1
law 3738
subst 3731 3732 189 3737 3739
intro 3740
gen 3741
mp 3723 3729 3742
mp 4 3719 3743"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n2 + n0)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n2 + n0))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
