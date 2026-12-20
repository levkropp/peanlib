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
  peanis_table% "v n5
v n6
v n1
* 1 2
+ 0 3
v n4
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
v n3
+ 17 3
v n2
+ 19 7
= 18 20
imp 21 10
all 22
imp 23 10
imp 24 10
all 25
imp 26 10
* 0 17
+ 28 3
* 5 19
+ 30 7
= 29 31
imp 32 10
all 33
imp 34 10
imp 35 10
all 36
imp 37 10
imp 27 38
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n4
v n5
* 70 5
+ 69 71
v n3
* 70 1
+ 73 74
= 72 75
bot
imp 76 77
all 78
imp 79 77
imp 80 77
all 81
imp 82 77
+ 73 71
+ 17 74
= 84 85
imp 86 77
all 87
imp 88 77
imp 89 77
all 90
imp 91 77
= 72 85
imp 93 77
all 94
imp 95 77
imp 96 77
all 97
imp 98 77
imp 92 99
imp 83 100
all 101
all 102
all 103
all 104
* 69 17
+ 106 71
* 73 17
+ 108 74
= 107 109
imp 110 77
all 111
imp 112 77
imp 113 77
all 114
imp 115 77
imp 83 116
all 117
all 118
all 119
all 120
* 17 69
+ 122 71
* 17 73
+ 124 74
= 123 125
imp 126 77
all 127
imp 128 77
imp 129 77
all 130
imp 131 77
imp 83 132
all 133
all 134
all 135
all 136
* 69 73
v n6
* 139 5
+ 138 140
* 139 1
+ 106 142
= 141 143
imp 144 77
all 145
imp 146 77
imp 147 77
all 148
imp 149 77
* 70 73
+ 151 140
+ 138 142
= 152 153
imp 154 77
all 155
imp 156 77
imp 157 77
all 158
imp 159 77
* 139 69
v n7
* 162 5
+ 161 163
* 70 69
* 162 1
+ 165 166
= 164 167
imp 168 77
all 169
imp 170 77
imp 171 77
all 172
imp 173 77
+ 165 163
+ 17 166
= 175 176
imp 177 77
all 178
imp 179 77
imp 180 77
all 181
imp 182 77
= 164 176
imp 184 77
all 185
imp 186 77
imp 187 77
all 188
imp 189 77
imp 183 190
imp 174 191
* 162 70
v n8
* 194 5
+ 193 195
* 194 1
+ 73 197
= 196 198
imp 199 77
all 200
imp 201 77
imp 202 77
all 203
imp 204 77
+ 73 195
+ 17 197
= 206 207
imp 208 77
all 209
imp 210 77
imp 211 77
all 212
imp 213 77
= 196 207
imp 215 77
all 216
imp 217 77
imp 218 77
all 219
imp 220 77
imp 214 221
imp 205 222
all 223
v n9
* 225 5
+ 69 226
* 225 1
+ 73 228
= 227 229
imp 230 77
all 231
imp 232 77
imp 233 77
all 234
imp 235 77
+ 73 226
+ 17 228
= 237 238
imp 239 77
all 240
imp 241 77
imp 242 77
all 243
imp 244 77
= 227 238
imp 246 77
all 247
imp 248 77
imp 249 77
all 250
imp 251 77
imp 245 252
imp 236 253
all 254
all 255
* 73 5
hyp
spec 104 69 258
spec 256 257 259
spec 224 50 260
spec 192 51 261
+ 70 140
+ 69 142
= 263 264
imp 265 77
all 266
imp 267 77
imp 268 77
all 269
imp 270 77
+ 139 163
+ 70 166
= 272 273
imp 274 77
all 275
imp 276 77
imp 277 77
all 278
imp 279 77
* 139 17
+ 281 163
* 70 17
+ 283 166
= 282 284
imp 285 77
all 286
imp 287 77
imp 288 77
all 289
imp 290 77
imp 280 291
+ 162 195
= 293 198
imp 294 77
all 295
imp 296 77
imp 297 77
all 298
imp 299 77
* 162 17
+ 301 195
+ 108 197
= 302 303
imp 304 77
all 305
imp 306 77
imp 307 77
all 308
imp 309 77
imp 300 310
all 311
+ 106 226
+ 108 228
= 313 314
imp 315 77
all 316
imp 317 77
imp 318 77
all 319
imp 320 77
imp 236 321
all 322
all 323
spec 120 69 258
spec 324 73 325
spec 312 17 326
spec 292 5 327
mp 271 328 258
mp 160 262 329
+ 73 140
+ 17 142
= 331 332
imp 333 77
all 334
imp 335 77
imp 336 77
all 337
imp 338 77
+ 69 163
+ 73 166
= 340 341
imp 342 77
all 343
imp 344 77
imp 345 77
all 346
imp 347 77
+ 122 163
+ 124 166
= 349 350
imp 351 77
all 352
imp 353 77
imp 354 77
all 355
imp 356 77
imp 348 357
+ 70 195
= 359 198
imp 360 77
all 361
imp 362 77
imp 363 77
all 364
imp 365 77
* 17 70
+ 367 195
+ 124 197
= 368 369
imp 370 77
all 371
imp 372 77
imp 373 77
all 374
imp 375 77
imp 366 376
all 377
+ 122 226
+ 124 228
= 379 380
imp 381 77
all 382
imp 383 77
imp 384 77
all 385
imp 386 77
imp 236 387
all 388
all 389
spec 136 69 258
spec 390 5 391
spec 378 1 392
spec 358 17 393
mp 339 394 258
mp 150 330 395
intro 396
intro 397
gen 398
gen 399
gen 400
gen 401
gen 402
intro 403
* 73 70
+ 405 140
* 73 69
+ 407 142
= 406 408
imp 409 77
all 410
imp 411 77
imp 412 77
all 413
imp 414 77
* 69 139
+ 416 163
* 69 70
+ 418 166
= 417 419
imp 420 77
all 421
imp 422 77
imp 423 77
all 424
imp 425 77
* 139 108
+ 405 427
= 428 408
imp 429 77
all 430
imp 431 77
spec 424 50 258
* 70 50
+ 122 434
* 70 51
+ 124 436
= 435 437
spec 430 51 258
= 428 1
* 17 72
+ 70 281
* 73 442
= 443 1
* 17 75
+ 69 140
* 73 446
= 447 1
* 1 367
+ 449 124
* 139 257
+ 407 451
= 1 452
= 452 1
+ 124 449
+ 407 1
+ 1 407
= 456 457
spec 15 124 258
spec 458 449 459
= 452 456
= 451 1
* 1 17
* 70 463
* 5 73
* 139 465
= 466 1
* 1 283
* 139 73
* 5 469
= 470 40
* 1 139
= 142 472
spec 47 70 258
spec 473 17 474
refl 468
law 476
subst 471 283 367 475 477
* 1 70
* 479 17
* 5 139
* 481 1
* 5 142
= 482 483
spec 67 1 258
spec 66 70 485
spec 484 17 486
* 74 17
* 140 73
* 1 73
= 489 490
spec 473 1 474
refl 488
law 493
subst 491 74 479 492 494
= 1 489
* 140 1
* 139 40
= 497 498
* 163 1
* 162 40
= 500 501
all 502
spec 67 70 258
spec 503 1 504
spec 499 17 505
subst 496 488 464 506 494
subst 467 488 480 495 507
subst 467 480 468 487 508
subst 467 468 449 478 509
= 451 142
* 73 1
= 512 490
spec 47 17 258
spec 513 1 514
refl 436
law 516
subst 511 51 463 515 517
subst 462 464 449 510 518
refl 437
law 520
subst 461 436 449 519 521
subst 454 455 450 460 522
subst 453 437 450 523 521
+ 479 73
* 17 525
+ 481 69
* 73 527
= 528 1
* 17 479
+ 530 124
* 73 481
+ 532 407
= 533 457
= 532 1
* 463 70
* 465 1
* 5 512
= 537 538
spec 66 17 485
spec 539 70 540
* 51 70
* 257 139
= 543 472
refl 542
law 545
subst 544 51 463 515 546
= 1 543
* 257 1
* 73 40
= 549 550
* 69 5
* 552 1
* 69 40
= 553 554
all 555
spec 67 17 258
spec 556 1 557
spec 551 70 558
subst 548 542 530 559 546
subst 535 542 536 547 560
subst 535 536 449 541 561
refl 531
law 563
subst 534 530 449 562 564
+ 481 1
* 73 566
+ 532 512
= 567 568
* 69 8
* 69 1
+ 552 571
= 570 572
all 573
spec 55 17 258
spec 574 479 575
spec 569 73 576
subst 529 531 450 565 577
= 447 512
= 446 1
+ 73 479
+ 69 1
+ 1 69
= 582 583
spec 15 73 258
spec 584 479 585
= 446 582
refl 75
law 588
subst 587 74 479 492 589
subst 580 581 525 586 590
refl 445
law 592
subst 579 75 525 591 593
subst 448 526 450 578 594
subst 448 450 437 524 595
= 443 512
refl 441
law 598
subst 597 72 75 258 599
subst 444 445 437 596 600
* 5 367
+ 602 122
= 1 443
* 5 70
+ 605 69
* 17 606
* 17 139
+ 608 70
* 73 609
= 610 1
* 17 605
+ 612 122
* 73 608
+ 614 405
+ 1 405
= 615 616
= 614 1
* 5 17
* 619 70
* 124 1
* 17 512
= 621 622
all 551
spec 67 5 258
spec 624 17 625
spec 623 70 626
* 50 70
* 108 139
= 629 472
spec 513 5 514
refl 628
law 632
subst 630 50 619 631 633
= 1 629
* 108 1
* 73 51
= 636 637
spec 556 5 557
spec 638 70 639
subst 635 628 612 640 633
subst 618 628 620 634 641
subst 618 620 602 627 642
refl 613
law 644
subst 617 612 602 643 645
+ 608 1
* 73 647
+ 614 512
= 648 649
spec 574 605 575
spec 650 69 651
subst 611 613 603 646 652
= 442 1
+ 69 605
+ 70 1
+ 1 70
= 656 657
spec 15 69 258
spec 658 605 659
= 442 656
spec 473 5 474
refl 72
law 663
subst 661 71 605 662 664
subst 654 655 606 660 665
subst 597 72 606 666 599
subst 444 607 603 653 667
subst 604 441 603 668 599
+ 122 602
+ 405 1
= 671 616
spec 15 122 258
spec 672 602 673
= 428 671
= 427 1
* 70 619
* 139 124
= 678 1
* 5 283
* 17 469
= 681 51
refl 680
law 683
subst 682 283 367 475 684
* 605 17
* 608 1
* 17 142
= 687 688
spec 624 70 625
spec 689 17 690
* 71 17
* 281 73
= 693 490
refl 692
law 695
subst 694 71 605 662 696
= 1 693
* 281 1
* 139 51
= 699 700
spec 503 5 504
spec 701 17 702
subst 698 692 677 703 696
subst 679 692 686 697 704
subst 679 686 680 691 705
subst 679 680 602 685 706
= 427 142
refl 434
law 709
subst 708 50 619 631 710
subst 676 677 602 707 711
refl 435
law 713
subst 675 434 602 712 714
subst 440 670 603 674 715
subst 440 603 441 669 716
subst 440 441 437 601 717
mp 438 439 718
intro 719
mp 432 433 720
intro 721
mp 426 258 722
intro 723
gen 724
mp 79 258 725
intro 726
dne 727
mp 415 258 728
intro 729
gen 730
mp 82 258 731
intro 732
dne 733
intro 734
gen 735
gen 736
gen 737
gen 738
mp 137 404 739
intro 740
+ 151 427
= 742 153
imp 743 77
all 744
imp 745 77
spec 172 50 258
+ 106 434
+ 108 436
= 748 749
spec 744 51 258
= 742 1
* 72 17
* 442 73
= 754 1
* 75 17
* 446 73
= 757 1
+ 138 451
= 1 759
= 759 1
+ 1 451
= 759 762
* 1 69
= 571 764
spec 47 73 258
spec 765 17 766
refl 749
law 768
subst 763 108 124 767 769
subst 761 437 455 522 770
subst 761 455 450 460 771
subst 760 749 450 772 769
* 525 17
* 527 73
= 775 1
+ 480 108
* 481 73
+ 778 138
= 779 1
+ 449 108
* 73 139
* 5 782
+ 783 138
+ 783 1
= 784 785
refl 781
law 787
subst 786 108 124 767 788
+ 1 138
= 779 790
= 778 1
subst 792 468 449 478 487
refl 777
law 794
subst 791 480 449 793 795
subst 780 781 450 789 796
* 527 1
+ 482 571
= 798 799
* 17 162
+ 801 5
* 802 1
* 801 1
+ 804 40
= 803 805
all 806
spec 61 479 258
spec 807 73 808
spec 800 17 809
subst 776 777 450 797 810
= 757 490
refl 756
law 813
subst 812 75 525 591 814
subst 758 774 450 811 815
subst 758 450 749 773 816
= 754 490
refl 753
law 819
subst 818 72 75 258 820
subst 755 756 749 817 821
= 1 754
* 606 17
* 609 73
= 825 1
+ 686 106
* 608 73
+ 828 151
= 829 1
+ 602 106
* 17 782
+ 832 151
+ 832 1
= 833 834
= 74 479
spec 47 69 258
spec 836 17 837
refl 831
law 839
subst 835 106 122 838 840
+ 1 151
= 829 842
= 828 1
subst 844 680 602 685 691
refl 827
law 846
subst 843 686 602 845 847
subst 830 831 603 841 848
* 609 1
+ 687 74
= 850 851
* 73 162
+ 853 5
* 854 1
* 853 1
+ 856 40
= 855 857
all 858
spec 61 605 258
spec 859 69 860
spec 852 17 861
subst 826 827 603 849 862
subst 818 72 606 666 820
subst 755 824 603 863 864
subst 823 753 603 865 820
+ 1 427
= 742 867
refl 748
law 869
subst 868 106 122 838 870
subst 752 435 670 715 871
subst 752 670 603 674 872
subst 752 603 753 866 873
subst 752 753 749 822 874
mp 750 751 875
intro 876
mp 746 747 877
intro 878
mp 174 258 879
intro 880
gen 881
mp 79 258 882
intro 883
dne 884
mp 160 258 885
intro 886
gen 887
mp 82 258 888
intro 889
dne 890
intro 891
gen 892
gen 893
gen 894
gen 895
mp 121 741 896
intro 897
+ 73 142
= 263 899
imp 900 77
all 901
imp 902 77
imp 903 77
all 904
imp 905 77
+ 69 166
= 272 907
imp 908 77
all 909
imp 910 77
imp 911 77
all 912
imp 913 77
+ 70 163
= 915 907
imp 916 77
all 917
imp 918 77
imp 919 77
all 920
+ 70 197
= 293 922
imp 923 77
all 924
imp 925 77
imp 926 77
all 927
imp 928 77
+ 194 226
+ 139 228
= 930 931
imp 932 77
all 933
imp 934 77
imp 935 77
all 936
imp 937 77
+ 69 17
* 194 939
+ 162 940
= 941 922
imp 942 77
all 943
imp 944 77
+ 73 5
spec 936 946 258
* 162 946
+ 139 948
* 162 25
+ 69 950
= 949 951
spec 943 25 258
= 941 1
* 162 73
+ 139 955
+ 956 163
* 194 69
+ 162 958
* 194 17
+ 959 960
= 961 1
+ 70 301
+ 963 163
* 194 73
+ 139 965
+ 966 960
= 967 1
+ 915 301
+ 139 960
+ 970 965
= 971 1
+ 907 301
+ 359 965
= 974 1
* 1 162
+ 801 69
+ 976 977
* 194 946
+ 70 979
= 1 980
= 980 1
+ 976 801
+ 69 983
* 5 194
* 73 194
+ 985 986
+ 70 987
= 988 1
+ 69 801
+ 976 990
+ 70 986
+ 985 992
+ 985 1
= 993 994
spec 658 801 659
refl 991
law 997
subst 995 990 977 996 998
+ 70 994
+ 985 656
= 1000 1001
+ 139 8
+ 139 1
+ 5 1004
= 1003 1005
all 1006
spec 34 69 258
spec 1007 976 1008
spec 1002 801 1009
subst 989 991 978 999 1010
= 980 656
= 979 1
+ 1 17
* 162 1014
+ 5 73
* 194 1016
= 1017 1
+ 166 301
+ 195 965
= 1020 1
+ 976 301
+ 985 965
= 1023 994
* 1 194
= 197 1025
spec 47 162 258
spec 1026 17 1027
refl 1022
law 1029
subst 1024 301 801 1028 1030
+ 1 965
= 1020 1032
spec 1026 1 1027
refl 1019
law 1035
subst 1033 166 976 1034 1036
subst 1021 1022 983 1031 1037
* 194 8
+ 195 197
= 1039 1040
* 225 8
+ 226 228
= 1042 1043
all 1044
spec 55 162 258
spec 1045 1 1046
spec 1041 17 1047
subst 1018 1019 983 1038 1048
= 979 197
+ 73 1
+ 1 73
= 1051 1052
spec 15 17 258
spec 1053 1 1054
refl 950
law 1056
subst 1050 25 1014 1055 1057
subst 1013 1015 983 1049 1058
refl 951
law 1060
subst 1012 950 983 1059 1061
subst 982 984 978 1011 1062
subst 981 951 978 1063 1061
+ 976 69
+ 1065 801
+ 985 70
+ 1067 986
= 1068 1
+ 1067 1
= 1070 1001
* 17 225
+ 1072 5
+ 1073 1
+ 1072 8
= 1074 1075
all 1076
spec 23 976 258
spec 1077 69 1078
spec 1071 801 1079
subst 1069 991 978 999 1080
+ 1065 301
+ 1067 965
= 1083 1070
refl 1082
law 1085
subst 1084 301 801 1028 1086
= 974 1032
= 359 1
+ 69 976
spec 658 976 659
= 359 656
refl 907
law 1093
subst 1092 166 976 1034 1094
subst 1089 1090 1065 1091 1095
refl 973
law 1097
subst 1088 907 1065 1096 1098
subst 975 1082 1066 1087 1099
subst 975 1066 978 1081 1100
subst 975 978 951 1064 1101
= 971 1032
refl 969
law 1104
subst 1103 915 907 258 1105
subst 972 973 951 1102 1106
* 5 162
+ 801 70
+ 1108 1109
= 1 971
+ 1108 70
+ 1112 801
* 17 194
+ 1114 139
+ 1115 986
= 1116 1
+ 70 801
+ 1108 1118
+ 139 986
+ 1114 1120
+ 1114 1
= 1121 1122
+ 1 139
= 1004 1124
spec 15 70 258
spec 1125 801 1126
refl 1119
law 1128
subst 1123 1118 1109 1127 1129
+ 1115 1
+ 1114 1004
= 1131 1132
* 73 225
+ 1134 5
+ 1135 1
+ 1134 8
= 1136 1137
all 1138
spec 23 1108 258
spec 1139 70 1140
spec 1133 801 1141
subst 1117 1119 1110 1130 1142
+ 1112 301
+ 1115 965
= 1145 1131
refl 1144
law 1147
subst 1146 301 801 1028 1148
= 970 1
+ 70 1108
spec 1125 1108 1126
= 970 1004
spec 1026 5 1027
refl 915
law 1155
subst 1153 163 1108 1154 1156
subst 1150 1151 1112 1152 1157
subst 1103 915 1112 1158 1105
subst 972 1144 1113 1149 1159
subst 972 1113 1110 1143 1160
subst 1111 969 1110 1161 1105
+ 1109 1108
+ 986 139
+ 1164 1114
= 1165 1
+ 801 1112
+ 986 1122
+ 986 1
+ 1114 1169
= 1168 1170
* 69 225
+ 1172 8
+ 1172 1
+ 5 1174
= 1173 1175
all 1176
spec 34 801 258
spec 1177 1108 1178
spec 1171 70 1179
+ 801 1151
+ 139 1114
+ 986 1182
= 1183 1169
refl 1181
law 1185
subst 1184 1151 1112 1152 1186
+ 1164 1
+ 986 1004
= 1188 1189
+ 1172 5
+ 1191 1
= 1192 1173
all 1193
spec 23 801 258
spec 1194 70 1195
spec 1190 1108 1196
subst 1166 1181 1167 1187 1197
subst 1166 1167 1110 1180 1198
+ 1109 163
+ 1164 960
= 1201 1188
refl 1200
law 1203
subst 1202 163 1108 1154 1204
+ 1 960
= 967 1206
= 966 1
= 966 1004
refl 963
law 1210
subst 1209 301 801 1028 1211
subst 1208 1118 1109 1127 1212
refl 964
law 1214
subst 1207 963 1109 1213 1215
subst 968 1200 1163 1205 1216
subst 968 1163 1110 1199 1217
subst 968 1110 969 1162 1218
subst 968 969 951 1107 1219
= 961 1206
refl 957
law 1222
subst 1221 956 963 258 1223
subst 962 964 951 1220 1224
+ 853 139
+ 1108 1226
= 1 961
+ 1226 1108
* 69 194
+ 1230 162
+ 1231 1114
= 1232 1
+ 1108 139
+ 853 1234
+ 1230 1122
+ 1230 1
+ 1114 1237
= 1236 1238
* 70 225
+ 1240 8
+ 1240 1
+ 5 1242
= 1241 1243
all 1244
spec 34 853 258
spec 1245 1108 1246
spec 1239 139 1247
+ 139 1108
+ 853 1249
+ 162 1114
+ 1230 1251
= 1252 1237
+ 162 1
+ 1 162
= 1254 1255
spec 15 139 258
spec 1256 1108 1257
refl 1250
law 1259
subst 1253 1249 1234 1258 1260
+ 1231 1
+ 1230 1254
= 1262 1263
+ 1240 5
+ 1265 1
= 1266 1241
all 1267
spec 23 853 258
spec 1268 139 1269
spec 1264 1108 1270
subst 1233 1250 1235 1261 1271
subst 1233 1235 1227 1248 1272
+ 1226 163
+ 1231 960
= 1275 1262
refl 1274
law 1277
subst 1276 163 1108 1154 1278
= 959 1
+ 139 853
spec 1256 853 1257
= 959 1254
spec 1026 73 1027
refl 956
law 1285
subst 1283 955 853 1284 1286
subst 1280 1281 1226 1282 1287
subst 1221 956 1226 1288 1223
subst 962 1274 1229 1279 1289
subst 962 1229 1227 1273 1290
subst 1228 957 1227 1291 1223
+ 1108 853
+ 139 1293
+ 1114 1230
+ 162 1295
= 1296 1
+ 1108 1281
+ 162 1230
+ 1114 1299
= 1300 1122
refl 1298
law 1302
subst 1301 1281 1226 1282 1303
+ 162 1122
+ 1114 1254
= 1305 1306
+ 194 8
+ 194 1
+ 5 1309
= 1308 1310
all 1311
spec 34 139 258
spec 1312 1108 1313
spec 1307 853 1314
subst 1297 1298 1227 1304 1315
= 941 1254
= 940 1
* 162 1016
+ 17 69
* 194 1320
= 1321 1
+ 163 955
+ 960 958
= 1324 1
+ 1108 955
+ 1114 958
= 1327 1122
refl 1326
law 1329
subst 1328 955 853 1284 1330
+ 1 958
= 1324 1332
refl 1323
law 1334
subst 1333 163 1108 1154 1335
subst 1325 1326 1293 1331 1336
* 194 25
+ 960 197
= 1338 1339
spec 1045 5 1046
spec 1340 73 1341
subst 1322 1323 1293 1337 1342
= 940 197
spec 584 5 585
refl 948
law 1346
subst 1344 946 1016 1345 1347
subst 1318 1319 1293 1343 1348
refl 949
law 1350
subst 1317 948 1293 1349 1351
subst 954 1294 1227 1316 1352
subst 954 1227 957 1292 1353
subst 954 957 951 1225 1354
mp 952 953 1355
intro 1356
mp 945 947 1357
intro 1358
mp 938 258 1359
intro 1360
gen 1361
mp 918 258 1362
intro 1363
dne 1364
mp 929 258 1365
intro 1366
gen 1367
mp 921 258 1368
intro 1369
dne 1370
mp 914 258 1371
intro 1372
gen 1373
mp 79 258 1374
intro 1375
dne 1376
mp 906 258 1377
intro 1378
gen 1379
mp 82 258 1380
intro 1381
dne 1382
intro 1383
intro 1384
gen 1385
gen 1386
gen 1387
gen 1388
mp 105 898 1389
intro 1390
s 1
* 50 1392
* 5 1392
* 17 1394
= 1393 1395
imp 65 1396
all 1397
* 40 0
* 1 0
* 5 1400
= 1399 1401
ind 65
* 50 0
= 1404 1
= 0 1
* 5 0
* 17 0
= 1408 51
= 1 1407
mul0 1
law 1411
refl 1400
law 1413
subst 1410 1400 0 1412 1414
refl 1407
law 1416
subst 1409 0 1400 1415 1417
= 1 1408
mul0 5
law 1420
subst 1419 1407 0 1421 1417
subst 1406 1407 1401 1418 1422
mul0 40
law 1424
subst 1405 0 1401 1423 1425
mp 1402 1403 1426
* 108 6
= 1428 1
+ 63 50
* 108 5
+ 1431 108
= 1432 1
+ 64 50
* 73 50
+ 1435 108
= 1436 1
+ 40 5
* 17 1438
+ 50 17
* 73 1440
= 1441 512
* 17 6
= 1 1443
mulS 5 1
law 1445
refl 1394
law 1447
subst 1444 1394 1438 1446 1448
refl 1439
law 1450
subst 1442 1438 1394 1449 1451
= 1 1441
+ 50 1
* 73 1454
+ 1435 512
= 1455 1456
spec 574 40 575
spec 1457 5 1458
subst 1453 1439 1434 1459 1451
subst 1437 1439 1395 1452 1460
+ 1 108
= 1432 1462
refl 1430
law 1464
subst 1463 63 64 258 1465
subst 1433 1434 1395 1461 1466
mulS 50 1
law 1468
subst 1429 1430 1395 1467 1469
intro 1470
gen 1471
mp 1398 1427 1472
gen 1473
gen 1474
mp 68 1391 1475
intro 1476
+ 73 17
* 1478 5
= 1479 1
* 1 18
* 5 1478
= 1482 1
+ 463 45
+ 465 619
= 1485 1
+ 51 45
+ 257 619
+ 257 1
= 1488 1489
spec 47 1 258
spec 46 5 1491
refl 1487
law 1493
subst 1490 45 40 1492 1494
+ 1 619
= 1485 1496
spec 46 17 1491
refl 1484
law 1499
subst 1497 463 51 1498 1500
subst 1486 1487 58 1495 1501
* 5 1051
+ 465 40
= 1503 1504
spec 55 1 258
spec 54 17 1506
spec 1505 5 1507
subst 1483 1484 58 1502 1508
* 1478 1
* 1 1478
= 1510 1511
spec 47 18 258
spec 1512 1 1513
subst 1480 1481 58 1509 1514
gen 1515
gen 1516
gen 1517
mp 62 1477 1518
intro 1519
+ 5 1392
* 17 1521
* 17 1392
+ 50 1523
= 1522 1524
imp 53 1525
all 1526
+ 1 0
* 5 1528
+ 40 1407
= 1529 1530
ind 53
+ 5 0
* 17 1533
= 1534 1
= 50 1
+ 40 0
+ 50 0
= 1538 1454
refl 1537
law 1540
subst 1539 0 1407 1422 1541
= 1 1538
add0 40
law 1544
subst 1543 1537 40 1545 1541
subst 1536 1537 1530 1542 1546
= 1534 51
add0 1
law 1549
refl 1529
law 1551
subst 1548 1528 1 1550 1552
subst 1535 40 1530 1547 1553
mp 1531 1532 1554
+ 17 6
* 73 1556
= 1557 1
* 17 9
s 18
* 73 1560
= 1561 1
+ 49 17
* 73 18
+ 1564 73
= 1565 1
+ 52 17
+ 108 257
+ 1568 73
= 1569 1
+ 51 17
+ 50 1571
+ 257 73
+ 108 1573
+ 108 1
= 1574 1575
* 73 6
= 1 1577
mulS 17 1
law 1579
refl 1523
law 1581
subst 1578 1523 1571 1580 1582
refl 1572
law 1584
subst 1576 1571 1523 1583 1585
+ 1568 1
+ 108 1489
= 1587 1588
+ 138 5
+ 1590 1
+ 138 8
= 1591 1592
all 1593
spec 23 50 258
spec 1594 51 1595
spec 1589 17 1596
subst 1570 1572 1524 1586 1597
= 1565 1052
refl 1563
law 1600
subst 1599 49 52 258 1601
subst 1566 1567 1524 1598 1602
mulS 17 8
law 1604
subst 1562 1563 1524 1603 1605
= 1557 512
addS 5 1
law 1608
refl 1522
law 1610
subst 1607 1521 9 1609 1611
subst 1558 1559 1524 1606 1612
intro 1613
gen 1614
mp 1527 1555 1615
gen 1616
gen 1617
mp 56 1520 1618
intro 1619
* 1392 5
= 1394 1621
imp 46 1622
all 1623
= 1400 36
ind 46
= 1407 1
* 0 5
= 1 1628
spec 37 1 258
refl 36
law 1631
subst 1629 36 0 1630 1632
subst 1627 0 36 1633 1412
mp 1625 1626 1634
= 1443 1
= 1440 1
+ 45 5
* 6 17
= 1 1639
spec 43 1 258
spec 42 5 1641
refl 1621
law 1643
subst 1640 1621 1638 1642 1644
= 1440 1014
refl 1438
law 1647
subst 1646 40 45 258 1648
subst 1637 1638 1621 1645 1649
subst 1636 1438 1621 1650 1446
intro 1651
gen 1652
mp 1624 1635 1653
gen 1654
mp 48 1620 1655
intro 1656
* 6 1392
+ 1394 1392
= 1658 1659
imp 42 1660
all 1661
* 1392 0
+ 1400 0
= 1663 1664
ind 42
* 6 0
= 1667 1
+ 1407 0
= 1 1669
add0 1400
law 1671
refl 1664
law 1673
subst 1670 1664 1400 1672 1674
subst 1406 1400 1664 1675 1415
mul0 1392
law 1677
subst 1668 0 1664 1676 1678
mp 1665 1666 1679
s 17
* 1681 6
= 1682 1
+ 39 6
* 1681 5
+ 1685 1681
= 1686 1
+ 41 6
+ 50 5
+ 1689 1681
= 1690 1
+ 41 5
s 1692
+ 1689 17
s 1694
= 1695 1
+ 1438 1
s 1697
+ 1440 5
s 1699
= 1700 1
+ 1438 1392
+ 1440 6
+ 1 6
= 1703 1704
refl 1702
law 1706
subst 1705 1438 1394 1449 1707
= 1 1703
addS 1438 1
law 1710
subst 1709 1702 1698 1711 1707
subst 1701 1702 1659 1708 1712
= 1695 1392
+ 1689 1
+ 1454 5
= 1715 1716
+ 108 5
+ 1718 1
+ 1575 5
= 1719 1720
all 1721
spec 29 40 258
spec 1722 1 1723
spec 1717 5 1724
refl 1693
law 1726
subst 1714 1692 1697 1725 1727
subst 1696 1698 1659 1713 1728
addS 41 5
law 1730
subst 1691 1693 1659 1729 1731
+ 1 1681
= 1686 1733
refl 1684
law 1735
subst 1734 39 41 258 1736
subst 1687 1688 1659 1732 1737
mulS 6 1
law 1739
subst 1683 1684 1659 1738 1740
intro 1741
gen 1742
mp 1662 1680 1743
gen 1744
mp 44 1657 1745
intro 1746
* 0 1392
= 1748 0
imp 37 1749
all 1750
* 0 0
= 1752 0
ind 37
mul0 0
law 1755
mp 1753 1754 1756
* 0 6
= 1758 1
+ 36 0
+ 1628 0
= 1761 1
add0 36
law 1763
subst 1762 36 0 258 1764
mulS 0 1
law 1766
subst 1759 1760 0 1765 1767
intro 1768
gen 1769
mp 1751 1757 1770
mp 38 1747 1771
intro 1772
+ 73 18
= 1774 1
+ 1478 5
= 1776 1
+ 5 17
+ 1778 1
+ 17 73
+ 1780 1
+ 17 1051
= 1781 1782
+ 946 1
+ 73 8
= 1784 1785
all 1786
spec 23 5 258
spec 1787 17 1788
spec 1783 1 1789
= 1776 13
spec 1053 5 1054
refl 19
law 1793
subst 1791 18 1778 1792 1794
subst 1777 1779 31 1790 1795
= 1 1776
+ 1478 1
+ 73 25
= 1798 1799
+ 69 5
+ 1801 1
+ 69 8
= 1802 1803
all 1804
spec 23 17 258
spec 1805 5 1806
spec 1800 1 1807
subst 1797 19 20 1808 1794
subst 1775 19 31 1796 1809
gen 1810
gen 1811
gen 1812
mp 35 1773 1813
intro 1814
+ 17 13
+ 946 17
= 1 1817
spec 1805 1 1806
spec 1786 5 1819
refl 26
law 1821
subst 1818 26 1816 1820 1822
= 1774 1051
= 25 1014
spec 15 5 258
spec 1825 1 1826
refl 20
law 1828
subst 1824 8 13 1827 1829
subst 1775 1816 26 1823 1830
subst 1777 20 26 1831 1808
gen 1832
gen 1833
gen 1834
mp 30 1815 1835
intro 1836
+ 18 1392
+ 17 1521
= 1838 1839
imp 21 1840
all 1841
+ 8 0
+ 5 1528
= 1843 1844
ind 21
+ 18 0
= 1847 1
= 18 25
= 1 1533
refl 1528
law 1851
subst 1850 1528 1 1550 1852
refl 8
law 1854
subst 1849 1 1528 1853 1855
add0 8
law 1857
subst 1848 8 1844 1856 1858
mp 1845 1846 1859
+ 1478 6
= 1861 1
s 19
s 1776
= 1864 1
s 20
s 1774
= 1867 1
+ 17 9
+ 73 1560
= 1870 1051
= 1 1556
refl 1521
law 1873
subst 1872 1521 9 1609 1874
refl 1869
law 1876
subst 1871 9 1521 1875 1877
= 1 1870
addS 17 8
law 1880
subst 1879 1869 1866 1881 1877
subst 1868 1869 1839 1878 1882
= 1864 1392
refl 1863
law 1885
subst 1884 19 20 258 1886
subst 1865 1866 1839 1883 1887
addS 18 1
law 1889
subst 1862 1863 1839 1888 1890
intro 1891
gen 1892
mp 1842 1860 1893
gen 1894
gen 1895
mp 24 1837 1896
intro 1897
+ 1392 5
= 1521 1899
imp 14 1900
all 1901
= 1528 2
ind 14
= 1533 1
+ 0 5
= 1 1906
spec 3 1 258
refl 2
law 1909
subst 1907 2 1 1908 1910
subst 1905 1 2 1911 1550
mp 1903 1904 1912
= 1556 1
= 1560 1
s 13
+ 6 17
= 1 1917
spec 11 1 258
spec 10 5 1919
refl 1899
law 1921
subst 1918 1899 1916 1920 1922
= 1560 1392
refl 9
law 1925
subst 1924 8 13 258 1926
subst 1915 1916 1899 1923 1927
subst 1914 9 1899 1928 1609
intro 1929
gen 1930
mp 1902 1913 1931
gen 1932
mp 16 1898 1933
intro 1934
+ 6 1392
s 1521
= 1936 1937
imp 10 1938
all 1939
+ 1392 0
s 1528
= 1941 1942
ind 10
+ 6 0
= 1945 1
= 6 1392
refl 1392
law 1948
subst 1947 1 1528 1853 1949
add0 1392
law 1951
subst 1946 1392 1942 1950 1952
mp 1943 1944 1953
+ 1681 6
= 1955 1
s 7
+ 1681 5
s 1958
= 1959 1
s 9
s 1560
= 1962 1392
refl 1961
law 1964
subst 1963 9 1521 1875 1965
= 1959 1392
refl 1957
law 1968
subst 1967 7 9 258 1969
subst 1960 1961 1937 1966 1970
addS 6 1
law 1972
subst 1956 1957 1937 1971 1973
intro 1974
gen 1975
mp 1940 1954 1976
gen 1977
mp 12 1935 1978
intro 1979
+ 0 1392
= 1981 1392
imp 3 1982
all 1983
+ 0 0
= 1985 0
ind 3
add0 0
law 1988
mp 1986 1987 1989
+ 0 6
= 1991 1
s 2
s 1906
= 1994 1392
refl 1993
law 1996
subst 1995 2 1 258 1997
addS 0 1
law 1999
subst 1992 1993 1392 1998 2000
intro 2001
gen 2002
mp 1984 1990 2003
mp 4 1980 2004"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 14
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 14 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n3) + (n0 * n5)) = ((n2 * n4) + (n0 * n6))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n3) + (n0 * n5)) = ((n2 * n4) + (n0 * n6)))))))))))) :=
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
