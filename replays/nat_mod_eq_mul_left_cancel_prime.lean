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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n3
v n5
* 5 6
v n2
* 5 8
* 9 0
+ 7 10
v n4
* 5 12
v n0
* 9 14
+ 13 15
= 11 16
imp 17 3
all 18
imp 19 3
imp 20 3
all 21
imp 22 3
* 8 0
+ 6 24
* 8 14
+ 12 26
= 25 27
imp 28 3
all 29
imp 30 3
imp 31 3
all 32
imp 33 3
imp 23 34
imp 4 35
all 36
all 37
all 38
all 39"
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
v n5
* 125 142
* 125 17
* 144 5
+ 143 145
v n4
* 125 147
* 144 1
+ 148 149
= 146 150
imp 151 86
all 152
imp 153 86
imp 154 86
all 155
hyp
v n6
* 125 5
+ 158 159
* 125 1
+ 142 161
= 160 162
imp 163 86
all 164
imp 165 86
imp 166 86
all 167
imp 168 86
v n7
* 147 5
+ 170 171
* 147 1
+ 158 173
= 172 174
imp 175 86
all 176
imp 177 86
imp 178 86
all 179
imp 180 86
+ 158 144
= 182 162
imp 183 86
all 184
imp 185 86
spec 179 5 157
+ 142 66
+ 147 67
= 188 189
spec 184 1 157
= 147 106
imp 192 86
all 193
= 125 0
imp 195 86
spec 111 125 157
mp 196 197 157
+ 142 159
= 182 199
* 182 106
* 199 106
= 201 202
* 147 125
+ 170 204
* 205 106
* 147 17
+ 158 207
* 208 106
= 206 209
= 205 208
imp 210 211
v n8
* 142 147
+ 213 214
* 215 106
= 216 132
= 215 5
imp 217 218
all 219
spec 140 182 157
spec 220 199 221
spec 212 1 222
* 205 1
* 208 1
= 224 225
* 205 142
= 227 1
* 147 158
* 204 17
+ 229 230
* 199 147
* 142 170
* 214 125
+ 233 234
= 235 1
* 147 142
* 204 5
+ 237 238
* 142 158
* 214 17
+ 240 241
= 242 1
* 5 148
+ 244 237
* 208 142
= 1 246
= 246 1
* 5 125
+ 249 142
* 250 147
* 17 147
+ 252 158
* 253 142
= 254 1
* 249 147
+ 256 214
* 252 142
* 158 142
+ 258 259
= 260 1
+ 244 214
* 17 237
+ 263 259
+ 263 1
= 264 265
* 158 1
* 1 158
= 267 268
spec 63 142 157
spec 269 147 270
refl 262
law 272
subst 266 214 237 271 273
+ 1 259
= 260 275
* 252 1
* 17 173
= 277 278
* 159 1
* 125 56
= 280 281
all 282
spec 83 5 157
spec 283 125 284
spec 279 147 285
refl 257
law 287
subst 276 256 244 286 288
subst 261 262 245 274 289
* 253 1
+ 277 267
= 291 292
+ 143 5
* 294 1
* 143 1
+ 296 56
= 295 297
all 298
spec 77 249 157
spec 299 142 300
spec 293 147 301
subst 255 257 245 290 302
* 1 142
= 246 304
= 208 1
+ 142 249
+ 158 1
+ 1 158
= 308 309
spec 15 142 157
spec 310 249 311
= 208 308
* 1 147
= 173 314
spec 63 125 157
spec 315 5 316
refl 199
law 318
subst 313 159 249 317 319
subst 306 307 250 312 320
refl 232
law 322
subst 305 199 250 321 323
subst 248 251 245 303 324
subst 247 232 245 325 323
+ 237 244
+ 240 1
+ 1 240
= 328 329
spec 15 237 157
spec 330 244 331
= 242 328
= 241 1
* 148 5
* 237 17
= 336 1
* 5 147
* 125 338
* 17 142
* 147 340
= 341 1
* 159 147
* 207 142
= 344 304
refl 343
law 346
subst 345 159 249 317 347
= 1 344
* 207 1
* 147 67
= 350 351
* 142 5
* 353 1
* 142 56
= 354 355
all 356
spec 83 125 157
spec 357 5 358
spec 352 147 359
subst 349 343 339 360 347
subst 342 343 256 348 361
subst 342 256 244 286 362
* 125 171
* 142 17
* 147 365
= 366 173
* 142 1
= 368 304
spec 63 147 157
spec 369 5 370
refl 364
law 372
subst 367 171 338 371 373
* 237 1
* 147 368
= 375 376
spec 357 147 358
spec 377 5 378
subst 337 364 339 374 379
subst 337 339 244 363 380
* 1 17
= 241 382
spec 369 125 370
refl 238
law 385
subst 383 204 148 384 386
subst 334 335 244 381 387
refl 239
law 389
subst 333 238 244 388 390
subst 243 327 245 332 391
subst 243 245 232 326 392
subst 236 239 232 393 157
* 17 148
+ 395 229
= 1 235
+ 229 395
+ 233 1
+ 1 233
= 399 400
spec 15 229 157
spec 401 395 402
= 235 399
= 234 1
* 148 17
* 237 125
= 407 1
* 125 252
* 147 143
= 410 1
* 17 125
* 412 147
* 148 1
* 125 173
= 414 415
* 171 1
* 147 56
= 417 418
all 419
spec 83 17 157
spec 420 125 421
spec 416 147 422
* 144 147
* 204 142
= 425 304
spec 315 17 316
refl 424
law 428
subst 426 144 412 427 429
= 1 425
* 204 1
* 147 161
= 432 433
spec 357 17 358
spec 434 147 435
subst 431 424 409 436 429
subst 411 424 413 430 437
subst 411 413 395 423 438
* 125 207
* 142 125
* 147 441
= 442 173
spec 369 17 370
refl 440
law 445
subst 443 207 252 444 446
spec 377 17 378
subst 408 440 409 447 448
subst 408 409 395 439 449
* 1 125
= 234 451
refl 230
law 453
subst 452 204 148 384 454
subst 405 406 395 450 455
refl 231
law 457
subst 404 230 395 456 458
subst 236 398 396 403 459
subst 397 231 396 460 458
+ 412 158
* 462 147
+ 148 170
* 464 142
= 465 1
* 158 147
+ 413 467
* 148 142
* 170 142
+ 469 470
= 471 1
+ 395 467
* 125 237
+ 474 470
+ 474 1
= 475 476
* 170 1
* 1 170
= 478 479
spec 63 158 157
spec 480 147 481
refl 473
law 483
subst 477 467 229 482 484
+ 1 470
= 471 486
refl 468
law 488
subst 487 413 395 423 489
subst 472 473 396 485 490
* 464 1
+ 414 478
= 492 493
+ 237 5
* 495 1
+ 375 56
= 496 497
all 498
spec 77 412 157
spec 499 158 500
spec 494 147 501
subst 466 468 396 491 502
= 227 304
= 205 1
+ 158 412
+ 170 1
+ 1 170
= 507 508
spec 15 158 157
spec 509 412 510
= 205 507
refl 182
law 513
subst 512 144 412 427 514
subst 505 506 462 511 515
* 182 147
refl 517
law 518
subst 504 182 462 516 519
subst 228 463 396 503 520
subst 228 396 231 461 521
subst 228 231 232 394 522
subst 226 147 106 157 523
mp 203 223 524
mp 200 157 525
intro 526
gen 527
mp 194 198 528
intro 529
dne 530
mp 190 191 531
intro 532
mp 186 187 533
intro 534
mp 181 157 535
intro 536
gen 537
mp 153 157 538
intro 539
dne 540
mp 169 157 541
intro 542
gen 543
mp 156 157 544
intro 545
dne 546
intro 547
intro 548
gen 549
gen 550
gen 551
gen 552
intro 553
imp 130 86
= 1 17
= 132 131
= 25 125
imp 558 86
all 559
imp 560 86
= 126 147
imp 562 86
all 563
imp 564 86
* 125 106
= 131 566
= 17 125
imp 567 568
imp 565 569
+ 147 1
= 571 17
imp 572 86
all 573
imp 574 86
= 566 132
= 125 5
imp 576 577
imp 575 578
all 579
spec 137 5 157
spec 580 17 581
spec 570 1 582
= 571 5
imp 584 86
all 585
imp 586 86
imp 587 86
= 8 147
imp 589 86
all 590
imp 591 86
imp 588 592
spec 119 17 157
spec 593 5 594
mp 555 595 157
mp 561 583 596
* 125 6
= 1 598
refl 131
law 600
subst 599 131 132 157 601
mp 557 597 602
refl 5
law 604
subst 556 5 17 603 605
mp 37 157 606
intro 607
= 571 125
imp 609 86
all 610
imp 611 86
= 566 131
= 125 17
imp 613 614
imp 612 615
+ 142 1
= 617 17
imp 618 86
all 619
imp 620 86
* 147 106
= 622 132
= 147 5
imp 623 624
imp 621 625
all 626
spec 137 17 157
spec 627 5 628
spec 616 1 629
mp 130 630 157
mp 133 631 157
mp 37 157 632
intro 633
mp 555 608 634
intro 635
dne 636
intro 637
gen 638
gen 639
gen 640
mp 141 554 641
intro 642
* 1 6
= 644 0
= 147 1
= 147 571
= 1 5
refl 1
law 649
subst 648 1 0 157 650
+ 147 0
= 1 652
+ 125 0
add0 125
law 655
refl 654
law 657
subst 653 654 125 656 658
subst 647 0 1 651 659
subst 646 126 17 157 660
intro 661
+ 61 1
= 663 0
* 5 17
+ 665 1
= 666 0
imp 667 104
spec 123 61 157
spec 668 1 669
+ 665 5
= 671 1
* 5 95
= 1 673
mulS 1 5
law 675
refl 644
law 677
subst 674 644 663 676 678
subst 672 644 0 157 679
mp 664 670 680
mp 104 662 681
intro 682
+ 598 644
+ 598 0
= 684 685
+ 1 673
+ 1 0
= 687 688
= 673 0
imp 689 690
s 125
* 17 692
+ 1 693
= 694 13
= 693 5
imp 695 696
all 697
spec 46 644 157
spec 698 0 699
spec 691 598 700
* 147 95
+ 702 673
= 703 1
* 126 6
+ 147 5
* 706 95
= 707 1
* 17 6
* 125 95
= 710 1
+ 702 0
= 1 712
add0 598
law 714
refl 685
law 716
subst 713 685 598 715 717
= 1 702
refl 598
law 720
subst 719 598 709 157 721
subst 711 598 685 718 722
* 1 95
= 707 724
refl 705
law 726
subst 725 126 17 157 727
subst 708 709 685 723 728
+ 249 125
+ 61 730
+ 1 731
= 1 707
+ 1 125
+ 51 5
* 734 735
+ 5 147
+ 51 17
* 737 738
= 739 1
+ 1 61
+ 741 730
+ 5 665
+ 743 1
+ 5 666
= 744 745
spec 23 1 157
spec 22 61 747
spec 746 730 748
* 1 735
* 125 735
+ 750 751
* 5 738
* 147 738
+ 753 754
= 755 1
+ 741 751
+ 743 754
= 758 744
= 754 1
+ 125 249
+ 1 147
= 571 762
spec 15 125 157
spec 763 249 764
* 125 51
+ 766 159
* 147 51
+ 768 207
= 769 1
+ 125 159
+ 147 207
= 772 571
refl 771
law 774
subst 773 159 249 317 775
+ 1 207
= 769 777
spec 53 125 157
refl 767
law 780
subst 778 766 125 779 781
subst 770 771 761 776 782
+ 51 1
* 147 784
+ 768 173
= 785 786
* 142 8
+ 353 368
= 788 789
all 790
spec 71 125 157
spec 791 51 792
spec 787 5 793
subst 760 767 761 783 794
subst 760 761 730 765 795
refl 757
law 797
subst 759 751 730 796 798
+ 1 754
= 755 800
= 753 1
+ 52 61
* 5 51
+ 804 665
+ 1 665
= 805 806
spec 53 1 157
refl 803
law 809
subst 807 52 1 808 810
* 5 784
+ 804 56
= 812 813
spec 71 1 157
spec 70 51 815
spec 814 5 816
subst 802 803 741 811 817
refl 752
law 819
subst 801 750 741 818 820
subst 756 757 742 799 821
* 737 1
+ 56 173
= 823 824
spec 77 1 157
spec 76 125 826
spec 825 735 827
subst 740 752 742 822 828
subst 740 742 732 749 829
* 734 6
* 737 95
= 832 823
= 95 1
+ 5 51
= 25 42
spec 15 5 157
spec 836 51 837
+ 17 51
= 1 839
= 839 1
+ 5 0
s 842
+ 17 0
s 844
= 845 106
add0 5
law 847
refl 843
law 849
subst 846 842 5 848 850
addS 5 0
law 852
subst 841 843 6 851 853
refl 835
law 855
subst 840 835 6 854 856
subst 834 835 735 838 857
refl 831
law 859
subst 833 6 735 858 860
spec 763 1 764
subst 725 126 734 862 727
subst 708 831 736 861 863
subst 708 736 732 830 864
subst 733 705 732 865 727
+ 730 741
+ 252 147
+ 868 743
= 869 1
+ 61 125
+ 1 871
+ 249 872
+ 665 147
+ 5 874
+ 252 875
= 876 1
+ 249 871
+ 1 878
+ 252 874
+ 5 880
= 881 8
+ 252 666
+ 252 1
+ 665 884
= 883 885
+ 143 8
+ 143 1
+ 5 888
= 887 889
all 890
spec 34 249 157
spec 891 61 892
spec 886 125 893
refl 879
law 895
subst 882 878 731 894 896
+ 252 8
+ 5 884
= 898 899
spec 891 1 892
spec 900 871 901
subst 877 879 732 897 902
+ 125 741
+ 249 904
+ 147 743
+ 252 906
= 907 884
= 906 1
+ 125 61
+ 1 910
+ 147 665
+ 5 912
= 913 8
spec 763 61 764
refl 911
law 916
subst 914 910 871 915 917
+ 147 8
+ 5 571
= 919 920
+ 142 8
+ 5 617
= 922 923
all 924
spec 34 125 157
spec 925 1 926
spec 921 61 927
subst 909 911 872 918 928
refl 905
law 930
subst 908 904 872 929 931
+ 868 1
+ 252 571
= 933 934
+ 294 1
= 936 887
all 937
spec 23 249 157
spec 938 125 939
spec 935 741 940
subst 870 905 873 932 941
subst 870 873 732 903 942
+ 730 644
+ 868 673
= 945 933
= 673 1
= 673 56
subst 948 6 735 858 678
subst 947 750 741 818 949
refl 944
law 951
subst 946 644 741 950 952
= 703 687
= 702 1
= 702 173
subst 956 6 735 858 721
subst 955 751 730 796 957
refl 684
law 959
subst 954 598 730 958 960
subst 704 944 867 953 961
subst 704 867 732 943 962
subst 704 732 705 866 963
subst 704 705 685 729 964
mp 686 701 965
mp 645 683 966
mp 614 157 967
intro 968
gen 969
mp 129 157 970
intro 971
dne 972
intro 973
intro 974
gen 975
gen 976
gen 977
mp 138 643 978
intro 979
+ 5 106
= 981 0
= 106 0
imp 982 983
imp 122 984
all 985
= 688 0
= 0 0
imp 987 988
ind 122
refl 0
law 991
intro 992
mp 989 990 993
= 9 0
nz 8
law 996
s 18
= 998 1
+ 17 6
= 1 1000
addS 5 1
law 1002
refl 981
law 1004
subst 1001 981 9 1003 1005
subst 999 981 0 157 1006
mp 995 997 1007
intro 1008
dne 1009
intro 1010
intro 1011
gen 1012
mp 986 994 1013
gen 1014
mp 124 980 1015
intro 1016
= 96 5
imp 1018 86
all 1019
imp 1020 86
imp 1021 86
= 8 95
imp 1023 86
all 1024
imp 1025 86
imp 1022 1026
all 1027
imp 119 1028
all 1029
imp 89 86
imp 121 86
all 1032
imp 1033 86
imp 1031 1034
all 1035
ind 119
spec 89 1 157
mp 89 157 1038
intro 1039
dne 1040
intro 1041
gen 1042
mp 1036 1037 1043
spec 111 1 157
mp 105 1045 157
= 25 692
imp 1047 86
all 1048
imp 1049 86
s 147
= 8 1051
imp 1052 86
all 1053
imp 1054 86
subst 556 5 106 157 605
= 8 125
imp 1057 86
all 1058
imp 1059 86
spec 102 1 157
spec 101 17 1061
= 126 5
imp 1063 86
all 1064
imp 1065 86
imp 1066 86
spec 593 1 157
+ 692 1
= 1069 17
imp 1070 86
all 1071
imp 1072 86
+ 1051 1
= 1074 5
imp 1075 86
all 1076
imp 1077 86
= 1074 6
imp 1079 86
all 1080
imp 1081 86
imp 587 1082
spec 102 17 157
spec 1083 1 1084
mp 1066 1085 157
subst 1078 106 5 1056 1086
mp 1073 157 1087
intro 1088
mp 1067 1068 1089
mp 1060 1062 1090
subst 1055 106 5 1056 1091
mp 1050 157 1092
intro 1093
gen 1094
mp 109 1046 1095
intro 1096
dne 1097
mp 1026 157 1098
intro 1099
= 8 692
imp 1101 86
all 1102
imp 1103 86
spec 89 6 157
subst 1104 0 1 651 1105
mp 1026 157 1106
intro 1107
mp 105 1100 1108
intro 1109
dne 1110
intro 1111
gen 1112
intro 1113
gen 1114
mp 1030 1044 1115
mp 120 1017 1116
intro 1117
imp 983 86
= 6 106
imp 1120 86
all 1121
imp 1122 86
imp 1119 1123
imp 111 1124
all 1125
imp 988 86
= 0 106
imp 1128 86
all 1129
imp 1130 86
imp 1127 1131
ind 111
mp 988 157 992
intro 1134
dne 1135
intro 1136
mp 1132 1133 1137
= 106 106
spec 1121 1 157
refl 106
law 1141
mp 1139 1140 1142
intro 1143
intro 1144
intro 1145
gen 1146
mp 1126 1138 1147
mp 112 1118 1148
intro 1149
= 1069 95
imp 1151 86
all 1152
imp 1153 86
spec 1152 1 157
+ 692 5
= 1156 106
+ 125 5
= 1 1158
refl 25
law 1160
subst 1159 25 5 157 1161
subst 556 5 25 1162 605
= 1156 1
+ 51 42
s 25
s 1158
= 1 1167
= 1167 1
+ 42 51
+ 5 125
+ 1171 51
= 1172 1
+ 1 738
+ 5 784
+ 51 8
= 1175 1176
spec 34 1 157
spec 33 51 1178
spec 1177 17 1179
+ 1 839
+ 125 51
+ 5 1182
= 1183 8
= 126 734
spec 15 17 157
spec 1185 51 1186
refl 1181
law 1188
subst 1184 839 738 1187 1189
+ 1171 1
+ 5 126
= 1191 1192
spec 22 17 747
spec 1193 51 1194
subst 1173 1181 1174 1190 1195
subst 1173 1174 1165 1180 1196
s 42
= 1 1172
+ 42 0
s 1200
+ 1171 0
s 1202
= 1203 106
add0 42
law 1205
refl 1201
law 1207
subst 1204 1200 42 1206 1208
addS 42 0
law 1210
subst 1173 1201 1198 1209 1211
refl 1170
law 1213
subst 1199 1170 1198 1212 1214
= 1167 106
spec 1185 1 1186
refl 1166
law 1218
subst 1216 25 42 1217 1219
subst 1169 1198 1170 1215 1220
subst 1169 1170 1165 1197 1221
subst 1168 1166 1165 1222 1219
+ 738 1
+ 51 125
+ 1225 5
= 1226 1
+ 51 25
+ 51 1158
= 1229 784
refl 1228
law 1231
subst 1230 25 42 1217 1232
+ 1225 1
+ 51 126
= 1234 1235
+ 735 1
= 1237 1176
all 1238
spec 23 51 157
spec 1239 17 1240
spec 1236 1 1241
subst 1227 1228 1165 1233 1242
= 1156 13
= 692 1
= 1 1182
= 1182 1
s 654
= 1248 106
add0 17
law 1250
refl 845
law 1252
subst 1249 844 17 1251 1253
addS 17 0
law 1255
subst 1247 845 95 1254 1256
refl 839
law 1258
subst 1246 839 95 1257 1259
subst 1245 839 738 1187 1260
refl 96
law 1262
subst 1244 95 738 1261 1263
subst 1164 1224 1165 1243 1264
subst 1164 1165 1166 1223 1265
subst 1157 25 5 1163 1266
mp 97 1155 1267
intro 1268
mp 1154 157 1269
intro 1270
gen 1271
mp 93 157 1272
intro 1273
dne 1274
intro 1275
gen 1276
gen 1277
mp 103 1150 1278
intro 1279
spec 87 1 157
spec 3 1 157
mp 3 1281 1282
intro 1283
gen 1284
mp 90 1280 1285
intro 1286
* 66 106
* 17 132
= 1288 1289
imp 81 1290
all 1291
* 56 0
* 1 0
* 5 1294
= 1293 1295
ind 81
* 66 0
= 1298 1
= 0 1
* 5 0
* 17 0
= 1302 67
= 1 1301
mul0 1
law 1305
refl 1294
law 1307
subst 1304 1294 0 1306 1308
refl 1301
law 1310
subst 1303 0 1294 1309 1311
= 1 1302
mul0 5
law 1314
subst 1313 1301 0 1315 1311
subst 1300 1301 1295 1312 1316
mul0 56
law 1318
subst 1299 0 1295 1317 1319
mp 1296 1297 1320
* 144 6
= 1322 1
+ 79 66
+ 145 144
= 1325 1
+ 80 66
* 125 66
+ 1328 144
= 1329 1
+ 56 5
* 17 1331
+ 66 17
* 125 1333
= 1334 161
= 1 709
mulS 5 1
law 1337
refl 132
law 1339
subst 1336 132 1331 1338 1340
refl 1332
law 1342
subst 1335 1331 132 1341 1343
= 1 1334
+ 66 1
* 125 1346
+ 1328 161
= 1347 1348
* 147 8
+ 171 173
= 1350 1351
all 1352
spec 71 17 157
spec 1353 56 1354
spec 1349 5 1355
subst 1345 1332 1327 1356 1343
subst 1330 1332 1289 1344 1357
+ 1 144
= 1325 1359
refl 1324
law 1361
subst 1360 79 80 157 1362
subst 1326 1327 1289 1358 1363
mulS 66 1
law 1365
subst 1323 1324 1289 1364 1366
intro 1367
gen 1368
mp 1292 1321 1369
gen 1370
gen 1371
mp 84 1287 1372
intro 1373
+ 125 17
* 1375 5
= 1376 1
* 1 18
* 5 1375
= 1379 1
+ 382 61
+ 249 665
= 1382 1
+ 67 61
+ 159 665
+ 159 1
= 1385 1386
spec 63 1 157
spec 62 5 1388
refl 1384
law 1390
subst 1387 61 56 1389 1391
= 1382 806
spec 62 17 1388
refl 1381
law 1395
subst 1393 382 67 1394 1396
subst 1383 1384 74 1392 1397
* 5 126
+ 249 56
= 1399 1400
spec 70 17 815
spec 1401 5 1402
subst 1380 1381 74 1398 1403
* 1375 1
* 1 1375
= 1405 1406
spec 63 18 157
spec 1407 1 1408
subst 1377 1378 74 1404 1409
gen 1410
gen 1411
gen 1412
mp 78 1374 1413
intro 1414
* 17 981
+ 66 131
= 1416 1417
imp 69 1418
all 1419
* 5 688
+ 56 1301
= 1421 1422
ind 69
* 17 842
= 1425 1
= 66 1
+ 56 0
+ 66 0
= 1429 1346
refl 1428
law 1431
subst 1430 0 1301 1316 1432
= 1 1429
add0 56
law 1435
subst 1434 1428 56 1436 1432
subst 1427 1428 1422 1433 1437
= 1425 67
add0 1
law 1440
refl 1421
law 1442
subst 1439 688 1 1441 1443
subst 1426 56 1422 1438 1444
mp 1423 1424 1445
* 125 1000
= 1447 1
* 17 9
* 125 998
= 1450 1
+ 65 17
* 125 18
+ 1453 125
= 1454 1
+ 68 17
+ 144 159
+ 1457 125
= 1458 1
+ 67 17
+ 66 1460
+ 159 125
+ 144 1462
+ 144 1
= 1463 1464
mulS 17 1
law 1466
subst 599 131 1460 1467 601
refl 1461
law 1469
subst 1465 1460 131 1468 1470
+ 1457 1
+ 144 1386
= 1472 1473
+ 204 5
+ 1475 1
+ 204 8
= 1476 1477
all 1478
spec 23 66 157
spec 1479 67 1480
spec 1474 17 1481
subst 1459 1461 1417 1471 1482
= 1454 734
refl 1452
law 1485
subst 1484 65 68 157 1486
subst 1455 1456 1417 1483 1487
mulS 17 8
law 1489
subst 1451 1452 1417 1488 1490
= 1447 161
refl 1416
law 1493
subst 1492 981 9 1003 1494
subst 1448 1449 1417 1491 1495
intro 1496
gen 1497
mp 1420 1446 1498
gen 1499
gen 1500
mp 72 1415 1501
intro 1502
* 106 5
= 132 1504
imp 62 1505
all 1506
= 1294 48
ind 62
= 1301 1
* 0 5
= 1 1511
spec 49 1 157
refl 48
law 1514
subst 1512 48 0 1513 1515
subst 1510 0 48 1516 1306
mp 1508 1509 1517
= 709 1
= 1333 1
+ 61 5
* 6 17
= 1 1522
spec 59 1 157
spec 58 5 1524
refl 1504
law 1526
subst 1523 1504 1521 1525 1527
= 1333 42
refl 1331
law 1530
subst 1529 56 61 157 1531
subst 1520 1521 1504 1528 1532
subst 1519 1331 1504 1533 1338
intro 1534
gen 1535
mp 1507 1518 1536
gen 1537
mp 64 1503 1538
intro 1539
* 6 106
+ 132 106
= 1541 1542
imp 58 1543
all 1544
* 106 0
+ 1294 0
= 1546 1547
ind 58
* 6 0
= 1550 1
+ 1301 0
= 1 1552
add0 1294
law 1554
refl 1547
law 1556
subst 1553 1547 1294 1555 1557
subst 1300 1294 1547 1558 1309
mul0 106
law 1560
subst 1551 0 1547 1559 1561
mp 1548 1549 1562
* 95 6
= 1564 1
+ 55 6
* 95 5
+ 1567 95
= 1568 1
+ 57 6
+ 66 5
+ 1571 95
= 1572 1
+ 57 5
s 1574
+ 1571 17
s 1576
= 1577 1
+ 1331 1
s 1579
+ 1333 5
s 1581
= 1582 1
+ 1331 106
+ 1333 6
+ 1 6
= 1585 1586
refl 1584
law 1588
subst 1587 1331 132 1341 1589
= 1 1585
addS 1331 1
law 1592
subst 1591 1584 1580 1593 1589
subst 1583 1584 1542 1590 1594
= 1577 106
+ 1571 1
+ 1346 5
= 1597 1598
+ 144 5
+ 1600 1
+ 1464 5
= 1601 1602
all 1603
spec 29 56 157
spec 1604 1 1605
spec 1599 5 1606
refl 1575
law 1608
subst 1596 1574 1579 1607 1609
subst 1578 1580 1542 1595 1610
addS 57 5
law 1612
subst 1573 1575 1542 1611 1613
+ 1 95
= 1568 1615
refl 1566
law 1617
subst 1616 55 57 157 1618
subst 1569 1570 1542 1614 1619
mulS 6 1
law 1621
subst 1565 1566 1542 1620 1622
intro 1623
gen 1624
mp 1545 1563 1625
gen 1626
mp 60 1540 1627
intro 1628
= 804 1
+ 1294 1
+ 1301 5
= 1632 1
= 1632 13
refl 1631
law 1635
subst 1634 1294 0 1306 1636
subst 1633 2 1 1282 1637
mulS 1 0
law 1639
subst 1630 1631 1 1638 1640
gen 1641
mp 54 1629 1642
intro 1643
* 0 106
= 1645 0
imp 49 1646
all 1647
* 0 0
= 1649 0
ind 49
mul0 0
law 1652
mp 1650 1651 1653
* 0 6
= 1655 1
+ 48 0
+ 1511 0
= 1658 1
add0 48
law 1660
subst 1659 48 0 157 1661
mulS 0 1
law 1663
subst 1656 1657 0 1662 1664
intro 1665
gen 1666
mp 1648 1654 1667
mp 50 1644 1668
intro 1669
= 126 25
imp 1671 614
= 571 8
imp 1673 624
all 1674
spec 40 17 157
spec 1675 5 1676
spec 1672 1 1677
= 1158 1
= 1171 1
spec 15 1 157
spec 14 5 1681
subst 1680 13 8 1682 157
subst 1679 42 8 1683 1217
mp 36 1678 1684
intro 1685
gen 1686
gen 1687
gen 1688
mp 47 1670 1689
intro 1690
+ 17 106
= 1692 981
imp 1693 37
imp 38 1694
all 1695
= 842 688
= 5 1
imp 1697 1698
ind 38
= 17 1
= 844 1
subst 1702 688 1 1441 157
= 1 844
refl 842
law 1705
subst 1704 842 5 848 1706
subst 1701 842 1 1703 1707
intro 1708
mp 1699 1700 1709
= 1166 9
inj 25 8
law 1712
+ 125 6
= 1714 1
subst 1715 981 9 1003 157
= 1 1714
addS 17 1
law 1718
refl 1692
law 1720
subst 1717 1692 1166 1719 1721
subst 1169 1692 9 1716 1722
mp 1711 1713 1723
mp 36 157 1724
intro 1725
intro 1726
gen 1727
mp 1696 1710 1728
gen 1729
gen 1730
mp 41 1691 1731
intro 1732
+ 125 18
= 1734 1
+ 1375 5
= 1736 1
+ 5 17
+ 1738 1
+ 17 125
+ 1740 1
+ 17 126
= 1741 1742
+ 1158 1
+ 125 8
= 1744 1745
all 1746
spec 23 5 157
spec 1747 17 1748
spec 1743 1 1749
= 1736 13
spec 1185 5 1186
refl 19
law 1753
subst 1751 18 1738 1752 1754
subst 1737 1739 31 1750 1755
= 1 1736
+ 1375 1
+ 125 25
= 1758 1759
+ 706 1
= 1761 919
all 1762
spec 23 17 157
spec 1763 5 1764
spec 1760 1 1765
subst 1757 19 20 1766 1754
subst 1735 19 31 1756 1767
gen 1768
gen 1769
gen 1770
mp 35 1733 1771
intro 1772
+ 17 13
+ 1158 17
= 1 1775
spec 1763 1 1764
spec 1746 5 1777
refl 26
law 1779
subst 1776 26 1774 1778 1780
= 1734 126
spec 836 1 837
refl 20
law 1784
subst 1782 8 13 1783 1785
subst 1735 1774 26 1781 1786
subst 1737 20 26 1787 1766
gen 1788
gen 1789
gen 1790
mp 30 1773 1791
intro 1792
+ 18 106
+ 17 981
= 1794 1795
imp 21 1796
all 1797
+ 8 0
+ 5 688
= 1799 1800
ind 21
+ 18 0
= 1803 1
= 18 25
= 1 842
refl 688
law 1807
subst 1806 688 1 1441 1808
refl 8
law 1810
subst 1805 1 688 1809 1811
add0 8
law 1813
subst 1804 8 1800 1812 1814
mp 1801 1802 1815
+ 1375 6
= 1817 1
s 19
s 1736
= 1820 1
s 20
s 1734
= 1823 1
+ 17 9
+ 125 998
= 1826 126
refl 1825
law 1828
subst 1827 9 981 1006 1829
= 1 1826
addS 17 8
law 1832
subst 1831 1825 1822 1833 1829
subst 1824 1825 1795 1830 1834
= 1820 106
refl 1819
law 1837
subst 1836 19 20 157 1838
subst 1821 1822 1795 1835 1839
addS 18 1
law 1841
subst 1818 1819 1795 1840 1842
intro 1843
gen 1844
mp 1798 1816 1845
gen 1846
gen 1847
mp 24 1793 1848
intro 1849
+ 106 5
= 981 1851
imp 14 1852
all 1853
= 688 2
ind 14
= 842 1
+ 0 5
= 1 1858
refl 2
law 1860
subst 1859 2 1 1282 1861
subst 1857 1 2 1862 1441
mp 1855 1856 1863
= 1000 1
s 13
+ 6 17
= 1 1867
spec 11 1 157
spec 10 5 1869
refl 1851
law 1871
subst 1868 1851 1866 1870 1872
= 998 106
refl 9
law 1875
subst 1874 8 13 157 1876
subst 999 1866 1851 1873 1877
subst 1865 9 1851 1878 1003
intro 1879
gen 1880
mp 1854 1864 1881
gen 1882
mp 16 1850 1883
intro 1884
+ 6 106
s 981
= 1886 1887
imp 10 1888
all 1889
+ 106 0
s 688
= 1891 1892
ind 10
+ 6 0
= 1895 1
subst 1120 1 688 1809 1142
add0 106
law 1898
subst 1896 106 1892 1897 1899
mp 1893 1894 1900
+ 95 6
= 1902 1
s 7
+ 95 5
s 1905
= 1906 1
s 9
s 998
= 1909 106
refl 1908
law 1911
subst 1910 9 981 1006 1912
= 1906 106
refl 1904
law 1915
subst 1914 7 9 157 1916
subst 1907 1908 1887 1913 1917
addS 6 1
law 1919
subst 1903 1904 1887 1918 1920
intro 1921
gen 1922
mp 1890 1901 1923
gen 1924
mp 12 1885 1925
intro 1926
+ 0 106
= 1928 106
imp 3 1929
all 1930
+ 0 0
= 1932 0
ind 3
add0 0
law 1935
mp 1933 1934 1936
+ 0 6
= 1938 1
s 2
s 1858
= 1941 106
refl 1940
law 1943
subst 1942 2 1 157 1944
addS 0 1
law 1946
subst 1939 1940 106 1945 1947
intro 1948
gen 1949
mp 1931 1937 1950
mp 4 1927 1951"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5))))))))))) :=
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
