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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n5
v n3
* 5 6
v n2
* 8 6
* 9 0
+ 7 10
v n4
* 12 6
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
+ 5 24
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
imp 34 23
imp 36 3
imp 35 37
imp 38 3
imp 4 39
all 40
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
= 5 0
imp 142 86
v n5
* 144 125
* 17 125
* 146 5
+ 145 147
v n4
* 149 125
* 146 1
+ 150 151
= 148 152
imp 153 86
all 154
imp 155 86
imp 156 86
all 157
imp 158 86
+ 144 66
+ 149 67
= 160 161
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
imp 167 86
imp 159 168
imp 143 169
all 170
all 171
all 172
all 173
* 144 5
+ 149 175
* 144 1
+ 125 177
= 176 178
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
imp 184 86
* 149 17
* 144 17
* 187 5
+ 186 188
* 125 17
* 187 1
+ 190 191
= 189 192
imp 193 86
all 194
imp 195 86
imp 196 86
all 197
imp 198 86
imp 185 199
all 200
all 201
all 202
all 203
imp 168 159
hyp
= 17 0
imp 207 86
v n6
* 209 149
* 17 149
* 211 5
+ 210 212
* 144 149
* 211 1
+ 214 215
= 213 216
imp 217 86
all 218
imp 219 86
imp 220 86
all 221
imp 222 86
+ 209 66
+ 144 67
= 224 225
imp 226 86
all 227
imp 228 86
imp 229 86
all 230
imp 231 86
imp 223 232
imp 208 233
v n7
* 235 125
+ 236 147
* 209 125
+ 238 151
= 237 239
imp 240 86
all 241
imp 242 86
imp 243 86
all 244
imp 245 86
+ 235 66
+ 209 67
= 247 248
imp 249 86
all 250
imp 251 86
imp 252 86
all 253
imp 254 86
imp 246 255
imp 143 256
all 257
v n8
* 259 125
+ 260 147
= 261 152
imp 262 86
all 263
imp 264 86
imp 265 86
all 266
imp 267 86
+ 259 66
= 269 161
imp 270 86
all 271
imp 272 86
imp 273 86
all 274
imp 275 86
imp 268 276
imp 143 277
all 278
all 279
spec 173 125 206
spec 280 17 281
spec 258 5 282
spec 234 1 283
mp 143 284 206
mp 159 285 206
intro 286
mp 169 206 287
* 125 5
+ 209 289
* 125 1
+ 144 291
= 290 292
imp 293 86
all 294
imp 295 86
imp 296 86
all 297
imp 298 86
* 209 17
* 190 5
+ 300 301
* 190 1
+ 187 303
= 302 304
imp 305 86
all 306
imp 307 86
imp 308 86
all 309
imp 310 86
imp 299 311
* 149 5
+ 235 313
* 149 1
+ 125 315
= 314 316
imp 317 86
all 318
imp 319 86
imp 320 86
all 321
imp 322 86
* 235 17
* 186 5
+ 324 325
* 186 1
+ 190 327
= 326 328
imp 329 86
all 330
imp 331 86
imp 332 86
all 333
imp 334 86
imp 323 335
all 336
spec 203 1 206
spec 202 125 338
spec 337 17 339
spec 312 5 340
mp 168 341 206
intro 342
mp 205 288 343
intro 344
intro 345
gen 346
gen 347
gen 348
gen 349
intro 350
* 238 5
+ 145 352
* 238 1
+ 150 354
= 353 355
imp 356 86
all 357
imp 358 86
imp 359 86
all 360
imp 361 86
* 235 149
* 363 5
+ 210 364
* 363 1
+ 214 366
= 365 367
imp 368 86
all 369
imp 370 86
imp 371 86
all 372
imp 373 86
* 238 17
+ 145 375
= 376 355
imp 377 86
all 378
imp 379 86
spec 372 5 206
spec 378 1 206
= 376 1
* 176 17
+ 144 300
* 385 125
= 386 1
* 178 17
* 209 5
+ 149 389
* 390 125
= 391 1
* 17 144
* 1 393
+ 394 146
+ 150 352
= 1 396
= 396 1
+ 146 394
* 125 149
+ 400 1
+ 1 400
= 401 402
spec 15 146 206
spec 403 394 404
+ 146 191
+ 400 352
= 407 401
= 352 1
* 393 1
* 125 209
* 411 5
= 412 1
* 1 144
* 17 414
* 5 209
* 125 416
= 417 1
* 1 17
* 419 144
* 5 125
* 421 1
* 5 291
= 422 423
spec 83 1 206
spec 82 17 425
spec 424 144 426
* 67 144
* 289 209
* 1 209
= 429 430
* 1 125
= 291 432
spec 63 17 206
spec 433 1 434
refl 428
law 436
subst 431 67 419 435 437
= 1 429
* 289 1
* 125 56
= 440 441
* 313 1
* 149 56
= 443 444
all 445
spec 83 17 206
spec 446 1 447
spec 442 144 448
subst 439 428 415 449 437
subst 418 428 420 438 450
subst 418 420 394 427 451
* 17 177
* 125 389
= 454 291
* 209 1
= 456 430
spec 63 144 206
spec 457 1 458
refl 453
law 460
subst 455 177 414 459 461
* 411 1
* 125 456
= 463 464
spec 446 144 447
spec 465 1 466
subst 413 453 415 462 467
subst 413 415 394 452 468
= 352 61
spec 457 17 458
refl 191
law 472
subst 470 187 393 471 473
subst 409 410 394 469 474
refl 406
law 476
subst 408 191 394 475 477
+ 1 352
= 396 479
* 1 149
= 315 481
spec 63 125 206
spec 482 17 483
refl 192
law 485
subst 480 190 146 484 486
subst 398 406 399 478 487
subst 398 399 395 405 488
subst 397 192 395 489 486
+ 414 125
* 491 17
+ 416 149
* 493 125
= 494 1
* 414 17
+ 496 190
* 416 125
+ 498 150
= 499 1
+ 394 190
* 5 411
+ 502 150
+ 502 1
= 503 504
refl 501
law 506
subst 505 190 146 484 507
+ 1 150
= 499 509
= 498 1
* 1 187
* 5 238
= 513 56
refl 512
law 515
subst 514 187 393 471 516
* 416 1
* 5 456
= 518 519
spec 82 144 425
spec 520 17 521
subst 511 512 394 517 522
refl 497
law 524
subst 510 496 394 523 525
subst 500 501 395 508 526
* 493 1
+ 518 315
= 528 529
* 17 235
+ 531 5
* 532 1
* 531 1
+ 534 56
= 533 535
all 536
spec 77 414 206
spec 537 125 538
spec 530 17 539
subst 495 497 395 527 540
= 391 432
= 390 1
+ 125 414
+ 149 1
+ 1 149
= 545 546
spec 15 125 206
spec 547 414 548
= 390 545
refl 178
law 551
subst 550 177 414 459 552
subst 543 544 491 549 553
refl 388
law 555
subst 542 178 491 554 556
subst 392 492 395 541 557
subst 392 395 192 490 558
= 386 432
refl 384
law 561
subst 560 176 178 206 562
subst 387 388 192 559 563
* 5 393
+ 565 211
= 1 386
* 5 144
+ 568 149
* 569 17
* 17 209
+ 571 144
* 572 125
= 573 1
* 568 17
+ 575 186
* 571 125
+ 577 145
= 578 1
+ 565 186
* 17 411
+ 581 145
+ 581 1
= 582 583
= 177 414
spec 63 149 206
spec 585 17 586
refl 580
law 588
subst 584 186 211 587 589
+ 1 145
= 578 591
= 577 1
* 5 187
* 17 238
= 595 67
refl 594
law 597
subst 596 187 393 471 598
* 571 1
* 17 456
= 600 601
all 442
spec 83 5 206
spec 603 144 604
spec 602 17 605
subst 593 594 565 599 606
refl 576
law 608
subst 592 575 565 607 609
subst 579 580 566 590 610
* 572 1
+ 600 177
= 612 613
* 125 235
+ 615 5
* 616 1
* 615 1
+ 618 56
= 617 619
all 620
spec 77 568 206
spec 621 149 622
spec 614 17 623
subst 574 576 566 611 624
= 385 1
+ 149 568
+ 144 1
+ 1 144
= 628 629
spec 15 149 206
spec 630 568 631
= 385 628
spec 457 5 458
refl 176
law 635
subst 633 175 568 634 636
subst 626 627 569 632 637
subst 560 176 569 638 562
subst 387 570 566 625 639
subst 567 384 566 640 562
+ 211 565
* 125 144
+ 643 1
+ 1 643
= 644 645
spec 15 211 206
spec 646 565 647
+ 211 188
+ 643 375
= 650 644
= 375 1
* 393 5
* 411 17
= 654 1
* 17 568
* 125 571
= 657 1
* 5 17
* 659 144
* 17 291
= 151 661
spec 603 17 604
spec 662 144 663
* 66 144
* 190 209
= 666 430
spec 433 5 434
refl 665
law 669
subst 667 66 659 668 670
= 1 666
* 125 67
= 303 673
spec 446 5 447
spec 674 144 675
subst 672 665 656 676 670
subst 658 665 660 671 677
subst 658 660 565 664 678
* 17 175
* 125 300
= 681 291
refl 680
law 683
subst 682 175 568 634 684
spec 465 5 466
subst 655 680 656 685 686
subst 655 656 565 679 687
= 375 419
refl 188
law 690
subst 689 187 393 471 691
subst 652 653 565 688 692
refl 649
law 694
subst 651 188 565 693 695
+ 1 375
= 376 697
refl 189
law 699
subst 698 186 211 587 700
subst 383 649 642 696 701
subst 383 642 566 648 702
subst 383 566 384 641 703
subst 383 384 192 564 704
mp 193 382 705
intro 706
mp 380 381 707
intro 708
mp 374 206 709
intro 710
gen 711
mp 181 206 712
intro 713
dne 714
mp 362 206 715
intro 716
gen 717
mp 184 206 718
intro 719
dne 720
intro 721
gen 722
gen 723
gen 724
gen 725
mp 204 351 726
intro 727
+ 209 315
= 314 729
imp 730 86
all 731
imp 732 86
imp 733 86
all 734
imp 735 86
+ 209 190
= 737 292
imp 738 86
all 739
imp 740 86
spec 734 5 206
spec 739 1 206
= 149 106
imp 744 86
all 745
= 125 0
imp 747 86
spec 111 125 206
mp 748 749 206
+ 144 289
= 737 751
* 737 106
* 751 106
= 753 754
+ 235 150
* 756 106
+ 209 186
* 758 106
= 757 759
= 756 758
imp 760 761
+ 259 214
* 763 106
= 764 132
= 763 5
imp 765 766
all 767
spec 140 737 206
spec 768 751 769
spec 762 1 770
* 756 1
* 758 1
= 772 773
* 756 144
= 775 1
* 400 17
+ 210 777
* 751 149
* 235 144
* 149 144
* 781 125
+ 780 782
= 783 1
* 400 5
+ 214 785
* 209 144
* 781 17
+ 787 788
= 789 1
* 5 400
+ 791 781
* 758 144
= 1 793
= 793 1
+ 421 144
* 796 149
+ 211 209
* 798 144
= 799 1
* 421 149
+ 801 214
* 211 144
+ 803 787
= 804 1
+ 791 214
* 17 781
+ 807 787
+ 807 1
= 808 809
spec 457 149 458
refl 806
law 812
subst 810 214 781 811 813
+ 1 787
= 804 815
* 17 315
= 215 817
spec 603 125 604
spec 818 149 819
refl 802
law 821
subst 816 801 791 820 822
subst 805 806 792 814 823
* 798 1
+ 215 456
= 825 826
+ 643 5
* 828 1
* 643 1
+ 830 56
= 829 831
all 832
spec 77 421 206
spec 833 144 834
spec 827 149 835
subst 800 802 792 824 836
= 793 414
= 758 1
+ 144 421
+ 209 1
+ 1 209
= 841 842
spec 15 144 206
spec 843 421 844
= 758 841
spec 482 5 483
refl 751
law 848
subst 846 289 421 847 849
subst 839 840 796 845 850
refl 779
law 852
subst 838 751 796 851 853
subst 795 797 792 837 854
subst 794 779 792 855 853
+ 781 791
* 144 209
+ 858 1
+ 1 858
= 859 860
spec 15 781 206
spec 861 791 862
+ 781 785
+ 858 788
= 865 859
= 788 1
* 5 149
* 125 868
* 149 393
= 870 1
* 289 149
* 186 144
= 873 414
refl 872
law 875
subst 874 289 421 847 876
= 1 873
* 149 67
= 327 879
* 175 1
* 144 56
= 881 882
all 883
spec 83 125 206
spec 884 5 885
spec 880 149 886
subst 878 872 869 887 876
subst 871 872 801 877 888
subst 871 801 791 820 889
* 125 313
* 149 187
= 892 315
spec 585 5 586
refl 891
law 895
subst 893 313 868 894 896
* 781 1
* 149 177
= 898 899
spec 884 149 885
spec 900 5 901
subst 867 891 869 897 902
subst 867 869 791 890 903
refl 864
law 905
subst 866 785 791 904 906
+ 1 788
= 789 908
refl 786
law 910
subst 909 214 781 811 911
subst 790 864 857 907 912
subst 790 857 792 863 913
subst 790 792 779 856 914
subst 784 786 779 915 206
* 17 400
* 149 209
+ 917 918
= 1 783
+ 918 917
* 144 235
+ 922 1
+ 1 922
= 923 924
spec 15 918 206
spec 925 917 926
+ 918 777
+ 922 782
= 929 923
= 782 1
* 125 211
* 149 643
= 933 1
* 146 149
* 400 1
* 125 315
= 936 937
spec 446 125 447
spec 938 149 939
* 190 149
* 150 144
= 942 414
refl 941
law 944
subst 943 190 146 484 945
= 1 942
* 150 1
* 149 291
= 948 949
spec 884 17 885
spec 950 149 951
subst 947 941 932 952 945
subst 934 941 935 946 953
subst 934 935 917 940 954
* 125 186
* 149 145
= 957 315
refl 956
law 959
subst 958 186 211 587 960
spec 900 17 901
subst 931 956 932 961 962
subst 931 932 917 955 963
refl 928
law 965
subst 930 777 917 964 966
+ 1 782
= 783 968
* 235 1
* 1 235
= 970 971
spec 63 209 206
spec 972 149 973
refl 778
law 975
subst 969 210 918 974 976
subst 784 928 921 967 977
subst 784 921 919 927 978
subst 920 778 919 979 976
+ 146 209
* 981 149
+ 400 235
* 983 144
= 984 1
+ 935 210
* 400 144
+ 987 780
= 988 1
+ 917 210
* 125 781
+ 991 780
+ 991 1
= 992 993
refl 990
law 995
subst 994 210 918 974 996
+ 1 780
= 988 998
refl 986
law 1000
subst 999 935 917 940 1001
subst 989 990 919 997 1002
* 983 1
+ 936 970
= 1004 1005
+ 781 5
* 1007 1
+ 898 56
= 1008 1009
all 1010
spec 77 146 206
spec 1011 209 1012
spec 1006 149 1013
subst 985 986 919 1003 1014
= 775 414
= 756 1
+ 209 146
+ 235 1
+ 1 235
= 1019 1020
spec 15 209 206
spec 1021 146 1022
= 756 1019
refl 737
law 1025
subst 1024 190 146 484 1026
subst 1017 1018 981 1023 1027
* 737 149
refl 1029
law 1030
subst 1016 737 981 1028 1031
subst 776 982 919 1015 1032
subst 776 919 778 980 1033
subst 776 778 779 916 1034
subst 774 149 106 206 1035
mp 755 771 1036
mp 752 206 1037
intro 1038
gen 1039
mp 746 750 1040
intro 1041
dne 1042
mp 162 743 1043
intro 1044
mp 741 742 1045
intro 1046
mp 736 206 1047
intro 1048
gen 1049
mp 155 206 1050
intro 1051
dne 1052
mp 299 206 1053
intro 1054
gen 1055
mp 158 206 1056
intro 1057
dne 1058
intro 1059
intro 1060
gen 1061
gen 1062
gen 1063
gen 1064
mp 174 728 1065
intro 1066
imp 130 86
= 1 17
= 132 131
= 25 125
imp 1071 86
all 1072
imp 1073 86
= 126 149
imp 1075 86
all 1076
imp 1077 86
* 125 106
= 131 1079
= 17 125
imp 1080 1081
imp 1078 1082
= 545 17
imp 1084 86
all 1085
imp 1086 86
= 1079 132
= 125 5
imp 1088 1089
imp 1087 1090
all 1091
spec 137 5 206
spec 1092 17 1093
spec 1083 1 1094
= 545 5
imp 1096 86
all 1097
imp 1098 86
imp 1099 86
= 8 149
imp 1101 86
all 1102
imp 1103 86
imp 1100 1104
spec 119 17 206
spec 1105 5 1106
mp 1068 1107 206
mp 1074 1095 1108
* 125 6
= 1 1110
refl 131
law 1112
subst 1111 131 132 206 1113
mp 1070 1109 1114
refl 5
law 1116
subst 1069 5 17 1115 1117
mp 37 206 1118
intro 1119
= 545 125
imp 1121 86
all 1122
imp 1123 86
= 1079 131
= 125 17
imp 1125 1126
imp 1124 1127
= 628 17
imp 1129 86
all 1130
imp 1131 86
* 149 106
= 1133 132
= 149 5
imp 1134 1135
imp 1132 1136
all 1137
spec 137 17 206
spec 1138 5 1139
spec 1128 1 1140
mp 130 1141 206
mp 133 1142 206
mp 37 206 1143
intro 1144
mp 1068 1120 1145
intro 1146
dne 1147
intro 1148
gen 1149
gen 1150
gen 1151
mp 141 1067 1152
intro 1153
* 1 6
= 1155 0
= 149 1
= 149 545
= 1 5
refl 1
law 1160
subst 1159 1 0 206 1161
+ 149 0
= 1 1163
+ 125 0
add0 125
law 1166
refl 1165
law 1168
subst 1164 1165 125 1167 1169
subst 1158 0 1 1162 1170
subst 1157 126 17 206 1171
intro 1172
+ 61 1
= 1174 0
+ 659 1
= 1176 0
imp 1177 104
spec 123 61 206
spec 1178 1 1179
+ 659 5
= 1181 1
* 5 95
= 1 1183
mulS 1 5
law 1185
refl 1155
law 1187
subst 1184 1155 1174 1186 1188
subst 1182 1155 0 206 1189
mp 1175 1180 1190
mp 104 1173 1191
intro 1192
+ 1110 1155
+ 1110 0
= 1194 1195
+ 1 1183
+ 1 0
= 1197 1198
= 1183 0
imp 1199 1200
s 125
* 17 1202
+ 1 1203
= 1204 13
= 1203 5
imp 1205 1206
all 1207
spec 46 1155 206
spec 1208 0 1209
spec 1201 1110 1210
* 149 95
+ 1212 1183
= 1213 1
* 126 6
+ 149 5
* 1216 95
= 1217 1
* 17 6
* 125 95
= 1220 1
+ 1212 0
= 1 1222
add0 1110
law 1224
refl 1195
law 1226
subst 1223 1195 1110 1225 1227
= 1 1212
refl 1110
law 1230
subst 1229 1110 1219 206 1231
subst 1221 1110 1195 1228 1232
* 1 95
= 1217 1234
refl 1215
law 1236
subst 1235 126 17 206 1237
subst 1218 1219 1195 1233 1238
+ 421 125
+ 61 1240
+ 1 1241
= 1 1217
+ 1 125
+ 51 5
* 1244 1245
+ 5 149
+ 51 17
* 1247 1248
= 1249 1
+ 1 61
+ 1251 1240
+ 5 659
+ 1253 1
+ 5 1176
= 1254 1255
spec 23 1 206
spec 22 61 1257
spec 1256 1240 1258
* 1 1245
* 125 1245
+ 1260 1261
* 5 1248
* 149 1248
+ 1263 1264
= 1265 1
+ 1251 1261
+ 1253 1264
= 1268 1254
= 1264 1
+ 125 421
spec 547 421 548
* 125 51
+ 1273 289
* 149 51
+ 1275 186
= 1276 1
+ 125 289
+ 149 186
= 1279 545
refl 1278
law 1281
subst 1280 289 421 847 1282
+ 1 186
= 1276 1284
spec 53 125 206
refl 1274
law 1287
subst 1285 1273 125 1286 1288
subst 1277 1278 1271 1283 1289
+ 51 1
* 149 1291
+ 1275 315
= 1292 1293
* 144 8
+ 175 177
= 1295 1296
all 1297
spec 71 125 206
spec 1298 51 1299
spec 1294 5 1300
subst 1270 1274 1271 1290 1301
subst 1270 1271 1240 1272 1302
refl 1267
law 1304
subst 1269 1261 1240 1303 1305
+ 1 1264
= 1265 1307
= 1263 1
+ 52 61
* 5 51
+ 1311 659
+ 1 659
= 1312 1313
spec 53 1 206
refl 1310
law 1316
subst 1314 52 1 1315 1317
* 5 1291
+ 1311 56
= 1319 1320
spec 71 1 206
spec 70 51 1322
spec 1321 5 1323
subst 1309 1310 1251 1318 1324
refl 1262
law 1326
subst 1308 1260 1251 1325 1327
subst 1266 1267 1252 1306 1328
* 1247 1
+ 56 315
= 1330 1331
spec 77 1 206
spec 76 125 1333
spec 1332 1245 1334
subst 1250 1262 1252 1329 1335
subst 1250 1252 1242 1259 1336
* 1244 6
* 1247 95
= 1339 1330
= 95 1
+ 5 51
= 25 42
spec 15 5 206
spec 1343 51 1344
+ 17 51
= 1 1346
= 1346 1
+ 5 0
s 1349
+ 17 0
s 1351
= 1352 106
add0 5
law 1354
refl 1350
law 1356
subst 1353 1349 5 1355 1357
addS 5 0
law 1359
subst 1348 1350 6 1358 1360
refl 1342
law 1362
subst 1347 1342 6 1361 1363
subst 1341 1342 1245 1345 1364
refl 1338
law 1366
subst 1340 6 1245 1365 1367
spec 547 1 548
subst 1235 126 1244 1369 1237
subst 1218 1338 1246 1368 1370
subst 1218 1246 1242 1337 1371
subst 1243 1215 1242 1372 1237
+ 1240 1251
+ 211 149
+ 1375 1253
= 1376 1
+ 61 125
+ 1 1378
+ 421 1379
+ 659 149
+ 5 1381
+ 211 1382
= 1383 1
+ 421 1378
+ 1 1385
+ 211 1381
+ 5 1387
= 1388 8
+ 211 1176
+ 211 1
+ 659 1391
= 1390 1392
+ 643 8
+ 5 644
= 1394 1395
all 1396
spec 34 421 206
spec 1397 61 1398
spec 1393 125 1399
refl 1386
law 1401
subst 1389 1385 1241 1400 1402
+ 211 8
+ 5 1391
= 1404 1405
spec 1397 1 1398
spec 1406 1378 1407
subst 1384 1386 1242 1403 1408
+ 125 1251
+ 421 1410
+ 149 1253
+ 211 1412
= 1413 1391
= 1412 1
+ 125 61
+ 1 1416
+ 149 659
+ 5 1418
= 1419 8
spec 547 61 548
refl 1417
law 1422
subst 1420 1416 1378 1421 1423
+ 149 8
+ 5 545
= 1425 1426
+ 144 8
+ 5 628
= 1428 1429
all 1430
spec 34 125 206
spec 1431 1 1432
spec 1427 61 1433
subst 1415 1417 1379 1424 1434
refl 1411
law 1436
subst 1414 1410 1379 1435 1437
+ 1375 1
+ 211 545
= 1439 1440
+ 828 1
= 1442 1394
all 1443
spec 23 421 206
spec 1444 125 1445
spec 1441 1251 1446
subst 1377 1411 1380 1438 1447
subst 1377 1380 1242 1409 1448
+ 1240 1155
+ 1375 1183
= 1451 1439
= 1183 1
= 1183 56
subst 1454 6 1245 1365 1188
subst 1453 1260 1251 1325 1455
refl 1450
law 1457
subst 1452 1155 1251 1456 1458
= 1213 1197
= 1212 1
= 1212 315
subst 1462 6 1245 1365 1231
subst 1461 1261 1240 1303 1463
refl 1194
law 1465
subst 1460 1110 1240 1464 1466
subst 1214 1450 1374 1459 1467
subst 1214 1374 1242 1449 1468
subst 1214 1242 1215 1373 1469
subst 1214 1215 1195 1239 1470
mp 1196 1211 1471
mp 1156 1193 1472
mp 1126 206 1473
intro 1474
gen 1475
mp 129 206 1476
intro 1477
dne 1478
intro 1479
intro 1480
gen 1481
gen 1482
gen 1483
mp 138 1154 1484
intro 1485
+ 5 106
= 1487 0
= 106 0
imp 1488 1489
imp 122 1490
all 1491
= 1198 0
= 0 0
imp 1493 1494
ind 122
refl 0
law 1497
intro 1498
mp 1495 1496 1499
= 9 0
nz 8
law 1502
s 18
= 1504 1
+ 17 6
= 1 1506
addS 5 1
law 1508
refl 1487
law 1510
subst 1507 1487 9 1509 1511
subst 1505 1487 0 206 1512
mp 1501 1503 1513
intro 1514
dne 1515
intro 1516
intro 1517
gen 1518
mp 1492 1500 1519
gen 1520
mp 124 1486 1521
intro 1522
= 96 5
imp 1524 86
all 1525
imp 1526 86
imp 1527 86
= 8 95
imp 1529 86
all 1530
imp 1531 86
imp 1528 1532
all 1533
imp 119 1534
all 1535
imp 89 86
imp 121 86
all 1538
imp 1539 86
imp 1537 1540
all 1541
ind 119
spec 89 1 206
mp 89 206 1544
intro 1545
dne 1546
intro 1547
gen 1548
mp 1542 1543 1549
spec 111 1 206
mp 105 1551 206
= 25 1202
imp 1553 86
all 1554
imp 1555 86
s 149
= 8 1557
imp 1558 86
all 1559
imp 1560 86
subst 1069 5 106 206 1117
= 8 125
imp 1563 86
all 1564
imp 1565 86
spec 102 1 206
spec 101 17 1567
= 126 5
imp 1569 86
all 1570
imp 1571 86
imp 1572 86
spec 1105 1 206
+ 1202 1
= 1575 17
imp 1576 86
all 1577
imp 1578 86
+ 1557 1
= 1580 5
imp 1581 86
all 1582
imp 1583 86
= 1580 6
imp 1585 86
all 1586
imp 1587 86
imp 1099 1588
spec 102 17 206
spec 1589 1 1590
mp 1572 1591 206
subst 1584 106 5 1562 1592
mp 1579 206 1593
intro 1594
mp 1573 1574 1595
mp 1566 1568 1596
subst 1561 106 5 1562 1597
mp 1556 206 1598
intro 1599
gen 1600
mp 109 1552 1601
intro 1602
dne 1603
mp 1532 206 1604
intro 1605
= 8 1202
imp 1607 86
all 1608
imp 1609 86
spec 89 6 206
subst 1610 0 1 1162 1611
mp 1532 206 1612
intro 1613
mp 105 1606 1614
intro 1615
dne 1616
intro 1617
gen 1618
intro 1619
gen 1620
mp 1536 1550 1621
mp 120 1523 1622
intro 1623
imp 1489 86
= 6 106
imp 1626 86
all 1627
imp 1628 86
imp 1625 1629
imp 111 1630
all 1631
imp 1494 86
= 0 106
imp 1634 86
all 1635
imp 1636 86
imp 1633 1637
ind 111
mp 1494 206 1498
intro 1640
dne 1641
intro 1642
mp 1638 1639 1643
= 106 106
spec 1627 1 206
refl 106
law 1647
mp 1645 1646 1648
intro 1649
intro 1650
intro 1651
gen 1652
mp 1632 1644 1653
mp 112 1624 1654
intro 1655
= 1575 95
imp 1657 86
all 1658
imp 1659 86
spec 1658 1 206
+ 1202 5
= 1662 106
+ 125 5
= 1 1664
refl 25
law 1666
subst 1665 25 5 206 1667
subst 1069 5 25 1668 1117
= 1662 1
+ 51 42
s 25
s 1664
= 1 1673
= 1673 1
+ 42 51
+ 5 125
+ 1677 51
= 1678 1
+ 1 1248
+ 5 1291
+ 51 8
= 1681 1682
spec 34 1 206
spec 33 51 1684
spec 1683 17 1685
+ 1 1346
+ 125 51
+ 5 1688
= 1689 8
= 126 1244
spec 15 17 206
spec 1691 51 1692
refl 1687
law 1694
subst 1690 1346 1248 1693 1695
+ 1677 1
+ 5 126
= 1697 1698
spec 22 17 1257
spec 1699 51 1700
subst 1679 1687 1680 1696 1701
subst 1679 1680 1671 1686 1702
s 42
= 1 1678
+ 42 0
s 1706
+ 1677 0
s 1708
= 1709 106
add0 42
law 1711
refl 1707
law 1713
subst 1710 1706 42 1712 1714
addS 42 0
law 1716
subst 1679 1707 1704 1715 1717
refl 1676
law 1719
subst 1705 1676 1704 1718 1720
= 1673 106
spec 1691 1 1692
refl 1672
law 1724
subst 1722 25 42 1723 1725
subst 1675 1704 1676 1721 1726
subst 1675 1676 1671 1703 1727
subst 1674 1672 1671 1728 1725
+ 1248 1
+ 51 125
+ 1731 5
= 1732 1
+ 51 25
+ 51 1664
= 1735 1291
refl 1734
law 1737
subst 1736 25 42 1723 1738
+ 1731 1
+ 51 126
= 1740 1741
+ 1245 1
= 1743 1682
all 1744
spec 23 51 206
spec 1745 17 1746
spec 1742 1 1747
subst 1733 1734 1671 1739 1748
= 1662 13
= 1202 1
= 1 1688
= 1688 1
s 1165
= 1754 106
add0 17
law 1756
refl 1352
law 1758
subst 1755 1351 17 1757 1759
addS 17 0
law 1761
subst 1753 1352 95 1760 1762
refl 1346
law 1764
subst 1752 1346 95 1763 1765
subst 1751 1346 1248 1693 1766
refl 96
law 1768
subst 1750 95 1248 1767 1769
subst 1670 1730 1671 1749 1770
subst 1670 1671 1672 1729 1771
subst 1663 25 5 1669 1772
mp 97 1661 1773
intro 1774
mp 1660 206 1775
intro 1776
gen 1777
mp 93 206 1778
intro 1779
dne 1780
intro 1781
gen 1782
gen 1783
mp 103 1656 1784
intro 1785
spec 87 1 206
spec 3 1 206
mp 3 1787 1788
intro 1789
gen 1790
mp 90 1786 1791
intro 1792
* 66 106
* 17 132
= 1794 1795
imp 81 1796
all 1797
* 56 0
* 1 0
* 5 1800
= 1799 1801
ind 81
* 66 0
= 1804 1
= 0 1
* 5 0
* 17 0
= 1808 67
= 1 1807
mul0 1
law 1811
refl 1800
law 1813
subst 1810 1800 0 1812 1814
refl 1807
law 1816
subst 1809 0 1800 1815 1817
= 1 1808
mul0 5
law 1820
subst 1819 1807 0 1821 1817
subst 1806 1807 1801 1818 1822
mul0 56
law 1824
subst 1805 0 1801 1823 1825
mp 1802 1803 1826
* 190 6
= 1828 1
+ 79 66
+ 301 190
= 1831 1
+ 80 66
* 125 66
+ 1834 190
= 1835 1
+ 56 5
* 17 1837
+ 66 17
* 125 1839
= 1840 291
= 1 1219
mulS 5 1
law 1843
refl 132
law 1845
subst 1842 132 1837 1844 1846
refl 1838
law 1848
subst 1841 1837 132 1847 1849
= 1 1840
+ 66 1
* 125 1852
+ 1834 291
= 1853 1854
* 149 8
+ 313 315
= 1856 1857
all 1858
spec 71 17 206
spec 1859 56 1860
spec 1855 5 1861
subst 1851 1838 1833 1862 1849
subst 1836 1838 1795 1850 1863
+ 1 190
= 1831 1865
refl 1830
law 1867
subst 1866 79 80 206 1868
subst 1832 1833 1795 1864 1869
mulS 66 1
law 1871
subst 1829 1830 1795 1870 1872
intro 1873
gen 1874
mp 1798 1827 1875
gen 1876
gen 1877
mp 84 1793 1878
intro 1879
+ 125 17
* 1881 5
= 1882 1
* 1 18
* 5 1881
= 1885 1
+ 419 61
+ 421 659
= 1888 1
+ 67 61
+ 289 659
+ 289 1
= 1891 1892
spec 63 1 206
spec 62 5 1894
refl 1890
law 1896
subst 1893 61 56 1895 1897
= 1888 1313
spec 62 17 1894
refl 1887
law 1901
subst 1899 419 67 1900 1902
subst 1889 1890 74 1898 1903
* 5 126
+ 421 56
= 1905 1906
spec 70 17 1322
spec 1907 5 1908
subst 1886 1887 74 1904 1909
* 1881 1
* 1 1881
= 1911 1912
spec 63 18 206
spec 1913 1 1914
subst 1883 1884 74 1910 1915
gen 1916
gen 1917
gen 1918
mp 78 1880 1919
intro 1920
* 17 1487
+ 66 131
= 1922 1923
imp 69 1924
all 1925
* 5 1198
+ 56 1807
= 1927 1928
ind 69
* 17 1349
= 1931 1
= 66 1
+ 56 0
+ 66 0
= 1935 1852
refl 1934
law 1937
subst 1936 0 1807 1822 1938
= 1 1935
add0 56
law 1941
subst 1940 1934 56 1942 1938
subst 1933 1934 1928 1939 1943
= 1931 67
add0 1
law 1946
refl 1927
law 1948
subst 1945 1198 1 1947 1949
subst 1932 56 1928 1944 1950
mp 1929 1930 1951
* 125 1506
= 1953 1
* 17 9
* 125 1504
= 1956 1
+ 65 17
* 125 18
+ 1959 125
= 1960 1
+ 68 17
+ 190 289
+ 1963 125
= 1964 1
+ 67 17
+ 66 1966
+ 289 125
+ 190 1968
+ 190 1
= 1969 1970
mulS 17 1
law 1972
subst 1111 131 1966 1973 1113
refl 1967
law 1975
subst 1971 1966 131 1974 1976
+ 1963 1
+ 190 1892
= 1978 1979
+ 150 5
+ 1981 1
+ 150 8
= 1982 1983
all 1984
spec 23 66 206
spec 1985 67 1986
spec 1980 17 1987
subst 1965 1967 1923 1977 1988
= 1960 1244
refl 1958
law 1991
subst 1990 65 68 206 1992
subst 1961 1962 1923 1989 1993
mulS 17 8
law 1995
subst 1957 1958 1923 1994 1996
= 1953 291
refl 1922
law 1999
subst 1998 1487 9 1509 2000
subst 1954 1955 1923 1997 2001
intro 2002
gen 2003
mp 1926 1952 2004
gen 2005
gen 2006
mp 72 1921 2007
intro 2008
* 106 5
= 132 2010
imp 62 2011
all 2012
= 1800 48
ind 62
= 1807 1
* 0 5
= 1 2017
spec 49 1 206
refl 48
law 2020
subst 2018 48 0 2019 2021
subst 2016 0 48 2022 1812
mp 2014 2015 2023
= 1219 1
= 1839 1
+ 61 5
* 6 17
= 1 2028
spec 59 1 206
spec 58 5 2030
refl 2010
law 2032
subst 2029 2010 2027 2031 2033
= 1839 42
refl 1837
law 2036
subst 2035 56 61 206 2037
subst 2026 2027 2010 2034 2038
subst 2025 1837 2010 2039 1844
intro 2040
gen 2041
mp 2013 2024 2042
gen 2043
mp 64 2009 2044
intro 2045
* 6 106
+ 132 106
= 2047 2048
imp 58 2049
all 2050
* 106 0
+ 1800 0
= 2052 2053
ind 58
* 6 0
= 2056 1
+ 1807 0
= 1 2058
add0 1800
law 2060
refl 2053
law 2062
subst 2059 2053 1800 2061 2063
subst 1806 1800 2053 2064 1815
mul0 106
law 2066
subst 2057 0 2053 2065 2067
mp 2054 2055 2068
* 95 6
= 2070 1
+ 55 6
* 95 5
+ 2073 95
= 2074 1
+ 57 6
+ 66 5
+ 2077 95
= 2078 1
+ 57 5
s 2080
+ 2077 17
s 2082
= 2083 1
+ 1837 1
s 2085
+ 1839 5
s 2087
= 2088 1
+ 1837 106
+ 1839 6
+ 1 6
= 2091 2092
refl 2090
law 2094
subst 2093 1837 132 1847 2095
= 1 2091
addS 1837 1
law 2098
subst 2097 2090 2086 2099 2095
subst 2089 2090 2048 2096 2100
= 2083 106
+ 2077 1
+ 1852 5
= 2103 2104
+ 190 5
+ 2106 1
+ 1970 5
= 2107 2108
all 2109
spec 29 56 206
spec 2110 1 2111
spec 2105 5 2112
refl 2081
law 2114
subst 2102 2080 2085 2113 2115
subst 2084 2086 2048 2101 2116
addS 57 5
law 2118
subst 2079 2081 2048 2117 2119
+ 1 95
= 2074 2121
refl 2072
law 2123
subst 2122 55 57 206 2124
subst 2075 2076 2048 2120 2125
mulS 6 1
law 2127
subst 2071 2072 2048 2126 2128
intro 2129
gen 2130
mp 2051 2069 2131
gen 2132
mp 60 2046 2133
intro 2134
= 1311 1
+ 1800 1
+ 1807 5
= 2138 1
= 2138 13
refl 2137
law 2141
subst 2140 1800 0 1812 2142
subst 2139 2 1 1788 2143
mulS 1 0
law 2145
subst 2136 2137 1 2144 2146
gen 2147
mp 54 2135 2148
intro 2149
* 0 106
= 2151 0
imp 49 2152
all 2153
* 0 0
= 2155 0
ind 49
mul0 0
law 2158
mp 2156 2157 2159
* 0 6
= 2161 1
+ 48 0
+ 2017 0
= 2164 1
add0 48
law 2166
subst 2165 48 0 206 2167
mulS 0 1
law 2169
subst 2162 2163 0 2168 2170
intro 2171
gen 2172
mp 2154 2160 2173
mp 50 2150 2174
intro 2175
= 126 25
imp 2177 1126
= 545 8
imp 2179 1135
all 2180
spec 40 17 206
spec 2181 5 2182
spec 2178 1 2183
= 1664 1
= 1677 1
spec 15 1 206
spec 14 5 2187
subst 2186 13 8 2188 206
subst 2185 42 8 2189 1723
mp 36 2184 2190
intro 2191
gen 2192
gen 2193
gen 2194
mp 47 2176 2195
intro 2196
+ 17 106
= 2198 1487
imp 2199 37
imp 38 2200
all 2201
= 1349 1198
= 5 1
imp 2203 2204
ind 38
= 17 1
= 1351 1
subst 2208 1198 1 1947 206
= 1 1351
refl 1349
law 2211
subst 2210 1349 5 1355 2212
subst 2207 1349 1 2209 2213
intro 2214
mp 2205 2206 2215
= 1672 9
inj 25 8
law 2218
+ 125 6
= 2220 1
subst 2221 1487 9 1509 206
= 1 2220
addS 17 1
law 2224
refl 2198
law 2226
subst 2223 2198 1672 2225 2227
subst 1675 2198 9 2222 2228
mp 2217 2219 2229
mp 36 206 2230
intro 2231
intro 2232
gen 2233
mp 2202 2216 2234
gen 2235
gen 2236
mp 41 2197 2237
intro 2238
+ 125 18
= 2240 1
+ 1881 5
= 2242 1
+ 5 17
+ 2244 1
+ 17 125
+ 2246 1
+ 17 126
= 2247 2248
+ 1664 1
+ 125 8
= 2250 2251
all 2252
spec 23 5 206
spec 2253 17 2254
spec 2249 1 2255
= 2242 13
spec 1691 5 1692
refl 19
law 2259
subst 2257 18 2244 2258 2260
subst 2243 2245 31 2256 2261
= 1 2242
+ 1881 1
+ 125 25
= 2264 2265
+ 1216 1
= 2267 1425
all 2268
spec 23 17 206
spec 2269 5 2270
spec 2266 1 2271
subst 2263 19 20 2272 2260
subst 2241 19 31 2262 2273
gen 2274
gen 2275
gen 2276
mp 35 2239 2277
intro 2278
+ 17 13
+ 1664 17
= 1 2281
spec 2269 1 2270
spec 2252 5 2283
refl 26
law 2285
subst 2282 26 2280 2284 2286
= 2240 126
spec 1343 1 1344
refl 20
law 2290
subst 2288 8 13 2289 2291
subst 2241 2280 26 2287 2292
subst 2243 20 26 2293 2272
gen 2294
gen 2295
gen 2296
mp 30 2279 2297
intro 2298
+ 18 106
+ 17 1487
= 2300 2301
imp 21 2302
all 2303
+ 8 0
+ 5 1198
= 2305 2306
ind 21
+ 18 0
= 2309 1
= 18 25
= 1 1349
refl 1198
law 2313
subst 2312 1198 1 1947 2314
refl 8
law 2316
subst 2311 1 1198 2315 2317
add0 8
law 2319
subst 2310 8 2306 2318 2320
mp 2307 2308 2321
+ 1881 6
= 2323 1
s 19
s 2242
= 2326 1
s 20
s 2240
= 2329 1
+ 17 9
+ 125 1504
= 2332 126
refl 2331
law 2334
subst 2333 9 1487 1512 2335
= 1 2332
addS 17 8
law 2338
subst 2337 2331 2328 2339 2335
subst 2330 2331 2301 2336 2340
= 2326 106
refl 2325
law 2343
subst 2342 19 20 206 2344
subst 2327 2328 2301 2341 2345
addS 18 1
law 2347
subst 2324 2325 2301 2346 2348
intro 2349
gen 2350
mp 2304 2322 2351
gen 2352
gen 2353
mp 24 2299 2354
intro 2355
+ 106 5
= 1487 2357
imp 14 2358
all 2359
= 1198 2
ind 14
= 1349 1
+ 0 5
= 1 2364
refl 2
law 2366
subst 2365 2 1 1788 2367
subst 2363 1 2 2368 1947
mp 2361 2362 2369
= 1506 1
s 13
+ 6 17
= 1 2373
spec 11 1 206
spec 10 5 2375
refl 2357
law 2377
subst 2374 2357 2372 2376 2378
= 1504 106
refl 9
law 2381
subst 2380 8 13 206 2382
subst 1505 2372 2357 2379 2383
subst 2371 9 2357 2384 1509
intro 2385
gen 2386
mp 2360 2370 2387
gen 2388
mp 16 2356 2389
intro 2390
+ 6 106
s 1487
= 2392 2393
imp 10 2394
all 2395
+ 106 0
s 1198
= 2397 2398
ind 10
+ 6 0
= 2401 1
subst 1626 1 1198 2315 1648
add0 106
law 2404
subst 2402 106 2398 2403 2405
mp 2399 2400 2406
+ 95 6
= 2408 1
s 7
+ 95 5
s 2411
= 2412 1
s 9
s 1504
= 2415 106
refl 2414
law 2417
subst 2416 9 1487 1512 2418
= 2412 106
refl 2410
law 2421
subst 2420 7 9 206 2422
subst 2413 2414 2393 2419 2423
addS 6 1
law 2425
subst 2409 2410 2393 2424 2426
intro 2427
gen 2428
mp 2396 2407 2429
gen 2430
mp 12 2391 2431
intro 2432
+ 0 106
= 2434 106
imp 3 2435
all 2436
+ 0 0
= 2438 0
ind 3
add0 0
law 2441
mp 2439 2440 2442
+ 0 6
= 2444 1
s 2
s 2364
= 2447 106
refl 2446
law 2449
subst 2448 2 1 206 2450
addS 0 1
law 2452
subst 2445 2446 106 2451 2453
intro 2454
gen 2455
mp 2437 2443 2456
mp 4 2433 2457"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5))) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5)))))))))))) :=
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
