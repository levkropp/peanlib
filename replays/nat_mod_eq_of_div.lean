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
z
= 0 1
v n2
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n4
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 7
v n5
= 17 18
imp 19 11
all 20
imp 21 11
* 9 0
+ 23 7
v n7
= 24 25
imp 26 11
imp 22 27
imp 28 11
imp 29 11
all 30
imp 31 11
imp 14 32
imp 33 11
imp 5 34
imp 35 11
= 15 1
imp 2 37
* 9 3
+ 39 7
v n6
= 40 41
imp 42 11
imp 22 43
imp 44 11
imp 45 11
all 46
imp 47 11
imp 14 48
imp 49 11
imp 38 50
imp 51 11
= 7 1
imp 2 53
* 9 15
+ 55 7
= 56 18
imp 57 11
imp 22 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 14 63
imp 64 11
imp 54 65
imp 66 11
+ 0 55
* 9 7
+ 3 69
= 68 70
imp 71 11
all 72
imp 73 11
imp 74 11
all 75
imp 76 11
imp 67 77
imp 52 78
imp 36 79
all 80
all 81
all 82
* 15 7
= 84 0
imp 85 11
all 86
imp 87 11
= 84 3
imp 89 11
all 90
imp 91 11
= 84 9
imp 93 11
all 94
imp 95 11
* 18 15
+ 9 97
* 18 7
+ 0 99
= 98 100
imp 101 11
all 102
imp 103 11
imp 104 11
all 105
imp 106 11
imp 96 107
imp 92 108
imp 88 109
imp 83 110
all 111
all 112
all 113
all 114"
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
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 5 1
= 25 5
imp 93 82
all 94
imp 95 82
imp 92 96
all 97
all 98
v n3
+ 100 1
= 101 17
imp 102 82
all 103
imp 104 82
= 101 5
imp 106 82
all 107
imp 108 82
imp 96 109
imp 105 110
all 111
all 112
all 113
v n4
+ 115 1
= 116 100
imp 117 82
all 118
imp 119 82
+ 115 17
+ 121 1
+ 100 5
= 122 123
imp 124 82
all 125
imp 126 82
imp 96 127
imp 120 128
all 129
all 130
all 131
all 132
* 115 17
+ 134 1
* 100 5
= 135 136
imp 137 82
all 138
imp 139 82
imp 96 140
imp 120 141
all 142
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 82
all 150
imp 151 82
imp 96 152
all 153
all 154
= 7 5
imp 156 82
all 157
imp 158 82
imp 159 82
all 160
= 148 5
imp 162 82
all 163
imp 164 82
imp 92 82
imp 165 166
all 167
all 168
= 1 0
imp 170 82
s 1
= 5 172
imp 173 82
all 174
imp 175 82
imp 171 176
all 177
imp 96 82
= 8 17
imp 180 82
all 181
imp 182 82
imp 179 183
all 184
all 185
imp 166 165
imp 96 187
all 188
all 189
imp 183 92
imp 96 191
all 192
all 193
s 0
+ 195 1
= 196 5
imp 197 82
all 198
imp 199 82
imp 200 176
all 201
= 196 6
imp 203 82
all 204
imp 205 82
all 206
s 100
= 7 208
imp 209 82
all 210
imp 211 82
* 208 1
+ 213 5
= 214 17
imp 215 82
all 216
imp 217 82
imp 218 82
imp 212 219
imp 220 82
imp 221 82
all 222
imp 223 82
all 224
all 225
= 7 100
imp 227 82
all 228
imp 229 82
+ 62 1
= 231 100
imp 232 82
imp 230 233
imp 234 82
imp 235 82
all 236
imp 237 82
imp 238 82
all 239
imp 240 82
imp 200 241
all 242
all 243
= 17 0
= 5 0
imp 245 246
= 196 100
imp 248 82
all 249
imp 250 82
= 7 115
imp 252 82
all 253
imp 254 82
* 100 17
+ 256 1
= 257 115
imp 258 82
imp 255 259
imp 260 82
imp 261 82
all 262
imp 263 82
imp 251 264
imp 265 82
imp 247 266
imp 267 82
imp 235 268
all 269
all 270
all 271
all 272
imp 246 170
= 196 17
imp 275 82
all 276
imp 277 82
imp 278 238
imp 279 82
imp 274 280
imp 281 82
imp 282 82
all 283
imp 284 82
all 285
all 286
= 7 17
imp 288 82
all 289
imp 290 82
imp 179 291
all 292
all 293
s 115
+ 295 1
v n5
s 297
= 296 298
imp 299 82
all 300
imp 301 82
* 295 5
+ 303 100
= 304 297
* 295 1
+ 306 17
= 307 297
imp 308 183
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 208 1
= 318 297
imp 319 82
all 320
imp 321 82
* 115 100
+ 323 17
= 324 297
imp 325 82
imp 322 326
imp 327 82
= 7 297
imp 329 82
all 330
imp 331 82
* 115 5
+ 333 1
= 334 297
imp 335 82
imp 332 336
imp 337 82
= 100 5
= 17 1
imp 340 82
imp 339 341
imp 342 82
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
imp 245 170
+ 136 1
= 353 115
imp 354 82
imp 255 355
imp 356 82
imp 357 82
all 358
imp 359 82
imp 251 360
imp 361 82
imp 352 362
imp 363 82
imp 364 92
imp 268 365
all 366
all 367
all 368
all 369
* 100 1
= 371 17
imp 372 82
all 373
imp 374 82
= 353 17
imp 376 82
imp 255 377
imp 378 82
imp 379 82
all 380
imp 381 82
imp 251 382
imp 383 82
imp 352 384
imp 385 82
= 63 5
imp 386 387
imp 375 388
all 389
all 390
all 391
* 297 5
+ 115 393
* 297 1
+ 100 395
= 394 396
imp 397 82
all 398
imp 399 82
imp 400 82
all 401
imp 402 82
* 17 115
* 17 297
* 405 5
+ 404 406
* 17 100
* 405 1
+ 408 409
= 407 410
imp 411 82
all 412
imp 413 82
imp 414 82
all 415
imp 416 82
imp 403 417
all 418
all 419
all 420
all 421
= 231 297
imp 423 82
imp 230 424
imp 425 82
imp 426 82
all 427
imp 428 82
imp 278 429
imp 430 82
imp 274 431
imp 432 82
imp 433 82
all 434
v n6
= 231 436
imp 437 82
imp 230 438
imp 439 82
imp 440 82
all 441
imp 442 82
imp 278 443
imp 444 82
imp 274 445
imp 446 82
imp 447 82
all 448
imp 449 82
hyp
spec 286 100 451
spec 450 1 452
* 436 5
+ 297 454
* 436 1
+ 115 456
= 455 457
imp 458 82
all 459
imp 460 82
imp 461 82
all 462
imp 463 82
= 353 297
imp 465 82
imp 255 466
imp 467 82
imp 468 82
all 469
imp 470 82
imp 251 471
imp 472 82
imp 352 473
imp 474 82
imp 475 82
all 476
spec 450 5 452
v n7
* 479 5
+ 436 480
* 479 1
+ 297 482
= 481 483
imp 484 82
all 485
imp 486 82
imp 487 82
all 488
imp 489 82
= 100 0
imp 491 170
= 196 115
imp 493 82
all 494
imp 495 82
imp 338 82
all 497
imp 498 82
imp 496 499
imp 500 82
imp 492 501
imp 502 82
imp 503 82
all 504
spec 450 17 452
v n8
* 507 5
+ 479 508
* 507 1
+ 436 510
= 509 511
imp 512 82
all 513
imp 514 82
imp 515 82
all 516
imp 517 82
+ 507 62
+ 479 63
= 519 520
imp 521 82
all 522
imp 523 82
imp 524 82
all 525
imp 526 82
imp 491 245
+ 323 1
= 529 479
imp 530 82
imp 332 531
imp 532 82
imp 533 82
all 534
imp 535 82
imp 496 536
imp 537 82
imp 528 538
imp 539 82
* 115 1
= 541 479
imp 542 82
all 543
imp 544 82
= 395 507
imp 546 82
all 547
imp 548 82
= 115 0
imp 550 170
= 196 297
imp 552 82
all 553
imp 554 82
= 7 436
imp 556 82
all 557
imp 558 82
+ 393 1
= 560 507
imp 561 82
imp 559 562
imp 563 82
imp 564 82
all 565
imp 566 82
imp 555 567
imp 568 82
imp 551 569
imp 570 82
imp 571 542
imp 549 572
= 456 17
imp 574 82
all 575
imp 576 82
= 297 0
imp 578 170
= 196 436
imp 580 82
all 581
imp 582 82
= 7 479
imp 584 82
all 585
imp 586 82
+ 454 1
= 588 17
imp 589 82
imp 587 590
imp 591 82
imp 592 82
all 593
imp 594 82
imp 583 595
imp 596 82
imp 579 597
imp 598 82
= 395 5
imp 599 600
imp 577 601
all 602
spec 391 100 451
spec 603 436 604
spec 573 17 605
mp 545 606 451
mp 540 607 451
* 436 297
* 609 5
+ 507 610
* 609 1
+ 17 612
= 611 613
imp 614 82
all 615
imp 616 82
imp 617 82
all 618
imp 619 82
= 541 297
imp 621 82
all 622
imp 623 82
= 395 436
imp 625 82
all 626
imp 627 82
= 560 436
imp 629 82
imp 559 630
imp 631 82
imp 632 82
all 633
imp 634 82
imp 555 635
imp 636 82
imp 551 637
imp 638 82
imp 639 621
imp 628 640
spec 603 115 604
spec 641 1 642
mp 624 643 451
mp 503 644 451
+ 17 610
* 436 100
+ 647 612
= 646 648
imp 649 82
all 650
imp 651 82
imp 652 82
all 653
imp 654 82
imp 491 246
= 135 436
imp 657 82
imp 332 658
imp 659 82
imp 660 82
all 661
imp 662 82
imp 496 663
imp 664 82
imp 656 665
imp 666 82
= 541 436
imp 668 82
all 669
imp 670 82
= 395 479
imp 672 82
all 673
imp 674 82
= 560 479
imp 676 82
imp 559 677
imp 678 82
imp 679 82
all 680
imp 681 82
imp 555 682
imp 683 82
imp 551 684
imp 685 82
imp 686 668
imp 675 687
spec 603 297 604
spec 688 5 689
mp 671 690 451
mp 667 691 451
+ 100 333
+ 17 541
= 693 694
imp 695 82
all 696
imp 697 82
imp 698 82
all 699
imp 700 82
+ 100 456
= 455 702
imp 703 82
all 704
imp 705 82
imp 706 82
all 707
imp 708 82
* 17 436
* 710 5
+ 405 711
* 710 1
+ 408 713
= 712 714
imp 715 82
all 716
imp 717 82
imp 718 82
all 719
imp 720 82
imp 709 721
all 722
+ 115 480
+ 100 482
= 724 725
imp 726 82
all 727
imp 728 82
imp 729 82
all 730
imp 731 82
* 17 479
* 733 5
+ 404 734
* 733 1
+ 408 736
= 735 737
imp 738 82
all 739
imp 740 82
imp 741 82
all 742
imp 743 82
imp 732 744
all 745
all 746
spec 421 17 451
spec 747 5 748
spec 723 1 749
spec 418 100 750
imp 550 491
* 297 115
+ 753 1
= 754 507
imp 755 82
imp 559 756
imp 757 82
imp 758 82
all 759
imp 760 82
imp 555 761
imp 762 82
imp 752 763
imp 764 82
imp 550 245
* 297 100
+ 767 1
= 768 479
imp 769 82
imp 559 770
imp 771 82
imp 772 82
all 773
imp 774 82
imp 555 775
imp 776 82
imp 766 777
imp 778 82
+ 17 395
= 394 780
imp 781 82
all 782
imp 783 82
imp 784 82
all 785
imp 786 82
imp 639 787
imp 779 788
imp 765 789
imp 578 550
+ 609 1
v n9
= 792 793
imp 794 82
imp 587 795
imp 796 82
imp 797 82
all 798
imp 799 82
imp 583 800
imp 801 82
imp 791 802
imp 803 82
imp 578 246
* 436 17
+ 806 1
= 807 507
imp 808 82
imp 587 809
imp 810 82
imp 811 82
all 812
imp 813 82
imp 583 814
imp 815 82
imp 805 816
imp 817 82
= 588 479
imp 819 82
imp 587 820
imp 821 82
imp 822 82
all 823
imp 824 82
imp 583 825
imp 826 82
imp 579 827
imp 828 82
+ 100 454
+ 17 456
= 830 831
imp 832 82
all 833
imp 834 82
imp 835 82
all 836
imp 837 82
imp 829 838
imp 818 839
imp 804 840
all 841
= 436 0
imp 843 245
= 196 479
imp 845 82
all 846
imp 847 82
= 7 507
imp 849 82
all 850
imp 851 82
* 479 100
+ 853 1
v n10
= 854 855
imp 856 82
imp 852 857
imp 858 82
imp 859 82
all 860
imp 861 82
imp 848 862
imp 863 82
imp 844 864
imp 865 82
imp 843 246
* 479 17
+ 868 1
= 869 793
imp 870 82
imp 852 871
imp 872 82
imp 873 82
all 874
imp 875 82
imp 848 876
imp 877 82
imp 867 878
imp 879 82
imp 843 170
+ 480 1
= 882 507
imp 883 82
imp 852 884
imp 885 82
imp 886 82
all 887
imp 888 82
imp 848 889
imp 890 82
imp 881 891
imp 892 82
imp 893 701
imp 880 894
imp 866 895
all 896
all 897
spec 898 17 451
spec 842 5 899
spec 790 1 900
mp 540 901 451
mp 667 902 451
mp 503 903 451
mp 701 751 904
subst 655 136 297 692 905
subst 620 371 115 645 906
subst 527 256 436 608 907
mp 518 451 908
intro 909
gen 910
mp 505 506 911
intro 912
dne 913
mp 490 451 914
intro 915
gen 916
mp 477 478 917
intro 918
dne 919
mp 464 451 920
intro 921
gen 922
mp 435 453 923
intro 924
dne 925
intro 926
intro 927
intro 928
intro 929
gen 930
gen 931
gen 932
gen 933
intro 934
* 100 297
* 100 436
* 937 5
+ 936 938
* 100 115
* 937 1
+ 940 941
= 939 942
imp 943 82
all 944
imp 945 82
imp 946 82
all 947
imp 948 82
* 115 436
* 115 479
* 951 5
+ 950 952
* 115 297
* 951 1
+ 954 955
= 953 956
imp 957 82
all 958
imp 959 82
imp 960 82
all 961
imp 962 82
* 937 17
+ 936 964
= 965 942
imp 966 82
all 967
imp 968 82
spec 961 5 451
spec 967 1 451
= 965 1
* 17 394
+ 297 806
* 100 974
= 975 1
* 17 396
+ 115 454
* 100 978
= 979 1
* 1 405
+ 981 408
+ 940 938
= 1 983
= 983 1
+ 408 981
+ 940 1
+ 1 940
= 987 988
spec 15 408 451
spec 989 981 990
= 983 987
= 938 1
* 1 297
* 17 994
* 5 436
* 100 996
= 997 1
* 1 17
* 999 297
* 5 100
* 1001 1
* 5 371
= 1002 1003
spec 79 1 451
spec 78 17 1005
spec 1004 297 1006
* 63 297
* 136 436
* 1 436
= 1009 1010
* 1 100
= 371 1012
spec 59 17 451
spec 1013 1 1014
refl 1008
law 1016
subst 1011 63 999 1015 1017
= 1 1009
* 136 1
* 100 52
= 1020 1021
* 333 1
* 115 52
= 1023 1024
all 1025
spec 79 17 451
spec 1026 1 1027
spec 1022 297 1028
subst 1019 1008 995 1029 1017
subst 998 1008 1000 1018 1030
subst 998 1000 981 1007 1031
* 17 395
* 100 454
= 1034 371
= 456 1010
spec 59 297 451
spec 1036 1 1037
refl 1033
law 1039
subst 1035 395 994 1038 1040
* 100 456
= 941 1042
spec 1026 297 1027
spec 1043 1 1044
subst 993 1033 995 1041 1045
subst 993 995 981 1032 1046
refl 410
law 1048
subst 992 409 981 1047 1049
subst 985 986 982 991 1050
subst 984 410 982 1051 1049
+ 994 100
* 17 1053
+ 996 115
* 100 1055
= 1056 1
+ 995 408
+ 997 940
= 1059 988
refl 1058
law 1061
subst 1060 995 981 1032 1062
+ 996 1
* 100 1064
+ 997 371
= 1065 1066
* 115 8
+ 333 541
= 1068 1069
all 1070
spec 67 17 451
spec 1071 994 1072
spec 1067 100 1073
subst 1057 1058 982 1063 1074
= 979 371
= 978 1
+ 100 994
+ 1 115
= 116 1079
spec 15 100 451
spec 1080 994 1081
= 978 116
refl 396
law 1084
subst 1083 395 994 1038 1085
subst 1077 1078 1053 1082 1086
refl 977
law 1088
subst 1076 396 1053 1087 1089
subst 980 1054 982 1075 1090
subst 980 982 410 1052 1091
= 975 371
refl 973
law 1094
subst 1093 394 396 451 1095
subst 976 977 410 1092 1096
* 5 405
+ 1098 404
= 1 975
* 5 297
+ 1101 115
* 17 1102
+ 710 297
* 100 1104
= 1105 1
* 17 1101
+ 1107 404
* 100 710
+ 1109 936
+ 1 936
= 1110 1111
= 1109 1
* 5 17
* 1114 297
* 408 1
* 17 371
= 1116 1117
all 1022
spec 79 5 451
spec 1119 17 1120
spec 1118 297 1121
* 62 297
* 256 436
= 1124 1010
spec 1013 5 1014
refl 1123
law 1127
subst 1125 62 1114 1126 1128
= 1 1124
* 256 1
* 100 63
= 1131 1132
spec 1026 5 1027
spec 1133 297 1134
subst 1130 1123 1107 1135 1128
subst 1113 1123 1115 1129 1136
subst 1113 1115 1098 1122 1137
refl 1108
law 1139
subst 1112 1107 1098 1138 1140
+ 710 1
* 100 1142
+ 1109 371
= 1143 1144
spec 1071 1101 1072
spec 1145 115 1146
subst 1106 1108 1099 1141 1147
= 974 1
+ 115 1101
+ 297 1
+ 1 297
= 1151 1152
spec 15 115 451
spec 1153 1101 1154
= 974 1151
spec 1036 5 1037
refl 394
law 1158
subst 1156 393 1101 1157 1159
subst 1149 1150 1102 1155 1160
subst 1093 394 1102 1161 1095
subst 976 1103 1099 1148 1162
subst 1100 973 1099 1163 1095
+ 404 1098
+ 936 1
= 1166 1111
spec 15 404 451
spec 1167 1098 1168
= 965 1166
= 964 1
* 17 393
* 100 806
= 1173 371
refl 1172
law 1175
subst 1174 393 1101 1157 1176
spec 1043 5 1044
subst 1171 1172 1107 1177 1178
subst 1171 1107 1098 1138 1179
refl 407
law 1181
subst 1170 406 1098 1180 1182
subst 972 1165 1099 1169 1183
subst 972 1099 973 1164 1184
subst 972 973 410 1097 1185
mp 411 971 1186
intro 1187
mp 969 970 1188
intro 1189
mp 963 451 1190
intro 1191
gen 1192
mp 399 451 1193
intro 1194
dne 1195
mp 949 451 1196
intro 1197
gen 1198
mp 402 451 1199
intro 1200
dne 1201
intro 1202
gen 1203
gen 1204
gen 1205
gen 1206
mp 422 935 1207
intro 1208
= 136 17
imp 491 82
= 134 1
= 134 541
= 334 100
imp 1214 82
imp 332 1215
imp 1216 82
imp 1217 82
all 1218
imp 1219 82
imp 496 1220
imp 1221 82
imp 492 1222
imp 1223 82
= 135 100
imp 1225 82
imp 332 1226
imp 1227 82
imp 1228 82
all 1229
imp 1230 82
imp 496 1231
imp 1232 82
imp 656 1233
imp 1234 82
= 768 115
imp 1236 82
imp 559 1237
imp 1238 82
imp 1239 82
all 1240
imp 1241 82
imp 555 1242
imp 1243 82
imp 766 1244
imp 1245 82
= 560 115
imp 1247 82
imp 559 1248
imp 1249 82
imp 1250 82
all 1251
imp 1252 82
imp 555 1253
imp 1254 82
imp 551 1255
imp 1256 82
imp 1257 340
imp 1246 1258
= 807 297
imp 1260 82
imp 587 1261
imp 1262 82
imp 1263 82
all 1264
imp 1265 82
imp 583 1266
imp 1267 82
imp 805 1268
imp 1269 82
= 588 297
imp 1271 82
imp 587 1272
imp 1273 82
imp 1274 82
all 1275
imp 1276 82
imp 583 1277
imp 1278 82
imp 579 1279
imp 1280 82
imp 1281 92
imp 1270 1282
all 1283
= 257 436
imp 1285 82
imp 255 1286
imp 1287 82
imp 1288 82
all 1289
imp 1290 82
imp 251 1291
imp 1292 82
imp 247 1293
imp 1294 82
= 353 436
imp 1296 82
imp 255 1297
imp 1298 82
imp 1299 82
all 1300
imp 1301 82
imp 251 1302
imp 1303 82
imp 352 1304
imp 1305 82
imp 1306 92
imp 1295 1307
all 1308
all 1309
spec 369 17 451
spec 1310 100 1311
spec 1284 5 1312
spec 1259 1 1313
mp 1235 1314 451
+ 371 0
= 1316 17
imp 1317 82
imp 496 1318
imp 1319 82
imp 550 246
* 297 17
+ 1322 1
= 1323 115
imp 1324 82
imp 559 1325
imp 1326 82
imp 1327 82
all 1328
imp 1329 82
imp 555 1330
imp 1331 82
imp 1321 1332
imp 1333 82
imp 1217 1334
imp 1250 1270
all 1336
imp 426 1295
all 1338
all 1339
spec 272 17 451
spec 1340 100 1341
spec 1337 1 1342
spec 1335 0 1343
= 0 100
imp 1345 82
= 2 115
imp 1347 82
all 1348
imp 1349 82
= 0 1
imp 1351 82
imp 1352 200
imp 90 1353
spec 189 0 451
spec 1354 100 1355
spec 90 100 451
mp 1350 1356 1357
refl 0
law 1359
subst 170 0 100 451 1360
mp 491 451 1361
intro 1362
mp 1346 1358 1363
mp 496 451 1364
+ 333 0
= 1366 1
= 1 333
* 1 115
= 541 1369
spec 59 100 451
spec 1370 1 1371
refl 371
law 1373
subst 1368 371 1012 1372 1374
+ 1012 0
add0 1012
law 1377
+ 1 0
= 1366 1379
refl 1316
law 1381
subst 1380 371 1012 1372 1382
subst 1367 1376 1012 1378 1383
subst 1367 1012 371 1375 1384
subst 1367 371 17 451 1385
mp 1317 1365 1386
intro 1387
mp 1320 1344 1388
mp 1224 1315 1389
refl 136
law 1391
subst 1213 5 1 1390 1392
subst 1212 371 17 451 1393
mp 1210 451 1394
intro 1395
* 0 5
* 0 17
= 1398 1
= 1397 1
= 1397 57
= 1 115
refl 100
law 1403
subst 1402 100 0 451 1404
refl 48
law 1406
subst 1401 0 100 1405 1407
subst 1400 371 17 451 1408
= 1 1397
spec 49 1 451
subst 1410 48 0 1411 1407
spec 49 5 451
subst 1399 0 48 1412 1413
subst 1399 48 17 1409 1414
= 134 999
subst 1416 100 0 451 1392
subst 1212 1397 17 1415 1417
mp 1210 451 1418
intro 1419
mp 1211 1396 1420
intro 1421
dne 1422
mp 1210 451 1423
intro 1424
gen 1425
mp 374 451 1426
intro 1427
dne 1428
intro 1429
intro 1430
gen 1431
gen 1432
gen 1433
mp 392 1209 1434
intro 1435
imp 245 82
mp 265 451 451
intro 1438
intro 1439
mp 267 451 1440
intro 1441
dne 1442
= 0 17
imp 1444 82
= 2 100
imp 1446 82
all 1447
imp 1448 82
spec 1354 17 1355
spec 90 17 451
mp 1449 1450 1451
subst 170 0 17 451 1360
mp 245 451 1453
intro 1454
mp 1445 1452 1455
mp 251 1443 1456
= 135 297
imp 1458 82
imp 332 1459
imp 1460 82
imp 1461 82
all 1462
imp 1463 82
imp 496 1464
imp 1465 82
imp 656 1466
mp 1465 451 451
intro 1468
intro 1469
mp 1467 451 1470
intro 1471
dne 1472
mp 496 1473 1364
= 100 17
imp 1475 166
= 148 297
imp 1477 82
all 1478
imp 1479 82
+ 323 5
= 1481 297
imp 1482 82
imp 1480 1483
imp 1484 82
= 318 436
imp 1486 82
all 1487
imp 1488 82
+ 753 17
= 1490 436
imp 1491 82
imp 1489 1492
imp 1493 82
= 768 436
imp 1495 82
imp 559 1496
imp 1497 82
= 115 100
imp 1499 341
imp 1500 82
imp 1498 1501
imp 1494 1502
= 296 479
imp 1504 82
all 1505
imp 1506 82
+ 609 100
= 1508 479
imp 1509 82
imp 1507 1510
imp 1511 82
= 297 5
= 100 1
imp 1514 82
imp 1513 1515
imp 1516 82
imp 822 1517
imp 1512 1518
all 1519
= 318 507
imp 1521 82
all 1522
imp 1523 82
* 479 436
+ 1525 17
= 1526 507
imp 1527 82
imp 1524 1528
imp 1529 82
= 436 5
imp 1531 341
imp 1532 82
imp 886 1533
imp 1530 1534
all 1535
all 1536
= 318 793
imp 1538 82
all 1539
imp 1540 82
* 507 100
+ 1542 17
= 1543 793
imp 1544 82
imp 1541 1545
imp 1546 82
= 7 793
imp 1548 82
all 1549
imp 1550 82
+ 508 1
= 1552 793
imp 1553 82
imp 1551 1554
imp 1555 82
imp 1556 343
imp 1547 1557
all 1558
all 1559
all 1560
= 324 855
imp 1562 82
imp 322 1563
imp 1564 82
= 334 855
imp 1566 82
imp 332 1567
imp 1568 82
imp 1569 343
imp 1565 1570
all 1571
all 1572
all 1573
all 1574
spec 350 297 451
spec 1575 115 1576
spec 1561 100 1577
spec 1537 5 1578
spec 1520 17 1579
spec 1503 1 1580
mp 1485 1581 451
mp 1461 1582 451
mp 1475 451 451
intro 1584
intro 1585
mp 1476 1583 1586
intro 1587
dne 1588
intro 1589
mp 1458 451 451
intro 1591
intro 1592
mp 1460 451 1593
intro 1594
dne 1595
mp 1458 1590 1596
intro 1597
mp 332 451 451
intro 1599
intro 1600
mp 1460 451 1601
intro 1602
dne 1603
mp 332 1598 1604
intro 1605
mp 1461 1606 451
mp 1475 451 1607
intro 1608
gen 1609
mp 1463 1474 1610
intro 1611
dne 1612
intro 1613
mp 258 451 451
intro 1615
intro 1616
mp 260 451 1617
intro 1618
dne 1619
mp 258 1614 1620
intro 1621
mp 255 451 451
intro 1623
intro 1624
mp 260 451 1625
intro 1626
dne 1627
mp 255 1622 1628
intro 1629
mp 261 1630 451
mp 37 451 1631
intro 1632
gen 1633
mp 263 1457 1634
intro 1635
dne 1636
mp 92 451 1637
intro 1638
= 1 5
mp 352 451 451
intro 1641
intro 1642
mp 363 451 1643
intro 1644
dne 1645
mp 245 1646 451
refl 1
law 1648
subst 1640 1 0 1647 1649
mp 247 451 451
intro 1651
intro 1652
mp 267 451 1653
intro 1654
dne 1655
mp 245 1656 451
subst 340 0 1 1650 1657
mp 92 451 1658
intro 1659
mp 1437 1639 1660
intro 1661
dne 1662
intro 1663
intro 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 370 1436 1669
intro 1670
= 297 172
imp 1672 82
all 1673
spec 201 115 451
= 196 208
imp 1676 82
all 1677
imp 1678 82
= 196 295
imp 1680 82
all 1681
imp 1682 82
= 296 5
imp 1684 82
all 1685
imp 1686 82
imp 1687 200
imp 1683 1688
imp 96 200
imp 278 1690
all 1691
spec 113 195 451
spec 1692 147 1693
spec 1689 115 1694
imp 90 206
spec 154 0 451
spec 1696 17 1697
mp 1449 1698 1451
mp 1679 1695 1699
mp 322 451 451
intro 1701
intro 1702
mp 327 451 1703
intro 1704
dne 1705
mp 322 1700 1706
mp 555 1675 1707
= 115 17
imp 339 82
imp 1709 1710
imp 1711 82
= 296 6
imp 1713 82
all 1714
imp 1715 82
* 172 115
+ 1717 100
= 1718 436
imp 1719 82
imp 1716 1720
imp 1721 82
* 172 17
+ 1723 5
= 1724 436
imp 1725 82
imp 152 1726
imp 1727 82
= 101 297
imp 1729 82
all 1730
imp 1731 82
= 1151 100
imp 1733 82
all 1734
imp 1735 82
+ 436 1
= 1737 5
imp 1738 82
all 1739
imp 1740 82
= 8 436
imp 1742 82
all 1743
imp 1744 82
= 297 1
imp 1745 1746
imp 1741 1747
spec 193 115 451
spec 1748 17 1749
= 318 147
imp 1751 82
all 1752
imp 1753 82
* 6 100
+ 1755 17
= 1756 479
+ 51 115
= 1758 479
= 8 115
imp 1760 82
all 1761
imp 1762 82
imp 1759 1763
imp 1757 1764
imp 1754 1765
= 296 208
imp 1767 82
all 1768
imp 1769 82
* 147 5
+ 1771 100
= 1772 507
* 147 1
+ 1774 297
= 1775 507
imp 1776 183
imp 1773 1777
imp 1770 1778
all 1779
+ 298 1
= 1781 295
imp 1782 82
all 1783
imp 1784 82
* 208 5
+ 1786 115
= 1787 793
+ 213 17
= 1789 793
imp 1790 183
imp 1788 1791
imp 1785 1792
all 1793
all 1794
= 304 855
= 307 855
imp 1797 183
imp 1796 1798
imp 302 1799
all 1800
all 1801
all 1802
v n11
= 304 1804
= 307 1804
imp 1806 183
imp 1805 1807
imp 302 1808
all 1809
all 1810
all 1811
all 1812
spec 316 436 451
spec 1813 1 1814
spec 1803 5 1815
spec 1795 100 1816
spec 1780 17 1817
spec 1766 115 1818
mp 152 1819 451
mp 1725 1820 451
mp 1719 1821 451
mp 1736 1750 1822
= 1781 147
imp 1824 82
all 1825
imp 1826 82
* 6 297
+ 1828 115
= 1829 479
+ 51 17
= 1831 479
imp 1832 1745
imp 1830 1833
imp 1827 1834
s 436
+ 1836 1
= 1837 208
imp 1838 82
all 1839
imp 1840 82
+ 1771 297
= 1842 507
+ 1774 100
= 1844 507
imp 1845 183
imp 1843 1846
imp 1841 1847
all 1848
s 479
+ 1850 1
= 1851 295
imp 1852 82
all 1853
imp 1854 82
+ 1786 436
= 1856 793
imp 1857 1791
imp 1855 1858
all 1859
all 1860
spec 1803 100 1815
spec 1861 5 1862
spec 1849 115 1863
spec 1835 17 1864
mp 1716 1865 451
mp 1719 1866 451
mp 1725 1867 451
mp 1732 1823 1868
mp 1709 451 1869
+ 1717 5
= 1718 1871
= 1079 42
imp 1873 1709
= 1152 13
imp 1875 1513
all 1876
spec 46 100 451
spec 1877 5 1878
spec 1874 1717 1879
= 1829 1
= 479 1
= 1756 1831
= 1 297
refl 115
law 1885
subst 1884 115 17 1869 1886
refl 1724
law 1888
subst 1883 17 115 1887 1889
= 1 1756
subst 1891 1724 436 451 1889
subst 1882 1724 1871 1890 1892
subst 1881 436 1871 1893 451
mp 1872 1880 1894
mp 339 1870 1895
intro 1896
intro 1897
mp 1725 451 451
intro 1899
intro 1900
mp 1727 451 1901
intro 1902
dne 1903
mp 1725 1898 1904
intro 1905
mp 152 451 451
intro 1907
intro 1908
mp 1727 451 1909
intro 1910
dne 1911
mp 152 1906 1912
intro 1913
= 318 5
imp 1915 82
all 1916
imp 1917 82
+ 1012 17
= 1919 479
imp 1920 82
imp 1918 1921
imp 1922 82
subst 1923 297 172 451 451
mp 1728 1914 1924
intro 1925
mp 1719 451 451
intro 1927
intro 1928
mp 1721 451 1929
intro 1930
dne 1931
mp 1719 1926 1932
intro 1933
mp 1716 451 451
intro 1935
intro 1936
mp 1721 451 1937
intro 1938
dne 1939
mp 1716 1934 1940
intro 1941
= 1781 5
imp 1943 82
all 1944
imp 1945 82
+ 994 115
= 1947 479
imp 1948 82
imp 1946 1949
imp 1950 82
subst 1951 297 172 451 451
mp 1722 1942 1952
mp 1712 451 1953
intro 1954
gen 1955
mp 1674 1708 1956
intro 1957
dne 1958
intro 1959
intro 1960
gen 1961
gen 1962
gen 1963
gen 1964
gen 1965
gen 1966
mp 351 1671 1967
intro 1968
* 298 17
+ 1970 115
s 1971
+ 1972 1
= 1973 1971
imp 1974 82
all 1975
imp 1976 82
spec 160 304 451
* 298 5
+ 1979 100
+ 1980 1
= 1981 1971
imp 1982 82
all 1983
imp 1984 82
= 1973 1980
imp 1986 82
all 1987
imp 1988 82
* 1836 100
+ 1990 297
s 1991
+ 1992 1
* 1836 17
+ 1994 115
= 1993 1995
imp 1996 82
all 1997
imp 1998 82
+ 1995 1
= 2000 5
imp 2001 82
all 2002
imp 2003 82
= 1993 5
imp 2005 82
all 2006
imp 2007 82
imp 2004 2008
imp 1999 2009
* 1850 115
+ 2011 436
s 2012
+ 2013 1
= 2014 17
imp 2015 82
all 2016
imp 2017 82
= 2014 5
imp 2019 82
all 2020
imp 2021 82
imp 96 2022
imp 2018 2023
all 2024
s 304
spec 113 2026 451
spec 2025 307 2027
spec 2010 304 2028
+ 1970 298
+ 2030 1
= 2031 1980
imp 2032 82
all 2033
imp 2034 82
= 1973 2030
imp 2036 82
all 2037
imp 2038 82
+ 1990 1836
= 1993 2040
imp 2041 82
all 2042
imp 2043 82
+ 2040 1
= 2045 5
imp 2046 82
all 2047
imp 2048 82
imp 2049 2008
imp 2044 2050
+ 303 295
spec 2025 2052 2027
spec 2051 307 2053
+ 1970 295
+ 2055 1
= 2056 2030
imp 2057 82
all 2058
imp 2059 82
= 1973 2055
imp 2061 82
all 2062
imp 2063 82
+ 1990 298
= 1993 2065
imp 2066 82
all 2067
imp 2068 82
+ 2065 1
= 2070 5
imp 2071 82
all 2072
imp 2073 82
imp 2074 2008
imp 2069 2075
+ 303 208
spec 2025 2077 2027
spec 2076 2052 2078
= 2026 2077
= 1972 1
imp 2081 2008
spec 98 2026 451
spec 2082 2077 2083
= 1 2055
addS 303 100
law 2086
refl 2077
law 2088
subst 2085 2077 2026 2087 2089
mp 2080 2084 2090
mp 2064 2079 2091
+ 1970 1
= 2093 1970
imp 2094 82
all 2095
imp 2096 82
+ 1990 1
= 2098 1990
imp 2099 82
all 2100
imp 2101 82
+ 1990 5
= 2070 2103
imp 2104 82
all 2105
imp 2106 82
imp 1946 2107
imp 2102 2108
+ 2011 1
= 2110 2011
imp 2111 82
all 2112
imp 2113 82
+ 2011 17
+ 2115 1
+ 2011 5
= 2116 2117
imp 2118 82
all 2119
imp 2120 82
imp 96 2121
imp 2114 2122
all 2123
s 507
* 2125 297
+ 2126 1
= 2127 100
imp 2128 82
all 2129
imp 2130 82
+ 2126 17
+ 2132 1
= 2133 123
imp 2134 82
all 2135
imp 2136 82
imp 96 2137
imp 2131 2138
all 2139
all 2140
spec 132 303 451
spec 2141 303 2142
spec 2124 208 2143
spec 2109 295 2144
spec 85 303 451
mp 2097 2145 2146
mp 302 2147 451
mp 2060 2092 2148
mp 2039 2054 2149
+ 1979 1
= 2151 1980
imp 2152 82
all 2153
imp 2154 82
= 2031 1979
imp 2156 82
all 2157
imp 2158 82
= 2045 1994
imp 2160 82
all 2161
imp 2162 82
+ 1994 1
= 2164 5
imp 2165 82
all 2166
imp 2167 82
imp 2168 2049
imp 2163 2169
+ 2011 1850
+ 2171 1
= 2172 17
imp 2173 82
all 2174
imp 2175 82
= 2172 5
imp 2177 82
all 2178
imp 2179 82
imp 96 2180
imp 2176 2181
all 2182
spec 113 2052 451
spec 2183 306 2184
spec 2170 307 2185
* 298 147
+ 2187 1
= 2188 1979
imp 2189 82
all 2190
imp 2191 82
= 2031 2187
imp 2193 82
all 2194
imp 2195 82
* 1836 208
= 2045 2197
imp 2198 82
all 2199
imp 2200 82
+ 2197 1
= 2202 5
imp 2203 82
all 2204
imp 2205 82
imp 2206 2049
imp 2201 2207
* 295 6
spec 2183 2209 2184
spec 2208 306 2210
= 2052 2209
= 2030 1
imp 2213 2049
spec 98 2052 451
spec 2214 2209 2215
= 1 2187
mulS 295 5
law 2218
refl 2209
law 2220
subst 2217 2209 2052 2219 2221
mp 2212 2216 2222
mp 2196 2211 2223
= 1781 298
imp 2225 82
all 2226
imp 2227 82
= 1837 1836
imp 2229 82
all 2230
imp 2231 82
* 1836 5
= 2202 2233
imp 2234 82
all 2235
imp 2236 82
imp 1918 2237
imp 2232 2238
= 1851 1850
imp 2240 82
all 2241
imp 2242 82
* 1850 17
+ 2244 1
* 1850 5
= 2245 2246
imp 2247 82
all 2248
imp 2249 82
imp 96 2250
imp 2243 2251
all 2252
+ 2125 1
= 2254 100
imp 2255 82
all 2256
imp 2257 82
* 2125 17
+ 2259 1
= 2260 136
imp 2261 82
all 2262
imp 2263 82
imp 96 2264
imp 2258 2265
all 2266
all 2267
spec 145 295 451
spec 2268 295 2269
spec 2253 6 2270
spec 2239 1 2271
spec 85 295 451
mp 2228 2272 2273
mp 165 2274 451
mp 2192 2224 2275
mp 2159 2186 2276
= 307 307
spec 2153 17 451
refl 307
law 2280
mp 2278 2279 2281
intro 2282
mp 2155 2277 2283
mp 2035 2150 2284
mp 1989 2029 2285
= 307 304
= 1980 1
imp 2288 2004
spec 98 307 451
spec 2289 304 2290
= 1 1971
refl 304
law 2293
subst 2292 304 297 451 2294
subst 2288 297 304 2295 451
mp 2287 2291 2296
mp 1985 2286 2297
mp 1977 1978 2298
intro 2299
imp 183 82
spec 293 1 451
spec 292 5 2302
mp 2301 2303 451
mp 165 2300 2304
intro 2305
dne 2306
intro 2307
intro 2308
intro 2309
gen 2310
gen 2311
gen 2312
gen 2313
gen 2314
gen 2315
mp 317 1969 2316
intro 2317
imp 1640 82
spec 189 1 451
spec 188 5 2320
imp 109 82
= 8 100
imp 2323 82
all 2324
imp 2325 82
imp 2322 2326
spec 185 5 451
spec 2327 1 2328
mp 179 2329 451
mp 183 2321 2330
imp 340 109
spec 98 5 451
spec 2332 1 2333
subst 1640 1 5 451 1649
mp 92 2334 2335
mp 96 451 2336
intro 2337
mp 2319 2331 2338
intro 2339
gen 2340
gen 2341
mp 294 2318 2342
intro 2343
= 231 115
imp 2345 82
imp 230 2346
imp 2347 82
imp 2348 82
all 2349
imp 2350 82
imp 2351 82
all 2352
imp 2353 82
imp 200 2354
spec 243 5 451
spec 2355 1 2356
spec 1354 1 1355
spec 90 1 451
mp 90 2358 2359
subst 170 0 1 451 1360
mp 170 451 2361
intro 2362
mp 1352 2360 2363
mp 200 2357 2364
imp 364 82
all 2366
imp 2367 82
imp 505 82
spec 504 5 451
= 529 297
imp 2371 82
imp 332 2372
imp 2373 82
imp 2374 82
all 2375
imp 2376 82
imp 496 2377
imp 2378 82
imp 528 2379
imp 2380 82
imp 261 2381
= 1323 436
imp 2383 82
imp 559 2384
imp 2385 82
imp 2386 82
all 2387
imp 2388 82
imp 555 2389
imp 2390 82
imp 1321 2391
imp 2392 82
imp 338 2393
all 2394
= 257 479
imp 2396 82
imp 255 2397
imp 2398 82
imp 2399 82
all 2400
imp 2401 82
imp 251 2402
imp 2403 82
imp 247 2404
imp 2405 82
imp 440 2406
all 2407
all 2408
spec 272 100 451
spec 2409 17 2410
spec 2395 5 2411
spec 2382 1 2412
mp 235 2413 451
mp 268 2370 2414
intro 2415
mp 2369 451 2416
intro 2417
gen 2418
mp 237 451 2419
intro 2420
dne 2421
mp 2368 451 2422
intro 2423
gen 2424
mp 240 2365 2425
intro 2426
dne 2427
mp 285 451 2428
intro 2429
= 0 0
imp 170 2431
* 5 0
+ 2433 1
= 2434 17
imp 2435 82
imp 291 2436
imp 2437 82
imp 2438 82
all 2439
imp 2440 82
imp 200 2441
imp 2442 82
imp 2432 2443
imp 2444 82
spec 283 0 451
intro 1360
mp 2432 451 2447
imp 200 1352
spec 168 0 451
spec 2449 1 2450
mp 200 2451 451
subst 1640 1 0 451 1649
mp 1351 2452 2453
intro 2454
dne 2455
intro 2456
mp 2442 2448 2457
intro 2458
mp 2445 2446 2459
intro 2460
mp 285 451 2461
intro 2462
mp 171 2430 2463
intro 2464
dne 2465
gen 2466
gen 2467
mp 287 2344 2468
intro 2469
spec 2449 17 2450
= 196 147
imp 2472 82
all 2473
imp 2474 82
imp 165 200
imp 2475 2476
spec 1692 172 1693
spec 2477 17 2478
spec 1696 1 1697
mp 90 2480 2359
mp 206 2479 2481
mp 230 451 451
intro 2483
intro 2484
mp 234 451 2485
intro 2486
dne 2487
mp 230 2482 2488
mp 251 2471 2489
= 1 100
refl 17
law 2492
subst 2491 17 0 451 2493
mp 1444 2490 2494
intro 2495
dne 2496
intro 2497
mp 247 451 2498
spec 262 1 451
mp 235 2500 451
intro 2501
intro 2502
mp 265 2499 2503
intro 2504
intro 2505
gen 2506
gen 2507
gen 2508
gen 2509
mp 273 2470 2510
intro 2511
spec 201 1 451
mp 200 2513 451
imp 360 82
all 2515
imp 2516 82
imp 429 82
all 2518
imp 2519 82
= 1 17
refl 5
law 2522
subst 2521 5 172 451 2523
= 7 147
imp 2525 82
all 2526
imp 2527 82
+ 1774 5
= 2529 115
imp 2530 82
all 2531
imp 2532 82
imp 2533 82
imp 2528 2534
imp 2535 82
imp 2536 82
all 2537
spec 225 1 451
spec 224 17 2539
= 7 295
imp 2541 82
all 2542
imp 2543 82
+ 1786 1
= 2545 297
imp 2546 82
imp 2544 2547
imp 2548 82
imp 2549 82
all 2550
imp 2551 82
imp 2552 82
all 2553
imp 2554 82
= 7 298
imp 2556 82
all 2557
imp 2558 82
+ 303 1
= 2560 436
imp 2561 82
imp 2559 2562
imp 2563 82
imp 2564 82
all 2565
imp 2566 82
imp 2567 82
all 2568
imp 2569 82
spec 2568 1 451
= 148 208
imp 2572 82
all 2573
imp 2574 82
imp 2575 2531
imp 2576 82
spec 2550 5 451
mp 2575 451 451
mp 2530 2579 451
intro 2580
mp 2577 2578 2581
intro 2582
mp 2552 2571 2583
intro 2584
mp 2570 451 2585
intro 2586
gen 2587
mp 2532 451 2588
intro 2589
dne 2590
intro 2591
mp 2533 451 451
intro 2593
intro 2594
mp 2535 451 2595
intro 2596
dne 2597
mp 2533 2592 2598
intro 2599
mp 2528 451 451
intro 2601
intro 2602
mp 2535 451 2603
intro 2604
dne 2605
mp 2528 2600 2606
intro 2607
mp 2536 2608 451
mp 2555 451 2609
intro 2610
gen 2611
mp 2538 2540 2612
intro 2613
dne 2614
subst 2520 172 5 2524 2615
mp 2517 451 2616
intro 2617
gen 2618
mp 175 2514 2619
intro 2620
dne 2621
intro 2622
gen 2623
gen 2624
mp 244 2512 2625
intro 2626
= 214 147
imp 2628 82
all 2629
imp 2630 82
imp 2631 82
imp 212 2632
imp 2633 82
imp 2634 82
all 2635
imp 2636 82
imp 224 2637
all 2638
= 2529 0
imp 2640 82
all 2641
imp 2642 82
imp 2643 82
imp 2528 2644
imp 2645 82
imp 2646 82
all 2647
imp 2648 82
ind 224
+ 51 0
= 2651 0
imp 2652 82
all 2653
imp 2654 82
imp 2655 82
imp 206 2656
imp 2657 82
spec 2647 0 451
spec 206 1 451
mp 206 451 2660
* 172 0
+ 2662 0
= 2663 0
spec 2653 0 451
* 6 0
+ 2666 0
= 2667 1
mul0 172
law 2669
add0 2662
law 2671
subst 2668 2662 0 2670 2672
mp 2664 2665 2673
intro 2674
mp 2655 2661 2675
intro 2676
mp 2658 2659 2677
intro 2678
mp 2649 2650 2679
+ 306 5
= 2681 208
imp 2682 82
all 2683
imp 2684 82
imp 2685 82
imp 2544 2686
imp 2687 82
imp 2688 82
all 2689
imp 2690 82
mp 218 451 451
intro 2692
intro 2693
mp 220 451 2694
intro 2695
dne 2696
* 298 1
+ 2698 5
= 2699 295
imp 2700 82
all 2701
imp 2702 82
imp 2703 82
imp 2559 2704
imp 2705 82
imp 2706 82
all 2707
imp 2708 82
= 6 208
imp 2710 82
s 147
+ 2712 1
= 2713 295
imp 2714 82
all 2715
imp 2716 82
+ 306 147
= 2718 208
imp 2719 82
all 2720
imp 2721 82
imp 2722 82
imp 2717 2723
imp 2724 82
spec 2707 6 451
= 148 295
imp 2727 82
all 2728
imp 2729 82
= 147 1
imp 2731 82
s 208
+ 2733 1
= 2734 5
imp 2735 82
all 2736
imp 2737 82
imp 2732 2738
imp 1918 2739
spec 189 6 451
spec 2740 208 2741
mp 2730 2742 451
mp 2711 2743 451
mp 2717 451 2744
+ 213 6
= 2746 147
spec 2720 1 451
+ 303 147
= 2749 1
s 214
+ 303 17
s 2752
= 2753 172
refl 2751
law 2755
subst 2754 214 17 451 2756
addS 213 5
law 2758
subst 2750 2751 147 2757 2759
mp 2747 2748 2760
intro 2761
mp 2722 2745 2762
intro 2763
mp 2725 2726 2764
intro 2765
mp 2709 451 2766
intro 2767
+ 306 0
= 2769 208
imp 2770 82
all 2771
imp 2772 82
imp 2773 82
imp 1683 2774
imp 2775 82
spec 2707 0 451
spec 206 100 451
mp 1683 451 2778
* 208 172
+ 2780 0
= 2781 147
spec 2771 172 451
+ 2209 0
= 2784 1
+ 213 208
= 2052 1
+ 57 1
+ 57 147
= 2788 2789
= 1 295
= 1 147
refl 6
law 2793
subst 2792 6 208 451 2794
refl 208
law 2796
subst 2791 208 6 2795 2797
+ 51 6
refl 2799
law 2800
subst 2790 6 208 2798 2801
subst 2787 2746 147 2760 2802
mulS 208 1
law 2804
add0 2780
law 2806
subst 2785 2780 2786 2805 2807
subst 2785 2786 147 2803 2808
mp 2782 2783 2809
intro 2810
mp 2773 2779 2811
intro 2812
mp 2776 2777 2813
intro 2814
mp 2709 451 2815
intro 2816
mp 2711 2768 2817
intro 2818
dne 2819
mp 2709 451 2820
intro 2821
gen 2822
mp 217 2697 2823
intro 2824
dne 2825
intro 2826
mp 212 451 451
intro 2828
intro 2829
mp 220 451 2830
intro 2831
dne 2832
mp 212 2827 2833
mp 2691 451 2834
intro 2835
gen 2836
mp 223 451 2837
intro 2838
dne 2839
intro 2840
gen 2841
mp 2639 2680 2842
gen 2843
mp 226 2627 2844
intro 2845
gen 2481
mp 207 2846 2847
intro 2848
spec 177 1 451
mp 171 2850 2455
intro 2851
gen 2852
mp 202 2849 2853
intro 2854
= 148 17
imp 2856 82
all 2857
imp 2858 82
spec 160 5 451
= 318 17
imp 2861 82
all 2862
imp 2863 82
imp 96 1918
imp 2864 2865
= 296 17
imp 2867 82
all 2868
imp 2869 82
imp 96 1687
imp 2870 2871
all 2872
spec 113 6 451
spec 2873 1 2874
spec 2866 5 2875
imp 341 1918
imp 109 2877
spec 189 5 451
spec 2878 1 2879
mp 96 2880 451
mp 166 2881 451
mp 165 2876 2882
mp 183 2883 451
mp 2859 2860 2884
intro 2885
dne 2886
intro 2887
intro 2888
gen 2889
gen 2890
mp 194 2855 2891
intro 2892
mp 171 2850 451
= 296 100
imp 2895 82
all 2896
imp 2897 82
spec 2896 1 451
+ 295 5
= 2900 1
= 1 121
refl 123
law 2903
subst 2902 123 17 451 2904
subst 2491 17 123 2905 2493
= 2900 116
+ 1 100
+ 195 2908
+ 100 172
+ 115 6
= 1 2911
= 2911 1
+ 100 196
+ 195 5
+ 115 2915
= 2916 1
+ 195 101
+ 115 5
+ 195 2919
= 2920 196
spec 1080 1 1081
refl 2918
law 2923
subst 2921 101 2908 2922 2924
+ 115 196
+ 195 116
= 2926 2927
+ 297 8
+ 5 1151
= 2929 2930
all 2931
spec 34 100 451
spec 2932 195 2933
spec 2928 1 2934
subst 2917 2918 2909 2925 2935
= 2911 116
= 6 1
+ 1 195
spec 15 1 451
spec 14 195 2940
+ 5 195
= 1 2942
= 2942 1
s 1379
+ 5 0
s 2946
= 2947 172
add0 1
law 2949
refl 2945
law 2951
subst 2948 1379 1 2950 2952
addS 1 0
law 2954
subst 2944 2945 172 2953 2955
refl 2939
law 2957
subst 2943 2939 172 2956 2958
subst 2938 2939 196 2941 2959
refl 2910
law 2961
subst 2937 172 196 2960 2962
subst 2913 2914 2909 2936 2963
subst 2912 2910 2909 2964 2962
+ 195 100
+ 2966 1
+ 195 115
+ 2968 5
= 2969 1
+ 2968 1
= 2971 2927
+ 2915 1
+ 195 8
= 2973 2974
all 2975
spec 23 195 451
spec 2976 100 2977
spec 2972 1 2978
subst 2970 2918 2909 2925 2979
= 2900 13
= 295 1
+ 100 195
spec 1080 195 1081
+ 115 195
= 1 2985
= 2985 1
+ 100 0
s 2988
+ 115 0
s 2990
= 2991 172
add0 100
law 2993
refl 2989
law 2995
subst 2992 2988 100 2994 2996
addS 100 0
law 2998
subst 2987 2989 208 2997 2999
refl 2983
law 3001
subst 2986 2983 208 3000 3002
subst 2982 2983 2966 2984 3003
refl 318
law 3005
subst 2981 208 2966 3004 3006
subst 2901 2967 2909 2980 3007
subst 2901 2909 2910 2965 3008
subst 2907 172 5 2524 3009
subst 2901 123 17 2906 3010
mp 2861 2899 3011
intro 3012
mp 2898 451 3013
intro 3014
gen 3015
mp 175 2894 3016
intro 3017
dne 3018
mp 2864 451 3019
intro 3020
= 100 101
= 1 2988
+ 17 0
add0 17
law 3025
refl 3024
law 3027
subst 3023 3024 17 3026 3028
subst 3022 0 1 2453 3029
subst 1514 25 5 451 3030
mp 37 451 3031
intro 3032
dne 3033
mp 2864 451 3034
intro 3035
mp 171 3021 3036
intro 3037
dne 3038
mp 2864 451 3039
intro 3040
gen 3041
mp 95 451 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
mp 190 2893 3049
intro 3050
imp 165 82
= 8 147
imp 3053 82
all 3054
imp 3055 82
imp 3052 3056
all 3057
imp 185 3058
all 3059
imp 90 82
= 8 0
imp 3062 82
all 3063
imp 3064 82
imp 3061 3065
all 3066
ind 185
mp 90 451 2359
intro 3069
dne 3070
intro 3071
gen 3072
mp 3067 3068 3073
= 25 208
imp 3075 82
all 3076
imp 3077 82
= 8 295
imp 3079 82
all 3080
imp 3081 82
spec 154 1 451
spec 153 17 3083
= 116 5
imp 3085 82
all 3086
imp 3087 82
imp 3088 82
imp 3089 1763
spec 3090 1 451
imp 3088 1716
spec 154 17 451
spec 3092 1 3093
mp 109 3094 451
subst 1687 172 5 2524 3095
mp 2864 451 3096
intro 3097
mp 2322 3091 3098
mp 2326 3084 3099
subst 3082 172 5 2524 3100
mp 3078 451 3101
intro 3102
gen 3103
mp 175 2894 3104
intro 3105
dne 3106
mp 3056 451 3107
intro 3108
= 8 208
imp 3110 82
all 3111
imp 3112 82
spec 90 6 451
subst 3113 0 1 2453 3114
mp 3056 451 3115
intro 3116
mp 171 3109 3117
intro 3118
dne 3119
intro 3120
gen 3121
intro 3122
gen 3123
mp 3060 3074 3124
mp 186 3051 3125
intro 3126
= 172 0
imp 3128 82
= 6 172
imp 3130 82
all 3131
imp 3132 82
imp 3129 3133
imp 177 3134
all 3135
imp 2431 82
= 0 172
imp 3138 82
all 3139
imp 3140 82
imp 3137 3141
ind 177
mp 2431 451 1360
intro 3144
dne 3145
intro 3146
mp 3142 3143 3147
= 172 172
spec 3131 1 451
refl 172
law 3151
mp 3149 3150 3152
intro 3153
intro 3154
intro 3155
gen 3156
mp 3136 3148 3157
mp 178 3127 3158
intro 3159
mp 165 2876 451
spec 98 1 451
spec 97 5 3162
subst 2521 5 1 451 2523
mp 1640 3163 3164
mp 183 3161 3165
mp 2859 2860 3166
intro 3167
intro 3168
gen 3169
gen 3170
mp 169 3160 3171
intro 3172
nz 1
law 3174
+ 5 172
= 3176 2946
+ 1 6
= 3178 1379
= 6 0
imp 3179 3180
+ 1 147
= 3182 13
= 147 5
imp 3183 3184
all 3185
spec 46 172 451
spec 3186 0 3187
spec 3181 5 3188
+ 17 6
= 3190 1
+ 147 5
= 3192 1
= 1 3024
add0 5
law 3195
refl 2946
law 3197
subst 3194 2946 5 3196 3198
subst 3193 5 2946 3199 451
+ 195 13
= 1 3192
+ 195 17
+ 3203 5
= 3204 1
+ 195 18
= 3206 196
= 25 42
spec 15 5 451
spec 3208 1 3209
refl 2974
law 3211
subst 3207 8 13 3210 3212
+ 3203 1
+ 195 25
= 3214 3215
spec 2976 5 2977
spec 3216 1 3217
subst 3205 2974 3201 3213 3218
= 3192 13
spec 3208 195 3209
+ 17 195
= 1 3222
= 3222 1
s 3024
= 3225 172
refl 2947
law 3227
subst 3226 2946 5 3196 3228
addS 5 0
law 3230
subst 3224 2947 6 3229 3231
refl 2942
law 3233
subst 3223 2942 6 3232 3234
subst 2731 2942 2915 3221 3235
refl 7
law 3237
subst 3220 6 2915 3236 3238
subst 3193 2973 3201 3219 3239
subst 3202 7 3201 3240 3238
+ 5 196
+ 17 2915
= 3243 1
+ 17 196
= 3245 3215
+ 100 8
+ 5 101
= 3247 3248
all 3249
spec 34 5 451
spec 3250 195 3251
spec 3246 1 3252
subst 3244 2974 3201 3213 3253
= 3190 25
refl 3176
law 3256
subst 3255 172 196 2960 3257
subst 3191 3242 3201 3254 3258
subst 3191 3201 7 3241 3259
subst 3191 7 2946 3200 3260
mp 3177 3189 3261
mp 3128 3175 3262
mp 82 451 3263
intro 3264
gen 3265
mp 158 451 3266
intro 3267
dne 3268
intro 3269
gen 3270
mp 161 3173 3271
intro 3272
spec 1752 1 451
+ 208 5
= 3275 172
= 1 123
refl 25
law 3278
subst 3277 25 5 451 3279
subst 2521 5 25 3280 2523
= 3275 1
+ 195 42
s 25
s 123
= 1 3285
= 3285 1
+ 42 195
+ 5 100
+ 3289 195
= 3290 1
+ 1 3203
= 3242 2974
spec 34 1 451
spec 33 195 3294
spec 3293 17 3295
+ 1 3222
+ 5 2983
= 3298 8
= 101 2908
spec 15 17 451
spec 3300 195 3301
refl 3297
law 3303
subst 3299 3222 3203 3302 3304
+ 3289 1
= 3306 3248
spec 23 1 451
spec 22 17 3308
spec 3307 195 3309
subst 3291 3297 3292 3305 3310
subst 3291 3292 3283 3296 3311
s 42
= 1 3290
+ 42 0
s 3315
+ 3289 0
s 3317
= 3318 172
add0 42
law 3320
refl 3316
law 3322
subst 3319 3315 42 3321 3323
addS 42 0
law 3325
subst 3291 3316 3313 3324 3326
refl 3288
law 3328
subst 3314 3288 3313 3327 3329
= 3285 172
spec 3300 1 3301
refl 3284
law 3333
subst 3331 25 42 3332 3334
subst 3287 3313 3288 3330 3335
subst 3287 3288 3283 3312 3336
subst 3286 3284 3283 3337 3334
+ 2966 5
= 3339 1
+ 195 123
= 3341 196
refl 3215
law 3343
subst 3342 25 42 3332 3344
= 2967 2918
spec 2976 17 2977
spec 3346 1 3347
subst 3340 3215 3283 3345 3348
= 3275 13
= 208 1
= 1 2983
= 2983 1
= 2989 172
refl 3225
law 3355
subst 3354 3024 17 3026 3356
addS 17 0
law 3358
subst 3353 3225 147 3357 3359
refl 3222
law 3361
subst 3352 3222 147 3360 3362
subst 3351 3222 3203 3302 3363
refl 148
law 3365
subst 3350 147 3203 3364 3366
subst 3282 3214 3283 3349 3367
subst 3282 3283 3284 3338 3368
subst 3276 25 5 3281 3369
mp 149 3274 3370
intro 3371
mp 1754 451 3372
intro 3373
gen 3374
mp 95 451 3375
intro 3376
dne 3377
intro 3378
gen 3379
gen 3380
mp 155 3273 3381
intro 3382
= 768 134
imp 3384 82
all 3385
imp 3386 82
* 436 115
+ 3388 1
= 3389 767
imp 3390 82
all 3391
imp 3392 82
+ 1001 541
+ 767 3394
= 3395 134
spec 3391 3394 451
+ 404 57
+ 3388 3398
= 3399 1012
+ 297 5
+ 436 17
= 1 3402
refl 3401
law 3404
subst 3403 3401 115 451 3405
subst 1884 115 3401 3406 1886
* 3402 5
+ 404 3408
+ 3388 3409
* 3402 1
= 3410 3411
= 1 2919
refl 101
law 3414
subst 3413 101 17 451 3415
subst 2491 17 101 3416 2493
= 3410 1
+ 1001 936
+ 994 3419
+ 57 3420
* 3401 101
* 3402 2919
= 1 3423
= 3423 1
+ 5 297
* 3426 2908
+ 17 436
+ 5 115
* 3428 3429
= 3430 1
+ 57 1001
+ 994 936
+ 3432 3433
+ 1114 404
+ 996 950
+ 3435 3436
= 3437 1
+ 1001 3433
+ 57 3439
+ 404 3436
+ 1114 3441
+ 1114 1
= 3442 3443
+ 404 1064
+ 404 1
+ 996 3446
= 3445 3447
+ 936 8
+ 5 1166
= 3449 3450
all 3451
spec 34 1001 451
spec 3452 994 3453
spec 3448 936 3454
refl 3440
law 3456
subst 3444 3439 3420 3455 3457
+ 3435 1
+ 1114 3446
= 3459 3460
+ 408 5
+ 3462 1
+ 408 8
= 3463 3464
all 3465
spec 23 57 451
spec 3466 1001 3467
spec 3461 3433 3468
subst 3438 3440 3421 3458 3469
* 5 2908
* 297 2908
+ 3471 3472
* 17 3429
* 436 3429
+ 3474 3475
= 3476 1
+ 3432 3472
+ 3435 3475
= 3479 3459
= 3475 1
+ 395 767
+ 454 3388
= 3483 1
+ 994 767
+ 996 3388
= 3486 1064
spec 1036 100 1037
refl 3485
law 3489
subst 3487 767 936 3488 3490
+ 1 3388
= 3483 3492
refl 3482
law 3494
subst 3493 395 994 1038 3495
subst 3484 3485 3433 3491 3496
* 436 8
+ 454 456
= 3498 3499
* 479 8
+ 480 482
= 3501 3502
all 3503
spec 67 297 451
spec 3504 1 3505
spec 3500 100 3506
subst 3481 3482 3433 3497 3507
refl 3478
law 3509
subst 3480 3472 3433 3508 3510
+ 1 3475
= 3476 3512
= 3474 1
+ 52 1001
+ 62 404
+ 1 404
= 3516 3517
= 63 999
spec 59 5 451
spec 3519 1 3520
refl 3515
law 3522
subst 3518 52 57 3521 3523
* 100 8
+ 136 371
= 3525 3526
all 3527
spec 67 5 451
spec 3528 1 3529
spec 65 100 3530
subst 3514 3515 3432 3524 3531
refl 3473
law 3533
subst 3513 3471 3432 3532 3534
subst 3477 3478 3434 3511 3535
* 3428 1
+ 63 456
= 3537 3538
* 123 1
+ 371 52
= 3540 3541
all 3542
spec 73 5 451
spec 3543 297 3544
spec 3539 2908 3545
subst 3431 3473 3434 3536 3546
subst 3431 3434 3421 3470 3547
* 3426 101
* 3428 2919
= 3550 3537
refl 3549
law 3552
subst 3551 101 2908 2922 3553
* 1 2919
= 3423 3555
+ 1 436
= 1737 3557
spec 15 297 451
spec 3558 5 3559
refl 3422
law 3561
subst 3556 3401 3426 3560 3562
subst 3425 3549 3427 3554 3563
subst 3425 3427 3421 3548 3564
subst 3424 3422 3421 3565 3562
+ 994 1001
+ 57 3567
+ 936 3568
+ 996 404
+ 1114 3570
+ 950 3571
= 3572 1
+ 936 3567
+ 57 3574
+ 950 3570
+ 1114 3576
= 3577 3443
= 3576 1
+ 936 1001
+ 994 3580
+ 950 404
+ 996 3582
= 3583 1064
+ 950 1
+ 1 950
= 3585 3586
spec 15 936 451
spec 3587 1001 3588
refl 3581
law 3590
subst 3584 3580 3419 3589 3591
+ 950 1064
+ 996 3585
= 3593 3594
* 297 479
+ 3596 8
+ 3596 1
+ 5 3598
= 3597 3599
all 3600
spec 34 936 451
spec 3601 994 3602
spec 3595 1001 3603
subst 3579 3581 3420 3592 3604
refl 3575
law 3606
subst 3578 3574 3420 3605 3607
+ 950 3443
+ 1114 3585
= 3609 3610
spec 3601 57 3602
spec 3611 3567 3612
subst 3573 3575 3421 3608 3613
* 3401 1
+ 1001 3615
+ 936 3616
+ 950 3409
= 3618 3585
= 3409 1
+ 57 994
+ 1001 3621
+ 1114 996
+ 404 3623
= 3624 1
+ 1001 994
+ 57 3626
+ 404 996
+ 1114 3628
= 3629 3443
= 3446 3517
spec 15 1001 451
spec 3631 994 3632
refl 3627
law 3634
subst 3630 3626 3567 3633 3635
+ 404 3443
= 3637 3460
spec 3452 57 3453
spec 3638 994 3639
subst 3625 3627 3568 3636 3640
= 3409 3446
= 3408 1
* 3426 1
* 3428 5
= 3645 1
+ 52 395
+ 62 454
= 3648 1
+ 57 395
+ 1114 454
= 3651 3443
refl 3650
law 3653
subst 3652 395 994 1038 3654
+ 1 454
= 3648 3656
refl 3647
law 3658
subst 3657 52 57 3521 3659
subst 3649 3650 3621 3655 3660
spec 3539 1 3545
subst 3646 3647 3621 3661 3662
= 3408 57
refl 3615
law 3665
subst 3664 3401 3426 3560 3666
subst 3643 3644 3621 3663 3667
refl 3616
law 3669
subst 3642 3615 3621 3668 3670
subst 3620 3622 3568 3641 3671
refl 3617
law 3673
subst 3619 3616 3568 3672 3674
+ 1 3409
= 3410 3676
+ 767 3616
refl 3678
law 3679
subst 3677 767 936 3488 3680
subst 3418 3617 3569 3675 3681
subst 3418 3569 3421 3614 3682
subst 3418 3421 3422 3566 3683
subst 3412 101 17 3417 3684
subst 3400 3401 115 3407 3685
mp 3396 3397 3686
intro 3687
mp 3393 451 3688
intro 3689
gen 3690
mp 104 451 3691
intro 3692
dne 3693
mp 3387 451 3694
intro 3695
gen 3696
mp 119 451 3697
intro 3698
dne 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
gen 3705
mp 146 3383 3706
intro 3707
+ 297 100
+ 3709 1
= 3710 121
imp 3711 82
all 3712
imp 3713 82
+ 436 115
+ 3715 1
= 3716 3709
imp 3717 82
all 3718
imp 3719 82
+ 3709 8
= 3721 121
spec 3718 8 451
+ 3715 18
= 3724 2908
+ 3402 1
= 3724 3726
= 3724 1
+ 100 297
+ 5 3729
+ 1 3730
+ 3401 101
+ 3402 2919
= 1 3733
= 3733 1
+ 3426 2908
+ 3428 3429
= 3737 1
+ 1 3729
+ 5 3739
spec 3250 1 3251
spec 32 3729 3741
+ 297 2908
+ 5 3743
+ 436 3429
+ 17 3745
= 3746 25
= 3745 1
+ 1 3709
+ 5 3715
= 3750 8
spec 3558 100 3559
refl 3749
law 3753
subst 3751 3709 3729 3752 3754
+ 436 8
+ 5 1737
= 3756 3757
+ 479 8
+ 479 1
+ 5 3760
= 3759 3761
all 3762
spec 34 297 451
spec 3763 1 3764
spec 3758 100 3765
subst 3748 3749 3739 3755 3766
refl 3744
law 3768
subst 3747 3743 3739 3767 3769
+ 3428 1
+ 17 1737
= 3771 3772
+ 123 1
= 3774 3247
all 3775
spec 23 5 451
spec 3776 297 3777
spec 3773 2908 3778
subst 3738 3744 3740 3770 3779
subst 3738 3740 3731 3742 3780
+ 3426 101
+ 3428 2919
= 3783 3771
refl 3782
law 3785
subst 3784 101 2908 2922 3786
+ 1 2919
= 3733 3788
refl 3732
law 3790
subst 3789 3401 3426 3560 3791
subst 3735 3782 3736 3787 3792
subst 3735 3736 3731 3781 3793
subst 3734 3732 3731 3794 3791
+ 3729 13
+ 115 436
+ 5 17
+ 3797 3798
= 3799 1
+ 1 3426
+ 100 3801
+ 5 3428
+ 115 3803
= 3804 1
+ 100 3426
+ 1 3806
+ 115 3428
+ 5 3808
= 3809 8
+ 115 25
+ 17 116
= 3811 3812
spec 2932 5 2933
spec 3813 297 3814
refl 3807
law 3816
subst 3810 3806 3730 3815 3817
+ 115 8
+ 5 116
= 3819 3820
spec 2932 1 2933
spec 3821 3426 3822
subst 3805 3807 3731 3818 3823
+ 297 13
+ 100 3825
+ 436 3798
+ 115 3827
= 3828 116
= 3827 1
+ 1 3401
+ 5 3402
= 3832 8
refl 3831
law 3834
subst 3833 3401 3426 3560 3835
spec 3758 5 3765
subst 3830 3831 3801 3836 3837
refl 3826
law 3839
subst 3829 3825 3801 3838 3840
+ 3797 1
+ 115 1737
= 3842 3843
+ 3401 1
= 3845 2929
all 3846
spec 23 100 451
spec 3847 297 3848
spec 3844 13 3849
subst 3800 3826 3802 3841 3850
subst 3800 3802 3731 3824 3851
+ 3729 8
+ 3797 18
= 3854 3842
refl 3853
law 3856
subst 3855 8 13 3210 3857
+ 1 18
= 3724 3859
refl 3721
law 3861
subst 3860 3709 3729 3752 3862
subst 3728 3853 3796 3858 3863
subst 3728 3796 3731 3852 3864
subst 3728 3731 3732 3795 3865
subst 3727 101 17 3417 3866
subst 3725 3401 115 3407 3867
mp 3722 3723 3868
intro 3869
mp 3720 451 3870
intro 3871
gen 3872
mp 104 451 3873
intro 3874
dne 3875
mp 3714 451 3876
intro 3877
gen 3878
mp 119 451 3879
intro 3880
dne 3881
intro 3882
intro 3883
gen 3884
gen 3885
gen 3886
gen 3887
mp 133 3708 3888
intro 3889
= 116 17
imp 3891 82
all 3892
imp 3893 82
= 3819 17
spec 1734 8 451
+ 297 18
= 3897 1
= 3897 13
+ 297 17
= 1 3900
refl 2919
law 3902
subst 3901 2919 100 451 3903
subst 1402 100 2919 3904 1404
+ 1 3429
+ 2919 1
+ 3900 5
= 1 3908
= 3908 1
+ 3429 1
+ 17 297
+ 3912 5
= 3913 1
+ 5 1079
spec 32 115 3741
+ 17 3401
= 3917 25
spec 1153 1 1154
refl 3820
law 3920
subst 3918 116 1079 3919 3921
+ 3912 1
+ 17 1151
= 3923 3924
spec 3776 115 3777
spec 3925 1 3926
subst 3914 3820 3915 3922 3927
subst 3914 3915 3906 3916 3928
= 3908 13
spec 1153 5 1154
refl 3907
law 3932
subst 3930 2919 3429 3931 3933
subst 3910 3911 3906 3929 3934
subst 3909 3907 3906 3935 3933
+ 115 13
+ 297 3798
= 3938 1
+ 5 3900
= 3940 8
refl 3788
law 3942
subst 3941 2919 3429 3931 3943
all 3758
spec 34 115 451
spec 3945 1 3946
spec 2931 5 3947
subst 3939 3788 3906 3944 3948
= 3897 1151
refl 3819
law 3951
subst 3950 8 13 3210 3952
subst 3898 3937 3906 3949 3953
subst 3898 3906 3907 3936 3954
subst 3899 2919 100 3905 3955
subst 3898 101 17 3417 3956
mp 3895 3896 3957
intro 3958
mp 1736 451 3959
intro 3960
gen 3961
mp 104 451 3962
intro 3963
dne 3964
mp 3894 451 3965
intro 3966
gen 3967
mp 104 451 3968
intro 3969
dne 3970
intro 3971
intro 3972
gen 3973
gen 3974
gen 3975
mp 114 3890 3976
intro 3977
= 2946 1
spec 94 0 451
= 3024 1
subst 3981 5 1 451 3196
mp 3979 3980 3982
intro 3983
intro 3984
gen 3985
gen 3986
mp 99 3978 3987
intro 3988
spec 88 1 451
spec 3 1 451
mp 3 3990 3991
intro 3992
gen 3993
mp 91 3989 3994
intro 3995
= 1379 1
spec 83 0 451
mp 3997 3998 2950
intro 3999
gen 4000
mp 86 3996 4001
intro 4002
* 62 172
* 5 172
* 17 4005
= 4004 4006
imp 77 4007
all 4008
* 52 0
* 1 0
* 5 4011
= 4010 4012
ind 77
* 62 0
= 4015 1
* 17 0
= 4017 63
= 1 2433
mul0 1
law 4020
refl 4011
law 4022
subst 4019 4011 0 4021 4023
refl 2433
law 4025
subst 4018 0 4011 4024 4026
= 1 4017
mul0 5
law 4029
subst 4028 2433 0 4030 4026
subst 1351 2433 4012 4027 4031
mul0 52
law 4033
subst 4016 0 4012 4032 4034
mp 4013 4014 4035
* 256 6
= 4037 1
+ 75 62
* 256 5
+ 4040 256
= 4041 1
+ 76 62
* 100 62
+ 4044 256
= 4045 1
+ 52 5
* 17 4047
+ 62 17
* 100 4049
= 4050 371
* 17 6
= 1 4052
mulS 5 1
law 4054
refl 4005
law 4056
subst 4053 4005 4047 4055 4057
refl 4048
law 4059
subst 4051 4047 4005 4058 4060
= 1 4050
* 100 231
+ 4044 371
= 4063 4064
spec 1071 52 1072
spec 4065 5 4066
subst 4062 4048 4043 4067 4060
subst 4046 4048 4006 4061 4068
+ 1 256
= 4041 4070
refl 4039
law 4072
subst 4071 75 76 451 4073
subst 4042 4043 4006 4069 4074
mulS 62 1
law 4076
subst 4038 4039 4006 4075 4077
intro 4078
gen 4079
mp 4009 4036 4080
gen 4081
gen 4082
mp 80 4003 4083
intro 4084
+ 100 17
* 4086 5
= 4087 1
* 1 18
* 5 4086
= 4090 1
+ 999 57
+ 1001 1114
= 4093 1
+ 63 57
+ 136 1114
= 4096 353
spec 59 1 451
spec 58 5 4098
refl 4095
law 4100
subst 4097 57 52 4099 4101
+ 1 1114
= 4093 4103
spec 58 17 4098
refl 4092
law 4106
subst 4104 999 63 4105 4107
subst 4094 4095 70 4102 4108
* 5 101
+ 1001 52
= 4110 4111
spec 67 1 451
spec 66 17 4113
spec 4112 5 4114
subst 4091 4092 70 4109 4115
* 4086 1
* 1 4086
= 4117 4118
spec 59 18 451
spec 4119 1 4120
subst 4088 4089 70 4116 4121
gen 4122
gen 4123
gen 4124
mp 74 4085 4125
intro 4126
* 17 3176
* 17 172
+ 62 4129
= 4128 4130
imp 65 4131
all 4132
* 5 1379
+ 52 2433
= 4134 4135
ind 65
* 17 2946
= 4138 1
= 62 1
+ 52 0
+ 62 0
= 4142 231
refl 4141
law 4144
subst 4143 0 2433 4031 4145
= 1 4142
add0 52
law 4148
subst 4147 4141 52 4149 4145
subst 4140 4141 4135 4146 4150
= 4138 63
refl 4134
law 4153
subst 4152 1379 1 2950 4154
subst 4139 52 4135 4151 4155
mp 4136 4137 4156
* 100 3190
= 4158 1
* 17 9
s 18
* 100 4161
= 4162 1
+ 61 17
* 100 18
+ 4165 100
= 4166 1
+ 64 17
+ 256 136
+ 4169 100
= 4170 1
+ 63 17
+ 62 4172
+ 136 100
+ 256 4174
= 4175 257
* 100 6
= 1 4177
mulS 17 1
law 4179
refl 4129
law 4181
subst 4178 4129 4172 4180 4182
refl 4173
law 4184
subst 4176 4172 4129 4183 4185
+ 4169 1
+ 256 353
= 4187 4188
+ 1481 1
+ 323 8
= 4190 4191
all 4192
spec 23 62 451
spec 4193 63 4194
spec 4189 17 4195
subst 4171 4173 4130 4186 4196
= 4166 2908
refl 4164
law 4199
subst 4198 61 64 451 4200
subst 4167 4168 4130 4197 4201
mulS 17 8
law 4203
subst 4163 4164 4130 4202 4204
= 4158 371
addS 5 1
law 4207
refl 4128
law 4209
subst 4206 3176 9 4208 4210
subst 4159 4160 4130 4205 4211
intro 4212
gen 4213
mp 4133 4157 4214
gen 4215
gen 4216
mp 68 4127 4217
intro 4218
* 172 5
= 4005 4220
imp 58 4221
all 4222
= 4011 48
ind 58
= 2433 1
subst 4226 0 48 1412 4021
mp 4224 4225 4227
= 4052 1
= 4049 1
+ 57 5
* 6 17
= 1 4232
spec 55 1 451
spec 54 5 4234
refl 4220
law 4236
subst 4233 4220 4231 4235 4237
= 4049 42
refl 4047
law 4240
subst 4239 52 57 451 4241
subst 4230 4231 4220 4238 4242
subst 4229 4047 4220 4243 4055
intro 4244
gen 4245
mp 4223 4228 4246
gen 4247
mp 60 4219 4248
intro 4249
* 6 172
+ 4005 172
= 4251 4252
imp 54 4253
all 4254
+ 4011 0
= 2662 4256
ind 54
= 2666 1
+ 2433 0
= 1 4260
add0 4011
law 4262
refl 4256
law 4264
subst 4261 4256 4011 4263 4265
subst 1351 4011 4256 4266 4024
subst 4259 0 4256 4267 2670
mp 4257 4258 4268
* 147 6
= 4270 1
+ 1771 147
= 4272 1
+ 53 6
+ 62 5
+ 4275 147
= 4276 1
+ 53 5
s 4278
+ 4275 17
s 4280
= 4281 1
+ 4047 1
s 4283
+ 4049 5
s 4285
= 4286 1
+ 4047 172
+ 4049 6
= 4289 3178
refl 4288
law 4291
subst 4290 4047 4005 4058 4292
= 1 4289
addS 4047 1
law 4295
subst 4294 4288 4284 4296 4292
subst 4287 4288 4252 4293 4297
= 4281 172
+ 4275 1
+ 231 5
= 4300 4301
+ 256 5
+ 4303 1
+ 257 5
= 4304 4305
all 4306
spec 29 52 451
spec 4307 1 4308
spec 4302 5 4309
refl 4279
law 4311
subst 4299 4278 4283 4310 4312
subst 4282 4284 4252 4298 4313
addS 53 5
law 4315
subst 4277 4279 4252 4314 4316
= 4272 3182
subst 4318 51 53 451 2801
subst 4273 4274 4252 4317 4319
mulS 6 1
law 4321
subst 4271 2799 4252 4320 4322
intro 4323
gen 4324
mp 4255 4269 4325
gen 4326
mp 56 4250 4327
intro 4328
* 0 172
= 4330 0
imp 49 4331
all 4332
* 0 0
= 4334 0
ind 49
mul0 0
law 4337
mp 4335 4336 4338
* 0 6
= 4340 1
+ 48 0
+ 1397 0
= 4343 1
add0 48
law 4345
subst 4344 48 0 451 4346
mulS 0 1
law 4348
subst 4341 4342 0 4347 4349
intro 4350
gen 4351
mp 4333 4339 4352
mp 50 4329 4353
intro 4354
= 101 25
imp 4356 1475
= 116 8
= 115 5
imp 4358 4359
all 4360
spec 40 17 451
spec 4361 5 4362
spec 4357 1 4363
= 123 1
= 3289 1
spec 14 5 2940
subst 4366 13 8 4367 451
subst 4365 42 8 4368 3332
mp 36 4364 4369
intro 4370
gen 4371
gen 4372
gen 4373
mp 47 4355 4374
intro 4375
+ 17 172
= 4377 3176
imp 4378 37
imp 38 4379
all 4380
= 2946 1379
imp 4382 92
ind 38
subst 3981 1379 1 2950 451
subst 340 2946 1 4385 3199
intro 4386
mp 4383 4384 4387
= 3284 9
inj 25 8
law 4390
+ 100 6
= 4392 1
subst 4393 3176 9 4208 451
= 1 4392
addS 17 1
law 4396
refl 4377
law 4398
subst 4395 4377 3284 4397 4399
subst 3287 4377 9 4394 4400
mp 4389 4391 4401
mp 36 451 4402
intro 4403
intro 4404
gen 4405
mp 4381 4388 4406
gen 4407
gen 4408
mp 41 4376 4409
intro 4410
+ 100 18
= 4412 1
+ 4086 5
= 4414 1
+ 3798 1
+ 17 100
+ 4417 1
+ 17 101
= 4418 4419
spec 3776 17 3777
spec 4420 1 4421
= 4414 13
spec 3300 5 3301
refl 19
law 4425
subst 4423 18 3798 4424 4426
subst 4415 4416 31 4422 4427
= 1 4414
+ 4086 1
+ 100 25
= 4430 4431
= 3907 3819
all 4433
spec 23 17 451
spec 4434 5 4435
spec 4432 1 4436
subst 4429 19 20 4437 4426
subst 4413 19 31 4428 4438
gen 4439
gen 4440
gen 4441
mp 35 4411 4442
intro 4443
+ 17 13
+ 123 17
= 1 4446
spec 4434 1 4435
spec 3775 5 4448
refl 26
law 4450
subst 4447 26 4445 4449 4451
= 4412 101
refl 20
law 4454
subst 4453 8 13 3210 4455
subst 4413 4445 26 4452 4456
subst 4415 20 26 4457 4437
gen 4458
gen 4459
gen 4460
mp 30 4444 4461
intro 4462
+ 18 172
+ 17 3176
= 4464 4465
imp 21 4466
all 4467
+ 8 0
+ 5 1379
= 4469 4470
ind 21
+ 18 0
= 4473 1
= 18 25
= 1 2946
refl 1379
law 4477
subst 4476 1379 1 2950 4478
refl 8
law 4480
subst 4475 1 1379 4479 4481
add0 8
law 4483
subst 4474 8 4470 4482 4484
mp 4471 4472 4485
+ 4086 6
= 4487 1
s 19
s 4414
= 4490 1
s 20
s 4412
= 4493 1
+ 17 9
+ 100 4161
= 4496 101
= 1 3190
subst 4498 3176 9 4208 3257
refl 4495
law 4500
subst 4497 9 3176 4499 4501
= 1 4496
addS 17 8
law 4504
subst 4503 4495 4492 4505 4501
subst 4494 4495 4465 4502 4506
= 4490 172
refl 4489
law 4509
subst 4508 19 20 451 4510
subst 4491 4492 4465 4507 4511
addS 18 1
law 4513
subst 4488 4489 4465 4512 4514
intro 4515
gen 4516
mp 4468 4486 4517
gen 4518
gen 4519
mp 24 4463 4520
intro 4521
+ 172 5
= 3176 4523
imp 14 4524
all 4525
= 1379 2
ind 14
+ 0 5
= 1 4529
refl 2
law 4531
subst 4530 2 1 3991 4532
subst 3979 1 2 4533 2950
mp 4527 4528 4534
= 4161 1
s 13
+ 6 17
= 1 4538
spec 11 1 451
spec 10 5 4540
refl 4523
law 4542
subst 4539 4523 4537 4541 4543
= 4161 172
refl 9
law 4546
subst 4545 8 13 451 4547
subst 4536 4537 4523 4544 4548
subst 3191 9 4523 4549 4208
intro 4550
gen 4551
mp 4526 4535 4552
gen 4553
mp 16 4522 4554
intro 4555
+ 6 172
s 3176
= 4557 4558
imp 10 4559
all 4560
+ 172 0
= 4562 2945
ind 10
+ 6 0
= 4565 1
subst 3130 1 1379 4479 3152
add0 172
law 4568
subst 4566 172 2945 4567 4569
mp 4563 4564 4570
+ 147 6
= 4572 1
s 7
s 3192
= 4575 1
s 9
s 4161
= 4578 172
refl 4577
law 4580
subst 4579 9 3176 4499 4581
= 4575 172
refl 4574
law 4584
subst 4583 7 9 451 4585
subst 4576 4577 4558 4582 4586
addS 6 1
law 4588
subst 4573 4574 4558 4587 4589
intro 4590
gen 4591
mp 4561 4571 4592
gen 4593
mp 12 4556 4594
intro 4595
+ 0 172
= 4597 172
imp 3 4598
all 4599
+ 0 0
= 4601 0
ind 3
add0 0
law 4604
mp 4602 4603 4605
+ 0 6
= 4607 1
s 2
s 4529
= 4610 172
refl 4609
law 4612
subst 4611 2 1 451 4613
addS 0 1
law 4615
subst 4608 4609 172 4614 4616
intro 4617
gen 4618
mp 4600 4606 4619
mp 4 4596 4620"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n3 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n4) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n5) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n4 * n7)) = (n6 + (n4 * n8))) → False)) → False) → False)) → False))))))) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n4) + n7) = n0))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n5) + n7) = n1))))) → ((((n3 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n6) + n7) = n2))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n4 * n7)) = (n6 + (n4 * n8))))))))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))))))))))) :=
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
