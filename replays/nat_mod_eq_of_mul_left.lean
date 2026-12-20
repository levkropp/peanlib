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
  peanis_table% "v n4
v n2
v n5
* 1 2
v n1
* 3 4
+ 0 5
v n3
v n0
* 3 8
+ 7 9
= 6 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
* 2 4
+ 0 19
* 2 8
+ 7 21
= 20 22
imp 23 12
all 24
imp 25 12
imp 26 12
all 27
imp 28 12
imp 18 29
all 30
all 31
all 32
all 33"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 45 1
* 17 35
= 52 53
all 54
all 55
all 56
v n4
* 58 1
v n3
= 59 60
bot
imp 61 62
all 63
imp 64 62
* 58 5
+ 60 66
+ 17 59
= 67 68
imp 69 62
all 70
imp 71 62
imp 72 62
all 73
imp 74 62
v n5
* 76 5
+ 60 77
* 76 1
+ 17 79
= 78 80
imp 81 62
all 82
imp 83 62
imp 84 62
all 85
imp 86 62
imp 75 87
imp 65 88
all 89
all 90
all 91
all 92
* 17 76
* 94 5
+ 58 95
* 94 1
+ 60 97
= 96 98
imp 99 62
all 100
imp 101 62
imp 102 62
all 103
imp 104 62
* 5 58
= 59 106
imp 107 62
all 108
imp 109 62
= 79 94
imp 111 62
all 112
imp 113 62
v n6
* 60 115
* 116 5
+ 76 117
* 116 1
+ 17 119
= 118 120
imp 121 62
all 122
imp 123 62
imp 124 62
all 125
imp 126 62
* 115 5
+ 76 128
* 115 1
+ 17 130
= 129 131
imp 132 62
all 133
imp 134 62
imp 135 62
all 136
imp 137 62
imp 127 138
imp 114 139
= 130 116
imp 141 62
all 142
imp 143 62
v n7
* 58 145
* 146 5
+ 60 147
* 146 1
+ 17 149
= 148 150
imp 151 62
all 152
imp 153 62
imp 154 62
all 155
imp 156 62
* 145 5
+ 60 158
* 145 1
+ 17 160
= 159 161
imp 162 62
all 163
imp 164 62
imp 165 62
all 166
imp 167 62
imp 157 168
imp 144 169
all 170
= 160 60
imp 172 62
all 173
imp 174 62
v n8
* 176 5
+ 60 177
* 176 1
+ 17 179
= 178 180
imp 181 62
all 182
imp 183 62
imp 184 62
all 185
imp 186 62
imp 75 187
imp 175 188
all 189
all 190
* 1 60
hyp
spec 92 60 193
spec 191 192 194
spec 171 17 195
spec 140 5 196
* 60 1
= 198 192
spec 108 1 193
* 1 58
= 59 201
spec 42 60 193
spec 202 1 203
mp 199 200 204
intro 205
mp 110 197 206
mp 105 207 193
intro 208
gen 209
gen 210
gen 211
gen 212
intro 213
+ 58 128
+ 60 130
= 215 216
imp 217 62
all 218
imp 219 62
imp 220 62
all 221
imp 222 62
+ 58 77
+ 60 79
= 224 225
imp 226 62
all 227
imp 228 62
imp 229 62
all 230
+ 76 158
+ 58 160
= 232 233
imp 234 62
all 235
imp 236 62
imp 237 62
all 238
imp 239 62
+ 115 177
+ 76 179
= 241 242
imp 243 62
all 244
imp 245 62
imp 246 62
all 247
imp 248 62
* 60 17
* 145 250
+ 76 251
= 252 233
imp 253 62
all 254
imp 255 62
spec 247 45 193
* 115 45
+ 58 258
* 115 46
+ 60 260
= 259 261
spec 254 46 193
= 252 1
* 115 17
* 265 5
+ 58 266
* 145 60
* 268 17
+ 76 269
= 270 1
+ 76 265
= 272 1
= 215 1
* 265 1
+ 60 275
* 268 5
+ 58 277
= 278 1
* 17 115
* 1 280
+ 281 60
* 60 5
* 145 283
+ 58 284
= 1 285
= 285 1
+ 60 281
+ 58 1
+ 1 58
= 289 290
spec 15 60 193
spec 291 281 292
= 285 289
= 284 1
* 1 17
* 115 296
* 5 60
* 145 298
= 299 1
* 1 265
* 5 268
= 302 35
* 1 145
= 160 304
spec 42 115 193
spec 305 17 306
refl 301
law 308
subst 303 265 280 307 309
* 1 115
* 311 17
* 5 145
* 313 1
* 5 160
= 314 315
spec 56 1 193
spec 55 115 317
spec 316 17 318
* 130 17
* 158 60
= 321 192
spec 305 1 306
refl 320
law 324
subst 322 130 311 323 325
= 1 321
* 158 1
* 145 35
= 328 329
* 177 1
* 176 35
= 331 332
all 333
spec 56 115 193
spec 334 1 335
spec 330 17 336
subst 327 320 297 337 325
subst 300 320 312 326 338
subst 300 312 301 319 339
subst 300 301 281 310 340
= 284 160
spec 42 17 193
spec 199 1 343
refl 260
law 345
subst 342 46 296 344 346
subst 295 297 281 341 347
refl 261
law 349
subst 294 260 281 348 350
subst 287 288 282 293 351
subst 286 261 282 352 350
= 278 289
= 277 1
* 280 1
* 60 145
* 357 5
= 358 1
* 17 311
* 60 313
= 361 1
* 296 115
* 298 1
* 5 198
= 364 365
spec 55 17 317
spec 366 115 367
* 46 115
* 283 145
= 370 304
refl 369
law 372
subst 371 46 296 344 373
= 1 370
* 283 1
* 60 35
= 376 377
* 66 1
* 58 35
= 379 380
all 381
spec 56 17 193
spec 382 1 383
spec 378 115 384
subst 375 369 360 385 373
subst 362 369 363 374 386
subst 362 363 281 368 387
* 17 130
* 60 158
= 390 198
refl 389
law 392
subst 391 130 311 323 393
* 357 1
* 60 160
= 395 396
spec 382 115 383
spec 397 1 398
subst 359 389 360 394 399
subst 359 360 281 388 400
= 277 40
refl 275
law 403
subst 402 265 280 307 404
subst 355 356 281 401 405
refl 276
law 407
subst 354 275 281 406 408
subst 279 288 282 293 409
subst 279 282 261 353 410
+ 58 40
= 215 412
= 1 268
refl 265
law 415
subst 414 265 76 193 416
refl 225
law 418
subst 413 76 265 417 419
subst 274 276 261 411 420
subst 273 225 261 421 193
+ 76 296
= 270 423
refl 267
law 425
subst 424 265 76 193 426
subst 271 224 261 422 427
* 5 280
+ 429 58
= 1 270
+ 58 429
+ 76 1
+ 1 76
= 433 434
spec 15 58 193
spec 435 429 436
= 270 433
= 269 1
* 280 5
* 357 17
= 441 1
* 5 115
* 17 443
* 17 145
* 60 445
= 446 1
* 5 17
* 448 115
* 17 60
* 450 1
* 17 198
= 451 452
all 378
spec 56 5 193
spec 454 17 455
spec 453 115 456
* 45 115
* 250 145
= 459 304
spec 199 5 343
refl 458
law 462
subst 460 45 448 461 463
= 1 459
* 250 1
* 60 46
= 466 467
spec 382 5 383
spec 468 115 469
subst 465 458 444 470 463
subst 447 458 449 464 471
subst 447 449 429 457 472
* 17 128
* 145 17
* 60 475
= 476 198
spec 305 5 306
refl 474
law 479
subst 477 128 443 478 480
spec 397 5 398
subst 442 474 444 481 482
subst 442 444 429 473 483
= 269 296
refl 266
law 486
subst 485 265 280 307 487
subst 439 440 429 484 488
subst 438 266 429 489 426
subst 271 432 430 437 490
subst 431 267 430 491 426
= 252 433
= 251 1
* 115 448
* 145 450
= 496 1
* 5 265
* 17 268
= 499 46
refl 498
law 501
subst 500 265 280 307 502
* 443 17
* 445 1
* 17 160
= 505 506
spec 454 115 455
spec 507 17 508
* 128 17
* 475 60
= 511 192
refl 510
law 513
subst 512 128 443 478 514
= 1 511
* 475 1
* 145 46
= 517 518
spec 334 5 335
spec 519 17 520
subst 516 510 495 521 514
subst 497 510 504 515 522
subst 497 504 498 509 523
subst 497 498 429 503 524
= 251 160
refl 258
law 527
subst 526 45 448 461 528
subst 494 495 429 525 529
refl 259
law 531
subst 493 258 429 530 532
subst 264 432 430 437 533
subst 264 430 267 492 534
subst 264 267 261 428 535
mp 262 263 536
intro 537
mp 256 257 538
intro 539
mp 249 193 540
intro 541
gen 542
mp 228 193 543
intro 544
dne 545
mp 240 193 546
intro 547
gen 548
mp 231 193 549
intro 550
dne 551
mp 223 193 552
intro 553
gen 554
mp 64 193 555
intro 556
dne 557
intro 558
intro 559
gen 560
gen 561
gen 562
gen 563
mp 93 214 564
intro 565
s 1
* 45 567
* 5 567
* 17 569
= 568 570
imp 54 571
all 572
* 35 0
* 1 0
* 5 575
= 574 576
ind 54
* 45 0
= 579 1
= 0 1
* 5 0
* 17 0
= 583 46
= 1 582
mul0 1
law 586
refl 575
law 588
subst 585 575 0 587 589
refl 582
law 591
subst 584 0 575 590 592
= 1 583
mul0 5
law 595
subst 594 582 0 596 592
subst 581 582 576 593 597
mul0 35
law 599
subst 580 0 576 598 600
mp 577 578 601
* 250 6
= 603 1
+ 52 45
* 250 5
+ 606 250
= 607 1
+ 53 45
* 60 45
+ 610 250
= 611 1
+ 35 5
* 17 613
+ 45 17
* 60 615
= 616 198
* 17 6
= 1 618
mulS 5 1
law 620
refl 569
law 622
subst 619 569 613 621 623
refl 614
law 625
subst 617 613 569 624 626
= 1 616
+ 45 1
* 60 629
+ 610 198
= 630 631
* 58 8
+ 66 59
= 633 634
all 635
spec 50 17 193
spec 636 35 637
spec 632 5 638
subst 628 614 609 639 626
subst 612 614 570 627 640
+ 1 250
= 607 642
refl 605
law 644
subst 643 52 53 193 645
subst 608 609 570 641 646
mulS 45 1
law 648
subst 604 605 570 647 649
intro 650
gen 651
mp 573 602 652
gen 653
gen 654
mp 57 566 655
intro 656
+ 5 567
* 17 658
* 17 567
+ 45 660
= 659 661
imp 48 662
all 663
+ 1 0
* 5 665
+ 35 582
= 666 667
ind 48
+ 5 0
* 17 670
= 671 1
= 45 1
+ 35 0
+ 45 0
= 675 629
refl 674
law 677
subst 676 0 582 597 678
= 1 675
add0 35
law 681
subst 680 674 35 682 678
subst 673 674 667 679 683
= 671 46
add0 1
law 686
refl 666
law 688
subst 685 665 1 687 689
subst 672 35 667 684 690
mp 668 669 691
+ 17 6
* 60 693
= 694 1
* 17 9
s 18
* 60 697
= 698 1
+ 44 17
* 60 18
+ 701 60
= 702 1
+ 47 17
+ 250 283
+ 705 60
= 706 1
+ 46 17
+ 45 708
+ 283 60
+ 250 710
+ 250 1
= 711 712
* 60 6
= 1 714
mulS 17 1
law 716
refl 660
law 718
subst 715 660 708 717 719
refl 709
law 721
subst 713 708 660 720 722
+ 705 1
+ 283 1
+ 250 725
= 724 726
* 58 60
+ 728 5
+ 729 1
+ 728 8
= 730 731
all 732
spec 23 45 193
spec 733 46 734
spec 727 17 735
subst 707 709 661 723 736
+ 1 60
= 702 738
refl 700
law 740
subst 739 44 47 193 741
subst 703 704 661 737 742
mulS 17 8
law 744
subst 699 700 661 743 745
= 694 198
addS 5 1
law 748
refl 659
law 750
subst 747 658 9 749 751
subst 695 696 661 746 752
intro 753
gen 754
mp 664 692 755
gen 756
gen 757
mp 51 657 758
intro 759
* 567 5
= 569 761
imp 41 762
all 763
= 575 31
ind 41
= 582 1
* 0 5
= 1 768
spec 32 1 193
refl 31
law 771
subst 769 31 0 770 772
subst 767 0 31 773 587
mp 765 766 774
= 618 1
= 615 1
+ 40 5
* 6 17
= 1 779
spec 38 1 193
spec 37 5 781
refl 761
law 783
subst 780 761 778 782 784
+ 1 17
= 615 786
refl 613
law 788
subst 787 35 40 193 789
subst 777 778 761 785 790
subst 776 613 761 791 621
intro 792
gen 793
mp 764 775 794
gen 795
mp 43 760 796
intro 797
* 6 567
+ 569 567
= 799 800
imp 37 801
all 802
* 567 0
+ 575 0
= 804 805
ind 37
* 6 0
= 808 1
+ 582 0
= 1 810
add0 575
law 812
refl 805
law 814
subst 811 805 575 813 815
subst 581 575 805 816 590
mul0 567
law 818
subst 809 0 805 817 819
mp 806 807 820
s 17
* 822 6
= 823 1
+ 34 6
* 822 5
+ 826 822
= 827 1
+ 36 6
+ 45 5
+ 830 822
= 831 1
+ 36 5
s 833
+ 830 17
s 835
= 836 1
+ 613 1
s 838
+ 615 5
s 840
= 841 1
+ 613 567
+ 615 6
+ 1 6
= 844 845
refl 843
law 847
subst 846 613 569 624 848
= 1 844
addS 613 1
law 851
subst 850 843 839 852 848
subst 842 843 800 849 853
= 836 567
+ 830 1
+ 629 5
= 856 857
+ 250 5
+ 859 1
+ 712 5
= 860 861
all 862
spec 29 35 193
spec 863 1 864
spec 858 5 865
refl 834
law 867
subst 855 833 838 866 868
subst 837 839 800 854 869
addS 36 5
law 871
subst 832 834 800 870 872
+ 1 822
= 827 874
refl 825
law 876
subst 875 34 36 193 877
subst 828 829 800 873 878
mulS 6 1
law 880
subst 824 825 800 879 881
intro 882
gen 883
mp 803 821 884
gen 885
mp 39 798 886
intro 887
* 0 567
= 889 0
imp 32 890
all 891
* 0 0
= 893 0
ind 32
mul0 0
law 896
mp 894 895 897
* 0 6
= 899 1
+ 31 0
+ 768 0
= 902 1
add0 31
law 904
subst 903 31 0 193 905
mulS 0 1
law 907
subst 900 901 0 906 908
intro 909
gen 910
mp 892 898 911
mp 33 888 912
intro 913
+ 60 17
+ 915 5
= 916 1
+ 60 18
= 918 1
+ 17 13
+ 60 5
+ 921 17
= 1 922
+ 921 1
+ 60 8
= 924 925
+ 58 5
+ 927 1
+ 58 8
= 928 929
all 930
spec 23 17 193
spec 931 1 932
spec 926 5 933
refl 26
law 935
subst 923 26 920 934 936
+ 60 1
= 918 938
= 25 786
spec 15 5 193
spec 940 1 941
refl 20
law 943
subst 939 8 13 942 944
subst 919 920 26 937 945
+ 915 1
+ 60 25
= 947 948
spec 931 5 932
spec 949 1 950
subst 917 20 26 946 951
gen 952
gen 953
gen 954
mp 30 914 955
intro 956
+ 18 567
+ 17 658
= 958 959
imp 21 960
all 961
+ 8 0
+ 5 665
= 963 964
ind 21
+ 18 0
= 967 1
= 18 25
= 1 670
refl 665
law 971
subst 970 665 1 687 972
refl 8
law 974
subst 969 1 665 973 975
add0 8
law 977
subst 968 8 964 976 978
mp 965 966 979
+ 915 6
= 981 1
s 19
s 916
= 984 1
s 20
s 918
= 987 1
+ 17 9
+ 60 697
= 990 938
= 1 693
refl 658
law 993
subst 992 658 9 749 994
refl 989
law 996
subst 991 9 658 995 997
= 1 990
addS 17 8
law 1000
subst 999 989 986 1001 997
subst 988 989 959 998 1002
= 984 567
refl 983
law 1005
subst 1004 19 20 193 1006
subst 985 986 959 1003 1007
addS 18 1
law 1009
subst 982 983 959 1008 1010
intro 1011
gen 1012
mp 962 980 1013
gen 1014
gen 1015
mp 24 957 1016
intro 1017
+ 567 5
= 658 1019
imp 14 1020
all 1021
= 665 2
ind 14
= 670 1
+ 0 5
= 1 1026
spec 3 1 193
refl 2
law 1029
subst 1027 2 1 1028 1030
subst 1025 1 2 1031 687
mp 1023 1024 1032
= 693 1
= 697 1
s 13
+ 6 17
= 1 1037
spec 11 1 193
spec 10 5 1039
refl 1019
law 1041
subst 1038 1019 1036 1040 1042
= 697 567
refl 9
law 1045
subst 1044 8 13 193 1046
subst 1035 1036 1019 1043 1047
subst 1034 9 1019 1048 749
intro 1049
gen 1050
mp 1022 1033 1051
gen 1052
mp 16 1018 1053
intro 1054
+ 6 567
s 658
= 1056 1057
imp 10 1058
all 1059
+ 567 0
s 665
= 1061 1062
ind 10
+ 6 0
= 1065 1
= 6 567
refl 567
law 1068
subst 1067 1 665 973 1069
add0 567
law 1071
subst 1066 567 1062 1070 1072
mp 1063 1064 1073
+ 822 6
= 1075 1
s 7
+ 822 5
s 1078
= 1079 1
s 9
s 697
= 1082 567
refl 1081
law 1084
subst 1083 9 658 995 1085
= 1079 567
refl 1077
law 1088
subst 1087 7 9 193 1089
subst 1080 1081 1057 1086 1090
addS 6 1
law 1092
subst 1076 1077 1057 1091 1093
intro 1094
gen 1095
mp 1060 1074 1096
gen 1097
mp 12 1055 1098
intro 1099
+ 0 567
= 1101 567
imp 3 1102
all 1103
+ 0 0
= 1105 0
ind 3
add0 0
law 1108
mp 1106 1107 1109
+ 0 6
= 1111 1
s 2
s 1026
= 1114 567
refl 1113
law 1116
subst 1115 2 1 193 1117
addS 0 1
law 1119
subst 1112 1113 567 1118 1120
intro 1121
gen 1122
mp 1104 1110 1123
mp 4 1100 1124"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + ((n3 * n0) * n4)) = (n2 + ((n3 * n0) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + ((n3 * n0) * n4)) = (n2 + ((n3 * n0) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))))))) :=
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
