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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n5
* 15 9
+ 3 16
* 15 1
+ 0 18
= 17 19
imp 20 5
all 21
imp 22 5
imp 23 5
all 24
imp 25 5
v n4
+ 27 1
= 28 15
imp 29 5
all 30
imp 31 5
+ 3 9
= 33 27
imp 32 34
+ 15 1
= 36 27
imp 37 5
all 38
imp 39 5
z
= 9 41
imp 40 42
imp 43 5
imp 35 44
imp 45 5
+ 3 1
= 47 15
imp 48 5
all 49
imp 50 5
= 2 27
imp 51 52
= 36 3
imp 54 5
all 55
imp 56 5
= 1 41
imp 57 58
imp 59 5
imp 53 60
imp 61 5
v n7
* 63 9
+ 3 64
* 63 1
+ 0 66
= 65 67
imp 68 5
all 69
imp 70 5
imp 71 5
all 72
imp 73 5
imp 62 74
imp 46 75
all 76
all 77
imp 26 78
imp 14 79
imp 8 80
all 81
all 82
all 83
all 84"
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
v n4
+ 17 69
v n5
* 71 5
+ 70 72
v n3
+ 17 74
* 71 1
+ 75 76
= 73 77
bot
imp 78 79
all 80
imp 81 79
imp 82 79
all 83
imp 84 79
+ 69 72
+ 74 76
= 86 87
imp 88 79
all 89
imp 90 79
imp 91 79
all 92
imp 93 79
imp 85 94
all 95
all 96
all 97
all 98
+ 74 72
+ 17 76
= 100 101
imp 102 79
all 103
imp 104 79
imp 105 79
all 106
imp 107 79
= 86 101
imp 109 79
all 110
imp 111 79
imp 112 79
all 113
imp 114 79
imp 108 115
imp 94 116
all 117
all 118
all 119
all 120
+ 69 17
+ 122 72
+ 74 17
+ 124 76
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 94 132
all 133
all 134
all 135
all 136
* 69 5
+ 74 138
* 69 1
+ 17 140
= 139 141
imp 142 79
all 143
imp 144 79
imp 145 79
all 146
imp 147 79
+ 17 138
+ 74 140
= 149 150
imp 151 79
all 152
imp 153 79
imp 154 79
all 155
imp 156 79
imp 148 157
all 158
all 159
all 160
v n6
* 162 5
+ 71 163
* 162 1
+ 69 165
= 164 166
imp 167 79
all 168
imp 169 79
imp 170 79
all 171
imp 172 79
+ 71 74
+ 174 163
+ 122 165
= 175 176
imp 177 79
all 178
imp 179 79
imp 180 79
all 181
imp 182 79
+ 74 163
+ 17 165
= 184 185
imp 186 79
all 187
imp 188 79
imp 189 79
all 190
imp 191 79
imp 183 192
imp 173 193
all 194
all 195
all 196
all 197
all 198
* 74 5
+ 17 200
* 74 1
+ 17 202
= 201 203
imp 204 79
all 205
imp 206 79
imp 207 79
all 208
imp 209 79
all 210
all 211
v n7
* 213 5
+ 174 214
* 213 1
+ 122 216
= 215 217
imp 218 79
all 219
imp 220 79
imp 221 79
all 222
imp 223 79
+ 71 214
+ 69 216
= 225 226
imp 227 79
all 228
imp 229 79
imp 230 79
all 231
imp 232 79
v n8
* 234 5
+ 162 235
* 234 1
+ 71 237
= 236 238
imp 239 79
all 240
imp 241 79
imp 242 79
all 243
imp 244 79
+ 162 69
+ 246 235
+ 71 17
+ 248 237
= 247 249
imp 250 79
all 251
imp 252 79
imp 253 79
all 254
imp 255 79
+ 69 235
+ 17 237
= 257 258
imp 259 79
all 260
imp 261 79
imp 262 79
all 263
imp 264 79
imp 256 265
imp 245 266
v n9
* 268 5
+ 213 269
* 268 1
+ 162 271
= 270 272
imp 273 79
all 274
imp 275 79
imp 276 79
all 277
imp 278 79
+ 213 74
+ 280 269
+ 162 17
+ 282 271
= 281 283
imp 284 79
all 285
imp 286 79
imp 287 79
all 288
imp 289 79
+ 74 269
+ 17 271
= 291 292
imp 293 79
all 294
imp 295 79
imp 296 79
all 297
imp 298 79
imp 290 299
imp 279 300
all 301
v n10
* 303 5
+ 234 304
* 303 1
+ 69 306
= 305 307
imp 308 79
all 309
imp 310 79
imp 311 79
all 312
imp 313 79
+ 234 74
+ 315 304
+ 122 306
= 316 317
imp 318 79
all 319
imp 320 79
imp 321 79
all 322
imp 323 79
+ 74 304
+ 17 306
= 325 326
imp 327 79
all 328
imp 329 79
imp 330 79
all 331
imp 332 79
imp 324 333
imp 314 334
all 335
all 336
v n11
* 338 5
+ 71 339
* 338 1
+ 69 341
= 340 342
imp 343 79
all 344
imp 345 79
imp 346 79
all 347
imp 348 79
+ 174 339
+ 122 341
= 350 351
imp 352 79
all 353
imp 354 79
imp 355 79
all 356
imp 357 79
+ 74 339
+ 17 341
= 359 360
imp 361 79
all 362
imp 363 79
imp 364 79
all 365
imp 366 79
imp 358 367
imp 349 368
all 369
all 370
all 371
hyp
spec 198 71 373
spec 372 74 374
spec 337 17 375
spec 302 5 376
spec 267 1 377
mp 233 378 373
= 247 258
imp 380 79
all 381
imp 382 79
imp 383 79
all 384
imp 385 79
+ 74 5
= 1 387
+ 74 1
= 389 71
imp 390 79
all 391
imp 392 79
= 25 69
imp 393 394
+ 71 1
= 396 74
imp 397 79
all 398
imp 399 79
= 1 0
imp 400 401
imp 402 79
imp 395 403
mp 395 373 373
intro 405
intro 406
mp 404 373 407
intro 408
dne 409
mp 393 410 373
refl 25
law 412
subst 388 25 69 411 413
+ 17 235
+ 213 237
= 415 416
imp 417 79
all 418
imp 419 79
imp 420 79
all 421
imp 422 79
= 1 122
+ 69 1
= 425 71
imp 426 79
all 427
imp 428 79
= 387 69
imp 429 430
= 396 69
imp 432 79
all 433
imp 434 79
= 5 0
imp 435 436
imp 437 79
imp 431 438
mp 431 373 373
intro 440
intro 441
mp 439 373 442
intro 443
dne 444
mp 429 445 373
refl 387
law 447
subst 424 387 69 446 448
= 415 258
imp 450 79
all 451
imp 452 79
imp 453 79
all 454
imp 455 79
spec 211 71 373
spec 456 69 457
subst 423 69 387 449 458
subst 386 69 25 414 459
mp 224 379 460
intro 461
intro 462
gen 463
gen 464
intro 465
intro 466
intro 467
gen 468
gen 469
gen 470
gen 471
intro 472
* 17 0
+ 5 474
+ 5 63
= 475 476
imp 477 79
all 478
imp 479 79
spec 208 0 373
* 5 0
+ 1 482
= 483 483
spec 478 0 373
refl 483
law 486
mp 484 485 487
intro 488
mp 480 481 489
intro 490
gen 491
gen 492
mp 212 473 493
intro 494
+ 69 74
+ 496 163
= 497 176
imp 498 79
all 499
imp 500 79
imp 501 79
all 502
imp 503 79
+ 70 214
+ 75 216
= 505 506
imp 507 79
all 508
imp 509 79
imp 510 79
all 511
imp 512 79
+ 69 214
+ 74 216
= 514 515
imp 516 79
all 517
imp 518 79
imp 519 79
all 520
imp 521 79
imp 513 522
+ 17 71
+ 524 235
+ 75 237
= 525 526
imp 527 79
all 528
imp 529 79
imp 530 79
all 531
imp 532 79
+ 71 235
+ 74 237
= 534 535
imp 536 79
all 537
imp 538 79
imp 539 79
all 540
imp 541 79
imp 533 542
all 543
+ 70 269
+ 75 271
= 545 546
imp 547 79
all 548
imp 549 79
imp 550 79
all 551
imp 552 79
+ 69 269
+ 74 271
= 554 555
imp 556 79
all 557
imp 558 79
imp 559 79
all 560
imp 561 79
imp 553 562
all 563
all 564
spec 98 69 373
spec 565 5 566
spec 544 1 567
spec 523 17 568
+ 174 165
= 497 570
imp 571 79
all 572
imp 573 79
imp 574 79
all 575
imp 576 79
+ 71 69
+ 578 214
+ 246 216
= 579 580
imp 581 79
all 582
imp 583 79
imp 584 79
all 585
imp 586 79
+ 246 214
+ 17 216
= 588 589
imp 590 79
all 591
imp 592 79
imp 593 79
all 594
imp 595 79
= 579 589
imp 597 79
all 598
imp 599 79
imp 600 79
all 601
imp 602 79
imp 596 603
imp 587 604
+ 162 71
+ 606 235
= 607 535
imp 608 79
all 609
imp 610 79
imp 611 79
all 612
imp 613 79
+ 74 235
= 615 258
imp 616 79
all 617
imp 618 79
imp 619 79
all 620
imp 621 79
= 607 258
imp 623 79
all 624
imp 625 79
imp 626 79
all 627
imp 628 79
imp 622 629
imp 614 630
all 631
= 554 292
imp 633 79
all 634
imp 635 79
imp 636 79
all 637
imp 638 79
imp 299 639
imp 562 640
all 641
all 642
spec 120 69 373
spec 643 18 644
spec 632 387 645
spec 605 25 646
+ 69 163
+ 71 165
= 648 649
imp 650 79
all 651
imp 652 79
imp 653 79
all 654
imp 655 79
+ 162 216
= 225 657
imp 658 79
all 659
imp 660 79
imp 661 79
all 662
imp 663 79
+ 248 214
+ 282 216
= 665 666
imp 667 79
all 668
imp 669 79
imp 670 79
all 671
imp 672 79
imp 664 673
= 236 535
imp 675 79
all 676
imp 677 79
imp 678 79
all 679
imp 680 79
+ 282 235
+ 124 237
= 682 683
imp 684 79
all 685
imp 686 79
imp 687 79
all 688
imp 689 79
imp 681 690
all 691
+ 122 269
+ 124 271
= 693 694
imp 695 79
all 696
imp 697 79
imp 698 79
all 699
imp 700 79
imp 562 701
all 702
all 703
spec 136 69 373
spec 704 17 705
spec 692 74 706
spec 674 5 707
+ 162 214
= 709 589
imp 710 79
all 711
imp 712 79
imp 713 79
all 714
imp 715 79
+ 17 214
= 717 657
imp 718 79
all 719
imp 720 79
imp 721 79
all 722
imp 723 79
imp 716 724
= 415 535
imp 726 79
all 727
imp 728 79
imp 729 79
all 730
imp 731 79
imp 622 732
all 733
spec 160 69 373
spec 734 74 735
spec 725 17 736
mp 173 737 373
mp 656 708 738
mp 577 647 739
mp 183 740 373
mp 504 569 741
intro 742
intro 743
gen 744
gen 745
gen 746
gen 747
gen 748
mp 199 495 749
intro 750
+ 69 76
= 100 752
imp 753 79
all 754
imp 755 79
imp 756 79
all 757
imp 758 79
spec 654 1 373
= 141 139
spec 754 5 373
* 71 17
+ 69 763
= 1 764
refl 139
law 766
subst 765 139 141 373 767
mp 761 762 768
intro 769
mp 756 760 770
intro 771
mp 656 373 772
intro 773
gen 774
mp 144 373 775
intro 776
dne 777
mp 759 373 778
intro 779
gen 780
mp 147 373 781
intro 782
dne 783
intro 784
gen 785
gen 786
gen 787
mp 161 751 788
intro 789
+ 496 165
= 175 791
imp 792 79
all 793
imp 794 79
imp 795 79
all 796
imp 797 79
+ 578 216
= 588 799
imp 800 79
all 801
imp 802 79
imp 803 79
all 804
imp 805 79
* 162 17
+ 174 807
= 808 791
imp 809 79
all 810
imp 811 79
spec 804 5 373
spec 810 1 373
= 808 1
+ 86 17
+ 71 807
+ 817 74
= 818 1
+ 87 17
+ 648 74
= 821 1
* 1 71
+ 823 75
= 1 497
= 497 1
+ 75 823
+ 74 69
* 5 162
+ 828 829
= 830 1
+ 823 74
+ 17 832
+ 829 1
+ 74 834
+ 829 389
= 835 836
+ 69 8
+ 5 425
= 838 839
all 840
spec 34 17 373
spec 841 823 842
spec 837 74 843
+ 74 823
+ 17 845
+ 69 829
+ 74 847
= 848 389
+ 1 69
= 425 850
spec 15 74 373
spec 851 823 852
refl 846
law 854
subst 849 845 832 853 855
+ 828 1
+ 74 425
= 857 858
+ 69 5
+ 860 1
= 861 838
all 862
spec 23 17 373
spec 863 74 864
spec 859 823 865
subst 831 846 833 856 866
subst 831 833 824 844 867
+ 828 163
= 869 857
* 1 162
= 165 871
spec 59 71 373
spec 872 1 873
refl 77
law 875
subst 870 76 823 874 876
+ 1 163
= 497 878
spec 851 17 852
refl 125
law 881
subst 879 124 75 880 882
subst 826 77 827 877 883
subst 826 827 824 868 884
subst 825 125 824 885 882
+ 832 17
+ 829 69
+ 888 74
= 889 1
+ 823 124
+ 829 496
= 892 834
refl 891
law 894
subst 893 124 75 880 895
+ 888 1
+ 829 425
= 897 898
* 17 213
+ 900 5
+ 901 1
+ 900 8
= 902 903
all 904
spec 23 823 373
spec 905 74 906
spec 899 17 907
subst 890 891 824 896 908
+ 1 74
= 821 910
= 648 1
= 648 425
refl 87
law 914
subst 913 76 823 874 915
subst 912 845 832 853 916
refl 820
law 918
subst 911 87 832 917 919
subst 822 887 824 909 920
subst 822 824 125 886 921
= 818 910
refl 816
law 924
subst 923 86 87 373 925
subst 819 820 125 922 926
* 5 71
+ 928 70
= 1 818
+ 928 69
+ 931 17
* 17 162
+ 933 71
+ 934 74
= 935 1
+ 928 122
+ 933 174
+ 933 1
= 938 939
+ 1 71
= 396 941
spec 15 69 373
spec 942 17 943
refl 937
law 945
subst 940 122 70 944 946
+ 934 1
+ 933 396
= 948 949
* 74 213
+ 951 5
+ 952 1
+ 951 8
= 953 954
all 955
spec 23 928 373
spec 956 69 957
spec 950 17 958
subst 936 937 929 947 959
= 817 1
+ 69 928
spec 942 928 943
= 817 396
spec 872 5 873
refl 86
law 966
subst 964 72 928 965 967
subst 961 962 931 963 968
subst 923 86 931 969 925
subst 819 932 929 960 970
subst 930 816 929 971 925
+ 70 928
+ 74 71
+ 974 933
= 975 1
+ 17 931
+ 74 939
+ 933 389
= 978 979
spec 841 928 842
spec 980 69 981
+ 17 962
+ 71 933
+ 74 984
= 985 389
refl 983
law 987
subst 986 962 931 963 988
+ 974 1
+ 74 396
= 990 991
spec 863 69 864
spec 992 928 993
subst 976 983 977 989 994
subst 976 977 929 982 995
+ 974 807
= 997 990
refl 73
law 999
subst 998 72 928 965 1000
+ 1 807
= 808 1002
refl 123
law 1004
subst 1003 122 70 944 1005
subst 815 73 973 1001 1006
subst 815 973 929 996 1007
subst 815 929 816 972 1008
subst 815 816 125 927 1009
mp 126 814 1010
intro 1011
mp 812 813 1012
intro 1013
mp 806 373 1014
intro 1015
gen 1016
mp 90 373 1017
intro 1018
dne 1019
mp 798 373 1020
intro 1021
gen 1022
mp 93 373 1023
intro 1024
dne 1025
intro 1026
gen 1027
gen 1028
gen 1029
gen 1030
mp 137 790 1031
intro 1032
+ 74 165
= 164 1034
imp 1035 79
all 1036
imp 1037 79
imp 1038 79
all 1039
imp 1040 79
= 709 226
imp 1042 79
all 1043
imp 1044 79
imp 1045 79
all 1046
imp 1047 79
+ 213 235
= 1049 238
imp 1050 79
all 1051
imp 1052 79
imp 1053 79
all 1054
imp 1055 79
+ 234 269
= 1057 272
imp 1058 79
all 1059
imp 1060 79
imp 1061 79
all 1062
imp 1063 79
* 234 122
+ 213 1065
= 1066 238
imp 1067 79
all 1068
imp 1069 79
spec 1062 387 373
* 213 387
+ 162 1072
* 213 25
+ 69 1074
= 1073 1075
spec 1068 25 373
= 1066 1
* 213 74
+ 162 1079
+ 1080 214
* 234 69
+ 213 1082
* 234 17
+ 1083 1084
= 1085 1
* 213 17
+ 71 1087
+ 1088 214
* 234 74
+ 162 1090
+ 1091 1084
= 1092 1
+ 225 1087
+ 162 1084
+ 1095 1090
= 1096 1
+ 226 1087
+ 534 1090
= 1099 1
* 1 213
+ 900 69
+ 1101 1102
* 234 387
+ 71 1104
= 1 1105
= 1105 1
+ 1101 900
+ 69 1108
* 5 234
* 74 234
+ 1110 1111
+ 71 1112
= 1113 1
+ 69 900
+ 1101 1115
+ 71 1111
+ 1110 1117
+ 1110 1
= 1118 1119
spec 942 900 943
refl 1116
law 1122
subst 1120 1115 1102 1121 1123
+ 71 1119
+ 1110 396
= 1125 1126
+ 162 8
+ 162 1
+ 5 1129
= 1128 1130
all 1131
spec 34 69 373
spec 1132 1101 1133
spec 1127 900 1134
subst 1114 1116 1103 1124 1135
= 1105 396
= 1104 1
* 213 42
+ 5 74
* 234 1140
= 1141 1
+ 216 1087
+ 235 1090
= 1144 1
+ 1101 1087
+ 1110 1090
= 1147 1119
* 1 234
= 237 1149
spec 59 213 373
spec 1150 17 1151
refl 1146
law 1153
subst 1148 1087 900 1152 1154
+ 1 1090
= 1144 1156
spec 1150 1 1151
refl 1143
law 1159
subst 1157 216 1101 1158 1160
subst 1145 1146 1108 1155 1161
* 234 8
+ 235 237
= 1163 1164
* 268 8
+ 269 271
= 1166 1167
all 1168
spec 67 213 373
spec 1169 1 1170
spec 1165 17 1171
subst 1142 1143 1108 1162 1172
= 1104 237
= 389 910
spec 15 17 373
spec 1175 1 1176
refl 1074
law 1178
subst 1174 25 42 1177 1179
subst 1138 1139 1108 1173 1180
refl 1075
law 1182
subst 1137 1074 1108 1181 1183
subst 1107 1109 1103 1136 1184
subst 1106 1075 1103 1185 1183
+ 1101 69
+ 1187 900
+ 1110 71
+ 1189 1111
= 1190 1
+ 1189 1
= 1192 1126
* 17 268
+ 1194 5
+ 1195 1
+ 1194 8
= 1196 1197
all 1198
spec 23 1101 373
spec 1199 69 1200
spec 1193 900 1201
subst 1191 1116 1103 1124 1202
+ 1187 1087
+ 1189 1090
= 1205 1192
refl 1204
law 1207
subst 1206 1087 900 1152 1208
= 1099 1156
= 534 1
+ 69 1101
spec 942 1101 943
= 534 396
refl 226
law 1215
subst 1214 216 1101 1158 1216
subst 1211 1212 1187 1213 1217
refl 1098
law 1219
subst 1210 226 1187 1218 1220
subst 1100 1204 1188 1209 1221
subst 1100 1188 1103 1203 1222
subst 1100 1103 1075 1186 1223
= 1096 1156
refl 1094
law 1226
subst 1225 225 226 373 1227
subst 1097 1098 1075 1224 1228
* 5 213
+ 900 71
+ 1230 1231
= 1 1096
+ 1230 71
+ 1234 900
* 17 234
+ 1236 162
+ 1237 1111
= 1238 1
+ 71 900
+ 1230 1240
+ 162 1111
+ 1236 1242
+ 1236 1
= 1243 1244
+ 1 162
= 1129 1246
spec 15 71 373
spec 1247 900 1248
refl 1241
law 1250
subst 1245 1240 1231 1249 1251
+ 1237 1
+ 1236 1129
= 1253 1254
* 74 268
+ 1256 5
+ 1257 1
+ 1256 8
= 1258 1259
all 1260
spec 23 1230 373
spec 1261 71 1262
spec 1255 900 1263
subst 1239 1241 1232 1252 1264
+ 1234 1087
+ 1237 1090
= 1267 1253
refl 1266
law 1269
subst 1268 1087 900 1152 1270
= 1095 1
+ 71 1230
spec 1247 1230 1248
= 1095 1129
spec 1150 5 1151
refl 225
law 1277
subst 1275 214 1230 1276 1278
subst 1272 1273 1234 1274 1279
subst 1225 225 1234 1280 1227
subst 1097 1266 1235 1271 1281
subst 1097 1235 1232 1265 1282
subst 1233 1094 1232 1283 1227
+ 1231 1230
+ 1111 162
+ 1286 1236
= 1287 1
+ 900 1234
+ 1111 1244
+ 1111 1
+ 1236 1291
= 1290 1292
* 69 268
+ 1294 8
+ 1294 1
+ 5 1296
= 1295 1297
all 1298
spec 34 900 373
spec 1299 1230 1300
spec 1293 71 1301
+ 900 1273
+ 162 1236
+ 1111 1304
= 1305 1291
refl 1303
law 1307
subst 1306 1273 1234 1274 1308
+ 1286 1
+ 1111 1129
= 1310 1311
+ 1294 5
+ 1313 1
= 1314 1295
all 1315
spec 23 900 373
spec 1316 71 1317
spec 1312 1230 1318
subst 1288 1303 1289 1309 1319
subst 1288 1289 1232 1302 1320
+ 1231 214
+ 1286 1084
= 1323 1310
refl 1322
law 1325
subst 1324 214 1230 1276 1326
+ 1 1084
= 1092 1328
= 1091 1
= 1091 1129
refl 1088
law 1332
subst 1331 1087 900 1152 1333
subst 1330 1240 1231 1249 1334
refl 1089
law 1336
subst 1329 1088 1231 1335 1337
subst 1093 1322 1285 1327 1338
subst 1093 1285 1232 1321 1339
subst 1093 1232 1094 1284 1340
subst 1093 1094 1075 1229 1341
= 1085 1328
refl 1081
law 1344
subst 1343 1080 1088 373 1345
subst 1086 1089 1075 1342 1346
+ 951 162
+ 1230 1348
= 1 1085
+ 1348 1230
* 69 234
+ 1352 213
+ 1353 1236
= 1354 1
+ 1230 162
+ 951 1356
+ 1352 1244
+ 1352 1
+ 1236 1359
= 1358 1360
* 71 268
+ 1362 8
+ 1362 1
+ 5 1364
= 1363 1365
all 1366
spec 34 951 373
spec 1367 1230 1368
spec 1361 162 1369
+ 162 1230
+ 951 1371
+ 213 1236
+ 1352 1373
= 1374 1359
+ 213 1
+ 1 213
= 1376 1377
spec 15 162 373
spec 1378 1230 1379
refl 1372
law 1381
subst 1375 1371 1356 1380 1382
+ 1353 1
+ 1352 1376
= 1384 1385
+ 1362 5
+ 1387 1
= 1388 1363
all 1389
spec 23 951 373
spec 1390 162 1391
spec 1386 1230 1392
subst 1355 1372 1357 1383 1393
subst 1355 1357 1349 1370 1394
+ 1348 214
+ 1353 1084
= 1397 1384
refl 1396
law 1399
subst 1398 214 1230 1276 1400
= 1083 1
+ 162 951
spec 1378 951 1379
= 1083 1376
spec 1150 74 1151
refl 1080
law 1407
subst 1405 1079 951 1406 1408
subst 1402 1403 1348 1404 1409
subst 1343 1080 1348 1410 1345
subst 1086 1396 1351 1401 1411
subst 1086 1351 1349 1395 1412
subst 1350 1081 1349 1413 1345
+ 1230 951
+ 162 1415
+ 1236 1352
+ 213 1417
= 1418 1
+ 1230 1403
+ 213 1352
+ 1236 1421
= 1422 1244
refl 1420
law 1424
subst 1423 1403 1348 1404 1425
+ 213 1244
+ 1236 1376
= 1427 1428
+ 234 8
+ 234 1
+ 5 1431
= 1430 1432
all 1433
spec 34 162 373
spec 1434 1230 1435
spec 1429 951 1436
subst 1419 1420 1349 1426 1437
= 1066 1376
= 1065 1
* 213 1140
* 234 70
= 1442 1
+ 214 1079
+ 1084 1082
= 1445 1
+ 1230 1079
+ 1236 1082
= 1448 1244
refl 1447
law 1450
subst 1449 1079 951 1406 1451
+ 1 1082
= 1445 1453
refl 1444
law 1455
subst 1454 214 1230 1276 1456
subst 1446 1447 1415 1452 1457
* 234 25
+ 1084 237
= 1459 1460
spec 1169 5 1170
spec 1461 74 1462
subst 1443 1444 1415 1458 1463
= 1065 237
spec 851 5 852
refl 1072
law 1467
subst 1465 387 1140 1466 1468
subst 1440 1441 1415 1464 1469
refl 1073
law 1471
subst 1439 1072 1415 1470 1472
subst 1078 1416 1349 1438 1473
subst 1078 1349 1081 1414 1474
subst 1078 1081 1075 1347 1475
mp 1076 1077 1476
intro 1477
mp 1070 1071 1478
intro 1479
mp 1064 373 1480
intro 1481
gen 1482
mp 229 373 1483
intro 1484
dne 1485
mp 1056 373 1486
intro 1487
gen 1488
mp 232 373 1489
intro 1490
dne 1491
mp 1048 373 1492
intro 1493
gen 1494
mp 90 373 1495
intro 1496
dne 1497
mp 1041 373 1498
intro 1499
gen 1500
mp 93 373 1501
intro 1502
dne 1503
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
gen 1509
mp 121 1033 1510
intro 1511
+ 71 216
= 709 1513
imp 1514 79
all 1515
imp 1516 79
imp 1517 79
all 1518
imp 1519 79
= 817 166
imp 1521 79
all 1522
imp 1523 79
spec 1518 5 373
spec 1522 1 373
+ 17 86
+ 17 87
= 1527 1528
+ 1 817
+ 1 648
= 1530 1531
= 817 648
imp 1532 1533
+ 1 1080
= 1535 13
= 1080 5
imp 1536 1537
all 1538
spec 46 86 373
spec 1539 87 1540
spec 1534 17 1541
+ 74 817
= 1543 1
= 997 1
= 869 1
+ 74 648
= 1 1547
= 1547 1
= 1547 389
refl 1528
law 1551
subst 1550 87 832 917 1552
subst 1549 833 824 844 1553
subst 1548 1528 824 1554 1552
subst 1546 827 824 868 877
subst 1546 824 1528 1555 1556
subst 1545 77 1528 1557 373
= 1 997
subst 1545 973 929 996 1001
subst 1559 73 929 1560 1000
= 1543 389
refl 1527
law 1563
subst 1562 86 931 969 1564
subst 1544 977 929 982 1565
subst 1544 929 73 1561 1566
subst 1544 73 1528 1558 1567
mp 1529 1542 1568
mp 88 1526 1569
intro 1570
mp 1524 1525 1571
intro 1572
mp 1520 373 1573
intro 1574
gen 1575
mp 81 373 1576
intro 1577
dne 1578
mp 173 373 1579
intro 1580
gen 1581
mp 84 373 1582
intro 1583
dne 1584
intro 1585
gen 1586
gen 1587
gen 1588
gen 1589
mp 99 1512 1590
intro 1591
s 1
+ 5 1593
* 17 1594
* 17 1593
+ 62 1596
= 1595 1597
imp 65 1598
all 1599
+ 1 0
* 5 1601
+ 52 482
= 1602 1603
ind 65
+ 5 0
* 17 1606
= 1607 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1611 1612
= 1 474
mul0 5
law 1615
refl 482
law 1617
subst 1614 482 0 1616 1618
refl 1610
law 1620
subst 1613 0 482 1619 1621
= 1 1611
add0 52
law 1624
subst 1623 1610 52 1625 1621
subst 1609 1610 1603 1622 1626
= 1607 63
add0 1
law 1629
refl 1602
law 1631
subst 1628 1601 1 1630 1632
subst 1608 52 1603 1627 1633
mp 1604 1605 1634
+ 17 6
* 74 1636
= 1637 1
* 17 9
s 18
* 74 1640
= 1641 1
+ 61 17
* 74 18
+ 1644 74
= 1645 1
+ 64 17
* 74 17
+ 1648 200
+ 1649 74
= 1650 1
+ 63 17
+ 62 1652
+ 200 74
+ 1648 1654
+ 1648 1
= 1655 1656
* 74 6
= 1 1658
mulS 17 1
law 1660
refl 1596
law 1662
subst 1659 1596 1652 1661 1663
refl 1653
law 1665
subst 1657 1652 1596 1664 1666
+ 1649 1
+ 200 1
+ 1648 1669
= 1668 1670
* 69 74
+ 1672 5
+ 1673 1
+ 1672 8
= 1674 1675
all 1676
spec 23 62 373
spec 1677 63 1678
spec 1671 17 1679
subst 1651 1653 1597 1667 1680
= 1645 910
refl 1643
law 1683
subst 1682 61 64 373 1684
subst 1646 1647 1597 1681 1685
mulS 17 8
law 1687
subst 1642 1643 1597 1686 1688
= 1637 202
addS 5 1
law 1691
refl 1595
law 1693
subst 1690 1594 9 1692 1694
subst 1638 1639 1597 1689 1695
intro 1696
gen 1697
mp 1600 1635 1698
gen 1699
gen 1700
mp 68 1592 1701
intro 1702
* 5 1593
* 1593 5
= 1704 1705
imp 58 1706
all 1707
* 1 0
= 1709 48
ind 58
= 482 1
* 0 5
= 1 1713
spec 49 1 373
refl 48
law 1716
subst 1714 48 0 1715 1717
mul0 1
law 1719
subst 1712 0 48 1718 1720
mp 1710 1711 1721
* 17 6
= 1723 1
+ 52 5
+ 62 17
= 1726 1
+ 57 5
* 6 17
= 1 1729
spec 55 1 373
spec 54 5 1731
refl 1705
law 1733
subst 1730 1705 1728 1732 1734
= 1726 42
refl 1725
law 1737
subst 1736 52 57 373 1738
subst 1727 1728 1705 1735 1739
mulS 5 1
law 1741
subst 1724 1725 1705 1740 1742
intro 1743
gen 1744
mp 1708 1722 1745
gen 1746
mp 60 1703 1747
intro 1748
* 6 1593
+ 1704 1593
= 1750 1751
imp 54 1752
all 1753
* 1593 0
+ 1709 0
= 1755 1756
ind 54
* 6 0
= 1759 1
= 0 1
+ 482 0
= 1 1762
add0 1709
law 1764
refl 1756
law 1766
subst 1763 1756 1709 1765 1767
= 1 482
refl 1709
law 1770
subst 1769 1709 0 1720 1771
subst 1761 1709 1756 1768 1772
mul0 1593
law 1774
subst 1760 0 1756 1773 1775
mp 1757 1758 1776
s 17
* 1778 6
= 1779 1
+ 51 6
* 1778 5
+ 1782 1778
= 1783 1
+ 53 6
+ 62 5
+ 1786 1778
= 1787 1
+ 53 5
s 1789
+ 1786 17
s 1791
= 1792 1
+ 1725 1
s 1794
+ 1726 5
s 1796
= 1797 1
+ 1725 1593
+ 1726 6
+ 1 6
= 1800 1801
= 1 1723
refl 1704
law 1804
subst 1803 1704 1725 1742 1805
refl 1799
law 1807
subst 1802 1725 1704 1806 1808
= 1 1800
addS 1725 1
law 1811
subst 1810 1799 1795 1812 1808
subst 1798 1799 1751 1809 1813
= 1792 1593
+ 1786 1
+ 1612 5
= 1816 1817
+ 1648 5
+ 1819 1
+ 1656 5
= 1820 1821
all 1822
spec 29 52 373
spec 1823 1 1824
spec 1818 5 1825
refl 1790
law 1827
subst 1815 1789 1794 1826 1828
subst 1793 1795 1751 1814 1829
addS 53 5
law 1831
subst 1788 1790 1751 1830 1832
+ 1 1778
= 1783 1834
refl 1781
law 1836
subst 1835 51 53 373 1837
subst 1784 1785 1751 1833 1838
mulS 6 1
law 1840
subst 1780 1781 1751 1839 1841
intro 1842
gen 1843
mp 1754 1777 1844
gen 1845
mp 56 1749 1846
intro 1847
* 0 1593
= 1849 0
imp 49 1850
all 1851
* 0 0
= 1853 0
ind 49
mul0 0
law 1856
mp 1854 1855 1857
* 0 6
= 1859 1
+ 48 0
+ 1713 0
= 1862 1
add0 48
law 1864
subst 1863 48 0 373 1865
mulS 0 1
law 1867
subst 1860 1861 0 1866 1868
intro 1869
gen 1870
mp 1852 1858 1871
mp 50 1848 1872
intro 1873
= 389 25
= 74 17
imp 1875 1876
= 425 8
= 69 5
imp 1878 1879
all 1880
spec 40 17 373
spec 1881 5 1882
spec 1877 1 1883
= 387 1
= 1140 1
spec 15 1 373
spec 14 5 1887
subst 1886 13 8 1888 373
subst 1885 42 8 1889 1177
mp 36 1884 1890
intro 1891
gen 1892
gen 1893
gen 1894
mp 47 1874 1895
intro 1896
+ 17 1593
= 1898 1594
imp 1899 37
imp 38 1900
all 1901
= 1606 1601
= 5 1
imp 1903 1904
ind 38
= 17 1
+ 17 0
= 1908 1
subst 1909 1601 1 1630 373
= 1 1908
add0 5
law 1912
refl 1606
law 1914
subst 1911 1606 5 1913 1915
subst 1907 1606 1 1910 1916
intro 1917
mp 1905 1906 1918
s 25
= 1920 9
inj 25 8
law 1922
s 387
= 1924 1
+ 74 6
= 1926 1
subst 1927 1594 9 1692 373
= 1 1926
addS 17 1
law 1930
refl 1898
law 1932
subst 1929 1898 1920 1931 1933
subst 1925 1898 9 1928 1934
mp 1921 1923 1935
mp 36 373 1936
intro 1937
intro 1938
gen 1939
mp 1902 1919 1940
gen 1941
gen 1942
mp 41 1897 1943
intro 1944
+ 74 18
= 1946 1
+ 124 5
= 1948 1
+ 5 17
+ 1950 1
+ 75 1
+ 17 389
= 1952 1953
+ 387 1
+ 74 8
= 1955 1956
all 1957
spec 23 5 373
spec 1958 17 1959
spec 1954 1 1960
= 1948 13
spec 1175 5 1176
refl 19
law 1964
subst 1962 18 1950 1963 1965
subst 1949 1951 31 1961 1966
= 1 1948
+ 124 1
+ 74 25
= 1969 1970
spec 863 5 864
spec 1971 1 1972
subst 1968 19 20 1973 1965
subst 1947 19 31 1967 1974
gen 1975
gen 1976
gen 1977
mp 35 1945 1978
intro 1979
+ 17 13
+ 387 17
= 1 1982
spec 863 1 864
spec 1957 5 1984
refl 26
law 1986
subst 1983 26 1981 1985 1987
= 1946 389
= 25 42
spec 15 5 373
spec 1990 1 1991
refl 20
law 1993
subst 1989 8 13 1992 1994
subst 1947 1981 26 1988 1995
subst 1949 20 26 1996 1973
gen 1997
gen 1998
gen 1999
mp 30 1980 2000
intro 2001
+ 18 1593
+ 17 1594
= 2003 2004
imp 21 2005
all 2006
+ 8 0
+ 5 1601
= 2008 2009
ind 21
+ 18 0
= 2012 1
= 18 25
= 1 1606
refl 1601
law 2016
subst 2015 1601 1 1630 2017
refl 8
law 2019
subst 2014 1 1601 2018 2020
add0 8
law 2022
subst 2013 8 2009 2021 2023
mp 2010 2011 2024
+ 124 6
= 2026 1
s 19
s 1948
= 2029 1
s 20
s 1946
= 2032 1
+ 17 9
+ 74 1640
= 2035 389
= 1 1636
refl 1594
law 2038
subst 2037 1594 9 1692 2039
refl 2034
law 2041
subst 2036 9 1594 2040 2042
= 1 2035
addS 17 8
law 2045
subst 2044 2034 2031 2046 2042
subst 2033 2034 2004 2043 2047
= 2029 1593
refl 2028
law 2050
subst 2049 19 20 373 2051
subst 2030 2031 2004 2048 2052
addS 18 1
law 2054
subst 2027 2028 2004 2053 2055
intro 2056
gen 2057
mp 2007 2025 2058
gen 2059
gen 2060
mp 24 2002 2061
intro 2062
+ 1593 5
= 1594 2064
imp 14 2065
all 2066
= 1601 2
ind 14
= 1606 1
+ 0 5
= 1 2071
spec 3 1 373
refl 2
law 2074
subst 2072 2 1 2073 2075
subst 2070 1 2 2076 1630
mp 2068 2069 2077
= 1636 1
= 1640 1
s 13
+ 6 17
= 1 2082
spec 11 1 373
spec 10 5 2084
refl 2064
law 2086
subst 2083 2064 2081 2085 2087
= 1640 1593
refl 9
law 2090
subst 2089 8 13 373 2091
subst 2080 2081 2064 2088 2092
subst 2079 9 2064 2093 1692
intro 2094
gen 2095
mp 2067 2078 2096
gen 2097
mp 16 2063 2098
intro 2099
+ 6 1593
s 1594
= 2101 2102
imp 10 2103
all 2104
+ 1593 0
s 1601
= 2106 2107
ind 10
+ 6 0
= 2110 1
= 6 1593
refl 1593
law 2113
subst 2112 1 1601 2018 2114
add0 1593
law 2116
subst 2111 1593 2107 2115 2117
mp 2108 2109 2118
+ 1778 6
= 2120 1
s 7
+ 1778 5
s 2123
= 2124 1
s 9
s 1640
= 2127 1593
refl 2126
law 2129
subst 2128 9 1594 2040 2130
= 2124 1593
refl 2122
law 2133
subst 2132 7 9 373 2134
subst 2125 2126 2102 2131 2135
addS 6 1
law 2137
subst 2121 2122 2102 2136 2138
intro 2139
gen 2140
mp 2105 2119 2141
gen 2142
mp 12 2100 2143
intro 2144
+ 0 1593
= 2146 1593
imp 3 2147
all 2148
+ 0 0
= 2150 0
ind 3
add0 0
law 2153
mp 2151 2152 2154
+ 0 6
= 2156 1
s 2
s 2071
= 2159 1593
refl 2158
law 2161
subst 2160 2 1 373 2162
addS 0 1
law 2164
subst 2157 2158 1593 2163 2165
intro 2166
gen 2167
mp 2149 2155 2168
mp 4 2145 2169"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((n2 + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n3 + n6) = n1) → False)) → False) → ((n3 + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = n1)) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n2 + n6) = n1)) → ((n2 + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n3 + n6) = n1)) → ((n3 + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n3)) → (n5 = 0))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = (n5 + (n0 * n7)))))))))))))))) :=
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
