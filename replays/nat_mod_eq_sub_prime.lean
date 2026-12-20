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
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
v n3
= 10 11
imp 12 5
all 13
imp 14 5
imp 8 15
imp 15 8
imp 17 5
imp 16 18
imp 19 5
v n5
v n6
* 22 9
+ 21 23
* 22 1
+ 3 25
= 24 26
imp 27 5
all 28
imp 29 5
imp 30 5
all 31
imp 32 5
+ 11 23
+ 0 25
= 34 35
imp 36 5
all 37
imp 38 5
imp 39 5
all 40
imp 41 5
+ 3 1
= 43 22
imp 44 5
all 45
imp 46 5
+ 11 9
= 48 21
imp 47 49
+ 22 1
= 51 3
imp 52 5
all 53
imp 54 5
z
= 9 56
imp 55 57
imp 58 5
imp 50 59
imp 60 5
+ 11 1
= 62 21
imp 63 5
all 64
imp 65 5
imp 66 4
+ 21 1
= 68 11
imp 69 5
all 70
imp 71 5
= 1 56
imp 72 73
imp 74 5
imp 67 75
imp 76 5
v n8
* 78 9
+ 11 79
* 78 1
+ 0 81
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
all 87
imp 88 5
imp 77 89
imp 61 90
all 91
all 92
imp 42 93
imp 33 94
imp 20 95
all 96
all 97
all 98
all 99
all 100"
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
= 2 5
bot
imp 69 70
all 71
imp 72 70
all 73
= 25 5
imp 75 70
all 76
imp 77 70
s 17
+ 79 1
= 80 6
imp 81 70
all 82
imp 83 70
imp 78 84
all 85
all 86
= 1 0
imp 88 70
s 1
= 5 90
imp 91 70
all 92
imp 93 70
imp 89 94
all 95
imp 78 70
= 8 17
imp 98 70
all 99
imp 100 70
imp 97 101
all 102
all 103
v n3
* 105 5
+ 17 106
* 105 1
+ 17 108
= 107 109
imp 110 70
all 111
imp 112 70
imp 113 70
all 114
imp 115 70
all 116
all 117
v n4
+ 17 119
v n5
* 121 5
+ 120 122
+ 17 105
* 121 1
+ 124 125
= 123 126
imp 127 70
all 128
imp 129 70
imp 130 70
all 131
imp 132 70
+ 119 122
+ 105 125
= 134 135
imp 136 70
all 137
imp 138 70
imp 139 70
all 140
imp 141 70
imp 133 142
all 143
all 144
all 145
all 146
+ 105 122
+ 17 125
= 148 149
imp 150 70
all 151
imp 152 70
imp 153 70
all 154
imp 155 70
= 134 149
imp 157 70
all 158
imp 159 70
imp 160 70
all 161
imp 162 70
imp 156 163
imp 142 164
all 165
all 166
all 167
all 168
+ 119 17
+ 170 122
+ 105 17
+ 172 125
= 171 173
imp 174 70
all 175
imp 176 70
imp 177 70
all 178
imp 179 70
imp 142 180
all 181
all 182
all 183
all 184
* 119 5
+ 105 186
* 119 1
+ 17 188
= 187 189
imp 190 70
all 191
imp 192 70
imp 193 70
all 194
imp 195 70
+ 17 186
+ 105 188
= 197 198
imp 199 70
all 200
imp 201 70
imp 202 70
all 203
imp 204 70
imp 196 205
all 206
all 207
all 208
v n6
* 210 5
+ 121 211
* 210 1
+ 119 213
= 212 214
imp 215 70
all 216
imp 217 70
imp 218 70
all 219
imp 220 70
+ 121 105
+ 222 211
+ 170 213
= 223 224
imp 225 70
all 226
imp 227 70
imp 228 70
all 229
imp 230 70
+ 105 211
+ 17 213
= 232 233
imp 234 70
all 235
imp 236 70
imp 237 70
all 238
imp 239 70
imp 231 240
imp 221 241
all 242
all 243
all 244
all 245
all 246
+ 119 1
= 248 210
imp 249 70
all 250
imp 251 70
imp 252 70
v n8
* 254 5
+ 105 255
* 254 1
+ 17 257
= 256 258
imp 259 70
all 260
imp 261 70
imp 262 70
all 263
imp 264 70
hyp
v n9
* 267 5
+ 119 268
* 267 1
+ 17 270
= 269 271
imp 272 70
all 273
imp 274 70
imp 275 70
all 276
imp 277 70
= 17 1
= 1 5
+ 121 1
= 281 105
imp 282 70
all 283
imp 284 70
+ 105 1
= 286 121
imp 287 70
all 288
imp 289 70
= 25 119
imp 290 291
imp 285 88
imp 293 70
imp 292 294
mp 293 266 266
intro 296
intro 297
mp 295 266 298
intro 299
dne 300
imp 290 70
= 248 5
imp 303 70
all 304
imp 305 70
imp 306 70
= 8 119
imp 308 70
all 309
imp 310 70
imp 307 311
spec 103 17 266
spec 312 119 313
imp 252 290
imp 290 252
imp 316 70
imp 315 317
mp 316 266 266
intro 319
intro 320
mp 318 266 321
intro 322
dne 323
mp 290 324 266
mp 252 266 325
intro 326
mp 302 314 327
mp 285 301 328
refl 1
law 330
subst 280 1 0 329 331
+ 210 1
= 333 119
imp 334 70
all 335
imp 336 70
+ 105 5
= 338 121
imp 252 339
= 5 0
imp 337 341
imp 342 70
imp 340 343
mp 342 266 266
intro 345
intro 346
mp 344 266 347
intro 348
dne 349
= 281 5
imp 351 70
all 352
imp 353 70
imp 354 70
= 8 121
imp 356 70
all 357
imp 358 70
imp 355 359
spec 103 105 266
spec 360 121 361
mp 253 362 266
mp 337 350 363
subst 279 0 1 332 364
+ 17 268
= 366 271
imp 367 70
all 368
imp 369 70
imp 370 70
all 371
imp 372 70
spec 117 210 266
spec 373 5 374
subst 278 5 1 365 375
mp 265 266 376
intro 377
+ 222 255
+ 170 257
= 379 380
imp 381 70
all 382
imp 383 70
imp 384 70
all 385
imp 386 70
+ 121 255
+ 119 257
= 388 389
imp 390 70
all 391
imp 392 70
imp 393 70
all 394
imp 395 70
+ 210 268
+ 121 270
= 397 398
imp 399 70
all 400
imp 401 70
imp 402 70
all 403
imp 404 70
+ 210 119
+ 406 268
+ 121 17
+ 408 270
= 407 409
imp 410 70
all 411
imp 412 70
imp 413 70
all 414
imp 415 70
imp 416 278
imp 405 417
v n7
v n10
* 420 5
+ 419 421
* 420 1
+ 210 423
= 422 424
imp 425 70
all 426
imp 427 70
imp 428 70
all 429
imp 430 70
+ 419 105
+ 432 421
+ 210 17
+ 434 423
= 433 435
imp 436 70
all 437
imp 438 70
imp 439 70
all 440
imp 441 70
+ 105 421
+ 17 423
= 443 444
imp 445 70
all 446
imp 447 70
imp 448 70
all 449
imp 450 70
imp 442 451
imp 431 452
all 453
v n11
* 455 5
+ 254 456
* 455 1
+ 119 458
= 457 459
imp 460 70
all 461
imp 462 70
imp 463 70
all 464
imp 465 70
+ 254 105
+ 467 456
+ 170 458
= 468 469
imp 470 70
all 471
imp 472 70
imp 473 70
all 474
imp 475 70
+ 105 456
+ 17 458
= 477 478
imp 479 70
all 480
imp 481 70
imp 482 70
all 483
imp 484 70
imp 476 485
imp 466 486
all 487
all 488
v n12
* 490 5
+ 121 491
* 490 1
+ 119 493
= 492 494
imp 495 70
all 496
imp 497 70
imp 498 70
all 499
imp 500 70
+ 222 491
+ 170 493
= 502 503
imp 504 70
all 505
imp 506 70
imp 507 70
all 508
imp 509 70
+ 105 491
+ 17 493
= 511 512
imp 513 70
all 514
imp 515 70
imp 516 70
all 517
imp 518 70
imp 510 519
imp 501 520
all 521
all 522
all 523
spec 246 210 266
spec 524 105 525
spec 489 17 526
spec 454 5 527
spec 418 1 528
mp 396 529 266
= 407 271
imp 531 70
all 532
imp 533 70
imp 534 70
all 535
imp 536 70
= 1 338
mp 292 266 266
intro 539
intro 540
mp 295 266 541
intro 542
dne 543
mp 315 266 266
intro 545
intro 546
mp 318 266 547
intro 548
dne 549
mp 252 550 266
mp 290 544 551
refl 25
law 553
subst 538 25 119 552 554
+ 419 270
= 366 556
imp 557 70
all 558
imp 559 70
imp 560 70
all 561
imp 562 70
= 1 170
mp 340 266 266
intro 565
intro 566
mp 344 266 567
intro 568
dne 569
mp 252 570 266
refl 338
law 572
subst 564 338 121 571 573
subst 563 121 338 574 266
subst 537 119 25 555 575
mp 387 530 576
mp 265 266 577
intro 578
mp 253 378 579
intro 580
dne 581
intro 582
intro 583
gen 584
gen 585
intro 586
intro 587
intro 588
gen 589
gen 590
gen 591
gen 592
gen 593
intro 594
+ 119 105
+ 596 211
= 597 224
imp 598 70
all 599
imp 600 70
imp 601 70
all 602
imp 603 70
* 419 5
+ 120 605
* 419 1
+ 124 607
= 606 608
imp 609 70
all 610
imp 611 70
imp 612 70
all 613
imp 614 70
+ 119 605
+ 105 607
= 616 617
imp 618 70
all 619
imp 620 70
imp 621 70
all 622
imp 623 70
imp 615 624
+ 17 121
+ 626 255
+ 124 257
= 627 628
imp 629 70
all 630
imp 631 70
imp 632 70
all 633
imp 634 70
+ 105 257
= 388 636
imp 637 70
all 638
imp 639 70
imp 640 70
all 641
imp 642 70
imp 635 643
all 644
+ 120 268
+ 124 270
= 646 647
imp 648 70
all 649
imp 650 70
imp 651 70
all 652
imp 653 70
+ 105 270
= 269 655
imp 656 70
all 657
imp 658 70
imp 659 70
all 660
imp 661 70
imp 654 662
all 663
all 664
spec 146 119 266
spec 665 5 666
spec 645 1 667
spec 625 17 668
+ 222 213
= 597 670
imp 671 70
all 672
imp 673 70
imp 674 70
all 675
imp 676 70
+ 121 119
+ 678 605
+ 406 607
= 679 680
imp 681 70
all 682
imp 683 70
imp 684 70
all 685
imp 686 70
+ 406 605
+ 17 607
= 688 689
imp 690 70
all 691
imp 692 70
imp 693 70
all 694
imp 695 70
= 679 689
imp 697 70
all 698
imp 699 70
imp 700 70
all 701
imp 702 70
imp 696 703
imp 687 704
+ 210 121
+ 706 255
= 707 636
imp 708 70
all 709
imp 710 70
imp 711 70
all 712
imp 713 70
= 707 258
imp 715 70
all 716
imp 717 70
imp 718 70
all 719
imp 720 70
imp 265 721
imp 714 722
all 723
+ 105 268
= 725 271
imp 726 70
all 727
imp 728 70
imp 729 70
all 730
imp 731 70
imp 732 278
imp 662 733
all 734
all 735
spec 168 119 266
spec 736 18 737
spec 724 338 738
spec 705 25 739
+ 119 211
+ 121 213
= 741 742
imp 743 70
all 744
imp 745 70
imp 746 70
all 747
imp 748 70
+ 121 605
+ 210 607
= 750 751
imp 752 70
all 753
imp 754 70
imp 755 70
all 756
imp 757 70
+ 408 605
+ 434 607
= 759 760
imp 761 70
all 762
imp 763 70
imp 764 70
all 765
imp 766 70
imp 758 767
+ 210 255
= 769 636
imp 770 70
all 771
imp 772 70
imp 773 70
all 774
imp 775 70
+ 434 255
+ 172 257
= 777 778
imp 779 70
all 780
imp 781 70
imp 782 70
all 783
imp 784 70
imp 776 785
all 786
+ 170 268
+ 172 270
= 788 789
imp 790 70
all 791
imp 792 70
imp 793 70
all 794
imp 795 70
imp 662 796
all 797
all 798
spec 184 119 266
spec 799 17 800
spec 787 105 801
spec 768 5 802
+ 210 605
= 804 689
imp 805 70
all 806
imp 807 70
imp 808 70
all 809
imp 810 70
+ 17 605
= 812 751
imp 813 70
all 814
imp 815 70
imp 816 70
all 817
imp 818 70
imp 811 819
+ 17 255
= 821 636
imp 822 70
all 823
imp 824 70
imp 825 70
all 826
imp 827 70
imp 265 828
all 829
spec 208 119 266
spec 830 105 831
spec 820 17 832
mp 221 833 266
mp 749 803 834
mp 677 740 835
mp 231 836 266
mp 604 669 837
intro 838
intro 839
gen 840
gen 841
gen 842
gen 843
gen 844
mp 247 595 845
intro 846
+ 119 125
= 148 848
imp 849 70
all 850
imp 851 70
imp 852 70
all 853
imp 854 70
spec 747 1 266
= 189 187
spec 850 5 266
* 121 17
+ 119 859
= 1 860
refl 187
law 862
subst 861 187 189 266 863
mp 857 858 864
intro 865
mp 852 856 866
intro 867
mp 749 266 868
intro 869
gen 870
mp 192 266 871
intro 872
dne 873
mp 855 266 874
intro 875
gen 876
mp 195 266 877
intro 878
dne 879
intro 880
gen 881
gen 882
gen 883
mp 209 847 884
intro 885
+ 596 213
= 223 887
imp 888 70
all 889
imp 890 70
imp 891 70
all 892
imp 893 70
+ 678 607
= 688 895
imp 896 70
all 897
imp 898 70
imp 899 70
all 900
imp 901 70
* 210 17
+ 222 903
= 904 887
imp 905 70
all 906
imp 907 70
spec 900 5 266
spec 906 1 266
= 904 1
+ 134 17
+ 121 903
+ 913 105
= 914 1
+ 135 17
+ 741 105
= 917 1
* 1 121
+ 919 124
= 1 597
= 597 1
+ 124 919
+ 105 119
* 5 210
+ 924 925
= 926 1
+ 919 105
+ 17 928
+ 925 1
+ 105 930
+ 925 286
= 931 932
+ 119 8
+ 5 248
= 934 935
all 936
spec 34 17 266
spec 937 919 938
spec 933 105 939
+ 105 919
+ 17 941
+ 119 925
+ 105 943
= 944 286
+ 1 119
= 248 946
spec 15 105 266
spec 947 919 948
refl 942
law 950
subst 945 941 928 949 951
+ 924 1
+ 105 248
= 953 954
+ 119 5
+ 956 1
= 957 934
all 958
spec 23 17 266
spec 959 105 960
spec 955 919 961
subst 927 942 929 952 962
subst 927 929 920 940 963
+ 924 211
= 965 953
* 1 210
= 213 967
spec 59 121 266
spec 968 1 969
refl 126
law 971
subst 966 125 919 970 972
+ 1 211
= 597 974
spec 947 17 948
refl 173
law 977
subst 975 172 124 976 978
subst 922 126 923 973 979
subst 922 923 920 964 980
subst 921 173 920 981 978
+ 928 17
+ 925 119
+ 984 105
= 985 1
+ 919 172
+ 925 596
= 988 930
refl 987
law 990
subst 989 172 124 976 991
+ 984 1
+ 925 248
= 993 994
* 17 419
+ 996 5
+ 997 1
+ 996 8
= 998 999
all 1000
spec 23 919 266
spec 1001 105 1002
spec 995 17 1003
subst 986 987 920 992 1004
+ 1 105
= 917 1006
= 741 1
= 741 248
refl 135
law 1010
subst 1009 125 919 970 1011
subst 1008 941 928 949 1012
refl 916
law 1014
subst 1007 135 928 1013 1015
subst 918 983 920 1005 1016
subst 918 920 173 982 1017
= 914 1006
refl 912
law 1020
subst 1019 134 135 266 1021
subst 915 916 173 1018 1022
* 5 121
+ 1024 120
= 1 914
+ 1024 119
+ 1027 17
* 17 210
+ 1029 121
+ 1030 105
= 1031 1
+ 1024 170
+ 1029 222
+ 1029 1
= 1034 1035
+ 1 121
= 281 1037
spec 15 119 266
spec 1038 17 1039
refl 1033
law 1041
subst 1036 170 120 1040 1042
+ 1030 1
+ 1029 281
= 1044 1045
* 105 419
+ 1047 5
+ 1048 1
+ 1047 8
= 1049 1050
all 1051
spec 23 1024 266
spec 1052 119 1053
spec 1046 17 1054
subst 1032 1033 1025 1043 1055
= 913 1
+ 119 1024
spec 1038 1024 1039
= 913 281
spec 968 5 969
refl 134
law 1062
subst 1060 122 1024 1061 1063
subst 1057 1058 1027 1059 1064
subst 1019 134 1027 1065 1021
subst 915 1028 1025 1056 1066
subst 1026 912 1025 1067 1021
+ 120 1024
+ 105 121
+ 1070 1029
= 1071 1
+ 17 1027
+ 105 1035
+ 1029 286
= 1074 1075
spec 937 1024 938
spec 1076 119 1077
+ 17 1058
+ 121 1029
+ 105 1080
= 1081 286
refl 1079
law 1083
subst 1082 1058 1027 1059 1084
+ 1070 1
+ 105 281
= 1086 1087
spec 959 119 960
spec 1088 1024 1089
subst 1072 1079 1073 1085 1090
subst 1072 1073 1025 1078 1091
+ 1070 903
= 1093 1086
refl 123
law 1095
subst 1094 122 1024 1061 1096
+ 1 903
= 904 1098
refl 171
law 1100
subst 1099 170 120 1040 1101
subst 911 123 1069 1097 1102
subst 911 1069 1025 1092 1103
subst 911 1025 912 1068 1104
subst 911 912 173 1023 1105
mp 174 910 1106
intro 1107
mp 908 909 1108
intro 1109
mp 902 266 1110
intro 1111
gen 1112
mp 138 266 1113
intro 1114
dne 1115
mp 894 266 1116
intro 1117
gen 1118
mp 141 266 1119
intro 1120
dne 1121
intro 1122
gen 1123
gen 1124
gen 1125
gen 1126
mp 185 886 1127
intro 1128
+ 105 213
= 212 1130
imp 1131 70
all 1132
imp 1133 70
imp 1134 70
all 1135
imp 1136 70
+ 119 607
= 804 1138
imp 1139 70
all 1140
imp 1141 70
imp 1142 70
all 1143
imp 1144 70
= 750 1138
imp 1146 70
all 1147
imp 1148 70
imp 1149 70
all 1150
+ 419 255
+ 121 257
= 1152 1153
imp 1154 70
all 1155
imp 1156 70
imp 1157 70
all 1158
imp 1159 70
+ 254 268
+ 210 270
= 1161 1162
imp 1163 70
all 1164
imp 1165 70
imp 1166 70
all 1167
imp 1168 70
* 254 170
+ 419 1170
= 1171 1153
imp 1172 70
all 1173
imp 1174 70
spec 1167 338 266
* 419 338
+ 210 1177
* 419 25
+ 119 1179
= 1178 1180
spec 1173 25 266
= 1171 1
* 419 105
+ 210 1184
+ 1185 605
* 254 119
+ 419 1187
* 254 17
+ 1188 1189
= 1190 1
* 419 17
+ 121 1192
+ 1193 605
* 254 105
+ 210 1195
+ 1196 1189
= 1197 1
+ 750 1192
+ 210 1189
+ 1200 1195
= 1201 1
+ 1138 1192
+ 388 1195
= 1204 1
* 1 419
+ 996 119
+ 1206 1207
* 254 338
+ 121 1209
= 1 1210
= 1210 1
+ 1206 996
+ 119 1213
* 5 254
* 105 254
+ 1215 1216
+ 121 1217
= 1218 1
+ 119 996
+ 1206 1220
+ 121 1216
+ 1215 1222
+ 1215 1
= 1223 1224
spec 1038 996 1039
refl 1221
law 1227
subst 1225 1220 1207 1226 1228
+ 121 1224
+ 1215 281
= 1230 1231
+ 210 8
+ 5 333
= 1233 1234
all 1235
spec 34 119 266
spec 1236 1206 1237
spec 1232 996 1238
subst 1219 1221 1208 1229 1239
= 1210 281
= 1209 1
* 419 42
+ 5 105
* 254 1244
= 1245 1
+ 607 1192
+ 255 1195
= 1248 1
+ 1206 1192
+ 1215 1195
= 1251 1224
* 1 254
= 257 1253
spec 59 419 266
spec 1254 17 1255
refl 1250
law 1257
subst 1252 1192 996 1256 1258
+ 1 1195
= 1248 1260
spec 1254 1 1255
refl 1247
law 1263
subst 1261 607 1206 1262 1264
subst 1249 1250 1213 1259 1265
* 254 8
+ 255 257
= 1267 1268
* 267 8
+ 268 270
= 1270 1271
all 1272
spec 67 419 266
spec 1273 1 1274
spec 1269 17 1275
subst 1246 1247 1213 1266 1276
= 1209 257
= 286 1006
spec 15 17 266
spec 1279 1 1280
refl 1179
law 1282
subst 1278 25 42 1281 1283
subst 1242 1243 1213 1277 1284
refl 1180
law 1286
subst 1241 1179 1213 1285 1287
subst 1212 1214 1208 1240 1288
subst 1211 1180 1208 1289 1287
+ 1206 119
+ 1291 996
+ 1215 121
+ 1293 1216
= 1294 1
+ 1293 1
= 1296 1231
* 17 267
+ 1298 5
+ 1299 1
+ 1298 8
= 1300 1301
all 1302
spec 23 1206 266
spec 1303 119 1304
spec 1297 996 1305
subst 1295 1221 1208 1229 1306
+ 1291 1192
+ 1293 1195
= 1309 1296
refl 1308
law 1311
subst 1310 1192 996 1256 1312
= 1204 1260
= 388 1
+ 119 1206
spec 1038 1206 1039
= 388 281
refl 1138
law 1319
subst 1318 607 1206 1262 1320
subst 1315 1316 1291 1317 1321
refl 1203
law 1323
subst 1314 1138 1291 1322 1324
subst 1205 1308 1292 1313 1325
subst 1205 1292 1208 1307 1326
subst 1205 1208 1180 1290 1327
= 1201 1260
refl 1199
law 1330
subst 1329 750 1138 266 1331
subst 1202 1203 1180 1328 1332
* 5 419
+ 996 121
+ 1334 1335
= 1 1201
+ 1334 121
+ 1338 996
* 17 254
+ 1340 210
+ 1341 1216
= 1342 1
+ 121 996
+ 1334 1344
+ 210 1216
+ 1340 1346
+ 1340 1
= 1347 1348
+ 1 210
= 333 1350
spec 15 121 266
spec 1351 996 1352
refl 1345
law 1354
subst 1349 1344 1335 1353 1355
+ 1341 1
+ 1340 333
= 1357 1358
* 105 267
+ 1360 5
+ 1361 1
+ 1360 8
= 1362 1363
all 1364
spec 23 1334 266
spec 1365 121 1366
spec 1359 996 1367
subst 1343 1345 1336 1356 1368
+ 1338 1192
+ 1341 1195
= 1371 1357
refl 1370
law 1373
subst 1372 1192 996 1256 1374
= 1200 1
+ 121 1334
spec 1351 1334 1352
= 1200 333
spec 1254 5 1255
refl 750
law 1381
subst 1379 605 1334 1380 1382
subst 1376 1377 1338 1378 1383
subst 1329 750 1338 1384 1331
subst 1202 1370 1339 1375 1385
subst 1202 1339 1336 1369 1386
subst 1337 1199 1336 1387 1331
+ 1335 1334
+ 1216 210
+ 1390 1340
= 1391 1
+ 996 1338
+ 1216 1348
+ 1216 1
+ 1340 1395
= 1394 1396
* 119 267
+ 1398 8
+ 1398 1
+ 5 1400
= 1399 1401
all 1402
spec 34 996 266
spec 1403 1334 1404
spec 1397 121 1405
+ 996 1377
+ 210 1340
+ 1216 1408
= 1409 1395
refl 1407
law 1411
subst 1410 1377 1338 1378 1412
+ 1390 1
+ 1216 333
= 1414 1415
+ 1398 5
+ 1417 1
= 1418 1399
all 1419
spec 23 996 266
spec 1420 121 1421
spec 1416 1334 1422
subst 1392 1407 1393 1413 1423
subst 1392 1393 1336 1406 1424
+ 1335 605
+ 1390 1189
= 1427 1414
refl 1426
law 1429
subst 1428 605 1334 1380 1430
+ 1 1189
= 1197 1432
= 1196 1
= 1196 333
refl 1193
law 1436
subst 1435 1192 996 1256 1437
subst 1434 1344 1335 1353 1438
refl 1194
law 1440
subst 1433 1193 1335 1439 1441
subst 1198 1426 1389 1431 1442
subst 1198 1389 1336 1425 1443
subst 1198 1336 1199 1388 1444
subst 1198 1199 1180 1333 1445
= 1190 1432
refl 1186
law 1448
subst 1447 1185 1193 266 1449
subst 1191 1194 1180 1446 1450
+ 1047 210
+ 1334 1452
= 1 1190
+ 1452 1334
* 119 254
+ 1456 419
+ 1457 1340
= 1458 1
+ 1334 210
+ 1047 1460
+ 1456 1348
+ 1456 1
+ 1340 1463
= 1462 1464
* 121 267
+ 1466 8
+ 1466 1
+ 5 1468
= 1467 1469
all 1470
spec 34 1047 266
spec 1471 1334 1472
spec 1465 210 1473
+ 210 1334
+ 1047 1475
+ 419 1340
+ 1456 1477
= 1478 1463
+ 419 1
+ 1 419
= 1480 1481
spec 15 210 266
spec 1482 1334 1483
refl 1476
law 1485
subst 1479 1475 1460 1484 1486
+ 1457 1
+ 1456 1480
= 1488 1489
+ 1466 5
+ 1491 1
= 1492 1467
all 1493
spec 23 1047 266
spec 1494 210 1495
spec 1490 1334 1496
subst 1459 1476 1461 1487 1497
subst 1459 1461 1453 1474 1498
+ 1452 605
+ 1457 1189
= 1501 1488
refl 1500
law 1503
subst 1502 605 1334 1380 1504
= 1188 1
+ 210 1047
spec 1482 1047 1483
= 1188 1480
spec 1254 105 1255
refl 1185
law 1511
subst 1509 1184 1047 1510 1512
subst 1506 1507 1452 1508 1513
subst 1447 1185 1452 1514 1449
subst 1191 1500 1455 1505 1515
subst 1191 1455 1453 1499 1516
subst 1454 1186 1453 1517 1449
+ 1334 1047
+ 210 1519
+ 1340 1456
+ 419 1521
= 1522 1
+ 1334 1507
+ 419 1456
+ 1340 1525
= 1526 1348
refl 1524
law 1528
subst 1527 1507 1452 1508 1529
+ 419 1348
+ 1340 1480
= 1531 1532
+ 254 8
+ 254 1
+ 5 1535
= 1534 1536
all 1537
spec 34 210 266
spec 1538 1334 1539
spec 1533 1047 1540
subst 1523 1524 1453 1530 1541
= 1171 1480
= 1170 1
* 419 1244
* 254 120
= 1546 1
+ 605 1184
+ 1189 1187
= 1549 1
+ 1334 1184
+ 1340 1187
= 1552 1348
refl 1551
law 1554
subst 1553 1184 1047 1510 1555
+ 1 1187
= 1549 1557
refl 1548
law 1559
subst 1558 605 1334 1380 1560
subst 1550 1551 1519 1556 1561
* 254 25
+ 1189 257
= 1563 1564
spec 1273 5 1274
spec 1565 105 1566
subst 1547 1548 1519 1562 1567
= 1170 257
spec 947 5 948
refl 1177
law 1571
subst 1569 338 1244 1570 1572
subst 1544 1545 1519 1568 1573
refl 1178
law 1575
subst 1543 1177 1519 1574 1576
subst 1183 1520 1453 1542 1577
subst 1183 1453 1186 1518 1578
subst 1183 1186 1180 1451 1579
mp 1181 1182 1580
intro 1581
mp 1175 1176 1582
intro 1583
mp 1169 266 1584
intro 1585
gen 1586
mp 1148 266 1587
intro 1588
dne 1589
mp 1160 266 1590
intro 1591
gen 1592
mp 1151 266 1593
intro 1594
dne 1595
mp 1145 266 1596
intro 1597
gen 1598
mp 138 266 1599
intro 1600
dne 1601
mp 1137 266 1602
intro 1603
gen 1604
mp 141 266 1605
intro 1606
dne 1607
intro 1608
intro 1609
gen 1610
gen 1611
gen 1612
gen 1613
mp 169 1129 1614
intro 1615
+ 121 607
= 804 1617
imp 1618 70
all 1619
imp 1620 70
imp 1621 70
all 1622
imp 1623 70
= 913 214
imp 1625 70
all 1626
imp 1627 70
spec 1622 5 266
spec 1626 1 266
+ 17 134
+ 17 135
= 1631 1632
+ 1 913
+ 1 741
= 1634 1635
= 913 741
imp 1636 1637
+ 1 1185
= 1639 13
= 1185 5
imp 1640 1641
all 1642
spec 46 134 266
spec 1643 135 1644
spec 1638 17 1645
+ 105 913
= 1647 1
= 1093 1
= 965 1
+ 105 741
= 1 1651
= 1651 1
= 1651 286
refl 1632
law 1655
subst 1654 135 928 1013 1656
subst 1653 929 920 940 1657
subst 1652 1632 920 1658 1656
subst 1650 923 920 964 973
subst 1650 920 1632 1659 1660
subst 1649 126 1632 1661 266
= 1 1093
subst 1649 1069 1025 1092 1097
subst 1663 123 1025 1664 1096
= 1647 286
refl 1631
law 1667
subst 1666 134 1027 1065 1668
subst 1648 1073 1025 1078 1669
subst 1648 1025 123 1665 1670
subst 1648 123 1632 1662 1671
mp 1633 1646 1672
mp 136 1630 1673
intro 1674
mp 1628 1629 1675
intro 1676
mp 1624 266 1677
intro 1678
gen 1679
mp 129 266 1680
intro 1681
dne 1682
mp 221 266 1683
intro 1684
gen 1685
mp 132 266 1686
intro 1687
dne 1688
intro 1689
gen 1690
gen 1691
gen 1692
gen 1693
mp 147 1616 1694
intro 1695
* 17 0
+ 5 1697
+ 5 63
= 1698 1699
imp 1700 70
all 1701
imp 1702 70
spec 114 0 266
* 5 0
+ 1 1705
= 1706 1706
spec 1701 0 266
refl 1706
law 1709
mp 1707 1708 1710
intro 1711
mp 1703 1704 1712
intro 1713
gen 1714
gen 1715
mp 118 1696 1716
intro 1717
= 80 5
imp 1719 70
all 1720
imp 1721 70
imp 1722 70
= 8 79
imp 1724 70
all 1725
imp 1726 70
imp 1723 1727
all 1728
imp 103 1729
all 1730
imp 73 70
= 8 0
imp 1733 70
all 1734
imp 1735 70
imp 1732 1736
all 1737
ind 103
spec 73 1 266
mp 73 266 1740
intro 1741
dne 1742
intro 1743
gen 1744
mp 1738 1739 1745
spec 95 1 266
mp 89 1747 266
s 105
= 25 1749
imp 1750 70
all 1751
imp 1752 70
s 119
= 8 1754
imp 1755 70
all 1756
imp 1757 70
= 1 17
refl 5
law 1760
subst 1759 5 90 266 1761
= 8 105
imp 1763 70
all 1764
imp 1765 70
spec 86 1 266
spec 85 17 1767
= 286 5
imp 1769 70
all 1770
imp 1771 70
imp 1772 70
spec 312 1 266
+ 1749 1
= 1775 17
imp 1776 70
all 1777
imp 1778 70
+ 1754 1
= 1780 5
imp 1781 70
all 1782
imp 1783 70
= 1780 6
imp 1785 70
all 1786
imp 1787 70
imp 306 1788
spec 86 17 266
spec 1789 1 1790
mp 1772 1791 266
subst 1784 90 5 1762 1792
mp 1779 266 1793
intro 1794
mp 1773 1774 1795
mp 1766 1768 1796
subst 1758 90 5 1762 1797
mp 1753 266 1798
intro 1799
gen 1800
mp 93 1748 1801
intro 1802
dne 1803
mp 1727 266 1804
intro 1805
= 8 1749
imp 1807 70
all 1808
imp 1809 70
subst 280 1 0 266 331
spec 73 6 266
subst 1810 0 1 1811 1812
mp 1727 266 1813
intro 1814
mp 89 1806 1815
intro 1816
dne 1817
intro 1818
gen 1819
intro 1820
gen 1821
mp 1731 1746 1822
mp 104 1718 1823
intro 1824
= 90 0
imp 1826 70
= 6 90
imp 1828 70
all 1829
imp 1830 70
imp 1827 1831
imp 95 1832
all 1833
= 0 0
imp 1835 70
= 0 90
imp 1837 70
all 1838
imp 1839 70
imp 1836 1840
ind 95
refl 0
law 1843
mp 1835 266 1844
intro 1845
dne 1846
intro 1847
mp 1841 1842 1848
= 90 90
spec 1829 1 266
refl 90
law 1852
mp 1850 1851 1853
intro 1854
intro 1855
intro 1856
gen 1857
mp 1834 1849 1858
mp 96 1825 1859
intro 1860
= 1775 79
imp 1862 70
all 1863
imp 1864 70
spec 1863 1 266
+ 1749 5
= 1867 90
subst 538 25 5 266 554
subst 1759 5 25 1869 1761
= 1867 1
s 0
+ 1872 42
s 25
s 338
= 1 1875
= 1875 1
+ 42 1872
+ 1244 1872
= 1879 1
+ 1872 17
+ 1 1881
+ 1872 1
+ 5 1883
+ 1872 8
= 1884 1885
spec 34 1 266
spec 33 1872 1887
spec 1886 17 1888
+ 17 1872
+ 1 1890
+ 105 1872
+ 5 1892
= 1893 8
spec 1279 1872 1280
refl 1891
law 1896
subst 1894 1890 1881 1895 1897
+ 1244 1
+ 5 286
= 1899 1900
spec 23 1 266
spec 22 17 1902
spec 1901 1872 1903
subst 1880 1891 1882 1898 1904
subst 1880 1882 1873 1889 1905
s 42
= 1 1879
+ 42 0
s 1909
+ 1244 0
s 1911
= 1912 90
add0 42
law 1914
refl 1910
law 1916
subst 1913 1909 42 1915 1917
addS 42 0
law 1919
subst 1880 1910 1907 1918 1920
refl 1878
law 1922
subst 1908 1878 1907 1921 1923
= 1875 90
refl 1874
law 1926
subst 1925 25 42 1281 1927
subst 1877 1907 1878 1924 1928
subst 1877 1878 1873 1906 1929
subst 1876 1874 1873 1930 1927
+ 1881 1
+ 1872 105
+ 1933 5
= 1934 1
+ 1872 25
+ 1872 338
= 1937 1883
refl 1936
law 1939
subst 1938 25 42 1281 1940
+ 1933 1
+ 1872 286
= 1942 1943
+ 1872 5
+ 1945 1
= 1946 1885
all 1947
spec 23 1872 266
spec 1948 17 1949
spec 1944 1 1950
subst 1935 1936 1873 1941 1951
= 1867 13
= 1749 1
= 1 1892
= 1892 1
+ 17 0
s 1957
+ 105 0
s 1959
= 1960 90
add0 17
law 1962
refl 1958
law 1964
subst 1961 1957 17 1963 1965
addS 17 0
law 1967
subst 1956 1958 79 1966 1968
refl 1890
law 1970
subst 1955 1890 79 1969 1971
subst 1954 1890 1881 1895 1972
refl 80
law 1974
subst 1953 79 1881 1973 1975
subst 1871 1932 1873 1952 1976
subst 1871 1873 1874 1931 1977
subst 1868 25 5 1870 1978
mp 81 1866 1979
intro 1980
mp 1865 266 1981
intro 1982
gen 1983
mp 77 266 1984
intro 1985
dne 1986
intro 1987
gen 1988
gen 1989
mp 87 1861 1990
intro 1991
spec 71 1 266
spec 3 1 266
mp 3 1993 1994
intro 1995
gen 1996
mp 74 1992 1997
intro 1998
+ 5 90
* 17 2000
* 17 90
+ 62 2002
= 2001 2003
imp 65 2004
all 2005
+ 1 0
* 5 2007
+ 52 1705
= 2008 2009
ind 65
+ 5 0
* 17 2012
= 2013 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2017 2018
= 1 1697
mul0 5
law 2021
refl 1705
law 2023
subst 2020 1705 0 2022 2024
refl 2016
law 2026
subst 2019 0 1705 2025 2027
= 1 2017
add0 52
law 2030
subst 2029 2016 52 2031 2027
subst 2015 2016 2009 2028 2032
= 2013 63
add0 1
law 2035
refl 2008
law 2037
subst 2034 2007 1 2036 2038
subst 2014 52 2009 2033 2039
mp 2010 2011 2040
+ 17 6
* 105 2042
= 2043 1
* 17 9
s 18
* 105 2046
= 2047 1
+ 61 17
* 105 18
+ 2050 105
= 2051 1
+ 64 17
* 105 17
+ 2054 106
+ 2055 105
= 2056 1
+ 63 17
+ 62 2058
+ 106 105
+ 2054 2060
+ 2054 1
= 2061 2062
* 105 6
= 1 2064
mulS 17 1
law 2066
refl 2002
law 2068
subst 2065 2002 2058 2067 2069
refl 2059
law 2071
subst 2063 2058 2002 2070 2072
+ 2055 1
+ 106 1
+ 2054 2075
= 2074 2076
* 119 105
+ 2078 5
+ 2079 1
+ 2078 8
= 2080 2081
all 2082
spec 23 62 266
spec 2083 63 2084
spec 2077 17 2085
subst 2057 2059 2003 2073 2086
= 2051 1006
refl 2049
law 2089
subst 2088 61 64 266 2090
subst 2052 2053 2003 2087 2091
mulS 17 8
law 2093
subst 2048 2049 2003 2092 2094
= 2043 108
addS 5 1
law 2097
refl 2001
law 2099
subst 2096 2000 9 2098 2100
subst 2044 2045 2003 2095 2101
intro 2102
gen 2103
mp 2006 2041 2104
gen 2105
gen 2106
mp 68 1999 2107
intro 2108
* 5 90
* 90 5
= 2110 2111
imp 58 2112
all 2113
* 1 0
= 2115 48
ind 58
= 1705 1
* 0 5
= 1 2119
spec 49 1 266
refl 48
law 2122
subst 2120 48 0 2121 2123
mul0 1
law 2125
subst 2118 0 48 2124 2126
mp 2116 2117 2127
* 17 6
= 2129 1
+ 52 5
+ 62 17
= 2132 1
+ 57 5
* 6 17
= 1 2135
spec 55 1 266
spec 54 5 2137
refl 2111
law 2139
subst 2136 2111 2134 2138 2140
= 2132 42
refl 2131
law 2143
subst 2142 52 57 266 2144
subst 2133 2134 2111 2141 2145
mulS 5 1
law 2147
subst 2130 2131 2111 2146 2148
intro 2149
gen 2150
mp 2114 2128 2151
gen 2152
mp 60 2109 2153
intro 2154
* 6 90
+ 2110 90
= 2156 2157
imp 54 2158
all 2159
* 90 0
+ 2115 0
= 2161 2162
ind 54
* 6 0
= 2165 1
= 0 1
+ 1705 0
= 1 2168
add0 2115
law 2170
refl 2162
law 2172
subst 2169 2162 2115 2171 2173
= 1 1705
refl 2115
law 2176
subst 2175 2115 0 2126 2177
subst 2167 2115 2162 2174 2178
mul0 90
law 2180
subst 2166 0 2162 2179 2181
mp 2163 2164 2182
* 79 6
= 2184 1
+ 51 6
* 79 5
+ 2187 79
= 2188 1
+ 53 6
+ 62 5
+ 2191 79
= 2192 1
+ 53 5
s 2194
+ 2191 17
s 2196
= 2197 1
+ 2131 1
s 2199
+ 2132 5
s 2201
= 2202 1
+ 2131 90
+ 2132 6
+ 1 6
= 2205 2206
= 1 2129
refl 2110
law 2209
subst 2208 2110 2131 2148 2210
refl 2204
law 2212
subst 2207 2131 2110 2211 2213
= 1 2205
addS 2131 1
law 2216
subst 2215 2204 2200 2217 2213
subst 2203 2204 2157 2214 2218
= 2197 90
+ 2191 1
+ 2018 5
= 2221 2222
+ 2054 5
+ 2224 1
+ 2062 5
= 2225 2226
all 2227
spec 29 52 266
spec 2228 1 2229
spec 2223 5 2230
refl 2195
law 2232
subst 2220 2194 2199 2231 2233
subst 2198 2200 2157 2219 2234
addS 53 5
law 2236
subst 2193 2195 2157 2235 2237
+ 1 79
= 2188 2239
refl 2186
law 2241
subst 2240 51 53 266 2242
subst 2189 2190 2157 2238 2243
mulS 6 1
law 2245
subst 2185 2186 2157 2244 2246
intro 2247
gen 2248
mp 2160 2183 2249
gen 2250
mp 56 2155 2251
intro 2252
* 0 90
= 2254 0
imp 49 2255
all 2256
* 0 0
= 2258 0
ind 49
mul0 0
law 2261
mp 2259 2260 2262
* 0 6
= 2264 1
+ 48 0
+ 2119 0
= 2267 1
add0 48
law 2269
subst 2268 48 0 266 2270
mulS 0 1
law 2272
subst 2265 2266 0 2271 2273
intro 2274
gen 2275
mp 2257 2263 2276
mp 50 2253 2277
intro 2278
= 286 25
= 105 17
imp 2280 2281
= 248 8
= 119 5
imp 2283 2284
all 2285
spec 40 17 266
spec 2286 5 2287
spec 2282 1 2288
= 338 1
= 1244 1
spec 15 1 266
spec 14 5 2292
subst 2291 13 8 2293 266
subst 2290 42 8 2294 1281
mp 36 2289 2295
intro 2296
gen 2297
gen 2298
gen 2299
mp 47 2279 2300
intro 2301
+ 17 90
= 2303 2000
imp 2304 37
imp 38 2305
all 2306
= 2012 2007
= 5 1
imp 2308 2309
ind 38
= 1957 1
subst 2312 2007 1 2036 266
= 1 1957
add0 5
law 2315
refl 2012
law 2317
subst 2314 2012 5 2316 2318
subst 279 2012 1 2313 2319
intro 2320
mp 2310 2311 2321
= 1874 9
inj 25 8
law 2324
+ 105 6
= 2326 1
subst 2327 2000 9 2098 266
= 1 2326
addS 17 1
law 2330
refl 2303
law 2332
subst 2329 2303 1874 2331 2333
subst 1877 2303 9 2328 2334
mp 2323 2325 2335
mp 36 266 2336
intro 2337
intro 2338
gen 2339
mp 2307 2322 2340
gen 2341
gen 2342
mp 41 2302 2343
intro 2344
+ 105 18
= 2346 1
+ 172 5
= 2348 1
+ 5 17
+ 2350 1
+ 124 1
+ 17 286
= 2352 2353
+ 338 1
+ 105 8
= 2355 2356
all 2357
spec 23 5 266
spec 2358 17 2359
spec 2354 1 2360
= 2348 13
spec 1279 5 1280
refl 19
law 2364
subst 2362 18 2350 2363 2365
subst 2349 2351 31 2361 2366
= 1 2348
+ 172 1
+ 105 25
= 2369 2370
spec 959 5 960
spec 2371 1 2372
subst 2368 19 20 2373 2365
subst 2347 19 31 2367 2374
gen 2375
gen 2376
gen 2377
mp 35 2345 2378
intro 2379
+ 17 13
+ 338 17
= 1 2382
spec 959 1 960
spec 2357 5 2384
refl 26
law 2386
subst 2383 26 2381 2385 2387
= 2346 286
= 25 42
spec 15 5 266
spec 2390 1 2391
refl 20
law 2393
subst 2389 8 13 2392 2394
subst 2347 2381 26 2388 2395
subst 2349 20 26 2396 2373
gen 2397
gen 2398
gen 2399
mp 30 2380 2400
intro 2401
+ 18 90
+ 17 2000
= 2403 2404
imp 21 2405
all 2406
+ 8 0
+ 5 2007
= 2408 2409
ind 21
+ 18 0
= 2412 1
= 18 25
= 1 2012
refl 2007
law 2416
subst 2415 2007 1 2036 2417
refl 8
law 2419
subst 2414 1 2007 2418 2420
add0 8
law 2422
subst 2413 8 2409 2421 2423
mp 2410 2411 2424
+ 172 6
= 2426 1
s 19
s 2348
= 2429 1
s 20
s 2346
= 2432 1
+ 17 9
+ 105 2046
= 2435 286
= 1 2042
refl 2000
law 2438
subst 2437 2000 9 2098 2439
refl 2434
law 2441
subst 2436 9 2000 2440 2442
= 1 2435
addS 17 8
law 2445
subst 2444 2434 2431 2446 2442
subst 2433 2434 2404 2443 2447
= 2429 90
refl 2428
law 2450
subst 2449 19 20 266 2451
subst 2430 2431 2404 2448 2452
addS 18 1
law 2454
subst 2427 2428 2404 2453 2455
intro 2456
gen 2457
mp 2407 2425 2458
gen 2459
gen 2460
mp 24 2402 2461
intro 2462
+ 90 5
= 2000 2464
imp 14 2465
all 2466
= 2007 2
ind 14
= 2012 1
+ 0 5
= 1 2471
refl 2
law 2473
subst 2472 2 1 1994 2474
subst 2470 1 2 2475 2036
mp 2468 2469 2476
= 2042 1
= 2046 1
s 13
+ 6 17
= 1 2481
spec 11 1 266
spec 10 5 2483
refl 2464
law 2485
subst 2482 2464 2480 2484 2486
= 2046 90
refl 9
law 2489
subst 2488 8 13 266 2490
subst 2479 2480 2464 2487 2491
subst 2478 9 2464 2492 2098
intro 2493
gen 2494
mp 2467 2477 2495
gen 2496
mp 16 2463 2497
intro 2498
+ 6 90
s 2000
= 2500 2501
imp 10 2502
all 2503
+ 90 0
s 2007
= 2505 2506
ind 10
+ 6 0
= 2509 1
subst 1828 1 2007 2418 1853
add0 90
law 2512
subst 2510 90 2506 2511 2513
mp 2507 2508 2514
+ 79 6
= 2516 1
s 7
+ 79 5
s 2519
= 2520 1
s 9
s 2046
= 2523 90
refl 2522
law 2525
subst 2524 9 2000 2440 2526
= 2520 90
refl 2518
law 2529
subst 2528 7 9 266 2530
subst 2521 2522 2501 2527 2531
addS 6 1
law 2533
subst 2517 2518 2501 2532 2534
intro 2535
gen 2536
mp 2504 2515 2537
gen 2538
mp 12 2499 2539
intro 2540
+ 0 90
= 2542 90
imp 3 2543
all 2544
+ 0 0
= 2546 0
ind 3
add0 0
law 2549
mp 2547 2548 2550
+ 0 6
= 2552 1
s 2
s 2471
= 2555 90
refl 2554
law 2557
subst 2556 2 1 266 2558
addS 0 1
law 2560
subst 2553 2554 90 2559 2561
intro 2562
gen 2563
mp 2545 2551 2564
mp 4 2541 2565"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 18
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 18 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n3 + n7) = n1) → False)) → False) → ((n3 + n5) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n4 + n7) = n2) → False)) → False) → ((n4 + n6) = n2)) → ((((∀ n7 : Nat, (((n2 + n7) = n4) → False)) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n3 + n5) = n1)) → (∃ n5 : Nat, ((n4 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n3 + n5) = n1)))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n3 + n7) = n1)) → ((n3 + n5) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n3)) → (n5 = 0))) → ((((∃ n7 : Nat, ((n4 + n7) = n2)) → ((n4 + n6) = n2)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n4)) → (n6 = 0))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n0 * n7)) = (n6 + (n0 * n8))))))))))))))))) :=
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
