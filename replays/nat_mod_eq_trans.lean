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
v n5
v n1
* 1 2
+ 0 3
v n3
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
+ 5 3
v n2
+ 18 7
= 17 19
imp 20 10
all 21
imp 22 10
imp 23 10
all 24
imp 25 10
= 4 19
imp 27 10
all 28
imp 29 10
imp 30 10
all 31
imp 32 10
imp 26 33
imp 16 34
all 35
all 36
all 37
all 38"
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
v n4
v n5
* 58 5
+ 57 59
v n3
* 58 1
+ 61 62
= 60 63
bot
imp 64 65
all 66
imp 67 65
imp 68 65
all 69
hyp
v n6
* 72 5
+ 58 73
* 72 1
+ 61 75
= 74 76
imp 77 65
all 78
imp 79 65
imp 80 65
all 81
imp 82 65
v n7
* 84 5
+ 72 85
* 84 1
+ 57 87
= 86 88
imp 89 65
all 90
imp 91 65
imp 92 65
all 93
imp 94 65
+ 58 85
= 96 88
imp 97 65
all 98
imp 99 65
imp 100 65
all 101
v n8
* 103 5
+ 84 104
* 103 1
+ 58 106
= 105 107
imp 108 65
all 109
imp 110 65
imp 111 65
all 112
imp 113 65
v n9
* 115 5
+ 103 116
* 115 1
+ 72 118
= 117 119
imp 120 65
all 121
imp 122 65
imp 123 65
all 124
imp 125 65
+ 57 17
* 103 127
+ 84 128
= 129 107
imp 130 65
all 131
imp 132 65
+ 61 5
spec 124 134 71
* 84 134
+ 72 136
* 84 25
+ 57 138
= 137 139
spec 131 25 71
= 129 1
* 84 61
+ 72 143
+ 144 85
* 103 57
+ 84 146
* 103 17
+ 147 148
= 149 1
* 84 17
+ 58 151
+ 152 85
* 103 61
+ 72 154
+ 155 148
= 156 1
+ 96 151
+ 72 148
+ 159 154
= 160 1
+ 88 151
+ 58 104
+ 163 154
= 164 1
* 1 84
* 17 84
+ 167 57
+ 166 168
* 103 134
+ 58 170
= 1 171
= 171 1
+ 166 167
+ 57 174
* 5 103
* 61 103
+ 176 177
+ 58 178
= 179 1
+ 57 167
+ 166 181
+ 58 177
+ 176 183
+ 176 1
= 184 185
+ 58 1
+ 1 58
= 187 188
spec 15 57 71
spec 189 167 190
refl 182
law 192
subst 186 181 168 191 193
+ 58 185
+ 176 187
= 195 196
+ 72 8
+ 72 1
+ 5 199
= 198 200
all 201
spec 34 57 71
spec 202 166 203
spec 197 167 204
subst 180 182 169 194 205
= 171 187
= 170 1
+ 1 17
* 84 209
+ 5 61
* 103 211
= 212 1
+ 87 151
+ 104 154
= 215 1
+ 166 151
+ 176 154
= 218 185
* 1 103
= 106 220
spec 47 84 71
spec 221 17 222
refl 217
law 224
subst 219 151 167 223 225
+ 1 154
= 215 227
spec 221 1 222
refl 214
law 230
subst 228 87 166 229 231
subst 216 217 174 226 232
* 103 8
+ 104 106
= 234 235
* 115 8
+ 116 118
= 237 238
all 239
spec 55 84 71
spec 240 1 241
spec 236 17 242
subst 213 214 174 233 243
= 170 106
+ 61 1
+ 1 61
= 246 247
spec 15 17 71
spec 248 1 249
refl 138
law 251
subst 245 25 209 250 252
subst 208 210 174 244 253
refl 139
law 255
subst 207 138 174 254 256
subst 173 175 169 206 257
subst 172 139 169 258 256
+ 166 57
+ 260 167
+ 176 58
+ 262 177
= 263 1
+ 262 1
= 265 196
* 17 115
+ 267 5
+ 268 1
+ 267 8
= 269 270
all 271
spec 23 166 71
spec 272 57 273
spec 266 167 274
subst 264 182 169 194 275
+ 260 151
+ 262 154
= 278 265
refl 277
law 280
subst 279 151 167 223 281
= 164 227
= 163 1
+ 57 166
spec 189 166 190
= 163 187
refl 88
law 288
subst 287 87 166 229 289
subst 284 285 260 286 290
refl 162
law 292
subst 283 88 260 291 293
subst 165 277 261 282 294
subst 165 261 169 276 295
subst 165 169 139 259 296
= 160 227
refl 158
law 299
subst 298 96 88 71 300
subst 161 162 139 297 301
* 5 84
+ 167 58
+ 303 304
= 1 160
+ 303 58
+ 307 167
* 17 103
+ 309 72
+ 310 177
= 311 1
+ 58 167
+ 303 313
+ 72 177
+ 309 315
+ 309 1
= 316 317
+ 1 72
= 199 319
spec 15 58 71
spec 320 167 321
refl 314
law 323
subst 318 313 304 322 324
+ 310 1
+ 309 199
= 326 327
* 61 115
+ 329 5
+ 330 1
+ 329 8
= 331 332
all 333
spec 23 303 71
spec 334 58 335
spec 328 167 336
subst 312 314 305 325 337
+ 307 151
+ 310 154
= 340 326
refl 339
law 342
subst 341 151 167 223 343
= 159 1
+ 58 303
spec 320 303 321
= 159 199
spec 221 5 222
refl 96
law 350
subst 348 85 303 349 351
subst 345 346 307 347 352
subst 298 96 307 353 300
subst 161 339 308 344 354
subst 161 308 305 338 355
subst 306 158 305 356 300
+ 304 303
+ 177 72
+ 359 309
= 360 1
+ 167 307
+ 177 317
+ 177 1
+ 309 364
= 363 365
* 57 115
+ 367 8
+ 367 1
+ 5 369
= 368 370
all 371
spec 34 167 71
spec 372 303 373
spec 366 58 374
+ 167 346
+ 72 309
+ 177 377
= 378 364
refl 376
law 380
subst 379 346 307 347 381
+ 359 1
+ 177 199
= 383 384
+ 367 5
+ 386 1
= 387 368
all 388
spec 23 167 71
spec 389 58 390
spec 385 303 391
subst 361 376 362 382 392
subst 361 362 305 375 393
+ 304 85
+ 359 148
= 396 383
refl 395
law 398
subst 397 85 303 349 399
+ 1 148
= 156 401
= 155 1
= 155 199
refl 152
law 405
subst 404 151 167 223 406
subst 403 313 304 322 407
refl 153
law 409
subst 402 152 304 408 410
subst 157 395 358 400 411
subst 157 358 305 394 412
subst 157 305 158 357 413
subst 157 158 139 302 414
= 149 401
refl 145
law 417
subst 416 144 152 71 418
subst 150 153 139 415 419
* 61 84
+ 421 72
+ 303 422
= 1 149
+ 422 303
* 57 103
+ 426 84
+ 427 309
= 428 1
+ 303 72
+ 421 430
+ 426 317
+ 426 1
+ 309 433
= 432 434
* 58 115
+ 436 8
+ 436 1
+ 5 438
= 437 439
all 440
spec 34 421 71
spec 441 303 442
spec 435 72 443
+ 72 303
+ 421 445
+ 84 309
+ 426 447
= 448 433
+ 84 1
+ 1 84
= 450 451
spec 15 72 71
spec 452 303 453
refl 446
law 455
subst 449 445 430 454 456
+ 427 1
+ 426 450
= 458 459
+ 436 5
+ 461 1
= 462 437
all 463
spec 23 421 71
spec 464 72 465
spec 460 303 466
subst 429 446 431 457 467
subst 429 431 423 444 468
+ 422 85
+ 427 148
= 471 458
refl 470
law 473
subst 472 85 303 349 474
= 147 1
+ 72 421
spec 452 421 453
= 147 450
spec 221 61 222
refl 144
law 481
subst 479 143 421 480 482
subst 476 477 422 478 483
subst 416 144 422 484 418
subst 150 470 425 475 485
subst 150 425 423 469 486
subst 424 145 423 487 418
+ 303 421
+ 72 489
+ 309 426
+ 84 491
= 492 1
+ 303 477
+ 84 426
+ 309 495
= 496 317
refl 494
law 498
subst 497 477 422 478 499
+ 84 317
+ 309 450
= 501 502
+ 103 8
+ 103 1
+ 5 505
= 504 506
all 507
spec 34 72 71
spec 508 303 509
spec 503 421 510
subst 493 494 423 500 511
= 129 450
= 128 1
* 84 211
+ 17 57
* 103 516
= 517 1
+ 85 143
+ 148 146
= 520 1
+ 303 143
+ 309 146
= 523 317
refl 522
law 525
subst 524 143 421 480 526
+ 1 146
= 520 528
refl 519
law 530
subst 529 85 303 349 531
subst 521 522 489 527 532
* 103 25
+ 148 106
= 534 535
spec 240 5 241
spec 536 61 537
subst 518 519 489 533 538
= 128 106
+ 57 1
+ 1 57
= 541 542
spec 15 61 71
spec 543 5 544
refl 136
law 546
subst 540 134 211 545 547
subst 514 515 489 539 548
refl 137
law 550
subst 513 136 489 549 551
subst 142 490 423 512 552
subst 142 423 145 488 553
subst 142 145 139 420 554
mp 140 141 555
intro 556
mp 133 135 557
intro 558
mp 126 71 559
intro 560
gen 561
mp 99 71 562
intro 563
dne 564
mp 114 71 565
intro 566
gen 567
mp 102 71 568
intro 569
dne 570
mp 95 71 571
intro 572
gen 573
mp 67 71 574
intro 575
dne 576
mp 83 71 577
intro 578
gen 579
mp 70 71 580
intro 581
dne 582
intro 583
intro 584
gen 585
gen 586
gen 587
gen 588
intro 589
s 1
+ 5 591
* 17 592
* 17 591
+ 50 594
= 593 595
imp 53 596
all 597
+ 1 0
* 5 599
* 5 0
+ 40 601
= 600 602
ind 53
+ 5 0
* 17 605
= 606 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 610 611
* 17 0
= 1 613
mul0 5
law 615
refl 601
law 617
subst 614 601 0 616 618
refl 609
law 620
subst 612 0 601 619 621
= 1 610
add0 40
law 624
subst 623 609 40 625 621
subst 608 609 602 622 626
= 606 51
add0 1
law 629
refl 600
law 631
subst 628 599 1 630 632
subst 607 40 602 627 633
mp 603 604 634
+ 17 6
* 61 636
= 637 1
* 17 9
s 18
* 61 640
= 641 1
+ 49 17
* 61 18
+ 644 61
= 645 1
+ 52 17
* 61 17
* 61 5
+ 648 649
+ 650 61
= 651 1
+ 51 17
+ 50 653
+ 649 61
+ 648 655
+ 648 1
= 656 657
* 61 6
= 1 659
mulS 17 1
law 661
refl 594
law 663
subst 660 594 653 662 664
refl 654
law 666
subst 658 653 594 665 667
+ 650 1
+ 649 1
+ 648 670
= 669 671
* 57 61
+ 673 5
+ 674 1
+ 673 8
= 675 676
all 677
spec 23 50 71
spec 678 51 679
spec 672 17 680
subst 652 654 595 668 681
= 645 247
refl 643
law 684
subst 683 49 52 71 685
subst 646 647 595 682 686
mulS 17 8
law 688
subst 642 643 595 687 689
* 61 1
= 637 691
addS 5 1
law 693
refl 593
law 695
subst 692 592 9 694 696
subst 638 639 595 690 697
intro 698
gen 699
mp 598 635 700
gen 701
gen 702
mp 56 590 703
intro 704
* 5 591
* 591 5
= 706 707
imp 46 708
all 709
* 1 0
= 711 36
ind 46
= 601 1
* 0 5
= 1 715
spec 37 1 71
refl 36
law 718
subst 716 36 0 717 719
mul0 1
law 721
subst 714 0 36 720 722
mp 712 713 723
* 17 6
= 725 1
+ 40 5
+ 50 17
= 728 1
+ 45 5
* 6 17
= 1 731
spec 43 1 71
spec 42 5 733
refl 707
law 735
subst 732 707 730 734 736
= 728 209
refl 727
law 739
subst 738 40 45 71 740
subst 729 730 707 737 741
mulS 5 1
law 743
subst 726 727 707 742 744
intro 745
gen 746
mp 710 724 747
gen 748
mp 48 705 749
intro 750
* 6 591
+ 706 591
= 752 753
imp 42 754
all 755
* 591 0
+ 711 0
= 757 758
ind 42
* 6 0
= 761 1
= 0 1
+ 601 0
= 1 764
add0 711
law 766
refl 758
law 768
subst 765 758 711 767 769
= 1 601
refl 711
law 772
subst 771 711 0 722 773
subst 763 711 758 770 774
mul0 591
law 776
subst 762 0 758 775 777
mp 759 760 778
s 17
* 780 6
= 781 1
+ 39 6
* 780 5
+ 784 780
= 785 1
+ 41 6
+ 50 5
+ 788 780
= 789 1
+ 41 5
s 791
+ 788 17
s 793
= 794 1
+ 727 1
s 796
+ 728 5
s 798
= 799 1
+ 727 591
+ 728 6
+ 1 6
= 802 803
= 1 725
refl 706
law 806
subst 805 706 727 744 807
refl 801
law 809
subst 804 727 706 808 810
= 1 802
addS 727 1
law 813
subst 812 801 797 814 810
subst 800 801 753 811 815
= 794 591
+ 788 1
+ 611 5
= 818 819
+ 648 5
+ 821 1
+ 657 5
= 822 823
all 824
spec 29 40 71
spec 825 1 826
spec 820 5 827
refl 792
law 829
subst 817 791 796 828 830
subst 795 797 753 816 831
addS 41 5
law 833
subst 790 792 753 832 834
+ 1 780
= 785 836
refl 783
law 838
subst 837 39 41 71 839
subst 786 787 753 835 840
mulS 6 1
law 842
subst 782 783 753 841 843
intro 844
gen 845
mp 756 779 846
gen 847
mp 44 751 848
intro 849
* 0 591
= 851 0
imp 37 852
all 853
* 0 0
= 855 0
ind 37
mul0 0
law 858
mp 856 857 859
* 0 6
= 861 1
+ 36 0
+ 715 0
= 864 1
add0 36
law 866
subst 865 36 0 71 867
mulS 0 1
law 869
subst 862 863 0 868 870
intro 871
gen 872
mp 854 860 873
mp 38 850 874
intro 875
+ 61 18
= 877 1
+ 61 17
+ 879 5
= 880 1
+ 5 17
+ 882 1
+ 17 61
+ 884 1
+ 17 246
= 885 886
+ 134 1
+ 61 8
= 888 889
all 890
spec 23 5 71
spec 891 17 892
spec 887 1 893
= 880 13
spec 248 5 249
refl 19
law 897
subst 895 18 882 896 898
subst 881 883 31 894 899
= 1 880
+ 879 1
+ 61 25
= 902 903
+ 57 5
+ 905 1
+ 57 8
= 906 907
all 908
spec 23 17 71
spec 909 5 910
spec 904 1 911
subst 901 19 20 912 898
subst 878 19 31 900 913
gen 914
gen 915
gen 916
mp 35 876 917
intro 918
+ 17 13
+ 134 17
= 1 921
spec 909 1 910
spec 890 5 923
refl 26
law 925
subst 922 26 920 924 926
= 877 246
= 25 209
spec 15 5 71
spec 929 1 930
refl 20
law 932
subst 928 8 13 931 933
subst 878 920 26 927 934
subst 881 20 26 935 912
gen 936
gen 937
gen 938
mp 30 919 939
intro 940
+ 18 591
+ 17 592
= 942 943
imp 21 944
all 945
+ 8 0
+ 5 599
= 947 948
ind 21
+ 18 0
= 951 1
= 18 25
= 1 605
refl 599
law 955
subst 954 599 1 630 956
refl 8
law 958
subst 953 1 599 957 959
add0 8
law 961
subst 952 8 948 960 962
mp 949 950 963
+ 879 6
= 965 1
s 19
s 880
= 968 1
s 20
s 877
= 971 1
+ 17 9
+ 61 640
= 974 246
= 1 636
refl 592
law 977
subst 976 592 9 694 978
refl 973
law 980
subst 975 9 592 979 981
= 1 974
addS 17 8
law 984
subst 983 973 970 985 981
subst 972 973 943 982 986
= 968 591
refl 967
law 989
subst 988 19 20 71 990
subst 969 970 943 987 991
addS 18 1
law 993
subst 966 967 943 992 994
intro 995
gen 996
mp 946 964 997
gen 998
gen 999
mp 24 941 1000
intro 1001
+ 591 5
= 592 1003
imp 14 1004
all 1005
= 599 2
ind 14
= 605 1
+ 0 5
= 1 1010
spec 3 1 71
refl 2
law 1013
subst 1011 2 1 1012 1014
subst 1009 1 2 1015 630
mp 1007 1008 1016
= 636 1
= 640 1
s 13
+ 6 17
= 1 1021
spec 11 1 71
spec 10 5 1023
refl 1003
law 1025
subst 1022 1003 1020 1024 1026
= 640 591
refl 9
law 1029
subst 1028 8 13 71 1030
subst 1019 1020 1003 1027 1031
subst 1018 9 1003 1032 694
intro 1033
gen 1034
mp 1006 1017 1035
gen 1036
mp 16 1002 1037
intro 1038
+ 6 591
s 592
= 1040 1041
imp 10 1042
all 1043
+ 591 0
s 599
= 1045 1046
ind 10
+ 6 0
= 1049 1
= 6 591
refl 591
law 1052
subst 1051 1 599 957 1053
add0 591
law 1055
subst 1050 591 1046 1054 1056
mp 1047 1048 1057
+ 780 6
= 1059 1
s 7
+ 780 5
s 1062
= 1063 1
s 9
s 640
= 1066 591
refl 1065
law 1068
subst 1067 9 592 979 1069
= 1063 591
refl 1061
law 1072
subst 1071 7 9 71 1073
subst 1064 1065 1041 1070 1074
addS 6 1
law 1076
subst 1060 1061 1041 1075 1077
intro 1078
gen 1079
mp 1044 1058 1080
gen 1081
mp 12 1039 1082
intro 1083
+ 0 591
= 1085 591
imp 3 1086
all 1087
+ 0 0
= 1089 0
ind 3
add0 0
law 1092
mp 1090 1091 1093
+ 0 6
= 1095 1
s 2
s 1010
= 1098 591
refl 1097
law 1100
subst 1099 2 1 71 1101
addS 0 1
law 1103
subst 1096 1097 591 1102 1104
intro 1105
gen 1106
mp 1088 1094 1107
mp 4 1084 1108"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
