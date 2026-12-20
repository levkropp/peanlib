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
v n0
v n3
= 3 4
imp 2 5
s 1
+ 7 3
v n2
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 0
+ 15 3
= 16 9
imp 17 11
all 18
imp 19 11
* 9 3
+ 21 0
v n4
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
+ 4 3
= 35 0
imp 36 11
all 37
imp 38 11
imp 34 39
all 40
= 23 1
v n6
= 4 43
imp 42 44
v n5
= 8 46
imp 47 11
all 48
imp 49 11
s 23
+ 51 3
= 52 46
imp 53 11
all 54
imp 55 11
* 46 3
+ 57 23
v n7
= 58 59
imp 60 11
all 61
imp 62 11
imp 63 11
imp 56 64
imp 65 11
imp 50 66
imp 67 11
imp 45 68
imp 69 11
+ 43 3
= 71 23
imp 72 11
all 73
imp 74 11
+ 46 9
= 76 4
imp 75 77
+ 23 3
= 79 43
imp 80 11
all 81
imp 82 11
= 9 1
imp 83 84
imp 85 11
imp 78 86
imp 87 11
= 71 59
imp 89 11
all 90
imp 91 11
+ 46 0
= 93 43
imp 92 94
+ 59 3
= 96 43
imp 97 11
all 98
imp 99 11
imp 100 2
imp 101 11
imp 95 102
imp 103 11
= 3 0
imp 42 105
= 16 46
imp 107 11
all 108
imp 109 11
+ 57 0
= 111 9
imp 112 11
all 113
imp 114 11
imp 115 11
imp 110 116
imp 117 11
imp 50 118
imp 119 11
imp 106 120
imp 121 11
= 9 3
imp 122 123
imp 104 124
imp 88 125
imp 70 126
all 127
all 128
all 129
all 130
imp 41 131
all 132
all 133
all 134"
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 5 94
imp 239 346
= 142 94
imp 348 76
all 349
imp 350 76
* 94 1
+ 352 17
= 353 109
imp 354 76
all 355
imp 356 76
imp 357 76
imp 351 358
imp 359 76
imp 245 360
imp 361 76
imp 347 362
imp 363 76
= 1 94
imp 239 365
+ 352 5
= 367 109
imp 368 76
all 369
imp 370 76
imp 371 76
imp 224 372
imp 373 76
imp 245 374
imp 375 76
imp 366 376
imp 377 76
imp 378 86
imp 364 379
all 380
all 381
all 382
all 383
imp 229 378
all 385
all 386
all 387
all 388
= 25 94
imp 390 76
all 391
imp 392 76
imp 393 174
imp 99 164
imp 395 76
imp 394 396
imp 397 76
= 8 94
imp 399 76
all 400
imp 401 76
imp 398 402
all 403
all 404
all 405
imp 378 229
imp 262 407
imp 245 408
all 409
all 410
all 411
all 412
imp 378 226
imp 262 414
all 415
all 416
all 417
all 418
= 1 17
imp 240 420
+ 63 5
= 422 94
imp 423 76
all 424
imp 425 76
imp 426 76
imp 285 427
imp 428 76
imp 272 429
imp 430 76
imp 421 431
imp 432 76
imp 433 402
all 434
all 435
all 436
= 95 109
imp 438 76
all 439
imp 440 76
= 18 94
imp 441 442
imp 114 240
imp 444 76
imp 443 445
imp 446 76
imp 441 390
imp 114 164
imp 449 76
imp 448 450
imp 451 76
imp 452 86
imp 447 453
all 454
all 455
all 456
all 457
v n6
+ 459 1
= 460 109
imp 461 76
all 462
imp 463 76
= 109 0
imp 465 76
hyp
= 291 0
imp 468 164
= 190 459
imp 470 76
all 471
imp 472 76
v n7
= 7 474
imp 475 76
all 476
imp 477 76
* 459 5
+ 479 1
v n8
= 480 481
imp 482 76
imp 478 483
imp 484 76
imp 485 76
all 486
imp 487 76
imp 473 488
imp 489 76
imp 469 490
imp 491 76
imp 492 76
all 493
v n9
= 225 495
imp 496 76
imp 224 497
imp 498 76
imp 499 76
all 500
imp 501 76
imp 272 502
imp 503 76
imp 268 504
imp 505 76
imp 506 76
all 507
imp 508 76
spec 280 459 467
spec 509 109 510
= 5 17
imp 468 512
= 142 459
imp 514 76
all 515
imp 516 76
* 459 1
+ 518 17
= 519 94
imp 520 76
all 521
imp 522 76
imp 523 76
imp 517 524
imp 525 76
imp 473 526
imp 527 76
imp 513 528
imp 529 76
= 94 17
imp 468 531
= 290 459
imp 533 76
all 534
imp 535 76
+ 518 109
= 537 94
imp 538 76
all 539
imp 540 76
imp 541 76
imp 536 542
imp 543 76
imp 473 544
imp 545 76
imp 532 546
imp 547 76
= 459 0
= 109 94
imp 549 550
= 190 474
imp 552 76
all 553
imp 554 76
+ 292 1
= 556 474
imp 557 76
all 558
imp 559 76
* 474 1
+ 561 291
= 562 109
imp 563 76
all 564
imp 565 76
imp 566 76
imp 560 567
imp 568 76
imp 555 569
imp 570 76
imp 551 571
imp 572 76
imp 549 365
+ 561 5
= 575 109
imp 576 76
all 577
imp 578 76
imp 579 76
imp 478 580
imp 581 76
imp 555 582
imp 583 76
imp 574 584
imp 585 76
= 109 1
imp 586 587
imp 573 588
= 474 0
= 5 109
imp 590 591
= 190 481
imp 593 76
all 594
imp 595 76
= 142 481
imp 597 76
all 598
imp 599 76
* 481 1
+ 601 17
= 602 291
imp 603 76
all 604
imp 605 76
imp 606 76
imp 600 607
imp 608 76
imp 596 609
imp 610 76
imp 592 611
imp 612 76
= 1 109
imp 590 614
= 7 481
imp 616 76
all 617
imp 618 76
+ 601 5
= 620 291
imp 621 76
all 622
imp 623 76
imp 624 76
imp 619 625
imp 626 76
imp 596 627
imp 628 76
imp 615 629
imp 630 76
imp 631 86
imp 613 632
all 633
= 5 291
imp 239 635
= 353 459
imp 637 76
all 638
imp 639 76
imp 640 76
imp 351 641
imp 642 76
imp 245 643
imp 644 76
imp 636 645
imp 646 76
= 1 291
imp 239 648
= 367 459
imp 650 76
all 651
imp 652 76
imp 653 76
imp 224 654
imp 655 76
imp 245 656
imp 657 76
imp 649 658
imp 659 76
imp 660 86
imp 647 661
all 662
all 663
spec 383 17 467
spec 664 291 665
spec 634 94 666
spec 589 5 667
* 291 1
+ 669 94
= 670 17
imp 671 76
imp 536 672
imp 673 76
= 480 94
imp 675 76
imp 478 676
imp 677 76
imp 678 586
* 474 5
+ 680 1
= 681 109
imp 682 76
imp 619 683
imp 684 76
imp 685 631
all 686
= 225 291
imp 688 76
imp 224 689
imp 690 76
imp 691 660
all 692
all 693
spec 388 17 467
spec 694 291 695
spec 687 1 696
spec 679 94 697
= 556 459
imp 699 76
all 700
imp 701 76
s 459
= 556 703
imp 704 76
all 705
imp 706 76
+ 703 1
= 708 5
imp 709 76
all 710
imp 711 76
= 556 5
imp 713 76
all 714
imp 715 76
imp 712 716
imp 707 717
= 708 17
imp 719 76
all 720
imp 721 76
imp 90 712
imp 722 723
all 724
spec 107 202 467
spec 725 289 726
spec 718 291 727
= 110 291
imp 729 76
all 730
imp 731 76
+ 291 1
= 733 5
imp 734 76
all 735
imp 736 76
= 556 6
imp 738 76
all 739
imp 740 76
imp 737 741
spec 148 94 467
spec 742 109 743
+ 474 1
= 745 291
imp 746 76
all 747
imp 748 76
+ 459 94
= 750 109
imp 749 751
= 733 474
imp 753 76
all 754
imp 755 76
= 94 0
imp 756 757
imp 758 76
imp 752 759
imp 760 76
+ 481 1
= 762 459
imp 763 76
all 764
imp 765 76
imp 766 746
= 460 481
imp 768 76
all 769
imp 770 76
imp 771 164
imp 772 76
imp 767 773
imp 774 76
= 8 459
imp 776 76
all 777
imp 778 76
imp 775 779
= 25 474
imp 781 76
all 782
imp 783 76
imp 784 776
= 745 17
imp 786 76
all 787
imp 788 76
imp 789 164
imp 790 76
imp 785 791
imp 792 76
= 8 474
imp 794 76
all 795
imp 796 76
imp 793 797
all 798
spec 405 109 467
spec 799 459 800
spec 780 94 801
mp 761 802 467
mp 732 744 803
mp 296 728 804
+ 518 291
= 806 481
imp 807 76
all 808
imp 809 76
imp 810 76
imp 702 811
= 109 474
imp 468 813
imp 812 76
imp 473 815
imp 816 76
imp 814 817
mp 816 467 467
intro 819
intro 820
mp 818 467 821
intro 822
dne 823
= 0 291
imp 825 76
= 2 459
imp 827 76
all 828
imp 829 76
= 0 1
imp 831 76
imp 832 194
imp 84 833
spec 183 0 467
spec 834 291 835
spec 84 291 467
mp 830 836 837
refl 0
law 839
subst 164 0 291 467 840
mp 468 467 841
intro 842
mp 826 838 843
mp 473 824 844
mp 702 467 467
intro 846
intro 847
mp 812 845 848
intro 849
dne 850
mp 702 805 851
mp 536 467 852
+ 459 670
+ 459 17
= 854 855
+ 479 109
+ 1 857
+ 1 94
= 858 859
= 857 94
imp 860 861
* 474 17
+ 863 291
+ 1 864
= 865 13
= 864 5
imp 866 867
all 868
spec 46 670 467
spec 869 17 870
spec 862 459 871
+ 474 857
= 873 1
+ 669 750
+ 474 109
+ 479 876
= 877 1
+ 669 109
+ 479 291
= 880 1
+ 474 94
= 1 882
= 745 481
imp 884 76
all 885
imp 886 76
= 855 474
imp 887 888
= 762 474
imp 890 76
all 891
imp 892 76
imp 893 239
imp 894 76
imp 889 895
mp 889 467 467
intro 897
intro 898
mp 896 467 899
intro 900
dne 901
= 733 481
imp 903 76
all 904
imp 905 76
= 460 5
imp 907 76
all 908
imp 909 76
= 762 5
imp 911 76
all 912
imp 913 76
imp 910 914
imp 766 915
+ 495 1
= 917 17
imp 918 76
all 919
imp 920 76
= 917 5
imp 922 76
all 923
imp 924 76
imp 90 925
imp 921 926
all 927
spec 107 459 467
spec 928 109 929
spec 916 474 930
mp 749 931 467
imp 818 76
= 1 481
imp 549 934
= 575 495
imp 936 76
all 937
imp 938 76
imp 939 76
imp 478 940
imp 941 76
imp 555 942
imp 943 76
imp 935 944
imp 945 76
= 8 495
imp 947 76
all 948
imp 949 76
imp 946 950
= 1 495
imp 240 952
v n10
= 422 954
imp 955 76
all 956
imp 957 76
imp 958 76
imp 285 959
imp 960 76
imp 272 961
imp 962 76
imp 953 963
imp 964 76
= 8 954
imp 966 76
all 967
imp 968 76
imp 965 969
all 970
spec 436 474 467
spec 971 291 972
spec 951 109 973
mp 933 974 467
mp 906 932 975
mp 887 902 976
refl 855
law 978
subst 883 855 474 977 979
imp 549 240
+ 863 1
= 982 495
imp 983 76
imp 619 984
imp 985 76
imp 986 76
all 987
imp 988 76
imp 555 989
imp 990 76
imp 981 991
imp 992 76
imp 946 482
imp 993 994
imp 590 240
= 7 495
imp 997 76
all 998
imp 999 76
* 481 17
+ 1001 1
= 1002 954
imp 1003 76
imp 1000 1004
imp 1005 76
imp 1006 76
all 1007
imp 1008 76
imp 596 1009
imp 1010 76
imp 996 1011
imp 1012 76
imp 590 952
= 620 954
imp 1015 76
all 1016
imp 1017 76
imp 1018 76
imp 619 1019
imp 1020 76
imp 596 1021
imp 1022 76
imp 1014 1023
imp 1024 76
= 681 495
imp 1025 1026
imp 1013 1027
all 1028
v n11
= 251 1030
imp 1031 76
imp 249 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
imp 245 1037
imp 1038 76
imp 241 1039
imp 1040 76
= 1 954
imp 239 1042
= 367 1030
imp 1044 76
all 1045
imp 1046 76
imp 1047 76
imp 224 1048
imp 1049 76
imp 245 1050
imp 1051 76
imp 1043 1052
imp 1053 76
= 225 954
imp 1054 1055
imp 1041 1056
all 1057
all 1058
spec 418 474 467
spec 1059 291 1060
spec 1029 1 1061
spec 995 109 1062
mp 492 1063 467
mp 933 1064 467
subst 881 474 855 980 1065
= 877 480
mp 752 467 467
intro 1068
intro 1069
mp 760 467 1070
intro 1071
dne 1072
mp 749 1073 467
refl 875
law 1075
subst 1067 750 109 1074 1076
subst 878 879 855 1066 1077
* 1 291
+ 94 459
+ 1079 1080
= 1 877
+ 1079 750
* 5 459
+ 1084 876
+ 1084 1
= 1085 1086
+ 1 474
= 745 1088
spec 15 459 467
spec 1089 94 1090
refl 1083
law 1092
subst 1087 750 1080 1091 1093
+ 1 876
= 877 1095
* 1 459
= 518 1097
spec 59 291 467
spec 1098 1 1099
subst 1096 669 1079 1100 1076
subst 878 1083 1081 1094 1101
subst 1082 875 1081 1102 1076
+ 1079 94
+ 459 1104
+ 1084 109
+ 474 1106
= 1107 1
+ 474 1086
+ 1084 745
= 1109 1110
+ 481 8
+ 5 762
= 1112 1113
all 1114
spec 34 459 467
spec 1115 1079 1116
spec 1111 94 1117
subst 1108 1083 1081 1094 1118
= 873 745
+ 1 109
= 857 1121
refl 670
law 1123
subst 1122 669 1079 1100 1124
refl 854
law 1126
subst 1120 670 1104 1125 1127
subst 874 1105 1081 1119 1128
subst 874 1081 875 1103 1129
subst 874 875 855 1078 1130
mp 856 872 1131
mp 671 853 1132
intro 1133
mp 674 698 1134
mp 548 668 1135
mp 530 1136 467
mp 333 467 1137
intro 1138
gen 1139
mp 494 511 1140
intro 1141
dne 1142
mp 334 467 1143
intro 1144
= 94 1
= 1 5
imp 465 1147
= 190 291
imp 1149 76
all 1150
imp 1151 76
+ 669 5
= 1153 17
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
imp 326 1158
imp 1159 76
imp 1152 1160
imp 1161 76
imp 1148 1162
mp 1148 467 467
intro 1164
intro 1165
mp 1163 467 1166
intro 1167
dne 1168
mp 465 1169 467
refl 1
law 1171
subst 1147 1 5 1170 1172
= 460 474
imp 1174 76
all 1175
imp 1176 76
+ 291 5
= 1178 459
imp 1177 1179
= 745 459
imp 1181 76
all 1182
imp 1183 76
imp 1184 240
imp 1185 76
imp 1180 1186
imp 1187 76
+ 291 17
= 1189 459
imp 1177 1190
imp 1184 239
imp 1192 76
imp 1191 1193
imp 1194 76
= 750 474
imp 887 1196
imp 893 757
imp 1198 76
imp 1197 1199
imp 1200 76
imp 887 1174
imp 893 164
imp 1203 76
imp 1202 1204
imp 1205 76
imp 1206 1146
imp 1201 1207
= 762 495
imp 1209 76
all 1210
imp 1211 76
+ 474 5
= 1213 481
imp 1212 1214
= 917 481
imp 1216 76
all 1217
imp 1218 76
imp 1219 240
imp 1220 76
imp 1215 1221
imp 1222 76
imp 1212 884
imp 1219 164
imp 1225 76
imp 1224 1226
imp 1227 76
imp 1228 86
imp 1223 1229
all 1230
= 95 954
imp 1232 76
all 1233
imp 1234 76
= 18 495
imp 1235 1236
+ 954 1
= 1238 94
imp 1239 76
all 1240
imp 1241 76
imp 1242 240
imp 1243 76
imp 1237 1244
imp 1245 76
= 25 495
imp 1235 1247
imp 1242 164
imp 1249 76
imp 1248 1250
imp 1251 76
imp 1252 86
imp 1246 1253
all 1254
all 1255
spec 457 459 467
spec 1256 291 1257
spec 1231 17 1258
spec 1208 5 1259
= 745 5
imp 1261 76
all 1262
imp 1263 76
= 750 1
imp 1264 1265
imp 797 757
imp 1267 76
imp 1266 1268
imp 1269 76
= 94 459
imp 465 1271
= 290 291
imp 1273 76
all 1274
imp 1275 76
= 879 474
imp 1277 76
all 1278
imp 1279 76
imp 1280 76
imp 1276 1281
imp 1282 76
imp 1152 1283
imp 1284 76
imp 1272 1285
mp 1272 467 467
intro 1287
intro 1288
mp 1286 467 1289
intro 1290
dne 1291
mp 465 1292 467
subst 1270 94 459 1293 467
mp 1195 1260 1294
mp 1188 1295 467
subst 1146 5 1 1173 1296
mp 334 467 1297
intro 1298
mp 466 1145 1299
intro 1300
dne 1301
intro 1302
imp 1286 76
= 1 474
imp 468 1305
= 7 459
imp 1307 76
all 1308
imp 1309 76
+ 518 5
= 1311 481
imp 1312 76
all 1313
imp 1314 76
imp 1315 76
imp 1310 1316
imp 1317 76
imp 473 1318
imp 1319 76
imp 1306 1320
imp 1321 76
imp 1322 1264
spec 1323 94 467
mp 1304 1324 467
mp 464 1303 1325
intro 1326
intro 1327
intro 1328
intro 1329
gen 1330
gen 1331
gen 1332
gen 1333
intro 1334
gen 1335
gen 1336
gen 1337
intro 1338
imp 114 76
= 18 25
= 859 13
imp 1342 333
all 1343
spec 46 5 467
spec 1344 1 1345
spec 44 17 1346
+ 94 17
= 1348 1
= 1 117
mp 448 467 467
intro 1351
intro 1352
mp 451 467 1353
intro 1354
dne 1355
imp 737 76
= 8 291
imp 1358 76
all 1359
imp 1360 76
imp 1357 1361
spec 179 94 467
spec 1362 17 1363
mp 1340 1364 467
mp 441 1356 1365
refl 25
law 1367
subst 1350 25 94 1366 1368
mp 443 467 467
intro 1370
intro 1371
mp 446 467 1372
intro 1373
dne 1374
mp 441 1375 1365
subst 1349 94 25 1369 1376
mp 1341 1347 1377
mp 86 467 1378
intro 1379
mp 449 467 467
intro 1381
intro 1382
mp 451 467 1383
intro 1384
dne 1385
mp 114 1386 467
subst 1147 1 0 1387 1172
mp 444 467 467
intro 1389
intro 1390
mp 446 467 1391
intro 1392
dne 1393
mp 114 1394 467
subst 334 0 1 1388 1395
mp 86 467 1396
intro 1397
mp 1340 1380 1398
intro 1399
dne 1400
intro 1401
intro 1402
gen 1403
gen 1404
gen 1405
gen 1406
mp 458 1339 1407
intro 1408
imp 239 164
+ 130 1
= 1411 109
imp 1412 76
imp 249 1413
imp 1414 76
imp 1415 76
all 1416
imp 1417 76
imp 245 1418
imp 1419 76
imp 1410 1420
imp 1421 76
imp 1422 76
all 1423
imp 691 76
all 1425
imp 1426 76
imp 272 1427
imp 1428 76
imp 268 1429
imp 1430 76
imp 1431 76
all 1432
imp 1433 76
spec 280 17 467
spec 1434 5 1435
= 25 109
imp 1437 76
all 1438
imp 1439 76
+ 5 63
= 1441 94
spec 1438 63 467
+ 17 130
= 1444 1
imp 757 240
= 190 109
imp 1447 76
all 1448
imp 1449 76
= 129 291
imp 1451 76
imp 326 1452
imp 1453 76
imp 1454 76
all 1455
imp 1456 76
imp 1450 1457
imp 1458 76
imp 1446 1459
imp 1460 76
imp 757 614
* 109 1
+ 1463 5
= 1464 291
imp 1465 76
all 1466
imp 1467 76
imp 1468 76
imp 249 1469
imp 1470 76
imp 1450 1471
imp 1472 76
imp 1462 1473
imp 1474 76
imp 1475 1412
imp 1461 1476
imp 465 240
* 291 17
+ 1479 1
= 1480 459
imp 1481 76
imp 1310 1482
imp 1483 76
imp 1484 76
all 1485
imp 1486 76
imp 1152 1487
imp 1488 76
imp 1478 1489
imp 1490 76
imp 465 648
= 1153 459
imp 1493 76
all 1494
imp 1495 76
imp 1496 76
imp 326 1497
imp 1498 76
imp 1152 1499
imp 1500 76
imp 1492 1501
imp 1502 76
imp 1503 329
imp 1491 1504
all 1505
= 251 474
imp 1507 76
imp 249 1508
imp 1509 76
imp 1510 76
all 1511
imp 1512 76
imp 245 1513
imp 1514 76
imp 241 1515
imp 1516 76
= 1 459
imp 239 1518
= 367 474
imp 1520 76
all 1521
imp 1522 76
imp 1523 76
imp 224 1524
imp 1525 76
imp 245 1526
imp 1527 76
imp 1519 1528
imp 1529 76
= 225 459
imp 1530 1531
imp 1517 1532
all 1533
all 1534
spec 418 94 467
spec 1535 17 1536
spec 1506 1 1537
spec 1477 5 1538
mp 1422 1539 467
mp 364 1540 467
* 1 17
+ 1542 5
+ 130 17
= 1 1544
= 1544 42
* 1 94
= 352 1547
spec 59 17 467
spec 1548 1 1549
refl 422
law 1551
subst 1546 63 1542 1550 1552
subst 1545 422 1543 1553 1552
+ 5 1542
= 25 42
spec 15 5 467
spec 1556 1542 1557
= 1444 25
refl 1441
law 1560
subst 1559 63 1542 1550 1561
subst 1445 1555 1543 1558 1562
subst 1445 1543 422 1554 1563
subst 1445 422 94 1541 1564
mp 1442 1443 1565
intro 1566
mp 1440 467 1567
intro 1568
gen 1569
mp 1424 1436 1570
intro 1571
dne 1572
intro 1573
gen 1574
gen 1575
gen 1576
mp 437 1409 1577
intro 1578
imp 239 76
imp 757 239
+ 317 1
= 1582 291
imp 1583 76
imp 326 1584
imp 1585 76
imp 1586 76
all 1587
imp 1588 76
imp 1450 1589
imp 1590 76
imp 1581 1591
imp 1592 76
imp 1475 255
imp 1593 1594
imp 1450 1595
imp 1503 332
imp 1491 1597
imp 1152 1598
all 1599
imp 1531 76
imp 224 1601
imp 1602 76
imp 1530 1603
imp 1517 1604
imp 245 1605
all 1606
all 1607
spec 412 94 467
spec 1608 17 1609
spec 1600 5 1610
spec 1596 1 1611
= 0 17
imp 1613 76
= 2 94
imp 1615 76
all 1616
imp 1617 76
spec 834 17 835
spec 84 17 467
mp 1618 1619 1620
subst 164 0 17 467 840
mp 239 467 1622
intro 1623
mp 1614 1621 1624
mp 245 1612 1625
mp 262 1626 467
mp 378 1627 467
mp 226 467 467
intro 1629
intro 1630
mp 228 1628 1631
intro 1632
dne 1633
mp 226 467 1634
intro 1635
+ 250 5
= 1637 1
mp 366 467 467
intro 1639
intro 1640
mp 377 467 1641
intro 1642
dne 1643
mp 239 1644 467
spec 3 1 467
= 1637 13
= 250 1
* 0 5
spec 49 5 467
= 250 1542
refl 62
law 1652
subst 1651 17 0 467 1653
subst 1648 1649 0 1650 1654
refl 225
law 1656
subst 1647 62 0 1655 1657
subst 1638 2 1 1646 1658
subst 1638 1 94 1645 1659
mp 226 467 1660
intro 1661
mp 1580 1636 1662
intro 1663
dne 1664
intro 1665
intro 1666
gen 1667
gen 1668
gen 1669
gen 1670
mp 419 1579 1671
intro 1672
mp 259 467 467
intro 1674
intro 1675
mp 261 467 1676
intro 1677
dne 1678
mp 245 1679 467
= 142 109
imp 1681 76
all 1682
imp 1683 76
= 1637 109
imp 1685 76
imp 1684 1686
imp 1687 76
+ 1463 17
= 1689 291
imp 1690 76
all 1691
imp 1692 76
imp 1693 76
imp 1684 1694
imp 1695 76
imp 316 1691
imp 1697 76
* 291 109
+ 1699 1
= 1700 459
imp 1701 76
imp 1310 1702
imp 1703 76
imp 512 76
imp 1146 1705
= 142 291
imp 1707 76
all 1708
imp 1709 76
+ 317 5
= 1711 291
imp 1712 76
imp 1710 1713
imp 1714 76
= 312 459
imp 1716 76
all 1717
imp 1718 76
+ 1699 17
= 1720 459
imp 1721 76
imp 1719 1722
imp 1723 76
* 291 5
+ 1725 1
= 1726 459
imp 1727 76
imp 1310 1728
imp 1729 76
= 109 5
imp 1731 335
imp 1732 76
imp 1730 1733
imp 1724 1734
= 290 474
imp 1736 76
all 1737
imp 1738 76
* 459 291
+ 1740 94
= 1741 474
imp 1742 76
imp 1739 1743
imp 1744 76
= 480 474
imp 1746 76
imp 478 1747
imp 1748 76
= 291 5
imp 1146 76
imp 1750 1751
imp 1752 76
imp 1749 1753
imp 1745 1754
all 1755
= 312 481
imp 1757 76
all 1758
imp 1759 76
* 474 459
+ 1761 17
= 1762 481
imp 1763 76
imp 1760 1764
imp 1765 76
= 681 481
imp 1767 76
imp 619 1768
imp 1769 76
= 459 5
imp 1771 335
imp 1772 76
imp 1770 1773
imp 1766 1774
all 1775
all 1776
= 312 495
imp 1778 76
all 1779
imp 1780 76
* 481 94
+ 1782 17
= 1783 495
imp 1784 76
imp 1781 1785
imp 1786 76
* 481 5
+ 1788 1
= 1789 495
imp 1790 76
imp 1000 1791
imp 1792 76
imp 1793 337
imp 1787 1794
all 1795
all 1796
all 1797
= 318 954
imp 1799 76
imp 316 1800
imp 1801 76
= 328 954
imp 1803 76
imp 326 1804
imp 1805 76
imp 1806 337
imp 1802 1807
all 1808
all 1809
all 1810
all 1811
spec 344 291 467
spec 1812 109 1813
spec 1798 94 1814
spec 1777 5 1815
spec 1756 1 1816
spec 1735 17 1817
mp 1715 1818 467
mp 1698 1819 467
mp 512 467 467
intro 1821
intro 1822
mp 1706 1820 1823
intro 1824
dne 1825
subst 1704 5 17 1826 467
intro 1827
mp 316 467 467
mp 1690 1829 467
intro 1830
mp 1698 1828 1831
mp 322 467 1832
intro 1833
gen 1834
mp 1692 467 1835
intro 1836
dne 1837
intro 1838
mp 1693 467 467
intro 1840
intro 1841
mp 1695 467 1842
intro 1843
dne 1844
mp 1693 1839 1845
intro 1846
mp 1684 467 467
intro 1848
intro 1849
mp 1695 467 1850
intro 1851
dne 1852
mp 1684 1847 1853
intro 1854
imp 757 591
imp 1450 1696
imp 1857 76
imp 1856 1858
mp 1857 467 467
intro 1860
intro 1861
mp 1859 467 1862
intro 1863
dne 1864
mp 1450 1865 467
mp 1696 1855 1866
intro 1867
mp 252 467 467
intro 1869
intro 1870
mp 254 467 1871
intro 1872
dne 1873
mp 252 1868 1874
intro 1875
mp 249 467 467
intro 1877
intro 1878
mp 254 467 1879
intro 1880
dne 1881
mp 249 1876 1882
intro 1883
mp 255 1884 467
mp 1688 467 1885
intro 1886
gen 1887
mp 257 1680 1888
intro 1889
dne 1890
intro 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
gen 1897
mp 413 1673 1898
intro 1899
imp 99 76
= 13 17
spec 400 5 467
+ 5 17
= 1904 1
mp 394 467 467
intro 1906
intro 1907
mp 397 467 1908
intro 1909
dne 1910
= 110 5
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
= 8 109
imp 1917 76
all 1918
imp 1919 76
imp 1916 1920
spec 179 17 467
spec 1921 5 1922
mp 1901 1923 467
mp 393 1911 1924
spec 15 1 467
spec 14 5 1926
subst 1905 8 17 1925 1927
mp 1902 1903 1928
intro 1929
mp 402 467 1930
intro 1931
mp 395 467 467
intro 1933
intro 1934
mp 397 467 1935
intro 1936
dne 1937
mp 99 1938 467
subst 1147 1 0 1939 1172
subst 1920 0 1 1940 1620
mp 402 467 1941
intro 1942
mp 1901 1932 1943
intro 1944
dne 1945
intro 1946
gen 1947
gen 1948
gen 1949
mp 406 1900 1950
intro 1951
imp 194 832
spec 162 0 467
spec 1953 17 1954
= 190 141
imp 1956 76
all 1957
imp 1958 76
imp 159 194
imp 1959 1960
imp 90 194
imp 272 1962
all 1963
spec 107 189 467
spec 1964 166 1965
spec 1961 17 1966
imp 84 200
spec 148 0 467
spec 1968 1 1969
spec 84 1 467
mp 84 1970 1971
mp 200 1967 1972
mp 224 467 467
intro 1974
intro 1975
mp 228 467 1976
intro 1977
dne 1978
mp 224 1973 1979
mp 245 1955 1980
refl 17
law 1982
subst 365 17 0 467 1983
mp 1613 1981 1984
intro 1985
dne 1986
intro 1987
mp 366 467 1988
mp 224 467 1979
spec 369 5 467
mp 228 467 1631
intro 1992
dne 1993
mp 226 1991 1994
intro 1995
mp 371 1990 1996
intro 1997
intro 1998
mp 375 1989 1999
intro 2000
intro 2001
gen 2002
gen 2003
gen 2004
gen 2005
mp 389 1952 2006
intro 2007
= 312 109
imp 2009 76
all 2010
imp 2011 76
imp 2012 355
imp 2013 76
imp 531 76
imp 86 2015
+ 327 94
= 2017 291
imp 2018 76
imp 1276 2019
imp 2020 76
+ 1479 109
= 2022 459
imp 2023 76
imp 702 2024
imp 2025 76
imp 587 76
imp 37 2027
imp 2028 76
imp 1730 2029
imp 2026 2030
= 708 474
imp 2032 76
all 2033
imp 2034 76
* 459 94
+ 2036 291
= 2037 474
imp 2038 76
imp 2035 2039
imp 2040 76
= 291 1
imp 2042 76
imp 333 2043
imp 2044 76
imp 1749 2045
imp 2041 2046
all 2047
* 474 109
+ 2049 17
= 2050 481
imp 2051 76
imp 1760 2052
imp 2053 76
imp 1770 1733
imp 2054 2055
all 2056
all 2057
spec 1798 5 1814
spec 2058 94 2059
spec 2048 1 2060
spec 2031 17 2061
mp 2021 2062 467
mp 1698 2063 467
mp 531 467 467
intro 2065
intro 2066
mp 2016 2064 2067
intro 2068
dne 2069
intro 2070
mp 1698 2071 1831
mp 531 467 2072
intro 2073
gen 2074
mp 1692 467 2075
intro 2076
dne 2077
intro 2078
mp 1693 2079 1845
intro 2080
mp 1684 2081 1853
intro 2082
= 0 94
imp 2084 76
= 2 109
imp 2086 76
all 2087
imp 2088 76
spec 834 94 835
spec 84 94 467
mp 2089 2090 2091
subst 164 0 94 467 840
mp 757 467 2093
intro 2094
mp 2085 2092 2095
mp 1450 1865 2096
mp 1696 2083 2097
intro 2098
mp 2012 467 467
mp 354 2100 467
intro 2101
mp 2014 2099 2102
mp 37 467 2103
intro 2104
gen 2105
mp 356 467 2106
intro 2107
dne 2108
intro 2109
mp 357 467 467
intro 2111
intro 2112
mp 359 467 2113
intro 2114
dne 2115
mp 357 2110 2116
intro 2117
mp 351 467 467
intro 2119
intro 2120
mp 359 467 2121
intro 2122
dne 2123
mp 351 2118 2124
intro 2125
mp 361 467 467
intro 2127
intro 2128
mp 363 467 2129
intro 2130
dne 2131
mp 245 2132 1625
mp 360 2126 2133
mp 86 467 2134
intro 2135
subst 1147 1 94 1645 1172
mp 347 467 467
intro 2138
intro 2139
mp 363 467 2140
intro 2141
dne 2142
mp 239 2143 467
subst 334 94 1 2137 2144
mp 86 467 2145
intro 2146
mp 1580 2136 2147
intro 2148
dne 2149
intro 2150
intro 2151
gen 2152
gen 2153
gen 2154
gen 2155
mp 384 2008 2156
intro 2157
= 291 166
imp 2159 76
all 2160
spec 195 109 467
= 190 202
imp 2163 76
all 2164
imp 2165 76
= 190 289
imp 2167 76
all 2168
imp 2169 76
= 290 5
imp 2171 76
all 2172
imp 2173 76
imp 2174 194
imp 2170 2175
spec 1964 141 1965
spec 2176 109 2177
spec 1968 17 1969
mp 1618 2179 1620
mp 2166 2178 2180
intro 1829
intro 2182
mp 321 467 2183
intro 2184
dne 2185
mp 316 2181 2186
mp 1152 2162 2187
= 109 17
imp 333 76
imp 2189 2190
imp 2191 76
= 290 6
imp 2193 76
all 2194
imp 2195 76
* 166 109
+ 2197 94
= 2198 459
imp 2199 76
imp 2196 2200
imp 2201 76
* 166 17
+ 2203 5
= 2204 459
imp 2205 76
imp 146 2206
imp 2207 76
= 95 291
imp 2209 76
all 2210
imp 2211 76
= 733 94
imp 2213 76
all 2214
imp 2215 76
imp 779 2042
imp 910 2217
spec 187 109 467
spec 2218 17 2219
= 312 141
imp 2221 76
all 2222
imp 2223 76
* 6 94
+ 2225 17
= 2226 474
+ 51 109
= 2228 474
imp 2229 1920
imp 2227 2230
imp 2224 2231
= 290 202
imp 2233 76
all 2234
imp 2235 76
* 141 5
+ 2237 94
= 2238 481
* 141 1
+ 2240 291
= 2241 481
imp 2242 177
imp 2239 2243
imp 2236 2244
all 2245
= 556 289
imp 2247 76
all 2248
imp 2249 76
* 202 5
+ 2251 109
= 2252 495
+ 207 17
= 2254 495
imp 2255 177
imp 2253 2256
imp 2250 2257
all 2258
all 2259
= 298 954
= 301 954
imp 2262 177
imp 2261 2263
imp 296 2264
all 2265
all 2266
all 2267
= 298 1030
= 301 1030
imp 2270 177
imp 2269 2271
imp 296 2272
all 2273
all 2274
all 2275
all 2276
spec 310 459 467
spec 2277 1 2278
spec 2268 5 2279
spec 2260 94 2280
spec 2246 17 2281
spec 2232 109 2282
mp 146 2283 467
mp 2205 2284 467
mp 2199 2285 467
mp 2216 2220 2286
= 556 141
imp 2288 76
all 2289
imp 2290 76
* 6 291
+ 2292 109
= 2293 474
+ 51 17
= 2295 474
imp 2296 779
imp 2294 2297
imp 2291 2298
= 708 202
imp 2300 76
all 2301
imp 2302 76
+ 2237 291
= 2304 481
+ 2240 94
= 2306 481
imp 2307 177
imp 2305 2308
imp 2303 2309
all 2310
s 474
+ 2312 1
= 2313 289
imp 2314 76
all 2315
imp 2316 76
+ 2251 459
= 2318 495
imp 2319 2256
imp 2317 2320
all 2321
all 2322
spec 2268 94 2279
spec 2323 5 2324
spec 2311 109 2325
spec 2299 17 2326
mp 2196 2327 467
mp 2199 2328 467
mp 2205 2329 467
mp 2212 2287 2330
mp 2189 467 2331
+ 2197 5
= 2198 2333
= 1121 42
imp 2335 2189
+ 1 291
= 2337 13
imp 2338 1750
all 2339
spec 46 94 467
spec 2340 5 2341
spec 2336 2197 2342
= 2293 1
= 474 1
= 2226 2295
refl 109
law 2347
subst 648 109 17 2331 2348
refl 2204
law 2350
subst 2346 17 109 2349 2351
= 1 2226
subst 2353 2204 459 467 2351
subst 2345 2204 2333 2352 2354
subst 2344 459 2333 2355 467
mp 2334 2343 2356
mp 333 2332 2357
intro 2358
intro 2359
mp 2205 467 467
intro 2361
intro 2362
mp 2207 467 2363
intro 2364
dne 2365
mp 2205 2360 2366
intro 2367
mp 146 467 467
intro 2369
intro 2370
mp 2207 467 2371
intro 2372
dne 2373
mp 146 2368 2374
intro 2375
= 312 5
imp 2377 76
all 2378
imp 2379 76
+ 1547 17
= 2381 474
imp 2382 76
imp 2380 2383
imp 2384 76
subst 2385 291 166 467 467
mp 2208 2376 2386
intro 2387
mp 2199 467 467
intro 2389
intro 2390
mp 2201 467 2391
intro 2392
dne 2393
mp 2199 2388 2394
intro 2395
mp 2196 467 467
intro 2397
intro 2398
mp 2201 467 2399
intro 2400
dne 2401
mp 2196 2396 2402
intro 2403
+ 1079 109
= 2405 474
imp 2406 76
imp 716 2407
imp 2408 76
subst 2409 291 166 467 467
mp 2202 2404 2410
mp 2192 467 2411
intro 2412
gen 2413
mp 2161 2188 2414
intro 2415
dne 2416
intro 2417
intro 2418
gen 2419
gen 2420
gen 2421
gen 2422
gen 2423
gen 2424
mp 345 2158 2425
intro 2426
* 292 17
+ 2428 109
s 2429
+ 2430 1
= 2431 2429
imp 2432 76
all 2433
imp 2434 76
spec 154 298 467
* 292 5
+ 2437 94
+ 2438 1
= 2439 2429
imp 2440 76
all 2441
imp 2442 76
= 2431 2438
imp 2444 76
all 2445
imp 2446 76
* 703 94
+ 2448 291
s 2449
+ 2450 1
* 703 17
+ 2452 109
= 2451 2453
imp 2454 76
all 2455
imp 2456 76
+ 2453 1
= 2458 5
imp 2459 76
all 2460
imp 2461 76
= 2451 5
imp 2463 76
all 2464
imp 2465 76
imp 2462 2466
imp 2457 2467
* 2312 109
+ 2469 459
s 2470
+ 2471 1
= 2472 17
imp 2473 76
all 2474
imp 2475 76
= 2472 5
imp 2477 76
all 2478
imp 2479 76
imp 90 2480
imp 2476 2481
all 2482
s 298
spec 107 2484 467
spec 2483 301 2485
spec 2468 298 2486
+ 2428 292
+ 2488 1
= 2489 2438
imp 2490 76
all 2491
imp 2492 76
= 2431 2488
imp 2494 76
all 2495
imp 2496 76
+ 2448 703
= 2451 2498
imp 2499 76
all 2500
imp 2501 76
+ 2498 1
= 2503 5
imp 2504 76
all 2505
imp 2506 76
imp 2507 2466
imp 2502 2508
+ 297 289
spec 2483 2510 2485
spec 2509 301 2511
+ 2428 289
+ 2513 1
= 2514 2488
imp 2515 76
all 2516
imp 2517 76
= 2431 2513
imp 2519 76
all 2520
imp 2521 76
+ 2448 292
= 2451 2523
imp 2524 76
all 2525
imp 2526 76
+ 2523 1
= 2528 5
imp 2529 76
all 2530
imp 2531 76
imp 2532 2466
imp 2527 2533
+ 297 202
spec 2483 2535 2485
spec 2534 2510 2536
= 2484 2535
= 2430 1
imp 2539 2466
spec 92 2484 467
spec 2540 2535 2541
= 1 2513
addS 297 94
law 2544
refl 2535
law 2546
subst 2543 2535 2484 2545 2547
mp 2538 2542 2548
mp 2522 2537 2549
+ 2428 1
= 2551 2428
imp 2552 76
all 2553
imp 2554 76
+ 2448 1
= 2556 2448
imp 2557 76
all 2558
imp 2559 76
+ 2448 5
= 2528 2561
imp 2562 76
all 2563
imp 2564 76
imp 716 2565
imp 2560 2566
+ 2469 1
= 2568 2469
imp 2569 76
all 2570
imp 2571 76
+ 2469 17
+ 2573 1
+ 2469 5
= 2574 2575
imp 2576 76
all 2577
imp 2578 76
imp 90 2579
imp 2572 2580
all 2581
s 481
* 2583 291
+ 2584 1
= 2585 94
imp 2586 76
all 2587
imp 2588 76
+ 2584 17
+ 2590 1
= 2591 117
imp 2592 76
all 2593
imp 2594 76
imp 90 2595
imp 2589 2596
all 2597
all 2598
spec 126 297 467
spec 2599 297 2600
spec 2582 202 2601
spec 2567 289 2602
spec 79 297 467
mp 2555 2603 2604
mp 296 2605 467
mp 2518 2550 2606
mp 2497 2512 2607
+ 2437 1
= 2609 2438
imp 2610 76
all 2611
imp 2612 76
= 2489 2437
imp 2614 76
all 2615
imp 2616 76
= 2503 2452
imp 2618 76
all 2619
imp 2620 76
+ 2452 1
= 2622 5
imp 2623 76
all 2624
imp 2625 76
imp 2626 2507
imp 2621 2627
+ 2469 2312
+ 2629 1
= 2630 17
imp 2631 76
all 2632
imp 2633 76
= 2630 5
imp 2635 76
all 2636
imp 2637 76
imp 90 2638
imp 2634 2639
all 2640
spec 107 2510 467
spec 2641 300 2642
spec 2628 301 2643
* 292 141
+ 2645 1
= 2646 2437
imp 2647 76
all 2648
imp 2649 76
= 2489 2645
imp 2651 76
all 2652
imp 2653 76
* 703 202
= 2503 2655
imp 2656 76
all 2657
imp 2658 76
+ 2655 1
= 2660 5
imp 2661 76
all 2662
imp 2663 76
imp 2664 2507
imp 2659 2665
* 289 6
spec 2641 2667 2642
spec 2666 300 2668
= 2510 2667
= 2488 1
imp 2671 2507
spec 92 2510 467
spec 2672 2667 2673
= 1 2645
mulS 289 5
law 2676
refl 2667
law 2678
subst 2675 2667 2510 2677 2679
mp 2670 2674 2680
mp 2654 2669 2681
= 556 292
imp 2683 76
all 2684
imp 2685 76
= 708 703
imp 2687 76
all 2688
imp 2689 76
* 703 5
= 2660 2691
imp 2692 76
all 2693
imp 2694 76
imp 2380 2695
imp 2690 2696
= 2313 2312
imp 2698 76
all 2699
imp 2700 76
* 2312 17
+ 2702 1
* 2312 5
= 2703 2704
imp 2705 76
all 2706
imp 2707 76
imp 90 2708
imp 2701 2709
all 2710
+ 2583 1
= 2712 94
imp 2713 76
all 2714
imp 2715 76
* 2583 17
+ 2717 1
= 2718 130
imp 2719 76
all 2720
imp 2721 76
imp 90 2722
imp 2716 2723
all 2724
all 2725
spec 139 289 467
spec 2726 289 2727
spec 2711 6 2728
spec 2697 1 2729
spec 79 289 467
mp 2686 2730 2731
mp 159 2732 467
mp 2650 2682 2733
mp 2617 2644 2734
= 301 301
spec 2611 17 467
refl 301
law 2738
mp 2736 2737 2739
intro 2740
mp 2613 2735 2741
mp 2493 2608 2742
mp 2447 2487 2743
= 301 298
= 2438 1
imp 2746 2462
spec 92 301 467
spec 2747 298 2748
= 1 2429
refl 298
law 2751
subst 2750 298 291 467 2752
subst 2746 291 298 2753 467
mp 2745 2749 2754
mp 2443 2744 2755
mp 2435 2436 2756
intro 2757
imp 177 76
spec 287 1 467
spec 286 5 2760
mp 2759 2761 467
mp 159 2758 2762
intro 2763
dne 2764
intro 2765
intro 2766
intro 2767
gen 2768
gen 2769
gen 2770
gen 2771
gen 2772
gen 2773
mp 311 2427 2774
intro 2775
imp 1147 76
spec 183 1 467
spec 182 5 2778
imp 103 76
imp 2780 402
spec 179 5 467
spec 2781 1 2782
mp 173 2783 467
mp 177 2779 2784
imp 334 103
spec 92 5 467
spec 2786 1 2787
subst 1147 1 5 467 1172
mp 86 2788 2789
mp 90 467 2790
intro 2791
mp 2777 2785 2792
intro 2793
gen 2794
gen 2795
mp 288 2776 2796
intro 2797
= 225 109
imp 2799 76
imp 224 2800
imp 2801 76
imp 2802 76
all 2803
imp 2804 76
imp 2805 76
all 2806
imp 2807 76
imp 194 2808
spec 237 5 467
spec 2809 1 2810
spec 834 1 835
mp 84 2812 1971
subst 164 0 1 467 840
mp 164 467 2814
intro 2815
mp 832 2813 2816
mp 194 2811 2817
imp 1424 76
imp 757 164
imp 332 76
all 2821
imp 2822 76
imp 1450 2823
imp 2824 76
imp 2820 2825
imp 2826 76
imp 2827 76
all 2828
imp 2829 76
spec 2828 5 467
imp 255 1593
imp 332 1491
all 2833
imp 1603 1517
all 2835
all 2836
spec 266 94 467
spec 2837 17 2838
spec 2834 5 2839
spec 2832 1 2840
mp 229 2841 467
mp 262 2831 2842
intro 2843
mp 2830 467 2844
intro 2845
gen 2846
mp 231 467 2847
intro 2848
dne 2849
mp 2819 467 2850
intro 2851
gen 2852
mp 234 2818 2853
intro 2854
dne 2855
mp 279 467 2856
intro 2857
= 0 0
imp 164 2859
* 5 0
+ 2861 1
= 2862 17
imp 2863 76
imp 285 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 194 2869
imp 2870 76
imp 2860 2871
imp 2872 76
spec 277 0 467
intro 840
mp 2860 467 2875
spec 1953 1 1954
mp 194 2877 467
subst 1147 1 0 467 1172
mp 831 2878 2879
intro 2880
dne 2881
intro 2882
mp 2870 2876 2883
intro 2884
mp 2873 2874 2885
intro 2886
mp 279 467 2887
intro 2888
mp 165 2858 2889
intro 2890
dne 2891
gen 2892
gen 2893
mp 281 2798 2894
intro 2895
mp 241 467 1988
spec 256 1 467
mp 229 2898 467
intro 2899
intro 2900
mp 259 2897 2901
intro 2902
intro 2903
gen 2904
gen 2905
gen 2906
gen 2907
mp 267 2896 2908
intro 2909
spec 195 1 467
mp 194 2911 467
imp 1418 76
all 2913
imp 2914 76
imp 1427 76
all 2916
imp 2917 76
refl 5
law 2919
subst 420 5 166 467 2920
= 7 141
imp 2922 76
all 2923
imp 2924 76
+ 2240 5
= 2926 109
imp 2927 76
all 2928
imp 2929 76
imp 2930 76
imp 2925 2931
imp 2932 76
imp 2933 76
all 2934
spec 219 1 467
spec 218 17 2936
= 7 289
imp 2938 76
all 2939
imp 2940 76
+ 2251 1
= 2942 291
imp 2943 76
imp 2941 2944
imp 2945 76
imp 2946 76
all 2947
imp 2948 76
imp 2949 76
all 2950
imp 2951 76
= 7 292
imp 2953 76
all 2954
imp 2955 76
+ 297 1
= 2957 459
imp 2958 76
imp 2956 2959
imp 2960 76
imp 2961 76
all 2962
imp 2963 76
imp 2964 76
all 2965
imp 2966 76
spec 2965 1 467
= 142 202
imp 2969 76
all 2970
imp 2971 76
imp 2972 2928
imp 2973 76
spec 2947 5 467
mp 2972 467 467
mp 2927 2976 467
intro 2977
mp 2974 2975 2978
intro 2979
mp 2949 2968 2980
intro 2981
mp 2967 467 2982
intro 2983
gen 2984
mp 2929 467 2985
intro 2986
dne 2987
intro 2988
mp 2930 467 467
intro 2990
intro 2991
mp 2932 467 2992
intro 2993
dne 2994
mp 2930 2989 2995
intro 2996
mp 2925 467 467
intro 2998
intro 2999
mp 2932 467 3000
intro 3001
dne 3002
mp 2925 2997 3003
intro 3004
mp 2933 3005 467
mp 2952 467 3006
intro 3007
gen 3008
mp 2935 2937 3009
intro 3010
dne 3011
subst 2918 166 5 2921 3012
mp 2915 467 3013
intro 3014
gen 3015
mp 169 2912 3016
intro 3017
dne 3018
intro 3019
gen 3020
gen 3021
mp 238 2910 3022
intro 3023
= 208 141
imp 3025 76
all 3026
imp 3027 76
imp 3028 76
imp 206 3029
imp 3030 76
imp 3031 76
all 3032
imp 3033 76
imp 218 3034
all 3035
= 2926 0
imp 3037 76
all 3038
imp 3039 76
imp 3040 76
imp 2925 3041
imp 3042 76
imp 3043 76
all 3044
imp 3045 76
ind 218
+ 51 0
= 3048 0
imp 3049 76
all 3050
imp 3051 76
imp 3052 76
imp 200 3053
imp 3054 76
spec 3044 0 467
spec 200 1 467
mp 200 467 3057
* 166 0
+ 3059 0
= 3060 0
spec 3050 0 467
* 6 0
+ 3063 0
= 3064 1
mul0 166
law 3066
add0 3059
law 3068
subst 3065 3059 0 3067 3069
mp 3061 3062 3070
intro 3071
mp 3052 3058 3072
intro 3073
mp 3055 3056 3074
intro 3075
mp 3046 3047 3076
+ 300 5
= 3078 202
imp 3079 76
all 3080
imp 3081 76
imp 3082 76
imp 2941 3083
imp 3084 76
imp 3085 76
all 3086
imp 3087 76
mp 212 467 467
intro 3089
intro 3090
mp 214 467 3091
intro 3092
dne 3093
* 292 1
+ 3095 5
= 3096 289
imp 3097 76
all 3098
imp 3099 76
imp 3100 76
imp 2956 3101
imp 3102 76
imp 3103 76
all 3104
imp 3105 76
= 6 202
imp 3107 76
s 141
+ 3109 1
= 3110 289
imp 3111 76
all 3112
imp 3113 76
+ 300 141
= 3115 202
imp 3116 76
all 3117
imp 3118 76
imp 3119 76
imp 3114 3120
imp 3121 76
spec 3104 6 467
= 142 289
imp 3124 76
all 3125
imp 3126 76
= 141 1
imp 3128 76
s 202
+ 3130 1
= 3131 5
imp 3132 76
all 3133
imp 3134 76
imp 3129 3135
imp 2380 3136
spec 183 6 467
spec 3137 202 3138
mp 3127 3139 467
mp 3108 3140 467
mp 3114 467 3141
+ 207 6
= 3143 141
spec 3117 1 467
+ 297 141
= 3146 1
s 208
+ 297 17
s 3149
= 3150 166
refl 3148
law 3152
subst 3151 208 17 467 3153
addS 207 5
law 3155
subst 3147 3148 141 3154 3156
mp 3144 3145 3157
intro 3158
mp 3119 3142 3159
intro 3160
mp 3122 3123 3161
intro 3162
mp 3106 467 3163
intro 3164
+ 300 0
= 3166 202
imp 3167 76
all 3168
imp 3169 76
imp 3170 76
imp 2170 3171
imp 3172 76
spec 3104 0 467
spec 200 94 467
mp 2170 467 3175
* 202 166
+ 3177 0
= 3178 141
spec 3168 166 467
+ 2667 0
= 3181 1
+ 207 202
= 2510 1
+ 57 1
+ 57 141
= 3185 3186
= 1 289
= 1 141
refl 6
law 3190
subst 3189 6 202 467 3191
refl 202
law 3193
subst 3188 202 6 3192 3194
+ 51 6
refl 3196
law 3197
subst 3187 6 202 3195 3198
subst 3184 3143 141 3157 3199
mulS 202 1
law 3201
add0 3177
law 3203
subst 3182 3177 3183 3202 3204
subst 3182 3183 141 3200 3205
mp 3179 3180 3206
intro 3207
mp 3170 3176 3208
intro 3209
mp 3173 3174 3210
intro 3211
mp 3106 467 3212
intro 3213
mp 3108 3165 3214
intro 3215
dne 3216
mp 3106 467 3217
intro 3218
gen 3219
mp 211 3094 3220
intro 3221
dne 3222
intro 3223
mp 206 467 467
intro 3225
intro 3226
mp 214 467 3227
intro 3228
dne 3229
mp 206 3224 3230
mp 3088 467 3231
intro 3232
gen 3233
mp 217 467 3234
intro 3235
dne 3236
intro 3237
gen 3238
mp 3036 3077 3239
gen 3240
mp 220 3024 3241
intro 3242
gen 1972
mp 201 3243 3244
intro 3245
spec 171 1 467
mp 165 3247 2881
intro 3248
gen 3249
mp 196 3246 3250
intro 3251
= 142 17
imp 3253 76
all 3254
imp 3255 76
spec 154 5 467
= 312 17
imp 3258 76
all 3259
imp 3260 76
imp 90 2380
imp 3261 3262
= 290 17
imp 3264 76
all 3265
imp 3266 76
imp 90 2174
imp 3267 3268
all 3269
spec 107 6 467
spec 3270 1 3271
spec 3263 5 3272
imp 335 2380
imp 103 3274
spec 183 5 467
spec 3275 1 3276
mp 90 3277 467
mp 160 3278 467
mp 159 3273 3279
mp 177 3280 467
mp 3256 3257 3281
intro 3282
dne 3283
intro 3284
intro 3285
gen 3286
gen 3287
mp 188 3252 3288
intro 3289
mp 165 3247 467
= 290 94
imp 3292 76
all 3293
imp 3294 76
spec 3293 1 467
+ 289 5
= 3297 1
= 1 115
refl 117
law 3300
subst 3299 117 17 467 3301
subst 365 17 117 3302 1983
= 3297 110
+ 189 859
+ 94 166
+ 109 6
= 1 3307
= 3307 1
+ 94 190
+ 189 5
+ 109 3311
= 3312 1
+ 189 95
+ 109 5
+ 189 3315
= 3316 190
= 110 1121
spec 15 94 467
spec 3318 1 3319
refl 3314
law 3321
subst 3317 95 859 3320 3322
+ 109 190
+ 189 110
= 3324 3325
+ 291 8
+ 5 733
= 3327 3328
all 3329
spec 34 94 467
spec 3330 189 3331
spec 3326 1 3332
subst 3313 3314 3305 3323 3333
= 3307 110
= 6 1
+ 1 189
spec 14 189 1926
+ 5 189
= 1 3339
= 3339 1
+ 1 0
s 3342
+ 5 0
s 3344
= 3345 166
add0 1
law 3347
refl 3343
law 3349
subst 3346 3342 1 3348 3350
addS 1 0
law 3352
subst 3341 3343 166 3351 3353
refl 3337
law 3355
subst 3340 3337 166 3354 3356
subst 3336 3337 190 3338 3357
refl 3306
law 3359
subst 3335 166 190 3358 3360
subst 3309 3310 3305 3334 3361
subst 3308 3306 3305 3362 3360
+ 189 94
+ 3364 1
+ 189 109
+ 3366 5
= 3367 1
+ 3366 1
= 3369 3325
+ 3311 1
+ 189 8
= 3371 3372
all 3373
spec 23 189 467
spec 3374 94 3375
spec 3370 1 3376
subst 3368 3314 3305 3323 3377
= 3297 13
= 289 1
+ 94 189
spec 3318 189 3319
+ 109 189
= 1 3383
= 3383 1
+ 94 0
s 3386
+ 109 0
s 3388
= 3389 166
add0 94
law 3391
refl 3387
law 3393
subst 3390 3386 94 3392 3394
addS 94 0
law 3396
subst 3385 3387 202 3395 3397
refl 3381
law 3399
subst 3384 3381 202 3398 3400
subst 3380 3381 3364 3382 3401
refl 312
law 3403
subst 3379 202 3364 3402 3404
subst 3298 3365 3305 3378 3405
subst 3298 3305 3306 3363 3406
subst 3304 166 5 2921 3407
subst 3298 117 17 3303 3408
mp 3258 3296 3409
intro 3410
mp 3295 467 3411
intro 3412
gen 3413
mp 169 3291 3414
intro 3415
dne 3416
mp 3261 467 3417
intro 3418
= 94 95
= 1 3386
+ 17 0
add0 17
law 3423
refl 3422
law 3425
subst 3421 3422 17 3424 3426
subst 3420 0 1 2879 3427
subst 1146 25 5 467 3428
mp 37 467 3429
intro 3430
dne 3431
mp 3261 467 3432
intro 3433
mp 165 3419 3434
intro 3435
dne 3436
mp 3261 467 3437
intro 3438
gen 3439
mp 89 467 3440
intro 3441
dne 3442
intro 3443
intro 3444
gen 3445
gen 3446
mp 184 3290 3447
intro 3448
imp 159 76
= 8 141
imp 3451 76
all 3452
imp 3453 76
imp 3450 3454
all 3455
imp 179 3456
all 3457
imp 84 76
= 8 0
imp 3460 76
all 3461
imp 3462 76
imp 3459 3463
all 3464
ind 179
mp 84 467 1971
intro 3467
dne 3468
intro 3469
gen 3470
mp 3465 3466 3471
= 25 202
imp 3473 76
all 3474
imp 3475 76
= 8 289
imp 3477 76
all 3478
imp 3479 76
spec 148 1 467
spec 147 17 3481
spec 1921 1 467
imp 1915 2196
spec 148 17 467
spec 3484 1 3485
mp 103 3486 467
subst 2174 166 5 2921 3487
mp 3261 467 3488
intro 3489
mp 2780 3483 3490
mp 402 3482 3491
subst 3480 166 5 2921 3492
mp 3476 467 3493
intro 3494
gen 3495
mp 169 3291 3496
intro 3497
dne 3498
mp 3454 467 3499
intro 3500
= 8 202
imp 3502 76
all 3503
imp 3504 76
spec 84 6 467
subst 3505 0 1 2879 3506
mp 3454 467 3507
intro 3508
mp 165 3501 3509
intro 3510
dne 3511
intro 3512
gen 3513
intro 3514
gen 3515
mp 3458 3472 3516
mp 180 3449 3517
intro 3518
= 166 0
imp 3520 76
= 6 166
imp 3522 76
all 3523
imp 3524 76
imp 3521 3525
imp 171 3526
all 3527
imp 2859 76
= 0 166
imp 3530 76
all 3531
imp 3532 76
imp 3529 3533
ind 171
mp 2859 467 840
intro 3536
dne 3537
intro 3538
mp 3534 3535 3539
= 166 166
spec 3523 1 467
refl 166
law 3543
mp 3541 3542 3544
intro 3545
intro 3546
intro 3547
gen 3548
mp 3528 3540 3549
mp 172 3519 3550
intro 3551
mp 159 3273 467
spec 92 1 467
spec 91 5 3554
subst 420 5 1 467 2920
mp 1147 3555 3556
mp 177 3553 3557
mp 3256 3257 3558
intro 3559
intro 3560
gen 3561
gen 3562
mp 163 3552 3563
intro 3564
nz 1
law 3566
+ 5 166
= 3568 3344
+ 1 6
= 3570 3342
= 6 0
imp 3571 3572
+ 1 141
= 3574 13
= 141 5
imp 3575 3576
all 3577
spec 46 166 467
spec 3578 0 3579
spec 3573 5 3580
+ 17 6
= 3582 1
+ 141 5
= 3584 1
= 1 3422
add0 5
law 3587
refl 3344
law 3589
subst 3586 3344 5 3588 3590
subst 3585 5 3344 3591 467
+ 189 13
= 1 3584
+ 189 17
+ 3595 5
= 3596 1
+ 189 18
= 3598 190
spec 1556 1 1557
refl 3372
law 3601
subst 3599 8 13 3600 3602
+ 3595 1
+ 189 25
= 3604 3605
spec 3374 5 3375
spec 3606 1 3607
subst 3597 3372 3593 3603 3608
= 3584 13
spec 1556 189 1557
+ 17 189
= 1 3612
= 3612 1
s 3422
= 3615 166
refl 3345
law 3617
subst 3616 3344 5 3588 3618
addS 5 0
law 3620
subst 3614 3345 6 3619 3621
refl 3339
law 3623
subst 3613 3339 6 3622 3624
subst 3128 3339 3311 3611 3625
refl 7
law 3627
subst 3610 6 3311 3626 3628
subst 3585 3371 3593 3609 3629
subst 3594 7 3593 3630 3628
+ 5 190
+ 17 3311
= 3633 1
+ 17 190
= 3635 3605
+ 94 8
+ 5 95
= 3637 3638
all 3639
spec 34 5 467
spec 3640 189 3641
spec 3636 1 3642
subst 3634 3372 3593 3603 3643
= 3582 25
refl 3568
law 3646
subst 3645 166 190 3358 3647
subst 3583 3632 3593 3644 3648
subst 3583 3593 7 3631 3649
subst 3583 7 3344 3592 3650
mp 3569 3581 3651
mp 3520 3567 3652
mp 76 467 3653
intro 3654
gen 3655
mp 152 467 3656
intro 3657
dne 3658
intro 3659
gen 3660
mp 155 3565 3661
intro 3662
spec 2222 1 467
+ 202 5
= 3665 166
subst 1350 25 5 467 1368
subst 420 5 25 3667 2920
= 3665 1
+ 189 42
s 25
s 117
= 1 3672
= 3672 1
+ 42 189
+ 5 94
+ 3676 189
= 3677 1
+ 1 3595
= 3632 3372
spec 34 1 467
spec 33 189 3681
spec 3680 17 3682
+ 1 3612
+ 5 3381
= 3685 8
= 95 859
spec 15 17 467
spec 3687 189 3688
refl 3684
law 3690
subst 3686 3612 3595 3689 3691
+ 3676 1
= 3693 3638
spec 23 1 467
spec 22 17 3695
spec 3694 189 3696
subst 3678 3684 3679 3692 3697
subst 3678 3679 3670 3683 3698
s 42
= 1 3677
+ 42 0
s 3702
+ 3676 0
s 3704
= 3705 166
add0 42
law 3707
refl 3703
law 3709
subst 3706 3702 42 3708 3710
addS 42 0
law 3712
subst 3678 3703 3700 3711 3713
refl 3675
law 3715
subst 3701 3675 3700 3714 3716
= 3672 166
spec 3687 1 3688
refl 3671
law 3720
subst 3718 25 42 3719 3721
subst 3674 3700 3675 3717 3722
subst 3674 3675 3670 3699 3723
subst 3673 3671 3670 3724 3721
+ 3364 5
= 3726 1
+ 189 117
= 3728 190
refl 3605
law 3730
subst 3729 25 42 3719 3731
= 3365 3314
spec 3374 17 3375
spec 3733 1 3734
subst 3727 3605 3670 3732 3735
= 3665 13
= 202 1
= 1 3381
= 3381 1
= 3387 166
refl 3615
law 3742
subst 3741 3422 17 3424 3743
addS 17 0
law 3745
subst 3740 3615 141 3744 3746
refl 3612
law 3748
subst 3739 3612 141 3747 3749
subst 3738 3612 3595 3689 3750
refl 142
law 3752
subst 3737 141 3595 3751 3753
subst 3669 3604 3670 3736 3754
subst 3669 3670 3671 3725 3755
subst 3666 25 5 3668 3756
mp 143 3664 3757
intro 3758
mp 2224 467 3759
intro 3760
gen 3761
mp 89 467 3762
intro 3763
dne 3764
intro 3765
gen 3766
gen 3767
mp 149 3663 3768
intro 3769
* 291 94
+ 3771 1
= 3772 128
imp 3773 76
all 3774
imp 3775 76
* 459 109
+ 3777 1
= 3778 3771
imp 3779 76
all 3780
imp 3781 76
* 5 94
+ 3783 1463
+ 3771 3784
= 3785 128
spec 3780 3784 467
* 17 109
+ 3788 57
+ 3777 3789
= 3790 1547
= 1 855
refl 1178
law 3793
subst 3792 1178 109 467 3794
subst 648 109 1178 3795 2348
* 855 5
+ 3788 3797
+ 3777 3798
* 855 1
= 3799 3800
= 1 3315
refl 95
law 3803
subst 3802 95 17 467 3804
subst 365 17 95 3805 1983
= 3799 1
* 94 291
+ 3783 3808
+ 1079 3809
+ 57 3810
* 1178 95
* 855 3315
= 1 3813
= 3813 1
+ 5 291
* 3816 859
+ 17 459
+ 5 109
* 3818 3819
= 3820 1
+ 57 3783
+ 1079 3808
+ 3822 3823
* 5 17
+ 3825 3788
* 109 459
+ 1084 3827
+ 3826 3828
= 3829 1
+ 3783 3823
+ 57 3831
+ 3788 3828
+ 3825 3833
+ 3825 1
= 3834 3835
+ 3788 1086
+ 3788 1
+ 1084 3838
= 3837 3839
+ 3808 8
+ 3808 1
+ 5 3842
= 3841 3843
all 3844
spec 34 3783 467
spec 3845 1079 3846
spec 3840 3808 3847
refl 3832
law 3849
subst 3836 3831 3810 3848 3850
+ 3826 1
+ 3825 3838
= 3852 3853
* 17 94
+ 3855 5
+ 3856 1
+ 3855 8
= 3857 3858
all 3859
spec 23 57 467
spec 3860 3783 3861
spec 3854 3823 3862
subst 3830 3832 3811 3851 3863
* 5 859
* 291 859
+ 3865 3866
* 17 3819
* 459 3819
+ 3868 3869
= 3870 1
+ 3822 3866
+ 3826 3869
= 3873 3852
= 3869 1
+ 669 3771
+ 479 3777
= 3877 1
+ 1079 3771
+ 1084 3777
= 3880 1086
spec 1098 94 1099
refl 3879
law 3883
subst 3881 3771 3808 3882 3884
+ 1 3777
= 3877 3886
refl 3876
law 3888
subst 3887 669 1079 1100 3889
subst 3878 3879 3823 3885 3890
* 459 8
+ 479 518
= 3892 3893
* 474 8
+ 680 561
= 3895 3896
all 3897
spec 67 291 467
spec 3898 1 3899
spec 3894 94 3900
subst 3875 3876 3823 3891 3901
refl 3872
law 3903
subst 3874 3866 3823 3902 3904
+ 1 3869
= 3870 3906
= 3868 1
+ 52 3783
+ 62 3788
+ 1 3788
= 3910 3911
= 63 1542
spec 59 5 467
spec 3913 1 3914
refl 3909
law 3916
subst 3912 52 57 3915 3917
* 94 8
+ 130 352
= 3919 3920
all 3921
spec 67 5 467
spec 3922 1 3923
spec 65 94 3924
subst 3908 3909 3822 3918 3925
refl 3867
law 3927
subst 3907 3865 3822 3926 3928
subst 3871 3872 3824 3905 3929
* 3818 1
+ 63 518
= 3931 3932
* 117 1
+ 352 52
= 3934 3935
all 3936
spec 73 5 467
spec 3937 291 3938
spec 3933 859 3939
subst 3821 3867 3824 3930 3940
subst 3821 3824 3811 3864 3941
* 3816 95
* 3818 3315
= 3944 3931
refl 3943
law 3946
subst 3945 95 859 3320 3947
* 1 3315
= 3813 3949
+ 1 459
= 460 3951
spec 15 291 467
spec 3952 5 3953
refl 3812
law 3955
subst 3950 1178 3816 3954 3956
subst 3815 3943 3817 3948 3957
subst 3815 3817 3811 3942 3958
subst 3814 3812 3811 3959 3956
+ 1079 3783
+ 57 3961
+ 3808 3962
+ 1084 3788
+ 3825 3964
+ 3827 3965
= 3966 1
+ 3808 3961
+ 57 3968
+ 3827 3964
+ 3825 3970
= 3971 3835
= 3970 1
+ 3808 3783
+ 1079 3974
+ 3827 3788
+ 1084 3976
= 3977 1086
+ 3827 1
+ 1 3827
= 3979 3980
spec 15 3808 467
spec 3981 3783 3982
refl 3975
law 3984
subst 3978 3974 3809 3983 3985
+ 3827 1086
+ 1084 3979
= 3987 3988
* 291 474
+ 3990 8
+ 3990 1
+ 5 3992
= 3991 3993
all 3994
spec 34 3808 467
spec 3995 1079 3996
spec 3989 3783 3997
subst 3973 3975 3810 3986 3998
refl 3969
law 4000
subst 3972 3968 3810 3999 4001
+ 3827 3835
+ 3825 3979
= 4003 4004
spec 3995 57 3996
spec 4005 3961 4006
subst 3967 3969 3811 4002 4007
* 1178 1
+ 3783 4009
+ 3808 4010
+ 3827 3798
= 4012 3979
= 3798 1
+ 57 1079
+ 3783 4015
+ 3825 1084
+ 3788 4017
= 4018 1
+ 3783 1079
+ 57 4020
+ 3788 1084
+ 3825 4022
= 4023 3835
= 3838 3911
spec 15 3783 467
spec 4025 1079 4026
refl 4021
law 4028
subst 4024 4020 3961 4027 4029
+ 3788 3835
= 4031 3853
spec 3845 57 3846
spec 4032 1079 4033
subst 4019 4021 3962 4030 4034
= 3798 3838
= 3797 1
* 3816 1
* 3818 5
= 4039 1
+ 52 669
+ 62 479
= 4042 1
+ 57 669
+ 3825 479
= 4045 3835
refl 4044
law 4047
subst 4046 669 1079 1100 4048
+ 1 479
= 4042 4050
refl 4041
law 4052
subst 4051 52 57 3915 4053
subst 4043 4044 4015 4049 4054
spec 3933 1 3939
subst 4040 4041 4015 4055 4056
= 3797 57
refl 4009
law 4059
subst 4058 1178 3816 3954 4060
subst 4037 4038 4015 4057 4061
refl 4010
law 4063
subst 4036 4009 4015 4062 4064
subst 4014 4016 3962 4035 4065
refl 4011
law 4067
subst 4013 4010 3962 4066 4068
+ 1 3798
= 3799 4070
+ 3771 4010
refl 4072
law 4073
subst 4071 3771 3808 3882 4074
subst 3807 4011 3963 4069 4075
subst 3807 3963 3811 4008 4076
subst 3807 3811 3812 3960 4077
subst 3801 95 17 3806 4078
subst 3791 1178 109 3796 4079
mp 3786 3787 4080
intro 4081
mp 3782 467 4082
intro 4083
gen 4084
mp 98 467 4085
intro 4086
dne 4087
mp 3776 467 4088
intro 4089
gen 4090
mp 113 467 4091
intro 4092
dne 4093
intro 4094
intro 4095
gen 4096
gen 4097
gen 4098
gen 4099
mp 140 3770 4100
intro 4101
+ 291 94
+ 4103 1
= 4104 115
imp 4105 76
all 4106
imp 4107 76
+ 459 109
+ 4109 1
= 4110 4103
imp 4111 76
all 4112
imp 4113 76
+ 4103 8
= 4115 115
spec 4112 8 467
+ 4109 18
= 4118 859
+ 855 1
= 4118 4120
= 4118 1
+ 94 291
+ 5 4123
+ 1 4124
+ 1178 95
+ 855 3315
= 1 4127
= 4127 1
+ 3816 859
+ 3818 3819
= 4131 1
+ 1 4123
+ 5 4133
spec 3640 1 3641
spec 32 4123 4135
+ 291 859
+ 5 4137
+ 459 3819
+ 17 4139
= 4140 25
= 4139 1
+ 1 4103
+ 5 4109
= 4144 8
spec 3952 94 3953
refl 4143
law 4147
subst 4145 4103 4123 4146 4148
+ 459 8
+ 5 460
= 4150 4151
+ 474 8
+ 5 745
= 4153 4154
all 4155
spec 34 291 467
spec 4156 1 4157
spec 4152 94 4158
subst 4142 4143 4133 4149 4159
refl 4138
law 4161
subst 4141 4137 4133 4160 4162
+ 3818 1
+ 17 460
= 4164 4165
+ 117 1
= 4167 3637
all 4168
spec 23 5 467
spec 4169 291 4170
spec 4166 859 4171
subst 4132 4138 4134 4163 4172
subst 4132 4134 4125 4136 4173
+ 3816 95
+ 3818 3315
= 4176 4164
refl 4175
law 4178
subst 4177 95 859 3320 4179
+ 1 3315
= 4127 4181
refl 4126
law 4183
subst 4182 1178 3816 3954 4184
subst 4129 4175 4130 4180 4185
subst 4129 4130 4125 4174 4186
subst 4128 4126 4125 4187 4184
+ 4123 13
+ 109 459
+ 4190 1904
= 4191 1
+ 1 3816
+ 94 4193
+ 5 3818
+ 109 4195
= 4196 1
+ 94 3816
+ 1 4198
+ 109 3818
+ 5 4200
= 4201 8
+ 109 25
+ 17 110
= 4203 4204
spec 3330 5 3331
spec 4205 291 4206
refl 4199
law 4208
subst 4202 4198 4124 4207 4209
+ 109 8
+ 5 110
= 4211 4212
spec 3330 1 3331
spec 4213 3816 4214
subst 4197 4199 4125 4210 4215
+ 291 13
+ 94 4217
+ 459 1904
+ 109 4219
= 4220 110
= 4219 1
+ 1 1178
+ 5 855
= 4224 8
refl 4223
law 4226
subst 4225 1178 3816 3954 4227
spec 4152 5 4158
subst 4222 4223 4193 4228 4229
refl 4218
law 4231
subst 4221 4217 4193 4230 4232
+ 4190 1
+ 109 460
= 4234 4235
+ 1178 1
= 4237 3327
all 4238
spec 23 94 467
spec 4239 291 4240
spec 4236 13 4241
subst 4192 4218 4194 4233 4242
subst 4192 4194 4125 4216 4243
+ 4123 8
+ 4190 18
= 4246 4234
refl 4245
law 4248
subst 4247 8 13 3600 4249
+ 1 18
= 4118 4251
refl 4115
law 4253
subst 4252 4103 4123 4146 4254
subst 4122 4245 4189 4250 4255
subst 4122 4189 4125 4244 4256
subst 4122 4125 4126 4188 4257
subst 4121 95 17 3806 4258
subst 4119 1178 109 3796 4259
mp 4116 4117 4260
intro 4261
mp 4114 467 4262
intro 4263
gen 4264
mp 98 467 4265
intro 4266
dne 4267
mp 4108 467 4268
intro 4269
gen 4270
mp 113 467 4271
intro 4272
dne 4273
intro 4274
intro 4275
gen 4276
gen 4277
gen 4278
gen 4279
mp 127 4102 4280
intro 4281
= 110 17
imp 4283 76
all 4284
imp 4285 76
= 4211 17
spec 2214 8 467
+ 291 18
= 4289 1
= 4289 13
= 1 1189
refl 3315
law 4293
subst 4292 3315 94 467 4294
refl 94
law 4296
subst 614 94 3315 4295 4297
+ 1 3819
+ 3315 1
+ 1189 5
= 1 4301
= 4301 1
+ 3819 1
+ 17 291
+ 4305 5
= 4306 1
+ 5 1121
spec 32 109 4135
+ 17 1178
= 4310 25
= 733 2337
spec 15 109 467
spec 4312 1 4313
refl 4212
law 4315
subst 4311 110 1121 4314 4316
+ 4305 1
+ 17 733
= 4318 4319
spec 4169 109 4170
spec 4320 1 4321
subst 4307 4212 4308 4317 4322
subst 4307 4308 4299 4309 4323
= 4301 13
spec 4312 5 4313
refl 4300
law 4327
subst 4325 3315 3819 4326 4328
subst 4303 4304 4299 4324 4329
subst 4302 4300 4299 4330 4328
+ 109 13
+ 291 1904
= 4333 1
+ 5 1189
= 4335 8
refl 4181
law 4337
subst 4336 3315 3819 4326 4338
all 4152
spec 34 109 467
spec 4340 1 4341
spec 3329 5 4342
subst 4334 4181 4299 4339 4343
= 4289 733
refl 4211
law 4346
subst 4345 8 13 3600 4347
subst 4290 4332 4299 4344 4348
subst 4290 4299 4300 4331 4349
subst 4291 3315 94 4298 4350
subst 4290 95 17 3806 4351
mp 4287 4288 4352
intro 4353
mp 2216 467 4354
intro 4355
gen 4356
mp 98 467 4357
intro 4358
dne 4359
mp 4286 467 4360
intro 4361
gen 4362
mp 98 467 4363
intro 4364
dne 4365
intro 4366
intro 4367
gen 4368
gen 4369
gen 4370
mp 108 4282 4371
intro 4372
= 3344 1
spec 88 0 467
= 3422 1
subst 4376 5 1 467 3588
mp 4374 4375 4377
intro 4378
intro 4379
gen 4380
gen 4381
mp 93 4373 4382
intro 4383
spec 82 1 467
mp 3 4385 1646
intro 4386
gen 4387
mp 85 4384 4388
intro 4389
= 3342 1
spec 77 0 467
mp 4391 4392 3348
intro 4393
gen 4394
mp 80 4390 4395
intro 4396
* 1348 5
= 4398 1
* 1 18
* 5 1348
= 4401 1
+ 1542 57
+ 3783 3825
= 4404 1
+ 63 57
+ 130 3825
= 4407 1411
spec 59 1 467
spec 58 5 4409
refl 4406
law 4411
subst 4408 57 52 4410 4412
+ 1 3825
= 4404 4414
spec 58 17 4409
refl 4403
law 4417
subst 4415 1542 63 4416 4418
subst 4405 4406 70 4413 4419
* 5 95
+ 3783 52
= 4421 4422
spec 67 1 467
spec 66 17 4424
spec 4423 5 4425
subst 4402 4403 70 4420 4426
* 1348 1
* 1 1348
= 4428 4429
spec 59 18 467
spec 4430 1 4431
subst 4399 4400 70 4427 4432
gen 4433
gen 4434
gen 4435
mp 74 4397 4436
intro 4437
* 17 3568
* 17 166
+ 62 4440
= 4439 4441
imp 65 4442
all 4443
* 5 3342
+ 52 2861
= 4445 4446
ind 65
* 17 3344
= 4449 1
= 62 1
+ 52 0
+ 62 0
= 4453 225
* 17 0
= 1 4455
mul0 5
law 4457
refl 2861
law 4459
subst 4456 2861 0 4458 4460
refl 4452
law 4462
subst 4454 0 2861 4461 4463
= 1 4453
add0 52
law 4466
subst 4465 4452 52 4467 4463
subst 4451 4452 4446 4464 4468
= 4449 63
refl 4445
law 4471
subst 4470 3342 1 3348 4472
subst 4450 52 4446 4469 4473
mp 4447 4448 4474
* 94 3582
= 4476 1
* 17 9
s 18
* 94 4479
= 4480 1
+ 61 17
* 94 18
+ 4483 94
= 4484 1
+ 64 17
+ 250 130
+ 4487 94
= 4488 1
+ 63 17
+ 62 4490
+ 130 94
+ 250 4492
= 4493 251
* 94 6
= 1 4495
mulS 17 1
law 4497
refl 4440
law 4499
subst 4496 4440 4490 4498 4500
refl 4491
law 4502
subst 4494 4490 4440 4501 4503
+ 4487 1
+ 250 1411
= 4505 4506
+ 1711 1
+ 317 8
= 4508 4509
all 4510
spec 23 62 467
spec 4511 63 4512
spec 4507 17 4513
subst 4489 4491 4441 4504 4514
= 4484 859
refl 4482
law 4517
subst 4516 61 64 467 4518
subst 4485 4486 4441 4515 4519
mulS 17 8
law 4521
subst 4481 4482 4441 4520 4522
= 4476 352
addS 5 1
law 4525
refl 4439
law 4527
subst 4524 3568 9 4526 4528
subst 4477 4478 4441 4523 4529
intro 4530
gen 4531
mp 4444 4475 4532
gen 4533
gen 4534
mp 68 4438 4535
intro 4536
* 5 166
* 166 5
= 4538 4539
imp 58 4540
all 4541
* 1 0
= 4543 48
ind 58
= 2861 1
= 1 1649
spec 49 1 467
refl 48
law 4549
subst 4547 48 0 4548 4550
mul0 1
law 4552
subst 4546 0 48 4551 4553
mp 4544 4545 4554
* 17 6
= 4556 1
+ 52 5
+ 62 17
= 4559 1
+ 57 5
* 6 17
= 1 4562
spec 55 1 467
spec 54 5 4564
refl 4539
law 4566
subst 4563 4539 4561 4565 4567
= 4559 42
refl 4558
law 4570
subst 4569 52 57 467 4571
subst 4560 4561 4539 4568 4572
mulS 5 1
law 4574
subst 4557 4558 4539 4573 4575
intro 4576
gen 4577
mp 4542 4555 4578
gen 4579
mp 60 4537 4580
intro 4581
* 6 166
+ 4538 166
= 4583 4584
imp 54 4585
all 4586
+ 4543 0
= 3059 4588
ind 54
= 3063 1
+ 2861 0
= 1 4592
add0 4543
law 4594
refl 4588
law 4596
subst 4593 4588 4543 4595 4597
= 1 2861
refl 4543
law 4600
subst 4599 4543 0 4553 4601
subst 831 4543 4588 4598 4602
subst 4591 0 4588 4603 3067
mp 4589 4590 4604
* 141 6
= 4606 1
+ 2237 141
= 4608 1
+ 53 6
+ 62 5
+ 4611 141
= 4612 1
+ 53 5
s 4614
+ 4611 17
s 4616
= 4617 1
+ 4558 1
s 4619
+ 4559 5
s 4621
= 4622 1
+ 4558 166
+ 4559 6
= 4625 3570
= 1 4556
refl 4538
law 4628
subst 4627 4538 4558 4575 4629
refl 4624
law 4631
subst 4626 4558 4538 4630 4632
= 1 4625
addS 4558 1
law 4635
subst 4634 4624 4620 4636 4632
subst 4623 4624 4584 4633 4637
= 4617 166
+ 4611 1
+ 225 5
= 4640 4641
+ 1637 1
+ 251 5
= 4643 4644
all 4645
spec 29 52 467
spec 4646 1 4647
spec 4642 5 4648
refl 4615
law 4650
subst 4639 4614 4619 4649 4651
subst 4618 4620 4584 4638 4652
addS 53 5
law 4654
subst 4613 4615 4584 4653 4655
= 4608 3574
subst 4657 51 53 467 3198
subst 4609 4610 4584 4656 4658
mulS 6 1
law 4660
subst 4607 3196 4584 4659 4661
intro 4662
gen 4663
mp 4587 4605 4664
gen 4665
mp 56 4582 4666
intro 4667
* 0 166
= 4669 0
imp 49 4670
all 4671
* 0 0
= 4673 0
ind 49
mul0 0
law 4676
mp 4674 4675 4677
* 0 6
= 4679 1
+ 48 0
+ 1649 0
= 4682 1
add0 48
law 4684
subst 4683 48 0 467 4685
mulS 0 1
law 4687
subst 4680 4681 0 4686 4688
intro 4689
gen 4690
mp 4672 4678 4691
mp 50 4668 4692
intro 4693
= 95 25
imp 4695 531
= 110 8
imp 4697 1731
all 4698
spec 40 17 467
spec 4699 5 4700
spec 4696 1 4701
= 117 1
= 3676 1
subst 4704 13 8 1927 467
subst 4703 42 8 4705 3719
mp 36 4702 4706
intro 4707
gen 4708
gen 4709
gen 4710
mp 47 4694 4711
intro 4712
+ 17 166
= 4714 3568
imp 4715 37
imp 38 4716
all 4717
= 3344 3342
imp 4719 86
ind 38
subst 4376 3342 1 3348 467
subst 334 3344 1 4722 3591
intro 4723
mp 4720 4721 4724
= 3671 9
inj 25 8
law 4727
+ 94 6
= 4729 1
subst 4730 3568 9 4526 467
= 1 4729
addS 17 1
law 4733
refl 4714
law 4735
subst 4732 4714 3671 4734 4736
subst 3674 4714 9 4731 4737
mp 4726 4728 4738
mp 36 467 4739
intro 4740
intro 4741
gen 4742
mp 4718 4725 4743
gen 4744
gen 4745
mp 41 4713 4746
intro 4747
+ 94 18
= 4749 1
+ 1348 5
= 4751 1
+ 1904 1
+ 17 94
+ 4754 1
+ 17 95
= 4755 4756
spec 4169 17 4170
spec 4757 1 4758
= 4751 13
spec 3687 5 3688
refl 19
law 4762
subst 4760 18 1904 4761 4763
subst 4752 4753 31 4759 4764
= 1 4751
+ 1348 1
+ 94 25
= 4767 4768
= 4300 4211
all 4770
spec 23 17 467
spec 4771 5 4772
spec 4769 1 4773
subst 4766 19 20 4774 4763
subst 4750 19 31 4765 4775
gen 4776
gen 4777
gen 4778
mp 35 4748 4779
intro 4780
+ 17 13
+ 117 17
= 1 4783
spec 4771 1 4772
spec 4168 5 4785
refl 26
law 4787
subst 4784 26 4782 4786 4788
= 4749 95
refl 20
law 4791
subst 4790 8 13 3600 4792
subst 4750 4782 26 4789 4793
subst 4752 20 26 4794 4774
gen 4795
gen 4796
gen 4797
mp 30 4781 4798
intro 4799
+ 18 166
+ 17 3568
= 4801 4802
imp 21 4803
all 4804
+ 8 0
+ 5 3342
= 4806 4807
ind 21
+ 18 0
= 4810 1
= 1 3344
refl 3342
law 4813
subst 4812 3342 1 3348 4814
refl 8
law 4816
subst 1341 1 3342 4815 4817
add0 8
law 4819
subst 4811 8 4807 4818 4820
mp 4808 4809 4821
+ 1348 6
= 4823 1
s 19
s 4751
= 4826 1
s 20
s 4749
= 4829 1
+ 17 9
+ 94 4479
= 4832 95
= 1 3582
subst 4834 3568 9 4526 3647
refl 4831
law 4836
subst 4833 9 3568 4835 4837
= 1 4832
addS 17 8
law 4840
subst 4839 4831 4828 4841 4837
subst 4830 4831 4802 4838 4842
= 4826 166
refl 4825
law 4845
subst 4844 19 20 467 4846
subst 4827 4828 4802 4843 4847
addS 18 1
law 4849
subst 4824 4825 4802 4848 4850
intro 4851
gen 4852
mp 4805 4822 4853
gen 4854
gen 4855
mp 24 4800 4856
intro 4857
+ 166 5
= 3568 4859
imp 14 4860
all 4861
= 3342 2
ind 14
+ 0 5
= 1 4865
refl 2
law 4867
subst 4866 2 1 1646 4868
subst 4374 1 2 4869 3348
mp 4863 4864 4870
= 4479 1
s 13
+ 6 17
= 1 4874
spec 11 1 467
spec 10 5 4876
refl 4859
law 4878
subst 4875 4859 4873 4877 4879
= 4479 166
refl 9
law 4882
subst 4881 8 13 467 4883
subst 4872 4873 4859 4880 4884
subst 3583 9 4859 4885 4526
intro 4886
gen 4887
mp 4862 4871 4888
gen 4889
mp 16 4858 4890
intro 4891
+ 6 166
s 3568
= 4893 4894
imp 10 4895
all 4896
+ 166 0
= 4898 3343
ind 10
+ 6 0
= 4901 1
subst 3522 1 3342 4815 3544
add0 166
law 4904
subst 4902 166 3343 4903 4905
mp 4899 4900 4906
+ 141 6
= 4908 1
s 7
s 3584
= 4911 1
s 9
s 4479
= 4914 166
refl 4913
law 4916
subst 4915 9 3568 4835 4917
= 4911 166
refl 4910
law 4920
subst 4919 7 9 467 4921
subst 4912 4913 4894 4918 4922
addS 6 1
law 4924
subst 4909 4910 4894 4923 4925
intro 4926
gen 4927
mp 4897 4907 4928
gen 4929
mp 12 4892 4930
intro 4931
+ 0 166
= 4933 166
imp 3 4934
all 4935
+ 0 0
= 4937 0
ind 3
add0 0
law 4940
mp 4938 4939 4941
+ 0 6
= 4943 1
s 2
s 4865
= 4946 166
refl 4945
law 4948
subst 4947 2 1 467 4949
addS 0 1
law 4951
subst 4944 4945 166 4950 4952
intro 4953
gen 4954
mp 4936 4942 4955
mp 4 4932 4956"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((n2 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((n2 * n7) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n3) → False)) → False) → ((n1 + n4) = n3)) → ((((∀ n7 : Nat, (((n3 + n7) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (((((n2 = 0) → (n6 = n5)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((n2 * n7) + n6) = n5) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (∃ n4 : Nat, (((n2 * n4) + n3) = n0))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) ∧ (∃ n7 : Nat, (((n2 * n7) + n3) = n0))))) → ((((∃ n7 : Nat, ((n1 + n7) = n3)) → ((n1 + n4) = n3)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n1)) → (n4 = 0))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n5 = 0))) → ((((n2 = 0) → (n6 = n5)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, (((n2 * n7) + n6) = n5))))) → (n4 = n6))))))))))))) :=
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
