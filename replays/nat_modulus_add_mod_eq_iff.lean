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
v n3
+ 0 1
v n1
* 0 3
+ 2 4
v n2
v n0
* 0 7
+ 6 8
= 5 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
+ 1 4
= 18 9
imp 19 11
all 20
imp 21 11
imp 22 11
all 23
imp 24 11
imp 17 25
imp 25 17
imp 27 11
imp 26 28
imp 29 11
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n4
v n5
* 62 5
+ 61 63
v n3
* 62 1
+ 65 66
= 64 67
bot
imp 68 69
all 70
imp 71 69
imp 72 69
all 73
imp 74 69
+ 65 63
+ 17 66
= 76 77
imp 78 69
all 79
imp 80 69
imp 81 69
all 82
imp 83 69
= 64 77
imp 85 69
all 86
imp 87 69
imp 88 69
all 89
imp 90 69
imp 84 91
imp 75 92
all 93
all 94
all 95
all 96
* 61 5
+ 65 98
* 61 1
+ 17 100
= 99 101
imp 102 69
all 103
imp 104 69
imp 105 69
all 106
imp 107 69
+ 17 98
+ 65 100
= 109 110
imp 111 69
all 112
imp 113 69
imp 114 69
all 115
imp 116 69
imp 108 117
all 118
all 119
all 120
+ 61 65
+ 122 98
= 123 101
imp 124 69
all 125
imp 126 69
imp 127 69
all 128
imp 129 69
imp 108 130
imp 130 108
hyp
+ 122 100
= 99 134
imp 135 69
all 136
imp 137 69
imp 138 69
all 139
imp 140 69
+ 62 61
+ 142 66
= 64 143
imp 144 69
all 145
imp 146 69
imp 147 69
all 148
imp 149 69
+ 142 63
= 151 77
imp 152 69
all 153
imp 154 69
imp 155 69
all 156
imp 157 69
imp 158 91
imp 150 159
v n6
* 161 5
+ 62 162
* 161 1
+ 65 164
= 163 165
imp 166 69
all 167
imp 168 69
imp 169 69
all 170
imp 171 69
+ 65 162
+ 17 164
= 173 174
imp 175 69
all 176
imp 177 69
imp 178 69
all 179
imp 180 69
= 163 174
imp 182 69
all 183
imp 184 69
imp 185 69
all 186
imp 187 69
imp 181 188
imp 172 189
all 190
v n7
* 192 5
+ 61 193
* 192 1
+ 65 195
= 194 196
imp 197 69
all 198
imp 199 69
imp 200 69
all 201
imp 202 69
+ 65 193
+ 17 195
= 204 205
imp 206 69
all 207
imp 208 69
imp 209 69
all 210
imp 211 69
= 194 205
imp 213 69
all 214
imp 215 69
imp 216 69
all 217
imp 218 69
imp 212 219
imp 203 220
all 221
all 222
spec 96 17 133
spec 223 5 224
spec 191 18 225
spec 160 1 226
= 123 110
imp 228 69
all 229
imp 230 69
imp 231 69
all 232
imp 233 69
+ 17 63
= 235 143
imp 236 69
all 237
imp 238 69
imp 239 69
all 240
imp 241 69
imp 158 242
+ 17 162
= 244 165
imp 245 69
all 246
imp 247 69
imp 248 69
all 249
imp 250 69
imp 181 251
all 252
spec 120 17 133
spec 253 18 254
spec 243 5 255
+ 65 17
* 65 0
+ 257 258
* 65 1
+ 17 260
= 259 261
imp 262 69
all 263
imp 264 69
spec 232 0 133
* 17 0
+ 18 267
* 17 39
+ 5 269
= 268 270
spec 263 39 133
= 259 1
+ 5 17
* 65 39
+ 17 275
= 1 276
= 276 25
spec 41 17 133
refl 270
law 280
subst 278 269 17 279 281
subst 277 270 274 282 281
+ 274 0
add0 274
law 285
+ 274 267
+ 17 65
+ 288 258
+ 288 1
= 289 290
mul0 17
law 292
refl 287
law 294
subst 291 267 0 293 295
+ 1 258
= 259 297
+ 65 1
+ 1 65
= 299 300
spec 15 17 133
spec 301 5 302
refl 268
law 304
subst 298 18 274 303 305
subst 273 287 284 296 306
subst 273 284 274 286 307
subst 273 274 270 283 308
mp 271 272 309
intro 310
mp 265 266 311
intro 312
mp 234 256 313
mp 141 227 314
mp 130 315 133
intro 316
mp 132 133 317
+ 61 66
= 151 319
imp 320 69
all 321
imp 322 69
imp 323 69
all 324
imp 325 69
imp 91 158
imp 326 327
+ 161 62
+ 329 162
= 330 165
imp 331 69
all 332
imp 333 69
imp 334 69
all 335
imp 336 69
= 330 174
imp 338 69
all 339
imp 340 69
imp 341 69
all 342
imp 343 69
imp 181 344
imp 337 345
all 346
spec 223 18 224
spec 347 5 348
spec 328 1 349
mp 234 350 313
mp 108 351 133
intro 352
mp 131 318 353
intro 354
gen 355
gen 356
gen 357
intro 358
= 76 319
imp 360 69
all 361
imp 362 69
imp 363 69
all 364
imp 365 69
+ 61 162
+ 62 164
= 367 368
imp 369 69
all 370
imp 371 69
imp 372 69
all 373
imp 374 69
spec 373 1 133
= 101 99
spec 361 5 133
* 62 17
+ 61 379
= 1 380
refl 99
law 382
subst 381 99 101 133 383
mp 377 378 384
intro 385
mp 363 376 386
intro 387
mp 375 133 388
intro 389
gen 390
mp 104 133 391
intro 392
dne 393
mp 366 133 394
intro 395
gen 396
mp 107 133 397
intro 398
dne 399
intro 400
gen 401
gen 402
gen 403
mp 121 359 404
intro 405
+ 161 193
+ 61 195
= 407 408
imp 409 69
all 410
imp 411 69
imp 412 69
all 413
imp 414 69
+ 62 193
= 416 408
imp 417 69
all 418
imp 419 69
imp 420 69
all 421
v n8
* 423 5
+ 192 424
* 423 1
+ 62 426
= 425 427
imp 428 69
all 429
imp 430 69
imp 431 69
all 432
imp 433 69
v n9
* 435 5
+ 423 436
* 435 1
+ 161 438
= 437 439
imp 440 69
all 441
imp 442 69
imp 443 69
all 444
imp 445 69
+ 61 17
* 423 447
+ 192 448
= 449 427
imp 450 69
all 451
imp 452 69
+ 65 5
spec 444 454 133
* 192 454
+ 161 456
* 192 25
+ 61 458
= 457 459
spec 451 25 133
= 449 1
* 192 65
+ 161 463
+ 464 193
* 423 61
+ 192 466
* 423 17
+ 467 468
= 469 1
* 192 17
+ 62 471
+ 472 193
* 423 65
+ 161 474
+ 475 468
= 476 1
+ 416 471
+ 161 468
+ 479 474
= 480 1
+ 408 471
+ 62 424
+ 483 474
= 484 1
* 1 192
* 17 192
+ 487 61
+ 486 488
* 423 454
+ 62 490
= 1 491
= 491 1
+ 486 487
+ 61 494
* 5 423
* 65 423
+ 496 497
+ 62 498
= 499 1
+ 61 487
+ 486 501
+ 62 497
+ 496 503
+ 496 1
= 504 505
+ 62 1
+ 1 62
= 507 508
spec 15 61 133
spec 509 487 510
refl 502
law 512
subst 506 501 488 511 513
+ 62 505
+ 496 507
= 515 516
+ 161 8
+ 161 1
+ 5 519
= 518 520
all 521
spec 34 61 133
spec 522 486 523
spec 517 487 524
subst 500 502 489 514 525
= 491 507
= 490 1
+ 1 17
* 192 529
+ 5 65
* 423 531
= 532 1
+ 195 471
+ 424 474
= 535 1
+ 486 471
+ 496 474
= 538 505
* 1 423
= 426 540
spec 51 192 133
spec 541 17 542
refl 537
law 544
subst 539 471 487 543 545
+ 1 474
= 535 547
spec 541 1 542
refl 534
law 550
subst 548 195 486 549 551
subst 536 537 494 546 552
* 423 8
+ 424 426
= 554 555
* 435 8
+ 436 438
= 557 558
all 559
spec 59 192 133
spec 560 1 561
spec 556 17 562
subst 533 534 494 553 563
= 490 426
spec 301 1 302
refl 458
law 567
subst 565 25 529 566 568
subst 528 530 494 564 569
refl 459
law 571
subst 527 458 494 570 572
subst 493 495 489 526 573
subst 492 459 489 574 572
+ 486 61
+ 576 487
+ 496 62
+ 578 497
= 579 1
+ 578 1
= 581 516
* 17 435
+ 583 5
+ 584 1
+ 583 8
= 585 586
all 587
spec 23 486 133
spec 588 61 589
spec 582 487 590
subst 580 502 489 514 591
+ 576 471
+ 578 474
= 594 581
refl 593
law 596
subst 595 471 487 543 597
= 484 547
= 483 1
+ 61 486
spec 509 486 510
= 483 507
refl 408
law 604
subst 603 195 486 549 605
subst 600 601 576 602 606
refl 482
law 608
subst 599 408 576 607 609
subst 485 593 577 598 610
subst 485 577 489 592 611
subst 485 489 459 575 612
= 480 547
refl 478
law 615
subst 614 416 408 133 616
subst 481 482 459 613 617
* 5 192
+ 487 62
+ 619 620
= 1 480
+ 619 62
+ 623 487
* 17 423
+ 625 161
+ 626 497
= 627 1
+ 62 487
+ 619 629
+ 161 497
+ 625 631
+ 625 1
= 632 633
+ 1 161
= 519 635
spec 15 62 133
spec 636 487 637
refl 630
law 639
subst 634 629 620 638 640
+ 626 1
+ 625 519
= 642 643
* 65 435
+ 645 5
+ 646 1
+ 645 8
= 647 648
all 649
spec 23 619 133
spec 650 62 651
spec 644 487 652
subst 628 630 621 641 653
+ 623 471
+ 626 474
= 656 642
refl 655
law 658
subst 657 471 487 543 659
= 479 1
+ 62 619
spec 636 619 637
= 479 519
spec 541 5 542
refl 416
law 666
subst 664 193 619 665 667
subst 661 662 623 663 668
subst 614 416 623 669 616
subst 481 655 624 660 670
subst 481 624 621 654 671
subst 622 478 621 672 616
+ 620 619
+ 497 161
+ 675 625
= 676 1
+ 487 623
+ 497 633
+ 497 1
+ 625 680
= 679 681
* 61 435
+ 683 8
+ 683 1
+ 5 685
= 684 686
all 687
spec 34 487 133
spec 688 619 689
spec 682 62 690
+ 487 662
+ 161 625
+ 497 693
= 694 680
refl 692
law 696
subst 695 662 623 663 697
+ 675 1
+ 497 519
= 699 700
+ 683 5
+ 702 1
= 703 684
all 704
spec 23 487 133
spec 705 62 706
spec 701 619 707
subst 677 692 678 698 708
subst 677 678 621 691 709
+ 620 193
+ 675 468
= 712 699
refl 711
law 714
subst 713 193 619 665 715
+ 1 468
= 476 717
= 475 1
= 475 519
refl 472
law 721
subst 720 471 487 543 722
subst 719 629 620 638 723
refl 473
law 725
subst 718 472 620 724 726
subst 477 711 674 716 727
subst 477 674 621 710 728
subst 477 621 478 673 729
subst 477 478 459 618 730
= 469 717
refl 465
law 733
subst 732 464 472 133 734
subst 470 473 459 731 735
* 65 192
+ 737 161
+ 619 738
= 1 469
+ 738 619
* 61 423
+ 742 192
+ 743 625
= 744 1
+ 619 161
+ 737 746
+ 742 633
+ 742 1
+ 625 749
= 748 750
* 62 435
+ 752 8
+ 752 1
+ 5 754
= 753 755
all 756
spec 34 737 133
spec 757 619 758
spec 751 161 759
+ 161 619
+ 737 761
+ 192 625
+ 742 763
= 764 749
+ 192 1
+ 1 192
= 766 767
spec 15 161 133
spec 768 619 769
refl 762
law 771
subst 765 761 746 770 772
+ 743 1
+ 742 766
= 774 775
+ 752 5
+ 777 1
= 778 753
all 779
spec 23 737 133
spec 780 161 781
spec 776 619 782
subst 745 762 747 773 783
subst 745 747 739 760 784
+ 738 193
+ 743 468
= 787 774
refl 786
law 789
subst 788 193 619 665 790
= 467 1
+ 161 737
spec 768 737 769
= 467 766
spec 541 65 542
refl 464
law 797
subst 795 463 737 796 798
subst 792 793 738 794 799
subst 732 464 738 800 734
subst 470 786 741 791 801
subst 470 741 739 785 802
subst 740 465 739 803 734
+ 619 737
+ 161 805
+ 625 742
+ 192 807
= 808 1
+ 619 793
+ 192 742
+ 625 811
= 812 633
refl 810
law 814
subst 813 793 738 794 815
+ 192 633
+ 625 766
= 817 818
+ 423 8
+ 423 1
+ 5 821
= 820 822
all 823
spec 34 161 133
spec 824 619 825
spec 819 737 826
subst 809 810 739 816 827
= 449 766
= 448 1
* 192 531
+ 17 61
* 423 832
= 833 1
+ 193 463
+ 468 466
= 836 1
+ 619 463
+ 625 466
= 839 633
refl 838
law 841
subst 840 463 737 796 842
+ 1 466
= 836 844
refl 835
law 846
subst 845 193 619 665 847
subst 837 838 805 843 848
* 423 25
+ 468 426
= 850 851
spec 560 5 561
spec 852 65 853
subst 834 835 805 849 854
= 448 426
+ 61 1
+ 1 61
= 857 858
spec 15 65 133
spec 859 5 860
refl 456
law 862
subst 856 454 531 861 863
subst 830 831 805 855 864
refl 457
law 866
subst 829 456 805 865 867
subst 462 806 739 828 868
subst 462 739 465 804 869
subst 462 465 459 736 870
mp 460 461 871
intro 872
mp 453 455 873
intro 874
mp 446 133 875
intro 876
gen 877
mp 419 133 878
intro 879
dne 880
mp 434 133 881
intro 882
gen 883
mp 422 133 884
intro 885
dne 886
mp 415 133 887
intro 888
gen 889
mp 71 133 890
intro 891
dne 892
mp 172 133 893
intro 894
gen 895
mp 74 133 896
intro 897
dne 898
intro 899
intro 900
gen 901
gen 902
gen 903
gen 904
mp 97 406 905
intro 906
s 1
+ 5 908
* 17 909
* 17 908
+ 54 911
= 910 912
imp 57 913
all 914
+ 1 0
* 5 916
* 5 0
+ 44 918
= 917 919
ind 57
+ 5 0
* 17 922
= 923 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 927 928
= 1 267
mul0 5
law 931
refl 918
law 933
subst 930 918 0 932 934
refl 926
law 936
subst 929 0 918 935 937
= 1 927
add0 44
law 940
subst 939 926 44 941 937
subst 925 926 919 938 942
= 923 55
add0 1
law 945
refl 917
law 947
subst 944 916 1 946 948
subst 924 44 919 943 949
mp 920 921 950
+ 17 6
* 65 952
= 953 1
* 17 9
s 18
* 65 956
= 957 1
+ 53 17
* 65 18
+ 960 65
= 961 1
+ 56 17
* 65 17
* 65 5
+ 964 965
+ 966 65
= 967 1
+ 55 17
+ 54 969
+ 965 65
+ 964 971
+ 964 1
= 972 973
* 65 6
= 1 975
mulS 17 1
law 977
refl 911
law 979
subst 976 911 969 978 980
refl 970
law 982
subst 974 969 911 981 983
+ 966 1
+ 965 1
+ 964 986
= 985 987
* 61 65
+ 989 5
+ 990 1
+ 989 8
= 991 992
all 993
spec 23 54 133
spec 994 55 995
spec 988 17 996
subst 968 970 912 984 997
= 961 300
refl 959
law 1000
subst 999 53 56 133 1001
subst 962 963 912 998 1002
mulS 17 8
law 1004
subst 958 959 912 1003 1005
= 953 260
addS 5 1
law 1008
refl 910
law 1010
subst 1007 909 9 1009 1011
subst 954 955 912 1006 1012
intro 1013
gen 1014
mp 915 951 1015
gen 1016
gen 1017
mp 60 907 1018
intro 1019
* 5 908
* 908 5
= 1021 1022
imp 50 1023
all 1024
* 1 0
= 1026 36
ind 50
= 918 1
* 0 5
= 1 1030
spec 37 1 133
refl 36
law 1033
subst 1031 36 0 1032 1034
mul0 1
law 1036
subst 1029 0 36 1035 1037
mp 1027 1028 1038
* 17 6
= 1040 1
+ 44 5
+ 54 17
= 1043 1
+ 49 5
* 6 17
= 1 1046
spec 47 1 133
spec 46 5 1048
refl 1022
law 1050
subst 1047 1022 1045 1049 1051
= 1043 529
refl 1042
law 1054
subst 1053 44 49 133 1055
subst 1044 1045 1022 1052 1056
mulS 5 1
law 1058
subst 1041 1042 1022 1057 1059
intro 1060
gen 1061
mp 1025 1039 1062
gen 1063
mp 52 1020 1064
intro 1065
* 6 908
+ 1021 908
= 1067 1068
imp 46 1069
all 1070
* 908 0
+ 1026 0
= 1072 1073
ind 46
* 6 0
= 1076 1
= 0 1
+ 918 0
= 1 1079
add0 1026
law 1081
refl 1073
law 1083
subst 1080 1073 1026 1082 1084
= 1 918
refl 1026
law 1087
subst 1086 1026 0 1037 1088
subst 1078 1026 1073 1085 1089
mul0 908
law 1091
subst 1077 0 1073 1090 1092
mp 1074 1075 1093
s 17
* 1095 6
= 1096 1
+ 43 6
* 1095 5
+ 1099 1095
= 1100 1
+ 45 6
+ 54 5
+ 1103 1095
= 1104 1
+ 45 5
s 1106
+ 1103 17
s 1108
= 1109 1
+ 1042 1
s 1111
+ 1043 5
s 1113
= 1114 1
+ 1042 908
+ 1043 6
+ 1 6
= 1117 1118
= 1 1040
refl 1021
law 1121
subst 1120 1021 1042 1059 1122
refl 1116
law 1124
subst 1119 1042 1021 1123 1125
= 1 1117
addS 1042 1
law 1128
subst 1127 1116 1112 1129 1125
subst 1115 1116 1068 1126 1130
= 1109 908
+ 1103 1
+ 928 5
= 1133 1134
+ 964 5
+ 1136 1
+ 973 5
= 1137 1138
all 1139
spec 29 44 133
spec 1140 1 1141
spec 1135 5 1142
refl 1107
law 1144
subst 1132 1106 1111 1143 1145
subst 1110 1112 1068 1131 1146
addS 45 5
law 1148
subst 1105 1107 1068 1147 1149
+ 1 1095
= 1100 1151
refl 1098
law 1153
subst 1152 43 45 133 1154
subst 1101 1102 1068 1150 1155
mulS 6 1
law 1157
subst 1097 1098 1068 1156 1158
intro 1159
gen 1160
mp 1071 1094 1161
gen 1162
mp 48 1066 1163
intro 1164
* 5 39
= 1166 1
+ 1026 1
+ 918 5
= 1169 1
spec 3 1 133
= 1169 13
refl 1168
law 1173
subst 1172 1026 0 1037 1174
subst 1170 2 1 1171 1175
mulS 1 0
law 1177
subst 1167 1168 1 1176 1178
gen 1179
mp 42 1165 1180
intro 1181
* 0 908
= 1183 0
imp 37 1184
all 1185
* 0 0
= 1187 0
ind 37
mul0 0
law 1190
mp 1188 1189 1191
* 0 6
= 1193 1
+ 36 0
+ 1030 0
= 1196 1
add0 36
law 1198
subst 1197 36 0 133 1199
mulS 0 1
law 1201
subst 1194 1195 0 1200 1202
intro 1203
gen 1204
mp 1186 1192 1205
mp 38 1182 1206
intro 1207
+ 65 18
= 1209 1
+ 257 5
= 1211 1
+ 274 1
+ 17 299
= 290 1214
+ 454 1
+ 65 8
= 1216 1217
all 1218
spec 23 5 133
spec 1219 17 1220
spec 1215 1 1221
= 1211 13
refl 19
law 1224
subst 1223 18 274 303 1225
subst 1212 1213 31 1222 1226
= 1 1211
+ 257 1
+ 65 25
= 1229 1230
+ 61 5
+ 1232 1
+ 61 8
= 1233 1234
all 1235
spec 23 17 133
spec 1236 5 1237
spec 1231 1 1238
subst 1228 19 20 1239 1225
subst 1210 19 31 1227 1240
gen 1241
gen 1242
gen 1243
mp 35 1208 1244
intro 1245
+ 17 13
+ 454 17
= 1 1248
spec 1236 1 1237
spec 1218 5 1250
refl 26
law 1252
subst 1249 26 1247 1251 1253
= 1209 299
= 25 529
spec 15 5 133
spec 1256 1 1257
refl 20
law 1259
subst 1255 8 13 1258 1260
subst 1210 1247 26 1254 1261
subst 1212 20 26 1262 1239
gen 1263
gen 1264
gen 1265
mp 30 1246 1266
intro 1267
+ 18 908
+ 17 909
= 1269 1270
imp 21 1271
all 1272
+ 8 0
+ 5 916
= 1274 1275
ind 21
+ 18 0
= 1278 1
= 18 25
= 1 922
refl 916
law 1282
subst 1281 916 1 946 1283
refl 8
law 1285
subst 1280 1 916 1284 1286
add0 8
law 1288
subst 1279 8 1275 1287 1289
mp 1276 1277 1290
+ 257 6
= 1292 1
s 19
s 1211
= 1295 1
s 20
s 1209
= 1298 1
+ 17 9
+ 65 956
= 1301 299
= 1 952
refl 909
law 1304
subst 1303 909 9 1009 1305
refl 1300
law 1307
subst 1302 9 909 1306 1308
= 1 1301
addS 17 8
law 1311
subst 1310 1300 1297 1312 1308
subst 1299 1300 1270 1309 1313
= 1295 908
refl 1294
law 1316
subst 1315 19 20 133 1317
subst 1296 1297 1270 1314 1318
addS 18 1
law 1320
subst 1293 1294 1270 1319 1321
intro 1322
gen 1323
mp 1273 1291 1324
gen 1325
gen 1326
mp 24 1268 1327
intro 1328
+ 908 5
= 909 1330
imp 14 1331
all 1332
= 916 2
ind 14
= 922 1
+ 0 5
= 1 1337
refl 2
law 1339
subst 1338 2 1 1171 1340
subst 1336 1 2 1341 946
mp 1334 1335 1342
= 952 1
= 956 1
s 13
+ 6 17
= 1 1347
spec 11 1 133
spec 10 5 1349
refl 1330
law 1351
subst 1348 1330 1346 1350 1352
= 956 908
refl 9
law 1355
subst 1354 8 13 133 1356
subst 1345 1346 1330 1353 1357
subst 1344 9 1330 1358 1009
intro 1359
gen 1360
mp 1333 1343 1361
gen 1362
mp 16 1329 1363
intro 1364
+ 6 908
s 909
= 1366 1367
imp 10 1368
all 1369
+ 908 0
s 916
= 1371 1372
ind 10
+ 6 0
= 1375 1
= 6 908
refl 908
law 1378
subst 1377 1 916 1284 1379
add0 908
law 1381
subst 1376 908 1372 1380 1382
mp 1373 1374 1383
+ 1095 6
= 1385 1
s 7
+ 1095 5
s 1388
= 1389 1
s 9
s 956
= 1392 908
refl 1391
law 1394
subst 1393 9 909 1306 1395
= 1389 908
refl 1387
law 1398
subst 1397 7 9 133 1399
subst 1390 1391 1367 1396 1400
addS 6 1
law 1402
subst 1386 1387 1367 1401 1403
intro 1404
gen 1405
mp 1370 1384 1406
gen 1407
mp 12 1365 1408
intro 1409
+ 0 908
= 1411 908
imp 3 1412
all 1413
+ 0 0
= 1415 0
ind 3
add0 0
law 1418
mp 1416 1417 1419
+ 0 6
= 1421 1
s 2
s 1337
= 1424 908
refl 1423
law 1426
subst 1425 2 1 133 1427
addS 0 1
law 1429
subst 1422 1423 908 1428 1430
intro 1431
gen 1432
mp 1414 1420 1433
mp 4 1410 1434"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 + n1) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 + n1) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, (((n0 + n1) + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((n0 + n1) + (n0 * n3)) = (n2 + (n0 * n4)))))))))) :=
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
