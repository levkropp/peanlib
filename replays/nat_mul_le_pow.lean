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
  peanis_table% "v n0
z
s 1
= 0 2
bot
imp 3 4
s 2
+ 6 0
v n1
* 2 8
s 9
= 7 10
imp 11 4
all 12
imp 13 4
v n2
* 0 10
+ 16 2
= 15 17
imp 18 4
all 19
imp 20 4
imp 21 4
imp 14 22
imp 23 4
s 15
+ 25 0
v n6
= 26 27
imp 28 4
all 29
imp 30 4
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 4
all 38
imp 39 4
v n4
* 0 36
+ 42 8
= 41 43
imp 44 4
all 45
imp 46 4
imp 47 4
imp 40 48
imp 49 4
v n7
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 4
all 59
imp 60 4
* 0 57
+ 62 52
= 41 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 0
s 41
* 77 8
s 78
= 76 79
imp 80 4
all 81
imp 82 4
* 0 79
+ 84 34
= 15 85
imp 86 4
all 87
imp 88 4
imp 89 4
imp 83 90
imp 91 4
imp 92 4
imp 74 93
imp 94 4
imp 95 4
imp 24 96
imp 97 4
imp 98 4
all 99
imp 100 4
imp 101 4
all 102
imp 103 4
* 34 15
+ 105 0
= 106 8
imp 107 4
all 108
imp 109 4
imp 104 110
all 111
all 112
imp 5 113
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
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 7 17
imp 276 89
all 277
imp 278 89
imp 200 279
all 280
all 281
s 127
+ 283 1
v n5
s 285
= 284 286
imp 287 89
all 288
imp 289 89
* 283 5
+ 291 112
= 292 285
* 283 1
+ 294 17
= 295 285
imp 296 204
imp 293 297
imp 290 298
all 299
all 300
all 301
all 302
all 303
all 304
= 169 222
imp 306 89
all 307
imp 308 89
+ 227 17
= 310 127
imp 311 89
all 312
imp 313 89
imp 314 89
imp 309 315
imp 316 89
= 228 127
imp 318 89
all 319
imp 320 89
imp 321 89
imp 226 322
imp 323 89
imp 324 104
imp 317 325
all 326
all 327
all 328
all 329
imp 264 255
all 331
all 332
all 333
all 334
* 222 127
s 336
= 169 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 17
= 285 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 7 337
imp 351 89
all 352
imp 353 89
+ 342 5
= 285 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 354 360
imp 361 89
imp 362 104
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 51
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
v n6
s 387
= 169 388
imp 389 89
all 390
imp 391 89
v n7
* 5 393
s 394
+ 395 1
s 168
* 397 112
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 394
= 127 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 264 412
imp 392 413
all 414
all 415
+ 222 1
s 283
* 418 5
s 419
= 417 420
imp 421 89
all 422
imp 423 89
* 1 420
+ 425 112
= 17 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 424 431
imp 432 89
imp 433 89
imp 416 434
imp 435 89
imp 436 89
imp 386 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 169 393
imp 446 89
all 447
imp 448 89
v n8
* 5 450
s 451
+ 452 1
= 453 399
imp 454 89
all 455
imp 456 89
+ 404 451
= 127 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 457 463
imp 464 89
imp 264 465
imp 449 466
all 467
all 468
* 286 5
s 470
= 417 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 469 485
imp 486 89
imp 487 89
imp 386 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
* 1 112
= 5 497
imp 498 89
imp 496 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 445 504
all 505
all 506
all 507
= 169 0
imp 509 89
all 510
imp 511 89
* 5 387
s 513
+ 514 1
= 515 399
imp 516 89
all 517
imp 518 89
+ 404 513
= 127 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
imp 264 527
imp 512 528
all 529
all 530
= 417 373
imp 532 89
all 533
imp 534 89
+ 378 112
= 17 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 543 89
imp 531 544
imp 545 89
imp 546 89
imp 386 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
= 1 51
imp 555 556
all 557
all 558
= 284 471
imp 560 89
all 561
imp 562 89
+ 476 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 469 572
imp 573 89
imp 574 89
imp 386 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 496 104
imp 583 584
all 585
all 586
all 587
all 588
= 216 17
imp 590 89
all 591
imp 592 89
= 216 5
imp 594 89
all 595
imp 596 89
= 216 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 216 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 285
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 285
s 689
* 690 5
* 222 285
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 279 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 337 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 227
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 222
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 337 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 285 5
= 769 343
imp 770 89
all 771
imp 772 89
imp 773 89
imp 341 774
imp 775 89
imp 768 776
imp 350 777
all 778
all 779
all 780
all 781
all 782
= 216 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 343
imp 795 89
all 796
imp 797 89
imp 798 89
imp 341 799
imp 800 89
= 169 285
imp 802 89
all 803
imp 804 89
* 168 387
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 393 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 264 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 291
= 417 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 387
imp 897 89
all 898
imp 899 89
* 168 393
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 450 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 264
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 450
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 285 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 413
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 386 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 285
s 989
+ 990 1
= 991 420
imp 992 89
all 993
imp 994 89
+ 425 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 416 1004
imp 1005 89
imp 1006 89
imp 386 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 285
s 1020
+ 1021 1
= 1022 399
imp 1023 89
all 1024
imp 1025 89
+ 404 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 264 1034
imp 512 1035
all 1036
all 1037
imp 386 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 386 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 370 5
s 1059
= 417 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 386 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
+ 662 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
imp 988 1091
all 1092
* 112 168
+ 1094 1
= 1095 5
imp 1096 89
all 1097
imp 1098 89
imp 445 1099
all 1100
imp 1093 1101
all 1102
* 17 0
+ 1104 1
= 1105 5
imp 1106 89
all 1107
imp 1108 89
imp 555 1109
all 1110
ind 1093
= 1105 0
imp 1113 89
all 1114
imp 1115 89
* 112 0
+ 1117 1
= 1118 0
imp 1119 89
all 1120
imp 1121 89
= 1118 5
imp 1123 89
all 1124
imp 1125 89
imp 97 1126
imp 1122 1127
* 127 0
+ 1129 1
= 1130 17
imp 1131 89
all 1132
imp 1133 89
= 1130 5
imp 1135 89
all 1136
imp 1137 89
imp 108 1138
imp 1134 1139
all 1140
* 5 0
hyp
spec 125 1142 1143
spec 1141 0 1144
spec 1128 1 1145
= 1142 0
= 1104 1
imp 1148 1126
spec 110 1142 1143
spec 1149 0 1150
mul0 5
law 1152
mp 1147 1151 1153
mp 1116 1146 1154
= 2 17
imp 1156 89
all 1157
imp 1158 89
imp 108 97
imp 1159 1160
all 1161
spec 125 0 1143
spec 1162 1 1163
spec 1161 1 1164
spec 97 1 1143
mp 97 1165 1166
= 1 1
spec 110 1 1143
spec 109 1 1169
refl 1
law 1171
mp 1168 1170 1172
mp 92 1167 1173
mp 97 1155 1174
intro 1175
gen 1176
mp 1111 1112 1177
= 17 0
imp 1179 89
= 5 0
imp 1181 89
s 393
= 169 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 466
all 1188
all 1189
s 286
* 1191 5
s 1192
= 417 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1190 1207
imp 1208 89
imp 1209 89
imp 386 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
= 169 450
imp 1219 89
all 1220
imp 1221 89
* 5 939
s 1223
+ 1224 1
= 1225 399
imp 1226 89
all 1227
imp 1228 89
+ 404 1223
= 127 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 264 1237
imp 1222 1238
all 1239
all 1240
* 388 5
s 1242
= 417 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 112
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 89
imp 1241 1257
imp 1258 89
imp 1259 89
imp 386 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
* 1 127
= 5 1269
imp 1270 89
imp 1268 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1218 1276
imp 392 1238
all 1278
all 1279
imp 1280 434
imp 1281 89
imp 1282 89
imp 386 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 399
imp 1296 89
all 1297
imp 1298 89
+ 404 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 264 1307
imp 449 1308
all 1309
all 1310
imp 1311 485
imp 1312 89
imp 1313 89
imp 386 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
* 1 285
= 5 1323
imp 1324 89
imp 1322 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1291 1330
all 1331
spec 507 17 1143
spec 1332 5 1333
spec 1277 1 1334
mp 445 1335 1143
* 127 222
+ 1337 1
= 1338 17
imp 1339 89
all 1340
imp 1341 89
* 127 112
+ 1343 127
+ 1344 1
= 1345 17
imp 1346 89
all 1347
imp 1348 89
= 1338 1344
imp 1350 89
all 1351
imp 1352 89
* 285 283
+ 1354 1
* 285 127
+ 1356 285
= 1355 1357
imp 1358 89
all 1359
imp 1360 89
+ 1357 1
= 1362 5
imp 1363 89
all 1364
imp 1365 89
= 1355 5
imp 1367 89
all 1368
imp 1369 89
imp 1366 1370
imp 1361 1371
* 387 286
+ 1373 1
= 1374 17
imp 1375 89
all 1376
imp 1377 89
= 1374 5
imp 1379 89
all 1380
imp 1381 89
imp 108 1382
imp 1378 1383
all 1384
+ 662 112
spec 125 1094 1143
spec 1385 1386 1387
spec 1372 5 1388
= 1094 1386
= 1337 1
imp 1391 1370
spec 110 1094 1143
spec 1392 1386 1393
* 17 112
+ 1395 112
= 1 1344
+ 1 127
= 1344 1398
* 127 1
= 1400 1269
spec 66 112 1143
spec 1401 17 1402
refl 1386
law 1404
subst 1399 662 1395 1403 1405
subst 1397 1386 1396 1406 1405
+ 51 17
* 112 1408
+ 51 112
* 127 1410
= 1411 1
+ 112 1395
= 128 1398
spec 15 112 1143
spec 1414 1395 1415
* 112 51
+ 1417 662
* 127 51
+ 1419 1343
= 1420 1
+ 112 662
+ 127 1343
= 1423 128
refl 1422
law 1425
subst 1424 662 1395 1403 1426
+ 1 1343
= 1420 1428
spec 53 112 1143
refl 1418
law 1431
subst 1429 1417 112 1430 1432
subst 1421 1422 1413 1427 1433
* 127 216
+ 1419 1400
= 1435 1436
* 285 8
* 285 5
* 285 1
+ 1439 1440
= 1438 1441
all 1442
spec 74 112 1143
spec 1443 51 1444
spec 1437 17 1445
subst 1412 1418 1413 1434 1446
subst 1412 1413 1396 1416 1447
= 1337 1400
= 222 1
+ 17 51
+ 1 112
= 113 1452
spec 15 17 1143
spec 1453 51 1454
+ 112 51
= 1 1456
= 1456 1
+ 17 0
s 1459
+ 112 0
s 1461
= 1462 193
add0 17
law 1464
refl 1460
law 1466
subst 1463 1459 17 1465 1467
addS 17 0
law 1469
subst 1458 1460 168 1468 1470
refl 1451
law 1472
subst 1457 1451 168 1471 1473
subst 1450 1451 1408 1455 1474
refl 1094
law 1476
subst 1449 168 1408 1475 1477
subst 1391 1409 1396 1448 1478
subst 1391 1396 1386 1407 1479
mp 1390 1394 1480
mp 1353 1389 1481
* 5 127
+ 1483 1
= 1484 17
imp 1485 89
all 1486
imp 1487 89
= 1345 1483
imp 1489 89
all 1490
imp 1491 89
* 17 285
= 1362 1493
imp 1494 89
all 1495
imp 1496 89
+ 1493 1
= 1498 5
imp 1499 89
all 1500
imp 1501 89
imp 1502 1366
imp 1497 1503
* 387 285
+ 1505 387
+ 1506 1
= 1507 17
imp 1508 89
all 1509
imp 1510 89
= 1507 5
imp 1512 89
all 1513
imp 1514 89
imp 108 1515
imp 1511 1516
all 1517
spec 125 1386 1143
spec 1518 497 1519
spec 1504 5 1520
+ 5 5
+ 1522 1
= 1523 1483
imp 1524 89
all 1525
imp 1526 89
= 1345 1522
imp 1528 89
all 1529
imp 1530 89
+ 17 17
= 1362 1532
imp 1533 89
all 1534
imp 1535 89
+ 1532 1
= 1537 5
imp 1538 89
all 1539
imp 1540 89
imp 1541 1366
imp 1536 1542
+ 1 1
spec 1518 1544 1519
spec 1543 497 1545
+ 1343 1
= 1547 5
imp 1548 89
all 1549
imp 1550 89
+ 1356 1
= 1552 17
imp 1553 89
all 1554
imp 1555 89
+ 285 1
= 1557 5
imp 1558 89
all 1559
imp 1560 89
= 1362 18
imp 1562 89
all 1563
imp 1564 89
imp 1561 1565
imp 1556 1566
+ 1505 1
= 1568 112
imp 1569 89
all 1570
imp 1571 89
+ 1505 17
+ 1573 1
= 1574 135
imp 1575 89
all 1576
imp 1577 89
imp 108 1578
imp 1572 1579
all 1580
* 393 387
+ 1582 1
= 1583 112
imp 1584 89
all 1585
imp 1586 89
+ 1582 17
+ 1588 1
= 1589 135
imp 1590 89
all 1591
imp 1592 89
imp 108 1593
imp 1587 1594
all 1595
all 1596
spec 144 662 1143
spec 1597 1 1598
spec 1581 112 1599
spec 1567 1 1600
= 1552 5
imp 1602 89
all 1603
imp 1604 89
imp 1268 1605
spec 1606 1 1143
mp 496 1607 1143
mp 1551 1601 1608
= 128 1343
imp 1610 89
all 1611
imp 1612 89
= 1557 1356
imp 1614 89
all 1615
imp 1616 89
imp 1605 1561
imp 1617 1618
+ 387 1
= 1620 17
imp 1621 89
all 1622
imp 1623 89
= 1620 5
imp 1625 89
all 1626
imp 1627 89
imp 108 1628
imp 1624 1629
all 1630
spec 125 112 1143
spec 1631 662 1632
spec 1619 1 1633
+ 1419 1
= 1635 1343
imp 1636 89
all 1637
imp 1638 89
= 128 1419
imp 1640 89
all 1641
imp 1642 89
* 285 51
= 1557 1644
imp 1645 89
all 1646
imp 1647 89
+ 1644 1
= 1649 5
imp 1650 89
all 1651
imp 1652 89
imp 1653 1561
imp 1648 1654
spec 1631 1417 1632
spec 1655 662 1656
= 112 1417
= 127 1
imp 1659 1561
spec 110 112 1143
spec 1660 1417 1661
= 1 1419
refl 1417
law 1664
subst 1663 1417 112 1430 1665
mp 1658 1662 1666
mp 1643 1657 1667
= 1547 1343
imp 1669 89
all 1670
imp 1671 89
= 1649 1356
imp 1673 89
all 1674
imp 1675 89
imp 1605 1653
imp 1676 1677
* 387 51
+ 1679 1
= 1680 17
imp 1681 89
all 1682
imp 1683 89
= 1680 5
imp 1685 89
all 1686
imp 1687 89
imp 108 1688
imp 1684 1689
all 1690
spec 125 1417 1143
spec 1691 662 1692
spec 1678 662 1693
= 128 127
imp 1695 89
all 1696
imp 1697 89
= 1557 285
imp 1699 89
all 1700
imp 1701 89
= 1649 1439
imp 1703 89
all 1704
imp 1705 89
imp 597 1706
imp 1702 1707
= 1620 387
imp 1709 89
all 1710
imp 1711 89
* 387 17
+ 1713 1
* 387 5
= 1714 1715
imp 1716 89
all 1717
imp 1718 89
imp 108 1719
imp 1712 1720
all 1721
+ 393 1
= 1723 112
imp 1724 89
all 1725
imp 1726 89
* 393 17
+ 1728 1
= 1729 148
imp 1730 89
all 1731
imp 1732 89
imp 108 1733
imp 1727 1734
all 1735
all 1736
spec 157 112 1143
spec 1737 112 1738
spec 1722 51 1739
spec 1708 17 1740
spec 92 112 1143
mp 1698 1741 1742
= 0 17
imp 1744 89
= 2 112
imp 1746 89
all 1747
imp 1748 89
= 0 1
imp 1750 89
imp 1751 597
imp 97 1752
spec 210 0 1143
spec 1753 17 1754
spec 97 17 1143
mp 1749 1755 1756
refl 0
law 1758
subst 191 0 17 1143 1759
mp 1179 1143 1760
intro 1761
mp 1745 1757 1762
mp 787 1743 1763
mp 1639 1694 1764
= 662 662
= 1343 1
imp 1767 1605
spec 110 662 1143
spec 1768 662 1769
refl 662
law 1771
mp 1766 1770 1772
mp 1672 1765 1773
mp 1639 1668 1774
mp 1613 1634 1775
mp 1551 1776 1608
mp 853 1609 1777
mp 1531 1546 1778
* 5 370
+ 1780 1
= 1781 1483
imp 1782 89
all 1783
imp 1784 89
= 1523 1780
imp 1786 89
all 1787
imp 1788 89
* 17 370
= 1537 1790
imp 1791 89
all 1792
imp 1793 89
+ 1790 1
= 1795 5
imp 1796 89
all 1797
imp 1798 89
imp 1799 1541
imp 1794 1800
+ 112 112
+ 1802 1
= 1803 17
imp 1804 89
all 1805
imp 1806 89
= 1803 5
imp 1808 89
all 1809
imp 1810 89
imp 108 1811
imp 1807 1812
all 1813
* 1 370
spec 125 1544 1143
spec 1814 1815 1816
spec 1801 497 1817
= 1544 1815
= 1522 1
imp 1820 1541
spec 110 1544 1143
spec 1821 1815 1822
= 1 1780
= 1780 1
+ 51 51
* 1 1826
* 5 1826
= 1828 1
+ 52 52
* 5 51
+ 1831 1831
= 1832 1
+ 1 52
+ 5 1831
= 1835 8
spec 53 1 1143
refl 1834
law 1838
subst 1836 52 1 1837 1839
+ 1 1831
= 1832 1841
refl 1830
law 1843
subst 1842 52 1 1837 1844
subst 1833 1834 1544 1840 1845
* 5 216
+ 1831 59
= 1847 1848
spec 74 1 1143
spec 73 51 1850
spec 1849 51 1851
subst 1829 1830 1544 1846 1852
= 1780 59
= 1 1826
= 1826 1
+ 51 0
s 1857
= 1858 193
add0 51
law 1860
refl 1858
law 1862
subst 1859 1857 51 1861 1863
addS 51 0
law 1865
subst 1856 1858 370 1864 1866
refl 1826
law 1868
subst 1855 1826 370 1867 1869
refl 1815
law 1871
subst 1854 370 1826 1870 1872
subst 1825 1827 1544 1853 1873
subst 1824 1815 1544 1874 1872
mp 1819 1823 1875
mp 1789 1818 1876
= 1484 1483
imp 1878 89
all 1879
imp 1880 89
= 1795 1493
imp 1882 89
all 1883
imp 1884 89
imp 1502 1799
imp 1885 1886
* 112 370
+ 1888 1
= 1889 17
imp 1890 89
all 1891
imp 1892 89
= 1889 5
imp 1894 89
all 1895
imp 1896 89
imp 108 1897
imp 1893 1898
all 1899
spec 125 1815 1143
spec 1900 497 1901
spec 1887 497 1902
= 371 127
imp 1904 89
all 1905
imp 1906 89
= 25 17
imp 1908 89
all 1909
imp 1910 89
= 371 5
imp 1912 89
all 1913
imp 1914 89
= 1795 69
imp 1916 89
all 1917
imp 1918 89
imp 1915 1919
imp 1911 1920
= 113 112
imp 1922 89
all 1923
imp 1924 89
= 1087 148
imp 1926 89
all 1927
imp 1928 89
imp 108 1929
imp 1925 1930
all 1931
spec 157 1 1143
spec 156 1 1933
spec 1932 370 1934
spec 1921 112 1935
spec 92 1 1143
mp 92 1936 1937
= 51 112
imp 1939 89
= 51 1
imp 1941 89
imp 1942 1915
imp 597 1943
spec 210 51 1143
spec 1944 112 1945
= 0 112
imp 1947 89
= 2 127
imp 1949 89
all 1950
imp 1951 89
spec 1753 112 1754
spec 97 112 1143
mp 1952 1953 1954
= 112 0
subst 191 0 112 1143 1759
mp 1956 1143 1957
intro 1958
mp 1948 1955 1959
mp 673 1946 1960
= 112 51
refl 51
law 1963
subst 556 51 112 1143 1964
mp 1962 1143 1965
intro 1966
mp 1940 1961 1967
mp 1907 1938 1968
mp 1785 1903 1969
= 497 497
= 1483 1
imp 1972 1502
spec 110 497 1143
spec 1973 497 1974
refl 497
law 1976
mp 1971 1975 1977
mp 1881 1970 1978
mp 1785 1877 1979
mp 1527 1779 1980
mp 1492 1521 1981
= 497 5
spec 1973 5 1974
= 1 17
refl 5
law 1986
subst 1985 5 497 1143 1987
mp 1983 1984 1988
mp 1488 1982 1989
mp 1349 1482 1990
intro 1991
mp 498 1143 1143
intro 1993
intro 1994
mp 500 1143 1995
intro 1996
dne 1997
mp 498 1992 1998
intro 1999
mp 496 1143 1143
intro 2001
intro 2002
mp 500 1143 2003
intro 2004
dne 2005
mp 496 2000 2006
intro 2007
mp 501 2008 1143
mp 1342 1143 2009
intro 2010
gen 2011
mp 503 1336 2012
intro 2013
dne 2014
mp 1099 1143 2015
intro 2016
* 127 6
+ 2018 1
= 2019 17
imp 2020 89
all 2021
imp 2022 89
subst 1985 5 0 1143 1987
* 17 51
= 2025 1
= 1417 1
= 1635 5
imp 2028 89
all 2029
imp 2030 89
imp 2027 2031
spec 110 2025 1143
spec 2032 1 2033
= 1 5
imp 1055 413
all 2036
all 2037
+ 286 1
= 2039 1060
imp 2040 89
all 2041
imp 2042 89
+ 1065 285
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 89
imp 2038 2052
imp 2053 89
imp 2054 89
imp 386 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2038 1074
imp 2064 89
imp 2065 89
imp 386 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 1055 466
all 2075
all 2076
= 284 1060
imp 2078 89
all 2079
imp 2080 89
+ 1065 127
= 17 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
imp 2089 89
imp 2077 2090
imp 2091 89
imp 2092 89
imp 386 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2077 1074
imp 2102 89
imp 2103 89
imp 386 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 104
imp 2101 2113
imp 1055 1238
all 2115
all 2116
imp 2117 2090
imp 2118 89
imp 2119 89
imp 386 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2117 1074
imp 2129 89
imp 2130 89
imp 386 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 104
imp 2128 2140
all 2141
imp 1311 572
imp 2143 89
imp 2144 89
imp 386 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 1322 104
imp 2153 2154
all 2155
all 2156
spec 588 17 1143
spec 2157 51 2158
spec 2142 1 2159
spec 2114 17 2160
imp 805 466
all 2162
all 2163
* 222 5
s 2165
= 284 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 89
imp 2164 2180
imp 2181 89
imp 2182 89
imp 386 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 193 51
subst 2192 0 5 2024 1964
subst 2191 6 51 2193 1143
mp 2074 2161 2194
spec 1085 17 1143
mp 2063 2195 2196
subst 2035 1 17 2197 1172
spec 53 17 1143
subst 2027 17 1 2198 2199
mp 2026 2034 2200
subst 2023 0 5 2024 2201
mp 1099 1143 2202
intro 2203
mp 1182 2017 2204
intro 2205
dne 2206
mp 1099 1143 2207
intro 2208
* 5 222
+ 2210 1
= 2211 17
imp 2212 89
all 2213
imp 2214 89
= 1 112
refl 17
law 2217
subst 2216 17 0 1143 2218
* 0 168
+ 2220 1
= 2221 0
imp 2222 89
all 2223
imp 2224 89
* 0 222
+ 2226 1
= 2227 0
imp 2228 89
all 2229
imp 2230 89
= 2227 5
imp 2232 89
all 2233
imp 2234 89
imp 97 2235
imp 2231 2236
* 0 283
+ 2238 1
= 2239 17
imp 2240 89
all 2241
imp 2242 89
= 2239 5
imp 2244 89
all 2245
imp 2246 89
imp 108 2247
imp 2243 2248
all 2249
* 0 6
spec 125 2251 1143
spec 2250 0 2252
spec 2237 1 2253
= 2251 0
= 2220 1
imp 2256 2235
spec 110 2251 1143
spec 2257 0 2258
+ 51 5
* 0 2260
spec 49 2260 1143
= 2220 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1143
spec 2266 51 2267
= 1 1451
= 1451 1
+ 5 0
s 2271
= 1460 193
add0 5
law 2274
refl 2272
law 2276
subst 2273 2271 5 2275 2277
addS 5 0
law 2279
subst 2270 2272 6 2278 2280
refl 2265
law 2282
subst 2269 2265 6 2281 2283
subst 2264 2265 2260 2268 2284
refl 2251
law 2286
subst 2263 6 2260 2285 2287
subst 2256 2261 0 2262 2288
mp 2255 2259 2289
mp 2225 2254 2290
mp 97 2291 1174
subst 2215 0 17 2219 2292
mp 1099 1143 2293
intro 2294
mp 1180 2209 2295
intro 2296
dne 2297
intro 2298
gen 2299
intro 2300
gen 2301
mp 1103 1178 2302
intro 2303
gen 2304
intro 2305
imp 1055 528
all 2307
all 2308
imp 2309 1074
imp 2310 89
imp 2311 89
imp 386 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
spec 56 1 1143
* 112 127
s 2322
+ 2323 1
= 2324 1060
imp 2325 89
all 2326
imp 2327 89
+ 1065 2322
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 2309 2337
imp 2338 89
imp 2339 89
imp 386 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 555 2348
spec 1018 1 1143
spec 1017 0 2350
spec 2349 51 2351
spec 1050 1 1143
mp 1050 2352 2353
subst 2320 55 1 2321 2354
gen 2355
mp 1086 2306 2356
intro 2357
= 51 379
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 377 2363
imp 2364 89
= 51 257
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 246 2370
imp 2371 89
s 1483
+ 2373 1
= 2374 399
imp 2375 89
all 2376
imp 2377 89
+ 404 1483
= 51 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2372 2386
imp 512 2387
all 2388
all 2389
imp 2365 89
imp 2390 2391
imp 2392 89
imp 2393 89
imp 2365 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
spec 1048 51 1143
* 51 51
s 2401
= 371 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 51
= 51 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
* 168 51
s 2416
= 7 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 5
= 51 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
* 5 112
s 2431
+ 2432 1
* 397 51
s 2434
= 2433 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 2431
= 51 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2430 2448
imp 512 2449
all 2450
all 2451
imp 2415 89
imp 2452 2453
imp 2454 89
imp 2455 89
imp 2415 2456
imp 2457 89
spec 2397 51 1143
+ 370 0
= 2460 2402
spec 2404 0 1143
= 2460 1
= 1 2402
= 2402 1
= 2402 193
spec 56 51 1143
refl 2402
law 2468
subst 2466 2401 51 2467 2469
subst 2465 370 1826 1870 2470
subst 2464 2402 1826 2471 2469
+ 1826 0
add0 1826
law 2474
+ 1 0
= 2460 2476
refl 2460
law 2478
subst 2477 370 1826 1870 2479
subst 2463 2473 1826 2475 2480
subst 2463 1826 2402 2472 2481
mp 2461 2462 2482
intro 2483
mp 2406 1143 2484
* 0 2402
+ 2486 51
= 51 2487
spec 2410 0 1143
= 1 2487
= 2487 1
+ 0 51
spec 3 51 1143
+ 1 51
= 2487 2494
= 2486 1
* 0 1826
spec 49 1826 1143
= 2486 48
refl 2486
law 2500
subst 2499 2402 1826 2471 2501
subst 2496 2497 0 2498 2502
refl 2487
law 2504
subst 2495 2486 0 2503 2505
subst 2491 2492 51 2493 2506
subst 2490 2487 51 2507 2505
mp 2488 2489 2508
intro 2509
mp 2412 2485 2510
intro 2511
mp 2415 1143 2512
= 169 17
imp 2514 89
all 2515
imp 2516 89
spec 181 5 1143
= 417 0
imp 2519 89
all 2520
imp 2521 89
= 417 5
imp 2523 89
all 2524
imp 2525 89
imp 97 2526
imp 2522 2527
= 284 17
imp 2529 89
all 2530
imp 2531 89
= 284 5
imp 2533 89
all 2534
imp 2535 89
imp 108 2536
imp 2532 2537
all 2538
spec 125 6 1143
spec 2539 0 2540
spec 2528 5 2541
mp 512 2542 1143
spec 97 5 1143
mp 1159 2543 2544
mp 2517 2518 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
mp 2452 1143 2552
mp 2415 2553 2512
intro 2554
mp 2455 2513 2555
intro 2556
mp 2458 2459 2557
intro 2558
mp 2399 2400 2559
intro 2560
gen 2561
mp 1051 2358 2562
intro 2563
* 127 387
s 2565
+ 2566 1
= 2567 1193
imp 2568 89
all 2569
imp 2570 89
+ 1198 2565
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 1190 2580
imp 2581 89
imp 2582 89
imp 386 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
s 450
= 169 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 1238
all 2597
all 2598
* 285 393
s 2600
+ 2601 1
s 388
* 2603 5
s 2604
= 2602 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 2600
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
imp 2599 2619
imp 2620 89
imp 2621 89
imp 386 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
= 7 690
imp 2631 89
all 2632
imp 2633 89
* 1 690
+ 2635 5
= 387 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 264
imp 2596 2644
all 2645
all 2646
imp 2647 89
imp 2618 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
s 1183
* 2656 5
s 2657
= 417 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 112
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
s 939
= 169 2672
imp 2673 89
all 2674
imp 2675 89
imp 820 264
imp 2676 2677
all 2678
all 2679
imp 2680 89
imp 2671 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
* 17 127
= 939 908
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 906 2695
imp 2696 89
imp 2697 264
imp 900 2698
all 2699
all 2700
imp 2701 89
imp 896 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
all 2710
all 2711
spec 931 5 1143
spec 2712 1 2713
spec 929 222 2714
spec 2689 2690 2715
imp 2676 1308
all 2717
all 2718
* 387 450
s 2720
+ 2721 1
= 2722 2658
imp 2723 89
all 2724
imp 2725 89
+ 2663 2720
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 2734 89
imp 2719 2735
imp 2736 89
imp 2737 89
imp 386 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
s 1292
= 169 2747
imp 2748 89
all 2749
imp 2750 89
v n11
* 5 2752
s 2753
+ 2754 1
= 2755 399
imp 2756 89
all 2757
imp 2758 89
+ 404 2753
= 127 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 264 2767
imp 2751 2768
all 2769
all 2770
* 393 939
s 2772
+ 2773 1
s 2592
* 2775 5
s 2776
= 2774 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 2772
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2771 2791
imp 2792 89
imp 2793 89
imp 386 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
= 112 379
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 377 2807
imp 2808 89
= 285 257
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 246 2814
imp 2815 89
= 285 1300
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 1299 2821
imp 2822 89
imp 2816 2823
imp 2676 2824
all 2825
all 2826
= 112 2727
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2726 2832
imp 2833 89
imp 2834 89
imp 2827 2835
imp 2836 89
imp 2837 89
imp 2809 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
spec 2800 5 1143
spec 2841 1 1143
* 51 112
s 2846
= 371 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 51
= 127 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
= 216 388
imp 2861 89
all 2862
imp 2863 89
= 216 1183
imp 2865 89
all 2866
imp 2867 89
* 51 127
s 2869
= 7 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 5
= 285 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
* 51 17
s 2884
= 7 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 5
= 112 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2883 2898
imp 2868 2899
spec 2646 0 1143
spec 2900 51 2901
spec 220 285 1143
mp 2864 2902 2903
mp 2860 2904 1143
mp 386 1143 2905
= 5 393
imp 2907 89
* 397 285
s 2909
= 1225 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 1223
= 387 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
+ 397 1
= 2924 2592
imp 2925 89
all 2926
imp 2927 89
s 222
+ 2929 1
= 2930 2672
imp 2931 89
all 2932
imp 2933 89
* 2929 387
s 2935
= 7 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 5
= 393 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
* 2929 127
s 2950
= 7 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 5
= 285 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2949 2964
imp 2934 2965
* 1 450
imp 915 2643
imp 2751 2968
all 2969
spec 2970 6 1143
spec 2966 2967 2971
= 2930 6
imp 2973 89
all 2974
imp 2975 89
imp 2526 2976
spec 175 6 1143
spec 2977 393 2978
mp 1222 2979 1143
mp 2928 2972 2980
= 417 939
imp 2982 89
all 2983
imp 2984 89
* 222 387
s 2986
= 7 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 5
= 393 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
= 1295 2936
imp 3001 89
all 3002
imp 3003 89
+ 2941 1293
= 393 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3000 3012
imp 2985 3013
= 169 1292
imp 3015 89
all 3016
imp 3017 89
* 397 393
s 3019
= 2755 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 2753
= 450 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 915 3033
imp 3018 3034
all 3035
spec 3036 5 1143
spec 3014 1 3037
mp 1222 3038 1143
all 2970
s 2752
= 169 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 949
all 3046
all 3047
= 417 2672
imp 3049 89
all 3050
imp 3051 89
imp 362 3000
imp 3052 3053
imp 3048 3054
v n12
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 168 939
s 3062
= 7 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 5
= 1292 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 915
imp 3061 3077
all 3078
all 3079
imp 2643 915
imp 2751 3081
imp 3080 3082
all 3083
* 168 1292
s 3085
= 7 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 5
= 2752 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3099 948
imp 805 3100
all 3101
all 3102
imp 820 948
imp 956 3104
imp 3103 3105
all 3106
all 3107
* 168 2752
s 3109
= 7 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 5
= 3056 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
= 1292 813
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 811 3128
imp 3129 89
imp 3123 3130
imp 805 3131
all 3132
all 3133
= 450 861
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 859 3139
imp 3140 89
imp 3141 3076
imp 956 3142
imp 3134 3143
all 3144
all 3145
all 3146
* 168 3056
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
v n13
* 1 3149
+ 3155 5
= 3154 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3153 3161
imp 3162 89
imp 3163 820
imp 805 3164
all 3165
all 3166
imp 963 3099
imp 956 3168
imp 3167 3169
all 3170
all 3171
all 3172
all 3173
v n14
= 3175 941
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 938 3180
imp 3181 89
imp 3182 820
imp 805 3183
all 3184
all 3185
= 3056 813
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 811 3191
imp 3192 89
imp 963 3193
imp 956 3194
imp 3186 3195
all 3196
all 3197
all 3198
all 3199
all 3200
spec 972 285 1143
spec 3201 127 3202
spec 3174 112 3203
spec 3147 17 3204
spec 3108 1183 3205
spec 3084 5 3206
spec 3055 1 3207
mp 3040 3208 1143
mp 2596 3209 1143
mp 264 3210 1143
mp 2643 3039 3211
mp 2923 2981 3212
intro 3213
= 25 450
imp 3215 89
all 3216
imp 3217 89
= 17 1
imp 3219 89
imp 3220 2526
imp 121 3221
spec 210 5 1143
spec 3222 393 3223
= 417 6
imp 3225 89
all 3226
imp 3227 89
imp 3228 121
spec 620 5 1143
spec 3229 393 3230
mp 2596 3231 1143
mp 3218 3224 3232
mp 2908 3233 1143
mp 1222 3214 3234
mp 1237 1143 3235
intro 3236
* 17 1292
s 3238
+ 3239 1
s 6
* 3241 127
s 3242
= 3240 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 3238
= 285 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
subst 1985 5 393 1143 1987
s 2672
* 3258 127
s 3259
= 1295 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 1293
= 285 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
* 2592 112
s 3274
= 7 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 5
= 127 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
+ 1183 1
= 3289 3275
imp 3290 89
all 3291
imp 3292 89
+ 3280 393
= 127 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
+ 2592 1
* 2672 127
s 3303
= 3302 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 450
= 285 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
= 7 3304
imp 3318 89
all 3319
imp 3320 89
+ 3309 5
= 285 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
= 393 1
imp 3329 3330
imp 3317 3331
* 2747 285
s 3333
= 169 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 17
= 387 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
= 7 3334
imp 3348 89
all 3349
imp 3350 89
+ 3339 5
= 387 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3351 3357
imp 3358 89
imp 3359 104
imp 3347 3360
all 3361
= 169 2987
imp 3363 89
all 3364
imp 3365 89
+ 2992 17
= 393 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3000 104
imp 3374 3375
all 3376
all 3377
= 450 343
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 341 3383
imp 3384 89
= 450 355
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 354 3390
imp 3391 89
imp 3392 104
imp 3385 3393
all 3394
all 3395
all 3396
spec 368 112 1143
spec 3397 17 3398
spec 3378 393 3399
spec 3362 387 3400
spec 3332 1 3401
* 2592 285
s 3403
= 3289 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 393
= 387 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
= 3302 2592
imp 3418 89
all 3419
imp 3420 89
+ 2672 1
= 3422 2672
imp 3423 89
all 3424
imp 3425 89
* 2672 387
s 3427
= 7 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 5
= 393 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 3329
imp 3426 3442
spec 2970 393 1143
spec 3443 387 3444
spec 92 1183 1143
mp 3421 3445 3446
mp 3417 3447 1143
mp 3301 3402 3448
= 169 734
imp 3450 89
all 3451
imp 3452 89
* 1 734
+ 3454 17
= 285 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
subst 3462 5 393 1143 1143
mp 3288 3449 3463
subst 3273 387 1 3464 1143
subst 3256 393 5 3257 3465
mp 1237 1143 3466
intro 3467
mp 2908 3237 3468
intro 3469
dne 3470
intro 3471
intro 3472
gen 3473
gen 3474
mp 2599 1143 3475
mp 2618 3476 1143
intro 3477
mp 2621 2906 3478
intro 3479
mp 2624 2845 3480
intro 3481
mp 2843 2844 3482
intro 3483
intro 3484
mp 2647 1143 1143
intro 3486
intro 3487
mp 2649 1143 3488
intro 3489
dne 3490
mp 2647 3485 3491
intro 3492
mp 2618 1143 1143
intro 3494
intro 3495
mp 2649 1143 3496
intro 3497
dne 3498
mp 2618 3493 3499
intro 3500
mp 2650 3501 1143
mp 2802 1143 3502
intro 3503
gen 3504
mp 2652 1143 3505
intro 3506
dne 3507
mp 2746 1143 3508
intro 3509
gen 3510
mp 2655 2716 3511
intro 3512
dne 3513
intro 3514
mp 896 1143 1143
intro 3516
intro 3517
mp 978 1143 3518
intro 3519
dne 3520
mp 896 3515 3521
intro 3522
mp 976 1143 1143
intro 3524
intro 3525
mp 978 1143 3526
intro 3527
dne 3528
mp 976 3523 3529
intro 3530
mp 979 1143 1143
intro 3532
intro 3533
mp 981 1143 3534
intro 3535
dne 3536
mp 979 3531 3537
intro 3538
mp 386 1143 1143
intro 3540
intro 3541
mp 981 1143 3542
intro 3543
dne 3544
mp 386 3539 3545
intro 3546
mp 982 3547 1143
mp 2630 1143 3548
intro 3549
gen 3550
mp 984 1143 3551
intro 3552
dne 3553
mp 2591 1143 3554
intro 3555
gen 3556
mp 987 1143 3557
intro 3558
dne 3559
intro 3560
gen 3561
gen 3562
gen 3563
mp 1019 2564 3564
intro 3565
* 222 393
s 3567
= 7 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 5
= 450 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
all 3582
imp 948 89
all 3584
imp 3585 89
= 1292 257
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 246 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
all 3596
spec 274 387 1143
spec 3597 285 3598
spec 3586 5 3599
= 169 3568
imp 3601 89
all 3602
imp 3603 89
+ 3573 17
= 450 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
* 283 450
s 3613
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 939 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
= 169 693
imp 3628 89
all 3629
imp 3630 89
* 1 693
+ 3632 17
= 387 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
= 7 693
imp 3641 89
all 3642
imp 3643 89
+ 3632 5
= 387 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
* 283 387
s 3653
= 169 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 17
= 393 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
= 7 3654
imp 3668 89
all 3669
imp 3670 89
+ 3659 5
= 393 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 3679 104
imp 3667 3680
* 286 393
s 3682
= 169 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 17
= 450 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
= 7 3683
imp 3697 89
all 3698
imp 3699 89
+ 3688 5
= 450 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 104
imp 3696 3709
all 3710
* 222 450
s 3712
= 169 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 17
= 939 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
= 7 3713
imp 3727 89
all 3728
imp 3729 89
+ 3718 5
= 939 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 104
imp 3726 3739
all 3740
all 3741
= 1292 343
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 341 3747
imp 3748 89
= 1292 355
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 354 3754
imp 3755 89
imp 3756 104
imp 3749 3757
all 3758
all 3759
all 3760
spec 368 285 1143
spec 3761 127 3762
spec 3742 17 3763
spec 3711 1 3764
spec 3681 5 3765
= 417 127
imp 3767 89
all 3768
imp 3769 89
= 284 285
imp 3771 89
all 3772
imp 3773 89
imp 3627 3679
imp 3774 3775
imp 900 3077
all 3777
spec 3778 17 1143
spec 3776 1 3779
mp 3770 3780 1143
mp 3581 3781 1143
mp 3652 3766 3782
mp 3640 3783 1143
subst 3627 1 5 3784 1143
mp 3612 1143 3785
intro 3786
gen 3787
mp 3583 3600 3788
intro 3789
dne 3790
intro 3791
intro 3792
intro 3793
gen 3794
gen 3795
gen 3796
gen 3797
gen 3798
gen 3799
gen 3800
mp 973 3566 3801
intro 3802
imp 677 636
imp 597 3804
all 3805
+ 285 17
+ 3807 1
= 3808 5
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 597 3816
imp 3817 89
imp 3818 89
all 3819
+ 387 112
+ 3821 1
= 3822 5
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 639 3827
imp 3828 89
imp 3829 89
imp 597 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
spec 649 113 1143
spec 3835 5 3836
imp 948 264
imp 449 3838
all 3839
all 3840
imp 3841 89
imp 571 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 915 868
imp 900 3851
all 3852
all 3853
imp 3854 89
all 3855
= 8 285
imp 3857 89
all 3858
imp 3859 89
imp 3860 636
imp 597 3861
all 3862
imp 948 868
imp 449 3864
all 3865
all 3866
imp 3867 89
all 3868
imp 3869 89
imp 1628 3870
imp 3863 3871
imp 597 3872
= 1723 5
imp 3874 89
all 3875
imp 3876 89
imp 3076 868
imp 805 3878
all 3879
all 3880
imp 3881 89
all 3882
imp 3883 89
imp 3877 3884
imp 639 3885
imp 597 3886
all 3887
+ 450 1
= 3889 5
imp 3890 89
all 3891
imp 3892 89
= 2752 813
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 811 3898
imp 3899 89
imp 3900 868
imp 805 3901
all 3902
all 3903
imp 3904 89
all 3905
imp 3906 89
imp 3893 3907
imp 639 3908
imp 597 3909
all 3910
all 3911
spec 881 127 1143
spec 3912 112 3913
spec 3888 17 3914
spec 3873 1 3915
mp 597 3916 1143
mp 3806 3917 1143
= 1557 3807
imp 3919 89
all 3920
imp 3921 89
= 1620 3821
imp 3923 89
all 3924
imp 3925 89
imp 3826 1628
imp 3926 3927
= 1723 17
imp 3929 89
all 3930
imp 3931 89
imp 108 3877
imp 3932 3933
all 3934
+ 127 5
spec 125 127 1143
spec 3935 3936 3937
spec 3928 1 3938
= 3936 3936
spec 3920 5 1143
refl 3936
law 3942
mp 3940 3941 3943
intro 3944
mp 3922 3939 3945
mp 3812 3946 1143
mp 1561 3918 3947
= 2039 1243
imp 3949 89
all 3950
imp 3951 89
+ 1248 285
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3076 264
imp 1222 3961
all 3962
all 3963
imp 3964 89
imp 3960 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
* 286 112
s 3974
= 284 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 127
= 5 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
= 127 2636
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 2634 3993
imp 3994 89
= 112 2636
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 2634 4000
imp 4001 89
imp 3995 4002
imp 449 4003
all 4004
all 4005
imp 4006 89
imp 3988 4007
imp 4008 89
imp 4009 89
all 4010
imp 3860 725
imp 597 4012
all 4013
= 8 387
imp 4015 89
all 4016
imp 4017 89
imp 4018 791
imp 597 4019
all 4020
* 388 127
s 4022
= 169 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 17
= 5 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
= 285 813
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 811 4041
imp 4042 89
imp 4043 827
imp 1222 4044
all 4045
all 4046
imp 4047 89
imp 4036 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 632 4053
imp 4021 4054
imp 787 4055
imp 632 681
imp 597 4057
all 4058
= 5 3633
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 3631 4064
imp 4065 89
= 387 908
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 906 4071
imp 4072 89
= 112 908
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 906 4078
imp 4079 89
imp 4073 4080
imp 805 4081
all 4082
all 4083
imp 4084 89
imp 4066 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 677 4090
imp 4059 4091
imp 673 4092
all 4093
spec 843 1 1143
spec 842 5 4095
spec 4094 112 4096
spec 4056 17 4097
mp 593 4098 1143
mp 4014 4099 1143
= 3822 17
imp 4101 89
all 4102
imp 4103 89
= 113 3821
imp 4105 89
all 4106
imp 4107 89
+ 393 127
= 128 4109
imp 4110 89
all 4111
imp 4112 89
+ 4109 1
= 4114 5
imp 4115 89
all 4116
imp 4117 89
imp 4118 853
imp 4113 4119
= 1557 17
imp 4121 89
all 4122
imp 4123 89
imp 108 1561
imp 4124 4125
all 4126
spec 125 17 1143
spec 4127 3807 4128
spec 4120 5 4129
+ 17 285
= 4131 3807
spec 4106 285 1143
spec 1453 285 1454
mp 4132 4133 4134
intro 4135
mp 4108 4130 4136
mp 4104 4137 1143
mp 117 4100 4138
+ 388 1
* 1183 5
s 4141
= 4140 4142
imp 4143 89
all 4144
imp 4145 89
* 1 4142
+ 4147 387
= 17 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4146 4153
imp 4154 89
= 169 939
imp 4156 89
all 4157
imp 4158 89
imp 3099 264
imp 4159 4160
all 4161
all 4162
imp 4163 89
imp 4155 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
spec 4170 1 1143
imp 948 4002
imp 449 4174
all 4175
all 4176
imp 4177 89
imp 3988 4178
imp 4179 89
spec 3968 17 1143
mp 3988 1143 1143
= 417 450
imp 4183 89
all 4184
imp 4185 89
= 285 2993
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 2991 4191
imp 4192 89
= 127 2993
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 2991 4198
imp 4199 89
imp 4193 4200
imp 4186 4201
= 285 908
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 906 4207
imp 4208 89
imp 4073 4209
imp 4159 4210
all 4211
spec 4212 5 1143
spec 4202 1 4213
mp 449 4214 1143
* 222 939
s 4216
= 7 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 5
= 1292 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 4193
imp 4186 4231
imp 3099 4073
imp 4159 4233
all 4234
spec 4235 5 1143
spec 4232 1 4236
mp 449 4237 1143
mp 948 4238 1143
mp 3995 4215 4239
intro 4240
intro 4241
gen 4242
gen 4243
mp 4177 4182 4244
intro 4245
mp 4180 4181 4246
intro 4247
mp 3970 4173 4248
intro 4249
intro 4250
mp 4006 1143 1143
intro 4252
intro 4253
mp 4008 1143 4254
intro 4255
dne 4256
mp 4006 4251 4257
intro 4258
intro 4182
intro 4260
mp 4008 1143 4261
intro 4262
dne 4263
mp 3988 4259 4264
intro 4265
mp 4009 4266 1143
mp 4172 1143 4267
intro 4268
gen 4269
mp 4011 4139 4270
intro 4271
dne 4272
mp 3973 1143 4273
intro 4274
gen 4275
mp 3856 3948 4276
intro 4277
dne 4278
intro 4279
mp 3812 1143 1143
intro 4281
intro 4282
mp 3814 1143 4283
intro 4284
dne 4285
mp 3812 4280 4286
intro 4287
mp 3806 1143 1143
intro 4289
intro 4290
mp 3814 1143 4291
intro 4292
dne 4293
mp 3806 4288 4294
intro 4295
mp 3815 1143 1143
intro 4297
intro 4298
mp 3817 1143 4299
intro 4300
dne 4301
mp 3815 4296 4302
intro 4303
mp 597 1143 1143
intro 4305
intro 4306
mp 3817 1143 4307
intro 4308
dne 4309
mp 597 4304 4310
intro 4311
mp 3818 4312 1143
mp 3850 1143 4313
intro 4314
gen 4315
mp 3820 3837 4316
intro 4317
dne 4318
gen 4319
gen 4320
gen 4321
gen 4322
mp 932 3803 4323
intro 4324
= 169 127
imp 4326 89
all 4327
imp 4328 89
imp 915 4002
imp 4329 4330
all 4331
all 4332
imp 4333 89
all 4334
imp 4335 89
imp 632 4336
all 4337
spec 4337 5 1143
spec 92 5 1143
mp 1911 4339 4340
intro 4341
= 169 283
imp 4343 89
all 4344
imp 4345 89
imp 4346 4330
all 4347
all 4348
imp 4349 89
all 4350
imp 4351 89
imp 732 4352
imp 4337 4353
all 4354
imp 512 869
all 4356
all 4357
imp 4358 89
all 4359
imp 4360 89
imp 1159 4361
ind 4337
= 0 257
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 246 4368
imp 4369 89
imp 2643 4370
imp 512 4371
all 4372
all 4373
spec 4359 0 1143
mp 4374 4375 2552
intro 4376
intro 4377
mp 4362 4363 4378
mp 632 1143 1143
= 169 286
imp 4381 89
all 4382
imp 4383 89
imp 948 827
imp 4384 4385
all 4386
all 4387
imp 4388 89
all 4389
imp 4390 89
imp 3000 89
all 4392
imp 915 89
all 4394
imp 4395 89
= 939 257
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 246 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
all 4406
spec 274 285 1143
spec 4407 127 4408
spec 4396 5 4409
imp 3076 4080
imp 392 4411
all 4412
all 4413
imp 4414 89
all 4415
imp 4416 89
* 283 285
s 4418
= 169 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 17
= 5 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4209 4080
imp 900 4433
all 4434
all 4435
imp 4436 89
imp 4432 4437
imp 4438 89
imp 4439 89
all 4440
= 216 285
imp 4442 89
all 4443
imp 4444 89
= 59 387
imp 4446 89
all 4447
imp 4448 89
imp 3860 4449
imp 597 4450
all 4451
* 286 387
s 4453
= 169 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 17
= 5 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
= 387 941
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 938 4472
imp 4473 89
= 112 941
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 938 4479
imp 4480 89
imp 4474 4481
imp 449 4482
all 4483
all 4484
imp 4485 89
imp 4467 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 3860 4491
imp 4452 4492
imp 4445 4493
= 216 387
imp 4495 89
all 4496
imp 4497 89
= 59 393
imp 4499 89
all 4500
imp 4501 89
imp 632 4502
imp 597 4503
all 4504
= 5 3605
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 3604 4510
imp 4511 89
= 393 3069
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 3067 4517
imp 4518 89
= 112 3069
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 3067 4524
imp 4525 89
imp 4519 4526
imp 805 4527
all 4528
all 4529
imp 4530 89
imp 4512 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4018 4536
imp 4505 4537
imp 4498 4538
all 4539
= 450 813
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 811 4545
imp 4546 89
imp 4547 827
imp 805 4548
all 4549
all 4550
imp 4551 89
imp 801 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 632 4557
imp 794 4558
imp 787 4559
all 4560
all 4561
spec 843 5 1143
spec 4562 112 4563
spec 4540 17 4564
spec 4494 1 4565
mp 673 4566 1143
= 8 393
imp 4568 89
all 4569
imp 4570 89
imp 4571 4449
imp 597 4572
spec 4573 1 1143
mp 597 4574 1143
= 128 387
imp 4576 89
all 4577
imp 4578 89
= 25 285
imp 4580 89
all 4581
imp 4582 89
imp 1561 108
imp 4583 4584
spec 125 1 1143
spec 124 112 4586
spec 4585 285 4587
mp 677 4588 1143
mp 4579 4589 1143
mp 4018 4575 4590
intro 4591
intro 4592
gen 4593
mp 684 4567 4594
= 1723 127
imp 4596 89
all 4597
imp 4598 89
imp 3893 108
imp 3218 4600
spec 124 387 4586
spec 4601 112 4602
* 283 393
s 4604
= 7 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 5
= 450 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
= 8 450
imp 4619 89
all 4620
imp 4621 89
imp 4618 4622
= 8 939
imp 4624 89
all 4625
imp 4626 89
imp 948 4627
all 4628
= 8 1292
imp 4630 89
all 4631
imp 4632 89
imp 3593 4633
all 4634
all 4635
spec 848 387 1143
spec 4636 285 4637
spec 4629 17 4638
spec 4623 1 4639
mp 3000 4640 1143
mp 4571 4603 4641
mp 4599 4642 1143
mp 677 4595 4643
imp 3099 4481
imp 1187 4645
all 4646
all 4647
imp 4648 89
all 4649
imp 4650 89
spec 4649 1 1143
= 5 285
imp 4653 89
= 417 393
imp 4655 89
all 4656
imp 4657 89
= 387 3731
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 3730 4663
imp 4664 89
= 127 3731
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 3730 4670
imp 4671 89
imp 4665 4672
imp 4658 4673
= 285 3069
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 3067 4679
imp 4680 89
imp 4519 4681
imp 1222 4682
all 4683
spec 4684 5 1143
spec 4674 1 4685
mp 900 4686 1143
* 222 1292
s 4688
= 7 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 5
= 2752 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 4665
imp 4658 4703
imp 3123 4519
imp 1222 4705
all 4706
spec 4707 5 1143
spec 4704 1 4708
mp 900 4709 1143
mp 3076 4710 1143
mp 4209 4687 4711
intro 4712
= 25 387
imp 4714 89
all 4715
imp 4716 89
spec 3222 285 3223
spec 3229 285 3230
mp 392 4719 1143
mp 4717 4718 4720
mp 4654 4721 1143
mp 900 4713 4722
mp 4080 1143 4723
intro 4724
* 6 450
s 4726
= 169 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 17
= 127 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
subst 1985 5 285 1143 1987
* 388 939
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 1292 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
* 1183 450
s 4757
= 7 4758
imp 4759 89
all 4760
imp 4761 89
* 1 4758
+ 4763 5
= 127 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4762 4769
imp 4770 89
= 284 4743
imp 4772 89
all 4773
imp 4774 89
+ 4748 127
= 1292 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
* 1183 1292
s 4784
= 2039 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 285
= 2752 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
= 7 4785
imp 4799 89
all 4800
imp 4801 89
+ 4790 5
= 2752 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 1659
imp 4798 4811
* 2592 2752
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 3056 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 7 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 5
= 3056 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 104
imp 4827 4840
all 4841
* 222 3056
s 4843
= 169 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 17
= 3154 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
= 7 4844
imp 4858 89
all 4859
imp 4860 89
+ 4849 5
= 3154 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 104
imp 4857 4870
all 4871
all 4872
= 3175 343
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 341 4878
imp 4879 89
= 3175 355
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 354 4885
imp 4886 89
imp 4887 104
imp 4880 4888
all 4889
all 4890
all 4891
spec 368 939 1143
spec 4892 450 4893
spec 4873 285 4894
spec 4842 112 4895
spec 4812 1 4896
mp 4783 4897 1143
mp 4756 4898 1143
subst 4771 112 1 4899 1143
intro 4900
* 6 1292
s 4902
= 169 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 17
= 2752 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
= 1 387
refl 285
law 4918
subst 4917 285 5 4741 4919
subst 4916 5 285 4920 1143
mp 4756 4901 4921
subst 4740 285 5 4741 4922
mp 4080 1143 4923
intro 4924
mp 4654 4725 4925
intro 4926
dne 4927
intro 4928
intro 4929
gen 4930
gen 4931
mp 4414 4652 4932
intro 4933
intro 4934
mp 4436 1143 1143
intro 4936
intro 4937
mp 4438 1143 4938
intro 4939
dne 4940
mp 4436 4935 4941
intro 4942
mp 4432 1143 1143
intro 4944
intro 4945
mp 4438 1143 4946
intro 4947
dne 4948
mp 4432 4943 4949
intro 4950
mp 4439 4951 1143
mp 4651 1143 4952
intro 4953
gen 4954
mp 4441 4644 4955
intro 4956
dne 4957
mp 4417 1143 4958
intro 4959
gen 4960
mp 4393 4410 4961
intro 4962
dne 4963
mp 4391 1143 4964
intro 4965
gen 4966
mp 4335 4380 4967
intro 4968
dne 4969
intro 4970
= 25 168
imp 4972 89
all 4973
imp 4974 89
imp 186 108
imp 4975 4976
spec 124 193 4586
spec 4977 17 4978
spec 102 1 1143
mp 102 4979 4980
mp 732 4981 1143
mp 632 4971 4982
intro 4983
intro 4984
gen 4985
mp 4355 4379 4986
mp 4338 4342 4987
intro 4988
intro 4989
intro 4990
gen 4991
gen 4992
gen 4993
gen 4994
mp 882 4325 4995
intro 4996
mp 261 1143 1143
intro 4998
intro 4999
mp 263 1143 5000
intro 5001
dne 5002
+ 5 256
= 5004 127
spec 4581 256 1143
* 5 337
+ 17 5007
= 5008 1
= 1 285
refl 127
law 5011
subst 5010 127 257 1143 5012
spec 2266 256 2267
subst 5009 257 127 5013 5014
mp 5005 5006 5015
intro 5016
mp 4583 1143 5017
intro 5018
gen 5019
mp 260 5003 5020
intro 5021
dne 5022
intro 5023
gen 5024
gen 5025
gen 5026
gen 5027
mp 849 4997 5028
intro 5029
= 7 127
imp 5031 89
all 5032
imp 5033 89
* 6 285
s 5035
* 5036 1
* 4419 17
s 5038
= 5037 5039
imp 5040 89
all 5041
imp 5042 89
imp 5034 5043
all 5044
imp 5045 89
all 5046
imp 204 681
imp 597 5048
all 5049
* 6 387
s 5051
* 5052 1
* 2987 17
s 5054
= 5053 5055
imp 5056 89
all 5057
imp 5058 89
imp 732 5059
all 5060
imp 5061 89
all 5062
imp 5063 89
imp 5050 5064
imp 673 5065
spec 749 17 1143
spec 5066 5 5067
mp 787 5068 1143
mp 794 5069 1143
= 417 4419
imp 5071 89
all 5072
imp 5073 89
+ 4424 112
= 5 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 915 4080
imp 900 5083
all 5084
all 5085
imp 5086 89
imp 5082 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
* 337 5
s 5093
* 336 285
+ 5095 17
* 5094 5096
+ 285 5097
= 5098 343
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 341 5103
imp 5104 89
* 4454 112
s 5106
* 4453 393
+ 5108 127
* 5107 5109
+ 393 5110
= 5111 813
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 811 5116
imp 5117 89
imp 820 5118
imp 805 5119
all 5120
all 5121
imp 5122 89
imp 5105 5123
imp 5124 89
s 247
* 241 127
+ 5127 5
* 5126 5128
+ 127 5129
spec 5090 5130 1143
= 25 336
imp 5132 89
all 5133
imp 5134 89
imp 121 3228
spec 175 5 1143
spec 5136 241 5137
= 128 336
imp 5139 89
all 5140
imp 5141 89
= 25 127
imp 5143 89
all 5144
imp 5145 89
= 113 285
imp 5147 89
all 5148
imp 5149 89
imp 1561 121
imp 5150 5151
= 128 17
imp 5153 89
all 5154
imp 5155 89
imp 108 853
imp 5156 5157
all 5158
spec 125 5 1143
spec 5159 112 5160
spec 5152 241 5161
mp 5146 5162 1143
+ 2869 1
= 5164 336
imp 5165 89
all 5166
imp 5167 89
= 128 2869
imp 5169 89
all 5170
imp 5171 89
* 51 285
= 1557 5173
imp 5174 89
all 5175
imp 5176 89
+ 5173 1
= 5178 5
imp 5179 89
all 5180
imp 5181 89
imp 5182 1561
imp 5177 5183
spec 1631 2846 1632
spec 5184 241 5185
= 112 2846
spec 1660 2846 1661
= 1 2869
spec 56 112 1143
refl 2846
law 5191
subst 5189 2846 112 5190 5192
mp 5187 5188 5193
mp 5172 5186 5194
= 216 222
imp 5196 89
all 5197
imp 5198 89
= 216 283
imp 5200 89
all 5201
imp 5202 89
= 5178 291
imp 5204 89
all 5205
imp 5206 89
imp 1561 5207
imp 5203 5208
= 216 286
imp 5210 89
all 5211
imp 5212 89
+ 2884 1
= 5214 470
imp 5215 89
all 5216
imp 5217 89
imp 108 5218
imp 5213 5219
all 5220
= 5214 148
imp 5222 89
all 5223
imp 5224 89
imp 108 5225
imp 787 5226
all 5227
all 5228
spec 157 51 1143
spec 5229 168 5230
spec 5221 112 5231
spec 5209 112 5232
spec 220 17 1143
mp 5199 5233 5234
mp 1698 5235 1742
mp 5168 5195 5236
mp 5142 5163 5237
mp 5135 5138 5238
mp 341 1143 5239
* 1 5128
+ 5241 127
* 5242 242
+ 5243 5
= 5130 5244
spec 5100 5242 1143
s 764
* 5247 5096
+ 285 5248
* 1 5096
+ 5250 285
* 5251 337
+ 5252 17
= 5249 5253
* 4419 1
s 5255
* 4418 387
+ 5257 5
* 5256 5258
+ 387 5259
* 1 5258
+ 5261 387
* 5262 4419
+ 5263 5
= 5260 5264
all 5265
* 4454 1
s 5267
* 4453 17
+ 5269 5
* 5268 5270
+ 17 5271
* 1 5270
+ 5273 17
* 5274 4454
+ 5275 5
= 5272 5276
all 5277
all 5278
spec 762 241 1143
spec 5279 127 5280
spec 5266 5 5281
spec 5254 1 5282
mp 5245 5246 5283
intro 5284
mp 5102 5240 5285
intro 5286
mp 5105 1143 5287
* 807 1
= 5289 5110
imp 5290 89
all 5291
imp 5292 89
* 3568 1
= 5294 5
imp 5295 89
all 5296
imp 5297 89
+ 450 5
= 5299 3605
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 3604 5304
imp 5305 89
imp 5298 5306
imp 3612 5307
+ 5257 112
* 5039 5309
= 169 3614
imp 5311 89
all 5312
imp 5313 89
+ 3619 17
= 939 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
* 3614 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
+ 939 5
= 5328 5315
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5314 5333
imp 5334 89
imp 5327 5335
imp 5322 5336
all 5337
= 169 4217
imp 5339 89
all 5340
imp 5341 89
+ 4222 17
= 1292 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
* 4217 1
= 5351 5
imp 5352 89
all 5353
imp 5354 89
+ 1292 5
= 5356 5343
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5342 5361
imp 5362 89
imp 5355 5363
imp 5350 5364
all 5365
all 5366
= 2752 343
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 341 5372
imp 5373 89
+ 2752 5
= 5375 343
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 341 5380
imp 5381 89
imp 768 5382
imp 5374 5383
all 5384
all 5385
all 5386
spec 782 387 1143
spec 5387 285 5388
spec 5367 5 5389
spec 5338 1 5390
spec 5308 5310 5391
mp 820 5392 1143
= 5289 5107
imp 5394 89
all 5395
imp 5396 89
* 388 393
s 5398
* 5399 127
s 5400
= 5294 5401
imp 5402 89
all 5403
imp 5404 89
* 5401 5
= 5294 5406
imp 5407 89
all 5408
imp 5409 89
imp 5405 5410
= 5323 17
imp 5412 89
all 5413
imp 5414 89
= 5323 69
imp 5416 89
all 5417
imp 5418 89
imp 5415 5419
all 5420
spec 617 5036 1143
spec 5421 5039 5422
spec 5411 5309 5423
= 7 387
imp 5425 89
all 5426
imp 5427 89
* 6 393
s 5429
* 5430 1
= 5431 5401
imp 5432 89
all 5433
imp 5434 89
imp 5428 5435
spec 5436 5 1143
mp 805 5437 1143
mp 5397 5424 5438
mp 5293 5393 5439
intro 5440
intro 5441
gen 5442
gen 5443
mp 5122 5288 5444
intro 5445
mp 5125 5131 5446
intro 5447
mp 5092 1143 5448
intro 5449
gen 5450
mp 5047 5070 5451
intro 5452
dne 5453
intro 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 844 5030 5461
intro 5462
mp 341 1143 1143
intro 5464
intro 5465
mp 349 1143 5466
intro 5467
dne 5468
mp 341 1143 5469
mp 347 1143 1143
intro 5471
intro 5472
mp 349 1143 5473
intro 5474
dne 5475
+ 387 17
= 5477 5075
imp 5478 89
all 5479
imp 5480 89
= 5255 17
imp 5482 89
all 5483
+ 393 112
+ 4459 127
= 5485 5486
imp 5487 89
all 5488
imp 5489 89
* 8 4419
+ 5491 112
= 5477 5492
spec 5488 8 1143
* 18 4454
+ 5495 127
= 1452 5496
* 5 4419
+ 5498 112
= 1 393
refl 387
law 5501
subst 5500 387 5499 1143 5502
* 17 4454
+ 5504 127
+ 5505 1
= 5506 5496
* 4454 5
= 1 5508
refl 5255
law 5510
subst 5509 5255 17 1143 5511
subst 2216 17 5255 5512 2218
+ 5505 5508
= 5514 1
* 127 285
* 1 5516
* 5 5516
+ 1020 112
+ 5518 5519
+ 5 5520
+ 1323 5521
+ 5517 5522
+ 1 5523
= 1 5496
= 5496 1
+ 5518 1020
+ 5 5527
+ 1323 5528
+ 5517 5529
+ 1 5530
+ 5531 112
* 285 387
* 5 5533
* 17 5533
* 17 387
+ 5535 5536
+ 17 5537
+ 513 5538
+ 5534 5539
+ 5 5540
+ 5541 127
= 5542 1
+ 5530 112
+ 1 5544
+ 5540 127
+ 5 5546
= 5547 8
= 5546 1
+ 5529 112
+ 5517 5550
+ 5539 127
+ 5534 5552
+ 5534 1
= 5553 5554
= 5552 1
+ 5528 112
+ 1323 5557
+ 5538 127
+ 513 5559
+ 513 1
= 5560 5561
= 5559 1
+ 5527 112
+ 5 5564
+ 5537 127
+ 17 5566
= 5567 25
+ 5537 1
+ 5536 1
+ 5535 5570
= 5569 5571
* 387 393
* 112 5573
+ 5574 5
+ 5575 1
+ 5574 8
= 5576 5577
all 5578
spec 23 5518 1143
spec 5579 1020 5580
spec 5572 112 5581
refl 5565
law 5583
subst 5568 5564 5520 5582 5584
+ 5538 1
+ 17 5569
= 5586 5587
+ 112 8
= 159 5589
all 5590
spec 23 5 1143
spec 5591 5527 5592
spec 5588 112 5593
subst 5563 5565 5521 5585 5594
refl 5558
law 5596
subst 5562 5557 5521 5595 5597
+ 5539 1
+ 513 5586
= 5599 5600
* 17 393
+ 5602 5
+ 5603 1
+ 5602 8
= 5604 5605
all 5606
spec 23 1323 1143
spec 5607 5528 5608
spec 5601 112 5609
subst 5556 5558 5522 5598 5610
refl 5551
law 5612
subst 5555 5550 5522 5611 5613
+ 5540 1
+ 5534 5599
= 5615 5616
* 17 5573
+ 5618 5
+ 5619 1
+ 5618 8
= 5620 5621
all 5622
spec 23 5517 1143
spec 5623 5529 5624
spec 5617 112 5625
subst 5549 5551 5523 5614 5626
refl 5545
law 5628
subst 5548 5544 5523 5627 5629
+ 5541 1
+ 5 5615
= 5631 5632
spec 23 1 1143
spec 22 5530 5634
spec 5633 112 5635
subst 5543 5545 5524 5630 5636
= 5496 1398
= 5495 1
+ 5516 285
+ 51 5640
* 13 5641
+ 5 17
+ 5533 387
+ 51 5644
* 5643 5645
= 5646 1
+ 5517 1323
+ 1 5648
+ 5649 5528
+ 5534 513
+ 5 5651
+ 5652 5538
= 5653 1
+ 5648 5528
+ 1 5655
+ 5651 5538
+ 5 5657
= 5658 8
+ 5651 1
+ 5534 5561
= 5660 5661
spec 5623 1323 5624
spec 5662 5528 5663
refl 5656
law 5665
subst 5659 5655 5530 5664 5666
+ 5652 1
+ 5 5660
= 5668 5669
spec 22 5648 5634
spec 5670 5528 5671
subst 5654 5656 5531 5667 5672
* 1 5641
* 5 5641
+ 5674 5675
* 5 5645
* 17 5645
+ 5677 5678
= 5679 1
+ 5649 5675
+ 5652 5678
= 5682 5668
= 5678 1
* 5 5640
+ 1831 5685
* 17 5644
+ 2025 5687
= 5688 1
+ 5 5685
+ 17 5687
= 5691 25
+ 5533 1
* 17 5693
+ 5535 70
= 5694 5695
* 112 8
+ 148 606
= 5697 5698
all 5699
spec 74 5 1143
spec 5700 5516 5701
spec 5696 285 5702
refl 5690
law 5704
subst 5692 5685 5527 5703 5705
+ 1 5687
= 5688 5707
spec 53 5 1143
refl 5686
law 5710
subst 5708 1831 5 5709 5711
subst 5689 5690 5528 5706 5712
* 17 216
+ 2025 70
= 5714 5715
spec 5700 51 5701
spec 5716 5640 5717
subst 5684 5686 5528 5713 5718
refl 5681
law 5720
subst 5683 5675 5528 5719 5721
+ 1 5678
= 5679 5723
= 5677 1
* 1 5640
+ 52 5726
* 5 5644
+ 1831 5728
= 5729 1
+ 1 5726
+ 5 5728
= 5732 8
* 5 5693
+ 5534 59
= 5734 5735
spec 73 5516 1850
spec 5736 285 5737
refl 5731
law 5739
subst 5733 5726 5648 5738 5740
+ 1 5728
= 5729 5742
refl 5727
law 5744
subst 5743 52 1 1837 5745
subst 5730 5731 5649 5741 5746
spec 1849 5640 1851
subst 5725 5727 5649 5747 5748
refl 5676
law 5750
subst 5724 5674 5649 5749 5751
subst 5680 5681 5650 5722 5752
* 5643 1
+ 59 70
= 5754 5755
spec 80 1 1143
spec 79 5 5757
spec 5756 5641 5758
subst 5647 5676 5650 5753 5759
subst 5647 5650 5531 5673 5760
* 13 4419
* 5643 4454
= 5763 5754
= 4454 1
+ 5640 51
+ 5644 51
= 5767 1
+ 51 285
+ 5516 5769
+ 5533 216
+ 51 5693
= 5771 5772
+ 5573 8
+ 5573 1
+ 5 5775
= 5774 5776
all 5777
spec 34 5516 1143
spec 5778 51 5779
spec 5773 285 5780
+ 285 51
+ 5516 5782
+ 387 51
+ 5533 5784
= 5785 5693
+ 1 387
= 1620 5787
spec 15 285 1143
spec 5788 51 5789
refl 5783
law 5791
subst 5786 5782 5769 5790 5792
+ 5644 1
+ 5533 1620
= 5794 5795
+ 5573 5
+ 5797 1
= 5798 5774
all 5799
spec 23 5516 1143
spec 5800 285 5801
spec 5796 51 5802
subst 5768 5783 5770 5793 5803
subst 5768 5770 5641 5781 5804
s 5640
= 1 5767
+ 5640 0
s 5808
+ 5644 0
s 5810
= 5811 193
add0 5640
law 5813
refl 5809
law 5815
subst 5812 5808 5640 5814 5816
addS 5640 0
law 5818
subst 5768 5809 5806 5817 5819
refl 5766
law 5821
subst 5807 5766 5806 5820 5822
= 4454 193
= 4453 1
+ 51 127
* 5826 285
* 5769 387
= 5828 1
+ 285 5516
spec 5788 5516 5789
+ 5173 5516
* 51 387
+ 5833 5533
+ 1 5533
= 5834 5835
spec 56 285 1143
refl 5832
law 5838
subst 5836 5173 285 5837 5839
* 5769 1
+ 55 1440
= 5841 5842
* 2260 1
+ 55 59
= 5844 5845
all 5846
spec 80 51 1143
spec 5847 127 5848
spec 5843 285 5849
subst 5829 5832 5830 5840 5850
subst 5829 5830 5640 5831 5851
* 1 387
= 4453 5853
= 286 1
+ 127 51
+ 1 285
= 1557 5857
spec 15 127 1143
spec 5858 51 5859
= 1 5782
= 5782 1
+ 127 0
s 5863
+ 285 0
s 5865
= 5866 193
add0 127
law 5868
refl 5864
law 5870
subst 5867 5863 127 5869 5871
addS 127 0
law 5873
subst 5862 5864 283 5872 5874
refl 5856
law 5876
subst 5861 5856 283 5875 5877
subst 5855 5856 5826 5860 5878
refl 4418
law 5880
subst 5854 283 5826 5879 5881
subst 5825 5827 5640 5852 5882
refl 4419
law 5884
subst 5824 4418 5640 5883 5885
subst 5765 5806 5766 5823 5886
subst 5765 5766 5641 5805 5887
refl 5762
law 5889
subst 5764 4419 5641 5888 5890
= 5495 4459
spec 2266 1 2267
refl 5491
law 5894
subst 5892 8 13 5893 5895
subst 5639 5762 5642 5891 5896
subst 5639 5642 5531 5761 5897
refl 5492
law 5899
subst 5638 5491 5531 5898 5900
subst 5526 5532 5524 5637 5901
subst 5525 5492 5524 5902 5900
+ 5521 5649
+ 5536 127
+ 5535 5905
+ 17 5906
+ 5907 5652
= 5908 1
+ 1323 5520
+ 5517 5910
+ 1 5911
+ 5 5912
+ 513 5906
+ 5534 5914
+ 5 5915
+ 17 5916
= 5917 1
+ 5 5911
+ 1 5919
+ 17 5915
+ 5 5921
= 5922 8
= 5921 1
+ 5 5910
+ 5517 5925
+ 17 5914
+ 5534 5927
= 5928 5554
+ 17 5561
+ 513 25
= 5930 5931
+ 5 113
= 5589 5933
all 5934
spec 34 5 1143
spec 5935 1323 5936
spec 5932 5520 5937
refl 5926
law 5939
subst 5929 5925 5522 5938 5940
+ 17 5554
+ 5534 25
= 5942 5943
spec 5935 5517 5936
spec 5944 5910 5945
subst 5924 5926 5523 5941 5946
refl 5920
law 5948
subst 5923 5919 5523 5947 5949
spec 5935 1 5936
spec 32 5911 5951
subst 5918 5920 5524 5950 5952
+ 5520 5649
+ 5 5954
+ 5906 5652
+ 17 5956
= 5957 25
= 5956 1
+ 1323 5519
+ 5517 5960
+ 1 5961
+ 5518 5962
+ 513 5905
+ 5534 5964
+ 5 5965
+ 5535 5966
= 5967 1
+ 5518 5961
+ 1 5969
+ 5535 5965
+ 5 5971
= 5972 8
= 5971 1
+ 5518 5960
+ 5517 5975
+ 5535 5964
+ 5534 5977
= 5978 5554
+ 5535 5561
+ 5535 1
+ 513 5981
= 5980 5982
+ 5574 1
+ 5 5984
= 5577 5985
all 5986
spec 34 5518 1143
spec 5987 1323 5988
spec 5983 5519 5989
refl 5976
law 5991
subst 5979 5975 5910 5990 5992
+ 5535 5554
+ 5534 5981
= 5994 5995
spec 5987 5517 5988
spec 5996 5960 5997
subst 5974 5976 5911 5993 5998
refl 5970
law 6000
subst 5973 5969 5911 5999 6001
+ 5535 8
+ 5 5981
= 6003 6004
spec 5987 1 5988
spec 6005 5961 6006
subst 5968 5970 5912 6002 6007
+ 5519 5649
+ 5518 6009
+ 5905 5652
+ 5535 6011
= 6012 5981
= 6011 1
+ 1323 112
+ 5517 6015
+ 1 6016
+ 1020 6017
+ 513 127
+ 5534 6019
+ 5 6020
+ 5536 6021
= 6022 1
+ 1020 6016
+ 1 6024
+ 5536 6020
+ 5 6026
= 6027 8
= 6026 1
+ 1020 6015
+ 5517 6030
+ 5536 6019
+ 5534 6032
= 6033 5554
+ 5536 5561
+ 513 5570
= 6035 6036
* 112 393
+ 6038 8
+ 6038 1
+ 5 6040
= 6039 6041
all 6042
spec 34 1020 1143
spec 6043 1323 6044
spec 6037 112 6045
refl 6031
law 6047
subst 6034 6030 5960 6046 6048
+ 5536 5554
+ 5534 5570
= 6050 6051
spec 6043 5517 6044
spec 6052 6015 6053
subst 6029 6031 5961 6049 6054
refl 6025
law 6056
subst 6028 6024 5961 6055 6057
+ 5536 8
+ 5 5570
= 6059 6060
spec 6043 1 6044
spec 6061 6016 6062
subst 6023 6025 5962 6058 6063
+ 112 5649
+ 1020 6065
+ 127 5652
+ 5536 6067
= 6068 5570
= 6067 1
+ 112 5648
+ 1 6071
+ 127 5651
+ 5 6073
= 6074 8
= 6073 1
+ 112 1323
+ 5517 6077
+ 127 513
+ 5534 6079
= 6080 5554
spec 1414 1323 1415
refl 6078
law 6083
subst 6081 6077 6015 6082 6084
+ 127 5554
+ 5534 128
= 6086 6087
+ 285 8
+ 5 1557
= 6089 6090
all 6091
spec 34 112 1143
spec 6092 5517 6093
spec 6088 1323 6094
subst 6076 6078 6016 6085 6095
refl 6072
law 6097
subst 6075 6071 6016 6096 6098
+ 127 8
+ 5 128
= 6100 6101
spec 6092 1 6093
spec 6102 5648 6103
subst 6070 6072 6017 6099 6104
refl 6066
law 6106
subst 6069 6065 6017 6105 6107
+ 5905 1
+ 5536 128
= 6109 6110
+ 6038 5
+ 6112 1
= 6113 6039
all 6114
spec 23 1020 1143
spec 6115 112 6116
spec 6111 5649 6117
subst 6014 6066 6018 6108 6118
subst 6014 6018 5962 6064 6119
refl 6010
law 6121
subst 6013 6009 5962 6120 6122
+ 5906 1
+ 5535 6109
= 6124 6125
spec 5579 5519 5580
spec 6126 5649 6127
subst 5959 6010 5963 6123 6128
subst 5959 5963 5912 6008 6129
refl 5955
law 6131
subst 5958 5954 5912 6130 6132
+ 5907 1
+ 17 6124
= 6134 6135
spec 5591 5520 5592
spec 6136 5649 6137
subst 5909 5955 5913 6133 6138
subst 5909 5913 5524 5953 6139
+ 5521 5255
+ 5907 5508
= 6142 6134
= 5508 1
* 5641 1
* 5645 5
= 6146 1
* 5640 1
+ 55 6148
* 5644 5
+ 372 6150
= 6151 1
+ 1 6148
+ 5 6150
= 6154 8
= 6150 1
* 5516 1
+ 6157 1440
* 5533 5
+ 6159 1715
= 6160 1
+ 5517 1440
+ 5534 1715
= 6163 5554
* 387 1
= 6165 5853
spec 66 285 1143
spec 6166 1 6167
refl 6162
law 6169
subst 6164 1440 1323 6168 6170
+ 1 1715
= 6160 6172
= 6159 1
* 127 1323
* 285 513
= 6176 1
* 1269 285
* 1020 1
* 5 1440
= 6179 6180
spec 86 1 1143
spec 85 127 6182
spec 6181 285 6183
* 1400 285
* 1439 387
= 6186 5853
= 1440 1323
spec 66 127 1143
spec 6188 1 6189
refl 6185
law 6191
subst 6187 1400 1269 6190 6192
= 1 6186
* 1439 1
* 285 59
= 6195 6196
* 1715 1
* 387 59
= 6198 6199
all 6200
spec 86 127 1143
spec 6201 1 6202
spec 6197 285 6203
subst 6194 6185 6175 6204 6192
subst 6177 6185 6178 6193 6205
subst 6177 6178 5517 6184 6206
* 127 1440
* 285 1715
= 6209 1440
refl 6208
law 6211
subst 6210 1440 1323 6168 6212
* 5533 1
* 285 6165
= 6214 6215
spec 6201 285 6202
spec 6216 1 6217
subst 6174 6208 6175 6213 6218
subst 6174 6175 5517 6207 6219
refl 6158
law 6221
subst 6173 6157 5517 6220 6222
subst 6161 6162 5648 6171 6223
* 5644 1
+ 6214 6165
= 6225 6226
* 5797 1
* 5573 1
+ 6229 59
= 6228 6230
all 6231
spec 80 5516 1143
spec 6232 285 6233
spec 6227 1 6234
subst 6156 6158 5648 6224 6235
refl 6153
law 6237
subst 6155 6148 5648 6236 6238
+ 1 6150
= 6151 6240
refl 6149
law 6242
subst 6241 55 1 2321 6243
subst 6152 6153 5649 6239 6244
* 5645 1
+ 55 6225
= 6246 6247
spec 5847 5640 5848
spec 6248 1 6249
subst 6147 6149 5649 6245 6250
= 5508 64
subst 6252 4419 5641 5888 5511
subst 6144 6145 5649 6251 6253
refl 6141
law 6255
subst 6143 5255 5649 6254 6256
+ 1 5508
= 5514 6258
= 5505 1
= 5505 1398
= 5504 1
= 5504 70
refl 5498
law 6264
subst 6263 4419 5641 5888 6265
subst 6262 5675 5528 5719 6266
refl 5499
law 6268
subst 6261 5498 5528 6267 6269
subst 6260 5557 5521 5595 6270
+ 5499 5255
refl 6272
law 6273
subst 6259 5499 5521 6271 6274
subst 5515 6141 5904 6257 6275
subst 5515 5904 5524 6140 6276
subst 5515 5524 5492 5903 6277
subst 5507 5255 17 5513 6278
subst 5497 5499 387 5503 6279
mp 5493 5494 6280
intro 6281
mp 5490 1143 6282
intro 6283
gen 6284
mp 5484 1143 6285
intro 6286
dne 6287
mp 5481 1143 6288
intro 6289
gen 6290
mp 346 5476 6291
intro 6292
dne 6293
mp 773 5470 6294
intro 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
gen 6302
mp 783 5463 6303
intro 6304
+ 1343 17
* 883 6306
+ 112 6307
= 6308 1
* 1 2431
* 1 1395
* 112 112
* 17 6312
* 1 6313
+ 17 1395
+ 5 6315
+ 6314 6316
+ 6311 6317
+ 6310 6318
+ 64 6319
* 5 6306
+ 6321 112
* 6322 283
+ 6323 17
= 1 6324
= 6324 1
+ 6314 6315
+ 6311 6327
+ 6310 6328
+ 64 6329
+ 6330 5
* 5 17
* 5 2690
* 5 2322
* 127 127
* 112 6335
* 5 6336
+ 112 2322
+ 6337 6338
+ 6334 6339
+ 6333 6340
+ 6332 6341
+ 6342 17
= 6343 1
+ 6329 5
+ 64 6345
+ 6341 17
+ 6332 6347
+ 6332 1
= 6348 6349
= 6347 1
+ 6328 5
+ 6310 6352
+ 6340 17
+ 6333 6354
+ 6333 1
= 6355 6356
= 6354 1
+ 6327 5
+ 6311 6359
+ 6339 17
+ 6334 6361
+ 6334 1
= 6362 6363
= 6361 1
+ 6315 5
+ 6314 6366
+ 6338 17
+ 6337 6368
+ 6337 1
= 6369 6370
= 6368 1
+ 5 1395
+ 17 6373
+ 112 25
+ 17 113
= 6375 6376
all 6102
spec 34 17 1143
spec 6378 5 6379
spec 6377 1395 6380
+ 1395 5
+ 17 6382
+ 2322 17
+ 112 6384
= 6385 113
+ 2322 1
+ 1 2322
= 6387 6388
spec 15 1395 1143
spec 6389 5 6390
refl 6383
law 6392
subst 6386 6382 6373 6391 6393
+ 6338 1
+ 112 6387
= 6395 6396
+ 3936 1
= 6398 6100
all 6399
spec 23 17 1143
spec 6400 1395 6401
spec 6397 5 6402
subst 6372 6383 6374 6394 6403
subst 6372 6374 6316 6381 6404
refl 6367
law 6406
subst 6371 6366 6316 6405 6407
+ 6339 1
+ 6337 6395
= 6409 6410
* 285 285
* 127 6412
* 17 6413
+ 6414 5
+ 6415 1
+ 6414 8
= 6416 6417
all 6418
spec 23 6314 1143
spec 6419 6315 6420
spec 6411 5 6421
subst 6365 6367 6317 6408 6422
refl 6360
law 6424
subst 6364 6359 6317 6423 6425
+ 6340 1
+ 6334 6409
= 6427 6428
* 17 5516
+ 6430 5
+ 6431 1
+ 6430 8
= 6432 6433
all 6434
spec 23 6311 1143
spec 6435 6327 6436
spec 6429 5 6437
subst 6358 6360 6318 6426 6438
refl 6353
law 6440
subst 6357 6352 6318 6439 6441
+ 6341 1
+ 6333 6427
= 6443 6444
* 17 989
+ 6446 5
+ 6447 1
+ 6446 8
= 6448 6449
all 6450
spec 23 6310 1143
spec 6451 6328 6452
spec 6445 5 6453
subst 6351 6353 6319 6442 6454
refl 6346
law 6456
subst 6350 6345 6319 6455 6457
+ 6342 1
+ 6332 6443
= 6459 6460
+ 6382 1
+ 1395 8
= 6462 6463
all 6464
spec 23 64 1143
spec 6465 6329 6466
spec 6461 5 6467
subst 6344 6346 6320 6458 6468
= 6324 42
= 6323 1
+ 6311 17
+ 64 6472
* 6473 1410
+ 6334 112
+ 6332 6475
* 6476 5826
= 6477 1
+ 64 6310
+ 6479 6328
+ 6332 6333
+ 6481 1
+ 6332 6356
= 6482 6483
spec 6465 6310 6466
spec 6484 6328 6485
* 64 1410
* 6472 1410
+ 6487 6488
* 6332 5826
* 6475 5826
+ 6490 6491
= 6492 1
+ 6479 6488
+ 6481 6491
= 6495 6482
= 6491 1
+ 6311 6314
+ 6498 6315
+ 6334 6337
+ 6500 1
+ 6334 6370
= 6501 6502
spec 6435 6314 6436
spec 6503 6315 6504
* 6311 1410
* 17 1410
+ 6506 6507
* 6334 5826
* 112 5826
+ 6509 6510
= 6511 1
+ 6498 6507
+ 6500 6510
= 6514 6501
= 6510 1
+ 2025 1395
+ 1417 2322
= 6518 6388
refl 6517
law 6520
subst 6519 2025 17 2199 6521
* 112 216
+ 1417 606
= 6523 6524
* 127 8
* 127 5
+ 6527 1400
= 6526 6528
all 6529
spec 74 17 1143
spec 6530 51 6531
spec 6525 112 6532
subst 6516 6517 6315 6522 6533
refl 6513
law 6535
subst 6515 6507 6315 6534 6536
+ 1 6510
= 6511 6538
= 6509 1
* 6311 51
* 6311 112
+ 6541 6542
* 6334 51
* 6334 127
+ 6544 6545
= 6546 1
+ 6311 6542
+ 6334 6545
= 6549 6363
= 6545 1
* 1395 112
* 1 6552
* 2322 127
* 5 6554
= 6555 59
* 2322 1
* 112 1400
= 6557 6558
* 6527 1
* 127 59
= 6560 6561
all 6562
spec 86 17 1143
spec 6563 112 6564
spec 6559 112 6565
refl 6553
law 6567
subst 6556 6552 6313 6566 6568
* 6334 1
* 5 6557
= 6570 6571
spec 85 1395 6182
spec 6572 112 6573
subst 6551 6553 6314 6569 6574
refl 6548
law 6576
subst 6550 6542 6314 6575 6577
+ 1 6545
= 6546 6579
spec 53 6311 1143
refl 6543
law 6582
subst 6580 6541 6311 6581 6583
subst 6547 6548 6498 6578 6584
* 6334 216
+ 6544 6570
= 6586 6587
* 6430 8
* 6430 5
* 6430 1
+ 6590 6591
= 6589 6592
all 6593
spec 74 6311 1143
spec 6594 51 6595
spec 6588 112 6596
subst 6540 6543 6498 6585 6597
refl 6508
law 6599
subst 6539 6506 6498 6598 6600
subst 6512 6513 6499 6537 6601
* 6475 1
+ 6570 606
= 6603 6604
* 6431 1
+ 6591 59
= 6606 6607
all 6608
spec 80 6311 1143
spec 6609 17 6610
spec 6605 1410 6611
subst 6497 6508 6499 6602 6612
subst 6497 6499 6328 6505 6613
refl 6494
law 6615
subst 6496 6488 6328 6614 6616
+ 1 6491
= 6492 6618
= 6490 1
* 64 51
* 64 112
+ 6621 6622
* 6332 51
* 6332 127
+ 6624 6625
= 6626 1
+ 64 6622
+ 6332 6625
= 6629 6349
* 6332 1
* 5 70
= 6631 6632
spec 85 5 6182
spec 6633 112 6634
refl 6628
law 6636
subst 6630 6622 6310 6635 6637
+ 1 6625
= 6626 6639
spec 53 64 1143
refl 6623
law 6642
subst 6640 6621 64 6641 6643
subst 6627 6628 6479 6638 6644
* 6332 216
+ 6624 6631
= 6646 6647
* 1395 8
* 1395 5
* 1395 1
+ 6650 6651
= 6649 6652
all 6653
spec 74 64 1143
spec 6654 51 6655
spec 6648 112 6656
subst 6620 6623 6479 6645 6657
refl 6489
law 6659
subst 6619 6487 6479 6658 6660
subst 6493 6494 6480 6617 6661
* 6476 1
+ 6631 6603
= 6663 6664
* 6382 1
+ 6651 59
= 6666 6667
all 6668
spec 80 64 1143
spec 6669 6472 6670
spec 6665 1410 6671
subst 6478 6489 6480 6662 6672
subst 6478 6480 6330 6486 6673
* 6473 222
* 6476 283
= 6676 6663
= 283 1
spec 1414 51 1415
= 1 5856
= 5856 1
= 5864 193
add0 112
law 6683
refl 1462
law 6685
subst 6682 1461 112 6684 6686
addS 112 0
law 6688
subst 6681 1462 222 6687 6689
refl 1456
law 6691
subst 6680 1456 222 6690 6692
subst 6678 1456 1410 6679 6693
refl 6675
law 6695
subst 6677 222 1410 6694 6696
* 1 283
= 6323 6698
= 6322 1
+ 64 6311
+ 6701 17
+ 6332 6334
+ 6703 1
+ 6332 6363
= 6704 6705
spec 6465 6311 6466
spec 6706 17 6707
= 6322 1452
= 6321 1
* 1 6373
* 5 25
+ 6332 59
= 6712 6713
spec 73 5 1850
spec 6714 1395 6715
= 6321 59
= 6306 1
= 6306 42
refl 752
law 6720
subst 6719 662 1395 1403 6721
subst 6718 6382 6373 6391 6722
refl 755
law 6724
subst 6717 752 6373 6723 6725
subst 6710 6711 6701 6716 6726
refl 756
law 6728
subst 6709 755 6701 6727 6729
subst 6700 6702 6473 6708 6730
refl 757
law 6732
subst 6699 756 6473 6731 6733
subst 6471 6675 6474 6697 6734
subst 6471 6474 6330 6674 6735
refl 758
law 6737
subst 6470 757 6330 6736 6738
subst 6326 6331 6320 6469 6739
subst 6325 758 6320 6740 6738
+ 6314 6373
+ 6311 6742
+ 6310 6743
+ 64 6744
+ 17 6745
+ 17 2322
+ 6337 6747
+ 6334 6748
+ 6333 6749
+ 6332 6750
+ 112 6751
= 6752 1
+ 17 6744
+ 64 6754
+ 112 6750
+ 6332 6756
= 6757 6349
= 6756 1
+ 17 6743
+ 6310 6760
+ 112 6749
+ 6333 6762
= 6763 6356
= 6762 1
+ 17 6742
+ 6311 6766
+ 112 6748
+ 6334 6768
= 6769 6363
= 6768 1
+ 6314 6374
+ 112 6747
+ 6337 6773
= 6774 6370
refl 6772
law 6776
subst 6775 6374 6316 6381 6777
+ 112 6370
+ 6337 113
= 6779 6780
spec 6378 6314 6379
spec 6781 6373 6782
subst 6771 6772 6317 6778 6783
refl 6767
law 6785
subst 6770 6766 6317 6784 6786
+ 112 6363
+ 6334 113
= 6788 6789
spec 6378 6311 6379
spec 6790 6742 6791
subst 6765 6767 6318 6787 6792
refl 6761
law 6794
subst 6764 6760 6318 6793 6795
+ 112 6356
+ 6333 113
= 6797 6798
spec 6378 6310 6379
spec 6799 6743 6800
subst 6759 6761 6319 6796 6801
refl 6755
law 6803
subst 6758 6754 6319 6802 6804
+ 112 6349
+ 6332 113
= 6806 6807
spec 6378 64 6379
spec 6808 6744 6809
subst 6753 6755 6320 6805 6810
= 6308 113
= 6307 1
+ 1 497
+ 51 6814
* 6815 6373
+ 5 1483
+ 51 6817
* 6818 6747
= 6819 1
+ 6310 6498
+ 64 6821
+ 6373 6822
+ 6333 6500
+ 6332 6824
+ 6747 6825
= 6826 1
+ 6314 1395
+ 6311 6828
+ 6310 6829
+ 64 6830
+ 5 6831
+ 6337 2322
+ 6334 6833
+ 6333 6834
+ 6332 6835
+ 17 6836
= 6837 1
+ 5 6830
+ 64 6839
+ 17 6835
+ 6332 6841
= 6842 6349
= 6841 1
+ 5 6829
+ 6310 6845
+ 17 6834
+ 6333 6847
= 6848 6356
= 6847 1
+ 5 6828
+ 6311 6851
+ 17 6833
+ 6334 6853
= 6854 6363
+ 17 6370
+ 6337 25
= 6856 6857
spec 5935 6314 5936
spec 6858 1395 6859
refl 6852
law 6861
subst 6855 6851 6742 6860 6862
+ 17 6363
+ 6334 25
= 6864 6865
spec 5935 6311 5936
spec 6866 6828 6867
subst 6850 6852 6743 6863 6868
refl 6846
law 6870
subst 6849 6845 6743 6869 6871
+ 17 6356
+ 6333 25
= 6873 6874
spec 5935 6310 5936
spec 6875 6829 6876
subst 6844 6846 6744 6872 6877
refl 6840
law 6879
subst 6843 6839 6744 6878 6880
+ 17 6349
+ 6332 25
= 6882 6883
spec 5935 64 5936
spec 6884 6830 6885
subst 6838 6840 6745 6881 6886
+ 1395 6822
+ 5 6888
+ 2322 6825
+ 17 6890
= 6891 25
= 6890 1
+ 1395 6821
+ 64 6894
+ 2322 6824
+ 6332 6896
= 6897 6349
= 6896 1
+ 1395 6498
+ 6310 6900
+ 2322 6500
+ 6333 6902
= 6903 6356
= 6902 1
+ 1395 6314
+ 6311 6906
+ 2322 6337
+ 6334 6908
= 6909 6363
spec 6389 6314 6390
refl 6907
law 6912
subst 6910 6906 6828 6911 6913
+ 2322 6363
+ 6334 6387
= 6915 6916
+ 5516 8
+ 5516 1
+ 5 6919
= 6918 6920
all 6921
spec 34 1395 1143
spec 6922 6311 6923
spec 6917 6314 6924
subst 6905 6907 6829 6914 6925
refl 6901
law 6927
subst 6904 6900 6829 6926 6928
+ 2322 6356
+ 6333 6387
= 6930 6931
spec 6922 6310 6923
spec 6932 6498 6933
subst 6899 6901 6830 6929 6934
refl 6895
law 6936
subst 6898 6894 6830 6935 6937
+ 2322 6349
+ 6332 6387
= 6939 6940
spec 6922 64 6923
spec 6941 6821 6942
subst 6893 6895 6831 6938 6943
refl 6889
law 6945
subst 6892 6888 6831 6944 6946
+ 6747 1
+ 17 6387
= 6948 6949
spec 5591 1395 5592
spec 6950 6822 6951
subst 6827 6889 6832 6947 6952
subst 6827 6832 6745 6887 6953
* 51 6373
* 6814 6373
+ 6955 6956
* 51 6747
* 6817 6747
+ 6958 6959
= 6960 1
+ 6373 6956
+ 6747 6959
= 6963 6948
= 6959 1
+ 6310 6314
+ 6701 6966
+ 6333 6337
+ 6703 6968
= 6969 1
+ 6311 6966
+ 64 6971
+ 6334 6968
+ 6332 6973
= 6974 6349
+ 6334 6356
+ 6333 6363
= 6976 6977
+ 6430 1
+ 5 6979
= 6433 6980
all 6981
spec 34 6311 1143
spec 6982 6310 6983
spec 6978 6314 6984
refl 6972
law 6986
subst 6975 6971 6821 6985 6987
spec 6706 6966 6707
subst 6970 6972 6822 6988 6989
* 497 6373
+ 6711 6991
* 5 6747
* 1483 6747
+ 6993 6994
= 6995 1
+ 6701 6991
+ 6703 6994
= 6998 6704
= 6994 1
* 497 5
* 497 1395
+ 7001 7002
* 1483 17
* 1483 2322
+ 7004 7005
= 7006 1
+ 6310 7002
+ 6333 7005
= 7009 6356
= 7005 1
* 112 1395
* 1 7012
* 127 2322
* 5 7014
= 7015 59
= 7014 1
* 662 112
* 1343 127
= 7019 1269
refl 7018
law 7021
subst 7020 662 1395 1403 7022
= 1 7019
* 1343 1
* 127 606
= 7025 7026
all 6197
spec 86 112 1143
spec 7028 17 7029
spec 7027 112 7030
subst 7024 7018 7012 7031 7022
subst 7017 7018 6552 7023 7032
subst 7017 6552 6313 6566 7033
refl 7013
law 7035
subst 7016 7012 6313 7034 7036
* 1483 1
* 5 1400
= 7038 7039
spec 85 112 6182
spec 7040 1395 7041
subst 7011 7013 6314 7037 7042
refl 7008
law 7044
subst 7010 7002 6314 7043 7045
+ 1 7005
= 7006 7047
= 7004 1
* 1 148
* 5 146
= 7051 59
spec 1401 5 1402
refl 7050
law 7054
subst 7052 148 2431 7053 7055
spec 7040 5 7041
subst 7049 7050 6310 7056 7057
refl 7003
law 7059
subst 7048 7001 6310 7058 7060
subst 7007 7008 6966 7046 7061
* 1483 25
+ 7004 7038
= 7063 7064
* 1493 8
* 1493 5
* 1493 1
+ 7067 7068
= 7066 7069
all 7070
spec 74 497 1143
spec 7071 5 7072
spec 7065 1395 7073
subst 7000 7003 6966 7062 7074
refl 6997
law 7076
subst 6999 6991 6966 7075 7077
+ 1 6994
= 6995 7079
refl 6992
law 7081
subst 7080 6711 6701 6716 7082
subst 6996 6997 6967 7078 7083
* 6817 1
+ 59 7038
= 7085 7086
spec 79 497 5757
spec 7087 6373 7088
subst 6965 6992 6967 7084 7089
subst 6965 6967 6822 6990 7090
refl 6962
law 7092
subst 6964 6956 6822 7091 7093
+ 1 6959
= 6960 7095
= 6958 1
* 51 1395
+ 372 7098
* 51 2322
+ 2884 7100
= 7101 1
+ 5 7098
+ 17 7100
= 7104 25
spec 56 1395 1143
refl 7103
law 7107
subst 7105 7098 1395 7106 7108
+ 1 7100
= 7101 7110
spec 56 5 1143
refl 7099
law 7113
subst 7111 372 5 7112 7114
subst 7102 7103 6373 7109 7115
* 51 25
+ 2884 55
= 7117 7118
* 51 8
+ 372 55
= 7120 7121
all 7122
spec 74 51 1143
spec 7123 5 7124
spec 7119 1395 7125
subst 7097 7099 6373 7116 7126
refl 6957
law 7128
subst 7096 6955 6373 7127 7129
subst 6961 6962 6823 7094 7130
* 6818 1
+ 55 7085
= 7132 7133
spec 5847 6814 5848
spec 7134 6373 7135
subst 6820 6957 6823 7131 7136
subst 6820 6823 6745 6954 7137
* 6815 752
* 6818 6306
= 7140 7132
refl 7139
law 7142
subst 7141 752 6373 6723 7143
* 1 6306
= 6307 7145
= 883 1
+ 6814 51
+ 6817 51
= 7149 1
+ 51 497
+ 1 7151
+ 5 216
+ 51 8
= 7153 7154
spec 34 1 1143
spec 33 51 7156
spec 7155 497 7157
+ 497 51
+ 1 7159
+ 1483 51
+ 5 7161
= 7162 8
+ 1 1483
= 1484 7164
spec 15 497 1143
spec 7165 51 7166
refl 7160
law 7168
subst 7163 7159 7151 7167 7169
+ 6817 1
+ 5 1484
= 7171 7172
spec 22 497 5634
spec 7173 51 7174
subst 7150 7160 7152 7170 7175
subst 7150 7152 6815 7158 7176
s 6814
= 1 7149
+ 6814 0
s 7180
+ 6817 0
s 7182
= 7183 193
add0 6814
law 7185
refl 7181
law 7187
subst 7184 7180 6814 7186 7188
addS 6814 0
law 7190
subst 7150 7181 7178 7189 7191
refl 7148
law 7193
subst 7179 7148 7178 7192 7194
= 883 193
= 291 1
* 1410 1
* 5826 5
= 7199 1
+ 55 606
+ 372 6527
= 7202 1
+ 1 606
+ 5 6527
= 7205 8
spec 1401 1 1402
refl 7204
law 7208
subst 7206 606 497 7207 7209
+ 1 6527
= 7202 7211
refl 7201
law 7213
subst 7212 55 1 2321 7214
subst 7203 7204 6814 7210 7215
* 5826 1
+ 55 1400
= 7217 7218
spec 5847 112 5848
spec 7219 1 7220
subst 7200 7201 6814 7216 7221
= 291 64
refl 227
law 7224
subst 7223 222 1410 6694 7225
subst 7197 7198 6814 7222 7226
refl 751
law 7228
subst 7196 227 6814 7227 7229
subst 7147 7178 7148 7195 7230
subst 7147 7148 6815 7177 7231
refl 753
law 7233
subst 7146 751 6815 7232 7234
subst 6813 7139 6816 7144 7235
subst 6813 6816 6745 7138 7236
refl 754
law 7238
subst 6812 753 6745 7237 7239
subst 6309 6746 6320 6811 7240
subst 6309 6320 758 6741 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 763 6305 7246
intro 7247
imp 732 5043
all 7249
imp 7250 89
all 7251
imp 7252 89
imp 204 7253
all 7254
spec 7254 1 1143
mp 92 7256 1937
intro 7257
imp 226 5043
all 7259
imp 7260 89
all 7261
imp 7262 89
imp 279 7263
imp 7254 7264
all 7265
= 7 0
imp 7267 89
all 7268
imp 7269 89
imp 7270 741
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 97 7275
ind 7254
* 6 112
s 7278
* 7279 1
* 242 0
s 7281
= 7280 7282
imp 7283 89
all 7284
imp 7285 89
imp 7270 7286
all 7287
spec 7273 0 1143
spec 181 1 1143
imp 97 186
imp 512 7291
= 417 17
imp 7293 89
all 7294
imp 7295 89
imp 108 2526
imp 7296 7297
all 7298
spec 125 193 1143
spec 7299 0 7300
spec 7292 1 7301
mp 7270 7302 1143
mp 97 7303 1166
mp 180 7290 7304
intro 7305
dne 7306
intro 7307
gen 7308
mp 7288 7289 7309
intro 7310
intro 7311
mp 7276 7277 7312
spec 4977 5 4978
mp 102 7314 4980
mp 279 7315 1143
mp 204 1143 7316
= 7 283
imp 7318 89
all 7319
imp 7320 89
* 4454 17
s 7322
= 5053 7323
imp 7324 89
all 7325
imp 7326 89
imp 7321 7327
all 7328
imp 7329 89
all 7330
imp 7331 89
* 693 5
= 7333 5256
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
* 807 5
= 7340 5268
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 5034 7347
imp 1698 7348
imp 4452 7349
imp 4445 7350
imp 4018 4502
imp 597 7352
all 7353
* 902 5
s 5294
= 7355 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 279 7363
imp 4583 7364
imp 7354 7365
imp 4498 7366
all 7367
= 216 393
imp 7369 89
all 7370
imp 7371 89
= 59 450
imp 7373 89
all 7374
imp 7375 89
imp 677 7376
imp 597 7377
all 7378
* 934 5
* 3713 1
s 7381
= 7380 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 279 7389
imp 688 7390
imp 7379 7391
imp 7372 7392
all 7393
all 7394
spec 709 112 1143
spec 7395 17 7396
spec 7368 17 7397
spec 7351 5 7398
mp 673 7399 1143
mp 684 7400 1143
spec 92 17 1143
mp 1925 7401 7402
mp 956 7403 1143
= 7 286
imp 7405 89
all 7406
imp 7407 89
* 5399 17
s 7409
= 5431 7410
imp 7411 89
all 7412
imp 7413 89
imp 7408 7414
all 7415
imp 7416 89
all 7417
imp 7418 89
= 7 388
imp 7420 89
all 7421
imp 7422 89
* 4727 1
* 4758 17
s 7425
= 7424 7426
imp 7427 89
all 7428
imp 7429 89
imp 7423 7430
all 7431
imp 7432 89
all 7433
imp 7434 89
* 127 7410
+ 7436 17
* 5399 7437
s 7438
= 5431 7439
imp 7440 89
all 7441
imp 7442 89
imp 7408 7443
all 7444
* 17 5256
+ 7446 1
spec 7433 7447 1143
* 934 1
= 7449 5
imp 7450 89
all 7451
imp 7452 89
s 5508
* 5107 7454
* 112 7454
+ 7456 5
* 4454 7457
s 7458
= 1 7439
* 5399 1
s 7461
* 127 7462
+ 7463 1
* 5399 7464
s 7465
* 5401 7462
= 7466 7467
* 4758 1
s 7469
* 5 7470
+ 7471 1
* 4758 7472
s 7473
* 4758 5
s 7475
* 7476 7470
= 7474 7477
all 7478
spec 720 4454 1143
spec 7479 112 7480
spec 7468 5 7481
refl 7459
law 7483
subst 7460 7459 7455 7482 7484
= 1 127
imp 7486 89
* 5401 7410
= 5431 7488
imp 7489 89
all 7490
imp 7491 89
* 4758 285
s 7493
= 7449 7494
imp 7495 89
all 7496
imp 7497 89
* 7494 5
= 7449 7499
imp 7500 89
all 7501
imp 7502 89
imp 7498 7503
= 5351 17
imp 7505 89
all 7506
imp 7507 89
= 5351 69
imp 7509 89
all 7510
imp 7511 89
imp 7508 7512
all 7513
* 193 387
s 7515
spec 617 7516 1143
spec 7514 5107 7517
spec 7504 7454 7518
= 7 285
imp 7520 89
all 7521
imp 7522 89
= 7424 7494
imp 7524 89
all 7525
imp 7526 89
imp 5428 7527
spec 7528 1 1143
spec 210 1 1143
spec 209 127 7530
spec 620 1 1143
spec 619 127 7532
mp 7408 7533 1143
mp 3860 7531 7534
mp 7487 7535 1143
mp 7523 7529 7536
mp 5435 7519 7537
mp 7492 1143 7538
intro 7539
* 4758 112
s 7541
* 7494 7542
= 7424 7543
imp 7544 89
all 7545
imp 7546 89
subst 2035 1 127 1143 1172
* 388 450
s 7549
* 7550 1
= 7551 5
imp 7552 89
all 7553
imp 7554 89
* 7454 5107
= 1 7488
* 5401 1
* 1 5401
= 7558 7559
spec 66 5107 1143
spec 7560 7454 7561
refl 7455
law 7563
subst 7557 7455 7556 7562 7564
* 3683 1
= 7566 7410
imp 7567 89
all 7568
imp 7569 89
= 7551 7542
imp 7571 89
all 7572
imp 7573 89
* 7542 5
= 7551 7575
imp 7576 89
all 7577
imp 7578 89
imp 7574 7579
* 1183 939
s 7581
* 7582 1
= 7583 17
imp 7584 89
all 7585
imp 7586 89
= 7583 69
imp 7588 89
all 7589
imp 7590 89
imp 7587 7591
all 7592
spec 617 3654 1143
spec 7593 7454 7594
spec 7580 5107 7595
* 3654 17
= 7597 7454
spec 7568 17 1143
mp 7598 7599 1143
intro 7600
mp 7570 7596 7601
subst 7555 7556 7455 7565 7602
subst 7547 127 1 7548 7603
mp 7492 1143 7604
intro 7605
mp 7487 7540 7606
intro 7607
dne 7608
subst 7453 7455 7459 7485 7609
intro 7610
gen 7611
mp 7445 7448 7612
intro 7613
mp 7435 1143 7614
intro 7615
gen 7616
mp 7336 1143 7617
intro 7618
dne 7619
mp 7419 1143 7620
intro 7621
gen 7622
mp 7339 7404 7623
intro 7624
dne 7625
mp 7332 1143 7626
intro 7627
gen 7628
mp 7252 7317 7629
intro 7630
dne 7631
intro 7632
intro 7633
gen 7634
mp 7266 7313 7635
mp 7255 7258 7636
intro 7637
intro 7638
gen 7639
gen 7640
mp 750 7248 7641
intro 7642
s 148
* 17 7644
+ 7645 5
* 112 7646
s 7647
= 7648 1
* 17 17
* 5 7650
* 1 7651
* 1 17
+ 7653 6332
+ 7652 7654
+ 51 7655
s 662
* 7657 7644
= 1 7658
= 7658 1
+ 51 6332
+ 51 7653
* 7661 7662
+ 51 1395
+ 51 2431
* 7664 7665
= 7666 1
+ 7652 6332
+ 7662 7668
* 5 6313
+ 7670 1395
+ 7665 7671
= 7672 1
+ 7653 7668
+ 51 7674
+ 2431 7671
+ 51 7676
= 7677 216
+ 7670 1
+ 2431 7679
+ 2431 1
+ 7670 7681
= 7680 7682
+ 2690 8
+ 2690 1
+ 5 7685
= 7684 7686
all 7687
spec 34 7653 1143
spec 7688 7652 7689
spec 7683 6332 7690
refl 7675
law 7692
subst 7678 7674 7655 7691 7693
+ 7665 1
+ 51 7681
= 7695 7696
+ 2260 1
= 7698 7154
all 7699
spec 23 51 1143
spec 7700 7653 7701
spec 7697 7668 7702
subst 7673 7675 7656 7694 7703
* 51 7662
* 6332 7662
+ 7705 7706
* 51 7665
* 1395 7665
+ 7708 7709
= 7710 1
+ 7662 7706
+ 7665 7709
= 7713 7695
= 7709 1
+ 6332 7652
+ 1395 1
+ 1 1395
= 7717 7718
spec 15 6332 1143
spec 7719 7652 7720
* 6332 7653
+ 6624 7722
* 1395 51
* 1395 2431
+ 7724 7725
= 7726 1
+ 6332 7722
+ 1395 7725
= 7729 7717
= 7725 1
* 1 7650
* 5 7732
* 5 6312
* 17 7734
= 7735 1
* 64 7650
spec 6633 7650 6634
* 59 7650
* 69 6312
* 1 6312
= 7740 7741
= 70 7653
spec 66 5 1143
spec 7743 1 7744
refl 7739
law 7746
subst 7742 59 64 7745 7747
= 1 7740
* 148 1
* 112 59
= 7750 7751
all 7752
spec 86 5 1143
spec 7753 1 7754
spec 84 7650 7755
subst 7749 7739 7733 7756 7747
subst 7736 7739 7737 7748 7757
subst 7736 7737 7652 7738 7758
* 17 7653
* 5 7760
* 112 2431
* 17 7762
= 7763 70
= 7762 1
* 7653 17
* 2431 1
* 5 606
= 7767 7768
spec 85 17 6182
spec 7769 17 7770
* 70 17
* 148 112
= 7773 497
= 606 497
spec 66 17 1143
spec 7775 1 7776
refl 7772
law 7778
subst 7774 70 7653 7777 7779
= 1 7773
spec 6563 1 6564
spec 7752 17 7782
subst 7781 7772 7760 7783 7779
subst 7765 7772 7766 7780 7784
subst 7765 7766 7732 7771 7785
refl 7761
law 7787
subst 7764 7760 7732 7786 7788
* 17 606
= 6651 7790
spec 7753 17 7754
spec 7791 7653 7792
subst 7731 7761 7733 7789 7793
subst 7731 7733 7652 7759 7794
refl 7728
law 7796
subst 7730 7722 7652 7795 7797
+ 1 7725
= 7726 7799
spec 53 6332 1143
refl 7723
law 7802
subst 7800 6624 6332 7801 7803
subst 7727 7728 7716 7798 7804
* 1395 216
+ 7724 6651
= 7806 7807
* 2322 8
* 2322 5
+ 7810 6557
= 7809 7811
all 7812
spec 74 6332 1143
spec 7813 51 7814
spec 7808 7653 7815
subst 7715 7723 7716 7805 7816
subst 7715 7716 7668 7721 7817
refl 7712
law 7819
subst 7714 7706 7668 7818 7820
+ 1 7709
= 7710 7822
= 7708 1
* 51 7653
+ 2401 7825
* 51 2431
+ 2401 7827
= 7828 1
+ 51 7825
+ 51 7827
= 7831 216
spec 56 7653 1143
refl 7830
law 7834
subst 7832 7825 7653 7833 7835
+ 1 7827
= 7828 7837
refl 7826
law 7839
subst 7838 2401 51 2467 7840
subst 7829 7830 7662 7836 7841
* 51 216
+ 2401 55
= 7843 7844
spec 7123 51 7124
spec 7845 7653 7846
subst 7824 7826 7662 7842 7847
refl 7707
law 7849
subst 7823 7705 7662 7848 7850
subst 7711 7712 7669 7821 7851
* 7664 1
+ 55 6651
= 7853 7854
spec 5847 6332 5848
spec 7855 7662 7856
subst 7667 7707 7669 7852 7857
subst 7667 7669 7656 7704 7858
* 7661 711
* 7664 7644
= 7861 7853
= 7644 1
+ 7653 51
+ 1 2431
= 7681 7865
spec 15 7653 1143
spec 7866 51 7867
s 7653
+ 2431 51
= 1 7870
= 7870 1
+ 7653 0
s 7873
+ 2431 0
s 7875
= 7876 193
add0 7653
law 7878
refl 7874
law 7880
subst 7877 7873 7653 7879 7881
addS 7653 0
law 7883
subst 7872 7874 7869 7882 7884
refl 7864
law 7886
subst 7871 7864 7869 7885 7887
= 7644 193
refl 711
law 7890
subst 7889 70 7653 7777 7891
subst 7863 7869 7864 7888 7892
subst 7863 7864 7662 7868 7893
refl 7860
law 7895
subst 7862 711 7662 7894 7896
* 1 7644
= 7658 7898
= 7657 1
+ 6332 51
spec 7719 51 7720
s 6332
+ 1395 51
= 1 7904
= 7904 1
+ 6332 0
s 7907
+ 1395 0
s 7909
= 7910 193
add0 6332
law 7912
refl 7908
law 7914
subst 7911 7907 6332 7913 7915
addS 6332 0
law 7917
subst 7906 7908 7903 7916 7918
refl 7901
law 7920
subst 7905 7901 7903 7919 7921
= 7657 193
spec 7775 5 7776
refl 716
law 7925
subst 7923 69 6332 7924 7926
subst 7900 7903 7901 7922 7927
subst 7900 7901 7661 7902 7928
refl 717
law 7930
subst 7899 716 7661 7929 7931
subst 7660 7860 7663 7897 7932
subst 7660 7663 7656 7859 7933
subst 7659 717 7656 7934 7931
+ 7655 51
+ 2431 1395
+ 7670 7937
+ 7938 51
= 7939 1
+ 51 7654
+ 7652 7941
+ 7670 216
+ 51 7679
= 7943 7944
* 17 6336
+ 7946 8
+ 7946 1
+ 5 7948
= 7947 7949
all 7950
spec 34 7652 1143
spec 7951 51 7952
spec 7945 7654 7953
+ 7654 51
+ 7652 7955
+ 7937 51
+ 7670 7957
= 7958 7679
= 7957 1
+ 7653 7661
+ 2431 216
= 7962 7696
spec 7688 51 7689
spec 7963 6332 7964
+ 7653 7901
+ 2431 7904
= 7967 7681
refl 7966
law 7969
subst 7968 7901 7661 7902 7970
+ 7937 1
+ 2431 7717
= 7972 7973
+ 2690 5
+ 7975 1
= 7976 7684
all 7977
spec 23 7653 1143
spec 7978 6332 7979
spec 7974 51 7980
subst 7960 7966 7961 7971 7981
subst 7960 7961 7941 7965 7982
refl 7956
law 7984
subst 7959 7955 7941 7983 7985
+ 7938 1
+ 7670 7972
= 7987 7988
+ 7946 5
+ 7990 1
= 7991 7947
all 7992
spec 23 7652 1143
spec 7993 7654 7994
spec 7989 51 7995
subst 7940 7956 7942 7986 7996
subst 7940 7942 7656 7954 7997
s 7655
= 1 7939
+ 7655 0
s 8001
+ 7938 0
s 8003
= 8004 193
add0 7655
law 8006
refl 8002
law 8008
subst 8005 8001 7655 8007 8009
addS 7655 0
law 8011
subst 7940 8002 7999 8010 8012
refl 7936
law 8014
subst 8000 7936 7999 8013 8015
= 7648 193
= 7647 1
* 1 6332
+ 8019 5
+ 1 8020
* 17 8021
* 5 1395
+ 8023 17
+ 5 8024
* 112 8025
= 8026 1
* 17 8020
+ 70 8028
* 112 8024
+ 148 8030
= 8031 1
+ 7653 8028
+ 2431 8030
= 8034 7681
= 8030 1
* 17 8019
+ 8037 69
* 112 8023
+ 8039 662
= 8040 1
+ 7652 69
+ 7670 662
= 8043 7679
refl 8042
law 8045
subst 8044 69 6332 7924 8046
+ 1 662
= 8040 8048
= 8039 1
* 17 6332
* 1 8051
* 5 7012
= 8053 59
= 7012 1
* 6332 17
spec 7791 17 7792
* 69 17
= 7018 497
refl 8058
law 8060
subst 8059 69 6332 7924 8061
= 1 7018
* 662 1
* 112 70
= 8064 8065
spec 6563 5 6564
spec 8066 17 8067
subst 8063 8058 8051 8068 8061
subst 8055 8058 8056 8062 8069
subst 8055 8056 7651 8057 8070
refl 8052
law 8072
subst 8054 8051 7651 8071 8073
* 7653 6332
spec 7769 6332 7770
* 70 6332
* 148 1395
= 8078 6311
refl 8077
law 8080
subst 8079 70 7653 7777 8081
= 1 8078
spec 7752 6332 7782
subst 8083 8077 8037 8084 8081
subst 8050 8077 8075 8082 8085
subst 8050 8075 8052 8076 8086
subst 8050 8052 7652 8074 8087
refl 8038
law 8089
subst 8049 8037 7652 8088 8090
subst 8041 8042 7668 8047 8091
+ 8023 1
* 112 8093
+ 8039 606
= 8094 8095
spec 6530 8019 6531
spec 8096 5 8097
subst 8036 8038 7668 8092 8098
refl 8033
law 8100
subst 8035 8028 7668 8099 8101
+ 1 8030
= 8031 8103
refl 8029
law 8105
subst 8104 70 7653 7777 8106
subst 8032 8033 7674 8102 8107
spec 6530 1 6531
spec 5699 8020 8109
subst 8027 8029 7674 8108 8110
subst 8027 7674 7655 7691 8111
= 7647 606
= 7646 1
+ 8020 1
+ 8024 5
= 8116 1
+ 8019 13
+ 8023 8
+ 5 8093
= 8119 8120
* 17 2322
+ 8122 8
+ 8122 1
+ 5 8124
= 8123 8125
all 8126
spec 34 8019 1143
spec 8127 1 8128
spec 8121 5 8129
+ 8019 8
+ 8023 18
= 8132 8093
refl 8131
law 8134
subst 8133 8 13 5893 8135
+ 8024 1
+ 8023 25
= 8137 8138
+ 8122 5
+ 8140 1
= 8141 8123
all 8142
spec 23 8019 1143
spec 8143 5 8144
spec 8139 1 8145
subst 8117 8131 8118 8136 8146
subst 8117 8118 8021 8130 8147
= 7646 13
= 7645 1
* 5 7662
* 17 7665
= 8152 1
+ 5 8019
spec 2266 8019 2267
* 5 7653
+ 1831 8156
* 17 2431
+ 2025 8158
= 8159 1
+ 5 8156
+ 17 8158
= 8162 25
= 8158 1
* 64 17
spec 6633 17 6634
* 59 17
* 69 112
= 8168 497
refl 8167
law 8170
subst 8169 59 64 7745 8171
= 1 8168
spec 84 17 7755
subst 8173 8167 8156 8174 8171
subst 8164 8167 8165 8172 8175
subst 8164 8165 8019 8166 8176
refl 8161
law 8178
subst 8163 8156 8019 8177 8179
+ 1 8158
= 8159 8181
refl 8157
law 8183
subst 8182 1831 5 5709 8184
subst 8160 8161 8154 8180 8185
spec 5716 7653 5717
subst 8153 8157 8154 8186 8187
subst 8153 8154 8020 8155 8188
= 7645 70
refl 712
law 8191
subst 8190 711 7662 7894 8192
subst 8150 8151 8020 8189 8193
refl 713
law 8195
subst 8149 712 8020 8194 8196
subst 8114 8115 8021 8148 8197
refl 714
law 8199
subst 8113 713 8021 8198 8200
subst 8018 8022 7655 8112 8201
refl 715
law 8203
subst 8017 714 7655 8202 8204
subst 7649 7999 7936 8016 8205
subst 7649 7936 7656 7998 8206
subst 7649 7656 717 7935 8207
gen 8208
gen 8209
gen 8210
mp 721 7643 8211
intro 8212
* 2987 5
* 3654 1
s 8215
= 8214 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
= 58 285
imp 8224 89
all 8225
spec 4451 193 1143
spec 220 1 1143
mp 220 8227 8228
= 113 127
imp 8230 89
all 8231
imp 8232 89
imp 853 186
imp 4329 8234
spec 7299 17 7300
spec 8235 112 8236
+ 193 5
= 8238 17
spec 730 5 1143
+ 6 17
= 8241 1
+ 51 13
+ 168 5
= 1 8244
= 8244 1
+ 1408 5
= 8247 1
+ 51 18
= 8249 216
refl 7154
law 8251
subst 8250 8 13 5893 8252
+ 1408 1
+ 51 25
= 8254 8255
spec 7700 5 7701
spec 8256 1 8257
subst 8248 7154 8243 8253 8258
= 8244 13
refl 7
law 8261
subst 8260 6 2260 2285 8262
subst 8246 7698 8243 8259 8263
subst 8245 7 8243 8264 8262
+ 216 5
spec 7700 1 7701
spec 7699 5 8267
= 8241 42
= 6 1
spec 15 1 1143
spec 14 51 8271
= 1 2265
= 2265 1
s 2476
= 2272 193
add0 1
law 8277
refl 8275
law 8279
subst 8276 2476 1 8278 8280
addS 1 0
law 8282
subst 8274 8275 193 8281 8283
refl 2494
law 8285
subst 8273 2494 193 8284 8286
subst 8270 2494 216 8272 8287
refl 8238
law 8289
subst 8269 193 216 8288 8290
subst 8242 8266 8243 8268 8291
subst 8242 8243 7 8265 8292
subst 8242 7 17 1143 8293
mp 8239 8240 8294
intro 8295
mp 732 8237 8296
mp 8233 8297 1143
mp 5034 8229 8298
* 4605 5
s 7566
= 8300 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
* 2987 1
* 2986 2986
* 2986 8310
s 8311
= 8309 8312
imp 8313 89
all 8314
= 216 2986
imp 8316 89
all 8317
imp 8318 89
spec 660 689 1143
= 216 291
imp 8321 89
all 8322
imp 8323 89
imp 597 8324
imp 5203 8325
spec 604 168 1143
spec 8326 285 8327
mp 5199 8328 5234
mp 4498 8329 1143
mp 8319 8320 8330
* 286 450
s 8332
* 8333 5
s 7551
= 8334 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
* 283 17
* 283 4604
* 8343 8344
+ 8345 5
* 4605 8346
= 8347 8301
imp 8348 89
all 8349
imp 8350 89
* 222 2986
* 2165 8352
+ 8353 1
spec 8340 8354 1143
* 2987 8354
* 3654 8353
s 8357
= 8356 8358
spec 8349 8353 1143
= 8347 1
* 2987 8353
+ 8362 8309
* 4605 8345
+ 8364 8300
= 8365 1
+ 8362 8312
* 4604 4604
* 4604 8368
s 8369
+ 8364 8370
= 8371 1
* 806 8353
s 8373
+ 8362 8374
* 3567 8345
s 8376
+ 8364 8377
= 8378 1
+ 2987 806
* 8380 8353
s 8381
+ 4605 3567
* 8383 8345
s 8384
* 1 8345
s 8386
= 8385 8387
= 1 3683
= 3683 1
+ 222 168
* 8391 387
s 8392
+ 283 222
* 8394 393
s 8395
= 8396 1
+ 2986 806
s 8398
= 1 8383
+ 4605 1
+ 4604 1
s 8402
= 8401 8403
spec 11 2986 1143
spec 8404 806 8405
refl 8380
law 8407
subst 8400 8380 8399 8406 8408
= 8396 193
* 8394 1
+ 294 227
= 8411 8412
+ 286 5
* 8414 1
* 286 1
+ 8416 59
= 8415 8417
all 8418
spec 80 222 1143
spec 8419 168 8420
spec 8413 387 8421
refl 8393
law 8423
subst 8410 8392 8398 8422 8424
subst 8397 8399 8380 8409 8425
* 1 393
s 8427
= 3683 8428
+ 222 17
s 8430
= 1 8394
addS 222 17
law 8433
refl 8391
law 8435
subst 8432 8391 8431 8434 8436
= 286 193
+ 283 112
= 1 8439
refl 8430
law 8441
subst 8440 8430 127 1143 8442
refl 283
law 8444
subst 8438 127 8430 8443 8445
subst 5855 8431 8391 8437 8446
refl 3654
law 8448
subst 8429 283 8391 8447 8449
subst 8390 8393 8380 8426 8450
subst 8389 3654 8380 8451 8449
refl 8382
law 8453
subst 8388 8380 3654 8452 8454
+ 8362 8373
s 8456
+ 8364 8376
s 8458
= 8459 193
= 1 8384
* 8383 1
* 4605 1
* 3567 1
+ 8463 8464
= 8462 8465
+ 8333 5
* 8467 1
* 8333 1
+ 8469 59
= 8468 8470
all 8471
spec 80 2987 1143
spec 8472 806 8473
spec 8466 8353 8474
refl 8381
law 8476
subst 8461 8381 8456 8475 8477
refl 8457
law 8479
subst 8460 8456 8381 8478 8480
addS 8362 8373
law 8482
subst 8379 8457 8382 8481 8483
subst 8379 8382 8358 8455 8484
+ 8364 193
= 8371 8486
= 1 8376
= 8376 1
* 168 2165
* 387 8352
* 8490 8491
* 393 8344
* 1 8493
= 8494 8369
* 222 8343
= 1 8496
= 8496 1
* 168 5
* 222 8499
* 222 17
* 283 8501
= 8502 294
refl 8500
law 8504
subst 8503 8499 387 1143 8505
+ 8023 2431
+ 6332 8507
+ 5 8508
= 1 8502
= 8502 1
+ 5 6332
* 1410 8512
* 5826 6315
= 8514 1
+ 8512 8507
+ 6315 1
+ 17 7717
= 8517 8518
spec 5591 6332 5592
spec 8519 8507 8520
* 51 8512
* 112 8512
+ 8522 8523
* 51 6315
* 127 6315
+ 8525 8526
= 8527 1
+ 8512 8523
+ 6315 8526
= 8530 8517
= 8526 1
+ 2431 8023
+ 1 2690
= 7685 8534
spec 15 2431 1143
spec 8535 8023 8536
* 112 6332
+ 148 8538
* 127 1395
+ 146 8540
= 8541 1
+ 2431 8538
+ 2690 8540
= 8544 7685
= 8540 1
* 5 662
* 17 1343
= 8548 70
refl 8547
law 8550
subst 8549 662 1395 1403 8551
* 2431 17
* 2690 1
* 17 1400
= 8554 8555
spec 7753 112 7754
spec 8556 17 8557
* 148 17
* 146 112
= 8560 497
refl 8559
law 8562
subst 8561 148 2431 7053 8563
= 1 8560
* 146 1
* 127 70
= 8566 8567
spec 7028 5 7029
spec 8568 17 8569
subst 8565 8559 8538 8570 8563
subst 8546 8559 8553 8564 8571
subst 8546 8553 8547 8558 8572
subst 8546 8547 8023 8552 8573
refl 8543
law 8575
subst 8545 8538 8023 8574 8576
+ 1 8540
= 8541 8578
refl 8539
law 8580
subst 8579 148 2431 7053 8581
subst 8542 8543 8533 8577 8582
* 127 25
+ 146 1400
= 8584 8585
spec 1443 5 1444
spec 8586 6332 8587
subst 8532 8539 8533 8583 8588
subst 8532 8533 8507 8537 8589
refl 8529
law 8591
subst 8531 8523 8507 8590 8592
+ 1 8526
= 8527 8594
= 8525 1
* 51 6332
+ 372 8597
+ 2884 7098
= 8599 1
+ 5 8597
+ 17 7098
= 8602 25
spec 56 6332 1143
refl 8601
law 8605
subst 8603 8597 6332 8604 8606
+ 1 7098
= 8599 8608
refl 8598
law 8610
subst 8609 372 5 7112 8611
subst 8600 8601 8512 8607 8612
spec 7119 6332 7125
subst 8596 8598 8512 8613 8614
refl 8524
law 8616
subst 8595 8522 8512 8615 8617
subst 8528 8529 8516 8593 8618
spec 7219 8512 7220
subst 8515 8524 8516 8619 8620
subst 8515 8516 8509 8521 8621
* 1410 8499
* 5826 8501
= 8624 7217
= 8501 1
* 1408 5
* 1410 17
= 8628 1
+ 372 69
+ 2884 662
= 8631 1
+ 5 69
+ 17 662
= 8634 25
refl 8633
law 8636
subst 8635 69 6332 7924 8637
= 8631 8048
refl 8630
law 8640
subst 8639 372 5 7112 8641
subst 8632 8633 8512 8638 8642
= 7198 7201
spec 5847 17 5848
spec 8644 5 8645
subst 8629 8630 8512 8643 8646
= 8501 7653
refl 8499
law 8649
subst 8648 168 1408 1475 8650
subst 8626 8627 8512 8647 8651
refl 8623
law 8653
subst 8625 8499 8512 8652 8654
* 1 8501
= 8502 8656
subst 8657 222 1410 6694 8505
subst 8511 8623 8513 8655 8658
subst 8511 8513 8509 8622 8659
subst 8510 8500 8509 8660 8505
+ 5 2431
* 1408 8662
+ 17 2690
* 1410 8664
= 8665 1
+ 6332 8023
+ 8662 8667
+ 1395 8122
+ 8664 8669
= 8670 1
+ 2431 8667
+ 5 8672
+ 2690 8669
+ 17 8674
= 8675 25
= 8674 1
+ 6332 8533
+ 2690 8122
+ 1395 8679
= 8680 7717
refl 8678
law 8682
subst 8681 8533 8507 8537 8683
+ 2690 7717
+ 1395 7685
= 8685 8686
+ 989 8
+ 989 1
+ 5 8689
= 8688 8690
all 8691
spec 34 2431 1143
spec 8692 6332 8693
spec 8687 8023 8694
subst 8677 8678 8508 8684 8695
refl 8673
law 8697
subst 8676 8672 8508 8696 8698
+ 8664 1
+ 17 7685
= 8700 8701
spec 5591 2431 5592
spec 8702 8667 8703
subst 8671 8673 8509 8699 8704
* 51 8662
* 17 8662
+ 8706 8707
* 51 8664
* 112 8664
+ 8709 8710
= 8711 1
+ 8662 8707
+ 8664 8710
= 8714 8700
= 8710 1
+ 69 8158
* 112 2690
+ 662 8718
= 8719 1
+ 6332 8158
+ 1395 8718
= 8722 7717
= 8718 1
* 6332 112
spec 7791 112 7792
* 662 127
= 8727 1269
refl 8168
law 8729
subst 8728 69 6332 7924 8730
= 1 8727
spec 8066 112 8067
subst 8732 8168 8158 8733 8730
subst 8724 8168 8725 8731 8734
subst 8724 8725 8023 8726 8735
refl 8721
law 8737
subst 8723 8158 8023 8736 8738
+ 1 8718
= 8719 8740
refl 8717
law 8742
subst 8741 69 6332 7924 8743
subst 8720 8721 8667 8739 8744
* 112 25
+ 662 606
= 8746 8747
spec 6530 5 6531
spec 8748 2431 8749
subst 8716 8717 8667 8745 8750
refl 8713
law 8752
subst 8715 8707 8667 8751 8753
+ 1 8710
= 8711 8755
= 8709 1
+ 372 7827
* 51 2690
+ 2884 8759
= 8760 1
+ 5 7827
+ 17 8759
= 8763 25
spec 56 2431 1143
refl 8762
law 8766
subst 8764 7827 2431 8765 8767
+ 1 8759
= 8760 8769
refl 8758
law 8771
subst 8770 372 5 7112 8772
subst 8761 8762 8662 8768 8773
spec 7119 2431 7125
subst 8757 8758 8662 8774 8775
refl 8708
law 8777
subst 8756 8706 8662 8776 8778
subst 8712 8713 8668 8754 8779
spec 8644 8662 8645
subst 8666 8708 8668 8780 8781
subst 8666 8668 8509 8705 8782
* 1408 2165
* 1410 8343
= 8785 7198
= 8343 1
* 1410 5
* 5826 17
= 8789 1
+ 372 148
+ 2884 146
= 8792 1
+ 5 148
+ 17 146
= 8795 25
refl 8794
law 8797
subst 8796 148 2431 7053 8798
+ 1 146
= 8792 8800
refl 8791
law 8802
subst 8801 372 5 7112 8803
subst 8793 8794 8662 8799 8804
spec 7219 5 7220
subst 8790 8791 8662 8805 8806
= 8343 7653
refl 2165
law 8809
subst 8808 222 1410 6694 8810
subst 8787 8788 8662 8807 8811
refl 8784
law 8813
subst 8786 2165 8662 8812 8814
* 1 8343
= 8496 8816
refl 8490
law 8818
subst 8817 168 1408 1475 8819
subst 8498 8784 8663 8815 8820
subst 8498 8663 8509 8783 8821
subst 8498 8509 8500 8661 8822
subst 8498 8500 2986 8506 8823
subst 8497 8490 2986 8824 8819
* 4604 1
= 8826 8369
= 1 8493
= 8493 1
* 387 222
* 8830 2986
* 393 283
* 8832 4604
* 1 4604
= 8833 8834
* 393 1
= 8836 8427
spec 66 387 1143
spec 8837 222 8838
refl 8831
law 8840
subst 8835 8830 2986 8839 8841
= 1 8833
* 8832 1
* 393 294
= 8844 8845
* 450 5
* 8847 1
* 450 59
= 8848 8849
all 8850
spec 86 387 1143
spec 8851 222 8852
spec 8846 2986 8853
subst 8843 8831 8491 8854 8841
subst 8829 8831 8310 8842 8855
refl 8491
law 8857
subst 8828 8491 8310 8856 8858
refl 8311
law 8860
subst 8827 8310 8491 8859 8861
subst 8495 2986 8490 8825 8862
* 8343 1
* 3567 8864
* 8496 8836
= 8865 8866
* 3613 59
* 450 1
* 291 8869
= 8868 8870
all 8871
* 286 17
* 8873 59
* 470 70
= 8874 8875
all 8876
all 8877
spec 668 168 1143
spec 8878 387 8879
spec 8872 2165 8880
spec 8867 8352 8881
subst 8489 8492 8311 8863 8882
refl 8373
law 8884
subst 8488 8373 8311 8883 8885
refl 8367
law 8887
subst 8487 8311 8373 8886 8888
subst 8372 8375 8358 8485 8889
+ 8364 1
= 8365 8891
refl 8363
law 8893
subst 8892 8309 8312 1143 8894
subst 8366 8367 8358 8890 8895
+ 8345 1
* 4605 8897
+ 8364 8463
= 8898 8899
* 8333 8
+ 8334 8469
= 8901 8902
all 8903
spec 74 2987 1143
spec 8904 8353 8905
spec 8900 1 8906
subst 8361 8363 8358 8896 8907
mp 8359 8360 8908
intro 8909
mp 8351 8355 8910
intro 8911
mp 8342 1143 8912
intro 8913
gen 8914
mp 8315 8331 8915
intro 8916
dne 8917
mp 8308 1143 8918
intro 8919
gen 8920
mp 8226 8299 8921
intro 8922
dne 8923
mp 8223 1143 8924
intro 8925
gen 8926
mp 278 1143 8927
intro 8928
dne 8929
intro 8930
intro 8931
intro 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 710 8213 8938
intro 8939
* 1343 69
= 8941 1
* 112 83
* 112 69
* 127 8944
= 8945 1
* 112 6632
* 146 148
= 1 8948
spec 8568 70 8569
refl 664
law 8951
subst 8949 664 8947 8950 8952
= 8945 1400
= 8944 1
* 17 148
= 1 8956
= 8956 1
= 8956 70
refl 6632
law 8960
subst 8959 70 7653 7777 8961
subst 8958 8156 8019 8177 8962
subst 8957 6632 8019 8963 8961
* 17 64
= 8538 1
* 1 69
= 8547 59
refl 8967
law 8969
subst 8968 69 6332 7924 8970
* 7653 5
spec 7769 5 7770
* 70 5
= 8559 7653
refl 8974
law 8976
subst 8975 70 7653 7777 8977
= 1 8559
spec 7752 5 7782
subst 8979 8974 8965 8980 8977
subst 8966 8974 8972 8978 8981
subst 8966 8972 8967 8973 8982
subst 8966 8967 8019 8971 8983
= 8944 606
refl 83
law 8986
subst 8985 59 64 7745 8987
subst 8955 8965 8019 8984 8988
subst 8955 8019 6632 8964 8989
refl 8943
law 8991
subst 8954 83 6632 8990 8992
subst 8946 8947 664 8953 8993
spec 7027 59 7030
subst 8942 8943 664 8994 8995
gen 8996
gen 8997
gen 8998
gen 8999
mp 669 8940 9000
intro 9001
spec 651 1 1143
mp 597 9003 1143
* 168 1
* 17 7650
s 9006
= 9005 9007
imp 9008 89
all 9009
imp 9010 89
s 59
* 6 9012
= 9013 655
spec 9009 9012 1143
s 64
* 193 9016
* 1 1
* 1 9018
s 9019
= 9017 9020
subst 1985 5 193 1143 1987
* 6 5
s 9023
* 3241 9024
= 9025 1
+ 9018 9019
+ 9018 9027
+ 9018 9028
+ 1 9029
+ 1 9030
+ 1 9031
+ 51 9032
+ 51 9033
* 193 193
* 193 9035
s 9036
* 6 6
* 6 9038
s 9039
= 1 9040
= 9040 1
+ 9033 51
+ 653 654
+ 653 9044
+ 653 9045
+ 5 9046
+ 5 9047
+ 5 9048
+ 51 9049
+ 9050 51
= 9051 1
+ 9032 51
+ 51 9053
+ 9049 51
+ 51 9055
= 9056 216
= 9055 1
+ 51 9031
+ 1 9059
spec 7155 9031 7157
+ 9031 51
+ 1 9062
+ 9048 51
+ 5 9064
= 9065 8
= 9064 1
+ 51 9030
+ 1 9068
spec 7155 9030 7157
+ 9030 51
+ 1 9071
+ 9047 51
+ 5 9073
= 9074 8
= 9073 1
+ 51 9029
+ 1 9077
spec 7155 9029 7157
+ 9029 51
+ 1 9080
+ 9046 51
+ 5 9082
= 9083 8
= 9082 1
+ 51 9028
+ 9018 9086
+ 653 216
+ 653 1
+ 51 9089
= 9088 9090
+ 7650 8
+ 7650 1
+ 5 9093
= 9092 9094
all 9095
spec 34 9018 1143
spec 9096 51 9097
spec 9091 9028 9098
+ 9028 51
+ 9018 9100
+ 9045 51
+ 653 9102
= 9103 9089
= 9102 1
+ 51 9027
+ 9018 9106
spec 9091 9027 9098
+ 9027 51
+ 9018 9109
+ 9044 51
+ 653 9111
= 9112 9089
= 9111 1
+ 51 9019
+ 9018 9115
spec 9091 9019 9098
+ 9019 51
+ 9018 9118
+ 654 51
+ 653 9120
= 9121 9089
+ 654 1
+ 1 654
= 9123 9124
spec 15 9019 1143
spec 9125 51 9126
refl 9119
law 9128
subst 9122 9118 9115 9127 9129
+ 9044 1
+ 653 9123
= 9131 9132
+ 7650 5
+ 9134 1
= 9135 9092
all 9136
spec 23 9018 1143
spec 9137 9019 9138
spec 9133 51 9139
subst 9114 9119 9116 9130 9140
subst 9114 9116 9106 9117 9141
refl 9110
law 9143
subst 9113 9109 9106 9142 9144
+ 9045 1
+ 653 9131
= 9146 9147
spec 9137 9027 9138
spec 9148 51 9149
subst 9105 9110 9107 9145 9150
subst 9105 9107 9086 9108 9151
refl 9101
law 9153
subst 9104 9100 9086 9152 9154
+ 9046 1
+ 653 9146
= 9156 9157
spec 9137 9028 9138
spec 9158 51 9159
subst 9085 9101 9087 9155 9160
subst 9085 9087 9077 9099 9161
refl 9081
law 9163
subst 9084 9080 9077 9162 9164
+ 9047 1
+ 5 9156
= 9166 9167
spec 22 9029 5634
spec 9168 51 9169
subst 9076 9081 9078 9165 9170
subst 9076 9078 9068 9079 9171
refl 9072
law 9173
subst 9075 9071 9068 9172 9174
+ 9048 1
+ 5 9166
= 9176 9177
spec 22 9030 5634
spec 9178 51 9179
subst 9067 9072 9069 9175 9180
subst 9067 9069 9059 9070 9181
refl 9063
law 9183
subst 9066 9062 9059 9182 9184
+ 9049 1
+ 5 9176
= 9186 9187
spec 22 9031 5634
spec 9188 51 9189
subst 9058 9063 9060 9185 9190
subst 9058 9060 9033 9061 9191
refl 9054
law 9193
subst 9057 9053 9033 9192 9194
+ 9050 1
+ 51 9186
= 9196 9197
spec 7700 9032 7701
spec 9198 51 9199
subst 9052 9054 9034 9195 9200
s 9033
= 1 9051
+ 9033 0
s 9204
+ 9050 0
s 9206
= 9207 193
add0 9033
law 9209
refl 9205
law 9211
subst 9208 9204 9033 9210 9212
addS 9033 0
law 9214
subst 9052 9205 9202 9213 9215
refl 9043
law 9217
subst 9203 9043 9202 9216 9218
= 9040 193
= 9039 1
+ 1 9018
+ 1 9222
+ 51 9223
* 216 9224
+ 5 653
+ 5 9226
+ 51 9227
* 2260 9228
= 9229 1
+ 1 9028
+ 9224 9231
+ 5 9045
+ 9228 9233
= 9234 1
+ 9223 9231
+ 51 9236
+ 9227 9233
+ 51 9238
= 9239 216
= 9238 1
+ 9222 9231
+ 1 9242
+ 9226 9233
+ 5 9244
= 9245 8
= 9244 1
+ 9018 9231
+ 1 9248
+ 653 9233
+ 5 9250
= 9251 8
+ 653 8
+ 5 9089
= 9253 9254
spec 9096 1 9097
spec 9255 9028 9256
refl 9249
law 9258
subst 9252 9248 9030 9257 9259
+ 9226 1
= 9261 9254
spec 22 9018 5634
spec 9262 9231 9263
subst 9247 9249 9031 9260 9264
refl 9243
law 9266
subst 9246 9242 9031 9265 9267
+ 9227 1
+ 5 9261
= 9269 9270
spec 22 9222 5634
spec 9271 9231 9272
subst 9241 9243 9032 9268 9273
refl 9237
law 9275
subst 9240 9236 9032 9274 9276
+ 9228 1
+ 51 9269
= 9278 9279
spec 7700 9223 7701
spec 9280 9231 9281
subst 9235 9237 9033 9277 9282
* 51 9224
* 1 9224
+ 9284 9285
* 51 9228
* 5 9228
+ 9287 9288
= 9289 1
+ 9224 9285
+ 9228 9288
= 9292 9278
= 9288 1
* 1 9223
+ 52 9295
* 5 9227
+ 1831 9297
= 9298 1
+ 1 9295
+ 5 9297
= 9301 8
= 9297 1
* 1 9222
+ 9018 9304
* 5 9226
+ 653 9306
= 9307 9089
* 5 8
+ 653 59
= 9309 9310
spec 73 1 1850
spec 9311 9018 9312
refl 9305
law 9314
subst 9308 9304 9027 9313 9315
spec 9311 9222 9312
subst 9303 9305 9028 9316 9317
refl 9300
law 9319
subst 9302 9295 9028 9318 9320
+ 1 9297
= 9298 9322
refl 9296
law 9324
subst 9323 52 1 1837 9325
subst 9299 9300 9231 9321 9326
spec 1849 9223 1851
subst 9294 9296 9231 9327 9328
refl 9291
law 9330
subst 9293 9285 9231 9329 9331
+ 1 9288
= 9289 9333
= 9287 1
* 51 9223
+ 2401 9336
* 51 9227
+ 2401 9338
= 9339 1
+ 51 9336
+ 51 9338
= 9342 216
= 9338 1
* 51 9222
+ 55 9345
* 51 9226
+ 372 9347
= 9348 1
+ 1 9345
+ 5 9347
= 9351 8
= 9347 1
* 51 9018
+ 55 9354
* 51 653
+ 372 9356
= 9357 1
+ 1 9354
+ 5 9356
= 9360 8
spec 56 9018 1143
refl 9359
law 9363
subst 9361 9354 9018 9362 9364
+ 1 9356
= 9357 9366
refl 9355
law 9368
subst 9367 55 1 2321 9369
subst 9358 9359 9222 9365 9370
spec 7123 1 7124
spec 7122 9018 9372
subst 9353 9355 9222 9371 9373
refl 9350
law 9375
subst 9352 9345 9222 9374 9376
+ 1 9347
= 9348 9378
refl 9346
law 9380
subst 9379 55 1 2321 9381
subst 9349 9350 9223 9377 9382
spec 7122 9222 9372
subst 9344 9346 9223 9383 9384
refl 9341
law 9386
subst 9343 9336 9223 9385 9387
+ 1 9338
= 9339 9389
refl 9337
law 9391
subst 9390 2401 51 2467 9392
subst 9340 9341 9224 9388 9393
spec 7845 9223 7846
subst 9335 9337 9224 9394 9395
refl 9286
law 9397
subst 9334 9284 9224 9396 9398
subst 9290 9291 9232 9332 9399
spec 5847 1 5848
spec 5846 9224 9401
subst 9230 9286 9232 9400 9402
subst 9230 9232 9033 9283 9403
* 216 9035
* 2260 9038
= 9406 5844
= 9038 1
* 216 216
* 2260 2260
= 9410 1
+ 216 9222
spec 7699 9222 8267
* 1 216
+ 7843 9414
* 51 2260
* 5 2260
+ 9416 9417
= 9418 1
+ 216 9414
+ 2260 9417
= 9421 7698
= 9417 1
+ 52 9018
+ 1831 653
+ 1 653
= 9425 9426
refl 9424
law 9428
subst 9427 52 1 1837 9429
spec 1849 1 1851
subst 9423 9424 9222 9430 9431
refl 9420
law 9433
subst 9422 9414 9222 9432 9434
+ 1 9417
= 9418 9436
= 9416 1
+ 2401 372
= 9439 1
+ 51 55
+ 51 372
= 9442 216
refl 9441
law 9444
subst 9443 55 1 2321 9445
+ 1 372
= 9439 9447
refl 7844
law 9449
subst 9448 2401 51 2467 9450
subst 9440 9441 216 9446 9451
spec 7845 1 7846
subst 9438 7844 216 9452 9453
refl 9415
law 9455
subst 9437 7843 216 9454 9456
subst 9419 9420 9412 9435 9457
spec 5846 216 9401
subst 9411 9415 9412 9458 9459
subst 9411 9412 9224 9413 9460
* 216 193
* 2260 6
= 9463 5844
refl 9462
law 9465
subst 9464 193 216 8288 9466
* 1 6
= 9038 9468
refl 9035
law 9470
subst 9469 193 216 8288 9471
subst 9408 9462 9409 9467 9472
subst 9408 9409 9224 9461 9473
refl 9405
law 9475
subst 9407 9035 9224 9474 9476
* 1 9038
= 9039 9478
refl 9036
law 9480
subst 9479 193 216 8288 9481
subst 9221 9405 9225 9477 9482
subst 9221 9225 9033 9404 9483
refl 9037
law 9485
subst 9220 9036 9033 9484 9486
subst 9042 9202 9043 9219 9487
subst 9042 9043 9034 9201 9488
subst 9041 9037 9034 9489 9486
+ 51 216
+ 51 9222
* 9491 9492
+ 51 2260
+ 51 9226
* 9494 9495
= 9496 1
+ 1 9231
+ 51 9498
+ 9492 9499
+ 5 9233
+ 51 9501
+ 9495 9502
= 9503 1
+ 9222 9499
+ 51 9505
+ 9226 9502
+ 51 9507
= 9508 216
= 9507 1
+ 9018 9499
+ 1 9511
+ 653 9502
+ 5 9513
= 9514 8
= 9513 1
+ 9018 9498
+ 51 9517
+ 653 9501
+ 51 9519
= 9520 216
= 9519 1
spec 9255 9231 9256
subst 9522 9249 9031 9260 9523
refl 9518
law 9525
subst 9521 9517 9031 9524 9526
spec 9091 9498 9098
subst 9516 9518 9059 9527 9528
refl 9512
law 9530
subst 9515 9511 9059 9529 9531
spec 9262 9499 9263
subst 9510 9512 9060 9532 9533
subst 9510 9060 9033 9061 9534
refl 9506
law 9536
subst 9509 9505 9033 9535 9537
+ 9495 1
+ 51 9261
= 9539 9540
spec 7700 9222 7701
spec 9541 9499 9542
subst 9504 9506 9034 9538 9543
* 51 9492
* 216 9492
+ 9545 9546
* 51 9495
* 2260 9495
+ 9548 9549
= 9550 1
+ 9492 9546
+ 9495 9549
= 9553 9539
= 9549 1
+ 1 9027
+ 9492 9556
+ 5 9044
+ 9495 9558
= 9559 1
+ 9222 9556
+ 51 9561
+ 9226 9558
+ 51 9563
= 9564 216
= 9563 1
+ 9018 9556
+ 1 9567
+ 653 9558
+ 5 9569
= 9570 8
spec 9255 9027 9256
refl 9568
law 9573
subst 9571 9567 9231 9572 9574
spec 9262 9556 9263
subst 9566 9568 9498 9575 9576
refl 9562
law 9578
subst 9565 9561 9498 9577 9579
spec 9541 9556 9542
subst 9560 9562 9499 9580 9581
* 1 9492
+ 9545 9583
* 5 9495
+ 9548 9585
= 9586 1
+ 9492 9583
+ 9495 9585
= 9589 9539
= 9585 1
+ 52 9304
+ 1831 9306
= 9593 1
+ 1 9304
+ 5 9306
= 9596 8
refl 9595
law 9598
subst 9597 9304 9027 9313 9599
+ 1 9306
= 9593 9601
refl 9592
law 9603
subst 9602 52 1 1837 9604
subst 9594 9595 9556 9600 9605
spec 1849 9222 1851
subst 9591 9592 9556 9606 9607
refl 9588
law 9609
subst 9590 9583 9556 9608 9610
+ 1 9585
= 9586 9612
= 9548 1
+ 2401 9345
+ 2401 9347
= 9616 1
+ 51 9345
+ 51 9347
= 9619 216
refl 9618
law 9621
subst 9620 9345 9222 9374 9622
= 9616 9378
refl 9615
law 9625
subst 9624 2401 51 2467 9626
subst 9617 9618 9492 9623 9627
spec 7845 9222 7846
subst 9614 9615 9492 9628 9629
refl 9584
law 9631
subst 9613 9545 9492 9630 9632
subst 9587 9588 9557 9611 9633
spec 5846 9492 9401
subst 9555 9584 9557 9634 9635
subst 9555 9557 9499 9582 9636
refl 9552
law 9638
subst 9554 9546 9499 9637 9639
+ 1 9549
= 9550 9641
refl 9547
law 9643
subst 9642 9545 9492 9630 9644
subst 9551 9552 9500 9640 9645
* 9494 1
+ 55 5844
= 9647 9648
spec 5847 216 5848
spec 9649 9492 9650
subst 9497 9547 9500 9646 9651
subst 9497 9500 9034 9544 9652
* 193 1
s 9654
* 9491 9655
* 9494 9024
= 9657 9647
= 9024 1
+ 9222 51
+ 9226 51
= 9661 1
+ 51 9018
+ 1 9663
spec 7155 9018 7157
+ 9018 51
+ 1 9666
+ 653 51
+ 5 9668
= 9669 8
= 9089 9426
spec 15 9018 1143
spec 9671 51 9672
refl 9667
law 9674
subst 9670 9666 9663 9673 9675
spec 9262 51 9263
subst 9662 9667 9664 9676 9677
subst 9662 9664 9492 9665 9678
s 9222
= 1 9661
+ 9222 0
s 9682
+ 9226 0
s 9684
= 9685 193
add0 9222
law 9687
refl 9683
law 9689
subst 9686 9682 9222 9688 9690
addS 9222 0
law 9692
subst 9662 9683 9680 9691 9693
refl 9660
law 9695
subst 9681 9660 9680 9694 9696
= 9024 193
= 9023 1
* 216 1
* 2260 5
= 9701 1
+ 55 9018
+ 372 653
= 9704 9426
refl 9703
law 9706
subst 9705 55 1 2321 9707
spec 5846 1 9401
subst 9702 9703 9222 9708 9709
= 9023 64
refl 9654
law 9712
subst 9711 193 216 8288 9713
subst 9699 9700 9222 9710 9714
refl 9655
law 9716
subst 9698 9654 9222 9715 9717
subst 9659 9680 9660 9697 9718
subst 9659 9660 9492 9679 9719
refl 9656
law 9721
subst 9658 9655 9492 9720 9722
* 1 9024
= 9025 9724
s 193
= 3241 1
+ 216 51
+ 2260 51
= 9729 1
+ 51 2494
+ 51 2265
= 9732 216
refl 9731
law 9734
subst 9733 2494 216 8272 9735
spec 7699 51 8267
subst 9730 9731 9491 9736 9737
s 216
= 1 9729
+ 216 0
s 9741
+ 2260 0
s 9743
= 9744 193
add0 216
law 9746
refl 9742
law 9748
subst 9745 9741 216 9747 9749
addS 216 0
law 9751
subst 9730 9742 9739 9750 9752
refl 9728
law 9754
subst 9740 9728 9739 9753 9755
= 3241 193
refl 9726
law 9758
subst 9757 193 216 8288 9759
subst 9727 9739 9728 9756 9760
subst 9727 9728 9491 9738 9761
* 9726 9655
refl 9763
law 9764
subst 9725 9726 9491 9762 9765
subst 9026 9656 9493 9723 9766
subst 9026 9493 9034 9653 9767
subst 9026 9034 9037 9490 9768
subst 9021 193 5 9022 9769
mp 9014 9015 9770
intro 9771
mp 9011 1143 9772
intro 9773
gen 9774
mp 196 9004 9775
intro 9776
dne 9777
intro 9778
gen 9779
mp 661 9002 9780
intro 9781
spec 198 1 1143
imp 597 1751
spec 189 0 1143
spec 9784 1 9785
mp 597 9786 1143
subst 2035 1 0 1143 1172
mp 1750 9787 9788
intro 9789
mp 192 9783 9790
intro 9791
gen 9792
mp 652 9782 9793
intro 9794
= 8 222
imp 9796 89
all 9797
imp 9798 89
imp 9799 636
imp 597 9800
all 9801
imp 9802 640
imp 9803 89
imp 9804 89
imp 597 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 648 9810
all 9811
= 8 0
imp 9813 89
all 9814
imp 9815 89
imp 9816 636
imp 597 9817
all 9818
imp 9819 200
imp 9820 89
imp 9821 89
imp 597 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
ind 648
= 59 168
imp 9829 89
all 9830
imp 9831 89
imp 9816 9832
imp 597 9833
all 9834
imp 102 89
imp 9835 9836
imp 9837 89
imp 9838 89
imp 220 9839
imp 9840 89
spec 9825 193 1143
mp 220 1143 8228
= 216 0
imp 9844 89
all 9845
imp 9846 89
spec 181 0 1143
imp 108 597
imp 593 9849
all 9850
spec 125 51 1143
spec 9851 1 9852
spec 9850 0 9853
mp 597 9854 1143
mp 9816 9855 1143
mp 9847 9848 9856
intro 9857
dne 9858
intro 9859
intro 9860
gen 9861
mp 9835 1143 9862
mp 102 9863 4980
intro 9864
mp 9838 9843 9865
intro 9866
mp 9841 9842 9867
intro 9868
mp 9827 9828 9869
= 8 283
imp 9871 89
all 9872
imp 9873 89
imp 9874 636
imp 597 9875
all 9876
imp 853 89
imp 9877 9878
imp 9879 89
imp 9880 89
imp 597 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
* 5 168
= 216 9887
imp 9888 89
all 9889
imp 9890 89
* 17 222
= 59 9892
imp 9893 89
all 9894
imp 9895 89
imp 9799 9896
imp 597 9897
all 9898
= 113 9887
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9899 9904
imp 9905 89
imp 9906 89
imp 9891 9907
imp 9908 89
spec 9884 9468 1143
= 216 168
imp 9911 89
all 9912
imp 9913 89
spec 604 1 1143
spec 603 6 9915
mp 597 9916 1143
spec 220 5 1143
mp 9914 9917 9918
mp 9891 1143 9919
= 1 168
imp 9921 89
= 70 112
imp 9923 89
all 9924
imp 9925 89
= 70 148
imp 9927 89
all 9928
imp 9929 89
imp 9926 9930
spec 617 1 1143
spec 616 5 9932
spec 9931 168 9933
imp 677 725
imp 597 9935
spec 9936 1 1143
mp 597 9937 1143
spec 619 17 7532
spec 209 168 7530
mp 9799 9940 1143
mp 9922 9941 1143
mp 226 9939 9942
mp 632 9938 9943
mp 636 9934 9944
mp 9896 1143 9945
intro 9946
= 64 9887
spec 9894 5 1143
= 7653 9892
subst 2035 1 168 1143 1172
* 1 222
= 227 9952
spec 66 168 1143
spec 9953 5 9954
subst 9950 168 1 9951 9955
mp 9948 9949 9956
intro 9957
mp 9896 1143 9958
intro 9959
mp 9922 9947 9960
intro 9961
dne 9962
intro 9963
intro 9964
gen 9965
mp 9899 1143 9966
= 8 9887
imp 9968 89
all 9969
imp 9970 89
spec 4127 1 4128
spec 5158 9468 9972
mp 121 9973 1143
spec 627 1 1143
spec 626 6 9975
mp 9914 9976 9918
mp 9971 9974 9977
mp 9903 9967 9978
intro 9979
mp 9906 9920 9980
intro 9981
mp 9909 9910 9982
intro 9983
intro 9984
mp 121 1143 1143
intro 9986
intro 9987
mp 641 1143 9988
intro 9989
dne 9990
mp 121 9985 9991
intro 9992
mp 639 1143 1143
intro 9994
intro 9995
mp 641 1143 9996
intro 9997
dne 9998
mp 639 9993 9999
intro 10000
mp 642 1143 1143
intro 10002
intro 10003
mp 644 1143 10004
intro 10005
dne 10006
mp 642 10001 10007
intro 10008
mp 644 1143 4307
intro 10010
dne 10011
mp 597 10009 10012
intro 10013
mp 645 10014 1143
mp 9886 1143 10015
intro 10016
gen 10017
mp 647 1143 10018
intro 10019
dne 10020
intro 10021
gen 10022
mp 9812 9870 10023
gen 10024
mp 650 9795 10025
intro 10026
+ 2025 1
= 10028 69
imp 10029 89
all 10030
imp 10031 89
= 25 2025
imp 10033 89
all 10034
imp 10035 89
= 113 1417
imp 10037 89
all 10038
imp 10039 89
+ 1417 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
imp 10045 121
imp 10040 10046
spec 5159 1831 5160
spec 10047 59 10048
= 5 1831
imp 3219 121
spec 110 5 1143
spec 10051 1831 10052
= 1 2025
refl 1831
law 10055
subst 10054 1831 5 5709 10056
mp 10050 10053 10057
mp 10036 10049 10058
= 10041 148
imp 10060 89
all 10061
imp 10062 89
imp 597 10063
imp 1925 10064
= 147 6527
imp 10066 89
all 10067
imp 10068 89
imp 108 10069
imp 1698 10070
all 10071
= 1557 112
imp 10073 89
all 10074
imp 10075 89
* 285 17
+ 10077 1
= 10078 148
imp 10079 89
all 10080
imp 10081 89
imp 108 10082
imp 10076 10083
all 10084
all 10085
spec 157 5 1143
spec 10086 5 10087
spec 10072 51 10088
spec 10065 1 10089
mp 1911 10090 4340
mp 597 10091 1143
mp 10032 10059 10092
intro 10093
gen 10094
gen 10095
mp 628 10027 10096
intro 10097
+ 1451 1
= 10099 2265
imp 10100 89
all 10101
imp 10102 89
= 6398 18
imp 10104 89
all 10105
imp 10106 89
imp 10107 5156
all 10108
spec 166 5 1143
spec 10109 1 10110
spec 164 51 10111
= 169 2265
imp 10113 89
all 10114
imp 10115 89
= 10099 168
imp 10117 89
all 10118
imp 10119 89
+ 1456 1
= 10121 222
imp 10122 89
all 10123
imp 10124 89
= 10121 5
imp 10126 89
all 10127
imp 10128 89
imp 2526 10129
imp 10125 10130
+ 5856 1
= 10132 17
imp 10133 89
all 10134
imp 10135 89
= 10132 5
imp 10137 89
all 10138
imp 10139 89
imp 108 10140
imp 10136 10141
all 10142
spec 125 2265 1143
spec 10143 6 10144
spec 10131 2494 10145
= 2265 6
imp 2270 10129
spec 110 2265 1143
spec 10148 6 10149
refl 6
law 10151
subst 9921 6 2260 2285 10152
subst 2270 2260 6 10153 2268
mp 10147 10150 10154
mp 10120 10146 10155
= 7 2265
imp 10157 89
all 10158
imp 10159 89
= 417 168
imp 10161 89
all 10162
imp 10163 89
imp 186 2526
imp 10164 10165
spec 2539 193 2540
spec 10166 2494 10167
mp 173 10168 1143
= 193 2494
imp 8270 186
spec 110 193 1143
spec 10171 2494 10172
subst 8273 2494 216 8272 8286
subst 8270 216 2494 10174 8288
mp 10170 10173 10175
mp 10160 10169 10176
mp 10116 10156 10177
mp 10103 10112 10178
intro 10179
gen 10180
gen 10181
mp 621 10098 10182
intro 10183
= 1400 662
imp 10185 89
all 10186
imp 10187 89
* 112 64
= 10189 69
spec 10186 64 1143
* 127 6332
= 10192 1
* 606 5
* 6527 17
= 10195 7653
refl 10194
law 10197
subst 10196 606 17 1143 10198
= 1 10195
spec 7028 1 7029
spec 6562 5 10201
subst 10200 10194 10189 10202 10198
subst 10193 10194 69 10199 10203
mp 10190 10191 10204
intro 10205
mp 10188 1143 10206
intro 10207
gen 10208
mp 609 1143 10209
intro 10210
dne 10211
intro 10212
gen 10213
gen 10214
gen 10215
mp 618 10184 10216
intro 10217
+ 2401 1
= 10219 69
imp 10220 89
all 10221
imp 10222 89
= 216 2401
imp 10224 89
all 10225
imp 10226 89
= 10219 5
imp 10228 89
all 10229
imp 10230 89
imp 10231 597
imp 10227 10232
spec 9851 2401 9852
spec 10233 59 10234
= 51 2401
imp 1941 597
spec 110 51 1143
spec 10237 2401 10238
= 1 2401
refl 2401
law 10241
subst 10240 2401 51 2467 10242
mp 10236 10239 10243
mp 10227 10235 10244
= 10219 148
imp 10246 89
all 10247
imp 10248 89
imp 597 10249
imp 787 10250
= 5214 6527
imp 10252 89
all 10253
imp 10254 89
imp 108 10255
imp 673 10256
all 10257
spec 5229 5 5230
spec 10258 51 10259
spec 10251 1 10260
mp 593 10261 1143
mp 597 10262 1143
mp 10223 10245 10263
intro 10264
intro 10265
gen 10266
gen 10267
mp 605 10218 10268
intro 10269
= 284 1193
imp 10271 89
all 10272
imp 10273 89
+ 1198 127
= 17 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10274 10280
imp 10281 89
imp 10282 89
imp 1190 10283
imp 10284 89
imp 10285 89
imp 386 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 1218 104
imp 10294 10295
all 10296
all 10297
imp 587 10298
all 10299
imp 512 413
all 10301
all 10302
= 284 373
imp 10304 89
all 10305
imp 10306 89
+ 378 127
= 17 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 10303 10316
imp 10317 89
imp 10318 89
imp 386 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10303 544
imp 10328 89
imp 10329 89
imp 386 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 104
imp 10327 10339
all 10340
all 10341
ind 587
imp 512 466
all 10344
all 10345
imp 10346 544
imp 10347 89
imp 10348 89
imp 386 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 556
spec 558 17 1143
spec 10358 1 10359
mp 10338 10360 1143
subst 2035 1 51 10361 1172
spec 10358 5 10359
mp 10327 10363 1143
subst 3219 51 1 10362 10364
intro 10365
intro 10366
gen 10367
gen 10368
mp 10342 10343 10369
= 17 1269
imp 10371 89
imp 1268 10372
imp 10373 89
imp 10374 89
all 10375
= 417 2605
imp 10377 89
all 10378
imp 10379 89
+ 2610 112
= 17 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 89
imp 2599 10389
imp 10390 89
imp 10391 89
imp 386 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 4159 1308
all 10401
all 10402
= 417 4142
imp 10404 89
all 10405
imp 10406 89
+ 4147 112
= 17 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10407 10413
imp 10414 89
imp 10415 89
imp 10403 10416
imp 10417 89
imp 10418 89
imp 386 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 1325
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10400 10432
imp 392 1308
all 10434
all 10435
imp 10436 434
imp 10437 89
imp 10438 89
imp 386 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 449 2768
all 10448
all 10449
imp 10450 485
imp 10451 89
imp 10452 89
imp 386 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
= 5 5853
imp 10462 89
imp 10461 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10447 10468
all 10469
spec 507 112 1143
spec 10470 17 10471
spec 10433 5 10472
mp 10294 10473 1143
= 17 1323
imp 10475 89
imp 10427 10476
imp 10477 89
imp 10478 89
all 10479
= 284 2605
imp 10481 89
all 10482
imp 10483 89
+ 2610 127
= 17 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 10492 89
imp 2599 10493
imp 10494 89
imp 10495 89
imp 386 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 2671 89
imp 2719 10505
imp 10506 89
imp 10507 89
imp 386 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 3018 2768
all 10517
all 10518
* 2592 5
s 10520
= 417 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 112
= 17 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 89
imp 10519 10535
imp 10536 89
imp 10537 89
imp 386 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 10463
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10516 10551
imp 392 2768
all 10553
all 10554
imp 10555 434
imp 10556 89
imp 10557 89
imp 386 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
* 5 3056
s 10567
+ 10568 1
= 10569 399
imp 10570 89
all 10571
imp 10572 89
+ 404 10567
= 127 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 264 10581
imp 449 10582
all 10583
all 10584
imp 10585 485
imp 10586 89
imp 10587 89
imp 386 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 5 8427
imp 10597 89
imp 10596 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10566 10603
all 10604
spec 507 127 1143
spec 10605 112 10606
spec 10552 5 10607
mp 10504 10608 1143
= 112 17
= 5536 1
mp 10475 1143 1143
intro 10612
intro 10613
mp 10477 1143 10614
intro 10615
dne 10616
subst 2216 17 1323 10617 2218
= 5536 5853
= 284 4142
imp 10620 89
all 10621
imp 10622 89
+ 4147 127
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 10403 10632
imp 10633 89
imp 10634 89
imp 386 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
= 2039 10521
imp 10644 89
all 10645
imp 10646 89
+ 10526 285
= 17 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 89
imp 10519 10656
imp 10657 89
imp 10658 89
imp 386 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10546 3219
imp 10667 10668
= 169 2752
imp 10670 89
all 10671
imp 10672 89
imp 10673 10582
all 10674
all 10675
* 2672 5
s 10677
= 284 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 127
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 89
imp 10676 10692
imp 10693 89
imp 10694 89
imp 386 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
= 417 10678
imp 10704 89
all 10705
imp 10706 89
+ 10683 112
= 17 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 89
imp 10676 10716
imp 10717 89
imp 10718 89
imp 386 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 104
imp 10703 10728
all 10729
spec 10730 5 1143
spec 10669 1 10731
= 112 1020
imp 10733 89
imp 10643 10734
mp 10643 1143 1143
intro 10736
intro 10737
mp 10735 1143 10738
intro 10739
dne 10740
mp 10643 10732 10741
mp 10427 1143 1143
intro 10743
intro 10744
mp 10477 1143 10745
intro 10746
dne 10747
mp 10427 10742 10748
refl 1020
law 10750
subst 10619 5 1 10749 10751
subst 10611 1323 17 10618 10752
mp 10733 1143 1143
intro 10754
intro 10755
mp 10735 1143 10756
intro 10757
dne 10758
subst 1659 1020 17 10753 10759
mp 10610 1143 10760
intro 10761
gen 10762
mp 10480 10609 10763
intro 10764
dne 10765
mp 37 1143 10766
intro 10767
gen 10768
mp 10376 10474 10769
intro 10770
dne 10771
intro 10772
intro 10773
gen 10774
gen 10775
intro 10776
gen 10777
mp 10300 10370 10778
gen 10779
mp 589 10270 10780
intro 10781
= 5 51
= 17 51
= 284 2885
imp 10785 89
all 10786
imp 10787 89
+ 2890 127
= 112 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10788 10794
imp 10795 89
= 112 1
imp 2898 10797
imp 10796 10798
= 169 2847
imp 10800 89
all 10801
imp 10802 89
+ 2852 17
= 127 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10803 10809
imp 10810 89
= 7 2847
imp 10812 89
all 10813
imp 10814 89
+ 2852 5
= 127 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10815 10821
imp 10822 89
imp 10823 104
imp 10811 10824
all 10825
= 387 343
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 341 10831
imp 10832 89
= 387 355
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 354 10838
imp 10839 89
imp 10840 104
imp 10833 10841
all 10842
all 10843
all 10844
spec 368 5 1143
spec 10845 1 10846
spec 366 0 10847
spec 10826 17 10848
spec 10799 51 10849
mp 543 10850 1143
mp 386 10851 1143
intro 10852
mp 543 1143 1143
intro 10854
intro 10855
mp 545 1143 10856
intro 10857
dne 10858
mp 543 10853 10859
intro 10860
mp 531 1143 1143
intro 10862
intro 10863
mp 545 1143 10864
intro 10865
dne 10866
mp 531 10861 10867
intro 10868
mp 546 1143 1143
intro 10870
intro 10871
mp 548 1143 10872
intro 10873
dne 10874
mp 546 10869 10875
intro 10876
mp 548 1143 3542
intro 10878
dne 10879
mp 386 10877 10880
intro 10881
mp 549 10882 1143
mp 10784 1143 10883
intro 10884
gen 10885
mp 551 1143 10886
intro 10887
dne 10888
mp 10783 1143 10889
intro 10890
gen 10891
mp 554 1143 10892
intro 10893
dne 10894
intro 10895
gen 10896
gen 10897
mp 559 10782 10898
intro 10899
imp 10376 89
= 112 1323
imp 10902 89
imp 10427 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
s 8873
= 7 10909
imp 10910 89
all 10911
imp 10912 89
* 1 10909
+ 10914 5
= 112 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10913 10920
imp 10921 89
imp 10922 89
all 10923
imp 2816 89
all 10925
imp 10926 89
all 10927
spec 274 5 1143
spec 10928 1 10929
spec 272 112 10930
= 127 5853
imp 10932 89
imp 10546 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
spec 10936 1 1143
= 127 379
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 377 10944
imp 10945 89
= 387 257
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 246 10951
imp 10952 89
= 387 1230
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 1229 10958
imp 10959 89
imp 10953 10960
imp 1222 10961
all 10962
all 10963
= 169 1243
imp 10965 89
all 10966
imp 10967 89
+ 1248 17
= 127 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 10964 10977
imp 10978 89
imp 10979 89
imp 10946 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
spec 10425 17 1143
= 371 2885
imp 10987 89
all 10988
imp 10989 89
+ 2890 51
= 112 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
* 397 127
s 10999
= 453 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 451
= 285 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
imp 963 11013
imp 449 11014
all 11015
all 11016
imp 11017 10923
imp 11018 89
imp 11019 89
imp 10998 11020
imp 11021 89
spec 10983 5 1143
mp 10998 1143 1143
= 417 2592
imp 11025 89
all 11026
imp 11027 89
* 2929 285
s 11029
= 1225 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 1223
= 387 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
imp 3652 11043
imp 11028 11044
* 397 387
s 11046
= 1295 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 1293
= 393 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
imp 820 11060
imp 2676 11061
all 11062
spec 11063 5 1143
spec 11045 1 11064
= 1723 1183
imp 11066 89
all 11067
imp 11068 89
imp 3893 2526
imp 4186 11070
spec 2539 387 2540
spec 11071 388 11072
mp 449 11073 1143
spec 102 387 1143
mp 11069 11074 11075
mp 1187 11065 11076
mp 963 11077 1143
intro 11078
intro 11079
gen 11080
gen 11081
mp 11017 1143 11082
mp 10922 11083 1143
intro 11084
mp 11019 11024 11085
intro 11086
mp 11022 11023 11087
intro 11088
mp 10985 10986 11089
intro 11090
mp 10427 1143 11091
* 1191 17
s 11093
= 515 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 513
= 112 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
= 284 11094
imp 11108 89
all 11109
imp 11110 89
+ 11099 127
= 112 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
* 2603 112
s 11120
= 2039 11121
imp 11122 89
all 11123
imp 11124 89
* 1 11121
+ 11126 285
= 127 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11125 11132
imp 11133 89
= 7 11121
imp 11135 89
all 11136
imp 11137 89
+ 11126 5
= 127 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11138 11144
imp 11145 89
imp 11146 1659
imp 11134 11147
* 2656 127
s 11149
= 169 11150
imp 11151 89
all 11152
imp 11153 89
* 1 11150
+ 11155 17
= 285 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11154 11161
imp 11162 89
= 7 11150
imp 11164 89
all 11165
imp 11166 89
+ 11155 5
= 285 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
imp 11175 104
imp 11163 11176
all 11177
imp 3652 104
imp 3640 11179
all 11180
all 11181
= 393 343
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 341 11187
imp 11188 89
= 393 355
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 354 11194
imp 11195 89
imp 11196 104
imp 11189 11197
all 11198
all 11199
all 11200
spec 368 17 1143
spec 11201 5 11202
spec 11182 283 11203
spec 11178 112 11204
spec 11148 1323 11205
mp 11119 11206 1143
= 2039 286
imp 11208 89
all 11209
imp 11210 89
= 4140 388
imp 11212 89
all 11213
imp 11214 89
* 388 112
s 11216
= 7 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 5
= 127 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
= 396 11121
imp 11231 89
all 11232
imp 11233 89
+ 11126 394
= 127 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11230 11242
imp 11215 11243
imp 1187 11014
all 11245
spec 11246 127 1143
spec 11244 1 11247
spec 92 283 1143
mp 11211 11248 11249
mp 10922 11250 1143
mp 11107 11207 11251
mp 10902 11092 11252
intro 11253
mp 10905 10939 11254
intro 11255
mp 10938 1143 11256
intro 11257
gen 11258
mp 10924 10931 11259
intro 11260
dne 11261
intro 11262
mp 433 1143 1143
intro 11264
intro 11265
mp 435 1143 11266
intro 11267
dne 11268
mp 433 11263 11269
intro 11270
mp 416 1143 1143
intro 11272
intro 11273
mp 435 1143 11274
intro 11275
dne 11276
mp 416 11271 11277
intro 11278
mp 436 1143 1143
intro 11280
intro 11281
mp 438 1143 11282
intro 11283
dne 11284
mp 436 11279 11285
intro 11286
mp 438 1143 3542
intro 11288
dne 11289
mp 386 11287 11290
intro 11291
mp 439 11292 1143
mp 10908 1143 11293
intro 11294
gen 11295
mp 441 1143 11296
intro 11297
dne 11298
mp 10901 1143 11299
intro 11300
gen 11301
mp 444 1143 11302
intro 11303
dne 11304
intro 11305
gen 11306
gen 11307
gen 11308
mp 508 10900 11309
intro 11310
+ 764 5
= 11312 285
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 354 11317
imp 11318 89
+ 764 17
= 11320 285
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 341 11325
imp 11326 89
+ 5255 112
= 11328 387
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 5074 11333
imp 11334 89
= 7 4419
imp 11336 89
all 11337
imp 11338 89
+ 5255 5
= 11340 387
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11339 11345
imp 11346 89
imp 11347 3219
imp 11335 11348
+ 5267 17
= 11350 393
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 4458 11355
imp 11356 89
= 7 4454
imp 11358 89
all 11359
imp 11360 89
+ 5267 5
= 11362 393
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11369 104
imp 11357 11370
all 11371
= 310 450
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 309 11377
imp 11378 89
= 228 450
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 226 11384
imp 11385 89
imp 11386 104
imp 11379 11387
all 11388
all 11389
spec 329 127 1143
spec 11390 241 11391
spec 11372 5 11392
spec 11349 1 11393
+ 4424 5
= 387 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11339 11400
imp 11401 89
imp 11402 11347
+ 5289 5
= 11404 393
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 811 11409
imp 11410 89
imp 820 11411
all 11412
= 450 257
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 246 11418
imp 11419 89
= 248 450
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 246 11425
imp 11426 89
imp 11420 11427
all 11428
all 11429
spec 334 127 1143
spec 11430 112 11431
spec 11413 17 11432
spec 11403 5 11433
mp 350 11434 1143
mp 11327 11394 11435
spec 11403 1 11433
mp 362 11437 1143
mp 11319 11436 11438
intro 11439
intro 11440
gen 11441
gen 11442
gen 11443
gen 11444
gen 11445
mp 369 11311 11446
intro 11447
mp 246 1143 1143
intro 11449
intro 11450
mp 263 1143 11451
intro 11452
dne 11453
mp 246 1143 11454
spec 11322 1 1143
+ 5093 17
= 11457 1
= 11457 42
= 764 342
spec 66 242 1143
spec 11460 1 11461
refl 248
law 11463
subst 11459 247 256 11462 11464
subst 11458 257 127 5013 11465
mp 249 11456 11466
intro 11467
mp 11324 1143 11468
intro 11469
gen 11470
mp 260 5003 11471
intro 11472
dne 11473
mp 252 11455 11474
intro 11475
intro 11476
gen 11477
gen 11478
gen 11479
gen 11480
mp 335 11448 11481
intro 11482
imp 296 89
all 11484
+ 291 17
= 292 11486
= 1398 1452
= 127 112
imp 11488 11489
= 5857 13
= 285 5
imp 11491 11492
all 11493
spec 46 112 1143
spec 11494 17 11495
spec 11490 291 11496
+ 8873 127
= 11498 1
= 387 1
+ 8416 112
+ 8873 112
= 11501 11502
imp 632 3219
imp 121 11504
spec 214 5 1143
spec 11505 1 11506
= 417 286
imp 11508 89
all 11509
imp 11510 89
= 284 388
imp 11512 89
all 11513
imp 11514 89
+ 470 112
= 11516 387
+ 8416 127
= 11518 387
imp 11519 204
imp 11517 11520
imp 11515 11521
= 2039 1183
imp 11523 89
all 11524
imp 11525 89
+ 1242 127
= 11527 393
* 388 1
+ 11529 285
= 11530 393
imp 11531 204
imp 11528 11532
imp 11526 11533
all 11534
= 4140 2592
imp 11536 89
all 11537
imp 11538 89
+ 4141 285
= 11540 450
* 1183 1
+ 11542 17
= 11543 450
imp 11544 204
imp 11541 11545
imp 11539 11546
all 11547
all 11548
= 284 2672
imp 11550 89
all 11551
imp 11552 89
+ 10520 112
= 11554 939
* 2592 1
+ 11556 17
= 11557 939
imp 11558 204
imp 11555 11559
imp 11553 11560
all 11561
all 11562
all 11563
= 292 1292
= 295 1292
imp 11566 204
imp 11565 11567
imp 290 11568
all 11569
all 11570
all 11571
all 11572
spec 304 285 1143
spec 11573 127 11574
spec 11564 17 11575
spec 11549 112 11576
spec 11535 1 11577
spec 11522 5 11578
mp 11511 11579 1143
mp 296 11580 1143
mp 293 11581 1143
mp 108 11507 11582
= 2039 388
imp 11584 89
all 11585
imp 11586 89
= 11498 387
= 11501 387
imp 11589 632
imp 11588 11590
imp 11587 11591
= 4140 1183
imp 11593 89
all 11594
imp 11595 89
+ 1242 285
= 11597 393
+ 11529 127
= 11599 393
imp 11600 204
imp 11598 11601
imp 11596 11602
all 11603
= 3289 2592
imp 11605 89
all 11606
imp 11607 89
+ 4141 387
= 11609 450
imp 11610 11545
imp 11608 11611
all 11612
all 11613
spec 11564 112 11575
spec 11614 17 11615
spec 11604 5 11616
spec 11592 1 11617
mp 290 11618 1143
mp 293 11619 1143
mp 296 11620 1143
mp 204 11583 11621
subst 1985 5 1 11622 1987
subst 2035 1 5 11623 1172
refl 11486
law 11625
subst 11503 5 1 11624 11626
= 1 11516
refl 295
law 11629
subst 11628 295 285 1143 11630
subst 11500 295 11486 11627 11631
subst 11499 285 11486 11632 1143
mp 11487 11497 11633
mp 10610 1143 11634
intro 11635
gen 11636
mp 11485 1143 11637
intro 11638
dne 11639
mp 37 1143 11640
intro 11641
gen 11642
mp 313 1143 11643
intro 11644
dne 11645
intro 11646
mp 321 1143 1143
intro 11648
intro 11649
mp 323 1143 11650
intro 11651
dne 11652
mp 321 11647 11653
intro 11654
mp 226 1143 1143
intro 11656
intro 11657
mp 323 1143 11658
intro 11659
dne 11660
mp 226 11655 11661
intro 11662
mp 324 11663 1143
intro 11664
mp 314 1143 1143
intro 11666
intro 11667
mp 316 1143 11668
intro 11669
dne 11670
mp 314 11665 11671
intro 11672
mp 309 1143 1143
intro 11674
intro 11675
mp 316 1143 11676
intro 11677
dne 11678
mp 309 11673 11679
intro 11680
mp 317 11681 1143
intro 11682
intro 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 330 11483 11688
intro 11689
s 11498
+ 11691 1
= 11692 11498
imp 11693 89
all 11694
imp 11695 89
spec 181 292 1143
+ 11516 1
= 11698 11498
imp 11699 89
all 11700
imp 11701 89
= 11692 11516
imp 11703 89
all 11704
imp 11705 89
+ 11216 285
s 11707
+ 11708 1
* 388 17
+ 11710 127
= 11709 11711
imp 11712 89
all 11713
imp 11714 89
+ 11711 1
= 11716 5
imp 11717 89
all 11718
imp 11719 89
= 11709 5
imp 11721 89
all 11722
imp 11723 89
imp 11720 11724
imp 11715 11725
* 1183 127
+ 11727 387
s 11728
+ 11729 1
= 11730 17
imp 11731 89
all 11732
imp 11733 89
= 11730 5
imp 11735 89
all 11736
imp 11737 89
imp 108 11738
imp 11734 11739
all 11740
s 292
spec 125 11742 1143
spec 11741 295 11743
spec 11726 292 11744
+ 8873 286
+ 11746 1
= 11747 11516
imp 11748 89
all 11749
imp 11750 89
= 11692 11746
imp 11752 89
all 11753
imp 11754 89
+ 11216 388
= 11709 11756
imp 11757 89
all 11758
imp 11759 89
+ 11756 1
= 11761 5
imp 11762 89
all 11763
imp 11764 89
imp 11765 11724
imp 11760 11766
+ 291 283
spec 11741 11768 11743
spec 11767 295 11769
+ 8873 283
+ 11771 1
= 11772 11746
imp 11773 89
all 11774
imp 11775 89
= 11692 11771
imp 11777 89
all 11778
imp 11779 89
+ 11216 286
= 11709 11781
imp 11782 89
all 11783
imp 11784 89
+ 11781 1
= 11786 5
imp 11787 89
all 11788
imp 11789 89
imp 11790 11724
imp 11785 11791
+ 291 222
spec 11741 11793 11743
spec 11792 11768 11794
= 11742 11793
= 11691 1
imp 11797 11724
spec 110 11742 1143
spec 11798 11793 11799
= 1 11771
addS 291 112
law 11802
refl 11793
law 11804
subst 11801 11793 11742 11803 11805
mp 11796 11800 11806
mp 11780 11795 11807
+ 8873 1
= 11809 8873
imp 11810 89
all 11811
imp 11812 89
+ 11216 1
= 11814 11216
imp 11815 89
all 11816
imp 11817 89
= 2039 5
imp 11819 89
all 11820
imp 11821 89
+ 11216 5
= 11786 11823
imp 11824 89
all 11825
imp 11826 89
imp 11822 11827
imp 11818 11828
+ 11727 1
= 11830 11727
imp 11831 89
all 11832
imp 11833 89
+ 11727 17
+ 11835 1
+ 11727 5
= 11836 11837
imp 11838 89
all 11839
imp 11840 89
imp 108 11841
imp 11834 11842
all 11843
+ 3403 1
= 11845 112
imp 11846 89
all 11847
imp 11848 89
+ 3403 17
+ 11850 1
= 11851 135
imp 11852 89
all 11853
imp 11854 89
imp 108 11855
imp 11849 11856
all 11857
all 11858
spec 144 291 1143
spec 11859 291 11860
spec 11844 222 11861
spec 11829 283 11862
spec 92 291 1143
mp 11813 11863 11864
mp 290 11865 1143
mp 11776 11808 11866
mp 11755 11770 11867
+ 470 1
= 11869 11516
imp 11870 89
all 11871
imp 11872 89
= 11747 470
imp 11874 89
all 11875
imp 11876 89
= 11761 11710
imp 11878 89
all 11879
imp 11880 89
+ 11710 1
= 11882 5
imp 11883 89
all 11884
imp 11885 89
imp 11886 11765
imp 11881 11887
+ 11727 1183
+ 11889 1
= 11890 17
imp 11891 89
all 11892
imp 11893 89
= 11890 5
imp 11895 89
all 11896
imp 11897 89
imp 108 11898
imp 11894 11899
all 11900
spec 125 11768 1143
spec 11901 294 11902
spec 11888 295 11903
* 286 168
+ 11905 1
= 11906 470
imp 11907 89
all 11908
imp 11909 89
= 11747 11905
imp 11911 89
all 11912
imp 11913 89
* 388 222
= 11761 11915
imp 11916 89
all 11917
imp 11918 89
+ 11915 1
= 11920 5
imp 11921 89
all 11922
imp 11923 89
imp 11924 11765
imp 11919 11925
* 283 6
spec 11901 11927 11902
spec 11926 294 11928
= 11768 11927
= 11746 1
imp 11931 11765
spec 110 11768 1143
spec 11932 11927 11933
= 1 11905
mulS 283 5
law 11936
refl 11927
law 11938
subst 11935 11927 11768 11937 11939
mp 11930 11934 11940
mp 11914 11929 11941
= 11920 1242
imp 11943 89
all 11944
imp 11945 89
imp 2526 11946
imp 11215 11947
= 3289 1183
imp 11949 89
all 11950
imp 11951 89
* 1183 17
+ 11953 1
= 11954 4141
imp 11955 89
all 11956
imp 11957 89
imp 108 11958
imp 11952 11959
all 11960
= 3302 112
imp 11962 89
all 11963
imp 11964 89
* 2592 17
+ 11966 1
= 11967 148
imp 11968 89
all 11969
imp 11970 89
imp 108 11971
imp 11965 11972
all 11973
all 11974
spec 157 283 1143
spec 11975 283 11976
spec 11961 6 11977
spec 11948 1 11978
mp 11211 11979 11249
mp 186 11980 1143
mp 11910 11942 11981
mp 11877 11904 11982
= 295 295
spec 11871 17 1143
mp 11984 11985 11630
intro 11986
mp 11873 11983 11987
mp 11751 11868 11988
mp 11706 11745 11989
= 295 292
= 11516 1
imp 11992 11720
spec 110 295 1143
spec 11993 292 11994
= 1 11498
refl 292
law 11997
subst 11996 292 285 1143 11998
subst 11992 285 292 11999 1143
mp 11991 11995 12000
mp 11702 11990 12001
mp 11696 11697 12002
intro 12003
imp 204 89
spec 281 1 1143
spec 280 5 12006
mp 12005 12007 1143
mp 186 12004 12008
intro 12009
dne 12010
intro 12011
intro 12012
intro 12013
gen 12014
gen 12015
gen 12016
gen 12017
gen 12018
gen 12019
mp 305 11690 12020
intro 12021
imp 2035 89
spec 209 5 7530
imp 640 632
spec 206 5 1143
spec 12025 1 12026
mp 200 12027 1143
mp 204 12024 12028
spec 10051 1 10052
subst 2035 1 5 1143 1172
mp 104 12030 12031
mp 108 1143 12032
intro 12033
mp 12023 12029 12034
intro 12035
gen 12036
gen 12037
mp 282 12022 12038
intro 12039
imp 255 89
all 12041
= 11312 17
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 354 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
* 193 5
spec 239 12053 1143
spec 12052 17 12054
imp 362 89
all 12056
imp 12057 89
spec 12056 1 1143
imp 11319 362
* 690 1
+ 12061 5
= 12062 387
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 2634 12067
imp 12068 89
imp 12069 2643
all 12070
= 248 393
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 246 12076
imp 12077 89
= 393 257
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 246 12083
imp 12084 89
imp 12078 12085
all 12086
all 12087
spec 268 112 1143
spec 12088 17 12089
spec 12071 5 12090
spec 12060 1 12091
mp 255 12092 1143
mp 264 12059 12093
intro 12094
mp 12058 1143 12095
intro 12096
gen 12097
mp 12042 12055 12098
intro 12099
dne 12100
gen 12101
gen 12102
gen 12103
mp 275 12040 12104
intro 12105
mp 254 1143 11451
intro 12107
dne 12108
mp 246 1143 12109
mp 252 1143 1143
intro 12111
intro 12112
mp 254 1143 12113
intro 12114
dne 12115
spec 345 1 1143
= 285 1
= 1 11457
subst 12119 248 127 1143 11464
subst 12118 248 257 11465 12120
mp 258 12117 12121
intro 12122
mp 347 1143 12123
intro 12124
gen 12125
mp 251 12116 12126
intro 12127
dne 12128
mp 261 12110 12129
intro 12130
intro 12131
gen 12132
gen 12133
gen 12134
gen 12135
mp 269 12106 12136
intro 12137
= 228 168
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 226 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 238 12148
all 12149
= 7 168
imp 12151 89
all 12152
imp 12153 89
+ 9005 5
= 12155 0
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12154 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
ind 238
+ 58 0
= 12167 0
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 220 12172
imp 12173 89
spec 12163 0 1143
* 193 0
+ 12176 0
= 12177 0
spec 12169 0 1143
* 6 0
+ 12180 0
= 12181 1
mul0 193
law 12183
add0 12176
law 12185
subst 12182 12176 0 12184 12186
mp 12178 12179 12187
intro 12188
mp 12171 9843 12189
intro 12190
mp 12174 12175 12191
intro 12192
mp 12165 12166 12193
+ 294 5
= 12195 222
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 7321 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
mp 232 1143 1143
intro 12206
intro 12207
mp 234 1143 12208
intro 12209
dne 12210
+ 8416 5
= 12212 283
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 7408 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
= 6 222
imp 12223 89
= 2924 283
imp 12225 89
all 12226
imp 12227 89
+ 294 168
= 12229 222
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
spec 12220 6 1143
imp 2264 89
= 2930 5
imp 12239 89
all 12240
imp 12241 89
imp 12238 12242
imp 2526 12243
spec 210 6 1143
spec 12244 222 12245
mp 4346 12246 1143
mp 12224 12247 1143
mp 12228 1143 12248
+ 227 6
= 12250 168
spec 12231 1 1143
+ 291 168
= 12253 1
s 228
s 11486
= 12256 193
refl 12255
law 12258
subst 12257 228 17 1143 12259
addS 227 5
law 12261
subst 12254 12255 168 12260 12262
mp 12251 12252 12263
intro 12264
mp 12233 12249 12265
intro 12266
mp 12236 12237 12267
intro 12268
mp 12222 1143 12269
intro 12270
+ 294 0
= 12272 222
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 5203 12277
imp 12278 89
spec 12220 0 1143
spec 220 112 1143
mp 5203 1143 12281
* 222 193
+ 12283 0
= 12284 168
spec 12274 193 1143
+ 11927 0
= 12287 1
+ 227 222
= 11768 1
+ 64 1
+ 64 168
= 12291 12292
= 1 283
subst 9921 6 222 1143 10152
refl 222
law 12296
subst 12294 222 6 12295 12297
+ 58 6
refl 12299
law 12300
subst 12293 6 222 12298 12301
subst 12290 12250 168 12263 12302
mulS 222 1
law 12304
add0 12283
law 12306
subst 12288 12283 12289 12305 12307
subst 12288 12289 168 12303 12308
mp 12285 12286 12309
intro 12310
mp 12276 12282 12311
intro 12312
mp 12279 12280 12313
intro 12314
mp 12222 1143 12315
intro 12316
mp 12224 12271 12317
intro 12318
dne 12319
mp 12222 1143 12320
intro 12321
gen 12322
mp 231 12211 12323
intro 12324
dne 12325
intro 12326
mp 234 1143 11658
intro 12328
dne 12329
mp 226 12327 12330
mp 12205 1143 12331
intro 12332
gen 12333
mp 237 1143 12334
intro 12335
dne 12336
intro 12337
gen 12338
mp 12150 12194 12339
gen 12340
mp 240 12138 12341
intro 12342
imp 97 220
spec 175 0 1143
spec 12344 1 12345
mp 97 12346 1166
gen 12347
mp 221 12343 12348
intro 12349
spec 2539 1 2540
spec 7298 5 12351
spec 3222 1 3223
mp 108 12353 1143
mp 187 12354 1143
mp 186 12352 12355
mp 204 12356 1143
mp 2517 2518 12357
intro 12358
dne 12359
intro 12360
intro 12361
gen 12362
gen 12363
mp 215 12350 12364
intro 12365
mp 192 9783 1143
= 284 112
imp 12368 89
all 12369
imp 12370 89
spec 12369 1 1143
+ 283 5
= 12373 1
= 1 133
refl 135
law 12376
subst 12375 135 17 1143 12377
subst 2216 17 135 12378 2218
= 12373 128
+ 51 1452
+ 112 193
+ 127 6
= 1 12383
= 12383 1
+ 112 216
+ 127 2260
= 12387 1
+ 51 113
+ 51 3936
= 12390 216
spec 1414 1 1415
refl 12389
law 12393
subst 12391 113 1452 12392 12394
+ 127 216
+ 51 128
= 12396 12397
spec 6092 51 6093
spec 12398 1 12399
subst 12388 12389 12381 12395 12400
= 12383 128
refl 12382
law 12403
subst 12402 193 216 8288 12404
subst 12385 12386 12381 12401 12405
subst 12384 12382 12381 12406 12404
+ 1410 1
+ 5826 5
= 12409 1
+ 5826 1
= 12411 12397
spec 7700 112 7701
spec 12412 1 12413
subst 12410 12389 12381 12395 12414
= 12373 13
refl 417
law 12417
subst 12416 222 1410 6694 12418
subst 12374 12408 12381 12415 12419
subst 12374 12381 12382 12407 12420
subst 12380 193 5 9022 12421
subst 12374 135 17 12379 12422
mp 7293 12372 12423
intro 12424
mp 12371 1143 12425
intro 12426
gen 12427
mp 196 12367 12428
intro 12429
dne 12430
mp 7296 1143 12431
intro 12432
= 112 113
= 1 1461
refl 1459
law 12436
subst 12435 1459 17 1465 12437
subst 12434 0 1 9788 12438
subst 10797 25 5 1143 12439
mp 37 1143 12440
intro 12441
dne 12442
mp 7296 1143 12443
intro 12444
mp 192 12433 12445
intro 12446
dne 12447
mp 7296 1143 12448
intro 12449
gen 12450
mp 107 1143 12451
intro 12452
dne 12453
intro 12454
intro 12455
gen 12456
gen 12457
mp 211 12366 12458
intro 12459
imp 186 89
= 8 168
imp 12462 89
all 12463
imp 12464 89
imp 12461 12465
all 12466
imp 206 12467
all 12468
imp 97 89
imp 12470 9816
all 12471
ind 206
mp 97 1143 1166
intro 12474
dne 12475
intro 12476
gen 12477
mp 12472 12473 12478
= 25 222
imp 12480 89
all 12481
imp 12482 89
spec 175 1 1143
spec 174 17 12484
imp 9878 677
spec 12486 1 1143
= 284 6
imp 12488 89
all 12489
imp 12490 89
imp 853 12491
spec 175 17 1143
spec 12492 1 12493
mp 121 12494 1143
subst 2536 193 5 9022 12495
mp 7296 1143 12496
intro 12497
mp 640 12487 12498
mp 632 12485 12499
subst 9874 193 5 9022 12500
mp 12483 1143 12501
intro 12502
gen 12503
mp 196 12367 12504
intro 12505
dne 12506
mp 12465 1143 12507
intro 12508
spec 97 6 1143
subst 9799 0 1 9788 12510
mp 12465 1143 12511
intro 12512
mp 192 12509 12513
intro 12514
dne 12515
intro 12516
gen 12517
intro 12518
gen 12519
mp 12469 12479 12520
mp 207 12460 12521
intro 12522
= 193 0
imp 12524 89
= 6 193
imp 12526 89
all 12527
imp 12528 89
imp 12525 12529
imp 198 12530
all 12531
= 0 0
imp 12533 89
= 0 193
imp 12535 89
all 12536
imp 12537 89
imp 12534 12538
ind 198
mp 12533 1143 1759
intro 12541
dne 12542
intro 12543
mp 12539 12540 12544
= 193 193
spec 12527 1 1143
refl 193
law 12548
mp 12546 12547 12549
intro 12550
intro 12551
intro 12552
gen 12553
mp 12532 12545 12554
mp 199 12523 12555
intro 12556
mp 186 12352 1143
spec 109 5 1169
subst 1985 5 1 1143 1987
mp 2035 12559 12560
mp 204 12558 12561
mp 2517 2518 12562
intro 12563
intro 12564
gen 12565
gen 12566
mp 190 12557 12567
intro 12568
nz 1
law 12570
+ 5 193
= 12572 2271
+ 1 6
= 12574 2476
= 6 0
imp 12575 12576
+ 1 168
= 12578 13
= 168 5
imp 12579 12580
all 12581
spec 46 193 1143
spec 12582 0 12583
spec 12577 5 12584
+ 17 6
= 12586 1
= 1 1459
refl 2271
law 12589
subst 12588 2271 5 2275 12590
subst 8246 5 2271 12591 1143
+ 17 2260
= 12593 1
+ 17 216
= 12595 8255
spec 5935 51 5936
spec 12596 1 12597
subst 12594 7154 8243 8253 12598
= 12586 25
refl 12572
law 12601
subst 12600 193 216 8288 12602
subst 12587 7153 8243 12599 12603
subst 12587 8243 7 8265 12604
subst 12587 7 2271 12592 12605
mp 12573 12585 12606
mp 12524 12571 12607
mp 89 1143 12608
intro 12609
gen 12610
mp 179 1143 12611
intro 12612
dne 12613
intro 12614
gen 12615
mp 182 12569 12616
intro 12617
spec 10162 1 1143
+ 222 5
= 12620 193
= 1 135
refl 25
law 12623
subst 12622 25 5 1143 12624
subst 1985 5 25 12625 1987
= 12620 1
+ 51 42
s 25
s 135
= 1 12630
= 12630 1
+ 42 51
+ 5 112
+ 12634 51
= 12635 1
+ 1 1408
spec 7155 17 7157
+ 1 1451
+ 5 1456
= 12640 8
refl 12639
law 12642
subst 12641 1451 1408 1455 12643
+ 12634 1
= 12645 5933
spec 22 17 5634
spec 12646 51 12647
subst 12636 12639 12637 12644 12648
subst 12636 12637 12628 12638 12649
s 42
= 1 12635
+ 42 0
s 12653
+ 12634 0
s 12655
= 12656 193
add0 42
law 12658
refl 12654
law 12660
subst 12657 12653 42 12659 12661
addS 42 0
law 12663
subst 12636 12654 12651 12662 12664
refl 12633
law 12666
subst 12652 12633 12651 12665 12667
= 12630 193
spec 1453 1 1454
refl 12629
law 12671
subst 12669 25 42 12670 12672
subst 12632 12651 12633 12668 12673
subst 12632 12633 12628 12650 12674
subst 12631 12629 12628 12675 12672
+ 1410 5
= 12677 1
+ 51 135
= 12679 216
refl 8255
law 12681
subst 12680 25 42 12670 12682
= 12408 12389
spec 7700 17 7701
spec 12684 1 12685
subst 12678 8255 12628 12683 12686
= 12620 13
refl 169
law 12689
subst 12688 168 1408 1475 12690
subst 12627 8254 12628 12687 12691
subst 12627 12628 12629 12676 12692
subst 12621 25 5 12626 12693
mp 170 12619 12694
intro 12695
mp 10164 1143 12696
intro 12697
gen 12698
mp 107 1143 12699
intro 12700
dne 12701
intro 12702
gen 12703
gen 12704
mp 176 12618 12705
intro 12706
spec 130 1 1143
+ 113 5
= 12709 18
= 6398 113
= 3936 112
imp 12711 12712
= 3808 8
= 3807 5
imp 12714 12715
all 12716
spec 40 113 1143
spec 12717 17 12718
spec 12713 5 12719
+ 3936 17
= 12721 1
+ 1 12634
+ 133 5
= 1 12724
= 12724 1
+ 17 127
+ 12727 5
= 12728 1
+ 5 1452
spec 32 112 5951
+ 17 3936
= 12732 25
refl 5933
law 12734
subst 12733 113 1452 12392 12735
+ 12727 1
+ 17 128
= 12737 12738
spec 5591 112 5592
spec 12739 1 12740
subst 12729 5933 12730 12736 12741
subst 12729 12730 12723 12731 12742
= 12724 13
spec 1414 5 1415
refl 159
law 12746
subst 12744 135 12634 12745 12747
subst 12726 12645 12723 12743 12748
subst 12725 159 12723 12749 12747
+ 1452 5
+ 5 127
+ 12752 17
= 12753 1
+ 1 135
+ 5 133
= 12756 8
refl 12755
law 12758
subst 12757 135 12634 12745 12759
+ 12752 1
= 12761 6101
spec 22 112 5634
spec 12762 5 12763
subst 12754 12755 12723 12760 12764
= 12721 42
refl 12709
law 12767
subst 12766 113 1452 12392 12768
subst 12722 12751 12723 12765 12769
subst 12722 12723 159 12750 12770
subst 12722 159 18 1143 12771
mp 12710 12720 12772
mp 114 12708 12773
intro 12774
mp 132 1143 12775
intro 12776
gen 12777
mp 162 1143 12778
intro 12779
dne 12780
intro 12781
gen 12782
gen 12783
gen 12784
mp 167 12707 12785
intro 12786
* 285 112
+ 12788 1
= 12789 146
imp 12790 89
all 12791
imp 12792 89
* 387 127
+ 12794 1
= 12795 12788
imp 12796 89
all 12797
imp 12798 89
+ 2431 1400
+ 12788 12800
= 12801 146
spec 12797 12800 1143
+ 2690 64
+ 12794 12804
= 12805 497
= 1 5477
refl 769
law 12808
subst 12807 769 127 1143 12809
subst 5010 127 769 12810 5012
* 5477 5
+ 2690 12812
+ 12794 12813
* 5477 1
= 12814 12815
= 1 3936
refl 113
law 12818
subst 12817 113 17 1143 12819
subst 2216 17 113 12820 2218
= 12814 1
+ 2431 989
+ 1323 12823
+ 64 12824
* 769 113
* 5477 3936
= 1 12827
= 12827 1
+ 5 285
* 12830 1452
+ 17 387
* 12832 12752
= 12833 1
+ 64 2431
+ 1323 989
+ 12835 12836
+ 6332 2690
+ 513 2565
+ 12838 12839
= 12840 1
+ 2431 12836
+ 64 12842
+ 2690 12839
+ 6332 12844
= 12845 6349
+ 2690 5561
+ 513 7685
= 12847 12848
spec 8692 1323 8693
spec 12849 989 12850
refl 12843
law 12852
subst 12846 12842 12824 12851 12853
+ 12838 1
+ 6332 7685
= 12855 12856
spec 6465 2431 6466
spec 12857 12836 12858
subst 12841 12843 12825 12854 12859
* 5 1452
* 285 1452
+ 12861 12862
* 17 12752
* 387 12752
+ 12864 12865
= 12866 1
+ 12835 12862
+ 12838 12865
= 12869 12855
= 12865 1
+ 1440 12788
+ 1715 12794
= 12873 1
+ 1323 12788
+ 513 12794
= 12876 5561
spec 6166 112 6167
refl 12875
law 12879
subst 12877 12788 989 12878 12880
+ 1 12794
= 12873 12882
refl 12872
law 12884
subst 12883 1440 1323 6168 12885
subst 12874 12875 12836 12881 12886
* 387 8
+ 1715 6165
= 12888 12889
* 393 8
* 393 5
+ 12892 8836
= 12891 12893
all 12894
spec 74 285 1143
spec 12895 1 12896
spec 12890 112 12897
subst 12871 12872 12836 12887 12898
refl 12868
law 12900
subst 12870 12862 12836 12899 12901
+ 1 12865
= 12866 12903
= 12864 1
+ 59 2431
+ 69 2690
= 12907 8534
refl 12906
law 12909
subst 12908 59 64 7745 12910
spec 5700 1 5701
spec 72 112 12912
subst 12905 12906 12835 12911 12913
refl 12863
law 12915
subst 12904 12861 12835 12914 12916
subst 12867 12868 12837 12902 12917
* 12832 1
+ 70 6165
= 12919 12920
* 135 1
+ 606 59
= 12922 12923
all 12924
spec 80 5 1143
spec 12925 285 12926
spec 12921 1452 12927
subst 12834 12863 12837 12918 12928
subst 12834 12837 12825 12860 12929
* 12830 113
* 12832 3936
= 12932 12919
refl 12931
law 12934
subst 12933 113 1452 12392 12935
* 1 3936
= 12827 12937
spec 5788 5 5789
refl 12826
law 12940
subst 12938 769 12830 12939 12941
subst 12829 12931 12831 12936 12942
subst 12829 12831 12825 12930 12943
subst 12828 12826 12825 12944 12941
+ 1323 2431
+ 64 12946
+ 989 12947
+ 513 2690
+ 6332 12949
+ 2565 12950
= 12951 1
+ 989 12946
+ 64 12953
+ 2565 12949
+ 6332 12955
= 12956 6349
= 12955 1
+ 989 2431
+ 1323 12959
+ 2565 2690
+ 513 12961
= 12962 5561
+ 2565 1
+ 1 2565
= 12964 12965
spec 15 989 1143
spec 12966 2431 12967
refl 12960
law 12969
subst 12963 12959 12823 12968 12970
+ 2565 5561
+ 513 12964
= 12972 12973
+ 2600 8
+ 2600 1
+ 5 12976
= 12975 12977
all 12978
spec 34 989 1143
spec 12979 1323 12980
spec 12974 2431 12981
subst 12958 12960 12824 12971 12982
refl 12954
law 12984
subst 12957 12953 12824 12983 12985
+ 2565 6349
+ 6332 12964
= 12987 12988
spec 12979 64 12980
spec 12989 12946 12990
subst 12952 12954 12825 12986 12991
* 769 1
+ 2431 12993
+ 989 12994
+ 2565 12813
= 12996 12964
= 12813 1
+ 64 1323
+ 2431 12999
+ 6332 513
+ 2690 13001
= 13002 1
+ 2431 1323
+ 64 13004
+ 2690 513
+ 6332 13006
= 13007 6349
spec 8535 1323 8536
refl 13005
law 13010
subst 13008 13004 12946 13009 13011
+ 2690 6349
= 13013 12856
spec 8692 64 8693
spec 13014 1323 13015
subst 13003 13005 12947 13012 13016
= 12813 7685
= 12812 1
* 12830 1
* 12832 5
= 13021 1
+ 59 1440
+ 69 1715
= 13024 1
+ 64 1440
+ 6332 1715
= 13027 6349
refl 13026
law 13029
subst 13028 1440 1323 6168 13030
= 13024 6172
refl 13023
law 13033
subst 13032 59 64 7745 13034
subst 13025 13026 12999 13031 13035
spec 12921 1 12927
subst 13022 13023 12999 13036 13037
= 12812 64
refl 12993
law 13040
subst 13039 769 12830 12939 13041
subst 13019 13020 12999 13038 13042
refl 12994
law 13044
subst 13018 12993 12999 13043 13045
subst 12998 13000 12947 13017 13046
refl 12995
law 13048
subst 12997 12994 12947 13047 13049
+ 1 12813
= 12814 13051
+ 12788 12994
refl 13053
law 13054
subst 13052 12788 989 12878 13055
subst 12822 12995 12948 13050 13056
subst 12822 12948 12825 12992 13057
subst 12822 12825 12826 12945 13058
subst 12816 113 17 12821 13059
subst 12806 769 127 12811 13060
mp 12802 12803 13061
intro 13062
mp 12799 1143 13063
intro 13064
gen 13065
mp 116 1143 13066
intro 13067
dne 13068
mp 12793 1143 13069
intro 13070
gen 13071
mp 131 1143 13072
intro 13073
dne 13074
intro 13075
intro 13076
gen 13077
gen 13078
gen 13079
gen 13080
mp 158 12787 13081
intro 13082
+ 285 112
+ 13084 1
= 13085 133
imp 13086 89
all 13087
imp 13088 89
+ 387 127
+ 13090 1
= 13091 13084
imp 13092 89
all 13093
imp 13094 89
+ 13084 8
= 13096 133
spec 13093 8 1143
+ 13090 18
= 13099 1452
+ 5477 1
= 13099 13101
= 13099 1
+ 112 285
+ 5 13104
+ 1 13105
+ 769 113
+ 5477 3936
= 1 13108
= 13108 1
+ 12830 1452
+ 12832 12752
= 13112 1
+ 1 13104
+ 5 13114
spec 32 13104 5951
+ 285 1452
+ 5 13117
+ 387 12752
+ 17 13119
= 13120 25
= 13119 1
+ 1 13084
+ 5 13090
= 13124 8
spec 5788 112 5789
refl 13123
law 13127
subst 13125 13084 13104 13126 13128
+ 387 8
+ 5 1620
= 13130 13131
+ 393 8
+ 5 1723
= 13133 13134
all 13135
spec 34 285 1143
spec 13136 1 13137
spec 13132 112 13138
subst 13122 13123 13114 13129 13139
refl 13118
law 13141
subst 13121 13117 13114 13140 13142
+ 12832 1
+ 17 1620
= 13144 13145
spec 5591 285 5592
spec 13146 1452 13147
subst 13113 13118 13115 13143 13148
subst 13113 13115 13106 13116 13149
+ 12830 113
+ 12832 3936
= 13152 13144
refl 13151
law 13154
subst 13153 113 1452 12392 13155
+ 1 3936
= 13108 13157
refl 13107
law 13159
subst 13158 769 12830 12939 13160
subst 13110 13151 13111 13156 13161
subst 13110 13111 13106 13150 13162
subst 13109 13107 13106 13163 13160
+ 13104 13
+ 127 387
+ 13166 5643
= 13167 1
+ 1 12830
+ 112 13169
+ 5 12832
+ 127 13171
= 13172 1
+ 112 12830
+ 1 13174
+ 127 12832
+ 5 13176
= 13177 8
+ 127 25
= 13179 12738
spec 6092 5 6093
spec 13180 285 13181
refl 13175
law 13183
subst 13178 13174 13105 13182 13184
spec 6102 12830 6103
subst 13173 13175 13106 13185 13186
+ 285 13
+ 112 13188
+ 387 5643
+ 127 13190
= 13191 128
= 13190 1
+ 1 769
+ 5 5477
= 13195 8
refl 13194
law 13197
subst 13196 769 12830 12939 13198
spec 13132 5 13138
subst 13193 13194 13169 13199 13200
refl 13189
law 13202
subst 13192 13188 13169 13201 13203
+ 13166 1
+ 127 1620
= 13205 13206
+ 769 1
= 13208 6089
all 13209
spec 23 112 1143
spec 13210 285 13211
spec 13207 13 13212
subst 13168 13189 13170 13204 13213
subst 13168 13170 13106 13187 13214
+ 13104 8
+ 13166 18
= 13217 13205
refl 13216
law 13219
subst 13218 8 13 5893 13220
+ 1 18
= 13099 13222
refl 13096
law 13224
subst 13223 13084 13104 13126 13225
subst 13103 13216 13165 13221 13226
subst 13103 13165 13106 13215 13227
subst 13103 13106 13107 13164 13228
subst 13102 113 17 12821 13229
subst 13100 769 127 12811 13230
mp 13097 13098 13231
intro 13232
mp 13095 1143 13233
intro 13234
gen 13235
mp 116 1143 13236
intro 13237
dne 13238
mp 13089 1143 13239
intro 13240
gen 13241
mp 131 1143 13242
intro 13243
dne 13244
intro 13245
intro 13246
gen 13247
gen 13248
gen 13249
gen 13250
mp 145 13083 13251
intro 13252
= 6100 17
spec 10074 8 1143
+ 285 18
= 13256 1
= 13256 13
= 1 3807
subst 13259 3936 112 1143 3943
refl 112
law 13261
subst 7486 112 3936 13260 13262
+ 1 12752
+ 3807 5
= 1 13265
= 13265 1
+ 4131 5
= 13268 1
+ 5 1398
spec 32 127 5951
+ 17 769
= 13272 25
spec 5858 1 5859
refl 6101
law 13275
subst 13273 128 1398 13274 13276
+ 4131 1
+ 17 1557
= 13278 13279
spec 5591 127 5592
spec 13280 1 13281
subst 13269 6101 13270 13277 13282
subst 13269 13270 13264 13271 13283
= 13265 13
spec 5858 5 5859
refl 6398
law 13287
subst 13285 3936 12752 13286 13288
subst 13267 12761 13264 13284 13289
subst 13266 6398 13264 13290 13288
+ 127 13
+ 285 5643
= 13293 1
+ 5 3807
= 13295 8
refl 13157
law 13297
subst 13296 3936 12752 13286 13298
all 13132
spec 34 127 1143
spec 13300 1 13301
spec 6091 5 13302
subst 13294 13157 13264 13299 13303
= 13256 1557
refl 6100
law 13306
subst 13305 8 13 5893 13307
subst 13257 13292 13264 13304 13308
subst 13257 13264 6398 13291 13309
subst 13258 3936 112 13263 13310
subst 13257 113 17 12821 13311
mp 13254 13255 13312
intro 13313
mp 10076 1143 13314
intro 13315
gen 13316
mp 116 1143 13317
intro 13318
dne 13319
mp 5156 1143 13320
intro 13321
gen 13322
mp 116 1143 13323
intro 13324
dne 13325
intro 13326
intro 13327
gen 13328
gen 13329
gen 13330
mp 126 13253 13331
intro 13332
= 2271 1
spec 106 0 1143
= 1459 1
subst 13336 5 1 1143 2275
mp 13334 13335 13337
intro 13338
intro 13339
gen 13340
gen 13341
mp 111 13333 13342
intro 13343
= 2494 193
spec 100 51 1143
= 1 6
subst 13347 193 216 8288 12549
subst 8274 216 193 13348 8272
mp 13345 13346 13349
intro 13350
gen 13351
mp 103 13344 13352
intro 13353
spec 95 1 1143
spec 3 1 1143
mp 3 13355 13356
intro 13357
gen 13358
mp 98 13354 13359
intro 13360
= 2476 1
spec 90 0 1143
mp 13362 13363 8278
intro 13364
gen 13365
mp 93 13361 13366
intro 13367
* 69 193
* 5 193
* 17 13370
= 13369 13371
imp 84 13372
all 13373
* 59 0
* 1 0
* 5 13376
= 13375 13377
ind 84
* 69 0
= 13380 1
= 1104 70
= 1 1142
mul0 1
law 13384
refl 13376
law 13386
subst 13383 13376 0 13385 13387
refl 1142
law 13389
subst 13382 0 13376 13388 13390
= 1 1104
subst 13392 1142 0 1153 13390
subst 1750 1142 13377 13391 13393
mul0 59
law 13395
subst 13381 0 13377 13394 13396
mp 13378 13379 13397
* 662 6
= 13399 1
+ 82 69
* 662 5
+ 13402 662
= 13403 1
+ 83 69
+ 8944 662
= 13406 1
+ 59 5
* 17 13408
+ 69 17
* 112 13410
= 13411 606
* 17 6
= 1 13413
mulS 5 1
law 13415
refl 13370
law 13417
subst 13414 13370 13408 13416 13418
refl 13409
law 13420
subst 13412 13408 13370 13419 13421
= 1 13411
+ 69 1
* 112 13424
+ 8944 606
= 13425 13426
spec 6530 59 6531
spec 13427 5 13428
subst 13423 13409 13405 13429 13421
subst 13407 13409 13371 13422 13430
= 13403 8048
refl 13401
law 13433
subst 13432 82 83 1143 13434
subst 13404 13405 13371 13431 13435
mulS 69 1
law 13437
subst 13400 13401 13371 13436 13438
intro 13439
gen 13440
mp 13374 13398 13441
gen 13442
gen 13443
mp 87 13368 13444
intro 13445
+ 112 17
* 13447 5
= 13448 1
* 1 18
* 5 13447
= 13451 1
+ 7653 64
+ 2431 6332
= 13454 1
+ 70 64
+ 148 6332
+ 148 1
= 13457 13458
spec 66 1 1143
spec 65 5 13460
refl 13456
law 13462
subst 13459 64 59 13461 13463
+ 1 6332
= 13454 13465
spec 65 17 13460
refl 13453
law 13468
subst 13466 7653 70 13467 13469
subst 13455 13456 77 13464 13470
* 5 113
+ 2431 59
= 13472 13473
spec 73 17 1850
spec 13474 5 13475
subst 13452 13453 77 13471 13476
* 13447 1
* 1 13447
= 13478 13479
spec 66 18 1143
spec 13480 1 13481
subst 13449 13450 77 13477 13482
gen 13483
gen 13484
gen 13485
mp 81 13446 13486
intro 13487
* 17 12572
* 17 193
+ 69 13490
= 13489 13491
imp 72 13492
all 13493
* 5 2476
+ 59 1142
= 13495 13496
ind 72
* 17 2271
= 13499 1
= 69 1
+ 59 0
+ 69 0
= 13503 13424
refl 13502
law 13505
subst 13504 0 1142 13393 13506
= 1 13503
add0 59
law 13509
subst 13508 13502 59 13510 13506
subst 13501 13502 13496 13507 13511
= 13499 70
refl 13495
law 13514
subst 13513 2476 1 8278 13515
subst 13500 59 13496 13512 13516
mp 13497 13498 13517
* 112 12586
= 13519 1
* 17 9
s 18
* 112 13522
= 13523 1
+ 68 17
* 112 18
+ 13526 112
= 13527 1
+ 71 17
+ 662 148
+ 13530 112
= 13531 1
+ 70 17
+ 69 13533
+ 148 112
+ 662 13535
= 13536 1087
* 112 6
= 1 13538
mulS 17 1
law 13540
refl 13490
law 13542
subst 13539 13490 13533 13541 13543
refl 13534
law 13545
subst 13537 13533 13490 13544 13546
+ 13530 1
+ 662 13458
= 13548 13549
+ 1343 5
+ 13551 1
+ 1343 8
= 13552 13553
all 13554
spec 23 69 1143
spec 13555 70 13556
spec 13550 17 13557
subst 13532 13534 13491 13547 13558
= 13527 1452
refl 13525
law 13561
subst 13560 68 71 1143 13562
subst 13528 13529 13491 13559 13563
mulS 17 8
law 13565
subst 13524 13525 13491 13564 13566
= 13519 606
addS 5 1
law 13569
refl 13489
law 13571
subst 13568 12572 9 13570 13572
subst 13520 13521 13491 13567 13573
intro 13574
gen 13575
mp 13494 13518 13576
gen 13577
gen 13578
mp 75 13488 13579
intro 13580
= 13370 12053
imp 65 13582
all 13583
= 13376 48
ind 65
= 1142 1
* 0 5
= 1 13588
spec 49 1 1143
refl 48
law 13591
subst 13589 48 0 13590 13592
subst 13587 0 48 13593 13385
mp 13585 13586 13594
= 13413 1
= 13410 1
+ 64 5
* 6 17
= 1 13599
spec 62 1 1143
spec 61 5 13601
refl 12053
law 13603
subst 13600 12053 13598 13602 13604
= 13410 42
refl 13408
law 13607
subst 13606 59 64 1143 13608
subst 13597 13598 12053 13605 13609
subst 13596 13408 12053 13610 13416
intro 13611
gen 13612
mp 13584 13595 13613
gen 13614
mp 67 13581 13615
intro 13616
* 6 193
+ 13370 193
= 13618 13619
imp 61 13620
all 13621
+ 13376 0
= 12176 13623
ind 61
= 12180 1
+ 1142 0
= 1 13627
add0 13376
law 13629
refl 13623
law 13631
subst 13628 13623 13376 13630 13632
subst 1750 13376 13623 13633 13388
subst 13626 0 13623 13634 12184
mp 13624 13625 13635
* 168 6
= 13637 1
+ 8499 168
= 13639 1
+ 60 6
+ 69 5
+ 13642 168
= 13643 1
+ 60 5
s 13645
+ 13642 17
s 13647
= 13648 1
+ 13408 1
s 13650
+ 13410 5
s 13652
= 13653 1
+ 13408 193
+ 13410 6
= 13656 12574
refl 13655
law 13658
subst 13657 13408 13370 13419 13659
= 1 13656
addS 13408 1
law 13662
subst 13661 13655 13651 13663 13659
subst 13654 13655 13619 13660 13664
= 13648 193
+ 13642 1
+ 13424 5
= 13667 13668
+ 752 1
+ 1087 5
= 13670 13671
all 13672
spec 29 59 1143
spec 13673 1 13674
spec 13669 5 13675
refl 13646
law 13677
subst 13666 13645 13650 13676 13678
subst 13649 13651 13619 13665 13679
addS 60 5
law 13681
subst 13644 13646 13619 13680 13682
= 13639 12578
subst 13684 58 60 1143 12301
subst 13640 13641 13619 13683 13685
mulS 6 1
law 13687
subst 13638 12299 13619 13686 13688
intro 13689
gen 13690
mp 13622 13636 13691
gen 13692
mp 63 13617 13693
intro 13694
* 51 193
= 13696 193
imp 56 13697
all 13698
* 51 0
= 13700 0
ind 56
mul0 51
law 13703
mp 13701 13702 13704
* 51 6
= 13706 1
+ 55 51
+ 372 51
= 13709 1
+ 55 0
s 13711
+ 372 0
s 13713
= 13714 1
s 55
= 373 193
refl 13716
law 13718
subst 13717 55 1 1143 13719
= 13714 193
add0 55
law 13722
refl 13712
law 13724
subst 13721 13711 55 13723 13725
subst 13715 13716 193 13720 13726
addS 55 0
law 13728
subst 13710 13712 193 13727 13729
mulS 51 1
law 13731
subst 13707 13708 193 13730 13732
intro 13733
gen 13734
mp 13699 13705 13735
mp 57 13695 13736
intro 13737
= 1831 1
+ 13376 1
+ 1142 5
= 13741 1
= 13741 13
refl 13740
law 13744
subst 13743 13376 0 13385 13745
subst 13742 2 1 13356 13746
mulS 1 0
law 13748
subst 13739 13740 1 13747 13749
gen 13750
mp 54 13738 13751
intro 13752
* 0 193
= 13754 0
imp 49 13755
all 13756
* 0 0
= 13758 0
ind 49
mul0 0
law 13761
mp 13759 13760 13762
= 2251 1
+ 48 0
+ 13588 0
= 13766 1
add0 48
law 13768
subst 13767 48 0 1143 13769
mulS 0 1
law 13771
subst 13764 13765 0 13770 13772
intro 13773
gen 13774
mp 13757 13763 13775
mp 50 13753 13776
intro 13777
= 113 25
imp 13779 10610
= 128 8
= 127 5
imp 13781 13782
all 13783
spec 40 17 1143
spec 13784 5 13785
spec 13780 1 13786
= 135 1
= 12634 1
spec 14 5 8271
subst 13789 13 8 13790 1143
subst 13788 42 8 13791 12670
mp 36 13787 13792
intro 13793
gen 13794
gen 13795
gen 13796
mp 47 13778 13797
intro 13798
+ 17 193
= 13800 12572
imp 13801 37
imp 38 13802
all 13803
= 2271 2476
imp 13805 104
ind 38
subst 13336 2476 1 8278 1143
subst 3219 2271 1 13808 12591
intro 13809
mp 13806 13807 13810
= 12629 9
inj 25 8
law 13813
+ 112 6
= 13815 1
subst 13816 12572 9 13570 1143
= 1 13815
addS 17 1
law 13819
refl 13800
law 13821
subst 13818 13800 12629 13820 13822
subst 12632 13800 9 13817 13823
mp 13812 13814 13824
mp 36 1143 13825
intro 13826
intro 13827
gen 13828
mp 13804 13811 13829
gen 13830
gen 13831
mp 41 13799 13832
intro 13833
+ 112 18
= 13835 1
+ 13447 5
= 13837 1
+ 5643 1
+ 17 112
+ 13840 1
= 13841 6376
spec 5591 17 5592
spec 13842 1 13843
= 13837 13
spec 1453 5 1454
refl 19
law 13847
subst 13845 18 5643 13846 13848
subst 13838 13839 31 13844 13849
= 1 13837
+ 13447 1
= 13852 6375
spec 6400 5 6401
spec 13853 1 13854
subst 13851 19 20 13855 13848
subst 13836 19 31 13850 13856
gen 13857
gen 13858
gen 13859
mp 35 13834 13860
intro 13861
+ 17 13
+ 135 17
= 1 13864
spec 6400 1 6401
spec 5590 5 13866
refl 26
law 13868
subst 13865 26 13863 13867 13869
= 13835 113
refl 20
law 13872
subst 13871 8 13 5893 13873
subst 13836 13863 26 13870 13874
subst 13838 20 26 13875 13855
gen 13876
gen 13877
gen 13878
mp 30 13862 13879
intro 13880
+ 18 193
+ 17 12572
= 13882 13883
imp 21 13884
all 13885
+ 8 0
+ 5 2476
= 13887 13888
ind 21
+ 18 0
= 13891 1
= 18 25
= 1 2271
refl 2476
law 13895
subst 13894 2476 1 8278 13896
refl 8
law 13898
subst 13893 1 2476 13897 13899
add0 8
law 13901
subst 13892 8 13888 13900 13902
mp 13889 13890 13903
+ 13447 6
= 13905 1
s 19
s 13837
= 13908 1
s 20
s 13835
= 13911 1
+ 17 9
+ 112 13522
= 13914 113
= 1 12586
subst 13916 12572 9 13570 12602
refl 13913
law 13918
subst 13915 9 12572 13917 13919
= 1 13914
addS 17 8
law 13922
subst 13921 13913 13910 13923 13919
subst 13912 13913 13883 13920 13924
= 13908 193
refl 13907
law 13927
subst 13926 19 20 1143 13928
subst 13909 13910 13883 13925 13929
addS 18 1
law 13931
subst 13906 13907 13883 13930 13932
intro 13933
gen 13934
mp 13886 13904 13935
gen 13936
gen 13937
mp 24 13881 13938
intro 13939
= 12572 8238
imp 14 13941
all 13942
= 2476 2
ind 14
+ 0 5
= 1 13946
refl 2
law 13948
subst 13947 2 1 13356 13949
subst 13334 1 2 13950 8278
mp 13944 13945 13951
= 13522 1
s 13
= 1 8241
spec 11 1 1143
spec 10 5 13956
subst 13955 8238 13954 13957 8290
= 13522 193
refl 9
law 13960
subst 13959 8 13 1143 13961
subst 13953 13954 8238 13958 13962
subst 12587 9 8238 13963 13570
intro 13964
gen 13965
mp 13943 13952 13966
gen 13967
mp 16 13940 13968
intro 13969
+ 6 193
s 12572
= 13971 13972
imp 10 13973
all 13974
+ 193 0
= 13976 8275
ind 10
+ 6 0
= 13979 1
subst 12526 1 2476 13897 12549
add0 193
law 13982
subst 13980 193 8275 13981 13983
mp 13977 13978 13984
+ 168 6
= 13986 1
s 7
s 8244
= 13989 1
s 9
s 13522
= 13992 193
refl 13991
law 13994
subst 13993 9 12572 13917 13995
= 13989 193
refl 13988
law 13998
subst 13997 7 9 1143 13999
subst 13990 13991 13972 13996 14000
addS 6 1
law 14002
subst 13987 13988 13972 14001 14003
intro 14004
gen 14005
mp 13975 13985 14006
gen 14007
mp 12 13970 14008
intro 14009
+ 0 193
= 14011 193
imp 3 14012
all 14013
+ 0 0
= 14015 0
ind 3
add0 0
law 14018
mp 14016 14017 14019
+ 0 6
= 14021 1
s 2
s 13946
= 14024 193
refl 14023
law 14026
subst 14025 2 1 1143 14027
addS 0 1
law 14029
subst 14022 14023 193 14028 14030
intro 14031
gen 14032
mp 14014 14020 14033
mp 4 14010 14034"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n1) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((n0 * n1) + n3) = n2))))))) :=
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
