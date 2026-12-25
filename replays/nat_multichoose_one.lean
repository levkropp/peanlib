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
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
+ 1 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
+ 1 11
= 3 12
imp 10 13
+ 5 2
= 15 1
imp 16 7
all 17
imp 18 7
= 2 0
imp 19 20
imp 21 7
imp 14 22
imp 23 7
v n1
s 25
+ 26 2
= 27 4
imp 28 7
all 29
imp 30 7
= 25 0
imp 31 32
+ 4 2
= 34 25
imp 35 7
all 36
imp 37 7
v n6
+ 39 4
v n4
= 40 41
s 1
+ 43 2
* 1 25
s 45
= 44 46
imp 47 7
all 48
imp 49 7
* 2 46
+ 51 1
= 11 52
imp 53 7
all 54
imp 55 7
imp 56 7
imp 50 57
imp 58 7
s 11
+ 60 2
v n9
= 61 62
imp 63 7
all 64
imp 65 7
* 60 4
s 67
= 27 68
imp 69 7
all 70
imp 71 7
* 2 68
+ 73 25
= 41 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
* 60 25
s 82
+ 83 2
s 60
* 85 4
s 86
= 84 87
imp 88 7
all 89
imp 90 7
* 2 87
+ 92 82
= 41 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 81 100
imp 66 101
all 102
all 103
v n5
s 105
+ 106 2
v n7
s 108
* 109 25
s 110
= 107 111
imp 112 7
all 113
imp 114 7
* 2 111
+ 116 105
= 11 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 124 7
imp 104 125
imp 126 7
imp 127 7
imp 59 128
imp 129 7
imp 130 7
all 131
imp 132 7
imp 133 7
all 134
imp 135 7
v n11
= 61 137
imp 138 7
all 139
imp 140 7
imp 141 101
all 142
all 143
s 41
+ 145 2
s 62
* 147 25
s 148
= 146 149
imp 150 7
all 151
imp 152 7
* 2 149
+ 154 41
= 11 155
imp 156 7
all 157
imp 158 7
imp 159 7
imp 153 160
imp 161 7
imp 162 7
imp 144 163
imp 164 7
imp 165 7
imp 59 166
imp 167 7
imp 168 7
all 169
imp 170 7
imp 171 7
all 172
imp 173 7
v n8
= 61 175
imp 176 7
all 177
imp 178 7
imp 179 101
all 180
all 181
s 4
+ 183 2
s 39
* 185 25
s 186
= 184 187
imp 188 7
all 189
imp 190 7
* 2 187
+ 192 4
= 11 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 191 198
imp 199 7
imp 200 7
imp 182 201
imp 202 7
imp 203 7
imp 59 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
* 25 2
* 213 105
= 214 11
imp 215 7
imp 212 216
imp 217 7
imp 218 7
imp 174 219
imp 220 7
imp 221 7
imp 136 222
imp 223 7
imp 224 7
imp 42 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 38 239
imp 240 7
imp 33 241
imp 242 7
imp 243 7
imp 24 244
imp 245 7
imp 246 7
all 247
imp 248 7
= 2 1
imp 249 250
all 251
all 252"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 18 112
imp 1311 1434
imp 132 1306
imp 1436 89
imp 1435 1437
imp 1438 89
imp 1311 454
imp 132 191
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 104
imp 1439 1445
all 1446
all 1447
all 1448
all 1449
+ 446 127
= 313 1451
imp 1452 89
all 1453
imp 1454 89
+ 127 112
= 313 1456
imp 1455 1457
+ 1451 1
= 1459 51
imp 1460 89
all 1461
imp 1462 89
imp 1463 191
imp 1464 89
imp 1458 1465
imp 1466 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
= 17 0
imp 1471 1472
+ 597 112
= 1474 127
= 169 798
imp 1476 89
all 1477
imp 1478 89
imp 1479 297
all 1480
all 1481
* 1022 5
s 1483
= 1046 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 446
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 258 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 637 1323
imp 1510 89
all 1511
imp 1512 89
+ 1328 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1320 1522
imp 1523 89
imp 1524 89
imp 258 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
* 59 590
= 1534 17
imp 1535 89
imp 1146 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1509 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 710 1559
imp 1560 89
imp 1473 1561
imp 1562 89
imp 1563 89
imp 1467 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1457 89
all 1570
imp 1571 89
+ 112 17
= 313 1573
imp 1572 1574
+ 1456 1
= 1576 51
imp 1577 89
all 1578
imp 1579 89
imp 1580 191
imp 1581 89
imp 1575 1582
imp 1583 89
imp 501 1306
= 1312 127
imp 1509 1381
imp 1587 89
imp 1588 89
imp 1586 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 121 1603
imp 1604 89
imp 1585 1605
imp 1606 89
imp 1584 1607
imp 1569 1608
all 1609
all 1610
all 1611
all 1612
imp 457 201
imp 117 191
imp 1615 89
imp 1614 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
all 1621
all 1622
imp 201 1618
all 1624
all 1625
all 1626
imp 1251 1176
imp 1146 1628
imp 1249 1629
imp 1214 1630
imp 1178 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
= 51 0
imp 180 1640
= 1456 127
= 637 1484
imp 1643 89
all 1644
imp 1645 89
+ 1489 127
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1482 1655
imp 1656 89
imp 1657 89
imp 258 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
* 59 51
= 1667 17
imp 1668 89
imp 1146 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 1509 1675
imp 1676 89
imp 1677 89
imp 1642 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 92 1692
imp 1693 89
imp 1641 1694
imp 1695 89
all 1696
= 169 17
imp 1698 89
all 1699
imp 1700 89
imp 1701 1640
= 25 17
imp 1703 89
all 1704
imp 1705 89
= 1177 446
= 1046 1224
imp 1708 89
all 1709
imp 1710 89
+ 1229 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 1221 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1249 1672
imp 1732 89
imp 1733 89
imp 1731 1734
imp 1735 89
imp 1736 89
imp 1707 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1706 1751
imp 1752 89
imp 1702 1753
imp 1754 89
imp 1701 191
imp 1731 1275
imp 1757 89
imp 1758 89
imp 1707 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1706 1773
imp 1774 89
imp 1756 1775
imp 1776 89
= 740 112
imp 1778 89
all 1779
imp 1780 89
imp 1781 1306
= 113 112
imp 1783 89
all 1784
imp 1785 89
= 1312 590
imp 1214 1381
imp 1788 89
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1786 1804
imp 1805 89
imp 1782 1806
imp 1807 89
imp 1781 191
imp 1214 1406
imp 1810 89
imp 1811 89
imp 1787 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1786 1826
imp 1827 89
imp 1809 1828
imp 1829 89
imp 1830 104
imp 1808 1831
= 637 127
imp 1833 89
all 1834
imp 1835 89
imp 1836 1306
= 128 127
imp 1838 89
all 1839
imp 1840 89
= 1474 597
imp 1533 1378
imp 1843 89
imp 1844 89
imp 1348 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1841 1862
imp 1863 89
imp 1837 1864
imp 1865 89
imp 1836 191
imp 1533 1272
imp 1868 89
imp 1869 89
imp 1348 1870
imp 1871 89
imp 1872 89
imp 1842 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1841 1887
imp 1888 89
imp 1867 1889
imp 1890 89
imp 1891 104
imp 1866 1892
all 1893
= 1046 112
imp 1895 89
all 1896
imp 1897 89
imp 1898 1306
= 113 446
imp 1900 89
all 1901
imp 1902 89
= 1312 765
= 169 1047
imp 1905 89
all 1906
imp 1907 89
imp 1908 297
all 1909
all 1910
s 1179
* 1912 5
s 1913
= 1046 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 446
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1911 1928
imp 1929 89
imp 1930 89
imp 258 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 1381
imp 1940 89
imp 1941 89
imp 1904 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1903 1956
imp 1957 89
imp 1899 1958
imp 1959 89
imp 1898 191
imp 1939 1406
imp 1962 89
imp 1963 89
imp 1904 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1903 1978
imp 1979 89
imp 1961 1980
imp 1981 89
imp 1982 104
imp 1960 1983
all 1984
all 1985
hyp
spec 1432 5 1987
spec 1986 5 1988
spec 1894 1 1989
spec 1832 51 1990
+ 51 17
= 313 1992
imp 1993 89
all 1994
imp 1995 89
+ 51 5
= 1997 1997
imp 1996 1998
+ 1992 1
= 2000 51
imp 2001 89
all 2002
imp 2003 89
imp 2004 1306
imp 2005 89
imp 1999 2006
imp 2007 89
+ 51 112
= 313 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 1993
+ 2009 1
= 2015 51
imp 2016 89
all 2017
imp 2018 89
imp 2019 191
imp 2020 89
imp 2014 2021
imp 2022 89
imp 1607 89
imp 2023 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
+ 51 127
= 313 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 2010
+ 2030 1
= 2036 51
imp 2037 89
all 2038
imp 2039 89
imp 2040 191
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2044 1564
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2023 1607
imp 2049 2050
+ 51 446
= 313 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 2031
+ 2052 1
= 2058 51
imp 2059 89
all 2060
imp 2061 89
imp 2062 191
imp 2063 89
imp 2057 2064
imp 2065 89
= 7 446
imp 2067 89
all 2068
imp 2069 89
imp 2070 1472
+ 446 1
= 2072 5
imp 2073 89
all 2074
imp 2075 89
+ 765 112
= 2077 127
= 637 1914
imp 2079 89
all 2080
imp 2081 89
+ 1919 127
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2090 89
imp 1911 2091
imp 2092 89
imp 2093 89
imp 258 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 1539
imp 2103 89
imp 2104 89
imp 1509 2105
imp 2106 89
imp 2107 89
imp 2078 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2076 2122
imp 2123 89
imp 2071 2124
imp 2125 89
imp 2126 89
imp 2066 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 1471 1306
imp 1509 1845
imp 2134 89
imp 2135 89
imp 1475 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 710 2150
imp 2151 89
imp 2133 2152
imp 2153 89
imp 2044 2154
imp 2132 2155
all 2156
all 2051
all 2158
spec 1612 51 1987
spec 2159 5 2160
spec 2157 1 2161
spec 2051 5 2162
mp 2029 2163 1987
imp 1993 2023
= 8 2009
= 25 2030
imp 2167 89
all 2168
imp 2169 89
imp 2170 2166
= 2036 17
imp 2172 89
all 2173
imp 2174 89
imp 2175 191
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2166 2179
all 2180
spec 1626 1997 1987
spec 2181 51 2182
spec 2165 5 2183
refl 1997
law 2185
mp 1998 2184 2186
mp 2008 2164 2187
mp 1777 1991 2188
spec 1696 5 1987
mp 1755 2189 2190
intro 2191
gen 2192
gen 2193
intro 2194
spec 892 1 1987
* 52 51
= 2197 1
+ 5 0
= 2199 5
+ 17 0
= 2201 17
= 1667 5
imp 1781 1640
imp 1372 1672
imp 2205 89
imp 2206 89
imp 1214 2207
imp 2208 89
imp 2209 89
imp 1787 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 1786 2224
imp 2225 89
imp 2204 2226
imp 2227 89
imp 2203 2228
imp 917 2229
imp 1016 2230
imp 1016 2231
imp 2202 2232
+ 112 0
= 2234 112
= 1046 1121
imp 2236 89
all 2237
imp 2238 89
+ 1126 446
= 17 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 2247 89
imp 1119 2248
imp 2249 89
imp 2250 89
imp 258 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 637 1121
imp 2260 89
all 2261
imp 2262 89
+ 1126 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 1119 2272
imp 2273 89
imp 2274 89
imp 258 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 1836 1640
imp 1533 1672
imp 2285 89
imp 2286 89
imp 1348 2287
imp 2288 89
imp 2289 89
imp 1842 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 1841 2304
imp 2305 89
imp 2284 2306
imp 2307 89
imp 1668 2308
imp 917 2309
imp 2283 2310
imp 2259 2311
imp 2235 2312
all 2313
+ 127 0
= 2315 127
= 1046 446
imp 2317 89
all 2318
imp 2319 89
imp 2320 1640
= 2072 446
imp 2322 89
all 2323
imp 2324 89
= 2077 765
imp 2102 1672
imp 2327 89
imp 2328 89
imp 1939 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2321 2348
imp 2349 89
imp 1668 2350
imp 917 2351
imp 1666 2352
imp 1509 2353
imp 2316 2354
all 2355
all 2356
+ 848 1
= 2358 590
imp 2359 89
all 2360
imp 2361 89
imp 2362 1640
= 1030 590
imp 2364 89
all 2365
imp 2366 89
= 1035 798
= 1046 1087
imp 2369 89
all 2370
imp 2371 89
+ 1092 446
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
imp 2380 89
imp 1083 2381
imp 2382 89
imp 2383 89
imp 258 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 1112 1672
imp 2393 89
imp 2394 89
imp 2392 2395
imp 2396 89
imp 2397 89
imp 2368 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2367 2412
imp 2413 89
imp 2363 2414
imp 2415 89
imp 1668 2416
imp 1146 2417
imp 1249 2418
imp 1731 2419
imp 1707 2420
all 2421
all 2422
all 2423
= 1023 597
imp 2425 89
all 2426
imp 2427 89
imp 2428 1028
+ 597 1
= 2430 597
imp 2431 89
all 2432
imp 2433 89
+ 1036 112
= 2435 1036
= 637 1050
imp 2437 89
all 2438
imp 2439 89
+ 1055 127
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 2448 89
imp 1045 2449
imp 2450 89
imp 2451 89
imp 258 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 1152
imp 2461 89
imp 2462 89
imp 1075 2463
imp 2464 89
imp 2465 89
imp 2436 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2434 2480
imp 2481 89
imp 2429 2482
imp 2483 89
imp 1251 2484
imp 1146 2485
imp 1372 2486
imp 1214 2487
imp 1787 2488
all 2489
all 2490
all 2491
all 2492
= 1177 597
+ 1222 1
= 2495 590
imp 2496 89
all 2497
imp 2498 89
imp 2499 1028
= 1030 765
imp 2501 89
all 2502
imp 2503 89
= 1035 1179
v n16
= 169 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 297
all 2511
all 2512
s 1076
* 2514 5
s 2515
= 1046 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 446
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
imp 2529 89
imp 2513 2530
imp 2531 89
imp 2532 89
imp 258 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 1155
imp 2542 89
imp 2543 89
imp 2505 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2504 2558
imp 2559 89
imp 2500 2560
imp 2561 89
imp 1251 2562
imp 1146 2563
imp 1249 2564
imp 1348 2565
imp 2494 2566
all 2567
all 2568
all 2569
all 2570
all 2571
spec 1638 5 1987
spec 2572 5 2573
spec 2493 51 2574
spec 2424 0 2575
spec 2357 1 2576
spec 2314 1 2577
spec 2233 51 2578
add0 5
law 2580
mp 2200 2579 2581
mp 847 2582 1987
mp 847 2583 1987
mp 312 2584 1987
* 5 51
* 2586 51
= 2587 1
spec 53 1 1987
= 2587 52
refl 2197
law 2591
subst 2590 52 1 2589 2592
subst 2588 52 1 2589 2593
mp 2198 2585 2594
mp 1755 1987 2595
intro 2596
gen 2597
mp 891 2196 2598
intro 2599
dne 2600
gen 2601
mp 1697 2195 2602
intro 2603
spec 181 590 1987
= 2495 597
imp 2606 89
all 2607
imp 2608 89
= 2430 5
imp 2610 89
all 2611
imp 2612 89
= 2495 5
imp 2614 89
all 2615
imp 2616 89
imp 2613 2617
imp 2609 2618
+ 1187 1
= 2620 17
imp 2621 89
all 2622
imp 2623 89
= 2620 5
imp 2625 89
all 2626
imp 2627 89
imp 108 2628
imp 2624 2629
all 2630
spec 125 848 1987
spec 2631 446 2632
spec 2619 590 2633
mp 1027 2634 1987
spec 1032 112 1987
mp 1178 2636 1987
intro 2637
mp 1034 2635 2638
mp 2428 2605 2639
intro 2640
dne 2641
intro 2642
mp 1029 1987 2643
+ 765 590
= 2645 798
= 740 1189
imp 2647 89
all 2648
imp 2649 89
+ 1194 112
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 2658 89
imp 1186 2659
imp 2660 89
imp 2661 89
imp 258 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
* 59 597
= 2671 17
imp 2672 89
imp 2670 2673
imp 2674 89
imp 2675 89
imp 2102 2676
imp 2677 89
imp 2678 89
imp 2392 2679
imp 2680 89
imp 2681 89
imp 2646 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
spec 1170 112 1987
+ 597 446
= 2695 765
= 1023 1914
imp 2697 89
all 2698
imp 2699 89
+ 1919 597
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 1911 2709
imp 2710 89
imp 2711 89
imp 258 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 740 1224
imp 2721 89
all 2722
imp 2723 89
+ 1229 112
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 89
imp 1221 2733
imp 2734 89
imp 2735 89
imp 258 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 1534 127
imp 2745 89
imp 2744 2746
imp 2747 89
imp 2748 89
imp 1533 2749
imp 2750 89
imp 2751 89
imp 2720 2752
imp 2753 89
imp 2754 89
imp 2696 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
spec 2691 17 1987
+ 590 127
= 2765 597
= 2358 1323
imp 2767 89
all 2768
imp 2769 89
+ 1328 590
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 89
imp 1320 2779
imp 2780 89
imp 2781 89
imp 258 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
= 740 1484
imp 2791 89
all 2792
imp 2793 89
+ 1489 112
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 89
imp 1482 2803
imp 2804 89
imp 2805 89
imp 258 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
* 70 446
= 2815 112
imp 2816 89
imp 2814 2817
imp 2818 89
imp 2819 89
imp 1214 2820
imp 2821 89
imp 2822 89
imp 2790 2823
imp 2824 89
imp 2825 89
imp 2766 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
spec 2761 5 1987
spec 2829 1 1987
mp 1178 1987 1987
mp 1214 1987 1987
mp 1249 1987 1987
mp 1146 1987 1987
mp 1251 2837 1987
intro 2838
mp 1271 2836 2839
intro 2840
mp 1274 2835 2841
intro 2842
mp 1277 2834 2843
intro 2844
mp 1280 2833 2845
intro 2846
mp 2831 2832 2847
intro 2848
mp 2763 2764 2849
intro 2850
mp 2693 2694 2851
intro 2852
intro 2853
mp 1173 2644 2854
intro 2855
intro 2856
intro 2857
intro 2858
intro 2859
intro 2860
gen 2861
gen 2862
gen 2863
gen 2864
gen 2865
gen 2866
gen 2867
mp 1639 2604 2868
intro 2869
imp 1444 89
all 2871
= 25 446
imp 2873 89
all 2874
imp 2875 89
imp 2876 442
= 2072 17
imp 2878 89
all 2879
imp 2880 89
imp 2881 191
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
spec 1622 17 1987
spec 2888 5 2889
= 128 446
imp 2891 89
all 2892
imp 2893 89
imp 2894 1308
= 2072 127
imp 2896 89
all 2897
imp 2898 89
imp 2899 191
imp 2900 89
imp 2895 2901
imp 2902 89
= 25 18
= 13 42
= 5 17
imp 2905 2906
spec 46 1 1987
spec 45 5 2908
spec 2907 17 2909
= 135 1
= 1 1573
refl 18
law 2913
subst 2912 18 112 1987 2914
mp 1440 1987 1987
intro 2916
intro 2917
mp 1443 1987 2918
intro 2919
dne 2920
spec 1309 5 1987
mp 1434 2922 1987
intro 2923
mp 1311 2921 2924
subst 2911 112 18 2915 2925
mp 2904 2910 2926
subst 2903 1 5 2927 1987
mp 1439 1987 2928
intro 2929
gen 2930
mp 2872 2890 2931
intro 2932
dne 2933
intro 2934
gen 2935
gen 2936
gen 2937
mp 1627 2870 2938
intro 2939
imp 369 361
spec 206 5 1987
spec 2941 1 2942
mp 200 2943 1987
imp 2872 89
spec 2871 1 1987
intro 1987
mp 1614 1987 2947
mp 117 1987 1987
intro 2949
dne 2950
intro 2951
mp 1615 2948 2952
intro 2953
mp 1618 2946 2954
intro 2955
mp 2945 1987 2956
intro 2957
gen 2958
mp 203 2944 2959
intro 2960
dne 2961
mp 1621 1987 2962
intro 2963
+ 1 0
= 2965 5
imp 204 2966
= 0 0
imp 108 2968
imp 2969 89
imp 2967 2970
imp 2971 89
spec 1619 0 1987
= 2199 1
spec 214 1 1987
spec 213 5 2975
mp 204 2976 1987
mp 108 2977 1987
add0 1
law 2979
subst 2974 1 5 2978 2980
intro 2981
mp 2967 1987 2982
refl 0
law 2984
intro 2985
mp 2969 2983 2986
intro 2987
mp 2972 2973 2988
intro 2989
mp 1621 1987 2990
intro 2991
mp 200 2964 2992
intro 2993
dne 2994
gen 2995
gen 2996
mp 1623 2940 2997
intro 2998
= 169 127
imp 3000 89
all 3001
imp 3002 89
imp 3003 1472
= 128 17
imp 3005 89
all 3006
imp 3007 89
= 1474 446
imp 1731 1542
imp 3010 89
imp 3011 89
imp 3009 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3008 3026
imp 3027 89
imp 3004 3028
imp 3029 89
= 112 0
imp 2070 3031
imp 1146 2673
imp 3033 89
imp 3034 89
imp 2102 3035
imp 3036 89
imp 3037 89
imp 1509 3038
imp 3039 89
imp 3040 89
imp 2078 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 2076 3055
imp 3056 89
imp 3032 3057
imp 3058 89
= 1997 1456
imp 1455 3060
imp 1463 1306
imp 3062 89
imp 3061 3063
imp 3064 89
+ 590 446
= 313 3066
imp 3067 89
all 3068
imp 3069 89
= 1997 1451
imp 3070 3071
+ 3066 1
= 3073 51
imp 3074 89
all 3075
imp 3076 89
imp 3077 1306
imp 3078 89
imp 3072 3079
imp 3080 89
imp 3070 1452
imp 3077 191
imp 3083 89
imp 3082 3084
imp 3085 89
imp 3086 104
imp 3081 3087
+ 597 590
= 313 3089
imp 3090 89
all 3091
imp 3092 89
= 1997 3066
imp 3093 3094
+ 3089 1
= 3096 51
imp 3097 89
all 3098
imp 3099 89
imp 3100 1306
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3093 3067
imp 3100 191
imp 3106 89
imp 3105 3107
imp 3108 89
imp 3109 104
imp 3104 3110
all 3111
+ 765 597
= 113 3113
imp 3114 89
all 3115
imp 3116 89
= 18 3089
imp 3117 3118
+ 3113 1
= 3120 112
imp 3121 89
all 3122
imp 3123 89
imp 3124 1306
imp 3125 89
imp 3119 3126
imp 3127 89
= 25 3089
imp 3117 3129
imp 3124 191
imp 3131 89
imp 3130 3132
imp 3133 89
imp 3134 104
imp 3128 3135
all 3136
all 3137
spec 1449 1456 1987
spec 3138 51 3139
spec 3112 1 3140
spec 3088 5 3141
mp 1467 3142 1987
mp 3065 3143 1987
subst 3059 1 5 3144 1987
intro 3145
mp 1563 1987 1987
intro 3147
intro 3148
mp 1565 1987 3149
intro 3150
dne 3151
mp 1563 3146 3152
intro 3153
mp 1467 1987 1987
intro 3155
intro 3156
mp 1565 1987 3157
intro 3158
dne 3159
mp 1467 3154 3160
intro 3161
mp 1566 3162 1987
mp 3030 1987 3163
intro 3164
gen 3165
mp 1568 1987 3166
intro 3167
dne 3168
intro 3169
intro 3170
gen 3171
gen 3172
gen 3173
gen 3174
mp 1613 2999 3175
intro 3176
imp 132 89
= 18 25
+ 1 112
= 3180 13
= 112 5
imp 3181 3182
all 3183
spec 46 5 1987
spec 3184 1 3185
spec 44 17 3186
= 1573 1
= 1 135
imp 2076 89
= 8 446
imp 3191 89
all 3192
imp 3193 89
imp 3190 3194
spec 206 112 1987
spec 3195 17 3196
mp 3178 3197 1987
mp 1311 2921 3198
refl 25
law 3200
subst 3189 25 112 3199 3201
mp 1435 1987 1987
intro 3203
intro 3204
mp 1438 1987 3205
intro 3206
dne 3207
mp 1311 3208 3198
subst 3188 112 25 3202 3209
mp 3179 3187 3210
mp 104 1987 3211
intro 3212
= 17 1
= 1 5
mp 1441 1987 1987
intro 3216
intro 3217
mp 1443 1987 3218
intro 3219
dne 3220
mp 132 3221 1987
refl 1
law 3223
subst 3215 1 0 3222 3224
mp 1436 1987 1987
intro 3226
intro 3227
mp 1438 1987 3228
intro 3229
dne 3230
mp 132 3231 1987
subst 3214 0 1 3225 3232
mp 104 1987 3233
intro 3234
mp 3178 3213 3235
intro 3236
dne 3237
intro 3238
intro 3239
gen 3240
gen 3241
gen 3242
gen 3243
mp 1450 3177 3244
intro 3245
imp 1305 89
= 1046 5
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3252 3194
spec 240 112 1987
spec 3253 17 3254
mp 3247 3255 1987
imp 2744 89
all 3257
spec 892 127 1987
= 112 17
= 127 112
imp 1146 89
all 3262
spec 892 17 1987
= 446 127
= 69 193
imp 3266 89
all 3267
= 59 0
imp 3269 89
spec 198 59 1987
= 0 59
= 0 1
imp 3273 89
imp 326 3274
spec 189 0 1987
spec 3275 59 3276
= 313 148
imp 3278 89
all 3279
imp 3280 89
imp 326 3281
imp 571 3282
spec 333 5 1987
spec 3283 1 3284
= 740 1323
imp 3286 89
all 3287
imp 3288 89
+ 1328 112
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 1320 3298
imp 3299 89
imp 3300 89
imp 258 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 326
spec 991 590 1987
spec 3310 5 3311
mp 1372 3312 1987
mp 322 3285 3313
imp 2814 326
spec 991 112 1987
spec 3315 1 3316
mp 1146 3317 1987
mp 326 3314 3318
mp 330 3277 3319
= 1 69
refl 59
law 3322
subst 3321 59 0 1987 3323
mp 3272 3320 3324
intro 3325
mp 3270 3271 3326
= 590 446
* 590 193
* 446 193
= 3329 3330
* 597 193
= 3332 3329
= 597 590
imp 3333 3334
* 765 193
= 3336 221
= 765 5
imp 3337 3338
all 3339
spec 229 590 1987
spec 3340 446 3341
spec 3335 1 3342
* 597 1
* 590 1
= 3344 3345
* 597 430
= 3347 1
* 69 590
* 446 69
* 430 597
= 3351 1
= 127 1
* 69 446
* 430 590
= 3355 1
* 17 446
* 5 3357
* 590 430
= 1 3359
= 3359 1
* 5 17
* 446 3362
* 17 112
* 590 3364
= 3365 1
* 446 17
* 5 3367
* 590 112
* 17 3369
= 3370 70
* 1 590
= 3345 3372
spec 66 446 1987
spec 3373 17 3374
refl 3368
law 3376
subst 3371 3367 3357 3375 3377
* 5 446
* 3379 17
* 17 590
* 3381 1
* 17 3345
= 3382 3383
* 148 1
* 112 59
= 3385 3386
all 3387
spec 86 5 1987
spec 3388 446 3389
spec 3384 17 3390
* 446 5
* 3392 17
* 590 17
* 3394 112
* 1 112
= 3395 3396
spec 3373 5 3374
refl 3393
law 3399
subst 3397 3392 3379 3398 3400
= 1 3395
* 3394 1
* 590 70
= 3403 3404
* 597 5
* 3406 1
* 597 59
= 3407 3408
all 3409
spec 86 446 1987
spec 3410 5 3411
spec 3405 17 3412
subst 3402 3393 3363 3413 3400
subst 3366 3393 3380 3401 3414
subst 3366 3380 3368 3391 3415
subst 3366 3368 3358 3378 3416
= 3359 3345
= 335 3396
spec 66 17 1987
spec 3419 5 3420
refl 3350
law 3422
subst 3418 69 3362 3421 3423
subst 3361 3363 3358 3417 3424
subst 3360 3350 3358 3425 3423
* 3362 446
* 3364 1
* 17 335
= 3428 3429
spec 3388 17 3389
spec 3430 446 3431
= 3355 3372
refl 3354
law 3434
subst 3433 69 3362 3421 3435
subst 3356 3427 3358 3432 3436
subst 3356 3358 3350 3426 3437
= 1 3355
= 2358 1914
imp 3440 89
all 3441
imp 3442 89
+ 1919 590
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3443 3449
imp 3450 89
imp 3451 89
imp 1911 3452
imp 3453 89
imp 3454 89
imp 258 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
+ 597 127
= 3464 765
= 2620 765
imp 3466 89
all 3467
imp 3468 89
= 446 0
imp 3469 3470
+ 765 1
= 3472 798
imp 3473 89
all 3474
imp 3475 89
+ 1179 112
= 3477 1084
v n17
= 169 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 297
all 3484
all 3485
s 1038
* 3487 5
s 3488
= 1046 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 446
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 3486 3503
imp 3504 89
imp 3505 89
imp 258 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 637 2516
imp 3515 89
all 3516
imp 3517 89
+ 2521 127
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 2513 3527
imp 3528 89
imp 3529 89
imp 258 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
* 59 798
= 3539 17
imp 3540 89
imp 1146 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
imp 3514 3547
imp 3548 89
imp 3549 89
imp 3478 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3476 3564
imp 3565 89
imp 3471 3566
imp 3567 89
+ 1321 1
= 3569 798
imp 3570 89
all 3571
imp 3572 89
= 590 0
imp 3573 3574
+ 798 1
= 3576 1036
imp 3577 89
all 3578
imp 3579 89
+ 1084 112
= 3581 1047
v n18
= 169 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 297
all 3588
all 3589
s 2506
* 3591 5
s 3592
= 1046 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 446
= 17 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
imp 3606 89
imp 3590 3607
imp 3608 89
imp 3609 89
imp 258 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
= 637 3489
imp 3619 89
all 3620
imp 3621 89
+ 3494 127
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 3486 3631
imp 3632 89
imp 3633 89
imp 258 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
* 59 1036
= 3643 17
imp 3644 89
imp 1146 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 3618 3651
imp 3652 89
imp 3653 89
imp 3582 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3580 3668
imp 3669 89
imp 3575 3670
imp 3671 89
+ 765 446
= 3673 798
= 1023 1087
imp 3675 89
all 3676
imp 3677 89
+ 1092 597
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 1083 3687
imp 3688 89
imp 3689 89
imp 258 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
* 335 590
= 3699 127
imp 2744 3700
imp 3463 3701
imp 3698 3702
imp 3674 3703
imp 3672 3704
+ 1912 1
= 3706 1036
imp 3707 89
all 3708
imp 3709 89
= 597 0
imp 3710 3711
+ 1036 1
= 3713 1179
imp 3714 89
all 3715
imp 3716 89
+ 1047 112
= 3718 1076
v n19
= 169 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 297
all 3725
all 3726
s 3479
* 3728 5
s 3729
= 1046 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 446
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3727 3744
imp 3745 89
imp 3746 89
imp 258 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
= 637 3593
imp 3756 89
all 3757
imp 3758 89
+ 3598 127
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
imp 3767 89
imp 3590 3768
imp 3769 89
imp 3770 89
imp 258 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
* 59 1179
= 3780 17
imp 3781 89
imp 1146 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 89
imp 3755 3788
imp 3789 89
imp 3790 89
imp 3719 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3717 3805
imp 3806 89
imp 3712 3807
imp 3808 89
+ 798 590
= 3810 1036
= 2495 1050
imp 3812 89
all 3813
imp 3814 89
+ 1055 765
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 1045 3824
imp 3825 89
imp 3826 89
imp 258 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
= 2671 446
imp 2670 3836
imp 1112 3837
imp 3835 3838
imp 3811 3839
imp 3809 3840
all 3841
+ 1085 1
= 3843 1179
imp 3844 89
all 3845
imp 3846 89
= 765 0
imp 3847 3848
+ 1179 1
= 3850 1084
imp 3851 89
all 3852
imp 3853 89
+ 1076 112
= 3855 1038
v n20
= 169 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 297
all 3862
all 3863
s 3583
* 3865 5
s 3866
= 1046 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 446
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3864 3881
imp 3882 89
imp 3883 89
imp 258 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
= 637 3730
imp 3893 89
all 3894
imp 3895 89
+ 3735 127
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 3727 3905
imp 3906 89
imp 3907 89
imp 258 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
* 59 1084
= 3917 17
imp 3918 89
imp 1146 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 3924 89
imp 3892 3925
imp 3926 89
imp 3927 89
imp 3856 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3854 3942
imp 3943 89
imp 3849 3944
imp 3945 89
+ 1036 597
= 3947 1179
imp 3309 1148
imp 2460 3949
imp 2541 3950
imp 3948 3951
imp 3946 3952
all 3953
all 3954
+ 1048 1
= 3956 1084
imp 3957 89
all 3958
imp 3959 89
= 798 0
imp 3960 3961
+ 1084 1
= 3963 1047
imp 3964 89
all 3965
imp 3966 89
+ 1038 112
= 3968 2506
v n21
= 169 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 297
all 3975
all 3976
s 3720
* 3978 5
s 3979
= 1046 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 446
= 17 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
imp 3993 89
imp 3977 3994
imp 3995 89
imp 3996 89
imp 258 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
= 637 3867
imp 4006 89
all 4007
imp 4008 89
+ 3872 127
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4016 89
imp 4017 89
imp 3864 4018
imp 4019 89
imp 4020 89
imp 258 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
* 59 1047
= 4030 17
imp 4031 89
imp 1146 4032
imp 4033 89
imp 4034 89
imp 4029 4035
imp 4036 89
imp 4037 89
imp 4005 4038
imp 4039 89
imp 4040 89
imp 3969 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 3967 4055
imp 4056 89
imp 3962 4057
imp 4058 89
imp 1146 3540
imp 3538 4060
imp 3514 4061
imp 3478 4062
imp 4059 4063
all 4064
all 4065
all 4066
+ 2514 1
= 4068 1047
imp 4069 89
all 4070
imp 4071 89
imp 4072 1028
+ 1047 1
= 4074 1076
imp 4075 89
all 4076
imp 4077 89
+ 2506 112
= 4079 3479
v n22
= 169 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 297
all 4086
all 4087
s 3857
* 4089 5
s 4090
= 1046 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 446
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
imp 4104 89
imp 4088 4105
imp 4106 89
imp 4107 89
imp 258 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
= 637 3980
imp 4117 89
all 4118
imp 4119 89
+ 3985 127
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 3977 4129
imp 4130 89
imp 4131 89
imp 258 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 1152
imp 4141 89
imp 4142 89
imp 4116 4143
imp 4144 89
imp 4145 89
imp 4080 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4078 4160
imp 4161 89
imp 4073 4162
imp 4163 89
imp 3642 1252
imp 3618 4165
imp 3582 4166
imp 4164 4167
all 4168
all 4169
all 4170
all 4171
+ 3487 1
= 4173 590
imp 4174 89
all 4175
imp 4176 89
imp 4177 1028
= 1030 1038
imp 4179 89
all 4180
imp 4181 89
= 1035 3583
v n23
= 169 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 297
all 4189
all 4190
s 3970
* 4192 5
s 4193
= 1046 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 446
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
imp 4207 89
imp 4191 4208
imp 4209 89
imp 4210 89
imp 258 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 1155
imp 4220 89
imp 4221 89
imp 4183 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4182 4236
imp 4237 89
imp 4178 4238
imp 4239 89
= 1177 1076
imp 3755 1253
imp 4241 4242
imp 4240 4243
all 4244
all 4245
all 4246
all 4247
all 4248
spec 1262 765 1987
spec 4249 597 4250
spec 4172 446 4251
spec 4067 127 4252
spec 3955 112 4253
spec 3842 17 4254
spec 3705 5 4255
mp 3568 4256 1987
mp 3465 4257 1987
mp 3463 4258 1987
mp 1348 4259 1987
mp 1666 4260 1987
subst 3439 3354 112 4261 3435
subst 3353 3354 3350 3438 4262
imp 3469 3574
imp 3538 3648
imp 4265 89
imp 4266 89
imp 3514 4267
imp 4268 89
imp 4269 89
imp 3478 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 3476 4284
imp 4285 89
imp 4264 4286
imp 4287 89
imp 3573 3711
imp 3642 3785
imp 4290 89
imp 4291 89
imp 3618 4292
imp 4293 89
imp 4294 89
imp 3582 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 3580 4309
imp 4310 89
imp 4289 4311
imp 4312 89
* 335 597
= 4314 127
imp 2744 4315
imp 3463 4316
imp 3698 4317
imp 3674 4318
imp 4313 4319
imp 3710 3848
imp 3779 3922
imp 4322 89
imp 4323 89
imp 3755 4324
imp 4325 89
imp 4326 89
imp 3719 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 3717 4341
imp 4342 89
imp 4321 4343
imp 4344 89
= 1147 446
imp 2670 4346
imp 1112 4347
imp 3835 4348
imp 3811 4349
imp 4345 4350
all 4351
imp 3847 3961
imp 3916 4035
imp 4354 89
imp 4355 89
imp 3892 4356
imp 4357 89
imp 4358 89
imp 3856 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 3854 4373
imp 4374 89
imp 4353 4375
imp 4376 89
imp 3309 3540
imp 2460 4378
imp 2541 4379
imp 3948 4380
imp 4377 4381
all 4382
all 4383
= 1036 0
imp 3960 4385
* 59 1076
= 4387 17
imp 4388 89
imp 1146 4389
imp 4390 89
imp 4391 89
imp 4029 4392
imp 4393 89
imp 4394 89
imp 4005 4395
imp 4396 89
imp 4397 89
imp 3969 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 3967 4412
imp 4413 89
imp 4386 4414
imp 4415 89
imp 1146 3644
imp 3538 4417
imp 3514 4418
imp 3478 4419
imp 4416 4420
all 4421
all 4422
all 4423
spec 4172 590 4251
spec 4424 127 4425
spec 4384 112 4426
spec 4352 17 4427
spec 4320 5 4428
mp 4288 4429 1987
mp 3465 4430 1987
mp 3463 4431 1987
mp 1348 4432 1987
mp 1666 4433 1987
subst 3352 112 3350 4263 4434
* 5 3381
= 1 3351
* 3362 590
spec 3430 590 3431
* 1 597
= 3351 4440
refl 3349
law 4442
subst 4441 69 3362 3421 4443
subst 3352 4438 4436 4439 4444
subst 4437 3349 4436 4445 4443
* 590 3362
* 597 3364
= 4448 1
* 5 3394
* 597 112
* 17 4451
= 4452 70
= 3344 4440
spec 66 590 1987
spec 4454 17 4455
refl 4450
law 4457
subst 4453 3394 3381 4456 4458
* 5 590
* 4460 17
* 17 597
* 4462 1
* 17 3344
= 4463 4464
spec 3388 590 3389
spec 4465 17 4466
* 590 5
* 4468 17
* 597 17
* 4470 112
= 4471 3396
spec 4454 5 4455
refl 4469
law 4474
subst 4472 4468 4460 4473 4475
= 1 4471
* 4470 1
* 597 70
= 4478 4479
* 765 5
* 4481 1
* 765 59
= 4482 4483
all 4484
spec 86 590 1987
spec 4485 5 4486
spec 4480 17 4487
subst 4477 4469 4447 4488 4475
subst 4449 4469 4461 4476 4489
subst 4449 4461 4450 4467 4490
subst 4449 4450 4436 4459 4491
= 3347 3344
* 590 69
refl 4494
law 4495
subst 4493 69 3362 3421 4496
subst 3348 4447 4436 4492 4497
subst 3348 4436 3349 4446 4498
subst 3348 3349 3350 4435 4499
subst 3346 69 193 1987 4500
mp 3331 3343 4501
mp 3328 1987 4502
intro 4503
gen 4504
mp 3268 3327 4505
intro 4506
dne 4507
mp 3265 1987 4508
intro 4509
gen 4510
mp 3263 3264 4511
intro 4512
dne 4513
mp 3261 1987 4514
intro 4515
gen 4516
mp 3258 3259 4517
intro 4518
dne 4519
mp 3260 1987 4520
intro 4521
gen 4522
mp 3258 3259 4523
intro 4524
dne 4525
mp 37 1987 4526
intro 4527
gen 4528
mp 1310 3256 4529
intro 4530
dne 4531
mp 104 1987 4532
intro 4533
= 1046 127
imp 4535 89
all 4536
imp 4537 89
imp 4538 191
= 1474 765
imp 1939 1870
imp 4541 89
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 2894 4557
imp 4558 89
imp 4539 4559
imp 4560 89
imp 4561 191
imp 4538 4562
= 2358 17
imp 4564 89
all 4565
imp 4566 89
imp 4567 191
= 25 590
imp 4569 89
all 4570
imp 4571 89
= 1177 798
imp 2392 1275
imp 4574 89
imp 4575 89
imp 4573 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4572 4590
imp 4591 89
imp 4568 4592
imp 4593 89
imp 4594 191
imp 4567 4595
all 4596
spec 1300 112 1987
spec 4597 17 4598
spec 4563 1 4599
mp 1305 4600 1987
mp 1427 4601 1987
subst 3215 1 0 4602 3224
spec 4563 5 4599
mp 1305 4604 1987
mp 1402 4605 1987
subst 3214 0 1 4603 4606
mp 104 1987 4607
intro 4608
mp 3247 4534 4609
intro 4610
dne 4611
intro 4612
intro 4613
gen 4614
gen 4615
gen 4616
gen 4617
mp 1433 3246 4618
intro 4619
mp 1268 1987 1987
intro 4621
intro 4622
mp 1295 1987 4623
intro 4624
dne 4625
mp 1267 4626 1987
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
mp 1301 4620 4632
intro 4633
mp 1173 1987 1987
intro 4635
intro 4636
mp 1175 1987 4637
intro 4638
dne 4639
mp 1034 4640 2638
= 3354 112
= 3355 127
* 127 112
* 4644 597
= 4645 446
* 446 127
* 4647 765
= 4648 590
* 590 446
* 4650 798
= 4651 1
= 1 597
= 2620 1050
imp 4654 89
all 4655
imp 4656 89
+ 1055 798
= 17 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 89
imp 1045 4666
imp 4667 89
imp 4668 89
imp 258 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 3569 2516
imp 4678 89
all 4679
imp 4680 89
+ 2521 1036
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 2513 4690
imp 4691 89
imp 4692 89
imp 258 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
= 740 2516
imp 4702 89
all 4703
imp 4704 89
+ 2521 112
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 2513 4714
imp 4715 89
imp 4716 89
imp 258 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
= 597 1
imp 4725 4726
imp 4701 4727
= 740 3489
imp 4729 89
all 4730
imp 4731 89
+ 3494 112
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 3486 4741
imp 4742 89
imp 4743 89
imp 258 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 104
imp 3642 4753
all 4754
spec 1020 1036 1987
spec 4755 590 4756
spec 4728 17 4757
mp 4677 4758 1987
mp 1075 4759 1987
refl 590
law 4761
subst 4653 590 17 4760 4762
* 1 446
* 4764 798
= 4765 112
= 1 590
= 2495 1087
imp 4768 89
all 4769
imp 4770 89
+ 1092 765
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 1083 4780
imp 4781 89
imp 4782 89
imp 258 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
= 740 1050
imp 4792 89
all 4793
imp 4794 89
+ 1055 112
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 1045 4804
imp 4805 89
imp 4806 89
imp 258 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
= 590 1
imp 4815 4816
imp 4677 4817
imp 4725 104
imp 3538 4819
all 4820
spec 1020 798 1987
spec 4821 446 4822
spec 4818 5 4823
mp 4791 4824 1987
mp 1112 4825 1987
refl 446
law 4827
subst 4767 446 5 4826 4828
* 70 798
= 4830 112
= 1 446
= 1023 1323
imp 4833 89
all 4834
imp 4835 89
+ 1328 597
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 1320 4845
imp 4846 89
imp 4847 89
imp 258 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 2495 1914
imp 4857 89
all 4858
imp 4859 89
+ 1919 765
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 89
imp 1911 4869
imp 4870 89
imp 4871 89
imp 258 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
= 740 1914
imp 4881 89
all 4882
imp 4883 89
+ 1919 112
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 1911 4893
imp 4894 89
imp 4895 89
imp 258 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 446 1
imp 4904 4905
imp 4880 4906
= 740 1087
imp 4908 89
all 4909
imp 4910 89
+ 1092 112
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 1083 4920
imp 4921 89
imp 4922 89
imp 258 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 104
imp 1112 4932
all 4933
spec 1020 597 1987
spec 4934 127 4935
spec 4907 1 4936
mp 4856 4937 1987
imp 589 297
all 4939
all 4940
* 380 5
s 4942
= 637 4943
imp 4944 89
all 4945
imp 4946 89
* 1 4943
+ 4948 127
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4947 4954
imp 4955 89
imp 4956 89
imp 4941 4957
imp 4958 89
imp 4959 89
imp 258 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
+ 798 597
= 1035 4969
+ 1 127
+ 1 765
= 4971 4972
= 127 765
imp 4973 4974
+ 1 446
= 4976 13
= 446 5
imp 4977 4978
all 4979
spec 46 112 1987
spec 4980 597 4981
spec 4975 798 4982
+ 1036 127
= 4984 1
+ 1036 765
= 1 4986
refl 4969
law 4988
subst 4987 4969 1036 1987 4989
subst 4985 1036 4969 4990 1987
mp 4970 4983 4991
subst 4968 112 597 4992 1987
mp 3309 4938 4993
refl 127
law 4995
subst 4832 127 1 4994 4996
subst 4831 1 127 4997 1987
subst 4766 5 446 4829 4998
subst 4652 17 590 4763 4999
intro 5000
mp 1148 1987 1987
intro 5002
intro 5003
mp 1150 1987 5004
intro 5005
dne 5006
mp 1148 5001 5007
intro 5008
intro 2837
intro 5010
mp 1150 1987 5011
intro 5012
dne 5013
mp 1146 5009 5014
intro 5015
mp 1151 1987 1987
intro 5017
intro 5018
mp 1153 1987 5019
intro 5020
dne 5021
mp 1151 5016 5022
intro 5023
mp 1112 1987 1987
intro 5025
intro 5026
mp 1153 1987 5027
intro 5028
dne 5029
mp 1112 5024 5030
intro 5031
mp 1154 1987 1987
intro 5033
intro 5034
mp 1156 1987 5035
intro 5036
dne 5037
mp 1154 5032 5038
intro 5039
mp 1075 1987 1987
intro 5041
intro 5042
mp 1156 1987 5043
intro 5044
dne 5045
mp 1075 5040 5046
intro 5047
mp 1157 1987 1987
intro 5049
intro 5050
mp 1159 1987 5051
intro 5052
dne 5053
mp 1157 5048 5054
intro 5055
mp 1037 1987 1987
intro 5057
intro 5058
mp 1159 1987 5059
intro 5060
dne 5061
mp 1037 5056 5062
intro 5063
mp 1160 5064 1987
mp 4649 1987 5065
intro 5066
gen 5067
mp 1162 1987 5068
intro 5069
dne 5070
mp 4646 1987 5071
intro 5072
gen 5073
mp 1165 1987 5074
intro 5075
dne 5076
mp 4643 1987 5077
intro 5078
gen 5079
mp 1168 1987 5080
intro 5081
dne 5082
mp 4642 1987 5083
intro 5084
gen 5085
mp 1171 4641 5086
intro 5087
dne 5088
intro 5089
intro 5090
intro 5091
intro 5092
intro 5093
gen 5094
gen 5095
gen 5096
gen 5097
gen 5098
gen 5099
gen 5100
mp 1263 4634 5101
intro 5102
= 169 1022
imp 5104 89
all 5105
imp 5106 89
imp 5107 297
all 5108
all 5109
s 638
* 5111 5
s 5112
= 637 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 127
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 89
imp 5110 5127
imp 5128 89
imp 5129 89
imp 258 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
= 740 5113
imp 5139 89
all 5140
imp 5141 89
+ 5118 112
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 5110 5151
imp 5152 89
imp 5153 89
imp 258 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 104
imp 5138 5163
all 5164
all 5165
imp 1020 5166
all 5167
= 637 245
imp 5169 89
all 5170
imp 5171 89
+ 250 127
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 300 5181
imp 5182 89
imp 5183 89
imp 258 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 917 104
imp 5192 5193
all 5194
all 5195
ind 1020
spec 919 1 1987
mp 917 5198 1987
subst 3215 1 51 5199 3224
spec 919 5 1987
mp 5192 5201 1987
subst 3214 51 1 5200 5202
intro 5203
intro 5204
gen 5205
gen 5206
mp 5196 5197 5207
= 17 385
imp 5209 89
imp 1146 5210
imp 5211 89
imp 5212 89
all 5213
= 169 1222
imp 5215 89
all 5216
imp 5217 89
imp 5218 297
all 5219
all 5220
s 848
* 5222 5
s 5223
= 740 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 112
= 17 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
imp 5237 89
imp 5221 5238
imp 5239 89
imp 5240 89
imp 258 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
= 5 646
imp 5250 89
imp 2814 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5249 5256
spec 988 17 1987
spec 5257 5 5258
mp 5138 5259 1987
= 17 646
imp 5261 89
imp 2814 5262
imp 5263 89
imp 5264 89
all 5265
= 637 5224
imp 5267 89
all 5268
imp 5269 89
+ 5229 127
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5270 5276
imp 5277 89
imp 5278 89
imp 5221 5279
imp 5280 89
imp 5281 89
imp 258 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
= 169 1187
imp 5291 89
all 5292
imp 5293 89
imp 5294 297
all 5295
all 5296
s 1022
* 5298 5
s 5299
= 740 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 112
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 89
imp 5297 5314
imp 5315 89
imp 5316 89
imp 258 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
* 638 1
= 5 5326
imp 5327 89
imp 2744 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5325 5333
spec 988 112 1987
spec 5334 5 5335
mp 5290 5336 1987
* 638 17
= 5338 1
= 1 112
mp 5261 1987 1987
intro 5341
intro 5342
mp 5263 1987 5343
intro 5344
dne 5345
refl 17
law 5347
subst 5340 17 646 5346 5348
= 5338 5326
imp 2744 3214
imp 1731 5351
imp 2670 104
imp 1372 5353
all 5354
spec 5355 5 1987
spec 5352 1 5356
= 112 643
imp 5358 89
imp 1666 5359
mp 1666 1987 1987
intro 5361
intro 5362
mp 5360 1987 5363
intro 5364
dne 5365
mp 1666 5357 5366
mp 2814 1987 1987
intro 5368
intro 5369
mp 5263 1987 5370
intro 5371
dne 5372
mp 2814 5367 5373
refl 643
law 5375
subst 5350 5 1 5374 5376
subst 5339 646 17 5349 5377
mp 5358 1987 1987
intro 5379
intro 5380
mp 5360 1987 5381
intro 5382
dne 5383
subst 3353 643 17 5378 5384
mp 3260 1987 5385
intro 5386
gen 5387
mp 5266 5337 5388
intro 5389
dne 5390
mp 37 1987 5391
intro 5392
gen 5393
mp 5214 5260 5394
intro 5395
dne 5396
intro 5397
intro 5398
gen 5399
gen 5400
intro 5401
gen 5402
mp 5168 5208 5403
mp 1021 5103 5404
intro 5405
imp 944 326
all 5407
imp 991 5408
all 5409
imp 917 326
all 5411
ind 991
spec 317 0 1987
subst 326 51 1 5200 5414
intro 5415
gen 5416
mp 5412 5413 5417
= 5 385
imp 5419 89
imp 1146 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5162 5425
spec 988 5 1987
spec 5426 1 5427
mp 944 5428 1987
= 1 17
refl 5
law 5431
subst 5430 5 979 1987 5432
= 313 380
imp 5434 89
all 5435
imp 5436 89
= 313 636
imp 5438 89
all 5439
imp 5440 89
= 313 643
imp 5442 89
all 5443
imp 5444 89
imp 326 5445
imp 5441 5446
spec 333 168 1987
spec 5447 1 5448
spec 317 17 1987
mp 5437 5449 5450
imp 1146 326
spec 5452 1 1987
mp 978 5453 1987
mp 326 5451 5454
subst 326 979 5 5433 5455
intro 5456
mp 980 1987 1987
intro 5458
intro 5459
mp 982 1987 5460
intro 5461
dne 5462
mp 980 5457 5463
intro 5464
mp 978 1987 1987
intro 5466
intro 5467
mp 982 1987 5468
intro 5469
dne 5470
mp 978 5465 5471
intro 5472
mp 983 5473 1987
mp 322 1987 5474
intro 5475
gen 5476
mp 985 5429 5477
intro 5478
dne 5479
intro 5480
gen 5481
intro 5482
gen 5483
mp 5410 5418 5484
mp 992 5406 5485
intro 5486
imp 5214 89
= 112 646
imp 5489 89
imp 2814 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
s 5338
= 7 5496
imp 5497 89
all 5498
imp 5499 89
* 1 5496
+ 5501 5
= 112 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
imp 5509 89
all 5510
= 446 270
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 268 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
all 5521
spec 417 5 1987
spec 5522 1 5523
spec 415 112 5524
= 127 5326
imp 5526 89
imp 2744 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
spec 5530 1 1987
= 127 251
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 249 5538
imp 5539 89
= 590 270
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 268 5545
imp 5546 89
= 590 289
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 287 5552
imp 5553 89
imp 5547 5554
imp 1116 5555
all 5556
all 5557
= 169 1121
imp 5559 89
all 5560
imp 5561 89
+ 1126 17
= 127 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 89
imp 5558 5571
imp 5572 89
imp 5573 89
imp 5540 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
spec 2812 17 1987
* 51 17
s 5581
= 243 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 51
= 112 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
* 281 127
s 5596
= 280 5597
imp 5598 89
all 5599
imp 5600 89
* 1 5597
+ 5602 278
= 446 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5601 5608
imp 5609 89
imp 822 5610
imp 948 5611
all 5612
all 5613
imp 5614 5510
imp 5615 89
imp 5616 89
imp 5595 5617
imp 5618 89
spec 5577 5 1987
mp 5595 1987 1987
= 740 1222
imp 5622 89
all 5623
imp 5624 89
= 7 462
imp 5626 89
all 5627
imp 5628 89
* 1 462
+ 5630 5
= 590 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5629 5636
imp 5637 89
+ 4943 1
s 380
* 5640 446
s 5641
= 5639 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 4942
= 590 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
imp 5638 5655
imp 5625 5656
* 281 590
s 5658
= 280 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 278
= 597 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 606 5672
imp 5294 5673
all 5674
spec 5675 5 1987
spec 5657 1 5676
= 2430 1022
imp 5678 89
all 5679
imp 5680 89
= 740 765
imp 5682 89
all 5683
imp 5684 89
= 3472 5
imp 5686 89
all 5687
imp 5688 89
= 740 5
imp 5690 89
all 5691
imp 5692 89
imp 5689 5693
imp 5685 5694
= 637 17
imp 5696 89
all 5697
imp 5698 89
= 637 5
imp 5700 89
all 5701
imp 5702 89
imp 108 5703
imp 5699 5704
all 5705
spec 125 6 1987
spec 5706 590 5707
spec 5695 848 5708
mp 948 5709 1987
spec 102 590 1987
mp 5681 5710 5711
mp 5107 5677 5712
mp 822 5713 1987
intro 5714
intro 5715
gen 5716
gen 5717
mp 5614 1987 5718
mp 5509 5719 1987
intro 5720
mp 5616 5621 5721
intro 5722
mp 5619 5620 5723
intro 5724
mp 5579 5580 5725
intro 5726
mp 2814 1987 5727
+ 953 1
* 5111 17
s 5730
= 5729 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 952
= 112 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
= 637 5731
imp 5745 89
all 5746
imp 5747 89
+ 5736 127
= 112 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
* 5222 112
s 5757
= 1046 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 446
= 127 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
= 7 5758
imp 5772 89
all 5773
imp 5774 89
+ 5763 5
= 127 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 3353
imp 5771 5784
* 5298 127
s 5786
= 169 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 17
= 446 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
= 7 5787
imp 5801 89
all 5802
imp 5803 89
+ 5792 5
= 446 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 104
imp 5800 5813
all 5814
= 169 462
imp 5816 89
all 5817
imp 5818 89
+ 5630 17
= 590 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5638 104
imp 5827 5828
all 5829
all 5830
= 597 540
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 538 5836
imp 5837 89
= 597 692
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 691 5843
imp 5844 89
imp 5845 104
imp 5838 5846
all 5847
all 5848
all 5849
spec 705 17 1987
spec 5850 5 5851
spec 5831 636 5852
spec 5815 112 5853
spec 5785 646 5854
mp 5756 5855 1987
= 1046 638
imp 5857 89
all 5858
imp 5859 89
= 2358 848
imp 5861 89
all 5862
imp 5863 89
* 848 112
s 5865
= 7 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 5
= 127 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
+ 1121 1
= 5880 5758
imp 5881 89
all 5882
imp 5883 89
+ 5763 1120
= 127 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5879 5892
imp 5864 5893
imp 5107 5611
all 5895
spec 5896 127 1987
spec 5894 1 5897
spec 92 636 1987
mp 5860 5898 5899
mp 5509 5900 1987
mp 5744 5856 5901
mp 5489 5728 5902
intro 5903
mp 5492 5533 5904
intro 5905
mp 5532 1987 5906
intro 5907
gen 5908
mp 5511 5525 5909
intro 5910
dne 5911
intro 5912
mp 932 1987 1987
intro 5914
intro 5915
mp 934 1987 5916
intro 5917
dne 5918
mp 932 5913 5919
intro 5920
mp 855 1987 1987
intro 5922
intro 5923
mp 934 1987 5924
intro 5925
dne 5926
mp 855 5921 5927
intro 5928
mp 935 1987 1987
intro 5930
intro 5931
mp 937 1987 5932
intro 5933
dne 5934
mp 935 5929 5935
intro 5936
mp 258 1987 1987
intro 5938
intro 5939
mp 937 1987 5940
intro 5941
dne 5942
mp 258 5937 5943
intro 5944
mp 938 5945 1987
mp 5495 1987 5946
intro 5947
gen 5948
mp 940 1987 5949
intro 5950
dne 5951
mp 5488 1987 5952
intro 5953
gen 5954
mp 943 1987 5955
intro 5956
dne 5957
intro 5958
gen 5959
gen 5960
mp 989 5487 5961
intro 5962
= 5 51
= 17 51
= 637 5582
imp 5966 89
all 5967
imp 5968 89
+ 5587 127
= 112 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
= 7 5582
imp 5978 89
all 5979
imp 5980 89
+ 5587 5
= 112 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
= 112 1
imp 5989 5990
imp 5977 5991
* 51 112
s 5993
= 169 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 17
= 127 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
= 7 5994
imp 6008 89
all 6009
imp 6010 89
+ 5999 5
= 127 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
imp 6019 104
imp 6007 6020
all 6021
= 590 540
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 538 6027
imp 6028 89
= 590 692
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 691 6034
imp 6035 89
imp 6036 104
imp 6029 6037
all 6038
all 6039
all 6040
spec 705 5 1987
spec 6041 1 6042
spec 703 0 6043
spec 6022 17 6044
spec 5992 51 6045
mp 905 6046 1987
mp 258 6047 1987
intro 6048
mp 905 1987 1987
intro 6050
intro 6051
mp 907 1987 6052
intro 6053
dne 6054
mp 905 6049 6055
intro 6056
mp 300 1987 1987
intro 6058
intro 6059
mp 907 1987 6060
intro 6061
dne 6062
mp 300 6057 6063
intro 6064
mp 908 1987 1987
intro 6066
intro 6067
mp 910 1987 6068
intro 6069
dne 6070
mp 908 6065 6071
intro 6072
mp 910 1987 5940
intro 6074
dne 6075
mp 258 6073 6076
intro 6077
mp 911 6078 1987
mp 5965 1987 6079
intro 6080
gen 6081
mp 913 1987 6082
intro 6083
dne 6084
mp 5964 1987 6085
intro 6086
gen 6087
mp 916 1987 6088
intro 6089
dne 6090
intro 6091
gen 6092
mp 920 5963 6093
intro 6094
imp 944 89
all 6096
imp 6097 89
imp 892 6098
all 6099
imp 917 89
all 6101
imp 6102 89
ind 892
spec 6101 51 1987
mp 312 6105 1987
intro 6106
mp 6103 6104 6107
imp 5162 89
all 6109
imp 6110 89
spec 6109 58 1987
* 638 112
s 6113
+ 6114 1
= 6115 5113
imp 6116 89
all 6117
imp 6118 89
+ 5118 6113
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 5110 6128
imp 6129 89
imp 6130 89
imp 258 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 978 6139
spec 888 5 1987
spec 6140 1 6141
mp 847 6142 1987
mp 886 6112 6143
intro 6144
mp 6111 1987 6145
intro 6146
gen 6147
mp 891 1987 6148
intro 6149
dne 6150
intro 6151
gen 6152
mp 6100 6108 6153
mp 893 6095 6154
intro 6155
* 638 127
s 6157
+ 6158 1
= 6159 5113
imp 6160 89
all 6161
imp 6162 89
+ 5118 6157
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 5110 6172
imp 6173 89
imp 6174 89
imp 258 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
* 848 446
s 6184
+ 6185 1
= 6186 5224
imp 6187 89
all 6188
imp 6189 89
+ 5229 6184
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 5221 6199
imp 6200 89
imp 6201 89
imp 258 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
= 7 459
imp 6211 89
all 6212
imp 6213 89
* 1 459
+ 6215 5
= 590 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 277
imp 5218 6224
all 6225
all 6226
imp 6227 89
imp 6198 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 606 277
imp 5294 6236
all 6237
all 6238
imp 6239 89
imp 5313 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
* 380 17
= 798 767
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 764 6254
imp 6255 89
imp 6256 277
imp 758 6257
all 6258
all 6259
imp 6260 89
imp 754 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
all 6269
all 6270
spec 790 5 1987
spec 6271 1 6272
spec 788 380 6273
spec 6248 6249 6274
* 1022 590
s 6276
+ 6277 1
= 6278 5300
imp 6279 89
all 6280
imp 6281 89
+ 5305 6276
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 5297 6291
imp 6292 89
imp 6293 89
imp 258 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
= 169 1321
imp 6303 89
all 6304
imp 6305 89
imp 6306 297
all 6307
all 6308
* 1222 597
s 6310
+ 6311 1
s 1222
* 6313 5
s 6314
= 6312 6315
imp 6316 89
all 6317
imp 6318 89
* 1 6315
+ 6320 6310
= 17 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6319 6326
imp 6327 89
imp 6328 89
imp 6309 6329
imp 6330 89
imp 6331 89
imp 258 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
= 112 251
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 249 6345
imp 6346 89
= 446 289
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 287 6352
imp 6353 89
imp 5518 6354
imp 5294 6355
all 6356
all 6357
= 112 6283
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6282 6363
imp 6364 89
imp 6365 89
imp 6358 6366
imp 6367 89
imp 6368 89
imp 6347 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
spec 6338 5 1987
spec 6372 1 1987
= 243 5994
imp 6377 89
all 6378
imp 6379 89
+ 5999 51
= 127 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
= 313 848
imp 6389 89
all 6390
imp 6391 89
= 313 1022
imp 6393 89
all 6394
imp 6395 89
* 51 127
s 6397
= 7 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 5
= 446 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
imp 6411 5989
imp 6396 6412
spec 6226 0 1987
spec 6413 51 6414
spec 317 446 1987
mp 6392 6415 6416
mp 6388 6417 1987
mp 258 1987 6418
= 5 597
imp 6420 89
* 281 446
s 6422
= 280 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 278
= 590 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
+ 281 1
= 6437 1222
imp 6438 89
all 6439
imp 6440 89
+ 5640 1
= 6442 1187
imp 6443 89
all 6444
imp 6445 89
* 5640 590
s 6447
= 7 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 5
= 597 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
* 5640 127
s 6462
= 7 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 5
= 446 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
imp 6461 6476
imp 6446 6477
imp 774 6223
imp 6306 6479
all 6480
spec 6481 6 1987
spec 6478 58 6482
= 6442 6
imp 6484 89
all 6485
imp 6486 89
imp 5693 6487
spec 175 6 1987
spec 6488 597 6489
mp 1116 6490 1987
mp 6441 6483 6491
= 740 798
imp 6493 89
all 6494
imp 6495 89
* 380 590
s 6497
= 7 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 5
= 597 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
= 5639 6448
imp 6512 89
all 6513
imp 6514 89
+ 6453 4942
= 597 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 6511 6523
imp 6496 6524
* 281 597
s 6526
= 280 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 278
= 765 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
imp 774 6540
imp 1218 6541
all 6542
spec 6543 5 1987
spec 6525 1 6544
mp 1116 6545 1987
all 6481
= 169 1912
imp 6548 89
all 6549
imp 6550 89
imp 6551 808
all 6552
all 6553
= 740 1187
imp 6555 89
all 6556
imp 6557 89
imp 699 6511
imp 6558 6559
imp 6554 6560
= 169 1085
imp 6562 89
all 6563
imp 6564 89
* 168 798
s 6566
= 7 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 5
= 1036 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
imp 6580 774
imp 6565 6581
all 6582
all 6583
imp 6223 774
imp 6306 6585
imp 6584 6586
all 6587
* 168 1036
s 6589
= 7 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 5
= 1179 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
imp 6603 807
imp 589 6604
all 6605
all 6606
imp 606 807
imp 815 6608
imp 6607 6609
all 6610
all 6611
* 168 1179
s 6613
= 7 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 5
= 1084 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
= 1036 599
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 596 6632
imp 6633 89
imp 6627 6634
imp 589 6635
all 6636
all 6637
= 765 718
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 716 6643
imp 6644 89
imp 6645 6580
imp 815 6646
imp 6638 6647
all 6648
all 6649
all 6650
* 168 1084
s 6652
= 7 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 5
= 1047 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
imp 6666 606
imp 589 6667
all 6668
all 6669
imp 822 6603
imp 815 6671
imp 6670 6672
all 6673
all 6674
all 6675
all 6676
= 1076 800
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 797 6682
imp 6683 89
imp 6684 606
imp 589 6685
all 6686
all 6687
= 1084 599
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 596 6693
imp 6694 89
imp 822 6695
imp 815 6696
imp 6688 6697
all 6698
all 6699
all 6700
all 6701
all 6702
spec 831 446 1987
spec 6703 127 6704
spec 6677 112 6705
spec 6651 17 6706
spec 6612 1022 6707
spec 6588 5 6708
spec 6561 1 6709
mp 6547 6710 1987
mp 5218 6711 1987
mp 277 6712 1987
mp 6223 6546 6713
mp 6436 6492 6714
intro 6715
= 25 765
imp 6717 89
all 6718
imp 6719 89
imp 3214 89
imp 6721 5693
imp 121 6722
spec 210 5 1987
spec 6723 597 6724
= 740 6
imp 6726 89
all 6727
imp 6728 89
imp 6729 121
spec 349 5 1987
spec 6730 597 6731
mp 5218 6732 1987
mp 6720 6725 6733
mp 6421 6734 1987
mp 1116 6716 6735
mp 296 1987 6736
intro 6737
* 6 17
s 6739
+ 6740 1
s 6
* 6742 127
s 6743
= 6741 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 6739
= 446 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
subst 5430 5 597 1987 5432
+ 1189 1
s 1187
* 6760 127
s 6761
= 6759 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 1188
= 446 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
* 1222 112
s 6776
= 7 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 5
= 127 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
= 1023 6777
imp 6791 89
all 6792
imp 6793 89
+ 6782 597
= 127 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
* 1187 127
s 6803
= 2495 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 765
= 446 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
= 7 6804
imp 6818 89
all 6819
imp 6820 89
+ 6809 5
= 446 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 4726
imp 6817 6830
* 1321 446
s 6832
= 169 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 17
= 590 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
= 7 6833
imp 6847 89
all 6848
imp 6849 89
+ 6838 5
= 590 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 104
imp 6846 6859
all 6860
= 169 6498
imp 6862 89
all 6863
imp 6864 89
+ 6503 17
= 597 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6511 104
imp 6873 6874
all 6875
all 6876
= 765 540
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 538 6882
imp 6883 89
= 765 692
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 691 6889
imp 6890 89
imp 6891 104
imp 6884 6892
all 6893
all 6894
all 6895
spec 705 112 1987
spec 6896 17 6897
spec 6877 597 6898
spec 6861 590 6899
spec 6831 1 6900
* 1222 446
s 6902
= 1023 6903
imp 6904 89
all 6905
imp 6906 89
* 1 6903
+ 6908 597
= 590 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6907 6914
imp 6915 89
= 2495 1222
imp 6917 89
all 6918
imp 6919 89
= 2620 1187
imp 6921 89
all 6922
imp 6923 89
* 1187 590
s 6925
= 7 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 5
= 597 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6939 6829
imp 6924 6940
spec 6481 597 1987
spec 6941 590 6942
spec 92 1022 1987
mp 6920 6943 6944
mp 6916 6945 1987
mp 6802 6901 6946
= 169 503
imp 6948 89
all 6949
imp 6950 89
* 1 503
+ 6952 17
= 446 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
subst 6960 5 597 1987 1987
mp 6790 6947 6961
subst 6775 590 1 6962 1987
subst 6757 597 5 6758 6963
mp 296 1987 6964
intro 6965
mp 6421 6738 6966
intro 6967
dne 6968
intro 6969
intro 6970
gen 6971
gen 6972
mp 5221 1987 6973
mp 6198 6974 1987
intro 6975
mp 6201 6419 6976
intro 6977
mp 6204 6376 6978
intro 6979
mp 6374 6375 6980
intro 6981
intro 6982
mp 6227 1987 1987
intro 6984
intro 6985
mp 6229 1987 6986
intro 6987
dne 6988
mp 6227 6983 6989
intro 6990
mp 6198 1987 1987
intro 6992
intro 6993
mp 6229 1987 6994
intro 6995
dne 6996
mp 6198 6991 6997
intro 6998
mp 6230 6999 1987
mp 6340 1987 7000
intro 7001
gen 7002
mp 6232 1987 7003
intro 7004
dne 7005
mp 6302 1987 7006
intro 7007
gen 7008
mp 6235 6275 7009
intro 7010
dne 7011
intro 7012
mp 754 1987 1987
intro 7014
intro 7015
mp 837 1987 7016
intro 7017
dne 7018
mp 754 7013 7019
intro 7020
mp 835 1987 1987
intro 7022
intro 7023
mp 837 1987 7024
intro 7025
dne 7026
mp 835 7021 7027
intro 7028
mp 838 1987 1987
intro 7030
intro 7031
mp 840 1987 7032
intro 7033
dne 7034
mp 838 7029 7035
intro 7036
mp 840 1987 5940
intro 7038
dne 7039
mp 258 7037 7040
intro 7041
mp 841 7042 1987
mp 6210 1987 7043
intro 7044
gen 7045
mp 843 1987 7046
intro 7047
dne 7048
mp 6183 1987 7049
intro 7050
gen 7051
mp 846 1987 7052
intro 7053
dne 7054
intro 7055
gen 7056
gen 7057
mp 889 6156 7058
intro 7059
* 380 597
s 7061
= 7 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 5
= 765 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7075 89
all 7076
imp 807 89
all 7078
imp 7079 89
= 1036 270
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 268 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
all 7090
spec 417 590 1987
spec 7091 446 7092
spec 7080 5 7093
= 169 7062
imp 7095 89
all 7096
imp 7097 89
+ 7067 17
= 765 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
* 636 765
s 7107
= 7 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 5
= 798 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
* 636 590
s 7122
= 169 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 17
= 597 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
= 7 7123
imp 7137 89
all 7138
imp 7139 89
+ 7128 5
= 597 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
imp 7148 104
imp 7136 7149
* 638 597
s 7151
= 169 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 17
= 765 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
= 7 7152
imp 7166 89
all 7167
imp 7168 89
+ 7157 5
= 765 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
imp 7177 104
imp 7165 7178
all 7179
* 380 765
s 7181
= 169 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 17
= 798 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
= 7 7182
imp 7196 89
all 7197
imp 7198 89
+ 7187 5
= 798 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
imp 7207 104
imp 7195 7208
all 7209
all 7210
= 1036 540
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 538 7216
imp 7217 89
= 1036 692
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 691 7223
imp 7224 89
imp 7225 104
imp 7218 7226
all 7227
all 7228
all 7229
spec 705 446 1987
spec 7230 127 7231
spec 7211 17 7232
spec 7180 1 7233
spec 7150 5 7234
= 740 127
imp 7236 89
all 7237
imp 7238 89
= 637 446
imp 7240 89
all 7241
imp 7242 89
imp 7121 7148
imp 7243 7244
imp 758 6581
all 7246
spec 7247 17 1987
spec 7245 1 7248
mp 7239 7249 1987
mp 7075 7250 1987
mp 5638 7235 7251
mp 5827 7252 1987
subst 7121 1 5 7253 1987
mp 7106 1987 7254
intro 7255
gen 7256
mp 7077 7094 7257
intro 7258
dne 7259
intro 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
gen 7267
gen 7268
gen 7269
mp 832 7060 7270
intro 7271
imp 445 365
imp 326 7273
all 7274
+ 446 17
+ 7276 1
= 7277 5
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
imp 7284 89
imp 326 7285
imp 7286 89
imp 7287 89
all 7288
+ 1312 1
= 7290 5
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 368 7295
imp 7296 89
imp 7297 89
imp 326 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
spec 378 113 1987
spec 7303 5 7304
imp 807 277
imp 948 7306
all 7307
all 7308
imp 7309 89
imp 1004 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 774 725
imp 758 7319
all 7320
all 7321
imp 7322 89
all 7323
imp 3194 365
imp 326 7325
all 7326
= 1030 5
imp 7328 89
all 7329
imp 7330 89
imp 807 725
imp 948 7332
all 7333
all 7334
imp 7335 89
all 7336
imp 7337 89
imp 7331 7338
imp 7327 7339
imp 326 7340
imp 6580 725
imp 589 7342
all 7343
all 7344
imp 7345 89
all 7346
imp 7347 89
imp 2613 7348
imp 368 7349
imp 326 7350
all 7351
= 1179 599
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 596 7357
imp 7358 89
imp 7359 725
imp 589 7360
all 7361
all 7362
imp 7363 89
all 7364
imp 7365 89
imp 5689 7366
imp 368 7367
imp 326 7368
all 7369
all 7370
spec 738 127 1987
spec 7371 112 7372
spec 7352 17 7373
spec 7341 1 7374
mp 326 7375 1987
mp 7275 7376 1987
= 2072 7276
imp 7378 89
all 7379
imp 7380 89
= 1030 1312
imp 7382 89
all 7383
imp 7384 89
imp 7294 7331
imp 7385 7386
= 2430 17
imp 7388 89
all 7389
imp 7390 89
imp 108 2613
imp 7391 7392
all 7393
+ 127 5
spec 125 127 1987
spec 7394 7395 7396
spec 7387 1 7397
= 7395 7395
spec 7379 5 1987
refl 7395
law 7401
mp 7399 7400 7402
intro 7403
mp 7381 7398 7404
mp 7281 7405 1987
mp 2076 7377 7406
imp 6580 277
imp 1116 7408
all 7409
all 7410
imp 7411 89
imp 2247 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
= 637 6114
imp 7421 89
all 7422
imp 7423 89
* 1 6114
+ 7425 127
= 5 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
= 127 6216
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 6214 7438
imp 7439 89
= 112 6216
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 6214 7445
imp 7446 89
imp 7440 7447
imp 948 7448
all 7449
all 7450
imp 7451 89
imp 7433 7452
imp 7453 89
imp 7454 89
all 7455
imp 3194 494
imp 326 7457
all 7458
= 8 590
imp 7460 89
all 7461
imp 7462 89
imp 7463 575
imp 326 7464
all 7465
* 848 127
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 5 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
= 446 599
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 596 7486
imp 7487 89
imp 7488 613
imp 1116 7489
all 7490
all 7491
imp 7492 89
imp 7481 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 361 7498
imp 7466 7499
imp 571 7500
imp 361 450
imp 326 7502
all 7503
= 5 5820
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 5819 7509
imp 7510 89
= 590 767
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 764 7516
imp 7517 89
= 112 767
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 764 7523
imp 7524 89
imp 7518 7525
imp 589 7526
all 7527
all 7528
imp 7529 89
imp 7511 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 445 7535
imp 7504 7536
imp 441 7537
all 7538
spec 629 1 1987
spec 628 5 7540
spec 7539 112 7541
spec 7501 17 7542
mp 322 7543 1987
mp 7459 7544 1987
= 7290 17
imp 7546 89
all 7547
imp 7548 89
= 113 1312
imp 7550 89
all 7551
imp 7552 89
= 128 3464
imp 7554 89
all 7555
imp 7556 89
+ 3464 1
= 7558 5
imp 7559 89
all 7560
imp 7561 89
imp 7562 710
imp 7557 7563
imp 108 2076
imp 2881 7565
all 7566
spec 125 17 1987
spec 7567 7276 7568
spec 7564 5 7569
+ 17 446
= 7571 7276
spec 7551 446 1987
= 113 3180
spec 15 17 1987
spec 7574 446 7575
mp 7572 7573 7576
intro 7577
mp 7553 7570 7578
mp 7549 7579 1987
mp 117 7545 7580
= 2358 1484
imp 7582 89
all 7583
imp 7584 89
+ 1489 590
= 17 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
imp 6603 277
imp 1479 7594
all 7595
all 7596
imp 7597 89
imp 7593 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
spec 7604 1 1987
imp 807 7447
imp 948 7608
all 7609
all 7610
imp 7611 89
imp 7433 7612
imp 7613 89
spec 7415 17 1987
mp 7433 1987 1987
= 446 6504
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 6502 7621
imp 7622 89
= 127 6504
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 6502 7628
imp 7629 89
imp 7623 7630
imp 5685 7631
= 446 767
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 764 7637
imp 7638 89
imp 7518 7639
imp 1479 7640
all 7641
spec 7642 5 1987
spec 7632 1 7643
mp 948 7644 1987
* 380 798
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 1036 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
imp 7660 7623
imp 5685 7661
imp 6603 7518
imp 1479 7663
all 7664
spec 7665 5 1987
spec 7662 1 7666
mp 948 7667 1987
mp 807 7668 1987
mp 7440 7645 7669
intro 7670
intro 7671
gen 7672
gen 7673
mp 7611 7616 7674
intro 7675
mp 7614 7615 7676
intro 7677
mp 7417 7607 7678
intro 7679
intro 7680
mp 7451 1987 1987
intro 7682
intro 7683
mp 7453 1987 7684
intro 7685
dne 7686
mp 7451 7681 7687
intro 7688
intro 7616
intro 7690
mp 7453 1987 7691
intro 7692
dne 7693
mp 7433 7689 7694
intro 7695
mp 7454 7696 1987
mp 7606 1987 7697
intro 7698
gen 7699
mp 7456 7581 7700
intro 7701
dne 7702
mp 7420 1987 7703
intro 7704
gen 7705
mp 7324 7407 7706
intro 7707
dne 7708
intro 7709
mp 7281 1987 1987
intro 7711
intro 7712
mp 7283 1987 7713
intro 7714
dne 7715
mp 7281 7710 7716
intro 7717
mp 7275 1987 1987
intro 7719
intro 7720
mp 7283 1987 7721
intro 7722
dne 7723
mp 7275 7718 7724
intro 7725
mp 7284 1987 1987
intro 7727
intro 7728
mp 7286 1987 7729
intro 7730
dne 7731
mp 7284 7726 7732
intro 7733
mp 326 1987 1987
intro 7735
intro 7736
mp 7286 1987 7737
intro 7738
dne 7739
mp 326 7734 7740
intro 7741
mp 7287 7742 1987
mp 7318 1987 7743
intro 7744
gen 7745
mp 7289 7305 7746
intro 7747
dne 7748
gen 7749
gen 7750
gen 7751
gen 7752
mp 791 7272 7753
intro 7754
imp 774 7447
imp 3003 7756
all 7757
all 7758
imp 7759 89
all 7760
imp 7761 89
imp 361 7762
all 7763
spec 7763 5 1987
spec 92 5 1987
mp 1706 7765 7766
intro 7767
= 169 636
imp 7769 89
all 7770
imp 7771 89
imp 7772 7756
all 7773
all 7774
imp 7775 89
all 7776
imp 7777 89
imp 501 7778
imp 7763 7779
all 7780
= 2 17
imp 7782 89
all 7783
imp 7784 89
imp 262 726
all 7786
all 7787
imp 7788 89
all 7789
imp 7790 89
imp 7785 7791
ind 7763
= 0 270
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 268 7798
imp 7799 89
imp 6223 7800
imp 262 7801
all 7802
all 7803
spec 7789 0 1987
spec 181 5 1987
= 740 0
imp 7807 89
all 7808
imp 7809 89
imp 97 5693
imp 7810 7811
spec 5706 0 5707
spec 7812 5 7813
mp 262 7814 1987
spec 97 5 1987
mp 7785 7815 7816
mp 1701 7806 7817
intro 7818
dne 7819
intro 7820
intro 7821
gen 7822
gen 7823
mp 7804 7805 7824
intro 7825
intro 7826
mp 7792 7793 7827
mp 361 1987 1987
= 169 638
imp 7830 89
all 7831
imp 7832 89
imp 807 613
imp 7833 7834
all 7835
all 7836
imp 7837 89
all 7838
imp 7839 89
imp 6511 89
all 7841
imp 774 89
all 7843
imp 7844 89
= 798 270
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 268 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
all 7855
spec 417 446 1987
spec 7856 127 7857
spec 7845 5 7858
imp 6580 7525
imp 852 7860
all 7861
all 7862
imp 7863 89
all 7864
imp 7865 89
* 636 446
s 7867
= 169 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 17
= 5 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
imp 7639 7525
imp 758 7882
all 7883
all 7884
imp 7885 89
imp 7881 7886
imp 7887 89
imp 7888 89
all 7889
= 313 446
imp 7891 89
all 7892
imp 7893 89
= 59 590
imp 7895 89
all 7896
imp 7897 89
imp 3194 7898
imp 326 7899
all 7900
* 638 590
s 7902
= 169 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 17
= 5 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 590 800
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 797 7921
imp 7922 89
= 112 800
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 797 7928
imp 7929 89
imp 7923 7930
imp 948 7931
all 7932
all 7933
imp 7934 89
imp 7916 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 3194 7940
imp 7901 7941
imp 7894 7942
= 313 590
imp 7944 89
all 7945
imp 7946 89
= 59 597
imp 7948 89
all 7949
imp 7950 89
imp 361 7951
imp 326 7952
all 7953
= 5 7099
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7098 7959
imp 7960 89
= 597 6573
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 6571 7966
imp 7967 89
= 112 6573
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 6571 7973
imp 7974 89
imp 7968 7975
imp 589 7976
all 7977
all 7978
imp 7979 89
imp 7961 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7463 7985
imp 7954 7986
imp 7947 7987
all 7988
= 765 599
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 596 7994
imp 7995 89
imp 7996 613
imp 589 7997
all 7998
all 7999
imp 8000 89
imp 585 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 361 8006
imp 578 8007
imp 571 8008
all 8009
all 8010
spec 629 5 1987
spec 8011 112 8012
spec 7989 17 8013
spec 7943 1 8014
mp 441 8015 1987
= 8 597
imp 8017 89
all 8018
imp 8019 89
imp 8020 7898
imp 326 8021
spec 8022 1 1987
mp 326 8023 1987
= 128 590
imp 8025 89
all 8026
imp 8027 89
imp 2076 108
imp 2876 8029
spec 125 1 1987
spec 124 112 8031
spec 8030 446 8032
mp 445 8033 1987
mp 8028 8034 1987
mp 7463 8024 8035
intro 8036
intro 8037
gen 8038
mp 453 8016 8039
= 2430 127
imp 8041 89
all 8042
imp 8043 89
imp 5689 108
imp 6720 8045
spec 124 590 8031
spec 8046 112 8047
* 636 597
s 8049
= 7 8050
imp 8051 89
all 8052
imp 8053 89
* 1 8050
+ 8055 5
= 765 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8054 8061
imp 8062 89
= 8 765
imp 8064 89
all 8065
imp 8066 89
imp 8063 8067
= 8 798
imp 8069 89
all 8070
imp 8071 89
imp 807 8072
all 8073
= 8 1036
imp 8075 89
all 8076
imp 8077 89
imp 7087 8078
all 8079
all 8080
spec 634 590 1987
spec 8081 446 8082
spec 8074 17 8083
spec 8068 1 8084
mp 6511 8085 1987
mp 8020 8048 8086
mp 8044 8087 1987
mp 445 8040 8088
imp 6603 7930
imp 5107 8090
all 8091
all 8092
imp 8093 89
all 8094
imp 8095 89
spec 8094 1 1987
= 5 446
imp 8098 89
= 740 597
imp 8100 89
all 8101
imp 8102 89
= 590 7200
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 7199 8108
imp 8109 89
= 127 7200
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 7199 8115
imp 8116 89
imp 8110 8117
imp 8103 8118
= 446 6573
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 6571 8124
imp 8125 89
imp 7968 8126
imp 1116 8127
all 8128
spec 8129 5 1987
spec 8119 1 8130
mp 758 8131 1987
* 380 1036
s 8133
= 7 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 5
= 1179 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 8110
imp 8103 8148
imp 6627 7968
imp 1116 8150
all 8151
spec 8152 5 1987
spec 8149 1 8153
mp 758 8154 1987
mp 6580 8155 1987
mp 7639 8132 8156
intro 8157
spec 6723 446 6724
spec 6730 446 6731
mp 852 8160 1987
mp 4572 8159 8161
mp 8099 8162 1987
mp 758 8158 8163
mp 7525 1987 8164
intro 8165
* 6 765
s 8167
= 169 8168
imp 8169 89
all 8170
imp 8171 89
* 1 8168
+ 8173 17
= 127 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8172 8179
imp 8180 89
subst 5430 5 446 1987 5432
* 848 798
s 8183
= 7 8184
imp 8185 89
all 8186
imp 8187 89
* 1 8184
+ 8189 5
= 1036 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8188 8195
imp 8196 89
* 1022 765
s 8198
= 7 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 5
= 127 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
= 637 8184
imp 8213 89
all 8214
imp 8215 89
+ 8189 127
= 1036 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
* 1022 1036
s 8225
= 1046 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 446
= 1179 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
= 7 8226
imp 8240 89
all 8241
imp 8242 89
+ 8231 5
= 1179 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 3353
imp 8239 8252
* 1222 1179
s 8254
= 169 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 17
= 1084 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
= 7 8255
imp 8269 89
all 8270
imp 8271 89
+ 8260 5
= 1084 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 104
imp 8268 8281
all 8282
* 380 1084
s 8284
= 169 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 17
= 1047 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
= 7 8285
imp 8299 89
all 8300
imp 8301 89
+ 8290 5
= 1047 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8310 104
imp 8298 8311
all 8312
all 8313
= 1076 540
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 538 8319
imp 8320 89
= 1076 692
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 691 8326
imp 8327 89
imp 8328 104
imp 8321 8329
all 8330
all 8331
all 8332
spec 705 798 1987
spec 8333 765 8334
spec 8314 446 8335
spec 8283 112 8336
spec 8253 1 8337
mp 8224 8338 1987
mp 8197 8339 1987
subst 8212 112 1 8340 1987
intro 8341
* 6 1036
s 8343
= 169 8344
imp 8345 89
all 8346
imp 8347 89
* 1 8344
+ 8349 17
= 1179 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 8348 8355
imp 8356 89
subst 4767 446 5 8182 4828
subst 8357 5 446 8358 1987
mp 8197 8342 8359
subst 8181 446 5 8182 8360
mp 7525 1987 8361
intro 8362
mp 8099 8166 8363
intro 8364
dne 8365
intro 8366
intro 8367
gen 8368
gen 8369
mp 7863 8097 8370
intro 8371
intro 8372
mp 7885 1987 1987
intro 8374
intro 8375
mp 7887 1987 8376
intro 8377
dne 8378
mp 7885 8373 8379
intro 8380
mp 7881 1987 1987
intro 8382
intro 8383
mp 7887 1987 8384
intro 8385
dne 8386
mp 7881 8381 8387
intro 8388
mp 7888 8389 1987
mp 8096 1987 8390
intro 8391
gen 8392
mp 7890 8089 8393
intro 8394
dne 8395
mp 7866 1987 8396
intro 8397
gen 8398
mp 7842 7859 8399
intro 8400
dne 8401
mp 7840 1987 8402
intro 8403
gen 8404
mp 7761 7829 8405
intro 8406
dne 8407
intro 8408
= 25 168
imp 8410 89
all 8411
imp 8412 89
imp 186 108
imp 8413 8414
spec 124 193 8031
spec 8415 17 8416
spec 102 1 1987
mp 102 8417 8418
mp 501 8419 1987
mp 361 8409 8420
intro 8421
intro 8422
gen 8423
mp 7781 7828 8424
mp 7764 7768 8425
intro 8426
intro 8427
intro 8428
gen 8429
gen 8430
gen 8431
gen 8432
mp 739 7755 8433
intro 8434
+ 548 5
= 8436 446
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 691 8441
imp 8442 89
+ 548 17
= 8444 446
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 538 8449
imp 8450 89
= 740 7868
imp 8452 89
all 8453
imp 8454 89
* 7868 1
+ 8456 112
= 8457 590
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8455 8462
imp 8463 89
= 7 7868
imp 8465 89
all 8466
imp 8467 89
+ 8456 5
= 8469 590
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8468 8474
imp 8475 89
imp 8476 3214
imp 8464 8477
* 7903 1
+ 8479 17
= 8480 597
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 7907 8485
imp 8486 89
= 7 7903
imp 8488 89
all 8489
imp 8490 89
+ 8479 5
= 8492 597
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8491 8497
imp 8498 89
imp 8499 104
imp 8487 8500
all 8501
= 662 765
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 661 8507
imp 8508 89
= 386 765
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 384 8514
imp 8515 89
imp 8516 104
imp 8509 8517
all 8518
all 8519
spec 681 127 1987
spec 8520 263 8521
spec 8502 5 8522
spec 8478 1 8523
+ 7873 5
= 590 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8468 8530
imp 8531 89
imp 8532 8476
* 592 1
+ 8534 5
= 8535 597
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 596 8540
imp 8541 89
imp 606 8542
all 8543
= 765 270
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 268 8549
imp 8550 89
= 400 765
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 268 8556
imp 8557 89
imp 8551 8558
all 8559
all 8560
spec 686 127 1987
spec 8561 112 8562
spec 8544 17 8563
spec 8533 5 8564
mp 547 8565 1987
mp 8451 8524 8566
spec 8533 1 8564
mp 699 8568 1987
mp 8443 8567 8569
intro 8570
intro 8571
gen 8572
gen 8573
gen 8574
gen 8575
gen 8576
mp 706 8435 8577
intro 8578
mp 268 1987 1987
intro 8580
intro 8581
mp 276 1987 8582
intro 8583
dne 8584
mp 268 1987 8585
mp 274 1987 1987
intro 8587
intro 8588
mp 276 1987 8589
intro 8590
dne 8591
spec 8446 1 1987
* 506 5
+ 8594 17
= 8595 1
subst 4832 127 270 1987 4996
= 8595 42
= 548 539
spec 66 264 1987
spec 8599 1 8600
refl 400
law 8602
subst 8598 399 269 8601 8603
subst 8596 270 127 8597 8604
mp 401 8593 8605
intro 8606
mp 8448 1987 8607
intro 8608
gen 8609
mp 273 8592 8610
intro 8611
dne 8612
mp 404 8586 8613
intro 8614
intro 8615
gen 8616
gen 8617
gen 8618
gen 8619
mp 687 8579 8620
intro 8621
imp 648 89
all 8623
+ 643 17
= 644 8625
= 4971 3180
imp 8627 3261
spec 4980 17 4981
spec 8628 643 8629
+ 5338 127
= 8631 1
+ 5326 112
+ 5338 112
= 8633 8634
imp 361 3214
imp 121 8636
spec 214 5 1987
spec 8637 1 8638
= 740 638
imp 8640 89
all 8641
imp 8642 89
= 637 848
imp 8644 89
all 8645
imp 8646 89
+ 952 112
= 8648 590
+ 5326 127
= 8650 590
imp 8651 204
imp 8649 8652
imp 8647 8653
= 1046 1022
imp 8655 89
all 8656
imp 8657 89
+ 1120 127
= 8659 597
* 848 1
+ 8661 446
= 8662 597
imp 8663 204
imp 8660 8664
imp 8658 8665
all 8666
= 2358 1222
imp 8668 89
all 8669
imp 8670 89
+ 1483 446
= 8672 765
* 1022 1
+ 8674 17
= 8675 765
imp 8676 204
imp 8673 8677
imp 8671 8678
all 8679
all 8680
= 637 1187
imp 8682 89
all 8683
imp 8684 89
+ 1223 112
= 8686 798
* 1222 1
+ 8688 17
= 8689 798
imp 8690 204
imp 8687 8691
imp 8685 8692
all 8693
all 8694
all 8695
= 644 1036
= 647 1036
imp 8698 204
imp 8697 8699
imp 642 8700
all 8701
all 8702
all 8703
all 8704
spec 656 446 1987
spec 8705 127 8706
spec 8696 17 8707
spec 8681 112 8708
spec 8667 1 8709
spec 8654 5 8710
mp 8643 8711 1987
mp 648 8712 1987
mp 645 8713 1987
mp 108 8639 8714
= 1046 848
imp 8716 89
all 8717
imp 8718 89
= 8631 590
= 8633 590
imp 8721 361
imp 8720 8722
imp 8719 8723
= 2358 1022
imp 8725 89
all 8726
imp 8727 89
+ 1120 446
= 8729 597
+ 8661 127
= 8731 597
imp 8732 204
imp 8730 8733
imp 8728 8734
all 8735
= 1023 1222
imp 8737 89
all 8738
imp 8739 89
+ 1483 590
= 8741 765
imp 8742 8677
imp 8740 8743
all 8744
all 8745
spec 8696 112 8707
spec 8746 17 8747
spec 8736 5 8748
spec 8724 1 8749
mp 642 8750 1987
mp 645 8751 1987
mp 648 8752 1987
mp 204 8715 8753
subst 5430 5 1 8754 5432
subst 3215 1 5 8755 3224
refl 8625
law 8757
subst 8635 5 1 8756 8758
= 1 8648
refl 647
law 8761
subst 8760 647 446 1987 8762
subst 4816 647 8625 8759 8763
subst 8632 446 8625 8764 1987
mp 8626 8630 8765
mp 3260 1987 8766
intro 8767
gen 8768
mp 8624 1987 8769
intro 8770
dne 8771
mp 37 1987 8772
intro 8773
gen 8774
mp 665 1987 8775
intro 8776
dne 8777
intro 8778
mp 673 1987 1987
intro 8780
intro 8781
mp 675 1987 8782
intro 8783
dne 8784
mp 673 8779 8785
intro 8786
mp 384 1987 1987
intro 8788
intro 8789
mp 675 1987 8790
intro 8791
dne 8792
mp 384 8787 8793
intro 8794
mp 676 8795 1987
intro 8796
mp 666 1987 1987
intro 8798
intro 8799
mp 668 1987 8800
intro 8801
dne 8802
mp 666 8797 8803
intro 8804
mp 661 1987 1987
intro 8806
intro 8807
mp 668 1987 8808
intro 8809
dne 8810
mp 661 8805 8811
intro 8812
mp 669 8813 1987
intro 8814
intro 8815
gen 8816
gen 8817
gen 8818
gen 8819
mp 682 8622 8820
intro 8821
s 8631
+ 8823 1
= 8824 8631
imp 8825 89
all 8826
imp 8827 89
spec 181 644 1987
+ 8648 1
= 8830 8631
imp 8831 89
all 8832
imp 8833 89
= 8824 8648
imp 8835 89
all 8836
imp 8837 89
+ 5865 446
s 8839
+ 8840 1
* 848 17
+ 8842 127
= 8841 8843
imp 8844 89
all 8845
imp 8846 89
+ 8843 1
= 8848 5
imp 8849 89
all 8850
imp 8851 89
= 8841 5
imp 8853 89
all 8854
imp 8855 89
imp 8852 8856
imp 8847 8857
* 1022 127
+ 8859 590
s 8860
+ 8861 1
= 8862 17
imp 8863 89
all 8864
imp 8865 89
= 8862 5
imp 8867 89
all 8868
imp 8869 89
imp 108 8870
imp 8866 8871
all 8872
s 644
spec 125 8874 1987
spec 8873 647 8875
spec 8858 644 8876
+ 5338 638
+ 8878 1
= 8879 8648
imp 8880 89
all 8881
imp 8882 89
= 8824 8878
imp 8884 89
all 8885
imp 8886 89
+ 5865 848
= 8841 8888
imp 8889 89
all 8890
imp 8891 89
+ 8888 1
= 8893 5
imp 8894 89
all 8895
imp 8896 89
imp 8897 8856
imp 8892 8898
+ 643 636
spec 8873 8900 8875
spec 8899 647 8901
+ 5338 636
+ 8903 1
= 8904 8878
imp 8905 89
all 8906
imp 8907 89
= 8824 8903
imp 8909 89
all 8910
imp 8911 89
+ 5865 638
= 8841 8913
imp 8914 89
all 8915
imp 8916 89
+ 8913 1
= 8918 5
imp 8919 89
all 8920
imp 8921 89
imp 8922 8856
imp 8917 8923
+ 643 380
spec 8873 8925 8875
spec 8924 8900 8926
= 8874 8925
= 8823 1
imp 8929 8856
spec 110 8874 1987
spec 8930 8925 8931
= 1 8903
addS 643 112
law 8934
refl 8925
law 8936
subst 8933 8925 8874 8935 8937
mp 8928 8932 8938
mp 8912 8927 8939
+ 5338 1
= 8941 5338
imp 8942 89
all 8943
imp 8944 89
+ 5865 1
= 8946 5865
imp 8947 89
all 8948
imp 8949 89
+ 5865 5
= 8918 8951
imp 8952 89
all 8953
imp 8954 89
imp 3251 8955
imp 8950 8956
+ 8859 1
= 8958 8859
imp 8959 89
all 8960
imp 8961 89
+ 8859 17
+ 8963 1
+ 8859 5
= 8964 8965
imp 8966 89
all 8967
imp 8968 89
imp 108 8969
imp 8962 8970
all 8971
+ 6902 1
= 8973 112
imp 8974 89
all 8975
imp 8976 89
+ 6902 17
+ 8978 1
= 8979 135
imp 8980 89
all 8981
imp 8982 89
imp 108 8983
imp 8977 8984
all 8985
all 8986
spec 144 643 1987
spec 8987 643 8988
spec 8972 380 8989
spec 8957 636 8990
spec 92 643 1987
mp 8945 8991 8992
mp 642 8993 1987
mp 8908 8940 8994
mp 8887 8902 8995
+ 952 1
= 8997 8648
imp 8998 89
all 8999
imp 9000 89
= 8879 952
imp 9002 89
all 9003
imp 9004 89
= 8893 8842
imp 9006 89
all 9007
imp 9008 89
+ 8842 1
= 9010 5
imp 9011 89
all 9012
imp 9013 89
imp 9014 8897
imp 9009 9015
+ 8859 1022
+ 9017 1
= 9018 17
imp 9019 89
all 9020
imp 9021 89
= 9018 5
imp 9023 89
all 9024
imp 9025 89
imp 108 9026
imp 9022 9027
all 9028
spec 125 8900 1987
spec 9029 646 9030
spec 9016 647 9031
* 638 168
+ 9033 1
= 9034 952
imp 9035 89
all 9036
imp 9037 89
= 8879 9033
imp 9039 89
all 9040
imp 9041 89
* 848 380
= 8893 9043
imp 9044 89
all 9045
imp 9046 89
+ 9043 1
= 9048 5
imp 9049 89
all 9050
imp 9051 89
imp 9052 8897
imp 9047 9053
* 636 6
spec 9029 9055 9030
spec 9054 646 9056
= 8900 9055
= 8878 1
imp 9059 8897
spec 110 8900 1987
spec 9060 9055 9061
= 1 9033
mulS 636 5
law 9064
refl 9055
law 9066
subst 9063 9055 8900 9065 9067
mp 9058 9062 9068
mp 9042 9057 9069
= 9048 1120
imp 9071 89
all 9072
imp 9073 89
imp 5693 9074
imp 5864 9075
= 1023 1022
imp 9077 89
all 9078
imp 9079 89
* 1022 17
+ 9081 1
= 9082 1483
imp 9083 89
all 9084
imp 9085 89
imp 108 9086
imp 9080 9087
all 9088
= 2495 112
imp 9090 89
all 9091
imp 9092 89
* 1222 17
+ 9094 1
= 9095 148
imp 9096 89
all 9097
imp 9098 89
imp 108 9099
imp 9093 9100
all 9101
all 9102
spec 157 636 1987
spec 9103 636 9104
spec 9089 6 9105
spec 9076 1 9106
mp 5860 9107 5899
mp 186 9108 1987
mp 9038 9070 9109
mp 9005 9032 9110
= 647 647
spec 8999 17 1987
mp 9112 9113 8762
intro 9114
mp 9001 9111 9115
mp 8883 8996 9116
mp 8838 8877 9117
= 647 644
= 8648 1
imp 9120 8852
spec 110 647 1987
spec 9121 644 9122
= 1 8631
refl 644
law 9125
subst 9124 644 446 1987 9126
subst 9120 446 644 9127 1987
mp 9119 9123 9128
mp 8834 9118 9129
mp 8828 8829 9130
intro 9131
imp 204 89
spec 236 1 1987
spec 235 5 9134
mp 9133 9135 1987
mp 186 9132 9136
intro 9137
dne 9138
intro 9139
intro 9140
intro 9141
gen 9142
gen 9143
gen 9144
gen 9145
gen 9146
gen 9147
mp 657 8822 9148
intro 9149
+ 5 269
= 9151 127
spec 2874 269 1987
* 5 506
+ 17 9154
= 9155 1
= 25 42
spec 15 5 1987
spec 9157 269 9158
subst 9156 270 127 8597 9159
mp 9152 9153 9160
intro 9161
mp 2876 1987 9162
intro 9163
gen 9164
mp 273 8592 9165
intro 9166
dne 9167
intro 9168
gen 9169
gen 9170
gen 9171
gen 9172
mp 635 9150 9173
intro 9174
* 6 446
s 9176
* 9177 1
* 7868 17
s 9179
= 9178 9180
imp 9181 89
all 9182
imp 9183 89
imp 1471 9184
all 9185
imp 9186 89
all 9187
imp 204 450
imp 326 9189
all 9190
* 6 590
s 9192
* 9193 1
* 6498 17
s 9195
= 9194 9196
imp 9197 89
all 9198
imp 9199 89
imp 501 9200
all 9201
imp 9202 89
all 9203
imp 9204 89
imp 9191 9205
imp 441 9206
spec 520 17 1987
spec 9207 5 9208
mp 571 9209 1987
mp 578 9210 1987
+ 7873 112
= 5 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 8455 9217
imp 9218 89
imp 774 7525
imp 758 9220
all 9221
all 9222
imp 9223 89
imp 9219 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
s 8594
* 505 446
+ 9231 17
* 9230 9232
+ 446 9233
= 9234 540
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 538 9239
imp 9240 89
* 7903 112
s 9242
* 7902 597
+ 9244 127
* 9243 9245
+ 597 9246
= 9247 599
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 596 9252
imp 9253 89
imp 606 9254
imp 589 9255
all 9256
all 9257
imp 9258 89
imp 9241 9259
imp 9260 89
s 399
* 263 127
+ 9263 5
* 9262 9264
+ 127 9265
spec 9227 9266 1987
= 25 505
imp 9268 89
all 9269
imp 9270 89
imp 121 6729
spec 175 5 1987
spec 9272 263 9273
= 128 505
imp 9275 89
all 9276
imp 9277 89
= 25 127
imp 9279 89
all 9280
imp 9281 89
imp 2076 121
imp 1903 9283
imp 108 710
imp 3008 9285
all 9286
spec 125 5 1987
spec 9287 112 9288
spec 9284 263 9289
mp 9282 9290 1987
+ 6397 1
= 9292 505
imp 9293 89
all 9294
imp 9295 89
= 128 6397
imp 9297 89
all 9298
imp 9299 89
* 51 446
= 2072 9301
imp 9302 89
all 9303
imp 9304 89
+ 9301 1
= 9306 5
imp 9307 89
all 9308
imp 9309 89
imp 9310 2076
imp 9305 9311
= 1030 17
imp 9313 89
all 9314
imp 9315 89
imp 108 7331
imp 9316 9317
all 9318
spec 125 112 1987
spec 9319 5993 9320
spec 9312 263 9321
= 112 5993
imp 3353 2076
spec 110 112 1987
spec 9324 5993 9325
= 1 6397
spec 56 112 1987
refl 5993
law 9329
subst 9327 5993 112 9328 9330
mp 9323 9326 9331
mp 9300 9322 9332
= 9306 643
imp 9334 89
all 9335
imp 9336 89
imp 2076 9337
imp 5441 9338
= 313 638
imp 9340 89
all 9341
imp 9342 89
+ 5581 1
= 9344 952
imp 9345 89
all 9346
imp 9347 89
imp 108 9348
imp 9343 9349
all 9350
= 9344 148
imp 9352 89
all 9353
imp 9354 89
imp 108 9355
imp 571 9356
all 9357
all 9358
spec 157 51 1987
spec 9359 168 9360
spec 9351 112 9361
spec 9339 112 9362
mp 5437 9363 5450
spec 92 112 1987
mp 1841 9364 9365
mp 9296 9333 9366
mp 9278 9291 9367
mp 9271 9274 9368
mp 538 1987 9369
* 1 9264
+ 9371 127
* 9372 264
+ 9373 5
= 9266 9374
spec 9236 9372 1987
s 548
* 9377 9232
+ 446 9378
* 1 9232
+ 9380 446
* 9381 506
+ 9382 17
= 9379 9383
s 8456
* 7867 590
+ 9386 5
* 9385 9387
+ 590 9388
* 1 9387
+ 9390 590
* 9391 7868
+ 9392 5
= 9389 9393
all 9394
s 8479
* 7902 17
+ 9397 5
* 9396 9398
+ 17 9399
* 1 9398
+ 9401 17
* 9402 7903
+ 9403 5
= 9400 9404
all 9405
all 9406
spec 533 263 1987
spec 9407 127 9408
spec 9395 5 9409
spec 9384 1 9410
mp 9375 9376 9411
intro 9412
mp 9238 9370 9413
intro 9414
mp 9241 1987 9415
= 8534 9246
imp 9417 89
all 9418
imp 9419 89
* 7062 1
= 9421 5
imp 9422 89
all 9423
imp 9424 89
+ 765 5
= 9426 7099
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 7098 9431
imp 9432 89
imp 9425 9433
imp 7106 9434
+ 9386 112
* 9180 9436
= 169 7108
imp 9438 89
all 9439
imp 9440 89
+ 7113 17
= 798 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
* 7108 1
= 9450 5
imp 9451 89
all 9452
imp 9453 89
+ 798 5
= 9455 9442
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9441 9460
imp 9461 89
imp 9454 9462
imp 9449 9463
all 9464
= 169 7647
imp 9466 89
all 9467
imp 9468 89
+ 7652 17
= 1036 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9469 9475
imp 9476 89
* 7647 1
= 9478 5
imp 9479 89
all 9480
imp 9481 89
+ 1036 5
= 9483 9470
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9469 9488
imp 9489 89
imp 9482 9490
imp 9477 9491
all 9492
all 9493
= 1179 540
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 538 9499
imp 9500 89
+ 1179 5
= 9502 540
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 538 9507
imp 9508 89
imp 552 9509
imp 9501 9510
all 9511
all 9512
all 9513
spec 566 590 1987
spec 9514 446 9515
spec 9494 5 9516
spec 9465 1 9517
spec 9435 9437 9518
mp 606 9519 1987
= 8534 9243
imp 9521 89
all 9522
imp 9523 89
* 848 597
s 9525
* 9526 127
s 9527
= 9421 9528
imp 9529 89
all 9530
imp 9531 89
* 9528 5
= 9421 9533
imp 9534 89
all 9535
imp 9536 89
imp 9532 9537
= 9450 17
imp 9539 89
all 9540
imp 9541 89
= 9450 69
imp 9543 89
all 9544
imp 9545 89
imp 9542 9546
all 9547
spec 346 9177 1987
spec 9548 9180 9549
spec 9538 9436 9550
= 7 590
imp 9552 89
all 9553
imp 9554 89
* 6 597
s 9556
* 9557 1
= 9558 9528
imp 9559 89
all 9560
imp 9561 89
imp 9555 9562
spec 9563 5 1987
mp 589 9564 1987
mp 9524 9551 9565
mp 9420 9520 9566
intro 9567
intro 9568
gen 9569
gen 9570
mp 9258 9416 9571
intro 9572
mp 9261 9267 9573
intro 9574
mp 9229 1987 9575
intro 9576
gen 9577
mp 9188 9211 9578
intro 9579
dne 9580
intro 9581
intro 9582
intro 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 630 9175 9588
intro 9589
mp 538 1987 1987
intro 9591
intro 9592
mp 546 1987 9593
intro 9594
dne 9595
mp 538 1987 9596
mp 544 1987 1987
intro 9598
intro 9599
mp 546 1987 9600
intro 9601
dne 9602
+ 590 17
= 9604 9212
imp 9605 89
all 9606
imp 9607 89
= 8456 17
imp 9609 89
all 9610
+ 7908 127
= 1474 9612
imp 9613 89
all 9614
imp 9615 89
* 8 7868
+ 9617 112
= 9604 9618
spec 9614 8 1987
* 18 7903
+ 9621 127
= 3180 9622
* 5 7868
+ 9624 112
subst 4653 590 9625 1987 4762
* 17 7903
+ 9627 127
+ 9628 1
= 9629 9622
* 7903 5
= 1 9631
refl 8456
law 9633
subst 9632 8456 17 1987 9634
subst 5340 17 8456 9635 5348
+ 9628 9631
= 9637 1
* 127 446
* 1 9639
* 5 9639
+ 3379 112
+ 9641 9642
+ 5 9643
+ 4764 9644
+ 9640 9645
+ 1 9646
= 1 9622
= 9622 1
+ 9641 3379
+ 5 9650
+ 4764 9651
+ 9640 9652
+ 1 9653
+ 9654 112
* 446 590
* 5 9656
* 17 9656
+ 9658 3381
+ 17 9659
+ 4460 9660
+ 9657 9661
+ 5 9662
+ 9663 127
= 9664 1
+ 9653 112
+ 1 9666
+ 9662 127
+ 5 9668
= 9669 8
= 9668 1
+ 9652 112
+ 9640 9672
+ 9661 127
+ 9657 9674
+ 9657 1
= 9675 9676
= 9674 1
+ 9651 112
+ 4764 9679
+ 9660 127
+ 4460 9681
+ 4460 1
= 9682 9683
= 9681 1
+ 9650 112
+ 5 9686
+ 9659 127
+ 17 9688
= 9689 25
+ 9659 1
+ 3381 1
+ 9658 9692
= 9691 9693
* 590 597
* 112 9695
+ 9696 5
+ 9697 1
+ 9696 8
= 9698 9699
all 9700
spec 23 9641 1987
spec 9701 3379 9702
spec 9694 112 9703
refl 9687
law 9705
subst 9690 9686 9643 9704 9706
+ 9660 1
+ 17 9691
= 9708 9709
+ 112 8
= 159 9711
all 9712
spec 23 5 1987
spec 9713 9650 9714
spec 9710 112 9715
subst 9685 9687 9644 9707 9716
refl 9680
law 9718
subst 9684 9679 9644 9717 9719
+ 9661 1
+ 4460 9708
= 9721 9722
+ 4462 5
+ 9724 1
+ 4462 8
= 9725 9726
all 9727
spec 23 4764 1987
spec 9728 9651 9729
spec 9723 112 9730
subst 9678 9680 9645 9720 9731
refl 9673
law 9733
subst 9677 9672 9645 9732 9734
+ 9662 1
+ 9657 9721
= 9736 9737
* 17 9695
+ 9739 5
+ 9740 1
+ 9739 8
= 9741 9742
all 9743
spec 23 9640 1987
spec 9744 9652 9745
spec 9738 112 9746
subst 9671 9673 9646 9735 9747
refl 9667
law 9749
subst 9670 9666 9646 9748 9750
+ 9663 1
+ 5 9736
= 9752 9753
spec 23 1 1987
spec 22 9653 9755
spec 9754 112 9756
subst 9665 9667 9647 9751 9757
= 9622 4971
= 9621 1
+ 9639 446
+ 51 9761
* 13 9762
+ 5 17
+ 9656 590
+ 51 9765
* 9764 9766
= 9767 1
+ 9640 4764
+ 1 9769
+ 9770 9651
+ 9657 4460
+ 5 9772
+ 9773 9660
= 9774 1
+ 9769 9651
+ 1 9776
+ 9772 9660
+ 5 9778
= 9779 8
+ 9772 1
+ 9657 9683
= 9781 9782
spec 9744 4764 9745
spec 9783 9651 9784
refl 9777
law 9786
subst 9780 9776 9653 9785 9787
+ 9773 1
+ 5 9781
= 9789 9790
spec 22 9769 9755
spec 9791 9651 9792
subst 9775 9777 9654 9788 9793
* 1 9762
* 5 9762
+ 9795 9796
* 5 9766
* 17 9766
+ 9798 9799
= 9800 1
+ 9770 9796
+ 9773 9799
= 9803 9789
= 9799 1
* 5 9761
+ 2586 9806
* 17 51
* 17 9765
+ 9808 9809
= 9810 1
+ 5 9806
+ 17 9809
= 9813 25
+ 9656 1
* 17 9815
+ 9658 70
= 9816 9817
* 112 8
+ 148 335
= 9819 9820
all 9821
spec 74 5 1987
spec 9822 9639 9823
spec 9818 446 9824
refl 9812
law 9826
subst 9814 9806 9650 9825 9827
+ 1 9809
= 9810 9829
spec 53 5 1987
refl 9807
law 9832
subst 9830 2586 5 9831 9833
subst 9811 9812 9651 9828 9834
* 17 313
+ 9808 70
= 9836 9837
spec 9822 51 9823
spec 9838 9761 9839
subst 9805 9807 9651 9835 9840
refl 9802
law 9842
subst 9804 9796 9651 9841 9843
+ 1 9799
= 9800 9845
= 9798 1
* 1 9761
+ 52 9848
* 5 9765
+ 2586 9850
= 9851 1
+ 1 9848
+ 5 9850
= 9854 8
* 5 9815
+ 9657 59
= 9856 9857
spec 74 1 1987
spec 73 9639 9859
spec 9858 446 9860
refl 9853
law 9862
subst 9855 9848 9769 9861 9863
+ 1 9850
= 9851 9865
refl 9849
law 9867
subst 9866 52 1 2589 9868
subst 9852 9853 9770 9864 9869
* 5 313
+ 2586 59
= 9871 9872
spec 73 51 9859
spec 9873 9761 9874
subst 9847 9849 9770 9870 9875
refl 9797
law 9877
subst 9846 9795 9770 9876 9878
subst 9801 9802 9771 9844 9879
* 9764 1
+ 59 70
= 9881 9882
spec 80 1 1987
spec 79 5 9884
spec 9883 9762 9885
subst 9768 9797 9771 9880 9886
subst 9768 9771 9654 9794 9887
* 13 7868
* 9764 7903
= 9890 9881
= 7903 1
+ 9761 51
+ 9765 51
= 9894 1
+ 9639 2052
+ 9656 313
+ 51 9815
= 9897 9898
+ 9695 8
+ 9695 1
+ 5 9901
= 9900 9902
all 9903
spec 34 9639 1987
spec 9904 51 9905
spec 9899 446 9906
+ 446 51
+ 9639 9908
+ 590 51
+ 9656 9910
= 9911 9815
+ 1 590
= 1030 9913
spec 15 446 1987
spec 9914 51 9915
refl 9909
law 9917
subst 9912 9908 2052 9916 9918
+ 9765 1
+ 9656 1030
= 9920 9921
+ 9695 5
+ 9923 1
= 9924 9900
all 9925
spec 23 9639 1987
spec 9926 446 9927
spec 9922 51 9928
subst 9895 9909 9896 9919 9929
subst 9895 9896 9762 9907 9930
s 9761
= 1 9894
+ 9761 0
s 9934
+ 9765 0
s 9936
= 9937 193
add0 9761
law 9939
refl 9935
law 9941
subst 9938 9934 9761 9940 9942
addS 9761 0
law 9944
subst 9895 9935 9932 9943 9945
refl 9893
law 9947
subst 9933 9893 9932 9946 9948
= 7903 193
= 7902 1
* 2030 446
* 2052 590
= 9953 1
+ 446 9639
spec 9914 9639 9915
+ 9301 9639
* 51 590
+ 9958 9656
+ 1 9656
= 9959 9960
spec 56 446 1987
refl 9957
law 9963
subst 9961 9301 446 9962 9964
* 2052 1
* 446 1
+ 55 9967
= 9966 9968
* 1997 1
+ 55 59
= 9970 9971
all 9972
spec 80 51 1987
spec 9973 127 9974
spec 9969 446 9975
subst 9954 9957 9955 9965 9976
subst 9954 9955 9761 9956 9977
= 7902 3372
= 638 1
+ 127 51
= 2072 4976
spec 15 127 1987
spec 9982 51 9983
= 1 9908
= 9908 1
s 2315
+ 446 0
s 9988
= 9989 193
add0 127
law 9991
refl 9987
law 9993
subst 9990 2315 127 9992 9994
addS 127 0
law 9996
subst 9986 9987 636 9995 9997
refl 9981
law 9999
subst 9985 9981 636 9998 10000
subst 9980 9981 2030 9984 10001
refl 7867
law 10003
subst 9979 636 2030 10002 10004
subst 9951 9952 9761 9978 10005
refl 7868
law 10007
subst 9950 7867 9761 10006 10008
subst 9892 9932 9893 9949 10009
subst 9892 9893 9762 9931 10010
refl 9889
law 10012
subst 9891 7868 9762 10011 10013
= 9621 7908
spec 9157 1 9158
refl 9617
law 10017
subst 10015 8 13 10016 10018
subst 9760 9889 9763 10014 10019
subst 9760 9763 9654 9888 10020
refl 9618
law 10022
subst 9759 9617 9654 10021 10023
subst 9649 9655 9647 9758 10024
subst 9648 9618 9647 10025 10023
+ 9644 9770
+ 3381 127
+ 9658 10028
+ 17 10029
+ 10030 9773
= 10031 1
+ 4764 9643
+ 9640 10033
+ 1 10034
+ 5 10035
+ 4460 10029
+ 9657 10037
+ 5 10038
+ 17 10039
= 10040 1
+ 5 10034
+ 1 10042
+ 17 10038
+ 5 10044
= 10045 8
= 10044 1
+ 5 10033
+ 9640 10048
+ 17 10037
+ 9657 10050
= 10051 9676
+ 17 9683
+ 4460 25
= 10053 10054
+ 5 113
= 9711 10056
all 10057
spec 34 5 1987
spec 10058 4764 10059
spec 10055 9643 10060
refl 10049
law 10062
subst 10052 10048 9645 10061 10063
+ 17 9676
+ 9657 25
= 10065 10066
spec 10058 9640 10059
spec 10067 10033 10068
subst 10047 10049 9646 10064 10069
refl 10043
law 10071
subst 10046 10042 9646 10070 10072
spec 10058 1 10059
spec 32 10034 10074
subst 10041 10043 9647 10073 10075
+ 9643 9770
+ 5 10077
+ 10029 9773
+ 17 10079
= 10080 25
= 10079 1
+ 4764 9642
+ 9640 10083
+ 1 10084
+ 9641 10085
+ 4460 10028
+ 9657 10087
+ 5 10088
+ 9658 10089
= 10090 1
+ 9641 10084
+ 1 10092
+ 9658 10088
+ 5 10094
= 10095 8
= 10094 1
+ 9641 10083
+ 9640 10098
+ 9658 10087
+ 9657 10100
= 10101 9676
+ 9658 9683
+ 9658 1
+ 4460 10104
= 10103 10105
+ 9696 1
+ 5 10107
= 9699 10108
all 10109
spec 34 9641 1987
spec 10110 4764 10111
spec 10106 9642 10112
refl 10099
law 10114
subst 10102 10098 10033 10113 10115
+ 9658 9676
+ 9657 10104
= 10117 10118
spec 10110 9640 10111
spec 10119 10083 10120
subst 10097 10099 10034 10116 10121
refl 10093
law 10123
subst 10096 10092 10034 10122 10124
+ 9658 8
+ 5 10104
= 10126 10127
spec 10110 1 10111
spec 10128 10084 10129
subst 10091 10093 10035 10125 10130
+ 9642 9770
+ 9641 10132
+ 10028 9773
+ 9658 10134
= 10135 10104
= 10134 1
+ 4764 112
+ 9640 10138
+ 1 10139
+ 3379 10140
+ 4460 127
+ 9657 10142
+ 5 10143
+ 3381 10144
= 10145 1
+ 3379 10139
+ 1 10147
+ 3381 10143
+ 5 10149
= 10150 8
= 10149 1
+ 3379 10138
+ 9640 10153
+ 3381 10142
+ 9657 10155
= 10156 9676
+ 3381 9683
+ 4460 9692
= 10158 10159
* 112 597
+ 10161 8
+ 10161 1
+ 5 10163
= 10162 10164
all 10165
spec 34 3379 1987
spec 10166 4764 10167
spec 10160 112 10168
refl 10154
law 10170
subst 10157 10153 10083 10169 10171
+ 3381 9676
+ 9657 9692
= 10173 10174
spec 10166 9640 10167
spec 10175 10138 10176
subst 10152 10154 10084 10172 10177
refl 10148
law 10179
subst 10151 10147 10084 10178 10180
+ 3381 8
+ 5 9692
= 10182 10183
spec 10166 1 10167
spec 10184 10139 10185
subst 10146 10148 10085 10181 10186
+ 112 9770
+ 3379 10188
+ 127 9773
+ 3381 10190
= 10191 9692
= 10190 1
+ 112 9769
+ 1 10194
+ 127 9772
+ 5 10196
= 10197 8
= 10196 1
+ 112 4764
+ 9640 10200
+ 127 4460
+ 9657 10202
= 10203 9676
= 128 4971
spec 15 112 1987
spec 10205 4764 10206
refl 10201
law 10208
subst 10204 10200 10138 10207 10209
+ 127 9676
+ 9657 128
= 10211 10212
+ 446 8
+ 5 2072
= 10214 10215
all 10216
spec 34 112 1987
spec 10217 9640 10218
spec 10213 4764 10219
subst 10199 10201 10139 10210 10220
refl 10195
law 10222
subst 10198 10194 10139 10221 10223
+ 127 8
+ 5 128
= 10225 10226
spec 10217 1 10218
spec 10227 9769 10228
subst 10193 10195 10140 10224 10229
refl 10189
law 10231
subst 10192 10188 10140 10230 10232
+ 10028 1
+ 3381 128
= 10234 10235
+ 10161 5
+ 10237 1
= 10238 10162
all 10239
spec 23 3379 1987
spec 10240 112 10241
spec 10236 9770 10242
subst 10137 10189 10141 10233 10243
subst 10137 10141 10085 10187 10244
refl 10133
law 10246
subst 10136 10132 10085 10245 10247
+ 10029 1
+ 9658 10234
= 10249 10250
spec 9701 9642 9702
spec 10251 9770 10252
subst 10082 10133 10086 10248 10253
subst 10082 10086 10035 10131 10254
refl 10078
law 10256
subst 10081 10077 10035 10255 10257
+ 10030 1
+ 17 10249
= 10259 10260
spec 9713 9643 9714
spec 10261 9770 10262
subst 10032 10078 10036 10258 10263
subst 10032 10036 9647 10076 10264
+ 9644 8456
+ 10030 9631
= 10267 10259
= 9631 1
* 9762 1
* 9766 5
= 10271 1
* 9761 1
+ 55 10273
* 9765 5
+ 244 10275
= 10276 1
+ 1 10273
+ 5 10275
= 10279 8
= 10275 1
* 9639 1
+ 10282 9967
* 9656 5
+ 10284 4468
= 10285 1
+ 9640 9967
+ 9657 4468
= 10288 9676
spec 3373 1 3374
refl 10287
law 10291
subst 10289 9967 4764 10290 10292
+ 1 4468
= 10285 10294
= 10284 1
* 127 4764
* 446 4460
= 10298 1
* 1 127
* 10300 446
* 3379 1
* 5 9967
= 10302 10303
spec 86 1 1987
spec 85 127 10305
spec 10304 446 10306
* 127 1
* 10308 446
* 3392 590
= 10310 3372
= 9967 4764
spec 66 127 1987
spec 10312 1 10313
refl 10309
law 10315
subst 10311 10308 10300 10314 10316
= 1 10310
* 3392 1
* 446 59
= 10319 10320
* 4468 1
* 590 59
= 10322 10323
all 10324
spec 86 127 1987
spec 10325 1 10326
spec 10321 446 10327
subst 10318 10309 10297 10328 10316
subst 10299 10309 10301 10317 10329
subst 10299 10301 9640 10307 10330
* 127 9967
* 446 4468
= 10333 9967
refl 10332
law 10335
subst 10334 9967 4764 10290 10336
* 9656 1
* 446 3345
= 10338 10339
spec 10325 446 10326
spec 10340 1 10341
subst 10296 10332 10297 10337 10342
subst 10296 10297 9640 10331 10343
refl 10283
law 10345
subst 10295 10282 9640 10344 10346
subst 10286 10287 9769 10293 10347
* 9765 1
+ 10338 3345
= 10349 10350
* 9923 1
* 9695 1
+ 10353 59
= 10352 10354
all 10355
spec 80 9639 1987
spec 10356 446 10357
spec 10351 1 10358
subst 10281 10283 9769 10348 10359
refl 10278
law 10361
subst 10280 10273 9769 10360 10362
+ 1 10275
= 10276 10364
spec 56 1 1987
refl 10274
law 10367
subst 10365 55 1 10366 10368
subst 10277 10278 9770 10363 10369
* 9766 1
+ 55 10349
= 10371 10372
spec 9973 9761 9974
spec 10373 1 10374
subst 10272 10274 9770 10370 10375
= 9631 64
subst 10377 7868 9762 10011 9634
subst 10269 10270 9770 10376 10378
refl 10266
law 10380
subst 10268 8456 9770 10379 10381
+ 1 9631
= 9637 10383
= 9628 1
= 9628 4971
= 9627 1
= 9627 70
refl 9624
law 10389
subst 10388 7868 9762 10011 10390
subst 10387 9796 9651 9841 10391
refl 9625
law 10393
subst 10386 9624 9651 10392 10394
subst 10385 9679 9644 9717 10395
+ 9625 8456
refl 10397
law 10398
subst 10384 9625 9644 10396 10399
subst 9638 10266 10027 10382 10400
subst 9638 10027 9647 10265 10401
subst 9638 9647 9618 10026 10402
subst 9630 8456 17 9636 10403
subst 9623 9625 590 9626 10404
mp 9619 9620 10405
intro 10406
mp 9616 1987 10407
intro 10408
gen 10409
mp 9611 1987 10410
intro 10411
dne 10412
mp 9608 1987 10413
intro 10414
gen 10415
mp 543 9603 10416
intro 10417
dne 10418
mp 557 9597 10419
intro 10420
intro 10421
intro 10422
gen 10423
gen 10424
gen 10425
gen 10426
gen 10427
mp 567 9590 10428
intro 10429
+ 4644 17
* 741 10431
+ 112 10432
= 10433 1
* 5 112
* 1 10435
* 1 3364
* 112 112
* 17 10438
* 1 10439
+ 17 3364
+ 5 10441
+ 10440 10442
+ 10437 10443
+ 10436 10444
+ 64 10445
* 5 10431
+ 10447 112
* 10448 636
+ 10449 17
= 1 10450
= 10450 1
+ 10440 10441
+ 10437 10453
+ 10436 10454
+ 64 10455
+ 10456 5
* 17 127
* 5 10458
* 112 127
* 5 10460
* 127 127
* 112 10462
* 5 10463
+ 112 10460
+ 10464 10465
+ 10461 10466
+ 10459 10467
+ 3362 10468
+ 10469 17
= 10470 1
+ 10455 5
+ 64 10472
+ 10468 17
+ 3362 10474
+ 3362 1
= 10475 10476
= 10474 1
+ 10454 5
+ 10436 10479
+ 10467 17
+ 10459 10481
+ 10459 1
= 10482 10483
= 10481 1
+ 10453 5
+ 10437 10486
+ 10466 17
+ 10461 10488
+ 10461 1
= 10489 10490
= 10488 1
+ 10441 5
+ 10440 10493
+ 10465 17
+ 10464 10495
+ 10464 1
= 10496 10497
= 10495 1
+ 5 3364
+ 17 10500
+ 112 25
+ 17 113
= 10502 10503
all 10227
spec 34 17 1987
spec 10505 5 10506
spec 10504 3364 10507
+ 3364 5
+ 17 10509
+ 10460 17
+ 112 10511
= 10512 113
+ 10460 1
+ 1 10460
= 10514 10515
spec 15 3364 1987
spec 10516 5 10517
refl 10510
law 10519
subst 10513 10509 10500 10518 10520
+ 10465 1
+ 112 10514
= 10522 10523
+ 7395 1
= 10525 10225
all 10526
spec 23 17 1987
spec 10527 3364 10528
spec 10524 5 10529
subst 10499 10510 10501 10521 10530
subst 10499 10501 10442 10508 10531
refl 10494
law 10533
subst 10498 10493 10442 10532 10534
+ 10466 1
+ 10464 10522
= 10536 10537
* 446 446
* 127 10539
* 17 10540
+ 10541 5
+ 10542 1
+ 10541 8
= 10543 10544
all 10545
spec 23 10440 1987
spec 10546 10441 10547
spec 10538 5 10548
subst 10492 10494 10443 10535 10549
refl 10487
law 10551
subst 10491 10486 10443 10550 10552
+ 10467 1
+ 10461 10536
= 10554 10555
* 17 9639
+ 10557 5
+ 10558 1
+ 10557 8
= 10559 10560
all 10561
spec 23 10437 1987
spec 10562 10453 10563
spec 10556 5 10564
subst 10485 10487 10444 10553 10565
refl 10480
law 10567
subst 10484 10479 10444 10566 10568
+ 10468 1
+ 10459 10554
= 10570 10571
* 112 446
* 17 10573
+ 10574 5
+ 10575 1
+ 10574 8
= 10576 10577
all 10578
spec 23 10436 1987
spec 10579 10454 10580
spec 10572 5 10581
subst 10478 10480 10445 10569 10582
refl 10473
law 10584
subst 10477 10472 10445 10583 10585
+ 10469 1
+ 3362 10570
= 10587 10588
+ 10509 1
+ 3364 8
= 10590 10591
all 10592
spec 23 64 1987
spec 10593 10455 10594
spec 10589 5 10595
subst 10471 10473 10446 10586 10596
= 10450 42
= 10449 1
+ 10437 17
+ 64 10600
* 10601 2009
+ 10461 112
+ 3362 10603
* 10604 2030
= 10605 1
+ 64 10436
+ 10607 10454
+ 3362 10459
+ 10609 1
+ 3362 10483
= 10610 10611
spec 10593 10436 10594
spec 10612 10454 10613
* 64 2009
* 10600 2009
+ 10615 10616
* 3362 2030
* 10603 2030
+ 10618 10619
= 10620 1
+ 10607 10616
+ 10609 10619
= 10623 10610
= 10619 1
+ 10437 10440
+ 10626 10441
+ 10461 10464
+ 10628 1
+ 10461 10497
= 10629 10630
spec 10562 10440 10563
spec 10631 10441 10632
* 10437 2009
* 17 2009
+ 10634 10635
* 10461 2030
* 112 2030
+ 10637 10638
= 10639 1
+ 10626 10635
+ 10628 10638
= 10642 10629
= 10638 1
+ 9808 3364
* 112 51
+ 10646 10460
= 10647 10515
spec 53 17 1987
refl 10645
law 10650
subst 10648 9808 17 10649 10651
* 112 313
+ 10646 335
= 10653 10654
* 127 8
* 127 5
+ 10657 10308
= 10656 10658
all 10659
spec 74 17 1987
spec 10660 51 10661
spec 10655 112 10662
subst 10644 10645 10441 10652 10663
refl 10641
law 10665
subst 10643 10635 10441 10664 10666
+ 1 10638
= 10639 10668
= 10637 1
* 10437 51
* 10437 112
+ 10671 10672
* 10461 51
* 10461 127
+ 10674 10675
= 10676 1
+ 10437 10672
+ 10461 10675
= 10679 10490
= 10675 1
* 3364 112
* 1 10682
* 10460 127
* 5 10684
= 10685 59
* 10460 1
* 112 10308
= 10687 10688
* 10657 1
* 127 59
= 10690 10691
all 10692
spec 86 17 1987
spec 10693 112 10694
spec 10689 112 10695
refl 10683
law 10697
subst 10686 10682 10439 10696 10698
* 10461 1
* 5 10687
= 10700 10701
spec 85 3364 10305
spec 10702 112 10703
subst 10681 10683 10440 10699 10704
refl 10678
law 10706
subst 10680 10672 10440 10705 10707
+ 1 10675
= 10676 10709
spec 53 10437 1987
refl 10673
law 10712
subst 10710 10671 10437 10711 10713
subst 10677 10678 10626 10708 10714
* 10461 313
+ 10674 10700
= 10716 10717
* 10557 8
* 10557 5
* 10557 1
+ 10720 10721
= 10719 10722
all 10723
spec 74 10437 1987
spec 10724 51 10725
spec 10718 112 10726
subst 10670 10673 10626 10715 10727
refl 10636
law 10729
subst 10669 10634 10626 10728 10730
subst 10640 10641 10627 10667 10731
* 10603 1
+ 10700 335
= 10733 10734
* 10558 1
+ 10721 59
= 10736 10737
all 10738
spec 80 10437 1987
spec 10739 17 10740
spec 10735 2009 10741
subst 10625 10636 10627 10732 10742
subst 10625 10627 10454 10633 10743
refl 10622
law 10745
subst 10624 10616 10454 10744 10746
+ 1 10619
= 10620 10748
= 10618 1
* 64 51
* 64 112
+ 10751 10752
* 3362 51
* 3362 127
+ 10754 10755
= 10756 1
+ 64 10752
+ 3362 10755
= 10759 10476
* 3362 1
* 5 70
= 10761 10762
spec 85 5 10305
spec 10763 112 10764
refl 10758
law 10766
subst 10760 10752 10436 10765 10767
+ 1 10755
= 10756 10769
spec 53 64 1987
refl 10753
law 10772
subst 10770 10751 64 10771 10773
subst 10757 10758 10607 10768 10774
* 3362 313
+ 10754 10761
= 10776 10777
* 3364 8
* 3364 5
+ 10780 3428
= 10779 10781
all 10782
spec 74 64 1987
spec 10783 51 10784
spec 10778 112 10785
subst 10750 10753 10607 10775 10786
refl 10617
law 10788
subst 10749 10615 10607 10787 10789
subst 10621 10622 10608 10747 10790
* 10604 1
+ 10761 10733
= 10792 10793
* 10509 1
+ 3428 59
= 10795 10796
all 10797
spec 80 64 1987
spec 10798 10600 10799
spec 10794 2009 10800
subst 10606 10617 10608 10791 10801
subst 10606 10608 10456 10614 10802
* 10601 380
* 10604 636
= 10805 10792
= 636 1
+ 112 51
spec 10205 51 10206
= 1 9981
= 9981 1
s 2234
= 9987 193
add0 112
law 10814
refl 10812
law 10816
subst 10813 2234 112 10815 10817
addS 112 0
law 10819
subst 10811 10812 380 10818 10820
refl 10808
law 10822
subst 10810 10808 380 10821 10823
subst 10807 10808 2009 10809 10824
refl 10804
law 10826
subst 10806 380 2009 10825 10827
* 1 636
= 10449 10829
= 10448 1
+ 64 10437
+ 10832 17
+ 3362 10461
+ 10834 1
+ 3362 10490
= 10835 10836
spec 10593 10437 10594
spec 10837 17 10838
= 10448 3180
= 10447 1
* 1 10500
* 5 25
+ 3362 59
= 10843 10844
spec 73 5 9859
spec 10845 3364 10846
= 10447 59
= 10431 1
= 10431 42
= 10308 10300
spec 66 112 1987
spec 10851 17 10852
refl 523
law 10854
subst 10850 430 3364 10853 10855
subst 10849 10509 10500 10518 10856
refl 526
law 10858
subst 10848 523 10500 10857 10859
subst 10841 10842 10832 10847 10860
refl 527
law 10862
subst 10840 526 10832 10861 10863
subst 10831 10833 10601 10839 10864
refl 528
law 10866
subst 10830 527 10601 10865 10867
subst 10599 10804 10602 10828 10868
subst 10599 10602 10456 10803 10869
refl 529
law 10871
subst 10598 528 10456 10870 10872
subst 10452 10457 10446 10597 10873
subst 10451 529 10446 10874 10872
+ 10440 10500
+ 10437 10876
+ 10436 10877
+ 64 10878
+ 17 10879
+ 17 10460
+ 10464 10881
+ 10461 10882
+ 10459 10883
+ 3362 10884
+ 112 10885
= 10886 1
+ 17 10878
+ 64 10888
+ 112 10884
+ 3362 10890
= 10891 10476
= 10890 1
+ 17 10877
+ 10436 10894
+ 112 10883
+ 10459 10896
= 10897 10483
= 10896 1
+ 17 10876
+ 10437 10900
+ 112 10882
+ 10461 10902
= 10903 10490
= 10902 1
+ 10440 10501
+ 112 10881
+ 10464 10907
= 10908 10497
refl 10906
law 10910
subst 10909 10501 10442 10508 10911
+ 112 10497
+ 10464 113
= 10913 10914
spec 10505 10440 10506
spec 10915 10500 10916
subst 10905 10906 10443 10912 10917
refl 10901
law 10919
subst 10904 10900 10443 10918 10920
+ 112 10490
+ 10461 113
= 10922 10923
spec 10505 10437 10506
spec 10924 10876 10925
subst 10899 10901 10444 10921 10926
refl 10895
law 10928
subst 10898 10894 10444 10927 10929
+ 112 10483
+ 10459 113
= 10931 10932
spec 10505 10436 10506
spec 10933 10877 10934
subst 10893 10895 10445 10930 10935
refl 10889
law 10937
subst 10892 10888 10445 10936 10938
+ 112 10476
+ 3362 113
= 10940 10941
spec 10505 64 10506
spec 10942 10878 10943
subst 10887 10889 10446 10939 10944
= 10433 113
= 10432 1
+ 1 3396
+ 51 10948
* 10949 10500
* 5 127
+ 5 10951
+ 51 10952
* 10953 10881
= 10954 1
+ 10436 10626
+ 64 10956
+ 10500 10957
+ 10459 10628
+ 3362 10959
+ 10881 10960
= 10961 1
+ 10440 3364
+ 10437 10963
+ 10436 10964
+ 64 10965
+ 5 10966
+ 10464 10460
+ 10461 10968
+ 10459 10969
+ 3362 10970
+ 17 10971
= 10972 1
+ 5 10965
+ 64 10974
+ 17 10970
+ 3362 10976
= 10977 10476
= 10976 1
+ 5 10964
+ 10436 10980
+ 17 10969
+ 10459 10982
= 10983 10483
= 10982 1
+ 5 10963
+ 10437 10986
+ 17 10968
+ 10461 10988
= 10989 10490
+ 17 10497
+ 10464 25
= 10991 10992
spec 10058 10440 10059
spec 10993 3364 10994
refl 10987
law 10996
subst 10990 10986 10876 10995 10997
+ 17 10490
+ 10461 25
= 10999 11000
spec 10058 10437 10059
spec 11001 10963 11002
subst 10985 10987 10877 10998 11003
refl 10981
law 11005
subst 10984 10980 10877 11004 11006
+ 17 10483
+ 10459 25
= 11008 11009
spec 10058 10436 10059
spec 11010 10964 11011
subst 10979 10981 10878 11007 11012
refl 10975
law 11014
subst 10978 10974 10878 11013 11015
+ 17 10476
+ 3362 25
= 11017 11018
spec 10058 64 10059
spec 11019 10965 11020
subst 10973 10975 10879 11016 11021
+ 3364 10957
+ 5 11023
+ 10460 10960
+ 17 11025
= 11026 25
= 11025 1
+ 3364 10956
+ 64 11029
+ 10460 10959
+ 3362 11031
= 11032 10476
= 11031 1
+ 3364 10626
+ 10436 11035
+ 10460 10628
+ 10459 11037
= 11038 10483
= 11037 1
+ 3364 10440
+ 10437 11041
+ 10460 10464
+ 10461 11043
= 11044 10490
spec 10516 10440 10517
refl 11042
law 11047
subst 11045 11041 10963 11046 11048
+ 10460 10490
+ 10461 10514
= 11050 11051
+ 9639 8
+ 9639 1
+ 5 11054
= 11053 11055
all 11056
spec 34 3364 1987
spec 11057 10437 11058
spec 11052 10440 11059
subst 11040 11042 10964 11049 11060
refl 11036
law 11062
subst 11039 11035 10964 11061 11063
+ 10460 10483
+ 10459 10514
= 11065 11066
spec 11057 10436 11058
spec 11067 10626 11068
subst 11034 11036 10965 11064 11069
refl 11030
law 11071
subst 11033 11029 10965 11070 11072
+ 10460 10476
+ 3362 10514
= 11074 11075
spec 11057 64 11058
spec 11076 10956 11077
subst 11028 11030 10966 11073 11078
refl 11024
law 11080
subst 11027 11023 10966 11079 11081
+ 10881 1
+ 17 10514
= 11083 11084
spec 9713 3364 9714
spec 11085 10957 11086
subst 10962 11024 10967 11082 11087
subst 10962 10967 10879 11022 11088
* 51 10500
* 10948 10500
+ 11090 11091
* 51 10881
* 10952 10881
+ 11093 11094
= 11095 1
+ 10500 11091
+ 10881 11094
= 11098 11083
= 11094 1
+ 10436 10440
+ 10832 11101
+ 10459 10464
+ 10834 11103
= 11104 1
+ 10437 11101
+ 64 11106
+ 10461 11103
+ 3362 11108
= 11109 10476
+ 10461 10483
+ 10459 10490
= 11111 11112
+ 10557 1
+ 5 11114
= 10560 11115
all 11116
spec 34 10437 1987
spec 11117 10436 11118
spec 11113 10440 11119
refl 11107
law 11121
subst 11110 11106 10956 11120 11122
spec 10837 11101 10838
subst 11105 11107 10957 11123 11124
* 3396 10500
+ 10842 11126
* 5 10881
* 10951 10881
+ 11128 11129
= 11130 1
+ 10832 11126
+ 10834 11129
= 11133 10835
= 11129 1
* 3396 5
* 3396 3364
+ 11136 11137
* 10951 17
* 10951 10460
+ 11139 11140
= 11141 1
+ 10436 11137
+ 10459 11140
= 11144 10483
= 11140 1
* 112 3364
* 1 11147
* 127 10460
* 5 11149
= 11150 59
= 11149 1
* 430 112
* 4644 127
= 11154 10300
refl 11153
law 11156
subst 11155 430 3364 10853 11157
= 1 11154
* 4644 1
* 127 335
= 11160 11161
all 10321
spec 86 112 1987
spec 11163 17 11164
spec 11162 112 11165
subst 11159 11153 11147 11166 11157
subst 11152 11153 10682 11158 11167
subst 11152 10682 10439 10696 11168
refl 11148
law 11170
subst 11151 11147 10439 11169 11171
* 10951 1
* 5 10308
= 11173 11174
spec 85 112 10305
spec 11175 3364 11176
subst 11146 11148 10440 11172 11177
refl 11143
law 11179
subst 11145 11137 10440 11178 11180
+ 1 11140
= 11141 11182
= 11139 1
* 1 148
* 5 146
= 11186 59
spec 10851 5 10852
refl 11185
law 11189
subst 11187 148 10435 11188 11190
spec 11175 5 11176
subst 11184 11185 10436 11191 11192
refl 11138
law 11194
subst 11183 11136 10436 11193 11195
subst 11142 11143 11101 11181 11196
* 10951 25
+ 11139 11173
= 11198 11199
* 3357 8
* 3357 5
* 3357 1
+ 11202 11203
= 11201 11204
all 11205
spec 74 3396 1987
spec 11206 5 11207
spec 11200 3364 11208
subst 11135 11138 11101 11197 11209
refl 11132
law 11211
subst 11134 11126 11101 11210 11212
+ 1 11129
= 11130 11214
refl 11127
law 11216
subst 11215 10842 10832 10847 11217
subst 11131 11132 11102 11213 11218
* 10952 1
+ 59 11173
= 11220 11221
spec 79 3396 9884
spec 11222 10500 11223
subst 11100 11127 11102 11219 11224
subst 11100 11102 10957 11125 11225
refl 11097
law 11227
subst 11099 11091 10957 11226 11228
+ 1 11094
= 11095 11230
= 11093 1
* 51 3364
+ 244 11233
* 51 10460
+ 5581 11235
= 11236 1
+ 5 11233
+ 17 11235
= 11239 25
spec 56 3364 1987
refl 11238
law 11242
subst 11240 11233 3364 11241 11243
+ 1 11235
= 11236 11245
spec 56 5 1987
refl 11234
law 11248
subst 11246 244 5 11247 11249
subst 11237 11238 10500 11244 11250
* 51 25
+ 5581 55
= 11252 11253
* 51 8
+ 244 55
= 11255 11256
all 11257
spec 74 51 1987
spec 11258 5 11259
spec 11254 3364 11260
subst 11232 11234 10500 11251 11261
refl 11092
law 11263
subst 11231 11090 10500 11262 11264
subst 11096 11097 10958 11229 11265
* 10953 1
+ 55 11220
= 11267 11268
spec 9973 10948 9974
spec 11269 10500 11270
subst 10955 11092 10958 11266 11271
subst 10955 10958 10879 11089 11272
* 10949 523
* 10953 10431
= 11275 11267
refl 11274
law 11277
subst 11276 523 10500 10857 11278
* 1 10431
= 10432 11280
= 741 1
+ 10948 51
+ 10952 51
= 11284 1
+ 51 3396
+ 1 11286
+ 5 313
+ 51 8
= 11288 11289
spec 34 1 1987
spec 33 51 11291
spec 11290 3396 11292
+ 3396 51
+ 1 11294
+ 10951 51
+ 5 11296
= 11297 8
+ 10951 1
+ 1 10951
= 11299 11300
spec 15 3396 1987
spec 11301 51 11302
refl 11295
law 11304
subst 11298 11294 11286 11303 11305
+ 10952 1
+ 5 11299
= 11307 11308
spec 22 3396 9755
spec 11309 51 11310
subst 11285 11295 11287 11306 11311
subst 11285 11287 10949 11293 11312
s 10948
= 1 11284
+ 10948 0
s 11316
+ 10952 0
s 11318
= 11319 193
add0 10948
law 11321
refl 11317
law 11323
subst 11320 11316 10948 11322 11324
addS 10948 0
law 11326
subst 11285 11317 11314 11325 11327
refl 11283
law 11329
subst 11315 11283 11314 11328 11330
= 741 193
= 643 1
* 2009 1
* 2030 5
= 11335 1
+ 55 335
+ 244 10657
= 11338 1
+ 1 335
+ 5 10657
= 11341 8
spec 10851 1 10852
refl 11340
law 11344
subst 11342 335 3396 11343 11345
+ 1 10657
= 11338 11347
refl 11337
law 11349
subst 11348 55 1 10366 11350
subst 11339 11340 10948 11346 11351
* 2030 1
+ 55 10308
= 11353 11354
spec 9973 112 9974
spec 11355 1 11356
subst 11336 11337 10948 11352 11357
= 643 64
refl 385
law 11360
subst 11359 380 2009 10825 11361
subst 11333 11334 10948 11358 11362
refl 522
law 11364
subst 11332 385 10948 11363 11365
subst 11282 11314 11283 11331 11366
subst 11282 11283 10949 11313 11367
refl 524
law 11369
subst 11281 522 10949 11368 11370
subst 10947 11274 10950 11279 11371
subst 10947 10950 10879 11273 11372
refl 525
law 11374
subst 10946 524 10879 11373 11375
subst 10434 10880 10446 10945 11376
subst 10434 10446 529 10875 11377
gen 11378
gen 11379
gen 11380
gen 11381
mp 534 10430 11382
intro 11383
imp 501 9184
all 11385
imp 11386 89
all 11387
imp 11388 89
imp 204 11389
all 11390
spec 11390 1 1987
spec 92 1 1987
mp 92 11392 11393
intro 11394
imp 384 9184
all 11396
imp 11397 89
all 11398
imp 11399 89
imp 234 11400
imp 11390 11401
all 11402
= 7 0
imp 11404 89
all 11405
imp 11406 89
imp 11407 512
all 11408
imp 11409 89
all 11410
imp 11411 89
imp 97 11412
ind 11390
* 6 112
s 11415
* 11416 1
* 264 0
s 11418
= 11417 11419
imp 11420 89
all 11421
imp 11422 89
imp 11407 11423
all 11424
spec 11410 0 1987
spec 181 1 1987
imp 97 186
imp 262 11428
imp 108 5693
imp 1267 11430
all 11431
spec 125 193 1987
spec 11432 0 11433
spec 11429 1 11434
mp 11407 11435 1987
spec 97 1 1987
mp 97 11436 11437
mp 180 11427 11438
intro 11439
dne 11440
intro 11441
gen 11442
mp 11425 11426 11443
intro 11444
intro 11445
mp 11413 11414 11446
spec 8415 5 8416
mp 102 11448 8418
mp 234 11449 1987
mp 204 1987 11450
= 7 636
imp 11452 89
all 11453
imp 11454 89
* 7903 17
s 11456
= 9194 11457
imp 11458 89
all 11459
imp 11460 89
imp 11455 11461
all 11462
imp 11463 89
all 11464
imp 11465 89
* 462 5
= 11467 9385
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
* 592 5
= 11474 9396
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 1471 11481
imp 1841 11482
imp 7901 11483
imp 7894 11484
imp 7463 7951
imp 326 11486
all 11487
* 760 5
s 9421
= 11489 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 234 11497
imp 2876 11498
imp 11488 11499
imp 7947 11500
all 11501
= 313 597
imp 11503 89
all 11504
imp 11505 89
= 59 765
imp 11507 89
all 11508
imp 11509 89
imp 445 11510
imp 326 11511
all 11512
* 793 5
* 7182 1
s 11515
= 11514 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 234 11523
imp 457 11524
imp 11513 11525
imp 11506 11526
all 11527
all 11528
spec 478 112 1987
spec 11529 17 11530
spec 11502 17 11531
spec 11485 5 11532
mp 441 11533 1987
mp 453 11534 1987
spec 92 17 1987
mp 1786 11535 11536
mp 815 11537 1987
= 7 638
imp 11539 89
all 11540
imp 11541 89
* 9526 17
s 11543
= 9558 11544
imp 11545 89
all 11546
imp 11547 89
imp 11542 11548
all 11549
imp 11550 89
all 11551
imp 11552 89
= 7 848
imp 11554 89
all 11555
imp 11556 89
* 8168 1
* 8199 17
s 11559
= 11558 11560
imp 11561 89
all 11562
imp 11563 89
imp 11557 11564
all 11565
imp 11566 89
all 11567
imp 11568 89
* 127 11544
+ 11570 17
* 9526 11571
s 11572
= 9558 11573
imp 11574 89
all 11575
imp 11576 89
imp 11542 11577
all 11578
* 17 9385
+ 11580 1
spec 11567 11581 1987
* 793 1
= 11583 5
imp 11584 89
all 11585
imp 11586 89
s 9631
* 9243 11588
* 112 11588
+ 11590 5
* 7903 11591
s 11592
= 1 11573
* 9526 1
s 11595
* 127 11596
+ 11597 1
* 9526 11598
s 11599
* 9528 11596
= 11600 11601
* 8199 1
s 11603
* 5 11604
+ 11605 1
* 8199 11606
s 11607
* 8199 5
s 11609
* 11610 11604
= 11608 11611
all 11612
spec 489 7903 1987
spec 11613 112 11614
spec 11602 5 11615
refl 11593
law 11617
subst 11594 11593 11589 11616 11618
= 1 127
imp 11620 89
* 9528 11544
= 9558 11622
imp 11623 89
all 11624
imp 11625 89
* 8199 446
s 11627
= 11583 11628
imp 11629 89
all 11630
imp 11631 89
* 11628 5
= 11583 11633
imp 11634 89
all 11635
imp 11636 89
imp 11632 11637
= 9478 17
imp 11639 89
all 11640
imp 11641 89
= 9478 69
imp 11643 89
all 11644
imp 11645 89
imp 11642 11646
all 11647
* 193 590
s 11649
spec 346 11650 1987
spec 11648 9243 11651
spec 11638 11588 11652
= 11558 11628
imp 11654 89
all 11655
imp 11656 89
imp 9555 11657
spec 11658 1 1987
spec 210 1 1987
spec 209 127 11660
spec 349 1 1987
spec 348 127 11662
mp 11542 11663 1987
mp 3194 11661 11664
mp 11621 11665 1987
mp 2070 11659 11666
mp 9562 11653 11667
mp 11626 1987 11668
intro 11669
* 8199 112
s 11671
* 11628 11672
= 11558 11673
imp 11674 89
all 11675
imp 11676 89
subst 3215 1 127 1987 3224
* 848 765
s 11679
* 11680 1
= 11681 5
imp 11682 89
all 11683
imp 11684 89
* 11588 9243
= 1 11622
* 9528 1
* 1 9528
= 11688 11689
spec 66 9243 1987
spec 11690 11588 11691
refl 11589
law 11693
subst 11687 11589 11686 11692 11694
* 7152 1
= 11696 11544
imp 11697 89
all 11698
imp 11699 89
= 11681 11672
imp 11701 89
all 11702
imp 11703 89
* 11672 5
= 11681 11705
imp 11706 89
all 11707
imp 11708 89
imp 11704 11709
* 1022 798
s 11711
* 11712 1
= 11713 17
imp 11714 89
all 11715
imp 11716 89
= 11713 69
imp 11718 89
all 11719
imp 11720 89
imp 11717 11721
all 11722
spec 346 7123 1987
spec 11723 11588 11724
spec 11710 9243 11725
* 7123 17
= 11727 11588
spec 11698 17 1987
mp 11728 11729 1987
intro 11730
mp 11700 11726 11731
subst 11685 11686 11589 11695 11732
subst 11677 127 1 11678 11733
mp 11626 1987 11734
intro 11735
mp 11621 11670 11736
intro 11737
dne 11738
subst 11587 11589 11593 11619 11739
intro 11740
gen 11741
mp 11579 11582 11742
intro 11743
mp 11569 1987 11744
intro 11745
gen 11746
mp 11470 1987 11747
intro 11748
dne 11749
mp 11553 1987 11750
intro 11751
gen 11752
mp 11473 11538 11753
intro 11754
dne 11755
mp 11466 1987 11756
intro 11757
gen 11758
mp 11388 11451 11759
intro 11760
dne 11761
intro 11762
intro 11763
gen 11764
mp 11403 11447 11765
mp 11391 11395 11766
intro 11767
intro 11768
gen 11769
gen 11770
mp 521 11384 11771
intro 11772
s 148
* 17 11774
+ 11775 5
* 112 11776
s 11777
= 11778 1
* 17 17
* 5 11780
* 1 11781
* 1 17
+ 11783 3362
+ 11782 11784
+ 51 11785
s 430
* 11787 11774
= 1 11788
= 11788 1
+ 51 3362
+ 51 11783
* 11791 11792
+ 51 3364
+ 51 10435
* 11794 11795
= 11796 1
+ 11782 3362
+ 11792 11798
* 5 10439
+ 11800 3364
+ 11795 11801
= 11802 1
+ 11783 11798
+ 51 11804
+ 10435 11801
+ 51 11806
= 11807 313
+ 11800 1
+ 10435 11809
+ 10435 1
+ 11800 11811
= 11810 11812
+ 10458 8
+ 10458 1
+ 5 11815
= 11814 11816
all 11817
spec 34 11783 1987
spec 11818 11782 11819
spec 11813 3362 11820
refl 11805
law 11822
subst 11808 11804 11785 11821 11823
+ 11795 1
+ 51 11811
= 11825 11826
+ 1997 1
= 11828 11289
all 11829
spec 23 51 1987
spec 11830 11783 11831
spec 11827 11798 11832
subst 11803 11805 11786 11824 11833
* 51 11792
* 3362 11792
+ 11835 11836
* 51 11795
* 3364 11795
+ 11838 11839
= 11840 1
+ 11792 11836
+ 11795 11839
= 11843 11825
= 11839 1
+ 3362 11782
+ 3364 1
+ 1 3364
= 11847 11848
spec 15 3362 1987
spec 11849 11782 11850
* 3362 11783
+ 10754 11852
* 3364 51
* 3364 10435
+ 11854 11855
= 11856 1
+ 3362 11852
+ 3364 11855
= 11859 11847
= 11855 1
* 1 11780
* 5 11862
* 5 10438
* 17 11864
= 11865 1
* 64 11780
spec 10763 11780 10764
* 59 11780
* 69 10438
* 1 10438
= 11870 11871
= 70 11783
spec 66 5 1987
spec 11873 1 11874
refl 11869
law 11876
subst 11872 59 64 11875 11877
= 1 11870
spec 3388 1 3389
spec 84 11780 11880
subst 11879 11869 11863 11881 11877
subst 11866 11869 11867 11878 11882
subst 11866 11867 11782 11868 11883
* 17 11783
* 5 11885
* 112 10435
* 17 11887
= 11888 70
= 11887 1
* 11783 17
* 10435 1
* 5 335
= 11892 11893
spec 85 17 10305
spec 11894 17 11895
* 70 17
* 148 112
= 11898 3396
spec 3419 1 3420
refl 11897
law 11901
subst 11899 70 11783 11900 11902
= 1 11898
spec 10693 1 10694
spec 3387 17 11905
subst 11904 11897 11885 11906 11902
subst 11890 11897 11891 11903 11907
subst 11890 11891 11862 11896 11908
refl 11886
law 11910
subst 11889 11885 11862 11909 11911
spec 3430 11783 3431
subst 11861 11886 11863 11912 11913
subst 11861 11863 11782 11884 11914
refl 11858
law 11916
subst 11860 11852 11782 11915 11917
+ 1 11855
= 11856 11919
spec 53 3362 1987
refl 11853
law 11922
subst 11920 10754 3362 11921 11923
subst 11857 11858 11846 11918 11924
* 3364 313
+ 11854 3428
= 11926 11927
* 10460 8
* 10460 5
+ 11930 10687
= 11929 11931
all 11932
spec 74 3362 1987
spec 11933 51 11934
spec 11928 11783 11935
subst 11845 11853 11846 11925 11936
subst 11845 11846 11798 11851 11937
refl 11842
law 11939
subst 11844 11836 11798 11938 11940
+ 1 11839
= 11840 11942
= 11838 1
* 51 51
* 51 11783
+ 11945 11946
* 51 10435
+ 11945 11948
= 11949 1
+ 51 11946
+ 51 11948
= 11952 313
spec 56 11783 1987
refl 11951
law 11955
subst 11953 11946 11783 11954 11956
+ 1 11948
= 11949 11958
spec 56 51 1987
refl 11947
law 11961
subst 11959 11945 51 11960 11962
subst 11950 11951 11792 11957 11963
* 51 313
+ 11945 55
= 11965 11966
spec 11258 51 11259
spec 11967 11783 11968
subst 11944 11947 11792 11964 11969
refl 11837
law 11971
subst 11943 11835 11792 11970 11972
subst 11841 11842 11799 11941 11973
* 11794 1
+ 55 3428
= 11975 11976
spec 9973 3362 9974
spec 11977 11792 11978
subst 11797 11837 11799 11974 11979
subst 11797 11799 11786 11834 11980
* 11791 480
* 11794 11774
= 11983 11975
= 11774 1
+ 11783 51
+ 1 10435
= 11811 11987
spec 15 11783 1987
spec 11988 51 11989
s 11783
+ 10435 51
= 1 11992
= 11992 1
+ 11783 0
s 11995
+ 10435 0
s 11997
= 11998 193
add0 11783
law 12000
refl 11996
law 12002
subst 11999 11995 11783 12001 12003
addS 11783 0
law 12005
subst 11994 11996 11991 12004 12006
refl 11986
law 12008
subst 11993 11986 11991 12007 12009
= 11774 193
refl 480
law 12012
subst 12011 70 11783 11900 12013
subst 11985 11991 11986 12010 12014
subst 11985 11986 11792 11990 12015
refl 11982
law 12017
subst 11984 480 11792 12016 12018
* 1 11774
= 11788 12020
= 11787 1
+ 3362 51
spec 11849 51 11850
s 3362
+ 3364 51
= 1 12026
= 12026 1
+ 3362 0
s 12029
+ 3364 0
s 12031
= 12032 193
add0 3362
law 12034
refl 12030
law 12036
subst 12033 12029 3362 12035 12037
addS 3362 0
law 12039
subst 12028 12030 12025 12038 12040
refl 12023
law 12042
subst 12027 12023 12025 12041 12043
= 11787 193
refl 485
law 12046
subst 12045 69 3362 3421 12047
subst 12022 12025 12023 12044 12048
subst 12022 12023 11791 12024 12049
refl 486
law 12051
subst 12021 485 11791 12050 12052
subst 11790 11982 11793 12019 12053
subst 11790 11793 11786 11981 12054
subst 11789 486 11786 12055 12052
+ 11785 51
+ 10435 3364
+ 11800 12058
+ 12059 51
= 12060 1
+ 51 11784
+ 11782 12062
+ 11800 313
+ 51 11809
= 12064 12065
* 17 10463
+ 12067 8
+ 12067 1
+ 5 12069
= 12068 12070
all 12071
spec 34 11782 1987
spec 12072 51 12073
spec 12066 11784 12074
+ 11784 51
+ 11782 12076
+ 12058 51
+ 11800 12078
= 12079 11809
= 12078 1
+ 11783 11791
+ 10435 313
= 12083 11826
spec 11818 51 11819
spec 12084 3362 12085
+ 11783 12023
+ 10435 12026
= 12088 11811
refl 12087
law 12090
subst 12089 12023 11791 12024 12091
+ 12058 1
+ 10435 11847
= 12093 12094
+ 10458 5
+ 12096 1
= 12097 11814
all 12098
spec 23 11783 1987
spec 12099 3362 12100
spec 12095 51 12101
subst 12081 12087 12082 12092 12102
subst 12081 12082 12062 12086 12103
refl 12077
law 12105
subst 12080 12076 12062 12104 12106
+ 12059 1
+ 11800 12093
= 12108 12109
+ 12067 5
+ 12111 1
= 12112 12068
all 12113
spec 23 11782 1987
spec 12114 11784 12115
spec 12110 51 12116
subst 12061 12077 12063 12107 12117
subst 12061 12063 11786 12075 12118
s 11785
= 1 12060
+ 11785 0
s 12122
+ 12059 0
s 12124
= 12125 193
add0 11785
law 12127
refl 12123
law 12129
subst 12126 12122 11785 12128 12130
addS 11785 0
law 12132
subst 12061 12123 12120 12131 12133
refl 12057
law 12135
subst 12121 12057 12120 12134 12136
= 11778 193
= 11777 1
* 1 3362
+ 12140 5
+ 1 12141
* 17 12142
* 5 3364
+ 12144 17
+ 5 12145
* 112 12146
= 12147 1
* 17 12141
+ 70 12149
* 112 12145
+ 148 12151
= 12152 1
+ 11783 12149
+ 10435 12151
= 12155 11811
= 12151 1
* 17 12140
+ 12158 69
* 112 12144
+ 12160 430
= 12161 1
+ 11782 69
+ 11800 430
= 12164 11809
refl 12163
law 12166
subst 12165 69 3362 3421 12167
+ 1 430
= 12161 12169
= 12160 1
* 17 3362
* 1 12172
* 5 11147
= 12174 59
= 11147 1
* 3362 17
spec 3430 17 3431
* 69 17
= 11153 3396
refl 12179
law 12181
subst 12180 69 3362 3421 12182
= 1 11153
* 430 1
* 112 70
= 12185 12186
spec 10693 5 10694
spec 12187 17 12188
subst 12184 12179 12172 12189 12182
subst 12176 12179 12177 12183 12190
subst 12176 12177 11781 12178 12191
refl 12173
law 12193
subst 12175 12172 11781 12192 12194
* 11783 3362
spec 11894 3362 11895
* 70 3362
* 148 3364
= 12199 10437
refl 12198
law 12201
subst 12200 70 11783 11900 12202
= 1 12199
spec 3387 3362 11905
subst 12204 12198 12158 12205 12202
subst 12171 12198 12196 12203 12206
subst 12171 12196 12173 12197 12207
subst 12171 12173 11782 12195 12208
refl 12159
law 12210
subst 12170 12158 11782 12209 12211
subst 12162 12163 11798 12168 12212
+ 12144 1
* 112 12214
+ 12160 335
= 12215 12216
spec 10660 12140 10661
spec 12217 5 12218
subst 12157 12159 11798 12213 12219
refl 12154
law 12221
subst 12156 12149 11798 12220 12222
+ 1 12151
= 12152 12224
refl 12150
law 12226
subst 12225 70 11783 11900 12227
subst 12153 12154 11804 12223 12228
spec 10660 1 10661
spec 9821 12141 12230
subst 12148 12150 11804 12229 12231
subst 12148 11804 11785 11821 12232
= 11777 335
= 11776 1
+ 12141 1
+ 12145 5
= 12237 1
+ 12140 13
+ 12144 8
+ 5 12214
= 12240 12241
* 17 10460
+ 12243 8
+ 12243 1
+ 5 12245
= 12244 12246
all 12247
spec 34 12140 1987
spec 12248 1 12249
spec 12242 5 12250
+ 12140 8
+ 12144 18
= 12253 12214
refl 12252
law 12255
subst 12254 8 13 10016 12256
+ 12145 1
+ 12144 25
= 12258 12259
+ 12243 5
+ 12261 1
= 12262 12244
all 12263
spec 23 12140 1987
spec 12264 5 12265
spec 12260 1 12266
subst 12238 12252 12239 12257 12267
subst 12238 12239 12142 12251 12268
= 11776 13
= 11775 1
* 5 11792
* 17 11795
= 12273 1
+ 5 12140
spec 9157 12140 9158
* 5 11783
+ 2586 12277
* 17 10435
+ 9808 12279
= 12280 1
+ 5 12277
+ 17 12279
= 12283 25
= 12279 1
* 64 17
spec 10763 17 10764
* 59 17
* 69 112
= 12289 3396
refl 12288
law 12291
subst 12290 59 64 11875 12292
= 1 12289
spec 84 17 11880
subst 12294 12288 12277 12295 12292
subst 12285 12288 12286 12293 12296
subst 12285 12286 12140 12287 12297
refl 12282
law 12299
subst 12284 12277 12140 12298 12300
+ 1 12279
= 12280 12302
refl 12278
law 12304
subst 12303 2586 5 9831 12305
subst 12281 12282 12275 12301 12306
spec 9838 11783 9839
subst 12274 12278 12275 12307 12308
subst 12274 12275 12141 12276 12309
= 11775 70
refl 481
law 12312
subst 12311 480 11792 12016 12313
subst 12271 12272 12141 12310 12314
refl 482
law 12316
subst 12270 481 12141 12315 12317
subst 12235 12236 12142 12269 12318
refl 483
law 12320
subst 12234 482 12142 12319 12321
subst 12139 12143 11785 12233 12322
refl 484
law 12324
subst 12138 483 11785 12323 12325
subst 11779 12120 12057 12137 12326
subst 11779 12057 11786 12119 12327
subst 11779 11786 486 12056 12328
gen 12329
gen 12330
gen 12331
mp 490 11773 12332
intro 12333
* 6498 5
* 7123 1
s 12336
= 12335 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
= 58 446
imp 12345 89
all 12346
spec 7900 193 1987
spec 317 1 1987
mp 317 12348 12349
imp 710 186
imp 3003 12351
spec 11432 17 11433
spec 12352 112 12353
+ 193 5
= 12355 17
spec 499 5 1987
+ 6 17
= 12358 1
+ 51 13
+ 168 5
= 1 12361
= 12361 1
+ 1992 5
= 12364 1
+ 51 18
= 12366 313
refl 11289
law 12368
subst 12367 8 13 10016 12369
+ 51 25
= 2000 12371
spec 11830 5 11831
spec 12372 1 12373
subst 12365 11289 12360 12370 12374
= 12361 13
= 168 1
+ 5 51
spec 9157 51 9158
+ 17 51
= 1 12380
= 12380 1
s 2199
s 2201
= 12384 193
refl 12383
law 12386
subst 12385 2199 5 2581 12387
addS 5 0
law 12389
subst 12382 12383 6 12388 12390
refl 12378
law 12392
subst 12381 12378 6 12391 12393
subst 12377 12378 1997 12379 12394
refl 7
law 12396
subst 12376 6 1997 12395 12397
subst 12363 11828 12360 12375 12398
subst 12362 7 12360 12399 12397
+ 313 5
spec 11830 1 11831
spec 11829 5 12402
= 12358 42
= 6 1
+ 1 51
spec 15 1 1987
spec 14 51 12407
= 1 12378
= 12378 1
s 2965
= 12383 193
refl 12411
law 12413
subst 12412 2965 1 2980 12414
addS 1 0
law 12416
subst 12410 12411 193 12415 12417
refl 12406
law 12419
subst 12409 12406 193 12418 12420
subst 12405 12406 313 12408 12421
refl 12355
law 12423
subst 12404 193 313 12422 12424
subst 12359 12401 12360 12403 12425
subst 12359 12360 7 12400 12426
subst 12359 7 17 1987 12427
mp 12356 12357 12428
intro 12429
mp 501 12354 12430
mp 1311 12431 1987
mp 1471 12350 12432
* 8050 5
s 11696
= 12434 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
* 6498 1
* 6497 6497
* 6497 12444
s 12445
= 12443 12446
imp 12447 89
all 12448
= 313 6497
imp 12450 89
all 12451
imp 12452 89
spec 428 458 1987
spec 5447 446 5448
mp 5437 12455 5450
mp 7947 12456 1987
mp 12453 12454 12457
* 638 765
s 12459
* 12460 5
s 11681
= 12461 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
* 636 17
* 636 8049
* 12470 12471
+ 12472 5
* 8050 12473
= 12474 12435
imp 12475 89
all 12476
imp 12477 89
* 380 6497
* 4942 12479
+ 12480 1
spec 12467 12481 1987
* 6498 12481
* 7123 12480
s 12484
= 12483 12485
spec 12476 12480 1987
= 12474 1
* 6498 12480
+ 12489 12443
* 8050 12472
+ 12491 12434
= 12492 1
+ 12489 12446
* 8049 8049
* 8049 12495
s 12496
+ 12491 12497
= 12498 1
* 591 12480
s 12500
+ 12489 12501
* 7061 12472
s 12503
+ 12491 12504
= 12505 1
+ 6498 591
* 12507 12480
s 12508
+ 8050 7061
* 12510 12472
s 12511
* 1 12472
s 12513
= 12512 12514
= 1 7152
= 7152 1
+ 380 168
* 12518 590
s 12519
+ 636 380
* 12521 597
s 12522
= 12523 1
+ 6497 591
s 12525
= 1 12510
+ 8050 1
+ 8049 1
s 12529
= 12528 12530
spec 11 6497 1987
spec 12531 591 12532
refl 12507
law 12534
subst 12527 12507 12526 12533 12535
= 12523 193
* 12521 1
+ 646 385
= 12538 12539
+ 638 5
* 12541 1
+ 5326 59
= 12542 12543
all 12544
spec 80 380 1987
spec 12545 168 12546
spec 12540 590 12547
refl 12520
law 12549
subst 12537 12519 12525 12548 12550
subst 12524 12526 12507 12536 12551
s 4440
= 7152 12553
+ 380 17
s 12555
= 1 12521
addS 380 17
law 12558
refl 12518
law 12560
subst 12557 12518 12556 12559 12561
= 638 193
+ 636 112
= 1 12564
refl 12555
law 12566
subst 12565 12555 127 1987 12567
refl 636
law 12569
subst 12563 127 12555 12568 12570
subst 9980 12556 12518 12562 12571
refl 7123
law 12573
subst 12554 636 12518 12572 12574
subst 12517 12520 12507 12552 12575
subst 12516 7123 12507 12576 12574
refl 12509
law 12578
subst 12515 12507 7123 12577 12579
+ 12489 12500
s 12581
+ 12491 12503
s 12583
= 12584 193
= 1 12511
* 12510 1
* 8050 1
* 7061 1
+ 12588 12589
= 12587 12590
+ 12460 5
* 12592 1
* 12460 1
+ 12594 59
= 12593 12595
all 12596
spec 80 6498 1987
spec 12597 591 12598
spec 12591 12480 12599
refl 12508
law 12601
subst 12586 12508 12581 12600 12602
refl 12582
law 12604
subst 12585 12581 12508 12603 12605
addS 12489 12500
law 12607
subst 12506 12582 12509 12606 12608
subst 12506 12509 12485 12580 12609
+ 12491 193
= 12498 12611
= 1 12503
= 12503 1
* 168 4942
* 590 12479
* 12615 12616
* 597 12471
* 1 12618
= 12619 12496
* 380 12470
= 1 12621
= 12621 1
* 380 278
* 636 6249
= 12625 646
refl 12624
law 12627
subst 12626 278 590 1987 12628
+ 12144 10435
+ 3362 12630
+ 5 12631
= 1 12625
= 12625 1
+ 5 3362
* 2009 12635
* 2030 10441
= 12637 1
+ 12635 12630
+ 10441 1
+ 17 11847
= 12640 12641
spec 9713 3362 9714
spec 12642 12630 12643
* 51 12635
* 112 12635
+ 12645 12646
* 51 10441
* 127 10441
+ 12648 12649
= 12650 1
+ 12635 12646
+ 10441 12649
= 12653 12640
= 12649 1
+ 10435 12144
+ 1 10458
= 11815 12657
spec 15 10435 1987
spec 12658 12144 12659
* 112 3362
+ 148 12661
* 127 3364
+ 146 12663
= 12664 1
+ 10435 12661
+ 10458 12663
= 12667 11815
= 12663 1
* 5 430
* 17 4644
= 12671 70
refl 12670
law 12673
subst 12672 430 3364 10853 12674
* 10435 17
* 10458 1
* 17 10308
= 12677 12678
spec 3388 112 3389
spec 12679 17 12680
* 148 17
* 146 112
= 12683 3396
refl 12682
law 12685
subst 12684 148 10435 11188 12686
= 1 12683
* 146 1
* 127 70
= 12689 12690
spec 11163 5 11164
spec 12691 17 12692
subst 12688 12682 12661 12693 12686
subst 12669 12682 12676 12687 12694
subst 12669 12676 12670 12681 12695
subst 12669 12670 12144 12675 12696
refl 12666
law 12698
subst 12668 12661 12144 12697 12699
+ 1 12663
= 12664 12701
refl 12662
law 12703
subst 12702 148 10435 11188 12704
subst 12665 12666 12656 12700 12705
* 127 25
+ 146 10308
= 12707 12708
* 446 8
+ 3392 9967
= 12710 12711
all 12712
spec 74 112 1987
spec 12713 5 12714
spec 12709 3362 12715
subst 12655 12662 12656 12706 12716
subst 12655 12656 12630 12660 12717
refl 12652
law 12719
subst 12654 12646 12630 12718 12720
+ 1 12649
= 12650 12722
= 12648 1
* 51 3362
+ 244 12725
+ 5581 11233
= 12727 1
+ 5 12725
+ 17 11233
= 12730 25
spec 56 3362 1987
refl 12729
law 12733
subst 12731 12725 3362 12732 12734
+ 1 11233
= 12727 12736
refl 12726
law 12738
subst 12737 244 5 11247 12739
subst 12728 12729 12635 12735 12740
spec 11254 3362 11260
subst 12724 12726 12635 12741 12742
refl 12647
law 12744
subst 12723 12645 12635 12743 12745
subst 12651 12652 12639 12721 12746
spec 11355 12635 11356
subst 12638 12647 12639 12747 12748
subst 12638 12639 12632 12644 12749
* 2009 278
* 2030 6249
= 12752 11353
= 6249 1
* 1992 5
* 2009 17
= 12756 1
+ 244 69
+ 5581 430
= 12759 1
+ 5 69
+ 17 430
= 12762 25
refl 12761
law 12764
subst 12763 69 3362 3421 12765
= 12759 12169
refl 12758
law 12768
subst 12767 244 5 11247 12769
subst 12760 12761 12635 12766 12770
= 11334 11337
spec 9973 17 9974
spec 12772 5 12773
subst 12757 12758 12635 12771 12774
= 6249 11783
= 380 1
spec 7574 51 7575
= 1 10808
= 10808 1
= 10812 193
add0 17
law 12782
refl 12384
law 12784
subst 12781 2201 17 12783 12785
addS 17 0
law 12787
subst 12780 12384 168 12786 12788
refl 12380
law 12790
subst 12779 12380 168 12789 12791
subst 12777 12380 1992 12778 12792
refl 278
law 12794
subst 12776 168 1992 12793 12795
subst 12754 12755 12635 12775 12796
refl 12751
law 12798
subst 12753 278 12635 12797 12799
* 1 6249
= 12625 12801
subst 12802 380 2009 10825 12628
subst 12634 12751 12636 12800 12803
subst 12634 12636 12632 12750 12804
subst 12633 12624 12632 12805 12628
+ 5 10435
* 1992 12807
+ 17 10458
* 2009 12809
= 12810 1
+ 3362 12144
+ 12807 12812
+ 3364 12243
+ 12809 12814
= 12815 1
+ 10435 12812
+ 5 12817
+ 10458 12814
+ 17 12819
= 12820 25
= 12819 1
+ 3362 12656
+ 10458 12243
+ 3364 12824
= 12825 11847
refl 12823
law 12827
subst 12826 12656 12630 12660 12828
+ 10458 11847
+ 3364 11815
= 12830 12831
+ 10573 8
+ 10573 1
+ 5 12834
= 12833 12835
all 12836
spec 34 10435 1987
spec 12837 3362 12838
spec 12832 12144 12839
subst 12822 12823 12631 12829 12840
refl 12818
law 12842
subst 12821 12817 12631 12841 12843
+ 12809 1
+ 17 11815
= 12845 12846
spec 9713 10435 9714
spec 12847 12812 12848
subst 12816 12818 12632 12844 12849
* 51 12807
* 17 12807
+ 12851 12852
* 51 12809
* 112 12809
+ 12854 12855
= 12856 1
+ 12807 12852
+ 12809 12855
= 12859 12845
= 12855 1
+ 69 12279
* 112 10458
+ 430 12863
= 12864 1
+ 3362 12279
+ 3364 12863
= 12867 11847
= 12863 1
* 3362 112
spec 3430 112 3431
* 430 127
= 12872 10300
refl 12289
law 12874
subst 12873 69 3362 3421 12875
= 1 12872
spec 12187 112 12188
subst 12877 12289 12279 12878 12875
subst 12869 12289 12870 12876 12879
subst 12869 12870 12144 12871 12880
refl 12866
law 12882
subst 12868 12279 12144 12881 12883
+ 1 12863
= 12864 12885
refl 12862
law 12887
subst 12886 69 3362 3421 12888
subst 12865 12866 12812 12884 12889
* 112 25
+ 430 335
= 12891 12892
spec 10660 5 10661
spec 12893 10435 12894
subst 12861 12862 12812 12890 12895
refl 12858
law 12897
subst 12860 12852 12812 12896 12898
+ 1 12855
= 12856 12900
= 12854 1
+ 244 11948
* 51 10458
+ 5581 12904
= 12905 1
+ 5 11948
+ 17 12904
= 12908 25
spec 56 10435 1987
refl 12907
law 12911
subst 12909 11948 10435 12910 12912
+ 1 12904
= 12905 12914
refl 12903
law 12916
subst 12915 244 5 11247 12917
subst 12906 12907 12807 12913 12918
spec 11254 10435 11260
subst 12902 12903 12807 12919 12920
refl 12853
law 12922
subst 12901 12851 12807 12921 12923
subst 12857 12858 12813 12899 12924
spec 12772 12807 12773
subst 12811 12853 12813 12925 12926
subst 12811 12813 12632 12850 12927
* 1992 4942
* 2009 12470
= 12930 11334
= 12470 1
* 2009 5
* 2030 17
= 12934 1
+ 244 148
+ 5581 146
= 12937 1
+ 5 148
+ 17 146
= 12940 25
refl 12939
law 12942
subst 12941 148 10435 11188 12943
+ 1 146
= 12937 12945
refl 12936
law 12947
subst 12946 244 5 11247 12948
subst 12938 12939 12807 12944 12949
spec 11355 5 11356
subst 12935 12936 12807 12950 12951
= 12470 11783
refl 4942
law 12954
subst 12953 380 2009 10825 12955
subst 12932 12933 12807 12952 12956
refl 12929
law 12958
subst 12931 4942 12807 12957 12959
* 1 12470
= 12621 12961
refl 12615
law 12963
subst 12962 168 1992 12793 12964
subst 12623 12929 12808 12960 12965
subst 12623 12808 12632 12928 12966
subst 12623 12632 12624 12806 12967
subst 12623 12624 6497 12629 12968
subst 12622 12615 6497 12969 12964
* 8049 1
= 12971 12496
= 1 12618
= 12618 1
* 590 380
* 12975 6497
* 597 636
* 12977 8049
* 1 8049
= 12978 12979
spec 4454 380 4455
refl 12976
law 12982
subst 12980 12975 6497 12981 12983
= 1 12978
* 12977 1
* 597 646
= 12986 12987
spec 4485 380 4486
spec 12988 6497 12989
subst 12985 12976 12616 12990 12983
subst 12974 12976 12444 12984 12991
refl 12616
law 12993
subst 12973 12616 12444 12992 12994
refl 12445
law 12996
subst 12972 12444 12616 12995 12997
subst 12620 6497 12615 12970 12998
* 12470 1
* 7061 13000
* 12621 3344
= 13001 13002
* 7107 59
* 765 1
* 643 13005
= 13004 13006
all 13007
* 5338 59
* 952 70
= 13009 13010
all 13011
all 13012
spec 436 168 1987
spec 13013 590 13014
spec 13008 4942 13015
spec 13003 12479 13016
subst 12614 12617 12445 12999 13017
refl 12500
law 13019
subst 12613 12500 12445 13018 13020
refl 12494
law 13022
subst 12612 12445 12500 13021 13023
subst 12499 12502 12485 12610 13024
+ 12491 1
= 12492 13026
refl 12490
law 13028
subst 13027 12443 12446 1987 13029
subst 12493 12494 12485 13025 13030
+ 12472 1
* 8050 13032
+ 12491 12588
= 13033 13034
* 12460 8
+ 12461 12594
= 13036 13037
all 13038
spec 74 6498 1987
spec 13039 12480 13040
spec 13035 1 13041
subst 12488 12490 12485 13031 13042
mp 12486 12487 13043
intro 13044
mp 12478 12482 13045
intro 13046
mp 12469 1987 13047
intro 13048
gen 13049
mp 12449 12458 13050
intro 13051
dne 13052
mp 12442 1987 13053
intro 13054
gen 13055
mp 12347 12433 13056
intro 13057
dne 13058
mp 12344 1987 13059
intro 13060
gen 13061
mp 233 1987 13062
intro 13063
dne 13064
intro 13065
intro 13066
intro 13067
intro 13068
gen 13069
gen 13070
gen 13071
gen 13072
mp 479 12334 13073
intro 13074
* 4644 69
= 13076 1
* 112 83
* 112 69
* 127 13079
= 13080 1
* 112 10762
* 146 148
= 1 13083
spec 12691 70 12692
refl 432
law 13086
subst 13084 432 13082 13085 13087
= 13080 10308
= 13079 1
* 17 148
= 1 13091
= 13091 1
= 13091 70
refl 10762
law 13095
subst 13094 70 11783 11900 13096
subst 13093 12277 12140 12298 13097
subst 13092 10762 12140 13098 13096
* 17 64
= 12661 1
* 1 69
= 12670 59
refl 13102
law 13104
subst 13103 69 3362 3421 13105
* 11783 5
spec 11894 5 11895
* 70 5
= 12682 11783
refl 13109
law 13111
subst 13110 70 11783 11900 13112
= 1 12682
spec 3387 5 11905
subst 13114 13109 13100 13115 13112
subst 13101 13109 13107 13113 13116
subst 13101 13107 13102 13108 13117
subst 13101 13102 12140 13106 13118
= 13079 335
refl 83
law 13121
subst 13120 59 64 11875 13122
subst 13090 13100 12140 13119 13123
subst 13090 12140 10762 13099 13124
refl 13078
law 13126
subst 13089 83 10762 13125 13127
subst 13081 13082 432 13088 13128
spec 11162 59 11165
subst 13077 13078 432 13129 13130
gen 13131
gen 13132
gen 13133
gen 13134
mp 437 13075 13135
intro 13136
spec 419 1 1987
mp 326 13138 1987
* 17 11780
s 13140
= 979 13141
imp 13142 89
all 13143
imp 13144 89
s 59
* 6 13146
= 13147 423
spec 13143 13146 1987
s 64
* 193 13150
* 1 1
* 1 13152
s 13153
= 13151 13154
subst 5430 5 193 1987 5432
* 6 5
s 13157
* 6742 13158
= 13159 1
+ 13152 13153
+ 13152 13161
+ 13152 13162
+ 1 13163
+ 1 13164
+ 1 13165
+ 51 13166
+ 51 13167
* 193 193
* 193 13169
s 13170
* 6 6
* 6 13172
s 13173
= 1 13174
= 13174 1
+ 13167 51
+ 421 422
+ 421 13178
+ 421 13179
+ 5 13180
+ 5 13181
+ 5 13182
+ 51 13183
+ 13184 51
= 13185 1
+ 13166 51
+ 51 13187
+ 13183 51
+ 51 13189
= 13190 313
= 13189 1
+ 51 13165
+ 1 13193
spec 11290 13165 11292
+ 13165 51
+ 1 13196
+ 13182 51
+ 5 13198
= 13199 8
= 13198 1
+ 51 13164
+ 1 13202
spec 11290 13164 11292
+ 13164 51
+ 1 13205
+ 13181 51
+ 5 13207
= 13208 8
= 13207 1
+ 51 13163
+ 1 13211
spec 11290 13163 11292
+ 13163 51
+ 1 13214
+ 13180 51
+ 5 13216
= 13217 8
= 13216 1
+ 51 13162
+ 13152 13220
+ 421 313
+ 421 1
+ 51 13223
= 13222 13224
+ 11780 8
+ 11780 1
+ 5 13227
= 13226 13228
all 13229
spec 34 13152 1987
spec 13230 51 13231
spec 13225 13162 13232
+ 13162 51
+ 13152 13234
+ 13179 51
+ 421 13236
= 13237 13223
= 13236 1
+ 51 13161
+ 13152 13240
spec 13225 13161 13232
+ 13161 51
+ 13152 13243
+ 13178 51
+ 421 13245
= 13246 13223
= 13245 1
+ 51 13153
+ 13152 13249
spec 13225 13153 13232
+ 13153 51
+ 13152 13252
+ 422 51
+ 421 13254
= 13255 13223
+ 422 1
+ 1 422
= 13257 13258
spec 15 13153 1987
spec 13259 51 13260
refl 13253
law 13262
subst 13256 13252 13249 13261 13263
+ 13178 1
+ 421 13257
= 13265 13266
+ 11780 5
+ 13268 1
= 13269 13226
all 13270
spec 23 13152 1987
spec 13271 13153 13272
spec 13267 51 13273
subst 13248 13253 13250 13264 13274
subst 13248 13250 13240 13251 13275
refl 13244
law 13277
subst 13247 13243 13240 13276 13278
+ 13179 1
+ 421 13265
= 13280 13281
spec 13271 13161 13272
spec 13282 51 13283
subst 13239 13244 13241 13279 13284
subst 13239 13241 13220 13242 13285
refl 13235
law 13287
subst 13238 13234 13220 13286 13288
+ 13180 1
+ 421 13280
= 13290 13291
spec 13271 13162 13272
spec 13292 51 13293
subst 13219 13235 13221 13289 13294
subst 13219 13221 13211 13233 13295
refl 13215
law 13297
subst 13218 13214 13211 13296 13298
+ 13181 1
+ 5 13290
= 13300 13301
spec 22 13163 9755
spec 13302 51 13303
subst 13210 13215 13212 13299 13304
subst 13210 13212 13202 13213 13305
refl 13206
law 13307
subst 13209 13205 13202 13306 13308
+ 13182 1
+ 5 13300
= 13310 13311
spec 22 13164 9755
spec 13312 51 13313
subst 13201 13206 13203 13309 13314
subst 13201 13203 13193 13204 13315
refl 13197
law 13317
subst 13200 13196 13193 13316 13318
+ 13183 1
+ 5 13310
= 13320 13321
spec 22 13165 9755
spec 13322 51 13323
subst 13192 13197 13194 13319 13324
subst 13192 13194 13167 13195 13325
refl 13188
law 13327
subst 13191 13187 13167 13326 13328
+ 13184 1
+ 51 13320
= 13330 13331
spec 11830 13166 11831
spec 13332 51 13333
subst 13186 13188 13168 13329 13334
s 13167
= 1 13185
+ 13167 0
s 13338
+ 13184 0
s 13340
= 13341 193
add0 13167
law 13343
refl 13339
law 13345
subst 13342 13338 13167 13344 13346
addS 13167 0
law 13348
subst 13186 13339 13336 13347 13349
refl 13177
law 13351
subst 13337 13177 13336 13350 13352
= 13174 193
= 13173 1
+ 1 13152
+ 1 13356
+ 51 13357
* 313 13358
+ 5 421
+ 5 13360
+ 51 13361
* 1997 13362
= 13363 1
+ 1 13162
+ 13358 13365
+ 5 13179
+ 13362 13367
= 13368 1
+ 13357 13365
+ 51 13370
+ 13361 13367
+ 51 13372
= 13373 313
= 13372 1
+ 13356 13365
+ 1 13376
+ 13360 13367
+ 5 13378
= 13379 8
= 13378 1
+ 13152 13365
+ 1 13382
+ 421 13367
+ 5 13384
= 13385 8
+ 421 8
+ 5 13223
= 13387 13388
spec 13230 1 13231
spec 13389 13162 13390
refl 13383
law 13392
subst 13386 13382 13164 13391 13393
+ 13360 1
= 13395 13388
spec 22 13152 9755
spec 13396 13365 13397
subst 13381 13383 13165 13394 13398
refl 13377
law 13400
subst 13380 13376 13165 13399 13401
+ 13361 1
+ 5 13395
= 13403 13404
spec 22 13356 9755
spec 13405 13365 13406
subst 13375 13377 13166 13402 13407
refl 13371
law 13409
subst 13374 13370 13166 13408 13410
+ 13362 1
+ 51 13403
= 13412 13413
spec 11830 13357 11831
spec 13414 13365 13415
subst 13369 13371 13167 13411 13416
* 51 13358
* 1 13358
+ 13418 13419
* 51 13362
* 5 13362
+ 13421 13422
= 13423 1
+ 13358 13419
+ 13362 13422
= 13426 13412
= 13422 1
* 1 13357
+ 52 13429
* 5 13361
+ 2586 13431
= 13432 1
+ 1 13429
+ 5 13431
= 13435 8
= 13431 1
* 1 13356
+ 13152 13438
* 5 13360
+ 421 13440
= 13441 13223
* 5 8
+ 421 59
= 13443 13444
spec 73 1 9859
spec 13445 13152 13446
refl 13439
law 13448
subst 13442 13438 13161 13447 13449
spec 13445 13356 13446
subst 13437 13439 13162 13450 13451
refl 13434
law 13453
subst 13436 13429 13162 13452 13454
+ 1 13431
= 13432 13456
refl 13430
law 13458
subst 13457 52 1 2589 13459
subst 13433 13434 13365 13455 13460
spec 9873 13357 9874
subst 13428 13430 13365 13461 13462
refl 13425
law 13464
subst 13427 13419 13365 13463 13465
+ 1 13422
= 13423 13467
= 13421 1
* 51 13357
+ 11945 13470
* 51 13361
+ 11945 13472
= 13473 1
+ 51 13470
+ 51 13472
= 13476 313
= 13472 1
* 51 13356
+ 55 13479
* 51 13360
+ 244 13481
= 13482 1
+ 1 13479
+ 5 13481
= 13485 8
= 13481 1
* 51 13152
+ 55 13488
* 51 421
+ 244 13490
= 13491 1
+ 1 13488
+ 5 13490
= 13494 8
spec 56 13152 1987
refl 13493
law 13497
subst 13495 13488 13152 13496 13498
+ 1 13490
= 13491 13500
refl 13489
law 13502
subst 13501 55 1 10366 13503
subst 13492 13493 13356 13499 13504
spec 11258 1 11259
spec 11257 13152 13506
subst 13487 13489 13356 13505 13507
refl 13484
law 13509
subst 13486 13479 13356 13508 13510
+ 1 13481
= 13482 13512
refl 13480
law 13514
subst 13513 55 1 10366 13515
subst 13483 13484 13357 13511 13516
spec 11257 13356 13506
subst 13478 13480 13357 13517 13518
refl 13475
law 13520
subst 13477 13470 13357 13519 13521
+ 1 13472
= 13473 13523
refl 13471
law 13525
subst 13524 11945 51 11960 13526
subst 13474 13475 13358 13522 13527
spec 11967 13357 11968
subst 13469 13471 13358 13528 13529
refl 13420
law 13531
subst 13468 13418 13358 13530 13532
subst 13424 13425 13366 13466 13533
spec 9973 1 9974
spec 9972 13358 13535
subst 13364 13420 13366 13534 13536
subst 13364 13366 13167 13417 13537
* 313 13169
* 1997 13172
= 13540 9970
= 13172 1
* 313 313
* 1997 1997
= 13544 1
+ 313 13356
spec 11829 13356 12402
* 1 313
+ 11965 13548
* 51 1997
* 5 1997
+ 13550 13551
= 13552 1
+ 313 13548
+ 1997 13551
= 13555 11828
= 13551 1
+ 52 13152
+ 2586 421
+ 1 421
= 13559 13560
refl 13558
law 13562
subst 13561 52 1 2589 13563
spec 9873 1 9874
subst 13557 13558 13356 13564 13565
refl 13554
law 13567
subst 13556 13548 13356 13566 13568
+ 1 13551
= 13552 13570
= 13550 1
+ 11945 244
= 13573 1
+ 51 55
+ 51 244
= 13576 313
refl 13575
law 13578
subst 13577 55 1 10366 13579
+ 1 244
= 13573 13581
refl 11966
law 13583
subst 13582 11945 51 11960 13584
subst 13574 13575 313 13580 13585
spec 11967 1 11968
subst 13572 11966 313 13586 13587
refl 13549
law 13589
subst 13571 11965 313 13588 13590
subst 13553 13554 13546 13569 13591
spec 9972 313 13535
subst 13545 13549 13546 13592 13593
subst 13545 13546 13358 13547 13594
* 313 193
* 1997 6
= 13597 9970
refl 13596
law 13599
subst 13598 193 313 12422 13600
* 1 6
= 13172 13602
refl 13169
law 13604
subst 13603 193 313 12422 13605
subst 13542 13596 13543 13601 13606
subst 13542 13543 13358 13595 13607
refl 13539
law 13609
subst 13541 13169 13358 13608 13610
* 1 13172
= 13173 13612
refl 13170
law 13614
subst 13613 193 313 12422 13615
subst 13355 13539 13359 13611 13616
subst 13355 13359 13167 13538 13617
refl 13171
law 13619
subst 13354 13170 13167 13618 13620
subst 13176 13336 13177 13353 13621
subst 13176 13177 13168 13335 13622
subst 13175 13171 13168 13623 13620
+ 51 313
+ 51 13356
* 13625 13626
+ 51 1997
+ 51 13360
* 13628 13629
= 13630 1
+ 1 13365
+ 51 13632
+ 13626 13633
+ 5 13367
+ 51 13635
+ 13629 13636
= 13637 1
+ 13356 13633
+ 51 13639
+ 13360 13636
+ 51 13641
= 13642 313
= 13641 1
+ 13152 13633
+ 1 13645
+ 421 13636
+ 5 13647
= 13648 8
= 13647 1
+ 13152 13632
+ 51 13651
+ 421 13635
+ 51 13653
= 13654 313
= 13653 1
spec 13389 13365 13390
subst 13656 13383 13165 13394 13657
refl 13652
law 13659
subst 13655 13651 13165 13658 13660
spec 13225 13632 13232
subst 13650 13652 13193 13661 13662
refl 13646
law 13664
subst 13649 13645 13193 13663 13665
spec 13396 13633 13397
subst 13644 13646 13194 13666 13667
subst 13644 13194 13167 13195 13668
refl 13640
law 13670
subst 13643 13639 13167 13669 13671
+ 13629 1
+ 51 13395
= 13673 13674
spec 11830 13356 11831
spec 13675 13633 13676
subst 13638 13640 13168 13672 13677
* 51 13626
* 313 13626
+ 13679 13680
* 51 13629
* 1997 13629
+ 13682 13683
= 13684 1
+ 13626 13680
+ 13629 13683
= 13687 13673
= 13683 1
+ 1 13161
+ 13626 13690
+ 5 13178
+ 13629 13692
= 13693 1
+ 13356 13690
+ 51 13695
+ 13360 13692
+ 51 13697
= 13698 313
= 13697 1
+ 13152 13690
+ 1 13701
+ 421 13692
+ 5 13703
= 13704 8
spec 13389 13161 13390
refl 13702
law 13707
subst 13705 13701 13365 13706 13708
spec 13396 13690 13397
subst 13700 13702 13632 13709 13710
refl 13696
law 13712
subst 13699 13695 13632 13711 13713
spec 13675 13690 13676
subst 13694 13696 13633 13714 13715
* 1 13626
+ 13679 13717
* 5 13629
+ 13682 13719
= 13720 1
+ 13626 13717
+ 13629 13719
= 13723 13673
= 13719 1
+ 52 13438
+ 2586 13440
= 13727 1
+ 1 13438
+ 5 13440
= 13730 8
refl 13729
law 13732
subst 13731 13438 13161 13447 13733
+ 1 13440
= 13727 13735
refl 13726
law 13737
subst 13736 52 1 2589 13738
subst 13728 13729 13690 13734 13739
spec 9873 13356 9874
subst 13725 13726 13690 13740 13741
refl 13722
law 13743
subst 13724 13717 13690 13742 13744
+ 1 13719
= 13720 13746
= 13682 1
+ 11945 13479
+ 11945 13481
= 13750 1
+ 51 13479
+ 51 13481
= 13753 313
refl 13752
law 13755
subst 13754 13479 13356 13508 13756
= 13750 13512
refl 13749
law 13759
subst 13758 11945 51 11960 13760
subst 13751 13752 13626 13757 13761
spec 11967 13356 11968
subst 13748 13749 13626 13762 13763
refl 13718
law 13765
subst 13747 13679 13626 13764 13766
subst 13721 13722 13691 13745 13767
spec 9972 13626 13535
subst 13689 13718 13691 13768 13769
subst 13689 13691 13633 13716 13770
refl 13686
law 13772
subst 13688 13680 13633 13771 13773
+ 1 13683
= 13684 13775
refl 13681
law 13777
subst 13776 13679 13626 13764 13778
subst 13685 13686 13634 13774 13779
* 13628 1
+ 55 9970
= 13781 13782
spec 9973 313 9974
spec 13783 13626 13784
subst 13631 13681 13634 13780 13785
subst 13631 13634 13168 13678 13786
* 193 1
s 13788
* 13625 13789
* 13628 13158
= 13791 13781
= 13158 1
+ 13356 51
+ 13360 51
= 13795 1
+ 51 13152
+ 1 13797
spec 11290 13152 11292
+ 13152 51
+ 1 13800
+ 421 51
+ 5 13802
= 13803 8
= 13223 13560
spec 15 13152 1987
spec 13805 51 13806
refl 13801
law 13808
subst 13804 13800 13797 13807 13809
spec 13396 51 13397
subst 13796 13801 13798 13810 13811
subst 13796 13798 13626 13799 13812
s 13356
= 1 13795
+ 13356 0
s 13816
+ 13360 0
s 13818
= 13819 193
add0 13356
law 13821
refl 13817
law 13823
subst 13820 13816 13356 13822 13824
addS 13356 0
law 13826
subst 13796 13817 13814 13825 13827
refl 13794
law 13829
subst 13815 13794 13814 13828 13830
= 13158 193
= 13157 1
* 313 1
* 1997 5
= 13835 1
+ 55 13152
+ 244 421
= 13838 13560
refl 13837
law 13840
subst 13839 55 1 10366 13841
spec 9972 1 13535
subst 13836 13837 13356 13842 13843
= 13157 64
refl 13788
law 13846
subst 13845 193 313 12422 13847
subst 13833 13834 13356 13844 13848
refl 13789
law 13850
subst 13832 13788 13356 13849 13851
subst 13793 13814 13794 13831 13852
subst 13793 13794 13626 13813 13853
refl 13790
law 13855
subst 13792 13789 13626 13854 13856
* 1 13158
= 13159 13858
s 193
= 6742 1
+ 313 51
+ 1997 51
= 13863 1
+ 51 12406
+ 51 12378
= 13866 313
refl 13865
law 13868
subst 13867 12406 313 12408 13869
spec 11829 51 12402
subst 13864 13865 13625 13870 13871
s 313
= 1 13863
+ 313 0
s 13875
+ 1997 0
s 13877
= 13878 193
add0 313
law 13880
refl 13876
law 13882
subst 13879 13875 313 13881 13883
addS 313 0
law 13885
subst 13864 13876 13873 13884 13886
refl 13862
law 13888
subst 13874 13862 13873 13887 13889
= 6742 193
refl 13860
law 13892
subst 13891 193 313 12422 13893
subst 13861 13873 13862 13890 13894
subst 13861 13862 13625 13872 13895
* 13860 13789
refl 13897
law 13898
subst 13859 13860 13625 13896 13899
subst 13160 13790 13627 13857 13900
subst 13160 13627 13168 13787 13901
subst 13160 13168 13171 13624 13902
subst 13155 193 5 13156 13903
mp 13148 13149 13904
intro 13905
mp 13145 1987 13906
intro 13907
gen 13908
mp 196 13139 13909
intro 13910
dne 13911
intro 13912
gen 13913
mp 429 13137 13914
intro 13915
spec 198 1 1987
spec 3275 1 3276
mp 326 13918 1987
subst 3215 1 0 1987 3224
mp 3273 13919 13920
intro 13921
mp 192 13917 13922
intro 13923
gen 13924
mp 420 13916 13925
intro 13926
imp 407 89
all 13928
= 8436 17
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 691 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
* 193 5
spec 397 13940 1987
spec 13939 17 13941
imp 699 89
all 13943
imp 13944 89
spec 13943 1 1987
imp 8443 699
* 459 1
+ 13948 5
= 13949 590
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 6214 13954
imp 13955 89
imp 13956 6223
all 13957
= 400 597
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 268 13963
imp 13964 89
= 597 270
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 268 13970
imp 13971 89
imp 13965 13972
all 13973
all 13974
spec 411 112 1987
spec 13975 17 13976
spec 13958 5 13977
spec 13947 1 13978
mp 407 13979 1987
mp 277 13946 13980
intro 13981
mp 13945 1987 13982
intro 13983
gen 13984
mp 13929 13942 13985
intro 13986
dne 13987
gen 13988
gen 13989
gen 13990
mp 418 13927 13991
intro 13992
mp 406 1987 8582
intro 13994
dne 13995
mp 268 1987 13996
mp 404 1987 1987
intro 13998
intro 13999
mp 406 1987 14000
intro 14001
dne 14002
spec 542 1 1987
= 1 8595
subst 14005 400 127 1987 8603
subst 4905 400 270 8604 14006
mp 271 14004 14007
intro 14008
mp 544 1987 14009
intro 14010
gen 14011
mp 403 14003 14012
intro 14013
dne 14014
mp 274 13997 14015
intro 14016
intro 14017
gen 14018
gen 14019
gen 14020
gen 14021
mp 412 13993 14022
intro 14023
= 386 168
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 384 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 396 14034
all 14035
= 7 168
imp 14037 89
all 14038
imp 14039 89
+ 979 5
= 14041 0
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14040 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
ind 396
+ 58 0
= 14053 0
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 317 14058
imp 14059 89
spec 14049 0 1987
mp 317 1987 12349
* 193 0
+ 14063 0
= 14064 0
spec 14055 0 1987
* 6 0
+ 14067 0
= 14068 1
mul0 193
law 14070
add0 14063
law 14072
subst 14069 14063 0 14071 14073
mp 14065 14066 14074
intro 14075
mp 14057 14062 14076
intro 14077
mp 14060 14061 14078
intro 14079
mp 14051 14052 14080
+ 646 5
= 14082 380
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 11455 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
mp 390 1987 1987
intro 14093
intro 14094
mp 392 1987 14095
intro 14096
dne 14097
+ 5326 5
= 14099 636
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 11542 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
= 6 380
imp 14110 89
= 6437 636
imp 14112 89
all 14113
imp 14114 89
+ 646 168
= 14116 380
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 14115 14121
imp 14122 89
spec 14107 6 1987
imp 12377 89
= 6442 5
imp 14126 89
all 14127
imp 14128 89
imp 14125 14129
imp 5693 14130
spec 210 6 1987
spec 14131 380 14132
mp 7772 14133 1987
mp 14111 14134 1987
mp 14115 1987 14135
+ 385 6
= 14137 168
spec 14118 1 1987
+ 643 168
= 14140 1
s 386
s 8625
= 14143 193
refl 14142
law 14145
subst 14144 386 17 1987 14146
addS 385 5
law 14148
subst 14141 14142 168 14147 14149
mp 14138 14139 14150
intro 14151
mp 14120 14136 14152
intro 14153
mp 14123 14124 14154
intro 14155
mp 14109 1987 14156
intro 14157
+ 646 0
= 14159 380
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 5441 14164
imp 14165 89
spec 14107 0 1987
spec 317 112 1987
mp 5441 1987 14168
* 380 193
+ 14170 0
= 14171 168
spec 14161 193 1987
+ 9055 0
= 14174 1
+ 385 380
= 8900 1
+ 64 1
+ 64 168
= 14178 14179
= 1 636
= 1 168
refl 6
law 14183
subst 14182 6 380 1987 14184
refl 380
law 14186
subst 14181 380 6 14185 14187
+ 58 6
refl 14189
law 14190
subst 14180 6 380 14188 14191
subst 14177 14137 168 14150 14192
mulS 380 1
law 14194
add0 14170
law 14196
subst 14175 14170 14176 14195 14197
subst 14175 14176 168 14193 14198
mp 14172 14173 14199
intro 14200
mp 14163 14169 14201
intro 14202
mp 14166 14167 14203
intro 14204
mp 14109 1987 14205
intro 14206
mp 14111 14158 14207
intro 14208
dne 14209
mp 14109 1987 14210
intro 14211
gen 14212
mp 389 14098 14213
intro 14214
dne 14215
intro 14216
mp 392 1987 8790
intro 14218
dne 14219
mp 384 14217 14220
mp 14092 1987 14221
intro 14222
gen 14223
mp 395 1987 14224
intro 14225
dne 14226
intro 14227
gen 14228
mp 14036 14081 14229
gen 14230
mp 398 14024 14231
intro 14232
= 8 380
imp 14234 89
all 14235
imp 14236 89
imp 14237 365
imp 326 14238
all 14239
imp 14240 369
imp 14241 89
imp 14242 89
imp 326 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 377 14248
all 14249
imp 216 89
all 14251
imp 14252 89
imp 14253 365
imp 326 14254
all 14255
imp 14256 200
imp 14257 89
imp 14258 89
imp 326 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
ind 377
= 59 168
imp 14266 89
all 14267
imp 14268 89
imp 14253 14269
imp 326 14270
all 14271
imp 102 89
imp 14272 14273
imp 14274 89
imp 14275 89
imp 317 14276
imp 14277 89
spec 14262 193 1987
= 313 0
imp 14280 89
all 14281
imp 14282 89
spec 181 0 1987
imp 108 326
imp 322 14285
all 14286
spec 125 51 1987
spec 14287 1 14288
spec 14286 0 14289
mp 326 14290 1987
mp 14253 14291 1987
mp 14283 14284 14292
intro 14293
dne 14294
intro 14295
intro 14296
gen 14297
mp 14272 1987 14298
mp 102 14299 8418
intro 14300
mp 14275 14062 14301
intro 14302
mp 14278 14279 14303
intro 14304
mp 14264 14265 14305
= 8 636
imp 14307 89
all 14308
imp 14309 89
imp 14310 365
imp 326 14311
all 14312
imp 710 89
imp 14313 14314
imp 14315 89
imp 14316 89
imp 326 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
* 5 168
= 313 14323
imp 14324 89
all 14325
imp 14326 89
* 17 380
= 59 14328
imp 14329 89
all 14330
imp 14331 89
imp 14237 14332
imp 326 14333
all 14334
= 113 14323
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14335 14340
imp 14341 89
imp 14342 89
imp 14327 14343
imp 14344 89
spec 14320 13602 1987
= 313 168
imp 14347 89
all 14348
imp 14349 89
spec 333 1 1987
spec 332 6 14351
mp 326 14352 1987
spec 317 5 1987
mp 14350 14353 14354
mp 14327 1987 14355
imp 14182 89
= 70 112
imp 14358 89
all 14359
imp 14360 89
= 70 148
imp 14362 89
all 14363
imp 14364 89
imp 14361 14365
spec 346 1 1987
spec 345 5 14367
spec 14366 168 14368
imp 445 494
imp 326 14370
spec 14371 1 1987
mp 326 14372 1987
spec 348 17 11662
spec 209 168 11660
mp 14237 14375 1987
mp 14357 14376 1987
mp 384 14374 14377
mp 361 14373 14378
mp 365 14369 14379
mp 14332 1987 14380
intro 14381
= 64 14323
spec 14330 5 1987
= 11783 14328
subst 3215 1 168 1987 3224
* 1 380
= 385 14387
spec 66 168 1987
spec 14388 5 14389
subst 14385 168 1 14386 14390
mp 14383 14384 14391
intro 14392
mp 14332 1987 14393
intro 14394
mp 14357 14382 14395
intro 14396
dne 14397
intro 14398
intro 14399
gen 14400
mp 14335 1987 14401
= 8 14323
imp 14403 89
all 14404
imp 14405 89
spec 7567 1 7568
spec 9286 13602 14407
mp 121 14408 1987
spec 356 1 1987
spec 355 6 14410
mp 14350 14411 14354
mp 14406 14409 14412
mp 14339 14402 14413
intro 14414
mp 14342 14356 14415
intro 14416
mp 14345 14346 14417
intro 14418
intro 14419
mp 121 1987 1987
intro 14421
intro 14422
mp 370 1987 14423
intro 14424
dne 14425
mp 121 14420 14426
intro 14427
mp 368 1987 1987
intro 14429
intro 14430
mp 370 1987 14431
intro 14432
dne 14433
mp 368 14428 14434
intro 14435
mp 371 1987 1987
intro 14437
intro 14438
mp 373 1987 14439
intro 14440
dne 14441
mp 371 14436 14442
intro 14443
mp 373 1987 7737
intro 14445
dne 14446
mp 326 14444 14447
intro 14448
mp 374 14449 1987
mp 14322 1987 14450
intro 14451
gen 14452
mp 376 1987 14453
intro 14454
dne 14455
intro 14456
gen 14457
mp 14250 14306 14458
gen 14459
mp 379 14233 14460
intro 14461
+ 9808 1
= 14463 69
imp 14464 89
all 14465
imp 14466 89
= 25 9808
imp 14468 89
all 14469
imp 14470 89
= 113 10646
imp 14472 89
all 14473
imp 14474 89
+ 10646 1
= 14476 5
imp 14477 89
all 14478
imp 14479 89
imp 14480 121
imp 14475 14481
spec 9287 2586 9288
spec 14482 59 14483
= 5 2586
imp 3214 121
spec 110 5 1987
spec 14486 2586 14487
= 1 9808
refl 2586
law 14490
subst 14489 2586 5 9831 14491
mp 14485 14488 14492
mp 14471 14484 14493
= 14476 148
imp 14495 89
all 14496
imp 14497 89
imp 326 14498
imp 1786 14499
= 147 10657
imp 14501 89
all 14502
imp 14503 89
imp 108 14504
imp 1841 14505
all 14506
= 2072 112
imp 14508 89
all 14509
imp 14510 89
+ 3367 1
= 14512 148
imp 14513 89
all 14514
imp 14515 89
imp 108 14516
imp 14511 14517
all 14518
all 14519
spec 157 5 1987
spec 14520 5 14521
spec 14507 51 14522
spec 14500 1 14523
mp 1706 14524 7766
mp 326 14525 1987
mp 14467 14494 14526
intro 14527
gen 14528
gen 14529
mp 357 14462 14530
intro 14531
+ 12380 1
= 14533 12378
imp 14534 89
all 14535
imp 14536 89
= 10525 18
imp 14538 89
all 14539
imp 14540 89
imp 14541 3008
all 14542
spec 166 5 1987
spec 14543 1 14544
spec 164 51 14545
= 169 12378
imp 14547 89
all 14548
imp 14549 89
= 14533 168
imp 14551 89
all 14552
imp 14553 89
+ 10808 1
= 14555 380
imp 14556 89
all 14557
imp 14558 89
= 14555 5
imp 14560 89
all 14561
imp 14562 89
imp 5693 14563
imp 14559 14564
+ 9981 1
= 14566 17
imp 14567 89
all 14568
imp 14569 89
= 14566 5
imp 14571 89
all 14572
imp 14573 89
imp 108 14574
imp 14570 14575
all 14576
spec 125 12378 1987
spec 14577 6 14578
spec 14565 12406 14579
= 12378 6
imp 12382 14563
spec 110 12378 1987
spec 14582 6 14583
subst 14182 6 1997 12395 14184
subst 12382 1997 6 14585 12379
mp 14581 14584 14586
mp 14554 14580 14587
= 7 12378
imp 14589 89
all 14590
imp 14591 89
= 740 168
imp 14593 89
all 14594
imp 14595 89
imp 186 5693
imp 14596 14597
spec 5706 193 5707
spec 14598 12406 14599
mp 173 14600 1987
= 193 12406
imp 12405 186
spec 110 193 1987
spec 14603 12406 14604
subst 12409 12406 313 12408 12420
subst 12405 313 12406 14606 12422
mp 14602 14605 14607
mp 14592 14601 14608
mp 14550 14588 14609
mp 14537 14546 14610
intro 14611
gen 14612
gen 14613
mp 350 14532 14614
intro 14615
= 10308 430
imp 14617 89
all 14618
imp 14619 89
* 112 64
= 14621 69
spec 14618 64 1987
* 127 3362
= 14624 1
* 335 5
* 10657 17
= 14627 11783
refl 14626
law 14629
subst 14628 335 17 1987 14630
= 1 14627
spec 11163 1 11164
spec 10692 5 14633
subst 14632 14626 14621 14634 14630
subst 14625 14626 69 14631 14635
mp 14622 14623 14636
intro 14637
mp 14620 1987 14638
intro 14639
gen 14640
mp 338 1987 14641
intro 14642
dne 14643
intro 14644
gen 14645
gen 14646
gen 14647
mp 347 14616 14648
intro 14649
+ 11945 1
= 14651 69
imp 14652 89
all 14653
imp 14654 89
= 313 11945
imp 14656 89
all 14657
imp 14658 89
= 14651 5
imp 14660 89
all 14661
imp 14662 89
imp 14663 326
imp 14659 14664
spec 14287 11945 14288
spec 14665 59 14666
= 51 11945
= 51 1
imp 14669 326
spec 110 51 1987
spec 14670 11945 14671
= 1 11945
refl 11945
law 14674
subst 14673 11945 51 11960 14675
mp 14668 14672 14676
mp 14659 14667 14677
= 14651 148
imp 14679 89
all 14680
imp 14681 89
imp 326 14682
imp 571 14683
= 9344 10657
imp 14685 89
all 14686
imp 14687 89
imp 108 14688
imp 441 14689
all 14690
spec 9359 5 9360
spec 14691 51 14692
spec 14684 1 14693
mp 322 14694 1987
mp 326 14695 1987
mp 14655 14678 14696
intro 14697
intro 14698
gen 14699
gen 14700
mp 334 14650 14701
intro 14702
imp 97 317
spec 175 0 1987
spec 14704 1 14705
mp 97 14706 11437
gen 14707
mp 318 14703 14708
intro 14709
= 51 251
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 249 14715
imp 14716 89
= 51 270
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 268 14722
imp 14723 89
= 51 289
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 287 14729
imp 14730 89
imp 14724 14731
imp 262 14732
all 14733
all 14734
imp 14717 89
imp 14735 14736
imp 14737 89
imp 14738 89
imp 14717 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
spec 310 51 1987
s 11945
= 243 14746
imp 14747 89
all 14748
imp 14749 89
* 1 14746
+ 14751 51
= 51 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14750 14757
imp 14758 89
* 168 51
s 14760
= 7 14761
imp 14762 89
all 14763
imp 14764 89
* 1 14761
+ 14766 5
= 51 14767
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 14765 14772
imp 14773 89
* 281 51
s 14775
= 280 14776
imp 14777 89
all 14778
imp 14779 89
* 1 14776
+ 14781 278
= 51 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14780 14787
imp 14788 89
imp 14774 14789
imp 262 14790
all 14791
all 14792
imp 14759 89
imp 14793 14794
imp 14795 89
imp 14796 89
imp 14759 14797
imp 14798 89
spec 14742 51 1987
+ 242 0
= 14801 14746
spec 14748 0 1987
= 14801 1
+ 51 51
= 1 14746
= 14746 1
= 1 14805
= 14805 1
+ 51 0
s 14810
= 14811 193
add0 51
law 14813
refl 14811
law 14815
subst 14812 14810 51 14814 14816
addS 51 0
law 14818
subst 14809 14811 242 14817 14819
refl 14805
law 14821
subst 14808 14805 242 14820 14822
= 14746 193
refl 14746
law 14825
subst 14824 11945 51 11960 14826
subst 14807 242 14805 14823 14827
subst 14806 14746 14805 14828 14826
+ 14805 0
add0 14805
law 14831
= 14801 2965
refl 14801
law 14834
subst 14833 242 14805 14823 14835
subst 14804 14830 14805 14832 14836
subst 14804 14805 14746 14829 14837
mp 14802 14803 14838
intro 14839
mp 14750 1987 14840
* 0 14746
+ 14842 51
= 51 14843
spec 14754 0 1987
= 1 14843
= 14843 1
+ 0 51
spec 3 51 1987
= 14843 12406
= 14842 1
* 0 14805
spec 49 14805 1987
= 14842 48
refl 14842
law 14855
subst 14854 14746 14805 14828 14856
subst 14851 14852 0 14853 14857
refl 14843
law 14859
subst 14850 14842 0 14858 14860
subst 14847 14848 51 14849 14861
subst 14846 14843 51 14862 14860
mp 14844 14845 14863
intro 14864
mp 14756 14841 14865
intro 14866
mp 14759 1987 14867
mp 14793 1987 7824
mp 14759 14869 14867
intro 14870
mp 14796 14868 14871
intro 14872
mp 14799 14800 14873
intro 14874
mp 14744 14745 14875
intro 14876
mp 312 14710 14877
intro 14878
mp 186 1987 9136
intro 14880
dne 14881
intro 14882
gen 14883
gen 14884
mp 241 14879 14885
intro 14886
imp 3215 89
spec 209 5 11660
mp 204 14889 2944
spec 14486 1 14487
subst 3215 1 5 1987 3224
mp 104 14891 14892
mp 108 1987 14893
intro 14894
mp 14888 14890 14895
intro 14896
gen 14897
gen 14898
mp 237 14887 14899
intro 14900
imp 117 89
= 221 220
* 112 193
= 220 14904
= 17 112
imp 14905 14906
imp 1311 14907
= 14904 221
imp 14909 3182
imp 3008 14910
all 14911
spec 226 5 1987
spec 14912 17 14913
spec 14908 1 14914
imp 14314 445
spec 206 17 1987
spec 14916 5 14917
mp 14902 14918 1987
mp 457 14915 14919
* 112 6
= 1 14921
refl 220
law 14923
subst 14922 220 221 1987 14924
mp 14903 14920 14925
subst 5430 5 17 14926 5432
mp 37 1987 14927
intro 14928
= 14904 220
imp 14930 3260
imp 132 14931
* 127 193
= 14933 221
= 127 5
imp 14934 14935
imp 2881 14936
all 14937
spec 226 17 1987
spec 14938 5 14939
spec 14932 1 14940
mp 117 14941 1987
mp 222 14942 1987
mp 37 1987 14943
intro 14944
mp 14902 14929 14945
intro 14946
dne 14947
intro 14948
gen 14949
gen 14950
gen 14951
mp 230 14901 14952
intro 14953
= 13602 0
= 127 128
= 1 2315
refl 2234
law 14958
subst 14957 2234 112 10815 14959
subst 14956 0 1 13920 14960
subst 3353 113 17 1987 14961
intro 14962
= 14178 0
= 10476 0
imp 14965 191
spec 218 64 1987
spec 14966 1 14967
+ 3362 5
= 14969 1
= 1 14323
mulS 1 5
law 14972
refl 13602
law 14974
subst 14971 13602 14178 14973 14975
subst 14970 13602 0 1987 14976
mp 14964 14968 14977
mp 191 14963 14978
intro 14979
+ 14921 13602
+ 14921 0
= 14981 14982
+ 1 14323
= 14984 2965
= 14323 0
imp 14985 14986
+ 1 14328
= 14988 13
= 14328 5
imp 14989 14990
all 14991
spec 46 13602 1987
spec 14992 0 14993
spec 14987 14921 14994
* 127 168
+ 14996 14323
= 14997 1
* 113 6
* 7395 168
= 15000 1
* 17 6
* 112 168
= 15003 1
+ 14996 0
= 1 15005
add0 14921
law 15007
refl 14982
law 15009
subst 15006 14982 14921 15008 15010
= 1 14996
refl 14921
law 15013
subst 15012 14921 15002 1987 15014
subst 15004 14921 14982 15011 15015
* 1 168
= 15000 15017
refl 14999
law 15019
subst 15018 113 17 1987 15020
subst 15001 15002 14982 15016 15021
+ 10435 112
+ 64 15023
+ 1 15024
= 1 15000
* 3180 1997
+ 5 127
* 15028 1992
= 15029 1
+ 1 64
+ 15031 15023
+ 12635 1
+ 5 10476
= 15033 15034
spec 22 64 9755
spec 15035 15023 15036
* 1 1997
* 112 1997
+ 15038 15039
* 5 1992
* 127 1992
+ 15041 15042
= 15043 1
+ 15031 15039
+ 12635 15042
= 15046 15033
= 15042 1
+ 112 10435
spec 10205 10435 10206
+ 10646 148
* 127 51
+ 15052 146
= 15053 1
+ 112 148
+ 127 146
= 15056 128
refl 15055
law 15058
subst 15057 148 10435 11188 15059
= 15053 12945
spec 53 112 1987
refl 15051
law 15063
subst 15061 10646 112 15062 15064
subst 15054 15055 15049 15060 15065
* 127 313
+ 15052 10308
= 15067 15068
spec 12713 51 12714
spec 15069 5 15070
subst 15048 15051 15049 15066 15071
subst 15048 15049 15023 15050 15072
refl 15045
law 15074
subst 15047 15039 15023 15073 15075
+ 1 15042
= 15043 15077
= 15041 1
+ 52 64
+ 2586 3362
+ 1 3362
= 15081 15082
refl 15080
law 15084
subst 15083 52 1 2589 15085
spec 9873 5 9874
subst 15079 15080 15031 15086 15087
refl 15040
law 15089
subst 15078 15038 15031 15088 15090
subst 15044 15045 15032 15076 15091
* 15028 1
+ 59 10308
= 15093 15094
spec 79 112 9884
spec 15095 1997 15096
subst 15030 15040 15032 15092 15097
subst 15030 15032 15025 15037 15098
* 3180 6
* 15028 168
= 15101 15093
refl 15100
law 15103
subst 15102 6 1997 12395 15104
spec 10205 1 10206
subst 15018 113 3180 15106 15020
subst 15001 15100 15027 15105 15107
subst 15001 15027 15025 15099 15108
subst 15026 14999 15025 15109 15020
+ 15023 15031
+ 10458 127
+ 15112 12635
= 15113 1
+ 64 112
+ 1 15115
+ 10435 15116
+ 3362 127
+ 5 15118
+ 10458 15119
= 15120 1
+ 10435 15115
+ 1 15122
+ 10458 15118
+ 5 15124
= 15125 8
+ 10458 10476
+ 3362 11815
= 15127 15128
spec 12837 64 12838
spec 15129 112 15130
refl 15123
law 15132
subst 15126 15122 15024 15131 15133
spec 12837 1 12838
spec 11817 15115 15135
subst 15121 15123 15025 15134 15136
+ 112 15031
+ 10435 15138
+ 127 12635
+ 10458 15140
= 15141 11815
= 15140 1
+ 112 64
+ 1 15144
+ 127 3362
+ 5 15146
= 15147 8
spec 10205 64 10206
refl 15145
law 15150
subst 15148 15144 15115 15149 15151
spec 10227 64 10228
subst 15143 15145 15116 15152 15153
refl 15139
law 15155
subst 15142 15138 15116 15154 15156
+ 15112 1
+ 10458 128
= 15158 15159
+ 10573 5
+ 15161 1
= 15162 12833
all 15163
spec 23 10435 1987
spec 15164 112 15165
spec 15160 15031 15166
subst 15114 15139 15117 15157 15167
subst 15114 15117 15025 15137 15168
+ 15023 13602
+ 15112 14323
= 15171 15158
= 14323 1
= 14323 59
subst 15174 6 1997 12395 14975
subst 15173 15038 15031 15088 15175
refl 15170
law 15177
subst 15172 13602 15031 15176 15178
= 14997 14984
= 14996 1
= 14996 10308
subst 15182 6 1997 12395 15014
subst 15181 15039 15023 15073 15183
refl 14981
law 15185
subst 15180 14921 15023 15184 15186
subst 14998 15170 15111 15179 15187
subst 14998 15111 15025 15169 15188
subst 14998 15025 14999 15110 15189
subst 14998 14999 14982 15022 15190
mp 14983 14995 15191
mp 14955 14980 15192
mp 3260 1987 15193
intro 15194
gen 15195
mp 116 1987 15196
intro 15197
dne 15198
intro 15199
intro 15200
gen 15201
gen 15202
gen 15203
mp 227 14954 15204
intro 15205
+ 5 193
= 15207 0
= 193 0
imp 15208 15209
imp 217 15210
all 15211
= 2965 0
imp 15213 2968
ind 217
mp 15214 15215 2986
= 9 0
nz 8
law 15218
s 18
= 15220 1
+ 17 6
= 1 15222
addS 5 1
law 15224
refl 15207
law 15226
subst 15223 15207 9 15225 15227
subst 15221 15207 0 1987 15228
mp 15217 15219 15229
intro 15230
dne 15231
intro 15232
intro 15233
gen 15234
mp 15212 15216 15235
gen 15236
mp 219 15206 15237
intro 15238
spec 5706 1 5707
spec 11431 5 15240
spec 6723 1 6724
mp 108 15242 1987
mp 187 15243 1987
mp 186 15241 15244
mp 204 15245 1987
mp 1701 7806 15246
intro 15247
dne 15248
intro 15249
intro 15250
gen 15251
gen 15252
mp 215 15239 15253
intro 15254
mp 192 13917 1987
spec 1303 1 1987
+ 636 5
= 15258 1
= 1 133
refl 135
law 15261
subst 15260 135 17 1987 15262
subst 5340 17 135 15263 5348
= 15258 128
+ 51 3180
+ 112 193
+ 127 6
= 1 15268
= 15268 1
+ 112 313
+ 127 1997
= 15272 1
+ 51 113
+ 51 7395
= 15275 313
refl 15274
law 15277
subst 15276 113 3180 15106 15278
+ 127 313
+ 51 128
= 15280 15281
spec 10217 51 10218
spec 15282 1 15283
subst 15273 15274 15266 15279 15284
= 15268 128
refl 15267
law 15287
subst 15286 193 313 12422 15288
subst 15270 15271 15266 15285 15289
subst 15269 15267 15266 15290 15288
+ 2030 5
= 15292 1
= 2036 15281
spec 11830 112 11831
spec 15294 1 15295
subst 15293 15274 15266 15279 15296
= 15258 13
refl 740
law 15299
subst 15298 380 2009 10825 15300
subst 15259 2015 15266 15297 15301
subst 15259 15266 15267 15291 15302
subst 15265 193 5 13156 15303
subst 15259 135 17 15264 15304
mp 1264 15257 15305
intro 15306
mp 1305 1987 15307
intro 15308
gen 15309
mp 196 15256 15310
intro 15311
dne 15312
mp 1267 1987 15313
intro 15314
= 112 113
= 1 2234
refl 2201
law 15318
subst 15317 2201 17 12783 15319
subst 15316 0 1 13920 15320
subst 5990 25 5 1987 15321
mp 37 1987 15322
intro 15323
dne 15324
mp 1267 1987 15325
intro 15326
mp 192 15315 15327
intro 15328
dne 15329
mp 1267 1987 15330
intro 15331
gen 15332
mp 107 1987 15333
intro 15334
dne 15335
intro 15336
intro 15337
gen 15338
gen 15339
mp 211 15255 15340
intro 15341
= 8 168
imp 15343 89
all 15344
imp 15345 89
imp 238 15346
all 15347
imp 206 15348
all 15349
imp 97 89
imp 15351 14253
all 15352
ind 206
mp 97 1987 11437
intro 15355
dne 15356
intro 15357
gen 15358
mp 15353 15354 15359
= 25 380
imp 15361 89
all 15362
imp 15363 89
spec 175 1 1987
spec 174 17 15365
spec 14916 1 1987
= 637 6
imp 15368 89
all 15369
imp 15370 89
imp 710 15371
spec 175 17 1987
spec 15372 1 15373
mp 121 15374 1987
subst 5703 193 5 13156 15375
mp 1267 1987 15376
intro 15377
mp 369 15367 15378
mp 361 15366 15379
subst 14310 193 5 13156 15380
mp 15364 1987 15381
intro 15382
gen 15383
mp 196 15256 15384
intro 15385
dne 15386
mp 15346 1987 15387
intro 15388
spec 97 6 1987
subst 14237 0 1 13920 15390
mp 15346 1987 15391
intro 15392
mp 192 15389 15393
intro 15394
dne 15395
intro 15396
gen 15397
intro 15398
gen 15399
mp 15350 15360 15400
mp 207 15342 15401
intro 15402
imp 15209 89
= 6 193
imp 15405 89
all 15406
imp 15407 89
imp 15404 15408
imp 198 15409
all 15410
imp 2968 89
= 0 193
imp 15413 89
all 15414
imp 15415 89
imp 15412 15416
ind 198
mp 2968 1987 2985
intro 15419
dne 15420
intro 15421
mp 15417 15418 15422
= 193 193
spec 15406 1 1987
refl 193
law 15426
mp 15424 15425 15427
intro 15428
intro 15429
intro 15430
gen 15431
mp 15411 15423 15432
mp 199 15403 15433
intro 15434
mp 186 15241 1987
spec 110 1 1987
spec 109 5 15437
subst 5430 5 1 1987 5432
mp 3215 15438 15439
mp 204 15436 15440
mp 1701 7806 15441
intro 15442
intro 15443
gen 15444
gen 15445
mp 190 15435 15446
intro 15447
nz 1
law 15449
= 15207 2199
+ 1 6
= 15452 2965
= 6 0
imp 15453 15454
+ 1 168
= 15456 13
= 168 5
imp 15457 15458
all 15459
spec 46 193 1987
spec 15460 0 15461
spec 15455 5 15462
= 15222 1
= 1 2201
refl 2199
law 15466
subst 15465 2199 5 2581 15467
subst 12363 5 2199 15468 1987
+ 17 1997
= 15470 1
+ 17 313
= 15472 12371
spec 10058 51 10059
spec 15473 1 15474
subst 15471 11289 12360 12370 15475
= 15222 25
subst 15477 193 313 12422 15227
subst 15464 11288 12360 15476 15478
subst 15464 12360 7 12400 15479
subst 15464 7 2199 15469 15480
mp 15451 15463 15481
mp 15209 15450 15482
mp 89 1987 15483
intro 15484
gen 15485
mp 179 1987 15486
intro 15487
dne 15488
intro 15489
gen 15490
mp 182 15448 15491
intro 15492
spec 14594 1 1987
+ 380 5
= 15495 193
subst 3189 25 5 1987 3201
subst 5430 5 25 15497 5432
= 15495 1
+ 51 42
s 25
s 135
= 1 15502
= 15502 1
+ 42 51
+ 5 112
+ 15506 51
= 15507 1
+ 1 1992
spec 11290 17 11292
+ 1 12380
+ 5 10808
= 15512 8
refl 15511
law 15514
subst 15513 12380 1992 12778 15515
+ 15506 1
= 15517 10056
spec 22 17 9755
spec 15518 51 15519
subst 15508 15511 15509 15516 15520
subst 15508 15509 15500 15510 15521
s 42
= 1 15507
+ 42 0
s 15525
+ 15506 0
s 15527
= 15528 193
add0 42
law 15530
refl 15526
law 15532
subst 15529 15525 42 15531 15533
addS 42 0
law 15535
subst 15508 15526 15523 15534 15536
refl 15505
law 15538
subst 15524 15505 15523 15537 15539
= 15502 193
spec 7574 1 7575
refl 15501
law 15543
subst 15541 25 42 15542 15544
subst 15504 15523 15505 15540 15545
subst 15504 15505 15500 15522 15546
subst 15503 15501 15500 15547 15544
+ 2009 5
= 15549 1
+ 51 135
= 15551 313
refl 12371
law 15553
subst 15552 25 42 15542 15554
= 2015 15274
spec 11830 17 11831
spec 15556 1 15557
subst 15550 12371 15500 15555 15558
= 15495 13
refl 169
law 15561
subst 15560 168 1992 12793 15562
subst 15499 2000 15500 15559 15563
subst 15499 15500 15501 15548 15564
subst 15496 25 5 15498 15565
mp 170 15494 15566
intro 15567
mp 14596 1987 15568
intro 15569
gen 15570
mp 107 1987 15571
intro 15572
dne 15573
intro 15574
gen 15575
gen 15576
mp 176 15493 15577
intro 15578
spec 130 1 1987
+ 113 5
= 15581 18
= 10525 113
= 7395 112
imp 15583 15584
= 7277 8
= 7276 5
imp 15586 15587
all 15588
spec 40 113 1987
spec 15589 17 15590
spec 15585 5 15591
+ 7395 17
= 15593 1
+ 1 15506
+ 133 5
= 1 15596
= 15596 1
+ 17 127
+ 15599 5
= 15600 1
+ 5 3180
spec 32 112 10074
+ 17 7395
= 15604 25
refl 10056
law 15606
subst 15605 113 3180 15106 15607
+ 15599 1
+ 17 128
= 15609 15610
spec 9713 112 9714
spec 15611 1 15612
subst 15601 10056 15602 15608 15613
subst 15601 15602 15595 15603 15614
= 15596 13
spec 10205 5 10206
refl 159
law 15618
subst 15616 135 15506 15617 15619
subst 15598 15517 15595 15615 15620
subst 15597 159 15595 15621 15619
+ 3180 5
+ 15028 17
= 15624 1
+ 1 135
+ 5 133
= 15627 8
refl 15626
law 15629
subst 15628 135 15506 15617 15630
+ 15028 1
= 15632 10226
spec 22 112 9755
spec 15633 5 15634
subst 15625 15626 15595 15631 15635
= 15593 42
refl 15581
law 15638
subst 15637 113 3180 15106 15639
subst 15594 15623 15595 15636 15640
subst 15594 15595 159 15622 15641
subst 15594 159 18 1987 15642
mp 15582 15592 15643
mp 114 15580 15644
intro 15645
mp 132 1987 15646
intro 15647
gen 15648
mp 162 1987 15649
intro 15650
dne 15651
intro 15652
gen 15653
gen 15654
gen 15655
mp 167 15579 15656
intro 15657
* 446 112
+ 15659 1
= 15660 146
imp 15661 89
all 15662
imp 15663 89
* 590 127
+ 15665 1
= 15666 15659
imp 15667 89
all 15668
imp 15669 89
+ 10435 10308
+ 15659 15671
= 15672 146
spec 15668 15671 1987
+ 10458 64
+ 15665 15675
= 15676 3396
= 1 9604
refl 553
law 15679
subst 15678 553 127 1987 15680
subst 4832 127 553 15681 4996
* 9604 5
+ 10458 15683
+ 15665 15684
* 9604 1
= 15685 15686
= 1 7395
refl 113
law 15689
subst 15688 113 17 1987 15690
subst 5340 17 113 15691 5348
= 15685 1
+ 10435 10573
+ 4764 15694
+ 64 15695
* 553 113
* 9604 7395
= 1 15698
= 15698 1
+ 5 446
* 15701 3180
+ 17 590
* 15703 15028
= 15704 1
+ 64 10435
+ 4764 10573
+ 15706 15707
+ 3362 10458
* 127 590
+ 4460 15710
+ 15709 15711
= 15712 1
+ 10435 15707
+ 64 15714
+ 10458 15711
+ 3362 15716
= 15717 10476
+ 10458 9683
+ 4460 11815
= 15719 15720
spec 12837 4764 12838
spec 15721 10573 15722
refl 15715
law 15724
subst 15718 15714 15695 15723 15725
+ 15709 1
= 15727 15128
spec 10593 10435 10594
spec 15728 15707 15729
subst 15713 15715 15696 15726 15730
* 5 3180
* 446 3180
+ 15732 15733
* 17 15028
* 590 15028
+ 15735 15736
= 15737 1
+ 15706 15733
+ 15709 15736
= 15740 15727
= 15736 1
+ 9967 15659
+ 4468 15665
= 15744 1
+ 4764 15659
+ 4460 15665
= 15747 9683
spec 3373 112 3374
refl 15746
law 15750
subst 15748 15659 10573 15749 15751
+ 1 15665
= 15744 15753
refl 15743
law 15755
subst 15754 9967 4764 10290 15756
subst 15745 15746 15707 15752 15757
* 590 8
+ 4468 3345
= 15759 15760
* 597 8
+ 3406 3344
= 15762 15763
all 15764
spec 74 446 1987
spec 15765 1 15766
spec 15761 112 15767
subst 15742 15743 15707 15758 15768
refl 15739
law 15770
subst 15741 15733 15707 15769 15771
+ 1 15736
= 15737 15773
= 15735 1
+ 59 10435
+ 69 10458
= 15777 12657
refl 15776
law 15779
subst 15778 59 64 11875 15780
spec 9822 1 9823
spec 72 112 15782
subst 15775 15776 15706 15781 15783
refl 15734
law 15785
subst 15774 15732 15706 15784 15786
subst 15738 15739 15708 15772 15787
* 15703 1
+ 70 3345
= 15789 15790
* 135 1
+ 335 59
= 15792 15793
all 15794
spec 80 5 1987
spec 15795 446 15796
spec 15791 3180 15797
subst 15705 15734 15708 15788 15798
subst 15705 15708 15696 15731 15799
* 15701 113
* 15703 7395
= 15802 15789
refl 15801
law 15804
subst 15803 113 3180 15106 15805
* 1 7395
= 15698 15807
spec 9914 5 9915
refl 15697
law 15810
subst 15808 553 15701 15809 15811
subst 15700 15801 15702 15806 15812
subst 15700 15702 15696 15800 15813
subst 15699 15697 15696 15814 15811
+ 4764 10435
+ 64 15816
+ 10573 15817
+ 4460 10458
+ 3362 15819
+ 15710 15820
= 15821 1
+ 10573 15816
+ 64 15823
+ 15710 15819
+ 3362 15825
= 15826 10476
= 15825 1
+ 10573 10435
+ 4764 15829
+ 15710 10458
+ 4460 15831
= 15832 9683
+ 15710 1
+ 1 15710
= 15834 15835
spec 15 10573 1987
spec 15836 10435 15837
refl 15830
law 15839
subst 15833 15829 15694 15838 15840
+ 15710 9683
+ 4460 15834
= 15842 15843
* 446 597
+ 15845 8
+ 15845 1
+ 5 15847
= 15846 15848
all 15849
spec 34 10573 1987
spec 15850 4764 15851
spec 15844 10435 15852
subst 15828 15830 15695 15841 15853
refl 15824
law 15855
subst 15827 15823 15695 15854 15856
+ 15710 10476
+ 3362 15834
= 15858 15859
spec 15850 64 15851
spec 15860 15816 15861
subst 15822 15824 15696 15857 15862
* 553 1
+ 10435 15864
+ 10573 15865
+ 15710 15684
= 15867 15834
= 15684 1
+ 64 4764
+ 10435 15870
+ 3362 4460
+ 10458 15872
= 15873 1
+ 10435 4764
+ 64 15875
+ 10458 4460
+ 3362 15877
= 15878 10476
spec 12658 4764 12659
refl 15876
law 15881
subst 15879 15875 15816 15880 15882
spec 15129 4764 15130
subst 15874 15876 15817 15883 15884
= 15684 11815
= 15683 1
* 15701 1
* 15703 5
= 15889 1
+ 59 9967
+ 69 4468
= 15892 1
+ 64 9967
+ 3362 4468
= 15895 10476
refl 15894
law 15897
subst 15896 9967 4764 10290 15898
= 15892 10294
refl 15891
law 15901
subst 15900 59 64 11875 15902
subst 15893 15894 15870 15899 15903
spec 15791 1 15797
subst 15890 15891 15870 15904 15905
= 15683 64
refl 15864
law 15908
subst 15907 553 15701 15809 15909
subst 15887 15888 15870 15906 15910
refl 15865
law 15912
subst 15886 15864 15870 15911 15913
subst 15869 15871 15817 15885 15914
refl 15866
law 15916
subst 15868 15865 15817 15915 15917
+ 1 15684
= 15685 15919
+ 15659 15865
refl 15921
law 15922
subst 15920 15659 10573 15749 15923
subst 15693 15866 15818 15918 15924
subst 15693 15818 15696 15863 15925
subst 15693 15696 15697 15815 15926
subst 15687 113 17 15692 15927
subst 15677 553 127 15682 15928
mp 15673 15674 15929
intro 15930
mp 15670 1987 15931
intro 15932
gen 15933
mp 116 1987 15934
intro 15935
dne 15936
mp 15664 1987 15937
intro 15938
gen 15939
mp 131 1987 15940
intro 15941
dne 15942
intro 15943
intro 15944
gen 15945
gen 15946
gen 15947
gen 15948
mp 158 15658 15949
intro 15950
+ 1177 1
= 15952 133
imp 15953 89
all 15954
imp 15955 89
+ 2765 1
= 15957 1177
imp 15958 89
all 15959
imp 15960 89
+ 1177 8
= 15962 133
spec 15959 8 1987
+ 2765 18
= 15965 3180
+ 9604 1
= 15965 15967
= 15965 1
+ 112 446
+ 5 15970
+ 1 15971
+ 553 113
+ 9604 7395
= 1 15974
= 15974 1
+ 15701 3180
+ 15703 15028
= 15978 1
+ 1 15970
+ 5 15980
spec 32 15970 10074
+ 446 3180
+ 5 15983
+ 590 15028
+ 17 15985
= 15986 25
= 15985 1
+ 1 1177
+ 5 2765
= 15990 8
spec 9914 112 9915
refl 15989
law 15993
subst 15991 1177 15970 15992 15994
+ 590 8
+ 5 1030
= 15996 15997
+ 597 8
+ 5 2430
= 15999 16000
all 16001
spec 34 446 1987
spec 16002 1 16003
spec 15998 112 16004
subst 15988 15989 15980 15995 16005
refl 15984
law 16007
subst 15987 15983 15980 16006 16008
+ 15703 1
+ 17 1030
= 16010 16011
spec 9713 446 9714
spec 16012 3180 16013
subst 15979 15984 15981 16009 16014
subst 15979 15981 15972 15982 16015
+ 15701 113
+ 15703 7395
= 16018 16010
refl 16017
law 16020
subst 16019 113 3180 15106 16021
+ 1 7395
= 15974 16023
refl 15973
law 16025
subst 16024 553 15701 15809 16026
subst 15976 16017 15977 16022 16027
subst 15976 15977 15972 16016 16028
subst 15975 15973 15972 16029 16026
+ 15970 13
+ 127 590
+ 16032 9764
= 16033 1
+ 1 15701
+ 112 16035
+ 5 15703
+ 127 16037
= 16038 1
+ 112 15701
+ 1 16040
+ 127 15703
+ 5 16042
= 16043 8
+ 127 25
= 16045 15610
spec 10217 5 10218
spec 16046 446 16047
refl 16041
law 16049
subst 16044 16040 15971 16048 16050
spec 10227 15701 10228
subst 16039 16041 15972 16051 16052
+ 446 13
+ 112 16054
+ 590 9764
+ 127 16056
= 16057 128
= 16056 1
+ 1 553
+ 5 9604
= 16061 8
refl 16060
law 16063
subst 16062 553 15701 15809 16064
spec 15998 5 16004
subst 16059 16060 16035 16065 16066
refl 16055
law 16068
subst 16058 16054 16035 16067 16069
+ 16032 1
+ 127 1030
= 16071 16072
+ 553 1
= 16074 10214
all 16075
spec 23 112 1987
spec 16076 446 16077
spec 16073 13 16078
subst 16034 16055 16036 16070 16079
subst 16034 16036 15972 16053 16080
+ 15970 8
+ 16032 18
= 16083 16071
refl 16082
law 16085
subst 16084 8 13 10016 16086
+ 1 18
= 15965 16088
refl 15962
law 16090
subst 16089 1177 15970 15992 16091
subst 15969 16082 16031 16087 16092
subst 15969 16031 15972 16081 16093
subst 15969 15972 15973 16030 16094
subst 15968 113 17 15692 16095
subst 15966 553 127 15682 16096
mp 15963 15964 16097
intro 16098
mp 15961 1987 16099
intro 16100
gen 16101
mp 116 1987 16102
intro 16103
dne 16104
mp 15956 1987 16105
intro 16106
gen 16107
mp 131 1987 16108
intro 16109
dne 16110
intro 16111
intro 16112
gen 16113
gen 16114
gen 16115
gen 16116
mp 145 15951 16117
intro 16118
= 10225 17
spec 14509 8 1987
+ 446 18
= 16122 1
= 16122 13
= 1 7276
subst 16125 7395 112 1987 7402
refl 112
law 16127
subst 11620 112 7395 16126 16128
+ 1 15028
+ 7276 5
= 1 16131
= 16131 1
+ 7571 5
= 16134 1
+ 5 4971
spec 32 127 10074
+ 17 553
= 16138 25
spec 9982 1 9983
refl 10226
law 16141
subst 16139 128 4971 16140 16142
+ 7571 1
+ 17 2072
= 16144 16145
spec 9713 127 9714
spec 16146 1 16147
subst 16135 10226 16136 16143 16148
subst 16135 16136 16130 16137 16149
= 16131 13
spec 9982 5 9983
refl 10525
law 16153
subst 16151 7395 15028 16152 16154
subst 16133 15632 16130 16150 16155
subst 16132 10525 16130 16156 16154
+ 127 13
+ 446 9764
= 16159 1
+ 5 7276
= 16161 8
refl 16023
law 16163
subst 16162 7395 15028 16152 16164
all 15998
spec 34 127 1987
spec 16166 1 16167
spec 10216 5 16168
subst 16160 16023 16130 16165 16169
= 16122 2072
refl 10225
law 16172
subst 16171 8 13 10016 16173
subst 16123 16158 16130 16170 16174
subst 16123 16130 10525 16157 16175
subst 16124 7395 112 16129 16176
subst 16123 113 17 15692 16177
mp 16120 16121 16178
intro 16179
mp 14511 1987 16180
intro 16181
gen 16182
mp 116 1987 16183
intro 16184
dne 16185
mp 3008 1987 16186
intro 16187
gen 16188
mp 116 1987 16189
intro 16190
dne 16191
intro 16192
intro 16193
gen 16194
gen 16195
gen 16196
mp 126 16119 16197
intro 16198
spec 106 0 1987
= 2201 1
subst 16201 5 1 1987 2581
mp 2974 16200 16202
intro 16203
intro 16204
gen 16205
gen 16206
mp 111 16199 16207
intro 16208
= 12406 193
spec 100 51 1987
= 1 6
subst 16212 193 313 12422 15427
subst 12410 313 193 16213 12408
mp 16210 16211 16214
intro 16215
gen 16216
mp 103 16209 16217
intro 16218
spec 95 1 1987
spec 3 1 1987
mp 3 16220 16221
intro 16222
gen 16223
mp 98 16219 16224
intro 16225
= 2965 1
spec 90 0 1987
mp 16227 16228 2980
intro 16229
gen 16230
mp 93 16226 16231
intro 16232
* 69 193
* 17 221
= 16234 16235
imp 84 16236
all 16237
* 59 0
* 1 0
* 5 16240
= 16239 16241
ind 84
* 69 0
= 16244 1
* 5 0
* 17 0
= 16247 70
= 1 16246
mul0 1
law 16250
refl 16240
law 16252
subst 16249 16240 0 16251 16253
refl 16246
law 16255
subst 16248 0 16240 16254 16256
= 1 16247
mul0 5
law 16259
subst 16258 16246 0 16260 16256
subst 3273 16246 16241 16257 16261
mul0 59
law 16263
subst 16245 0 16241 16262 16264
mp 16242 16243 16265
* 430 6
= 16267 1
+ 82 69
* 430 5
+ 16270 430
= 16271 1
+ 83 69
+ 13079 430
= 16274 1
+ 59 5
* 17 16276
+ 69 17
* 112 16278
= 16279 335
= 1 15002
mulS 5 1
law 16282
refl 221
law 16284
subst 16281 221 16276 16283 16285
refl 16277
law 16287
subst 16280 16276 221 16286 16288
= 1 16279
+ 69 1
* 112 16291
+ 13079 335
= 16292 16293
spec 10660 59 10661
spec 16294 5 16295
subst 16290 16277 16273 16296 16288
subst 16275 16277 16235 16289 16297
= 16271 12169
refl 16269
law 16300
subst 16299 82 83 1987 16301
subst 16272 16273 16235 16298 16302
mulS 69 1
law 16304
subst 16268 16269 16235 16303 16305
intro 16306
gen 16307
mp 16238 16266 16308
gen 16309
gen 16310
mp 87 16233 16311
intro 16312
* 1573 5
= 16314 1
* 1 18
* 5 1573
= 16317 1
+ 11783 64
+ 10435 3362
= 16320 1
+ 70 64
+ 148 3362
+ 148 1
= 16323 16324
spec 66 1 1987
spec 65 5 16326
refl 16322
law 16328
subst 16325 64 59 16327 16329
= 16320 15082
spec 65 17 16326
refl 16319
law 16333
subst 16331 11783 70 16332 16334
subst 16321 16322 77 16330 16335
* 5 113
+ 10435 59
= 16337 16338
spec 73 17 9859
spec 16339 5 16340
subst 16318 16319 77 16336 16341
* 1573 1
* 1 1573
= 16343 16344
spec 66 18 1987
spec 16345 1 16346
subst 16315 16316 77 16342 16347
gen 16348
gen 16349
gen 16350
mp 81 16313 16351
intro 16352
* 17 15207
+ 69 220
= 16354 16355
imp 72 16356
all 16357
* 5 2965
+ 59 16246
= 16359 16360
ind 72
* 17 2199
= 16363 1
= 69 1
+ 59 0
+ 69 0
= 16367 16291
refl 16366
law 16369
subst 16368 0 16246 16261 16370
= 1 16367
add0 59
law 16373
subst 16372 16366 59 16374 16370
subst 16365 16366 16360 16371 16375
= 16363 70
refl 16359
law 16378
subst 16377 2965 1 2980 16379
subst 16364 59 16360 16376 16380
mp 16361 16362 16381
* 112 15222
= 16383 1
* 17 9
* 112 15220
= 16386 1
+ 68 17
* 112 18
+ 16389 112
= 16390 1
+ 71 17
+ 430 148
+ 16393 112
= 16394 1
+ 70 17
+ 69 16396
+ 148 112
+ 430 16398
+ 430 1
= 16399 16400
mulS 17 1
law 16402
subst 14922 220 16396 16403 14924
refl 16397
law 16405
subst 16401 16396 220 16404 16406
+ 16393 1
+ 430 16324
= 16408 16409
+ 4644 5
+ 16411 1
+ 4644 8
= 16412 16413
all 16414
spec 23 69 1987
spec 16415 70 16416
spec 16410 17 16417
subst 16395 16397 16355 16407 16418
= 16390 3180
refl 16388
law 16421
subst 16420 68 71 1987 16422
subst 16391 16392 16355 16419 16423
mulS 17 8
law 16425
subst 16387 16388 16355 16424 16426
= 16383 335
refl 16354
law 16429
subst 16428 15207 9 15225 16430
subst 16384 16385 16355 16427 16431
intro 16432
gen 16433
mp 16358 16382 16434
gen 16435
gen 16436
mp 75 16353 16437
intro 16438
= 221 13940
imp 65 16440
all 16441
= 16240 48
ind 65
= 16246 1
* 0 5
= 1 16446
spec 49 1 1987
refl 48
law 16449
subst 16447 48 0 16448 16450
subst 16445 0 48 16451 16251
mp 16443 16444 16452
= 15002 1
= 16278 1
+ 64 5
= 1 6739
spec 62 1 1987
spec 61 5 16458
refl 13940
law 16460
subst 16457 13940 16456 16459 16461
= 16278 42
refl 16276
law 16464
subst 16463 59 64 1987 16465
subst 16455 16456 13940 16462 16466
subst 16454 16276 13940 16467 16283
intro 16468
gen 16469
mp 16442 16453 16470
gen 16471
mp 67 16439 16472
intro 16473
* 6 193
+ 221 193
= 16475 16476
imp 61 16477
all 16478
+ 16240 0
= 14063 16480
ind 61
= 14067 1
+ 16246 0
= 1 16484
add0 16240
law 16486
refl 16480
law 16488
subst 16485 16480 16240 16487 16489
subst 3273 16240 16480 16490 16254
subst 16483 0 16480 16491 14071
mp 16481 16482 16492
* 168 6
= 16494 1
+ 278 168
= 16496 1
+ 60 6
+ 69 5
+ 16499 168
= 16500 1
+ 60 5
s 16502
+ 16499 17
s 16504
= 16505 1
+ 16276 1
s 16507
+ 16278 5
s 16509
= 16510 1
+ 16276 193
+ 16278 6
= 16513 15452
refl 16512
law 16515
subst 16514 16276 221 16286 16516
= 1 16513
addS 16276 1
law 16519
subst 16518 16512 16508 16520 16516
subst 16511 16512 16476 16517 16521
= 16505 193
+ 16499 1
+ 16291 5
= 16524 16525
+ 523 1
+ 16400 5
= 16527 16528
all 16529
spec 29 59 1987
spec 16530 1 16531
spec 16526 5 16532
refl 16503
law 16534
subst 16523 16502 16507 16533 16535
subst 16506 16508 16476 16522 16536
addS 60 5
law 16538
subst 16501 16503 16476 16537 16539
= 16496 15456
subst 16541 58 60 1987 14191
subst 16497 16498 16476 16540 16542
mulS 6 1
law 16544
subst 16495 14189 16476 16543 16545
intro 16546
gen 16547
mp 16479 16493 16548
gen 16549
mp 63 16474 16550
intro 16551
* 51 193
= 16553 193
imp 56 16554
all 16555
* 51 0
= 16557 0
ind 56
mul0 51
law 16560
mp 16558 16559 16561
* 51 6
= 16563 1
+ 55 51
+ 244 51
= 16566 1
+ 55 0
s 16568
+ 244 0
s 16570
= 16571 1
s 55
= 245 193
refl 16573
law 16575
subst 16574 55 1 1987 16576
= 16571 193
add0 55
law 16579
refl 16569
law 16581
subst 16578 16568 55 16580 16582
subst 16572 16573 193 16577 16583
addS 55 0
law 16585
subst 16567 16569 193 16584 16586
mulS 51 1
law 16588
subst 16564 16565 193 16587 16589
intro 16590
gen 16591
mp 16556 16562 16592
mp 57 16552 16593
intro 16594
= 2586 1
+ 16240 1
+ 16246 5
= 16598 1
= 16598 13
refl 16597
law 16601
subst 16600 16240 0 16251 16602
subst 16599 2 1 16221 16603
mulS 1 0
law 16605
subst 16596 16597 1 16604 16606
gen 16607
mp 54 16595 16608
intro 16609
* 0 193
= 16611 0
imp 49 16612
all 16613
* 0 0
= 16615 0
ind 49
mul0 0
law 16618
mp 16616 16617 16619
* 0 6
= 16621 1
+ 48 0
+ 16446 0
= 16624 1
add0 48
law 16626
subst 16625 48 0 1987 16627
mulS 0 1
law 16629
subst 16622 16623 0 16628 16630
intro 16631
gen 16632
mp 16614 16620 16633
mp 50 16610 16634
intro 16635
= 113 25
imp 16637 3260
= 128 8
imp 16639 14935
all 16640
spec 40 17 1987
spec 16641 5 16642
spec 16638 1 16643
= 15506 1
spec 14 5 12407
subst 16645 13 8 16646 1987
subst 2911 42 8 16647 15542
mp 36 16644 16648
intro 16649
gen 16650
gen 16651
gen 16652
mp 47 16636 16653
intro 16654
+ 17 193
= 16656 15207
imp 16657 37
imp 38 16658
all 16659
= 2199 2965
imp 16661 104
ind 38
subst 16201 2965 1 2980 1987
subst 3214 2199 1 16664 15468
intro 16665
mp 16662 16663 16666
= 15501 9
inj 25 8
law 16669
+ 112 6
= 16671 1
subst 16672 15207 9 15225 1987
= 1 16671
addS 17 1
law 16675
refl 16656
law 16677
subst 16674 16656 15501 16676 16678
subst 15504 16656 9 16673 16679
mp 16668 16670 16680
mp 36 1987 16681
intro 16682
intro 16683
gen 16684
mp 16660 16667 16685
gen 16686
gen 16687
mp 41 16655 16688
intro 16689
+ 112 18
= 16691 1
+ 1573 5
= 16693 1
+ 9764 1
+ 17 112
+ 16696 1
= 16697 10503
spec 9713 17 9714
spec 16698 1 16699
= 16693 13
spec 7574 5 7575
refl 19
law 16703
subst 16701 18 9764 16702 16704
subst 16694 16695 31 16700 16705
= 1 16693
+ 1573 1
= 16708 10502
spec 10527 5 10528
spec 16709 1 16710
subst 16707 19 20 16711 16704
subst 16692 19 31 16706 16712
gen 16713
gen 16714
gen 16715
mp 35 16690 16716
intro 16717
+ 17 13
+ 135 17
= 1 16720
spec 10527 1 10528
spec 9712 5 16722
refl 26
law 16724
subst 16721 26 16719 16723 16725
= 16691 113
refl 20
law 16728
subst 16727 8 13 10016 16729
subst 16692 16719 26 16726 16730
subst 16694 20 26 16731 16711
gen 16732
gen 16733
gen 16734
mp 30 16718 16735
intro 16736
+ 18 193
+ 17 15207
= 16738 16739
imp 21 16740
all 16741
+ 8 0
+ 5 2965
= 16743 16744
ind 21
+ 18 0
= 16747 1
= 1 2199
refl 2965
law 16750
subst 16749 2965 1 2980 16751
refl 8
law 16753
subst 3179 1 2965 16752 16754
add0 8
law 16756
subst 16748 8 16744 16755 16757
mp 16745 16746 16758
+ 1573 6
= 16760 1
s 19
s 16693
= 16763 1
s 20
s 16691
= 16766 1
+ 17 9
+ 112 15220
= 16769 113
refl 16768
law 16771
subst 16770 9 15207 15228 16772
= 1 16769
addS 17 8
law 16775
subst 16774 16768 16765 16776 16772
subst 16767 16768 16739 16773 16777
= 16763 193
refl 16762
law 16780
subst 16779 19 20 1987 16781
subst 16764 16765 16739 16778 16782
addS 18 1
law 16784
subst 16761 16762 16739 16783 16785
intro 16786
gen 16787
mp 16742 16759 16788
gen 16789
gen 16790
mp 24 16737 16791
intro 16792
= 15207 12355
imp 14 16794
all 16795
= 2965 2
ind 14
+ 0 5
= 1 16799
refl 2
law 16801
subst 16800 2 1 16221 16802
subst 2974 1 2 16803 2980
mp 16797 16798 16804
s 13
= 1 12358
spec 11 1 1987
spec 10 5 16808
subst 16807 12355 16806 16809 12424
= 15220 193
refl 9
law 16812
subst 16811 8 13 1987 16813
subst 15221 16806 12355 16810 16814
subst 15464 9 12355 16815 15225
intro 16816
gen 16817
mp 16796 16805 16818
gen 16819
mp 16 16793 16820
intro 16821
+ 6 193
s 15207
= 16823 16824
imp 10 16825
all 16826
+ 193 0
= 16828 12411
ind 10
+ 6 0
= 16831 1
subst 15405 1 2965 16752 15427
add0 193
law 16834
subst 16832 193 12411 16833 16835
mp 16829 16830 16836
+ 168 6
= 16838 1
s 7
s 12361
= 16841 1
s 9
s 15220
= 16844 193
refl 16843
law 16846
subst 16845 9 15207 15228 16847
= 16841 193
refl 16840
law 16850
subst 16849 7 9 1987 16851
subst 16842 16843 16824 16848 16852
addS 6 1
law 16854
subst 16839 16840 16824 16853 16855
intro 16856
gen 16857
mp 16827 16837 16858
gen 16859
mp 12 16822 16860
intro 16861
+ 0 193
= 16863 193
imp 3 16864
all 16865
+ 0 0
= 16867 0
ind 3
add0 0
law 16870
mp 16868 16869 16871
+ 0 6
= 16873 1
s 2
s 16799
= 16876 193
refl 16875
law 16878
subst 16877 2 1 1987 16879
addS 0 1
law 16881
subst 16874 16875 193 16880 16882
intro 16883
gen 16884
mp 16866 16872 16885
mp 4 16862 16886"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 9 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = ((Nat.succ 0) + n0)) → False)) → False) → (((Nat.succ 0) + n2) = ((Nat.succ 0) + n0))) → ((((∀ n3 : Nat, (((((Nat.succ 0) + n0) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = ((Nat.succ 0) + n0))) → (((Nat.succ 0) + n2) = ((Nat.succ 0) + n0))) ∧ ((∃ n3 : Nat, ((((Nat.succ 0) + n0) + n3) = (Nat.succ 0))) → (n2 = 0))) ∧ (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))))) → (n1 = (Nat.succ 0))))) :=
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
