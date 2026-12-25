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
s 1
v n3
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 4 12
= 3 13
imp 11 14
+ 6 2
= 16 1
imp 17 8
all 18
imp 19 8
= 2 0
imp 20 21
imp 22 8
imp 15 23
imp 24 8
v n1
s 26
+ 27 2
= 28 5
imp 29 8
all 30
imp 31 8
= 26 0
imp 32 33
+ 5 2
= 35 26
imp 36 8
all 37
imp 38 8
v n6
+ 40 5
v n4
= 41 42
+ 4 2
* 1 26
s 45
= 44 46
imp 47 8
all 48
imp 49 8
* 2 46
+ 51 1
= 12 52
imp 53 8
all 54
imp 55 8
imp 56 8
imp 50 57
imp 58 8
s 12
+ 60 2
v n9
= 61 62
imp 63 8
all 64
imp 65 8
* 60 5
s 67
= 28 68
imp 69 8
all 70
imp 71 8
* 2 68
+ 73 26
= 42 74
imp 75 8
all 76
imp 77 8
imp 78 8
imp 72 79
imp 80 8
* 60 26
s 82
+ 83 2
s 60
* 85 5
s 86
= 84 87
imp 88 8
all 89
imp 90 8
* 2 87
+ 92 82
= 42 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 91 98
imp 99 8
imp 81 100
imp 66 101
all 102
all 103
v n5
s 105
+ 106 2
v n7
s 108
* 109 26
s 110
= 107 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 105
= 12 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
imp 124 8
imp 104 125
imp 126 8
imp 127 8
imp 59 128
imp 129 8
imp 130 8
all 131
imp 132 8
imp 133 8
all 134
imp 135 8
v n11
= 61 137
imp 138 8
all 139
imp 140 8
imp 141 101
all 142
all 143
s 42
+ 145 2
s 62
* 147 26
s 148
= 146 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 42
= 12 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 162 8
imp 144 163
imp 164 8
imp 165 8
imp 59 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
v n8
= 61 175
imp 176 8
all 177
imp 178 8
imp 179 101
all 180
all 181
s 5
+ 183 2
s 40
* 185 26
s 186
= 184 187
imp 188 8
all 189
imp 190 8
* 2 187
+ 192 5
= 12 193
imp 194 8
all 195
imp 196 8
imp 197 8
imp 191 198
imp 199 8
imp 200 8
imp 182 201
imp 202 8
imp 203 8
imp 59 204
imp 205 8
imp 206 8
all 207
imp 208 8
imp 209 8
all 210
imp 211 8
* 26 2
* 213 105
= 214 12
imp 215 8
imp 212 216
imp 217 8
imp 218 8
imp 174 219
imp 220 8
imp 221 8
imp 136 222
imp 223 8
imp 224 8
imp 43 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
imp 233 8
all 234
imp 235 8
imp 236 8
all 237
imp 238 8
imp 39 239
imp 240 8
imp 34 241
imp 242 8
imp 243 8
imp 25 244
imp 245 8
imp 246 8
all 247
imp 248 8
+ 26 1
= 2 250
imp 249 251
all 252
all 253"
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
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 18 112
= 637 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 191
= 25 127
imp 1452 89
all 1453
imp 1454 89
= 1177 597
imp 1348 1275
imp 1457 89
imp 1458 89
imp 1456 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1451 1475
imp 1476 89
imp 1427 1477
imp 1446 1478
all 1479
all 1480
all 1481
all 1482
= 0 0
imp 186 1484
+ 127 112
= 1486 446
= 1046 1224
imp 1488 89
all 1489
imp 1490 89
+ 1229 446
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1221 1500
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
= 169 798
imp 1512 89
all 1513
imp 1514 89
imp 1515 297
all 1516
all 1517
* 1022 5
s 1519
= 637 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 127
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1518 1534
imp 1535 89
imp 1536 89
imp 258 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
* 59 0
= 1546 17
imp 1547 89
imp 1146 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1511 1554
imp 1555 89
imp 1556 89
imp 1487 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 204 1571
imp 1572 89
imp 1485 1573
imp 1574 89
imp 186 1575
all 1576
all 1577
+ 380 17
= 1579 127
= 1046 127
imp 1581 89
all 1582
imp 1583 89
imp 1584 1306
= 128 446
imp 1586 89
all 1587
imp 1588 89
+ 597 112
= 1590 765
= 169 1047
imp 1592 89
all 1593
imp 1594 89
imp 1595 297
all 1596
all 1597
s 1179
* 1599 5
s 1600
= 1046 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 446
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
imp 1614 89
imp 1598 1615
imp 1616 89
imp 1617 89
imp 258 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 637 1323
imp 1627 89
all 1628
imp 1629 89
+ 1328 127
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 1638 89
imp 1320 1639
imp 1640 89
imp 1641 89
imp 258 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 1378
imp 1651 89
imp 1652 89
imp 1626 1653
imp 1654 89
imp 1655 89
imp 1591 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1589 1670
imp 1671 89
imp 1585 1672
imp 1673 89
= 1046 636
imp 1675 89
all 1676
imp 1677 89
imp 1678 191
= 637 446
imp 1680 89
all 1681
imp 1682 89
+ 1022 112
= 1684 765
= 169 1085
imp 1686 89
all 1687
imp 1688 89
imp 1689 297
all 1690
all 1691
s 1321
* 1693 5
s 1694
= 637 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 127
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 89
imp 1692 1709
imp 1710 89
imp 1711 89
imp 258 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 1272
imp 1721 89
imp 1722 89
imp 1626 1723
imp 1724 89
imp 1725 89
imp 1685 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1683 1740
imp 1741 89
imp 1679 1742
imp 1743 89
s 638
+ 1745 1
= 1746 636
imp 1747 89
all 1748
imp 1749 89
imp 1750 216
= 1684 1222
= 169 1048
imp 1753 89
all 1754
imp 1755 89
imp 1756 297
all 1757
all 1758
s 1599
* 1760 5
s 1761
= 1046 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 446
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 258 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
+ 446 127
* 59 1788
= 1789 17
imp 1790 89
imp 1146 1791
imp 1792 89
imp 1793 89
imp 1720 1794
imp 1795 89
imp 1796 89
imp 1787 1797
imp 1798 89
imp 1799 89
imp 1752 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 642 1814
imp 1815 89
imp 1751 1816
imp 1817 89
imp 1744 1818
imp 1674 1819
imp 1580 1820
all 1821
all 1822
all 1823
all 1824
all 1825
= 51 0
imp 180 1827
= 1486 127
= 1046 1520
imp 1830 89
all 1831
imp 1832 89
+ 1525 446
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1518 1842
imp 1843 89
imp 1844 89
imp 258 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 59 51
= 1854 17
imp 1855 89
imp 1146 1856
imp 1857 89
imp 1858 89
imp 1545 1859
imp 1860 89
imp 1861 89
imp 1853 1862
imp 1863 89
imp 1864 89
imp 1829 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 92 1879
imp 1880 89
imp 1828 1881
imp 1882 89
all 1883
= 637 380
imp 1885 89
all 1886
imp 1887 89
imp 1888 191
= 740 127
imp 1890 89
all 1891
imp 1892 89
+ 848 112
= 1894 597
= 169 1599
imp 1896 89
all 1897
imp 1898 89
imp 1899 297
all 1900
all 1901
s 1187
* 1903 5
s 1904
= 637 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
imp 1918 89
imp 1902 1919
imp 1920 89
imp 1921 89
imp 258 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1272
imp 1931 89
imp 1932 89
imp 1348 1933
imp 1934 89
imp 1935 89
imp 1895 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1893 1950
imp 1951 89
imp 1889 1952
imp 1953 89
+ 859 1
= 1955 380
imp 1956 89
all 1957
imp 1958 89
imp 1959 216
= 740 636
imp 1961 89
all 1962
imp 1963 89
= 1894 1022
= 1046 1695
imp 1966 89
all 1967
imp 1968 89
+ 1700 446
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 89
imp 1692 1978
imp 1979 89
imp 1980 89
imp 258 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1930 1794
imp 1990 89
imp 1991 89
imp 1989 1992
imp 1993 89
imp 1994 89
imp 1965 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1964 2009
imp 2010 89
imp 1960 2011
imp 2012 89
imp 1954 2013
imp 1402 2014
all 2015
all 2016
all 2017
all 2018
= 7 0
imp 2020 89
all 2021
imp 2022 89
imp 2023 1827
+ 0 112
= 2025 127
= 637 245
imp 2027 89
all 2028
imp 2029 89
+ 250 127
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 300 2039
imp 2040 89
imp 2041 89
imp 258 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 1859
imp 2051 89
imp 2052 89
imp 1853 2053
imp 2054 89
imp 2055 89
imp 2026 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 97 2070
imp 2071 89
imp 2024 2072
imp 2073 89
all 2074
= 7 51
imp 2076 89
all 2077
imp 2078 89
imp 2079 191
+ 51 112
= 2081 127
= 169 51
imp 2083 89
all 2084
imp 2085 89
imp 2086 297
all 2087
all 2088
* 242 5
s 2090
= 637 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 127
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2089 2105
imp 2106 89
imp 2107 89
imp 258 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 1272
imp 2117 89
imp 2118 89
imp 1853 2119
imp 2120 89
imp 2121 89
imp 2082 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 326 2136
imp 2137 89
imp 2080 2138
imp 2139 89
all 2140
+ 17 51
s 2142
+ 2143 1
= 2144 17
imp 2145 89
all 2146
imp 2147 89
imp 2148 191
= 25 2142
imp 2150 89
all 2151
imp 2152 89
+ 446 51
= 1177 2154
+ 1036 51
= 169 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 297
all 2161
all 2162
+ 765 51
s 2164
* 2165 5
s 2166
= 1046 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 446
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
imp 2180 89
imp 2163 2181
imp 2182 89
imp 2183 89
imp 258 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 1275
imp 2193 89
imp 2194 89
imp 2155 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2153 2209
imp 2210 89
imp 2149 2211
imp 2212 89
+ 5 51
= 1 2214
imp 2213 2215
all 2216
all 2217
imp 1311 1446
imp 132 1306
imp 2220 89
imp 2219 2221
imp 2222 89
imp 1311 454
imp 132 191
imp 2225 89
imp 2224 2226
imp 2227 89
imp 2228 104
imp 2223 2229
all 2230
all 2231
all 2232
all 2233
= 313 1788
imp 2235 89
all 2236
imp 2237 89
= 313 1486
imp 2238 2239
+ 1788 1
= 2241 51
imp 2242 89
all 2243
imp 2244 89
imp 2245 191
imp 2246 89
imp 2240 2247
imp 2248 89
= 7 127
imp 2250 89
all 2251
imp 2252 89
= 17 0
imp 2253 2254
= 1590 127
* 59 590
= 2257 17
imp 2258 89
imp 1146 2259
imp 2260 89
imp 2261 89
imp 1650 2262
imp 2263 89
imp 2264 89
imp 1853 2265
imp 2266 89
imp 2267 89
imp 2256 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 710 2282
imp 2283 89
imp 2255 2284
imp 2285 89
imp 2286 89
imp 2249 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2239 89
all 2293
imp 2294 89
+ 112 17
= 313 2296
imp 2295 2297
+ 1486 1
= 2299 51
imp 2300 89
all 2301
imp 2302 89
imp 2303 191
imp 2304 89
imp 2298 2305
imp 2306 89
imp 501 1306
= 1312 127
imp 1853 1381
imp 2310 89
imp 2311 89
imp 2309 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 121 2326
imp 2327 89
imp 2308 2328
imp 2329 89
imp 2307 2330
imp 2292 2331
all 2332
all 2333
all 2334
all 2335
imp 457 201
imp 117 191
imp 2338 89
imp 2337 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
all 2344
all 2345
imp 201 2341
all 2347
all 2348
all 2349
+ 112 51
s 2351
+ 2352 1
= 2353 112
imp 2354 89
all 2355
imp 2356 89
imp 2357 191
= 113 2351
imp 2359 89
all 2360
imp 2361 89
+ 590 51
= 1312 2363
+ 1179 51
= 169 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 297
all 2370
all 2371
+ 798 51
s 2373
* 2374 5
s 2375
= 1046 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 446
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2372 2390
imp 2391 89
imp 2392 89
imp 258 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 1406
imp 2402 89
imp 2403 89
imp 2364 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2362 2418
imp 2419 89
imp 2358 2420
imp 2421 89
= 1 2142
imp 2422 2423
hyp
spec 2217 5 2425
spec 2424 1 2426
+ 242 17
= 313 2428
imp 2429 89
all 2430
imp 2431 89
+ 51 2214
+ 242 5
= 2433 2434
imp 2432 2435
+ 2428 1
= 2437 51
imp 2438 89
all 2439
imp 2440 89
= 2214 0
imp 2441 2442
imp 2443 89
imp 2436 2444
imp 2445 89
+ 242 112
= 313 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 2429
+ 2447 1
= 2453 51
imp 2454 89
all 2455
imp 2456 89
imp 2457 191
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2330 89
imp 2461 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
+ 242 127
= 313 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 2448
+ 2468 1
= 2474 51
imp 2475 89
all 2476
imp 2477 89
imp 2478 191
imp 2479 89
imp 2473 2480
imp 2481 89
imp 2482 2287
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2461 2330
imp 2487 2488
+ 242 446
= 313 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 2469
+ 2490 1
= 2496 51
imp 2497 89
all 2498
imp 2499 89
imp 2500 191
imp 2501 89
imp 2495 2502
imp 2503 89
= 7 446
imp 2505 89
all 2506
imp 2507 89
imp 2508 2254
+ 446 1
= 2510 5
imp 2511 89
all 2512
imp 2513 89
+ 765 112
= 2515 127
= 637 1601
imp 2517 89
all 2518
imp 2519 89
+ 1606 127
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2520 2526
imp 2527 89
imp 2528 89
imp 1598 2529
imp 2530 89
imp 2531 89
imp 258 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 2262
imp 2541 89
imp 2542 89
imp 1853 2543
imp 2544 89
imp 2545 89
imp 2516 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2514 2560
imp 2561 89
imp 2509 2562
imp 2563 89
imp 2564 89
imp 2504 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2253 1306
imp 1853 1653
imp 2572 89
imp 2573 89
imp 2256 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 710 2588
imp 2589 89
imp 2571 2590
imp 2591 89
imp 2482 2592
imp 2570 2593
all 2594
all 2489
all 2596
spec 2335 242 2425
spec 2597 5 2598
spec 2595 1 2599
spec 2489 2214 2600
mp 2467 2601 2425
imp 2429 2461
= 8 2447
= 25 2468
imp 2605 89
all 2606
imp 2607 89
imp 2608 2604
= 2474 17
imp 2610 89
all 2611
imp 2612 89
imp 2613 191
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2604 2617
all 2618
spec 2349 2434 2425
spec 2619 51 2620
spec 2603 2214 2621
+ 51 2142
= 2623 1
+ 51 5
+ 51 2625
= 1 2428
= 2428 1
+ 51 51
+ 2629 5
+ 2629 1
+ 51 313
= 2631 2632
+ 2625 1
+ 51 8
= 2634 2635
all 2636
spec 23 51 2425
spec 2637 51 2638
spec 2633 5 2639
= 2428 42
= 1 2629
= 2629 1
+ 51 0
s 2644
= 2645 193
add0 51
law 2647
refl 2645
law 2649
subst 2646 2644 51 2648 2650
addS 51 0
law 2652
subst 2643 2645 242 2651 2653
refl 2629
law 2655
subst 2642 2629 242 2654 2656
refl 2434
law 2658
subst 2641 242 2629 2657 2659
subst 2628 2630 2626 2640 2660
subst 2627 2434 2626 2661 2659
= 2623 313
= 25 42
spec 15 5 2425
spec 2664 51 2665
refl 2433
law 2667
subst 2663 2214 2625 2666 2668
subst 2624 2626 2434 2662 2669
mp 2435 2622 2670
mp 2446 2602 2671
mp 2213 2427 2672
intro 2673
gen 2674
gen 2675
intro 2676
imp 2228 89
all 2678
= 25 446
imp 2680 89
all 2681
imp 2682 89
imp 2683 442
= 2510 17
imp 2685 89
all 2686
imp 2687 89
imp 2688 191
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
spec 2345 17 2425
spec 2695 5 2696
imp 1589 1308
= 2510 127
imp 2699 89
all 2700
imp 2701 89
imp 2702 191
imp 2703 89
imp 2698 2704
imp 2705 89
= 25 18
= 13 42
= 5 17
imp 2708 2709
spec 46 1 2425
spec 45 5 2711
spec 2710 17 2712
= 135 1
= 1 2296
refl 18
law 2716
subst 2715 18 112 2425 2717
mp 2224 2425 2425
intro 2719
intro 2720
mp 2227 2425 2721
intro 2722
dne 2723
spec 1309 5 2425
mp 1446 2725 2425
intro 2726
mp 1311 2724 2727
subst 2714 112 18 2718 2728
mp 2707 2713 2729
subst 2706 1 5 2730 2425
mp 2223 2425 2731
intro 2732
gen 2733
mp 2679 2697 2734
intro 2735
dne 2736
intro 2737
gen 2738
gen 2739
gen 2740
mp 2350 2677 2741
intro 2742
imp 369 361
spec 206 5 2425
spec 2744 1 2745
mp 200 2746 2425
imp 2679 89
spec 2678 1 2425
intro 2425
mp 2337 2425 2750
mp 117 2425 2425
intro 2752
dne 2753
intro 2754
mp 2338 2751 2755
intro 2756
mp 2341 2749 2757
intro 2758
mp 2748 2425 2759
intro 2760
gen 2761
mp 203 2747 2762
intro 2763
dne 2764
mp 2344 2425 2765
intro 2766
+ 1 0
= 2768 5
imp 204 2769
imp 108 1484
imp 2771 89
imp 2770 2772
imp 2773 89
spec 2342 0 2425
+ 5 0
= 2776 1
spec 214 1 2425
spec 213 5 2778
mp 204 2779 2425
mp 108 2780 2425
add0 1
law 2782
subst 2777 1 5 2781 2783
intro 2784
mp 2770 2425 2785
refl 0
law 2787
intro 2788
mp 2771 2786 2789
intro 2790
mp 2774 2775 2791
intro 2792
mp 2344 2425 2793
intro 2794
mp 200 2767 2795
intro 2796
dne 2797
gen 2798
gen 2799
mp 2346 2743 2800
intro 2801
= 169 127
imp 2803 89
all 2804
imp 2805 89
imp 2806 2254
= 128 17
imp 2808 89
all 2809
imp 2810 89
= 1590 446
imp 1511 2265
imp 2813 89
imp 2814 89
imp 2812 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2811 2829
imp 2830 89
imp 2807 2831
imp 2832 89
= 112 0
imp 2508 2834
* 59 597
= 2836 17
imp 2837 89
imp 1146 2838
imp 2839 89
imp 2840 89
imp 2540 2841
imp 2842 89
imp 2843 89
imp 1853 2844
imp 2845 89
imp 2846 89
imp 2516 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2514 2861
imp 2862 89
imp 2835 2863
imp 2864 89
= 2625 1486
imp 2238 2866
imp 2245 1306
imp 2868 89
imp 2867 2869
imp 2870 89
+ 590 446
= 313 2872
imp 2873 89
all 2874
imp 2875 89
= 2625 1788
imp 2876 2877
+ 2872 1
= 2879 51
imp 2880 89
all 2881
imp 2882 89
imp 2883 1306
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2876 2235
imp 2883 191
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 104
imp 2887 2893
+ 597 590
= 313 2895
imp 2896 89
all 2897
imp 2898 89
= 2625 2872
imp 2899 2900
+ 2895 1
= 2902 51
imp 2903 89
all 2904
imp 2905 89
imp 2906 1306
imp 2907 89
imp 2901 2908
imp 2909 89
imp 2899 2873
imp 2906 191
imp 2912 89
imp 2911 2913
imp 2914 89
imp 2915 104
imp 2910 2916
all 2917
+ 765 597
= 113 2919
imp 2920 89
all 2921
imp 2922 89
= 18 2895
imp 2923 2924
+ 2919 1
= 2926 112
imp 2927 89
all 2928
imp 2929 89
imp 2930 1306
imp 2931 89
imp 2925 2932
imp 2933 89
= 25 2895
imp 2923 2935
imp 2930 191
imp 2937 89
imp 2936 2938
imp 2939 89
imp 2940 104
imp 2934 2941
all 2942
all 2943
spec 2233 1486 2425
spec 2944 51 2945
spec 2918 1 2946
spec 2894 5 2947
mp 2249 2948 2425
mp 2871 2949 2425
subst 2865 1 5 2950 2425
intro 2951
mp 2286 2425 2425
intro 2953
intro 2954
mp 2288 2425 2955
intro 2956
dne 2957
mp 2286 2952 2958
intro 2959
mp 2249 2425 2425
intro 2961
intro 2962
mp 2288 2425 2963
intro 2964
dne 2965
mp 2249 2960 2966
intro 2967
mp 2289 2968 2425
mp 2833 2425 2969
intro 2970
gen 2971
mp 2291 2425 2972
intro 2973
dne 2974
intro 2975
intro 2976
gen 2977
gen 2978
gen 2979
gen 2980
mp 2336 2802 2981
intro 2982
imp 132 89
= 18 25
+ 1 112
= 2986 13
= 112 5
imp 2987 2988
all 2989
spec 46 5 2425
spec 2990 1 2991
spec 44 17 2992
= 2296 1
= 1 135
imp 2514 89
= 8 446
imp 2997 89
all 2998
imp 2999 89
imp 2996 3000
spec 206 112 2425
spec 3001 17 3002
mp 2984 3003 2425
mp 1311 2724 3004
refl 25
law 3006
subst 2995 25 112 3005 3007
mp 2219 2425 2425
intro 3009
intro 3010
mp 2222 2425 3011
intro 3012
dne 3013
mp 1311 3014 3004
subst 2994 112 25 3008 3015
mp 2985 2993 3016
mp 104 2425 3017
intro 3018
= 17 1
= 1 5
mp 2225 2425 2425
intro 3022
intro 3023
mp 2227 2425 3024
intro 3025
dne 3026
mp 132 3027 2425
refl 1
law 3029
subst 3021 1 0 3028 3030
mp 2220 2425 2425
intro 3032
intro 3033
mp 2222 2425 3034
intro 3035
dne 3036
mp 132 3037 2425
subst 3020 0 1 3031 3038
mp 104 2425 3039
intro 3040
mp 2984 3019 3041
intro 3042
dne 3043
intro 3044
intro 3045
gen 3046
gen 3047
gen 3048
gen 3049
mp 2234 2983 3050
intro 3051
= 2144 51
imp 3053 89
all 3054
imp 3055 89
imp 3056 2442
= 313 2142
imp 3058 89
all 3059
imp 3060 89
= 2081 2154
* 59 2154
= 3063 17
imp 3064 89
imp 1146 3065
imp 3066 89
imp 3067 89
imp 2116 3068
imp 3069 89
imp 3070 89
imp 2192 3071
imp 3072 89
imp 3073 89
imp 3062 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3061 3088
imp 3089 89
imp 3057 3090
imp 3091 89
imp 3056 191
imp 2192 2119
imp 3094 89
imp 3095 89
imp 3062 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3061 3110
imp 3111 89
imp 3093 3112
imp 3113 89
= 2353 51
imp 3115 89
all 3116
imp 3117 89
imp 3118 1306
= 313 2351
imp 3120 89
all 3121
imp 3122 89
= 2081 2363
imp 2116 1378
imp 3125 89
imp 3126 89
imp 2401 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3123 3144
imp 3145 89
imp 3119 3146
imp 3147 89
imp 3118 191
imp 2401 2119
imp 3150 89
imp 3151 89
imp 3124 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3123 3166
imp 3167 89
imp 3149 3168
imp 3169 89
imp 3170 104
imp 3148 3171
+ 127 51
s 3173
+ 3174 1
= 3175 51
imp 3176 89
all 3177
imp 3178 89
imp 3179 1306
= 313 3173
imp 3181 89
all 3182
imp 3183 89
+ 597 51
= 2081 3185
+ 1084 51
= 169 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 297
all 3192
all 3193
s 2156
* 3195 5
s 3196
= 1046 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 446
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
imp 3210 89
imp 3194 3211
imp 3212 89
imp 3213 89
imp 258 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 3127
imp 3223 89
imp 3224 89
imp 3186 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3184 3239
imp 3240 89
imp 3180 3241
imp 3242 89
imp 3179 191
imp 3222 2119
imp 3245 89
imp 3246 89
imp 3186 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3184 3261
imp 3262 89
imp 3244 3263
imp 3264 89
imp 3265 104
imp 3243 3266
all 3267
s 2154
+ 3269 1
= 3270 112
imp 3271 89
all 3272
imp 3273 89
imp 3274 1306
= 113 2154
imp 3276 89
all 3277
imp 3278 89
= 1312 2164
+ 1047 51
= 169 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 297
all 3286
all 3287
s 2365
* 3289 5
s 3290
= 1046 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 446
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 89
imp 3288 3305
imp 3306 89
imp 3307 89
imp 258 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 1381
imp 3317 89
imp 3318 89
imp 3280 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3279 3333
imp 3334 89
imp 3275 3335
imp 3336 89
imp 3274 191
imp 3316 1406
imp 3339 89
imp 3340 89
imp 3280 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3279 3355
imp 3356 89
imp 3338 3357
imp 3358 89
imp 3359 104
imp 3337 3360
all 3361
all 3362
spec 1432 2214 2425
spec 3363 51 3364
spec 3268 1 3365
spec 3172 2214 3366
= 2214 2214
= 2142 2142
imp 2422 3170
imp 3369 3370
= 135 2351
= 3175 127
imp 3373 89
all 3374
imp 3375 89
imp 3376 191
= 128 3173
imp 3378 89
all 3379
imp 3380 89
= 1590 3185
imp 1650 1272
imp 3383 89
imp 3384 89
imp 3222 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3381 3402
imp 3403 89
imp 3377 3404
imp 3405 89
= 3175 17
imp 3407 89
all 3408
imp 3409 89
imp 3410 191
= 25 3173
imp 3412 89
all 3413
imp 3414 89
= 1177 3185
imp 3222 1275
imp 3417 89
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3415 3433
imp 3434 89
imp 3411 3435
imp 3436 89
imp 3406 3437
imp 3372 3438
all 3439
= 18 3173
= 3270 17
imp 3442 89
all 3443
imp 3444 89
imp 3445 191
= 25 2154
imp 3447 89
all 3448
imp 3449 89
= 1177 2164
imp 3316 1275
imp 3452 89
imp 3453 89
imp 3451 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3450 3468
imp 3469 89
imp 3446 3470
imp 3471 89
imp 3359 3472
imp 3441 3473
all 3474
all 3475
spec 1482 2214 2425
spec 3476 5 3477
spec 3440 51 3478
spec 3371 1 3479
refl 2214
law 3481
mp 3368 3480 3482
mp 2213 3483 2425
mp 3114 3367 3484
spec 2140 2214 2425
mp 3092 3485 3486
intro 3487
gen 3488
gen 3489
mp 2218 3052 3490
intro 3491
s 6
+ 3493 1
= 3494 51
imp 3495 89
all 3496
imp 3497 89
= 193 0
imp 3498 3499
= 2081 636
= 169 1187
imp 3502 89
all 3503
imp 3504 89
imp 3505 297
all 3506
all 3507
s 1022
* 3509 5
s 3510
= 1046 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 446
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
imp 3524 89
imp 3508 3525
imp 3526 89
imp 3527 89
imp 258 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
* 59 636
= 3537 17
imp 3538 89
imp 1146 3539
imp 3540 89
imp 3541 89
imp 2116 3542
imp 3543 89
imp 3544 89
imp 3536 3545
imp 3546 89
imp 3547 89
imp 3501 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 317 3562
imp 3563 89
imp 3500 3564
imp 3565 89
imp 2140 3566
all 3567
= 313 51
imp 3569 89
all 3570
imp 3571 89
imp 3572 1484
= 313 0
imp 3574 89
all 3575
imp 3576 89
= 2081 0
= 1046 245
imp 3579 89
all 3580
imp 3581 89
+ 250 446
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 300 3591
imp 3592 89
imp 3593 89
imp 258 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 2116 1551
imp 3603 89
imp 3604 89
imp 3602 3605
imp 3606 89
imp 3607 89
imp 3578 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3577 3622
imp 3623 89
imp 3573 3624
imp 3625 89
ind 2140
imp 326 1484
imp 216 89
all 3629
imp 3630 89
= 1486 0
imp 3602 1554
imp 3633 89
imp 3634 89
imp 3632 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3631 3649
imp 3650 89
imp 3628 3651
imp 3652 89
imp 326 3653
spec 1577 0 2425
spec 3654 51 3655
spec 92 51 2425
mp 3572 3656 3657
mp 3626 3627 3658
+ 281 1
= 3660 51
imp 3661 89
all 3662
imp 3663 89
imp 3664 191
= 313 168
imp 3666 89
all 3667
imp 3668 89
= 2081 638
= 169 1321
imp 3671 89
all 3672
imp 3673 89
imp 3674 297
all 3675
all 3676
s 1222
* 3678 5
s 3679
= 1046 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 446
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
imp 3693 89
imp 3677 3694
imp 3695 89
imp 3696 89
imp 258 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 2119
imp 3706 89
imp 3707 89
imp 3670 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3669 3722
imp 3723 89
imp 3665 3724
imp 3725 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2425
spec 14 51 3730
= 2214 1
s 2768
s 2776
= 3734 193
refl 3733
law 3736
subst 3735 2768 1 2783 3737
addS 1 0
law 3739
subst 3732 3733 193 3738 3740
refl 3729
law 3742
subst 2215 3729 193 3741 3743
subst 3728 3729 313 3731 3744
refl 193
law 3746
subst 3727 193 313 3745 3747
imp 262 1827
= 2 17
imp 3750 89
all 3751
imp 3752 89
= 2025 446
imp 1511 2053
imp 3755 89
imp 3756 89
imp 3754 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3753 3771
imp 3772 89
imp 3749 3773
imp 3774 89
imp 2086 191
= 2081 446
imp 1511 2119
imp 3778 89
imp 3779 89
imp 3777 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 322 3794
imp 3795 89
imp 3776 3796
imp 3797 89
imp 3664 3574
+ 51 127
* 59 3800
= 3801 17
imp 3802 89
imp 1146 3803
imp 3804 89
imp 3805 89
imp 2116 3806
imp 3807 89
imp 3808 89
imp 3705 3809
imp 3810 89
imp 3811 89
imp 3670 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3669 3826
imp 3827 89
imp 3799 3828
imp 3829 89
imp 3798 3830
imp 3775 3831
= 740 0
imp 3833 89
all 3834
imp 3835 89
imp 3836 1306
= 2 112
imp 3838 89
all 3839
imp 3840 89
= 2025 590
imp 2050 1378
imp 3843 89
imp 3844 89
imp 1214 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3841 3862
imp 3863 89
imp 3837 3864
imp 3865 89
= 740 51
imp 3867 89
all 3868
imp 3869 89
imp 3870 191
= 2081 590
imp 1214 2119
imp 3873 89
imp 3874 89
imp 3872 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 571 3889
imp 3890 89
imp 3871 3891
imp 3892 89
s 380
+ 3894 1
= 3895 51
imp 3896 89
all 3897
imp 3898 89
imp 3899 216
= 313 380
imp 3901 89
all 3902
imp 3903 89
= 2081 848
= 1046 1905
imp 3906 89
all 3907
imp 3908 89
+ 1910 446
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3917 89
imp 1902 3918
imp 3919 89
imp 3920 89
imp 258 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 2116 1794
imp 3930 89
imp 3931 89
imp 3929 3932
imp 3933 89
imp 3934 89
imp 3905 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3904 3949
imp 3950 89
imp 3900 3951
imp 3952 89
imp 3893 3953
imp 3866 3954
all 3955
spec 2018 1 2425
spec 2017 0 3957
spec 3956 51 3958
spec 3832 1 3959
spec 2074 1 2425
mp 2074 3960 3961
mp 2140 3962 2425
subst 3726 313 193 3748 3963
intro 3964
gen 3965
mp 3568 3659 3966
mp 2141 3492 3967
intro 3968
spec 892 1 2425
* 55 51
= 3971 1
+ 0 5
= 3973 5
+ 0 17
= 3975 17
= 3971 5
imp 3836 1827
imp 1214 2053
imp 3979 89
imp 3980 89
imp 3842 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3841 3995
imp 3996 89
imp 3978 3997
imp 3998 89
imp 3977 3999
imp 978 4000
imp 312 4001
imp 1016 4002
imp 3976 4003
= 2025 112
= 1046 1121
imp 4006 89
all 4007
imp 4008 89
+ 1126 446
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4016 89
imp 4017 89
imp 1119 4018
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
= 637 0
imp 4030 89
all 4031
imp 4032 89
imp 4033 1827
= 2 127
imp 4035 89
all 4036
imp 4037 89
= 2025 597
imp 1348 2053
imp 4040 89
imp 4041 89
imp 4039 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4038 4056
imp 4057 89
imp 4034 4058
imp 4059 89
imp 1855 4060
imp 1146 4061
imp 2050 4062
imp 4029 4063
imp 4005 4064
all 4065
+ 0 127
= 4067 127
= 740 1520
imp 4069 89
all 4070
imp 4071 89
+ 1525 112
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 1518 4081
imp 4082 89
imp 4083 89
imp 258 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
= 1046 0
imp 4093 89
all 4094
imp 4095 89
imp 4096 1827
= 2 446
imp 4098 89
all 4099
imp 4100 89
= 2025 765
imp 1626 2053
imp 4103 89
imp 4104 89
imp 4102 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4101 4119
imp 4120 89
imp 4097 4121
imp 4122 89
imp 1855 4123
imp 4092 4124
imp 2050 4125
imp 1853 4126
imp 4068 4127
all 4128
all 4129
+ 848 1
= 4131 0
imp 4132 89
all 4133
imp 4134 89
imp 4135 1827
= 2 590
imp 4137 89
all 4138
imp 4139 89
= 2025 798
= 1046 1087
imp 4142 89
all 4143
imp 4144 89
+ 1092 446
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 1083 4154
imp 4155 89
imp 4156 89
imp 258 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 2053
imp 4166 89
imp 4167 89
imp 4141 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4140 4182
imp 4183 89
imp 4136 4184
imp 4185 89
imp 1855 4186
imp 1146 4187
imp 2050 4188
imp 1511 4189
imp 3754 4190
all 4191
all 4192
all 4193
= 1023 0
imp 4195 89
all 4196
imp 4197 89
imp 4198 1028
= 2 597
imp 4200 89
all 4201
imp 4202 89
= 2025 1036
imp 2050 1152
imp 4205 89
imp 4206 89
imp 1075 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4203 4224
imp 4225 89
imp 4199 4226
imp 4227 89
imp 1251 4228
imp 1146 4229
imp 2050 4230
imp 1214 4231
imp 3842 4232
all 4233
all 4234
all 4235
all 4236
+ 1222 1
= 4238 590
imp 4239 89
all 4240
imp 4241 89
imp 4242 1028
= 1030 765
imp 4244 89
all 4245
imp 4246 89
= 1035 1179
v n16
= 169 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 297
all 4254
all 4255
s 1076
* 4257 5
s 4258
= 1046 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 446
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
imp 4272 89
imp 4256 4273
imp 4274 89
imp 4275 89
imp 258 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 1155
imp 4285 89
imp 4286 89
imp 4248 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4247 4301
imp 4302 89
imp 4243 4303
imp 4304 89
imp 1251 4305
imp 1146 4306
imp 1249 4307
imp 1348 4308
imp 1456 4309
all 4310
all 4311
all 4312
all 4313
all 4314
spec 1444 5 2425
spec 4315 0 4316
spec 4237 51 4317
spec 4194 5 4318
spec 4130 1 4319
spec 4066 51 4320
spec 4004 1 4321
spec 3 5 2425
mp 3974 4322 4323
mp 847 4324 2425
mp 312 4325 2425
mp 847 4326 2425
* 244 51
= 4328 1
spec 53 1 2425
= 4328 52
spec 56 1 2425
refl 3971
law 4333
subst 4331 55 1 4332 4334
subst 4329 52 1 4330 4335
mp 3972 4327 4336
mp 3775 2425 4337
intro 4338
gen 4339
mp 891 3970 4340
intro 4341
dne 4342
gen 4343
mp 2075 3969 4344
intro 4345
imp 1305 89
= 112 17
imp 4348 89
= 17 112
imp 4350 89
= 112 1
imp 4352 89
= 637 5
imp 4354 89
all 4355
imp 4356 89
imp 4353 4357
imp 710 4358
spec 210 17 2425
spec 4359 112 4360
= 1046 5
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4366 3000
spec 240 112 2425
spec 4367 17 4368
mp 4347 4369 2425
mp 1311 4361 4370
= 1 112
refl 17
law 4373
subst 4372 17 112 2425 4374
mp 4348 2425 4375
intro 4376
mp 4351 4371 4377
= 18 0
imp 1750 4379
* 59 2872
= 4381 17
imp 4382 89
imp 1146 4383
imp 4384 89
imp 4385 89
imp 1720 4386
imp 4387 89
imp 4388 89
imp 1787 4389
imp 4390 89
imp 4391 89
imp 1752 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 642 4406
imp 4407 89
imp 4380 4408
imp 4409 89
imp 1678 1306
imp 1720 1378
imp 4412 89
imp 4413 89
imp 1626 4414
imp 4415 89
imp 4416 89
imp 1685 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 1683 4431
imp 4432 89
imp 4411 4433
imp 4434 89
imp 1584 2254
imp 1626 2265
imp 4437 89
imp 4438 89
imp 1591 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 1589 4453
imp 4454 89
imp 4436 4455
imp 4456 89
+ 636 5
= 4458 446
= 4131 446
imp 4460 89
all 4461
imp 4462 89
imp 4463 2834
= 2510 590
imp 4465 89
all 4466
imp 4467 89
= 2515 798
imp 4165 2844
imp 4470 89
imp 4471 89
imp 4469 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4468 4486
imp 4487 89
imp 4464 4488
imp 4489 89
= 4131 638
imp 4491 89
all 4492
imp 4493 89
imp 4494 191
= 1046 590
imp 4496 89
all 4497
imp 4498 89
+ 1222 112
= 4500 798
= 637 1762
imp 4502 89
all 4503
imp 4504 89
+ 1767 127
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 1759 4514
imp 4515 89
imp 4516 89
imp 258 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 1272
imp 4526 89
imp 4527 89
imp 4165 4528
imp 4529 89
imp 4530 89
imp 4501 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4499 4545
imp 4546 89
imp 4495 4547
imp 4548 89
s 848
+ 4550 1
= 4551 638
imp 4552 89
all 4553
imp 4554 89
= 113 0
imp 4555 4556
= 1046 848
imp 4558 89
all 4559
imp 4560 89
= 4500 1187
= 169 4257
imp 4563 89
all 4564
imp 4565 89
imp 4566 297
all 4567
all 4568
s 1085
* 4570 5
s 4571
= 1046 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 446
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4569 4586
imp 4587 89
imp 4588 89
imp 258 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
+ 597 127
* 59 4598
= 4599 17
imp 4600 89
imp 1146 4601
imp 4602 89
imp 4603 89
imp 4525 4604
imp 4605 89
imp 4606 89
imp 4597 4607
imp 4608 89
imp 4609 89
imp 4562 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4561 4624
imp 4625 89
imp 4557 4626
imp 4627 89
imp 4549 4628
imp 4490 4629
imp 4459 4630
+ 638 17
= 4632 590
imp 1027 1306
imp 1112 1378
imp 4635 89
imp 4636 89
imp 1075 4637
imp 4638 89
imp 4639 89
imp 1037 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 1034 4654
imp 4655 89
imp 4634 4656
imp 4657 89
= 1023 848
imp 4659 89
all 4660
imp 4661 89
imp 4662 191
= 4131 597
imp 4664 89
all 4665
imp 4666 89
+ 1187 112
= 4668 1036
= 637 4572
imp 4670 89
all 4671
imp 4672 89
+ 4577 127
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 4569 4682
imp 4683 89
imp 4684 89
imp 258 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1272
imp 4694 89
imp 4695 89
imp 1075 4696
imp 4697 89
imp 4698 89
imp 4669 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4667 4713
imp 4714 89
imp 4663 4715
imp 4716 89
+ 3509 1
= 4718 848
imp 4719 89
all 4720
imp 4721 89
imp 4722 216
= 4131 1022
imp 4724 89
all 4725
imp 4726 89
= 4668 1321
s 1038
= 169 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 297
all 4734
all 4735
s 1048
* 4737 5
s 4738
= 1046 4739
imp 4740 89
all 4741
imp 4742 89
* 1 4739
+ 4744 446
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4743 4750
imp 4751 89
imp 4752 89
imp 4736 4753
imp 4754 89
imp 4755 89
imp 258 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4693 1794
imp 4765 89
imp 4766 89
imp 4764 4767
imp 4768 89
imp 4769 89
imp 4728 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4727 4784
imp 4785 89
imp 4723 4786
imp 4787 89
imp 4717 4788
imp 4658 4789
imp 4633 4790
all 4791
+ 848 17
= 4793 597
= 4238 597
imp 4795 89
all 4796
imp 4797 89
imp 4798 1306
+ 597 1
= 4800 765
imp 4801 89
all 4802
imp 4803 89
+ 1036 112
= 4805 1179
= 637 1050
imp 4807 89
all 4808
imp 4809 89
+ 1055 127
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4810 4816
imp 4817 89
imp 4818 89
imp 1045 4819
imp 4820 89
imp 4821 89
imp 258 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 1378
imp 4831 89
imp 4832 89
imp 4284 4833
imp 4834 89
imp 4835 89
imp 4806 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4804 4850
imp 4851 89
imp 4799 4852
imp 4853 89
= 4238 1022
imp 4855 89
all 4856
imp 4857 89
imp 4858 191
= 1023 765
imp 4860 89
all 4861
imp 4862 89
+ 1321 112
= 4864 1179
= 637 4739
imp 4866 89
all 4867
imp 4868 89
+ 4744 127
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
imp 4736 4878
imp 4879 89
imp 4880 89
imp 258 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 1272
imp 4890 89
imp 4891 89
imp 4284 4892
imp 4893 89
imp 4894 89
imp 4865 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4863 4909
imp 4910 89
imp 4859 4911
imp 4912 89
+ 3678 1
= 4914 1022
imp 4915 89
all 4916
imp 4917 89
imp 4918 216
= 1023 1222
imp 4920 89
all 4921
imp 4922 89
= 4864 1599
s 4249
= 169 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 297
all 4930
all 4931
s 4257
* 4933 5
s 4934
= 1046 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 446
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 4948 89
imp 4932 4949
imp 4950 89
imp 4951 89
imp 258 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4889 1794
imp 4961 89
imp 4962 89
imp 4960 4963
imp 4964 89
imp 4965 89
imp 4924 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4923 4980
imp 4981 89
imp 4919 4982
imp 4983 89
imp 4913 4984
imp 4854 4985
imp 4794 4986
all 4987
all 4988
= 1579 765
+ 1187 1
= 4991 127
imp 4992 89
all 4993
imp 4994 89
imp 4995 1306
= 128 798
imp 4997 89
all 4998
imp 4999 89
= 1590 1084
v n17
= 169 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 297
all 5007
all 5008
* 4729 5
s 5010
= 1046 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 446
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
imp 5024 89
imp 5009 5025
imp 5026 89
imp 5027 89
imp 258 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 1653
imp 5037 89
imp 5038 89
imp 5001 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5000 5053
imp 5054 89
imp 4996 5055
imp 5056 89
= 4991 636
imp 5058 89
all 5059
imp 5060 89
imp 5061 191
= 637 798
imp 5063 89
all 5064
imp 5065 89
= 1684 1084
imp 5036 1723
imp 5068 89
imp 5069 89
imp 5067 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5066 5084
imp 5085 89
imp 5062 5086
imp 5087 89
+ 1903 1
= 5089 636
imp 5090 89
all 5091
imp 5092 89
imp 5093 216
= 637 1187
imp 5095 89
all 5096
imp 5097 89
= 1684 1085
s 5002
= 169 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 297
all 5105
all 5106
s 4729
* 5108 5
s 5109
= 1046 5110
imp 5111 89
all 5112
imp 5113 89
* 1 5110
+ 5115 446
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5114 5121
imp 5122 89
imp 5123 89
imp 5107 5124
imp 5125 89
imp 5126 89
imp 258 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 1797
imp 5136 89
imp 5137 89
imp 5099 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5098 5152
imp 5153 89
imp 5094 5154
imp 5155 89
imp 5088 5156
imp 5057 5157
imp 4990 5158
all 5159
all 5160
all 5161
spec 1825 127 2425
spec 5162 112 5163
spec 4989 1 5164
spec 4792 17 5165
spec 4631 5 5166
mp 1890 5167 2425
mp 4457 5168 2425
mp 4435 5169 2425
mp 4410 2425 5170
intro 5171
gen 5172
mp 1892 4378 5173
intro 5174
dne 5175
mp 2013 2425 5176
intro 5177
imp 1750 191
imp 1787 1723
imp 5180 89
imp 5181 89
imp 1752 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 642 5196
imp 5197 89
imp 5179 5198
imp 5199 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 5204 89
all 5205
imp 5206 89
imp 5207 1827
= 113 112
imp 5209 89
all 5210
imp 5211 89
= 1312 590
imp 1372 1859
imp 5214 89
imp 5215 89
imp 1214 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5212 5233
imp 5234 89
imp 5208 5235
imp 5236 89
imp 5207 1306
imp 1214 1381
imp 5239 89
imp 5240 89
imp 5213 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5212 5255
imp 5256 89
imp 5238 5257
imp 5258 89
= 637 127
imp 5260 89
all 5261
imp 5262 89
imp 5263 2254
= 128 127
imp 5265 89
all 5266
imp 5267 89
= 1590 597
imp 1348 2265
imp 5270 89
imp 5271 89
imp 5269 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5268 5286
imp 5287 89
imp 5264 5288
imp 5289 89
imp 5263 191
imp 1348 3385
imp 5292 89
imp 5293 89
imp 5269 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5268 5308
imp 5309 89
imp 5291 5310
imp 5311 89
imp 5312 3020
imp 5290 5313
= 1046 446
imp 5315 89
all 5316
imp 5317 89
imp 5318 1306
= 2510 446
imp 5320 89
all 5321
imp 5322 89
= 2515 765
imp 2540 1378
imp 5325 89
imp 5326 89
imp 1626 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5323 5344
imp 5345 89
imp 5319 5346
imp 5347 89
imp 5318 191
imp 2540 1272
imp 5350 89
imp 5351 89
imp 1626 5352
imp 5353 89
imp 5354 89
imp 5324 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5323 5369
imp 5370 89
imp 5349 5371
imp 5372 89
imp 5373 104
imp 5348 5374
all 5375
= 4131 112
imp 5377 89
all 5378
imp 5379 89
imp 5380 1306
= 113 590
imp 5382 89
all 5383
imp 5384 89
= 1312 798
imp 4165 1381
imp 5387 89
imp 5388 89
imp 5386 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5385 5403
imp 5404 89
imp 5381 5405
imp 5406 89
imp 5380 191
imp 4165 1406
imp 5409 89
imp 5410 89
imp 5386 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5385 5425
imp 5426 89
imp 5408 5427
imp 5428 89
imp 5429 104
imp 5407 5430
all 5431
all 5432
spec 1432 17 2425
spec 5433 17 5434
spec 5376 5 5435
spec 5314 51 5436
subst 2286 112 17 2425 2425
mp 5259 5437 5438
spec 1883 17 2425
mp 5237 5439 5440
refl 5
law 5442
subst 5203 5 51 5441 5443
imp 1744 191
imp 1678 5445
= 4131 17
imp 5447 89
all 5448
imp 5449 89
imp 5450 191
= 25 590
imp 5452 89
all 5453
imp 5454 89
= 1177 798
imp 4165 1275
imp 5457 89
imp 5458 89
imp 5456 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5455 5473
imp 5474 89
imp 5451 5475
imp 5476 89
imp 5477 191
imp 5450 5478
all 5479
spec 1300 112 2425
spec 5480 168 5481
spec 5446 1 5482
= 7 636
imp 5484 89
all 5485
imp 5486 89
= 1 127
refl 112
law 5489
subst 5488 112 17 2425 5490
spec 92 168 2425
subst 5487 17 112 5491 5492
mp 1888 5483 5493
mp 1954 5494 2425
subst 3021 1 0 5495 3030
subst 3569 0 1 5496 2648
subst 5202 51 5 5444 5497
refl 8
law 5499
subst 5201 8 51 5498 5500
imp 5487 1827
= 1684 127
imp 1720 1859
imp 5504 89
imp 5505 89
imp 1853 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 4357 5523
imp 5524 89
imp 5502 5525
imp 5526 89
= 380 193
refl 168
law 5529
subst 5528 17 112 5491 5530
spec 1883 168 2425
subst 5527 168 380 5531 5532
subst 5200 51 8 5501 5533
mp 2013 2425 5534
intro 5535
mp 4349 5178 5536
intro 5537
dne 5538
mp 2013 2425 5539
intro 5540
= 13 0
imp 1584 191
imp 1626 3385
imp 5544 89
imp 5545 89
imp 1591 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 1589 5560
imp 5561 89
imp 5543 5562
imp 5563 89
imp 5564 191
imp 1584 5565
spec 5480 17 5481
spec 5566 5 5567
mp 1305 5568 2425
mp 1402 5569 2425
subst 5203 5 0 5570 5443
= 2 0
= 113 380
imp 5573 89
all 5574
imp 5575 89
imp 710 4365
imp 1584 5577
= 4131 5
imp 5579 89
all 5580
imp 5581 89
imp 108 5582
imp 5450 5583
all 5584
spec 125 380 2425
spec 5585 17 5586
spec 5578 168 5587
mp 1305 5588 2425
spec 102 17 2425
mp 5576 5589 5590
mp 1888 5483 5591
mp 1954 5592 2425
subst 3021 1 0 5593 3030
add0 0
law 5595
subst 5572 0 1 5594 5596
subst 5542 0 5 5571 5597
subst 5201 8 0 5598 5500
= 1746 5
imp 5600 89
all 5601
imp 5602 89
imp 5603 1484
= 8 638
imp 5605 89
all 5606
imp 5607 89
= 1486 1222
imp 1787 1554
imp 5610 89
imp 5611 89
imp 5609 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5608 5626
imp 5627 89
imp 5604 5628
imp 5629 89
imp 5603 5630
spec 1577 380 2425
spec 5631 168 5632
= 1746 6
imp 5634 89
all 5635
imp 5636 89
imp 4365 5637
spec 175 380 2425
spec 5638 17 5639
mp 1305 5640 2425
mp 1959 5633 5641
subst 5200 0 8 5599 5642
mp 2013 2425 5643
intro 5644
mp 4347 5541 5645
intro 5646
dne 5647
intro 5648
intro 5649
gen 5650
gen 5651
gen 5652
gen 5653
mp 2019 4346 5654
intro 5655
= 169 17
imp 5657 89
all 5658
imp 5659 89
imp 5660 1827
= 25 17
imp 5662 89
all 5663
imp 5664 89
= 1177 446
imp 1249 1859
imp 5667 89
imp 5668 89
imp 1511 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5665 5686
imp 5687 89
imp 5661 5688
imp 5689 89
* 52 51
= 5691 1
= 2776 5
+ 17 0
= 5694 17
= 1854 5
imp 5696 5237
imp 917 5697
imp 1016 5698
imp 1016 5699
imp 5695 5700
+ 112 0
= 5702 112
= 637 1121
imp 5704 89
all 5705
imp 5706 89
+ 1126 127
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 1119 5716
imp 5717 89
imp 5718 89
imp 258 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5263 1827
imp 1650 1859
imp 5729 89
imp 5730 89
imp 1348 5731
imp 5732 89
imp 5733 89
imp 5269 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5268 5748
imp 5749 89
imp 5728 5750
imp 5751 89
imp 1855 5752
imp 917 5753
imp 5727 5754
imp 4029 5755
imp 5703 5756
all 5757
+ 127 0
= 5759 127
imp 5318 1827
imp 2540 1859
imp 5762 89
imp 5763 89
imp 1626 5764
imp 5765 89
imp 5766 89
imp 5324 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5323 5781
imp 5782 89
imp 5761 5783
imp 5784 89
imp 1855 5785
imp 917 5786
imp 1545 5787
imp 1853 5788
imp 5760 5789
all 5790
all 5791
= 4131 590
imp 5793 89
all 5794
imp 5795 89
imp 5796 1827
= 1030 590
imp 5798 89
all 5799
imp 5800 89
= 1035 798
imp 1112 1859
imp 5803 89
imp 5804 89
imp 4165 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5801 5822
imp 5823 89
imp 5797 5824
imp 5825 89
imp 1855 5826
imp 1146 5827
imp 1249 5828
imp 1511 5829
imp 5666 5830
all 5831
all 5832
all 5833
= 1023 597
imp 5835 89
all 5836
imp 5837 89
imp 5838 1028
= 4800 597
imp 5840 89
all 5841
imp 5842 89
= 4805 1036
imp 4830 1152
imp 5845 89
imp 5846 89
imp 1075 5847
imp 5848 89
imp 5849 89
imp 5844 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5843 5864
imp 5865 89
imp 5839 5866
imp 5867 89
imp 1251 5868
imp 1146 5869
imp 1372 5870
imp 1214 5871
imp 5213 5872
all 5873
all 5874
all 5875
all 5876
spec 4315 5 4316
spec 5877 51 5878
spec 5834 0 5879
spec 5792 1 5880
spec 5758 1 5881
spec 5701 51 5882
add0 5
law 5884
mp 5693 5883 5885
mp 847 5886 2425
mp 847 5887 2425
mp 312 5888 2425
* 5 51
* 5890 51
= 5891 1
= 5891 52
refl 5691
law 5894
subst 5893 52 1 4330 5895
subst 5892 52 1 4330 5896
mp 5692 5889 5897
mp 5690 2425 5898
intro 5899
gen 5900
mp 891 3970 5901
intro 5902
dne 5903
gen 5904
mp 1884 5656 5905
intro 5906
= 740 1224
imp 5908 89
all 5909
imp 5910 89
+ 1229 112
= 17 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
imp 5919 89
imp 1221 5920
imp 5921 89
imp 5922 89
imp 258 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
spec 892 127 2425
imp 4555 4379
imp 4525 4386
imp 5936 89
imp 5937 89
imp 4597 5938
imp 5939 89
imp 5940 89
imp 4562 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 4561 5955
imp 5956 89
imp 5935 5957
imp 5958 89
= 2296 0
imp 4722 5960
* 59 2895
= 5962 17
imp 5963 89
imp 1146 5964
imp 5965 89
imp 5966 89
imp 4693 5967
imp 5968 89
imp 5969 89
imp 4764 5970
imp 5971 89
imp 5972 89
imp 4728 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 4727 5987
imp 5988 89
imp 5961 5989
imp 5990 89
imp 4918 3632
* 59 2919
= 5993 17
imp 5994 89
imp 1146 5995
imp 5996 89
imp 5997 89
imp 4889 5998
imp 5999 89
imp 6000 89
imp 4960 6001
imp 6002 89
imp 6003 89
imp 4924 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 4923 6018
imp 6019 89
imp 5992 6020
imp 6021 89
* 638 1
* 1120 6023
* 6024 1486
* 1022 17
= 6025 6026
* 1222 112
s 6028
+ 6029 1
= 6030 3680
imp 6031 89
all 6032
imp 6033 89
+ 3685 6028
= 17 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6034 6040
imp 6041 89
imp 6042 89
imp 3677 6043
imp 6044 89
imp 6045 89
imp 258 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
* 1187 127
s 6055
+ 6056 1
= 6057 1905
imp 6058 89
all 6059
imp 6060 89
+ 1910 6055
= 17 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 6069 89
imp 1902 6070
imp 6071 89
imp 6072 89
imp 258 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
* 1321 446
s 6082
+ 6083 1
= 6084 1695
imp 6085 89
all 6086
imp 6087 89
+ 1700 6082
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 1692 6097
imp 6098 89
imp 6099 89
imp 258 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
+ 848 638
= 6109 1022
+ 1022 848
= 6111 1222
* 1599 590
s 6113
+ 6114 1
= 6115 1762
imp 6116 89
all 6117
imp 6118 89
+ 1767 6113
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 1759 6128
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
= 740 1905
imp 6140 89
all 6141
imp 6142 89
+ 1910 112
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 6151 89
imp 1902 6152
imp 6153 89
imp 6154 89
imp 258 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
* 6026 1
* 6164 1788
= 6165 6028
= 5089 1222
imp 6167 89
all 6168
imp 6169 89
= 1788 0
imp 6170 6171
= 4238 1187
imp 6173 89
all 6174
imp 6175 89
+ 1599 112
= 6177 1085
= 637 4935
imp 6179 89
all 6180
imp 6181 89
+ 4940 127
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 4932 6191
imp 6192 89
imp 6193 89
imp 258 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
+ 798 765
* 59 6203
= 6204 17
imp 6205 89
imp 1146 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 5135 6212
imp 6213 89
imp 6214 89
imp 6178 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6176 6229
imp 6230 89
imp 6172 6231
imp 6232 89
imp 6166 6233
imp 6163 6234
imp 6108 6235
imp 6139 6236
imp 6112 6237
+ 1222 1022
= 6239 1187
* 1085 597
s 6241
+ 6242 1
= 6243 4572
imp 6244 89
all 6245
imp 6246 89
+ 4577 6241
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 89
imp 4569 6256
imp 6257 89
imp 6258 89
imp 258 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
= 740 1695
imp 6268 89
all 6269
imp 6270 89
+ 1700 112
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 89
imp 1692 6280
imp 6281 89
imp 6282 89
imp 258 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
= 4381 6055
+ 1693 1
= 6293 1187
imp 6294 89
all 6295
imp 6296 89
= 2872 0
imp 6297 6298
= 4991 1321
imp 6300 89
all 6301
imp 6302 89
+ 1085 112
= 6304 1048
v n18
s 6306
= 169 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 297
all 6312
all 6313
s 4925
* 6315 5
s 6316
= 1046 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 446
= 17 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
imp 6330 89
imp 6314 6331
imp 6332 89
imp 6333 89
imp 258 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
= 637 5110
imp 6343 89
all 6344
imp 6345 89
+ 5115 127
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
imp 6354 89
imp 5107 6355
imp 6356 89
imp 6357 89
imp 258 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
+ 1036 798
* 59 6367
= 6368 17
imp 6369 89
imp 1146 6370
imp 6371 89
imp 6372 89
imp 6366 6373
imp 6374 89
imp 6375 89
imp 6342 6376
imp 6377 89
imp 6378 89
imp 6305 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6303 6393
imp 6394 89
imp 6299 6395
imp 6396 89
imp 6292 6397
imp 6291 6398
imp 4525 6399
imp 6267 6400
imp 6240 6401
all 6402
+ 1187 1222
= 6404 1321
= 740 1762
imp 6406 89
all 6407
imp 6408 89
+ 1767 112
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 1759 6418
imp 6419 89
imp 6420 89
imp 258 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
+ 1760 1
= 6430 1321
imp 6431 89
all 6432
imp 6433 89
= 2895 0
imp 6434 6435
+ 1321 1
= 6437 1599
imp 6438 89
all 6439
imp 6440 89
+ 1048 112
= 6442 4257
v n19
s 6444
= 169 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 297
all 6450
all 6451
s 5100
* 6453 5
s 6454
= 1046 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 446
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
imp 6468 89
imp 6452 6469
imp 6470 89
imp 6471 89
imp 258 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
= 637 6317
imp 6481 89
all 6482
imp 6483 89
+ 6322 127
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 6314 6493
imp 6494 89
imp 6495 89
imp 258 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
+ 1179 1036
* 59 6505
= 6506 17
imp 6507 89
imp 1146 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6513 89
imp 6480 6514
imp 6515 89
imp 6516 89
imp 6443 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6441 6531
imp 6532 89
imp 6436 6533
imp 6534 89
imp 5963 6535
imp 6429 6536
imp 4693 6537
imp 4764 6538
imp 6405 6539
all 6540
all 6541
+ 4570 1
= 6543 1599
imp 6544 89
all 6545
imp 6546 89
= 2919 0
imp 6547 6548
+ 1599 1
= 6550 1085
imp 6551 89
all 6552
imp 6553 89
+ 4257 112
= 6555 4729
v n20
s 6557
= 169 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 297
all 6563
all 6564
s 6307
* 6566 5
s 6567
= 1046 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 446
= 17 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
imp 6581 89
imp 6565 6582
imp 6583 89
imp 6584 89
imp 258 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
= 637 6455
imp 6594 89
all 6595
imp 6596 89
+ 6460 127
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 6452 6606
imp 6607 89
imp 6608 89
imp 258 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
+ 1084 1179
* 59 6618
= 6619 17
imp 6620 89
imp 1146 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
imp 6626 89
imp 6593 6627
imp 6628 89
imp 6629 89
imp 6556 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6554 6644
imp 6645 89
imp 6549 6646
imp 6647 89
imp 5994 6648
imp 1146 6649
imp 4889 6650
imp 4960 6651
imp 4924 6652
all 6653
all 6654
all 6655
+ 4737 1
= 6657 1085
imp 6658 89
all 6659
imp 6660 89
imp 6661 1028
+ 1085 1
= 6663 1048
imp 6664 89
all 6665
imp 6666 89
+ 4729 112
= 6668 4925
v n21
s 6670
= 169 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 297
all 6676
all 6677
s 6445
* 6679 5
s 6680
= 1046 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 446
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 89
imp 6678 6695
imp 6696 89
imp 6697 89
imp 258 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
= 637 6568
imp 6707 89
all 6708
imp 6709 89
+ 6573 127
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 89
imp 6565 6719
imp 6720 89
imp 6721 89
imp 258 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 1152
imp 6731 89
imp 6732 89
imp 6706 6733
imp 6734 89
imp 6735 89
imp 6669 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6667 6750
imp 6751 89
imp 6662 6752
imp 6753 89
imp 1251 6754
imp 1146 6755
imp 6202 6756
imp 5135 6757
imp 6178 6758
all 6759
all 6760
all 6761
all 6762
= 1177 1048
+ 4933 1
= 6765 590
imp 6766 89
all 6767
imp 6768 89
imp 6769 1028
= 1030 4257
imp 6771 89
all 6772
imp 6773 89
= 1035 5100
v n22
s 6776
= 169 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 297
all 6782
all 6783
s 6558
* 6785 5
s 6786
= 1046 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 446
= 17 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
imp 6800 89
imp 6784 6801
imp 6802 89
imp 6803 89
imp 258 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 1155
imp 6813 89
imp 6814 89
imp 6775 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6774 6829
imp 6830 89
imp 6770 6831
imp 6832 89
imp 1251 6833
imp 1146 6834
imp 1249 6835
imp 6342 6836
imp 6764 6837
all 6838
all 6839
all 6840
all 6841
all 6842
spec 1444 1022 2425
spec 6843 848 6844
spec 6763 1486 6845
spec 6656 638 6846
spec 6542 6026 6847
spec 6403 1120 6848
spec 6238 6023 6849
= 6111 1
+ 848 446
s 6852
+ 1022 590
s 6854
= 6855 193
refl 6853
law 6857
subst 6856 6852 597 2425 6858
+ 446 590
+ 51 6860
+ 51 6861
= 1 6855
= 6855 1
+ 6861 51
+ 590 597
+ 51 6866
+ 6867 51
= 6868 1
+ 6860 51
+ 51 6870
+ 6866 51
+ 51 6872
= 6873 313
= 6872 1
+ 51 590
+ 446 6876
+ 590 313
+ 51 1030
= 6878 6879
+ 597 8
+ 5 4800
= 6881 6882
all 6883
spec 34 446 2425
spec 6884 51 6885
spec 6880 590 6886
+ 446 2363
+ 590 3185
= 6889 1030
+ 1 597
= 4800 6891
spec 15 590 2425
spec 6892 51 6893
refl 6888
law 6895
subst 6890 2363 6876 6894 6896
+ 6866 1
+ 590 4800
= 6898 6899
+ 597 5
+ 6901 1
= 6902 6881
all 6903
spec 23 446 2425
spec 6904 590 6905
spec 6900 51 6906
subst 6875 6888 6877 6897 6907
subst 6875 6877 6861 6887 6908
refl 6871
law 6910
subst 6874 6870 6861 6909 6911
+ 6867 1
+ 51 6898
= 6913 6914
spec 2637 6860 2638
spec 6915 51 6916
subst 6869 6871 6862 6912 6917
s 6861
= 1 6868
+ 6861 0
s 6921
+ 6867 0
s 6923
= 6924 193
add0 6861
law 6926
refl 6922
law 6928
subst 6925 6921 6861 6927 6929
addS 6861 0
law 6931
subst 6869 6922 6919 6930 6932
refl 6865
law 6934
subst 6920 6865 6919 6933 6935
= 6854 1
+ 6876 446
+ 51 597
+ 6939 590
= 6940 1
+ 51 2872
+ 51 2895
= 6943 313
spec 6892 446 6893
refl 6942
law 6946
subst 6944 2872 6860 6945 6947
+ 6939 1
+ 51 4800
= 6949 6950
spec 2637 590 2638
spec 6951 446 6952
subst 6941 6942 6861 6948 6953
+ 1 590
= 6854 6955
= 1022 1
= 1 3185
= 3185 1
+ 590 0
s 6960
+ 597 0
s 6962
= 6963 193
add0 590
law 6965
refl 6961
law 6967
subst 6964 6960 590 6966 6968
addS 590 0
law 6970
subst 6959 6961 848 6969 6971
refl 2363
law 6973
subst 6958 2363 848 6972 6974
subst 6957 2363 6876 6894 6975
refl 6852
law 6977
subst 6956 848 6876 6976 6978
subst 6937 6938 6861 6954 6979
subst 6856 6852 6861 6980 6858
subst 6864 6919 6865 6936 6981
subst 6864 6865 6862 6918 6982
subst 6863 6853 6862 6983 6858
+ 51 446
+ 6876 6985
+ 6939 6876
= 6987 1
+ 590 6985
+ 51 6989
+ 597 6876
+ 51 6991
= 6992 313
= 6991 1
+ 597 313
= 6995 6950
+ 765 8
+ 765 1
+ 5 6998
= 6997 6999
all 7000
spec 34 590 2425
spec 7001 51 7002
spec 6996 446 7003
subst 6994 6942 6861 6948 7004
refl 6990
law 7006
subst 6993 6989 6861 7005 7007
spec 6951 6985 6952
subst 6988 6990 6862 7008 7009
+ 6876 638
+ 6939 848
= 7012 6949
= 848 1
= 1030 6955
spec 15 446 2425
spec 7015 51 7016
= 1 2363
= 2363 1
+ 446 0
s 7020
= 6961 193
add0 446
law 7023
refl 7021
law 7025
subst 7022 7020 446 7024 7026
addS 446 0
law 7028
subst 7019 7021 638 7027 7029
refl 2154
law 7031
subst 7018 2154 638 7030 7032
subst 7014 2154 6985 7017 7033
refl 7011
law 7035
subst 7013 638 6985 7034 7036
+ 1 848
= 6111 7038
refl 6109
law 7040
subst 7039 848 6876 6976 7041
subst 6851 7011 6986 7037 7042
subst 6851 6986 6862 7010 7043
subst 6851 6862 6853 6984 7044
subst 6851 6853 1022 6859 7045
mp 6110 6850 7046
= 740 1601
imp 7048 89
all 7049
imp 7050 89
+ 1606 112
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7051 7057
imp 7058 89
imp 7059 89
imp 1598 7060
imp 7061 89
imp 7062 89
imp 258 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
* 1599 112
s 7072
+ 7073 1
= 7074 1762
imp 7075 89
all 7076
imp 7077 89
+ 1767 7072
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 1759 7087
imp 7088 89
imp 7089 89
imp 258 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7071 7098
spec 888 597 2425
spec 7099 17 7100
mp 1348 7101 2425
mp 6108 7047 7102
= 740 1323
imp 7104 89
all 7105
imp 7106 89
+ 1328 112
= 17 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
imp 7115 89
imp 1320 7116
imp 7117 89
imp 7118 89
imp 258 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
* 1321 112
s 7128
+ 7129 1
= 7130 1695
imp 7131 89
all 7132
imp 7133 89
+ 1700 7128
= 17 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 89
imp 1692 7143
imp 7144 89
imp 7145 89
imp 258 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7127 7154
spec 888 590 2425
spec 7155 5 7156
mp 1372 7157 2425
mp 6081 7103 7158
= 740 1189
imp 7160 89
all 7161
imp 7162 89
+ 1194 112
= 17 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
imp 7171 89
imp 1186 7172
imp 7173 89
imp 7174 89
imp 258 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
* 1187 112
s 7184
+ 7185 1
= 7186 1905
imp 7187 89
all 7188
imp 7189 89
+ 1910 7184
= 17 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7190 7196
imp 7197 89
imp 7198 89
imp 1902 7199
imp 7200 89
imp 7201 89
imp 258 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7183 7210
spec 888 446 2425
spec 7211 1 7212
mp 5931 7213 2425
mp 6054 7159 7214
* 6026 1120
* 7216 1788
= 7217 1
* 5 6023
* 7219 127
* 848 7220
* 1120 1
* 7222 112
* 638 7223
+ 7221 7224
* 17 1120
* 7226 446
* 1022 7227
* 6026 5
* 7229 127
* 848 7230
+ 7228 7231
= 7232 1
* 848 17
* 638 17
+ 7234 7235
* 1022 112
* 848 112
+ 7237 7238
* 193 112
= 7239 7240
= 1 765
= 1 6854
subst 7243 6852 597 2425 6978
refl 597
law 7245
subst 7242 597 6852 7244 7246
= 7239 1
* 17 446
* 17 590
+ 7249 7250
+ 17 7251
+ 17 7252
* 6853 17
* 6855 112
= 1 7255
= 7255 1
* 6862 17
+ 51 6867
* 7259 112
= 7260 1
* 51 17
* 6861 17
+ 7262 7263
* 51 112
* 6867 112
+ 7265 7266
= 7267 1
+ 17 7263
+ 112 7266
= 7270 113
= 7266 1
* 6860 17
+ 7262 7273
* 6866 112
+ 7265 7275
= 7276 1
+ 17 7273
+ 112 7275
= 7279 113
= 7275 1
* 446 17
* 590 17
+ 7282 7283
* 590 112
* 597 112
+ 7285 7286
= 7287 1
+ 7249 7283
* 112 590
+ 7290 7286
+ 7290 1
= 7291 7292
* 597 1
* 1 597
= 7294 7295
spec 66 590 2425
spec 7296 17 7297
refl 7289
law 7299
subst 7293 7283 7250 7298 7300
+ 1 7286
= 7287 7302
* 590 1
* 1 590
= 7304 7305
spec 66 446 2425
spec 7306 17 7307
refl 7284
law 7309
subst 7303 7282 7249 7308 7310
subst 7288 7289 7251 7301 7311
* 6866 1
+ 7304 7294
= 7313 7314
* 6901 1
+ 7294 59
= 7316 7317
all 7318
spec 80 446 2425
spec 7319 590 7320
spec 7315 17 7321
subst 7281 7284 7251 7312 7322
refl 7278
law 7324
subst 7280 7273 7251 7323 7325
+ 1 7275
= 7276 7327
spec 56 17 2425
refl 7274
law 7330
subst 7328 7262 17 7329 7331
subst 7277 7278 7252 7326 7332
* 6867 1
+ 55 7313
= 7334 7335
* 2625 1
+ 55 59
= 7337 7338
all 7339
spec 80 51 2425
spec 7340 6860 7341
spec 7336 17 7342
subst 7272 7274 7252 7333 7343
refl 7269
law 7345
subst 7271 7263 7252 7344 7346
+ 1 7266
= 7267 7348
refl 7264
law 7350
subst 7349 7262 17 7329 7351
subst 7268 7269 7253 7347 7352
* 7259 1
+ 55 7334
= 7354 7355
spec 7340 6861 7341
spec 7356 17 7357
subst 7261 7264 7253 7353 7358
* 1 112
= 7255 7360
refl 7254
law 7362
subst 7361 6853 6862 6983 7363
subst 7257 7258 7253 7359 7364
subst 7256 7254 7253 7365 7363
+ 17 7250
+ 17 7249
+ 7367 7368
* 112 597
+ 112 7370
+ 112 7290
+ 7371 7372
= 7373 1
+ 7250 7368
+ 17 7375
+ 7370 7372
+ 112 7377
= 7378 113
= 7377 1
+ 7250 7249
+ 17 7381
+ 7370 7290
+ 112 7383
= 7384 113
+ 7370 1
+ 1 7370
= 7386 7387
spec 15 7250 2425
spec 7388 7249 7389
refl 7382
law 7391
subst 7385 7381 7251 7390 7392
+ 7370 113
+ 112 7386
= 7394 7395
* 127 765
+ 7397 8
+ 7397 1
+ 5 7399
= 7398 7400
all 7401
spec 34 7250 2425
spec 7402 17 7403
spec 7396 7249 7404
subst 7380 7382 7252 7393 7405
refl 7376
law 7407
subst 7379 7375 7252 7406 7408
+ 7371 1
= 7410 7395
+ 127 5
+ 7412 1
+ 127 8
= 7413 7414
all 7415
spec 23 17 2425
spec 7416 7250 7417
spec 7411 7368 7418
subst 7374 7376 7253 7409 7419
+ 7367 7235
+ 7371 7238
= 7422 7410
= 7238 1
* 6985 17
* 6876 112
= 7426 1
+ 7262 7282
+ 7265 7285
= 7429 1
+ 17 7282
+ 112 7285
= 7432 113
refl 7431
law 7434
subst 7433 7282 7249 7308 7435
+ 1 7285
= 7429 7437
refl 7428
law 7439
subst 7438 7262 17 7329 7440
subst 7430 7431 7368 7436 7441
* 6876 1
+ 55 7304
= 7443 7444
spec 7340 446 7341
spec 7445 17 7446
subst 7427 7428 7368 7442 7447
= 7238 7360
refl 7235
law 7450
subst 7449 638 6985 7034 7451
subst 7424 7425 7368 7448 7452
refl 7421
law 7454
subst 7423 7235 7368 7453 7455
+ 1 7238
= 7239 7457
= 7237 1
* 6876 17
* 6939 112
= 7461 1
+ 7262 7283
+ 7265 7286
= 7464 1
+ 17 7283
+ 112 7286
= 7467 113
refl 7466
law 7469
subst 7468 7283 7250 7298 7470
= 7464 7302
refl 7463
law 7473
subst 7472 7262 17 7329 7474
subst 7465 7466 7367 7471 7475
* 6939 1
+ 55 7294
= 7477 7478
spec 7340 590 7341
spec 7479 17 7480
subst 7462 7463 7367 7476 7481
= 7237 7360
refl 7234
law 7484
subst 7483 848 6876 6976 7485
subst 7459 7460 7367 7482 7486
refl 7236
law 7488
subst 7458 7234 7367 7487 7489
subst 7248 7421 7369 7456 7490
subst 7248 7369 7253 7420 7491
subst 7248 7253 7254 7366 7492
subst 7241 6852 597 7247 7493
* 1022 1
+ 7495 7231
= 7496 7239
= 1 7227
+ 590 638
= 7499 597
imp 4798 1028
imp 4284 5847
imp 7502 89
imp 7503 89
imp 4806 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 4804 7518
imp 7519 89
imp 7501 7520
imp 7521 89
= 4991 765
imp 7523 89
all 7524
imp 7525 89
= 446 0
imp 7526 7527
= 6998 798
imp 7529 89
all 7530
imp 7531 89
+ 1179 112
= 7533 1084
= 637 4259
imp 7535 89
all 7536
imp 7537 89
+ 4264 127
= 17 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 7546 89
imp 4256 7547
imp 7548 89
imp 7549 89
imp 258 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
* 59 798
= 7559 17
imp 7560 89
imp 1146 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 7566 89
imp 5036 7567
imp 7568 89
imp 7569 89
imp 7534 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7532 7584
imp 7585 89
imp 7528 7586
imp 7587 89
+ 597 848
= 7589 765
= 4131 1601
imp 7591 89
all 7592
imp 7593 89
+ 1606 590
= 17 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 89
imp 1598 7603
imp 7604 89
imp 7605 89
imp 258 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
* 70 446
= 7615 112
imp 6163 7616
imp 1348 7617
imp 7614 7618
imp 7590 7619
imp 7588 7620
= 6437 798
imp 7622 89
all 7623
imp 7624 89
= 590 0
imp 7625 7626
+ 798 1
= 7628 1036
imp 7629 89
all 7630
imp 7631 89
+ 1084 112
= 7633 1047
= 169 6306
imp 7635 89
all 7636
imp 7637 89
imp 7638 297
all 7639
all 7640
* 4925 5
s 7642
= 1046 7643
imp 7644 89
all 7645
imp 7646 89
* 1 7643
+ 7648 446
= 17 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7647 7654
imp 7655 89
imp 7656 89
imp 7641 7657
imp 7658 89
imp 7659 89
imp 258 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
= 637 5011
imp 7669 89
all 7670
imp 7671 89
+ 5016 127
= 17 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
imp 7680 89
imp 5009 7681
imp 7682 89
imp 7683 89
imp 258 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
* 59 1036
= 7693 17
imp 7694 89
imp 1146 7695
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 89
imp 7668 7701
imp 7702 89
imp 7703 89
imp 7634 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7632 7718
imp 7719 89
imp 7627 7720
imp 7721 89
+ 765 1022
= 7723 798
= 1023 1087
imp 7725 89
all 7726
imp 7727 89
+ 1092 597
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7728 7734
imp 7735 89
imp 7736 89
imp 1083 7737
imp 7738 89
imp 7739 89
imp 258 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
= 2257 127
imp 6291 7749
imp 2540 7750
imp 7748 7751
imp 7724 7752
imp 7722 7753
all 7754
= 6550 1036
imp 7756 89
all 7757
imp 7758 89
= 597 0
imp 7759 7760
+ 1036 1
= 7762 1179
imp 7763 89
all 7764
imp 7765 89
+ 1047 112
= 7767 1076
= 169 6444
imp 7769 89
all 7770
imp 7771 89
imp 7772 297
all 7773
all 7774
* 5100 5
s 7776
= 1046 7777
imp 7778 89
all 7779
imp 7780 89
* 1 7777
+ 7782 446
= 17 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7781 7788
imp 7789 89
imp 7790 89
imp 7775 7791
imp 7792 89
imp 7793 89
imp 258 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
= 637 7643
imp 7803 89
all 7804
imp 7805 89
+ 7648 127
= 17 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
imp 7641 7815
imp 7816 89
imp 7817 89
imp 258 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
* 59 1179
= 7827 17
imp 7828 89
imp 1146 7829
imp 7830 89
imp 7831 89
imp 7826 7832
imp 7833 89
imp 7834 89
imp 7802 7835
imp 7836 89
imp 7837 89
imp 7768 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7766 7852
imp 7853 89
imp 7761 7854
imp 7855 89
+ 798 1222
= 7857 1036
imp 6429 2837
imp 1112 7859
imp 1075 7860
imp 7858 7861
imp 7856 7862
all 7863
all 7864
= 6663 1179
imp 7866 89
all 7867
imp 7868 89
= 765 0
imp 7869 7870
+ 1179 1
= 7872 1084
imp 7873 89
all 7874
imp 7875 89
+ 1076 112
= 7877 1038
= 169 6557
imp 7879 89
all 7880
imp 7881 89
imp 7882 297
all 7883
all 7884
* 6307 5
s 7886
= 1046 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 446
= 17 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
imp 7900 89
imp 7885 7901
imp 7902 89
imp 7903 89
imp 258 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
= 637 7777
imp 7913 89
all 7914
imp 7915 89
+ 7782 127
= 17 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7916 7922
imp 7923 89
imp 7924 89
imp 7775 7925
imp 7926 89
imp 7927 89
imp 258 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
* 59 1084
= 7937 17
imp 7938 89
imp 1146 7939
imp 7940 89
imp 7941 89
imp 7936 7942
imp 7943 89
imp 7944 89
imp 7912 7945
imp 7946 89
imp 7947 89
imp 7878 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7876 7962
imp 7963 89
imp 7871 7964
imp 7965 89
imp 1146 1148
imp 4830 7967
imp 4284 7968
imp 4806 7969
imp 7966 7970
all 7971
all 7972
all 7973
+ 1048 1
= 7975 1084
imp 7976 89
all 7977
imp 7978 89
imp 7979 1028
+ 1084 1
= 7981 1047
imp 7982 89
all 7983
imp 7984 89
+ 1038 112
= 7986 4249
= 169 6670
imp 7988 89
all 7989
imp 7990 89
imp 7991 297
all 7992
all 7993
* 6445 5
s 7995
= 1046 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 446
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
imp 8009 89
imp 7994 8010
imp 8011 89
imp 8012 89
imp 258 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
= 637 7887
imp 8022 89
all 8023
imp 8024 89
+ 7892 127
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8033 89
imp 7885 8034
imp 8035 89
imp 8036 89
imp 258 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 1152
imp 8046 89
imp 8047 89
imp 8021 8048
imp 8049 89
imp 8050 89
imp 7987 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 7985 8065
imp 8066 89
imp 7980 8067
imp 8068 89
imp 7558 1252
imp 5036 8070
imp 7534 8071
imp 8069 8072
all 8073
all 8074
all 8075
all 8076
+ 4257 1
= 8078 590
imp 8079 89
all 8080
imp 8081 89
imp 8082 1028
= 1030 1076
imp 8084 89
all 8085
imp 8086 89
= 1035 5002
= 169 6776
imp 8089 89
all 8090
imp 8091 89
imp 8092 297
all 8093
all 8094
* 6558 5
s 8096
= 1046 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 446
= 17 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
imp 8110 89
imp 8095 8111
imp 8112 89
imp 8113 89
imp 258 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 1155
imp 8123 89
imp 8124 89
imp 8088 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8087 8139
imp 8140 89
imp 8083 8141
imp 8142 89
= 1177 1047
imp 7668 1253
imp 8144 8145
imp 8143 8146
all 8147
all 8148
all 8149
all 8150
all 8151
spec 1262 597 2425
spec 8152 590 8153
spec 8077 127 8154
spec 7974 638 8155
spec 7865 17 8156
spec 7755 5 8157
spec 7621 6023 8158
mp 7522 8159 2425
= 7589 1
subst 7243 6852 6861 6980 6978
= 7589 4800
refl 7499
law 8164
subst 8163 638 6985 7034 8165
subst 8161 6989 6861 7005 8166
subst 8161 6861 6852 8162 8167
subst 8161 6852 597 2425 8168
mp 7500 8160 8169
mp 1348 8170 2425
mp 1372 8171 2425
mp 6054 8172 7214
refl 7220
law 8174
subst 7498 7220 17 8173 8175
* 848 1
+ 7237 8177
= 8178 7239
= 1 7230
= 6852 597
imp 4858 2834
imp 4889 2841
imp 8183 89
imp 8184 89
imp 4284 8185
imp 8186 89
imp 8187 89
imp 4865 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 4863 8202
imp 8203 89
imp 8182 8204
imp 8205 89
= 4991 1222
imp 8207 89
all 8208
imp 8209 89
imp 8210 1028
= 4238 798
imp 8212 89
all 8213
imp 8214 89
= 6177 1084
imp 6202 1152
imp 8217 89
imp 8218 89
imp 5036 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8215 8236
imp 8237 89
imp 8211 8238
imp 8239 89
= 6854 765
* 6164 127
= 8242 112
imp 7183 8243
imp 6108 8244
imp 7614 8245
imp 8241 8246
imp 8240 8247
= 6437 1187
imp 8249 89
all 8250
imp 8251 89
imp 8252 7527
= 4991 1036
imp 8254 89
all 8255
imp 8256 89
= 6304 1047
imp 6366 7564
imp 8259 89
imp 8260 89
imp 7668 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8257 8278
imp 8279 89
imp 8253 8280
imp 8281 89
+ 1222 597
= 8283 798
= 1373 127
imp 7127 8285
imp 4525 8286
imp 7748 8287
imp 8284 8288
imp 8282 8289
all 8290
= 6550 1321
imp 8292 89
all 8293
imp 8294 89
imp 8295 7626
= 6437 1179
imp 8297 89
all 8298
imp 8299 89
= 6442 1076
imp 6504 7698
imp 8302 89
imp 8303 89
imp 7802 8304
imp 8305 89
imp 8306 89
imp 8301 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8300 8321
imp 8322 89
imp 8296 8323
imp 8324 89
+ 1187 765
= 8326 1036
imp 7071 2258
imp 4693 8328
imp 1075 8329
imp 8327 8330
imp 8325 8331
all 8332
all 8333
= 6663 1599
imp 8335 89
all 8336
imp 8337 89
imp 8338 7760
= 6550 1084
imp 8340 89
all 8341
imp 8342 89
= 6555 1038
imp 6617 7832
imp 8345 89
imp 8346 89
imp 7912 8347
imp 8348 89
imp 8349 89
imp 8344 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8343 8364
imp 8365 89
imp 8339 8366
imp 8367 89
imp 1146 2837
imp 4889 8369
imp 4284 8370
imp 4865 8371
imp 8368 8372
all 8373
all 8374
all 8375
= 7975 1085
imp 8377 89
all 8378
imp 8379 89
imp 8380 1028
= 6663 1047
imp 8382 89
all 8383
imp 8384 89
= 6668 4249
imp 8021 6733
imp 8387 89
imp 8388 89
imp 8386 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8385 8403
imp 8404 89
imp 8381 8405
imp 8406 89
imp 6202 1252
imp 5036 8408
imp 8216 8409
imp 8407 8410
all 8411
all 8412
all 8413
all 8414
spec 8152 848 8153
spec 8415 112 8416
spec 8376 446 8417
spec 8334 17 8418
spec 8291 1120 8419
spec 8248 1 8420
mp 8206 8421 2425
mp 8181 8422 2425
mp 1348 8423 2425
mp 6081 8424 7158
mp 5931 8425 2425
refl 7223
law 8427
subst 8180 7223 17 8426 8428
subst 8179 17 7223 8429 7489
subst 7497 17 7220 8176 8430
subst 7233 7236 6026 7494 8431
* 5 112
* 1 8433
* 112 446
* 5 8435
* 1 8436
* 446 590
* 112 8438
* 5 8439
* 1 8440
* 5 7290
* 1 8442
* 5 127
* 1 8444
* 127 446
* 5 8446
* 1 8447
* 127 8438
* 5 8449
* 1 8450
* 127 590
* 5 8452
* 1 8453
+ 8451 8454
+ 8448 8455
+ 8445 8456
+ 8443 8457
+ 8441 8458
+ 8437 8459
+ 8434 8460
= 1 7232
+ 8441 8443
+ 8437 8463
+ 8434 8464
+ 8457 8465
* 5 7249
* 17 8438
* 5 8468
* 590 597
* 446 8470
* 17 8471
* 5 8472
* 446 597
* 17 8474
* 5 8475
+ 8473 8476
+ 8469 8477
+ 8467 8478
* 17 127
* 5 8480
* 17 8452
* 5 8482
* 127 8470
* 17 8484
* 5 8485
* 127 597
* 17 8487
* 5 8488
+ 8486 8489
+ 8483 8490
+ 8481 8491
+ 8479 8492
= 8493 1
+ 8443 8456
+ 8441 8495
+ 8437 8496
+ 8434 8497
+ 8445 8498
+ 8489 8478
+ 8486 8500
+ 8483 8501
+ 8481 8502
+ 8467 8503
= 8504 1
+ 8445 8497
+ 8434 8506
+ 8467 8502
+ 8481 8508
+ 8481 1
= 8509 8510
= 8508 1
+ 8445 8496
+ 8437 8513
+ 8467 8501
+ 8483 8515
+ 8483 1
= 8516 8517
= 8515 1
+ 8445 8495
+ 8441 8520
+ 8467 8500
+ 8486 8522
+ 8486 1
= 8523 8524
+ 8489 1
+ 8467 8526
+ 8467 1
+ 8489 8528
= 8527 8529
* 17 7290
+ 8531 8
+ 8531 1
+ 5 8533
= 8532 8534
all 8535
spec 34 8445 2425
spec 8536 8443 8537
spec 8530 8456 8538
refl 8521
law 8540
subst 8525 8520 8458 8539 8541
+ 8467 8524
+ 8486 8528
= 8543 8544
spec 8536 8441 8537
spec 8545 8495 8546
subst 8519 8521 8459 8542 8547
refl 8514
law 8549
subst 8518 8513 8459 8548 8550
+ 8467 8517
+ 8483 8528
= 8552 8553
spec 8536 8437 8537
spec 8554 8496 8555
subst 8512 8514 8460 8551 8556
refl 8507
law 8558
subst 8511 8506 8460 8557 8559
+ 8467 8510
+ 8481 8528
= 8561 8562
spec 8536 8434 8537
spec 8563 8497 8564
subst 8505 8507 8461 8560 8565
+ 8456 8465
+ 8445 8567
+ 8478 8492
+ 8467 8569
= 8570 8528
= 8569 1
+ 8443 8455
+ 8441 8573
+ 8437 8574
+ 8434 8575
+ 8448 8576
+ 8489 8477
+ 8486 8578
+ 8483 8579
+ 8481 8580
+ 8469 8581
= 8582 1
+ 8448 8575
+ 8434 8584
+ 8469 8580
+ 8481 8586
= 8587 8510
= 8586 1
+ 8448 8574
+ 8437 8590
+ 8469 8579
+ 8483 8592
= 8593 8517
= 8592 1
+ 8448 8573
+ 8441 8596
+ 8469 8578
+ 8486 8598
= 8599 8524
+ 8469 8526
+ 8469 1
+ 8489 8602
= 8601 8603
* 112 8470
* 17 8605
+ 8606 8
+ 8606 1
+ 5 8608
= 8607 8609
all 8610
spec 34 8448 2425
spec 8611 8443 8612
spec 8604 8455 8613
refl 8597
law 8615
subst 8600 8596 8495 8614 8616
+ 8469 8524
+ 8486 8602
= 8618 8619
spec 8611 8441 8612
spec 8620 8573 8621
subst 8595 8597 8496 8617 8622
refl 8591
law 8624
subst 8594 8590 8496 8623 8625
+ 8469 8517
+ 8483 8602
= 8627 8628
spec 8611 8437 8612
spec 8629 8574 8630
subst 8589 8591 8497 8626 8631
refl 8585
law 8633
subst 8588 8584 8497 8632 8634
+ 8469 8510
+ 8481 8602
= 8636 8637
spec 8611 8434 8612
spec 8638 8575 8639
subst 8583 8585 8498 8635 8640
+ 8455 8465
+ 8448 8642
+ 8477 8492
+ 8469 8644
= 8645 8602
= 8644 1
+ 8443 8454
+ 8441 8648
+ 8437 8649
+ 8434 8650
+ 8451 8651
+ 8489 8476
+ 8486 8653
+ 8483 8654
+ 8481 8655
+ 8473 8656
= 8657 1
+ 8451 8650
+ 8434 8659
+ 8473 8655
+ 8481 8661
= 8662 8510
= 8661 1
+ 8451 8649
+ 8437 8665
+ 8473 8654
+ 8483 8667
= 8668 8517
= 8667 1
+ 8451 8648
+ 8441 8671
+ 8473 8653
+ 8486 8673
= 8674 8524
+ 8473 8526
+ 8473 1
+ 8489 8677
= 8676 8678
* 597 765
* 590 8680
* 112 8681
* 17 8682
+ 8683 8
+ 8683 1
+ 5 8685
= 8684 8686
all 8687
spec 34 8451 2425
spec 8688 8443 8689
spec 8679 8454 8690
refl 8672
law 8692
subst 8675 8671 8573 8691 8693
+ 8473 8524
+ 8486 8677
= 8695 8696
spec 8688 8441 8689
spec 8697 8648 8698
subst 8670 8672 8574 8694 8699
refl 8666
law 8701
subst 8669 8665 8574 8700 8702
+ 8473 8517
+ 8483 8677
= 8704 8705
spec 8688 8437 8689
spec 8706 8649 8707
subst 8664 8666 8575 8703 8708
refl 8660
law 8710
subst 8663 8659 8575 8709 8711
+ 8473 8510
+ 8481 8677
= 8713 8714
spec 8688 8434 8689
spec 8715 8650 8716
subst 8658 8660 8576 8712 8717
+ 8454 8465
+ 8451 8719
+ 8476 8492
+ 8473 8721
= 8722 8677
= 8721 1
+ 8454 8464
+ 8434 8725
+ 8476 8491
+ 8481 8727
= 8728 8510
= 8727 1
+ 8454 8463
+ 8437 8731
+ 8476 8490
+ 8483 8733
= 8734 8517
= 8733 1
+ 8454 8443
+ 8441 8737
+ 8476 8489
+ 8486 8739
= 8740 8524
+ 8476 1
+ 1 8476
= 8742 8743
spec 15 8454 2425
spec 8744 8443 8745
refl 8738
law 8747
subst 8741 8737 8648 8746 8748
+ 8476 8524
+ 8486 8742
= 8750 8751
* 590 765
* 112 8753
* 17 8754
+ 8755 8
+ 8755 1
+ 5 8757
= 8756 8758
all 8759
spec 34 8454 2425
spec 8760 8441 8761
spec 8752 8443 8762
subst 8736 8738 8649 8749 8763
refl 8732
law 8765
subst 8735 8731 8649 8764 8766
+ 8476 8517
+ 8483 8742
= 8768 8769
spec 8760 8437 8761
spec 8770 8463 8771
subst 8730 8732 8650 8767 8772
refl 8726
law 8774
subst 8729 8725 8650 8773 8775
+ 8476 8510
+ 8481 8742
= 8777 8778
spec 8760 8434 8761
spec 8779 8464 8780
subst 8724 8726 8651 8776 8781
refl 8720
law 8783
subst 8723 8719 8651 8782 8784
+ 8477 1
+ 8473 8742
= 8786 8787
+ 8683 5
+ 8789 1
= 8790 8684
all 8791
spec 23 8451 2425
spec 8792 8454 8793
spec 8788 8465 8794
subst 8647 8720 8652 8785 8795
subst 8647 8652 8576 8718 8796
refl 8643
law 8798
subst 8646 8642 8576 8797 8799
+ 8478 1
+ 8469 8786
= 8801 8802
+ 8606 5
+ 8804 1
= 8805 8607
all 8806
spec 23 8448 2425
spec 8807 8455 8808
spec 8803 8465 8809
subst 8572 8643 8577 8800 8810
subst 8572 8577 8498 8641 8811
refl 8568
law 8813
subst 8571 8567 8498 8812 8814
+ 8479 1
+ 8467 8801
= 8816 8817
+ 8531 5
+ 8819 1
= 8820 8532
all 8821
spec 23 8445 2425
spec 8822 8456 8823
spec 8818 8465 8824
subst 8494 8568 8499 8815 8825
subst 8494 8499 8461 8566 8826
+ 8457 7224
+ 8479 7231
= 8829 8816
= 7231 1
+ 8434 8443
* 6985 8832
+ 8481 8489
* 6876 8834
= 8835 1
+ 8437 8441
+ 8832 8837
+ 8483 8486
+ 8834 8839
= 8840 1
+ 8443 8837
+ 8434 8842
+ 8489 8839
+ 8481 8844
= 8845 8510
= 8844 1
+ 8443 8441
+ 8437 8848
+ 8489 8486
+ 8483 8850
= 8851 8517
+ 1 8489
= 8526 8853
spec 15 8443 2425
spec 8854 8441 8855
refl 8849
law 8857
subst 8852 8848 8463 8856 8858
+ 8489 8517
+ 8483 8526
= 8860 8861
* 446 765
* 112 8863
* 17 8864
+ 8865 8
+ 8865 1
+ 5 8867
= 8866 8868
all 8869
spec 34 8443 2425
spec 8870 8437 8871
spec 8862 8441 8872
subst 8847 8849 8464 8859 8873
refl 8843
law 8875
subst 8846 8842 8464 8874 8876
+ 8834 1
+ 8481 8526
= 8878 8879
* 17 8435
+ 8881 5
+ 8882 1
+ 8881 8
= 8883 8884
all 8885
spec 23 8434 2425
spec 8886 8443 8887
spec 8880 8837 8888
subst 8841 8843 8465 8877 8889
* 51 8832
* 446 8832
+ 8891 8892
* 51 8834
* 590 8834
+ 8894 8895
= 8896 1
+ 8832 8892
+ 8834 8895
= 8899 8878
= 8895 1
* 446 8434
* 446 8443
+ 8902 8903
* 590 8481
* 590 8489
+ 8905 8906
= 8907 1
+ 8437 8903
+ 8483 8906
= 8910 8517
= 8906 1
* 446 8442
* 1 8913
* 590 8488
* 5 8915
= 8916 59
= 8915 1
* 446 7290
* 5 8919
* 590 8487
* 17 8921
= 8922 70
= 8921 1
* 8435 590
* 8452 1
* 127 7304
= 8926 8927
* 446 5
* 8929 1
* 446 59
= 8930 8931
all 8932
spec 86 112 2425
spec 8933 446 8934
spec 8928 590 8935
* 446 112
* 8937 590
* 590 127
* 8939 597
= 8940 7295
spec 7306 112 7307
refl 8938
law 8943
subst 8941 8937 8435 8942 8944
= 1 8940
* 8939 1
* 127 1
* 590 8948
= 8947 8949
* 597 5
* 8951 1
* 597 59
= 8952 8953
all 8954
spec 86 446 2425
spec 8955 112 8956
spec 8950 590 8957
subst 8946 8938 8919 8958 8944
subst 8924 8938 8925 8945 8959
subst 8924 8925 8439 8936 8960
refl 8920
law 8962
subst 8923 8919 8439 8961 8963
* 5 446
* 8965 7290
* 7250 1
* 17 7304
= 8967 8968
* 148 1
* 112 59
= 8970 8971
all 8972
spec 86 5 2425
spec 8973 446 8974
spec 8969 7290 8975
* 8929 7290
* 7283 8487
* 1 8487
= 8978 8979
spec 7306 5 7307
refl 8977
law 8982
subst 8980 8929 8965 8981 8983
= 1 8978
* 7283 1
* 590 70
= 8986 8987
spec 8955 5 8956
spec 8988 7290 8989
subst 8985 8977 8913 8990 8983
subst 8918 8977 8966 8984 8991
subst 8918 8966 8920 8976 8992
subst 8918 8920 8440 8964 8993
refl 8914
law 8995
subst 8917 8913 8440 8994 8996
* 1 446
* 8998 8442
* 5 590
* 9000 1
* 5 7304
= 9001 9002
spec 86 1 2425
spec 85 446 9004
spec 9003 8442 9005
* 446 1
* 9007 8442
* 590 5
* 9009 8488
* 1 8488
= 9010 9011
spec 7306 1 7307
refl 9008
law 9014
subst 9012 9007 8998 9013 9015
= 1 9010
* 9009 1
* 590 59
= 9018 9019
spec 8955 1 8956
spec 9020 8442 9021
subst 9017 9008 8903 9022 9015
subst 8912 9008 8999 9016 9023
subst 8912 8999 8914 9006 9024
subst 8912 8914 8441 8997 9025
refl 8909
law 9027
subst 8911 8903 8441 9026 9028
+ 1 8906
= 8907 9030
= 8905 1
* 446 8433
* 1 9033
* 590 8480
* 5 9035
= 9036 59
= 9035 1
* 5 8937
* 17 8939
= 9040 70
refl 9039
law 9042
subst 9041 8937 8435 8942 9043
* 8965 112
spec 8969 112 8975
* 8929 112
* 7283 127
* 1 127
= 9048 9049
refl 9047
law 9051
subst 9050 8929 8965 8981 9052
= 1 9048
spec 8988 112 8989
subst 9054 9047 9033 9055 9052
subst 9038 9047 9045 9053 9056
subst 9038 9045 9039 9046 9057
subst 9038 9039 8436 9044 9058
refl 9034
law 9060
subst 9037 9033 8436 9059 9061
* 8998 8433
spec 9003 8433 9005
* 9007 8433
* 9009 8480
* 1 8480
= 9066 9067
refl 9065
law 9069
subst 9068 9007 8998 9013 9070
= 1 9066
spec 9020 8433 9021
subst 9072 9065 8902 9073 9070
subst 9032 9065 9063 9071 9074
subst 9032 9063 9034 9064 9075
subst 9032 9034 8437 9062 9076
refl 8904
law 9078
subst 9031 8902 8437 9077 9079
subst 8908 8909 8837 9029 9080
* 590 8510
+ 8905 7304
= 9082 9083
* 597 8
+ 8951 7294
= 9085 9086
all 9087
spec 74 446 2425
spec 9088 8434 9089
spec 9084 8443 9090
subst 8901 8904 8837 9081 9091
refl 8898
law 9093
subst 8900 8892 8837 9092 9094
+ 1 8895
= 8896 9096
= 8894 1
* 51 8434
* 51 8443
+ 9099 9100
* 51 8481
* 51 8489
+ 9102 9103
= 9104 1
+ 8434 9100
+ 8481 9103
= 9107 8510
spec 56 8443 2425
refl 9106
law 9110
subst 9108 9100 8443 9109 9111
+ 1 9103
= 9104 9113
spec 56 8434 2425
refl 9101
law 9116
subst 9114 9099 8434 9115 9117
subst 9105 9106 8832 9112 9118
* 51 8510
+ 9102 55
= 9120 9121
* 51 8
+ 244 55
= 9123 9124
all 9125
spec 74 51 2425
spec 9126 8434 9127
spec 9122 8443 9128
subst 9098 9101 8832 9119 9129
refl 8893
law 9131
subst 9097 8891 8832 9130 9132
subst 8897 8898 8838 9095 9133
spec 7445 8832 7446
subst 8836 8893 8838 9134 9135
subst 8836 8838 8465 8890 9136
* 6985 7223
* 6876 7230
= 9139 7443
= 7230 1
* 1 9000
+ 64 9142
* 9143 112
* 5 17
* 17 597
* 5 9146
+ 9145 9147
* 9148 127
= 9149 1
* 64 112
* 9142 112
+ 9151 9152
* 9145 127
* 9147 127
+ 9154 9155
= 9156 1
+ 8434 9152
+ 8481 9155
= 9159 8510
= 9155 1
* 9000 112
* 1 9162
* 9146 127
* 5 9164
= 9165 59
= 9164 1
* 5 7285
* 597 127
* 17 9169
= 9170 70
spec 7296 112 7297
refl 9168
law 9173
subst 9171 7285 7290 9172 9174
* 9146 1
* 17 7294
= 9176 9177
spec 8973 590 8974
spec 9178 112 9179
subst 9167 9168 8442 9175 9180
refl 9163
law 9182
subst 9166 9162 8442 9181 9183
* 9147 1
* 5 9176
= 9185 9186
spec 85 9000 9004
spec 9187 112 9188
subst 9161 9163 8443 9184 9189
refl 9158
law 9191
subst 9160 9152 8443 9190 9192
+ 1 9155
= 9156 9194
* 9145 1
* 5 70
= 9196 9197
spec 85 5 9004
spec 9198 112 9199
refl 9153
law 9201
subst 9195 9151 8434 9200 9202
subst 9157 9158 8832 9193 9203
* 9148 1
+ 9196 9185
= 9205 9206
* 17 112
+ 9208 5
* 9209 1
* 9208 1
+ 9211 59
= 9210 9212
all 9213
spec 80 64 2425
spec 9214 9142 9215
spec 9207 112 9216
subst 9150 9153 8832 9204 9217
= 7230 9049
= 7229 1
+ 5 9000
* 9221 1
+ 17 9146
* 9223 5
= 9224 1
+ 59 9001
* 9146 5
+ 69 9227
= 9228 1
+ 64 9001
+ 9145 9227
+ 9145 1
= 9231 9232
= 9227 1
* 5 7305
* 5 597
* 17 9236
= 9237 1
* 64 590
spec 9198 590 9199
* 69 597
= 9241 7295
* 1 17
= 70 9243
spec 66 5 2425
spec 9244 1 9245
refl 2257
law 9247
subst 9242 59 64 9246 9248
= 1 9241
spec 8973 1 8974
spec 84 590 9251
subst 9250 2257 9235 9252 9248
subst 9238 2257 9239 9249 9253
subst 9238 9239 9142 9240 9254
* 17 8951
= 9256 70
spec 7296 1 7297
refl 9002
law 9259
subst 9257 7304 7305 9258 9260
spec 9178 1 9179
subst 9234 9002 9235 9261 9262
subst 9234 9235 9142 9255 9263
refl 9230
law 9265
subst 9233 9001 9142 9264 9266
+ 1 9227
= 9228 9268
refl 9226
law 9270
subst 9269 59 64 9246 9271
subst 9229 9230 9143 9267 9272
* 9223 1
+ 70 9176
= 9274 9275
* 135 1
+ 335 59
= 9277 9278
all 9279
spec 80 5 2425
spec 9280 9000 9281
spec 9276 1 9282
subst 9225 9226 9143 9273 9283
= 7229 64
= 6026 1
* 6876 5
* 6939 17
= 9288 1
+ 244 9009
* 597 17
+ 7262 9291
= 9292 1
+ 5 9009
+ 17 9291
= 9295 25
spec 7296 5 7297
refl 9294
law 9298
subst 9296 9009 9000 9297 9299
+ 1 9291
= 9292 9301
spec 56 5 2425
refl 9290
law 9304
subst 9302 244 5 9303 9305
subst 9293 9294 9221 9300 9306
spec 7479 5 7480
subst 9289 9290 9221 9307 9308
= 6026 9243
refl 1120
law 9311
subst 9310 848 6876 6976 9312
subst 9286 9287 9221 9309 9313
refl 7222
law 9315
subst 9285 1120 9221 9314 9316
subst 9220 9222 9143 9284 9317
subst 9219 7222 9143 9318 8428
subst 9141 9144 8832 9218 9319
refl 9138
law 9321
subst 9140 7223 8832 9320 9322
* 1 7230
= 7231 9324
refl 7224
law 9326
subst 9325 638 6985 7034 9327
subst 8831 9138 8833 9323 9328
subst 8831 8833 8465 9137 9329
refl 8828
law 9331
subst 8830 7224 8465 9330 9332
+ 1 7231
= 7232 9334
= 7228 1
+ 8445 8448
* 6876 9337
+ 8467 8469
* 6939 9339
= 9340 1
+ 9337 8455
+ 9339 1
+ 8467 8602
= 9343 9344
spec 8822 8448 8823
spec 9345 8455 9346
* 51 9337
* 590 9337
+ 9348 9349
* 51 9339
* 597 9339
+ 9351 9352
= 9353 1
+ 9337 9349
+ 9339 9352
= 9356 9343
= 9352 1
+ 8454 8451
spec 8744 8451 8745
* 590 8445
* 590 8448
+ 9361 9362
* 597 8467
* 597 8469
+ 9364 9365
= 9366 1
+ 8454 9362
+ 8476 9365
= 9369 8742
= 9365 1
* 590 8447
* 1 9372
* 597 8468
* 5 9374
= 9375 59
= 9374 1
* 590 8446
* 5 9378
* 597 8438
* 17 9380
= 9381 70
= 9380 1
* 590 446
* 127 9384
* 597 590
* 446 9386
= 9387 9007
spec 7296 446 7297
refl 9385
law 9390
subst 9388 9384 8438 9389 9391
* 8452 446
* 8474 1
* 446 7294
= 9394 9395
all 9020
spec 86 127 2425
spec 9397 590 9398
spec 9396 446 9399
* 8939 446
* 597 446
* 9402 590
= 9403 7305
spec 7296 127 7297
refl 9401
law 9406
subst 9404 8939 8452 9405 9407
= 1 9403
* 9402 1
* 597 9007
= 9410 9411
* 765 5
* 9413 1
* 765 59
= 9414 9415
all 9416
spec 86 590 2425
spec 9417 127 9418
spec 9412 446 9419
subst 9409 9401 9378 9420 9407
subst 9383 9401 9393 9408 9421
subst 9383 9393 9385 9400 9422
subst 9383 9385 8449 9392 9423
refl 9379
law 9425
subst 9382 9378 8449 9424 9426
* 9000 8446
spec 9178 8446 9179
* 9009 8446
* 9291 8438
* 1 8438
= 9431 9432
refl 9430
law 9434
subst 9433 9009 9000 9297 9435
= 1 9431
* 9291 1
* 597 70
= 9438 9439
spec 9417 5 9418
spec 9440 8446 9441
subst 9437 9430 9372 9442 9435
subst 9377 9430 9428 9436 9443
subst 9377 9428 9379 9429 9444
subst 9377 9379 8450 9427 9445
refl 9373
law 9447
subst 9376 9372 8450 9446 9448
* 7305 8447
* 9236 1
* 5 7294
= 9451 9452
spec 85 590 9004
spec 9453 8447 9454
* 7304 8447
* 8951 8468
* 1 8468
= 9457 9458
refl 9456
law 9460
subst 9459 7304 7305 9258 9461
= 1 9457
spec 9417 1 9418
spec 8954 8447 9464
subst 9463 9456 9362 9465 9461
subst 9371 9456 9450 9462 9466
subst 9371 9450 9373 9455 9467
subst 9371 9373 8451 9449 9468
refl 9368
law 9470
subst 9370 9362 8451 9469 9471
+ 1 9365
= 9366 9473
= 9364 1
* 590 8444
* 1 9476
* 597 7249
* 5 9478
= 9479 59
= 9478 1
* 5 8939
* 17 9402
= 9483 70
refl 9482
law 9485
subst 9484 8939 8452 9405 9486
* 9000 127
spec 9178 127 9179
* 9009 127
* 9291 446
= 9491 8998
refl 9490
law 9493
subst 9492 9009 9000 9297 9494
= 1 9491
spec 9440 127 9441
subst 9496 9490 9476 9497 9494
subst 9481 9490 9488 9495 9498
subst 9481 9488 9482 9489 9499
subst 9481 9482 8453 9487 9500
refl 9477
law 9502
subst 9480 9476 8453 9501 9503
* 7305 8444
spec 9453 8444 9454
* 7304 8444
* 8951 7249
* 1 7249
= 9508 9509
refl 9507
law 9511
subst 9510 7304 7305 9258 9512
= 1 9508
spec 8954 8444 9464
subst 9514 9507 9361 9515 9512
subst 9475 9507 9505 9513 9516
subst 9475 9505 9477 9506 9517
subst 9475 9477 8454 9504 9518
refl 9363
law 9520
subst 9474 9361 8454 9519 9521
subst 9367 9368 9359 9472 9522
* 597 8528
+ 9364 7294
= 9524 9525
* 765 8
* 765 1
+ 9413 9528
= 9527 9529
all 9530
spec 74 590 2425
spec 9531 8445 9532
spec 9526 8448 9533
subst 9358 9363 9359 9523 9534
subst 9358 9359 8455 9360 9535
refl 9355
law 9537
subst 9357 9349 8455 9536 9538
+ 1 9352
= 9353 9540
= 9351 1
* 51 8445
* 51 8448
+ 9543 9544
* 51 8467
* 51 8469
+ 9546 9547
= 9548 1
+ 8445 9544
+ 8467 9547
= 9551 8528
spec 56 8448 2425
refl 9550
law 9554
subst 9552 9544 8448 9553 9555
+ 1 9547
= 9548 9557
spec 56 8445 2425
refl 9545
law 9560
subst 9558 9543 8445 9559 9561
subst 9549 9550 9337 9556 9562
* 51 8528
+ 9546 55
= 9564 9565
spec 9126 8445 9127
spec 9566 8448 9567
subst 9542 9545 9337 9563 9568
refl 9350
law 9570
subst 9541 9348 9337 9569 9571
subst 9354 9355 9342 9539 9572
spec 7479 9337 7480
subst 9341 9350 9342 9573 9574
subst 9341 9342 8457 9347 9575
* 6876 7220
* 6939 7227
= 9578 7477
= 7227 1
* 1 8965
+ 64 9581
* 9582 127
* 5 7250
+ 9145 9584
* 9585 446
= 9586 1
* 64 127
* 9581 127
+ 9588 9589
* 9145 446
* 9584 446
+ 9591 9592
= 9593 1
+ 8445 9589
+ 8467 9592
= 9596 8528
= 9592 1
* 8965 127
* 1 9599
* 7250 446
* 5 9601
= 9602 59
= 9601 1
* 446 127
* 5 9605
* 17 9384
= 9607 70
spec 7306 127 7307
refl 9606
law 9610
subst 9608 9605 8446 9609 9611
spec 8969 127 8975
subst 9604 9606 8447 9612 9613
refl 9600
law 9615
subst 9603 9599 8447 9614 9616
* 9584 1
* 5 8967
= 9618 9619
spec 85 8965 9004
spec 9620 127 9621
subst 9598 9600 8448 9617 9622
refl 9595
law 9624
subst 9597 9589 8448 9623 9625
+ 1 9592
= 9593 9627
spec 9198 127 9199
refl 9590
law 9630
subst 9628 9588 8445 9629 9631
subst 9594 9595 9337 9626 9632
* 9585 1
+ 9196 9618
= 9634 9635
spec 9214 9581 9215
spec 9636 127 9637
subst 9587 9590 9337 9633 9638
= 7227 8998
= 7226 1
+ 1 8998
* 5 9642
* 17 9221
= 9644 1
* 5 8998
+ 59 9646
* 17 9000
+ 69 9648
= 9649 1
+ 64 9646
+ 9145 9648
= 9652 9232
= 9648 1
* 64 446
spec 9198 446 9199
* 69 590
= 9657 7305
refl 1373
law 9659
subst 9658 59 64 9246 9660
= 1 9657
spec 84 446 9251
subst 9662 1373 9646 9663 9660
subst 9654 1373 9655 9661 9664
subst 9654 9655 9581 9656 9665
refl 9651
law 9667
subst 9653 9646 9581 9666 9668
+ 1 9648
= 9649 9670
refl 9647
law 9672
subst 9671 59 64 9246 9673
subst 9650 9651 9582 9669 9674
* 112 8
+ 148 335
= 9676 9677
all 9678
spec 74 5 2425
spec 9679 1 9680
spec 72 8998 9681
subst 9645 9647 9582 9675 9682
= 7226 70
= 1120 1
* 6985 1
= 9287 1
+ 55 9007
= 9290 1
+ 1 9007
= 9294 8
refl 9690
law 9692
subst 9691 9007 8998 9013 9693
+ 1 9009
= 9290 9695
refl 9688
law 9697
subst 9696 55 1 4332 9698
subst 9689 9690 9642 9694 9699
spec 7445 1 7446
subst 9687 9688 9642 9700 9701
= 1120 64
refl 6023
law 9704
subst 9703 638 6985 7034 9705
subst 9685 9686 9642 9702 9706
refl 7219
law 9708
subst 9684 6023 9642 9707 9709
subst 9641 9643 9582 9683 9710
subst 9640 7219 9582 9711 8175
subst 9580 9583 9337 9639 9712
refl 9577
law 9714
subst 9579 7220 9337 9713 9715
* 1 7227
= 7228 9717
refl 7221
law 9719
subst 9718 848 6876 6976 9720
subst 9336 9577 9338 9716 9721
subst 9336 9338 8457 9576 9722
refl 7225
law 9724
subst 9335 7221 8457 9723 9725
subst 7233 8828 8466 9333 9726
subst 7233 8466 8461 8827 9727
subst 8462 7225 8461 9728 9725
* 5 8438
* 1 9730
+ 9731 9142
+ 9581 9732
+ 64 9733
+ 112 127
* 9734 9735
* 17 8470
* 5 9737
+ 9738 9147
+ 9584 9739
+ 9145 9740
+ 127 446
* 9741 9742
= 9743 1
+ 8434 8445
+ 9745 8497
+ 8481 8467
+ 9747 8502
= 9748 1
+ 9747 1
= 9750 8562
spec 8886 8445 8887
spec 9751 8497 9752
subst 9749 8507 8461 8560 9753
* 64 9735
* 9733 9735
+ 9755 9756
* 9145 9742
* 9740 9742
+ 9758 9759
= 9760 1
+ 9745 9756
+ 9747 9759
= 9763 9750
= 9759 1
+ 8437 8448
+ 9766 8574
+ 8483 8469
+ 9768 8579
= 9769 1
+ 9768 1
= 9771 8628
* 112 8474
* 17 9773
+ 9774 5
+ 9775 1
+ 9774 8
= 9776 9777
all 9778
spec 23 8437 2425
spec 9779 8448 9780
spec 9772 8574 9781
subst 9770 8591 8497 8626 9782
* 9581 9735
* 9732 9735
+ 9784 9785
* 9584 9742
* 9739 9742
+ 9787 9788
= 9789 1
+ 9766 9785
+ 9768 9788
= 9792 9771
= 9788 1
+ 8441 8451
+ 9795 8648
+ 8486 8473
+ 9797 8653
= 9798 1
+ 9797 1
= 9800 8696
* 446 8680
* 112 9802
* 17 9803
+ 9804 5
+ 9805 1
+ 9804 8
= 9806 9807
all 9808
spec 23 8441 2425
spec 9809 8451 9810
spec 9801 8648 9811
subst 9799 8672 8574 8694 9812
* 9731 9735
* 9142 9735
+ 9814 9815
* 9738 9742
* 9147 9742
+ 9817 9818
= 9819 1
+ 9795 9815
+ 9797 9818
= 9822 9800
= 9818 1
* 9142 127
+ 9152 9825
* 9147 446
+ 9155 9827
= 9828 1
+ 8443 9825
+ 8489 9827
= 9831 8526
= 9827 1
* 1 9488
* 9146 446
* 5 9835
= 9836 59
= 9835 1
subst 9838 9482 8453 9487 9489
refl 9834
law 9840
subst 9837 9488 8453 9839 9841
spec 9187 127 9188
subst 9833 9834 8454 9842 9843
refl 9830
law 9845
subst 9832 9825 8454 9844 9846
+ 1 9827
= 9828 9848
refl 9826
law 9850
subst 9849 9152 8443 9190 9851
subst 9829 9830 8648 9847 9852
* 9147 128
+ 9155 9185
= 9854 9855
* 112 765
* 17 9857
* 9858 8
* 9858 5
* 9858 1
+ 9860 9861
= 9859 9862
all 9863
spec 74 9142 2425
spec 9864 112 9865
spec 9856 127 9866
subst 9824 9826 8648 9853 9867
refl 9821
law 9869
subst 9823 9815 8648 9868 9870
+ 1 9818
= 9819 9872
= 9817 1
* 9731 112
* 9731 127
+ 9875 9876
* 9738 127
* 9738 446
+ 9878 9879
= 9880 1
+ 8441 9876
+ 8486 9879
= 9883 8524
= 9879 1
* 9730 127
* 1 9886
* 9737 446
* 5 9888
= 9889 59
= 9888 1
* 8438 127
* 5 9892
* 8470 446
* 17 9894
= 9895 70
= 9894 1
* 446 8452
* 590 8474
= 9899 1
* 8446 590
* 8438 1
* 446 7304
= 9902 9903
spec 9397 446 9398
spec 9904 590 9905
* 9605 590
* 9384 597
= 9908 7295
refl 9907
law 9910
subst 9909 9605 8446 9609 9911
= 1 9908
* 9384 1
* 590 9007
= 9914 9915
spec 8955 127 8956
spec 9916 590 9917
subst 9913 9907 9898 9918 9911
subst 9900 9907 9901 9912 9919
subst 9900 9901 8449 9906 9920
* 446 8939
* 590 9402
= 9923 7304
refl 9922
law 9925
subst 9924 8939 8452 9405 9926
* 8470 1
* 590 7294
= 9928 9929
spec 8955 590 8956
spec 9930 127 9931
subst 9897 9922 9898 9927 9932
subst 9897 9898 8449 9921 9933
refl 9893
law 9935
subst 9896 9892 8449 9934 9936
* 9737 1
* 17 9928
= 9938 9939
spec 8973 8438 8974
spec 9940 127 9941
subst 9891 9893 8450 9937 9942
refl 9887
law 9944
subst 9890 9886 8450 9943 9945
* 9738 1
* 5 9938
= 9947 9948
spec 85 9730 9004
spec 9949 127 9950
subst 9885 9887 8451 9946 9951
refl 9882
law 9953
subst 9884 9876 8451 9952 9954
+ 1 9879
= 9880 9956
= 9878 1
* 9730 112
* 1 9959
* 9737 127
* 5 9961
= 9962 59
= 9961 1
* 8438 112
* 5 9965
* 8470 127
* 17 9967
= 9968 70
= 9967 1
* 446 7285
* 590 9169
= 9972 7304
refl 9971
law 9974
subst 9973 7285 7290 9172 9975
spec 9930 112 9931
subst 9970 9971 8919 9976 9977
subst 9970 8919 8439 8961 9978
refl 9966
law 9980
subst 9969 9965 8439 9979 9981
spec 9940 112 9941
subst 9964 9966 8440 9982 9983
refl 9960
law 9985
subst 9963 9959 8440 9984 9986
spec 9949 112 9950
subst 9958 9960 8441 9987 9988
refl 9877
law 9990
subst 9957 9875 8441 9989 9991
subst 9881 9882 9795 9955 9992
* 9738 128
+ 9878 9947
= 9994 9995
* 112 8680
* 17 9997
* 9998 8
* 9998 5
* 9998 1
+ 10000 10001
= 9999 10002
all 10003
spec 74 9731 2425
spec 10004 112 10005
spec 9996 127 10006
subst 9874 9877 9795 9993 10007
refl 9816
law 10009
subst 9873 9814 9795 10008 10010
subst 9820 9821 9796 9871 10011
* 9739 1
+ 9947 9185
= 10013 10014
+ 9998 5
* 10016 1
+ 10001 59
= 10017 10018
all 10019
spec 80 9731 2425
spec 10020 9142 10021
spec 10015 9735 10022
subst 9794 9816 9796 10012 10023
subst 9794 9796 8574 9813 10024
refl 9791
law 10026
subst 9793 9785 8574 10025 10027
+ 1 9788
= 9789 10029
= 9787 1
* 9581 112
+ 10032 9589
* 9584 127
+ 10034 9592
= 10035 1
+ 8437 9589
+ 8483 9592
= 10038 8517
refl 10037
law 10040
subst 10039 9589 8448 9623 10041
= 10035 9627
= 10034 1
* 1 9045
* 7250 127
* 5 10046
= 10047 59
= 10046 1
subst 10049 9039 8436 9044 9046
refl 10045
law 10051
subst 10048 9045 8436 10050 10052
spec 9620 112 9621
subst 10044 10045 8437 10053 10054
refl 10033
law 10056
subst 10043 10032 8437 10055 10057
subst 10036 10037 9766 10042 10058
* 9584 128
+ 10034 9618
= 10060 10061
* 17 7370
* 10063 8
* 10063 5
* 10063 1
+ 10065 10066
= 10064 10067
all 10068
spec 74 9581 2425
spec 10069 112 10070
spec 10062 127 10071
subst 10031 10033 9766 10059 10072
refl 9786
law 10074
subst 10030 9784 9766 10073 10075
subst 9790 9791 9767 10028 10076
* 9740 1
+ 9618 10013
= 10078 10079
+ 10063 5
* 10081 1
+ 10066 59
= 10082 10083
all 10084
spec 80 9581 2425
spec 10085 9732 10086
spec 10080 9735 10087
subst 9765 9786 9767 10077 10088
subst 9765 9767 8497 9783 10089
refl 9762
law 10091
subst 9764 9756 8497 10090 10092
+ 1 9759
= 9760 10094
= 9758 1
+ 9151 9588
+ 9154 9591
= 10098 1
+ 8434 9588
+ 8481 9591
= 10101 8510
refl 10100
law 10103
subst 10102 9588 8445 9629 10104
+ 1 9591
= 10098 10106
refl 10097
law 10108
subst 10107 9151 8434 9200 10109
subst 10099 10100 9745 10105 10110
* 9145 128
+ 9154 9196
= 10112 10113
* 9208 8
* 9208 5
+ 10116 9211
= 10115 10117
all 10118
spec 74 64 2425
spec 10119 112 10120
spec 10114 127 10121
subst 10096 10097 9745 10111 10122
refl 9757
law 10124
subst 10095 9755 9745 10123 10125
subst 9761 9762 9746 10093 10126
* 9741 1
+ 9196 10078
= 10128 10129
spec 9214 9733 9215
spec 10130 9735 10131
subst 9744 9757 9746 10127 10132
subst 9744 9746 8461 9754 10133
* 9734 1486
* 9741 1788
= 10136 10128
+ 1 446
= 2510 10138
spec 15 127 2425
spec 10139 112 10140
refl 10135
law 10142
subst 10137 1486 9735 10141 10143
* 1 1788
= 7217 10145
= 7216 1
* 9221 9642
* 9223 9221
= 10149 1
+ 9582 9732
+ 9585 1
+ 9584 1
+ 9145 10153
= 10152 10154
+ 9209 1
+ 9208 8
= 10156 10157
all 10158
spec 23 64 2425
spec 10159 9581 10160
spec 10155 9732 10161
* 9000 9642
+ 9643 10163
* 9146 9221
+ 9644 10165
= 10166 1
+ 9582 10163
+ 9585 10165
= 10169 10152
= 10165 1
+ 9142 9731
+ 9147 1
+ 1 9147
= 10173 10174
spec 15 9142 2425
spec 10175 9731 10176
* 9000 8998
+ 9001 10178
* 9146 9000
+ 9227 10180
= 10181 1
+ 9142 10178
+ 9147 10180
= 10184 10173
= 10180 1
* 5 9432
* 5 8470
* 17 10188
= 10189 1
* 64 8438
spec 9198 8438 9199
* 59 8438
* 69 8470
* 1 8470
= 10194 10195
refl 10193
law 10197
subst 10196 59 64 9246 10198
= 1 10194
spec 84 8438 9251
subst 10200 10193 10187 10201 10198
subst 10190 10193 10191 10199 10202
subst 10190 10191 9731 10192 10203
* 590 8998
* 5 10205
* 597 9000
* 17 10207
= 10208 70
= 10207 1
* 1 9384
* 5 9386
= 10212 59
refl 10211
law 10214
subst 10213 9384 8438 9389 10215
* 7305 446
spec 9453 446 9454
* 7304 446
* 8951 590
= 10220 7305
refl 10219
law 10222
subst 10221 7304 7305 9258 10223
= 1 10220
spec 8954 446 9464
subst 10225 10219 10205 10226 10223
subst 10210 10219 10217 10224 10227
subst 10210 10217 10211 10218 10228
subst 10210 10211 9432 10216 10229
refl 10206
law 10231
subst 10209 10205 9432 10230 10232
spec 9178 8998 9179
subst 10186 10206 10187 10233 10234
subst 10186 10187 9731 10204 10235
refl 10183
law 10237
subst 10185 10178 9731 10236 10238
+ 1 10180
= 10181 10240
refl 10179
law 10242
subst 10241 9001 9142 9264 10243
subst 10182 10183 10172 10239 10244
* 9146 8
+ 9227 9176
= 10246 10247
* 9857 8
* 9857 5
* 9857 1
+ 10250 10251
= 10249 10252
all 10253
spec 74 9000 2425
spec 10254 1 10255
spec 10248 8998 10256
subst 10171 10179 10172 10245 10257
subst 10171 10172 9732 10177 10258
refl 10168
law 10260
subst 10170 10163 9732 10259 10261
+ 1 10165
= 10166 10263
refl 10164
law 10265
subst 10264 9643 9582 9683 10266
subst 10167 10168 10151 10262 10267
spec 9276 9642 9282
subst 10150 10164 10151 10268 10269
subst 10150 10151 9734 10162 10270
* 9221 6023
* 9223 1120
= 10273 9274
refl 10272
law 10275
subst 10274 6023 9642 9707 10276
* 1 1120
= 7216 10278
refl 6024
law 10280
subst 10279 1120 9221 9314 10281
subst 10147 10272 10148 10277 10282
subst 10147 10148 9734 10271 10283
refl 6025
law 10285
subst 10146 6024 9734 10284 10286
subst 7218 10135 9736 10144 10287
subst 7218 9736 8461 10134 10288
subst 7218 8461 7225 9729 10289
subst 7218 7225 6026 8432 10290
mp 6027 7215 10291
mp 6022 2425 10292
intro 10293
gen 10294
mp 5933 5934 10295
intro 10296
dne 10297
mp 5991 2425 10298
intro 10299
gen 10300
mp 5933 5934 10301
intro 10302
dne 10303
mp 5959 2425 10304
intro 10305
gen 10306
mp 5933 5934 10307
intro 10308
dne 10309
intro 10310
intro 10311
intro 10312
gen 10313
gen 10314
gen 10315
gen 10316
gen 10317
mp 1826 5907 10318
intro 10319
mp 1485 2425 2789
spec 181 5 2425
= 740 5
imp 10323 89
all 10324
imp 10325 89
imp 108 10326
imp 1267 10327
imp 108 4357
imp 1450 10329
all 10330
spec 125 6 2425
spec 10331 1 10332
spec 10328 5 10333
mp 186 10334 2425
mp 204 10335 2425
mp 5660 10322 10336
intro 10337
dne 10338
intro 10339
mp 1572 10321 10340
intro 10341
intro 10342
gen 10343
gen 10344
mp 1578 10320 10345
intro 10346
imp 4092 89
all 10348
spec 892 112 2425
= 1046 112
imp 10351 89
all 10352
imp 10353 89
imp 10354 1306
= 113 446
imp 10356 89
all 10357
imp 10358 89
= 1312 765
imp 1626 1381
imp 10361 89
imp 10362 89
imp 10360 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10359 10377
imp 10378 89
imp 10355 10379
imp 10380 89
= 4131 127
imp 10382 89
all 10383
imp 10384 89
imp 10385 2254
= 128 590
imp 10387 89
all 10388
imp 10389 89
= 1590 798
imp 4165 2265
imp 10392 89
imp 10393 89
imp 10391 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10390 10408
imp 10409 89
imp 10386 10410
imp 10411 89
= 1023 446
imp 10413 89
all 10414
imp 10415 89
imp 10416 2834
= 2510 597
imp 10418 89
all 10419
imp 10420 89
= 2515 1036
imp 1075 2844
imp 10423 89
imp 10424 89
imp 10422 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10421 10439
imp 10440 89
imp 10417 10441
imp 10442 89
= 9151 17
= 9742 590
= 6860 597
= 4131 1323
imp 10447 89
all 10448
imp 10449 89
+ 1328 590
= 17 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10450 10456
imp 10457 89
imp 10458 89
imp 1320 10459
imp 10460 89
imp 10461 89
imp 258 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
= 1250 112
imp 10471 4305
imp 7183 10472
imp 1249 10473
imp 10470 10474
imp 10446 10475
= 6866 765
= 1023 1601
imp 10478 89
all 10479
imp 10480 89
+ 1606 597
= 17 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10481 10487
imp 10488 89
imp 10489 89
imp 1598 10490
imp 10491 89
imp 10492 89
imp 258 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
= 4991 597
imp 10502 89
all 10503
imp 10504 89
imp 10505 7527
= 4800 798
imp 10507 89
all 10508
imp 10509 89
= 4805 1084
imp 4830 7564
imp 10512 89
imp 10513 89
imp 5036 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10510 10531
imp 10532 89
imp 10506 10533
imp 10534 89
imp 8285 10535
imp 7127 10536
imp 1372 10537
imp 10501 10538
imp 10477 10539
all 10540
+ 597 765
= 10542 798
= 6437 765
imp 10544 89
all 10545
imp 10546 89
imp 10547 7626
= 6998 1036
imp 10549 89
all 10550
imp 10551 89
= 7533 1047
imp 7558 7698
imp 10554 89
imp 10555 89
imp 7668 10556
imp 10557 89
imp 10558 89
imp 10553 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10552 10573
imp 10574 89
imp 10548 10575
imp 10576 89
imp 2258 10577
imp 7071 10578
imp 1650 10579
imp 4165 10580
imp 10543 10581
all 10582
all 10583
= 6550 798
imp 10585 89
all 10586
imp 10587 89
imp 10588 7760
= 7628 1179
imp 10590 89
all 10591
imp 10592 89
= 7633 1076
imp 7692 7832
imp 10595 89
imp 10596 89
imp 7802 10597
imp 10598 89
imp 10599 89
imp 10594 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10593 10614
imp 10615 89
imp 10589 10616
imp 10617 89
imp 2837 10618
imp 1146 10619
imp 2540 10620
imp 1075 10621
imp 10422 10622
all 10623
all 10624
all 10625
= 6663 1036
imp 10627 89
all 10628
imp 10629 89
imp 10630 1028
= 7762 1084
imp 10632 89
all 10633
imp 10634 89
= 7767 1038
imp 7826 1152
imp 10637 89
imp 10638 89
imp 7912 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10635 10656
imp 10657 89
imp 10631 10658
imp 10659 89
imp 1251 10660
imp 1146 10661
imp 1112 10662
imp 4284 10663
imp 4248 10664
all 10665
all 10666
all 10667
all 10668
= 1177 1084
= 7975 590
imp 10671 89
all 10672
imp 10673 89
imp 10674 1028
= 1030 1047
imp 10676 89
all 10677
imp 10678 89
= 1035 4249
imp 8021 1155
imp 10681 89
imp 10682 89
imp 10680 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10679 10697
imp 10698 89
imp 10675 10699
imp 10700 89
imp 1251 10701
imp 1146 10702
imp 1249 10703
imp 5036 10704
imp 10670 10705
all 10706
all 10707
all 10708
all 10709
all 10710
spec 1444 590 2425
spec 10711 127 10712
spec 10669 112 10713
spec 10626 446 10714
spec 10584 17 10715
spec 10541 1 10716
spec 10476 5 10717
= 6860 1
= 1 2872
spec 7015 127 7016
refl 1788
law 10722
subst 10720 1788 9742 10721 10723
subst 10719 1788 590 2425 10724
mp 10445 10718 10725
mp 1214 10726 2425
mp 4092 10727 2425
mp 1249 10728 2425
= 9154 1
* 59 112
= 1788 590
imp 1027 2834
imp 1112 2841
imp 10734 89
imp 10735 89
imp 1075 10736
imp 10737 89
imp 10738 89
imp 1037 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 1034 10753
imp 10754 89
imp 10733 10755
imp 10756 89
= 2872 597
* 70 127
= 10759 112
imp 5931 10760
imp 1214 10761
imp 10470 10762
imp 10758 10763
imp 7522 10764
= 2895 765
imp 7183 8285
imp 1650 10767
imp 10501 10768
imp 10766 10769
imp 7588 10770
all 10771
= 2919 798
imp 7127 2258
imp 2540 10774
imp 4165 10775
imp 10773 10776
imp 7722 10777
all 10778
all 10779
imp 1112 8369
imp 1075 10781
imp 1037 10782
imp 7856 10783
all 10784
all 10785
all 10786
imp 7869 1028
imp 7936 1152
imp 10789 89
imp 10790 89
imp 7912 10791
imp 10792 89
imp 10793 89
imp 7878 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 7876 10808
imp 10809 89
imp 10788 10810
imp 10811 89
imp 4830 1252
imp 4284 10813
imp 4806 10814
imp 10812 10815
all 10816
all 10817
all 10818
all 10819
imp 5036 1253
imp 10670 10821
imp 10701 10822
all 10823
all 10824
all 10825
all 10826
all 10827
spec 1262 590 2425
spec 10828 446 10829
spec 10820 112 10830
spec 10787 127 10831
spec 10780 17 10832
spec 10772 5 10833
spec 10765 1 10834
mp 10757 10835 2425
mp 10732 10836 2425
mp 1214 10837 2425
mp 1249 10838 2425
mp 4092 10839 2425
* 69 127
= 1 10841
= 10841 1
= 10841 9049
refl 10731
law 10845
subst 10844 59 64 9246 10846
subst 10843 9151 8434 9200 10847
subst 10842 10731 8434 10848 10846
subst 10730 8434 10731 10849 9200
subst 10730 10731 17 10840 10850
mp 10444 10729 10851
mp 10443 2425 10852
intro 10853
gen 10854
mp 10349 10350 10855
intro 10856
dne 10857
mp 10412 2425 10858
intro 10859
gen 10860
mp 10349 10350 10861
intro 10862
dne 10863
mp 10381 2425 10864
intro 10865
gen 10866
mp 10349 10350 10867
intro 10868
dne 10869
intro 10870
intro 10871
gen 10872
gen 10873
gen 10874
gen 10875
mp 1483 10347 10876
intro 10877
spec 181 590 2425
= 4800 5
imp 10880 89
all 10881
imp 10882 89
= 4238 5
imp 10884 89
all 10885
imp 10886 89
imp 10883 10887
imp 4798 10888
= 4991 17
imp 10890 89
all 10891
imp 10892 89
= 4991 5
imp 10894 89
all 10895
imp 10896 89
imp 108 10897
imp 10893 10898
all 10899
spec 125 848 2425
spec 10900 446 10901
spec 10889 590 10902
mp 1027 10903 2425
spec 1032 112 2425
mp 1178 10905 2425
intro 10906
mp 1034 10904 10907
mp 5838 10879 10908
intro 10909
dne 10910
intro 10911
mp 1029 2425 10912
+ 765 590
= 10914 798
imp 7183 2838
imp 10916 89
imp 10917 89
imp 2540 10918
imp 10919 89
imp 10920 89
imp 4165 10921
imp 10922 89
imp 10923 89
imp 10915 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
spec 1170 112 2425
+ 597 446
= 10937 765
imp 7749 89
imp 5931 10939
imp 10940 89
imp 10941 89
imp 1650 10942
imp 10943 89
imp 10944 89
imp 10501 10945
imp 10946 89
imp 10947 89
imp 10938 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
spec 10933 17 2425
+ 590 127
= 10958 597
imp 7616 89
imp 4092 10960
imp 10961 89
imp 10962 89
imp 1214 10963
imp 10964 89
imp 10965 89
imp 10470 10966
imp 10967 89
imp 10968 89
imp 10959 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
spec 10954 5 2425
spec 10972 1 2425
mp 1178 2425 2425
mp 1214 2425 2425
mp 1249 2425 2425
mp 1146 2425 2425
mp 1251 10980 2425
intro 10981
mp 1271 10979 10982
intro 10983
mp 1274 10978 10984
intro 10985
mp 1277 10977 10986
intro 10987
mp 1280 10976 10988
intro 10989
mp 10974 10975 10990
intro 10991
mp 10956 10957 10992
intro 10993
mp 10935 10936 10994
intro 10995
intro 10996
mp 1173 10913 10997
intro 10998
intro 10999
intro 11000
intro 11001
intro 11002
intro 11003
gen 11004
gen 11005
gen 11006
gen 11007
gen 11008
gen 11009
gen 11010
mp 1445 10878 11011
intro 11012
= 127 112
imp 1146 89
all 11015
spec 892 17 2425
= 446 127
= 69 193
imp 11019 89
all 11020
= 59 0
imp 11022 89
spec 198 59 2425
= 0 59
= 0 1
imp 11026 89
imp 326 11027
spec 189 0 2425
spec 11028 59 11029
= 313 148
imp 11031 89
all 11032
imp 11033 89
imp 326 11034
imp 571 11035
spec 333 5 2425
spec 11036 1 11037
imp 7127 326
spec 991 590 2425
spec 11039 5 11040
mp 1372 11041 2425
mp 322 11038 11042
imp 4092 326
spec 991 112 2425
spec 11044 1 11045
mp 1146 11046 2425
mp 326 11043 11047
mp 330 11030 11048
= 1 69
refl 59
law 11051
subst 11050 59 0 2425 11052
mp 11025 11049 11053
intro 11054
mp 11023 11024 11055
= 590 446
* 590 193
* 446 193
= 11058 11059
* 597 193
= 11061 11058
= 597 590
imp 11062 11063
* 765 193
= 11065 221
= 765 5
imp 11066 11067
all 11068
spec 229 590 2425
spec 11069 446 11070
spec 11064 1 11071
= 7294 7304
* 597 430
= 11074 1
* 446 69
* 430 597
= 11077 1
= 127 1
* 69 446
* 430 590
= 11081 1
* 590 430
= 1 11083
= 11083 1
* 446 9145
* 590 9208
= 11087 1
* 5 7282
* 17 7285
= 11090 70
refl 11089
law 11092
subst 11091 7282 7249 7308 11093
* 8965 17
spec 8969 17 8975
* 8929 17
* 7283 112
= 11098 7360
refl 11097
law 11100
subst 11099 8929 8965 8981 11101
= 1 11098
spec 8988 17 8989
subst 11103 11097 11086 11104 11101
subst 11088 11097 11095 11102 11105
subst 11088 11095 11089 11096 11106
subst 11088 11089 8467 11094 11107
= 11083 7304
= 335 7360
spec 66 17 2425
spec 11110 5 11111
refl 11076
law 11113
subst 11109 69 9145 11112 11114
subst 11085 11086 8467 11108 11115
subst 11084 11076 8467 11116 11114
* 17 335
= 9211 11118
spec 8973 17 8974
spec 11119 446 11120
= 11081 7305
refl 11080
law 11123
subst 11122 69 9145 11112 11124
subst 11082 9591 8467 11121 11125
subst 11082 8467 11076 11117 11126
= 1 11081
= 4598 765
+ 765 446
= 11130 798
* 335 590
= 11132 127
imp 5931 11133
imp 7614 11134
imp 7748 11135
imp 11131 11136
imp 7722 11137
+ 798 590
= 11139 1036
= 4238 1050
imp 11141 89
all 11142
imp 11143 89
+ 1055 765
= 17 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 11144 11150
imp 11151 89
imp 11152 89
imp 1045 11153
imp 11154 89
imp 11155 89
imp 258 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
= 2836 446
imp 7183 11165
imp 1112 11166
imp 11164 11167
imp 11140 11168
imp 7856 11169
all 11170
+ 1036 597
= 11172 1179
imp 7127 1148
imp 4830 11174
imp 4284 11175
imp 11173 11176
imp 7966 11177
all 11178
all 11179
= 798 0
imp 7979 11181
* 59 1047
= 11183 17
imp 11184 89
imp 1146 11185
imp 11186 89
imp 11187 89
imp 8045 11188
imp 11189 89
imp 11190 89
imp 8021 11191
imp 11192 89
imp 11193 89
imp 7987 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 7985 11208
imp 11209 89
imp 11182 11210
imp 11211 89
imp 1146 7560
imp 7558 11213
imp 5036 11214
imp 7534 11215
imp 11212 11216
all 11217
all 11218
all 11219
= 8078 1047
imp 11221 89
all 11222
imp 11223 89
imp 11224 1028
+ 1047 1
= 11226 1076
imp 11227 89
all 11228
imp 11229 89
+ 4249 112
= 11231 5002
= 637 7996
imp 11233 89
all 11234
imp 11235 89
+ 8001 127
= 17 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
imp 11244 89
imp 7994 11245
imp 11246 89
imp 11247 89
imp 258 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 1152
imp 11257 89
imp 11258 89
imp 8122 11259
imp 11260 89
imp 11261 89
imp 11232 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11230 11276
imp 11277 89
imp 11225 11278
imp 11279 89
imp 7692 1252
imp 7668 11281
imp 7634 11282
imp 11280 11283
all 11284
all 11285
all 11286
all 11287
+ 4729 1
= 11289 590
imp 11290 89
all 11291
imp 11292 89
imp 11293 1028
= 1030 1038
imp 11295 89
all 11296
imp 11297 89
= 1035 6306
v n23
= 169 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 297
all 11305
all 11306
* 6671 5
s 11308
= 1046 11309
imp 11310 89
all 11311
imp 11312 89
* 1 11309
+ 11314 446
= 17 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11313 11320
imp 11321 89
imp 11322 89
imp 11307 11323
imp 11324 89
imp 11325 89
imp 258 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 1155
imp 11335 89
imp 11336 89
imp 11299 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11298 11351
imp 11352 89
imp 11294 11353
imp 11354 89
= 1177 1076
imp 7802 1253
imp 11356 11357
imp 11355 11358
all 11359
all 11360
all 11361
all 11362
all 11363
spec 1262 765 2425
spec 11364 597 11365
spec 11288 446 11366
spec 11220 127 11367
spec 11180 112 11368
spec 11171 17 11369
spec 11138 5 11370
mp 7588 11371 2425
mp 11129 11372 2425
mp 7614 11373 2425
mp 1348 11374 2425
mp 1545 11375 2425
subst 11128 11080 112 11376 11124
subst 11079 11080 11076 11127 11377
imp 7526 7626
imp 5036 10556
imp 11380 89
imp 11381 89
imp 7534 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 7532 11396
imp 11397 89
imp 11379 11398
imp 11399 89
imp 7625 7760
imp 7668 10597
imp 11402 89
imp 11403 89
imp 7634 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 7632 11418
imp 11419 89
imp 11401 11420
imp 11421 89
* 335 597
= 11423 127
imp 5931 11424
imp 7614 11425
imp 7748 11426
imp 11131 11427
imp 11422 11428
imp 7759 7870
imp 7826 7942
imp 11431 89
imp 11432 89
imp 7802 11433
imp 11434 89
imp 11435 89
imp 7768 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 7766 11450
imp 11451 89
imp 11430 11452
imp 11453 89
= 1147 446
imp 7183 11455
imp 1112 11456
imp 11164 11457
imp 11140 11458
imp 11454 11459
all 11460
imp 7869 11181
imp 7936 11188
imp 11463 89
imp 11464 89
imp 7912 11465
imp 11466 89
imp 11467 89
imp 7878 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 7876 11482
imp 11483 89
imp 11462 11484
imp 11485 89
imp 7127 7560
imp 4830 11487
imp 4284 11488
imp 11173 11489
imp 11486 11490
all 11491
all 11492
= 1036 0
imp 7979 11494
* 59 1076
= 11496 17
imp 11497 89
imp 1146 11498
imp 11499 89
imp 11500 89
imp 8045 11501
imp 11502 89
imp 11503 89
imp 8021 11504
imp 11505 89
imp 11506 89
imp 7987 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 7985 11521
imp 11522 89
imp 11495 11523
imp 11524 89
imp 1146 7694
imp 7558 11526
imp 5036 11527
imp 7534 11528
imp 11525 11529
all 11530
all 11531
all 11532
spec 11288 590 11366
spec 11533 127 11534
spec 11493 112 11535
spec 11461 17 11536
spec 11429 5 11537
mp 11400 11538 2425
mp 11129 11539 2425
mp 7614 11540 2425
mp 1348 11541 2425
mp 1545 11542 2425
subst 11078 112 11076 11378 11543
= 1 11077
* 9145 590
spec 11119 590 11120
= 11077 7295
refl 9657
law 11549
subst 11548 69 9145 11112 11550
subst 11078 11546 9584 11547 11551
subst 11545 9657 9584 11552 11550
* 590 9145
* 597 9208
= 11555 1
* 5 7283
* 17 7286
= 11558 70
refl 11557
law 11560
subst 11559 7283 7250 7298 11561
* 9000 17
spec 9178 17 9179
* 9009 17
* 9291 112
= 11566 7360
refl 11565
law 11568
subst 11567 9009 9000 9297 11569
= 1 11566
spec 9440 17 9441
subst 11571 11565 11554 11572 11569
subst 11556 11565 11563 11570 11573
subst 11556 11563 11557 11564 11574
subst 11556 11557 9584 11562 11575
= 11074 7294
* 590 69
refl 11578
law 11579
subst 11577 69 9145 11112 11580
subst 11075 11554 9584 11576 11581
subst 11075 9584 9657 11553 11582
subst 11075 9657 11076 11544 11583
subst 11073 69 193 2425 11584
mp 11060 11072 11585
mp 11057 2425 11586
intro 11587
gen 11588
mp 11021 11056 11589
intro 11590
dne 11591
mp 11018 2425 11592
intro 11593
gen 11594
mp 11016 11017 11595
intro 11596
dne 11597
mp 11014 2425 11598
intro 11599
gen 11600
mp 5933 5934 11601
intro 11602
dne 11603
mp 4348 2425 11604
intro 11605
gen 11606
mp 5933 5934 11607
intro 11608
dne 11609
mp 37 2425 11610
intro 11611
gen 11612
mp 1310 4370 11613
intro 11614
dne 11615
mp 104 2425 11616
intro 11617
spec 5566 1 5567
mp 1305 11619 2425
mp 1427 11620 2425
subst 3021 1 0 11621 3030
subst 3020 0 1 11622 5570
mp 104 2425 11623
intro 11624
mp 4347 11618 11625
intro 11626
dne 11627
intro 11628
intro 11629
gen 11630
gen 11631
gen 11632
gen 11633
mp 1433 11013 11634
intro 11635
mp 1268 2425 2425
intro 11637
intro 11638
mp 1295 2425 11639
intro 11640
dne 11641
mp 1267 11642 2425
intro 11643
intro 11644
gen 11645
gen 11646
gen 11647
mp 1301 11636 11648
intro 11649
mp 1173 2425 2425
intro 11651
intro 11652
mp 1175 2425 11653
intro 11654
dne 11655
mp 1034 11656 10907
= 11080 112
= 11081 127
* 127 112
* 11660 597
= 11661 446
* 9605 765
= 11663 590
* 9384 798
= 11665 1
= 1 597
= 4991 1050
imp 11668 89
all 11669
imp 11670 89
+ 1055 798
= 17 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11671 11677
imp 11678 89
imp 11679 89
imp 1045 11680
imp 11681 89
imp 11682 89
imp 258 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
= 6437 4259
imp 11692 89
all 11693
imp 11694 89
+ 4264 1036
= 17 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11695 11701
imp 11702 89
imp 11703 89
imp 4256 11704
imp 11705 89
imp 11706 89
imp 258 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
= 740 4259
imp 11716 89
all 11717
imp 11718 89
+ 4264 112
= 17 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11719 11725
imp 11726 89
imp 11727 89
imp 4256 11728
imp 11729 89
imp 11730 89
imp 258 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
= 597 1
imp 11739 11740
imp 11715 11741
= 740 5011
imp 11743 89
all 11744
imp 11745 89
+ 5016 112
= 17 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
imp 11754 89
imp 5009 11755
imp 11756 89
imp 11757 89
imp 258 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 104
imp 7692 11767
all 11768
spec 1020 1036 2425
spec 11769 590 11770
spec 11742 17 11771
mp 11691 11772 2425
mp 1075 11773 2425
refl 590
law 11775
subst 11667 590 17 11774 11776
* 8998 798
= 11778 112
= 1 590
= 4238 1087
imp 11781 89
all 11782
imp 11783 89
+ 1092 765
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 89
imp 1083 11793
imp 11794 89
imp 11795 89
imp 258 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
= 740 1050
imp 11805 89
all 11806
imp 11807 89
+ 1055 112
= 17 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11808 11814
imp 11815 89
imp 11816 89
imp 1045 11817
imp 11818 89
imp 11819 89
imp 258 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
= 590 1
imp 11828 11829
imp 11691 11830
imp 11739 104
imp 7558 11832
all 11833
spec 1020 798 2425
spec 11834 446 11835
spec 11831 5 11836
mp 11804 11837 2425
mp 1112 11838 2425
refl 446
law 11840
subst 11780 446 5 11839 11841
* 70 798
= 11843 112
= 1 446
= 1023 1323
imp 11846 89
all 11847
imp 11848 89
+ 1328 597
= 17 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11849 11855
imp 11856 89
imp 11857 89
imp 1320 11858
imp 11859 89
imp 11860 89
imp 258 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
= 4238 1601
imp 11870 89
all 11871
imp 11872 89
+ 1606 765
= 17 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
imp 11881 89
imp 1598 11882
imp 11883 89
imp 11884 89
imp 258 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
= 446 1
imp 7071 11894
imp 11893 11895
= 740 1087
imp 11897 89
all 11898
imp 11899 89
+ 1092 112
= 17 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11900 11906
imp 11907 89
imp 11908 89
imp 1083 11909
imp 11910 89
imp 11911 89
imp 258 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 104
imp 1112 11921
all 11922
spec 1020 597 2425
spec 11923 127 11924
spec 11896 1 11925
mp 11869 11926 2425
imp 589 297
all 11928
all 11929
* 380 5
s 11931
= 637 11932
imp 11933 89
all 11934
imp 11935 89
* 1 11932
+ 11937 127
= 17 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11936 11943
imp 11944 89
imp 11945 89
imp 11930 11946
imp 11947 89
imp 11948 89
imp 258 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
+ 798 597
= 1035 11958
+ 1 127
+ 1 765
= 11960 11961
= 127 765
imp 11962 11963
= 10138 13
= 446 5
imp 11965 11966
all 11967
spec 46 112 2425
spec 11968 597 11969
spec 11964 798 11970
+ 1036 127
= 11972 1
+ 1036 765
= 1 11974
refl 11958
law 11976
subst 11975 11958 1036 2425 11977
subst 11973 1036 11958 11978 2425
mp 11959 11971 11979
subst 11957 112 597 11980 2425
mp 7127 11927 11981
refl 127
law 11983
subst 11845 127 1 11982 11984
subst 11844 1 127 11985 2425
subst 11779 5 446 11842 11986
subst 11666 17 590 11777 11987
intro 11988
mp 1148 2425 2425
intro 11990
intro 11991
mp 1150 2425 11992
intro 11993
dne 11994
mp 1148 11989 11995
intro 11996
intro 10980
intro 11998
mp 1150 2425 11999
intro 12000
dne 12001
mp 1146 11997 12002
intro 12003
mp 1151 2425 2425
intro 12005
intro 12006
mp 1153 2425 12007
intro 12008
dne 12009
mp 1151 12004 12010
intro 12011
mp 1112 2425 2425
intro 12013
intro 12014
mp 1153 2425 12015
intro 12016
dne 12017
mp 1112 12012 12018
intro 12019
mp 1154 2425 2425
intro 12021
intro 12022
mp 1156 2425 12023
intro 12024
dne 12025
mp 1154 12020 12026
intro 12027
mp 1075 2425 2425
intro 12029
intro 12030
mp 1156 2425 12031
intro 12032
dne 12033
mp 1075 12028 12034
intro 12035
mp 1157 2425 2425
intro 12037
intro 12038
mp 1159 2425 12039
intro 12040
dne 12041
mp 1157 12036 12042
intro 12043
mp 1037 2425 2425
intro 12045
intro 12046
mp 1159 2425 12047
intro 12048
dne 12049
mp 1037 12044 12050
intro 12051
mp 1160 12052 2425
mp 11664 2425 12053
intro 12054
gen 12055
mp 1162 2425 12056
intro 12057
dne 12058
mp 11662 2425 12059
intro 12060
gen 12061
mp 1165 2425 12062
intro 12063
dne 12064
mp 11659 2425 12065
intro 12066
gen 12067
mp 1168 2425 12068
intro 12069
dne 12070
mp 11658 2425 12071
intro 12072
gen 12073
mp 1171 11657 12074
intro 12075
dne 12076
intro 12077
intro 12078
intro 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
gen 12085
gen 12086
gen 12087
gen 12088
mp 1263 11650 12089
intro 12090
= 169 1022
imp 12092 89
all 12093
imp 12094 89
imp 12095 297
all 12096
all 12097
* 1745 5
s 12099
= 637 12100
imp 12101 89
all 12102
imp 12103 89
* 1 12100
+ 12105 127
= 17 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12104 12111
imp 12112 89
imp 12113 89
imp 12098 12114
imp 12115 89
imp 12116 89
imp 258 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
= 740 12100
imp 12126 89
all 12127
imp 12128 89
+ 12105 112
= 17 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 89
imp 12098 12138
imp 12139 89
imp 12140 89
imp 258 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 104
imp 12125 12150
all 12151
all 12152
imp 1020 12153
all 12154
imp 917 104
imp 2050 12156
all 12157
all 12158
ind 1020
spec 919 1 2425
mp 917 12161 2425
subst 3021 1 51 12162 3030
spec 919 5 2425
mp 2050 12164 2425
subst 3020 51 1 12163 12165
intro 12166
intro 12167
gen 12168
gen 12169
mp 12159 12160 12170
= 17 385
imp 12172 89
imp 1146 12173
imp 12174 89
imp 12175 89
all 12176
= 169 1222
imp 12178 89
all 12179
imp 12180 89
imp 12181 297
all 12182
all 12183
* 4550 5
s 12185
= 740 12186
imp 12187 89
all 12188
imp 12189 89
* 1 12186
+ 12191 112
= 17 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12190 12197
imp 12198 89
imp 12199 89
imp 12184 12200
imp 12201 89
imp 12202 89
imp 258 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
= 5 646
imp 12212 89
imp 4092 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12211 12218
spec 988 17 2425
spec 12219 5 12220
mp 12125 12221 2425
= 17 646
imp 12223 89
imp 4092 12224
imp 12225 89
imp 12226 89
all 12227
= 637 12186
imp 12229 89
all 12230
imp 12231 89
+ 12191 127
= 17 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
imp 12240 89
imp 12184 12241
imp 12242 89
imp 12243 89
imp 258 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
= 740 3511
imp 12253 89
all 12254
imp 12255 89
+ 3516 112
= 17 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12256 12262
imp 12263 89
imp 12264 89
imp 3508 12265
imp 12266 89
imp 12267 89
imp 258 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
= 5 6023
imp 12277 89
imp 5931 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12276 12283
spec 988 112 2425
spec 12284 5 12285
mp 12252 12286 2425
= 7235 1
mp 12223 2425 2425
intro 12289
intro 12290
mp 12225 2425 12291
intro 12292
dne 12293
subst 4372 17 646 12294 4374
= 7235 6023
imp 5931 3020
imp 1511 12297
imp 7183 104
imp 1372 12299
all 12300
spec 12301 5 2425
spec 12298 1 12302
= 112 643
imp 12304 89
imp 1545 12305
mp 1545 2425 2425
intro 12307
intro 12308
mp 12306 2425 12309
intro 12310
dne 12311
mp 1545 12303 12312
mp 4092 2425 2425
intro 12314
intro 12315
mp 12225 2425 12316
intro 12317
dne 12318
mp 4092 12313 12319
refl 643
law 12321
subst 12296 5 1 12320 12322
subst 12288 646 17 12295 12323
mp 12304 2425 2425
intro 12325
intro 12326
mp 12306 2425 12327
intro 12328
dne 12329
subst 11079 643 17 12324 12330
mp 4348 2425 12331
intro 12332
gen 12333
mp 12228 12287 12334
intro 12335
dne 12336
mp 37 2425 12337
intro 12338
gen 12339
mp 12177 12222 12340
intro 12341
dne 12342
intro 12343
intro 12344
gen 12345
gen 12346
intro 12347
gen 12348
mp 12155 12171 12349
mp 1021 12091 12350
intro 12351
imp 944 326
all 12353
imp 991 12354
all 12355
imp 917 326
all 12357
ind 991
spec 317 0 2425
subst 326 51 1 12163 12360
intro 12361
gen 12362
mp 12358 12359 12363
= 5 385
imp 12365 89
imp 1146 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12149 12371
spec 988 5 2425
spec 12372 1 12373
mp 944 12374 2425
subst 5203 5 979 2425 5443
= 313 636
imp 12377 89
all 12378
imp 12379 89
= 313 643
imp 12381 89
all 12382
imp 12383 89
imp 326 12384
imp 12380 12385
spec 333 168 2425
spec 12386 1 12387
spec 317 17 2425
mp 3904 12388 12389
imp 1146 326
spec 12391 1 2425
mp 978 12392 2425
mp 326 12390 12393
subst 326 979 5 12376 12394
intro 12395
mp 980 2425 2425
intro 12397
intro 12398
mp 982 2425 12399
intro 12400
dne 12401
mp 980 12396 12402
intro 12403
mp 978 2425 2425
intro 12405
intro 12406
mp 982 2425 12407
intro 12408
dne 12409
mp 978 12404 12410
intro 12411
mp 983 12412 2425
mp 322 2425 12413
intro 12414
gen 12415
mp 985 12375 12416
intro 12417
dne 12418
intro 12419
gen 12420
intro 12421
gen 12422
mp 12356 12364 12423
mp 992 12352 12424
intro 12425
imp 12177 89
= 112 646
imp 12428 89
imp 4092 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
s 7235
= 7 12435
imp 12436 89
all 12437
imp 12438 89
* 1 12435
+ 12440 5
= 112 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 12439 12446
imp 12447 89
imp 12448 89
all 12449
= 446 270
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 268 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
all 12460
spec 417 5 2425
spec 12461 1 12462
spec 415 112 12463
= 127 6023
imp 12465 89
imp 5931 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
spec 12469 1 2425
= 127 251
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 249 12477
imp 12478 89
= 590 270
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 268 12484
imp 12485 89
= 590 289
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 287 12491
imp 12492 89
imp 12486 12493
imp 1116 12494
all 12495
all 12496
= 169 1121
imp 12498 89
all 12499
imp 12500 89
+ 1126 17
= 127 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12501 12507
imp 12508 89
imp 12509 89
imp 12497 12510
imp 12511 89
imp 12512 89
imp 12479 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
spec 4090 17 2425
s 7262
= 243 12520
imp 12521 89
all 12522
imp 12523 89
* 1 12520
+ 12525 51
= 112 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12524 12531
imp 12532 89
* 281 127
s 12534
= 280 12535
imp 12536 89
all 12537
imp 12538 89
* 1 12535
+ 12540 278
= 446 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12539 12546
imp 12547 89
imp 822 12548
imp 948 12549
all 12550
all 12551
imp 12552 12449
imp 12553 89
imp 12554 89
imp 12533 12555
imp 12556 89
spec 12516 5 2425
mp 12533 2425 2425
= 740 1222
imp 12560 89
all 12561
imp 12562 89
= 7 462
imp 12564 89
all 12565
imp 12566 89
* 1 462
+ 12568 5
= 590 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12567 12574
imp 12575 89
+ 11932 1
* 3894 446
s 12578
= 12577 12579
imp 12580 89
all 12581
imp 12582 89
* 1 12579
+ 12584 11931
= 590 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12583 12590
imp 12591 89
imp 12576 12592
imp 12563 12593
* 281 590
s 12595
= 280 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 278
= 597 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
imp 606 12609
imp 3505 12610
all 12611
spec 12612 5 2425
spec 12594 1 12613
= 4800 1022
imp 12615 89
all 12616
imp 12617 89
= 740 765
imp 12619 89
all 12620
imp 12621 89
= 6998 5
imp 12623 89
all 12624
imp 12625 89
imp 12626 10326
imp 12622 12627
spec 10331 590 10332
spec 12628 848 12629
mp 948 12630 2425
spec 102 590 2425
mp 12618 12631 12632
mp 12095 12614 12633
mp 822 12634 2425
intro 12635
intro 12636
gen 12637
gen 12638
mp 12552 2425 12639
mp 12448 12640 2425
intro 12641
mp 12554 12559 12642
intro 12643
mp 12557 12558 12644
intro 12645
mp 12518 12519 12646
intro 12647
mp 4092 2425 12648
+ 953 1
* 1745 17
s 12651
= 12650 12652
imp 12653 89
all 12654
imp 12655 89
* 1 12652
+ 12657 952
= 112 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12656 12663
imp 12664 89
= 637 12652
imp 12666 89
all 12667
imp 12668 89
+ 12657 127
= 112 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
* 4550 112
s 12678
= 1046 12679
imp 12680 89
all 12681
imp 12682 89
* 1 12679
+ 12684 446
= 127 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12683 12690
imp 12691 89
= 7 12679
imp 12693 89
all 12694
imp 12695 89
+ 12684 5
= 127 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12696 12702
imp 12703 89
imp 12704 11079
imp 12692 12705
* 3509 127
s 12707
= 169 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 17
= 446 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
= 7 12708
imp 12722 89
all 12723
imp 12724 89
+ 12713 5
= 446 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 12725 12731
imp 12732 89
imp 12733 104
imp 12721 12734
all 12735
= 169 462
imp 12737 89
all 12738
imp 12739 89
+ 12568 17
= 590 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12740 12746
imp 12747 89
imp 12576 104
imp 12748 12749
all 12750
all 12751
= 597 540
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 538 12757
imp 12758 89
= 597 692
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 691 12764
imp 12765 89
imp 12766 104
imp 12759 12767
all 12768
all 12769
all 12770
spec 705 17 2425
spec 12771 5 12772
spec 12752 636 12773
spec 12736 112 12774
spec 12706 646 12775
mp 12677 12776 2425
= 1046 638
imp 12778 89
all 12779
imp 12780 89
= 4131 848
imp 12782 89
all 12783
imp 12784 89
s 7238
= 7 12786
imp 12787 89
all 12788
imp 12789 89
* 1 12786
+ 12791 5
= 127 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12790 12797
imp 12798 89
+ 1121 1
= 12800 12679
imp 12801 89
all 12802
imp 12803 89
+ 12684 1120
= 127 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12804 12810
imp 12811 89
imp 12799 12812
imp 12785 12813
imp 12095 12549
all 12815
spec 12816 127 2425
spec 12814 1 12817
spec 92 636 2425
mp 12781 12818 12819
mp 12448 12820 2425
mp 12665 12777 12821
mp 12428 12649 12822
intro 12823
mp 12431 12472 12824
intro 12825
mp 12471 2425 12826
intro 12827
gen 12828
mp 12450 12464 12829
intro 12830
dne 12831
intro 12832
mp 932 2425 2425
intro 12834
intro 12835
mp 934 2425 12836
intro 12837
dne 12838
mp 932 12833 12839
intro 12840
mp 855 2425 2425
intro 12842
intro 12843
mp 934 2425 12844
intro 12845
dne 12846
mp 855 12841 12847
intro 12848
mp 935 2425 2425
intro 12850
intro 12851
mp 937 2425 12852
intro 12853
dne 12854
mp 935 12849 12855
intro 12856
mp 258 2425 2425
intro 12858
intro 12859
mp 937 2425 12860
intro 12861
dne 12862
mp 258 12857 12863
intro 12864
mp 938 12865 2425
mp 12434 2425 12866
intro 12867
gen 12868
mp 940 2425 12869
intro 12870
dne 12871
mp 12427 2425 12872
intro 12873
gen 12874
mp 943 2425 12875
intro 12876
dne 12877
intro 12878
gen 12879
gen 12880
mp 989 12426 12881
intro 12882
= 5 51
= 17 51
= 637 12520
imp 12886 89
all 12887
imp 12888 89
+ 12525 127
= 112 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
= 7 12520
imp 12898 89
all 12899
imp 12900 89
+ 12525 5
= 112 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12901 12907
imp 12908 89
imp 12909 4352
imp 12897 12910
s 7265
= 169 12912
imp 12913 89
all 12914
imp 12915 89
* 1 12912
+ 12917 17
= 127 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12916 12923
imp 12924 89
= 7 12912
imp 12926 89
all 12927
imp 12928 89
+ 12917 5
= 127 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12929 12935
imp 12936 89
imp 12937 104
imp 12925 12938
all 12939
= 590 540
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 538 12945
imp 12946 89
= 590 692
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 691 12952
imp 12953 89
imp 12954 104
imp 12947 12955
all 12956
all 12957
all 12958
spec 705 5 2425
spec 12959 1 12960
spec 703 0 12961
spec 12940 17 12962
spec 12911 51 12963
mp 905 12964 2425
mp 258 12965 2425
intro 12966
mp 905 2425 2425
intro 12968
intro 12969
mp 907 2425 12970
intro 12971
dne 12972
mp 905 12967 12973
intro 12974
mp 300 2425 2425
intro 12976
intro 12977
mp 907 2425 12978
intro 12979
dne 12980
mp 300 12975 12981
intro 12982
mp 908 2425 2425
intro 12984
intro 12985
mp 910 2425 12986
intro 12987
dne 12988
mp 908 12983 12989
intro 12990
mp 910 2425 12860
intro 12992
dne 12993
mp 258 12991 12994
intro 12995
mp 911 12996 2425
mp 12885 2425 12997
intro 12998
gen 12999
mp 913 2425 13000
intro 13001
dne 13002
mp 12884 2425 13003
intro 13004
gen 13005
mp 916 2425 13006
intro 13007
dne 13008
intro 13009
gen 13010
mp 920 12883 13011
intro 13012
imp 944 89
all 13014
imp 13015 89
imp 892 13016
all 13017
imp 917 89
all 13019
imp 13020 89
ind 892
spec 13019 51 2425
mp 312 13023 2425
intro 13024
mp 13021 13022 13025
imp 12149 89
all 13027
imp 13028 89
spec 13027 58 2425
* 638 112
s 13031
+ 13032 1
= 13033 12100
imp 13034 89
all 13035
imp 13036 89
+ 12105 13031
= 17 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
imp 13045 89
imp 12098 13046
imp 13047 89
imp 13048 89
imp 258 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 978 13057
spec 888 5 2425
spec 13058 1 13059
mp 847 13060 2425
mp 886 13030 13061
intro 13062
mp 13029 2425 13063
intro 13064
gen 13065
mp 891 2425 13066
intro 13067
dne 13068
intro 13069
gen 13070
mp 13018 13026 13071
mp 893 13013 13072
intro 13073
* 638 127
s 13075
+ 13076 1
= 13077 12100
imp 13078 89
all 13079
imp 13080 89
+ 12105 13075
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 12098 13090
imp 13091 89
imp 13092 89
imp 258 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
* 848 446
s 13102
+ 13103 1
= 13104 12186
imp 13105 89
all 13106
imp 13107 89
+ 12191 13102
= 17 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
imp 13116 89
imp 12184 13117
imp 13118 89
imp 13119 89
imp 258 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
= 7 459
imp 13129 89
all 13130
imp 13131 89
* 1 459
+ 13133 5
= 590 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13132 13139
imp 13140 89
imp 13141 277
imp 12181 13142
all 13143
all 13144
imp 13145 89
imp 13116 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 606 277
imp 3505 13154
all 13155
all 13156
imp 13157 89
imp 12264 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
* 380 17
= 798 767
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 764 13172
imp 13173 89
imp 13174 277
imp 758 13175
all 13176
all 13177
imp 13178 89
imp 754 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
all 13187
all 13188
spec 790 5 2425
spec 13189 1 13190
spec 788 380 13191
spec 13166 13167 13192
* 1022 590
s 13194
+ 13195 1
= 13196 3511
imp 13197 89
all 13198
imp 13199 89
+ 3516 13194
= 17 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13200 13206
imp 13207 89
imp 13208 89
imp 3508 13209
imp 13210 89
imp 13211 89
imp 258 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
* 1222 597
s 13221
+ 13222 1
= 13223 3680
imp 13224 89
all 13225
imp 13226 89
+ 3685 13221
= 17 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13227 13233
imp 13234 89
imp 13235 89
imp 3677 13236
imp 13237 89
imp 13238 89
imp 258 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
= 112 251
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 249 13252
imp 13253 89
= 446 289
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 287 13259
imp 13260 89
imp 12457 13261
imp 3505 13262
all 13263
all 13264
= 112 13201
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13200 13270
imp 13271 89
imp 13272 89
imp 13265 13273
imp 13274 89
imp 13275 89
imp 13254 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
spec 13245 5 2425
spec 13279 1 2425
= 243 12912
imp 13284 89
all 13285
imp 13286 89
+ 12917 51
= 127 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13287 13293
imp 13294 89
= 313 848
imp 13296 89
all 13297
imp 13298 89
= 313 1022
imp 13300 89
all 13301
imp 13302 89
* 51 127
s 13304
= 7 13305
imp 13306 89
all 13307
imp 13308 89
* 1 13305
+ 13310 5
= 446 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13309 13316
imp 13317 89
imp 13318 12909
imp 13303 13319
spec 13144 0 2425
spec 13320 51 13321
spec 317 446 2425
mp 13299 13322 13323
mp 13295 13324 2425
mp 258 2425 13325
= 5 597
imp 13327 89
* 281 446
s 13329
= 280 13330
imp 13331 89
all 13332
imp 13333 89
* 1 13330
+ 13335 278
= 590 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13334 13341
imp 13342 89
= 3660 1222
imp 13344 89
all 13345
imp 13346 89
= 3895 1187
imp 13348 89
all 13349
imp 13350 89
* 3894 590
s 13352
= 7 13353
imp 13354 89
all 13355
imp 13356 89
* 1 13353
+ 13358 5
= 597 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13357 13364
imp 13365 89
* 3894 127
s 13367
= 7 13368
imp 13369 89
all 13370
imp 13371 89
* 1 13368
+ 13373 5
= 446 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13372 13379
imp 13380 89
imp 13366 13381
imp 13351 13382
imp 774 13141
imp 3674 13384
all 13385
spec 13386 6 2425
spec 13383 58 13387
= 3895 6
imp 13389 89
all 13390
imp 13391 89
imp 10326 13392
spec 175 6 2425
spec 13393 597 13394
mp 1116 13395 2425
mp 13347 13388 13396
= 740 798
imp 13398 89
all 13399
imp 13400 89
* 380 590
s 13402
= 7 13403
imp 13404 89
all 13405
imp 13406 89
* 1 13403
+ 13408 5
= 597 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13407 13414
imp 13415 89
= 12577 13353
imp 13417 89
all 13418
imp 13419 89
+ 13358 11931
= 597 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13420 13426
imp 13427 89
imp 13416 13428
imp 13401 13429
* 281 597
s 13431
= 280 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 278
= 765 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
imp 774 13445
imp 1218 13446
all 13447
spec 13448 5 2425
spec 13430 1 13449
mp 1116 13450 2425
all 13386
imp 1899 808
all 13453
all 13454
= 740 1187
imp 13456 89
all 13457
imp 13458 89
imp 699 13416
imp 13459 13460
imp 13455 13461
* 168 798
s 13463
= 7 13464
imp 13465 89
all 13466
imp 13467 89
* 1 13464
+ 13469 5
= 1036 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13468 13475
imp 13476 89
imp 13477 774
imp 1689 13478
all 13479
all 13480
imp 13141 774
imp 3674 13482
imp 13481 13483
all 13484
* 168 1036
s 13486
= 7 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 5
= 1179 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
imp 13500 807
imp 589 13501
all 13502
all 13503
imp 606 807
imp 815 13505
imp 13504 13506
all 13507
all 13508
* 168 1179
s 13510
= 7 13511
imp 13512 89
all 13513
imp 13514 89
* 1 13511
+ 13516 5
= 1084 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 13515 13522
imp 13523 89
= 1036 599
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 596 13529
imp 13530 89
imp 13524 13531
imp 589 13532
all 13533
all 13534
= 765 718
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 716 13540
imp 13541 89
imp 13542 13477
imp 815 13543
imp 13535 13544
all 13545
all 13546
all 13547
* 168 1084
s 13549
= 7 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 5
= 1047 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
imp 13563 606
imp 589 13564
all 13565
all 13566
imp 822 13500
imp 815 13568
imp 13567 13569
all 13570
all 13571
all 13572
all 13573
= 1076 800
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 797 13579
imp 13580 89
imp 13581 606
imp 589 13582
all 13583
all 13584
= 1084 599
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 596 13590
imp 13591 89
imp 822 13592
imp 815 13593
imp 13585 13594
all 13595
all 13596
all 13597
all 13598
all 13599
spec 831 446 2425
spec 13600 127 13601
spec 13574 112 13602
spec 13548 17 13603
spec 13509 1022 13604
spec 13485 5 13605
spec 13462 1 13606
mp 13452 13607 2425
mp 12181 13608 2425
mp 277 13609 2425
mp 13141 13451 13610
mp 13343 13397 13611
intro 13612
= 25 765
imp 13614 89
all 13615
imp 13616 89
imp 3020 89
imp 13618 10326
imp 121 13619
spec 210 5 2425
spec 13620 597 13621
= 740 6
imp 13623 89
all 13624
imp 13625 89
imp 13626 121
spec 349 5 2425
spec 13627 597 13628
mp 12181 13629 2425
mp 13617 13622 13630
mp 13328 13631 2425
mp 1116 13613 13632
mp 296 2425 13633
intro 13634
* 6 17
s 13636
+ 13637 1
* 3493 127
s 13639
= 13638 13640
imp 13641 89
all 13642
imp 13643 89
* 1 13640
+ 13645 13636
= 446 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13644 13651
imp 13652 89
subst 5203 5 597 2425 5443
+ 1189 1
* 1903 127
s 13656
= 13655 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 1188
= 446 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
= 7 6029
imp 13671 89
all 13672
imp 13673 89
* 1 6029
+ 13675 5
= 127 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13674 13681
imp 13682 89
= 1023 6029
imp 13684 89
all 13685
imp 13686 89
+ 13675 597
= 127 13688
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13687 13693
imp 13694 89
= 4238 6056
imp 13696 89
all 13697
imp 13698 89
* 1 6056
+ 13700 765
= 446 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13699 13706
imp 13707 89
= 7 6056
imp 13709 89
all 13710
imp 13711 89
+ 13700 5
= 446 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 11740
imp 13708 13721
= 169 6083
imp 13723 89
all 13724
imp 13725 89
* 1 6083
+ 13727 17
= 590 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13726 13733
imp 13734 89
= 7 6083
imp 13736 89
all 13737
imp 13738 89
+ 13727 5
= 590 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
imp 13747 104
imp 13735 13748
all 13749
= 169 13403
imp 13751 89
all 13752
imp 13753 89
+ 13408 17
= 597 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
imp 13416 104
imp 13762 13763
all 13764
all 13765
= 765 540
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 538 13771
imp 13772 89
= 765 692
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 691 13778
imp 13779 89
imp 13780 104
imp 13773 13781
all 13782
all 13783
all 13784
spec 705 112 2425
spec 13785 17 13786
spec 13766 597 13787
spec 13750 590 13788
spec 13722 1 13789
* 1222 446
s 13791
= 1023 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 597
= 590 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
= 4238 1222
imp 13806 89
all 13807
imp 13808 89
= 4991 1187
imp 13810 89
all 13811
imp 13812 89
* 1187 590
s 13814
= 7 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 5
= 597 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
imp 13828 13720
imp 13813 13829
spec 13386 597 2425
spec 13830 590 13831
spec 92 1022 2425
mp 13809 13832 13833
mp 13805 13834 2425
mp 13695 13790 13835
= 169 503
imp 13837 89
all 13838
imp 13839 89
* 1 503
+ 13841 17
= 446 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
subst 13849 5 597 2425 2425
mp 13683 13836 13850
subst 13670 590 1 13851 2425
subst 13653 597 5 13654 13852
mp 296 2425 13853
intro 13854
mp 13328 13635 13855
intro 13856
dne 13857
intro 13858
intro 13859
gen 13860
gen 13861
mp 12184 2425 13862
mp 13116 13863 2425
intro 13864
mp 13119 13326 13865
intro 13866
mp 13122 13283 13867
intro 13868
mp 13281 13282 13869
intro 13870
intro 13871
mp 13145 2425 2425
intro 13873
intro 13874
mp 13147 2425 13875
intro 13876
dne 13877
mp 13145 13872 13878
intro 13879
mp 13116 2425 2425
intro 13881
intro 13882
mp 13147 2425 13883
intro 13884
dne 13885
mp 13116 13880 13886
intro 13887
mp 13148 13888 2425
mp 13247 2425 13889
intro 13890
gen 13891
mp 13150 2425 13892
intro 13893
dne 13894
mp 13220 2425 13895
intro 13896
gen 13897
mp 13153 13193 13898
intro 13899
dne 13900
intro 13901
mp 754 2425 2425
intro 13903
intro 13904
mp 837 2425 13905
intro 13906
dne 13907
mp 754 13902 13908
intro 13909
mp 835 2425 2425
intro 13911
intro 13912
mp 837 2425 13913
intro 13914
dne 13915
mp 835 13910 13916
intro 13917
mp 838 2425 2425
intro 13919
intro 13920
mp 840 2425 13921
intro 13922
dne 13923
mp 838 13918 13924
intro 13925
mp 840 2425 12860
intro 13927
dne 13928
mp 258 13926 13929
intro 13930
mp 841 13931 2425
mp 13128 2425 13932
intro 13933
gen 13934
mp 843 2425 13935
intro 13936
dne 13937
mp 13101 2425 13938
intro 13939
gen 13940
mp 846 2425 13941
intro 13942
dne 13943
intro 13944
gen 13945
gen 13946
mp 889 13074 13947
intro 13948
* 380 597
s 13950
= 7 13951
imp 13952 89
all 13953
imp 13954 89
* 1 13951
+ 13956 5
= 765 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 13955 13962
imp 13963 89
imp 13964 89
all 13965
imp 807 89
all 13967
imp 13968 89
= 1036 270
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 268 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
all 13979
spec 417 590 2425
spec 13980 446 13981
spec 13969 5 13982
= 169 13951
imp 13984 89
all 13985
imp 13986 89
+ 13956 17
= 765 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
* 636 765
s 13996
= 7 13997
imp 13998 89
all 13999
imp 14000 89
* 1 13997
+ 14002 5
= 798 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14001 14008
imp 14009 89
* 636 590
s 14011
= 169 14012
imp 14013 89
all 14014
imp 14015 89
* 1 14012
+ 14017 17
= 597 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 14016 14023
imp 14024 89
= 7 14012
imp 14026 89
all 14027
imp 14028 89
+ 14017 5
= 597 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 14029 14035
imp 14036 89
imp 14037 104
imp 14025 14038
* 638 597
s 14040
= 169 14041
imp 14042 89
all 14043
imp 14044 89
* 1 14041
+ 14046 17
= 765 14047
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14045 14052
imp 14053 89
= 7 14041
imp 14055 89
all 14056
imp 14057 89
+ 14046 5
= 765 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14066 104
imp 14054 14067
all 14068
* 380 765
s 14070
= 169 14071
imp 14072 89
all 14073
imp 14074 89
* 1 14071
+ 14076 17
= 798 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14075 14082
imp 14083 89
= 7 14071
imp 14085 89
all 14086
imp 14087 89
+ 14076 5
= 798 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
imp 14096 104
imp 14084 14097
all 14098
all 14099
= 1036 540
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 538 14105
imp 14106 89
= 1036 692
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 691 14112
imp 14113 89
imp 14114 104
imp 14107 14115
all 14116
all 14117
all 14118
spec 705 446 2425
spec 14119 127 14120
spec 14100 17 14121
spec 14069 1 14122
spec 14039 5 14123
imp 14010 14037
imp 1683 14125
imp 758 13478
all 14127
spec 14128 17 2425
spec 14126 1 14129
mp 1893 14130 2425
mp 13964 14131 2425
mp 12576 14124 14132
mp 12748 14133 2425
subst 14010 1 5 14134 2425
mp 13995 2425 14135
intro 14136
gen 14137
mp 13966 13983 14138
intro 14139
dne 14140
intro 14141
intro 14142
intro 14143
gen 14144
gen 14145
gen 14146
gen 14147
gen 14148
gen 14149
gen 14150
mp 832 13949 14151
intro 14152
imp 445 365
imp 326 14154
all 14155
+ 446 17
+ 14157 1
= 14158 5
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14156 14163
imp 14164 89
imp 14165 89
imp 326 14166
imp 14167 89
imp 14168 89
all 14169
+ 1312 1
= 14171 5
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 368 14176
imp 14177 89
imp 14178 89
imp 326 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
spec 378 113 2425
spec 14184 5 14185
imp 807 277
imp 948 14187
all 14188
all 14189
imp 14190 89
imp 1004 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 774 725
imp 758 14200
all 14201
all 14202
imp 14203 89
all 14204
imp 3000 365
imp 326 14206
all 14207
= 1030 5
imp 14209 89
all 14210
imp 14211 89
imp 807 725
imp 948 14213
all 14214
all 14215
imp 14216 89
all 14217
imp 14218 89
imp 14212 14219
imp 14208 14220
imp 326 14221
imp 13477 725
imp 589 14223
all 14224
all 14225
imp 14226 89
all 14227
imp 14228 89
imp 10883 14229
imp 368 14230
imp 326 14231
all 14232
= 1179 599
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 596 14238
imp 14239 89
imp 14240 725
imp 589 14241
all 14242
all 14243
imp 14244 89
all 14245
imp 14246 89
imp 12626 14247
imp 368 14248
imp 326 14249
all 14250
all 14251
spec 738 127 2425
spec 14252 112 14253
spec 14233 17 14254
spec 14222 1 14255
mp 326 14256 2425
mp 14156 14257 2425
= 2510 14157
imp 14259 89
all 14260
imp 14261 89
= 1030 1312
imp 14263 89
all 14264
imp 14265 89
imp 14175 14212
imp 14266 14267
= 4800 17
imp 14269 89
all 14270
imp 14271 89
imp 108 10883
imp 14272 14273
all 14274
spec 125 127 2425
spec 14275 7412 14276
spec 14268 1 14277
= 7412 7412
spec 14260 5 2425
refl 7412
law 14281
mp 14279 14280 14282
intro 14283
mp 14262 14278 14284
mp 14162 14285 2425
mp 2514 14258 14286
imp 13477 277
imp 1116 14288
all 14289
all 14290
imp 14291 89
imp 4017 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
= 637 13032
imp 14301 89
all 14302
imp 14303 89
* 1 13032
+ 14305 127
= 5 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14304 14311
imp 14312 89
= 127 13134
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 13132 14318
imp 14319 89
= 112 13134
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 13132 14325
imp 14326 89
imp 14320 14327
imp 948 14328
all 14329
all 14330
imp 14331 89
imp 14313 14332
imp 14333 89
imp 14334 89
all 14335
imp 3000 494
imp 326 14337
all 14338
= 8 590
imp 14340 89
all 14341
imp 14342 89
imp 14343 575
imp 326 14344
all 14345
* 848 127
s 14347
= 169 14348
imp 14349 89
all 14350
imp 14351 89
* 1 14348
+ 14353 17
= 5 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14352 14359
imp 14360 89
= 446 599
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 596 14366
imp 14367 89
imp 14368 613
imp 1116 14369
all 14370
all 14371
imp 14372 89
imp 14361 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 361 14378
imp 14346 14379
imp 571 14380
imp 361 450
imp 326 14382
all 14383
= 5 12741
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 12740 14389
imp 14390 89
= 590 767
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 764 14396
imp 14397 89
= 112 767
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 764 14403
imp 14404 89
imp 14398 14405
imp 589 14406
all 14407
all 14408
imp 14409 89
imp 14391 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 445 14415
imp 14384 14416
imp 441 14417
all 14418
spec 629 1 2425
spec 628 5 14420
spec 14419 112 14421
spec 14381 17 14422
mp 322 14423 2425
mp 14339 14424 2425
= 14171 17
imp 14426 89
all 14427
imp 14428 89
= 113 1312
imp 14430 89
all 14431
imp 14432 89
= 128 4598
imp 14434 89
all 14435
imp 14436 89
+ 4598 1
= 14438 5
imp 14439 89
all 14440
imp 14441 89
imp 14442 710
imp 14437 14443
imp 108 2514
imp 2688 14445
all 14446
spec 125 17 2425
spec 14447 14157 14448
spec 14444 5 14449
+ 17 446
= 14451 14157
spec 14431 446 2425
= 113 2986
spec 15 17 2425
spec 14454 446 14455
mp 14452 14453 14456
intro 14457
mp 14433 14450 14458
mp 14429 14459 2425
mp 117 14425 14460
= 4131 1520
imp 14462 89
all 14463
imp 14464 89
+ 1525 590
= 17 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14465 14471
imp 14472 89
imp 13500 277
imp 1515 14474
all 14475
all 14476
imp 14477 89
imp 14473 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
spec 14484 1 2425
imp 807 14327
imp 948 14488
all 14489
all 14490
imp 14491 89
imp 14313 14492
imp 14493 89
spec 14295 17 2425
mp 14313 2425 2425
= 446 13409
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 13407 14501
imp 14502 89
= 127 13409
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 13407 14508
imp 14509 89
imp 14503 14510
imp 12622 14511
= 446 767
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 764 14517
imp 14518 89
imp 14398 14519
imp 1515 14520
all 14521
spec 14522 5 2425
spec 14512 1 14523
mp 948 14524 2425
* 380 798
s 14526
= 7 14527
imp 14528 89
all 14529
imp 14530 89
* 1 14527
+ 14532 5
= 1036 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14531 14538
imp 14539 89
imp 14540 14503
imp 12622 14541
imp 13500 14398
imp 1515 14543
all 14544
spec 14545 5 2425
spec 14542 1 14546
mp 948 14547 2425
mp 807 14548 2425
mp 14320 14525 14549
intro 14550
intro 14551
gen 14552
gen 14553
mp 14491 14496 14554
intro 14555
mp 14494 14495 14556
intro 14557
mp 14297 14487 14558
intro 14559
intro 14560
mp 14331 2425 2425
intro 14562
intro 14563
mp 14333 2425 14564
intro 14565
dne 14566
mp 14331 14561 14567
intro 14568
intro 14496
intro 14570
mp 14333 2425 14571
intro 14572
dne 14573
mp 14313 14569 14574
intro 14575
mp 14334 14576 2425
mp 14486 2425 14577
intro 14578
gen 14579
mp 14336 14461 14580
intro 14581
dne 14582
mp 14300 2425 14583
intro 14584
gen 14585
mp 14205 14287 14586
intro 14587
dne 14588
intro 14589
mp 14162 2425 2425
intro 14591
intro 14592
mp 14164 2425 14593
intro 14594
dne 14595
mp 14162 14590 14596
intro 14597
mp 14156 2425 2425
intro 14599
intro 14600
mp 14164 2425 14601
intro 14602
dne 14603
mp 14156 14598 14604
intro 14605
mp 14165 2425 2425
intro 14607
intro 14608
mp 14167 2425 14609
intro 14610
dne 14611
mp 14165 14606 14612
intro 14613
mp 326 2425 2425
intro 14615
intro 14616
mp 14167 2425 14617
intro 14618
dne 14619
mp 326 14614 14620
intro 14621
mp 14168 14622 2425
mp 14199 2425 14623
intro 14624
gen 14625
mp 14170 14186 14626
intro 14627
dne 14628
gen 14629
gen 14630
gen 14631
gen 14632
mp 791 14153 14633
intro 14634
imp 774 14327
imp 2806 14636
all 14637
all 14638
imp 14639 89
all 14640
imp 14641 89
imp 361 14642
all 14643
spec 14643 5 2425
spec 92 5 2425
mp 5665 14645 14646
intro 14647
= 169 636
imp 14649 89
all 14650
imp 14651 89
imp 14652 14636
all 14653
all 14654
imp 14655 89
all 14656
imp 14657 89
imp 501 14658
imp 14643 14659
all 14660
imp 262 726
all 14662
all 14663
imp 14664 89
all 14665
imp 14666 89
imp 3753 14667
ind 14643
= 0 270
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 268 14674
imp 14675 89
imp 13141 14676
imp 262 14677
all 14678
all 14679
spec 14665 0 2425
imp 97 10326
imp 3836 14682
spec 10331 0 10332
spec 14683 5 14684
mp 262 14685 2425
spec 97 5 2425
mp 3753 14686 14687
mp 5660 10322 14688
intro 14689
dne 14690
intro 14691
intro 14692
gen 14693
gen 14694
mp 14680 14681 14695
intro 14696
intro 14697
mp 14668 14669 14698
mp 361 2425 2425
= 169 638
imp 14701 89
all 14702
imp 14703 89
imp 807 613
imp 14704 14705
all 14706
all 14707
imp 14708 89
all 14709
imp 14710 89
imp 13416 89
all 14712
imp 774 89
all 14714
imp 14715 89
= 798 270
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 268 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
all 14726
spec 417 446 2425
spec 14727 127 14728
spec 14716 5 14729
imp 13477 14405
imp 852 14731
all 14732
all 14733
imp 14734 89
all 14735
imp 14736 89
* 636 446
s 14738
= 169 14739
imp 14740 89
all 14741
imp 14742 89
* 1 14739
+ 14744 17
= 5 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14743 14750
imp 14751 89
imp 14519 14405
imp 758 14753
all 14754
all 14755
imp 14756 89
imp 14752 14757
imp 14758 89
imp 14759 89
all 14760
= 313 446
imp 14762 89
all 14763
imp 14764 89
= 59 590
imp 14766 89
all 14767
imp 14768 89
imp 3000 14769
imp 326 14770
all 14771
* 638 590
s 14773
= 169 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 17
= 5 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
= 590 800
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 797 14792
imp 14793 89
= 112 800
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 797 14799
imp 14800 89
imp 14794 14801
imp 948 14802
all 14803
all 14804
imp 14805 89
imp 14787 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 3000 14811
imp 14772 14812
imp 14765 14813
= 313 590
imp 14815 89
all 14816
imp 14817 89
= 59 597
imp 14819 89
all 14820
imp 14821 89
imp 361 14822
imp 326 14823
all 14824
= 5 13988
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 13987 14830
imp 14831 89
= 597 13470
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 13468 14837
imp 14838 89
= 112 13470
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 13468 14844
imp 14845 89
imp 14839 14846
imp 589 14847
all 14848
all 14849
imp 14850 89
imp 14832 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14343 14856
imp 14825 14857
imp 14818 14858
all 14859
= 765 599
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 596 14865
imp 14866 89
imp 14867 613
imp 589 14868
all 14869
all 14870
imp 14871 89
imp 585 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 361 14877
imp 578 14878
imp 571 14879
all 14880
all 14881
spec 629 5 2425
spec 14882 112 14883
spec 14860 17 14884
spec 14814 1 14885
mp 441 14886 2425
= 8 597
imp 14888 89
all 14889
imp 14890 89
imp 14891 14769
imp 326 14892
spec 14893 1 2425
mp 326 14894 2425
imp 2514 108
imp 2683 14896
spec 125 1 2425
spec 124 112 14898
spec 14897 446 14899
mp 445 14900 2425
mp 10390 14901 2425
mp 14343 14895 14902
intro 14903
intro 14904
gen 14905
mp 453 14887 14906
= 4800 127
imp 14908 89
all 14909
imp 14910 89
imp 12626 108
imp 13617 14912
spec 124 590 14898
spec 14913 112 14914
* 636 597
s 14916
= 7 14917
imp 14918 89
all 14919
imp 14920 89
* 1 14917
+ 14922 5
= 765 14923
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 14921 14928
imp 14929 89
= 8 765
imp 14931 89
all 14932
imp 14933 89
imp 14930 14934
= 8 798
imp 14936 89
all 14937
imp 14938 89
imp 807 14939
all 14940
= 8 1036
imp 14942 89
all 14943
imp 14944 89
imp 13976 14945
all 14946
all 14947
spec 634 590 2425
spec 14948 446 14949
spec 14941 17 14950
spec 14935 1 14951
mp 13416 14952 2425
mp 14891 14915 14953
mp 14911 14954 2425
mp 445 14907 14955
imp 13500 14801
imp 12095 14957
all 14958
all 14959
imp 14960 89
all 14961
imp 14962 89
spec 14961 1 2425
= 5 446
imp 14965 89
= 740 597
imp 14967 89
all 14968
imp 14969 89
= 590 14089
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14088 14975
imp 14976 89
= 127 14089
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14088 14982
imp 14983 89
imp 14977 14984
imp 14970 14985
= 446 13470
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 13468 14991
imp 14992 89
imp 14839 14993
imp 1116 14994
all 14995
spec 14996 5 2425
spec 14986 1 14997
mp 758 14998 2425
* 380 1036
s 15000
= 7 15001
imp 15002 89
all 15003
imp 15004 89
* 1 15001
+ 15006 5
= 1179 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15005 15012
imp 15013 89
imp 15014 14977
imp 14970 15015
imp 13524 14839
imp 1116 15017
all 15018
spec 15019 5 2425
spec 15016 1 15020
mp 758 15021 2425
mp 13477 15022 2425
mp 14519 14999 15023
intro 15024
spec 13620 446 13621
spec 13627 446 13628
mp 852 15027 2425
mp 5455 15026 15028
mp 14966 15029 2425
mp 758 15025 15030
mp 14405 2425 15031
intro 15032
* 6 765
s 15034
= 169 15035
imp 15036 89
all 15037
imp 15038 89
* 1 15035
+ 15040 17
= 127 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 15039 15046
imp 15047 89
subst 5203 5 446 2425 5443
* 848 798
s 15050
= 7 15051
imp 15052 89
all 15053
imp 15054 89
* 1 15051
+ 15056 5
= 1036 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15055 15062
imp 15063 89
* 1022 765
s 15065
= 7 15066
imp 15067 89
all 15068
imp 15069 89
* 1 15066
+ 15071 5
= 127 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15070 15077
imp 15078 89
= 637 15051
imp 15080 89
all 15081
imp 15082 89
+ 15056 127
= 1036 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15083 15089
imp 15090 89
* 1022 1036
s 15092
= 1046 15093
imp 15094 89
all 15095
imp 15096 89
* 1 15093
+ 15098 446
= 1179 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15097 15104
imp 15105 89
= 7 15093
imp 15107 89
all 15108
imp 15109 89
+ 15098 5
= 1179 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
imp 15118 11079
imp 15106 15119
* 1222 1179
s 15121
= 169 15122
imp 15123 89
all 15124
imp 15125 89
* 1 15122
+ 15127 17
= 1084 15128
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 15126 15133
imp 15134 89
= 7 15122
imp 15136 89
all 15137
imp 15138 89
+ 15127 5
= 1084 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15139 15145
imp 15146 89
imp 15147 104
imp 15135 15148
all 15149
* 380 1084
s 15151
= 169 15152
imp 15153 89
all 15154
imp 15155 89
* 1 15152
+ 15157 17
= 1047 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15156 15163
imp 15164 89
= 7 15152
imp 15166 89
all 15167
imp 15168 89
+ 15157 5
= 1047 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15169 15175
imp 15176 89
imp 15177 104
imp 15165 15178
all 15179
all 15180
= 1076 540
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 538 15186
imp 15187 89
= 1076 692
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 691 15193
imp 15194 89
imp 15195 104
imp 15188 15196
all 15197
all 15198
all 15199
spec 705 798 2425
spec 15200 765 15201
spec 15181 446 15202
spec 15150 112 15203
spec 15120 1 15204
mp 15091 15205 2425
mp 15064 15206 2425
subst 15079 112 1 15207 2425
intro 15208
* 6 1036
s 15210
= 169 15211
imp 15212 89
all 15213
imp 15214 89
* 1 15211
+ 15216 17
= 1179 15217
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 15215 15222
imp 15223 89
subst 11780 446 5 15049 11841
subst 15224 5 446 15225 2425
mp 15064 15209 15226
subst 15048 446 5 15049 15227
mp 14405 2425 15228
intro 15229
mp 14966 15033 15230
intro 15231
dne 15232
intro 15233
intro 15234
gen 15235
gen 15236
mp 14734 14964 15237
intro 15238
intro 15239
mp 14756 2425 2425
intro 15241
intro 15242
mp 14758 2425 15243
intro 15244
dne 15245
mp 14756 15240 15246
intro 15247
mp 14752 2425 2425
intro 15249
intro 15250
mp 14758 2425 15251
intro 15252
dne 15253
mp 14752 15248 15254
intro 15255
mp 14759 15256 2425
mp 14963 2425 15257
intro 15258
gen 15259
mp 14761 14956 15260
intro 15261
dne 15262
mp 14737 2425 15263
intro 15264
gen 15265
mp 14713 14730 15266
intro 15267
dne 15268
mp 14711 2425 15269
intro 15270
gen 15271
mp 14641 14700 15272
intro 15273
dne 15274
intro 15275
= 25 168
imp 15277 89
all 15278
imp 15279 89
imp 186 108
imp 15280 15281
spec 124 193 14898
spec 15282 17 15283
spec 102 1 2425
mp 102 15284 15285
mp 501 15286 2425
mp 361 15276 15287
intro 15288
intro 15289
gen 15290
mp 14661 14699 15291
mp 14644 14648 15292
intro 15293
intro 15294
intro 15295
gen 15296
gen 15297
gen 15298
gen 15299
mp 739 14635 15300
intro 15301
+ 548 5
= 15303 446
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 691 15308
imp 15309 89
+ 548 17
= 15311 446
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 538 15316
imp 15317 89
= 740 14739
imp 15319 89
all 15320
imp 15321 89
* 14739 1
+ 15323 112
= 15324 590
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15322 15329
imp 15330 89
= 7 14739
imp 15332 89
all 15333
imp 15334 89
+ 15323 5
= 15336 590
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15335 15341
imp 15342 89
imp 15343 3020
imp 15331 15344
* 14774 1
+ 15346 17
= 15347 597
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 14778 15352
imp 15353 89
= 7 14774
imp 15355 89
all 15356
imp 15357 89
+ 15346 5
= 15359 597
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15358 15364
imp 15365 89
imp 15366 104
imp 15354 15367
all 15368
= 662 765
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 661 15374
imp 15375 89
= 386 765
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 384 15381
imp 15382 89
imp 15383 104
imp 15376 15384
all 15385
all 15386
spec 681 127 2425
spec 15387 263 15388
spec 15369 5 15389
spec 15345 1 15390
+ 14744 5
= 590 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 15335 15397
imp 15398 89
imp 15399 15343
* 592 1
+ 15401 5
= 15402 597
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 596 15407
imp 15408 89
imp 606 15409
all 15410
= 765 270
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 268 15416
imp 15417 89
= 400 765
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
imp 268 15423
imp 15424 89
imp 15418 15425
all 15426
all 15427
spec 686 127 2425
spec 15428 112 15429
spec 15411 17 15430
spec 15400 5 15431
mp 547 15432 2425
mp 15318 15391 15433
spec 15400 1 15431
mp 699 15435 2425
mp 15310 15434 15436
intro 15437
intro 15438
gen 15439
gen 15440
gen 15441
gen 15442
gen 15443
mp 706 15302 15444
intro 15445
mp 268 2425 2425
intro 15447
intro 15448
mp 276 2425 15449
intro 15450
dne 15451
mp 268 2425 15452
mp 274 2425 2425
intro 15454
intro 15455
mp 276 2425 15456
intro 15457
dne 15458
spec 15313 1 2425
* 506 5
+ 15461 17
= 15462 1
subst 11845 127 270 2425 11984
= 15462 42
= 548 539
spec 66 264 2425
spec 15466 1 15467
refl 400
law 15469
subst 15465 399 269 15468 15470
subst 15463 270 127 15464 15471
mp 401 15460 15472
intro 15473
mp 15315 2425 15474
intro 15475
gen 15476
mp 273 15459 15477
intro 15478
dne 15479
mp 404 15453 15480
intro 15481
intro 15482
gen 15483
gen 15484
gen 15485
gen 15486
mp 687 15446 15487
intro 15488
imp 648 89
all 15490
+ 643 17
= 644 15492
= 11960 2986
imp 15494 11014
spec 11968 17 11969
spec 15495 643 15496
+ 7235 127
= 15498 1
+ 6023 112
+ 7235 112
= 15500 15501
imp 361 3020
imp 121 15503
spec 214 5 2425
spec 15504 1 15505
= 740 638
imp 15507 89
all 15508
imp 15509 89
= 637 848
imp 15511 89
all 15512
imp 15513 89
+ 952 112
= 15515 590
+ 6023 127
= 15517 590
imp 15518 204
imp 15516 15519
imp 15514 15520
= 1046 1022
imp 15522 89
all 15523
imp 15524 89
+ 1120 127
= 15526 597
+ 8177 446
= 15528 597
imp 15529 204
imp 15527 15530
imp 15525 15531
all 15532
= 4131 1222
imp 15534 89
all 15535
imp 15536 89
+ 1519 446
= 15538 765
+ 7495 17
= 15540 765
imp 15541 204
imp 15539 15542
imp 15537 15543
all 15544
all 15545
+ 1223 112
= 15547 798
* 1222 1
+ 15549 17
= 15550 798
imp 15551 204
imp 15548 15552
imp 5098 15553
all 15554
all 15555
all 15556
= 644 1036
= 647 1036
imp 15559 204
imp 15558 15560
imp 642 15561
all 15562
all 15563
all 15564
all 15565
spec 656 446 2425
spec 15566 127 15567
spec 15557 17 15568
spec 15546 112 15569
spec 15533 1 15570
spec 15521 5 15571
mp 15510 15572 2425
mp 648 15573 2425
mp 645 15574 2425
mp 108 15506 15575
= 15498 590
= 15500 590
imp 15578 361
imp 15577 15579
imp 4561 15580
+ 1120 446
= 15582 597
+ 8177 127
= 15584 597
imp 15585 204
imp 15583 15586
imp 4727 15587
all 15588
+ 1519 590
= 15590 765
imp 15591 15542
imp 4923 15592
all 15593
all 15594
spec 15557 112 15568
spec 15595 17 15596
spec 15589 5 15597
spec 15581 1 15598
mp 642 15599 2425
mp 645 15600 2425
mp 648 15601 2425
mp 204 15576 15602
subst 5203 5 1 15603 5443
subst 3021 1 5 15604 3030
refl 15492
law 15606
subst 15502 5 1 15605 15607
= 1 15515
refl 647
law 15610
subst 15609 647 446 2425 15611
subst 11829 647 15492 15608 15612
subst 15499 446 15492 15613 2425
mp 15493 15497 15614
mp 4348 2425 15615
intro 15616
gen 15617
mp 15491 2425 15618
intro 15619
dne 15620
mp 37 2425 15621
intro 15622
gen 15623
mp 665 2425 15624
intro 15625
dne 15626
intro 15627
mp 673 2425 2425
intro 15629
intro 15630
mp 675 2425 15631
intro 15632
dne 15633
mp 673 15628 15634
intro 15635
mp 384 2425 2425
intro 15637
intro 15638
mp 675 2425 15639
intro 15640
dne 15641
mp 384 15636 15642
intro 15643
mp 676 15644 2425
intro 15645
mp 666 2425 2425
intro 15647
intro 15648
mp 668 2425 15649
intro 15650
dne 15651
mp 666 15646 15652
intro 15653
mp 661 2425 2425
intro 15655
intro 15656
mp 668 2425 15657
intro 15658
dne 15659
mp 661 15654 15660
intro 15661
mp 669 15662 2425
intro 15663
intro 15664
gen 15665
gen 15666
gen 15667
gen 15668
mp 682 15489 15669
intro 15670
s 15498
+ 15672 1
= 15673 15498
imp 15674 89
all 15675
imp 15676 89
spec 181 644 2425
+ 15515 1
= 15679 15498
imp 15680 89
all 15681
imp 15682 89
= 15673 15515
imp 15684 89
all 15685
imp 15686 89
+ 7238 446
s 15688
+ 15689 1
+ 7234 127
= 15690 15691
imp 15692 89
all 15693
imp 15694 89
+ 15691 1
= 15696 5
imp 15697 89
all 15698
imp 15699 89
= 15690 5
imp 15701 89
all 15702
imp 15703 89
imp 15700 15704
imp 15695 15705
* 1022 127
+ 15707 590
s 15708
+ 15709 1
= 15710 17
imp 15711 89
all 15712
imp 15713 89
= 15710 5
imp 15715 89
all 15716
imp 15717 89
imp 108 15718
imp 15714 15719
all 15720
s 644
spec 125 15722 2425
spec 15721 647 15723
spec 15706 644 15724
+ 7235 638
+ 15726 1
= 15727 15515
imp 15728 89
all 15729
imp 15730 89
= 15673 15726
imp 15732 89
all 15733
imp 15734 89
+ 7238 848
= 15690 15736
imp 15737 89
all 15738
imp 15739 89
+ 15736 1
= 15741 5
imp 15742 89
all 15743
imp 15744 89
imp 15745 15704
imp 15740 15746
+ 643 636
spec 15721 15748 15723
spec 15747 647 15749
+ 7235 636
+ 15751 1
= 15752 15726
imp 15753 89
all 15754
imp 15755 89
= 15673 15751
imp 15757 89
all 15758
imp 15759 89
+ 7238 638
= 15690 15761
imp 15762 89
all 15763
imp 15764 89
+ 15761 1
= 15766 5
imp 15767 89
all 15768
imp 15769 89
imp 15770 15704
imp 15765 15771
+ 643 380
spec 15721 15773 15723
spec 15772 15748 15774
= 15722 15773
= 15672 1
imp 15777 15704
spec 110 15722 2425
spec 15778 15773 15779
= 1 15751
addS 643 112
law 15782
refl 15773
law 15784
subst 15781 15773 15722 15783 15785
mp 15776 15780 15786
mp 15760 15775 15787
+ 7235 1
= 15789 7235
imp 15790 89
all 15791
imp 15792 89
+ 7238 1
= 15794 7238
imp 15795 89
all 15796
imp 15797 89
+ 7238 5
= 15766 15799
imp 15800 89
all 15801
imp 15802 89
imp 4365 15803
imp 15798 15804
+ 15707 1
= 15806 15707
imp 15807 89
all 15808
imp 15809 89
+ 15707 17
+ 15811 1
+ 15707 5
= 15812 15813
imp 15814 89
all 15815
imp 15816 89
imp 108 15817
imp 15810 15818
all 15819
+ 13791 1
= 15821 112
imp 15822 89
all 15823
imp 15824 89
+ 13791 17
+ 15826 1
= 15827 135
imp 15828 89
all 15829
imp 15830 89
imp 108 15831
imp 15825 15832
all 15833
all 15834
spec 144 643 2425
spec 15835 643 15836
spec 15820 380 15837
spec 15805 636 15838
spec 92 643 2425
mp 15793 15839 15840
mp 642 15841 2425
mp 15756 15788 15842
mp 15735 15750 15843
+ 952 1
= 15845 15515
imp 15846 89
all 15847
imp 15848 89
= 15727 952
imp 15850 89
all 15851
imp 15852 89
= 15741 7234
imp 15854 89
all 15855
imp 15856 89
+ 7234 1
= 15858 5
imp 15859 89
all 15860
imp 15861 89
imp 15862 15745
imp 15857 15863
+ 15707 1022
+ 15865 1
= 15866 17
imp 15867 89
all 15868
imp 15869 89
= 15866 5
imp 15871 89
all 15872
imp 15873 89
imp 108 15874
imp 15870 15875
all 15876
spec 125 15748 2425
spec 15877 646 15878
spec 15864 647 15879
* 638 168
+ 15881 1
= 15882 952
imp 15883 89
all 15884
imp 15885 89
= 15727 15881
imp 15887 89
all 15888
imp 15889 89
* 848 380
= 15741 15891
imp 15892 89
all 15893
imp 15894 89
+ 15891 1
= 15896 5
imp 15897 89
all 15898
imp 15899 89
imp 15900 15745
imp 15895 15901
* 636 6
spec 15877 15903 15878
spec 15902 646 15904
= 15748 15903
= 15726 1
imp 15907 15745
spec 110 15748 2425
spec 15908 15903 15909
= 1 15881
mulS 636 5
law 15912
refl 15903
law 15914
subst 15911 15903 15748 15913 15915
mp 15906 15910 15916
mp 15890 15905 15917
= 15896 1120
imp 15919 89
all 15920
imp 15921 89
imp 10326 15922
imp 12785 15923
= 1023 1022
imp 15925 89
all 15926
imp 15927 89
+ 6026 1
= 15929 1519
imp 15930 89
all 15931
imp 15932 89
imp 108 15933
imp 15928 15934
all 15935
= 4238 112
imp 15937 89
all 15938
imp 15939 89
* 1222 17
+ 15941 1
= 15942 148
imp 15943 89
all 15944
imp 15945 89
imp 108 15946
imp 15940 15947
all 15948
all 15949
spec 157 636 2425
spec 15950 636 15951
spec 15936 6 15952
spec 15924 1 15953
mp 12781 15954 12819
mp 186 15955 2425
mp 15886 15918 15956
mp 15853 15880 15957
= 647 647
spec 15847 17 2425
mp 15959 15960 15611
intro 15961
mp 15849 15958 15962
mp 15731 15844 15963
mp 15687 15725 15964
= 647 644
= 15515 1
imp 15967 15700
spec 110 647 2425
spec 15968 644 15969
= 1 15498
refl 644
law 15972
subst 15971 644 446 2425 15973
subst 15967 446 644 15974 2425
mp 15966 15970 15975
mp 15683 15965 15976
mp 15677 15678 15977
intro 15978
imp 204 89
spec 236 1 2425
spec 235 5 15981
mp 15980 15982 2425
mp 186 15979 15983
intro 15984
dne 15985
intro 15986
intro 15987
intro 15988
gen 15989
gen 15990
gen 15991
gen 15992
gen 15993
gen 15994
mp 657 15671 15995
intro 15996
+ 5 269
= 15998 127
spec 2681 269 2425
* 5 506
+ 17 16001
= 16002 1
spec 2664 269 2665
subst 16003 270 127 15464 16004
mp 15999 16000 16005
intro 16006
mp 2683 2425 16007
intro 16008
gen 16009
mp 273 15459 16010
intro 16011
dne 16012
intro 16013
gen 16014
gen 16015
gen 16016
gen 16017
mp 635 15997 16018
intro 16019
* 6 446
s 16021
* 16022 1
* 14739 17
s 16024
= 16023 16025
imp 16026 89
all 16027
imp 16028 89
imp 2253 16029
all 16030
imp 16031 89
all 16032
imp 204 450
imp 326 16034
all 16035
* 6 590
s 16037
* 16038 1
* 13403 17
s 16040
= 16039 16041
imp 16042 89
all 16043
imp 16044 89
imp 501 16045
all 16046
imp 16047 89
all 16048
imp 16049 89
imp 16036 16050
imp 441 16051
spec 520 17 2425
spec 16052 5 16053
mp 571 16054 2425
mp 578 16055 2425
+ 14744 112
= 5 16057
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 15322 16062
imp 16063 89
imp 774 14405
imp 758 16065
all 16066
all 16067
imp 16068 89
imp 16064 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
s 15461
* 505 446
+ 16076 17
* 16075 16077
+ 446 16078
= 16079 540
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 538 16084
imp 16085 89
* 14774 112
s 16087
* 14773 597
+ 16089 127
* 16088 16090
+ 597 16091
= 16092 599
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 596 16097
imp 16098 89
imp 606 16099
imp 589 16100
all 16101
all 16102
imp 16103 89
imp 16086 16104
imp 16105 89
s 399
* 263 127
+ 16108 5
* 16107 16109
+ 127 16110
spec 16072 16111 2425
= 25 505
imp 16113 89
all 16114
imp 16115 89
imp 121 13626
spec 175 5 2425
spec 16117 263 16118
= 128 505
imp 16120 89
all 16121
imp 16122 89
imp 2514 121
imp 10359 16124
imp 108 710
imp 2811 16126
all 16127
spec 125 5 2425
spec 16128 112 16129
spec 16125 263 16130
mp 1455 16131 2425
+ 13304 1
= 16133 505
imp 16134 89
all 16135
imp 16136 89
= 128 13304
imp 16138 89
all 16139
imp 16140 89
* 51 446
= 2510 16142
imp 16143 89
all 16144
imp 16145 89
+ 16142 1
= 16147 5
imp 16148 89
all 16149
imp 16150 89
imp 16151 2514
imp 16146 16152
= 1030 17
imp 16154 89
all 16155
imp 16156 89
imp 108 14212
imp 16157 16158
all 16159
spec 125 112 2425
spec 16160 7265 16161
spec 16153 263 16162
= 112 7265
imp 11079 2514
spec 110 112 2425
spec 16165 7265 16166
= 1 13304
spec 56 112 2425
refl 7265
law 16170
subst 16168 7265 112 16169 16171
mp 16164 16167 16172
mp 16141 16163 16173
= 16147 643
imp 16175 89
all 16176
imp 16177 89
imp 2514 16178
imp 12380 16179
= 313 638
imp 16181 89
all 16182
imp 16183 89
+ 7262 1
= 16185 952
imp 16186 89
all 16187
imp 16188 89
imp 108 16189
imp 16184 16190
all 16191
= 16185 148
imp 16193 89
all 16194
imp 16195 89
imp 108 16196
imp 571 16197
all 16198
all 16199
spec 157 51 2425
spec 16200 168 16201
spec 16192 112 16202
spec 16180 112 16203
mp 3904 16204 12389
spec 92 112 2425
mp 5268 16205 16206
mp 16137 16174 16207
mp 16123 16132 16208
mp 16116 16119 16209
mp 538 2425 16210
* 1 16109
+ 16212 127
* 16213 264
+ 16214 5
= 16111 16215
spec 16081 16213 2425
s 548
* 16218 16077
+ 446 16219
* 1 16077
+ 16221 446
* 16222 506
+ 16223 17
= 16220 16224
s 15323
* 14738 590
+ 16227 5
* 16226 16228
+ 590 16229
* 1 16228
+ 16231 590
* 16232 14739
+ 16233 5
= 16230 16234
all 16235
s 15346
* 14773 17
+ 16238 5
* 16237 16239
+ 17 16240
* 1 16239
+ 16242 17
* 16243 14774
+ 16244 5
= 16241 16245
all 16246
all 16247
spec 533 263 2425
spec 16248 127 16249
spec 16236 5 16250
spec 16225 1 16251
mp 16216 16217 16252
intro 16253
mp 16083 16211 16254
intro 16255
mp 16086 2425 16256
= 15401 16091
imp 16258 89
all 16259
imp 16260 89
* 13951 1
= 16262 5
imp 16263 89
all 16264
imp 16265 89
+ 765 5
= 16267 13988
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 13987 16272
imp 16273 89
imp 16266 16274
imp 13995 16275
+ 16227 112
* 16025 16277
= 169 13997
imp 16279 89
all 16280
imp 16281 89
+ 14002 17
= 798 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 16282 16288
imp 16289 89
* 13997 1
= 16291 5
imp 16292 89
all 16293
imp 16294 89
+ 798 5
= 16296 16283
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16282 16301
imp 16302 89
imp 16295 16303
imp 16290 16304
all 16305
= 169 14527
imp 16307 89
all 16308
imp 16309 89
+ 14532 17
= 1036 16311
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 16310 16316
imp 16317 89
* 14527 1
= 16319 5
imp 16320 89
all 16321
imp 16322 89
+ 1036 5
= 16324 16311
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16310 16329
imp 16330 89
imp 16323 16331
imp 16318 16332
all 16333
all 16334
= 1179 540
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 538 16340
imp 16341 89
+ 1179 5
= 16343 540
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 538 16348
imp 16349 89
imp 552 16350
imp 16342 16351
all 16352
all 16353
all 16354
spec 566 590 2425
spec 16355 446 16356
spec 16335 5 16357
spec 16306 1 16358
spec 16276 16278 16359
mp 606 16360 2425
= 15401 16088
imp 16362 89
all 16363
imp 16364 89
* 848 597
s 16366
* 16367 127
s 16368
= 16262 16369
imp 16370 89
all 16371
imp 16372 89
* 16369 5
= 16262 16374
imp 16375 89
all 16376
imp 16377 89
imp 16373 16378
= 16291 17
imp 16380 89
all 16381
imp 16382 89
= 16291 69
imp 16384 89
all 16385
imp 16386 89
imp 16383 16387
all 16388
spec 346 16022 2425
spec 16389 16025 16390
spec 16379 16277 16391
= 7 590
imp 16393 89
all 16394
imp 16395 89
* 6 597
s 16397
* 16398 1
= 16399 16369
imp 16400 89
all 16401
imp 16402 89
imp 16396 16403
spec 16404 5 2425
mp 589 16405 2425
mp 16365 16392 16406
mp 16261 16361 16407
intro 16408
intro 16409
gen 16410
gen 16411
mp 16103 16257 16412
intro 16413
mp 16106 16112 16414
intro 16415
mp 16074 2425 16416
intro 16417
gen 16418
mp 16033 16056 16419
intro 16420
dne 16421
intro 16422
intro 16423
intro 16424
gen 16425
gen 16426
gen 16427
gen 16428
mp 630 16020 16429
intro 16430
mp 538 2425 2425
intro 16432
intro 16433
mp 546 2425 16434
intro 16435
dne 16436
mp 538 2425 16437
mp 544 2425 2425
intro 16439
intro 16440
mp 546 2425 16441
intro 16442
dne 16443
+ 590 17
= 16445 16057
imp 16446 89
all 16447
imp 16448 89
= 15323 17
imp 16450 89
all 16451
+ 14779 127
= 1590 16453
imp 16454 89
all 16455
imp 16456 89
* 8 14739
+ 16458 112
= 16445 16459
spec 16455 8 2425
* 18 14774
+ 16462 127
= 2986 16463
* 5 14739
+ 16465 112
subst 11667 590 16466 2425 11776
* 17 14774
+ 16468 127
+ 16469 1
= 16470 16463
* 14774 5
= 1 16472
refl 15323
law 16474
subst 16473 15323 17 2425 16475
subst 4372 17 15323 16476 4374
+ 16469 16472
= 16478 1
* 1 8446
+ 8965 112
+ 8447 16481
+ 5 16482
+ 8998 16483
+ 16480 16484
+ 1 16485
= 1 16463
= 16463 1
+ 8447 8965
+ 5 16489
+ 8998 16490
+ 16480 16491
+ 1 16492
+ 16493 112
+ 8468 7250
+ 17 16495
+ 9000 16496
+ 9730 16497
+ 5 16498
+ 16499 127
= 16500 1
+ 16492 112
+ 1 16502
+ 16498 127
+ 5 16504
= 16505 8
= 16504 1
+ 16491 112
+ 16480 16508
+ 16497 127
+ 9730 16510
+ 9730 1
= 16511 16512
= 16510 1
+ 16490 112
+ 8998 16515
+ 16496 127
+ 9000 16517
+ 9000 1
= 16518 16519
= 16517 1
+ 16489 112
+ 5 16522
+ 16495 127
+ 17 16524
= 16525 25
+ 16495 1
+ 7250 1
+ 8468 16528
= 16527 16529
+ 8605 5
+ 16531 1
+ 8605 8
= 16532 16533
all 16534
spec 23 8447 2425
spec 16535 8965 16536
spec 16530 112 16537
refl 16523
law 16539
subst 16526 16522 16482 16538 16540
+ 16496 1
+ 17 16527
= 16542 16543
+ 112 8
= 159 16545
all 16546
spec 23 5 2425
spec 16547 16489 16548
spec 16544 112 16549
subst 16521 16523 16483 16541 16550
refl 16516
law 16552
subst 16520 16515 16483 16551 16553
+ 16497 1
+ 9000 16542
= 16555 16556
+ 9146 5
+ 16558 1
+ 9146 8
= 16559 16560
all 16561
spec 23 8998 2425
spec 16562 16490 16563
spec 16557 112 16564
subst 16514 16516 16484 16554 16565
refl 16509
law 16567
subst 16513 16508 16484 16566 16568
+ 16498 1
+ 9730 16555
= 16570 16571
+ 9737 5
+ 16573 1
+ 9737 8
= 16574 16575
all 16576
spec 23 16480 2425
spec 16577 16491 16578
spec 16572 112 16579
subst 16507 16509 16485 16569 16580
refl 16503
law 16582
subst 16506 16502 16485 16581 16583
+ 16499 1
+ 5 16570
= 16585 16586
spec 23 1 2425
spec 22 16492 16588
spec 16587 112 16589
subst 16501 16503 16486 16584 16590
= 16463 11960
= 16462 1
+ 8446 446
+ 51 16594
* 13 16595
+ 5 17
+ 8438 590
+ 51 16598
* 16597 16599
= 16600 1
+ 16480 8998
+ 1 16602
+ 16603 16490
+ 9730 9000
+ 5 16605
+ 16606 16496
= 16607 1
+ 16602 16490
+ 1 16609
+ 16605 16496
+ 5 16611
= 16612 8
+ 16605 1
+ 9730 16519
= 16614 16615
spec 16577 8998 16578
spec 16616 16490 16617
refl 16610
law 16619
subst 16613 16609 16492 16618 16620
+ 16606 1
+ 5 16614
= 16622 16623
spec 22 16602 16588
spec 16624 16490 16625
subst 16608 16610 16493 16621 16626
* 1 16595
* 5 16595
+ 16628 16629
* 5 16599
* 17 16599
+ 16631 16632
= 16633 1
+ 16603 16629
+ 16606 16632
= 16636 16622
= 16632 1
* 5 16594
+ 5890 16639
* 17 51
* 17 16598
+ 16641 16642
= 16643 1
+ 5 16639
+ 17 16642
= 16646 25
+ 8438 1
* 17 16648
+ 8468 70
= 16649 16650
spec 9679 8446 9680
spec 16651 446 16652
refl 16645
law 16654
subst 16647 16639 16489 16653 16655
+ 1 16642
= 16643 16657
spec 53 5 2425
refl 16640
law 16660
subst 16658 5890 5 16659 16661
subst 16644 16645 16490 16656 16662
* 17 313
+ 16641 70
= 16664 16665
spec 9679 51 9680
spec 16666 16594 16667
subst 16638 16640 16490 16663 16668
refl 16635
law 16670
subst 16637 16629 16490 16669 16671
+ 1 16632
= 16633 16673
= 16631 1
* 1 16594
+ 52 16676
* 5 16598
+ 5890 16678
= 16679 1
+ 1 16676
+ 5 16678
= 16682 8
* 5 16648
+ 9730 59
= 16684 16685
spec 74 1 2425
spec 73 8446 16687
spec 16686 446 16688
refl 16681
law 16690
subst 16683 16676 16602 16689 16691
+ 1 16678
= 16679 16693
refl 16677
law 16695
subst 16694 52 1 4330 16696
subst 16680 16681 16603 16692 16697
* 5 313
+ 5890 59
= 16699 16700
spec 73 51 16687
spec 16701 16594 16702
subst 16675 16677 16603 16698 16703
refl 16630
law 16705
subst 16674 16628 16603 16704 16706
subst 16634 16635 16604 16672 16707
* 16597 1
+ 59 70
= 16709 16710
spec 80 1 2425
spec 79 5 16712
spec 16711 16595 16713
subst 16601 16630 16604 16708 16714
subst 16601 16604 16493 16627 16715
* 13 14739
* 16597 14774
= 16718 16709
= 14774 1
+ 16594 51
+ 16598 51
= 16722 1
+ 8446 6985
+ 8438 313
+ 51 16648
= 16725 16726
+ 8470 8
+ 8470 1
+ 5 16729
= 16728 16730
all 16731
spec 34 8446 2425
spec 16732 51 16733
spec 16727 446 16734
+ 8446 2154
+ 8438 2363
= 16737 16648
refl 16736
law 16739
subst 16738 2154 6985 7017 16740
+ 16598 1
+ 8438 1030
= 16742 16743
+ 8470 5
+ 16745 1
= 16746 16728
all 16747
spec 23 8446 2425
spec 16748 446 16749
spec 16744 51 16750
subst 16723 16736 16724 16741 16751
subst 16723 16724 16595 16735 16752
s 16594
= 1 16722
+ 16594 0
s 16756
+ 16598 0
s 16758
= 16759 193
add0 16594
law 16761
refl 16757
law 16763
subst 16760 16756 16594 16762 16764
addS 16594 0
law 16766
subst 16723 16757 16754 16765 16767
refl 16721
law 16769
subst 16755 16721 16754 16768 16770
= 14774 193
= 14773 1
* 3800 446
* 6985 590
= 16775 1
+ 446 8446
spec 7015 8446 7016
+ 16142 8446
* 51 590
+ 16780 8438
+ 1 8438
= 16781 16782
spec 56 446 2425
refl 16779
law 16785
subst 16783 16142 446 16784 16786
= 9686 9688
spec 7340 127 7341
spec 16788 446 16789
subst 16776 16779 16777 16787 16790
subst 16776 16777 16594 16778 16791
= 14773 7305
= 638 1
spec 10139 51 10140
= 1 2154
= 2154 1
s 5759
= 7021 193
add0 127
law 16800
refl 16798
law 16802
subst 16799 5759 127 16801 16803
addS 127 0
law 16805
subst 16797 16798 636 16804 16806
refl 3173
law 16808
subst 16796 3173 636 16807 16809
subst 16794 3173 3800 16795 16810
refl 14738
law 16812
subst 16793 636 3800 16811 16813
subst 16773 16774 16594 16792 16814
refl 14739
law 16816
subst 16772 14738 16594 16815 16817
subst 16720 16754 16721 16771 16818
subst 16720 16721 16595 16753 16819
refl 16717
law 16821
subst 16719 14739 16595 16820 16822
= 16462 14779
spec 2664 1 2665
refl 16458
law 16826
subst 16824 8 13 16825 16827
subst 16593 16717 16596 16823 16828
subst 16593 16596 16493 16716 16829
refl 16459
law 16831
subst 16592 16458 16493 16830 16832
subst 16488 16494 16486 16591 16833
subst 16487 16459 16486 16834 16832
+ 16483 16603
+ 7250 127
+ 8468 16837
+ 17 16838
+ 16839 16606
= 16840 1
+ 8998 16482
+ 16480 16842
+ 1 16843
+ 5 16844
+ 9000 16838
+ 9730 16846
+ 5 16847
+ 17 16848
= 16849 1
+ 5 16843
+ 1 16851
+ 17 16847
+ 5 16853
= 16854 8
= 16853 1
+ 5 16842
+ 16480 16857
+ 17 16846
+ 9730 16859
= 16860 16512
+ 17 16519
+ 9000 25
= 16862 16863
+ 5 113
= 16545 16865
all 16866
spec 34 5 2425
spec 16867 8998 16868
spec 16864 16482 16869
refl 16858
law 16871
subst 16861 16857 16484 16870 16872
+ 17 16512
+ 9730 25
= 16874 16875
spec 16867 16480 16868
spec 16876 16842 16877
subst 16856 16858 16485 16873 16878
refl 16852
law 16880
subst 16855 16851 16485 16879 16881
spec 16867 1 16868
spec 32 16843 16883
subst 16850 16852 16486 16882 16884
+ 16482 16603
+ 5 16886
+ 16838 16606
+ 17 16888
= 16889 25
= 16888 1
+ 8998 16481
+ 16480 16892
+ 1 16893
+ 8447 16894
+ 9000 16837
+ 9730 16896
+ 5 16897
+ 8468 16898
= 16899 1
+ 8447 16893
+ 1 16901
+ 8468 16897
+ 5 16903
= 16904 8
= 16903 1
+ 8447 16892
+ 16480 16907
+ 8468 16896
+ 9730 16909
= 16910 16512
+ 8468 16519
+ 8468 1
+ 9000 16913
= 16912 16914
+ 8605 1
+ 5 16916
= 16533 16917
all 16918
spec 34 8447 2425
spec 16919 8998 16920
spec 16915 16481 16921
refl 16908
law 16923
subst 16911 16907 16842 16922 16924
+ 8468 16512
+ 9730 16913
= 16926 16927
spec 16919 16480 16920
spec 16928 16892 16929
subst 16906 16908 16843 16925 16930
refl 16902
law 16932
subst 16905 16901 16843 16931 16933
+ 8468 8
+ 5 16913
= 16935 16936
spec 16919 1 16920
spec 16937 16893 16938
subst 16900 16902 16844 16934 16939
+ 16481 16603
+ 8447 16941
+ 16837 16606
+ 8468 16943
= 16944 16913
= 16943 1
+ 8998 112
+ 16480 16947
+ 1 16948
+ 8965 16949
+ 9000 127
+ 9730 16951
+ 5 16952
+ 7250 16953
= 16954 1
+ 8965 16948
+ 1 16956
+ 7250 16952
+ 5 16958
= 16959 8
= 16958 1
+ 8965 16947
+ 16480 16962
+ 7250 16951
+ 9730 16964
= 16965 16512
+ 7250 16519
+ 9000 16528
= 16967 16968
+ 7370 8
+ 5 7386
= 16970 16971
all 16972
spec 34 8965 2425
spec 16973 8998 16974
spec 16969 112 16975
refl 16963
law 16977
subst 16966 16962 16892 16976 16978
+ 7250 16512
+ 9730 16528
= 16980 16981
spec 16973 16480 16974
spec 16982 16947 16983
subst 16961 16963 16893 16979 16984
refl 16957
law 16986
subst 16960 16956 16893 16985 16987
+ 7250 8
+ 5 16528
= 16989 16990
spec 16973 1 16974
spec 16991 16948 16992
subst 16955 16957 16894 16988 16993
+ 112 16603
+ 8965 16995
+ 127 16606
+ 7250 16997
= 16998 16528
= 16997 1
+ 112 16602
+ 1 17001
+ 127 16605
+ 5 17003
= 17004 8
= 17003 1
+ 112 8998
+ 16480 17007
+ 127 9000
+ 9730 17009
= 17010 16512
= 128 11960
spec 15 112 2425
spec 17012 8998 17013
refl 17008
law 17015
subst 17011 17007 16947 17014 17016
+ 127 16512
+ 9730 128
= 17018 17019
+ 446 8
+ 5 2510
= 17021 17022
all 17023
spec 34 112 2425
spec 17024 16480 17025
spec 17020 8998 17026
subst 17006 17008 16948 17017 17027
refl 17002
law 17029
subst 17005 17001 16948 17028 17030
+ 5 128
= 7414 17032
spec 17024 1 17025
spec 17033 16602 17034
subst 17000 17002 16949 17031 17035
refl 16996
law 17037
subst 16999 16995 16949 17036 17038
+ 16837 1
+ 7250 128
= 17040 17041
+ 7370 5
+ 17043 1
= 17044 16970
all 17045
spec 23 8965 2425
spec 17046 112 17047
spec 17042 16603 17048
subst 16946 16996 16950 17039 17049
subst 16946 16950 16894 16994 17050
refl 16942
law 17052
subst 16945 16941 16894 17051 17053
+ 16838 1
+ 8468 17040
= 17055 17056
spec 16535 16481 16536
spec 17057 16603 17058
subst 16891 16942 16895 17054 17059
subst 16891 16895 16844 16940 17060
refl 16887
law 17062
subst 16890 16886 16844 17061 17063
+ 16839 1
+ 17 17055
= 17065 17066
spec 16547 16482 16548
spec 17067 16603 17068
subst 16841 16887 16845 17064 17069
subst 16841 16845 16486 16885 17070
+ 16483 15323
+ 16839 16472
= 17073 17065
= 16472 1
* 16595 1
* 16599 5
= 17077 1
* 16594 1
+ 55 17079
* 16598 5
+ 244 17081
= 17082 1
+ 1 17079
+ 5 17081
= 17085 8
= 17081 1
* 8446 1
+ 17088 9007
* 8438 5
+ 17090 9009
= 17091 1
+ 16480 9007
+ 9730 9009
= 17094 16512
refl 17093
law 17096
subst 17095 9007 8998 9013 17097
= 17091 9695
= 17090 1
* 127 8998
* 446 9000
= 17102 1
* 9049 446
* 8965 1
* 5 9007
= 17105 17106
spec 85 127 9004
spec 17107 446 17108
* 8948 446
* 8929 590
= 17111 7305
= 9007 8998
spec 66 127 2425
spec 17113 1 17114
refl 17110
law 17116
subst 17112 8948 9049 17115 17117
= 1 17111
spec 9397 1 9398
spec 8932 446 17120
subst 17119 17110 17101 17121 17117
subst 17103 17110 17104 17118 17122
subst 17103 17104 16480 17109 17123
* 127 9007
* 446 9009
= 17126 9007
refl 17125
law 17128
subst 17127 9007 8998 9013 17129
spec 9904 1 9905
subst 17100 17125 17101 17130 17131
subst 17100 17101 16480 17124 17132
refl 17089
law 17134
subst 17099 17088 16480 17133 17135
subst 17092 17093 16602 17098 17136
* 16598 1
+ 9902 7304
= 17138 17139
* 16745 1
+ 9928 59
= 17141 17142
all 17143
spec 80 8446 2425
spec 17144 446 17145
spec 17140 1 17146
subst 17087 17089 16602 17137 17147
refl 17084
law 17149
subst 17086 17079 16602 17148 17150
+ 1 17081
= 17082 17152
refl 17080
law 17154
subst 17153 55 1 4332 17155
subst 17083 17084 16603 17151 17156
* 16599 1
+ 55 17138
= 17158 17159
spec 7340 16594 7341
spec 17160 1 17161
subst 17078 17080 16603 17157 17162
= 16472 64
subst 17164 14739 16595 16820 16475
subst 17075 17076 16603 17163 17165
refl 17072
law 17167
subst 17074 15323 16603 17166 17168
+ 1 16472
= 16478 17170
= 16469 1
= 16469 11960
= 16468 1
= 16468 70
refl 16465
law 17176
subst 17175 14739 16595 16820 17177
subst 17174 16629 16490 16669 17178
refl 16466
law 17180
subst 17173 16465 16490 17179 17181
subst 17172 16515 16483 16551 17182
+ 16466 15323
refl 17184
law 17185
subst 17171 16466 16483 17183 17186
subst 16479 17072 16836 17169 17187
subst 16479 16836 16486 17071 17188
subst 16479 16486 16459 16835 17189
subst 16471 15323 17 16477 17190
subst 16464 16466 590 16467 17191
mp 16460 16461 17192
intro 17193
mp 16457 2425 17194
intro 17195
gen 17196
mp 16452 2425 17197
intro 17198
dne 17199
mp 16449 2425 17200
intro 17201
gen 17202
mp 543 16444 17203
intro 17204
dne 17205
mp 557 16438 17206
intro 17207
intro 17208
intro 17209
gen 17210
gen 17211
gen 17212
gen 17213
gen 17214
mp 567 16431 17215
intro 17216
+ 11660 17
* 741 17218
+ 112 17219
= 17220 1
* 1 9208
* 112 112
* 17 17223
* 1 17224
+ 17 9208
+ 5 17226
+ 17225 17227
+ 17222 17228
+ 8434 17229
+ 64 17230
* 5 17218
+ 17232 112
* 17233 636
+ 17234 17
= 1 17235
= 17235 1
+ 17225 17226
+ 17222 17238
+ 8434 17239
+ 64 17240
+ 17241 5
* 112 127
* 5 17243
* 127 127
* 112 17245
* 5 17246
+ 112 17243
+ 17247 17248
+ 17244 17249
+ 8481 17250
+ 9145 17251
+ 17252 17
= 17253 1
+ 17240 5
+ 64 17255
+ 17251 17
+ 9145 17257
= 17258 9232
= 17257 1
+ 17239 5
+ 8434 17261
+ 17250 17
+ 8481 17263
= 17264 8510
= 17263 1
+ 17238 5
+ 17222 17267
+ 17249 17
+ 17244 17269
+ 17244 1
= 17270 17271
= 17269 1
+ 17226 5
+ 17225 17274
+ 17248 17
+ 17247 17276
+ 17247 1
= 17277 17278
= 17276 1
+ 5 9208
+ 17 17281
+ 112 25
+ 17 113
= 17283 17284
all 17033
spec 34 17 2425
spec 17286 5 17287
spec 17285 9208 17288
+ 17 9209
+ 17243 17
+ 112 17291
= 17292 113
+ 17243 1
+ 1 17243
= 17294 17295
spec 15 9208 2425
spec 17296 5 17297
refl 17290
law 17299
subst 17293 9209 17281 17298 17300
+ 17248 1
+ 112 17294
= 17302 17303
spec 7416 9208 7417
spec 17304 5 17305
subst 17280 17290 17282 17301 17306
subst 17280 17282 17227 17289 17307
refl 17275
law 17309
subst 17279 17274 17227 17308 17310
+ 17249 1
+ 17247 17302
= 17312 17313
* 446 446
* 127 17315
* 17 17316
+ 17317 5
+ 17318 1
+ 17317 8
= 17319 17320
all 17321
spec 23 17225 2425
spec 17322 17226 17323
spec 17314 5 17324
subst 17273 17275 17228 17311 17325
refl 17268
law 17327
subst 17272 17267 17228 17326 17328
+ 17250 1
+ 17244 17312
= 17330 17331
* 17 8446
+ 17333 5
+ 17334 1
+ 17333 8
= 17335 17336
all 17337
spec 23 17222 2425
spec 17338 17238 17339
spec 17332 5 17340
subst 17266 17268 17229 17329 17341
refl 17262
law 17343
subst 17265 17261 17229 17342 17344
+ 17251 1
+ 8481 17330
= 17346 17347
spec 8886 17239 8887
spec 17348 5 17349
subst 17260 17262 17230 17345 17350
refl 17256
law 17352
subst 17259 17255 17230 17351 17353
+ 17252 1
+ 9145 17346
= 17355 17356
spec 10159 17240 10160
spec 17357 5 17358
subst 17254 17256 17231 17354 17359
= 17235 42
= 17234 1
+ 17222 17
+ 64 17363
* 17364 2081
+ 17244 112
+ 9145 17366
* 17367 3800
= 17368 1
+ 64 8434
+ 17370 17239
+ 9145 8481
+ 17372 1
+ 9145 8510
= 17373 17374
spec 10159 8434 10160
spec 17375 17239 17376
* 64 2081
* 17363 2081
+ 17378 17379
* 9145 3800
* 17366 3800
+ 17381 17382
= 17383 1
+ 17370 17379
+ 17372 17382
= 17386 17373
= 17382 1
+ 17222 17225
+ 17389 17226
+ 17244 17247
+ 17391 1
+ 17244 17278
= 17392 17393
spec 17338 17225 17339
spec 17394 17226 17395
* 17222 2081
* 17 2081
+ 17397 17398
* 17244 3800
* 112 3800
+ 17400 17401
= 17402 1
+ 17389 17398
+ 17391 17401
= 17405 17392
= 17401 1
+ 16641 9208
* 112 51
+ 17409 17243
= 17410 17295
spec 53 17 2425
refl 17408
law 17413
subst 17411 16641 17 17412 17414
* 112 313
+ 17409 335
= 17416 17417
* 127 8
* 127 5
+ 17420 8948
= 17419 17421
all 17422
spec 74 17 2425
spec 17423 51 17424
spec 17418 112 17425
subst 17407 17408 17226 17415 17426
refl 17404
law 17428
subst 17406 17398 17226 17427 17429
+ 1 17401
= 17402 17431
= 17400 1
* 17222 51
* 17222 112
+ 17434 17435
* 17244 51
* 17244 127
+ 17437 17438
= 17439 1
+ 17222 17435
+ 17244 17438
= 17442 17271
= 17438 1
* 9208 112
* 1 17445
* 17243 127
* 5 17447
= 17448 59
* 17243 1
* 112 8948
= 17450 17451
* 17420 1
* 127 59
= 17453 17454
all 17455
spec 86 17 2425
spec 17456 112 17457
spec 17452 112 17458
refl 17446
law 17460
subst 17449 17445 17224 17459 17461
* 17244 1
* 5 17450
= 17463 17464
spec 85 9208 9004
spec 17465 112 17466
subst 17444 17446 17225 17462 17467
refl 17441
law 17469
subst 17443 17435 17225 17468 17470
+ 1 17438
= 17439 17472
spec 53 17222 2425
refl 17436
law 17475
subst 17473 17434 17222 17474 17476
subst 17440 17441 17389 17471 17477
* 17244 313
+ 17437 17463
= 17479 17480
* 17333 8
* 17333 5
* 17333 1
+ 17483 17484
= 17482 17485
all 17486
spec 74 17222 2425
spec 17487 51 17488
spec 17481 112 17489
subst 17433 17436 17389 17478 17490
refl 17399
law 17492
subst 17432 17397 17389 17491 17493
subst 17403 17404 17390 17430 17494
* 17366 1
+ 17463 335
= 17496 17497
* 17334 1
+ 17484 59
= 17499 17500
all 17501
spec 80 17222 2425
spec 17502 17 17503
spec 17498 2081 17504
subst 17388 17399 17390 17495 17505
subst 17388 17390 17239 17396 17506
refl 17385
law 17508
subst 17387 17379 17239 17507 17509
+ 1 17382
= 17383 17511
= 17381 1
* 64 51
+ 17514 9151
* 9145 51
+ 17516 9154
= 17517 1
+ 64 9151
+ 9145 9154
= 17520 9232
refl 17519
law 17522
subst 17521 9151 8434 9200 17523
+ 1 9154
= 17517 17525
spec 53 64 2425
refl 17515
law 17528
subst 17526 17514 64 17527 17529
subst 17518 17519 17370 17524 17530
* 9145 313
+ 17516 9196
= 17532 17533
spec 10119 51 10120
spec 17534 112 17535
subst 17513 17515 17370 17531 17536
refl 17380
law 17538
subst 17512 17378 17370 17537 17539
subst 17384 17385 17371 17510 17540
* 17367 1
+ 9196 17496
= 17542 17543
spec 9214 17363 9215
spec 17544 2081 17545
subst 17369 17380 17371 17541 17546
subst 17369 17371 17241 17377 17547
* 17364 380
* 17367 636
= 17550 17542
= 636 1
spec 17012 51 17013
= 1 3173
= 3173 1
s 5702
= 16798 193
add0 112
law 17558
refl 17556
law 17560
subst 17557 5702 112 17559 17561
addS 112 0
law 17563
subst 17555 17556 380 17562 17564
refl 2351
law 17566
subst 17554 2351 380 17565 17567
subst 17552 2351 2081 17553 17568
refl 17549
law 17570
subst 17551 380 2081 17569 17571
* 1 636
= 17234 17573
= 17233 1
+ 64 17222
+ 17576 17
+ 9145 17244
+ 17578 1
+ 9145 17271
= 17579 17580
spec 10159 17222 10160
spec 17581 17 17582
= 17233 2986
= 17232 1
* 1 17281
* 5 25
+ 9145 59
= 17587 17588
spec 73 5 16687
spec 17589 9208 17590
= 17232 59
= 17218 1
= 17218 42
= 8948 9049
spec 66 112 2425
spec 17595 17 17596
refl 523
law 17598
subst 17594 430 9208 17597 17599
subst 17593 9209 17281 17298 17600
refl 526
law 17602
subst 17592 523 17281 17601 17603
subst 17585 17586 17576 17591 17604
refl 527
law 17606
subst 17584 526 17576 17605 17607
subst 17575 17577 17364 17583 17608
refl 528
law 17610
subst 17574 527 17364 17609 17611
subst 17362 17549 17365 17572 17612
subst 17362 17365 17241 17548 17613
refl 529
law 17615
subst 17361 528 17241 17614 17616
subst 17237 17242 17231 17360 17617
subst 17236 529 17231 17618 17616
+ 17225 17281
+ 17222 17620
+ 8434 17621
+ 64 17622
+ 17 17623
+ 17 17243
+ 17247 17625
+ 17244 17626
+ 8481 17627
+ 9145 17628
+ 112 17629
= 17630 1
+ 17 17622
+ 64 17632
+ 112 17628
+ 9145 17634
= 17635 9232
= 17634 1
+ 17 17621
+ 8434 17638
+ 112 17627
+ 8481 17640
= 17641 8510
= 17640 1
+ 17 17620
+ 17222 17644
+ 112 17626
+ 17244 17646
= 17647 17271
= 17646 1
+ 17225 17282
+ 112 17625
+ 17247 17651
= 17652 17278
refl 17650
law 17654
subst 17653 17282 17227 17289 17655
+ 112 17278
+ 17247 113
= 17657 17658
spec 17286 17225 17287
spec 17659 17281 17660
subst 17649 17650 17228 17656 17661
refl 17645
law 17663
subst 17648 17644 17228 17662 17664
+ 112 17271
+ 17244 113
= 17666 17667
spec 17286 17222 17287
spec 17668 17620 17669
subst 17643 17645 17229 17665 17670
refl 17639
law 17672
subst 17642 17638 17229 17671 17673
+ 112 8510
+ 8481 113
= 17675 17676
spec 17286 8434 17287
spec 17677 17621 17678
subst 17637 17639 17230 17674 17679
refl 17633
law 17681
subst 17636 17632 17230 17680 17682
+ 112 9232
+ 9145 113
= 17684 17685
spec 17286 64 17287
spec 17686 17622 17687
subst 17631 17633 17231 17683 17688
= 17220 113
= 17219 1
+ 1 7360
+ 51 17692
* 17693 17281
+ 5 8444
+ 51 17695
* 17696 17625
= 17697 1
+ 8434 17389
+ 64 17699
+ 17281 17700
+ 8481 17391
+ 9145 17702
+ 17625 17703
= 17704 1
+ 17225 9208
+ 17222 17706
+ 8434 17707
+ 64 17708
+ 5 17709
+ 17247 17243
+ 17244 17711
+ 8481 17712
+ 9145 17713
+ 17 17714
= 17715 1
+ 5 17708
+ 64 17717
+ 17 17713
+ 9145 17719
= 17720 9232
= 17719 1
+ 5 17707
+ 8434 17723
+ 17 17712
+ 8481 17725
= 17726 8510
= 17725 1
+ 5 17706
+ 17222 17729
+ 17 17711
+ 17244 17731
= 17732 17271
+ 17 17278
+ 17247 25
= 17734 17735
spec 16867 17225 16868
spec 17736 9208 17737
refl 17730
law 17739
subst 17733 17729 17620 17738 17740
+ 17 17271
+ 17244 25
= 17742 17743
spec 16867 17222 16868
spec 17744 17706 17745
subst 17728 17730 17621 17741 17746
refl 17724
law 17748
subst 17727 17723 17621 17747 17749
+ 17 8510
+ 8481 25
= 17751 17752
spec 16867 8434 16868
spec 17753 17707 17754
subst 17722 17724 17622 17750 17755
refl 17718
law 17757
subst 17721 17717 17622 17756 17758
+ 17 9232
+ 9145 25
= 17760 17761
spec 16867 64 16868
spec 17762 17708 17763
subst 17716 17718 17623 17759 17764
+ 9208 17700
+ 5 17766
+ 17243 17703
+ 17 17768
= 17769 25
= 17768 1
+ 9208 17699
+ 64 17772
+ 17243 17702
+ 9145 17774
= 17775 9232
= 17774 1
+ 9208 17389
+ 8434 17778
+ 17243 17391
+ 8481 17780
= 17781 8510
= 17780 1
+ 9208 17225
+ 17222 17784
+ 17243 17247
+ 17244 17786
= 17787 17271
spec 17296 17225 17297
refl 17785
law 17790
subst 17788 17784 17706 17789 17791
+ 17243 17271
+ 17244 17294
= 17793 17794
+ 8446 8
+ 8446 1
+ 5 17797
= 17796 17798
all 17799
spec 34 9208 2425
spec 17800 17222 17801
spec 17795 17225 17802
subst 17783 17785 17707 17792 17803
refl 17779
law 17805
subst 17782 17778 17707 17804 17806
+ 17243 8510
+ 8481 17294
= 17808 17809
spec 17800 8434 17801
spec 17810 17389 17811
subst 17777 17779 17708 17807 17812
refl 17773
law 17814
subst 17776 17772 17708 17813 17815
+ 17243 9232
+ 9145 17294
= 17817 17818
spec 17800 64 17801
spec 17819 17699 17820
subst 17771 17773 17709 17816 17821
refl 17767
law 17823
subst 17770 17766 17709 17822 17824
+ 17625 1
+ 17 17294
= 17826 17827
spec 16547 9208 16548
spec 17828 17700 17829
subst 17705 17767 17710 17825 17830
subst 17705 17710 17623 17765 17831
* 51 17281
* 17692 17281
+ 17833 17834
* 51 17625
* 17695 17625
+ 17836 17837
= 17838 1
+ 17281 17834
+ 17625 17837
= 17841 17826
= 17837 1
+ 8434 17225
+ 17576 17844
+ 8481 17247
+ 17578 17846
= 17847 1
+ 17222 17844
+ 64 17849
+ 17244 17846
+ 9145 17851
= 17852 9232
+ 17244 8510
+ 8481 17271
= 17854 17855
+ 17333 1
+ 5 17857
= 17336 17858
all 17859
spec 34 17222 2425
spec 17860 8434 17861
spec 17856 17225 17862
refl 17850
law 17864
subst 17853 17849 17699 17863 17865
spec 17581 17844 17582
subst 17848 17850 17700 17866 17867
* 7360 17281
+ 17586 17869
* 5 17625
* 8444 17625
+ 17871 17872
= 17873 1
+ 17576 17869
+ 17578 17872
= 17876 17579
= 17872 1
* 7360 5
* 7360 9208
+ 17879 17880
* 8444 17
* 8444 17243
+ 17882 17883
= 17884 1
+ 8434 17880
+ 8481 17883
= 17887 8510
= 17883 1
* 112 9208
* 1 17890
* 127 17243
* 5 17892
= 17893 59
= 17892 1
* 430 112
* 11660 127
= 17897 9049
refl 17896
law 17899
subst 17898 430 9208 17597 17900
= 1 17897
* 11660 1
* 127 335
= 17903 17904
spec 8933 17 8934
spec 17905 112 17906
subst 17902 17896 17890 17907 17900
subst 17895 17896 17445 17901 17908
subst 17895 17445 17224 17459 17909
refl 17891
law 17911
subst 17894 17890 17224 17910 17912
* 8444 1
* 5 8948
= 17914 17915
spec 85 112 9004
spec 17916 9208 17917
subst 17889 17891 17225 17913 17918
refl 17886
law 17920
subst 17888 17880 17225 17919 17921
+ 1 17883
= 17884 17923
= 17882 1
* 1 148
* 5 146
= 17927 59
spec 17595 5 17596
refl 17926
law 17930
subst 17928 148 8433 17929 17931
spec 17916 5 17917
subst 17925 17926 8434 17932 17933
refl 17881
law 17935
subst 17924 17879 8434 17934 17936
subst 17885 17886 17844 17922 17937
* 8444 25
+ 17882 17914
= 17939 17940
* 7249 8
* 7249 5
* 7249 1
+ 17943 17944
= 17942 17945
all 17946
spec 74 7360 2425
spec 17947 5 17948
spec 17941 9208 17949
subst 17878 17881 17844 17938 17950
refl 17875
law 17952
subst 17877 17869 17844 17951 17953
+ 1 17872
= 17873 17955
refl 17870
law 17957
subst 17956 17586 17576 17591 17958
subst 17874 17875 17845 17954 17959
* 17695 1
+ 59 17914
= 17961 17962
spec 79 7360 16712
spec 17963 17281 17964
subst 17843 17870 17845 17960 17965
subst 17843 17845 17700 17868 17966
refl 17840
law 17968
subst 17842 17834 17700 17967 17969
+ 1 17837
= 17838 17971
= 17836 1
* 51 9208
+ 244 17974
* 51 17243
+ 7262 17976
= 17977 1
+ 5 17974
+ 17 17976
= 17980 25
spec 56 9208 2425
refl 17979
law 17983
subst 17981 17974 9208 17982 17984
+ 1 17976
= 17977 17986
refl 17975
law 17988
subst 17987 244 5 9303 17989
subst 17978 17979 17281 17985 17990
* 51 25
+ 7262 55
= 17992 17993
spec 9126 5 9127
spec 17994 9208 17995
subst 17973 17975 17281 17991 17996
refl 17835
law 17998
subst 17972 17833 17281 17997 17999
subst 17839 17840 17701 17970 18000
* 17696 1
+ 55 17961
= 18002 18003
spec 7340 17692 7341
spec 18004 17281 18005
subst 17698 17835 17701 18001 18006
subst 17698 17701 17623 17832 18007
* 17693 523
* 17696 17218
= 18010 18002
refl 18009
law 18012
subst 18011 523 17281 17601 18013
* 1 17218
= 17219 18015
= 741 1
+ 17692 51
+ 17695 51
= 18019 1
+ 51 7360
+ 1 18021
+ 5 313
= 18023 2635
spec 34 1 2425
spec 33 51 18025
spec 18024 7360 18026
+ 7360 51
+ 1 18028
+ 8444 51
+ 5 18030
= 18031 8
+ 8444 1
+ 1 8444
= 18033 18034
spec 15 7360 2425
spec 18035 51 18036
refl 18029
law 18038
subst 18032 18028 18021 18037 18039
+ 17695 1
+ 5 18033
= 18041 18042
spec 22 7360 16588
spec 18043 51 18044
subst 18020 18029 18022 18040 18045
subst 18020 18022 17693 18027 18046
s 17692
= 1 18019
+ 17692 0
s 18050
+ 17695 0
s 18052
= 18053 193
add0 17692
law 18055
refl 18051
law 18057
subst 18054 18050 17692 18056 18058
addS 17692 0
law 18060
subst 18020 18051 18048 18059 18061
refl 18018
law 18063
subst 18049 18018 18048 18062 18064
= 741 193
= 643 1
* 2081 1
* 3800 5
= 18069 1
+ 55 335
+ 244 17420
= 18072 1
+ 1 335
+ 5 17420
= 18075 8
spec 17595 1 17596
refl 18074
law 18078
subst 18076 335 7360 18077 18079
+ 1 17420
= 18072 18081
refl 18071
law 18083
subst 18082 55 1 4332 18084
subst 18073 18074 17692 18080 18085
* 3800 1
+ 55 8948
= 18087 18088
spec 7340 112 7341
spec 18089 1 18090
subst 18070 18071 17692 18086 18091
= 643 64
refl 385
law 18094
subst 18093 380 2081 17569 18095
subst 18067 18068 17692 18092 18096
refl 522
law 18098
subst 18066 385 17692 18097 18099
subst 18017 18048 18018 18065 18100
subst 18017 18018 17693 18047 18101
refl 524
law 18103
subst 18016 522 17693 18102 18104
subst 17691 18009 17694 18014 18105
subst 17691 17694 17623 18008 18106
refl 525
law 18108
subst 17690 524 17623 18107 18109
subst 17221 17624 17231 17689 18110
subst 17221 17231 529 17619 18111
gen 18112
gen 18113
gen 18114
gen 18115
mp 534 17217 18116
intro 18117
imp 501 16029
all 18119
imp 18120 89
all 18121
imp 18122 89
imp 204 18123
all 18124
spec 18124 1 2425
spec 92 1 2425
mp 92 18126 18127
intro 18128
imp 384 16029
all 18130
imp 18131 89
all 18132
imp 18133 89
imp 234 18134
imp 18124 18135
all 18136
imp 2023 512
all 18138
imp 18139 89
all 18140
imp 18141 89
imp 97 18142
ind 18124
* 6 112
s 18145
* 18146 1
* 264 0
s 18148
= 18147 18149
imp 18150 89
all 18151
imp 18152 89
imp 2023 18153
all 18154
spec 18140 0 2425
spec 181 1 2425
imp 97 186
imp 262 18158
all 10328
spec 125 193 2425
spec 18160 0 18161
spec 18159 1 18162
mp 2023 18163 2425
spec 97 1 2425
mp 97 18164 18165
mp 180 18157 18166
intro 18167
dne 18168
intro 18169
gen 18170
mp 18155 18156 18171
intro 18172
intro 18173
mp 18143 18144 18174
spec 15282 5 15283
mp 102 18176 15285
mp 234 18177 2425
mp 204 2425 18178
* 14774 17
s 18180
= 16039 18181
imp 18182 89
all 18183
imp 18184 89
imp 5487 18185
all 18186
imp 18187 89
all 18188
imp 18189 89
* 462 5
= 18191 16226
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
* 592 5
= 18198 16237
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 2253 18205
imp 5268 18206
imp 14772 18207
imp 14765 18208
imp 14343 14822
imp 326 18210
all 18211
* 760 5
s 16262
= 18213 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 234 18221
imp 2683 18222
imp 18212 18223
imp 14818 18224
all 18225
= 313 597
imp 18227 89
all 18228
imp 18229 89
= 59 765
imp 18231 89
all 18232
imp 18233 89
imp 445 18234
imp 326 18235
all 18236
* 793 5
* 14071 1
s 18239
= 18238 18240
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 234 18247
imp 457 18248
imp 18237 18249
imp 18230 18250
all 18251
all 18252
spec 478 112 2425
spec 18253 17 18254
spec 18226 17 18255
spec 18209 5 18256
mp 441 18257 2425
mp 453 18258 2425
spec 92 17 2425
mp 5212 18259 18260
mp 815 18261 2425
= 7 638
imp 18263 89
all 18264
imp 18265 89
* 16367 17
s 18267
= 16399 18268
imp 18269 89
all 18270
imp 18271 89
imp 18266 18272
all 18273
imp 18274 89
all 18275
imp 18276 89
= 7 848
imp 18278 89
all 18279
imp 18280 89
* 15035 1
* 15066 17
s 18283
= 18282 18284
imp 18285 89
all 18286
imp 18287 89
imp 18281 18288
all 18289
imp 18290 89
all 18291
imp 18292 89
* 127 18268
+ 18294 17
* 16367 18295
s 18296
= 16399 18297
imp 18298 89
all 18299
imp 18300 89
imp 18266 18301
all 18302
* 17 16226
+ 18304 1
spec 18291 18305 2425
* 793 1
= 18307 5
imp 18308 89
all 18309
imp 18310 89
s 16472
* 16088 18312
* 112 18312
+ 18314 5
* 14774 18315
s 18316
= 1 18297
* 16367 1
s 18319
* 127 18320
+ 18321 1
* 16367 18322
s 18323
* 16369 18320
= 18324 18325
* 15066 1
s 18327
* 5 18328
+ 18329 1
* 15066 18330
s 18331
* 15066 5
s 18333
* 18334 18328
= 18332 18335
all 18336
spec 489 14774 2425
spec 18337 112 18338
spec 18326 5 18339
refl 18317
law 18341
subst 18318 18317 18313 18340 18342
imp 5488 89
* 16369 18268
= 16399 18345
imp 18346 89
all 18347
imp 18348 89
* 15066 446
s 18350
= 18307 18351
imp 18352 89
all 18353
imp 18354 89
* 18351 5
= 18307 18356
imp 18357 89
all 18358
imp 18359 89
imp 18355 18360
= 16319 17
imp 18362 89
all 18363
imp 18364 89
= 16319 69
imp 18366 89
all 18367
imp 18368 89
imp 18365 18369
all 18370
* 193 590
s 18372
spec 346 18373 2425
spec 18371 16088 18374
spec 18361 18312 18375
= 18282 18351
imp 18377 89
all 18378
imp 18379 89
imp 16396 18380
spec 18381 1 2425
spec 210 1 2425
spec 209 127 18383
spec 349 1 2425
spec 348 127 18385
mp 18266 18386 2425
mp 3000 18384 18387
mp 18344 18388 2425
mp 2508 18382 18389
mp 16403 18376 18390
mp 18349 2425 18391
intro 18392
* 15066 112
s 18394
* 18351 18395
= 18282 18396
imp 18397 89
all 18398
imp 18399 89
subst 3021 1 127 2425 3030
* 848 765
s 18402
* 18403 1
= 18404 5
imp 18405 89
all 18406
imp 18407 89
* 18312 16088
= 1 18345
* 16369 1
* 1 16369
= 18411 18412
spec 66 16088 2425
spec 18413 18312 18414
refl 18313
law 18416
subst 18410 18313 18409 18415 18417
* 14041 1
= 18419 18268
imp 18420 89
all 18421
imp 18422 89
= 18404 18395
imp 18424 89
all 18425
imp 18426 89
* 18395 5
= 18404 18428
imp 18429 89
all 18430
imp 18431 89
imp 18427 18432
* 1022 798
s 18434
* 18435 1
= 18436 17
imp 18437 89
all 18438
imp 18439 89
= 18436 69
imp 18441 89
all 18442
imp 18443 89
imp 18440 18444
all 18445
spec 346 14012 2425
spec 18446 18312 18447
spec 18433 16088 18448
* 14012 17
= 18450 18312
spec 18421 17 2425
mp 18451 18452 2425
intro 18453
mp 18423 18449 18454
subst 18408 18409 18313 18418 18455
subst 18400 127 1 18401 18456
mp 18349 2425 18457
intro 18458
mp 18344 18393 18459
intro 18460
dne 18461
subst 18311 18313 18317 18343 18462
intro 18463
gen 18464
mp 18303 18306 18465
intro 18466
mp 18293 2425 18467
intro 18468
gen 18469
mp 18194 2425 18470
intro 18471
dne 18472
mp 18277 2425 18473
intro 18474
gen 18475
mp 18197 18262 18476
intro 18477
dne 18478
mp 18190 2425 18479
intro 18480
gen 18481
mp 18122 18179 18482
intro 18483
dne 18484
intro 18485
intro 18486
gen 18487
mp 18137 18175 18488
mp 18125 18129 18489
intro 18490
intro 18491
gen 18492
gen 18493
mp 521 18118 18494
intro 18495
s 148
* 17 18497
+ 18498 5
* 112 18499
s 18500
= 18501 1
* 17 17
* 5 18503
* 1 18504
+ 9243 9145
+ 18505 18506
+ 51 18507
s 430
* 18509 18497
= 1 18510
= 18510 1
+ 51 9145
+ 51 9243
* 18513 18514
+ 51 9208
+ 51 8433
* 18516 18517
= 18518 1
+ 18505 9145
+ 18514 18520
* 5 17224
+ 18522 9208
+ 18517 18523
= 18524 1
+ 9243 18520
+ 51 18526
+ 8433 18523
+ 51 18528
= 18529 313
+ 18522 1
+ 8433 18531
+ 8433 1
+ 18522 18533
= 18532 18534
+ 8480 8
+ 8480 1
+ 5 18537
= 18536 18538
all 18539
spec 34 9243 2425
spec 18540 18505 18541
spec 18535 9145 18542
refl 18527
law 18544
subst 18530 18526 18507 18543 18545
+ 18517 1
+ 51 18533
= 18547 18548
spec 2637 9243 2638
spec 18549 18520 18550
subst 18525 18527 18508 18546 18551
* 51 18514
* 9145 18514
+ 18553 18554
* 51 18517
* 9208 18517
+ 18556 18557
= 18558 1
+ 18514 18554
+ 18517 18557
= 18561 18547
= 18557 1
+ 9145 18505
+ 9208 1
+ 1 9208
= 18565 18566
spec 15 9145 2425
spec 18567 18505 18568
* 9145 9243
+ 17516 18570
* 9208 51
* 9208 8433
+ 18572 18573
= 18574 1
+ 9145 18570
+ 9208 18573
= 18577 18565
= 18573 1
* 1 18503
* 5 18580
* 5 17223
* 17 18582
= 18583 1
* 64 18503
spec 9198 18503 9199
* 59 18503
* 69 17223
* 1 17223
= 18588 18589
refl 18587
law 18591
subst 18590 59 64 9246 18592
= 1 18588
spec 84 18503 9251
subst 18594 18587 18581 18595 18592
subst 18584 18587 18585 18593 18596
subst 18584 18585 18505 18586 18597
* 17 9243
* 5 18599
* 112 8433
* 17 18601
= 18602 70
= 18601 1
* 9243 17
* 8433 1
* 5 335
= 18606 18607
spec 85 17 9004
spec 18608 17 18609
* 70 17
* 148 112
= 18612 7360
spec 11110 1 11111
refl 18611
law 18615
subst 18613 70 9243 18614 18616
= 1 18612
spec 17456 1 17457
spec 8972 17 18619
subst 18618 18611 18599 18620 18616
subst 18604 18611 18605 18617 18621
subst 18604 18605 18580 18610 18622
refl 18600
law 18624
subst 18603 18599 18580 18623 18625
spec 11119 9243 11120
subst 18579 18600 18581 18626 18627
subst 18579 18581 18505 18598 18628
refl 18576
law 18630
subst 18578 18570 18505 18629 18631
+ 1 18573
= 18574 18633
spec 53 9145 2425
refl 18571
law 18636
subst 18634 17516 9145 18635 18637
subst 18575 18576 18564 18632 18638
* 9208 313
+ 18572 9211
= 18640 18641
* 17243 8
* 17243 5
+ 18644 17450
= 18643 18645
all 18646
spec 74 9145 2425
spec 18647 51 18648
spec 18642 9243 18649
subst 18563 18571 18564 18639 18650
subst 18563 18564 18520 18569 18651
refl 18560
law 18653
subst 18562 18554 18520 18652 18654
+ 1 18557
= 18558 18656
= 18556 1
* 51 51
* 51 9243
+ 18659 18660
* 51 8433
+ 18659 18662
= 18663 1
+ 51 18660
+ 51 18662
= 18666 313
spec 56 9243 2425
refl 18665
law 18669
subst 18667 18660 9243 18668 18670
+ 1 18662
= 18663 18672
spec 56 51 2425
refl 18661
law 18675
subst 18673 18659 51 18674 18676
subst 18664 18665 18514 18671 18677
* 51 313
+ 18659 55
= 18679 18680
spec 9126 51 9127
spec 18681 9243 18682
subst 18658 18661 18514 18678 18683
refl 18555
law 18685
subst 18657 18553 18514 18684 18686
subst 18559 18560 18521 18655 18687
* 18516 1
+ 55 9211
= 18689 18690
spec 7340 9145 7341
spec 18691 18514 18692
subst 18519 18555 18521 18688 18693
subst 18519 18521 18508 18552 18694
* 18513 480
* 18516 18497
= 18697 18689
= 18497 1
+ 9243 51
+ 1 8433
= 18533 18701
spec 15 9243 2425
spec 18702 51 18703
s 9243
+ 8433 51
= 1 18706
= 18706 1
+ 9243 0
s 18709
+ 8433 0
s 18711
= 18712 193
add0 9243
law 18714
refl 18710
law 18716
subst 18713 18709 9243 18715 18717
addS 9243 0
law 18719
subst 18708 18710 18705 18718 18720
refl 18700
law 18722
subst 18707 18700 18705 18721 18723
= 18497 193
refl 480
law 18726
subst 18725 70 9243 18614 18727
subst 18699 18705 18700 18724 18728
subst 18699 18700 18514 18704 18729
refl 18696
law 18731
subst 18698 480 18514 18730 18732
* 1 18497
= 18510 18734
= 18509 1
+ 9145 51
spec 18567 51 18568
s 9145
+ 9208 51
= 1 18740
= 18740 1
+ 9145 0
s 18743
+ 9208 0
s 18745
= 18746 193
add0 9145
law 18748
refl 18744
law 18750
subst 18747 18743 9145 18749 18751
addS 9145 0
law 18753
subst 18742 18744 18739 18752 18754
refl 18737
law 18756
subst 18741 18737 18739 18755 18757
= 18509 193
refl 485
law 18760
subst 18759 69 9145 11112 18761
subst 18736 18739 18737 18758 18762
subst 18736 18737 18513 18738 18763
refl 486
law 18765
subst 18735 485 18513 18764 18766
subst 18512 18696 18515 18733 18767
subst 18512 18515 18508 18695 18768
subst 18511 486 18508 18769 18766
+ 18507 51
+ 8433 9208
+ 18522 18772
+ 18773 51
= 18774 1
+ 51 18506
+ 18505 18776
+ 18522 313
+ 51 18531
= 18778 18779
* 17 17246
+ 18781 8
+ 18781 1
+ 5 18783
= 18782 18784
all 18785
spec 34 18505 2425
spec 18786 51 18787
spec 18780 18506 18788
+ 18506 51
+ 18505 18790
+ 18772 51
+ 18522 18792
= 18793 18531
= 18792 1
+ 9243 18513
+ 8433 313
= 18797 18548
spec 18540 51 18541
spec 18798 9145 18799
+ 9243 18737
+ 8433 18740
= 18802 18533
refl 18801
law 18804
subst 18803 18737 18513 18738 18805
+ 18772 1
+ 8433 18565
= 18807 18808
+ 8480 5
+ 18810 1
= 18811 18536
all 18812
spec 23 9243 2425
spec 18813 9145 18814
spec 18809 51 18815
subst 18795 18801 18796 18806 18816
subst 18795 18796 18776 18800 18817
refl 18791
law 18819
subst 18794 18790 18776 18818 18820
+ 18773 1
+ 18522 18807
= 18822 18823
+ 18781 5
+ 18825 1
= 18826 18782
all 18827
spec 23 18505 2425
spec 18828 18506 18829
spec 18824 51 18830
subst 18775 18791 18777 18821 18831
subst 18775 18777 18508 18789 18832
s 18507
= 1 18774
+ 18507 0
s 18836
+ 18773 0
s 18838
= 18839 193
add0 18507
law 18841
refl 18837
law 18843
subst 18840 18836 18507 18842 18844
addS 18507 0
law 18846
subst 18775 18837 18834 18845 18847
refl 18771
law 18849
subst 18835 18771 18834 18848 18850
= 18501 193
= 18500 1
* 1 9145
+ 18854 5
+ 1 18855
* 17 18856
* 5 9208
+ 18858 17
+ 5 18859
* 112 18860
= 18861 1
* 17 18855
+ 70 18863
* 112 18859
+ 148 18865
= 18866 1
+ 9243 18863
+ 8433 18865
= 18869 18533
= 18865 1
* 17 18854
+ 18872 69
* 112 18858
+ 18874 430
= 18875 1
+ 18505 69
+ 18522 430
= 18878 18531
refl 18877
law 18880
subst 18879 69 9145 11112 18881
+ 1 430
= 18875 18883
= 18874 1
* 17 9145
* 1 18886
* 5 17890
= 18888 59
= 17890 1
* 9145 17
spec 11119 17 11120
* 69 17
= 17896 7360
refl 18893
law 18895
subst 18894 69 9145 11112 18896
= 1 17896
* 430 1
* 112 70
= 18899 18900
spec 17456 5 17457
spec 18901 17 18902
subst 18898 18893 18886 18903 18896
subst 18890 18893 18891 18897 18904
subst 18890 18891 18504 18892 18905
refl 18887
law 18907
subst 18889 18886 18504 18906 18908
* 9243 9145
spec 18608 9145 18609
* 70 9145
* 148 9208
= 18913 17222
refl 18912
law 18915
subst 18914 70 9243 18614 18916
= 1 18913
spec 8972 9145 18619
subst 18918 18912 18872 18919 18916
subst 18885 18912 18910 18917 18920
subst 18885 18910 18887 18911 18921
subst 18885 18887 18505 18909 18922
refl 18873
law 18924
subst 18884 18872 18505 18923 18925
subst 18876 18877 18520 18882 18926
+ 18858 1
* 112 18928
+ 18874 335
= 18929 18930
spec 17423 18854 17424
spec 18931 5 18932
subst 18871 18873 18520 18927 18933
refl 18868
law 18935
subst 18870 18863 18520 18934 18936
+ 1 18865
= 18866 18938
refl 18864
law 18940
subst 18939 70 9243 18614 18941
subst 18867 18868 18526 18937 18942
spec 17423 1 17424
spec 9678 18855 18944
subst 18862 18864 18526 18943 18945
subst 18862 18526 18507 18543 18946
= 18500 335
= 18499 1
+ 18855 1
+ 18859 5
= 18951 1
+ 18854 13
+ 18858 8
+ 5 18928
= 18954 18955
* 17 17243
+ 18957 8
+ 18957 1
+ 5 18959
= 18958 18960
all 18961
spec 34 18854 2425
spec 18962 1 18963
spec 18956 5 18964
+ 18854 8
+ 18858 18
= 18967 18928
refl 18966
law 18969
subst 18968 8 13 16825 18970
+ 18859 1
+ 18858 25
= 18972 18973
+ 18957 5
+ 18975 1
= 18976 18958
all 18977
spec 23 18854 2425
spec 18978 5 18979
spec 18974 1 18980
subst 18952 18966 18953 18971 18981
subst 18952 18953 18856 18965 18982
= 18499 13
= 18498 1
* 5 18514
* 17 18517
= 18987 1
+ 5 18854
spec 2664 18854 2665
* 5 9243
+ 5890 18991
* 17 8433
+ 16641 18993
= 18994 1
+ 5 18991
+ 17 18993
= 18997 25
= 18993 1
* 64 17
spec 9198 17 9199
* 59 17
* 69 112
= 19003 7360
refl 19002
law 19005
subst 19004 59 64 9246 19006
= 1 19003
spec 84 17 9251
subst 19008 19002 18991 19009 19006
subst 18999 19002 19000 19007 19010
subst 18999 19000 18854 19001 19011
refl 18996
law 19013
subst 18998 18991 18854 19012 19014
+ 1 18993
= 18994 19016
refl 18992
law 19018
subst 19017 5890 5 16659 19019
subst 18995 18996 18989 19015 19020
spec 16666 9243 16667
subst 18988 18992 18989 19021 19022
subst 18988 18989 18855 18990 19023
= 18498 70
refl 481
law 19026
subst 19025 480 18514 18730 19027
subst 18985 18986 18855 19024 19028
refl 482
law 19030
subst 18984 481 18855 19029 19031
subst 18949 18950 18856 18983 19032
refl 483
law 19034
subst 18948 482 18856 19033 19035
subst 18853 18857 18507 18947 19036
refl 484
law 19038
subst 18852 483 18507 19037 19039
subst 18502 18834 18771 18851 19040
subst 18502 18771 18508 18833 19041
subst 18502 18508 486 18770 19042
gen 19043
gen 19044
gen 19045
mp 490 18496 19046
intro 19047
* 13403 5
* 14012 1
s 19050
= 19049 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
= 58 446
imp 19059 89
all 19060
spec 14771 193 2425
spec 317 1 2425
mp 317 19062 19063
imp 710 186
imp 2806 19065
spec 18160 17 18161
spec 19066 112 19067
+ 193 5
= 19069 17
spec 499 5 2425
+ 6 17
= 19072 1
+ 51 13
+ 168 5
= 1 19075
= 19075 1
+ 51 17
+ 19078 5
= 19079 1
+ 51 18
= 19081 313
refl 2635
law 19083
subst 19082 8 13 16825 19084
+ 19078 1
+ 51 25
= 19086 19087
spec 2637 5 2638
spec 19088 1 19089
subst 19080 2635 19074 19085 19090
= 19075 13
= 168 1
= 2142 1
s 5694
= 19095 193
refl 3734
law 19097
subst 19096 2776 5 5885 19098
addS 5 0
law 19100
subst 19094 3734 6 19099 19101
subst 2423 2214 6 19102 3482
subst 19093 2214 2625 2666 19103
refl 7
law 19105
subst 19092 6 2625 19104 19106
subst 19077 2634 19074 19091 19107
subst 19076 7 19074 19108 19106
+ 313 5
spec 2637 1 2638
spec 2636 5 19111
= 19072 42
refl 19069
law 19114
subst 19113 193 313 3745 19115
subst 19073 19110 19074 19112 19116
subst 19073 19074 7 19109 19117
subst 19073 7 17 2425 19118
mp 19070 19071 19119
intro 19120
mp 501 19068 19121
mp 1311 19122 2425
mp 2253 19064 19123
* 14917 5
s 18419
= 19125 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
* 13403 1
* 13402 13402
* 13402 19135
s 19136
= 19134 19137
imp 19138 89
all 19139
= 313 13402
imp 19141 89
all 19142
imp 19143 89
spec 428 458 2425
spec 12386 446 12387
mp 3904 19146 12389
mp 14818 19147 2425
mp 19144 19145 19148
* 638 765
s 19150
* 19151 5
s 18404
= 19152 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
* 636 17
* 636 14916
* 19161 19162
+ 19163 5
* 14917 19164
= 19165 19126
imp 19166 89
all 19167
imp 19168 89
* 380 13402
* 11931 19170
+ 19171 1
spec 19158 19172 2425
* 13403 19172
* 14012 19171
s 19175
= 19174 19176
spec 19167 19171 2425
= 19165 1
* 13403 19171
+ 19180 19134
* 14917 19163
+ 19182 19125
= 19183 1
+ 19180 19137
* 14916 14916
* 14916 19186
s 19187
+ 19182 19188
= 19189 1
* 591 19171
s 19191
+ 19180 19192
* 13950 19163
s 19194
+ 19182 19195
= 19196 1
+ 13403 591
* 19198 19171
s 19199
+ 14917 13950
* 19201 19163
s 19202
* 1 19163
s 19204
= 19203 19205
= 1 14041
= 14041 1
+ 380 168
* 19209 590
s 19210
+ 636 380
* 19212 597
s 19213
= 19214 1
+ 13402 591
s 19216
= 1 19201
+ 14917 1
+ 14916 1
s 19220
= 19219 19221
spec 11 13402 2425
spec 19222 591 19223
refl 19198
law 19225
subst 19218 19198 19217 19224 19226
= 19214 193
* 19212 1
+ 646 385
= 19229 19230
+ 638 5
* 19232 1
+ 6023 59
= 19233 19234
all 19235
spec 80 380 2425
spec 19236 168 19237
spec 19231 590 19238
refl 19211
law 19240
subst 19228 19210 19216 19239 19241
subst 19215 19217 19198 19227 19242
s 7295
= 14041 19244
s 1579
= 1 19212
addS 380 17
law 19248
refl 19209
law 19250
subst 19247 19209 19246 19249 19251
= 638 193
+ 636 112
= 1 19254
refl 1579
law 19256
subst 19255 1579 127 2425 19257
refl 636
law 19259
subst 19253 127 1579 19258 19260
subst 16794 19246 19209 19252 19261
refl 14012
law 19263
subst 19245 636 19209 19262 19264
subst 19208 19211 19198 19243 19265
subst 19207 14012 19198 19266 19264
refl 19200
law 19268
subst 19206 19198 14012 19267 19269
+ 19180 19191
s 19271
+ 19182 19194
s 19273
= 19274 193
= 1 19202
* 19201 1
* 14917 1
* 13950 1
+ 19278 19279
= 19277 19280
+ 19151 5
* 19282 1
* 19151 1
+ 19284 59
= 19283 19285
all 19286
spec 80 13403 2425
spec 19287 591 19288
spec 19281 19171 19289
refl 19199
law 19291
subst 19276 19199 19271 19290 19292
refl 19272
law 19294
subst 19275 19271 19199 19293 19295
addS 19180 19191
law 19297
subst 19197 19272 19200 19296 19298
subst 19197 19200 19176 19270 19299
+ 19182 193
= 19189 19301
= 1 19194
= 19194 1
* 168 11931
* 590 19170
* 19305 19306
* 597 19162
* 1 19308
= 19309 19187
* 380 19161
= 1 19311
= 19311 1
* 380 278
* 636 13167
= 19315 646
refl 19314
law 19317
subst 19316 278 590 2425 19318
+ 18858 8433
+ 9145 19320
+ 5 19321
= 1 19315
= 19315 1
+ 5 9145
* 2081 19325
* 3800 17226
= 19327 1
+ 19325 19320
+ 17226 1
+ 17 18565
= 19330 19331
spec 16547 9145 16548
spec 19332 19320 19333
* 51 19325
* 112 19325
+ 19335 19336
* 51 17226
* 127 17226
+ 19338 19339
= 19340 1
+ 19325 19336
+ 17226 19339
= 19343 19330
= 19339 1
+ 8433 18858
+ 1 8480
= 18537 19347
spec 15 8433 2425
spec 19348 18858 19349
* 112 9145
+ 148 19351
* 127 9208
+ 146 19353
= 19354 1
+ 8433 19351
+ 8480 19353
= 19357 18537
= 19353 1
* 5 430
* 17 11660
= 19361 70
refl 19360
law 19363
subst 19362 430 9208 17597 19364
* 8433 17
* 8480 1
* 17 8948
= 19367 19368
spec 8973 112 8974
spec 19369 17 19370
* 148 17
* 146 112
= 19373 7360
refl 19372
law 19375
subst 19374 148 8433 17929 19376
= 1 19373
* 146 1
* 127 70
= 19379 19380
spec 8933 5 8934
spec 19381 17 19382
subst 19378 19372 19351 19383 19376
subst 19359 19372 19366 19377 19384
subst 19359 19366 19360 19371 19385
subst 19359 19360 18858 19365 19386
refl 19356
law 19388
subst 19358 19351 18858 19387 19389
+ 1 19353
= 19354 19391
refl 19352
law 19393
subst 19392 148 8433 17929 19394
subst 19355 19356 19346 19390 19395
* 127 25
+ 146 8948
= 19397 19398
* 446 8
+ 8929 9007
= 19400 19401
all 19402
spec 74 112 2425
spec 19403 5 19404
spec 19399 9145 19405
subst 19345 19352 19346 19396 19406
subst 19345 19346 19320 19350 19407
refl 19342
law 19409
subst 19344 19336 19320 19408 19410
+ 1 19339
= 19340 19412
= 19338 1
* 51 9145
+ 244 19415
+ 7262 17974
= 19417 1
+ 5 19415
+ 17 17974
= 19420 25
spec 56 9145 2425
refl 19419
law 19423
subst 19421 19415 9145 19422 19424
+ 1 17974
= 19417 19426
refl 19416
law 19428
subst 19427 244 5 9303 19429
subst 19418 19419 19325 19425 19430
spec 17994 9145 17995
subst 19414 19416 19325 19431 19432
refl 19337
law 19434
subst 19413 19335 19325 19433 19435
subst 19341 19342 19329 19411 19436
spec 18089 19325 18090
subst 19328 19337 19329 19437 19438
subst 19328 19329 19322 19334 19439
* 2081 278
* 3800 13167
= 19442 18087
= 13167 1
* 19078 5
* 2081 17
= 19446 1
+ 244 69
+ 7262 430
= 19449 1
+ 5 69
+ 17 430
= 19452 25
refl 19451
law 19454
subst 19453 69 9145 11112 19455
= 19449 18883
refl 19448
law 19458
subst 19457 244 5 9303 19459
subst 19450 19451 19325 19456 19460
= 18068 18071
spec 7340 17 7341
spec 19462 5 19463
subst 19447 19448 19325 19461 19464
= 13167 9243
= 380 1
spec 14454 51 14455
= 1 2351
= 2351 1
= 17556 193
add0 17
law 19472
refl 19095
law 19474
subst 19471 5694 17 19473 19475
addS 17 0
law 19477
subst 19470 19095 168 19476 19478
refl 2142
law 19480
subst 19469 2142 168 19479 19481
subst 19467 2142 19078 19468 19482
refl 278
law 19484
subst 19466 168 19078 19483 19485
subst 19444 19445 19325 19465 19486
refl 19441
law 19488
subst 19443 278 19325 19487 19489
* 1 13167
= 19315 19491
subst 19492 380 2081 17569 19318
subst 19324 19441 19326 19490 19493
subst 19324 19326 19322 19440 19494
subst 19323 19314 19322 19495 19318
+ 5 8433
* 19078 19497
+ 17 8480
* 2081 19499
= 19500 1
+ 9145 18858
+ 19497 19502
+ 9208 18957
+ 19499 19504
= 19505 1
+ 8433 19502
+ 5 19507
+ 8480 19504
+ 17 19509
= 19510 25
= 19509 1
+ 9145 19346
+ 8480 18957
+ 9208 19514
= 19515 18565
refl 19513
law 19517
subst 19516 19346 19320 19350 19518
+ 8480 18565
+ 9208 18537
= 19520 19521
+ 8435 8
+ 8435 1
+ 5 19524
= 19523 19525
all 19526
spec 34 8433 2425
spec 19527 9145 19528
spec 19522 18858 19529
subst 19512 19513 19321 19519 19530
refl 19508
law 19532
subst 19511 19507 19321 19531 19533
+ 19499 1
+ 17 18537
= 19535 19536
spec 16547 8433 16548
spec 19537 19502 19538
subst 19506 19508 19322 19534 19539
* 51 19497
* 17 19497
+ 19541 19542
* 51 19499
* 112 19499
+ 19544 19545
= 19546 1
+ 19497 19542
+ 19499 19545
= 19549 19535
= 19545 1
+ 69 18993
* 112 8480
+ 430 19553
= 19554 1
+ 9145 18993
+ 9208 19553
= 19557 18565
= 19553 1
* 9145 112
spec 11119 112 11120
* 430 127
= 19562 9049
refl 19003
law 19564
subst 19563 69 9145 11112 19565
= 1 19562
spec 18901 112 18902
subst 19567 19003 18993 19568 19565
subst 19559 19003 19560 19566 19569
subst 19559 19560 18858 19561 19570
refl 19556
law 19572
subst 19558 18993 18858 19571 19573
+ 1 19553
= 19554 19575
refl 19552
law 19577
subst 19576 69 9145 11112 19578
subst 19555 19556 19502 19574 19579
* 112 25
+ 430 335
= 19581 19582
spec 17423 5 17424
spec 19583 8433 19584
subst 19551 19552 19502 19580 19585
refl 19548
law 19587
subst 19550 19542 19502 19586 19588
+ 1 19545
= 19546 19590
= 19544 1
+ 244 18662
* 51 8480
+ 7262 19594
= 19595 1
+ 5 18662
+ 17 19594
= 19598 25
spec 56 8433 2425
refl 19597
law 19601
subst 19599 18662 8433 19600 19602
+ 1 19594
= 19595 19604
refl 19593
law 19606
subst 19605 244 5 9303 19607
subst 19596 19597 19497 19603 19608
spec 17994 8433 17995
subst 19592 19593 19497 19609 19610
refl 19543
law 19612
subst 19591 19541 19497 19611 19613
subst 19547 19548 19503 19589 19614
spec 19462 19497 19463
subst 19501 19543 19503 19615 19616
subst 19501 19503 19322 19540 19617
* 19078 11931
* 2081 19161
= 19620 18068
= 19161 1
* 2081 5
* 3800 17
= 19624 1
+ 244 148
+ 7262 146
= 19627 1
+ 5 148
+ 17 146
= 19630 25
refl 19629
law 19632
subst 19631 148 8433 17929 19633
+ 1 146
= 19627 19635
refl 19626
law 19637
subst 19636 244 5 9303 19638
subst 19628 19629 19497 19634 19639
spec 18089 5 18090
subst 19625 19626 19497 19640 19641
= 19161 9243
refl 11931
law 19644
subst 19643 380 2081 17569 19645
subst 19622 19623 19497 19642 19646
refl 19619
law 19648
subst 19621 11931 19497 19647 19649
* 1 19161
= 19311 19651
refl 19305
law 19653
subst 19652 168 19078 19483 19654
subst 19313 19619 19498 19650 19655
subst 19313 19498 19322 19618 19656
subst 19313 19322 19314 19496 19657
subst 19313 19314 13402 19319 19658
subst 19312 19305 13402 19659 19654
* 14916 1
= 19661 19187
= 1 19308
= 19308 1
* 590 380
* 19665 13402
* 597 636
* 19667 14916
* 1 14916
= 19668 19669
spec 7296 380 7297
refl 19666
law 19672
subst 19670 19665 13402 19671 19673
= 1 19668
* 19667 1
* 597 646
= 19676 19677
spec 9417 380 9418
spec 19678 13402 19679
subst 19675 19666 19306 19680 19673
subst 19664 19666 19135 19674 19681
refl 19306
law 19683
subst 19663 19306 19135 19682 19684
refl 19136
law 19686
subst 19662 19135 19306 19685 19687
subst 19310 13402 19305 19660 19688
* 19161 1
* 13950 19690
* 19311 7294
= 19691 19692
* 13996 59
* 643 9528
= 19694 19695
all 19696
* 7235 59
* 952 70
= 19698 19699
all 19700
all 19701
spec 436 168 2425
spec 19702 590 19703
spec 19697 11931 19704
spec 19693 19170 19705
subst 19304 19307 19136 19689 19706
refl 19191
law 19708
subst 19303 19191 19136 19707 19709
refl 19185
law 19711
subst 19302 19136 19191 19710 19712
subst 19190 19193 19176 19300 19713
+ 19182 1
= 19183 19715
refl 19181
law 19717
subst 19716 19134 19137 2425 19718
subst 19184 19185 19176 19714 19719
+ 19163 1
* 14917 19721
+ 19182 19278
= 19722 19723
* 19151 8
+ 19152 19284
= 19725 19726
all 19727
spec 74 13403 2425
spec 19728 19171 19729
spec 19724 1 19730
subst 19179 19181 19176 19720 19731
mp 19177 19178 19732
intro 19733
mp 19169 19173 19734
intro 19735
mp 19160 2425 19736
intro 19737
gen 19738
mp 19140 19149 19739
intro 19740
dne 19741
mp 19133 2425 19742
intro 19743
gen 19744
mp 19061 19124 19745
intro 19746
dne 19747
mp 19058 2425 19748
intro 19749
gen 19750
mp 233 2425 19751
intro 19752
dne 19753
intro 19754
intro 19755
intro 19756
intro 19757
gen 19758
gen 19759
gen 19760
gen 19761
mp 479 19048 19762
intro 19763
* 11660 69
= 19765 1
* 112 83
* 112 69
* 127 19768
= 19769 1
* 112 9197
* 146 148
= 1 19772
spec 19381 70 19382
refl 432
law 19775
subst 19773 432 19771 19774 19776
= 19769 8948
= 19768 1
* 17 148
= 1 19780
= 19780 1
= 19780 70
refl 9197
law 19784
subst 19783 70 9243 18614 19785
subst 19782 18991 18854 19012 19786
subst 19781 9197 18854 19787 19785
* 17 64
= 19351 1
* 1 69
= 19360 59
refl 19791
law 19793
subst 19792 69 9145 11112 19794
* 9243 5
spec 18608 5 18609
* 70 5
= 19372 9243
refl 19798
law 19800
subst 19799 70 9243 18614 19801
= 1 19372
spec 8972 5 18619
subst 19803 19798 19789 19804 19801
subst 19790 19798 19796 19802 19805
subst 19790 19796 19791 19797 19806
subst 19790 19791 18854 19795 19807
= 19768 335
refl 83
law 19810
subst 19809 59 64 9246 19811
subst 19779 19789 18854 19808 19812
subst 19779 18854 9197 19788 19813
refl 19767
law 19815
subst 19778 83 9197 19814 19816
subst 19770 19771 432 19777 19817
spec 17905 59 17906
subst 19766 19767 432 19818 19819
gen 19820
gen 19821
gen 19822
gen 19823
mp 437 19764 19824
intro 19825
spec 419 1 2425
mp 326 19827 2425
* 17 18503
s 19829
= 979 19830
imp 19831 89
all 19832
imp 19833 89
s 59
* 6 19835
= 19836 423
spec 19832 19835 2425
s 64
* 193 19839
* 1 1
* 1 19841
s 19842
= 19840 19843
subst 5203 5 193 2425 5443
* 6 5
s 19846
* 3493 19847
= 19848 1
+ 19841 19842
+ 19841 19850
+ 19841 19851
+ 1 19852
+ 1 19853
+ 1 19854
+ 51 19855
+ 51 19856
* 193 193
* 193 19858
s 19859
* 6 6
* 6 19861
s 19862
= 1 19863
= 19863 1
+ 19856 51
+ 421 422
+ 421 19867
+ 421 19868
+ 5 19869
+ 5 19870
+ 5 19871
+ 51 19872
+ 19873 51
= 19874 1
+ 19855 51
+ 51 19876
+ 19872 51
+ 51 19878
= 19879 313
= 19878 1
+ 51 19854
+ 1 19882
spec 18024 19854 18026
+ 19854 51
+ 1 19885
+ 19871 51
+ 5 19887
= 19888 8
= 19887 1
+ 51 19853
+ 1 19891
spec 18024 19853 18026
+ 19853 51
+ 1 19894
+ 19870 51
+ 5 19896
= 19897 8
= 19896 1
+ 51 19852
+ 1 19900
spec 18024 19852 18026
+ 19852 51
+ 1 19903
+ 19869 51
+ 5 19905
= 19906 8
= 19905 1
+ 51 19851
+ 19841 19909
+ 421 313
+ 421 1
+ 51 19912
= 19911 19913
+ 18503 8
+ 18503 1
+ 5 19916
= 19915 19917
all 19918
spec 34 19841 2425
spec 19919 51 19920
spec 19914 19851 19921
+ 19851 51
+ 19841 19923
+ 19868 51
+ 421 19925
= 19926 19912
= 19925 1
+ 51 19850
+ 19841 19929
spec 19914 19850 19921
+ 19850 51
+ 19841 19932
+ 19867 51
+ 421 19934
= 19935 19912
= 19934 1
+ 51 19842
+ 19841 19938
spec 19914 19842 19921
+ 19842 51
+ 19841 19941
+ 422 51
+ 421 19943
= 19944 19912
+ 422 1
+ 1 422
= 19946 19947
spec 15 19842 2425
spec 19948 51 19949
refl 19942
law 19951
subst 19945 19941 19938 19950 19952
+ 19867 1
+ 421 19946
= 19954 19955
+ 18503 5
+ 19957 1
= 19958 19915
all 19959
spec 23 19841 2425
spec 19960 19842 19961
spec 19956 51 19962
subst 19937 19942 19939 19953 19963
subst 19937 19939 19929 19940 19964
refl 19933
law 19966
subst 19936 19932 19929 19965 19967
+ 19868 1
+ 421 19954
= 19969 19970
spec 19960 19850 19961
spec 19971 51 19972
subst 19928 19933 19930 19968 19973
subst 19928 19930 19909 19931 19974
refl 19924
law 19976
subst 19927 19923 19909 19975 19977
+ 19869 1
+ 421 19969
= 19979 19980
spec 19960 19851 19961
spec 19981 51 19982
subst 19908 19924 19910 19978 19983
subst 19908 19910 19900 19922 19984
refl 19904
law 19986
subst 19907 19903 19900 19985 19987
+ 19870 1
+ 5 19979
= 19989 19990
spec 22 19852 16588
spec 19991 51 19992
subst 19899 19904 19901 19988 19993
subst 19899 19901 19891 19902 19994
refl 19895
law 19996
subst 19898 19894 19891 19995 19997
+ 19871 1
+ 5 19989
= 19999 20000
spec 22 19853 16588
spec 20001 51 20002
subst 19890 19895 19892 19998 20003
subst 19890 19892 19882 19893 20004
refl 19886
law 20006
subst 19889 19885 19882 20005 20007
+ 19872 1
+ 5 19999
= 20009 20010
spec 22 19854 16588
spec 20011 51 20012
subst 19881 19886 19883 20008 20013
subst 19881 19883 19856 19884 20014
refl 19877
law 20016
subst 19880 19876 19856 20015 20017
+ 19873 1
+ 51 20009
= 20019 20020
spec 2637 19855 2638
spec 20021 51 20022
subst 19875 19877 19857 20018 20023
s 19856
= 1 19874
+ 19856 0
s 20027
+ 19873 0
s 20029
= 20030 193
add0 19856
law 20032
refl 20028
law 20034
subst 20031 20027 19856 20033 20035
addS 19856 0
law 20037
subst 19875 20028 20025 20036 20038
refl 19866
law 20040
subst 20026 19866 20025 20039 20041
= 19863 193
= 19862 1
+ 1 19841
+ 1 20045
+ 51 20046
* 313 20047
+ 5 421
+ 5 20049
+ 51 20050
* 2625 20051
= 20052 1
+ 1 19851
+ 20047 20054
+ 5 19868
+ 20051 20056
= 20057 1
+ 20046 20054
+ 51 20059
+ 20050 20056
+ 51 20061
= 20062 313
= 20061 1
+ 20045 20054
+ 1 20065
+ 20049 20056
+ 5 20067
= 20068 8
= 20067 1
+ 19841 20054
+ 1 20071
+ 421 20056
+ 5 20073
= 20074 8
+ 421 8
+ 5 19912
= 20076 20077
spec 19919 1 19920
spec 20078 19851 20079
refl 20072
law 20081
subst 20075 20071 19853 20080 20082
+ 20049 1
= 20084 20077
spec 22 19841 16588
spec 20085 20054 20086
subst 20070 20072 19854 20083 20087
refl 20066
law 20089
subst 20069 20065 19854 20088 20090
+ 20050 1
+ 5 20084
= 20092 20093
spec 22 20045 16588
spec 20094 20054 20095
subst 20064 20066 19855 20091 20096
refl 20060
law 20098
subst 20063 20059 19855 20097 20099
+ 20051 1
+ 51 20092
= 20101 20102
spec 2637 20046 2638
spec 20103 20054 20104
subst 20058 20060 19856 20100 20105
* 51 20047
* 1 20047
+ 20107 20108
* 51 20051
* 5 20051
+ 20110 20111
= 20112 1
+ 20047 20108
+ 20051 20111
= 20115 20101
= 20111 1
* 1 20046
+ 52 20118
* 5 20050
+ 5890 20120
= 20121 1
+ 1 20118
+ 5 20120
= 20124 8
= 20120 1
* 1 20045
+ 19841 20127
* 5 20049
+ 421 20129
= 20130 19912
* 5 8
+ 421 59
= 20132 20133
spec 73 1 16687
spec 20134 19841 20135
refl 20128
law 20137
subst 20131 20127 19850 20136 20138
spec 20134 20045 20135
subst 20126 20128 19851 20139 20140
refl 20123
law 20142
subst 20125 20118 19851 20141 20143
+ 1 20120
= 20121 20145
refl 20119
law 20147
subst 20146 52 1 4330 20148
subst 20122 20123 20054 20144 20149
spec 16701 20046 16702
subst 20117 20119 20054 20150 20151
refl 20114
law 20153
subst 20116 20108 20054 20152 20154
+ 1 20111
= 20112 20156
= 20110 1
* 51 20046
+ 18659 20159
* 51 20050
+ 18659 20161
= 20162 1
+ 51 20159
+ 51 20161
= 20165 313
= 20161 1
* 51 20045
+ 55 20168
* 51 20049
+ 244 20170
= 20171 1
+ 1 20168
+ 5 20170
= 20174 8
= 20170 1
* 51 19841
+ 55 20177
* 51 421
+ 244 20179
= 20180 1
+ 1 20177
+ 5 20179
= 20183 8
spec 56 19841 2425
refl 20182
law 20186
subst 20184 20177 19841 20185 20187
+ 1 20179
= 20180 20189
refl 20178
law 20191
subst 20190 55 1 4332 20192
subst 20181 20182 20045 20188 20193
spec 9126 1 9127
spec 9125 19841 20195
subst 20176 20178 20045 20194 20196
refl 20173
law 20198
subst 20175 20168 20045 20197 20199
+ 1 20170
= 20171 20201
refl 20169
law 20203
subst 20202 55 1 4332 20204
subst 20172 20173 20046 20200 20205
spec 9125 20045 20195
subst 20167 20169 20046 20206 20207
refl 20164
law 20209
subst 20166 20159 20046 20208 20210
+ 1 20161
= 20162 20212
refl 20160
law 20214
subst 20213 18659 51 18674 20215
subst 20163 20164 20047 20211 20216
spec 18681 20046 18682
subst 20158 20160 20047 20217 20218
refl 20109
law 20220
subst 20157 20107 20047 20219 20221
subst 20113 20114 20055 20155 20222
spec 7340 1 7341
spec 7339 20047 20224
subst 20053 20109 20055 20223 20225
subst 20053 20055 19856 20106 20226
* 313 19858
* 2625 19861
= 20229 7337
= 19861 1
* 313 313
* 2625 2625
= 20233 1
+ 313 20045
spec 2636 20045 19111
* 1 313
+ 18679 20237
* 51 2625
* 5 2625
+ 20239 20240
= 20241 1
+ 313 20237
+ 2625 20240
= 20244 2634
= 20240 1
+ 52 19841
+ 5890 421
+ 1 421
= 20248 20249
refl 20247
law 20251
subst 20250 52 1 4330 20252
spec 16701 1 16702
subst 20246 20247 20045 20253 20254
refl 20243
law 20256
subst 20245 20237 20045 20255 20257
+ 1 20240
= 20241 20259
= 20239 1
+ 18659 244
= 20262 1
+ 51 55
+ 51 244
= 20265 313
refl 20264
law 20267
subst 20266 55 1 4332 20268
+ 1 244
= 20262 20270
refl 18680
law 20272
subst 20271 18659 51 18674 20273
subst 20263 20264 313 20269 20274
spec 18681 1 18682
subst 20261 18680 313 20275 20276
refl 20238
law 20278
subst 20260 18679 313 20277 20279
subst 20242 20243 20235 20258 20280
spec 7339 313 20224
subst 20234 20238 20235 20281 20282
subst 20234 20235 20047 20236 20283
* 313 193
* 2625 6
= 20286 7337
refl 20285
law 20288
subst 20287 193 313 3745 20289
* 1 6
= 19861 20291
refl 19858
law 20293
subst 20292 193 313 3745 20294
subst 20231 20285 20232 20290 20295
subst 20231 20232 20047 20284 20296
refl 20228
law 20298
subst 20230 19858 20047 20297 20299
* 1 19861
= 19862 20301
refl 19859
law 20303
subst 20302 193 313 3745 20304
subst 20044 20228 20048 20300 20305
subst 20044 20048 19856 20227 20306
refl 19860
law 20308
subst 20043 19859 19856 20307 20309
subst 19865 20025 19866 20042 20310
subst 19865 19866 19857 20024 20311
subst 19864 19860 19857 20312 20309
+ 51 20045
* 2632 20314
+ 51 20049
* 2626 20316
= 20317 1
+ 1 20054
+ 51 20319
+ 20314 20320
+ 5 20056
+ 51 20322
+ 20316 20323
= 20324 1
+ 20045 20320
+ 51 20326
+ 20049 20323
+ 51 20328
= 20329 313
= 20328 1
+ 19841 20320
+ 1 20332
+ 421 20323
+ 5 20334
= 20335 8
= 20334 1
+ 19841 20319
+ 51 20338
+ 421 20322
+ 51 20340
= 20341 313
= 20340 1
spec 20078 20054 20079
subst 20343 20072 19854 20083 20344
refl 20339
law 20346
subst 20342 20338 19854 20345 20347
spec 19914 20319 19921
subst 20337 20339 19882 20348 20349
refl 20333
law 20351
subst 20336 20332 19882 20350 20352
spec 20085 20320 20086
subst 20331 20333 19883 20353 20354
subst 20331 19883 19856 19884 20355
refl 20327
law 20357
subst 20330 20326 19856 20356 20358
+ 20316 1
+ 51 20084
= 20360 20361
spec 2637 20045 2638
spec 20362 20320 20363
subst 20325 20327 19857 20359 20364
* 51 20314
* 313 20314
+ 20366 20367
* 51 20316
* 2625 20316
+ 20369 20370
= 20371 1
+ 20314 20367
+ 20316 20370
= 20374 20360
= 20370 1
+ 1 19850
+ 20314 20377
+ 5 19867
+ 20316 20379
= 20380 1
+ 20045 20377
+ 51 20382
+ 20049 20379
+ 51 20384
= 20385 313
= 20384 1
+ 19841 20377
+ 1 20388
+ 421 20379
+ 5 20390
= 20391 8
spec 20078 19850 20079
refl 20389
law 20394
subst 20392 20388 20054 20393 20395
spec 20085 20377 20086
subst 20387 20389 20319 20396 20397
refl 20383
law 20399
subst 20386 20382 20319 20398 20400
spec 20362 20377 20363
subst 20381 20383 20320 20401 20402
* 1 20314
+ 20366 20404
* 5 20316
+ 20369 20406
= 20407 1
+ 20314 20404
+ 20316 20406
= 20410 20360
= 20406 1
+ 52 20127
+ 5890 20129
= 20414 1
+ 1 20127
+ 5 20129
= 20417 8
refl 20416
law 20419
subst 20418 20127 19850 20136 20420
+ 1 20129
= 20414 20422
refl 20413
law 20424
subst 20423 52 1 4330 20425
subst 20415 20416 20377 20421 20426
spec 16701 20045 16702
subst 20412 20413 20377 20427 20428
refl 20409
law 20430
subst 20411 20404 20377 20429 20431
+ 1 20406
= 20407 20433
= 20369 1
+ 18659 20168
+ 18659 20170
= 20437 1
+ 51 20168
+ 51 20170
= 20440 313
refl 20439
law 20442
subst 20441 20168 20045 20197 20443
= 20437 20201
refl 20436
law 20446
subst 20445 18659 51 18674 20447
subst 20438 20439 20314 20444 20448
spec 18681 20045 18682
subst 20435 20436 20314 20449 20450
refl 20405
law 20452
subst 20434 20366 20314 20451 20453
subst 20408 20409 20378 20432 20454
spec 7339 20314 20224
subst 20376 20405 20378 20455 20456
subst 20376 20378 20320 20403 20457
refl 20373
law 20459
subst 20375 20367 20320 20458 20460
+ 1 20370
= 20371 20462
refl 20368
law 20464
subst 20463 20366 20314 20451 20465
subst 20372 20373 20321 20461 20466
* 2626 1
+ 55 7337
= 20468 20469
spec 7340 313 7341
spec 20470 20314 20471
subst 20318 20368 20321 20467 20472
subst 20318 20321 19857 20365 20473
* 193 1
s 20475
* 2632 20476
* 2626 19847
= 20478 20468
= 19847 1
+ 20045 51
+ 20049 51
= 20482 1
+ 51 19841
+ 1 20484
spec 18024 19841 18026
+ 19841 51
+ 1 20487
+ 421 51
+ 5 20489
= 20490 8
= 19912 20249
spec 15 19841 2425
spec 20492 51 20493
refl 20488
law 20495
subst 20491 20487 20484 20494 20496
spec 20085 51 20086
subst 20483 20488 20485 20497 20498
subst 20483 20485 20314 20486 20499
s 20045
= 1 20482
+ 20045 0
s 20503
+ 20049 0
s 20505
= 20506 193
add0 20045
law 20508
refl 20504
law 20510
subst 20507 20503 20045 20509 20511
addS 20045 0
law 20513
subst 20483 20504 20501 20512 20514
refl 20481
law 20516
subst 20502 20481 20501 20515 20517
= 19847 193
= 19846 1
* 313 1
* 2625 5
= 20522 1
+ 55 19841
+ 244 421
= 20525 20249
refl 20524
law 20527
subst 20526 55 1 4332 20528
spec 7339 1 20224
subst 20523 20524 20045 20529 20530
= 19846 64
refl 20475
law 20533
subst 20532 193 313 3745 20534
subst 20520 20521 20045 20531 20535
refl 20476
law 20537
subst 20519 20475 20045 20536 20538
subst 20480 20501 20481 20518 20539
subst 20480 20481 20314 20500 20540
refl 20477
law 20542
subst 20479 20476 20314 20541 20543
* 1 19847
= 19848 20545
s 193
= 3493 1
+ 313 51
+ 2625 51
= 20550 1
+ 51 3729
= 2433 313
refl 20552
law 20554
subst 20553 3729 313 3731 20555
spec 2636 51 19111
subst 20551 20552 2632 20556 20557
s 313
= 1 20550
+ 313 0
s 20561
+ 2625 0
s 20563
= 20564 193
add0 313
law 20566
refl 20562
law 20568
subst 20565 20561 313 20567 20569
addS 313 0
law 20571
subst 20551 20562 20559 20570 20572
refl 20549
law 20574
subst 20560 20549 20559 20573 20575
= 3493 193
refl 20547
law 20578
subst 20577 193 313 3745 20579
subst 20548 20559 20549 20576 20580
subst 20548 20549 2632 20558 20581
* 20547 20476
refl 20583
law 20584
subst 20546 20547 2632 20582 20585
subst 19849 20477 20315 20544 20586
subst 19849 20315 19857 20474 20587
subst 19849 19857 19860 20313 20588
subst 19844 193 5 19845 20589
mp 19837 19838 20590
intro 20591
mp 19834 2425 20592
intro 20593
gen 20594
mp 196 19828 20595
intro 20596
dne 20597
intro 20598
gen 20599
mp 429 19826 20600
intro 20601
spec 198 1 2425
spec 11028 1 11029
mp 326 20604 2425
subst 3021 1 0 2425 3030
mp 11026 20605 20606
intro 20607
mp 192 20603 20608
intro 20609
gen 20610
mp 420 20602 20611
intro 20612
imp 407 89
all 20614
= 15303 17
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 691 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
* 193 5
spec 397 20626 2425
spec 20625 17 20627
imp 699 89
all 20629
imp 20630 89
spec 20629 1 2425
imp 15310 699
* 459 1
+ 20634 5
= 20635 590
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
imp 13132 20640
imp 20641 89
imp 20642 13141
all 20643
= 400 597
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 268 20649
imp 20650 89
= 597 270
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
imp 268 20656
imp 20657 89
imp 20651 20658
all 20659
all 20660
spec 411 112 2425
spec 20661 17 20662
spec 20644 5 20663
spec 20633 1 20664
mp 407 20665 2425
mp 277 20632 20666
intro 20667
mp 20631 2425 20668
intro 20669
gen 20670
mp 20615 20628 20671
intro 20672
dne 20673
gen 20674
gen 20675
gen 20676
mp 418 20613 20677
intro 20678
mp 406 2425 15449
intro 20680
dne 20681
mp 268 2425 20682
mp 404 2425 2425
intro 20684
intro 20685
mp 406 2425 20686
intro 20687
dne 20688
spec 542 1 2425
= 1 15462
subst 20691 400 127 2425 15470
subst 11894 400 270 15471 20692
mp 271 20690 20693
intro 20694
mp 544 2425 20695
intro 20696
gen 20697
mp 403 20689 20698
intro 20699
dne 20700
mp 274 20683 20701
intro 20702
intro 20703
gen 20704
gen 20705
gen 20706
gen 20707
mp 412 20679 20708
intro 20709
= 386 168
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 384 20715
imp 20716 89
imp 20717 89
all 20718
imp 20719 89
imp 396 20720
all 20721
= 7 168
imp 20723 89
all 20724
imp 20725 89
+ 979 5
= 20727 0
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 20726 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
ind 396
+ 58 0
= 20739 0
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
imp 317 20744
imp 20745 89
spec 20735 0 2425
mp 317 2425 19063
* 193 0
+ 20749 0
= 20750 0
spec 20741 0 2425
* 6 0
+ 20753 0
= 20754 1
mul0 193
law 20756
add0 20749
law 20758
subst 20755 20749 0 20757 20759
mp 20751 20752 20760
intro 20761
mp 20743 20748 20762
intro 20763
mp 20746 20747 20764
intro 20765
mp 20737 20738 20766
+ 646 5
= 20768 380
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 5487 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
mp 390 2425 2425
intro 20779
intro 20780
mp 392 2425 20781
intro 20782
dne 20783
+ 6023 5
= 20785 636
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 18266 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
= 6 380
imp 20796 89
= 3660 636
imp 20798 89
all 20799
imp 20800 89
+ 646 168
= 20802 380
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20801 20807
imp 20808 89
spec 20793 6 2425
imp 19093 89
= 3895 5
imp 20812 89
all 20813
imp 20814 89
imp 20811 20815
imp 10326 20816
spec 210 6 2425
spec 20817 380 20818
mp 14652 20819 2425
mp 20797 20820 2425
mp 20801 2425 20821
+ 385 6
= 20823 168
spec 20804 1 2425
+ 643 168
= 20826 1
s 386
s 15492
= 20829 193
refl 20828
law 20831
subst 20830 386 17 2425 20832
addS 385 5
law 20834
subst 20827 20828 168 20833 20835
mp 20824 20825 20836
intro 20837
mp 20806 20822 20838
intro 20839
mp 20809 20810 20840
intro 20841
mp 20795 2425 20842
intro 20843
+ 646 0
= 20845 380
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
imp 12380 20850
imp 20851 89
spec 20793 0 2425
spec 317 112 2425
mp 12380 2425 20854
* 380 193
+ 20856 0
= 20857 168
spec 20847 193 2425
+ 15903 0
= 20860 1
+ 385 380
= 15748 1
+ 64 1
+ 64 168
= 20864 20865
= 1 636
= 1 168
refl 6
law 20869
subst 20868 6 380 2425 20870
refl 380
law 20872
subst 20867 380 6 20871 20873
+ 58 6
refl 20875
law 20876
subst 20866 6 380 20874 20877
subst 20863 20823 168 20836 20878
mulS 380 1
law 20880
add0 20856
law 20882
subst 20861 20856 20862 20881 20883
subst 20861 20862 168 20879 20884
mp 20858 20859 20885
intro 20886
mp 20849 20855 20887
intro 20888
mp 20852 20853 20889
intro 20890
mp 20795 2425 20891
intro 20892
mp 20797 20844 20893
intro 20894
dne 20895
mp 20795 2425 20896
intro 20897
gen 20898
mp 389 20784 20899
intro 20900
dne 20901
intro 20902
mp 392 2425 15639
intro 20904
dne 20905
mp 384 20903 20906
mp 20778 2425 20907
intro 20908
gen 20909
mp 395 2425 20910
intro 20911
dne 20912
intro 20913
gen 20914
mp 20722 20767 20915
gen 20916
mp 398 20710 20917
intro 20918
= 8 380
imp 20920 89
all 20921
imp 20922 89
imp 20923 365
imp 326 20924
all 20925
imp 20926 369
imp 20927 89
imp 20928 89
imp 326 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 377 20934
all 20935
imp 3631 365
imp 326 20937
all 20938
imp 20939 200
imp 20940 89
imp 20941 89
imp 326 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
ind 377
= 59 168
imp 20949 89
all 20950
imp 20951 89
imp 3631 20952
imp 326 20953
all 20954
imp 102 89
imp 20955 20956
imp 20957 89
imp 20958 89
imp 317 20959
imp 20960 89
spec 20945 193 2425
spec 181 0 2425
imp 108 326
imp 322 20964
all 20965
spec 125 51 2425
spec 20966 1 20967
spec 20965 0 20968
mp 326 20969 2425
mp 3631 20970 2425
mp 3577 20963 20971
intro 20972
dne 20973
intro 20974
intro 20975
gen 20976
mp 20955 2425 20977
mp 102 20978 15285
intro 20979
mp 20958 20748 20980
intro 20981
mp 20961 20962 20982
intro 20983
mp 20947 20948 20984
= 8 636
imp 20986 89
all 20987
imp 20988 89
imp 20989 365
imp 326 20990
all 20991
imp 710 89
imp 20992 20993
imp 20994 89
imp 20995 89
imp 326 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
* 5 168
= 313 21002
imp 21003 89
all 21004
imp 21005 89
* 17 380
= 59 21007
imp 21008 89
all 21009
imp 21010 89
imp 20923 21011
imp 326 21012
all 21013
= 113 21002
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21014 21019
imp 21020 89
imp 21021 89
imp 21006 21022
imp 21023 89
spec 20999 20291 2425
spec 333 1 2425
spec 332 6 21026
mp 326 21027 2425
spec 317 5 2425
mp 3669 21028 21029
mp 21006 2425 21030
imp 20868 89
= 70 112
imp 21033 89
all 21034
imp 21035 89
= 70 148
imp 21037 89
all 21038
imp 21039 89
imp 21036 21040
spec 346 1 2425
spec 345 5 21042
spec 21041 168 21043
imp 445 494
imp 326 21045
spec 21046 1 2425
mp 326 21047 2425
spec 348 17 18385
spec 209 168 18383
mp 20923 21050 2425
mp 21032 21051 2425
mp 384 21049 21052
mp 361 21048 21053
mp 365 21044 21054
mp 21011 2425 21055
intro 21056
= 64 21002
spec 21009 5 2425
= 9243 21007
subst 3021 1 168 2425 3030
* 1 380
= 385 21062
spec 66 168 2425
spec 21063 5 21064
subst 21060 168 1 21061 21065
mp 21058 21059 21066
intro 21067
mp 21011 2425 21068
intro 21069
mp 21032 21057 21070
intro 21071
dne 21072
intro 21073
intro 21074
gen 21075
mp 21014 2425 21076
= 8 21002
imp 21078 89
all 21079
imp 21080 89
spec 14447 1 14448
spec 16127 20291 21082
mp 121 21083 2425
spec 356 1 2425
spec 355 6 21085
mp 3669 21086 21029
mp 21081 21084 21087
mp 21018 21077 21088
intro 21089
mp 21021 21031 21090
intro 21091
mp 21024 21025 21092
intro 21093
intro 21094
mp 121 2425 2425
intro 21096
intro 21097
mp 370 2425 21098
intro 21099
dne 21100
mp 121 21095 21101
intro 21102
mp 368 2425 2425
intro 21104
intro 21105
mp 370 2425 21106
intro 21107
dne 21108
mp 368 21103 21109
intro 21110
mp 371 2425 2425
intro 21112
intro 21113
mp 373 2425 21114
intro 21115
dne 21116
mp 371 21111 21117
intro 21118
mp 373 2425 14617
intro 21120
dne 21121
mp 326 21119 21122
intro 21123
mp 374 21124 2425
mp 21001 2425 21125
intro 21126
gen 21127
mp 376 2425 21128
intro 21129
dne 21130
intro 21131
gen 21132
mp 20936 20985 21133
gen 21134
mp 379 20919 21135
intro 21136
+ 16641 1
= 21138 69
imp 21139 89
all 21140
imp 21141 89
= 25 16641
imp 21143 89
all 21144
imp 21145 89
= 113 17409
imp 21147 89
all 21148
imp 21149 89
+ 17409 1
= 21151 5
imp 21152 89
all 21153
imp 21154 89
imp 21155 121
imp 21150 21156
spec 16128 5890 16129
spec 21157 59 21158
= 5 5890
imp 3020 121
spec 110 5 2425
spec 21161 5890 21162
= 1 16641
refl 5890
law 21165
subst 21164 5890 5 16659 21166
mp 21160 21163 21167
mp 21146 21159 21168
= 21151 148
imp 21170 89
all 21171
imp 21172 89
imp 326 21173
imp 5212 21174
= 147 17420
imp 21176 89
all 21177
imp 21178 89
imp 108 21179
imp 5268 21180
all 21181
= 2510 112
imp 21183 89
all 21184
imp 21185 89
+ 7282 1
= 21187 148
imp 21188 89
all 21189
imp 21190 89
imp 108 21191
imp 21186 21192
all 21193
all 21194
spec 157 5 2425
spec 21195 5 21196
spec 21182 51 21197
spec 21175 1 21198
mp 5665 21199 14646
mp 326 21200 2425
mp 21142 21169 21201
intro 21202
gen 21203
gen 21204
mp 357 21137 21205
intro 21206
+ 2142 1
= 21208 2214
imp 21209 89
all 21210
imp 21211 89
= 7413 18
imp 21213 89
all 21214
imp 21215 89
imp 21216 2811
all 21217
spec 166 5 2425
spec 21218 1 21219
spec 164 51 21220
= 169 2214
imp 21222 89
all 21223
imp 21224 89
= 21208 168
imp 21226 89
all 21227
imp 21228 89
+ 2351 1
= 21230 380
imp 21231 89
all 21232
imp 21233 89
= 21230 5
imp 21235 89
all 21236
imp 21237 89
imp 10326 21238
imp 21234 21239
+ 3173 1
= 21241 17
imp 21242 89
all 21243
imp 21244 89
= 21241 5
imp 21246 89
all 21247
imp 21248 89
imp 108 21249
imp 21245 21250
all 21251
spec 125 2214 2425
spec 21252 6 21253
spec 21240 3729 21254
= 2214 6
imp 19094 21238
spec 110 2214 2425
spec 21257 6 21258
subst 20868 6 2625 19104 20870
subst 19094 2625 6 21260 2666
mp 21256 21259 21261
mp 21229 21255 21262
= 7 2214
imp 21264 89
all 21265
imp 21266 89
= 740 168
imp 21268 89
all 21269
imp 21270 89
imp 186 10326
imp 21271 21272
spec 10331 193 10332
spec 21273 3729 21274
mp 173 21275 2425
= 193 3729
imp 3728 186
spec 110 193 2425
spec 21278 3729 21279
subst 2215 3729 313 3731 3743
subst 3728 313 3729 21281 3745
mp 21277 21280 21282
mp 21267 21276 21283
mp 21225 21263 21284
mp 21212 21221 21285
intro 21286
gen 21287
gen 21288
mp 350 21207 21289
intro 21290
= 8948 430
imp 21292 89
all 21293
imp 21294 89
* 112 64
= 21296 69
spec 21293 64 2425
* 127 9145
= 21299 1
* 335 5
* 17420 17
= 21302 9243
refl 21301
law 21304
subst 21303 335 17 2425 21305
= 1 21302
spec 8933 1 8934
spec 17455 5 21308
subst 21307 21301 21296 21309 21305
subst 21300 21301 69 21306 21310
mp 21297 21298 21311
intro 21312
mp 21295 2425 21313
intro 21314
gen 21315
mp 338 2425 21316
intro 21317
dne 21318
intro 21319
gen 21320
gen 21321
gen 21322
mp 347 21291 21323
intro 21324
+ 18659 1
= 21326 69
imp 21327 89
all 21328
imp 21329 89
= 313 18659
imp 21331 89
all 21332
imp 21333 89
= 21326 5
imp 21335 89
all 21336
imp 21337 89
imp 21338 326
imp 21334 21339
spec 20966 18659 20967
spec 21340 59 21341
= 51 18659
= 51 1
imp 21344 326
spec 110 51 2425
spec 21345 18659 21346
= 1 18659
refl 18659
law 21349
subst 21348 18659 51 18674 21350
mp 21343 21347 21351
mp 21334 21342 21352
= 21326 148
imp 21354 89
all 21355
imp 21356 89
imp 326 21357
imp 571 21358
= 16185 17420
imp 21360 89
all 21361
imp 21362 89
imp 108 21363
imp 441 21364
all 21365
spec 16200 5 16201
spec 21366 51 21367
spec 21359 1 21368
mp 322 21369 2425
mp 326 21370 2425
mp 21330 21353 21371
intro 21372
intro 21373
gen 21374
gen 21375
mp 334 21325 21376
intro 21377
imp 97 317
spec 175 0 2425
spec 21379 1 21380
mp 97 21381 18165
gen 21382
mp 318 21378 21383
intro 21384
= 51 251
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 249 21390
imp 21391 89
= 51 270
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 268 21397
imp 21398 89
= 51 289
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
imp 287 21404
imp 21405 89
imp 21399 21406
imp 262 21407
all 21408
all 21409
imp 21392 89
imp 21410 21411
imp 21412 89
imp 21413 89
imp 21392 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
spec 310 51 2425
s 18659
= 243 21421
imp 21422 89
all 21423
imp 21424 89
* 1 21421
+ 21426 51
= 51 21427
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
imp 21425 21432
imp 21433 89
* 168 51
s 21435
= 7 21436
imp 21437 89
all 21438
imp 21439 89
* 1 21436
+ 21441 5
= 51 21442
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
imp 21440 21447
imp 21448 89
* 281 51
s 21450
= 280 21451
imp 21452 89
all 21453
imp 21454 89
* 1 21451
+ 21456 278
= 51 21457
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 21455 21462
imp 21463 89
imp 21449 21464
imp 262 21465
all 21466
all 21467
imp 21434 89
imp 21468 21469
imp 21470 89
imp 21471 89
imp 21434 21472
imp 21473 89
spec 21417 51 2425
+ 242 0
= 21476 21421
spec 21423 0 2425
= 21476 1
= 1 21421
= 21421 1
= 21421 193
refl 21421
law 21483
subst 21482 18659 51 18674 21484
subst 21481 242 2629 2657 21485
subst 21480 21421 2629 21486 21484
+ 2629 0
add0 2629
law 21489
= 21476 2768
refl 21476
law 21492
subst 21491 242 2629 2657 21493
subst 21479 21488 2629 21490 21494
subst 21479 2629 21421 21487 21495
mp 21477 21478 21496
intro 21497
mp 21425 2425 21498
* 0 21421
+ 21500 51
= 51 21501
spec 21429 0 2425
= 1 21501
= 21501 1
+ 0 51
spec 3 51 2425
= 21501 3729
= 21500 1
* 0 2629
spec 49 2629 2425
= 21500 48
refl 21500
law 21513
subst 21512 21421 2629 21486 21514
subst 21509 21510 0 21511 21515
refl 21501
law 21517
subst 21508 21500 0 21516 21518
subst 21505 21506 51 21507 21519
subst 21504 21501 51 21520 21518
mp 21502 21503 21521
intro 21522
mp 21431 21499 21523
intro 21524
mp 21434 2425 21525
mp 21468 2425 14695
mp 21434 21527 21525
intro 21528
mp 21471 21526 21529
intro 21530
mp 21474 21475 21531
intro 21532
mp 21419 21420 21533
intro 21534
mp 312 21385 21535
intro 21536
mp 186 2425 15983
intro 21538
dne 21539
intro 21540
gen 21541
gen 21542
mp 241 21537 21543
intro 21544
imp 3021 89
spec 209 5 18383
mp 204 21547 2747
spec 21161 1 21162
subst 3021 1 5 2425 3030
mp 104 21549 21550
mp 108 2425 21551
intro 21552
mp 21546 21548 21553
intro 21554
gen 21555
gen 21556
mp 237 21545 21557
intro 21558
imp 117 89
= 221 220
* 112 193
= 220 21562
imp 21563 4350
imp 1311 21564
= 21562 221
imp 21566 2988
imp 2811 21567
all 21568
spec 226 5 2425
spec 21569 17 21570
spec 21565 1 21571
imp 20993 445
spec 206 17 2425
spec 21573 5 21574
mp 21560 21575 2425
mp 457 21572 21576
* 112 6
= 1 21578
refl 220
law 21580
subst 21579 220 221 2425 21581
mp 21561 21577 21582
subst 5203 5 17 21583 5443
mp 37 2425 21584
intro 21585
= 21562 220
imp 21587 4348
imp 132 21588
* 127 193
= 21590 221
= 127 5
imp 21591 21592
imp 2688 21593
all 21594
spec 226 17 2425
spec 21595 5 21596
spec 21589 1 21597
mp 117 21598 2425
mp 222 21599 2425
mp 37 2425 21600
intro 21601
mp 21560 21586 21602
intro 21603
dne 21604
intro 21605
gen 21606
gen 21607
gen 21608
mp 230 21559 21609
intro 21610
= 20291 0
= 127 128
= 1 5759
refl 5702
law 21615
subst 21614 5702 112 17559 21616
subst 21613 0 1 20606 21617
subst 11079 113 17 2425 21618
intro 21619
= 20864 0
= 9232 0
imp 21622 191
spec 218 64 2425
spec 21623 1 21624
+ 9145 5
= 21626 1
= 1 21002
mulS 1 5
law 21629
refl 20291
law 21631
subst 21628 20291 20864 21630 21632
subst 21627 20291 0 2425 21633
mp 21621 21625 21634
mp 191 21620 21635
intro 21636
+ 21578 20291
+ 21578 0
= 21638 21639
+ 1 21002
= 21641 2768
= 21002 0
imp 21642 21643
+ 1 21007
= 21645 13
= 21007 5
imp 21646 21647
all 21648
spec 46 20291 2425
spec 21649 0 21650
spec 21644 21578 21651
* 127 168
+ 21653 21002
= 21654 1
* 113 6
* 7412 168
= 21657 1
* 17 6
* 112 168
= 21660 1
+ 21653 0
= 1 21662
add0 21578
law 21664
refl 21639
law 21666
subst 21663 21639 21578 21665 21667
= 1 21653
refl 21578
law 21670
subst 21669 21578 21659 2425 21671
subst 21661 21578 21639 21668 21672
* 1 168
= 21657 21674
refl 21656
law 21676
subst 21675 113 17 2425 21677
subst 21658 21659 21639 21673 21678
+ 8433 112
+ 64 21680
+ 1 21681
= 1 21657
* 2986 2625
+ 5 127
* 21685 19078
= 21686 1
+ 1 64
+ 21688 21680
+ 19325 1
+ 5 9232
= 21690 21691
spec 22 64 16588
spec 21692 21680 21693
* 1 2625
* 112 2625
+ 21695 21696
* 5 19078
* 127 19078
+ 21698 21699
= 21700 1
+ 21688 21696
+ 19325 21699
= 21703 21690
= 21699 1
+ 112 8433
spec 17012 8433 17013
+ 17409 148
* 127 51
+ 21709 146
= 21710 1
+ 112 148
+ 127 146
= 21713 128
refl 21712
law 21715
subst 21714 148 8433 17929 21716
= 21710 19635
spec 53 112 2425
refl 21708
law 21720
subst 21718 17409 112 21719 21721
subst 21711 21712 21706 21717 21722
* 127 313
+ 21709 8948
= 21724 21725
spec 19403 51 19404
spec 21726 5 21727
subst 21705 21708 21706 21723 21728
subst 21705 21706 21680 21707 21729
refl 21702
law 21731
subst 21704 21696 21680 21730 21732
+ 1 21699
= 21700 21734
= 21698 1
+ 52 64
+ 5890 9145
+ 1 9145
= 21738 21739
refl 21737
law 21741
subst 21740 52 1 4330 21742
spec 16701 5 16702
subst 21736 21737 21688 21743 21744
refl 21697
law 21746
subst 21735 21695 21688 21745 21747
subst 21701 21702 21689 21733 21748
* 21685 1
+ 59 8948
= 21750 21751
spec 79 112 16712
spec 21752 2625 21753
subst 21687 21697 21689 21749 21754
subst 21687 21689 21682 21694 21755
* 2986 6
* 21685 168
= 21758 21750
refl 21757
law 21760
subst 21759 6 2625 19104 21761
spec 17012 1 17013
subst 21675 113 2986 21763 21677
subst 21658 21757 21684 21762 21764
subst 21658 21684 21682 21756 21765
subst 21683 21656 21682 21766 21677
+ 21680 21688
+ 8480 127
+ 21769 19325
= 21770 1
+ 64 112
+ 1 21772
+ 8433 21773
+ 9145 127
+ 5 21775
+ 8480 21776
= 21777 1
+ 8433 21772
+ 1 21779
+ 8480 21775
+ 5 21781
= 21782 8
+ 8480 9232
+ 9145 18537
= 21784 21785
spec 19527 64 19528
spec 21786 112 21787
refl 21780
law 21789
subst 21783 21779 21681 21788 21790
spec 19527 1 19528
spec 18539 21772 21792
subst 21778 21780 21682 21791 21793
+ 112 21688
+ 8433 21795
+ 127 19325
+ 8480 21797
= 21798 18537
= 21797 1
+ 112 64
+ 1 21801
+ 127 9145
+ 5 21803
= 21804 8
spec 17012 64 17013
refl 21802
law 21807
subst 21805 21801 21772 21806 21808
spec 17033 64 17034
subst 21800 21802 21773 21809 21810
refl 21796
law 21812
subst 21799 21795 21773 21811 21813
+ 21769 1
+ 8480 128
= 21815 21816
+ 8435 5
+ 21818 1
= 21819 19523
all 21820
spec 23 8433 2425
spec 21821 112 21822
spec 21817 21688 21823
subst 21771 21796 21774 21814 21824
subst 21771 21774 21682 21794 21825
+ 21680 20291
+ 21769 21002
= 21828 21815
= 21002 1
= 21002 59
subst 21831 6 2625 19104 21632
subst 21830 21695 21688 21745 21832
refl 21827
law 21834
subst 21829 20291 21688 21833 21835
= 21654 21641
= 21653 1
= 21653 8948
subst 21839 6 2625 19104 21671
subst 21838 21696 21680 21730 21840
refl 21638
law 21842
subst 21837 21578 21680 21841 21843
subst 21655 21827 21768 21836 21844
subst 21655 21768 21682 21826 21845
subst 21655 21682 21656 21767 21846
subst 21655 21656 21639 21679 21847
mp 21640 21652 21848
mp 21612 21637 21849
mp 4348 2425 21850
intro 21851
gen 21852
mp 116 2425 21853
intro 21854
dne 21855
intro 21856
intro 21857
gen 21858
gen 21859
gen 21860
mp 227 21611 21861
intro 21862
+ 5 193
= 21864 0
imp 21865 3499
imp 217 21866
all 21867
= 2768 0
imp 21869 1484
ind 217
mp 21870 21871 2789
= 9 0
nz 8
law 21874
s 18
= 21876 1
+ 17 6
= 1 21878
addS 5 1
law 21880
refl 21864
law 21882
subst 21879 21864 9 21881 21883
subst 21877 21864 0 2425 21884
mp 21873 21875 21885
intro 21886
dne 21887
intro 21888
intro 21889
gen 21890
mp 21868 21872 21891
gen 21892
mp 219 21863 21893
intro 21894
spec 13620 1 13621
mp 108 21896 2425
mp 187 21897 2425
mp 186 10334 21898
mp 204 21899 2425
mp 5660 10322 21900
intro 21901
dne 21902
intro 21903
intro 21904
gen 21905
gen 21906
mp 215 21895 21907
intro 21908
mp 192 20603 2425
spec 1303 1 2425
= 4458 1
= 1 133
refl 135
law 21914
subst 21913 135 17 2425 21915
subst 4372 17 135 21916 4374
= 4458 128
+ 51 2986
+ 112 193
+ 127 6
= 1 21921
= 21921 1
+ 112 313
+ 127 2625
= 21925 1
+ 51 113
+ 51 7412
= 21928 313
refl 21927
law 21930
subst 21929 113 2986 21763 21931
+ 127 313
+ 51 128
= 21933 21934
spec 17024 51 17025
spec 21935 1 21936
subst 21926 21927 21919 21932 21937
= 21921 128
refl 21920
law 21940
subst 21939 193 313 3745 21941
subst 21923 21924 21919 21938 21942
subst 21922 21920 21919 21943 21941
+ 2081 1
+ 3800 5
= 21946 1
+ 3800 1
= 21948 21934
spec 2637 112 2638
spec 21949 1 21950
subst 21947 21927 21919 21932 21951
= 4458 13
refl 740
law 21954
subst 21953 380 2081 17569 21955
subst 21912 21945 21919 21952 21956
subst 21912 21919 21920 21944 21957
subst 21918 193 5 19845 21958
subst 21912 135 17 21917 21959
mp 1264 21911 21960
intro 21961
mp 1305 2425 21962
intro 21963
gen 21964
mp 196 21910 21965
intro 21966
dne 21967
mp 1267 2425 21968
intro 21969
= 112 113
= 1 5702
refl 5694
law 21973
subst 21972 5694 17 19473 21974
subst 21971 0 1 20606 21975
subst 4352 25 5 2425 21976
mp 37 2425 21977
intro 21978
dne 21979
mp 1267 2425 21980
intro 21981
mp 192 21970 21982
intro 21983
dne 21984
mp 1267 2425 21985
intro 21986
gen 21987
mp 107 2425 21988
intro 21989
dne 21990
intro 21991
intro 21992
gen 21993
gen 21994
mp 211 21909 21995
intro 21996
= 8 168
imp 21998 89
all 21999
imp 22000 89
imp 238 22001
all 22002
imp 206 22003
all 22004
imp 97 89
imp 22006 3631
all 22007
ind 206
mp 97 2425 18165
intro 22010
dne 22011
intro 22012
gen 22013
mp 22008 22009 22014
= 25 380
imp 22016 89
all 22017
imp 22018 89
spec 175 1 2425
spec 174 17 22020
spec 21573 1 2425
= 637 6
imp 22023 89
all 22024
imp 22025 89
imp 710 22026
spec 175 17 2425
spec 22027 1 22028
mp 121 22029 2425
subst 4357 193 5 19845 22030
mp 1267 2425 22031
intro 22032
mp 369 22022 22033
mp 361 22021 22034
subst 20989 193 5 19845 22035
mp 22019 2425 22036
intro 22037
gen 22038
mp 196 21910 22039
intro 22040
dne 22041
mp 22001 2425 22042
intro 22043
spec 97 6 2425
subst 20923 0 1 20606 22045
mp 22001 2425 22046
intro 22047
mp 192 22044 22048
intro 22049
dne 22050
intro 22051
gen 22052
intro 22053
gen 22054
mp 22005 22015 22055
mp 207 21997 22056
intro 22057
imp 3499 89
= 6 193
imp 22060 89
all 22061
imp 22062 89
imp 22059 22063
imp 198 22064
all 22065
imp 1484 89
= 0 193
imp 22068 89
all 22069
imp 22070 89
imp 22067 22071
ind 198
mp 1484 2425 2788
intro 22074
dne 22075
intro 22076
mp 22072 22073 22077
= 193 193
spec 22061 1 2425
mp 22079 22080 3747
intro 22081
intro 22082
intro 22083
gen 22084
mp 22066 22078 22085
mp 199 22058 22086
intro 22087
spec 110 1 2425
spec 109 5 22089
subst 5203 5 1 2425 5443
mp 3021 22090 22091
mp 204 10335 22092
mp 5660 10322 22093
intro 22094
intro 22095
gen 22096
gen 22097
mp 190 22088 22098
intro 22099
nz 1
law 22101
= 21864 2776
+ 1 6
= 22104 2768
= 6 0
imp 22105 22106
+ 1 168
= 22108 13
= 168 5
imp 22109 22110
all 22111
spec 46 193 2425
spec 22112 0 22113
spec 22107 5 22114
= 21878 1
= 1 5694
refl 2776
law 22118
subst 22117 2776 5 5885 22119
subst 19077 5 2776 22120 2425
+ 17 2625
= 22122 1
+ 17 313
= 22124 19087
spec 16867 51 16868
spec 22125 1 22126
subst 22123 2635 19074 19085 22127
= 21878 25
subst 22129 193 313 3745 21883
subst 22116 18023 19074 22128 22130
subst 22116 19074 7 19109 22131
subst 22116 7 2776 22121 22132
mp 22103 22115 22133
mp 3499 22102 22134
mp 89 2425 22135
intro 22136
gen 22137
mp 179 2425 22138
intro 22139
dne 22140
intro 22141
gen 22142
mp 182 22100 22143
intro 22144
spec 21269 1 2425
+ 380 5
= 22147 193
subst 2995 25 5 2425 3007
subst 5203 5 25 22149 5443
= 22147 1
+ 51 42
s 25
s 135
= 1 22154
= 22154 1
+ 42 51
+ 5 112
+ 22158 51
= 22159 1
+ 1 19078
spec 18024 17 18026
+ 1 2142
+ 5 2351
= 22164 8
refl 22163
law 22166
subst 22165 2142 19078 19468 22167
+ 22158 1
= 22169 16865
spec 22 17 16588
spec 22170 51 22171
subst 22160 22163 22161 22168 22172
subst 22160 22161 22152 22162 22173
s 42
= 1 22159
+ 42 0
s 22177
+ 22158 0
s 22179
= 22180 193
add0 42
law 22182
refl 22178
law 22184
subst 22181 22177 42 22183 22185
addS 42 0
law 22187
subst 22160 22178 22175 22186 22188
refl 22157
law 22190
subst 22176 22157 22175 22189 22191
= 22154 193
spec 14454 1 14455
refl 22153
law 22195
subst 22193 25 42 22194 22196
subst 22156 22175 22157 22192 22197
subst 22156 22157 22152 22174 22198
subst 22155 22153 22152 22199 22196
+ 2081 5
= 22201 1
+ 51 135
= 22203 313
refl 19087
law 22205
subst 22204 25 42 22194 22206
= 21945 21927
spec 2637 17 2638
spec 22208 1 22209
subst 22202 19087 22152 22207 22210
= 22147 13
refl 169
law 22213
subst 22212 168 19078 19483 22214
subst 22151 19086 22152 22211 22215
subst 22151 22152 22153 22200 22216
subst 22148 25 5 22150 22217
mp 170 22146 22218
intro 22219
mp 21271 2425 22220
intro 22221
gen 22222
mp 107 2425 22223
intro 22224
dne 22225
intro 22226
gen 22227
gen 22228
mp 176 22145 22229
intro 22230
spec 130 1 2425
+ 113 5
= 22233 18
= 7413 113
= 7412 112
imp 22235 22236
= 14158 8
= 14157 5
imp 22238 22239
all 22240
spec 40 113 2425
spec 22241 17 22242
spec 22237 5 22243
+ 7412 17
= 22245 1
+ 1 22158
+ 133 5
= 1 22248
= 22248 1
+ 17 127
+ 22251 5
= 22252 1
+ 5 2986
spec 32 112 16883
+ 17 7412
= 22256 25
refl 16865
law 22258
subst 22257 113 2986 21763 22259
+ 22251 1
+ 17 128
= 22261 22262
spec 16547 112 16548
spec 22263 1 22264
subst 22253 16865 22254 22260 22265
subst 22253 22254 22247 22255 22266
= 22248 13
spec 17012 5 17013
refl 159
law 22270
subst 22268 135 22158 22269 22271
subst 22250 22169 22247 22267 22272
subst 22249 159 22247 22273 22271
+ 2986 5
+ 21685 17
= 22276 1
+ 1 135
+ 5 133
= 22279 8
refl 22278
law 22281
subst 22280 135 22158 22269 22282
+ 21685 1
= 22284 17032
spec 22 112 16588
spec 22285 5 22286
subst 22277 22278 22247 22283 22287
= 22245 42
refl 22233
law 22290
subst 22289 113 2986 21763 22291
subst 22246 22275 22247 22288 22292
subst 22246 22247 159 22274 22293
subst 22246 159 18 2425 22294
mp 22234 22244 22295
mp 114 22232 22296
intro 22297
mp 132 2425 22298
intro 22299
gen 22300
mp 162 2425 22301
intro 22302
dne 22303
intro 22304
gen 22305
gen 22306
gen 22307
mp 167 22231 22308
intro 22309
+ 8937 1
= 22311 146
imp 22312 89
all 22313
imp 22314 89
+ 8939 1
= 22316 8937
imp 22317 89
all 22318
imp 22319 89
+ 8433 8948
+ 8937 22321
= 22322 146
spec 22318 22321 2425
+ 8480 64
+ 8939 22325
= 22326 7360
= 1 16445
refl 553
law 22329
subst 22328 553 127 2425 22330
subst 11845 127 553 22331 11984
* 16445 5
+ 8480 22333
+ 8939 22334
* 16445 1
= 22335 22336
= 1 7412
refl 113
law 22339
subst 22338 113 17 2425 22340
subst 4372 17 113 22341 4374
= 22335 1
+ 8433 8435
+ 8998 22344
+ 64 22345
* 553 113
* 16445 7412
= 1 22348
= 22348 1
+ 5 446
* 22351 2986
+ 17 590
* 22353 21685
= 22354 1
+ 64 8433
+ 8998 8435
+ 22356 22357
+ 9145 8480
+ 9000 8452
+ 22359 22360
= 22361 1
+ 8433 22357
+ 64 22363
+ 8480 22360
+ 9145 22365
= 22366 9232
+ 8480 16519
+ 9000 18537
= 22368 22369
spec 19527 8998 19528
spec 22370 8435 22371
refl 22364
law 22373
subst 22367 22363 22345 22372 22374
+ 22359 1
= 22376 21785
spec 10159 8433 10160
spec 22377 22357 22378
subst 22362 22364 22346 22375 22379
* 5 2986
* 446 2986
+ 22381 22382
* 17 21685
* 590 21685
+ 22384 22385
= 22386 1
+ 22356 22382
+ 22359 22385
= 22389 22376
= 22385 1
+ 9007 8937
+ 9009 8939
= 22393 1
+ 8998 8937
+ 9000 8939
= 22396 16519
refl 22395
law 22398
subst 22397 8937 8435 8942 22399
+ 1 8939
= 22393 22401
refl 22392
law 22403
subst 22402 9007 8998 9013 22404
subst 22394 22395 22357 22400 22405
* 590 8
+ 9009 7304
= 22407 22408
spec 9088 1 9089
spec 22409 112 22410
subst 22391 22392 22357 22406 22411
refl 22388
law 22413
subst 22390 22382 22357 22412 22414
+ 1 22385
= 22386 22416
= 22384 1
+ 59 8433
+ 69 8480
= 22420 19347
refl 22419
law 22422
subst 22421 59 64 9246 22423
spec 72 112 9681
subst 22418 22419 22356 22424 22425
refl 22383
law 22427
subst 22417 22381 22356 22426 22428
subst 22387 22388 22358 22415 22429
* 22353 1
+ 70 7304
= 22431 22432
spec 9280 446 9281
spec 22433 2986 22434
subst 22355 22383 22358 22430 22435
subst 22355 22358 22346 22380 22436
* 22351 113
* 22353 7412
= 22439 22431
refl 22438
law 22441
subst 22440 113 2986 21763 22442
* 1 7412
= 22348 22444
spec 7015 5 7016
refl 22347
law 22447
subst 22445 553 22351 22446 22448
subst 22350 22438 22352 22443 22449
subst 22350 22352 22346 22437 22450
subst 22349 22347 22346 22451 22448
+ 8998 8433
+ 64 22453
+ 8435 22454
+ 9000 8480
+ 9145 22456
+ 8452 22457
= 22458 1
+ 8435 22453
+ 64 22460
+ 8452 22456
+ 9145 22462
= 22463 9232
= 22462 1
+ 8435 8433
+ 8998 22466
+ 8452 8480
+ 9000 22468
= 22469 16519
+ 8452 1
+ 1 8452
= 22471 22472
spec 15 8435 2425
spec 22473 8433 22474
refl 22467
law 22476
subst 22470 22466 22344 22475 22477
+ 8452 16519
+ 9000 22471
= 22479 22480
+ 8474 8
+ 8474 1
+ 5 22483
= 22482 22484
all 22485
spec 34 8435 2425
spec 22486 8998 22487
spec 22481 8433 22488
subst 22465 22467 22345 22478 22489
refl 22461
law 22491
subst 22464 22460 22345 22490 22492
+ 8452 9232
+ 9145 22471
= 22494 22495
spec 22486 64 22487
spec 22496 22453 22497
subst 22459 22461 22346 22493 22498
* 553 1
+ 8433 22500
+ 8435 22501
+ 8452 22334
= 22503 22471
= 22334 1
+ 64 8998
+ 8433 22506
+ 9145 9000
+ 8480 22508
= 22509 1
+ 8433 8998
+ 64 22511
+ 8480 9000
+ 9145 22513
= 22514 9232
spec 19348 8998 19349
refl 22512
law 22517
subst 22515 22511 22453 22516 22518
spec 21786 8998 21787
subst 22510 22512 22454 22519 22520
= 22334 18537
= 22333 1
* 22351 1
* 22353 5
= 22525 1
+ 59 9007
+ 69 9009
= 22528 1
+ 64 9007
+ 9145 9009
= 22531 9232
refl 22530
law 22533
subst 22532 9007 8998 9013 22534
= 22528 9695
refl 22527
law 22537
subst 22536 59 64 9246 22538
subst 22529 22530 22506 22535 22539
spec 22433 1 22434
subst 22526 22527 22506 22540 22541
= 22333 64
refl 22500
law 22544
subst 22543 553 22351 22446 22545
subst 22523 22524 22506 22542 22546
refl 22501
law 22548
subst 22522 22500 22506 22547 22549
subst 22505 22507 22454 22521 22550
refl 22502
law 22552
subst 22504 22501 22454 22551 22553
+ 1 22334
= 22335 22555
+ 8937 22501
refl 22557
law 22558
subst 22556 8937 8435 8942 22559
subst 22343 22502 22455 22554 22560
subst 22343 22455 22346 22499 22561
subst 22343 22346 22347 22452 22562
subst 22337 113 17 22342 22563
subst 22327 553 127 22332 22564
mp 22323 22324 22565
intro 22566
mp 22320 2425 22567
intro 22568
gen 22569
mp 116 2425 22570
intro 22571
dne 22572
mp 22315 2425 22573
intro 22574
gen 22575
mp 131 2425 22576
intro 22577
dne 22578
intro 22579
intro 22580
gen 22581
gen 22582
gen 22583
gen 22584
mp 158 22310 22585
intro 22586
+ 1177 1
= 22588 133
imp 22589 89
all 22590
imp 22591 89
+ 10958 1
= 22593 1177
imp 22594 89
all 22595
imp 22596 89
+ 1177 8
= 22598 133
spec 22595 8 2425
+ 10958 18
= 22601 2986
+ 16445 1
= 22601 22603
= 22601 1
+ 112 446
+ 5 22606
+ 1 22607
+ 553 113
+ 16445 7412
= 1 22610
= 22610 1
+ 22351 2986
+ 22353 21685
= 22614 1
+ 1 22606
+ 5 22616
spec 32 22606 16883
+ 446 2986
+ 5 22619
+ 590 21685
+ 17 22621
= 22622 25
= 22621 1
+ 1 1177
+ 5 10958
= 22626 8
spec 7015 112 7016
refl 22625
law 22629
subst 22627 1177 22606 22628 22630
+ 590 8
+ 5 1030
= 22632 22633
spec 6884 1 6885
spec 22634 112 22635
subst 22624 22625 22616 22631 22636
refl 22620
law 22638
subst 22623 22619 22616 22637 22639
+ 22353 1
+ 17 1030
= 22641 22642
spec 16547 446 16548
spec 22643 2986 22644
subst 22615 22620 22617 22640 22645
subst 22615 22617 22608 22618 22646
+ 22351 113
+ 22353 7412
= 22649 22641
refl 22648
law 22651
subst 22650 113 2986 21763 22652
+ 1 7412
= 22610 22654
refl 22609
law 22656
subst 22655 553 22351 22446 22657
subst 22612 22648 22613 22653 22658
subst 22612 22613 22608 22647 22659
subst 22611 22609 22608 22660 22657
+ 22606 13
+ 127 590
+ 22663 16597
= 22664 1
+ 1 22351
+ 112 22666
+ 5 22353
+ 127 22668
= 22669 1
+ 112 22351
+ 1 22671
+ 127 22353
+ 5 22673
= 22674 8
+ 127 25
= 22676 22262
spec 17024 5 17025
spec 22677 446 22678
refl 22672
law 22680
subst 22675 22671 22607 22679 22681
spec 17033 22351 17034
subst 22670 22672 22608 22682 22683
+ 446 13
+ 112 22685
+ 590 16597
+ 127 22687
= 22688 128
= 22687 1
+ 1 553
+ 5 16445
= 22692 8
refl 22691
law 22694
subst 22693 553 22351 22446 22695
spec 22634 5 22635
subst 22690 22691 22666 22696 22697
refl 22686
law 22699
subst 22689 22685 22666 22698 22700
+ 22663 1
+ 127 1030
= 22702 22703
+ 553 1
= 22705 17021
all 22706
spec 23 112 2425
spec 22707 446 22708
spec 22704 13 22709
subst 22665 22686 22667 22701 22710
subst 22665 22667 22608 22684 22711
+ 22606 8
+ 22663 18
= 22714 22702
refl 22713
law 22716
subst 22715 8 13 16825 22717
+ 1 18
= 22601 22719
refl 22598
law 22721
subst 22720 1177 22606 22628 22722
subst 22605 22713 22662 22718 22723
subst 22605 22662 22608 22712 22724
subst 22605 22608 22609 22661 22725
subst 22604 113 17 22342 22726
subst 22602 553 127 22332 22727
mp 22599 22600 22728
intro 22729
mp 22597 2425 22730
intro 22731
gen 22732
mp 116 2425 22733
intro 22734
dne 22735
mp 22592 2425 22736
intro 22737
gen 22738
mp 131 2425 22739
intro 22740
dne 22741
intro 22742
intro 22743
gen 22744
gen 22745
gen 22746
gen 22747
mp 145 22587 22748
intro 22749
= 7414 17
spec 21184 8 2425
+ 446 18
= 22753 1
= 22753 13
= 1 14157
subst 22756 7412 112 2425 14282
subst 5488 112 7412 22757 5490
+ 1 21685
+ 14157 5
= 1 22760
= 22760 1
+ 14451 5
= 22763 1
+ 5 11960
spec 32 127 16883
+ 17 553
= 22767 25
spec 10139 1 10140
refl 17032
law 22770
subst 22768 128 11960 22769 22771
+ 14451 1
+ 17 2510
= 22773 22774
spec 16547 127 16548
spec 22775 1 22776
subst 22764 17032 22765 22772 22777
subst 22764 22765 22759 22766 22778
= 22760 13
spec 10139 5 10140
refl 7413
law 22782
subst 22780 7412 21685 22781 22783
subst 22762 22284 22759 22779 22784
subst 22761 7413 22759 22785 22783
+ 127 13
+ 446 16597
= 22788 1
+ 5 14157
= 22790 8
refl 22654
law 22792
subst 22791 7412 21685 22781 22793
all 22634
spec 34 127 2425
spec 22795 1 22796
spec 17023 5 22797
subst 22789 22654 22759 22794 22798
= 22753 2510
refl 7414
law 22801
subst 22800 8 13 16825 22802
subst 22754 22787 22759 22799 22803
subst 22754 22759 7413 22786 22804
subst 22755 7412 112 22758 22805
subst 22754 113 17 22342 22806
mp 22751 22752 22807
intro 22808
mp 21186 2425 22809
intro 22810
gen 22811
mp 116 2425 22812
intro 22813
dne 22814
mp 2811 2425 22815
intro 22816
gen 22817
mp 116 2425 22818
intro 22819
dne 22820
intro 22821
intro 22822
gen 22823
gen 22824
gen 22825
mp 126 22750 22826
intro 22827
spec 106 0 2425
= 5694 1
subst 22830 5 1 2425 5885
mp 2777 22829 22831
intro 22832
intro 22833
gen 22834
gen 22835
mp 111 22828 22836
intro 22837
= 3729 193
spec 100 51 2425
subst 3732 313 193 3748 3731
mp 22839 22840 22841
intro 22842
gen 22843
mp 103 22838 22844
intro 22845
spec 95 1 2425
spec 3 1 2425
mp 3 22847 22848
intro 22849
gen 22850
mp 98 22846 22851
intro 22852
= 2768 1
spec 90 0 2425
mp 22854 22855 2783
intro 22856
gen 22857
mp 93 22853 22858
intro 22859
* 69 193
* 17 221
= 22861 22862
imp 84 22863
all 22864
* 1 0
* 5 22866
= 1546 22867
ind 84
* 69 0
= 22870 1
* 5 0
* 17 0
= 22873 70
= 1 22872
mul0 1
law 22876
refl 22866
law 22878
subst 22875 22866 0 22877 22879
refl 22872
law 22881
subst 22874 0 22866 22880 22882
= 1 22873
mul0 5
law 22885
subst 22884 22872 0 22886 22882
subst 11026 22872 22867 22883 22887
mul0 59
law 22889
subst 22871 0 22867 22888 22890
mp 22868 22869 22891
* 430 6
= 22893 1
+ 82 69
* 430 5
+ 22896 430
= 22897 1
+ 83 69
+ 19768 430
= 22900 1
+ 59 5
* 17 22902
+ 69 17
* 112 22904
= 22905 335
= 1 21659
mulS 5 1
law 22908
refl 221
law 22910
subst 22907 221 22902 22909 22911
refl 22903
law 22913
subst 22906 22902 221 22912 22914
= 1 22905
+ 69 1
* 112 22917
+ 19768 335
= 22918 22919
spec 17423 59 17424
spec 22920 5 22921
subst 22916 22903 22899 22922 22914
subst 22901 22903 22862 22915 22923
= 22897 18883
refl 22895
law 22926
subst 22925 82 83 2425 22927
subst 22898 22899 22862 22924 22928
mulS 69 1
law 22930
subst 22894 22895 22862 22929 22931
intro 22932
gen 22933
mp 22865 22892 22934
gen 22935
gen 22936
mp 87 22860 22937
intro 22938
* 2296 5
= 22940 1
* 1 18
* 5 2296
= 22943 1
+ 9243 64
+ 8433 9145
= 22946 1
+ 70 64
+ 148 9145
+ 148 1
= 22949 22950
spec 66 1 2425
spec 65 5 22952
refl 22948
law 22954
subst 22951 64 59 22953 22955
= 22946 21739
spec 65 17 22952
refl 22945
law 22959
subst 22957 9243 70 22958 22960
subst 22947 22948 77 22956 22961
* 5 113
+ 8433 59
= 22963 22964
spec 73 17 16687
spec 22965 5 22966
subst 22944 22945 77 22962 22967
* 2296 1
* 1 2296
= 22969 22970
spec 66 18 2425
spec 22971 1 22972
subst 22941 22942 77 22968 22973
gen 22974
gen 22975
gen 22976
mp 81 22939 22977
intro 22978
* 17 21864
+ 69 220
= 22980 22981
imp 72 22982
all 22983
* 5 2768
+ 59 22872
= 22985 22986
ind 72
* 17 2776
= 22989 1
= 69 1
+ 59 0
+ 69 0
= 22993 22917
refl 22992
law 22995
subst 22994 0 22872 22887 22996
= 1 22993
add0 59
law 22999
subst 22998 22992 59 23000 22996
subst 22991 22992 22986 22997 23001
= 22989 70
refl 22985
law 23004
subst 23003 2768 1 2783 23005
subst 22990 59 22986 23002 23006
mp 22987 22988 23007
* 112 21878
= 23009 1
* 17 9
* 112 21876
= 23012 1
+ 68 17
* 112 18
+ 23015 112
= 23016 1
+ 71 17
+ 430 148
+ 23019 112
= 23020 1
+ 70 17
+ 69 23022
+ 148 112
+ 430 23024
+ 430 1
= 23025 23026
mulS 17 1
law 23028
subst 21579 220 23022 23029 21581
refl 23023
law 23031
subst 23027 23022 220 23030 23032
+ 23019 1
+ 430 22950
= 23034 23035
+ 11660 5
+ 23037 1
+ 11660 8
= 23038 23039
all 23040
spec 23 69 2425
spec 23041 70 23042
spec 23036 17 23043
subst 23021 23023 22981 23033 23044
= 23016 2986
refl 23014
law 23047
subst 23046 68 71 2425 23048
subst 23017 23018 22981 23045 23049
mulS 17 8
law 23051
subst 23013 23014 22981 23050 23052
= 23009 335
refl 22980
law 23055
subst 23054 21864 9 21881 23056
subst 23010 23011 22981 23053 23057
intro 23058
gen 23059
mp 22984 23008 23060
gen 23061
gen 23062
mp 75 22979 23063
intro 23064
= 221 20626
imp 65 23066
all 23067
= 22866 48
ind 65
= 22872 1
* 0 5
= 1 23072
spec 49 1 2425
refl 48
law 23075
subst 23073 48 0 23074 23076
subst 23071 0 48 23077 22877
mp 23069 23070 23078
= 21659 1
= 22904 1
+ 64 5
= 1 13636
spec 62 1 2425
spec 61 5 23084
refl 20626
law 23086
subst 23083 20626 23082 23085 23087
= 22904 42
refl 22902
law 23090
subst 23089 59 64 2425 23091
subst 23081 23082 20626 23088 23092
subst 23080 22902 20626 23093 22909
intro 23094
gen 23095
mp 23068 23079 23096
gen 23097
mp 67 23065 23098
intro 23099
* 6 193
+ 221 193
= 23101 23102
imp 61 23103
all 23104
+ 22866 0
= 20749 23106
ind 61
= 20753 1
+ 22872 0
= 1 23110
add0 22866
law 23112
refl 23106
law 23114
subst 23111 23106 22866 23113 23115
subst 11026 22866 23106 23116 22880
subst 23109 0 23106 23117 20757
mp 23107 23108 23118
* 168 6
= 23120 1
+ 278 168
= 23122 1
+ 60 6
+ 69 5
+ 23125 168
= 23126 1
+ 60 5
s 23128
+ 23125 17
s 23130
= 23131 1
+ 22902 1
s 23133
+ 22904 5
s 23135
= 23136 1
+ 22902 193
+ 22904 6
= 23139 22104
refl 23138
law 23141
subst 23140 22902 221 22912 23142
= 1 23139
addS 22902 1
law 23145
subst 23144 23138 23134 23146 23142
subst 23137 23138 23102 23143 23147
= 23131 193
+ 23125 1
+ 22917 5
= 23150 23151
+ 523 1
+ 23026 5
= 23153 23154
all 23155
spec 29 59 2425
spec 23156 1 23157
spec 23152 5 23158
refl 23129
law 23160
subst 23149 23128 23133 23159 23161
subst 23132 23134 23102 23148 23162
addS 60 5
law 23164
subst 23127 23129 23102 23163 23165
= 23122 22108
subst 23167 58 60 2425 20877
subst 23123 23124 23102 23166 23168
mulS 6 1
law 23170
subst 23121 20875 23102 23169 23171
intro 23172
gen 23173
mp 23105 23119 23174
gen 23175
mp 63 23100 23176
intro 23177
* 51 193
= 23179 193
imp 56 23180
all 23181
* 51 0
= 23183 0
ind 56
mul0 51
law 23186
mp 23184 23185 23187
* 51 6
= 23189 1
+ 55 51
+ 244 51
= 23192 1
+ 55 0
s 23194
+ 244 0
s 23196
= 23197 1
s 55
= 245 193
refl 23199
law 23201
subst 23200 55 1 2425 23202
= 23197 193
add0 55
law 23205
refl 23195
law 23207
subst 23204 23194 55 23206 23208
subst 23198 23199 193 23203 23209
addS 55 0
law 23211
subst 23193 23195 193 23210 23212
mulS 51 1
law 23214
subst 23190 23191 193 23213 23215
intro 23216
gen 23217
mp 23182 23188 23218
mp 57 23178 23219
intro 23220
= 5890 1
+ 22866 1
+ 22872 5
= 23224 1
= 23224 13
refl 23223
law 23227
subst 23226 22866 0 22877 23228
subst 23225 2 1 22848 23229
mulS 1 0
law 23231
subst 23222 23223 1 23230 23232
gen 23233
mp 54 23221 23234
intro 23235
* 0 193
= 23237 0
imp 49 23238
all 23239
* 0 0
= 23241 0
ind 49
mul0 0
law 23244
mp 23242 23243 23245
* 0 6
= 23247 1
+ 48 0
+ 23072 0
= 23250 1
add0 48
law 23252
subst 23251 48 0 2425 23253
mulS 0 1
law 23255
subst 23248 23249 0 23254 23256
intro 23257
gen 23258
mp 23240 23246 23259
mp 50 23236 23260
intro 23261
= 113 25
imp 23263 4348
= 128 8
imp 23265 21592
all 23266
spec 40 17 2425
spec 23267 5 23268
spec 23264 1 23269
= 22158 1
spec 14 5 3730
subst 23271 13 8 23272 2425
subst 2714 42 8 23273 22194
mp 36 23270 23274
intro 23275
gen 23276
gen 23277
gen 23278
mp 47 23262 23279
intro 23280
+ 17 193
= 23282 21864
imp 23283 37
imp 38 23284
all 23285
= 2776 2768
imp 23287 104
ind 38
subst 22830 2768 1 2783 2425
subst 3020 2776 1 23290 22120
intro 23291
mp 23288 23289 23292
= 22153 9
inj 25 8
law 23295
+ 112 6
= 23297 1
subst 23298 21864 9 21881 2425
= 1 23297
addS 17 1
law 23301
refl 23282
law 23303
subst 23300 23282 22153 23302 23304
subst 22156 23282 9 23299 23305
mp 23294 23296 23306
mp 36 2425 23307
intro 23308
intro 23309
gen 23310
mp 23286 23293 23311
gen 23312
gen 23313
mp 41 23281 23314
intro 23315
+ 112 18
= 23317 1
+ 2296 5
= 23319 1
+ 16597 1
+ 17 112
+ 23322 1
= 23323 17284
spec 16547 17 16548
spec 23324 1 23325
= 23319 13
spec 14454 5 14455
refl 19
law 23329
subst 23327 18 16597 23328 23330
subst 23320 23321 31 23326 23331
= 1 23319
+ 2296 1
= 23334 17283
spec 7416 5 7417
spec 23335 1 23336
subst 23333 19 20 23337 23330
subst 23318 19 31 23332 23338
gen 23339
gen 23340
gen 23341
mp 35 23316 23342
intro 23343
+ 17 13
+ 135 17
= 1 23346
spec 7416 1 7417
spec 16546 5 23348
refl 26
law 23350
subst 23347 26 23345 23349 23351
= 23317 113
refl 20
law 23354
subst 23353 8 13 16825 23355
subst 23318 23345 26 23352 23356
subst 23320 20 26 23357 23337
gen 23358
gen 23359
gen 23360
mp 30 23344 23361
intro 23362
+ 18 193
+ 17 21864
= 23364 23365
imp 21 23366
all 23367
+ 8 0
+ 5 2768
= 23369 23370
ind 21
+ 18 0
= 23373 1
= 1 2776
refl 2768
law 23376
subst 23375 2768 1 2783 23377
subst 2985 1 2768 23378 5500
add0 8
law 23380
subst 23374 8 23370 23379 23381
mp 23371 23372 23382
+ 2296 6
= 23384 1
s 19
s 23319
= 23387 1
s 20
s 23317
= 23390 1
+ 17 9
+ 112 21876
= 23393 113
refl 23392
law 23395
subst 23394 9 21864 21884 23396
= 1 23393
addS 17 8
law 23399
subst 23398 23392 23389 23400 23396
subst 23391 23392 23365 23397 23401
= 23387 193
refl 23386
law 23404
subst 23403 19 20 2425 23405
subst 23388 23389 23365 23402 23406
addS 18 1
law 23408
subst 23385 23386 23365 23407 23409
intro 23410
gen 23411
mp 23368 23383 23412
gen 23413
gen 23414
mp 24 23363 23415
intro 23416
= 21864 19069
imp 14 23418
all 23419
= 2768 2
ind 14
= 1 3973
refl 2
law 23424
subst 23423 2 1 22848 23425
subst 2777 1 2 23426 2783
mp 23421 23422 23427
s 13
= 1 19072
spec 11 1 2425
spec 10 5 23431
subst 23430 19069 23429 23432 19115
= 21876 193
refl 9
law 23435
subst 23434 8 13 2425 23436
subst 21877 23429 19069 23433 23437
subst 22116 9 19069 23438 21881
intro 23439
gen 23440
mp 23420 23428 23441
gen 23442
mp 16 23417 23443
intro 23444
+ 6 193
s 21864
= 23446 23447
imp 10 23448
all 23449
+ 193 0
= 23451 3733
ind 10
+ 6 0
= 23454 1
subst 22060 1 2768 23378 3747
add0 193
law 23457
subst 23455 193 3733 23456 23458
mp 23452 23453 23459
+ 168 6
= 23461 1
s 7
s 19075
= 23464 1
s 9
s 21876
= 23467 193
refl 23466
law 23469
subst 23468 9 21864 21884 23470
= 23464 193
refl 23463
law 23473
subst 23472 7 9 2425 23474
subst 23465 23466 23447 23471 23475
addS 6 1
law 23477
subst 23462 23463 23447 23476 23478
intro 23479
gen 23480
mp 23450 23460 23481
gen 23482
mp 12 23445 23483
intro 23484
+ 0 193
= 23486 193
imp 3 23487
all 23488
+ 0 0
= 23490 0
ind 3
mp 23491 23492 5596
+ 0 6
= 23494 1
s 2
s 3973
= 23497 193
refl 23496
law 23499
subst 23498 2 1 2425 23500
addS 0 1
law 23502
subst 23495 23496 193 23501 23503
intro 23504
gen 23505
mp 23489 23493 23506
mp 4 23485 23507"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = ((Nat.succ (Nat.succ 0)) + n0)) → False)) → False) → (((Nat.succ 0) + n2) = ((Nat.succ (Nat.succ 0)) + n0))) → ((((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) + n0) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n0 + (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = ((Nat.succ (Nat.succ 0)) + n0))) → (((Nat.succ 0) + n2) = ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) + n3) = (Nat.succ 0))) → (n2 = 0))) ∧ (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))))) → (n1 = (n0 + (Nat.succ 0)))))) :=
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
