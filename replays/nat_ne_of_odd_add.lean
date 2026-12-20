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
v n1
+ 0 1
z
s 3
s 4
v n0
* 5 6
+ 7 4
= 2 8
bot
imp 9 10
all 11
imp 12 10
= 1 6
imp 14 10
imp 13 15
all 16
all 17"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
= 18 383
imp 869 83
all 870
imp 871 83
= 18 858
imp 873 83
all 874
imp 875 83
imp 872 83
imp 877 876
imp 876 877
imp 879 83
imp 878 880
hyp
spec 867 8 882
mp 879 882 882
intro 884
intro 885
mp 881 883 886
intro 887
dne 888
mp 876 889 882
= 8 383
spec 870 1 882
= 18 13
refl 8
law 894
subst 893 5 1 882 895
mp 891 892 896
intro 897
mp 872 890 898
intro 899
intro 900
gen 901
gen 902
intro 903
imp 354 190
+ 843 1
= 906 17
imp 907 83
imp 364 908
imp 909 83
imp 910 83
all 911
imp 912 83
imp 360 913
imp 914 83
imp 905 915
imp 916 83
imp 917 83
all 918
spec 305 1 882
spec 304 353 920
= 17 858
imp 922 83
all 923
imp 924 83
imp 354 327
= 366 111
imp 927 83
all 928
imp 929 83
imp 930 83
imp 364 931
imp 932 83
imp 360 933
imp 934 83
imp 926 935
imp 936 83
imp 937 83
all 938
imp 818 83
all 940
imp 941 83
spec 348 5 882
spec 942 353 943
= 111 858
imp 945 83
all 946
imp 947 83
= 17 844
spec 946 5 882
* 353 17
+ 951 51
= 1 952
= 952 1
imp 354 265
+ 951 1
= 956 111
imp 957 83
imp 364 958
imp 959 83
imp 960 83
all 961
imp 962 83
imp 360 963
imp 964 83
imp 955 965
imp 966 83
imp 354 264
* 353 111
+ 969 1
= 970 126
imp 971 83
imp 364 972
imp 973 83
imp 974 83
all 975
imp 976 83
imp 360 977
imp 978 83
imp 968 979
imp 980 83
imp 354 307
= 366 126
imp 983 83
all 984
imp 985 83
imp 986 83
imp 364 987
imp 988 83
imp 360 989
imp 990 83
imp 982 991
imp 992 83
imp 993 957
imp 981 994
= 956 471
imp 996 83
imp 364 997
imp 998 83
imp 999 83
all 1000
imp 1001 83
imp 360 1002
imp 1003 83
imp 955 1004
imp 1005 83
= 1 126
imp 354 1007
= 366 471
imp 1009 83
all 1010
imp 1011 83
imp 1012 83
imp 364 1013
imp 1014 83
imp 360 1015
imp 1016 83
imp 1008 1017
imp 1018 83
= 906 126
imp 1019 1020
imp 1006 1021
all 1022
= 276 728
imp 1024 83
imp 274 1025
imp 1026 83
imp 1027 83
all 1028
imp 1029 83
imp 270 1030
imp 1031 83
imp 266 1032
imp 1033 83
= 1 471
imp 264 1035
= 310 728
imp 1037 83
all 1038
imp 1039 83
imp 1040 83
imp 249 1041
imp 1042 83
imp 270 1043
imp 1044 83
imp 1036 1045
imp 1046 83
= 250 471
imp 1047 1048
imp 1034 1049
all 1050
all 1051
spec 536 17 882
spec 1052 353 1053
spec 1023 5 1054
spec 995 1 1055
mp 967 1056 882
mp 937 1057 882
= 952 956
imp 993 378
= 111 383
imp 1061 83
all 1062
imp 1063 83
imp 1064 83
all 1060
imp 1065 1066
imp 1066 1065
imp 1068 83
imp 1067 1069
spec 841 17 882
mp 1067 882 882
intro 1072
intro 1073
mp 1070 1071 1074
intro 1075
dne 1076
mp 1065 1077 882
spec 1060 1 1078
mp 937 1079 882
refl 1
law 1081
subst 355 1 51 1080 1082
refl 844
law 1084
subst 1059 51 1 1083 1085
subst 954 906 17 1058 1086
subst 953 844 17 1087 1085
mp 949 950 1088
intro 1089
mp 948 882 1090
intro 1091
gen 1092
mp 939 944 1093
intro 1094
dne 1095
mp 925 882 1096
intro 1097
gen 1098
mp 919 921 1099
intro 1100
dne 1101
intro 1102
mp 863 882 1103
= 17 383
imp 1105 83
all 1106
imp 1107 83
imp 1108 83
refl 5
law 1110
subst 327 5 858 882 1111
spec 856 1 882
subst 834 858 5 1112 1113
mp 1109 882 1114
intro 1115
gen 1116
mp 861 882 1117
intro 1118
dne 1119
intro 1120
mp 864 1104 1121
intro 1122
gen 1123
mp 868 904 1124
intro 1125
spec 850 1 882
imp 855 849
imp 849 855
imp 1129 83
imp 1128 1130
spec 396 858 882
mp 1128 882 882
intro 1133
intro 1134
mp 1131 1132 1135
intro 1136
dne 1137
mp 855 1138 882
mp 849 1127 1139
intro 1140
gen 1141
mp 857 1126 1142
intro 1143
= 365 952
imp 1145 83
spec 847 5 882
spec 1146 1 1147
mp 845 1148 882
mp 83 882 1149
intro 1150
gen 1151
mp 847 882 1152
intro 1153
dne 1154
intro 1155
gen 1156
mp 851 1144 1157
intro 1158
imp 203 83
s 952
+ 1161 1
= 1162 952
imp 1163 83
all 1164
imp 1165 83
spec 180 844 882
+ 952 1
= 1168 952
imp 1169 83
all 1170
imp 1171 83
+ 969 51
s 1173
+ 1174 1
= 1175 1173
imp 1176 83
all 1177
imp 1178 83
+ 1173 1
= 1180 5
imp 1181 83
all 1182
imp 1183 83
= 1175 5
imp 1185 83
all 1186
imp 1187 83
imp 1184 1188
imp 1179 1189
* 353 126
+ 1191 51
s 1192
+ 1193 1
= 1194 17
imp 1195 83
all 1196
imp 1197 83
= 1194 5
imp 1199 83
all 1200
imp 1201 83
imp 107 1202
imp 1198 1203
all 1204
s 844
spec 124 1206 882
spec 1205 844 1207
spec 1190 844 1208
* 353 167
+ 1210 1
= 1211 952
imp 1212 83
all 1213
imp 1214 83
= 1162 1210
imp 1216 83
all 1217
imp 1218 83
* 353 227
= 1175 1220
imp 1221 83
all 1222
imp 1223 83
+ 1220 1
= 1225 5
imp 1226 83
all 1227
imp 1228 83
imp 1229 1188
imp 1224 1230
* 353 6
spec 1205 1232 1207
spec 1231 844 1233
= 1206 1232
= 1161 1
imp 1236 1188
spec 109 1206 882
spec 1237 1232 1238
+ 5 5
+ 51 1240
+ 51 1241
= 1 1210
= 1210 1
+ 51 51
+ 51 5
* 1245 1246
+ 51 17
* 1245 1248
= 1249 1
+ 1246 1246
+ 1248 1248
= 1252 1
+ 5 1246
+ 51 1254
+ 17 1248
+ 51 1256
= 1257 215
+ 17 215
+ 51 25
= 1259 1260
+ 111 8
+ 5 112
= 1262 1263
all 1264
spec 34 5 882
spec 1265 51 1266
spec 1261 5 1267
refl 1255
law 1269
subst 1258 1254 1241 1268 1270
+ 1248 1
= 1272 1260
+ 1246 1
+ 51 8
= 1274 1275
all 1276
spec 23 51 882
spec 1277 5 1278
spec 1273 1246 1279
subst 1253 1255 1242 1271 1280
* 51 1246
+ 1282 1282
* 51 1248
+ 1284 1284
= 1285 1
+ 1246 1282
+ 1248 1284
= 1288 1272
= 1284 1
* 51 51
* 51 5
+ 1291 1292
* 51 17
+ 1291 1294
= 1295 1
+ 51 1292
+ 51 1294
= 1298 215
spec 56 5 882
refl 1297
law 1301
subst 1299 1292 5 1300 1302
+ 1 1294
= 1295 1304
spec 56 51 882
refl 1293
law 1307
subst 1305 1291 51 1306 1308
subst 1296 1297 1246 1303 1309
* 51 215
+ 1291 55
= 1311 1312
* 51 8
+ 1292 55
= 1314 1315
all 1316
spec 74 51 882
spec 1317 51 1318
spec 1313 5 1319
subst 1290 1293 1246 1310 1320
refl 1287
law 1322
subst 1289 1282 1246 1321 1323
+ 1 1284
= 1285 1325
refl 1283
law 1327
subst 1326 1282 1246 1321 1328
subst 1286 1287 1251 1324 1329
* 1245 1
+ 55 55
= 1331 1332
* 1246 1
+ 55 59
= 1334 1335
all 1336
spec 80 51 882
spec 1337 51 1338
spec 1333 1246 1339
subst 1250 1283 1251 1330 1340
subst 1250 1251 1242 1281 1341
* 1245 6
* 1245 167
= 1344 1331
= 167 1
+ 5 51
= 25 42
spec 15 5 882
spec 1348 51 1349
+ 17 51
= 1 1351
= 1351 1
+ 5 0
s 1354
+ 17 0
s 1356
= 1357 192
add0 5
law 1359
refl 1355
law 1361
subst 1358 1354 5 1360 1362
addS 5 0
law 1364
subst 1353 1355 6 1363 1365
refl 1347
law 1367
subst 1352 1347 6 1366 1368
subst 1346 1347 1246 1350 1369
refl 1343
law 1371
subst 1345 6 1246 1370 1372
* 1 167
= 1210 1374
= 1 1245
= 1245 1
+ 51 0
s 1378
= 1379 192
add0 51
law 1381
refl 1379
law 1383
subst 1380 1378 51 1382 1384
addS 51 0
law 1386
subst 1377 1379 353 1385 1387
refl 1245
law 1389
subst 1376 1245 353 1388 1390
refl 1232
law 1392
subst 1375 353 1245 1391 1393
subst 1244 1343 1247 1373 1394
subst 1244 1247 1242 1342 1395
subst 1243 1232 1242 1396 1393
+ 1241 51
+ 17 17
+ 51 1399
+ 1400 51
= 1401 1
+ 1240 51
+ 51 1403
+ 1399 51
+ 51 1405
= 1406 215
= 1405 1
+ 5 1347
+ 17 1351
= 1410 25
refl 1409
law 1412
subst 1411 1347 1246 1350 1413
+ 1399 1
+ 17 25
= 1415 1416
= 158 1262
all 1418
spec 23 5 882
spec 1419 5 1420
spec 1417 51 1421
subst 1408 1409 1254 1414 1422
subst 1408 1254 1241 1268 1423
refl 1404
law 1425
subst 1407 1403 1241 1424 1426
+ 1400 1
+ 51 1415
= 1428 1429
spec 1277 1240 1278
spec 1430 51 1431
subst 1402 1404 1242 1427 1432
s 1241
= 1 1401
+ 1241 0
s 1436
+ 1400 0
s 1438
= 1439 192
add0 1241
law 1441
refl 1437
law 1443
subst 1440 1436 1241 1442 1444
addS 1241 0
law 1446
subst 1402 1437 1434 1445 1447
refl 1398
law 1449
subst 1435 1398 1434 1448 1450
= 1161 192
+ 1 51
= 952 1453
= 951 1
* 1245 5
* 1245 17
= 1457 1
+ 1292 1292
+ 1294 1294
= 1460 1
+ 5 1292
+ 17 1294
= 1463 25
refl 1462
law 1465
subst 1464 1292 5 1300 1466
= 1460 1304
refl 1459
law 1469
subst 1468 1292 5 1300 1470
subst 1461 1462 1240 1467 1471
spec 1333 5 1339
subst 1458 1459 1240 1472 1473
* 1 17
= 951 1475
refl 843
law 1477
subst 1476 353 1245 1391 1478
subst 1455 1456 1240 1474 1479
subst 1454 843 1240 1480 1085
subst 954 1403 1241 1424 1481
refl 1206
law 1483
subst 1452 844 1241 1482 1484
subst 1236 1434 1398 1451 1485
subst 1236 1398 1242 1433 1486
subst 1236 1242 1232 1397 1487
mp 1235 1239 1488
mp 1219 1234 1489
= 906 952
imp 1491 83
all 1492
imp 1493 83
= 1211 843
imp 1495 83
all 1496
imp 1497 83
= 1225 951
imp 1499 83
all 1500
imp 1501 83
= 956 5
imp 1503 83
all 1504
imp 1505 83
imp 1506 1229
imp 1502 1507
* 353 469
+ 1509 1
= 1510 17
imp 1511 83
all 1512
imp 1513 83
= 1510 5
imp 1515 83
all 1516
imp 1517 83
imp 107 1518
imp 1514 1519
all 1520
spec 124 1232 882
spec 1521 365 1522
spec 1508 844 1523
+ 353 1
= 1525 353
imp 1526 83
all 1527
imp 1528 83
= 492 5
imp 1530 83
all 1531
imp 1532 83
= 1225 843
imp 1534 83
all 1535
imp 1536 83
imp 1533 1537
imp 1529 1538
= 956 843
imp 1540 83
all 1541
imp 1542 83
imp 107 1543
imp 1529 1544
all 1545
= 1525 111
imp 1547 83
all 1548
imp 1549 83
= 956 147
imp 1551 83
all 1552
imp 1553 83
imp 107 1554
imp 1550 1555
all 1556
all 1557
spec 156 353 882
spec 1558 353 1559
spec 1546 6 1560
spec 1539 1 1561
spec 91 353 882
mp 1529 1562 1563
spec 467 1 882
spec 466 5 1565
mp 1160 1566 882
mp 185 1564 1567
mp 1498 1524 1568
= 843 1
imp 1570 1506
spec 109 365 882
spec 1571 844 1572
mp 845 1573 882
mp 1494 1569 1574
mp 1215 1490 1575
mp 1166 1209 1576
spec 91 844 882
mp 1172 1577 1578
mp 1166 1167 1579
mp 83 882 1580
intro 1581
s 951
+ 1583 1
= 1584 951
imp 1585 83
all 1586
imp 1587 83
spec 180 843 882
= 956 951
imp 1590 83
all 1591
imp 1592 83
s 969
+ 1594 1
= 1595 969
imp 1596 83
all 1597
imp 1598 83
= 970 5
imp 1600 83
all 1601
imp 1602 83
= 1595 5
imp 1604 83
all 1605
imp 1606 83
imp 1603 1607
imp 1599 1608
s 1191
+ 1610 1
= 1611 17
imp 1612 83
all 1613
imp 1614 83
= 1611 5
imp 1616 83
all 1617
imp 1618 83
imp 107 1619
imp 1615 1620
all 1621
s 843
spec 124 1623 882
spec 1622 843 1624
spec 1609 843 1625
= 906 951
imp 1627 83
all 1628
imp 1629 83
= 1584 843
imp 1631 83
all 1632
imp 1633 83
= 1595 951
imp 1635 83
all 1636
imp 1637 83
imp 1506 1607
imp 1638 1639
spec 1622 365 1624
spec 1640 843 1641
= 1623 365
= 1583 1
imp 1644 1607
spec 109 1623 882
spec 1645 365 1646
= 1 843
refl 365
law 1649
subst 1648 365 844 882 1650
subst 953 844 1241 1482 1085
s 1240
= 1 1405
+ 1240 0
s 1655
+ 1399 0
s 1657
= 1658 192
add0 1240
law 1660
refl 1656
law 1662
subst 1659 1655 1240 1661 1663
addS 1240 0
law 1665
subst 1408 1656 1653 1664 1666
refl 1403
law 1668
subst 1654 1403 1653 1667 1669
= 1583 192
refl 1623
law 1672
subst 1671 843 1240 1480 1673
subst 1644 1653 1403 1670 1674
subst 1644 1403 1241 1424 1675
subst 1644 1241 844 1652 1676
subst 1644 844 365 1651 1677
mp 1643 1647 1678
mp 1634 1642 1679
spec 1546 1 1560
spec 1545 5 1681
mp 1529 1682 1563
mp 203 1683 882
mp 1630 1680 1684
mp 1588 1626 1685
spec 91 843 882
mp 1593 1686 1687
mp 1588 1589 1688
mp 83 882 1689
intro 1690
mp 1160 1582 1691
intro 1692
dne 1693
intro 1694
gen 1695
gen 1696
mp 848 1159 1697
intro 1698
imp 937 379
spec 381 5 882
spec 1700 1 1701
mp 377 1702 882
= 365 17
imp 1704 83
all 1705
imp 1706 83
imp 1108 1707
imp 1707 1108
imp 1709 83
imp 1708 1710
spec 396 5 882
mp 1709 882 882
intro 1713
intro 1714
mp 1711 1712 1715
intro 1716
dne 1717
imp 190 1707
imp 1707 190
imp 1720 83
imp 1719 1721
= 365 111
imp 1723 83
all 1724
imp 1725 83
imp 190 1726
imp 1726 190
imp 1728 83
imp 1727 1729
imp 1730 83
imp 937 1731
= 70 126
imp 1733 83
all 1734
imp 1735 83
imp 190 1736
imp 1736 190
imp 1738 83
imp 1737 1739
imp 1740 83
imp 818 1741
all 1742
spec 796 5 882
spec 1743 353 1744
spec 1732 1 1745
mp 377 1746 882
mp 1719 882 882
intro 1748
intro 1749
mp 1722 1747 1750
intro 1751
dne 1752
mp 190 1753 882
mp 1707 1718 1754
mp 1108 882 1755
intro 1756
mp 191 1703 1757
intro 1758
gen 1759
intro 1760
mp 837 882 1761
imp 377 83
all 1763
spec 348 1 882
spec 347 353 1765
= 0 51
= 215 51
imp 1768 83
all 1769
imp 1770 83
= 0 1
imp 1772 83
imp 219 1773
spec 188 0 882
spec 1774 51 1775
spec 225 0 882
mp 1771 1776 1777
imp 937 378
spec 1779 1 882
mp 377 1780 882
imp 937 190
all 1782
imp 1108 1783
imp 1783 1108
imp 1785 83
imp 1784 1786
spec 832 5 882
mp 1784 882 882
intro 1789
intro 1790
mp 1787 1788 1791
intro 1792
dne 1793
mp 1108 1794 882
spec 1782 1 1795
mp 377 1796 882
subst 355 1 0 1797 1082
subst 1772 1 51 1781 1798
mp 1767 1778 1799
mp 83 882 1800
intro 1801
gen 1802
mp 1764 1766 1803
intro 1804
dne 1805
intro 1806
intro 1807
mp 838 1762 1808
intro 1809
gen 1810
mp 842 1699 1811
intro 1812
+ 17 843
+ 0 365
= 1814 1815
imp 1816 83
all 1817
imp 1818 83
imp 1819 83
all 1820
imp 1821 83
+ 111 69
+ 0 70
= 1823 1824
imp 1825 83
all 1826
imp 1827 83
imp 1828 83
all 1829
imp 1830 83
imp 344 190
all 1832
imp 219 1833
imp 1831 1834
spec 824 1 882
spec 823 0 1836
spec 1835 353 1837
imp 391 1822
spec 594 353 882
spec 1839 1 1840
spec 396 1 882
mp 392 882 882
intro 1843
intro 1844
mp 395 1842 1845
intro 1846
dne 1847
mp 387 1848 882
mp 391 1841 1849
mp 1822 1838 1850
= 1245 353
spec 358 51 882
= 1 353
refl 353
law 1855
subst 1854 353 1245 1391 1856
mp 1852 1853 1857
intro 1858
mp 360 1851 1859
intro 1860
mp 828 882 1861
mp 393 882 882
intro 1863
intro 1864
mp 395 1842 1865
intro 1866
dne 1867
imp 1822 391
spec 440 353 882
spec 1869 1 1870
+ 111 843
= 1872 1815
imp 1873 83
all 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
+ 126 843
+ 17 365
= 1880 1881
imp 1882 83
all 1883
imp 1884 83
imp 1885 83
all 1886
imp 1887 83
spec 1782 1 882
mp 377 1889 882
+ 111 365
= 1814 1891
imp 1892 83
all 1893
imp 1894 83
imp 1895 83
all 1896
imp 1897 83
= 1872 1881
imp 1899 83
all 1900
imp 1901 83
imp 1902 83
all 1903
imp 1904 83
imp 1905 1898
all 1906
spec 464 353 882
spec 1907 1 1908
spec 1906 5 1909
+ 126 365
= 1814 1911
imp 1912 83
all 1913
imp 1914 83
imp 1915 83
all 1916
imp 1917 83
imp 937 1918
+ 471 309
= 426 1920
imp 1921 83
all 1922
imp 1923 83
imp 1924 83
all 1925
imp 1926 83
imp 818 1927
all 1928
spec 548 5 882
spec 1929 353 1930
spec 1919 1 1931
mp 377 1932 882
mp 1898 1910 1933
subst 1888 1 0 1890 1934
mp 1879 882 1935
intro 1936
gen 1937
mp 1764 1766 1938
intro 1939
dne 1940
mp 1822 1871 1941
mp 391 1868 1942
intro 1943
mp 829 1862 1944
intro 1945
gen 1946
mp 833 1813 1947
intro 1948
= 492 17
imp 1950 83
all 1951
imp 1952 83
= 168 126
imp 1954 83
all 1955
imp 1956 83
imp 274 103
imp 1957 1958
imp 651 1959
all 1960
spec 641 5 882
spec 1961 1 1962
spec 639 17 1963
+ 471 147
= 1965 538
imp 1966 83
all 1967
imp 1968 83
imp 1969 83
all 1970
imp 1971 83
+ 728 444
= 443 1973
imp 1974 83
all 1975
imp 1976 83
imp 1977 83
all 1978
imp 1979 83
+ 728 442
= 1981 445
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
all 1986
imp 1987 83
imp 1988 452
imp 1980 1989
+ 126 729
+ 111 731
= 1991 1992
imp 1993 83
all 1994
imp 1995 83
imp 1996 83
all 1997
imp 1998 83
+ 111 729
+ 17 731
= 2000 2001
imp 2002 83
all 2003
imp 2004 83
imp 2005 83
all 2006
imp 2007 83
= 1991 2001
imp 2009 83
all 2010
imp 2011 83
imp 2012 83
all 2013
imp 2014 83
imp 2008 2015
imp 1999 2016
all 2017
all 2018
spec 663 5 882
spec 2019 1 2020
spec 661 111 2021
spec 1990 17 2022
imp 264 1007
= 310 471
imp 2025 83
all 2026
imp 2027 83
imp 2028 83
imp 249 2029
imp 2030 83
imp 270 2031
imp 2032 83
imp 2024 2033
imp 2034 83
= 453 1973
imp 2036 83
all 2037
imp 2038 83
imp 2039 83
all 2040
imp 2041 83
imp 2035 2042
imp 265 1035
= 333 728
imp 2045 83
all 2046
imp 2047 83
imp 2048 83
imp 332 2049
imp 2050 83
imp 297 2051
imp 2052 83
imp 2044 2053
imp 2054 83
v n7
+ 2056 309
= 426 2057
imp 2058 83
all 2059
imp 2060 83
imp 2061 83
all 2062
imp 2063 83
imp 2055 2064
all 2065
spec 548 111 882
spec 2066 5 2067
spec 2043 1 2068
mp 818 2069 882
mp 1927 2023 2070
mp 1972 2071 882
mp 545 1964 2072
mp 815 882 882
intro 2074
intro 2075
mp 817 882 2076
intro 2077
dne 2078
= 215 227
imp 2080 83
all 2081
imp 2082 83
= 215 469
imp 2084 83
all 2085
imp 2086 83
= 470 5
imp 2088 83
all 2089
imp 2090 83
imp 2091 219
imp 2087 2092
imp 107 219
imp 297 2094
all 2095
spec 124 51 882
spec 2096 167 2097
spec 2093 5 2098
= 2 111
imp 2100 83
all 2101
imp 2102 83
imp 96 225
spec 174 0 882
spec 2104 17 2105
spec 96 17 882
mp 2103 2106 2107
mp 2083 2099 2108
mp 1953 2109 882
mp 297 2079 2110
mp 332 882 882
intro 2112
intro 2113
mp 813 2111 2114
intro 2115
dne 2116
mp 332 2073 2117
mp 1953 2118 882
intro 2119
gen 2120
intro 2121
intro 2122
gen 2123
gen 2124
gen 2125
mp 825 1949 2126
intro 2127
+ 126 147
= 2129 427
imp 2130 83
all 2131
imp 2132 83
imp 2133 83
all 2134
imp 2135 83
+ 0 444
= 453 2137
imp 2138 83
all 2139
imp 2140 83
imp 2141 83
all 2142
imp 2143 83
imp 2144 415
spec 440 5 882
spec 2145 17 2146
+ 471 442
= 2148 445
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
+ 17 562
= 2156 575
imp 2157 83
all 2158
imp 2159 83
imp 2160 83
all 2161
imp 2162 83
imp 651 2163
all 2164
spec 464 5 882
spec 2165 1 2166
spec 462 17 2167
+ 471 444
= 453 2169
imp 2170 83
all 2171
imp 2172 83
imp 2173 83
all 2174
imp 2175 83
imp 321 2176
imp 265 1007
= 333 471
imp 2179 83
all 2180
imp 2181 83
imp 2182 83
imp 332 2183
imp 2184 83
imp 297 2185
imp 2186 83
imp 2178 2187
imp 2188 83
+ 728 309
= 426 2190
imp 2191 83
all 2192
imp 2193 83
imp 2194 83
all 2195
imp 2196 83
imp 2189 2197
all 2198
spec 548 17 882
spec 2199 5 2200
spec 2177 1 2201
mp 344 2202 882
mp 545 2168 2203
subst 2155 1 0 882 2204
mp 2136 2147 2205
intro 2206
mp 789 882 2207
imp 264 190
= 310 0
imp 2210 83
all 2211
imp 2212 83
imp 2213 83
imp 249 2214
imp 2215 83
imp 270 2216
imp 2217 83
imp 2209 2218
imp 2219 83
imp 2220 83
all 2221
imp 781 83
all 2223
imp 2224 83
spec 348 0 882
spec 2225 5 2226
= 111 0
imp 2228 190
= 215 126
imp 2230 83
all 2231
imp 2232 83
+ 444 5
= 2234 0
imp 2235 83
all 2236
imp 2237 83
imp 2238 83
imp 274 2239
imp 2240 83
imp 2233 2241
imp 2242 83
imp 2229 2243
imp 2244 83
imp 2245 190
spec 783 17 882
spec 2246 1 2247
mp 2220 2248 882
= 2148 2137
imp 2250 83
all 2251
imp 2252 83
imp 2253 83
all 2254
imp 2255 83
imp 2256 103
imp 103 2256
imp 2258 83
imp 2257 2259
= 17 126
imp 2228 2261
= 492 126
imp 2263 83
all 2264
imp 2265 83
+ 444 111
= 2267 471
imp 2268 83
all 2269
imp 2270 83
imp 2271 83
imp 2266 2272
imp 2273 83
imp 2233 2274
imp 2275 83
imp 2262 2276
imp 2277 83
+ 728 562
+ 0 565
= 2279 2280
imp 2281 83
all 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 2287 513
imp 513 2287
imp 2289 83
imp 2288 2290
imp 2291 83
imp 2245 2292
imp 2278 2293
= 5 471
imp 692 2295
= 703 728
imp 2297 83
all 2298
imp 2299 83
imp 2300 83
imp 702 2301
imp 2302 83
imp 698 2303
imp 2304 83
imp 2296 2305
imp 2306 83
imp 692 190
= 716 0
imp 2309 83
all 2310
imp 2311 83
imp 2312 83
imp 506 2313
imp 2314 83
imp 698 2315
imp 2316 83
imp 2308 2317
imp 2318 83
+ 2056 729
+ 0 731
= 2320 2321
imp 2322 83
all 2323
imp 2324 83
imp 2325 83
all 2326
imp 2327 83
imp 2328 103
imp 103 2328
imp 2330 83
imp 2329 2331
imp 2332 83
imp 2319 2333
imp 2307 2334
all 2335
= 471 0
= 5 728
imp 2337 2338
= 215 728
imp 2340 83
all 2341
imp 2342 83
= 168 728
imp 2344 83
all 2345
imp 2346 83
+ 731 17
= 2348 2056
imp 2349 83
all 2350
imp 2351 83
imp 2352 83
imp 2347 2353
imp 2354 83
imp 2343 2355
imp 2356 83
imp 2339 2357
imp 2358 83
imp 2337 327
= 7 728
imp 2361 83
all 2362
imp 2363 83
+ 731 5
= 2365 111
imp 2366 83
all 2367
imp 2368 83
imp 2369 83
imp 2364 2370
imp 2371 83
imp 2343 2372
imp 2373 83
imp 2360 2374
imp 2375 83
v n8
* 2056 5
+ 2377 2378
* 2056 1
+ 126 2380
= 2379 2381
imp 2382 83
all 2383
imp 2384 83
imp 2385 83
all 2386
imp 2387 83
imp 2388 103
imp 103 2388
imp 2390 83
imp 2389 2391
imp 2392 83
imp 2376 2393
imp 2359 2394
all 2395
all 2396
= 728 0
imp 2398 693
= 215 2056
imp 2400 83
all 2401
imp 2402 83
= 168 2056
imp 2404 83
all 2405
imp 2406 83
+ 2380 17
= 2408 126
imp 2409 83
all 2410
imp 2411 83
imp 2412 83
imp 2407 2413
imp 2414 83
imp 2403 2415
imp 2416 83
imp 2399 2417
imp 2418 83
imp 2398 327
= 7 2056
imp 2421 83
all 2422
imp 2423 83
+ 2380 5
= 2425 111
imp 2426 83
all 2427
imp 2428 83
imp 2429 83
imp 2424 2430
imp 2431 83
imp 2403 2432
imp 2433 83
imp 2420 2434
imp 2435 83
* 2377 5
+ 471 2437
* 2377 1
+ 126 2439
= 2438 2440
imp 2441 83
all 2442
imp 2443 83
imp 2444 83
all 2445
imp 2446 83
imp 2447 103
imp 103 2447
imp 2449 83
imp 2448 2450
imp 2451 83
imp 2436 2452
imp 2419 2453
all 2454
all 2455
all 2456
spec 750 17 882
spec 2457 111 2458
spec 2397 0 2459
spec 2336 5 2460
spec 2294 1 2461
mp 764 2462 882
mp 2220 2463 882
mp 2257 882 882
intro 2465
intro 2466
mp 2260 2464 2467
intro 2468
dne 2469
= 309 126
imp 2471 83
all 2472
imp 2473 83
= 444 5
imp 2475 83
all 2476
imp 2477 83
= 2156 2280
imp 2479 83
all 2480
imp 2481 83
imp 2482 83
all 2483
imp 2484 83
imp 2478 2485
spec 594 17 882
spec 2486 111 2487
mp 2474 2488 882
mp 2256 2470 2489
subst 513 1 0 2249 2490
mp 265 882 2491
intro 2492
gen 2493
mp 2222 2227 2494
intro 2495
dne 2496
intro 2497
mp 790 2208 2498
intro 2499
intro 2500
gen 2501
gen 2502
gen 2503
mp 797 2128 2504
intro 2505
= 0 0
imp 265 2507
+ 70 0
= 2509 0
imp 2510 83
all 2511
imp 2512 83
imp 2513 83
imp 297 2514
imp 2515 83
imp 297 2516
imp 2517 83
imp 2508 2518
imp 2519 83
= 753 0
imp 2521 83
all 2522
imp 2523 83
imp 2524 83
imp 636 2525
imp 2526 83
imp 270 2527
imp 2528 83
imp 266 2529
imp 2530 83
imp 2220 103
imp 2531 2532
imp 2228 265
+ 444 17
= 2535 0
imp 2536 83
all 2537
imp 2538 83
imp 2539 83
imp 1957 2540
imp 2541 83
imp 2233 2542
imp 2543 83
imp 2534 2544
imp 2545 83
imp 2245 103
imp 2546 2547
all 2548
all 2533
all 2550
spec 769 0 882
spec 2551 5 2552
spec 2549 1 2553
spec 2533 0 2554
mp 781 2555 882
refl 0
law 2557
intro 2558
mp 2508 882 2559
mp 297 882 882
* 5 0
+ 2562 0
= 2563 0
spec 2511 0 882
* 17 0
+ 2566 0
= 2567 1
+ 0 0
add0 0
law 2570
+ 1 0
= 2567 2572
mul0 5
law 2574
refl 2563
law 2576
subst 2573 2562 0 2575 2577
subst 2568 2569 0 2571 2578
mp 2564 2565 2579
intro 2580
mp 2513 2561 2581
intro 2582
intro 2583
mp 2517 2560 2584
intro 2585
mp 2520 2556 2586
intro 2587
gen 2588
gen 2589
mp 784 2506 2590
intro 2591
imp 264 83
imp 2266 755
imp 2594 83
= 2535 471
imp 2596 83
all 2597
imp 2598 83
imp 2599 83
imp 1957 2600
imp 2601 83
= 111 17
imp 496 2597
imp 2604 83
imp 2603 83
imp 103 2606
= 470 471
imp 2608 83
all 2609
imp 2610 83
+ 442 111
= 2612 471
imp 2613 83
imp 2611 2614
imp 2615 83
+ 472 1
= 2617 728
imp 2618 83
all 2619
imp 2620 83
* 471 17
+ 2622 126
= 2623 728
imp 2624 83
imp 2621 2625
imp 2626 83
+ 562 1
= 2628 728
imp 2629 83
imp 2364 2630
imp 2631 83
= 126 1
imp 2633 83
imp 37 2634
imp 2635 83
imp 2632 2636
imp 2627 2637
s 728
+ 2639 1
= 2640 2056
imp 2641 83
all 2642
imp 2643 83
* 728 111
+ 2645 471
= 2646 2056
imp 2647 83
imp 2644 2648
imp 2649 83
+ 729 1
= 2651 2056
imp 2652 83
imp 2424 2653
imp 2654 83
= 471 1
imp 2656 83
imp 512 2657
imp 2658 83
imp 2655 2659
imp 2650 2660
all 2661
= 492 2377
imp 2663 83
all 2664
imp 2665 83
* 2056 126
+ 2667 17
= 2668 2377
imp 2669 83
imp 2666 2670
imp 2671 83
= 7 2377
imp 2673 83
all 2674
imp 2675 83
+ 2378 1
= 2677 2377
imp 2678 83
imp 2676 2679
imp 2680 83
= 126 5
imp 2682 514
imp 2683 83
imp 2681 2684
imp 2672 2685
all 2686
all 2687
v n9
= 492 2689
imp 2690 83
all 2691
imp 2692 83
* 2377 111
+ 2694 17
= 2695 2689
imp 2696 83
imp 2693 2697
imp 2698 83
= 7 2689
imp 2700 83
all 2701
imp 2702 83
+ 2437 1
= 2704 2689
imp 2705 83
imp 2703 2706
imp 2707 83
imp 2708 516
imp 2699 2709
all 2710
all 2711
all 2712
v n10
= 498 2714
imp 2715 83
imp 496 2716
imp 2717 83
= 507 2714
imp 2719 83
imp 506 2720
imp 2721 83
imp 2722 516
imp 2718 2723
all 2724
all 2725
all 2726
all 2727
spec 523 471 882
spec 2728 126 2729
spec 2713 5 2730
spec 2688 111 2731
spec 2662 1 2732
spec 2638 17 2733
mp 2616 2734 882
mp 2605 2735 882
mp 2603 882 882
intro 2737
intro 2738
mp 2607 2736 2739
intro 2740
dne 2741
intro 2742
mp 496 882 882
mp 2596 2744 882
intro 2745
mp 2605 2743 2746
mp 2603 882 2747
intro 2748
gen 2749
mp 2598 882 2750
intro 2751
dne 2752
intro 2753
mp 2599 882 882
intro 2755
intro 2756
mp 2601 882 2757
intro 2758
dne 2759
mp 2599 2754 2760
intro 2761
mp 1957 882 882
intro 2763
intro 2764
mp 2601 882 2765
intro 2766
dne 2767
mp 1957 2762 2768
intro 2769
= 5 126
imp 2228 2771
imp 2233 2602
imp 2773 83
imp 2772 2774
mp 2773 882 882
intro 2776
intro 2777
mp 2775 882 2778
intro 2779
dne 2780
= 0 111
imp 2782 83
= 2 126
imp 2784 83
all 2785
imp 2786 83
imp 1773 219
imp 96 2788
spec 209 0 882
spec 2789 111 2790
spec 96 111 882
mp 2787 2791 2792
subst 190 0 111 882 2558
mp 2228 882 2794
intro 2795
mp 2783 2793 2796
mp 2233 2781 2797
mp 2602 2770 2798
intro 2799
mp 2266 882 882
mp 754 2801 882
intro 2802
mp 2595 2800 2803
mp 37 882 2804
intro 2805
gen 2806
mp 756 882 2807
intro 2808
dne 2809
intro 2810
mp 757 882 882
intro 2812
intro 2813
mp 759 882 2814
intro 2815
dne 2816
mp 757 2811 2817
intro 2818
mp 636 882 882
intro 2820
intro 2821
mp 759 882 2822
intro 2823
dne 2824
mp 636 2819 2825
intro 2826
mp 761 882 882
intro 2828
intro 2829
mp 763 882 2830
intro 2831
dne 2832
= 0 17
imp 2834 83
spec 2789 17 2790
mp 2103 2836 2107
subst 190 0 17 882 2558
mp 264 882 2838
intro 2839
mp 2835 2837 2840
mp 270 2833 2841
mp 760 2827 2842
mp 103 882 2843
intro 2844
mp 308 882 882
intro 2846
intro 2847
mp 320 882 2848
intro 2849
dne 2850
mp 264 2851 882
subst 355 1 111 2852 1082
mp 752 882 882
intro 2854
intro 2855
mp 763 882 2856
intro 2857
dne 2858
mp 264 2859 882
subst 513 111 1 2853 2860
mp 103 882 2861
intro 2862
mp 2593 2845 2863
intro 2864
dne 2865
intro 2866
intro 2867
gen 2868
gen 2869
gen 2870
gen 2871
mp 770 2592 2872
intro 2873
imp 692 83
+ 126 2378
+ 17 2380
= 2876 2877
imp 2878 83
all 2879
imp 2880 83
imp 2881 83
all 2882
imp 2883 83
= 492 728
imp 2885 83
all 2886
imp 2887 83
imp 2364 513
imp 2888 2889
imp 2884 2890
+ 111 2437
+ 17 2439
= 2892 2893
imp 2894 83
all 2895
imp 2896 83
imp 2897 83
all 2898
imp 2899 83
imp 2424 103
imp 2407 2901
imp 2900 2902
all 2903
spec 641 126 882
spec 2904 5 2905
spec 2891 1 2906
= 730 2001
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
+ 471 731
= 2000 2915
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
all 2920
imp 2921 83
+ 728 2380
= 2876 2923
imp 2924 83
all 2925
imp 2926 83
imp 2927 83
all 2928
imp 2929 83
+ 728 2378
= 2931 2877
imp 2932 83
all 2933
imp 2934 83
imp 2935 83
all 2936
imp 2937 83
imp 2938 2884
imp 2930 2939
+ 111 2439
= 2438 2941
imp 2942 83
all 2943
imp 2944 83
imp 2945 83
all 2946
imp 2947 83
= 2438 2893
imp 2949 83
all 2950
imp 2951 83
imp 2952 83
all 2953
imp 2954 83
imp 2900 2955
imp 2948 2956
all 2957
* 2689 5
+ 126 2959
* 2689 1
+ 111 2961
= 2960 2962
imp 2963 83
all 2964
imp 2965 83
imp 2966 83
all 2967
imp 2968 83
+ 111 2959
+ 17 2961
= 2970 2971
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
= 2960 2971
imp 2979 83
all 2980
imp 2981 83
imp 2982 83
all 2983
imp 2984 83
imp 2978 2985
imp 2969 2986
all 2987
all 2988
spec 663 126 882
spec 2989 5 2990
spec 2958 111 2991
spec 2940 1 2992
imp 2337 1007
= 2365 471
imp 2995 83
all 2996
imp 2997 83
imp 2998 83
imp 2364 2999
imp 3000 83
imp 2343 3001
imp 3002 83
imp 2994 3003
imp 3004 83
+ 17 2378
= 3006 2923
imp 3007 83
all 3008
imp 3009 83
imp 3010 83
all 3011
imp 3012 83
imp 3005 3013
spec 2066 126 2067
spec 3014 5 3015
mp 714 3016 882
mp 2922 2993 3017
+ 471 2380
= 2931 3019
imp 3020 83
all 3021
imp 3022 83
imp 3023 83
all 3024
imp 3025 83
+ 471 2378
= 3027 2877
imp 3028 83
all 3029
imp 3030 83
imp 3031 83
all 3032
imp 3033 83
imp 3034 2938
imp 3026 3035
+ 2056 2437
= 3037 2941
imp 3038 83
all 3039
imp 3040 83
imp 3041 83
all 3042
imp 3043 83
= 3037 2893
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
all 3049
imp 3050 83
imp 2900 3051
imp 3044 3052
all 3053
spec 2989 111 2990
spec 3054 17 3055
spec 3036 1 3056
mp 739 3057 882
+ 17 729
= 3059 732
imp 3060 83
all 3061
imp 3062 83
imp 3063 83
all 3064
imp 3065 83
+ 111 2378
= 3067 2877
imp 3068 83
all 3069
imp 3070 83
imp 3071 83
all 3072
imp 3073 83
+ 111 2380
= 3006 3075
imp 3076 83
all 3077
imp 3078 83
imp 3079 83
all 3080
imp 3081 83
imp 3074 3082
+ 17 2437
= 3084 2941
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
imp 2900 3091
all 3092
spec 464 126 882
spec 3093 1 3094
spec 3083 17 3095
imp 2337 307
= 2365 126
imp 3098 83
all 3099
imp 3100 83
imp 3101 83
imp 2364 3102
imp 3103 83
imp 2343 3104
imp 3105 83
imp 3097 3106
imp 3107 83
= 3006 3019
imp 3109 83
all 3110
imp 3111 83
imp 3112 83
all 3113
imp 3114 83
imp 3108 3115
spec 2199 126 2200
spec 3116 1 3117
mp 727 3118 882
mp 3066 3096 3119
mp 2015 3058 3120
mp 2914 3018 3121
mp 2008 2907 3122
mp 711 882 882
intro 3124
intro 3125
mp 713 882 3126
intro 3127
dne 3128
= 0 126
imp 3130 83
= 2 471
imp 3132 83
all 3133
imp 3134 83
spec 2789 126 2790
spec 96 126 882
mp 3135 3136 3137
subst 190 0 126 882 2558
mp 692 882 3139
intro 3140
mp 3131 3138 3141
mp 698 3129 3142
mp 702 882 882
intro 3144
intro 3145
mp 709 3143 3146
intro 3147
dne 3148
mp 702 3123 3149
mp 724 882 882
intro 3151
intro 3152
mp 726 882 3153
intro 3154
dne 3155
mp 698 3156 3142
mp 506 882 882
intro 3158
intro 3159
mp 722 3157 3160
intro 3161
dne 3162
mp 506 3150 3163
mp 103 882 3164
intro 3165
mp 715 882 882
intro 3167
intro 3168
mp 726 882 3169
intro 3170
dne 3171
mp 692 3172 882
subst 355 1 17 3173 1082
+ 471 675
+ 126 48
= 3175 3176
imp 3177 83
all 3178
imp 3179 83
imp 3180 83
all 3181
imp 3182 83
imp 3183 2603
imp 2603 3183
imp 3185 83
imp 3184 3186
+ 728 675
= 3188 677
imp 3189 83
all 3190
imp 3191 83
imp 3192 83
all 3193
imp 3194 83
imp 3195 2633
imp 2633 3195
imp 3197 83
imp 3196 3198
imp 3199 83
spec 690 111 882
spec 3200 17 3201
mp 3184 882 882
intro 3203
intro 3204
mp 3187 3202 3205
intro 3206
dne 3207
+ 728 69
+ 471 70
= 3209 3210
imp 3211 83
all 3212
imp 3213 83
imp 3214 83
all 3215
imp 3216 83
subst 3217 126 0 882 882
mp 3183 3208 3218
subst 2633 17 1 3174 3219
mp 694 882 882
intro 3221
intro 3222
mp 713 882 3223
intro 3224
dne 3225
mp 692 3226 882
subst 513 111 1 3220 3227
mp 103 882 3228
intro 3229
mp 2875 3166 3230
intro 3231
dne 3232
intro 3233
mp 740 882 3234
= 2000 732
imp 3236 83
all 3237
imp 3238 83
imp 3239 83
all 3240
imp 3241 83
= 730 1992
imp 3243 83
all 3244
imp 3245 83
imp 3246 83
all 3247
imp 3248 83
= 2931 2381
imp 3250 83
all 3251
imp 3252 83
imp 3253 83
all 3254
imp 3255 83
imp 2884 2938
imp 3256 3257
spec 3054 5 3055
spec 3258 17 3259
= 3006 2381
imp 3261 83
all 3262
imp 3263 83
imp 3264 83
all 3265
imp 3266 83
imp 2884 3267
spec 3093 5 3094
spec 3268 111 3269
mp 2922 3270 3017
mp 3249 3260 3271
subst 327 5 1 882 1111
subst 3115 1 5 3273 3119
mp 3242 3272 3274
intro 3275
mp 741 3235 3276
intro 3277
intro 3278
intro 3279
gen 3280
gen 3281
gen 3282
gen 3283
gen 3284
mp 751 2874 3285
intro 3286
* 0 17
+ 126 3288
= 3289 1
= 676 1
add0 17
law 3292
= 676 112
spec 49 1 882
refl 677
law 3296
subst 3294 48 0 3295 3297
subst 3291 1356 17 3293 3298
subst 3290 677 17 3299 882
= 1 3289
+ 111 0
add0 111
law 3303
= 3289 127
spec 49 5 882
refl 676
law 3307
subst 3305 675 0 3306 3308
subst 3290 3302 111 3304 3309
subst 3301 676 111 3310 3308
subst 2633 676 17 3300 3311
mp 2603 882 3312
intro 3313
gen 3314
mp 680 882 3315
intro 3316
dne 3317
mp 37 882 3318
intro 3319
gen 3320
mp 683 882 3321
intro 3322
dne 3323
intro 3324
mp 685 882 3325
+ 126 675
= 3327 677
imp 3328 83
all 3329
imp 3330 83
imp 3331 83
all 3332
imp 3333 83
+ 17 675
= 3335 677
imp 3336 83
all 3337
imp 3338 83
imp 3339 83
all 3340
imp 3341 83
spec 673 0 882
spec 3342 5 3343
subst 3334 5 1 882 3344
intro 3345
mp 686 3326 3346
intro 3347
gen 3348
gen 3349
mp 691 3287 3350
intro 3351
+ 5 2566
+ 5 70
= 3353 3354
imp 3355 83
all 3356
imp 3357 83
spec 670 0 882
+ 1 2562
= 3360 3360
spec 3356 0 882
refl 3360
law 3363
mp 3361 3362 3364
intro 3365
mp 3358 3359 3366
intro 3367
gen 3368
gen 3369
mp 674 3352 3370
intro 3371
= 3027 2381
imp 3373 83
all 3374
imp 3375 83
imp 3376 83
all 3377
+ 471 2439
= 3037 3379
imp 3380 83
all 3381
imp 3382 83
imp 3383 83
all 3384
imp 3385 83
+ 2377 2959
+ 728 2961
= 3387 3388
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
all 3393
imp 3394 83
* 2377 132
+ 2056 3396
= 3397 3379
imp 3398 83
all 3399
imp 3400 83
spec 3393 134 882
* 2056 134
+ 728 3403
* 2056 25
+ 126 3405
= 3404 3406
spec 3399 25 882
= 3397 1
* 2056 111
+ 728 3410
+ 3411 2378
* 2377 126
+ 2056 3413
* 2377 17
+ 3414 3415
= 3416 1
* 2056 17
+ 471 3418
+ 3419 2378
+ 728 2694
+ 3421 3415
= 3422 1
+ 3027 3418
+ 728 3415
+ 3425 2694
= 3426 1
+ 2381 3418
+ 2438 2694
= 3429 1
* 1 2056
* 17 2056
+ 3432 126
+ 3431 3433
* 2377 134
+ 471 3435
= 1 3436
= 3436 1
+ 3431 3432
+ 126 3439
* 5 2377
* 111 2377
+ 3441 3442
+ 471 3443
= 3444 1
+ 126 3432
+ 3431 3446
+ 471 3442
+ 3441 3448
+ 3441 1
= 3449 3450
+ 471 1
+ 1 471
= 3452 3453
spec 15 126 882
spec 3454 3432 3455
refl 3447
law 3457
subst 3451 3446 3433 3456 3458
+ 471 3450
+ 3441 3452
= 3460 3461
+ 728 8
+ 728 1
+ 5 3464
= 3463 3465
all 3466
spec 34 126 882
spec 3467 3431 3468
spec 3462 3432 3469
subst 3445 3447 3434 3459 3470
= 3436 3452
= 3435 1
* 2056 42
* 2377 623
= 3475 1
+ 2380 3418
+ 2437 2694
= 3478 1
+ 3431 3418
+ 3441 2694
= 3481 3450
* 1 2377
= 2439 3483
spec 66 2056 882
spec 3484 17 3485
refl 3480
law 3487
subst 3482 3418 3432 3486 3488
+ 1 2694
= 3478 3490
spec 3484 1 3485
refl 3477
law 3493
subst 3491 2380 3431 3492 3494
subst 3479 3480 3439 3489 3495
* 2377 8
+ 2437 2439
= 3497 3498
* 2689 8
+ 2959 2961
= 3500 3501
all 3502
spec 74 2056 882
spec 3503 1 3504
spec 3499 17 3505
subst 3476 3477 3439 3496 3506
= 3435 2439
+ 1 111
= 112 3509
spec 15 17 882
spec 3510 1 3511
refl 3405
law 3513
subst 3508 25 42 3512 3514
subst 3473 3474 3439 3507 3515
refl 3406
law 3517
subst 3472 3405 3439 3516 3518
subst 3438 3440 3434 3471 3519
subst 3437 3406 3434 3520 3518
+ 3431 126
+ 3522 3432
+ 3441 471
+ 3524 3442
= 3525 1
+ 3524 1
= 3527 3461
* 17 2689
+ 3529 5
+ 3530 1
+ 3529 8
= 3531 3532
all 3533
spec 23 3431 882
spec 3534 126 3535
spec 3528 3432 3536
subst 3526 3447 3434 3459 3537
+ 3522 3418
+ 3524 2694
= 3540 3527
refl 3539
law 3542
subst 3541 3418 3432 3486 3543
= 3429 3490
= 2438 1
+ 126 3431
spec 3454 3431 3455
= 2438 3452
refl 2381
law 3550
subst 3549 2380 3431 3492 3551
subst 3546 3547 3522 3548 3552
refl 3428
law 3554
subst 3545 2381 3522 3553 3555
subst 3430 3539 3523 3544 3556
subst 3430 3523 3434 3538 3557
subst 3430 3434 3406 3521 3558
= 3426 3490
refl 3424
law 3561
subst 3560 3027 2381 882 3562
subst 3427 3428 3406 3559 3563
* 5 2056
+ 3432 471
+ 3565 3566
= 1 3426
+ 3565 471
+ 3569 3432
* 17 2377
+ 3571 728
+ 3572 3442
= 3573 1
+ 471 3432
+ 3565 3575
+ 728 3442
+ 3571 3577
+ 3571 1
= 3578 3579
+ 1 728
= 3464 3581
spec 15 471 882
spec 3582 3432 3583
refl 3576
law 3585
subst 3580 3575 3566 3584 3586
+ 3572 1
+ 3571 3464
= 3588 3589
* 111 2689
+ 3591 5
+ 3592 1
+ 3591 8
= 3593 3594
all 3595
spec 23 3565 882
spec 3596 471 3597
spec 3590 3432 3598
subst 3574 3576 3567 3587 3599
+ 3569 3418
+ 3572 2694
= 3602 3588
refl 3601
law 3604
subst 3603 3418 3432 3486 3605
= 3425 1
+ 471 3565
spec 3582 3565 3583
= 3425 3464
spec 3484 5 3485
refl 3027
law 3612
subst 3610 2378 3565 3611 3613
subst 3607 3608 3569 3609 3614
subst 3560 3027 3569 3615 3562
subst 3427 3601 3570 3606 3616
subst 3427 3570 3567 3600 3617
subst 3568 3424 3567 3618 3562
+ 3566 3565
+ 3442 728
+ 3621 3571
= 3622 1
+ 3432 3569
+ 3442 3579
+ 3442 1
+ 3571 3626
= 3625 3627
* 126 2689
+ 3629 8
+ 3629 1
+ 5 3631
= 3630 3632
all 3633
spec 34 3432 882
spec 3634 3565 3635
spec 3628 471 3636
+ 3432 3608
+ 728 3571
+ 3442 3639
= 3640 3626
refl 3638
law 3642
subst 3641 3608 3569 3609 3643
+ 3621 1
+ 3442 3464
= 3645 3646
+ 3629 5
+ 3648 1
= 3649 3630
all 3650
spec 23 3432 882
spec 3651 471 3652
spec 3647 3565 3653
subst 3623 3638 3624 3644 3654
subst 3623 3624 3567 3637 3655
+ 3566 2378
+ 3621 3415
= 3658 3645
refl 3657
law 3660
subst 3659 2378 3565 3611 3661
+ 1 3415
= 3422 3663
= 3421 1
= 3421 3464
refl 3419
law 3667
subst 3666 3418 3432 3486 3668
subst 3665 3575 3566 3584 3669
refl 3420
law 3671
subst 3664 3419 3566 3670 3672
subst 3423 3657 3620 3662 3673
subst 3423 3620 3567 3656 3674
subst 3423 3567 3424 3619 3675
subst 3423 3424 3406 3564 3676
= 3416 3663
refl 3412
law 3679
subst 3678 3411 3419 882 3680
subst 3417 3420 3406 3677 3681
* 111 2056
+ 3683 728
+ 3565 3684
= 1 3416
+ 3684 3565
* 126 2377
+ 3688 2056
+ 3689 3571
= 3690 1
+ 3565 728
+ 3683 3692
+ 3688 3579
+ 3688 1
+ 3571 3695
= 3694 3696
* 471 2689
+ 3698 8
+ 3698 1
+ 5 3700
= 3699 3701
all 3702
spec 34 3683 882
spec 3703 3565 3704
spec 3697 728 3705
+ 728 3565
+ 3683 3707
+ 2056 3571
+ 3688 3709
= 3710 3695
+ 2056 1
+ 1 2056
= 3712 3713
spec 15 728 882
spec 3714 3565 3715
refl 3708
law 3717
subst 3711 3707 3692 3716 3718
+ 3689 1
+ 3688 3712
= 3720 3721
+ 3698 5
+ 3723 1
= 3724 3699
all 3725
spec 23 3683 882
spec 3726 728 3727
spec 3722 3565 3728
subst 3691 3708 3693 3719 3729
subst 3691 3693 3685 3706 3730
+ 3684 2378
+ 3689 3415
= 3733 3720
refl 3732
law 3735
subst 3734 2378 3565 3611 3736
= 3414 1
+ 728 3683
spec 3714 3683 3715
= 3414 3712
spec 3484 111 3485
refl 3411
law 3743
subst 3741 3410 3683 3742 3744
subst 3738 3739 3684 3740 3745
subst 3678 3411 3684 3746 3680
subst 3417 3732 3687 3737 3747
subst 3417 3687 3685 3731 3748
subst 3686 3412 3685 3749 3680
+ 3565 3683
+ 728 3751
+ 3571 3688
+ 2056 3753
= 3754 1
+ 3565 3739
+ 2056 3688
+ 3571 3757
= 3758 3579
refl 3756
law 3760
subst 3759 3739 3684 3740 3761
+ 2056 3579
+ 3571 3712
= 3763 3764
+ 2377 8
+ 2377 1
+ 5 3767
= 3766 3768
all 3769
spec 34 728 882
spec 3770 3565 3771
spec 3765 3683 3772
subst 3755 3756 3685 3762 3773
= 3397 3712
= 3396 1
* 2056 623
* 2377 561
= 3778 1
+ 2378 3410
+ 3415 3413
= 3781 1
+ 3565 3410
+ 3571 3413
= 3784 3579
refl 3783
law 3786
subst 3785 3410 3683 3742 3787
+ 1 3413
= 3781 3789
refl 3780
law 3791
subst 3790 2378 3565 3611 3792
subst 3782 3783 3751 3788 3793
* 2377 25
+ 3415 2439
= 3795 3796
spec 3503 5 3504
spec 3797 111 3798
subst 3779 3780 3751 3794 3799
= 3396 2439
+ 1 126
= 127 3802
spec 15 111 882
spec 3803 5 3804
refl 3403
law 3806
subst 3801 134 623 3805 3807
subst 3776 3777 3751 3800 3808
refl 3404
law 3810
subst 3775 3403 3751 3809 3811
subst 3409 3752 3685 3774 3812
subst 3409 3685 3412 3750 3813
subst 3409 3412 3406 3682 3814
mp 3407 3408 3815
intro 3816
mp 3401 3402 3817
intro 3818
mp 3395 882 3819
intro 3820
gen 3821
mp 3375 882 3822
intro 3823
dne 3824
mp 3386 882 3825
intro 3826
gen 3827
mp 3378 882 3828
intro 3829
dne 3830
mp 3256 882 3831
intro 3832
gen 3833
mp 578 882 3834
intro 3835
dne 3836
mp 3249 882 3837
intro 3838
gen 3839
mp 581 882 3840
intro 3841
dne 3842
intro 3843
intro 3844
gen 3845
gen 3846
gen 3847
gen 3848
mp 664 3372 3849
intro 3850
= 8 111
imp 3852 83
all 3853
imp 3854 83
imp 3855 513
imp 120 3856
spec 213 5 882
spec 3857 1 3858
+ 5 126
= 492 3860
imp 3861 83
all 3862
imp 3863 83
imp 3864 120
imp 658 3865
+ 5 471
= 168 3867
imp 3868 83
all 3869
imp 3870 83
imp 3871 107
imp 2008 3872
all 3873
spec 631 17 882
spec 3874 5 3875
spec 3866 1 3876
mp 452 3877 882
= 112 623
imp 3879 83
all 3880
imp 3881 83
= 127 5
imp 3883 83
all 3884
imp 3885 83
imp 3886 1533
imp 2266 3887
= 470 17
imp 3889 83
all 3890
imp 3891 83
imp 107 2091
imp 3892 3893
all 3894
spec 124 6 882
spec 3895 17 3896
spec 3888 42 3897
mp 636 3898 882
spec 3880 1 882
mp 1348 3900 3512
intro 3901
mp 3882 3899 3902
mp 627 3878 3903
mp 107 3859 3904
= 7 564
imp 3906 83
all 3907
imp 3908 83
= 168 3860
imp 3910 83
all 3911
imp 3912 83
imp 3913 107
imp 651 3914
spec 3874 1 3875
spec 3915 5 3916
+ 126 565
= 2156 3918
imp 3919 83
all 3920
imp 3921 83
imp 3922 83
all 3923
imp 3924 83
imp 658 3925
= 3059 1992
imp 3927 83
all 3928
imp 3929 83
imp 3930 83
all 3931
imp 3932 83
imp 2008 3933
all 3934
spec 464 17 882
spec 3935 5 3936
spec 3926 1 3937
mp 452 3938 882
mp 461 3917 3939
= 112 564
imp 3941 83
all 3942
imp 3943 83
imp 3886 185
imp 1957 3945
+ 5 17
imp 107 1533
imp 1953 3948
all 3949
spec 124 192 882
spec 3950 17 3951
spec 3946 3947 3952
mp 249 3953 882
= 18 3947
spec 3942 5 882
spec 3510 5 3511
mp 3955 3956 3957
intro 3958
mp 3944 3954 3959
mp 3909 3940 3960
mp 203 3905 3961
intro 3962
intro 3963
intro 3964
gen 3965
gen 3966
gen 3967
mp 642 3851 3968
intro 3969
= 168 17
imp 3971 83
all 3972
imp 3973 83
spec 180 5 882
+ 623 1
= 3976 17
imp 3977 83
all 3978
imp 3979 83
= 492 561
imp 3981 83
all 3982
imp 3983 83
+ 561 1
= 3985 5
imp 3986 83
all 3987
imp 3988 83
imp 3989 1533
imp 3984 3990
spec 3895 42 3896
spec 3991 5 3992
mp 627 3993 882
imp 185 3989
imp 651 3995
+ 17 471
+ 3997 1
= 3998 5
imp 3999 83
all 4000
imp 4001 83
imp 185 4002
imp 2008 4003
all 4004
spec 621 17 882
spec 4005 1 4006
spec 3996 5 4007
mp 461 4008 3939
imp 120 83
imp 4010 249
spec 467 5 882
spec 4011 1 4012
mp 199 4013 882
mp 332 4009 4014
mp 3980 3994 4015
mp 3974 3975 4016
intro 4017
dne 4018
intro 4019
intro 4020
gen 4021
gen 4022
gen 4023
mp 632 3970 4024
intro 4025
= 25 167
imp 4027 83
all 4028
imp 4029 83
= 112 227
imp 4031 83
all 4032
imp 4033 83
imp 1533 120
imp 4034 4035
= 127 17
imp 4037 83
all 4038
imp 4039 83
imp 107 3886
imp 4040 4041
all 4042
spec 124 5 882
spec 4043 6 4044
spec 4036 1 4045
spec 101 5 882
mp 4030 4046 4047
mp 185 4048 882
+ 111 126
+ 4050 1
= 4051 17
imp 4052 83
all 4053
imp 4054 83
= 158 17
imp 4056 83
all 4057
imp 4058 83
= 4051 134
imp 4060 83
all 4061
imp 4062 83
+ 126 471
+ 4064 1
= 4065 132
imp 4066 83
all 4067
imp 4068 83
= 133 5
imp 4070 83
all 4071
imp 4072 83
= 4065 5
imp 4074 83
all 4075
imp 4076 83
imp 4073 4077
imp 4069 4078
+ 471 728
+ 4080 1
= 4081 17
imp 4082 83
all 4083
imp 4084 83
= 4081 5
imp 4086 83
all 4087
imp 4088 83
imp 107 4089
imp 4085 4090
all 4091
spec 124 564 882
spec 4092 25 4093
spec 4079 5 4094
= 112 111
imp 4096 83
all 4097
imp 4098 83
= 127 126
imp 4100 83
all 4101
imp 4102 83
= 3452 5
imp 4104 83
all 4105
imp 4106 83
+ 126 5
= 4065 4108
imp 4109 83
all 4110
imp 4111 83
imp 4107 4112
imp 4103 4113
= 3452 471
imp 4115 83
all 4116
imp 4117 83
+ 471 17
+ 4119 1
+ 471 5
= 4120 4121
imp 4122 83
all 4123
imp 4124 83
imp 107 4125
imp 4118 4126
all 4127
= 3464 111
imp 4129 83
all 4130
imp 4131 83
+ 728 17
+ 4133 1
= 4134 134
imp 4135 83
all 4136
imp 4137 83
imp 107 4138
imp 4132 4139
all 4140
all 4141
spec 143 17 882
spec 4142 17 4143
spec 4128 111 4144
spec 4114 1 4145
spec 91 17 882
mp 4099 4146 4147
= 565 5
imp 4149 83
all 4150
imp 4151 83
imp 191 4107
imp 4152 4153
spec 559 111 882
spec 4154 1 4155
+ 132 565
= 574 4157
imp 4158 83
all 4159
imp 4160 83
imp 4161 83
all 4162
imp 4163 83
imp 4164 2478
imp 2478 4164
imp 4166 83
imp 4165 4167
+ 4119 731
= 730 4169
imp 4170 83
all 4171
imp 4172 83
imp 4173 83
all 4174
imp 4175 83
imp 4176 4152
imp 4152 4176
imp 4178 83
imp 4177 4179
imp 4180 83
+ 596 2380
= 3067 4182
imp 4183 83
all 4184
imp 4185 83
imp 4186 83
all 4187
imp 4188 83
= 731 5
imp 4190 83
all 4191
imp 4192 83
imp 4189 4193
imp 4193 4189
imp 4195 83
imp 4194 4196
imp 4197 83
all 4198
spec 611 111 882
spec 4199 17 4200
spec 4181 1 4201
mp 4165 882 882
intro 4203
intro 4204
mp 4168 4202 4205
intro 4206
dne 4207
= 1 134
refl 25
law 4210
subst 4209 25 5 882 4211
subst 2914 5 25 4212 882
mp 4164 4208 4213
mp 2478 4156 4214
mp 191 4215 882
mp 3886 4148 4216
mp 4063 4095 4217
= 134 1
imp 4219 4073
spec 109 25 882
spec 4220 5 4221
mp 104 4222 882
mp 4059 4218 4223
intro 4224
= 111 1
imp 4226 83
imp 2091 4227
spec 188 17 882
spec 4228 5 4229
mp 1953 4230 882
= 3302 1
= 3302 112
subst 355 1 0 882 1082
refl 1356
law 4235
subst 4233 0 1 4234 4236
subst 4232 25 5 882 4237
= 1 3302
subst 4239 1356 17 3293 4236
subst 4226 1356 5 4238 4240
mp 37 4231 4241
intro 4242
mp 191 4225 4243
mp 4055 882 4244
intro 4245
gen 4246
mp 106 4049 4247
intro 4248
dne 4249
intro 4250
intro 4251
gen 4252
gen 4253
gen 4254
mp 622 4026 4255
intro 4256
imp 2485 2478
spec 440 17 882
spec 4258 1 4259
+ 596 442
+ 3302 444
= 4261 4262
imp 4263 83
all 4264
imp 4265 83
imp 4266 83
all 4267
imp 4268 83
+ 564 562
+ 1356 565
= 4270 4271
imp 4272 83
all 4273
imp 4274 83
imp 4275 83
all 4276
imp 4277 83
= 643 2280
imp 4279 83
all 4280
imp 4281 83
imp 4282 83
all 4283
imp 4284 83
imp 4278 4285
+ 561 729
+ 564 731
= 4287 4288
imp 4289 83
all 4290
imp 4291 83
imp 4292 83
all 4293
imp 4294 83
imp 4295 1999
all 4296
+ 561 2378
+ 564 2380
= 4298 4299
imp 4300 83
all 4301
imp 4302 83
imp 4303 83
all 4304
imp 4305 83
= 2876 3075
imp 4307 83
all 4308
imp 4309 83
imp 4310 83
all 4311
imp 4312 83
imp 4306 4313
all 4314
all 4315
spec 586 17 882
spec 4316 1 4317
spec 4297 0 4318
spec 4286 5 4319
+ 126 111
+ 4321 562
= 4322 644
imp 4323 83
all 4324
imp 4325 83
imp 4326 83
all 4327
imp 4328 83
= 1 1356
refl 1354
law 4331
subst 4330 1354 5 1360 4332
spec 3926 8 3937
mp 604 4334 882
subst 3925 8 8 895 4335
subst 4329 5 1354 4333 4336
mp 4269 4320 4337
mp 2144 4260 4338
intro 4339
mp 605 882 4340
= 4261 454
imp 4342 83
all 4343
imp 4344 83
imp 4345 83
all 4346
imp 4347 83
+ 4321 565
= 2156 4349
imp 4350 83
all 4351
imp 4352 83
imp 4353 83
all 4354
imp 4355 83
imp 4329 4356
spec 3935 8 3936
spec 4357 5 4358
+ 126 0
+ 4360 565
= 2156 4361
imp 4362 83
all 4363
imp 4364 83
imp 4365 83
all 4366
imp 4367 83
imp 4285 4278
imp 1999 4295
all 4370
imp 4313 4306
all 4372
all 4373
spec 591 17 882
spec 4374 1 4375
spec 4371 0 4376
spec 4369 5 4377
spec 2486 1 2487
mp 415 4379 882
mp 2144 4378 4380
subst 4368 8 8 895 4381
subst 4329 1354 5 1360 4382
mp 4348 4359 4383
intro 4384
mp 606 4341 4385
intro 4386
gen 4387
gen 4388
gen 4389
mp 612 4257 4390
intro 4391
= 443 2137
imp 4393 83
all 4394
imp 4395 83
imp 4396 83
all 4397
imp 4398 83
* 111 0
+ 17 4400
= 4401 427
imp 4402 83
all 4403
imp 4404 83
spec 4397 0 882
= 3353 1824
spec 4403 1 882
= 4401 1
= 147 1
+ 0 147
= 1 4411
= 4411 1
+ 0 1475
spec 3 1475 882
= 4411 2
* 1 111
= 309 4417
spec 66 17 882
spec 4418 1 4419
refl 1824
law 4421
subst 4416 70 1475 4420 4422
subst 4413 4414 1475 4415 4423
subst 4412 1824 1475 4424 4422
subst 4410 1475 1824 4425 4420
= 1 147
refl 70
law 4428
subst 4427 70 5 882 4429
subst 513 70 1824 4426 4430
= 4401 25
mul0 17
law 4433
refl 3353
law 4435
subst 4432 2566 0 4434 4436
subst 4409 1354 5 1360 4437
subst 4409 5 1824 4431 4438
mp 4407 4408 4439
intro 4440
mp 4405 4406 4441
intro 4442
mp 4399 882 4443
intro 4444
gen 4445
mp 437 882 4446
intro 4447
dne 4448
intro 4449
gen 4450
gen 4451
mp 595 4392 4452
intro 4453
+ 111 471
+ 4455 729
+ 4050 731
= 4456 4457
imp 4458 83
all 4459
imp 4460 83
imp 4461 83
all 4462
imp 4463 83
+ 126 728
+ 4465 2378
+ 4064 2380
= 4466 4467
imp 4468 83
all 4469
imp 4470 83
imp 4471 83
all 4472
imp 4473 83
* 728 17
+ 4455 4475
= 4476 4457
imp 4477 83
all 4478
imp 4479 83
spec 4472 5 882
spec 4478 1 882
= 4476 1
+ 17 574
+ 471 4475
+ 111 4485
= 4486 1
+ 17 575
+ 111 1991
= 4489 1
* 1 471
+ 4491 564
+ 4050 729
= 1 4493
= 4493 1
+ 564 4491
* 5 728
+ 4050 4497
= 4498 1
+ 4491 111
+ 17 4500
+ 4497 1
+ 111 4502
+ 4497 112
= 4503 4504
+ 126 8
+ 5 127
= 4506 4507
all 4508
spec 34 17 882
spec 4509 4491 4510
spec 4505 111 4511
+ 111 4491
+ 17 4513
+ 126 4497
+ 111 4515
= 4516 112
spec 3803 4491 3804
refl 4514
law 4519
subst 4517 4513 4500 4518 4520
+ 111 127
= 4051 4522
+ 4108 1
= 4524 4506
all 4525
spec 23 17 882
spec 4526 111 4527
spec 4523 4491 4528
subst 4499 4514 4501 4521 4529
subst 4499 4501 4492 4512 4530
= 4493 4051
* 1 728
= 731 4533
spec 66 471 882
spec 4534 1 4535
refl 566
law 4537
subst 4532 565 4491 4536 4538
subst 4495 4496 4492 4531 4539
subst 4494 566 4492 4540 4538
= 4489 112
= 1991 1
= 1991 127
refl 575
law 4545
subst 4544 565 4491 4536 4546
subst 4543 4513 4500 4518 4547
refl 4488
law 4549
subst 4542 575 4500 4548 4550
subst 4490 4501 4492 4512 4551
subst 4490 4492 566 4541 4552
= 4486 112
refl 4484
law 4555
subst 4554 574 575 882 4556
subst 4487 4488 566 4553 4557
* 5 471
+ 4559 561
= 1 4486
+ 4559 126
+ 17 4562
* 17 728
+ 4564 1
+ 111 4565
+ 4564 112
= 4566 4567
spec 4509 4559 4510
spec 4568 126 4569
= 4485 1
+ 126 4559
spec 3454 4559 3455
= 4485 3452
spec 4534 5 4535
refl 574
law 4576
subst 4574 562 4559 4575 4577
subst 4571 4572 4562 4573 4578
subst 4554 574 4562 4579 4556
subst 4487 4563 4560 4570 4580
subst 4561 4484 4560 4581 4556
+ 561 4559
+ 4455 4564
= 4584 1
+ 17 4572
+ 471 4564
+ 111 4587
= 4588 112
refl 4586
law 4590
subst 4589 4572 4562 4573 4591
+ 4455 1
+ 111 3452
= 4593 4594
spec 4526 126 4527
spec 4595 4559 4596
subst 4585 4586 4563 4592 4597
subst 4585 4563 4560 4570 4598
= 4476 4593
refl 563
law 4601
subst 4600 562 4559 4575 4602
subst 4483 4583 4560 4599 4603
subst 4483 4560 4484 4582 4604
subst 4483 4484 566 4558 4605
mp 567 4482 4606
intro 4607
mp 4480 4481 4608
intro 4609
mp 4474 882 4610
intro 4611
gen 4612
mp 578 882 4613
intro 4614
dne 4615
mp 4464 882 4616
intro 4617
gen 4618
mp 581 882 4619
intro 4620
dne 4621
intro 4622
gen 4623
gen 4624
gen 4625
gen 4626
mp 592 4454 4627
intro 4628
= 4485 732
imp 4630 83
all 4631
imp 4632 83
spec 3024 5 882
spec 4631 1 882
= 4484 4488
+ 1 4485
+ 1 1991
= 4637 4638
= 4485 1991
imp 4639 4640
+ 1 3411
= 4642 13
= 3411 5
imp 4643 4644
all 4645
spec 46 574 882
spec 4646 575 4647
spec 4641 17 4648
= 1 4489
subst 4650 4488 4492 4552 4550
subst 4495 4492 4488 4651 4540
subst 4483 566 4488 4652 882
= 1 4476
subst 4654 563 4560 4604 4602
subst 4487 4560 563 4655 4581
subst 4487 563 4488 4653 4656
mp 4636 4649 4657
mp 576 4635 4658
intro 4659
mp 4633 4634 4660
intro 4661
mp 3026 882 4662
intro 4663
gen 4664
mp 569 882 4665
intro 4666
dne 4667
mp 739 882 4668
intro 4669
gen 4670
mp 572 882 4671
intro 4672
dne 4673
intro 4674
gen 4675
gen 4676
gen 4677
gen 4678
mp 587 4629 4679
intro 4680
+ 147 1
= 4682 17
imp 4683 83
all 4684
imp 4685 83
= 112 147
imp 4687 83
all 4688
imp 4689 83
= 127 145
imp 4691 83
all 4692
imp 4693 83
= 146 5
imp 4695 83
all 4696
imp 4697 83
imp 4698 3886
imp 4694 4699
= 3452 17
imp 4701 83
all 4702
imp 4703 83
imp 107 4107
imp 4704 4705
all 4706
spec 124 17 882
spec 4707 70 4708
spec 4700 5 4709
= 127 442
imp 4711 83
all 4712
imp 4713 83
imp 219 4714
spec 555 17 882
spec 4715 1 4716
spec 2789 1 2790
spec 96 1 882
mp 96 4718 4719
subst 190 0 1 882 2558
mp 190 882 4721
intro 4722
mp 1773 4720 4723
mp 219 4717 4724
mp 4690 4710 4725
imp 4410 4698
spec 109 70 882
spec 4727 5 4728
mp 435 4729 882
mp 4686 4726 4730
intro 4731
= 147 309
subst 4733 1 0 882 4429
subst 4410 2566 0 4434 4734
subst 513 70 0 4735 4430
mp 265 882 4736
intro 4737
mp 191 4732 4738
mp 116 882 4739
intro 4740
gen 4741
mp 437 882 4742
intro 4743
dne 4744
intro 4745
intro 4746
gen 4747
gen 4748
mp 560 4681 4749
intro 4750
* 17 51
+ 4752 1
= 4753 69
imp 4754 83
all 4755
imp 4756 83
= 25 4752
imp 4758 83
all 4759
imp 4760 83
* 111 51
= 112 4762
imp 4763 83
all 4764
imp 4765 83
+ 4762 1
= 4767 5
imp 4768 83
all 4769
imp 4770 83
imp 4771 120
imp 4766 4772
* 5 51
spec 4043 4774 4044
spec 4773 59 4775
= 5 4774
imp 513 120
spec 109 5 882
spec 4778 4774 4779
= 1 4752
spec 53 5 882
refl 4774
law 4783
subst 4781 4774 5 4782 4784
mp 4777 4780 4785
mp 4761 4776 4786
= 25 17
imp 4788 83
all 4789
imp 4790 83
= 4767 147
imp 4792 83
all 4793
imp 4794 83
imp 219 4795
imp 4099 4796
= 146 442
imp 4798 83
all 4799
imp 4800 83
imp 107 4801
imp 4103 4802
all 4803
= 3452 111
imp 4805 83
all 4806
imp 4807 83
+ 2622 1
= 4809 147
imp 4810 83
all 4811
imp 4812 83
imp 107 4813
imp 4808 4814
all 4815
all 4816
spec 156 5 882
spec 4817 5 4818
spec 4804 51 4819
spec 4797 1 4820
spec 91 5 882
mp 4791 4821 4822
mp 219 4823 882
mp 4757 4787 4824
intro 4825
gen 4826
gen 4827
mp 556 4751 4828
intro 4829
= 4682 126
imp 4831 83
imp 274 4832
imp 4833 83
imp 4834 83
all 4835
imp 4836 83
imp 270 4837
imp 4838 83
imp 2209 4839
imp 4840 83
imp 4841 83
all 4842
imp 1048 83
imp 249 4844
imp 4845 83
imp 4846 83
all 4847
imp 4848 83
imp 297 4849
imp 4850 83
imp 293 4851
imp 4852 83
imp 4853 83
all 4854
imp 4855 83
spec 305 17 882
spec 4856 5 4857
= 443 2169
imp 4859 83
all 4860
imp 4861 83
imp 4862 83
all 4863
imp 4864 83
spec 4863 1 882
+ 111 2566
= 3354 4867
spec 540 0 882
= 426 1
+ 147 17
= 4871 1
+ 126 4400
= 1 4873
= 4873 1
= 4873 127
refl 4867
law 4877
subst 4876 2566 0 4434 4878
subst 4875 3302 111 3304 4879
subst 4874 4867 111 4880 4878
= 146 471
imp 4882 83
imp 506 4883
imp 4884 83
imp 4885 83
all 4886
imp 4887 83
imp 2233 4888
imp 4889 83
imp 2534 4890
imp 4891 83
imp 2228 1007
= 2234 471
imp 4894 83
all 4895
imp 4896 83
imp 4897 83
imp 274 4898
imp 4899 83
imp 2233 4900
imp 4901 83
imp 4893 4902
imp 4903 83
imp 4904 4831
imp 4892 4905
imp 692 265
= 4809 728
imp 4908 83
imp 2364 4909
imp 4910 83
imp 4911 83
all 4912
imp 4913 83
imp 698 4914
imp 4915 83
imp 4907 4916
imp 4917 83
imp 692 1035
= 716 728
imp 4920 83
all 4921
imp 4922 83
imp 4923 83
imp 506 4924
imp 4925 83
imp 698 4926
imp 4927 83
imp 4919 4928
imp 4929 83
imp 4930 508
imp 4918 4931
all 4932
= 276 2056
imp 4934 83
imp 274 4935
imp 4936 83
imp 4937 83
all 4938
imp 4939 83
imp 270 4940
imp 4941 83
imp 266 4942
imp 4943 83
= 1 728
imp 264 4945
= 310 2056
imp 4947 83
all 4948
imp 4949 83
imp 4950 83
imp 249 4951
imp 4952 83
imp 270 4953
imp 4954 83
imp 4946 4955
imp 4956 83
= 250 728
imp 4957 4958
imp 4944 4959
all 4960
all 4961
spec 536 111 882
spec 4962 17 4963
spec 4933 1 4964
spec 4906 5 4965
mp 4841 4966 882
mp 764 4967 882
subst 4872 111 4867 4881 4968
+ 1475 5
= 1 4871
= 4871 42
refl 333
law 4973
subst 4972 70 1475 4420 4974
subst 4971 333 4970 4975 4974
+ 5 1475
spec 1348 1475 1349
= 426 25
refl 3354
law 4980
subst 4979 70 1475 4420 4981
subst 4870 4977 4970 4978 4982
subst 4870 4970 333 4976 4983
subst 4870 333 4867 4969 4984
mp 4868 4869 4985
intro 4986
mp 542 4866 4987
intro 4988
mp 4865 882 4989
intro 4990
gen 4991
mp 4843 4858 4992
intro 4993
dne 4994
intro 4995
gen 4996
gen 4997
gen 4998
mp 549 4830 4999
intro 5000
imp 2228 264
+ 497 1
= 5003 471
imp 5004 83
imp 506 5005
imp 5006 83
imp 5007 83
all 5008
imp 5009 83
imp 2233 5010
imp 5011 83
imp 5002 5012
imp 5013 83
imp 4904 280
imp 5014 5015
imp 2233 5016
imp 4930 511
imp 4918 5018
imp 698 5019
all 5020
imp 4958 83
imp 249 5022
imp 5023 83
imp 4957 5024
imp 4944 5025
imp 270 5026
all 5027
all 5028
spec 530 111 882
spec 5029 17 5030
spec 5021 5 5031
spec 5017 1 5032
mp 270 5033 2841
mp 287 5034 882
mp 321 5035 882
mp 251 882 882
intro 5037
intro 5038
mp 253 5036 5039
intro 5040
dne 5041
mp 251 882 5042
intro 5043
+ 275 5
= 5045 1
spec 3 1 882
= 5045 13
= 275 1
= 275 1475
refl 69
law 5051
subst 5050 17 0 882 5052
subst 5049 675 0 3306 5053
refl 250
law 5055
subst 5048 69 0 5054 5056
subst 5046 2 1 5047 5057
subst 5046 1 111 2852 5058
mp 251 882 5059
intro 5060
mp 2593 5044 5061
intro 5062
dne 5063
intro 5064
intro 5065
gen 5066
gen 5067
gen 5068
gen 5069
mp 537 5001 5070
intro 5071
mp 284 882 882
intro 5073
intro 5074
mp 286 882 5075
intro 5076
dne 5077
mp 270 5078 882
= 5045 126
imp 5080 83
imp 1957 5081
imp 5082 83
* 471 126
+ 5084 1
= 5085 728
imp 5086 83
imp 2364 5087
imp 5088 83
= 5 17
imp 5090 83
imp 4226 5091
+ 497 5
= 5093 471
imp 5094 83
imp 702 5095
imp 5096 83
+ 5084 17
= 5098 728
imp 5099 83
imp 2888 5100
imp 5101 83
imp 2632 2684
imp 5102 5103
= 470 2056
imp 5105 83
all 5106
imp 5107 83
* 728 471
+ 5109 111
= 5110 2056
imp 5111 83
imp 5108 5112
imp 5113 83
= 471 5
imp 5115 4227
imp 5116 83
imp 2655 5117
imp 5114 5118
all 5119
* 2056 728
+ 5121 17
= 5122 2377
imp 5123 83
imp 2666 5124
imp 5125 83
= 728 5
imp 5127 514
imp 5128 83
imp 2681 5129
imp 5126 5130
all 5131
all 5132
spec 2713 111 2730
spec 5133 5 5134
spec 5120 1 5135
spec 5104 17 5136
mp 5097 5137 882
mp 2605 5138 882
mp 5090 882 882
intro 5140
intro 5141
mp 5092 5139 5142
intro 5143
dne 5144
subst 5089 5 17 5145 882
intro 5146
mp 2605 5147 2746
mp 502 882 5148
intro 5149
gen 5150
mp 2598 882 5151
intro 5152
dne 5153
intro 5154
mp 2599 5155 2760
intro 5156
mp 1957 5157 2768
intro 5158
mp 2233 2781 882
mp 2602 5159 5160
intro 5161
mp 277 882 882
intro 5163
intro 5164
mp 279 882 5165
intro 5166
dne 5167
mp 277 5162 5168
intro 5169
mp 274 882 882
intro 5171
intro 5172
mp 279 882 5173
intro 5174
dne 5175
mp 274 5170 5176
intro 5177
mp 280 5178 882
mp 5083 882 5179
intro 5180
gen 5181
mp 282 5079 5182
intro 5183
dne 5184
intro 5185
intro 5186
intro 5187
gen 5188
gen 5189
gen 5190
gen 5191
mp 531 5072 5192
intro 5193
= 471 192
imp 5195 83
all 5196
spec 220 126 882
spec 2093 126 2098
mp 2083 5199 2108
intro 2744
intro 5201
mp 501 882 5202
intro 5203
dne 5204
mp 496 5200 5205
mp 698 5198 5206
= 126 17
imp 512 83
imp 5208 5209
imp 5210 83
= 470 6
imp 5212 83
all 5213
imp 5214 83
* 192 126
+ 5216 111
= 5217 728
imp 5218 83
imp 5215 5219
imp 5220 83
* 192 17
+ 5222 5
= 5223 728
imp 5224 83
imp 172 5225
imp 5226 83
= 112 471
imp 5228 83
all 5229
imp 5230 83
= 3464 5
imp 5232 83
all 5233
imp 5234 83
= 8 728
imp 5236 83
all 5237
imp 5238 83
imp 5239 2656
imp 5235 5240
spec 213 126 882
spec 5241 17 5242
= 492 167
imp 5244 83
all 5245
imp 5246 83
* 6 111
+ 5248 17
= 5249 2056
+ 58 126
= 5251 2056
= 8 126
imp 5253 83
all 5254
imp 5255 83
imp 5252 5256
imp 5250 5257
imp 5247 5258
= 470 227
imp 5260 83
all 5261
imp 5262 83
* 167 5
+ 5264 111
= 5265 2377
* 167 1
+ 5267 471
= 5268 2377
imp 5269 203
imp 5266 5270
imp 5263 5271
all 5272
= 2617 469
imp 5274 83
all 5275
imp 5276 83
* 227 5
+ 5278 126
= 5279 2689
+ 232 17
= 5281 2689
imp 5282 203
imp 5280 5283
imp 5277 5284
all 5285
all 5286
= 478 2714
= 481 2714
imp 5289 203
imp 5288 5290
imp 476 5291
all 5292
all 5293
all 5294
v n11
= 478 5296
= 481 5296
imp 5298 203
imp 5297 5299
imp 476 5300
all 5301
all 5302
all 5303
all 5304
spec 490 728 882
spec 5305 1 5306
spec 5295 5 5307
spec 5287 111 5308
spec 5273 17 5309
spec 5259 126 5310
mp 172 5311 882
mp 5224 5312 882
mp 5218 5313 882
mp 4808 5243 5314
= 2617 167
imp 5316 83
all 5317
imp 5318 83
* 6 471
+ 5320 126
= 5321 2056
+ 58 17
= 5323 2056
imp 5324 5239
imp 5322 5325
imp 5319 5326
= 2640 227
imp 5328 83
all 5329
imp 5330 83
+ 5264 471
= 5332 2377
+ 5267 111
= 5334 2377
imp 5335 203
imp 5333 5336
imp 5331 5337
all 5338
s 2056
+ 5340 1
= 5341 469
imp 5342 83
all 5343
imp 5344 83
+ 5278 728
= 5346 2689
imp 5347 5283
imp 5345 5348
all 5349
all 5350
spec 5295 111 5307
spec 5351 5 5352
spec 5339 126 5353
spec 5327 17 5354
mp 5215 5355 882
mp 5218 5356 882
mp 5224 5357 882
mp 5231 5315 5358
mp 5208 882 5359
+ 5216 5
= 5217 5361
= 3802 42
imp 5363 5208
= 3453 13
imp 5365 5115
all 5366
spec 46 111 882
spec 5367 5 5368
spec 5364 5216 5369
= 5321 1
= 2056 1
= 5249 5323
refl 126
law 5374
subst 1035 126 17 5359 5375
refl 5223
law 5377
subst 5373 17 126 5376 5378
= 1 5249
subst 5380 5223 728 882 5378
subst 5372 5223 5361 5379 5381
subst 5371 728 5361 5382 882
mp 5362 5370 5383
mp 512 5360 5384
intro 5385
intro 5386
mp 5224 882 882
intro 5388
intro 5389
mp 5226 882 5390
intro 5391
dne 5392
mp 5224 5387 5393
intro 5394
mp 172 882 882
intro 5396
intro 5397
mp 5226 882 5398
intro 5399
dne 5400
mp 172 5395 5401
intro 5402
+ 4417 17
= 5404 2056
imp 5405 83
imp 1533 5406
imp 5407 83
subst 5408 471 192 882 882
mp 5227 5403 5409
intro 5410
mp 5218 882 882
intro 5412
intro 5413
mp 5220 882 5414
intro 5415
dne 5416
mp 5218 5411 5417
intro 5418
mp 5215 882 882
intro 5420
intro 5421
mp 5220 882 5422
intro 5423
dne 5424
mp 5215 5419 5425
intro 5426
= 2617 5
imp 5428 83
all 5429
imp 5430 83
+ 4491 126
= 5432 2056
imp 5433 83
imp 5431 5434
imp 5435 83
subst 5436 471 192 882 882
mp 5221 5427 5437
mp 5211 882 5438
intro 5439
gen 5440
mp 5197 5207 5441
intro 5442
dne 5443
intro 5444
intro 5445
gen 5446
gen 5447
gen 5448
gen 5449
gen 5450
gen 5451
mp 524 5194 5452
intro 5453
* 472 17
+ 5455 126
s 5456
+ 5457 1
= 5458 5456
imp 5459 83
all 5460
imp 5461 83
spec 180 478 882
* 472 5
+ 5464 111
+ 5465 1
= 5466 5456
imp 5467 83
all 5468
imp 5469 83
= 5458 5465
imp 5471 83
all 5472
imp 5473 83
* 2639 111
+ 5475 471
s 5476
+ 5477 1
* 2639 17
+ 5479 126
= 5478 5480
imp 5481 83
all 5482
imp 5483 83
+ 5480 1
= 5485 5
imp 5486 83
all 5487
imp 5488 83
= 5478 5
imp 5490 83
all 5491
imp 5492 83
imp 5489 5493
imp 5484 5494
* 5340 126
+ 5496 728
s 5497
+ 5498 1
= 5499 17
imp 5500 83
all 5501
imp 5502 83
= 5499 5
imp 5504 83
all 5505
imp 5506 83
imp 107 5507
imp 5503 5508
all 5509
s 478
spec 124 5511 882
spec 5510 481 5512
spec 5495 478 5513
+ 5455 472
+ 5515 1
= 5516 5465
imp 5517 83
all 5518
imp 5519 83
= 5458 5515
imp 5521 83
all 5522
imp 5523 83
+ 5475 2639
= 5478 5525
imp 5526 83
all 5527
imp 5528 83
+ 5525 1
= 5530 5
imp 5531 83
all 5532
imp 5533 83
imp 5534 5493
imp 5529 5535
+ 477 469
spec 5510 5537 5512
spec 5536 481 5538
+ 5455 469
+ 5540 1
= 5541 5515
imp 5542 83
all 5543
imp 5544 83
= 5458 5540
imp 5546 83
all 5547
imp 5548 83
+ 5475 472
= 5478 5550
imp 5551 83
all 5552
imp 5553 83
+ 5550 1
= 5555 5
imp 5556 83
all 5557
imp 5558 83
imp 5559 5493
imp 5554 5560
+ 477 227
spec 5510 5562 5512
spec 5561 5537 5563
= 5511 5562
= 5457 1
imp 5566 5493
spec 109 5511 882
spec 5567 5562 5568
= 1 5540
addS 477 111
law 5571
refl 5562
law 5573
subst 5570 5562 5511 5572 5574
mp 5565 5569 5575
mp 5549 5564 5576
+ 5455 1
= 5578 5455
imp 5579 83
all 5580
imp 5581 83
+ 5475 1
= 5583 5475
imp 5584 83
all 5585
imp 5586 83
+ 5475 5
= 5555 5588
imp 5589 83
all 5590
imp 5591 83
imp 5431 5592
imp 5587 5593
+ 5496 1
= 5595 5496
imp 5596 83
all 5597
imp 5598 83
+ 5496 17
+ 5600 1
+ 5496 5
= 5601 5602
imp 5603 83
all 5604
imp 5605 83
imp 107 5606
imp 5599 5607
all 5608
s 2377
* 5610 471
+ 5611 1
= 5612 111
imp 5613 83
all 5614
imp 5615 83
+ 5611 17
+ 5617 1
= 5618 134
imp 5619 83
all 5620
imp 5621 83
imp 107 5622
imp 5616 5623
all 5624
all 5625
spec 143 477 882
spec 5626 477 5627
spec 5609 227 5628
spec 5594 469 5629
spec 91 477 882
mp 5582 5630 5631
mp 476 5632 882
mp 5545 5577 5633
mp 5524 5539 5634
+ 5464 1
= 5636 5465
imp 5637 83
all 5638
imp 5639 83
= 5516 5464
imp 5641 83
all 5642
imp 5643 83
= 5530 5479
imp 5645 83
all 5646
imp 5647 83
+ 5479 1
= 5649 5
imp 5650 83
all 5651
imp 5652 83
imp 5653 5534
imp 5648 5654
+ 5496 5340
+ 5656 1
= 5657 17
imp 5658 83
all 5659
imp 5660 83
= 5657 5
imp 5662 83
all 5663
imp 5664 83
imp 107 5665
imp 5661 5666
all 5667
spec 124 5537 882
spec 5668 480 5669
spec 5655 481 5670
* 472 167
+ 5672 1
= 5673 5464
imp 5674 83
all 5675
imp 5676 83
= 5516 5672
imp 5678 83
all 5679
imp 5680 83
* 2639 227
= 5530 5682
imp 5683 83
all 5684
imp 5685 83
+ 5682 1
= 5687 5
imp 5688 83
all 5689
imp 5690 83
imp 5691 5534
imp 5686 5692
* 469 6
spec 5668 5694 5669
spec 5693 480 5695
= 5537 5694
= 5515 1
imp 5698 5534
spec 109 5537 882
spec 5699 5694 5700
= 1 5672
mulS 469 5
law 5703
refl 5694
law 5705
subst 5702 5694 5537 5704 5706
mp 5697 5701 5707
mp 5681 5696 5708
= 2617 472
imp 5710 83
all 5711
imp 5712 83
= 2640 2639
imp 5714 83
all 5715
imp 5716 83
* 2639 5
= 5687 5718
imp 5719 83
all 5720
imp 5721 83
imp 1533 5722
imp 5717 5723
= 5341 5340
imp 5725 83
all 5726
imp 5727 83
* 5340 17
+ 5729 1
* 5340 5
= 5730 5731
imp 5732 83
all 5733
imp 5734 83
imp 107 5735
imp 5728 5736
all 5737
+ 5610 1
= 5739 111
imp 5740 83
all 5741
imp 5742 83
* 5610 17
+ 5744 1
= 5745 147
imp 5746 83
all 5747
imp 5748 83
imp 107 5749
imp 5743 5750
all 5751
all 5752
spec 156 469 882
spec 5753 469 5754
spec 5738 6 5755
spec 5724 1 5756
spec 91 469 882
mp 5713 5757 5758
mp 185 5759 882
mp 5677 5709 5760
mp 5644 5671 5761
= 481 481
spec 5638 17 882
refl 481
law 5765
mp 5763 5764 5766
intro 5767
mp 5640 5762 5768
mp 5520 5635 5769
mp 5474 5514 5770
= 481 478
= 5465 1
imp 5773 5489
spec 109 481 882
spec 5774 478 5775
= 1 5456
refl 478
law 5778
subst 5777 478 471 882 5779
subst 5773 471 478 5780 882
mp 5772 5776 5781
mp 5470 5771 5782
mp 5462 5463 5783
intro 5784
mp 185 5785 1567
intro 5786
dne 5787
intro 5788
intro 5789
intro 5790
gen 5791
gen 5792
gen 5793
gen 5794
gen 5795
gen 5796
mp 491 5454 5797
intro 5798
imp 355 83
spec 209 1 882
spec 208 5 5801
imp 4010 3855
spec 205 5 882
spec 5803 1 5804
mp 199 5805 882
mp 203 5802 5806
spec 4778 1 4779
subst 355 1 5 882 1082
mp 103 5808 5809
mp 107 882 5810
intro 5811
mp 5800 5807 5812
intro 5813
gen 5814
gen 5815
mp 468 5799 5816
intro 5817
= 643 3918
imp 5819 83
all 5820
imp 5821 83
imp 5822 83
all 5823
imp 5824 83
= 1991 2915
imp 5826 83
all 5827
imp 5828 83
imp 5829 83
all 5830
imp 5831 83
spec 5830 1 882
= 445 443
spec 5820 5 882
+ 126 2622
= 1 5836
refl 443
law 5838
subst 5837 443 445 882 5839
mp 5834 5835 5840
intro 5841
mp 5822 5833 5842
intro 5843
mp 5832 882 5844
intro 5845
gen 5846
mp 448 882 5847
intro 5848
dne 5849
mp 5825 882 5850
intro 5851
gen 5852
mp 451 882 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
gen 5859
mp 465 5818 5860
intro 5861
= 444 111
imp 5863 83
all 5864
imp 5865 83
+ 111 145
= 444 5867
imp 5868 83
all 5869
imp 5870 83
= 444 145
imp 5872 83
all 5873
imp 5874 83
= 565 4108
imp 5876 83
all 5877
imp 5878 83
= 565 126
imp 5880 83
all 5881
imp 5882 83
imp 5879 5883
imp 4152 5884
= 731 18
imp 5886 83
all 5887
imp 5888 83
= 731 17
imp 5890 83
all 5891
imp 5892 83
imp 5889 5893
imp 4193 5894
all 5895
spec 424 111 882
spec 5896 17 5897
spec 5885 147 5898
= 147 147
spec 5873 5 882
refl 147
law 5902
mp 5900 5901 5903
intro 5904
mp 5875 5899 5905
= 309 426
spec 5869 1 882
= 442 1
= 1 5867
refl 426
law 5911
subst 5910 426 427 882 5912
+ 0 442
= 1 5914
= 5914 1
+ 0 4417
spec 3 4417 882
= 5914 2
* 1 126
= 444 5920
spec 66 111 882
spec 5921 1 5922
refl 427
law 5924
subst 5919 309 4417 5923 5925
subst 5916 5917 4417 5918 5926
subst 5915 427 4417 5927 5925
subst 5909 4417 427 5928 5923
subst 5909 427 426 5913 5929
mp 5907 5908 5930
intro 5931
mp 5871 5906 5932
mp 5866 882 5933
intro 5934
gen 5935
mp 430 882 5936
intro 5937
dne 5938
mp 407 882 5939
intro 5940
gen 5941
mp 433 882 5942
intro 5943
dne 5944
intro 5945
gen 5946
gen 5947
mp 441 5862 5948
intro 5949
= 309 3947
imp 5951 83
all 5952
imp 5953 83
= 444 17
imp 5955 83
all 5956
imp 5957 83
= 444 18
imp 5959 83
all 5960
imp 5961 83
imp 5962 2478
imp 5958 5963
= 565 17
imp 5965 83
all 5966
imp 5967 83
= 565 18
imp 5969 83
all 5970
imp 5971 83
imp 5972 4152
imp 5968 5973
all 5974
spec 419 17 882
spec 5975 1 5976
spec 5964 5 5977
mp 415 5978 882
spec 1348 1 1349
subst 2478 8 13 5980 882
mp 5954 5979 5981
intro 5982
intro 5983
gen 5984
gen 5985
gen 5986
mp 425 5950 5987
intro 5988
= 444 596
imp 5990 83
all 5991
= 565 111
imp 5993 83
all 5994
imp 5995 83
+ 4321 1
= 5997 126
imp 5998 83
all 5999
imp 6000 83
refl 17
law 6002
subst 307 17 0 882 6003
spec 86 126 882
subst 4193 0 17 6004 6005
intro 6006
= 112 0
imp 6008 83
all 6009
imp 6010 83
spec 402 17 882
+ 0 126
= 4051 6013
imp 6014 83
all 6015
imp 6016 83
+ 0 5
= 4524 6018
imp 6019 83
all 6020
imp 6021 83
= 127 0
imp 6023 83
all 6024
imp 6025 83
imp 6022 6026
+ 4121 1
= 6028 18
imp 6029 83
all 6030
imp 6031 83
imp 6032 4704
all 6033
spec 165 17 882
spec 6034 0 6035
spec 6027 111 6036
= 5997 6013
imp 6038 83
all 6039
imp 6040 83
= 4051 4321
imp 6042 83
all 6043
imp 6044 83
+ 471 126
= 4065 6046
imp 6047 83
all 6048
imp 6049 83
+ 6046 1
= 6051 5
imp 6052 83
all 6053
imp 6054 83
imp 6055 4077
imp 6050 6056
+ 0 111
spec 4092 596 4093
spec 6057 6058 6059
= 564 596
= 4050 1
imp 6062 4077
spec 109 564 882
spec 6063 596 6064
= 1 4321
spec 3803 17 3804
refl 596
law 6068
subst 6066 596 564 6067 6069
mp 6061 6065 6070
mp 6045 6060 6071
= 127 6013
imp 6073 83
all 6074
imp 6075 83
= 6051 471
imp 6077 83
all 6078
imp 6079 83
imp 4107 6055
imp 6080 6081
+ 728 471
+ 6083 1
= 6084 17
imp 6085 83
all 6086
imp 6087 83
= 6084 5
imp 6089 83
all 6090
imp 6091 83
imp 107 6092
imp 6088 6093
all 6094
spec 124 596 882
spec 6095 111 6096
spec 6082 6058 6097
mp 6001 6098 882
= 111 6058
imp 2633 4107
spec 109 111 882
spec 6101 6058 6102
= 1 6013
spec 3 111 882
refl 6058
law 6106
subst 6104 6058 111 6105 6107
mp 6100 6103 6108
mp 6076 6099 6109
mp 6041 6072 6110
mp 6017 6037 6111
mp 6011 6012 6112
mp 264 6007 6113
intro 6114
= 2628 126
imp 6116 83
all 6117
imp 6118 83
= 5997 562
imp 6120 83
all 6121
imp 6122 83
= 6051 4475
imp 6124 83
all 6125
imp 6126 83
+ 4475 1
= 6128 5
imp 6129 83
all 6130
imp 6131 83
imp 6132 6055
imp 6127 6133
spec 6095 444 6096
spec 6134 111 6135
= 596 444
= 4321 1
imp 6138 6055
spec 109 596 882
spec 6139 444 6140
= 1 562
refl 444
law 6143
subst 6142 444 596 882 6144
mp 6137 6141 6145
mp 6123 6136 6146
= 4809 126
imp 6148 83
all 6149
imp 6150 83
= 2628 2622
imp 6152 83
all 6153
imp 6154 83
= 6128 2645
imp 6156 83
all 6157
imp 6158 83
+ 2645 1
= 6160 5
imp 6161 83
all 6162
imp 6163 83
imp 6164 6132
imp 6159 6165
+ 3410 1
= 6167 17
imp 6168 83
all 6169
imp 6170 83
= 6167 5
imp 6172 83
all 6173
imp 6174 83
imp 107 6175
imp 6171 6176
all 6177
spec 124 444 882
spec 6178 442 6179
spec 6166 111 6180
= 3464 728
imp 6182 83
all 6183
imp 6184 83
= 6128 729
imp 6186 83
all 6187
imp 6188 83
imp 107 6189
imp 6185 6190
= 3712 2056
imp 6192 83
all 6193
imp 6194 83
+ 3418 1
= 6196 2378
imp 6197 83
all 6198
imp 6199 83
imp 107 6200
imp 6195 6201
all 6202
= 3767 111
imp 6204 83
all 6205
imp 6206 83
+ 3415 1
= 6208 147
imp 6209 83
all 6210
imp 6211 83
imp 107 6212
imp 6207 6213
all 6214
all 6215
spec 156 126 882
spec 6216 126 6217
spec 6203 1 6218
spec 6191 5 6219
spec 91 126 882
mp 4118 6220 6221
mp 203 6222 5806
mp 6155 6181 6223
= 442 111
= 2622 1
imp 6226 6164
spec 109 442 882
spec 6227 111 6228
mp 6225 6229 882
mp 6151 6224 6230
mp 6119 6147 6231
mp 6001 6115 6232
mp 5996 882 6233
intro 6234
= 731 126
imp 6236 83
all 6237
imp 6238 83
spec 6237 1 882
= 3918 4321
+ 1 729
= 6242 3802
= 729 126
imp 6243 6244
+ 1 3418
= 6246 13
= 3418 5
imp 6247 6248
all 6249
spec 46 565 882
spec 6250 111 6251
spec 6245 126 6252
= 730 1
+ 2622 565
+ 2645 729
= 6256 1
* 471 25
* 728 134
= 6259 1
= 6259 731
refl 6258
law 6262
subst 6261 25 5 882 6263
subst 6260 562 4321 882 6264
= 1 6259
* 728 112
+ 2645 731
= 6267 6268
* 2056 8
+ 2378 2380
= 6270 6271
all 6272
spec 74 471 882
spec 6273 17 6274
spec 6269 1 6275
subst 6266 6258 6255 6276 6263
subst 6257 6258 4321 6265 6277
= 730 6242
= 1 2645
refl 2622
law 6281
subst 6280 2622 126 882 6282
refl 3918
law 6284
subst 6279 126 2622 6283 6285
subst 6254 6255 4321 6278 6286
mp 6241 6253 6287
mp 5993 6240 6288
intro 6289
mp 6239 882 6290
intro 6291
gen 6292
mp 106 882 6293
intro 6294
dne 6295
mp 5996 882 6296
intro 6297
mp 199 6235 6298
intro 6299
dne 6300
mp 5996 882 6301
intro 6302
gen 6303
mp 5992 882 6304
intro 6305
dne 6306
mp 5958 882 6307
intro 6308
gen 6309
mp 406 882 6310
intro 6311
dne 6312
intro 6313
intro 6314
gen 6315
gen 6316
gen 6317
mp 420 5989 6318
intro 6319
spec 213 1 882
spec 212 0 6321
mp 401 6322 882
mp 96 6323 4719
intro 6324
gen 6325
mp 403 6320 6326
intro 6327
spec 1705 1 882
subst 327 5 383 882 1111
= 1456 1
= 1459 1
+ 1 55
= 1462 8
spec 56 1 882
refl 6333
law 6336
subst 6334 55 1 6335 6337
+ 1 1292
= 1459 6339
refl 1332
law 6341
subst 6340 55 1 6335 6342
subst 6332 6333 383 6338 6343
spec 1333 1 1339
subst 6331 1332 383 6344 6345
= 843 64
subst 6347 353 1245 1391 1650
subst 1570 1331 383 6346 6348
subst 1570 383 5 6330 6349
mp 388 6329 6350
intro 6351
mp 1707 882 6352
intro 6353
gen 6354
mp 386 882 6355
intro 6356
dne 6357
intro 6358
mp 392 882 6359
spec 1106 1 882
subst 1648 365 5 882 1650
subst 513 365 383 6349 6362
mp 384 6361 6363
intro 6364
mp 1108 882 6365
intro 6366
gen 6367
mp 390 882 6368
intro 6369
dne 6370
intro 6371
mp 393 6360 6372
intro 6373
gen 6374
mp 397 6328 6375
intro 6376
= 8 51
imp 6378 83
all 6379
imp 6380 83
spec 212 51 6321
spec 351 1 882
spec 350 51 6383
mp 374 882 882
intro 6385
intro 6386
mp 376 882 6387
intro 6388
dne 6389
spec 225 51 882
mp 360 6390 6391
mp 364 882 882
intro 6393
intro 6394
mp 372 6392 6395
intro 6396
dne 6397
mp 364 6384 6398
mp 6381 6382 6399
mp 219 6400 4724
intro 6401
intro 6402
gen 6403
gen 6404
mp 382 6377 6405
intro 6406
+ 1351 1
= 6408 1347
imp 6409 83
all 6410
imp 6411 83
= 4524 18
imp 6413 83
all 6414
imp 6415 83
imp 6416 4040
all 6417
spec 165 5 882
spec 6418 1 6419
spec 163 51 6420
= 168 1347
imp 6422 83
all 6423
imp 6424 83
= 6408 167
imp 6426 83
all 6427
imp 6428 83
+ 111 51
+ 6430 1
= 6431 227
imp 6432 83
all 6433
imp 6434 83
= 6431 5
imp 6436 83
all 6437
imp 6438 83
imp 1533 6439
imp 6435 6440
+ 126 51
+ 6442 1
= 6443 17
imp 6444 83
all 6445
imp 6446 83
= 6443 5
imp 6448 83
all 6449
imp 6450 83
imp 107 6451
imp 6447 6452
all 6453
spec 124 1347 882
spec 6454 6 6455
spec 6441 1453 6456
= 1347 6
imp 1353 6439
spec 109 1347 882
spec 6459 6 6460
= 1 167
refl 6
law 6463
subst 6462 6 1246 1370 6464
subst 1353 1246 6 6465 1350
mp 6458 6461 6466
mp 6429 6457 6467
= 7 1347
imp 6469 83
all 6470
imp 6471 83
imp 185 1533
imp 5247 6473
spec 3895 192 3896
spec 6474 1453 6475
mp 172 6476 882
= 192 1453
= 6 1
imp 6479 185
spec 109 192 882
spec 6480 1453 6481
= 1 1347
spec 15 1 882
spec 14 51 6484
refl 1453
law 6486
subst 6483 1453 215 6485 6487
= 1347 1
s 2572
= 1355 192
add0 1
law 6492
refl 6490
law 6494
subst 6491 2572 1 6493 6495
addS 1 0
law 6497
subst 6489 6490 192 6496 6498
subst 6483 1453 192 6499 6487
subst 6479 1453 215 6485 6500
subst 6479 215 1453 6488 6501
mp 6478 6482 6502
mp 6472 6477 6503
mp 6425 6468 6504
mp 6412 6421 6505
intro 6506
gen 6507
gen 6508
mp 352 6407 6509
intro 6510
= 250 126
imp 6512 83
imp 249 6513
imp 6514 83
imp 6515 83
all 6516
imp 6517 83
imp 6518 83
all 6519
imp 6520 83
imp 219 6521
spec 262 5 882
spec 6522 1 6523
mp 219 6524 4724
imp 321 83
all 6526
imp 6527 83
imp 4904 83
all 6529
imp 6530 83
spec 6529 1 882
imp 280 4904
imp 511 4930
all 6534
imp 5024 4957
all 6536
all 6537
spec 325 111 882
spec 6538 17 6539
spec 6535 5 6540
spec 6533 1 6541
mp 254 6542 882
mp 321 6532 6543
intro 6544
mp 6531 882 6545
intro 6546
gen 6547
mp 256 882 6548
intro 6549
dne 6550
mp 6528 882 6551
intro 6552
gen 6553
mp 259 6525 6554
intro 6555
dne 6556
mp 347 882 6557
intro 6558
= 5 5
imp 190 6560
+ 59 17
= 6562 17
imp 6563 83
all 6564
imp 6565 83
imp 6566 83
imp 185 6567
imp 6568 83
imp 219 6569
imp 6570 83
imp 6561 6571
imp 6572 83
spec 345 5 882
intro 1111
mp 6561 882 6575
spec 1774 1 1775
mp 219 6577 882
mp 1772 6578 4234
intro 6579
dne 6580
intro 6581
mp 6570 6576 6582
intro 6583
mp 6573 6574 6584
intro 6585
mp 347 882 6586
intro 6587
mp 191 6559 6588
intro 6589
dne 6590
gen 6591
gen 6592
mp 349 6511 6593
intro 6594
spec 1774 17 1775
= 215 167
imp 6597 83
all 6598
imp 6599 83
imp 185 219
imp 6600 6601
spec 2096 192 2097
spec 6602 17 6603
spec 2104 1 2105
mp 96 6605 4719
mp 225 6604 6606
mp 249 882 882
intro 6608
intro 6609
mp 253 882 6610
intro 6611
dne 6612
mp 249 6607 6613
mp 270 6596 6614
mp 2834 6615 6004
intro 6616
dne 6617
intro 6618
mp 308 882 6619
mp 249 882 6613
spec 312 5 882
mp 253 882 5039
intro 6623
dne 6624
mp 251 6622 6625
intro 6626
mp 314 6621 6627
intro 6628
intro 6629
mp 318 6620 6630
intro 6631
intro 6632
gen 6633
gen 6634
gen 6635
gen 6636
mp 326 6595 6637
intro 6638
imp 4843 83
imp 511 83
all 6641
imp 6642 83
imp 2233 6643
imp 6644 83
imp 2229 6645
imp 6646 83
imp 6647 83
all 6648
imp 6649 83
spec 6648 5 882
imp 280 5014
imp 511 4918
all 6653
imp 5024 4944
all 6655
all 6656
spec 291 111 882
spec 6657 17 6658
spec 6654 5 6659
spec 6652 1 6660
mp 254 6661 882
mp 287 6651 6662
intro 6663
mp 6650 882 6664
intro 6665
gen 6666
mp 256 882 6667
intro 6668
dne 6669
mp 6640 882 6670
intro 6671
gen 6672
mp 259 6525 6673
intro 6674
dne 6675
mp 304 882 6676
intro 6677
imp 190 2507
+ 2562 1
= 6680 17
imp 6681 83
imp 332 6682
imp 6683 83
imp 6684 83
all 6685
imp 6686 83
imp 219 6687
imp 6688 83
imp 6679 6689
imp 6690 83
spec 302 0 882
mp 6679 882 2559
mp 6688 6693 6582
intro 6694
mp 6691 6692 6695
intro 6696
mp 304 882 6697
intro 6698
mp 191 6678 6699
intro 6700
dne 6701
gen 6702
gen 6703
mp 306 6639 6704
intro 6705
mp 266 882 6619
spec 281 1 882
mp 254 6708 882
intro 6709
intro 6710
mp 284 6707 6711
intro 6712
intro 6713
gen 6714
gen 6715
gen 6716
gen 6717
mp 292 6706 6718
intro 6719
spec 220 1 882
mp 219 6721 882
imp 4837 83
all 6723
imp 6724 83
imp 4849 83
all 6726
imp 6727 83
subst 327 5 192 882 1111
= 7 167
imp 6730 83
all 6731
imp 6732 83
+ 5267 5
= 6734 126
imp 6735 83
all 6736
imp 6737 83
imp 6738 83
imp 6733 6739
imp 6740 83
imp 6741 83
all 6742
spec 244 1 882
spec 243 17 6744
= 7 469
imp 6746 83
all 6747
imp 6748 83
+ 5278 1
= 6750 471
imp 6751 83
imp 6749 6752
imp 6753 83
imp 6754 83
all 6755
imp 6756 83
imp 6757 83
all 6758
imp 6759 83
= 7 472
imp 6761 83
all 6762
imp 6763 83
+ 477 1
= 6765 728
imp 6766 83
imp 6764 6767
imp 6768 83
imp 6769 83
all 6770
imp 6771 83
imp 6772 83
all 6773
imp 6774 83
spec 6773 1 882
= 168 227
imp 6777 83
all 6778
imp 6779 83
imp 6780 6736
imp 6781 83
spec 6755 5 882
mp 6780 882 882
mp 6735 6784 882
intro 6785
mp 6782 6783 6786
intro 6787
mp 6757 6776 6788
intro 6789
mp 6775 882 6790
intro 6791
gen 6792
mp 6737 882 6793
intro 6794
dne 6795
intro 6796
mp 6738 882 882
intro 6798
intro 6799
mp 6740 882 6800
intro 6801
dne 6802
mp 6738 6797 6803
intro 6804
mp 6733 882 882
intro 6806
intro 6807
mp 6740 882 6808
intro 6809
dne 6810
mp 6733 6805 6811
intro 6812
mp 6741 6813 882
mp 6760 882 6814
intro 6815
gen 6816
mp 6743 6745 6817
intro 6818
dne 6819
subst 6728 192 5 6729 6820
mp 6725 882 6821
intro 6822
gen 6823
mp 195 6722 6824
intro 6825
dne 6826
intro 6827
gen 6828
gen 6829
mp 263 6720 6830
intro 6831
= 233 167
imp 6833 83
all 6834
imp 6835 83
imp 6836 83
imp 231 6837
imp 6838 83
imp 6839 83
all 6840
imp 6841 83
imp 243 6842
all 6843
= 6734 0
imp 6845 83
all 6846
imp 6847 83
imp 6848 83
imp 6733 6849
imp 6850 83
imp 6851 83
all 6852
imp 6853 83
ind 243
+ 58 0
= 6856 0
imp 6857 83
all 6858
imp 6859 83
imp 6860 83
imp 225 6861
imp 6862 83
spec 6852 0 882
spec 225 1 882
mp 225 882 6865
* 192 0
+ 6867 0
= 6868 0
spec 6858 0 882
* 6 0
+ 6871 0
= 6872 1
mul0 192
law 6874
add0 6867
law 6876
subst 6873 6867 0 6875 6877
mp 6869 6870 6878
intro 6879
mp 6860 6866 6880
intro 6881
mp 6863 6864 6882
intro 6883
mp 6854 6855 6884
+ 480 5
= 6886 227
imp 6887 83
all 6888
imp 6889 83
imp 6890 83
imp 6749 6891
imp 6892 83
imp 6893 83
all 6894
imp 6895 83
mp 237 882 882
intro 6897
intro 6898
mp 239 882 6899
intro 6900
dne 6901
* 472 1
+ 6903 5
= 6904 469
imp 6905 83
all 6906
imp 6907 83
imp 6908 83
imp 6764 6909
imp 6910 83
imp 6911 83
all 6912
imp 6913 83
= 6 227
imp 6915 83
s 167
+ 6917 1
= 6918 469
imp 6919 83
all 6920
imp 6921 83
+ 480 167
= 6923 227
imp 6924 83
all 6925
imp 6926 83
imp 6927 83
imp 6922 6928
imp 6929 83
spec 6912 6 882
= 168 469
imp 6932 83
all 6933
imp 6934 83
imp 1346 83
s 227
+ 6937 1
= 6938 5
imp 6939 83
all 6940
imp 6941 83
imp 6936 6942
imp 1533 6943
spec 209 6 882
spec 6944 227 6945
mp 6935 6946 882
mp 6916 6947 882
mp 6922 882 6948
+ 232 6
= 6950 167
spec 6925 1 882
+ 477 167
= 6953 1
s 233
+ 477 17
s 6956
= 6957 192
refl 6955
law 6959
subst 6958 233 17 882 6960
addS 232 5
law 6962
subst 6954 6955 167 6961 6963
mp 6951 6952 6964
intro 6965
mp 6927 6949 6966
intro 6967
mp 6930 6931 6968
intro 6969
mp 6914 882 6970
intro 6971
+ 480 0
= 6973 227
imp 6974 83
all 6975
imp 6976 83
imp 6977 83
imp 2087 6978
imp 6979 83
spec 6912 0 882
spec 225 111 882
mp 2087 882 6982
* 227 192
+ 6984 0
= 6985 167
spec 6975 192 882
+ 5694 0
= 6988 1
+ 232 227
= 5537 1
+ 64 1
+ 64 167
= 6992 6993
= 1 469
subst 6462 6 227 882 6464
refl 227
law 6997
subst 6995 227 6 6996 6998
+ 58 6
refl 7000
law 7001
subst 6994 6 227 6999 7002
subst 6991 6950 167 6964 7003
mulS 227 1
law 7005
add0 6984
law 7007
subst 6989 6984 6990 7006 7008
subst 6989 6990 167 7004 7009
mp 6986 6987 7010
intro 7011
mp 6977 6983 7012
intro 7013
mp 6980 6981 7014
intro 7015
mp 6914 882 7016
intro 7017
mp 6916 6972 7018
intro 7019
dne 7020
mp 6914 882 7021
intro 7022
gen 7023
mp 236 6902 7024
intro 7025
dne 7026
intro 7027
mp 231 882 882
intro 7029
intro 7030
mp 239 882 7031
intro 7032
dne 7033
mp 231 7028 7034
mp 6896 882 7035
intro 7036
gen 7037
mp 242 882 7038
intro 7039
dne 7040
intro 7041
gen 7042
mp 6844 6885 7043
gen 7044
mp 245 6832 7045
intro 7046
gen 6606
mp 226 7047 7048
intro 7049
spec 197 1 882
mp 191 7051 6580
intro 7052
gen 7053
mp 221 7050 7054
intro 7055
spec 3895 1 3896
spec 3949 5 7057
imp 514 1533
imp 120 7059
spec 209 5 882
spec 7060 1 7061
mp 107 7062 882
mp 186 7063 882
mp 185 7058 7064
mp 203 7065 882
mp 3974 3975 7066
intro 7067
dne 7068
intro 7069
intro 7070
gen 7071
gen 7072
mp 214 7056 7073
intro 7074
mp 191 7051 882
= 470 111
imp 7077 83
all 7078
imp 7079 83
spec 7078 1 882
+ 469 5
= 7082 1
= 1 132
refl 134
law 7085
subst 7084 134 17 882 7086
subst 307 17 134 7087 6003
= 7082 127
+ 51 3509
+ 111 192
+ 126 6
= 1 7092
= 7092 1
+ 111 215
+ 126 1246
= 7096 1
+ 51 112
+ 51 4108
= 7099 215
spec 3803 1 3804
refl 7098
law 7102
subst 7100 112 3509 7101 7103
+ 126 215
+ 51 127
= 7105 7106
+ 471 8
+ 5 3452
= 7108 7109
all 7110
spec 34 111 882
spec 7111 51 7112
spec 7107 1 7113
subst 7097 7098 7090 7104 7114
= 7092 127
refl 7091
law 7117
subst 7116 192 215 6501 7118
subst 7094 7095 7090 7115 7119
subst 7093 7091 7090 7120 7118
+ 51 111
+ 7122 1
+ 51 126
+ 7124 5
= 7125 1
+ 7124 1
= 7127 7106
spec 1277 111 1278
spec 7128 1 7129
subst 7126 7098 7090 7104 7130
= 7082 13
= 469 1
spec 3803 51 3804
= 1 6442
= 6442 1
s 3302
s 4360
= 7138 192
refl 7137
law 7140
subst 7139 3302 111 3304 7141
addS 111 0
law 7143
subst 7136 7137 227 7142 7144
refl 6430
law 7146
subst 7135 6430 227 7145 7147
subst 7133 6430 7122 7134 7148
refl 492
law 7150
subst 7132 227 7122 7149 7151
subst 7083 7123 7090 7131 7152
subst 7083 7090 7091 7121 7153
subst 7089 192 5 6729 7154
subst 7083 134 17 7088 7155
mp 1950 7081 7156
intro 7157
mp 7080 882 7158
intro 7159
gen 7160
mp 195 7076 7161
intro 7162
dne 7163
mp 1953 882 7164
intro 7165
= 111 112
subst 7167 0 1 4234 4240
subst 4226 25 5 882 7168
mp 37 882 7169
intro 7170
dne 7171
mp 1953 882 7172
intro 7173
mp 191 7166 7174
intro 7175
dne 7176
mp 1953 882 7177
intro 7178
gen 7179
mp 106 882 7180
intro 7181
dne 7182
intro 7183
intro 7184
gen 7185
gen 7186
mp 210 7075 7187
intro 7188
imp 185 83
= 8 167
imp 7191 83
all 7192
imp 7193 83
imp 7190 7194
all 7195
imp 205 7196
all 7197
imp 96 83
imp 7199 401
all 7200
ind 205
mp 96 882 4719
intro 7203
dne 7204
intro 7205
gen 7206
mp 7201 7202 7207
= 25 227
imp 7209 83
all 7210
imp 7211 83
= 8 469
imp 7213 83
all 7214
imp 7215 83
spec 174 1 882
spec 173 17 7217
imp 3886 83
imp 7219 5256
spec 7220 1 882
imp 3886 5215
spec 174 17 882
spec 7222 1 7223
mp 120 7224 882
subst 2091 192 5 6729 7225
mp 1953 882 7226
intro 7227
mp 4010 7221 7228
mp 3855 7218 7229
subst 7216 192 5 6729 7230
mp 7212 882 7231
intro 7232
gen 7233
mp 195 7076 7234
intro 7235
dne 7236
mp 7194 882 7237
intro 7238
= 8 227
imp 7240 83
all 7241
imp 7242 83
spec 96 6 882
subst 7243 0 1 4234 7244
mp 7194 882 7245
intro 7246
mp 191 7239 7247
intro 7248
dne 7249
intro 7250
gen 7251
intro 7252
gen 7253
mp 7198 7208 7254
mp 206 7189 7255
intro 7256
= 192 0
imp 7258 83
= 6 192
imp 7260 83
all 7261
imp 7262 83
imp 7259 7263
imp 197 7264
all 7265
imp 2507 83
= 0 192
imp 7268 83
all 7269
imp 7270 83
imp 7267 7271
ind 197
mp 2507 882 2558
intro 7274
dne 7275
intro 7276
mp 7272 7273 7277
= 192 192
spec 7261 1 882
refl 192
law 7281
mp 7279 7280 7282
intro 7283
intro 7284
intro 7285
gen 7286
mp 7266 7278 7287
mp 198 7257 7288
intro 7289
mp 185 7058 882
spec 109 1 882
spec 108 5 7292
mp 355 7293 3273
mp 203 7291 7294
mp 3974 3975 7295
intro 7296
intro 7297
gen 7298
gen 7299
mp 189 7290 7300
intro 7301
nz 1
law 7303
+ 5 192
= 7305 1354
+ 1 6
= 7307 2572
= 6 0
imp 7308 7309
+ 1 167
= 7311 13
= 167 5
imp 7312 7313
all 7314
spec 46 192 882
spec 7315 0 7316
spec 7310 5 7317
+ 17 6
= 7319 1
+ 167 5
= 7321 1
subst 7322 5 1354 4333 882
+ 51 13
= 1 7321
+ 1248 5
= 7326 1
+ 51 18
= 7328 215
refl 1275
law 7330
subst 7329 8 13 5980 7331
spec 1273 1 1279
subst 7327 1275 7324 7332 7333
= 7321 13
refl 7
law 7336
subst 7335 6 1246 1370 7337
subst 7322 1274 7324 7334 7338
subst 7325 7 7324 7339 7337
+ 5 215
+ 17 1246
= 7342 1
spec 1261 1 1267
subst 7343 1275 7324 7332 7344
= 7319 25
refl 7305
law 7347
subst 7346 192 215 6501 7348
subst 7320 7341 7324 7345 7349
subst 7320 7324 7 7340 7350
subst 7320 7 1354 7323 7351
mp 7306 7318 7352
mp 7258 7304 7353
mp 83 882 7354
intro 7355
gen 7356
mp 178 882 7357
intro 7358
dne 7359
intro 7360
gen 7361
mp 181 7302 7362
intro 7363
spec 5245 1 882
+ 227 5
= 7366 192
subst 327 5 25 4212 1111
= 7366 1
+ 51 42
s 25
s 134
= 1 7372
= 7372 1
+ 42 51
+ 623 51
= 7376 1
+ 1 1248
= 7341 1275
spec 34 1 882
spec 33 51 7380
spec 7379 17 7381
+ 1 1351
+ 5 6430
= 7384 8
spec 3510 51 3511
refl 7383
law 7387
subst 7385 1351 1248 7386 7388
= 3976 1263
spec 23 1 882
spec 22 17 7391
spec 7390 51 7392
subst 7377 7383 7378 7389 7393
subst 7377 7378 7370 7382 7394
s 42
= 1 7376
+ 42 0
s 7398
+ 623 0
s 7400
= 7401 192
add0 42
law 7403
refl 7399
law 7405
subst 7402 7398 42 7404 7406
addS 42 0
law 7408
subst 7377 7399 7396 7407 7409
refl 7375
law 7411
subst 7397 7375 7396 7410 7412
= 7372 192
refl 7371
law 7415
subst 7414 25 42 3512 7416
subst 7374 7396 7375 7413 7417
subst 7374 7375 7370 7395 7418
subst 7373 7371 7370 7419 7416
+ 7122 5
= 7421 1
+ 51 134
= 7423 215
refl 1260
law 7425
subst 7424 25 42 3512 7426
= 7123 7098
spec 1277 17 1278
spec 7428 1 7429
subst 7422 1260 7370 7427 7430
= 7366 13
= 227 1
= 1 6430
= 6430 1
= 7137 192
refl 1357
law 7437
subst 7436 1356 17 3293 7438
addS 17 0
law 7440
subst 7435 1357 167 7439 7441
refl 1351
law 7443
subst 7434 1351 167 7442 7444
subst 7433 1351 1248 7386 7445
refl 168
law 7447
subst 7432 167 1248 7446 7448
subst 7369 1272 7370 7431 7449
subst 7369 7370 7371 7420 7450
subst 7367 25 5 7368 7451
mp 169 7365 7452
intro 7453
mp 5247 882 7454
intro 7455
gen 7456
mp 106 882 7457
intro 7458
dne 7459
intro 7460
gen 7461
gen 7462
mp 175 7364 7463
intro 7464
spec 129 1 882
+ 112 5
= 7467 18
= 4524 112
= 4108 111
imp 7469 7470
= 4120 8
= 4119 5
imp 7472 7473
all 7474
spec 40 112 882
spec 7475 17 7476
spec 7471 5 7477
+ 4108 17
= 7479 1
+ 1 623
+ 132 5
= 1 7482
= 7482 1
+ 561 5
= 7485 1
+ 5 3509
spec 1265 1 1266
spec 32 111 7488
+ 17 4108
= 7490 25
refl 1263
law 7492
subst 7491 112 3509 7101 7493
+ 17 127
= 3985 7495
spec 1419 111 1420
spec 7496 1 7497
subst 7486 1263 7487 7494 7498
subst 7486 7487 7481 7489 7499
= 7482 13
refl 158
law 7502
subst 7501 134 623 3805 7503
subst 7484 3976 7481 7500 7504
subst 7483 158 7481 7505 7503
+ 3509 5
+ 3860 17
= 7508 1
+ 1 134
+ 5 132
= 7511 8
refl 7510
law 7513
subst 7512 134 623 3805 7514
+ 3860 1
= 7516 4507
spec 22 111 7391
spec 7517 5 7518
subst 7509 7510 7481 7515 7519
= 7479 42
refl 7467
law 7522
subst 7521 112 3509 7101 7523
subst 7480 7507 7481 7520 7524
subst 7480 7481 158 7506 7525
subst 7480 158 18 882 7526
mp 7468 7478 7527
mp 113 7466 7528
intro 7529
mp 131 882 7530
intro 7531
gen 7532
mp 161 882 7533
intro 7534
dne 7535
intro 7536
gen 7537
gen 7538
gen 7539
mp 166 7465 7540
intro 7541
* 471 111
+ 7543 1
= 7544 145
imp 7545 83
all 7546
imp 7547 83
* 728 126
+ 7549 1
= 7550 7543
imp 7551 83
all 7552
imp 7553 83
* 5 111
+ 7555 444
+ 7543 7556
= 7557 145
spec 7552 7556 882
* 17 126
+ 7560 64
+ 7549 7561
= 7562 4417
= 1 4133
refl 4121
law 7565
subst 7564 4121 126 882 7566
subst 1035 126 4121 7567 5375
* 4133 5
+ 7560 7569
+ 7549 7570
* 4133 1
= 7571 7572
= 1 4108
refl 112
law 7575
subst 7574 112 17 882 7576
subst 307 17 112 7577 6003
= 7571 1
* 111 471
+ 7555 7580
+ 4491 7581
+ 64 7582
* 4121 112
* 4133 4108
= 1 7585
= 7585 1
* 3867 3509
+ 17 728
* 7589 3860
= 7590 1
+ 64 7555
+ 4491 7580
+ 7592 7593
* 5 17
+ 7595 7560
* 126 728
+ 4497 7597
+ 7596 7598
= 7599 1
+ 7555 7593
+ 64 7601
+ 7560 7598
+ 7595 7603
+ 7595 1
= 7604 7605
+ 7560 4502
+ 7560 1
+ 4497 7608
= 7607 7609
+ 7580 8
+ 7580 1
+ 5 7612
= 7611 7613
all 7614
spec 34 7555 882
spec 7615 4491 7616
spec 7610 7580 7617
refl 7602
law 7619
subst 7606 7601 7582 7618 7620
+ 7596 1
+ 7595 7608
= 7622 7623
* 17 111
+ 7625 5
+ 7626 1
+ 7625 8
= 7627 7628
all 7629
spec 23 64 882
spec 7630 7555 7631
spec 7624 7593 7632
subst 7600 7602 7583 7621 7633
* 5 3509
* 471 3509
+ 7635 7636
* 17 3860
* 728 3860
+ 7638 7639
= 7640 1
+ 7592 7636
+ 7596 7639
= 7643 7622
= 7639 1
+ 565 7543
+ 729 7549
= 7647 1
+ 4491 7543
+ 4497 7549
= 7650 4502
spec 4534 111 4535
refl 7649
law 7653
subst 7651 7543 7580 7652 7654
+ 1 7549
= 7647 7656
refl 7646
law 7658
subst 7657 565 4491 4536 7659
subst 7648 7649 7593 7655 7660
* 728 8
+ 729 731
= 7662 7663
spec 6273 1 6274
spec 7664 111 7665
subst 7645 7646 7593 7661 7666
refl 7642
law 7668
subst 7644 7636 7593 7667 7669
+ 1 7639
= 7640 7671
= 7638 1
+ 59 7555
+ 69 7560
+ 1 7560
= 7675 7676
= 70 1475
spec 66 5 882
spec 7678 1 7679
refl 7674
law 7681
subst 7677 59 64 7680 7682
* 111 8
+ 147 309
= 7684 7685
all 7686
spec 74 5 882
spec 7687 1 7688
spec 72 111 7689
subst 7673 7674 7592 7683 7690
refl 7637
law 7692
subst 7672 7635 7592 7691 7693
subst 7641 7642 7594 7670 7694
* 7589 1
+ 70 731
= 7696 7697
* 134 1
+ 309 59
= 7699 7700
all 7701
spec 80 5 882
spec 7702 471 7703
spec 7698 3509 7704
subst 7591 7637 7594 7695 7705
subst 7591 7594 7583 7634 7706
* 3867 112
* 7589 4108
= 7709 7696
refl 7708
law 7711
subst 7710 112 3509 7101 7712
* 1 4108
= 7585 7714
spec 3582 5 3583
refl 7584
law 7717
subst 7715 4121 3867 7716 7718
subst 7587 7708 7588 7713 7719
subst 7587 7588 7583 7707 7720
subst 7586 7584 7583 7721 7718
+ 4491 7555
+ 64 7723
+ 7580 7724
+ 4497 7560
+ 7595 7726
+ 7597 7727
= 7728 1
+ 7580 7723
+ 64 7730
+ 7597 7726
+ 7595 7732
= 7733 7605
= 7732 1
+ 7580 7555
+ 4491 7736
+ 7597 7560
+ 4497 7738
= 7739 4502
+ 7597 1
+ 1 7597
= 7741 7742
spec 15 7580 882
spec 7743 7555 7744
refl 7737
law 7746
subst 7740 7736 7581 7745 7747
+ 7597 4502
+ 4497 7741
= 7749 7750
* 471 2056
+ 7752 8
+ 7752 1
+ 5 7754
= 7753 7755
all 7756
spec 34 7580 882
spec 7757 4491 7758
spec 7751 7555 7759
subst 7735 7737 7582 7748 7760
refl 7731
law 7762
subst 7734 7730 7582 7761 7763
+ 7597 7605
+ 7595 7741
= 7765 7766
spec 7757 64 7758
spec 7767 7723 7768
subst 7729 7731 7583 7764 7769
* 4121 1
+ 7555 7771
+ 7580 7772
+ 7597 7570
= 7774 7741
= 7570 1
+ 64 4491
+ 7555 7777
+ 7595 4497
+ 7560 7779
= 7780 1
+ 7555 4491
+ 64 7782
+ 7560 4497
+ 7595 7784
= 7785 7605
= 7608 7676
spec 15 7555 882
spec 7787 4491 7788
refl 7783
law 7790
subst 7786 7782 7723 7789 7791
+ 7560 7605
= 7793 7623
spec 7615 64 7616
spec 7794 4491 7795
subst 7781 7783 7724 7792 7796
= 7570 7608
= 7569 1
* 3867 1
* 7589 5
= 7801 1
+ 59 565
+ 69 729
= 7804 1
+ 64 565
+ 7595 729
= 7807 7605
refl 7806
law 7809
subst 7808 565 4491 4536 7810
= 7804 6242
refl 7803
law 7813
subst 7812 59 64 7680 7814
subst 7805 7806 7777 7811 7815
spec 7698 1 7704
subst 7802 7803 7777 7816 7817
= 7569 64
refl 7771
law 7820
subst 7819 4121 3867 7716 7821
subst 7799 7800 7777 7818 7822
refl 7772
law 7824
subst 7798 7771 7777 7823 7825
subst 7776 7778 7724 7797 7826
refl 7773
law 7828
subst 7775 7772 7724 7827 7829
+ 1 7570
= 7571 7831
+ 7543 7772
refl 7833
law 7834
subst 7832 7543 7580 7652 7835
subst 7579 7773 7725 7830 7836
subst 7579 7725 7583 7770 7837
subst 7579 7583 7584 7722 7838
subst 7573 112 17 7578 7839
subst 7563 4121 126 7568 7840
mp 7558 7559 7841
intro 7842
mp 7554 882 7843
intro 7844
gen 7845
mp 115 882 7846
intro 7847
dne 7848
mp 7548 882 7849
intro 7850
gen 7851
mp 130 882 7852
intro 7853
dne 7854
intro 7855
intro 7856
gen 7857
gen 7858
gen 7859
gen 7860
mp 157 7542 7861
intro 7862
+ 471 111
+ 7864 1
= 7865 132
imp 7866 83
all 7867
imp 7868 83
+ 728 126
+ 7870 1
= 7871 7864
imp 7872 83
all 7873
imp 7874 83
+ 7864 8
= 7876 132
spec 7873 8 882
+ 7870 18
= 7879 3509
= 7879 4134
= 7879 1
+ 5 4455
+ 1 7883
+ 4121 112
+ 4133 4108
= 1 7886
= 7886 1
+ 3867 3509
+ 7589 3860
= 7890 1
+ 1 4455
+ 5 7892
spec 32 4455 7488
+ 471 3509
+ 5 7895
+ 728 3860
+ 17 7897
= 7898 25
= 7897 1
+ 1 7864
+ 5 7870
= 7902 8
spec 3582 111 3583
refl 7901
law 7905
subst 7903 7864 4455 7904 7906
+ 2056 8
+ 5 3712
= 7908 7909
all 7910
spec 34 471 882
spec 7911 1 7912
spec 3466 111 7913
subst 7900 7901 7892 7907 7914
refl 7896
law 7916
subst 7899 7895 7892 7915 7917
+ 7589 1
+ 17 3464
= 7919 7920
spec 1419 471 1420
spec 7921 3509 7922
subst 7891 7896 7893 7918 7923
subst 7891 7893 7884 7894 7924
+ 3867 112
+ 7589 4108
= 7927 7919
refl 7926
law 7929
subst 7928 112 3509 7101 7930
+ 1 4108
= 7886 7932
refl 7885
law 7934
subst 7933 4121 3867 7716 7935
subst 7888 7926 7889 7931 7936
subst 7888 7889 7884 7925 7937
subst 7887 7885 7884 7938 7935
+ 4455 13
+ 4465 3947
= 7941 1
+ 1 3867
+ 111 7943
+ 5 7589
+ 126 7945
= 7946 1
+ 111 3867
+ 1 7948
+ 126 7589
+ 5 7950
= 7951 8
+ 126 25
= 7953 7495
spec 7111 5 7112
spec 7954 471 7955
refl 7949
law 7957
subst 7952 7948 7883 7956 7958
spec 7111 1 7112
spec 4508 3867 7960
subst 7947 7949 7884 7959 7961
+ 471 13
+ 111 7963
+ 728 3947
+ 126 7965
= 7966 127
= 7965 1
+ 1 4121
+ 5 4133
= 7970 8
refl 7969
law 7972
subst 7971 4121 3867 7716 7973
spec 3466 5 7913
subst 7968 7969 7943 7974 7975
refl 7964
law 7977
subst 7967 7963 7943 7976 7978
+ 4465 1
+ 126 3464
= 7980 7981
= 6028 7108
all 7983
spec 23 111 882
spec 7984 471 7985
spec 7982 13 7986
subst 7942 7964 7944 7979 7987
subst 7942 7944 7884 7962 7988
+ 4455 8
+ 4465 18
= 7991 7980
refl 7990
law 7993
subst 7992 8 13 5980 7994
+ 1 18
= 7879 7996
refl 7876
law 7998
subst 7997 7864 4455 7904 7999
subst 7882 7990 7940 7995 8000
subst 7882 7940 7884 7989 8001
subst 7882 7884 7885 7939 8002
subst 7881 112 17 7578 8003
subst 7880 4121 126 7568 8004
mp 7877 7878 8005
intro 8006
mp 7875 882 8007
intro 8008
gen 8009
mp 115 882 8010
intro 8011
dne 8012
mp 7869 882 8013
intro 8014
gen 8015
mp 130 882 8016
intro 8017
dne 8018
intro 8019
intro 8020
gen 8021
gen 8022
gen 8023
gen 8024
mp 144 7863 8025
intro 8026
= 4506 17
spec 4806 8 882
+ 471 18
= 8030 1
= 8030 13
= 1 4119
refl 4108
law 8034
subst 8033 4108 111 882 8035
refl 111
law 8037
subst 1007 111 4108 8036 8038
+ 1 3860
+ 4119 5
= 1 8041
= 8041 1
+ 3997 5
= 8044 1
+ 5 3802
spec 32 126 7488
+ 17 4121
= 8048 25
spec 3454 1 3455
refl 4507
law 8051
subst 8049 127 3802 8050 8052
+ 17 3452
= 3998 8054
spec 1419 126 1420
spec 8055 1 8056
subst 8045 4507 8046 8053 8057
subst 8045 8046 8040 8047 8058
= 8041 13
spec 3454 5 3455
refl 4524
law 8062
subst 8060 4108 3860 8061 8063
subst 8043 7516 8040 8059 8064
subst 8042 4524 8040 8065 8063
+ 126 13
+ 471 3947
= 8068 1
+ 5 4119
= 8070 8
refl 7932
law 8072
subst 8071 4108 3860 8061 8073
spec 3467 1 3468
spec 7110 5 8075
subst 8069 7932 8040 8074 8076
= 8030 3452
refl 4506
law 8079
subst 8078 8 13 5980 8080
subst 8031 8067 8040 8077 8081
subst 8031 8040 4524 8066 8082
subst 8032 4108 111 8039 8083
subst 8031 112 17 7578 8084
mp 8028 8029 8085
intro 8086
mp 4808 882 8087
intro 8088
gen 8089
mp 115 882 8090
intro 8091
dne 8092
mp 4040 882 8093
intro 8094
gen 8095
mp 115 882 8096
intro 8097
dne 8098
intro 8099
intro 8100
gen 8101
gen 8102
gen 8103
mp 125 8027 8104
intro 8105
= 1354 1
spec 105 0 882
= 1356 1
subst 8109 5 1 882 1360
mp 8107 8108 8110
intro 8111
intro 8112
gen 8113
gen 8114
mp 110 8106 8115
intro 8116
= 1453 192
spec 99 51 882
= 1 6
subst 8120 192 215 6501 7282
subst 6489 215 192 8121 6485
mp 8118 8119 8122
intro 8123
gen 8124
mp 102 8117 8125
intro 8126
spec 94 1 882
mp 3 8128 5047
intro 8129
gen 8130
mp 97 8127 8131
intro 8132
= 2572 1
spec 89 0 882
mp 8134 8135 6493
intro 8136
gen 8137
mp 92 8133 8138
intro 8139
* 1 0
= 8141 0
spec 84 0 882
mul0 1
law 8144
mp 8142 8143 8145
intro 8146
gen 8147
mp 87 8140 8148
intro 8149
* 596 5
= 8151 1
* 1 18
* 5 596
= 8154 1
+ 1475 64
+ 7555 7595
= 8157 1
+ 70 64
+ 147 7595
= 8160 4682
spec 66 1 882
spec 65 5 8162
refl 8159
law 8164
subst 8161 64 59 8163 8165
+ 1 7595
= 8157 8167
spec 65 17 8162
refl 8156
law 8170
subst 8168 1475 70 8169 8171
subst 8158 8159 77 8166 8172
* 5 112
+ 7555 59
= 8174 8175
spec 74 1 882
spec 73 17 8177
spec 8176 5 8178
subst 8155 8156 77 8173 8179
* 596 1
* 1 596
= 8181 8182
spec 66 18 882
spec 8183 1 8184
subst 8152 8153 77 8180 8185
gen 8186
gen 8187
gen 8188
mp 81 8150 8189
intro 8190
* 17 7305
* 17 192
+ 69 8193
= 8192 8194
imp 72 8195
all 8196
* 5 2572
+ 59 2562
= 8198 8199
ind 72
* 17 1354
= 8202 1
= 69 1
+ 59 0
+ 69 0
= 8206 250
= 1 2566
refl 2562
law 8209
subst 8208 2562 0 2575 8210
refl 8205
law 8212
subst 8207 0 2562 8211 8213
= 1 8206
add0 59
law 8216
subst 8215 8205 59 8217 8213
subst 8204 8205 8199 8214 8218
= 8202 70
refl 8198
law 8221
subst 8220 2572 1 6493 8222
subst 8203 59 8199 8219 8223
mp 8200 8201 8224
* 111 7319
= 8226 1
* 17 9
s 18
* 111 8229
= 8230 1
+ 68 17
* 111 18
+ 8233 111
= 8234 1
+ 71 17
+ 275 147
+ 8237 111
= 8238 1
+ 70 17
+ 69 8240
+ 147 111
+ 275 8242
= 8243 276
* 111 6
= 1 8245
mulS 17 1
law 8247
refl 8193
law 8249
subst 8246 8193 8240 8248 8250
refl 8241
law 8252
subst 8244 8240 8193 8251 8253
+ 8237 1
+ 275 4682
= 8255 8256
+ 5093 1
+ 497 8
= 8258 8259
all 8260
spec 23 69 882
spec 8261 70 8262
spec 8257 17 8263
subst 8239 8241 8194 8254 8264
= 8234 3509
refl 8232
law 8267
subst 8266 68 71 882 8268
subst 8235 8236 8194 8265 8269
mulS 17 8
law 8271
subst 8231 8232 8194 8270 8272
= 8226 309
addS 5 1
law 8275
refl 8192
law 8277
subst 8274 7305 9 8276 8278
subst 8227 8228 8194 8273 8279
intro 8280
gen 8281
mp 8197 8225 8282
gen 8283
gen 8284
mp 75 8191 8285
intro 8286
* 5 192
* 192 5
= 8288 8289
imp 65 8290
all 8291
= 8141 48
ind 65
= 2562 1
= 1 675
refl 48
law 8297
subst 8296 48 0 3295 8298
subst 8295 0 48 8299 8145
mp 8293 8294 8300
* 17 6
= 8302 1
+ 59 5
+ 69 17
= 8305 1
+ 64 5
* 6 17
= 1 8308
spec 62 1 882
spec 61 5 8310
refl 8289
law 8312
subst 8309 8289 8307 8311 8313
= 8305 42
refl 8304
law 8316
subst 8315 59 64 882 8317
subst 8306 8307 8289 8314 8318
mulS 5 1
law 8320
subst 8303 8304 8289 8319 8321
intro 8322
gen 8323
mp 8292 8301 8324
gen 8325
mp 67 8287 8326
intro 8327
* 6 192
+ 8288 192
= 8329 8330
imp 61 8331
all 8332
+ 8141 0
= 6867 8334
ind 61
= 6871 1
= 1 2563
add0 8141
law 8339
refl 8334
law 8341
subst 8338 8334 8141 8340 8342
= 1 2562
refl 8141
law 8345
subst 8344 8141 0 8145 8346
subst 1772 8141 8334 8343 8347
subst 8337 0 8334 8348 6875
mp 8335 8336 8349
* 167 6
= 8351 1
+ 5264 167
= 8353 1
+ 60 6
+ 69 5
+ 8356 167
= 8357 1
+ 60 5
s 8359
+ 8356 17
s 8361
= 8362 1
+ 8304 1
s 8364
+ 8305 5
s 8366
= 8367 1
+ 8304 192
+ 8305 6
= 8370 7307
= 1 8302
refl 8288
law 8373
subst 8372 8288 8304 8321 8374
refl 8369
law 8376
subst 8371 8304 8288 8375 8377
= 1 8370
addS 8304 1
law 8380
subst 8379 8369 8365 8381 8377
subst 8368 8369 8330 8378 8382
= 8362 192
+ 8356 1
+ 250 5
= 8385 8386
+ 5045 1
+ 276 5
= 8388 8389
all 8390
spec 29 59 882
spec 8391 1 8392
spec 8387 5 8393
refl 8360
law 8395
subst 8384 8359 8364 8394 8396
subst 8363 8365 8330 8383 8397
addS 60 5
law 8399
subst 8358 8360 8330 8398 8400
= 8353 7311
subst 8402 58 60 882 7002
subst 8354 8355 8330 8401 8403
mulS 6 1
law 8405
subst 8352 7000 8330 8404 8406
intro 8407
gen 8408
mp 8333 8350 8409
gen 8410
mp 63 8328 8411
intro 8412
* 51 192
= 8414 192
imp 56 8415
all 8416
* 51 0
= 8418 0
ind 56
mul0 51
law 8421
mp 8419 8420 8422
* 51 6
= 8424 1
+ 55 51
+ 1292 51
= 8427 1
+ 55 0
s 8429
+ 1292 0
s 8431
= 8432 1
s 55
s 1292
= 8435 192
refl 8434
law 8437
subst 8436 55 1 882 8438
= 8432 192
add0 55
law 8441
refl 8430
law 8443
subst 8440 8429 55 8442 8444
subst 8433 8434 192 8439 8445
addS 55 0
law 8447
subst 8428 8430 192 8446 8448
mulS 51 1
law 8450
subst 8425 8426 192 8449 8451
intro 8452
gen 8453
mp 8417 8423 8454
mp 57 8413 8455
intro 8456
= 4774 1
+ 8141 1
+ 2562 5
= 8460 1
= 8460 13
refl 8459
law 8463
subst 8462 8141 0 8145 8464
subst 8461 2 1 5047 8465
mulS 1 0
law 8467
subst 8458 8459 1 8466 8468
gen 8469
mp 54 8457 8470
intro 8471
* 0 192
= 8473 0
imp 49 8474
all 8475
* 0 0
= 8477 0
ind 49
mul0 0
law 8480
mp 8478 8479 8481
* 0 6
= 8483 1
+ 48 0
+ 675 0
= 8486 1
add0 48
law 8488
subst 8487 48 0 882 8489
mulS 0 1
law 8491
subst 8484 8485 0 8490 8492
intro 8493
gen 8494
mp 8476 8482 8495
mp 50 8472 8496
intro 8497
= 112 25
imp 8499 2603
= 127 8
imp 8501 2682
all 8502
spec 40 17 882
spec 8503 5 8504
spec 8500 1 8505
= 623 1
spec 14 5 6484
subst 8507 13 8 8508 882
subst 4219 42 8 8509 3512
mp 36 8506 8510
intro 8511
gen 8512
gen 8513
gen 8514
mp 47 8498 8515
intro 8516
+ 17 192
= 8518 7305
imp 8519 37
imp 38 8520
all 8521
= 1354 2572
imp 8523 103
ind 38
subst 8109 2572 1 6493 882
subst 513 1354 1 8526 4333
intro 8527
mp 8524 8525 8528
= 7371 9
inj 25 8
law 8531
+ 111 6
= 8533 1
subst 8534 7305 9 8276 882
= 1 8533
addS 17 1
law 8537
refl 8518
law 8539
subst 8536 8518 7371 8538 8540
subst 7374 8518 9 8535 8541
mp 8530 8532 8542
mp 36 882 8543
intro 8544
intro 8545
gen 8546
mp 8522 8529 8547
gen 8548
gen 8549
mp 41 8517 8550
intro 8551
+ 111 18
= 8553 1
+ 596 5
= 8555 1
+ 3947 1
+ 17 112
= 613 8558
spec 1419 17 1420
spec 8559 1 8560
= 8555 13
refl 19
law 8563
subst 8562 18 3947 3957 8564
subst 8556 8557 31 8561 8565
= 1 8555
+ 596 1
+ 111 25
= 8568 8569
spec 4526 5 4527
spec 8570 1 8571
subst 8567 19 20 8572 8564
subst 8554 19 31 8566 8573
gen 8574
gen 8575
gen 8576
mp 35 8552 8577
intro 8578
+ 17 13
+ 134 17
= 1 8581
spec 4526 1 4527
spec 1418 5 8583
refl 26
law 8585
subst 8582 26 8580 8584 8586
= 8553 112
refl 20
law 8589
subst 8588 8 13 5980 8590
subst 8554 8580 26 8587 8591
subst 8556 20 26 8592 8572
gen 8593
gen 8594
gen 8595
mp 30 8579 8596
intro 8597
+ 18 192
+ 17 7305
= 8599 8600
imp 21 8601
all 8602
+ 8 0
+ 5 2572
= 8604 8605
ind 21
+ 18 0
= 8608 1
= 18 25
= 1 1354
refl 2572
law 8612
subst 8611 2572 1 6493 8613
subst 8610 1 2572 8614 895
add0 8
law 8616
subst 8609 8 8605 8615 8617
mp 8606 8607 8618
+ 596 6
= 8620 1
s 19
s 8555
= 8623 1
s 20
s 8553
= 8626 1
+ 17 9
+ 111 8229
= 8629 112
= 1 7319
subst 8631 7305 9 8276 7348
refl 8628
law 8633
subst 8630 9 7305 8632 8634
= 1 8629
addS 17 8
law 8637
subst 8636 8628 8625 8638 8634
subst 8627 8628 8600 8635 8639
= 8623 192
refl 8622
law 8642
subst 8641 19 20 882 8643
subst 8624 8625 8600 8640 8644
addS 18 1
law 8646
subst 8621 8622 8600 8645 8647
intro 8648
gen 8649
mp 8603 8619 8650
gen 8651
gen 8652
mp 24 8598 8653
intro 8654
+ 192 5
= 7305 8656
imp 14 8657
all 8658
= 2572 2
ind 14
= 1 6018
refl 2
law 8663
subst 8662 2 1 5047 8664
subst 8107 1 2 8665 6493
mp 8660 8661 8666
= 8229 1
s 13
+ 6 17
= 1 8670
spec 11 1 882
spec 10 5 8672
refl 8656
law 8674
subst 8671 8656 8669 8673 8675
= 8229 192
refl 9
law 8678
subst 8677 8 13 882 8679
subst 8668 8669 8656 8676 8680
subst 7320 9 8656 8681 8276
intro 8682
gen 8683
mp 8659 8667 8684
gen 8685
mp 16 8655 8686
intro 8687
+ 6 192
s 7305
= 8689 8690
imp 10 8691
all 8692
+ 192 0
= 8694 6490
ind 10
+ 6 0
= 8697 1
subst 7260 1 2572 8614 7282
add0 192
law 8700
subst 8698 192 6490 8699 8701
mp 8695 8696 8702
+ 167 6
= 8704 1
s 7
s 7321
= 8707 1
s 9
s 8229
= 8710 192
refl 8709
law 8712
subst 8711 9 7305 8632 8713
= 8707 192
refl 8706
law 8716
subst 8715 7 9 882 8717
subst 8708 8709 8690 8714 8718
addS 6 1
law 8720
subst 8705 8706 8690 8719 8721
intro 8722
gen 8723
mp 8693 8703 8724
gen 8725
mp 12 8688 8726
intro 8727
+ 0 192
= 8729 192
imp 3 8730
all 8731
= 2569 0
ind 3
mp 8733 8734 2571
+ 0 6
= 8736 1
s 2
s 6018
= 8739 192
refl 8738
law 8741
subst 8740 2 1 882 8742
addS 0 1
law 8744
subst 8737 8738 192 8743 8745
intro 8746
gen 8747
mp 8732 8735 8748
mp 4 8728 8749"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((n0 = n1) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((n0 = n1) → False)))) :=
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
