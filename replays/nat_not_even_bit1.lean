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
s 1
v n1
* 2 3
+ 4 1
v n0
+ 6 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
imp 12 9
all 13"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
= 7 17
imp 173 80
all 174
imp 175 80
imp 156 176
all 177
all 178
s 51
* 180 1
* 180 5
+ 182 51
= 181 183
imp 184 80
all 185
all 186
imp 186 80
imp 188 80
all 189
+ 1 1
= 5 191
imp 192 80
all 193
imp 194 80
= 181 5
imp 196 80
all 197
imp 198 80
imp 195 199
imp 199 195
imp 201 80
imp 200 202
imp 203 80
all 204
hyp
spec 189 1 206
= 183 191
imp 208 80
all 209
imp 210 80
imp 211 188
imp 188 211
imp 213 80
imp 212 214
+ 181 51
spec 204 216 206
mp 212 206 206
intro 218
intro 219
mp 215 217 220
intro 221
dne 222
mp 211 223 206
mp 188 207 224
intro 225
gen 226
intro 227
= 181 17
imp 229 80
all 230
imp 231 80
spec 230 1 206
= 182 1
= 1 17
refl 5
law 236
subst 235 5 191 206 237
+ 51 51
* 239 1
* 239 5
= 241 1
+ 52 52
* 51 5
+ 244 244
= 245 1
+ 1 52
+ 5 244
= 248 8
spec 53 1 206
refl 247
law 251
subst 249 52 1 250 252
+ 1 244
= 245 254
refl 243
law 256
subst 255 52 1 250 257
subst 246 247 191 253 258
= 240 243
+ 51 5
* 261 1
+ 52 56
= 262 263
all 264
spec 77 51 206
spec 265 51 266
spec 260 1 267
subst 242 243 191 259 268
= 182 61
= 1 239
= 239 1
+ 51 0
s 273
= 274 149
add0 51
law 276
refl 274
law 278
subst 275 273 51 277 279
addS 51 0
law 281
subst 272 274 180 280 282
refl 239
law 284
subst 271 239 180 283 285
refl 181
law 287
subst 270 180 239 286 288
subst 234 240 191 269 289
subst 234 191 5 238 290
mp 196 233 291
intro 292
mp 232 206 293
intro 294
gen 295
mp 194 206 296
intro 297
dne 298
intro 299
mp 200 206 300
= 17 191
imp 302 80
all 303
imp 304 80
spec 303 1 206
= 17 1
= 1 182
subst 308 181 5 206 288
subst 307 181 191 290 309
mp 192 306 310
intro 311
mp 305 206 312
intro 313
gen 314
mp 198 206 315
intro 316
dne 317
intro 318
mp 201 301 319
intro 320
gen 321
mp 205 228 322
intro 323
* 180 17
+ 325 51
= 181 326
imp 327 80
spec 186 5 206
spec 328 1 329
mp 184 330 206
mp 80 206 331
intro 332
gen 333
mp 186 206 334
intro 335
dne 336
intro 337
gen 338
mp 190 324 339
intro 340
imp 160 80
s 326
+ 343 1
= 344 326
imp 345 80
all 346
imp 347 80
spec 145 183 206
+ 326 1
= 350 326
imp 351 80
all 352
imp 353 80
* 180 98
+ 355 51
s 356
+ 357 1
= 358 356
imp 359 80
all 360
imp 361 80
+ 356 1
= 363 5
imp 364 80
all 365
imp 366 80
= 358 5
imp 368 80
all 369
imp 370 80
imp 367 371
imp 362 372
* 180 113
+ 374 51
s 375
+ 376 1
= 377 17
imp 378 80
all 379
imp 380 80
= 377 5
imp 382 80
all 383
imp 384 80
imp 94 385
imp 381 386
all 387
s 183
spec 111 389 206
spec 388 183 390
spec 373 183 391
* 180 132
+ 393 1
= 394 326
imp 395 80
all 396
imp 397 80
= 344 393
imp 399 80
all 400
imp 401 80
s 98
* 180 403
= 358 404
imp 405 80
all 406
imp 407 80
+ 404 1
= 409 5
imp 410 80
all 411
imp 412 80
imp 413 371
imp 408 414
* 180 6
spec 388 416 390
spec 415 183 417
= 389 416
= 343 1
imp 420 371
spec 96 389 206
spec 421 416 422
+ 5 5
+ 51 424
+ 51 425
= 1 393
= 393 1
* 239 261
+ 51 17
* 239 430
= 431 1
+ 261 261
+ 430 430
= 434 1
+ 5 261
+ 51 436
+ 17 430
+ 51 438
+ 51 1
= 439 440
+ 17 440
+ 51 25
= 442 443
+ 98 8
+ 5 99
= 445 446
all 447
spec 34 5 206
spec 448 51 449
spec 444 5 450
refl 437
law 452
subst 441 436 425 451 453
+ 430 1
= 455 443
+ 261 1
+ 51 8
= 457 458
all 459
spec 23 51 206
spec 460 5 461
spec 456 261 462
subst 435 437 426 454 463
* 51 261
+ 465 465
* 51 430
+ 467 467
= 468 1
+ 261 465
+ 430 467
= 471 455
= 467 1
* 51 51
+ 474 244
* 51 17
+ 474 476
= 477 1
+ 51 244
+ 51 476
= 480 440
spec 53 5 206
refl 479
law 483
subst 481 244 5 482 484
+ 1 476
= 477 486
spec 53 51 206
refl 475
law 489
subst 487 474 51 488 490
subst 478 479 261 485 491
* 51 440
+ 474 52
= 493 494
* 51 8
+ 244 52
= 496 497
all 498
spec 71 51 206
spec 499 51 500
spec 495 5 501
subst 473 475 261 492 502
refl 470
law 504
subst 472 465 261 503 505
+ 1 467
= 468 507
refl 466
law 509
subst 508 465 261 503 510
subst 469 470 433 506 511
spec 260 261 267
subst 432 466 433 512 513
subst 432 433 426 464 514
* 239 6
* 239 132
= 517 240
= 132 1
+ 5 51
= 25 42
spec 15 5 206
spec 521 51 522
+ 17 51
= 1 524
= 524 1
+ 5 0
s 527
+ 17 0
s 529
= 530 149
add0 5
law 532
refl 528
law 534
subst 531 527 5 533 535
addS 5 0
law 537
subst 526 528 6 536 538
refl 520
law 540
subst 525 520 6 539 541
subst 519 520 261 523 542
refl 516
law 544
subst 518 6 261 543 545
* 1 132
= 393 547
refl 416
law 549
subst 548 180 239 286 550
subst 428 516 429 546 551
subst 428 429 426 515 552
subst 427 416 426 553 550
+ 425 51
+ 17 17
+ 51 556
+ 557 51
= 558 1
+ 424 51
+ 51 560
+ 556 51
+ 51 562
= 563 440
= 562 1
+ 5 520
+ 17 524
= 567 25
refl 566
law 569
subst 568 520 261 523 570
+ 556 1
+ 17 25
= 572 573
+ 98 5
+ 575 1
= 576 445
all 577
spec 23 5 206
spec 578 5 579
spec 574 51 580
subst 565 566 436 571 581
subst 565 436 425 451 582
refl 561
law 584
subst 564 560 425 583 585
+ 557 1
+ 51 572
= 587 588
spec 460 424 461
spec 589 51 590
subst 559 561 426 586 591
s 425
= 1 558
+ 425 0
s 595
+ 557 0
s 597
= 598 149
add0 425
law 600
refl 596
law 602
subst 599 595 425 601 603
addS 425 0
law 605
subst 559 596 593 604 606
refl 555
law 608
subst 594 555 593 607 609
= 343 149
= 326 1
+ 1 51
= 326 613
= 325 1
* 239 17
= 616 1
+ 476 476
= 618 1
+ 17 476
= 620 25
refl 248
law 622
subst 621 244 5 482 623
= 618 486
refl 245
law 626
subst 625 244 5 482 627
subst 619 248 424 624 628
spec 260 5 267
subst 617 245 424 629 630
* 1 17
= 325 632
refl 182
law 634
subst 633 180 239 286 635
subst 615 241 424 631 636
refl 183
law 638
subst 614 182 424 637 639
subst 612 560 425 583 640
refl 389
law 642
subst 611 183 425 641 643
subst 420 593 555 610 644
subst 420 555 426 592 645
subst 420 426 416 554 646
mp 419 423 647
mp 402 418 648
+ 182 1
= 650 326
imp 651 80
all 652
imp 653 80
= 394 182
imp 655 80
all 656
imp 657 80
= 409 325
imp 659 80
all 660
imp 661 80
+ 325 1
= 663 5
imp 664 80
all 665
imp 666 80
imp 667 413
imp 662 668
s 113
* 180 670
+ 671 1
= 672 17
imp 673 80
all 674
imp 675 80
= 672 5
imp 677 80
all 678
imp 679 80
imp 94 680
imp 676 681
all 682
spec 111 416 206
spec 683 181 684
spec 669 183 685
+ 180 1
= 687 180
imp 688 80
all 689
imp 690 80
+ 403 1
= 692 5
imp 693 80
all 694
imp 695 80
= 409 182
imp 697 80
all 698
imp 699 80
imp 696 700
imp 691 701
= 663 182
imp 703 80
all 704
imp 705 80
imp 94 706
imp 691 707
all 708
= 687 98
imp 710 80
all 711
imp 712 80
= 663 121
imp 714 80
all 715
imp 716 80
imp 94 717
imp 713 718
all 719
all 720
spec 130 180 206
spec 721 180 722
spec 709 6 723
spec 702 1 724
spec 83 180 206
mp 691 725 726
spec 178 1 206
spec 177 5 728
mp 342 729 206
mp 168 727 730
mp 658 686 731
imp 234 667
spec 96 181 206
spec 733 183 734
mp 184 735 206
mp 654 732 736
mp 398 649 737
mp 348 392 738
spec 83 183 206
mp 354 739 740
mp 348 349 741
mp 80 206 742
intro 743
s 325
+ 745 1
= 746 325
imp 747 80
all 748
imp 749 80
spec 145 182 206
= 663 325
imp 752 80
all 753
imp 754 80
s 355
+ 756 1
= 757 355
imp 758 80
all 759
imp 760 80
+ 355 1
= 762 5
imp 763 80
all 764
imp 765 80
= 757 5
imp 767 80
all 768
imp 769 80
imp 766 770
imp 761 771
s 374
+ 773 1
= 774 17
imp 775 80
all 776
imp 777 80
= 774 5
imp 779 80
all 780
imp 781 80
imp 94 782
imp 778 783
all 784
s 182
spec 111 786 206
spec 785 182 787
spec 772 182 788
= 650 325
imp 790 80
all 791
imp 792 80
= 746 182
imp 794 80
all 795
imp 796 80
= 757 325
imp 798 80
all 799
imp 800 80
imp 667 770
imp 801 802
spec 785 181 787
spec 803 182 804
= 786 181
= 745 1
imp 807 770
spec 96 786 206
spec 808 181 809
subst 308 181 183 206 288
= 1 326
subst 812 183 425 641 639
s 424
= 1 562
+ 424 0
s 816
+ 556 0
s 818
= 819 149
add0 424
law 821
refl 817
law 823
subst 820 816 424 822 824
addS 424 0
law 826
subst 565 817 814 825 827
refl 560
law 829
subst 815 560 814 828 830
= 745 149
refl 786
law 833
subst 832 182 424 637 834
subst 807 814 560 831 835
subst 807 560 425 583 836
subst 807 425 183 813 837
subst 807 183 181 811 838
mp 806 810 839
mp 797 805 840
spec 709 1 723
spec 708 5 842
mp 691 843 726
mp 160 844 206
mp 793 841 845
mp 750 789 846
spec 83 182 206
mp 755 847 848
mp 750 751 849
mp 80 206 850
intro 851
mp 342 744 852
intro 853
dne 854
intro 855
gen 856
gen 857
mp 187 341 858
intro 859
= 1 5
imp 861 80
spec 171 1 206
spec 170 5 863
imp 107 80
= 8 98
imp 866 80
all 867
imp 868 80
imp 865 869
spec 162 5 206
spec 870 1 871
mp 156 872 206
mp 160 864 873
imp 307 107
spec 96 5 206
spec 875 1 876
refl 1
law 878
subst 861 1 5 206 879
mp 90 877 880
mp 94 206 881
intro 882
mp 862 874 883
intro 884
gen 885
gen 886
mp 179 860 887
intro 888
= 692 17
imp 890 80
all 891
imp 892 80
spec 154 1 206
mp 148 894 206
+ 670 1
= 896 98
imp 897 80
all 898
imp 899 80
spec 898 1 206
+ 670 5
= 902 1
= 1 98
+ 113 17
= 1 905
refl 575
law 907
subst 906 575 17 206 908
refl 17
law 910
subst 904 17 575 909 911
= 902 114
subst 235 5 149 206 237
+ 1 98
+ 51 915
+ 98 149
+ 113 6
= 1 918
= 918 1
+ 98 440
+ 113 261
= 922 1
+ 51 99
+ 113 5
+ 51 925
= 926 440
+ 1 113
= 114 928
spec 15 98 206
spec 929 1 930
refl 924
law 932
subst 927 99 915 931 933
+ 113 440
+ 51 114
= 935 936
v n5
+ 938 8
+ 938 1
+ 5 940
= 939 941
all 942
spec 34 98 206
spec 943 51 944
spec 937 1 945
subst 923 924 916 934 946
= 918 114
= 6 1
spec 15 1 206
spec 14 51 950
= 1 520
= 520 1
+ 1 0
s 954
= 528 149
add0 1
law 957
refl 955
law 959
subst 956 954 1 958 960
addS 1 0
law 962
subst 953 955 149 961 963
refl 613
law 965
subst 952 613 149 964 966
subst 949 613 440 951 967
refl 917
law 969
subst 948 149 440 968 970
subst 920 921 916 947 971
subst 919 917 916 972 970
+ 51 98
+ 974 1
+ 51 113
+ 976 5
= 977 1
+ 976 1
= 979 936
spec 460 98 461
spec 980 1 981
subst 978 924 916 934 982
= 902 13
= 670 1
+ 98 51
spec 929 51 930
+ 113 51
= 1 988
= 988 1
+ 98 0
s 991
+ 113 0
s 993
= 994 149
add0 98
law 996
refl 992
law 998
subst 995 991 98 997 999
addS 98 0
law 1001
subst 990 992 403 1000 1002
refl 986
law 1004
subst 989 986 403 1003 1005
subst 985 986 974 987 1006
refl 692
law 1008
subst 984 403 974 1007 1009
subst 903 975 916 983 1010
subst 903 916 917 973 1011
subst 913 149 5 914 1012
subst 903 575 17 912 1013
mp 890 901 1014
intro 1015
mp 900 206 1016
intro 1017
gen 1018
mp 152 895 1019
intro 1020
dne 1021
mp 893 206 1022
intro 1023
= 98 1
= 98 99
subst 861 1 0 206 879
= 1 991
add0 17
law 1029
refl 529
law 1031
subst 1028 529 17 1030 1032
subst 1026 0 1 1027 1033
subst 1025 25 5 206 1034
mp 37 206 1035
intro 1036
dne 1037
mp 893 206 1038
intro 1039
mp 148 1024 1040
intro 1041
dne 1042
mp 893 206 1043
intro 1044
gen 1045
mp 93 206 1046
intro 1047
dne 1048
intro 1049
intro 1050
gen 1051
gen 1052
mp 172 889 1053
intro 1054
imp 168 80
= 8 132
imp 1057 80
all 1058
imp 1059 80
imp 1056 1060
all 1061
imp 162 1062
all 1063
imp 88 80
= 8 0
imp 1066 80
all 1067
imp 1068 80
imp 1065 1069
all 1070
ind 162
spec 88 1 206
mp 88 206 1073
intro 1074
dne 1075
intro 1076
gen 1077
mp 1071 1072 1078
= 25 403
imp 1080 80
all 1081
imp 1082 80
= 8 670
imp 1084 80
all 1085
imp 1086 80
spec 139 1 206
spec 138 17 1088
= 114 5
imp 1090 80
all 1091
imp 1092 80
imp 1093 80
= 8 113
imp 1095 80
all 1096
imp 1097 80
imp 1094 1098
spec 1099 1 206
= 896 5
imp 1101 80
all 1102
imp 1103 80
= 896 6
imp 1105 80
all 1106
imp 1107 80
imp 1093 1108
spec 139 17 206
spec 1109 1 1110
mp 107 1111 206
subst 1104 149 5 914 1112
mp 893 206 1113
intro 1114
mp 865 1100 1115
mp 869 1089 1116
subst 1087 149 5 914 1117
mp 1083 206 1118
intro 1119
gen 1120
mp 152 895 1121
intro 1122
dne 1123
mp 1060 206 1124
intro 1125
= 8 403
imp 1127 80
all 1128
imp 1129 80
spec 88 6 206
subst 1130 0 1 1027 1131
mp 1060 206 1132
intro 1133
mp 148 1126 1134
intro 1135
dne 1136
intro 1137
gen 1138
intro 1139
gen 1140
mp 1064 1079 1141
mp 163 1055 1142
intro 1143
= 149 0
imp 1145 80
= 6 149
imp 1147 80
all 1148
imp 1149 80
imp 1146 1150
imp 154 1151
all 1152
= 0 0
imp 1154 80
= 0 149
imp 1156 80
all 1157
imp 1158 80
imp 1155 1159
ind 154
refl 0
law 1162
mp 1154 206 1163
intro 1164
dne 1165
intro 1166
mp 1160 1161 1167
= 149 149
spec 1148 1 206
refl 149
law 1171
mp 1169 1170 1172
intro 1173
intro 1174
intro 1175
gen 1176
mp 1153 1168 1177
mp 155 1144 1178
intro 1179
nz 1
law 1181
+ 5 149
= 1183 527
+ 1 6
= 1185 954
= 6 0
imp 1186 1187
+ 1 132
= 1189 13
= 132 5
imp 1190 1191
all 1192
spec 46 149 206
spec 1193 0 1194
spec 1188 5 1195
+ 17 6
= 1197 1
+ 132 5
= 1199 1
= 1 529
refl 527
law 1202
subst 1201 527 5 533 1203
subst 1200 5 527 1204 206
+ 51 13
= 1 1199
+ 430 5
= 1208 1
+ 51 18
= 1210 440
spec 521 1 522
refl 458
law 1213
subst 1211 8 13 1212 1214
spec 456 1 462
subst 1209 458 1206 1215 1216
= 1199 13
refl 7
law 1219
subst 1218 6 261 543 1220
subst 1200 457 1206 1217 1221
subst 1207 7 1206 1222 1220
+ 5 440
+ 17 261
= 1225 1
spec 444 1 450
subst 1226 458 1206 1215 1227
= 1197 25
refl 1183
law 1230
subst 1229 149 440 968 1231
subst 1198 1224 1206 1228 1232
subst 1198 1206 7 1223 1233
subst 1198 7 527 1205 1234
mp 1184 1196 1235
mp 1145 1182 1236
mp 80 206 1237
intro 1238
gen 1239
mp 143 206 1240
intro 1241
dne 1242
intro 1243
gen 1244
mp 146 1180 1245
intro 1246
= 692 132
imp 1248 80
all 1249
imp 1250 80
spec 1249 1 206
+ 403 5
= 1253 149
= 1 575
refl 25
law 1256
subst 1255 25 5 206 1257
subst 235 5 25 1258 237
= 1253 1
+ 51 42
s 25
s 575
= 1 1263
= 1263 1
+ 42 51
+ 5 98
+ 1267 51
= 1268 1
+ 1 430
= 1224 458
spec 34 1 206
spec 33 51 1272
spec 1271 17 1273
+ 1 524
+ 5 986
= 1276 8
= 99 915
spec 15 17 206
spec 1278 51 1279
refl 1275
law 1281
subst 1277 524 430 1280 1282
+ 1267 1
= 1284 446
spec 23 1 206
spec 22 17 1286
spec 1285 51 1287
subst 1269 1275 1270 1283 1288
subst 1269 1270 1261 1274 1289
s 42
= 1 1268
+ 42 0
s 1293
+ 1267 0
s 1295
= 1296 149
add0 42
law 1298
refl 1294
law 1300
subst 1297 1293 42 1299 1301
addS 42 0
law 1303
subst 1269 1294 1291 1302 1304
refl 1266
law 1306
subst 1292 1266 1291 1305 1307
= 1263 149
spec 1278 1 1279
refl 1262
law 1311
subst 1309 25 42 1310 1312
subst 1265 1291 1266 1308 1313
subst 1265 1266 1261 1290 1314
subst 1264 1262 1261 1315 1312
+ 974 5
= 1317 1
+ 51 575
= 1319 440
refl 443
law 1321
subst 1320 25 42 1310 1322
= 975 924
spec 460 17 461
spec 1324 1 1325
subst 1318 443 1261 1323 1326
= 1253 13
= 403 1
= 1 986
= 986 1
= 992 149
refl 530
law 1333
subst 1332 529 17 1030 1334
addS 17 0
law 1336
subst 1331 530 132 1335 1337
refl 524
law 1339
subst 1330 524 132 1338 1340
subst 1329 524 430 1280 1341
refl 133
law 1343
subst 1328 132 430 1342 1344
subst 1260 455 1261 1327 1345
subst 1260 1261 1262 1316 1346
subst 1254 25 5 1259 1347
mp 134 1252 1348
intro 1349
mp 1251 206 1350
intro 1351
gen 1352
mp 93 206 1353
intro 1354
dne 1355
intro 1356
gen 1357
gen 1358
mp 140 1247 1359
intro 1360
* 938 98
+ 1362 1
= 1363 119
imp 1364 80
all 1365
imp 1366 80
v n6
* 1368 113
+ 1369 1
= 1370 1362
imp 1371 80
all 1372
imp 1373 80
* 5 98
* 113 1
+ 1375 1376
+ 1362 1377
= 1378 119
spec 1372 1377 206
* 17 113
+ 1381 61
+ 1369 1382
* 1 98
= 1383 1384
+ 938 5
= 1 938
+ 1368 17
= 1 1388
refl 1386
law 1390
subst 1389 1386 113 206 1391
refl 113
law 1393
subst 1387 113 1386 1392 1394
* 1388 5
+ 1381 1396
+ 1369 1397
* 1388 1
= 1398 1399
= 1 925
refl 99
law 1402
subst 1401 99 17 206 1403
subst 904 17 99 1404 911
= 1398 1
* 1 938
* 98 938
+ 1375 1408
+ 1407 1409
+ 61 1410
* 1386 99
* 1388 925
= 1 1413
= 1413 1
+ 5 938
* 1416 915
+ 17 1368
+ 5 113
* 1418 1419
= 1420 1
+ 61 1375
+ 1407 1408
+ 1422 1423
* 5 17
+ 1425 1381
* 5 1368
* 113 1368
+ 1427 1428
+ 1426 1429
= 1430 1
+ 1375 1423
+ 61 1432
+ 1381 1429
+ 1425 1434
+ 1425 1
= 1435 1436
+ 1427 1
+ 1381 1438
+ 1381 1
+ 1427 1440
= 1439 1441
+ 1408 8
+ 1408 1
+ 5 1444
= 1443 1445
all 1446
spec 34 1375 206
spec 1447 1407 1448
spec 1442 1408 1449
refl 1433
law 1451
subst 1437 1432 1410 1450 1452
+ 1426 1
+ 1425 1440
= 1454 1455
* 17 98
+ 1457 5
+ 1458 1
+ 1457 8
= 1459 1460
all 1461
spec 23 61 206
spec 1462 1375 1463
spec 1456 1423 1464
subst 1431 1433 1411 1453 1465
* 5 915
* 938 915
+ 1467 1468
* 17 1419
* 1368 1419
+ 1470 1471
= 1472 1
+ 1422 1468
+ 1426 1471
= 1475 1454
= 1471 1
* 938 1
+ 1478 1362
* 1368 5
+ 1480 1369
= 1481 1
+ 1407 1362
+ 1427 1369
= 1484 1438
* 1368 1
* 1 1368
= 1486 1487
spec 63 938 206
spec 1488 98 1489
refl 1483
law 1491
subst 1485 1362 1408 1490 1492
+ 1 1369
= 1481 1494
spec 1488 1 1489
refl 1479
law 1497
subst 1495 1478 1407 1496 1498
subst 1482 1483 1423 1493 1499
* 1368 8
+ 1480 1486
= 1501 1502
v n7
* 1504 8
* 1504 5
* 1504 1
+ 1506 1507
= 1505 1508
all 1509
spec 71 938 206
spec 1510 1 1511
spec 1503 98 1512
subst 1477 1479 1423 1500 1513
refl 1474
law 1515
subst 1476 1468 1423 1514 1516
+ 1 1471
= 1472 1518
= 1470 1
+ 56 1375
+ 66 1381
+ 1 1381
= 1522 1523
= 67 632
spec 63 5 206
spec 1525 1 1526
refl 1521
law 1528
subst 1524 56 61 1527 1529
* 98 8
* 98 1
+ 121 1532
= 1531 1533
all 1534
spec 71 5 206
spec 1535 1 1536
spec 69 98 1537
subst 1520 1521 1422 1530 1538
refl 1469
law 1540
subst 1519 1467 1422 1539 1541
subst 1473 1474 1424 1517 1542
* 1418 1
+ 67 1486
= 1544 1545
* 575 1
+ 1532 56
= 1547 1548
all 1549
spec 77 5 206
spec 1550 938 1551
spec 1546 915 1552
subst 1421 1469 1424 1543 1553
subst 1421 1424 1411 1466 1554
* 1416 99
* 1418 925
= 1557 1544
refl 1556
law 1559
subst 1558 99 915 931 1560
* 1 925
= 1413 1562
+ 1368 1
+ 1 1368
= 1564 1565
spec 15 938 206
spec 1566 5 1567
refl 1412
law 1569
subst 1563 1386 1416 1568 1570
subst 1415 1556 1417 1561 1571
subst 1415 1417 1411 1555 1572
subst 1414 1412 1411 1573 1570
+ 1407 1375
+ 61 1575
+ 1408 1576
+ 1427 1381
+ 1425 1578
+ 1428 1579
= 1580 1
+ 1408 1575
+ 61 1582
+ 1428 1578
+ 1425 1584
= 1585 1436
= 1584 1
+ 1408 1375
+ 1407 1588
+ 1428 1381
+ 1427 1590
= 1591 1438
+ 1428 1
+ 1 1428
= 1593 1594
spec 15 1408 206
spec 1595 1375 1596
refl 1589
law 1598
subst 1592 1588 1409 1597 1599
+ 1428 1438
+ 1427 1593
= 1601 1602
* 938 1504
+ 1604 8
+ 1604 1
+ 5 1606
= 1605 1607
all 1608
spec 34 1408 206
spec 1609 1407 1610
spec 1603 1375 1611
subst 1587 1589 1410 1600 1612
refl 1583
law 1614
subst 1586 1582 1410 1613 1615
+ 1428 1436
+ 1425 1593
= 1617 1618
spec 1609 61 1610
spec 1619 1575 1620
subst 1581 1583 1411 1616 1621
* 1386 1
+ 1375 1623
+ 1408 1624
+ 1428 1397
= 1626 1593
= 1397 1
+ 61 1407
+ 1375 1629
+ 1425 1427
+ 1381 1631
= 1632 1
+ 1375 1407
+ 61 1634
+ 1381 1427
+ 1425 1636
= 1637 1436
= 1440 1523
spec 15 1375 206
spec 1639 1407 1640
refl 1635
law 1642
subst 1638 1634 1575 1641 1643
+ 1381 1436
= 1645 1455
spec 1447 61 1448
spec 1646 1407 1647
subst 1633 1635 1576 1644 1648
= 1397 1440
= 1396 1
* 1416 1
* 1418 5
= 1653 1
+ 56 1478
+ 66 1480
= 1656 1
+ 61 1478
+ 1425 1480
= 1659 1436
refl 1658
law 1661
subst 1660 1478 1407 1496 1662
+ 1 1480
= 1656 1664
refl 1655
law 1666
subst 1665 56 61 1527 1667
subst 1657 1658 1629 1663 1668
spec 1546 1 1552
subst 1654 1655 1629 1669 1670
= 1396 61
refl 1623
law 1673
subst 1672 1386 1416 1568 1674
subst 1651 1652 1629 1671 1675
refl 1624
law 1677
subst 1650 1623 1629 1676 1678
subst 1628 1630 1576 1649 1679
refl 1625
law 1681
subst 1627 1624 1576 1680 1682
+ 1 1397
= 1398 1684
+ 1362 1624
refl 1686
law 1687
subst 1685 1362 1408 1490 1688
subst 1406 1625 1577 1683 1689
subst 1406 1577 1411 1622 1690
subst 1406 1411 1412 1574 1691
subst 1400 99 17 1405 1692
subst 1385 1386 113 1395 1693
mp 1379 1380 1694
intro 1695
mp 1374 206 1696
intro 1697
gen 1698
mp 102 206 1699
intro 1700
dne 1701
mp 1367 206 1702
intro 1703
gen 1704
mp 117 206 1705
intro 1706
dne 1707
intro 1708
intro 1709
gen 1710
gen 1711
gen 1712
gen 1713
mp 131 1361 1714
intro 1715
= 114 17
imp 1717 80
all 1718
imp 1719 80
= 940 98
imp 1721 80
all 1722
imp 1723 80
+ 113 8
= 1725 17
spec 1722 8 206
+ 938 18
= 1728 1
= 1728 13
= 1 113
+ 938 17
= 1 1732
refl 925
law 1734
subst 1733 925 98 206 1735
refl 98
law 1737
subst 1731 98 925 1736 1738
+ 1 1419
+ 925 1
+ 1732 5
= 1 1742
= 1742 1
+ 1419 1
+ 17 938
+ 1746 5
= 1747 1
+ 5 928
spec 448 1 449
spec 32 113 1750
+ 5 114
+ 17 1386
= 1753 25
+ 1 938
= 940 1755
spec 15 113 206
spec 1756 1 1757
refl 1752
law 1759
subst 1754 114 928 1758 1760
+ 1746 1
+ 17 940
= 1762 1763
spec 578 113 579
spec 1764 1 1765
subst 1748 1752 1749 1761 1766
subst 1748 1749 1740 1751 1767
= 1742 13
spec 1756 5 1757
refl 1741
law 1771
subst 1769 925 1419 1770 1772
subst 1744 1745 1740 1768 1773
subst 1743 1741 1740 1774 1772
+ 113 13
+ 5 17
+ 938 1777
= 1778 1
+ 1 925
+ 5 1732
= 1781 8
refl 1780
law 1783
subst 1782 925 1419 1770 1784
+ 1368 8
+ 5 1564
= 1786 1787
all 1788
spec 34 113 206
spec 1789 1 1790
spec 942 5 1791
subst 1779 1780 1740 1785 1792
= 1728 940
refl 1725
law 1795
subst 1794 8 13 1212 1796
subst 1729 1776 1740 1793 1797
subst 1729 1740 1741 1775 1798
subst 1730 925 98 1739 1799
subst 1729 99 17 1405 1800
mp 1726 1727 1801
intro 1802
mp 1724 206 1803
intro 1804
gen 1805
mp 102 206 1806
intro 1807
dne 1808
mp 1720 206 1809
intro 1810
gen 1811
mp 102 206 1812
intro 1813
dne 1814
intro 1815
intro 1816
gen 1817
gen 1818
gen 1819
mp 112 1716 1820
intro 1821
= 527 1
spec 92 0 206
= 529 1
subst 1825 5 1 206 533
mp 1823 1824 1826
intro 1827
intro 1828
gen 1829
gen 1830
mp 97 1822 1831
intro 1832
spec 86 1 206
spec 3 1 206
mp 3 1834 1835
intro 1836
gen 1837
mp 89 1833 1838
intro 1839
= 954 1
spec 81 0 206
mp 1841 1842 958
intro 1843
gen 1844
mp 84 1840 1845
intro 1846
+ 98 17
* 1848 5
= 1849 1
* 1 18
* 5 1848
= 1852 1
+ 632 61
+ 1375 1425
= 1855 1
+ 67 61
+ 121 1425
+ 121 1
= 1858 1859
spec 63 1 206
spec 62 5 1861
refl 1857
law 1863
subst 1860 61 56 1862 1864
+ 1 1425
= 1855 1866
spec 62 17 1861
refl 1854
law 1869
subst 1867 632 67 1868 1870
subst 1856 1857 74 1865 1871
* 5 99
+ 1375 56
= 1873 1874
spec 71 1 206
spec 70 17 1876
spec 1875 5 1877
subst 1853 1854 74 1872 1878
* 1848 1
* 1 1848
= 1880 1881
spec 63 18 206
spec 1882 1 1883
subst 1850 1851 74 1879 1884
gen 1885
gen 1886
gen 1887
mp 78 1847 1888
intro 1889
* 17 1183
* 17 149
+ 66 1892
= 1891 1893
imp 69 1894
all 1895
* 5 954
* 5 0
+ 56 1898
= 1897 1899
ind 69
* 17 527
= 1902 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1906 1907
* 17 0
= 1 1909
mul0 5
law 1911
refl 1898
law 1913
subst 1910 1898 0 1912 1914
refl 1905
law 1916
subst 1908 0 1898 1915 1917
= 1 1906
add0 56
law 1920
subst 1919 1905 56 1921 1917
subst 1904 1905 1899 1918 1922
= 1902 67
refl 1897
law 1925
subst 1924 954 1 958 1926
subst 1903 56 1899 1923 1927
mp 1900 1901 1928
* 98 1197
= 1930 1
* 17 9
s 18
* 98 1933
= 1934 1
+ 65 17
* 98 18
+ 1937 98
= 1938 1
+ 68 17
* 98 17
+ 1941 121
+ 1942 98
= 1943 1
+ 67 17
+ 66 1945
+ 121 98
+ 1941 1947
+ 1941 1
= 1948 1949
* 98 6
= 1 1951
mulS 17 1
law 1953
refl 1892
law 1955
subst 1952 1892 1945 1954 1956
refl 1946
law 1958
subst 1950 1945 1892 1957 1959
+ 1942 1
+ 1941 1859
= 1961 1962
* 113 98
+ 1964 5
+ 1965 1
+ 1964 8
= 1966 1967
all 1968
spec 23 66 206
spec 1969 67 1970
spec 1963 17 1971
subst 1944 1946 1893 1960 1972
= 1938 915
refl 1936
law 1975
subst 1974 65 68 206 1976
subst 1939 1940 1893 1973 1977
mulS 17 8
law 1979
subst 1935 1936 1893 1978 1980
= 1930 1532
addS 5 1
law 1983
refl 1891
law 1985
subst 1982 1183 9 1984 1986
subst 1931 1932 1893 1981 1987
intro 1988
gen 1989
mp 1896 1929 1990
gen 1991
gen 1992
mp 72 1890 1993
intro 1994
* 5 149
* 149 5
= 1996 1997
imp 62 1998
all 1999
* 1 0
= 2001 48
ind 62
= 1898 1
* 0 5
= 1 2005
spec 49 1 206
refl 48
law 2008
subst 2006 48 0 2007 2009
mul0 1
law 2011
subst 2004 0 48 2010 2012
mp 2002 2003 2013
* 17 6
= 2015 1
+ 56 5
+ 66 17
= 2018 1
+ 61 5
* 6 17
= 1 2021
spec 59 1 206
spec 58 5 2023
refl 1997
law 2025
subst 2022 1997 2020 2024 2026
= 2018 42
refl 2017
law 2029
subst 2028 56 61 206 2030
subst 2019 2020 1997 2027 2031
mulS 5 1
law 2033
subst 2016 2017 1997 2032 2034
intro 2035
gen 2036
mp 2000 2014 2037
gen 2038
mp 64 1995 2039
intro 2040
* 6 149
+ 1996 149
= 2042 2043
imp 58 2044
all 2045
* 149 0
+ 2001 0
= 2047 2048
ind 58
* 6 0
= 2051 1
= 0 1
+ 1898 0
= 1 2054
add0 2001
law 2056
refl 2048
law 2058
subst 2055 2048 2001 2057 2059
= 1 1898
refl 2001
law 2062
subst 2061 2001 0 2012 2063
subst 2053 2001 2048 2060 2064
mul0 149
law 2066
subst 2052 0 2048 2065 2067
mp 2049 2050 2068
* 132 6
= 2070 1
+ 55 6
* 132 5
+ 2073 132
= 2074 1
+ 57 6
+ 66 5
+ 2077 132
= 2078 1
+ 57 5
s 2080
+ 2077 17
s 2082
= 2083 1
+ 2017 1
s 2085
+ 2018 5
s 2087
= 2088 1
+ 2017 149
+ 2018 6
= 2091 1185
= 1 2015
refl 1996
law 2094
subst 2093 1996 2017 2034 2095
refl 2090
law 2097
subst 2092 2017 1996 2096 2098
= 1 2091
addS 2017 1
law 2101
subst 2100 2090 2086 2102 2098
subst 2089 2090 2043 2099 2103
= 2083 149
+ 2077 1
+ 1907 5
= 2106 2107
+ 1941 5
+ 2109 1
+ 1949 5
= 2110 2111
all 2112
spec 29 56 206
spec 2113 1 2114
spec 2108 5 2115
refl 2081
law 2117
subst 2105 2080 2085 2116 2118
subst 2084 2086 2043 2104 2119
addS 57 5
law 2121
subst 2079 2081 2043 2120 2122
= 2074 1189
refl 2072
law 2125
subst 2124 55 57 206 2126
subst 2075 2076 2043 2123 2127
mulS 6 1
law 2129
subst 2071 2072 2043 2128 2130
intro 2131
gen 2132
mp 2046 2069 2133
gen 2134
mp 60 2041 2135
intro 2136
* 51 149
= 2138 149
imp 53 2139
all 2140
* 51 0
= 2142 0
ind 53
mul0 51
law 2145
mp 2143 2144 2146
* 51 6
= 2148 1
+ 52 51
+ 244 51
= 2151 1
+ 52 0
s 2153
+ 244 0
s 2155
= 2156 1
s 52
s 244
= 2159 149
refl 2158
law 2161
subst 2160 52 1 206 2162
= 2156 149
add0 52
law 2165
refl 2154
law 2167
subst 2164 2153 52 2166 2168
subst 2157 2158 149 2163 2169
addS 52 0
law 2171
subst 2152 2154 149 2170 2172
mulS 51 1
law 2174
subst 2149 2150 149 2173 2175
intro 2176
gen 2177
mp 2141 2147 2178
mp 54 2137 2179
intro 2180
* 0 149
= 2182 0
imp 49 2183
all 2184
* 0 0
= 2186 0
ind 49
mul0 0
law 2189
mp 2187 2188 2190
* 0 6
= 2192 1
+ 48 0
+ 2005 0
= 2195 1
add0 48
law 2197
subst 2196 48 0 206 2198
mulS 0 1
law 2200
subst 2193 2194 0 2199 2201
intro 2202
gen 2203
mp 2185 2191 2204
mp 50 2181 2205
intro 2206
= 99 25
= 98 17
imp 2208 2209
= 114 8
= 113 5
imp 2211 2212
all 2213
spec 40 17 206
spec 2214 5 2215
spec 2210 1 2216
= 575 1
= 1267 1
spec 14 5 950
subst 2219 13 8 2220 206
subst 2218 42 8 2221 1310
mp 36 2217 2222
intro 2223
gen 2224
gen 2225
gen 2226
mp 47 2207 2227
intro 2228
+ 17 149
= 2230 1183
imp 2231 37
imp 38 2232
all 2233
= 527 954
imp 2235 90
ind 38
subst 1825 954 1 958 206
subst 307 527 1 2238 1204
intro 2239
mp 2236 2237 2240
= 1262 9
inj 25 8
law 2243
+ 98 6
= 2245 1
subst 2246 1183 9 1984 206
= 1 2245
addS 17 1
law 2249
refl 2230
law 2251
subst 2248 2230 1262 2250 2252
subst 1265 2230 9 2247 2253
mp 2242 2244 2254
mp 36 206 2255
intro 2256
intro 2257
gen 2258
mp 2234 2241 2259
gen 2260
gen 2261
mp 41 2229 2262
intro 2263
+ 98 18
= 2265 1
+ 1848 5
= 2267 1
+ 1777 1
+ 17 98
+ 2270 1
+ 17 99
= 2271 2272
spec 578 17 579
spec 2273 1 2274
= 2267 13
spec 1278 5 1279
refl 19
law 2278
subst 2276 18 1777 2277 2279
subst 2268 2269 31 2275 2280
= 1 2267
+ 1848 1
+ 98 25
= 2283 2284
= 1741 1725
all 2286
spec 23 17 206
spec 2287 5 2288
spec 2285 1 2289
subst 2282 19 20 2290 2279
subst 2266 19 31 2281 2291
gen 2292
gen 2293
gen 2294
mp 35 2264 2295
intro 2296
+ 17 13
+ 575 17
= 1 2299
spec 2287 1 2288
spec 577 5 2301
refl 26
law 2303
subst 2300 26 2298 2302 2304
= 2265 99
refl 20
law 2307
subst 2306 8 13 1212 2308
subst 2266 2298 26 2305 2309
subst 2268 20 26 2310 2290
gen 2311
gen 2312
gen 2313
mp 30 2297 2314
intro 2315
+ 18 149
+ 17 1183
= 2317 2318
imp 21 2319
all 2320
+ 8 0
+ 5 954
= 2322 2323
ind 21
+ 18 0
= 2326 1
= 18 25
= 1 527
refl 954
law 2330
subst 2329 954 1 958 2331
refl 8
law 2333
subst 2328 1 954 2332 2334
add0 8
law 2336
subst 2327 8 2323 2335 2337
mp 2324 2325 2338
+ 1848 6
= 2340 1
s 19
s 2267
= 2343 1
s 20
s 2265
= 2346 1
+ 17 9
+ 98 1933
= 2349 99
= 1 1197
subst 2351 1183 9 1984 1231
refl 2348
law 2353
subst 2350 9 1183 2352 2354
= 1 2349
addS 17 8
law 2357
subst 2356 2348 2345 2358 2354
subst 2347 2348 2318 2355 2359
= 2343 149
refl 2342
law 2362
subst 2361 19 20 206 2363
subst 2344 2345 2318 2360 2364
addS 18 1
law 2366
subst 2341 2342 2318 2365 2367
intro 2368
gen 2369
mp 2321 2339 2370
gen 2371
gen 2372
mp 24 2316 2373
intro 2374
+ 149 5
= 1183 2376
imp 14 2377
all 2378
= 954 2
ind 14
+ 0 5
= 1 2382
refl 2
law 2384
subst 2383 2 1 1835 2385
subst 1823 1 2 2386 958
mp 2380 2381 2387
= 1933 1
s 13
+ 6 17
= 1 2391
spec 11 1 206
spec 10 5 2393
refl 2376
law 2395
subst 2392 2376 2390 2394 2396
= 1933 149
refl 9
law 2399
subst 2398 8 13 206 2400
subst 2389 2390 2376 2397 2401
subst 1198 9 2376 2402 1984
intro 2403
gen 2404
mp 2379 2388 2405
gen 2406
mp 16 2375 2407
intro 2408
+ 6 149
s 1183
= 2410 2411
imp 10 2412
all 2413
+ 149 0
= 2415 955
ind 10
+ 6 0
= 2418 1
subst 1147 1 954 2332 1172
add0 149
law 2421
subst 2419 149 955 2420 2422
mp 2416 2417 2423
+ 132 6
= 2425 1
s 7
s 1199
= 2428 1
s 9
s 1933
= 2431 149
refl 2430
law 2433
subst 2432 9 1183 2352 2434
= 2428 149
refl 2427
law 2437
subst 2436 7 9 206 2438
subst 2429 2430 2411 2435 2439
addS 6 1
law 2441
subst 2426 2427 2411 2440 2442
intro 2443
gen 2444
mp 2414 2424 2445
gen 2446
mp 12 2409 2447
intro 2448
+ 0 149
= 2450 149
imp 3 2451
all 2452
+ 0 0
= 2454 0
ind 3
add0 0
law 2457
mp 2455 2456 2458
+ 0 6
= 2460 1
s 2
s 2382
= 2463 149
refl 2462
law 2465
subst 2464 2 1 206 2466
addS 0 1
law 2468
subst 2461 2462 149 2467 2469
intro 2470
gen 2471
mp 2453 2459 2472
mp 4 2449 2473"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1)) → False)) → False) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1))) → False)) :=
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
