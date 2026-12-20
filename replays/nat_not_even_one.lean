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
+ 2 2
= 1 3
bot
imp 4 5
all 6
imp 7 5
imp 8 5"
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
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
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
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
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
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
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
+ 17 275
= 298 665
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
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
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
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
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
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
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
imp 527 793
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
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
imp 225 249
= 237 51
imp 844 83
all 845
imp 846 83
imp 847 83
imp 235 848
imp 849 83
imp 231 850
imp 851 83
imp 843 852
imp 853 83
imp 854 249
all 855
= 51 254
imp 857 83
all 858
imp 859 83
imp 860 83
imp 861 856
imp 856 861
imp 863 83
imp 862 864
hyp
spec 841 51 866
mp 863 866 866
intro 868
intro 869
mp 865 867 870
intro 871
dne 872
+ 224 1
= 874 224
imp 875 83
all 876
imp 877 83
* 224 5
+ 51 879
+ 51 236
= 880 881
imp 882 83
all 883
imp 884 83
imp 885 83
all 886
imp 887 83
+ 51 69
+ 51 70
= 889 890
imp 891 83
all 892
imp 893 83
imp 894 83
all 895
imp 896 83
= 874 5
imp 898 83
all 899
imp 900 83
imp 382 249
= 516 51
imp 903 83
all 904
imp 905 83
imp 906 83
imp 427 907
imp 908 83
imp 414 909
imp 910 83
imp 902 911
imp 912 83
imp 913 249
all 914
imp 901 915
imp 897 916
= 889 799
imp 918 83
all 919
imp 920 83
imp 921 83
all 922
imp 923 83
imp 913 514
all 925
imp 185 926
imp 924 927
all 928
spec 824 51 866
spec 929 51 930
spec 917 224 931
+ 17 879
+ 17 236
= 933 934
imp 935 83
all 936
imp 937 83
imp 938 83
all 939
imp 940 83
spec 673 224 866
spec 941 51 942
mp 888 932 943
+ 224 0
= 945 224
spec 876 0 866
= 945 1
+ 51 51
= 1 224
= 1 949
= 949 1
+ 51 0
s 953
= 954 192
add0 51
law 956
refl 954
law 958
subst 955 953 51 957 959
addS 51 0
law 961
subst 952 954 224 960 962
refl 949
law 964
subst 951 949 224 963 965
refl 224
law 967
subst 950 224 949 966 968
+ 949 0
add0 949
law 971
+ 1 0
= 945 973
refl 945
law 975
subst 974 224 949 966 976
subst 948 970 949 972 977
subst 948 949 224 969 978
mp 946 947 979
intro 980
mp 878 944 981
mp 856 873 982
intro 983
imp 225 514
= 237 111
imp 986 83
all 987
imp 988 83
imp 989 83
imp 235 990
imp 991 83
imp 231 992
imp 993 83
imp 985 994
imp 995 83
imp 996 250
spec 252 5 866
spec 997 1 998
mp 248 999 866
= 17 254
imp 1001 83
all 1002
imp 1003 83
= 236 17
imp 1005 83
all 1006
imp 1007 83
imp 1004 1008
imp 1008 1004
imp 1010 83
imp 1009 1011
spec 267 5 866
mp 1010 866 866
intro 1014
intro 1015
mp 1012 1013 1016
intro 1017
dne 1018
imp 190 1008
imp 1008 190
imp 1021 83
imp 1020 1022
= 236 111
imp 1024 83
all 1025
imp 1026 83
imp 190 1027
imp 1027 190
imp 1029 83
imp 1028 1030
imp 1031 83
imp 996 1032
= 70 126
imp 1034 83
all 1035
imp 1036 83
imp 190 1037
imp 1037 190
imp 1039 83
imp 1038 1040
imp 1041 83
imp 818 1042
all 1043
spec 796 5 866
spec 1044 224 1045
spec 1033 1 1046
mp 248 1047 866
mp 1020 866 866
intro 1049
intro 1050
mp 1023 1048 1051
intro 1052
dne 1053
mp 190 1054 866
mp 1008 1019 1055
mp 1004 866 1056
intro 1057
mp 191 1000 1058
intro 1059
gen 1060
intro 1061
mp 837 866 1062
imp 248 83
all 1064
spec 548 1 866
spec 547 224 1066
= 0 51
= 218 51
imp 1069 83
all 1070
imp 1071 83
= 0 1
imp 1073 83
imp 341 1074
spec 188 0 866
spec 1075 51 1076
spec 222 0 866
mp 1072 1077 1078
imp 996 249
spec 1080 1 866
mp 248 1081 866
imp 996 190
all 1083
imp 1004 1084
imp 1084 1004
imp 1086 83
imp 1085 1087
spec 832 5 866
mp 1085 866 866
intro 1090
intro 1091
mp 1088 1089 1092
intro 1093
dne 1094
mp 1004 1095 866
spec 1083 1 1096
mp 248 1097 866
refl 1
law 1099
subst 226 1 0 1098 1100
subst 1073 1 51 1082 1101
mp 1068 1079 1102
mp 83 866 1103
intro 1104
gen 1105
mp 1065 1067 1106
intro 1107
dne 1108
intro 1109
intro 1110
mp 838 1063 1111
intro 1112
gen 1113
mp 842 984 1114
intro 1115
+ 0 236
= 933 1117
imp 1118 83
all 1119
imp 1120 83
imp 1121 83
all 1122
imp 1123 83
+ 111 69
+ 0 70
= 1125 1126
imp 1127 83
all 1128
imp 1129 83
imp 1130 83
all 1131
imp 1132 83
imp 527 190
all 1134
imp 341 1135
imp 1133 1136
spec 824 1 866
spec 823 0 1138
spec 1137 224 1139
imp 262 1124
spec 594 224 866
spec 1141 1 1142
spec 267 1 866
mp 263 866 866
intro 1145
intro 1146
mp 266 1144 1147
intro 1148
dne 1149
mp 258 1150 866
mp 262 1143 1151
mp 1124 1140 1152
= 949 224
spec 229 51 866
mp 1154 1155 969
intro 1156
mp 231 1153 1157
intro 1158
mp 828 866 1159
mp 264 866 866
intro 1161
intro 1162
mp 266 1144 1163
intro 1164
dne 1165
imp 1124 262
spec 312 224 866
spec 1167 1 1168
+ 111 879
= 1170 1117
imp 1171 83
all 1172
imp 1173 83
imp 1174 83
all 1175
imp 1176 83
+ 126 879
= 1178 934
imp 1179 83
all 1180
imp 1181 83
imp 1182 83
all 1183
imp 1184 83
spec 1083 1 866
mp 248 1186 866
+ 111 236
= 933 1188
imp 1189 83
all 1190
imp 1191 83
imp 1192 83
all 1193
imp 1194 83
= 1170 934
imp 1196 83
all 1197
imp 1198 83
imp 1199 83
all 1200
imp 1201 83
imp 1202 1195
all 1203
spec 336 224 866
spec 1204 1 1205
spec 1203 5 1206
+ 126 236
= 933 1208
imp 1209 83
all 1210
imp 1211 83
imp 1212 83
all 1213
imp 1214 83
imp 996 1215
+ 433 275
= 298 1217
imp 1218 83
all 1219
imp 1220 83
imp 1221 83
all 1222
imp 1223 83
imp 818 1224
all 1225
spec 538 5 866
spec 1226 224 1227
spec 1216 1 1228
mp 248 1229 866
mp 1195 1207 1230
subst 1185 1 0 1187 1231
mp 1177 866 1232
intro 1233
gen 1234
mp 1065 1067 1235
intro 1236
dne 1237
mp 1124 1169 1238
mp 262 1166 1239
intro 1240
mp 829 1160 1241
intro 1242
gen 1243
mp 833 1116 1244
intro 1245
= 454 17
imp 1247 83
all 1248
imp 1249 83
= 168 126
imp 1251 83
all 1252
imp 1253 83
imp 391 103
imp 1254 1255
imp 651 1256
all 1257
spec 641 5 866
spec 1258 1 1259
spec 639 17 1260
+ 433 147
= 1262 528
imp 1263 83
all 1264
imp 1265 83
imp 1266 83
all 1267
imp 1268 83
+ 728 316
= 315 1270
imp 1271 83
all 1272
imp 1273 83
imp 1274 83
all 1275
imp 1276 83
+ 728 314
= 1278 317
imp 1279 83
all 1280
imp 1281 83
imp 1282 83
all 1283
imp 1284 83
imp 1285 324
imp 1277 1286
+ 126 729
+ 111 731
= 1288 1289
imp 1290 83
all 1291
imp 1292 83
imp 1293 83
all 1294
imp 1295 83
+ 111 729
+ 17 731
= 1297 1298
imp 1299 83
all 1300
imp 1301 83
imp 1302 83
all 1303
imp 1304 83
= 1288 1298
imp 1306 83
all 1307
imp 1308 83
imp 1309 83
all 1310
imp 1311 83
imp 1305 1312
imp 1296 1313
all 1314
all 1315
spec 663 5 866
spec 1316 1 1317
spec 661 111 1318
spec 1287 17 1319
= 1 126
imp 381 1321
= 489 433
imp 1323 83
all 1324
imp 1325 83
imp 1326 83
imp 366 1327
imp 1328 83
imp 387 1329
imp 1330 83
imp 1322 1331
imp 1332 83
= 325 1270
imp 1334 83
all 1335
imp 1336 83
imp 1337 83
all 1338
imp 1339 83
imp 1333 1340
= 1 433
imp 382 1342
= 516 728
imp 1344 83
all 1345
imp 1346 83
imp 1347 83
imp 427 1348
imp 1349 83
imp 414 1350
imp 1351 83
imp 1343 1352
imp 1353 83
v n7
+ 1355 275
= 298 1356
imp 1357 83
all 1358
imp 1359 83
imp 1360 83
all 1361
imp 1362 83
imp 1354 1363
all 1364
spec 538 111 866
spec 1365 5 1366
spec 1341 1 1367
mp 818 1368 866
mp 1224 1320 1369
mp 1269 1370 866
mp 535 1261 1371
mp 815 866 866
intro 1373
intro 1374
mp 817 866 1375
intro 1376
dne 1377
= 218 344
imp 1379 83
all 1380
imp 1381 83
= 218 431
imp 1383 83
all 1384
imp 1385 83
= 432 5
imp 1387 83
all 1388
imp 1389 83
imp 1390 341
imp 1386 1391
imp 107 341
imp 414 1393
all 1394
spec 124 51 866
spec 1395 167 1396
spec 1392 5 1397
= 2 111
imp 1399 83
all 1400
imp 1401 83
imp 96 222
spec 174 0 866
spec 1403 17 1404
spec 96 17 866
mp 1402 1405 1406
mp 1382 1398 1407
mp 1250 1408 866
mp 414 1378 1409
mp 427 866 866
intro 1411
intro 1412
mp 813 1410 1413
intro 1414
dne 1415
mp 427 1372 1416
mp 1250 1417 866
intro 1418
gen 1419
intro 1420
intro 1421
gen 1422
gen 1423
gen 1424
mp 825 1246 1425
intro 1426
+ 126 147
= 1428 299
imp 1429 83
all 1430
imp 1431 83
imp 1432 83
all 1433
imp 1434 83
+ 0 316
= 325 1436
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
all 1441
imp 1442 83
imp 1443 287
spec 312 5 866
spec 1444 17 1445
+ 433 314
= 1447 317
imp 1448 83
all 1449
imp 1450 83
imp 1451 83
all 1452
imp 1453 83
+ 17 562
= 1455 575
imp 1456 83
all 1457
imp 1458 83
imp 1459 83
all 1460
imp 1461 83
imp 651 1462
all 1463
spec 336 5 866
spec 1464 1 1465
spec 334 17 1466
+ 433 316
= 325 1468
imp 1469 83
all 1470
imp 1471 83
imp 1472 83
all 1473
imp 1474 83
imp 500 1475
imp 382 1321
= 516 433
imp 1478 83
all 1479
imp 1480 83
imp 1481 83
imp 427 1482
imp 1483 83
imp 414 1484
imp 1485 83
imp 1477 1486
imp 1487 83
+ 728 275
= 298 1489
imp 1490 83
all 1491
imp 1492 83
imp 1493 83
all 1494
imp 1495 83
imp 1488 1496
all 1497
spec 538 17 866
spec 1498 5 1499
spec 1476 1 1500
mp 527 1501 866
mp 535 1467 1502
subst 1454 1 0 866 1503
mp 1435 1446 1504
intro 1505
mp 789 866 1506
imp 381 190
= 489 0
imp 1509 83
all 1510
imp 1511 83
imp 1512 83
imp 366 1513
imp 1514 83
imp 387 1515
imp 1516 83
imp 1508 1517
imp 1518 83
imp 1519 83
all 1520
imp 781 83
all 1522
imp 1523 83
spec 548 0 866
spec 1524 5 1525
= 111 0
imp 1527 190
= 218 126
imp 1529 83
all 1530
imp 1531 83
+ 316 5
= 1533 0
imp 1534 83
all 1535
imp 1536 83
imp 1537 83
imp 391 1538
imp 1539 83
imp 1532 1540
imp 1541 83
imp 1528 1542
imp 1543 83
imp 1544 190
spec 783 17 866
spec 1545 1 1546
mp 1519 1547 866
= 1447 1436
imp 1549 83
all 1550
imp 1551 83
imp 1552 83
all 1553
imp 1554 83
imp 1555 103
imp 103 1555
imp 1557 83
imp 1556 1558
= 17 126
imp 1527 1560
= 454 126
imp 1562 83
all 1563
imp 1564 83
+ 316 111
= 1566 433
imp 1567 83
all 1568
imp 1569 83
imp 1570 83
imp 1565 1571
imp 1572 83
imp 1532 1573
imp 1574 83
imp 1561 1575
imp 1576 83
+ 728 562
+ 0 565
= 1578 1579
imp 1580 83
all 1581
imp 1582 83
imp 1583 83
all 1584
imp 1585 83
imp 1586 475
imp 475 1586
imp 1588 83
imp 1587 1589
imp 1590 83
imp 1544 1591
imp 1577 1592
= 5 433
imp 692 1594
= 703 728
imp 1596 83
all 1597
imp 1598 83
imp 1599 83
imp 702 1600
imp 1601 83
imp 698 1602
imp 1603 83
imp 1595 1604
imp 1605 83
imp 692 190
= 716 0
imp 1608 83
all 1609
imp 1610 83
imp 1611 83
imp 468 1612
imp 1613 83
imp 698 1614
imp 1615 83
imp 1607 1616
imp 1617 83
+ 1355 729
+ 0 731
= 1619 1620
imp 1621 83
all 1622
imp 1623 83
imp 1624 83
all 1625
imp 1626 83
imp 1627 103
imp 103 1627
imp 1629 83
imp 1628 1630
imp 1631 83
imp 1618 1632
imp 1606 1633
all 1634
= 433 0
= 5 728
imp 1636 1637
= 218 728
imp 1639 83
all 1640
imp 1641 83
= 168 728
imp 1643 83
all 1644
imp 1645 83
+ 731 17
= 1647 1355
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
imp 1646 1652
imp 1653 83
imp 1642 1654
imp 1655 83
imp 1638 1656
imp 1657 83
imp 1636 514
= 7 728
imp 1660 83
all 1661
imp 1662 83
+ 731 5
= 1664 111
imp 1665 83
all 1666
imp 1667 83
imp 1668 83
imp 1663 1669
imp 1670 83
imp 1642 1671
imp 1672 83
imp 1659 1673
imp 1674 83
v n8
* 1355 5
+ 1676 1677
* 1355 1
+ 126 1679
= 1678 1680
imp 1681 83
all 1682
imp 1683 83
imp 1684 83
all 1685
imp 1686 83
imp 1687 103
imp 103 1687
imp 1689 83
imp 1688 1690
imp 1691 83
imp 1675 1692
imp 1658 1693
all 1694
all 1695
= 728 0
imp 1697 693
= 218 1355
imp 1699 83
all 1700
imp 1701 83
= 168 1355
imp 1703 83
all 1704
imp 1705 83
+ 1679 17
= 1707 126
imp 1708 83
all 1709
imp 1710 83
imp 1711 83
imp 1706 1712
imp 1713 83
imp 1702 1714
imp 1715 83
imp 1698 1716
imp 1717 83
imp 1697 514
= 7 1355
imp 1720 83
all 1721
imp 1722 83
+ 1679 5
= 1724 111
imp 1725 83
all 1726
imp 1727 83
imp 1728 83
imp 1723 1729
imp 1730 83
imp 1702 1731
imp 1732 83
imp 1719 1733
imp 1734 83
* 1676 5
+ 433 1736
* 1676 1
+ 126 1738
= 1737 1739
imp 1740 83
all 1741
imp 1742 83
imp 1743 83
all 1744
imp 1745 83
imp 1746 103
imp 103 1746
imp 1748 83
imp 1747 1749
imp 1750 83
imp 1735 1751
imp 1718 1752
all 1753
all 1754
all 1755
spec 750 17 866
spec 1756 111 1757
spec 1696 0 1758
spec 1635 5 1759
spec 1593 1 1760
mp 764 1761 866
mp 1519 1762 866
mp 1556 866 866
intro 1764
intro 1765
mp 1559 1763 1766
intro 1767
dne 1768
= 275 126
imp 1770 83
all 1771
imp 1772 83
= 316 5
imp 1774 83
all 1775
imp 1776 83
= 1455 1579
imp 1778 83
all 1779
imp 1780 83
imp 1781 83
all 1782
imp 1783 83
imp 1777 1784
spec 594 17 866
spec 1785 111 1786
mp 1773 1787 866
mp 1555 1769 1788
subst 475 1 0 1548 1789
mp 382 866 1790
intro 1791
gen 1792
mp 1521 1526 1793
intro 1794
dne 1795
intro 1796
mp 790 1507 1797
intro 1798
intro 1799
gen 1800
gen 1801
gen 1802
mp 797 1427 1803
intro 1804
= 0 0
imp 382 1806
+ 70 0
= 1808 0
imp 1809 83
all 1810
imp 1811 83
imp 1812 83
imp 414 1813
imp 1814 83
imp 414 1815
imp 1816 83
imp 1807 1817
imp 1818 83
= 753 0
imp 1820 83
all 1821
imp 1822 83
imp 1823 83
imp 636 1824
imp 1825 83
imp 387 1826
imp 1827 83
imp 383 1828
imp 1829 83
imp 1519 103
imp 1830 1831
imp 1527 382
+ 316 17
= 1834 0
imp 1835 83
all 1836
imp 1837 83
imp 1838 83
imp 1254 1839
imp 1840 83
imp 1532 1841
imp 1842 83
imp 1833 1843
imp 1844 83
imp 1544 103
imp 1845 1846
all 1847
all 1832
all 1849
spec 769 0 866
spec 1850 5 1851
spec 1848 1 1852
spec 1832 0 1853
mp 781 1854 866
refl 0
law 1856
intro 1857
mp 1807 866 1858
mp 414 866 866
* 5 0
+ 1861 0
= 1862 0
spec 1810 0 866
* 17 0
+ 1865 0
= 1866 1
+ 0 0
add0 0
law 1869
= 1866 973
mul0 5
law 1872
refl 1862
law 1874
subst 1871 1861 0 1873 1875
subst 1867 1868 0 1870 1876
mp 1863 1864 1877
intro 1878
mp 1812 1860 1879
intro 1880
intro 1881
mp 1816 1859 1882
intro 1883
mp 1819 1855 1884
intro 1885
gen 1886
gen 1887
mp 784 1805 1888
intro 1889
imp 381 83
imp 1565 755
imp 1892 83
= 1834 433
imp 1894 83
all 1895
imp 1896 83
imp 1897 83
imp 1254 1898
imp 1899 83
= 111 17
imp 458 1895
imp 1902 83
imp 1901 83
imp 103 1904
= 432 433
imp 1906 83
all 1907
imp 1908 83
+ 314 111
= 1910 433
imp 1911 83
imp 1909 1912
imp 1913 83
+ 434 1
= 1915 728
imp 1916 83
all 1917
imp 1918 83
* 433 17
+ 1920 126
= 1921 728
imp 1922 83
imp 1919 1923
imp 1924 83
+ 562 1
= 1926 728
imp 1927 83
imp 1663 1928
imp 1929 83
= 126 1
imp 1931 83
imp 37 1932
imp 1933 83
imp 1930 1934
imp 1925 1935
s 728
+ 1937 1
= 1938 1355
imp 1939 83
all 1940
imp 1941 83
* 728 111
+ 1943 433
= 1944 1355
imp 1945 83
imp 1942 1946
imp 1947 83
+ 729 1
= 1949 1355
imp 1950 83
imp 1723 1951
imp 1952 83
= 433 1
imp 1954 83
imp 474 1955
imp 1956 83
imp 1953 1957
imp 1948 1958
all 1959
= 454 1676
imp 1961 83
all 1962
imp 1963 83
* 1355 126
+ 1965 17
= 1966 1676
imp 1967 83
imp 1964 1968
imp 1969 83
= 7 1676
imp 1971 83
all 1972
imp 1973 83
+ 1677 1
= 1975 1676
imp 1976 83
imp 1974 1977
imp 1978 83
= 126 5
imp 1980 476
imp 1981 83
imp 1979 1982
imp 1970 1983
all 1984
all 1985
v n9
= 454 1987
imp 1988 83
all 1989
imp 1990 83
* 1676 111
+ 1992 17
= 1993 1987
imp 1994 83
imp 1991 1995
imp 1996 83
= 7 1987
imp 1998 83
all 1999
imp 2000 83
+ 1736 1
= 2002 1987
imp 2003 83
imp 2001 2004
imp 2005 83
imp 2006 478
imp 1997 2007
all 2008
all 2009
all 2010
v n10
= 460 2012
imp 2013 83
imp 458 2014
imp 2015 83
= 469 2012
imp 2017 83
imp 468 2018
imp 2019 83
imp 2020 478
imp 2016 2021
all 2022
all 2023
all 2024
all 2025
spec 485 433 866
spec 2026 126 2027
spec 2011 5 2028
spec 1986 111 2029
spec 1960 1 2030
spec 1936 17 2031
mp 1914 2032 866
mp 1903 2033 866
mp 1901 866 866
intro 2035
intro 2036
mp 1905 2034 2037
intro 2038
dne 2039
intro 2040
mp 458 866 866
mp 1894 2042 866
intro 2043
mp 1903 2041 2044
mp 1901 866 2045
intro 2046
gen 2047
mp 1896 866 2048
intro 2049
dne 2050
intro 2051
mp 1897 866 866
intro 2053
intro 2054
mp 1899 866 2055
intro 2056
dne 2057
mp 1897 2052 2058
intro 2059
mp 1254 866 866
intro 2061
intro 2062
mp 1899 866 2063
intro 2064
dne 2065
mp 1254 2060 2066
intro 2067
= 5 126
imp 1527 2069
imp 1532 1900
imp 2071 83
imp 2070 2072
mp 2071 866 866
intro 2074
intro 2075
mp 2073 866 2076
intro 2077
dne 2078
= 0 111
imp 2080 83
= 2 126
imp 2082 83
all 2083
imp 2084 83
imp 1074 341
imp 96 2086
spec 209 0 866
spec 2087 111 2088
spec 96 111 866
mp 2085 2089 2090
subst 190 0 111 866 1857
mp 1527 866 2092
intro 2093
mp 2081 2091 2094
mp 1532 2079 2095
mp 1900 2068 2096
intro 2097
mp 1565 866 866
mp 754 2099 866
intro 2100
mp 1893 2098 2101
mp 37 866 2102
intro 2103
gen 2104
mp 756 866 2105
intro 2106
dne 2107
intro 2108
mp 757 866 866
intro 2110
intro 2111
mp 759 866 2112
intro 2113
dne 2114
mp 757 2109 2115
intro 2116
mp 636 866 866
intro 2118
intro 2119
mp 759 866 2120
intro 2121
dne 2122
mp 636 2117 2123
intro 2124
mp 761 866 866
intro 2126
intro 2127
mp 763 866 2128
intro 2129
dne 2130
= 0 17
imp 2132 83
spec 2087 17 2088
mp 1402 2134 1406
subst 190 0 17 866 1857
mp 381 866 2136
intro 2137
mp 2133 2135 2138
mp 387 2131 2139
mp 760 2125 2140
mp 103 866 2141
intro 2142
mp 488 866 866
intro 2144
intro 2145
mp 499 866 2146
intro 2147
dne 2148
mp 381 2149 866
subst 226 1 111 2150 1100
mp 752 866 866
intro 2152
intro 2153
mp 763 866 2154
intro 2155
dne 2156
mp 381 2157 866
subst 475 111 1 2151 2158
mp 103 866 2159
intro 2160
mp 1891 2143 2161
intro 2162
dne 2163
intro 2164
intro 2165
gen 2166
gen 2167
gen 2168
gen 2169
mp 770 1890 2170
intro 2171
imp 692 83
+ 126 1677
+ 17 1679
= 2174 2175
imp 2176 83
all 2177
imp 2178 83
imp 2179 83
all 2180
imp 2181 83
= 454 728
imp 2183 83
all 2184
imp 2185 83
imp 1663 475
imp 2186 2187
imp 2182 2188
+ 111 1736
+ 17 1738
= 2190 2191
imp 2192 83
all 2193
imp 2194 83
imp 2195 83
all 2196
imp 2197 83
imp 1723 103
imp 1706 2199
imp 2198 2200
all 2201
spec 641 126 866
spec 2202 5 2203
spec 2189 1 2204
= 730 1298
imp 2206 83
all 2207
imp 2208 83
imp 2209 83
all 2210
imp 2211 83
+ 433 731
= 1297 2213
imp 2214 83
all 2215
imp 2216 83
imp 2217 83
all 2218
imp 2219 83
+ 728 1679
= 2174 2221
imp 2222 83
all 2223
imp 2224 83
imp 2225 83
all 2226
imp 2227 83
+ 728 1677
= 2229 2175
imp 2230 83
all 2231
imp 2232 83
imp 2233 83
all 2234
imp 2235 83
imp 2236 2182
imp 2228 2237
+ 111 1738
= 1737 2239
imp 2240 83
all 2241
imp 2242 83
imp 2243 83
all 2244
imp 2245 83
= 1737 2191
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 2198 2253
imp 2246 2254
all 2255
* 1987 5
+ 126 2257
* 1987 1
+ 111 2259
= 2258 2260
imp 2261 83
all 2262
imp 2263 83
imp 2264 83
all 2265
imp 2266 83
+ 111 2257
+ 17 2259
= 2268 2269
imp 2270 83
all 2271
imp 2272 83
imp 2273 83
all 2274
imp 2275 83
= 2258 2269
imp 2277 83
all 2278
imp 2279 83
imp 2280 83
all 2281
imp 2282 83
imp 2276 2283
imp 2267 2284
all 2285
all 2286
spec 663 126 866
spec 2287 5 2288
spec 2256 111 2289
spec 2238 1 2290
imp 1636 1321
= 1664 433
imp 2293 83
all 2294
imp 2295 83
imp 2296 83
imp 1663 2297
imp 2298 83
imp 1642 2299
imp 2300 83
imp 2292 2301
imp 2302 83
+ 17 1677
= 2304 2221
imp 2305 83
all 2306
imp 2307 83
imp 2308 83
all 2309
imp 2310 83
imp 2303 2311
spec 1365 126 1366
spec 2312 5 2313
mp 714 2314 866
mp 2220 2291 2315
+ 433 1679
= 2229 2317
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
all 2322
imp 2323 83
+ 433 1677
= 2325 2175
imp 2326 83
all 2327
imp 2328 83
imp 2329 83
all 2330
imp 2331 83
imp 2332 2236
imp 2324 2333
+ 1355 1736
= 2335 2239
imp 2336 83
all 2337
imp 2338 83
imp 2339 83
all 2340
imp 2341 83
= 2335 2191
imp 2343 83
all 2344
imp 2345 83
imp 2346 83
all 2347
imp 2348 83
imp 2198 2349
imp 2342 2350
all 2351
spec 2287 111 2288
spec 2352 17 2353
spec 2334 1 2354
mp 739 2355 866
+ 17 729
= 2357 732
imp 2358 83
all 2359
imp 2360 83
imp 2361 83
all 2362
imp 2363 83
+ 111 1677
= 2365 2175
imp 2366 83
all 2367
imp 2368 83
imp 2369 83
all 2370
imp 2371 83
+ 111 1679
= 2304 2373
imp 2374 83
all 2375
imp 2376 83
imp 2377 83
all 2378
imp 2379 83
imp 2372 2380
+ 17 1736
= 2382 2239
imp 2383 83
all 2384
imp 2385 83
imp 2386 83
all 2387
imp 2388 83
imp 2198 2389
all 2390
spec 336 126 866
spec 2391 1 2392
spec 2381 17 2393
imp 1636 487
= 1664 126
imp 2396 83
all 2397
imp 2398 83
imp 2399 83
imp 1663 2400
imp 2401 83
imp 1642 2402
imp 2403 83
imp 2395 2404
imp 2405 83
= 2304 2317
imp 2407 83
all 2408
imp 2409 83
imp 2410 83
all 2411
imp 2412 83
imp 2406 2413
spec 1498 126 1499
spec 2414 1 2415
mp 727 2416 866
mp 2364 2394 2417
mp 1312 2356 2418
mp 2212 2316 2419
mp 1305 2205 2420
mp 711 866 866
intro 2422
intro 2423
mp 713 866 2424
intro 2425
dne 2426
= 0 126
imp 2428 83
= 2 433
imp 2430 83
all 2431
imp 2432 83
spec 2087 126 2088
spec 96 126 866
mp 2433 2434 2435
subst 190 0 126 866 1857
mp 692 866 2437
intro 2438
mp 2429 2436 2439
mp 698 2427 2440
mp 702 866 866
intro 2442
intro 2443
mp 709 2441 2444
intro 2445
dne 2446
mp 702 2421 2447
mp 724 866 866
intro 2449
intro 2450
mp 726 866 2451
intro 2452
dne 2453
mp 698 2454 2440
mp 468 866 866
intro 2456
intro 2457
mp 722 2455 2458
intro 2459
dne 2460
mp 468 2448 2461
mp 103 866 2462
intro 2463
mp 715 866 866
intro 2465
intro 2466
mp 726 866 2467
intro 2468
dne 2469
mp 692 2470 866
subst 226 1 17 2471 1100
+ 433 675
+ 126 48
= 2473 2474
imp 2475 83
all 2476
imp 2477 83
imp 2478 83
all 2479
imp 2480 83
imp 2481 1901
imp 1901 2481
imp 2483 83
imp 2482 2484
+ 728 675
= 2486 677
imp 2487 83
all 2488
imp 2489 83
imp 2490 83
all 2491
imp 2492 83
imp 2493 1931
imp 1931 2493
imp 2495 83
imp 2494 2496
imp 2497 83
spec 690 111 866
spec 2498 17 2499
mp 2482 866 866
intro 2501
intro 2502
mp 2485 2500 2503
intro 2504
dne 2505
+ 728 69
+ 433 70
= 2507 2508
imp 2509 83
all 2510
imp 2511 83
imp 2512 83
all 2513
imp 2514 83
subst 2515 126 0 866 866
mp 2481 2506 2516
subst 1931 17 1 2472 2517
mp 694 866 866
intro 2519
intro 2520
mp 713 866 2521
intro 2522
dne 2523
mp 692 2524 866
subst 475 111 1 2518 2525
mp 103 866 2526
intro 2527
mp 2173 2464 2528
intro 2529
dne 2530
intro 2531
mp 740 866 2532
= 1297 732
imp 2534 83
all 2535
imp 2536 83
imp 2537 83
all 2538
imp 2539 83
= 730 1289
imp 2541 83
all 2542
imp 2543 83
imp 2544 83
all 2545
imp 2546 83
= 2229 1680
imp 2548 83
all 2549
imp 2550 83
imp 2551 83
all 2552
imp 2553 83
imp 2182 2236
imp 2554 2555
spec 2352 5 2353
spec 2556 17 2557
= 2304 1680
imp 2559 83
all 2560
imp 2561 83
imp 2562 83
all 2563
imp 2564 83
imp 2182 2565
spec 2391 5 2392
spec 2566 111 2567
mp 2220 2568 2315
mp 2547 2558 2569
refl 5
law 2571
subst 514 5 1 866 2572
subst 2413 1 5 2573 2417
mp 2540 2570 2574
intro 2575
mp 741 2533 2576
intro 2577
intro 2578
intro 2579
gen 2580
gen 2581
gen 2582
gen 2583
gen 2584
mp 751 2172 2585
intro 2586
* 0 17
+ 126 2588
= 2589 1
= 676 1
+ 17 0
add0 17
law 2593
= 676 112
spec 49 1 866
refl 677
law 2597
subst 2595 48 0 2596 2598
subst 2591 2592 17 2594 2599
subst 2590 677 17 2600 866
= 1 2589
+ 111 0
add0 111
law 2604
= 2589 127
spec 49 5 866
refl 676
law 2608
subst 2606 675 0 2607 2609
subst 2590 2603 111 2605 2610
subst 2602 676 111 2611 2609
subst 1931 676 17 2601 2612
mp 1901 866 2613
intro 2614
gen 2615
mp 680 866 2616
intro 2617
dne 2618
mp 37 866 2619
intro 2620
gen 2621
mp 683 866 2622
intro 2623
dne 2624
intro 2625
mp 685 866 2626
+ 126 675
= 2628 677
imp 2629 83
all 2630
imp 2631 83
imp 2632 83
all 2633
imp 2634 83
+ 17 675
= 2636 677
imp 2637 83
all 2638
imp 2639 83
imp 2640 83
all 2641
imp 2642 83
spec 673 0 866
spec 2643 5 2644
subst 2635 5 1 866 2645
intro 2646
mp 686 2627 2647
intro 2648
gen 2649
gen 2650
mp 691 2587 2651
intro 2652
+ 5 1865
+ 5 70
= 2654 2655
imp 2656 83
all 2657
imp 2658 83
spec 670 0 866
+ 1 1861
= 2661 2661
spec 2657 0 866
refl 2661
law 2664
mp 2662 2663 2665
intro 2666
mp 2659 2660 2667
intro 2668
gen 2669
gen 2670
mp 674 2653 2671
intro 2672
= 2325 1680
imp 2674 83
all 2675
imp 2676 83
imp 2677 83
all 2678
+ 433 1738
= 2335 2680
imp 2681 83
all 2682
imp 2683 83
imp 2684 83
all 2685
imp 2686 83
+ 1676 2257
+ 728 2259
= 2688 2689
imp 2690 83
all 2691
imp 2692 83
imp 2693 83
all 2694
imp 2695 83
* 1676 132
+ 1355 2697
= 2698 2680
imp 2699 83
all 2700
imp 2701 83
spec 2694 134 866
* 1355 134
+ 728 2704
* 1355 25
+ 126 2706
= 2705 2707
spec 2700 25 866
= 2698 1
* 1355 111
+ 728 2711
+ 2712 1677
* 1676 126
+ 1355 2714
* 1676 17
+ 2715 2716
= 2717 1
* 1355 17
+ 433 2719
+ 2720 1677
+ 728 1992
+ 2722 2716
= 2723 1
+ 2325 2719
+ 728 2716
+ 2726 1992
= 2727 1
+ 1680 2719
+ 1737 1992
= 2730 1
* 1 1355
* 17 1355
+ 2733 126
+ 2732 2734
* 1676 134
+ 433 2736
= 1 2737
= 2737 1
+ 2732 2733
+ 126 2740
* 5 1676
* 111 1676
+ 2742 2743
+ 433 2744
= 2745 1
+ 126 2733
+ 2732 2747
+ 433 2743
+ 2742 2749
+ 2742 1
= 2750 2751
+ 433 1
+ 1 433
= 2753 2754
spec 15 126 866
spec 2755 2733 2756
refl 2748
law 2758
subst 2752 2747 2734 2757 2759
+ 433 2751
+ 2742 2753
= 2761 2762
+ 728 8
+ 728 1
+ 5 2765
= 2764 2766
all 2767
spec 34 126 866
spec 2768 2732 2769
spec 2763 2733 2770
subst 2746 2748 2735 2760 2771
= 2737 2753
= 2736 1
* 1355 42
* 1676 623
= 2776 1
+ 1679 2719
+ 1736 1992
= 2779 1
+ 2732 2719
+ 2742 1992
= 2782 2751
* 1 1676
= 1738 2784
spec 66 1355 866
spec 2785 17 2786
refl 2781
law 2788
subst 2783 2719 2733 2787 2789
+ 1 1992
= 2779 2791
spec 2785 1 2786
refl 2778
law 2794
subst 2792 1679 2732 2793 2795
subst 2780 2781 2740 2790 2796
* 1676 8
+ 1736 1738
= 2798 2799
* 1987 8
+ 2257 2259
= 2801 2802
all 2803
spec 74 1355 866
spec 2804 1 2805
spec 2800 17 2806
subst 2777 2778 2740 2797 2807
= 2736 1738
+ 1 111
= 112 2810
spec 15 17 866
spec 2811 1 2812
refl 2706
law 2814
subst 2809 25 42 2813 2815
subst 2774 2775 2740 2808 2816
refl 2707
law 2818
subst 2773 2706 2740 2817 2819
subst 2739 2741 2735 2772 2820
subst 2738 2707 2735 2821 2819
+ 2732 126
+ 2823 2733
+ 2742 433
+ 2825 2743
= 2826 1
+ 2825 1
= 2828 2762
* 17 1987
+ 2830 5
+ 2831 1
+ 2830 8
= 2832 2833
all 2834
spec 23 2732 866
spec 2835 126 2836
spec 2829 2733 2837
subst 2827 2748 2735 2760 2838
+ 2823 2719
+ 2825 1992
= 2841 2828
refl 2840
law 2843
subst 2842 2719 2733 2787 2844
= 2730 2791
= 1737 1
+ 126 2732
spec 2755 2732 2756
= 1737 2753
refl 1680
law 2851
subst 2850 1679 2732 2793 2852
subst 2847 2848 2823 2849 2853
refl 2729
law 2855
subst 2846 1680 2823 2854 2856
subst 2731 2840 2824 2845 2857
subst 2731 2824 2735 2839 2858
subst 2731 2735 2707 2822 2859
= 2727 2791
refl 2725
law 2862
subst 2861 2325 1680 866 2863
subst 2728 2729 2707 2860 2864
* 5 1355
+ 2733 433
+ 2866 2867
= 1 2727
+ 2866 433
+ 2870 2733
* 17 1676
+ 2872 728
+ 2873 2743
= 2874 1
+ 433 2733
+ 2866 2876
+ 728 2743
+ 2872 2878
+ 2872 1
= 2879 2880
+ 1 728
= 2765 2882
spec 15 433 866
spec 2883 2733 2884
refl 2877
law 2886
subst 2881 2876 2867 2885 2887
+ 2873 1
+ 2872 2765
= 2889 2890
* 111 1987
+ 2892 5
+ 2893 1
+ 2892 8
= 2894 2895
all 2896
spec 23 2866 866
spec 2897 433 2898
spec 2891 2733 2899
subst 2875 2877 2868 2888 2900
+ 2870 2719
+ 2873 1992
= 2903 2889
refl 2902
law 2905
subst 2904 2719 2733 2787 2906
= 2726 1
+ 433 2866
spec 2883 2866 2884
= 2726 2765
spec 2785 5 2786
refl 2325
law 2913
subst 2911 1677 2866 2912 2914
subst 2908 2909 2870 2910 2915
subst 2861 2325 2870 2916 2863
subst 2728 2902 2871 2907 2917
subst 2728 2871 2868 2901 2918
subst 2869 2725 2868 2919 2863
+ 2867 2866
+ 2743 728
+ 2922 2872
= 2923 1
+ 2733 2870
+ 2743 2880
+ 2743 1
+ 2872 2927
= 2926 2928
* 126 1987
+ 2930 8
+ 2930 1
+ 5 2932
= 2931 2933
all 2934
spec 34 2733 866
spec 2935 2866 2936
spec 2929 433 2937
+ 2733 2909
+ 728 2872
+ 2743 2940
= 2941 2927
refl 2939
law 2943
subst 2942 2909 2870 2910 2944
+ 2922 1
+ 2743 2765
= 2946 2947
+ 2930 5
+ 2949 1
= 2950 2931
all 2951
spec 23 2733 866
spec 2952 433 2953
spec 2948 2866 2954
subst 2924 2939 2925 2945 2955
subst 2924 2925 2868 2938 2956
+ 2867 1677
+ 2922 2716
= 2959 2946
refl 2958
law 2961
subst 2960 1677 2866 2912 2962
+ 1 2716
= 2723 2964
= 2722 1
= 2722 2765
refl 2720
law 2968
subst 2967 2719 2733 2787 2969
subst 2966 2876 2867 2885 2970
refl 2721
law 2972
subst 2965 2720 2867 2971 2973
subst 2724 2958 2921 2963 2974
subst 2724 2921 2868 2957 2975
subst 2724 2868 2725 2920 2976
subst 2724 2725 2707 2865 2977
= 2717 2964
refl 2713
law 2980
subst 2979 2712 2720 866 2981
subst 2718 2721 2707 2978 2982
* 111 1355
+ 2984 728
+ 2866 2985
= 1 2717
+ 2985 2866
* 126 1676
+ 2989 1355
+ 2990 2872
= 2991 1
+ 2866 728
+ 2984 2993
+ 2989 2880
+ 2989 1
+ 2872 2996
= 2995 2997
* 433 1987
+ 2999 8
+ 2999 1
+ 5 3001
= 3000 3002
all 3003
spec 34 2984 866
spec 3004 2866 3005
spec 2998 728 3006
+ 728 2866
+ 2984 3008
+ 1355 2872
+ 2989 3010
= 3011 2996
+ 1355 1
+ 1 1355
= 3013 3014
spec 15 728 866
spec 3015 2866 3016
refl 3009
law 3018
subst 3012 3008 2993 3017 3019
+ 2990 1
+ 2989 3013
= 3021 3022
+ 2999 5
+ 3024 1
= 3025 3000
all 3026
spec 23 2984 866
spec 3027 728 3028
spec 3023 2866 3029
subst 2992 3009 2994 3020 3030
subst 2992 2994 2986 3007 3031
+ 2985 1677
+ 2990 2716
= 3034 3021
refl 3033
law 3036
subst 3035 1677 2866 2912 3037
= 2715 1
+ 728 2984
spec 3015 2984 3016
= 2715 3013
spec 2785 111 2786
refl 2712
law 3044
subst 3042 2711 2984 3043 3045
subst 3039 3040 2985 3041 3046
subst 2979 2712 2985 3047 2981
subst 2718 3033 2988 3038 3048
subst 2718 2988 2986 3032 3049
subst 2987 2713 2986 3050 2981
+ 2866 2984
+ 728 3052
+ 2872 2989
+ 1355 3054
= 3055 1
+ 2866 3040
+ 1355 2989
+ 2872 3058
= 3059 2880
refl 3057
law 3061
subst 3060 3040 2985 3041 3062
+ 1355 2880
+ 2872 3013
= 3064 3065
+ 1676 8
+ 1676 1
+ 5 3068
= 3067 3069
all 3070
spec 34 728 866
spec 3071 2866 3072
spec 3066 2984 3073
subst 3056 3057 2986 3063 3074
= 2698 3013
= 2697 1
* 1355 623
* 1676 561
= 3079 1
+ 1677 2711
+ 2716 2714
= 3082 1
+ 2866 2711
+ 2872 2714
= 3085 2880
refl 3084
law 3087
subst 3086 2711 2984 3043 3088
+ 1 2714
= 3082 3090
refl 3081
law 3092
subst 3091 1677 2866 2912 3093
subst 3083 3084 3052 3089 3094
* 1676 25
+ 2716 1738
= 3096 3097
spec 2804 5 2805
spec 3098 111 3099
subst 3080 3081 3052 3095 3100
= 2697 1738
+ 1 126
= 127 3103
spec 15 111 866
spec 3104 5 3105
refl 2704
law 3107
subst 3102 134 623 3106 3108
subst 3077 3078 3052 3101 3109
refl 2705
law 3111
subst 3076 2704 3052 3110 3112
subst 2710 3053 2986 3075 3113
subst 2710 2986 2713 3051 3114
subst 2710 2713 2707 2983 3115
mp 2708 2709 3116
intro 3117
mp 2702 2703 3118
intro 3119
mp 2696 866 3120
intro 3121
gen 3122
mp 2676 866 3123
intro 3124
dne 3125
mp 2687 866 3126
intro 3127
gen 3128
mp 2679 866 3129
intro 3130
dne 3131
mp 2554 866 3132
intro 3133
gen 3134
mp 578 866 3135
intro 3136
dne 3137
mp 2547 866 3138
intro 3139
gen 3140
mp 581 866 3141
intro 3142
dne 3143
intro 3144
intro 3145
gen 3146
gen 3147
gen 3148
gen 3149
mp 664 2673 3150
intro 3151
= 8 111
imp 3153 83
all 3154
imp 3155 83
imp 3156 475
imp 120 3157
spec 213 5 866
spec 3158 1 3159
+ 5 126
= 454 3161
imp 3162 83
all 3163
imp 3164 83
imp 3165 120
imp 658 3166
+ 5 433
= 168 3168
imp 3169 83
all 3170
imp 3171 83
imp 3172 107
imp 1305 3173
all 3174
spec 631 17 866
spec 3175 5 3176
spec 3167 1 3177
mp 324 3178 866
= 112 623
imp 3180 83
all 3181
imp 3182 83
= 127 5
imp 3184 83
all 3185
imp 3186 83
= 454 5
imp 3188 83
all 3189
imp 3190 83
imp 3187 3191
imp 1565 3192
= 432 17
imp 3194 83
all 3195
imp 3196 83
imp 107 1390
imp 3197 3198
all 3199
spec 124 6 866
spec 3200 17 3201
spec 3193 42 3202
mp 636 3203 866
= 25 42
spec 3181 1 866
mp 3205 3206 2813
intro 3207
mp 3183 3204 3208
mp 627 3179 3209
mp 107 3160 3210
= 7 564
imp 3212 83
all 3213
imp 3214 83
= 168 3161
imp 3216 83
all 3217
imp 3218 83
imp 3219 107
imp 651 3220
spec 3175 1 3176
spec 3221 5 3222
+ 126 565
= 1455 3224
imp 3225 83
all 3226
imp 3227 83
imp 3228 83
all 3229
imp 3230 83
imp 658 3231
= 2357 1289
imp 3233 83
all 3234
imp 3235 83
imp 3236 83
all 3237
imp 3238 83
imp 1305 3239
all 3240
spec 336 17 866
spec 3241 5 3242
spec 3232 1 3243
mp 324 3244 866
mp 333 3223 3245
= 112 564
imp 3247 83
all 3248
imp 3249 83
imp 3187 185
imp 1254 3251
+ 5 17
imp 107 3191
imp 1250 3254
all 3255
spec 124 192 866
spec 3256 17 3257
spec 3252 3253 3258
mp 366 3259 866
= 18 3253
spec 3248 5 866
spec 2811 5 2812
mp 3261 3262 3263
intro 3264
mp 3250 3260 3265
mp 3215 3246 3266
mp 203 3211 3267
intro 3268
intro 3269
intro 3270
gen 3271
gen 3272
gen 3273
mp 642 3152 3274
intro 3275
= 168 17
imp 3277 83
all 3278
imp 3279 83
spec 180 5 866
+ 623 1
= 3282 17
imp 3283 83
all 3284
imp 3285 83
= 454 561
imp 3287 83
all 3288
imp 3289 83
+ 561 1
= 3291 5
imp 3292 83
all 3293
imp 3294 83
imp 3295 3191
imp 3290 3296
spec 3200 42 3201
spec 3297 5 3298
mp 627 3299 866
imp 185 3295
imp 651 3301
+ 17 433
+ 3303 1
= 3304 5
imp 3305 83
all 3306
imp 3307 83
imp 185 3308
imp 1305 3309
all 3310
spec 621 17 866
spec 3311 1 3312
spec 3302 5 3313
mp 333 3314 3245
imp 120 83
imp 3316 366
spec 429 5 866
spec 3317 1 3318
mp 199 3319 866
mp 427 3315 3320
mp 3286 3300 3321
mp 3280 3281 3322
intro 3323
dne 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
mp 632 3276 3330
intro 3331
= 25 167
imp 3333 83
all 3334
imp 3335 83
= 112 344
imp 3337 83
all 3338
imp 3339 83
imp 3191 120
imp 3340 3341
= 127 17
imp 3343 83
all 3344
imp 3345 83
imp 107 3187
imp 3346 3347
all 3348
spec 124 5 866
spec 3349 6 3350
spec 3342 1 3351
spec 101 5 866
mp 3336 3352 3353
mp 185 3354 866
+ 111 126
+ 3356 1
= 3357 17
imp 3358 83
all 3359
imp 3360 83
= 158 17
imp 3362 83
all 3363
imp 3364 83
= 3357 134
imp 3366 83
all 3367
imp 3368 83
+ 126 433
+ 3370 1
= 3371 132
imp 3372 83
all 3373
imp 3374 83
= 133 5
imp 3376 83
all 3377
imp 3378 83
= 3371 5
imp 3380 83
all 3381
imp 3382 83
imp 3379 3383
imp 3375 3384
+ 433 728
+ 3386 1
= 3387 17
imp 3388 83
all 3389
imp 3390 83
= 3387 5
imp 3392 83
all 3393
imp 3394 83
imp 107 3395
imp 3391 3396
all 3397
spec 124 564 866
spec 3398 25 3399
spec 3385 5 3400
= 112 111
imp 3402 83
all 3403
imp 3404 83
= 127 126
imp 3406 83
all 3407
imp 3408 83
= 2753 5
imp 3410 83
all 3411
imp 3412 83
+ 126 5
= 3371 3414
imp 3415 83
all 3416
imp 3417 83
imp 3413 3418
imp 3409 3419
= 2753 433
imp 3421 83
all 3422
imp 3423 83
+ 433 17
+ 3425 1
+ 433 5
= 3426 3427
imp 3428 83
all 3429
imp 3430 83
imp 107 3431
imp 3424 3432
all 3433
= 2765 111
imp 3435 83
all 3436
imp 3437 83
+ 728 17
+ 3439 1
= 3440 134
imp 3441 83
all 3442
imp 3443 83
imp 107 3444
imp 3438 3445
all 3446
all 3447
spec 143 17 866
spec 3448 17 3449
spec 3434 111 3450
spec 3420 1 3451
spec 91 17 866
mp 3405 3452 3453
= 565 5
imp 3455 83
all 3456
imp 3457 83
imp 191 3413
imp 3458 3459
spec 559 111 866
spec 3460 1 3461
+ 132 565
= 574 3463
imp 3464 83
all 3465
imp 3466 83
imp 3467 83
all 3468
imp 3469 83
imp 3470 1777
imp 1777 3470
imp 3472 83
imp 3471 3473
+ 3425 731
= 730 3475
imp 3476 83
all 3477
imp 3478 83
imp 3479 83
all 3480
imp 3481 83
imp 3482 3458
imp 3458 3482
imp 3484 83
imp 3483 3485
imp 3486 83
+ 596 1679
= 2365 3488
imp 3489 83
all 3490
imp 3491 83
imp 3492 83
all 3493
imp 3494 83
= 731 5
imp 3496 83
all 3497
imp 3498 83
imp 3495 3499
imp 3499 3495
imp 3501 83
imp 3500 3502
imp 3503 83
all 3504
spec 611 111 866
spec 3505 17 3506
spec 3487 1 3507
mp 3471 866 866
intro 3509
intro 3510
mp 3474 3508 3511
intro 3512
dne 3513
= 1 134
refl 25
law 3516
subst 3515 25 5 866 3517
subst 2212 5 25 3518 866
mp 3470 3514 3519
mp 1777 3462 3520
mp 191 3521 866
mp 3187 3454 3522
mp 3369 3401 3523
= 134 1
imp 3525 3379
spec 109 25 866
spec 3526 5 3527
mp 104 3528 866
mp 3365 3524 3529
intro 3530
= 111 1
imp 3532 83
imp 1390 3533
spec 188 17 866
spec 3534 5 3535
mp 1250 3536 866
= 2603 1
= 2603 112
subst 226 1 0 866 1100
refl 2592
law 3541
subst 3539 0 1 3540 3542
subst 3538 25 5 866 3543
= 1 2603
subst 3545 2592 17 2594 3542
subst 3532 2592 5 3544 3546
mp 37 3537 3547
intro 3548
mp 191 3531 3549
mp 3361 866 3550
intro 3551
gen 3552
mp 106 3355 3553
intro 3554
dne 3555
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
mp 622 3332 3561
intro 3562
imp 1784 1777
spec 312 17 866
spec 3564 1 3565
+ 596 314
+ 2603 316
= 3567 3568
imp 3569 83
all 3570
imp 3571 83
imp 3572 83
all 3573
imp 3574 83
+ 564 562
+ 2592 565
= 3576 3577
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
all 3582
imp 3583 83
= 643 1579
imp 3585 83
all 3586
imp 3587 83
imp 3588 83
all 3589
imp 3590 83
imp 3584 3591
+ 561 729
+ 564 731
= 3593 3594
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
all 3599
imp 3600 83
imp 3601 1296
all 3602
+ 561 1677
+ 564 1679
= 3604 3605
imp 3606 83
all 3607
imp 3608 83
imp 3609 83
all 3610
imp 3611 83
= 2174 2373
imp 3613 83
all 3614
imp 3615 83
imp 3616 83
all 3617
imp 3618 83
imp 3612 3619
all 3620
all 3621
spec 586 17 866
spec 3622 1 3623
spec 3603 0 3624
spec 3592 5 3625
+ 126 111
+ 3627 562
= 3628 644
imp 3629 83
all 3630
imp 3631 83
imp 3632 83
all 3633
imp 3634 83
+ 5 0
= 1 2592
add0 5
law 3638
refl 3636
law 3640
subst 3637 3636 5 3639 3641
refl 8
law 3643
spec 3232 8 3243
mp 604 3645 866
subst 3231 8 8 3644 3646
subst 3635 5 3636 3642 3647
mp 3575 3626 3648
mp 1443 3566 3649
intro 3650
mp 605 866 3651
= 3567 326
imp 3653 83
all 3654
imp 3655 83
imp 3656 83
all 3657
imp 3658 83
+ 3627 565
= 1455 3660
imp 3661 83
all 3662
imp 3663 83
imp 3664 83
all 3665
imp 3666 83
imp 3635 3667
spec 3241 8 3242
spec 3668 5 3669
+ 126 0
+ 3671 565
= 1455 3672
imp 3673 83
all 3674
imp 3675 83
imp 3676 83
all 3677
imp 3678 83
imp 3591 3584
imp 1296 3601
all 3681
imp 3619 3612
all 3683
all 3684
spec 591 17 866
spec 3685 1 3686
spec 3682 0 3687
spec 3680 5 3688
spec 1785 1 1786
mp 287 3690 866
mp 1443 3689 3691
subst 3679 8 8 3644 3692
subst 3635 3636 5 3639 3693
mp 3659 3670 3694
intro 3695
mp 606 3652 3696
intro 3697
gen 3698
gen 3699
gen 3700
mp 612 3563 3701
intro 3702
= 315 1436
imp 3704 83
all 3705
imp 3706 83
imp 3707 83
all 3708
imp 3709 83
* 111 0
+ 17 3711
= 3712 299
imp 3713 83
all 3714
imp 3715 83
spec 3708 0 866
= 2654 1126
spec 3714 1 866
= 3712 1
= 147 1
* 1 17
+ 0 147
= 1 3723
= 3723 1
+ 0 3722
spec 3 3722 866
= 3723 2
* 1 111
= 275 3729
spec 66 17 866
spec 3730 1 3731
refl 1126
law 3733
subst 3728 70 3722 3732 3734
subst 3725 3726 3722 3727 3735
subst 3724 1126 3722 3736 3734
subst 3721 3722 1126 3737 3732
= 1 147
refl 70
law 3740
subst 3739 70 5 866 3741
subst 475 70 1126 3738 3742
= 3712 25
mul0 17
law 3745
refl 2654
law 3747
subst 3744 1865 0 3746 3748
subst 3720 3636 5 3639 3749
subst 3720 5 1126 3743 3750
mp 3718 3719 3751
intro 3752
mp 3716 3717 3753
intro 3754
mp 3710 866 3755
intro 3756
gen 3757
mp 309 866 3758
intro 3759
dne 3760
intro 3761
gen 3762
gen 3763
mp 595 3703 3764
intro 3765
+ 111 433
+ 3767 729
+ 3356 731
= 3768 3769
imp 3770 83
all 3771
imp 3772 83
imp 3773 83
all 3774
imp 3775 83
+ 126 728
+ 3777 1677
+ 3370 1679
= 3778 3779
imp 3780 83
all 3781
imp 3782 83
imp 3783 83
all 3784
imp 3785 83
* 728 17
+ 3767 3787
= 3788 3769
imp 3789 83
all 3790
imp 3791 83
spec 3784 5 866
spec 3790 1 866
= 3788 1
+ 17 574
+ 433 3787
+ 111 3797
= 3798 1
+ 17 575
+ 111 1288
= 3801 1
* 1 433
+ 3803 564
+ 3356 729
= 1 3805
= 3805 1
+ 564 3803
* 5 728
+ 3356 3809
= 3810 1
+ 3803 111
+ 17 3812
+ 3809 1
+ 111 3814
+ 3809 112
= 3815 3816
+ 126 8
+ 5 127
= 3818 3819
all 3820
spec 34 17 866
spec 3821 3803 3822
spec 3817 111 3823
+ 111 3803
+ 17 3825
+ 126 3809
+ 111 3827
= 3828 112
spec 3104 3803 3105
refl 3826
law 3831
subst 3829 3825 3812 3830 3832
+ 111 127
= 3357 3834
+ 3414 1
= 3836 3818
all 3837
spec 23 17 866
spec 3838 111 3839
spec 3835 3803 3840
subst 3811 3826 3813 3833 3841
subst 3811 3813 3804 3824 3842
= 3805 3357
* 1 728
= 731 3845
spec 66 433 866
spec 3846 1 3847
refl 566
law 3849
subst 3844 565 3803 3848 3850
subst 3807 3808 3804 3843 3851
subst 3806 566 3804 3852 3850
= 3801 112
= 1288 1
= 1288 127
refl 575
law 3857
subst 3856 565 3803 3848 3858
subst 3855 3825 3812 3830 3859
refl 3800
law 3861
subst 3854 575 3812 3860 3862
subst 3802 3813 3804 3824 3863
subst 3802 3804 566 3853 3864
= 3798 112
refl 3796
law 3867
subst 3866 574 575 866 3868
subst 3799 3800 566 3865 3869
* 5 433
+ 3871 561
= 1 3798
+ 3871 126
+ 17 3874
* 17 728
+ 3876 1
+ 111 3877
+ 3876 112
= 3878 3879
spec 3821 3871 3822
spec 3880 126 3881
= 3797 1
+ 126 3871
spec 2755 3871 2756
= 3797 2753
spec 3846 5 3847
refl 574
law 3888
subst 3886 562 3871 3887 3889
subst 3883 3884 3874 3885 3890
subst 3866 574 3874 3891 3868
subst 3799 3875 3872 3882 3892
subst 3873 3796 3872 3893 3868
+ 561 3871
+ 3767 3876
= 3896 1
+ 17 3884
+ 433 3876
+ 111 3899
= 3900 112
refl 3898
law 3902
subst 3901 3884 3874 3885 3903
+ 3767 1
+ 111 2753
= 3905 3906
spec 3838 126 3839
spec 3907 3871 3908
subst 3897 3898 3875 3904 3909
subst 3897 3875 3872 3882 3910
= 3788 3905
refl 563
law 3913
subst 3912 562 3871 3887 3914
subst 3795 3895 3872 3911 3915
subst 3795 3872 3796 3894 3916
subst 3795 3796 566 3870 3917
mp 567 3794 3918
intro 3919
mp 3792 3793 3920
intro 3921
mp 3786 866 3922
intro 3923
gen 3924
mp 578 866 3925
intro 3926
dne 3927
mp 3776 866 3928
intro 3929
gen 3930
mp 581 866 3931
intro 3932
dne 3933
intro 3934
gen 3935
gen 3936
gen 3937
gen 3938
mp 592 3766 3939
intro 3940
= 3797 732
imp 3942 83
all 3943
imp 3944 83
spec 2322 5 866
spec 3943 1 866
= 3796 3800
+ 1 3797
+ 1 1288
= 3949 3950
= 3797 1288
imp 3951 3952
+ 1 2712
= 3954 13
= 2712 5
imp 3955 3956
all 3957
spec 46 574 866
spec 3958 575 3959
spec 3953 17 3960
= 1 3801
subst 3962 3800 3804 3864 3862
subst 3807 3804 3800 3963 3852
subst 3795 566 3800 3964 866
= 1 3788
subst 3966 563 3872 3916 3914
subst 3799 3872 563 3967 3893
subst 3799 563 3800 3965 3968
mp 3948 3961 3969
mp 576 3947 3970
intro 3971
mp 3945 3946 3972
intro 3973
mp 2324 866 3974
intro 3975
gen 3976
mp 569 866 3977
intro 3978
dne 3979
mp 739 866 3980
intro 3981
gen 3982
mp 572 866 3983
intro 3984
dne 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 587 3941 3991
intro 3992
+ 147 1
= 3994 17
imp 3995 83
all 3996
imp 3997 83
= 112 147
imp 3999 83
all 4000
imp 4001 83
= 127 145
imp 4003 83
all 4004
imp 4005 83
= 146 5
imp 4007 83
all 4008
imp 4009 83
imp 4010 3187
imp 4006 4011
= 2753 17
imp 4013 83
all 4014
imp 4015 83
imp 107 3413
imp 4016 4017
all 4018
spec 124 17 866
spec 4019 70 4020
spec 4012 5 4021
= 127 314
imp 4023 83
all 4024
imp 4025 83
imp 341 4026
spec 555 17 866
spec 4027 1 4028
spec 2087 1 2088
spec 96 1 866
mp 96 4030 4031
subst 190 0 1 866 1857
mp 190 866 4033
intro 4034
mp 1074 4032 4035
mp 341 4029 4036
mp 4002 4022 4037
imp 3721 4010
spec 109 70 866
spec 4039 5 4040
mp 307 4041 866
mp 3998 4038 4042
intro 4043
= 147 275
subst 4045 1 0 866 3741
subst 3721 1865 0 3746 4046
subst 475 70 0 4047 3742
mp 382 866 4048
intro 4049
mp 191 4044 4050
mp 116 866 4051
intro 4052
gen 4053
mp 309 866 4054
intro 4055
dne 4056
intro 4057
intro 4058
gen 4059
gen 4060
mp 560 3993 4061
intro 4062
* 17 51
+ 4064 1
= 4065 69
imp 4066 83
all 4067
imp 4068 83
= 25 4064
imp 4070 83
all 4071
imp 4072 83
* 111 51
= 112 4074
imp 4075 83
all 4076
imp 4077 83
+ 4074 1
= 4079 5
imp 4080 83
all 4081
imp 4082 83
imp 4083 120
imp 4078 4084
* 5 51
spec 3349 4086 3350
spec 4085 59 4087
= 5 4086
imp 475 120
spec 109 5 866
spec 4090 4086 4091
= 1 4064
spec 53 5 866
refl 4086
law 4095
subst 4093 4086 5 4094 4096
mp 4089 4092 4097
mp 4073 4088 4098
= 25 17
imp 4100 83
all 4101
imp 4102 83
= 4079 147
imp 4104 83
all 4105
imp 4106 83
imp 341 4107
imp 3405 4108
= 146 314
imp 4110 83
all 4111
imp 4112 83
imp 107 4113
imp 3409 4114
all 4115
= 2753 111
imp 4117 83
all 4118
imp 4119 83
+ 1920 1
= 4121 147
imp 4122 83
all 4123
imp 4124 83
imp 107 4125
imp 4120 4126
all 4127
all 4128
spec 156 5 866
spec 4129 5 4130
spec 4116 51 4131
spec 4109 1 4132
spec 91 5 866
mp 4103 4133 4134
mp 341 4135 866
mp 4069 4099 4136
intro 4137
gen 4138
gen 4139
mp 556 4063 4140
intro 4141
= 367 126
imp 4143 83
imp 366 4144
imp 4145 83
imp 4146 83
all 4147
imp 4148 83
imp 4149 83
all 4150
imp 4151 83
imp 341 4152
spec 379 5 866
spec 4153 1 4154
mp 341 4155 4036
imp 500 83
all 4157
imp 4158 83
imp 1527 1321
= 1533 433
imp 4161 83
all 4162
imp 4163 83
imp 4164 83
imp 391 4165
imp 4166 83
imp 1532 4167
imp 4168 83
imp 4160 4169
imp 4170 83
imp 4171 83
all 4172
imp 4173 83
spec 4172 1 866
imp 397 4171
imp 692 1342
= 716 728
imp 4178 83
all 4179
imp 4180 83
imp 4181 83
imp 468 4182
imp 4183 83
imp 698 4184
imp 4185 83
imp 4177 4186
imp 4187 83
imp 473 4188
all 4189
= 367 728
imp 4191 83
imp 366 4192
imp 4193 83
= 1 728
imp 381 4195
= 489 1355
imp 4197 83
all 4198
imp 4199 83
imp 4200 83
imp 366 4201
imp 4202 83
imp 387 4203
imp 4204 83
imp 4196 4205
imp 4206 83
imp 4194 4207
all 4208
all 4209
spec 543 111 866
spec 4210 17 4211
spec 4190 5 4212
spec 4176 1 4213
mp 371 4214 866
mp 500 4175 4215
intro 4216
mp 4174 866 4217
intro 4218
gen 4219
mp 373 866 4220
intro 4221
dne 4222
mp 4159 866 4223
intro 4224
gen 4225
mp 376 4156 4226
intro 4227
dne 4228
mp 547 866 4229
intro 4230
= 5 5
imp 190 4232
+ 59 17
= 4234 17
imp 4235 83
all 4236
imp 4237 83
imp 4238 83
imp 185 4239
imp 4240 83
imp 341 4241
imp 4242 83
imp 4233 4243
imp 4244 83
spec 545 5 866
intro 2572
mp 4233 866 4247
spec 1075 1 1076
mp 341 4249 866
mp 1073 4250 3540
intro 4251
dne 4252
intro 4253
mp 4242 4248 4254
intro 4255
mp 4245 4246 4256
intro 4257
mp 547 866 4258
intro 4259
mp 191 4231 4260
intro 4261
dne 4262
gen 4263
gen 4264
mp 549 4142 4265
intro 4266
spec 1075 17 1076
= 218 167
imp 4269 83
all 4270
imp 4271 83
imp 185 341
imp 4272 4273
spec 1395 192 1396
spec 4274 17 4275
spec 1403 1 1404
mp 96 4277 4031
mp 222 4276 4278
mp 366 866 866
intro 4280
intro 4281
mp 370 866 4282
intro 4283
dne 4284
mp 366 4279 4285
mp 387 4268 4286
refl 17
law 4288
subst 487 17 0 866 4289
mp 2132 4287 4290
intro 4291
dne 4292
intro 4293
mp 488 866 4294
mp 366 866 4285
spec 491 5 866
mp 368 866 866
intro 4298
intro 4299
mp 370 866 4300
intro 4301
dne 4302
mp 368 4297 4303
intro 4304
mp 493 4296 4305
intro 4306
intro 4307
mp 497 4295 4308
intro 4309
intro 4310
gen 4311
gen 4312
gen 4313
gen 4314
mp 544 4267 4315
intro 4316
= 3994 126
imp 4318 83
imp 391 4319
imp 4320 83
imp 4321 83
all 4322
imp 4323 83
imp 387 4324
imp 4325 83
imp 1508 4326
imp 4327 83
imp 4328 83
all 4329
= 367 433
imp 4331 83
imp 366 4332
imp 4333 83
imp 4334 83
all 4335
imp 4336 83
imp 414 4337
imp 4338 83
imp 410 4339
imp 4340 83
imp 4341 83
all 4342
imp 4343 83
spec 422 17 866
spec 4344 5 4345
= 315 1468
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
spec 4351 1 866
+ 111 1865
= 2655 4355
spec 530 0 866
= 298 1
+ 147 17
= 4359 1
+ 126 3711
= 1 4361
= 4361 1
= 4361 127
refl 4355
law 4365
subst 4364 1865 0 3746 4366
subst 4363 2603 111 2605 4367
subst 4362 4355 111 4368 4366
= 146 433
imp 4370 83
imp 468 4371
imp 4372 83
imp 4373 83
all 4374
imp 4375 83
imp 1532 4376
imp 4377 83
imp 1833 4378
imp 4379 83
imp 4171 4318
imp 4380 4381
imp 692 382
= 4121 728
imp 4384 83
imp 1663 4385
imp 4386 83
imp 4387 83
all 4388
imp 4389 83
imp 698 4390
imp 4391 83
imp 4383 4392
imp 4393 83
imp 4188 470
imp 4394 4395
all 4396
= 393 1355
imp 4398 83
imp 391 4399
imp 4400 83
imp 4401 83
all 4402
imp 4403 83
imp 387 4404
imp 4405 83
imp 383 4406
imp 4407 83
imp 4207 4191
imp 4408 4409
all 4410
all 4411
spec 512 111 866
spec 4412 17 4413
spec 4397 1 4414
spec 4382 5 4415
mp 4328 4416 866
mp 764 4417 866
subst 4360 111 4355 4369 4418
+ 3722 5
= 1 4359
= 4359 42
refl 516
law 4423
subst 4422 70 3722 3732 4424
subst 4421 516 4420 4425 4424
+ 5 3722
spec 15 5 866
spec 3205 3722 4428
= 298 25
refl 2655
law 4431
subst 4430 70 3722 3732 4432
subst 4358 4427 4420 4429 4433
subst 4358 4420 516 4426 4434
subst 4358 516 4355 4419 4435
mp 4356 4357 4436
intro 4437
mp 532 4354 4438
intro 4439
mp 4353 866 4440
intro 4441
gen 4442
mp 4330 4346 4443
intro 4444
dne 4445
intro 4446
gen 4447
gen 4448
gen 4449
mp 539 4317 4450
intro 4451
imp 1527 381
+ 459 1
= 4454 433
imp 4455 83
imp 468 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
imp 1532 4461
imp 4462 83
imp 4453 4463
imp 4464 83
imp 4171 397
imp 4465 4466
imp 1532 4467
imp 4188 473
imp 4394 4469
imp 698 4470
all 4471
imp 4207 4194
imp 4408 4473
imp 387 4474
all 4475
all 4476
spec 506 111 866
spec 4477 17 4478
spec 4472 5 4479
spec 4468 1 4480
mp 387 4481 2139
mp 404 4482 866
mp 500 4483 866
mp 370 4484 4300
intro 4485
dne 4486
mp 368 866 4487
intro 4488
+ 392 5
= 4490 1
spec 3 1 866
= 4490 13
= 392 1
= 392 3722
refl 69
law 4496
subst 4495 17 0 866 4497
subst 4494 675 0 2607 4498
refl 367
law 4500
subst 4493 69 0 4499 4501
subst 4491 2 1 4492 4502
subst 4491 1 111 2150 4503
mp 368 866 4504
intro 4505
mp 1891 4489 4506
intro 4507
dne 4508
intro 4509
intro 4510
gen 4511
gen 4512
gen 4513
gen 4514
mp 513 4452 4515
intro 4516
mp 401 866 866
intro 4518
intro 4519
mp 403 866 4520
intro 4521
dne 4522
mp 387 4523 866
= 4490 126
imp 4525 83
imp 1254 4526
imp 4527 83
* 433 126
+ 4529 1
= 4530 728
imp 4531 83
imp 1663 4532
imp 4533 83
= 5 17
imp 4535 83
imp 3532 4536
+ 459 5
= 4538 433
imp 4539 83
imp 702 4540
imp 4541 83
+ 4529 17
= 4543 728
imp 4544 83
imp 2186 4545
imp 4546 83
imp 1930 1982
imp 4547 4548
= 432 1355
imp 4550 83
all 4551
imp 4552 83
* 728 433
+ 4554 111
= 4555 1355
imp 4556 83
imp 4553 4557
imp 4558 83
= 433 5
imp 4560 3533
imp 4561 83
imp 1953 4562
imp 4559 4563
all 4564
* 1355 728
+ 4566 17
= 4567 1676
imp 4568 83
imp 1964 4569
imp 4570 83
= 728 5
imp 4572 476
imp 4573 83
imp 1979 4574
imp 4571 4575
all 4576
all 4577
spec 2011 111 2028
spec 4578 5 4579
spec 4565 1 4580
spec 4549 17 4581
mp 4542 4582 866
mp 1903 4583 866
mp 4535 866 866
intro 4585
intro 4586
mp 4537 4584 4587
intro 4588
dne 4589
subst 4534 5 17 4590 866
intro 4591
mp 1903 4592 2044
mp 464 866 4593
intro 4594
gen 4595
mp 1896 866 4596
intro 4597
dne 4598
intro 4599
mp 1897 4600 2058
intro 4601
mp 1254 4602 2066
intro 4603
mp 1532 2079 866
mp 1900 4604 4605
intro 4606
mp 394 866 866
intro 4608
intro 4609
mp 396 866 4610
intro 4611
dne 4612
mp 394 4607 4613
intro 4614
mp 391 866 866
intro 4616
intro 4617
mp 396 866 4618
intro 4619
dne 4620
mp 391 4615 4621
intro 4622
mp 397 4623 866
mp 4528 866 4624
intro 4625
gen 4626
mp 399 4524 4627
intro 4628
dne 4629
intro 4630
intro 4631
intro 4632
gen 4633
gen 4634
gen 4635
gen 4636
mp 507 4517 4637
intro 4638
= 433 192
imp 4640 83
all 4641
spec 342 126 866
spec 1392 126 1397
mp 1382 4644 1407
intro 2042
intro 4646
mp 463 866 4647
intro 4648
dne 4649
mp 458 4645 4650
mp 698 4643 4651
= 126 17
imp 474 83
imp 4653 4654
imp 4655 83
= 432 6
imp 4657 83
all 4658
imp 4659 83
* 192 126
+ 4661 111
= 4662 728
imp 4663 83
imp 4660 4664
imp 4665 83
* 192 17
+ 4667 5
= 4668 728
imp 4669 83
imp 172 4670
imp 4671 83
= 112 433
imp 4673 83
all 4674
imp 4675 83
= 2765 5
imp 4677 83
all 4678
imp 4679 83
= 8 728
imp 4681 83
all 4682
imp 4683 83
imp 4684 1954
imp 4680 4685
spec 213 126 866
spec 4686 17 4687
= 454 167
imp 4689 83
all 4690
imp 4691 83
* 6 111
+ 4693 17
= 4694 1355
+ 58 126
= 4696 1355
= 8 126
imp 4698 83
all 4699
imp 4700 83
imp 4697 4701
imp 4695 4702
imp 4692 4703
= 432 344
imp 4705 83
all 4706
imp 4707 83
* 167 5
+ 4709 111
= 4710 1676
* 167 1
+ 4712 433
= 4713 1676
imp 4714 203
imp 4711 4715
imp 4708 4716
all 4717
= 1915 431
imp 4719 83
all 4720
imp 4721 83
* 344 5
+ 4723 126
= 4724 1987
+ 349 17
= 4726 1987
imp 4727 203
imp 4725 4728
imp 4722 4729
all 4730
all 4731
= 440 2012
= 443 2012
imp 4734 203
imp 4733 4735
imp 438 4736
all 4737
all 4738
all 4739
v n11
= 440 4741
= 443 4741
imp 4743 203
imp 4742 4744
imp 438 4745
all 4746
all 4747
all 4748
all 4749
spec 452 728 866
spec 4750 1 4751
spec 4740 5 4752
spec 4732 111 4753
spec 4718 17 4754
spec 4704 126 4755
mp 172 4756 866
mp 4669 4757 866
mp 4663 4758 866
mp 4120 4688 4759
= 1915 167
imp 4761 83
all 4762
imp 4763 83
* 6 433
+ 4765 126
= 4766 1355
+ 58 17
= 4768 1355
imp 4769 4684
imp 4767 4770
imp 4764 4771
= 1938 344
imp 4773 83
all 4774
imp 4775 83
+ 4709 433
= 4777 1676
+ 4712 111
= 4779 1676
imp 4780 203
imp 4778 4781
imp 4776 4782
all 4783
s 1355
+ 4785 1
= 4786 431
imp 4787 83
all 4788
imp 4789 83
+ 4723 728
= 4791 1987
imp 4792 4728
imp 4790 4793
all 4794
all 4795
spec 4740 111 4752
spec 4796 5 4797
spec 4784 126 4798
spec 4772 17 4799
mp 4660 4800 866
mp 4663 4801 866
mp 4669 4802 866
mp 4676 4760 4803
mp 4653 866 4804
+ 4661 5
= 4662 4806
= 3103 42
imp 4808 4653
= 2754 13
imp 4810 4560
all 4811
spec 46 111 866
spec 4812 5 4813
spec 4809 4661 4814
= 4766 1
= 1355 1
= 4694 4768
refl 126
law 4819
subst 1342 126 17 4804 4820
refl 4668
law 4822
subst 4818 17 126 4821 4823
= 1 4694
subst 4825 4668 728 866 4823
subst 4817 4668 4806 4824 4826
subst 4816 728 4806 4827 866
mp 4807 4815 4828
mp 474 4805 4829
intro 4830
intro 4831
mp 4669 866 866
intro 4833
intro 4834
mp 4671 866 4835
intro 4836
dne 4837
mp 4669 4832 4838
intro 4839
mp 172 866 866
intro 4841
intro 4842
mp 4671 866 4843
intro 4844
dne 4845
mp 172 4840 4846
intro 4847
+ 3729 17
= 4849 1355
imp 4850 83
imp 3191 4851
imp 4852 83
subst 4853 433 192 866 866
mp 4672 4848 4854
intro 4855
mp 4663 866 866
intro 4857
intro 4858
mp 4665 866 4859
intro 4860
dne 4861
mp 4663 4856 4862
intro 4863
mp 4660 866 866
intro 4865
intro 4866
mp 4665 866 4867
intro 4868
dne 4869
mp 4660 4864 4870
intro 4871
= 1915 5
imp 4873 83
all 4874
imp 4875 83
+ 3803 126
= 4877 1355
imp 4878 83
imp 4876 4879
imp 4880 83
subst 4881 433 192 866 866
mp 4666 4872 4882
mp 4656 866 4883
intro 4884
gen 4885
mp 4642 4652 4886
intro 4887
dne 4888
intro 4889
intro 4890
gen 4891
gen 4892
gen 4893
gen 4894
gen 4895
gen 4896
mp 486 4639 4897
intro 4898
* 434 17
+ 4900 126
s 4901
+ 4902 1
= 4903 4901
imp 4904 83
all 4905
imp 4906 83
spec 180 440 866
* 434 5
+ 4909 111
+ 4910 1
= 4911 4901
imp 4912 83
all 4913
imp 4914 83
= 4903 4910
imp 4916 83
all 4917
imp 4918 83
* 1937 111
+ 4920 433
s 4921
+ 4922 1
* 1937 17
+ 4924 126
= 4923 4925
imp 4926 83
all 4927
imp 4928 83
+ 4925 1
= 4930 5
imp 4931 83
all 4932
imp 4933 83
= 4923 5
imp 4935 83
all 4936
imp 4937 83
imp 4934 4938
imp 4929 4939
* 4785 126
+ 4941 728
s 4942
+ 4943 1
= 4944 17
imp 4945 83
all 4946
imp 4947 83
= 4944 5
imp 4949 83
all 4950
imp 4951 83
imp 107 4952
imp 4948 4953
all 4954
s 440
spec 124 4956 866
spec 4955 443 4957
spec 4940 440 4958
+ 4900 434
+ 4960 1
= 4961 4910
imp 4962 83
all 4963
imp 4964 83
= 4903 4960
imp 4966 83
all 4967
imp 4968 83
+ 4920 1937
= 4923 4970
imp 4971 83
all 4972
imp 4973 83
+ 4970 1
= 4975 5
imp 4976 83
all 4977
imp 4978 83
imp 4979 4938
imp 4974 4980
+ 439 431
spec 4955 4982 4957
spec 4981 443 4983
+ 4900 431
+ 4985 1
= 4986 4960
imp 4987 83
all 4988
imp 4989 83
= 4903 4985
imp 4991 83
all 4992
imp 4993 83
+ 4920 434
= 4923 4995
imp 4996 83
all 4997
imp 4998 83
+ 4995 1
= 5000 5
imp 5001 83
all 5002
imp 5003 83
imp 5004 4938
imp 4999 5005
+ 439 344
spec 4955 5007 4957
spec 5006 4982 5008
= 4956 5007
= 4902 1
imp 5011 4938
spec 109 4956 866
spec 5012 5007 5013
= 1 4985
addS 439 111
law 5016
refl 5007
law 5018
subst 5015 5007 4956 5017 5019
mp 5010 5014 5020
mp 4994 5009 5021
+ 4900 1
= 5023 4900
imp 5024 83
all 5025
imp 5026 83
+ 4920 1
= 5028 4920
imp 5029 83
all 5030
imp 5031 83
+ 4920 5
= 5000 5033
imp 5034 83
all 5035
imp 5036 83
imp 4876 5037
imp 5032 5038
+ 4941 1
= 5040 4941
imp 5041 83
all 5042
imp 5043 83
+ 4941 17
+ 5045 1
+ 4941 5
= 5046 5047
imp 5048 83
all 5049
imp 5050 83
imp 107 5051
imp 5044 5052
all 5053
s 1676
* 5055 433
+ 5056 1
= 5057 111
imp 5058 83
all 5059
imp 5060 83
+ 5056 17
+ 5062 1
= 5063 134
imp 5064 83
all 5065
imp 5066 83
imp 107 5067
imp 5061 5068
all 5069
all 5070
spec 143 439 866
spec 5071 439 5072
spec 5054 344 5073
spec 5039 431 5074
spec 91 439 866
mp 5027 5075 5076
mp 438 5077 866
mp 4990 5022 5078
mp 4969 4984 5079
+ 4909 1
= 5081 4910
imp 5082 83
all 5083
imp 5084 83
= 4961 4909
imp 5086 83
all 5087
imp 5088 83
= 4975 4924
imp 5090 83
all 5091
imp 5092 83
+ 4924 1
= 5094 5
imp 5095 83
all 5096
imp 5097 83
imp 5098 4979
imp 5093 5099
+ 4941 4785
+ 5101 1
= 5102 17
imp 5103 83
all 5104
imp 5105 83
= 5102 5
imp 5107 83
all 5108
imp 5109 83
imp 107 5110
imp 5106 5111
all 5112
spec 124 4982 866
spec 5113 442 5114
spec 5100 443 5115
* 434 167
+ 5117 1
= 5118 4909
imp 5119 83
all 5120
imp 5121 83
= 4961 5117
imp 5123 83
all 5124
imp 5125 83
* 1937 344
= 4975 5127
imp 5128 83
all 5129
imp 5130 83
+ 5127 1
= 5132 5
imp 5133 83
all 5134
imp 5135 83
imp 5136 4979
imp 5131 5137
* 431 6
spec 5113 5139 5114
spec 5138 442 5140
= 4982 5139
= 4960 1
imp 5143 4979
spec 109 4982 866
spec 5144 5139 5145
= 1 5117
mulS 431 5
law 5148
refl 5139
law 5150
subst 5147 5139 4982 5149 5151
mp 5142 5146 5152
mp 5126 5141 5153
= 1915 434
imp 5155 83
all 5156
imp 5157 83
= 1938 1937
imp 5159 83
all 5160
imp 5161 83
* 1937 5
= 5132 5163
imp 5164 83
all 5165
imp 5166 83
imp 3191 5167
imp 5162 5168
= 4786 4785
imp 5170 83
all 5171
imp 5172 83
* 4785 17
+ 5174 1
* 4785 5
= 5175 5176
imp 5177 83
all 5178
imp 5179 83
imp 107 5180
imp 5173 5181
all 5182
+ 5055 1
= 5184 111
imp 5185 83
all 5186
imp 5187 83
* 5055 17
+ 5189 1
= 5190 147
imp 5191 83
all 5192
imp 5193 83
imp 107 5194
imp 5188 5195
all 5196
all 5197
spec 156 431 866
spec 5198 431 5199
spec 5183 6 5200
spec 5169 1 5201
spec 91 431 866
mp 5158 5202 5203
mp 185 5204 866
mp 5122 5154 5205
mp 5089 5116 5206
= 443 443
spec 5083 17 866
refl 443
law 5210
mp 5208 5209 5211
intro 5212
mp 5085 5207 5213
mp 4965 5080 5214
mp 4919 4959 5215
= 443 440
= 4910 1
imp 5218 4934
spec 109 443 866
spec 5219 440 5220
= 1 4901
refl 440
law 5223
subst 5222 440 433 866 5224
subst 5218 433 440 5225 866
mp 5217 5221 5226
mp 4915 5216 5227
mp 4907 4908 5228
intro 5229
imp 203 83
spec 429 1 866
spec 428 5 5232
mp 5231 5233 866
mp 185 5230 5234
intro 5235
dne 5236
intro 5237
intro 5238
intro 5239
gen 5240
gen 5241
gen 5242
gen 5243
gen 5244
gen 5245
mp 453 4899 5246
intro 5247
imp 226 83
spec 209 1 866
spec 208 5 5250
imp 3316 3156
spec 205 5 866
spec 5252 1 5253
mp 199 5254 866
mp 203 5251 5255
spec 4090 1 4091
subst 226 1 5 866 1100
mp 103 5257 5258
mp 107 866 5259
intro 5260
mp 5249 5256 5261
intro 5262
gen 5263
gen 5264
mp 430 5248 5265
intro 5266
imp 4330 83
imp 473 83
all 5269
imp 5270 83
imp 1532 5271
imp 5272 83
imp 1528 5273
imp 5274 83
imp 5275 83
all 5276
imp 5277 83
spec 5276 5 866
imp 397 4465
imp 473 4394
all 5281
imp 4194 4408
all 5283
all 5284
spec 408 111 866
spec 5285 17 5286
spec 5282 5 5287
spec 5280 1 5288
mp 371 5289 866
mp 404 5279 5290
intro 5291
mp 5278 866 5292
intro 5293
gen 5294
mp 373 866 5295
intro 5296
dne 5297
mp 5268 866 5298
intro 5299
gen 5300
mp 376 4156 5301
intro 5302
dne 5303
mp 421 866 5304
intro 5305
imp 190 1806
+ 1861 1
= 5308 17
imp 5309 83
imp 427 5310
imp 5311 83
imp 5312 83
all 5313
imp 5314 83
imp 341 5315
imp 5316 83
imp 5307 5317
imp 5318 83
spec 419 0 866
mp 5307 866 1858
mp 5316 5321 4254
intro 5322
mp 5319 5320 5323
intro 5324
mp 421 866 5325
intro 5326
mp 191 5306 5327
intro 5328
dne 5329
gen 5330
gen 5331
mp 423 5267 5332
intro 5333
mp 383 866 4294
spec 398 1 866
mp 371 5336 866
intro 5337
intro 5338
mp 401 5335 5339
intro 5340
intro 5341
gen 5342
gen 5343
gen 5344
gen 5345
mp 409 5334 5346
intro 5347
spec 342 1 866
mp 341 5349 866
imp 4324 83
all 5351
imp 5352 83
imp 4337 83
all 5354
imp 5355 83
subst 514 5 192 866 2572
= 7 167
imp 5358 83
all 5359
imp 5360 83
+ 4712 5
= 5362 126
imp 5363 83
all 5364
imp 5365 83
imp 5366 83
imp 5361 5367
imp 5368 83
imp 5369 83
all 5370
spec 361 1 866
spec 360 17 5372
= 7 431
imp 5374 83
all 5375
imp 5376 83
+ 4723 1
= 5378 433
imp 5379 83
imp 5377 5380
imp 5381 83
imp 5382 83
all 5383
imp 5384 83
imp 5385 83
all 5386
imp 5387 83
= 7 434
imp 5389 83
all 5390
imp 5391 83
+ 439 1
= 5393 728
imp 5394 83
imp 5392 5395
imp 5396 83
imp 5397 83
all 5398
imp 5399 83
imp 5400 83
all 5401
imp 5402 83
spec 5401 1 866
= 168 344
imp 5405 83
all 5406
imp 5407 83
imp 5408 5364
imp 5409 83
spec 5383 5 866
mp 5408 866 866
mp 5363 5412 866
intro 5413
mp 5410 5411 5414
intro 5415
mp 5385 5404 5416
intro 5417
mp 5403 866 5418
intro 5419
gen 5420
mp 5365 866 5421
intro 5422
dne 5423
intro 5424
mp 5366 866 866
intro 5426
intro 5427
mp 5368 866 5428
intro 5429
dne 5430
mp 5366 5425 5431
intro 5432
mp 5361 866 866
intro 5434
intro 5435
mp 5368 866 5436
intro 5437
dne 5438
mp 5361 5433 5439
intro 5440
mp 5369 5441 866
mp 5388 866 5442
intro 5443
gen 5444
mp 5371 5373 5445
intro 5446
dne 5447
subst 5356 192 5 5357 5448
mp 5353 866 5449
intro 5450
gen 5451
mp 195 5350 5452
intro 5453
dne 5454
intro 5455
gen 5456
gen 5457
mp 380 5348 5458
intro 5459
= 350 167
imp 5461 83
all 5462
imp 5463 83
imp 5464 83
imp 348 5465
imp 5466 83
imp 5467 83
all 5468
imp 5469 83
imp 360 5470
all 5471
= 5362 0
imp 5473 83
all 5474
imp 5475 83
imp 5476 83
imp 5361 5477
imp 5478 83
imp 5479 83
all 5480
imp 5481 83
ind 360
+ 58 0
= 5484 0
imp 5485 83
all 5486
imp 5487 83
imp 5488 83
imp 222 5489
imp 5490 83
spec 5480 0 866
spec 222 1 866
mp 222 866 5493
* 192 0
+ 5495 0
= 5496 0
spec 5486 0 866
* 6 0
+ 5499 0
= 5500 1
mul0 192
law 5502
add0 5495
law 5504
subst 5501 5495 0 5503 5505
mp 5497 5498 5506
intro 5507
mp 5488 5494 5508
intro 5509
mp 5491 5492 5510
intro 5511
mp 5482 5483 5512
+ 442 5
= 5514 344
imp 5515 83
all 5516
imp 5517 83
imp 5518 83
imp 5377 5519
imp 5520 83
imp 5521 83
all 5522
imp 5523 83
mp 354 866 866
intro 5525
intro 5526
mp 356 866 5527
intro 5528
dne 5529
* 434 1
+ 5531 5
= 5532 431
imp 5533 83
all 5534
imp 5535 83
imp 5536 83
imp 5392 5537
imp 5538 83
imp 5539 83
all 5540
imp 5541 83
= 6 344
imp 5543 83
s 167
+ 5545 1
= 5546 431
imp 5547 83
all 5548
imp 5549 83
+ 442 167
= 5551 344
imp 5552 83
all 5553
imp 5554 83
imp 5555 83
imp 5550 5556
imp 5557 83
spec 5540 6 866
= 168 431
imp 5560 83
all 5561
imp 5562 83
= 167 1
imp 5564 83
s 344
+ 5566 1
= 5567 5
imp 5568 83
all 5569
imp 5570 83
imp 5565 5571
imp 3191 5572
spec 209 6 866
spec 5573 344 5574
mp 5563 5575 866
mp 5544 5576 866
mp 5550 866 5577
+ 349 6
= 5579 167
spec 5553 1 866
+ 439 167
= 5582 1
s 350
+ 439 17
s 5585
= 5586 192
refl 5584
law 5588
subst 5587 350 17 866 5589
addS 349 5
law 5591
subst 5583 5584 167 5590 5592
mp 5580 5581 5593
intro 5594
mp 5555 5578 5595
intro 5596
mp 5558 5559 5597
intro 5598
mp 5542 866 5599
intro 5600
+ 442 0
= 5602 344
imp 5603 83
all 5604
imp 5605 83
imp 5606 83
imp 1386 5607
imp 5608 83
spec 5540 0 866
spec 222 111 866
mp 1386 866 5611
* 344 192
+ 5613 0
= 5614 167
spec 5604 192 866
+ 5139 0
= 5617 1
+ 349 344
= 4982 1
+ 64 1
+ 64 167
= 5621 5622
= 1 431
= 1 167
refl 6
law 5626
subst 5625 6 344 866 5627
refl 344
law 5629
subst 5624 344 6 5628 5630
+ 58 6
refl 5632
law 5633
subst 5623 6 344 5631 5634
subst 5620 5579 167 5593 5635
mulS 344 1
law 5637
add0 5613
law 5639
subst 5618 5613 5619 5638 5640
subst 5618 5619 167 5636 5641
mp 5615 5616 5642
intro 5643
mp 5606 5612 5644
intro 5645
mp 5609 5610 5646
intro 5647
mp 5542 866 5648
intro 5649
mp 5544 5601 5650
intro 5651
dne 5652
mp 5542 866 5653
intro 5654
gen 5655
mp 353 5530 5656
intro 5657
dne 5658
intro 5659
mp 348 866 866
intro 5661
intro 5662
mp 356 866 5663
intro 5664
dne 5665
mp 348 5660 5666
mp 5524 866 5667
intro 5668
gen 5669
mp 359 866 5670
intro 5671
dne 5672
intro 5673
gen 5674
mp 5472 5513 5675
gen 5676
mp 362 5460 5677
intro 5678
spec 197 1 866
mp 191 5680 4252
intro 5681
gen 5682
mp 343 5679 5683
intro 5684
= 643 3224
imp 5686 83
all 5687
imp 5688 83
imp 5689 83
all 5690
imp 5691 83
= 1288 2213
imp 5693 83
all 5694
imp 5695 83
imp 5696 83
all 5697
imp 5698 83
spec 5697 1 866
= 317 315
spec 5687 5 866
+ 126 1920
= 1 5703
refl 315
law 5705
subst 5704 315 317 866 5706
mp 5701 5702 5707
intro 5708
mp 5689 5700 5709
intro 5710
mp 5699 866 5711
intro 5712
gen 5713
mp 320 866 5714
intro 5715
dne 5716
mp 5692 866 5717
intro 5718
gen 5719
mp 323 866 5720
intro 5721
dne 5722
intro 5723
gen 5724
gen 5725
gen 5726
mp 337 5685 5727
intro 5728
= 316 111
imp 5730 83
all 5731
imp 5732 83
+ 111 145
= 316 5734
imp 5735 83
all 5736
imp 5737 83
= 316 145
imp 5739 83
all 5740
imp 5741 83
= 565 3414
imp 5743 83
all 5744
imp 5745 83
= 565 126
imp 5747 83
all 5748
imp 5749 83
imp 5746 5750
imp 3458 5751
= 731 18
imp 5753 83
all 5754
imp 5755 83
= 731 17
imp 5757 83
all 5758
imp 5759 83
imp 5756 5760
imp 3499 5761
all 5762
spec 296 111 866
spec 5763 17 5764
spec 5752 147 5765
= 147 147
spec 5740 5 866
refl 147
law 5769
mp 5767 5768 5770
intro 5771
mp 5742 5766 5772
= 275 298
spec 5736 1 866
= 314 1
= 1 5734
refl 298
law 5778
subst 5777 298 299 866 5779
+ 0 314
= 1 5781
= 5781 1
+ 0 3729
spec 3 3729 866
= 5781 2
* 1 126
= 316 5787
spec 66 111 866
spec 5788 1 5789
refl 299
law 5791
subst 5786 275 3729 5790 5792
subst 5783 5784 3729 5785 5793
subst 5782 299 3729 5794 5792
subst 5776 3729 299 5795 5790
subst 5776 299 298 5780 5796
mp 5774 5775 5797
intro 5798
mp 5738 5773 5799
mp 5733 866 5800
intro 5801
gen 5802
mp 302 866 5803
intro 5804
dne 5805
mp 279 866 5806
intro 5807
gen 5808
mp 305 866 5809
intro 5810
dne 5811
intro 5812
gen 5813
gen 5814
mp 313 5729 5815
intro 5816
= 275 3253
imp 5818 83
all 5819
imp 5820 83
= 316 17
imp 5822 83
all 5823
imp 5824 83
= 316 18
imp 5826 83
all 5827
imp 5828 83
imp 5829 1777
imp 5825 5830
= 565 17
imp 5832 83
all 5833
imp 5834 83
= 565 18
imp 5836 83
all 5837
imp 5838 83
imp 5839 3458
imp 5835 5840
all 5841
spec 291 17 866
spec 5842 1 5843
spec 5831 5 5844
mp 287 5845 866
spec 3205 1 4428
subst 1777 8 13 5847 866
mp 5821 5846 5848
intro 5849
intro 5850
gen 5851
gen 5852
gen 5853
mp 297 5817 5854
intro 5855
= 316 596
imp 5857 83
all 5858
= 565 111
imp 5860 83
all 5861
imp 5862 83
+ 3627 1
= 5864 126
imp 5865 83
all 5866
imp 5867 83
spec 86 126 866
subst 3499 0 17 4290 5869
intro 5870
= 112 0
imp 5872 83
all 5873
imp 5874 83
spec 273 17 866
+ 0 126
= 3357 5877
imp 5878 83
all 5879
imp 5880 83
+ 0 5
= 3836 5882
imp 5883 83
all 5884
imp 5885 83
= 127 0
imp 5887 83
all 5888
imp 5889 83
imp 5886 5890
+ 3427 1
= 5892 18
imp 5893 83
all 5894
imp 5895 83
imp 5896 4016
all 5897
spec 165 17 866
spec 5898 0 5899
spec 5891 111 5900
= 5864 5877
imp 5902 83
all 5903
imp 5904 83
= 3357 3627
imp 5906 83
all 5907
imp 5908 83
+ 433 126
= 3371 5910
imp 5911 83
all 5912
imp 5913 83
+ 5910 1
= 5915 5
imp 5916 83
all 5917
imp 5918 83
imp 5919 3383
imp 5914 5920
+ 0 111
spec 3398 596 3399
spec 5921 5922 5923
= 564 596
= 3356 1
imp 5926 3383
spec 109 564 866
spec 5927 596 5928
= 1 3627
spec 3104 17 3105
refl 596
law 5932
subst 5930 596 564 5931 5933
mp 5925 5929 5934
mp 5909 5924 5935
= 127 5877
imp 5937 83
all 5938
imp 5939 83
= 5915 433
imp 5941 83
all 5942
imp 5943 83
imp 3413 5919
imp 5944 5945
+ 728 433
+ 5947 1
= 5948 17
imp 5949 83
all 5950
imp 5951 83
= 5948 5
imp 5953 83
all 5954
imp 5955 83
imp 107 5956
imp 5952 5957
all 5958
spec 124 596 866
spec 5959 111 5960
spec 5946 5922 5961
mp 5868 5962 866
= 111 5922
imp 1931 3413
spec 109 111 866
spec 5965 5922 5966
= 1 5877
spec 3 111 866
refl 5922
law 5970
subst 5968 5922 111 5969 5971
mp 5964 5967 5972
mp 5940 5963 5973
mp 5905 5936 5974
mp 5881 5901 5975
mp 5875 5876 5976
mp 381 5871 5977
intro 5978
= 1926 126
imp 5980 83
all 5981
imp 5982 83
= 5864 562
imp 5984 83
all 5985
imp 5986 83
= 5915 3787
imp 5988 83
all 5989
imp 5990 83
+ 3787 1
= 5992 5
imp 5993 83
all 5994
imp 5995 83
imp 5996 5919
imp 5991 5997
spec 5959 316 5960
spec 5998 111 5999
= 596 316
= 3627 1
imp 6002 5919
spec 109 596 866
spec 6003 316 6004
= 1 562
refl 316
law 6007
subst 6006 316 596 866 6008
mp 6001 6005 6009
mp 5987 6000 6010
= 4121 126
imp 6012 83
all 6013
imp 6014 83
= 1926 1920
imp 6016 83
all 6017
imp 6018 83
= 5992 1943
imp 6020 83
all 6021
imp 6022 83
+ 1943 1
= 6024 5
imp 6025 83
all 6026
imp 6027 83
imp 6028 5996
imp 6023 6029
+ 2711 1
= 6031 17
imp 6032 83
all 6033
imp 6034 83
= 6031 5
imp 6036 83
all 6037
imp 6038 83
imp 107 6039
imp 6035 6040
all 6041
spec 124 316 866
spec 6042 314 6043
spec 6030 111 6044
= 2765 728
imp 6046 83
all 6047
imp 6048 83
= 5992 729
imp 6050 83
all 6051
imp 6052 83
imp 107 6053
imp 6049 6054
= 3013 1355
imp 6056 83
all 6057
imp 6058 83
+ 2719 1
= 6060 1677
imp 6061 83
all 6062
imp 6063 83
imp 107 6064
imp 6059 6065
all 6066
= 3068 111
imp 6068 83
all 6069
imp 6070 83
+ 2716 1
= 6072 147
imp 6073 83
all 6074
imp 6075 83
imp 107 6076
imp 6071 6077
all 6078
all 6079
spec 156 126 866
spec 6080 126 6081
spec 6067 1 6082
spec 6055 5 6083
spec 91 126 866
mp 3424 6084 6085
mp 203 6086 5255
mp 6019 6045 6087
= 314 111
= 1920 1
imp 6090 6028
spec 109 314 866
spec 6091 111 6092
mp 6089 6093 866
mp 6015 6088 6094
mp 5983 6011 6095
mp 5868 5979 6096
mp 5863 866 6097
intro 6098
= 731 126
imp 6100 83
all 6101
imp 6102 83
spec 6101 1 866
= 3224 3627
+ 1 729
= 6106 3103
= 729 126
imp 6107 6108
+ 1 2719
= 6110 13
= 2719 5
imp 6111 6112
all 6113
spec 46 565 866
spec 6114 111 6115
spec 6109 126 6116
= 730 1
+ 1920 565
+ 1943 729
= 6120 1
* 433 25
* 728 134
= 6123 1
= 6123 731
refl 6122
law 6126
subst 6125 25 5 866 6127
subst 6124 562 3627 866 6128
= 1 6123
* 728 112
+ 1943 731
= 6131 6132
* 1355 8
+ 1677 1679
= 6134 6135
all 6136
spec 74 433 866
spec 6137 17 6138
spec 6133 1 6139
subst 6130 6122 6119 6140 6127
subst 6121 6122 3627 6129 6141
= 730 6106
= 1 1943
refl 1920
law 6145
subst 6144 1920 126 866 6146
refl 3224
law 6148
subst 6143 126 1920 6147 6149
subst 6118 6119 3627 6142 6150
mp 6105 6117 6151
mp 5860 6104 6152
intro 6153
mp 6103 866 6154
intro 6155
gen 6156
mp 106 866 6157
intro 6158
dne 6159
mp 5863 866 6160
intro 6161
mp 199 6099 6162
intro 6163
dne 6164
mp 5863 866 6165
intro 6166
gen 6167
mp 5859 866 6168
intro 6169
dne 6170
mp 5825 866 6171
intro 6172
gen 6173
mp 278 866 6174
intro 6175
dne 6176
intro 6177
intro 6178
gen 6179
gen 6180
gen 6181
mp 292 5856 6182
intro 6183
spec 213 1 866
spec 212 0 6185
mp 272 6186 866
mp 96 6187 4031
intro 6188
gen 6189
mp 274 6184 6190
intro 6191
spec 1006 1 866
= 879 1
subst 514 5 254 866 2572
* 949 1
* 949 5
= 6197 1
+ 55 55
* 51 5
+ 6200 6200
= 6201 1
+ 1 55
+ 5 6200
= 6204 8
spec 56 1 866
refl 6203
law 6207
subst 6205 55 1 6206 6208
+ 1 6200
= 6201 6210
refl 6199
law 6212
subst 6211 55 1 6206 6213
subst 6202 6203 254 6209 6214
= 6196 6199
+ 51 5
* 6217 1
+ 55 59
= 6218 6219
all 6220
spec 80 51 866
spec 6221 51 6222
spec 6216 1 6223
subst 6198 6199 254 6215 6224
= 879 64
refl 236
law 6227
subst 6226 224 949 966 6228
subst 6194 6196 254 6225 6229
subst 6194 254 5 6195 6230
mp 259 6193 6231
intro 6232
mp 1008 866 6233
intro 6234
gen 6235
mp 257 866 6236
intro 6237
dne 6238
intro 6239
mp 263 866 6240
spec 1002 1 866
= 1 879
subst 6243 236 5 866 6228
subst 475 236 254 6230 6244
mp 255 6242 6245
intro 6246
mp 1004 866 6247
intro 6248
gen 6249
mp 261 866 6250
intro 6251
dne 6252
intro 6253
mp 264 6241 6254
intro 6255
gen 6256
mp 268 6192 6257
intro 6258
= 8 51
imp 6260 83
all 6261
imp 6262 83
spec 212 51 6185
spec 216 1 866
spec 215 51 6265
mp 245 866 866
intro 6267
intro 6268
mp 247 866 6269
intro 6270
dne 6271
spec 222 51 866
mp 231 6272 6273
mp 235 866 866
intro 6275
intro 6276
mp 243 6274 6277
intro 6278
dne 6279
mp 235 6266 6280
mp 6263 6264 6281
mp 341 6282 4036
intro 6283
intro 6284
gen 6285
gen 6286
mp 253 6259 6287
intro 6288
gen 4278
mp 223 6289 6290
intro 6291
+ 17 51
+ 6293 1
+ 5 51
= 6294 6295
imp 6296 83
all 6297
imp 6298 83
= 3836 18
imp 6300 83
all 6301
imp 6302 83
imp 6303 3346
all 6304
spec 165 5 866
spec 6305 1 6306
spec 163 51 6307
= 168 6295
imp 6309 83
all 6310
imp 6311 83
= 6294 167
imp 6313 83
all 6314
imp 6315 83
+ 111 51
+ 6317 1
= 6318 344
imp 6319 83
all 6320
imp 6321 83
= 6318 5
imp 6323 83
all 6324
imp 6325 83
imp 3191 6326
imp 6322 6327
+ 1 51
+ 126 51
+ 6330 1
= 6331 17
imp 6332 83
all 6333
imp 6334 83
= 6331 5
imp 6336 83
all 6337
imp 6338 83
imp 107 6339
imp 6335 6340
all 6341
spec 124 6295 866
spec 6342 6 6343
spec 6328 6329 6344
= 6295 6
= 6293 1
imp 6347 6326
spec 109 6295 866
spec 6348 6 6349
spec 3205 51 4428
= 1 6293
s 3636
s 2592
= 6354 192
refl 6353
law 6356
subst 6355 3636 5 3639 6357
addS 5 0
law 6359
subst 6347 6353 6 6358 6360
refl 6295
law 6362
subst 6352 6295 6 6361 6363
subst 5564 6295 6217 6351 6364
subst 5625 6 6217 6365 5627
subst 6347 6217 6 6366 6351
mp 6346 6350 6367
mp 6316 6345 6368
= 7 6295
imp 6370 83
all 6371
imp 6372 83
imp 185 3191
imp 4692 6374
spec 3200 192 3201
spec 6375 6329 6376
mp 172 6377 866
= 192 6329
= 6 1
imp 6380 185
spec 109 192 866
spec 6381 6329 6382
= 1 6295
spec 15 1 866
spec 14 51 6385
refl 6329
law 6387
subst 6384 6329 218 6386 6388
= 6295 1
s 973
= 6353 192
add0 1
law 6393
refl 6391
law 6395
subst 6392 973 1 6394 6396
addS 1 0
law 6398
subst 6390 6391 192 6397 6399
subst 6384 6329 192 6400 6388
subst 6380 6329 218 6386 6401
subst 6380 218 6329 6389 6402
mp 6379 6383 6403
mp 6373 6378 6404
mp 6312 6369 6405
mp 6299 6308 6406
intro 6407
gen 6408
gen 6409
mp 217 6292 6410
intro 6411
spec 3200 1 3201
spec 3255 5 6413
imp 476 3191
imp 120 6415
spec 209 5 866
spec 6416 1 6417
mp 107 6418 866
mp 186 6419 866
mp 185 6414 6420
mp 203 6421 866
mp 3280 3281 6422
intro 6423
dne 6424
intro 6425
intro 6426
gen 6427
gen 6428
mp 214 6412 6429
intro 6430
mp 191 5680 866
= 432 111
imp 6433 83
all 6434
imp 6435 83
spec 6434 1 866
+ 431 5
= 6438 1
= 1 132
refl 134
law 6441
subst 6440 134 17 866 6442
subst 487 17 134 6443 4289
= 6438 127
+ 51 2810
+ 111 192
+ 126 6
= 1 6448
= 6448 1
+ 111 218
+ 126 6217
= 6452 1
+ 51 112
+ 51 3414
= 6455 218
spec 3104 1 3105
refl 6454
law 6458
subst 6456 112 2810 6457 6459
+ 126 218
+ 51 127
= 6461 6462
+ 433 8
+ 5 2753
= 6464 6465
all 6466
spec 34 111 866
spec 6467 51 6468
spec 6463 1 6469
subst 6453 6454 6446 6460 6470
= 6448 127
refl 6447
law 6473
subst 6472 192 218 6402 6474
subst 6450 6451 6446 6471 6475
subst 6449 6447 6446 6476 6474
+ 51 111
+ 6478 1
+ 51 126
+ 6480 5
= 6481 1
+ 6480 1
= 6483 6462
+ 6217 1
+ 51 8
= 6485 6486
all 6487
spec 23 51 866
spec 6488 111 6489
spec 6484 1 6490
subst 6482 6454 6446 6460 6491
= 6438 13
= 431 1
spec 3104 51 3105
= 1 6330
= 6330 1
s 2603
s 3671
= 6499 192
refl 6498
law 6501
subst 6500 2603 111 2605 6502
addS 111 0
law 6504
subst 6497 6498 344 6503 6505
refl 6317
law 6507
subst 6496 6317 344 6506 6508
subst 6494 6317 6478 6495 6509
refl 454
law 6511
subst 6493 344 6478 6510 6512
subst 6439 6479 6446 6492 6513
subst 6439 6446 6447 6477 6514
subst 6445 192 5 5357 6515
subst 6439 134 17 6444 6516
mp 1247 6437 6517
intro 6518
mp 6436 866 6519
intro 6520
gen 6521
mp 195 6432 6522
intro 6523
dne 6524
mp 1250 866 6525
intro 6526
= 111 112
subst 6528 0 1 3540 3546
subst 3532 25 5 866 6529
mp 37 866 6530
intro 6531
dne 6532
mp 1250 866 6533
intro 6534
mp 191 6527 6535
intro 6536
dne 6537
mp 1250 866 6538
intro 6539
gen 6540
mp 106 866 6541
intro 6542
dne 6543
intro 6544
intro 6545
gen 6546
gen 6547
mp 210 6431 6548
intro 6549
imp 185 83
= 8 167
imp 6552 83
all 6553
imp 6554 83
imp 6551 6555
all 6556
imp 205 6557
all 6558
imp 96 83
imp 6560 272
all 6561
ind 205
mp 96 866 4031
intro 6564
dne 6565
intro 6566
gen 6567
mp 6562 6563 6568
= 25 344
imp 6570 83
all 6571
imp 6572 83
= 8 431
imp 6574 83
all 6575
imp 6576 83
spec 174 1 866
spec 173 17 6578
imp 3187 83
imp 6580 4701
spec 6581 1 866
imp 3187 4660
spec 174 17 866
spec 6583 1 6584
mp 120 6585 866
subst 1390 192 5 5357 6586
mp 1250 866 6587
intro 6588
mp 3316 6582 6589
mp 3156 6579 6590
subst 6577 192 5 5357 6591
mp 6573 866 6592
intro 6593
gen 6594
mp 195 6432 6595
intro 6596
dne 6597
mp 6555 866 6598
intro 6599
= 8 344
imp 6601 83
all 6602
imp 6603 83
spec 96 6 866
subst 6604 0 1 3540 6605
mp 6555 866 6606
intro 6607
mp 191 6600 6608
intro 6609
dne 6610
intro 6611
gen 6612
intro 6613
gen 6614
mp 6559 6569 6615
mp 206 6550 6616
intro 6617
= 192 0
imp 6619 83
= 6 192
imp 6621 83
all 6622
imp 6623 83
imp 6620 6624
imp 197 6625
all 6626
imp 1806 83
= 0 192
imp 6629 83
all 6630
imp 6631 83
imp 6628 6632
ind 197
mp 1806 866 1857
intro 6635
dne 6636
intro 6637
mp 6633 6634 6638
= 192 192
spec 6622 1 866
refl 192
law 6642
mp 6640 6641 6643
intro 6644
intro 6645
intro 6646
gen 6647
mp 6627 6639 6648
mp 198 6618 6649
intro 6650
mp 185 6414 866
spec 109 1 866
spec 108 5 6653
mp 226 6654 2573
mp 203 6652 6655
mp 3280 3281 6656
intro 6657
intro 6658
gen 6659
gen 6660
mp 189 6651 6661
intro 6662
nz 1
law 6664
+ 5 192
= 6666 3636
+ 1 6
= 6668 973
= 6 0
imp 6669 6670
+ 1 167
= 6672 13
= 167 5
imp 6673 6674
all 6675
spec 46 192 866
spec 6676 0 6677
spec 6671 5 6678
+ 17 6
= 6680 1
+ 167 5
= 6682 1
subst 6683 5 3636 3642 866
+ 51 13
= 1 6682
+ 51 17
+ 6687 5
= 6688 1
+ 51 18
= 6690 218
refl 6486
law 6692
subst 6691 8 13 5847 6693
+ 6687 1
+ 51 25
= 6695 6696
spec 6488 5 6489
spec 6697 1 6698
subst 6689 6486 6685 6694 6699
= 6682 13
refl 7
law 6702
subst 6701 6 6217 6365 6703
subst 6683 6485 6685 6700 6704
subst 6686 7 6685 6705 6703
+ 5 218
+ 17 6217
= 6708 1
+ 17 218
= 6710 6696
+ 111 8
+ 5 112
= 6712 6713
all 6714
spec 34 5 866
spec 6715 51 6716
spec 6711 1 6717
subst 6709 6486 6685 6694 6718
= 6680 25
refl 6666
law 6721
subst 6720 192 218 6402 6722
subst 6681 6707 6685 6719 6723
subst 6681 6685 7 6706 6724
subst 6681 7 3636 6684 6725
mp 6667 6679 6726
mp 6619 6665 6727
mp 83 866 6728
intro 6729
gen 6730
mp 178 866 6731
intro 6732
dne 6733
intro 6734
gen 6735
mp 181 6663 6736
intro 6737
spec 4690 1 866
+ 344 5
= 6740 192
subst 514 5 25 3518 2572
= 6740 1
+ 51 42
s 25
s 134
= 1 6746
= 6746 1
+ 42 51
+ 623 51
= 6750 1
+ 1 6687
= 6707 6486
spec 34 1 866
spec 33 51 6754
spec 6753 17 6755
+ 1 6293
+ 5 6317
= 6758 8
spec 2811 51 2812
refl 6757
law 6761
subst 6759 6293 6687 6760 6762
= 3282 6713
spec 23 1 866
spec 22 17 6765
spec 6764 51 6766
subst 6751 6757 6752 6763 6767
subst 6751 6752 6744 6756 6768
s 42
= 1 6750
+ 42 0
s 6772
+ 623 0
s 6774
= 6775 192
add0 42
law 6777
refl 6773
law 6779
subst 6776 6772 42 6778 6780
addS 42 0
law 6782
subst 6751 6773 6770 6781 6783
refl 6749
law 6785
subst 6771 6749 6770 6784 6786
= 6746 192
refl 6745
law 6789
subst 6788 25 42 2813 6790
subst 6748 6770 6749 6787 6791
subst 6748 6749 6744 6769 6792
subst 6747 6745 6744 6793 6790
+ 6478 5
= 6795 1
+ 51 134
= 6797 218
refl 6696
law 6799
subst 6798 25 42 2813 6800
= 6479 6454
spec 6488 17 6489
spec 6802 1 6803
subst 6796 6696 6744 6801 6804
= 6740 13
= 344 1
= 1 6317
= 6317 1
= 6498 192
refl 6354
law 6811
subst 6810 2592 17 2594 6812
addS 17 0
law 6814
subst 6809 6354 167 6813 6815
refl 6293
law 6817
subst 6808 6293 167 6816 6818
subst 6807 6293 6687 6760 6819
refl 168
law 6821
subst 6806 167 6687 6820 6822
subst 6743 6695 6744 6805 6823
subst 6743 6744 6745 6794 6824
subst 6741 25 5 6742 6825
mp 169 6739 6826
intro 6827
mp 4692 866 6828
intro 6829
gen 6830
mp 106 866 6831
intro 6832
dne 6833
intro 6834
gen 6835
gen 6836
mp 175 6738 6837
intro 6838
spec 129 1 866
+ 112 5
= 6841 18
= 3836 112
= 3414 111
imp 6843 6844
= 3426 8
= 3425 5
imp 6846 6847
all 6848
spec 40 112 866
spec 6849 17 6850
spec 6845 5 6851
+ 3414 17
= 6853 1
+ 1 623
+ 132 5
= 1 6856
= 6856 1
+ 561 5
= 6859 1
+ 5 2810
spec 6715 1 6716
spec 32 111 6862
+ 17 3414
= 6864 25
refl 6713
law 6866
subst 6865 112 2810 6457 6867
+ 17 127
= 3291 6869
= 158 6712
all 6871
spec 23 5 866
spec 6872 111 6873
spec 6870 1 6874
subst 6860 6713 6861 6868 6875
subst 6860 6861 6855 6863 6876
= 6856 13
refl 158
law 6879
subst 6878 134 623 3106 6880
subst 6858 3282 6855 6877 6881
subst 6857 158 6855 6882 6880
+ 2810 5
+ 3161 17
= 6885 1
+ 1 134
+ 5 132
= 6888 8
refl 6887
law 6890
subst 6889 134 623 3106 6891
+ 3161 1
= 6893 3819
spec 22 111 6765
spec 6894 5 6895
subst 6886 6887 6855 6892 6896
= 6853 42
refl 6841
law 6899
subst 6898 112 2810 6457 6900
subst 6854 6884 6855 6897 6901
subst 6854 6855 158 6883 6902
subst 6854 158 18 866 6903
mp 6842 6852 6904
mp 113 6840 6905
intro 6906
mp 131 866 6907
intro 6908
gen 6909
mp 161 866 6910
intro 6911
dne 6912
intro 6913
gen 6914
gen 6915
gen 6916
mp 166 6839 6917
intro 6918
* 433 111
+ 6920 1
= 6921 145
imp 6922 83
all 6923
imp 6924 83
* 728 126
+ 6926 1
= 6927 6920
imp 6928 83
all 6929
imp 6930 83
* 5 111
+ 6932 316
+ 6920 6933
= 6934 145
spec 6929 6933 866
* 17 126
+ 6937 64
+ 6926 6938
= 6939 3729
= 1 3439
refl 3427
law 6942
subst 6941 3427 126 866 6943
subst 1342 126 3427 6944 4820
* 3439 5
+ 6937 6946
+ 6926 6947
* 3439 1
= 6948 6949
= 1 3414
refl 112
law 6952
subst 6951 112 17 866 6953
subst 487 17 112 6954 4289
= 6948 1
* 111 433
+ 6932 6957
+ 3803 6958
+ 64 6959
* 3427 112
* 3439 3414
= 1 6962
= 6962 1
* 3168 2810
+ 17 728
* 6966 3161
= 6967 1
+ 64 6932
+ 3803 6957
+ 6969 6970
* 5 17
+ 6972 6937
* 126 728
+ 3809 6974
+ 6973 6975
= 6976 1
+ 6932 6970
+ 64 6978
+ 6937 6975
+ 6972 6980
+ 6972 1
= 6981 6982
+ 6937 3814
+ 6937 1
+ 3809 6985
= 6984 6986
+ 6957 8
+ 6957 1
+ 5 6989
= 6988 6990
all 6991
spec 34 6932 866
spec 6992 3803 6993
spec 6987 6957 6994
refl 6979
law 6996
subst 6983 6978 6959 6995 6997
+ 6973 1
+ 6972 6985
= 6999 7000
* 17 111
+ 7002 5
+ 7003 1
+ 7002 8
= 7004 7005
all 7006
spec 23 64 866
spec 7007 6932 7008
spec 7001 6970 7009
subst 6977 6979 6960 6998 7010
* 5 2810
* 433 2810
+ 7012 7013
* 17 3161
* 728 3161
+ 7015 7016
= 7017 1
+ 6969 7013
+ 6973 7016
= 7020 6999
= 7016 1
+ 565 6920
+ 729 6926
= 7024 1
+ 3803 6920
+ 3809 6926
= 7027 3814
spec 3846 111 3847
refl 7026
law 7030
subst 7028 6920 6957 7029 7031
+ 1 6926
= 7024 7033
refl 7023
law 7035
subst 7034 565 3803 3848 7036
subst 7025 7026 6970 7032 7037
* 728 8
+ 729 731
= 7039 7040
spec 6137 1 6138
spec 7041 111 7042
subst 7022 7023 6970 7038 7043
refl 7019
law 7045
subst 7021 7013 6970 7044 7046
+ 1 7016
= 7017 7048
= 7015 1
+ 59 6932
+ 69 6937
+ 1 6937
= 7052 7053
= 70 3722
spec 66 5 866
spec 7055 1 7056
refl 7051
law 7058
subst 7054 59 64 7057 7059
* 111 8
+ 147 275
= 7061 7062
all 7063
spec 74 5 866
spec 7064 1 7065
spec 72 111 7066
subst 7050 7051 6969 7060 7067
refl 7014
law 7069
subst 7049 7012 6969 7068 7070
subst 7018 7019 6971 7047 7071
* 6966 1
+ 70 731
= 7073 7074
* 134 1
+ 275 59
= 7076 7077
all 7078
spec 80 5 866
spec 7079 433 7080
spec 7075 2810 7081
subst 6968 7014 6971 7072 7082
subst 6968 6971 6960 7011 7083
* 3168 112
* 6966 3414
= 7086 7073
refl 7085
law 7088
subst 7087 112 2810 6457 7089
* 1 3414
= 6962 7091
spec 2883 5 2884
refl 6961
law 7094
subst 7092 3427 3168 7093 7095
subst 6964 7085 6965 7090 7096
subst 6964 6965 6960 7084 7097
subst 6963 6961 6960 7098 7095
+ 3803 6932
+ 64 7100
+ 6957 7101
+ 3809 6937
+ 6972 7103
+ 6974 7104
= 7105 1
+ 6957 7100
+ 64 7107
+ 6974 7103
+ 6972 7109
= 7110 6982
= 7109 1
+ 6957 6932
+ 3803 7113
+ 6974 6937
+ 3809 7115
= 7116 3814
+ 6974 1
+ 1 6974
= 7118 7119
spec 15 6957 866
spec 7120 6932 7121
refl 7114
law 7123
subst 7117 7113 6958 7122 7124
+ 6974 3814
+ 3809 7118
= 7126 7127
* 433 1355
+ 7129 8
+ 7129 1
+ 5 7131
= 7130 7132
all 7133
spec 34 6957 866
spec 7134 3803 7135
spec 7128 6932 7136
subst 7112 7114 6959 7125 7137
refl 7108
law 7139
subst 7111 7107 6959 7138 7140
+ 6974 6982
+ 6972 7118
= 7142 7143
spec 7134 64 7135
spec 7144 7100 7145
subst 7106 7108 6960 7141 7146
* 3427 1
+ 6932 7148
+ 6957 7149
+ 6974 6947
= 7151 7118
= 6947 1
+ 64 3803
+ 6932 7154
+ 6972 3809
+ 6937 7156
= 7157 1
+ 6932 3803
+ 64 7159
+ 6937 3809
+ 6972 7161
= 7162 6982
= 6985 7053
spec 15 6932 866
spec 7164 3803 7165
refl 7160
law 7167
subst 7163 7159 7100 7166 7168
+ 6937 6982
= 7170 7000
spec 6992 64 6993
spec 7171 3803 7172
subst 7158 7160 7101 7169 7173
= 6947 6985
= 6946 1
* 3168 1
* 6966 5
= 7178 1
+ 59 565
+ 69 729
= 7181 1
+ 64 565
+ 6972 729
= 7184 6982
refl 7183
law 7186
subst 7185 565 3803 3848 7187
= 7181 6106
refl 7180
law 7190
subst 7189 59 64 7057 7191
subst 7182 7183 7154 7188 7192
spec 7075 1 7081
subst 7179 7180 7154 7193 7194
= 6946 64
refl 7148
law 7197
subst 7196 3427 3168 7093 7198
subst 7176 7177 7154 7195 7199
refl 7149
law 7201
subst 7175 7148 7154 7200 7202
subst 7153 7155 7101 7174 7203
refl 7150
law 7205
subst 7152 7149 7101 7204 7206
+ 1 6947
= 6948 7208
+ 6920 7149
refl 7210
law 7211
subst 7209 6920 6957 7029 7212
subst 6956 7150 7102 7207 7213
subst 6956 7102 6960 7147 7214
subst 6956 6960 6961 7099 7215
subst 6950 112 17 6955 7216
subst 6940 3427 126 6945 7217
mp 6935 6936 7218
intro 7219
mp 6931 866 7220
intro 7221
gen 7222
mp 115 866 7223
intro 7224
dne 7225
mp 6925 866 7226
intro 7227
gen 7228
mp 130 866 7229
intro 7230
dne 7231
intro 7232
intro 7233
gen 7234
gen 7235
gen 7236
gen 7237
mp 157 6919 7238
intro 7239
+ 433 111
+ 7241 1
= 7242 132
imp 7243 83
all 7244
imp 7245 83
+ 728 126
+ 7247 1
= 7248 7241
imp 7249 83
all 7250
imp 7251 83
+ 7241 8
= 7253 132
spec 7250 8 866
+ 7247 18
= 7256 2810
= 7256 3440
= 7256 1
+ 5 3767
+ 1 7260
+ 3427 112
+ 3439 3414
= 1 7263
= 7263 1
+ 3168 2810
+ 6966 3161
= 7267 1
+ 1 3767
+ 5 7269
spec 32 3767 6862
+ 433 2810
+ 5 7272
+ 728 3161
+ 17 7274
= 7275 25
= 7274 1
+ 1 7241
+ 5 7247
= 7279 8
spec 2883 111 2884
refl 7278
law 7282
subst 7280 7241 3767 7281 7283
+ 1355 8
+ 5 3013
= 7285 7286
all 7287
spec 34 433 866
spec 7288 1 7289
spec 2767 111 7290
subst 7277 7278 7269 7284 7291
refl 7273
law 7293
subst 7276 7272 7269 7292 7294
+ 6966 1
+ 17 2765
= 7296 7297
spec 6872 433 6873
spec 7298 2810 7299
subst 7268 7273 7270 7295 7300
subst 7268 7270 7261 7271 7301
+ 3168 112
+ 6966 3414
= 7304 7296
refl 7303
law 7306
subst 7305 112 2810 6457 7307
+ 1 3414
= 7263 7309
refl 7262
law 7311
subst 7310 3427 3168 7093 7312
subst 7265 7303 7266 7308 7313
subst 7265 7266 7261 7302 7314
subst 7264 7262 7261 7315 7312
+ 3767 13
+ 3777 3253
= 7318 1
+ 1 3168
+ 111 7320
+ 5 6966
+ 126 7322
= 7323 1
+ 111 3168
+ 1 7325
+ 126 6966
+ 5 7327
= 7328 8
+ 126 25
= 7330 6869
spec 6467 5 6468
spec 7331 433 7332
refl 7326
law 7334
subst 7329 7325 7260 7333 7335
spec 6467 1 6468
spec 3820 3168 7337
subst 7324 7326 7261 7336 7338
+ 433 13
+ 111 7340
+ 728 3253
+ 126 7342
= 7343 127
= 7342 1
+ 1 3427
+ 5 3439
= 7347 8
refl 7346
law 7349
subst 7348 3427 3168 7093 7350
spec 2767 5 7290
subst 7345 7346 7320 7351 7352
refl 7341
law 7354
subst 7344 7340 7320 7353 7355
+ 3777 1
+ 126 2765
= 7357 7358
= 5892 6464
all 7360
spec 23 111 866
spec 7361 433 7362
spec 7359 13 7363
subst 7319 7341 7321 7356 7364
subst 7319 7321 7261 7339 7365
+ 3767 8
+ 3777 18
= 7368 7357
refl 7367
law 7370
subst 7369 8 13 5847 7371
+ 1 18
= 7256 7373
refl 7253
law 7375
subst 7374 7241 3767 7281 7376
subst 7259 7367 7317 7372 7377
subst 7259 7317 7261 7366 7378
subst 7259 7261 7262 7316 7379
subst 7258 112 17 6955 7380
subst 7257 3427 126 6945 7381
mp 7254 7255 7382
intro 7383
mp 7252 866 7384
intro 7385
gen 7386
mp 115 866 7387
intro 7388
dne 7389
mp 7246 866 7390
intro 7391
gen 7392
mp 130 866 7393
intro 7394
dne 7395
intro 7396
intro 7397
gen 7398
gen 7399
gen 7400
gen 7401
mp 144 7240 7402
intro 7403
= 3818 17
spec 4118 8 866
+ 433 18
= 7407 1
= 7407 13
= 1 3425
refl 3414
law 7411
subst 7410 3414 111 866 7412
refl 111
law 7414
subst 1321 111 3414 7413 7415
+ 1 3161
+ 3425 5
= 1 7418
= 7418 1
+ 3303 5
= 7421 1
+ 5 3103
spec 32 126 6862
+ 17 3427
= 7425 25
spec 2755 1 2756
refl 3819
law 7428
subst 7426 127 3103 7427 7429
+ 17 2753
= 3304 7431
spec 6872 126 6873
spec 7432 1 7433
subst 7422 3819 7423 7430 7434
subst 7422 7423 7417 7424 7435
= 7418 13
spec 2755 5 2756
refl 3836
law 7439
subst 7437 3414 3161 7438 7440
subst 7420 6893 7417 7436 7441
subst 7419 3836 7417 7442 7440
+ 126 13
+ 433 3253
= 7445 1
+ 5 3425
= 7447 8
refl 7309
law 7449
subst 7448 3414 3161 7438 7450
spec 2768 1 2769
spec 6466 5 7452
subst 7446 7309 7417 7451 7453
= 7407 2753
refl 3818
law 7456
subst 7455 8 13 5847 7457
subst 7408 7444 7417 7454 7458
subst 7408 7417 3836 7443 7459
subst 7409 3414 111 7416 7460
subst 7408 112 17 6955 7461
mp 7405 7406 7462
intro 7463
mp 4120 866 7464
intro 7465
gen 7466
mp 115 866 7467
intro 7468
dne 7469
mp 3346 866 7470
intro 7471
gen 7472
mp 115 866 7473
intro 7474
dne 7475
intro 7476
intro 7477
gen 7478
gen 7479
gen 7480
mp 125 7404 7481
intro 7482
= 3636 1
spec 105 0 866
= 2592 1
subst 7486 5 1 866 3639
mp 7484 7485 7487
intro 7488
intro 7489
gen 7490
gen 7491
mp 110 7483 7492
intro 7493
= 6329 192
spec 99 51 866
= 1 6
subst 7497 192 218 6402 6643
subst 6390 218 192 7498 6386
mp 7495 7496 7499
intro 7500
gen 7501
mp 102 7494 7502
intro 7503
spec 94 1 866
mp 3 7505 4492
intro 7506
gen 7507
mp 97 7504 7508
intro 7509
= 973 1
spec 89 0 866
mp 7511 7512 6394
intro 7513
gen 7514
mp 92 7510 7515
intro 7516
* 1 0
= 7518 0
spec 84 0 866
mul0 1
law 7521
mp 7519 7520 7522
intro 7523
gen 7524
mp 87 7517 7525
intro 7526
* 596 5
= 7528 1
* 1 18
* 5 596
= 7531 1
+ 3722 64
+ 6932 6972
= 7534 1
+ 70 64
+ 147 6972
= 7537 3994
spec 66 1 866
spec 65 5 7539
refl 7536
law 7541
subst 7538 64 59 7540 7542
+ 1 6972
= 7534 7544
spec 65 17 7539
refl 7533
law 7547
subst 7545 3722 70 7546 7548
subst 7535 7536 77 7543 7549
* 5 112
+ 6932 59
= 7551 7552
spec 74 1 866
spec 73 17 7554
spec 7553 5 7555
subst 7532 7533 77 7550 7556
* 596 1
* 1 596
= 7558 7559
spec 66 18 866
spec 7560 1 7561
subst 7529 7530 77 7557 7562
gen 7563
gen 7564
gen 7565
mp 81 7527 7566
intro 7567
* 17 6666
* 17 192
+ 69 7570
= 7569 7571
imp 72 7572
all 7573
* 5 973
+ 59 1861
= 7575 7576
ind 72
* 17 3636
= 7579 1
= 69 1
+ 59 0
+ 69 0
= 7583 367
= 1 1865
refl 1861
law 7586
subst 7585 1861 0 1873 7587
refl 7582
law 7589
subst 7584 0 1861 7588 7590
= 1 7583
add0 59
law 7593
subst 7592 7582 59 7594 7590
subst 7581 7582 7576 7591 7595
= 7579 70
refl 7575
law 7598
subst 7597 973 1 6394 7599
subst 7580 59 7576 7596 7600
mp 7577 7578 7601
* 111 6680
= 7603 1
* 17 9
s 18
* 111 7606
= 7607 1
+ 68 17
* 111 18
+ 7610 111
= 7611 1
+ 71 17
+ 392 147
+ 7614 111
= 7615 1
+ 70 17
+ 69 7617
+ 147 111
+ 392 7619
= 7620 393
* 111 6
= 1 7622
mulS 17 1
law 7624
refl 7570
law 7626
subst 7623 7570 7617 7625 7627
refl 7618
law 7629
subst 7621 7617 7570 7628 7630
+ 7614 1
+ 392 3994
= 7632 7633
+ 4538 1
+ 459 8
= 7635 7636
all 7637
spec 23 69 866
spec 7638 70 7639
spec 7634 17 7640
subst 7616 7618 7571 7631 7641
= 7611 2810
refl 7609
law 7644
subst 7643 68 71 866 7645
subst 7612 7613 7571 7642 7646
mulS 17 8
law 7648
subst 7608 7609 7571 7647 7649
= 7603 275
addS 5 1
law 7652
refl 7569
law 7654
subst 7651 6666 9 7653 7655
subst 7604 7605 7571 7650 7656
intro 7657
gen 7658
mp 7574 7602 7659
gen 7660
gen 7661
mp 75 7568 7662
intro 7663
* 5 192
* 192 5
= 7665 7666
imp 65 7667
all 7668
= 7518 48
ind 65
= 1861 1
= 1 675
refl 48
law 7674
subst 7673 48 0 2596 7675
subst 7672 0 48 7676 7522
mp 7670 7671 7677
* 17 6
= 7679 1
+ 59 5
+ 69 17
= 7682 1
+ 64 5
* 6 17
= 1 7685
spec 62 1 866
spec 61 5 7687
refl 7666
law 7689
subst 7686 7666 7684 7688 7690
= 7682 42
refl 7681
law 7693
subst 7692 59 64 866 7694
subst 7683 7684 7666 7691 7695
mulS 5 1
law 7697
subst 7680 7681 7666 7696 7698
intro 7699
gen 7700
mp 7669 7678 7701
gen 7702
mp 67 7664 7703
intro 7704
* 6 192
+ 7665 192
= 7706 7707
imp 61 7708
all 7709
+ 7518 0
= 5495 7711
ind 61
= 5499 1
= 1 1862
add0 7518
law 7716
refl 7711
law 7718
subst 7715 7711 7518 7717 7719
= 1 1861
refl 7518
law 7722
subst 7721 7518 0 7522 7723
subst 1073 7518 7711 7720 7724
subst 7714 0 7711 7725 5503
mp 7712 7713 7726
* 167 6
= 7728 1
+ 4709 167
= 7730 1
+ 60 6
+ 69 5
+ 7733 167
= 7734 1
+ 60 5
s 7736
+ 7733 17
s 7738
= 7739 1
+ 7681 1
s 7741
+ 7682 5
s 7743
= 7744 1
+ 7681 192
+ 7682 6
= 7747 6668
= 1 7679
refl 7665
law 7750
subst 7749 7665 7681 7698 7751
refl 7746
law 7753
subst 7748 7681 7665 7752 7754
= 1 7747
addS 7681 1
law 7757
subst 7756 7746 7742 7758 7754
subst 7745 7746 7707 7755 7759
= 7739 192
+ 7733 1
+ 367 5
= 7762 7763
+ 4490 1
+ 393 5
= 7765 7766
all 7767
spec 29 59 866
spec 7768 1 7769
spec 7764 5 7770
refl 7737
law 7772
subst 7761 7736 7741 7771 7773
subst 7740 7742 7707 7760 7774
addS 60 5
law 7776
subst 7735 7737 7707 7775 7777
= 7730 6672
subst 7779 58 60 866 5634
subst 7731 7732 7707 7778 7780
mulS 6 1
law 7782
subst 7729 5632 7707 7781 7783
intro 7784
gen 7785
mp 7710 7727 7786
gen 7787
mp 63 7705 7788
intro 7789
* 51 192
= 7791 192
imp 56 7792
all 7793
* 51 0
= 7795 0
ind 56
mul0 51
law 7798
mp 7796 7797 7799
* 51 6
= 7801 1
+ 55 51
+ 6200 51
= 7804 1
+ 55 0
s 7806
+ 6200 0
s 7808
= 7809 1
s 55
s 6200
= 7812 192
refl 7811
law 7814
subst 7813 55 1 866 7815
= 7809 192
add0 55
law 7818
refl 7807
law 7820
subst 7817 7806 55 7819 7821
subst 7810 7811 192 7816 7822
addS 55 0
law 7824
subst 7805 7807 192 7823 7825
mulS 51 1
law 7827
subst 7802 7803 192 7826 7828
intro 7829
gen 7830
mp 7794 7800 7831
mp 57 7790 7832
intro 7833
= 4086 1
+ 7518 1
+ 1861 5
= 7837 1
= 7837 13
refl 7836
law 7840
subst 7839 7518 0 7522 7841
subst 7838 2 1 4492 7842
mulS 1 0
law 7844
subst 7835 7836 1 7843 7845
gen 7846
mp 54 7834 7847
intro 7848
* 0 192
= 7850 0
imp 49 7851
all 7852
* 0 0
= 7854 0
ind 49
mul0 0
law 7857
mp 7855 7856 7858
* 0 6
= 7860 1
+ 48 0
+ 675 0
= 7863 1
add0 48
law 7865
subst 7864 48 0 866 7866
mulS 0 1
law 7868
subst 7861 7862 0 7867 7869
intro 7870
gen 7871
mp 7853 7859 7872
mp 50 7849 7873
intro 7874
= 112 25
imp 7876 1901
= 127 8
imp 7878 1980
all 7879
spec 40 17 866
spec 7880 5 7881
spec 7877 1 7882
= 623 1
spec 14 5 6385
subst 7884 13 8 7885 866
subst 3525 42 8 7886 2813
mp 36 7883 7887
intro 7888
gen 7889
gen 7890
gen 7891
mp 47 7875 7892
intro 7893
+ 17 192
= 7895 6666
imp 7896 37
imp 38 7897
all 7898
= 3636 973
imp 7900 103
ind 38
subst 7486 973 1 6394 866
subst 475 3636 1 7903 3642
intro 7904
mp 7901 7902 7905
= 6745 9
inj 25 8
law 7908
+ 111 6
= 7910 1
subst 7911 6666 9 7653 866
= 1 7910
addS 17 1
law 7914
refl 7895
law 7916
subst 7913 7895 6745 7915 7917
subst 6748 7895 9 7912 7918
mp 7907 7909 7919
mp 36 866 7920
intro 7921
intro 7922
gen 7923
mp 7899 7906 7924
gen 7925
gen 7926
mp 41 7894 7927
intro 7928
+ 111 18
= 7930 1
+ 596 5
= 7932 1
+ 3253 1
+ 17 112
= 613 7935
spec 6872 17 6873
spec 7936 1 7937
= 7932 13
refl 19
law 7940
subst 7939 18 3253 3263 7941
subst 7933 7934 31 7938 7942
= 1 7932
+ 596 1
+ 111 25
= 7945 7946
spec 3838 5 3839
spec 7947 1 7948
subst 7944 19 20 7949 7941
subst 7931 19 31 7943 7950
gen 7951
gen 7952
gen 7953
mp 35 7929 7954
intro 7955
+ 17 13
+ 134 17
= 1 7958
spec 3838 1 3839
spec 6871 5 7960
refl 26
law 7962
subst 7959 26 7957 7961 7963
= 7930 112
refl 20
law 7966
subst 7965 8 13 5847 7967
subst 7931 7957 26 7964 7968
subst 7933 20 26 7969 7949
gen 7970
gen 7971
gen 7972
mp 30 7956 7973
intro 7974
+ 18 192
+ 17 6666
= 7976 7977
imp 21 7978
all 7979
+ 8 0
+ 5 973
= 7981 7982
ind 21
+ 18 0
= 7985 1
= 18 25
= 1 3636
refl 973
law 7989
subst 7988 973 1 6394 7990
subst 7987 1 973 7991 3644
add0 8
law 7993
subst 7986 8 7982 7992 7994
mp 7983 7984 7995
+ 596 6
= 7997 1
s 19
s 7932
= 8000 1
s 20
s 7930
= 8003 1
+ 17 9
+ 111 7606
= 8006 112
= 1 6680
subst 8008 6666 9 7653 6722
refl 8005
law 8010
subst 8007 9 6666 8009 8011
= 1 8006
addS 17 8
law 8014
subst 8013 8005 8002 8015 8011
subst 8004 8005 7977 8012 8016
= 8000 192
refl 7999
law 8019
subst 8018 19 20 866 8020
subst 8001 8002 7977 8017 8021
addS 18 1
law 8023
subst 7998 7999 7977 8022 8024
intro 8025
gen 8026
mp 7980 7996 8027
gen 8028
gen 8029
mp 24 7975 8030
intro 8031
+ 192 5
= 6666 8033
imp 14 8034
all 8035
= 973 2
ind 14
= 1 5882
refl 2
law 8040
subst 8039 2 1 4492 8041
subst 7484 1 2 8042 6394
mp 8037 8038 8043
= 7606 1
s 13
+ 6 17
= 1 8047
spec 11 1 866
spec 10 5 8049
refl 8033
law 8051
subst 8048 8033 8046 8050 8052
= 7606 192
refl 9
law 8055
subst 8054 8 13 866 8056
subst 8045 8046 8033 8053 8057
subst 6681 9 8033 8058 7653
intro 8059
gen 8060
mp 8036 8044 8061
gen 8062
mp 16 8032 8063
intro 8064
+ 6 192
s 6666
= 8066 8067
imp 10 8068
all 8069
+ 192 0
= 8071 6391
ind 10
+ 6 0
= 8074 1
subst 6621 1 973 7991 6643
add0 192
law 8077
subst 8075 192 6391 8076 8078
mp 8072 8073 8079
+ 167 6
= 8081 1
s 7
s 6682
= 8084 1
s 9
s 7606
= 8087 192
refl 8086
law 8089
subst 8088 9 6666 8009 8090
= 8084 192
refl 8083
law 8093
subst 8092 7 9 866 8094
subst 8085 8086 8067 8091 8095
addS 6 1
law 8097
subst 8082 8083 8067 8096 8098
intro 8099
gen 8100
mp 8070 8080 8101
gen 8102
mp 12 8065 8103
intro 8104
+ 0 192
= 8106 192
imp 3 8107
all 8108
= 1868 0
ind 3
mp 8110 8111 1870
+ 0 6
= 8113 1
s 2
s 5882
= 8116 192
refl 8115
law 8118
subst 8117 2 1 866 8119
addS 0 1
law 8121
subst 8114 8115 192 8120 8122
intro 8123
gen 8124
mp 8109 8112 8125
mp 4 8105 8126"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (((Nat.succ 0) = (n0 + n0)) → False)) → False) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, ((Nat.succ 0) = (n0 + n0))) → False) :=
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
