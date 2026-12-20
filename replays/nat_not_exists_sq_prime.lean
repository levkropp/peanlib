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
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n7
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
s 2
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 31
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 30 13
imp 102 9
all 103
imp 104 9
imp 101 105
all 106
+ 48 1
* 5 108
s 109
+ 110 3
= 111 54
imp 112 9
all 113
imp 114 9
+ 59 109
= 38 116
imp 117 9
all 118
imp 119 9
imp 120 9
imp 115 121
imp 122 9
imp 47 123
imp 28 124
all 125
all 126
imp 127 90
imp 128 9
imp 129 9
imp 22 130
imp 131 9
imp 132 9
all 133
imp 134 9
imp 135 9
all 136
imp 137 9
= 24 5
imp 139 9
all 140
imp 141 9
imp 138 142
all 143
v n6
* 5 145
s 146
+ 147 3
= 148 54
imp 149 9
all 150
imp 151 9
+ 59 146
= 38 153
imp 154 9
all 155
imp 156 9
imp 157 9
imp 152 158
imp 159 9
imp 47 160
imp 28 161
all 162
all 163
imp 164 90
imp 165 9
imp 166 9
imp 22 167
imp 168 9
imp 169 9
all 170
imp 171 9
imp 172 9
all 173
imp 174 9
= 3 13
imp 175 176
all 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 144 182
imp 107 183
all 184
all 185"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
* 17 17
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
* 5 5
+ 233 1
= 234 112
imp 235 89
all 236
imp 237 89
s 112
+ 239 1
* 6 6
= 240 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 238 246
imp 247 89
imp 248 108
imp 232 249
all 250
all 251
all 252
* 168 168
= 240 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 232 259
imp 260 89
imp 248 104
imp 261 262
all 263
all 264
all 265
s 233
+ 267 1
= 268 241
imp 269 89
all 270
imp 271 89
all 272
= 234 233
imp 274 89
all 275
imp 276 89
imp 272 89
imp 277 278
imp 279 89
all 280
= 234 227
imp 282 89
all 283
imp 284 89
s 227
+ 286 1
= 287 241
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
= 1 5
imp 294 295
all 296
all 297
= 233 17
imp 248 295
imp 299 300
all 301
all 302
all 303
= 287 5
imp 305 89
all 306
imp 307 89
+ 17 51
* 309 309
= 7 310
imp 311 89
all 312
imp 313 89
* 1 1
= 315 5
imp 316 89
all 317
imp 318 89
imp 319 89
imp 314 320
imp 308 321
all 322
all 323
+ 51 1
= 325 6
imp 326 89
all 327
imp 328 89
all 329
= 325 17
imp 331 89
all 332
imp 333 89
= 325 5
imp 335 89
all 336
imp 337 89
= 325 69
imp 339 89
all 340
imp 341 89
imp 338 342
imp 334 343
all 344
all 345
* 112 1
= 347 17
imp 348 89
all 349
imp 350 89
= 347 69
imp 352 89
all 353
imp 354 89
imp 351 355
all 356
all 357
all 358
imp 173 108
all 360
all 361
= 25 69
imp 363 89
all 364
imp 365 89
imp 338 366
all 367
all 368
= 8 112
imp 370 89
all 371
imp 372 89
= 59 17
imp 374 89
all 375
imp 376 89
imp 373 377
imp 338 378
all 379
imp 121 89
imp 380 381
imp 382 89
imp 383 89
imp 338 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
= 7 239
imp 392 89
all 393
imp 394 89
* 239 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 404 89
all 405
imp 406 89
all 407
all 408
* 168 112
s 410
= 7 411
imp 412 89
all 413
imp 414 89
* 411 1
+ 416 5
= 417 127
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
* 1 411
+ 425 5
= 127 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 415 431
imp 432 89
imp 424 433
all 434
all 435
all 436
all 437
imp 433 89
all 439
imp 440 89
all 441
all 442
all 443
imp 338 197
all 445
* 5 233
s 447
= 58 448
imp 449 89
all 450
imp 451 89
imp 338 452
all 453
* 112 17
* 455 59
* 148 70
= 456 457
all 458
all 459
all 460
all 461
= 325 127
imp 463 89
all 464
imp 465 89
= 8 127
imp 467 89
all 468
imp 469 89
v n5
= 59 471
imp 472 89
all 473
imp 474 89
imp 470 475
imp 338 476
all 477
= 25 112
imp 479 89
all 480
imp 481 89
* 168 471
s 483
* 484 5
* 239 471
s 486
* 487 1
s 488
= 485 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 219 496
imp 482 497
imp 478 498
imp 466 499
all 500
all 501
all 502
all 503
s 70
* 5 505
+ 506 1
* 17 507
s 508
s 69
* 510 505
= 509 511
all 512
all 513
all 514
= 59 112
imp 516 89
all 517
imp 518 89
imp 204 519
imp 338 520
all 521
= 7 112
imp 523 89
all 524
imp 525 89
* 6 127
s 527
* 528 1
* 239 127
s 530
* 531 17
s 532
= 529 533
imp 534 89
all 535
imp 536 89
imp 526 537
all 538
imp 539 89
all 540
imp 541 89
imp 522 542
imp 334 543
all 544
all 545
s 396
+ 455 5
* 547 548
+ 17 549
* 1 548
+ 551 17
* 552 239
+ 553 5
= 550 554
all 555
all 556
all 557
all 558
= 169 531
imp 560 89
all 561
imp 562 89
* 1 531
+ 564 17
= 471 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
* 531 1
= 573 5
imp 574 89
all 575
imp 576 89
+ 471 5
= 578 565
imp 579 89
all 580
imp 581 89
imp 582 89
imp 563 583
imp 584 89
imp 577 585
imp 572 586
all 587
all 588
all 589
all 590
all 591
= 325 112
imp 593 89
all 594
imp 595 89
= 59 127
imp 597 89
all 598
imp 599 89
imp 373 600
imp 338 601
all 602
= 5 565
imp 604 89
all 605
imp 606 89
imp 607 89
imp 563 608
imp 609 89
= 169 471
imp 611 89
all 612
imp 613 89
v n6
* 168 615
s 616
= 7 617
imp 618 89
all 619
imp 620 89
v n7
* 1 617
+ 623 5
= 622 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 621 629
imp 630 89
= 112 624
imp 632 89
all 633
imp 634 89
imp 635 89
imp 621 636
imp 637 89
imp 631 638
imp 614 639
all 640
all 641
imp 642 89
imp 610 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 373 648
imp 603 649
imp 596 650
all 651
all 652
all 653
all 654
imp 433 470
all 656
all 657
all 658
all 659
s 127
+ 661 1
s 471
= 662 663
imp 664 89
all 665
imp 666 89
* 661 5
+ 668 112
= 669 471
* 661 1
+ 671 17
= 672 471
imp 673 204
imp 670 674
imp 667 675
all 676
all 677
all 678
all 679
all 680
all 681
= 169 239
imp 683 89
all 684
imp 685 89
+ 396 17
= 687 127
imp 688 89
all 689
imp 690 89
imp 691 89
imp 686 692
imp 693 89
= 397 127
imp 695 89
all 696
imp 697 89
imp 698 89
imp 395 699
imp 700 89
imp 701 104
imp 694 702
all 703
all 704
all 705
all 706
imp 433 424
all 708
all 709
all 710
all 711
= 7 531
imp 713 89
all 714
imp 715 89
+ 564 5
= 471 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 716 722
imp 723 89
imp 724 104
imp 572 725
all 726
all 727
all 728
all 729
all 730
= 128 5
imp 732 89
all 733
imp 734 89
* 168 127
s 736
= 7 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 5
= 112 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
imp 631 750
imp 614 751
all 752
all 753
imp 754 89
all 755
imp 756 89
imp 735 757
imp 380 758
imp 338 759
all 760
all 761
all 762
all 763
s 668
= 240 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 112
= 17 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
= 169 615
imp 779 89
all 780
imp 781 89
* 168 622
s 783
= 7 784
imp 785 89
all 786
imp 787 89
v n8
* 1 784
+ 790 5
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 788 796
imp 797 89
imp 798 433
imp 782 799
all 800
all 801
imp 802 89
imp 778 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
all 811
all 812
all 813
all 814
* 168 789
s 816
= 7 817
imp 818 89
all 819
imp 820 89
v n9
* 1 817
+ 823 5
= 822 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 821 829
imp 830 89
imp 831 631
imp 614 832
all 833
all 834
= 169 112
imp 836 89
all 837
imp 838 89
= 471 743
imp 840 89
all 841
imp 842 89
imp 843 89
imp 741 844
imp 845 89
imp 846 631
imp 839 847
imp 835 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
s 51
+ 857 1
* 51 5
s 859
= 858 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 51
= 17 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
* 5 622
s 874
+ 875 1
s 168
* 877 112
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 127 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 433 892
imp 782 893
all 894
all 895
imp 778 89
imp 896 897
imp 898 89
imp 899 89
imp 873 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
s 615
= 169 909
imp 910 89
all 911
imp 912 89
imp 913 893
all 914
all 915
* 112 471
s 917
+ 918 1
s 661
* 920 5
s 921
= 919 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 917
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 916 936
imp 937 89
imp 938 89
imp 873 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 908 947
all 948
all 949
all 950
= 169 0
imp 952 89
all 953
imp 954 89
* 5 471
s 956
+ 957 1
= 958 879
imp 959 89
all 960
imp 961 89
+ 884 956
= 127 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 433 970
imp 955 971
all 972
all 973
imp 873 89
imp 974 975
imp 976 89
imp 977 89
imp 873 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
all 986
= 169 51
imp 988 89
all 989
imp 990 89
imp 991 971
all 992
all 993
* 857 5
s 995
= 240 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 994 1010
imp 1011 89
imp 1012 89
imp 873 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
all 1021
= 169 857
imp 1023 89
all 1024
imp 1025 89
imp 1026 971
all 1027
all 1028
* 112 112
s 1030
+ 1031 1
s 857
* 1033 5
s 1034
= 1032 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 1030
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
imp 1048 89
imp 1029 1049
imp 1050 89
imp 1051 89
imp 873 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
all 1060
= 1032 5
imp 1062 89
all 1063
imp 1064 89
+ 112 51
* 1066 1066
= 7 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 320
imp 1065 1072
hyp
spec 323 5 1074
spec 1073 1 1075
* 5 615
s 1077
+ 1078 1
= 1079 879
imp 1080 89
all 1081
imp 1082 89
+ 884 1077
= 127 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 433 1091
imp 1026 1092
all 1093
all 1094
* 127 127
s 1096
+ 1097 1
= 1098 1035
imp 1099 89
all 1100
imp 1101 89
+ 1040 1096
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1102 1108
imp 1109 89
imp 1110 89
imp 1095 1111
imp 1112 89
imp 1113 89
imp 873 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1026 893
all 1123
all 1124
= 240 1035
imp 1126 89
all 1127
imp 1128 89
+ 1040 112
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
imp 1137 89
imp 1125 1138
imp 1139 89
imp 1140 89
imp 873 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 219
spec 1150 233 1074
spec 1060 5 1074
mp 1122 1151 1152
mp 308 1076 1153
+ 615 51
* 5 1155
s 1156
+ 1157 1
= 1158 879
imp 1159 89
all 1160
imp 1161 89
+ 884 1156
= 127 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 433 1170
imp 1026 1171
all 1172
all 1173
+ 127 51
* 1175 1175
s 1176
+ 1177 1
= 1178 1035
imp 1179 89
all 1180
imp 1181 89
+ 1040 1176
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 1190 89
imp 1174 1191
imp 1192 89
imp 1193 89
imp 873 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
+ 622 51
* 5 1203
s 1204
+ 1205 1
= 1206 879
imp 1207 89
all 1208
imp 1209 89
+ 884 1204
= 127 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
imp 433 1218
imp 1026 1219
all 1220
all 1221
imp 1222 1138
imp 1223 89
imp 1224 89
imp 873 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 186
+ 5 51
* 1235 1235
spec 1234 1236 1074
spec 1060 1235 1074
mp 1202 1237 1238
mp 314 1154 1239
imp 1095 1138
imp 1241 89
imp 1242 89
imp 873 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
= 1 17
imp 1251 1252
all 1253
imp 1254 89
all 1255
= 315 17
imp 1257 89
all 1258
imp 1259 89
spec 1258 1 1074
spec 1253 315 1074
spec 1060 1 1074
mp 1060 1262 1263
mp 316 1261 1264
intro 1265
mp 1260 1074 1266
intro 1267
gen 1268
mp 1256 1074 1269
intro 1270
dne 1271
mp 319 1240 1272
intro 1273
intro 1274
intro 1275
gen 1276
gen 1277
intro 1278
imp 991 1092
all 1280
all 1281
imp 1282 1010
imp 1283 89
imp 1284 89
imp 873 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
* 112 127
s 1294
+ 1295 1
= 1296 1035
imp 1297 89
all 1298
imp 1299 89
+ 1040 1294
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 89
imp 1095 1309
imp 1310 89
imp 1311 89
imp 873 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1293 1320
spec 950 1 1074
spec 949 51 1322
spec 1321 1 1323
spec 1021 1 1074
mp 1021 1324 1325
gen 1326
mp 1061 1279 1327
intro 1328
spec 56 1 1074
imp 955 1092
all 1331
all 1332
= 240 860
imp 1334 89
all 1335
imp 1336 89
+ 865 112
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 873 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
= 1296 996
imp 1358 89
all 1359
imp 1360 89
+ 1001 1294
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
imp 1369 89
imp 1282 1370
imp 1371 89
imp 1372 89
imp 873 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1357 1381
spec 949 0 1322
spec 1382 51 1383
spec 986 1 1074
mp 986 1384 1385
subst 1293 55 1 1330 1386
gen 1387
mp 1022 1329 1388
intro 1389
= 51 866
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 864 1395
imp 1396 89
= 51 426
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 415 1402
imp 1403 89
* 5 127
s 1405
+ 1406 1
= 1407 879
imp 1408 89
all 1409
imp 1410 89
+ 884 1405
= 51 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1404 1419
imp 955 1420
all 1421
all 1422
imp 1397 89
imp 1423 1424
imp 1425 89
imp 1426 89
imp 1397 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
spec 984 51 1074
* 51 51
s 1434
= 858 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 51
= 51 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
* 168 51
s 1449
= 7 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 5
= 51 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
* 5 112
s 1464
+ 1465 1
* 877 51
s 1467
= 1466 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 1464
= 51 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1463 1481
imp 955 1482
all 1483
all 1484
imp 1448 89
imp 1485 1486
imp 1487 89
imp 1488 89
imp 1448 1489
imp 1490 89
spec 1430 51 1074
+ 857 0
= 1493 1435
spec 1437 0 1074
= 1493 1
+ 51 51
= 1 1435
= 1435 1
= 1 1497
= 1497 1
+ 51 0
s 1502
= 1503 193
add0 51
law 1505
refl 1503
law 1507
subst 1504 1502 51 1506 1508
addS 51 0
law 1510
subst 1501 1503 857 1509 1511
refl 1497
law 1513
subst 1500 1497 857 1512 1514
= 1435 193
spec 56 51 1074
refl 1435
law 1518
subst 1516 1434 51 1517 1519
subst 1499 857 1497 1515 1520
subst 1498 1435 1497 1521 1519
+ 1497 0
add0 1497
law 1524
+ 1 0
= 1493 1526
refl 1493
law 1528
subst 1527 857 1497 1515 1529
subst 1496 1523 1497 1525 1530
subst 1496 1497 1435 1522 1531
mp 1494 1495 1532
intro 1533
mp 1439 1074 1534
* 0 1435
+ 1536 51
= 51 1537
spec 1443 0 1074
= 1 1537
= 1537 1
+ 0 51
spec 3 51 1074
+ 1 51
= 1537 1544
= 1536 1
* 0 1497
spec 49 1497 1074
= 1536 48
refl 1536
law 1550
subst 1549 1435 1497 1521 1551
subst 1546 1547 0 1548 1552
refl 1537
law 1554
subst 1545 1536 0 1553 1555
subst 1541 1542 51 1543 1556
subst 1540 1537 51 1557 1555
mp 1538 1539 1558
intro 1559
mp 1445 1535 1560
intro 1561
mp 1448 1074 1562
= 169 17
imp 1564 89
all 1565
imp 1566 89
spec 181 5 1074
= 2 17
imp 1569 89
all 1570
imp 1571 89
= 240 0
imp 1573 89
all 1574
imp 1575 89
= 240 5
imp 1577 89
all 1578
imp 1579 89
imp 97 1580
imp 1576 1581
= 662 17
imp 1583 89
all 1584
imp 1585 89
= 662 5
imp 1587 89
all 1588
imp 1589 89
imp 108 1590
imp 1586 1591
all 1592
spec 125 6 1074
spec 1593 0 1594
spec 1582 5 1595
mp 955 1596 1074
spec 97 5 1074
mp 1572 1597 1598
mp 1567 1568 1599
intro 1600
dne 1601
intro 1602
intro 1603
gen 1604
gen 1605
mp 1485 1074 1606
mp 1448 1607 1562
intro 1608
mp 1488 1563 1609
intro 1610
mp 1491 1492 1611
intro 1612
mp 1432 1433 1613
intro 1614
gen 1615
mp 987 1390 1616
intro 1617
s 622
= 169 1619
imp 1620 89
all 1621
imp 1622 89
* 5 789
s 1624
+ 1625 1
= 1626 879
imp 1627 89
all 1628
imp 1629 89
+ 884 1624
= 127 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 433 1638
imp 1623 1639
all 1640
all 1641
* 127 615
s 1643
+ 1644 1
s 663
* 1646 5
s 1647
= 1645 1648
imp 1649 89
all 1650
imp 1651 89
* 1 1648
+ 1653 1643
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1661 89
imp 1642 1662
imp 1663 89
imp 1664 89
imp 873 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
s 789
= 169 1674
imp 1675 89
all 1676
imp 1677 89
* 5 822
s 1679
+ 1680 1
= 1681 879
imp 1682 89
all 1683
imp 1684 89
+ 884 1679
= 127 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
imp 433 1693
imp 1678 1694
all 1695
all 1696
* 471 622
s 1698
+ 1699 1
s 909
* 1701 5
s 1702
= 1700 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 1698
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
imp 1716 89
imp 1697 1717
imp 1718 89
imp 1719 89
imp 873 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 7 484
imp 1729 89
all 1730
imp 1731 89
* 1 484
+ 1733 5
= 615 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 433
imp 1678 1742
all 1743
all 1744
imp 1745 89
imp 1716 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
s 1619
* 1754 5
s 1755
= 240 1756
imp 1757 89
all 1758
imp 1759 89
* 1 1756
+ 1761 112
= 17 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1760 1767
imp 1768 89
s 822
= 169 1770
imp 1771 89
all 1772
imp 1773 89
imp 631 433
imp 1774 1775
all 1776
all 1777
imp 1778 89
imp 1769 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
* 17 127
= 822 791
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 788 1793
imp 1794 89
imp 1795 433
imp 782 1796
all 1797
all 1798
imp 1799 89
imp 778 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
all 1808
all 1809
spec 814 5 1074
spec 1810 1 1811
spec 812 239 1812
spec 1787 1788 1813
v n10
* 5 1815
s 1816
+ 1817 1
= 1818 879
imp 1819 89
all 1820
imp 1821 89
+ 884 1816
= 127 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1822 1828
imp 1829 89
imp 433 1830
imp 1774 1831
all 1832
all 1833
* 615 789
s 1835
+ 1836 1
= 1837 1756
imp 1838 89
all 1839
imp 1840 89
+ 1761 1835
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1834 1850
imp 1851 89
imp 1852 89
imp 873 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
s 1815
= 169 1862
imp 1863 89
all 1864
imp 1865 89
v n11
* 5 1867
s 1868
+ 1869 1
= 1870 879
imp 1871 89
all 1872
imp 1873 89
+ 884 1868
= 127 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 433 1882
imp 1866 1883
all 1884
all 1885
* 622 822
s 1887
+ 1888 1
s 1674
* 1890 5
s 1891
= 1889 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 1887
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
imp 1905 89
imp 1886 1906
imp 1907 89
imp 1908 89
imp 873 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 112 866
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 864 1922
imp 1923 89
= 471 426
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 415 1929
imp 1930 89
= 471 1823
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1822 1936
imp 1937 89
imp 1931 1938
imp 1774 1939
all 1940
all 1941
= 112 1842
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1841 1947
imp 1948 89
imp 1949 89
imp 1942 1950
imp 1951 89
imp 1952 89
imp 1924 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
spec 1915 5 1074
spec 1956 1 1074
* 51 112
s 1961
= 858 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 51
= 127 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
= 325 909
imp 1976 89
all 1977
imp 1978 89
= 325 1619
imp 1980 89
all 1981
imp 1982 89
* 51 127
s 1984
= 7 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 5
= 471 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 51 17
s 1999
= 7 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 5
= 112 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 1998 2013
imp 1983 2014
spec 1744 0 1074
spec 2015 51 2016
spec 329 471 1074
mp 1979 2017 2018
mp 1975 2019 1074
mp 873 1074 2020
= 5 622
imp 2022 89
= 169 789
imp 2024 89
all 2025
imp 2026 89
* 877 471
s 2028
= 1681 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 1679
= 615 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
+ 877 1
= 2043 1674
imp 2044 89
all 2045
imp 2046 89
s 239
+ 2048 1
= 2049 1770
imp 2050 89
all 2051
imp 2052 89
* 2048 615
s 2054
= 7 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 5
= 622 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
* 2048 127
s 2069
= 7 2070
imp 2071 89
all 2072
imp 2073 89
* 1 2070
+ 2075 5
= 471 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
imp 2068 2083
imp 2053 2084
* 1 789
imp 798 1741
imp 1866 2087
all 2088
spec 2089 6 1074
spec 2085 2086 2090
= 2049 6
imp 2092 89
all 2093
imp 2094 89
imp 1580 2095
spec 175 6 1074
spec 2096 622 2097
mp 2027 2098 1074
mp 2047 2091 2099
= 240 822
imp 2101 89
all 2102
imp 2103 89
* 239 615
s 2105
= 7 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 5
= 622 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
= 1818 2055
imp 2120 89
all 2121
imp 2122 89
+ 2060 1816
= 622 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2119 2131
imp 2104 2132
= 169 1815
imp 2134 89
all 2135
imp 2136 89
* 877 622
s 2138
= 1870 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 1868
= 789 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 798 2152
imp 2137 2153
all 2154
spec 2155 5 1074
spec 2133 1 2156
mp 2027 2157 1074
all 2089
s 1867
= 169 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 832
all 2165
all 2166
= 240 1770
imp 2168 89
all 2169
imp 2170 89
imp 724 2119
imp 2171 2172
imp 2167 2173
v n12
s 2175
= 169 2176
imp 2177 89
all 2178
imp 2179 89
* 168 822
s 2181
= 7 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 5
= 1815 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 798
imp 2180 2196
all 2197
all 2198
imp 1741 798
imp 1866 2200
imp 2199 2201
all 2202
* 168 1815
s 2204
= 7 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 5
= 1867 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2218 831
imp 614 2219
all 2220
all 2221
imp 631 831
imp 839 2223
imp 2222 2224
all 2225
all 2226
* 168 1867
s 2228
= 7 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 5
= 2175 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 1815 624
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 621 2247
imp 2248 89
imp 2242 2249
imp 614 2250
all 2251
all 2252
= 789 743
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 741 2258
imp 2259 89
imp 2260 2195
imp 839 2261
imp 2253 2262
all 2263
all 2264
all 2265
* 168 2175
s 2267
= 7 2268
imp 2269 89
all 2270
imp 2271 89
v n13
* 1 2268
+ 2274 5
= 2273 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2272 2280
imp 2281 89
imp 2282 631
imp 614 2283
all 2284
all 2285
imp 846 2218
imp 839 2287
imp 2286 2288
all 2289
all 2290
all 2291
all 2292
v n14
= 2294 824
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 821 2299
imp 2300 89
imp 2301 631
imp 614 2302
all 2303
all 2304
= 2175 624
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 621 2310
imp 2311 89
imp 846 2312
imp 839 2313
imp 2305 2314
all 2315
all 2316
all 2317
all 2318
all 2319
spec 855 471 1074
spec 2320 127 2321
spec 2293 112 2322
spec 2266 17 2323
spec 2227 1619 2324
spec 2203 5 2325
spec 2174 1 2326
mp 2159 2327 1074
mp 1678 2328 1074
mp 433 2329 1074
mp 1741 2158 2330
mp 2042 2100 2331
intro 2332
= 25 789
imp 2334 89
all 2335
imp 2336 89
= 17 1
imp 2338 89
imp 2339 1580
imp 121 2340
spec 210 5 1074
spec 2341 622 2342
= 240 6
imp 2344 89
all 2345
imp 2346 89
imp 2347 121
spec 361 5 1074
spec 2348 622 2349
mp 1678 2350 1074
mp 2337 2343 2351
mp 2023 2352 1074
mp 2027 2333 2353
mp 1693 1074 2354
intro 2355
* 17 1815
s 2357
+ 2358 1
s 6
* 2360 127
s 2361
= 2359 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 2357
= 471 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
refl 5
law 2376
subst 1252 5 622 1074 2377
s 1770
* 2379 127
s 2380
= 1818 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 1816
= 471 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
* 1674 112
s 2395
= 7 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 5
= 127 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
+ 1619 1
= 2410 2396
imp 2411 89
all 2412
imp 2413 89
+ 2401 622
= 127 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
+ 1674 1
* 1770 127
s 2424
= 2423 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 789
= 471 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
= 7 2425
imp 2439 89
all 2440
imp 2441 89
+ 2430 5
= 471 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2442 2448
imp 2449 89
= 622 1
imp 2450 2451
imp 2438 2452
* 1862 471
s 2454
= 169 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 17
= 615 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
= 7 2455
imp 2469 89
all 2470
imp 2471 89
+ 2460 5
= 615 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
imp 2480 104
imp 2468 2481
all 2482
= 169 2106
imp 2484 89
all 2485
imp 2486 89
+ 2111 17
= 622 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 2119 104
imp 2495 2496
all 2497
all 2498
= 789 565
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 563 2504
imp 2505 89
= 789 717
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 716 2511
imp 2512 89
imp 2513 104
imp 2506 2514
all 2515
all 2516
all 2517
spec 730 112 1074
spec 2518 17 2519
spec 2499 622 2520
spec 2483 615 2521
spec 2453 1 2522
* 1674 471
s 2524
= 2410 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 622
= 615 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
= 2423 1674
imp 2539 89
all 2540
imp 2541 89
+ 1770 1
= 2543 1770
imp 2544 89
all 2545
imp 2546 89
* 1770 615
s 2548
= 7 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 5
= 622 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 2450
imp 2547 2563
spec 2089 622 1074
spec 2564 615 2565
spec 92 1619 1074
mp 2542 2566 2567
mp 2538 2568 1074
mp 2422 2523 2569
= 169 528
imp 2571 89
all 2572
imp 2573 89
* 1 528
+ 2575 17
= 471 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
subst 2583 5 622 1074 1074
mp 2409 2570 2584
subst 2394 615 1 2585 1074
subst 2375 622 5 2378 2586
mp 1693 1074 2587
intro 2588
mp 2023 2356 2589
intro 2590
dne 2591
intro 2592
intro 2593
gen 2594
gen 2595
mp 1697 1074 2596
mp 1716 2597 1074
intro 2598
mp 1719 2021 2599
intro 2600
mp 1722 1960 2601
intro 2602
mp 1958 1959 2603
intro 2604
intro 2605
mp 1745 1074 1074
intro 2607
intro 2608
mp 1747 1074 2609
intro 2610
dne 2611
mp 1745 2606 2612
intro 2613
mp 1716 1074 1074
intro 2615
intro 2616
mp 1747 1074 2617
intro 2618
dne 2619
mp 1716 2614 2620
intro 2621
mp 1748 2622 1074
mp 1917 1074 2623
intro 2624
gen 2625
mp 1750 1074 2626
intro 2627
dne 2628
mp 1861 1074 2629
intro 2630
gen 2631
mp 1753 1814 2632
intro 2633
dne 2634
intro 2635
mp 778 1074 1074
intro 2637
intro 2638
mp 898 1074 2639
intro 2640
dne 2641
mp 778 2636 2642
intro 2643
mp 896 1074 1074
intro 2645
intro 2646
mp 898 1074 2647
intro 2648
dne 2649
mp 896 2644 2650
intro 2651
mp 899 1074 1074
intro 2653
intro 2654
mp 901 1074 2655
intro 2656
dne 2657
mp 899 2652 2658
intro 2659
mp 873 1074 1074
intro 2661
intro 2662
mp 901 1074 2663
intro 2664
dne 2665
mp 873 2660 2666
intro 2667
mp 902 2668 1074
mp 1728 1074 2669
intro 2670
gen 2671
mp 904 1074 2672
intro 2673
dne 2674
mp 1673 1074 2675
intro 2676
gen 2677
mp 907 1074 2678
intro 2679
dne 2680
intro 2681
gen 2682
gen 2683
gen 2684
mp 951 1618 2685
intro 2686
* 239 622
s 2688
= 7 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 5
= 789 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
imp 2702 89
all 2703
imp 831 89
all 2705
imp 2706 89
= 1815 426
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 415 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
all 2717
spec 443 615 1074
spec 2718 471 2719
spec 2707 5 2720
= 169 2689
imp 2722 89
all 2723
imp 2724 89
+ 2694 17
= 789 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
* 661 789
s 2734
= 7 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 5
= 822 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
= 169 487
imp 2749 89
all 2750
imp 2751 89
* 1 487
+ 2753 17
= 615 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 7 487
imp 2762 89
all 2763
imp 2764 89
+ 2753 5
= 615 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
* 661 615
s 2774
= 169 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 17
= 622 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
= 7 2775
imp 2789 89
all 2790
imp 2791 89
+ 2780 5
= 622 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 104
imp 2788 2801
* 663 622
s 2803
= 169 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 789 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
= 7 2804
imp 2818 89
all 2819
imp 2820 89
+ 2809 5
= 789 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2829 104
imp 2817 2830
all 2831
* 239 789
s 2833
= 169 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 17
= 822 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
= 7 2834
imp 2848 89
all 2849
imp 2850 89
+ 2839 5
= 822 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 104
imp 2847 2860
all 2861
all 2862
= 1815 565
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 563 2868
imp 2869 89
= 1815 717
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 716 2875
imp 2876 89
imp 2877 104
imp 2870 2878
all 2879
all 2880
all 2881
spec 730 471 1074
spec 2882 127 2883
spec 2863 17 2884
spec 2832 1 2885
spec 2802 5 2886
= 240 127
imp 2888 89
all 2889
imp 2890 89
= 662 471
imp 2892 89
all 2893
imp 2894 89
imp 2748 2800
imp 2895 2896
imp 782 2196
all 2898
spec 2899 17 1074
spec 2897 1 2900
mp 2891 2901 1074
mp 2702 2902 1074
mp 2773 2887 2903
mp 2761 2904 1074
subst 2748 1 5 2905 1074
mp 2733 1074 2906
intro 2907
gen 2908
mp 2704 2721 2909
intro 2910
dne 2911
intro 2912
intro 2913
intro 2914
gen 2915
gen 2916
gen 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 856 2687 2922
intro 2923
imp 470 377
imp 338 2925
all 2926
+ 471 17
+ 2928 1
= 2929 5
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 338 2937
imp 2938 89
imp 2939 89
all 2940
+ 615 112
+ 2942 1
= 2943 5
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 380 2948
imp 2949 89
imp 2950 89
imp 338 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
spec 390 113 1074
spec 2956 5 2957
* 663 5
s 2959
= 662 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 127
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
= 169 622
imp 2974 89
all 2975
imp 2976 89
imp 831 433
imp 2977 2978
all 2979
all 2980
imp 2981 89
imp 2973 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 798 750
imp 782 2991
all 2992
all 2993
imp 2994 89
all 2995
+ 471 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
= 8 471
imp 3002 89
all 3003
imp 3004 89
imp 3005 377
imp 338 3006
all 3007
+ 615 1
= 3009 5
imp 3010 89
all 3011
imp 3012 89
imp 831 750
imp 2977 3014
all 3015
all 3016
imp 3017 89
all 3018
imp 3019 89
imp 3013 3020
imp 3008 3021
imp 338 3022
+ 622 1
= 3024 5
imp 3025 89
all 3026
imp 3027 89
imp 2195 750
imp 614 3029
all 3030
all 3031
imp 3032 89
all 3033
imp 3034 89
imp 3028 3035
imp 380 3036
imp 338 3037
all 3038
+ 789 1
= 3040 5
imp 3041 89
all 3042
imp 3043 89
= 1867 624
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 621 3049
imp 3050 89
imp 3051 750
imp 614 3052
all 3053
all 3054
imp 3055 89
all 3056
imp 3057 89
imp 3044 3058
imp 380 3059
imp 338 3060
all 3061
all 3062
spec 763 127 1074
spec 3063 112 3064
spec 3039 17 3065
spec 3023 1 3066
mp 338 3067 1074
mp 2927 3068 1074
= 2997 2928
imp 3070 89
all 3071
imp 3072 89
= 3009 2942
imp 3074 89
all 3075
imp 3076 89
imp 2947 3013
imp 3077 3078
= 3024 17
imp 3080 89
all 3081
imp 3082 89
imp 108 3028
imp 3083 3084
all 3085
+ 127 5
spec 125 127 1074
spec 3086 3087 3088
spec 3079 1 3089
= 3087 3087
spec 3071 5 1074
refl 3087
law 3093
mp 3091 3092 3094
intro 3095
mp 3073 3090 3096
mp 2933 3097 1074
mp 3001 3069 3098
+ 663 1
* 909 5
s 3101
= 3100 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 471
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 2195 433
imp 2027 3116
all 3117
all 3118
imp 3119 89
imp 3115 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
* 663 112
s 3129
= 662 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 127
= 5 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 127 1734
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 1732 3148
imp 3149 89
= 112 1734
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 1732 3155
imp 3156 89
imp 3150 3157
imp 2977 3158
all 3159
all 3160
imp 3161 89
imp 3143 3162
imp 3163 89
imp 3164 89
all 3165
imp 3005 519
imp 338 3167
all 3168
= 8 615
imp 3170 89
all 3171
imp 3172 89
imp 3173 600
imp 338 3174
all 3175
* 909 127
s 3177
= 169 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 17
= 5 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
= 471 624
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 621 3196
imp 3197 89
imp 3198 638
imp 2027 3199
all 3200
all 3201
imp 3202 89
imp 3191 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 373 3208
imp 3176 3209
imp 596 3210
imp 373 475
imp 338 3212
all 3213
= 5 2754
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 2752 3219
imp 3220 89
= 615 791
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 788 3226
imp 3227 89
= 112 791
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 788 3233
imp 3234 89
imp 3228 3235
imp 614 3236
all 3237
all 3238
imp 3239 89
imp 3221 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 470 3245
imp 3214 3246
imp 466 3247
all 3248
spec 654 1 1074
spec 653 5 3250
spec 3249 112 3251
spec 3211 17 3252
mp 334 3253 1074
mp 3169 3254 1074
= 2943 17
imp 3256 89
all 3257
imp 3258 89
= 113 2942
imp 3260 89
all 3261
imp 3262 89
+ 622 127
= 128 3264
imp 3265 89
all 3266
imp 3267 89
+ 3264 1
= 3269 5
imp 3270 89
all 3271
imp 3272 89
imp 3273 735
imp 3268 3274
= 2997 17
imp 3276 89
all 3277
imp 3278 89
imp 108 3001
imp 3279 3280
all 3281
spec 125 17 1074
spec 3282 2928 3283
spec 3275 5 3284
+ 17 471
= 3286 2928
spec 3261 471 1074
+ 1 112
= 113 3289
spec 15 17 1074
spec 3290 471 3291
mp 3287 3288 3292
intro 3293
mp 3263 3285 3294
mp 3259 3295 1074
mp 117 3255 3296
+ 909 1
* 1619 5
s 3299
= 3298 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 615
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
= 169 822
imp 3314 89
all 3315
imp 3316 89
imp 2218 433
imp 3317 3318
all 3319
all 3320
imp 3321 89
imp 3313 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
spec 3328 1 1074
imp 831 3157
imp 2977 3332
all 3333
all 3334
imp 3335 89
imp 3143 3336
imp 3337 89
spec 3123 17 1074
mp 3143 1074 1074
= 240 789
imp 3341 89
all 3342
imp 3343 89
= 471 2112
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 2110 3349
imp 3350 89
= 127 2112
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 2110 3356
imp 3357 89
imp 3351 3358
imp 3344 3359
= 471 791
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 788 3365
imp 3366 89
imp 3228 3367
imp 3317 3368
all 3369
spec 3370 5 1074
spec 3360 1 3371
mp 2977 3372 1074
* 239 822
s 3374
= 7 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 5
= 1815 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3388 3351
imp 3344 3389
imp 2218 3228
imp 3317 3391
all 3392
spec 3393 5 1074
spec 3390 1 3394
mp 2977 3395 1074
mp 831 3396 1074
mp 3150 3373 3397
intro 3398
intro 3399
gen 3400
gen 3401
mp 3335 3340 3402
intro 3403
mp 3338 3339 3404
intro 3405
mp 3125 3331 3406
intro 3407
intro 3408
mp 3161 1074 1074
intro 3410
intro 3411
mp 3163 1074 3412
intro 3413
dne 3414
mp 3161 3409 3415
intro 3416
intro 3340
intro 3418
mp 3163 1074 3419
intro 3420
dne 3421
mp 3143 3417 3422
intro 3423
mp 3164 3424 1074
mp 3330 1074 3425
intro 3426
gen 3427
mp 3166 3297 3428
intro 3429
dne 3430
mp 3128 1074 3431
intro 3432
gen 3433
mp 2996 3099 3434
intro 3435
dne 3436
intro 3437
mp 2933 1074 1074
intro 3439
intro 3440
mp 2935 1074 3441
intro 3442
dne 3443
mp 2933 3438 3444
intro 3445
mp 2927 1074 1074
intro 3447
intro 3448
mp 2935 1074 3449
intro 3450
dne 3451
mp 2927 3446 3452
intro 3453
mp 2936 1074 1074
intro 3455
intro 3456
mp 2938 1074 3457
intro 3458
dne 3459
mp 2936 3454 3460
intro 3461
mp 338 1074 1074
intro 3463
intro 3464
mp 2938 1074 3465
intro 3466
dne 3467
mp 338 3462 3468
intro 3469
mp 2939 3470 1074
mp 2990 1074 3471
intro 3472
gen 3473
mp 2941 2958 3474
intro 3475
dne 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 815 2924 3481
intro 3482
= 169 127
imp 3484 89
all 3485
imp 3486 89
imp 798 3157
imp 3487 3488
all 3489
all 3490
imp 3491 89
all 3492
imp 3493 89
imp 373 3494
all 3495
= 25 17
imp 3497 89
all 3498
imp 3499 89
spec 3495 5 1074
spec 92 5 1074
mp 3500 3501 3502
intro 3503
= 169 661
imp 3505 89
all 3506
imp 3507 89
imp 3508 3488
all 3509
all 3510
imp 3511 89
all 3512
imp 3513 89
imp 526 3514
imp 3495 3515
all 3516
imp 955 751
all 3518
all 3519
imp 3520 89
all 3521
imp 3522 89
imp 1572 3523
ind 3495
= 0 426
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 415 3530
imp 3531 89
imp 1741 3532
imp 955 3533
all 3534
all 3535
spec 3521 0 1074
mp 3536 3537 1606
intro 3538
intro 3539
mp 3524 3525 3540
mp 373 1074 1074
= 169 663
imp 3543 89
all 3544
imp 3545 89
imp 831 638
imp 3546 3547
all 3548
all 3549
imp 3550 89
all 3551
imp 3552 89
imp 2119 89
all 3554
imp 798 89
all 3556
imp 3557 89
= 822 426
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 415 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
all 3568
spec 443 471 1074
spec 3569 127 3570
spec 3558 5 3571
imp 2195 3235
imp 913 3573
all 3574
all 3575
imp 3576 89
all 3577
imp 3578 89
* 661 471
s 3580
= 169 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 17
= 5 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3367 3235
imp 782 3595
all 3596
all 3597
imp 3598 89
imp 3594 3599
imp 3600 89
imp 3601 89
all 3602
= 325 471
imp 3604 89
all 3605
imp 3606 89
= 59 615
imp 3608 89
all 3609
imp 3610 89
imp 3005 3611
imp 338 3612
all 3613
* 663 615
s 3615
= 169 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 17
= 5 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
= 615 824
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 821 3634
imp 3635 89
= 112 824
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 821 3641
imp 3642 89
imp 3636 3643
imp 2977 3644
all 3645
all 3646
imp 3647 89
imp 3629 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3005 3653
imp 3614 3654
imp 3607 3655
= 325 615
imp 3657 89
all 3658
imp 3659 89
= 59 622
imp 3661 89
all 3662
imp 3663 89
imp 373 3664
imp 338 3665
all 3666
= 5 2726
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 2725 3672
imp 3673 89
= 622 2188
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 2186 3679
imp 3680 89
= 112 2188
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 2186 3686
imp 3687 89
imp 3681 3688
imp 614 3689
all 3690
all 3691
imp 3692 89
imp 3674 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3173 3698
imp 3667 3699
imp 3660 3700
all 3701
= 789 624
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 621 3707
imp 3708 89
imp 3709 638
imp 614 3710
all 3711
all 3712
imp 3713 89
imp 610 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 373 3719
imp 603 3720
imp 596 3721
all 3722
all 3723
spec 654 5 1074
spec 3724 112 3725
spec 3702 17 3726
spec 3656 1 3727
mp 466 3728 1074
= 8 622
imp 3730 89
all 3731
imp 3732 89
imp 3733 3611
imp 338 3734
spec 3735 1 1074
mp 338 3736 1074
= 128 615
imp 3738 89
all 3739
imp 3740 89
= 25 471
imp 3742 89
all 3743
imp 3744 89
imp 3001 108
imp 3745 3746
spec 125 1 1074
spec 124 112 3748
spec 3747 471 3749
mp 470 3750 1074
mp 3741 3751 1074
mp 3173 3737 3752
intro 3753
intro 3754
gen 3755
mp 478 3729 3756
= 3024 127
imp 3758 89
all 3759
imp 3760 89
imp 3044 108
imp 2337 3762
spec 124 615 3748
spec 3763 112 3764
* 661 622
s 3766
= 7 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 5
= 789 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 8 789
imp 3781 89
all 3782
imp 3783 89
imp 3780 3784
= 8 822
imp 3786 89
all 3787
imp 3788 89
imp 831 3789
all 3790
= 8 1815
imp 3792 89
all 3793
imp 3794 89
imp 2714 3795
all 3796
all 3797
spec 659 615 1074
spec 3798 471 3799
spec 3791 17 3800
spec 3785 1 3801
mp 2119 3802 1074
mp 3733 3765 3803
mp 3761 3804 1074
mp 470 3757 3805
imp 2218 3643
imp 1623 3807
all 3808
all 3809
imp 3810 89
all 3811
imp 3812 89
spec 3811 1 1074
= 5 471
imp 3815 89
= 240 622
imp 3817 89
all 3818
imp 3819 89
= 615 2852
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 2851 3825
imp 3826 89
= 127 2852
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 2851 3832
imp 3833 89
imp 3827 3834
imp 3820 3835
= 471 2188
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 2186 3841
imp 3842 89
imp 3681 3843
imp 2027 3844
all 3845
spec 3846 5 1074
spec 3836 1 3847
mp 782 3848 1074
* 239 1815
s 3850
= 7 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 5
= 1867 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3864 3827
imp 3820 3865
imp 2242 3681
imp 2027 3867
all 3868
spec 3869 5 1074
spec 3866 1 3870
mp 782 3871 1074
mp 2195 3872 1074
mp 3367 3849 3873
intro 3874
= 25 615
imp 3876 89
all 3877
imp 3878 89
spec 2341 471 2342
spec 2348 471 2349
mp 913 3881 1074
mp 3879 3880 3882
mp 3816 3883 1074
mp 782 3875 3884
mp 3235 1074 3885
intro 3886
* 6 789
s 3888
= 169 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 17
= 127 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
subst 1252 5 471 1074 2377
* 909 822
s 3904
= 7 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 5
= 1815 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
* 1619 789
s 3919
= 7 3920
imp 3921 89
all 3922
imp 3923 89
* 1 3920
+ 3925 5
= 127 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3924 3931
imp 3932 89
= 662 3905
imp 3934 89
all 3935
imp 3936 89
+ 3910 127
= 1815 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
* 1619 1815
s 3946
= 3100 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 471
= 1867 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 7 3947
imp 3961 89
all 3962
imp 3963 89
+ 3952 5
= 1867 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
= 127 1
imp 3972 3973
imp 3960 3974
* 1674 1867
s 3976
= 169 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 17
= 2175 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
= 7 3977
imp 3991 89
all 3992
imp 3993 89
+ 3982 5
= 2175 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3994 4000
imp 4001 89
imp 4002 104
imp 3990 4003
all 4004
* 239 2175
s 4006
= 169 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 17
= 2273 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
= 7 4007
imp 4021 89
all 4022
imp 4023 89
+ 4012 5
= 2273 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 4032 104
imp 4020 4033
all 4034
all 4035
= 2294 565
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 563 4041
imp 4042 89
= 2294 717
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 716 4048
imp 4049 89
imp 4050 104
imp 4043 4051
all 4052
all 4053
all 4054
spec 730 822 1074
spec 4055 789 4056
spec 4036 471 4057
spec 4005 112 4058
spec 3975 1 4059
mp 3945 4060 1074
mp 3918 4061 1074
subst 3933 112 1 4062 1074
intro 4063
* 6 1815
s 4065
= 169 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 17
= 1867 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
= 1 615
refl 471
law 4081
subst 4080 471 5 3903 4082
subst 4079 5 471 4083 1074
mp 3918 4064 4084
subst 3902 471 5 3903 4085
mp 3235 1074 4086
intro 4087
mp 3816 3887 4088
intro 4089
dne 4090
intro 4091
intro 4092
gen 4093
gen 4094
mp 3576 3814 4095
intro 4096
intro 4097
mp 3598 1074 1074
intro 4099
intro 4100
mp 3600 1074 4101
intro 4102
dne 4103
mp 3598 4098 4104
intro 4105
mp 3594 1074 1074
intro 4107
intro 4108
mp 3600 1074 4109
intro 4110
dne 4111
mp 3594 4106 4112
intro 4113
mp 3601 4114 1074
mp 3813 1074 4115
intro 4116
gen 4117
mp 3603 3806 4118
intro 4119
dne 4120
mp 3579 1074 4121
intro 4122
gen 4123
mp 3555 3572 4124
intro 4125
dne 4126
mp 3553 1074 4127
intro 4128
gen 4129
mp 3493 3542 4130
intro 4131
dne 4132
intro 4133
= 25 168
imp 4135 89
all 4136
imp 4137 89
imp 186 108
imp 4138 4139
spec 124 193 3748
spec 4140 17 4141
spec 102 1 1074
mp 102 4142 4143
mp 526 4144 1074
mp 373 4134 4145
intro 4146
intro 4147
gen 4148
mp 3517 3541 4149
mp 3496 3504 4150
intro 4151
intro 4152
intro 4153
gen 4154
gen 4155
gen 4156
gen 4157
mp 764 3483 4158
intro 4159
+ 573 5
= 4161 471
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 716 4166
imp 4167 89
+ 573 17
= 4169 471
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 563 4174
imp 4175 89
= 240 3581
imp 4177 89
all 4178
imp 4179 89
* 3581 1
+ 4181 112
= 4182 615
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
= 7 3581
imp 4190 89
all 4191
imp 4192 89
+ 4181 5
= 4194 615
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 2338
imp 4189 4202
* 3616 1
+ 4204 17
= 4205 622
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 3620 4210
imp 4211 89
= 7 3616
imp 4213 89
all 4214
imp 4215 89
+ 4204 5
= 4217 622
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 104
imp 4212 4225
all 4226
= 687 789
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 686 4232
imp 4233 89
= 397 789
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 395 4239
imp 4240 89
imp 4241 104
imp 4234 4242
all 4243
all 4244
spec 706 127 1074
spec 4245 410 4246
spec 4227 5 4247
spec 4203 1 4248
+ 3586 5
= 615 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4193 4255
imp 4256 89
imp 4257 4201
* 617 1
+ 4259 5
= 4260 622
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 621 4265
imp 4266 89
imp 631 4267
all 4268
= 789 426
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 415 4274
imp 4275 89
= 417 789
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 415 4281
imp 4282 89
imp 4276 4283
all 4284
all 4285
spec 711 127 1074
spec 4286 112 4287
spec 4269 17 4288
spec 4258 5 4289
mp 572 4290 1074
mp 4176 4249 4291
spec 4258 1 4289
mp 724 4293 1074
mp 4168 4292 4294
intro 4295
intro 4296
gen 4297
gen 4298
gen 4299
gen 4300
gen 4301
mp 731 4160 4302
intro 4303
mp 415 1074 1074
intro 4305
intro 4306
mp 432 1074 4307
intro 4308
dne 4309
mp 415 1074 4310
mp 430 1074 1074
intro 4312
intro 4313
mp 432 1074 4314
intro 4315
dne 4316
spec 4171 1 1074
* 531 5
+ 4319 17
= 4320 1
= 1 471
refl 127
law 4323
subst 4322 127 426 1074 4324
= 4320 42
= 573 564
spec 66 411 1074
spec 4327 1 4328
refl 417
law 4330
subst 4326 416 425 4329 4331
subst 4321 426 127 4325 4332
mp 418 4318 4333
intro 4334
mp 4173 1074 4335
intro 4336
gen 4337
mp 429 4317 4338
intro 4339
dne 4340
mp 421 4311 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
mp 712 4304 4348
intro 4349
imp 673 89
all 4351
= 112 17
+ 668 17
= 669 4354
+ 1 127
= 4356 3289
= 127 112
imp 4357 4358
+ 1 471
= 4360 13
= 471 5
imp 4361 4362
all 4363
spec 46 112 1074
spec 4364 17 4365
spec 4359 668 4366
* 663 17
+ 4368 127
= 4369 1
= 615 1
* 663 1
+ 4372 112
+ 4368 112
= 4373 4374
imp 373 2338
imp 121 4376
spec 214 5 1074
spec 4377 1 4378
= 240 663
imp 4380 89
all 4381
imp 4382 89
= 662 909
imp 4384 89
all 4385
imp 4386 89
+ 2959 112
= 4388 615
+ 4372 127
= 4390 615
imp 4391 204
imp 4389 4392
imp 4387 4393
= 3100 1619
imp 4395 89
all 4396
imp 4397 89
+ 3101 127
= 4399 622
* 909 1
+ 4401 471
= 4402 622
imp 4403 204
imp 4400 4404
imp 4398 4405
all 4406
= 3298 1674
imp 4408 89
all 4409
imp 4410 89
+ 3299 471
= 4412 789
* 1619 1
+ 4414 17
= 4415 789
imp 4416 204
imp 4413 4417
imp 4411 4418
all 4419
all 4420
= 662 1770
imp 4422 89
all 4423
imp 4424 89
* 1674 5
+ 4426 112
= 4427 822
* 1674 1
+ 4429 17
= 4430 822
imp 4431 204
imp 4428 4432
imp 4425 4433
all 4434
all 4435
all 4436
= 669 1815
= 672 1815
imp 4439 204
imp 4438 4440
imp 667 4441
all 4442
all 4443
all 4444
all 4445
spec 681 471 1074
spec 4446 127 4447
spec 4437 17 4448
spec 4421 112 4449
spec 4407 1 4450
spec 4394 5 4451
mp 4383 4452 1074
mp 673 4453 1074
mp 670 4454 1074
mp 108 4379 4455
= 3100 909
imp 4457 89
all 4458
imp 4459 89
= 4369 615
= 4373 615
imp 4462 373
imp 4461 4463
imp 4460 4464
= 3298 1619
imp 4466 89
all 4467
imp 4468 89
+ 3101 471
= 4470 622
+ 4401 127
= 4472 622
imp 4473 204
imp 4471 4474
imp 4469 4475
all 4476
= 2410 1674
imp 4478 89
all 4479
imp 4480 89
+ 3299 615
= 4482 789
imp 4483 4417
imp 4481 4484
all 4485
all 4486
spec 4437 112 4448
spec 4487 17 4488
spec 4477 5 4489
spec 4465 1 4490
mp 667 4491 1074
mp 670 4492 1074
mp 673 4493 1074
mp 204 4456 4494
subst 1252 5 1 4495 2377
refl 1
law 4497
subst 295 1 5 4496 4498
refl 4354
law 4500
subst 4375 5 1 4499 4501
= 1 4388
refl 672
law 4504
subst 4503 672 471 1074 4505
subst 4371 672 4354 4502 4506
subst 4370 471 4354 4507 1074
mp 4355 4367 4508
mp 4353 1074 4509
intro 4510
gen 4511
mp 4352 1074 4512
intro 4513
dne 4514
mp 37 1074 4515
intro 4516
gen 4517
mp 690 1074 4518
intro 4519
dne 4520
intro 4521
mp 698 1074 1074
intro 4523
intro 4524
mp 700 1074 4525
intro 4526
dne 4527
mp 698 4522 4528
intro 4529
mp 395 1074 1074
intro 4531
intro 4532
mp 700 1074 4533
intro 4534
dne 4535
mp 395 4530 4536
intro 4537
mp 701 4538 1074
intro 4539
mp 691 1074 1074
intro 4541
intro 4542
mp 693 1074 4543
intro 4544
dne 4545
mp 691 4540 4546
intro 4547
mp 686 1074 1074
intro 4549
intro 4550
mp 693 1074 4551
intro 4552
dne 4553
mp 686 4548 4554
intro 4555
mp 694 4556 1074
intro 4557
intro 4558
gen 4559
gen 4560
gen 4561
gen 4562
mp 707 4350 4563
intro 4564
s 4369
+ 4566 1
= 4567 4369
imp 4568 89
all 4569
imp 4570 89
spec 181 669 1074
+ 4388 1
= 4573 4369
imp 4574 89
all 4575
imp 4576 89
= 4567 4388
imp 4578 89
all 4579
imp 4580 89
* 909 112
+ 4582 471
s 4583
+ 4584 1
* 909 17
+ 4586 127
= 4585 4587
imp 4588 89
all 4589
imp 4590 89
+ 4587 1
= 4592 5
imp 4593 89
all 4594
imp 4595 89
= 4585 5
imp 4597 89
all 4598
imp 4599 89
imp 4596 4600
imp 4591 4601
* 1619 127
+ 4603 615
s 4604
+ 4605 1
= 4606 17
imp 4607 89
all 4608
imp 4609 89
= 4606 5
imp 4611 89
all 4612
imp 4613 89
imp 108 4614
imp 4610 4615
all 4616
s 669
spec 125 4618 1074
spec 4617 672 4619
spec 4602 669 4620
+ 4368 663
+ 4622 1
= 4623 4388
imp 4624 89
all 4625
imp 4626 89
= 4567 4622
imp 4628 89
all 4629
imp 4630 89
+ 4582 909
= 4585 4632
imp 4633 89
all 4634
imp 4635 89
+ 4632 1
= 4637 5
imp 4638 89
all 4639
imp 4640 89
imp 4641 4600
imp 4636 4642
+ 668 661
spec 4617 4644 4619
spec 4643 672 4645
+ 4368 661
+ 4647 1
= 4648 4622
imp 4649 89
all 4650
imp 4651 89
= 4567 4647
imp 4653 89
all 4654
imp 4655 89
+ 4582 663
= 4585 4657
imp 4658 89
all 4659
imp 4660 89
+ 4657 1
= 4662 5
imp 4663 89
all 4664
imp 4665 89
imp 4666 4600
imp 4661 4667
+ 668 239
spec 4617 4669 4619
spec 4668 4644 4670
= 4618 4669
= 4566 1
imp 4673 4600
spec 110 4618 1074
spec 4674 4669 4675
= 1 4647
addS 668 112
law 4678
refl 4669
law 4680
subst 4677 4669 4618 4679 4681
mp 4672 4676 4682
mp 4656 4671 4683
+ 4368 1
= 4685 4368
imp 4686 89
all 4687
imp 4688 89
+ 4582 1
= 4690 4582
imp 4691 89
all 4692
imp 4693 89
= 3100 5
imp 4695 89
all 4696
imp 4697 89
+ 4582 5
= 4662 4699
imp 4700 89
all 4701
imp 4702 89
imp 4698 4703
imp 4694 4704
+ 4603 1
= 4706 4603
imp 4707 89
all 4708
imp 4709 89
+ 4603 17
+ 4711 1
+ 4603 5
= 4712 4713
imp 4714 89
all 4715
imp 4716 89
imp 108 4717
imp 4710 4718
all 4719
+ 2524 1
= 4721 112
imp 4722 89
all 4723
imp 4724 89
+ 2524 17
+ 4726 1
= 4727 135
imp 4728 89
all 4729
imp 4730 89
imp 108 4731
imp 4725 4732
all 4733
all 4734
spec 144 668 1074
spec 4735 668 4736
spec 4720 239 4737
spec 4705 661 4738
spec 92 668 1074
mp 4689 4739 4740
mp 667 4741 1074
mp 4652 4684 4742
mp 4631 4646 4743
+ 2959 1
= 4745 4388
imp 4746 89
all 4747
imp 4748 89
= 4623 2959
imp 4750 89
all 4751
imp 4752 89
= 4637 4586
imp 4754 89
all 4755
imp 4756 89
+ 4586 1
= 4758 5
imp 4759 89
all 4760
imp 4761 89
imp 4762 4641
imp 4757 4763
+ 4603 1619
+ 4765 1
= 4766 17
imp 4767 89
all 4768
imp 4769 89
= 4766 5
imp 4771 89
all 4772
imp 4773 89
imp 108 4774
imp 4770 4775
all 4776
spec 125 4644 1074
spec 4777 671 4778
spec 4764 672 4779
* 663 168
+ 4781 1
= 4782 2959
imp 4783 89
all 4784
imp 4785 89
= 4623 4781
imp 4787 89
all 4788
imp 4789 89
* 909 239
= 4637 4791
imp 4792 89
all 4793
imp 4794 89
+ 4791 1
= 4796 5
imp 4797 89
all 4798
imp 4799 89
imp 4800 4641
imp 4795 4801
* 661 6
spec 4777 4803 4778
spec 4802 671 4804
= 4644 4803
= 4622 1
imp 4807 4641
spec 110 4644 1074
spec 4808 4803 4809
= 1 4781
mulS 661 5
law 4812
refl 4803
law 4814
subst 4811 4803 4644 4813 4815
mp 4806 4810 4816
mp 4790 4805 4817
= 3100 663
imp 4819 89
all 4820
imp 4821 89
= 3298 909
imp 4823 89
all 4824
imp 4825 89
= 4796 3101
imp 4827 89
all 4828
imp 4829 89
imp 1580 4830
imp 4826 4831
= 2410 1619
imp 4833 89
all 4834
imp 4835 89
* 1619 17
+ 4837 1
= 4838 3299
imp 4839 89
all 4840
imp 4841 89
imp 108 4842
imp 4836 4843
all 4844
= 2423 112
imp 4846 89
all 4847
imp 4848 89
* 1674 17
+ 4850 1
= 4851 148
imp 4852 89
all 4853
imp 4854 89
imp 108 4855
imp 4849 4856
all 4857
all 4858
spec 157 661 1074
spec 4859 661 4860
spec 4845 6 4861
spec 4832 1 4862
spec 92 661 1074
mp 4822 4863 4864
mp 186 4865 1074
mp 4786 4818 4866
mp 4753 4780 4867
= 672 672
spec 4747 17 1074
mp 4869 4870 4505
intro 4871
mp 4749 4868 4872
mp 4627 4744 4873
mp 4581 4621 4874
= 672 669
= 4388 1
imp 4877 4596
spec 110 672 1074
spec 4878 669 4879
= 1 4369
refl 669
law 4882
subst 4881 669 471 1074 4883
subst 4877 471 669 4884 1074
mp 4876 4880 4885
mp 4577 4875 4886
mp 4571 4572 4887
intro 4888
imp 204 89
spec 221 1 1074
spec 220 5 4891
mp 4890 4892 1074
mp 186 4889 4893
intro 4894
dne 4895
intro 4896
intro 4897
intro 4898
gen 4899
gen 4900
gen 4901
gen 4902
gen 4903
gen 4904
mp 682 4565 4905
intro 4906
+ 5 425
= 4908 127
spec 3743 425 1074
* 5 531
+ 17 4911
= 4912 1
= 25 42
spec 15 5 1074
spec 4914 425 4915
subst 4913 426 127 4325 4916
mp 4909 4910 4917
intro 4918
mp 3745 1074 4919
intro 4920
gen 4921
mp 429 4317 4922
intro 4923
dne 4924
intro 4925
gen 4926
gen 4927
gen 4928
gen 4929
mp 660 4907 4930
intro 4931
= 7 127
imp 4933 89
all 4934
imp 4935 89
* 6 471
s 4937
* 4938 1
* 3581 17
s 4940
= 4939 4941
imp 4942 89
all 4943
imp 4944 89
imp 4936 4945
all 4946
imp 4947 89
all 4948
imp 204 475
imp 338 4950
all 4951
* 6 615
s 4953
* 4954 1
* 2106 17
s 4956
= 4955 4957
imp 4958 89
all 4959
imp 4960 89
imp 526 4961
all 4962
imp 4963 89
all 4964
imp 4965 89
imp 4952 4966
imp 466 4967
spec 545 17 1074
spec 4968 5 4969
mp 596 4970 1074
mp 603 4971 1074
+ 3586 112
= 5 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4180 4978
imp 4979 89
imp 798 3235
imp 782 4981
all 4982
all 4983
imp 4984 89
imp 4980 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
s 4319
* 530 471
+ 4992 17
* 4991 4993
+ 471 4994
= 4995 565
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 563 5000
imp 5001 89
* 3616 112
s 5003
* 3615 622
+ 5005 127
* 5004 5006
+ 622 5007
= 5008 624
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 621 5013
imp 5014 89
imp 631 5015
imp 614 5016
all 5017
all 5018
imp 5019 89
imp 5002 5020
imp 5021 89
s 416
* 410 127
+ 5024 5
* 5023 5025
+ 127 5026
spec 4988 5027 1074
= 25 530
imp 5029 89
all 5030
imp 5031 89
imp 121 2347
spec 175 5 1074
spec 5033 410 5034
= 128 530
imp 5036 89
all 5037
imp 5038 89
= 25 127
imp 5040 89
all 5041
imp 5042 89
= 113 471
imp 5044 89
all 5045
imp 5046 89
imp 3001 121
imp 5047 5048
= 128 17
imp 5050 89
all 5051
imp 5052 89
imp 108 735
imp 5053 5054
all 5055
spec 125 5 1074
spec 5056 112 5057
spec 5049 410 5058
mp 5043 5059 1074
+ 1984 1
= 5061 530
imp 5062 89
all 5063
imp 5064 89
= 128 1984
imp 5066 89
all 5067
imp 5068 89
* 51 471
= 2997 5070
imp 5071 89
all 5072
imp 5073 89
+ 5070 1
= 5075 5
imp 5076 89
all 5077
imp 5078 89
imp 5079 3001
imp 5074 5080
= 3009 17
imp 5082 89
all 5083
imp 5084 89
imp 108 3013
imp 5085 5086
all 5087
spec 125 112 1074
spec 5088 1961 5089
spec 5081 410 5090
= 112 1961
imp 3973 3001
spec 110 112 1074
spec 5093 1961 5094
= 1 1984
spec 56 112 1074
refl 1961
law 5098
subst 5096 1961 112 5097 5099
mp 5092 5095 5100
mp 5069 5091 5101
= 128 127
imp 5103 89
all 5104
imp 5105 89
= 325 239
imp 5107 89
all 5108
imp 5109 89
= 325 661
imp 5111 89
all 5112
imp 5113 89
= 5075 668
imp 5115 89
all 5116
imp 5117 89
imp 3001 5118
imp 5114 5119
= 325 663
imp 5121 89
all 5122
imp 5123 89
+ 1999 1
= 5125 2959
imp 5126 89
all 5127
imp 5128 89
imp 108 5129
imp 5124 5130
all 5131
= 5125 148
imp 5133 89
all 5134
imp 5135 89
imp 108 5136
imp 596 5137
all 5138
all 5139
spec 157 51 1074
spec 5140 168 5141
spec 5132 112 5142
spec 5120 112 5143
spec 329 17 1074
mp 5110 5144 5145
spec 92 112 1074
mp 5106 5146 5147
mp 5065 5102 5148
mp 5039 5060 5149
mp 5032 5035 5150
mp 563 1074 5151
* 1 5025
+ 5153 127
* 5154 411
+ 5155 5
= 5027 5156
spec 4997 5154 1074
s 573
* 5159 4993
+ 471 5160
* 1 4993
+ 5162 471
* 5163 531
+ 5164 17
= 5161 5165
s 4181
* 3580 615
+ 5168 5
* 5167 5169
+ 615 5170
* 1 5169
+ 5172 615
* 5173 3581
+ 5174 5
= 5171 5175
all 5176
s 4204
* 3615 17
+ 5179 5
* 5178 5180
+ 17 5181
* 1 5180
+ 5183 17
* 5184 3616
+ 5185 5
= 5182 5186
all 5187
all 5188
spec 558 410 1074
spec 5189 127 5190
spec 5177 5 5191
spec 5166 1 5192
mp 5157 5158 5193
intro 5194
mp 4999 5152 5195
intro 5196
mp 5002 1074 5197
= 4259 5007
imp 5199 89
all 5200
imp 5201 89
* 2689 1
= 5203 5
imp 5204 89
all 5205
imp 5206 89
+ 789 5
= 5208 2726
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 2725 5213
imp 5214 89
imp 5207 5215
imp 2733 5216
+ 5168 112
* 4941 5218
= 169 2735
imp 5220 89
all 5221
imp 5222 89
+ 2740 17
= 822 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
* 2735 1
= 5232 5
imp 5233 89
all 5234
imp 5235 89
+ 822 5
= 5237 5224
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5223 5242
imp 5243 89
imp 5236 5244
imp 5231 5245
all 5246
= 169 3375
imp 5248 89
all 5249
imp 5250 89
+ 3380 17
= 1815 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
* 3375 1
= 5260 5
imp 5261 89
all 5262
imp 5263 89
+ 1815 5
= 5265 5252
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5251 5270
imp 5271 89
imp 5264 5272
imp 5259 5273
all 5274
all 5275
= 1867 565
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 563 5281
imp 5282 89
+ 1867 5
= 5284 565
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 563 5289
imp 5290 89
imp 577 5291
imp 5283 5292
all 5293
all 5294
all 5295
spec 591 615 1074
spec 5296 471 5297
spec 5276 5 5298
spec 5247 1 5299
spec 5217 5219 5300
mp 631 5301 1074
= 4259 5004
imp 5303 89
all 5304
imp 5305 89
* 909 622
s 5307
* 5308 127
s 5309
= 5203 5310
imp 5311 89
all 5312
imp 5313 89
* 5310 5
= 5203 5315
imp 5316 89
all 5317
imp 5318 89
imp 5314 5319
= 5232 17
imp 5321 89
all 5322
imp 5323 89
= 5232 69
imp 5325 89
all 5326
imp 5327 89
imp 5324 5328
all 5329
spec 358 4938 1074
spec 5330 4941 5331
spec 5320 5218 5332
= 7 615
imp 5334 89
all 5335
imp 5336 89
* 6 622
s 5338
* 5339 1
= 5340 5310
imp 5341 89
all 5342
imp 5343 89
imp 5337 5344
spec 5345 5 1074
mp 614 5346 1074
mp 5306 5333 5347
mp 5202 5302 5348
intro 5349
intro 5350
gen 5351
gen 5352
mp 5019 5198 5353
intro 5354
mp 5022 5028 5355
intro 5356
mp 4990 1074 5357
intro 5358
gen 5359
mp 4949 4972 5360
intro 5361
dne 5362
intro 5363
intro 5364
intro 5365
gen 5366
gen 5367
gen 5368
gen 5369
mp 655 4932 5370
intro 5371
mp 563 1074 1074
intro 5373
intro 5374
mp 571 1074 5375
intro 5376
dne 5377
mp 563 1074 5378
mp 569 1074 1074
intro 5380
intro 5381
mp 571 1074 5382
intro 5383
dne 5384
+ 615 17
= 5386 4973
imp 5387 89
all 5388
imp 5389 89
= 4181 17
imp 5391 89
all 5392
+ 622 112
+ 3621 127
= 5394 5395
imp 5396 89
all 5397
imp 5398 89
* 8 3581
+ 5400 112
= 5386 5401
spec 5397 8 1074
* 18 3616
+ 5404 127
= 3289 5405
* 5 3581
+ 5407 112
= 1 622
refl 615
law 5410
subst 5409 615 5408 1074 5411
* 17 3616
+ 5413 127
+ 5414 1
= 5415 5405
= 1 112
* 3616 5
= 1 5418
refl 4181
law 5420
subst 5419 4181 17 1074 5421
refl 17
law 5423
subst 5417 17 4181 5422 5424
+ 5414 5418
= 5426 1
* 127 471
* 1 5428
* 1 471
* 5 5428
+ 956 112
+ 5431 5432
+ 5 5433
+ 5430 5434
+ 5429 5435
+ 1 5436
= 1 5405
= 5405 1
+ 5431 956
+ 5 5440
+ 5430 5441
+ 5429 5442
+ 1 5443
+ 5444 112
* 471 615
* 5 5446
* 17 5446
* 17 615
+ 5448 5449
+ 17 5450
+ 1077 5451
+ 5447 5452
+ 5 5453
+ 5454 127
= 5455 1
+ 5443 112
+ 1 5457
+ 5453 127
+ 5 5459
= 5460 8
= 5459 1
+ 5442 112
+ 5429 5463
+ 5452 127
+ 5447 5465
+ 5447 1
= 5466 5467
= 5465 1
+ 5441 112
+ 5430 5470
+ 5451 127
+ 1077 5472
+ 1077 1
= 5473 5474
= 5472 1
+ 5440 112
+ 5 5477
+ 5450 127
+ 17 5479
= 5480 25
+ 5450 1
+ 5449 1
+ 5448 5483
= 5482 5484
* 615 622
* 112 5486
+ 5487 5
+ 5488 1
+ 5487 8
= 5489 5490
all 5491
spec 23 5431 1074
spec 5492 956 5493
spec 5485 112 5494
refl 5478
law 5496
subst 5481 5477 5433 5495 5497
+ 5451 1
+ 17 5482
= 5499 5500
+ 112 8
= 159 5502
all 5503
spec 23 5 1074
spec 5504 5440 5505
spec 5501 112 5506
subst 5476 5478 5434 5498 5507
refl 5471
law 5509
subst 5475 5470 5434 5508 5510
+ 5452 1
+ 1077 5499
= 5512 5513
* 17 622
+ 5515 5
+ 5516 1
+ 5515 8
= 5517 5518
all 5519
spec 23 5430 1074
spec 5520 5441 5521
spec 5514 112 5522
subst 5469 5471 5435 5511 5523
refl 5464
law 5525
subst 5468 5463 5435 5524 5526
+ 5453 1
+ 5447 5512
= 5528 5529
* 17 5486
+ 5531 5
+ 5532 1
+ 5531 8
= 5533 5534
all 5535
spec 23 5429 1074
spec 5536 5442 5537
spec 5530 112 5538
subst 5462 5464 5436 5527 5539
refl 5458
law 5541
subst 5461 5457 5436 5540 5542
+ 5454 1
+ 5 5528
= 5544 5545
spec 23 1 1074
spec 22 5443 5547
spec 5546 112 5548
subst 5456 5458 5437 5543 5549
= 5405 4356
= 5404 1
+ 5428 471
+ 51 5553
* 13 5554
+ 5 17
+ 5446 615
+ 51 5557
* 5556 5558
= 5559 1
+ 5429 5430
+ 1 5561
+ 5562 5441
+ 5447 1077
+ 5 5564
+ 5565 5451
= 5566 1
+ 5561 5441
+ 1 5568
+ 5564 5451
+ 5 5570
= 5571 8
+ 5564 1
+ 5447 5474
= 5573 5574
spec 5536 5430 5537
spec 5575 5441 5576
refl 5569
law 5578
subst 5572 5568 5443 5577 5579
+ 5565 1
+ 5 5573
= 5581 5582
spec 22 5561 5547
spec 5583 5441 5584
subst 5567 5569 5444 5580 5585
* 1 5554
* 5 5554
+ 5587 5588
* 5 5558
* 17 5558
+ 5590 5591
= 5592 1
+ 5562 5588
+ 5565 5591
= 5595 5581
= 5591 1
* 5 51
* 5 5553
+ 5598 5599
* 17 51
* 17 5557
+ 5601 5602
= 5603 1
+ 5 5599
+ 17 5602
= 5606 25
+ 5446 1
* 17 5608
+ 5448 70
= 5609 5610
* 112 8
+ 148 347
= 5612 5613
all 5614
spec 74 5 1074
spec 5615 5428 5616
spec 5611 471 5617
refl 5605
law 5619
subst 5607 5599 5440 5618 5620
+ 1 5602
= 5603 5622
spec 53 5 1074
refl 5600
law 5625
subst 5623 5598 5 5624 5626
subst 5604 5605 5441 5621 5627
* 17 325
+ 5601 70
= 5629 5630
spec 5615 51 5616
spec 5631 5553 5632
subst 5597 5600 5441 5628 5633
refl 5594
law 5635
subst 5596 5588 5441 5634 5636
+ 1 5591
= 5592 5638
= 5590 1
* 1 5553
+ 52 5641
* 5 5557
+ 5598 5643
= 5644 1
+ 1 5641
+ 5 5643
= 5647 8
* 5 5608
+ 5447 59
= 5649 5650
spec 74 1 1074
spec 73 5428 5652
spec 5651 471 5653
refl 5646
law 5655
subst 5648 5641 5561 5654 5656
+ 1 5643
= 5644 5658
spec 53 1 1074
refl 5642
law 5661
subst 5659 52 1 5660 5662
subst 5645 5646 5562 5657 5663
* 5 325
+ 5598 59
= 5665 5666
spec 73 51 5652
spec 5667 5553 5668
subst 5640 5642 5562 5664 5669
refl 5589
law 5671
subst 5639 5587 5562 5670 5672
subst 5593 5594 5563 5637 5673
* 5556 1
+ 59 70
= 5675 5676
spec 80 1 1074
spec 79 5 5678
spec 5677 5554 5679
subst 5560 5589 5563 5674 5680
subst 5560 5563 5444 5586 5681
* 13 3581
* 5556 3616
= 5684 5675
= 3616 1
+ 5553 51
+ 5557 51
= 5688 1
+ 51 471
+ 5428 5690
+ 5446 325
+ 51 5608
= 5692 5693
+ 5486 8
+ 5486 1
+ 5 5696
= 5695 5697
all 5698
spec 34 5428 1074
spec 5699 51 5700
spec 5694 471 5701
+ 471 51
+ 5428 5703
+ 5446 1155
= 5705 5608
+ 1 615
= 3009 5707
spec 15 471 1074
spec 5708 51 5709
refl 5704
law 5711
subst 5706 5703 5690 5710 5712
+ 5557 1
+ 5446 3009
= 5714 5715
+ 5486 5
+ 5717 1
= 5718 5695
all 5719
spec 23 5428 1074
spec 5720 471 5721
spec 5716 51 5722
subst 5689 5704 5691 5713 5723
subst 5689 5691 5554 5702 5724
s 5553
= 1 5688
+ 5553 0
s 5728
+ 5557 0
s 5730
= 5731 193
add0 5553
law 5733
refl 5729
law 5735
subst 5732 5728 5553 5734 5736
addS 5553 0
law 5738
subst 5689 5729 5726 5737 5739
refl 5687
law 5741
subst 5727 5687 5726 5740 5742
= 3616 193
= 3615 1
+ 51 127
* 5746 471
* 5690 615
= 5748 1
+ 471 5428
spec 5708 5428 5709
+ 5070 5428
* 51 615
+ 5753 5446
+ 1 5446
= 5754 5755
spec 56 471 1074
refl 5752
law 5758
subst 5756 5070 471 5757 5759
* 5690 1
* 471 1
+ 55 5762
= 5761 5763
+ 51 5
* 5765 1
+ 55 59
= 5766 5767
all 5768
spec 80 51 1074
spec 5769 127 5770
spec 5764 471 5771
subst 5749 5752 5750 5760 5772
subst 5749 5750 5553 5751 5773
* 1 615
= 3615 5775
= 663 1
= 2997 4360
spec 15 127 1074
spec 5778 51 5779
= 1 5703
= 5703 1
+ 127 0
s 5783
+ 471 0
s 5785
= 5786 193
add0 127
law 5788
refl 5784
law 5790
subst 5787 5783 127 5789 5791
addS 127 0
law 5793
subst 5782 5784 661 5792 5794
refl 1175
law 5796
subst 5781 1175 661 5795 5797
subst 5777 1175 5746 5780 5798
refl 3580
law 5800
subst 5776 661 5746 5799 5801
subst 5745 5747 5553 5774 5802
refl 3581
law 5804
subst 5744 3580 5553 5803 5805
subst 5686 5726 5687 5743 5806
subst 5686 5687 5554 5725 5807
refl 5683
law 5809
subst 5685 3581 5554 5808 5810
= 5404 3621
spec 4914 1 4915
refl 5400
law 5814
subst 5812 8 13 5813 5815
subst 5552 5683 5555 5811 5816
subst 5552 5555 5444 5682 5817
refl 5401
law 5819
subst 5551 5400 5444 5818 5820
subst 5439 5445 5437 5550 5821
subst 5438 5401 5437 5822 5820
+ 5434 5562
+ 5449 127
+ 5448 5825
+ 17 5826
+ 5827 5565
= 5828 1
+ 5430 5433
+ 5429 5830
+ 1 5831
+ 5 5832
+ 1077 5826
+ 5447 5834
+ 5 5835
+ 17 5836
= 5837 1
+ 5 5831
+ 1 5839
+ 17 5835
+ 5 5841
= 5842 8
= 5841 1
+ 5 5830
+ 5429 5845
+ 17 5834
+ 5447 5847
= 5848 5467
+ 17 5474
+ 1077 25
= 5850 5851
+ 5 113
= 5502 5853
all 5854
spec 34 5 1074
spec 5855 5430 5856
spec 5852 5433 5857
refl 5846
law 5859
subst 5849 5845 5435 5858 5860
+ 17 5467
+ 5447 25
= 5862 5863
spec 5855 5429 5856
spec 5864 5830 5865
subst 5844 5846 5436 5861 5866
refl 5840
law 5868
subst 5843 5839 5436 5867 5869
spec 5855 1 5856
spec 32 5831 5871
subst 5838 5840 5437 5870 5872
+ 5433 5562
+ 5 5874
+ 5826 5565
+ 17 5876
= 5877 25
= 5876 1
+ 5430 5432
+ 5429 5880
+ 1 5881
+ 5431 5882
+ 1077 5825
+ 5447 5884
+ 5 5885
+ 5448 5886
= 5887 1
+ 5431 5881
+ 1 5889
+ 5448 5885
+ 5 5891
= 5892 8
= 5891 1
+ 5431 5880
+ 5429 5895
+ 5448 5884
+ 5447 5897
= 5898 5467
+ 5448 5474
+ 5448 1
+ 1077 5901
= 5900 5902
+ 5487 1
+ 5 5904
= 5490 5905
all 5906
spec 34 5431 1074
spec 5907 5430 5908
spec 5903 5432 5909
refl 5896
law 5911
subst 5899 5895 5830 5910 5912
+ 5448 5467
+ 5447 5901
= 5914 5915
spec 5907 5429 5908
spec 5916 5880 5917
subst 5894 5896 5831 5913 5918
refl 5890
law 5920
subst 5893 5889 5831 5919 5921
+ 5448 8
+ 5 5901
= 5923 5924
spec 5907 1 5908
spec 5925 5881 5926
subst 5888 5890 5832 5922 5927
+ 5432 5562
+ 5431 5929
+ 5825 5565
+ 5448 5931
= 5932 5901
= 5931 1
+ 5430 112
+ 5429 5935
+ 1 5936
+ 956 5937
+ 1077 127
+ 5447 5939
+ 5 5940
+ 5449 5941
= 5942 1
+ 956 5936
+ 1 5944
+ 5449 5940
+ 5 5946
= 5947 8
= 5946 1
+ 956 5935
+ 5429 5950
+ 5449 5939
+ 5447 5952
= 5953 5467
+ 5449 5474
+ 1077 5483
= 5955 5956
* 112 622
+ 5958 8
+ 5958 1
+ 5 5960
= 5959 5961
all 5962
spec 34 956 1074
spec 5963 5430 5964
spec 5957 112 5965
refl 5951
law 5967
subst 5954 5950 5880 5966 5968
+ 5449 5467
+ 5447 5483
= 5970 5971
spec 5963 5429 5964
spec 5972 5935 5973
subst 5949 5951 5881 5969 5974
refl 5945
law 5976
subst 5948 5944 5881 5975 5977
+ 5449 8
+ 5 5483
= 5979 5980
spec 5963 1 5964
spec 5981 5936 5982
subst 5943 5945 5882 5978 5983
+ 112 5562
+ 956 5985
+ 127 5565
+ 5449 5987
= 5988 5483
= 5987 1
+ 112 5561
+ 1 5991
+ 127 5564
+ 5 5993
= 5994 8
= 5993 1
+ 112 5430
+ 5429 5997
+ 127 1077
+ 5447 5999
= 6000 5467
= 128 4356
spec 15 112 1074
spec 6002 5430 6003
refl 5998
law 6005
subst 6001 5997 5935 6004 6006
+ 127 5467
+ 5447 128
= 6008 6009
+ 471 8
+ 5 2997
= 6011 6012
all 6013
spec 34 112 1074
spec 6014 5429 6015
spec 6010 5430 6016
subst 5996 5998 5936 6007 6017
refl 5992
law 6019
subst 5995 5991 5936 6018 6020
+ 127 8
+ 5 128
= 6022 6023
spec 6014 1 6015
spec 6024 5561 6025
subst 5990 5992 5937 6021 6026
refl 5986
law 6028
subst 5989 5985 5937 6027 6029
+ 5825 1
+ 5449 128
= 6031 6032
+ 5958 5
+ 6034 1
= 6035 5959
all 6036
spec 23 956 1074
spec 6037 112 6038
spec 6033 5562 6039
subst 5934 5986 5938 6030 6040
subst 5934 5938 5882 5984 6041
refl 5930
law 6043
subst 5933 5929 5882 6042 6044
+ 5826 1
+ 5448 6031
= 6046 6047
spec 5492 5432 5493
spec 6048 5562 6049
subst 5879 5930 5883 6045 6050
subst 5879 5883 5832 5928 6051
refl 5875
law 6053
subst 5878 5874 5832 6052 6054
+ 5827 1
+ 17 6046
= 6056 6057
spec 5504 5433 5505
spec 6058 5562 6059
subst 5829 5875 5833 6055 6060
subst 5829 5833 5437 5873 6061
+ 5434 4181
+ 5827 5418
= 6064 6056
= 5418 1
* 5554 1
* 5558 5
= 6068 1
* 5553 1
+ 55 6070
* 5557 5
+ 859 6072
= 6073 1
+ 1 6070
+ 5 6072
= 6076 8
= 6072 1
* 5428 1
+ 6079 5762
* 5446 5
* 615 5
+ 6081 6082
= 6083 1
+ 5429 5762
+ 5447 6082
= 6086 5467
* 615 1
= 6088 5775
spec 66 471 1074
spec 6089 1 6090
refl 6085
law 6092
subst 6087 5762 5430 6091 6093
+ 1 6082
= 6083 6095
= 6081 1
* 127 5430
* 471 1077
= 6099 1
* 1 127
* 6101 471
* 956 1
* 5 5762
= 6103 6104
spec 86 1 1074
spec 85 127 6106
spec 6105 471 6107
* 127 1
* 6109 471
* 471 5
* 6111 615
= 6112 5775
= 5762 5430
spec 66 127 1074
spec 6114 1 6115
refl 6110
law 6117
subst 6113 6109 6101 6116 6118
= 1 6112
* 6111 1
* 471 59
= 6121 6122
* 6082 1
* 615 59
= 6124 6125
all 6126
spec 86 127 1074
spec 6127 1 6128
spec 6123 471 6129
subst 6120 6110 6098 6130 6118
subst 6100 6110 6102 6119 6131
subst 6100 6102 5429 6108 6132
* 127 5762
* 471 6082
= 6135 5762
refl 6134
law 6137
subst 6136 5762 5430 6091 6138
* 5446 1
* 471 6088
= 6140 6141
spec 6127 471 6128
spec 6142 1 6143
subst 6097 6134 6098 6139 6144
subst 6097 6098 5429 6133 6145
refl 6080
law 6147
subst 6096 6079 5429 6146 6148
subst 6084 6085 5561 6094 6149
* 5557 1
+ 6140 6088
= 6151 6152
* 5717 1
* 5486 1
+ 6155 59
= 6154 6156
all 6157
spec 80 5428 1074
spec 6158 471 6159
spec 6153 1 6160
subst 6078 6080 5561 6150 6161
refl 6075
law 6163
subst 6077 6070 5561 6162 6164
+ 1 6072
= 6073 6166
refl 6071
law 6168
subst 6167 55 1 1330 6169
subst 6074 6075 5562 6165 6170
* 5558 1
+ 55 6151
= 6172 6173
spec 5769 5553 5770
spec 6174 1 6175
subst 6069 6071 5562 6171 6176
= 5418 64
subst 6178 3581 5554 5808 5421
subst 6066 6067 5562 6177 6179
refl 6063
law 6181
subst 6065 4181 5562 6180 6182
+ 1 5418
= 5426 6184
= 5414 1
= 5414 4356
= 5413 1
= 5413 70
refl 5407
law 6190
subst 6189 3581 5554 5808 6191
subst 6188 5588 5441 5634 6192
refl 5408
law 6194
subst 6187 5407 5441 6193 6195
subst 6186 5470 5434 5508 6196
+ 5408 4181
refl 6198
law 6199
subst 6185 5408 5434 6197 6200
subst 5427 6063 5824 6183 6201
subst 5427 5824 5437 6062 6202
subst 5427 5437 5401 5823 6203
subst 5416 4181 17 5425 6204
subst 5406 5408 615 5412 6205
mp 5402 5403 6206
intro 6207
mp 5399 1074 6208
intro 6209
gen 6210
mp 5393 1074 6211
intro 6212
dne 6213
mp 5390 1074 6214
intro 6215
gen 6216
mp 568 5385 6217
intro 6218
dne 6219
mp 582 5379 6220
intro 6221
intro 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
gen 6228
mp 592 5372 6229
intro 6230
* 127 112
+ 6232 17
* 765 6233
+ 112 6234
= 6235 1
* 1 1464
* 17 112
* 1 6238
* 17 1030
* 1 6240
+ 17 6238
+ 5 6242
+ 6241 6243
+ 6239 6244
+ 6237 6245
+ 64 6246
* 5 6233
+ 6248 112
* 6249 661
+ 6250 17
= 1 6251
= 6251 1
+ 6241 6242
+ 6239 6254
+ 6237 6255
+ 64 6256
+ 6257 5
* 5 17
* 5 1788
* 5 1294
* 112 1096
* 5 6262
+ 112 1294
+ 6263 6264
+ 6261 6265
+ 6260 6266
+ 6259 6267
+ 6268 17
= 6269 1
+ 6256 5
+ 64 6271
+ 6267 17
+ 6259 6273
+ 6259 1
= 6274 6275
= 6273 1
+ 6255 5
+ 6237 6278
+ 6266 17
+ 6260 6280
+ 6260 1
= 6281 6282
= 6280 1
+ 6254 5
+ 6239 6285
+ 6265 17
+ 6261 6287
+ 6261 1
= 6288 6289
= 6287 1
+ 6242 5
+ 6241 6292
+ 6264 17
+ 6263 6294
+ 6263 1
= 6295 6296
= 6294 1
+ 5 6238
+ 17 6299
+ 112 25
+ 17 113
= 6301 6302
all 6024
spec 34 17 1074
spec 6304 5 6305
spec 6303 6238 6306
+ 6238 5
+ 17 6308
+ 1294 17
+ 112 6310
= 6311 113
+ 1294 1
+ 1 1294
= 6313 6314
spec 15 6238 1074
spec 6315 5 6316
refl 6309
law 6318
subst 6312 6308 6299 6317 6319
+ 6264 1
+ 112 6313
= 6321 6322
+ 3087 1
= 6324 6022
all 6325
spec 23 17 1074
spec 6326 6238 6327
spec 6323 5 6328
subst 6298 6309 6300 6320 6329
subst 6298 6300 6243 6307 6330
refl 6293
law 6332
subst 6297 6292 6243 6331 6333
+ 6265 1
+ 6263 6321
= 6335 6336
* 471 471
* 127 6338
* 17 6339
+ 6340 5
+ 6341 1
+ 6340 8
= 6342 6343
all 6344
spec 23 6241 1074
spec 6345 6242 6346
spec 6337 5 6347
subst 6291 6293 6244 6334 6348
refl 6286
law 6350
subst 6290 6285 6244 6349 6351
+ 6266 1
+ 6261 6335
= 6353 6354
* 17 5428
+ 6356 5
+ 6357 1
+ 6356 8
= 6358 6359
all 6360
spec 23 6239 1074
spec 6361 6254 6362
spec 6355 5 6363
subst 6284 6286 6245 6352 6364
refl 6279
law 6366
subst 6283 6278 6245 6365 6367
+ 6267 1
+ 6260 6353
= 6369 6370
* 17 917
+ 6372 5
+ 6373 1
+ 6372 8
= 6374 6375
all 6376
spec 23 6237 1074
spec 6377 6255 6378
spec 6371 5 6379
subst 6277 6279 6246 6368 6380
refl 6272
law 6382
subst 6276 6271 6246 6381 6383
+ 6268 1
+ 6259 6369
= 6385 6386
+ 6308 1
+ 6238 8
= 6388 6389
all 6390
spec 23 64 1074
spec 6391 6256 6392
spec 6387 5 6393
subst 6270 6272 6247 6384 6394
= 6251 42
= 6250 1
+ 6239 17
+ 64 6398
+ 51 112
* 6399 6400
+ 6261 112
+ 6259 6402
* 6403 5746
= 6404 1
+ 64 6237
+ 6406 6255
+ 6259 6260
+ 6408 1
+ 6259 6282
= 6409 6410
spec 6391 6237 6392
spec 6411 6255 6412
* 64 6400
* 6398 6400
+ 6414 6415
* 6259 5746
* 6402 5746
+ 6417 6418
= 6419 1
+ 6406 6415
+ 6408 6418
= 6422 6409
= 6418 1
+ 6239 6241
+ 6425 6242
+ 6261 6263
+ 6427 1
+ 6261 6296
= 6428 6429
spec 6361 6241 6362
spec 6430 6242 6431
* 6239 6400
* 17 6400
+ 6433 6434
* 6261 5746
* 112 5746
+ 6436 6437
= 6438 1
+ 6425 6434
+ 6427 6437
= 6441 6428
= 6437 1
+ 5601 6238
* 112 51
+ 6445 1294
= 6446 6314
spec 53 17 1074
refl 6444
law 6449
subst 6447 5601 17 6448 6450
* 112 325
+ 6445 347
= 6452 6453
* 127 8
* 127 5
+ 6456 6109
= 6455 6457
all 6458
spec 74 17 1074
spec 6459 51 6460
spec 6454 112 6461
subst 6443 6444 6242 6451 6462
refl 6440
law 6464
subst 6442 6434 6242 6463 6465
+ 1 6437
= 6438 6467
= 6436 1
* 6239 51
* 6239 112
+ 6470 6471
* 6261 51
* 6261 127
+ 6473 6474
= 6475 1
+ 6239 6471
+ 6261 6474
= 6478 6289
= 6474 1
* 6238 112
* 1 6481
* 1294 127
* 5 6483
= 6484 59
* 1294 1
* 112 6109
= 6486 6487
* 6456 1
* 127 59
= 6489 6490
all 6491
spec 86 17 1074
spec 6492 112 6493
spec 6488 112 6494
refl 6482
law 6496
subst 6485 6481 6240 6495 6497
* 6261 1
* 5 6486
= 6499 6500
spec 85 6238 6106
spec 6501 112 6502
subst 6480 6482 6241 6498 6503
refl 6477
law 6505
subst 6479 6471 6241 6504 6506
+ 1 6474
= 6475 6508
spec 53 6239 1074
refl 6472
law 6511
subst 6509 6470 6239 6510 6512
subst 6476 6477 6425 6507 6513
* 6261 325
+ 6473 6499
= 6515 6516
* 6356 8
* 6356 5
* 6356 1
+ 6519 6520
= 6518 6521
all 6522
spec 74 6239 1074
spec 6523 51 6524
spec 6517 112 6525
subst 6469 6472 6425 6514 6526
refl 6435
law 6528
subst 6468 6433 6425 6527 6529
subst 6439 6440 6426 6466 6530
* 6402 1
+ 6499 347
= 6532 6533
* 6357 1
+ 6520 59
= 6535 6536
all 6537
spec 80 6239 1074
spec 6538 17 6539
spec 6534 6400 6540
subst 6424 6435 6426 6531 6541
subst 6424 6426 6255 6432 6542
refl 6421
law 6544
subst 6423 6415 6255 6543 6545
+ 1 6418
= 6419 6547
= 6417 1
* 64 51
* 64 112
+ 6550 6551
* 6259 51
* 6259 127
+ 6553 6554
= 6555 1
+ 64 6551
+ 6259 6554
= 6558 6275
* 6259 1
* 5 70
= 6560 6561
spec 85 5 6106
spec 6562 112 6563
refl 6557
law 6565
subst 6559 6551 6237 6564 6566
+ 1 6554
= 6555 6568
spec 53 64 1074
refl 6552
law 6571
subst 6569 6550 64 6570 6572
subst 6556 6557 6406 6567 6573
* 6259 325
+ 6553 6560
= 6575 6576
* 6238 8
* 6238 5
* 6238 1
+ 6579 6580
= 6578 6581
all 6582
spec 74 64 1074
spec 6583 51 6584
spec 6577 112 6585
subst 6549 6552 6406 6574 6586
refl 6416
law 6588
subst 6548 6414 6406 6587 6589
subst 6420 6421 6407 6546 6590
* 6403 1
+ 6560 6532
= 6592 6593
* 6308 1
+ 6580 59
= 6595 6596
all 6597
spec 80 64 1074
spec 6598 6398 6599
spec 6594 6400 6600
subst 6405 6416 6407 6591 6601
subst 6405 6407 6257 6413 6602
* 6399 239
* 6403 661
= 6605 6592
= 661 1
spec 6002 51 6003
= 1 1175
= 1175 1
+ 112 0
s 6611
= 5784 193
add0 112
law 6614
refl 6612
law 6616
subst 6613 6611 112 6615 6617
addS 112 0
law 6619
subst 6610 6612 239 6618 6620
refl 1066
law 6622
subst 6609 1066 239 6621 6623
subst 6607 1066 6400 6608 6624
refl 6604
law 6626
subst 6606 239 6400 6625 6627
* 1 661
= 6250 6629
= 6249 1
+ 64 6239
+ 6632 17
+ 6259 6261
+ 6634 1
+ 6259 6289
= 6635 6636
spec 6391 6239 6392
spec 6637 17 6638
= 6249 3289
= 6248 1
* 1 6299
* 5 25
+ 6259 59
= 6643 6644
spec 73 5 5652
spec 6645 6238 6646
= 6248 59
= 6233 1
= 6233 42
= 6109 6101
spec 66 112 1074
spec 6651 17 6652
refl 548
law 6654
subst 6650 455 6238 6653 6655
subst 6649 6308 6299 6317 6656
refl 551
law 6658
subst 6648 548 6299 6657 6659
subst 6641 6642 6632 6647 6660
refl 552
law 6662
subst 6640 551 6632 6661 6663
subst 6631 6633 6399 6639 6664
refl 553
law 6666
subst 6630 552 6399 6665 6667
subst 6397 6604 6401 6628 6668
subst 6397 6401 6257 6603 6669
refl 554
law 6671
subst 6396 553 6257 6670 6672
subst 6253 6258 6247 6395 6673
subst 6252 554 6247 6674 6672
+ 6241 6299
+ 6239 6676
+ 6237 6677
+ 64 6678
+ 17 6679
+ 17 1294
+ 6263 6681
+ 6261 6682
+ 6260 6683
+ 6259 6684
+ 112 6685
= 6686 1
+ 17 6678
+ 64 6688
+ 112 6684
+ 6259 6690
= 6691 6275
= 6690 1
+ 17 6677
+ 6237 6694
+ 112 6683
+ 6260 6696
= 6697 6282
= 6696 1
+ 17 6676
+ 6239 6700
+ 112 6682
+ 6261 6702
= 6703 6289
= 6702 1
+ 6241 6300
+ 112 6681
+ 6263 6707
= 6708 6296
refl 6706
law 6710
subst 6709 6300 6243 6307 6711
+ 112 6296
+ 6263 113
= 6713 6714
spec 6304 6241 6305
spec 6715 6299 6716
subst 6705 6706 6244 6712 6717
refl 6701
law 6719
subst 6704 6700 6244 6718 6720
+ 112 6289
+ 6261 113
= 6722 6723
spec 6304 6239 6305
spec 6724 6676 6725
subst 6699 6701 6245 6721 6726
refl 6695
law 6728
subst 6698 6694 6245 6727 6729
+ 112 6282
+ 6260 113
= 6731 6732
spec 6304 6237 6305
spec 6733 6677 6734
subst 6693 6695 6246 6730 6735
refl 6689
law 6737
subst 6692 6688 6246 6736 6738
+ 112 6275
+ 6259 113
= 6740 6741
spec 6304 64 6305
spec 6742 6678 6743
subst 6687 6689 6247 6739 6744
= 6235 113
= 6234 1
* 1 112
+ 1 6748
+ 51 6749
* 6750 6299
+ 5 1405
+ 51 6752
* 6753 6681
= 6754 1
+ 6237 6425
+ 64 6756
+ 6299 6757
+ 6260 6427
+ 6259 6759
+ 6681 6760
= 6761 1
+ 6241 6238
+ 6239 6763
+ 6237 6764
+ 64 6765
+ 5 6766
+ 6263 1294
+ 6261 6768
+ 6260 6769
+ 6259 6770
+ 17 6771
= 6772 1
+ 5 6765
+ 64 6774
+ 17 6770
+ 6259 6776
= 6777 6275
= 6776 1
+ 5 6764
+ 6237 6780
+ 17 6769
+ 6260 6782
= 6783 6282
= 6782 1
+ 5 6763
+ 6239 6786
+ 17 6768
+ 6261 6788
= 6789 6289
+ 17 6296
+ 6263 25
= 6791 6792
spec 5855 6241 5856
spec 6793 6238 6794
refl 6787
law 6796
subst 6790 6786 6676 6795 6797
+ 17 6289
+ 6261 25
= 6799 6800
spec 5855 6239 5856
spec 6801 6763 6802
subst 6785 6787 6677 6798 6803
refl 6781
law 6805
subst 6784 6780 6677 6804 6806
+ 17 6282
+ 6260 25
= 6808 6809
spec 5855 6237 5856
spec 6810 6764 6811
subst 6779 6781 6678 6807 6812
refl 6775
law 6814
subst 6778 6774 6678 6813 6815
+ 17 6275
+ 6259 25
= 6817 6818
spec 5855 64 5856
spec 6819 6765 6820
subst 6773 6775 6679 6816 6821
+ 6238 6757
+ 5 6823
+ 1294 6760
+ 17 6825
= 6826 25
= 6825 1
+ 6238 6756
+ 64 6829
+ 1294 6759
+ 6259 6831
= 6832 6275
= 6831 1
+ 6238 6425
+ 6237 6835
+ 1294 6427
+ 6260 6837
= 6838 6282
= 6837 1
+ 6238 6241
+ 6239 6841
+ 1294 6263
+ 6261 6843
= 6844 6289
spec 6315 6241 6316
refl 6842
law 6847
subst 6845 6841 6763 6846 6848
+ 1294 6289
+ 6261 6313
= 6850 6851
+ 5428 8
+ 5428 1
+ 5 6854
= 6853 6855
all 6856
spec 34 6238 1074
spec 6857 6239 6858
spec 6852 6241 6859
subst 6840 6842 6764 6849 6860
refl 6836
law 6862
subst 6839 6835 6764 6861 6863
+ 1294 6282
+ 6260 6313
= 6865 6866
spec 6857 6237 6858
spec 6867 6425 6868
subst 6834 6836 6765 6864 6869
refl 6830
law 6871
subst 6833 6829 6765 6870 6872
+ 1294 6275
+ 6259 6313
= 6874 6875
spec 6857 64 6858
spec 6876 6756 6877
subst 6828 6830 6766 6873 6878
refl 6824
law 6880
subst 6827 6823 6766 6879 6881
+ 6681 1
+ 17 6313
= 6883 6884
spec 5504 6238 5505
spec 6885 6757 6886
subst 6762 6824 6767 6882 6887
subst 6762 6767 6679 6822 6888
* 51 6299
* 6749 6299
+ 6890 6891
* 51 6681
* 6752 6681
+ 6893 6894
= 6895 1
+ 6299 6891
+ 6681 6894
= 6898 6883
= 6894 1
+ 6237 6241
+ 6632 6901
+ 6260 6263
+ 6634 6903
= 6904 1
+ 6239 6901
+ 64 6906
+ 6261 6903
+ 6259 6908
= 6909 6275
+ 6261 6282
+ 6260 6289
= 6911 6912
+ 6356 1
+ 5 6914
= 6359 6915
all 6916
spec 34 6239 1074
spec 6917 6237 6918
spec 6913 6241 6919
refl 6907
law 6921
subst 6910 6906 6756 6920 6922
spec 6637 6901 6638
subst 6905 6907 6757 6923 6924
* 6748 6299
+ 6642 6926
* 5 6681
* 1405 6681
+ 6928 6929
= 6930 1
+ 6632 6926
+ 6634 6929
= 6933 6635
= 6929 1
* 6748 5
* 6748 6238
+ 6936 6937
* 1405 17
* 1405 1294
+ 6939 6940
= 6941 1
+ 6237 6937
+ 6260 6940
= 6944 6282
= 6940 1
* 112 6238
* 1 6947
* 127 1294
* 5 6949
= 6950 59
= 6949 1
* 455 112
* 6232 127
= 6954 6101
refl 6953
law 6956
subst 6955 455 6238 6653 6957
= 1 6954
* 6232 1
* 127 347
= 6960 6961
all 6123
spec 86 112 1074
spec 6963 17 6964
spec 6962 112 6965
subst 6959 6953 6947 6966 6957
subst 6952 6953 6481 6958 6967
subst 6952 6481 6240 6495 6968
refl 6948
law 6970
subst 6951 6947 6240 6969 6971
* 1405 1
* 5 6109
= 6973 6974
spec 85 112 6106
spec 6975 6238 6976
subst 6946 6948 6241 6972 6977
refl 6943
law 6979
subst 6945 6937 6241 6978 6980
+ 1 6940
= 6941 6982
= 6939 1
* 1 148
* 5 146
= 6986 59
spec 6651 5 6652
refl 6985
law 6989
subst 6987 148 1464 6988 6990
spec 6975 5 6976
subst 6984 6985 6237 6991 6992
refl 6938
law 6994
subst 6983 6936 6237 6993 6995
subst 6942 6943 6901 6981 6996
* 1405 25
+ 6939 6973
= 6998 6999
* 17 471
* 7001 8
* 7001 5
* 7001 1
+ 7003 7004
= 7002 7005
all 7006
spec 74 6748 1074
spec 7007 5 7008
spec 7000 6238 7009
subst 6935 6938 6901 6997 7010
refl 6932
law 7012
subst 6934 6926 6901 7011 7013
+ 1 6929
= 6930 7015
refl 6927
law 7017
subst 7016 6642 6632 6647 7018
subst 6931 6932 6902 7014 7019
* 6752 1
+ 59 6973
= 7021 7022
spec 79 6748 5678
spec 7023 6299 7024
subst 6900 6927 6902 7020 7025
subst 6900 6902 6757 6925 7026
refl 6897
law 7028
subst 6899 6891 6757 7027 7029
+ 1 6894
= 6895 7031
= 6893 1
* 51 6238
+ 859 7034
* 51 1294
+ 1999 7036
= 7037 1
+ 5 7034
+ 17 7036
= 7040 25
spec 56 6238 1074
refl 7039
law 7043
subst 7041 7034 6238 7042 7044
+ 1 7036
= 7037 7046
spec 56 5 1074
refl 7035
law 7049
subst 7047 859 5 7048 7050
subst 7038 7039 6299 7045 7051
* 51 25
+ 1999 55
= 7053 7054
* 51 8
+ 859 55
= 7056 7057
all 7058
spec 74 51 1074
spec 7059 5 7060
spec 7055 6238 7061
subst 7033 7035 6299 7052 7062
refl 6892
law 7064
subst 7032 6890 6299 7063 7065
subst 6896 6897 6758 7030 7066
* 6753 1
+ 55 7021
= 7068 7069
spec 5769 6749 5770
spec 7070 6299 7071
subst 6755 6892 6758 7067 7072
subst 6755 6758 6679 6889 7073
* 6750 548
* 6753 6233
= 7076 7068
refl 7075
law 7078
subst 7077 548 6299 6657 7079
* 1 6233
= 6234 7081
= 765 1
+ 6749 51
+ 6752 51
= 7085 1
+ 51 6748
+ 1 7087
+ 5 325
+ 51 8
= 7089 7090
spec 34 1 1074
spec 33 51 7092
spec 7091 6748 7093
+ 6748 51
+ 1 7095
+ 1405 51
+ 5 7097
= 7098 8
+ 1405 1
+ 1 1405
= 7100 7101
spec 15 6748 1074
spec 7102 51 7103
refl 7096
law 7105
subst 7099 7095 7087 7104 7106
+ 6752 1
+ 5 7100
= 7108 7109
spec 22 6748 5547
spec 7110 51 7111
subst 7086 7096 7088 7107 7112
subst 7086 7088 6750 7094 7113
s 6749
= 1 7085
+ 6749 0
s 7117
+ 6752 0
s 7119
= 7120 193
add0 6749
law 7122
refl 7118
law 7124
subst 7121 7117 6749 7123 7125
addS 6749 0
law 7127
subst 7086 7118 7115 7126 7128
refl 7084
law 7130
subst 7116 7084 7115 7129 7131
= 765 193
= 668 1
* 6400 1
* 5746 5
= 7136 1
+ 55 347
+ 859 6456
= 7139 1
+ 1 347
+ 5 6456
= 7142 8
spec 6651 1 6652
refl 7141
law 7145
subst 7143 347 6748 7144 7146
+ 1 6456
= 7139 7148
refl 7138
law 7150
subst 7149 55 1 1330 7151
subst 7140 7141 6749 7147 7152
* 5746 1
+ 55 6109
= 7154 7155
spec 5769 112 5770
spec 7156 1 7157
subst 7137 7138 6749 7153 7158
= 668 64
refl 396
law 7161
subst 7160 239 6400 6625 7162
subst 7134 7135 6749 7159 7163
refl 547
law 7165
subst 7133 396 6749 7164 7166
subst 7083 7115 7084 7132 7167
subst 7083 7084 6750 7114 7168
refl 549
law 7170
subst 7082 547 6750 7169 7171
subst 6747 7075 6751 7080 7172
subst 6747 6751 6679 7074 7173
refl 550
law 7175
subst 6746 549 6679 7174 7176
subst 6236 6680 6247 6745 7177
subst 6236 6247 554 6675 7178
gen 7179
gen 7180
gen 7181
gen 7182
mp 559 6231 7183
intro 7184
imp 526 4945
all 7186
imp 7187 89
all 7188
imp 7189 89
imp 204 7190
all 7191
spec 7191 1 1074
spec 92 1 1074
mp 92 7193 7194
intro 7195
imp 395 4945
all 7197
imp 7198 89
all 7199
imp 7200 89
imp 219 7201
imp 7191 7202
all 7203
= 7 0
imp 7205 89
all 7206
imp 7207 89
imp 7208 537
all 7209
imp 7210 89
all 7211
imp 7212 89
imp 97 7213
ind 7191
* 6 112
s 7216
* 7217 1
* 411 0
s 7219
= 7218 7220
imp 7221 89
all 7222
imp 7223 89
imp 7208 7224
all 7225
spec 7211 0 1074
spec 181 1 1074
imp 97 186
imp 955 7229
= 240 17
imp 7231 89
all 7232
imp 7233 89
imp 108 1580
imp 7234 7235
all 7236
spec 125 193 1074
spec 7237 0 7238
spec 7230 1 7239
mp 7208 7240 1074
spec 97 1 1074
mp 97 7241 7242
mp 180 7228 7243
intro 7244
dne 7245
intro 7246
gen 7247
mp 7226 7227 7248
intro 7249
intro 7250
mp 7214 7215 7251
spec 4140 5 4141
mp 102 7253 4143
mp 219 7254 1074
mp 204 1074 7255
= 7 661
imp 7257 89
all 7258
imp 7259 89
* 3616 17
s 7261
= 4955 7262
imp 7263 89
all 7264
imp 7265 89
imp 7260 7266
all 7267
imp 7268 89
all 7269
imp 7270 89
* 487 5
= 7272 5167
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
= 113 112
imp 7279 89
all 7280
imp 7281 89
* 617 5
= 7283 5178
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 4936 7290
imp 5106 7291
imp 3614 7292
imp 3607 7293
imp 3173 3664
imp 338 7295
all 7296
* 784 5
s 5203
= 7298 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 219 7306
imp 3745 7307
imp 7297 7308
imp 3660 7309
all 7310
= 325 622
imp 7312 89
all 7313
imp 7314 89
= 59 789
imp 7316 89
all 7317
imp 7318 89
imp 470 7319
imp 338 7320
all 7321
* 817 5
* 2834 1
s 7324
= 7323 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 219 7332
imp 482 7333
imp 7322 7334
imp 7315 7335
all 7336
all 7337
spec 503 112 1074
spec 7338 17 7339
spec 7311 17 7340
spec 7294 5 7341
mp 466 7342 1074
mp 478 7343 1074
spec 92 17 1074
mp 7282 7344 7345
mp 839 7346 1074
= 7 663
imp 7348 89
all 7349
imp 7350 89
* 5308 17
s 7352
= 5340 7353
imp 7354 89
all 7355
imp 7356 89
imp 7351 7357
all 7358
imp 7359 89
all 7360
imp 7361 89
= 7 909
imp 7363 89
all 7364
imp 7365 89
* 3889 1
* 3920 17
s 7368
= 7367 7369
imp 7370 89
all 7371
imp 7372 89
imp 7366 7373
all 7374
imp 7375 89
all 7376
imp 7377 89
* 127 7353
+ 7379 17
* 5308 7380
s 7381
= 5340 7382
imp 7383 89
all 7384
imp 7385 89
imp 7351 7386
all 7387
* 17 5167
+ 7389 1
spec 7376 7390 1074
* 817 1
= 7392 5
imp 7393 89
all 7394
imp 7395 89
s 5418
* 5004 7397
* 112 7397
+ 7399 5
* 3616 7400
s 7401
= 1 7382
* 5308 1
s 7404
* 127 7405
+ 7406 1
* 5308 7407
s 7408
* 5310 7405
= 7409 7410
* 3920 1
s 7412
* 5 7413
+ 7414 1
* 3920 7415
s 7416
* 3920 5
s 7418
* 7419 7413
= 7417 7420
all 7421
spec 514 3616 1074
spec 7422 112 7423
spec 7411 5 7424
refl 7402
law 7426
subst 7403 7402 7398 7425 7427
= 1 127
imp 7429 89
* 5310 7353
= 5340 7431
imp 7432 89
all 7433
imp 7434 89
* 3920 471
s 7436
= 7392 7437
imp 7438 89
all 7439
imp 7440 89
* 7437 5
= 7392 7442
imp 7443 89
all 7444
imp 7445 89
imp 7441 7446
= 5260 17
imp 7448 89
all 7449
imp 7450 89
= 5260 69
imp 7452 89
all 7453
imp 7454 89
imp 7451 7455
all 7456
* 193 615
s 7458
spec 358 7459 1074
spec 7457 5004 7460
spec 7447 7397 7461
= 7 471
imp 7463 89
all 7464
imp 7465 89
= 7367 7437
imp 7467 89
all 7468
imp 7469 89
imp 5337 7470
spec 7471 1 1074
spec 210 1 1074
spec 209 127 7473
spec 361 1 1074
spec 360 127 7475
mp 7351 7476 1074
mp 3005 7474 7477
mp 7430 7478 1074
mp 7466 7472 7479
mp 5344 7462 7480
mp 7435 1074 7481
intro 7482
* 3920 112
s 7484
* 7437 7485
= 7367 7486
imp 7487 89
all 7488
imp 7489 89
subst 295 1 127 1074 4498
* 909 789
s 7492
* 7493 1
= 7494 5
imp 7495 89
all 7496
imp 7497 89
* 7397 5004
= 1 7431
* 5310 1
* 1 5310
= 7501 7502
spec 66 5004 1074
spec 7503 7397 7504
refl 7398
law 7506
subst 7500 7398 7499 7505 7507
* 2804 1
= 7509 7353
imp 7510 89
all 7511
imp 7512 89
= 7494 7485
imp 7514 89
all 7515
imp 7516 89
* 7485 5
= 7494 7518
imp 7519 89
all 7520
imp 7521 89
imp 7517 7522
* 1619 822
s 7524
* 7525 1
= 7526 17
imp 7527 89
all 7528
imp 7529 89
= 7526 69
imp 7531 89
all 7532
imp 7533 89
imp 7530 7534
all 7535
spec 358 2775 1074
spec 7536 7397 7537
spec 7523 5004 7538
* 2775 17
= 7540 7397
spec 7511 17 1074
mp 7541 7542 1074
intro 7543
mp 7513 7539 7544
subst 7498 7499 7398 7508 7545
subst 7490 127 1 7491 7546
mp 7435 1074 7547
intro 7548
mp 7430 7483 7549
intro 7550
dne 7551
subst 7396 7398 7402 7428 7552
intro 7553
gen 7554
mp 7388 7391 7555
intro 7556
mp 7378 1074 7557
intro 7558
gen 7559
mp 7275 1074 7560
intro 7561
dne 7562
mp 7362 1074 7563
intro 7564
gen 7565
mp 7278 7347 7566
intro 7567
dne 7568
mp 7271 1074 7569
intro 7570
gen 7571
mp 7189 7256 7572
intro 7573
dne 7574
intro 7575
intro 7576
gen 7577
mp 7204 7252 7578
mp 7192 7196 7579
intro 7580
intro 7581
gen 7582
gen 7583
mp 546 7185 7584
intro 7585
s 148
* 17 7587
+ 7588 5
* 112 7589
s 7590
= 7591 1
* 5 227
* 1 7593
* 1 17
+ 7595 6259
+ 7594 7596
+ 51 7597
s 455
* 7599 7587
= 1 7600
= 7600 1
+ 51 6259
+ 51 7595
* 7603 7604
+ 51 6238
+ 51 1464
* 7606 7607
= 7608 1
+ 7594 6259
+ 7604 7610
* 5 6240
+ 7612 6238
+ 7607 7613
= 7614 1
+ 7595 7610
+ 51 7616
+ 1464 7613
+ 51 7618
= 7619 325
+ 7612 1
+ 1464 7621
+ 1464 1
+ 7612 7623
= 7622 7624
+ 1788 8
+ 1788 1
+ 5 7627
= 7626 7628
all 7629
spec 34 7595 1074
spec 7630 7594 7631
spec 7625 6259 7632
refl 7617
law 7634
subst 7620 7616 7597 7633 7635
+ 7607 1
+ 51 7623
= 7637 7638
+ 5765 1
= 7640 7090
all 7641
spec 23 51 1074
spec 7642 7595 7643
spec 7639 7610 7644
subst 7615 7617 7598 7636 7645
* 51 7604
* 6259 7604
+ 7647 7648
* 51 7607
* 6238 7607
+ 7650 7651
= 7652 1
+ 7604 7648
+ 7607 7651
= 7655 7637
= 7651 1
+ 6259 7594
+ 6238 1
+ 1 6238
= 7659 7660
spec 15 6259 1074
spec 7661 7594 7662
* 6259 7595
+ 6553 7664
* 6238 51
* 6238 1464
+ 7666 7667
= 7668 1
+ 6259 7664
+ 6238 7667
= 7671 7659
= 7667 1
* 1 227
* 5 7674
* 5 1030
* 17 7676
= 7677 1
* 64 227
spec 6562 227 6563
* 59 227
* 69 1030
* 1 1030
= 7682 7683
= 70 7595
spec 66 5 1074
spec 7685 1 7686
refl 7681
law 7688
subst 7684 59 64 7687 7689
= 1 7682
* 148 1
* 112 59
= 7692 7693
all 7694
spec 86 5 1074
spec 7695 1 7696
spec 84 227 7697
subst 7691 7681 7675 7698 7689
subst 7678 7681 7679 7690 7699
subst 7678 7679 7594 7680 7700
* 17 7595
* 5 7702
* 112 1464
* 17 7704
= 7705 70
= 7704 1
* 7595 17
* 1464 1
* 5 347
= 7709 7710
spec 85 17 6106
spec 7711 17 7712
* 70 17
* 148 112
= 7715 6748
= 347 6748
spec 66 17 1074
spec 7717 1 7718
refl 7714
law 7720
subst 7716 70 7595 7719 7721
= 1 7715
spec 6492 1 6493
spec 7694 17 7724
subst 7723 7714 7702 7725 7721
subst 7707 7714 7708 7722 7726
subst 7707 7708 7674 7713 7727
refl 7703
law 7729
subst 7706 7702 7674 7728 7730
* 17 347
= 6580 7732
spec 7695 17 7696
spec 7733 7595 7734
subst 7673 7703 7675 7731 7735
subst 7673 7675 7594 7701 7736
refl 7670
law 7738
subst 7672 7664 7594 7737 7739
+ 1 7667
= 7668 7741
spec 53 6259 1074
refl 7665
law 7744
subst 7742 6553 6259 7743 7745
subst 7669 7670 7658 7740 7746
* 6238 325
+ 7666 6580
= 7748 7749
* 1294 8
* 1294 5
+ 7752 6486
= 7751 7753
all 7754
spec 74 6259 1074
spec 7755 51 7756
spec 7750 7595 7757
subst 7657 7665 7658 7747 7758
subst 7657 7658 7610 7663 7759
refl 7654
law 7761
subst 7656 7648 7610 7760 7762
+ 1 7651
= 7652 7764
= 7650 1
* 51 7595
+ 1434 7767
* 51 1464
+ 1434 7769
= 7770 1
+ 51 7767
+ 51 7769
= 7773 325
spec 56 7595 1074
refl 7772
law 7776
subst 7774 7767 7595 7775 7777
+ 1 7769
= 7770 7779
refl 7768
law 7781
subst 7780 1434 51 1517 7782
subst 7771 7772 7604 7778 7783
* 51 325
+ 1434 55
= 7785 7786
spec 7059 51 7060
spec 7787 7595 7788
subst 7766 7768 7604 7784 7789
refl 7649
law 7791
subst 7765 7647 7604 7790 7792
subst 7653 7654 7611 7763 7793
* 7606 1
+ 55 6580
= 7795 7796
spec 5769 6259 5770
spec 7797 7604 7798
subst 7609 7649 7611 7794 7799
subst 7609 7611 7598 7646 7800
* 7603 505
* 7606 7587
= 7803 7795
= 7587 1
+ 7595 51
+ 1 1464
= 7623 7807
spec 15 7595 1074
spec 7808 51 7809
s 7595
+ 1464 51
= 1 7812
= 7812 1
+ 7595 0
s 7815
+ 1464 0
s 7817
= 7818 193
add0 7595
law 7820
refl 7816
law 7822
subst 7819 7815 7595 7821 7823
addS 7595 0
law 7825
subst 7814 7816 7811 7824 7826
refl 7806
law 7828
subst 7813 7806 7811 7827 7829
= 7587 193
refl 505
law 7832
subst 7831 70 7595 7719 7833
subst 7805 7811 7806 7830 7834
subst 7805 7806 7604 7810 7835
refl 7802
law 7837
subst 7804 505 7604 7836 7838
* 1 7587
= 7600 7840
= 7599 1
+ 6259 51
spec 7661 51 7662
s 6259
+ 6238 51
= 1 7846
= 7846 1
+ 6259 0
s 7849
+ 6238 0
s 7851
= 7852 193
add0 6259
law 7854
refl 7850
law 7856
subst 7853 7849 6259 7855 7857
addS 6259 0
law 7859
subst 7848 7850 7845 7858 7860
refl 7843
law 7862
subst 7847 7843 7845 7861 7863
= 7599 193
spec 7717 5 7718
refl 510
law 7867
subst 7865 69 6259 7866 7868
subst 7842 7845 7843 7864 7869
subst 7842 7843 7603 7844 7870
refl 511
law 7872
subst 7841 510 7603 7871 7873
subst 7602 7802 7605 7839 7874
subst 7602 7605 7598 7801 7875
subst 7601 511 7598 7876 7873
+ 7597 51
+ 1464 6238
+ 7612 7879
+ 7880 51
= 7881 1
+ 51 7596
+ 7594 7883
+ 7612 325
+ 51 7621
= 7885 7886
* 17 6262
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 7594 1074
spec 7893 51 7894
spec 7887 7596 7895
+ 7596 51
+ 7594 7897
+ 7879 51
+ 7612 7899
= 7900 7621
= 7899 1
+ 7595 7603
+ 1464 325
= 7904 7638
spec 7630 51 7631
spec 7905 6259 7906
+ 7595 7843
+ 1464 7846
= 7909 7623
refl 7908
law 7911
subst 7910 7843 7603 7844 7912
+ 7879 1
+ 1464 7659
= 7914 7915
+ 1788 5
+ 7917 1
= 7918 7626
all 7919
spec 23 7595 1074
spec 7920 6259 7921
spec 7916 51 7922
subst 7902 7908 7903 7913 7923
subst 7902 7903 7883 7907 7924
refl 7898
law 7926
subst 7901 7897 7883 7925 7927
+ 7880 1
+ 7612 7914
= 7929 7930
+ 7888 5
+ 7932 1
= 7933 7889
all 7934
spec 23 7594 1074
spec 7935 7596 7936
spec 7931 51 7937
subst 7882 7898 7884 7928 7938
subst 7882 7884 7598 7896 7939
s 7597
= 1 7881
+ 7597 0
s 7943
+ 7880 0
s 7945
= 7946 193
add0 7597
law 7948
refl 7944
law 7950
subst 7947 7943 7597 7949 7951
addS 7597 0
law 7953
subst 7882 7944 7941 7952 7954
refl 7878
law 7956
subst 7942 7878 7941 7955 7957
= 7591 193
= 7590 1
* 1 6259
+ 7961 5
+ 1 7962
* 17 7963
* 5 6238
+ 7965 17
+ 5 7966
* 112 7967
= 7968 1
* 17 7962
+ 70 7970
* 112 7966
+ 148 7972
= 7973 1
+ 7595 7970
+ 1464 7972
= 7976 7623
= 7972 1
* 17 7961
+ 7979 69
* 112 7965
+ 7981 455
= 7982 1
+ 7594 69
+ 7612 455
= 7985 7621
refl 7984
law 7987
subst 7986 69 6259 7866 7988
+ 1 455
= 7982 7990
= 7981 1
* 17 6259
* 1 7993
* 5 6947
= 7995 59
= 6947 1
* 6259 17
spec 7733 17 7734
* 69 17
= 6953 6748
refl 8000
law 8002
subst 8001 69 6259 7866 8003
= 1 6953
* 455 1
* 112 70
= 8006 8007
spec 6492 5 6493
spec 8008 17 8009
subst 8005 8000 7993 8010 8003
subst 7997 8000 7998 8004 8011
subst 7997 7998 7593 7999 8012
refl 7994
law 8014
subst 7996 7993 7593 8013 8015
* 7595 6259
spec 7711 6259 7712
* 70 6259
* 148 6238
= 8020 6239
refl 8019
law 8022
subst 8021 70 7595 7719 8023
= 1 8020
spec 7694 6259 7724
subst 8025 8019 7979 8026 8023
subst 7992 8019 8017 8024 8027
subst 7992 8017 7994 8018 8028
subst 7992 7994 7594 8016 8029
refl 7980
law 8031
subst 7991 7979 7594 8030 8032
subst 7983 7984 7610 7989 8033
+ 7965 1
* 112 8035
+ 7981 347
= 8036 8037
spec 6459 7961 6460
spec 8038 5 8039
subst 7978 7980 7610 8034 8040
refl 7975
law 8042
subst 7977 7970 7610 8041 8043
+ 1 7972
= 7973 8045
refl 7971
law 8047
subst 8046 70 7595 7719 8048
subst 7974 7975 7616 8044 8049
spec 6459 1 6460
spec 5614 7962 8051
subst 7969 7971 7616 8050 8052
subst 7969 7616 7597 7633 8053
= 7590 347
= 7589 1
+ 7962 1
+ 7966 5
= 8058 1
+ 7961 13
+ 7965 8
+ 5 8035
= 8061 8062
* 17 1294
+ 8064 8
+ 8064 1
+ 5 8066
= 8065 8067
all 8068
spec 34 7961 1074
spec 8069 1 8070
spec 8063 5 8071
+ 7961 8
+ 7965 18
= 8074 8035
refl 8073
law 8076
subst 8075 8 13 5813 8077
+ 7966 1
+ 7965 25
= 8079 8080
+ 8064 5
+ 8082 1
= 8083 8065
all 8084
spec 23 7961 1074
spec 8085 5 8086
spec 8081 1 8087
subst 8059 8073 8060 8078 8088
subst 8059 8060 7963 8072 8089
= 7589 13
= 7588 1
* 5 7604
* 17 7607
= 8094 1
+ 5 7961
spec 4914 7961 4915
* 5 7595
+ 5598 8098
* 17 1464
+ 5601 8100
= 8101 1
+ 5 8098
+ 17 8100
= 8104 25
= 8100 1
* 64 17
spec 6562 17 6563
* 59 17
* 69 112
= 8110 6748
refl 8109
law 8112
subst 8111 59 64 7687 8113
= 1 8110
spec 84 17 7697
subst 8115 8109 8098 8116 8113
subst 8106 8109 8107 8114 8117
subst 8106 8107 7961 8108 8118
refl 8103
law 8120
subst 8105 8098 7961 8119 8121
+ 1 8100
= 8101 8123
refl 8099
law 8125
subst 8124 5598 5 5624 8126
subst 8102 8103 8096 8122 8127
spec 5631 7595 5632
subst 8095 8099 8096 8128 8129
subst 8095 8096 7962 8097 8130
= 7588 70
refl 506
law 8133
subst 8132 505 7604 7836 8134
subst 8092 8093 7962 8131 8135
refl 507
law 8137
subst 8091 506 7962 8136 8138
subst 8056 8057 7963 8090 8139
refl 508
law 8141
subst 8055 507 7963 8140 8142
subst 7960 7964 7597 8054 8143
refl 509
law 8145
subst 7959 508 7597 8144 8146
subst 7592 7941 7878 7958 8147
subst 7592 7878 7598 7940 8148
subst 7592 7598 511 7877 8149
gen 8150
gen 8151
gen 8152
mp 515 7586 8153
intro 8154
* 2106 5
* 2775 1
s 8157
= 8156 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 58 471
imp 8166 89
all 8167
spec 3613 193 1074
spec 329 1 1074
mp 329 8169 8170
= 113 127
imp 8172 89
all 8173
imp 8174 89
imp 735 186
imp 3487 8176
spec 7237 17 7238
spec 8177 112 8178
+ 193 5
= 8180 17
spec 524 5 1074
+ 6 17
= 8183 1
+ 51 13
+ 168 5
= 1 8186
= 8186 1
+ 51 17
+ 8189 5
= 8190 1
+ 51 18
= 8192 325
refl 7090
law 8194
subst 8193 8 13 5813 8195
+ 8189 1
+ 51 25
= 8197 8198
spec 7642 5 7643
spec 8199 1 8200
subst 8191 7090 8185 8196 8201
= 8186 13
= 168 1
spec 4914 51 4915
= 1 309
= 309 1
+ 5 0
s 8208
+ 17 0
s 8210
= 8211 193
add0 5
law 8213
refl 8209
law 8215
subst 8212 8208 5 8214 8216
addS 5 0
law 8218
subst 8207 8209 6 8217 8219
refl 1235
law 8221
subst 8206 1235 6 8220 8222
subst 8204 1235 5765 8205 8223
refl 7
law 8225
subst 8203 6 5765 8224 8226
subst 8188 7640 8185 8202 8227
subst 8187 7 8185 8228 8226
+ 325 5
spec 7642 1 7643
spec 7641 5 8231
= 8183 42
= 6 1
spec 15 1 1074
spec 14 51 8235
= 1 1235
= 1235 1
s 1526
= 8209 193
add0 1
law 8241
refl 8239
law 8243
subst 8240 1526 1 8242 8244
addS 1 0
law 8246
subst 8238 8239 193 8245 8247
refl 1544
law 8249
subst 8237 1544 193 8248 8250
subst 8234 1544 325 8236 8251
refl 8180
law 8253
subst 8233 193 325 8252 8254
subst 8184 8230 8185 8232 8255
subst 8184 8185 7 8229 8256
subst 8184 7 17 1074 8257
mp 8181 8182 8258
intro 8259
mp 526 8179 8260
mp 8175 8261 1074
mp 4936 8171 8262
* 3767 5
s 7509
= 8264 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
* 2106 1
* 2105 2105
* 2105 8274
s 8275
= 8273 8276
imp 8277 89
all 8278
= 325 2105
imp 8280 89
all 8281
imp 8282 89
spec 453 483 1074
= 325 668
imp 8285 89
all 8286
imp 8287 89
imp 338 8288
imp 5114 8289
spec 345 168 1074
spec 8290 471 8291
mp 5110 8292 5145
mp 3660 8293 1074
mp 8283 8284 8294
* 663 789
s 8296
* 8297 5
s 7494
= 8298 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
* 661 17
* 661 3766
* 8307 8308
+ 8309 5
* 3767 8310
= 8311 8265
imp 8312 89
all 8313
imp 8314 89
* 239 5
* 239 2105
* 8316 8317
+ 8318 1
spec 8304 8319 1074
* 2106 8319
* 2775 8318
s 8322
= 8321 8323
spec 8313 8318 1074
= 8311 1
* 2106 8318
+ 8327 8273
* 3767 8309
+ 8329 8264
= 8330 1
+ 8327 8276
* 3766 3766
* 3766 8333
s 8334
+ 8329 8335
= 8336 1
* 616 8318
s 8338
+ 8327 8339
* 2688 8309
s 8341
+ 8329 8342
= 8343 1
+ 2106 616
* 8345 8318
s 8346
+ 3767 2688
* 8348 8309
s 8349
* 1 8309
s 8351
= 8350 8352
= 1 2804
= 2804 1
+ 239 168
* 8356 615
s 8357
+ 661 239
* 8359 622
s 8360
= 8361 1
+ 2105 616
s 8363
= 1 8348
+ 3767 1
+ 3766 1
s 8367
= 8366 8368
spec 11 2105 1074
spec 8369 616 8370
refl 8345
law 8372
subst 8365 8345 8364 8371 8373
= 8361 193
* 8359 1
+ 671 396
= 8376 8377
+ 663 5
* 8379 1
+ 4372 59
= 8380 8381
all 8382
spec 80 239 1074
spec 8383 168 8384
spec 8378 615 8385
refl 8358
law 8387
subst 8375 8357 8363 8386 8388
subst 8362 8364 8345 8374 8389
* 1 622
s 8391
= 2804 8392
+ 239 17
s 8394
= 1 8359
addS 239 17
law 8397
refl 8356
law 8399
subst 8396 8356 8395 8398 8400
= 663 193
+ 661 112
= 1 8403
refl 8394
law 8405
subst 8404 8394 127 1074 8406
refl 661
law 8408
subst 8402 127 8394 8407 8409
subst 5777 8395 8356 8401 8410
refl 2775
law 8412
subst 8393 661 8356 8411 8413
subst 8355 8358 8345 8390 8414
subst 8354 2775 8345 8415 8413
refl 8347
law 8417
subst 8353 8345 2775 8416 8418
+ 8327 8338
s 8420
+ 8329 8341
s 8422
= 8423 193
= 1 8349
* 8348 1
* 3767 1
* 2688 1
+ 8427 8428
= 8426 8429
+ 8297 5
* 8431 1
* 8297 1
+ 8433 59
= 8432 8434
all 8435
spec 80 2106 1074
spec 8436 616 8437
spec 8430 8318 8438
refl 8346
law 8440
subst 8425 8346 8420 8439 8441
refl 8421
law 8443
subst 8424 8420 8346 8442 8444
addS 8327 8338
law 8446
subst 8344 8421 8347 8445 8447
subst 8344 8347 8323 8419 8448
+ 8329 193
= 8336 8450
= 1 8341
= 8341 1
* 168 8316
* 615 8317
* 8454 8455
* 622 8308
* 1 8457
= 8458 8334
* 239 8307
= 1 8460
= 8460 1
* 168 5
* 239 8463
* 239 17
* 661 8465
= 8466 671
refl 8464
law 8468
subst 8467 8463 615 1074 8469
+ 7965 1464
+ 6259 8471
+ 5 8472
= 1 8466
= 8466 1
+ 5 6259
* 6400 8476
* 5746 6242
= 8478 1
+ 8476 8471
+ 6242 1
+ 17 7659
= 8481 8482
spec 5504 6259 5505
spec 8483 8471 8484
* 51 8476
* 112 8476
+ 8486 8487
* 51 6242
* 127 6242
+ 8489 8490
= 8491 1
+ 8476 8487
+ 6242 8490
= 8494 8481
= 8490 1
+ 1464 7965
+ 1 1788
= 7627 8498
spec 15 1464 1074
spec 8499 7965 8500
* 112 6259
+ 148 8502
* 127 6238
+ 146 8504
= 8505 1
+ 1464 8502
+ 1788 8504
= 8508 7627
= 8504 1
* 5 455
* 17 6232
= 8512 70
refl 8511
law 8514
subst 8513 455 6238 6653 8515
* 1464 17
* 1788 1
* 17 6109
= 8518 8519
spec 7695 112 7696
spec 8520 17 8521
* 148 17
* 146 112
= 8524 6748
refl 8523
law 8526
subst 8525 148 1464 6988 8527
= 1 8524
* 146 1
* 127 70
= 8530 8531
spec 6963 5 6964
spec 8532 17 8533
subst 8529 8523 8502 8534 8527
subst 8510 8523 8517 8528 8535
subst 8510 8517 8511 8522 8536
subst 8510 8511 7965 8516 8537
refl 8507
law 8539
subst 8509 8502 7965 8538 8540
+ 1 8504
= 8505 8542
refl 8503
law 8544
subst 8543 148 1464 6988 8545
subst 8506 8507 8497 8541 8546
* 127 25
+ 146 6109
= 8548 8549
* 471 8
+ 6111 5762
= 8551 8552
all 8553
spec 74 112 1074
spec 8554 5 8555
spec 8550 6259 8556
subst 8496 8503 8497 8547 8557
subst 8496 8497 8471 8501 8558
refl 8493
law 8560
subst 8495 8487 8471 8559 8561
+ 1 8490
= 8491 8563
= 8489 1
* 51 6259
+ 859 8566
+ 1999 7034
= 8568 1
+ 5 8566
+ 17 7034
= 8571 25
spec 56 6259 1074
refl 8570
law 8574
subst 8572 8566 6259 8573 8575
+ 1 7034
= 8568 8577
refl 8567
law 8579
subst 8578 859 5 7048 8580
subst 8569 8570 8476 8576 8581
spec 7055 6259 7061
subst 8565 8567 8476 8582 8583
refl 8488
law 8585
subst 8564 8486 8476 8584 8586
subst 8492 8493 8480 8562 8587
spec 7156 8476 7157
subst 8479 8488 8480 8588 8589
subst 8479 8480 8473 8485 8590
* 6400 8463
* 5746 8465
= 8593 7154
= 8465 1
* 8189 5
* 6400 17
= 8597 1
+ 859 69
+ 1999 455
= 8600 1
+ 5 69
+ 17 455
= 8603 25
refl 8602
law 8605
subst 8604 69 6259 7866 8606
= 8600 7990
refl 8599
law 8609
subst 8608 859 5 7048 8610
subst 8601 8602 8476 8607 8611
= 7135 7138
spec 5769 17 5770
spec 8613 5 8614
subst 8598 8599 8476 8612 8615
= 8465 7595
= 239 1
spec 3290 51 3291
= 1 1066
= 1066 1
= 6612 193
add0 17
law 8623
refl 8211
law 8625
subst 8622 8210 17 8624 8626
addS 17 0
law 8628
subst 8621 8211 168 8627 8629
refl 309
law 8631
subst 8620 309 168 8630 8632
subst 8618 309 8189 8619 8633
refl 8463
law 8635
subst 8617 168 8189 8634 8636
subst 8595 8596 8476 8616 8637
refl 8592
law 8639
subst 8594 8463 8476 8638 8640
* 1 8465
= 8466 8642
subst 8643 239 6400 6625 8469
subst 8475 8592 8477 8641 8644
subst 8475 8477 8473 8591 8645
subst 8474 8464 8473 8646 8469
+ 5 1464
* 8189 8648
+ 17 1788
* 6400 8650
= 8651 1
+ 6259 7965
+ 8648 8653
+ 6238 8064
+ 8650 8655
= 8656 1
+ 1464 8653
+ 5 8658
+ 1788 8655
+ 17 8660
= 8661 25
= 8660 1
+ 6259 8497
+ 1788 8064
+ 6238 8665
= 8666 7659
refl 8664
law 8668
subst 8667 8497 8471 8501 8669
+ 1788 7659
+ 6238 7627
= 8671 8672
+ 917 8
+ 917 1
+ 5 8675
= 8674 8676
all 8677
spec 34 1464 1074
spec 8678 6259 8679
spec 8673 7965 8680
subst 8663 8664 8472 8670 8681
refl 8659
law 8683
subst 8662 8658 8472 8682 8684
+ 8650 1
+ 17 7627
= 8686 8687
spec 5504 1464 5505
spec 8688 8653 8689
subst 8657 8659 8473 8685 8690
* 51 8648
* 17 8648
+ 8692 8693
* 51 8650
* 112 8650
+ 8695 8696
= 8697 1
+ 8648 8693
+ 8650 8696
= 8700 8686
= 8696 1
+ 69 8100
* 112 1788
+ 455 8704
= 8705 1
+ 6259 8100
+ 6238 8704
= 8708 7659
= 8704 1
* 6259 112
spec 7733 112 7734
* 455 127
= 8713 6101
refl 8110
law 8715
subst 8714 69 6259 7866 8716
= 1 8713
spec 8008 112 8009
subst 8718 8110 8100 8719 8716
subst 8710 8110 8711 8717 8720
subst 8710 8711 7965 8712 8721
refl 8707
law 8723
subst 8709 8100 7965 8722 8724
+ 1 8704
= 8705 8726
refl 8703
law 8728
subst 8727 69 6259 7866 8729
subst 8706 8707 8653 8725 8730
* 112 25
+ 455 347
= 8732 8733
spec 6459 5 6460
spec 8734 1464 8735
subst 8702 8703 8653 8731 8736
refl 8699
law 8738
subst 8701 8693 8653 8737 8739
+ 1 8696
= 8697 8741
= 8695 1
+ 859 7769
* 51 1788
+ 1999 8745
= 8746 1
+ 5 7769
+ 17 8745
= 8749 25
spec 56 1464 1074
refl 8748
law 8752
subst 8750 7769 1464 8751 8753
+ 1 8745
= 8746 8755
refl 8744
law 8757
subst 8756 859 5 7048 8758
subst 8747 8748 8648 8754 8759
spec 7055 1464 7061
subst 8743 8744 8648 8760 8761
refl 8694
law 8763
subst 8742 8692 8648 8762 8764
subst 8698 8699 8654 8740 8765
spec 8613 8648 8614
subst 8652 8694 8654 8766 8767
subst 8652 8654 8473 8691 8768
* 8189 8316
* 6400 8307
= 8771 7135
= 8307 1
* 6400 5
* 5746 17
= 8775 1
+ 859 148
+ 1999 146
= 8778 1
+ 5 148
+ 17 146
= 8781 25
refl 8780
law 8783
subst 8782 148 1464 6988 8784
+ 1 146
= 8778 8786
refl 8777
law 8788
subst 8787 859 5 7048 8789
subst 8779 8780 8648 8785 8790
spec 7156 5 7157
subst 8776 8777 8648 8791 8792
= 8307 7595
refl 8316
law 8795
subst 8794 239 6400 6625 8796
subst 8773 8774 8648 8793 8797
refl 8770
law 8799
subst 8772 8316 8648 8798 8800
* 1 8307
= 8460 8802
refl 8454
law 8804
subst 8803 168 8189 8634 8805
subst 8462 8770 8649 8801 8806
subst 8462 8649 8473 8769 8807
subst 8462 8473 8464 8647 8808
subst 8462 8464 2105 8470 8809
subst 8461 8454 2105 8810 8805
* 3766 1
= 8812 8334
= 1 8457
= 8457 1
* 615 239
* 8816 2105
* 622 661
* 8818 3766
* 1 3766
= 8819 8820
* 622 1
= 8822 8391
spec 66 615 1074
spec 8823 239 8824
refl 8817
law 8826
subst 8821 8816 2105 8825 8827
= 1 8819
* 8818 1
* 622 671
= 8830 8831
* 789 5
* 8833 1
* 789 59
= 8834 8835
all 8836
spec 86 615 1074
spec 8837 239 8838
spec 8832 2105 8839
subst 8829 8817 8455 8840 8827
subst 8815 8817 8274 8828 8841
refl 8455
law 8843
subst 8814 8455 8274 8842 8844
refl 8275
law 8846
subst 8813 8274 8455 8845 8847
subst 8459 2105 8454 8811 8848
* 8307 1
* 2688 8850
* 8460 8822
= 8851 8852
* 2734 59
* 789 1
* 668 8855
= 8854 8856
all 8857
* 4368 59
* 2959 70
= 8859 8860
all 8861
all 8862
spec 461 168 1074
spec 8863 615 8864
spec 8858 8316 8865
spec 8853 8317 8866
subst 8453 8456 8275 8849 8867
refl 8338
law 8869
subst 8452 8338 8275 8868 8870
refl 8332
law 8872
subst 8451 8275 8338 8871 8873
subst 8337 8340 8323 8449 8874
+ 8329 1
= 8330 8876
refl 8328
law 8878
subst 8877 8273 8276 1074 8879
subst 8331 8332 8323 8875 8880
+ 8309 1
* 3767 8882
+ 8329 8427
= 8883 8884
* 8297 8
+ 8298 8433
= 8886 8887
all 8888
spec 74 2106 1074
spec 8889 8318 8890
spec 8885 1 8891
subst 8326 8328 8323 8881 8892
mp 8324 8325 8893
intro 8894
mp 8315 8320 8895
intro 8896
mp 8306 1074 8897
intro 8898
gen 8899
mp 8279 8295 8900
intro 8901
dne 8902
mp 8272 1074 8903
intro 8904
gen 8905
mp 8168 8263 8906
intro 8907
dne 8908
mp 8165 1074 8909
intro 8910
gen 8911
mp 218 1074 8912
intro 8913
dne 8914
intro 8915
intro 8916
intro 8917
intro 8918
gen 8919
gen 8920
gen 8921
gen 8922
mp 504 8155 8923
intro 8924
* 6232 69
= 8926 1
* 112 83
* 112 69
* 127 8929
= 8930 1
* 112 6561
* 146 148
= 1 8933
spec 8532 70 8533
refl 457
law 8936
subst 8934 457 8932 8935 8937
= 8930 6109
= 8929 1
* 17 148
= 1 8941
= 8941 1
= 8941 70
refl 6561
law 8945
subst 8944 70 7595 7719 8946
subst 8943 8098 7961 8119 8947
subst 8942 6561 7961 8948 8946
* 17 64
= 8502 1
* 1 69
= 8511 59
refl 8952
law 8954
subst 8953 69 6259 7866 8955
* 7595 5
spec 7711 5 7712
* 70 5
= 8523 7595
refl 8959
law 8961
subst 8960 70 7595 7719 8962
= 1 8523
spec 7694 5 7724
subst 8964 8959 8950 8965 8962
subst 8951 8959 8957 8963 8966
subst 8951 8957 8952 8958 8967
subst 8951 8952 7961 8956 8968
= 8929 347
refl 83
law 8971
subst 8970 59 64 7687 8972
subst 8940 8950 7961 8969 8973
subst 8940 7961 6561 8949 8974
refl 8928
law 8976
subst 8939 83 6561 8975 8977
subst 8931 8932 457 8938 8978
spec 6962 59 6965
subst 8927 8928 457 8979 8980
gen 8981
gen 8982
gen 8983
gen 8984
mp 462 8925 8985
intro 8986
spec 445 1 1074
mp 338 8988 1074
* 168 1
* 17 227
s 8991
= 8990 8992
imp 8993 89
all 8994
imp 8995 89
s 59
* 6 8997
= 8998 448
spec 8994 8997 1074
s 64
* 193 9001
* 1 315
s 9003
= 9002 9004
subst 1252 5 193 1074 2377
* 6 5
s 9007
* 2360 9008
= 9009 1
+ 315 9003
+ 315 9011
+ 315 9012
+ 1 9013
+ 1 9014
+ 1 9015
+ 51 9016
+ 51 9017
* 193 193
* 193 9019
s 9020
* 6 241
s 9022
= 1 9023
= 9023 1
+ 9017 51
+ 233 447
+ 233 9027
+ 233 9028
+ 5 9029
+ 5 9030
+ 5 9031
+ 51 9032
+ 9033 51
= 9034 1
+ 9016 51
+ 51 9036
+ 9032 51
+ 51 9038
= 9039 325
= 9038 1
+ 51 9015
+ 1 9042
spec 7091 9015 7093
+ 9015 51
+ 1 9045
+ 9031 51
+ 5 9047
= 9048 8
= 9047 1
+ 51 9014
+ 1 9051
spec 7091 9014 7093
+ 9014 51
+ 1 9054
+ 9030 51
+ 5 9056
= 9057 8
= 9056 1
+ 51 9013
+ 1 9060
spec 7091 9013 7093
+ 9013 51
+ 1 9063
+ 9029 51
+ 5 9065
= 9066 8
= 9065 1
+ 51 9012
+ 315 9069
+ 233 325
+ 51 234
= 9071 9072
+ 227 8
+ 5 228
= 9074 9075
all 9076
spec 34 315 1074
spec 9077 51 9078
spec 9073 9012 9079
+ 9012 51
+ 315 9081
+ 9028 51
+ 233 9083
= 9084 234
= 9083 1
+ 51 9011
+ 315 9087
spec 9073 9011 9079
+ 9011 51
+ 315 9090
+ 9027 51
+ 233 9092
= 9093 234
= 9092 1
+ 51 9003
+ 315 9096
spec 9073 9003 9079
+ 9003 51
+ 315 9099
+ 447 51
+ 233 9101
= 9102 234
+ 447 1
+ 1 447
= 9104 9105
spec 15 9003 1074
spec 9106 51 9107
refl 9100
law 9109
subst 9103 9099 9096 9108 9110
+ 9027 1
+ 233 9104
= 9112 9113
+ 227 5
+ 9115 1
= 9116 9074
all 9117
spec 23 315 1074
spec 9118 9003 9119
spec 9114 51 9120
subst 9095 9100 9097 9111 9121
subst 9095 9097 9087 9098 9122
refl 9091
law 9124
subst 9094 9090 9087 9123 9125
+ 9028 1
+ 233 9112
= 9127 9128
spec 9118 9011 9119
spec 9129 51 9130
subst 9086 9091 9088 9126 9131
subst 9086 9088 9069 9089 9132
refl 9082
law 9134
subst 9085 9081 9069 9133 9135
+ 9029 1
+ 233 9127
= 9137 9138
spec 9118 9012 9119
spec 9139 51 9140
subst 9068 9082 9070 9136 9141
subst 9068 9070 9060 9080 9142
refl 9064
law 9144
subst 9067 9063 9060 9143 9145
+ 9030 1
+ 5 9137
= 9147 9148
spec 22 9013 5547
spec 9149 51 9150
subst 9059 9064 9061 9146 9151
subst 9059 9061 9051 9062 9152
refl 9055
law 9154
subst 9058 9054 9051 9153 9155
+ 9031 1
+ 5 9147
= 9157 9158
spec 22 9014 5547
spec 9159 51 9160
subst 9050 9055 9052 9156 9161
subst 9050 9052 9042 9053 9162
refl 9046
law 9164
subst 9049 9045 9042 9163 9165
+ 9032 1
+ 5 9157
= 9167 9168
spec 22 9015 5547
spec 9169 51 9170
subst 9041 9046 9043 9166 9171
subst 9041 9043 9017 9044 9172
refl 9037
law 9174
subst 9040 9036 9017 9173 9175
+ 9033 1
+ 51 9167
= 9177 9178
spec 7642 9016 7643
spec 9179 51 9180
subst 9035 9037 9018 9176 9181
s 9017
= 1 9034
+ 9017 0
s 9185
+ 9033 0
s 9187
= 9188 193
add0 9017
law 9190
refl 9186
law 9192
subst 9189 9185 9017 9191 9193
addS 9017 0
law 9195
subst 9035 9186 9183 9194 9196
refl 9026
law 9198
subst 9184 9026 9183 9197 9199
= 9023 193
= 9022 1
+ 1 315
+ 1 9203
+ 51 9204
* 325 9205
+ 5 233
+ 5 9207
+ 51 9208
* 5765 9209
= 9210 1
+ 1 9012
+ 9205 9212
+ 5 9028
+ 9209 9214
= 9215 1
+ 9204 9212
+ 51 9217
+ 9208 9214
+ 51 9219
= 9220 325
= 9219 1
+ 9203 9212
+ 1 9223
+ 9207 9214
+ 5 9225
= 9226 8
= 9225 1
+ 315 9212
+ 1 9229
+ 233 9214
+ 5 9231
= 9232 8
+ 233 8
+ 5 234
= 9234 9235
spec 9077 1 9078
spec 9236 9012 9237
refl 9230
law 9239
subst 9233 9229 9014 9238 9240
+ 9207 1
= 9242 9235
spec 22 315 5547
spec 9243 9212 9244
subst 9228 9230 9015 9241 9245
refl 9224
law 9247
subst 9227 9223 9015 9246 9248
+ 9208 1
+ 5 9242
= 9250 9251
spec 22 9203 5547
spec 9252 9212 9253
subst 9222 9224 9016 9249 9254
refl 9218
law 9256
subst 9221 9217 9016 9255 9257
+ 9209 1
+ 51 9250
= 9259 9260
spec 7642 9204 7643
spec 9261 9212 9262
subst 9216 9218 9017 9258 9263
* 51 9205
* 1 9205
+ 9265 9266
* 51 9209
* 5 9209
+ 9268 9269
= 9270 1
+ 9205 9266
+ 9209 9269
= 9273 9259
= 9269 1
* 1 9204
+ 52 9276
* 5 9208
+ 5598 9278
= 9279 1
+ 1 9276
+ 5 9278
= 9282 8
= 9278 1
* 1 9203
+ 315 9285
* 5 9207
+ 233 9287
= 9288 234
* 5 8
+ 233 59
= 9290 9291
spec 73 1 5652
spec 9292 315 9293
refl 9286
law 9295
subst 9289 9285 9011 9294 9296
spec 9292 9203 9293
subst 9284 9286 9012 9297 9298
refl 9281
law 9300
subst 9283 9276 9012 9299 9301
+ 1 9278
= 9279 9303
refl 9277
law 9305
subst 9304 52 1 5660 9306
subst 9280 9281 9212 9302 9307
spec 5667 9204 5668
subst 9275 9277 9212 9308 9309
refl 9272
law 9311
subst 9274 9266 9212 9310 9312
+ 1 9269
= 9270 9314
= 9268 1
* 51 9204
+ 1434 9317
* 51 9208
+ 1434 9319
= 9320 1
+ 51 9317
+ 51 9319
= 9323 325
= 9319 1
* 51 9203
+ 55 9326
* 51 9207
+ 859 9328
= 9329 1
+ 1 9326
+ 5 9328
= 9332 8
= 9328 1
* 51 315
+ 55 9335
* 51 233
+ 859 9337
= 9338 1
+ 1 9335
+ 5 9337
= 9341 8
spec 56 315 1074
refl 9340
law 9344
subst 9342 9335 315 9343 9345
+ 1 9337
= 9338 9347
refl 9336
law 9349
subst 9348 55 1 1330 9350
subst 9339 9340 9203 9346 9351
spec 7059 1 7060
spec 7058 315 9353
subst 9334 9336 9203 9352 9354
refl 9331
law 9356
subst 9333 9326 9203 9355 9357
+ 1 9328
= 9329 9359
refl 9327
law 9361
subst 9360 55 1 1330 9362
subst 9330 9331 9204 9358 9363
spec 7058 9203 9353
subst 9325 9327 9204 9364 9365
refl 9322
law 9367
subst 9324 9317 9204 9366 9368
+ 1 9319
= 9320 9370
refl 9318
law 9372
subst 9371 1434 51 1517 9373
subst 9321 9322 9205 9369 9374
spec 7787 9204 7788
subst 9316 9318 9205 9375 9376
refl 9267
law 9378
subst 9315 9265 9205 9377 9379
subst 9271 9272 9213 9313 9380
spec 5769 1 5770
spec 5768 9205 9382
subst 9211 9267 9213 9381 9383
subst 9211 9213 9017 9264 9384
* 325 9019
* 5765 241
= 9387 5766
= 241 1
* 325 325
* 5765 5765
= 9391 1
+ 325 9203
spec 7641 9203 8231
* 1 325
+ 7785 9395
* 51 5765
* 5 5765
+ 9397 9398
= 9399 1
+ 325 9395
+ 5765 9398
= 9402 7640
= 9398 1
+ 52 315
+ 5598 233
+ 1 233
= 9406 9407
refl 9405
law 9409
subst 9408 52 1 5660 9410
spec 5667 1 5668
subst 9404 9405 9203 9411 9412
refl 9401
law 9414
subst 9403 9395 9203 9413 9415
+ 1 9398
= 9399 9417
= 9397 1
+ 1434 859
= 9420 1
+ 51 55
+ 51 859
= 9423 325
refl 9422
law 9425
subst 9424 55 1 1330 9426
+ 1 859
= 9420 9428
refl 7786
law 9430
subst 9429 1434 51 1517 9431
subst 9421 9422 325 9427 9432
spec 7787 1 7788
subst 9419 7786 325 9433 9434
refl 9396
law 9436
subst 9418 7785 325 9435 9437
subst 9400 9401 9393 9416 9438
spec 5768 325 9382
subst 9392 9396 9393 9439 9440
subst 9392 9393 9205 9394 9441
* 325 193
* 5765 6
= 9444 5766
refl 9443
law 9446
subst 9445 193 325 8252 9447
* 1 6
= 241 9449
refl 9019
law 9451
subst 9450 193 325 8252 9452
subst 9389 9443 9390 9448 9453
subst 9389 9390 9205 9442 9454
refl 9386
law 9456
subst 9388 9019 9205 9455 9457
* 1 241
= 9022 9459
refl 9020
law 9461
subst 9460 193 325 8252 9462
subst 9202 9386 9206 9458 9463
subst 9202 9206 9017 9385 9464
refl 9021
law 9466
subst 9201 9020 9017 9465 9467
subst 9025 9183 9026 9200 9468
subst 9025 9026 9018 9182 9469
subst 9024 9021 9018 9470 9467
+ 51 325
+ 51 9203
* 9472 9473
+ 51 5765
+ 51 9207
* 9475 9476
= 9477 1
+ 1 9212
+ 51 9479
+ 9473 9480
+ 5 9214
+ 51 9482
+ 9476 9483
= 9484 1
+ 9203 9480
+ 51 9486
+ 9207 9483
+ 51 9488
= 9489 325
= 9488 1
+ 315 9480
+ 1 9492
+ 233 9483
+ 5 9494
= 9495 8
= 9494 1
+ 315 9479
+ 51 9498
+ 233 9482
+ 51 9500
= 9501 325
= 9500 1
spec 9236 9212 9237
subst 9503 9230 9015 9241 9504
refl 9499
law 9506
subst 9502 9498 9015 9505 9507
spec 9073 9479 9079
subst 9497 9499 9042 9508 9509
refl 9493
law 9511
subst 9496 9492 9042 9510 9512
spec 9243 9480 9244
subst 9491 9493 9043 9513 9514
subst 9491 9043 9017 9044 9515
refl 9487
law 9517
subst 9490 9486 9017 9516 9518
+ 9476 1
+ 51 9242
= 9520 9521
spec 7642 9203 7643
spec 9522 9480 9523
subst 9485 9487 9018 9519 9524
* 51 9473
* 325 9473
+ 9526 9527
* 51 9476
* 5765 9476
+ 9529 9530
= 9531 1
+ 9473 9527
+ 9476 9530
= 9534 9520
= 9530 1
+ 1 9011
+ 9473 9537
+ 5 9027
+ 9476 9539
= 9540 1
+ 9203 9537
+ 51 9542
+ 9207 9539
+ 51 9544
= 9545 325
= 9544 1
+ 315 9537
+ 1 9548
+ 233 9539
+ 5 9550
= 9551 8
spec 9236 9011 9237
refl 9549
law 9554
subst 9552 9548 9212 9553 9555
spec 9243 9537 9244
subst 9547 9549 9479 9556 9557
refl 9543
law 9559
subst 9546 9542 9479 9558 9560
spec 9522 9537 9523
subst 9541 9543 9480 9561 9562
* 1 9473
+ 9526 9564
* 5 9476
+ 9529 9566
= 9567 1
+ 9473 9564
+ 9476 9566
= 9570 9520
= 9566 1
+ 52 9285
+ 5598 9287
= 9574 1
+ 1 9285
+ 5 9287
= 9577 8
refl 9576
law 9579
subst 9578 9285 9011 9294 9580
+ 1 9287
= 9574 9582
refl 9573
law 9584
subst 9583 52 1 5660 9585
subst 9575 9576 9537 9581 9586
spec 5667 9203 5668
subst 9572 9573 9537 9587 9588
refl 9569
law 9590
subst 9571 9564 9537 9589 9591
+ 1 9566
= 9567 9593
= 9529 1
+ 1434 9326
+ 1434 9328
= 9597 1
+ 51 9326
+ 51 9328
= 9600 325
refl 9599
law 9602
subst 9601 9326 9203 9355 9603
= 9597 9359
refl 9596
law 9606
subst 9605 1434 51 1517 9607
subst 9598 9599 9473 9604 9608
spec 7787 9203 7788
subst 9595 9596 9473 9609 9610
refl 9565
law 9612
subst 9594 9526 9473 9611 9613
subst 9568 9569 9538 9592 9614
spec 5768 9473 9382
subst 9536 9565 9538 9615 9616
subst 9536 9538 9480 9563 9617
refl 9533
law 9619
subst 9535 9527 9480 9618 9620
+ 1 9530
= 9531 9622
refl 9528
law 9624
subst 9623 9526 9473 9611 9625
subst 9532 9533 9481 9621 9626
* 9475 1
+ 55 5766
= 9628 9629
spec 5769 325 5770
spec 9630 9473 9631
subst 9478 9528 9481 9627 9632
subst 9478 9481 9018 9525 9633
* 193 1
s 9635
* 9472 9636
* 9475 9008
= 9638 9628
= 9008 1
+ 9203 51
+ 9207 51
= 9642 1
+ 51 315
+ 1 9644
spec 7091 315 7093
+ 315 51
+ 1 9647
+ 233 51
+ 5 9649
= 9650 8
= 234 9407
spec 15 315 1074
spec 9652 51 9653
refl 9648
law 9655
subst 9651 9647 9644 9654 9656
spec 9243 51 9244
subst 9643 9648 9645 9657 9658
subst 9643 9645 9473 9646 9659
s 9203
= 1 9642
+ 9203 0
s 9663
+ 9207 0
s 9665
= 9666 193
add0 9203
law 9668
refl 9664
law 9670
subst 9667 9663 9203 9669 9671
addS 9203 0
law 9673
subst 9643 9664 9661 9672 9674
refl 9641
law 9676
subst 9662 9641 9661 9675 9677
= 9008 193
= 9007 1
* 325 1
* 5765 5
= 9682 1
+ 55 315
+ 859 233
= 9685 9407
refl 9684
law 9687
subst 9686 55 1 1330 9688
spec 5768 1 9382
subst 9683 9684 9203 9689 9690
= 9007 64
refl 9635
law 9693
subst 9692 193 325 8252 9694
subst 9680 9681 9203 9691 9695
refl 9636
law 9697
subst 9679 9635 9203 9696 9698
subst 9640 9661 9641 9678 9699
subst 9640 9641 9473 9660 9700
refl 9637
law 9702
subst 9639 9636 9473 9701 9703
* 1 9008
= 9009 9705
s 193
= 2360 1
+ 325 51
+ 5765 51
= 9710 1
+ 51 1544
+ 51 1235
= 9713 325
refl 9712
law 9715
subst 9714 1544 325 8236 9716
spec 7641 51 8231
subst 9711 9712 9472 9717 9718
s 325
= 1 9710
+ 325 0
s 9722
+ 5765 0
s 9724
= 9725 193
add0 325
law 9727
refl 9723
law 9729
subst 9726 9722 325 9728 9730
addS 325 0
law 9732
subst 9711 9723 9720 9731 9733
refl 9709
law 9735
subst 9721 9709 9720 9734 9736
= 2360 193
refl 9707
law 9739
subst 9738 193 325 8252 9740
subst 9708 9720 9709 9737 9741
subst 9708 9709 9472 9719 9742
* 9707 9636
refl 9744
law 9745
subst 9706 9707 9472 9743 9746
subst 9010 9637 9474 9704 9747
subst 9010 9474 9018 9634 9748
subst 9010 9018 9021 9471 9749
subst 9005 193 5 9006 9750
mp 8999 9000 9751
intro 9752
mp 8996 1074 9753
intro 9754
gen 9755
mp 196 8989 9756
intro 9757
dne 9758
intro 9759
gen 9760
mp 454 8987 9761
intro 9762
spec 198 1 1074
= 0 1
imp 9765 89
imp 338 9766
spec 189 0 1074
spec 9767 1 9768
mp 338 9769 1074
subst 295 1 0 1074 4498
mp 9765 9770 9771
intro 9772
mp 192 9764 9773
intro 9774
gen 9775
mp 446 9763 9776
intro 9777
imp 424 89
all 9779
= 4161 17
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 716 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
* 193 5
spec 408 9791 1074
spec 9790 17 9792
imp 724 89
all 9794
imp 9795 89
spec 9794 1 1074
imp 4168 724
* 484 1
+ 9799 5
= 9800 615
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 1732 9805
imp 9806 89
imp 9807 1741
all 9808
= 417 622
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 415 9814
imp 9815 89
= 622 426
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 415 9821
imp 9822 89
imp 9816 9823
all 9824
all 9825
spec 437 112 1074
spec 9826 17 9827
spec 9809 5 9828
spec 9798 1 9829
mp 424 9830 1074
mp 433 9797 9831
intro 9832
mp 9796 1074 9833
intro 9834
gen 9835
mp 9780 9793 9836
intro 9837
dne 9838
gen 9839
gen 9840
gen 9841
mp 444 9778 9842
intro 9843
mp 423 1074 4307
intro 9845
dne 9846
mp 415 1074 9847
mp 421 1074 1074
intro 9849
intro 9850
mp 423 1074 9851
intro 9852
dne 9853
spec 567 1 1074
= 471 1
= 1 4320
subst 9857 417 127 1074 4331
subst 9856 417 426 4332 9858
mp 427 9855 9859
intro 9860
mp 569 1074 9861
intro 9862
gen 9863
mp 420 9854 9864
intro 9865
dne 9866
mp 430 9848 9867
intro 9868
intro 9869
gen 9870
gen 9871
gen 9872
gen 9873
mp 438 9844 9874
intro 9875
= 397 168
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 395 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 407 9886
all 9887
= 7 168
imp 9889 89
all 9890
imp 9891 89
+ 8990 5
= 9893 0
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9892 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
ind 407
+ 58 0
= 9905 0
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 329 9910
imp 9911 89
spec 9901 0 1074
mp 329 1074 8170
* 193 0
+ 9915 0
= 9916 0
spec 9907 0 1074
* 6 0
+ 9919 0
= 9920 1
mul0 193
law 9922
add0 9915
law 9924
subst 9921 9915 0 9923 9925
mp 9917 9918 9926
intro 9927
mp 9909 9914 9928
intro 9929
mp 9912 9913 9930
intro 9931
mp 9903 9904 9932
+ 671 5
= 9934 239
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 7260 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
mp 401 1074 1074
intro 9945
intro 9946
mp 403 1074 9947
intro 9948
dne 9949
+ 4372 5
= 9951 661
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 7351 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
= 6 239
imp 9962 89
= 2043 661
imp 9964 89
all 9965
imp 9966 89
+ 671 168
= 9968 239
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
spec 9959 6 1074
imp 8204 89
= 2049 5
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
imp 1580 9982
spec 210 6 1074
spec 9983 239 9984
mp 3508 9985 1074
mp 9963 9986 1074
mp 9967 1074 9987
+ 396 6
= 9989 168
spec 9970 1 1074
+ 668 168
= 9992 1
s 397
s 4354
= 9995 193
refl 9994
law 9997
subst 9996 397 17 1074 9998
addS 396 5
law 10000
subst 9993 9994 168 9999 10001
mp 9990 9991 10002
intro 10003
mp 9972 9988 10004
intro 10005
mp 9975 9976 10006
intro 10007
mp 9961 1074 10008
intro 10009
+ 671 0
= 10011 239
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 5114 10016
imp 10017 89
spec 9959 0 1074
spec 329 112 1074
mp 5114 1074 10020
* 239 193
+ 10022 0
= 10023 168
spec 10013 193 1074
+ 4803 0
= 10026 1
+ 396 239
= 4644 1
+ 64 1
+ 64 168
= 10030 10031
= 1 661
= 1 168
refl 6
law 10035
subst 10034 6 239 1074 10036
refl 239
law 10038
subst 10033 239 6 10037 10039
+ 58 6
refl 10041
law 10042
subst 10032 6 239 10040 10043
subst 10029 9989 168 10002 10044
mulS 239 1
law 10046
add0 10022
law 10048
subst 10027 10022 10028 10047 10049
subst 10027 10028 168 10045 10050
mp 10024 10025 10051
intro 10052
mp 10015 10021 10053
intro 10054
mp 10018 10019 10055
intro 10056
mp 9961 1074 10057
intro 10058
mp 9963 10010 10059
intro 10060
dne 10061
mp 9961 1074 10062
intro 10063
gen 10064
mp 400 9950 10065
intro 10066
dne 10067
intro 10068
mp 403 1074 4533
intro 10070
dne 10071
mp 395 10069 10072
mp 9944 1074 10073
intro 10074
gen 10075
mp 406 1074 10076
intro 10077
dne 10078
intro 10079
gen 10080
mp 9888 9933 10081
gen 10082
mp 409 9876 10083
intro 10084
= 8 239
imp 10086 89
all 10087
imp 10088 89
imp 10089 377
imp 338 10090
all 10091
imp 10092 381
imp 10093 89
imp 10094 89
imp 338 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 389 10100
all 10101
= 8 0
imp 10103 89
all 10104
imp 10105 89
imp 10106 377
imp 338 10107
all 10108
imp 10109 200
imp 10110 89
imp 10111 89
imp 338 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
ind 389
= 59 168
imp 10119 89
all 10120
imp 10121 89
imp 10106 10122
imp 338 10123
all 10124
imp 102 89
imp 10125 10126
imp 10127 89
imp 10128 89
imp 329 10129
imp 10130 89
spec 10115 193 1074
= 325 0
imp 10133 89
all 10134
imp 10135 89
spec 181 0 1074
imp 108 338
imp 334 10138
all 10139
spec 125 51 1074
spec 10140 1 10141
spec 10139 0 10142
mp 338 10143 1074
mp 10106 10144 1074
mp 10136 10137 10145
intro 10146
dne 10147
intro 10148
intro 10149
gen 10150
mp 10125 1074 10151
mp 102 10152 4143
intro 10153
mp 10128 9914 10154
intro 10155
mp 10131 10132 10156
intro 10157
mp 10117 10118 10158
= 8 661
imp 10160 89
all 10161
imp 10162 89
imp 10163 377
imp 338 10164
all 10165
imp 735 89
imp 10166 10167
imp 10168 89
imp 10169 89
imp 338 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
* 5 168
= 325 10176
imp 10177 89
all 10178
imp 10179 89
* 17 239
= 59 10181
imp 10182 89
all 10183
imp 10184 89
imp 10089 10185
imp 338 10186
all 10187
= 113 10176
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10188 10193
imp 10194 89
imp 10195 89
imp 10180 10196
imp 10197 89
spec 10173 9449 1074
= 325 168
imp 10200 89
all 10201
imp 10202 89
spec 345 1 1074
spec 344 6 10204
mp 338 10205 1074
spec 329 5 1074
mp 10203 10206 10207
mp 10180 1074 10208
imp 10034 89
= 70 112
imp 10211 89
all 10212
imp 10213 89
= 70 148
imp 10215 89
all 10216
imp 10217 89
imp 10214 10218
spec 358 1 1074
spec 357 5 10220
spec 10219 168 10221
imp 470 519
imp 338 10223
spec 10224 1 1074
mp 338 10225 1074
spec 360 17 7475
spec 209 168 7473
mp 10089 10228 1074
mp 10210 10229 1074
mp 395 10227 10230
mp 373 10226 10231
mp 377 10222 10232
mp 10185 1074 10233
intro 10234
= 64 10176
spec 10183 5 1074
= 7595 10181
subst 295 1 168 1074 4498
* 1 239
= 396 10240
spec 66 168 1074
spec 10241 5 10242
subst 10238 168 1 10239 10243
mp 10236 10237 10244
intro 10245
mp 10185 1074 10246
intro 10247
mp 10210 10235 10248
intro 10249
dne 10250
intro 10251
intro 10252
gen 10253
mp 10188 1074 10254
= 8 10176
imp 10256 89
all 10257
imp 10258 89
spec 3282 1 3283
spec 5055 9449 10260
mp 121 10261 1074
spec 368 1 1074
spec 367 6 10263
mp 10203 10264 10207
mp 10259 10262 10265
mp 10192 10255 10266
intro 10267
mp 10195 10209 10268
intro 10269
mp 10198 10199 10270
intro 10271
intro 10272
mp 121 1074 1074
intro 10274
intro 10275
mp 382 1074 10276
intro 10277
dne 10278
mp 121 10273 10279
intro 10280
mp 380 1074 1074
intro 10282
intro 10283
mp 382 1074 10284
intro 10285
dne 10286
mp 380 10281 10287
intro 10288
mp 383 1074 1074
intro 10290
intro 10291
mp 385 1074 10292
intro 10293
dne 10294
mp 383 10289 10295
intro 10296
mp 385 1074 3465
intro 10298
dne 10299
mp 338 10297 10300
intro 10301
mp 386 10302 1074
mp 10175 1074 10303
intro 10304
gen 10305
mp 388 1074 10306
intro 10307
dne 10308
intro 10309
gen 10310
mp 10102 10159 10311
gen 10312
mp 391 10085 10313
intro 10314
+ 5601 1
= 10316 69
imp 10317 89
all 10318
imp 10319 89
= 25 5601
imp 10321 89
all 10322
imp 10323 89
= 113 6445
imp 10325 89
all 10326
imp 10327 89
+ 6445 1
= 10329 5
imp 10330 89
all 10331
imp 10332 89
imp 10333 121
imp 10328 10334
spec 5056 5598 5057
spec 10335 59 10336
= 5 5598
imp 2338 121
spec 110 5 1074
spec 10339 5598 10340
= 1 5601
refl 5598
law 10343
subst 10342 5598 5 5624 10344
mp 10338 10341 10345
mp 10324 10337 10346
= 10329 148
imp 10348 89
all 10349
imp 10350 89
imp 338 10351
imp 7282 10352
= 147 6456
imp 10354 89
all 10355
imp 10356 89
imp 108 10357
imp 5106 10358
all 10359
= 2997 112
imp 10361 89
all 10362
imp 10363 89
* 471 17
+ 10365 1
= 10366 148
imp 10367 89
all 10368
imp 10369 89
imp 108 10370
imp 10364 10371
all 10372
all 10373
spec 157 5 1074
spec 10374 5 10375
spec 10360 51 10376
spec 10353 1 10377
mp 3500 10378 3502
mp 338 10379 1074
mp 10320 10347 10380
intro 10381
gen 10382
gen 10383
mp 369 10315 10384
intro 10385
+ 309 1
= 10387 1235
imp 10388 89
all 10389
imp 10390 89
= 6324 18
imp 10392 89
all 10393
imp 10394 89
imp 10395 5053
all 10396
spec 166 5 1074
spec 10397 1 10398
spec 164 51 10399
= 169 1235
imp 10401 89
all 10402
imp 10403 89
= 10387 168
imp 10405 89
all 10406
imp 10407 89
+ 1066 1
= 10409 239
imp 10410 89
all 10411
imp 10412 89
= 10409 5
imp 10414 89
all 10415
imp 10416 89
imp 1580 10417
imp 10413 10418
+ 1175 1
= 10420 17
imp 10421 89
all 10422
imp 10423 89
= 10420 5
imp 10425 89
all 10426
imp 10427 89
imp 108 10428
imp 10424 10429
all 10430
spec 125 1235 1074
spec 10431 6 10432
spec 10419 1544 10433
= 1235 6
imp 8207 10417
spec 110 1235 1074
spec 10436 6 10437
subst 10034 6 5765 8224 10036
subst 8207 5765 6 10439 8205
mp 10435 10438 10440
mp 10408 10434 10441
= 7 1235
imp 10443 89
all 10444
imp 10445 89
= 240 168
imp 10447 89
all 10448
imp 10449 89
imp 186 1580
imp 10450 10451
spec 1593 193 1594
spec 10452 1544 10453
mp 173 10454 1074
= 193 1544
imp 8234 186
spec 110 193 1074
spec 10457 1544 10458
subst 8237 1544 325 8236 8250
subst 8234 325 1544 10460 8252
mp 10456 10459 10461
mp 10446 10455 10462
mp 10404 10442 10463
mp 10391 10400 10464
intro 10465
gen 10466
gen 10467
mp 362 10386 10468
intro 10469
= 6109 455
imp 10471 89
all 10472
imp 10473 89
* 112 64
= 10475 69
spec 10472 64 1074
* 127 6259
= 10478 1
* 347 5
* 6456 17
= 10481 7595
refl 10480
law 10483
subst 10482 347 17 1074 10484
= 1 10481
spec 6963 1 6964
spec 6491 5 10487
subst 10486 10480 10475 10488 10484
subst 10479 10480 69 10485 10489
mp 10476 10477 10490
intro 10491
mp 10474 1074 10492
intro 10493
gen 10494
mp 350 1074 10495
intro 10496
dne 10497
intro 10498
gen 10499
gen 10500
gen 10501
mp 359 10470 10502
intro 10503
+ 1434 1
= 10505 69
imp 10506 89
all 10507
imp 10508 89
= 325 1434
imp 10510 89
all 10511
imp 10512 89
= 10505 5
imp 10514 89
all 10515
imp 10516 89
imp 10517 338
imp 10513 10518
spec 10140 1434 10141
spec 10519 59 10520
= 51 1434
= 51 1
imp 10523 338
spec 110 51 1074
spec 10524 1434 10525
= 1 1434
refl 1434
law 10528
subst 10527 1434 51 1517 10529
mp 10522 10526 10530
mp 10513 10521 10531
= 10505 148
imp 10533 89
all 10534
imp 10535 89
imp 338 10536
imp 596 10537
= 5125 6456
imp 10539 89
all 10540
imp 10541 89
imp 108 10542
imp 466 10543
all 10544
spec 5140 5 5141
spec 10545 51 10546
spec 10538 1 10547
mp 334 10548 1074
mp 338 10549 1074
mp 10509 10532 10550
intro 10551
intro 10552
gen 10553
gen 10554
mp 346 10504 10555
intro 10556
imp 97 329
spec 175 0 1074
spec 10558 1 10559
mp 97 10560 7242
gen 10561
mp 330 10557 10562
intro 10563
+ 1030 1
= 10565 17
imp 10566 89
all 10567
imp 10568 89
* 239 239
= 169 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10569 10575
imp 10576 89
= 1032 1030
imp 10578 89
all 10579
imp 10580 89
spec 181 227 1074
= 25 1030
imp 10583 89
all 10584
imp 10585 89
= 1032 17
imp 10587 89
all 10588
imp 10589 89
= 1098 112
imp 10591 89
all 10592
imp 10593 89
= 1098 5
imp 10595 89
all 10596
imp 10597 89
imp 121 10598
imp 10594 10599
s 6338
+ 10601 1
= 10602 17
imp 10603 89
all 10604
imp 10605 89
= 10602 5
imp 10607 89
all 10608
imp 10609 89
imp 108 10610
imp 10606 10611
all 10612
spec 125 286 1074
spec 10613 5 10614
spec 10600 227 10615
mp 10590 10616 1074
= 5 227
spec 10339 227 10340
= 233 315
= 233 112
= 234 127
imp 10622 89
all 10623
imp 10624 89
= 662 241
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10625 10630
imp 10631 89
imp 10632 295
imp 10621 10633
all 10634
spec 303 5 1074
spec 10635 1 10636
spec 301 17 10637
mp 316 10638 1074
mp 10577 10639 1074
subst 5417 17 1 10640 5424
refl 315
law 10642
subst 10620 1 17 10641 10643
= 1 233
subst 10645 315 5 1074 10643
subst 2338 315 227 10644 10646
mp 10618 10619 10647
mp 10586 10617 10648
mp 10581 10582 10649
intro 10650
= 10565 1031
imp 10652 89
all 10653
imp 10654 89
+ 1096 1
= 10656 1097
imp 10657 89
all 10658
imp 10659 89
= 10656 5
imp 10661 89
all 10662
imp 10663 89
imp 10598 10664
imp 10660 10665
+ 6338 1
= 10667 17
imp 10668 89
all 10669
imp 10670 89
= 10667 5
imp 10672 89
all 10673
imp 10674 89
imp 108 10675
imp 10671 10676
all 10677
spec 125 227 1074
spec 10678 286 10679
spec 10666 5 10680
spec 102 227 1074
mp 10655 10681 10682
mp 10590 10683 1074
mp 10569 1074 10684
= 1067 1
+ 17 227
+ 17 10687
+ 51 10688
= 1 10570
= 10570 1
* 8189 8189
* 6400 6400
= 10693 1
+ 8189 10687
+ 6400 1
+ 51 113
= 10696 10697
spec 7642 17 7643
spec 10698 10687 10699
* 51 8189
* 17 8189
+ 10701 10702
* 51 6400
* 112 6400
+ 10704 10705
= 10706 1
+ 8189 10702
+ 6400 10705
= 10709 10696
= 10705 1
+ 5601 227
+ 6445 1030
+ 1 1030
= 10713 10714
refl 10712
law 10716
subst 10715 5601 17 6448 10717
spec 6454 17 6461
subst 10711 10712 10687 10718 10719
refl 10708
law 10721
subst 10710 10702 10687 10720 10722
+ 1 10705
= 10706 10724
= 10704 1
+ 1434 1999
+ 1434 1961
= 10728 1
+ 51 1999
+ 51 1961
= 10731 325
spec 56 17 1074
refl 10730
law 10734
subst 10732 1999 17 10733 10735
+ 1 1961
= 10728 10737
refl 10727
law 10739
subst 10738 1434 51 1517 10740
subst 10729 10730 8189 10736 10741
spec 7787 17 7788
subst 10726 10727 8189 10742 10743
refl 10703
law 10745
subst 10725 10701 8189 10744 10746
subst 10707 10708 10695 10723 10747
spec 8613 8189 8614
subst 10694 10703 10695 10748 10749
subst 10694 10695 10689 10700 10750
* 8189 168
* 6400 239
= 10753 7135
refl 10752
law 10755
subst 10754 168 8189 8634 10756
= 10570 10240
refl 254
law 10759
subst 10758 168 8189 8634 10760
subst 10691 10752 10692 10757 10761
subst 10691 10692 10689 10751 10762
subst 10690 254 10689 10763 10760
* 8189 309
* 6400 1066
= 10766 7135
refl 10765
law 10768
subst 10767 309 8189 8619 10769
* 1 1066
= 1067 10771
refl 310
law 10773
subst 10772 309 8189 8619 10774
subst 10686 10765 10692 10770 10775
subst 10686 10692 10689 10751 10776
subst 10686 10689 254 10764 10777
subst 1580 310 254 10778 1074
mp 10574 10685 10779
intro 10780
mp 10577 10651 10781
mp 89 1074 10782
intro 10783
gen 10784
mp 318 1074 10785
intro 10786
dne 10787
intro 10788
intro 10789
intro 10790
gen 10791
gen 10792
mp 324 10564 10793
intro 10794
= 234 1030
imp 10796 89
all 10797
imp 10798 89
= 1032 241
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10799 10804
imp 10805 89
imp 10806 1252
spec 297 5 1074
spec 10807 1 10808
= 228 5
imp 10810 89
all 10811
imp 10812 89
= 7 254
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10813 10818
imp 10819 89
= 1 227
refl 233
law 10822
subst 10821 233 17 1074 10823
subst 10820 17 233 10824 1074
mp 294 10809 10825
intro 10826
intro 10827
gen 10828
gen 10829
gen 10830
mp 304 10795 10831
intro 10832
= 228 227
imp 10834 89
all 10835
imp 10836 89
= 287 254
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10837 10842
imp 10843 89
= 228 1030
imp 10845 89
all 10846
imp 10847 89
= 1032 254
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10848 10853
imp 10854 89
imp 10806 104
imp 10855 10856
= 228 1096
imp 10858 89
all 10859
imp 10860 89
= 1098 254
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10861 10866
imp 10867 89
= 234 1096
imp 10869 89
all 10870
imp 10871 89
= 1098 241
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10872 10877
imp 10878 89
imp 10879 104
imp 10868 10880
all 10881
spec 265 233 1074
spec 10882 1 10883
spec 10857 5 10884
mp 294 10885 1074
spec 280 5 1074
mp 10844 10886 10887
intro 10888
gen 10889
gen 10890
mp 298 10833 10891
intro 10892
spec 92 315 1074
mp 277 1074 10894
spec 272 1 1074
mp 272 10895 10896
intro 10897
gen 10898
mp 281 10893 10899
intro 10900
s 315
+ 1 1
+ 10902 10903
= 10904 9019
spec 270 10903 1074
+ 5 5
+ 267 10907
= 10908 1
= 1 241
subst 10910 9019 9205 9455 9452
+ 9644 10903
+ 51 233
+ 10913 10907
= 10914 1
+ 315 10903
+ 51 10916
+ 233 10907
+ 51 10918
= 10919 325
= 10918 1
+ 315 1
+ 1 10922
+ 233 5
+ 5 10924
= 10925 8
spec 9652 1 9653
refl 10923
law 10928
subst 10926 10922 9203 10927 10929
spec 9236 1 9237
subst 10921 10923 9204 10930 10931
refl 10917
law 10933
subst 10920 10916 9204 10932 10934
+ 10913 1
= 10936 9072
spec 7642 315 7643
spec 10937 10903 10938
subst 10915 10917 9205 10935 10939
+ 1 10907
= 10908 10941
= 267 1
= 1 9649
= 9649 1
+ 315 0
s 10946
+ 233 0
s 10948
= 10949 193
add0 315
law 10951
refl 10947
law 10953
subst 10950 10946 315 10952 10954
addS 315 0
law 10956
subst 10945 10947 10902 10955 10957
refl 9647
law 10959
subst 10944 9647 10902 10958 10960
subst 10943 9647 9644 9654 10961
refl 10904
law 10963
subst 10942 10902 9644 10962 10964
subst 10909 10912 9205 10940 10965
subst 10909 9205 9019 10911 10966
mp 10905 10906 10967
intro 10968
gen 10969
mp 273 10901 10970
intro 10971
= 10565 127
imp 10973 89
all 10974
imp 10975 89
imp 10632 121
imp 10976 10977
= 228 471
imp 10979 89
all 10980
imp 10981 89
= 234 471
imp 10983 89
all 10984
imp 10985 89
= 3100 241
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10986 10991
imp 10992 89
imp 10993 108
imp 10982 10994
all 10995
spec 252 17 1074
spec 10996 5 10997
spec 10978 1 10998
mp 232 1074 1074
intro 11000
intro 11001
mp 260 1074 11002
intro 11003
dne 11004
mp 232 10999 11005
mp 248 11006 1074
mp 108 4379 11007
= 228 127
imp 11009 89
all 11010
imp 11011 89
imp 10632 108
imp 11012 11013
spec 10996 1 10997
spec 11014 5 11015
mp 238 1074 1074
intro 11017
intro 11018
mp 247 1074 11019
intro 11020
dne 11021
mp 238 11016 11022
mp 261 11023 1074
mp 204 11008 11024
intro 11025
intro 11026
gen 11027
gen 11028
gen 11029
mp 266 10972 11030
intro 11031
imp 219 89
spec 225 1 1074
spec 224 5 11034
= 240 112
imp 11036 89
all 11037
imp 11038 89
spec 181 17 1074
+ 241 1
= 11041 112
imp 11042 89
all 11043
imp 11044 89
= 662 254
imp 11046 89
all 11047
imp 11048 89
+ 254 1
= 11050 5
imp 11051 89
all 11052
imp 11053 89
imp 11054 1590
imp 11049 11055
= 3100 17
imp 11057 89
all 11058
imp 11059 89
imp 108 4698
imp 11060 11061
all 11062
spec 125 168 1074
spec 11063 9019 11064
spec 11056 17 11065
mp 245 1074 1074
intro 11067
intro 11068
mp 247 1074 11069
intro 11070
dne 11071
mp 245 11066 11072
= 11041 227
imp 11074 89
all 11075
imp 11076 89
= 11050 1030
imp 11078 89
all 11079
imp 11080 89
= 10565 5
imp 11082 89
all 11083
imp 11084 89
imp 11085 11054
imp 11081 11086
+ 10570 1
= 11088 17
imp 11089 89
all 11090
imp 11091 89
= 11088 5
imp 11093 89
all 11094
imp 11095 89
imp 108 11096
imp 11092 11097
all 11098
spec 125 9019 1074
spec 11099 233 11100
spec 11087 17 11101
= 11050 148
imp 11103 89
all 11104
imp 11105 89
imp 186 11106
imp 839 11107
+ 8465 1
= 11109 6456
imp 11110 89
all 11111
imp 11112 89
imp 108 11113
imp 2891 11114
all 11115
= 662 112
imp 11117 89
all 11118
imp 11119 89
+ 8307 1
= 11121 148
imp 11122 89
all 11123
imp 11124 89
imp 108 11125
imp 11120 11126
all 11127
all 11128
spec 157 193 1074
spec 11129 5 11130
spec 11116 193 11131
spec 11108 5 11132
mp 219 11133 1074
mp 219 11134 1074
mp 11077 11102 11135
mp 232 11136 1074
mp 11045 11073 11137
mp 11039 11040 11138
intro 11139
mp 11033 11035 11140
intro 11141
intro 11142
gen 11143
gen 11144
gen 11145
mp 253 11032 11146
intro 11147
mp 186 1074 4893
intro 11149
dne 11150
intro 11151
gen 11152
gen 11153
mp 226 11148 11154
intro 11155
imp 295 89
spec 209 5 7473
imp 381 373
spec 206 5 1074
spec 11159 1 11160
mp 200 11161 1074
mp 204 11158 11162
spec 10339 1 10340
subst 295 1 5 1074 4498
mp 104 11164 11165
mp 108 1074 11166
intro 11167
mp 11157 11163 11168
intro 11169
gen 11170
gen 11171
mp 222 11156 11172
intro 11173
spec 1593 1 1594
spec 7236 5 11175
spec 2341 1 2342
mp 108 11177 1074
mp 187 11178 1074
mp 186 11176 11179
mp 204 11180 1074
mp 1567 1568 11181
intro 11182
dne 11183
intro 11184
intro 11185
gen 11186
gen 11187
mp 215 11174 11188
intro 11189
mp 192 9764 1074
spec 11118 1 1074
+ 661 5
= 11193 1
= 1 133
refl 135
law 11196
subst 11195 135 17 1074 11197
subst 5417 17 135 11198 5424
= 11193 128
+ 51 3289
+ 112 193
+ 127 6
= 1 11203
= 11203 1
+ 112 325
+ 127 5765
= 11207 1
+ 51 3087
= 11209 325
spec 6002 1 6003
refl 10697
law 11212
subst 11210 113 3289 11211 11213
+ 127 325
+ 51 128
= 11215 11216
spec 6014 51 6015
spec 11217 1 11218
subst 11208 10697 11201 11214 11219
= 11203 128
refl 11202
law 11222
subst 11221 193 325 8252 11223
subst 11205 11206 11201 11220 11224
subst 11204 11202 11201 11225 11223
+ 5746 5
= 11227 1
+ 5746 1
= 11229 11216
spec 7642 112 7643
spec 11230 1 11231
subst 11228 10697 11201 11214 11232
= 11193 13
refl 240
law 11235
subst 11234 239 6400 6625 11236
subst 11194 10696 11201 11233 11237
subst 11194 11201 11202 11226 11238
subst 11200 193 5 9006 11239
subst 11194 135 17 11199 11240
mp 7231 11192 11241
intro 11242
mp 11120 1074 11243
intro 11244
gen 11245
mp 196 11191 11246
intro 11247
dne 11248
mp 7234 1074 11249
intro 11250
= 112 1
= 112 113
= 1 6611
refl 8210
law 11255
subst 11254 8210 17 8624 11256
subst 11253 0 1 9771 11257
subst 11252 25 5 1074 11258
mp 37 1074 11259
intro 11260
dne 11261
mp 7234 1074 11262
intro 11263
mp 192 11251 11264
intro 11265
dne 11266
mp 7234 1074 11267
intro 11268
gen 11269
mp 107 1074 11270
intro 11271
dne 11272
intro 11273
intro 11274
gen 11275
gen 11276
mp 211 11190 11277
intro 11278
= 8 168
imp 11280 89
all 11281
imp 11282 89
imp 223 11283
all 11284
imp 206 11285
all 11286
imp 97 89
imp 11288 10106
all 11289
ind 206
mp 97 1074 7242
intro 11292
dne 11293
intro 11294
gen 11295
mp 11290 11291 11296
= 25 239
imp 11298 89
all 11299
imp 11300 89
spec 175 1 1074
spec 174 17 11302
imp 10167 470
spec 11304 1 1074
= 662 6
imp 11306 89
all 11307
imp 11308 89
imp 735 11309
spec 175 17 1074
spec 11310 1 11311
mp 121 11312 1074
subst 1590 193 5 9006 11313
mp 7234 1074 11314
intro 11315
mp 381 11305 11316
mp 373 11303 11317
subst 10163 193 5 9006 11318
mp 11301 1074 11319
intro 11320
gen 11321
mp 196 11191 11322
intro 11323
dne 11324
mp 11283 1074 11325
intro 11326
spec 97 6 1074
subst 10089 0 1 9771 11328
mp 11283 1074 11329
intro 11330
mp 192 11327 11331
intro 11332
dne 11333
intro 11334
gen 11335
intro 11336
gen 11337
mp 11287 11297 11338
mp 207 11279 11339
intro 11340
= 193 0
imp 11342 89
= 6 193
imp 11344 89
all 11345
imp 11346 89
imp 11343 11347
imp 198 11348
all 11349
= 0 0
imp 11351 89
= 0 193
imp 11353 89
all 11354
imp 11355 89
imp 11352 11356
ind 198
refl 0
law 11359
mp 11351 1074 11360
intro 11361
dne 11362
intro 11363
mp 11357 11358 11364
= 193 193
spec 11345 1 1074
refl 193
law 11368
mp 11366 11367 11369
intro 11370
intro 11371
intro 11372
gen 11373
mp 11350 11365 11374
mp 199 11341 11375
intro 11376
mp 186 11176 1074
spec 110 1 1074
spec 109 5 11379
subst 1252 5 1 1074 2377
mp 295 11380 11381
mp 204 11378 11382
mp 1567 1568 11383
intro 11384
intro 11385
gen 11386
gen 11387
mp 190 11377 11388
intro 11389
nz 1
law 11391
+ 5 193
= 11393 8208
+ 1 6
= 11395 1526
= 6 0
imp 11396 11397
+ 1 168
= 11399 13
= 168 5
imp 11400 11401
all 11402
spec 46 193 1074
spec 11403 0 11404
spec 11398 5 11405
+ 17 6
= 11407 1
= 1 8210
refl 8208
law 11410
subst 11409 8208 5 8214 11411
subst 8188 5 8208 11412 1074
+ 17 5765
= 11414 1
+ 17 325
= 11416 8198
spec 5855 51 5856
spec 11417 1 11418
subst 11415 7090 8185 8196 11419
= 11407 25
refl 11393
law 11422
subst 11421 193 325 8252 11423
subst 11408 7089 8185 11420 11424
subst 11408 8185 7 8229 11425
subst 11408 7 8208 11413 11426
mp 11394 11406 11427
mp 11342 11392 11428
mp 89 1074 11429
intro 11430
gen 11431
mp 179 1074 11432
intro 11433
dne 11434
intro 11435
gen 11436
mp 182 11390 11437
intro 11438
spec 10448 1 1074
+ 239 5
= 11441 193
= 1 135
refl 25
law 11444
subst 11443 25 5 1074 11445
subst 1252 5 25 11446 2377
= 11441 1
+ 51 42
s 25
s 135
= 1 11451
= 11451 1
+ 42 51
+ 5 112
+ 11455 51
= 11456 1
+ 1 8189
spec 7091 17 7093
+ 1 309
+ 5 1066
= 11461 8
refl 11460
law 11463
subst 11462 309 8189 8619 11464
+ 11455 1
= 11466 5853
spec 22 17 5547
spec 11467 51 11468
subst 11457 11460 11458 11465 11469
subst 11457 11458 11449 11459 11470
s 42
= 1 11456
+ 42 0
s 11474
+ 11455 0
s 11476
= 11477 193
add0 42
law 11479
refl 11475
law 11481
subst 11478 11474 42 11480 11482
addS 42 0
law 11484
subst 11457 11475 11472 11483 11485
refl 11454
law 11487
subst 11473 11454 11472 11486 11488
= 11451 193
spec 3290 1 3291
refl 11450
law 11492
subst 11490 25 42 11491 11493
subst 11453 11472 11454 11489 11494
subst 11453 11454 11449 11471 11495
subst 11452 11450 11449 11496 11493
+ 6400 5
= 11498 1
+ 51 135
= 11500 325
refl 8198
law 11502
subst 11501 25 42 11491 11503
spec 10698 1 10699
subst 11499 8198 11449 11504 11505
= 11441 13
refl 169
law 11508
subst 11507 168 8189 8634 11509
subst 11448 8197 11449 11506 11510
subst 11448 11449 11450 11497 11511
subst 11442 25 5 11447 11512
mp 170 11440 11513
intro 11514
mp 10450 1074 11515
intro 11516
gen 11517
mp 107 1074 11518
intro 11519
dne 11520
intro 11521
gen 11522
gen 11523
mp 176 11439 11524
intro 11525
spec 130 1 1074
+ 113 5
= 11528 18
= 6324 113
= 3087 112
imp 11530 11531
= 2929 8
= 2928 5
imp 11533 11534
all 11535
spec 40 113 1074
spec 11536 17 11537
spec 11532 5 11538
+ 3087 17
= 11540 1
+ 1 11455
+ 133 5
= 1 11543
= 11543 1
+ 17 127
+ 11546 5
= 11547 1
+ 5 3289
spec 32 112 5871
+ 17 3087
= 11551 25
refl 5853
law 11553
subst 11552 113 3289 11211 11554
+ 11546 1
+ 17 128
= 11556 11557
spec 5504 112 5505
spec 11558 1 11559
subst 11548 5853 11549 11555 11560
subst 11548 11549 11542 11550 11561
= 11543 13
spec 6002 5 6003
refl 159
law 11565
subst 11563 135 11455 11564 11566
subst 11545 11466 11542 11562 11567
subst 11544 159 11542 11568 11566
+ 3289 5
+ 5 127
+ 11571 17
= 11572 1
+ 1 135
+ 5 133
= 11575 8
refl 11574
law 11577
subst 11576 135 11455 11564 11578
+ 11571 1
= 11580 6023
spec 22 112 5547
spec 11581 5 11582
subst 11573 11574 11542 11579 11583
= 11540 42
refl 11528
law 11586
subst 11585 113 3289 11211 11587
subst 11541 11570 11542 11584 11588
subst 11541 11542 159 11569 11589
subst 11541 159 18 1074 11590
mp 11529 11539 11591
mp 114 11527 11592
intro 11593
mp 132 1074 11594
intro 11595
gen 11596
mp 162 1074 11597
intro 11598
dne 11599
intro 11600
gen 11601
gen 11602
gen 11603
mp 167 11526 11604
intro 11605
* 471 112
+ 11607 1
= 11608 146
imp 11609 89
all 11610
imp 11611 89
* 615 127
+ 11613 1
= 11614 11607
imp 11615 89
all 11616
imp 11617 89
+ 1464 6109
+ 11607 11619
= 11620 146
spec 11616 11619 1074
+ 1788 64
+ 11613 11623
= 11624 6748
= 1 5386
refl 578
law 11627
subst 11626 578 127 1074 11628
subst 4322 127 578 11629 4324
* 5386 5
+ 1788 11631
+ 11613 11632
* 5386 1
= 11633 11634
= 1 3087
refl 113
law 11637
subst 11636 113 17 1074 11638
subst 5417 17 113 11639 5424
= 11633 1
+ 1464 917
+ 5430 11642
+ 64 11643
* 578 113
* 5386 3087
= 1 11646
= 11646 1
+ 5 471
* 11649 3289
+ 17 615
* 11651 11571
= 11652 1
+ 64 1464
+ 5430 917
+ 11654 11655
+ 6259 1788
+ 1077 1643
+ 11657 11658
= 11659 1
+ 1464 11655
+ 64 11661
+ 1788 11658
+ 6259 11663
= 11664 6275
+ 1788 5474
+ 1077 7627
= 11666 11667
spec 8678 5430 8679
spec 11668 917 11669
refl 11662
law 11671
subst 11665 11661 11643 11670 11672
+ 11657 1
+ 6259 7627
= 11674 11675
spec 6391 1464 6392
spec 11676 11655 11677
subst 11660 11662 11644 11673 11678
* 5 3289
* 471 3289
+ 11680 11681
* 17 11571
* 615 11571
+ 11683 11684
= 11685 1
+ 11654 11681
+ 11657 11684
= 11688 11674
= 11684 1
+ 5762 11607
+ 6082 11613
= 11692 1
+ 5430 11607
+ 1077 11613
= 11695 5474
spec 6089 112 6090
refl 11694
law 11698
subst 11696 11607 917 11697 11699
+ 1 11613
= 11692 11701
refl 11691
law 11703
subst 11702 5762 5430 6091 11704
subst 11693 11694 11655 11700 11705
* 615 8
+ 6082 6088
= 11707 11708
* 622 8
* 622 5
+ 11711 8822
= 11710 11712
all 11713
spec 74 471 1074
spec 11714 1 11715
spec 11709 112 11716
subst 11690 11691 11655 11706 11717
refl 11687
law 11719
subst 11689 11681 11655 11718 11720
+ 1 11684
= 11685 11722
= 11683 1
+ 59 1464
+ 69 1788
= 11726 8498
refl 11725
law 11728
subst 11727 59 64 7687 11729
spec 5615 1 5616
spec 72 112 11731
subst 11724 11725 11654 11730 11732
refl 11682
law 11734
subst 11723 11680 11654 11733 11735
subst 11686 11687 11656 11721 11736
* 11651 1
+ 70 6088
= 11738 11739
* 135 1
+ 347 59
= 11741 11742
all 11743
spec 80 5 1074
spec 11744 471 11745
spec 11740 3289 11746
subst 11653 11682 11656 11737 11747
subst 11653 11656 11644 11679 11748
* 11649 113
* 11651 3087
= 11751 11738
refl 11750
law 11753
subst 11752 113 3289 11211 11754
* 1 3087
= 11646 11756
spec 5708 5 5709
refl 11645
law 11759
subst 11757 578 11649 11758 11760
subst 11648 11750 11650 11755 11761
subst 11648 11650 11644 11749 11762
subst 11647 11645 11644 11763 11760
+ 5430 1464
+ 64 11765
+ 917 11766
+ 1077 1788
+ 6259 11768
+ 1643 11769
= 11770 1
+ 917 11765
+ 64 11772
+ 1643 11768
+ 6259 11774
= 11775 6275
= 11774 1
+ 917 1464
+ 5430 11778
+ 1643 1788
+ 1077 11780
= 11781 5474
+ 1643 1
+ 1 1643
= 11783 11784
spec 15 917 1074
spec 11785 1464 11786
refl 11779
law 11788
subst 11782 11778 11642 11787 11789
+ 1643 5474
+ 1077 11783
= 11791 11792
+ 1698 8
+ 1698 1
+ 5 11795
= 11794 11796
all 11797
spec 34 917 1074
spec 11798 5430 11799
spec 11793 1464 11800
subst 11777 11779 11643 11790 11801
refl 11773
law 11803
subst 11776 11772 11643 11802 11804
+ 1643 6275
+ 6259 11783
= 11806 11807
spec 11798 64 11799
spec 11808 11765 11809
subst 11771 11773 11644 11805 11810
* 578 1
+ 1464 11812
+ 917 11813
+ 1643 11632
= 11815 11783
= 11632 1
+ 64 5430
+ 1464 11818
+ 6259 1077
+ 1788 11820
= 11821 1
+ 1464 5430
+ 64 11823
+ 1788 1077
+ 6259 11825
= 11826 6275
spec 8499 5430 8500
refl 11824
law 11829
subst 11827 11823 11765 11828 11830
+ 1788 6275
= 11832 11675
spec 8678 64 8679
spec 11833 5430 11834
subst 11822 11824 11766 11831 11835
= 11632 7627
= 11631 1
* 11649 1
* 11651 5
= 11840 1
+ 59 5762
+ 69 6082
= 11843 1
+ 64 5762
+ 6259 6082
= 11846 6275
refl 11845
law 11848
subst 11847 5762 5430 6091 11849
= 11843 6095
refl 11842
law 11852
subst 11851 59 64 7687 11853
subst 11844 11845 11818 11850 11854
spec 11740 1 11746
subst 11841 11842 11818 11855 11856
= 11631 64
refl 11812
law 11859
subst 11858 578 11649 11758 11860
subst 11838 11839 11818 11857 11861
refl 11813
law 11863
subst 11837 11812 11818 11862 11864
subst 11817 11819 11766 11836 11865
refl 11814
law 11867
subst 11816 11813 11766 11866 11868
+ 1 11632
= 11633 11870
+ 11607 11813
refl 11872
law 11873
subst 11871 11607 917 11697 11874
subst 11641 11814 11767 11869 11875
subst 11641 11767 11644 11811 11876
subst 11641 11644 11645 11764 11877
subst 11635 113 17 11640 11878
subst 11625 578 127 11630 11879
mp 11621 11622 11880
intro 11881
mp 11618 1074 11882
intro 11883
gen 11884
mp 116 1074 11885
intro 11886
dne 11887
mp 11612 1074 11888
intro 11889
gen 11890
mp 131 1074 11891
intro 11892
dne 11893
intro 11894
intro 11895
gen 11896
gen 11897
gen 11898
gen 11899
mp 158 11606 11900
intro 11901
+ 471 112
+ 11903 1
= 11904 133
imp 11905 89
all 11906
imp 11907 89
+ 615 127
+ 11909 1
= 11910 11903
imp 11911 89
all 11912
imp 11913 89
+ 11903 8
= 11915 133
spec 11912 8 1074
+ 11909 18
= 11918 3289
+ 5386 1
= 11918 11920
= 11918 1
+ 112 471
+ 5 11923
+ 1 11924
+ 578 113
+ 5386 3087
= 1 11927
= 11927 1
+ 11649 3289
+ 11651 11571
= 11931 1
+ 1 11923
+ 5 11933
spec 32 11923 5871
+ 471 3289
+ 5 11936
+ 615 11571
+ 17 11938
= 11939 25
= 11938 1
+ 1 11903
+ 5 11909
= 11943 8
spec 5708 112 5709
refl 11942
law 11946
subst 11944 11903 11923 11945 11947
+ 615 8
+ 5 3009
= 11949 11950
+ 622 8
+ 5 3024
= 11952 11953
all 11954
spec 34 471 1074
spec 11955 1 11956
spec 11951 112 11957
subst 11941 11942 11933 11948 11958
refl 11937
law 11960
subst 11940 11936 11933 11959 11961
+ 11651 1
+ 17 3009
= 11963 11964
spec 5504 471 5505
spec 11965 3289 11966
subst 11932 11937 11934 11962 11967
subst 11932 11934 11925 11935 11968
+ 11649 113
+ 11651 3087
= 11971 11963
refl 11970
law 11973
subst 11972 113 3289 11211 11974
+ 1 3087
= 11927 11976
refl 11926
law 11978
subst 11977 578 11649 11758 11979
subst 11929 11970 11930 11975 11980
subst 11929 11930 11925 11969 11981
subst 11928 11926 11925 11982 11979
+ 11923 13
+ 127 615
+ 11985 5556
= 11986 1
+ 1 11649
+ 112 11988
+ 5 11651
+ 127 11990
= 11991 1
+ 112 11649
+ 1 11993
+ 127 11651
+ 5 11995
= 11996 8
+ 127 25
= 11998 11557
spec 6014 5 6015
spec 11999 471 12000
refl 11994
law 12002
subst 11997 11993 11924 12001 12003
spec 6024 11649 6025
subst 11992 11994 11925 12004 12005
+ 471 13
+ 112 12007
+ 615 5556
+ 127 12009
= 12010 128
= 12009 1
+ 1 578
+ 5 5386
= 12014 8
refl 12013
law 12016
subst 12015 578 11649 11758 12017
spec 11951 5 11957
subst 12012 12013 11988 12018 12019
refl 12008
law 12021
subst 12011 12007 11988 12020 12022
+ 11985 1
+ 127 3009
= 12024 12025
+ 578 1
= 12027 6011
all 12028
spec 23 112 1074
spec 12029 471 12030
spec 12026 13 12031
subst 11987 12008 11989 12023 12032
subst 11987 11989 11925 12006 12033
+ 11923 8
+ 11985 18
= 12036 12024
refl 12035
law 12038
subst 12037 8 13 5813 12039
+ 1 18
= 11918 12041
refl 11915
law 12043
subst 12042 11903 11923 11945 12044
subst 11922 12035 11984 12040 12045
subst 11922 11984 11925 12034 12046
subst 11922 11925 11926 11983 12047
subst 11921 113 17 11640 12048
subst 11919 578 127 11630 12049
mp 11916 11917 12050
intro 12051
mp 11914 1074 12052
intro 12053
gen 12054
mp 116 1074 12055
intro 12056
dne 12057
mp 11908 1074 12058
intro 12059
gen 12060
mp 131 1074 12061
intro 12062
dne 12063
intro 12064
intro 12065
gen 12066
gen 12067
gen 12068
gen 12069
mp 145 11902 12070
intro 12071
= 6022 17
spec 10362 8 1074
+ 471 18
= 12075 1
= 12075 13
= 1 2928
subst 12078 3087 112 1074 3094
refl 112
law 12080
subst 7429 112 3087 12079 12081
+ 1 11571
+ 2928 5
= 1 12084
= 12084 1
+ 3286 5
= 12087 1
+ 5 4356
spec 32 127 5871
+ 17 578
= 12091 25
spec 5778 1 5779
refl 6023
law 12094
subst 12092 128 4356 12093 12095
+ 3286 1
+ 17 2997
= 12097 12098
spec 5504 127 5505
spec 12099 1 12100
subst 12088 6023 12089 12096 12101
subst 12088 12089 12083 12090 12102
= 12084 13
spec 5778 5 5779
refl 6324
law 12106
subst 12104 3087 11571 12105 12107
subst 12086 11580 12083 12103 12108
subst 12085 6324 12083 12109 12107
+ 127 13
+ 471 5556
= 12112 1
+ 5 2928
= 12114 8
refl 11976
law 12116
subst 12115 3087 11571 12105 12117
all 11951
spec 34 127 1074
spec 12119 1 12120
spec 6013 5 12121
subst 12113 11976 12083 12118 12122
= 12075 2997
refl 6022
law 12125
subst 12124 8 13 5813 12126
subst 12076 12111 12083 12123 12127
subst 12076 12083 6324 12110 12128
subst 12077 3087 112 12082 12129
subst 12076 113 17 11640 12130
mp 12073 12074 12131
intro 12132
mp 10364 1074 12133
intro 12134
gen 12135
mp 116 1074 12136
intro 12137
dne 12138
mp 5053 1074 12139
intro 12140
gen 12141
mp 116 1074 12142
intro 12143
dne 12144
intro 12145
intro 12146
gen 12147
gen 12148
gen 12149
mp 126 12072 12150
intro 12151
= 8208 1
spec 106 0 1074
= 8210 1
subst 12155 5 1 1074 8214
mp 12153 12154 12156
intro 12157
intro 12158
gen 12159
gen 12160
mp 111 12152 12161
intro 12162
= 1544 193
spec 100 51 1074
= 1 6
subst 12166 193 325 8252 11369
subst 8238 325 193 12167 8236
mp 12164 12165 12168
intro 12169
gen 12170
mp 103 12163 12171
intro 12172
spec 95 1 1074
spec 3 1 1074
mp 3 12174 12175
intro 12176
gen 12177
mp 98 12173 12178
intro 12179
= 1526 1
spec 90 0 1074
mp 12181 12182 8242
intro 12183
gen 12184
mp 93 12180 12185
intro 12186
* 69 193
* 5 193
* 17 12189
= 12188 12190
imp 84 12191
all 12192
* 59 0
* 1 0
* 5 12195
= 12194 12196
ind 84
* 69 0
= 12199 1
* 5 0
* 17 0
= 12202 70
= 1 12201
mul0 1
law 12205
refl 12195
law 12207
subst 12204 12195 0 12206 12208
refl 12201
law 12210
subst 12203 0 12195 12209 12211
= 1 12202
mul0 5
law 12214
subst 12213 12201 0 12215 12211
subst 9765 12201 12196 12212 12216
mul0 59
law 12218
subst 12200 0 12196 12217 12219
mp 12197 12198 12220
* 455 6
= 12222 1
+ 82 69
* 455 5
+ 12225 455
= 12226 1
+ 83 69
+ 8929 455
= 12229 1
+ 59 5
* 17 12231
+ 69 17
* 112 12233
= 12234 347
* 17 6
= 1 12236
mulS 5 1
law 12238
refl 12189
law 12240
subst 12237 12189 12231 12239 12241
refl 12232
law 12243
subst 12235 12231 12189 12242 12244
= 1 12234
+ 69 1
* 112 12247
+ 8929 347
= 12248 12249
spec 6459 59 6460
spec 12250 5 12251
subst 12246 12232 12228 12252 12244
subst 12230 12232 12190 12245 12253
= 12226 7990
refl 12224
law 12256
subst 12255 82 83 1074 12257
subst 12227 12228 12190 12254 12258
mulS 69 1
law 12260
subst 12223 12224 12190 12259 12261
intro 12262
gen 12263
mp 12193 12221 12264
gen 12265
gen 12266
mp 87 12187 12267
intro 12268
+ 112 17
* 12270 5
= 12271 1
* 1 18
* 5 12270
= 12274 1
+ 7595 64
+ 1464 6259
= 12277 1
+ 70 64
+ 148 6259
+ 148 1
= 12280 12281
spec 66 1 1074
spec 65 5 12283
refl 12279
law 12285
subst 12282 64 59 12284 12286
+ 1 6259
= 12277 12288
spec 65 17 12283
refl 12276
law 12291
subst 12289 7595 70 12290 12292
subst 12278 12279 77 12287 12293
* 5 113
+ 1464 59
= 12295 12296
spec 73 17 5652
spec 12297 5 12298
subst 12275 12276 77 12294 12299
* 12270 1
* 1 12270
= 12301 12302
spec 66 18 1074
spec 12303 1 12304
subst 12272 12273 77 12300 12305
gen 12306
gen 12307
gen 12308
mp 81 12269 12309
intro 12310
* 17 11393
* 17 193
+ 69 12313
= 12312 12314
imp 72 12315
all 12316
* 5 1526
+ 59 12201
= 12318 12319
ind 72
* 17 8208
= 12322 1
= 69 1
+ 59 0
+ 69 0
= 12326 12247
refl 12325
law 12328
subst 12327 0 12201 12216 12329
= 1 12326
add0 59
law 12332
subst 12331 12325 59 12333 12329
subst 12324 12325 12319 12330 12334
= 12322 70
refl 12318
law 12337
subst 12336 1526 1 8242 12338
subst 12323 59 12319 12335 12339
mp 12320 12321 12340
* 112 11407
= 12342 1
* 17 9
s 18
* 112 12345
= 12346 1
+ 68 17
* 112 18
+ 12349 112
= 12350 1
+ 71 17
+ 455 148
+ 12353 112
= 12354 1
+ 70 17
+ 69 12356
+ 148 112
+ 455 12358
+ 455 1
= 12359 12360
* 112 6
= 1 12362
mulS 17 1
law 12364
refl 12313
law 12366
subst 12363 12313 12356 12365 12367
refl 12357
law 12369
subst 12361 12356 12313 12368 12370
+ 12353 1
+ 455 12281
= 12372 12373
+ 6232 5
+ 12375 1
+ 6232 8
= 12376 12377
all 12378
spec 23 69 1074
spec 12379 70 12380
spec 12374 17 12381
subst 12355 12357 12314 12371 12382
= 12350 3289
refl 12348
law 12385
subst 12384 68 71 1074 12386
subst 12351 12352 12314 12383 12387
mulS 17 8
law 12389
subst 12347 12348 12314 12388 12390
= 12342 347
addS 5 1
law 12393
refl 12312
law 12395
subst 12392 11393 9 12394 12396
subst 12343 12344 12314 12391 12397
intro 12398
gen 12399
mp 12317 12341 12400
gen 12401
gen 12402
mp 75 12311 12403
intro 12404
= 12189 9791
imp 65 12406
all 12407
= 12195 48
ind 65
= 12201 1
* 0 5
= 1 12412
spec 49 1 1074
refl 48
law 12415
subst 12413 48 0 12414 12416
subst 12411 0 48 12417 12206
mp 12409 12410 12418
= 12236 1
= 12233 1
+ 64 5
* 6 17
= 1 12423
spec 62 1 1074
spec 61 5 12425
refl 9791
law 12427
subst 12424 9791 12422 12426 12428
= 12233 42
refl 12231
law 12431
subst 12430 59 64 1074 12432
subst 12421 12422 9791 12429 12433
subst 12420 12231 9791 12434 12239
intro 12435
gen 12436
mp 12408 12419 12437
gen 12438
mp 67 12405 12439
intro 12440
* 6 193
+ 12189 193
= 12442 12443
imp 61 12444
all 12445
+ 12195 0
= 9915 12447
ind 61
= 9919 1
+ 12201 0
= 1 12451
add0 12195
law 12453
refl 12447
law 12455
subst 12452 12447 12195 12454 12456
subst 9765 12195 12447 12457 12209
subst 12450 0 12447 12458 9923
mp 12448 12449 12459
* 168 6
= 12461 1
+ 8463 168
= 12463 1
+ 60 6
+ 69 5
+ 12466 168
= 12467 1
+ 60 5
s 12469
+ 12466 17
s 12471
= 12472 1
+ 12231 1
s 12474
+ 12233 5
s 12476
= 12477 1
+ 12231 193
+ 12233 6
= 12480 11395
refl 12479
law 12482
subst 12481 12231 12189 12242 12483
= 1 12480
addS 12231 1
law 12486
subst 12485 12479 12475 12487 12483
subst 12478 12479 12443 12484 12488
= 12472 193
+ 12466 1
+ 12247 5
= 12491 12492
+ 548 1
+ 12360 5
= 12494 12495
all 12496
spec 29 59 1074
spec 12497 1 12498
spec 12493 5 12499
refl 12470
law 12501
subst 12490 12469 12474 12500 12502
subst 12473 12475 12443 12489 12503
addS 60 5
law 12505
subst 12468 12470 12443 12504 12506
= 12463 11399
subst 12508 58 60 1074 10043
subst 12464 12465 12443 12507 12509
mulS 6 1
law 12511
subst 12462 10041 12443 12510 12512
intro 12513
gen 12514
mp 12446 12460 12515
gen 12516
mp 63 12441 12517
intro 12518
* 51 193
= 12520 193
imp 56 12521
all 12522
* 51 0
= 12524 0
ind 56
mul0 51
law 12527
mp 12525 12526 12528
* 51 6
= 12530 1
+ 55 51
+ 859 51
= 12533 1
+ 55 0
s 12535
+ 859 0
s 12537
= 12538 1
s 55
= 860 193
refl 12540
law 12542
subst 12541 55 1 1074 12543
= 12538 193
add0 55
law 12546
refl 12536
law 12548
subst 12545 12535 55 12547 12549
subst 12539 12540 193 12544 12550
addS 55 0
law 12552
subst 12534 12536 193 12551 12553
mulS 51 1
law 12555
subst 12531 12532 193 12554 12556
intro 12557
gen 12558
mp 12523 12529 12559
mp 57 12519 12560
intro 12561
= 5598 1
+ 12195 1
+ 12201 5
= 12565 1
= 12565 13
refl 12564
law 12568
subst 12567 12195 0 12206 12569
subst 12566 2 1 12175 12570
mulS 1 0
law 12572
subst 12563 12564 1 12571 12573
gen 12574
mp 54 12562 12575
intro 12576
* 0 193
= 12578 0
imp 49 12579
all 12580
* 0 0
= 12582 0
ind 49
mul0 0
law 12585
mp 12583 12584 12586
* 0 6
= 12588 1
+ 48 0
+ 12412 0
= 12591 1
add0 48
law 12593
subst 12592 48 0 1074 12594
mulS 0 1
law 12596
subst 12589 12590 0 12595 12597
intro 12598
gen 12599
mp 12581 12587 12600
mp 50 12577 12601
intro 12602
= 113 25
imp 12604 4353
= 128 8
= 127 5
imp 12606 12607
all 12608
spec 40 17 1074
spec 12609 5 12610
spec 12605 1 12611
= 135 1
= 11455 1
spec 14 5 8235
subst 12614 13 8 12615 1074
subst 12613 42 8 12616 11491
mp 36 12612 12617
intro 12618
gen 12619
gen 12620
gen 12621
mp 47 12603 12622
intro 12623
+ 17 193
= 12625 11393
imp 12626 37
imp 38 12627
all 12628
= 8208 1526
imp 12630 104
ind 38
subst 12155 1526 1 8242 1074
subst 2338 8208 1 12633 11412
intro 12634
mp 12631 12632 12635
= 11450 9
inj 25 8
law 12638
+ 112 6
= 12640 1
subst 12641 11393 9 12394 1074
= 1 12640
addS 17 1
law 12644
refl 12625
law 12646
subst 12643 12625 11450 12645 12647
subst 11453 12625 9 12642 12648
mp 12637 12639 12649
mp 36 1074 12650
intro 12651
intro 12652
gen 12653
mp 12629 12636 12654
gen 12655
gen 12656
mp 41 12624 12657
intro 12658
+ 112 18
= 12660 1
+ 12270 5
= 12662 1
+ 5556 1
+ 17 112
+ 12665 1
= 12666 6302
spec 5504 17 5505
spec 12667 1 12668
= 12662 13
spec 3290 5 3291
refl 19
law 12672
subst 12670 18 5556 12671 12673
subst 12663 12664 31 12669 12674
= 1 12662
+ 12270 1
= 12677 6301
spec 6326 5 6327
spec 12678 1 12679
subst 12676 19 20 12680 12673
subst 12661 19 31 12675 12681
gen 12682
gen 12683
gen 12684
mp 35 12659 12685
intro 12686
+ 17 13
+ 135 17
= 1 12689
spec 6326 1 6327
spec 5503 5 12691
refl 26
law 12693
subst 12690 26 12688 12692 12694
= 12660 113
refl 20
law 12697
subst 12696 8 13 5813 12698
subst 12661 12688 26 12695 12699
subst 12663 20 26 12700 12680
gen 12701
gen 12702
gen 12703
mp 30 12687 12704
intro 12705
+ 18 193
+ 17 11393
= 12707 12708
imp 21 12709
all 12710
+ 8 0
+ 5 1526
= 12712 12713
ind 21
+ 18 0
= 12716 1
= 18 25
= 1 8208
refl 1526
law 12720
subst 12719 1526 1 8242 12721
refl 8
law 12723
subst 12718 1 1526 12722 12724
add0 8
law 12726
subst 12717 8 12713 12725 12727
mp 12714 12715 12728
+ 12270 6
= 12730 1
s 19
s 12662
= 12733 1
s 20
s 12660
= 12736 1
+ 17 9
+ 112 12345
= 12739 113
= 1 11407
subst 12741 11393 9 12394 11423
refl 12738
law 12743
subst 12740 9 11393 12742 12744
= 1 12739
addS 17 8
law 12747
subst 12746 12738 12735 12748 12744
subst 12737 12738 12708 12745 12749
= 12733 193
refl 12732
law 12752
subst 12751 19 20 1074 12753
subst 12734 12735 12708 12750 12754
addS 18 1
law 12756
subst 12731 12732 12708 12755 12757
intro 12758
gen 12759
mp 12711 12729 12760
gen 12761
gen 12762
mp 24 12706 12763
intro 12764
= 11393 8180
imp 14 12766
all 12767
= 1526 2
ind 14
+ 0 5
= 1 12771
refl 2
law 12773
subst 12772 2 1 12175 12774
subst 12153 1 2 12775 8242
mp 12769 12770 12776
= 12345 1
s 13
= 1 8183
spec 11 1 1074
spec 10 5 12781
subst 12780 8180 12779 12782 8254
= 12345 193
refl 9
law 12785
subst 12784 8 13 1074 12786
subst 12778 12779 8180 12783 12787
subst 11408 9 8180 12788 12394
intro 12789
gen 12790
mp 12768 12777 12791
gen 12792
mp 16 12765 12793
intro 12794
+ 6 193
s 11393
= 12796 12797
imp 10 12798
all 12799
+ 193 0
= 12801 8239
ind 10
+ 6 0
= 12804 1
subst 11344 1 1526 12722 11369
add0 193
law 12807
subst 12805 193 8239 12806 12808
mp 12802 12803 12809
+ 168 6
= 12811 1
s 7
s 8186
= 12814 1
s 9
s 12345
= 12817 193
refl 12816
law 12819
subst 12818 9 11393 12742 12820
= 12814 193
refl 12813
law 12823
subst 12822 7 9 1074 12824
subst 12815 12816 12797 12821 12825
addS 6 1
law 12827
subst 12812 12813 12797 12826 12828
intro 12829
gen 12830
mp 12800 12810 12831
gen 12832
mp 12 12795 12833
intro 12834
+ 0 193
= 12836 193
imp 3 12837
all 12838
+ 0 0
= 12840 0
ind 3
add0 0
law 12843
mp 12841 12842 12844
+ 0 6
= 12846 1
s 2
s 12771
= 12849 193
refl 12848
law 12851
subst 12850 2 1 1074 12852
addS 0 1
law 12854
subst 12847 12848 193 12853 12855
intro 12856
gen 12857
mp 12839 12845 12858
mp 4 12835 12859"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (n0 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n0 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))) → (((∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1))) → False)) → False) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (n0 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n0 + (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))) → ((∃ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)))))))) → (n3 = n1)))) → False))))) :=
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
