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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 4 11
imp 12 7
all 13
imp 14 7
* 1 11
s 16
= 4 17
imp 18 7
all 19
imp 20 7
* 3 17
+ 22 1
= 5 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 21 28
imp 29 7
s 5
+ 31 3
v n6
= 32 33
imp 34 7
all 35
imp 36 7
s 11
+ 38 3
v n3
* 31 40
s 41
= 39 42
imp 43 7
all 44
imp 45 7
v n4
* 3 42
+ 48 11
= 47 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 46 54
imp 55 7
v n7
* 11 57
s 58
+ 59 3
s 31
* 61 40
s 62
= 60 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 58
= 47 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 56 76
imp 37 77
all 78
all 79
s 40
+ 81 3
s 47
* 83 11
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 40
= 5 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 98 7
imp 80 99
imp 100 7
imp 101 7
imp 30 102
imp 103 7
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
* 11 3
= 111 40
imp 112 7
all 113
imp 114 7
imp 110 115
all 116
imp 117 7
imp 15 118
imp 10 119
all 120
all 121"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 619 112
imp 894 89
all 895
imp 896 89
s 146
+ 898 1
= 899 148
imp 900 89
all 901
imp 902 89
imp 108 903
imp 298 904
imp 897 905
all 906
all 907
all 908
all 909
* 5 569
s 911
+ 912 1
= 913 258
imp 914 89
all 915
imp 916 89
+ 263 911
= 127 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 917 923
imp 924 89
imp 251 925
imp 236 926
all 927
all 928
= 722 219
imp 930 89
all 931
imp 932 89
+ 224 112
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 941 89
imp 929 942
imp 943 89
imp 944 89
imp 232 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
= 1 51
imp 953 954
all 955
all 956
= 722 859
imp 958 89
all 959
imp 960 89
+ 864 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 89
imp 853 970
imp 971 89
imp 972 89
imp 232 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 169 576
imp 982 89
all 983
imp 984 89
* 5 747
s 986
+ 987 1
= 988 258
imp 989 89
all 990
imp 991 89
+ 263 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 251 1000
imp 985 1001
all 1002
all 1003
* 620 5
s 1005
= 722 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1004 1020
imp 1021 89
imp 1022 89
imp 232 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
* 1 112
= 5 1032
imp 1033 89
imp 1031 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 981 1039
all 1040
all 1041
all 1042
imp 845 302
all 1044
all 1045
imp 302 1046
all 1047
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 192 108
imp 1052 1053
all 1054
all 1055
= 619 1006
imp 1057 89
all 1058
imp 1059 89
+ 1011 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1004 1069
imp 1070 89
imp 1071 89
imp 232 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1031 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 780
s 1087
+ 1088 1
= 1089 258
imp 1090 89
all 1091
imp 1092 89
+ 263 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 251 1101
imp 740 1102
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 232 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 747 569
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 252 112
s 1125
+ 1126 1
+ 569 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 747
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 846 5
s 1171
= 619 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 985 1102
all 1198
all 1199
imp 1200 1020
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1052
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 289 252
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 217 252
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 897 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 169 51
imp 1246 89
all 1247
imp 1248 89
imp 1249 272
all 1250
all 1251
* 216 5
s 1253
= 722 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 112
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1267 89
imp 1252 1268
imp 1269 89
imp 1270 89
imp 232 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
all 1279
imp 740 1001
all 1281
all 1282
imp 1283 834
imp 1284 89
imp 1285 89
imp 232 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
hyp
spec 892 5 1298
spec 1297 1 1299
= 722 112
imp 1301 89
all 1302
imp 1303 89
spec 181 17 1298
= 722 5
imp 1306 89
all 1307
imp 1308 89
= 619 17
imp 1310 89
all 1311
imp 1312 89
= 619 5
imp 1314 89
all 1315
imp 1316 89
imp 108 1317
imp 1313 1318
+ 620 1
= 1320 17
imp 1321 89
all 1322
imp 1323 89
= 1320 5
imp 1325 89
all 1326
imp 1327 89
imp 108 1328
imp 1324 1329
all 1330
spec 125 168 1298
spec 1331 1 1332
spec 1319 17 1333
imp 1249 830
all 1335
all 1336
= 1320 1254
imp 1338 89
all 1339
imp 1340 89
+ 1259 252
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1337 1350
imp 1351 89
imp 1352 89
imp 232 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
= 217 17
imp 1362 89
all 1363
imp 1364 89
= 217 112
imp 1366 89
all 1367
imp 1368 89
= 217 127
imp 1370 89
all 1371
imp 1372 89
imp 1249 1001
all 1374
all 1375
+ 846 1
= 1377 1254
imp 1378 89
all 1379
imp 1380 89
+ 1259 569
= 17 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
imp 1389 89
imp 1376 1390
imp 1391 89
imp 1392 89
imp 232 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1031 1317
imp 1401 1402
imp 1369 1403
imp 1373 1404
imp 1249 1102
all 1406
all 1407
= 619 1254
imp 1409 89
all 1410
imp 1411 89
+ 1259 127
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 232 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
= 722 1172
imp 1433 89
all 1434
imp 1435 89
+ 1177 112
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 89
imp 1170 1445
imp 1446 89
imp 1447 89
imp 232 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 186
imp 1432 1457
imp 1373 1458
imp 1236 1459
all 1460
= 217 569
imp 1462 89
all 1463
imp 1464 89
v n10
* 5 1466
s 1467
+ 1468 1
= 1469 258
imp 1470 89
all 1471
imp 1472 89
+ 263 1467
= 127 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 251 1481
imp 1249 1482
all 1483
all 1484
imp 1485 1421
imp 1486 89
imp 1487 89
imp 232 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 985 1482
all 1497
all 1498
imp 1499 1020
imp 1500 89
imp 1501 89
imp 232 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 186
imp 1496 1511
imp 1369 1512
imp 1465 1513
all 1514
all 1515
= 217 576
imp 1517 89
all 1518
imp 1519 89
v n11
* 5 1521
s 1522
+ 1523 1
= 1524 258
imp 1525 89
all 1526
imp 1527 89
+ 263 1522
= 127 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 251 1536
imp 1167 1537
all 1538
all 1539
imp 1540 1186
imp 1541 89
imp 1542 89
imp 232 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 985 1537
all 1552
all 1553
imp 1554 1020
imp 1555 89
imp 1556 89
imp 232 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 186
imp 1551 1566
imp 897 1567
imp 1520 1568
all 1569
all 1570
all 1571
spec 1244 17 1298
spec 1572 51 1573
spec 1516 5 1574
spec 1461 17 1575
spec 1405 1 1576
mp 1369 1577 1298
mp 1365 1578 1298
spec 1279 17 1298
mp 1361 1579 1580
mp 845 1581 1298
mp 1309 1334 1582
= 17 0
imp 1584 89
spec 1055 1 1298
spec 1054 17 1586
imp 1031 554
spec 1588 1 1298
mp 845 1589 1298
mp 473 1587 1590
= 0 17
= 0 1
imp 1593 89
imp 302 1594
spec 189 0 1298
spec 1595 17 1596
= 289 216
imp 1598 89
all 1599
imp 1600 89
= 217 5
imp 1602 89
all 1603
imp 1604 89
imp 1605 302
imp 1601 1606
imp 108 302
imp 298 1608
all 1609
spec 125 51 1298
spec 1610 216 1611
spec 1607 17 1612
spec 102 51 1298
mp 1601 1613 1614
mp 1369 1615 1298
mp 550 1597 1616
= 1 112
refl 17
law 1619
subst 1618 17 0 1298 1620
mp 1592 1617 1621
intro 1622
mp 1585 1591 1623
mp 337 1583 1624
mp 1304 1305 1625
mp 89 1298 1626
intro 1627
gen 1628
mp 890 1300 1629
intro 1630
dne 1631
intro 1632
intro 1633
intro 1634
gen 1635
gen 1636
intro 1637
imp 1249 926
all 1639
all 1640
imp 1641 1268
imp 1642 89
imp 1643 89
imp 232 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
spec 56 1 1298
* 112 127
s 1654
+ 1655 1
= 1656 1254
imp 1657 89
all 1658
imp 1659 89
+ 1259 1654
= 17 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1641 1669
imp 1670 89
imp 1671 89
imp 232 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 953 1680
spec 887 1 1298
spec 886 0 1682
spec 1681 51 1683
spec 287 1 1298
mp 287 1684 1685
subst 1652 55 1 1653 1686
gen 1687
mp 1280 1638 1688
intro 1689
* 17 252
+ 1691 1
= 1692 5
imp 1693 89
all 1694
imp 1695 89
= 169 1691
imp 1697 89
all 1698
imp 1699 89
* 112 569
= 722 1701
imp 1702 89
all 1703
imp 1704 89
+ 1701 1
= 1706 5
imp 1707 89
all 1708
imp 1709 89
imp 1710 1309
imp 1705 1711
all 1319
* 5 127
spec 125 6 1298
spec 1713 1714 1715
spec 1712 1 1716
* 51 17
s 1718
+ 1719 1
= 1720 1691
imp 1721 89
all 1722
imp 1723 89
= 169 1719
imp 1725 89
all 1726
imp 1727 89
* 51 112
s 1729
= 722 1730
imp 1731 89
all 1732
imp 1733 89
+ 1730 1
= 1735 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 1309
imp 1734 1740
spec 1713 219 1715
spec 1741 1714 1742
= 6 219
= 168 1
imp 1745 1309
spec 110 6 1298
spec 1746 219 1747
+ 51 5
= 1 1719
= 1719 1
+ 5 51
= 25 42
spec 15 5 1298
spec 1753 51 1754
+ 17 51
= 1 1756
= 1756 1
+ 5 0
s 1759
+ 17 0
s 1761
= 1762 193
add0 5
law 1764
refl 1760
law 1766
subst 1763 1759 5 1765 1767
addS 5 0
law 1769
subst 1758 1760 6 1768 1770
refl 1752
law 1772
subst 1757 1752 6 1771 1773
= 1719 193
spec 56 5 1298
refl 219
law 1777
subst 1775 218 5 1776 1778
subst 1751 6 1752 1774 1779
subst 1751 1752 1749 1755 1780
subst 1750 219 1749 1781 1778
subst 1745 1752 1749 1755 1774
subst 1745 1749 219 1782 1783
mp 1744 1748 1784
mp 1728 1743 1785
* 252 17
+ 1787 1
= 1788 1691
imp 1789 89
all 1790
imp 1791 89
= 1720 1787
imp 1793 89
all 1794
imp 1795 89
* 569 112
= 1735 1797
imp 1798 89
all 1799
imp 1800 89
+ 1797 1
= 1802 5
imp 1803 89
all 1804
imp 1805 89
imp 1806 1739
imp 1801 1807
* 51 127
s 1809
+ 1810 1
= 1811 17
imp 1812 89
all 1813
imp 1814 89
= 1811 5
imp 1816 89
all 1817
imp 1818 89
imp 108 1819
imp 1815 1820
all 1821
* 127 5
spec 125 219 1298
spec 1822 1823 1824
spec 1808 1714 1825
= 25 17
imp 1827 89
all 1828
imp 1829 89
* 569 5
= 1735 1831
imp 1832 89
all 1833
imp 1834 89
imp 121 1835
imp 550 1836
imp 1465 1837
* 576 5
= 1720 1839
imp 1840 89
all 1841
imp 1842 89
imp 108 1843
imp 298 1844
imp 1520 1845
all 1846
= 1720 148
imp 1848 89
all 1849
imp 1850 89
imp 108 1851
imp 298 1852
imp 1369 1853
all 1854
all 1855
spec 909 51 1298
spec 1856 127 1857
spec 1847 5 1858
spec 1838 5 1859
mp 1236 1860 1298
= 169 780
imp 1862 89
all 1863
imp 1864 89
imp 1865 1482
all 1866
all 1867
s 576
* 1869 5
s 1870
= 722 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 112
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
imp 1884 89
imp 1868 1885
imp 1886 89
imp 1887 89
imp 232 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 302
imp 740 1537
all 1898
all 1899
imp 1900 834
imp 1901 89
imp 1902 89
imp 232 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 302
all 1912
spec 1047 127 1298
spec 1607 127 1612
mp 1601 1915 1614
mp 1236 1916 1298
mp 1223 1914 1917
spec 1913 112 1918
spec 1897 5 1919
mp 1197 1920 1298
mp 298 1861 1921
spec 92 5 1298
mp 1830 1922 1923
mp 1796 1826 1924
= 1823 1714
= 1787 1
imp 1927 1806
spec 110 1823 1298
spec 1928 1714 1929
* 252 1
* 1 252
= 1931 1932
spec 66 127 1298
spec 1933 5 1934
mp 1926 1930 1935
mp 1792 1925 1936
mp 1724 1786 1937
mp 1700 1717 1938
s 747
= 169 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 1102
all 1945
all 1946
* 127 576
s 1948
+ 1949 1
s 846
* 1951 5
s 1952
= 1950 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 1948
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1947 1967
imp 1968 89
imp 1969 89
imp 232 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
= 289 569
imp 1979 89
all 1980
imp 1981 89
= 1320 127
imp 1983 89
all 1984
imp 1985 89
s 780
= 169 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 1482
all 1992
all 1993
* 252 747
s 1995
+ 1996 1
s 1869
* 1998 5
s 1999
= 1997 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 1995
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1994 2014
imp 2015 89
imp 2016 89
imp 232 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1167 1482
all 2026
all 2027
imp 2028 1445
imp 2029 89
imp 2030 89
imp 232 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 1710
imp 2025 2040
imp 1986 2041
imp 1982 2042
= 289 576
imp 2044 89
all 2045
imp 2046 89
= 1377 252
imp 2048 89
all 2049
imp 2050 89
s 1466
= 169 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 1537
all 2057
all 2058
s 1940
* 2060 5
s 2061
= 619 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 127
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2059 2076
imp 2077 89
imp 2078 89
imp 232 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1865 1537
all 2088
all 2089
imp 2090 1885
imp 2091 89
imp 2092 89
imp 232 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 108
imp 2087 2102
imp 2051 2103
imp 2047 2104
all 2105
= 289 747
imp 2107 89
all 2108
imp 2109 89
+ 1869 1
= 2111 112
imp 2112 89
all 2113
imp 2114 89
s 1521
= 169 2116
imp 2117 89
all 2118
imp 2119 89
v n12
* 5 2121
s 2122
+ 2123 1
= 2124 258
imp 2125 89
all 2126
imp 2127 89
+ 263 2122
= 127 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
imp 251 2136
imp 2120 2137
all 2138
all 2139
s 1987
* 2141 5
s 2142
= 619 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
imp 2156 89
imp 2140 2157
imp 2158 89
imp 2159 89
imp 232 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 985 2137
all 2169
all 2170
imp 2171 1020
imp 2172 89
imp 2173 89
imp 232 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 108
imp 2168 2183
imp 2115 2184
imp 2110 2185
all 2186
all 2187
= 289 780
imp 2189 89
all 2190
imp 2191 89
v n13
* 5 2193
s 2194
+ 2195 1
= 2196 258
imp 2197 89
all 2198
imp 2199 89
+ 263 2194
= 127 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 251 2208
imp 1167 2209
all 2210
all 2211
imp 2212 1186
imp 2213 89
imp 2214 89
imp 232 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 985 2209
all 2224
all 2225
imp 2226 1020
imp 2227 89
imp 2228 89
imp 232 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 108
imp 2223 2238
imp 132 2239
imp 2192 2240
all 2241
all 2242
all 2243
spec 1231 127 1298
spec 2244 356 2245
spec 2188 17 2246
spec 2106 1714 2247
spec 2043 1 2248
mp 1223 2249 1917
mp 897 2250 1298
* 112 747
s 2252
+ 2253 1
= 2254 2000
imp 2255 89
all 2256
imp 2257 89
+ 2005 2252
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1994 2267
imp 2268 89
imp 2269 89
imp 232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 1896 2278
imp 850 1537
all 2280
all 2281
* 112 780
s 2283
+ 2284 1
= 2285 859
imp 2286 89
all 2287
imp 2288 89
+ 864 2283
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 2282 2298
imp 2299 89
imp 2300 89
imp 232 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 1911 2309
all 2310
spec 887 127 1298
spec 2311 112 2312
spec 2279 5 2313
mp 1197 2314 1298
mp 1978 2251 2315
mp 1211 2316 1298
mp 1696 1939 2317
intro 2318
intro 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
gen 2326
mp 1245 1690 2327
intro 2328
= 311 5
imp 2330 89
all 2331
imp 2332 89
imp 192 121
imp 2333 2334
spec 1055 5 1298
spec 2335 1 2336
+ 252 1
= 2338 127
imp 2339 89
all 2340
imp 2341 89
= 1320 1871
imp 2343 89
all 2344
imp 2345 89
+ 1876 252
= 17 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
imp 2354 89
imp 1868 2355
imp 2356 89
imp 2357 89
imp 232 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2039 2333
imp 2366 2367
imp 2342 2368
+ 569 1
= 2370 252
imp 2371 89
all 2372
imp 2373 89
= 169 1466
imp 2375 89
all 2376
imp 2377 89
imp 2378 1537
all 2379
all 2380
* 1940 5
s 2382
= 619 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 127
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2381 2397
imp 2398 89
imp 2399 89
imp 232 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2101 1052
imp 2408 2409
imp 2374 2410
all 2411
+ 576 1
= 2413 112
imp 2414 89
all 2415
imp 2416 89
= 169 1521
imp 2418 89
all 2419
imp 2420 89
imp 2421 2137
all 2422
all 2423
* 1987 5
s 2425
= 619 2426
imp 2427 89
all 2428
imp 2429 89
* 1 2426
+ 2431 127
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2430 2437
imp 2438 89
imp 2439 89
imp 2424 2440
imp 2441 89
imp 2442 89
imp 232 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2182 1052
imp 2451 2452
imp 2417 2453
all 2454
all 2455
imp 2237 1052
imp 2223 2457
imp 132 2458
all 2459
all 2460
all 2461
spec 1218 127 1298
spec 2462 112 2463
spec 2456 17 2464
spec 2412 5 2465
spec 2369 1 2466
mp 132 2467 1298
mp 1197 2468 1298
mp 1211 2469 1298
mp 1052 2337 2470
spec 1595 1 1596
imp 2039 302
mp 1223 1914 1298
spec 1913 17 2474
spec 2473 1 2475
mp 1211 2476 1298
mp 302 2472 2477
= 1 5
refl 1
law 2480
subst 2479 1 0 1298 2481
mp 1593 2478 2482
intro 2483
mp 192 2471 2484
intro 2485
intro 2486
intro 2487
intro 2488
gen 2489
gen 2490
gen 2491
gen 2492
gen 2493
mp 1232 2329 2494
intro 2495
imp 1911 89
all 2497
imp 740 2137
all 2499
all 2500
imp 2501 834
imp 2502 89
imp 2503 89
imp 232 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
spec 892 252 1298
spec 2515 1 2516
* 127 1
= 2518 112
imp 2519 89
all 2520
imp 2521 89
= 1931 5
imp 2523 89
all 2524
imp 2525 89
imp 2090 2355
imp 2527 89
imp 2528 89
imp 232 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
s 1797
+ 2538 1
= 2539 1871
imp 2540 89
all 2541
imp 2542 89
+ 1876 1797
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 2090 2552
imp 2553 89
imp 2554 89
imp 232 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2378 2137
all 2564
all 2565
* 576 127
s 2567
+ 2568 1
= 2569 2383
imp 2570 89
all 2571
imp 2572 89
+ 2388 2567
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 2566 2582
imp 2583 89
imp 2584 89
imp 232 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 722 2383
imp 2594 89
all 2595
imp 2596 89
+ 2388 112
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2566 2606
imp 2607 89
imp 2608 89
imp 232 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 1823 1
imp 2617 2618
imp 2593 2619
imp 2421 2209
all 2621
all 2622
imp 2623 2440
imp 2624 89
imp 2625 89
imp 232 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
= 722 2426
imp 2635 89
all 2636
imp 2637 89
+ 2431 112
= 17 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2638 2644
imp 2645 89
imp 2646 89
imp 2623 2647
imp 2648 89
imp 2649 89
imp 232 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 104
imp 2634 2659
all 2660
v n14
* 5 2662
s 2663
+ 2664 1
= 2665 258
imp 2666 89
all 2667
imp 2668 89
+ 263 2663
= 127 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 251 2677
imp 985 2678
all 2679
all 2680
imp 2681 1069
imp 2682 89
imp 2683 89
imp 232 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2681 1020
imp 2693 89
imp 2694 89
imp 232 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 104
imp 2692 2704
all 2705
all 2706
spec 1085 569 1298
spec 2707 127 2708
spec 2661 311 2709
spec 2620 17 2710
imp 568 2137
all 2712
all 2713
* 356 5
s 2715
= 2569 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 2567
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 2714 2730
imp 2731 89
imp 2732 89
imp 232 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
+ 1521 576
= 169 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 2137
all 2747
all 2748
* 576 112
s 2750
+ 2751 1
+ 780 252
s 2753
* 2754 5
s 2755
= 2752 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 2750
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2749 2770
imp 2771 89
imp 2772 89
imp 232 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2182 2781
imp 740 2209
all 2783
all 2784
imp 2785 834
imp 2786 89
imp 2787 89
imp 232 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
+ 2121 569
= 169 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 2209
all 2802
all 2803
* 747 112
s 2805
+ 2806 1
+ 1466 127
s 2808
* 2809 5
s 2810
= 2807 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 2805
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2804 2825
imp 2826 89
imp 2827 89
imp 232 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2796 2836
all 2837
= 1377 2383
imp 2839 89
all 2840
imp 2841 89
+ 2388 569
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 2381 2851
imp 2852 89
imp 2853 89
imp 232 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2424 2647
imp 2863 89
imp 2864 89
imp 232 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 740 2678
all 2874
all 2875
imp 2876 834
imp 2877 89
imp 2878 89
imp 232 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
+ 2193 569
= 169 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 2678
all 2893
all 2894
+ 1521 127
s 2896
* 2897 5
s 2898
= 1127 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 1125
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2895 2913
imp 2914 89
imp 2915 89
imp 232 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2887 2924
all 2925
all 2926
imp 2873 2927
v n15
* 5 2929
s 2930
+ 2931 1
= 2932 258
imp 2933 89
all 2934
imp 2935 89
+ 263 2930
= 127 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 251 2944
imp 740 2945
all 2946
all 2947
imp 2948 834
imp 2949 89
imp 2950 89
imp 232 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 1121 2945
all 2960
all 2961
imp 2962 1145
imp 2963 89
imp 2964 89
imp 232 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2959 2973
all 2974
all 2975
imp 2796 2976
all 2977
spec 1162 569 1298
spec 2978 252 2979
spec 2928 112 2980
mp 2862 2981 1298
spec 2838 5 2982
spec 2782 1 2983
mp 1911 2984 1298
subst 2741 532 127 1298 2985
mp 2563 2711 2986
mp 2537 2987 1298
= 311 311
= 2518 1823
imp 2990 89
spec 2991 1 1298
refl 311
law 2993
mp 2989 2992 2994
intro 2995
subst 2526 311 17 2988 2996
mp 2522 1298 2997
intro 2998
gen 2999
mp 2498 2517 3000
intro 3001
dne 3002
mp 315 1298 3003
intro 3004
gen 3005
mp 131 1298 3006
intro 3007
dne 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
gen 3016
mp 1219 2496 3017
intro 3018
imp 850 1102
all 3020
all 3021
imp 3022 970
imp 3023 89
imp 3024 89
imp 232 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
+ 747 846
= 169 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 1102
all 3039
all 3040
+ 569 618
s 3042
* 3043 5
s 3044
= 1127 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 1125
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 89
imp 3041 3059
imp 3060 89
imp 3061 89
imp 232 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3033 3070
all 3071
imp 1158 3072
all 3073
imp 236 1001
all 3075
all 3076
imp 3077 942
imp 3078 89
imp 3079 89
imp 232 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
+ 576 0
= 169 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 1001
all 3094
all 3095
* 127 112
s 3097
+ 3098 1
+ 252 0
s 3100
* 3101 5
s 3102
= 3099 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 3097
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 89
imp 3096 3117
imp 3118 89
imp 3119 89
imp 232 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3088 3128
all 3129
ind 1158
+ 747 0
= 169 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 1102
all 3137
all 3138
+ 569 0
s 3140
* 3141 5
s 3142
= 722 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 112
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 89
imp 3139 3157
imp 3158 89
imp 3159 89
imp 232 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 1 69
= 70 17
imp 236 1102
all 3171
all 3172
imp 3173 942
imp 3174 89
imp 3175 89
imp 232 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 954
spec 956 112 1298
spec 3185 1 3186
mp 3088 3187 1298
subst 2479 1 51 3188 2481
spec 53 5 1298
subst 3170 51 1 3189 3190
refl 59
law 3192
subst 3169 59 5 3191 3193
imp 568 1102
all 3195
all 3196
= 1320 2716
imp 3198 89
all 3199
imp 3200 89
+ 2721 252
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 3209 89
imp 3197 3210
imp 3211 89
imp 3212 89
imp 232 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
+ 112 0
= 1 3222
add0 17
law 3224
refl 1761
law 3226
subst 3223 1761 17 3225 3227
subst 3221 17 1761 3228 1298
subst 3168 5 59 3194 3229
intro 3230
gen 3231
mp 3130 3131 3232
= 5 1932
imp 3234 89
imp 1510 3235
imp 3236 89
imp 3237 89
all 3238
= 169 1869
imp 3240 89
all 3241
imp 3242 89
imp 3243 1482
all 3244
all 3245
s 620
* 3247 5
s 3248
= 722 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 112
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3246 3263
imp 3264 89
imp 3265 89
imp 232 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 1540 1445
imp 3275 89
imp 3276 89
imp 232 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
* 1 569
= 5 3286
imp 3287 89
imp 3285 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3274 3293
imp 2282 970
imp 3295 89
imp 3296 89
imp 232 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
* 1 576
= 5 3306
imp 3307 89
imp 2182 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3305 3313
all 3314
spec 1042 127 1298
spec 3315 5 3316
spec 3294 1 3317
mp 3033 3318 1298
+ 780 1869
= 169 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 1482
all 3325
all 3326
* 569 127
s 3328
+ 3329 1
+ 576 620
s 3331
* 3332 5
s 3333
= 3330 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 3328
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 89
imp 3327 3348
imp 3349 89
imp 3350 89
imp 232 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
+ 1466 1940
= 169 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 1537
all 3365
all 3366
s 3034
* 3368 5
s 3369
= 722 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 112
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3367 3384
imp 3385 89
imp 3386 89
imp 232 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
* 311 252
* 1823 569
= 3397 1
* 112 1932
* 127 911
= 3400 2518
= 1 17
refl 5
law 3403
subst 3402 5 1932 1298 3404
refl 3399
law 3406
subst 3401 1932 5 3405 3407
* 1 854
= 1 3400
= 3400 1
* 1032 252
* 1714 1
* 5 2518
= 3413 3414
spec 86 1 1298
spec 85 112 3416
spec 3415 252 3417
= 3397 3286
* 1 127
= 2518 3420
spec 66 112 1298
spec 3421 1 3422
refl 3396
law 3424
subst 3419 311 1032 3423 3425
= 1 3397
* 1823 1
* 127 59
= 3428 3429
* 252 5
* 3431 1
* 252 59
= 3432 3433
all 3434
spec 86 112 1298
spec 3435 1 3436
spec 3430 252 3437
subst 3427 3396 3399 3438 3425
subst 3411 3396 3412 3426 3439
subst 3411 3412 3409 3418 3440
subst 3410 3399 3409 3441 3407
subst 3398 3412 3409 3418 3426
subst 3398 3409 3399 3442 3443
subst 3398 3399 148 3408 3444
imp 568 1537
all 3446
all 3447
* 2567 780
s 3449
+ 3450 1
= 3451 2716
imp 3452 89
all 3453
imp 3454 89
+ 2721 3449
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
imp 3463 89
imp 3448 3464
imp 3465 89
imp 3466 89
imp 232 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
s 133
+ 127 168
+ 252 112
s 3478
= 3479 1
+ 17 127
+ 51 3481
+ 252 356
= 1 3483
= 3483 1
+ 51 17
+ 127 3486
+ 51 112
+ 252 3488
= 3489 1
+ 51 133
+ 51 3478
= 3492 289
+ 1 252
= 2338 3494
spec 15 127 1298
spec 3495 17 3496
refl 3491
law 3498
subst 3493 133 3481 3497 3499
+ 252 289
+ 51 2338
= 3501 3502
+ 569 8
+ 5 2370
= 3504 3505
all 3506
spec 34 127 1298
spec 3507 51 3508
spec 3503 17 3509
subst 3490 3491 3482 3500 3510
= 3483 2338
= 356 1
+ 1 112
= 113 3514
spec 15 17 1298
spec 3515 51 3516
+ 112 51
= 1 3518
= 3518 1
s 3222
= 3521 193
refl 1762
law 3523
subst 3522 1761 17 3225 3524
addS 17 0
law 3526
subst 3520 1762 168 3525 3527
refl 1756
law 3529
subst 3519 1756 168 3528 3530
subst 3513 1756 3486 3517 3531
refl 3477
law 3533
subst 3512 168 3486 3532 3534
subst 3485 3487 3482 3511 3535
subst 3484 3477 3482 3536 3534
+ 3481 51
+ 112 252
+ 3539 51
= 3540 1
+ 51 127
+ 17 3542
+ 112 289
+ 51 113
= 3544 3545
+ 127 8
+ 5 128
= 3547 3548
all 3549
spec 34 17 1298
spec 3550 51 3551
spec 3546 127 3552
+ 127 51
+ 17 3554
+ 252 51
+ 112 3556
= 3557 113
spec 3495 51 3496
refl 3555
law 3560
subst 3558 3554 3542 3559 3561
+ 3539 1
+ 112 2338
= 3563 3564
+ 127 5
+ 3566 1
= 3567 3547
all 3568
spec 23 17 1298
spec 3569 127 3570
spec 3565 51 3571
subst 3541 3555 3543 3562 3572
subst 3541 3543 3482 3553 3573
s 3481
= 1 3540
+ 3481 0
s 3577
+ 3539 0
s 3579
= 3580 193
add0 3481
law 3582
refl 3578
law 3584
subst 3581 3577 3481 3583 3585
addS 3481 0
law 3587
subst 3541 3578 3575 3586 3588
refl 3538
law 3590
subst 3576 3538 3575 3589 3591
= 3479 193
refl 3476
law 3594
subst 3593 133 3481 3497 3595
subst 3480 3575 3538 3592 3596
subst 3480 3538 3482 3574 3597
subst 3480 3482 3477 3537 3598
+ 780 576
= 169 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 1482
all 3605
all 3606
+ 576 252
s 3608
* 3609 5
s 3610
= 2539 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 1797
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3624 89
imp 3607 3625
imp 3626 89
imp 3627 89
imp 232 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
+ 1466 747
= 169 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 1537
all 3642
all 3643
s 1117
* 3645 5
s 3646
= 722 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 112
= 17 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
imp 3660 89
imp 3644 3661
imp 3662 89
imp 3663 89
imp 232 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
s 3637
= 169 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 1537
all 3678
all 3679
s 3645
* 3681 5
s 3682
= 2285 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 2283
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
imp 3696 89
imp 3680 3697
imp 3698 89
imp 3699 89
imp 232 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3672 3708
imp 850 2137
all 3710
all 3711
* 112 1466
s 3713
+ 3714 1
= 3715 859
imp 3716 89
all 3717
imp 3718 89
+ 864 3713
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 3712 3728
imp 3729 89
imp 3730 89
imp 232 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 2512 3739
all 3740
spec 887 252 1298
spec 3741 133 3742
spec 3709 311 3743
= 2752 3647
imp 3745 89
all 3746
imp 3747 89
+ 3652 2750
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3756 89
imp 3644 3757
imp 3758 89
imp 3759 89
imp 232 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3285 3768
spec 3769 1 1298
mp 1510 3770 1298
mp 3636 3744 3771
subst 3475 3476 3477 3599 3772
subst 3395 3396 148 3445 3773
intro 3774
mp 3234 1298 1298
intro 3776
intro 3777
mp 3236 1298 3778
intro 3779
dne 3780
mp 3234 3775 3781
intro 3782
mp 1510 1298 1298
intro 3784
intro 3785
mp 3236 1298 3786
intro 3787
dne 3788
mp 1510 3783 3789
intro 3790
mp 3237 3791 1298
mp 3359 1298 3792
intro 3793
gen 3794
mp 3239 3319 3795
intro 3796
dne 3797
intro 3798
gen 3799
intro 3800
gen 3801
mp 3074 3233 3802
intro 3803
gen 3804
gen 3805
gen 3806
mp 1163 3019 3807
intro 3808
imp 3243 1001
all 3810
all 3811
= 619 3249
imp 3813 89
all 3814
imp 3815 89
+ 3254 127
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 89
imp 3812 3825
imp 3826 89
imp 3827 89
imp 232 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3812 3263
imp 3837 89
imp 3838 89
imp 232 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 104
imp 3836 3848
all 3849
all 3850
imp 1084 3851
all 3852
imp 236 830
all 3854
all 3855
= 619 219
imp 3857 89
all 3858
imp 3859 89
+ 224 127
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 89
imp 3856 3869
imp 3870 89
imp 3871 89
imp 232 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3856 942
imp 3881 89
imp 3882 89
imp 232 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 104
imp 3880 3892
all 3893
all 3894
ind 1084
= 17 1
imp 3088 954
spec 956 17 1298
spec 3898 1 3899
mp 3891 3900 1298
subst 2479 1 51 3901 2481
spec 3898 5 3899
mp 3880 3903 1298
subst 3897 51 1 3902 3904
intro 3905
intro 3906
gen 3907
gen 3908
mp 3895 3896 3909
= 17 3420
imp 3911 89
imp 1456 3912
imp 3913 89
imp 3914 89
all 3915
= 722 1953
imp 3917 89
all 3918
imp 3919 89
+ 1958 112
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 3928 89
imp 1947 3929
imp 3930 89
imp 3931 89
imp 232 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 1896 3235
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3940 3945
imp 850 1482
all 3947
all 3948
imp 3949 970
imp 3950 89
imp 3951 89
imp 232 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 1565 3288
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3960 3965
all 3966
spec 1042 112 1298
spec 3967 17 3968
spec 3946 5 3969
mp 3836 3970 1298
= 17 1932
imp 3972 89
imp 1896 3973
imp 3974 89
imp 3975 89
all 3976
= 619 1953
imp 3978 89
all 3979
imp 3980 89
+ 1958 127
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
imp 3989 89
imp 1947 3990
imp 3991 89
imp 3992 89
imp 232 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
= 722 2000
imp 4002 89
all 4003
imp 4004 89
+ 2005 112
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 1994 4014
imp 4015 89
imp 4016 89
imp 232 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 2381 2606
imp 4026 89
imp 4027 89
imp 232 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 3288
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4025 4041
spec 3315 112 3316
spec 4042 5 4043
mp 4001 4044 1298
= 112 17
= 127 1
* 17 569
= 4048 1
mp 3972 1298 1298
intro 4050
intro 4051
mp 3974 1298 4052
intro 4053
dne 4054
subst 1618 17 1932 4055 1620
= 4048 3286
= 619 1871
imp 4058 89
all 4059
imp 4060 89
+ 1876 127
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 89
imp 1868 4070
imp 4071 89
imp 4072 89
imp 232 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 1320 2383
imp 4082 89
all 4083
imp 4084 89
+ 2388 252
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 2381 4094
imp 4095 89
imp 4096 89
imp 232 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4036 3897
imp 4105 4106
imp 2873 104
imp 2451 4108
all 4109
spec 4110 5 1298
spec 4107 1 4111
= 112 253
imp 4113 89
imp 4081 4114
mp 4081 1298 1298
intro 4116
intro 4117
mp 4115 1298 4118
intro 4119
dne 4120
mp 4081 4112 4121
mp 1896 1298 1298
intro 4123
intro 4124
mp 3974 1298 4125
intro 4126
dne 4127
mp 1896 4122 4128
refl 253
law 4130
subst 4057 5 1 4129 4131
subst 4049 1932 17 4056 4132
mp 4113 1298 1298
intro 4134
intro 4135
mp 4115 1298 4136
intro 4137
dne 4138
subst 4047 253 17 4133 4139
mp 4046 1298 4140
intro 4141
gen 4142
mp 3977 4045 4143
intro 4144
dne 4145
mp 37 1298 4146
intro 4147
gen 4148
mp 3916 3971 4149
intro 4150
dne 4151
intro 4152
intro 4153
gen 4154
gen 4155
intro 4156
gen 4157
mp 3853 3910 4158
gen 4159
mp 1086 3809 4160
intro 4161
+ 148 1
= 4163 17
imp 4164 89
all 4165
imp 4166 89
= 113 148
imp 4168 89
all 4169
imp 4170 89
= 128 146
imp 4172 89
all 4173
imp 4174 89
= 147 5
imp 4176 89
all 4177
imp 4178 89
imp 4179 692
imp 4175 4180
= 2338 17
imp 4182 89
all 4183
imp 4184 89
= 2338 5
imp 4186 89
all 4187
imp 4188 89
imp 108 4189
imp 4185 4190
all 4191
spec 125 17 1298
spec 4192 70 4193
spec 4181 5 4194
= 128 1823
imp 4196 89
all 4197
imp 4198 89
imp 302 4199
spec 332 17 1298
spec 4200 1 4201
imp 1594 302
imp 97 4203
spec 210 0 1298
spec 4204 1 4205
spec 97 1 1298
mp 97 4206 4207
refl 0
law 4209
subst 191 0 1 1298 4210
mp 191 1298 4211
intro 4212
mp 1594 4208 4213
mp 302 4202 4214
mp 4171 4195 4215
= 148 1
imp 4217 4179
spec 110 70 1298
spec 4218 5 4219
mp 1049 4220 1298
mp 4167 4216 4221
intro 4222
= 5 0
* 17 0
mul0 17
law 4226
= 148 311
refl 70
law 4229
subst 4228 1 0 1298 4230
subst 4217 4225 0 4227 4231
= 1 148
subst 4233 70 5 1298 4230
subst 3897 70 0 4232 4234
mp 4224 1298 4235
intro 4236
mp 192 4223 4237
mp 117 1298 4238
intro 4239
gen 4240
mp 1051 1298 4241
intro 4242
dne 4243
intro 4244
intro 4245
gen 4246
gen 4247
mp 1056 4162 4248
intro 4249
imp 981 302
all 4251
imp 1045 4252
all 4253
imp 953 302
all 4255
ind 1045
imp 3891 954
spec 956 5 1298
spec 4258 1 4259
mp 953 4260 1298
subst 2479 1 51 4261 2481
spec 92 51 1298
subst 302 51 1 4262 4263
intro 4264
gen 4265
mp 4256 4257 4266
= 5 3420
imp 4268 89
imp 1456 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 3847 4274
imp 3239 89
imp 3033 4276
all 4277
spec 1042 17 1298
spec 4278 5 4279
spec 4275 1 4280
mp 981 4281 1298
mp 1033 1298 1298
intro 4283
intro 4284
mp 1035 1298 4285
intro 4286
dne 4287
subst 3402 5 1032 4288 3404
spec 309 1 1298
spec 308 112 4290
imp 1456 302
spec 4292 1 1298
mp 1031 1298 1298
intro 4294
intro 4295
mp 1035 1298 4296
intro 4297
dne 4298
mp 1031 4293 4299
mp 302 4291 4300
mp 417 4301 1298
subst 302 1032 5 4289 4302
mp 298 1298 4303
intro 4304
gen 4305
mp 1038 4282 4306
intro 4307
dne 4308
intro 4309
gen 4310
intro 4311
gen 4312
mp 4254 4267 4313
intro 4314
gen 4315
mp 1048 4250 4316
intro 4317
imp 3916 89
= 112 1932
imp 4320 89
imp 1896 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
* 620 17
s 4327
= 7 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 5
= 112 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 89
all 4342
= 252 244
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 242 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
all 4353
spec 393 5 1298
spec 4354 1 4355
spec 391 112 4356
= 127 3286
imp 4358 89
imp 4036 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
spec 4362 1 1298
= 127 225
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 223 4370
imp 4371 89
= 569 244
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 242 4377
imp 4378 89
= 569 1094
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 1093 4384
imp 4385 89
imp 4379 4386
imp 1167 4387
all 4388
all 4389
= 169 1172
imp 4391 89
all 4392
imp 4393 89
+ 1177 17
= 127 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 4390 4403
imp 4404 89
imp 4405 89
imp 4372 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
spec 1894 17 1298
= 217 1719
imp 4413 89
all 4414
imp 4415 89
* 1 1719
+ 4417 51
= 112 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
* 256 127
s 4426
= 988 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 986
= 252 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 804 4440
imp 985 4441
all 4442
all 4443
imp 4444 4342
imp 4445 89
imp 4446 89
imp 4425 4447
imp 4448 89
spec 4409 5 1298
mp 4425 1298 1298
= 722 1940
imp 4452 89
all 4453
imp 4454 89
= 7 441
imp 4456 89
all 4457
imp 4458 89
* 1 441
+ 4460 5
= 569 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
s 356
* 4469 252
s 4470
= 1089 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 1087
= 569 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4468 4484
imp 4455 4485
* 256 569
s 4487
= 1469 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 1467
= 576 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 585 4501
imp 1991 4502
all 4503
spec 4504 5 1298
spec 4486 1 4505
= 2413 1869
imp 4507 89
all 4508
imp 4509 89
= 722 747
imp 4511 89
all 4512
imp 4513 89
+ 747 1
= 4515 5
imp 4516 89
all 4517
imp 4518 89
imp 4519 1309
imp 4514 4520
spec 1713 569 1715
spec 4521 846 4522
mp 985 4523 1298
spec 102 569 1298
mp 4510 4524 4525
mp 3243 4506 4526
mp 804 4527 1298
intro 4528
intro 4529
gen 4530
gen 4531
mp 4444 1298 4532
mp 4341 4533 1298
intro 4534
mp 4446 4451 4535
intro 4536
mp 4449 4450 4537
intro 4538
mp 4411 4412 4539
intro 4540
mp 1896 1298 4541
* 3247 17
s 4543
= 913 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 911
= 112 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
= 619 4544
imp 4558 89
all 4559
imp 4560 89
+ 4549 127
= 112 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
* 1951 112
s 4570
= 1320 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 252
= 127 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
= 7 4571
imp 4585 89
all 4586
imp 4587 89
+ 4576 5
= 127 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
imp 4596 4047
imp 4584 4597
* 1998 127
s 4599
= 169 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 17
= 252 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
= 7 4600
imp 4614 89
all 4615
imp 4616 89
+ 4605 5
= 252 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4617 4623
imp 4624 89
imp 4625 104
imp 4613 4626
all 4627
= 169 441
imp 4629 89
all 4630
imp 4631 89
+ 4460 17
= 569 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4468 104
imp 4640 4641
all 4642
all 4643
= 576 519
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 517 4649
imp 4650 89
= 576 674
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 673 4656
imp 4657 89
imp 4658 104
imp 4651 4659
all 4660
all 4661
all 4662
spec 687 17 1298
spec 4663 5 4664
spec 4644 618 4665
spec 4628 112 4666
spec 4598 1932 4667
mp 4569 4668 1298
= 1320 620
imp 4670 89
all 4671
imp 4672 89
= 1377 846
imp 4674 89
all 4675
imp 4676 89
* 846 112
s 4678
= 7 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 5
= 127 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
= 817 4571
imp 4693 89
all 4694
imp 4695 89
+ 4576 815
= 127 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4692 4704
imp 4677 4705
imp 3243 4441
all 4707
spec 4708 127 1298
spec 4706 1 4709
spec 92 618 1298
mp 4673 4710 4711
mp 4341 4712 1298
mp 4557 4669 4713
mp 4320 4542 4714
intro 4715
mp 4323 4365 4716
intro 4717
mp 4364 1298 4718
intro 4719
gen 4720
mp 4343 4357 4721
intro 4722
dne 4723
intro 4724
mp 969 1298 1298
intro 4726
intro 4727
mp 971 1298 4728
intro 4729
dne 4730
mp 969 4725 4731
intro 4732
mp 853 1298 1298
intro 4734
intro 4735
mp 971 1298 4736
intro 4737
dne 4738
mp 853 4733 4739
intro 4740
mp 972 1298 1298
intro 4742
intro 4743
mp 974 1298 4744
intro 4745
dne 4746
mp 972 4741 4747
intro 4748
mp 232 1298 1298
intro 4750
intro 4751
mp 974 1298 4752
intro 4753
dne 4754
mp 232 4749 4755
intro 4756
mp 975 4757 1298
mp 4326 1298 4758
intro 4759
gen 4760
mp 977 1298 4761
intro 4762
dne 4763
mp 4319 1298 4764
intro 4765
gen 4766
mp 980 1298 4767
intro 4768
dne 4769
intro 4770
gen 4771
gen 4772
gen 4773
mp 1043 4318 4774
intro 4775
= 5 51
= 17 51
= 619 1719
imp 4779 89
all 4780
imp 4781 89
+ 4417 127
= 112 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
= 7 1719
imp 4791 89
all 4792
imp 4793 89
+ 4417 5
= 112 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
= 112 1
imp 4802 4803
imp 4790 4804
= 169 1730
imp 4806 89
all 4807
imp 4808 89
* 1 1730
+ 4810 17
= 127 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
= 7 1730
imp 4819 89
all 4820
imp 4821 89
+ 4810 5
= 127 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 104
imp 4818 4831
all 4832
= 569 519
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 517 4838
imp 4839 89
= 569 674
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 673 4845
imp 4846 89
imp 4847 104
imp 4840 4848
all 4849
all 4850
all 4851
spec 687 5 1298
spec 4852 1 4853
spec 685 0 4854
spec 4833 17 4855
spec 4805 51 4856
mp 941 4857 1298
mp 232 4858 1298
intro 4859
mp 941 1298 1298
intro 4861
intro 4862
mp 943 1298 4863
intro 4864
dne 4865
mp 941 4860 4866
intro 4867
mp 929 1298 1298
intro 4869
intro 4870
mp 943 1298 4871
intro 4872
dne 4873
mp 929 4868 4874
intro 4875
mp 944 1298 1298
intro 4877
intro 4878
mp 946 1298 4879
intro 4880
dne 4881
mp 944 4876 4882
intro 4883
mp 946 1298 4752
intro 4885
dne 4886
mp 232 4884 4887
intro 4888
mp 947 4889 1298
mp 4778 1298 4890
intro 4891
gen 4892
mp 949 1298 4893
intro 4894
dne 4895
mp 4777 1298 4896
intro 4897
gen 4898
mp 952 1298 4899
intro 4900
dne 4901
intro 4902
gen 4903
gen 4904
mp 957 4776 4905
intro 4906
* 618 17
+ 4908 1
= 4909 148
imp 4910 89
all 4911
imp 4912 89
= 899 4908
imp 4914 89
all 4915
imp 4916 89
* 620 112
= 1127 4918
imp 4919 89
all 4920
imp 4921 89
+ 4918 1
= 4923 5
imp 4924 89
all 4925
imp 4926 89
= 1127 5
imp 4928 89
all 4929
imp 4930 89
imp 4927 4931
imp 4922 4932
= 3330 17
imp 4934 89
all 4935
imp 4936 89
= 3330 5
imp 4938 89
all 4939
imp 4940 89
imp 108 4941
imp 4937 4942
all 4943
s 148
spec 125 4945 1298
spec 4944 2715 4946
spec 4933 70 4947
+ 146 51
+ 4949 1
= 4950 4908
imp 4951 89
all 4952
imp 4953 89
= 899 4949
imp 4955 89
all 4956
imp 4957 89
+ 1125 51
= 1127 4959
imp 4960 89
all 4961
imp 4962 89
+ 4959 1
= 4964 5
imp 4965 89
all 4966
imp 4967 89
imp 4968 4931
imp 4963 4969
+ 148 51
spec 4944 4971 4946
spec 4970 2715 4972
= 4945 4971
= 898 1
imp 4975 4931
spec 110 4945 1298
spec 4976 4971 4977
* 5 112
+ 51 4979
= 1 4949
= 4949 1
+ 4979 51
* 17 127
+ 4984 1
+ 1 4984
= 4985 4986
spec 15 4979 1298
spec 4987 51 4988
+ 1 51
= 4949 4990
spec 3421 5 3422
refl 4971
law 4993
subst 4991 148 4979 4992 4994
subst 4982 4983 4980 4989 4995
subst 4981 4971 4980 4996 4994
s 4979
+ 4984 51
= 1 4999
= 4999 1
+ 4979 0
s 5002
+ 4984 0
s 5004
= 5005 193
add0 4979
law 5007
refl 5003
law 5009
subst 5006 5002 4979 5008 5010
addS 4979 0
law 5012
subst 5001 5003 4998 5011 5013
refl 4983
law 5015
subst 5000 4983 4998 5014 5016
= 898 193
refl 4945
law 5019
subst 5018 148 4979 4992 5020
subst 4975 4998 4983 5017 5021
subst 4975 4983 4980 4989 5022
subst 4975 4980 4971 4997 5023
mp 4974 4978 5024
mp 4958 4973 5025
+ 146 17
+ 5027 1
= 5028 4908
imp 5029 89
all 5030
imp 5031 89
= 4950 5027
imp 5033 89
all 5034
imp 5035 89
+ 1125 112
= 4964 5037
imp 5038 89
all 5039
imp 5040 89
+ 5037 1
= 5042 5
imp 5043 89
all 5044
imp 5045 89
imp 5046 4968
imp 5041 5047
+ 3328 51
+ 5049 1
= 5050 17
imp 5051 89
all 5052
imp 5053 89
= 5050 5
imp 5055 89
all 5056
imp 5057 89
imp 108 5058
imp 5054 5059
all 5060
+ 148 5
spec 125 4971 1298
spec 5061 5062 5063
spec 5048 2715 5064
= 147 146
imp 5066 89
all 5067
imp 5068 89
+ 1125 1
= 5070 1125
imp 5071 89
all 5072
imp 5073 89
+ 1125 5
= 4964 5075
imp 5076 89
all 5077
imp 5078 89
imp 302 5079
imp 5074 5080
+ 3328 1
= 5082 3328
imp 5083 89
all 5084
imp 5085 89
+ 3328 17
+ 5087 1
+ 3328 5
= 5088 5089
imp 5090 89
all 5091
imp 5092 89
imp 108 5093
imp 5086 5094
all 5095
* 576 252
+ 5097 1
= 5098 112
imp 5099 89
all 5100
imp 5101 89
+ 5097 17
+ 5103 1
= 5104 135
imp 5105 89
all 5106
imp 5107 89
imp 108 5108
imp 5102 5109
all 5110
all 5111
spec 144 148 1298
spec 5112 148 5113
spec 5096 51 5114
spec 5081 5 5115
spec 92 148 1298
mp 5069 5116 5117
mp 298 5118 1298
mp 5036 5065 5119
= 5062 2715
= 5027 1
imp 5122 5046
spec 110 5062 1298
spec 5123 2715 5124
+ 5 4979
= 1 4908
= 4908 1
* 3488 5
* 3542 17
= 5130 1
+ 218 148
+ 1718 146
= 5133 1
+ 5 148
+ 17 146
= 5136 25
refl 5135
law 5138
subst 5137 148 4979 4992 5139
+ 1 146
= 5133 5141
refl 5132
law 5143
subst 5142 218 5 1776 5144
subst 5134 5135 5126 5140 5145
* 3542 1
+ 55 2518
= 5147 5148
* 1749 1
+ 55 59
= 5150 5151
all 5152
spec 80 51 1298
spec 5153 112 5154
spec 5149 5 5155
subst 5131 5132 5126 5146 5156
* 1 17
= 4908 5158
= 618 1
+ 1 127
= 128 5161
spec 15 112 1298
spec 5162 51 5163
= 1 3554
= 3554 1
+ 127 0
s 5167
= 5168 193
add0 112
law 5170
refl 3521
law 5172
subst 5169 3222 112 5171 5173
addS 112 0
law 5175
subst 5166 3521 356 5174 5176
refl 3518
law 5178
subst 5165 3518 356 5177 5179
subst 5160 3518 3488 5164 5180
refl 2715
law 5182
subst 5159 356 3488 5181 5183
subst 5128 5129 5126 5157 5184
subst 5127 2715 5126 5185 5183
+ 4979 5
spec 4987 5 4988
= 5027 42
refl 5062
law 5190
subst 5189 148 4979 4992 5191
subst 5122 5187 5126 5188 5192
subst 5122 5126 2715 5186 5193
mp 5121 5125 5194
mp 5032 5120 5195
mp 4954 5026 5196
mp 4917 4948 5197
= 4923 1823
imp 5199 89
all 5200
imp 5201 89
imp 121 5202
imp 1986 5203
* 846 17
+ 5205 1
= 5206 3431
imp 5207 89
all 5208
imp 5209 89
imp 108 5210
imp 2051 5211
all 5212
* 1869 17
+ 5214 1
= 5215 148
imp 5216 89
all 5217
imp 5218 89
imp 108 5219
imp 2115 5220
all 5221
all 5222
spec 157 356 1298
spec 5223 17 5224
spec 5213 5 5225
spec 5204 1 5226
mp 897 5227 1298
mp 108 5228 1298
mp 4913 5198 5229
intro 5230
intro 5231
intro 5232
gen 5233
gen 5234
gen 5235
gen 5236
mp 910 4907 5237
intro 5238
imp 981 89
all 5240
imp 5241 89
imp 891 5242
all 5243
imp 953 89
all 5245
imp 5246 89
ind 891
spec 5245 51 1298
mp 287 5249 1685
intro 5250
mp 5247 5248 5251
imp 3847 89
all 5253
imp 5254 89
spec 5253 5158 1298
s 1701
+ 5257 1
= 5258 3249
imp 5259 89
all 5260
imp 5261 89
+ 3254 1701
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 3812 5271
imp 5272 89
imp 5273 89
imp 232 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 1031 5282
* 112 576
s 5284
+ 5285 1
= 5286 859
imp 5287 89
all 5288
imp 5289 89
+ 864 5284
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 3022 5299
imp 5300 89
imp 5301 89
imp 232 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 1116 5310
all 5311
spec 887 17 1298
spec 5312 5 5313
spec 5283 1 5314
mp 845 5315 1298
mp 884 5256 5316
intro 5317
mp 5255 1298 5318
intro 5319
gen 5320
mp 890 1298 5321
intro 5322
dne 5323
intro 5324
gen 5325
mp 5244 5252 5326
gen 5327
mp 893 5239 5328
intro 5329
* 127 569
s 5331
+ 5332 1
= 5333 3249
imp 5334 89
all 5335
imp 5336 89
+ 3254 5331
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
imp 5345 89
imp 3812 5346
imp 5347 89
imp 5348 89
imp 232 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
* 252 576
s 5358
+ 5359 1
= 5360 1953
imp 5361 89
all 5362
imp 5363 89
+ 1958 5358
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 1947 5373
imp 5374 89
imp 5375 89
imp 232 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 7 438
imp 5385 89
all 5386
imp 5387 89
* 1 438
+ 5389 5
= 569 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
imp 5397 251
imp 1944 5398
all 5399
all 5400
imp 5401 89
imp 5372 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 585 251
imp 1991 5410
all 5411
all 5412
imp 5413 89
imp 4013 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
= 780 749
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 746 5427
imp 5428 89
imp 5429 251
imp 740 5430
all 5431
all 5432
imp 5433 89
imp 736 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
all 5442
all 5443
spec 772 5 1298
spec 5444 1 5445
spec 770 356 5446
spec 5422 4984 5447
* 569 747
s 5449
+ 5450 1
= 5451 2000
imp 5452 89
all 5453
imp 5454 89
+ 2005 5449
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 1994 5464
imp 5465 89
imp 5466 89
imp 232 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
* 576 780
s 5476
+ 5477 1
= 5478 2062
imp 5479 89
all 5480
imp 5481 89
+ 2067 5476
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 2059 5491
imp 5492 89
imp 5493 89
imp 232 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 112 225
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 223 5507
imp 5508 89
= 252 1474
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 1473 5514
imp 5515 89
imp 4350 5516
imp 1991 5517
all 5518
all 5519
= 112 5456
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5455 5525
imp 5526 89
imp 5527 89
imp 5520 5528
imp 5529 89
imp 5530 89
imp 5509 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
spec 5500 5 1298
spec 5534 1 1298
= 217 1730
imp 5539 89
all 5540
imp 5541 89
+ 4810 51
= 127 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
= 289 846
imp 5551 89
all 5552
imp 5553 89
= 289 1869
imp 5555 89
all 5556
imp 5557 89
= 7 1810
imp 5559 89
all 5560
imp 5561 89
* 1 1810
+ 5563 5
= 252 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 4802
imp 5558 5572
spec 5400 0 1298
spec 5573 51 5574
spec 293 252 1298
mp 5554 5575 5576
mp 5550 5577 1298
mp 232 1298 5578
= 5 576
imp 5580 89
* 256 252
s 5582
= 1089 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 1087
= 569 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
+ 256 1
= 5597 1940
imp 5598 89
all 5599
imp 5600 89
+ 4469 1
= 5602 1987
imp 5603 89
all 5604
imp 5605 89
* 4469 569
s 5607
= 7 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 5
= 576 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
* 4469 127
s 5622
= 7 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5
= 252 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5621 5636
imp 5606 5637
* 1 747
imp 756 5397
imp 2056 5640
all 5641
spec 5642 6 1298
spec 5638 5639 5643
= 5602 6
imp 5645 89
all 5646
imp 5647 89
imp 1309 5648
spec 175 6 1298
spec 5649 576 5650
mp 1167 5651 1298
mp 5601 5644 5652
= 722 780
imp 5654 89
all 5655
imp 5656 89
* 356 569
s 5658
= 7 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5
= 576 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
= 1469 5608
imp 5673 89
all 5674
imp 5675 89
+ 5613 1467
= 576 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5676 5682
imp 5683 89
imp 5672 5684
imp 5657 5685
* 256 576
s 5687
= 1524 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 1522
= 747 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 756 5701
imp 2378 5702
all 5703
spec 5704 5 1298
spec 5686 1 5705
mp 1167 5706 1298
all 5642
imp 2120 790
all 5709
all 5710
= 722 1987
imp 5712 89
all 5713
imp 5714 89
imp 681 5672
imp 5715 5716
imp 5711 5717
s 2121
= 169 5719
imp 5720 89
all 5721
imp 5722 89
* 168 780
s 5724
= 7 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 5
= 1466 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
imp 5738 756
imp 5723 5739
all 5740
all 5741
imp 5397 756
imp 2056 5743
imp 5742 5744
all 5745
* 168 1466
s 5747
= 7 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 5
= 1521 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 789
imp 568 5762
all 5763
all 5764
imp 585 789
imp 797 5766
imp 5765 5767
all 5768
all 5769
* 168 1521
s 5771
= 7 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 5
= 2121 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
= 1466 578
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 575 5790
imp 5791 89
imp 5785 5792
imp 568 5793
all 5794
all 5795
= 747 700
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 698 5801
imp 5802 89
imp 5803 5738
imp 797 5804
imp 5796 5805
all 5806
all 5807
all 5808
* 168 2121
s 5810
= 7 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 5
= 2193 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5824 585
imp 568 5825
all 5826
all 5827
imp 804 5761
imp 797 5829
imp 5828 5830
all 5831
all 5832
all 5833
all 5834
= 2662 782
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 779 5840
imp 5841 89
imp 5842 585
imp 568 5843
all 5844
all 5845
= 2121 578
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 575 5851
imp 5852 89
imp 804 5853
imp 797 5854
imp 5846 5855
all 5856
all 5857
all 5858
all 5859
all 5860
spec 813 252 1298
spec 5861 127 5862
spec 5835 112 5863
spec 5809 17 5864
spec 5770 1869 5865
spec 5746 5 5866
spec 5718 1 5867
mp 5708 5868 1298
mp 1944 5869 1298
mp 251 5870 1298
mp 5397 5707 5871
mp 5596 5653 5872
intro 5873
= 25 747
imp 5875 89
all 5876
imp 5877 89
imp 3897 89
imp 5879 1309
imp 121 5880
spec 210 5 1298
spec 5881 576 5882
= 722 6
imp 5884 89
all 5885
imp 5886 89
imp 5887 121
spec 325 5 1298
spec 5888 576 5889
mp 1944 5890 1298
mp 5878 5883 5891
mp 5581 5892 1298
mp 1167 5874 5893
mp 1101 1298 5894
intro 5895
* 17 1466
s 5897
+ 5898 1
s 6
* 5900 127
s 5901
= 5899 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 5897
= 252 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
subst 3402 5 576 1298 3404
* 2141 127
s 5917
= 1469 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 1467
= 252 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
* 1940 112
s 5932
= 7 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 5
= 127 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
= 2111 5933
imp 5947 89
all 5948
imp 5949 89
+ 5938 576
= 127 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
+ 1940 1
* 1987 127
s 5960
= 5959 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 747
= 252 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
= 7 5961
imp 5975 89
all 5976
imp 5977 89
+ 5966 5
= 252 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
= 576 1
imp 5986 5987
imp 5974 5988
* 2052 252
s 5990
= 169 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 17
= 569 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
= 7 5991
imp 6005 89
all 6006
imp 6007 89
+ 5996 5
= 569 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 104
imp 6004 6017
all 6018
= 169 5659
imp 6020 89
all 6021
imp 6022 89
+ 5664 17
= 576 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 5672 104
imp 6031 6032
all 6033
all 6034
= 747 519
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 517 6040
imp 6041 89
= 747 674
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 673 6047
imp 6048 89
imp 6049 104
imp 6042 6050
all 6051
all 6052
all 6053
spec 687 112 1298
spec 6054 17 6055
spec 6035 576 6056
spec 6019 569 6057
spec 5989 1 6058
* 1940 252
s 6060
= 2111 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 576
= 569 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
= 5959 1940
imp 6075 89
all 6076
imp 6077 89
+ 1987 1
= 6079 1987
imp 6080 89
all 6081
imp 6082 89
* 1987 569
s 6084
= 7 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 5
= 576 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 5986
imp 6083 6099
spec 5642 576 1298
spec 6100 569 6101
spec 92 1869 1298
mp 6078 6102 6103
mp 6074 6104 1298
mp 5958 6059 6105
= 169 482
imp 6107 89
all 6108
imp 6109 89
* 1 482
+ 6111 17
= 252 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6110 6117
imp 6118 89
subst 6119 5 576 1298 1298
mp 5946 6106 6120
subst 5931 569 1 6121 1298
subst 5915 576 5 5916 6122
mp 1101 1298 6123
intro 6124
mp 5581 5896 6125
intro 6126
dne 6127
intro 6128
intro 6129
gen 6130
gen 6131
mp 1947 1298 6132
mp 5372 6133 1298
intro 6134
mp 5375 5579 6135
intro 6136
mp 5378 5538 6137
intro 6138
mp 5536 5537 6139
intro 6140
intro 6141
mp 5401 1298 1298
intro 6143
intro 6144
mp 5403 1298 6145
intro 6146
dne 6147
mp 5401 6142 6148
intro 6149
mp 5372 1298 1298
intro 6151
intro 6152
mp 5403 1298 6153
intro 6154
dne 6155
mp 5372 6150 6156
intro 6157
mp 5404 6158 1298
mp 5502 1298 6159
intro 6160
gen 6161
mp 5406 1298 6162
intro 6163
dne 6164
mp 5475 1298 6165
intro 6166
gen 6167
mp 5409 5448 6168
intro 6169
dne 6170
intro 6171
mp 736 1298 1298
intro 6173
intro 6174
mp 835 1298 6175
intro 6176
dne 6177
mp 736 6172 6178
intro 6179
mp 833 1298 1298
intro 6181
intro 6182
mp 835 1298 6183
intro 6184
dne 6185
mp 833 6180 6186
intro 6187
mp 836 1298 1298
intro 6189
intro 6190
mp 838 1298 6191
intro 6192
dne 6193
mp 836 6188 6194
intro 6195
mp 838 1298 4752
intro 6197
dne 6198
mp 232 6196 6199
intro 6200
mp 839 6201 1298
mp 5384 1298 6202
intro 6203
gen 6204
mp 841 1298 6205
intro 6206
dne 6207
mp 5357 1298 6208
intro 6209
gen 6210
mp 844 1298 6211
intro 6212
dne 6213
intro 6214
gen 6215
gen 6216
gen 6217
mp 888 5330 6218
intro 6219
* 356 576
s 6221
= 7 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 5
= 747 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
imp 6235 89
all 6236
imp 789 89
all 6238
imp 6239 89
= 1466 244
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 242 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
all 6250
spec 393 569 1298
spec 6251 252 6252
spec 6240 5 6253
= 169 6222
imp 6255 89
all 6256
imp 6257 89
+ 6227 17
= 747 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
* 618 747
s 6267
= 7 6268
imp 6269 89
all 6270
imp 6271 89
* 1 6268
+ 6273 5
= 780 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6272 6279
imp 6280 89
* 618 569
s 6282
= 169 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 17
= 576 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
= 7 6283
imp 6297 89
all 6298
imp 6299 89
+ 6288 5
= 576 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 104
imp 6296 6309
* 620 576
s 6311
= 169 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 17
= 747 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
= 7 6312
imp 6326 89
all 6327
imp 6328 89
+ 6317 5
= 747 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 104
imp 6325 6338
all 6339
* 356 747
s 6341
= 169 6342
imp 6343 89
all 6344
imp 6345 89
* 1 6342
+ 6347 17
= 780 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6346 6353
imp 6354 89
= 7 6342
imp 6356 89
all 6357
imp 6358 89
+ 6347 5
= 780 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6359 6365
imp 6366 89
imp 6367 104
imp 6355 6368
all 6369
all 6370
= 1466 519
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 517 6376
imp 6377 89
= 1466 674
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 673 6383
imp 6384 89
imp 6385 104
imp 6378 6386
all 6387
all 6388
all 6389
spec 687 252 1298
spec 6390 127 6391
spec 6371 17 6392
spec 6340 1 6393
spec 6310 5 6394
= 722 127
imp 6396 89
all 6397
imp 6398 89
= 619 252
imp 6400 89
all 6401
imp 6402 89
imp 6281 6308
imp 6403 6404
imp 740 5739
all 6406
spec 6407 17 1298
spec 6405 1 6408
mp 6399 6409 1298
mp 6235 6410 1298
mp 4468 6395 6411
mp 4640 6412 1298
subst 6281 1 5 6413 1298
mp 6266 1298 6414
intro 6415
gen 6416
mp 6237 6254 6417
intro 6418
dne 6419
intro 6420
intro 6421
intro 6422
gen 6423
gen 6424
gen 6425
gen 6426
gen 6427
gen 6428
gen 6429
mp 814 6220 6430
intro 6431
imp 421 341
imp 302 6433
all 6434
+ 252 17
+ 6436 1
= 6437 5
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 89
imp 302 6445
imp 6446 89
imp 6447 89
all 6448
+ 569 112
+ 6450 1
= 6451 5
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 344 6456
imp 6457 89
imp 6458 89
imp 302 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
spec 354 113 1298
spec 6464 5 6465
imp 789 251
imp 985 6467
all 6468
all 6469
imp 6470 89
imp 1068 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 756 707
imp 740 6480
all 6481
all 6482
imp 6483 89
all 6484
= 8 252
imp 6486 89
all 6487
imp 6488 89
imp 6489 341
imp 302 6490
all 6491
= 2370 5
imp 6493 89
all 6494
imp 6495 89
imp 789 707
imp 985 6497
all 6498
all 6499
imp 6500 89
all 6501
imp 6502 89
imp 6496 6503
imp 6492 6504
imp 302 6505
= 2413 5
imp 6507 89
all 6508
imp 6509 89
imp 5738 707
imp 568 6511
all 6512
all 6513
imp 6514 89
all 6515
imp 6516 89
imp 6510 6517
imp 344 6518
imp 302 6519
all 6520
= 1521 578
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 575 6526
imp 6527 89
imp 6528 707
imp 568 6529
all 6530
all 6531
imp 6532 89
all 6533
imp 6534 89
imp 4519 6535
imp 344 6536
imp 302 6537
all 6538
all 6539
spec 720 127 1298
spec 6540 112 6541
spec 6521 17 6542
spec 6506 1 6543
mp 302 6544 1298
mp 6435 6545 1298
= 2338 6436
imp 6547 89
all 6548
imp 6549 89
= 2370 6450
imp 6551 89
all 6552
imp 6553 89
imp 6455 6496
imp 6554 6555
= 2413 17
imp 6557 89
all 6558
imp 6559 89
imp 108 6510
imp 6560 6561
all 6562
spec 125 127 1298
spec 6563 3566 6564
spec 6556 1 6565
= 3566 3566
spec 6548 5 1298
refl 3566
law 6569
mp 6567 6568 6570
intro 6571
mp 6550 6566 6572
mp 6441 6573 1298
mp 4189 6546 6574
= 1320 1172
imp 6576 89
all 6577
imp 6578 89
+ 1177 252
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 5738 251
imp 1167 6588
all 6589
all 6590
imp 6591 89
imp 6587 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
s 4918
= 619 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 127
= 5 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
= 127 5390
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 5388 6619
imp 6620 89
= 112 5390
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 5388 6626
imp 6627 89
imp 6621 6628
imp 985 6629
all 6630
all 6631
imp 6632 89
imp 6614 6633
imp 6634 89
imp 6635 89
all 6636
imp 6489 473
imp 302 6638
all 6639
= 8 569
imp 6641 89
all 6642
imp 6643 89
imp 6644 554
imp 302 6645
all 6646
* 846 127
s 6648
= 169 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 17
= 5 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
= 252 578
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 575 6667
imp 6668 89
imp 6669 592
imp 1167 6670
all 6671
all 6672
imp 6673 89
imp 6662 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 337 6679
imp 6647 6680
imp 550 6681
imp 337 425
imp 302 6683
all 6684
= 5 4633
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 4632 6690
imp 6691 89
= 569 749
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 746 6697
imp 6698 89
= 112 749
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 746 6704
imp 6705 89
imp 6699 6706
imp 568 6707
all 6708
all 6709
imp 6710 89
imp 6692 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 421 6716
imp 6685 6717
imp 417 6718
all 6719
spec 608 1 1298
spec 607 5 6721
spec 6720 112 6722
spec 6682 17 6723
mp 298 6724 1298
mp 6640 6725 1298
= 6451 17
imp 6727 89
all 6728
imp 6729 89
= 113 6450
imp 6731 89
all 6732
imp 6733 89
+ 576 127
= 128 6735
imp 6736 89
all 6737
imp 6738 89
+ 6735 1
= 6740 5
imp 6741 89
all 6742
imp 6743 89
imp 6744 692
imp 6739 6745
spec 4192 6436 4193
spec 6746 5 6747
+ 17 252
= 6749 6436
spec 6732 252 1298
spec 3515 252 3516
mp 6750 6751 6752
intro 6753
mp 6734 6748 6754
mp 6730 6755 1298
mp 117 6726 6756
= 1377 1871
imp 6758 89
all 6759
imp 6760 89
+ 1876 569
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 5761 251
imp 1865 6770
all 6771
all 6772
imp 6773 89
imp 6769 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
spec 6780 1 1298
imp 789 6628
imp 985 6784
all 6785
all 6786
imp 6787 89
imp 6614 6788
imp 6789 89
spec 6595 17 1298
mp 6614 1298 1298
= 252 5665
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 5663 6797
imp 6798 89
= 127 5665
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 5663 6804
imp 6805 89
imp 6799 6806
imp 4514 6807
= 252 749
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 746 6813
imp 6814 89
imp 6699 6815
imp 1865 6816
all 6817
spec 6818 5 1298
spec 6808 1 6819
mp 985 6820 1298
* 356 780
s 6822
= 7 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 5
= 1466 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
imp 6836 6799
imp 4514 6837
imp 5761 6699
imp 1865 6839
all 6840
spec 6841 5 1298
spec 6838 1 6842
mp 985 6843 1298
mp 789 6844 1298
mp 6621 6821 6845
intro 6846
intro 6847
gen 6848
gen 6849
mp 6787 6792 6850
intro 6851
mp 6790 6791 6852
intro 6853
mp 6597 6783 6854
intro 6855
intro 6856
mp 6632 1298 1298
intro 6858
intro 6859
mp 6634 1298 6860
intro 6861
dne 6862
mp 6632 6857 6863
intro 6864
intro 6792
intro 6866
mp 6634 1298 6867
intro 6868
dne 6869
mp 6614 6865 6870
intro 6871
mp 6635 6872 1298
mp 6782 1298 6873
intro 6874
gen 6875
mp 6637 6757 6876
intro 6877
dne 6878
mp 6600 1298 6879
intro 6880
gen 6881
mp 6485 6575 6882
intro 6883
dne 6884
intro 6885
mp 6441 1298 1298
intro 6887
intro 6888
mp 6443 1298 6889
intro 6890
dne 6891
mp 6441 6886 6892
intro 6893
mp 6435 1298 1298
intro 6895
intro 6896
mp 6443 1298 6897
intro 6898
dne 6899
mp 6435 6894 6900
intro 6901
mp 6444 1298 1298
intro 6903
intro 6904
mp 6446 1298 6905
intro 6906
dne 6907
mp 6444 6902 6908
intro 6909
mp 302 1298 1298
intro 6911
intro 6912
mp 6446 1298 6913
intro 6914
dne 6915
mp 302 6910 6916
intro 6917
mp 6447 6918 1298
mp 6479 1298 6919
intro 6920
gen 6921
mp 6449 6466 6922
intro 6923
dne 6924
gen 6925
gen 6926
gen 6927
gen 6928
mp 773 6432 6929
intro 6930
= 169 127
imp 6932 89
all 6933
imp 6934 89
imp 756 6628
imp 6935 6936
all 6937
all 6938
imp 6939 89
all 6940
imp 6941 89
imp 337 6942
all 6943
spec 6943 5 1298
mp 1830 6945 1923
intro 6946
= 169 618
imp 6948 89
all 6949
imp 6950 89
imp 6951 6936
all 6952
all 6953
imp 6954 89
all 6955
imp 6956 89
imp 480 6957
imp 6943 6958
all 6959
= 2 17
imp 6961 89
all 6962
imp 6963 89
imp 236 708
all 6965
all 6966
imp 6967 89
all 6968
imp 6969 89
imp 6964 6970
ind 6943
= 0 244
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 242 6977
imp 6978 89
imp 5397 6979
imp 236 6980
all 6981
all 6982
spec 6968 0 1298
= 169 17
imp 6985 89
all 6986
imp 6987 89
spec 181 5 1298
= 722 0
imp 6990 89
all 6991
imp 6992 89
imp 97 1309
imp 6993 6994
spec 1713 0 1715
spec 6995 5 6996
mp 236 6997 1298
spec 97 5 1298
mp 6964 6998 6999
mp 6988 6989 7000
intro 7001
dne 7002
intro 7003
intro 7004
gen 7005
gen 7006
mp 6983 6984 7007
intro 7008
intro 7009
mp 6971 6972 7010
mp 337 1298 1298
= 169 620
imp 7013 89
all 7014
imp 7015 89
imp 789 592
imp 7016 7017
all 7018
all 7019
imp 7020 89
all 7021
imp 7022 89
imp 5672 89
all 7024
imp 756 89
all 7026
imp 7027 89
= 780 244
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 242 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
all 7038
spec 393 252 1298
spec 7039 127 7040
spec 7028 5 7041
imp 5738 6706
imp 850 7043
all 7044
all 7045
imp 7046 89
all 7047
imp 7048 89
* 618 252
s 7050
= 169 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 17
= 5 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
imp 6815 6706
imp 740 7065
all 7066
all 7067
imp 7068 89
imp 7064 7069
imp 7070 89
imp 7071 89
all 7072
= 59 569
imp 7074 89
all 7075
imp 7076 89
imp 6489 7077
imp 302 7078
all 7079
* 620 569
s 7081
= 169 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 17
= 5 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 569 782
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 779 7100
imp 7101 89
= 112 782
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 779 7107
imp 7108 89
imp 7102 7109
imp 985 7110
all 7111
all 7112
imp 7113 89
imp 7095 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 6489 7119
imp 7080 7120
imp 1223 7121
= 59 576
imp 7123 89
all 7124
imp 7125 89
imp 337 7126
imp 302 7127
all 7128
= 5 6259
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 6258 7134
imp 7135 89
= 576 5731
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 5729 7141
imp 7142 89
= 112 5731
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 5729 7148
imp 7149 89
imp 7143 7150
imp 568 7151
all 7152
all 7153
imp 7154 89
imp 7136 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 6644 7160
imp 7129 7161
imp 1982 7162
all 7163
= 747 578
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 575 7169
imp 7170 89
imp 7171 592
imp 568 7172
all 7173
all 7174
imp 7175 89
imp 564 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 337 7181
imp 557 7182
imp 550 7183
all 7184
all 7185
spec 608 5 1298
spec 7186 112 7187
spec 7164 17 7188
spec 7122 1 7189
mp 417 7190 1298
= 8 576
imp 7192 89
all 7193
imp 7194 89
imp 7195 7077
imp 302 7196
spec 7197 1 1298
mp 302 7198 1298
= 128 569
imp 7200 89
all 7201
imp 7202 89
= 25 252
imp 7204 89
all 7205
imp 7206 89
imp 4189 108
imp 7207 7208
spec 125 1 1298
spec 124 112 7210
spec 7209 252 7211
mp 421 7212 1298
mp 7203 7213 1298
mp 6644 7199 7214
intro 7215
intro 7216
gen 7217
mp 428 7191 7218
= 2413 127
imp 7220 89
all 7221
imp 7222 89
imp 4519 108
imp 5878 7224
spec 124 569 7210
spec 7225 112 7226
* 618 576
s 7228
= 7 7229
imp 7230 89
all 7231
imp 7232 89
* 1 7229
+ 7234 5
= 747 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
= 8 747
imp 7243 89
all 7244
imp 7245 89
imp 7242 7246
= 8 780
imp 7248 89
all 7249
imp 7250 89
imp 789 7251
all 7252
= 8 1466
imp 7254 89
all 7255
imp 7256 89
imp 6247 7257
all 7258
all 7259
spec 613 569 1298
spec 7260 252 7261
spec 7253 17 7262
spec 7247 1 7263
mp 5672 7264 1298
mp 7195 7227 7265
mp 7223 7266 1298
mp 421 7219 7267
imp 5761 7109
imp 3243 7269
all 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
spec 7273 1 1298
= 5 252
imp 7277 89
= 722 576
imp 7279 89
all 7280
imp 7281 89
= 569 6360
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 6359 7287
imp 7288 89
= 127 6360
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 6359 7294
imp 7295 89
imp 7289 7296
imp 7282 7297
= 252 5731
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 5729 7303
imp 7304 89
imp 7143 7305
imp 1167 7306
all 7307
spec 7308 5 1298
spec 7298 1 7309
mp 740 7310 1298
* 356 1466
s 7312
= 7 7313
imp 7314 89
all 7315
imp 7316 89
* 1 7313
+ 7318 5
= 1521 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7317 7324
imp 7325 89
imp 7326 7289
imp 7282 7327
imp 5785 7143
imp 1167 7329
all 7330
spec 7331 5 1298
spec 7328 1 7332
mp 740 7333 1298
mp 5738 7334 1298
mp 6815 7311 7335
intro 7336
= 25 569
imp 7338 89
all 7339
imp 7340 89
spec 5881 252 5882
spec 5888 252 5889
mp 850 7343 1298
mp 7341 7342 7344
mp 7278 7345 1298
mp 740 7337 7346
mp 6706 1298 7347
intro 7348
* 6 747
s 7350
= 169 7351
imp 7352 89
all 7353
imp 7354 89
* 1 7351
+ 7356 17
= 127 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7355 7362
imp 7363 89
subst 3402 5 252 1298 3404
* 846 780
s 7366
= 7 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 5
= 1466 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
* 1869 747
s 7381
= 7 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 5
= 127 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
= 619 7367
imp 7396 89
all 7397
imp 7398 89
+ 7372 127
= 1466 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7399 7405
imp 7406 89
* 1869 1466
s 7408
= 1320 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 252
= 1521 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
= 7 7409
imp 7423 89
all 7424
imp 7425 89
+ 7414 5
= 1521 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 4047
imp 7422 7435
* 1940 1521
s 7437
= 169 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 17
= 2121 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
= 7 7438
imp 7452 89
all 7453
imp 7454 89
+ 7443 5
= 2121 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 104
imp 7451 7464
all 7465
* 356 2121
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 2193 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
= 7 7468
imp 7482 89
all 7483
imp 7484 89
+ 7473 5
= 2193 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
imp 7493 104
imp 7481 7494
all 7495
all 7496
= 2662 519
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 517 7502
imp 7503 89
= 2662 674
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 673 7509
imp 7510 89
imp 7511 104
imp 7504 7512
all 7513
all 7514
all 7515
spec 687 780 1298
spec 7516 747 7517
spec 7497 252 7518
spec 7466 112 7519
spec 7436 1 7520
mp 7407 7521 1298
mp 7380 7522 1298
subst 7395 112 1 7523 1298
intro 7524
* 6 1466
s 7526
= 169 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 17
= 1521 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
= 1 569
refl 252
law 7542
subst 7541 252 5 7365 7543
subst 7540 5 252 7544 1298
mp 7380 7525 7545
subst 7364 252 5 7365 7546
mp 6706 1298 7547
intro 7548
mp 7278 7349 7549
intro 7550
dne 7551
intro 7552
intro 7553
gen 7554
gen 7555
mp 7046 7276 7556
intro 7557
intro 7558
mp 7068 1298 1298
intro 7560
intro 7561
mp 7070 1298 7562
intro 7563
dne 7564
mp 7068 7559 7565
intro 7566
mp 7064 1298 1298
intro 7568
intro 7569
mp 7070 1298 7570
intro 7571
dne 7572
mp 7064 7567 7573
intro 7574
mp 7071 7575 1298
mp 7275 1298 7576
intro 7577
gen 7578
mp 7073 7268 7579
intro 7580
dne 7581
mp 7049 1298 7582
intro 7583
gen 7584
mp 7025 7042 7585
intro 7586
dne 7587
mp 7023 1298 7588
intro 7589
gen 7590
mp 6941 7012 7591
intro 7592
dne 7593
intro 7594
= 25 168
imp 7596 89
all 7597
imp 7598 89
imp 186 108
imp 7599 7600
spec 124 193 7210
spec 7601 17 7602
spec 102 1 1298
mp 102 7603 7604
mp 480 7605 1298
mp 337 7595 7606
intro 7607
intro 7608
gen 7609
mp 6960 7011 7610
mp 6944 6947 7611
intro 7612
intro 7613
intro 7614
gen 7615
gen 7616
gen 7617
gen 7618
mp 721 6931 7619
intro 7620
+ 527 5
= 7622 252
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 673 7627
imp 7628 89
+ 527 17
= 7630 252
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 517 7635
imp 7636 89
= 722 7051
imp 7638 89
all 7639
imp 7640 89
* 7051 1
+ 7642 112
= 7643 569
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
= 7 7051
imp 7651 89
all 7652
imp 7653 89
+ 7642 5
= 7655 569
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 3897
imp 7650 7663
* 7082 1
+ 7665 17
= 7666 576
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7086 7671
imp 7672 89
= 7 7082
imp 7674 89
all 7675
imp 7676 89
+ 7665 5
= 7678 576
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 104
imp 7673 7686
all 7687
= 644 747
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 643 7693
imp 7694 89
= 362 747
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 360 7700
imp 7701 89
imp 7702 104
imp 7695 7703
all 7704
all 7705
spec 663 127 1298
spec 7706 237 7707
spec 7688 5 7708
spec 7664 1 7709
+ 7056 5
= 569 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7654 7716
imp 7717 89
imp 7718 7662
* 571 1
+ 7720 5
= 7721 576
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 575 7726
imp 7727 89
imp 585 7728
all 7729
= 747 244
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 242 7735
imp 7736 89
= 376 747
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 242 7742
imp 7743 89
imp 7737 7744
all 7745
all 7746
spec 668 127 1298
spec 7747 112 7748
spec 7730 17 7749
spec 7719 5 7750
mp 526 7751 1298
mp 7637 7710 7752
spec 7719 1 7750
mp 681 7754 1298
mp 7629 7753 7755
intro 7756
intro 7757
gen 7758
gen 7759
gen 7760
gen 7761
gen 7762
mp 688 7621 7763
intro 7764
mp 242 1298 1298
intro 7766
intro 7767
mp 250 1298 7768
intro 7769
dne 7770
mp 242 1298 7771
mp 248 1298 1298
intro 7773
intro 7774
mp 250 1298 7775
intro 7776
dne 7777
spec 7632 1 1298
* 485 5
+ 7780 17
= 7781 1
= 1 252
refl 127
law 7784
subst 7783 127 244 1298 7785
= 7781 42
= 527 518
spec 66 238 1298
spec 7788 1 7789
refl 376
law 7791
subst 7787 375 243 7790 7792
subst 7782 244 127 7786 7793
mp 377 7779 7794
intro 7795
mp 7634 1298 7796
intro 7797
gen 7798
mp 247 7778 7799
intro 7800
dne 7801
mp 380 7772 7802
intro 7803
intro 7804
gen 7805
gen 7806
gen 7807
gen 7808
mp 669 7765 7809
intro 7810
imp 630 89
all 7812
+ 625 17
= 626 7814
= 5161 3514
= 127 112
imp 7816 7817
= 3494 13
= 252 5
imp 7819 7820
all 7821
spec 46 112 1298
spec 7822 17 7823
spec 7818 625 7824
+ 4327 127
= 7826 1
= 569 1
* 620 1
+ 7829 112
+ 4327 112
= 7830 7831
imp 337 3897
imp 121 7833
spec 214 5 1298
spec 7834 1 7835
= 722 620
imp 7837 89
all 7838
imp 7839 89
= 619 846
imp 7841 89
all 7842
imp 7843 89
+ 1005 112
= 7845 569
+ 7829 127
= 7847 569
imp 7848 204
imp 7846 7849
imp 7844 7850
= 1320 1869
imp 7852 89
all 7853
imp 7854 89
+ 1171 127
= 7856 576
* 846 1
+ 7858 252
= 7859 576
imp 7860 204
imp 7857 7861
imp 7855 7862
all 7863
= 1377 1940
imp 7865 89
all 7866
imp 7867 89
+ 1870 252
= 7869 747
* 1869 1
+ 7871 17
= 7872 747
imp 7873 204
imp 7870 7874
imp 7868 7875
all 7876
all 7877
= 619 1987
imp 7879 89
all 7880
imp 7881 89
+ 2382 112
= 7883 780
* 1940 1
+ 7885 17
= 7886 780
imp 7887 204
imp 7884 7888
imp 7882 7889
all 7890
all 7891
all 7892
= 626 1466
= 629 1466
imp 7895 204
imp 7894 7896
imp 624 7897
all 7898
all 7899
all 7900
all 7901
spec 638 252 1298
spec 7902 127 7903
spec 7893 17 7904
spec 7878 112 7905
spec 7864 1 7906
spec 7851 5 7907
mp 7840 7908 1298
mp 630 7909 1298
mp 627 7910 1298
mp 108 7836 7911
= 1320 846
imp 7913 89
all 7914
imp 7915 89
= 7826 569
= 7830 569
imp 7918 337
imp 7917 7919
imp 7916 7920
= 1377 1869
imp 7922 89
all 7923
imp 7924 89
+ 1171 252
= 7926 576
+ 7858 127
= 7928 576
imp 7929 204
imp 7927 7930
imp 7925 7931
all 7932
= 2111 1940
imp 7934 89
all 7935
imp 7936 89
+ 1870 569
= 7938 747
imp 7939 7874
imp 7937 7940
all 7941
all 7942
spec 7893 112 7904
spec 7943 17 7944
spec 7933 5 7945
spec 7921 1 7946
mp 624 7947 1298
mp 627 7948 1298
mp 630 7949 1298
mp 204 7912 7950
subst 3402 5 1 7951 3404
subst 2479 1 5 7952 2481
refl 7814
law 7954
subst 7832 5 1 7953 7955
= 1 7845
refl 629
law 7958
subst 7957 629 252 1298 7959
subst 7828 629 7814 7956 7960
subst 7827 252 7814 7961 1298
mp 7815 7825 7962
mp 4046 1298 7963
intro 7964
gen 7965
mp 7813 1298 7966
intro 7967
dne 7968
mp 37 1298 7969
intro 7970
gen 7971
mp 647 1298 7972
intro 7973
dne 7974
intro 7975
mp 655 1298 1298
intro 7977
intro 7978
mp 657 1298 7979
intro 7980
dne 7981
mp 655 7976 7982
intro 7983
mp 360 1298 1298
intro 7985
intro 7986
mp 657 1298 7987
intro 7988
dne 7989
mp 360 7984 7990
intro 7991
mp 658 7992 1298
intro 7993
mp 648 1298 1298
intro 7995
intro 7996
mp 650 1298 7997
intro 7998
dne 7999
mp 648 7994 8000
intro 8001
mp 643 1298 1298
intro 8003
intro 8004
mp 650 1298 8005
intro 8006
dne 8007
mp 643 8002 8008
intro 8009
mp 651 8010 1298
intro 8011
intro 8012
gen 8013
gen 8014
gen 8015
gen 8016
mp 664 7811 8017
intro 8018
s 7826
+ 8020 1
= 8021 7826
imp 8022 89
all 8023
imp 8024 89
spec 181 626 1298
+ 7845 1
= 8027 7826
imp 8028 89
all 8029
imp 8030 89
= 8021 7845
imp 8032 89
all 8033
imp 8034 89
+ 4678 252
s 8036
+ 8037 1
+ 5205 127
= 8038 8039
imp 8040 89
all 8041
imp 8042 89
+ 8039 1
= 8044 5
imp 8045 89
all 8046
imp 8047 89
= 8038 5
imp 8049 89
all 8050
imp 8051 89
imp 8048 8052
imp 8043 8053
* 1869 127
+ 8055 569
s 8056
+ 8057 1
= 8058 17
imp 8059 89
all 8060
imp 8061 89
= 8058 5
imp 8063 89
all 8064
imp 8065 89
imp 108 8066
imp 8062 8067
all 8068
s 626
spec 125 8070 1298
spec 8069 629 8071
spec 8054 626 8072
+ 4327 620
+ 8074 1
= 8075 7845
imp 8076 89
all 8077
imp 8078 89
= 8021 8074
imp 8080 89
all 8081
imp 8082 89
+ 4678 846
= 8038 8084
imp 8085 89
all 8086
imp 8087 89
+ 8084 1
= 8089 5
imp 8090 89
all 8091
imp 8092 89
imp 8093 8052
imp 8088 8094
+ 625 618
spec 8069 8096 8071
spec 8095 629 8097
+ 4327 618
+ 8099 1
= 8100 8074
imp 8101 89
all 8102
imp 8103 89
= 8021 8099
imp 8105 89
all 8106
imp 8107 89
+ 4678 620
= 8038 8109
imp 8110 89
all 8111
imp 8112 89
+ 8109 1
= 8114 5
imp 8115 89
all 8116
imp 8117 89
imp 8118 8052
imp 8113 8119
+ 625 356
spec 8069 8121 8071
spec 8120 8096 8122
= 8070 8121
= 8020 1
imp 8125 8052
spec 110 8070 1298
spec 8126 8121 8127
= 1 8099
addS 625 112
law 8130
refl 8121
law 8132
subst 8129 8121 8070 8131 8133
mp 8124 8128 8134
mp 8108 8123 8135
+ 4327 1
= 8137 4327
imp 8138 89
all 8139
imp 8140 89
+ 4678 1
= 8142 4678
imp 8143 89
all 8144
imp 8145 89
+ 4678 5
= 8114 8147
imp 8148 89
all 8149
imp 8150 89
imp 1328 8151
imp 8146 8152
+ 8055 1
= 8154 8055
imp 8155 89
all 8156
imp 8157 89
+ 8055 17
+ 8159 1
+ 8055 5
= 8160 8161
imp 8162 89
all 8163
imp 8164 89
imp 108 8165
imp 8158 8166
all 8167
+ 6060 1
= 8169 112
imp 8170 89
all 8171
imp 8172 89
+ 6060 17
+ 8174 1
= 8175 135
imp 8176 89
all 8177
imp 8178 89
imp 108 8179
imp 8173 8180
all 8181
all 8182
spec 144 625 1298
spec 8183 625 8184
spec 8168 356 8185
spec 8153 618 8186
spec 92 625 1298
mp 8141 8187 8188
mp 624 8189 1298
mp 8104 8136 8190
mp 8083 8098 8191
+ 1005 1
= 8193 7845
imp 8194 89
all 8195
imp 8196 89
= 8075 1005
imp 8198 89
all 8199
imp 8200 89
= 8089 5205
imp 8202 89
all 8203
imp 8204 89
= 5206 5
imp 8206 89
all 8207
imp 8208 89
imp 8209 8093
imp 8205 8210
+ 8055 1869
+ 8212 1
= 8213 17
imp 8214 89
all 8215
imp 8216 89
= 8213 5
imp 8218 89
all 8219
imp 8220 89
imp 108 8221
imp 8217 8222
all 8223
spec 125 8096 1298
spec 8224 628 8225
spec 8211 629 8226
* 620 168
+ 8228 1
= 8229 1005
imp 8230 89
all 8231
imp 8232 89
= 8075 8228
imp 8234 89
all 8235
imp 8236 89
* 846 356
= 8089 8238
imp 8239 89
all 8240
imp 8241 89
+ 8238 1
= 8243 5
imp 8244 89
all 8245
imp 8246 89
imp 8247 8093
imp 8242 8248
* 618 6
spec 8224 8250 8225
spec 8249 628 8251
= 8096 8250
= 8074 1
imp 8254 8093
spec 110 8096 1298
spec 8255 8250 8256
= 1 8228
mulS 618 5
law 8259
refl 8250
law 8261
subst 8258 8250 8096 8260 8262
mp 8253 8257 8263
mp 8237 8252 8264
= 8243 1171
imp 8266 89
all 8267
imp 8268 89
imp 1309 8269
imp 4677 8270
= 2111 1869
imp 8272 89
all 8273
imp 8274 89
= 5215 1870
imp 8276 89
all 8277
imp 8278 89
imp 108 8279
imp 8275 8280
all 8281
= 5959 112
imp 8283 89
all 8284
imp 8285 89
* 1940 17
+ 8287 1
= 8288 148
imp 8289 89
all 8290
imp 8291 89
imp 108 8292
imp 8286 8293
all 8294
all 8295
spec 157 618 1298
spec 8296 618 8297
spec 8282 6 8298
spec 8271 1 8299
mp 4673 8300 4711
mp 186 8301 1298
mp 8233 8265 8302
mp 8201 8227 8303
= 629 629
spec 8195 17 1298
mp 8305 8306 7959
intro 8307
mp 8197 8304 8308
mp 8079 8192 8309
mp 8035 8073 8310
= 629 626
= 7845 1
imp 8313 8048
spec 110 629 1298
spec 8314 626 8315
= 1 7826
refl 626
law 8318
subst 8317 626 252 1298 8319
subst 8313 252 626 8320 1298
mp 8312 8316 8321
mp 8031 8311 8322
mp 8025 8026 8323
intro 8324
imp 204 89
spec 616 1 1298
spec 615 5 8327
mp 8326 8328 1298
mp 186 8325 8329
intro 8330
dne 8331
intro 8332
intro 8333
intro 8334
gen 8335
gen 8336
gen 8337
gen 8338
gen 8339
gen 8340
mp 639 8019 8341
intro 8342
imp 2479 89
spec 210 1 1298
spec 209 5 8345
imp 345 337
spec 206 5 1298
spec 8347 1 8348
mp 200 8349 1298
mp 204 8346 8350
imp 3897 121
spec 110 5 1298
spec 8352 1 8353
subst 2479 1 5 1298 2481
mp 104 8354 8355
mp 108 1298 8356
intro 8357
mp 8344 8351 8358
intro 8359
gen 8360
gen 8361
mp 617 8343 8362
intro 8363
+ 5 243
= 8365 127
spec 7205 243 1298
* 5 485
+ 17 8368
= 8369 1
spec 1753 243 1754
subst 8370 244 127 7786 8371
mp 8366 8367 8372
intro 8373
mp 7207 1298 8374
intro 8375
gen 8376
mp 247 7778 8377
intro 8378
dne 8379
intro 8380
gen 8381
gen 8382
gen 8383
gen 8384
mp 614 8364 8385
intro 8386
= 7 127
imp 8388 89
all 8389
imp 8390 89
* 6 252
s 8392
* 8393 1
* 7051 17
s 8395
= 8394 8396
imp 8397 89
all 8398
imp 8399 89
imp 8391 8400
all 8401
imp 8402 89
all 8403
imp 204 425
imp 302 8405
all 8406
* 6 569
s 8408
* 8409 1
* 5659 17
s 8411
= 8410 8412
imp 8413 89
all 8414
imp 8415 89
imp 480 8416
all 8417
imp 8418 89
all 8419
imp 8420 89
imp 8407 8421
imp 417 8422
spec 499 17 1298
spec 8423 5 8424
mp 550 8425 1298
mp 557 8426 1298
+ 7056 112
= 5 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 7641 8433
imp 8434 89
imp 756 6706
imp 740 8436
all 8437
all 8438
imp 8439 89
imp 8435 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
s 7780
* 484 252
+ 8447 17
* 8446 8448
+ 252 8449
= 8450 519
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 517 8455
imp 8456 89
* 7082 112
s 8458
* 7081 576
+ 8460 127
* 8459 8461
+ 576 8462
= 8463 578
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 575 8468
imp 8469 89
imp 585 8470
imp 568 8471
all 8472
all 8473
imp 8474 89
imp 8457 8475
imp 8476 89
s 375
* 237 127
+ 8479 5
* 8478 8480
+ 127 8481
spec 8443 8482 1298
= 25 484
imp 8484 89
all 8485
imp 8486 89
imp 121 5887
spec 175 5 1298
spec 8488 237 8489
= 128 484
imp 8491 89
all 8492
imp 8493 89
= 25 127
imp 8495 89
all 8496
imp 8497 89
= 113 252
imp 8499 89
all 8500
imp 8501 89
imp 4189 121
imp 8502 8503
= 128 17
imp 8505 89
all 8506
imp 8507 89
imp 108 692
imp 8508 8509
all 8510
spec 125 5 1298
spec 8511 112 8512
spec 8504 237 8513
mp 8498 8514 1298
+ 1809 1
= 8516 484
imp 8517 89
all 8518
imp 8519 89
= 128 1809
imp 8521 89
all 8522
imp 8523 89
* 51 252
= 2338 8525
imp 8526 89
all 8527
imp 8528 89
+ 8525 1
= 8530 5
imp 8531 89
all 8532
imp 8533 89
imp 8534 4189
imp 8529 8535
= 2370 17
imp 8537 89
all 8538
imp 8539 89
imp 108 6496
imp 8540 8541
all 8542
spec 125 112 1298
spec 8543 1729 8544
spec 8536 237 8545
= 112 1729
imp 4047 4189
spec 110 112 1298
spec 8548 1729 8549
= 1 1809
spec 56 112 1298
refl 1729
law 8553
subst 8551 1729 112 8552 8554
mp 8547 8550 8555
mp 8524 8546 8556
= 128 127
imp 8558 89
all 8559
imp 8560 89
= 289 356
imp 8562 89
all 8563
imp 8564 89
= 289 618
imp 8566 89
all 8567
imp 8568 89
= 8530 625
imp 8570 89
all 8571
imp 8572 89
imp 4189 8573
imp 8569 8574
= 289 620
imp 8576 89
all 8577
imp 8578 89
+ 1718 1
= 8580 1005
imp 8581 89
all 8582
imp 8583 89
imp 108 8584
imp 8579 8585
all 8586
= 8580 148
imp 8588 89
all 8589
imp 8590 89
imp 108 8591
imp 550 8592
all 8593
all 8594
spec 157 51 1298
spec 8595 168 8596
spec 8587 112 8597
spec 8575 112 8598
spec 293 17 1298
mp 8565 8599 8600
spec 92 112 1298
mp 8561 8601 8602
mp 8520 8557 8603
mp 8494 8515 8604
mp 8487 8490 8605
mp 517 1298 8606
* 1 8480
+ 8608 127
* 8609 238
+ 8610 5
= 8482 8611
spec 8452 8609 1298
s 527
* 8614 8448
+ 252 8615
* 1 8448
+ 8617 252
* 8618 485
+ 8619 17
= 8616 8620
s 7642
* 7050 569
+ 8623 5
* 8622 8624
+ 569 8625
* 1 8624
+ 8627 569
* 8628 7051
+ 8629 5
= 8626 8630
all 8631
s 7665
* 7081 17
+ 8634 5
* 8633 8635
+ 17 8636
* 1 8635
+ 8638 17
* 8639 7082
+ 8640 5
= 8637 8641
all 8642
all 8643
spec 512 237 1298
spec 8644 127 8645
spec 8632 5 8646
spec 8621 1 8647
mp 8612 8613 8648
intro 8649
mp 8454 8607 8650
intro 8651
mp 8457 1298 8652
= 7720 8462
imp 8654 89
all 8655
imp 8656 89
* 6222 1
= 8658 5
imp 8659 89
all 8660
imp 8661 89
+ 747 5
= 8663 6259
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 6258 8668
imp 8669 89
imp 8662 8670
imp 6266 8671
+ 8623 112
* 8396 8673
= 169 6268
imp 8675 89
all 8676
imp 8677 89
+ 6273 17
= 780 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8678 8684
imp 8685 89
* 6268 1
= 8687 5
imp 8688 89
all 8689
imp 8690 89
+ 780 5
= 8692 8679
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8678 8697
imp 8698 89
imp 8691 8699
imp 8686 8700
all 8701
= 169 6823
imp 8703 89
all 8704
imp 8705 89
+ 6828 17
= 1466 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8706 8712
imp 8713 89
* 6823 1
= 8715 5
imp 8716 89
all 8717
imp 8718 89
+ 1466 5
= 8720 8707
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8706 8725
imp 8726 89
imp 8719 8727
imp 8714 8728
all 8729
all 8730
= 1521 519
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 517 8736
imp 8737 89
+ 1521 5
= 8739 519
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 517 8744
imp 8745 89
imp 531 8746
imp 8738 8747
all 8748
all 8749
all 8750
spec 545 569 1298
spec 8751 252 8752
spec 8731 5 8753
spec 8702 1 8754
spec 8672 8674 8755
mp 585 8756 1298
= 7720 8459
imp 8758 89
all 8759
imp 8760 89
* 846 576
s 8762
* 8763 127
s 8764
= 8658 8765
imp 8766 89
all 8767
imp 8768 89
* 8765 5
= 8658 8770
imp 8771 89
all 8772
imp 8773 89
imp 8769 8774
= 8687 17
imp 8776 89
all 8777
imp 8778 89
= 8687 69
imp 8780 89
all 8781
imp 8782 89
imp 8779 8783
all 8784
spec 322 8393 1298
spec 8785 8396 8786
spec 8775 8673 8787
= 7 569
imp 8789 89
all 8790
imp 8791 89
* 6 576
s 8793
* 8794 1
= 8795 8765
imp 8796 89
all 8797
imp 8798 89
imp 8792 8799
spec 8800 5 1298
mp 568 8801 1298
mp 8761 8788 8802
mp 8657 8757 8803
intro 8804
intro 8805
gen 8806
gen 8807
mp 8474 8653 8808
intro 8809
mp 8477 8483 8810
intro 8811
mp 8445 1298 8812
intro 8813
gen 8814
mp 8404 8427 8815
intro 8816
dne 8817
intro 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
mp 609 8387 8825
intro 8826
mp 517 1298 1298
intro 8828
intro 8829
mp 525 1298 8830
intro 8831
dne 8832
mp 517 1298 8833
mp 523 1298 1298
intro 8835
intro 8836
mp 525 1298 8837
intro 8838
dne 8839
+ 569 17
= 8841 8428
imp 8842 89
all 8843
imp 8844 89
= 7642 17
imp 8846 89
all 8847
+ 576 112
+ 7087 127
= 8849 8850
imp 8851 89
all 8852
imp 8853 89
* 8 7051
+ 8855 112
= 8841 8856
spec 8852 8 1298
* 18 7082
+ 8859 127
= 3514 8860
* 5 7051
+ 8862 112
= 1 576
refl 569
law 8865
subst 8864 569 8863 1298 8866
* 17 7082
+ 8868 127
+ 8869 1
= 8870 8860
* 7082 5
= 1 8872
refl 7642
law 8874
subst 8873 7642 17 1298 8875
subst 1618 17 7642 8876 1620
+ 8869 8872
= 8878 1
* 127 252
* 1 8880
* 5 8880
+ 253 112
+ 8882 8883
+ 5 8884
+ 1932 8885
+ 8881 8886
+ 1 8887
= 1 8860
= 8860 1
+ 8882 253
+ 5 8891
+ 1932 8892
+ 8881 8893
+ 1 8894
+ 8895 112
* 252 569
* 5 8897
* 17 8897
+ 8899 4048
+ 17 8900
+ 911 8901
+ 8898 8902
+ 5 8903
+ 8904 127
= 8905 1
+ 8894 112
+ 1 8907
+ 8903 127
+ 5 8909
= 8910 8
= 8909 1
+ 8893 112
+ 8881 8913
+ 8902 127
+ 8898 8915
+ 8898 1
= 8916 8917
= 8915 1
+ 8892 112
+ 1932 8920
+ 8901 127
+ 911 8922
+ 911 1
= 8923 8924
= 8922 1
+ 8891 112
+ 5 8927
+ 8900 127
+ 17 8929
= 8930 25
+ 8900 1
+ 4048 1
+ 8899 8933
= 8932 8934
* 569 576
* 112 8936
+ 8937 5
+ 8938 1
+ 8937 8
= 8939 8940
all 8941
spec 23 8882 1298
spec 8942 253 8943
spec 8935 112 8944
refl 8928
law 8946
subst 8931 8927 8884 8945 8947
+ 8901 1
+ 17 8932
= 8949 8950
+ 112 8
= 159 8952
all 8953
spec 23 5 1298
spec 8954 8891 8955
spec 8951 112 8956
subst 8926 8928 8885 8948 8957
refl 8921
law 8959
subst 8925 8920 8885 8958 8960
+ 8902 1
+ 911 8949
= 8962 8963
* 17 576
+ 8965 5
+ 8966 1
+ 8965 8
= 8967 8968
all 8969
spec 23 1932 1298
spec 8970 8892 8971
spec 8964 112 8972
subst 8919 8921 8886 8961 8973
refl 8914
law 8975
subst 8918 8913 8886 8974 8976
+ 8903 1
+ 8898 8962
= 8978 8979
* 17 8936
+ 8981 5
+ 8982 1
+ 8981 8
= 8983 8984
all 8985
spec 23 8881 1298
spec 8986 8893 8987
spec 8980 112 8988
subst 8912 8914 8887 8977 8989
refl 8908
law 8991
subst 8911 8907 8887 8990 8992
+ 8904 1
+ 5 8978
= 8994 8995
spec 23 1 1298
spec 22 8894 8997
spec 8996 112 8998
subst 8906 8908 8888 8993 8999
= 8860 5161
= 8859 1
+ 8880 252
+ 51 9003
* 13 9004
+ 5 17
+ 8897 569
+ 51 9007
* 9006 9008
= 9009 1
+ 8881 1932
+ 1 9011
+ 9012 8892
+ 8898 911
+ 5 9014
+ 9015 8901
= 9016 1
+ 9011 8892
+ 1 9018
+ 9014 8901
+ 5 9020
= 9021 8
+ 9014 1
+ 8898 8924
= 9023 9024
spec 8986 1932 8987
spec 9025 8892 9026
refl 9019
law 9028
subst 9022 9018 8894 9027 9029
+ 9015 1
+ 5 9023
= 9031 9032
spec 22 9011 8997
spec 9033 8892 9034
subst 9017 9019 8895 9030 9035
* 1 9004
* 5 9004
+ 9037 9038
* 5 9008
* 17 9008
+ 9040 9041
= 9042 1
+ 9012 9038
+ 9015 9041
= 9045 9031
= 9041 1
* 5 51
* 5 9003
+ 9048 9049
* 17 51
* 17 9007
+ 9051 9052
= 9053 1
+ 5 9049
+ 17 9052
= 9056 25
+ 8897 1
* 17 9058
+ 8899 70
= 9059 9060
* 112 8
+ 148 311
= 9062 9063
all 9064
spec 74 5 1298
spec 9065 8880 9066
spec 9061 252 9067
refl 9055
law 9069
subst 9057 9049 8891 9068 9070
+ 1 9052
= 9053 9072
refl 9050
law 9074
subst 9073 9048 5 3190 9075
subst 9054 9055 8892 9071 9076
* 17 289
+ 9051 70
= 9078 9079
spec 9065 51 9066
spec 9080 9003 9081
subst 9047 9050 8892 9077 9082
refl 9044
law 9084
subst 9046 9038 8892 9083 9085
+ 1 9041
= 9042 9087
= 9040 1
* 1 9003
+ 52 9090
* 5 9007
+ 9048 9092
= 9093 1
+ 1 9090
+ 5 9092
= 9096 8
* 5 9058
+ 8898 59
= 9098 9099
spec 74 1 1298
spec 73 8880 9101
spec 9100 252 9102
refl 9095
law 9104
subst 9097 9090 9011 9103 9105
+ 1 9092
= 9093 9107
spec 53 1 1298
refl 9091
law 9110
subst 9108 52 1 9109 9111
subst 9094 9095 9012 9106 9112
* 5 289
+ 9048 59
= 9114 9115
spec 73 51 9101
spec 9116 9003 9117
subst 9089 9091 9012 9113 9118
refl 9039
law 9120
subst 9088 9037 9012 9119 9121
subst 9043 9044 9013 9086 9122
* 9006 1
+ 59 70
= 9124 9125
spec 80 1 1298
spec 79 5 9127
spec 9126 9004 9128
subst 9010 9039 9013 9123 9129
subst 9010 9013 8895 9036 9130
* 13 7051
* 9006 7082
= 9133 9124
= 7082 1
+ 9003 51
+ 9007 51
= 9137 1
+ 51 252
+ 8880 9139
+ 8897 289
+ 51 9058
= 9141 9142
+ 8936 8
+ 8936 1
+ 5 9145
= 9144 9146
all 9147
spec 34 8880 1298
spec 9148 51 9149
spec 9143 252 9150
+ 8880 3556
+ 569 51
+ 8897 9153
= 9154 9058
+ 1 569
= 2370 9156
spec 15 252 1298
spec 9157 51 9158
refl 9152
law 9160
subst 9155 3556 9139 9159 9161
+ 9007 1
+ 8897 2370
= 9163 9164
+ 8936 5
+ 9166 1
= 9167 9144
all 9168
spec 23 8880 1298
spec 9169 252 9170
spec 9165 51 9171
subst 9138 9152 9140 9162 9172
subst 9138 9140 9004 9151 9173
s 9003
= 1 9137
+ 9003 0
s 9177
+ 9007 0
s 9179
= 9180 193
add0 9003
law 9182
refl 9178
law 9184
subst 9181 9177 9003 9183 9185
addS 9003 0
law 9187
subst 9138 9178 9175 9186 9188
refl 9136
law 9190
subst 9176 9136 9175 9189 9191
= 7082 193
= 7081 1
* 3542 252
* 9139 569
= 9196 1
+ 252 8880
spec 9157 8880 9158
+ 8525 8880
* 51 569
+ 9201 8897
+ 1 8897
= 9202 9203
spec 56 252 1298
refl 9200
law 9206
subst 9204 8525 252 9205 9207
* 9139 1
+ 55 1931
= 9209 9210
spec 5153 127 5154
spec 9211 252 9212
subst 9197 9200 9198 9208 9213
subst 9197 9198 9003 9199 9214
= 7081 3286
= 620 1
= 1 3556
= 3556 1
= 3101 193
add0 127
law 9221
refl 5168
law 9223
subst 9220 5167 127 9222 9224
addS 127 0
law 9226
subst 9219 5168 618 9225 9227
refl 3554
law 9229
subst 9218 3554 618 9228 9230
subst 9217 3554 3542 3559 9231
refl 7050
law 9233
subst 9216 618 3542 9232 9234
subst 9194 9195 9003 9215 9235
refl 7051
law 9237
subst 9193 7050 9003 9236 9238
subst 9135 9175 9136 9192 9239
subst 9135 9136 9004 9174 9240
refl 9132
law 9242
subst 9134 7051 9004 9241 9243
= 8859 7087
spec 1753 1 1754
refl 8855
law 9247
subst 9245 8 13 9246 9248
subst 9002 9132 9005 9244 9249
subst 9002 9005 8895 9131 9250
refl 8856
law 9252
subst 9001 8855 8895 9251 9253
subst 8890 8896 8888 9000 9254
subst 8889 8856 8888 9255 9253
+ 8885 9012
+ 4048 127
+ 8899 9258
+ 17 9259
+ 9260 9015
= 9261 1
+ 1932 8884
+ 8881 9263
+ 1 9264
+ 5 9265
+ 911 9259
+ 8898 9267
+ 5 9268
+ 17 9269
= 9270 1
+ 5 9264
+ 1 9272
+ 17 9268
+ 5 9274
= 9275 8
= 9274 1
+ 5 9263
+ 8881 9278
+ 17 9267
+ 8898 9280
= 9281 8917
+ 17 8924
+ 911 25
= 9283 9284
+ 5 113
= 8952 9286
all 9287
spec 34 5 1298
spec 9288 1932 9289
spec 9285 8884 9290
refl 9279
law 9292
subst 9282 9278 8886 9291 9293
+ 17 8917
+ 8898 25
= 9295 9296
spec 9288 8881 9289
spec 9297 9263 9298
subst 9277 9279 8887 9294 9299
refl 9273
law 9301
subst 9276 9272 8887 9300 9302
spec 9288 1 9289
spec 32 9264 9304
subst 9271 9273 8888 9303 9305
+ 8884 9012
+ 5 9307
+ 9259 9015
+ 17 9309
= 9310 25
= 9309 1
+ 1932 8883
+ 8881 9313
+ 1 9314
+ 8882 9315
+ 911 9258
+ 8898 9317
+ 5 9318
+ 8899 9319
= 9320 1
+ 8882 9314
+ 1 9322
+ 8899 9318
+ 5 9324
= 9325 8
= 9324 1
+ 8882 9313
+ 8881 9328
+ 8899 9317
+ 8898 9330
= 9331 8917
+ 8899 8924
+ 8899 1
+ 911 9334
= 9333 9335
+ 8937 1
+ 5 9337
= 8940 9338
all 9339
spec 34 8882 1298
spec 9340 1932 9341
spec 9336 8883 9342
refl 9329
law 9344
subst 9332 9328 9263 9343 9345
+ 8899 8917
+ 8898 9334
= 9347 9348
spec 9340 8881 9341
spec 9349 9313 9350
subst 9327 9329 9264 9346 9351
refl 9323
law 9353
subst 9326 9322 9264 9352 9354
+ 8899 8
+ 5 9334
= 9356 9357
spec 9340 1 9341
spec 9358 9314 9359
subst 9321 9323 9265 9355 9360
+ 8883 9012
+ 8882 9362
+ 9258 9015
+ 8899 9364
= 9365 9334
= 9364 1
+ 1932 112
+ 8881 9368
+ 1 9369
+ 253 9370
+ 911 127
+ 8898 9372
+ 5 9373
+ 4048 9374
= 9375 1
+ 253 9369
+ 1 9377
+ 4048 9373
+ 5 9379
= 9380 8
= 9379 1
+ 253 9368
+ 8881 9383
+ 4048 9372
+ 8898 9385
= 9386 8917
+ 4048 8924
+ 911 8933
= 9388 9389
+ 5284 8
+ 5284 1
+ 5 9392
= 9391 9393
all 9394
spec 34 253 1298
spec 9395 1932 9396
spec 9390 112 9397
refl 9384
law 9399
subst 9387 9383 9313 9398 9400
+ 4048 8917
+ 8898 8933
= 9402 9403
spec 9395 8881 9396
spec 9404 9368 9405
subst 9382 9384 9314 9401 9406
refl 9378
law 9408
subst 9381 9377 9314 9407 9409
+ 4048 8
+ 5 8933
= 9411 9412
spec 9395 1 9396
spec 9413 9369 9414
subst 9376 9378 9315 9410 9415
+ 112 9012
+ 253 9417
+ 127 9015
+ 4048 9419
= 9420 8933
= 9419 1
+ 112 9011
+ 1 9423
+ 127 9014
+ 5 9425
= 9426 8
= 9425 1
+ 112 1932
+ 8881 9429
+ 127 911
+ 8898 9431
= 9432 8917
spec 5162 1932 5163
refl 9430
law 9435
subst 9433 9429 9368 9434 9436
+ 127 8917
+ 8898 128
= 9438 9439
+ 252 8
+ 5 2338
= 9441 9442
all 9443
spec 34 112 1298
spec 9444 8881 9445
spec 9440 1932 9446
subst 9428 9430 9369 9437 9447
refl 9424
law 9449
subst 9427 9423 9369 9448 9450
spec 9444 1 9445
spec 3549 9011 9452
subst 9422 9424 9370 9451 9453
refl 9418
law 9455
subst 9421 9417 9370 9454 9456
+ 9258 1
+ 4048 128
= 9458 9459
+ 5284 5
+ 9461 1
= 9462 9391
all 9463
spec 23 253 1298
spec 9464 112 9465
spec 9460 9012 9466
subst 9367 9418 9371 9457 9467
subst 9367 9371 9315 9416 9468
refl 9363
law 9470
subst 9366 9362 9315 9469 9471
+ 9259 1
+ 8899 9458
= 9473 9474
spec 8942 8883 8943
spec 9475 9012 9476
subst 9312 9363 9316 9472 9477
subst 9312 9316 9265 9361 9478
refl 9308
law 9480
subst 9311 9307 9265 9479 9481
+ 9260 1
+ 17 9473
= 9483 9484
spec 8954 8884 8955
spec 9485 9012 9486
subst 9262 9308 9266 9482 9487
subst 9262 9266 8888 9306 9488
+ 8885 7642
+ 9260 8872
= 9491 9483
= 8872 1
* 9004 1
* 9008 5
= 9495 1
* 9003 1
+ 55 9497
* 9007 5
+ 218 9499
= 9500 1
+ 1 9497
+ 5 9499
= 9503 8
= 9499 1
* 8880 1
+ 9506 1931
* 8897 5
+ 9508 1831
= 9509 1
+ 8881 1931
+ 8898 1831
= 9512 8917
* 569 1
= 9514 3286
spec 66 252 1298
spec 9515 1 9516
refl 9511
law 9518
subst 9513 1931 1932 9517 9519
+ 1 1831
= 9509 9521
= 9508 1
* 127 1932
* 252 911
= 9525 1
* 3420 252
* 253 1
* 5 1931
= 9528 9529
spec 85 127 3416
spec 9530 252 9531
* 2518 252
* 3431 569
= 9534 3286
spec 1933 1 1934
refl 9533
law 9537
subst 9535 2518 3420 9536 9538
= 1 9534
* 1831 1
* 569 59
= 9541 9542
all 9543
spec 86 127 1298
spec 9544 1 9545
spec 3434 252 9546
subst 9540 9533 9524 9547 9538
subst 9526 9533 9527 9539 9548
subst 9526 9527 8881 9532 9549
* 127 1931
* 252 1831
= 9552 1931
refl 9551
law 9554
subst 9553 1931 1932 9517 9555
* 8897 1
* 252 9514
= 9557 9558
spec 9544 252 9545
spec 9559 1 9560
subst 9523 9551 9524 9556 9561
subst 9523 9524 8881 9550 9562
refl 9507
law 9564
subst 9522 9506 8881 9563 9565
subst 9510 9511 9011 9520 9566
* 9007 1
+ 9557 9514
= 9568 9569
* 9166 1
* 8936 1
+ 9572 59
= 9571 9573
all 9574
spec 80 8880 1298
spec 9575 252 9576
spec 9570 1 9577
subst 9505 9507 9011 9567 9578
refl 9502
law 9580
subst 9504 9497 9011 9579 9581
+ 1 9499
= 9500 9583
refl 9498
law 9585
subst 9584 55 1 1653 9586
subst 9501 9502 9012 9582 9587
* 9008 1
+ 55 9568
= 9589 9590
spec 5153 9003 5154
spec 9591 1 9592
subst 9496 9498 9012 9588 9593
= 8872 64
subst 9595 7051 9004 9241 8875
subst 9493 9494 9012 9594 9596
refl 9490
law 9598
subst 9492 7642 9012 9597 9599
+ 1 8872
= 8878 9601
= 8869 1
= 8869 5161
= 8868 1
= 8868 70
refl 8862
law 9607
subst 9606 7051 9004 9241 9608
subst 9605 9038 8892 9083 9609
refl 8863
law 9611
subst 9604 8862 8892 9610 9612
subst 9603 8920 8885 8958 9613
+ 8863 7642
refl 9615
law 9616
subst 9602 8863 8885 9614 9617
subst 8879 9490 9257 9600 9618
subst 8879 9257 8888 9489 9619
subst 8879 8888 8856 9256 9620
subst 8871 7642 17 8877 9621
subst 8861 8863 569 8867 9622
mp 8857 8858 9623
intro 9624
mp 8854 1298 9625
intro 9626
gen 9627
mp 8848 1298 9628
intro 9629
dne 9630
mp 8845 1298 9631
intro 9632
gen 9633
mp 522 8840 9634
intro 9635
dne 9636
mp 536 8834 9637
intro 9638
intro 9639
intro 9640
gen 9641
gen 9642
gen 9643
gen 9644
gen 9645
mp 546 8827 9646
intro 9647
+ 3097 17
* 723 9649
+ 112 9650
= 9651 1
* 1 4979
* 17 112
* 1 9654
* 112 112
* 17 9656
* 1 9657
+ 17 9654
+ 5 9659
+ 9658 9660
+ 9655 9661
+ 9653 9662
+ 64 9663
* 5 9649
+ 9665 112
* 9666 618
+ 9667 17
= 1 9668
= 9668 1
+ 9658 9659
+ 9655 9671
+ 9653 9672
+ 64 9673
+ 9674 5
* 5 17
* 5 4984
* 5 1654
* 127 127
* 112 9679
* 5 9680
+ 112 1654
+ 9681 9682
+ 9678 9683
+ 9677 9684
+ 9676 9685
+ 9686 17
= 9687 1
+ 9673 5
+ 64 9689
+ 9685 17
+ 9676 9691
+ 9676 1
= 9692 9693
= 9691 1
+ 9672 5
+ 9653 9696
+ 9684 17
+ 9677 9698
+ 9677 1
= 9699 9700
= 9698 1
+ 9671 5
+ 9655 9703
+ 9683 17
+ 9678 9705
+ 9678 1
= 9706 9707
= 9705 1
+ 9659 5
+ 9658 9710
+ 9682 17
+ 9681 9712
+ 9681 1
= 9713 9714
= 9712 1
+ 5 9654
+ 17 9717
+ 112 25
+ 17 113
= 9719 9720
spec 3550 5 3551
spec 9721 9654 9722
+ 9654 5
+ 17 9724
+ 1654 17
+ 112 9726
= 9727 113
+ 1654 1
+ 1 1654
= 9729 9730
spec 15 9654 1298
spec 9731 5 9732
refl 9725
law 9734
subst 9728 9724 9717 9733 9735
+ 9682 1
+ 112 9729
= 9737 9738
spec 3569 9654 3570
spec 9739 5 9740
subst 9716 9725 9718 9736 9741
subst 9716 9718 9660 9723 9742
refl 9711
law 9744
subst 9715 9710 9660 9743 9745
+ 9683 1
+ 9681 9737
= 9747 9748
* 252 252
* 127 9750
* 17 9751
+ 9752 5
+ 9753 1
+ 9752 8
= 9754 9755
all 9756
spec 23 9658 1298
spec 9757 9659 9758
spec 9749 5 9759
subst 9709 9711 9661 9746 9760
refl 9704
law 9762
subst 9708 9703 9661 9761 9763
+ 9684 1
+ 9678 9747
= 9765 9766
* 17 8880
+ 9768 5
+ 9769 1
+ 9768 8
= 9770 9771
all 9772
spec 23 9655 1298
spec 9773 9671 9774
spec 9767 5 9775
subst 9702 9704 9662 9764 9776
refl 9697
law 9778
subst 9701 9696 9662 9777 9779
+ 9685 1
+ 9677 9765
= 9781 9782
* 17 854
+ 9784 5
+ 9785 1
+ 9784 8
= 9786 9787
all 9788
spec 23 9653 1298
spec 9789 9672 9790
spec 9783 5 9791
subst 9695 9697 9663 9780 9792
refl 9690
law 9794
subst 9694 9689 9663 9793 9795
+ 9686 1
+ 9676 9781
= 9797 9798
+ 9724 1
+ 9654 8
= 9800 9801
all 9802
spec 23 64 1298
spec 9803 9673 9804
spec 9799 5 9805
subst 9688 9690 9664 9796 9806
= 9668 42
= 9667 1
+ 9655 17
+ 64 9810
* 9811 3488
+ 9678 112
+ 9676 9813
* 9814 3542
= 9815 1
+ 64 9653
+ 9817 9672
+ 9676 9677
+ 9819 1
+ 9676 9700
= 9820 9821
spec 9803 9653 9804
spec 9822 9672 9823
* 64 3488
* 9810 3488
+ 9825 9826
* 9676 3542
* 9813 3542
+ 9828 9829
= 9830 1
+ 9817 9826
+ 9819 9829
= 9833 9820
= 9829 1
+ 9655 9658
+ 9836 9659
+ 9678 9681
+ 9838 1
+ 9678 9714
= 9839 9840
spec 9773 9658 9774
spec 9841 9659 9842
* 9655 3488
* 17 3488
+ 9844 9845
* 9678 3542
* 112 3542
+ 9847 9848
= 9849 1
+ 9836 9845
+ 9838 9848
= 9852 9839
= 9848 1
+ 9051 9654
* 112 51
+ 9856 1654
= 9857 9730
spec 53 17 1298
refl 9855
law 9860
subst 9858 9051 17 9859 9861
* 112 289
+ 9856 311
= 9863 9864
* 127 8
+ 1823 2518
= 9866 9867
all 9868
spec 74 17 1298
spec 9869 51 9870
spec 9865 112 9871
subst 9854 9855 9659 9862 9872
refl 9851
law 9874
subst 9853 9845 9659 9873 9875
+ 1 9848
= 9849 9877
= 9847 1
* 9655 51
* 9655 112
+ 9880 9881
* 9678 51
* 9678 127
+ 9883 9884
= 9885 1
+ 9655 9881
+ 9678 9884
= 9888 9707
= 9884 1
* 9654 112
* 1 9891
* 1654 127
* 5 9893
= 9894 59
* 1654 1
* 112 2518
= 9896 9897
all 3430
spec 86 17 1298
spec 9899 112 9900
spec 9898 112 9901
refl 9892
law 9903
subst 9895 9891 9657 9902 9904
* 9678 1
* 5 9896
= 9906 9907
spec 85 9654 3416
spec 9908 112 9909
subst 9890 9892 9658 9905 9910
refl 9887
law 9912
subst 9889 9881 9658 9911 9913
+ 1 9884
= 9885 9915
spec 53 9655 1298
refl 9882
law 9918
subst 9916 9880 9655 9917 9919
subst 9886 9887 9836 9914 9920
* 9678 289
+ 9883 9906
= 9922 9923
* 9768 8
* 9768 5
* 9768 1
+ 9926 9927
= 9925 9928
all 9929
spec 74 9655 1298
spec 9930 51 9931
spec 9924 112 9932
subst 9879 9882 9836 9921 9933
refl 9846
law 9935
subst 9878 9844 9836 9934 9936
subst 9850 9851 9837 9876 9937
* 9813 1
+ 9906 311
= 9939 9940
* 9769 1
+ 9927 59
= 9942 9943
all 9944
spec 80 9655 1298
spec 9945 17 9946
spec 9941 3488 9947
subst 9835 9846 9837 9938 9948
subst 9835 9837 9672 9843 9949
refl 9832
law 9951
subst 9834 9826 9672 9950 9952
+ 1 9829
= 9830 9954
= 9828 1
* 64 51
* 64 112
+ 9957 9958
* 9676 51
* 9676 127
+ 9960 9961
= 9962 1
+ 64 9958
+ 9676 9961
= 9965 9693
* 9676 1
* 5 70
= 9967 9968
spec 85 5 3416
spec 9969 112 9970
refl 9964
law 9972
subst 9966 9958 9653 9971 9973
+ 1 9961
= 9962 9975
spec 53 64 1298
refl 9959
law 9978
subst 9976 9957 64 9977 9979
subst 9963 9964 9817 9974 9980
* 9676 289
+ 9960 9967
= 9982 9983
* 9654 8
* 9654 5
* 9654 1
+ 9986 9987
= 9985 9988
all 9989
spec 74 64 1298
spec 9990 51 9991
spec 9984 112 9992
subst 9956 9959 9817 9981 9993
refl 9827
law 9995
subst 9955 9825 9817 9994 9996
subst 9831 9832 9818 9953 9997
* 9814 1
+ 9967 9939
= 9999 10000
* 9724 1
+ 9987 59
= 10002 10003
all 10004
spec 80 64 1298
spec 10005 9810 10006
spec 10001 3488 10007
subst 9816 9827 9818 9998 10008
subst 9816 9818 9674 9824 10009
* 9811 356
* 9814 618
= 10012 9999
refl 10011
law 10014
subst 10013 356 3488 5181 10015
* 1 618
= 9667 10017
= 9666 1
+ 64 9655
+ 10020 17
+ 9676 9678
+ 10022 1
+ 9676 9707
= 10023 10024
spec 9803 9655 9804
spec 10025 17 10026
= 9666 3514
= 9665 1
* 1 9717
* 5 25
+ 9676 59
= 10031 10032
spec 73 5 9101
spec 10033 9654 10034
= 9665 59
= 9649 1
= 9649 42
spec 3421 17 3422
refl 502
law 10040
subst 10038 406 9654 10039 10041
subst 10037 9724 9717 9733 10042
refl 505
law 10044
subst 10036 502 9717 10043 10045
subst 10029 10030 10020 10035 10046
refl 506
law 10048
subst 10028 505 10020 10047 10049
subst 10019 10021 9811 10027 10050
refl 507
law 10052
subst 10018 506 9811 10051 10053
subst 9809 10011 9812 10016 10054
subst 9809 9812 9674 10010 10055
refl 508
law 10057
subst 9808 507 9674 10056 10058
subst 9670 9675 9664 9807 10059
subst 9669 508 9664 10060 10058
+ 9658 9717
+ 9655 10062
+ 9653 10063
+ 64 10064
+ 17 10065
+ 17 1654
+ 9681 10067
+ 9678 10068
+ 9677 10069
+ 9676 10070
+ 112 10071
= 10072 1
+ 17 10064
+ 64 10074
+ 112 10070
+ 9676 10076
= 10077 9693
= 10076 1
+ 17 10063
+ 9653 10080
+ 112 10069
+ 9677 10082
= 10083 9700
= 10082 1
+ 17 10062
+ 9655 10086
+ 112 10068
+ 9678 10088
= 10089 9707
= 10088 1
+ 9658 9718
+ 112 10067
+ 9681 10093
= 10094 9714
refl 10092
law 10096
subst 10095 9718 9660 9723 10097
+ 112 9714
+ 9681 113
= 10099 10100
spec 3550 9658 3551
spec 10101 9717 10102
subst 10091 10092 9661 10098 10103
refl 10087
law 10105
subst 10090 10086 9661 10104 10106
+ 112 9707
+ 9678 113
= 10108 10109
spec 3550 9655 3551
spec 10110 10062 10111
subst 10085 10087 9662 10107 10112
refl 10081
law 10114
subst 10084 10080 9662 10113 10115
+ 112 9700
+ 9677 113
= 10117 10118
spec 3550 9653 3551
spec 10119 10063 10120
subst 10079 10081 9663 10116 10121
refl 10075
law 10123
subst 10078 10074 9663 10122 10124
+ 112 9693
+ 9676 113
= 10126 10127
spec 3550 64 3551
spec 10128 10064 10129
subst 10073 10075 9664 10125 10130
= 9651 113
= 9650 1
+ 1 1032
+ 51 10134
* 10135 9717
+ 5 1714
+ 51 10137
* 10138 10067
= 10139 1
+ 9653 9836
+ 64 10141
+ 9717 10142
+ 9677 9838
+ 9676 10144
+ 10067 10145
= 10146 1
+ 9658 9654
+ 9655 10148
+ 9653 10149
+ 64 10150
+ 5 10151
+ 9681 1654
+ 9678 10153
+ 9677 10154
+ 9676 10155
+ 17 10156
= 10157 1
+ 5 10150
+ 64 10159
+ 17 10155
+ 9676 10161
= 10162 9693
= 10161 1
+ 5 10149
+ 9653 10165
+ 17 10154
+ 9677 10167
= 10168 9700
= 10167 1
+ 5 10148
+ 9655 10171
+ 17 10153
+ 9678 10173
= 10174 9707
+ 17 9714
+ 9681 25
= 10176 10177
spec 9288 9658 9289
spec 10178 9654 10179
refl 10172
law 10181
subst 10175 10171 10062 10180 10182
+ 17 9707
+ 9678 25
= 10184 10185
spec 9288 9655 9289
spec 10186 10148 10187
subst 10170 10172 10063 10183 10188
refl 10166
law 10190
subst 10169 10165 10063 10189 10191
+ 17 9700
+ 9677 25
= 10193 10194
spec 9288 9653 9289
spec 10195 10149 10196
subst 10164 10166 10064 10192 10197
refl 10160
law 10199
subst 10163 10159 10064 10198 10200
+ 17 9693
+ 9676 25
= 10202 10203
spec 9288 64 9289
spec 10204 10150 10205
subst 10158 10160 10065 10201 10206
+ 9654 10142
+ 5 10208
+ 1654 10145
+ 17 10210
= 10211 25
= 10210 1
+ 9654 10141
+ 64 10214
+ 1654 10144
+ 9676 10216
= 10217 9693
= 10216 1
+ 9654 9836
+ 9653 10220
+ 1654 9838
+ 9677 10222
= 10223 9700
= 10222 1
+ 9654 9658
+ 9655 10226
+ 1654 9681
+ 9678 10228
= 10229 9707
spec 9731 9658 9732
refl 10227
law 10232
subst 10230 10226 10148 10231 10233
+ 1654 9707
+ 9678 9729
= 10235 10236
+ 8880 8
+ 8880 1
+ 5 10239
= 10238 10240
all 10241
spec 34 9654 1298
spec 10242 9655 10243
spec 10237 9658 10244
subst 10225 10227 10149 10234 10245
refl 10221
law 10247
subst 10224 10220 10149 10246 10248
+ 1654 9700
+ 9677 9729
= 10250 10251
spec 10242 9653 10243
spec 10252 9836 10253
subst 10219 10221 10150 10249 10254
refl 10215
law 10256
subst 10218 10214 10150 10255 10257
+ 1654 9693
+ 9676 9729
= 10259 10260
spec 10242 64 10243
spec 10261 10141 10262
subst 10213 10215 10151 10258 10263
refl 10209
law 10265
subst 10212 10208 10151 10264 10266
+ 10067 1
+ 17 9729
= 10268 10269
spec 8954 9654 8955
spec 10270 10142 10271
subst 10147 10209 10152 10267 10272
subst 10147 10152 10065 10207 10273
* 51 9717
* 10134 9717
+ 10275 10276
* 51 10067
* 10137 10067
+ 10278 10279
= 10280 1
+ 9717 10276
+ 10067 10279
= 10283 10268
= 10279 1
+ 9653 9658
+ 10020 10286
+ 9677 9681
+ 10022 10288
= 10289 1
+ 9655 10286
+ 64 10291
+ 9678 10288
+ 9676 10293
= 10294 9693
+ 9678 9700
+ 9677 9707
= 10296 10297
+ 9768 1
+ 5 10299
= 9771 10300
all 10301
spec 34 9655 1298
spec 10302 9653 10303
spec 10298 9658 10304
refl 10292
law 10306
subst 10295 10291 10141 10305 10307
spec 10025 10286 10026
subst 10290 10292 10142 10308 10309
* 1032 9717
+ 10030 10311
* 5 10067
* 1714 10067
+ 10313 10314
= 10315 1
+ 10020 10311
+ 10022 10314
= 10318 10023
= 10314 1
* 1032 5
* 1032 9654
+ 10321 10322
* 1714 17
* 1714 1654
+ 10324 10325
= 10326 1
+ 9653 10322
+ 9677 10325
= 10329 9700
= 10325 1
* 112 9654
* 1 10332
* 127 1654
* 5 10334
= 10335 59
= 10334 1
* 406 112
* 3097 127
= 10339 3420
refl 10338
law 10341
subst 10340 406 9654 10039 10342
= 1 10339
* 3097 1
* 127 311
= 10345 10346
spec 3435 17 3436
spec 10347 112 10348
subst 10344 10338 10332 10349 10342
subst 10337 10338 9891 10343 10350
subst 10337 9891 9657 9902 10351
refl 10333
law 10353
subst 10336 10332 9657 10352 10354
spec 3415 9654 3417
subst 10331 10333 9658 10355 10356
refl 10328
law 10358
subst 10330 10322 9658 10357 10359
+ 1 10325
= 10326 10361
= 10324 1
* 1 148
* 5 146
= 10365 59
refl 10364
law 10367
subst 10366 148 4979 4992 10368
spec 3415 5 3417
subst 10363 10364 9653 10369 10370
refl 10323
law 10372
subst 10362 10321 9653 10371 10373
subst 10327 10328 10286 10360 10374
* 1714 25
+ 10324 3413
= 10376 10377
* 1691 8
* 1691 5
* 1691 1
+ 10380 10381
= 10379 10382
all 10383
spec 74 1032 1298
spec 10384 5 10385
spec 10378 9654 10386
subst 10320 10323 10286 10375 10387
refl 10317
law 10389
subst 10319 10311 10286 10388 10390
+ 1 10314
= 10315 10392
refl 10312
law 10394
subst 10393 10030 10020 10035 10395
subst 10316 10317 10287 10391 10396
* 10137 1
+ 59 3413
= 10398 10399
spec 79 1032 9127
spec 10400 9717 10401
subst 10285 10312 10287 10397 10402
subst 10285 10287 10142 10310 10403
refl 10282
law 10405
subst 10284 10276 10142 10404 10406
+ 1 10279
= 10280 10408
= 10278 1
* 51 9654
+ 218 10411
* 51 1654
+ 1718 10413
= 10414 1
+ 5 10411
+ 17 10413
= 10417 25
spec 56 9654 1298
refl 10416
law 10420
subst 10418 10411 9654 10419 10421
+ 1 10413
= 10414 10423
refl 10412
law 10425
subst 10424 218 5 1776 10426
subst 10415 10416 9717 10422 10427
* 51 25
+ 1718 55
= 10429 10430
* 51 8
+ 218 55
= 10432 10433
all 10434
spec 74 51 1298
spec 10435 5 10436
spec 10431 9654 10437
subst 10410 10412 9717 10428 10438
refl 10277
law 10440
subst 10409 10275 9717 10439 10441
subst 10281 10282 10143 10407 10442
* 10138 1
+ 55 10398
= 10444 10445
spec 5153 10134 5154
spec 10446 9717 10447
subst 10140 10277 10143 10443 10448
subst 10140 10143 10065 10274 10449
* 10135 502
* 10138 9649
= 10452 10444
refl 10451
law 10454
subst 10453 502 9717 10043 10455
* 1 9649
= 9650 10457
= 723 1
+ 10134 51
+ 10137 51
= 10461 1
+ 51 1032
+ 1 10463
+ 5 289
+ 51 8
= 10465 10466
spec 34 1 1298
spec 33 51 10468
spec 10467 1032 10469
+ 1032 51
+ 1 10471
+ 1714 51
+ 5 10473
= 10474 8
+ 1714 1
+ 1 1714
= 10476 10477
spec 15 1032 1298
spec 10478 51 10479
refl 10472
law 10481
subst 10475 10471 10463 10480 10482
+ 10137 1
+ 5 10476
= 10484 10485
spec 22 1032 8997
spec 10486 51 10487
subst 10462 10472 10464 10483 10488
subst 10462 10464 10135 10470 10489
s 10134
= 1 10461
+ 10134 0
s 10493
+ 10137 0
s 10495
= 10496 193
add0 10134
law 10498
refl 10494
law 10500
subst 10497 10493 10134 10499 10501
addS 10134 0
law 10503
subst 10462 10494 10491 10502 10504
refl 10460
law 10506
subst 10492 10460 10491 10505 10507
= 723 193
= 625 1
* 3488 1
* 3542 5
= 10512 1
+ 55 311
+ 218 1823
= 10515 1
+ 1 311
+ 5 1823
= 10518 8
refl 10517
law 10520
subst 10519 311 1032 3423 10521
+ 1 1823
= 10515 10523
refl 10514
law 10525
subst 10524 55 1 1653 10526
subst 10516 10517 10134 10522 10527
spec 5149 1 5155
subst 10513 10514 10134 10528 10529
= 625 64
refl 361
law 10532
subst 10531 356 3488 5181 10533
subst 10510 10511 10134 10530 10534
refl 501
law 10536
subst 10509 361 10134 10535 10537
subst 10459 10491 10460 10508 10538
subst 10459 10460 10135 10490 10539
refl 503
law 10541
subst 10458 501 10135 10540 10542
subst 10133 10451 10136 10456 10543
subst 10133 10136 10065 10450 10544
refl 504
law 10546
subst 10132 503 10065 10545 10547
subst 9652 10066 9664 10131 10548
subst 9652 9664 508 10061 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 513 9648 10554
intro 10555
imp 480 8400
all 10557
imp 10558 89
all 10559
imp 10560 89
imp 204 10561
all 10562
spec 10562 1 1298
spec 92 1 1298
mp 92 10564 10565
intro 10566
imp 360 8400
all 10568
imp 10569 89
all 10570
imp 10571 89
imp 436 10572
imp 10562 10573
all 10574
= 7 0
imp 10576 89
all 10577
imp 10578 89
imp 10579 491
all 10580
imp 10581 89
all 10582
imp 10583 89
imp 97 10584
ind 10562
* 6 112
s 10587
* 10588 1
* 238 0
s 10590
= 10589 10591
imp 10592 89
all 10593
imp 10594 89
imp 10579 10595
all 10596
spec 10582 0 1298
spec 181 1 1298
imp 97 186
imp 236 10600
= 722 17
imp 10602 89
all 10603
imp 10604 89
imp 108 1309
imp 10605 10606
all 10607
spec 125 193 1298
spec 10608 0 10609
spec 10601 1 10610
mp 10579 10611 1298
mp 97 10612 4207
mp 180 10599 10613
intro 10614
dne 10615
intro 10616
gen 10617
mp 10597 10598 10618
intro 10619
intro 10620
mp 10585 10586 10621
spec 7601 5 7602
mp 102 10623 7604
mp 436 10624 1298
mp 204 1298 10625
= 7 618
imp 10627 89
all 10628
imp 10629 89
* 7082 17
s 10631
= 8410 10632
imp 10633 89
all 10634
imp 10635 89
imp 10630 10636
all 10637
imp 10638 89
all 10639
imp 10640 89
* 441 5
= 10642 8622
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
= 113 112
imp 10649 89
all 10650
imp 10651 89
* 571 5
= 10653 8633
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 8391 10660
imp 8561 10661
imp 7080 10662
imp 1223 10663
imp 6644 7126
imp 302 10665
all 10666
* 742 5
s 8658
= 10668 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 436 10676
imp 7207 10677
imp 10667 10678
imp 1982 10679
all 10680
= 59 747
imp 10682 89
all 10683
imp 10684 89
imp 421 10685
imp 302 10686
all 10687
* 775 5
* 6342 1
s 10690
= 10689 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 436 10698
imp 432 10699
imp 10688 10700
imp 2047 10701
all 10702
all 10703
spec 457 112 1298
spec 10704 17 10705
spec 10681 17 10706
spec 10664 5 10707
mp 417 10708 1298
mp 428 10709 1298
spec 92 17 1298
mp 10652 10710 10711
mp 797 10712 1298
= 7 620
imp 10714 89
all 10715
imp 10716 89
* 8763 17
s 10718
= 8795 10719
imp 10720 89
all 10721
imp 10722 89
imp 10717 10723
all 10724
imp 10725 89
all 10726
imp 10727 89
= 7 846
imp 10729 89
all 10730
imp 10731 89
* 7351 1
* 7382 17
s 10734
= 10733 10735
imp 10736 89
all 10737
imp 10738 89
imp 10732 10739
all 10740
imp 10741 89
all 10742
imp 10743 89
* 127 10719
+ 10745 17
* 8763 10746
s 10747
= 8795 10748
imp 10749 89
all 10750
imp 10751 89
imp 10717 10752
all 10753
* 17 8622
+ 10755 1
spec 10742 10756 1298
* 775 1
= 10758 5
imp 10759 89
all 10760
imp 10761 89
s 8872
* 8459 10763
* 112 10763
+ 10765 5
* 7082 10766
s 10767
= 1 10748
* 8763 1
s 10770
* 127 10771
+ 10772 1
* 8763 10773
s 10774
* 8765 10771
= 10775 10776
* 7382 1
s 10778
* 5 10779
+ 10780 1
* 7382 10781
s 10782
* 7382 5
s 10784
* 10785 10779
= 10783 10786
all 10787
spec 468 7082 1298
spec 10788 112 10789
spec 10777 5 10790
refl 10768
law 10792
subst 10769 10768 10764 10791 10793
= 1 127
imp 10795 89
* 8765 10719
= 8795 10797
imp 10798 89
all 10799
imp 10800 89
* 7382 252
s 10802
= 10758 10803
imp 10804 89
all 10805
imp 10806 89
* 10803 5
= 10758 10808
imp 10809 89
all 10810
imp 10811 89
imp 10807 10812
= 8715 17
imp 10814 89
all 10815
imp 10816 89
= 8715 69
imp 10818 89
all 10819
imp 10820 89
imp 10817 10821
all 10822
* 193 569
s 10824
spec 322 10825 1298
spec 10823 8459 10826
spec 10813 10763 10827
= 7 252
imp 10829 89
all 10830
imp 10831 89
= 10733 10803
imp 10833 89
all 10834
imp 10835 89
imp 8792 10836
spec 10837 1 1298
spec 209 127 8345
spec 325 1 1298
spec 324 127 10840
mp 10717 10841 1298
mp 6489 10839 10842
mp 10796 10843 1298
mp 10832 10838 10844
mp 8799 10828 10845
mp 10801 1298 10846
intro 10847
* 7382 112
s 10849
* 10803 10850
= 10733 10851
imp 10852 89
all 10853
imp 10854 89
subst 2479 1 127 1298 2481
* 846 747
s 10857
* 10858 1
= 10859 5
imp 10860 89
all 10861
imp 10862 89
* 10763 8459
= 1 10797
* 8765 1
* 1 8765
= 10866 10867
spec 66 8459 1298
spec 10868 10763 10869
refl 10764
law 10871
subst 10865 10764 10864 10870 10872
* 6312 1
= 10874 10719
imp 10875 89
all 10876
imp 10877 89
= 10859 10850
imp 10879 89
all 10880
imp 10881 89
* 10850 5
= 10859 10883
imp 10884 89
all 10885
imp 10886 89
imp 10882 10887
* 1869 780
s 10889
* 10890 1
= 10891 17
imp 10892 89
all 10893
imp 10894 89
= 10891 69
imp 10896 89
all 10897
imp 10898 89
imp 10895 10899
all 10900
spec 322 6283 1298
spec 10901 10763 10902
spec 10888 8459 10903
* 6283 17
= 10905 10763
spec 10876 17 1298
mp 10906 10907 1298
intro 10908
mp 10878 10904 10909
subst 10863 10864 10764 10873 10910
subst 10855 127 1 10856 10911
mp 10801 1298 10912
intro 10913
mp 10796 10848 10914
intro 10915
dne 10916
subst 10762 10764 10768 10794 10917
intro 10918
gen 10919
mp 10754 10757 10920
intro 10921
mp 10744 1298 10922
intro 10923
gen 10924
mp 10645 1298 10925
intro 10926
dne 10927
mp 10728 1298 10928
intro 10929
gen 10930
mp 10648 10713 10931
intro 10932
dne 10933
mp 10641 1298 10934
intro 10935
gen 10936
mp 10560 10626 10937
intro 10938
dne 10939
intro 10940
intro 10941
gen 10942
mp 10575 10622 10943
mp 10563 10567 10944
intro 10945
intro 10946
gen 10947
gen 10948
mp 500 10556 10949
intro 10950
* 17 4945
+ 10952 5
* 112 10953
s 10954
= 10955 1
* 17 17
* 5 10957
* 1 10958
+ 5158 9676
+ 10959 10960
+ 51 10961
s 406
* 10963 4945
= 1 10964
= 10964 1
+ 51 9676
+ 51 5158
* 10967 10968
+ 51 9654
* 10970 4980
= 10971 1
+ 10959 9676
+ 10968 10973
* 5 9657
+ 10975 9654
+ 4980 10976
= 10977 1
+ 5158 10973
+ 51 10979
+ 4979 10976
+ 51 10981
= 10982 289
+ 10975 1
+ 4979 10984
+ 4979 1
+ 10975 10986
= 10985 10987
+ 4984 8
+ 5 4985
= 10989 10990
all 10991
spec 34 5158 1298
spec 10992 10959 10993
spec 10988 9676 10994
refl 10980
law 10996
subst 10983 10979 10961 10995 10997
+ 4980 1
+ 51 10986
= 10999 11000
+ 1749 1
= 11002 10466
all 11003
spec 23 51 1298
spec 11004 5158 11005
spec 11001 10973 11006
subst 10978 10980 10962 10998 11007
* 51 10968
* 9676 10968
+ 11009 11010
* 51 4980
* 9654 4980
+ 11012 11013
= 11014 1
+ 10968 11010
+ 4980 11013
= 11017 10999
= 11013 1
+ 9676 10959
+ 9654 1
+ 1 9654
= 11021 11022
spec 15 9676 1298
spec 11023 10959 11024
* 9676 5158
+ 9960 11026
* 9654 51
* 9654 4979
+ 11028 11029
= 11030 1
+ 9676 11026
+ 9654 11029
= 11033 11021
= 11029 1
* 1 10957
* 5 11036
* 5 9656
* 17 11038
= 11039 1
* 64 10957
spec 9969 10957 9970
* 59 10957
* 69 9656
* 1 9656
= 11044 11045
= 70 5158
spec 66 5 1298
spec 11047 1 11048
refl 11043
law 11050
subst 11046 59 64 11049 11051
= 1 11044
* 148 1
* 112 59
= 11054 11055
all 11056
spec 86 5 1298
spec 11057 1 11058
spec 84 10957 11059
subst 11053 11043 11037 11060 11051
subst 11040 11043 11041 11052 11061
subst 11040 11041 10959 11042 11062
* 17 5158
* 5 11064
* 112 4979
* 17 11066
= 11067 70
= 11066 1
* 5158 17
* 4979 1
* 5 311
= 11071 11072
spec 85 17 3416
spec 11073 17 11074
* 70 17
* 148 112
= 11077 1032
= 311 1032
spec 66 17 1298
spec 11079 1 11080
refl 11076
law 11082
subst 11078 70 5158 11081 11083
= 1 11077
spec 9899 1 9900
spec 11056 17 11086
subst 11085 11076 11064 11087 11083
subst 11069 11076 11070 11084 11088
subst 11069 11070 11036 11075 11089
refl 11065
law 11091
subst 11068 11064 11036 11090 11092
* 17 311
= 9987 11094
spec 11057 17 11058
spec 11095 5158 11096
subst 11035 11065 11037 11093 11097
subst 11035 11037 10959 11063 11098
refl 11032
law 11100
subst 11034 11026 10959 11099 11101
+ 1 11029
= 11030 11103
spec 53 9676 1298
refl 11027
law 11106
subst 11104 9960 9676 11105 11107
subst 11031 11032 11020 11102 11108
* 9654 289
+ 11028 9987
= 11110 11111
* 1654 8
* 1654 5
+ 11114 9896
= 11113 11115
all 11116
spec 74 9676 1298
spec 11117 51 11118
spec 11112 5158 11119
subst 11019 11027 11020 11109 11120
subst 11019 11020 10973 11025 11121
refl 11016
law 11123
subst 11018 11010 10973 11122 11124
+ 1 11013
= 11014 11126
= 11012 1
* 51 51
* 51 5158
+ 11129 11130
* 51 4979
+ 11129 11132
= 11133 1
+ 51 11130
+ 51 11132
= 11136 289
spec 56 5158 1298
refl 11135
law 11139
subst 11137 11130 5158 11138 11140
+ 1 11132
= 11133 11142
spec 56 51 1298
refl 11131
law 11145
subst 11143 11129 51 11144 11146
subst 11134 11135 10968 11141 11147
* 51 289
+ 11129 55
= 11149 11150
spec 10435 51 10436
spec 11151 5158 11152
subst 11128 11131 10968 11148 11153
refl 11011
law 11155
subst 11127 11009 10968 11154 11156
subst 11015 11016 10974 11125 11157
* 10970 1
+ 55 9987
= 11159 11160
spec 5153 9676 5154
spec 11161 10968 11162
subst 10972 11011 10974 11158 11163
subst 10972 10974 10962 11008 11164
* 10967 459
* 10970 4945
= 11167 11159
= 4945 1
+ 5158 51
+ 1 4979
= 10986 11171
spec 15 5158 1298
spec 11172 51 11173
s 5158
= 1 4983
= 4983 1
+ 5158 0
s 11178
= 5003 193
add0 5158
law 11181
refl 11179
law 11183
subst 11180 11178 5158 11182 11184
addS 5158 0
law 11186
subst 11177 11179 11175 11185 11187
refl 11170
law 11189
subst 11176 11170 11175 11188 11190
= 4945 193
refl 459
law 11193
subst 11192 70 5158 11081 11194
subst 11169 11175 11170 11191 11195
subst 11169 11170 10968 11174 11196
refl 11166
law 11198
subst 11168 459 10968 11197 11199
* 1 4945
= 10964 11201
= 10963 1
+ 9676 51
spec 11023 51 11024
s 9676
+ 9654 51
= 1 11207
= 11207 1
+ 9676 0
s 11210
+ 9654 0
s 11212
= 11213 193
add0 9676
law 11215
refl 11211
law 11217
subst 11214 11210 9676 11216 11218
addS 9676 0
law 11220
subst 11209 11211 11206 11219 11221
refl 11204
law 11223
subst 11208 11204 11206 11222 11224
= 10963 193
spec 11079 5 11080
refl 464
law 11228
subst 11226 69 9676 11227 11229
subst 11203 11206 11204 11225 11230
subst 11203 11204 10967 11205 11231
refl 465
law 11233
subst 11202 464 10967 11232 11234
subst 10966 11166 10969 11200 11235
subst 10966 10969 10962 11165 11236
subst 10965 465 10962 11237 11234
+ 10961 51
+ 4979 9654
+ 10975 11240
+ 11241 51
= 11242 1
+ 51 10960
+ 10959 11244
+ 10975 289
+ 51 10984
= 11246 11247
* 17 9680
+ 11249 8
+ 11249 1
+ 5 11251
= 11250 11252
all 11253
spec 34 10959 1298
spec 11254 51 11255
spec 11248 10960 11256
+ 10960 51
+ 10959 11258
+ 11240 51
+ 10975 11260
= 11261 10984
= 11260 1
+ 5158 10967
+ 4979 289
= 11265 11000
spec 10992 51 10993
spec 11266 9676 11267
+ 5158 11204
+ 4979 11207
= 11270 10986
refl 11269
law 11272
subst 11271 11204 10967 11205 11273
+ 11240 1
+ 4979 11021
= 11275 11276
+ 4984 5
+ 11278 1
= 11279 10989
all 11280
spec 23 5158 1298
spec 11281 9676 11282
spec 11277 51 11283
subst 11263 11269 11264 11274 11284
subst 11263 11264 11244 11268 11285
refl 11259
law 11287
subst 11262 11258 11244 11286 11288
+ 11241 1
+ 10975 11275
= 11290 11291
+ 11249 5
+ 11293 1
= 11294 11250
all 11295
spec 23 10959 1298
spec 11296 10960 11297
spec 11292 51 11298
subst 11243 11259 11245 11289 11299
subst 11243 11245 10962 11257 11300
s 10961
= 1 11242
+ 10961 0
s 11304
+ 11241 0
s 11306
= 11307 193
add0 10961
law 11309
refl 11305
law 11311
subst 11308 11304 10961 11310 11312
addS 10961 0
law 11314
subst 11243 11305 11302 11313 11315
refl 11239
law 11317
subst 11303 11239 11302 11316 11318
= 10955 193
= 10954 1
* 1 9676
+ 11322 5
+ 1 11323
* 17 11324
* 5 9654
+ 11326 17
+ 5 11327
* 112 11328
= 11329 1
* 17 11323
+ 70 11331
* 112 11327
+ 148 11333
= 11334 1
+ 5158 11331
+ 4979 11333
= 11337 10986
= 11333 1
* 17 11322
+ 11340 69
* 112 11326
+ 11342 406
= 11343 1
+ 10959 69
+ 10975 406
= 11346 10984
refl 11345
law 11348
subst 11347 69 9676 11227 11349
+ 1 406
= 11343 11351
= 11342 1
* 17 9676
* 1 11354
* 5 10332
= 11356 59
= 10332 1
* 9676 17
spec 11095 17 11096
* 69 17
= 10338 1032
refl 11361
law 11363
subst 11362 69 9676 11227 11364
= 1 10338
* 406 1
* 112 70
= 11367 11368
spec 9899 5 9900
spec 11369 17 11370
subst 11366 11361 11354 11371 11364
subst 11358 11361 11359 11365 11372
subst 11358 11359 10958 11360 11373
refl 11355
law 11375
subst 11357 11354 10958 11374 11376
* 5158 9676
spec 11073 9676 11074
* 70 9676
* 148 9654
= 11381 9655
refl 11380
law 11383
subst 11382 70 5158 11081 11384
= 1 11381
spec 11056 9676 11086
subst 11386 11380 11340 11387 11384
subst 11353 11380 11378 11385 11388
subst 11353 11378 11355 11379 11389
subst 11353 11355 10959 11377 11390
refl 11341
law 11392
subst 11352 11340 10959 11391 11393
subst 11344 11345 10973 11350 11394
+ 11326 1
* 112 11396
+ 11342 311
= 11397 11398
spec 9869 11322 9870
spec 11399 5 11400
subst 11339 11341 10973 11395 11401
refl 11336
law 11403
subst 11338 11331 10973 11402 11404
+ 1 11333
= 11334 11406
refl 11332
law 11408
subst 11407 70 5158 11081 11409
subst 11335 11336 10979 11405 11410
spec 9869 1 9870
spec 9064 11323 11412
subst 11330 11332 10979 11411 11413
subst 11330 10979 10961 10995 11414
= 10954 311
= 10953 1
+ 11323 1
+ 11327 5
= 11419 1
+ 11322 13
+ 11326 8
+ 5 11396
= 11422 11423
* 17 1654
+ 11425 8
+ 11425 1
+ 5 11427
= 11426 11428
all 11429
spec 34 11322 1298
spec 11430 1 11431
spec 11424 5 11432
+ 11322 8
+ 11326 18
= 11435 11396
refl 11434
law 11437
subst 11436 8 13 9246 11438
+ 11327 1
+ 11326 25
= 11440 11441
+ 11425 5
+ 11443 1
= 11444 11426
all 11445
spec 23 11322 1298
spec 11446 5 11447
spec 11442 1 11448
subst 11420 11434 11421 11439 11449
subst 11420 11421 11324 11433 11450
= 10953 13
= 10952 1
* 5 10968
* 17 4980
= 11455 1
+ 5 11322
spec 1753 11322 1754
* 5 5158
+ 9048 11459
* 17 4979
+ 9051 11461
= 11462 1
+ 5 11459
+ 17 11461
= 11465 25
= 11461 1
* 64 17
spec 9969 17 9970
* 59 17
* 69 112
= 11471 1032
refl 11470
law 11473
subst 11472 59 64 11049 11474
= 1 11471
spec 84 17 11059
subst 11476 11470 11459 11477 11474
subst 11467 11470 11468 11475 11478
subst 11467 11468 11322 11469 11479
refl 11464
law 11481
subst 11466 11459 11322 11480 11482
+ 1 11461
= 11462 11484
refl 11460
law 11486
subst 11485 9048 5 3190 11487
subst 11463 11464 11457 11483 11488
spec 9080 5158 9081
subst 11456 11460 11457 11489 11490
subst 11456 11457 11323 11458 11491
= 10952 70
refl 460
law 11494
subst 11493 459 10968 11197 11495
subst 11453 11454 11323 11492 11496
refl 461
law 11498
subst 11452 460 11323 11497 11499
subst 11417 11418 11324 11451 11500
refl 462
law 11502
subst 11416 461 11324 11501 11503
subst 11321 11325 10961 11415 11504
refl 463
law 11506
subst 11320 462 10961 11505 11507
subst 10956 11302 11239 11319 11508
subst 10956 11239 10962 11301 11509
subst 10956 10962 465 11238 11510
gen 11511
gen 11512
gen 11513
mp 469 10951 11514
intro 11515
* 5659 5
* 6283 1
s 11518
= 11517 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
= 58 252
imp 11527 89
all 11528
spec 7079 193 1298
spec 293 1 1298
mp 293 11530 11531
= 113 127
imp 11533 89
all 11534
imp 11535 89
imp 692 186
imp 6935 11537
spec 10608 17 10609
spec 11538 112 11539
+ 193 5
= 11541 17
spec 478 5 1298
+ 6 17
= 11544 1
+ 51 13
+ 168 5
= 1 11547
= 11547 1
+ 3486 5
= 11550 1
+ 51 18
= 11552 289
refl 10466
law 11554
subst 11553 8 13 9246 11555
+ 3486 1
+ 51 25
= 11557 11558
spec 11004 5 11005
spec 11559 1 11560
subst 11551 10466 11546 11556 11561
= 11547 13
refl 7
law 11564
subst 11563 6 1749 1783 11565
subst 11549 11002 11546 11562 11566
subst 11548 7 11546 11567 11565
+ 289 5
spec 11004 1 11005
spec 11003 5 11570
= 11544 42
= 6 1
spec 15 1 1298
spec 14 51 11574
= 1 1752
= 1752 1
+ 1 0
s 11578
= 1760 193
add0 1
law 11581
refl 11579
law 11583
subst 11580 11578 1 11582 11584
addS 1 0
law 11586
subst 11577 11579 193 11585 11587
refl 4990
law 11589
subst 11576 4990 193 11588 11590
subst 11573 4990 289 11575 11591
refl 11541
law 11593
subst 11572 193 289 11592 11594
subst 11545 11569 11546 11571 11595
subst 11545 11546 7 11568 11596
subst 11545 7 17 1298 11597
mp 11542 11543 11598
intro 11599
mp 480 11540 11600
mp 11536 11601 1298
mp 8391 11532 11602
* 7229 5
s 10874
= 11604 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
* 5659 1
* 5658 5658
* 5658 11614
s 11615
= 11613 11616
imp 11617 89
all 11618
= 289 5658
imp 11620 89
all 11621
imp 11622 89
spec 404 437 1298
= 289 625
imp 11625 89
all 11626
imp 11627 89
imp 302 11628
imp 8569 11629
spec 309 168 1298
spec 11630 252 11631
mp 8565 11632 8600
mp 1982 11633 1298
mp 11623 11624 11634
* 620 747
s 11636
* 11637 5
s 10859
= 11638 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
* 618 7228
* 4908 11647
+ 11648 5
* 7229 11649
= 11650 11605
imp 11651 89
all 11652
imp 11653 89
* 356 5658
* 2715 11655
+ 11656 1
spec 11644 11657 1298
* 5659 11657
* 6283 11656
s 11660
= 11659 11661
spec 11652 11656 1298
= 11650 1
* 5659 11656
+ 11665 11613
* 7229 11648
+ 11667 11604
= 11668 1
+ 11665 11616
* 7228 7228
* 7228 11671
s 11672
+ 11667 11673
= 11674 1
* 570 11656
s 11676
+ 11665 11677
* 6221 11648
s 11679
+ 11667 11680
= 11681 1
+ 5659 570
* 11683 11656
s 11684
+ 7229 6221
* 11686 11648
s 11687
* 1 11648
s 11689
= 11688 11690
= 1 6312
= 6312 1
+ 356 168
* 11694 569
s 11695
+ 618 356
* 11697 576
s 11698
= 11699 1
+ 5658 570
s 11701
= 1 11686
+ 7229 1
+ 7228 1
s 11705
= 11704 11706
spec 11 5658 1298
spec 11707 570 11708
refl 11683
law 11710
subst 11703 11683 11702 11709 11711
= 11699 193
* 11697 1
+ 628 361
= 11714 11715
+ 620 5
* 11717 1
+ 7829 59
= 11718 11719
all 11720
spec 80 356 1298
spec 11721 168 11722
spec 11716 569 11723
refl 11696
law 11725
subst 11713 11695 11701 11724 11726
subst 11700 11702 11683 11712 11727
s 3306
= 6312 11729
+ 356 17
s 11731
= 1 11697
addS 356 17
law 11734
refl 11694
law 11736
subst 11733 11694 11732 11735 11737
= 620 193
+ 618 112
= 1 11740
refl 11731
law 11742
subst 11741 11731 127 1298 11743
refl 618
law 11745
subst 11739 127 11731 11744 11746
subst 9217 11732 11694 11738 11747
refl 6283
law 11749
subst 11730 618 11694 11748 11750
subst 11693 11696 11683 11728 11751
subst 11692 6283 11683 11752 11750
refl 11685
law 11754
subst 11691 11683 6283 11753 11755
+ 11665 11676
s 11757
+ 11667 11679
s 11759
= 11760 193
= 1 11687
* 11686 1
* 7229 1
* 6221 1
+ 11764 11765
= 11763 11766
+ 11637 5
* 11768 1
* 11637 1
+ 11770 59
= 11769 11771
all 11772
spec 80 5659 1298
spec 11773 570 11774
spec 11767 11656 11775
refl 11684
law 11777
subst 11762 11684 11757 11776 11778
refl 11758
law 11780
subst 11761 11757 11684 11779 11781
addS 11665 11676
law 11783
subst 11682 11758 11685 11782 11784
subst 11682 11685 11661 11756 11785
+ 11667 193
= 11674 11787
= 1 11679
= 11679 1
* 168 2715
* 569 11655
* 11791 11792
* 576 11647
* 1 11794
= 11795 11672
* 356 4908
= 1 11797
= 11797 1
* 168 5
* 356 11800
* 356 17
* 618 11802
= 11803 628
refl 11801
law 11805
subst 11804 11800 569 1298 11806
+ 11326 4979
+ 9676 11808
+ 5 11809
= 1 11803
= 11803 1
+ 5 9676
* 3488 11813
* 3542 9659
= 11815 1
+ 11813 11808
+ 9659 1
+ 17 11021
= 11818 11819
spec 8954 9676 8955
spec 11820 11808 11821
* 51 11813
* 112 11813
+ 11823 11824
* 51 9659
* 127 9659
+ 11826 11827
= 11828 1
+ 11813 11824
+ 9659 11827
= 11831 11818
= 11827 1
+ 4979 11326
spec 4987 11326 4988
* 112 9676
+ 148 11836
* 127 9654
+ 146 11838
= 11839 1
+ 4979 11836
+ 4984 11838
= 11842 4985
= 11838 1
* 5 406
* 17 3097
= 11846 70
refl 11845
law 11848
subst 11847 406 9654 10039 11849
* 4979 17
* 4984 1
* 17 2518
= 11852 11853
spec 11057 112 11058
spec 11854 17 11855
* 148 17
* 146 112
= 11858 1032
refl 11857
law 11860
subst 11859 148 4979 4992 11861
= 1 11858
* 146 1
* 127 70
= 11864 11865
spec 3435 5 3436
spec 11866 17 11867
subst 11863 11857 11836 11868 11861
subst 11844 11857 11851 11862 11869
subst 11844 11851 11845 11856 11870
subst 11844 11845 11326 11850 11871
refl 11841
law 11873
subst 11843 11836 11326 11872 11874
+ 1 11838
= 11839 11876
refl 11837
law 11878
subst 11877 148 4979 4992 11879
subst 11840 11841 11834 11875 11880
* 127 25
+ 146 2518
= 11882 11883
* 252 8
+ 3431 1931
= 11885 11886
all 11887
spec 74 112 1298
spec 11888 5 11889
spec 11884 9676 11890
subst 11833 11837 11834 11881 11891
subst 11833 11834 11808 11835 11892
refl 11830
law 11894
subst 11832 11824 11808 11893 11895
+ 1 11827
= 11828 11897
= 11826 1
* 51 9676
+ 218 11900
+ 1718 10411
= 11902 1
+ 5 11900
+ 17 10411
= 11905 25
spec 56 9676 1298
refl 11904
law 11908
subst 11906 11900 9676 11907 11909
+ 1 10411
= 11902 11911
refl 11901
law 11913
subst 11912 218 5 1776 11914
subst 11903 11904 11813 11910 11915
spec 10431 9676 10437
subst 11899 11901 11813 11916 11917
refl 11825
law 11919
subst 11898 11823 11813 11918 11920
subst 11829 11830 11817 11896 11921
spec 5149 11813 5155
subst 11816 11825 11817 11922 11923
subst 11816 11817 11810 11822 11924
* 3488 11800
* 3542 11802
= 11927 5147
= 11802 1
* 3486 5
* 3488 17
= 11931 1
+ 218 69
+ 1718 406
= 11934 1
+ 5 69
+ 17 406
= 11937 25
refl 11936
law 11939
subst 11938 69 9676 11227 11940
= 11934 11351
refl 11933
law 11943
subst 11942 218 5 1776 11944
subst 11935 11936 11813 11941 11945
= 10511 10514
spec 5153 17 5154
spec 11947 5 11948
subst 11932 11933 11813 11946 11949
= 11802 5158
refl 11800
law 11952
subst 11951 168 3486 3532 11953
subst 11929 11930 11813 11950 11954
refl 11926
law 11956
subst 11928 11800 11813 11955 11957
* 1 11802
= 11803 11959
subst 11960 356 3488 5181 11806
subst 11812 11926 11814 11958 11961
subst 11812 11814 11810 11925 11962
subst 11811 11801 11810 11963 11806
* 3486 5126
+ 17 4984
* 3488 11966
= 11967 1
+ 9676 11326
+ 5126 11969
+ 9654 11425
+ 11966 11971
= 11972 1
+ 4979 11969
+ 5 11974
+ 4984 11971
+ 17 11976
= 11977 25
= 11976 1
+ 9676 11834
+ 4984 11425
+ 9654 11981
= 11982 11021
refl 11980
law 11984
subst 11983 11834 11808 11835 11985
+ 4984 11021
+ 9654 4985
= 11987 11988
+ 854 8
+ 854 1
+ 5 11991
= 11990 11992
all 11993
spec 34 4979 1298
spec 11994 9676 11995
spec 11989 11326 11996
subst 11979 11980 11809 11986 11997
refl 11975
law 11999
subst 11978 11974 11809 11998 12000
+ 11966 1
+ 17 4985
= 12002 12003
spec 8954 4979 8955
spec 12004 11969 12005
subst 11973 11975 11810 12001 12006
* 51 5126
* 17 5126
+ 12008 12009
* 51 11966
* 112 11966
+ 12011 12012
= 12013 1
+ 5126 12009
+ 11966 12012
= 12016 12002
= 12012 1
+ 69 11461
* 112 4984
+ 406 12020
= 12021 1
+ 9676 11461
+ 9654 12020
= 12024 11021
= 12020 1
* 9676 112
spec 11095 112 11096
* 406 127
= 12029 3420
refl 11471
law 12031
subst 12030 69 9676 11227 12032
= 1 12029
spec 11369 112 11370
subst 12034 11471 11461 12035 12032
subst 12026 11471 12027 12033 12036
subst 12026 12027 11326 12028 12037
refl 12023
law 12039
subst 12025 11461 11326 12038 12040
+ 1 12020
= 12021 12042
refl 12019
law 12044
subst 12043 69 9676 11227 12045
subst 12022 12023 11969 12041 12046
* 112 25
+ 406 311
= 12048 12049
spec 9869 5 9870
spec 12050 4979 12051
subst 12018 12019 11969 12047 12052
refl 12015
law 12054
subst 12017 12009 11969 12053 12055
+ 1 12012
= 12013 12057
= 12011 1
+ 218 11132
* 51 4984
+ 1718 12061
= 12062 1
+ 5 11132
+ 17 12061
= 12065 25
spec 56 4979 1298
refl 12064
law 12068
subst 12066 11132 4979 12067 12069
+ 1 12061
= 12062 12071
refl 12060
law 12073
subst 12072 218 5 1776 12074
subst 12063 12064 5126 12070 12075
spec 10431 4979 10437
subst 12059 12060 5126 12076 12077
refl 12010
law 12079
subst 12058 12008 5126 12078 12080
subst 12014 12015 11970 12056 12081
spec 11947 5126 11948
subst 11968 12010 11970 12082 12083
subst 11968 11970 11810 12007 12084
* 3486 2715
* 3488 4908
= 12087 10511
refl 12086
law 12089
subst 12088 2715 5126 5185 12090
* 1 4908
= 11797 12092
refl 11791
law 12094
subst 12093 168 3486 3532 12095
subst 11799 12086 11965 12091 12096
subst 11799 11965 11810 12085 12097
subst 11799 11810 11801 11964 12098
subst 11799 11801 5658 11807 12099
subst 11798 11791 5658 12100 12095
* 7228 1
= 12102 11672
= 1 11794
= 11794 1
* 569 356
* 12106 5658
* 576 618
* 12108 7228
* 1 7228
= 12109 12110
* 576 1
= 12112 3306
spec 66 569 1298
spec 12113 356 12114
refl 12107
law 12116
subst 12111 12106 5658 12115 12117
= 1 12109
* 12108 1
* 576 628
= 12120 12121
* 747 5
* 12123 1
* 747 59
= 12124 12125
all 12126
spec 86 569 1298
spec 12127 356 12128
spec 12122 5658 12129
subst 12119 12107 11792 12130 12117
subst 12105 12107 11614 12118 12131
refl 11792
law 12133
subst 12104 11792 11614 12132 12134
refl 11615
law 12136
subst 12103 11614 11792 12135 12137
subst 11796 5658 11791 12101 12138
* 4908 1
* 6221 12140
* 11797 12112
= 12141 12142
* 6267 59
* 747 1
* 625 12145
= 12144 12146
all 12147
* 4327 59
* 1005 70
= 12149 12150
all 12151
all 12152
spec 412 168 1298
spec 12153 569 12154
spec 12148 2715 12155
spec 12143 11655 12156
subst 11790 11793 11615 12139 12157
refl 11676
law 12159
subst 11789 11676 11615 12158 12160
refl 11670
law 12162
subst 11788 11615 11676 12161 12163
subst 11675 11678 11661 11786 12164
+ 11667 1
= 11668 12166
refl 11666
law 12168
subst 12167 11613 11616 1298 12169
subst 11669 11670 11661 12165 12170
+ 11648 1
* 7229 12172
+ 11667 11764
= 12173 12174
* 11637 8
+ 11638 11770
= 12176 12177
all 12178
spec 74 5659 1298
spec 12179 11656 12180
spec 12175 1 12181
subst 11664 11666 11661 12171 12182
mp 11662 11663 12183
intro 12184
mp 11654 11658 12185
intro 12186
mp 11646 1298 12187
intro 12188
gen 12189
mp 11619 11635 12190
intro 12191
dne 12192
mp 11612 1298 12193
intro 12194
gen 12195
mp 11529 11603 12196
intro 12197
dne 12198
mp 11526 1298 12199
intro 12200
gen 12201
mp 435 1298 12202
intro 12203
dne 12204
intro 12205
intro 12206
intro 12207
intro 12208
gen 12209
gen 12210
gen 12211
gen 12212
mp 458 11516 12213
intro 12214
* 3097 69
= 12216 1
* 112 83
* 112 69
* 127 12219
= 12220 1
* 112 9968
* 146 148
= 1 12223
spec 11866 70 11867
refl 408
law 12226
subst 12224 408 12222 12225 12227
= 12220 2518
= 12219 1
* 17 148
= 1 12231
= 12231 1
= 12231 70
refl 9968
law 12235
subst 12234 70 5158 11081 12236
subst 12233 11459 11322 11480 12237
subst 12232 9968 11322 12238 12236
* 17 64
= 11836 1
* 1 69
= 11845 59
refl 12242
law 12244
subst 12243 69 9676 11227 12245
* 5158 5
spec 11073 5 11074
* 70 5
= 11857 5158
refl 12249
law 12251
subst 12250 70 5158 11081 12252
= 1 11857
spec 11056 5 11086
subst 12254 12249 12240 12255 12252
subst 12241 12249 12247 12253 12256
subst 12241 12247 12242 12248 12257
subst 12241 12242 11322 12246 12258
= 12219 311
refl 83
law 12261
subst 12260 59 64 11049 12262
subst 12230 12240 11322 12259 12263
subst 12230 11322 9968 12239 12264
refl 12218
law 12266
subst 12229 83 9968 12265 12267
subst 12221 12222 408 12228 12268
spec 10347 59 10348
subst 12217 12218 408 12269 12270
gen 12271
gen 12272
gen 12273
gen 12274
mp 413 12215 12275
intro 12276
spec 395 1 1298
mp 302 12278 1298
* 168 1
* 17 10957
s 12281
= 12280 12282
imp 12283 89
all 12284
imp 12285 89
s 59
* 6 12287
= 12288 399
spec 12284 12287 1298
s 64
* 193 12291
* 1 1
* 1 12293
s 12294
= 12292 12295
subst 3402 5 193 1298 3404
* 6 5
s 12298
* 5900 12299
= 12300 1
+ 12293 12294
+ 12293 12302
+ 12293 12303
+ 1 12304
+ 1 12305
+ 1 12306
+ 51 12307
+ 51 12308
* 193 193
* 193 12310
s 12311
* 6 6
* 6 12313
s 12314
= 1 12315
= 12315 1
+ 12308 51
+ 397 398
+ 397 12319
+ 397 12320
+ 5 12321
+ 5 12322
+ 5 12323
+ 51 12324
+ 12325 51
= 12326 1
+ 12307 51
+ 51 12328
+ 12324 51
+ 51 12330
= 12331 289
= 12330 1
+ 51 12306
+ 1 12334
spec 10467 12306 10469
+ 12306 51
+ 1 12337
+ 12323 51
+ 5 12339
= 12340 8
= 12339 1
+ 51 12305
+ 1 12343
spec 10467 12305 10469
+ 12305 51
+ 1 12346
+ 12322 51
+ 5 12348
= 12349 8
= 12348 1
+ 51 12304
+ 1 12352
spec 10467 12304 10469
+ 12304 51
+ 1 12355
+ 12321 51
+ 5 12357
= 12358 8
= 12357 1
+ 51 12303
+ 12293 12361
+ 397 289
+ 397 1
+ 51 12364
= 12363 12365
+ 10957 8
+ 10957 1
+ 5 12368
= 12367 12369
all 12370
spec 34 12293 1298
spec 12371 51 12372
spec 12366 12303 12373
+ 12303 51
+ 12293 12375
+ 12320 51
+ 397 12377
= 12378 12364
= 12377 1
+ 51 12302
+ 12293 12381
spec 12366 12302 12373
+ 12302 51
+ 12293 12384
+ 12319 51
+ 397 12386
= 12387 12364
= 12386 1
+ 51 12294
+ 12293 12390
spec 12366 12294 12373
+ 12294 51
+ 12293 12393
+ 398 51
+ 397 12395
= 12396 12364
+ 398 1
+ 1 398
= 12398 12399
spec 15 12294 1298
spec 12400 51 12401
refl 12394
law 12403
subst 12397 12393 12390 12402 12404
+ 12319 1
+ 397 12398
= 12406 12407
+ 10957 5
+ 12409 1
= 12410 12367
all 12411
spec 23 12293 1298
spec 12412 12294 12413
spec 12408 51 12414
subst 12389 12394 12391 12405 12415
subst 12389 12391 12381 12392 12416
refl 12385
law 12418
subst 12388 12384 12381 12417 12419
+ 12320 1
+ 397 12406
= 12421 12422
spec 12412 12302 12413
spec 12423 51 12424
subst 12380 12385 12382 12420 12425
subst 12380 12382 12361 12383 12426
refl 12376
law 12428
subst 12379 12375 12361 12427 12429
+ 12321 1
+ 397 12421
= 12431 12432
spec 12412 12303 12413
spec 12433 51 12434
subst 12360 12376 12362 12430 12435
subst 12360 12362 12352 12374 12436
refl 12356
law 12438
subst 12359 12355 12352 12437 12439
+ 12322 1
+ 5 12431
= 12441 12442
spec 22 12304 8997
spec 12443 51 12444
subst 12351 12356 12353 12440 12445
subst 12351 12353 12343 12354 12446
refl 12347
law 12448
subst 12350 12346 12343 12447 12449
+ 12323 1
+ 5 12441
= 12451 12452
spec 22 12305 8997
spec 12453 51 12454
subst 12342 12347 12344 12450 12455
subst 12342 12344 12334 12345 12456
refl 12338
law 12458
subst 12341 12337 12334 12457 12459
+ 12324 1
+ 5 12451
= 12461 12462
spec 22 12306 8997
spec 12463 51 12464
subst 12333 12338 12335 12460 12465
subst 12333 12335 12308 12336 12466
refl 12329
law 12468
subst 12332 12328 12308 12467 12469
+ 12325 1
+ 51 12461
= 12471 12472
spec 11004 12307 11005
spec 12473 51 12474
subst 12327 12329 12309 12470 12475
s 12308
= 1 12326
+ 12308 0
s 12479
+ 12325 0
s 12481
= 12482 193
add0 12308
law 12484
refl 12480
law 12486
subst 12483 12479 12308 12485 12487
addS 12308 0
law 12489
subst 12327 12480 12477 12488 12490
refl 12318
law 12492
subst 12478 12318 12477 12491 12493
= 12315 193
= 12314 1
+ 1 12293
+ 1 12497
+ 51 12498
* 289 12499
+ 5 397
+ 5 12501
+ 51 12502
* 1749 12503
= 12504 1
+ 1 12303
+ 12499 12506
+ 5 12320
+ 12503 12508
= 12509 1
+ 12498 12506
+ 51 12511
+ 12502 12508
+ 51 12513
= 12514 289
= 12513 1
+ 12497 12506
+ 1 12517
+ 12501 12508
+ 5 12519
= 12520 8
= 12519 1
+ 12293 12506
+ 1 12523
+ 397 12508
+ 5 12525
= 12526 8
+ 397 8
+ 5 12364
= 12528 12529
spec 12371 1 12372
spec 12530 12303 12531
refl 12524
law 12533
subst 12527 12523 12305 12532 12534
+ 12501 1
= 12536 12529
spec 22 12293 8997
spec 12537 12506 12538
subst 12522 12524 12306 12535 12539
refl 12518
law 12541
subst 12521 12517 12306 12540 12542
+ 12502 1
+ 5 12536
= 12544 12545
spec 22 12497 8997
spec 12546 12506 12547
subst 12516 12518 12307 12543 12548
refl 12512
law 12550
subst 12515 12511 12307 12549 12551
+ 12503 1
+ 51 12544
= 12553 12554
spec 11004 12498 11005
spec 12555 12506 12556
subst 12510 12512 12308 12552 12557
* 51 12499
* 1 12499
+ 12559 12560
* 51 12503
* 5 12503
+ 12562 12563
= 12564 1
+ 12499 12560
+ 12503 12563
= 12567 12553
= 12563 1
* 1 12498
+ 52 12570
* 5 12502
+ 9048 12572
= 12573 1
+ 1 12570
+ 5 12572
= 12576 8
= 12572 1
* 1 12497
+ 12293 12579
* 5 12501
+ 397 12581
= 12582 12364
* 5 8
+ 397 59
= 12584 12585
spec 73 1 9101
spec 12586 12293 12587
refl 12580
law 12589
subst 12583 12579 12302 12588 12590
spec 12586 12497 12587
subst 12578 12580 12303 12591 12592
refl 12575
law 12594
subst 12577 12570 12303 12593 12595
+ 1 12572
= 12573 12597
refl 12571
law 12599
subst 12598 52 1 9109 12600
subst 12574 12575 12506 12596 12601
spec 9116 12498 9117
subst 12569 12571 12506 12602 12603
refl 12566
law 12605
subst 12568 12560 12506 12604 12606
+ 1 12563
= 12564 12608
= 12562 1
* 51 12498
+ 11129 12611
* 51 12502
+ 11129 12613
= 12614 1
+ 51 12611
+ 51 12613
= 12617 289
= 12613 1
* 51 12497
+ 55 12620
* 51 12501
+ 218 12622
= 12623 1
+ 1 12620
+ 5 12622
= 12626 8
= 12622 1
* 51 12293
+ 55 12629
* 51 397
+ 218 12631
= 12632 1
+ 1 12629
+ 5 12631
= 12635 8
spec 56 12293 1298
refl 12634
law 12638
subst 12636 12629 12293 12637 12639
+ 1 12631
= 12632 12641
refl 12630
law 12643
subst 12642 55 1 1653 12644
subst 12633 12634 12497 12640 12645
spec 10435 1 10436
spec 10434 12293 12647
subst 12628 12630 12497 12646 12648
refl 12625
law 12650
subst 12627 12620 12497 12649 12651
+ 1 12622
= 12623 12653
refl 12621
law 12655
subst 12654 55 1 1653 12656
subst 12624 12625 12498 12652 12657
spec 10434 12497 12647
subst 12619 12621 12498 12658 12659
refl 12616
law 12661
subst 12618 12611 12498 12660 12662
+ 1 12613
= 12614 12664
refl 12612
law 12666
subst 12665 11129 51 11144 12667
subst 12615 12616 12499 12663 12668
spec 11151 12498 11152
subst 12610 12612 12499 12669 12670
refl 12561
law 12672
subst 12609 12559 12499 12671 12673
subst 12565 12566 12507 12607 12674
spec 5153 1 5154
spec 5152 12499 12676
subst 12505 12561 12507 12675 12677
subst 12505 12507 12308 12558 12678
* 289 12310
* 1749 12313
= 12681 5150
= 12313 1
* 289 289
* 1749 1749
= 12685 1
+ 289 12497
spec 11003 12497 11570
* 1 289
+ 11149 12689
* 51 1749
* 5 1749
+ 12691 12692
= 12693 1
+ 289 12689
+ 1749 12692
= 12696 11002
= 12692 1
+ 52 12293
+ 9048 397
+ 1 397
= 12700 12701
refl 12699
law 12703
subst 12702 52 1 9109 12704
spec 9116 1 9117
subst 12698 12699 12497 12705 12706
refl 12695
law 12708
subst 12697 12689 12497 12707 12709
+ 1 12692
= 12693 12711
= 12691 1
+ 11129 218
= 12714 1
+ 51 55
+ 51 218
= 12717 289
refl 12716
law 12719
subst 12718 55 1 1653 12720
+ 1 218
= 12714 12722
refl 11150
law 12724
subst 12723 11129 51 11144 12725
subst 12715 12716 289 12721 12726
spec 11151 1 11152
subst 12713 11150 289 12727 12728
refl 12690
law 12730
subst 12712 11149 289 12729 12731
subst 12694 12695 12687 12710 12732
spec 5152 289 12676
subst 12686 12690 12687 12733 12734
subst 12686 12687 12499 12688 12735
* 289 193
* 1749 6
= 12738 5150
refl 12737
law 12740
subst 12739 193 289 11592 12741
* 1 6
= 12313 12743
refl 12310
law 12745
subst 12744 193 289 11592 12746
subst 12683 12737 12684 12742 12747
subst 12683 12684 12499 12736 12748
refl 12680
law 12750
subst 12682 12310 12499 12749 12751
* 1 12313
= 12314 12753
refl 12311
law 12755
subst 12754 193 289 11592 12756
subst 12496 12680 12500 12752 12757
subst 12496 12500 12308 12679 12758
refl 12312
law 12760
subst 12495 12311 12308 12759 12761
subst 12317 12477 12318 12494 12762
subst 12317 12318 12309 12476 12763
subst 12316 12312 12309 12764 12761
+ 51 289
+ 51 12497
* 12766 12767
+ 51 1749
+ 51 12501
* 12769 12770
= 12771 1
+ 1 12506
+ 51 12773
+ 12767 12774
+ 5 12508
+ 51 12776
+ 12770 12777
= 12778 1
+ 12497 12774
+ 51 12780
+ 12501 12777
+ 51 12782
= 12783 289
= 12782 1
+ 12293 12774
+ 1 12786
+ 397 12777
+ 5 12788
= 12789 8
= 12788 1
+ 12293 12773
+ 51 12792
+ 397 12776
+ 51 12794
= 12795 289
= 12794 1
spec 12530 12506 12531
subst 12797 12524 12306 12535 12798
refl 12793
law 12800
subst 12796 12792 12306 12799 12801
spec 12366 12773 12373
subst 12791 12793 12334 12802 12803
refl 12787
law 12805
subst 12790 12786 12334 12804 12806
spec 12537 12774 12538
subst 12785 12787 12335 12807 12808
subst 12785 12335 12308 12336 12809
refl 12781
law 12811
subst 12784 12780 12308 12810 12812
+ 12770 1
+ 51 12536
= 12814 12815
spec 11004 12497 11005
spec 12816 12774 12817
subst 12779 12781 12309 12813 12818
* 51 12767
* 289 12767
+ 12820 12821
* 51 12770
* 1749 12770
+ 12823 12824
= 12825 1
+ 12767 12821
+ 12770 12824
= 12828 12814
= 12824 1
+ 1 12302
+ 12767 12831
+ 5 12319
+ 12770 12833
= 12834 1
+ 12497 12831
+ 51 12836
+ 12501 12833
+ 51 12838
= 12839 289
= 12838 1
+ 12293 12831
+ 1 12842
+ 397 12833
+ 5 12844
= 12845 8
spec 12530 12302 12531
refl 12843
law 12848
subst 12846 12842 12506 12847 12849
spec 12537 12831 12538
subst 12841 12843 12773 12850 12851
refl 12837
law 12853
subst 12840 12836 12773 12852 12854
spec 12816 12831 12817
subst 12835 12837 12774 12855 12856
* 1 12767
+ 12820 12858
* 5 12770
+ 12823 12860
= 12861 1
+ 12767 12858
+ 12770 12860
= 12864 12814
= 12860 1
+ 52 12579
+ 9048 12581
= 12868 1
+ 1 12579
+ 5 12581
= 12871 8
refl 12870
law 12873
subst 12872 12579 12302 12588 12874
+ 1 12581
= 12868 12876
refl 12867
law 12878
subst 12877 52 1 9109 12879
subst 12869 12870 12831 12875 12880
spec 9116 12497 9117
subst 12866 12867 12831 12881 12882
refl 12863
law 12884
subst 12865 12858 12831 12883 12885
+ 1 12860
= 12861 12887
= 12823 1
+ 11129 12620
+ 11129 12622
= 12891 1
+ 51 12620
+ 51 12622
= 12894 289
refl 12893
law 12896
subst 12895 12620 12497 12649 12897
= 12891 12653
refl 12890
law 12900
subst 12899 11129 51 11144 12901
subst 12892 12893 12767 12898 12902
spec 11151 12497 11152
subst 12889 12890 12767 12903 12904
refl 12859
law 12906
subst 12888 12820 12767 12905 12907
subst 12862 12863 12832 12886 12908
spec 5152 12767 12676
subst 12830 12859 12832 12909 12910
subst 12830 12832 12774 12857 12911
refl 12827
law 12913
subst 12829 12821 12774 12912 12914
+ 1 12824
= 12825 12916
refl 12822
law 12918
subst 12917 12820 12767 12905 12919
subst 12826 12827 12775 12915 12920
* 12769 1
+ 55 5150
= 12922 12923
spec 5153 289 5154
spec 12924 12767 12925
subst 12772 12822 12775 12921 12926
subst 12772 12775 12309 12819 12927
* 193 1
s 12929
* 12766 12930
* 12769 12299
= 12932 12922
= 12299 1
+ 12497 51
+ 12501 51
= 12936 1
+ 51 12293
+ 1 12938
spec 10467 12293 10469
+ 12293 51
+ 1 12941
+ 397 51
+ 5 12943
= 12944 8
= 12364 12701
spec 15 12293 1298
spec 12946 51 12947
refl 12942
law 12949
subst 12945 12941 12938 12948 12950
spec 12537 51 12538
subst 12937 12942 12939 12951 12952
subst 12937 12939 12767 12940 12953
s 12497
= 1 12936
+ 12497 0
s 12957
+ 12501 0
s 12959
= 12960 193
add0 12497
law 12962
refl 12958
law 12964
subst 12961 12957 12497 12963 12965
addS 12497 0
law 12967
subst 12937 12958 12955 12966 12968
refl 12935
law 12970
subst 12956 12935 12955 12969 12971
= 12299 193
= 12298 1
* 289 1
* 1749 5
= 12976 1
+ 55 12293
+ 218 397
= 12979 12701
refl 12978
law 12981
subst 12980 55 1 1653 12982
spec 5152 1 12676
subst 12977 12978 12497 12983 12984
= 12298 64
refl 12929
law 12987
subst 12986 193 289 11592 12988
subst 12974 12975 12497 12985 12989
refl 12930
law 12991
subst 12973 12929 12497 12990 12992
subst 12934 12955 12935 12972 12993
subst 12934 12935 12767 12954 12994
refl 12931
law 12996
subst 12933 12930 12767 12995 12997
* 1 12299
= 12300 12999
s 193
= 5900 1
+ 289 51
+ 1749 51
= 13004 1
+ 51 4990
+ 51 1752
= 13007 289
refl 13006
law 13009
subst 13008 4990 289 11575 13010
spec 11003 51 11570
subst 13005 13006 12766 13011 13012
s 289
= 1 13004
+ 289 0
s 13016
+ 1749 0
s 13018
= 13019 193
add0 289
law 13021
refl 13017
law 13023
subst 13020 13016 289 13022 13024
addS 289 0
law 13026
subst 13005 13017 13014 13025 13027
refl 13003
law 13029
subst 13015 13003 13014 13028 13030
= 5900 193
refl 13001
law 13033
subst 13032 193 289 11592 13034
subst 13002 13014 13003 13031 13035
subst 13002 13003 12766 13013 13036
* 13001 12930
refl 13038
law 13039
subst 13000 13001 12766 13037 13040
subst 12301 12931 12768 12998 13041
subst 12301 12768 12309 12928 13042
subst 12301 12309 12312 12765 13043
subst 12296 193 5 12297 13044
mp 12289 12290 13045
intro 13046
mp 12286 1298 13047
intro 13048
gen 13049
mp 196 12279 13050
intro 13051
dne 13052
intro 13053
gen 13054
mp 405 12277 13055
intro 13056
spec 198 1 1298
mp 302 2472 1298
mp 1593 13059 2482
intro 13060
mp 192 13058 13061
intro 13062
gen 13063
mp 396 13057 13064
intro 13065
imp 383 89
all 13067
= 7622 17
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 673 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
* 193 5
spec 373 13079 1298
spec 13078 17 13080
imp 681 89
all 13082
imp 13083 89
spec 13082 1 1298
imp 7629 681
* 438 1
+ 13087 5
= 13088 569
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
imp 5388 13093
imp 13094 89
imp 13095 5397
all 13096
= 376 576
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 242 13102
imp 13103 89
= 576 244
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 242 13109
imp 13110 89
imp 13104 13111
all 13112
all 13113
spec 387 112 1298
spec 13114 17 13115
spec 13097 5 13116
spec 13086 1 13117
mp 383 13118 1298
mp 251 13085 13119
intro 13120
mp 13084 1298 13121
intro 13122
gen 13123
mp 13068 13081 13124
intro 13125
dne 13126
gen 13127
gen 13128
gen 13129
mp 394 13066 13130
intro 13131
mp 382 1298 7768
intro 13133
dne 13134
mp 242 1298 13135
mp 380 1298 1298
intro 13137
intro 13138
mp 382 1298 13139
intro 13140
dne 13141
spec 521 1 1298
= 252 1
= 1 7781
subst 13145 376 127 1298 7792
subst 13144 376 244 7793 13146
mp 245 13143 13147
intro 13148
mp 523 1298 13149
intro 13150
gen 13151
mp 379 13142 13152
intro 13153
dne 13154
mp 248 13136 13155
intro 13156
intro 13157
gen 13158
gen 13159
gen 13160
gen 13161
mp 388 13132 13162
intro 13163
= 362 168
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 360 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 372 13174
all 13175
= 7 168
imp 13177 89
all 13178
imp 13179 89
+ 12280 5
= 13181 0
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 13180 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
ind 372
+ 58 0
= 13193 0
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 293 13198
imp 13199 89
spec 13189 0 1298
mp 293 1298 11531
* 193 0
+ 13203 0
= 13204 0
spec 13195 0 1298
* 6 0
+ 13207 0
= 13208 1
mul0 193
law 13210
add0 13203
law 13212
subst 13209 13203 0 13211 13213
mp 13205 13206 13214
intro 13215
mp 13197 13202 13216
intro 13217
mp 13200 13201 13218
intro 13219
mp 13191 13192 13220
+ 628 5
= 13222 356
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 10630 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
mp 366 1298 1298
intro 13233
intro 13234
mp 368 1298 13235
intro 13236
dne 13237
+ 7829 5
= 13239 618
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 10717 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
= 6 356
imp 13250 89
= 5597 618
imp 13252 89
all 13253
imp 13254 89
+ 628 168
= 13256 356
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13255 13261
imp 13262 89
spec 13247 6 1298
imp 1745 89
= 5602 5
imp 13266 89
all 13267
imp 13268 89
imp 13265 13269
imp 1309 13270
spec 210 6 1298
spec 13271 356 13272
mp 6951 13273 1298
mp 13251 13274 1298
mp 13255 1298 13275
+ 361 6
= 13277 168
spec 13258 1 1298
+ 625 168
= 13280 1
s 362
s 7814
= 13283 193
refl 13282
law 13285
subst 13284 362 17 1298 13286
addS 361 5
law 13288
subst 13281 13282 168 13287 13289
mp 13278 13279 13290
intro 13291
mp 13260 13276 13292
intro 13293
mp 13263 13264 13294
intro 13295
mp 13249 1298 13296
intro 13297
+ 628 0
= 13299 356
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 8569 13304
imp 13305 89
spec 13247 0 1298
spec 293 112 1298
mp 8569 1298 13308
* 356 193
+ 13310 0
= 13311 168
spec 13301 193 1298
+ 8250 0
= 13314 1
+ 361 356
= 8096 1
+ 64 1
+ 64 168
= 13318 13319
= 1 618
= 1 168
refl 6
law 13323
subst 13322 6 356 1298 13324
refl 356
law 13326
subst 13321 356 6 13325 13327
+ 58 6
refl 13329
law 13330
subst 13320 6 356 13328 13331
subst 13317 13277 168 13290 13332
mulS 356 1
law 13334
add0 13310
law 13336
subst 13315 13310 13316 13335 13337
subst 13315 13316 168 13333 13338
mp 13312 13313 13339
intro 13340
mp 13303 13309 13341
intro 13342
mp 13306 13307 13343
intro 13344
mp 13249 1298 13345
intro 13346
mp 13251 13298 13347
intro 13348
dne 13349
mp 13249 1298 13350
intro 13351
gen 13352
mp 365 13238 13353
intro 13354
dne 13355
intro 13356
mp 368 1298 7987
intro 13358
dne 13359
mp 360 13357 13360
mp 13232 1298 13361
intro 13362
gen 13363
mp 371 1298 13364
intro 13365
dne 13366
intro 13367
gen 13368
mp 13176 13221 13369
gen 13370
mp 374 13164 13371
intro 13372
= 8 356
imp 13374 89
all 13375
imp 13376 89
imp 13377 341
imp 302 13378
all 13379
imp 13380 345
imp 13381 89
imp 13382 89
imp 302 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 353 13388
all 13389
= 8 0
imp 13391 89
all 13392
imp 13393 89
imp 13394 341
imp 302 13395
all 13396
imp 13397 200
imp 13398 89
imp 13399 89
imp 302 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
ind 353
= 59 168
imp 13407 89
all 13408
imp 13409 89
imp 13394 13410
imp 302 13411
all 13412
imp 102 89
imp 13413 13414
imp 13415 89
imp 13416 89
imp 293 13417
imp 13418 89
spec 13403 193 1298
= 289 0
imp 13421 89
all 13422
imp 13423 89
spec 181 0 1298
spec 1610 1 1611
spec 1609 0 13426
mp 302 13427 1298
mp 13394 13428 1298
mp 13424 13425 13429
intro 13430
dne 13431
intro 13432
intro 13433
gen 13434
mp 13413 1298 13435
mp 102 13436 7604
intro 13437
mp 13416 13202 13438
intro 13439
mp 13419 13420 13440
intro 13441
mp 13405 13406 13442
= 8 618
imp 13444 89
all 13445
imp 13446 89
imp 13447 341
imp 302 13448
all 13449
imp 692 89
imp 13450 13451
imp 13452 89
imp 13453 89
imp 302 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
* 5 168
= 289 13460
imp 13461 89
all 13462
imp 13463 89
* 17 356
= 59 13465
imp 13466 89
all 13467
imp 13468 89
imp 13377 13469
imp 302 13470
all 13471
= 113 13460
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13472 13477
imp 13478 89
imp 13479 89
imp 13464 13480
imp 13481 89
spec 13457 12743 1298
= 289 168
imp 13484 89
all 13485
imp 13486 89
spec 308 6 4290
mp 302 13488 1298
spec 293 5 1298
mp 13487 13489 13490
mp 13464 1298 13491
imp 13322 89
= 70 112
imp 13494 89
all 13495
imp 13496 89
= 70 148
imp 13498 89
all 13499
imp 13500 89
imp 13497 13501
spec 322 1 1298
spec 321 5 13503
spec 13502 168 13504
imp 421 473
imp 302 13506
spec 13507 1 1298
mp 302 13508 1298
spec 324 17 10840
spec 209 168 8345
mp 13377 13511 1298
mp 13493 13512 1298
mp 360 13510 13513
mp 337 13509 13514
mp 341 13505 13515
mp 13469 1298 13516
intro 13517
= 64 13460
spec 13467 5 1298
= 5158 13465
subst 2479 1 168 1298 2481
* 1 356
= 361 13523
spec 66 168 1298
spec 13524 5 13525
subst 13521 168 1 13522 13526
mp 13519 13520 13527
intro 13528
mp 13469 1298 13529
intro 13530
mp 13493 13518 13531
intro 13532
dne 13533
intro 13534
intro 13535
gen 13536
mp 13472 1298 13537
= 8 13460
imp 13539 89
all 13540
imp 13541 89
spec 4192 1 4193
spec 8510 12743 13543
mp 121 13544 1298
spec 332 1 1298
spec 331 6 13546
mp 13487 13547 13490
mp 13542 13545 13548
mp 13476 13538 13549
intro 13550
mp 13479 13492 13551
intro 13552
mp 13482 13483 13553
intro 13554
intro 13555
mp 121 1298 1298
intro 13557
intro 13558
mp 346 1298 13559
intro 13560
dne 13561
mp 121 13556 13562
intro 13563
mp 344 1298 1298
intro 13565
intro 13566
mp 346 1298 13567
intro 13568
dne 13569
mp 344 13564 13570
intro 13571
mp 347 1298 1298
intro 13573
intro 13574
mp 349 1298 13575
intro 13576
dne 13577
mp 347 13572 13578
intro 13579
mp 349 1298 6913
intro 13581
dne 13582
mp 302 13580 13583
intro 13584
mp 350 13585 1298
mp 13459 1298 13586
intro 13587
gen 13588
mp 352 1298 13589
intro 13590
dne 13591
intro 13592
gen 13593
mp 13390 13443 13594
gen 13595
mp 355 13373 13596
intro 13597
+ 9051 1
= 13599 69
imp 13600 89
all 13601
imp 13602 89
= 25 9051
imp 13604 89
all 13605
imp 13606 89
= 113 9856
imp 13608 89
all 13609
imp 13610 89
+ 9856 1
= 13612 5
imp 13613 89
all 13614
imp 13615 89
imp 13616 121
imp 13611 13617
spec 8511 9048 8512
spec 13618 59 13619
= 5 9048
spec 8352 9048 8353
= 1 9051
refl 9048
law 13624
subst 13623 9048 5 3190 13625
mp 13621 13622 13626
mp 13607 13620 13627
= 13612 148
imp 13629 89
all 13630
imp 13631 89
imp 302 13632
imp 10652 13633
= 147 1823
imp 13635 89
all 13636
imp 13637 89
imp 108 13638
imp 8561 13639
all 13640
= 2338 112
imp 13642 89
all 13643
imp 13644 89
= 1788 148
imp 13646 89
all 13647
imp 13648 89
imp 108 13649
imp 13645 13650
all 13651
all 13652
spec 157 5 1298
spec 13653 5 13654
spec 13641 51 13655
spec 13634 1 13656
mp 1830 13657 1923
mp 302 13658 1298
mp 13603 13628 13659
intro 13660
gen 13661
gen 13662
mp 333 13598 13663
intro 13664
+ 1756 1
= 13666 1752
imp 13667 89
all 13668
imp 13669 89
= 3567 18
imp 13671 89
all 13672
imp 13673 89
imp 13674 8508
all 13675
spec 166 5 1298
spec 13676 1 13677
spec 164 51 13678
= 169 1752
imp 13680 89
all 13681
imp 13682 89
= 13666 168
imp 13684 89
all 13685
imp 13686 89
+ 3518 1
= 13688 356
imp 13689 89
all 13690
imp 13691 89
= 13688 5
imp 13693 89
all 13694
imp 13695 89
imp 1309 13696
imp 13692 13697
+ 3554 1
= 13699 17
imp 13700 89
all 13701
imp 13702 89
= 13699 5
imp 13704 89
all 13705
imp 13706 89
imp 108 13707
imp 13703 13708
all 13709
spec 125 1752 1298
spec 13710 6 13711
spec 13698 4990 13712
= 1752 6
imp 1758 13696
spec 110 1752 1298
spec 13715 6 13716
subst 13322 6 1749 1783 13324
subst 1758 1749 6 13718 1755
mp 13714 13717 13719
mp 13687 13713 13720
= 7 1752
imp 13722 89
all 13723
imp 13724 89
= 722 168
imp 13726 89
all 13727
imp 13728 89
imp 186 1309
imp 13729 13730
spec 1713 193 1715
spec 13731 4990 13732
mp 173 13733 1298
= 193 4990
imp 11573 186
spec 110 193 1298
spec 13736 4990 13737
subst 11576 4990 289 11575 11590
subst 11573 289 4990 13739 11592
mp 13735 13738 13740
mp 13725 13734 13741
mp 13683 13721 13742
mp 13670 13679 13743
intro 13744
gen 13745
gen 13746
mp 326 13665 13747
intro 13748
= 2518 406
imp 13750 89
all 13751
imp 13752 89
* 112 64
= 13754 69
spec 13751 64 1298
* 127 9676
= 13757 1
* 311 5
* 1823 17
= 13760 5158
refl 13759
law 13762
subst 13761 311 17 1298 13763
= 1 13760
spec 3430 5 3437
subst 13765 13759 13754 13766 13763
subst 13758 13759 69 13764 13767
mp 13755 13756 13768
intro 13769
mp 13753 1298 13770
intro 13771
gen 13772
mp 314 1298 13773
intro 13774
dne 13775
intro 13776
gen 13777
gen 13778
gen 13779
mp 323 13749 13780
intro 13781
+ 11129 1
= 13783 69
imp 13784 89
all 13785
imp 13786 89
= 289 11129
imp 13788 89
all 13789
imp 13790 89
= 13783 5
imp 13792 89
all 13793
imp 13794 89
imp 13795 302
imp 13791 13796
spec 1610 11129 1611
spec 13797 59 13798
= 51 11129
= 51 1
imp 13801 302
spec 110 51 1298
spec 13802 11129 13803
= 1 11129
refl 11129
law 13806
subst 13805 11129 51 11144 13807
mp 13800 13804 13808
mp 13791 13799 13809
= 13783 148
imp 13811 89
all 13812
imp 13813 89
imp 302 13814
imp 550 13815
= 8580 1823
imp 13817 89
all 13818
imp 13819 89
imp 108 13820
imp 417 13821
all 13822
spec 8595 5 8596
spec 13823 51 13824
spec 13816 1 13825
mp 298 13826 1298
mp 302 13827 1298
mp 13787 13810 13828
intro 13829
intro 13830
gen 13831
gen 13832
mp 310 13782 13833
intro 13834
imp 97 293
spec 175 0 1298
spec 13836 1 13837
mp 97 13838 4207
gen 13839
mp 294 13835 13840
intro 13841
= 51 225
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 223 13847
imp 13848 89
= 51 244
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 242 13854
imp 13855 89
s 1714
+ 13857 1
= 13858 258
imp 13859 89
all 13860
imp 13861 89
+ 263 1714
= 51 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13862 13868
imp 13869 89
imp 13856 13870
imp 236 13871
all 13872
all 13873
imp 13849 89
imp 13874 13875
imp 13876 89
imp 13877 89
imp 13849 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
spec 285 51 1298
s 11129
= 217 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 51
= 51 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
* 168 51
s 13899
= 7 13900
imp 13901 89
all 13902
imp 13903 89
* 1 13900
+ 13905 5
= 51 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13904 13911
imp 13912 89
+ 4998 1
* 256 51
s 13915
= 13914 13916
imp 13917 89
all 13918
imp 13919 89
* 1 13916
+ 13921 4979
= 51 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13920 13927
imp 13928 89
imp 13913 13929
imp 236 13930
all 13931
all 13932
imp 13898 89
imp 13933 13934
imp 13935 89
imp 13936 89
imp 13898 13937
imp 13938 89
spec 13881 51 1298
+ 216 0
= 13941 13885
spec 13887 0 1298
= 13941 1
+ 51 51
= 1 13885
= 13885 1
= 1 13945
= 13945 1
+ 51 0
s 13950
= 13951 193
add0 51
law 13953
refl 13951
law 13955
subst 13952 13950 51 13954 13956
addS 51 0
law 13958
subst 13949 13951 216 13957 13959
refl 13945
law 13961
subst 13948 13945 216 13960 13962
= 13885 193
refl 13885
law 13965
subst 13964 11129 51 11144 13966
subst 13947 216 13945 13963 13967
subst 13946 13885 13945 13968 13966
+ 13945 0
add0 13945
law 13971
= 13941 11578
refl 13941
law 13974
subst 13973 216 13945 13963 13975
subst 13944 13970 13945 13972 13976
subst 13944 13945 13885 13969 13977
mp 13942 13943 13978
intro 13979
mp 13889 1298 13980
* 0 13885
+ 13982 51
= 51 13983
spec 13893 0 1298
= 1 13983
= 13983 1
+ 0 51
spec 3 51 1298
= 13983 4990
= 13982 1
* 0 13945
spec 49 13945 1298
= 13982 48
refl 13982
law 13995
subst 13994 13885 13945 13968 13996
subst 13991 13992 0 13993 13997
refl 13983
law 13999
subst 13990 13982 0 13998 14000
subst 13987 13988 51 13989 14001
subst 13986 13983 51 14002 14000
mp 13984 13985 14003
intro 14004
mp 13895 13981 14005
intro 14006
mp 13898 1298 14007
mp 13933 1298 7007
mp 13898 14009 14007
intro 14010
mp 13936 14008 14011
intro 14012
mp 13939 13940 14013
intro 14014
mp 13883 13884 14015
intro 14016
gen 14017
mp 288 13842 14018
intro 14019
spec 1713 1 1715
spec 10607 5 14021
spec 5881 1 5882
mp 108 14023 1298
mp 187 14024 1298
mp 186 14022 14025
mp 204 14026 1298
mp 6988 6989 14027
intro 14028
dne 14029
intro 14030
intro 14031
gen 14032
gen 14033
mp 215 14020 14034
intro 14035
mp 192 13058 1298
spec 895 1 1298
+ 618 5
= 14039 1
= 1 133
refl 135
law 14042
subst 14041 135 17 1298 14043
subst 1618 17 135 14044 1620
= 14039 128
+ 51 3514
+ 112 193
+ 127 6
= 1 14049
= 14049 1
+ 127 1749
= 14052 1
+ 51 3566
= 14054 289
spec 5162 1 5163
refl 3545
law 14057
subst 14055 113 3514 14056 14058
+ 127 289
+ 51 128
= 14060 14061
spec 9444 51 9445
spec 14062 1 14063
subst 14053 3545 14047 14059 14064
= 14049 128
refl 14048
law 14067
subst 14066 193 289 11592 14068
subst 14051 3544 14047 14065 14069
subst 14050 14048 14047 14070 14068
+ 3488 1
+ 3542 5
= 14073 1
+ 3542 1
= 14075 14061
spec 11004 112 11005
spec 14076 1 14077
subst 14074 3545 14047 14059 14078
= 14039 13
refl 722
law 14081
subst 14080 356 3488 5181 14082
subst 14040 14072 14047 14079 14083
subst 14040 14047 14048 14071 14084
subst 14046 193 5 12297 14085
subst 14040 135 17 14045 14086
mp 10602 14038 14087
intro 14088
mp 897 1298 14089
intro 14090
gen 14091
mp 196 14037 14092
intro 14093
dne 14094
mp 10605 1298 14095
intro 14096
= 112 113
subst 14098 0 1 2482 3228
subst 4803 25 5 1298 14099
mp 37 1298 14100
intro 14101
dne 14102
mp 10605 1298 14103
intro 14104
mp 192 14097 14105
intro 14106
dne 14107
mp 10605 1298 14108
intro 14109
gen 14110
mp 107 1298 14111
intro 14112
dne 14113
intro 14114
intro 14115
gen 14116
gen 14117
mp 211 14036 14118
intro 14119
imp 186 89
= 8 168
imp 14122 89
all 14123
imp 14124 89
imp 14121 14125
all 14126
imp 206 14127
all 14128
imp 97 89
imp 14130 13394
all 14131
ind 206
mp 97 1298 4207
intro 14134
dne 14135
intro 14136
gen 14137
mp 14132 14133 14138
= 25 356
imp 14140 89
all 14141
imp 14142 89
spec 175 1 1298
spec 174 17 14144
imp 13451 421
spec 14146 1 1298
= 619 6
imp 14148 89
all 14149
imp 14150 89
imp 692 14151
spec 175 17 1298
spec 14152 1 14153
mp 121 14154 1298
subst 1317 193 5 12297 14155
mp 10605 1298 14156
intro 14157
mp 345 14147 14158
mp 337 14145 14159
subst 13447 193 5 12297 14160
mp 14143 1298 14161
intro 14162
gen 14163
mp 196 14037 14164
intro 14165
dne 14166
mp 14125 1298 14167
intro 14168
spec 97 6 1298
subst 13377 0 1 2482 14170
mp 14125 1298 14171
intro 14172
mp 192 14169 14173
intro 14174
dne 14175
intro 14176
gen 14177
intro 14178
gen 14179
mp 14129 14139 14180
mp 207 14120 14181
intro 14182
= 193 0
imp 14184 89
= 6 193
imp 14186 89
all 14187
imp 14188 89
imp 14185 14189
imp 198 14190
all 14191
= 0 0
imp 14193 89
= 0 193
imp 14195 89
all 14196
imp 14197 89
imp 14194 14198
ind 198
mp 14193 1298 4210
intro 14201
dne 14202
intro 14203
mp 14199 14200 14204
= 193 193
spec 14187 1 1298
refl 193
law 14208
mp 14206 14207 14209
intro 14210
intro 14211
intro 14212
gen 14213
mp 14192 14205 14214
mp 199 14183 14215
intro 14216
mp 186 14022 1298
spec 110 1 1298
spec 109 5 14219
subst 3402 5 1 1298 3404
mp 2479 14220 14221
mp 204 14218 14222
mp 6988 6989 14223
intro 14224
intro 14225
gen 14226
gen 14227
mp 190 14217 14228
intro 14229
nz 1
law 14231
+ 5 193
= 14233 1759
+ 1 6
= 14235 11578
= 6 0
imp 14236 14237
+ 1 168
= 14239 13
= 168 5
imp 14240 14241
all 14242
spec 46 193 1298
spec 14243 0 14244
spec 14238 5 14245
+ 17 6
= 14247 1
= 1 1761
refl 1759
law 14250
subst 14249 1759 5 1765 14251
subst 11549 5 1759 14252 1298
+ 17 1749
= 14254 1
+ 17 289
= 14256 11558
spec 9288 51 9289
spec 14257 1 14258
subst 14255 10466 11546 11556 14259
= 14247 25
refl 14233
law 14262
subst 14261 193 289 11592 14263
subst 14248 10465 11546 14260 14264
subst 14248 11546 7 11568 14265
subst 14248 7 1759 14253 14266
mp 14234 14246 14267
mp 14184 14232 14268
mp 89 1298 14269
intro 14270
gen 14271
mp 179 1298 14272
intro 14273
dne 14274
intro 14275
gen 14276
mp 182 14230 14277
intro 14278
spec 13727 1 1298
+ 356 5
= 14281 193
= 1 135
refl 25
law 14284
subst 14283 25 5 1298 14285
subst 3402 5 25 14286 3404
= 14281 1
+ 51 42
s 25
s 135
= 1 14291
= 14291 1
+ 42 51
+ 5 112
+ 14295 51
= 14296 1
+ 1 3486
spec 10467 17 10469
+ 1 1756
+ 5 3518
= 14301 8
refl 14300
law 14303
subst 14302 1756 3486 3517 14304
+ 14295 1
= 14306 9286
spec 22 17 8997
spec 14307 51 14308
subst 14297 14300 14298 14305 14309
subst 14297 14298 14289 14299 14310
s 42
= 1 14296
+ 42 0
s 14314
+ 14295 0
s 14316
= 14317 193
add0 42
law 14319
refl 14315
law 14321
subst 14318 14314 42 14320 14322
addS 42 0
law 14324
subst 14297 14315 14312 14323 14325
refl 14294
law 14327
subst 14313 14294 14312 14326 14328
= 14291 193
spec 3515 1 3516
refl 14290
law 14332
subst 14330 25 42 14331 14333
subst 14293 14312 14294 14329 14334
subst 14293 14294 14289 14311 14335
subst 14292 14290 14289 14336 14333
+ 3488 5
= 14338 1
+ 51 135
= 14340 289
refl 11558
law 14342
subst 14341 25 42 14331 14343
= 14072 3545
spec 11004 17 11005
spec 14345 1 14346
subst 14339 11558 14289 14344 14347
= 14281 13
refl 169
law 14350
subst 14349 168 3486 3532 14351
subst 14288 11557 14289 14348 14352
subst 14288 14289 14290 14337 14353
subst 14282 25 5 14287 14354
mp 170 14280 14355
intro 14356
mp 13729 1298 14357
intro 14358
gen 14359
mp 107 1298 14360
intro 14361
dne 14362
intro 14363
gen 14364
gen 14365
mp 176 14279 14366
intro 14367
spec 130 1 1298
+ 113 5
= 14370 18
= 3567 113
= 3566 112
imp 14372 14373
= 6437 8
= 6436 5
imp 14375 14376
all 14377
spec 40 113 1298
spec 14378 17 14379
spec 14374 5 14380
+ 3566 17
= 14382 1
+ 1 14295
+ 133 5
= 1 14385
= 14385 1
+ 3481 5
= 14388 1
+ 5 3514
spec 32 112 9304
+ 17 3566
= 14392 25
refl 9286
law 14394
subst 14393 113 3514 14056 14395
+ 3481 1
+ 17 128
= 14397 14398
spec 8954 112 8955
spec 14399 1 14400
subst 14389 9286 14390 14396 14401
subst 14389 14390 14384 14391 14402
= 14385 13
spec 5162 5 5163
refl 159
law 14406
subst 14404 135 14295 14405 14407
subst 14387 14306 14384 14403 14408
subst 14386 159 14384 14409 14407
+ 3514 5
+ 5 127
+ 14412 17
= 14413 1
+ 1 135
+ 5 133
= 14416 8
refl 14415
law 14418
subst 14417 135 14295 14405 14419
+ 14412 1
= 14421 3548
spec 22 112 8997
spec 14422 5 14423
subst 14414 14415 14384 14420 14424
= 14382 42
refl 14370
law 14427
subst 14426 113 3514 14056 14428
subst 14383 14411 14384 14425 14429
subst 14383 14384 159 14410 14430
subst 14383 159 18 1298 14431
mp 14371 14381 14432
mp 114 14369 14433
intro 14434
mp 132 1298 14435
intro 14436
gen 14437
mp 162 1298 14438
intro 14439
dne 14440
intro 14441
gen 14442
gen 14443
gen 14444
mp 167 14368 14445
intro 14446
= 5070 146
imp 14448 89
all 14449
imp 14450 89
= 5082 1125
imp 14452 89
all 14453
imp 14454 89
+ 4979 2518
+ 1125 14456
= 14457 146
spec 14453 14456 1298
+ 4984 64
+ 3328 14460
= 14461 1032
= 1 8841
refl 532
law 14464
subst 14463 532 127 1298 14465
subst 7783 127 532 14466 7785
* 8841 5
+ 4984 14468
+ 3328 14469
* 8841 1
= 14470 14471
= 1 3566
refl 113
law 14474
subst 14473 113 17 1298 14475
subst 1618 17 113 14476 1620
= 14470 1
+ 4979 854
+ 1932 14479
+ 64 14480
* 532 113
* 8841 3566
= 1 14483
= 14483 1
+ 5 252
* 14486 3514
+ 17 569
* 14488 14412
= 14489 1
+ 64 4979
+ 1932 854
+ 14491 14492
+ 9676 4984
+ 911 5331
+ 14494 14495
= 14496 1
+ 4979 14492
+ 64 14498
+ 4984 14495
+ 9676 14500
= 14501 9693
+ 4984 8924
+ 911 4985
= 14503 14504
spec 11994 1932 11995
spec 14505 854 14506
refl 14499
law 14508
subst 14502 14498 14480 14507 14509
+ 14494 1
+ 9676 4985
= 14511 14512
spec 9803 4979 9804
spec 14513 14492 14514
subst 14497 14499 14481 14510 14515
* 5 3514
* 252 3514
+ 14517 14518
* 17 14412
* 569 14412
+ 14520 14521
= 14522 1
+ 14491 14518
+ 14494 14521
= 14525 14511
= 14521 1
+ 1931 1125
+ 1831 3328
= 14529 1
+ 1932 1125
+ 911 3328
= 14532 8924
spec 9515 112 9516
refl 14531
law 14535
subst 14533 1125 854 14534 14536
+ 1 3328
= 14529 14538
refl 14528
law 14540
subst 14539 1931 1932 9517 14541
subst 14530 14531 14492 14537 14542
* 569 8
+ 1831 9514
= 14544 14545
* 576 8
+ 1839 12112
= 14547 14548
all 14549
spec 74 252 1298
spec 14550 1 14551
spec 14546 112 14552
subst 14527 14528 14492 14543 14553
refl 14524
law 14555
subst 14526 14518 14492 14554 14556
+ 1 14521
= 14522 14558
= 14520 1
+ 59 4979
+ 69 4984
= 14562 4986
refl 14561
law 14564
subst 14563 59 64 11049 14565
spec 9065 1 9066
spec 72 112 14567
subst 14560 14561 14491 14566 14568
refl 14519
law 14570
subst 14559 14517 14491 14569 14571
subst 14523 14524 14493 14557 14572
* 14488 1
+ 70 9514
= 14574 14575
* 135 1
+ 311 59
= 14577 14578
all 14579
spec 80 5 1298
spec 14580 252 14581
spec 14576 3514 14582
subst 14490 14519 14493 14573 14583
subst 14490 14493 14481 14516 14584
* 14486 113
* 14488 3566
= 14587 14574
refl 14586
law 14589
subst 14588 113 3514 14056 14590
* 1 3566
= 14483 14592
spec 9157 5 9158
refl 14482
law 14595
subst 14593 532 14486 14594 14596
subst 14485 14586 14487 14591 14597
subst 14485 14487 14481 14585 14598
subst 14484 14482 14481 14599 14596
+ 1932 4979
+ 64 14601
+ 854 14602
+ 911 4984
+ 9676 14604
+ 5331 14605
= 14606 1
+ 854 14601
+ 64 14608
+ 5331 14604
+ 9676 14610
= 14611 9693
= 14610 1
+ 854 4979
+ 1932 14614
+ 5331 4984
+ 911 14616
= 14617 8924
+ 5331 1
+ 1 5331
= 14619 14620
spec 15 854 1298
spec 14621 4979 14622
refl 14615
law 14624
subst 14618 14614 14479 14623 14625
+ 5331 8924
+ 911 14619
= 14627 14628
+ 5358 8
+ 5358 1
+ 5 14631
= 14630 14632
all 14633
spec 34 854 1298
spec 14634 1932 14635
spec 14629 4979 14636
subst 14613 14615 14480 14626 14637
refl 14609
law 14639
subst 14612 14608 14480 14638 14640
+ 5331 9693
+ 9676 14619
= 14642 14643
spec 14634 64 14635
spec 14644 14601 14645
subst 14607 14609 14481 14641 14646
* 532 1
+ 4979 14648
+ 854 14649
+ 5331 14469
= 14651 14619
= 14469 1
+ 64 1932
+ 4979 14654
+ 9676 911
+ 4984 14656
= 14657 1
+ 4979 1932
+ 64 14659
+ 4984 911
+ 9676 14661
= 14662 9693
spec 4987 1932 4988
refl 14660
law 14665
subst 14663 14659 14601 14664 14666
+ 4984 9693
= 14668 14512
spec 11994 64 11995
spec 14669 1932 14670
subst 14658 14660 14602 14667 14671
= 14469 4985
= 14468 1
* 14486 1
* 14488 5
= 14676 1
+ 59 1931
+ 69 1831
= 14679 1
+ 64 1931
+ 9676 1831
= 14682 9693
refl 14681
law 14684
subst 14683 1931 1932 9517 14685
= 14679 9521
refl 14678
law 14688
subst 14687 59 64 11049 14689
subst 14680 14681 14654 14686 14690
spec 14576 1 14582
subst 14677 14678 14654 14691 14692
= 14468 64
refl 14648
law 14695
subst 14694 532 14486 14594 14696
subst 14674 14675 14654 14693 14697
refl 14649
law 14699
subst 14673 14648 14654 14698 14700
subst 14653 14655 14602 14672 14701
refl 14650
law 14703
subst 14652 14649 14602 14702 14704
+ 1 14469
= 14470 14706
+ 1125 14649
refl 14708
law 14709
subst 14707 1125 854 14534 14710
subst 14478 14650 14603 14705 14711
subst 14478 14603 14481 14647 14712
subst 14478 14481 14482 14600 14713
subst 14472 113 17 14477 14714
subst 14462 532 127 14467 14715
mp 14458 14459 14716
intro 14717
mp 14455 1298 14718
intro 14719
gen 14720
mp 116 1298 14721
intro 14722
dne 14723
mp 14451 1298 14724
intro 14725
gen 14726
mp 131 1298 14727
intro 14728
dne 14729
intro 14730
intro 14731
gen 14732
gen 14733
gen 14734
gen 14735
mp 158 14447 14736
intro 14737
+ 3478 1
= 14739 133
imp 14740 89
all 14741
imp 14742 89
+ 1128 1
= 14744 3478
imp 14745 89
all 14746
imp 14747 89
+ 3478 8
= 14749 133
spec 14746 8 1298
+ 1128 18
= 14752 3514
+ 8841 1
= 14752 14754
= 14752 1
+ 5 3539
+ 1 14757
+ 532 113
+ 8841 3566
= 1 14760
= 14760 1
+ 14486 3514
+ 14488 14412
= 14764 1
+ 1 3539
+ 5 14766
spec 32 3539 9304
+ 252 3514
+ 5 14769
+ 569 14412
+ 17 14771
= 14772 25
= 14771 1
+ 1 3478
+ 5 1128
= 14776 8
spec 9157 112 9158
refl 14775
law 14779
subst 14777 3478 3539 14778 14780
+ 576 8
+ 5 2413
= 14782 14783
all 14784
spec 34 252 1298
spec 14785 1 14786
spec 3506 112 14787
subst 14774 14775 14766 14781 14788
refl 14770
law 14790
subst 14773 14769 14766 14789 14791
+ 14488 1
+ 17 2370
= 14793 14794
spec 8954 252 8955
spec 14795 3514 14796
subst 14765 14770 14767 14792 14797
subst 14765 14767 14758 14768 14798
+ 14486 113
+ 14488 3566
= 14801 14793
refl 14800
law 14803
subst 14802 113 3514 14056 14804
+ 1 3566
= 14760 14806
refl 14759
law 14808
subst 14807 532 14486 14594 14809
subst 14762 14800 14763 14805 14810
subst 14762 14763 14758 14799 14811
subst 14761 14759 14758 14812 14809
+ 3539 13
+ 127 569
+ 14815 9006
= 14816 1
+ 1 14486
+ 112 14818
+ 5 14488
+ 127 14820
= 14821 1
+ 112 14486
+ 1 14823
+ 127 14488
+ 5 14825
= 14826 8
+ 127 25
= 14828 14398
spec 9444 5 9445
spec 14829 252 14830
refl 14824
law 14832
subst 14827 14823 14757 14831 14833
spec 3549 14486 9452
subst 14822 14824 14758 14834 14835
+ 252 13
+ 112 14837
+ 569 9006
+ 127 14839
= 14840 128
= 14839 1
+ 1 532
+ 5 8841
= 14844 8
refl 14843
law 14846
subst 14845 532 14486 14594 14847
spec 3506 5 14787
subst 14842 14843 14818 14848 14849
refl 14838
law 14851
subst 14841 14837 14818 14850 14852
+ 14815 1
+ 127 2370
= 14854 14855
+ 532 1
= 14857 9441
all 14858
spec 23 112 1298
spec 14859 252 14860
spec 14856 13 14861
subst 14817 14838 14819 14853 14862
subst 14817 14819 14758 14836 14863
+ 3539 8
+ 14815 18
= 14866 14854
refl 14865
law 14868
subst 14867 8 13 9246 14869
+ 1 18
= 14752 14871
refl 14749
law 14873
subst 14872 3478 3539 14778 14874
subst 14756 14865 14814 14870 14875
subst 14756 14814 14758 14864 14876
subst 14756 14758 14759 14813 14877
subst 14755 113 17 14477 14878
subst 14753 532 127 14467 14879
mp 14750 14751 14880
intro 14881
mp 14748 1298 14882
intro 14883
gen 14884
mp 116 1298 14885
intro 14886
dne 14887
mp 14743 1298 14888
intro 14889
gen 14890
mp 131 1298 14891
intro 14892
dne 14893
intro 14894
intro 14895
gen 14896
gen 14897
gen 14898
gen 14899
mp 145 14738 14900
intro 14901
= 3547 17
spec 13643 8 1298
+ 252 18
= 14905 1
= 14905 13
= 1 6436
subst 14908 3566 112 1298 6570
refl 112
law 14910
subst 10795 112 3566 14909 14911
+ 1 14412
+ 6436 5
= 1 14914
= 14914 1
+ 6749 5
= 14917 1
+ 5 5161
spec 32 127 9304
+ 17 532
= 14921 25
spec 3495 1 3496
refl 3548
law 14924
subst 14922 128 5161 14923 14925
+ 6749 1
+ 17 2338
= 14927 14928
spec 8954 127 8955
spec 14929 1 14930
subst 14918 3548 14919 14926 14931
subst 14918 14919 14913 14920 14932
= 14914 13
spec 3495 5 3496
refl 3567
law 14936
subst 14934 3566 14412 14935 14937
subst 14916 14421 14913 14933 14938
subst 14915 3567 14913 14939 14937
+ 127 13
+ 252 9006
= 14942 1
+ 5 6436
= 14944 8
refl 14806
law 14946
subst 14945 3566 14412 14935 14947
spec 3507 1 3508
spec 9443 5 14949
subst 14943 14806 14913 14948 14950
= 14905 2338
refl 3547
law 14953
subst 14952 8 13 9246 14954
subst 14906 14941 14913 14951 14955
subst 14906 14913 3567 14940 14956
subst 14907 3566 112 14912 14957
subst 14906 113 17 14477 14958
mp 14903 14904 14959
intro 14960
mp 13645 1298 14961
intro 14962
gen 14963
mp 116 1298 14964
intro 14965
dne 14966
mp 8508 1298 14967
intro 14968
gen 14969
mp 116 1298 14970
intro 14971
dne 14972
intro 14973
intro 14974
gen 14975
gen 14976
gen 14977
mp 126 14902 14978
intro 14979
= 1759 1
spec 106 0 1298
= 1761 1
subst 14983 5 1 1298 1765
mp 14981 14982 14984
intro 14985
intro 14986
gen 14987
gen 14988
mp 111 14980 14989
intro 14990
= 4990 193
spec 100 51 1298
= 1 6
subst 14994 193 289 11592 14209
subst 11577 289 193 14995 11575
mp 14992 14993 14996
intro 14997
gen 14998
mp 103 14991 14999
intro 15000
spec 95 1 1298
spec 3 1 1298
mp 3 15002 15003
intro 15004
gen 15005
mp 98 15001 15006
intro 15007
= 11578 1
spec 90 0 1298
mp 15009 15010 11582
intro 15011
gen 15012
mp 93 15008 15013
intro 15014
* 69 193
* 5 193
* 17 15017
= 15016 15018
imp 84 15019
all 15020
* 59 0
* 1 0
* 5 15023
= 15022 15024
ind 84
* 69 0
= 15027 1
* 5 0
= 4225 70
= 1 15029
mul0 1
law 15032
refl 15023
law 15034
subst 15031 15023 0 15033 15035
refl 15029
law 15037
subst 15030 0 15023 15036 15038
= 1 4225
mul0 5
law 15041
subst 15040 15029 0 15042 15038
subst 1593 15029 15024 15039 15043
mul0 59
law 15045
subst 15028 0 15024 15044 15046
mp 15025 15026 15047
* 406 6
= 15049 1
+ 82 69
* 406 5
+ 15052 406
= 15053 1
+ 83 69
+ 12219 406
= 15056 1
+ 59 5
* 17 15058
+ 69 17
* 112 15060
= 15061 311
* 17 6
= 1 15063
mulS 5 1
law 15065
refl 15017
law 15067
subst 15064 15017 15058 15066 15068
refl 15059
law 15070
subst 15062 15058 15017 15069 15071
= 1 15061
+ 69 1
* 112 15074
+ 12219 311
= 15075 15076
spec 9869 59 9870
spec 15077 5 15078
subst 15073 15059 15055 15079 15071
subst 15057 15059 15018 15072 15080
= 15053 11351
refl 15051
law 15083
subst 15082 82 83 1298 15084
subst 15054 15055 15018 15081 15085
mulS 69 1
law 15087
subst 15050 15051 15018 15086 15088
intro 15089
gen 15090
mp 15021 15048 15091
gen 15092
gen 15093
mp 87 15015 15094
intro 15095
+ 112 17
* 15097 5
= 15098 1
* 1 18
* 5 15097
= 15101 1
+ 5158 64
+ 4979 9676
= 15104 1
+ 70 64
+ 148 9676
= 15107 4163
spec 66 1 1298
spec 65 5 15109
refl 15106
law 15111
subst 15108 64 59 15110 15112
+ 1 9676
= 15104 15114
spec 65 17 15109
refl 15103
law 15117
subst 15115 5158 70 15116 15118
subst 15105 15106 77 15113 15119
* 5 113
+ 4979 59
= 15121 15122
spec 73 17 9101
spec 15123 5 15124
subst 15102 15103 77 15120 15125
* 15097 1
* 1 15097
= 15127 15128
spec 66 18 1298
spec 15129 1 15130
subst 15099 15100 77 15126 15131
gen 15132
gen 15133
gen 15134
mp 81 15096 15135
intro 15136
* 17 14233
* 17 193
+ 69 15139
= 15138 15140
imp 72 15141
all 15142
* 5 11578
+ 59 15029
= 15144 15145
ind 72
* 17 1759
= 15148 1
= 69 1
+ 59 0
+ 69 0
= 15152 15074
refl 15151
law 15154
subst 15153 0 15029 15043 15155
= 1 15152
add0 59
law 15158
subst 15157 15151 59 15159 15155
subst 15150 15151 15145 15156 15160
= 15148 70
refl 15144
law 15163
subst 15162 11578 1 11582 15164
subst 15149 59 15145 15161 15165
mp 15146 15147 15166
* 112 14247
= 15168 1
* 17 9
s 18
* 112 15171
= 15172 1
+ 68 17
* 112 18
+ 15175 112
= 15176 1
+ 71 17
+ 406 148
+ 15179 112
= 15180 1
+ 70 17
+ 69 15182
+ 148 112
+ 406 15184
+ 406 1
= 15185 15186
* 112 6
= 1 15188
mulS 17 1
law 15190
refl 15139
law 15192
subst 15189 15139 15182 15191 15193
refl 15183
law 15195
subst 15187 15182 15139 15194 15196
+ 15179 1
+ 406 4163
= 15198 15199
+ 3097 5
+ 15201 1
+ 3097 8
= 15202 15203
all 15204
spec 23 69 1298
spec 15205 70 15206
spec 15200 17 15207
subst 15181 15183 15140 15197 15208
= 15176 3514
refl 15174
law 15211
subst 15210 68 71 1298 15212
subst 15177 15178 15140 15209 15213
mulS 17 8
law 15215
subst 15173 15174 15140 15214 15216
= 15168 311
addS 5 1
law 15219
refl 15138
law 15221
subst 15218 14233 9 15220 15222
subst 15169 15170 15140 15217 15223
intro 15224
gen 15225
mp 15143 15167 15226
gen 15227
gen 15228
mp 75 15137 15229
intro 15230
= 15017 13079
imp 65 15232
all 15233
= 15023 48
ind 65
= 15029 1
* 0 5
= 1 15238
spec 49 1 1298
refl 48
law 15241
subst 15239 48 0 15240 15242
subst 15237 0 48 15243 15033
mp 15235 15236 15244
= 15063 1
= 15060 1
+ 64 5
* 6 17
= 1 15249
spec 62 1 1298
spec 61 5 15251
refl 13079
law 15253
subst 15250 13079 15248 15252 15254
= 15060 42
refl 15058
law 15257
subst 15256 59 64 1298 15258
subst 15247 15248 13079 15255 15259
subst 15246 15058 13079 15260 15066
intro 15261
gen 15262
mp 15234 15245 15263
gen 15264
mp 67 15231 15265
intro 15266
* 6 193
+ 15017 193
= 15268 15269
imp 61 15270
all 15271
+ 15023 0
= 13203 15273
ind 61
= 13207 1
+ 15029 0
= 1 15277
add0 15023
law 15279
refl 15273
law 15281
subst 15278 15273 15023 15280 15282
subst 1593 15023 15273 15283 15036
subst 15276 0 15273 15284 13211
mp 15274 15275 15285
* 168 6
= 15287 1
+ 11800 168
= 15289 1
+ 60 6
+ 69 5
+ 15292 168
= 15293 1
+ 60 5
s 15295
+ 15292 17
s 15297
= 15298 1
+ 15058 1
s 15300
+ 15060 5
s 15302
= 15303 1
+ 15058 193
+ 15060 6
= 15306 14235
refl 15305
law 15308
subst 15307 15058 15017 15069 15309
= 1 15306
addS 15058 1
law 15312
subst 15311 15305 15301 15313 15309
subst 15304 15305 15269 15310 15314
= 15298 193
+ 15292 1
+ 15074 5
= 15317 15318
+ 502 1
+ 15186 5
= 15320 15321
all 15322
spec 29 59 1298
spec 15323 1 15324
spec 15319 5 15325
refl 15296
law 15327
subst 15316 15295 15300 15326 15328
subst 15299 15301 15269 15315 15329
addS 60 5
law 15331
subst 15294 15296 15269 15330 15332
= 15289 14239
subst 15334 58 60 1298 13331
subst 15290 15291 15269 15333 15335
mulS 6 1
law 15337
subst 15288 13329 15269 15336 15338
intro 15339
gen 15340
mp 15272 15286 15341
gen 15342
mp 63 15267 15343
intro 15344
* 51 193
= 15346 193
imp 56 15347
all 15348
* 51 0
= 15350 0
ind 56
mul0 51
law 15353
mp 15351 15352 15354
* 51 6
= 15356 1
+ 55 51
+ 218 51
= 15359 1
+ 55 0
s 15361
+ 218 0
s 15363
= 15364 1
s 55
= 219 193
refl 15366
law 15368
subst 15367 55 1 1298 15369
= 15364 193
add0 55
law 15372
refl 15362
law 15374
subst 15371 15361 55 15373 15375
subst 15365 15366 193 15370 15376
addS 55 0
law 15378
subst 15360 15362 193 15377 15379
mulS 51 1
law 15381
subst 15357 15358 193 15380 15382
intro 15383
gen 15384
mp 15349 15355 15385
mp 57 15345 15386
intro 15387
= 9048 1
+ 15023 1
+ 15029 5
= 15391 1
= 15391 13
refl 15390
law 15394
subst 15393 15023 0 15033 15395
subst 15392 2 1 15003 15396
mulS 1 0
law 15398
subst 15389 15390 1 15397 15399
gen 15400
mp 54 15388 15401
intro 15402
* 0 193
= 15404 0
imp 49 15405
all 15406
* 0 0
= 15408 0
ind 49
mul0 0
law 15411
mp 15409 15410 15412
* 0 6
= 15414 1
+ 48 0
+ 15238 0
= 15417 1
add0 48
law 15419
subst 15418 48 0 1298 15420
mulS 0 1
law 15422
subst 15415 15416 0 15421 15423
intro 15424
gen 15425
mp 15407 15413 15426
mp 50 15403 15427
intro 15428
= 113 25
imp 15430 4046
= 128 8
= 127 5
imp 15432 15433
all 15434
spec 40 17 1298
spec 15435 5 15436
spec 15431 1 15437
= 135 1
= 14295 1
spec 14 5 11574
subst 15440 13 8 15441 1298
subst 15439 42 8 15442 14331
mp 36 15438 15443
intro 15444
gen 15445
gen 15446
gen 15447
mp 47 15429 15448
intro 15449
+ 17 193
= 15451 14233
imp 15452 37
imp 38 15453
all 15454
= 1759 11578
imp 15456 104
ind 38
subst 14983 11578 1 11582 1298
subst 3897 1759 1 15459 14252
intro 15460
mp 15457 15458 15461
= 14290 9
inj 25 8
law 15464
+ 112 6
= 15466 1
subst 15467 14233 9 15220 1298
= 1 15466
addS 17 1
law 15470
refl 15451
law 15472
subst 15469 15451 14290 15471 15473
subst 14293 15451 9 15468 15474
mp 15463 15465 15475
mp 36 1298 15476
intro 15477
intro 15478
gen 15479
mp 15455 15462 15480
gen 15481
gen 15482
mp 41 15450 15483
intro 15484
+ 112 18
= 15486 1
+ 15097 5
= 15488 1
+ 9006 1
+ 17 112
+ 15491 1
= 15492 9720
spec 8954 17 8955
spec 15493 1 15494
= 15488 13
spec 3515 5 3516
refl 19
law 15498
subst 15496 18 9006 15497 15499
subst 15489 15490 31 15495 15500
= 1 15488
+ 15097 1
= 15503 9719
spec 3569 5 3570
spec 15504 1 15505
subst 15502 19 20 15506 15499
subst 15487 19 31 15501 15507
gen 15508
gen 15509
gen 15510
mp 35 15485 15511
intro 15512
+ 17 13
+ 135 17
= 1 15515
spec 3569 1 3570
spec 8953 5 15517
refl 26
law 15519
subst 15516 26 15514 15518 15520
= 15486 113
refl 20
law 15523
subst 15522 8 13 9246 15524
subst 15487 15514 26 15521 15525
subst 15489 20 26 15526 15506
gen 15527
gen 15528
gen 15529
mp 30 15513 15530
intro 15531
+ 18 193
+ 17 14233
= 15533 15534
imp 21 15535
all 15536
+ 8 0
+ 5 11578
= 15538 15539
ind 21
+ 18 0
= 15542 1
= 18 25
= 1 1759
refl 11578
law 15546
subst 15545 11578 1 11582 15547
refl 8
law 15549
subst 15544 1 11578 15548 15550
add0 8
law 15552
subst 15543 8 15539 15551 15553
mp 15540 15541 15554
+ 15097 6
= 15556 1
s 19
s 15488
= 15559 1
s 20
s 15486
= 15562 1
+ 17 9
+ 112 15171
= 15565 113
= 1 14247
subst 15567 14233 9 15220 14263
refl 15564
law 15569
subst 15566 9 14233 15568 15570
= 1 15565
addS 17 8
law 15573
subst 15572 15564 15561 15574 15570
subst 15563 15564 15534 15571 15575
= 15559 193
refl 15558
law 15578
subst 15577 19 20 1298 15579
subst 15560 15561 15534 15576 15580
addS 18 1
law 15582
subst 15557 15558 15534 15581 15583
intro 15584
gen 15585
mp 15537 15555 15586
gen 15587
gen 15588
mp 24 15532 15589
intro 15590
= 14233 11541
imp 14 15592
all 15593
= 11578 2
ind 14
+ 0 5
= 1 15597
refl 2
law 15599
subst 15598 2 1 15003 15600
subst 14981 1 2 15601 11582
mp 15595 15596 15602
= 15171 1
s 13
= 1 11544
spec 11 1 1298
spec 10 5 15607
subst 15606 11541 15605 15608 11594
= 15171 193
refl 9
law 15611
subst 15610 8 13 1298 15612
subst 15604 15605 11541 15609 15613
subst 14248 9 11541 15614 15220
intro 15615
gen 15616
mp 15594 15603 15617
gen 15618
mp 16 15591 15619
intro 15620
+ 6 193
s 14233
= 15622 15623
imp 10 15624
all 15625
+ 193 0
= 15627 11579
ind 10
+ 6 0
= 15630 1
subst 14186 1 11578 15548 14209
add0 193
law 15633
subst 15631 193 11579 15632 15634
mp 15628 15629 15635
+ 168 6
= 15637 1
s 7
s 11547
= 15640 1
s 9
s 15171
= 15643 193
refl 15642
law 15645
subst 15644 9 14233 15568 15646
= 15640 193
refl 15639
law 15649
subst 15648 7 9 1298 15650
subst 15641 15642 15623 15647 15651
addS 6 1
law 15653
subst 15638 15639 15623 15652 15654
intro 15655
gen 15656
mp 15626 15636 15657
gen 15658
mp 12 15621 15659
intro 15660
+ 0 193
= 15662 193
imp 3 15663
all 15664
+ 0 0
= 15666 0
ind 3
add0 0
law 15669
mp 15667 15668 15670
+ 0 6
= 15672 1
s 2
s 15597
= 15675 193
refl 15674
law 15677
subst 15676 2 1 1298 15678
addS 0 1
law 15680
subst 15673 15674 193 15679 15681
intro 15682
gen 15683
mp 15665 15671 15684
mp 4 15661 15685"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False))) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 * n3) = n0)))) → False))))) :=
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
