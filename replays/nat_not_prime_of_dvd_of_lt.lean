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
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
= 12 0
imp 13 5
all 14
imp 15 5
s 0
+ 17 1
= 18 3
imp 19 5
all 20
imp 21 5
= 12 3
imp 23 5
all 24
imp 25 5
* 3 1
= 27 0
imp 28 5
all 29
imp 30 5
= 1 10
imp 32 5
= 1 3
imp 33 34
imp 31 35
all 36
imp 37 5
imp 26 38
imp 39 5
imp 40 5
imp 22 41
imp 16 42
imp 8 43
all 44
all 45"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
s 17
+ 118 1
= 119 5
imp 120 90
all 121
imp 122 90
imp 88 90
imp 123 124
all 125
all 126
= 70 5
imp 128 90
all 129
imp 130 90
= 5 51
imp 132 90
s 51
+ 134 1
= 135 5
imp 136 90
all 137
imp 138 90
= 59 17
imp 140 90
all 141
imp 142 90
= 1 51
imp 144 90
= 1 5
imp 145 146
imp 143 147
all 148
imp 149 90
imp 139 150
imp 151 90
imp 152 90
imp 124 153
imp 133 154
imp 131 155
all 156
all 157
* 97 1
= 159 5
imp 160 90
all 161
imp 162 90
= 17 51
imp 164 90
= 17 1
imp 166 90
imp 167 153
imp 165 168
imp 163 169
hyp
spec 157 5 171
spec 170 1 172
mp 131 173 171
= 51 5
= 135 17
imp 176 90
all 177
imp 178 90
= 51 1
imp 180 90
imp 139 181
spec 126 51 171
spec 182 5 183
mp 179 184 171
= 1 17
refl 5
law 187
subst 186 5 51 171 188
mp 175 185 189
intro 190
mp 133 174 191
s 97
+ 193 1
= 194 5
imp 195 90
all 196
imp 197 90
imp 198 167
spec 126 5 171
spec 199 1 200
mp 123 201 171
mp 124 192 202
intro 203
intro 204
intro 205
gen 206
gen 207
intro 208
mp 149 171 171
intro 210
intro 211
mp 151 171 212
intro 213
dne 214
spec 148 5 215
mp 131 216 171
mp 133 217 171
mp 88 171 218
intro 219
intro 220
intro 221
intro 222
gen 223
gen 224
mp 158 209 225
intro 226
= 119 17
imp 228 90
all 229
imp 230 90
spec 116 5 171
= 8 17
imp 233 90
all 234
imp 235 90
= 194 17
imp 237 90
all 238
imp 239 90
imp 93 198
imp 240 241
v n4
s 243
+ 244 1
= 245 17
imp 246 90
all 247
imp 248 90
= 245 5
imp 250 90
all 251
imp 252 90
imp 93 253
imp 249 254
all 255
spec 110 6 171
spec 256 1 257
spec 242 5 258
mp 123 259 171
spec 95 1 171
spec 94 5 261
subst 186 5 1 171 188
mp 146 262 263
mp 236 260 264
mp 231 232 265
intro 266
intro 267
gen 268
gen 269
mp 127 227 270
intro 271
s 1
= 273 0
nz 1
law 275
+ 5 273
+ 5 0
= 277 278
+ 1 6
+ 1 0
= 280 281
= 6 0
imp 282 283
+ 1 118
= 285 13
= 118 5
imp 286 287
all 288
spec 46 273 171
spec 289 0 290
spec 284 5 291
+ 17 6
= 293 1
+ 118 5
= 295 1
+ 17 0
= 1 297
add0 5
law 299
refl 278
law 301
subst 298 278 5 300 302
subst 296 5 278 303 171
+ 51 13
= 1 295
+ 51 5
+ 307 1
+ 51 17
+ 309 5
= 310 1
+ 51 8
+ 51 18
+ 51 1
= 313 314
= 25 42
spec 15 5 171
spec 316 1 317
refl 312
law 319
subst 315 8 13 318 320
+ 309 1
+ 51 25
= 322 323
= 308 312
all 325
spec 23 51 171
spec 326 5 327
spec 324 1 328
subst 311 312 305 321 329
= 295 13
= 118 1
+ 5 51
spec 316 51 317
+ 17 51
= 1 335
= 335 1
s 278
s 297
= 339 273
refl 338
law 341
subst 340 278 5 300 342
addS 5 0
law 344
subst 337 338 6 343 345
refl 333
law 347
subst 336 333 6 346 348
subst 332 333 307 334 349
refl 7
law 351
subst 331 6 307 350 352
subst 296 308 305 330 353
subst 306 7 305 354 352
+ 5 314
+ 17 307
= 357 1
+ 17 314
= 359 323
+ 97 8
+ 5 98
= 361 362
all 363
spec 34 5 171
spec 364 51 365
spec 360 1 366
subst 358 312 305 321 367
= 293 25
= 6 1
+ 1 51
spec 15 1 171
spec 14 51 372
= 1 333
= 333 1
s 281
= 338 273
add0 1
law 378
refl 376
law 380
subst 377 281 1 379 381
addS 1 0
law 383
subst 375 376 273 382 384
refl 371
law 386
subst 374 371 273 385 387
subst 370 371 314 373 388
refl 277
law 390
subst 369 273 314 389 391
subst 294 356 305 368 392
subst 294 305 7 355 393
subst 294 7 278 304 394
mp 279 292 395
mp 274 276 396
mp 90 171 397
intro 398
gen 399
mp 114 171 400
intro 401
dne 402
intro 403
gen 404
mp 117 272 405
intro 406
+ 243 1
= 408 17
imp 409 90
all 410
imp 411 90
v n5
+ 413 1
= 414 97
imp 415 90
all 416
imp 417 90
+ 243 8
= 419 17
spec 416 8 171
+ 413 18
= 422 1
= 1 97
+ 243 5
= 1 425
refl 98
law 427
subst 426 98 17 171 428
refl 17
law 430
subst 424 17 98 429 431
= 422 13
= 1 243
+ 413 17
= 1 435
refl 425
law 437
subst 436 425 97 171 438
refl 97
law 440
subst 434 97 425 439 441
+ 5 243
+ 1 443
+ 425 1
+ 435 5
= 1 446
= 446 1
+ 443 1
+ 17 413
+ 450 5
= 451 1
+ 1 243
+ 5 453
spec 364 1 365
spec 32 243 455
+ 5 408
+ 413 5
+ 17 458
= 459 25
+ 1 413
= 414 461
spec 15 243 171
spec 462 1 463
refl 457
law 465
subst 460 408 453 464 466
+ 450 1
+ 17 414
= 468 469
+ 97 5
+ 471 1
= 472 361
all 473
spec 23 5 171
spec 474 243 475
spec 470 1 476
subst 452 457 454 467 477
subst 452 454 444 456 478
= 446 13
spec 462 5 463
refl 445
law 482
subst 480 425 443 481 483
subst 448 449 444 479 484
subst 447 445 444 485 483
+ 243 13
+ 5 17
+ 413 488
= 489 1
+ 1 425
+ 5 435
= 492 8
refl 491
law 494
subst 493 425 443 481 495
+ 413 8
+ 5 414
= 497 498
v n6
+ 500 8
+ 500 1
+ 5 502
= 501 503
all 504
spec 34 243 171
spec 505 1 506
spec 499 5 507
subst 490 491 444 496 508
= 422 414
refl 419
law 511
subst 510 8 13 318 512
subst 423 487 444 509 513
subst 423 444 445 486 514
subst 433 425 97 442 515
subst 423 98 17 432 516
mp 420 421 517
intro 518
mp 418 171 519
intro 520
gen 521
mp 101 171 522
intro 523
dne 524
mp 412 171 525
intro 526
gen 527
mp 101 171 528
intro 529
dne 530
intro 531
intro 532
gen 533
gen 534
gen 535
mp 111 407 536
intro 537
= 278 1
spec 91 0 171
= 297 1
subst 541 5 1 171 300
mp 539 540 542
intro 543
intro 544
gen 545
gen 546
mp 96 538 547
intro 548
* 69 273
* 5 273
* 17 551
= 550 552
imp 84 553
all 554
* 59 0
* 1 0
* 5 557
= 556 558
ind 84
* 69 0
= 561 1
= 0 1
* 5 0
* 17 0
= 565 70
= 1 564
mul0 1
law 568
refl 557
law 570
subst 567 557 0 569 571
refl 564
law 573
subst 566 0 557 572 574
= 1 565
mul0 5
law 577
subst 576 564 0 578 574
subst 563 564 558 575 579
mul0 59
law 581
subst 562 0 558 580 582
mp 559 560 583
* 97 17
* 585 6
= 586 1
+ 82 69
* 585 5
+ 589 585
= 590 1
+ 83 69
* 97 69
+ 593 585
= 594 1
+ 59 5
* 17 596
+ 69 17
* 97 598
= 599 159
* 17 6
= 1 601
mulS 5 1
law 603
refl 551
law 605
subst 602 551 596 604 606
refl 597
law 608
subst 600 596 551 607 609
= 1 599
+ 69 1
* 97 612
+ 593 159
= 613 614
* 243 8
* 243 5
* 243 1
+ 617 618
= 616 619
all 620
spec 74 17 171
spec 621 59 622
spec 615 5 623
subst 611 597 592 624 609
subst 595 597 552 610 625
+ 1 585
= 590 627
refl 588
law 629
subst 628 82 83 171 630
subst 591 592 552 626 631
mulS 69 1
law 633
subst 587 588 552 632 634
intro 635
gen 636
mp 555 584 637
gen 638
gen 639
mp 87 549 640
intro 641
+ 97 17
* 643 5
= 644 1
* 1 18
* 5 643
= 647 1
* 1 17
+ 649 64
* 5 97
* 5 17
+ 651 652
= 653 1
+ 70 64
* 97 5
+ 656 652
+ 656 1
= 657 658
spec 66 1 171
spec 65 5 660
refl 655
law 662
subst 659 64 59 661 663
+ 1 652
= 653 665
spec 65 17 660
refl 650
law 668
subst 666 649 70 667 669
subst 654 655 77 664 670
* 5 98
+ 651 59
= 672 673
spec 74 1 171
spec 73 17 675
spec 674 5 676
subst 648 650 77 671 677
* 643 1
* 1 643
= 679 680
spec 66 18 171
spec 681 1 682
subst 645 646 77 678 683
gen 684
gen 685
gen 686
mp 81 642 687
intro 688
* 17 277
* 17 273
+ 69 691
= 690 692
imp 72 693
all 694
* 5 281
+ 59 564
= 696 697
ind 72
* 17 278
= 700 1
= 69 1
+ 59 0
+ 69 0
= 704 612
refl 703
law 706
subst 705 0 564 579 707
= 1 704
add0 59
law 710
subst 709 703 59 711 707
subst 702 703 697 708 712
= 700 70
refl 696
law 715
subst 714 281 1 379 716
subst 701 59 697 713 717
mp 698 699 718
* 97 293
= 720 1
* 17 9
s 18
* 97 723
= 724 1
+ 68 17
* 97 18
+ 727 97
= 728 1
+ 71 17
+ 585 656
+ 731 97
= 732 1
+ 70 17
+ 69 734
+ 656 97
+ 585 736
+ 585 1
= 737 738
* 97 6
= 1 740
mulS 17 1
law 742
refl 691
law 744
subst 741 691 734 743 745
refl 735
law 747
subst 739 734 691 746 748
+ 731 1
+ 585 658
= 750 751
* 243 97
+ 753 5
+ 754 1
+ 753 8
= 755 756
all 757
spec 23 69 171
spec 758 70 759
spec 752 17 760
subst 733 735 692 749 761
+ 1 97
= 728 763
refl 726
law 765
subst 764 68 71 171 766
subst 729 730 692 762 767
mulS 17 8
law 769
subst 725 726 692 768 770
= 720 159
addS 5 1
law 773
refl 690
law 775
subst 772 277 9 774 776
subst 721 722 692 771 777
intro 778
gen 779
mp 695 719 780
gen 781
gen 782
mp 75 689 783
intro 784
* 273 5
= 551 786
imp 65 787
all 788
= 557 48
ind 65
= 564 1
* 0 5
= 1 793
spec 49 1 171
refl 48
law 796
subst 794 48 0 795 797
subst 792 0 48 798 569
mp 790 791 799
= 601 1
= 598 1
+ 64 5
* 6 17
= 1 804
spec 62 1 171
spec 61 5 806
refl 786
law 808
subst 805 786 803 807 809
= 598 42
refl 596
law 812
subst 811 59 64 171 813
subst 802 803 786 810 814
subst 801 596 786 815 604
intro 816
gen 817
mp 789 800 818
gen 819
mp 67 785 820
intro 821
* 6 273
+ 551 273
= 823 824
imp 61 825
all 826
* 273 0
+ 557 0
= 828 829
ind 61
* 6 0
= 832 1
+ 564 0
= 1 834
add0 557
law 836
refl 829
law 838
subst 835 829 557 837 839
subst 563 557 829 840 572
mul0 273
law 842
subst 833 0 829 841 843
mp 830 831 844
* 118 6
= 846 1
+ 58 6
* 118 5
+ 849 118
= 850 1
+ 60 6
+ 69 5
+ 853 118
= 854 1
+ 60 5
s 856
+ 853 17
s 858
= 859 1
+ 596 1
s 861
+ 598 5
s 863
= 864 1
+ 596 273
+ 598 6
= 867 280
refl 866
law 869
subst 868 596 551 607 870
= 1 867
addS 596 1
law 873
subst 872 866 862 874 870
subst 865 866 824 871 875
= 859 273
+ 853 1
+ 612 5
= 878 879
+ 585 5
+ 881 1
+ 738 5
= 882 883
all 884
spec 29 59 171
spec 885 1 886
spec 880 5 887
refl 857
law 889
subst 877 856 861 888 890
subst 860 862 824 876 891
addS 60 5
law 893
subst 855 857 824 892 894
= 850 285
refl 848
law 897
subst 896 58 60 171 898
subst 851 852 824 895 899
mulS 6 1
law 901
subst 847 848 824 900 902
intro 903
gen 904
mp 827 845 905
gen 906
mp 63 822 907
intro 908
* 51 273
= 910 273
imp 56 911
all 912
* 51 0
= 914 0
ind 56
mul0 51
law 917
mp 915 916 918
* 51 6
= 920 1
+ 55 51
* 51 5
+ 923 51
= 924 1
+ 55 0
s 926
+ 923 0
s 928
= 929 1
s 55
s 923
= 932 273
refl 931
law 934
subst 933 55 1 171 935
= 929 273
add0 55
law 938
refl 927
law 940
subst 937 926 55 939 941
subst 930 931 273 936 942
addS 55 0
law 944
subst 925 927 273 943 945
mulS 51 1
law 947
subst 921 922 273 946 948
intro 949
gen 950
mp 913 919 951
mp 57 909 952
intro 953
* 5 51
= 955 1
+ 557 1
+ 564 5
= 958 1
spec 3 1 171
= 958 13
refl 957
law 962
subst 961 557 0 569 963
subst 959 2 1 960 964
mulS 1 0
law 966
subst 956 957 1 965 967
gen 968
mp 54 954 969
intro 970
* 0 273
= 972 0
imp 49 973
all 974
* 0 0
= 976 0
ind 49
mul0 0
law 979
mp 977 978 980
* 0 6
= 982 1
+ 48 0
+ 793 0
= 985 1
add0 48
law 987
subst 986 48 0 171 988
mulS 0 1
law 990
subst 983 984 0 989 991
intro 992
gen 993
mp 975 981 994
mp 50 971 995
intro 996
= 98 25
= 97 17
imp 998 999
= 408 8
= 243 5
imp 1001 1002
all 1003
spec 40 17 171
spec 1004 5 1005
spec 1000 1 1006
= 471 1
+ 5 97
= 1009 1
spec 14 5 372
subst 1010 13 8 1011 171
= 98 763
spec 15 17 171
spec 1013 1 1014
subst 1008 42 8 1012 1015
mp 36 1007 1016
intro 1017
gen 1018
gen 1019
gen 1020
mp 47 997 1021
intro 1022
+ 17 273
= 1024 277
imp 1025 37
imp 38 1026
all 1027
= 278 281
imp 1029 88
ind 38
subst 541 281 1 379 171
subst 166 278 1 1032 303
intro 1033
mp 1030 1031 1034
s 25
= 1036 9
inj 25 8
law 1038
s 471
= 1040 1
+ 97 6
= 1042 1
subst 1043 277 9 774 171
= 1 1042
addS 17 1
law 1046
refl 1024
law 1048
subst 1045 1024 1036 1047 1049
subst 1041 1024 9 1044 1050
mp 1037 1039 1051
mp 36 171 1052
intro 1053
intro 1054
gen 1055
mp 1028 1035 1056
gen 1057
gen 1058
mp 41 1023 1059
intro 1060
+ 97 18
= 1062 1
+ 643 5
= 1064 1
+ 488 1
+ 17 97
+ 1067 1
+ 17 98
= 1068 1069
spec 474 17 475
spec 1070 1 1071
= 1064 13
spec 1013 5 1014
refl 19
law 1075
subst 1073 18 488 1074 1076
subst 1065 1066 31 1072 1077
= 1 1064
+ 643 1
+ 97 25
= 1080 1081
= 445 419
all 1083
spec 23 17 171
spec 1084 5 1085
spec 1082 1 1086
subst 1079 19 20 1087 1076
subst 1063 19 31 1078 1088
gen 1089
gen 1090
gen 1091
mp 35 1061 1092
intro 1093
+ 17 13
+ 471 17
= 1 1096
spec 1084 1 1085
spec 473 5 1098
refl 26
law 1100
subst 1097 26 1095 1099 1101
= 1062 98
refl 20
law 1104
subst 1103 8 13 318 1105
subst 1063 1095 26 1102 1106
subst 1065 20 26 1107 1087
gen 1108
gen 1109
gen 1110
mp 30 1094 1111
intro 1112
+ 18 273
+ 17 277
= 1114 1115
imp 21 1116
all 1117
+ 8 0
+ 5 281
= 1119 1120
ind 21
+ 18 0
= 1123 1
= 18 25
= 1 278
refl 281
law 1127
subst 1126 281 1 379 1128
refl 8
law 1130
subst 1125 1 281 1129 1131
add0 8
law 1133
subst 1124 8 1120 1132 1134
mp 1121 1122 1135
+ 643 6
= 1137 1
s 19
s 1064
= 1140 1
s 20
s 1062
= 1143 1
+ 17 9
+ 97 723
= 1146 98
= 1 293
subst 1148 277 9 774 391
refl 1145
law 1150
subst 1147 9 277 1149 1151
= 1 1146
addS 17 8
law 1154
subst 1153 1145 1142 1155 1151
subst 1144 1145 1115 1152 1156
= 1140 273
refl 1139
law 1159
subst 1158 19 20 171 1160
subst 1141 1142 1115 1157 1161
addS 18 1
law 1163
subst 1138 1139 1115 1162 1164
intro 1165
gen 1166
mp 1118 1136 1167
gen 1168
gen 1169
mp 24 1113 1170
intro 1171
+ 273 5
= 277 1173
imp 14 1174
all 1175
= 281 2
ind 14
+ 0 5
= 1 1179
refl 2
law 1181
subst 1180 2 1 960 1182
subst 539 1 2 1183 379
mp 1177 1178 1184
= 723 1
s 13
+ 6 17
= 1 1188
spec 11 1 171
spec 10 5 1190
refl 1173
law 1192
subst 1189 1173 1187 1191 1193
= 723 273
refl 9
law 1196
subst 1195 8 13 171 1197
subst 1186 1187 1173 1194 1198
subst 294 9 1173 1199 774
intro 1200
gen 1201
mp 1176 1185 1202
gen 1203
mp 16 1172 1204
intro 1205
+ 6 273
s 277
= 1207 1208
imp 10 1209
all 1210
+ 273 0
= 1212 376
ind 10
+ 6 0
= 1215 1
= 6 273
refl 273
law 1218
subst 1217 1 281 1129 1219
add0 273
law 1221
subst 1216 273 376 1220 1222
mp 1213 1214 1223
+ 118 6
= 1225 1
s 7
s 295
= 1228 1
s 9
s 723
= 1231 273
refl 1230
law 1233
subst 1232 9 277 1149 1234
= 1228 273
refl 1227
law 1237
subst 1236 7 9 171 1238
subst 1229 1230 1208 1235 1239
addS 6 1
law 1241
subst 1226 1227 1208 1240 1242
intro 1243
gen 1244
mp 1211 1224 1245
gen 1246
mp 12 1206 1247
intro 1248
+ 0 273
= 1250 273
imp 3 1251
all 1252
+ 0 0
= 1254 0
ind 3
add0 0
law 1257
mp 1255 1256 1258
+ 0 6
= 1260 1
s 2
s 1179
= 1263 273
refl 1262
law 1265
subst 1264 2 1 171 1266
addS 0 1
law 1268
subst 1261 1262 273 1267 1269
intro 1270
gen 1271
mp 1253 1259 1272
mp 4 1249 1273"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False)))))) :=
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
