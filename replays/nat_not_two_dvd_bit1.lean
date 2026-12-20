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
* 2 3
v n1
* 2 5
+ 6 1
= 4 7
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
hyp
* 180 17
+ 189 51
= 181 190
imp 191 80
spec 186 5 188
spec 192 1 193
mp 184 194 188
mp 80 188 195
intro 196
gen 197
mp 186 188 198
intro 199
dne 200
intro 201
gen 202
intro 203
imp 160 80
s 190
+ 206 1
= 207 190
imp 208 80
all 209
imp 210 80
spec 145 183 188
+ 190 1
= 213 190
imp 214 80
all 215
imp 216 80
* 180 98
+ 218 51
s 219
+ 220 1
= 221 219
imp 222 80
all 223
imp 224 80
+ 219 1
= 226 5
imp 227 80
all 228
imp 229 80
= 221 5
imp 231 80
all 232
imp 233 80
imp 230 234
imp 225 235
* 180 113
+ 237 51
s 238
+ 239 1
= 240 17
imp 241 80
all 242
imp 243 80
= 240 5
imp 245 80
all 246
imp 247 80
imp 94 248
imp 244 249
all 250
s 183
spec 111 252 188
spec 251 183 253
spec 236 183 254
* 180 132
+ 256 1
= 257 190
imp 258 80
all 259
imp 260 80
= 207 256
imp 262 80
all 263
imp 264 80
s 98
* 180 266
= 221 267
imp 268 80
all 269
imp 270 80
+ 267 1
= 272 5
imp 273 80
all 274
imp 275 80
imp 276 234
imp 271 277
* 180 6
spec 251 279 253
spec 278 183 280
= 252 279
= 206 1
imp 283 234
spec 96 252 188
spec 284 279 285
+ 5 5
+ 51 287
+ 51 288
= 1 256
= 256 1
+ 51 51
+ 51 5
* 292 293
+ 51 17
* 292 295
= 296 1
+ 293 293
+ 295 295
= 299 1
+ 5 293
+ 51 301
+ 17 295
+ 51 303
+ 51 1
= 304 305
+ 17 305
+ 51 25
= 307 308
+ 98 8
+ 5 99
= 310 311
all 312
spec 34 5 188
spec 313 51 314
spec 309 5 315
refl 302
law 317
subst 306 301 288 316 318
+ 295 1
= 320 308
+ 293 1
+ 51 8
= 322 323
all 324
spec 23 51 188
spec 325 5 326
spec 321 293 327
subst 300 302 289 319 328
* 51 293
+ 330 330
* 51 295
+ 332 332
= 333 1
+ 293 330
+ 295 332
= 336 320
= 332 1
* 51 51
* 51 5
+ 339 340
* 51 17
+ 339 342
= 343 1
+ 51 340
+ 51 342
= 346 305
spec 53 5 188
refl 345
law 349
subst 347 340 5 348 350
+ 1 342
= 343 352
spec 53 51 188
refl 341
law 355
subst 353 339 51 354 356
subst 344 345 293 351 357
* 51 305
+ 339 52
= 359 360
* 51 8
+ 340 52
= 362 363
all 364
spec 71 51 188
spec 365 51 366
spec 361 5 367
subst 338 341 293 358 368
refl 335
law 370
subst 337 330 293 369 371
+ 1 332
= 333 373
refl 331
law 375
subst 374 330 293 369 376
subst 334 335 298 372 377
* 292 1
+ 52 52
= 379 380
* 293 1
+ 52 56
= 382 383
all 384
spec 77 51 188
spec 385 51 386
spec 381 293 387
subst 297 331 298 378 388
subst 297 298 289 329 389
* 292 6
* 292 132
= 392 379
= 132 1
+ 5 51
= 25 42
spec 15 5 188
spec 396 51 397
+ 17 51
= 1 399
= 399 1
+ 5 0
s 402
+ 17 0
s 404
= 405 149
add0 5
law 407
refl 403
law 409
subst 406 402 5 408 410
addS 5 0
law 412
subst 401 403 6 411 413
refl 395
law 415
subst 400 395 6 414 416
subst 394 395 293 398 417
refl 391
law 419
subst 393 6 293 418 420
* 1 132
= 256 422
= 1 292
= 292 1
+ 51 0
s 426
= 427 149
add0 51
law 429
refl 427
law 431
subst 428 426 51 430 432
addS 51 0
law 434
subst 425 427 180 433 435
refl 292
law 437
subst 424 292 180 436 438
refl 279
law 440
subst 423 180 292 439 441
subst 291 391 294 421 442
subst 291 294 289 390 443
subst 290 279 289 444 441
+ 288 51
+ 17 17
+ 51 447
+ 448 51
= 449 1
+ 287 51
+ 51 451
+ 447 51
+ 51 453
= 454 305
= 453 1
+ 5 395
+ 17 399
= 458 25
refl 457
law 460
subst 459 395 293 398 461
+ 447 1
+ 17 25
= 463 464
+ 98 5
+ 466 1
= 467 310
all 468
spec 23 5 188
spec 469 5 470
spec 465 51 471
subst 456 457 301 462 472
subst 456 301 288 316 473
refl 452
law 475
subst 455 451 288 474 476
+ 448 1
+ 51 463
= 478 479
spec 325 287 326
spec 480 51 481
subst 450 452 289 477 482
s 288
= 1 449
+ 288 0
s 486
+ 448 0
s 488
= 489 149
add0 288
law 491
refl 487
law 493
subst 490 486 288 492 494
addS 288 0
law 496
subst 450 487 484 495 497
refl 446
law 499
subst 485 446 484 498 500
= 206 149
= 190 1
+ 1 51
= 190 504
= 189 1
* 292 5
* 292 17
= 508 1
+ 340 340
+ 342 342
= 511 1
+ 5 340
+ 17 342
= 514 25
refl 513
law 516
subst 515 340 5 348 517
= 511 352
refl 510
law 520
subst 519 340 5 348 521
subst 512 513 287 518 522
spec 381 5 387
subst 509 510 287 523 524
* 1 17
= 189 526
refl 182
law 528
subst 527 180 292 439 529
subst 506 507 287 525 530
refl 183
law 532
subst 505 182 287 531 533
subst 503 451 288 474 534
refl 252
law 536
subst 502 183 288 535 537
subst 283 484 446 501 538
subst 283 446 289 483 539
subst 283 289 279 445 540
mp 282 286 541
mp 265 281 542
+ 182 1
= 544 190
imp 545 80
all 546
imp 547 80
= 257 182
imp 549 80
all 550
imp 551 80
= 272 189
imp 553 80
all 554
imp 555 80
+ 189 1
= 557 5
imp 558 80
all 559
imp 560 80
imp 561 276
imp 556 562
s 113
* 180 564
+ 565 1
= 566 17
imp 567 80
all 568
imp 569 80
= 566 5
imp 571 80
all 572
imp 573 80
imp 94 574
imp 570 575
all 576
spec 111 279 188
spec 577 181 578
spec 563 183 579
+ 180 1
= 581 180
imp 582 80
all 583
imp 584 80
+ 266 1
= 586 5
imp 587 80
all 588
imp 589 80
= 272 182
imp 591 80
all 592
imp 593 80
imp 590 594
imp 585 595
= 557 182
imp 597 80
all 598
imp 599 80
imp 94 600
imp 585 601
all 602
= 581 98
imp 604 80
all 605
imp 606 80
= 557 121
imp 608 80
all 609
imp 610 80
imp 94 611
imp 607 612
all 613
all 614
spec 130 180 188
spec 615 180 616
spec 603 6 617
spec 596 1 618
spec 83 180 188
mp 585 619 620
spec 178 1 188
spec 177 5 622
mp 205 623 188
mp 168 621 624
mp 552 580 625
= 182 1
imp 627 561
spec 96 181 188
spec 628 183 629
mp 184 630 188
mp 548 626 631
mp 261 543 632
mp 211 255 633
spec 83 183 188
mp 217 634 635
mp 211 212 636
mp 80 188 637
intro 638
s 189
+ 640 1
= 641 189
imp 642 80
all 643
imp 644 80
spec 145 182 188
= 557 189
imp 647 80
all 648
imp 649 80
s 218
+ 651 1
= 652 218
imp 653 80
all 654
imp 655 80
+ 218 1
= 657 5
imp 658 80
all 659
imp 660 80
= 652 5
imp 662 80
all 663
imp 664 80
imp 661 665
imp 656 666
s 237
+ 668 1
= 669 17
imp 670 80
all 671
imp 672 80
= 669 5
imp 674 80
all 675
imp 676 80
imp 94 677
imp 673 678
all 679
s 182
spec 111 681 188
spec 680 182 682
spec 667 182 683
= 544 189
imp 685 80
all 686
imp 687 80
= 641 182
imp 689 80
all 690
imp 691 80
= 652 189
imp 693 80
all 694
imp 695 80
imp 561 665
imp 696 697
spec 680 181 682
spec 698 182 699
= 681 181
= 640 1
imp 702 665
spec 96 681 188
spec 703 181 704
= 1 182
refl 181
law 707
subst 706 181 183 188 708
= 1 190
subst 710 183 288 535 533
s 287
= 1 453
+ 287 0
s 714
+ 447 0
s 716
= 717 149
add0 287
law 719
refl 715
law 721
subst 718 714 287 720 722
addS 287 0
law 724
subst 456 715 712 723 725
refl 451
law 727
subst 713 451 712 726 728
= 640 149
refl 681
law 731
subst 730 182 287 531 732
subst 702 712 451 729 733
subst 702 451 288 474 734
subst 702 288 183 711 735
subst 702 183 181 709 736
mp 701 705 737
mp 692 700 738
spec 603 1 617
spec 602 5 740
mp 585 741 620
mp 160 742 188
mp 688 739 743
mp 645 684 744
spec 83 182 188
mp 650 745 746
mp 645 646 747
mp 80 188 748
intro 749
mp 205 639 750
intro 751
dne 752
intro 753
gen 754
gen 755
mp 187 204 756
intro 757
= 1 5
imp 759 80
spec 171 1 188
spec 170 5 761
imp 107 80
= 8 98
imp 764 80
all 765
imp 766 80
imp 763 767
spec 162 5 188
spec 768 1 769
mp 156 770 188
mp 160 762 771
= 17 1
imp 773 107
spec 96 5 188
spec 774 1 775
refl 1
law 777
subst 759 1 5 188 778
mp 90 776 779
mp 94 188 780
intro 781
mp 760 772 782
intro 783
gen 784
gen 785
mp 179 758 786
intro 787
= 586 17
imp 789 80
all 790
imp 791 80
spec 154 1 188
mp 148 793 188
+ 564 1
= 795 98
imp 796 80
all 797
imp 798 80
spec 797 1 188
+ 564 5
= 801 1
= 1 98
+ 113 17
= 1 804
refl 466
law 806
subst 805 466 17 188 807
refl 17
law 809
subst 803 17 466 808 810
= 801 114
= 1 17
refl 5
law 814
subst 813 5 149 188 815
+ 1 98
+ 51 817
+ 98 149
+ 113 6
= 1 820
= 820 1
+ 98 305
+ 113 293
= 824 1
+ 51 99
+ 113 5
+ 51 827
= 828 305
+ 1 113
= 114 830
spec 15 98 188
spec 831 1 832
refl 826
law 834
subst 829 99 817 833 835
+ 113 305
+ 51 114
= 837 838
v n5
+ 840 8
+ 840 1
+ 5 842
= 841 843
all 844
spec 34 98 188
spec 845 51 846
spec 839 1 847
subst 825 826 818 836 848
= 820 114
= 6 1
spec 15 1 188
spec 14 51 852
= 1 395
= 395 1
+ 1 0
s 856
= 403 149
add0 1
law 859
refl 857
law 861
subst 858 856 1 860 862
addS 1 0
law 864
subst 855 857 149 863 865
refl 504
law 867
subst 854 504 149 866 868
subst 851 504 305 853 869
refl 819
law 871
subst 850 149 305 870 872
subst 822 823 818 849 873
subst 821 819 818 874 872
+ 51 98
+ 876 1
+ 51 113
+ 878 5
= 879 1
+ 878 1
= 881 838
spec 325 98 326
spec 882 1 883
subst 880 826 818 836 884
= 801 13
= 564 1
+ 98 51
spec 831 51 832
+ 113 51
= 1 890
= 890 1
+ 98 0
s 893
+ 113 0
s 895
= 896 149
add0 98
law 898
refl 894
law 900
subst 897 893 98 899 901
addS 98 0
law 903
subst 892 894 266 902 904
refl 888
law 906
subst 891 888 266 905 907
subst 887 888 876 889 908
refl 586
law 910
subst 886 266 876 909 911
subst 802 877 818 885 912
subst 802 818 819 875 913
subst 812 149 5 816 914
subst 802 466 17 811 915
mp 789 800 916
intro 917
mp 799 188 918
intro 919
gen 920
mp 152 794 921
intro 922
dne 923
mp 792 188 924
intro 925
= 98 1
= 98 99
subst 759 1 0 188 778
= 1 893
add0 17
law 931
refl 404
law 933
subst 930 404 17 932 934
subst 928 0 1 929 935
subst 927 25 5 188 936
mp 37 188 937
intro 938
dne 939
mp 792 188 940
intro 941
mp 148 926 942
intro 943
dne 944
mp 792 188 945
intro 946
gen 947
mp 93 188 948
intro 949
dne 950
intro 951
intro 952
gen 953
gen 954
mp 172 788 955
intro 956
imp 168 80
= 8 132
imp 959 80
all 960
imp 961 80
imp 958 962
all 963
imp 162 964
all 965
imp 88 80
= 8 0
imp 968 80
all 969
imp 970 80
imp 967 971
all 972
ind 162
spec 88 1 188
mp 88 188 975
intro 976
dne 977
intro 978
gen 979
mp 973 974 980
= 25 266
imp 982 80
all 983
imp 984 80
= 8 564
imp 986 80
all 987
imp 988 80
spec 139 1 188
spec 138 17 990
= 114 5
imp 992 80
all 993
imp 994 80
imp 995 80
= 8 113
imp 997 80
all 998
imp 999 80
imp 996 1000
spec 1001 1 188
= 795 5
imp 1003 80
all 1004
imp 1005 80
= 795 6
imp 1007 80
all 1008
imp 1009 80
imp 995 1010
spec 139 17 188
spec 1011 1 1012
mp 107 1013 188
subst 1006 149 5 816 1014
mp 792 188 1015
intro 1016
mp 763 1002 1017
mp 767 991 1018
subst 989 149 5 816 1019
mp 985 188 1020
intro 1021
gen 1022
mp 152 794 1023
intro 1024
dne 1025
mp 962 188 1026
intro 1027
= 8 266
imp 1029 80
all 1030
imp 1031 80
spec 88 6 188
subst 1032 0 1 929 1033
mp 962 188 1034
intro 1035
mp 148 1028 1036
intro 1037
dne 1038
intro 1039
gen 1040
intro 1041
gen 1042
mp 966 981 1043
mp 163 957 1044
intro 1045
= 149 0
imp 1047 80
= 6 149
imp 1049 80
all 1050
imp 1051 80
imp 1048 1052
imp 154 1053
all 1054
= 0 0
imp 1056 80
= 0 149
imp 1058 80
all 1059
imp 1060 80
imp 1057 1061
ind 154
refl 0
law 1064
mp 1056 188 1065
intro 1066
dne 1067
intro 1068
mp 1062 1063 1069
= 149 149
spec 1050 1 188
refl 149
law 1073
mp 1071 1072 1074
intro 1075
intro 1076
intro 1077
gen 1078
mp 1055 1070 1079
mp 155 1046 1080
intro 1081
nz 1
law 1083
+ 5 149
= 1085 402
+ 1 6
= 1087 856
= 6 0
imp 1088 1089
+ 1 132
= 1091 13
= 132 5
imp 1092 1093
all 1094
spec 46 149 188
spec 1095 0 1096
spec 1090 5 1097
+ 17 6
= 1099 1
+ 132 5
= 1101 1
= 1 404
refl 402
law 1104
subst 1103 402 5 408 1105
subst 1102 5 402 1106 188
+ 51 13
= 1 1101
+ 295 5
= 1110 1
+ 51 18
= 1112 305
spec 396 1 397
refl 323
law 1115
subst 1113 8 13 1114 1116
spec 321 1 327
subst 1111 323 1108 1117 1118
= 1101 13
refl 7
law 1121
subst 1120 6 293 418 1122
subst 1102 322 1108 1119 1123
subst 1109 7 1108 1124 1122
+ 5 305
+ 17 293
= 1127 1
spec 309 1 315
subst 1128 323 1108 1117 1129
= 1099 25
refl 1085
law 1132
subst 1131 149 305 870 1133
subst 1100 1126 1108 1130 1134
subst 1100 1108 7 1125 1135
subst 1100 7 402 1107 1136
mp 1086 1098 1137
mp 1047 1084 1138
mp 80 188 1139
intro 1140
gen 1141
mp 143 188 1142
intro 1143
dne 1144
intro 1145
gen 1146
mp 146 1082 1147
intro 1148
= 586 132
imp 1150 80
all 1151
imp 1152 80
spec 1151 1 188
+ 266 5
= 1155 149
= 1 466
refl 25
law 1158
subst 1157 25 5 188 1159
subst 813 5 25 1160 815
= 1155 1
+ 51 42
s 25
s 466
= 1 1165
= 1165 1
+ 42 51
+ 5 98
+ 1169 51
= 1170 1
+ 1 295
= 1126 323
spec 34 1 188
spec 33 51 1174
spec 1173 17 1175
+ 1 399
+ 5 888
= 1178 8
= 99 817
spec 15 17 188
spec 1180 51 1181
refl 1177
law 1183
subst 1179 399 295 1182 1184
+ 1169 1
= 1186 311
spec 23 1 188
spec 22 17 1188
spec 1187 51 1189
subst 1171 1177 1172 1185 1190
subst 1171 1172 1163 1176 1191
s 42
= 1 1170
+ 42 0
s 1195
+ 1169 0
s 1197
= 1198 149
add0 42
law 1200
refl 1196
law 1202
subst 1199 1195 42 1201 1203
addS 42 0
law 1205
subst 1171 1196 1193 1204 1206
refl 1168
law 1208
subst 1194 1168 1193 1207 1209
= 1165 149
spec 1180 1 1181
refl 1164
law 1213
subst 1211 25 42 1212 1214
subst 1167 1193 1168 1210 1215
subst 1167 1168 1163 1192 1216
subst 1166 1164 1163 1217 1214
+ 876 5
= 1219 1
+ 51 466
= 1221 305
refl 308
law 1223
subst 1222 25 42 1212 1224
= 877 826
spec 325 17 326
spec 1226 1 1227
subst 1220 308 1163 1225 1228
= 1155 13
= 266 1
= 1 888
= 888 1
= 894 149
refl 405
law 1235
subst 1234 404 17 932 1236
addS 17 0
law 1238
subst 1233 405 132 1237 1239
refl 399
law 1241
subst 1232 399 132 1240 1242
subst 1231 399 295 1182 1243
refl 133
law 1245
subst 1230 132 295 1244 1246
subst 1162 320 1163 1229 1247
subst 1162 1163 1164 1218 1248
subst 1156 25 5 1161 1249
mp 134 1154 1250
intro 1251
mp 1153 188 1252
intro 1253
gen 1254
mp 93 188 1255
intro 1256
dne 1257
intro 1258
gen 1259
gen 1260
mp 140 1149 1261
intro 1262
* 840 98
+ 1264 1
= 1265 119
imp 1266 80
all 1267
imp 1268 80
v n6
* 1270 113
+ 1271 1
= 1272 1264
imp 1273 80
all 1274
imp 1275 80
* 5 98
* 113 1
+ 1277 1278
+ 1264 1279
= 1280 119
spec 1274 1279 188
* 17 113
+ 1283 61
+ 1271 1284
* 1 98
= 1285 1286
+ 840 5
= 1 840
+ 1270 17
= 1 1290
refl 1288
law 1292
subst 1291 1288 113 188 1293
refl 113
law 1295
subst 1289 113 1288 1294 1296
* 1290 5
+ 1283 1298
+ 1271 1299
* 1290 1
= 1300 1301
= 1 827
refl 99
law 1304
subst 1303 99 17 188 1305
subst 803 17 99 1306 810
= 1300 1
* 1 840
* 98 840
+ 1277 1310
+ 1309 1311
+ 61 1312
* 1288 99
* 1290 827
= 1 1315
= 1315 1
+ 5 840
* 1318 817
+ 17 1270
+ 5 113
* 1320 1321
= 1322 1
+ 61 1277
+ 1309 1310
+ 1324 1325
* 5 17
+ 1327 1283
* 5 1270
* 113 1270
+ 1329 1330
+ 1328 1331
= 1332 1
+ 1277 1325
+ 61 1334
+ 1283 1331
+ 1327 1336
+ 1327 1
= 1337 1338
+ 1329 1
+ 1283 1340
+ 1283 1
+ 1329 1342
= 1341 1343
+ 1310 8
+ 1310 1
+ 5 1346
= 1345 1347
all 1348
spec 34 1277 188
spec 1349 1309 1350
spec 1344 1310 1351
refl 1335
law 1353
subst 1339 1334 1312 1352 1354
+ 1328 1
+ 1327 1342
= 1356 1357
* 17 98
+ 1359 5
+ 1360 1
+ 1359 8
= 1361 1362
all 1363
spec 23 61 188
spec 1364 1277 1365
spec 1358 1325 1366
subst 1333 1335 1313 1355 1367
* 5 817
* 840 817
+ 1369 1370
* 17 1321
* 1270 1321
+ 1372 1373
= 1374 1
+ 1324 1370
+ 1328 1373
= 1377 1356
= 1373 1
* 840 1
+ 1380 1264
* 1270 5
+ 1382 1271
= 1383 1
+ 1309 1264
+ 1329 1271
= 1386 1340
* 1270 1
* 1 1270
= 1388 1389
spec 63 840 188
spec 1390 98 1391
refl 1385
law 1393
subst 1387 1264 1310 1392 1394
+ 1 1271
= 1383 1396
spec 1390 1 1391
refl 1381
law 1399
subst 1397 1380 1309 1398 1400
subst 1384 1385 1325 1395 1401
* 1270 8
+ 1382 1388
= 1403 1404
v n7
* 1406 8
* 1406 5
* 1406 1
+ 1408 1409
= 1407 1410
all 1411
spec 71 840 188
spec 1412 1 1413
spec 1405 98 1414
subst 1379 1381 1325 1402 1415
refl 1376
law 1417
subst 1378 1370 1325 1416 1418
+ 1 1373
= 1374 1420
= 1372 1
+ 56 1277
+ 66 1283
+ 1 1283
= 1424 1425
= 67 526
spec 63 5 188
spec 1427 1 1428
refl 1423
law 1430
subst 1426 56 61 1429 1431
* 98 8
* 98 1
+ 121 1434
= 1433 1435
all 1436
spec 71 5 188
spec 1437 1 1438
spec 69 98 1439
subst 1422 1423 1324 1432 1440
refl 1371
law 1442
subst 1421 1369 1324 1441 1443
subst 1375 1376 1326 1419 1444
* 1320 1
+ 67 1388
= 1446 1447
* 466 1
+ 1434 56
= 1449 1450
all 1451
spec 77 5 188
spec 1452 840 1453
spec 1448 817 1454
subst 1323 1371 1326 1445 1455
subst 1323 1326 1313 1368 1456
* 1318 99
* 1320 827
= 1459 1446
refl 1458
law 1461
subst 1460 99 817 833 1462
* 1 827
= 1315 1464
+ 1270 1
+ 1 1270
= 1466 1467
spec 15 840 188
spec 1468 5 1469
refl 1314
law 1471
subst 1465 1288 1318 1470 1472
subst 1317 1458 1319 1463 1473
subst 1317 1319 1313 1457 1474
subst 1316 1314 1313 1475 1472
+ 1309 1277
+ 61 1477
+ 1310 1478
+ 1329 1283
+ 1327 1480
+ 1330 1481
= 1482 1
+ 1310 1477
+ 61 1484
+ 1330 1480
+ 1327 1486
= 1487 1338
= 1486 1
+ 1310 1277
+ 1309 1490
+ 1330 1283
+ 1329 1492
= 1493 1340
+ 1330 1
+ 1 1330
= 1495 1496
spec 15 1310 188
spec 1497 1277 1498
refl 1491
law 1500
subst 1494 1490 1311 1499 1501
+ 1330 1340
+ 1329 1495
= 1503 1504
* 840 1406
+ 1506 8
+ 1506 1
+ 5 1508
= 1507 1509
all 1510
spec 34 1310 188
spec 1511 1309 1512
spec 1505 1277 1513
subst 1489 1491 1312 1502 1514
refl 1485
law 1516
subst 1488 1484 1312 1515 1517
+ 1330 1338
+ 1327 1495
= 1519 1520
spec 1511 61 1512
spec 1521 1477 1522
subst 1483 1485 1313 1518 1523
* 1288 1
+ 1277 1525
+ 1310 1526
+ 1330 1299
= 1528 1495
= 1299 1
+ 61 1309
+ 1277 1531
+ 1327 1329
+ 1283 1533
= 1534 1
+ 1277 1309
+ 61 1536
+ 1283 1329
+ 1327 1538
= 1539 1338
= 1342 1425
spec 15 1277 188
spec 1541 1309 1542
refl 1537
law 1544
subst 1540 1536 1477 1543 1545
+ 1283 1338
= 1547 1357
spec 1349 61 1350
spec 1548 1309 1549
subst 1535 1537 1478 1546 1550
= 1299 1342
= 1298 1
* 1318 1
* 1320 5
= 1555 1
+ 56 1380
+ 66 1382
= 1558 1
+ 61 1380
+ 1327 1382
= 1561 1338
refl 1560
law 1563
subst 1562 1380 1309 1398 1564
+ 1 1382
= 1558 1566
refl 1557
law 1568
subst 1567 56 61 1429 1569
subst 1559 1560 1531 1565 1570
spec 1448 1 1454
subst 1556 1557 1531 1571 1572
= 1298 61
refl 1525
law 1575
subst 1574 1288 1318 1470 1576
subst 1553 1554 1531 1573 1577
refl 1526
law 1579
subst 1552 1525 1531 1578 1580
subst 1530 1532 1478 1551 1581
refl 1527
law 1583
subst 1529 1526 1478 1582 1584
+ 1 1299
= 1300 1586
+ 1264 1526
refl 1588
law 1589
subst 1587 1264 1310 1392 1590
subst 1308 1527 1479 1585 1591
subst 1308 1479 1313 1524 1592
subst 1308 1313 1314 1476 1593
subst 1302 99 17 1307 1594
subst 1287 1288 113 1297 1595
mp 1281 1282 1596
intro 1597
mp 1276 188 1598
intro 1599
gen 1600
mp 102 188 1601
intro 1602
dne 1603
mp 1269 188 1604
intro 1605
gen 1606
mp 117 188 1607
intro 1608
dne 1609
intro 1610
intro 1611
gen 1612
gen 1613
gen 1614
gen 1615
mp 131 1263 1616
intro 1617
= 114 17
imp 1619 80
all 1620
imp 1621 80
= 842 98
imp 1623 80
all 1624
imp 1625 80
+ 113 8
= 1627 17
spec 1624 8 188
+ 840 18
= 1630 1
= 1630 13
= 1 113
+ 840 17
= 1 1634
refl 827
law 1636
subst 1635 827 98 188 1637
refl 98
law 1639
subst 1633 98 827 1638 1640
+ 1 1321
+ 827 1
+ 1634 5
= 1 1644
= 1644 1
+ 1321 1
+ 17 840
+ 1648 5
= 1649 1
+ 5 830
spec 313 1 314
spec 32 113 1652
+ 5 114
+ 17 1288
= 1655 25
+ 1 840
= 842 1657
spec 15 113 188
spec 1658 1 1659
refl 1654
law 1661
subst 1656 114 830 1660 1662
+ 1648 1
+ 17 842
= 1664 1665
spec 469 113 470
spec 1666 1 1667
subst 1650 1654 1651 1663 1668
subst 1650 1651 1642 1653 1669
= 1644 13
spec 1658 5 1659
refl 1643
law 1673
subst 1671 827 1321 1672 1674
subst 1646 1647 1642 1670 1675
subst 1645 1643 1642 1676 1674
+ 113 13
+ 5 17
+ 840 1679
= 1680 1
+ 1 827
+ 5 1634
= 1683 8
refl 1682
law 1685
subst 1684 827 1321 1672 1686
+ 1270 8
+ 5 1466
= 1688 1689
all 1690
spec 34 113 188
spec 1691 1 1692
spec 844 5 1693
subst 1681 1682 1642 1687 1694
= 1630 842
refl 1627
law 1697
subst 1696 8 13 1114 1698
subst 1631 1678 1642 1695 1699
subst 1631 1642 1643 1677 1700
subst 1632 827 98 1641 1701
subst 1631 99 17 1307 1702
mp 1628 1629 1703
intro 1704
mp 1626 188 1705
intro 1706
gen 1707
mp 102 188 1708
intro 1709
dne 1710
mp 1622 188 1711
intro 1712
gen 1713
mp 102 188 1714
intro 1715
dne 1716
intro 1717
intro 1718
gen 1719
gen 1720
gen 1721
mp 112 1618 1722
intro 1723
= 402 1
spec 92 0 188
= 404 1
subst 1727 5 1 188 408
mp 1725 1726 1728
intro 1729
intro 1730
gen 1731
gen 1732
mp 97 1724 1733
intro 1734
spec 86 1 188
spec 3 1 188
mp 3 1736 1737
intro 1738
gen 1739
mp 89 1735 1740
intro 1741
= 856 1
spec 81 0 188
mp 1743 1744 860
intro 1745
gen 1746
mp 84 1742 1747
intro 1748
+ 98 17
* 1750 5
= 1751 1
* 1 18
* 5 1750
= 1754 1
+ 526 61
+ 1277 1327
= 1757 1
+ 67 61
+ 121 1327
+ 121 1
= 1760 1761
spec 63 1 188
spec 62 5 1763
refl 1759
law 1765
subst 1762 61 56 1764 1766
+ 1 1327
= 1757 1768
spec 62 17 1763
refl 1756
law 1771
subst 1769 526 67 1770 1772
subst 1758 1759 74 1767 1773
* 5 99
+ 1277 56
= 1775 1776
spec 71 1 188
spec 70 17 1778
spec 1777 5 1779
subst 1755 1756 74 1774 1780
* 1750 1
* 1 1750
= 1782 1783
spec 63 18 188
spec 1784 1 1785
subst 1752 1753 74 1781 1786
gen 1787
gen 1788
gen 1789
mp 78 1749 1790
intro 1791
* 17 1085
* 17 149
+ 66 1794
= 1793 1795
imp 69 1796
all 1797
* 5 856
* 5 0
+ 56 1800
= 1799 1801
ind 69
* 17 402
= 1804 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1808 1809
* 17 0
= 1 1811
mul0 5
law 1813
refl 1800
law 1815
subst 1812 1800 0 1814 1816
refl 1807
law 1818
subst 1810 0 1800 1817 1819
= 1 1808
add0 56
law 1822
subst 1821 1807 56 1823 1819
subst 1806 1807 1801 1820 1824
= 1804 67
refl 1799
law 1827
subst 1826 856 1 860 1828
subst 1805 56 1801 1825 1829
mp 1802 1803 1830
* 98 1099
= 1832 1
* 17 9
s 18
* 98 1835
= 1836 1
+ 65 17
* 98 18
+ 1839 98
= 1840 1
+ 68 17
* 98 17
+ 1843 121
+ 1844 98
= 1845 1
+ 67 17
+ 66 1847
+ 121 98
+ 1843 1849
+ 1843 1
= 1850 1851
* 98 6
= 1 1853
mulS 17 1
law 1855
refl 1794
law 1857
subst 1854 1794 1847 1856 1858
refl 1848
law 1860
subst 1852 1847 1794 1859 1861
+ 1844 1
+ 1843 1761
= 1863 1864
* 113 98
+ 1866 5
+ 1867 1
+ 1866 8
= 1868 1869
all 1870
spec 23 66 188
spec 1871 67 1872
spec 1865 17 1873
subst 1846 1848 1795 1862 1874
= 1840 817
refl 1838
law 1877
subst 1876 65 68 188 1878
subst 1841 1842 1795 1875 1879
mulS 17 8
law 1881
subst 1837 1838 1795 1880 1882
= 1832 1434
addS 5 1
law 1885
refl 1793
law 1887
subst 1884 1085 9 1886 1888
subst 1833 1834 1795 1883 1889
intro 1890
gen 1891
mp 1798 1831 1892
gen 1893
gen 1894
mp 72 1792 1895
intro 1896
* 5 149
* 149 5
= 1898 1899
imp 62 1900
all 1901
* 1 0
= 1903 48
ind 62
= 1800 1
* 0 5
= 1 1907
spec 49 1 188
refl 48
law 1910
subst 1908 48 0 1909 1911
mul0 1
law 1913
subst 1906 0 48 1912 1914
mp 1904 1905 1915
* 17 6
= 1917 1
+ 56 5
+ 66 17
= 1920 1
+ 61 5
* 6 17
= 1 1923
spec 59 1 188
spec 58 5 1925
refl 1899
law 1927
subst 1924 1899 1922 1926 1928
= 1920 42
refl 1919
law 1931
subst 1930 56 61 188 1932
subst 1921 1922 1899 1929 1933
mulS 5 1
law 1935
subst 1918 1919 1899 1934 1936
intro 1937
gen 1938
mp 1902 1916 1939
gen 1940
mp 64 1897 1941
intro 1942
* 6 149
+ 1898 149
= 1944 1945
imp 58 1946
all 1947
* 149 0
+ 1903 0
= 1949 1950
ind 58
* 6 0
= 1953 1
= 0 1
+ 1800 0
= 1 1956
add0 1903
law 1958
refl 1950
law 1960
subst 1957 1950 1903 1959 1961
= 1 1800
refl 1903
law 1964
subst 1963 1903 0 1914 1965
subst 1955 1903 1950 1962 1966
mul0 149
law 1968
subst 1954 0 1950 1967 1969
mp 1951 1952 1970
* 132 6
= 1972 1
+ 55 6
* 132 5
+ 1975 132
= 1976 1
+ 57 6
+ 66 5
+ 1979 132
= 1980 1
+ 57 5
s 1982
+ 1979 17
s 1984
= 1985 1
+ 1919 1
s 1987
+ 1920 5
s 1989
= 1990 1
+ 1919 149
+ 1920 6
= 1993 1087
= 1 1917
refl 1898
law 1996
subst 1995 1898 1919 1936 1997
refl 1992
law 1999
subst 1994 1919 1898 1998 2000
= 1 1993
addS 1919 1
law 2003
subst 2002 1992 1988 2004 2000
subst 1991 1992 1945 2001 2005
= 1985 149
+ 1979 1
+ 1809 5
= 2008 2009
+ 1843 5
+ 2011 1
+ 1851 5
= 2012 2013
all 2014
spec 29 56 188
spec 2015 1 2016
spec 2010 5 2017
refl 1983
law 2019
subst 2007 1982 1987 2018 2020
subst 1986 1988 1945 2006 2021
addS 57 5
law 2023
subst 1981 1983 1945 2022 2024
= 1976 1091
refl 1974
law 2027
subst 2026 55 57 188 2028
subst 1977 1978 1945 2025 2029
mulS 6 1
law 2031
subst 1973 1974 1945 2030 2032
intro 2033
gen 2034
mp 1948 1971 2035
gen 2036
mp 60 1943 2037
intro 2038
* 51 149
= 2040 149
imp 53 2041
all 2042
* 51 0
= 2044 0
ind 53
mul0 51
law 2047
mp 2045 2046 2048
* 51 6
= 2050 1
+ 52 51
+ 340 51
= 2053 1
+ 52 0
s 2055
+ 340 0
s 2057
= 2058 1
s 52
s 340
= 2061 149
refl 2060
law 2063
subst 2062 52 1 188 2064
= 2058 149
add0 52
law 2067
refl 2056
law 2069
subst 2066 2055 52 2068 2070
subst 2059 2060 149 2065 2071
addS 52 0
law 2073
subst 2054 2056 149 2072 2074
mulS 51 1
law 2076
subst 2051 2052 149 2075 2077
intro 2078
gen 2079
mp 2043 2049 2080
mp 54 2039 2081
intro 2082
* 0 149
= 2084 0
imp 49 2085
all 2086
* 0 0
= 2088 0
ind 49
mul0 0
law 2091
mp 2089 2090 2092
* 0 6
= 2094 1
+ 48 0
+ 1907 0
= 2097 1
add0 48
law 2099
subst 2098 48 0 188 2100
mulS 0 1
law 2102
subst 2095 2096 0 2101 2103
intro 2104
gen 2105
mp 2087 2093 2106
mp 50 2083 2107
intro 2108
= 99 25
= 98 17
imp 2110 2111
= 114 8
= 113 5
imp 2113 2114
all 2115
spec 40 17 188
spec 2116 5 2117
spec 2112 1 2118
= 466 1
= 1169 1
spec 14 5 852
subst 2121 13 8 2122 188
subst 2120 42 8 2123 1212
mp 36 2119 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 47 2109 2129
intro 2130
+ 17 149
= 2132 1085
imp 2133 37
imp 38 2134
all 2135
= 402 856
imp 2137 90
ind 38
subst 1727 856 1 860 188
subst 773 402 1 2140 1106
intro 2141
mp 2138 2139 2142
= 1164 9
inj 25 8
law 2145
+ 98 6
= 2147 1
subst 2148 1085 9 1886 188
= 1 2147
addS 17 1
law 2151
refl 2132
law 2153
subst 2150 2132 1164 2152 2154
subst 1167 2132 9 2149 2155
mp 2144 2146 2156
mp 36 188 2157
intro 2158
intro 2159
gen 2160
mp 2136 2143 2161
gen 2162
gen 2163
mp 41 2131 2164
intro 2165
+ 98 18
= 2167 1
+ 1750 5
= 2169 1
+ 1679 1
+ 17 98
+ 2172 1
+ 17 99
= 2173 2174
spec 469 17 470
spec 2175 1 2176
= 2169 13
spec 1180 5 1181
refl 19
law 2180
subst 2178 18 1679 2179 2181
subst 2170 2171 31 2177 2182
= 1 2169
+ 1750 1
+ 98 25
= 2185 2186
= 1643 1627
all 2188
spec 23 17 188
spec 2189 5 2190
spec 2187 1 2191
subst 2184 19 20 2192 2181
subst 2168 19 31 2183 2193
gen 2194
gen 2195
gen 2196
mp 35 2166 2197
intro 2198
+ 17 13
+ 466 17
= 1 2201
spec 2189 1 2190
spec 468 5 2203
refl 26
law 2205
subst 2202 26 2200 2204 2206
= 2167 99
refl 20
law 2209
subst 2208 8 13 1114 2210
subst 2168 2200 26 2207 2211
subst 2170 20 26 2212 2192
gen 2213
gen 2214
gen 2215
mp 30 2199 2216
intro 2217
+ 18 149
+ 17 1085
= 2219 2220
imp 21 2221
all 2222
+ 8 0
+ 5 856
= 2224 2225
ind 21
+ 18 0
= 2228 1
= 18 25
= 1 402
refl 856
law 2232
subst 2231 856 1 860 2233
refl 8
law 2235
subst 2230 1 856 2234 2236
add0 8
law 2238
subst 2229 8 2225 2237 2239
mp 2226 2227 2240
+ 1750 6
= 2242 1
s 19
s 2169
= 2245 1
s 20
s 2167
= 2248 1
+ 17 9
+ 98 1835
= 2251 99
= 1 1099
subst 2253 1085 9 1886 1133
refl 2250
law 2255
subst 2252 9 1085 2254 2256
= 1 2251
addS 17 8
law 2259
subst 2258 2250 2247 2260 2256
subst 2249 2250 2220 2257 2261
= 2245 149
refl 2244
law 2264
subst 2263 19 20 188 2265
subst 2246 2247 2220 2262 2266
addS 18 1
law 2268
subst 2243 2244 2220 2267 2269
intro 2270
gen 2271
mp 2223 2241 2272
gen 2273
gen 2274
mp 24 2218 2275
intro 2276
+ 149 5
= 1085 2278
imp 14 2279
all 2280
= 856 2
ind 14
+ 0 5
= 1 2284
refl 2
law 2286
subst 2285 2 1 1737 2287
subst 1725 1 2 2288 860
mp 2282 2283 2289
= 1835 1
s 13
+ 6 17
= 1 2293
spec 11 1 188
spec 10 5 2295
refl 2278
law 2297
subst 2294 2278 2292 2296 2298
= 1835 149
refl 9
law 2301
subst 2300 8 13 188 2302
subst 2291 2292 2278 2299 2303
subst 1100 9 2278 2304 1886
intro 2305
gen 2306
mp 2281 2290 2307
gen 2308
mp 16 2277 2309
intro 2310
+ 6 149
s 1085
= 2312 2313
imp 10 2314
all 2315
+ 149 0
= 2317 857
ind 10
+ 6 0
= 2320 1
subst 1049 1 856 2234 1074
add0 149
law 2323
subst 2321 149 857 2322 2324
mp 2318 2319 2325
+ 132 6
= 2327 1
s 7
s 1101
= 2330 1
s 9
s 1835
= 2333 149
refl 2332
law 2335
subst 2334 9 1085 2254 2336
= 2330 149
refl 2329
law 2339
subst 2338 7 9 188 2340
subst 2331 2332 2313 2337 2341
addS 6 1
law 2343
subst 2328 2329 2313 2342 2344
intro 2345
gen 2346
mp 2316 2326 2347
gen 2348
mp 12 2311 2349
intro 2350
+ 0 149
= 2352 149
imp 3 2353
all 2354
+ 0 0
= 2356 0
ind 3
add0 0
law 2359
mp 2357 2358 2360
+ 0 6
= 2362 1
s 2
s 2284
= 2365 149
refl 2364
law 2367
subst 2366 2 1 188 2368
addS 0 1
law 2370
subst 2363 2364 149 2369 2371
intro 2372
gen 2373
mp 2355 2361 2374
mp 4 2351 2375"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) :=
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
