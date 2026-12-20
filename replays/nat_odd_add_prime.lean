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
= 1 8
imp 14 10
all 15
imp 16 10
+ 6 6
= 0 18
imp 19 10
all 20
imp 21 10
imp 17 22
imp 22 17
imp 24 10
imp 23 25
imp 26 10
imp 13 27
imp 27 13
imp 29 10
imp 28 30
imp 31 10
all 32
all 33"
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
= 17 383
imp 869 83
all 870
imp 871 83
imp 872 387
imp 387 872
imp 874 83
imp 873 875
imp 876 83
imp 877 83
= 17 858
imp 879 83
all 880
imp 881 83
imp 882 387
imp 387 882
imp 884 83
imp 883 885
imp 886 83
imp 878 887
imp 887 878
imp 889 83
imp 888 890
imp 891 83
all 892
all 893
+ 111 843
+ 17 365
= 895 896
imp 897 83
all 898
imp 899 83
imp 900 83
all 901
imp 902 83
imp 903 877
imp 877 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 132 562
+ 596 565
= 911 912
imp 913 83
all 914
imp 915 83
imp 916 83
all 917
imp 918 83
imp 919 582
all 920
all 921
all 922
all 923
imp 582 919
all 925
all 926
all 927
all 928
= 18 383
imp 930 83
all 931
imp 932 83
imp 933 877
imp 877 933
imp 935 83
imp 934 936
imp 937 83
all 938
all 939
= 18 858
imp 941 83
all 942
imp 943 83
imp 944 887
imp 887 944
imp 946 83
imp 945 947
imp 948 83
all 949
all 950
imp 862 83
imp 952 387
imp 387 952
imp 954 83
imp 953 955
imp 956 83
all 957
imp 862 872
imp 872 862
imp 960 83
imp 959 961
imp 962 83
imp 963 944
imp 944 963
hyp
imp 882 83
imp 967 872
imp 872 967
imp 969 83
imp 968 970
spec 957 5 966
mp 968 966 966
intro 973
intro 974
mp 971 972 975
intro 976
dne 977
spec 867 1 966
mp 864 966 966
intro 980
intro 981
mp 866 979 982
intro 983
dne 984
mp 862 985 966
mp 945 966 966
intro 987
intro 988
mp 948 966 989
intro 990
dne 991
mp 944 992 966
mp 883 966 966
intro 994
intro 995
mp 886 993 996
intro 997
dne 998
mp 882 999 966
mp 387 986 1000
intro 1001
mp 967 978 1002
intro 1003
mp 959 966 1004
mp 863 966 966
intro 1006
intro 1007
mp 866 979 1008
intro 1009
dne 1010
imp 872 83
imp 1012 882
imp 882 1012
imp 1014 83
imp 1013 1015
spec 867 5 966
mp 1014 966 966
intro 1018
intro 1019
mp 1016 1017 1020
intro 1021
dne 1022
mp 882 1023 966
mp 872 1024 966
intro 1025
mp 884 966 966
intro 1027
intro 1028
mp 886 993 1029
intro 1030
dne 1031
mp 387 1032 966
mp 882 1026 1033
intro 1034
mp 834 1011 1035
intro 1036
mp 960 1005 1037
intro 1038
intro 1039
mp 965 966 1040
mp 946 966 966
intro 1042
intro 1043
mp 948 966 1044
intro 1045
dne 1046
spec 957 1 966
mp 953 966 966
intro 1049
intro 1050
mp 956 1048 1051
intro 1052
dne 1053
mp 959 966 966
intro 1055
intro 1056
mp 962 966 1057
intro 1058
dne 1059
mp 862 1060 966
mp 872 1024 1061
intro 1062
mp 952 1054 1063
intro 1064
mp 883 966 1065
mp 1013 966 966
intro 1067
intro 1068
mp 1016 1017 1069
intro 1070
dne 1071
mp 387 986 966
intro 1073
mp 960 966 966
intro 1075
intro 1076
mp 962 966 1077
intro 1078
dne 1079
mp 872 1080 966
mp 862 1074 1081
intro 1082
mp 1012 1072 1083
intro 1084
mp 884 1066 1085
intro 1086
mp 887 1047 1087
intro 1088
mp 964 1041 1089
intro 1090
intro 1091
= 134 858
imp 1093 83
all 1094
imp 1095 83
= 111 858
imp 1097 83
all 1098
imp 1099 83
imp 1100 387
imp 387 1100
imp 1102 83
imp 1101 1103
imp 1104 83
imp 1096 1105
imp 1105 1096
imp 1107 83
imp 1106 1108
imp 1109 83
spec 950 5 966
spec 1110 1 1111
mp 949 1092 1112
gen 1113
gen 1114
intro 1115
mp 834 1011 966
mp 862 966 1117
intro 1118
dne 1119
intro 1120
mp 953 966 1121
intro 1074
mp 954 1122 1123
intro 1124
gen 1125
mp 958 1116 1126
intro 1127
= 111 383
imp 1129 83
all 1130
imp 1131 83
imp 1132 387
imp 387 1132
imp 1134 83
imp 1133 1135
imp 1136 83
imp 1137 83
imp 1138 1105
imp 1105 1138
imp 1140 83
imp 1139 1141
imp 1142 83
spec 893 5 966
spec 1143 1 1144
mp 888 966 966
intro 1146
intro 1147
mp 891 1145 1148
intro 1149
dne 1150
imp 933 83
imp 1152 944
imp 944 1152
imp 1154 83
imp 1153 1155
spec 867 8 966
mp 1154 966 966
intro 1158
intro 1159
mp 1156 1157 1160
intro 1161
dne 1162
mp 944 1163 966
= 134 383
imp 1165 83
all 1166
imp 1167 83
imp 1168 1137
imp 1137 1168
imp 1170 83
imp 1169 1171
imp 1172 83
spec 939 5 966
spec 1173 1 1174
mp 935 966 966
intro 1176
intro 1177
mp 937 1175 1178
intro 1179
dne 1180
mp 877 1181 966
mp 933 1164 1182
intro 1183
mp 878 1151 1184
intro 1185
mp 945 966 1186
mp 1153 966 966
intro 1188
intro 1189
mp 1156 1157 1190
intro 1191
dne 1192
mp 889 966 966
intro 1194
intro 1195
mp 891 1145 1196
intro 1197
dne 1198
mp 887 1199 966
mp 934 966 966
intro 1201
intro 1202
mp 937 1175 1203
intro 1204
dne 1205
mp 933 1206 966
mp 877 1200 1207
intro 1208
mp 1152 1193 1209
intro 1210
mp 946 1187 1211
intro 1212
gen 1213
gen 1214
mp 951 1128 1215
intro 1216
+ 126 843
= 1218 896
imp 1219 83
all 1220
imp 1221 83
imp 1222 83
all 1223
imp 1224 83
imp 1225 1137
imp 1137 1225
imp 1227 83
imp 1226 1228
imp 1229 83
spec 909 5 966
spec 1230 1 1231
mp 904 966 966
intro 1233
intro 1234
mp 907 1232 1235
intro 1236
dne 1237
+ 596 843
+ 17 17
+ 1240 365
= 1239 1241
imp 1242 83
all 1243
imp 1244 83
imp 1245 83
all 1246
imp 1247 83
+ 132 843
+ 596 365
= 1249 1250
imp 1251 83
all 1252
imp 1253 83
imp 1254 83
all 1255
imp 1256 83
+ 111 365
= 1218 1258
imp 1259 83
all 1260
imp 1261 83
imp 1262 83
all 1263
imp 1264 83
imp 1257 1265
+ 471 17
+ 1267 843
= 1268 1250
imp 1269 83
all 1270
imp 1271 83
imp 1272 83
all 1273
imp 1274 83
+ 471 843
= 1276 1258
imp 1277 83
all 1278
imp 1279 83
imp 1280 83
all 1281
imp 1282 83
imp 1275 1283
all 1284
all 1266
all 1286
spec 923 353 966
spec 1287 5 1288
spec 1285 1 1289
spec 1266 1 1290
+ 0 843
= 1292 1241
imp 1293 83
all 1294
imp 1295 83
imp 1296 83
all 1297
imp 1298 83
+ 0 365
= 1239 1300
imp 1301 83
all 1302
imp 1303 83
imp 1304 83
all 1305
imp 1306 83
+ 126 111
+ 1308 843
= 1309 1300
imp 1310 83
all 1311
imp 1312 83
imp 1313 83
all 1314
imp 1315 83
= 1292 896
imp 1317 83
all 1318
imp 1319 83
imp 1320 83
all 1321
imp 1322 83
= 1309 896
imp 1324 83
all 1325
imp 1326 83
imp 1327 83
all 1328
imp 1329 83
imp 1323 1330
imp 1316 1331
+ 471 126
+ 1333 843
= 1334 1258
imp 1335 83
all 1336
imp 1337 83
imp 1338 83
all 1339
imp 1340 83
= 1334 896
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
all 1346
imp 1347 83
imp 903 1348
imp 1341 1349
all 1350
imp 903 1225
imp 1265 1352
all 1353
all 1354
spec 663 353 966
spec 1355 8 1356
spec 1351 0 1357
spec 1332 383 1358
= 365 18
imp 1360 83
all 1361
imp 1362 83
+ 17 843
= 1364 1300
imp 1365 83
all 1366
imp 1367 83
imp 1368 83
all 1369
imp 1370 83
imp 391 1371
spec 594 353 966
spec 1372 8 1373
imp 933 1363
imp 1363 933
imp 1376 83
imp 1375 1377
spec 396 8 966
mp 1375 966 966
intro 1380
intro 1381
mp 1378 1379 1382
intro 1383
dne 1384
mp 933 1385 966
mp 1363 1374 1386
mp 1307 1359 1387
+ 1240 843
= 1389 1300
imp 1390 83
all 1391
imp 1392 83
imp 1393 83
all 1394
imp 1395 83
+ 111 111
+ 1397 843
= 1398 896
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
all 1403
imp 1404 83
+ 1397 365
= 1364 1406
imp 1407 83
all 1408
imp 1409 83
imp 1410 83
all 1411
imp 1412 83
imp 1405 1413
= 1364 1258
imp 1415 83
all 1416
imp 1417 83
imp 1418 83
all 1419
imp 1420 83
imp 903 1421
all 1422
spec 464 353 966
spec 1423 383 1424
spec 1414 0 1425
+ 5 5
= 365 1427
imp 1428 83
all 1429
imp 1430 83
spec 1372 383 1373
= 1427 383
imp 1433 83
all 1434
imp 1435 83
imp 1436 1431
imp 1431 1436
imp 1438 83
imp 1437 1439
spec 396 383 966
mp 1437 966 966
intro 1442
intro 1443
mp 1440 1441 1444
intro 1445
dne 1446
= 383 383
spec 1434 1 966
refl 383
law 1450
mp 1448 1449 1451
intro 1452
mp 1436 1447 1453
mp 1431 1432 1454
mp 1396 1426 1455
mp 1299 1388 1456
mp 1248 1291 1457
mp 903 1238 1458
intro 1459
mp 934 966 1460
mp 1376 966 966
intro 1462
intro 1463
mp 1378 1379 1464
intro 1465
dne 1466
imp 1371 391
spec 440 353 966
spec 1468 8 1469
= 1309 1406
imp 1471 83
all 1472
imp 1473 83
imp 1474 83
all 1475
imp 1476 83
imp 1405 1330
imp 1477 1478
spec 1351 383 1357
spec 1479 0 1480
imp 1265 1257
imp 1283 1275
all 1483
all 1482
all 1485
spec 928 353 966
spec 1486 5 1487
spec 1484 1 1488
spec 1482 1 1489
mp 905 966 966
intro 1491
intro 1492
mp 907 1232 1493
intro 1494
dne 1495
mp 877 1496 966
mp 903 1490 1497
mp 1248 1481 1498
mp 1396 1499 1455
mp 1307 1470 1500
mp 1363 1467 1501
intro 1502
mp 935 1461 1503
intro 1504
gen 1505
gen 1506
mp 940 1217 1507
intro 1508
+ 471 111
+ 1510 729
+ 1308 731
= 1511 1512
imp 1513 83
all 1514
imp 1515 83
imp 1516 83
all 1517
imp 1518 83
+ 728 126
v n7
* 1521 5
+ 1520 1522
* 1521 1
+ 1333 1524
= 1523 1525
imp 1526 83
all 1527
imp 1528 83
imp 1529 83
all 1530
imp 1531 83
* 728 17
+ 1510 1533
= 1534 1512
imp 1535 83
all 1536
imp 1537 83
spec 1530 5 966
spec 1536 1 966
= 1534 1
+ 574 17
+ 471 1533
+ 1543 111
= 1544 1
+ 575 17
+ 126 729
+ 1547 111
= 1548 1
* 1 471
+ 1550 564
+ 1308 729
= 1 1552
= 1552 1
+ 564 1550
+ 111 126
* 5 728
+ 1556 1557
= 1558 1
+ 1550 111
+ 17 1560
+ 1557 1
+ 111 1562
+ 1557 112
= 1563 1564
+ 126 8
+ 5 127
= 1566 1567
all 1568
spec 34 17 966
spec 1569 1550 1570
spec 1565 111 1571
+ 111 1550
+ 17 1573
+ 126 1557
+ 111 1575
= 1576 112
+ 1 126
= 127 1578
spec 15 111 966
spec 1579 1550 1580
refl 1574
law 1582
subst 1577 1573 1560 1581 1583
+ 1556 1
+ 111 127
= 1585 1586
+ 126 5
+ 1588 1
= 1589 1566
all 1590
spec 23 17 966
spec 1591 111 1592
spec 1587 1550 1593
subst 1559 1574 1561 1584 1594
subst 1559 1561 1551 1572 1595
+ 1556 729
= 1597 1585
* 1 728
= 731 1599
spec 66 471 966
spec 1600 1 1601
refl 566
law 1603
subst 1598 565 1550 1602 1604
+ 1 729
= 1552 1606
spec 1579 17 1580
refl 912
law 1609
subst 1607 596 564 1608 1610
subst 1554 566 1555 1605 1611
subst 1554 1555 1551 1596 1612
subst 1553 912 1551 1613 1610
+ 1560 17
+ 1557 126
+ 1616 111
= 1617 1
+ 1550 596
+ 1557 1308
= 1620 1562
refl 1619
law 1622
subst 1621 596 564 1608 1623
+ 1616 1
+ 1557 127
= 1625 1626
* 17 1521
+ 1628 5
+ 1629 1
+ 1628 8
= 1630 1631
all 1632
spec 23 1550 966
spec 1633 111 1634
spec 1627 17 1635
subst 1618 1619 1551 1624 1636
+ 1 111
= 1548 1638
= 1547 1
= 1547 127
refl 575
law 1642
subst 1641 565 1550 1602 1643
subst 1640 1573 1560 1581 1644
refl 1546
law 1646
subst 1639 575 1560 1645 1647
subst 1549 1615 1551 1637 1648
subst 1549 1551 912 1614 1649
= 1544 1638
refl 1542
law 1652
subst 1651 574 575 966 1653
subst 1545 1546 912 1650 1654
* 5 471
+ 1656 561
= 1 1544
+ 1656 126
+ 1659 17
* 17 728
+ 1661 471
+ 1662 111
= 1663 1
+ 1656 132
+ 1661 1510
+ 1661 1
= 1666 1667
+ 471 1
+ 1 471
= 1669 1670
spec 15 126 966
spec 1671 17 1672
refl 1665
law 1674
subst 1668 132 561 1673 1675
+ 1662 1
+ 1661 1669
= 1677 1678
* 111 1521
+ 1680 5
+ 1681 1
+ 1680 8
= 1682 1683
all 1684
spec 23 1656 966
spec 1685 126 1686
spec 1679 17 1687
subst 1664 1665 1657 1676 1688
= 1543 1
+ 126 1656
spec 1671 1656 1672
= 1543 1669
spec 1600 5 1601
refl 574
law 1695
subst 1693 562 1656 1694 1696
subst 1690 1691 1659 1692 1697
subst 1651 574 1659 1698 1653
subst 1545 1660 1657 1689 1699
subst 1658 1542 1657 1700 1653
+ 561 1656
+ 111 471
+ 1703 1661
= 1704 1
+ 17 1659
+ 111 1667
+ 1661 112
= 1707 1708
spec 1569 1656 1570
spec 1709 126 1710
+ 17 1691
+ 471 1661
+ 111 1713
= 1714 112
refl 1712
law 1716
subst 1715 1691 1659 1692 1717
+ 1703 1
+ 111 1669
= 1719 1720
spec 1591 126 1592
spec 1721 1656 1722
subst 1705 1712 1706 1718 1723
subst 1705 1706 1657 1711 1724
+ 1703 1533
= 1726 1719
refl 563
law 1728
subst 1727 562 1656 1694 1729
+ 1 1533
= 1534 1731
refl 911
law 1733
subst 1732 132 561 1673 1734
subst 1541 563 1702 1730 1735
subst 1541 1702 1657 1725 1736
subst 1541 1657 1542 1701 1737
subst 1541 1542 912 1655 1738
mp 913 1540 1739
intro 1740
mp 1538 1539 1741
intro 1742
mp 1532 966 1743
intro 1744
gen 1745
mp 578 966 1746
intro 1747
dne 1748
mp 1519 966 1749
intro 1750
gen 1751
mp 581 966 1752
intro 1753
dne 1754
intro 1755
gen 1756
gen 1757
gen 1758
gen 1759
mp 929 1509 1760
intro 1761
+ 728 1522
+ 471 1524
= 1763 1764
imp 1765 83
all 1766
imp 1767 83
imp 1768 83
all 1769
imp 1770 83
= 1543 732
imp 1772 83
all 1773
imp 1774 83
spec 1769 5 966
spec 1773 1 966
+ 17 574
+ 17 575
= 1778 1779
+ 1 1543
+ 1 1547
= 1781 1782
= 1543 1547
imp 1783 1784
* 1521 111
+ 728 1786
+ 1 1787
= 1788 13
= 1787 5
imp 1789 1790
all 1791
spec 46 574 966
spec 1792 575 1793
spec 1785 17 1794
+ 111 1543
= 1796 1
+ 111 1547
= 1 1798
= 1798 1
= 1798 112
refl 1779
law 1802
subst 1801 575 1560 1645 1803
subst 1800 1561 1551 1572 1804
subst 1799 1779 1551 1805 1803
subst 1554 1551 1779 1806 1613
subst 1541 912 1779 1807 966
= 1 1534
subst 1809 911 1657 1737 1734
= 1796 112
refl 1778
law 1812
subst 1811 574 1659 1698 1813
subst 1797 1706 1657 1711 1814
subst 1797 1657 911 1810 1815
subst 1797 911 1779 1808 1816
mp 1780 1795 1817
mp 576 1777 1818
intro 1819
mp 1775 1776 1820
intro 1821
mp 1771 966 1822
intro 1823
gen 1824
mp 915 966 1825
intro 1826
dne 1827
mp 739 966 1828
intro 1829
gen 1830
mp 918 966 1831
intro 1832
dne 1833
intro 1834
gen 1835
gen 1836
gen 1837
gen 1838
mp 924 1762 1839
intro 1840
spec 396 1 966
mp 393 966 966
intro 1843
intro 1844
mp 395 1842 1845
intro 1846
dne 1847
spec 1468 1 1469
= 895 1300
imp 1850 83
all 1851
imp 1852 83
imp 1853 83
all 1854
imp 1855 83
+ 126 365
= 895 1857
imp 1858 83
all 1859
imp 1860 83
imp 1861 83
all 1862
imp 1863 83
imp 1225 903
imp 1864 1865
spec 1355 1 1356
spec 1354 5 1867
spec 1866 0 1868
= 1364 1857
imp 1870 83
all 1871
imp 1872 83
imp 1873 83
all 1874
imp 1875 83
imp 1225 1876
spec 1423 5 1424
spec 1877 1 1878
mp 903 1879 966
mp 1421 1869 1880
= 365 17
imp 1882 83
all 1883
imp 1884 83
spec 1372 5 1373
imp 872 1885
imp 1885 872
imp 1888 83
imp 1887 1889
spec 396 5 966
mp 1887 966 966
intro 1892
intro 1893
mp 1890 1891 1894
intro 1895
dne 1896
mp 872 1897 966
mp 1885 1886 1898
mp 1856 1881 1899
mp 1371 1849 1900
mp 391 1848 1901
intro 1902
mp 873 966 1903
mp 1888 966 966
intro 1905
intro 1906
mp 1890 1891 1907
intro 1908
dne 1909
spec 1468 5 1469
= 1276 896
imp 1912 83
all 1913
imp 1914 83
imp 1915 83
all 1916
imp 1917 83
imp 903 1918
imp 1283 1919
all 1920
spec 1355 5 1356
spec 1921 1 1922
spec 1353 0 1923
spec 1423 1 1424
spec 1422 5 1925
mp 1421 1926 1880
mp 903 1924 1927
spec 1372 1 1373
mp 392 966 966
intro 1930
intro 1931
mp 395 1842 1932
intro 1933
dne 1934
mp 387 1935 966
mp 391 1929 1936
mp 1371 1928 1937
mp 1856 1911 1938
mp 1885 1910 1939
intro 1940
mp 874 1904 1941
intro 1942
intro 1943
mp 904 966 1944
+ 51 843
= 1946 896
imp 1947 83
all 1948
imp 1949 83
imp 1950 83
all 1951
imp 1952 83
+ 51 365
= 895 1954
imp 1955 83
all 1956
imp 1957 83
imp 1958 83
all 1959
imp 1960 83
= 1218 1954
imp 1962 83
all 1963
imp 1964 83
imp 1965 83
all 1966
imp 1967 83
imp 1953 1225
imp 1968 1969
spec 1921 51 1922
spec 1970 1 1971
imp 354 327
= 366 111
imp 1974 83
all 1975
imp 1976 83
imp 1977 83
imp 364 1978
imp 1979 83
imp 360 1980
imp 1981 83
imp 1973 1982
imp 1983 83
imp 1984 83
all 1985
imp 818 83
all 1987
imp 1988 83
spec 348 5 966
spec 1989 353 1990
imp 354 307
= 366 126
imp 1993 83
all 1994
imp 1995 83
imp 1996 83
imp 364 1997
imp 1998 83
imp 360 1999
imp 2000 83
imp 1992 2001
imp 2002 83
imp 2003 378
imp 1132 83
all 2004
imp 2005 2006
imp 2006 2005
imp 2008 83
imp 2007 2009
spec 841 17 966
mp 2007 966 966
intro 2012
intro 2013
mp 2010 2011 2014
intro 2015
dne 2016
mp 2005 2017 966
spec 2004 1 2018
mp 1984 2019 966
spec 1422 17 1925
+ 471 365
= 1364 2022
imp 2023 83
all 2024
imp 2025 83
imp 2026 83
all 2027
imp 2028 83
imp 2003 2029
= 1 126
imp 265 2031
= 333 471
imp 2033 83
all 2034
imp 2035 83
imp 2036 83
imp 332 2037
imp 2038 83
imp 297 2039
imp 2040 83
imp 2032 2041
imp 2042 83
+ 728 309
= 426 2044
imp 2045 83
all 2046
imp 2047 83
imp 2048 83
all 2049
imp 2050 83
imp 2043 2051
all 2052
spec 548 17 966
spec 2053 353 2054
spec 2030 1 2055
mp 1984 2056 966
mp 1876 2021 2057
subst 1918 1 51 2020 2058
mp 1968 966 2059
intro 2060
gen 2061
mp 1986 1991 2062
intro 2063
dne 2064
mp 1961 1972 2065
= 1364 1954
imp 2067 83
all 2068
imp 2069 83
imp 2070 83
all 2071
imp 2072 83
spec 1422 51 1925
imp 377 83
all 2075
spec 348 1 966
spec 347 353 2077
imp 1984 378
all 2079
imp 1012 2080
imp 2080 1012
imp 2082 83
imp 2081 2083
spec 841 5 966
mp 2081 966 966
intro 2086
intro 2087
mp 2084 2085 2088
intro 2089
dne 2090
imp 1132 872
imp 872 1132
imp 2093 83
imp 2092 2094
mp 2093 966 966
intro 2096
intro 2097
mp 2095 966 2098
intro 2099
dne 2100
mp 872 2101 966
mp 1132 966 2102
intro 2103
mp 1012 2091 2104
spec 2079 1 2105
mp 377 2106 966
imp 1984 1876
+ 471 309
= 426 2109
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
all 2114
imp 2115 83
imp 818 2116
all 2117
spec 548 5 966
spec 2118 353 2119
spec 2108 1 2120
mp 377 2121 966
mp 1421 1926 2122
subst 1225 1 51 2107 2123
mp 1961 966 2124
intro 2125
gen 2126
mp 2076 2078 2127
intro 2128
dne 2129
mp 2073 2074 2130
mp 1953 2066 2131
mp 903 966 2132
intro 2133
= 1218 1300
imp 2135 83
all 2136
imp 2137 83
imp 2138 83
all 2139
imp 2140 83
imp 1323 1225
imp 2141 2142
spec 1921 0 1922
spec 2143 1 2144
mp 1856 2145 1899
spec 1422 0 1925
mp 873 966 966
intro 2148
intro 2149
mp 876 966 2150
intro 2151
dne 2152
mp 872 2153 966
mp 387 1935 2154
mp 391 1929 2155
mp 1371 2147 2156
mp 1323 2146 2157
mp 903 966 2158
intro 2159
mp 1012 2134 2160
intro 2161
dne 2162
intro 2163
mp 905 1945 2164
intro 2165
gen 2166
gen 2167
mp 910 1841 2168
intro 2169
dne 1026
intro 2171
mp 873 966 2172
mp 387 966 966
intro 2174
dne 2175
intro 2176
mp 874 2173 2177
intro 2178
mp 877 966 2179
intro 2180
dne 2181
intro 2182
mp 883 966 2183
intro 966
mp 873 966 2185
mp 874 2186 2185
intro 2187
mp 877 966 2188
intro 2189
mp 1012 1072 2190
intro 2191
mp 884 2184 2192
intro 2193
intro 2194
mp 888 966 2195
mp 874 966 966
intro 2197
intro 2198
mp 876 966 2199
intro 2200
dne 2201
mp 886 966 996
intro 2203
dne 2204
mp 1012 1072 966
mp 882 2205 2206
mp 387 2202 2207
mp 872 966 2208
mp 83 966 2209
intro 2210
mp 886 966 1029
intro 2212
dne 2213
mp 387 2214 2154
mp 882 1023 2215
mp 872 2216 966
mp 83 966 2217
intro 2218
mp 1012 2211 2219
intro 2220
dne 2221
intro 2222
intro 2223
mp 889 2196 2224
intro 2225
gen 2226
gen 2227
mp 894 2170 2228
intro 2229
imp 354 190
+ 843 1
= 2232 17
imp 2233 83
imp 364 2234
imp 2235 83
imp 2236 83
all 2237
imp 2238 83
imp 360 2239
imp 2240 83
imp 2231 2241
imp 2242 83
imp 2243 83
all 2244
spec 305 1 966
spec 304 353 2246
= 17 844
spec 1098 5 966
* 353 17
+ 2250 51
= 1 2251
= 2251 1
imp 354 265
+ 2250 1
= 2255 111
imp 2256 83
imp 364 2257
imp 2258 83
imp 2259 83
all 2260
imp 2261 83
imp 360 2262
imp 2263 83
imp 2254 2264
imp 2265 83
imp 354 264
* 353 111
+ 2268 1
= 2269 126
imp 2270 83
imp 364 2271
imp 2272 83
imp 2273 83
all 2274
imp 2275 83
imp 360 2276
imp 2277 83
imp 2267 2278
imp 2279 83
imp 2003 2256
imp 2280 2281
= 2255 471
imp 2283 83
imp 364 2284
imp 2285 83
imp 2286 83
all 2287
imp 2288 83
imp 360 2289
imp 2290 83
imp 2254 2291
imp 2292 83
imp 354 2031
= 366 471
imp 2295 83
all 2296
imp 2297 83
imp 2298 83
imp 364 2299
imp 2300 83
imp 360 2301
imp 2302 83
imp 2294 2303
imp 2304 83
= 2232 126
imp 2305 2306
imp 2293 2307
all 2308
= 276 728
imp 2310 83
imp 274 2311
imp 2312 83
imp 2313 83
all 2314
imp 2315 83
imp 270 2316
imp 2317 83
imp 266 2318
imp 2319 83
= 1 471
imp 264 2321
= 310 728
imp 2323 83
all 2324
imp 2325 83
imp 2326 83
imp 249 2327
imp 2328 83
imp 270 2329
imp 2330 83
imp 2322 2331
imp 2332 83
= 250 471
imp 2333 2334
imp 2320 2335
all 2336
all 2337
spec 536 17 966
spec 2338 353 2339
spec 2309 5 2340
spec 2282 1 2341
mp 2266 2342 966
mp 1984 2343 966
= 2251 2255
refl 1
law 2346
subst 355 1 51 2020 2347
refl 844
law 2349
subst 2345 51 1 2348 2350
subst 2253 2232 17 2344 2351
subst 2252 844 17 2352 2350
mp 2248 2249 2353
intro 2354
mp 1100 966 2355
intro 2356
gen 2357
mp 1986 1991 2358
intro 2359
dne 2360
mp 882 966 2361
intro 2362
gen 2363
mp 2245 2247 2364
intro 2365
dne 2366
intro 2367
mp 863 966 2368
refl 5
law 2370
subst 327 5 858 966 2371
spec 856 1 966
subst 834 858 5 2372 2373
mp 1012 966 2374
intro 2375
gen 2376
mp 861 966 2377
intro 2378
dne 2379
intro 2380
mp 864 2369 2381
intro 2382
gen 2383
mp 868 2230 2384
intro 2385
spec 850 1 966
imp 855 849
imp 849 855
imp 2389 83
imp 2388 2390
spec 396 858 966
mp 2388 966 966
intro 2393
intro 2394
mp 2391 2392 2395
intro 2396
dne 2397
mp 855 2398 966
mp 849 2387 2399
intro 2400
gen 2401
mp 857 2386 2402
intro 2403
= 365 2251
imp 2405 83
spec 847 5 966
spec 2406 1 2407
mp 845 2408 966
mp 83 966 2409
intro 2410
gen 2411
mp 847 966 2412
intro 2413
dne 2414
intro 2415
gen 2416
mp 851 2404 2417
intro 2418
imp 203 83
s 2251
+ 2421 1
= 2422 2251
imp 2423 83
all 2424
imp 2425 83
spec 180 844 966
+ 2251 1
= 2428 2251
imp 2429 83
all 2430
imp 2431 83
+ 2268 51
s 2433
+ 2434 1
= 2435 2433
imp 2436 83
all 2437
imp 2438 83
+ 2433 1
= 2440 5
imp 2441 83
all 2442
imp 2443 83
= 2435 5
imp 2445 83
all 2446
imp 2447 83
imp 2444 2448
imp 2439 2449
* 353 126
+ 2451 51
s 2452
+ 2453 1
= 2454 17
imp 2455 83
all 2456
imp 2457 83
= 2454 5
imp 2459 83
all 2460
imp 2461 83
imp 107 2462
imp 2458 2463
all 2464
s 844
spec 124 2466 966
spec 2465 844 2467
spec 2450 844 2468
* 353 167
+ 2470 1
= 2471 2251
imp 2472 83
all 2473
imp 2474 83
= 2422 2470
imp 2476 83
all 2477
imp 2478 83
* 353 227
= 2435 2480
imp 2481 83
all 2482
imp 2483 83
+ 2480 1
= 2485 5
imp 2486 83
all 2487
imp 2488 83
imp 2489 2448
imp 2484 2490
* 353 6
spec 2465 2492 2467
spec 2491 844 2493
= 2466 2492
= 2421 1
imp 2496 2448
spec 109 2466 966
spec 2497 2492 2498
+ 51 1427
+ 51 2500
= 1 2470
= 2470 1
+ 51 51
+ 51 5
* 2504 2505
+ 51 17
* 2504 2507
= 2508 1
+ 2505 2505
+ 2507 2507
= 2511 1
+ 5 2505
+ 51 2513
+ 17 2507
+ 51 2515
= 2516 215
+ 17 215
+ 51 25
= 2518 2519
+ 111 8
+ 5 112
= 2521 2522
all 2523
spec 34 5 966
spec 2524 51 2525
spec 2520 5 2526
refl 2514
law 2528
subst 2517 2513 2500 2527 2529
+ 2507 1
= 2531 2519
+ 2505 1
+ 51 8
= 2533 2534
all 2535
spec 23 51 966
spec 2536 5 2537
spec 2532 2505 2538
subst 2512 2514 2501 2530 2539
* 51 2505
+ 2541 2541
* 51 2507
+ 2543 2543
= 2544 1
+ 2505 2541
+ 2507 2543
= 2547 2531
= 2543 1
* 51 51
* 51 5
+ 2550 2551
* 51 17
+ 2550 2553
= 2554 1
+ 51 2551
+ 51 2553
= 2557 215
spec 56 5 966
refl 2556
law 2560
subst 2558 2551 5 2559 2561
+ 1 2553
= 2554 2563
spec 56 51 966
refl 2552
law 2566
subst 2564 2550 51 2565 2567
subst 2555 2556 2505 2562 2568
* 51 215
+ 2550 55
= 2570 2571
* 51 8
+ 2551 55
= 2573 2574
all 2575
spec 74 51 966
spec 2576 51 2577
spec 2572 5 2578
subst 2549 2552 2505 2569 2579
refl 2546
law 2581
subst 2548 2541 2505 2580 2582
+ 1 2543
= 2544 2584
refl 2542
law 2586
subst 2585 2541 2505 2580 2587
subst 2545 2546 2510 2583 2588
* 2504 1
+ 55 55
= 2590 2591
* 2505 1
+ 55 59
= 2593 2594
all 2595
spec 80 51 966
spec 2596 51 2597
spec 2592 2505 2598
subst 2509 2542 2510 2589 2599
subst 2509 2510 2501 2540 2600
* 2504 6
* 2504 167
= 2603 2590
= 167 1
+ 5 51
= 25 42
spec 15 5 966
spec 2607 51 2608
+ 17 51
= 1 2610
= 2610 1
+ 5 0
s 2613
+ 17 0
s 2615
= 2616 192
add0 5
law 2618
refl 2614
law 2620
subst 2617 2613 5 2619 2621
addS 5 0
law 2623
subst 2612 2614 6 2622 2624
refl 2606
law 2626
subst 2611 2606 6 2625 2627
subst 2605 2606 2505 2609 2628
refl 2602
law 2630
subst 2604 6 2505 2629 2631
* 1 167
= 2470 2633
= 1 2504
= 2504 1
+ 51 0
s 2637
= 2638 192
add0 51
law 2640
refl 2638
law 2642
subst 2639 2637 51 2641 2643
addS 51 0
law 2645
subst 2636 2638 353 2644 2646
refl 2504
law 2648
subst 2635 2504 353 2647 2649
refl 2492
law 2651
subst 2634 353 2504 2650 2652
subst 2503 2602 2506 2632 2653
subst 2503 2506 2501 2601 2654
subst 2502 2492 2501 2655 2652
+ 2500 51
+ 51 1240
+ 2658 51
= 2659 1
+ 1427 51
+ 51 2661
+ 1240 51
+ 51 2663
= 2664 215
= 2663 1
+ 5 2606
+ 17 2610
= 2668 25
refl 2667
law 2670
subst 2669 2606 2505 2609 2671
+ 1240 1
+ 17 25
= 2673 2674
= 158 2521
all 2676
spec 23 5 966
spec 2677 5 2678
spec 2675 51 2679
subst 2666 2667 2513 2672 2680
subst 2666 2513 2500 2527 2681
refl 2662
law 2683
subst 2665 2661 2500 2682 2684
+ 2658 1
+ 51 2673
= 2686 2687
spec 2536 1427 2537
spec 2688 51 2689
subst 2660 2662 2501 2685 2690
s 2500
= 1 2659
+ 2500 0
s 2694
+ 2658 0
s 2696
= 2697 192
add0 2500
law 2699
refl 2695
law 2701
subst 2698 2694 2500 2700 2702
addS 2500 0
law 2704
subst 2660 2695 2692 2703 2705
refl 2657
law 2707
subst 2693 2657 2692 2706 2708
= 2421 192
+ 1 51
= 2251 2711
= 2250 1
* 2504 5
* 2504 17
= 2715 1
+ 2551 2551
+ 2553 2553
= 2718 1
+ 5 2551
+ 17 2553
= 2721 25
refl 2720
law 2723
subst 2722 2551 5 2559 2724
= 2718 2563
refl 2717
law 2727
subst 2726 2551 5 2559 2728
subst 2719 2720 1427 2725 2729
spec 2592 5 2598
subst 2716 2717 1427 2730 2731
* 1 17
= 2250 2733
refl 843
law 2735
subst 2734 353 2504 2650 2736
subst 2713 2714 1427 2732 2737
subst 2712 843 1427 2738 2350
subst 2253 2661 2500 2682 2739
refl 2466
law 2741
subst 2710 844 2500 2740 2742
subst 2496 2692 2657 2709 2743
subst 2496 2657 2501 2691 2744
subst 2496 2501 2492 2656 2745
mp 2495 2499 2746
mp 2479 2494 2747
= 2232 2251
imp 2749 83
all 2750
imp 2751 83
= 2471 843
imp 2753 83
all 2754
imp 2755 83
= 2485 2250
imp 2757 83
all 2758
imp 2759 83
= 2255 5
imp 2761 83
all 2762
imp 2763 83
imp 2764 2489
imp 2760 2765
* 353 469
+ 2767 1
= 2768 17
imp 2769 83
all 2770
imp 2771 83
= 2768 5
imp 2773 83
all 2774
imp 2775 83
imp 107 2776
imp 2772 2777
all 2778
spec 124 2492 966
spec 2779 365 2780
spec 2766 844 2781
+ 353 1
= 2783 353
imp 2784 83
all 2785
imp 2786 83
= 492 5
imp 2788 83
all 2789
imp 2790 83
= 2485 843
imp 2792 83
all 2793
imp 2794 83
imp 2791 2795
imp 2787 2796
= 2255 843
imp 2798 83
all 2799
imp 2800 83
imp 107 2801
imp 2787 2802
all 2803
= 2783 111
imp 2805 83
all 2806
imp 2807 83
= 2255 147
imp 2809 83
all 2810
imp 2811 83
imp 107 2812
imp 2808 2813
all 2814
all 2815
spec 156 353 966
spec 2816 353 2817
spec 2804 6 2818
spec 2797 1 2819
spec 91 353 966
mp 2787 2820 2821
spec 467 1 966
spec 466 5 2823
mp 2420 2824 966
mp 185 2822 2825
mp 2756 2782 2826
= 843 1
imp 2828 2764
spec 109 365 966
spec 2829 844 2830
mp 845 2831 966
mp 2752 2827 2832
mp 2475 2748 2833
mp 2426 2469 2834
spec 91 844 966
mp 2432 2835 2836
mp 2426 2427 2837
mp 83 966 2838
intro 2839
s 2250
+ 2841 1
= 2842 2250
imp 2843 83
all 2844
imp 2845 83
spec 180 843 966
= 2255 2250
imp 2848 83
all 2849
imp 2850 83
s 2268
+ 2852 1
= 2853 2268
imp 2854 83
all 2855
imp 2856 83
= 2269 5
imp 2858 83
all 2859
imp 2860 83
= 2853 5
imp 2862 83
all 2863
imp 2864 83
imp 2861 2865
imp 2857 2866
s 2451
+ 2868 1
= 2869 17
imp 2870 83
all 2871
imp 2872 83
= 2869 5
imp 2874 83
all 2875
imp 2876 83
imp 107 2877
imp 2873 2878
all 2879
s 843
spec 124 2881 966
spec 2880 843 2882
spec 2867 843 2883
= 2232 2250
imp 2885 83
all 2886
imp 2887 83
= 2842 843
imp 2889 83
all 2890
imp 2891 83
= 2853 2250
imp 2893 83
all 2894
imp 2895 83
imp 2764 2865
imp 2896 2897
spec 2880 365 2882
spec 2898 843 2899
= 2881 365
= 2841 1
imp 2902 2865
spec 109 2881 966
spec 2903 365 2904
= 1 843
refl 365
law 2907
subst 2906 365 844 966 2908
subst 2252 844 2500 2740 2350
s 1427
= 1 2663
+ 1427 0
s 2913
+ 1240 0
s 2915
= 2916 192
add0 1427
law 2918
refl 2914
law 2920
subst 2917 2913 1427 2919 2921
addS 1427 0
law 2923
subst 2666 2914 2911 2922 2924
refl 2661
law 2926
subst 2912 2661 2911 2925 2927
= 2841 192
refl 2881
law 2930
subst 2929 843 1427 2738 2931
subst 2902 2911 2661 2928 2932
subst 2902 2661 2500 2682 2933
subst 2902 2500 844 2910 2934
subst 2902 844 365 2909 2935
mp 2901 2905 2936
mp 2892 2900 2937
spec 2804 1 2818
spec 2803 5 2939
mp 2787 2940 2821
mp 203 2941 966
mp 2888 2938 2942
mp 2846 2884 2943
spec 91 843 966
mp 2851 2944 2945
mp 2846 2847 2946
mp 83 966 2947
intro 2948
mp 2420 2840 2949
intro 2950
dne 2951
intro 2952
gen 2953
gen 2954
mp 848 2419 2955
intro 2956
imp 1984 379
spec 381 5 966
spec 2958 1 2959
mp 377 2960 966
imp 190 1885
imp 1885 190
imp 2963 83
imp 2962 2964
= 365 111
imp 2966 83
all 2967
imp 2968 83
imp 190 2969
imp 2969 190
imp 2971 83
imp 2970 2972
imp 2973 83
imp 1984 2974
= 70 126
imp 2976 83
all 2977
imp 2978 83
imp 190 2979
imp 2979 190
imp 2981 83
imp 2980 2982
imp 2983 83
imp 818 2984
all 2985
spec 796 5 966
spec 2986 353 2987
spec 2975 1 2988
mp 377 2989 966
mp 2962 966 966
intro 2991
intro 2992
mp 2965 2990 2993
intro 2994
dne 2995
mp 190 2996 966
mp 1885 1910 2997
mp 872 966 2998
intro 2999
mp 191 2961 3000
intro 3001
gen 3002
intro 3003
mp 837 966 3004
= 0 51
= 215 51
imp 3007 83
all 3008
imp 3009 83
= 0 1
imp 3011 83
imp 219 3012
spec 188 0 966
spec 3013 51 3014
spec 225 0 966
mp 3010 3015 3016
spec 2079 1 966
mp 377 3018 966
imp 1984 190
all 3020
imp 872 3021
imp 3021 872
imp 3023 83
imp 3022 3024
spec 832 5 966
mp 3022 966 966
intro 3027
intro 3028
mp 3025 3026 3029
intro 3030
dne 3031
mp 872 3032 966
spec 3020 1 3033
mp 377 3034 966
subst 355 1 0 3035 2347
subst 3011 1 51 3019 3036
mp 3006 3017 3037
mp 83 966 3038
intro 3039
gen 3040
mp 2076 2078 3041
intro 3042
dne 3043
intro 3044
intro 3045
mp 838 3005 3046
intro 3047
gen 3048
mp 842 2957 3049
intro 3050
+ 111 69
+ 0 70
= 3052 3053
imp 3054 83
all 3055
imp 3056 83
imp 3057 83
all 3058
imp 3059 83
imp 344 190
all 3061
imp 219 3062
imp 3060 3063
spec 824 1 966
spec 823 0 3065
spec 3064 353 3066
mp 1371 3067 1937
= 2504 353
spec 358 51 966
= 1 353
refl 353
law 3072
subst 3071 353 2504 2650 3073
mp 3069 3070 3074
intro 3075
mp 360 3068 3076
intro 3077
mp 828 966 3078
spec 3020 1 966
mp 377 3080 966
subst 1225 1 0 3081 2123
mp 1856 966 3082
intro 3083
gen 3084
mp 2076 2078 3085
intro 3086
dne 3087
mp 1371 1849 3088
mp 391 1848 3089
intro 3090
mp 829 3079 3091
intro 3092
gen 3093
mp 833 3051 3094
intro 3095
= 492 17
imp 3097 83
all 3098
imp 3099 83
= 168 126
imp 3101 83
all 3102
imp 3103 83
imp 274 103
imp 3104 3105
imp 651 3106
all 3107
spec 641 5 966
spec 3108 1 3109
spec 639 17 3110
+ 471 147
= 3112 538
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
all 3117
imp 3118 83
+ 728 444
= 443 3120
imp 3121 83
all 3122
imp 3123 83
imp 3124 83
all 3125
imp 3126 83
+ 728 442
= 3128 445
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
all 3133
imp 3134 83
imp 3135 452
imp 3127 3136
+ 111 731
= 1547 3138
imp 3139 83
all 3140
imp 3141 83
imp 3142 83
all 3143
imp 3144 83
+ 111 729
+ 17 731
= 3146 3147
imp 3148 83
all 3149
imp 3150 83
imp 3151 83
all 3152
imp 3153 83
= 1547 3147
imp 3155 83
all 3156
imp 3157 83
imp 3158 83
all 3159
imp 3160 83
imp 3154 3161
imp 3145 3162
all 3163
all 3164
spec 663 5 966
spec 3165 1 3166
spec 661 111 3167
spec 3137 17 3168
imp 264 2031
= 310 471
imp 3171 83
all 3172
imp 3173 83
imp 3174 83
imp 249 3175
imp 3176 83
imp 270 3177
imp 3178 83
imp 3170 3179
imp 3180 83
= 453 3120
imp 3182 83
all 3183
imp 3184 83
imp 3185 83
all 3186
imp 3187 83
imp 3181 3188
imp 265 2321
= 333 728
imp 3191 83
all 3192
imp 3193 83
imp 3194 83
imp 332 3195
imp 3196 83
imp 297 3197
imp 3198 83
imp 3190 3199
imp 3200 83
+ 1521 309
= 426 3202
imp 3203 83
all 3204
imp 3205 83
imp 3206 83
all 3207
imp 3208 83
imp 3201 3209
all 3210
spec 548 111 966
spec 3211 5 3212
spec 3189 1 3213
mp 818 3214 966
mp 2116 3169 3215
mp 3119 3216 966
mp 545 3111 3217
mp 815 966 966
intro 3219
intro 3220
mp 817 966 3221
intro 3222
dne 3223
= 215 227
imp 3225 83
all 3226
imp 3227 83
= 215 469
imp 3229 83
all 3230
imp 3231 83
= 470 5
imp 3233 83
all 3234
imp 3235 83
imp 3236 219
imp 3232 3237
imp 107 219
imp 297 3239
all 3240
spec 124 51 966
spec 3241 167 3242
spec 3238 5 3243
= 2 111
imp 3245 83
all 3246
imp 3247 83
imp 96 225
spec 174 0 966
spec 3249 17 3250
spec 96 17 966
mp 3248 3251 3252
mp 3228 3244 3253
mp 3100 3254 966
mp 297 3224 3255
mp 332 966 966
intro 3257
intro 3258
mp 813 3256 3259
intro 3260
dne 3261
mp 332 3218 3262
mp 3100 3263 966
intro 3264
gen 3265
intro 3266
intro 3267
gen 3268
gen 3269
gen 3270
mp 825 3096 3271
intro 3272
+ 126 147
= 3274 427
imp 3275 83
all 3276
imp 3277 83
imp 3278 83
all 3279
imp 3280 83
+ 0 444
= 453 3282
imp 3283 83
all 3284
imp 3285 83
imp 3286 83
all 3287
imp 3288 83
imp 3289 415
spec 440 5 966
spec 3290 17 3291
+ 471 442
= 3293 445
imp 3294 83
all 3295
imp 3296 83
imp 3297 83
all 3298
imp 3299 83
+ 17 562
= 3301 575
imp 3302 83
all 3303
imp 3304 83
imp 3305 83
all 3306
imp 3307 83
imp 651 3308
all 3309
spec 464 5 966
spec 3310 1 3311
spec 462 17 3312
+ 471 444
= 453 3314
imp 3315 83
all 3316
imp 3317 83
imp 3318 83
all 3319
imp 3320 83
imp 321 3321
spec 2053 5 2054
spec 3322 1 3323
mp 344 3324 966
mp 545 3313 3325
subst 3300 1 0 966 3326
mp 3281 3292 3327
intro 3328
mp 789 966 3329
imp 264 190
= 310 0
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
imp 249 3336
imp 3337 83
imp 270 3338
imp 3339 83
imp 3331 3340
imp 3341 83
imp 3342 83
all 3343
imp 781 83
all 3345
imp 3346 83
spec 348 0 966
spec 3347 5 3348
= 111 0
imp 3350 190
= 215 126
imp 3352 83
all 3353
imp 3354 83
+ 444 5
= 3356 0
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
imp 274 3361
imp 3362 83
imp 3355 3363
imp 3364 83
imp 3351 3365
imp 3366 83
imp 3367 190
spec 783 17 966
spec 3368 1 3369
mp 3342 3370 966
= 3293 3282
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
all 3376
imp 3377 83
imp 3378 103
imp 103 3378
imp 3380 83
imp 3379 3381
= 17 126
imp 3350 3383
= 492 126
imp 3385 83
all 3386
imp 3387 83
+ 444 111
= 3389 471
imp 3390 83
all 3391
imp 3392 83
imp 3393 83
imp 3388 3394
imp 3395 83
imp 3355 3396
imp 3397 83
imp 3384 3398
imp 3399 83
+ 728 562
+ 0 565
= 3401 3402
imp 3403 83
all 3404
imp 3405 83
imp 3406 83
all 3407
imp 3408 83
imp 3409 513
imp 513 3409
imp 3411 83
imp 3410 3412
imp 3413 83
imp 3367 3414
imp 3400 3415
= 5 471
imp 692 3417
= 703 728
imp 3419 83
all 3420
imp 3421 83
imp 3422 83
imp 702 3423
imp 3424 83
imp 698 3425
imp 3426 83
imp 3418 3427
imp 3428 83
imp 692 190
= 716 0
imp 3431 83
all 3432
imp 3433 83
imp 3434 83
imp 506 3435
imp 3436 83
imp 698 3437
imp 3438 83
imp 3430 3439
imp 3440 83
+ 1521 729
+ 0 731
= 3442 3443
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
all 3448
imp 3449 83
imp 3450 103
imp 103 3450
imp 3452 83
imp 3451 3453
imp 3454 83
imp 3441 3455
imp 3429 3456
all 3457
= 471 0
= 5 728
imp 3459 3460
= 215 728
imp 3462 83
all 3463
imp 3464 83
= 168 728
imp 3466 83
all 3467
imp 3468 83
+ 731 17
= 3470 1521
imp 3471 83
all 3472
imp 3473 83
imp 3474 83
imp 3469 3475
imp 3476 83
imp 3465 3477
imp 3478 83
imp 3461 3479
imp 3480 83
imp 3459 327
= 7 728
imp 3483 83
all 3484
imp 3485 83
+ 731 5
= 3487 111
imp 3488 83
all 3489
imp 3490 83
imp 3491 83
imp 3486 3492
imp 3493 83
imp 3465 3494
imp 3495 83
imp 3482 3496
imp 3497 83
v n8
+ 3499 1522
+ 126 1524
= 3500 3501
imp 3502 83
all 3503
imp 3504 83
imp 3505 83
all 3506
imp 3507 83
imp 3508 103
imp 103 3508
imp 3510 83
imp 3509 3511
imp 3512 83
imp 3498 3513
imp 3481 3514
all 3515
all 3516
= 728 0
imp 3518 693
= 215 1521
imp 3520 83
all 3521
imp 3522 83
= 168 1521
imp 3524 83
all 3525
imp 3526 83
+ 1524 17
= 3528 126
imp 3529 83
all 3530
imp 3531 83
imp 3532 83
imp 3527 3533
imp 3534 83
imp 3523 3535
imp 3536 83
imp 3519 3537
imp 3538 83
imp 3518 327
= 7 1521
imp 3541 83
all 3542
imp 3543 83
+ 1524 5
= 3545 111
imp 3546 83
all 3547
imp 3548 83
imp 3549 83
imp 3544 3550
imp 3551 83
imp 3523 3552
imp 3553 83
imp 3540 3554
imp 3555 83
* 3499 5
+ 471 3557
* 3499 1
+ 126 3559
= 3558 3560
imp 3561 83
all 3562
imp 3563 83
imp 3564 83
all 3565
imp 3566 83
imp 3567 103
imp 103 3567
imp 3569 83
imp 3568 3570
imp 3571 83
imp 3556 3572
imp 3539 3573
all 3574
all 3575
all 3576
spec 750 17 966
spec 3577 111 3578
spec 3517 0 3579
spec 3458 5 3580
spec 3416 1 3581
mp 764 3582 966
mp 3342 3583 966
mp 3379 966 966
intro 3585
intro 3586
mp 3382 3584 3587
intro 3588
dne 3589
= 309 126
imp 3591 83
all 3592
imp 3593 83
= 444 5
imp 3595 83
all 3596
imp 3597 83
= 3301 3402
imp 3599 83
all 3600
imp 3601 83
imp 3602 83
all 3603
imp 3604 83
imp 3598 3605
spec 594 17 966
spec 3606 111 3607
mp 3594 3608 966
mp 3378 3590 3609
subst 513 1 0 3371 3610
mp 265 966 3611
intro 3612
gen 3613
mp 3344 3349 3614
intro 3615
dne 3616
intro 3617
mp 790 3330 3618
intro 3619
intro 3620
gen 3621
gen 3622
gen 3623
mp 797 3273 3624
intro 3625
= 0 0
imp 265 3627
+ 70 0
= 3629 0
imp 3630 83
all 3631
imp 3632 83
imp 3633 83
imp 297 3634
imp 3635 83
imp 297 3636
imp 3637 83
imp 3628 3638
imp 3639 83
= 753 0
imp 3641 83
all 3642
imp 3643 83
imp 3644 83
imp 636 3645
imp 3646 83
imp 270 3647
imp 3648 83
imp 266 3649
imp 3650 83
imp 3342 103
imp 3651 3652
imp 3350 265
+ 444 17
= 3655 0
imp 3656 83
all 3657
imp 3658 83
imp 3659 83
imp 3104 3660
imp 3661 83
imp 3355 3662
imp 3663 83
imp 3654 3664
imp 3665 83
imp 3367 103
imp 3666 3667
all 3668
all 3653
all 3670
spec 769 0 966
spec 3671 5 3672
spec 3669 1 3673
spec 3653 0 3674
mp 781 3675 966
refl 0
law 3677
intro 3678
mp 3628 966 3679
mp 297 966 966
* 5 0
+ 3682 0
= 3683 0
spec 3631 0 966
* 17 0
+ 3686 0
= 3687 1
+ 0 0
add0 0
law 3690
+ 1 0
= 3687 3692
mul0 5
law 3694
refl 3683
law 3696
subst 3693 3682 0 3695 3697
subst 3688 3689 0 3691 3698
mp 3684 3685 3699
intro 3700
mp 3633 3681 3701
intro 3702
intro 3703
mp 3637 3680 3704
intro 3705
mp 3640 3676 3706
intro 3707
gen 3708
gen 3709
mp 784 3626 3710
intro 3711
imp 264 83
imp 3388 755
imp 3714 83
= 3655 471
imp 3716 83
all 3717
imp 3718 83
imp 3719 83
imp 3104 3720
imp 3721 83
= 111 17
imp 496 3717
imp 3724 83
imp 3723 83
imp 103 3726
= 470 471
imp 3728 83
all 3729
imp 3730 83
+ 442 111
= 3732 471
imp 3733 83
imp 3731 3734
imp 3735 83
+ 472 1
= 3737 728
imp 3738 83
all 3739
imp 3740 83
* 471 17
+ 3742 126
= 3743 728
imp 3744 83
imp 3741 3745
imp 3746 83
+ 562 1
= 3748 728
imp 3749 83
imp 3486 3750
imp 3751 83
= 126 1
imp 3753 83
imp 37 3754
imp 3755 83
imp 3752 3756
imp 3747 3757
s 728
+ 3759 1
= 3760 1521
imp 3761 83
all 3762
imp 3763 83
* 728 111
+ 3765 471
= 3766 1521
imp 3767 83
imp 3764 3768
imp 3769 83
+ 729 1
= 3771 1521
imp 3772 83
imp 3544 3773
imp 3774 83
= 471 1
imp 3776 83
imp 512 3777
imp 3778 83
imp 3775 3779
imp 3770 3780
all 3781
= 492 3499
imp 3783 83
all 3784
imp 3785 83
* 1521 126
+ 3787 17
= 3788 3499
imp 3789 83
imp 3786 3790
imp 3791 83
= 7 3499
imp 3793 83
all 3794
imp 3795 83
+ 1522 1
= 3797 3499
imp 3798 83
imp 3796 3799
imp 3800 83
= 126 5
imp 3802 514
imp 3803 83
imp 3801 3804
imp 3792 3805
all 3806
all 3807
v n9
= 492 3809
imp 3810 83
all 3811
imp 3812 83
* 3499 111
+ 3814 17
= 3815 3809
imp 3816 83
imp 3813 3817
imp 3818 83
= 7 3809
imp 3820 83
all 3821
imp 3822 83
+ 3557 1
= 3824 3809
imp 3825 83
imp 3823 3826
imp 3827 83
imp 3828 516
imp 3819 3829
all 3830
all 3831
all 3832
v n10
= 498 3834
imp 3835 83
imp 496 3836
imp 3837 83
= 507 3834
imp 3839 83
imp 506 3840
imp 3841 83
imp 3842 516
imp 3838 3843
all 3844
all 3845
all 3846
all 3847
spec 523 471 966
spec 3848 126 3849
spec 3833 5 3850
spec 3808 111 3851
spec 3782 1 3852
spec 3758 17 3853
mp 3736 3854 966
mp 3725 3855 966
mp 3723 966 966
intro 3857
intro 3858
mp 3727 3856 3859
intro 3860
dne 3861
intro 3862
mp 496 966 966
mp 3716 3864 966
intro 3865
mp 3725 3863 3866
mp 3723 966 3867
intro 3868
gen 3869
mp 3718 966 3870
intro 3871
dne 3872
intro 3873
mp 3719 966 966
intro 3875
intro 3876
mp 3721 966 3877
intro 3878
dne 3879
mp 3719 3874 3880
intro 3881
mp 3104 966 966
intro 3883
intro 3884
mp 3721 966 3885
intro 3886
dne 3887
mp 3104 3882 3888
intro 3889
= 5 126
imp 3350 3891
imp 3355 3722
imp 3893 83
imp 3892 3894
mp 3893 966 966
intro 3896
intro 3897
mp 3895 966 3898
intro 3899
dne 3900
= 0 111
imp 3902 83
= 2 126
imp 3904 83
all 3905
imp 3906 83
imp 3012 219
imp 96 3908
spec 209 0 966
spec 3909 111 3910
spec 96 111 966
mp 3907 3911 3912
subst 190 0 111 966 3678
mp 3350 966 3914
intro 3915
mp 3903 3913 3916
mp 3355 3901 3917
mp 3722 3890 3918
intro 3919
mp 3388 966 966
mp 754 3921 966
intro 3922
mp 3715 3920 3923
mp 37 966 3924
intro 3925
gen 3926
mp 756 966 3927
intro 3928
dne 3929
intro 3930
mp 757 966 966
intro 3932
intro 3933
mp 759 966 3934
intro 3935
dne 3936
mp 757 3931 3937
intro 3938
mp 636 966 966
intro 3940
intro 3941
mp 759 966 3942
intro 3943
dne 3944
mp 636 3939 3945
intro 3946
mp 761 966 966
intro 3948
intro 3949
mp 763 966 3950
intro 3951
dne 3952
= 0 17
imp 3954 83
spec 3909 17 3910
mp 3248 3956 3252
subst 190 0 17 966 3678
mp 264 966 3958
intro 3959
mp 3955 3957 3960
mp 270 3953 3961
mp 760 3947 3962
mp 103 966 3963
intro 3964
mp 308 966 966
intro 3966
intro 3967
mp 320 966 3968
intro 3969
dne 3970
mp 264 3971 966
subst 355 1 111 3972 2347
mp 752 966 966
intro 3974
intro 3975
mp 763 966 3976
intro 3977
dne 3978
mp 264 3979 966
subst 513 111 1 3973 3980
mp 103 966 3981
intro 3982
mp 3713 3965 3983
intro 3984
dne 3985
intro 3986
intro 3987
gen 3988
gen 3989
gen 3990
gen 3991
mp 770 3712 3992
intro 3993
imp 692 83
+ 126 1522
+ 17 1524
= 3996 3997
imp 3998 83
all 3999
imp 4000 83
imp 4001 83
all 4002
imp 4003 83
= 492 728
imp 4005 83
all 4006
imp 4007 83
imp 3486 513
imp 4008 4009
imp 4004 4010
+ 111 3557
+ 17 3559
= 4012 4013
imp 4014 83
all 4015
imp 4016 83
imp 4017 83
all 4018
imp 4019 83
imp 3544 103
imp 3527 4021
imp 4020 4022
all 4023
spec 641 126 966
spec 4024 5 4025
spec 4011 1 4026
= 730 3147
imp 4028 83
all 4029
imp 4030 83
imp 4031 83
all 4032
imp 4033 83
+ 471 731
= 3146 4035
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
all 4040
imp 4041 83
+ 728 1524
= 3996 4043
imp 4044 83
all 4045
imp 4046 83
imp 4047 83
all 4048
imp 4049 83
= 1763 3997
imp 4051 83
all 4052
imp 4053 83
imp 4054 83
all 4055
imp 4056 83
imp 4057 4004
imp 4050 4058
+ 111 3559
= 3558 4060
imp 4061 83
all 4062
imp 4063 83
imp 4064 83
all 4065
imp 4066 83
= 3558 4013
imp 4068 83
all 4069
imp 4070 83
imp 4071 83
all 4072
imp 4073 83
imp 4020 4074
imp 4067 4075
all 4076
* 3809 5
+ 126 4078
* 3809 1
+ 111 4080
= 4079 4081
imp 4082 83
all 4083
imp 4084 83
imp 4085 83
all 4086
imp 4087 83
+ 111 4078
+ 17 4080
= 4089 4090
imp 4091 83
all 4092
imp 4093 83
imp 4094 83
all 4095
imp 4096 83
= 4079 4090
imp 4098 83
all 4099
imp 4100 83
imp 4101 83
all 4102
imp 4103 83
imp 4097 4104
imp 4088 4105
all 4106
all 4107
spec 663 126 966
spec 4108 5 4109
spec 4077 111 4110
spec 4059 1 4111
imp 3459 2031
= 3487 471
imp 4114 83
all 4115
imp 4116 83
imp 4117 83
imp 3486 4118
imp 4119 83
imp 3465 4120
imp 4121 83
imp 4113 4122
imp 4123 83
+ 17 1522
= 4125 4043
imp 4126 83
all 4127
imp 4128 83
imp 4129 83
all 4130
imp 4131 83
imp 4124 4132
spec 3211 126 3212
spec 4133 5 4134
mp 714 4135 966
mp 4042 4112 4136
+ 471 1522
= 4138 3997
imp 4139 83
all 4140
imp 4141 83
imp 4142 83
all 4143
imp 4144 83
imp 4145 4057
imp 1771 4146
+ 1521 3557
= 4148 4060
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
all 4153
imp 4154 83
= 4148 4013
imp 4156 83
all 4157
imp 4158 83
imp 4159 83
all 4160
imp 4161 83
imp 4020 4162
imp 4155 4163
all 4164
spec 4108 111 4109
spec 4165 17 4166
spec 4147 1 4167
mp 739 4168 966
+ 17 729
= 4170 732
imp 4171 83
all 4172
imp 4173 83
imp 4174 83
all 4175
imp 4176 83
+ 111 1522
= 4178 3997
imp 4179 83
all 4180
imp 4181 83
imp 4182 83
all 4183
imp 4184 83
+ 111 1524
= 4125 4186
imp 4187 83
all 4188
imp 4189 83
imp 4190 83
all 4191
imp 4192 83
imp 4185 4193
+ 17 3557
= 4195 4060
imp 4196 83
all 4197
imp 4198 83
imp 4199 83
all 4200
imp 4201 83
imp 4020 4202
all 4203
spec 464 126 966
spec 4204 1 4205
spec 4194 17 4206
imp 3459 307
= 3487 126
imp 4209 83
all 4210
imp 4211 83
imp 4212 83
imp 3486 4213
imp 4214 83
imp 3465 4215
imp 4216 83
imp 4208 4217
imp 4218 83
= 4125 1764
imp 4220 83
all 4221
imp 4222 83
imp 4223 83
all 4224
imp 4225 83
imp 4219 4226
spec 2053 126 2054
spec 4227 1 4228
mp 727 4229 966
mp 4177 4207 4230
mp 3161 4169 4231
mp 4034 4137 4232
mp 3154 4027 4233
mp 711 966 966
intro 4235
intro 4236
mp 713 966 4237
intro 4238
dne 4239
= 0 126
imp 4241 83
= 2 471
imp 4243 83
all 4244
imp 4245 83
spec 3909 126 3910
spec 96 126 966
mp 4246 4247 4248
subst 190 0 126 966 3678
mp 692 966 4250
intro 4251
mp 4242 4249 4252
mp 698 4240 4253
mp 702 966 966
intro 4255
intro 4256
mp 709 4254 4257
intro 4258
dne 4259
mp 702 4234 4260
mp 724 966 966
intro 4262
intro 4263
mp 726 966 4264
intro 4265
dne 4266
mp 698 4267 4253
mp 506 966 966
intro 4269
intro 4270
mp 722 4268 4271
intro 4272
dne 4273
mp 506 4261 4274
mp 103 966 4275
intro 4276
mp 715 966 966
intro 4278
intro 4279
mp 726 966 4280
intro 4281
dne 4282
mp 692 4283 966
subst 355 1 17 4284 2347
+ 471 675
+ 126 48
= 4286 4287
imp 4288 83
all 4289
imp 4290 83
imp 4291 83
all 4292
imp 4293 83
imp 4294 3723
imp 3723 4294
imp 4296 83
imp 4295 4297
+ 728 675
= 4299 677
imp 4300 83
all 4301
imp 4302 83
imp 4303 83
all 4304
imp 4305 83
imp 4306 3753
imp 3753 4306
imp 4308 83
imp 4307 4309
imp 4310 83
spec 690 111 966
spec 4311 17 4312
mp 4295 966 966
intro 4314
intro 4315
mp 4298 4313 4316
intro 4317
dne 4318
+ 728 69
+ 471 70
= 4320 4321
imp 4322 83
all 4323
imp 4324 83
imp 4325 83
all 4326
imp 4327 83
subst 4328 126 0 966 966
mp 4294 4319 4329
subst 3753 17 1 4285 4330
mp 694 966 966
intro 4332
intro 4333
mp 713 966 4334
intro 4335
dne 4336
mp 692 4337 966
subst 513 111 1 4331 4338
mp 103 966 4339
intro 4340
mp 3995 4277 4341
intro 4342
dne 4343
intro 4344
mp 740 966 4345
= 3146 732
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
= 730 3138
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
= 1763 3501
imp 4361 83
all 4362
imp 4363 83
imp 4364 83
all 4365
imp 4366 83
imp 4004 4057
imp 4367 4368
spec 4165 5 4166
spec 4369 17 4370
= 4125 3501
imp 4372 83
all 4373
imp 4374 83
imp 4375 83
all 4376
imp 4377 83
imp 4004 4378
spec 4204 5 4205
spec 4379 111 4380
mp 4042 4381 4136
mp 4360 4371 4382
subst 327 5 1 966 2371
subst 4226 1 5 4384 4230
mp 4353 4383 4385
intro 4386
mp 741 4346 4387
intro 4388
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
gen 4394
gen 4395
mp 751 3994 4396
intro 4397
* 0 17
+ 126 4399
= 4400 1
= 676 1
add0 17
law 4403
= 676 112
spec 49 1 966
refl 677
law 4407
subst 4405 48 0 4406 4408
subst 4402 2615 17 4404 4409
subst 4401 677 17 4410 966
= 1 4400
+ 111 0
add0 111
law 4414
= 4400 127
spec 49 5 966
refl 676
law 4418
subst 4416 675 0 4417 4419
subst 4401 4413 111 4415 4420
subst 4412 676 111 4421 4419
subst 3753 676 17 4411 4422
mp 3723 966 4423
intro 4424
gen 4425
mp 680 966 4426
intro 4427
dne 4428
mp 37 966 4429
intro 4430
gen 4431
mp 683 966 4432
intro 4433
dne 4434
intro 4435
mp 685 966 4436
+ 126 675
= 4438 677
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
all 4443
imp 4444 83
+ 17 675
= 4446 677
imp 4447 83
all 4448
imp 4449 83
imp 4450 83
all 4451
imp 4452 83
spec 673 0 966
spec 4453 5 4454
subst 4445 5 1 966 4455
intro 4456
mp 686 4437 4457
intro 4458
gen 4459
gen 4460
mp 691 4398 4461
intro 4462
+ 5 3686
+ 5 70
= 4464 4465
imp 4466 83
all 4467
imp 4468 83
spec 670 0 966
+ 1 3682
= 4471 4471
spec 4467 0 966
refl 4471
law 4474
mp 4472 4473 4475
intro 4476
mp 4469 4470 4477
intro 4478
gen 4479
gen 4480
mp 674 4463 4481
intro 4482
= 4138 3501
imp 4484 83
all 4485
imp 4486 83
imp 4487 83
all 4488
+ 471 3559
= 4148 4490
imp 4491 83
all 4492
imp 4493 83
imp 4494 83
all 4495
imp 4496 83
+ 3499 4078
+ 728 4080
= 4498 4499
imp 4500 83
all 4501
imp 4502 83
imp 4503 83
all 4504
imp 4505 83
* 3499 132
+ 1521 4507
= 4508 4490
imp 4509 83
all 4510
imp 4511 83
spec 4504 134 966
* 1521 134
+ 728 4514
* 1521 25
+ 126 4516
= 4515 4517
spec 4510 25 966
= 4508 1
+ 1787 1522
* 3499 126
+ 1521 4522
* 3499 17
+ 4523 4524
= 4525 1
* 1521 17
+ 471 4527
+ 4528 1522
+ 728 3814
+ 4530 4524
= 4531 1
+ 4138 4527
+ 728 4524
+ 4534 3814
= 4535 1
+ 3501 4527
+ 3558 3814
= 4538 1
* 1 1521
+ 1628 126
+ 4540 4541
* 3499 134
+ 471 4543
= 1 4544
= 4544 1
+ 4540 1628
+ 126 4547
* 5 3499
* 111 3499
+ 4549 4550
+ 471 4551
= 4552 1
+ 126 1628
+ 4540 4554
+ 471 4550
+ 4549 4556
+ 4549 1
= 4557 4558
spec 1671 1628 1672
refl 4555
law 4561
subst 4559 4554 4541 4560 4562
+ 471 4558
+ 4549 1669
= 4564 4565
+ 728 8
+ 728 1
+ 5 4568
= 4567 4569
all 4570
spec 34 126 966
spec 4571 4540 4572
spec 4566 1628 4573
subst 4553 4555 4542 4563 4574
= 4544 1669
= 4543 1
* 1521 42
* 3499 623
= 4579 1
+ 1524 4527
+ 3557 3814
= 4582 1
+ 4540 4527
+ 4549 3814
= 4585 4558
* 1 3499
= 3559 4587
spec 66 1521 966
spec 4588 17 4589
refl 4584
law 4591
subst 4586 4527 1628 4590 4592
+ 1 3814
= 4582 4594
spec 4588 1 4589
refl 4581
law 4597
subst 4595 1524 4540 4596 4598
subst 4583 4584 4547 4593 4599
* 3499 8
+ 3557 3559
= 4601 4602
* 3809 8
+ 4078 4080
= 4604 4605
all 4606
spec 74 1521 966
spec 4607 1 4608
spec 4603 17 4609
subst 4580 4581 4547 4600 4610
= 4543 3559
= 112 1638
spec 15 17 966
spec 4613 1 4614
refl 4516
law 4616
subst 4612 25 42 4615 4617
subst 4577 4578 4547 4611 4618
refl 4517
law 4620
subst 4576 4516 4547 4619 4621
subst 4546 4548 4542 4575 4622
subst 4545 4517 4542 4623 4621
+ 4540 126
+ 4625 1628
+ 4549 471
+ 4627 4550
= 4628 1
+ 4627 1
= 4630 4565
* 17 3809
+ 4632 5
+ 4633 1
+ 4632 8
= 4634 4635
all 4636
spec 23 4540 966
spec 4637 126 4638
spec 4631 1628 4639
subst 4629 4555 4542 4563 4640
+ 4625 4527
+ 4627 3814
= 4643 4630
refl 4642
law 4645
subst 4644 4527 1628 4590 4646
= 4538 4594
= 3558 1
+ 126 4540
spec 1671 4540 1672
= 3558 1669
refl 3501
law 4653
subst 4652 1524 4540 4596 4654
subst 4649 4650 4625 4651 4655
refl 4537
law 4657
subst 4648 3501 4625 4656 4658
subst 4539 4642 4626 4647 4659
subst 4539 4626 4542 4641 4660
subst 4539 4542 4517 4624 4661
= 4535 4594
refl 4533
law 4664
subst 4663 4138 3501 966 4665
subst 4536 4537 4517 4662 4666
* 5 1521
+ 1628 471
+ 4668 4669
= 1 4535
+ 4668 471
+ 4672 1628
* 17 3499
+ 4674 728
+ 4675 4550
= 4676 1
+ 471 1628
+ 4668 4678
+ 728 4550
+ 4674 4680
+ 4674 1
= 4681 4682
+ 1 728
= 4568 4684
spec 15 471 966
spec 4685 1628 4686
refl 4679
law 4688
subst 4683 4678 4669 4687 4689
+ 4675 1
+ 4674 4568
= 4691 4692
* 111 3809
+ 4694 5
+ 4695 1
+ 4694 8
= 4696 4697
all 4698
spec 23 4668 966
spec 4699 471 4700
spec 4693 1628 4701
subst 4677 4679 4670 4690 4702
+ 4672 4527
+ 4675 3814
= 4705 4691
refl 4704
law 4707
subst 4706 4527 1628 4590 4708
= 4534 1
+ 471 4668
spec 4685 4668 4686
= 4534 4568
spec 4588 5 4589
refl 4138
law 4715
subst 4713 1522 4668 4714 4716
subst 4710 4711 4672 4712 4717
subst 4663 4138 4672 4718 4665
subst 4536 4704 4673 4709 4719
subst 4536 4673 4670 4703 4720
subst 4671 4533 4670 4721 4665
+ 4669 4668
+ 4550 728
+ 4724 4674
= 4725 1
+ 1628 4672
+ 4550 4682
+ 4550 1
+ 4674 4729
= 4728 4730
* 126 3809
+ 4732 8
+ 4732 1
+ 5 4734
= 4733 4735
all 4736
spec 34 1628 966
spec 4737 4668 4738
spec 4731 471 4739
+ 1628 4711
+ 728 4674
+ 4550 4742
= 4743 4729
refl 4741
law 4745
subst 4744 4711 4672 4712 4746
+ 4724 1
+ 4550 4568
= 4748 4749
+ 4732 5
+ 4751 1
= 4752 4733
all 4753
spec 23 1628 966
spec 4754 471 4755
spec 4750 4668 4756
subst 4726 4741 4727 4747 4757
subst 4726 4727 4670 4740 4758
+ 4669 1522
+ 4724 4524
= 4761 4748
refl 4760
law 4763
subst 4762 1522 4668 4714 4764
+ 1 4524
= 4531 4766
= 4530 1
= 4530 4568
refl 4528
law 4770
subst 4769 4527 1628 4590 4771
subst 4768 4678 4669 4687 4772
refl 4529
law 4774
subst 4767 4528 4669 4773 4775
subst 4532 4760 4723 4765 4776
subst 4532 4723 4670 4759 4777
subst 4532 4670 4533 4722 4778
subst 4532 4533 4517 4667 4779
= 4525 4766
refl 4521
law 4782
subst 4781 1787 4528 966 4783
subst 4526 4529 4517 4780 4784
+ 1680 728
+ 4668 4786
= 1 4525
+ 4786 4668
* 126 3499
+ 4790 1521
+ 4791 4674
= 4792 1
+ 4668 728
+ 1680 4794
+ 4790 4682
+ 4790 1
+ 4674 4797
= 4796 4798
* 471 3809
+ 4800 8
+ 4800 1
+ 5 4802
= 4801 4803
all 4804
spec 34 1680 966
spec 4805 4668 4806
spec 4799 728 4807
+ 728 4668
+ 1680 4809
+ 1521 4674
+ 4790 4811
= 4812 4797
+ 1521 1
+ 1 1521
= 4814 4815
spec 15 728 966
spec 4816 4668 4817
refl 4810
law 4819
subst 4813 4809 4794 4818 4820
+ 4791 1
+ 4790 4814
= 4822 4823
+ 4800 5
+ 4825 1
= 4826 4801
all 4827
spec 23 1680 966
spec 4828 728 4829
spec 4824 4668 4830
subst 4793 4810 4795 4821 4831
subst 4793 4795 4787 4808 4832
+ 4786 1522
+ 4791 4524
= 4835 4822
refl 4834
law 4837
subst 4836 1522 4668 4714 4838
= 4523 1
+ 728 1680
spec 4816 1680 4817
= 4523 4814
spec 4588 111 4589
refl 1787
law 4845
subst 4843 1786 1680 4844 4846
subst 4840 4841 4786 4842 4847
subst 4781 1787 4786 4848 4783
subst 4526 4834 4789 4839 4849
subst 4526 4789 4787 4833 4850
subst 4788 4521 4787 4851 4783
+ 4668 1680
+ 728 4853
+ 4674 4790
+ 1521 4855
= 4856 1
+ 4668 4841
+ 1521 4790
+ 4674 4859
= 4860 4682
refl 4858
law 4862
subst 4861 4841 4786 4842 4863
+ 1521 4682
+ 4674 4814
= 4865 4866
+ 3499 8
+ 3499 1
+ 5 4869
= 4868 4870
all 4871
spec 34 728 966
spec 4872 4668 4873
spec 4867 1680 4874
subst 4857 4858 4787 4864 4875
= 4508 4814
= 4507 1
* 1521 623
* 3499 561
= 4880 1
+ 1522 1786
+ 4524 4522
= 4883 1
+ 4668 1786
+ 4674 4522
= 4886 4682
refl 4885
law 4888
subst 4887 1786 1680 4844 4889
+ 1 4522
= 4883 4891
refl 4882
law 4893
subst 4892 1522 4668 4714 4894
subst 4884 4885 4853 4890 4895
* 3499 25
+ 4524 3559
= 4897 4898
spec 4607 5 4608
spec 4899 111 4900
subst 4881 4882 4853 4896 4901
= 4507 3559
spec 1579 5 1580
refl 4514
law 4905
subst 4903 134 623 4904 4906
subst 4878 4879 4853 4902 4907
refl 4515
law 4909
subst 4877 4514 4853 4908 4910
subst 4520 4854 4787 4876 4911
subst 4520 4787 4521 4852 4912
subst 4520 4521 4517 4785 4913
mp 4518 4519 4914
intro 4915
mp 4512 4513 4916
intro 4917
mp 4506 966 4918
intro 4919
gen 4920
mp 4486 966 4921
intro 4922
dne 4923
mp 4497 966 4924
intro 4925
gen 4926
mp 4489 966 4927
intro 4928
dne 4929
mp 4367 966 4930
intro 4931
gen 4932
mp 578 966 4933
intro 4934
dne 4935
mp 4360 966 4936
intro 4937
gen 4938
mp 581 966 4939
intro 4940
dne 4941
intro 4942
intro 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 664 4483 4948
intro 4949
= 8 111
imp 4951 83
all 4952
imp 4953 83
imp 4954 513
imp 120 4955
spec 213 5 966
spec 4956 1 4957
+ 5 126
= 492 4959
imp 4960 83
all 4961
imp 4962 83
imp 4963 120
imp 658 4964
+ 5 471
= 168 4966
imp 4967 83
all 4968
imp 4969 83
imp 4970 107
imp 3154 4971
all 4972
spec 631 17 966
spec 4973 5 4974
spec 4965 1 4975
mp 452 4976 966
= 112 623
imp 4978 83
all 4979
imp 4980 83
= 127 5
imp 4982 83
all 4983
imp 4984 83
imp 4985 2791
imp 3388 4986
= 470 17
imp 4988 83
all 4989
imp 4990 83
imp 107 3236
imp 4991 4992
all 4993
spec 124 6 966
spec 4994 17 4995
spec 4987 42 4996
mp 636 4997 966
spec 4979 1 966
mp 2607 4999 4615
intro 5000
mp 4981 4998 5001
mp 627 4977 5002
mp 107 4958 5003
= 7 564
imp 5005 83
all 5006
imp 5007 83
= 168 4959
imp 5009 83
all 5010
imp 5011 83
imp 5012 107
imp 651 5013
spec 4973 1 4974
spec 5014 5 5015
+ 126 565
= 3301 5017
imp 5018 83
all 5019
imp 5020 83
imp 5021 83
all 5022
imp 5023 83
imp 658 5024
= 4170 3138
imp 5026 83
all 5027
imp 5028 83
imp 5029 83
all 5030
imp 5031 83
imp 3154 5032
all 5033
spec 464 17 966
spec 5034 5 5035
spec 5025 1 5036
mp 452 5037 966
mp 461 5016 5038
= 112 564
imp 5040 83
all 5041
imp 5042 83
imp 4985 185
imp 3104 5044
+ 5 17
imp 107 2791
imp 3100 5047
all 5048
spec 124 192 966
spec 5049 17 5050
spec 5045 5046 5051
mp 249 5052 966
= 18 5046
spec 5041 5 966
spec 4613 5 4614
mp 5054 5055 5056
intro 5057
mp 5043 5053 5058
mp 5008 5039 5059
mp 203 5004 5060
intro 5061
intro 5062
intro 5063
gen 5064
gen 5065
gen 5066
mp 642 4950 5067
intro 5068
= 168 17
imp 5070 83
all 5071
imp 5072 83
spec 180 5 966
+ 623 1
= 5075 17
imp 5076 83
all 5077
imp 5078 83
= 492 561
imp 5080 83
all 5081
imp 5082 83
+ 561 1
= 5084 5
imp 5085 83
all 5086
imp 5087 83
imp 5088 2791
imp 5083 5089
spec 4994 42 4995
spec 5090 5 5091
mp 627 5092 966
imp 185 5088
imp 651 5094
+ 17 471
+ 5096 1
= 5097 5
imp 5098 83
all 5099
imp 5100 83
imp 185 5101
imp 3154 5102
all 5103
spec 621 17 966
spec 5104 1 5105
spec 5095 5 5106
mp 461 5107 5038
imp 120 83
imp 5109 249
spec 467 5 966
spec 5110 1 5111
mp 199 5112 966
mp 332 5108 5113
mp 5079 5093 5114
mp 5073 5074 5115
intro 5116
dne 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
mp 632 5069 5123
intro 5124
= 25 167
imp 5126 83
all 5127
imp 5128 83
= 112 227
imp 5130 83
all 5131
imp 5132 83
imp 2791 120
imp 5133 5134
= 127 17
imp 5136 83
all 5137
imp 5138 83
imp 107 4985
imp 5139 5140
all 5141
spec 124 5 966
spec 5142 6 5143
spec 5135 1 5144
spec 101 5 966
mp 5129 5145 5146
mp 185 5147 966
= 1585 17
imp 5149 83
all 5150
imp 5151 83
= 158 17
imp 5153 83
all 5154
imp 5155 83
= 1585 134
imp 5157 83
all 5158
imp 5159 83
+ 126 471
+ 5161 1
= 5162 132
imp 5163 83
all 5164
imp 5165 83
= 133 5
imp 5167 83
all 5168
imp 5169 83
= 5162 5
imp 5171 83
all 5172
imp 5173 83
imp 5170 5174
imp 5166 5175
+ 471 728
+ 5177 1
= 5178 17
imp 5179 83
all 5180
imp 5181 83
= 5178 5
imp 5183 83
all 5184
imp 5185 83
imp 107 5186
imp 5182 5187
all 5188
spec 124 564 966
spec 5189 25 5190
spec 5176 5 5191
= 112 111
imp 5193 83
all 5194
imp 5195 83
= 127 126
imp 5197 83
all 5198
imp 5199 83
= 1669 5
imp 5201 83
all 5202
imp 5203 83
= 5162 1588
imp 5205 83
all 5206
imp 5207 83
imp 5204 5208
imp 5200 5209
= 1669 471
imp 5211 83
all 5212
imp 5213 83
+ 1267 1
+ 471 5
= 5215 5216
imp 5217 83
all 5218
imp 5219 83
imp 107 5220
imp 5214 5221
all 5222
= 4568 111
imp 5224 83
all 5225
imp 5226 83
+ 728 17
+ 5228 1
= 5229 134
imp 5230 83
all 5231
imp 5232 83
imp 107 5233
imp 5227 5234
all 5235
all 5236
spec 143 17 966
spec 5237 17 5238
spec 5223 111 5239
spec 5210 1 5240
spec 91 17 966
mp 5196 5241 5242
= 565 5
imp 5244 83
all 5245
imp 5246 83
imp 191 5204
imp 5247 5248
spec 559 111 966
spec 5249 1 5250
+ 132 565
= 574 5252
imp 5253 83
all 5254
imp 5255 83
imp 5256 83
all 5257
imp 5258 83
imp 5259 3598
imp 3598 5259
imp 5261 83
imp 5260 5262
+ 1267 731
= 730 5264
imp 5265 83
all 5266
imp 5267 83
imp 5268 83
all 5269
imp 5270 83
imp 5271 5247
imp 5247 5271
imp 5273 83
imp 5272 5274
imp 5275 83
+ 596 1524
= 4178 5277
imp 5278 83
all 5279
imp 5280 83
imp 5281 83
all 5282
imp 5283 83
= 731 5
imp 5285 83
all 5286
imp 5287 83
imp 5284 5288
imp 5288 5284
imp 5290 83
imp 5289 5291
imp 5292 83
all 5293
spec 611 111 966
spec 5294 17 5295
spec 5276 1 5296
mp 5260 966 966
intro 5298
intro 5299
mp 5263 5297 5300
intro 5301
dne 5302
= 1 134
refl 25
law 5305
subst 5304 25 5 966 5306
subst 4034 5 25 5307 966
mp 5259 5303 5308
mp 3598 5251 5309
mp 191 5310 966
mp 4985 5243 5311
mp 5160 5192 5312
= 134 1
imp 5314 5170
spec 109 25 966
spec 5315 5 5316
mp 104 5317 966
mp 5156 5313 5318
intro 5319
= 111 1
imp 5321 83
imp 3236 5322
spec 188 17 966
spec 5323 5 5324
mp 3100 5325 966
= 4413 1
= 4413 112
subst 355 1 0 966 2347
refl 2615
law 5330
subst 5328 0 1 5329 5331
subst 5327 25 5 966 5332
= 1 4413
subst 5334 2615 17 4404 5331
subst 5321 2615 5 5333 5335
mp 37 5326 5336
intro 5337
mp 191 5320 5338
mp 5152 966 5339
intro 5340
gen 5341
mp 106 5148 5342
intro 5343
dne 5344
intro 5345
intro 5346
gen 5347
gen 5348
gen 5349
mp 622 5125 5350
intro 5351
imp 3605 3598
spec 440 17 966
spec 5353 1 5354
+ 596 442
+ 4413 444
= 5356 5357
imp 5358 83
all 5359
imp 5360 83
imp 5361 83
all 5362
imp 5363 83
+ 564 562
+ 2615 565
= 5365 5366
imp 5367 83
all 5368
imp 5369 83
imp 5370 83
all 5371
imp 5372 83
= 643 3402
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
all 5378
imp 5379 83
imp 5373 5380
+ 561 729
+ 564 731
= 5382 5383
imp 5384 83
all 5385
imp 5386 83
imp 5387 83
all 5388
imp 5389 83
imp 5390 3145
all 5391
+ 561 1522
+ 564 1524
= 5393 5394
imp 5395 83
all 5396
imp 5397 83
imp 5398 83
all 5399
imp 5400 83
= 3996 4186
imp 5402 83
all 5403
imp 5404 83
imp 5405 83
all 5406
imp 5407 83
imp 5401 5408
all 5409
all 5410
spec 586 17 966
spec 5411 1 5412
spec 5392 0 5413
spec 5381 5 5414
+ 1308 562
= 5416 644
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
all 5421
imp 5422 83
= 1 2615
refl 2613
law 5425
subst 5424 2613 5 2619 5426
refl 8
law 5428
spec 5025 8 5036
mp 604 5430 966
subst 5024 8 8 5429 5431
subst 5423 5 2613 5427 5432
mp 5364 5415 5433
mp 3289 5355 5434
intro 5435
mp 605 966 5436
= 5356 454
imp 5438 83
all 5439
imp 5440 83
imp 5441 83
all 5442
imp 5443 83
+ 1308 565
= 3301 5445
imp 5446 83
all 5447
imp 5448 83
imp 5449 83
all 5450
imp 5451 83
imp 5423 5452
spec 5034 8 5035
spec 5453 5 5454
+ 126 0
+ 5456 565
= 3301 5457
imp 5458 83
all 5459
imp 5460 83
imp 5461 83
all 5462
imp 5463 83
imp 5380 5373
imp 3145 5390
all 5466
imp 5408 5401
all 5468
all 5469
spec 591 17 966
spec 5470 1 5471
spec 5467 0 5472
spec 5465 5 5473
spec 3606 1 3607
mp 415 5475 966
mp 3289 5474 5476
subst 5464 8 8 5429 5477
subst 5423 2613 5 2619 5478
mp 5444 5455 5479
intro 5480
mp 606 5437 5481
intro 5482
gen 5483
gen 5484
gen 5485
mp 612 5352 5486
intro 5487
= 443 3282
imp 5489 83
all 5490
imp 5491 83
imp 5492 83
all 5493
imp 5494 83
* 111 0
+ 17 5496
= 5497 427
imp 5498 83
all 5499
imp 5500 83
spec 5493 0 966
= 4464 3053
spec 5499 1 966
= 5497 1
= 147 1
+ 0 147
= 1 5507
= 5507 1
+ 0 2733
spec 3 2733 966
= 5507 2
* 1 111
= 309 5513
spec 66 17 966
spec 5514 1 5515
refl 3053
law 5517
subst 5512 70 2733 5516 5518
subst 5509 5510 2733 5511 5519
subst 5508 3053 2733 5520 5518
subst 5506 2733 3053 5521 5516
= 1 147
refl 70
law 5524
subst 5523 70 5 966 5525
subst 513 70 3053 5522 5526
= 5497 25
mul0 17
law 5529
refl 4464
law 5531
subst 5528 3686 0 5530 5532
subst 5505 2613 5 2619 5533
subst 5505 5 3053 5527 5534
mp 5503 5504 5535
intro 5536
mp 5501 5502 5537
intro 5538
mp 5495 966 5539
intro 5540
gen 5541
mp 437 966 5542
intro 5543
dne 5544
intro 5545
gen 5546
gen 5547
mp 595 5488 5548
intro 5549
+ 1703 729
+ 1556 731
= 5551 5552
imp 5553 83
all 5554
imp 5555 83
imp 5556 83
all 5557
imp 5558 83
+ 126 728
+ 5560 1522
+ 5161 1524
= 5561 5562
imp 5563 83
all 5564
imp 5565 83
imp 5566 83
all 5567
imp 5568 83
= 1726 5552
imp 5570 83
all 5571
imp 5572 83
spec 5567 5 966
spec 5571 1 966
= 1726 1
= 1 1597
= 1597 1
subst 5578 1555 1551 1596 1605
subst 5577 566 1551 5579 1604
subst 1800 1551 566 5580 1805
subst 1811 574 575 966 1813
subst 1797 1779 566 5581 5582
= 1 1796
subst 5584 1778 1657 1815 1813
subst 5576 1702 1657 1725 1730
subst 5576 1657 1778 5585 5586
subst 5576 1778 566 5583 5587
mp 567 5575 5588
intro 5589
mp 5573 5574 5590
intro 5591
mp 5569 966 5592
intro 5593
gen 5594
mp 578 966 5595
intro 5596
dne 5597
mp 5559 966 5598
intro 5599
gen 5600
mp 581 966 5601
intro 5602
dne 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
mp 592 5550 5609
intro 5610
subst 5578 1551 1779 1806 5579
subst 5576 566 1779 5612 966
= 1 1726
subst 5614 563 1657 5586 1729
subst 1797 1657 563 5615 1815
subst 1797 563 1779 5613 5616
mp 1780 1795 5617
mp 576 1777 5618
intro 5619
mp 1775 1776 5620
intro 5621
mp 1771 966 5622
intro 5623
gen 5624
mp 569 966 5625
intro 5626
dne 5627
mp 739 966 5628
intro 5629
gen 5630
mp 572 966 5631
intro 5632
dne 5633
intro 5634
gen 5635
gen 5636
gen 5637
gen 5638
mp 587 5611 5639
intro 5640
+ 147 1
= 5642 17
imp 5643 83
all 5644
imp 5645 83
= 112 147
imp 5647 83
all 5648
imp 5649 83
= 127 145
imp 5651 83
all 5652
imp 5653 83
= 146 5
imp 5655 83
all 5656
imp 5657 83
imp 5658 4985
imp 5654 5659
= 1669 17
imp 5661 83
all 5662
imp 5663 83
imp 107 5204
imp 5664 5665
all 5666
spec 124 17 966
spec 5667 70 5668
spec 5660 5 5669
= 127 442
imp 5671 83
all 5672
imp 5673 83
imp 219 5674
spec 555 17 966
spec 5675 1 5676
spec 3909 1 3910
spec 96 1 966
mp 96 5678 5679
subst 190 0 1 966 3678
mp 190 966 5681
intro 5682
mp 3012 5680 5683
mp 219 5677 5684
mp 5650 5670 5685
imp 5506 5658
spec 109 70 966
spec 5687 5 5688
mp 435 5689 966
mp 5646 5686 5690
intro 5691
= 147 309
subst 5693 1 0 966 5525
subst 5506 3686 0 5530 5694
subst 513 70 0 5695 5526
mp 265 966 5696
intro 5697
mp 191 5692 5698
mp 116 966 5699
intro 5700
gen 5701
mp 437 966 5702
intro 5703
dne 5704
intro 5705
intro 5706
gen 5707
gen 5708
mp 560 5641 5709
intro 5710
* 17 51
+ 5712 1
= 5713 69
imp 5714 83
all 5715
imp 5716 83
= 25 5712
imp 5718 83
all 5719
imp 5720 83
* 111 51
= 112 5722
imp 5723 83
all 5724
imp 5725 83
+ 5722 1
= 5727 5
imp 5728 83
all 5729
imp 5730 83
imp 5731 120
imp 5726 5732
* 5 51
spec 5142 5734 5143
spec 5733 59 5735
= 5 5734
imp 513 120
spec 109 5 966
spec 5738 5734 5739
= 1 5712
spec 53 5 966
refl 5734
law 5743
subst 5741 5734 5 5742 5744
mp 5737 5740 5745
mp 5721 5736 5746
= 25 17
imp 5748 83
all 5749
imp 5750 83
= 5727 147
imp 5752 83
all 5753
imp 5754 83
imp 219 5755
imp 5196 5756
= 146 442
imp 5758 83
all 5759
imp 5760 83
imp 107 5761
imp 5200 5762
all 5763
= 1669 111
imp 5765 83
all 5766
imp 5767 83
+ 3742 1
= 5769 147
imp 5770 83
all 5771
imp 5772 83
imp 107 5773
imp 5768 5774
all 5775
all 5776
spec 156 5 966
spec 5777 5 5778
spec 5764 51 5779
spec 5757 1 5780
spec 91 5 966
mp 5751 5781 5782
mp 219 5783 966
mp 5717 5747 5784
intro 5785
gen 5786
gen 5787
mp 556 5711 5788
intro 5789
= 5642 126
imp 5791 83
imp 274 5792
imp 5793 83
imp 5794 83
all 5795
imp 5796 83
imp 270 5797
imp 5798 83
imp 3331 5799
imp 5800 83
imp 5801 83
all 5802
imp 2334 83
imp 249 5804
imp 5805 83
imp 5806 83
all 5807
imp 5808 83
imp 297 5809
imp 5810 83
imp 293 5811
imp 5812 83
imp 5813 83
all 5814
imp 5815 83
spec 305 17 966
spec 5816 5 5817
= 443 3314
imp 5819 83
all 5820
imp 5821 83
imp 5822 83
all 5823
imp 5824 83
spec 5823 1 966
+ 111 3686
= 4465 5827
spec 540 0 966
= 426 1
+ 147 17
= 5831 1
+ 126 5496
= 1 5833
= 5833 1
= 5833 127
refl 5827
law 5837
subst 5836 3686 0 5530 5838
subst 5835 4413 111 4415 5839
subst 5834 5827 111 5840 5838
= 146 471
imp 5842 83
imp 506 5843
imp 5844 83
imp 5845 83
all 5846
imp 5847 83
imp 3355 5848
imp 5849 83
imp 3654 5850
imp 5851 83
imp 3350 2031
= 3356 471
imp 5854 83
all 5855
imp 5856 83
imp 5857 83
imp 274 5858
imp 5859 83
imp 3355 5860
imp 5861 83
imp 5853 5862
imp 5863 83
imp 5864 5791
imp 5852 5865
imp 692 265
= 5769 728
imp 5868 83
imp 3486 5869
imp 5870 83
imp 5871 83
all 5872
imp 5873 83
imp 698 5874
imp 5875 83
imp 5867 5876
imp 5877 83
imp 692 2321
= 716 728
imp 5880 83
all 5881
imp 5882 83
imp 5883 83
imp 506 5884
imp 5885 83
imp 698 5886
imp 5887 83
imp 5879 5888
imp 5889 83
imp 5890 508
imp 5878 5891
all 5892
= 276 1521
imp 5894 83
imp 274 5895
imp 5896 83
imp 5897 83
all 5898
imp 5899 83
imp 270 5900
imp 5901 83
imp 266 5902
imp 5903 83
= 1 728
imp 264 5905
= 310 1521
imp 5907 83
all 5908
imp 5909 83
imp 5910 83
imp 249 5911
imp 5912 83
imp 270 5913
imp 5914 83
imp 5906 5915
imp 5916 83
= 250 728
imp 5917 5918
imp 5904 5919
all 5920
all 5921
spec 536 111 966
spec 5922 17 5923
spec 5893 1 5924
spec 5866 5 5925
mp 5801 5926 966
mp 764 5927 966
subst 5832 111 5827 5841 5928
+ 2733 5
= 1 5831
= 5831 42
refl 333
law 5933
subst 5932 70 2733 5516 5934
subst 5931 333 5930 5935 5934
+ 5 2733
spec 2607 2733 2608
= 426 25
refl 4465
law 5940
subst 5939 70 2733 5516 5941
subst 5830 5937 5930 5938 5942
subst 5830 5930 333 5936 5943
subst 5830 333 5827 5929 5944
mp 5828 5829 5945
intro 5946
mp 542 5826 5947
intro 5948
mp 5825 966 5949
intro 5950
gen 5951
mp 5803 5818 5952
intro 5953
dne 5954
intro 5955
gen 5956
gen 5957
gen 5958
mp 549 5790 5959
intro 5960
imp 3350 264
+ 497 1
= 5963 471
imp 5964 83
imp 506 5965
imp 5966 83
imp 5967 83
all 5968
imp 5969 83
imp 3355 5970
imp 5971 83
imp 5962 5972
imp 5973 83
imp 5864 280
imp 5974 5975
imp 3355 5976
imp 5890 511
imp 5878 5978
imp 698 5979
all 5980
imp 5918 83
imp 249 5982
imp 5983 83
imp 5917 5984
imp 5904 5985
imp 270 5986
all 5987
all 5988
spec 530 111 966
spec 5989 17 5990
spec 5981 5 5991
spec 5977 1 5992
mp 270 5993 3961
mp 287 5994 966
mp 321 5995 966
mp 251 966 966
intro 5997
intro 5998
mp 253 5996 5999
intro 6000
dne 6001
mp 251 966 6002
intro 6003
+ 275 5
= 6005 1
spec 3 1 966
= 6005 13
= 275 1
= 275 2733
refl 69
law 6011
subst 6010 17 0 966 6012
subst 6009 675 0 4417 6013
refl 250
law 6015
subst 6008 69 0 6014 6016
subst 6006 2 1 6007 6017
subst 6006 1 111 3972 6018
mp 251 966 6019
intro 6020
mp 3713 6004 6021
intro 6022
dne 6023
intro 6024
intro 6025
gen 6026
gen 6027
gen 6028
gen 6029
mp 537 5961 6030
intro 6031
mp 284 966 966
intro 6033
intro 6034
mp 286 966 6035
intro 6036
dne 6037
mp 270 6038 966
= 6005 126
imp 6040 83
imp 3104 6041
imp 6042 83
* 471 126
+ 6044 1
= 6045 728
imp 6046 83
imp 3486 6047
imp 6048 83
= 5 17
imp 6050 83
imp 5321 6051
+ 497 5
= 6053 471
imp 6054 83
imp 702 6055
imp 6056 83
+ 6044 17
= 6058 728
imp 6059 83
imp 4008 6060
imp 6061 83
imp 3752 3804
imp 6062 6063
= 470 1521
imp 6065 83
all 6066
imp 6067 83
* 728 471
+ 6069 111
= 6070 1521
imp 6071 83
imp 6068 6072
imp 6073 83
= 471 5
imp 6075 5322
imp 6076 83
imp 3775 6077
imp 6074 6078
all 6079
* 1521 728
+ 6081 17
= 6082 3499
imp 6083 83
imp 3786 6084
imp 6085 83
= 728 5
imp 6087 514
imp 6088 83
imp 3801 6089
imp 6086 6090
all 6091
all 6092
spec 3833 111 3850
spec 6093 5 6094
spec 6080 1 6095
spec 6064 17 6096
mp 6057 6097 966
mp 3725 6098 966
mp 6050 966 966
intro 6100
intro 6101
mp 6052 6099 6102
intro 6103
dne 6104
subst 6049 5 17 6105 966
intro 6106
mp 3725 6107 3866
mp 502 966 6108
intro 6109
gen 6110
mp 3718 966 6111
intro 6112
dne 6113
intro 6114
mp 3719 6115 3880
intro 6116
mp 3104 6117 3888
intro 6118
mp 3355 3901 966
mp 3722 6119 6120
intro 6121
mp 277 966 966
intro 6123
intro 6124
mp 279 966 6125
intro 6126
dne 6127
mp 277 6122 6128
intro 6129
mp 274 966 966
intro 6131
intro 6132
mp 279 966 6133
intro 6134
dne 6135
mp 274 6130 6136
intro 6137
mp 280 6138 966
mp 6043 966 6139
intro 6140
gen 6141
mp 282 6039 6142
intro 6143
dne 6144
intro 6145
intro 6146
intro 6147
gen 6148
gen 6149
gen 6150
gen 6151
mp 531 6032 6152
intro 6153
= 471 192
imp 6155 83
all 6156
spec 220 126 966
spec 3238 126 3243
mp 3228 6159 3253
intro 3864
intro 6161
mp 501 966 6162
intro 6163
dne 6164
mp 496 6160 6165
mp 698 6158 6166
= 126 17
imp 512 83
imp 6168 6169
imp 6170 83
= 470 6
imp 6172 83
all 6173
imp 6174 83
* 192 126
+ 6176 111
= 6177 728
imp 6178 83
imp 6175 6179
imp 6180 83
* 192 17
+ 6182 5
= 6183 728
imp 6184 83
imp 172 6185
imp 6186 83
= 112 471
imp 6188 83
all 6189
imp 6190 83
= 4568 5
imp 6192 83
all 6193
imp 6194 83
= 8 728
imp 6196 83
all 6197
imp 6198 83
imp 6199 3776
imp 6195 6200
spec 213 126 966
spec 6201 17 6202
= 492 167
imp 6204 83
all 6205
imp 6206 83
* 6 111
+ 6208 17
= 6209 1521
+ 58 126
= 6211 1521
= 8 126
imp 6213 83
all 6214
imp 6215 83
imp 6212 6216
imp 6210 6217
imp 6207 6218
= 470 227
imp 6220 83
all 6221
imp 6222 83
* 167 5
+ 6224 111
= 6225 3499
* 167 1
+ 6227 471
= 6228 3499
imp 6229 203
imp 6226 6230
imp 6223 6231
all 6232
= 3737 469
imp 6234 83
all 6235
imp 6236 83
* 227 5
+ 6238 126
= 6239 3809
+ 232 17
= 6241 3809
imp 6242 203
imp 6240 6243
imp 6237 6244
all 6245
all 6246
= 478 3834
= 481 3834
imp 6249 203
imp 6248 6250
imp 476 6251
all 6252
all 6253
all 6254
v n11
= 478 6256
= 481 6256
imp 6258 203
imp 6257 6259
imp 476 6260
all 6261
all 6262
all 6263
all 6264
spec 490 728 966
spec 6265 1 6266
spec 6255 5 6267
spec 6247 111 6268
spec 6233 17 6269
spec 6219 126 6270
mp 172 6271 966
mp 6184 6272 966
mp 6178 6273 966
mp 5768 6203 6274
= 3737 167
imp 6276 83
all 6277
imp 6278 83
* 6 471
+ 6280 126
= 6281 1521
+ 58 17
= 6283 1521
imp 6284 6199
imp 6282 6285
imp 6279 6286
= 3760 227
imp 6288 83
all 6289
imp 6290 83
+ 6224 471
= 6292 3499
+ 6227 111
= 6294 3499
imp 6295 203
imp 6293 6296
imp 6291 6297
all 6298
s 1521
+ 6300 1
= 6301 469
imp 6302 83
all 6303
imp 6304 83
+ 6238 728
= 6306 3809
imp 6307 6243
imp 6305 6308
all 6309
all 6310
spec 6255 111 6267
spec 6311 5 6312
spec 6299 126 6313
spec 6287 17 6314
mp 6175 6315 966
mp 6178 6316 966
mp 6184 6317 966
mp 6191 6275 6318
mp 6168 966 6319
+ 6176 5
= 6177 6321
= 1578 42
imp 6323 6168
= 1670 13
imp 6325 6075
all 6326
spec 46 111 966
spec 6327 5 6328
spec 6324 6176 6329
= 6281 1
= 1521 1
= 6209 6283
refl 126
law 6334
subst 2321 126 17 6319 6335
refl 6183
law 6337
subst 6333 17 126 6336 6338
= 1 6209
subst 6340 6183 728 966 6338
subst 6332 6183 6321 6339 6341
subst 6331 728 6321 6342 966
mp 6322 6330 6343
mp 512 6320 6344
intro 6345
intro 6346
mp 6184 966 966
intro 6348
intro 6349
mp 6186 966 6350
intro 6351
dne 6352
mp 6184 6347 6353
intro 6354
mp 172 966 966
intro 6356
intro 6357
mp 6186 966 6358
intro 6359
dne 6360
mp 172 6355 6361
intro 6362
+ 5513 17
= 6364 1521
imp 6365 83
imp 2791 6366
imp 6367 83
subst 6368 471 192 966 966
mp 6187 6363 6369
intro 6370
mp 6178 966 966
intro 6372
intro 6373
mp 6180 966 6374
intro 6375
dne 6376
mp 6178 6371 6377
intro 6378
mp 6175 966 966
intro 6380
intro 6381
mp 6180 966 6382
intro 6383
dne 6384
mp 6175 6379 6385
intro 6386
= 3737 5
imp 6388 83
all 6389
imp 6390 83
+ 1550 126
= 6392 1521
imp 6393 83
imp 6391 6394
imp 6395 83
subst 6396 471 192 966 966
mp 6181 6387 6397
mp 6171 966 6398
intro 6399
gen 6400
mp 6157 6167 6401
intro 6402
dne 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
mp 524 6154 6412
intro 6413
* 472 17
+ 6415 126
s 6416
+ 6417 1
= 6418 6416
imp 6419 83
all 6420
imp 6421 83
spec 180 478 966
* 472 5
+ 6424 111
+ 6425 1
= 6426 6416
imp 6427 83
all 6428
imp 6429 83
= 6418 6425
imp 6431 83
all 6432
imp 6433 83
* 3759 111
+ 6435 471
s 6436
+ 6437 1
* 3759 17
+ 6439 126
= 6438 6440
imp 6441 83
all 6442
imp 6443 83
+ 6440 1
= 6445 5
imp 6446 83
all 6447
imp 6448 83
= 6438 5
imp 6450 83
all 6451
imp 6452 83
imp 6449 6453
imp 6444 6454
* 6300 126
+ 6456 728
s 6457
+ 6458 1
= 6459 17
imp 6460 83
all 6461
imp 6462 83
= 6459 5
imp 6464 83
all 6465
imp 6466 83
imp 107 6467
imp 6463 6468
all 6469
s 478
spec 124 6471 966
spec 6470 481 6472
spec 6455 478 6473
+ 6415 472
+ 6475 1
= 6476 6425
imp 6477 83
all 6478
imp 6479 83
= 6418 6475
imp 6481 83
all 6482
imp 6483 83
+ 6435 3759
= 6438 6485
imp 6486 83
all 6487
imp 6488 83
+ 6485 1
= 6490 5
imp 6491 83
all 6492
imp 6493 83
imp 6494 6453
imp 6489 6495
+ 477 469
spec 6470 6497 6472
spec 6496 481 6498
+ 6415 469
+ 6500 1
= 6501 6475
imp 6502 83
all 6503
imp 6504 83
= 6418 6500
imp 6506 83
all 6507
imp 6508 83
+ 6435 472
= 6438 6510
imp 6511 83
all 6512
imp 6513 83
+ 6510 1
= 6515 5
imp 6516 83
all 6517
imp 6518 83
imp 6519 6453
imp 6514 6520
+ 477 227
spec 6470 6522 6472
spec 6521 6497 6523
= 6471 6522
= 6417 1
imp 6526 6453
spec 109 6471 966
spec 6527 6522 6528
= 1 6500
addS 477 111
law 6531
refl 6522
law 6533
subst 6530 6522 6471 6532 6534
mp 6525 6529 6535
mp 6509 6524 6536
+ 6415 1
= 6538 6415
imp 6539 83
all 6540
imp 6541 83
+ 6435 1
= 6543 6435
imp 6544 83
all 6545
imp 6546 83
+ 6435 5
= 6515 6548
imp 6549 83
all 6550
imp 6551 83
imp 6391 6552
imp 6547 6553
+ 6456 1
= 6555 6456
imp 6556 83
all 6557
imp 6558 83
+ 6456 17
+ 6560 1
+ 6456 5
= 6561 6562
imp 6563 83
all 6564
imp 6565 83
imp 107 6566
imp 6559 6567
all 6568
s 3499
* 6570 471
+ 6571 1
= 6572 111
imp 6573 83
all 6574
imp 6575 83
+ 6571 17
+ 6577 1
= 6578 134
imp 6579 83
all 6580
imp 6581 83
imp 107 6582
imp 6576 6583
all 6584
all 6585
spec 143 477 966
spec 6586 477 6587
spec 6569 227 6588
spec 6554 469 6589
spec 91 477 966
mp 6542 6590 6591
mp 476 6592 966
mp 6505 6537 6593
mp 6484 6499 6594
+ 6424 1
= 6596 6425
imp 6597 83
all 6598
imp 6599 83
= 6476 6424
imp 6601 83
all 6602
imp 6603 83
= 6490 6439
imp 6605 83
all 6606
imp 6607 83
+ 6439 1
= 6609 5
imp 6610 83
all 6611
imp 6612 83
imp 6613 6494
imp 6608 6614
+ 6456 6300
+ 6616 1
= 6617 17
imp 6618 83
all 6619
imp 6620 83
= 6617 5
imp 6622 83
all 6623
imp 6624 83
imp 107 6625
imp 6621 6626
all 6627
spec 124 6497 966
spec 6628 480 6629
spec 6615 481 6630
* 472 167
+ 6632 1
= 6633 6424
imp 6634 83
all 6635
imp 6636 83
= 6476 6632
imp 6638 83
all 6639
imp 6640 83
* 3759 227
= 6490 6642
imp 6643 83
all 6644
imp 6645 83
+ 6642 1
= 6647 5
imp 6648 83
all 6649
imp 6650 83
imp 6651 6494
imp 6646 6652
* 469 6
spec 6628 6654 6629
spec 6653 480 6655
= 6497 6654
= 6475 1
imp 6658 6494
spec 109 6497 966
spec 6659 6654 6660
= 1 6632
mulS 469 5
law 6663
refl 6654
law 6665
subst 6662 6654 6497 6664 6666
mp 6657 6661 6667
mp 6641 6656 6668
= 3737 472
imp 6670 83
all 6671
imp 6672 83
= 3760 3759
imp 6674 83
all 6675
imp 6676 83
* 3759 5
= 6647 6678
imp 6679 83
all 6680
imp 6681 83
imp 2791 6682
imp 6677 6683
= 6301 6300
imp 6685 83
all 6686
imp 6687 83
* 6300 17
+ 6689 1
* 6300 5
= 6690 6691
imp 6692 83
all 6693
imp 6694 83
imp 107 6695
imp 6688 6696
all 6697
+ 6570 1
= 6699 111
imp 6700 83
all 6701
imp 6702 83
* 6570 17
+ 6704 1
= 6705 147
imp 6706 83
all 6707
imp 6708 83
imp 107 6709
imp 6703 6710
all 6711
all 6712
spec 156 469 966
spec 6713 469 6714
spec 6698 6 6715
spec 6684 1 6716
spec 91 469 966
mp 6673 6717 6718
mp 185 6719 966
mp 6637 6669 6720
mp 6604 6631 6721
= 481 481
spec 6598 17 966
refl 481
law 6725
mp 6723 6724 6726
intro 6727
mp 6600 6722 6728
mp 6480 6595 6729
mp 6434 6474 6730
= 481 478
= 6425 1
imp 6733 6449
spec 109 481 966
spec 6734 478 6735
= 1 6416
refl 478
law 6738
subst 6737 478 471 966 6739
subst 6733 471 478 6740 966
mp 6732 6736 6741
mp 6430 6731 6742
mp 6422 6423 6743
intro 6744
mp 185 6745 2825
intro 6746
dne 6747
intro 6748
intro 6749
intro 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
gen 6756
mp 491 6414 6757
intro 6758
imp 355 83
spec 209 1 966
spec 208 5 6761
imp 5109 4954
spec 205 5 966
spec 6763 1 6764
mp 199 6765 966
mp 203 6762 6766
spec 5738 1 5739
subst 355 1 5 966 2347
mp 103 6768 6769
mp 107 966 6770
intro 6771
mp 6760 6767 6772
intro 6773
gen 6774
gen 6775
mp 468 6759 6776
intro 6777
= 643 5017
imp 6779 83
all 6780
imp 6781 83
imp 6782 83
all 6783
imp 6784 83
= 1547 4035
imp 6786 83
all 6787
imp 6788 83
imp 6789 83
all 6790
imp 6791 83
spec 6790 1 966
= 445 443
spec 6780 5 966
+ 126 3742
= 1 6796
refl 443
law 6798
subst 6797 443 445 966 6799
mp 6794 6795 6800
intro 6801
mp 6782 6793 6802
intro 6803
mp 6792 966 6804
intro 6805
gen 6806
mp 448 966 6807
intro 6808
dne 6809
mp 6785 966 6810
intro 6811
gen 6812
mp 451 966 6813
intro 6814
dne 6815
intro 6816
gen 6817
gen 6818
gen 6819
mp 465 6778 6820
intro 6821
= 444 111
imp 6823 83
all 6824
imp 6825 83
+ 111 145
= 444 6827
imp 6828 83
all 6829
imp 6830 83
= 444 145
imp 6832 83
all 6833
imp 6834 83
= 565 1588
imp 6836 83
all 6837
imp 6838 83
= 565 126
imp 6840 83
all 6841
imp 6842 83
imp 6839 6843
imp 5247 6844
= 731 18
imp 6846 83
all 6847
imp 6848 83
= 731 17
imp 6850 83
all 6851
imp 6852 83
imp 6849 6853
imp 5288 6854
all 6855
spec 424 111 966
spec 6856 17 6857
spec 6845 147 6858
= 147 147
spec 6833 5 966
refl 147
law 6862
mp 6860 6861 6863
intro 6864
mp 6835 6859 6865
= 309 426
spec 6829 1 966
= 442 1
= 1 6827
refl 426
law 6871
subst 6870 426 427 966 6872
+ 0 442
= 1 6874
= 6874 1
+ 0 5513
spec 3 5513 966
= 6874 2
* 1 126
= 444 6880
spec 66 111 966
spec 6881 1 6882
refl 427
law 6884
subst 6879 309 5513 6883 6885
subst 6876 6877 5513 6878 6886
subst 6875 427 5513 6887 6885
subst 6869 5513 427 6888 6883
subst 6869 427 426 6873 6889
mp 6867 6868 6890
intro 6891
mp 6831 6866 6892
mp 6826 966 6893
intro 6894
gen 6895
mp 430 966 6896
intro 6897
dne 6898
mp 407 966 6899
intro 6900
gen 6901
mp 433 966 6902
intro 6903
dne 6904
intro 6905
gen 6906
gen 6907
mp 441 6822 6908
intro 6909
= 309 5046
imp 6911 83
all 6912
imp 6913 83
= 444 17
imp 6915 83
all 6916
imp 6917 83
= 444 18
imp 6919 83
all 6920
imp 6921 83
imp 6922 3598
imp 6918 6923
= 565 17
imp 6925 83
all 6926
imp 6927 83
= 565 18
imp 6929 83
all 6930
imp 6931 83
imp 6932 5247
imp 6928 6933
all 6934
spec 419 17 966
spec 6935 1 6936
spec 6924 5 6937
mp 415 6938 966
spec 2607 1 2608
subst 3598 8 13 6940 966
mp 6914 6939 6941
intro 6942
intro 6943
gen 6944
gen 6945
gen 6946
mp 425 6910 6947
intro 6948
= 444 596
imp 6950 83
all 6951
= 565 111
imp 6953 83
all 6954
imp 6955 83
+ 1308 1
= 6957 126
imp 6958 83
all 6959
imp 6960 83
refl 17
law 6962
subst 307 17 0 966 6963
spec 86 126 966
subst 5288 0 17 6964 6965
intro 6966
= 112 0
imp 6968 83
all 6969
imp 6970 83
spec 402 17 966
+ 0 126
= 1585 6973
imp 6974 83
all 6975
imp 6976 83
+ 0 5
= 1589 6978
imp 6979 83
all 6980
imp 6981 83
= 127 0
imp 6983 83
all 6984
imp 6985 83
imp 6982 6986
+ 5216 1
= 6988 18
imp 6989 83
all 6990
imp 6991 83
imp 6992 5664
all 6993
spec 165 17 966
spec 6994 0 6995
spec 6987 111 6996
= 6957 6973
imp 6998 83
all 6999
imp 7000 83
= 1585 1308
imp 7002 83
all 7003
imp 7004 83
= 5162 1333
imp 7006 83
all 7007
imp 7008 83
+ 1333 1
= 7010 5
imp 7011 83
all 7012
imp 7013 83
imp 7014 5174
imp 7009 7015
+ 0 111
spec 5189 596 5190
spec 7016 7017 7018
= 564 596
= 1556 1
imp 7021 5174
spec 109 564 966
spec 7022 596 7023
= 1 1308
refl 596
law 7026
subst 7025 596 564 1608 7027
mp 7020 7024 7028
mp 7005 7019 7029
= 127 6973
imp 7031 83
all 7032
imp 7033 83
= 7010 471
imp 7035 83
all 7036
imp 7037 83
imp 5204 7014
imp 7038 7039
+ 728 471
+ 7041 1
= 7042 17
imp 7043 83
all 7044
imp 7045 83
= 7042 5
imp 7047 83
all 7048
imp 7049 83
imp 107 7050
imp 7046 7051
all 7052
spec 124 596 966
spec 7053 111 7054
spec 7040 7017 7055
mp 6961 7056 966
= 111 7017
imp 3753 5204
spec 109 111 966
spec 7059 7017 7060
= 1 6973
spec 3 111 966
refl 7017
law 7064
subst 7062 7017 111 7063 7065
mp 7058 7061 7066
mp 7034 7057 7067
mp 7001 7030 7068
mp 6977 6997 7069
mp 6971 6972 7070
mp 264 6967 7071
intro 7072
= 3748 126
imp 7074 83
all 7075
imp 7076 83
= 6957 562
imp 7078 83
all 7079
imp 7080 83
= 7010 1533
imp 7082 83
all 7083
imp 7084 83
+ 1533 1
= 7086 5
imp 7087 83
all 7088
imp 7089 83
imp 7090 7014
imp 7085 7091
spec 7053 444 7054
spec 7092 111 7093
= 596 444
= 1308 1
imp 7096 7014
spec 109 596 966
spec 7097 444 7098
= 1 562
refl 444
law 7101
subst 7100 444 596 966 7102
mp 7095 7099 7103
mp 7081 7094 7104
= 5769 126
imp 7106 83
all 7107
imp 7108 83
= 3748 3742
imp 7110 83
all 7111
imp 7112 83
= 7086 3765
imp 7114 83
all 7115
imp 7116 83
+ 3765 1
= 7118 5
imp 7119 83
all 7120
imp 7121 83
imp 7122 7090
imp 7117 7123
+ 1786 1
= 7125 17
imp 7126 83
all 7127
imp 7128 83
= 7125 5
imp 7130 83
all 7131
imp 7132 83
imp 107 7133
imp 7129 7134
all 7135
spec 124 444 966
spec 7136 442 7137
spec 7124 111 7138
= 4568 728
imp 7140 83
all 7141
imp 7142 83
= 7086 729
imp 7144 83
all 7145
imp 7146 83
imp 107 7147
imp 7143 7148
= 4814 1521
imp 7150 83
all 7151
imp 7152 83
+ 4527 1
= 7154 1522
imp 7155 83
all 7156
imp 7157 83
imp 107 7158
imp 7153 7159
all 7160
= 4869 111
imp 7162 83
all 7163
imp 7164 83
+ 4524 1
= 7166 147
imp 7167 83
all 7168
imp 7169 83
imp 107 7170
imp 7165 7171
all 7172
all 7173
spec 156 126 966
spec 7174 126 7175
spec 7161 1 7176
spec 7149 5 7177
spec 91 126 966
mp 5214 7178 7179
mp 203 7180 6766
mp 7113 7139 7181
= 442 111
= 3742 1
imp 7184 7122
spec 109 442 966
spec 7185 111 7186
mp 7183 7187 966
mp 7109 7182 7188
mp 7077 7105 7189
mp 6961 7073 7190
mp 6956 966 7191
intro 7192
= 731 126
imp 7194 83
all 7195
imp 7196 83
spec 7195 1 966
= 5017 1308
= 1606 1578
= 729 126
imp 7200 7201
+ 1 4527
= 7203 13
= 4527 5
imp 7204 7205
all 7206
spec 46 565 966
spec 7207 111 7208
spec 7202 126 7209
= 730 1
+ 3742 565
+ 3765 729
= 7213 1
* 471 25
* 728 134
= 7216 1
= 7216 731
refl 7215
law 7219
subst 7218 25 5 966 7220
subst 7217 562 1308 966 7221
= 1 7216
* 728 112
+ 3765 731
= 7224 7225
* 1521 8
+ 1522 1524
= 7227 7228
all 7229
spec 74 471 966
spec 7230 17 7231
spec 7226 1 7232
subst 7223 7215 7212 7233 7220
subst 7214 7215 1308 7222 7234
= 730 1606
= 1 3765
refl 3742
law 7238
subst 7237 3742 126 966 7239
refl 5017
law 7241
subst 7236 126 3742 7240 7242
subst 7211 7212 1308 7235 7243
mp 7199 7210 7244
mp 6953 7198 7245
intro 7246
mp 7197 966 7247
intro 7248
gen 7249
mp 106 966 7250
intro 7251
dne 7252
mp 6956 966 7253
intro 7254
mp 199 7193 7255
intro 7256
dne 7257
mp 6956 966 7258
intro 7259
gen 7260
mp 6952 966 7261
intro 7262
dne 7263
mp 6918 966 7264
intro 7265
gen 7266
mp 406 966 7267
intro 7268
dne 7269
intro 7270
intro 7271
gen 7272
gen 7273
gen 7274
mp 420 6949 7275
intro 7276
spec 213 1 966
spec 212 0 7278
mp 401 7279 966
mp 96 7280 5679
intro 7281
gen 7282
mp 403 7277 7283
intro 7284
spec 1883 1 966
subst 327 5 383 966 2371
= 2714 1
= 2717 1
+ 1 55
= 2720 8
spec 56 1 966
refl 7290
law 7293
subst 7291 55 1 7292 7294
+ 1 2551
= 2717 7296
refl 2591
law 7298
subst 7297 55 1 7292 7299
subst 7289 7290 383 7295 7300
spec 2592 1 2598
subst 7288 2591 383 7301 7302
= 843 64
subst 7304 353 2504 2650 2908
subst 2828 2590 383 7303 7305
subst 2828 383 5 7287 7306
mp 388 7286 7307
intro 7308
mp 1885 966 7309
intro 7310
gen 7311
mp 386 966 7312
intro 7313
dne 7314
intro 7315
mp 392 966 7316
spec 870 1 966
subst 2906 365 5 966 2908
subst 513 365 383 7306 7319
mp 384 7318 7320
intro 7321
mp 872 966 7322
intro 7323
gen 7324
mp 390 966 7325
intro 7326
dne 7327
intro 7328
mp 393 7317 7329
intro 7330
gen 7331
mp 397 7285 7332
intro 7333
= 8 51
imp 7335 83
all 7336
imp 7337 83
spec 212 51 7278
spec 351 1 966
spec 350 51 7340
mp 374 966 966
intro 7342
intro 7343
mp 376 966 7344
intro 7345
dne 7346
spec 225 51 966
mp 360 7347 7348
mp 364 966 966
intro 7350
intro 7351
mp 372 7349 7352
intro 7353
dne 7354
mp 364 7341 7355
mp 7338 7339 7356
mp 219 7357 5684
intro 7358
intro 7359
gen 7360
gen 7361
mp 382 7334 7362
intro 7363
+ 2610 1
= 7365 2606
imp 7366 83
all 7367
imp 7368 83
= 1589 18
imp 7370 83
all 7371
imp 7372 83
imp 7373 5139
all 7374
spec 165 5 966
spec 7375 1 7376
spec 163 51 7377
= 168 2606
imp 7379 83
all 7380
imp 7381 83
= 7365 167
imp 7383 83
all 7384
imp 7385 83
+ 111 51
+ 7387 1
= 7388 227
imp 7389 83
all 7390
imp 7391 83
= 7388 5
imp 7393 83
all 7394
imp 7395 83
imp 2791 7396
imp 7392 7397
+ 126 51
+ 7399 1
= 7400 17
imp 7401 83
all 7402
imp 7403 83
= 7400 5
imp 7405 83
all 7406
imp 7407 83
imp 107 7408
imp 7404 7409
all 7410
spec 124 2606 966
spec 7411 6 7412
spec 7398 2711 7413
= 2606 6
imp 2612 7396
spec 109 2606 966
spec 7416 6 7417
= 1 167
refl 6
law 7420
subst 7419 6 2505 2629 7421
subst 2612 2505 6 7422 2609
mp 7415 7418 7423
mp 7386 7414 7424
= 7 2606
imp 7426 83
all 7427
imp 7428 83
imp 185 2791
imp 6207 7430
spec 4994 192 4995
spec 7431 2711 7432
mp 172 7433 966
= 192 2711
= 6 1
imp 7436 185
spec 109 192 966
spec 7437 2711 7438
= 1 2606
spec 15 1 966
spec 14 51 7441
refl 2711
law 7443
subst 7440 2711 215 7442 7444
= 2606 1
s 3692
= 2614 192
add0 1
law 7449
refl 7447
law 7451
subst 7448 3692 1 7450 7452
addS 1 0
law 7454
subst 7446 7447 192 7453 7455
subst 7440 2711 192 7456 7444
subst 7436 2711 215 7442 7457
subst 7436 215 2711 7445 7458
mp 7435 7439 7459
mp 7429 7434 7460
mp 7382 7425 7461
mp 7369 7378 7462
intro 7463
gen 7464
gen 7465
mp 352 7364 7466
intro 7467
= 250 126
imp 7469 83
imp 249 7470
imp 7471 83
imp 7472 83
all 7473
imp 7474 83
imp 7475 83
all 7476
imp 7477 83
imp 219 7478
spec 262 5 966
spec 7479 1 7480
mp 219 7481 5684
imp 321 83
all 7483
imp 7484 83
imp 5864 83
all 7486
imp 7487 83
spec 7486 1 966
imp 280 5864
imp 511 5890
all 7491
imp 5984 5917
all 7493
all 7494
spec 325 111 966
spec 7495 17 7496
spec 7492 5 7497
spec 7490 1 7498
mp 254 7499 966
mp 321 7489 7500
intro 7501
mp 7488 966 7502
intro 7503
gen 7504
mp 256 966 7505
intro 7506
dne 7507
mp 7485 966 7508
intro 7509
gen 7510
mp 259 7482 7511
intro 7512
dne 7513
mp 347 966 7514
intro 7515
= 5 5
imp 190 7517
+ 59 17
= 7519 17
imp 7520 83
all 7521
imp 7522 83
imp 7523 83
imp 185 7524
imp 7525 83
imp 219 7526
imp 7527 83
imp 7518 7528
imp 7529 83
spec 345 5 966
intro 2371
mp 7518 966 7532
spec 3013 1 3014
mp 219 7534 966
mp 3011 7535 5329
intro 7536
dne 7537
intro 7538
mp 7527 7533 7539
intro 7540
mp 7530 7531 7541
intro 7542
mp 347 966 7543
intro 7544
mp 191 7516 7545
intro 7546
dne 7547
gen 7548
gen 7549
mp 349 7468 7550
intro 7551
spec 3013 17 3014
= 215 167
imp 7554 83
all 7555
imp 7556 83
imp 185 219
imp 7557 7558
spec 3241 192 3242
spec 7559 17 7560
spec 3249 1 3250
mp 96 7562 5679
mp 225 7561 7563
mp 249 966 966
intro 7565
intro 7566
mp 253 966 7567
intro 7568
dne 7569
mp 249 7564 7570
mp 270 7553 7571
mp 3954 7572 6964
intro 7573
dne 7574
intro 7575
mp 308 966 7576
mp 249 966 7570
spec 312 5 966
mp 253 966 5999
intro 7580
dne 7581
mp 251 7579 7582
intro 7583
mp 314 7578 7584
intro 7585
intro 7586
mp 318 7577 7587
intro 7588
intro 7589
gen 7590
gen 7591
gen 7592
gen 7593
mp 326 7552 7594
intro 7595
imp 5803 83
imp 511 83
all 7598
imp 7599 83
imp 3355 7600
imp 7601 83
imp 3351 7602
imp 7603 83
imp 7604 83
all 7605
imp 7606 83
spec 7605 5 966
imp 280 5974
imp 511 5878
all 7610
imp 5984 5904
all 7612
all 7613
spec 291 111 966
spec 7614 17 7615
spec 7611 5 7616
spec 7609 1 7617
mp 254 7618 966
mp 287 7608 7619
intro 7620
mp 7607 966 7621
intro 7622
gen 7623
mp 256 966 7624
intro 7625
dne 7626
mp 7597 966 7627
intro 7628
gen 7629
mp 259 7482 7630
intro 7631
dne 7632
mp 304 966 7633
intro 7634
imp 190 3627
+ 3682 1
= 7637 17
imp 7638 83
imp 332 7639
imp 7640 83
imp 7641 83
all 7642
imp 7643 83
imp 219 7644
imp 7645 83
imp 7636 7646
imp 7647 83
spec 302 0 966
mp 7636 966 3679
mp 7645 7650 7539
intro 7651
mp 7648 7649 7652
intro 7653
mp 304 966 7654
intro 7655
mp 191 7635 7656
intro 7657
dne 7658
gen 7659
gen 7660
mp 306 7596 7661
intro 7662
mp 266 966 7576
spec 281 1 966
mp 254 7665 966
intro 7666
intro 7667
mp 284 7664 7668
intro 7669
intro 7670
gen 7671
gen 7672
gen 7673
gen 7674
mp 292 7663 7675
intro 7676
spec 220 1 966
mp 219 7678 966
imp 5797 83
all 7680
imp 7681 83
imp 5809 83
all 7683
imp 7684 83
subst 327 5 192 966 2371
= 7 167
imp 7687 83
all 7688
imp 7689 83
+ 6227 5
= 7691 126
imp 7692 83
all 7693
imp 7694 83
imp 7695 83
imp 7690 7696
imp 7697 83
imp 7698 83
all 7699
spec 244 1 966
spec 243 17 7701
= 7 469
imp 7703 83
all 7704
imp 7705 83
+ 6238 1
= 7707 471
imp 7708 83
imp 7706 7709
imp 7710 83
imp 7711 83
all 7712
imp 7713 83
imp 7714 83
all 7715
imp 7716 83
= 7 472
imp 7718 83
all 7719
imp 7720 83
+ 477 1
= 7722 728
imp 7723 83
imp 7721 7724
imp 7725 83
imp 7726 83
all 7727
imp 7728 83
imp 7729 83
all 7730
imp 7731 83
spec 7730 1 966
= 168 227
imp 7734 83
all 7735
imp 7736 83
imp 7737 7693
imp 7738 83
spec 7712 5 966
mp 7737 966 966
mp 7692 7741 966
intro 7742
mp 7739 7740 7743
intro 7744
mp 7714 7733 7745
intro 7746
mp 7732 966 7747
intro 7748
gen 7749
mp 7694 966 7750
intro 7751
dne 7752
intro 7753
mp 7695 966 966
intro 7755
intro 7756
mp 7697 966 7757
intro 7758
dne 7759
mp 7695 7754 7760
intro 7761
mp 7690 966 966
intro 7763
intro 7764
mp 7697 966 7765
intro 7766
dne 7767
mp 7690 7762 7768
intro 7769
mp 7698 7770 966
mp 7717 966 7771
intro 7772
gen 7773
mp 7700 7702 7774
intro 7775
dne 7776
subst 7685 192 5 7686 7777
mp 7682 966 7778
intro 7779
gen 7780
mp 195 7679 7781
intro 7782
dne 7783
intro 7784
gen 7785
gen 7786
mp 263 7677 7787
intro 7788
= 233 167
imp 7790 83
all 7791
imp 7792 83
imp 7793 83
imp 231 7794
imp 7795 83
imp 7796 83
all 7797
imp 7798 83
imp 243 7799
all 7800
= 7691 0
imp 7802 83
all 7803
imp 7804 83
imp 7805 83
imp 7690 7806
imp 7807 83
imp 7808 83
all 7809
imp 7810 83
ind 243
+ 58 0
= 7813 0
imp 7814 83
all 7815
imp 7816 83
imp 7817 83
imp 225 7818
imp 7819 83
spec 7809 0 966
spec 225 1 966
mp 225 966 7822
* 192 0
+ 7824 0
= 7825 0
spec 7815 0 966
* 6 0
+ 7828 0
= 7829 1
mul0 192
law 7831
add0 7824
law 7833
subst 7830 7824 0 7832 7834
mp 7826 7827 7835
intro 7836
mp 7817 7823 7837
intro 7838
mp 7820 7821 7839
intro 7840
mp 7811 7812 7841
+ 480 5
= 7843 227
imp 7844 83
all 7845
imp 7846 83
imp 7847 83
imp 7706 7848
imp 7849 83
imp 7850 83
all 7851
imp 7852 83
mp 237 966 966
intro 7854
intro 7855
mp 239 966 7856
intro 7857
dne 7858
* 472 1
+ 7860 5
= 7861 469
imp 7862 83
all 7863
imp 7864 83
imp 7865 83
imp 7721 7866
imp 7867 83
imp 7868 83
all 7869
imp 7870 83
= 6 227
imp 7872 83
s 167
+ 7874 1
= 7875 469
imp 7876 83
all 7877
imp 7878 83
+ 480 167
= 7880 227
imp 7881 83
all 7882
imp 7883 83
imp 7884 83
imp 7879 7885
imp 7886 83
spec 7869 6 966
= 168 469
imp 7889 83
all 7890
imp 7891 83
imp 2605 83
s 227
+ 7894 1
= 7895 5
imp 7896 83
all 7897
imp 7898 83
imp 7893 7899
imp 2791 7900
spec 209 6 966
spec 7901 227 7902
mp 7892 7903 966
mp 7873 7904 966
mp 7879 966 7905
+ 232 6
= 7907 167
spec 7882 1 966
+ 477 167
= 7910 1
s 233
+ 477 17
s 7913
= 7914 192
refl 7912
law 7916
subst 7915 233 17 966 7917
addS 232 5
law 7919
subst 7911 7912 167 7918 7920
mp 7908 7909 7921
intro 7922
mp 7884 7906 7923
intro 7924
mp 7887 7888 7925
intro 7926
mp 7871 966 7927
intro 7928
+ 480 0
= 7930 227
imp 7931 83
all 7932
imp 7933 83
imp 7934 83
imp 3232 7935
imp 7936 83
spec 7869 0 966
spec 225 111 966
mp 3232 966 7939
* 227 192
+ 7941 0
= 7942 167
spec 7932 192 966
+ 6654 0
= 7945 1
+ 232 227
= 6497 1
+ 64 1
+ 64 167
= 7949 7950
= 1 469
subst 7419 6 227 966 7421
refl 227
law 7954
subst 7952 227 6 7953 7955
+ 58 6
refl 7957
law 7958
subst 7951 6 227 7956 7959
subst 7948 7907 167 7921 7960
mulS 227 1
law 7962
add0 7941
law 7964
subst 7946 7941 7947 7963 7965
subst 7946 7947 167 7961 7966
mp 7943 7944 7967
intro 7968
mp 7934 7940 7969
intro 7970
mp 7937 7938 7971
intro 7972
mp 7871 966 7973
intro 7974
mp 7873 7929 7975
intro 7976
dne 7977
mp 7871 966 7978
intro 7979
gen 7980
mp 236 7859 7981
intro 7982
dne 7983
intro 7984
mp 231 966 966
intro 7986
intro 7987
mp 239 966 7988
intro 7989
dne 7990
mp 231 7985 7991
mp 7853 966 7992
intro 7993
gen 7994
mp 242 966 7995
intro 7996
dne 7997
intro 7998
gen 7999
mp 7801 7842 8000
gen 8001
mp 245 7789 8002
intro 8003
gen 7563
mp 226 8004 8005
intro 8006
spec 197 1 966
mp 191 8008 7537
intro 8009
gen 8010
mp 221 8007 8011
intro 8012
spec 4994 1 4995
spec 5048 5 8014
imp 514 2791
imp 120 8016
spec 209 5 966
spec 8017 1 8018
mp 107 8019 966
mp 186 8020 966
mp 185 8015 8021
mp 203 8022 966
mp 5073 5074 8023
intro 8024
dne 8025
intro 8026
intro 8027
gen 8028
gen 8029
mp 214 8013 8030
intro 8031
mp 191 8008 966
= 470 111
imp 8034 83
all 8035
imp 8036 83
spec 8035 1 966
+ 469 5
= 8039 1
= 1 132
refl 134
law 8042
subst 8041 134 17 966 8043
subst 307 17 134 8044 6963
= 8039 127
+ 51 1638
+ 111 192
+ 126 6
= 1 8049
= 8049 1
+ 111 215
+ 126 2505
= 8053 1
+ 51 112
+ 51 1588
= 8056 215
spec 1579 1 1580
refl 8055
law 8059
subst 8057 112 1638 8058 8060
+ 126 215
+ 51 127
= 8062 8063
+ 471 8
+ 5 1669
= 8065 8066
all 8067
spec 34 111 966
spec 8068 51 8069
spec 8064 1 8070
subst 8054 8055 8047 8061 8071
= 8049 127
refl 8048
law 8074
subst 8073 192 215 7458 8075
subst 8051 8052 8047 8072 8076
subst 8050 8048 8047 8077 8075
+ 51 111
+ 8079 1
+ 51 126
+ 8081 5
= 8082 1
+ 8081 1
= 8084 8063
spec 2536 111 2537
spec 8085 1 8086
subst 8083 8055 8047 8061 8087
= 8039 13
= 469 1
spec 1579 51 1580
= 1 7399
= 7399 1
s 4413
s 5456
= 8095 192
refl 8094
law 8097
subst 8096 4413 111 4415 8098
addS 111 0
law 8100
subst 8093 8094 227 8099 8101
refl 7387
law 8103
subst 8092 7387 227 8102 8104
subst 8090 7387 8079 8091 8105
refl 492
law 8107
subst 8089 227 8079 8106 8108
subst 8040 8080 8047 8088 8109
subst 8040 8047 8048 8078 8110
subst 8046 192 5 7686 8111
subst 8040 134 17 8045 8112
mp 3097 8038 8113
intro 8114
mp 8037 966 8115
intro 8116
gen 8117
mp 195 8033 8118
intro 8119
dne 8120
mp 3100 966 8121
intro 8122
= 111 112
subst 8124 0 1 5329 5335
subst 5321 25 5 966 8125
mp 37 966 8126
intro 8127
dne 8128
mp 3100 966 8129
intro 8130
mp 191 8123 8131
intro 8132
dne 8133
mp 3100 966 8134
intro 8135
gen 8136
mp 106 966 8137
intro 8138
dne 8139
intro 8140
intro 8141
gen 8142
gen 8143
mp 210 8032 8144
intro 8145
imp 185 83
= 8 167
imp 8148 83
all 8149
imp 8150 83
imp 8147 8151
all 8152
imp 205 8153
all 8154
imp 96 83
imp 8156 401
all 8157
ind 205
mp 96 966 5679
intro 8160
dne 8161
intro 8162
gen 8163
mp 8158 8159 8164
= 25 227
imp 8166 83
all 8167
imp 8168 83
= 8 469
imp 8170 83
all 8171
imp 8172 83
spec 174 1 966
spec 173 17 8174
imp 4985 83
imp 8176 6216
spec 8177 1 966
imp 4985 6175
spec 174 17 966
spec 8179 1 8180
mp 120 8181 966
subst 3236 192 5 7686 8182
mp 3100 966 8183
intro 8184
mp 5109 8178 8185
mp 4954 8175 8186
subst 8173 192 5 7686 8187
mp 8169 966 8188
intro 8189
gen 8190
mp 195 8033 8191
intro 8192
dne 8193
mp 8151 966 8194
intro 8195
= 8 227
imp 8197 83
all 8198
imp 8199 83
spec 96 6 966
subst 8200 0 1 5329 8201
mp 8151 966 8202
intro 8203
mp 191 8196 8204
intro 8205
dne 8206
intro 8207
gen 8208
intro 8209
gen 8210
mp 8155 8165 8211
mp 206 8146 8212
intro 8213
= 192 0
imp 8215 83
= 6 192
imp 8217 83
all 8218
imp 8219 83
imp 8216 8220
imp 197 8221
all 8222
imp 3627 83
= 0 192
imp 8225 83
all 8226
imp 8227 83
imp 8224 8228
ind 197
mp 3627 966 3678
intro 8231
dne 8232
intro 8233
mp 8229 8230 8234
= 192 192
spec 8218 1 966
refl 192
law 8238
mp 8236 8237 8239
intro 8240
intro 8241
intro 8242
gen 8243
mp 8223 8235 8244
mp 198 8214 8245
intro 8246
mp 185 8015 966
spec 109 1 966
spec 108 5 8249
mp 355 8250 4384
mp 203 8248 8251
mp 5073 5074 8252
intro 8253
intro 8254
gen 8255
gen 8256
mp 189 8247 8257
intro 8258
nz 1
law 8260
+ 5 192
= 8262 2613
+ 1 6
= 8264 3692
= 6 0
imp 8265 8266
+ 1 167
= 8268 13
= 167 5
imp 8269 8270
all 8271
spec 46 192 966
spec 8272 0 8273
spec 8267 5 8274
+ 17 6
= 8276 1
+ 167 5
= 8278 1
subst 8279 5 2613 5427 966
+ 51 13
= 1 8278
+ 2507 5
= 8283 1
+ 51 18
= 8285 215
refl 2534
law 8287
subst 8286 8 13 6940 8288
spec 2532 1 2538
subst 8284 2534 8281 8289 8290
= 8278 13
refl 7
law 8293
subst 8292 6 2505 2629 8294
subst 8279 2533 8281 8291 8295
subst 8282 7 8281 8296 8294
+ 5 215
+ 17 2505
= 8299 1
spec 2520 1 2526
subst 8300 2534 8281 8289 8301
= 8276 25
refl 8262
law 8304
subst 8303 192 215 7458 8305
subst 8277 8298 8281 8302 8306
subst 8277 8281 7 8297 8307
subst 8277 7 2613 8280 8308
mp 8263 8275 8309
mp 8215 8261 8310
mp 83 966 8311
intro 8312
gen 8313
mp 178 966 8314
intro 8315
dne 8316
intro 8317
gen 8318
mp 181 8259 8319
intro 8320
spec 6205 1 966
+ 227 5
= 8323 192
subst 327 5 25 5307 2371
= 8323 1
+ 51 42
s 25
s 134
= 1 8329
= 8329 1
+ 42 51
+ 623 51
= 8333 1
+ 1 2507
= 8298 2534
spec 34 1 966
spec 33 51 8337
spec 8336 17 8338
+ 1 2610
+ 5 7387
= 8341 8
spec 4613 51 4614
refl 8340
law 8344
subst 8342 2610 2507 8343 8345
= 5075 2522
spec 23 1 966
spec 22 17 8348
spec 8347 51 8349
subst 8334 8340 8335 8346 8350
subst 8334 8335 8327 8339 8351
s 42
= 1 8333
+ 42 0
s 8355
+ 623 0
s 8357
= 8358 192
add0 42
law 8360
refl 8356
law 8362
subst 8359 8355 42 8361 8363
addS 42 0
law 8365
subst 8334 8356 8353 8364 8366
refl 8332
law 8368
subst 8354 8332 8353 8367 8369
= 8329 192
refl 8328
law 8372
subst 8371 25 42 4615 8373
subst 8331 8353 8332 8370 8374
subst 8331 8332 8327 8352 8375
subst 8330 8328 8327 8376 8373
+ 8079 5
= 8378 1
+ 51 134
= 8380 215
refl 2519
law 8382
subst 8381 25 42 4615 8383
= 8080 8055
spec 2536 17 2537
spec 8385 1 8386
subst 8379 2519 8327 8384 8387
= 8323 13
= 227 1
= 1 7387
= 7387 1
= 8094 192
refl 2616
law 8394
subst 8393 2615 17 4404 8395
addS 17 0
law 8397
subst 8392 2616 167 8396 8398
refl 2610
law 8400
subst 8391 2610 167 8399 8401
subst 8390 2610 2507 8343 8402
refl 168
law 8404
subst 8389 167 2507 8403 8405
subst 8326 2531 8327 8388 8406
subst 8326 8327 8328 8377 8407
subst 8324 25 5 8325 8408
mp 169 8322 8409
intro 8410
mp 6207 966 8411
intro 8412
gen 8413
mp 106 966 8414
intro 8415
dne 8416
intro 8417
gen 8418
gen 8419
mp 175 8321 8420
intro 8421
spec 129 1 966
+ 112 5
= 8424 18
= 1589 112
= 1588 111
imp 8426 8427
= 5215 8
= 1267 5
imp 8429 8430
all 8431
spec 40 112 966
spec 8432 17 8433
spec 8428 5 8434
+ 1588 17
= 8436 1
+ 1 623
+ 132 5
= 1 8439
= 8439 1
+ 561 5
= 8442 1
+ 5 1638
spec 2524 1 2525
spec 32 111 8445
+ 17 1588
= 8447 25
refl 2522
law 8449
subst 8448 112 1638 8058 8450
+ 17 127
= 5084 8452
spec 2677 111 2678
spec 8453 1 8454
subst 8443 2522 8444 8451 8455
subst 8443 8444 8438 8446 8456
= 8439 13
refl 158
law 8459
subst 8458 134 623 4904 8460
subst 8441 5075 8438 8457 8461
subst 8440 158 8438 8462 8460
+ 1638 5
+ 4959 17
= 8465 1
+ 1 134
+ 5 132
= 8468 8
refl 8467
law 8470
subst 8469 134 623 4904 8471
+ 4959 1
= 8473 1567
spec 22 111 8348
spec 8474 5 8475
subst 8466 8467 8438 8472 8476
= 8436 42
refl 8424
law 8479
subst 8478 112 1638 8058 8480
subst 8437 8464 8438 8477 8481
subst 8437 8438 158 8463 8482
subst 8437 158 18 966 8483
mp 8425 8435 8484
mp 113 8423 8485
intro 8486
mp 131 966 8487
intro 8488
gen 8489
mp 161 966 8490
intro 8491
dne 8492
intro 8493
gen 8494
gen 8495
gen 8496
mp 166 8422 8497
intro 8498
* 471 111
+ 8500 1
= 8501 145
imp 8502 83
all 8503
imp 8504 83
* 728 126
+ 8506 1
= 8507 8500
imp 8508 83
all 8509
imp 8510 83
* 5 111
+ 8512 444
+ 8500 8513
= 8514 145
spec 8509 8513 966
* 17 126
+ 8517 64
+ 8506 8518
= 8519 5513
= 1 5228
refl 5216
law 8522
subst 8521 5216 126 966 8523
subst 2321 126 5216 8524 6335
* 5228 5
+ 8517 8526
+ 8506 8527
* 5228 1
= 8528 8529
= 1 1588
refl 112
law 8532
subst 8531 112 17 966 8533
subst 307 17 112 8534 6963
= 8528 1
* 111 471
+ 8512 8537
+ 1550 8538
+ 64 8539
* 5216 112
* 5228 1588
= 1 8542
= 8542 1
* 4966 1638
+ 17 728
* 8546 4959
= 8547 1
+ 64 8512
+ 1550 8537
+ 8549 8550
* 5 17
+ 8552 8517
* 126 728
+ 1557 8554
+ 8553 8555
= 8556 1
+ 8512 8550
+ 64 8558
+ 8517 8555
+ 8552 8560
+ 8552 1
= 8561 8562
+ 8517 1562
+ 8517 1
+ 1557 8565
= 8564 8566
+ 8537 8
+ 8537 1
+ 5 8569
= 8568 8570
all 8571
spec 34 8512 966
spec 8572 1550 8573
spec 8567 8537 8574
refl 8559
law 8576
subst 8563 8558 8539 8575 8577
+ 8553 1
+ 8552 8565
= 8579 8580
* 17 111
+ 8582 5
+ 8583 1
+ 8582 8
= 8584 8585
all 8586
spec 23 64 966
spec 8587 8512 8588
spec 8581 8550 8589
subst 8557 8559 8540 8578 8590
* 5 1638
* 471 1638
+ 8592 8593
* 17 4959
* 728 4959
+ 8595 8596
= 8597 1
+ 8549 8593
+ 8553 8596
= 8600 8579
= 8596 1
+ 565 8500
+ 729 8506
= 8604 1
+ 1550 8500
+ 1557 8506
= 8607 1562
spec 1600 111 1601
refl 8606
law 8610
subst 8608 8500 8537 8609 8611
+ 1 8506
= 8604 8613
refl 8603
law 8615
subst 8614 565 1550 1602 8616
subst 8605 8606 8550 8612 8617
* 728 8
+ 729 731
= 8619 8620
spec 7230 1 7231
spec 8621 111 8622
subst 8602 8603 8550 8618 8623
refl 8599
law 8625
subst 8601 8593 8550 8624 8626
+ 1 8596
= 8597 8628
= 8595 1
+ 59 8512
+ 69 8517
+ 1 8517
= 8632 8633
= 70 2733
spec 66 5 966
spec 8635 1 8636
refl 8631
law 8638
subst 8634 59 64 8637 8639
* 111 8
+ 147 309
= 8641 8642
all 8643
spec 74 5 966
spec 8644 1 8645
spec 72 111 8646
subst 8630 8631 8549 8640 8647
refl 8594
law 8649
subst 8629 8592 8549 8648 8650
subst 8598 8599 8551 8627 8651
* 8546 1
+ 70 731
= 8653 8654
* 134 1
+ 309 59
= 8656 8657
all 8658
spec 80 5 966
spec 8659 471 8660
spec 8655 1638 8661
subst 8548 8594 8551 8652 8662
subst 8548 8551 8540 8591 8663
* 4966 112
* 8546 1588
= 8666 8653
refl 8665
law 8668
subst 8667 112 1638 8058 8669
* 1 1588
= 8542 8671
spec 4685 5 4686
refl 8541
law 8674
subst 8672 5216 4966 8673 8675
subst 8544 8665 8545 8670 8676
subst 8544 8545 8540 8664 8677
subst 8543 8541 8540 8678 8675
+ 1550 8512
+ 64 8680
+ 8537 8681
+ 1557 8517
+ 8552 8683
+ 8554 8684
= 8685 1
+ 8537 8680
+ 64 8687
+ 8554 8683
+ 8552 8689
= 8690 8562
= 8689 1
+ 8537 8512
+ 1550 8693
+ 8554 8517
+ 1557 8695
= 8696 1562
+ 8554 1
+ 1 8554
= 8698 8699
spec 15 8537 966
spec 8700 8512 8701
refl 8694
law 8703
subst 8697 8693 8538 8702 8704
+ 8554 1562
+ 1557 8698
= 8706 8707
* 471 1521
+ 8709 8
+ 8709 1
+ 5 8711
= 8710 8712
all 8713
spec 34 8537 966
spec 8714 1550 8715
spec 8708 8512 8716
subst 8692 8694 8539 8705 8717
refl 8688
law 8719
subst 8691 8687 8539 8718 8720
+ 8554 8562
+ 8552 8698
= 8722 8723
spec 8714 64 8715
spec 8724 8680 8725
subst 8686 8688 8540 8721 8726
* 5216 1
+ 8512 8728
+ 8537 8729
+ 8554 8527
= 8731 8698
= 8527 1
+ 64 1550
+ 8512 8734
+ 8552 1557
+ 8517 8736
= 8737 1
+ 8512 1550
+ 64 8739
+ 8517 1557
+ 8552 8741
= 8742 8562
= 8565 8633
spec 15 8512 966
spec 8744 1550 8745
refl 8740
law 8747
subst 8743 8739 8680 8746 8748
+ 8517 8562
= 8750 8580
spec 8572 64 8573
spec 8751 1550 8752
subst 8738 8740 8681 8749 8753
= 8527 8565
= 8526 1
* 4966 1
* 8546 5
= 8758 1
+ 59 565
+ 69 729
= 8761 1
+ 64 565
+ 8552 729
= 8764 8562
refl 8763
law 8766
subst 8765 565 1550 1602 8767
= 8761 1606
refl 8760
law 8770
subst 8769 59 64 8637 8771
subst 8762 8763 8734 8768 8772
spec 8655 1 8661
subst 8759 8760 8734 8773 8774
= 8526 64
refl 8728
law 8777
subst 8776 5216 4966 8673 8778
subst 8756 8757 8734 8775 8779
refl 8729
law 8781
subst 8755 8728 8734 8780 8782
subst 8733 8735 8681 8754 8783
refl 8730
law 8785
subst 8732 8729 8681 8784 8786
+ 1 8527
= 8528 8788
+ 8500 8729
refl 8790
law 8791
subst 8789 8500 8537 8609 8792
subst 8536 8730 8682 8787 8793
subst 8536 8682 8540 8727 8794
subst 8536 8540 8541 8679 8795
subst 8530 112 17 8535 8796
subst 8520 5216 126 8525 8797
mp 8515 8516 8798
intro 8799
mp 8511 966 8800
intro 8801
gen 8802
mp 115 966 8803
intro 8804
dne 8805
mp 8505 966 8806
intro 8807
gen 8808
mp 130 966 8809
intro 8810
dne 8811
intro 8812
intro 8813
gen 8814
gen 8815
gen 8816
gen 8817
mp 157 8499 8818
intro 8819
+ 1510 1
= 8821 132
imp 8822 83
all 8823
imp 8824 83
+ 1520 1
= 8826 1510
imp 8827 83
all 8828
imp 8829 83
+ 1510 8
= 8831 132
spec 8828 8 966
+ 1520 18
= 8834 1638
= 8834 5229
= 8834 1
+ 5 1703
+ 1 8838
+ 5216 112
+ 5228 1588
= 1 8841
= 8841 1
+ 4966 1638
+ 8546 4959
= 8845 1
+ 1 1703
+ 5 8847
spec 32 1703 8445
+ 471 1638
+ 5 8850
+ 728 4959
+ 17 8852
= 8853 25
= 8852 1
+ 1 1510
+ 5 1520
= 8857 8
spec 4685 111 4686
refl 8856
law 8860
subst 8858 1510 1703 8859 8861
+ 1521 8
+ 5 4814
= 8863 8864
all 8865
spec 34 471 966
spec 8866 1 8867
spec 4570 111 8868
subst 8855 8856 8847 8862 8869
refl 8851
law 8871
subst 8854 8850 8847 8870 8872
+ 8546 1
+ 17 4568
= 8874 8875
spec 2677 471 2678
spec 8876 1638 8877
subst 8846 8851 8848 8873 8878
subst 8846 8848 8839 8849 8879
+ 4966 112
+ 8546 1588
= 8882 8874
refl 8881
law 8884
subst 8883 112 1638 8058 8885
+ 1 1588
= 8841 8887
refl 8840
law 8889
subst 8888 5216 4966 8673 8890
subst 8843 8881 8844 8886 8891
subst 8843 8844 8839 8880 8892
subst 8842 8840 8839 8893 8890
+ 1703 13
+ 5560 5046
= 8896 1
+ 1 4966
+ 111 8898
+ 5 8546
+ 126 8900
= 8901 1
+ 111 4966
+ 1 8903
+ 126 8546
+ 5 8905
= 8906 8
+ 126 25
= 8908 8452
spec 8068 5 8069
spec 8909 471 8910
refl 8904
law 8912
subst 8907 8903 8838 8911 8913
spec 8068 1 8069
spec 1568 4966 8915
subst 8902 8904 8839 8914 8916
+ 471 13
+ 111 8918
+ 728 5046
+ 126 8920
= 8921 127
= 8920 1
+ 1 5216
+ 5 5228
= 8925 8
refl 8924
law 8927
subst 8926 5216 4966 8673 8928
spec 4570 5 8868
subst 8923 8924 8898 8929 8930
refl 8919
law 8932
subst 8922 8918 8898 8931 8933
+ 5560 1
+ 126 4568
= 8935 8936
= 6988 8065
all 8938
spec 23 111 966
spec 8939 471 8940
spec 8937 13 8941
subst 8897 8919 8899 8934 8942
subst 8897 8899 8839 8917 8943
+ 1703 8
+ 5560 18
= 8946 8935
refl 8945
law 8948
subst 8947 8 13 6940 8949
+ 1 18
= 8834 8951
refl 8831
law 8953
subst 8952 1510 1703 8859 8954
subst 8837 8945 8895 8950 8955
subst 8837 8895 8839 8944 8956
subst 8837 8839 8840 8894 8957
subst 8836 112 17 8535 8958
subst 8835 5216 126 8525 8959
mp 8832 8833 8960
intro 8961
mp 8830 966 8962
intro 8963
gen 8964
mp 115 966 8965
intro 8966
dne 8967
mp 8825 966 8968
intro 8969
gen 8970
mp 130 966 8971
intro 8972
dne 8973
intro 8974
intro 8975
gen 8976
gen 8977
gen 8978
gen 8979
mp 144 8820 8980
intro 8981
= 1566 17
spec 5766 8 966
+ 471 18
= 8985 1
= 8985 13
= 1 1267
refl 1588
law 8989
subst 8988 1588 111 966 8990
refl 111
law 8992
subst 2031 111 1588 8991 8993
+ 1 4959
+ 1267 5
= 1 8996
= 8996 1
+ 5096 5
= 8999 1
+ 5 1578
spec 32 126 8445
+ 17 5216
= 9003 25
spec 1671 1 1672
refl 1567
law 9006
subst 9004 127 1578 9005 9007
+ 17 1669
= 5097 9009
spec 2677 126 2678
spec 9010 1 9011
subst 9000 1567 9001 9008 9012
subst 9000 9001 8995 9002 9013
= 8996 13
spec 1671 5 1672
refl 1589
law 9017
subst 9015 1588 4959 9016 9018
subst 8998 8473 8995 9014 9019
subst 8997 1589 8995 9020 9018
+ 126 13
+ 471 5046
= 9023 1
+ 5 1267
= 9025 8
refl 8887
law 9027
subst 9026 1588 4959 9016 9028
spec 4571 1 4572
spec 8067 5 9030
subst 9024 8887 8995 9029 9031
= 8985 1669
refl 1566
law 9034
subst 9033 8 13 6940 9035
subst 8986 9022 8995 9032 9036
subst 8986 8995 1589 9021 9037
subst 8987 1588 111 8994 9038
subst 8986 112 17 8535 9039
mp 8983 8984 9040
intro 9041
mp 5768 966 9042
intro 9043
gen 9044
mp 115 966 9045
intro 9046
dne 9047
mp 5139 966 9048
intro 9049
gen 9050
mp 115 966 9051
intro 9052
dne 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
mp 125 8982 9059
intro 9060
= 2613 1
spec 105 0 966
= 2615 1
subst 9064 5 1 966 2619
mp 9062 9063 9065
intro 9066
intro 9067
gen 9068
gen 9069
mp 110 9061 9070
intro 9071
= 2711 192
spec 99 51 966
= 1 6
subst 9075 192 215 7458 8239
subst 7446 215 192 9076 7442
mp 9073 9074 9077
intro 9078
gen 9079
mp 102 9072 9080
intro 9081
spec 94 1 966
mp 3 9083 6007
intro 9084
gen 9085
mp 97 9082 9086
intro 9087
= 3692 1
spec 89 0 966
mp 9089 9090 7450
intro 9091
gen 9092
mp 92 9088 9093
intro 9094
* 1 0
= 9096 0
spec 84 0 966
mul0 1
law 9099
mp 9097 9098 9100
intro 9101
gen 9102
mp 87 9095 9103
intro 9104
* 596 5
= 9106 1
* 1 18
* 5 596
= 9109 1
+ 2733 64
+ 8512 8552
= 9112 1
+ 70 64
+ 147 8552
= 9115 5642
spec 66 1 966
spec 65 5 9117
refl 9114
law 9119
subst 9116 64 59 9118 9120
+ 1 8552
= 9112 9122
spec 65 17 9117
refl 9111
law 9125
subst 9123 2733 70 9124 9126
subst 9113 9114 77 9121 9127
* 5 112
+ 8512 59
= 9129 9130
spec 74 1 966
spec 73 17 9132
spec 9131 5 9133
subst 9110 9111 77 9128 9134
* 596 1
* 1 596
= 9136 9137
spec 66 18 966
spec 9138 1 9139
subst 9107 9108 77 9135 9140
gen 9141
gen 9142
gen 9143
mp 81 9105 9144
intro 9145
* 17 8262
* 17 192
+ 69 9148
= 9147 9149
imp 72 9150
all 9151
* 5 3692
+ 59 3682
= 9153 9154
ind 72
* 17 2613
= 9157 1
= 69 1
+ 59 0
+ 69 0
= 9161 250
= 1 3686
refl 3682
law 9164
subst 9163 3682 0 3695 9165
refl 9160
law 9167
subst 9162 0 3682 9166 9168
= 1 9161
add0 59
law 9171
subst 9170 9160 59 9172 9168
subst 9159 9160 9154 9169 9173
= 9157 70
refl 9153
law 9176
subst 9175 3692 1 7450 9177
subst 9158 59 9154 9174 9178
mp 9155 9156 9179
* 111 8276
= 9181 1
* 17 9
s 18
* 111 9184
= 9185 1
+ 68 17
* 111 18
+ 9188 111
= 9189 1
+ 71 17
+ 275 147
+ 9192 111
= 9193 1
+ 70 17
+ 69 9195
+ 147 111
+ 275 9197
= 9198 276
* 111 6
= 1 9200
mulS 17 1
law 9202
refl 9148
law 9204
subst 9201 9148 9195 9203 9205
refl 9196
law 9207
subst 9199 9195 9148 9206 9208
+ 9192 1
+ 275 5642
= 9210 9211
+ 6053 1
+ 497 8
= 9213 9214
all 9215
spec 23 69 966
spec 9216 70 9217
spec 9212 17 9218
subst 9194 9196 9149 9209 9219
= 9189 1638
refl 9187
law 9222
subst 9221 68 71 966 9223
subst 9190 9191 9149 9220 9224
mulS 17 8
law 9226
subst 9186 9187 9149 9225 9227
= 9181 309
addS 5 1
law 9230
refl 9147
law 9232
subst 9229 8262 9 9231 9233
subst 9182 9183 9149 9228 9234
intro 9235
gen 9236
mp 9152 9180 9237
gen 9238
gen 9239
mp 75 9146 9240
intro 9241
* 5 192
* 192 5
= 9243 9244
imp 65 9245
all 9246
= 9096 48
ind 65
= 3682 1
= 1 675
refl 48
law 9252
subst 9251 48 0 4406 9253
subst 9250 0 48 9254 9100
mp 9248 9249 9255
* 17 6
= 9257 1
+ 59 5
+ 69 17
= 9260 1
+ 64 5
* 6 17
= 1 9263
spec 62 1 966
spec 61 5 9265
refl 9244
law 9267
subst 9264 9244 9262 9266 9268
= 9260 42
refl 9259
law 9271
subst 9270 59 64 966 9272
subst 9261 9262 9244 9269 9273
mulS 5 1
law 9275
subst 9258 9259 9244 9274 9276
intro 9277
gen 9278
mp 9247 9256 9279
gen 9280
mp 67 9242 9281
intro 9282
* 6 192
+ 9243 192
= 9284 9285
imp 61 9286
all 9287
+ 9096 0
= 7824 9289
ind 61
= 7828 1
= 1 3683
add0 9096
law 9294
refl 9289
law 9296
subst 9293 9289 9096 9295 9297
= 1 3682
refl 9096
law 9300
subst 9299 9096 0 9100 9301
subst 3011 9096 9289 9298 9302
subst 9292 0 9289 9303 7832
mp 9290 9291 9304
* 167 6
= 9306 1
+ 6224 167
= 9308 1
+ 60 6
+ 69 5
+ 9311 167
= 9312 1
+ 60 5
s 9314
+ 9311 17
s 9316
= 9317 1
+ 9259 1
s 9319
+ 9260 5
s 9321
= 9322 1
+ 9259 192
+ 9260 6
= 9325 8264
= 1 9257
refl 9243
law 9328
subst 9327 9243 9259 9276 9329
refl 9324
law 9331
subst 9326 9259 9243 9330 9332
= 1 9325
addS 9259 1
law 9335
subst 9334 9324 9320 9336 9332
subst 9323 9324 9285 9333 9337
= 9317 192
+ 9311 1
+ 250 5
= 9340 9341
+ 6005 1
+ 276 5
= 9343 9344
all 9345
spec 29 59 966
spec 9346 1 9347
spec 9342 5 9348
refl 9315
law 9350
subst 9339 9314 9319 9349 9351
subst 9318 9320 9285 9338 9352
addS 60 5
law 9354
subst 9313 9315 9285 9353 9355
= 9308 8268
subst 9357 58 60 966 7959
subst 9309 9310 9285 9356 9358
mulS 6 1
law 9360
subst 9307 7957 9285 9359 9361
intro 9362
gen 9363
mp 9288 9305 9364
gen 9365
mp 63 9283 9366
intro 9367
* 51 192
= 9369 192
imp 56 9370
all 9371
* 51 0
= 9373 0
ind 56
mul0 51
law 9376
mp 9374 9375 9377
* 51 6
= 9379 1
+ 55 51
+ 2551 51
= 9382 1
+ 55 0
s 9384
+ 2551 0
s 9386
= 9387 1
s 55
s 2551
= 9390 192
refl 9389
law 9392
subst 9391 55 1 966 9393
= 9387 192
add0 55
law 9396
refl 9385
law 9398
subst 9395 9384 55 9397 9399
subst 9388 9389 192 9394 9400
addS 55 0
law 9402
subst 9383 9385 192 9401 9403
mulS 51 1
law 9405
subst 9380 9381 192 9404 9406
intro 9407
gen 9408
mp 9372 9378 9409
mp 57 9368 9410
intro 9411
= 5734 1
+ 9096 1
+ 3682 5
= 9415 1
= 9415 13
refl 9414
law 9418
subst 9417 9096 0 9100 9419
subst 9416 2 1 6007 9420
mulS 1 0
law 9422
subst 9413 9414 1 9421 9423
gen 9424
mp 54 9412 9425
intro 9426
* 0 192
= 9428 0
imp 49 9429
all 9430
* 0 0
= 9432 0
ind 49
mul0 0
law 9435
mp 9433 9434 9436
* 0 6
= 9438 1
+ 48 0
+ 675 0
= 9441 1
add0 48
law 9443
subst 9442 48 0 966 9444
mulS 0 1
law 9446
subst 9439 9440 0 9445 9447
intro 9448
gen 9449
mp 9431 9437 9450
mp 50 9427 9451
intro 9452
= 112 25
imp 9454 3723
= 127 8
imp 9456 3802
all 9457
spec 40 17 966
spec 9458 5 9459
spec 9455 1 9460
= 623 1
spec 14 5 7441
subst 9462 13 8 9463 966
subst 5314 42 8 9464 4615
mp 36 9461 9465
intro 9466
gen 9467
gen 9468
gen 9469
mp 47 9453 9470
intro 9471
+ 17 192
= 9473 8262
imp 9474 37
imp 38 9475
all 9476
= 2613 3692
imp 9478 103
ind 38
subst 9064 3692 1 7450 966
subst 513 2613 1 9481 5427
intro 9482
mp 9479 9480 9483
= 8328 9
inj 25 8
law 9486
+ 111 6
= 9488 1
subst 9489 8262 9 9231 966
= 1 9488
addS 17 1
law 9492
refl 9473
law 9494
subst 9491 9473 8328 9493 9495
subst 8331 9473 9 9490 9496
mp 9485 9487 9497
mp 36 966 9498
intro 9499
intro 9500
gen 9501
mp 9477 9484 9502
gen 9503
gen 9504
mp 41 9472 9505
intro 9506
+ 111 18
= 9508 1
+ 596 5
= 9510 1
+ 5046 1
+ 17 112
= 613 9513
spec 2677 17 2678
spec 9514 1 9515
= 9510 13
refl 19
law 9518
subst 9517 18 5046 5056 9519
subst 9511 9512 31 9516 9520
= 1 9510
+ 596 1
+ 111 25
= 9523 9524
spec 1591 5 1592
spec 9525 1 9526
subst 9522 19 20 9527 9519
subst 9509 19 31 9521 9528
gen 9529
gen 9530
gen 9531
mp 35 9507 9532
intro 9533
+ 17 13
+ 134 17
= 1 9536
spec 1591 1 1592
spec 2676 5 9538
refl 26
law 9540
subst 9537 26 9535 9539 9541
= 9508 112
refl 20
law 9544
subst 9543 8 13 6940 9545
subst 9509 9535 26 9542 9546
subst 9511 20 26 9547 9527
gen 9548
gen 9549
gen 9550
mp 30 9534 9551
intro 9552
+ 18 192
+ 17 8262
= 9554 9555
imp 21 9556
all 9557
+ 8 0
+ 5 3692
= 9559 9560
ind 21
+ 18 0
= 9563 1
= 18 25
= 1 2613
refl 3692
law 9567
subst 9566 3692 1 7450 9568
subst 9565 1 3692 9569 5429
add0 8
law 9571
subst 9564 8 9560 9570 9572
mp 9561 9562 9573
+ 596 6
= 9575 1
s 19
s 9510
= 9578 1
s 20
s 9508
= 9581 1
+ 17 9
+ 111 9184
= 9584 112
= 1 8276
subst 9586 8262 9 9231 8305
refl 9583
law 9588
subst 9585 9 8262 9587 9589
= 1 9584
addS 17 8
law 9592
subst 9591 9583 9580 9593 9589
subst 9582 9583 9555 9590 9594
= 9578 192
refl 9577
law 9597
subst 9596 19 20 966 9598
subst 9579 9580 9555 9595 9599
addS 18 1
law 9601
subst 9576 9577 9555 9600 9602
intro 9603
gen 9604
mp 9558 9574 9605
gen 9606
gen 9607
mp 24 9553 9608
intro 9609
+ 192 5
= 8262 9611
imp 14 9612
all 9613
= 3692 2
ind 14
= 1 6978
refl 2
law 9618
subst 9617 2 1 6007 9619
subst 9062 1 2 9620 7450
mp 9615 9616 9621
= 9184 1
s 13
+ 6 17
= 1 9625
spec 11 1 966
spec 10 5 9627
refl 9611
law 9629
subst 9626 9611 9624 9628 9630
= 9184 192
refl 9
law 9633
subst 9632 8 13 966 9634
subst 9623 9624 9611 9631 9635
subst 8277 9 9611 9636 9231
intro 9637
gen 9638
mp 9614 9622 9639
gen 9640
mp 16 9610 9641
intro 9642
+ 6 192
s 8262
= 9644 9645
imp 10 9646
all 9647
+ 192 0
= 9649 7447
ind 10
+ 6 0
= 9652 1
subst 8217 1 3692 9569 8239
add0 192
law 9655
subst 9653 192 7447 9654 9656
mp 9650 9651 9657
+ 167 6
= 9659 1
s 7
s 8278
= 9662 1
s 9
s 9184
= 9665 192
refl 9664
law 9667
subst 9666 9 8262 9587 9668
= 9662 192
refl 9661
law 9671
subst 9670 7 9 966 9672
subst 9663 9664 9645 9669 9673
addS 6 1
law 9675
subst 9660 9661 9645 9674 9676
intro 9677
gen 9678
mp 9648 9658 9679
gen 9680
mp 12 9643 9681
intro 9682
+ 0 192
= 9684 192
imp 3 9685
all 9686
= 3689 0
ind 3
mp 9688 9689 3691
+ 0 6
= 9691 1
s 2
s 6978
= 9694 192
refl 9693
law 9696
subst 9695 2 1 966 9697
addS 0 1
law 9699
subst 9692 9693 192 9698 9700
intro 9701
gen 9702
mp 9687 9690 9703
mp 4 9683 9704"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∃ n2 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))) :=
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
