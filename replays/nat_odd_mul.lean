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
* 0 1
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
= 0 8
imp 14 10
all 15
imp 16 10
= 1 8
imp 18 10
all 19
imp 20 10
imp 21 10
imp 17 22
imp 23 10
imp 13 24
imp 24 13
imp 26 10
imp 25 27
imp 28 10
all 29
all 30"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 315
= 432 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 350 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
imp 397 89
imp 868 875
all 876
imp 444 421
imp 413 878
all 879
all 880
all 881
= 17 864
imp 883 89
all 884
imp 885 89
imp 444 886
imp 868 887
all 888
all 889
+ 151 568
+ 281 571
= 891 892
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 588 899
all 900
all 901
all 902
all 903
* 17 132
+ 905 568
* 17 117
+ 907 571
= 906 908
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 588 915
all 916
all 917
all 918
all 919
+ 117 735
+ 17 737
= 921 922
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
* 477 117
+ 930 735
+ 151 737
= 931 932
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 929 939
imp 745 940
all 941
all 942
all 943
all 944
all 945
imp 360 333
= 372 117
imp 948 89
all 949
imp 950 89
imp 951 89
imp 370 952
imp 953 89
imp 366 954
imp 955 89
imp 947 956
imp 957 89
imp 958 384
all 959
= 1 69
imp 360 961
= 372 281
imp 963 89
all 964
imp 965 89
imp 966 89
imp 370 967
imp 968 89
imp 366 969
imp 970 89
imp 962 971
imp 972 89
imp 973 384
all 974
imp 842 975
imp 960 976
all 977
all 978
= 69 389
imp 980 89
all 981
imp 982 89
= 17 389
imp 984 89
all 985
imp 986 89
imp 987 89
imp 988 393
imp 983 989
imp 989 983
imp 991 89
imp 990 992
imp 993 89
all 994
all 995
imp 868 89
imp 886 997
imp 998 89
= 69 864
imp 1000 89
all 1001
imp 1002 89
imp 999 1003
imp 1003 999
hyp
= 70 69
imp 1007 89
all 1008
imp 1009 89
= 117 864
imp 1011 89
all 1012
imp 1013 89
imp 421 1014
imp 868 1015
spec 889 5 1006
spec 1016 59 1017
mp 1003 1018 1006
= 59 59
spec 1008 1 1006
refl 59
law 1022
mp 1020 1021 1023
intro 1024
mp 1010 1019 1025
mp 886 1006 1026
= 59 69
imp 1028 89
all 1029
imp 1030 89
spec 889 1 1006
spec 888 59 1032
mp 1003 1033 1006
= 64 59
spec 1029 5 1006
* 1 17
= 70 1037
spec 66 5 1006
spec 1038 1 1039
subst 961 59 64 1040 1023
mp 1035 1036 1041
intro 1042
mp 1031 1034 1043
mp 868 1027 1044
intro 1045
intro 1046
mp 1005 1006 1047
imp 983 89
imp 1049 1003
imp 1003 1049
imp 1051 89
imp 1050 1052
spec 873 59 1006
mp 1050 1006 1006
intro 1055
intro 1056
mp 1053 1054 1057
intro 1058
dne 1059
spec 873 1 1006
mp 870 1006 1006
intro 1062
intro 1063
mp 872 1061 1064
intro 1065
dne 1066
mp 868 1006 1006
intro 1068
intro 1069
mp 998 1006 1070
intro 1071
dne 1072
mp 868 1067 1073
= 153 389
imp 1075 89
all 1076
imp 1077 89
= 117 389
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1083 393
imp 1078 1084
imp 1084 1078
imp 1086 89
imp 1085 1087
imp 1088 89
spec 995 5 1006
spec 1089 1 1090
mp 990 1006 1006
intro 1092
intro 1093
mp 993 1091 1094
intro 1095
dne 1096
mp 983 1097 1006
imp 988 886
imp 886 988
imp 1100 89
imp 1099 1101
spec 873 5 1006
mp 1100 1006 1006
intro 1104
intro 1105
mp 1102 1103 1106
intro 1107
dne 1108
mp 886 1006 1006
intro 1110
intro 1111
mp 998 1006 1112
intro 1113
dne 1114
mp 886 1109 1115
mp 988 1098 1116
mp 393 1074 1117
intro 1118
mp 1049 1060 1119
intro 1120
mp 1004 1048 1121
intro 1122
gen 1123
gen 1124
intro 1125
imp 1049 975
imp 975 1049
imp 1128 89
imp 1127 1129
spec 847 59 1006
mp 1128 1006 1006
intro 1132
intro 1133
mp 1130 1131 1134
intro 1135
dne 1136
imp 360 313
= 372 132
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 370 1143
imp 1144 89
imp 366 1145
imp 1146 89
imp 1138 1147
imp 1148 89
imp 1149 384
all 1150
= 1 153
imp 360 1152
= 372 151
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 370 1158
imp 1159 89
imp 366 1160
imp 1161 89
imp 1153 1162
imp 1163 89
imp 1164 384
all 1165
imp 842 1166
imp 1151 1167
spec 978 5 1006
spec 1168 1 1169
imp 988 960
imp 960 988
imp 1172 89
imp 1171 1173
spec 847 5 1006
mp 1171 1006 1006
intro 1176
intro 1177
mp 1174 1175 1178
intro 1179
dne 1180
mp 988 1181 1006
mp 960 1170 1182
spec 847 1 1006
mp 843 1006 1006
intro 1185
intro 1186
mp 846 1184 1187
intro 1188
dne 1189
mp 840 1190 1006
mp 842 1183 1191
mp 975 1137 1192
mp 983 1193 1006
intro 1194
dne 1195
intro 1196
intro 1197
mp 990 1006 1198
spec 402 1 1006
mp 398 1006 1006
intro 1201
intro 1202
mp 401 1200 1203
intro 1204
dne 1205
mp 393 1206 1006
= 281 389
imp 1208 89
all 1209
imp 1210 89
= 371 281
imp 1212 89
all 1213
imp 1214 89
imp 1211 1215
imp 1215 1211
imp 1217 89
imp 1216 1218
spec 402 69 1006
mp 1217 1006 1006
intro 1221
intro 1222
mp 1219 1220 1223
intro 1224
dne 1225
* 359 1037
= 1227 69
spec 1213 1037 1006
* 5 117
* 359 1230
= 1231 1
* 17 371
* 117 849
= 1234 315
refl 1233
law 1236
subst 1235 371 5 1006 1237
+ 1037 1037
= 1 1234
= 1234 1
* 17 389
+ 5 5
* 117 1243
= 1244 1
+ 70 70
+ 153 153
= 1247 1
+ 1037 70
+ 1230 153
+ 1230 1
= 1250 1251
* 1 117
= 315 1253
spec 66 17 1006
spec 1254 1 1255
refl 1249
law 1257
subst 1252 70 1037 1256 1258
+ 1 153
= 1247 1260
refl 1246
law 1262
subst 1261 70 1037 1256 1263
subst 1248 1249 1239 1259 1264
* 117 8
+ 153 315
= 1266 1267
* 132 8
+ 448 450
= 1269 1270
all 1271
spec 74 17 1006
spec 1272 1 1273
spec 1268 1 1274
subst 1245 1246 1239 1265 1275
= 849 1
+ 51 51
* 1278 1
* 1278 5
= 1280 1
+ 55 55
* 51 5
+ 1283 1283
= 1284 1
+ 1 55
+ 5 1283
= 1287 8
spec 56 1 1006
refl 1286
law 1290
subst 1288 55 1 1289 1291
+ 1 1283
= 1284 1293
refl 1282
law 1295
subst 1294 55 1 1289 1296
subst 1285 1286 389 1292 1297
= 1279 1282
+ 51 5
* 1300 1
+ 55 59
= 1301 1302
all 1303
spec 80 51 1006
spec 1304 51 1305
spec 1299 1 1306
subst 1281 1282 389 1298 1307
= 849 64
= 1 1278
= 1278 1
+ 51 0
s 1312
= 1313 198
add0 51
law 1315
refl 1313
law 1317
subst 1314 1312 51 1316 1318
addS 51 0
law 1320
subst 1311 1313 359 1319 1321
refl 1278
law 1323
subst 1310 1278 359 1322 1324
refl 371
law 1326
subst 1309 359 1278 1325 1327
subst 1277 1279 389 1308 1328
subst 1235 371 389 1329 1237
subst 1241 1242 1239 1276 1330
subst 1240 1233 1239 1331 1237
* 1278 1037
* 1278 1230
= 1334 1
* 51 1037
+ 1336 1336
* 51 1230
+ 1338 1338
= 1339 1
+ 1037 1336
+ 1230 1338
= 1342 1251
spec 56 1037 1006
refl 1341
law 1345
subst 1343 1336 1037 1344 1346
+ 1 1338
= 1339 1348
refl 1337
law 1350
subst 1349 1336 1037 1344 1351
subst 1340 1341 1239 1347 1352
spec 1299 1037 1306
subst 1335 1337 1239 1353 1354
* 1 1230
= 1231 1356
refl 1227
law 1358
subst 1357 359 1278 1325 1359
subst 1232 1333 1239 1355 1360
subst 1232 1239 1233 1332 1361
subst 1232 1233 69 1238 1362
mp 1228 1229 1363
intro 1364
mp 1215 1226 1365
mp 1211 1006 1366
intro 1367
gen 1368
mp 396 1207 1369
intro 1370
dne 1371
intro 1372
mp 988 1006 1006
mp 393 1373 1374
mp 983 1006 1375
intro 1376
= 371 17
imp 1378 89
all 1379
imp 1380 89
imp 987 1381
imp 1381 987
imp 1383 89
imp 1382 1384
spec 402 5 1006
mp 1382 1006 1006
intro 1387
intro 1388
mp 1385 1386 1389
intro 1390
dne 1391
mp 987 1392 1006
* 359 64
= 1394 69
spec 1213 64 1006
* 5 17
* 359 1397
= 1398 1
* 371 5
* 849 17
= 1401 1037
refl 1400
law 1403
subst 1402 371 17 1006 1404
+ 64 64
= 1 1401
= 1401 1
* 389 5
* 1243 1
+ 59 59
= 1410 1411
spec 80 1 1006
spec 79 1 1413
spec 1412 5 1414
subst 1402 371 389 1329 1404
subst 1408 1409 1406 1415 1416
subst 1407 1400 1406 1417 1404
* 1278 64
* 1278 1397
= 1420 1
* 51 64
+ 1422 1422
* 51 1397
+ 1424 1424
= 1425 1
+ 64 1422
+ 1397 1424
+ 1397 1
= 1428 1429
spec 56 64 1006
refl 1427
law 1432
subst 1430 1422 64 1431 1433
+ 1 1424
= 1425 1435
refl 1423
law 1437
subst 1436 1422 64 1431 1438
subst 1426 1427 1406 1434 1439
spec 1299 64 1306
subst 1421 1423 1406 1440 1441
* 1 1397
= 1398 1443
refl 1394
law 1445
subst 1444 359 1278 1325 1446
subst 1399 1419 1406 1442 1447
subst 1399 1406 1400 1418 1448
subst 1399 1400 69 1405 1449
mp 1395 1396 1450
intro 1451
mp 1215 1226 1452
mp 1211 1006 1453
intro 1454
gen 1455
mp 1380 1393 1456
intro 1457
dne 1458
mp 983 1006 1459
intro 1460
mp 988 1377 1461
intro 1462
dne 1463
intro 1464
mp 991 1199 1465
intro 1466
gen 1467
gen 1468
mp 996 1126 1469
intro 1470
+ 359 1
= 1472 359
imp 1473 89
all 1474
imp 1475 89
+ 281 849
+ 51 371
= 1477 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
+ 503 69
+ 51 70
= 1486 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
= 1472 5
imp 1495 89
all 1496
imp 1497 89
= 1 281
imp 271 1499
= 339 503
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 338 1505
imp 1506 89
imp 303 1507
imp 1508 89
imp 1500 1509
imp 1510 89
imp 1511 384
all 1512
imp 1498 1513
imp 1494 1514
* 477 132
+ 1516 69
= 1517 805
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 1 503
imp 271 1525
= 339 1516
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 338 1531
imp 1532 89
imp 303 1533
imp 1534 89
imp 1526 1535
imp 1536 89
imp 1537 333
all 1538
imp 191 1539
imp 1524 1540
all 1541
spec 830 59 1006
spec 1542 51 1543
spec 1515 359 1544
+ 503 849
+ 17 371
= 1546 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
* 51 51
spec 56 51 1006
+ 17 849
+ 1555 371
= 1557 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
= 1557 1478
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
+ 117 849
= 1573 1478
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
+ 132 849
= 1581 1478
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 1573 1547
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
* 51 17
+ 1596 371
= 1546 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1595 1604
imp 1588 1605
+ 477 849
= 1607 1478
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
+ 930 849
= 1615 1597
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1595 1622
imp 1614 1623
all 1624
+ 734 849
+ 132 371
= 1626 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
* 734 117
+ 1635 849
+ 151 371
= 1636 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1595 1644
imp 1634 1645
all 1646
all 1647
= 1607 1627
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
= 1615 1637
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1595 1662
imp 1655 1663
all 1664
all 1665
all 1666
spec 945 359 1006
spec 1667 5 1668
spec 1648 51 1669
spec 1625 1 1670
spec 1606 51 1671
imp 958 89
all 1673
imp 824 89
all 1675
imp 1676 89
spec 354 5 1006
spec 1677 359 1678
= 1607 1547
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
spec 1150 1 1006
mp 958 1687 1006
= 1557 1627
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 117 371
= 1557 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1595 1703
all 1704
spec 470 359 1006
spec 1705 1 1706
spec 1704 17 1707
+ 477 371
= 1557 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1149 1716
= 1 132
imp 271 1718
= 339 477
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 338 1724
imp 1725 89
imp 303 1726
imp 1727 89
imp 1719 1728
imp 1729 89
+ 734 315
= 432 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1730 1738
all 1739
spec 554 17 1006
spec 1740 359 1741
spec 1717 1 1742
mp 958 1743 1006
mp 1695 1708 1744
subst 1686 1 51 1688 1745
mp 1588 1006 1746
intro 1747
gen 1748
mp 1674 1679 1749
intro 1750
dne 1751
mp 1580 1672 1752
imp 383 89
all 1754
spec 354 1 1006
spec 353 359 1756
= 1581 1547
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
spec 959 1 1006
mp 383 1765 1006
spec 1704 5 1707
imp 958 1695
+ 477 315
= 432 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 824 1776
all 1777
spec 554 5 1006
spec 1778 359 1779
spec 1768 1 1780
mp 383 1781 1006
mp 1703 1767 1782
subst 1764 1 51 1766 1783
mp 1580 1006 1784
intro 1785
gen 1786
mp 1755 1757 1787
intro 1788
dne 1789
mp 1572 1753 1790
subst 1565 59 59 1023 1791
subst 1554 1555 51 1556 1792
mp 1485 1545 1793
+ 359 0
= 1795 359
spec 1474 0 1006
= 1795 1
= 1 359
refl 359
law 1800
subst 1799 359 1278 1325 1801
+ 1278 0
add0 1278
law 1804
+ 1 0
= 1795 1806
refl 1795
law 1808
subst 1807 359 1278 1325 1809
subst 1798 1803 1278 1805 1810
subst 1798 1278 359 1802 1811
mp 1796 1797 1812
intro 1813
mp 1476 1794 1814
intro 1815
intro 1816
gen 1817
gen 1818
mp 979 1471 1819
intro 1820
+ 503 735
= 1822 932
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
+ 503 737
= 931 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
* 734 132
v n7
* 1839 5
+ 1838 1840
* 1839 1
+ 1516 1842
= 1841 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
+ 1516 1840
+ 17 1842
= 1851 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 1841 1852
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1859 1866
imp 1850 1867
* 1839 477
v n8
* 1870 5
+ 1869 1871
* 1870 1
+ 117 1873
= 1872 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
+ 117 1871
+ 17 1873
= 1882 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 1872 1883
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1890 1897
imp 1881 1898
all 1899
v n9
* 1901 5
+ 132 1902
* 1901 1
+ 117 1904
= 1903 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
+ 117 1902
+ 17 1904
= 1913 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
= 1903 1914
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1921 1928
imp 1912 1929
all 1930
all 1931
spec 669 132 1006
spec 1932 153 1933
spec 1900 69 1934
spec 1868 70 1935
+ 734 1840
+ 477 1842
= 1937 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
* 734 17
+ 1946 1840
* 477 17
+ 1948 1842
= 1947 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1945 1956
+ 1839 1871
= 1958 1874
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
* 1839 17
+ 1966 1871
+ 281 1873
= 1967 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1965 1975
all 1976
+ 151 1902
+ 281 1904
= 1978 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1912 1986
all 1987
all 1988
spec 903 132 1006
spec 1989 117 1990
spec 1977 17 1991
spec 1957 5 1992
mp 745 1993 1006
mp 1837 1936 1994
+ 132 1840
+ 117 1842
= 1996 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
+ 905 1840
+ 907 1842
= 2005 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2004 2013
+ 477 1871
= 2015 1874
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
* 17 477
+ 2023 1871
+ 907 1873
= 2024 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2022 2032
all 2033
+ 905 1902
+ 907 1904
= 2035 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 1912 2043
all 2044
all 2045
spec 919 132 1006
spec 2046 5 2047
spec 2034 1 2048
spec 2014 17 2049
mp 929 2050 1006
mp 1829 1995 2051
intro 2052
intro 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
mp 946 1821 2059
intro 2060
* 117 477
+ 2062 735
* 117 132
+ 2064 737
= 2063 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
* 132 734
+ 2073 1840
* 132 477
+ 2075 1842
= 2074 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
* 734 281
+ 2062 2084
= 2085 2065
imp 2086 89
all 2087
imp 2088 89
spec 2081 69 1006
* 477 69
+ 905 2091
* 477 70
+ 907 2093
= 2092 2094
spec 2087 70 1006
= 2085 1
* 17 580
+ 477 1946
* 117 2099
= 2100 1
* 17 581
+ 132 735
* 117 2103
= 2104 1
* 1 2023
+ 2106 907
* 734 153
+ 2064 2108
= 1 2109
= 2109 1
+ 907 2106
+ 2064 1
+ 1 2064
= 2113 2114
spec 15 907 1006
spec 2115 2106 2116
= 2109 2113
= 2108 1
* 477 1037
* 734 1230
= 2121 1
* 1 1948
* 5 1635
= 2124 59
* 1 734
= 737 2126
spec 66 477 1006
spec 2127 17 2128
refl 2123
law 2130
subst 2125 1948 2023 2129 2131
* 1 477
* 2133 17
* 5 734
* 2135 1
* 5 737
= 2136 2137
spec 86 1 1006
spec 85 477 2139
spec 2138 17 2140
* 571 17
* 735 117
= 2143 1253
spec 2127 1 2128
refl 2142
law 2146
subst 2144 571 2133 2145 2147
= 1 2143
* 735 1
* 734 59
= 2150 2151
* 1840 1
* 1839 59
= 2153 2154
all 2155
spec 86 477 1006
spec 2156 1 2157
spec 2152 17 2158
subst 2149 2142 2120 2159 2147
subst 2122 2142 2134 2148 2160
subst 2122 2134 2123 2141 2161
subst 2122 2123 2106 2132 2162
= 2108 737
refl 2093
law 2165
subst 2164 70 1037 1256 2166
subst 2119 2120 2106 2163 2167
refl 2094
law 2169
subst 2118 2093 2106 2168 2170
subst 2111 2112 2107 2117 2171
subst 2110 2094 2107 2172 2170
+ 2133 117
* 17 2174
+ 2135 132
* 117 2176
= 2177 1
* 17 2133
+ 2179 907
* 117 2135
+ 2181 2064
= 2182 2114
= 2181 1
* 1037 477
* 1230 1
* 5 315
= 2186 2187
spec 85 17 2139
spec 2188 477 2189
* 70 477
* 153 734
= 2192 2126
refl 2191
law 2194
subst 2193 70 1037 1256 2195
= 1 2192
* 153 1
* 117 59
= 2198 2199
* 448 1
* 132 59
= 2201 2202
all 2203
spec 86 17 1006
spec 2204 1 2205
spec 2200 477 2206
subst 2197 2191 2179 2207 2195
subst 2184 2191 2185 2196 2208
subst 2184 2185 2106 2190 2209
refl 2180
law 2211
subst 2183 2179 2106 2210 2212
+ 2135 1
* 117 2214
+ 2181 315
= 2215 2216
spec 1272 2133 1273
spec 2217 117 2218
subst 2178 2180 2107 2213 2219
= 2104 315
= 2103 1
+ 117 2133
+ 1 132
= 133 2224
spec 15 117 1006
spec 2225 2133 2226
= 2103 133
refl 581
law 2229
subst 2228 571 2133 2145 2230
subst 2222 2223 2174 2227 2231
refl 2102
law 2233
subst 2221 581 2174 2232 2234
subst 2105 2175 2107 2220 2235
subst 2105 2107 2094 2173 2236
= 2100 315
refl 2098
law 2239
subst 2238 580 581 1006 2240
subst 2101 2102 2094 2237 2241
* 5 2023
+ 2243 905
= 1 2100
* 5 477
+ 2246 132
* 17 2247
* 17 734
+ 2249 477
* 117 2250
= 2251 1
* 17 2246
+ 2253 905
* 117 2249
+ 2255 2062
+ 1 2062
= 2256 2257
= 2255 1
* 1397 477
* 907 1
* 17 315
= 2261 2262
all 2200
spec 86 5 1006
spec 2264 17 2265
spec 2263 477 2266
* 69 477
* 281 734
= 2269 2126
spec 1254 5 1255
refl 2268
law 2272
subst 2270 69 1397 2271 2273
= 1 2269
* 281 1
* 117 70
= 2276 2277
spec 2204 5 2205
spec 2278 477 2279
subst 2275 2268 2253 2280 2273
subst 2259 2268 2260 2274 2281
subst 2259 2260 2243 2267 2282
refl 2254
law 2284
subst 2258 2253 2243 2283 2285
+ 2249 1
* 117 2287
+ 2255 315
= 2288 2289
spec 1272 2246 1273
spec 2290 132 2291
subst 2252 2254 2244 2286 2292
= 2099 1
+ 132 2246
+ 477 1
+ 1 477
= 2296 2297
spec 15 132 1006
spec 2298 2246 2299
= 2099 2296
spec 2127 5 2128
refl 580
law 2303
subst 2301 568 2246 2302 2304
subst 2294 2295 2247 2300 2305
subst 2238 580 2247 2306 2240
subst 2101 2248 2244 2293 2307
subst 2245 2098 2244 2308 2240
+ 905 2243
+ 2062 1
= 2311 2257
spec 15 905 1006
spec 2312 2243 2313
= 2085 2311
= 2084 1
* 477 1397
* 734 907
= 2318 1
* 5 1948
* 17 1635
= 2321 70
refl 2320
law 2323
subst 2322 1948 2023 2129 2324
* 2246 17
* 2249 1
* 17 737
= 2327 2328
spec 2264 477 2265
spec 2329 17 2330
* 568 17
* 1946 117
= 2333 1253
refl 2332
law 2335
subst 2334 568 2246 2302 2336
= 1 2333
* 1946 1
* 734 70
= 2339 2340
spec 2156 5 2157
spec 2341 17 2342
subst 2338 2332 2317 2343 2336
subst 2319 2332 2326 2337 2344
subst 2319 2326 2320 2331 2345
subst 2319 2320 2243 2325 2346
= 2084 737
refl 2091
law 2349
subst 2348 69 1397 2271 2350
subst 2316 2317 2243 2347 2351
refl 2092
law 2353
subst 2315 2091 2243 2352 2354
subst 2097 2310 2244 2314 2355
subst 2097 2244 2098 2309 2356
subst 2097 2098 2094 2242 2357
mp 2095 2096 2358
intro 2359
mp 2089 2090 2360
intro 2361
mp 2083 1006 2362
intro 2363
gen 2364
mp 584 1006 2365
intro 2366
dne 2367
mp 2072 1006 2368
intro 2369
gen 2370
mp 587 1006 2371
intro 2372
dne 2373
intro 2374
gen 2375
gen 2376
gen 2377
gen 2378
mp 920 2061 2379
intro 2380
+ 930 2084
= 2382 1830
imp 2383 89
all 2384
imp 2385 89
spec 1848 69 1006
+ 151 2091
+ 281 2093
= 2388 2389
spec 2384 70 1006
= 2382 1
* 580 17
* 2099 117
= 2394 1
* 581 17
* 2103 117
= 2397 1
+ 503 2108
= 1 2399
= 2399 1
+ 1 2108
= 2399 2402
* 1 132
= 450 2404
spec 66 117 1006
spec 2405 17 2406
refl 2389
law 2408
subst 2403 281 907 2407 2409
subst 2401 2094 2112 2171 2410
subst 2401 2112 2107 2117 2411
subst 2400 2389 2107 2412 2409
* 2174 17
* 2176 117
= 2415 1
+ 2134 281
* 2135 117
+ 2418 503
= 2419 1
+ 2106 281
* 117 734
* 5 2422
+ 2423 503
+ 2423 1
= 2424 2425
refl 2421
law 2427
subst 2426 281 907 2407 2428
+ 1 503
= 2419 2430
= 2418 1
subst 2432 2123 2106 2132 2141
refl 2417
law 2434
subst 2431 2134 2106 2433 2435
subst 2420 2421 2107 2429 2436
* 2176 1
+ 2136 450
= 2438 2439
* 17 1839
+ 2441 5
* 2442 1
* 2441 1
+ 2444 59
= 2443 2445
all 2446
spec 80 2133 1006
spec 2447 117 2448
spec 2440 17 2449
subst 2416 2417 2107 2437 2450
= 2397 1253
refl 2396
law 2453
subst 2452 581 2174 2232 2454
subst 2398 2414 2107 2451 2455
subst 2398 2107 2389 2413 2456
= 2394 1253
refl 2393
law 2459
subst 2458 580 581 1006 2460
subst 2395 2396 2389 2457 2461
= 1 2394
* 2247 17
* 2250 117
= 2465 1
+ 2326 151
* 2249 117
+ 2468 930
= 2469 1
+ 2243 151
* 17 2422
+ 2472 930
+ 2472 1
= 2473 2474
= 571 2133
spec 66 132 1006
spec 2476 17 2477
refl 2471
law 2479
subst 2475 151 905 2478 2480
+ 1 930
= 2469 2482
= 2468 1
subst 2484 2320 2243 2325 2331
refl 2467
law 2486
subst 2483 2326 2243 2485 2487
subst 2470 2471 2244 2481 2488
* 2250 1
+ 2327 571
= 2490 2491
* 117 1839
+ 2493 5
* 2494 1
* 2493 1
+ 2496 59
= 2495 2497
all 2498
spec 80 2246 1006
spec 2499 132 2500
spec 2492 17 2501
subst 2466 2467 2244 2489 2502
subst 2458 580 2247 2306 2460
subst 2395 2464 2244 2503 2504
subst 2463 2393 2244 2505 2460
+ 1 2084
= 2382 2507
refl 2388
law 2509
subst 2508 151 905 2478 2510
subst 2392 2092 2310 2355 2511
subst 2392 2310 2244 2314 2512
subst 2392 2244 2393 2506 2513
subst 2392 2393 2389 2462 2514
mp 2390 2391 2515
intro 2516
mp 2386 2387 2517
intro 2518
mp 1850 1006 2519
intro 2520
gen 2521
mp 584 1006 2522
intro 2523
dne 2524
mp 1837 1006 2525
intro 2526
gen 2527
mp 587 1006 2528
intro 2529
dne 2530
intro 2531
gen 2532
gen 2533
gen 2534
gen 2535
mp 904 2381 2536
intro 2537
mp 1099 1006 1006
intro 2539
intro 2540
mp 1102 1103 2541
intro 2542
dne 2543
spec 876 1 1006
mp 868 2545 1006
= 371 117
imp 2547 89
all 2548
imp 2549 89
imp 421 397
imp 2550 2551
imp 444 397
imp 1381 2553
all 2554
spec 881 359 1006
spec 2555 5 2556
spec 2552 1 2557
mp 1381 2558 1393
mp 444 2559 1006
mp 397 2546 2560
intro 2561
mp 988 2544 2562
intro 2563
intro 2564
gen 2565
gen 2566
mp 890 2538 2567
intro 2568
= 450 17
imp 2570 89
all 2571
imp 2572 89
= 571 117
imp 2574 89
all 2575
imp 2576 89
= 2202 17
spec 2575 59 1006
= 2091 1
* 1948 5
= 2581 1
= 2581 64
refl 2201
law 2584
subst 2583 448 117 1006 2585
subst 2582 315 17 1006 2586
= 1 2581
* 1948 1
= 2589 2093
all 2152
spec 86 132 1006
spec 2591 5 2592
spec 2590 1 2593
subst 2588 2201 2202 2594 2585
subst 2580 2201 17 2587 2595
mp 2578 2579 2596
intro 2597
mp 2577 1006 2598
intro 2599
gen 2600
mp 412 1006 2601
intro 2602
dne 2603
mp 2573 1006 2604
intro 2605
gen 2606
mp 412 1006 2607
intro 2608
dne 2609
intro 2610
intro 2611
gen 2612
gen 2613
gen 2614
mp 882 2569 2615
intro 2616
mp 868 1067 1006
mp 399 1006 1006
intro 2619
intro 2620
mp 401 1200 2621
intro 2622
dne 2623
mp 397 2624 1006
mp 393 2618 2625
intro 2626
intro 2627
gen 2628
mp 877 2617 2629
intro 2630
imp 360 196
+ 849 1
= 2633 17
imp 2634 89
imp 370 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 366 2640
imp 2641 89
imp 2632 2642
imp 2643 89
imp 2644 89
all 2645
spec 311 1 1006
spec 310 359 2647
= 17 850
spec 1012 5 1006
* 359 17
+ 2651 51
= 1 2652
= 2652 1
imp 360 271
+ 2651 1
= 2656 117
imp 2657 89
imp 370 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 366 2663
imp 2664 89
imp 2655 2665
imp 2666 89
imp 360 270
* 359 117
+ 2669 1
= 2670 132
imp 2671 89
imp 370 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 366 2677
imp 2678 89
imp 2668 2679
imp 2680 89
imp 1149 2657
imp 2681 2682
= 2656 477
imp 2684 89
imp 370 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 366 2690
imp 2691 89
imp 2655 2692
imp 2693 89
imp 360 1718
= 372 477
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 370 2700
imp 2701 89
imp 366 2702
imp 2703 89
imp 2695 2704
imp 2705 89
= 2633 132
imp 2706 2707
imp 2694 2708
all 2709
= 282 734
imp 2711 89
imp 280 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 276 2717
imp 2718 89
imp 272 2719
imp 2720 89
= 1 477
imp 270 2722
= 316 734
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 255 2728
imp 2729 89
imp 276 2730
imp 2731 89
imp 2723 2732
imp 2733 89
= 256 477
imp 2734 2735
imp 2721 2736
all 2737
all 2738
spec 542 17 1006
spec 2739 359 2740
spec 2710 5 2741
spec 2683 1 2742
mp 2667 2743 1006
mp 958 2744 1006
= 2652 2656
imp 1083 1151
imp 1151 1083
imp 2748 89
imp 2747 2749
spec 847 17 1006
mp 2747 1006 1006
intro 2752
intro 2753
mp 2750 2751 2754
intro 2755
dne 2756
mp 1083 2757 1006
spec 1150 1 2758
mp 958 2759 1006
refl 1
law 2761
subst 361 1 51 2760 2762
refl 850
law 2764
subst 2746 51 1 2763 2765
subst 2654 2633 17 2745 2766
subst 2653 850 17 2767 2765
mp 2649 2650 2768
intro 2769
mp 1014 1006 2770
intro 2771
gen 2772
mp 1674 1679 2773
intro 2774
dne 2775
mp 886 1006 2776
intro 2777
gen 2778
mp 2646 2648 2779
intro 2780
dne 2781
intro 2782
mp 869 1006 2783
refl 5
law 2785
subst 333 5 864 1006 2786
spec 862 1 1006
subst 840 864 5 2787 2788
mp 988 1006 2789
intro 2790
gen 2791
mp 867 1006 2792
intro 2793
dne 2794
intro 2795
mp 870 2784 2796
intro 2797
gen 2798
mp 874 2631 2799
intro 2800
spec 856 1 1006
imp 861 855
imp 855 861
imp 2804 89
imp 2803 2805
spec 402 864 1006
mp 2803 1006 1006
intro 2808
intro 2809
mp 2806 2807 2810
intro 2811
dne 2812
mp 861 2813 1006
mp 855 2802 2814
intro 2815
gen 2816
mp 863 2801 2817
intro 2818
= 371 2652
imp 2820 89
spec 853 5 1006
spec 2821 1 2822
mp 851 2823 1006
mp 89 1006 2824
intro 2825
gen 2826
mp 853 1006 2827
intro 2828
dne 2829
intro 2830
gen 2831
mp 857 2819 2832
intro 2833
imp 209 89
s 2652
+ 2836 1
= 2837 2652
imp 2838 89
all 2839
imp 2840 89
spec 186 850 1006
+ 2652 1
= 2843 2652
imp 2844 89
all 2845
imp 2846 89
+ 2669 51
s 2848
+ 2849 1
= 2850 2848
imp 2851 89
all 2852
imp 2853 89
+ 2848 1
= 2855 5
imp 2856 89
all 2857
imp 2858 89
= 2850 5
imp 2860 89
all 2861
imp 2862 89
imp 2859 2863
imp 2854 2864
* 359 132
+ 2866 51
s 2867
+ 2868 1
= 2869 17
imp 2870 89
all 2871
imp 2872 89
= 2869 5
imp 2874 89
all 2875
imp 2876 89
imp 113 2877
imp 2873 2878
all 2879
s 850
spec 130 2881 1006
spec 2880 850 2882
spec 2865 850 2883
* 359 173
+ 2885 1
= 2886 2652
imp 2887 89
all 2888
imp 2889 89
= 2837 2885
imp 2891 89
all 2892
imp 2893 89
* 359 233
= 2850 2895
imp 2896 89
all 2897
imp 2898 89
+ 2895 1
= 2900 5
imp 2901 89
all 2902
imp 2903 89
imp 2904 2863
imp 2899 2905
* 359 6
spec 2880 2907 2882
spec 2906 850 2908
= 2881 2907
= 2836 1
imp 2911 2863
spec 115 2881 1006
spec 2912 2907 2913
+ 51 1243
+ 51 2915
= 1 2885
= 2885 1
* 1278 1300
+ 51 17
* 1278 2920
= 2921 1
+ 1300 1300
+ 2920 2920
= 2924 1
+ 5 1300
+ 51 2926
+ 17 2920
+ 51 2928
= 2929 221
+ 17 221
+ 51 25
= 2931 2932
+ 117 8
+ 5 118
= 2934 2935
all 2936
spec 34 5 1006
spec 2937 51 2938
spec 2933 5 2939
refl 2927
law 2941
subst 2930 2926 2915 2940 2942
+ 2920 1
= 2944 2932
+ 1300 1
+ 51 8
= 2946 2947
all 2948
spec 23 51 1006
spec 2949 5 2950
spec 2945 1300 2951
subst 2925 2927 2916 2943 2952
* 51 1300
+ 2954 2954
* 51 2920
+ 2956 2956
= 2957 1
+ 1300 2954
+ 2920 2956
= 2960 2944
= 2956 1
+ 1555 1283
+ 1555 1596
= 2964 1
+ 51 1283
+ 51 1596
= 2967 221
spec 56 5 1006
refl 2966
law 2970
subst 2968 1283 5 2969 2971
+ 1 1596
= 2964 2973
refl 2963
law 2975
subst 2974 1555 51 1556 2976
subst 2965 2966 1300 2972 2977
* 51 221
+ 1555 55
= 2979 2980
* 51 8
+ 1283 55
= 2982 2983
all 2984
spec 74 51 1006
spec 2985 51 2986
spec 2981 5 2987
subst 2962 2963 1300 2978 2988
refl 2959
law 2990
subst 2961 2954 1300 2989 2991
+ 1 2956
= 2957 2993
refl 2955
law 2995
subst 2994 2954 1300 2989 2996
subst 2958 2959 2923 2992 2997
spec 1299 1300 1306
subst 2922 2955 2923 2998 2999
subst 2922 2923 2916 2953 3000
* 1278 6
* 1278 173
= 3003 1279
= 173 1
+ 5 51
= 25 42
spec 15 5 1006
spec 3007 51 3008
+ 17 51
= 1 3010
= 3010 1
+ 5 0
s 3013
+ 17 0
s 3015
= 3016 198
add0 5
law 3018
refl 3014
law 3020
subst 3017 3013 5 3019 3021
addS 5 0
law 3023
subst 3012 3014 6 3022 3024
refl 3006
law 3026
subst 3011 3006 6 3025 3027
subst 3005 3006 1300 3009 3028
refl 3002
law 3030
subst 3004 6 1300 3029 3031
* 1 173
= 2885 3033
refl 2907
law 3035
subst 3034 359 1278 1325 3036
subst 2918 3002 2919 3032 3037
subst 2918 2919 2916 3001 3038
subst 2917 2907 2916 3039 3036
+ 2915 51
+ 17 17
+ 51 3042
+ 3043 51
= 3044 1
+ 1243 51
+ 51 3046
+ 3042 51
+ 51 3048
= 3049 221
= 3048 1
+ 5 3006
+ 17 3010
= 3053 25
refl 3052
law 3055
subst 3054 3006 1300 3009 3056
+ 3042 1
+ 17 25
= 3058 3059
= 164 2934
all 3061
spec 23 5 1006
spec 3062 5 3063
spec 3060 51 3064
subst 3051 3052 2926 3057 3065
subst 3051 2926 2915 2940 3066
refl 3047
law 3068
subst 3050 3046 2915 3067 3069
+ 3043 1
+ 51 3058
= 3071 3072
spec 2949 1243 2950
spec 3073 51 3074
subst 3045 3047 2916 3070 3075
s 2915
= 1 3044
+ 2915 0
s 3079
+ 3043 0
s 3081
= 3082 198
add0 2915
law 3084
refl 3080
law 3086
subst 3083 3079 2915 3085 3087
addS 2915 0
law 3089
subst 3045 3080 3077 3088 3090
refl 3041
law 3092
subst 3078 3041 3077 3091 3093
= 2836 198
+ 1 51
= 2652 3096
= 2651 1
* 1278 17
= 3099 1
+ 1596 1596
= 3101 1
+ 17 1596
= 3103 25
refl 1287
law 3105
subst 3104 1283 5 2969 3106
= 3101 2973
refl 1284
law 3109
subst 3108 1283 5 2969 3110
subst 3102 1287 1243 3107 3111
spec 1299 5 1306
subst 3100 1284 1243 3112 3113
= 2651 1037
refl 849
law 3116
subst 3115 359 1278 1325 3117
subst 3098 1280 1243 3114 3118
subst 3097 849 1243 3119 2765
subst 2654 3046 2915 3067 3120
refl 2881
law 3122
subst 3095 850 2915 3121 3123
subst 2911 3077 3041 3094 3124
subst 2911 3041 2916 3076 3125
subst 2911 2916 2907 3040 3126
mp 2910 2914 3127
mp 2894 2909 3128
= 2633 2652
imp 3130 89
all 3131
imp 3132 89
= 2886 849
imp 3134 89
all 3135
imp 3136 89
= 2900 2651
imp 3138 89
all 3139
imp 3140 89
= 2656 5
imp 3142 89
all 3143
imp 3144 89
imp 3145 2904
imp 3141 3146
* 359 475
+ 3148 1
= 3149 17
imp 3150 89
all 3151
imp 3152 89
= 3149 5
imp 3154 89
all 3155
imp 3156 89
imp 113 3157
imp 3153 3158
all 3159
spec 130 2907 1006
spec 3160 371 3161
spec 3147 850 3162
= 498 5
imp 3164 89
all 3165
imp 3166 89
= 2900 849
imp 3168 89
all 3169
imp 3170 89
imp 3167 3171
imp 1476 3172
= 2656 849
imp 3174 89
all 3175
imp 3176 89
imp 113 3177
imp 1476 3178
all 3179
= 1472 117
imp 3181 89
all 3182
imp 3183 89
= 2656 153
imp 3185 89
all 3186
imp 3187 89
imp 113 3188
imp 3184 3189
all 3190
all 3191
spec 162 359 1006
spec 3192 359 3193
spec 3180 6 3194
spec 3173 1 3195
spec 97 359 1006
mp 1476 3196 3197
spec 473 1 1006
spec 472 5 3199
mp 2835 3200 1006
mp 191 3198 3201
mp 3137 3163 3202
imp 1277 3145
spec 115 371 1006
spec 3204 850 3205
mp 851 3206 1006
mp 3133 3203 3207
mp 2890 3129 3208
mp 2841 2884 3209
spec 97 850 1006
mp 2847 3210 3211
mp 2841 2842 3212
mp 89 1006 3213
intro 3214
s 2651
+ 3216 1
= 3217 2651
imp 3218 89
all 3219
imp 3220 89
spec 186 849 1006
= 2656 2651
imp 3223 89
all 3224
imp 3225 89
s 2669
+ 3227 1
= 3228 2669
imp 3229 89
all 3230
imp 3231 89
= 2670 5
imp 3233 89
all 3234
imp 3235 89
= 3228 5
imp 3237 89
all 3238
imp 3239 89
imp 3236 3240
imp 3232 3241
s 2866
+ 3243 1
= 3244 17
imp 3245 89
all 3246
imp 3247 89
= 3244 5
imp 3249 89
all 3250
imp 3251 89
imp 113 3252
imp 3248 3253
all 3254
s 849
spec 130 3256 1006
spec 3255 849 3257
spec 3242 849 3258
= 2633 2651
imp 3260 89
all 3261
imp 3262 89
= 3217 849
imp 3264 89
all 3265
imp 3266 89
= 3228 2651
imp 3268 89
all 3269
imp 3270 89
imp 3145 3240
imp 3271 3272
spec 3255 371 3257
spec 3273 849 3274
= 3256 371
= 3216 1
imp 3277 3240
spec 115 3256 1006
spec 3278 371 3279
= 1 849
subst 3281 371 850 1006 1327
subst 2653 850 2915 3121 2765
s 1243
= 1 3048
+ 1243 0
s 3286
+ 3042 0
s 3288
= 3289 198
add0 1243
law 3291
refl 3287
law 3293
subst 3290 3286 1243 3292 3294
addS 1243 0
law 3296
subst 3051 3287 3284 3295 3297
refl 3046
law 3299
subst 3285 3046 3284 3298 3300
= 3216 198
refl 3256
law 3303
subst 3302 849 1243 3119 3304
subst 3277 3284 3046 3301 3305
subst 3277 3046 2915 3067 3306
subst 3277 2915 850 3283 3307
subst 3277 850 371 3282 3308
mp 3276 3280 3309
mp 3267 3275 3310
spec 3180 1 3194
spec 3179 5 3312
mp 1476 3313 3197
mp 209 3314 1006
mp 3263 3311 3315
mp 3221 3259 3316
spec 97 849 1006
mp 3226 3317 3318
mp 3221 3222 3319
mp 89 1006 3320
intro 3321
mp 2835 3215 3322
intro 3323
dne 3324
intro 3325
gen 3326
gen 3327
mp 854 2834 3328
intro 3329
imp 958 385
spec 387 5 1006
spec 3331 1 3332
mp 383 3333 1006
mp 1383 1006 1006
intro 3335
intro 3336
mp 1385 1386 3337
intro 3338
dne 3339
imp 196 1381
imp 1381 196
imp 3342 89
imp 3341 3343
imp 196 2550
imp 2550 196
imp 3346 89
imp 3345 3347
imp 3348 89
imp 958 3349
= 70 132
imp 3351 89
all 3352
imp 3353 89
imp 196 3354
imp 3354 196
imp 3356 89
imp 3355 3357
imp 3358 89
imp 824 3359
all 3360
spec 802 5 1006
spec 3361 359 3362
spec 3350 1 3363
mp 383 3364 1006
mp 3341 1006 1006
intro 3366
intro 3367
mp 3344 3365 3368
intro 3369
dne 3370
mp 196 3371 1006
mp 1381 3340 3372
mp 987 1006 3373
intro 3374
mp 197 3334 3375
intro 3376
gen 3377
intro 3378
mp 843 1006 3379
= 0 51
= 221 51
imp 3382 89
all 3383
imp 3384 89
= 0 1
imp 3386 89
imp 225 3387
spec 194 0 1006
spec 3388 51 3389
spec 231 0 1006
mp 3385 3390 3391
imp 958 196
all 3393
imp 987 3394
imp 3394 987
imp 3396 89
imp 3395 3397
spec 838 5 1006
mp 3395 1006 1006
intro 3400
intro 3401
mp 3398 3399 3402
intro 3403
dne 3404
mp 987 3405 1006
spec 3393 1 3406
mp 383 3407 1006
subst 361 1 0 3408 2762
subst 3386 1 51 1766 3409
mp 3381 3392 3410
mp 89 1006 3411
intro 3412
gen 3413
mp 1755 1757 3414
intro 3415
dne 3416
intro 3417
intro 3418
mp 844 3380 3419
intro 3420
gen 3421
mp 848 3330 3422
intro 3423
+ 0 371
= 1557 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
+ 117 69
+ 0 70
= 3433 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 350 196
all 3442
imp 225 3443
imp 3441 3444
spec 830 1 1006
spec 829 0 3446
spec 3445 359 3447
imp 397 3432
spec 600 359 1006
spec 3449 1 3450
mp 397 3451 1207
mp 3432 3448 3452
= 1278 359
spec 364 51 1006
mp 3454 3455 1802
intro 3456
mp 366 3453 3457
intro 3458
mp 834 1006 3459
imp 3432 397
spec 446 359 1006
spec 3461 1 3462
= 1573 3425
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
spec 3393 1 1006
mp 383 3471 1006
subst 1764 1 0 3472 1783
mp 3470 1006 3473
intro 3474
gen 3475
mp 1755 1757 3476
intro 3477
dne 3478
mp 3432 3463 3479
mp 397 2624 3480
intro 3481
mp 835 3460 3482
intro 3483
gen 3484
mp 839 3424 3485
intro 3486
= 498 17
imp 3488 89
all 3489
imp 3490 89
= 174 132
imp 3492 89
all 3493
imp 3494 89
imp 280 109
imp 3495 3496
imp 657 3497
all 3498
spec 647 5 1006
spec 3499 1 3500
spec 645 17 3501
+ 477 153
= 3503 544
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
+ 734 450
= 449 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
+ 734 448
= 3519 451
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 458
imp 3518 3527
+ 117 737
= 2103 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 2103 922
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 929 3543
imp 3536 3544
all 3545
all 3546
spec 669 5 1006
spec 3547 1 3548
spec 667 117 3549
spec 3528 17 3550
imp 270 1718
= 316 477
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 255 3557
imp 3558 89
imp 276 3559
imp 3560 89
imp 3552 3561
imp 3562 89
= 459 3511
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3563 3570
imp 271 2722
= 339 734
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 338 3577
imp 3578 89
imp 303 3579
imp 3580 89
imp 3572 3581
imp 3582 89
+ 1839 315
= 432 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3583 3591
all 3592
spec 554 117 1006
spec 3593 5 3594
spec 3571 1 3595
mp 824 3596 1006
mp 1776 3551 3597
mp 3510 3598 1006
mp 551 3502 3599
mp 821 1006 1006
intro 3601
intro 3602
mp 823 1006 3603
intro 3604
dne 3605
= 221 233
imp 3607 89
all 3608
imp 3609 89
= 221 475
imp 3611 89
all 3612
imp 3613 89
= 476 5
imp 3615 89
all 3616
imp 3617 89
imp 3618 225
imp 3614 3619
imp 113 225
imp 303 3621
all 3622
spec 130 51 1006
spec 3623 173 3624
spec 3620 5 3625
= 2 117
imp 3627 89
all 3628
imp 3629 89
imp 102 231
spec 180 0 1006
spec 3631 17 3632
spec 102 17 1006
mp 3630 3633 3634
mp 3610 3626 3635
mp 3491 3636 1006
mp 303 3606 3637
mp 338 1006 1006
intro 3639
intro 3640
mp 819 3638 3641
intro 3642
dne 3643
mp 338 3600 3644
mp 3491 3645 1006
intro 3646
gen 3647
intro 3648
intro 3649
gen 3650
gen 3651
gen 3652
mp 831 3487 3653
intro 3654
+ 132 153
= 3656 433
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
+ 0 450
= 459 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 421
spec 446 5 1006
spec 3672 17 3673
+ 477 448
= 3675 451
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
+ 17 568
= 3683 581
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 657 3690
all 3691
spec 470 5 1006
spec 3692 1 3693
spec 468 17 3694
+ 477 450
= 459 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 327 3703
spec 1740 5 1741
spec 3704 1 3705
mp 350 3706 1006
mp 551 3695 3707
subst 3682 1 0 1006 3708
mp 3663 3674 3709
intro 3710
mp 795 1006 3711
imp 270 196
= 316 0
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 255 3718
imp 3719 89
imp 276 3720
imp 3721 89
imp 3713 3722
imp 3723 89
imp 3724 89
all 3725
imp 787 89
all 3727
imp 3728 89
spec 354 0 1006
spec 3729 5 3730
= 117 0
imp 3732 196
= 221 132
imp 3734 89
all 3735
imp 3736 89
+ 450 5
= 3738 0
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 280 3743
imp 3744 89
imp 3737 3745
imp 3746 89
imp 3733 3747
imp 3748 89
imp 3749 196
spec 789 17 1006
spec 3750 1 3751
mp 3724 3752 1006
= 3675 3664
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 109
imp 109 3760
imp 3762 89
imp 3761 3763
= 17 132
imp 3732 3765
= 498 132
imp 3767 89
all 3768
imp 3769 89
+ 450 117
= 3771 477
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3737 3778
imp 3779 89
imp 3766 3780
imp 3781 89
+ 734 568
+ 0 571
= 3783 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 519
imp 519 3791
imp 3793 89
imp 3792 3794
imp 3795 89
imp 3749 3796
imp 3782 3797
= 5 477
imp 698 3799
= 709 734
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 708 3805
imp 3806 89
imp 704 3807
imp 3808 89
imp 3800 3809
imp 3810 89
imp 698 196
= 722 0
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 512 3817
imp 3818 89
imp 704 3819
imp 3820 89
imp 3812 3821
imp 3822 89
+ 1839 735
+ 0 737
= 3824 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 109
imp 109 3832
imp 3834 89
imp 3833 3835
imp 3836 89
imp 3823 3837
imp 3811 3838
all 3839
= 477 0
= 5 734
imp 3841 3842
= 221 734
imp 3844 89
all 3845
imp 3846 89
= 174 734
imp 3848 89
all 3849
imp 3850 89
+ 737 17
= 3852 1839
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3847 3859
imp 3860 89
imp 3843 3861
imp 3862 89
imp 3841 333
= 7 734
imp 3865 89
all 3866
imp 3867 89
+ 737 5
= 3869 117
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3847 3876
imp 3877 89
imp 3864 3878
imp 3879 89
+ 1870 1840
+ 132 1842
= 3881 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 109
imp 109 3889
imp 3891 89
imp 3890 3892
imp 3893 89
imp 3880 3894
imp 3863 3895
all 3896
all 3897
= 734 0
imp 3899 699
= 221 1839
imp 3901 89
all 3902
imp 3903 89
= 174 1839
imp 3905 89
all 3906
imp 3907 89
+ 1842 17
= 3909 132
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3904 3916
imp 3917 89
imp 3900 3918
imp 3919 89
imp 3899 333
= 7 1839
imp 3922 89
all 3923
imp 3924 89
+ 1842 5
= 3926 117
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 3904 3933
imp 3934 89
imp 3921 3935
imp 3936 89
+ 132 1873
= 2015 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 109
imp 109 3945
imp 3947 89
imp 3946 3948
imp 3949 89
imp 3937 3950
imp 3920 3951
all 3952
all 3953
all 3954
spec 756 17 1006
spec 3955 117 3956
spec 3898 0 3957
spec 3840 5 3958
spec 3798 1 3959
mp 770 3960 1006
mp 3724 3961 1006
mp 3761 1006 1006
intro 3963
intro 3964
mp 3764 3962 3965
intro 3966
dne 3967
= 315 132
imp 3969 89
all 3970
imp 3971 89
= 450 5
imp 3973 89
all 3974
imp 3975 89
= 3683 3784
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3976 3983
spec 600 17 1006
spec 3984 117 3985
mp 3972 3986 1006
mp 3760 3968 3987
subst 519 1 0 3753 3988
mp 271 1006 3989
intro 3990
gen 3991
mp 3726 3731 3992
intro 3993
dne 3994
intro 3995
mp 796 3712 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
mp 803 3655 4002
intro 4003
= 0 0
imp 271 4005
+ 70 0
= 4007 0
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 303 4012
imp 4013 89
imp 303 4014
imp 4015 89
imp 4006 4016
imp 4017 89
= 759 0
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 642 4023
imp 4024 89
imp 276 4025
imp 4026 89
imp 272 4027
imp 4028 89
imp 3724 109
imp 4029 4030
imp 3732 271
+ 450 17
= 4033 0
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 3495 4038
imp 4039 89
imp 3737 4040
imp 4041 89
imp 4032 4042
imp 4043 89
imp 3749 109
imp 4044 4045
all 4046
all 4031
all 4048
spec 775 0 1006
spec 4049 5 4050
spec 4047 1 4051
spec 4031 0 4052
mp 787 4053 1006
refl 0
law 4055
intro 4056
mp 4006 1006 4057
mp 303 1006 1006
* 5 0
+ 4060 0
= 4061 0
spec 4009 0 1006
* 17 0
+ 4064 0
= 4065 1
+ 0 0
add0 0
law 4068
= 4065 1806
mul0 5
law 4071
refl 4061
law 4073
subst 4070 4060 0 4072 4074
subst 4066 4067 0 4069 4075
mp 4062 4063 4076
intro 4077
mp 4011 4059 4078
intro 4079
intro 4080
mp 4015 4058 4081
intro 4082
mp 4018 4054 4083
intro 4084
gen 4085
gen 4086
mp 790 4004 4087
intro 4088
imp 270 89
imp 3770 761
imp 4091 89
= 4033 477
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 3495 4097
imp 4098 89
= 117 17
imp 502 4094
imp 4101 89
imp 4100 89
imp 109 4103
= 476 477
imp 4105 89
all 4106
imp 4107 89
+ 448 117
= 4109 477
imp 4110 89
imp 4108 4111
imp 4112 89
+ 478 1
= 4114 734
imp 4115 89
all 4116
imp 4117 89
+ 1948 132
= 4119 734
imp 4120 89
imp 4118 4121
imp 4122 89
+ 568 1
= 4124 734
imp 4125 89
imp 3868 4126
imp 4127 89
= 132 1
imp 4129 89
imp 37 4130
imp 4131 89
imp 4128 4132
imp 4123 4133
s 734
+ 4135 1
= 4136 1839
imp 4137 89
all 4138
imp 4139 89
+ 1635 477
= 4141 1839
imp 4142 89
imp 4140 4143
imp 4144 89
+ 735 1
= 4146 1839
imp 4147 89
imp 3925 4148
imp 4149 89
= 477 1
imp 4151 89
imp 518 4152
imp 4153 89
imp 4150 4154
imp 4145 4155
all 4156
= 498 1870
imp 4158 89
all 4159
imp 4160 89
* 1839 132
+ 4162 17
= 4163 1870
imp 4164 89
imp 4161 4165
imp 4166 89
= 7 1870
imp 4168 89
all 4169
imp 4170 89
+ 1840 1
= 4172 1870
imp 4173 89
imp 4171 4174
imp 4175 89
= 132 5
imp 4177 520
imp 4178 89
imp 4176 4179
imp 4167 4180
all 4181
all 4182
= 498 1901
imp 4184 89
all 4185
imp 4186 89
* 1870 117
+ 4188 17
= 4189 1901
imp 4190 89
imp 4187 4191
imp 4192 89
= 7 1901
imp 4194 89
all 4195
imp 4196 89
+ 1871 1
= 4198 1901
imp 4199 89
imp 4197 4200
imp 4201 89
imp 4202 522
imp 4193 4203
all 4204
all 4205
all 4206
v n10
= 504 4208
imp 4209 89
imp 502 4210
imp 4211 89
= 513 4208
imp 4213 89
imp 512 4214
imp 4215 89
imp 4216 522
imp 4212 4217
all 4218
all 4219
all 4220
all 4221
spec 529 477 1006
spec 4222 132 4223
spec 4207 5 4224
spec 4183 117 4225
spec 4157 1 4226
spec 4134 17 4227
mp 4113 4228 1006
mp 4102 4229 1006
mp 4100 1006 1006
intro 4231
intro 4232
mp 4104 4230 4233
intro 4234
dne 4235
intro 4236
mp 502 1006 1006
mp 4093 4238 1006
intro 4239
mp 4102 4237 4240
mp 4100 1006 4241
intro 4242
gen 4243
mp 4095 1006 4244
intro 4245
dne 4246
intro 4247
mp 4096 1006 1006
intro 4249
intro 4250
mp 4098 1006 4251
intro 4252
dne 4253
mp 4096 4248 4254
intro 4255
mp 3495 1006 1006
intro 4257
intro 4258
mp 4098 1006 4259
intro 4260
dne 4261
mp 3495 4256 4262
intro 4263
= 5 132
imp 3732 4265
imp 3737 4099
imp 4267 89
imp 4266 4268
mp 4267 1006 1006
intro 4270
intro 4271
mp 4269 1006 4272
intro 4273
dne 4274
= 0 117
imp 4276 89
= 2 132
imp 4278 89
all 4279
imp 4280 89
imp 3387 225
imp 102 4282
spec 215 0 1006
spec 4283 117 4284
spec 102 117 1006
mp 4281 4285 4286
subst 196 0 117 1006 4056
mp 3732 1006 4288
intro 4289
mp 4277 4287 4290
mp 3737 4275 4291
mp 4099 4264 4292
intro 4293
mp 3770 1006 1006
mp 760 4295 1006
intro 4296
mp 4092 4294 4297
mp 37 1006 4298
intro 4299
gen 4300
mp 762 1006 4301
intro 4302
dne 4303
intro 4304
mp 763 1006 1006
intro 4306
intro 4307
mp 765 1006 4308
intro 4309
dne 4310
mp 763 4305 4311
intro 4312
mp 642 1006 1006
intro 4314
intro 4315
mp 765 1006 4316
intro 4317
dne 4318
mp 642 4313 4319
intro 4320
mp 767 1006 1006
intro 4322
intro 4323
mp 769 1006 4324
intro 4325
dne 4326
= 0 17
imp 4328 89
spec 4283 17 4284
mp 3630 4330 3634
subst 196 0 17 1006 4056
mp 270 1006 4332
intro 4333
mp 4329 4331 4334
mp 276 4327 4335
mp 766 4321 4336
mp 109 1006 4337
intro 4338
mp 314 1006 1006
intro 4340
intro 4341
mp 326 1006 4342
intro 4343
dne 4344
mp 270 4345 1006
subst 361 1 117 4346 2762
mp 758 1006 1006
intro 4348
intro 4349
mp 769 1006 4350
intro 4351
dne 4352
mp 270 4353 1006
subst 519 117 1 4347 4354
mp 109 1006 4355
intro 4356
mp 4090 4339 4357
intro 4358
dne 4359
intro 4360
intro 4361
gen 4362
gen 4363
gen 4364
gen 4365
mp 776 4089 4366
intro 4367
imp 698 89
= 1996 1852
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
= 498 734
imp 4377 89
all 4378
imp 4379 89
imp 3868 519
imp 4380 4381
imp 4376 4382
imp 3925 109
imp 3908 4384
imp 1890 4385
all 4386
spec 647 132 1006
spec 4387 5 4388
spec 4383 1 4389
= 736 922
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
+ 477 737
= 921 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
+ 734 1842
= 1996 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
= 1937 1852
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 4376
imp 4413 4421
= 2015 1883
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 1890 4429
imp 2022 4430
all 4431
spec 1932 5 1933
spec 4432 117 4433
spec 4422 1 4434
imp 3841 1718
= 3869 477
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 3868 4441
imp 4442 89
imp 3847 4443
imp 4444 89
imp 4436 4445
imp 4446 89
+ 17 1840
= 4448 4406
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4447 4455
spec 3593 132 3594
spec 4456 5 4457
mp 720 4458 1006
mp 4405 4435 4459
+ 477 1840
= 4461 1852
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 4420
imp 1945 4469
= 1958 1883
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 1890 4477
imp 1965 4478
all 4479
spec 1932 117 1933
spec 4480 17 4481
spec 4470 1 4482
mp 745 4483 1006
+ 17 735
= 4485 738
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
+ 117 1840
= 4493 1852
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
= 4448 1997
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4500 4507
+ 17 1871
= 4509 1874
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 1890 4516
all 4517
spec 470 132 1006
spec 4518 1 4519
spec 4508 17 4520
imp 3841 313
= 3869 132
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 3868 4527
imp 4528 89
imp 3847 4529
imp 4530 89
imp 4522 4531
imp 4532 89
= 4448 1938
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4533 4540
spec 1740 132 1741
spec 4541 1 4542
mp 733 4543 1006
mp 4492 4521 4544
mp 3543 4484 4545
mp 4397 4460 4546
mp 929 4390 4547
mp 717 1006 1006
intro 4549
intro 4550
mp 719 1006 4551
intro 4552
dne 4553
= 0 132
imp 4555 89
= 2 477
imp 4557 89
all 4558
imp 4559 89
spec 4283 132 4284
spec 102 132 1006
mp 4560 4561 4562
subst 196 0 132 1006 4056
mp 698 1006 4564
intro 4565
mp 4556 4563 4566
mp 704 4554 4567
mp 708 1006 1006
intro 4569
intro 4570
mp 715 4568 4571
intro 4572
dne 4573
mp 708 4548 4574
mp 730 1006 1006
intro 4576
intro 4577
mp 732 1006 4578
intro 4579
dne 4580
mp 704 4581 4567
mp 512 1006 1006
intro 4583
intro 4584
mp 728 4582 4585
intro 4586
dne 4587
mp 512 4575 4588
mp 109 1006 4589
intro 4590
mp 721 1006 1006
intro 4592
intro 4593
mp 732 1006 4594
intro 4595
dne 4596
mp 698 4597 1006
subst 361 1 17 4598 2762
+ 477 681
+ 132 48
= 4600 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 4100
imp 4100 4608
imp 4610 89
imp 4609 4611
+ 734 681
= 4613 683
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 4129
imp 4129 4620
imp 4622 89
imp 4621 4623
imp 4624 89
spec 696 117 1006
spec 4625 17 4626
mp 4609 1006 1006
intro 4628
intro 4629
mp 4612 4627 4630
intro 4631
dne 4632
+ 734 69
+ 477 70
= 4634 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
subst 4642 132 0 1006 1006
mp 4608 4633 4643
subst 4129 17 1 4599 4644
mp 700 1006 1006
intro 4646
intro 4647
mp 719 1006 4648
intro 4649
dne 4650
mp 698 4651 1006
subst 519 117 1 4645 4652
mp 109 1006 4653
intro 4654
mp 4369 4591 4655
intro 4656
dne 4657
intro 4658
mp 746 1006 4659
= 921 738
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 736 3529
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
= 1937 3882
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4376 4420
imp 4681 4682
spec 4480 5 4481
spec 4683 17 4684
= 4448 3882
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4376 4692
spec 4518 5 4519
spec 4693 117 4694
mp 4405 4695 4459
mp 4674 4685 4696
subst 333 5 1 1006 2786
subst 4540 1 5 4698 4544
mp 4667 4697 4699
intro 4700
mp 747 4660 4701
intro 4702
intro 4703
intro 4704
gen 4705
gen 4706
gen 4707
gen 4708
gen 4709
mp 757 4368 4710
intro 4711
* 0 17
+ 132 4713
= 4714 1
= 682 1
add0 17
law 4717
= 682 118
spec 49 1 1006
refl 683
law 4721
subst 4719 48 0 4720 4722
subst 4716 3015 17 4718 4723
subst 4715 683 17 4724 1006
= 1 4714
+ 117 0
add0 117
law 4728
= 4714 133
spec 49 5 1006
refl 682
law 4732
subst 4730 681 0 4731 4733
subst 4715 4727 117 4729 4734
subst 4726 682 117 4735 4733
subst 4129 682 17 4725 4736
mp 4100 1006 4737
intro 4738
gen 4739
mp 686 1006 4740
intro 4741
dne 4742
mp 37 1006 4743
intro 4744
gen 4745
mp 689 1006 4746
intro 4747
dne 4748
intro 4749
mp 691 1006 4750
+ 132 681
= 4752 683
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
+ 17 681
= 4760 683
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
spec 679 0 1006
spec 4767 5 4768
subst 4759 5 1 1006 4769
intro 4770
mp 692 4751 4771
intro 4772
gen 4773
gen 4774
mp 697 4712 4775
intro 4776
+ 5 4064
+ 5 70
= 4778 4779
imp 4780 89
all 4781
imp 4782 89
spec 676 0 1006
+ 1 4060
= 4785 4785
spec 4781 0 1006
refl 4785
law 4788
mp 4786 4787 4789
intro 4790
mp 4783 4784 4791
intro 4792
gen 4793
gen 4794
mp 680 4777 4795
intro 4796
= 4461 3882
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
+ 477 1873
= 1958 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
+ 1870 1902
+ 734 1904
= 4812 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
* 1870 138
+ 1839 4821
= 4822 4804
imp 4823 89
all 4824
imp 4825 89
spec 4818 140 1006
* 1839 140
+ 734 4828
* 1839 25
+ 132 4830
= 4829 4831
spec 4824 25 1006
= 4822 1
* 1839 117
+ 734 4835
+ 4836 1840
* 1870 132
+ 1839 4838
* 1870 17
+ 4839 4840
= 4841 1
+ 477 1966
+ 4843 1840
+ 734 4188
+ 4845 4840
= 4846 1
+ 4461 1966
+ 734 4840
+ 4849 4188
= 4850 1
+ 3882 1966
+ 2015 4188
= 4853 1
* 1 1839
+ 2441 132
+ 4855 4856
* 1870 140
+ 477 4858
= 1 4859
= 4859 1
+ 4855 2441
+ 132 4862
* 5 1870
* 117 1870
+ 4864 4865
+ 477 4866
= 4867 1
+ 132 2441
+ 4855 4869
+ 477 4865
+ 4864 4871
+ 4864 1
= 4872 4873
spec 2298 2441 2299
refl 4870
law 4876
subst 4874 4869 4856 4875 4877
+ 477 4873
+ 4864 2296
= 4879 4880
+ 734 8
+ 734 1
+ 5 4883
= 4882 4884
all 4885
spec 34 132 1006
spec 4886 4855 4887
spec 4881 2441 4888
subst 4868 4870 4857 4878 4889
= 4859 2296
= 4858 1
* 1839 42
* 1870 629
= 4894 1
+ 1842 1966
+ 1871 4188
= 4897 1
+ 4855 1966
+ 4864 4188
= 4900 4873
* 1 1870
= 1873 4902
spec 66 1839 1006
spec 4903 17 4904
refl 4899
law 4906
subst 4901 1966 2441 4905 4907
+ 1 4188
= 4897 4909
spec 4903 1 4904
refl 4896
law 4912
subst 4910 1842 4855 4911 4913
subst 4898 4899 4862 4908 4914
* 1870 8
+ 1871 1873
= 4916 4917
* 1901 8
+ 1902 1904
= 4919 4920
all 4921
spec 74 1839 1006
spec 4922 1 4923
spec 4918 17 4924
subst 4895 4896 4862 4915 4925
= 4858 1873
+ 1 117
= 118 4928
spec 15 17 1006
spec 4929 1 4930
refl 4830
law 4932
subst 4927 25 42 4931 4933
subst 4892 4893 4862 4926 4934
refl 4831
law 4936
subst 4891 4830 4862 4935 4937
subst 4861 4863 4857 4890 4938
subst 4860 4831 4857 4939 4937
+ 4855 132
+ 4941 2441
+ 4864 477
+ 4943 4865
= 4944 1
+ 4943 1
= 4946 4880
* 17 1901
+ 4948 5
+ 4949 1
+ 4948 8
= 4950 4951
all 4952
spec 23 4855 1006
spec 4953 132 4954
spec 4947 2441 4955
subst 4945 4870 4857 4878 4956
+ 4941 1966
+ 4943 4188
= 4959 4946
refl 4958
law 4961
subst 4960 1966 2441 4905 4962
= 4853 4909
= 2015 1
+ 132 4855
spec 2298 4855 2299
= 2015 2296
refl 3882
law 4969
subst 4968 1842 4855 4911 4970
subst 4965 4966 4941 4967 4971
refl 4852
law 4973
subst 4964 3882 4941 4972 4974
subst 4854 4958 4942 4963 4975
subst 4854 4942 4857 4957 4976
subst 4854 4857 4831 4940 4977
= 4850 4909
refl 4848
law 4980
subst 4979 4461 3882 1006 4981
subst 4851 4852 4831 4978 4982
* 5 1839
+ 2441 477
+ 4984 4985
= 1 4850
+ 4984 477
+ 4988 2441
* 17 1870
+ 4990 734
+ 4991 4865
= 4992 1
+ 477 2441
+ 4984 4994
+ 734 4865
+ 4990 4996
+ 4990 1
= 4997 4998
+ 1 734
= 4883 5000
spec 15 477 1006
spec 5001 2441 5002
refl 4995
law 5004
subst 4999 4994 4985 5003 5005
+ 4991 1
+ 4990 4883
= 5007 5008
* 117 1901
+ 5010 5
+ 5011 1
+ 5010 8
= 5012 5013
all 5014
spec 23 4984 1006
spec 5015 477 5016
spec 5009 2441 5017
subst 4993 4995 4986 5006 5018
+ 4988 1966
+ 4991 4188
= 5021 5007
refl 5020
law 5023
subst 5022 1966 2441 4905 5024
= 4849 1
+ 477 4984
spec 5001 4984 5002
= 4849 4883
spec 4903 5 4904
refl 4461
law 5031
subst 5029 1840 4984 5030 5032
subst 5026 5027 4988 5028 5033
subst 4979 4461 4988 5034 4981
subst 4851 5020 4989 5025 5035
subst 4851 4989 4986 5019 5036
subst 4987 4848 4986 5037 4981
+ 4985 4984
+ 4865 734
+ 5040 4990
= 5041 1
+ 2441 4988
+ 4865 4998
+ 4865 1
+ 4990 5045
= 5044 5046
* 132 1901
+ 5048 8
+ 5048 1
+ 5 5050
= 5049 5051
all 5052
spec 34 2441 1006
spec 5053 4984 5054
spec 5047 477 5055
+ 2441 5027
+ 734 4990
+ 4865 5058
= 5059 5045
refl 5057
law 5061
subst 5060 5027 4988 5028 5062
+ 5040 1
+ 4865 4883
= 5064 5065
+ 5048 5
+ 5067 1
= 5068 5049
all 5069
spec 23 2441 1006
spec 5070 477 5071
spec 5066 4984 5072
subst 5042 5057 5043 5063 5073
subst 5042 5043 4986 5056 5074
+ 4985 1840
+ 5040 4840
= 5077 5064
refl 5076
law 5079
subst 5078 1840 4984 5030 5080
+ 1 4840
= 4846 5082
= 4845 1
= 4845 4883
refl 4843
law 5086
subst 5085 1966 2441 4905 5087
subst 5084 4994 4985 5003 5088
refl 4844
law 5090
subst 5083 4843 4985 5089 5091
subst 4847 5076 5039 5081 5092
subst 4847 5039 4986 5075 5093
subst 4847 4986 4848 5038 5094
subst 4847 4848 4831 4983 5095
= 4841 5082
refl 4837
law 5098
subst 5097 4836 4843 1006 5099
subst 4842 4844 4831 5096 5100
+ 2493 734
+ 4984 5102
= 1 4841
+ 5102 4984
* 132 1870
+ 5106 1839
+ 5107 4990
= 5108 1
+ 4984 734
+ 2493 5110
+ 5106 4998
+ 5106 1
+ 4990 5113
= 5112 5114
* 477 1901
+ 5116 8
+ 5116 1
+ 5 5118
= 5117 5119
all 5120
spec 34 2493 1006
spec 5121 4984 5122
spec 5115 734 5123
+ 734 4984
+ 2493 5125
+ 1839 4990
+ 5106 5127
= 5128 5113
+ 1839 1
+ 1 1839
= 5130 5131
spec 15 734 1006
spec 5132 4984 5133
refl 5126
law 5135
subst 5129 5125 5110 5134 5136
+ 5107 1
+ 5106 5130
= 5138 5139
+ 5116 5
+ 5141 1
= 5142 5117
all 5143
spec 23 2493 1006
spec 5144 734 5145
spec 5140 4984 5146
subst 5109 5126 5111 5137 5147
subst 5109 5111 5103 5124 5148
+ 5102 1840
+ 5107 4840
= 5151 5138
refl 5150
law 5153
subst 5152 1840 4984 5030 5154
= 4839 1
+ 734 2493
spec 5132 2493 5133
= 4839 5130
spec 4903 117 4904
refl 4836
law 5161
subst 5159 4835 2493 5160 5162
subst 5156 5157 5102 5158 5163
subst 5097 4836 5102 5164 5099
subst 4842 5150 5105 5155 5165
subst 4842 5105 5103 5149 5166
subst 5104 4837 5103 5167 5099
+ 4984 2493
+ 734 5169
+ 4990 5106
+ 1839 5171
= 5172 1
+ 4984 5157
+ 1839 5106
+ 4990 5175
= 5176 4998
refl 5174
law 5178
subst 5177 5157 5102 5158 5179
+ 1839 4998
+ 4990 5130
= 5181 5182
+ 1870 8
+ 1870 1
+ 5 5185
= 5184 5186
all 5187
spec 34 734 1006
spec 5188 4984 5189
spec 5183 2493 5190
subst 5173 5174 5103 5180 5191
= 4822 5130
= 4821 1
* 1839 629
* 1870 567
= 5196 1
+ 1840 4835
+ 4840 4838
= 5199 1
+ 4984 4835
+ 4990 4838
= 5202 4998
refl 5201
law 5204
subst 5203 4835 2493 5160 5205
+ 1 4838
= 5199 5207
refl 5198
law 5209
subst 5208 1840 4984 5030 5210
subst 5200 5201 5169 5206 5211
* 1870 25
+ 4840 1873
= 5213 5214
spec 4922 5 4923
spec 5215 117 5216
subst 5197 5198 5169 5212 5217
= 4821 1873
spec 2225 5 2226
refl 4828
law 5221
subst 5219 140 629 5220 5222
subst 5194 5195 5169 5218 5223
refl 4829
law 5225
subst 5193 4828 5169 5224 5226
subst 4834 5170 5103 5192 5227
subst 4834 5103 4837 5168 5228
subst 4834 4837 4831 5101 5229
mp 4832 4833 5230
intro 5231
mp 4826 4827 5232
intro 5233
mp 4820 1006 5234
intro 5235
gen 5236
mp 4800 1006 5237
intro 5238
dne 5239
mp 4811 1006 5240
intro 5241
gen 5242
mp 4803 1006 5243
intro 5244
dne 5245
mp 4681 1006 5246
intro 5247
gen 5248
mp 584 1006 5249
intro 5250
dne 5251
mp 4674 1006 5252
intro 5253
gen 5254
mp 587 1006 5255
intro 5256
dne 5257
intro 5258
intro 5259
gen 5260
gen 5261
gen 5262
gen 5263
mp 670 4797 5264
intro 5265
= 8 117
imp 5267 89
all 5268
imp 5269 89
imp 5270 519
imp 126 5271
spec 219 5 1006
spec 5272 1 5273
+ 5 132
= 498 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 126
imp 664 5280
+ 5 477
= 174 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 113
imp 929 5287
all 5288
spec 637 17 1006
spec 5289 5 5290
spec 5281 1 5291
mp 458 5292 1006
= 118 629
imp 5294 89
all 5295
imp 5296 89
= 133 5
imp 5298 89
all 5299
imp 5300 89
imp 5301 3167
imp 3770 5302
= 476 17
imp 5304 89
all 5305
imp 5306 89
imp 113 3618
imp 5307 5308
all 5309
spec 130 6 1006
spec 5310 17 5311
spec 5303 42 5312
mp 642 5313 1006
spec 5295 1 1006
mp 3007 5315 4931
intro 5316
mp 5297 5314 5317
mp 633 5293 5318
mp 113 5274 5319
= 7 570
imp 5321 89
all 5322
imp 5323 89
= 174 5275
imp 5325 89
all 5326
imp 5327 89
imp 5328 113
imp 657 5329
spec 5289 1 5290
spec 5330 5 5331
+ 132 571
= 3683 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 664 5340
= 4485 3529
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 929 5348
all 5349
spec 470 17 1006
spec 5350 5 5351
spec 5341 1 5352
mp 458 5353 1006
mp 467 5332 5354
= 118 570
imp 5356 89
all 5357
imp 5358 89
imp 5301 191
imp 3495 5360
+ 5 17
imp 113 3167
imp 3491 5363
all 5364
spec 130 198 1006
spec 5365 17 5366
spec 5361 5362 5367
mp 255 5368 1006
= 18 5362
spec 5357 5 1006
spec 4929 5 4930
mp 5370 5371 5372
intro 5373
mp 5359 5369 5374
mp 5324 5355 5375
mp 209 5320 5376
intro 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
mp 648 5266 5383
intro 5384
= 174 17
imp 5386 89
all 5387
imp 5388 89
spec 186 5 1006
+ 629 1
= 5391 17
imp 5392 89
all 5393
imp 5394 89
= 498 567
imp 5396 89
all 5397
imp 5398 89
+ 567 1
= 5400 5
imp 5401 89
all 5402
imp 5403 89
imp 5404 3167
imp 5399 5405
spec 5310 42 5311
spec 5406 5 5407
mp 633 5408 1006
imp 191 5404
imp 657 5410
+ 17 477
+ 5412 1
= 5413 5
imp 5414 89
all 5415
imp 5416 89
imp 191 5417
imp 929 5418
all 5419
spec 627 17 1006
spec 5420 1 5421
spec 5411 5 5422
mp 467 5423 5354
imp 126 89
imp 5425 255
spec 473 5 1006
spec 5426 1 5427
mp 205 5428 1006
mp 338 5424 5429
mp 5395 5409 5430
mp 5389 5390 5431
intro 5432
dne 5433
intro 5434
intro 5435
gen 5436
gen 5437
gen 5438
mp 638 5385 5439
intro 5440
= 25 173
imp 5442 89
all 5443
imp 5444 89
= 118 233
imp 5446 89
all 5447
imp 5448 89
imp 3167 126
imp 5449 5450
= 133 17
imp 5452 89
all 5453
imp 5454 89
imp 113 5301
imp 5455 5456
all 5457
spec 130 5 1006
spec 5458 6 5459
spec 5451 1 5460
spec 107 5 1006
mp 5445 5461 5462
mp 191 5463 1006
+ 117 132
+ 5465 1
= 5466 17
imp 5467 89
all 5468
imp 5469 89
= 164 17
imp 5471 89
all 5472
imp 5473 89
= 5466 140
imp 5475 89
all 5476
imp 5477 89
+ 132 477
+ 5479 1
= 5480 138
imp 5481 89
all 5482
imp 5483 89
= 139 5
imp 5485 89
all 5486
imp 5487 89
= 5480 5
imp 5489 89
all 5490
imp 5491 89
imp 5488 5492
imp 5484 5493
+ 477 734
+ 5495 1
= 5496 17
imp 5497 89
all 5498
imp 5499 89
= 5496 5
imp 5501 89
all 5502
imp 5503 89
imp 113 5504
imp 5500 5505
all 5506
spec 130 570 1006
spec 5507 25 5508
spec 5494 5 5509
= 118 117
imp 5511 89
all 5512
imp 5513 89
= 133 132
imp 5515 89
all 5516
imp 5517 89
= 2296 5
imp 5519 89
all 5520
imp 5521 89
+ 132 5
= 5480 5523
imp 5524 89
all 5525
imp 5526 89
imp 5522 5527
imp 5518 5528
= 2296 477
imp 5530 89
all 5531
imp 5532 89
+ 477 17
+ 5534 1
+ 477 5
= 5535 5536
imp 5537 89
all 5538
imp 5539 89
imp 113 5540
imp 5533 5541
all 5542
= 4883 117
imp 5544 89
all 5545
imp 5546 89
+ 734 17
+ 5548 1
= 5549 140
imp 5550 89
all 5551
imp 5552 89
imp 113 5553
imp 5547 5554
all 5555
all 5556
spec 149 17 1006
spec 5557 17 5558
spec 5543 117 5559
spec 5529 1 5560
spec 97 17 1006
mp 5514 5561 5562
= 571 5
imp 5564 89
all 5565
imp 5566 89
imp 197 5522
imp 5567 5568
spec 565 117 1006
spec 5569 1 5570
+ 138 571
= 580 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 3976
imp 3976 5579
imp 5581 89
imp 5580 5582
+ 5534 737
= 736 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 5567
imp 5567 5591
imp 5593 89
imp 5592 5594
imp 5595 89
+ 602 1842
= 4493 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
= 737 5
imp 5605 89
all 5606
imp 5607 89
imp 5604 5608
imp 5608 5604
imp 5610 89
imp 5609 5611
imp 5612 89
all 5613
spec 617 117 1006
spec 5614 17 5615
spec 5596 1 5616
mp 5580 1006 1006
intro 5618
intro 5619
mp 5583 5617 5620
intro 5621
dne 5622
= 1 140
refl 25
law 5625
subst 5624 25 5 1006 5626
subst 4397 5 25 5627 1006
mp 5579 5623 5628
mp 3976 5571 5629
mp 197 5630 1006
mp 5301 5563 5631
mp 5478 5510 5632
= 140 1
imp 5634 5488
spec 115 25 1006
spec 5635 5 5636
mp 110 5637 1006
mp 5474 5633 5638
intro 5639
= 117 1
imp 5641 89
imp 3618 5642
spec 194 17 1006
spec 5643 5 5644
mp 3491 5645 1006
= 4727 1
= 4727 118
subst 361 1 0 1006 2762
refl 3015
law 5650
subst 5648 0 1 5649 5651
subst 5647 25 5 1006 5652
= 1 4727
subst 5654 3015 17 4718 5651
subst 5641 3015 5 5653 5655
mp 37 5646 5656
intro 5657
mp 197 5640 5658
mp 5470 1006 5659
intro 5660
gen 5661
mp 112 5464 5662
intro 5663
dne 5664
intro 5665
intro 5666
gen 5667
gen 5668
gen 5669
mp 628 5441 5670
intro 5671
imp 3983 3976
spec 446 17 1006
spec 5673 1 5674
+ 602 448
+ 4727 450
= 5676 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
+ 570 568
+ 3015 571
= 5685 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
= 649 3784
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5693 5700
+ 567 735
+ 570 737
= 5702 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 3536
all 5711
+ 567 1840
+ 570 1842
= 5713 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 2004
all 5722
all 5723
spec 592 17 1006
spec 5724 1 5725
spec 5712 0 5726
spec 5701 5 5727
+ 132 117
+ 5729 568
= 5730 650
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
= 1 3015
refl 3013
law 5739
subst 5738 3013 5 3019 5740
refl 8
law 5742
spec 5341 8 5352
mp 610 5744 1006
subst 5340 8 8 5743 5745
subst 5737 5 3013 5741 5746
mp 5684 5728 5747
mp 3671 5675 5748
intro 5749
mp 611 1006 5750
= 5676 460
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
+ 5729 571
= 3683 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5737 5766
spec 5350 8 5351
spec 5767 5 5768
+ 132 0
+ 5770 571
= 3683 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5700 5693
imp 3536 5710
all 5780
imp 2004 5721
all 5782
all 5783
spec 597 17 1006
spec 5784 1 5785
spec 5781 0 5786
spec 5779 5 5787
spec 3984 1 3985
mp 421 5789 1006
mp 3671 5788 5790
subst 5778 8 8 5743 5791
subst 5737 3013 5 3019 5792
mp 5758 5769 5793
intro 5794
mp 612 5751 5795
intro 5796
gen 5797
gen 5798
gen 5799
mp 618 5672 5800
intro 5801
= 449 3664
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
* 117 0
+ 17 5810
= 5811 433
imp 5812 89
all 5813
imp 5814 89
spec 5807 0 1006
= 4778 3434
spec 5813 1 1006
= 5811 1
= 153 1
+ 0 153
= 1 5821
= 5821 1
+ 0 1037
spec 3 1037 1006
= 5821 2
refl 3434
law 5827
subst 5826 70 1037 1256 5828
subst 5823 5824 1037 5825 5829
subst 5822 3434 1037 5830 5828
subst 5820 1037 3434 5831 1256
refl 70
law 5833
subst 1152 70 5 1006 5834
subst 519 70 3434 5832 5835
= 5811 25
mul0 17
law 5838
refl 4778
law 5840
subst 5837 4064 0 5839 5841
subst 5819 3013 5 3019 5842
subst 5819 5 3434 5836 5843
mp 5817 5818 5844
intro 5845
mp 5815 5816 5846
intro 5847
mp 5809 1006 5848
intro 5849
gen 5850
mp 443 1006 5851
intro 5852
dne 5853
intro 5854
gen 5855
gen 5856
mp 601 5802 5857
intro 5858
+ 117 477
+ 5860 735
+ 5465 737
= 5861 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
+ 132 734
+ 5870 1840
+ 5479 1842
= 5871 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
+ 5860 1946
= 5880 5862
imp 5881 89
all 5882
imp 5883 89
spec 5877 5 1006
spec 5882 1 1006
= 5880 1
+ 17 580
+ 117 2099
= 5889 1
+ 17 581
+ 117 2103
= 5892 1
+ 2133 570
+ 5465 735
= 1 5895
= 5895 1
+ 570 2133
+ 5465 2135
= 5899 1
+ 17 2174
+ 117 2214
+ 2135 118
= 5902 5903
+ 132 8
+ 5 133
= 5905 5906
all 5907
spec 34 17 1006
spec 5908 2133 5909
spec 5904 117 5910
+ 17 2223
+ 132 2135
+ 117 5913
= 5914 118
refl 5912
law 5916
subst 5915 2223 2174 2227 5917
+ 117 133
= 5466 5919
+ 5523 1
= 5921 5905
all 5922
spec 23 17 1006
spec 5923 117 5924
spec 5920 2133 5925
subst 5900 5912 5901 5918 5926
subst 5900 5901 5894 5911 5927
= 5895 5466
refl 572
law 5930
subst 5929 571 2133 2145 5931
subst 5897 5898 5894 5928 5932
subst 5896 572 5894 5933 5931
= 5892 118
refl 5891
law 5936
subst 5935 581 2174 2232 5937
subst 5893 5901 5894 5911 5938
subst 5893 5894 572 5934 5939
= 5889 118
refl 5888
law 5942
subst 5941 580 581 1006 5943
subst 5890 5891 572 5940 5944
+ 2246 567
= 1 5889
+ 17 2247
+ 117 2287
+ 2249 118
= 5949 5950
spec 5908 2246 5909
spec 5951 132 5952
subst 5941 580 2247 2306 5943
subst 5890 5948 5946 5953 5954
subst 5947 5888 5946 5955 5943
+ 567 2246
+ 5860 2249
= 5958 1
+ 17 2295
+ 477 2249
+ 117 5961
= 5962 118
refl 5960
law 5964
subst 5963 2295 2247 2300 5965
+ 5860 1
+ 117 2296
= 5967 5968
spec 5923 132 5924
spec 5969 2246 5970
subst 5959 5960 5948 5966 5971
subst 5959 5948 5946 5953 5972
= 5880 5967
refl 569
law 5975
subst 5974 568 2246 2302 5976
subst 5887 5957 5946 5973 5977
subst 5887 5946 5888 5956 5978
subst 5887 5888 572 5945 5979
mp 573 5886 5980
intro 5981
mp 5884 5885 5982
intro 5983
mp 5879 1006 5984
intro 5985
gen 5986
mp 584 1006 5987
intro 5988
dne 5989
mp 5869 1006 5990
intro 5991
gen 5992
mp 587 1006 5993
intro 5994
dne 5995
intro 5996
gen 5997
gen 5998
gen 5999
gen 6000
mp 598 5859 6001
intro 6002
= 2099 738
imp 6004 89
all 6005
imp 6006 89
spec 1943 5 1006
spec 6005 1 1006
= 5888 5891
+ 1 2099
+ 1 2103
= 6011 6012
= 2099 2103
imp 6013 6014
+ 1 4836
= 6016 13
= 4836 5
imp 6017 6018
all 6019
spec 46 580 1006
spec 6020 581 6021
spec 6015 17 6022
= 1 5892
subst 6024 5891 5894 5939 5937
subst 5897 5894 5891 6025 5933
subst 5887 572 5891 6026 1006
= 1 5880
subst 6028 569 5946 5978 5976
subst 5890 5946 569 6029 5955
subst 5890 569 5891 6027 6030
mp 6010 6023 6031
mp 582 6009 6032
intro 6033
mp 6007 6008 6034
intro 6035
mp 1945 1006 6036
intro 6037
gen 6038
mp 575 1006 6039
intro 6040
dne 6041
mp 745 1006 6042
intro 6043
gen 6044
mp 578 1006 6045
intro 6046
dne 6047
intro 6048
gen 6049
gen 6050
gen 6051
gen 6052
mp 593 6003 6053
intro 6054
+ 153 1
= 6056 17
imp 6057 89
all 6058
imp 6059 89
= 118 153
imp 6061 89
all 6062
imp 6063 89
= 133 151
imp 6065 89
all 6066
imp 6067 89
= 152 5
imp 6069 89
all 6070
imp 6071 89
imp 6072 5301
imp 6068 6073
= 2296 17
imp 6075 89
all 6076
imp 6077 89
imp 113 5522
imp 6078 6079
all 6080
spec 130 17 1006
spec 6081 70 6082
spec 6074 5 6083
= 133 448
imp 6085 89
all 6086
imp 6087 89
imp 225 6088
spec 561 17 1006
spec 6089 1 6090
spec 4283 1 4284
spec 102 1 1006
mp 102 6092 6093
subst 196 0 1 1006 4056
mp 196 1006 6095
intro 6096
mp 3387 6094 6097
mp 225 6091 6098
mp 6064 6084 6099
imp 5820 6072
spec 115 70 1006
spec 6101 5 6102
mp 441 6103 1006
mp 6060 6100 6104
intro 6105
= 153 315
subst 6107 1 0 1006 5834
subst 5820 4064 0 5839 6108
subst 519 70 0 6109 5835
mp 271 1006 6110
intro 6111
mp 197 6106 6112
mp 122 1006 6113
intro 6114
gen 6115
mp 443 1006 6116
intro 6117
dne 6118
intro 6119
intro 6120
gen 6121
gen 6122
mp 566 6055 6123
intro 6124
* 17 51
+ 6126 1
= 6127 69
imp 6128 89
all 6129
imp 6130 89
= 25 6126
imp 6132 89
all 6133
imp 6134 89
* 117 51
= 118 6136
imp 6137 89
all 6138
imp 6139 89
+ 6136 1
= 6141 5
imp 6142 89
all 6143
imp 6144 89
imp 6145 126
imp 6140 6146
* 5 51
spec 5458 6148 5459
spec 6147 59 6149
= 5 6148
imp 519 126
spec 115 5 1006
spec 6152 6148 6153
= 1 6126
spec 53 5 1006
refl 6148
law 6157
subst 6155 6148 5 6156 6158
mp 6151 6154 6159
mp 6135 6150 6160
= 25 17
imp 6162 89
all 6163
imp 6164 89
= 6141 153
imp 6166 89
all 6167
imp 6168 89
imp 225 6169
imp 5514 6170
= 152 448
imp 6172 89
all 6173
imp 6174 89
imp 113 6175
imp 5518 6176
all 6177
= 2296 117
imp 6179 89
all 6180
imp 6181 89
+ 1948 1
= 6183 153
imp 6184 89
all 6185
imp 6186 89
imp 113 6187
imp 6182 6188
all 6189
all 6190
spec 162 5 1006
spec 6191 5 6192
spec 6178 51 6193
spec 6171 1 6194
spec 97 5 1006
mp 6165 6195 6196
mp 225 6197 1006
mp 6131 6161 6198
intro 6199
gen 6200
gen 6201
mp 562 6125 6202
intro 6203
= 6056 132
imp 6205 89
imp 280 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 276 6211
imp 6212 89
imp 3713 6213
imp 6214 89
imp 6215 89
all 6216
imp 2735 89
imp 255 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 303 6223
imp 6224 89
imp 299 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
spec 311 17 1006
spec 6230 5 6231
= 449 3696
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
spec 6237 1 1006
+ 117 4064
= 4779 6241
spec 546 0 1006
= 432 1
+ 153 17
= 6245 1
+ 132 5810
= 1 6247
= 6247 1
= 6247 133
refl 6241
law 6251
subst 6250 4064 0 5839 6252
subst 6249 4727 117 4729 6253
subst 6248 6241 117 6254 6252
= 152 477
imp 6256 89
imp 512 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 3737 6262
imp 6263 89
imp 4032 6264
imp 6265 89
imp 3732 1718
= 3738 477
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 280 6272
imp 6273 89
imp 3737 6274
imp 6275 89
imp 6267 6276
imp 6277 89
imp 6278 6205
imp 6266 6279
imp 698 271
= 6183 734
imp 6282 89
imp 3868 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 704 6288
imp 6289 89
imp 6281 6290
imp 6291 89
imp 698 2722
= 722 734
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 512 6298
imp 6299 89
imp 704 6300
imp 6301 89
imp 6293 6302
imp 6303 89
imp 6304 514
imp 6292 6305
all 6306
= 282 1839
imp 6308 89
imp 280 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 276 6314
imp 6315 89
imp 272 6316
imp 6317 89
= 1 734
imp 270 6319
= 316 1839
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 255 6325
imp 6326 89
imp 276 6327
imp 6328 89
imp 6320 6329
imp 6330 89
= 256 734
imp 6331 6332
imp 6318 6333
all 6334
all 6335
spec 542 117 1006
spec 6336 17 6337
spec 6307 1 6338
spec 6280 5 6339
mp 6215 6340 1006
mp 770 6341 1006
subst 6246 117 6241 6255 6342
+ 1037 5
= 1 6245
= 6245 42
refl 339
law 6347
subst 6346 70 1037 1256 6348
subst 6345 339 6344 6349 6348
+ 5 1037
spec 3007 1037 3008
= 432 25
refl 4779
law 6354
subst 6353 70 1037 1256 6355
subst 6244 6351 6344 6352 6356
subst 6244 6344 339 6350 6357
subst 6244 339 6241 6343 6358
mp 6242 6243 6359
intro 6360
mp 548 6240 6361
intro 6362
mp 6239 1006 6363
intro 6364
gen 6365
mp 6217 6232 6366
intro 6367
dne 6368
intro 6369
gen 6370
gen 6371
gen 6372
mp 555 6204 6373
intro 6374
imp 3732 270
+ 503 1
= 6377 477
imp 6378 89
imp 512 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 3737 6384
imp 6385 89
imp 6376 6386
imp 6387 89
imp 6278 286
imp 6388 6389
imp 3737 6390
imp 6304 517
imp 6292 6392
imp 704 6393
all 6394
imp 6332 89
imp 255 6396
imp 6397 89
imp 6331 6398
imp 6318 6399
imp 276 6400
all 6401
all 6402
spec 536 117 1006
spec 6403 17 6404
spec 6395 5 6405
spec 6391 1 6406
mp 276 6407 4335
mp 293 6408 1006
mp 327 6409 1006
mp 257 1006 1006
intro 6411
intro 6412
mp 259 6410 6413
intro 6414
dne 6415
mp 257 1006 6416
intro 6417
+ 281 5
= 6419 1
spec 3 1 1006
= 6419 13
= 281 1
= 281 1037
refl 69
law 6425
subst 6424 17 0 1006 6426
subst 6423 681 0 4731 6427
refl 256
law 6429
subst 6422 69 0 6428 6430
subst 6420 2 1 6421 6431
subst 6420 1 117 4346 6432
mp 257 1006 6433
intro 6434
mp 4090 6418 6435
intro 6436
dne 6437
intro 6438
intro 6439
gen 6440
gen 6441
gen 6442
gen 6443
mp 543 6375 6444
intro 6445
mp 290 1006 1006
intro 6447
intro 6448
mp 292 1006 6449
intro 6450
dne 6451
mp 276 6452 1006
= 6419 132
imp 6454 89
imp 3495 6455
imp 6456 89
+ 1516 1
= 6458 734
imp 6459 89
imp 3868 6460
imp 6461 89
= 5 17
imp 6463 89
imp 5641 6464
+ 503 5
= 6466 477
imp 6467 89
imp 708 6468
imp 6469 89
+ 1516 17
= 6471 734
imp 6472 89
imp 4380 6473
imp 6474 89
imp 4128 4179
imp 6475 6476
= 476 1839
imp 6478 89
all 6479
imp 6480 89
* 734 477
+ 6482 117
= 6483 1839
imp 6484 89
imp 6481 6485
imp 6486 89
= 477 5
imp 6488 5642
imp 6489 89
imp 4150 6490
imp 6487 6491
all 6492
* 1839 734
+ 6494 17
= 6495 1870
imp 6496 89
imp 4161 6497
imp 6498 89
= 734 5
imp 6500 520
imp 6501 89
imp 4176 6502
imp 6499 6503
all 6504
all 6505
spec 4207 117 4224
spec 6506 5 6507
spec 6493 1 6508
spec 6477 17 6509
mp 6470 6510 1006
mp 4102 6511 1006
mp 6463 1006 1006
intro 6513
intro 6514
mp 6465 6512 6515
intro 6516
dne 6517
subst 6462 5 17 6518 1006
intro 6519
mp 4102 6520 4240
mp 508 1006 6521
intro 6522
gen 6523
mp 4095 1006 6524
intro 6525
dne 6526
intro 6527
mp 4096 6528 4254
intro 6529
mp 3495 6530 4262
intro 6531
mp 3737 4275 1006
mp 4099 6532 6533
intro 6534
mp 283 1006 1006
intro 6536
intro 6537
mp 285 1006 6538
intro 6539
dne 6540
mp 283 6535 6541
intro 6542
mp 280 1006 1006
intro 6544
intro 6545
mp 285 1006 6546
intro 6547
dne 6548
mp 280 6543 6549
intro 6550
mp 286 6551 1006
mp 6457 1006 6552
intro 6553
gen 6554
mp 288 6453 6555
intro 6556
dne 6557
intro 6558
intro 6559
intro 6560
gen 6561
gen 6562
gen 6563
gen 6564
mp 537 6446 6565
intro 6566
= 477 198
imp 6568 89
all 6569
spec 226 132 1006
spec 3620 132 3625
mp 3610 6572 3635
intro 4238
intro 6574
mp 507 1006 6575
intro 6576
dne 6577
mp 502 6573 6578
mp 704 6571 6579
= 132 17
imp 518 89
imp 6581 6582
imp 6583 89
= 476 6
imp 6585 89
all 6586
imp 6587 89
* 198 132
+ 6589 117
= 6590 734
imp 6591 89
imp 6588 6592
imp 6593 89
* 198 17
+ 6595 5
= 6596 734
imp 6597 89
imp 178 6598
imp 6599 89
= 118 477
imp 6601 89
all 6602
imp 6603 89
= 4883 5
imp 6605 89
all 6606
imp 6607 89
= 8 734
imp 6609 89
all 6610
imp 6611 89
imp 6612 4151
imp 6608 6613
spec 219 132 1006
spec 6614 17 6615
= 498 173
imp 6617 89
all 6618
imp 6619 89
* 6 117
+ 6621 17
= 6622 1839
+ 58 132
= 6624 1839
= 8 132
imp 6626 89
all 6627
imp 6628 89
imp 6625 6629
imp 6623 6630
imp 6620 6631
= 476 233
imp 6633 89
all 6634
imp 6635 89
* 173 5
+ 6637 117
= 6638 1870
* 173 1
+ 6640 477
= 6641 1870
imp 6642 209
imp 6639 6643
imp 6636 6644
all 6645
= 4114 475
imp 6647 89
all 6648
imp 6649 89
* 233 5
+ 6651 132
= 6652 1901
+ 238 17
= 6654 1901
imp 6655 209
imp 6653 6656
imp 6650 6657
all 6658
all 6659
= 484 4208
= 487 4208
imp 6662 209
imp 6661 6663
imp 482 6664
all 6665
all 6666
all 6667
v n11
= 484 6669
= 487 6669
imp 6671 209
imp 6670 6672
imp 482 6673
all 6674
all 6675
all 6676
all 6677
spec 496 734 1006
spec 6678 1 6679
spec 6668 5 6680
spec 6660 117 6681
spec 6646 17 6682
spec 6632 132 6683
mp 178 6684 1006
mp 6597 6685 1006
mp 6591 6686 1006
mp 6182 6616 6687
= 4114 173
imp 6689 89
all 6690
imp 6691 89
* 6 477
+ 6693 132
= 6694 1839
+ 58 17
= 6696 1839
imp 6697 6612
imp 6695 6698
imp 6692 6699
= 4136 233
imp 6701 89
all 6702
imp 6703 89
+ 6637 477
= 6705 1870
+ 6640 117
= 6707 1870
imp 6708 209
imp 6706 6709
imp 6704 6710
all 6711
s 1839
+ 6713 1
= 6714 475
imp 6715 89
all 6716
imp 6717 89
+ 6651 734
= 6719 1901
imp 6720 6656
imp 6718 6721
all 6722
all 6723
spec 6668 117 6680
spec 6724 5 6725
spec 6712 132 6726
spec 6700 17 6727
mp 6588 6728 1006
mp 6591 6729 1006
mp 6597 6730 1006
mp 6604 6688 6731
mp 6581 1006 6732
+ 6589 5
= 6590 6734
= 2224 42
imp 6736 6581
= 2297 13
imp 6738 6488
all 6739
spec 46 117 1006
spec 6740 5 6741
spec 6737 6589 6742
= 6694 1
= 1839 1
= 6622 6696
refl 132
law 6747
subst 2722 132 17 6732 6748
refl 6596
law 6750
subst 6746 17 132 6749 6751
= 1 6622
subst 6753 6596 734 1006 6751
subst 6745 6596 6734 6752 6754
subst 6744 734 6734 6755 1006
mp 6735 6743 6756
mp 518 6733 6757
intro 6758
intro 6759
mp 6597 1006 1006
intro 6761
intro 6762
mp 6599 1006 6763
intro 6764
dne 6765
mp 6597 6760 6766
intro 6767
mp 178 1006 1006
intro 6769
intro 6770
mp 6599 1006 6771
intro 6772
dne 6773
mp 178 6768 6774
intro 6775
+ 1253 17
= 6777 1839
imp 6778 89
imp 3167 6779
imp 6780 89
subst 6781 477 198 1006 1006
mp 6600 6776 6782
intro 6783
mp 6591 1006 1006
intro 6785
intro 6786
mp 6593 1006 6787
intro 6788
dne 6789
mp 6591 6784 6790
intro 6791
mp 6588 1006 1006
intro 6793
intro 6794
mp 6593 1006 6795
intro 6796
dne 6797
mp 6588 6792 6798
intro 6799
= 4114 5
imp 6801 89
all 6802
imp 6803 89
+ 2133 132
= 6805 1839
imp 6806 89
imp 6804 6807
imp 6808 89
subst 6809 477 198 1006 1006
mp 6594 6800 6810
mp 6584 1006 6811
intro 6812
gen 6813
mp 6570 6580 6814
intro 6815
dne 6816
intro 6817
intro 6818
gen 6819
gen 6820
gen 6821
gen 6822
gen 6823
gen 6824
mp 530 6567 6825
intro 6826
* 478 17
+ 6828 132
s 6829
+ 6830 1
= 6831 6829
imp 6832 89
all 6833
imp 6834 89
spec 186 484 1006
* 478 5
+ 6837 117
+ 6838 1
= 6839 6829
imp 6840 89
all 6841
imp 6842 89
= 6831 6838
imp 6844 89
all 6845
imp 6846 89
* 4135 117
+ 6848 477
s 6849
+ 6850 1
* 4135 17
+ 6852 132
= 6851 6853
imp 6854 89
all 6855
imp 6856 89
+ 6853 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
= 6851 5
imp 6863 89
all 6864
imp 6865 89
imp 6862 6866
imp 6857 6867
* 6713 132
+ 6869 734
s 6870
+ 6871 1
= 6872 17
imp 6873 89
all 6874
imp 6875 89
= 6872 5
imp 6877 89
all 6878
imp 6879 89
imp 113 6880
imp 6876 6881
all 6882
s 484
spec 130 6884 1006
spec 6883 487 6885
spec 6868 484 6886
+ 6828 478
+ 6888 1
= 6889 6838
imp 6890 89
all 6891
imp 6892 89
= 6831 6888
imp 6894 89
all 6895
imp 6896 89
+ 6848 4135
= 6851 6898
imp 6899 89
all 6900
imp 6901 89
+ 6898 1
= 6903 5
imp 6904 89
all 6905
imp 6906 89
imp 6907 6866
imp 6902 6908
+ 483 475
spec 6883 6910 6885
spec 6909 487 6911
+ 6828 475
+ 6913 1
= 6914 6888
imp 6915 89
all 6916
imp 6917 89
= 6831 6913
imp 6919 89
all 6920
imp 6921 89
+ 6848 478
= 6851 6923
imp 6924 89
all 6925
imp 6926 89
+ 6923 1
= 6928 5
imp 6929 89
all 6930
imp 6931 89
imp 6932 6866
imp 6927 6933
+ 483 233
spec 6883 6935 6885
spec 6934 6910 6936
= 6884 6935
= 6830 1
imp 6939 6866
spec 115 6884 1006
spec 6940 6935 6941
= 1 6913
addS 483 117
law 6944
refl 6935
law 6946
subst 6943 6935 6884 6945 6947
mp 6938 6942 6948
mp 6922 6937 6949
+ 6828 1
= 6951 6828
imp 6952 89
all 6953
imp 6954 89
+ 6848 1
= 6956 6848
imp 6957 89
all 6958
imp 6959 89
+ 6848 5
= 6928 6961
imp 6962 89
all 6963
imp 6964 89
imp 6804 6965
imp 6960 6966
+ 6869 1
= 6968 6869
imp 6969 89
all 6970
imp 6971 89
+ 6869 17
+ 6973 1
+ 6869 5
= 6974 6975
imp 6976 89
all 6977
imp 6978 89
imp 113 6979
imp 6972 6980
all 6981
s 1870
* 6983 477
+ 6984 1
= 6985 117
imp 6986 89
all 6987
imp 6988 89
+ 6984 17
+ 6990 1
= 6991 140
imp 6992 89
all 6993
imp 6994 89
imp 113 6995
imp 6989 6996
all 6997
all 6998
spec 149 483 1006
spec 6999 483 7000
spec 6982 233 7001
spec 6967 475 7002
spec 97 483 1006
mp 6955 7003 7004
mp 482 7005 1006
mp 6918 6950 7006
mp 6897 6912 7007
+ 6837 1
= 7009 6838
imp 7010 89
all 7011
imp 7012 89
= 6889 6837
imp 7014 89
all 7015
imp 7016 89
= 6903 6852
imp 7018 89
all 7019
imp 7020 89
+ 6852 1
= 7022 5
imp 7023 89
all 7024
imp 7025 89
imp 7026 6907
imp 7021 7027
+ 6869 6713
+ 7029 1
= 7030 17
imp 7031 89
all 7032
imp 7033 89
= 7030 5
imp 7035 89
all 7036
imp 7037 89
imp 113 7038
imp 7034 7039
all 7040
spec 130 6910 1006
spec 7041 486 7042
spec 7028 487 7043
* 478 173
+ 7045 1
= 7046 6837
imp 7047 89
all 7048
imp 7049 89
= 6889 7045
imp 7051 89
all 7052
imp 7053 89
* 4135 233
= 6903 7055
imp 7056 89
all 7057
imp 7058 89
+ 7055 1
= 7060 5
imp 7061 89
all 7062
imp 7063 89
imp 7064 6907
imp 7059 7065
* 475 6
spec 7041 7067 7042
spec 7066 486 7068
= 6910 7067
= 6888 1
imp 7071 6907
spec 115 6910 1006
spec 7072 7067 7073
= 1 7045
mulS 475 5
law 7076
refl 7067
law 7078
subst 7075 7067 6910 7077 7079
mp 7070 7074 7080
mp 7054 7069 7081
= 4114 478
imp 7083 89
all 7084
imp 7085 89
= 4136 4135
imp 7087 89
all 7088
imp 7089 89
* 4135 5
= 7060 7091
imp 7092 89
all 7093
imp 7094 89
imp 3167 7095
imp 7090 7096
= 6714 6713
imp 7098 89
all 7099
imp 7100 89
* 6713 17
+ 7102 1
* 6713 5
= 7103 7104
imp 7105 89
all 7106
imp 7107 89
imp 113 7108
imp 7101 7109
all 7110
+ 6983 1
= 7112 117
imp 7113 89
all 7114
imp 7115 89
* 6983 17
+ 7117 1
= 7118 153
imp 7119 89
all 7120
imp 7121 89
imp 113 7122
imp 7116 7123
all 7124
all 7125
spec 162 475 1006
spec 7126 475 7127
spec 7111 6 7128
spec 7097 1 7129
spec 97 475 1006
mp 7086 7130 7131
mp 191 7132 1006
mp 7050 7082 7133
mp 7017 7044 7134
= 487 487
spec 7011 17 1006
refl 487
law 7138
mp 7136 7137 7139
intro 7140
mp 7013 7135 7141
mp 6893 7008 7142
mp 6847 6887 7143
= 487 484
= 6838 1
imp 7146 6862
spec 115 487 1006
spec 7147 484 7148
= 1 6829
refl 484
law 7151
subst 7150 484 477 1006 7152
subst 7146 477 484 7153 1006
mp 7145 7149 7154
mp 6843 7144 7155
mp 6835 6836 7156
intro 7157
mp 191 7158 3201
intro 7159
dne 7160
intro 7161
intro 7162
intro 7163
gen 7164
gen 7165
gen 7166
gen 7167
gen 7168
gen 7169
mp 497 6827 7170
intro 7171
imp 361 89
spec 215 1 1006
spec 214 5 7174
imp 5425 5270
spec 211 5 1006
spec 7176 1 7177
mp 205 7178 1006
mp 209 7175 7179
spec 6152 1 6153
subst 361 1 5 1006 2762
mp 109 7181 7182
mp 113 1006 7183
intro 7184
mp 7173 7180 7185
intro 7186
gen 7187
gen 7188
mp 474 7172 7189
intro 7190
= 649 5333
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
= 2103 4398
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
spec 7203 1 1006
= 451 449
spec 7193 5 1006
+ 132 1948
= 1 7209
refl 449
law 7211
subst 7210 449 451 1006 7212
mp 7207 7208 7213
intro 7214
mp 7195 7206 7215
intro 7216
mp 7205 1006 7217
intro 7218
gen 7219
mp 454 1006 7220
intro 7221
dne 7222
mp 7198 1006 7223
intro 7224
gen 7225
mp 457 1006 7226
intro 7227
dne 7228
intro 7229
gen 7230
gen 7231
gen 7232
mp 471 7191 7233
intro 7234
= 450 117
imp 7236 89
all 7237
imp 7238 89
+ 117 151
= 450 7240
imp 7241 89
all 7242
imp 7243 89
= 450 151
imp 7245 89
all 7246
imp 7247 89
= 571 5523
imp 7249 89
all 7250
imp 7251 89
= 571 132
imp 7253 89
all 7254
imp 7255 89
imp 7252 7256
imp 5567 7257
= 737 18
imp 7259 89
all 7260
imp 7261 89
= 737 17
imp 7263 89
all 7264
imp 7265 89
imp 7262 7266
imp 5608 7267
all 7268
spec 430 117 1006
spec 7269 17 7270
spec 7258 153 7271
= 153 153
spec 7246 5 1006
refl 153
law 7275
mp 7273 7274 7276
intro 7277
mp 7248 7272 7278
= 315 432
spec 7242 1 1006
= 448 1
= 1 7240
refl 432
law 7284
subst 7283 432 433 1006 7285
+ 0 448
= 1 7287
= 7287 1
+ 0 1253
spec 3 1253 1006
= 7287 2
spec 2405 1 2406
refl 433
law 7294
subst 7292 315 1253 7293 7295
subst 7289 7290 1253 7291 7296
subst 7288 433 1253 7297 7295
subst 7282 1253 433 7298 7293
subst 7282 433 432 7286 7299
mp 7280 7281 7300
intro 7301
mp 7244 7279 7302
mp 7239 1006 7303
intro 7304
gen 7305
mp 436 1006 7306
intro 7307
dne 7308
mp 413 1006 7309
intro 7310
gen 7311
mp 439 1006 7312
intro 7313
dne 7314
intro 7315
gen 7316
gen 7317
mp 447 7235 7318
intro 7319
= 315 5362
imp 7321 89
all 7322
imp 7323 89
= 450 18
imp 7325 89
all 7326
imp 7327 89
imp 7328 3976
imp 2573 7329
= 571 17
imp 7331 89
all 7332
imp 7333 89
= 571 18
imp 7335 89
all 7336
imp 7337 89
imp 7338 5567
imp 7334 7339
all 7340
spec 425 17 1006
spec 7341 1 7342
spec 7330 5 7343
mp 421 7344 1006
spec 3007 1 3008
subst 3976 8 13 7346 1006
mp 7324 7345 7347
intro 7348
intro 7349
gen 7350
gen 7351
gen 7352
mp 431 7320 7353
intro 7354
= 450 602
imp 7356 89
all 7357
+ 5729 1
= 7359 132
imp 7360 89
all 7361
imp 7362 89
refl 17
law 7364
subst 313 17 0 1006 7365
spec 92 132 1006
subst 5608 0 17 7366 7367
intro 7368
= 118 0
imp 7370 89
all 7371
imp 7372 89
spec 408 17 1006
+ 0 132
= 5466 7375
imp 7376 89
all 7377
imp 7378 89
+ 0 5
= 5921 7380
imp 7381 89
all 7382
imp 7383 89
= 133 0
imp 7385 89
all 7386
imp 7387 89
imp 7384 7388
+ 5536 1
= 7390 18
imp 7391 89
all 7392
imp 7393 89
imp 7394 6078
all 7395
spec 171 17 1006
spec 7396 0 7397
spec 7389 117 7398
= 7359 7375
imp 7400 89
all 7401
imp 7402 89
= 5466 5729
imp 7404 89
all 7405
imp 7406 89
+ 477 132
= 5480 7408
imp 7409 89
all 7410
imp 7411 89
+ 7408 1
= 7413 5
imp 7414 89
all 7415
imp 7416 89
imp 7417 5492
imp 7412 7418
+ 0 117
spec 5507 602 5508
spec 7419 7420 7421
= 570 602
= 5465 1
imp 7424 5492
spec 115 570 1006
spec 7425 602 7426
= 1 5729
spec 2225 17 2226
refl 602
law 7430
subst 7428 602 570 7429 7431
mp 7423 7427 7432
mp 7407 7422 7433
= 133 7375
imp 7435 89
all 7436
imp 7437 89
= 7413 477
imp 7439 89
all 7440
imp 7441 89
imp 5522 7417
imp 7442 7443
+ 734 477
+ 7445 1
= 7446 17
imp 7447 89
all 7448
imp 7449 89
= 7446 5
imp 7451 89
all 7452
imp 7453 89
imp 113 7454
imp 7450 7455
all 7456
spec 130 602 1006
spec 7457 117 7458
spec 7444 7420 7459
mp 7363 7460 1006
= 117 7420
imp 4129 5522
spec 115 117 1006
spec 7463 7420 7464
= 1 7375
spec 3 117 1006
refl 7420
law 7468
subst 7466 7420 117 7467 7469
mp 7462 7465 7470
mp 7438 7461 7471
mp 7403 7434 7472
mp 7379 7399 7473
mp 7373 7374 7474
mp 270 7369 7475
intro 7476
= 4124 132
imp 7478 89
all 7479
imp 7480 89
= 7359 568
imp 7482 89
all 7483
imp 7484 89
= 7413 1946
imp 7486 89
all 7487
imp 7488 89
+ 1946 1
= 7490 5
imp 7491 89
all 7492
imp 7493 89
imp 7494 7417
imp 7489 7495
spec 7457 450 7458
spec 7496 117 7497
= 602 450
= 5729 1
imp 7500 7417
spec 115 602 1006
spec 7501 450 7502
= 1 568
refl 450
law 7505
subst 7504 450 602 1006 7506
mp 7499 7503 7507
mp 7485 7498 7508
= 6183 132
imp 7510 89
all 7511
imp 7512 89
= 4124 1948
imp 7514 89
all 7515
imp 7516 89
= 7490 1635
imp 7518 89
all 7519
imp 7520 89
+ 1635 1
= 7522 5
imp 7523 89
all 7524
imp 7525 89
imp 7526 7494
imp 7521 7527
+ 4835 1
= 7529 17
imp 7530 89
all 7531
imp 7532 89
= 7529 5
imp 7534 89
all 7535
imp 7536 89
imp 113 7537
imp 7533 7538
all 7539
spec 130 450 1006
spec 7540 448 7541
spec 7528 117 7542
= 4883 734
imp 7544 89
all 7545
imp 7546 89
= 7490 735
imp 7548 89
all 7549
imp 7550 89
imp 113 7551
imp 7547 7552
= 5130 1839
imp 7554 89
all 7555
imp 7556 89
+ 1966 1
= 7558 1840
imp 7559 89
all 7560
imp 7561 89
imp 113 7562
imp 7557 7563
all 7564
= 5185 117
imp 7566 89
all 7567
imp 7568 89
+ 4840 1
= 7570 153
imp 7571 89
all 7572
imp 7573 89
imp 113 7574
imp 7569 7575
all 7576
all 7577
spec 162 132 1006
spec 7578 132 7579
spec 7565 1 7580
spec 7553 5 7581
spec 97 132 1006
mp 5533 7582 7583
mp 209 7584 7179
mp 7517 7543 7585
= 448 117
= 1948 1
imp 7588 7526
spec 115 448 1006
spec 7589 117 7590
mp 7587 7591 1006
mp 7513 7586 7592
mp 7481 7509 7593
mp 7363 7477 7594
mp 2577 1006 7595
intro 7596
= 737 132
imp 7598 89
all 7599
imp 7600 89
spec 7599 1 1006
= 5333 5729
+ 1 735
= 7604 2224
= 735 132
imp 7605 7606
+ 1 1966
= 7608 13
= 1966 5
imp 7609 7610
all 7611
spec 46 571 1006
spec 7612 117 7613
spec 7607 132 7614
= 736 1
+ 1948 571
+ 1635 735
= 7618 1
* 477 25
* 734 140
= 7621 1
= 7621 737
refl 7620
law 7624
subst 7623 25 5 1006 7625
subst 7622 568 5729 1006 7626
= 1 7621
* 734 118
+ 1635 737
= 7629 7630
* 1839 8
+ 1840 1842
= 7632 7633
all 7634
spec 74 477 1006
spec 7635 17 7636
spec 7631 1 7637
subst 7628 7620 7617 7638 7625
subst 7619 7620 5729 7627 7639
= 736 7604
= 1 1635
refl 1948
law 7643
subst 7642 1948 132 1006 7644
refl 5333
law 7646
subst 7641 132 1948 7645 7647
subst 7616 7617 5729 7640 7648
mp 7603 7615 7649
mp 2574 7602 7650
intro 7651
mp 7601 1006 7652
intro 7653
gen 7654
mp 112 1006 7655
intro 7656
dne 7657
mp 2577 1006 7658
intro 7659
mp 205 7597 7660
intro 7661
dne 7662
mp 2577 1006 7663
intro 7664
gen 7665
mp 7358 1006 7666
intro 7667
dne 7668
mp 2573 1006 7669
intro 7670
gen 7671
mp 412 1006 7672
intro 7673
dne 7674
intro 7675
intro 7676
gen 7677
gen 7678
gen 7679
mp 426 7355 7680
intro 7681
spec 219 1 1006
spec 218 0 7683
mp 407 7684 1006
mp 102 7685 6093
intro 7686
gen 7687
mp 409 7682 7688
intro 7689
spec 1379 1 1006
subst 333 5 389 1006 2786
subst 1277 389 5 7692 1329
mp 394 7691 7693
intro 7694
mp 1381 1006 7695
intro 7696
gen 7697
mp 392 1006 7698
intro 7699
dne 7700
intro 7701
mp 398 1006 7702
spec 985 1 1006
subst 3281 371 5 1006 1327
subst 519 371 389 1329 7705
mp 390 7704 7706
intro 7707
mp 987 1006 7708
intro 7709
gen 7710
mp 396 1006 7711
intro 7712
dne 7713
intro 7714
mp 399 7703 7715
intro 7716
gen 7717
mp 403 7690 7718
intro 7719
= 8 51
imp 7721 89
all 7722
imp 7723 89
spec 218 51 7683
spec 357 1 1006
spec 356 51 7726
mp 380 1006 1006
intro 7728
intro 7729
mp 382 1006 7730
intro 7731
dne 7732
spec 231 51 1006
mp 366 7733 7734
mp 370 1006 1006
intro 7736
intro 7737
mp 378 7735 7738
intro 7739
dne 7740
mp 370 7727 7741
mp 7724 7725 7742
mp 225 7743 6098
intro 7744
intro 7745
gen 7746
gen 7747
mp 388 7720 7748
intro 7749
+ 3010 1
= 7751 3006
imp 7752 89
all 7753
imp 7754 89
= 5921 18
imp 7756 89
all 7757
imp 7758 89
imp 7759 5455
all 7760
spec 171 5 1006
spec 7761 1 7762
spec 169 51 7763
= 174 3006
imp 7765 89
all 7766
imp 7767 89
= 7751 173
imp 7769 89
all 7770
imp 7771 89
+ 117 51
+ 7773 1
= 7774 233
imp 7775 89
all 7776
imp 7777 89
= 7774 5
imp 7779 89
all 7780
imp 7781 89
imp 3167 7782
imp 7778 7783
+ 132 51
+ 7785 1
= 7786 17
imp 7787 89
all 7788
imp 7789 89
= 7786 5
imp 7791 89
all 7792
imp 7793 89
imp 113 7794
imp 7790 7795
all 7796
spec 130 3006 1006
spec 7797 6 7798
spec 7784 3096 7799
= 3006 6
imp 3012 7782
spec 115 3006 1006
spec 7802 6 7803
= 1 173
refl 6
law 7806
subst 7805 6 1300 3029 7807
subst 3012 1300 6 7808 3009
mp 7801 7804 7809
mp 7772 7800 7810
= 7 3006
imp 7812 89
all 7813
imp 7814 89
imp 191 3167
imp 6620 7816
spec 5310 198 5311
spec 7817 3096 7818
mp 178 7819 1006
= 198 3096
= 6 1
imp 7822 191
spec 115 198 1006
spec 7823 3096 7824
= 1 3006
spec 15 1 1006
spec 14 51 7827
refl 3096
law 7829
subst 7826 3096 221 7828 7830
= 3006 1
s 1806
= 3014 198
add0 1
law 7835
refl 7833
law 7837
subst 7834 1806 1 7836 7838
addS 1 0
law 7840
subst 7832 7833 198 7839 7841
subst 7826 3096 198 7842 7830
subst 7822 3096 221 7828 7843
subst 7822 221 3096 7831 7844
mp 7821 7825 7845
mp 7815 7820 7846
mp 7768 7811 7847
mp 7755 7764 7848
intro 7849
gen 7850
gen 7851
mp 358 7750 7852
intro 7853
= 256 132
imp 7855 89
imp 255 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 225 7864
spec 268 5 1006
spec 7865 1 7866
mp 225 7867 6098
imp 327 89
all 7869
imp 7870 89
imp 6278 89
all 7872
imp 7873 89
spec 7872 1 1006
imp 286 6278
imp 517 6304
all 7877
imp 6398 6331
all 7879
all 7880
spec 331 117 1006
spec 7881 17 7882
spec 7878 5 7883
spec 7876 1 7884
mp 260 7885 1006
mp 327 7875 7886
intro 7887
mp 7874 1006 7888
intro 7889
gen 7890
mp 262 1006 7891
intro 7892
dne 7893
mp 7871 1006 7894
intro 7895
gen 7896
mp 265 7868 7897
intro 7898
dne 7899
mp 353 1006 7900
intro 7901
= 5 5
imp 196 7903
+ 59 17
= 7905 17
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 191 7910
imp 7911 89
imp 225 7912
imp 7913 89
imp 7904 7914
imp 7915 89
spec 351 5 1006
intro 2786
mp 7904 1006 7918
spec 3388 1 3389
mp 225 7920 1006
mp 3386 7921 5649
intro 7922
dne 7923
intro 7924
mp 7913 7919 7925
intro 7926
mp 7916 7917 7927
intro 7928
mp 353 1006 7929
intro 7930
mp 197 7902 7931
intro 7932
dne 7933
gen 7934
gen 7935
mp 355 7854 7936
intro 7937
spec 3388 17 3389
= 221 173
imp 7940 89
all 7941
imp 7942 89
imp 191 225
imp 7943 7944
spec 3623 198 3624
spec 7945 17 7946
spec 3631 1 3632
mp 102 7948 6093
mp 231 7947 7949
mp 255 1006 1006
intro 7951
intro 7952
mp 259 1006 7953
intro 7954
dne 7955
mp 255 7950 7956
mp 276 7939 7957
mp 4328 7958 7366
intro 7959
dne 7960
intro 7961
mp 314 1006 7962
mp 255 1006 7956
spec 318 5 1006
mp 259 1006 6413
intro 7966
dne 7967
mp 257 7965 7968
intro 7969
mp 320 7964 7970
intro 7971
intro 7972
mp 324 7963 7973
intro 7974
intro 7975
gen 7976
gen 7977
gen 7978
gen 7979
mp 332 7938 7980
intro 7981
imp 6217 89
imp 517 89
all 7984
imp 7985 89
imp 3737 7986
imp 7987 89
imp 3733 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
spec 7991 5 1006
imp 286 6388
imp 517 6292
all 7996
imp 6398 6318
all 7998
all 7999
spec 297 117 1006
spec 8000 17 8001
spec 7997 5 8002
spec 7995 1 8003
mp 260 8004 1006
mp 293 7994 8005
intro 8006
mp 7993 1006 8007
intro 8008
gen 8009
mp 262 1006 8010
intro 8011
dne 8012
mp 7983 1006 8013
intro 8014
gen 8015
mp 265 7868 8016
intro 8017
dne 8018
mp 310 1006 8019
intro 8020
imp 196 4005
+ 4060 1
= 8023 17
imp 8024 89
imp 338 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 225 8030
imp 8031 89
imp 8022 8032
imp 8033 89
spec 308 0 1006
mp 8022 1006 4057
mp 8031 8036 7925
intro 8037
mp 8034 8035 8038
intro 8039
mp 310 1006 8040
intro 8041
mp 197 8021 8042
intro 8043
dne 8044
gen 8045
gen 8046
mp 312 7982 8047
intro 8048
mp 272 1006 7962
spec 287 1 1006
mp 260 8051 1006
intro 8052
intro 8053
mp 290 8050 8054
intro 8055
intro 8056
gen 8057
gen 8058
gen 8059
gen 8060
mp 298 8049 8061
intro 8062
spec 226 1 1006
mp 225 8064 1006
imp 6211 89
all 8066
imp 8067 89
imp 6223 89
all 8069
imp 8070 89
subst 333 5 198 1006 2786
= 7 173
imp 8073 89
all 8074
imp 8075 89
+ 6640 5
= 8077 132
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8076 8082
imp 8083 89
imp 8084 89
all 8085
spec 250 1 1006
spec 249 17 8087
= 7 475
imp 8089 89
all 8090
imp 8091 89
+ 6651 1
= 8093 477
imp 8094 89
imp 8092 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
= 7 478
imp 8104 89
all 8105
imp 8106 89
+ 483 1
= 8108 734
imp 8109 89
imp 8107 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
spec 8116 1 1006
= 174 233
imp 8120 89
all 8121
imp 8122 89
imp 8123 8079
imp 8124 89
spec 8098 5 1006
mp 8123 1006 1006
mp 8078 8127 1006
intro 8128
mp 8125 8126 8129
intro 8130
mp 8100 8119 8131
intro 8132
mp 8118 1006 8133
intro 8134
gen 8135
mp 8080 1006 8136
intro 8137
dne 8138
intro 8139
mp 8081 1006 1006
intro 8141
intro 8142
mp 8083 1006 8143
intro 8144
dne 8145
mp 8081 8140 8146
intro 8147
mp 8076 1006 1006
intro 8149
intro 8150
mp 8083 1006 8151
intro 8152
dne 8153
mp 8076 8148 8154
intro 8155
mp 8084 8156 1006
mp 8103 1006 8157
intro 8158
gen 8159
mp 8086 8088 8160
intro 8161
dne 8162
subst 8071 198 5 8072 8163
mp 8068 1006 8164
intro 8165
gen 8166
mp 201 8065 8167
intro 8168
dne 8169
intro 8170
gen 8171
gen 8172
mp 269 8063 8173
intro 8174
= 239 173
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 237 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 249 8185
all 8186
= 8077 0
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8076 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
ind 249
+ 58 0
= 8199 0
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 231 8204
imp 8205 89
spec 8195 0 1006
spec 231 1 1006
mp 231 1006 8208
* 198 0
+ 8210 0
= 8211 0
spec 8201 0 1006
* 6 0
+ 8214 0
= 8215 1
mul0 198
law 8217
add0 8210
law 8219
subst 8216 8210 0 8218 8220
mp 8212 8213 8221
intro 8222
mp 8203 8209 8223
intro 8224
mp 8206 8207 8225
intro 8226
mp 8197 8198 8227
+ 486 5
= 8229 233
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8092 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
mp 243 1006 1006
intro 8240
intro 8241
mp 245 1006 8242
intro 8243
dne 8244
* 478 1
+ 8246 5
= 8247 475
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8107 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
= 6 233
imp 8258 89
s 173
+ 8260 1
= 8261 475
imp 8262 89
all 8263
imp 8264 89
+ 486 173
= 8266 233
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
spec 8255 6 1006
= 174 475
imp 8275 89
all 8276
imp 8277 89
imp 3005 89
s 233
+ 8280 1
= 8281 5
imp 8282 89
all 8283
imp 8284 89
imp 8279 8285
imp 3167 8286
spec 215 6 1006
spec 8287 233 8288
mp 8278 8289 1006
mp 8259 8290 1006
mp 8265 1006 8291
+ 238 6
= 8293 173
spec 8268 1 1006
+ 483 173
= 8296 1
s 239
+ 483 17
s 8299
= 8300 198
refl 8298
law 8302
subst 8301 239 17 1006 8303
addS 238 5
law 8305
subst 8297 8298 173 8304 8306
mp 8294 8295 8307
intro 8308
mp 8270 8292 8309
intro 8310
mp 8273 8274 8311
intro 8312
mp 8257 1006 8313
intro 8314
+ 486 0
= 8316 233
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 3614 8321
imp 8322 89
spec 8255 0 1006
spec 231 117 1006
mp 3614 1006 8325
* 233 198
+ 8327 0
= 8328 173
spec 8318 198 1006
+ 7067 0
= 8331 1
+ 238 233
= 6910 1
+ 64 1
+ 64 173
= 8335 8336
= 1 475
subst 7805 6 233 1006 7807
refl 233
law 8340
subst 8338 233 6 8339 8341
+ 58 6
refl 8343
law 8344
subst 8337 6 233 8342 8345
subst 8334 8293 173 8307 8346
mulS 233 1
law 8348
add0 8327
law 8350
subst 8332 8327 8333 8349 8351
subst 8332 8333 173 8347 8352
mp 8329 8330 8353
intro 8354
mp 8320 8326 8355
intro 8356
mp 8323 8324 8357
intro 8358
mp 8257 1006 8359
intro 8360
mp 8259 8315 8361
intro 8362
dne 8363
mp 8257 1006 8364
intro 8365
gen 8366
mp 242 8245 8367
intro 8368
dne 8369
intro 8370
mp 237 1006 1006
intro 8372
intro 8373
mp 245 1006 8374
intro 8375
dne 8376
mp 237 8371 8377
mp 8239 1006 8378
intro 8379
gen 8380
mp 248 1006 8381
intro 8382
dne 8383
intro 8384
gen 8385
mp 8187 8228 8386
gen 8387
mp 251 8175 8388
intro 8389
gen 7949
mp 232 8390 8391
intro 8392
spec 203 1 1006
mp 197 8394 7923
intro 8395
gen 8396
mp 227 8393 8397
intro 8398
spec 5310 1 5311
spec 5364 5 8400
imp 520 3167
imp 126 8402
spec 215 5 1006
spec 8403 1 8404
mp 113 8405 1006
mp 192 8406 1006
mp 191 8401 8407
mp 209 8408 1006
mp 5389 5390 8409
intro 8410
dne 8411
intro 8412
intro 8413
gen 8414
gen 8415
mp 220 8399 8416
intro 8417
mp 197 8394 1006
= 476 117
imp 8420 89
all 8421
imp 8422 89
spec 8421 1 1006
+ 475 5
= 8425 1
= 1 138
refl 140
law 8428
subst 8427 140 17 1006 8429
subst 313 17 140 8430 7365
= 8425 133
+ 51 4928
+ 117 198
+ 132 6
= 1 8435
= 8435 1
+ 117 221
+ 132 1300
= 8439 1
+ 51 118
+ 51 5523
= 8442 221
spec 2225 1 2226
refl 8441
law 8445
subst 8443 118 4928 8444 8446
+ 132 221
+ 51 133
= 8448 8449
+ 477 8
+ 5 2296
= 8451 8452
all 8453
spec 34 117 1006
spec 8454 51 8455
spec 8450 1 8456
subst 8440 8441 8433 8447 8457
= 8435 133
refl 8434
law 8460
subst 8459 198 221 7844 8461
subst 8437 8438 8433 8458 8462
subst 8436 8434 8433 8463 8461
+ 51 117
+ 8465 1
+ 51 132
+ 8467 5
= 8468 1
+ 8467 1
= 8470 8449
spec 2949 117 2950
spec 8471 1 8472
subst 8469 8441 8433 8447 8473
= 8425 13
= 475 1
spec 2225 51 2226
= 1 7785
= 7785 1
s 4727
s 5770
= 8481 198
refl 8480
law 8483
subst 8482 4727 117 4729 8484
addS 117 0
law 8486
subst 8479 8480 233 8485 8487
refl 7773
law 8489
subst 8478 7773 233 8488 8490
subst 8476 7773 8465 8477 8491
refl 498
law 8493
subst 8475 233 8465 8492 8494
subst 8426 8466 8433 8474 8495
subst 8426 8433 8434 8464 8496
subst 8432 198 5 8072 8497
subst 8426 140 17 8431 8498
mp 3488 8424 8499
intro 8500
mp 8423 1006 8501
intro 8502
gen 8503
mp 201 8419 8504
intro 8505
dne 8506
mp 3491 1006 8507
intro 8508
= 117 118
subst 8510 0 1 5649 5655
subst 5641 25 5 1006 8511
mp 37 1006 8512
intro 8513
dne 8514
mp 3491 1006 8515
intro 8516
mp 197 8509 8517
intro 8518
dne 8519
mp 3491 1006 8520
intro 8521
gen 8522
mp 112 1006 8523
intro 8524
dne 8525
intro 8526
intro 8527
gen 8528
gen 8529
mp 216 8418 8530
intro 8531
imp 191 89
= 8 173
imp 8534 89
all 8535
imp 8536 89
imp 8533 8537
all 8538
imp 211 8539
all 8540
imp 102 89
imp 8542 407
all 8543
ind 211
mp 102 1006 6093
intro 8546
dne 8547
intro 8548
gen 8549
mp 8544 8545 8550
= 25 233
imp 8552 89
all 8553
imp 8554 89
= 8 475
imp 8556 89
all 8557
imp 8558 89
spec 180 1 1006
spec 179 17 8560
imp 5301 89
imp 8562 6629
spec 8563 1 1006
imp 5301 6588
spec 180 17 1006
spec 8565 1 8566
mp 126 8567 1006
subst 3618 198 5 8072 8568
mp 3491 1006 8569
intro 8570
mp 5425 8564 8571
mp 5270 8561 8572
subst 8559 198 5 8072 8573
mp 8555 1006 8574
intro 8575
gen 8576
mp 201 8419 8577
intro 8578
dne 8579
mp 8537 1006 8580
intro 8581
= 8 233
imp 8583 89
all 8584
imp 8585 89
spec 102 6 1006
subst 8586 0 1 5649 8587
mp 8537 1006 8588
intro 8589
mp 197 8582 8590
intro 8591
dne 8592
intro 8593
gen 8594
intro 8595
gen 8596
mp 8541 8551 8597
mp 212 8532 8598
intro 8599
= 198 0
imp 8601 89
= 6 198
imp 8603 89
all 8604
imp 8605 89
imp 8602 8606
imp 203 8607
all 8608
imp 4005 89
= 0 198
imp 8611 89
all 8612
imp 8613 89
imp 8610 8614
ind 203
mp 4005 1006 4056
intro 8617
dne 8618
intro 8619
mp 8615 8616 8620
= 198 198
spec 8604 1 1006
refl 198
law 8624
mp 8622 8623 8625
intro 8626
intro 8627
intro 8628
gen 8629
mp 8609 8621 8630
mp 204 8600 8631
intro 8632
mp 191 8401 1006
spec 115 1 1006
spec 114 5 8635
mp 361 8636 4698
mp 209 8634 8637
mp 5389 5390 8638
intro 8639
intro 8640
gen 8641
gen 8642
mp 195 8633 8643
intro 8644
nz 1
law 8646
+ 5 198
= 8648 3013
+ 1 6
= 8650 1806
= 6 0
imp 8651 8652
+ 1 173
= 8654 13
= 173 5
imp 8655 8656
all 8657
spec 46 198 1006
spec 8658 0 8659
spec 8653 5 8660
+ 17 6
= 8662 1
+ 173 5
= 8664 1
subst 8665 5 3013 5741 1006
+ 51 13
= 1 8664
+ 2920 5
= 8669 1
+ 51 18
= 8671 221
refl 2947
law 8673
subst 8672 8 13 7346 8674
spec 2945 1 2951
subst 8670 2947 8667 8675 8676
= 8664 13
refl 7
law 8679
subst 8678 6 1300 3029 8680
subst 8665 2946 8667 8677 8681
subst 8668 7 8667 8682 8680
+ 5 221
+ 17 1300
= 8685 1
spec 2933 1 2939
subst 8686 2947 8667 8675 8687
= 8662 25
refl 8648
law 8690
subst 8689 198 221 7844 8691
subst 8663 8684 8667 8688 8692
subst 8663 8667 7 8683 8693
subst 8663 7 3013 8666 8694
mp 8649 8661 8695
mp 8601 8647 8696
mp 89 1006 8697
intro 8698
gen 8699
mp 184 1006 8700
intro 8701
dne 8702
intro 8703
gen 8704
mp 187 8645 8705
intro 8706
spec 6618 1 1006
+ 233 5
= 8709 198
subst 333 5 25 5627 2786
= 8709 1
+ 51 42
s 25
s 140
= 1 8715
= 8715 1
+ 42 51
+ 629 51
= 8719 1
+ 1 2920
= 8684 2947
spec 34 1 1006
spec 33 51 8723
spec 8722 17 8724
+ 1 3010
+ 5 7773
= 8727 8
spec 4929 51 4930
refl 8726
law 8730
subst 8728 3010 2920 8729 8731
= 5391 2935
spec 23 1 1006
spec 22 17 8734
spec 8733 51 8735
subst 8720 8726 8721 8732 8736
subst 8720 8721 8713 8725 8737
s 42
= 1 8719
+ 42 0
s 8741
+ 629 0
s 8743
= 8744 198
add0 42
law 8746
refl 8742
law 8748
subst 8745 8741 42 8747 8749
addS 42 0
law 8751
subst 8720 8742 8739 8750 8752
refl 8718
law 8754
subst 8740 8718 8739 8753 8755
= 8715 198
refl 8714
law 8758
subst 8757 25 42 4931 8759
subst 8717 8739 8718 8756 8760
subst 8717 8718 8713 8738 8761
subst 8716 8714 8713 8762 8759
+ 8465 5
= 8764 1
+ 51 140
= 8766 221
refl 2932
law 8768
subst 8767 25 42 4931 8769
= 8466 8441
spec 2949 17 2950
spec 8771 1 8772
subst 8765 2932 8713 8770 8773
= 8709 13
= 233 1
= 1 7773
= 7773 1
= 8480 198
refl 3016
law 8780
subst 8779 3015 17 4718 8781
addS 17 0
law 8783
subst 8778 3016 173 8782 8784
refl 3010
law 8786
subst 8777 3010 173 8785 8787
subst 8776 3010 2920 8729 8788
refl 174
law 8790
subst 8775 173 2920 8789 8791
subst 8712 2944 8713 8774 8792
subst 8712 8713 8714 8763 8793
subst 8710 25 5 8711 8794
mp 175 8708 8795
intro 8796
mp 6620 1006 8797
intro 8798
gen 8799
mp 112 1006 8800
intro 8801
dne 8802
intro 8803
gen 8804
gen 8805
mp 181 8707 8806
intro 8807
spec 135 1 1006
+ 118 5
= 8810 18
= 5921 118
= 5523 117
imp 8812 8813
= 5535 8
= 5534 5
imp 8815 8816
all 8817
spec 40 118 1006
spec 8818 17 8819
spec 8814 5 8820
+ 5523 17
= 8822 1
+ 1 629
+ 138 5
= 1 8825
= 8825 1
+ 567 5
= 8828 1
+ 5 4928
spec 2937 1 2938
spec 32 117 8831
+ 17 5523
= 8833 25
refl 2935
law 8835
subst 8834 118 4928 8444 8836
+ 17 133
= 5400 8838
spec 3062 117 3063
spec 8839 1 8840
subst 8829 2935 8830 8837 8841
subst 8829 8830 8824 8832 8842
= 8825 13
refl 164
law 8845
subst 8844 140 629 5220 8846
subst 8827 5391 8824 8843 8847
subst 8826 164 8824 8848 8846
+ 4928 5
+ 5275 17
= 8851 1
+ 1 140
+ 5 138
= 8854 8
refl 8853
law 8856
subst 8855 140 629 5220 8857
+ 5275 1
= 8859 5906
spec 22 117 8734
spec 8860 5 8861
subst 8852 8853 8824 8858 8862
= 8822 42
refl 8810
law 8865
subst 8864 118 4928 8444 8866
subst 8823 8850 8824 8863 8867
subst 8823 8824 164 8849 8868
subst 8823 164 18 1006 8869
mp 8811 8821 8870
mp 119 8809 8871
intro 8872
mp 137 1006 8873
intro 8874
gen 8875
mp 167 1006 8876
intro 8877
dne 8878
intro 8879
gen 8880
gen 8881
gen 8882
mp 172 8808 8883
intro 8884
+ 930 1
= 8886 151
imp 8887 89
all 8888
imp 8889 89
+ 1838 1
= 8891 930
imp 8892 89
all 8893
imp 8894 89
+ 1230 450
+ 930 8896
= 8897 151
spec 8893 8896 1006
+ 905 64
+ 1838 8900
= 8901 1253
= 1 5548
refl 5536
law 8904
subst 8903 5536 132 1006 8905
subst 2722 132 5536 8906 6748
* 5548 5
+ 905 8908
+ 1838 8909
* 5548 1
= 8910 8911
= 1 5523
refl 118
law 8914
subst 8913 118 17 1006 8915
subst 313 17 118 8916 7365
= 8910 1
+ 1230 2062
+ 2133 8919
+ 64 8920
* 5536 118
* 5548 5523
= 1 8923
= 8923 1
* 5282 4928
+ 17 734
* 8927 5275
= 8928 1
+ 64 1230
+ 2133 2062
+ 8930 8931
+ 1397 905
+ 2135 2073
+ 8933 8934
= 8935 1
+ 1230 8931
+ 64 8937
+ 905 8934
+ 1397 8939
= 8940 1429
+ 905 2214
+ 905 1
+ 2135 8943
= 8942 8944
+ 2062 8
+ 5 2311
= 8946 8947
all 8948
spec 34 1230 1006
spec 8949 2133 8950
spec 8945 2062 8951
refl 8938
law 8953
subst 8941 8937 8920 8952 8954
+ 8933 1
+ 1397 8943
= 8956 8957
+ 907 5
+ 8959 1
+ 907 8
= 8960 8961
all 8962
spec 23 64 1006
spec 8963 1230 8964
spec 8958 8931 8965
subst 8936 8938 8921 8955 8966
* 5 4928
* 477 4928
+ 8968 8969
* 17 5275
* 734 5275
+ 8971 8972
= 8973 1
+ 8930 8969
+ 8933 8972
= 8976 8956
= 8972 1
+ 571 930
+ 735 1838
= 8980 1
+ 2133 930
+ 2135 1838
= 8983 2214
spec 2127 117 2128
refl 8982
law 8986
subst 8984 930 2062 8985 8987
+ 1 1838
= 8980 8989
refl 8979
law 8991
subst 8990 571 2133 2145 8992
subst 8981 8982 8931 8988 8993
* 734 8
+ 735 737
= 8995 8996
spec 7635 1 7636
spec 8997 117 8998
subst 8978 8979 8931 8994 8999
refl 8975
law 9001
subst 8977 8969 8931 9000 9002
+ 1 8972
= 8973 9004
= 8971 1
+ 59 1230
+ 69 905
+ 1 905
= 9008 9009
refl 9007
law 9011
subst 9010 59 64 1040 9012
all 1268
spec 74 5 1006
spec 9014 1 9015
spec 72 117 9016
subst 9006 9007 8930 9013 9017
refl 8970
law 9019
subst 9005 8968 8930 9018 9020
subst 8974 8975 8932 9003 9021
* 8927 1
+ 70 737
= 9023 9024
* 140 1
+ 315 59
= 9026 9027
all 9028
spec 80 5 1006
spec 9029 477 9030
spec 9025 4928 9031
subst 8929 8970 8932 9022 9032
subst 8929 8932 8921 8967 9033
* 5282 118
* 8927 5523
= 9036 9023
refl 9035
law 9038
subst 9037 118 4928 8444 9039
* 1 5523
= 8923 9041
spec 5001 5 5002
refl 8922
law 9044
subst 9042 5536 5282 9043 9045
subst 8925 9035 8926 9040 9046
subst 8925 8926 8921 9034 9047
subst 8924 8922 8921 9048 9045
+ 2133 1230
+ 64 9050
+ 2062 9051
+ 2135 905
+ 1397 9053
+ 2073 9054
= 9055 1
+ 2062 9050
+ 64 9057
+ 2073 9053
+ 1397 9059
= 9060 1429
= 9059 1
+ 2062 1230
+ 2133 9063
+ 2073 905
+ 2135 9065
= 9066 2214
+ 2073 1
+ 1 2073
= 9068 9069
spec 15 2062 1006
spec 9070 1230 9071
refl 9064
law 9073
subst 9067 9063 8919 9072 9074
+ 2073 2214
+ 2135 9068
= 9076 9077
* 477 1839
+ 9079 8
+ 9079 1
+ 5 9081
= 9080 9082
all 9083
spec 34 2062 1006
spec 9084 2133 9085
spec 9078 1230 9086
subst 9062 9064 8920 9075 9087
refl 9058
law 9089
subst 9061 9057 8920 9088 9090
+ 2073 1429
+ 1397 9068
= 9092 9093
spec 9084 64 9085
spec 9094 9050 9095
subst 9056 9058 8921 9091 9096
* 5536 1
+ 1230 9098
+ 2062 9099
+ 2073 8909
= 9101 9068
= 8909 1
+ 64 2133
+ 1230 9104
+ 1397 2135
+ 905 9106
= 9107 1
+ 1230 2133
+ 64 9109
+ 905 2135
+ 1397 9111
= 9112 1429
= 8943 9009
spec 15 1230 1006
spec 9114 2133 9115
refl 9110
law 9117
subst 9113 9109 9050 9116 9118
+ 905 1429
= 9120 8957
spec 8949 64 8950
spec 9121 2133 9122
subst 9108 9110 9051 9119 9123
= 8909 8943
= 8908 1
* 5282 1
* 8927 5
= 9128 1
+ 59 571
+ 69 735
= 9131 1
+ 64 571
+ 1397 735
= 9134 1429
refl 9133
law 9136
subst 9135 571 2133 2145 9137
= 9131 7604
refl 9130
law 9140
subst 9139 59 64 1040 9141
subst 9132 9133 9104 9138 9142
spec 9025 1 9031
subst 9129 9130 9104 9143 9144
= 8908 64
refl 9098
law 9147
subst 9146 5536 5282 9043 9148
subst 9126 9127 9104 9145 9149
refl 9099
law 9151
subst 9125 9098 9104 9150 9152
subst 9103 9105 9051 9124 9153
refl 9100
law 9155
subst 9102 9099 9051 9154 9156
+ 1 8909
= 8910 9158
+ 930 9099
refl 9160
law 9161
subst 9159 930 2062 8985 9162
subst 8918 9100 9052 9157 9163
subst 8918 9052 8921 9097 9164
subst 8918 8921 8922 9049 9165
subst 8912 118 17 8917 9166
subst 8902 5536 132 8907 9167
mp 8898 8899 9168
intro 9169
mp 8895 1006 9170
intro 9171
gen 9172
mp 121 1006 9173
intro 9174
dne 9175
mp 8890 1006 9176
intro 9177
gen 9178
mp 136 1006 9179
intro 9180
dne 9181
intro 9182
intro 9183
gen 9184
gen 9185
gen 9186
gen 9187
mp 163 8885 9188
intro 9189
+ 477 117
+ 9191 1
= 9192 138
imp 9193 89
all 9194
imp 9195 89
+ 734 132
+ 9197 1
= 9198 9191
imp 9199 89
all 9200
imp 9201 89
+ 9191 8
= 9203 138
spec 9200 8 1006
+ 9197 18
= 9206 4928
= 9206 5549
= 9206 1
+ 5 5860
+ 1 9210
+ 5536 118
+ 5548 5523
= 1 9213
= 9213 1
+ 5282 4928
+ 8927 5275
= 9217 1
+ 1 5860
+ 5 9219
spec 32 5860 8831
+ 477 4928
+ 5 9222
+ 734 5275
+ 17 9224
= 9225 25
= 9224 1
+ 1 9191
+ 5 9197
= 9229 8
spec 5001 117 5002
refl 9228
law 9232
subst 9230 9191 5860 9231 9233
+ 1839 8
+ 5 5130
= 9235 9236
all 9237
spec 34 477 1006
spec 9238 1 9239
spec 4885 117 9240
subst 9227 9228 9219 9234 9241
refl 9223
law 9243
subst 9226 9222 9219 9242 9244
+ 8927 1
+ 17 4883
= 9246 9247
spec 3062 477 3063
spec 9248 4928 9249
subst 9218 9223 9220 9245 9250
subst 9218 9220 9211 9221 9251
+ 5282 118
+ 8927 5523
= 9254 9246
refl 9253
law 9256
subst 9255 118 4928 8444 9257
+ 1 5523
= 9213 9259
refl 9212
law 9261
subst 9260 5536 5282 9043 9262
subst 9215 9253 9216 9258 9263
subst 9215 9216 9211 9252 9264
subst 9214 9212 9211 9265 9262
+ 5860 13
+ 5870 5362
= 9268 1
+ 1 5282
+ 117 9270
+ 5 8927
+ 132 9272
= 9273 1
+ 117 5282
+ 1 9275
+ 132 8927
+ 5 9277
= 9278 8
+ 132 25
= 9280 8838
spec 8454 5 8455
spec 9281 477 9282
refl 9276
law 9284
subst 9279 9275 9210 9283 9285
spec 8454 1 8455
spec 5907 5282 9287
subst 9274 9276 9211 9286 9288
+ 477 13
+ 117 9290
+ 734 5362
+ 132 9292
= 9293 133
= 9292 1
+ 1 5536
+ 5 5548
= 9297 8
refl 9296
law 9299
subst 9298 5536 5282 9043 9300
spec 4885 5 9240
subst 9295 9296 9270 9301 9302
refl 9291
law 9304
subst 9294 9290 9270 9303 9305
+ 5870 1
+ 132 4883
= 9307 9308
= 7390 8451
all 9310
spec 23 117 1006
spec 9311 477 9312
spec 9309 13 9313
subst 9269 9291 9271 9306 9314
subst 9269 9271 9211 9289 9315
+ 5860 8
+ 5870 18
= 9318 9307
refl 9317
law 9320
subst 9319 8 13 7346 9321
+ 1 18
= 9206 9323
refl 9203
law 9325
subst 9324 9191 5860 9231 9326
subst 9209 9317 9267 9322 9327
subst 9209 9267 9211 9316 9328
subst 9209 9211 9212 9266 9329
subst 9208 118 17 8917 9330
subst 9207 5536 132 8907 9331
mp 9204 9205 9332
intro 9333
mp 9202 1006 9334
intro 9335
gen 9336
mp 121 1006 9337
intro 9338
dne 9339
mp 9196 1006 9340
intro 9341
gen 9342
mp 136 1006 9343
intro 9344
dne 9345
intro 9346
intro 9347
gen 9348
gen 9349
gen 9350
gen 9351
mp 150 9190 9352
intro 9353
= 5905 17
spec 6180 8 1006
+ 477 18
= 9357 1
= 9357 13
= 1 5534
refl 5523
law 9361
subst 9360 5523 117 1006 9362
refl 117
law 9364
subst 1718 117 5523 9363 9365
+ 1 5275
+ 5534 5
= 1 9368
= 9368 1
+ 5412 5
= 9371 1
+ 5 2224
spec 32 132 8831
+ 17 5536
= 9375 25
spec 2298 1 2299
refl 5906
law 9378
subst 9376 133 2224 9377 9379
+ 17 2296
= 5413 9381
spec 3062 132 3063
spec 9382 1 9383
subst 9372 5906 9373 9380 9384
subst 9372 9373 9367 9374 9385
= 9368 13
spec 2298 5 2299
refl 5921
law 9389
subst 9387 5523 5275 9388 9390
subst 9370 8859 9367 9386 9391
subst 9369 5921 9367 9392 9390
+ 132 13
+ 477 5362
= 9395 1
+ 5 5534
= 9397 8
refl 9259
law 9399
subst 9398 5523 5275 9388 9400
spec 4886 1 4887
spec 8453 5 9402
subst 9396 9259 9367 9401 9403
= 9357 2296
refl 5905
law 9406
subst 9405 8 13 7346 9407
subst 9358 9394 9367 9404 9408
subst 9358 9367 5921 9393 9409
subst 9359 5523 117 9366 9410
subst 9358 118 17 8917 9411
mp 9355 9356 9412
intro 9413
mp 6182 1006 9414
intro 9415
gen 9416
mp 121 1006 9417
intro 9418
dne 9419
mp 5455 1006 9420
intro 9421
gen 9422
mp 121 1006 9423
intro 9424
dne 9425
intro 9426
intro 9427
gen 9428
gen 9429
gen 9430
mp 131 9354 9431
intro 9432
= 3013 1
spec 111 0 1006
= 3015 1
subst 9436 5 1 1006 3019
mp 9434 9435 9437
intro 9438
intro 9439
gen 9440
gen 9441
mp 116 9433 9442
intro 9443
= 3096 198
spec 105 51 1006
= 1 6
subst 9447 198 221 7844 8625
subst 7832 221 198 9448 7828
mp 9445 9446 9449
intro 9450
gen 9451
mp 108 9444 9452
intro 9453
spec 100 1 1006
mp 3 9455 6421
intro 9456
gen 9457
mp 103 9454 9458
intro 9459
= 1806 1
spec 95 0 1006
mp 9461 9462 7836
intro 9463
gen 9464
mp 98 9460 9465
intro 9466
* 1 0
= 9468 0
spec 90 0 1006
mul0 1
law 9471
mp 9469 9470 9472
intro 9473
gen 9474
mp 93 9467 9475
intro 9476
* 69 198
* 5 198
* 17 9479
= 9478 9480
imp 84 9481
all 9482
* 59 0
* 5 9468
= 9484 9485
ind 84
* 69 0
= 9488 1
= 4064 70
= 1 4060
refl 9468
law 9492
subst 9491 9468 0 9472 9493
refl 4060
law 9495
subst 9490 0 9468 9494 9496
= 1 4064
subst 9498 4060 0 4072 9496
subst 3386 4060 9485 9497 9499
mul0 59
law 9501
subst 9489 0 9485 9500 9502
mp 9486 9487 9503
* 281 6
= 9505 1
+ 82 69
* 281 5
+ 9508 281
= 9509 1
+ 83 69
* 117 69
+ 9512 281
= 9513 1
+ 59 5
* 17 9515
+ 69 17
* 117 9517
= 9518 315
* 17 6
= 1 9520
mulS 5 1
law 9522
refl 9479
law 9524
subst 9521 9479 9515 9523 9525
refl 9516
law 9527
subst 9519 9515 9479 9526 9528
= 1 9518
* 117 256
+ 9512 315
= 9531 9532
spec 1272 59 1273
spec 9533 5 9534
subst 9530 9516 9511 9535 9528
subst 9514 9516 9480 9529 9536
+ 1 281
= 9509 9538
refl 9507
law 9540
subst 9539 82 83 1006 9541
subst 9510 9511 9480 9537 9542
mulS 69 1
law 9544
subst 9506 9507 9480 9543 9545
intro 9546
gen 9547
mp 9483 9504 9548
gen 9549
gen 9550
mp 87 9477 9551
intro 9552
* 602 5
= 9554 1
* 1 18
* 5 602
= 9557 1
+ 1037 64
+ 1230 1397
= 9560 1
+ 70 64
+ 153 1397
= 9563 6056
spec 66 1 1006
spec 65 5 9565
refl 9562
law 9567
subst 9564 64 59 9566 9568
+ 1 1397
= 9560 9570
spec 65 17 9565
refl 9559
law 9573
subst 9571 1037 70 9572 9574
subst 9561 9562 77 9569 9575
* 5 118
+ 1230 59
= 9577 9578
spec 74 1 1006
spec 73 17 9580
spec 9579 5 9581
subst 9558 9559 77 9576 9582
* 602 1
* 1 602
= 9584 9585
spec 66 18 1006
spec 9586 1 9587
subst 9555 9556 77 9583 9588
gen 9589
gen 9590
gen 9591
mp 81 9553 9592
intro 9593
* 17 8648
* 17 198
+ 69 9596
= 9595 9597
imp 72 9598
all 9599
* 5 1806
+ 59 4060
= 9601 9602
ind 72
* 17 3013
= 9605 1
= 69 1
+ 59 0
+ 69 0
= 9609 256
refl 9608
law 9611
subst 9610 0 4060 9499 9612
= 1 9609
add0 59
law 9615
subst 9614 9608 59 9616 9612
subst 9607 9608 9602 9613 9617
= 9605 70
refl 9601
law 9620
subst 9619 1806 1 7836 9621
subst 9606 59 9602 9618 9622
mp 9603 9604 9623
* 117 8662
= 9625 1
* 17 9
s 18
* 117 9628
= 9629 1
+ 68 17
* 117 18
+ 9632 117
= 9633 1
+ 71 17
+ 281 153
+ 9636 117
= 9637 1
+ 70 17
+ 69 9639
+ 153 117
+ 281 9641
= 9642 282
* 117 6
= 1 9644
mulS 17 1
law 9646
refl 9596
law 9648
subst 9645 9596 9639 9647 9649
refl 9640
law 9651
subst 9643 9639 9596 9650 9652
+ 9636 1
+ 281 6056
= 9654 9655
+ 6466 1
+ 503 8
= 9657 9658
all 9659
spec 23 69 1006
spec 9660 70 9661
spec 9656 17 9662
subst 9638 9640 9597 9653 9663
= 9633 4928
refl 9631
law 9666
subst 9665 68 71 1006 9667
subst 9634 9635 9597 9664 9668
mulS 17 8
law 9670
subst 9630 9631 9597 9669 9671
= 9625 315
addS 5 1
law 9674
refl 9595
law 9676
subst 9673 8648 9 9675 9677
subst 9626 9627 9597 9672 9678
intro 9679
gen 9680
mp 9600 9624 9681
gen 9682
gen 9683
mp 75 9594 9684
intro 9685
* 198 5
= 9479 9687
imp 65 9688
all 9689
= 9468 48
ind 65
= 4060 1
= 1 681
refl 48
law 9695
subst 9694 48 0 4720 9696
subst 9693 0 48 9697 9472
mp 9691 9692 9698
= 9520 1
= 9517 1
+ 64 5
* 6 17
= 1 9703
spec 62 1 1006
spec 61 5 9705
refl 9687
law 9707
subst 9704 9687 9702 9706 9708
= 9517 42
refl 9515
law 9711
subst 9710 59 64 1006 9712
subst 9701 9702 9687 9709 9713
subst 9700 9515 9687 9714 9523
intro 9715
gen 9716
mp 9690 9699 9717
gen 9718
mp 67 9686 9719
intro 9720
* 6 198
+ 9479 198
= 9722 9723
imp 61 9724
all 9725
+ 9468 0
= 8210 9727
ind 61
= 8214 1
= 1 4061
add0 9468
law 9732
refl 9727
law 9734
subst 9731 9727 9468 9733 9735
subst 3386 9468 9727 9736 9494
subst 9730 0 9727 9737 8218
mp 9728 9729 9738
* 173 6
= 9740 1
+ 6637 173
= 9742 1
+ 60 6
+ 69 5
+ 9745 173
= 9746 1
+ 60 5
s 9748
+ 9745 17
s 9750
= 9751 1
+ 9515 1
s 9753
+ 9517 5
s 9755
= 9756 1
+ 9515 198
+ 9517 6
= 9759 8650
refl 9758
law 9761
subst 9760 9515 9479 9526 9762
= 1 9759
addS 9515 1
law 9765
subst 9764 9758 9754 9766 9762
subst 9757 9758 9723 9763 9767
= 9751 198
+ 9745 1
+ 256 5
= 9770 9771
+ 6419 1
+ 282 5
= 9773 9774
all 9775
spec 29 59 1006
spec 9776 1 9777
spec 9772 5 9778
refl 9749
law 9780
subst 9769 9748 9753 9779 9781
subst 9752 9754 9723 9768 9782
addS 60 5
law 9784
subst 9747 9749 9723 9783 9785
= 9742 8654
subst 9787 58 60 1006 8345
subst 9743 9744 9723 9786 9788
mulS 6 1
law 9790
subst 9741 8343 9723 9789 9791
intro 9792
gen 9793
mp 9726 9739 9794
gen 9795
mp 63 9721 9796
intro 9797
* 51 198
= 9799 198
imp 56 9800
all 9801
* 51 0
= 9803 0
ind 56
mul0 51
law 9806
mp 9804 9805 9807
* 51 6
= 9809 1
+ 55 51
+ 1283 51
= 9812 1
+ 55 0
s 9814
+ 1283 0
s 9816
= 9817 1
s 55
s 1283
= 9820 198
refl 9819
law 9822
subst 9821 55 1 1006 9823
= 9817 198
add0 55
law 9826
refl 9815
law 9828
subst 9825 9814 55 9827 9829
subst 9818 9819 198 9824 9830
addS 55 0
law 9832
subst 9813 9815 198 9831 9833
mulS 51 1
law 9835
subst 9810 9811 198 9834 9836
intro 9837
gen 9838
mp 9802 9808 9839
mp 57 9798 9840
intro 9841
= 6148 1
+ 9468 1
+ 4060 5
= 9845 1
= 9845 13
refl 9844
law 9848
subst 9847 9468 0 9472 9849
subst 9846 2 1 6421 9850
mulS 1 0
law 9852
subst 9843 9844 1 9851 9853
gen 9854
mp 54 9842 9855
intro 9856
* 0 198
= 9858 0
imp 49 9859
all 9860
* 0 0
= 9862 0
ind 49
mul0 0
law 9865
mp 9863 9864 9866
* 0 6
= 9868 1
+ 48 0
+ 681 0
= 9871 1
add0 48
law 9873
subst 9872 48 0 1006 9874
mulS 0 1
law 9876
subst 9869 9870 0 9875 9877
intro 9878
gen 9879
mp 9861 9867 9880
mp 50 9857 9881
intro 9882
= 118 25
imp 9884 4100
= 133 8
imp 9886 4177
all 9887
spec 40 17 1006
spec 9888 5 9889
spec 9885 1 9890
= 629 1
spec 14 5 7827
subst 9892 13 8 9893 1006
subst 5634 42 8 9894 4931
mp 36 9891 9895
intro 9896
gen 9897
gen 9898
gen 9899
mp 47 9883 9900
intro 9901
+ 17 198
= 9903 8648
imp 9904 37
imp 38 9905
all 9906
= 3013 1806
imp 9908 109
ind 38
subst 9436 1806 1 7836 1006
subst 519 3013 1 9911 5741
intro 9912
mp 9909 9910 9913
= 8714 9
inj 25 8
law 9916
+ 117 6
= 9918 1
subst 9919 8648 9 9675 1006
= 1 9918
addS 17 1
law 9922
refl 9903
law 9924
subst 9921 9903 8714 9923 9925
subst 8717 9903 9 9920 9926
mp 9915 9917 9927
mp 36 1006 9928
intro 9929
intro 9930
gen 9931
mp 9907 9914 9932
gen 9933
gen 9934
mp 41 9902 9935
intro 9936
+ 117 18
= 9938 1
+ 602 5
= 9940 1
+ 5362 1
+ 17 118
= 619 9943
spec 3062 17 3063
spec 9944 1 9945
= 9940 13
refl 19
law 9948
subst 9947 18 5362 5372 9949
subst 9941 9942 31 9946 9950
= 1 9940
+ 602 1
+ 117 25
= 9953 9954
spec 5923 5 5924
spec 9955 1 9956
subst 9952 19 20 9957 9949
subst 9939 19 31 9951 9958
gen 9959
gen 9960
gen 9961
mp 35 9937 9962
intro 9963
+ 17 13
+ 140 17
= 1 9966
spec 5923 1 5924
spec 3061 5 9968
refl 26
law 9970
subst 9967 26 9965 9969 9971
= 9938 118
refl 20
law 9974
subst 9973 8 13 7346 9975
subst 9939 9965 26 9972 9976
subst 9941 20 26 9977 9957
gen 9978
gen 9979
gen 9980
mp 30 9964 9981
intro 9982
+ 18 198
+ 17 8648
= 9984 9985
imp 21 9986
all 9987
+ 8 0
+ 5 1806
= 9989 9990
ind 21
+ 18 0
= 9993 1
= 18 25
= 1 3013
refl 1806
law 9997
subst 9996 1806 1 7836 9998
subst 9995 1 1806 9999 5743
add0 8
law 10001
subst 9994 8 9990 10000 10002
mp 9991 9992 10003
+ 602 6
= 10005 1
s 19
s 9940
= 10008 1
s 20
s 9938
= 10011 1
+ 17 9
+ 117 9628
= 10014 118
= 1 8662
subst 10016 8648 9 9675 8691
refl 10013
law 10018
subst 10015 9 8648 10017 10019
= 1 10014
addS 17 8
law 10022
subst 10021 10013 10010 10023 10019
subst 10012 10013 9985 10020 10024
= 10008 198
refl 10007
law 10027
subst 10026 19 20 1006 10028
subst 10009 10010 9985 10025 10029
addS 18 1
law 10031
subst 10006 10007 9985 10030 10032
intro 10033
gen 10034
mp 9988 10004 10035
gen 10036
gen 10037
mp 24 9983 10038
intro 10039
+ 198 5
= 8648 10041
imp 14 10042
all 10043
= 1806 2
ind 14
= 1 7380
refl 2
law 10048
subst 10047 2 1 6421 10049
subst 9434 1 2 10050 7836
mp 10045 10046 10051
= 9628 1
s 13
+ 6 17
= 1 10055
spec 11 1 1006
spec 10 5 10057
refl 10041
law 10059
subst 10056 10041 10054 10058 10060
= 9628 198
refl 9
law 10063
subst 10062 8 13 1006 10064
subst 10053 10054 10041 10061 10065
subst 8663 9 10041 10066 9675
intro 10067
gen 10068
mp 10044 10052 10069
gen 10070
mp 16 10040 10071
intro 10072
+ 6 198
s 8648
= 10074 10075
imp 10 10076
all 10077
+ 198 0
= 10079 7833
ind 10
+ 6 0
= 10082 1
subst 8603 1 1806 9999 8625
add0 198
law 10085
subst 10083 198 7833 10084 10086
mp 10080 10081 10087
+ 173 6
= 10089 1
s 7
s 8664
= 10092 1
s 9
s 9628
= 10095 198
refl 10094
law 10097
subst 10096 9 8648 10017 10098
= 10092 198
refl 10091
law 10101
subst 10100 7 9 1006 10102
subst 10093 10094 10075 10099 10103
addS 6 1
law 10105
subst 10090 10091 10075 10104 10106
intro 10107
gen 10108
mp 10078 10088 10109
gen 10110
mp 12 10073 10111
intro 10112
+ 0 198
= 10114 198
imp 3 10115
all 10116
= 4067 0
ind 3
mp 10118 10119 4069
+ 0 6
= 10121 1
s 2
s 7380
= 10124 198
refl 10123
law 10126
subst 10125 2 1 1006 10127
addS 0 1
law 10129
subst 10122 10123 198 10128 10130
intro 10131
gen 10132
mp 10117 10120 10133
mp 4 10113 10134"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 8
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 8 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) ∧ (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) → (∃ n2 : Nat, ((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))) :=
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
