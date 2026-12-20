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
s 2
s 3
= 4 0
v n0
v n1
= 6 7
imp 5 8
+ 1 6
= 10 4
bot
imp 11 12
all 13
imp 14 12
s 7
+ 16 6
= 17 4
imp 18 12
all 19
imp 20 12
* 4 6
+ 22 7
v n2
= 23 24
imp 25 12
all 26
imp 27 12
imp 28 12
imp 21 29
imp 30 12
imp 15 31
imp 32 12
imp 9 33
imp 34 12
= 6 1
imp 35 36
all 37
= 2 0
imp 39 8
= 10 2
imp 41 12
all 42
imp 43 12
= 17 2
imp 45 12
all 46
imp 47 12
* 2 6
+ 49 7
= 50 24
imp 51 12
all 52
imp 53 12
imp 54 12
imp 48 55
imp 56 12
imp 44 57
imp 58 12
imp 40 59
imp 60 12
imp 61 36
all 62
imp 38 63
all 64"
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
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 8 0
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
* 117 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 18
imp 252 89
all 253
imp 254 89
= 247 5
imp 256 89
all 257
imp 258 89
imp 255 259
imp 251 260
all 261
all 262
all 263
imp 255 251
imp 259 265
all 266
all 267
all 268
+ 17 153
+ 0 247
= 270 271
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 236
all 279
all 280
+ 17 132
v n5
* 283 5
+ 282 284
+ 17 117
* 283 1
+ 286 287
= 285 288
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
+ 132 284
+ 117 287
= 296 297
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 132 5
+ 117 310
* 132 1
+ 17 312
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
+ 17 310
+ 117 312
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 320 329
all 330
all 331
all 332
imp 304 295
all 334
all 335
all 336
all 337
imp 236 278
all 339
all 340
+ 117 17
+ 342 312
= 311 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 259
imp 259 350
imp 352 89
imp 351 353
imp 354 89
all 355
all 356
all 357
+ 286 1
= 359 5
imp 360 89
all 361
imp 362 89
imp 191 363
imp 320 364
all 365
all 366
all 367
= 7 17
imp 369 89
all 370
imp 371 89
imp 205 372
all 373
all 374
+ 5 117
= 174 376
imp 377 89
all 378
imp 379 89
imp 380 113
imp 320 381
all 382
all 383
all 384
= 174 117
imp 386 89
all 387
imp 388 89
= 7 117
imp 390 89
all 391
imp 392 89
imp 393 109
imp 389 394
imp 320 395
all 396
all 397
all 398
+ 117 284
+ 17 287
= 400 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
= 296 401
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 408 415
imp 304 416
all 417
all 418
all 419
all 420
imp 225 202
all 422
= 221 6
imp 424 89
all 425
imp 426 89
all 427
s 117
= 7 429
imp 430 89
all 431
imp 432 89
* 429 1
+ 434 5
= 435 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
+ 69 1
= 448 117
imp 449 89
imp 393 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 225 458
all 459
all 460
= 17 0
= 5 0
imp 462 463
= 221 117
imp 465 89
all 466
imp 467 89
= 7 132
imp 469 89
all 470
imp 471 89
* 117 17
+ 473 1
= 474 132
imp 475 89
imp 472 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 468 481
imp 482 89
imp 464 483
imp 484 89
imp 452 485
all 486
all 487
all 488
all 489
imp 463 196
= 221 17
imp 492 89
all 493
imp 494 89
imp 495 455
imp 496 89
imp 491 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
s 132
+ 505 1
s 283
= 506 507
imp 508 89
all 509
imp 510 89
* 505 5
+ 512 117
= 513 283
* 505 1
+ 515 17
= 516 283
imp 517 209
imp 514 518
imp 511 519
all 520
all 521
all 522
all 523
all 524
all 525
+ 429 1
= 527 283
imp 528 89
all 529
imp 530 89
* 132 117
+ 532 17
= 533 283
imp 534 89
imp 531 535
imp 536 89
= 7 283
imp 538 89
all 539
imp 540 89
+ 310 1
= 542 283
imp 543 89
imp 541 544
imp 545 89
= 117 5
= 17 1
imp 548 89
imp 547 549
imp 550 89
imp 546 551
imp 537 552
all 553
all 554
all 555
all 556
all 557
all 558
= 1 117
imp 462 560
+ 247 5
= 562 132
imp 563 89
all 564
imp 565 89
imp 566 89
imp 393 567
imp 568 89
imp 468 569
imp 570 89
imp 561 571
imp 572 89
imp 573 452
imp 485 574
imp 468 575
all 576
all 577
all 578
all 579
imp 573 449
imp 485 581
all 582
all 583
all 584
all 585
= 1 17
imp 463 587
+ 70 5
= 589 117
imp 590 89
all 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 495 596
imp 597 89
imp 588 598
imp 599 89
+ 132 247
= 270 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 600 608
all 609
all 610
all 611
+ 132 69
+ 117 70
= 613 614
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 463 560
= 589 132
imp 623 89
all 624
imp 625 89
imp 626 89
imp 372 627
imp 628 89
imp 495 629
imp 630 89
imp 622 631
imp 632 89
imp 633 587
all 634
imp 191 635
imp 621 636
all 637
all 638
all 639
= 312 117
imp 641 89
all 642
imp 643 89
imp 320 408
imp 644 645
all 646
all 647
all 648
all 649
imp 452 573
all 651
all 652
all 653
all 654
imp 600 89
all 656
imp 657 89
all 658
all 659
s 51
+ 661 1
= 662 661
imp 663 89
all 664
imp 665 89
* 661 5
+ 17 667
* 661 1
+ 51 669
= 668 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
+ 117 69
+ 51 70
= 678 679
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
= 662 5
imp 687 89
all 688
imp 689 89
= 1 51
imp 600 691
all 692
imp 690 693
imp 686 694
hyp
spec 639 1 696
spec 638 51 697
spec 695 661 698
+ 51 667
= 700 670
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
+ 117 667
= 708 670
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
+ 17 669
= 700 716
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
= 708 716
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 723 730
imp 715 731
+ 132 667
+ 117 669
= 733 734
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
= 733 716
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 730 748
imp 741 749
all 750
all 751
spec 420 661 696
spec 752 1 753
spec 751 51 754
spec 732 51 755
s 661
s 757
* 758 5
+ 17 759
* 758 1
+ 51 761
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
= 669 758
imp 770 89
all 771
imp 772 89
+ 117 759
+ 17 761
= 774 775
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 730
imp 773 783
all 784
= 669 117
imp 786 89
all 787
imp 788 89
imp 320 730
imp 789 790
all 791
all 792
spec 649 661 696
spec 793 758 794
spec 785 1 795
spec 784 51 796
* 661 661
= 798 758
spec 771 661 696
= 798 1
+ 51 51
+ 51 802
+ 51 803
= 1 758
= 758 1
+ 803 51
= 807 1
+ 802 51
+ 51 809
= 810 221
+ 802 1
+ 51 221
= 812 813
+ 51 5
+ 815 1
+ 51 8
= 816 817
all 818
spec 23 51 696
spec 819 51 820
spec 814 51 821
refl 810
law 823
subst 811 809 803 822 824
+ 803 1
+ 51 812
= 826 827
spec 819 802 820
spec 828 51 829
subst 808 810 804 825 830
s 803
= 1 807
+ 803 0
s 834
= 835 198
add0 803
law 837
refl 835
law 839
subst 836 834 803 838 840
addS 803 0
law 842
subst 808 835 832 841 843
refl 807
law 845
subst 833 807 832 844 846
= 758 198
= 757 1
s 802
= 1 809
= 809 1
+ 802 0
s 853
= 854 198
add0 802
law 856
refl 854
law 858
subst 855 853 802 857 859
addS 802 0
law 861
subst 852 854 850 860 862
refl 809
law 864
subst 851 809 850 863 865
= 757 198
= 1 802
= 802 1
+ 51 0
s 870
= 871 198
add0 51
law 873
refl 871
law 875
subst 872 870 51 874 876
addS 51 0
law 878
subst 869 871 661 877 879
refl 802
law 881
subst 868 802 661 880 882
refl 757
law 884
subst 867 661 802 883 885
subst 849 850 809 866 886
subst 849 809 803 822 887
refl 758
law 889
subst 848 757 803 888 890
subst 806 832 807 847 891
subst 806 807 804 831 892
subst 805 758 804 893 890
* 802 802
= 895 1
+ 802 802
spec 814 802 821
* 51 802
+ 899 899
= 900 1
+ 802 899
= 902 812
= 899 1
* 51 51
+ 905 905
= 906 1
+ 51 905
= 908 221
spec 56 51 696
refl 908
law 911
subst 909 905 51 910 912
+ 1 905
= 906 914
refl 906
law 916
subst 915 905 51 910 917
subst 907 908 802 913 918
* 51 221
+ 905 55
= 920 921
* 51 8
* 51 5
+ 924 55
= 923 925
all 926
spec 74 51 696
spec 927 51 928
spec 922 51 929
subst 904 906 802 919 930
refl 902
law 932
subst 903 899 802 931 933
+ 1 899
= 900 935
refl 900
law 937
subst 936 899 802 931 938
subst 901 902 897 934 939
* 802 1
+ 55 55
= 941 942
* 815 1
+ 55 59
= 944 945
all 946
spec 80 51 696
spec 947 51 948
spec 943 802 949
subst 896 900 897 940 950
subst 896 897 804 898 951
* 802 661
= 953 941
refl 953
law 955
subst 954 661 802 883 956
* 1 661
= 798 958
refl 798
law 960
subst 959 661 802 883 961
subst 801 953 895 957 962
subst 801 895 804 952 963
subst 801 804 758 894 964
mp 799 800 965
intro 966
mp 773 797 967
= 758 0
= 1 5
imp 969 970
= 221 758
imp 972 89
all 973
imp 974 89
= 7 758
imp 976 89
all 977
imp 978 89
+ 761 5
= 980 17
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 975 987
imp 988 89
imp 971 989
imp 990 89
imp 991 89
all 992
spec 659 1 696
spec 658 758 994
= 774 762
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
+ 132 759
= 1003 775
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 969 587
= 980 117
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 979 1016
imp 1017 89
imp 975 1018
imp 1019 89
imp 1011 1020
imp 1021 89
imp 1022 691
spec 1023 1 696
mp 991 1024 696
+ 117 761
= 760 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 782 1033
all 1034
spec 332 758 696
spec 1035 1 1036
spec 1034 5 1037
+ 132 761
= 760 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1022 1046
+ 283 247
= 270 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 633 1055
all 1056
spec 611 5 696
spec 1057 758 1058
spec 1047 1 1059
mp 991 1060 696
mp 1033 1038 1061
subst 1010 1 51 1025 1062
mp 1002 696 1063
intro 1064
gen 1065
mp 993 995 1066
intro 1067
dne 1068
mp 769 968 1069
mp 677 756 1070
* 661 0
+ 51 1072
= 1073 670
imp 1074 89
all 1075
imp 1076 89
spec 705 0 696
= 1073 1073
spec 1075 0 696
refl 1073
law 1081
mp 1079 1080 1082
intro 1083
mp 1077 1078 1084
intro 1085
mp 707 1071 1086
mp 677 699 1087
+ 661 0
= 1089 661
spec 664 0 696
= 1089 1
= 1 661
refl 661
law 1094
subst 1093 661 802 883 1095
+ 1 0
= 1089 1097
refl 1089
law 1099
subst 1098 661 802 883 1100
subst 1092 853 802 857 1101
subst 1092 802 661 1096 1102
mp 1090 1091 1103
intro 1104
mp 666 1088 1105
intro 1106
gen 1107
intro 1108
= 448 132
imp 1110 89
imp 393 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 225 1119
spec 460 5 696
spec 1120 1 1121
= 0 1
imp 1123 89
imp 1124 225
imp 102 1125
spec 215 0 696
spec 1126 1 1127
spec 102 1 696
mp 102 1128 1129
refl 0
law 1131
subst 196 0 1 696 1132
mp 196 696 1133
intro 1134
mp 1124 1130 1135
mp 225 1122 1136
imp 573 89
all 1138
imp 1139 89
= 117 0
= 1 132
imp 1141 1142
= 221 132
imp 1144 89
all 1145
imp 1146 89
+ 312 5
= 1148 283
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 472 1153
imp 1154 89
imp 1147 1155
imp 1156 89
imp 1143 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
spec 1160 1 696
imp 478 1159
= 132 0
= 1 283
imp 1165 1166
= 221 283
imp 1168 89
all 1169
imp 1170 89
+ 287 5
v n6
= 1172 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 541 1178
imp 1179 89
imp 1171 1180
imp 1181 89
imp 1167 1182
imp 1183 89
imp 546 1184
all 1185
= 448 1173
imp 1187 89
imp 393 1188
imp 1189 89
= 1 1173
imp 462 1191
v n7
= 562 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 393 1198
imp 1199 89
imp 468 1200
imp 1201 89
imp 1192 1202
imp 1203 89
imp 1190 1204
all 1205
all 1206
spec 654 117 696
spec 1207 17 1208
spec 1186 5 1209
spec 1164 1 1210
mp 452 1211 696
mp 573 1163 1212
intro 1213
mp 1162 696 1214
intro 1215
gen 1216
mp 454 696 1217
intro 1218
dne 1219
mp 1140 696 1220
intro 1221
gen 1222
mp 457 1137 1223
intro 1224
dne 1225
mp 658 696 1226
intro 1227
= 5 5
imp 196 1229
+ 59 17
= 1231 17
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 191 1236
imp 1237 89
imp 225 1238
imp 1239 89
imp 1230 1240
imp 1241 89
spec 656 5 696
refl 5
law 1244
intro 1245
mp 1230 696 1246
imp 225 1124
spec 194 0 696
spec 1248 1 1249
mp 225 1250 696
refl 1
law 1252
subst 970 1 0 696 1253
mp 1123 1251 1254
intro 1255
dne 1256
intro 1257
mp 1239 1247 1258
intro 1259
mp 1242 1243 1260
intro 1261
mp 658 696 1262
intro 1263
mp 197 1228 1264
intro 1265
dne 1266
gen 1267
gen 1268
mp 660 1109 1269
intro 1270
= 0 17
spec 1248 17 1249
= 221 173
imp 1274 89
all 1275
imp 1276 89
imp 191 225
imp 1277 1278
imp 113 225
imp 495 1280
all 1281
spec 130 51 696
spec 1282 198 1283
spec 1279 17 1284
imp 102 427
spec 180 0 696
spec 1286 1 1287
mp 102 1288 1129
mp 427 1285 1289
mp 393 696 696
intro 1291
intro 1292
mp 451 696 1293
intro 1294
dne 1295
mp 393 1290 1296
mp 468 1273 1297
refl 17
law 1299
subst 560 17 0 696 1300
mp 1272 1298 1301
intro 1302
dne 1303
intro 1304
mp 561 696 1305
mp 393 696 1296
spec 564 5 696
mp 449 696 696
intro 1309
intro 1310
mp 451 696 1311
intro 1312
dne 1313
mp 449 1308 1314
intro 1315
mp 566 1307 1316
intro 1317
intro 1318
mp 570 1306 1319
intro 1320
intro 1321
gen 1322
gen 1323
gen 1324
gen 1325
mp 655 1271 1326
intro 1327
* 1173 5
+ 132 1329
* 1173 1
+ 117 1331
= 1330 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
* 1193 5
+ 283 1340
* 1193 1
+ 132 1342
= 1341 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
v n8
* 1351 5
+ 1173 1352
* 1351 1
+ 283 1354
= 1353 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
* 1193 473
+ 283 1363
= 1364 1343
imp 1365 89
all 1366
imp 1367 89
spec 1360 69 696
* 1173 69
+ 132 1370
* 1173 70
+ 117 1372
= 1371 1373
spec 1366 70 696
= 1364 1
* 1173 17
* 1377 5
+ 132 1378
* 1193 117
* 1380 17
+ 283 1381
= 1382 1
+ 283 1377
= 1384 1
= 1330 1
* 1377 1
+ 117 1387
* 1380 5
+ 132 1389
= 1390 1
* 17 1173
* 1 1392
+ 1393 117
* 1193 153
+ 132 1395
= 1 1396
= 1396 1
+ 117 1393
+ 1 132
= 133 1400
spec 15 117 696
spec 1401 1393 1402
= 1396 133
= 1395 1
* 1 17
* 1173 1406
* 5 117
* 1193 1408
= 1409 1
* 1 1377
* 5 1380
= 1412 59
* 1 1193
= 1342 1414
spec 66 1173 696
spec 1415 17 1416
refl 1411
law 1418
subst 1413 1377 1392 1417 1419
* 1 1173
* 1421 17
* 5 1193
* 1423 1
* 5 1342
= 1424 1425
spec 86 1 696
spec 85 1173 1427
spec 1426 17 1428
* 1331 17
* 1340 117
* 1 117
= 1431 1432
spec 1415 1 1416
refl 1430
law 1435
subst 1433 1331 1421 1434 1436
= 1 1431
* 1340 1
* 1193 59
= 1439 1440
* 1352 1
* 1351 59
= 1442 1443
all 1444
spec 86 1173 696
spec 1445 1 1446
spec 1441 17 1447
subst 1438 1430 1407 1448 1436
subst 1410 1430 1422 1437 1449
subst 1410 1422 1411 1429 1450
subst 1410 1411 1393 1420 1451
= 1395 1342
= 247 1432
spec 66 17 696
spec 1454 1 1455
refl 1372
law 1457
subst 1453 70 1406 1456 1458
subst 1405 1407 1393 1452 1459
refl 1373
law 1461
subst 1404 1372 1393 1460 1462
subst 1398 1399 1394 1403 1463
subst 1397 1373 1394 1464 1462
= 1390 133
= 1389 1
* 1392 1
* 117 1193
* 1469 5
= 1470 1
* 17 1421
* 117 1423
= 1473 1
* 1406 1173
* 1408 1
* 5 247
= 1476 1477
spec 85 17 1427
spec 1478 1173 1479
* 70 1173
* 153 1193
= 1482 1414
refl 1481
law 1484
subst 1483 70 1406 1456 1485
= 1 1482
* 153 1
* 117 59
= 1488 1489
* 310 1
* 132 59
= 1491 1492
all 1493
spec 86 17 696
spec 1494 1 1495
spec 1490 1173 1496
subst 1487 1481 1472 1497 1485
subst 1474 1481 1475 1486 1498
subst 1474 1475 1393 1480 1499
* 17 1331
* 117 1340
= 1502 247
refl 1501
law 1504
subst 1503 1331 1421 1434 1505
* 1469 1
* 117 1342
= 1507 1508
spec 1494 1173 1495
spec 1509 1 1510
subst 1471 1501 1472 1506 1511
subst 1471 1472 1393 1500 1512
= 1389 64
refl 1387
law 1515
subst 1514 1377 1392 1417 1516
subst 1467 1468 1393 1513 1517
refl 1388
law 1519
subst 1466 1387 1393 1518 1520
subst 1391 1399 1394 1403 1521
subst 1391 1394 1373 1465 1522
+ 132 64
= 1330 1524
= 1 1380
refl 1377
law 1527
subst 1526 1377 283 696 1528
refl 297
law 1530
subst 1525 283 1377 1529 1531
subst 1386 1388 1373 1523 1532
subst 1385 297 1373 1533 696
+ 283 1406
= 1382 1535
refl 1379
law 1537
subst 1536 1377 283 696 1538
subst 1383 296 1373 1534 1539
* 5 1392
+ 1541 132
= 1 1382
+ 132 1541
+ 283 1
+ 1 283
= 1545 1546
spec 15 132 696
spec 1547 1541 1548
= 1382 1545
= 1381 1
* 1392 5
* 1469 17
= 1553 1
* 5 1173
* 17 1555
* 17 1193
* 117 1557
= 1558 1
* 5 17
* 1560 1173
* 17 117
* 1562 1
* 17 247
= 1563 1564
all 1490
spec 86 5 696
spec 1566 17 1567
spec 1565 1173 1568
* 69 1173
* 473 1193
= 1571 1414
spec 1454 5 1455
refl 1570
law 1574
subst 1572 69 1560 1573 1575
= 1 1571
* 473 1
* 117 70
= 1578 1579
spec 1494 5 1495
spec 1580 1173 1581
subst 1577 1570 1556 1582 1575
subst 1559 1570 1561 1576 1583
subst 1559 1561 1541 1569 1584
* 17 1329
* 1193 17
* 117 1587
= 1588 247
spec 1415 5 1416
refl 1586
law 1591
subst 1589 1329 1555 1590 1592
spec 1509 5 1510
subst 1554 1586 1556 1593 1594
subst 1554 1556 1541 1585 1595
= 1381 1406
refl 1378
law 1598
subst 1597 1377 1392 1417 1599
subst 1551 1552 1541 1596 1600
subst 1550 1378 1541 1601 1538
subst 1383 1544 1542 1549 1602
subst 1543 1379 1542 1603 1538
= 1364 1545
= 1363 1
* 1173 1560
* 1193 1562
= 1608 1
* 5 1377
* 17 1380
= 1611 70
refl 1610
law 1613
subst 1612 1377 1392 1417 1614
* 1555 17
* 1557 1
* 17 1342
= 1617 1618
spec 1566 1173 1567
spec 1619 17 1620
* 1329 17
* 1587 117
= 1623 1432
refl 1622
law 1625
subst 1624 1329 1555 1590 1626
= 1 1623
* 1587 1
* 1193 70
= 1629 1630
spec 1445 5 1446
spec 1631 17 1632
subst 1628 1622 1607 1633 1626
subst 1609 1622 1616 1627 1634
subst 1609 1616 1610 1621 1635
subst 1609 1610 1541 1615 1636
= 1363 1342
refl 1370
law 1639
subst 1638 69 1560 1573 1640
subst 1606 1607 1541 1637 1641
refl 1371
law 1643
subst 1605 1370 1541 1642 1644
subst 1376 1544 1542 1549 1645
subst 1376 1542 1379 1604 1646
subst 1376 1379 1373 1540 1647
mp 1374 1375 1648
intro 1649
mp 1368 1369 1650
intro 1651
mp 1362 696 1652
intro 1653
gen 1654
mp 300 696 1655
intro 1656
dne 1657
mp 1350 696 1658
intro 1659
gen 1660
mp 303 696 1661
intro 1662
dne 1663
mp 1339 696 1664
intro 1665
gen 1666
mp 643 696 1667
intro 1668
dne 1669
intro 1670
intro 1671
gen 1672
gen 1673
gen 1674
gen 1675
mp 650 1328 1676
intro 1677
= 527 17
imp 1679 89
all 1680
imp 1681 89
= 174 132
imp 1683 89
all 1684
imp 1685 89
imp 472 109
imp 1686 1687
imp 408 1688
all 1689
spec 398 5 696
spec 1690 1 1691
spec 396 17 1692
+ 283 153
= 1694 601
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
+ 1173 312
= 311 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
+ 1173 310
= 1710 313
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 320
imp 1709 1718
+ 117 1329
+ 17 1331
= 1720 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 1330 1721
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1728 1735
imp 1339 1736
all 1737
all 1738
spec 420 5 696
spec 1739 1 1740
spec 418 117 1741
spec 1719 17 1742
imp 462 1142
= 562 283
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 393 1749
imp 1750 89
imp 468 1751
imp 1752 89
imp 1744 1753
imp 1754 89
= 321 1702
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1755 1762
imp 463 1166
= 589 1173
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 372 1769
imp 1770 89
imp 495 1771
imp 1772 89
imp 1764 1773
imp 1774 89
+ 1193 247
= 270 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1775 1783
all 1784
spec 611 117 696
spec 1785 5 1786
spec 1763 1 1787
mp 633 1788 696
mp 1055 1743 1789
mp 1701 1790 696
mp 608 1693 1791
mp 630 696 696
intro 1793
intro 1794
mp 632 696 1795
intro 1796
dne 1797
= 221 429
imp 1799 89
all 1800
imp 1801 89
= 221 505
imp 1803 89
all 1804
imp 1805 89
= 506 5
imp 1807 89
all 1808
imp 1809 89
imp 1810 225
imp 1806 1811
spec 1282 173 1283
spec 1812 5 1813
= 2 117
imp 1815 89
all 1816
imp 1817 89
spec 1286 17 1287
spec 102 17 696
mp 1818 1819 1820
mp 1802 1814 1821
mp 1682 1822 696
mp 495 1798 1823
mp 372 696 696
intro 1825
intro 1826
mp 628 1824 1827
intro 1828
dne 1829
mp 372 1792 1830
mp 1682 1831 696
intro 1832
gen 1833
intro 1834
intro 1835
gen 1836
gen 1837
gen 1838
mp 640 1678 1839
intro 1840
imp 462 196
+ 153 1
= 1843 132
imp 1844 89
imp 472 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 468 1850
imp 1851 89
imp 1842 1852
imp 1853 89
imp 1854 89
all 1855
= 448 283
imp 1857 89
imp 393 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 495 1863
imp 1864 89
imp 491 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
spec 503 17 696
spec 1870 5 1871
+ 283 312
= 311 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
spec 1878 1 696
+ 5 70
* 17 0
+ 117 1883
= 1882 1884
spec 603 0 696
= 270 1
+ 153 17
= 1888 1
* 117 0
+ 132 1890
= 1 1891
= 1891 1
+ 117 0
add0 117
law 1895
= 1891 133
mul0 17
law 1898
refl 1884
law 1900
subst 1897 1883 0 1899 1901
subst 1893 1894 117 1896 1902
subst 1892 1884 117 1903 1901
= 5 117
imp 462 1905
+ 247 17
= 1907 132
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 389 1912
imp 1913 89
imp 468 1914
imp 1915 89
imp 1906 1916
imp 1917 89
imp 1141 463
= 152 283
imp 1920 89
imp 541 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1147 1926
imp 1927 89
imp 1919 1928
imp 1929 89
imp 1159 1844
imp 1930 1931
imp 1165 463
= 7 1173
imp 1934 89
all 1935
imp 1936 89
* 283 17
+ 1938 1
= 1939 1173
imp 1940 89
imp 1937 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1171 1946
imp 1947 89
imp 1933 1948
imp 1949 89
imp 1184 543
imp 1950 1951
all 1952
= 474 1193
imp 1954 89
imp 472 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 468 1960
imp 1961 89
imp 464 1962
imp 1963 89
imp 1204 1187
imp 1964 1965
all 1966
all 1967
spec 585 117 696
spec 1968 17 1969
spec 1953 1 1970
spec 1932 5 1971
mp 1854 1972 696
mp 1918 1973 696
subst 1889 117 1884 1904 1974
+ 1406 5
= 1 1888
= 1888 42
refl 589
law 1979
subst 1978 70 1406 1456 1980
subst 1977 589 1976 1981 1980
+ 5 1406
= 25 42
spec 15 5 696
spec 1984 1406 1985
= 270 25
refl 1882
law 1988
subst 1987 70 1406 1456 1989
subst 1887 1983 1976 1986 1990
subst 1887 1976 589 1982 1991
subst 1887 589 1884 1975 1992
mp 1885 1886 1993
intro 1994
mp 605 1881 1995
intro 1996
mp 1880 696 1997
intro 1998
gen 1999
mp 1856 1872 2000
intro 2001
dne 2002
intro 2003
gen 2004
gen 2005
gen 2006
mp 612 1841 2007
intro 2008
imp 462 89
imp 1141 462
+ 532 1
= 2012 283
imp 2013 89
imp 541 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 1147 2019
imp 2020 89
imp 2011 2021
imp 2022 89
imp 1159 478
imp 2023 2024
imp 1147 2025
imp 1184 546
imp 1950 2027
imp 1171 2028
all 2029
imp 1204 1190
imp 1964 2031
imp 468 2032
all 2033
all 2034
spec 579 117 696
spec 2035 17 2036
spec 2030 5 2037
spec 2026 1 2038
imp 1272 89
spec 1126 17 1127
mp 1818 2041 1820
subst 196 0 17 696 1132
mp 462 696 2043
intro 2044
mp 2040 2042 2045
mp 468 2039 2046
mp 485 2047 696
mp 573 2048 696
mp 451 2049 1311
intro 2050
dne 2051
mp 449 696 2052
intro 2053
+ 473 5
= 2055 1
mp 561 696 696
intro 2057
intro 2058
mp 572 696 2059
intro 2060
dne 2061
mp 462 2062 696
spec 3 1 696
= 2055 13
= 473 1
* 0 5
spec 49 5 696
= 473 1406
refl 69
law 2070
subst 2069 17 0 696 2071
subst 2066 2067 0 2068 2072
refl 448
law 2074
subst 2065 69 0 2073 2075
subst 2056 2 1 2064 2076
subst 2056 1 117 2063 2077
mp 449 696 2078
intro 2079
mp 2010 2054 2080
intro 2081
dne 2082
intro 2083
intro 2084
gen 2085
gen 2086
gen 2087
gen 2088
mp 586 2009 2089
intro 2090
mp 482 696 696
intro 2092
intro 2093
mp 484 696 2094
intro 2095
dne 2096
mp 468 2097 696
= 2055 132
imp 2099 89
imp 1686 2100
imp 2101 89
+ 312 17
= 2103 283
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 1686 2108
imp 2109 89
imp 531 2105
imp 2111 89
* 283 132
+ 2113 1
= 2114 1173
imp 2115 89
imp 1937 2116
imp 2117 89
= 117 1
= 5 17
imp 2120 89
imp 2119 2121
= 174 283
imp 2123 89
all 2124
imp 2125 89
+ 532 5
= 2127 283
imp 2128 89
imp 2126 2129
imp 2130 89
= 527 1173
imp 2132 89
all 2133
imp 2134 89
+ 2113 17
= 2136 1173
imp 2137 89
imp 2135 2138
imp 2139 89
+ 284 1
= 2141 1173
imp 2142 89
imp 1937 2143
imp 2144 89
= 132 5
imp 2146 549
imp 2147 89
imp 2145 2148
imp 2140 2149
= 506 1193
imp 2151 89
all 2152
imp 2153 89
* 1173 283
+ 2155 117
= 2156 1193
imp 2157 89
imp 2154 2158
imp 2159 89
= 7 1193
imp 2161 89
all 2162
imp 2163 89
+ 1329 1
= 2165 1193
imp 2166 89
imp 2164 2167
imp 2168 89
= 283 5
imp 2119 89
imp 2170 2171
imp 2172 89
imp 2169 2173
imp 2160 2174
all 2175
= 527 1351
imp 2177 89
all 2178
imp 2179 89
* 1193 1173
+ 2181 17
= 2182 1351
imp 2183 89
imp 2180 2184
imp 2185 89
= 7 1351
imp 2187 89
all 2188
imp 2189 89
+ 1340 1
= 2191 1351
imp 2192 89
imp 2190 2193
imp 2194 89
= 1173 5
imp 2196 549
imp 2197 89
imp 2195 2198
imp 2186 2199
all 2200
all 2201
v n9
= 527 2203
imp 2204 89
all 2205
imp 2206 89
* 1351 117
+ 2208 17
= 2209 2203
imp 2210 89
imp 2207 2211
imp 2212 89
= 7 2203
imp 2214 89
all 2215
imp 2216 89
+ 1352 1
= 2218 2203
imp 2219 89
imp 2217 2220
imp 2221 89
imp 2222 551
imp 2213 2223
all 2224
all 2225
all 2226
v n10
= 533 2228
imp 2229 89
imp 531 2230
imp 2231 89
= 542 2228
imp 2233 89
imp 541 2234
imp 2235 89
imp 2236 551
imp 2232 2237
all 2238
all 2239
all 2240
all 2241
spec 558 283 696
spec 2242 132 2243
spec 2227 117 2244
spec 2202 5 2245
spec 2176 1 2246
spec 2150 17 2247
mp 2131 2248 696
mp 2112 2249 696
mp 2120 696 696
intro 2251
intro 2252
mp 2122 2250 2253
intro 2254
dne 2255
subst 2118 5 17 2256 696
intro 2257
mp 531 696 696
mp 2104 2259 696
intro 2260
mp 2112 2258 2261
mp 537 696 2262
intro 2263
gen 2264
mp 2106 696 2265
intro 2266
dne 2267
intro 2268
mp 2107 696 696
intro 2270
intro 2271
mp 2109 696 2272
intro 2273
dne 2274
mp 2107 2269 2275
intro 2276
mp 1686 696 696
intro 2278
intro 2279
mp 2109 696 2280
intro 2281
dne 2282
mp 1686 2277 2283
intro 2284
= 5 132
imp 1141 2286
imp 1147 2110
imp 2288 89
imp 2287 2289
mp 2288 696 696
intro 2291
intro 2292
mp 2290 696 2293
intro 2294
dne 2295
mp 1147 2296 696
mp 2110 2285 2297
intro 2298
mp 475 696 696
intro 2300
intro 2301
mp 477 696 2302
intro 2303
dne 2304
mp 475 2299 2305
intro 2306
mp 472 696 696
intro 2308
intro 2309
mp 477 696 2310
intro 2311
dne 2312
mp 472 2307 2313
intro 2314
mp 478 2315 696
mp 2102 696 2316
intro 2317
gen 2318
mp 480 2098 2319
intro 2320
dne 2321
intro 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
mp 580 2091 2329
intro 2330
= 283 198
imp 2332 89
all 2333
spec 422 132 696
spec 1812 132 1813
mp 1802 2336 1821
intro 2259
intro 2338
mp 536 696 2339
intro 2340
dne 2341
mp 531 2337 2342
mp 1171 2335 2343
= 132 17
imp 547 89
imp 2345 2346
imp 2347 89
= 506 6
imp 2349 89
all 2350
imp 2351 89
* 198 132
+ 2353 117
= 2354 1173
imp 2355 89
imp 2352 2356
imp 2357 89
* 198 17
+ 2359 5
= 2360 1173
imp 2361 89
imp 178 2362
imp 2363 89
= 118 283
imp 2365 89
all 2366
imp 2367 89
= 1545 117
imp 2369 89
all 2370
imp 2371 89
+ 1173 1
= 2373 5
imp 2374 89
all 2375
imp 2376 89
= 8 1173
imp 2378 89
all 2379
imp 2380 89
= 283 1
imp 2381 2382
imp 2377 2383
spec 219 132 696
spec 2384 17 2385
= 527 173
imp 2387 89
all 2388
imp 2389 89
* 6 117
+ 2391 17
= 2392 1193
+ 58 132
= 2394 1193
= 8 132
imp 2396 89
all 2397
imp 2398 89
imp 2395 2399
imp 2393 2400
imp 2390 2401
= 506 429
imp 2403 89
all 2404
imp 2405 89
* 173 5
+ 2407 117
= 2408 1351
* 173 1
+ 2410 283
= 2411 1351
imp 2412 209
imp 2409 2413
imp 2406 2414
all 2415
+ 507 1
= 2417 505
imp 2418 89
all 2419
imp 2420 89
* 429 5
+ 2422 132
= 2423 2203
+ 434 17
= 2425 2203
imp 2426 209
imp 2424 2427
imp 2421 2428
all 2429
all 2430
= 513 2228
= 516 2228
imp 2433 209
imp 2432 2434
imp 511 2435
all 2436
all 2437
all 2438
v n11
= 513 2440
= 516 2440
imp 2442 209
imp 2441 2443
imp 511 2444
all 2445
all 2446
all 2447
all 2448
spec 525 1173 696
spec 2449 1 2450
spec 2439 5 2451
spec 2431 117 2452
spec 2416 17 2453
spec 2402 132 2454
mp 178 2455 696
mp 2361 2456 696
mp 2355 2457 696
mp 2372 2386 2458
= 2417 173
imp 2460 89
all 2461
imp 2462 89
* 6 283
+ 2464 132
= 2465 1193
+ 58 17
= 2467 1193
imp 2468 2381
imp 2466 2469
imp 2463 2470
s 1173
+ 2472 1
= 2473 429
imp 2474 89
all 2475
imp 2476 89
+ 2407 283
= 2478 1351
+ 2410 117
= 2480 1351
imp 2481 209
imp 2479 2482
imp 2477 2483
all 2484
s 1193
+ 2486 1
= 2487 505
imp 2488 89
all 2489
imp 2490 89
+ 2422 1173
= 2492 2203
imp 2493 2427
imp 2491 2494
all 2495
all 2496
spec 2439 117 2451
spec 2497 5 2498
spec 2485 132 2499
spec 2471 17 2500
mp 2352 2501 696
mp 2355 2502 696
mp 2361 2503 696
mp 2368 2459 2504
mp 2345 696 2505
+ 2353 5
= 2354 2507
= 1400 42
imp 2509 2345
= 1546 13
imp 2511 2170
all 2512
spec 46 117 696
spec 2513 5 2514
spec 2510 2353 2515
= 2465 1
= 1193 1
= 2392 2467
refl 132
law 2520
subst 1166 132 17 2505 2521
refl 2360
law 2523
subst 2519 17 132 2522 2524
= 1 2392
subst 2526 2360 1173 696 2524
subst 2518 2360 2507 2525 2527
subst 2517 1173 2507 2528 696
mp 2508 2516 2529
mp 547 2506 2530
intro 2531
intro 2532
mp 2361 696 696
intro 2534
intro 2535
mp 2363 696 2536
intro 2537
dne 2538
mp 2361 2533 2539
intro 2540
mp 178 696 696
intro 2542
intro 2543
mp 2363 696 2544
intro 2545
dne 2546
mp 178 2541 2547
intro 2548
= 527 5
imp 2550 89
all 2551
imp 2552 89
+ 1432 17
= 2554 1193
imp 2555 89
imp 2553 2556
imp 2557 89
subst 2558 283 198 696 696
mp 2364 2549 2559
intro 2560
mp 2355 696 696
intro 2562
intro 2563
mp 2357 696 2564
intro 2565
dne 2566
mp 2355 2561 2567
intro 2568
mp 2352 696 696
intro 2570
intro 2571
mp 2357 696 2572
intro 2573
dne 2574
mp 2352 2569 2575
intro 2576
= 2417 5
imp 2578 89
all 2579
imp 2580 89
* 1 283
+ 2582 132
= 2583 1193
imp 2584 89
imp 2581 2585
imp 2586 89
subst 2587 283 198 696 696
mp 2358 2577 2588
mp 2348 696 2589
intro 2590
gen 2591
mp 2334 2344 2592
intro 2593
dne 2594
intro 2595
intro 2596
gen 2597
gen 2598
gen 2599
gen 2600
gen 2601
gen 2602
mp 559 2331 2603
intro 2604
* 507 17
+ 2606 132
s 2607
+ 2608 1
= 2609 2607
imp 2610 89
all 2611
imp 2612 89
spec 186 513 696
* 507 5
+ 2615 117
+ 2616 1
= 2617 2607
imp 2618 89
all 2619
imp 2620 89
= 2609 2616
imp 2622 89
all 2623
imp 2624 89
* 2472 117
+ 2626 283
s 2627
+ 2628 1
* 2472 17
+ 2630 132
= 2629 2631
imp 2632 89
all 2633
imp 2634 89
+ 2631 1
= 2636 5
imp 2637 89
all 2638
imp 2639 89
= 2629 5
imp 2641 89
all 2642
imp 2643 89
imp 2640 2644
imp 2635 2645
* 2486 132
+ 2647 1173
s 2648
+ 2649 1
= 2650 17
imp 2651 89
all 2652
imp 2653 89
= 2650 5
imp 2655 89
all 2656
imp 2657 89
imp 113 2658
imp 2654 2659
all 2660
s 513
spec 130 2662 696
spec 2661 516 2663
spec 2646 513 2664
+ 2606 507
+ 2666 1
= 2667 2616
imp 2668 89
all 2669
imp 2670 89
= 2609 2666
imp 2672 89
all 2673
imp 2674 89
+ 2626 2472
= 2629 2676
imp 2677 89
all 2678
imp 2679 89
+ 2676 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2685 2644
imp 2680 2686
+ 512 505
spec 2661 2688 2663
spec 2687 516 2689
+ 2606 505
+ 2691 1
= 2692 2666
imp 2693 89
all 2694
imp 2695 89
= 2609 2691
imp 2697 89
all 2698
imp 2699 89
+ 2626 507
= 2629 2701
imp 2702 89
all 2703
imp 2704 89
+ 2701 1
= 2706 5
imp 2707 89
all 2708
imp 2709 89
imp 2710 2644
imp 2705 2711
+ 512 429
spec 2661 2713 2663
spec 2712 2688 2714
= 2662 2713
= 2608 1
imp 2717 2644
spec 115 2662 696
spec 2718 2713 2719
= 1 2691
addS 512 117
law 2722
refl 2713
law 2724
subst 2721 2713 2662 2723 2725
mp 2716 2720 2726
mp 2700 2715 2727
+ 2606 1
= 2729 2606
imp 2730 89
all 2731
imp 2732 89
+ 2626 1
= 2734 2626
imp 2735 89
all 2736
imp 2737 89
+ 2626 5
= 2706 2739
imp 2740 89
all 2741
imp 2742 89
imp 2581 2743
imp 2738 2744
+ 2647 1
= 2746 2647
imp 2747 89
all 2748
imp 2749 89
+ 2647 17
+ 2751 1
+ 2647 5
= 2752 2753
imp 2754 89
all 2755
imp 2756 89
imp 113 2757
imp 2750 2758
all 2759
s 1351
* 2761 283
+ 2762 1
= 2763 117
imp 2764 89
all 2765
imp 2766 89
+ 2762 17
+ 2768 1
= 2769 140
imp 2770 89
all 2771
imp 2772 89
imp 113 2773
imp 2767 2774
all 2775
all 2776
spec 149 512 696
spec 2777 512 2778
spec 2760 429 2779
spec 2745 505 2780
spec 97 512 696
mp 2733 2781 2782
mp 511 2783 696
mp 2696 2728 2784
mp 2675 2690 2785
+ 2615 1
= 2787 2616
imp 2788 89
all 2789
imp 2790 89
= 2667 2615
imp 2792 89
all 2793
imp 2794 89
= 2681 2630
imp 2796 89
all 2797
imp 2798 89
+ 2630 1
= 2800 5
imp 2801 89
all 2802
imp 2803 89
imp 2804 2685
imp 2799 2805
+ 2647 2486
+ 2807 1
= 2808 17
imp 2809 89
all 2810
imp 2811 89
= 2808 5
imp 2813 89
all 2814
imp 2815 89
imp 113 2816
imp 2812 2817
all 2818
spec 130 2688 696
spec 2819 515 2820
spec 2806 516 2821
* 507 173
+ 2823 1
= 2824 2615
imp 2825 89
all 2826
imp 2827 89
= 2667 2823
imp 2829 89
all 2830
imp 2831 89
* 2472 429
= 2681 2833
imp 2834 89
all 2835
imp 2836 89
+ 2833 1
= 2838 5
imp 2839 89
all 2840
imp 2841 89
imp 2842 2685
imp 2837 2843
* 505 6
spec 2819 2845 2820
spec 2844 515 2846
= 2688 2845
= 2666 1
imp 2849 2685
spec 115 2688 696
spec 2850 2845 2851
= 1 2823
mulS 505 5
law 2854
refl 2845
law 2856
subst 2853 2845 2688 2855 2857
mp 2848 2852 2858
mp 2832 2847 2859
= 2417 507
imp 2861 89
all 2862
imp 2863 89
= 2473 2472
imp 2865 89
all 2866
imp 2867 89
* 2472 5
= 2838 2869
imp 2870 89
all 2871
imp 2872 89
imp 2553 2873
imp 2868 2874
= 2487 2486
imp 2876 89
all 2877
imp 2878 89
* 2486 17
+ 2880 1
* 2486 5
= 2881 2882
imp 2883 89
all 2884
imp 2885 89
imp 113 2886
imp 2879 2887
all 2888
+ 2761 1
= 2890 117
imp 2891 89
all 2892
imp 2893 89
* 2761 17
+ 2895 1
= 2896 153
imp 2897 89
all 2898
imp 2899 89
imp 113 2900
imp 2894 2901
all 2902
all 2903
spec 162 505 696
spec 2904 505 2905
spec 2889 6 2906
spec 2875 1 2907
spec 97 505 696
mp 2864 2908 2909
mp 191 2910 696
mp 2828 2860 2911
mp 2795 2822 2912
= 516 516
spec 2789 17 696
refl 516
law 2916
mp 2914 2915 2917
intro 2918
mp 2791 2913 2919
mp 2671 2786 2920
mp 2625 2665 2921
= 516 513
= 2616 1
imp 2924 2640
spec 115 516 696
spec 2925 513 2926
= 1 2607
refl 513
law 2929
subst 2928 513 283 696 2930
subst 2924 283 513 2931 696
mp 2923 2927 2932
mp 2621 2922 2933
mp 2613 2614 2934
intro 2935
imp 209 89
spec 374 1 696
spec 373 5 2938
mp 2937 2939 696
mp 191 2936 2940
intro 2941
dne 2942
intro 2943
intro 2944
intro 2945
gen 2946
gen 2947
gen 2948
gen 2949
gen 2950
gen 2951
mp 526 2605 2952
intro 2953
imp 1856 89
imp 1141 196
imp 546 89
all 2957
imp 2958 89
imp 1147 2959
imp 2960 89
imp 2956 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
spec 2964 5 696
imp 478 2023
imp 546 1950
all 2969
imp 1190 1964
all 2971
all 2972
spec 489 117 696
spec 2973 17 2974
spec 2970 5 2975
spec 2968 1 2976
mp 452 2977 696
mp 485 2967 2978
intro 2979
mp 2966 696 2980
intro 2981
gen 2982
mp 454 696 2983
intro 2984
dne 2985
mp 2955 696 2986
intro 2987
gen 2988
mp 457 1137 2989
intro 2990
dne 2991
mp 502 696 2992
intro 2993
= 0 0
imp 196 2995
* 5 0
+ 2997 1
= 2998 17
imp 2999 89
imp 372 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 225 3005
imp 3006 89
imp 2996 3007
imp 3008 89
spec 500 0 696
intro 1132
mp 2996 696 3011
mp 3006 3012 1258
intro 3013
mp 3009 3010 3014
intro 3015
mp 502 696 3016
intro 3017
mp 197 2994 3018
intro 3019
dne 3020
gen 3021
gen 3022
mp 504 2954 3023
intro 3024
mp 464 696 1305
spec 479 1 696
mp 452 3027 696
intro 3028
intro 3029
mp 482 3026 3030
intro 3031
intro 3032
gen 3033
gen 3034
gen 3035
gen 3036
mp 490 3025 3037
intro 3038
spec 422 1 696
mp 225 3040 696
imp 1850 89
all 3042
imp 3043 89
imp 1863 89
all 3045
imp 3046 89
subst 587 5 198 696 1245
= 7 173
imp 3049 89
all 3050
imp 3051 89
+ 2410 5
= 3053 132
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 89
all 3061
spec 446 1 696
spec 445 17 3063
= 7 505
imp 3065 89
all 3066
imp 3067 89
+ 2422 1
= 3069 283
imp 3070 89
imp 3068 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 7 507
imp 3080 89
all 3081
imp 3082 89
+ 512 1
= 3084 1173
imp 3085 89
imp 3083 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
spec 3092 1 696
= 174 429
imp 3096 89
all 3097
imp 3098 89
imp 3099 3055
imp 3100 89
spec 3074 5 696
mp 3099 696 696
mp 3054 3103 696
intro 3104
mp 3101 3102 3105
intro 3106
mp 3076 3095 3107
intro 3108
mp 3094 696 3109
intro 3110
gen 3111
mp 3056 696 3112
intro 3113
dne 3114
intro 3115
mp 3057 696 696
intro 3117
intro 3118
mp 3059 696 3119
intro 3120
dne 3121
mp 3057 3116 3122
intro 3123
mp 3052 696 696
intro 3125
intro 3126
mp 3059 696 3127
intro 3128
dne 3129
mp 3052 3124 3130
intro 3131
mp 3060 3132 696
mp 3079 696 3133
intro 3134
gen 3135
mp 3062 3064 3136
intro 3137
dne 3138
subst 3047 198 5 3048 3139
mp 3044 696 3140
intro 3141
gen 3142
mp 201 3041 3143
intro 3144
dne 3145
intro 3146
gen 3147
gen 3148
mp 461 3039 3149
intro 3150
= 435 173
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 433 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 445 3161
all 3162
= 3053 0
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3052 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
ind 445
+ 58 0
= 3175 0
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 427 3180
imp 3181 89
spec 3171 0 696
spec 427 1 696
mp 427 696 3184
* 198 0
+ 3186 0
= 3187 0
spec 3177 0 696
* 6 0
+ 3190 0
= 3191 1
mul0 198
law 3193
add0 3186
law 3195
subst 3192 3186 0 3194 3196
mp 3188 3189 3197
intro 3198
mp 3179 3185 3199
intro 3200
mp 3182 3183 3201
intro 3202
mp 3173 3174 3203
+ 515 5
= 3205 429
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3068 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
mp 439 696 696
intro 3216
intro 3217
mp 441 696 3218
intro 3219
dne 3220
* 507 1
+ 3222 5
= 3223 505
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3083 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
= 6 429
imp 3234 89
s 173
+ 3236 1
= 3237 505
imp 3238 89
all 3239
imp 3240 89
+ 515 173
= 3242 429
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
spec 3231 6 696
= 174 505
imp 3251 89
all 3252
imp 3253 89
= 173 1
imp 3255 89
s 429
+ 3257 1
= 3258 5
imp 3259 89
all 3260
imp 3261 89
imp 3256 3262
imp 2553 3263
spec 215 6 696
spec 3264 429 3265
mp 3254 3266 696
mp 3235 3267 696
mp 3241 696 3268
+ 434 6
= 3270 173
spec 3244 1 696
+ 512 173
= 3273 1
s 435
+ 512 17
s 3276
= 3277 198
refl 3275
law 3279
subst 3278 435 17 696 3280
addS 434 5
law 3282
subst 3274 3275 173 3281 3283
mp 3271 3272 3284
intro 3285
mp 3246 3269 3286
intro 3287
mp 3249 3250 3288
intro 3289
mp 3233 696 3290
intro 3291
+ 515 0
= 3293 429
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 1806 3298
imp 3299 89
spec 3231 0 696
spec 427 117 696
mp 1806 696 3302
* 429 198
+ 3304 0
= 3305 173
spec 3295 198 696
+ 2845 0
= 3308 1
+ 434 429
= 2688 1
+ 64 1
+ 64 173
= 3312 3313
= 1 505
= 1 173
refl 6
law 3317
subst 3316 6 429 696 3318
refl 429
law 3320
subst 3315 429 6 3319 3321
+ 58 6
refl 3323
law 3324
subst 3314 6 429 3322 3325
subst 3311 3270 173 3284 3326
mulS 429 1
law 3328
add0 3304
law 3330
subst 3309 3304 3310 3329 3331
subst 3309 3310 173 3327 3332
mp 3306 3307 3333
intro 3334
mp 3297 3303 3335
intro 3336
mp 3300 3301 3337
intro 3338
mp 3233 696 3339
intro 3340
mp 3235 3292 3341
intro 3342
dne 3343
mp 3233 696 3344
intro 3345
gen 3346
mp 438 3221 3347
intro 3348
dne 3349
intro 3350
mp 433 696 696
intro 3352
intro 3353
mp 441 696 3354
intro 3355
dne 3356
mp 433 3351 3357
mp 3215 696 3358
intro 3359
gen 3360
mp 444 696 3361
intro 3362
dne 3363
intro 3364
gen 3365
mp 3163 3204 3366
gen 3367
mp 447 3151 3368
intro 3369
gen 1289
mp 428 3370 3371
intro 3372
spec 203 1 696
mp 197 3374 1256
intro 3375
gen 3376
mp 423 3373 3377
intro 3378
+ 283 1329
= 3380 1332
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
+ 1173 1340
= 3388 1343
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
+ 1193 1352
= 3396 1355
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
* 2203 5
+ 1351 3404
* 2203 1
+ 1173 3406
= 3405 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
* 1351 138
+ 1193 3415
= 3416 1355
imp 3417 89
all 3418
imp 3419 89
spec 3412 140 696
* 1193 140
+ 1173 3422
* 1193 25
+ 132 3424
= 3423 3425
spec 3418 25 696
= 3416 1
+ 1173 1380
+ 3429 1340
* 1351 132
+ 1193 3431
* 1351 17
+ 3432 3433
= 3434 1
+ 283 1587
+ 3436 1340
+ 1173 2208
+ 3438 3433
= 3439 1
+ 1341 1587
+ 1173 3433
+ 3442 2208
= 3443 1
+ 1343 1587
+ 283 1352
+ 3446 2208
= 3447 1
+ 1557 132
+ 1414 3449
* 1351 140
+ 283 3451
= 1 3452
= 3452 1
+ 1414 1557
+ 132 3455
* 5 1351
* 117 1351
+ 3457 3458
+ 283 3459
= 3460 1
+ 132 1557
+ 1414 3462
+ 283 3458
+ 3457 3464
+ 3457 1
= 3465 3466
spec 1547 1557 1548
refl 3463
law 3469
subst 3467 3462 3449 3468 3470
+ 283 3466
+ 3457 1545
= 3472 3473
+ 1173 8
+ 5 2373
= 3475 3476
all 3477
spec 34 132 696
spec 3478 1414 3479
spec 3474 1557 3480
subst 3461 3463 3450 3471 3481
= 3452 1545
= 3451 1
* 1193 42
* 1351 376
= 3486 1
+ 1342 1587
+ 1352 2208
= 3489 1
+ 1414 1587
+ 3457 2208
= 3492 3466
* 1 1351
= 1354 3494
spec 66 1193 696
spec 3495 17 3496
refl 3491
law 3498
subst 3493 1587 1557 3497 3499
+ 1 2208
= 3489 3501
spec 3495 1 3496
refl 3488
law 3504
subst 3502 1342 1414 3503 3505
subst 3490 3491 3455 3500 3506
* 1351 8
+ 1352 1354
= 3508 3509
* 2203 8
+ 3404 3406
= 3511 3512
all 3513
spec 74 1193 696
spec 3514 1 3515
spec 3510 17 3516
subst 3487 3488 3455 3507 3517
= 3451 1354
+ 1 117
= 118 3520
spec 15 17 696
spec 3521 1 3522
refl 3424
law 3524
subst 3519 25 42 3523 3525
subst 3484 3485 3455 3518 3526
refl 3425
law 3528
subst 3483 3424 3455 3527 3529
subst 3454 3456 3450 3482 3530
subst 3453 3425 3450 3531 3529
+ 1414 132
+ 3533 1557
+ 3457 283
+ 3535 3458
= 3536 1
+ 3535 1
= 3538 3473
* 17 2203
+ 3540 5
+ 3541 1
+ 3540 8
= 3542 3543
all 3544
spec 23 1414 696
spec 3545 132 3546
spec 3539 1557 3547
subst 3537 3463 3450 3471 3548
+ 3533 1587
+ 3535 2208
= 3551 3538
refl 3550
law 3553
subst 3552 1587 1557 3497 3554
= 3447 3501
= 3446 1
+ 132 1414
spec 1547 1414 1548
= 3446 1545
refl 1343
law 3561
subst 3560 1342 1414 3503 3562
subst 3557 3558 3533 3559 3563
refl 3445
law 3565
subst 3556 1343 3533 3564 3566
subst 3448 3550 3534 3555 3567
subst 3448 3534 3450 3549 3568
subst 3448 3450 3425 3532 3569
= 3443 3501
refl 3441
law 3572
subst 3571 1341 1343 696 3573
subst 3444 3445 3425 3570 3574
+ 1557 283
+ 1423 3576
= 1 3443
+ 1423 283
+ 3579 1557
* 17 1351
+ 3581 1173
+ 3582 3458
= 3583 1
+ 283 1557
+ 1423 3585
+ 1173 3458
+ 3581 3587
+ 3581 1
= 3588 3589
+ 1 1173
= 2373 3591
spec 15 283 696
spec 3592 1557 3593
refl 3586
law 3595
subst 3590 3585 3576 3594 3596
+ 3582 1
+ 3581 2373
= 3598 3599
* 117 2203
+ 3601 5
+ 3602 1
+ 3601 8
= 3603 3604
all 3605
spec 23 1423 696
spec 3606 283 3607
spec 3600 1557 3608
subst 3584 3586 3577 3597 3609
+ 3579 1587
+ 3582 2208
= 3612 3598
refl 3611
law 3614
subst 3613 1587 1557 3497 3615
= 3442 1
+ 283 1423
spec 3592 1423 3593
= 3442 2373
spec 3495 5 3496
refl 1341
law 3622
subst 3620 1340 1423 3621 3623
subst 3617 3618 3579 3619 3624
subst 3571 1341 3579 3625 3573
subst 3444 3611 3580 3616 3626
subst 3444 3580 3577 3610 3627
subst 3578 3441 3577 3628 3573
+ 3576 1423
+ 3458 1173
+ 3631 3581
= 3632 1
+ 1557 3579
+ 3458 3589
+ 3458 1
+ 3581 3636
= 3635 3637
* 132 2203
+ 3639 8
+ 3639 1
+ 5 3641
= 3640 3642
all 3643
spec 34 1557 696
spec 3644 1423 3645
spec 3638 283 3646
+ 1557 3618
+ 1173 3581
+ 3458 3649
= 3650 3636
refl 3648
law 3652
subst 3651 3618 3579 3619 3653
+ 3631 1
+ 3458 2373
= 3655 3656
+ 3639 5
+ 3658 1
= 3659 3640
all 3660
spec 23 1557 696
spec 3661 283 3662
spec 3657 1423 3663
subst 3633 3648 3634 3654 3664
subst 3633 3634 3577 3647 3665
+ 3576 1340
+ 3631 3433
= 3668 3655
refl 3667
law 3670
subst 3669 1340 1423 3621 3671
+ 1 3433
= 3439 3673
= 3438 1
= 3438 2373
refl 3436
law 3677
subst 3676 1587 1557 3497 3678
subst 3675 3585 3576 3594 3679
refl 3437
law 3681
subst 3674 3436 3576 3680 3682
subst 3440 3667 3630 3672 3683
subst 3440 3630 3577 3666 3684
subst 3440 3577 3441 3629 3685
subst 3440 3441 3425 3575 3686
= 3434 3673
refl 3430
law 3689
subst 3688 3429 3436 696 3690
subst 3435 3437 3425 3687 3691
+ 1469 1173
+ 1423 3693
= 1 3434
+ 3693 1423
* 132 1351
+ 3697 1193
+ 3698 3581
= 3699 1
+ 1423 1173
+ 1469 3701
+ 3697 3589
+ 3697 1
+ 3581 3704
= 3703 3705
* 283 2203
+ 3707 8
+ 3707 1
+ 5 3709
= 3708 3710
all 3711
spec 34 1469 696
spec 3712 1423 3713
spec 3706 1173 3714
+ 1173 1423
+ 1469 3716
+ 1193 3581
+ 3697 3718
= 3719 3704
+ 1193 1
+ 1 1193
= 3721 3722
spec 15 1173 696
spec 3723 1423 3724
refl 3717
law 3726
subst 3720 3716 3701 3725 3727
+ 3698 1
+ 3697 3721
= 3729 3730
+ 3707 5
+ 3732 1
= 3733 3708
all 3734
spec 23 1469 696
spec 3735 1173 3736
spec 3731 1423 3737
subst 3700 3717 3702 3728 3738
subst 3700 3702 3694 3715 3739
+ 3693 1340
+ 3698 3433
= 3742 3729
refl 3741
law 3744
subst 3743 1340 1423 3621 3745
= 3432 1
+ 1173 1469
spec 3723 1469 3724
= 3432 3721
spec 3495 117 3496
refl 3429
law 3752
subst 3750 1380 1469 3751 3753
subst 3747 3748 3693 3749 3754
subst 3688 3429 3693 3755 3690
subst 3435 3741 3696 3746 3756
subst 3435 3696 3694 3740 3757
subst 3695 3430 3694 3758 3690
+ 1423 1469
+ 1173 3760
+ 3581 3697
+ 1193 3762
= 3763 1
+ 1423 3748
+ 1193 3697
+ 3581 3766
= 3767 3589
refl 3765
law 3769
subst 3768 3748 3693 3749 3770
+ 1193 3589
+ 3581 3721
= 3772 3773
+ 1351 8
+ 1351 1
+ 5 3776
= 3775 3777
all 3778
spec 34 1173 696
spec 3779 1423 3780
spec 3774 1469 3781
subst 3764 3765 3694 3771 3782
= 3416 3721
= 3415 1
* 1193 376
* 1351 282
= 3787 1
+ 1340 1380
+ 3433 3431
= 3790 1
+ 1423 1380
+ 3581 3431
= 3793 3589
refl 3792
law 3795
subst 3794 1380 1469 3751 3796
+ 1 3431
= 3790 3798
refl 3789
law 3800
subst 3799 1340 1423 3621 3801
subst 3791 3792 3760 3797 3802
* 1351 25
+ 3433 1354
= 3804 3805
spec 3514 5 3515
spec 3806 117 3807
subst 3788 3789 3760 3803 3808
= 3415 1354
spec 1401 5 1402
refl 3422
law 3812
subst 3810 140 376 3811 3813
subst 3785 3786 3760 3809 3814
refl 3423
law 3816
subst 3784 3422 3760 3815 3817
subst 3428 3761 3694 3783 3818
subst 3428 3694 3430 3759 3819
subst 3428 3430 3425 3692 3820
mp 3426 3427 3821
intro 3822
mp 3420 3421 3823
intro 3824
mp 3414 696 3825
intro 3826
gen 3827
mp 1346 696 3828
intro 3829
dne 3830
mp 3403 696 3831
intro 3832
gen 3833
mp 1349 696 3834
intro 3835
dne 3836
mp 3395 696 3837
intro 3838
gen 3839
mp 300 696 3840
intro 3841
dne 3842
mp 3387 696 3843
intro 3844
gen 3845
mp 303 696 3846
intro 3847
dne 3848
intro 3849
intro 3850
gen 3851
gen 3852
gen 3853
gen 3854
mp 421 3379 3855
intro 3856
= 8 117
imp 3858 89
all 3859
imp 3860 89
imp 3861 548
imp 126 3862
spec 219 5 696
spec 3863 1 3864
+ 5 132
= 527 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 126
imp 415 3871
+ 5 283
= 174 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 113
imp 1728 3878
all 3879
spec 384 17 696
spec 3880 5 3881
spec 3872 1 3882
mp 320 3883 696
= 118 376
imp 3885 89
all 3886
imp 3887 89
= 527 132
imp 3889 89
all 3890
imp 3891 89
= 133 5
imp 3893 89
all 3894
imp 3895 89
imp 3896 2553
imp 3892 3897
= 506 17
imp 3899 89
all 3900
imp 3901 89
imp 113 1810
imp 3902 3903
all 3904
spec 130 6 696
spec 3905 17 3906
spec 3898 42 3907
mp 389 3908 696
spec 3886 1 696
mp 1984 3910 3523
intro 3911
mp 3888 3909 3912
mp 380 3884 3913
mp 113 3865 3914
= 7 286
imp 3916 89
all 3917
imp 3918 89
= 174 3866
imp 3920 89
all 3921
imp 3922 89
imp 3923 113
imp 408 3924
spec 3880 1 3881
spec 3925 5 3926
+ 17 284
+ 132 287
= 3928 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 415 3936
+ 17 1329
= 3938 1332
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 1728 3945
all 3946
spec 332 17 696
spec 3947 5 3948
spec 3937 1 3949
mp 320 3950 696
mp 329 3927 3951
= 118 286
imp 3953 89
all 3954
imp 3955 89
imp 3896 191
imp 1686 3957
+ 5 17
imp 113 2553
imp 1682 3960
all 3961
spec 130 198 696
spec 3962 17 3963
spec 3958 3959 3964
mp 393 3965 696
= 18 3959
spec 3954 5 696
spec 3521 5 3522
mp 3967 3968 3969
intro 3970
mp 3956 3966 3971
mp 3919 3952 3972
mp 209 3915 3973
intro 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
mp 399 3857 3980
intro 3981
= 174 17
imp 3983 89
all 3984
imp 3985 89
spec 186 5 696
+ 376 1
= 3988 17
imp 3989 89
all 3990
imp 3991 89
= 527 282
imp 3993 89
all 3994
imp 3995 89
+ 282 1
= 3997 5
imp 3998 89
all 3999
imp 4000 89
imp 4001 2553
imp 3996 4002
spec 3905 42 3906
spec 4003 5 4004
mp 380 4005 696
imp 191 4001
imp 408 4007
+ 17 283
+ 4009 1
= 4010 5
imp 4011 89
all 4012
imp 4013 89
imp 191 4014
imp 1728 4015
all 4016
spec 367 17 696
spec 4017 1 4018
spec 4008 5 4019
mp 329 4020 3951
imp 126 89
imp 4022 393
spec 374 5 696
spec 4023 1 4024
mp 205 4025 696
mp 372 4021 4026
mp 3992 4006 4027
mp 3986 3987 4028
intro 4029
dne 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
mp 385 3982 4036
intro 4037
imp 970 89
spec 215 1 696
spec 214 5 4040
imp 4022 3861
spec 211 5 696
spec 4042 1 4043
mp 205 4044 696
mp 209 4041 4045
imp 548 126
spec 115 5 696
spec 4047 1 4048
subst 970 1 5 696 1253
mp 109 4049 4050
mp 113 696 4051
intro 4052
mp 4039 4046 4053
intro 4054
gen 4055
gen 4056
mp 375 4038 4057
intro 4058
= 25 173
imp 4060 89
all 4061
imp 4062 89
= 118 429
imp 4064 89
all 4065
imp 4066 89
imp 2553 126
imp 4067 4068
= 133 17
imp 4070 89
all 4071
imp 4072 89
imp 113 3896
imp 4073 4074
all 4075
spec 130 5 696
spec 4076 6 4077
spec 4069 1 4078
spec 107 5 696
mp 4063 4079 4080
mp 191 4081 696
+ 117 132
+ 4083 1
= 4084 17
imp 4085 89
all 4086
imp 4087 89
= 164 17
imp 4089 89
all 4090
imp 4091 89
= 4084 140
imp 4093 89
all 4094
imp 4095 89
+ 132 283
+ 4097 1
= 4098 138
imp 4099 89
all 4100
imp 4101 89
= 139 5
imp 4103 89
all 4104
imp 4105 89
= 4098 5
imp 4107 89
all 4108
imp 4109 89
imp 4106 4110
imp 4102 4111
+ 283 1173
+ 4113 1
= 4114 17
imp 4115 89
all 4116
imp 4117 89
= 4114 5
imp 4119 89
all 4120
imp 4121 89
imp 113 4122
imp 4118 4123
all 4124
spec 130 286 696
spec 4125 25 4126
spec 4112 5 4127
= 118 117
imp 4129 89
all 4130
imp 4131 89
= 133 132
imp 4133 89
all 4134
imp 4135 89
= 1545 5
imp 4137 89
all 4138
imp 4139 89
+ 132 5
= 4098 4141
imp 4142 89
all 4143
imp 4144 89
imp 4140 4145
imp 4136 4146
= 1545 283
imp 4148 89
all 4149
imp 4150 89
+ 283 17
+ 4152 1
+ 283 5
= 4153 4154
imp 4155 89
all 4156
imp 4157 89
imp 113 4158
imp 4151 4159
all 4160
= 2373 117
imp 4162 89
all 4163
imp 4164 89
+ 1173 17
+ 4166 1
= 4167 140
imp 4168 89
all 4169
imp 4170 89
imp 113 4171
imp 4165 4172
all 4173
all 4174
spec 149 17 696
spec 4175 17 4176
spec 4161 117 4177
spec 4147 1 4178
spec 97 17 696
mp 4132 4179 4180
= 312 5
imp 4182 89
all 4183
imp 4184 89
= 287 5
imp 4186 89
all 4187
imp 4188 89
imp 197 4140
imp 4189 4190
spec 239 117 696
spec 4191 1 4192
+ 138 287
= 296 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 4185
imp 4185 4201
imp 4203 89
imp 4202 4204
+ 4152 1331
= 3380 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 4189
imp 4189 4213
imp 4215 89
imp 4214 4216
imp 4217 89
+ 117 1340
+ 342 1342
= 4219 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
= 1331 5
imp 4228 89
all 4229
imp 4230 89
imp 4227 4231
imp 4231 4227
imp 4233 89
imp 4232 4234
imp 4235 89
all 4236
spec 357 117 696
spec 4237 17 4238
spec 4218 1 4239
mp 4202 696 696
intro 4241
intro 4242
mp 4205 4240 4243
intro 4244
dne 4245
= 3380 1721
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
= 1 140
refl 25
law 4255
subst 4254 25 5 696 4256
subst 4253 5 25 4257 696
mp 4201 4246 4258
mp 4185 4193 4259
mp 197 4260 696
mp 3896 4181 4261
mp 4096 4128 4262
= 140 1
imp 4264 4106
spec 115 25 696
spec 4265 5 4266
mp 110 4267 696
mp 4092 4263 4268
intro 4269
imp 1810 2171
spec 194 17 696
spec 4271 5 4272
mp 1682 4273 696
+ 17 0
= 1894 1
= 1894 118
refl 4275
law 4278
subst 4277 0 1 1254 4279
subst 4276 25 5 696 4280
= 1 1894
add0 17
law 4283
subst 4282 4275 17 4284 4279
subst 2119 4275 5 4281 4285
mp 37 4274 4286
intro 4287
mp 197 4270 4288
mp 4088 696 4289
intro 4290
gen 4291
mp 112 4082 4292
intro 4293
dne 4294
intro 4295
intro 4296
gen 4297
gen 4298
gen 4299
mp 368 4059 4300
intro 4301
+ 0 312
= 321 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
+ 0 287
= 3928 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 4185
spec 280 17 696
spec 4319 1 4320
+ 342 310
+ 1894 312
= 4322 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
+ 286 284
+ 4275 287
= 4331 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
= 400 4311
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4339 4346
+ 282 1329
+ 286 1331
= 4348 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 1339
all 4357
+ 282 1340
+ 286 1342
= 4359 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
+ 132 1340
+ 117 1342
= 4368 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4367 4376
all 4377
all 4378
spec 308 17 696
spec 4379 1 4380
spec 4358 0 4381
spec 4347 5 4382
+ 132 117
+ 4384 284
= 4385 401
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
+ 5 0
= 1 4275
add0 5
law 4395
refl 4393
law 4397
subst 4394 4393 5 4396 4398
refl 8
law 4400
spec 3937 8 3949
mp 350 4402 696
subst 3936 8 8 4401 4403
subst 4392 5 4393 4399 4404
mp 4330 4383 4405
mp 4310 4321 4406
intro 4407
mp 351 696 4408
= 4322 322
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
+ 4384 287
= 3928 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4392 4424
spec 3947 8 3948
spec 4425 5 4426
+ 132 0
+ 4428 287
= 3928 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4346 4339
imp 1339 4356
all 4438
imp 4376 4367
all 4440
all 4441
spec 337 17 696
spec 4442 1 4443
spec 4439 0 4444
spec 4437 5 4445
imp 4185 4318
spec 340 17 696
spec 4447 1 4448
mp 259 4449 696
mp 4310 4446 4450
subst 4436 8 8 4401 4451
subst 4392 4393 5 4396 4452
mp 4416 4427 4453
intro 4454
mp 352 4409 4455
intro 4456
gen 4457
gen 4458
gen 4459
mp 358 4302 4460
intro 4461
= 311 4303
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
+ 17 1890
= 4470 271
imp 4471 89
all 4472
imp 4473 89
spec 4467 0 696
+ 5 1883
+ 0 70
= 4476 4477
spec 4472 1 696
= 4470 1
= 153 1
+ 0 153
= 1 4482
= 4482 1
+ 0 1406
spec 3 1406 696
= 4482 2
refl 4477
law 4488
subst 4487 70 1406 1456 4489
subst 4484 4485 1406 4486 4490
subst 4483 4477 1406 4491 4489
subst 4481 1406 4477 4492 1456
= 1 153
refl 70
law 4495
subst 4494 70 5 696 4496
subst 548 70 4477 4493 4497
= 4470 25
refl 4476
law 4500
subst 4499 1883 0 1899 4501
subst 4480 4393 5 4396 4502
subst 4480 5 4477 4498 4503
mp 4478 4479 4504
intro 4505
mp 4474 4475 4506
intro 4507
mp 4469 696 4508
intro 4509
gen 4510
mp 235 696 4511
intro 4512
dne 4513
intro 4514
gen 4515
gen 4516
mp 341 4462 4517
intro 4518
+ 117 283
+ 4520 1329
+ 4083 1331
= 4521 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
+ 132 1173
+ 4530 1340
+ 4097 1342
= 4531 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
+ 4520 1377
= 4540 4522
imp 4541 89
all 4542
imp 4543 89
spec 4537 5 696
spec 4542 1 696
= 4540 1
+ 17 296
+ 117 1384
= 4549 1
+ 17 297
+ 117 1330
= 4552 1
+ 2582 286
+ 4083 1329
= 1 4555
= 4555 1
+ 286 2582
+ 4083 1555
= 4559 1
+ 2582 117
+ 17 4561
+ 1555 1
+ 117 4563
+ 1555 118
= 4564 4565
+ 132 8
+ 5 133
= 4567 4568
all 4569
spec 34 17 696
spec 4570 2582 4571
spec 4566 117 4572
+ 117 2582
+ 17 4574
+ 132 1555
+ 117 4576
= 4577 118
spec 1401 2582 1402
refl 4575
law 4580
subst 4578 4574 4561 4579 4581
+ 117 133
= 4084 4583
+ 4141 1
= 4585 4567
all 4586
spec 23 17 696
spec 4587 117 4588
spec 4584 2582 4589
subst 4560 4575 4562 4582 4590
subst 4560 4562 4554 4573 4591
= 4555 4084
= 1331 1421
spec 66 283 696
spec 4594 1 4595
refl 288
law 4597
subst 4593 287 2582 4596 4598
subst 4557 4558 4554 4592 4599
subst 4556 288 4554 4600 4598
= 4552 118
= 1330 133
subst 4603 287 2582 4596 1531
subst 1386 4574 4561 4579 4604
refl 4551
law 4606
subst 4602 297 4561 4605 4607
subst 4553 4562 4554 4573 4608
subst 4553 4554 288 4601 4609
= 4549 118
refl 4548
law 4612
subst 4611 296 297 696 4613
subst 4550 4551 288 4610 4614
* 5 283
+ 4616 282
= 1 4549
+ 4616 132
+ 17 4619
+ 1392 1
+ 117 4621
+ 1392 118
= 4622 4623
spec 4570 4616 4571
spec 4624 132 4625
+ 132 4616
spec 1547 4616 1548
= 1384 1545
spec 4594 5 4595
refl 296
law 4631
subst 4629 284 4616 4630 4632
subst 1385 4627 4619 4628 4633
subst 4611 296 4619 4634 4613
subst 4550 4620 4617 4626 4635
subst 4618 4548 4617 4636 4613
+ 282 4616
+ 4520 1392
= 4639 1
+ 17 4627
+ 283 1392
+ 117 4642
= 4643 118
refl 4641
law 4645
subst 4644 4627 4619 4628 4646
+ 4520 1
+ 117 1545
= 4648 4649
spec 4587 132 4588
spec 4650 4616 4651
subst 4640 4641 4620 4647 4652
subst 4640 4620 4617 4626 4653
= 4540 4648
refl 285
law 4656
subst 4655 284 4616 4630 4657
subst 4547 4638 4617 4654 4658
subst 4547 4617 4548 4637 4659
subst 4547 4548 288 4615 4660
mp 289 4546 4661
intro 4662
mp 4544 4545 4663
intro 4664
mp 4539 696 4665
intro 4666
gen 4667
mp 300 696 4668
intro 4669
dne 4670
mp 4529 696 4671
intro 4672
gen 4673
mp 303 696 4674
intro 4675
dne 4676
intro 4677
gen 4678
gen 4679
gen 4680
gen 4681
mp 338 4519 4682
intro 4683
= 400 3929
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
+ 283 1331
= 1330 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
spec 4697 1 696
= 313 311
spec 4686 5 696
+ 132 1938
= 1 4703
refl 311
law 4705
subst 4704 311 313 696 4706
mp 4701 4702 4707
intro 4708
mp 4688 4700 4709
intro 4710
mp 4699 696 4711
intro 4712
gen 4713
mp 316 696 4714
intro 4715
dne 4716
mp 4691 696 4717
intro 4718
gen 4719
mp 319 696 4720
intro 4721
dne 4722
intro 4723
gen 4724
gen 4725
gen 4726
mp 333 4684 4727
intro 4728
+ 132 1331
= 3380 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
+ 283 1342
= 3388 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
= 1384 4730
imp 4746 89
all 4747
imp 4748 89
spec 4743 5 696
spec 4747 1 696
= 4548 4551
+ 1 1384
+ 1 1330
= 4753 4754
= 1384 1330
imp 4755 4756
+ 1 3429
= 4758 13
= 3429 5
imp 4759 4760
all 4761
spec 46 296 696
spec 4762 297 4763
spec 4757 17 4764
= 1 4552
subst 4766 4551 4554 4609 4607
subst 4557 4554 4551 4767 4600
subst 4547 288 4551 4768 696
= 1 4540
subst 4770 285 4617 4659 4657
subst 4550 4617 285 4771 4636
subst 4550 285 4551 4769 4772
mp 4752 4765 4773
mp 298 4751 4774
intro 4775
mp 4749 4750 4776
intro 4777
mp 4745 696 4778
intro 4779
gen 4780
mp 291 696 4781
intro 4782
dne 4783
mp 4737 696 4784
intro 4785
gen 4786
mp 294 696 4787
intro 4788
dne 4789
intro 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 309 4729 4795
intro 4796
+ 117 151
= 312 4798
imp 4799 89
all 4800
imp 4801 89
= 312 151
imp 4803 89
all 4804
imp 4805 89
= 287 4141
imp 4807 89
all 4808
imp 4809 89
= 287 132
imp 4811 89
all 4812
imp 4813 89
imp 4810 4814
imp 4189 4815
= 1331 18
imp 4817 89
all 4818
imp 4819 89
= 1331 17
imp 4821 89
all 4822
imp 4823 89
imp 4820 4824
imp 4231 4825
all 4826
spec 268 117 696
spec 4827 17 4828
spec 4816 153 4829
= 153 153
spec 4804 5 696
refl 153
law 4833
mp 4831 4832 4834
intro 4835
mp 4806 4830 4836
= 247 270
spec 4800 1 696
= 310 1
= 1 4798
refl 270
law 4842
subst 4841 270 271 696 4843
+ 0 310
= 1 4845
= 4845 1
+ 0 1432
spec 3 1432 696
= 4845 2
* 1 132
= 312 4851
spec 66 117 696
spec 4852 1 4853
refl 271
law 4855
subst 4850 247 1432 4854 4856
subst 4847 4848 1432 4849 4857
subst 4846 271 1432 4858 4856
subst 4840 1432 271 4859 4854
subst 4840 271 270 4844 4860
mp 4838 4839 4861
intro 4862
mp 4802 4837 4863
mp 644 696 4864
intro 4865
gen 4866
mp 274 696 4867
intro 4868
dne 4869
mp 251 696 4870
intro 4871
gen 4872
mp 277 696 4873
intro 4874
dne 4875
intro 4876
gen 4877
gen 4878
mp 281 4797 4879
intro 4880
= 247 3959
imp 4882 89
all 4883
imp 4884 89
= 312 17
imp 4886 89
all 4887
imp 4888 89
= 312 18
imp 4890 89
all 4891
imp 4892 89
imp 4893 4185
imp 4889 4894
= 287 17
imp 4896 89
all 4897
imp 4898 89
= 287 18
imp 4900 89
all 4901
imp 4902 89
imp 4903 4189
imp 4899 4904
all 4905
spec 263 17 696
spec 4906 1 4907
spec 4895 5 4908
mp 259 4909 696
spec 1984 1 1985
subst 4185 8 13 4911 696
mp 4885 4910 4912
intro 4913
intro 4914
gen 4915
gen 4916
gen 4917
mp 269 4881 4918
intro 4919
= 312 342
imp 4921 89
all 4922
= 287 117
imp 4924 89
all 4925
imp 4926 89
+ 4384 1
= 4928 132
imp 4929 89
all 4930
imp 4931 89
spec 92 132 696
subst 4231 0 17 1301 4933
intro 4934
= 118 0
imp 4936 89
all 4937
imp 4938 89
spec 245 17 696
+ 0 132
= 4084 4941
imp 4942 89
all 4943
imp 4944 89
+ 0 5
= 4585 4946
imp 4947 89
all 4948
imp 4949 89
= 133 0
imp 4951 89
all 4952
imp 4953 89
imp 4950 4954
+ 4154 1
= 4956 18
imp 4957 89
all 4958
imp 4959 89
= 1545 17
imp 4961 89
all 4962
imp 4963 89
imp 4960 4964
all 4965
spec 171 17 696
spec 4966 0 4967
spec 4955 117 4968
= 4928 4941
imp 4970 89
all 4971
imp 4972 89
= 4084 4384
imp 4974 89
all 4975
imp 4976 89
+ 283 132
= 4098 4978
imp 4979 89
all 4980
imp 4981 89
+ 4978 1
= 4983 5
imp 4984 89
all 4985
imp 4986 89
imp 4987 4110
imp 4982 4988
+ 0 117
spec 4125 342 4126
spec 4989 4990 4991
= 286 342
= 4083 1
imp 4994 4110
spec 115 286 696
spec 4995 342 4996
= 1 4384
spec 1401 17 1402
refl 342
law 5000
subst 4998 342 286 4999 5001
mp 4993 4997 5002
mp 4977 4992 5003
= 133 4941
imp 5005 89
all 5006
imp 5007 89
= 4983 283
imp 5009 89
all 5010
imp 5011 89
imp 4140 4987
imp 5012 5013
+ 1173 283
+ 5015 1
= 5016 17
imp 5017 89
all 5018
imp 5019 89
= 5016 5
imp 5021 89
all 5022
imp 5023 89
imp 113 5024
imp 5020 5025
all 5026
spec 130 342 696
spec 5027 117 5028
spec 5014 4990 5029
mp 4932 5030 696
= 117 4990
= 132 1
imp 5033 4140
spec 115 117 696
spec 5034 4990 5035
= 1 4941
spec 3 117 696
refl 4990
law 5039
subst 5037 4990 117 5038 5040
mp 5032 5036 5041
mp 5008 5031 5042
mp 4973 5004 5043
mp 4945 4969 5044
mp 4939 4940 5045
mp 462 4935 5046
intro 5047
= 2141 132
imp 5049 89
all 5050
imp 5051 89
= 4928 284
imp 5053 89
all 5054
imp 5055 89
= 4983 1377
imp 5057 89
all 5058
imp 5059 89
+ 1377 1
= 5061 5
imp 5062 89
all 5063
imp 5064 89
imp 5065 4987
imp 5060 5066
spec 5027 312 5028
spec 5067 117 5068
= 342 312
= 4384 1
imp 5071 4987
spec 115 342 696
spec 5072 312 5073
= 1 284
refl 312
law 5076
subst 5075 312 342 696 5077
mp 5070 5074 5078
mp 5056 5069 5079
= 1939 132
imp 5081 89
all 5082
imp 5083 89
= 2141 1938
imp 5085 89
all 5086
imp 5087 89
* 1173 117
= 5061 5089
imp 5090 89
all 5091
imp 5092 89
+ 5089 1
= 5094 5
imp 5095 89
all 5096
imp 5097 89
imp 5098 5065
imp 5093 5099
+ 1380 1
= 5101 17
imp 5102 89
all 5103
imp 5104 89
= 5101 5
imp 5106 89
all 5107
imp 5108 89
imp 113 5109
imp 5105 5110
all 5111
spec 130 312 696
spec 5112 310 5113
spec 5100 117 5114
= 2373 1173
imp 5116 89
all 5117
imp 5118 89
= 5061 1329
imp 5120 89
all 5121
imp 5122 89
imp 113 5123
imp 5119 5124
= 3721 1193
imp 5126 89
all 5127
imp 5128 89
+ 1587 1
= 5130 1340
imp 5131 89
all 5132
imp 5133 89
imp 113 5134
imp 5129 5135
all 5136
= 3776 117
imp 5138 89
all 5139
imp 5140 89
+ 3433 1
= 5142 153
imp 5143 89
all 5144
imp 5145 89
imp 113 5146
imp 5141 5147
all 5148
all 5149
spec 162 132 696
spec 5150 132 5151
spec 5137 1 5152
spec 5125 5 5153
spec 97 132 696
mp 4151 5154 5155
mp 209 5156 4045
mp 5088 5115 5157
= 310 117
= 1938 1
imp 5160 5098
spec 115 310 696
spec 5161 117 5162
mp 5159 5163 696
mp 5084 5158 5164
mp 5052 5080 5165
mp 4932 5048 5166
mp 4927 696 5167
intro 5168
= 1331 132
imp 5170 89
all 5171
imp 5172 89
spec 5171 1 696
= 3929 4384
+ 1 1329
= 5176 1400
= 1329 132
imp 5177 5178
+ 1 1587
= 5180 13
= 1587 5
imp 5181 5182
all 5183
spec 46 287 696
spec 5184 117 5185
spec 5179 132 5186
= 3380 1
+ 1938 287
+ 5089 1329
= 5190 1
* 283 25
* 1173 140
= 5193 1
= 5193 1331
refl 5192
law 5196
subst 5195 25 5 696 5197
subst 5194 284 4384 696 5198
= 1 5193
* 1173 118
+ 5089 1331
= 5201 5202
* 1193 8
+ 1340 1342
= 5204 5205
all 5206
spec 74 283 696
spec 5207 17 5208
spec 5203 1 5209
subst 5200 5192 5189 5210 5197
subst 5191 5192 4384 5199 5211
= 3380 5176
= 1 5089
refl 1938
law 5215
subst 5214 1938 132 696 5216
refl 3929
law 5218
subst 5213 132 1938 5217 5219
subst 5188 5189 4384 5212 5220
mp 5175 5187 5221
mp 4924 5174 5222
intro 5223
mp 5173 696 5224
intro 5225
gen 5226
mp 112 696 5227
intro 5228
dne 5229
mp 4927 696 5230
intro 5231
mp 205 5169 5232
intro 5233
dne 5234
mp 4927 696 5235
intro 5236
gen 5237
mp 4923 696 5238
intro 5239
dne 5240
mp 4889 696 5241
intro 5242
gen 5243
mp 250 696 5244
intro 5245
dne 5246
intro 5247
intro 5248
gen 5249
gen 5250
gen 5251
mp 264 4920 5252
intro 5253
spec 219 1 696
spec 218 0 5255
mp 244 5256 696
mp 102 5257 1129
intro 5258
gen 5259
mp 246 5254 5260
intro 5261
= 1843 17
imp 5263 89
all 5264
imp 5265 89
= 118 153
imp 5267 89
all 5268
imp 5269 89
= 133 151
imp 5271 89
all 5272
imp 5273 89
= 152 5
imp 5275 89
all 5276
imp 5277 89
imp 5278 3896
imp 5274 5279
imp 113 4140
imp 4964 5281
all 5282
spec 130 17 696
spec 5283 70 5284
spec 5280 5 5285
= 133 310
imp 5287 89
all 5288
imp 5289 89
imp 225 5290
spec 231 17 696
spec 5291 1 5292
mp 225 5293 1136
mp 5270 5286 5294
imp 4481 5278
spec 115 70 696
spec 5296 5 5297
mp 233 5298 696
mp 5266 5295 5299
intro 5300
= 153 247
subst 5302 1 0 696 4496
subst 4481 1883 0 1899 5303
subst 548 70 0 5304 4497
mp 463 696 5305
intro 5306
mp 197 5301 5307
mp 122 696 5308
intro 5309
gen 5310
mp 235 696 5311
intro 5312
dne 5313
intro 5314
intro 5315
gen 5316
gen 5317
mp 240 5262 5318
intro 5319
* 17 51
+ 5321 1
= 5322 69
imp 5323 89
all 5324
imp 5325 89
= 25 5321
imp 5327 89
all 5328
imp 5329 89
* 117 51
= 118 5331
imp 5332 89
all 5333
imp 5334 89
+ 5331 1
= 5336 5
imp 5337 89
all 5338
imp 5339 89
imp 5340 126
imp 5335 5341
* 5 51
spec 4076 5343 4077
spec 5342 59 5344
= 5 5343
spec 4047 5343 4048
= 1 5321
spec 53 5 696
refl 5343
law 5350
subst 5348 5343 5 5349 5351
mp 5346 5347 5352
mp 5330 5345 5353
= 25 17
imp 5355 89
all 5356
imp 5357 89
= 5336 153
imp 5359 89
all 5360
imp 5361 89
imp 225 5362
imp 4132 5363
= 152 310
imp 5365 89
all 5366
imp 5367 89
imp 113 5368
imp 4136 5369
all 5370
= 1939 153
imp 5372 89
all 5373
imp 5374 89
imp 113 5375
imp 2372 5376
all 5377
all 5378
spec 162 5 696
spec 5379 5 5380
spec 5371 51 5381
spec 5364 1 5382
spec 97 5 696
mp 5358 5383 5384
mp 225 5385 696
mp 5326 5354 5386
intro 5387
gen 5388
gen 5389
mp 232 5320 5390
intro 5391
spec 3905 1 3906
spec 3961 5 5393
imp 549 2553
imp 126 5395
spec 215 5 696
spec 5396 1 5397
mp 113 5398 696
mp 192 5399 696
mp 191 5394 5400
mp 209 5401 696
mp 3986 3987 5402
intro 5403
dne 5404
intro 5405
intro 5406
gen 5407
gen 5408
mp 220 5392 5409
intro 5410
mp 197 3374 696
= 506 117
imp 5413 89
all 5414
imp 5415 89
spec 5414 1 696
+ 505 5
= 5418 1
= 1 138
refl 140
law 5421
subst 5420 140 17 696 5422
subst 560 17 140 5423 1300
= 5418 133
+ 51 3520
+ 117 198
+ 132 6
= 1 5428
= 5428 1
+ 117 221
+ 132 815
= 5432 1
+ 51 118
+ 51 4141
= 5435 221
spec 1401 1 1402
refl 5434
law 5438
subst 5436 118 3520 5437 5439
+ 132 221
+ 51 133
= 5441 5442
+ 283 8
+ 5 1545
= 5444 5445
all 5446
spec 34 117 696
spec 5447 51 5448
spec 5443 1 5449
subst 5433 5434 5426 5440 5450
= 5428 133
= 6 1
+ 1 51
spec 15 1 696
spec 14 51 5455
+ 5 51
= 1 5457
= 5457 1
s 1097
s 4393
= 5461 198
add0 1
law 5463
refl 5460
law 5465
subst 5462 1097 1 5464 5466
addS 1 0
law 5468
subst 5459 5460 198 5467 5469
refl 5454
law 5471
subst 5458 5454 198 5470 5472
subst 5453 5454 221 5456 5473
refl 5427
law 5475
subst 5452 198 221 5474 5476
subst 5430 5431 5426 5451 5477
subst 5429 5427 5426 5478 5476
+ 51 117
+ 5480 1
+ 51 132
+ 5482 5
= 5483 1
+ 5482 1
= 5485 5442
spec 819 117 820
spec 5486 1 5487
subst 5484 5434 5426 5440 5488
= 5418 13
= 505 1
+ 117 51
spec 1401 51 1402
+ 132 51
= 1 5494
= 5494 1
s 1894
s 4428
= 5498 198
refl 5497
law 5500
subst 5499 1894 117 1896 5501
addS 117 0
law 5503
subst 5496 5497 429 5502 5504
refl 5492
law 5506
subst 5495 5492 429 5505 5507
subst 5491 5492 5480 5493 5508
refl 527
law 5510
subst 5490 429 5480 5509 5511
subst 5419 5481 5426 5489 5512
subst 5419 5426 5427 5479 5513
subst 5425 198 5 3048 5514
subst 5419 140 17 5424 5515
mp 1679 5417 5516
intro 5517
mp 5416 696 5518
intro 5519
gen 5520
mp 201 5412 5521
intro 5522
dne 5523
mp 1682 696 5524
intro 5525
= 117 118
subst 5527 0 1 1254 4285
subst 2119 25 5 696 5528
mp 37 696 5529
intro 5530
dne 5531
mp 1682 696 5532
intro 5533
mp 197 5526 5534
intro 5535
dne 5536
mp 1682 696 5537
intro 5538
gen 5539
mp 112 696 5540
intro 5541
dne 5542
intro 5543
intro 5544
gen 5545
gen 5546
mp 216 5411 5547
intro 5548
imp 191 89
= 8 173
imp 5551 89
all 5552
imp 5553 89
imp 5550 5554
all 5555
imp 211 5556
all 5557
imp 102 89
imp 5559 244
all 5560
ind 211
mp 102 696 1129
intro 5563
dne 5564
intro 5565
gen 5566
mp 5561 5562 5567
= 25 429
imp 5569 89
all 5570
imp 5571 89
= 8 505
imp 5573 89
all 5574
imp 5575 89
spec 180 1 696
spec 179 17 5577
imp 3896 89
imp 5579 2399
spec 5580 1 696
imp 3896 2352
spec 180 17 696
spec 5582 1 5583
mp 126 5584 696
subst 1810 198 5 3048 5585
mp 1682 696 5586
intro 5587
mp 4022 5581 5588
mp 3861 5578 5589
subst 5576 198 5 3048 5590
mp 5572 696 5591
intro 5592
gen 5593
mp 201 5412 5594
intro 5595
dne 5596
mp 5554 696 5597
intro 5598
= 8 429
imp 5600 89
all 5601
imp 5602 89
spec 102 6 696
subst 5603 0 1 1254 5604
mp 5554 696 5605
intro 5606
mp 197 5599 5607
intro 5608
dne 5609
intro 5610
gen 5611
intro 5612
gen 5613
mp 5558 5568 5614
mp 212 5549 5615
intro 5616
= 198 0
imp 5618 89
= 6 198
imp 5620 89
all 5621
imp 5622 89
imp 5619 5623
imp 203 5624
all 5625
imp 2995 89
= 0 198
imp 5628 89
all 5629
imp 5630 89
imp 5627 5631
ind 203
mp 2995 696 1132
intro 5634
dne 5635
intro 5636
mp 5632 5633 5637
= 198 198
spec 5621 1 696
refl 198
law 5641
mp 5639 5640 5642
intro 5643
intro 5644
intro 5645
gen 5646
mp 5626 5638 5647
mp 204 5617 5648
intro 5649
mp 191 5394 696
spec 115 1 696
spec 114 5 5652
subst 587 5 1 696 1245
mp 970 5653 5654
mp 209 5651 5655
mp 3986 3987 5656
intro 5657
intro 5658
gen 5659
gen 5660
mp 195 5650 5661
intro 5662
nz 1
law 5664
+ 5 198
= 5666 4393
+ 1 6
= 5668 1097
= 6 0
imp 5669 5670
+ 1 173
= 5672 13
= 173 5
imp 5673 5674
all 5675
spec 46 198 696
spec 5676 0 5677
spec 5671 5 5678
+ 17 6
= 5680 1
+ 173 5
= 5682 1
subst 5683 5 4393 4399 696
+ 51 13
= 1 5682
+ 51 17
+ 5687 5
= 5688 1
+ 51 18
= 5690 221
refl 817
law 5692
subst 5691 8 13 4911 5693
+ 5687 1
+ 51 25
= 5695 5696
spec 819 5 820
spec 5697 1 5698
subst 5689 817 5685 5694 5699
= 5682 13
spec 1984 51 1985
+ 17 51
= 1 5703
= 5703 1
s 4275
= 5706 198
refl 5461
law 5708
subst 5707 4393 5 4396 5709
addS 5 0
law 5711
subst 5705 5461 6 5710 5712
refl 5457
law 5714
subst 5704 5457 6 5713 5715
subst 3255 5457 815 5702 5716
refl 7
law 5718
subst 5701 6 815 5717 5719
subst 5683 816 5685 5700 5720
subst 5686 7 5685 5721 5719
+ 5 221
+ 17 815
= 5724 1
+ 17 221
= 5726 5696
+ 117 8
+ 5 118
= 5728 5729
all 5730
spec 34 5 696
spec 5731 51 5732
spec 5727 1 5733
subst 5725 817 5685 5694 5734
= 5680 25
refl 5666
law 5737
subst 5736 198 221 5474 5738
subst 5681 5723 5685 5735 5739
subst 5681 5685 7 5722 5740
subst 5681 7 4393 5684 5741
mp 5667 5679 5742
mp 5618 5665 5743
mp 89 696 5744
intro 5745
gen 5746
mp 184 696 5747
intro 5748
dne 5749
intro 5750
gen 5751
mp 187 5663 5752
intro 5753
spec 2388 1 696
+ 429 5
= 5756 198
subst 587 5 25 4257 1245
= 5756 1
+ 51 42
s 25
s 140
= 1 5762
= 5762 1
+ 42 51
+ 376 51
= 5766 1
+ 1 5687
= 5723 817
spec 34 1 696
spec 33 51 5770
spec 5769 17 5771
+ 1 5703
+ 5 5492
= 5774 8
spec 3521 51 3522
refl 5773
law 5777
subst 5775 5703 5687 5776 5778
= 3988 5729
spec 23 1 696
spec 22 17 5781
spec 5780 51 5782
subst 5767 5773 5768 5779 5783
subst 5767 5768 5760 5772 5784
s 42
= 1 5766
+ 42 0
s 5788
+ 376 0
s 5790
= 5791 198
add0 42
law 5793
refl 5789
law 5795
subst 5792 5788 42 5794 5796
addS 42 0
law 5798
subst 5767 5789 5786 5797 5799
refl 5765
law 5801
subst 5787 5765 5786 5800 5802
= 5762 198
refl 5761
law 5805
subst 5804 25 42 3523 5806
subst 5764 5786 5765 5803 5807
subst 5764 5765 5760 5785 5808
subst 5763 5761 5760 5809 5806
+ 5480 5
= 5811 1
+ 51 140
= 5813 221
refl 5696
law 5815
subst 5814 25 42 3523 5816
= 5481 5434
spec 819 17 820
spec 5818 1 5819
subst 5812 5696 5760 5817 5820
= 5756 13
= 429 1
= 1 5492
= 5492 1
= 5497 198
refl 5706
law 5827
subst 5826 4275 17 4284 5828
addS 17 0
law 5830
subst 5825 5706 173 5829 5831
refl 5703
law 5833
subst 5824 5703 173 5832 5834
subst 5823 5703 5687 5776 5835
refl 174
law 5837
subst 5822 173 5687 5836 5838
subst 5759 5695 5760 5821 5839
subst 5759 5760 5761 5810 5840
subst 5757 25 5 5758 5841
mp 175 5755 5842
intro 5843
mp 2390 696 5844
intro 5845
gen 5846
mp 112 696 5847
intro 5848
dne 5849
intro 5850
gen 5851
gen 5852
mp 181 5754 5853
intro 5854
spec 135 1 696
+ 118 5
= 5857 18
= 4585 118
= 4141 117
imp 5859 5860
= 4153 8
= 4152 5
imp 5862 5863
all 5864
spec 40 118 696
spec 5865 17 5866
spec 5861 5 5867
+ 4141 17
= 5869 1
+ 1 376
+ 138 5
= 1 5872
= 5872 1
+ 282 5
= 5875 1
+ 5 3520
spec 5731 1 5732
spec 32 117 5878
+ 17 4141
= 5880 25
refl 5729
law 5882
subst 5881 118 3520 5437 5883
+ 17 133
= 3997 5885
= 164 5728
all 5887
spec 23 5 696
spec 5888 117 5889
spec 5886 1 5890
subst 5876 5729 5877 5884 5891
subst 5876 5877 5871 5879 5892
= 5872 13
refl 164
law 5895
subst 5894 140 376 3811 5896
subst 5874 3988 5871 5893 5897
subst 5873 164 5871 5898 5896
+ 3520 5
+ 3866 17
= 5901 1
+ 1 140
+ 5 138
= 5904 8
refl 5903
law 5906
subst 5905 140 376 3811 5907
+ 3866 1
= 5909 4568
spec 22 117 5781
spec 5910 5 5911
subst 5902 5903 5871 5908 5912
= 5869 42
refl 5857
law 5915
subst 5914 118 3520 5437 5916
subst 5870 5900 5871 5913 5917
subst 5870 5871 164 5899 5918
subst 5870 164 18 696 5919
mp 5858 5868 5920
mp 119 5856 5921
intro 5922
mp 137 696 5923
intro 5924
gen 5925
mp 167 696 5926
intro 5927
dne 5928
intro 5929
gen 5930
gen 5931
gen 5932
mp 172 5855 5933
intro 5934
* 283 117
+ 5936 1
= 5937 151
imp 5938 89
all 5939
imp 5940 89
* 1173 132
+ 5942 1
= 5943 5936
imp 5944 89
all 5945
imp 5946 89
+ 1408 312
+ 5936 5948
= 5949 151
spec 5945 5948 696
* 17 132
+ 5952 64
+ 5942 5953
= 5954 1432
= 1 4166
refl 4154
law 5957
subst 5956 4154 132 696 5958
subst 1166 132 4154 5959 2521
* 4166 5
+ 5952 5961
+ 5942 5962
* 4166 1
= 5963 5964
= 1 4141
refl 118
law 5967
subst 5966 118 17 696 5968
subst 560 17 118 5969 1300
= 5963 1
* 117 283
+ 1408 5972
+ 2582 5973
+ 64 5974
* 4154 118
* 4166 4141
= 1 5977
= 5977 1
* 3873 3520
+ 17 1173
* 5981 3866
= 5982 1
+ 64 1408
+ 2582 5972
+ 5984 5985
+ 1560 5952
* 132 1173
+ 1555 5988
+ 5987 5989
= 5990 1
+ 1408 5985
+ 64 5992
+ 5952 5989
+ 1560 5994
+ 1560 1
= 5995 5996
+ 5952 4563
+ 5952 1
+ 1555 5999
= 5998 6000
+ 5972 8
+ 5972 1
+ 5 6003
= 6002 6004
all 6005
spec 34 1408 696
spec 6006 2582 6007
spec 6001 5972 6008
refl 5993
law 6010
subst 5997 5992 5974 6009 6011
+ 5987 1
+ 1560 5999
= 6013 6014
+ 1562 5
+ 6016 1
+ 1562 8
= 6017 6018
all 6019
spec 23 64 696
spec 6020 1408 6021
spec 6015 5985 6022
subst 5991 5993 5975 6012 6023
* 5 3520
* 283 3520
+ 6025 6026
* 17 3866
* 1173 3866
+ 6028 6029
= 6030 1
+ 5984 6026
+ 5987 6029
= 6033 6013
= 6029 1
+ 287 5936
+ 1329 5942
= 6037 1
+ 2582 5936
+ 1555 5942
= 6040 4563
spec 4594 117 4595
refl 6039
law 6043
subst 6041 5936 5972 6042 6044
+ 1 5942
= 6037 6046
refl 6036
law 6048
subst 6047 287 2582 4596 6049
subst 6038 6039 5985 6045 6050
* 1173 8
+ 1329 1331
= 6052 6053
spec 5207 1 5208
spec 6054 117 6055
subst 6035 6036 5985 6051 6056
refl 6032
law 6058
subst 6034 6026 5985 6057 6059
+ 1 6029
= 6030 6061
= 6028 1
+ 59 1408
+ 69 5952
+ 1 5952
= 6065 6066
= 70 1406
spec 66 5 696
spec 6068 1 6069
refl 6064
law 6071
subst 6067 59 64 6070 6072
* 117 8
+ 153 247
= 6074 6075
all 6076
spec 74 5 696
spec 6077 1 6078
spec 72 117 6079
subst 6063 6064 5984 6073 6080
refl 6027
law 6082
subst 6062 6025 5984 6081 6083
subst 6031 6032 5986 6060 6084
* 5981 1
+ 70 1331
= 6086 6087
* 140 1
+ 247 59
= 6089 6090
all 6091
spec 80 5 696
spec 6092 283 6093
spec 6088 3520 6094
subst 5983 6027 5986 6085 6095
subst 5983 5986 5975 6024 6096
* 3873 118
* 5981 4141
= 6099 6086
refl 6098
law 6101
subst 6100 118 3520 5437 6102
* 1 4141
= 5977 6104
spec 3592 5 3593
refl 5976
law 6107
subst 6105 4154 3873 6106 6108
subst 5979 6098 5980 6103 6109
subst 5979 5980 5975 6097 6110
subst 5978 5976 5975 6111 6108
+ 2582 1408
+ 64 6113
+ 5972 6114
+ 1555 5952
+ 1560 6116
+ 5988 6117
= 6118 1
+ 5972 6113
+ 64 6120
+ 5988 6116
+ 1560 6122
= 6123 5996
= 6122 1
+ 5972 1408
+ 2582 6126
+ 5988 5952
+ 1555 6128
= 6129 4563
+ 5988 1
+ 1 5988
= 6131 6132
spec 15 5972 696
spec 6133 1408 6134
refl 6127
law 6136
subst 6130 6126 5973 6135 6137
+ 5988 4563
+ 1555 6131
= 6139 6140
* 283 1193
+ 6142 8
+ 6142 1
+ 5 6144
= 6143 6145
all 6146
spec 34 5972 696
spec 6147 2582 6148
spec 6141 1408 6149
subst 6125 6127 5974 6138 6150
refl 6121
law 6152
subst 6124 6120 5974 6151 6153
+ 5988 5996
+ 1560 6131
= 6155 6156
spec 6147 64 6148
spec 6157 6113 6158
subst 6119 6121 5975 6154 6159
* 4154 1
+ 1408 6161
+ 5972 6162
+ 5988 5962
= 6164 6131
= 5962 1
+ 64 2582
+ 1408 6167
+ 1560 1555
+ 5952 6169
= 6170 1
+ 1408 2582
+ 64 6172
+ 5952 1555
+ 1560 6174
= 6175 5996
= 5999 6066
spec 15 1408 696
spec 6177 2582 6178
refl 6173
law 6180
subst 6176 6172 6113 6179 6181
+ 5952 5996
= 6183 6014
spec 6006 64 6007
spec 6184 2582 6185
subst 6171 6173 6114 6182 6186
= 5962 5999
= 5961 1
* 3873 1
* 5981 5
= 6191 1
+ 59 287
+ 69 1329
= 6194 1
+ 64 287
+ 1560 1329
= 6197 5996
refl 6196
law 6199
subst 6198 287 2582 4596 6200
= 6194 5176
refl 6193
law 6203
subst 6202 59 64 6070 6204
subst 6195 6196 6167 6201 6205
spec 6088 1 6094
subst 6192 6193 6167 6206 6207
= 5961 64
refl 6161
law 6210
subst 6209 4154 3873 6106 6211
subst 6189 6190 6167 6208 6212
refl 6162
law 6214
subst 6188 6161 6167 6213 6215
subst 6166 6168 6114 6187 6216
refl 6163
law 6218
subst 6165 6162 6114 6217 6219
+ 1 5962
= 5963 6221
+ 5936 6162
refl 6223
law 6224
subst 6222 5936 5972 6042 6225
subst 5971 6163 6115 6220 6226
subst 5971 6115 5975 6160 6227
subst 5971 5975 5976 6112 6228
subst 5965 118 17 5970 6229
subst 5955 4154 132 5960 6230
mp 5950 5951 6231
intro 6232
mp 5947 696 6233
intro 6234
gen 6235
mp 121 696 6236
intro 6237
dne 6238
mp 5941 696 6239
intro 6240
gen 6241
mp 136 696 6242
intro 6243
dne 6244
intro 6245
intro 6246
gen 6247
gen 6248
gen 6249
gen 6250
mp 163 5935 6251
intro 6252
+ 283 117
+ 6254 1
= 6255 138
imp 6256 89
all 6257
imp 6258 89
+ 1173 132
+ 6260 1
= 6261 6254
imp 6262 89
all 6263
imp 6264 89
+ 6254 8
= 6266 138
spec 6263 8 696
+ 6260 18
= 6269 3520
= 6269 4167
= 6269 1
+ 5 4520
+ 1 6273
+ 4154 118
+ 4166 4141
= 1 6276
= 6276 1
+ 3873 3520
+ 5981 3866
= 6280 1
+ 1 4520
+ 5 6282
spec 32 4520 5878
+ 283 3520
+ 5 6285
+ 1173 3866
+ 17 6287
= 6288 25
= 6287 1
+ 1 6254
+ 5 6260
= 6292 8
spec 3592 117 3593
refl 6291
law 6295
subst 6293 6254 4520 6294 6296
+ 1193 8
+ 5 3721
= 6298 6299
all 6300
spec 34 283 696
spec 6301 1 6302
spec 3477 117 6303
subst 6290 6291 6282 6297 6304
refl 6286
law 6306
subst 6289 6285 6282 6305 6307
+ 5981 1
+ 17 2373
= 6309 6310
spec 5888 283 5889
spec 6311 3520 6312
subst 6281 6286 6283 6308 6313
subst 6281 6283 6274 6284 6314
+ 3873 118
+ 5981 4141
= 6317 6309
refl 6316
law 6319
subst 6318 118 3520 5437 6320
+ 1 4141
= 6276 6322
refl 6275
law 6324
subst 6323 4154 3873 6106 6325
subst 6278 6316 6279 6321 6326
subst 6278 6279 6274 6315 6327
subst 6277 6275 6274 6328 6325
+ 4520 13
+ 4530 3959
= 6331 1
+ 1 3873
+ 117 6333
+ 5 5981
+ 132 6335
= 6336 1
+ 117 3873
+ 1 6338
+ 132 5981
+ 5 6340
= 6341 8
+ 132 25
= 6343 5885
spec 5447 5 5448
spec 6344 283 6345
refl 6339
law 6347
subst 6342 6338 6273 6346 6348
spec 5447 1 5448
spec 4569 3873 6350
subst 6337 6339 6274 6349 6351
+ 283 13
+ 117 6353
+ 1173 3959
+ 132 6355
= 6356 133
= 6355 1
+ 1 4154
+ 5 4166
= 6360 8
refl 6359
law 6362
subst 6361 4154 3873 6106 6363
spec 3477 5 6303
subst 6358 6359 6333 6364 6365
refl 6354
law 6367
subst 6357 6353 6333 6366 6368
+ 4530 1
+ 132 2373
= 6370 6371
= 4956 5444
all 6373
spec 23 117 696
spec 6374 283 6375
spec 6372 13 6376
subst 6332 6354 6334 6369 6377
subst 6332 6334 6274 6352 6378
+ 4520 8
+ 4530 18
= 6381 6370
refl 6380
law 6383
subst 6382 8 13 4911 6384
+ 1 18
= 6269 6386
refl 6266
law 6388
subst 6387 6254 4520 6294 6389
subst 6272 6380 6330 6385 6390
subst 6272 6330 6274 6379 6391
subst 6272 6274 6275 6329 6392
subst 6271 118 17 5970 6393
subst 6270 4154 132 5960 6394
mp 6267 6268 6395
intro 6396
mp 6265 696 6397
intro 6398
gen 6399
mp 121 696 6400
intro 6401
dne 6402
mp 6259 696 6403
intro 6404
gen 6405
mp 136 696 6406
intro 6407
dne 6408
intro 6409
intro 6410
gen 6411
gen 6412
gen 6413
gen 6414
mp 150 6253 6415
intro 6416
= 4567 17
spec 2370 8 696
+ 283 18
= 6420 1
= 6420 13
= 1 4152
refl 4141
law 6424
subst 6423 4141 117 696 6425
refl 117
law 6427
subst 1142 117 4141 6426 6428
+ 1 3866
+ 4152 5
= 1 6431
= 6431 1
+ 4009 5
= 6434 1
+ 5 1400
spec 32 132 5878
+ 17 4154
= 6438 25
spec 1547 1 1548
refl 4568
law 6441
subst 6439 133 1400 6440 6442
+ 17 1545
= 4010 6444
spec 5888 132 5889
spec 6445 1 6446
subst 6435 4568 6436 6443 6447
subst 6435 6436 6430 6437 6448
= 6431 13
spec 1547 5 1548
refl 4585
law 6452
subst 6450 4141 3866 6451 6453
subst 6433 5909 6430 6449 6454
subst 6432 4585 6430 6455 6453
+ 132 13
+ 283 3959
= 6458 1
+ 5 4152
= 6460 8
refl 6322
law 6462
subst 6461 4141 3866 6451 6463
spec 3478 1 3479
spec 5446 5 6465
subst 6459 6322 6430 6464 6466
= 6420 1545
refl 4567
law 6469
subst 6468 8 13 4911 6470
subst 6421 6457 6430 6467 6471
subst 6421 6430 4585 6456 6472
subst 6422 4141 117 6429 6473
subst 6421 118 17 5970 6474
mp 6418 6419 6475
intro 6476
mp 2372 696 6477
intro 6478
gen 6479
mp 121 696 6480
intro 6481
dne 6482
mp 4073 696 6483
intro 6484
gen 6485
mp 121 696 6486
intro 6487
dne 6488
intro 6489
intro 6490
gen 6491
gen 6492
gen 6493
mp 131 6417 6494
intro 6495
= 4393 1
spec 111 0 696
= 4275 1
subst 6499 5 1 696 4396
mp 6497 6498 6500
intro 6501
intro 6502
gen 6503
gen 6504
mp 116 6496 6505
intro 6506
= 5454 198
spec 105 51 696
= 1 6
subst 6510 198 221 5474 5642
subst 5459 221 198 6511 5456
mp 6508 6509 6512
intro 6513
gen 6514
mp 108 6507 6515
intro 6516
spec 100 1 696
mp 3 6518 2064
intro 6519
gen 6520
mp 103 6517 6521
intro 6522
= 1097 1
spec 95 0 696
mp 6524 6525 5464
intro 6526
gen 6527
mp 98 6523 6528
intro 6529
* 1 0
= 6531 0
spec 90 0 696
mul0 1
law 6534
mp 6532 6533 6535
intro 6536
gen 6537
mp 93 6530 6538
intro 6539
* 69 198
* 5 198
* 17 6542
= 6541 6543
imp 84 6544
all 6545
* 59 0
* 5 6531
= 6547 6548
ind 84
* 69 0
= 6551 1
= 1883 70
= 1 2997
refl 6531
law 6555
subst 6554 6531 0 6535 6556
refl 2997
law 6558
subst 6553 0 6531 6557 6559
= 1 1883
mul0 5
law 6562
subst 6561 2997 0 6563 6559
subst 1123 2997 6548 6560 6564
mul0 59
law 6566
subst 6552 0 6548 6565 6567
mp 6549 6550 6568
* 473 6
= 6570 1
+ 82 69
* 473 5
+ 6573 473
= 6574 1
+ 83 69
* 117 69
+ 6577 473
= 6578 1
+ 59 5
* 17 6580
+ 69 17
* 117 6582
= 6583 247
* 17 6
= 1 6585
mulS 5 1
law 6587
refl 6542
law 6589
subst 6586 6542 6580 6588 6590
refl 6581
law 6592
subst 6584 6580 6542 6591 6593
= 1 6583
* 117 448
+ 6577 247
= 6596 6597
* 132 8
+ 310 312
= 6599 6600
all 6601
spec 74 17 696
spec 6602 59 6603
spec 6598 5 6604
subst 6595 6581 6576 6605 6593
subst 6579 6581 6543 6594 6606
+ 1 473
= 6574 6608
refl 6572
law 6610
subst 6609 82 83 696 6611
subst 6575 6576 6543 6607 6612
mulS 69 1
law 6614
subst 6571 6572 6543 6613 6615
intro 6616
gen 6617
mp 6546 6569 6618
gen 6619
gen 6620
mp 87 6540 6621
intro 6622
* 342 5
= 6624 1
* 1 18
* 5 342
= 6627 1
+ 1406 64
+ 1408 1560
= 6630 1
+ 70 64
+ 153 1560
= 6633 1843
spec 66 1 696
spec 65 5 6635
refl 6632
law 6637
subst 6634 64 59 6636 6638
+ 1 1560
= 6630 6640
spec 65 17 6635
refl 6629
law 6643
subst 6641 1406 70 6642 6644
subst 6631 6632 77 6639 6645
* 5 118
+ 1408 59
= 6647 6648
spec 74 1 696
spec 73 17 6650
spec 6649 5 6651
subst 6628 6629 77 6646 6652
* 342 1
* 1 342
= 6654 6655
spec 66 18 696
spec 6656 1 6657
subst 6625 6626 77 6653 6658
gen 6659
gen 6660
gen 6661
mp 81 6623 6662
intro 6663
* 17 5666
* 17 198
+ 69 6666
= 6665 6667
imp 72 6668
all 6669
* 5 1097
+ 59 2997
= 6671 6672
ind 72
* 17 4393
= 6675 1
= 69 1
+ 59 0
+ 69 0
= 6679 448
refl 6678
law 6681
subst 6680 0 2997 6564 6682
= 1 6679
add0 59
law 6685
subst 6684 6678 59 6686 6682
subst 6677 6678 6672 6683 6687
= 6675 70
refl 6671
law 6690
subst 6689 1097 1 5464 6691
subst 6676 59 6672 6688 6692
mp 6673 6674 6693
* 117 5680
= 6695 1
* 17 9
s 18
* 117 6698
= 6699 1
+ 68 17
* 117 18
+ 6702 117
= 6703 1
+ 71 17
+ 473 153
+ 6706 117
= 6707 1
+ 70 17
+ 69 6709
+ 153 117
+ 473 6711
= 6712 474
* 117 6
= 1 6714
mulS 17 1
law 6716
refl 6666
law 6718
subst 6715 6666 6709 6717 6719
refl 6710
law 6721
subst 6713 6709 6666 6720 6722
+ 6706 1
+ 473 1843
= 6724 6725
+ 2127 1
+ 532 8
= 6727 6728
all 6729
spec 23 69 696
spec 6730 70 6731
spec 6726 17 6732
subst 6708 6710 6667 6723 6733
= 6703 3520
refl 6701
law 6736
subst 6735 68 71 696 6737
subst 6704 6705 6667 6734 6738
mulS 17 8
law 6740
subst 6700 6701 6667 6739 6741
= 6695 247
addS 5 1
law 6744
refl 6665
law 6746
subst 6743 5666 9 6745 6747
subst 6696 6697 6667 6742 6748
intro 6749
gen 6750
mp 6670 6694 6751
gen 6752
gen 6753
mp 75 6664 6754
intro 6755
* 198 5
= 6542 6757
imp 65 6758
all 6759
= 6531 48
ind 65
= 2997 1
= 1 2067
spec 49 1 696
refl 48
law 6766
subst 6764 48 0 6765 6767
subst 6763 0 48 6768 6535
mp 6761 6762 6769
= 6585 1
= 6582 1
+ 64 5
* 6 17
= 1 6774
spec 62 1 696
spec 61 5 6776
refl 6757
law 6778
subst 6775 6757 6773 6777 6779
= 6582 42
refl 6580
law 6782
subst 6781 59 64 696 6783
subst 6772 6773 6757 6780 6784
subst 6771 6580 6757 6785 6588
intro 6786
gen 6787
mp 6760 6770 6788
gen 6789
mp 67 6756 6790
intro 6791
* 6 198
+ 6542 198
= 6793 6794
imp 61 6795
all 6796
+ 6531 0
= 3186 6798
ind 61
= 3190 1
+ 2997 0
= 1 6802
add0 6531
law 6804
refl 6798
law 6806
subst 6803 6798 6531 6805 6807
subst 1123 6531 6798 6808 6557
subst 6801 0 6798 6809 3194
mp 6799 6800 6810
* 173 6
= 6812 1
+ 2407 173
= 6814 1
+ 60 6
+ 69 5
+ 6817 173
= 6818 1
+ 60 5
s 6820
+ 6817 17
s 6822
= 6823 1
+ 6580 1
s 6825
+ 6582 5
s 6827
= 6828 1
+ 6580 198
+ 6582 6
= 6831 5668
refl 6830
law 6833
subst 6832 6580 6542 6591 6834
= 1 6831
addS 6580 1
law 6837
subst 6836 6830 6826 6838 6834
subst 6829 6830 6794 6835 6839
= 6823 198
+ 6817 1
+ 448 5
= 6842 6843
+ 2055 1
+ 474 5
= 6845 6846
all 6847
spec 29 59 696
spec 6848 1 6849
spec 6844 5 6850
refl 6821
law 6852
subst 6841 6820 6825 6851 6853
subst 6824 6826 6794 6840 6854
addS 60 5
law 6856
subst 6819 6821 6794 6855 6857
= 6814 5672
subst 6859 58 60 696 3325
subst 6815 6816 6794 6858 6860
mulS 6 1
law 6862
subst 6813 3323 6794 6861 6863
intro 6864
gen 6865
mp 6797 6811 6866
gen 6867
mp 63 6792 6868
intro 6869
* 51 198
= 6871 198
imp 56 6872
all 6873
* 51 0
= 6875 0
ind 56
mul0 51
law 6878
mp 6876 6877 6879
* 51 6
= 6881 1
+ 55 51
+ 924 51
= 6884 1
+ 55 0
s 6886
+ 924 0
s 6888
= 6889 1
s 55
s 924
= 6892 198
refl 6891
law 6894
subst 6893 55 1 696 6895
= 6889 198
add0 55
law 6898
refl 6887
law 6900
subst 6897 6886 55 6899 6901
subst 6890 6891 198 6896 6902
addS 55 0
law 6904
subst 6885 6887 198 6903 6905
mulS 51 1
law 6907
subst 6882 6883 198 6906 6908
intro 6909
gen 6910
mp 6874 6880 6911
mp 57 6870 6912
intro 6913
= 5343 1
+ 6531 1
+ 2997 5
= 6917 1
= 6917 13
refl 6916
law 6920
subst 6919 6531 0 6535 6921
subst 6918 2 1 2064 6922
mulS 1 0
law 6924
subst 6915 6916 1 6923 6925
gen 6926
mp 54 6914 6927
intro 6928
* 0 198
= 6930 0
imp 49 6931
all 6932
* 0 0
= 6934 0
ind 49
mul0 0
law 6937
mp 6935 6936 6938
* 0 6
= 6940 1
+ 48 0
+ 2067 0
= 6943 1
add0 48
law 6945
subst 6944 48 0 696 6946
mulS 0 1
law 6948
subst 6941 6942 0 6947 6949
intro 6950
gen 6951
mp 6933 6939 6952
mp 50 6929 6953
intro 6954
= 118 25
= 117 17
imp 6956 6957
= 133 8
imp 6959 2146
all 6960
spec 40 17 696
spec 6961 5 6962
spec 6958 1 6963
= 376 1
spec 14 5 5455
subst 6965 13 8 6966 696
subst 4264 42 8 6967 3523
mp 36 6964 6968
intro 6969
gen 6970
gen 6971
gen 6972
mp 47 6955 6973
intro 6974
+ 17 198
= 6976 5666
imp 6977 37
imp 38 6978
all 6979
= 4393 1097
imp 6981 109
ind 38
subst 6499 1097 1 5464 696
subst 548 4393 1 6984 4399
intro 6985
mp 6982 6983 6986
= 5761 9
inj 25 8
law 6989
+ 117 6
= 6991 1
subst 6992 5666 9 6745 696
= 1 6991
addS 17 1
law 6995
refl 6976
law 6997
subst 6994 6976 5761 6996 6998
subst 5764 6976 9 6993 6999
mp 6988 6990 7000
mp 36 696 7001
intro 7002
intro 7003
gen 7004
mp 6980 6987 7005
gen 7006
gen 7007
mp 41 6975 7008
intro 7009
+ 117 18
= 7011 1
+ 342 5
= 7013 1
+ 3959 1
+ 17 118
= 359 7016
spec 5888 17 5889
spec 7017 1 7018
= 7013 13
refl 19
law 7021
subst 7020 18 3959 3969 7022
subst 7014 7015 31 7019 7023
= 1 7013
+ 342 1
+ 117 25
= 7026 7027
spec 4587 5 4588
spec 7028 1 7029
subst 7025 19 20 7030 7022
subst 7012 19 31 7024 7031
gen 7032
gen 7033
gen 7034
mp 35 7010 7035
intro 7036
+ 17 13
+ 140 17
= 1 7039
spec 4587 1 4588
spec 5887 5 7041
refl 26
law 7043
subst 7040 26 7038 7042 7044
= 7011 118
refl 20
law 7047
subst 7046 8 13 4911 7048
subst 7012 7038 26 7045 7049
subst 7014 20 26 7050 7030
gen 7051
gen 7052
gen 7053
mp 30 7037 7054
intro 7055
+ 18 198
+ 17 5666
= 7057 7058
imp 21 7059
all 7060
+ 8 0
+ 5 1097
= 7062 7063
ind 21
+ 18 0
= 7066 1
= 18 25
= 1 4393
refl 1097
law 7070
subst 7069 1097 1 5464 7071
subst 7068 1 1097 7072 4401
add0 8
law 7074
subst 7067 8 7063 7073 7075
mp 7064 7065 7076
+ 342 6
= 7078 1
s 19
s 7013
= 7081 1
s 20
s 7011
= 7084 1
+ 17 9
+ 117 6698
= 7087 118
= 1 5680
subst 7089 5666 9 6745 5738
refl 7086
law 7091
subst 7088 9 5666 7090 7092
= 1 7087
addS 17 8
law 7095
subst 7094 7086 7083 7096 7092
subst 7085 7086 7058 7093 7097
= 7081 198
refl 7080
law 7100
subst 7099 19 20 696 7101
subst 7082 7083 7058 7098 7102
addS 18 1
law 7104
subst 7079 7080 7058 7103 7105
intro 7106
gen 7107
mp 7061 7077 7108
gen 7109
gen 7110
mp 24 7056 7111
intro 7112
+ 198 5
= 5666 7114
imp 14 7115
all 7116
= 1097 2
ind 14
= 1 4946
refl 2
law 7121
subst 7120 2 1 2064 7122
subst 6497 1 2 7123 5464
mp 7118 7119 7124
= 6698 1
s 13
+ 6 17
= 1 7128
spec 11 1 696
spec 10 5 7130
refl 7114
law 7132
subst 7129 7114 7127 7131 7133
= 6698 198
refl 9
law 7136
subst 7135 8 13 696 7137
subst 7126 7127 7114 7134 7138
subst 5681 9 7114 7139 6745
intro 7140
gen 7141
mp 7117 7125 7142
gen 7143
mp 16 7113 7144
intro 7145
+ 6 198
s 5666
= 7147 7148
imp 10 7149
all 7150
+ 198 0
= 7152 5460
ind 10
+ 6 0
= 7155 1
subst 5620 1 1097 7072 5642
add0 198
law 7158
subst 7156 198 5460 7157 7159
mp 7153 7154 7160
+ 173 6
= 7162 1
s 7
s 5682
= 7165 1
s 9
s 6698
= 7168 198
refl 7167
law 7170
subst 7169 9 5666 7090 7171
= 7165 198
refl 7164
law 7174
subst 7173 7 9 696 7175
subst 7166 7167 7148 7172 7176
addS 6 1
law 7178
subst 7163 7164 7148 7177 7179
intro 7180
gen 7181
mp 7151 7161 7182
gen 7183
mp 12 7146 7184
intro 7185
+ 0 198
= 7187 198
imp 3 7188
all 7189
+ 0 0
= 7191 0
ind 3
add0 0
law 7194
mp 7192 7193 7195
+ 0 6
= 7197 1
s 2
s 4946
= 7200 198
refl 7199
law 7202
subst 7201 2 1 696 7203
addS 0 1
law 7205
subst 7198 7199 198 7204 7206
intro 7207
gen 7208
mp 7190 7196 7209
mp 4 7186 7210"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))))) :=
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
