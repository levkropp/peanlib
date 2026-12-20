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
= 1 8
imp 14 10
all 15
imp 16 10
imp 13 17
all 18
all 19"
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
= 59 69
imp 891 89
all 892
imp 893 89
= 69 864
imp 895 89
all 896
imp 897 89
hyp
spec 889 1 899
spec 888 59 900
mp 898 901 899
= 64 59
spec 892 5 899
= 1 69
* 1 17
= 70 906
spec 66 5 899
spec 907 1 908
refl 59
law 910
subst 905 59 64 909 911
mp 903 904 912
intro 913
mp 894 902 914
intro 915
gen 916
gen 917
intro 918
= 17 389
imp 920 89
all 921
imp 922 89
imp 923 89
imp 924 886
imp 886 924
imp 926 89
imp 925 927
spec 873 5 899
mp 925 899 899
intro 930
intro 931
mp 928 929 932
intro 933
dne 934
spec 876 1 899
mp 868 936 899
= 371 17
imp 938 89
all 939
imp 940 89
= 371 117
imp 942 89
all 943
imp 944 89
imp 421 397
imp 945 946
imp 444 397
imp 941 948
all 949
spec 881 359 899
spec 950 5 951
spec 947 1 952
imp 923 941
imp 941 923
imp 955 89
imp 954 956
spec 402 5 899
mp 954 899 899
intro 959
intro 960
mp 957 958 961
intro 962
dne 963
mp 923 964 899
mp 941 953 965
mp 444 966 899
mp 397 937 967
intro 968
mp 924 935 969
intro 970
intro 971
gen 972
gen 973
mp 890 919 974
intro 975
= 450 17
imp 977 89
all 978
imp 979 89
= 571 117
imp 981 89
all 982
imp 983 89
* 132 59
= 985 17
spec 982 59 899
* 477 69
= 988 1
* 448 1
* 477 17
* 991 5
= 992 1
= 992 64
refl 990
law 995
subst 994 448 117 899 996
subst 993 315 17 899 997
= 1 992
* 991 1
* 477 70
= 1000 1001
* 735 1
* 734 59
= 1003 1004
all 1005
spec 86 132 899
spec 1006 5 1007
spec 1002 1 1008
subst 999 990 985 1009 996
subst 989 990 17 998 1010
mp 986 987 1011
intro 1012
mp 984 899 1013
intro 1014
gen 1015
mp 412 899 1016
intro 1017
dne 1018
mp 980 899 1019
intro 1020
gen 1021
mp 412 899 1022
intro 1023
dne 1024
intro 1025
intro 1026
gen 1027
gen 1028
gen 1029
mp 882 976 1030
intro 1031
spec 873 1 899
mp 870 899 899
intro 1034
intro 1035
mp 872 1033 1036
intro 1037
dne 1038
mp 868 1039 899
spec 402 1 899
mp 399 899 899
intro 1042
intro 1043
mp 401 1041 1044
intro 1045
dne 1046
mp 397 1047 899
mp 393 1040 1048
intro 1049
intro 1050
gen 1051
mp 877 1032 1052
intro 1053
imp 360 196
+ 849 1
= 1056 17
imp 1057 89
imp 370 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 366 1063
imp 1064 89
imp 1055 1065
imp 1066 89
imp 1067 89
all 1068
spec 311 1 899
spec 310 359 1070
imp 360 333
= 372 117
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 370 1077
imp 1078 89
imp 366 1079
imp 1080 89
imp 1072 1081
imp 1082 89
imp 1083 89
all 1084
imp 824 89
all 1086
imp 1087 89
spec 354 5 899
spec 1088 359 1089
= 117 864
imp 1091 89
all 1092
imp 1093 89
= 17 850
spec 1092 5 899
* 359 17
+ 1097 51
= 1 1098
= 1098 1
imp 360 271
+ 1097 1
= 1102 117
imp 1103 89
imp 370 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 366 1109
imp 1110 89
imp 1101 1111
imp 1112 89
imp 360 270
* 359 117
+ 1115 1
= 1116 132
imp 1117 89
imp 370 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 366 1123
imp 1124 89
imp 1114 1125
imp 1126 89
imp 360 313
= 372 132
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 370 1133
imp 1134 89
imp 366 1135
imp 1136 89
imp 1128 1137
imp 1138 89
imp 1139 1103
imp 1127 1140
= 1102 477
imp 1142 89
imp 370 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 366 1148
imp 1149 89
imp 1101 1150
imp 1151 89
= 1 132
imp 360 1153
= 372 477
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 370 1159
imp 1160 89
imp 366 1161
imp 1162 89
imp 1154 1163
imp 1164 89
= 1056 132
imp 1165 1166
imp 1152 1167
all 1168
= 282 734
imp 1170 89
imp 280 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 276 1176
imp 1177 89
imp 272 1178
imp 1179 89
= 1 477
imp 270 1181
= 316 734
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 255 1187
imp 1188 89
imp 276 1189
imp 1190 89
imp 1182 1191
imp 1192 89
= 256 477
imp 1193 1194
imp 1180 1195
all 1196
all 1197
spec 542 17 899
spec 1198 359 1199
spec 1169 5 1200
spec 1141 1 1201
mp 1113 1202 899
mp 1083 1203 899
= 1098 1102
imp 1139 384
= 117 389
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1206
imp 1211 1212
imp 1212 1211
imp 1214 89
imp 1213 1215
spec 847 17 899
mp 1213 899 899
intro 1218
intro 1219
mp 1216 1217 1220
intro 1221
dne 1222
mp 1211 1223 899
spec 1206 1 1224
mp 1083 1225 899
refl 1
law 1227
subst 361 1 51 1226 1228
refl 850
law 1230
subst 1205 51 1 1229 1231
subst 1100 1056 17 1204 1232
subst 1099 850 17 1233 1231
mp 1095 1096 1234
intro 1235
mp 1094 899 1236
intro 1237
gen 1238
mp 1085 1090 1239
intro 1240
dne 1241
mp 886 899 1242
intro 1243
gen 1244
mp 1069 1071 1245
intro 1246
dne 1247
intro 1248
mp 869 899 1249
refl 5
law 1251
subst 333 5 864 899 1252
spec 862 1 899
subst 840 864 5 1253 1254
mp 924 899 1255
intro 1256
gen 1257
mp 867 899 1258
intro 1259
dne 1260
intro 1261
mp 870 1250 1262
intro 1263
gen 1264
mp 874 1054 1265
intro 1266
spec 856 1 899
imp 861 855
imp 855 861
imp 1270 89
imp 1269 1271
spec 402 864 899
mp 1269 899 899
intro 1274
intro 1275
mp 1272 1273 1276
intro 1277
dne 1278
mp 861 1279 899
mp 855 1268 1280
intro 1281
gen 1282
mp 863 1267 1283
intro 1284
= 371 1098
imp 1286 89
spec 853 5 899
spec 1287 1 1288
mp 851 1289 899
mp 89 899 1290
intro 1291
gen 1292
mp 853 899 1293
intro 1294
dne 1295
intro 1296
gen 1297
mp 857 1285 1298
intro 1299
imp 209 89
s 1098
+ 1302 1
= 1303 1098
imp 1304 89
all 1305
imp 1306 89
spec 186 850 899
+ 1098 1
= 1309 1098
imp 1310 89
all 1311
imp 1312 89
+ 1115 51
s 1314
+ 1315 1
= 1316 1314
imp 1317 89
all 1318
imp 1319 89
+ 1314 1
= 1321 5
imp 1322 89
all 1323
imp 1324 89
= 1316 5
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1320 1330
* 359 132
+ 1332 51
s 1333
+ 1334 1
= 1335 17
imp 1336 89
all 1337
imp 1338 89
= 1335 5
imp 1340 89
all 1341
imp 1342 89
imp 113 1343
imp 1339 1344
all 1345
s 850
spec 130 1347 899
spec 1346 850 1348
spec 1331 850 1349
* 359 173
+ 1351 1
= 1352 1098
imp 1353 89
all 1354
imp 1355 89
= 1303 1351
imp 1357 89
all 1358
imp 1359 89
* 359 233
= 1316 1361
imp 1362 89
all 1363
imp 1364 89
+ 1361 1
= 1366 5
imp 1367 89
all 1368
imp 1369 89
imp 1370 1329
imp 1365 1371
* 359 6
spec 1346 1373 1348
spec 1372 850 1374
= 1347 1373
= 1302 1
imp 1377 1329
spec 115 1347 899
spec 1378 1373 1379
+ 5 5
+ 51 1381
+ 51 1382
= 1 1351
= 1351 1
+ 51 51
+ 51 5
* 1386 1387
+ 51 17
* 1386 1389
= 1390 1
+ 1387 1387
+ 1389 1389
= 1393 1
+ 5 1387
+ 51 1395
+ 17 1389
+ 51 1397
= 1398 221
+ 17 221
+ 51 25
= 1400 1401
+ 117 8
+ 5 118
= 1403 1404
all 1405
spec 34 5 899
spec 1406 51 1407
spec 1402 5 1408
refl 1396
law 1410
subst 1399 1395 1382 1409 1411
+ 1389 1
= 1413 1401
+ 1387 1
+ 51 8
= 1415 1416
all 1417
spec 23 51 899
spec 1418 5 1419
spec 1414 1387 1420
subst 1394 1396 1383 1412 1421
* 51 1387
+ 1423 1423
* 51 1389
+ 1425 1425
= 1426 1
+ 1387 1423
+ 1389 1425
= 1429 1413
= 1425 1
* 51 51
* 51 5
+ 1432 1433
* 51 17
+ 1432 1435
= 1436 1
+ 51 1433
+ 51 1435
= 1439 221
spec 56 5 899
refl 1438
law 1442
subst 1440 1433 5 1441 1443
+ 1 1435
= 1436 1445
spec 56 51 899
refl 1434
law 1448
subst 1446 1432 51 1447 1449
subst 1437 1438 1387 1444 1450
* 51 221
+ 1432 55
= 1452 1453
* 51 8
+ 1433 55
= 1455 1456
all 1457
spec 74 51 899
spec 1458 51 1459
spec 1454 5 1460
subst 1431 1434 1387 1451 1461
refl 1428
law 1463
subst 1430 1423 1387 1462 1464
+ 1 1425
= 1426 1466
refl 1424
law 1468
subst 1467 1423 1387 1462 1469
subst 1427 1428 1392 1465 1470
* 1386 1
+ 55 55
= 1472 1473
* 1387 1
+ 55 59
= 1475 1476
all 1477
spec 80 51 899
spec 1478 51 1479
spec 1474 1387 1480
subst 1391 1424 1392 1471 1481
subst 1391 1392 1383 1422 1482
* 1386 6
* 1386 173
= 1485 1472
= 173 1
+ 5 51
= 25 42
spec 15 5 899
spec 1489 51 1490
+ 17 51
= 1 1492
= 1492 1
+ 5 0
s 1495
+ 17 0
s 1497
= 1498 198
add0 5
law 1500
refl 1496
law 1502
subst 1499 1495 5 1501 1503
addS 5 0
law 1505
subst 1494 1496 6 1504 1506
refl 1488
law 1508
subst 1493 1488 6 1507 1509
subst 1487 1488 1387 1491 1510
refl 1484
law 1512
subst 1486 6 1387 1511 1513
* 1 173
= 1351 1515
= 1 1386
= 1386 1
+ 51 0
s 1519
= 1520 198
add0 51
law 1522
refl 1520
law 1524
subst 1521 1519 51 1523 1525
addS 51 0
law 1527
subst 1518 1520 359 1526 1528
refl 1386
law 1530
subst 1517 1386 359 1529 1531
refl 1373
law 1533
subst 1516 359 1386 1532 1534
subst 1385 1484 1388 1514 1535
subst 1385 1388 1383 1483 1536
subst 1384 1373 1383 1537 1534
+ 1382 51
+ 17 17
+ 51 1540
+ 1541 51
= 1542 1
+ 1381 51
+ 51 1544
+ 1540 51
+ 51 1546
= 1547 221
= 1546 1
+ 5 1488
+ 17 1492
= 1551 25
refl 1550
law 1553
subst 1552 1488 1387 1491 1554
+ 1540 1
+ 17 25
= 1556 1557
= 164 1403
all 1559
spec 23 5 899
spec 1560 5 1561
spec 1558 51 1562
subst 1549 1550 1395 1555 1563
subst 1549 1395 1382 1409 1564
refl 1545
law 1566
subst 1548 1544 1382 1565 1567
+ 1541 1
+ 51 1556
= 1569 1570
spec 1418 1381 1419
spec 1571 51 1572
subst 1543 1545 1383 1568 1573
s 1382
= 1 1542
+ 1382 0
s 1577
+ 1541 0
s 1579
= 1580 198
add0 1382
law 1582
refl 1578
law 1584
subst 1581 1577 1382 1583 1585
addS 1382 0
law 1587
subst 1543 1578 1575 1586 1588
refl 1539
law 1590
subst 1576 1539 1575 1589 1591
= 1302 198
+ 1 51
= 1098 1594
= 1097 1
* 1386 5
* 1386 17
= 1598 1
+ 1433 1433
+ 1435 1435
= 1601 1
+ 5 1433
+ 17 1435
= 1604 25
refl 1603
law 1606
subst 1605 1433 5 1441 1607
= 1601 1445
refl 1600
law 1610
subst 1609 1433 5 1441 1611
subst 1602 1603 1381 1608 1612
spec 1474 5 1480
subst 1599 1600 1381 1613 1614
= 1097 906
refl 849
law 1617
subst 1616 359 1386 1532 1618
subst 1596 1597 1381 1615 1619
subst 1595 849 1381 1620 1231
subst 1100 1544 1382 1565 1621
refl 1347
law 1623
subst 1593 850 1382 1622 1624
subst 1377 1575 1539 1592 1625
subst 1377 1539 1383 1574 1626
subst 1377 1383 1373 1538 1627
mp 1376 1380 1628
mp 1360 1375 1629
= 1056 1098
imp 1631 89
all 1632
imp 1633 89
= 1352 849
imp 1635 89
all 1636
imp 1637 89
= 1366 1097
imp 1639 89
all 1640
imp 1641 89
= 1102 5
imp 1643 89
all 1644
imp 1645 89
imp 1646 1370
imp 1642 1647
* 359 475
+ 1649 1
= 1650 17
imp 1651 89
all 1652
imp 1653 89
= 1650 5
imp 1655 89
all 1656
imp 1657 89
imp 113 1658
imp 1654 1659
all 1660
spec 130 1373 899
spec 1661 371 1662
spec 1648 850 1663
+ 359 1
= 1665 359
imp 1666 89
all 1667
imp 1668 89
= 498 5
imp 1670 89
all 1671
imp 1672 89
= 1366 849
imp 1674 89
all 1675
imp 1676 89
imp 1673 1677
imp 1669 1678
= 1102 849
imp 1680 89
all 1681
imp 1682 89
imp 113 1683
imp 1669 1684
all 1685
= 1665 117
imp 1687 89
all 1688
imp 1689 89
= 1102 153
imp 1691 89
all 1692
imp 1693 89
imp 113 1694
imp 1690 1695
all 1696
all 1697
spec 162 359 899
spec 1698 359 1699
spec 1686 6 1700
spec 1679 1 1701
spec 97 359 899
mp 1669 1702 1703
spec 473 1 899
spec 472 5 1705
mp 1301 1706 899
mp 191 1704 1707
mp 1638 1664 1708
= 849 1
imp 1710 1646
spec 115 371 899
spec 1711 850 1712
mp 851 1713 899
mp 1634 1709 1714
mp 1356 1630 1715
mp 1307 1350 1716
spec 97 850 899
mp 1313 1717 1718
mp 1307 1308 1719
mp 89 899 1720
intro 1721
s 1097
+ 1723 1
= 1724 1097
imp 1725 89
all 1726
imp 1727 89
spec 186 849 899
= 1102 1097
imp 1730 89
all 1731
imp 1732 89
s 1115
+ 1734 1
= 1735 1115
imp 1736 89
all 1737
imp 1738 89
= 1116 5
imp 1740 89
all 1741
imp 1742 89
= 1735 5
imp 1744 89
all 1745
imp 1746 89
imp 1743 1747
imp 1739 1748
s 1332
+ 1750 1
= 1751 17
imp 1752 89
all 1753
imp 1754 89
= 1751 5
imp 1756 89
all 1757
imp 1758 89
imp 113 1759
imp 1755 1760
all 1761
s 849
spec 130 1763 899
spec 1762 849 1764
spec 1749 849 1765
= 1056 1097
imp 1767 89
all 1768
imp 1769 89
= 1724 849
imp 1771 89
all 1772
imp 1773 89
= 1735 1097
imp 1775 89
all 1776
imp 1777 89
imp 1646 1747
imp 1778 1779
spec 1762 371 1764
spec 1780 849 1781
= 1763 371
= 1723 1
imp 1784 1747
spec 115 1763 899
spec 1785 371 1786
= 1 849
refl 371
law 1789
subst 1788 371 850 899 1790
subst 1099 850 1382 1622 1231
s 1381
= 1 1546
+ 1381 0
s 1795
+ 1540 0
s 1797
= 1798 198
add0 1381
law 1800
refl 1796
law 1802
subst 1799 1795 1381 1801 1803
addS 1381 0
law 1805
subst 1549 1796 1793 1804 1806
refl 1544
law 1808
subst 1794 1544 1793 1807 1809
= 1723 198
refl 1763
law 1812
subst 1811 849 1381 1620 1813
subst 1784 1793 1544 1810 1814
subst 1784 1544 1382 1565 1815
subst 1784 1382 850 1792 1816
subst 1784 850 371 1791 1817
mp 1783 1787 1818
mp 1774 1782 1819
spec 1686 1 1700
spec 1685 5 1821
mp 1669 1822 1703
mp 209 1823 899
mp 1770 1820 1824
mp 1728 1766 1825
spec 97 849 899
mp 1733 1826 1827
mp 1728 1729 1828
mp 89 899 1829
intro 1830
mp 1301 1722 1831
intro 1832
dne 1833
intro 1834
gen 1835
gen 1836
mp 854 1300 1837
intro 1838
imp 1083 385
spec 387 5 899
spec 1840 1 1841
mp 383 1842 899
mp 955 899 899
intro 1844
intro 1845
mp 957 958 1846
intro 1847
dne 1848
imp 196 941
imp 941 196
imp 1851 89
imp 1850 1852
imp 196 945
imp 945 196
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1083 1858
= 70 132
imp 1860 89
all 1861
imp 1862 89
imp 196 1863
imp 1863 196
imp 1865 89
imp 1864 1866
imp 1867 89
imp 824 1868
all 1869
spec 802 5 899
spec 1870 359 1871
spec 1859 1 1872
mp 383 1873 899
mp 1850 899 899
intro 1875
intro 1876
mp 1853 1874 1877
intro 1878
dne 1879
mp 196 1880 899
mp 941 1849 1881
mp 923 899 1882
intro 1883
mp 197 1843 1884
intro 1885
gen 1886
intro 1887
mp 843 899 1888
imp 383 89
all 1890
spec 354 1 899
spec 353 359 1892
= 0 51
= 221 51
imp 1895 89
all 1896
imp 1897 89
= 0 1
imp 1899 89
imp 225 1900
spec 194 0 899
spec 1901 51 1902
spec 231 0 899
mp 1898 1903 1904
imp 1083 384
spec 1906 1 899
mp 383 1907 899
imp 1083 196
all 1909
imp 923 1910
imp 1910 923
imp 1912 89
imp 1911 1913
spec 838 5 899
mp 1911 899 899
intro 1916
intro 1917
mp 1914 1915 1918
intro 1919
dne 1920
mp 923 1921 899
spec 1909 1 1922
mp 383 1923 899
subst 361 1 0 1924 1228
subst 1899 1 51 1908 1925
mp 1894 1905 1926
mp 89 899 1927
intro 1928
gen 1929
mp 1891 1893 1930
intro 1931
dne 1932
intro 1933
intro 1934
mp 844 1889 1935
intro 1936
gen 1937
mp 848 1839 1938
intro 1939
+ 17 849
+ 0 371
= 1941 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
+ 117 69
+ 0 70
= 1950 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 350 196
all 1959
imp 225 1960
imp 1958 1961
spec 830 1 899
spec 829 0 1963
spec 1962 359 1964
imp 397 1949
spec 600 359 899
spec 1966 1 1967
mp 398 899 899
intro 1969
intro 1970
mp 401 1041 1971
intro 1972
dne 1973
mp 393 1974 899
mp 397 1968 1975
mp 1949 1965 1976
= 1386 359
spec 364 51 899
= 1 359
refl 359
law 1981
subst 1980 359 1386 1532 1982
mp 1978 1979 1983
intro 1984
mp 366 1977 1985
intro 1986
mp 834 899 1987
imp 1949 397
spec 446 359 899
spec 1989 1 1990
+ 117 849
= 1992 1942
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
+ 132 849
+ 17 371
= 2000 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
spec 1909 1 899
mp 383 2009 899
+ 117 371
= 1941 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 1992 2001
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 2018
all 2026
spec 470 359 899
spec 2027 1 2028
spec 2026 5 2029
+ 132 371
= 1941 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 1083 2038
+ 477 315
= 432 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 824 2047
all 2048
spec 554 5 899
spec 2049 359 2050
spec 2039 1 2051
mp 383 2052 899
mp 2018 2030 2053
subst 2008 1 0 2010 2054
mp 1999 899 2055
intro 2056
gen 2057
mp 1891 1893 2058
intro 2059
dne 2060
mp 1949 1991 2061
mp 397 1047 2062
intro 2063
mp 835 1988 2064
intro 2065
gen 2066
mp 839 1940 2067
intro 2068
= 498 17
imp 2070 89
all 2071
imp 2072 89
= 174 132
imp 2074 89
all 2075
imp 2076 89
imp 280 109
imp 2077 2078
imp 657 2079
all 2080
spec 647 5 899
spec 2081 1 2082
spec 645 17 2083
+ 477 153
= 2085 544
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
+ 734 450
= 449 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
+ 734 448
= 2101 451
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 458
imp 2100 2109
+ 132 735
+ 117 737
= 2111 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
+ 117 735
+ 17 737
= 2120 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
= 2111 2121
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2128 2135
imp 2119 2136
all 2137
all 2138
spec 669 5 899
spec 2139 1 2140
spec 667 117 2141
spec 2110 17 2142
imp 270 1153
= 316 477
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 255 2149
imp 2150 89
imp 276 2151
imp 2152 89
imp 2144 2153
imp 2154 89
= 459 2093
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2155 2162
imp 271 1181
= 339 734
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 338 2169
imp 2170 89
imp 303 2171
imp 2172 89
imp 2164 2173
imp 2174 89
v n7
+ 2176 315
= 432 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2175 2184
all 2185
spec 554 117 899
spec 2186 5 2187
spec 2163 1 2188
mp 824 2189 899
mp 2047 2143 2190
mp 2092 2191 899
mp 551 2084 2192
mp 821 899 899
intro 2194
intro 2195
mp 823 899 2196
intro 2197
dne 2198
= 221 233
imp 2200 89
all 2201
imp 2202 89
= 221 475
imp 2204 89
all 2205
imp 2206 89
= 476 5
imp 2208 89
all 2209
imp 2210 89
imp 2211 225
imp 2207 2212
imp 113 225
imp 303 2214
all 2215
spec 130 51 899
spec 2216 173 2217
spec 2213 5 2218
= 2 117
imp 2220 89
all 2221
imp 2222 89
imp 102 231
spec 180 0 899
spec 2224 17 2225
spec 102 17 899
mp 2223 2226 2227
mp 2203 2219 2228
mp 2073 2229 899
mp 303 2199 2230
mp 338 899 899
intro 2232
intro 2233
mp 819 2231 2234
intro 2235
dne 2236
mp 338 2193 2237
mp 2073 2238 899
intro 2239
gen 2240
intro 2241
intro 2242
gen 2243
gen 2244
gen 2245
mp 831 2069 2246
intro 2247
+ 132 153
= 2249 433
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
+ 0 450
= 459 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 421
spec 446 5 899
spec 2265 17 2266
+ 477 448
= 2268 451
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
+ 17 568
= 2276 581
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 657 2283
all 2284
spec 470 5 899
spec 2285 1 2286
spec 468 17 2287
+ 477 450
= 459 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 327 2296
imp 271 1153
= 339 477
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 338 2303
imp 2304 89
imp 303 2305
imp 2306 89
imp 2298 2307
imp 2308 89
+ 734 315
= 432 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2309 2317
all 2318
spec 554 17 899
spec 2319 5 2320
spec 2297 1 2321
mp 350 2322 899
mp 551 2288 2323
subst 2275 1 0 899 2324
mp 2256 2267 2325
intro 2326
mp 795 899 2327
imp 270 196
= 316 0
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 255 2334
imp 2335 89
imp 276 2336
imp 2337 89
imp 2329 2338
imp 2339 89
imp 2340 89
all 2341
imp 787 89
all 2343
imp 2344 89
spec 354 0 899
spec 2345 5 2346
= 117 0
imp 2348 196
= 221 132
imp 2350 89
all 2351
imp 2352 89
+ 450 5
= 2354 0
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 280 2359
imp 2360 89
imp 2353 2361
imp 2362 89
imp 2349 2363
imp 2364 89
imp 2365 196
spec 789 17 899
spec 2366 1 2367
mp 2340 2368 899
= 2268 2257
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 109
imp 109 2376
imp 2378 89
imp 2377 2379
= 17 132
imp 2348 2381
= 498 132
imp 2383 89
all 2384
imp 2385 89
+ 450 117
= 2387 477
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 2353 2394
imp 2395 89
imp 2382 2396
imp 2397 89
+ 734 568
+ 0 571
= 2399 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 519
imp 519 2407
imp 2409 89
imp 2408 2410
imp 2411 89
imp 2365 2412
imp 2398 2413
= 5 477
imp 698 2415
= 709 734
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 708 2421
imp 2422 89
imp 704 2423
imp 2424 89
imp 2416 2425
imp 2426 89
imp 698 196
= 722 0
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 512 2433
imp 2434 89
imp 704 2435
imp 2436 89
imp 2428 2437
imp 2438 89
+ 2176 735
+ 0 737
= 2440 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 109
imp 109 2448
imp 2450 89
imp 2449 2451
imp 2452 89
imp 2439 2453
imp 2427 2454
all 2455
= 477 0
= 5 734
imp 2457 2458
= 221 734
imp 2460 89
all 2461
imp 2462 89
= 174 734
imp 2464 89
all 2465
imp 2466 89
+ 737 17
= 2468 2176
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
imp 2463 2475
imp 2476 89
imp 2459 2477
imp 2478 89
imp 2457 333
= 7 734
imp 2481 89
all 2482
imp 2483 89
+ 737 5
= 2485 117
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2463 2492
imp 2493 89
imp 2480 2494
imp 2495 89
v n8
* 2176 5
+ 2497 2498
* 2176 1
+ 132 2500
= 2499 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 109
imp 109 2508
imp 2510 89
imp 2509 2511
imp 2512 89
imp 2496 2513
imp 2479 2514
all 2515
all 2516
= 734 0
imp 2518 699
= 221 2176
imp 2520 89
all 2521
imp 2522 89
= 174 2176
imp 2524 89
all 2525
imp 2526 89
+ 2500 17
= 2528 132
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2523 2535
imp 2536 89
imp 2519 2537
imp 2538 89
imp 2518 333
= 7 2176
imp 2541 89
all 2542
imp 2543 89
+ 2500 5
= 2545 117
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2523 2552
imp 2553 89
imp 2540 2554
imp 2555 89
* 2497 5
+ 477 2557
* 2497 1
+ 132 2559
= 2558 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 109
imp 109 2567
imp 2569 89
imp 2568 2570
imp 2571 89
imp 2556 2572
imp 2539 2573
all 2574
all 2575
all 2576
spec 756 17 899
spec 2577 117 2578
spec 2517 0 2579
spec 2456 5 2580
spec 2414 1 2581
mp 770 2582 899
mp 2340 2583 899
mp 2377 899 899
intro 2585
intro 2586
mp 2380 2584 2587
intro 2588
dne 2589
= 315 132
imp 2591 89
all 2592
imp 2593 89
= 450 5
imp 2595 89
all 2596
imp 2597 89
= 2276 2400
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2598 2605
spec 600 17 899
spec 2606 117 2607
mp 2594 2608 899
mp 2376 2590 2609
subst 519 1 0 2369 2610
mp 271 899 2611
intro 2612
gen 2613
mp 2342 2347 2614
intro 2615
dne 2616
intro 2617
mp 796 2328 2618
intro 2619
intro 2620
gen 2621
gen 2622
gen 2623
mp 803 2248 2624
intro 2625
= 0 0
imp 271 2627
+ 70 0
= 2629 0
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 303 2634
imp 2635 89
imp 303 2636
imp 2637 89
imp 2628 2638
imp 2639 89
= 759 0
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 642 2645
imp 2646 89
imp 276 2647
imp 2648 89
imp 272 2649
imp 2650 89
imp 2340 109
imp 2651 2652
imp 2348 271
+ 450 17
= 2655 0
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2077 2660
imp 2661 89
imp 2353 2662
imp 2663 89
imp 2654 2664
imp 2665 89
imp 2365 109
imp 2666 2667
all 2668
all 2653
all 2670
spec 775 0 899
spec 2671 5 2672
spec 2669 1 2673
spec 2653 0 2674
mp 787 2675 899
refl 0
law 2677
intro 2678
mp 2628 899 2679
mp 303 899 899
* 5 0
+ 2682 0
= 2683 0
spec 2631 0 899
* 17 0
+ 2686 0
= 2687 1
+ 0 0
add0 0
law 2690
+ 1 0
= 2687 2692
mul0 5
law 2694
refl 2683
law 2696
subst 2693 2682 0 2695 2697
subst 2688 2689 0 2691 2698
mp 2684 2685 2699
intro 2700
mp 2633 2681 2701
intro 2702
intro 2703
mp 2637 2680 2704
intro 2705
mp 2640 2676 2706
intro 2707
gen 2708
gen 2709
mp 790 2626 2710
intro 2711
imp 270 89
imp 2386 761
imp 2714 89
= 2655 477
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2077 2720
imp 2721 89
= 117 17
imp 502 2717
imp 2724 89
imp 2723 89
imp 109 2726
= 476 477
imp 2728 89
all 2729
imp 2730 89
+ 448 117
= 2732 477
imp 2733 89
imp 2731 2734
imp 2735 89
+ 478 1
= 2737 734
imp 2738 89
all 2739
imp 2740 89
+ 991 132
= 2742 734
imp 2743 89
imp 2741 2744
imp 2745 89
+ 568 1
= 2747 734
imp 2748 89
imp 2484 2749
imp 2750 89
= 132 1
imp 2752 89
imp 37 2753
imp 2754 89
imp 2751 2755
imp 2746 2756
s 734
+ 2758 1
= 2759 2176
imp 2760 89
all 2761
imp 2762 89
* 734 117
+ 2764 477
= 2765 2176
imp 2766 89
imp 2763 2767
imp 2768 89
+ 735 1
= 2770 2176
imp 2771 89
imp 2544 2772
imp 2773 89
= 477 1
imp 2775 89
imp 518 2776
imp 2777 89
imp 2774 2778
imp 2769 2779
all 2780
= 498 2497
imp 2782 89
all 2783
imp 2784 89
* 2176 132
+ 2786 17
= 2787 2497
imp 2788 89
imp 2785 2789
imp 2790 89
= 7 2497
imp 2792 89
all 2793
imp 2794 89
+ 2498 1
= 2796 2497
imp 2797 89
imp 2795 2798
imp 2799 89
= 132 5
imp 2801 520
imp 2802 89
imp 2800 2803
imp 2791 2804
all 2805
all 2806
v n9
= 498 2808
imp 2809 89
all 2810
imp 2811 89
* 2497 117
+ 2813 17
= 2814 2808
imp 2815 89
imp 2812 2816
imp 2817 89
= 7 2808
imp 2819 89
all 2820
imp 2821 89
+ 2557 1
= 2823 2808
imp 2824 89
imp 2822 2825
imp 2826 89
imp 2827 522
imp 2818 2828
all 2829
all 2830
all 2831
v n10
= 504 2833
imp 2834 89
imp 502 2835
imp 2836 89
= 513 2833
imp 2838 89
imp 512 2839
imp 2840 89
imp 2841 522
imp 2837 2842
all 2843
all 2844
all 2845
all 2846
spec 529 477 899
spec 2847 132 2848
spec 2832 5 2849
spec 2807 117 2850
spec 2781 1 2851
spec 2757 17 2852
mp 2736 2853 899
mp 2725 2854 899
mp 2723 899 899
intro 2856
intro 2857
mp 2727 2855 2858
intro 2859
dne 2860
intro 2861
mp 502 899 899
mp 2716 2863 899
intro 2864
mp 2725 2862 2865
mp 2723 899 2866
intro 2867
gen 2868
mp 2718 899 2869
intro 2870
dne 2871
intro 2872
mp 2719 899 899
intro 2874
intro 2875
mp 2721 899 2876
intro 2877
dne 2878
mp 2719 2873 2879
intro 2880
mp 2077 899 899
intro 2882
intro 2883
mp 2721 899 2884
intro 2885
dne 2886
mp 2077 2881 2887
intro 2888
= 5 132
imp 2348 2890
imp 2353 2722
imp 2892 89
imp 2891 2893
mp 2892 899 899
intro 2895
intro 2896
mp 2894 899 2897
intro 2898
dne 2899
= 0 117
imp 2901 89
= 2 132
imp 2903 89
all 2904
imp 2905 89
imp 1900 225
imp 102 2907
spec 215 0 899
spec 2908 117 2909
spec 102 117 899
mp 2906 2910 2911
subst 196 0 117 899 2678
mp 2348 899 2913
intro 2914
mp 2902 2912 2915
mp 2353 2900 2916
mp 2722 2889 2917
intro 2918
mp 2386 899 899
mp 760 2920 899
intro 2921
mp 2715 2919 2922
mp 37 899 2923
intro 2924
gen 2925
mp 762 899 2926
intro 2927
dne 2928
intro 2929
mp 763 899 899
intro 2931
intro 2932
mp 765 899 2933
intro 2934
dne 2935
mp 763 2930 2936
intro 2937
mp 642 899 899
intro 2939
intro 2940
mp 765 899 2941
intro 2942
dne 2943
mp 642 2938 2944
intro 2945
mp 767 899 899
intro 2947
intro 2948
mp 769 899 2949
intro 2950
dne 2951
= 0 17
imp 2953 89
spec 2908 17 2909
mp 2223 2955 2227
subst 196 0 17 899 2678
mp 270 899 2957
intro 2958
mp 2954 2956 2959
mp 276 2952 2960
mp 766 2946 2961
mp 109 899 2962
intro 2963
mp 314 899 899
intro 2965
intro 2966
mp 326 899 2967
intro 2968
dne 2969
mp 270 2970 899
subst 361 1 117 2971 1228
mp 758 899 899
intro 2973
intro 2974
mp 769 899 2975
intro 2976
dne 2977
mp 270 2978 899
subst 519 117 1 2972 2979
mp 109 899 2980
intro 2981
mp 2713 2964 2982
intro 2983
dne 2984
intro 2985
intro 2986
gen 2987
gen 2988
gen 2989
gen 2990
mp 776 2712 2991
intro 2992
imp 698 89
+ 132 2498
+ 17 2500
= 2995 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
= 498 734
imp 3004 89
all 3005
imp 3006 89
imp 2484 519
imp 3007 3008
imp 3003 3009
+ 117 2557
+ 17 2559
= 3011 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2544 109
imp 2527 3020
imp 3019 3021
all 3022
spec 647 132 899
spec 3023 5 3024
spec 3010 1 3025
= 736 2121
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
+ 477 737
= 2120 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
+ 734 2500
= 2995 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
+ 734 2498
= 3050 2996
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 3003
imp 3049 3058
+ 117 2559
= 2558 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 2558 3012
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3019 3074
imp 3067 3075
all 3076
* 2808 5
+ 132 3078
* 2808 1
+ 117 3080
= 3079 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
+ 117 3078
+ 17 3080
= 3089 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
= 3079 3090
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3097 3104
imp 3088 3105
all 3106
all 3107
spec 669 132 899
spec 3108 5 3109
spec 3077 117 3110
spec 3059 1 3111
imp 2457 1153
= 2485 477
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 2484 3118
imp 3119 89
imp 2463 3120
imp 3121 89
imp 3113 3122
imp 3123 89
+ 17 2498
= 3125 3042
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3124 3132
spec 2186 132 2187
spec 3133 5 3134
mp 720 3135 899
mp 3041 3112 3136
+ 477 2500
= 3050 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
+ 477 2498
= 3146 2996
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 3057
imp 3145 3154
+ 2176 2557
= 3156 3060
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 3156 3012
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3019 3170
imp 3163 3171
all 3172
spec 3108 117 3109
spec 3173 17 3174
spec 3155 1 3175
mp 745 3176 899
+ 17 735
= 3178 738
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
+ 117 2498
= 3186 2996
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
+ 117 2500
= 3125 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3193 3201
+ 17 2557
= 3203 3060
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3019 3210
all 3211
spec 470 132 899
spec 3212 1 3213
spec 3202 17 3214
imp 2457 313
= 2485 132
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 2484 3221
imp 3222 89
imp 2463 3223
imp 3224 89
imp 3216 3225
imp 3226 89
= 3125 3138
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3227 3234
spec 2319 132 2320
spec 3235 1 3236
mp 733 3237 899
mp 3185 3215 3238
mp 2135 3177 3239
mp 3033 3137 3240
mp 2128 3026 3241
mp 717 899 899
intro 3243
intro 3244
mp 719 899 3245
intro 3246
dne 3247
= 0 132
imp 3249 89
= 2 477
imp 3251 89
all 3252
imp 3253 89
spec 2908 132 2909
spec 102 132 899
mp 3254 3255 3256
subst 196 0 132 899 2678
mp 698 899 3258
intro 3259
mp 3250 3257 3260
mp 704 3248 3261
mp 708 899 899
intro 3263
intro 3264
mp 715 3262 3265
intro 3266
dne 3267
mp 708 3242 3268
mp 730 899 899
intro 3270
intro 3271
mp 732 899 3272
intro 3273
dne 3274
mp 704 3275 3261
mp 512 899 899
intro 3277
intro 3278
mp 728 3276 3279
intro 3280
dne 3281
mp 512 3269 3282
mp 109 899 3283
intro 3284
mp 721 899 899
intro 3286
intro 3287
mp 732 899 3288
intro 3289
dne 3290
mp 698 3291 899
subst 361 1 17 3292 1228
+ 477 681
+ 132 48
= 3294 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 2723
imp 2723 3302
imp 3304 89
imp 3303 3305
+ 734 681
= 3307 683
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 2752
imp 2752 3314
imp 3316 89
imp 3315 3317
imp 3318 89
spec 696 117 899
spec 3319 17 3320
mp 3303 899 899
intro 3322
intro 3323
mp 3306 3321 3324
intro 3325
dne 3326
+ 734 69
+ 477 70
= 3328 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
subst 3336 132 0 899 899
mp 3302 3327 3337
subst 2752 17 1 3293 3338
mp 700 899 899
intro 3340
intro 3341
mp 719 899 3342
intro 3343
dne 3344
mp 698 3345 899
subst 519 117 1 3339 3346
mp 109 899 3347
intro 3348
mp 2994 3285 3349
intro 3350
dne 3351
intro 3352
mp 746 899 3353
= 2120 738
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 736 2112
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
= 3050 2501
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3003 3057
imp 3375 3376
spec 3173 5 3174
spec 3377 17 3378
= 3125 2501
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3003 3386
spec 3212 5 3213
spec 3387 117 3388
mp 3041 3389 3136
mp 3368 3379 3390
subst 333 5 1 899 1252
subst 3234 1 5 3392 3238
mp 3361 3391 3393
intro 3394
mp 747 3354 3395
intro 3396
intro 3397
intro 3398
gen 3399
gen 3400
gen 3401
gen 3402
gen 3403
mp 757 2993 3404
intro 3405
* 0 17
+ 132 3407
= 3408 1
= 682 1
add0 17
law 3411
= 682 118
spec 49 1 899
refl 683
law 3415
subst 3413 48 0 3414 3416
subst 3410 1497 17 3412 3417
subst 3409 683 17 3418 899
= 1 3408
+ 117 0
add0 117
law 3422
= 3408 133
spec 49 5 899
refl 682
law 3426
subst 3424 681 0 3425 3427
subst 3409 3421 117 3423 3428
subst 3420 682 117 3429 3427
subst 2752 682 17 3419 3430
mp 2723 899 3431
intro 3432
gen 3433
mp 686 899 3434
intro 3435
dne 3436
mp 37 899 3437
intro 3438
gen 3439
mp 689 899 3440
intro 3441
dne 3442
intro 3443
mp 691 899 3444
+ 132 681
= 3446 683
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
+ 17 681
= 3454 683
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
spec 679 0 899
spec 3461 5 3462
subst 3453 5 1 899 3463
intro 3464
mp 692 3445 3465
intro 3466
gen 3467
gen 3468
mp 697 3406 3469
intro 3470
+ 5 2686
+ 5 70
= 3472 3473
imp 3474 89
all 3475
imp 3476 89
spec 676 0 899
+ 1 2682
= 3479 3479
spec 3475 0 899
refl 3479
law 3482
mp 3480 3481 3483
intro 3484
mp 3477 3478 3485
intro 3486
gen 3487
gen 3488
mp 680 3471 3489
intro 3490
= 3146 2501
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
+ 477 2559
= 3156 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
+ 2497 3078
+ 734 3080
= 3506 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
* 2497 138
+ 2176 3515
= 3516 3498
imp 3517 89
all 3518
imp 3519 89
spec 3512 140 899
* 2176 140
+ 734 3522
* 2176 25
+ 132 3524
= 3523 3525
spec 3518 25 899
= 3516 1
* 2176 117
+ 734 3529
+ 3530 2498
* 2497 132
+ 2176 3532
* 2497 17
+ 3533 3534
= 3535 1
* 2176 17
+ 477 3537
+ 3538 2498
+ 734 2813
+ 3540 3534
= 3541 1
+ 3146 3537
+ 734 3534
+ 3544 2813
= 3545 1
+ 2501 3537
+ 2558 2813
= 3548 1
* 1 2176
* 17 2176
+ 3551 132
+ 3550 3552
* 2497 140
+ 477 3554
= 1 3555
= 3555 1
+ 3550 3551
+ 132 3558
* 5 2497
* 117 2497
+ 3560 3561
+ 477 3562
= 3563 1
+ 132 3551
+ 3550 3565
+ 477 3561
+ 3560 3567
+ 3560 1
= 3568 3569
+ 477 1
+ 1 477
= 3571 3572
spec 15 132 899
spec 3573 3551 3574
refl 3566
law 3576
subst 3570 3565 3552 3575 3577
+ 477 3569
+ 3560 3571
= 3579 3580
+ 734 8
+ 734 1
+ 5 3583
= 3582 3584
all 3585
spec 34 132 899
spec 3586 3550 3587
spec 3581 3551 3588
subst 3564 3566 3553 3578 3589
= 3555 3571
= 3554 1
* 2176 42
* 2497 629
= 3594 1
+ 2500 3537
+ 2557 2813
= 3597 1
+ 3550 3537
+ 3560 2813
= 3600 3569
* 1 2497
= 2559 3602
spec 66 2176 899
spec 3603 17 3604
refl 3599
law 3606
subst 3601 3537 3551 3605 3607
+ 1 2813
= 3597 3609
spec 3603 1 3604
refl 3596
law 3612
subst 3610 2500 3550 3611 3613
subst 3598 3599 3558 3608 3614
* 2497 8
+ 2557 2559
= 3616 3617
* 2808 8
+ 3078 3080
= 3619 3620
all 3621
spec 74 2176 899
spec 3622 1 3623
spec 3618 17 3624
subst 3595 3596 3558 3615 3625
= 3554 2559
+ 1 117
= 118 3628
spec 15 17 899
spec 3629 1 3630
refl 3524
law 3632
subst 3627 25 42 3631 3633
subst 3592 3593 3558 3626 3634
refl 3525
law 3636
subst 3591 3524 3558 3635 3637
subst 3557 3559 3553 3590 3638
subst 3556 3525 3553 3639 3637
+ 3550 132
+ 3641 3551
+ 3560 477
+ 3643 3561
= 3644 1
+ 3643 1
= 3646 3580
* 17 2808
+ 3648 5
+ 3649 1
+ 3648 8
= 3650 3651
all 3652
spec 23 3550 899
spec 3653 132 3654
spec 3647 3551 3655
subst 3645 3566 3553 3578 3656
+ 3641 3537
+ 3643 2813
= 3659 3646
refl 3658
law 3661
subst 3660 3537 3551 3605 3662
= 3548 3609
= 2558 1
+ 132 3550
spec 3573 3550 3574
= 2558 3571
refl 2501
law 3669
subst 3668 2500 3550 3611 3670
subst 3665 3666 3641 3667 3671
refl 3547
law 3673
subst 3664 2501 3641 3672 3674
subst 3549 3658 3642 3663 3675
subst 3549 3642 3553 3657 3676
subst 3549 3553 3525 3640 3677
= 3545 3609
refl 3543
law 3680
subst 3679 3146 2501 899 3681
subst 3546 3547 3525 3678 3682
* 5 2176
+ 3551 477
+ 3684 3685
= 1 3545
+ 3684 477
+ 3688 3551
* 17 2497
+ 3690 734
+ 3691 3561
= 3692 1
+ 477 3551
+ 3684 3694
+ 734 3561
+ 3690 3696
+ 3690 1
= 3697 3698
+ 1 734
= 3583 3700
spec 15 477 899
spec 3701 3551 3702
refl 3695
law 3704
subst 3699 3694 3685 3703 3705
+ 3691 1
+ 3690 3583
= 3707 3708
* 117 2808
+ 3710 5
+ 3711 1
+ 3710 8
= 3712 3713
all 3714
spec 23 3684 899
spec 3715 477 3716
spec 3709 3551 3717
subst 3693 3695 3686 3706 3718
+ 3688 3537
+ 3691 2813
= 3721 3707
refl 3720
law 3723
subst 3722 3537 3551 3605 3724
= 3544 1
+ 477 3684
spec 3701 3684 3702
= 3544 3583
spec 3603 5 3604
refl 3146
law 3731
subst 3729 2498 3684 3730 3732
subst 3726 3727 3688 3728 3733
subst 3679 3146 3688 3734 3681
subst 3546 3720 3689 3725 3735
subst 3546 3689 3686 3719 3736
subst 3687 3543 3686 3737 3681
+ 3685 3684
+ 3561 734
+ 3740 3690
= 3741 1
+ 3551 3688
+ 3561 3698
+ 3561 1
+ 3690 3745
= 3744 3746
* 132 2808
+ 3748 8
+ 3748 1
+ 5 3750
= 3749 3751
all 3752
spec 34 3551 899
spec 3753 3684 3754
spec 3747 477 3755
+ 3551 3727
+ 734 3690
+ 3561 3758
= 3759 3745
refl 3757
law 3761
subst 3760 3727 3688 3728 3762
+ 3740 1
+ 3561 3583
= 3764 3765
+ 3748 5
+ 3767 1
= 3768 3749
all 3769
spec 23 3551 899
spec 3770 477 3771
spec 3766 3684 3772
subst 3742 3757 3743 3763 3773
subst 3742 3743 3686 3756 3774
+ 3685 2498
+ 3740 3534
= 3777 3764
refl 3776
law 3779
subst 3778 2498 3684 3730 3780
+ 1 3534
= 3541 3782
= 3540 1
= 3540 3583
refl 3538
law 3786
subst 3785 3537 3551 3605 3787
subst 3784 3694 3685 3703 3788
refl 3539
law 3790
subst 3783 3538 3685 3789 3791
subst 3542 3776 3739 3781 3792
subst 3542 3739 3686 3775 3793
subst 3542 3686 3543 3738 3794
subst 3542 3543 3525 3683 3795
= 3535 3782
refl 3531
law 3798
subst 3797 3530 3538 899 3799
subst 3536 3539 3525 3796 3800
* 117 2176
+ 3802 734
+ 3684 3803
= 1 3535
+ 3803 3684
* 132 2497
+ 3807 2176
+ 3808 3690
= 3809 1
+ 3684 734
+ 3802 3811
+ 3807 3698
+ 3807 1
+ 3690 3814
= 3813 3815
* 477 2808
+ 3817 8
+ 3817 1
+ 5 3819
= 3818 3820
all 3821
spec 34 3802 899
spec 3822 3684 3823
spec 3816 734 3824
+ 734 3684
+ 3802 3826
+ 2176 3690
+ 3807 3828
= 3829 3814
+ 2176 1
+ 1 2176
= 3831 3832
spec 15 734 899
spec 3833 3684 3834
refl 3827
law 3836
subst 3830 3826 3811 3835 3837
+ 3808 1
+ 3807 3831
= 3839 3840
+ 3817 5
+ 3842 1
= 3843 3818
all 3844
spec 23 3802 899
spec 3845 734 3846
spec 3841 3684 3847
subst 3810 3827 3812 3838 3848
subst 3810 3812 3804 3825 3849
+ 3803 2498
+ 3808 3534
= 3852 3839
refl 3851
law 3854
subst 3853 2498 3684 3730 3855
= 3533 1
+ 734 3802
spec 3833 3802 3834
= 3533 3831
spec 3603 117 3604
refl 3530
law 3862
subst 3860 3529 3802 3861 3863
subst 3857 3858 3803 3859 3864
subst 3797 3530 3803 3865 3799
subst 3536 3851 3806 3856 3866
subst 3536 3806 3804 3850 3867
subst 3805 3531 3804 3868 3799
+ 3684 3802
+ 734 3870
+ 3690 3807
+ 2176 3872
= 3873 1
+ 3684 3858
+ 2176 3807
+ 3690 3876
= 3877 3698
refl 3875
law 3879
subst 3878 3858 3803 3859 3880
+ 2176 3698
+ 3690 3831
= 3882 3883
+ 2497 8
+ 2497 1
+ 5 3886
= 3885 3887
all 3888
spec 34 734 899
spec 3889 3684 3890
spec 3884 3802 3891
subst 3874 3875 3804 3881 3892
= 3516 3831
= 3515 1
* 2176 629
* 2497 567
= 3897 1
+ 2498 3529
+ 3534 3532
= 3900 1
+ 3684 3529
+ 3690 3532
= 3903 3698
refl 3902
law 3905
subst 3904 3529 3802 3861 3906
+ 1 3532
= 3900 3908
refl 3899
law 3910
subst 3909 2498 3684 3730 3911
subst 3901 3902 3870 3907 3912
* 2497 25
+ 3534 2559
= 3914 3915
spec 3622 5 3623
spec 3916 117 3917
subst 3898 3899 3870 3913 3918
= 3515 2559
+ 1 132
= 133 3921
spec 15 117 899
spec 3922 5 3923
refl 3522
law 3925
subst 3920 140 629 3924 3926
subst 3895 3896 3870 3919 3927
refl 3523
law 3929
subst 3894 3522 3870 3928 3930
subst 3528 3871 3804 3893 3931
subst 3528 3804 3531 3869 3932
subst 3528 3531 3525 3801 3933
mp 3526 3527 3934
intro 3935
mp 3520 3521 3936
intro 3937
mp 3514 899 3938
intro 3939
gen 3940
mp 3494 899 3941
intro 3942
dne 3943
mp 3505 899 3944
intro 3945
gen 3946
mp 3497 899 3947
intro 3948
dne 3949
mp 3375 899 3950
intro 3951
gen 3952
mp 584 899 3953
intro 3954
dne 3955
mp 3368 899 3956
intro 3957
gen 3958
mp 587 899 3959
intro 3960
dne 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
mp 670 3491 3968
intro 3969
= 8 117
imp 3971 89
all 3972
imp 3973 89
imp 3974 519
imp 126 3975
spec 219 5 899
spec 3976 1 3977
+ 5 132
= 498 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 126
imp 664 3984
+ 5 477
= 174 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 113
imp 2128 3991
all 3992
spec 637 17 899
spec 3993 5 3994
spec 3985 1 3995
mp 458 3996 899
= 118 629
imp 3998 89
all 3999
imp 4000 89
= 133 5
imp 4002 89
all 4003
imp 4004 89
imp 4005 1673
imp 2386 4006
= 476 17
imp 4008 89
all 4009
imp 4010 89
imp 113 2211
imp 4011 4012
all 4013
spec 130 6 899
spec 4014 17 4015
spec 4007 42 4016
mp 642 4017 899
spec 3999 1 899
mp 1489 4019 3631
intro 4020
mp 4001 4018 4021
mp 633 3997 4022
mp 113 3978 4023
= 7 570
imp 4025 89
all 4026
imp 4027 89
= 174 3979
imp 4029 89
all 4030
imp 4031 89
imp 4032 113
imp 657 4033
spec 3993 1 3994
spec 4034 5 4035
+ 132 571
= 2276 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 664 4044
= 3178 2112
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 2128 4052
all 4053
spec 470 17 899
spec 4054 5 4055
spec 4045 1 4056
mp 458 4057 899
mp 467 4036 4058
= 118 570
imp 4060 89
all 4061
imp 4062 89
imp 4005 191
imp 2077 4064
+ 5 17
imp 113 1673
imp 2073 4067
all 4068
spec 130 198 899
spec 4069 17 4070
spec 4065 4066 4071
mp 255 4072 899
= 18 4066
spec 4061 5 899
spec 3629 5 3630
mp 4074 4075 4076
intro 4077
mp 4063 4073 4078
mp 4028 4059 4079
mp 209 4024 4080
intro 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
mp 648 3970 4087
intro 4088
= 174 17
imp 4090 89
all 4091
imp 4092 89
spec 186 5 899
+ 629 1
= 4095 17
imp 4096 89
all 4097
imp 4098 89
= 498 567
imp 4100 89
all 4101
imp 4102 89
+ 567 1
= 4104 5
imp 4105 89
all 4106
imp 4107 89
imp 4108 1673
imp 4103 4109
spec 4014 42 4015
spec 4110 5 4111
mp 633 4112 899
imp 191 4108
imp 657 4114
+ 17 477
+ 4116 1
= 4117 5
imp 4118 89
all 4119
imp 4120 89
imp 191 4121
imp 2128 4122
all 4123
spec 627 17 899
spec 4124 1 4125
spec 4115 5 4126
mp 467 4127 4058
imp 126 89
imp 4129 255
spec 473 5 899
spec 4130 1 4131
mp 205 4132 899
mp 338 4128 4133
mp 4099 4113 4134
mp 4093 4094 4135
intro 4136
dne 4137
intro 4138
intro 4139
gen 4140
gen 4141
gen 4142
mp 638 4089 4143
intro 4144
= 25 173
imp 4146 89
all 4147
imp 4148 89
= 118 233
imp 4150 89
all 4151
imp 4152 89
imp 1673 126
imp 4153 4154
= 133 17
imp 4156 89
all 4157
imp 4158 89
imp 113 4005
imp 4159 4160
all 4161
spec 130 5 899
spec 4162 6 4163
spec 4155 1 4164
spec 107 5 899
mp 4149 4165 4166
mp 191 4167 899
+ 117 132
+ 4169 1
= 4170 17
imp 4171 89
all 4172
imp 4173 89
= 164 17
imp 4175 89
all 4176
imp 4177 89
= 4170 140
imp 4179 89
all 4180
imp 4181 89
+ 132 477
+ 4183 1
= 4184 138
imp 4185 89
all 4186
imp 4187 89
= 139 5
imp 4189 89
all 4190
imp 4191 89
= 4184 5
imp 4193 89
all 4194
imp 4195 89
imp 4192 4196
imp 4188 4197
+ 477 734
+ 4199 1
= 4200 17
imp 4201 89
all 4202
imp 4203 89
= 4200 5
imp 4205 89
all 4206
imp 4207 89
imp 113 4208
imp 4204 4209
all 4210
spec 130 570 899
spec 4211 25 4212
spec 4198 5 4213
= 118 117
imp 4215 89
all 4216
imp 4217 89
= 133 132
imp 4219 89
all 4220
imp 4221 89
= 3571 5
imp 4223 89
all 4224
imp 4225 89
+ 132 5
= 4184 4227
imp 4228 89
all 4229
imp 4230 89
imp 4226 4231
imp 4222 4232
= 3571 477
imp 4234 89
all 4235
imp 4236 89
+ 477 17
+ 4238 1
+ 477 5
= 4239 4240
imp 4241 89
all 4242
imp 4243 89
imp 113 4244
imp 4237 4245
all 4246
= 3583 117
imp 4248 89
all 4249
imp 4250 89
+ 734 17
+ 4252 1
= 4253 140
imp 4254 89
all 4255
imp 4256 89
imp 113 4257
imp 4251 4258
all 4259
all 4260
spec 149 17 899
spec 4261 17 4262
spec 4247 117 4263
spec 4233 1 4264
spec 97 17 899
mp 4218 4265 4266
= 571 5
imp 4268 89
all 4269
imp 4270 89
imp 197 4226
imp 4271 4272
spec 565 117 899
spec 4273 1 4274
+ 138 571
= 580 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 2598
imp 2598 4283
imp 4285 89
imp 4284 4286
+ 4238 737
= 736 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 4271
imp 4271 4295
imp 4297 89
imp 4296 4298
imp 4299 89
+ 602 2500
= 3186 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
= 737 5
imp 4309 89
all 4310
imp 4311 89
imp 4308 4312
imp 4312 4308
imp 4314 89
imp 4313 4315
imp 4316 89
all 4317
spec 617 117 899
spec 4318 17 4319
spec 4300 1 4320
mp 4284 899 899
intro 4322
intro 4323
mp 4287 4321 4324
intro 4325
dne 4326
= 1 140
refl 25
law 4329
subst 4328 25 5 899 4330
subst 3033 5 25 4331 899
mp 4283 4327 4332
mp 2598 4275 4333
mp 197 4334 899
mp 4005 4267 4335
mp 4182 4214 4336
= 140 1
imp 4338 4192
spec 115 25 899
spec 4339 5 4340
mp 110 4341 899
mp 4178 4337 4342
intro 4343
= 117 1
imp 4345 89
imp 2211 4346
spec 194 17 899
spec 4347 5 4348
mp 2073 4349 899
= 3421 1
= 3421 118
subst 361 1 0 899 1228
refl 1497
law 4354
subst 4352 0 1 4353 4355
subst 4351 25 5 899 4356
= 1 3421
subst 4358 1497 17 3412 4355
subst 4345 1497 5 4357 4359
mp 37 4350 4360
intro 4361
mp 197 4344 4362
mp 4174 899 4363
intro 4364
gen 4365
mp 112 4168 4366
intro 4367
dne 4368
intro 4369
intro 4370
gen 4371
gen 4372
gen 4373
mp 628 4145 4374
intro 4375
imp 2605 2598
spec 446 17 899
spec 4377 1 4378
+ 602 448
+ 3421 450
= 4380 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
+ 570 568
+ 1497 571
= 4389 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
= 649 2400
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4397 4404
+ 567 735
+ 570 737
= 4406 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 2119
all 4415
+ 567 2498
+ 570 2500
= 4417 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
= 2995 3194
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4425 4432
all 4433
all 4434
spec 592 17 899
spec 4435 1 4436
spec 4416 0 4437
spec 4405 5 4438
+ 132 117
+ 4440 568
= 4441 650
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
= 1 1497
refl 1495
law 4450
subst 4449 1495 5 1501 4451
refl 8
law 4453
spec 4045 8 4056
mp 610 4455 899
subst 4044 8 8 4454 4456
subst 4448 5 1495 4452 4457
mp 4388 4439 4458
mp 2264 4379 4459
intro 4460
mp 611 899 4461
= 4380 460
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
+ 4440 571
= 2276 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4448 4477
spec 4054 8 4055
spec 4478 5 4479
+ 132 0
+ 4481 571
= 2276 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4404 4397
imp 2119 4414
all 4491
imp 4432 4425
all 4493
all 4494
spec 597 17 899
spec 4495 1 4496
spec 4492 0 4497
spec 4490 5 4498
spec 2606 1 2607
mp 421 4500 899
mp 2264 4499 4501
subst 4489 8 8 4454 4502
subst 4448 1495 5 1501 4503
mp 4469 4480 4504
intro 4505
mp 612 4462 4506
intro 4507
gen 4508
gen 4509
gen 4510
mp 618 4376 4511
intro 4512
= 449 2257
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
* 117 0
+ 17 4521
= 4522 433
imp 4523 89
all 4524
imp 4525 89
spec 4518 0 899
= 3472 1951
spec 4524 1 899
= 4522 1
= 153 1
+ 0 153
= 1 4532
= 4532 1
+ 0 906
spec 3 906 899
= 4532 2
* 1 117
= 315 4538
spec 66 17 899
spec 4539 1 4540
refl 1951
law 4542
subst 4537 70 906 4541 4543
subst 4534 4535 906 4536 4544
subst 4533 1951 906 4545 4543
subst 4531 906 1951 4546 4541
= 1 153
refl 70
law 4549
subst 4548 70 5 899 4550
subst 519 70 1951 4547 4551
= 4522 25
mul0 17
law 4554
refl 3472
law 4556
subst 4553 2686 0 4555 4557
subst 4530 1495 5 1501 4558
subst 4530 5 1951 4552 4559
mp 4528 4529 4560
intro 4561
mp 4526 4527 4562
intro 4563
mp 4520 899 4564
intro 4565
gen 4566
mp 443 899 4567
intro 4568
dne 4569
intro 4570
gen 4571
gen 4572
mp 601 4513 4573
intro 4574
+ 117 477
+ 4576 735
+ 4169 737
= 4577 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
+ 132 734
+ 4586 2498
+ 4183 2500
= 4587 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
* 734 17
+ 4576 4596
= 4597 4578
imp 4598 89
all 4599
imp 4600 89
spec 4593 5 899
spec 4599 1 899
= 4597 1
+ 17 580
+ 477 4596
+ 117 4606
= 4607 1
+ 17 581
+ 117 2111
= 4610 1
* 1 477
+ 4612 570
+ 4169 735
= 1 4614
= 4614 1
+ 570 4612
* 5 734
+ 4169 4618
= 4619 1
+ 4612 117
+ 17 4621
+ 4618 1
+ 117 4623
+ 4618 118
= 4624 4625
+ 132 8
+ 5 133
= 4627 4628
all 4629
spec 34 17 899
spec 4630 4612 4631
spec 4626 117 4632
+ 117 4612
+ 17 4634
+ 132 4618
+ 117 4636
= 4637 118
spec 3922 4612 3923
refl 4635
law 4640
subst 4638 4634 4621 4639 4641
+ 117 133
= 4170 4643
+ 4227 1
= 4645 4627
all 4646
spec 23 17 899
spec 4647 117 4648
spec 4644 4612 4649
subst 4620 4635 4622 4642 4650
subst 4620 4622 4613 4633 4651
= 4614 4170
* 1 734
= 737 4654
spec 66 477 899
spec 4655 1 4656
refl 572
law 4658
subst 4653 571 4612 4657 4659
subst 4616 4617 4613 4652 4660
subst 4615 572 4613 4661 4659
= 4610 118
= 2111 1
= 2111 133
refl 581
law 4666
subst 4665 571 4612 4657 4667
subst 4664 4634 4621 4639 4668
refl 4609
law 4670
subst 4663 581 4621 4669 4671
subst 4611 4622 4613 4633 4672
subst 4611 4613 572 4662 4673
= 4607 118
refl 4605
law 4676
subst 4675 580 581 899 4677
subst 4608 4609 572 4674 4678
* 5 477
+ 4680 567
= 1 4607
+ 4680 132
+ 17 4683
* 17 734
+ 4685 1
+ 117 4686
+ 4685 118
= 4687 4688
spec 4630 4680 4631
spec 4689 132 4690
= 4606 1
+ 132 4680
spec 3573 4680 3574
= 4606 3571
spec 4655 5 4656
refl 580
law 4697
subst 4695 568 4680 4696 4698
subst 4692 4693 4683 4694 4699
subst 4675 580 4683 4700 4677
subst 4608 4684 4681 4691 4701
subst 4682 4605 4681 4702 4677
+ 567 4680
+ 4576 4685
= 4705 1
+ 17 4693
+ 477 4685
+ 117 4708
= 4709 118
refl 4707
law 4711
subst 4710 4693 4683 4694 4712
+ 4576 1
+ 117 3571
= 4714 4715
spec 4647 132 4648
spec 4716 4680 4717
subst 4706 4707 4684 4713 4718
subst 4706 4684 4681 4691 4719
= 4597 4714
refl 569
law 4722
subst 4721 568 4680 4696 4723
subst 4604 4704 4681 4720 4724
subst 4604 4681 4605 4703 4725
subst 4604 4605 572 4679 4726
mp 573 4603 4727
intro 4728
mp 4601 4602 4729
intro 4730
mp 4595 899 4731
intro 4732
gen 4733
mp 584 899 4734
intro 4735
dne 4736
mp 4585 899 4737
intro 4738
gen 4739
mp 587 899 4740
intro 4741
dne 4742
intro 4743
gen 4744
gen 4745
gen 4746
gen 4747
mp 598 4575 4748
intro 4749
= 4606 738
imp 4751 89
all 4752
imp 4753 89
spec 3143 5 899
spec 4752 1 899
= 4605 4609
+ 1 4606
+ 1 2111
= 4758 4759
= 4606 2111
imp 4760 4761
+ 1 3530
= 4763 13
= 3530 5
imp 4764 4765
all 4766
spec 46 580 899
spec 4767 581 4768
spec 4762 17 4769
= 1 4610
subst 4771 4609 4613 4673 4671
subst 4616 4613 4609 4772 4661
subst 4604 572 4609 4773 899
= 1 4597
subst 4775 569 4681 4725 4723
subst 4608 4681 569 4776 4702
subst 4608 569 4609 4774 4777
mp 4757 4770 4778
mp 582 4756 4779
intro 4780
mp 4754 4755 4781
intro 4782
mp 3145 899 4783
intro 4784
gen 4785
mp 575 899 4786
intro 4787
dne 4788
mp 745 899 4789
intro 4790
gen 4791
mp 578 899 4792
intro 4793
dne 4794
intro 4795
gen 4796
gen 4797
gen 4798
gen 4799
mp 593 4750 4800
intro 4801
+ 153 1
= 4803 17
imp 4804 89
all 4805
imp 4806 89
= 118 153
imp 4808 89
all 4809
imp 4810 89
= 133 151
imp 4812 89
all 4813
imp 4814 89
= 152 5
imp 4816 89
all 4817
imp 4818 89
imp 4819 4005
imp 4815 4820
= 3571 17
imp 4822 89
all 4823
imp 4824 89
imp 113 4226
imp 4825 4826
all 4827
spec 130 17 899
spec 4828 70 4829
spec 4821 5 4830
= 133 448
imp 4832 89
all 4833
imp 4834 89
imp 225 4835
spec 561 17 899
spec 4836 1 4837
spec 2908 1 2909
spec 102 1 899
mp 102 4839 4840
subst 196 0 1 899 2678
mp 196 899 4842
intro 4843
mp 1900 4841 4844
mp 225 4838 4845
mp 4811 4831 4846
imp 4531 4819
spec 115 70 899
spec 4848 5 4849
mp 441 4850 899
mp 4807 4847 4851
intro 4852
= 153 315
subst 4854 1 0 899 4550
subst 4531 2686 0 4555 4855
subst 519 70 0 4856 4551
mp 271 899 4857
intro 4858
mp 197 4853 4859
mp 122 899 4860
intro 4861
gen 4862
mp 443 899 4863
intro 4864
dne 4865
intro 4866
intro 4867
gen 4868
gen 4869
mp 566 4802 4870
intro 4871
* 17 51
+ 4873 1
= 4874 69
imp 4875 89
all 4876
imp 4877 89
= 25 4873
imp 4879 89
all 4880
imp 4881 89
* 117 51
= 118 4883
imp 4884 89
all 4885
imp 4886 89
+ 4883 1
= 4888 5
imp 4889 89
all 4890
imp 4891 89
imp 4892 126
imp 4887 4893
* 5 51
spec 4162 4895 4163
spec 4894 59 4896
= 5 4895
imp 519 126
spec 115 5 899
spec 4899 4895 4900
= 1 4873
spec 53 5 899
refl 4895
law 4904
subst 4902 4895 5 4903 4905
mp 4898 4901 4906
mp 4882 4897 4907
= 25 17
imp 4909 89
all 4910
imp 4911 89
= 4888 153
imp 4913 89
all 4914
imp 4915 89
imp 225 4916
imp 4218 4917
= 152 448
imp 4919 89
all 4920
imp 4921 89
imp 113 4922
imp 4222 4923
all 4924
= 3571 117
imp 4926 89
all 4927
imp 4928 89
+ 991 1
= 4930 153
imp 4931 89
all 4932
imp 4933 89
imp 113 4934
imp 4929 4935
all 4936
all 4937
spec 162 5 899
spec 4938 5 4939
spec 4925 51 4940
spec 4918 1 4941
spec 97 5 899
mp 4912 4942 4943
mp 225 4944 899
mp 4878 4908 4945
intro 4946
gen 4947
gen 4948
mp 562 4872 4949
intro 4950
= 4803 132
imp 4952 89
imp 280 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 276 4958
imp 4959 89
imp 2329 4960
imp 4961 89
imp 4962 89
all 4963
imp 1194 89
imp 255 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 303 4970
imp 4971 89
imp 299 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
spec 311 17 899
spec 4977 5 4978
= 449 2289
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
spec 4984 1 899
+ 117 2686
= 3473 4988
spec 546 0 899
= 432 1
+ 153 17
= 4992 1
+ 132 4521
= 1 4994
= 4994 1
= 4994 133
refl 4988
law 4998
subst 4997 2686 0 4555 4999
subst 4996 3421 117 3423 5000
subst 4995 4988 117 5001 4999
= 152 477
imp 5003 89
imp 512 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 2353 5009
imp 5010 89
imp 2654 5011
imp 5012 89
imp 2348 1153
= 2354 477
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 280 5019
imp 5020 89
imp 2353 5021
imp 5022 89
imp 5014 5023
imp 5024 89
imp 5025 4952
imp 5013 5026
imp 698 271
= 4930 734
imp 5029 89
imp 2484 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 704 5035
imp 5036 89
imp 5028 5037
imp 5038 89
imp 698 1181
= 722 734
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 512 5045
imp 5046 89
imp 704 5047
imp 5048 89
imp 5040 5049
imp 5050 89
imp 5051 514
imp 5039 5052
all 5053
= 282 2176
imp 5055 89
imp 280 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 276 5061
imp 5062 89
imp 272 5063
imp 5064 89
= 1 734
imp 270 5066
= 316 2176
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 255 5072
imp 5073 89
imp 276 5074
imp 5075 89
imp 5067 5076
imp 5077 89
= 256 734
imp 5078 5079
imp 5065 5080
all 5081
all 5082
spec 542 117 899
spec 5083 17 5084
spec 5054 1 5085
spec 5027 5 5086
mp 4962 5087 899
mp 770 5088 899
subst 4993 117 4988 5002 5089
+ 906 5
= 1 4992
= 4992 42
refl 339
law 5094
subst 5093 70 906 4541 5095
subst 5092 339 5091 5096 5095
+ 5 906
spec 1489 906 1490
= 432 25
refl 3473
law 5101
subst 5100 70 906 4541 5102
subst 4991 5098 5091 5099 5103
subst 4991 5091 339 5097 5104
subst 4991 339 4988 5090 5105
mp 4989 4990 5106
intro 5107
mp 548 4987 5108
intro 5109
mp 4986 899 5110
intro 5111
gen 5112
mp 4964 4979 5113
intro 5114
dne 5115
intro 5116
gen 5117
gen 5118
gen 5119
mp 555 4951 5120
intro 5121
imp 2348 270
+ 503 1
= 5124 477
imp 5125 89
imp 512 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 2353 5131
imp 5132 89
imp 5123 5133
imp 5134 89
imp 5025 286
imp 5135 5136
imp 2353 5137
imp 5051 517
imp 5039 5139
imp 704 5140
all 5141
imp 5079 89
imp 255 5143
imp 5144 89
imp 5078 5145
imp 5065 5146
imp 276 5147
all 5148
all 5149
spec 536 117 899
spec 5150 17 5151
spec 5142 5 5152
spec 5138 1 5153
mp 276 5154 2960
mp 293 5155 899
mp 327 5156 899
mp 257 899 899
intro 5158
intro 5159
mp 259 5157 5160
intro 5161
dne 5162
mp 257 899 5163
intro 5164
+ 281 5
= 5166 1
spec 3 1 899
= 5166 13
= 281 1
= 281 906
refl 69
law 5172
subst 5171 17 0 899 5173
subst 5170 681 0 3425 5174
refl 256
law 5176
subst 5169 69 0 5175 5177
subst 5167 2 1 5168 5178
subst 5167 1 117 2971 5179
mp 257 899 5180
intro 5181
mp 2713 5165 5182
intro 5183
dne 5184
intro 5185
intro 5186
gen 5187
gen 5188
gen 5189
gen 5190
mp 543 5122 5191
intro 5192
mp 290 899 899
intro 5194
intro 5195
mp 292 899 5196
intro 5197
dne 5198
mp 276 5199 899
= 5166 132
imp 5201 89
imp 2077 5202
imp 5203 89
* 477 132
+ 5205 1
= 5206 734
imp 5207 89
imp 2484 5208
imp 5209 89
= 5 17
imp 5211 89
imp 4345 5212
+ 503 5
= 5214 477
imp 5215 89
imp 708 5216
imp 5217 89
+ 5205 17
= 5219 734
imp 5220 89
imp 3007 5221
imp 5222 89
imp 2751 2803
imp 5223 5224
= 476 2176
imp 5226 89
all 5227
imp 5228 89
* 734 477
+ 5230 117
= 5231 2176
imp 5232 89
imp 5229 5233
imp 5234 89
= 477 5
imp 5236 4346
imp 5237 89
imp 2774 5238
imp 5235 5239
all 5240
* 2176 734
+ 5242 17
= 5243 2497
imp 5244 89
imp 2785 5245
imp 5246 89
= 734 5
imp 5248 520
imp 5249 89
imp 2800 5250
imp 5247 5251
all 5252
all 5253
spec 2832 117 2849
spec 5254 5 5255
spec 5241 1 5256
spec 5225 17 5257
mp 5218 5258 899
mp 2725 5259 899
mp 5211 899 899
intro 5261
intro 5262
mp 5213 5260 5263
intro 5264
dne 5265
subst 5210 5 17 5266 899
intro 5267
mp 2725 5268 2865
mp 508 899 5269
intro 5270
gen 5271
mp 2718 899 5272
intro 5273
dne 5274
intro 5275
mp 2719 5276 2879
intro 5277
mp 2077 5278 2887
intro 5279
mp 2353 2900 899
mp 2722 5280 5281
intro 5282
mp 283 899 899
intro 5284
intro 5285
mp 285 899 5286
intro 5287
dne 5288
mp 283 5283 5289
intro 5290
mp 280 899 899
intro 5292
intro 5293
mp 285 899 5294
intro 5295
dne 5296
mp 280 5291 5297
intro 5298
mp 286 5299 899
mp 5204 899 5300
intro 5301
gen 5302
mp 288 5200 5303
intro 5304
dne 5305
intro 5306
intro 5307
intro 5308
gen 5309
gen 5310
gen 5311
gen 5312
mp 537 5193 5313
intro 5314
= 477 198
imp 5316 89
all 5317
spec 226 132 899
spec 2213 132 2218
mp 2203 5320 2228
intro 2863
intro 5322
mp 507 899 5323
intro 5324
dne 5325
mp 502 5321 5326
mp 704 5319 5327
= 132 17
imp 518 89
imp 5329 5330
imp 5331 89
= 476 6
imp 5333 89
all 5334
imp 5335 89
* 198 132
+ 5337 117
= 5338 734
imp 5339 89
imp 5336 5340
imp 5341 89
* 198 17
+ 5343 5
= 5344 734
imp 5345 89
imp 178 5346
imp 5347 89
= 118 477
imp 5349 89
all 5350
imp 5351 89
= 3583 5
imp 5353 89
all 5354
imp 5355 89
= 8 734
imp 5357 89
all 5358
imp 5359 89
imp 5360 2775
imp 5356 5361
spec 219 132 899
spec 5362 17 5363
= 498 173
imp 5365 89
all 5366
imp 5367 89
* 6 117
+ 5369 17
= 5370 2176
+ 58 132
= 5372 2176
= 8 132
imp 5374 89
all 5375
imp 5376 89
imp 5373 5377
imp 5371 5378
imp 5368 5379
= 476 233
imp 5381 89
all 5382
imp 5383 89
* 173 5
+ 5385 117
= 5386 2497
* 173 1
+ 5388 477
= 5389 2497
imp 5390 209
imp 5387 5391
imp 5384 5392
all 5393
= 2737 475
imp 5395 89
all 5396
imp 5397 89
* 233 5
+ 5399 132
= 5400 2808
+ 238 17
= 5402 2808
imp 5403 209
imp 5401 5404
imp 5398 5405
all 5406
all 5407
= 484 2833
= 487 2833
imp 5410 209
imp 5409 5411
imp 482 5412
all 5413
all 5414
all 5415
v n11
= 484 5417
= 487 5417
imp 5419 209
imp 5418 5420
imp 482 5421
all 5422
all 5423
all 5424
all 5425
spec 496 734 899
spec 5426 1 5427
spec 5416 5 5428
spec 5408 117 5429
spec 5394 17 5430
spec 5380 132 5431
mp 178 5432 899
mp 5345 5433 899
mp 5339 5434 899
mp 4929 5364 5435
= 2737 173
imp 5437 89
all 5438
imp 5439 89
* 6 477
+ 5441 132
= 5442 2176
+ 58 17
= 5444 2176
imp 5445 5360
imp 5443 5446
imp 5440 5447
= 2759 233
imp 5449 89
all 5450
imp 5451 89
+ 5385 477
= 5453 2497
+ 5388 117
= 5455 2497
imp 5456 209
imp 5454 5457
imp 5452 5458
all 5459
s 2176
+ 5461 1
= 5462 475
imp 5463 89
all 5464
imp 5465 89
+ 5399 734
= 5467 2808
imp 5468 5404
imp 5466 5469
all 5470
all 5471
spec 5416 117 5428
spec 5472 5 5473
spec 5460 132 5474
spec 5448 17 5475
mp 5336 5476 899
mp 5339 5477 899
mp 5345 5478 899
mp 5352 5436 5479
mp 5329 899 5480
+ 5337 5
= 5338 5482
= 3921 42
imp 5484 5329
= 3572 13
imp 5486 5236
all 5487
spec 46 117 899
spec 5488 5 5489
spec 5485 5337 5490
= 5442 1
= 2176 1
= 5370 5444
refl 132
law 5495
subst 1181 132 17 5480 5496
refl 5344
law 5498
subst 5494 17 132 5497 5499
= 1 5370
subst 5501 5344 734 899 5499
subst 5493 5344 5482 5500 5502
subst 5492 734 5482 5503 899
mp 5483 5491 5504
mp 518 5481 5505
intro 5506
intro 5507
mp 5345 899 899
intro 5509
intro 5510
mp 5347 899 5511
intro 5512
dne 5513
mp 5345 5508 5514
intro 5515
mp 178 899 899
intro 5517
intro 5518
mp 5347 899 5519
intro 5520
dne 5521
mp 178 5516 5522
intro 5523
+ 4538 17
= 5525 2176
imp 5526 89
imp 1673 5527
imp 5528 89
subst 5529 477 198 899 899
mp 5348 5524 5530
intro 5531
mp 5339 899 899
intro 5533
intro 5534
mp 5341 899 5535
intro 5536
dne 5537
mp 5339 5532 5538
intro 5539
mp 5336 899 899
intro 5541
intro 5542
mp 5341 899 5543
intro 5544
dne 5545
mp 5336 5540 5546
intro 5547
= 2737 5
imp 5549 89
all 5550
imp 5551 89
+ 4612 132
= 5553 2176
imp 5554 89
imp 5552 5555
imp 5556 89
subst 5557 477 198 899 899
mp 5342 5548 5558
mp 5332 899 5559
intro 5560
gen 5561
mp 5318 5328 5562
intro 5563
dne 5564
intro 5565
intro 5566
gen 5567
gen 5568
gen 5569
gen 5570
gen 5571
gen 5572
mp 530 5315 5573
intro 5574
* 478 17
+ 5576 132
s 5577
+ 5578 1
= 5579 5577
imp 5580 89
all 5581
imp 5582 89
spec 186 484 899
* 478 5
+ 5585 117
+ 5586 1
= 5587 5577
imp 5588 89
all 5589
imp 5590 89
= 5579 5586
imp 5592 89
all 5593
imp 5594 89
* 2758 117
+ 5596 477
s 5597
+ 5598 1
* 2758 17
+ 5600 132
= 5599 5601
imp 5602 89
all 5603
imp 5604 89
+ 5601 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
= 5599 5
imp 5611 89
all 5612
imp 5613 89
imp 5610 5614
imp 5605 5615
* 5461 132
+ 5617 734
s 5618
+ 5619 1
= 5620 17
imp 5621 89
all 5622
imp 5623 89
= 5620 5
imp 5625 89
all 5626
imp 5627 89
imp 113 5628
imp 5624 5629
all 5630
s 484
spec 130 5632 899
spec 5631 487 5633
spec 5616 484 5634
+ 5576 478
+ 5636 1
= 5637 5586
imp 5638 89
all 5639
imp 5640 89
= 5579 5636
imp 5642 89
all 5643
imp 5644 89
+ 5596 2758
= 5599 5646
imp 5647 89
all 5648
imp 5649 89
+ 5646 1
= 5651 5
imp 5652 89
all 5653
imp 5654 89
imp 5655 5614
imp 5650 5656
+ 483 475
spec 5631 5658 5633
spec 5657 487 5659
+ 5576 475
+ 5661 1
= 5662 5636
imp 5663 89
all 5664
imp 5665 89
= 5579 5661
imp 5667 89
all 5668
imp 5669 89
+ 5596 478
= 5599 5671
imp 5672 89
all 5673
imp 5674 89
+ 5671 1
= 5676 5
imp 5677 89
all 5678
imp 5679 89
imp 5680 5614
imp 5675 5681
+ 483 233
spec 5631 5683 5633
spec 5682 5658 5684
= 5632 5683
= 5578 1
imp 5687 5614
spec 115 5632 899
spec 5688 5683 5689
= 1 5661
addS 483 117
law 5692
refl 5683
law 5694
subst 5691 5683 5632 5693 5695
mp 5686 5690 5696
mp 5670 5685 5697
+ 5576 1
= 5699 5576
imp 5700 89
all 5701
imp 5702 89
+ 5596 1
= 5704 5596
imp 5705 89
all 5706
imp 5707 89
+ 5596 5
= 5676 5709
imp 5710 89
all 5711
imp 5712 89
imp 5552 5713
imp 5708 5714
+ 5617 1
= 5716 5617
imp 5717 89
all 5718
imp 5719 89
+ 5617 17
+ 5721 1
+ 5617 5
= 5722 5723
imp 5724 89
all 5725
imp 5726 89
imp 113 5727
imp 5720 5728
all 5729
s 2497
* 5731 477
+ 5732 1
= 5733 117
imp 5734 89
all 5735
imp 5736 89
+ 5732 17
+ 5738 1
= 5739 140
imp 5740 89
all 5741
imp 5742 89
imp 113 5743
imp 5737 5744
all 5745
all 5746
spec 149 483 899
spec 5747 483 5748
spec 5730 233 5749
spec 5715 475 5750
spec 97 483 899
mp 5703 5751 5752
mp 482 5753 899
mp 5666 5698 5754
mp 5645 5660 5755
+ 5585 1
= 5757 5586
imp 5758 89
all 5759
imp 5760 89
= 5637 5585
imp 5762 89
all 5763
imp 5764 89
= 5651 5600
imp 5766 89
all 5767
imp 5768 89
+ 5600 1
= 5770 5
imp 5771 89
all 5772
imp 5773 89
imp 5774 5655
imp 5769 5775
+ 5617 5461
+ 5777 1
= 5778 17
imp 5779 89
all 5780
imp 5781 89
= 5778 5
imp 5783 89
all 5784
imp 5785 89
imp 113 5786
imp 5782 5787
all 5788
spec 130 5658 899
spec 5789 486 5790
spec 5776 487 5791
* 478 173
+ 5793 1
= 5794 5585
imp 5795 89
all 5796
imp 5797 89
= 5637 5793
imp 5799 89
all 5800
imp 5801 89
* 2758 233
= 5651 5803
imp 5804 89
all 5805
imp 5806 89
+ 5803 1
= 5808 5
imp 5809 89
all 5810
imp 5811 89
imp 5812 5655
imp 5807 5813
* 475 6
spec 5789 5815 5790
spec 5814 486 5816
= 5658 5815
= 5636 1
imp 5819 5655
spec 115 5658 899
spec 5820 5815 5821
= 1 5793
mulS 475 5
law 5824
refl 5815
law 5826
subst 5823 5815 5658 5825 5827
mp 5818 5822 5828
mp 5802 5817 5829
= 2737 478
imp 5831 89
all 5832
imp 5833 89
= 2759 2758
imp 5835 89
all 5836
imp 5837 89
* 2758 5
= 5808 5839
imp 5840 89
all 5841
imp 5842 89
imp 1673 5843
imp 5838 5844
= 5462 5461
imp 5846 89
all 5847
imp 5848 89
* 5461 17
+ 5850 1
* 5461 5
= 5851 5852
imp 5853 89
all 5854
imp 5855 89
imp 113 5856
imp 5849 5857
all 5858
+ 5731 1
= 5860 117
imp 5861 89
all 5862
imp 5863 89
* 5731 17
+ 5865 1
= 5866 153
imp 5867 89
all 5868
imp 5869 89
imp 113 5870
imp 5864 5871
all 5872
all 5873
spec 162 475 899
spec 5874 475 5875
spec 5859 6 5876
spec 5845 1 5877
spec 97 475 899
mp 5834 5878 5879
mp 191 5880 899
mp 5798 5830 5881
mp 5765 5792 5882
= 487 487
spec 5759 17 899
refl 487
law 5886
mp 5884 5885 5887
intro 5888
mp 5761 5883 5889
mp 5641 5756 5890
mp 5595 5635 5891
= 487 484
= 5586 1
imp 5894 5610
spec 115 487 899
spec 5895 484 5896
= 1 5577
refl 484
law 5899
subst 5898 484 477 899 5900
subst 5894 477 484 5901 899
mp 5893 5897 5902
mp 5591 5892 5903
mp 5583 5584 5904
intro 5905
mp 191 5906 1707
intro 5907
dne 5908
intro 5909
intro 5910
intro 5911
gen 5912
gen 5913
gen 5914
gen 5915
gen 5916
gen 5917
mp 497 5575 5918
intro 5919
imp 361 89
spec 215 1 899
spec 214 5 5922
imp 4129 3974
spec 211 5 899
spec 5924 1 5925
mp 205 5926 899
mp 209 5923 5927
spec 4899 1 4900
subst 361 1 5 899 1228
mp 109 5929 5930
mp 113 899 5931
intro 5932
mp 5921 5928 5933
intro 5934
gen 5935
gen 5936
mp 474 5920 5937
intro 5938
= 649 4037
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
= 2111 3034
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
spec 5951 1 899
= 451 449
spec 5941 5 899
+ 132 991
= 1 5957
refl 449
law 5959
subst 5958 449 451 899 5960
mp 5955 5956 5961
intro 5962
mp 5943 5954 5963
intro 5964
mp 5953 899 5965
intro 5966
gen 5967
mp 454 899 5968
intro 5969
dne 5970
mp 5946 899 5971
intro 5972
gen 5973
mp 457 899 5974
intro 5975
dne 5976
intro 5977
gen 5978
gen 5979
gen 5980
mp 471 5939 5981
intro 5982
= 450 117
imp 5984 89
all 5985
imp 5986 89
+ 117 151
= 450 5988
imp 5989 89
all 5990
imp 5991 89
= 450 151
imp 5993 89
all 5994
imp 5995 89
= 571 4227
imp 5997 89
all 5998
imp 5999 89
= 571 132
imp 6001 89
all 6002
imp 6003 89
imp 6000 6004
imp 4271 6005
= 737 18
imp 6007 89
all 6008
imp 6009 89
= 737 17
imp 6011 89
all 6012
imp 6013 89
imp 6010 6014
imp 4312 6015
all 6016
spec 430 117 899
spec 6017 17 6018
spec 6006 153 6019
= 153 153
spec 5994 5 899
refl 153
law 6023
mp 6021 6022 6024
intro 6025
mp 5996 6020 6026
= 315 432
spec 5990 1 899
= 448 1
= 1 5988
refl 432
law 6032
subst 6031 432 433 899 6033
+ 0 448
= 1 6035
= 6035 1
+ 0 4538
spec 3 4538 899
= 6035 2
* 1 132
= 450 6041
spec 66 117 899
spec 6042 1 6043
refl 433
law 6045
subst 6040 315 4538 6044 6046
subst 6037 6038 4538 6039 6047
subst 6036 433 4538 6048 6046
subst 6030 4538 433 6049 6044
subst 6030 433 432 6034 6050
mp 6028 6029 6051
intro 6052
mp 5992 6027 6053
mp 5987 899 6054
intro 6055
gen 6056
mp 436 899 6057
intro 6058
dne 6059
mp 413 899 6060
intro 6061
gen 6062
mp 439 899 6063
intro 6064
dne 6065
intro 6066
gen 6067
gen 6068
mp 447 5983 6069
intro 6070
= 315 4066
imp 6072 89
all 6073
imp 6074 89
= 450 18
imp 6076 89
all 6077
imp 6078 89
imp 6079 2598
imp 980 6080
= 571 17
imp 6082 89
all 6083
imp 6084 89
= 571 18
imp 6086 89
all 6087
imp 6088 89
imp 6089 4271
imp 6085 6090
all 6091
spec 425 17 899
spec 6092 1 6093
spec 6081 5 6094
mp 421 6095 899
spec 1489 1 1490
subst 2598 8 13 6097 899
mp 6075 6096 6098
intro 6099
intro 6100
gen 6101
gen 6102
gen 6103
mp 431 6071 6104
intro 6105
= 450 602
imp 6107 89
all 6108
+ 4440 1
= 6110 132
imp 6111 89
all 6112
imp 6113 89
refl 17
law 6115
subst 313 17 0 899 6116
spec 92 132 899
subst 4312 0 17 6117 6118
intro 6119
= 118 0
imp 6121 89
all 6122
imp 6123 89
spec 408 17 899
+ 0 132
= 4170 6126
imp 6127 89
all 6128
imp 6129 89
+ 0 5
= 4645 6131
imp 6132 89
all 6133
imp 6134 89
= 133 0
imp 6136 89
all 6137
imp 6138 89
imp 6135 6139
+ 4240 1
= 6141 18
imp 6142 89
all 6143
imp 6144 89
imp 6145 4825
all 6146
spec 171 17 899
spec 6147 0 6148
spec 6140 117 6149
= 6110 6126
imp 6151 89
all 6152
imp 6153 89
= 4170 4440
imp 6155 89
all 6156
imp 6157 89
+ 477 132
= 4184 6159
imp 6160 89
all 6161
imp 6162 89
+ 6159 1
= 6164 5
imp 6165 89
all 6166
imp 6167 89
imp 6168 4196
imp 6163 6169
+ 0 117
spec 4211 602 4212
spec 6170 6171 6172
= 570 602
= 4169 1
imp 6175 4196
spec 115 570 899
spec 6176 602 6177
= 1 4440
spec 3922 17 3923
refl 602
law 6181
subst 6179 602 570 6180 6182
mp 6174 6178 6183
mp 6158 6173 6184
= 133 6126
imp 6186 89
all 6187
imp 6188 89
= 6164 477
imp 6190 89
all 6191
imp 6192 89
imp 4226 6168
imp 6193 6194
+ 734 477
+ 6196 1
= 6197 17
imp 6198 89
all 6199
imp 6200 89
= 6197 5
imp 6202 89
all 6203
imp 6204 89
imp 113 6205
imp 6201 6206
all 6207
spec 130 602 899
spec 6208 117 6209
spec 6195 6171 6210
mp 6114 6211 899
= 117 6171
imp 2752 4226
spec 115 117 899
spec 6214 6171 6215
= 1 6126
spec 3 117 899
refl 6171
law 6219
subst 6217 6171 117 6218 6220
mp 6213 6216 6221
mp 6189 6212 6222
mp 6154 6185 6223
mp 6130 6150 6224
mp 6124 6125 6225
mp 270 6120 6226
intro 6227
= 2747 132
imp 6229 89
all 6230
imp 6231 89
= 6110 568
imp 6233 89
all 6234
imp 6235 89
= 6164 4596
imp 6237 89
all 6238
imp 6239 89
+ 4596 1
= 6241 5
imp 6242 89
all 6243
imp 6244 89
imp 6245 6168
imp 6240 6246
spec 6208 450 6209
spec 6247 117 6248
= 602 450
= 4440 1
imp 6251 6168
spec 115 602 899
spec 6252 450 6253
= 1 568
refl 450
law 6256
subst 6255 450 602 899 6257
mp 6250 6254 6258
mp 6236 6249 6259
= 4930 132
imp 6261 89
all 6262
imp 6263 89
= 2747 991
imp 6265 89
all 6266
imp 6267 89
= 6241 2764
imp 6269 89
all 6270
imp 6271 89
+ 2764 1
= 6273 5
imp 6274 89
all 6275
imp 6276 89
imp 6277 6245
imp 6272 6278
+ 3529 1
= 6280 17
imp 6281 89
all 6282
imp 6283 89
= 6280 5
imp 6285 89
all 6286
imp 6287 89
imp 113 6288
imp 6284 6289
all 6290
spec 130 450 899
spec 6291 448 6292
spec 6279 117 6293
= 3583 734
imp 6295 89
all 6296
imp 6297 89
= 6241 735
imp 6299 89
all 6300
imp 6301 89
imp 113 6302
imp 6298 6303
= 3831 2176
imp 6305 89
all 6306
imp 6307 89
+ 3537 1
= 6309 2498
imp 6310 89
all 6311
imp 6312 89
imp 113 6313
imp 6308 6314
all 6315
= 3886 117
imp 6317 89
all 6318
imp 6319 89
+ 3534 1
= 6321 153
imp 6322 89
all 6323
imp 6324 89
imp 113 6325
imp 6320 6326
all 6327
all 6328
spec 162 132 899
spec 6329 132 6330
spec 6316 1 6331
spec 6304 5 6332
spec 97 132 899
mp 4237 6333 6334
mp 209 6335 5927
mp 6268 6294 6336
= 448 117
= 991 1
imp 6339 6277
spec 115 448 899
spec 6340 117 6341
mp 6338 6342 899
mp 6264 6337 6343
mp 6232 6260 6344
mp 6114 6228 6345
mp 984 899 6346
intro 6347
= 737 132
imp 6349 89
all 6350
imp 6351 89
spec 6350 1 899
= 4037 4440
+ 1 735
= 6355 3921
= 735 132
imp 6356 6357
+ 1 3537
= 6359 13
= 3537 5
imp 6360 6361
all 6362
spec 46 571 899
spec 6363 117 6364
spec 6358 132 6365
= 736 1
+ 991 571
+ 2764 735
= 6369 1
* 477 25
* 734 140
= 6372 1
= 6372 737
refl 6371
law 6375
subst 6374 25 5 899 6376
subst 6373 568 4440 899 6377
= 1 6372
* 734 118
+ 2764 737
= 6380 6381
* 2176 8
+ 2498 2500
= 6383 6384
all 6385
spec 74 477 899
spec 6386 17 6387
spec 6382 1 6388
subst 6379 6371 6368 6389 6376
subst 6370 6371 4440 6378 6390
= 736 6355
= 1 2764
refl 991
law 6394
subst 6393 991 132 899 6395
refl 4037
law 6397
subst 6392 132 991 6396 6398
subst 6367 6368 4440 6391 6399
mp 6354 6366 6400
mp 981 6353 6401
intro 6402
mp 6352 899 6403
intro 6404
gen 6405
mp 112 899 6406
intro 6407
dne 6408
mp 984 899 6409
intro 6410
mp 205 6348 6411
intro 6412
dne 6413
mp 984 899 6414
intro 6415
gen 6416
mp 6109 899 6417
intro 6418
dne 6419
mp 980 899 6420
intro 6421
gen 6422
mp 412 899 6423
intro 6424
dne 6425
intro 6426
intro 6427
gen 6428
gen 6429
gen 6430
mp 426 6106 6431
intro 6432
spec 219 1 899
spec 218 0 6434
mp 407 6435 899
mp 102 6436 4840
intro 6437
gen 6438
mp 409 6433 6439
intro 6440
spec 939 1 899
subst 333 5 389 899 1252
= 1597 1
= 1600 1
+ 1 55
= 1603 8
spec 56 1 899
refl 6446
law 6449
subst 6447 55 1 6448 6450
+ 1 1433
= 1600 6452
refl 1473
law 6454
subst 6453 55 1 6448 6455
subst 6445 6446 389 6451 6456
spec 1474 1 1480
subst 6444 1473 389 6457 6458
= 849 64
subst 6460 359 1386 1532 1790
subst 1710 1472 389 6459 6461
subst 1710 389 5 6443 6462
mp 394 6442 6463
intro 6464
mp 941 899 6465
intro 6466
gen 6467
mp 392 899 6468
intro 6469
dne 6470
intro 6471
mp 398 899 6472
spec 921 1 899
subst 1788 371 5 899 1790
subst 519 371 389 6462 6475
mp 390 6474 6476
intro 6477
mp 923 899 6478
intro 6479
gen 6480
mp 396 899 6481
intro 6482
dne 6483
intro 6484
mp 399 6473 6485
intro 6486
gen 6487
mp 403 6441 6488
intro 6489
= 8 51
imp 6491 89
all 6492
imp 6493 89
spec 218 51 6434
spec 357 1 899
spec 356 51 6496
mp 380 899 899
intro 6498
intro 6499
mp 382 899 6500
intro 6501
dne 6502
spec 231 51 899
mp 366 6503 6504
mp 370 899 899
intro 6506
intro 6507
mp 378 6505 6508
intro 6509
dne 6510
mp 370 6497 6511
mp 6494 6495 6512
mp 225 6513 4845
intro 6514
intro 6515
gen 6516
gen 6517
mp 388 6490 6518
intro 6519
+ 1492 1
= 6521 1488
imp 6522 89
all 6523
imp 6524 89
= 4645 18
imp 6526 89
all 6527
imp 6528 89
imp 6529 4159
all 6530
spec 171 5 899
spec 6531 1 6532
spec 169 51 6533
= 174 1488
imp 6535 89
all 6536
imp 6537 89
= 6521 173
imp 6539 89
all 6540
imp 6541 89
+ 117 51
+ 6543 1
= 6544 233
imp 6545 89
all 6546
imp 6547 89
= 6544 5
imp 6549 89
all 6550
imp 6551 89
imp 1673 6552
imp 6548 6553
+ 132 51
+ 6555 1
= 6556 17
imp 6557 89
all 6558
imp 6559 89
= 6556 5
imp 6561 89
all 6562
imp 6563 89
imp 113 6564
imp 6560 6565
all 6566
spec 130 1488 899
spec 6567 6 6568
spec 6554 1594 6569
= 1488 6
imp 1494 6552
spec 115 1488 899
spec 6572 6 6573
= 1 173
refl 6
law 6576
subst 6575 6 1387 1511 6577
subst 1494 1387 6 6578 1491
mp 6571 6574 6579
mp 6542 6570 6580
= 7 1488
imp 6582 89
all 6583
imp 6584 89
imp 191 1673
imp 5368 6586
spec 4014 198 4015
spec 6587 1594 6588
mp 178 6589 899
= 198 1594
= 6 1
imp 6592 191
spec 115 198 899
spec 6593 1594 6594
= 1 1488
spec 15 1 899
spec 14 51 6597
refl 1594
law 6599
subst 6596 1594 221 6598 6600
= 1488 1
s 2692
= 1496 198
add0 1
law 6605
refl 6603
law 6607
subst 6604 2692 1 6606 6608
addS 1 0
law 6610
subst 6602 6603 198 6609 6611
subst 6596 1594 198 6612 6600
subst 6592 1594 221 6598 6613
subst 6592 221 1594 6601 6614
mp 6591 6595 6615
mp 6585 6590 6616
mp 6538 6581 6617
mp 6525 6534 6618
intro 6619
gen 6620
gen 6621
mp 358 6520 6622
intro 6623
= 256 132
imp 6625 89
imp 255 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 225 6634
spec 268 5 899
spec 6635 1 6636
mp 225 6637 4845
imp 327 89
all 6639
imp 6640 89
imp 5025 89
all 6642
imp 6643 89
spec 6642 1 899
imp 286 5025
imp 517 5051
all 6647
imp 5145 5078
all 6649
all 6650
spec 331 117 899
spec 6651 17 6652
spec 6648 5 6653
spec 6646 1 6654
mp 260 6655 899
mp 327 6645 6656
intro 6657
mp 6644 899 6658
intro 6659
gen 6660
mp 262 899 6661
intro 6662
dne 6663
mp 6641 899 6664
intro 6665
gen 6666
mp 265 6638 6667
intro 6668
dne 6669
mp 353 899 6670
intro 6671
= 5 5
imp 196 6673
+ 59 17
= 6675 17
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 191 6680
imp 6681 89
imp 225 6682
imp 6683 89
imp 6674 6684
imp 6685 89
spec 351 5 899
intro 1252
mp 6674 899 6688
spec 1901 1 1902
mp 225 6690 899
mp 1899 6691 4353
intro 6692
dne 6693
intro 6694
mp 6683 6689 6695
intro 6696
mp 6686 6687 6697
intro 6698
mp 353 899 6699
intro 6700
mp 197 6672 6701
intro 6702
dne 6703
gen 6704
gen 6705
mp 355 6624 6706
intro 6707
spec 1901 17 1902
= 221 173
imp 6710 89
all 6711
imp 6712 89
imp 191 225
imp 6713 6714
spec 2216 198 2217
spec 6715 17 6716
spec 2224 1 2225
mp 102 6718 4840
mp 231 6717 6719
mp 255 899 899
intro 6721
intro 6722
mp 259 899 6723
intro 6724
dne 6725
mp 255 6720 6726
mp 276 6709 6727
mp 2953 6728 6117
intro 6729
dne 6730
intro 6731
mp 314 899 6732
mp 255 899 6726
spec 318 5 899
mp 259 899 5160
intro 6736
dne 6737
mp 257 6735 6738
intro 6739
mp 320 6734 6740
intro 6741
intro 6742
mp 324 6733 6743
intro 6744
intro 6745
gen 6746
gen 6747
gen 6748
gen 6749
mp 332 6708 6750
intro 6751
imp 4964 89
imp 517 89
all 6754
imp 6755 89
imp 2353 6756
imp 6757 89
imp 2349 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
spec 6761 5 899
imp 286 5135
imp 517 5039
all 6766
imp 5145 5065
all 6768
all 6769
spec 297 117 899
spec 6770 17 6771
spec 6767 5 6772
spec 6765 1 6773
mp 260 6774 899
mp 293 6764 6775
intro 6776
mp 6763 899 6777
intro 6778
gen 6779
mp 262 899 6780
intro 6781
dne 6782
mp 6753 899 6783
intro 6784
gen 6785
mp 265 6638 6786
intro 6787
dne 6788
mp 310 899 6789
intro 6790
imp 196 2627
+ 2682 1
= 6793 17
imp 6794 89
imp 338 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 225 6800
imp 6801 89
imp 6792 6802
imp 6803 89
spec 308 0 899
mp 6792 899 2679
mp 6801 6806 6695
intro 6807
mp 6804 6805 6808
intro 6809
mp 310 899 6810
intro 6811
mp 197 6791 6812
intro 6813
dne 6814
gen 6815
gen 6816
mp 312 6752 6817
intro 6818
mp 272 899 6732
spec 287 1 899
mp 260 6821 899
intro 6822
intro 6823
mp 290 6820 6824
intro 6825
intro 6826
gen 6827
gen 6828
gen 6829
gen 6830
mp 298 6819 6831
intro 6832
spec 226 1 899
mp 225 6834 899
imp 4958 89
all 6836
imp 6837 89
imp 4970 89
all 6839
imp 6840 89
subst 333 5 198 899 1252
= 7 173
imp 6843 89
all 6844
imp 6845 89
+ 5388 5
= 6847 132
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 89
all 6855
spec 250 1 899
spec 249 17 6857
= 7 475
imp 6859 89
all 6860
imp 6861 89
+ 5399 1
= 6863 477
imp 6864 89
imp 6862 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
= 7 478
imp 6874 89
all 6875
imp 6876 89
+ 483 1
= 6878 734
imp 6879 89
imp 6877 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
spec 6886 1 899
= 174 233
imp 6890 89
all 6891
imp 6892 89
imp 6893 6849
imp 6894 89
spec 6868 5 899
mp 6893 899 899
mp 6848 6897 899
intro 6898
mp 6895 6896 6899
intro 6900
mp 6870 6889 6901
intro 6902
mp 6888 899 6903
intro 6904
gen 6905
mp 6850 899 6906
intro 6907
dne 6908
intro 6909
mp 6851 899 899
intro 6911
intro 6912
mp 6853 899 6913
intro 6914
dne 6915
mp 6851 6910 6916
intro 6917
mp 6846 899 899
intro 6919
intro 6920
mp 6853 899 6921
intro 6922
dne 6923
mp 6846 6918 6924
intro 6925
mp 6854 6926 899
mp 6873 899 6927
intro 6928
gen 6929
mp 6856 6858 6930
intro 6931
dne 6932
subst 6841 198 5 6842 6933
mp 6838 899 6934
intro 6935
gen 6936
mp 201 6835 6937
intro 6938
dne 6939
intro 6940
gen 6941
gen 6942
mp 269 6833 6943
intro 6944
= 239 173
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 237 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 249 6955
all 6956
= 6847 0
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6846 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
ind 249
+ 58 0
= 6969 0
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 231 6974
imp 6975 89
spec 6965 0 899
spec 231 1 899
mp 231 899 6978
* 198 0
+ 6980 0
= 6981 0
spec 6971 0 899
* 6 0
+ 6984 0
= 6985 1
mul0 198
law 6987
add0 6980
law 6989
subst 6986 6980 0 6988 6990
mp 6982 6983 6991
intro 6992
mp 6973 6979 6993
intro 6994
mp 6976 6977 6995
intro 6996
mp 6967 6968 6997
+ 486 5
= 6999 233
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6862 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
mp 243 899 899
intro 7010
intro 7011
mp 245 899 7012
intro 7013
dne 7014
* 478 1
+ 7016 5
= 7017 475
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 6877 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
= 6 233
imp 7028 89
s 173
+ 7030 1
= 7031 475
imp 7032 89
all 7033
imp 7034 89
+ 486 173
= 7036 233
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7035 7041
imp 7042 89
spec 7025 6 899
= 174 475
imp 7045 89
all 7046
imp 7047 89
imp 1487 89
s 233
+ 7050 1
= 7051 5
imp 7052 89
all 7053
imp 7054 89
imp 7049 7055
imp 1673 7056
spec 215 6 899
spec 7057 233 7058
mp 7048 7059 899
mp 7029 7060 899
mp 7035 899 7061
+ 238 6
= 7063 173
spec 7038 1 899
+ 483 173
= 7066 1
s 239
+ 483 17
s 7069
= 7070 198
refl 7068
law 7072
subst 7071 239 17 899 7073
addS 238 5
law 7075
subst 7067 7068 173 7074 7076
mp 7064 7065 7077
intro 7078
mp 7040 7062 7079
intro 7080
mp 7043 7044 7081
intro 7082
mp 7027 899 7083
intro 7084
+ 486 0
= 7086 233
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 2207 7091
imp 7092 89
spec 7025 0 899
spec 231 117 899
mp 2207 899 7095
* 233 198
+ 7097 0
= 7098 173
spec 7088 198 899
+ 5815 0
= 7101 1
+ 238 233
= 5658 1
+ 64 1
+ 64 173
= 7105 7106
= 1 475
subst 6575 6 233 899 6577
refl 233
law 7110
subst 7108 233 6 7109 7111
+ 58 6
refl 7113
law 7114
subst 7107 6 233 7112 7115
subst 7104 7063 173 7077 7116
mulS 233 1
law 7118
add0 7097
law 7120
subst 7102 7097 7103 7119 7121
subst 7102 7103 173 7117 7122
mp 7099 7100 7123
intro 7124
mp 7090 7096 7125
intro 7126
mp 7093 7094 7127
intro 7128
mp 7027 899 7129
intro 7130
mp 7029 7085 7131
intro 7132
dne 7133
mp 7027 899 7134
intro 7135
gen 7136
mp 242 7015 7137
intro 7138
dne 7139
intro 7140
mp 237 899 899
intro 7142
intro 7143
mp 245 899 7144
intro 7145
dne 7146
mp 237 7141 7147
mp 7009 899 7148
intro 7149
gen 7150
mp 248 899 7151
intro 7152
dne 7153
intro 7154
gen 7155
mp 6957 6998 7156
gen 7157
mp 251 6945 7158
intro 7159
gen 6719
mp 232 7160 7161
intro 7162
spec 203 1 899
mp 197 7164 6693
intro 7165
gen 7166
mp 227 7163 7167
intro 7168
spec 4014 1 4015
spec 4068 5 7170
imp 520 1673
imp 126 7172
spec 215 5 899
spec 7173 1 7174
mp 113 7175 899
mp 192 7176 899
mp 191 7171 7177
mp 209 7178 899
mp 4093 4094 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
mp 220 7169 7186
intro 7187
mp 197 7164 899
= 476 117
imp 7190 89
all 7191
imp 7192 89
spec 7191 1 899
+ 475 5
= 7195 1
= 1 138
refl 140
law 7198
subst 7197 140 17 899 7199
subst 313 17 140 7200 6116
= 7195 133
+ 51 3628
+ 117 198
+ 132 6
= 1 7205
= 7205 1
+ 117 221
+ 132 1387
= 7209 1
+ 51 118
+ 51 4227
= 7212 221
spec 3922 1 3923
refl 7211
law 7215
subst 7213 118 3628 7214 7216
+ 132 221
+ 51 133
= 7218 7219
+ 477 8
+ 5 3571
= 7221 7222
all 7223
spec 34 117 899
spec 7224 51 7225
spec 7220 1 7226
subst 7210 7211 7203 7217 7227
= 7205 133
refl 7204
law 7230
subst 7229 198 221 6614 7231
subst 7207 7208 7203 7228 7232
subst 7206 7204 7203 7233 7231
+ 51 117
+ 7235 1
+ 51 132
+ 7237 5
= 7238 1
+ 7237 1
= 7240 7219
spec 1418 117 1419
spec 7241 1 7242
subst 7239 7211 7203 7217 7243
= 7195 13
= 475 1
spec 3922 51 3923
= 1 6555
= 6555 1
s 3421
s 4481
= 7251 198
refl 7250
law 7253
subst 7252 3421 117 3423 7254
addS 117 0
law 7256
subst 7249 7250 233 7255 7257
refl 6543
law 7259
subst 7248 6543 233 7258 7260
subst 7246 6543 7235 7247 7261
refl 498
law 7263
subst 7245 233 7235 7262 7264
subst 7196 7236 7203 7244 7265
subst 7196 7203 7204 7234 7266
subst 7202 198 5 6842 7267
subst 7196 140 17 7201 7268
mp 2070 7194 7269
intro 7270
mp 7193 899 7271
intro 7272
gen 7273
mp 201 7189 7274
intro 7275
dne 7276
mp 2073 899 7277
intro 7278
= 117 118
subst 7280 0 1 4353 4359
subst 4345 25 5 899 7281
mp 37 899 7282
intro 7283
dne 7284
mp 2073 899 7285
intro 7286
mp 197 7279 7287
intro 7288
dne 7289
mp 2073 899 7290
intro 7291
gen 7292
mp 112 899 7293
intro 7294
dne 7295
intro 7296
intro 7297
gen 7298
gen 7299
mp 216 7188 7300
intro 7301
imp 191 89
= 8 173
imp 7304 89
all 7305
imp 7306 89
imp 7303 7307
all 7308
imp 211 7309
all 7310
imp 102 89
imp 7312 407
all 7313
ind 211
mp 102 899 4840
intro 7316
dne 7317
intro 7318
gen 7319
mp 7314 7315 7320
= 25 233
imp 7322 89
all 7323
imp 7324 89
= 8 475
imp 7326 89
all 7327
imp 7328 89
spec 180 1 899
spec 179 17 7330
imp 4005 89
imp 7332 5377
spec 7333 1 899
imp 4005 5336
spec 180 17 899
spec 7335 1 7336
mp 126 7337 899
subst 2211 198 5 6842 7338
mp 2073 899 7339
intro 7340
mp 4129 7334 7341
mp 3974 7331 7342
subst 7329 198 5 6842 7343
mp 7325 899 7344
intro 7345
gen 7346
mp 201 7189 7347
intro 7348
dne 7349
mp 7307 899 7350
intro 7351
= 8 233
imp 7353 89
all 7354
imp 7355 89
spec 102 6 899
subst 7356 0 1 4353 7357
mp 7307 899 7358
intro 7359
mp 197 7352 7360
intro 7361
dne 7362
intro 7363
gen 7364
intro 7365
gen 7366
mp 7311 7321 7367
mp 212 7302 7368
intro 7369
= 198 0
imp 7371 89
= 6 198
imp 7373 89
all 7374
imp 7375 89
imp 7372 7376
imp 203 7377
all 7378
imp 2627 89
= 0 198
imp 7381 89
all 7382
imp 7383 89
imp 7380 7384
ind 203
mp 2627 899 2678
intro 7387
dne 7388
intro 7389
mp 7385 7386 7390
= 198 198
spec 7374 1 899
refl 198
law 7394
mp 7392 7393 7395
intro 7396
intro 7397
intro 7398
gen 7399
mp 7379 7391 7400
mp 204 7370 7401
intro 7402
mp 191 7171 899
spec 115 1 899
spec 114 5 7405
mp 361 7406 3392
mp 209 7404 7407
mp 4093 4094 7408
intro 7409
intro 7410
gen 7411
gen 7412
mp 195 7403 7413
intro 7414
nz 1
law 7416
+ 5 198
= 7418 1495
+ 1 6
= 7420 2692
= 6 0
imp 7421 7422
+ 1 173
= 7424 13
= 173 5
imp 7425 7426
all 7427
spec 46 198 899
spec 7428 0 7429
spec 7423 5 7430
+ 17 6
= 7432 1
+ 173 5
= 7434 1
subst 7435 5 1495 4452 899
+ 51 13
= 1 7434
+ 1389 5
= 7439 1
+ 51 18
= 7441 221
refl 1416
law 7443
subst 7442 8 13 6097 7444
spec 1414 1 1420
subst 7440 1416 7437 7445 7446
= 7434 13
refl 7
law 7449
subst 7448 6 1387 1511 7450
subst 7435 1415 7437 7447 7451
subst 7438 7 7437 7452 7450
+ 5 221
+ 17 1387
= 7455 1
spec 1402 1 1408
subst 7456 1416 7437 7445 7457
= 7432 25
refl 7418
law 7460
subst 7459 198 221 6614 7461
subst 7433 7454 7437 7458 7462
subst 7433 7437 7 7453 7463
subst 7433 7 1495 7436 7464
mp 7419 7431 7465
mp 7371 7417 7466
mp 89 899 7467
intro 7468
gen 7469
mp 184 899 7470
intro 7471
dne 7472
intro 7473
gen 7474
mp 187 7415 7475
intro 7476
spec 5366 1 899
+ 233 5
= 7479 198
subst 333 5 25 4331 1252
= 7479 1
+ 51 42
s 25
s 140
= 1 7485
= 7485 1
+ 42 51
+ 629 51
= 7489 1
+ 1 1389
= 7454 1416
spec 34 1 899
spec 33 51 7493
spec 7492 17 7494
+ 1 1492
+ 5 6543
= 7497 8
spec 3629 51 3630
refl 7496
law 7500
subst 7498 1492 1389 7499 7501
= 4095 1404
spec 23 1 899
spec 22 17 7504
spec 7503 51 7505
subst 7490 7496 7491 7502 7506
subst 7490 7491 7483 7495 7507
s 42
= 1 7489
+ 42 0
s 7511
+ 629 0
s 7513
= 7514 198
add0 42
law 7516
refl 7512
law 7518
subst 7515 7511 42 7517 7519
addS 42 0
law 7521
subst 7490 7512 7509 7520 7522
refl 7488
law 7524
subst 7510 7488 7509 7523 7525
= 7485 198
refl 7484
law 7528
subst 7527 25 42 3631 7529
subst 7487 7509 7488 7526 7530
subst 7487 7488 7483 7508 7531
subst 7486 7484 7483 7532 7529
+ 7235 5
= 7534 1
+ 51 140
= 7536 221
refl 1401
law 7538
subst 7537 25 42 3631 7539
= 7236 7211
spec 1418 17 1419
spec 7541 1 7542
subst 7535 1401 7483 7540 7543
= 7479 13
= 233 1
= 1 6543
= 6543 1
= 7250 198
refl 1498
law 7550
subst 7549 1497 17 3412 7551
addS 17 0
law 7553
subst 7548 1498 173 7552 7554
refl 1492
law 7556
subst 7547 1492 173 7555 7557
subst 7546 1492 1389 7499 7558
refl 174
law 7560
subst 7545 173 1389 7559 7561
subst 7482 1413 7483 7544 7562
subst 7482 7483 7484 7533 7563
subst 7480 25 5 7481 7564
mp 175 7478 7565
intro 7566
mp 5368 899 7567
intro 7568
gen 7569
mp 112 899 7570
intro 7571
dne 7572
intro 7573
gen 7574
gen 7575
mp 181 7477 7576
intro 7577
spec 135 1 899
+ 118 5
= 7580 18
= 4645 118
= 4227 117
imp 7582 7583
= 4239 8
= 4238 5
imp 7585 7586
all 7587
spec 40 118 899
spec 7588 17 7589
spec 7584 5 7590
+ 4227 17
= 7592 1
+ 1 629
+ 138 5
= 1 7595
= 7595 1
+ 567 5
= 7598 1
+ 5 3628
spec 1406 1 1407
spec 32 117 7601
+ 17 4227
= 7603 25
refl 1404
law 7605
subst 7604 118 3628 7214 7606
+ 17 133
= 4104 7608
spec 1560 117 1561
spec 7609 1 7610
subst 7599 1404 7600 7607 7611
subst 7599 7600 7594 7602 7612
= 7595 13
refl 164
law 7615
subst 7614 140 629 3924 7616
subst 7597 4095 7594 7613 7617
subst 7596 164 7594 7618 7616
+ 3628 5
+ 3979 17
= 7621 1
+ 1 140
+ 5 138
= 7624 8
refl 7623
law 7626
subst 7625 140 629 3924 7627
+ 3979 1
= 7629 4628
spec 22 117 7504
spec 7630 5 7631
subst 7622 7623 7594 7628 7632
= 7592 42
refl 7580
law 7635
subst 7634 118 3628 7214 7636
subst 7593 7620 7594 7633 7637
subst 7593 7594 164 7619 7638
subst 7593 164 18 899 7639
mp 7581 7591 7640
mp 119 7579 7641
intro 7642
mp 137 899 7643
intro 7644
gen 7645
mp 167 899 7646
intro 7647
dne 7648
intro 7649
gen 7650
gen 7651
gen 7652
mp 172 7578 7653
intro 7654
* 477 117
+ 7656 1
= 7657 151
imp 7658 89
all 7659
imp 7660 89
* 734 132
+ 7662 1
= 7663 7656
imp 7664 89
all 7665
imp 7666 89
* 5 117
+ 7668 450
+ 7656 7669
= 7670 151
spec 7665 7669 899
* 17 132
+ 7673 64
+ 7662 7674
= 7675 4538
= 1 4252
refl 4240
law 7678
subst 7677 4240 132 899 7679
subst 1181 132 4240 7680 5496
* 4252 5
+ 7673 7682
+ 7662 7683
* 4252 1
= 7684 7685
= 1 4227
refl 118
law 7688
subst 7687 118 17 899 7689
subst 313 17 118 7690 6116
= 7684 1
* 117 477
+ 7668 7693
+ 4612 7694
+ 64 7695
* 4240 118
* 4252 4227
= 1 7698
= 7698 1
* 3986 3628
+ 17 734
* 7702 3979
= 7703 1
+ 64 7668
+ 4612 7693
+ 7705 7706
* 5 17
+ 7708 7673
* 132 734
+ 4618 7710
+ 7709 7711
= 7712 1
+ 7668 7706
+ 64 7714
+ 7673 7711
+ 7708 7716
+ 7708 1
= 7717 7718
+ 7673 4623
+ 7673 1
+ 4618 7721
= 7720 7722
+ 7693 8
+ 7693 1
+ 5 7725
= 7724 7726
all 7727
spec 34 7668 899
spec 7728 4612 7729
spec 7723 7693 7730
refl 7715
law 7732
subst 7719 7714 7695 7731 7733
+ 7709 1
+ 7708 7721
= 7735 7736
* 17 117
+ 7738 5
+ 7739 1
+ 7738 8
= 7740 7741
all 7742
spec 23 64 899
spec 7743 7668 7744
spec 7737 7706 7745
subst 7713 7715 7696 7734 7746
* 5 3628
* 477 3628
+ 7748 7749
* 17 3979
* 734 3979
+ 7751 7752
= 7753 1
+ 7705 7749
+ 7709 7752
= 7756 7735
= 7752 1
+ 571 7656
+ 735 7662
= 7760 1
+ 4612 7656
+ 4618 7662
= 7763 4623
spec 4655 117 4656
refl 7762
law 7766
subst 7764 7656 7693 7765 7767
+ 1 7662
= 7760 7769
refl 7759
law 7771
subst 7770 571 4612 4657 7772
subst 7761 7762 7706 7768 7773
* 734 8
+ 735 737
= 7775 7776
spec 6386 1 6387
spec 7777 117 7778
subst 7758 7759 7706 7774 7779
refl 7755
law 7781
subst 7757 7749 7706 7780 7782
+ 1 7752
= 7753 7784
= 7751 1
+ 59 7668
+ 69 7673
+ 1 7673
= 7788 7789
refl 7787
law 7791
subst 7790 59 64 909 7792
* 117 8
+ 153 315
= 7794 7795
all 7796
spec 74 5 899
spec 7797 1 7798
spec 72 117 7799
subst 7786 7787 7705 7793 7800
refl 7750
law 7802
subst 7785 7748 7705 7801 7803
subst 7754 7755 7707 7783 7804
* 7702 1
+ 70 737
= 7806 7807
* 140 1
+ 315 59
= 7809 7810
all 7811
spec 80 5 899
spec 7812 477 7813
spec 7808 3628 7814
subst 7704 7750 7707 7805 7815
subst 7704 7707 7696 7747 7816
* 3986 118
* 7702 4227
= 7819 7806
refl 7818
law 7821
subst 7820 118 3628 7214 7822
* 1 4227
= 7698 7824
spec 3701 5 3702
refl 7697
law 7827
subst 7825 4240 3986 7826 7828
subst 7700 7818 7701 7823 7829
subst 7700 7701 7696 7817 7830
subst 7699 7697 7696 7831 7828
+ 4612 7668
+ 64 7833
+ 7693 7834
+ 4618 7673
+ 7708 7836
+ 7710 7837
= 7838 1
+ 7693 7833
+ 64 7840
+ 7710 7836
+ 7708 7842
= 7843 7718
= 7842 1
+ 7693 7668
+ 4612 7846
+ 7710 7673
+ 4618 7848
= 7849 4623
+ 7710 1
+ 1 7710
= 7851 7852
spec 15 7693 899
spec 7853 7668 7854
refl 7847
law 7856
subst 7850 7846 7694 7855 7857
+ 7710 4623
+ 4618 7851
= 7859 7860
* 477 2176
+ 7862 8
+ 7862 1
+ 5 7864
= 7863 7865
all 7866
spec 34 7693 899
spec 7867 4612 7868
spec 7861 7668 7869
subst 7845 7847 7695 7858 7870
refl 7841
law 7872
subst 7844 7840 7695 7871 7873
+ 7710 7718
+ 7708 7851
= 7875 7876
spec 7867 64 7868
spec 7877 7833 7878
subst 7839 7841 7696 7874 7879
* 4240 1
+ 7668 7881
+ 7693 7882
+ 7710 7683
= 7884 7851
= 7683 1
+ 64 4612
+ 7668 7887
+ 7708 4618
+ 7673 7889
= 7890 1
+ 7668 4612
+ 64 7892
+ 7673 4618
+ 7708 7894
= 7895 7718
= 7721 7789
spec 15 7668 899
spec 7897 4612 7898
refl 7893
law 7900
subst 7896 7892 7833 7899 7901
+ 7673 7718
= 7903 7736
spec 7728 64 7729
spec 7904 4612 7905
subst 7891 7893 7834 7902 7906
= 7683 7721
= 7682 1
* 3986 1
* 7702 5
= 7911 1
+ 59 571
+ 69 735
= 7914 1
+ 64 571
+ 7708 735
= 7917 7718
refl 7916
law 7919
subst 7918 571 4612 4657 7920
= 7914 6355
refl 7913
law 7923
subst 7922 59 64 909 7924
subst 7915 7916 7887 7921 7925
spec 7808 1 7814
subst 7912 7913 7887 7926 7927
= 7682 64
refl 7881
law 7930
subst 7929 4240 3986 7826 7931
subst 7909 7910 7887 7928 7932
refl 7882
law 7934
subst 7908 7881 7887 7933 7935
subst 7886 7888 7834 7907 7936
refl 7883
law 7938
subst 7885 7882 7834 7937 7939
+ 1 7683
= 7684 7941
+ 7656 7882
refl 7943
law 7944
subst 7942 7656 7693 7765 7945
subst 7692 7883 7835 7940 7946
subst 7692 7835 7696 7880 7947
subst 7692 7696 7697 7832 7948
subst 7686 118 17 7691 7949
subst 7676 4240 132 7681 7950
mp 7671 7672 7951
intro 7952
mp 7667 899 7953
intro 7954
gen 7955
mp 121 899 7956
intro 7957
dne 7958
mp 7661 899 7959
intro 7960
gen 7961
mp 136 899 7962
intro 7963
dne 7964
intro 7965
intro 7966
gen 7967
gen 7968
gen 7969
gen 7970
mp 163 7655 7971
intro 7972
+ 477 117
+ 7974 1
= 7975 138
imp 7976 89
all 7977
imp 7978 89
+ 734 132
+ 7980 1
= 7981 7974
imp 7982 89
all 7983
imp 7984 89
+ 7974 8
= 7986 138
spec 7983 8 899
+ 7980 18
= 7989 3628
= 7989 4253
= 7989 1
+ 5 4576
+ 1 7993
+ 4240 118
+ 4252 4227
= 1 7996
= 7996 1
+ 3986 3628
+ 7702 3979
= 8000 1
+ 1 4576
+ 5 8002
spec 32 4576 7601
+ 477 3628
+ 5 8005
+ 734 3979
+ 17 8007
= 8008 25
= 8007 1
+ 1 7974
+ 5 7980
= 8012 8
spec 3701 117 3702
refl 8011
law 8015
subst 8013 7974 4576 8014 8016
+ 2176 8
+ 5 3831
= 8018 8019
all 8020
spec 34 477 899
spec 8021 1 8022
spec 3585 117 8023
subst 8010 8011 8002 8017 8024
refl 8006
law 8026
subst 8009 8005 8002 8025 8027
+ 7702 1
+ 17 3583
= 8029 8030
spec 1560 477 1561
spec 8031 3628 8032
subst 8001 8006 8003 8028 8033
subst 8001 8003 7994 8004 8034
+ 3986 118
+ 7702 4227
= 8037 8029
refl 8036
law 8039
subst 8038 118 3628 7214 8040
+ 1 4227
= 7996 8042
refl 7995
law 8044
subst 8043 4240 3986 7826 8045
subst 7998 8036 7999 8041 8046
subst 7998 7999 7994 8035 8047
subst 7997 7995 7994 8048 8045
+ 4576 13
+ 4586 4066
= 8051 1
+ 1 3986
+ 117 8053
+ 5 7702
+ 132 8055
= 8056 1
+ 117 3986
+ 1 8058
+ 132 7702
+ 5 8060
= 8061 8
+ 132 25
= 8063 7608
spec 7224 5 7225
spec 8064 477 8065
refl 8059
law 8067
subst 8062 8058 7993 8066 8068
spec 7224 1 7225
spec 4629 3986 8070
subst 8057 8059 7994 8069 8071
+ 477 13
+ 117 8073
+ 734 4066
+ 132 8075
= 8076 133
= 8075 1
+ 1 4240
+ 5 4252
= 8080 8
refl 8079
law 8082
subst 8081 4240 3986 7826 8083
spec 3585 5 8023
subst 8078 8079 8053 8084 8085
refl 8074
law 8087
subst 8077 8073 8053 8086 8088
+ 4586 1
+ 132 3583
= 8090 8091
= 6141 7221
all 8093
spec 23 117 899
spec 8094 477 8095
spec 8092 13 8096
subst 8052 8074 8054 8089 8097
subst 8052 8054 7994 8072 8098
+ 4576 8
+ 4586 18
= 8101 8090
refl 8100
law 8103
subst 8102 8 13 6097 8104
+ 1 18
= 7989 8106
refl 7986
law 8108
subst 8107 7974 4576 8014 8109
subst 7992 8100 8050 8105 8110
subst 7992 8050 7994 8099 8111
subst 7992 7994 7995 8049 8112
subst 7991 118 17 7691 8113
subst 7990 4240 132 7681 8114
mp 7987 7988 8115
intro 8116
mp 7985 899 8117
intro 8118
gen 8119
mp 121 899 8120
intro 8121
dne 8122
mp 7979 899 8123
intro 8124
gen 8125
mp 136 899 8126
intro 8127
dne 8128
intro 8129
intro 8130
gen 8131
gen 8132
gen 8133
gen 8134
mp 150 7973 8135
intro 8136
= 4627 17
spec 4927 8 899
+ 477 18
= 8140 1
= 8140 13
= 1 4238
refl 4227
law 8144
subst 8143 4227 117 899 8145
refl 117
law 8147
subst 1153 117 4227 8146 8148
+ 1 3979
+ 4238 5
= 1 8151
= 8151 1
+ 4116 5
= 8154 1
+ 5 3921
spec 32 132 7601
+ 17 4240
= 8158 25
spec 3573 1 3574
refl 4628
law 8161
subst 8159 133 3921 8160 8162
+ 17 3571
= 4117 8164
spec 1560 132 1561
spec 8165 1 8166
subst 8155 4628 8156 8163 8167
subst 8155 8156 8150 8157 8168
= 8151 13
spec 3573 5 3574
refl 4645
law 8172
subst 8170 4227 3979 8171 8173
subst 8153 7629 8150 8169 8174
subst 8152 4645 8150 8175 8173
+ 132 13
+ 477 4066
= 8178 1
+ 5 4238
= 8180 8
refl 8042
law 8182
subst 8181 4227 3979 8171 8183
spec 3586 1 3587
spec 7223 5 8185
subst 8179 8042 8150 8184 8186
= 8140 3571
refl 4627
law 8189
subst 8188 8 13 6097 8190
subst 8141 8177 8150 8187 8191
subst 8141 8150 4645 8176 8192
subst 8142 4227 117 8149 8193
subst 8141 118 17 7691 8194
mp 8138 8139 8195
intro 8196
mp 4929 899 8197
intro 8198
gen 8199
mp 121 899 8200
intro 8201
dne 8202
mp 4159 899 8203
intro 8204
gen 8205
mp 121 899 8206
intro 8207
dne 8208
intro 8209
intro 8210
gen 8211
gen 8212
gen 8213
mp 131 8137 8214
intro 8215
= 1495 1
spec 111 0 899
= 1497 1
subst 8219 5 1 899 1501
mp 8217 8218 8220
intro 8221
intro 8222
gen 8223
gen 8224
mp 116 8216 8225
intro 8226
= 1594 198
spec 105 51 899
= 1 6
subst 8230 198 221 6614 7395
subst 6602 221 198 8231 6598
mp 8228 8229 8232
intro 8233
gen 8234
mp 108 8227 8235
intro 8236
spec 100 1 899
mp 3 8238 5168
intro 8239
gen 8240
mp 103 8237 8241
intro 8242
= 2692 1
spec 95 0 899
mp 8244 8245 6606
intro 8246
gen 8247
mp 98 8243 8248
intro 8249
* 1 0
= 8251 0
spec 90 0 899
mul0 1
law 8254
mp 8252 8253 8255
intro 8256
gen 8257
mp 93 8250 8258
intro 8259
* 69 198
* 5 198
* 17 8262
= 8261 8263
imp 84 8264
all 8265
* 59 0
* 5 8251
= 8267 8268
ind 84
* 69 0
= 8271 1
= 2686 70
= 1 2682
refl 8251
law 8275
subst 8274 8251 0 8255 8276
refl 2682
law 8278
subst 8273 0 8251 8277 8279
= 1 2686
subst 8281 2682 0 2695 8279
subst 1899 2682 8268 8280 8282
mul0 59
law 8284
subst 8272 0 8268 8283 8285
mp 8269 8270 8286
* 281 6
= 8288 1
+ 82 69
* 281 5
+ 8291 281
= 8292 1
+ 83 69
* 117 69
+ 8295 281
= 8296 1
+ 59 5
* 17 8298
+ 69 17
* 117 8300
= 8301 315
* 17 6
= 1 8303
mulS 5 1
law 8305
refl 8262
law 8307
subst 8304 8262 8298 8306 8308
refl 8299
law 8310
subst 8302 8298 8262 8309 8311
= 1 8301
* 117 256
+ 8295 315
= 8314 8315
* 132 8
+ 448 450
= 8317 8318
all 8319
spec 74 17 899
spec 8320 59 8321
spec 8316 5 8322
subst 8313 8299 8294 8323 8311
subst 8297 8299 8263 8312 8324
+ 1 281
= 8292 8326
refl 8290
law 8328
subst 8327 82 83 899 8329
subst 8293 8294 8263 8325 8330
mulS 69 1
law 8332
subst 8289 8290 8263 8331 8333
intro 8334
gen 8335
mp 8266 8287 8336
gen 8337
gen 8338
mp 87 8260 8339
intro 8340
* 602 5
= 8342 1
* 1 18
* 5 602
= 8345 1
+ 906 64
+ 7668 7708
= 8348 1
+ 70 64
+ 153 7708
= 8351 4803
spec 66 1 899
spec 65 5 8353
refl 8350
law 8355
subst 8352 64 59 8354 8356
+ 1 7708
= 8348 8358
spec 65 17 8353
refl 8347
law 8361
subst 8359 906 70 8360 8362
subst 8349 8350 77 8357 8363
* 5 118
+ 7668 59
= 8365 8366
spec 74 1 899
spec 73 17 8368
spec 8367 5 8369
subst 8346 8347 77 8364 8370
* 602 1
* 1 602
= 8372 8373
spec 66 18 899
spec 8374 1 8375
subst 8343 8344 77 8371 8376
gen 8377
gen 8378
gen 8379
mp 81 8341 8380
intro 8381
* 17 7418
* 17 198
+ 69 8384
= 8383 8385
imp 72 8386
all 8387
* 5 2692
+ 59 2682
= 8389 8390
ind 72
* 17 1495
= 8393 1
= 69 1
+ 59 0
+ 69 0
= 8397 256
refl 8396
law 8399
subst 8398 0 2682 8282 8400
= 1 8397
add0 59
law 8403
subst 8402 8396 59 8404 8400
subst 8395 8396 8390 8401 8405
= 8393 70
refl 8389
law 8408
subst 8407 2692 1 6606 8409
subst 8394 59 8390 8406 8410
mp 8391 8392 8411
* 117 7432
= 8413 1
* 17 9
s 18
* 117 8416
= 8417 1
+ 68 17
* 117 18
+ 8420 117
= 8421 1
+ 71 17
+ 281 153
+ 8424 117
= 8425 1
+ 70 17
+ 69 8427
+ 153 117
+ 281 8429
= 8430 282
* 117 6
= 1 8432
mulS 17 1
law 8434
refl 8384
law 8436
subst 8433 8384 8427 8435 8437
refl 8428
law 8439
subst 8431 8427 8384 8438 8440
+ 8424 1
+ 281 4803
= 8442 8443
+ 5214 1
+ 503 8
= 8445 8446
all 8447
spec 23 69 899
spec 8448 70 8449
spec 8444 17 8450
subst 8426 8428 8385 8441 8451
= 8421 3628
refl 8419
law 8454
subst 8453 68 71 899 8455
subst 8422 8423 8385 8452 8456
mulS 17 8
law 8458
subst 8418 8419 8385 8457 8459
= 8413 315
addS 5 1
law 8462
refl 8383
law 8464
subst 8461 7418 9 8463 8465
subst 8414 8415 8385 8460 8466
intro 8467
gen 8468
mp 8388 8412 8469
gen 8470
gen 8471
mp 75 8382 8472
intro 8473
* 198 5
= 8262 8475
imp 65 8476
all 8477
= 8251 48
ind 65
= 2682 1
= 1 681
refl 48
law 8483
subst 8482 48 0 3414 8484
subst 8481 0 48 8485 8255
mp 8479 8480 8486
= 8303 1
= 8300 1
+ 64 5
* 6 17
= 1 8491
spec 62 1 899
spec 61 5 8493
refl 8475
law 8495
subst 8492 8475 8490 8494 8496
= 8300 42
refl 8298
law 8499
subst 8498 59 64 899 8500
subst 8489 8490 8475 8497 8501
subst 8488 8298 8475 8502 8306
intro 8503
gen 8504
mp 8478 8487 8505
gen 8506
mp 67 8474 8507
intro 8508
* 6 198
+ 8262 198
= 8510 8511
imp 61 8512
all 8513
+ 8251 0
= 6980 8515
ind 61
= 6984 1
= 1 2683
add0 8251
law 8520
refl 8515
law 8522
subst 8519 8515 8251 8521 8523
subst 1899 8251 8515 8524 8277
subst 8518 0 8515 8525 6988
mp 8516 8517 8526
* 173 6
= 8528 1
+ 5385 173
= 8530 1
+ 60 6
+ 69 5
+ 8533 173
= 8534 1
+ 60 5
s 8536
+ 8533 17
s 8538
= 8539 1
+ 8298 1
s 8541
+ 8300 5
s 8543
= 8544 1
+ 8298 198
+ 8300 6
= 8547 7420
refl 8546
law 8549
subst 8548 8298 8262 8309 8550
= 1 8547
addS 8298 1
law 8553
subst 8552 8546 8542 8554 8550
subst 8545 8546 8511 8551 8555
= 8539 198
+ 8533 1
+ 256 5
= 8558 8559
+ 5166 1
+ 282 5
= 8561 8562
all 8563
spec 29 59 899
spec 8564 1 8565
spec 8560 5 8566
refl 8537
law 8568
subst 8557 8536 8541 8567 8569
subst 8540 8542 8511 8556 8570
addS 60 5
law 8572
subst 8535 8537 8511 8571 8573
= 8530 7424
subst 8575 58 60 899 7115
subst 8531 8532 8511 8574 8576
mulS 6 1
law 8578
subst 8529 7113 8511 8577 8579
intro 8580
gen 8581
mp 8514 8527 8582
gen 8583
mp 63 8509 8584
intro 8585
* 51 198
= 8587 198
imp 56 8588
all 8589
* 51 0
= 8591 0
ind 56
mul0 51
law 8594
mp 8592 8593 8595
* 51 6
= 8597 1
+ 55 51
+ 1433 51
= 8600 1
+ 55 0
s 8602
+ 1433 0
s 8604
= 8605 1
s 55
s 1433
= 8608 198
refl 8607
law 8610
subst 8609 55 1 899 8611
= 8605 198
add0 55
law 8614
refl 8603
law 8616
subst 8613 8602 55 8615 8617
subst 8606 8607 198 8612 8618
addS 55 0
law 8620
subst 8601 8603 198 8619 8621
mulS 51 1
law 8623
subst 8598 8599 198 8622 8624
intro 8625
gen 8626
mp 8590 8596 8627
mp 57 8586 8628
intro 8629
= 4895 1
+ 8251 1
+ 2682 5
= 8633 1
= 8633 13
refl 8632
law 8636
subst 8635 8251 0 8255 8637
subst 8634 2 1 5168 8638
mulS 1 0
law 8640
subst 8631 8632 1 8639 8641
gen 8642
mp 54 8630 8643
intro 8644
* 0 198
= 8646 0
imp 49 8647
all 8648
* 0 0
= 8650 0
ind 49
mul0 0
law 8653
mp 8651 8652 8654
* 0 6
= 8656 1
+ 48 0
+ 681 0
= 8659 1
add0 48
law 8661
subst 8660 48 0 899 8662
mulS 0 1
law 8664
subst 8657 8658 0 8663 8665
intro 8666
gen 8667
mp 8649 8655 8668
mp 50 8645 8669
intro 8670
= 118 25
imp 8672 2723
= 133 8
imp 8674 2801
all 8675
spec 40 17 899
spec 8676 5 8677
spec 8673 1 8678
= 629 1
spec 14 5 6597
subst 8680 13 8 8681 899
subst 4338 42 8 8682 3631
mp 36 8679 8683
intro 8684
gen 8685
gen 8686
gen 8687
mp 47 8671 8688
intro 8689
+ 17 198
= 8691 7418
imp 8692 37
imp 38 8693
all 8694
= 1495 2692
imp 8696 109
ind 38
subst 8219 2692 1 6606 899
subst 519 1495 1 8699 4452
intro 8700
mp 8697 8698 8701
= 7484 9
inj 25 8
law 8704
+ 117 6
= 8706 1
subst 8707 7418 9 8463 899
= 1 8706
addS 17 1
law 8710
refl 8691
law 8712
subst 8709 8691 7484 8711 8713
subst 7487 8691 9 8708 8714
mp 8703 8705 8715
mp 36 899 8716
intro 8717
intro 8718
gen 8719
mp 8695 8702 8720
gen 8721
gen 8722
mp 41 8690 8723
intro 8724
+ 117 18
= 8726 1
+ 602 5
= 8728 1
+ 4066 1
+ 17 118
= 619 8731
spec 1560 17 1561
spec 8732 1 8733
= 8728 13
refl 19
law 8736
subst 8735 18 4066 4076 8737
subst 8729 8730 31 8734 8738
= 1 8728
+ 602 1
+ 117 25
= 8741 8742
spec 4647 5 4648
spec 8743 1 8744
subst 8740 19 20 8745 8737
subst 8727 19 31 8739 8746
gen 8747
gen 8748
gen 8749
mp 35 8725 8750
intro 8751
+ 17 13
+ 140 17
= 1 8754
spec 4647 1 4648
spec 1559 5 8756
refl 26
law 8758
subst 8755 26 8753 8757 8759
= 8726 118
refl 20
law 8762
subst 8761 8 13 6097 8763
subst 8727 8753 26 8760 8764
subst 8729 20 26 8765 8745
gen 8766
gen 8767
gen 8768
mp 30 8752 8769
intro 8770
+ 18 198
+ 17 7418
= 8772 8773
imp 21 8774
all 8775
+ 8 0
+ 5 2692
= 8777 8778
ind 21
+ 18 0
= 8781 1
= 18 25
= 1 1495
refl 2692
law 8785
subst 8784 2692 1 6606 8786
subst 8783 1 2692 8787 4454
add0 8
law 8789
subst 8782 8 8778 8788 8790
mp 8779 8780 8791
+ 602 6
= 8793 1
s 19
s 8728
= 8796 1
s 20
s 8726
= 8799 1
+ 17 9
+ 117 8416
= 8802 118
= 1 7432
subst 8804 7418 9 8463 7461
refl 8801
law 8806
subst 8803 9 7418 8805 8807
= 1 8802
addS 17 8
law 8810
subst 8809 8801 8798 8811 8807
subst 8800 8801 8773 8808 8812
= 8796 198
refl 8795
law 8815
subst 8814 19 20 899 8816
subst 8797 8798 8773 8813 8817
addS 18 1
law 8819
subst 8794 8795 8773 8818 8820
intro 8821
gen 8822
mp 8776 8792 8823
gen 8824
gen 8825
mp 24 8771 8826
intro 8827
+ 198 5
= 7418 8829
imp 14 8830
all 8831
= 2692 2
ind 14
= 1 6131
refl 2
law 8836
subst 8835 2 1 5168 8837
subst 8217 1 2 8838 6606
mp 8833 8834 8839
= 8416 1
s 13
+ 6 17
= 1 8843
spec 11 1 899
spec 10 5 8845
refl 8829
law 8847
subst 8844 8829 8842 8846 8848
= 8416 198
refl 9
law 8851
subst 8850 8 13 899 8852
subst 8841 8842 8829 8849 8853
subst 7433 9 8829 8854 8463
intro 8855
gen 8856
mp 8832 8840 8857
gen 8858
mp 16 8828 8859
intro 8860
+ 6 198
s 7418
= 8862 8863
imp 10 8864
all 8865
+ 198 0
= 8867 6603
ind 10
+ 6 0
= 8870 1
subst 7373 1 2692 8787 7395
add0 198
law 8873
subst 8871 198 6603 8872 8874
mp 8868 8869 8875
+ 173 6
= 8877 1
s 7
s 7434
= 8880 1
s 9
s 8416
= 8883 198
refl 8882
law 8885
subst 8884 9 7418 8805 8886
= 8880 198
refl 8879
law 8889
subst 8888 7 9 899 8890
subst 8881 8882 8863 8887 8891
addS 6 1
law 8893
subst 8878 8879 8863 8892 8894
intro 8895
gen 8896
mp 8866 8876 8897
gen 8898
mp 12 8861 8899
intro 8900
+ 0 198
= 8902 198
imp 3 8903
all 8904
= 2689 0
ind 3
mp 8906 8907 2691
+ 0 6
= 8909 1
s 2
s 6131
= 8912 198
refl 8911
law 8914
subst 8913 2 1 899 8915
addS 0 1
law 8917
subst 8910 8911 198 8916 8918
intro 8919
gen 8920
mp 8905 8908 8921
mp 4 8901 8922"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 7 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) :=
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
