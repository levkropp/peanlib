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
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n1
= 12 6
imp 13 8
all 14
imp 15 8
+ 0 4
v n3
= 17 18
imp 19 8
all 20
imp 21 8
+ 12 4
= 23 0
imp 22 24
+ 18 4
= 26 0
imp 27 8
all 28
imp 29 8
= 4 1
imp 30 31
imp 32 8
imp 25 33
imp 34 8
+ 4 4
= 12 36
imp 37 8
all 38
imp 39 8
imp 35 40
all 41
imp 16 42
imp 11 43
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
= 25 111
imp 869 83
all 870
imp 871 83
imp 872 200
imp 116 190
imp 874 83
imp 873 875
imp 876 83
imp 877 83
all 878
imp 879 83
all 880
all 881
+ 111 843
+ 17 365
= 883 884
imp 885 83
all 886
imp 887 83
imp 888 83
all 889
imp 890 83
= 17 383
imp 892 83
all 893
imp 894 83
imp 895 387
imp 387 895
imp 897 83
imp 896 898
imp 899 83
imp 891 900
imp 900 891
imp 902 83
imp 901 903
imp 904 83
all 905
all 906
= 444 5
imp 908 83
all 909
imp 910 83
imp 582 911
imp 911 582
imp 913 83
imp 912 914
imp 915 83
imp 104 916
all 917
all 918
all 919
all 920
imp 877 387
all 922
imp 923 900
imp 900 923
imp 925 83
imp 924 926
imp 927 83
imp 203 928
all 929
all 930
imp 862 83
imp 932 387
imp 387 932
imp 934 83
imp 933 935
imp 936 83
all 937
= 17 858
imp 939 83
all 940
imp 941 83
imp 942 862
imp 862 942
imp 944 83
imp 943 945
imp 946 83
imp 923 947
imp 947 923
imp 949 83
imp 948 950
imp 951 83
imp 203 952
all 953
all 954
imp 872 83
hyp
mp 874 957 957
intro 958
intro 959
mp 876 957 960
intro 961
dne 962
imp 120 83
= 8 111
imp 965 83
all 966
imp 967 83
imp 964 968
spec 205 5 957
spec 969 17 970
mp 956 971 957
mp 116 963 972
refl 1
law 974
subst 355 1 0 973 975
+ 0 0
= 0 977
= 0 383
imp 979 83
spec 980 0 957
= 1 977
add0 0
law 983
refl 977
law 985
subst 982 977 0 984 986
mp 978 981 987
intro 988
subst 387 0 1 976 989
mp 387 957 990
intro 991
= 112 126
imp 993 83
all 994
imp 995 83
imp 996 869
imp 131 190
imp 998 83
imp 997 999
imp 1000 83
imp 1001 387
= 111 858
imp 1003 83
all 1004
imp 1005 83
imp 1006 942
imp 942 1006
imp 1008 83
imp 1007 1009
imp 1010 83
all 1002
imp 1012 1011
imp 1011 1012
imp 1014 83
imp 1013 1015
= 8 126
imp 1017 83
all 1018
imp 1019 83
= 25 471
imp 1021 83
all 1022
imp 1023 83
imp 1024 1017
+ 471 1
= 1026 17
imp 1027 83
all 1028
imp 1029 83
imp 1030 190
imp 1031 83
imp 1025 1032
imp 1033 83
imp 1034 387
all 1035
= 126 858
imp 1037 83
all 1038
imp 1039 83
imp 1040 862
imp 862 1040
imp 1042 83
imp 1041 1043
imp 1044 83
imp 1036 1045
imp 1045 1036
imp 1047 83
imp 1046 1048
imp 1049 83
imp 1020 1050
spec 954 17 957
spec 1051 5 1052
mp 872 1053 957
mp 1014 957 957
intro 1055
intro 1056
mp 1016 1054 1057
intro 1058
dne 1059
intro 957
mp 1007 957 1061
mp 1008 1062 1061
intro 1063
mp 1011 1060 1064
spec 1002 1 1065
mp 877 1066 957
mp 387 957 1067
intro 1068
mp 956 992 1069
intro 1070
dne 1071
intro 1072
gen 1073
intro 1074
intro 1075
gen 1076
gen 1077
intro 1078
spec 867 1 957
mp 863 957 957
intro 1081
intro 1082
mp 866 1080 1083
intro 1084
dne 1085
imp 895 83
imp 1087 942
imp 942 1087
imp 1089 83
imp 1088 1090
spec 867 5 957
mp 1089 957 957
intro 1093
intro 1094
mp 1091 1092 1095
intro 1096
dne 1097
mp 942 1098 957
= 25 126
imp 1100 83
all 1101
imp 1102 83
imp 1103 965
= 127 17
imp 1105 83
all 1106
imp 1107 83
imp 1108 190
imp 1109 83
imp 1104 1110
imp 1111 83
imp 1112 387
all 1113
= 111 383
imp 1115 83
all 1116
imp 1117 83
imp 1118 387
imp 387 1118
imp 1120 83
imp 1119 1121
imp 1122 83
imp 1114 1123
imp 1123 1114
imp 1125 83
imp 1124 1126
imp 1127 83
imp 968 1128
spec 930 5 957
spec 1129 1 1130
mp 203 1131 957
mp 924 957 957
intro 1133
intro 1134
mp 927 1132 1135
intro 1136
dne 1137
mp 923 1138 957
mp 897 957 957
intro 1140
intro 1141
mp 899 1139 1142
intro 1143
dne 1144
mp 387 1145 957
mp 895 1099 1146
intro 1147
mp 834 1086 1148
intro 1149
mp 943 957 1150
mp 1088 957 957
intro 1152
intro 1153
mp 1091 1092 1154
intro 1155
dne 1156
mp 864 957 957
intro 1158
intro 1159
mp 866 1080 1160
intro 1161
dne 1162
mp 862 1163 957
mp 896 957 957
intro 1165
intro 1166
mp 899 1139 1167
intro 1168
dne 1169
mp 895 1170 957
mp 387 1164 1171
intro 1172
mp 1087 1157 1173
intro 1174
mp 944 1151 1175
intro 1176
intro 1177
mp 948 957 1178
mp 925 957 957
intro 1180
intro 1181
mp 927 1132 1182
intro 1183
dne 1184
spec 937 1 957
mp 933 957 957
intro 1187
intro 1188
mp 936 1186 1189
intro 1190
dne 1191
mp 895 1099 957
intro 1193
mp 944 957 957
intro 1195
intro 1196
mp 946 957 1197
intro 1198
dne 1199
mp 862 1200 957
mp 942 1194 1201
intro 1202
mp 932 1192 1203
intro 1204
mp 896 957 1205
imp 942 83
imp 1207 895
imp 895 1207
imp 1209 83
imp 1208 1210
spec 937 5 957
mp 1208 957 957
intro 1213
intro 1214
mp 1211 1212 1215
intro 1216
dne 1217
mp 387 1164 957
intro 1219
mp 943 957 957
intro 1221
intro 1222
mp 946 957 1223
intro 1224
dne 1225
mp 942 1226 957
mp 862 1220 1227
intro 1228
mp 1207 1218 1229
intro 1230
mp 897 1206 1231
intro 1232
mp 900 1185 1233
intro 1234
mp 949 1179 1235
intro 1236
intro 1237
gen 1238
gen 1239
mp 955 1079 1240
intro 1241
mp 834 1086 957
mp 862 957 1243
intro 1244
dne 1245
intro 1246
mp 933 957 1247
intro 1220
mp 934 1248 1249
intro 1250
gen 1251
mp 938 1242 1252
intro 1253
imp 1112 83
all 1255
imp 1256 83
spec 881 5 957
spec 1257 1 1258
imp 1118 895
imp 895 1118
imp 1261 83
imp 1260 1262
imp 1263 83
+ 126 843
+ 111 365
= 1265 1266
imp 1267 83
all 1268
imp 1269 83
imp 1270 83
all 1271
imp 1272 83
imp 1273 1264
imp 1264 1273
imp 1275 83
imp 1274 1276
+ 471 843
= 1278 884
imp 1279 83
all 1280
imp 1281 83
imp 1282 83
all 1283
imp 1284 83
= 126 383
imp 1286 83
all 1287
imp 1288 83
imp 1289 387
imp 387 1289
imp 1291 83
imp 1290 1292
imp 1293 83
imp 1285 1294
imp 1294 1285
imp 1296 83
imp 1295 1297
imp 1298 83
spec 906 17 957
spec 1299 5 1300
mp 1274 957 957
intro 1302
intro 1303
mp 1277 1301 1304
intro 1305
dne 1306
+ 126 365
= 883 1308
imp 1309 83
all 1310
imp 1311 83
imp 1312 83
all 1313
imp 1314 83
= 1265 884
imp 1316 83
all 1317
imp 1318 83
imp 1319 83
all 1320
imp 1321 83
+ 17 843
= 1323 1308
imp 1324 83
all 1325
imp 1326 83
imp 1327 83
all 1328
imp 1329 83
imp 1322 1330
= 1323 1266
imp 1332 83
all 1333
imp 1334 83
imp 1335 83
all 1336
imp 1337 83
imp 891 1338
all 1339
spec 464 353 957
spec 1340 5 1341
spec 1331 17 1342
imp 1315 391
imp 391 1315
imp 1345 83
imp 1344 1346
+ 471 365
= 1265 1348
imp 1349 83
all 1350
imp 1351 83
imp 1352 83
all 1353
imp 1354 83
imp 1355 391
imp 391 1355
imp 1357 83
imp 1356 1358
imp 1359 83
imp 869 1360
= 1278 1266
imp 1362 83
all 1363
imp 1364 83
imp 1365 83
all 1366
imp 1367 83
imp 1368 391
imp 391 1368
imp 1370 83
imp 1369 1371
imp 1372 83
imp 117 1373
all 1374
imp 1273 391
imp 391 1273
imp 1377 83
imp 1376 1378
imp 1379 83
imp 104 1380
all 1381
all 1382
spec 920 353 957
spec 1383 5 1384
spec 1375 17 1385
spec 1361 1 1386
mp 873 957 957
intro 1388
intro 1389
mp 876 957 1390
intro 1391
dne 1392
mp 872 1393 957
mp 200 1387 1394
mp 1345 957 957
intro 1396
intro 1397
mp 1347 1395 1398
intro 1399
dne 1400
spec 396 1 957
mp 392 957 957
intro 1403
intro 1404
mp 395 1402 1405
intro 1406
dne 1407
spec 1002 1 957
mp 877 1409 957
mp 387 1408 1410
mp 391 1401 1411
mp 1315 1343 1412
mp 1273 1307 1413
mp 1264 957 1414
intro 1415
gen 1416
mp 879 1259 1417
intro 1418
dne 1419
intro 1420
mp 924 957 1421
mp 393 957 957
intro 1423
intro 1424
mp 395 1402 1425
intro 1426
dne 1427
mp 1344 957 957
intro 1429
intro 1430
mp 1347 1395 1431
intro 1432
dne 1433
= 1323 1348
imp 1435 83
all 1436
imp 1437 83
imp 1438 83
all 1439
imp 1440 83
imp 1285 1441
spec 1340 17 1341
spec 1442 5 1443
mp 1275 957 957
intro 1445
intro 1446
mp 1277 1301 1447
intro 1448
dne 1449
mp 1264 1450 957
mp 1273 1444 1451
mp 1315 1434 1452
mp 391 1428 1453
intro 1454
gen 1455
intro 1456
mp 925 1422 1457
intro 1458
intro 1459
gen 1460
gen 1461
mp 931 1254 1462
intro 1463
+ 132 565
= 574 1465
imp 1466 83
all 1467
imp 1468 83
imp 1469 83
all 1470
imp 1471 83
imp 1472 911
imp 911 1472
imp 1474 83
imp 1473 1475
+ 471 17
+ 1477 731
= 730 1478
imp 1479 83
all 1480
imp 1481 83
imp 1482 83
all 1483
imp 1484 83
= 565 5
imp 1486 83
all 1487
imp 1488 83
imp 1485 1489
imp 1489 1485
imp 1491 83
imp 1490 1492
imp 1493 83
v n7
* 1495 5
+ 111 1496
* 1495 1
+ 596 1498
= 1497 1499
imp 1500 83
all 1501
imp 1502 83
imp 1503 83
all 1504
imp 1505 83
= 731 5
imp 1507 83
all 1508
imp 1509 83
imp 1506 1510
imp 1510 1506
imp 1512 83
imp 1511 1513
imp 1514 83
all 1515
spec 611 111 957
spec 1516 17 1517
spec 1494 1 1518
mp 1473 957 957
intro 1520
intro 1521
mp 1476 1519 1522
intro 1523
dne 1524
+ 17 731
= 730 1526
imp 1527 83
all 1528
imp 1529 83
imp 1530 83
all 1531
imp 1532 83
= 1 134
refl 25
law 1535
subst 1534 25 5 957 1536
subst 1533 5 25 1537 957
mp 1472 1525 1538
intro 1539
mp 912 957 1540
mp 1474 957 957
intro 1542
intro 1543
mp 1476 1519 1544
intro 1545
dne 1546
mp 911 1547 957
subst 1533 25 5 957 1548
intro 1549
mp 913 1541 1550
intro 1551
intro 1552
gen 1553
gen 1554
gen 1555
gen 1556
mp 921 1464 1557
intro 1558
+ 0 365
= 1323 1560
imp 1561 83
all 1562
imp 1563 83
imp 1564 83
all 1565
imp 1566 83
imp 1567 391
spec 440 353 957
spec 1568 1 1569
= 883 1560
imp 1571 83
all 1572
imp 1573 83
imp 1574 83
all 1575
imp 1576 83
imp 1322 891
imp 1315 1578
imp 891 1322
imp 1273 1580
all 1581
all 1582
spec 663 353 957
spec 1583 1 1584
spec 1582 5 1585
spec 1579 0 1586
spec 1331 1 1342
mp 891 1588 957
mp 1338 1587 1589
= 365 17
imp 1591 83
all 1592
imp 1593 83
imp 391 1567
spec 594 353 957
spec 1595 5 1596
imp 895 1594
imp 1594 895
imp 1599 83
imp 1598 1600
spec 396 5 957
mp 1598 957 957
intro 1603
intro 1604
mp 1601 1602 1605
intro 1606
dne 1607
mp 895 1608 957
mp 1594 1597 1609
mp 1577 1590 1610
mp 1567 1570 1611
mp 391 1428 1612
intro 1613
mp 896 957 1614
mp 1599 957 957
intro 1616
intro 1617
mp 1601 1602 1618
intro 1619
dne 1620
spec 1568 5 1569
imp 891 1285
imp 1368 1623
all 1624
spec 1583 5 1584
spec 1625 1 1626
spec 1581 0 1627
spec 1340 1 1341
spec 1339 5 1629
mp 1338 1630 1589
mp 891 1628 1631
spec 1595 1 1596
mp 387 1408 957
mp 391 1633 1634
mp 1567 1632 1635
mp 1577 1622 1636
mp 1594 1621 1637
intro 1638
mp 897 1615 1639
intro 1640
intro 1641
mp 901 957 1642
+ 51 843
= 1644 884
imp 1645 83
all 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
+ 51 365
= 883 1652
imp 1653 83
all 1654
imp 1655 83
imp 1656 83
all 1657
imp 1658 83
= 1265 1652
imp 1660 83
all 1661
imp 1662 83
imp 1663 83
all 1664
imp 1665 83
imp 1651 1322
imp 1666 1667
spec 1625 51 1626
spec 1668 1 1669
imp 354 327
= 366 111
imp 1672 83
all 1673
imp 1674 83
imp 1675 83
imp 364 1676
imp 1677 83
imp 360 1678
imp 1679 83
imp 1671 1680
imp 1681 83
imp 1682 83
all 1683
imp 818 83
all 1685
imp 1686 83
spec 348 5 957
spec 1687 353 1688
imp 354 307
= 366 126
imp 1691 83
all 1692
imp 1693 83
imp 1694 83
imp 364 1695
imp 1696 83
imp 360 1697
imp 1698 83
imp 1690 1699
imp 1700 83
imp 1701 378
imp 1118 83
all 1702
imp 1703 1704
imp 1704 1703
imp 1706 83
imp 1705 1707
spec 841 17 957
mp 1705 957 957
intro 1710
intro 1711
mp 1708 1709 1712
intro 1713
dne 1714
mp 1703 1715 957
spec 1702 1 1716
mp 1682 1717 957
spec 1339 17 1629
imp 1701 1441
= 1 126
imp 265 1721
= 333 471
imp 1723 83
all 1724
imp 1725 83
imp 1726 83
imp 332 1727
imp 1728 83
imp 297 1729
imp 1730 83
imp 1722 1731
imp 1732 83
+ 728 309
= 426 1734
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
imp 1733 1741
all 1742
spec 548 17 957
spec 1743 353 1744
spec 1720 1 1745
mp 1682 1746 957
mp 1330 1719 1747
subst 1285 1 51 1718 1748
mp 1666 957 1749
intro 1750
gen 1751
mp 1684 1689 1752
intro 1753
dne 1754
mp 1659 1670 1755
= 1323 1652
imp 1757 83
all 1758
imp 1759 83
imp 1760 83
all 1761
imp 1762 83
spec 1339 51 1629
imp 377 83
all 1765
spec 348 1 957
spec 347 353 1767
imp 1682 378
all 1769
imp 1087 1770
imp 1770 1087
imp 1772 83
imp 1771 1773
spec 841 5 957
mp 1771 957 957
intro 1776
intro 1777
mp 1774 1775 1778
intro 1779
dne 1780
mp 1261 957 957
intro 1782
intro 1783
mp 1263 957 1784
intro 1785
dne 1786
mp 895 1787 957
mp 1118 957 1788
intro 1789
mp 1087 1781 1790
spec 1769 1 1791
mp 377 1792 957
imp 1682 1330
+ 471 309
= 426 1795
imp 1796 83
all 1797
imp 1798 83
imp 1799 83
all 1800
imp 1801 83
imp 818 1802
all 1803
spec 548 5 957
spec 1804 353 1805
spec 1794 1 1806
mp 377 1807 957
mp 1338 1630 1808
subst 1322 1 51 1793 1809
mp 1659 957 1810
intro 1811
gen 1812
mp 1766 1768 1813
intro 1814
dne 1815
mp 1763 1764 1816
mp 1651 1756 1817
mp 891 957 1818
intro 1819
+ 0 843
= 1821 884
imp 1822 83
all 1823
imp 1824 83
imp 1825 83
all 1826
imp 1827 83
= 1265 1560
imp 1829 83
all 1830
imp 1831 83
imp 1832 83
all 1833
imp 1834 83
imp 1828 1322
imp 1835 1836
spec 1625 0 1626
spec 1837 1 1838
mp 1577 1839 1610
spec 1339 0 1629
mp 899 957 1167
intro 1842
dne 1843
mp 895 1844 957
mp 387 1408 1845
mp 391 1633 1846
mp 1567 1841 1847
mp 1828 1840 1848
mp 891 957 1849
intro 1850
mp 1087 1820 1851
intro 1852
dne 1853
intro 1854
mp 902 1643 1855
intro 1856
gen 1857
gen 1858
mp 907 1559 1859
intro 1860
spec 969 1 970
mp 199 1862 957
imp 1001 83
all 1864
imp 1865 83
spec 1864 1 957
mp 873 957 1061
mp 116 957 957
intro 1869
dne 1870
intro 1871
mp 874 1868 1872
intro 1873
mp 877 1867 1874
intro 1875
mp 1866 957 1876
intro 1877
gen 1878
mp 202 1863 1879
intro 1880
dne 1881
mp 880 957 1882
intro 1883
+ 1 0
= 1885 5
imp 203 1886
= 0 0
imp 107 1888
imp 1889 83
imp 1887 1890
imp 1891 83
spec 878 0 957
+ 5 0
= 1894 1
spec 213 1 957
spec 212 5 1896
mp 203 1897 957
mp 107 1898 957
add0 1
law 1900
subst 1895 1 5 1899 1901
intro 1902
mp 1887 957 1903
refl 0
law 1905
intro 1906
mp 1889 1904 1907
intro 1908
mp 1892 1893 1909
intro 1910
mp 880 957 1911
intro 1912
mp 199 1884 1913
intro 1914
dne 1915
gen 1916
gen 1917
mp 882 1861 1918
intro 1919
imp 354 190
+ 843 1
= 1922 17
imp 1923 83
imp 364 1924
imp 1925 83
imp 1926 83
all 1927
imp 1928 83
imp 360 1929
imp 1930 83
imp 1921 1931
imp 1932 83
imp 1933 83
all 1934
spec 305 1 957
spec 304 353 1936
= 17 844
spec 1004 5 957
* 353 17
+ 1940 51
= 1 1941
= 1941 1
imp 354 265
+ 1940 1
= 1945 111
imp 1946 83
imp 364 1947
imp 1948 83
imp 1949 83
all 1950
imp 1951 83
imp 360 1952
imp 1953 83
imp 1944 1954
imp 1955 83
imp 354 264
* 353 111
+ 1958 1
= 1959 126
imp 1960 83
imp 364 1961
imp 1962 83
imp 1963 83
all 1964
imp 1965 83
imp 360 1966
imp 1967 83
imp 1957 1968
imp 1969 83
imp 1701 1946
imp 1970 1971
= 1945 471
imp 1973 83
imp 364 1974
imp 1975 83
imp 1976 83
all 1977
imp 1978 83
imp 360 1979
imp 1980 83
imp 1944 1981
imp 1982 83
imp 354 1721
= 366 471
imp 1985 83
all 1986
imp 1987 83
imp 1988 83
imp 364 1989
imp 1990 83
imp 360 1991
imp 1992 83
imp 1984 1993
imp 1994 83
= 1922 126
imp 1995 1996
imp 1983 1997
all 1998
= 276 728
imp 2000 83
imp 274 2001
imp 2002 83
imp 2003 83
all 2004
imp 2005 83
imp 270 2006
imp 2007 83
imp 266 2008
imp 2009 83
= 1 471
imp 264 2011
= 310 728
imp 2013 83
all 2014
imp 2015 83
imp 2016 83
imp 249 2017
imp 2018 83
imp 270 2019
imp 2020 83
imp 2012 2021
imp 2022 83
= 250 471
imp 2023 2024
imp 2010 2025
all 2026
all 2027
spec 536 17 957
spec 2028 353 2029
spec 1999 5 2030
spec 1972 1 2031
mp 1956 2032 957
mp 1682 2033 957
= 1941 1945
subst 355 1 51 1718 975
refl 844
law 2037
subst 2035 51 1 2036 2038
subst 1943 1922 17 2034 2039
subst 1942 844 17 2040 2038
mp 1938 1939 2041
intro 2042
mp 1006 957 2043
intro 2044
gen 2045
mp 1684 1689 2046
intro 2047
dne 2048
mp 942 957 2049
intro 2050
gen 2051
mp 1935 1937 2052
intro 2053
dne 2054
intro 2055
mp 863 957 2056
refl 5
law 2058
subst 327 5 858 957 2059
spec 856 1 957
subst 834 858 5 2060 2061
mp 1087 957 2062
intro 2063
gen 2064
mp 861 957 2065
intro 2066
dne 2067
intro 2068
mp 864 2057 2069
intro 2070
gen 2071
mp 868 1920 2072
intro 2073
spec 850 1 957
imp 855 849
imp 849 855
imp 2077 83
imp 2076 2078
spec 396 858 957
mp 2076 957 957
intro 2081
intro 2082
mp 2079 2080 2083
intro 2084
dne 2085
mp 855 2086 957
mp 849 2075 2087
intro 2088
gen 2089
mp 857 2074 2090
intro 2091
= 365 1941
imp 2093 83
spec 847 5 957
spec 2094 1 2095
mp 845 2096 957
mp 83 957 2097
intro 2098
gen 2099
mp 847 957 2100
intro 2101
dne 2102
intro 2103
gen 2104
mp 851 2092 2105
intro 2106
imp 203 83
s 1941
+ 2109 1
= 2110 1941
imp 2111 83
all 2112
imp 2113 83
spec 180 844 957
+ 1941 1
= 2116 1941
imp 2117 83
all 2118
imp 2119 83
+ 1958 51
s 2121
+ 2122 1
= 2123 2121
imp 2124 83
all 2125
imp 2126 83
+ 2121 1
= 2128 5
imp 2129 83
all 2130
imp 2131 83
= 2123 5
imp 2133 83
all 2134
imp 2135 83
imp 2132 2136
imp 2127 2137
* 353 126
+ 2139 51
s 2140
+ 2141 1
= 2142 17
imp 2143 83
all 2144
imp 2145 83
= 2142 5
imp 2147 83
all 2148
imp 2149 83
imp 107 2150
imp 2146 2151
all 2152
s 844
spec 124 2154 957
spec 2153 844 2155
spec 2138 844 2156
* 353 167
+ 2158 1
= 2159 1941
imp 2160 83
all 2161
imp 2162 83
= 2110 2158
imp 2164 83
all 2165
imp 2166 83
* 353 227
= 2123 2168
imp 2169 83
all 2170
imp 2171 83
+ 2168 1
= 2173 5
imp 2174 83
all 2175
imp 2176 83
imp 2177 2136
imp 2172 2178
* 353 6
spec 2153 2180 2155
spec 2179 844 2181
= 2154 2180
= 2109 1
imp 2184 2136
spec 109 2154 957
spec 2185 2180 2186
+ 5 5
+ 51 2188
+ 51 2189
= 1 2158
= 2158 1
+ 51 51
+ 51 5
* 2193 2194
+ 51 17
* 2193 2196
= 2197 1
+ 2194 2194
+ 2196 2196
= 2200 1
+ 5 2194
+ 51 2202
+ 17 2196
+ 51 2204
= 2205 215
+ 17 215
+ 51 25
= 2207 2208
+ 111 8
+ 5 112
= 2210 2211
all 2212
spec 34 5 957
spec 2213 51 2214
spec 2209 5 2215
refl 2203
law 2217
subst 2206 2202 2189 2216 2218
+ 2196 1
= 2220 2208
+ 2194 1
+ 51 8
= 2222 2223
all 2224
spec 23 51 957
spec 2225 5 2226
spec 2221 2194 2227
subst 2201 2203 2190 2219 2228
* 51 2194
+ 2230 2230
* 51 2196
+ 2232 2232
= 2233 1
+ 2194 2230
+ 2196 2232
= 2236 2220
= 2232 1
* 51 51
* 51 5
+ 2239 2240
* 51 17
+ 2239 2242
= 2243 1
+ 51 2240
+ 51 2242
= 2246 215
spec 56 5 957
refl 2245
law 2249
subst 2247 2240 5 2248 2250
+ 1 2242
= 2243 2252
spec 56 51 957
refl 2241
law 2255
subst 2253 2239 51 2254 2256
subst 2244 2245 2194 2251 2257
* 51 215
+ 2239 55
= 2259 2260
* 51 8
+ 2240 55
= 2262 2263
all 2264
spec 74 51 957
spec 2265 51 2266
spec 2261 5 2267
subst 2238 2241 2194 2258 2268
refl 2235
law 2270
subst 2237 2230 2194 2269 2271
+ 1 2232
= 2233 2273
refl 2231
law 2275
subst 2274 2230 2194 2269 2276
subst 2234 2235 2199 2272 2277
* 2193 1
+ 55 55
= 2279 2280
* 2194 1
+ 55 59
= 2282 2283
all 2284
spec 80 51 957
spec 2285 51 2286
spec 2281 2194 2287
subst 2198 2231 2199 2278 2288
subst 2198 2199 2190 2229 2289
* 2193 6
* 2193 167
= 2292 2279
= 167 1
+ 5 51
= 25 42
spec 15 5 957
spec 2296 51 2297
+ 17 51
= 1 2299
= 2299 1
s 1894
+ 17 0
s 2303
= 2304 192
add0 5
law 2306
refl 2302
law 2308
subst 2305 1894 5 2307 2309
addS 5 0
law 2311
subst 2301 2302 6 2310 2312
refl 2295
law 2314
subst 2300 2295 6 2313 2315
subst 2294 2295 2194 2298 2316
refl 2291
law 2318
subst 2293 6 2194 2317 2319
* 1 167
= 2158 2321
= 1 2193
= 2193 1
+ 51 0
s 2325
= 2326 192
add0 51
law 2328
refl 2326
law 2330
subst 2327 2325 51 2329 2331
addS 51 0
law 2333
subst 2324 2326 353 2332 2334
refl 2193
law 2336
subst 2323 2193 353 2335 2337
refl 2180
law 2339
subst 2322 353 2193 2338 2340
subst 2192 2291 2195 2320 2341
subst 2192 2195 2190 2290 2342
subst 2191 2180 2190 2343 2340
+ 2189 51
+ 17 17
+ 51 2346
+ 2347 51
= 2348 1
+ 2188 51
+ 51 2350
+ 2346 51
+ 51 2352
= 2353 215
= 2352 1
+ 5 2295
+ 17 2299
= 2357 25
refl 2356
law 2359
subst 2358 2295 2194 2298 2360
+ 2346 1
+ 17 25
= 2362 2363
= 158 2210
all 2365
spec 23 5 957
spec 2366 5 2367
spec 2364 51 2368
subst 2355 2356 2202 2361 2369
subst 2355 2202 2189 2216 2370
refl 2351
law 2372
subst 2354 2350 2189 2371 2373
+ 2347 1
+ 51 2362
= 2375 2376
spec 2225 2188 2226
spec 2377 51 2378
subst 2349 2351 2190 2374 2379
s 2189
= 1 2348
+ 2189 0
s 2383
+ 2347 0
s 2385
= 2386 192
add0 2189
law 2388
refl 2384
law 2390
subst 2387 2383 2189 2389 2391
addS 2189 0
law 2393
subst 2349 2384 2381 2392 2394
refl 2345
law 2396
subst 2382 2345 2381 2395 2397
= 2109 192
+ 1 51
= 1941 2400
= 1940 1
* 2193 5
* 2193 17
= 2404 1
+ 2240 2240
+ 2242 2242
= 2407 1
+ 5 2240
+ 17 2242
= 2410 25
refl 2409
law 2412
subst 2411 2240 5 2248 2413
= 2407 2252
refl 2406
law 2416
subst 2415 2240 5 2248 2417
subst 2408 2409 2188 2414 2418
spec 2281 5 2287
subst 2405 2406 2188 2419 2420
* 1 17
= 1940 2422
refl 843
law 2424
subst 2423 353 2193 2338 2425
subst 2402 2403 2188 2421 2426
subst 2401 843 2188 2427 2038
subst 1943 2350 2189 2371 2428
refl 2154
law 2430
subst 2399 844 2189 2429 2431
subst 2184 2381 2345 2398 2432
subst 2184 2345 2190 2380 2433
subst 2184 2190 2180 2344 2434
mp 2183 2187 2435
mp 2167 2182 2436
= 1922 1941
imp 2438 83
all 2439
imp 2440 83
= 2159 843
imp 2442 83
all 2443
imp 2444 83
= 2173 1940
imp 2446 83
all 2447
imp 2448 83
= 1945 5
imp 2450 83
all 2451
imp 2452 83
imp 2453 2177
imp 2449 2454
* 353 469
+ 2456 1
= 2457 17
imp 2458 83
all 2459
imp 2460 83
= 2457 5
imp 2462 83
all 2463
imp 2464 83
imp 107 2465
imp 2461 2466
all 2467
spec 124 2180 957
spec 2468 365 2469
spec 2455 844 2470
+ 353 1
= 2472 353
imp 2473 83
all 2474
imp 2475 83
= 492 5
imp 2477 83
all 2478
imp 2479 83
= 2173 843
imp 2481 83
all 2482
imp 2483 83
imp 2480 2484
imp 2476 2485
= 1945 843
imp 2487 83
all 2488
imp 2489 83
imp 107 2490
imp 2476 2491
all 2492
= 2472 111
imp 2494 83
all 2495
imp 2496 83
= 1945 147
imp 2498 83
all 2499
imp 2500 83
imp 107 2501
imp 2497 2502
all 2503
all 2504
spec 156 353 957
spec 2505 353 2506
spec 2493 6 2507
spec 2486 1 2508
spec 91 353 957
mp 2476 2509 2510
spec 467 1 957
spec 466 5 2512
mp 2108 2513 957
mp 185 2511 2514
mp 2445 2471 2515
= 843 1
imp 2517 2453
spec 109 365 957
spec 2518 844 2519
mp 845 2520 957
mp 2441 2516 2521
mp 2163 2437 2522
mp 2114 2157 2523
spec 91 844 957
mp 2120 2524 2525
mp 2114 2115 2526
mp 83 957 2527
intro 2528
s 1940
+ 2530 1
= 2531 1940
imp 2532 83
all 2533
imp 2534 83
spec 180 843 957
= 1945 1940
imp 2537 83
all 2538
imp 2539 83
s 1958
+ 2541 1
= 2542 1958
imp 2543 83
all 2544
imp 2545 83
= 1959 5
imp 2547 83
all 2548
imp 2549 83
= 2542 5
imp 2551 83
all 2552
imp 2553 83
imp 2550 2554
imp 2546 2555
s 2139
+ 2557 1
= 2558 17
imp 2559 83
all 2560
imp 2561 83
= 2558 5
imp 2563 83
all 2564
imp 2565 83
imp 107 2566
imp 2562 2567
all 2568
s 843
spec 124 2570 957
spec 2569 843 2571
spec 2556 843 2572
= 1922 1940
imp 2574 83
all 2575
imp 2576 83
= 2531 843
imp 2578 83
all 2579
imp 2580 83
= 2542 1940
imp 2582 83
all 2583
imp 2584 83
imp 2453 2554
imp 2585 2586
spec 2569 365 2571
spec 2587 843 2588
= 2570 365
= 2530 1
imp 2591 2554
spec 109 2570 957
spec 2592 365 2593
= 1 843
refl 365
law 2596
subst 2595 365 844 957 2597
subst 1942 844 2189 2429 2038
s 2188
= 1 2352
+ 2188 0
s 2602
+ 2346 0
s 2604
= 2605 192
add0 2188
law 2607
refl 2603
law 2609
subst 2606 2602 2188 2608 2610
addS 2188 0
law 2612
subst 2355 2603 2600 2611 2613
refl 2350
law 2615
subst 2601 2350 2600 2614 2616
= 2530 192
refl 2570
law 2619
subst 2618 843 2188 2427 2620
subst 2591 2600 2350 2617 2621
subst 2591 2350 2189 2371 2622
subst 2591 2189 844 2599 2623
subst 2591 844 365 2598 2624
mp 2590 2594 2625
mp 2581 2589 2626
spec 2493 1 2507
spec 2492 5 2628
mp 2476 2629 2510
mp 203 2630 957
mp 2577 2627 2631
mp 2535 2573 2632
spec 91 843 957
mp 2540 2633 2634
mp 2535 2536 2635
mp 83 957 2636
intro 2637
mp 2108 2529 2638
intro 2639
dne 2640
intro 2641
gen 2642
gen 2643
mp 848 2107 2644
intro 2645
imp 1682 379
spec 381 5 957
spec 2647 1 2648
mp 377 2649 957
imp 190 1594
imp 1594 190
imp 2652 83
imp 2651 2653
= 365 111
imp 2655 83
all 2656
imp 2657 83
imp 190 2658
imp 2658 190
imp 2660 83
imp 2659 2661
imp 2662 83
imp 1682 2663
= 70 126
imp 2665 83
all 2666
imp 2667 83
imp 190 2668
imp 2668 190
imp 2670 83
imp 2669 2671
imp 2672 83
imp 818 2673
all 2674
spec 796 5 957
spec 2675 353 2676
spec 2664 1 2677
mp 377 2678 957
mp 2651 957 957
intro 2680
intro 2681
mp 2654 2679 2682
intro 2683
dne 2684
mp 190 2685 957
mp 1594 1621 2686
mp 895 957 2687
intro 2688
mp 191 2650 2689
intro 2690
gen 2691
intro 2692
mp 837 957 2693
= 0 51
= 215 51
imp 2696 83
all 2697
imp 2698 83
= 0 1
imp 2700 83
imp 219 2701
spec 188 0 957
spec 2702 51 2703
spec 225 0 957
mp 2699 2704 2705
spec 1769 1 957
mp 377 2707 957
imp 1682 190
all 2709
imp 895 2710
imp 2710 895
imp 2712 83
imp 2711 2713
spec 832 5 957
mp 2711 957 957
intro 2716
intro 2717
mp 2714 2715 2718
intro 2719
dne 2720
mp 895 2721 957
spec 2709 1 2722
mp 377 2723 957
subst 355 1 0 2724 975
subst 2700 1 51 2708 2725
mp 2695 2706 2726
mp 83 957 2727
intro 2728
gen 2729
mp 1766 1768 2730
intro 2731
dne 2732
intro 2733
intro 2734
mp 838 2694 2735
intro 2736
gen 2737
mp 842 2646 2738
intro 2739
+ 111 69
+ 0 70
= 2741 2742
imp 2743 83
all 2744
imp 2745 83
imp 2746 83
all 2747
imp 2748 83
imp 344 190
all 2750
imp 219 2751
imp 2749 2752
spec 824 1 957
spec 823 0 2754
spec 2753 353 2755
mp 1567 2756 1635
= 2193 353
spec 358 51 957
= 1 353
refl 353
law 2761
subst 2760 353 2193 2338 2762
mp 2758 2759 2763
intro 2764
mp 360 2757 2765
intro 2766
mp 828 957 2767
spec 2709 1 957
mp 377 2769 957
subst 1322 1 0 2770 1809
mp 1577 957 2771
intro 2772
gen 2773
mp 1766 1768 2774
intro 2775
dne 2776
mp 1567 1570 2777
mp 391 1428 2778
intro 2779
mp 829 2768 2780
intro 2781
gen 2782
mp 833 2740 2783
intro 2784
= 492 17
imp 2786 83
all 2787
imp 2788 83
= 168 126
imp 2790 83
all 2791
imp 2792 83
imp 274 103
imp 2793 2794
imp 651 2795
all 2796
spec 641 5 957
spec 2797 1 2798
spec 639 17 2799
+ 471 147
= 2801 538
imp 2802 83
all 2803
imp 2804 83
imp 2805 83
all 2806
imp 2807 83
+ 728 444
= 443 2809
imp 2810 83
all 2811
imp 2812 83
imp 2813 83
all 2814
imp 2815 83
+ 728 442
= 2817 445
imp 2818 83
all 2819
imp 2820 83
imp 2821 83
all 2822
imp 2823 83
imp 2824 452
imp 2816 2825
+ 126 729
+ 111 731
= 2827 2828
imp 2829 83
all 2830
imp 2831 83
imp 2832 83
all 2833
imp 2834 83
+ 111 729
= 2836 1526
imp 2837 83
all 2838
imp 2839 83
imp 2840 83
all 2841
imp 2842 83
= 2827 1526
imp 2844 83
all 2845
imp 2846 83
imp 2847 83
all 2848
imp 2849 83
imp 2843 2850
imp 2835 2851
all 2852
all 2853
spec 663 5 957
spec 2854 1 2855
spec 661 111 2856
spec 2826 17 2857
imp 264 1721
= 310 471
imp 2860 83
all 2861
imp 2862 83
imp 2863 83
imp 249 2864
imp 2865 83
imp 270 2866
imp 2867 83
imp 2859 2868
imp 2869 83
= 453 2809
imp 2871 83
all 2872
imp 2873 83
imp 2874 83
all 2875
imp 2876 83
imp 2870 2877
imp 265 2011
= 333 728
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
imp 332 2884
imp 2885 83
imp 297 2886
imp 2887 83
imp 2879 2888
imp 2889 83
+ 1495 309
= 426 2891
imp 2892 83
all 2893
imp 2894 83
imp 2895 83
all 2896
imp 2897 83
imp 2890 2898
all 2899
spec 548 111 957
spec 2900 5 2901
spec 2878 1 2902
mp 818 2903 957
mp 1802 2858 2904
mp 2808 2905 957
mp 545 2800 2906
mp 815 957 957
intro 2908
intro 2909
mp 817 957 2910
intro 2911
dne 2912
= 215 227
imp 2914 83
all 2915
imp 2916 83
= 215 469
imp 2918 83
all 2919
imp 2920 83
= 470 5
imp 2922 83
all 2923
imp 2924 83
imp 2925 219
imp 2921 2926
imp 107 219
imp 297 2928
all 2929
spec 124 51 957
spec 2930 167 2931
spec 2927 5 2932
= 2 111
imp 2934 83
all 2935
imp 2936 83
imp 96 225
spec 174 0 957
spec 2938 17 2939
spec 96 17 957
mp 2937 2940 2941
mp 2917 2933 2942
mp 2789 2943 957
mp 297 2913 2944
mp 332 957 957
intro 2946
intro 2947
mp 813 2945 2948
intro 2949
dne 2950
mp 332 2907 2951
mp 2789 2952 957
intro 2953
gen 2954
intro 2955
intro 2956
gen 2957
gen 2958
gen 2959
mp 825 2785 2960
intro 2961
+ 126 147
= 2963 427
imp 2964 83
all 2965
imp 2966 83
imp 2967 83
all 2968
imp 2969 83
+ 0 444
= 453 2971
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
imp 2978 415
spec 440 5 957
spec 2979 17 2980
+ 471 442
= 2982 445
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
+ 17 562
= 2990 575
imp 2991 83
all 2992
imp 2993 83
imp 2994 83
all 2995
imp 2996 83
imp 651 2997
all 2998
spec 464 5 957
spec 2999 1 3000
spec 462 17 3001
+ 471 444
= 453 3003
imp 3004 83
all 3005
imp 3006 83
imp 3007 83
all 3008
imp 3009 83
imp 321 3010
spec 1743 5 1744
spec 3011 1 3012
mp 344 3013 957
mp 545 3002 3014
subst 2989 1 0 957 3015
mp 2970 2981 3016
intro 3017
mp 789 957 3018
imp 264 190
= 310 0
imp 3021 83
all 3022
imp 3023 83
imp 3024 83
imp 249 3025
imp 3026 83
imp 270 3027
imp 3028 83
imp 3020 3029
imp 3030 83
imp 3031 83
all 3032
imp 781 83
all 3034
imp 3035 83
spec 348 0 957
spec 3036 5 3037
= 111 0
imp 3039 190
= 215 126
imp 3041 83
all 3042
imp 3043 83
+ 444 5
= 3045 0
imp 3046 83
all 3047
imp 3048 83
imp 3049 83
imp 274 3050
imp 3051 83
imp 3044 3052
imp 3053 83
imp 3040 3054
imp 3055 83
imp 3056 190
spec 783 17 957
spec 3057 1 3058
mp 3031 3059 957
= 2982 2971
imp 3061 83
all 3062
imp 3063 83
imp 3064 83
all 3065
imp 3066 83
imp 3067 103
imp 103 3067
imp 3069 83
imp 3068 3070
= 17 126
imp 3039 3072
= 492 126
imp 3074 83
all 3075
imp 3076 83
+ 444 111
= 3078 471
imp 3079 83
all 3080
imp 3081 83
imp 3082 83
imp 3077 3083
imp 3084 83
imp 3044 3085
imp 3086 83
imp 3073 3087
imp 3088 83
+ 728 562
+ 0 565
= 3090 3091
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
all 3096
imp 3097 83
imp 3098 513
imp 513 3098
imp 3100 83
imp 3099 3101
imp 3102 83
imp 3056 3103
imp 3089 3104
= 5 471
imp 692 3106
= 703 728
imp 3108 83
all 3109
imp 3110 83
imp 3111 83
imp 702 3112
imp 3113 83
imp 698 3114
imp 3115 83
imp 3107 3116
imp 3117 83
imp 692 190
= 716 0
imp 3120 83
all 3121
imp 3122 83
imp 3123 83
imp 506 3124
imp 3125 83
imp 698 3126
imp 3127 83
imp 3119 3128
imp 3129 83
+ 1495 729
+ 0 731
= 3131 3132
imp 3133 83
all 3134
imp 3135 83
imp 3136 83
all 3137
imp 3138 83
imp 3139 103
imp 103 3139
imp 3141 83
imp 3140 3142
imp 3143 83
imp 3130 3144
imp 3118 3145
all 3146
= 471 0
= 5 728
imp 3148 3149
= 215 728
imp 3151 83
all 3152
imp 3153 83
= 168 728
imp 3155 83
all 3156
imp 3157 83
+ 731 17
= 3159 1495
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
imp 3158 3164
imp 3165 83
imp 3154 3166
imp 3167 83
imp 3150 3168
imp 3169 83
imp 3148 327
= 7 728
imp 3172 83
all 3173
imp 3174 83
+ 731 5
= 3176 111
imp 3177 83
all 3178
imp 3179 83
imp 3180 83
imp 3175 3181
imp 3182 83
imp 3154 3183
imp 3184 83
imp 3171 3185
imp 3186 83
v n8
+ 3188 1496
+ 126 1498
= 3189 3190
imp 3191 83
all 3192
imp 3193 83
imp 3194 83
all 3195
imp 3196 83
imp 3197 103
imp 103 3197
imp 3199 83
imp 3198 3200
imp 3201 83
imp 3187 3202
imp 3170 3203
all 3204
all 3205
= 728 0
imp 3207 693
= 215 1495
imp 3209 83
all 3210
imp 3211 83
= 168 1495
imp 3213 83
all 3214
imp 3215 83
+ 1498 17
= 3217 126
imp 3218 83
all 3219
imp 3220 83
imp 3221 83
imp 3216 3222
imp 3223 83
imp 3212 3224
imp 3225 83
imp 3208 3226
imp 3227 83
imp 3207 327
= 7 1495
imp 3230 83
all 3231
imp 3232 83
+ 1498 5
= 3234 111
imp 3235 83
all 3236
imp 3237 83
imp 3238 83
imp 3233 3239
imp 3240 83
imp 3212 3241
imp 3242 83
imp 3229 3243
imp 3244 83
* 3188 5
+ 471 3246
* 3188 1
+ 126 3248
= 3247 3249
imp 3250 83
all 3251
imp 3252 83
imp 3253 83
all 3254
imp 3255 83
imp 3256 103
imp 103 3256
imp 3258 83
imp 3257 3259
imp 3260 83
imp 3245 3261
imp 3228 3262
all 3263
all 3264
all 3265
spec 750 17 957
spec 3266 111 3267
spec 3206 0 3268
spec 3147 5 3269
spec 3105 1 3270
mp 764 3271 957
mp 3031 3272 957
mp 3068 957 957
intro 3274
intro 3275
mp 3071 3273 3276
intro 3277
dne 3278
= 309 126
imp 3280 83
all 3281
imp 3282 83
= 2990 3091
imp 3284 83
all 3285
imp 3286 83
imp 3287 83
all 3288
imp 3289 83
imp 911 3290
spec 594 17 957
spec 3291 111 3292
mp 3283 3293 957
mp 3067 3279 3294
subst 513 1 0 3060 3295
mp 265 957 3296
intro 3297
gen 3298
mp 3033 3038 3299
intro 3300
dne 3301
intro 3302
mp 790 3019 3303
intro 3304
intro 3305
gen 3306
gen 3307
gen 3308
mp 797 2962 3309
intro 3310
imp 265 1888
+ 70 0
= 3313 0
imp 3314 83
all 3315
imp 3316 83
imp 3317 83
imp 297 3318
imp 3319 83
imp 297 3320
imp 3321 83
imp 3312 3322
imp 3323 83
= 753 0
imp 3325 83
all 3326
imp 3327 83
imp 3328 83
imp 636 3329
imp 3330 83
imp 270 3331
imp 3332 83
imp 266 3333
imp 3334 83
imp 3031 103
imp 3335 3336
imp 3039 265
+ 444 17
= 3339 0
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
imp 2793 3344
imp 3345 83
imp 3044 3346
imp 3347 83
imp 3338 3348
imp 3349 83
imp 3056 103
imp 3350 3351
all 3352
all 3337
all 3354
spec 769 0 957
spec 3355 5 3356
spec 3353 1 3357
spec 3337 0 3358
mp 781 3359 957
mp 3312 957 1907
mp 297 957 957
* 5 0
+ 3363 0
= 3364 0
spec 3315 0 957
* 17 0
+ 3367 0
= 3368 1
= 3368 1885
mul0 5
law 3371
refl 3364
law 3373
subst 3370 3363 0 3372 3374
subst 3369 977 0 984 3375
mp 3365 3366 3376
intro 3377
mp 3317 3362 3378
intro 3379
intro 3380
mp 3321 3361 3381
intro 3382
mp 3324 3360 3383
intro 3384
gen 3385
gen 3386
mp 784 3311 3387
intro 3388
imp 264 83
imp 3077 755
imp 3391 83
= 3339 471
imp 3393 83
all 3394
imp 3395 83
imp 3396 83
imp 2793 3397
imp 3398 83
= 111 17
imp 496 3394
imp 3401 83
imp 3400 83
imp 103 3403
= 470 471
imp 3405 83
all 3406
imp 3407 83
+ 442 111
= 3409 471
imp 3410 83
imp 3408 3411
imp 3412 83
+ 472 1
= 3414 728
imp 3415 83
all 3416
imp 3417 83
* 471 17
+ 3419 126
= 3420 728
imp 3421 83
imp 3418 3422
imp 3423 83
+ 562 1
= 3425 728
imp 3426 83
imp 3175 3427
imp 3428 83
= 126 1
imp 3430 83
imp 37 3431
imp 3432 83
imp 3429 3433
imp 3424 3434
s 728
+ 3436 1
= 3437 1495
imp 3438 83
all 3439
imp 3440 83
* 728 111
+ 3442 471
= 3443 1495
imp 3444 83
imp 3441 3445
imp 3446 83
+ 729 1
= 3448 1495
imp 3449 83
imp 3233 3450
imp 3451 83
= 471 1
imp 3453 83
imp 512 3454
imp 3455 83
imp 3452 3456
imp 3447 3457
all 3458
= 492 3188
imp 3460 83
all 3461
imp 3462 83
* 1495 126
+ 3464 17
= 3465 3188
imp 3466 83
imp 3463 3467
imp 3468 83
= 7 3188
imp 3470 83
all 3471
imp 3472 83
+ 1496 1
= 3474 3188
imp 3475 83
imp 3473 3476
imp 3477 83
= 126 5
imp 3479 514
imp 3480 83
imp 3478 3481
imp 3469 3482
all 3483
all 3484
v n9
= 492 3486
imp 3487 83
all 3488
imp 3489 83
* 3188 111
+ 3491 17
= 3492 3486
imp 3493 83
imp 3490 3494
imp 3495 83
= 7 3486
imp 3497 83
all 3498
imp 3499 83
+ 3246 1
= 3501 3486
imp 3502 83
imp 3500 3503
imp 3504 83
imp 3505 516
imp 3496 3506
all 3507
all 3508
all 3509
v n10
= 498 3511
imp 3512 83
imp 496 3513
imp 3514 83
= 507 3511
imp 3516 83
imp 506 3517
imp 3518 83
imp 3519 516
imp 3515 3520
all 3521
all 3522
all 3523
all 3524
spec 523 471 957
spec 3525 126 3526
spec 3510 5 3527
spec 3485 111 3528
spec 3459 1 3529
spec 3435 17 3530
mp 3413 3531 957
mp 3402 3532 957
mp 3400 957 957
intro 3534
intro 3535
mp 3404 3533 3536
intro 3537
dne 3538
intro 3539
mp 496 957 957
mp 3393 3541 957
intro 3542
mp 3402 3540 3543
mp 3400 957 3544
intro 3545
gen 3546
mp 3395 957 3547
intro 3548
dne 3549
intro 3550
mp 3396 957 957
intro 3552
intro 3553
mp 3398 957 3554
intro 3555
dne 3556
mp 3396 3551 3557
intro 3558
mp 2793 957 957
intro 3560
intro 3561
mp 3398 957 3562
intro 3563
dne 3564
mp 2793 3559 3565
intro 3566
= 5 126
imp 3039 3568
imp 3044 3399
imp 3570 83
imp 3569 3571
mp 3570 957 957
intro 3573
intro 3574
mp 3572 957 3575
intro 3576
dne 3577
= 0 111
imp 3579 83
= 2 126
imp 3581 83
all 3582
imp 3583 83
imp 2701 219
imp 96 3585
spec 209 0 957
spec 3586 111 3587
spec 96 111 957
mp 3584 3588 3589
subst 190 0 111 957 1906
mp 3039 957 3591
intro 3592
mp 3580 3590 3593
mp 3044 3578 3594
mp 3399 3567 3595
intro 3596
mp 3077 957 957
mp 754 3598 957
intro 3599
mp 3392 3597 3600
mp 37 957 3601
intro 3602
gen 3603
mp 756 957 3604
intro 3605
dne 3606
intro 3607
mp 757 957 957
intro 3609
intro 3610
mp 759 957 3611
intro 3612
dne 3613
mp 757 3608 3614
intro 3615
mp 636 957 957
intro 3617
intro 3618
mp 759 957 3619
intro 3620
dne 3621
mp 636 3616 3622
intro 3623
mp 761 957 957
intro 3625
intro 3626
mp 763 957 3627
intro 3628
dne 3629
= 0 17
imp 3631 83
spec 3586 17 3587
mp 2937 3633 2941
subst 190 0 17 957 1906
mp 264 957 3635
intro 3636
mp 3632 3634 3637
mp 270 3630 3638
mp 760 3624 3639
mp 103 957 3640
intro 3641
mp 308 957 957
intro 3643
intro 3644
mp 320 957 3645
intro 3646
dne 3647
mp 264 3648 957
subst 355 1 111 3649 975
mp 752 957 957
intro 3651
intro 3652
mp 763 957 3653
intro 3654
dne 3655
mp 264 3656 957
subst 513 111 1 3650 3657
mp 103 957 3658
intro 3659
mp 3390 3642 3660
intro 3661
dne 3662
intro 3663
intro 3664
gen 3665
gen 3666
gen 3667
gen 3668
mp 770 3389 3669
intro 3670
imp 692 83
+ 126 1496
+ 17 1498
= 3673 3674
imp 3675 83
all 3676
imp 3677 83
imp 3678 83
all 3679
imp 3680 83
= 492 728
imp 3682 83
all 3683
imp 3684 83
imp 3175 513
imp 3685 3686
imp 3681 3687
+ 111 3246
+ 17 3248
= 3689 3690
imp 3691 83
all 3692
imp 3693 83
imp 3694 83
all 3695
imp 3696 83
imp 3233 103
imp 3216 3698
imp 3697 3699
all 3700
spec 641 126 957
spec 3701 5 3702
spec 3688 1 3703
+ 471 731
= 2836 3705
imp 3706 83
all 3707
imp 3708 83
imp 3709 83
all 3710
imp 3711 83
+ 728 1498
= 3673 3713
imp 3714 83
all 3715
imp 3716 83
imp 3717 83
all 3718
imp 3719 83
+ 728 1496
= 3721 3674
imp 3722 83
all 3723
imp 3724 83
imp 3725 83
all 3726
imp 3727 83
imp 3728 3681
imp 3720 3729
+ 111 3248
= 3247 3731
imp 3732 83
all 3733
imp 3734 83
imp 3735 83
all 3736
imp 3737 83
= 3247 3690
imp 3739 83
all 3740
imp 3741 83
imp 3742 83
all 3743
imp 3744 83
imp 3697 3745
imp 3738 3746
all 3747
* 3486 5
+ 126 3749
* 3486 1
+ 111 3751
= 3750 3752
imp 3753 83
all 3754
imp 3755 83
imp 3756 83
all 3757
imp 3758 83
+ 111 3749
+ 17 3751
= 3760 3761
imp 3762 83
all 3763
imp 3764 83
imp 3765 83
all 3766
imp 3767 83
= 3750 3761
imp 3769 83
all 3770
imp 3771 83
imp 3772 83
all 3773
imp 3774 83
imp 3768 3775
imp 3759 3776
all 3777
all 3778
spec 663 126 957
spec 3779 5 3780
spec 3748 111 3781
spec 3730 1 3782
imp 3148 1721
= 3176 471
imp 3785 83
all 3786
imp 3787 83
imp 3788 83
imp 3175 3789
imp 3790 83
imp 3154 3791
imp 3792 83
imp 3784 3793
imp 3794 83
+ 17 1496
= 3796 3713
imp 3797 83
all 3798
imp 3799 83
imp 3800 83
all 3801
imp 3802 83
imp 3795 3803
spec 2900 126 2901
spec 3804 5 3805
mp 714 3806 957
mp 3712 3783 3807
+ 471 1498
= 3721 3809
imp 3810 83
all 3811
imp 3812 83
imp 3813 83
all 3814
imp 3815 83
+ 471 1496
= 3817 3674
imp 3818 83
all 3819
imp 3820 83
imp 3821 83
all 3822
imp 3823 83
imp 3824 3728
imp 3816 3825
+ 1495 3246
= 3827 3731
imp 3828 83
all 3829
imp 3830 83
imp 3831 83
all 3832
imp 3833 83
= 3827 3690
imp 3835 83
all 3836
imp 3837 83
imp 3838 83
all 3839
imp 3840 83
imp 3697 3841
imp 3834 3842
all 3843
spec 3779 111 3780
spec 3844 17 3845
spec 3826 1 3846
mp 739 3847 957
+ 17 729
= 3849 732
imp 3850 83
all 3851
imp 3852 83
imp 3853 83
all 3854
imp 3855 83
= 1497 3674
imp 3857 83
all 3858
imp 3859 83
imp 3860 83
all 3861
imp 3862 83
+ 111 1498
= 3796 3864
imp 3865 83
all 3866
imp 3867 83
imp 3868 83
all 3869
imp 3870 83
imp 3863 3871
+ 17 3246
= 3873 3731
imp 3874 83
all 3875
imp 3876 83
imp 3877 83
all 3878
imp 3879 83
imp 3697 3880
all 3881
spec 464 126 957
spec 3882 1 3883
spec 3872 17 3884
imp 3148 307
= 3176 126
imp 3887 83
all 3888
imp 3889 83
imp 3890 83
imp 3175 3891
imp 3892 83
imp 3154 3893
imp 3894 83
imp 3886 3895
imp 3896 83
= 3796 3809
imp 3898 83
all 3899
imp 3900 83
imp 3901 83
all 3902
imp 3903 83
imp 3897 3904
spec 1743 126 1744
spec 3905 1 3906
mp 727 3907 957
mp 3856 3885 3908
mp 2850 3848 3909
mp 1533 3808 3910
mp 2843 3704 3911
mp 711 957 957
intro 3913
intro 3914
mp 713 957 3915
intro 3916
dne 3917
= 0 126
imp 3919 83
= 2 471
imp 3921 83
all 3922
imp 3923 83
spec 3586 126 3587
spec 96 126 957
mp 3924 3925 3926
subst 190 0 126 957 1906
mp 692 957 3928
intro 3929
mp 3920 3927 3930
mp 698 3918 3931
mp 702 957 957
intro 3933
intro 3934
mp 709 3932 3935
intro 3936
dne 3937
mp 702 3912 3938
mp 724 957 957
intro 3940
intro 3941
mp 726 957 3942
intro 3943
dne 3944
mp 698 3945 3931
mp 506 957 957
intro 3947
intro 3948
mp 722 3946 3949
intro 3950
dne 3951
mp 506 3939 3952
mp 103 957 3953
intro 3954
mp 715 957 957
intro 3956
intro 3957
mp 726 957 3958
intro 3959
dne 3960
mp 692 3961 957
subst 355 1 17 3962 975
+ 471 675
+ 126 48
= 3964 3965
imp 3966 83
all 3967
imp 3968 83
imp 3969 83
all 3970
imp 3971 83
imp 3972 3400
imp 3400 3972
imp 3974 83
imp 3973 3975
+ 728 675
= 3977 677
imp 3978 83
all 3979
imp 3980 83
imp 3981 83
all 3982
imp 3983 83
imp 3984 3430
imp 3430 3984
imp 3986 83
imp 3985 3987
imp 3988 83
spec 690 111 957
spec 3989 17 3990
mp 3973 957 957
intro 3992
intro 3993
mp 3976 3991 3994
intro 3995
dne 3996
+ 728 69
+ 471 70
= 3998 3999
imp 4000 83
all 4001
imp 4002 83
imp 4003 83
all 4004
imp 4005 83
subst 4006 126 0 957 957
mp 3972 3997 4007
subst 3430 17 1 3963 4008
mp 694 957 957
intro 4010
intro 4011
mp 713 957 4012
intro 4013
dne 4014
mp 692 4015 957
subst 513 111 1 4009 4016
mp 103 957 4017
intro 4018
mp 3672 3955 4019
intro 4020
dne 4021
intro 4022
mp 740 957 4023
= 2836 732
imp 4025 83
all 4026
imp 4027 83
imp 4028 83
all 4029
imp 4030 83
= 730 2828
imp 4032 83
all 4033
imp 4034 83
imp 4035 83
all 4036
imp 4037 83
= 3721 3190
imp 4039 83
all 4040
imp 4041 83
imp 4042 83
all 4043
imp 4044 83
imp 3681 3728
imp 4045 4046
spec 3844 5 3845
spec 4047 17 4048
= 3796 3190
imp 4050 83
all 4051
imp 4052 83
imp 4053 83
all 4054
imp 4055 83
imp 3681 4056
spec 3882 5 3883
spec 4057 111 4058
mp 3712 4059 3807
mp 4038 4049 4060
subst 327 5 1 957 2059
subst 3904 1 5 4062 3908
mp 4031 4061 4063
intro 4064
mp 741 4024 4065
intro 4066
intro 4067
intro 4068
gen 4069
gen 4070
gen 4071
gen 4072
gen 4073
mp 751 3671 4074
intro 4075
* 0 17
+ 126 4077
= 4078 1
= 676 1
add0 17
law 4081
= 676 112
spec 49 1 957
refl 677
law 4085
subst 4083 48 0 4084 4086
subst 4080 2303 17 4082 4087
subst 4079 677 17 4088 957
= 1 4078
+ 111 0
add0 111
law 4092
= 4078 127
spec 49 5 957
refl 676
law 4096
subst 4094 675 0 4095 4097
subst 4079 4091 111 4093 4098
subst 4090 676 111 4099 4097
subst 3430 676 17 4089 4100
mp 3400 957 4101
intro 4102
gen 4103
mp 680 957 4104
intro 4105
dne 4106
mp 37 957 4107
intro 4108
gen 4109
mp 683 957 4110
intro 4111
dne 4112
intro 4113
mp 685 957 4114
+ 126 675
= 4116 677
imp 4117 83
all 4118
imp 4119 83
imp 4120 83
all 4121
imp 4122 83
+ 17 675
= 4124 677
imp 4125 83
all 4126
imp 4127 83
imp 4128 83
all 4129
imp 4130 83
spec 673 0 957
spec 4131 5 4132
subst 4123 5 1 957 4133
intro 4134
mp 686 4115 4135
intro 4136
gen 4137
gen 4138
mp 691 4076 4139
intro 4140
+ 5 3367
+ 5 70
= 4142 4143
imp 4144 83
all 4145
imp 4146 83
spec 670 0 957
+ 1 3363
= 4149 4149
spec 4145 0 957
refl 4149
law 4152
mp 4150 4151 4153
intro 4154
mp 4147 4148 4155
intro 4156
gen 4157
gen 4158
mp 674 4141 4159
intro 4160
= 3817 3190
imp 4162 83
all 4163
imp 4164 83
imp 4165 83
all 4166
+ 471 3248
= 3827 4168
imp 4169 83
all 4170
imp 4171 83
imp 4172 83
all 4173
imp 4174 83
+ 3188 3749
+ 728 3751
= 4176 4177
imp 4178 83
all 4179
imp 4180 83
imp 4181 83
all 4182
imp 4183 83
* 3188 132
+ 1495 4185
= 4186 4168
imp 4187 83
all 4188
imp 4189 83
spec 4182 134 957
* 1495 134
+ 728 4192
* 1495 25
+ 126 4194
= 4193 4195
spec 4188 25 957
= 4186 1
* 1495 111
+ 728 4199
+ 4200 1496
* 3188 126
+ 1495 4202
* 3188 17
+ 4203 4204
= 4205 1
* 1495 17
+ 471 4207
+ 4208 1496
+ 728 3491
+ 4210 4204
= 4211 1
+ 3817 4207
+ 728 4204
+ 4214 3491
= 4215 1
+ 3190 4207
+ 3247 3491
= 4218 1
* 1 1495
* 17 1495
+ 4221 126
+ 4220 4222
* 3188 134
+ 471 4224
= 1 4225
= 4225 1
+ 4220 4221
+ 126 4228
* 5 3188
* 111 3188
+ 4230 4231
+ 471 4232
= 4233 1
+ 126 4221
+ 4220 4235
+ 471 4231
+ 4230 4237
+ 4230 1
= 4238 4239
+ 1 471
= 1026 4241
spec 15 126 957
spec 4242 4221 4243
refl 4236
law 4245
subst 4240 4235 4222 4244 4246
+ 471 4239
+ 4230 1026
= 4248 4249
+ 728 8
+ 728 1
+ 5 4252
= 4251 4253
all 4254
spec 34 126 957
spec 4255 4220 4256
spec 4250 4221 4257
subst 4234 4236 4223 4247 4258
= 4225 1026
= 4224 1
* 1495 42
* 3188 623
= 4263 1
+ 1498 4207
+ 3246 3491
= 4266 1
+ 4220 4207
+ 4230 3491
= 4269 4239
* 1 3188
= 3248 4271
spec 66 1495 957
spec 4272 17 4273
refl 4268
law 4275
subst 4270 4207 4221 4274 4276
+ 1 3491
= 4266 4278
spec 4272 1 4273
refl 4265
law 4281
subst 4279 1498 4220 4280 4282
subst 4267 4268 4228 4277 4283
* 3188 8
+ 3246 3248
= 4285 4286
* 3486 8
+ 3749 3751
= 4288 4289
all 4290
spec 74 1495 957
spec 4291 1 4292
spec 4287 17 4293
subst 4264 4265 4228 4284 4294
= 4224 3248
+ 1 111
= 112 4297
spec 15 17 957
spec 4298 1 4299
refl 4194
law 4301
subst 4296 25 42 4300 4302
subst 4261 4262 4228 4295 4303
refl 4195
law 4305
subst 4260 4194 4228 4304 4306
subst 4227 4229 4223 4259 4307
subst 4226 4195 4223 4308 4306
+ 4220 126
+ 4310 4221
+ 4230 471
+ 4312 4231
= 4313 1
+ 4312 1
= 4315 4249
* 17 3486
+ 4317 5
+ 4318 1
+ 4317 8
= 4319 4320
all 4321
spec 23 4220 957
spec 4322 126 4323
spec 4316 4221 4324
subst 4314 4236 4223 4247 4325
+ 4310 4207
+ 4312 3491
= 4328 4315
refl 4327
law 4330
subst 4329 4207 4221 4274 4331
= 4218 4278
= 3247 1
+ 126 4220
spec 4242 4220 4243
= 3247 1026
refl 3190
law 4338
subst 4337 1498 4220 4280 4339
subst 4334 4335 4310 4336 4340
refl 4217
law 4342
subst 4333 3190 4310 4341 4343
subst 4219 4327 4311 4332 4344
subst 4219 4311 4223 4326 4345
subst 4219 4223 4195 4309 4346
= 4215 4278
refl 4213
law 4349
subst 4348 3817 3190 957 4350
subst 4216 4217 4195 4347 4351
* 5 1495
+ 4221 471
+ 4353 4354
= 1 4215
+ 4353 471
+ 4357 4221
* 17 3188
+ 4359 728
+ 4360 4231
= 4361 1
+ 471 4221
+ 4353 4363
+ 728 4231
+ 4359 4365
+ 4359 1
= 4366 4367
+ 1 728
= 4252 4369
spec 15 471 957
spec 4370 4221 4371
refl 4364
law 4373
subst 4368 4363 4354 4372 4374
+ 4360 1
+ 4359 4252
= 4376 4377
* 111 3486
+ 4379 5
+ 4380 1
+ 4379 8
= 4381 4382
all 4383
spec 23 4353 957
spec 4384 471 4385
spec 4378 4221 4386
subst 4362 4364 4355 4375 4387
+ 4357 4207
+ 4360 3491
= 4390 4376
refl 4389
law 4392
subst 4391 4207 4221 4274 4393
= 4214 1
+ 471 4353
spec 4370 4353 4371
= 4214 4252
spec 4272 5 4273
refl 3817
law 4400
subst 4398 1496 4353 4399 4401
subst 4395 4396 4357 4397 4402
subst 4348 3817 4357 4403 4350
subst 4216 4389 4358 4394 4404
subst 4216 4358 4355 4388 4405
subst 4356 4213 4355 4406 4350
+ 4354 4353
+ 4231 728
+ 4409 4359
= 4410 1
+ 4221 4357
+ 4231 4367
+ 4231 1
+ 4359 4414
= 4413 4415
* 126 3486
+ 4417 8
+ 4417 1
+ 5 4419
= 4418 4420
all 4421
spec 34 4221 957
spec 4422 4353 4423
spec 4416 471 4424
+ 4221 4396
+ 728 4359
+ 4231 4427
= 4428 4414
refl 4426
law 4430
subst 4429 4396 4357 4397 4431
+ 4409 1
+ 4231 4252
= 4433 4434
+ 4417 5
+ 4436 1
= 4437 4418
all 4438
spec 23 4221 957
spec 4439 471 4440
spec 4435 4353 4441
subst 4411 4426 4412 4432 4442
subst 4411 4412 4355 4425 4443
+ 4354 1496
+ 4409 4204
= 4446 4433
refl 4445
law 4448
subst 4447 1496 4353 4399 4449
+ 1 4204
= 4211 4451
= 4210 1
= 4210 4252
refl 4208
law 4455
subst 4454 4207 4221 4274 4456
subst 4453 4363 4354 4372 4457
refl 4209
law 4459
subst 4452 4208 4354 4458 4460
subst 4212 4445 4408 4450 4461
subst 4212 4408 4355 4444 4462
subst 4212 4355 4213 4407 4463
subst 4212 4213 4195 4352 4464
= 4205 4451
refl 4201
law 4467
subst 4466 4200 4208 957 4468
subst 4206 4209 4195 4465 4469
* 111 1495
+ 4471 728
+ 4353 4472
= 1 4205
+ 4472 4353
* 126 3188
+ 4476 1495
+ 4477 4359
= 4478 1
+ 4353 728
+ 4471 4480
+ 4476 4367
+ 4476 1
+ 4359 4483
= 4482 4484
* 471 3486
+ 4486 8
+ 4486 1
+ 5 4488
= 4487 4489
all 4490
spec 34 4471 957
spec 4491 4353 4492
spec 4485 728 4493
+ 728 4353
+ 4471 4495
+ 1495 4359
+ 4476 4497
= 4498 4483
+ 1495 1
+ 1 1495
= 4500 4501
spec 15 728 957
spec 4502 4353 4503
refl 4496
law 4505
subst 4499 4495 4480 4504 4506
+ 4477 1
+ 4476 4500
= 4508 4509
+ 4486 5
+ 4511 1
= 4512 4487
all 4513
spec 23 4471 957
spec 4514 728 4515
spec 4510 4353 4516
subst 4479 4496 4481 4507 4517
subst 4479 4481 4473 4494 4518
+ 4472 1496
+ 4477 4204
= 4521 4508
refl 4520
law 4523
subst 4522 1496 4353 4399 4524
= 4203 1
+ 728 4471
spec 4502 4471 4503
= 4203 4500
spec 4272 111 4273
refl 4200
law 4531
subst 4529 4199 4471 4530 4532
subst 4526 4527 4472 4528 4533
subst 4466 4200 4472 4534 4468
subst 4206 4520 4475 4525 4535
subst 4206 4475 4473 4519 4536
subst 4474 4201 4473 4537 4468
+ 4353 4471
+ 728 4539
+ 4359 4476
+ 1495 4541
= 4542 1
+ 4353 4527
+ 1495 4476
+ 4359 4545
= 4546 4367
refl 4544
law 4548
subst 4547 4527 4472 4528 4549
+ 1495 4367
+ 4359 4500
= 4551 4552
+ 3188 8
+ 3188 1
+ 5 4555
= 4554 4556
all 4557
spec 34 728 957
spec 4558 4353 4559
spec 4553 4471 4560
subst 4543 4544 4473 4550 4561
= 4186 4500
= 4185 1
* 1495 623
* 3188 561
= 4566 1
+ 1496 4199
+ 4204 4202
= 4569 1
+ 4353 4199
+ 4359 4202
= 4572 4367
refl 4571
law 4574
subst 4573 4199 4471 4530 4575
+ 1 4202
= 4569 4577
refl 4568
law 4579
subst 4578 1496 4353 4399 4580
subst 4570 4571 4539 4576 4581
* 3188 25
+ 4204 3248
= 4583 4584
spec 4291 5 4292
spec 4585 111 4586
subst 4567 4568 4539 4582 4587
= 4185 3248
+ 1 126
= 127 4590
spec 15 111 957
spec 4591 5 4592
refl 4192
law 4594
subst 4589 134 623 4593 4595
subst 4564 4565 4539 4588 4596
refl 4193
law 4598
subst 4563 4192 4539 4597 4599
subst 4198 4540 4473 4562 4600
subst 4198 4473 4201 4538 4601
subst 4198 4201 4195 4470 4602
mp 4196 4197 4603
intro 4604
mp 4190 4191 4605
intro 4606
mp 4184 957 4607
intro 4608
gen 4609
mp 4164 957 4610
intro 4611
dne 4612
mp 4175 957 4613
intro 4614
gen 4615
mp 4167 957 4616
intro 4617
dne 4618
mp 4045 957 4619
intro 4620
gen 4621
mp 578 957 4622
intro 4623
dne 4624
mp 4038 957 4625
intro 4626
gen 4627
mp 581 957 4628
intro 4629
dne 4630
intro 4631
intro 4632
gen 4633
gen 4634
gen 4635
gen 4636
mp 664 4161 4637
intro 4638
imp 968 513
imp 120 4640
spec 213 5 957
spec 4641 1 4642
+ 5 126
= 492 4644
imp 4645 83
all 4646
imp 4647 83
imp 4648 120
imp 658 4649
+ 5 471
= 168 4651
imp 4652 83
all 4653
imp 4654 83
imp 4655 107
imp 2843 4656
all 4657
spec 631 17 957
spec 4658 5 4659
spec 4650 1 4660
mp 452 4661 957
= 112 623
imp 4663 83
all 4664
imp 4665 83
= 127 5
imp 4667 83
all 4668
imp 4669 83
imp 4670 2480
imp 3077 4671
= 470 17
imp 4673 83
all 4674
imp 4675 83
imp 107 2925
imp 4676 4677
all 4678
spec 124 6 957
spec 4679 17 4680
spec 4672 42 4681
mp 636 4682 957
spec 4664 1 957
mp 2296 4684 4300
intro 4685
mp 4666 4683 4686
mp 627 4662 4687
mp 107 4643 4688
= 7 564
imp 4690 83
all 4691
imp 4692 83
= 168 4644
imp 4694 83
all 4695
imp 4696 83
imp 4697 107
imp 651 4698
spec 4658 1 4659
spec 4699 5 4700
+ 126 565
= 2990 4702
imp 4703 83
all 4704
imp 4705 83
imp 4706 83
all 4707
imp 4708 83
imp 658 4709
= 3849 2828
imp 4711 83
all 4712
imp 4713 83
imp 4714 83
all 4715
imp 4716 83
imp 2843 4717
all 4718
spec 464 17 957
spec 4719 5 4720
spec 4710 1 4721
mp 452 4722 957
mp 461 4701 4723
= 112 564
imp 4725 83
all 4726
imp 4727 83
imp 4670 185
imp 2793 4729
+ 5 17
imp 107 2480
imp 2789 4732
all 4733
spec 124 192 957
spec 4734 17 4735
spec 4730 4731 4736
mp 249 4737 957
= 18 4731
spec 4726 5 957
spec 4298 5 4299
mp 4739 4740 4741
intro 4742
mp 4728 4738 4743
mp 4693 4724 4744
mp 203 4689 4745
intro 4746
intro 4747
intro 4748
gen 4749
gen 4750
gen 4751
mp 642 4639 4752
intro 4753
= 168 17
imp 4755 83
all 4756
imp 4757 83
spec 180 5 957
+ 623 1
= 4760 17
imp 4761 83
all 4762
imp 4763 83
= 492 561
imp 4765 83
all 4766
imp 4767 83
+ 561 1
= 4769 5
imp 4770 83
all 4771
imp 4772 83
imp 4773 2480
imp 4768 4774
spec 4679 42 4680
spec 4775 5 4776
mp 627 4777 957
imp 185 4773
imp 651 4779
+ 17 471
+ 4781 1
= 4782 5
imp 4783 83
all 4784
imp 4785 83
imp 185 4786
imp 2843 4787
all 4788
spec 621 17 957
spec 4789 1 4790
spec 4780 5 4791
mp 461 4792 4723
imp 964 249
spec 467 5 957
spec 4794 1 4795
mp 199 4796 957
mp 332 4793 4797
mp 4764 4778 4798
mp 4758 4759 4799
intro 4800
dne 4801
intro 4802
intro 4803
gen 4804
gen 4805
gen 4806
mp 632 4754 4807
intro 4808
= 25 167
imp 4810 83
all 4811
imp 4812 83
= 112 227
imp 4814 83
all 4815
imp 4816 83
imp 2480 120
imp 4817 4818
imp 107 4670
imp 1108 4820
all 4821
spec 124 5 957
spec 4822 6 4823
spec 4819 1 4824
spec 101 5 957
mp 4813 4825 4826
mp 185 4827 957
+ 111 126
+ 4829 1
= 4830 17
imp 4831 83
all 4832
imp 4833 83
= 158 17
imp 4835 83
all 4836
imp 4837 83
= 4830 134
imp 4839 83
all 4840
imp 4841 83
+ 126 471
+ 4843 1
= 4844 132
imp 4845 83
all 4846
imp 4847 83
= 133 5
imp 4849 83
all 4850
imp 4851 83
= 4844 5
imp 4853 83
all 4854
imp 4855 83
imp 4852 4856
imp 4848 4857
+ 471 728
+ 4859 1
= 4860 17
imp 4861 83
all 4862
imp 4863 83
= 4860 5
imp 4865 83
all 4866
imp 4867 83
imp 107 4868
imp 4864 4869
all 4870
spec 124 564 957
spec 4871 25 4872
spec 4858 5 4873
= 112 111
imp 4875 83
all 4876
imp 4877 83
= 127 126
imp 4879 83
all 4880
imp 4881 83
= 1026 5
imp 4883 83
all 4884
imp 4885 83
+ 126 5
= 4844 4887
imp 4888 83
all 4889
imp 4890 83
imp 4886 4891
imp 4882 4892
= 1026 471
imp 4894 83
all 4895
imp 4896 83
+ 1477 1
+ 471 5
= 4898 4899
imp 4900 83
all 4901
imp 4902 83
imp 107 4903
imp 4897 4904
all 4905
= 4252 111
imp 4907 83
all 4908
imp 4909 83
+ 728 17
+ 4911 1
= 4912 134
imp 4913 83
all 4914
imp 4915 83
imp 107 4916
imp 4910 4917
all 4918
all 4919
spec 143 17 957
spec 4920 17 4921
spec 4906 111 4922
spec 4893 1 4923
spec 91 17 957
mp 4878 4924 4925
imp 191 4886
imp 1489 4927
spec 559 111 957
spec 4928 1 4929
mp 911 4930 1539
mp 191 4931 957
mp 4670 4926 4932
mp 4842 4874 4933
= 134 1
imp 4935 4852
spec 109 25 957
spec 4936 5 4937
mp 104 4938 957
mp 4838 4934 4939
intro 4940
= 111 1
imp 4942 83
imp 2925 4943
spec 188 17 957
spec 4944 5 4945
mp 2789 4946 957
= 4091 1
= 4091 112
subst 355 1 0 957 975
refl 2303
law 4951
subst 4949 0 1 4950 4952
subst 4948 25 5 957 4953
= 1 4091
subst 4955 2303 17 4082 4952
subst 4942 2303 5 4954 4956
mp 37 4947 4957
intro 4958
mp 191 4941 4959
mp 4834 957 4960
intro 4961
gen 4962
mp 106 4828 4963
intro 4964
dne 4965
intro 4966
intro 4967
gen 4968
gen 4969
gen 4970
mp 622 4809 4971
intro 4972
imp 3290 911
spec 440 17 957
spec 4974 1 4975
+ 596 442
+ 4091 444
= 4977 4978
imp 4979 83
all 4980
imp 4981 83
imp 4982 83
all 4983
imp 4984 83
+ 564 562
+ 2303 565
= 4986 4987
imp 4988 83
all 4989
imp 4990 83
imp 4991 83
all 4992
imp 4993 83
= 643 3091
imp 4995 83
all 4996
imp 4997 83
imp 4998 83
all 4999
imp 5000 83
imp 4994 5001
+ 561 729
+ 564 731
= 5003 5004
imp 5005 83
all 5006
imp 5007 83
imp 5008 83
all 5009
imp 5010 83
imp 5011 2835
all 5012
+ 561 1496
+ 564 1498
= 5014 5015
imp 5016 83
all 5017
imp 5018 83
imp 5019 83
all 5020
imp 5021 83
= 3673 3864
imp 5023 83
all 5024
imp 5025 83
imp 5026 83
all 5027
imp 5028 83
imp 5022 5029
all 5030
all 5031
spec 586 17 957
spec 5032 1 5033
spec 5013 0 5034
spec 5002 5 5035
+ 126 111
+ 5037 562
= 5038 644
imp 5039 83
all 5040
imp 5041 83
imp 5042 83
all 5043
imp 5044 83
= 1 2303
refl 1894
law 5047
subst 5046 1894 5 2307 5048
refl 8
law 5050
spec 4710 8 4721
mp 604 5052 957
subst 4709 8 8 5051 5053
subst 5045 5 1894 5049 5054
mp 4985 5036 5055
mp 2978 4976 5056
intro 5057
mp 605 957 5058
= 4977 454
imp 5060 83
all 5061
imp 5062 83
imp 5063 83
all 5064
imp 5065 83
+ 5037 565
= 2990 5067
imp 5068 83
all 5069
imp 5070 83
imp 5071 83
all 5072
imp 5073 83
imp 5045 5074
spec 4719 8 4720
spec 5075 5 5076
+ 126 0
+ 5078 565
= 2990 5079
imp 5080 83
all 5081
imp 5082 83
imp 5083 83
all 5084
imp 5085 83
imp 5001 4994
imp 2835 5011
all 5088
imp 5029 5022
all 5090
all 5091
spec 591 17 957
spec 5092 1 5093
spec 5089 0 5094
spec 5087 5 5095
spec 3291 1 3292
mp 415 5097 957
mp 2978 5096 5098
subst 5086 8 8 5051 5099
subst 5045 1894 5 2307 5100
mp 5066 5077 5101
intro 5102
mp 606 5059 5103
intro 5104
gen 5105
gen 5106
gen 5107
mp 612 4973 5108
intro 5109
= 443 2971
imp 5111 83
all 5112
imp 5113 83
imp 5114 83
all 5115
imp 5116 83
* 111 0
+ 17 5118
= 5119 427
imp 5120 83
all 5121
imp 5122 83
spec 5115 0 957
= 4142 2742
spec 5121 1 957
= 5119 1
= 147 1
+ 0 147
= 1 5129
= 5129 1
+ 0 2422
spec 3 2422 957
= 5129 2
* 1 111
= 309 5135
spec 66 17 957
spec 5136 1 5137
refl 2742
law 5139
subst 5134 70 2422 5138 5140
subst 5131 5132 2422 5133 5141
subst 5130 2742 2422 5142 5140
subst 5128 2422 2742 5143 5138
= 1 147
refl 70
law 5146
subst 5145 70 5 957 5147
subst 513 70 2742 5144 5148
= 5119 25
mul0 17
law 5151
refl 4142
law 5153
subst 5150 3367 0 5152 5154
subst 5127 1894 5 2307 5155
subst 5127 5 2742 5149 5156
mp 5125 5126 5157
intro 5158
mp 5123 5124 5159
intro 5160
mp 5117 957 5161
intro 5162
gen 5163
mp 437 957 5164
intro 5165
dne 5166
intro 5167
gen 5168
gen 5169
mp 595 5110 5170
intro 5171
+ 111 471
+ 5173 729
+ 4829 731
= 5174 5175
imp 5176 83
all 5177
imp 5178 83
imp 5179 83
all 5180
imp 5181 83
+ 126 728
+ 5183 1496
+ 4843 1498
= 5184 5185
imp 5186 83
all 5187
imp 5188 83
imp 5189 83
all 5190
imp 5191 83
* 728 17
+ 5173 5193
= 5194 5175
imp 5195 83
all 5196
imp 5197 83
spec 5190 5 957
spec 5196 1 957
= 5194 1
+ 17 574
+ 471 5193
+ 111 5203
= 5204 1
+ 17 575
+ 111 2827
= 5207 1
* 1 471
+ 5209 564
+ 4829 729
= 1 5211
= 5211 1
+ 564 5209
* 5 728
+ 4829 5215
= 5216 1
+ 5209 111
+ 17 5218
+ 5215 1
+ 111 5220
+ 5215 112
= 5221 5222
+ 126 8
+ 5 127
= 5224 5225
all 5226
spec 34 17 957
spec 5227 5209 5228
spec 5223 111 5229
+ 111 5209
+ 17 5231
+ 126 5215
+ 111 5233
= 5234 112
spec 4591 5209 4592
refl 5232
law 5237
subst 5235 5231 5218 5236 5238
+ 111 127
= 4830 5240
+ 4887 1
= 5242 5224
all 5243
spec 23 17 957
spec 5244 111 5245
spec 5241 5209 5246
subst 5217 5232 5219 5239 5247
subst 5217 5219 5210 5230 5248
= 5211 4830
* 1 728
= 731 5251
spec 66 471 957
spec 5252 1 5253
refl 566
law 5255
subst 5250 565 5209 5254 5256
subst 5213 5214 5210 5249 5257
subst 5212 566 5210 5258 5256
= 5207 112
= 2827 1
= 2827 127
refl 575
law 5263
subst 5262 565 5209 5254 5264
subst 5261 5231 5218 5236 5265
refl 5206
law 5267
subst 5260 575 5218 5266 5268
subst 5208 5219 5210 5230 5269
subst 5208 5210 566 5259 5270
= 5204 112
refl 5202
law 5273
subst 5272 574 575 957 5274
subst 5205 5206 566 5271 5275
* 5 471
+ 5277 561
= 1 5204
+ 5277 126
+ 17 5280
* 17 728
+ 5282 1
+ 111 5283
+ 5282 112
= 5284 5285
spec 5227 5277 5228
spec 5286 126 5287
= 5203 1
+ 126 5277
spec 4242 5277 4243
= 5203 1026
spec 5252 5 5253
refl 574
law 5294
subst 5292 562 5277 5293 5295
subst 5289 5290 5280 5291 5296
subst 5272 574 5280 5297 5274
subst 5205 5281 5278 5288 5298
subst 5279 5202 5278 5299 5274
+ 561 5277
+ 5173 5282
= 5302 1
+ 17 5290
+ 471 5282
+ 111 5305
= 5306 112
refl 5304
law 5308
subst 5307 5290 5280 5291 5309
+ 5173 1
+ 111 1026
= 5311 5312
spec 5244 126 5245
spec 5313 5277 5314
subst 5303 5304 5281 5310 5315
subst 5303 5281 5278 5288 5316
= 5194 5311
refl 563
law 5319
subst 5318 562 5277 5293 5320
subst 5201 5301 5278 5317 5321
subst 5201 5278 5202 5300 5322
subst 5201 5202 566 5276 5323
mp 567 5200 5324
intro 5325
mp 5198 5199 5326
intro 5327
mp 5192 957 5328
intro 5329
gen 5330
mp 578 957 5331
intro 5332
dne 5333
mp 5182 957 5334
intro 5335
gen 5336
mp 581 957 5337
intro 5338
dne 5339
intro 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 592 5172 5345
intro 5346
= 5203 732
imp 5348 83
all 5349
imp 5350 83
spec 3814 5 957
spec 5349 1 957
= 5202 5206
+ 1 5203
+ 1 2827
= 5355 5356
= 5203 2827
imp 5357 5358
+ 1 4200
= 5360 13
= 4200 5
imp 5361 5362
all 5363
spec 46 574 957
spec 5364 575 5365
spec 5359 17 5366
= 1 5207
subst 5368 5206 5210 5270 5268
subst 5213 5210 5206 5369 5258
subst 5201 566 5206 5370 957
= 1 5194
subst 5372 563 5278 5322 5320
subst 5205 5278 563 5373 5299
subst 5205 563 5206 5371 5374
mp 5354 5367 5375
mp 576 5353 5376
intro 5377
mp 5351 5352 5378
intro 5379
mp 3816 957 5380
intro 5381
gen 5382
mp 569 957 5383
intro 5384
dne 5385
mp 739 957 5386
intro 5387
gen 5388
mp 572 957 5389
intro 5390
dne 5391
intro 5392
gen 5393
gen 5394
gen 5395
gen 5396
mp 587 5347 5397
intro 5398
+ 147 1
= 5400 17
imp 5401 83
all 5402
imp 5403 83
= 112 147
imp 5405 83
all 5406
imp 5407 83
= 127 145
imp 5409 83
all 5410
imp 5411 83
= 146 5
imp 5413 83
all 5414
imp 5415 83
imp 5416 4670
imp 5412 5417
imp 107 4886
imp 1030 5419
all 5420
spec 124 17 957
spec 5421 70 5422
spec 5418 5 5423
= 127 442
imp 5425 83
all 5426
imp 5427 83
imp 219 5428
spec 555 17 957
spec 5429 1 5430
spec 3586 1 3587
spec 96 1 957
mp 96 5432 5433
subst 190 0 1 957 1906
mp 190 957 5435
intro 5436
mp 2701 5434 5437
mp 219 5431 5438
mp 5408 5424 5439
imp 5128 5416
spec 109 70 957
spec 5441 5 5442
mp 435 5443 957
mp 5404 5440 5444
intro 5445
= 147 309
subst 5447 1 0 957 5147
subst 5128 3367 0 5152 5448
subst 513 70 0 5449 5148
mp 265 957 5450
intro 5451
mp 191 5446 5452
mp 116 957 5453
intro 5454
gen 5455
mp 437 957 5456
intro 5457
dne 5458
intro 5459
intro 5460
gen 5461
gen 5462
mp 560 5399 5463
intro 5464
* 17 51
+ 5466 1
= 5467 69
imp 5468 83
all 5469
imp 5470 83
= 25 5466
imp 5472 83
all 5473
imp 5474 83
* 111 51
= 112 5476
imp 5477 83
all 5478
imp 5479 83
+ 5476 1
= 5481 5
imp 5482 83
all 5483
imp 5484 83
imp 5485 120
imp 5480 5486
* 5 51
spec 4822 5488 4823
spec 5487 59 5489
= 5 5488
imp 513 120
spec 109 5 957
spec 5492 5488 5493
= 1 5466
spec 53 5 957
refl 5488
law 5497
subst 5495 5488 5 5496 5498
mp 5491 5494 5499
mp 5475 5490 5500
= 25 17
imp 5502 83
all 5503
imp 5504 83
= 5481 147
imp 5506 83
all 5507
imp 5508 83
imp 219 5509
imp 4878 5510
= 146 442
imp 5512 83
all 5513
imp 5514 83
imp 107 5515
imp 4882 5516
all 5517
= 1026 111
imp 5519 83
all 5520
imp 5521 83
+ 3419 1
= 5523 147
imp 5524 83
all 5525
imp 5526 83
imp 107 5527
imp 5522 5528
all 5529
all 5530
spec 156 5 957
spec 5531 5 5532
spec 5518 51 5533
spec 5511 1 5534
spec 91 5 957
mp 5505 5535 5536
mp 219 5537 957
mp 5471 5501 5538
intro 5539
gen 5540
gen 5541
mp 556 5465 5542
intro 5543
= 5400 126
imp 5545 83
imp 274 5546
imp 5547 83
imp 5548 83
all 5549
imp 5550 83
imp 270 5551
imp 5552 83
imp 3020 5553
imp 5554 83
imp 5555 83
all 5556
imp 2024 83
imp 249 5558
imp 5559 83
imp 5560 83
all 5561
imp 5562 83
imp 297 5563
imp 5564 83
imp 293 5565
imp 5566 83
imp 5567 83
all 5568
imp 5569 83
spec 305 17 957
spec 5570 5 5571
= 443 3003
imp 5573 83
all 5574
imp 5575 83
imp 5576 83
all 5577
imp 5578 83
spec 5577 1 957
+ 111 3367
= 4143 5581
spec 540 0 957
= 426 1
+ 147 17
= 5585 1
+ 126 5118
= 1 5587
= 5587 1
= 5587 127
refl 5581
law 5591
subst 5590 3367 0 5152 5592
subst 5589 4091 111 4093 5593
subst 5588 5581 111 5594 5592
= 146 471
imp 5596 83
imp 506 5597
imp 5598 83
imp 5599 83
all 5600
imp 5601 83
imp 3044 5602
imp 5603 83
imp 3338 5604
imp 5605 83
imp 3039 1721
= 3045 471
imp 5608 83
all 5609
imp 5610 83
imp 5611 83
imp 274 5612
imp 5613 83
imp 3044 5614
imp 5615 83
imp 5607 5616
imp 5617 83
imp 5618 5545
imp 5606 5619
imp 692 265
= 5523 728
imp 5622 83
imp 3175 5623
imp 5624 83
imp 5625 83
all 5626
imp 5627 83
imp 698 5628
imp 5629 83
imp 5621 5630
imp 5631 83
imp 692 2011
= 716 728
imp 5634 83
all 5635
imp 5636 83
imp 5637 83
imp 506 5638
imp 5639 83
imp 698 5640
imp 5641 83
imp 5633 5642
imp 5643 83
imp 5644 508
imp 5632 5645
all 5646
= 276 1495
imp 5648 83
imp 274 5649
imp 5650 83
imp 5651 83
all 5652
imp 5653 83
imp 270 5654
imp 5655 83
imp 266 5656
imp 5657 83
= 1 728
imp 264 5659
= 310 1495
imp 5661 83
all 5662
imp 5663 83
imp 5664 83
imp 249 5665
imp 5666 83
imp 270 5667
imp 5668 83
imp 5660 5669
imp 5670 83
= 250 728
imp 5671 5672
imp 5658 5673
all 5674
all 5675
spec 536 111 957
spec 5676 17 5677
spec 5647 1 5678
spec 5620 5 5679
mp 5555 5680 957
mp 764 5681 957
subst 5586 111 5581 5595 5682
+ 2422 5
= 1 5585
= 5585 42
refl 333
law 5687
subst 5686 70 2422 5138 5688
subst 5685 333 5684 5689 5688
+ 5 2422
spec 2296 2422 2297
= 426 25
refl 4143
law 5694
subst 5693 70 2422 5138 5695
subst 5584 5691 5684 5692 5696
subst 5584 5684 333 5690 5697
subst 5584 333 5581 5683 5698
mp 5582 5583 5699
intro 5700
mp 542 5580 5701
intro 5702
mp 5579 957 5703
intro 5704
gen 5705
mp 5557 5572 5706
intro 5707
dne 5708
intro 5709
gen 5710
gen 5711
gen 5712
mp 549 5544 5713
intro 5714
imp 3039 264
+ 497 1
= 5717 471
imp 5718 83
imp 506 5719
imp 5720 83
imp 5721 83
all 5722
imp 5723 83
imp 3044 5724
imp 5725 83
imp 5716 5726
imp 5727 83
imp 5618 280
imp 5728 5729
imp 3044 5730
imp 5644 511
imp 5632 5732
imp 698 5733
all 5734
imp 5672 83
imp 249 5736
imp 5737 83
imp 5671 5738
imp 5658 5739
imp 270 5740
all 5741
all 5742
spec 530 111 957
spec 5743 17 5744
spec 5735 5 5745
spec 5731 1 5746
mp 270 5747 3638
mp 287 5748 957
mp 321 5749 957
mp 251 957 957
intro 5751
intro 5752
mp 253 5750 5753
intro 5754
dne 5755
mp 251 957 5756
intro 5757
+ 275 5
= 5759 1
spec 3 1 957
= 5759 13
= 275 1
= 275 2422
refl 69
law 5765
subst 5764 17 0 957 5766
subst 5763 675 0 4095 5767
refl 250
law 5769
subst 5762 69 0 5768 5770
subst 5760 2 1 5761 5771
subst 5760 1 111 3649 5772
mp 251 957 5773
intro 5774
mp 3390 5758 5775
intro 5776
dne 5777
intro 5778
intro 5779
gen 5780
gen 5781
gen 5782
gen 5783
mp 537 5715 5784
intro 5785
mp 284 957 957
intro 5787
intro 5788
mp 286 957 5789
intro 5790
dne 5791
mp 270 5792 957
= 5759 126
imp 5794 83
imp 2793 5795
imp 5796 83
* 471 126
+ 5798 1
= 5799 728
imp 5800 83
imp 3175 5801
imp 5802 83
= 5 17
imp 5804 83
imp 4942 5805
+ 497 5
= 5807 471
imp 5808 83
imp 702 5809
imp 5810 83
+ 5798 17
= 5812 728
imp 5813 83
imp 3685 5814
imp 5815 83
imp 3429 3481
imp 5816 5817
= 470 1495
imp 5819 83
all 5820
imp 5821 83
* 728 471
+ 5823 111
= 5824 1495
imp 5825 83
imp 5822 5826
imp 5827 83
= 471 5
imp 5829 4943
imp 5830 83
imp 3452 5831
imp 5828 5832
all 5833
* 1495 728
+ 5835 17
= 5836 3188
imp 5837 83
imp 3463 5838
imp 5839 83
= 728 5
imp 5841 514
imp 5842 83
imp 3478 5843
imp 5840 5844
all 5845
all 5846
spec 3510 111 3527
spec 5847 5 5848
spec 5834 1 5849
spec 5818 17 5850
mp 5811 5851 957
mp 3402 5852 957
mp 5804 957 957
intro 5854
intro 5855
mp 5806 5853 5856
intro 5857
dne 5858
subst 5803 5 17 5859 957
intro 5860
mp 3402 5861 3543
mp 502 957 5862
intro 5863
gen 5864
mp 3395 957 5865
intro 5866
dne 5867
intro 5868
mp 3396 5869 3557
intro 5870
mp 2793 5871 3565
intro 5872
mp 3044 3578 957
mp 3399 5873 5874
intro 5875
mp 277 957 957
intro 5877
intro 5878
mp 279 957 5879
intro 5880
dne 5881
mp 277 5876 5882
intro 5883
mp 274 957 957
intro 5885
intro 5886
mp 279 957 5887
intro 5888
dne 5889
mp 274 5884 5890
intro 5891
mp 280 5892 957
mp 5797 957 5893
intro 5894
gen 5895
mp 282 5793 5896
intro 5897
dne 5898
intro 5899
intro 5900
intro 5901
gen 5902
gen 5903
gen 5904
gen 5905
mp 531 5786 5906
intro 5907
= 471 192
imp 5909 83
all 5910
spec 220 126 957
spec 2927 126 2932
mp 2917 5913 2942
intro 3541
intro 5915
mp 501 957 5916
intro 5917
dne 5918
mp 496 5914 5919
mp 698 5912 5920
= 126 17
imp 512 83
imp 5922 5923
imp 5924 83
= 470 6
imp 5926 83
all 5927
imp 5928 83
* 192 126
+ 5930 111
= 5931 728
imp 5932 83
imp 5929 5933
imp 5934 83
* 192 17
+ 5936 5
= 5937 728
imp 5938 83
imp 172 5939
imp 5940 83
= 112 471
imp 5942 83
all 5943
imp 5944 83
= 4252 5
imp 5946 83
all 5947
imp 5948 83
= 8 728
imp 5950 83
all 5951
imp 5952 83
imp 5953 3453
imp 5949 5954
spec 213 126 957
spec 5955 17 5956
= 492 167
imp 5958 83
all 5959
imp 5960 83
* 6 111
+ 5962 17
= 5963 1495
+ 58 126
= 5965 1495
imp 5966 1020
imp 5964 5967
imp 5961 5968
= 470 227
imp 5970 83
all 5971
imp 5972 83
* 167 5
+ 5974 111
= 5975 3188
* 167 1
+ 5977 471
= 5978 3188
imp 5979 203
imp 5976 5980
imp 5973 5981
all 5982
= 3414 469
imp 5984 83
all 5985
imp 5986 83
* 227 5
+ 5988 126
= 5989 3486
+ 232 17
= 5991 3486
imp 5992 203
imp 5990 5993
imp 5987 5994
all 5995
all 5996
= 478 3511
= 481 3511
imp 5999 203
imp 5998 6000
imp 476 6001
all 6002
all 6003
all 6004
v n11
= 478 6006
= 481 6006
imp 6008 203
imp 6007 6009
imp 476 6010
all 6011
all 6012
all 6013
all 6014
spec 490 728 957
spec 6015 1 6016
spec 6005 5 6017
spec 5997 111 6018
spec 5983 17 6019
spec 5969 126 6020
mp 172 6021 957
mp 5938 6022 957
mp 5932 6023 957
mp 5522 5957 6024
= 3414 167
imp 6026 83
all 6027
imp 6028 83
* 6 471
+ 6030 126
= 6031 1495
+ 58 17
= 6033 1495
imp 6034 5953
imp 6032 6035
imp 6029 6036
= 3437 227
imp 6038 83
all 6039
imp 6040 83
+ 5974 471
= 6042 3188
+ 5977 111
= 6044 3188
imp 6045 203
imp 6043 6046
imp 6041 6047
all 6048
s 1495
+ 6050 1
= 6051 469
imp 6052 83
all 6053
imp 6054 83
+ 5988 728
= 6056 3486
imp 6057 5993
imp 6055 6058
all 6059
all 6060
spec 6005 111 6017
spec 6061 5 6062
spec 6049 126 6063
spec 6037 17 6064
mp 5929 6065 957
mp 5932 6066 957
mp 5938 6067 957
mp 5945 6025 6068
mp 5922 957 6069
+ 5930 5
= 5931 6071
= 4590 42
imp 6073 5922
= 4241 13
imp 6075 5829
all 6076
spec 46 111 957
spec 6077 5 6078
spec 6074 5930 6079
= 6031 1
= 1495 1
= 5963 6033
refl 126
law 6084
subst 2011 126 17 6069 6085
refl 5937
law 6087
subst 6083 17 126 6086 6088
= 1 5963
subst 6090 5937 728 957 6088
subst 6082 5937 6071 6089 6091
subst 6081 728 6071 6092 957
mp 6072 6080 6093
mp 512 6070 6094
intro 6095
intro 6096
mp 5938 957 957
intro 6098
intro 6099
mp 5940 957 6100
intro 6101
dne 6102
mp 5938 6097 6103
intro 6104
mp 172 957 957
intro 6106
intro 6107
mp 5940 957 6108
intro 6109
dne 6110
mp 172 6105 6111
intro 6112
+ 5135 17
= 6114 1495
imp 6115 83
imp 2480 6116
imp 6117 83
subst 6118 471 192 957 957
mp 5941 6113 6119
intro 6120
mp 5932 957 957
intro 6122
intro 6123
mp 5934 957 6124
intro 6125
dne 6126
mp 5932 6121 6127
intro 6128
mp 5929 957 957
intro 6130
intro 6131
mp 5934 957 6132
intro 6133
dne 6134
mp 5929 6129 6135
intro 6136
= 3414 5
imp 6138 83
all 6139
imp 6140 83
+ 5209 126
= 6142 1495
imp 6143 83
imp 6141 6144
imp 6145 83
subst 6146 471 192 957 957
mp 5935 6137 6147
mp 5925 957 6148
intro 6149
gen 6150
mp 5911 5921 6151
intro 6152
dne 6153
intro 6154
intro 6155
gen 6156
gen 6157
gen 6158
gen 6159
gen 6160
gen 6161
mp 524 5908 6162
intro 6163
* 472 17
+ 6165 126
s 6166
+ 6167 1
= 6168 6166
imp 6169 83
all 6170
imp 6171 83
spec 180 478 957
* 472 5
+ 6174 111
+ 6175 1
= 6176 6166
imp 6177 83
all 6178
imp 6179 83
= 6168 6175
imp 6181 83
all 6182
imp 6183 83
* 3436 111
+ 6185 471
s 6186
+ 6187 1
* 3436 17
+ 6189 126
= 6188 6190
imp 6191 83
all 6192
imp 6193 83
+ 6190 1
= 6195 5
imp 6196 83
all 6197
imp 6198 83
= 6188 5
imp 6200 83
all 6201
imp 6202 83
imp 6199 6203
imp 6194 6204
* 6050 126
+ 6206 728
s 6207
+ 6208 1
= 6209 17
imp 6210 83
all 6211
imp 6212 83
= 6209 5
imp 6214 83
all 6215
imp 6216 83
imp 107 6217
imp 6213 6218
all 6219
s 478
spec 124 6221 957
spec 6220 481 6222
spec 6205 478 6223
+ 6165 472
+ 6225 1
= 6226 6175
imp 6227 83
all 6228
imp 6229 83
= 6168 6225
imp 6231 83
all 6232
imp 6233 83
+ 6185 3436
= 6188 6235
imp 6236 83
all 6237
imp 6238 83
+ 6235 1
= 6240 5
imp 6241 83
all 6242
imp 6243 83
imp 6244 6203
imp 6239 6245
+ 477 469
spec 6220 6247 6222
spec 6246 481 6248
+ 6165 469
+ 6250 1
= 6251 6225
imp 6252 83
all 6253
imp 6254 83
= 6168 6250
imp 6256 83
all 6257
imp 6258 83
+ 6185 472
= 6188 6260
imp 6261 83
all 6262
imp 6263 83
+ 6260 1
= 6265 5
imp 6266 83
all 6267
imp 6268 83
imp 6269 6203
imp 6264 6270
+ 477 227
spec 6220 6272 6222
spec 6271 6247 6273
= 6221 6272
= 6167 1
imp 6276 6203
spec 109 6221 957
spec 6277 6272 6278
= 1 6250
addS 477 111
law 6281
refl 6272
law 6283
subst 6280 6272 6221 6282 6284
mp 6275 6279 6285
mp 6259 6274 6286
+ 6165 1
= 6288 6165
imp 6289 83
all 6290
imp 6291 83
+ 6185 1
= 6293 6185
imp 6294 83
all 6295
imp 6296 83
+ 6185 5
= 6265 6298
imp 6299 83
all 6300
imp 6301 83
imp 6141 6302
imp 6297 6303
+ 6206 1
= 6305 6206
imp 6306 83
all 6307
imp 6308 83
+ 6206 17
+ 6310 1
+ 6206 5
= 6311 6312
imp 6313 83
all 6314
imp 6315 83
imp 107 6316
imp 6309 6317
all 6318
s 3188
* 6320 471
+ 6321 1
= 6322 111
imp 6323 83
all 6324
imp 6325 83
+ 6321 17
+ 6327 1
= 6328 134
imp 6329 83
all 6330
imp 6331 83
imp 107 6332
imp 6326 6333
all 6334
all 6335
spec 143 477 957
spec 6336 477 6337
spec 6319 227 6338
spec 6304 469 6339
spec 91 477 957
mp 6292 6340 6341
mp 476 6342 957
mp 6255 6287 6343
mp 6234 6249 6344
+ 6174 1
= 6346 6175
imp 6347 83
all 6348
imp 6349 83
= 6226 6174
imp 6351 83
all 6352
imp 6353 83
= 6240 6189
imp 6355 83
all 6356
imp 6357 83
+ 6189 1
= 6359 5
imp 6360 83
all 6361
imp 6362 83
imp 6363 6244
imp 6358 6364
+ 6206 6050
+ 6366 1
= 6367 17
imp 6368 83
all 6369
imp 6370 83
= 6367 5
imp 6372 83
all 6373
imp 6374 83
imp 107 6375
imp 6371 6376
all 6377
spec 124 6247 957
spec 6378 480 6379
spec 6365 481 6380
* 472 167
+ 6382 1
= 6383 6174
imp 6384 83
all 6385
imp 6386 83
= 6226 6382
imp 6388 83
all 6389
imp 6390 83
* 3436 227
= 6240 6392
imp 6393 83
all 6394
imp 6395 83
+ 6392 1
= 6397 5
imp 6398 83
all 6399
imp 6400 83
imp 6401 6244
imp 6396 6402
* 469 6
spec 6378 6404 6379
spec 6403 480 6405
= 6247 6404
= 6225 1
imp 6408 6244
spec 109 6247 957
spec 6409 6404 6410
= 1 6382
mulS 469 5
law 6413
refl 6404
law 6415
subst 6412 6404 6247 6414 6416
mp 6407 6411 6417
mp 6391 6406 6418
= 3414 472
imp 6420 83
all 6421
imp 6422 83
= 3437 3436
imp 6424 83
all 6425
imp 6426 83
* 3436 5
= 6397 6428
imp 6429 83
all 6430
imp 6431 83
imp 2480 6432
imp 6427 6433
= 6051 6050
imp 6435 83
all 6436
imp 6437 83
* 6050 17
+ 6439 1
* 6050 5
= 6440 6441
imp 6442 83
all 6443
imp 6444 83
imp 107 6445
imp 6438 6446
all 6447
+ 6320 1
= 6449 111
imp 6450 83
all 6451
imp 6452 83
* 6320 17
+ 6454 1
= 6455 147
imp 6456 83
all 6457
imp 6458 83
imp 107 6459
imp 6453 6460
all 6461
all 6462
spec 156 469 957
spec 6463 469 6464
spec 6448 6 6465
spec 6434 1 6466
spec 91 469 957
mp 6423 6467 6468
mp 185 6469 957
mp 6387 6419 6470
mp 6354 6381 6471
= 481 481
spec 6348 17 957
refl 481
law 6475
mp 6473 6474 6476
intro 6477
mp 6350 6472 6478
mp 6230 6345 6479
mp 6184 6224 6480
= 481 478
= 6175 1
imp 6483 6199
spec 109 481 957
spec 6484 478 6485
= 1 6166
refl 478
law 6488
subst 6487 478 471 957 6489
subst 6483 471 478 6490 957
mp 6482 6486 6491
mp 6180 6481 6492
mp 6172 6173 6493
intro 6494
mp 185 6495 2514
intro 6496
dne 6497
intro 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 491 6164 6507
intro 6508
imp 355 83
spec 209 1 957
spec 208 5 6511
mp 203 6512 1863
spec 5492 1 5493
subst 355 1 5 957 975
mp 103 6514 6515
mp 107 957 6516
intro 6517
mp 6510 6513 6518
intro 6519
gen 6520
gen 6521
mp 468 6509 6522
intro 6523
= 643 4702
imp 6525 83
all 6526
imp 6527 83
imp 6528 83
all 6529
imp 6530 83
= 2827 3705
imp 6532 83
all 6533
imp 6534 83
imp 6535 83
all 6536
imp 6537 83
spec 6536 1 957
= 445 443
spec 6526 5 957
+ 126 3419
= 1 6542
refl 443
law 6544
subst 6543 443 445 957 6545
mp 6540 6541 6546
intro 6547
mp 6528 6539 6548
intro 6549
mp 6538 957 6550
intro 6551
gen 6552
mp 448 957 6553
intro 6554
dne 6555
mp 6531 957 6556
intro 6557
gen 6558
mp 451 957 6559
intro 6560
dne 6561
intro 6562
gen 6563
gen 6564
gen 6565
mp 465 6524 6566
intro 6567
= 444 111
imp 6569 83
all 6570
imp 6571 83
+ 111 145
= 444 6573
imp 6574 83
all 6575
imp 6576 83
= 444 145
imp 6578 83
all 6579
imp 6580 83
= 565 4887
imp 6582 83
all 6583
imp 6584 83
= 565 126
imp 6586 83
all 6587
imp 6588 83
imp 6585 6589
imp 1489 6590
= 731 18
imp 6592 83
all 6593
imp 6594 83
= 731 17
imp 6596 83
all 6597
imp 6598 83
imp 6595 6599
imp 1510 6600
all 6601
spec 424 111 957
spec 6602 17 6603
spec 6591 147 6604
= 147 147
spec 6579 5 957
refl 147
law 6608
mp 6606 6607 6609
intro 6610
mp 6581 6605 6611
= 309 426
spec 6575 1 957
= 442 1
= 1 6573
refl 426
law 6617
subst 6616 426 427 957 6618
+ 0 442
= 1 6620
= 6620 1
+ 0 5135
spec 3 5135 957
= 6620 2
* 1 126
= 444 6626
spec 66 111 957
spec 6627 1 6628
refl 427
law 6630
subst 6625 309 5135 6629 6631
subst 6622 6623 5135 6624 6632
subst 6621 427 5135 6633 6631
subst 6615 5135 427 6634 6629
subst 6615 427 426 6619 6635
mp 6613 6614 6636
intro 6637
mp 6577 6612 6638
mp 6572 957 6639
intro 6640
gen 6641
mp 430 957 6642
intro 6643
dne 6644
mp 407 957 6645
intro 6646
gen 6647
mp 433 957 6648
intro 6649
dne 6650
intro 6651
gen 6652
gen 6653
mp 441 6568 6654
intro 6655
= 309 4731
imp 6657 83
all 6658
imp 6659 83
= 444 17
imp 6661 83
all 6662
imp 6663 83
= 444 18
imp 6665 83
all 6666
imp 6667 83
imp 6668 911
imp 6664 6669
= 565 17
imp 6671 83
all 6672
imp 6673 83
= 565 18
imp 6675 83
all 6676
imp 6677 83
imp 6678 1489
imp 6674 6679
all 6680
spec 419 17 957
spec 6681 1 6682
spec 6670 5 6683
mp 415 6684 957
spec 2296 1 2297
subst 911 8 13 6686 957
mp 6660 6685 6687
intro 6688
intro 6689
gen 6690
gen 6691
gen 6692
mp 425 6656 6693
intro 6694
= 444 596
imp 6696 83
all 6697
= 565 111
imp 6699 83
all 6700
imp 6701 83
+ 5037 1
= 6703 126
imp 6704 83
all 6705
imp 6706 83
refl 17
law 6708
subst 307 17 0 957 6709
spec 86 126 957
subst 1510 0 17 6710 6711
intro 6712
= 112 0
imp 6714 83
all 6715
imp 6716 83
spec 402 17 957
+ 0 126
= 4830 6719
imp 6720 83
all 6721
imp 6722 83
+ 0 5
= 5242 6724
imp 6725 83
all 6726
imp 6727 83
= 127 0
imp 6729 83
all 6730
imp 6731 83
imp 6728 6732
+ 4899 1
= 6734 18
imp 6735 83
all 6736
imp 6737 83
imp 6738 1030
all 6739
spec 165 17 957
spec 6740 0 6741
spec 6733 111 6742
= 6703 6719
imp 6744 83
all 6745
imp 6746 83
= 4830 5037
imp 6748 83
all 6749
imp 6750 83
+ 471 126
= 4844 6752
imp 6753 83
all 6754
imp 6755 83
+ 6752 1
= 6757 5
imp 6758 83
all 6759
imp 6760 83
imp 6761 4856
imp 6756 6762
+ 0 111
spec 4871 596 4872
spec 6763 6764 6765
= 564 596
= 4829 1
imp 6768 4856
spec 109 564 957
spec 6769 596 6770
= 1 5037
spec 4591 17 4592
refl 596
law 6774
subst 6772 596 564 6773 6775
mp 6767 6771 6776
mp 6751 6766 6777
= 127 6719
imp 6779 83
all 6780
imp 6781 83
= 6757 471
imp 6783 83
all 6784
imp 6785 83
imp 4886 6761
imp 6786 6787
+ 728 471
+ 6789 1
= 6790 17
imp 6791 83
all 6792
imp 6793 83
= 6790 5
imp 6795 83
all 6796
imp 6797 83
imp 107 6798
imp 6794 6799
all 6800
spec 124 596 957
spec 6801 111 6802
spec 6788 6764 6803
mp 6707 6804 957
= 111 6764
imp 3430 4886
spec 109 111 957
spec 6807 6764 6808
= 1 6719
spec 3 111 957
refl 6764
law 6812
subst 6810 6764 111 6811 6813
mp 6806 6809 6814
mp 6782 6805 6815
mp 6747 6778 6816
mp 6723 6743 6817
mp 6717 6718 6818
mp 264 6713 6819
intro 6820
= 3425 126
imp 6822 83
all 6823
imp 6824 83
= 6703 562
imp 6826 83
all 6827
imp 6828 83
= 6757 5193
imp 6830 83
all 6831
imp 6832 83
+ 5193 1
= 6834 5
imp 6835 83
all 6836
imp 6837 83
imp 6838 6761
imp 6833 6839
spec 6801 444 6802
spec 6840 111 6841
= 596 444
= 5037 1
imp 6844 6761
spec 109 596 957
spec 6845 444 6846
= 1 562
refl 444
law 6849
subst 6848 444 596 957 6850
mp 6843 6847 6851
mp 6829 6842 6852
= 5523 126
imp 6854 83
all 6855
imp 6856 83
= 3425 3419
imp 6858 83
all 6859
imp 6860 83
= 6834 3442
imp 6862 83
all 6863
imp 6864 83
+ 3442 1
= 6866 5
imp 6867 83
all 6868
imp 6869 83
imp 6870 6838
imp 6865 6871
+ 4199 1
= 6873 17
imp 6874 83
all 6875
imp 6876 83
= 6873 5
imp 6878 83
all 6879
imp 6880 83
imp 107 6881
imp 6877 6882
all 6883
spec 124 444 957
spec 6884 442 6885
spec 6872 111 6886
= 4252 728
imp 6888 83
all 6889
imp 6890 83
= 6834 729
imp 6892 83
all 6893
imp 6894 83
imp 107 6895
imp 6891 6896
= 4500 1495
imp 6898 83
all 6899
imp 6900 83
+ 4207 1
= 6902 1496
imp 6903 83
all 6904
imp 6905 83
imp 107 6906
imp 6901 6907
all 6908
= 4555 111
imp 6910 83
all 6911
imp 6912 83
+ 4204 1
= 6914 147
imp 6915 83
all 6916
imp 6917 83
imp 107 6918
imp 6913 6919
all 6920
all 6921
spec 156 126 957
spec 6922 126 6923
spec 6909 1 6924
spec 6897 5 6925
spec 91 126 957
mp 4897 6926 6927
mp 203 6928 1863
mp 6861 6887 6929
= 442 111
= 3419 1
imp 6932 6870
spec 109 442 957
spec 6933 111 6934
mp 6931 6935 957
mp 6857 6930 6936
mp 6825 6853 6937
mp 6707 6821 6938
mp 6702 957 6939
intro 6940
= 731 126
imp 6942 83
all 6943
imp 6944 83
spec 6943 1 957
= 4702 5037
+ 1 729
= 6948 4590
= 729 126
imp 6949 6950
+ 1 4207
= 6952 13
= 4207 5
imp 6953 6954
all 6955
spec 46 565 957
spec 6956 111 6957
spec 6951 126 6958
= 730 1
+ 3419 565
+ 3442 729
= 6962 1
* 471 25
* 728 134
= 6965 1
= 6965 731
refl 6964
law 6968
subst 6967 25 5 957 6969
subst 6966 562 5037 957 6970
= 1 6965
* 728 112
+ 3442 731
= 6973 6974
* 1495 8
+ 1496 1498
= 6976 6977
all 6978
spec 74 471 957
spec 6979 17 6980
spec 6975 1 6981
subst 6972 6964 6961 6982 6969
subst 6963 6964 5037 6971 6983
= 730 6948
= 1 3442
refl 3419
law 6987
subst 6986 3419 126 957 6988
refl 4702
law 6990
subst 6985 126 3419 6989 6991
subst 6960 6961 5037 6984 6992
mp 6947 6959 6993
mp 6699 6946 6994
intro 6995
mp 6945 957 6996
intro 6997
gen 6998
mp 106 957 6999
intro 7000
dne 7001
mp 6702 957 7002
intro 7003
mp 199 6941 7004
intro 7005
dne 7006
mp 6702 957 7007
intro 7008
gen 7009
mp 6698 957 7010
intro 7011
dne 7012
mp 6664 957 7013
intro 7014
gen 7015
mp 406 957 7016
intro 7017
dne 7018
intro 7019
intro 7020
gen 7021
gen 7022
gen 7023
mp 420 6695 7024
intro 7025
spec 212 0 1896
mp 401 7027 957
mp 96 7028 5433
intro 7029
gen 7030
mp 403 7026 7031
intro 7032
spec 1592 1 957
subst 327 5 383 957 2059
= 2403 1
= 2406 1
+ 1 55
= 2409 8
spec 56 1 957
refl 7038
law 7041
subst 7039 55 1 7040 7042
+ 1 2240
= 2406 7044
refl 2280
law 7046
subst 7045 55 1 7040 7047
subst 7037 7038 383 7043 7048
spec 2281 1 2287
subst 7036 2280 383 7049 7050
= 843 64
subst 7052 353 2193 2338 2597
subst 2517 2279 383 7051 7053
subst 2517 383 5 7035 7054
mp 388 7034 7055
intro 7056
mp 1594 957 7057
intro 7058
gen 7059
mp 386 957 7060
intro 7061
dne 7062
intro 7063
mp 392 957 7064
spec 893 1 957
subst 2595 365 5 957 2597
subst 513 365 383 7054 7067
mp 384 7066 7068
intro 7069
mp 895 957 7070
intro 7071
gen 7072
mp 390 957 7073
intro 7074
dne 7075
intro 7076
mp 393 7065 7077
intro 7078
gen 7079
mp 397 7033 7080
intro 7081
= 8 51
imp 7083 83
all 7084
imp 7085 83
spec 212 51 1896
spec 351 1 957
spec 350 51 7088
mp 374 957 957
intro 7090
intro 7091
mp 376 957 7092
intro 7093
dne 7094
spec 225 51 957
mp 360 7095 7096
mp 364 957 957
intro 7098
intro 7099
mp 372 7097 7100
intro 7101
dne 7102
mp 364 7089 7103
mp 7086 7087 7104
mp 219 7105 5438
intro 7106
intro 7107
gen 7108
gen 7109
mp 382 7082 7110
intro 7111
+ 2299 1
= 7113 2295
imp 7114 83
all 7115
imp 7116 83
= 5242 18
imp 7118 83
all 7119
imp 7120 83
imp 7121 1108
all 7122
spec 165 5 957
spec 7123 1 7124
spec 163 51 7125
= 168 2295
imp 7127 83
all 7128
imp 7129 83
= 7113 167
imp 7131 83
all 7132
imp 7133 83
+ 111 51
+ 7135 1
= 7136 227
imp 7137 83
all 7138
imp 7139 83
= 7136 5
imp 7141 83
all 7142
imp 7143 83
imp 2480 7144
imp 7140 7145
+ 126 51
+ 7147 1
= 7148 17
imp 7149 83
all 7150
imp 7151 83
= 7148 5
imp 7153 83
all 7154
imp 7155 83
imp 107 7156
imp 7152 7157
all 7158
spec 124 2295 957
spec 7159 6 7160
spec 7146 2400 7161
= 2295 6
imp 2301 7144
spec 109 2295 957
spec 7164 6 7165
= 1 167
refl 6
law 7168
subst 7167 6 2194 2317 7169
subst 2301 2194 6 7170 2298
mp 7163 7166 7171
mp 7134 7162 7172
= 7 2295
imp 7174 83
all 7175
imp 7176 83
imp 185 2480
imp 5961 7178
spec 4679 192 4680
spec 7179 2400 7180
mp 172 7181 957
= 192 2400
= 6 1
imp 7184 185
spec 109 192 957
spec 7185 2400 7186
= 1 2295
spec 15 1 957
spec 14 51 7189
refl 2400
law 7191
subst 7188 2400 215 7190 7192
= 2295 1
s 1885
= 2302 192
refl 7195
law 7197
subst 7196 1885 1 1901 7198
addS 1 0
law 7200
subst 7194 7195 192 7199 7201
subst 7188 2400 192 7202 7192
subst 7184 2400 215 7190 7203
subst 7184 215 2400 7193 7204
mp 7183 7187 7205
mp 7177 7182 7206
mp 7130 7173 7207
mp 7117 7126 7208
intro 7209
gen 7210
gen 7211
mp 352 7112 7212
intro 7213
= 250 126
imp 7215 83
imp 249 7216
imp 7217 83
imp 7218 83
all 7219
imp 7220 83
imp 7221 83
all 7222
imp 7223 83
imp 219 7224
spec 262 5 957
spec 7225 1 7226
mp 219 7227 5438
imp 321 83
all 7229
imp 7230 83
imp 5618 83
all 7232
imp 7233 83
spec 7232 1 957
imp 280 5618
imp 511 5644
all 7237
imp 5738 5671
all 7239
all 7240
spec 325 111 957
spec 7241 17 7242
spec 7238 5 7243
spec 7236 1 7244
mp 254 7245 957
mp 321 7235 7246
intro 7247
mp 7234 957 7248
intro 7249
gen 7250
mp 256 957 7251
intro 7252
dne 7253
mp 7231 957 7254
intro 7255
gen 7256
mp 259 7228 7257
intro 7258
dne 7259
mp 347 957 7260
intro 7261
= 5 5
imp 190 7263
+ 59 17
= 7265 17
imp 7266 83
all 7267
imp 7268 83
imp 7269 83
imp 185 7270
imp 7271 83
imp 219 7272
imp 7273 83
imp 7264 7274
imp 7275 83
spec 345 5 957
intro 2059
mp 7264 957 7278
spec 2702 1 2703
mp 219 7280 957
mp 2700 7281 4950
intro 7282
dne 7283
intro 7284
mp 7273 7279 7285
intro 7286
mp 7276 7277 7287
intro 7288
mp 347 957 7289
intro 7290
mp 191 7262 7291
intro 7292
dne 7293
gen 7294
gen 7295
mp 349 7214 7296
intro 7297
spec 2702 17 2703
= 215 167
imp 7300 83
all 7301
imp 7302 83
imp 185 219
imp 7303 7304
spec 2930 192 2931
spec 7305 17 7306
spec 2938 1 2939
mp 96 7308 5433
mp 225 7307 7309
mp 249 957 957
intro 7311
intro 7312
mp 253 957 7313
intro 7314
dne 7315
mp 249 7310 7316
mp 270 7299 7317
mp 3631 7318 6710
intro 7319
dne 7320
intro 7321
mp 308 957 7322
mp 249 957 7316
spec 312 5 957
mp 253 957 5753
intro 7326
dne 7327
mp 251 7325 7328
intro 7329
mp 314 7324 7330
intro 7331
intro 7332
mp 318 7323 7333
intro 7334
intro 7335
gen 7336
gen 7337
gen 7338
gen 7339
mp 326 7298 7340
intro 7341
imp 5557 83
imp 511 83
all 7344
imp 7345 83
imp 3044 7346
imp 7347 83
imp 3040 7348
imp 7349 83
imp 7350 83
all 7351
imp 7352 83
spec 7351 5 957
imp 280 5728
imp 511 5632
all 7356
imp 5738 5658
all 7358
all 7359
spec 291 111 957
spec 7360 17 7361
spec 7357 5 7362
spec 7355 1 7363
mp 254 7364 957
mp 287 7354 7365
intro 7366
mp 7353 957 7367
intro 7368
gen 7369
mp 256 957 7370
intro 7371
dne 7372
mp 7343 957 7373
intro 7374
gen 7375
mp 259 7228 7376
intro 7377
dne 7378
mp 304 957 7379
intro 7380
imp 190 1888
+ 3363 1
= 7383 17
imp 7384 83
imp 332 7385
imp 7386 83
imp 7387 83
all 7388
imp 7389 83
imp 219 7390
imp 7391 83
imp 7382 7392
imp 7393 83
spec 302 0 957
mp 7382 957 1907
mp 7391 7396 7285
intro 7397
mp 7394 7395 7398
intro 7399
mp 304 957 7400
intro 7401
mp 191 7381 7402
intro 7403
dne 7404
gen 7405
gen 7406
mp 306 7342 7407
intro 7408
mp 266 957 7322
spec 281 1 957
mp 254 7411 957
intro 7412
intro 7413
mp 284 7410 7414
intro 7415
intro 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 292 7409 7421
intro 7422
spec 220 1 957
mp 219 7424 957
imp 5551 83
all 7426
imp 7427 83
imp 5563 83
all 7429
imp 7430 83
subst 327 5 192 957 2059
= 7 167
imp 7433 83
all 7434
imp 7435 83
+ 5977 5
= 7437 126
imp 7438 83
all 7439
imp 7440 83
imp 7441 83
imp 7436 7442
imp 7443 83
imp 7444 83
all 7445
spec 244 1 957
spec 243 17 7447
= 7 469
imp 7449 83
all 7450
imp 7451 83
+ 5988 1
= 7453 471
imp 7454 83
imp 7452 7455
imp 7456 83
imp 7457 83
all 7458
imp 7459 83
imp 7460 83
all 7461
imp 7462 83
= 7 472
imp 7464 83
all 7465
imp 7466 83
+ 477 1
= 7468 728
imp 7469 83
imp 7467 7470
imp 7471 83
imp 7472 83
all 7473
imp 7474 83
imp 7475 83
all 7476
imp 7477 83
spec 7476 1 957
= 168 227
imp 7480 83
all 7481
imp 7482 83
imp 7483 7439
imp 7484 83
spec 7458 5 957
mp 7483 957 957
mp 7438 7487 957
intro 7488
mp 7485 7486 7489
intro 7490
mp 7460 7479 7491
intro 7492
mp 7478 957 7493
intro 7494
gen 7495
mp 7440 957 7496
intro 7497
dne 7498
intro 7499
mp 7441 957 957
intro 7501
intro 7502
mp 7443 957 7503
intro 7504
dne 7505
mp 7441 7500 7506
intro 7507
mp 7436 957 957
intro 7509
intro 7510
mp 7443 957 7511
intro 7512
dne 7513
mp 7436 7508 7514
intro 7515
mp 7444 7516 957
mp 7463 957 7517
intro 7518
gen 7519
mp 7446 7448 7520
intro 7521
dne 7522
subst 7431 192 5 7432 7523
mp 7428 957 7524
intro 7525
gen 7526
mp 195 7425 7527
intro 7528
dne 7529
intro 7530
gen 7531
gen 7532
mp 263 7423 7533
intro 7534
= 233 167
imp 7536 83
all 7537
imp 7538 83
imp 7539 83
imp 231 7540
imp 7541 83
imp 7542 83
all 7543
imp 7544 83
imp 243 7545
all 7546
= 7437 0
imp 7548 83
all 7549
imp 7550 83
imp 7551 83
imp 7436 7552
imp 7553 83
imp 7554 83
all 7555
imp 7556 83
ind 243
+ 58 0
= 7559 0
imp 7560 83
all 7561
imp 7562 83
imp 7563 83
imp 225 7564
imp 7565 83
spec 7555 0 957
spec 225 1 957
mp 225 957 7568
* 192 0
+ 7570 0
= 7571 0
spec 7561 0 957
* 6 0
+ 7574 0
= 7575 1
mul0 192
law 7577
add0 7570
law 7579
subst 7576 7570 0 7578 7580
mp 7572 7573 7581
intro 7582
mp 7563 7569 7583
intro 7584
mp 7566 7567 7585
intro 7586
mp 7557 7558 7587
+ 480 5
= 7589 227
imp 7590 83
all 7591
imp 7592 83
imp 7593 83
imp 7452 7594
imp 7595 83
imp 7596 83
all 7597
imp 7598 83
mp 237 957 957
intro 7600
intro 7601
mp 239 957 7602
intro 7603
dne 7604
* 472 1
+ 7606 5
= 7607 469
imp 7608 83
all 7609
imp 7610 83
imp 7611 83
imp 7467 7612
imp 7613 83
imp 7614 83
all 7615
imp 7616 83
= 6 227
imp 7618 83
s 167
+ 7620 1
= 7621 469
imp 7622 83
all 7623
imp 7624 83
+ 480 167
= 7626 227
imp 7627 83
all 7628
imp 7629 83
imp 7630 83
imp 7625 7631
imp 7632 83
spec 7615 6 957
= 168 469
imp 7635 83
all 7636
imp 7637 83
imp 2294 83
s 227
+ 7640 1
= 7641 5
imp 7642 83
all 7643
imp 7644 83
imp 7639 7645
imp 2480 7646
spec 209 6 957
spec 7647 227 7648
mp 7638 7649 957
mp 7619 7650 957
mp 7625 957 7651
+ 232 6
= 7653 167
spec 7628 1 957
+ 477 167
= 7656 1
s 233
+ 477 17
s 7659
= 7660 192
refl 7658
law 7662
subst 7661 233 17 957 7663
addS 232 5
law 7665
subst 7657 7658 167 7664 7666
mp 7654 7655 7667
intro 7668
mp 7630 7652 7669
intro 7670
mp 7633 7634 7671
intro 7672
mp 7617 957 7673
intro 7674
+ 480 0
= 7676 227
imp 7677 83
all 7678
imp 7679 83
imp 7680 83
imp 2921 7681
imp 7682 83
spec 7615 0 957
spec 225 111 957
mp 2921 957 7685
* 227 192
+ 7687 0
= 7688 167
spec 7678 192 957
+ 6404 0
= 7691 1
+ 232 227
= 6247 1
+ 64 1
+ 64 167
= 7695 7696
= 1 469
subst 7167 6 227 957 7169
refl 227
law 7700
subst 7698 227 6 7699 7701
+ 58 6
refl 7703
law 7704
subst 7697 6 227 7702 7705
subst 7694 7653 167 7667 7706
mulS 227 1
law 7708
add0 7687
law 7710
subst 7692 7687 7693 7709 7711
subst 7692 7693 167 7707 7712
mp 7689 7690 7713
intro 7714
mp 7680 7686 7715
intro 7716
mp 7683 7684 7717
intro 7718
mp 7617 957 7719
intro 7720
mp 7619 7675 7721
intro 7722
dne 7723
mp 7617 957 7724
intro 7725
gen 7726
mp 236 7605 7727
intro 7728
dne 7729
intro 7730
mp 231 957 957
intro 7732
intro 7733
mp 239 957 7734
intro 7735
dne 7736
mp 231 7731 7737
mp 7599 957 7738
intro 7739
gen 7740
mp 242 957 7741
intro 7742
dne 7743
intro 7744
gen 7745
mp 7547 7588 7746
gen 7747
mp 245 7535 7748
intro 7749
gen 7309
mp 226 7750 7751
intro 7752
spec 197 1 957
mp 191 7754 7283
intro 7755
gen 7756
mp 221 7753 7757
intro 7758
spec 4679 1 4680
spec 4733 5 7760
imp 514 2480
imp 120 7762
spec 209 5 957
spec 7763 1 7764
mp 107 7765 957
mp 186 7766 957
mp 185 7761 7767
mp 203 7768 957
mp 4758 4759 7769
intro 7770
dne 7771
intro 7772
intro 7773
gen 7774
gen 7775
mp 214 7759 7776
intro 7777
mp 191 7754 957
= 470 111
imp 7780 83
all 7781
imp 7782 83
spec 7781 1 957
+ 469 5
= 7785 1
= 1 132
refl 134
law 7788
subst 7787 134 17 957 7789
subst 307 17 134 7790 6709
= 7785 127
+ 51 4297
+ 111 192
+ 126 6
= 1 7795
= 7795 1
+ 111 215
+ 126 2194
= 7799 1
+ 51 112
+ 51 4887
= 7802 215
spec 4591 1 4592
refl 7801
law 7805
subst 7803 112 4297 7804 7806
+ 126 215
+ 51 127
= 7808 7809
+ 471 8
+ 5 1026
= 7811 7812
all 7813
spec 34 111 957
spec 7814 51 7815
spec 7810 1 7816
subst 7800 7801 7793 7807 7817
= 7795 127
refl 7794
law 7820
subst 7819 192 215 7204 7821
subst 7797 7798 7793 7818 7822
subst 7796 7794 7793 7823 7821
+ 51 111
+ 7825 1
+ 51 126
+ 7827 5
= 7828 1
+ 7827 1
= 7830 7809
spec 2225 111 2226
spec 7831 1 7832
subst 7829 7801 7793 7807 7833
= 7785 13
= 469 1
spec 4591 51 4592
= 1 7147
= 7147 1
s 4091
s 5078
= 7841 192
refl 7840
law 7843
subst 7842 4091 111 4093 7844
addS 111 0
law 7846
subst 7839 7840 227 7845 7847
refl 7135
law 7849
subst 7838 7135 227 7848 7850
subst 7836 7135 7825 7837 7851
refl 492
law 7853
subst 7835 227 7825 7852 7854
subst 7786 7826 7793 7834 7855
subst 7786 7793 7794 7824 7856
subst 7792 192 5 7432 7857
subst 7786 134 17 7791 7858
mp 2786 7784 7859
intro 7860
mp 7783 957 7861
intro 7862
gen 7863
mp 195 7779 7864
intro 7865
dne 7866
mp 2789 957 7867
intro 7868
= 111 112
subst 7870 0 1 4950 4956
subst 4942 25 5 957 7871
mp 37 957 7872
intro 7873
dne 7874
mp 2789 957 7875
intro 7876
mp 191 7869 7877
intro 7878
dne 7879
mp 2789 957 7880
intro 7881
gen 7882
mp 106 957 7883
intro 7884
dne 7885
intro 7886
intro 7887
gen 7888
gen 7889
mp 210 7778 7890
intro 7891
imp 185 83
= 8 167
imp 7894 83
all 7895
imp 7896 83
imp 7893 7897
all 7898
imp 205 7899
all 7900
imp 96 83
imp 7902 401
all 7903
ind 205
mp 96 957 5433
intro 7906
dne 7907
intro 7908
gen 7909
mp 7904 7905 7910
= 25 227
imp 7912 83
all 7913
imp 7914 83
= 8 469
imp 7916 83
all 7917
imp 7918 83
spec 174 1 957
spec 173 17 7920
imp 4670 83
imp 7922 1020
spec 7923 1 957
imp 4670 5929
spec 174 17 957
spec 7925 1 7926
mp 120 7927 957
subst 2925 192 5 7432 7928
mp 2789 957 7929
intro 7930
mp 964 7924 7931
mp 968 7921 7932
subst 7919 192 5 7432 7933
mp 7915 957 7934
intro 7935
gen 7936
mp 195 7779 7937
intro 7938
dne 7939
mp 7897 957 7940
intro 7941
= 8 227
imp 7943 83
all 7944
imp 7945 83
spec 96 6 957
subst 7946 0 1 4950 7947
mp 7897 957 7948
intro 7949
mp 191 7942 7950
intro 7951
dne 7952
intro 7953
gen 7954
intro 7955
gen 7956
mp 7901 7911 7957
mp 206 7892 7958
intro 7959
= 192 0
imp 7961 83
= 6 192
imp 7963 83
all 7964
imp 7965 83
imp 7962 7966
imp 197 7967
all 7968
imp 1888 83
= 0 192
imp 7971 83
all 7972
imp 7973 83
imp 7970 7974
ind 197
mp 1888 957 1906
intro 7977
dne 7978
intro 7979
mp 7975 7976 7980
= 192 192
spec 7964 1 957
refl 192
law 7984
mp 7982 7983 7985
intro 7986
intro 7987
intro 7988
gen 7989
mp 7969 7981 7990
mp 198 7960 7991
intro 7992
mp 185 7761 957
spec 109 1 957
spec 108 5 7995
mp 355 7996 4062
mp 203 7994 7997
mp 4758 4759 7998
intro 7999
intro 8000
gen 8001
gen 8002
mp 189 7993 8003
intro 8004
nz 1
law 8006
+ 5 192
= 8008 1894
+ 1 6
= 8010 1885
= 6 0
imp 8011 8012
+ 1 167
= 8014 13
= 167 5
imp 8015 8016
all 8017
spec 46 192 957
spec 8018 0 8019
spec 8013 5 8020
+ 17 6
= 8022 1
+ 167 5
= 8024 1
subst 8025 5 1894 5049 957
+ 51 13
= 1 8024
+ 2196 5
= 8029 1
+ 51 18
= 8031 215
refl 2223
law 8033
subst 8032 8 13 6686 8034
spec 2221 1 2227
subst 8030 2223 8027 8035 8036
= 8024 13
refl 7
law 8039
subst 8038 6 2194 2317 8040
subst 8025 2222 8027 8037 8041
subst 8028 7 8027 8042 8040
+ 5 215
+ 17 2194
= 8045 1
spec 2209 1 2215
subst 8046 2223 8027 8035 8047
= 8022 25
refl 8008
law 8050
subst 8049 192 215 7204 8051
subst 8023 8044 8027 8048 8052
subst 8023 8027 7 8043 8053
subst 8023 7 1894 8026 8054
mp 8009 8021 8055
mp 7961 8007 8056
mp 83 957 8057
intro 8058
gen 8059
mp 178 957 8060
intro 8061
dne 8062
intro 8063
gen 8064
mp 181 8005 8065
intro 8066
spec 5959 1 957
+ 227 5
= 8069 192
subst 327 5 25 1537 2059
= 8069 1
+ 51 42
s 25
s 134
= 1 8075
= 8075 1
+ 42 51
+ 623 51
= 8079 1
+ 1 2196
= 8044 2223
spec 34 1 957
spec 33 51 8083
spec 8082 17 8084
+ 1 2299
+ 5 7135
= 8087 8
spec 4298 51 4299
refl 8086
law 8090
subst 8088 2299 2196 8089 8091
= 4760 2211
spec 23 1 957
spec 22 17 8094
spec 8093 51 8095
subst 8080 8086 8081 8092 8096
subst 8080 8081 8073 8085 8097
s 42
= 1 8079
+ 42 0
s 8101
+ 623 0
s 8103
= 8104 192
add0 42
law 8106
refl 8102
law 8108
subst 8105 8101 42 8107 8109
addS 42 0
law 8111
subst 8080 8102 8099 8110 8112
refl 8078
law 8114
subst 8100 8078 8099 8113 8115
= 8075 192
refl 8074
law 8118
subst 8117 25 42 4300 8119
subst 8077 8099 8078 8116 8120
subst 8077 8078 8073 8098 8121
subst 8076 8074 8073 8122 8119
+ 7825 5
= 8124 1
+ 51 134
= 8126 215
refl 2208
law 8128
subst 8127 25 42 4300 8129
= 7826 7801
spec 2225 17 2226
spec 8131 1 8132
subst 8125 2208 8073 8130 8133
= 8069 13
= 227 1
= 1 7135
= 7135 1
= 7840 192
refl 2304
law 8140
subst 8139 2303 17 4082 8141
addS 17 0
law 8143
subst 8138 2304 167 8142 8144
refl 2299
law 8146
subst 8137 2299 167 8145 8147
subst 8136 2299 2196 8089 8148
refl 168
law 8150
subst 8135 167 2196 8149 8151
subst 8072 2220 8073 8134 8152
subst 8072 8073 8074 8123 8153
subst 8070 25 5 8071 8154
mp 169 8068 8155
intro 8156
mp 5961 957 8157
intro 8158
gen 8159
mp 106 957 8160
intro 8161
dne 8162
intro 8163
gen 8164
gen 8165
mp 175 8067 8166
intro 8167
spec 129 1 957
+ 112 5
= 8170 18
= 5242 112
= 4887 111
imp 8172 8173
= 4898 8
= 1477 5
imp 8175 8176
all 8177
spec 40 112 957
spec 8178 17 8179
spec 8174 5 8180
+ 4887 17
= 8182 1
+ 1 623
+ 132 5
= 1 8185
= 8185 1
+ 561 5
= 8188 1
+ 5 4297
spec 2213 1 2214
spec 32 111 8191
+ 17 4887
= 8193 25
refl 2211
law 8195
subst 8194 112 4297 7804 8196
+ 17 127
= 4769 8198
spec 2366 111 2367
spec 8199 1 8200
subst 8189 2211 8190 8197 8201
subst 8189 8190 8184 8192 8202
= 8185 13
refl 158
law 8205
subst 8204 134 623 4593 8206
subst 8187 4760 8184 8203 8207
subst 8186 158 8184 8208 8206
+ 4297 5
+ 4644 17
= 8211 1
+ 1 134
+ 5 132
= 8214 8
refl 8213
law 8216
subst 8215 134 623 4593 8217
+ 4644 1
= 8219 5225
spec 22 111 8094
spec 8220 5 8221
subst 8212 8213 8184 8218 8222
= 8182 42
refl 8170
law 8225
subst 8224 112 4297 7804 8226
subst 8183 8210 8184 8223 8227
subst 8183 8184 158 8209 8228
subst 8183 158 18 957 8229
mp 8171 8181 8230
mp 113 8169 8231
intro 8232
mp 131 957 8233
intro 8234
gen 8235
mp 161 957 8236
intro 8237
dne 8238
intro 8239
gen 8240
gen 8241
gen 8242
mp 166 8168 8243
intro 8244
* 471 111
+ 8246 1
= 8247 145
imp 8248 83
all 8249
imp 8250 83
* 728 126
+ 8252 1
= 8253 8246
imp 8254 83
all 8255
imp 8256 83
* 5 111
+ 8258 444
+ 8246 8259
= 8260 145
spec 8255 8259 957
* 17 126
+ 8263 64
+ 8252 8264
= 8265 5135
= 1 4911
refl 4899
law 8268
subst 8267 4899 126 957 8269
subst 2011 126 4899 8270 6085
* 4911 5
+ 8263 8272
+ 8252 8273
* 4911 1
= 8274 8275
= 1 4887
refl 112
law 8278
subst 8277 112 17 957 8279
subst 307 17 112 8280 6709
= 8274 1
* 111 471
+ 8258 8283
+ 5209 8284
+ 64 8285
* 4899 112
* 4911 4887
= 1 8288
= 8288 1
* 4651 4297
+ 17 728
* 8292 4644
= 8293 1
+ 64 8258
+ 5209 8283
+ 8295 8296
* 5 17
+ 8298 8263
* 126 728
+ 5215 8300
+ 8299 8301
= 8302 1
+ 8258 8296
+ 64 8304
+ 8263 8301
+ 8298 8306
+ 8298 1
= 8307 8308
+ 8263 5220
+ 8263 1
+ 5215 8311
= 8310 8312
+ 8283 8
+ 8283 1
+ 5 8315
= 8314 8316
all 8317
spec 34 8258 957
spec 8318 5209 8319
spec 8313 8283 8320
refl 8305
law 8322
subst 8309 8304 8285 8321 8323
+ 8299 1
+ 8298 8311
= 8325 8326
* 17 111
+ 8328 5
+ 8329 1
+ 8328 8
= 8330 8331
all 8332
spec 23 64 957
spec 8333 8258 8334
spec 8327 8296 8335
subst 8303 8305 8286 8324 8336
* 5 4297
* 471 4297
+ 8338 8339
* 17 4644
* 728 4644
+ 8341 8342
= 8343 1
+ 8295 8339
+ 8299 8342
= 8346 8325
= 8342 1
+ 565 8246
+ 729 8252
= 8350 1
+ 5209 8246
+ 5215 8252
= 8353 5220
spec 5252 111 5253
refl 8352
law 8356
subst 8354 8246 8283 8355 8357
+ 1 8252
= 8350 8359
refl 8349
law 8361
subst 8360 565 5209 5254 8362
subst 8351 8352 8296 8358 8363
* 728 8
+ 729 731
= 8365 8366
spec 6979 1 6980
spec 8367 111 8368
subst 8348 8349 8296 8364 8369
refl 8345
law 8371
subst 8347 8339 8296 8370 8372
+ 1 8342
= 8343 8374
= 8341 1
+ 59 8258
+ 69 8263
+ 1 8263
= 8378 8379
= 70 2422
spec 66 5 957
spec 8381 1 8382
refl 8377
law 8384
subst 8380 59 64 8383 8385
* 111 8
+ 147 309
= 8387 8388
all 8389
spec 74 5 957
spec 8390 1 8391
spec 72 111 8392
subst 8376 8377 8295 8386 8393
refl 8340
law 8395
subst 8375 8338 8295 8394 8396
subst 8344 8345 8297 8373 8397
* 8292 1
+ 70 731
= 8399 8400
* 134 1
+ 309 59
= 8402 8403
all 8404
spec 80 5 957
spec 8405 471 8406
spec 8401 4297 8407
subst 8294 8340 8297 8398 8408
subst 8294 8297 8286 8337 8409
* 4651 112
* 8292 4887
= 8412 8399
refl 8411
law 8414
subst 8413 112 4297 7804 8415
* 1 4887
= 8288 8417
spec 4370 5 4371
refl 8287
law 8420
subst 8418 4899 4651 8419 8421
subst 8290 8411 8291 8416 8422
subst 8290 8291 8286 8410 8423
subst 8289 8287 8286 8424 8421
+ 5209 8258
+ 64 8426
+ 8283 8427
+ 5215 8263
+ 8298 8429
+ 8300 8430
= 8431 1
+ 8283 8426
+ 64 8433
+ 8300 8429
+ 8298 8435
= 8436 8308
= 8435 1
+ 8283 8258
+ 5209 8439
+ 8300 8263
+ 5215 8441
= 8442 5220
+ 8300 1
+ 1 8300
= 8444 8445
spec 15 8283 957
spec 8446 8258 8447
refl 8440
law 8449
subst 8443 8439 8284 8448 8450
+ 8300 5220
+ 5215 8444
= 8452 8453
* 471 1495
+ 8455 8
+ 8455 1
+ 5 8457
= 8456 8458
all 8459
spec 34 8283 957
spec 8460 5209 8461
spec 8454 8258 8462
subst 8438 8440 8285 8451 8463
refl 8434
law 8465
subst 8437 8433 8285 8464 8466
+ 8300 8308
+ 8298 8444
= 8468 8469
spec 8460 64 8461
spec 8470 8426 8471
subst 8432 8434 8286 8467 8472
* 4899 1
+ 8258 8474
+ 8283 8475
+ 8300 8273
= 8477 8444
= 8273 1
+ 64 5209
+ 8258 8480
+ 8298 5215
+ 8263 8482
= 8483 1
+ 8258 5209
+ 64 8485
+ 8263 5215
+ 8298 8487
= 8488 8308
= 8311 8379
spec 15 8258 957
spec 8490 5209 8491
refl 8486
law 8493
subst 8489 8485 8426 8492 8494
+ 8263 8308
= 8496 8326
spec 8318 64 8319
spec 8497 5209 8498
subst 8484 8486 8427 8495 8499
= 8273 8311
= 8272 1
* 4651 1
* 8292 5
= 8504 1
+ 59 565
+ 69 729
= 8507 1
+ 64 565
+ 8298 729
= 8510 8308
refl 8509
law 8512
subst 8511 565 5209 5254 8513
= 8507 6948
refl 8506
law 8516
subst 8515 59 64 8383 8517
subst 8508 8509 8480 8514 8518
spec 8401 1 8407
subst 8505 8506 8480 8519 8520
= 8272 64
refl 8474
law 8523
subst 8522 4899 4651 8419 8524
subst 8502 8503 8480 8521 8525
refl 8475
law 8527
subst 8501 8474 8480 8526 8528
subst 8479 8481 8427 8500 8529
refl 8476
law 8531
subst 8478 8475 8427 8530 8532
+ 1 8273
= 8274 8534
+ 8246 8475
refl 8536
law 8537
subst 8535 8246 8283 8355 8538
subst 8282 8476 8428 8533 8539
subst 8282 8428 8286 8473 8540
subst 8282 8286 8287 8425 8541
subst 8276 112 17 8281 8542
subst 8266 4899 126 8271 8543
mp 8261 8262 8544
intro 8545
mp 8257 957 8546
intro 8547
gen 8548
mp 115 957 8549
intro 8550
dne 8551
mp 8251 957 8552
intro 8553
gen 8554
mp 130 957 8555
intro 8556
dne 8557
intro 8558
intro 8559
gen 8560
gen 8561
gen 8562
gen 8563
mp 157 8245 8564
intro 8565
+ 471 111
+ 8567 1
= 8568 132
imp 8569 83
all 8570
imp 8571 83
+ 728 126
+ 8573 1
= 8574 8567
imp 8575 83
all 8576
imp 8577 83
+ 8567 8
= 8579 132
spec 8576 8 957
+ 8573 18
= 8582 4297
= 8582 4912
= 8582 1
+ 5 5173
+ 1 8586
+ 4899 112
+ 4911 4887
= 1 8589
= 8589 1
+ 4651 4297
+ 8292 4644
= 8593 1
+ 1 5173
+ 5 8595
spec 32 5173 8191
+ 471 4297
+ 5 8598
+ 728 4644
+ 17 8600
= 8601 25
= 8600 1
+ 1 8567
+ 5 8573
= 8605 8
spec 4370 111 4371
refl 8604
law 8608
subst 8606 8567 5173 8607 8609
+ 1495 8
+ 5 4500
= 8611 8612
all 8613
spec 34 471 957
spec 8614 1 8615
spec 4254 111 8616
subst 8603 8604 8595 8610 8617
refl 8599
law 8619
subst 8602 8598 8595 8618 8620
+ 8292 1
+ 17 4252
= 8622 8623
spec 2366 471 2367
spec 8624 4297 8625
subst 8594 8599 8596 8621 8626
subst 8594 8596 8587 8597 8627
+ 4651 112
+ 8292 4887
= 8630 8622
refl 8629
law 8632
subst 8631 112 4297 7804 8633
+ 1 4887
= 8589 8635
refl 8588
law 8637
subst 8636 4899 4651 8419 8638
subst 8591 8629 8592 8634 8639
subst 8591 8592 8587 8628 8640
subst 8590 8588 8587 8641 8638
+ 5173 13
+ 5183 4731
= 8644 1
+ 1 4651
+ 111 8646
+ 5 8292
+ 126 8648
= 8649 1
+ 111 4651
+ 1 8651
+ 126 8292
+ 5 8653
= 8654 8
+ 126 25
= 8656 8198
spec 7814 5 7815
spec 8657 471 8658
refl 8652
law 8660
subst 8655 8651 8586 8659 8661
spec 7814 1 7815
spec 5226 4651 8663
subst 8650 8652 8587 8662 8664
+ 471 13
+ 111 8666
+ 728 4731
+ 126 8668
= 8669 127
= 8668 1
+ 1 4899
+ 5 4911
= 8673 8
refl 8672
law 8675
subst 8674 4899 4651 8419 8676
spec 4254 5 8616
subst 8671 8672 8646 8677 8678
refl 8667
law 8680
subst 8670 8666 8646 8679 8681
+ 5183 1
+ 126 4252
= 8683 8684
= 6734 7811
all 8686
spec 23 111 957
spec 8687 471 8688
spec 8685 13 8689
subst 8645 8667 8647 8682 8690
subst 8645 8647 8587 8665 8691
+ 5173 8
+ 5183 18
= 8694 8683
refl 8693
law 8696
subst 8695 8 13 6686 8697
+ 1 18
= 8582 8699
refl 8579
law 8701
subst 8700 8567 5173 8607 8702
subst 8585 8693 8643 8698 8703
subst 8585 8643 8587 8692 8704
subst 8585 8587 8588 8642 8705
subst 8584 112 17 8281 8706
subst 8583 4899 126 8271 8707
mp 8580 8581 8708
intro 8709
mp 8578 957 8710
intro 8711
gen 8712
mp 115 957 8713
intro 8714
dne 8715
mp 8572 957 8716
intro 8717
gen 8718
mp 130 957 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
gen 8725
gen 8726
gen 8727
mp 144 8566 8728
intro 8729
= 5224 17
spec 5520 8 957
+ 471 18
= 8733 1
= 8733 13
= 1 1477
refl 4887
law 8737
subst 8736 4887 111 957 8738
refl 111
law 8740
subst 1721 111 4887 8739 8741
+ 1 4644
+ 1477 5
= 1 8744
= 8744 1
+ 4781 5
= 8747 1
+ 5 4590
spec 32 126 8191
+ 17 4899
= 8751 25
spec 4242 1 4243
refl 5225
law 8754
subst 8752 127 4590 8753 8755
+ 17 1026
= 4782 8757
spec 2366 126 2367
spec 8758 1 8759
subst 8748 5225 8749 8756 8760
subst 8748 8749 8743 8750 8761
= 8744 13
spec 4242 5 4243
refl 5242
law 8765
subst 8763 4887 4644 8764 8766
subst 8746 8219 8743 8762 8767
subst 8745 5242 8743 8768 8766
+ 126 13
+ 471 4731
= 8771 1
+ 5 1477
= 8773 8
refl 8635
law 8775
subst 8774 4887 4644 8764 8776
spec 4255 1 4256
spec 7813 5 8778
subst 8772 8635 8743 8777 8779
= 8733 1026
refl 5224
law 8782
subst 8781 8 13 6686 8783
subst 8734 8770 8743 8780 8784
subst 8734 8743 5242 8769 8785
subst 8735 4887 111 8742 8786
subst 8734 112 17 8281 8787
mp 8731 8732 8788
intro 8789
mp 5522 957 8790
intro 8791
gen 8792
mp 115 957 8793
intro 8794
dne 8795
mp 1108 957 8796
intro 8797
gen 8798
mp 115 957 8799
intro 8800
dne 8801
intro 8802
intro 8803
gen 8804
gen 8805
gen 8806
mp 125 8730 8807
intro 8808
spec 105 0 957
= 2303 1
subst 8811 5 1 957 2307
mp 1895 8810 8812
intro 8813
intro 8814
gen 8815
gen 8816
mp 110 8809 8817
intro 8818
= 2400 192
spec 99 51 957
= 1 6
subst 8822 192 215 7204 7985
subst 7194 215 192 8823 7190
mp 8820 8821 8824
intro 8825
gen 8826
mp 102 8819 8827
intro 8828
spec 94 1 957
mp 3 8830 5761
intro 8831
gen 8832
mp 97 8829 8833
intro 8834
= 1885 1
spec 89 0 957
mp 8836 8837 1901
intro 8838
gen 8839
mp 92 8835 8840
intro 8841
* 1 0
= 8843 0
spec 84 0 957
mul0 1
law 8846
mp 8844 8845 8847
intro 8848
gen 8849
mp 87 8842 8850
intro 8851
* 596 5
= 8853 1
* 1 18
* 5 596
= 8856 1
+ 2422 64
+ 8258 8298
= 8859 1
+ 70 64
+ 147 8298
= 8862 5400
spec 66 1 957
spec 65 5 8864
refl 8861
law 8866
subst 8863 64 59 8865 8867
+ 1 8298
= 8859 8869
spec 65 17 8864
refl 8858
law 8872
subst 8870 2422 70 8871 8873
subst 8860 8861 77 8868 8874
* 5 112
+ 8258 59
= 8876 8877
spec 74 1 957
spec 73 17 8879
spec 8878 5 8880
subst 8857 8858 77 8875 8881
* 596 1
* 1 596
= 8883 8884
spec 66 18 957
spec 8885 1 8886
subst 8854 8855 77 8882 8887
gen 8888
gen 8889
gen 8890
mp 81 8852 8891
intro 8892
* 17 8008
* 17 192
+ 69 8895
= 8894 8896
imp 72 8897
all 8898
* 5 1885
+ 59 3363
= 8900 8901
ind 72
* 17 1894
= 8904 1
= 69 1
+ 59 0
+ 69 0
= 8908 250
= 1 3367
refl 3363
law 8911
subst 8910 3363 0 3372 8912
refl 8907
law 8914
subst 8909 0 3363 8913 8915
= 1 8908
add0 59
law 8918
subst 8917 8907 59 8919 8915
subst 8906 8907 8901 8916 8920
= 8904 70
refl 8900
law 8923
subst 8922 1885 1 1901 8924
subst 8905 59 8901 8921 8925
mp 8902 8903 8926
* 111 8022
= 8928 1
* 17 9
s 18
* 111 8931
= 8932 1
+ 68 17
* 111 18
+ 8935 111
= 8936 1
+ 71 17
+ 275 147
+ 8939 111
= 8940 1
+ 70 17
+ 69 8942
+ 147 111
+ 275 8944
= 8945 276
* 111 6
= 1 8947
mulS 17 1
law 8949
refl 8895
law 8951
subst 8948 8895 8942 8950 8952
refl 8943
law 8954
subst 8946 8942 8895 8953 8955
+ 8939 1
+ 275 5400
= 8957 8958
+ 5807 1
+ 497 8
= 8960 8961
all 8962
spec 23 69 957
spec 8963 70 8964
spec 8959 17 8965
subst 8941 8943 8896 8956 8966
= 8936 4297
refl 8934
law 8969
subst 8968 68 71 957 8970
subst 8937 8938 8896 8967 8971
mulS 17 8
law 8973
subst 8933 8934 8896 8972 8974
= 8928 309
addS 5 1
law 8977
refl 8894
law 8979
subst 8976 8008 9 8978 8980
subst 8929 8930 8896 8975 8981
intro 8982
gen 8983
mp 8899 8927 8984
gen 8985
gen 8986
mp 75 8893 8987
intro 8988
* 5 192
* 192 5
= 8990 8991
imp 65 8992
all 8993
= 8843 48
ind 65
= 3363 1
= 1 675
refl 48
law 8999
subst 8998 48 0 4084 9000
subst 8997 0 48 9001 8847
mp 8995 8996 9002
* 17 6
= 9004 1
+ 59 5
+ 69 17
= 9007 1
+ 64 5
* 6 17
= 1 9010
spec 62 1 957
spec 61 5 9012
refl 8991
law 9014
subst 9011 8991 9009 9013 9015
= 9007 42
refl 9006
law 9018
subst 9017 59 64 957 9019
subst 9008 9009 8991 9016 9020
mulS 5 1
law 9022
subst 9005 9006 8991 9021 9023
intro 9024
gen 9025
mp 8994 9003 9026
gen 9027
mp 67 8989 9028
intro 9029
* 6 192
+ 8990 192
= 9031 9032
imp 61 9033
all 9034
+ 8843 0
= 7570 9036
ind 61
= 7574 1
= 1 3364
add0 8843
law 9041
refl 9036
law 9043
subst 9040 9036 8843 9042 9044
= 1 3363
refl 8843
law 9047
subst 9046 8843 0 8847 9048
subst 2700 8843 9036 9045 9049
subst 9039 0 9036 9050 7578
mp 9037 9038 9051
* 167 6
= 9053 1
+ 5974 167
= 9055 1
+ 60 6
+ 69 5
+ 9058 167
= 9059 1
+ 60 5
s 9061
+ 9058 17
s 9063
= 9064 1
+ 9006 1
s 9066
+ 9007 5
s 9068
= 9069 1
+ 9006 192
+ 9007 6
= 9072 8010
= 1 9004
refl 8990
law 9075
subst 9074 8990 9006 9023 9076
refl 9071
law 9078
subst 9073 9006 8990 9077 9079
= 1 9072
addS 9006 1
law 9082
subst 9081 9071 9067 9083 9079
subst 9070 9071 9032 9080 9084
= 9064 192
+ 9058 1
+ 250 5
= 9087 9088
+ 5759 1
+ 276 5
= 9090 9091
all 9092
spec 29 59 957
spec 9093 1 9094
spec 9089 5 9095
refl 9062
law 9097
subst 9086 9061 9066 9096 9098
subst 9065 9067 9032 9085 9099
addS 60 5
law 9101
subst 9060 9062 9032 9100 9102
= 9055 8014
subst 9104 58 60 957 7705
subst 9056 9057 9032 9103 9105
mulS 6 1
law 9107
subst 9054 7703 9032 9106 9108
intro 9109
gen 9110
mp 9035 9052 9111
gen 9112
mp 63 9030 9113
intro 9114
* 51 192
= 9116 192
imp 56 9117
all 9118
* 51 0
= 9120 0
ind 56
mul0 51
law 9123
mp 9121 9122 9124
* 51 6
= 9126 1
+ 55 51
+ 2240 51
= 9129 1
+ 55 0
s 9131
+ 2240 0
s 9133
= 9134 1
s 55
s 2240
= 9137 192
refl 9136
law 9139
subst 9138 55 1 957 9140
= 9134 192
add0 55
law 9143
refl 9132
law 9145
subst 9142 9131 55 9144 9146
subst 9135 9136 192 9141 9147
addS 55 0
law 9149
subst 9130 9132 192 9148 9150
mulS 51 1
law 9152
subst 9127 9128 192 9151 9153
intro 9154
gen 9155
mp 9119 9125 9156
mp 57 9115 9157
intro 9158
= 5488 1
+ 8843 1
+ 3363 5
= 9162 1
= 9162 13
refl 9161
law 9165
subst 9164 8843 0 8847 9166
subst 9163 2 1 5761 9167
mulS 1 0
law 9169
subst 9160 9161 1 9168 9170
gen 9171
mp 54 9159 9172
intro 9173
* 0 192
= 9175 0
imp 49 9176
all 9177
* 0 0
= 9179 0
ind 49
mul0 0
law 9182
mp 9180 9181 9183
* 0 6
= 9185 1
+ 48 0
+ 675 0
= 9188 1
add0 48
law 9190
subst 9189 48 0 957 9191
mulS 0 1
law 9193
subst 9186 9187 0 9192 9194
intro 9195
gen 9196
mp 9178 9184 9197
mp 50 9174 9198
intro 9199
= 112 25
imp 9201 3400
= 127 8
imp 9203 3479
all 9204
spec 40 17 957
spec 9205 5 9206
spec 9202 1 9207
= 623 1
spec 14 5 7189
subst 9209 13 8 9210 957
subst 4935 42 8 9211 4300
mp 36 9208 9212
intro 9213
gen 9214
gen 9215
gen 9216
mp 47 9200 9217
intro 9218
+ 17 192
= 9220 8008
imp 9221 37
imp 38 9222
all 9223
= 1894 1885
imp 9225 103
ind 38
subst 8811 1885 1 1901 957
subst 513 1894 1 9228 5049
intro 9229
mp 9226 9227 9230
= 8074 9
inj 25 8
law 9233
+ 111 6
= 9235 1
subst 9236 8008 9 8978 957
= 1 9235
addS 17 1
law 9239
refl 9220
law 9241
subst 9238 9220 8074 9240 9242
subst 8077 9220 9 9237 9243
mp 9232 9234 9244
mp 36 957 9245
intro 9246
intro 9247
gen 9248
mp 9224 9231 9249
gen 9250
gen 9251
mp 41 9219 9252
intro 9253
+ 111 18
= 9255 1
+ 596 5
= 9257 1
+ 4731 1
+ 17 112
= 613 9260
spec 2366 17 2367
spec 9261 1 9262
= 9257 13
refl 19
law 9265
subst 9264 18 4731 4741 9266
subst 9258 9259 31 9263 9267
= 1 9257
+ 596 1
+ 111 25
= 9270 9271
spec 5244 5 5245
spec 9272 1 9273
subst 9269 19 20 9274 9266
subst 9256 19 31 9268 9275
gen 9276
gen 9277
gen 9278
mp 35 9254 9279
intro 9280
+ 17 13
+ 134 17
= 1 9283
spec 5244 1 5245
spec 2365 5 9285
refl 26
law 9287
subst 9284 26 9282 9286 9288
= 9255 112
refl 20
law 9291
subst 9290 8 13 6686 9292
subst 9256 9282 26 9289 9293
subst 9258 20 26 9294 9274
gen 9295
gen 9296
gen 9297
mp 30 9281 9298
intro 9299
+ 18 192
+ 17 8008
= 9301 9302
imp 21 9303
all 9304
+ 8 0
+ 5 1885
= 9306 9307
ind 21
+ 18 0
= 9310 1
= 18 25
= 1 1894
refl 1885
law 9314
subst 9313 1885 1 1901 9315
subst 9312 1 1885 9316 5051
add0 8
law 9318
subst 9311 8 9307 9317 9319
mp 9308 9309 9320
+ 596 6
= 9322 1
s 19
s 9257
= 9325 1
s 20
s 9255
= 9328 1
+ 17 9
+ 111 8931
= 9331 112
= 1 8022
subst 9333 8008 9 8978 8051
refl 9330
law 9335
subst 9332 9 8008 9334 9336
= 1 9331
addS 17 8
law 9339
subst 9338 9330 9327 9340 9336
subst 9329 9330 9302 9337 9341
= 9325 192
refl 9324
law 9344
subst 9343 19 20 957 9345
subst 9326 9327 9302 9342 9346
addS 18 1
law 9348
subst 9323 9324 9302 9347 9349
intro 9350
gen 9351
mp 9305 9321 9352
gen 9353
gen 9354
mp 24 9300 9355
intro 9356
+ 192 5
= 8008 9358
imp 14 9359
all 9360
= 1885 2
ind 14
= 1 6724
refl 2
law 9365
subst 9364 2 1 5761 9366
subst 1895 1 2 9367 1901
mp 9362 9363 9368
= 8931 1
s 13
+ 6 17
= 1 9372
spec 11 1 957
spec 10 5 9374
refl 9358
law 9376
subst 9373 9358 9371 9375 9377
= 8931 192
refl 9
law 9380
subst 9379 8 13 957 9381
subst 9370 9371 9358 9378 9382
subst 8023 9 9358 9383 8978
intro 9384
gen 9385
mp 9361 9369 9386
gen 9387
mp 16 9357 9388
intro 9389
+ 6 192
s 8008
= 9391 9392
imp 10 9393
all 9394
+ 192 0
= 9396 7195
ind 10
+ 6 0
= 9399 1
subst 7963 1 1885 9316 7985
add0 192
law 9402
subst 9400 192 7195 9401 9403
mp 9397 9398 9404
+ 167 6
= 9406 1
s 7
s 8024
= 9409 1
s 9
s 8931
= 9412 192
refl 9411
law 9414
subst 9413 9 8008 9334 9415
= 9409 192
refl 9408
law 9418
subst 9417 7 9 957 9419
subst 9410 9411 9392 9416 9420
addS 6 1
law 9422
subst 9407 9408 9392 9421 9423
intro 9424
gen 9425
mp 9395 9405 9426
gen 9427
mp 12 9390 9428
intro 9429
+ 0 192
= 9431 192
imp 3 9432
all 9433
= 977 0
ind 3
mp 9435 9436 984
+ 0 6
= 9438 1
s 2
s 6724
= 9441 192
refl 9440
law 9443
subst 9442 2 1 957 9444
addS 0 1
law 9446
subst 9439 9440 192 9445 9447
intro 9448
gen 9449
mp 9434 9437 9450
mp 4 9430 9451"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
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
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))) :=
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
