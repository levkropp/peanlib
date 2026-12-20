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
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
s 1
* 132 2
+ 133 1
= 4 134
imp 135 8
all 136
imp 137 8
imp 131 138
all 139
imp 131 58
all 141
imp 140 142
imp 142 140
imp 144 8
imp 143 145
imp 146 8
all 147"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
+ 51 1
* 51 5
s 258
= 257 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 0
= 17 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
= 184 0
imp 273 89
all 274
imp 275 89
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 142 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n6
= 59 292
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
= 1 51
imp 300 301
imp 296 302
all 303
s 6
+ 305 1
s 183
* 307 127
s 308
= 306 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 6
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 304 322
imp 304 89
= 7 309
imp 325 89
all 326
imp 327 89
+ 314 5
= 142 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 328 334
imp 335 89
imp 324 336
imp 337 89
imp 323 338
imp 339 89
imp 291 340
imp 276 341
all 342
all 343
imp 272 89
imp 344 345
imp 346 89
imp 347 89
imp 272 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
= 257 6
imp 358 89
all 359
imp 360 89
all 361
= 257 17
imp 363 89
all 364
imp 365 89
= 257 5
imp 367 89
all 368
imp 369 89
= 257 69
imp 371 89
all 372
imp 373 89
imp 370 374
imp 366 375
all 376
all 377
* 127 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 69
imp 384 89
all 385
imp 386 89
imp 383 387
all 388
all 389
all 390
imp 188 123
all 392
all 393
= 25 69
imp 395 89
all 396
imp 397 89
imp 370 398
all 399
all 400
= 8 127
imp 402 89
all 403
imp 404 89
= 59 17
imp 406 89
all 407
imp 408 89
imp 405 409
imp 370 410
all 411
imp 136 89
imp 412 413
imp 414 89
imp 415 89
imp 370 416
imp 417 89
imp 418 89
all 419
imp 420 89
all 421
all 422
s 127
= 7 424
imp 425 89
all 426
imp 427 89
* 424 1
+ 429 5
= 430 17
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
* 278 1
+ 443 5
= 444 142
imp 445 89
all 446
imp 447 89
imp 448 89
imp 282 449
imp 450 89
imp 451 291
all 452
all 453
all 454
all 455
imp 291 89
all 457
imp 458 89
all 459
all 460
all 461
imp 370 212
all 463
* 5 5
* 5 465
s 466
= 58 467
imp 468 89
all 469
imp 470 89
imp 370 471
all 472
* 127 17
* 474 59
* 163 70
= 475 476
all 477
all 478
all 479
all 480
= 257 142
imp 482 89
all 483
imp 484 89
= 8 142
imp 486 89
all 487
imp 488 89
v n5
= 59 490
imp 491 89
all 492
imp 493 89
imp 489 494
imp 370 495
all 496
= 25 127
imp 498 89
all 499
imp 500 89
* 183 490
s 502
* 503 5
* 424 490
s 505
* 506 1
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 249 515
imp 501 516
imp 497 517
imp 485 518
all 519
all 520
all 521
all 522
s 70
* 5 524
+ 525 1
* 17 526
s 527
s 69
* 529 524
= 528 530
all 531
all 532
all 533
imp 219 300
imp 370 535
all 536
= 7 127
imp 538 89
all 539
imp 540 89
* 6 142
s 542
* 543 1
* 424 142
s 545
* 546 17
s 547
= 544 548
imp 549 89
all 550
imp 551 89
imp 541 552
all 553
imp 554 89
all 555
imp 556 89
imp 537 557
imp 366 558
all 559
all 560
s 429
+ 474 5
* 562 563
+ 17 564
* 1 563
+ 566 17
* 567 424
+ 568 5
= 565 569
all 570
all 571
all 572
all 573
= 184 546
imp 575 89
all 576
imp 577 89
* 1 546
+ 579 17
= 490 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
* 546 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 490 5
= 593 580
imp 594 89
all 595
imp 596 89
imp 597 89
imp 578 598
imp 599 89
imp 592 600
imp 587 601
all 602
all 603
all 604
all 605
all 606
= 257 127
imp 608 89
all 609
imp 610 89
= 59 142
imp 612 89
all 613
imp 614 89
imp 405 615
imp 370 616
all 617
= 5 580
imp 619 89
all 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
= 184 490
imp 626 89
all 627
imp 628 89
* 183 292
s 630
= 7 631
imp 632 89
all 633
imp 634 89
v n7
* 1 631
+ 637 5
= 636 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 635 643
imp 644 89
= 127 638
imp 646 89
all 647
imp 648 89
imp 649 89
imp 635 650
imp 651 89
imp 645 652
imp 629 653
all 654
all 655
imp 656 89
imp 625 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 405 662
imp 618 663
imp 611 664
all 665
all 666
all 667
all 668
imp 291 489
all 670
all 671
all 672
all 673
s 142
+ 675 1
s 490
= 676 677
imp 678 89
all 679
imp 680 89
* 675 5
+ 682 127
= 683 490
* 675 1
+ 685 17
= 686 490
imp 687 219
imp 684 688
imp 681 689
all 690
all 691
all 692
all 693
all 694
all 695
= 184 424
imp 697 89
all 698
imp 699 89
+ 429 17
= 701 142
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
= 430 142
imp 709 89
all 710
imp 711 89
imp 712 89
imp 428 713
imp 714 89
imp 715 119
imp 708 716
all 717
all 718
all 719
all 720
imp 291 451
all 722
all 723
all 724
all 725
= 7 546
imp 727 89
all 728
imp 729 89
+ 579 5
= 490 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 738 119
imp 587 739
all 740
all 741
all 742
all 743
all 744
= 143 5
imp 746 89
all 747
imp 748 89
* 183 142
s 750
= 7 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 5
= 127 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
imp 645 764
imp 629 765
all 766
all 767
imp 768 89
all 769
imp 770 89
imp 749 771
imp 412 772
imp 370 773
all 774
all 775
all 776
all 777
+ 424 1
s 682
= 779 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 127
= 17 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
= 184 292
imp 794 89
all 795
imp 796 89
* 183 636
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n8
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
imp 813 291
imp 797 814
all 815
all 816
imp 817 89
imp 793 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
all 826
all 827
all 828
all 829
* 183 804
s 831
= 7 832
imp 833 89
all 834
imp 835 89
v n9
* 1 832
+ 838 5
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 836 844
imp 845 89
imp 846 645
imp 629 847
all 848
all 849
= 184 127
imp 851 89
all 852
imp 853 89
= 490 757
imp 855 89
all 856
imp 857 89
imp 858 89
imp 755 859
imp 860 89
imp 861 645
imp 854 862
imp 850 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
= 59 804
imp 872 89
all 873
imp 874 89
imp 875 302
all 876
imp 877 322
imp 877 89
imp 879 336
imp 880 89
imp 878 881
imp 882 89
imp 291 883
imp 797 884
all 885
all 886
imp 793 89
imp 887 888
imp 889 89
imp 890 89
imp 272 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 615 302
all 900
imp 901 89
s 292
= 184 903
imp 904 89
all 905
imp 906 89
imp 907 884
all 908
all 909
s 675
* 911 5
s 912
= 779 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 127
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 910 927
imp 928 89
imp 929 89
imp 272 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 902 938
imp 899 939
all 940
all 941
all 942
s 424
+ 944 1
= 945 913
imp 946 89
all 947
imp 948 89
+ 918 424
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 910 958
imp 959 89
imp 960 89
imp 272 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 901 969
imp 899 970
all 971
all 972
all 973
imp 899 89
all 975
imp 976 89
all 977
all 978
+ 69 1
= 980 127
imp 981 89
imp 541 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 370 990
all 991
all 992
= 17 0
= 5 0
imp 994 995
= 7 142
imp 997 89
all 998
imp 999 89
+ 474 1
= 1001 142
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 611 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 984 1012
all 1013
all 1014
all 1015
all 1016
imp 995 206
imp 366 987
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
= 1 127
imp 994 1028
+ 379 5
= 1030 142
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 541 1035
imp 1036 89
imp 611 1037
imp 1038 89
imp 1029 1039
imp 1040 89
imp 984 1041
all 1042
all 1043
all 1044
all 1045
= 1 17
imp 995 1047
+ 70 5
= 1049 127
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 249 1054
imp 1055 89
imp 366 1056
imp 1057 89
imp 1048 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
all 1063
all 1064
s 51
= 1066 0
= 1 5
imp 1067 1068
= 257 1066
imp 1070 89
all 1071
imp 1072 89
= 7 1066
imp 1074 89
all 1075
imp 1076 89
* 1066 1
+ 1078 5
= 1079 17
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1069 1088
imp 1089 89
imp 207 301
imp 1090 1091
all 1092
all 1093
+ 1 1
= 5 1095
imp 1096 89
all 1097
imp 1098 89
= 1078 5
imp 1100 89
all 1101
imp 1102 89
imp 1099 1103
imp 1103 1099
imp 1105 89
imp 1104 1106
imp 1107 89
all 1108
imp 231 89
all 1110
imp 1111 89
imp 1112 206
all 1113
= 379 18
imp 1115 89
all 1116
imp 1117 89
= 379 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 383 1123
all 1124
all 1125
all 1126
imp 1118 383
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 163
+ 0 379
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
= 70 5
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
all 1146
all 1147
* 142 5
+ 127 1149
* 142 1
+ 17 1151
= 1150 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
+ 17 1149
+ 127 1151
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1159 1168
all 1169
all 1170
all 1171
= 779 490
imp 1173 89
all 1174
imp 1175 89
* 142 127
+ 1177 17
= 1178 490
imp 1179 89
imp 1176 1180
imp 1181 89
= 7 490
imp 1183 89
all 1184
imp 1185 89
+ 1149 1
= 1187 490
imp 1188 89
imp 1186 1189
imp 1190 89
= 127 5
= 17 1
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1191 1196
imp 1182 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
imp 1041 984
imp 1012 1205
imp 611 1206
all 1207
all 1208
all 1209
all 1210
imp 1041 981
imp 1012 1212
all 1213
all 1214
all 1215
all 1216
+ 142 379
= 1133 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1060 1225
all 1226
all 1227
all 1228
imp 207 123
imp 1145 1230
all 1231
all 1232
+ 17 142
* 490 5
+ 1234 1235
+ 17 127
* 490 1
+ 1237 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 142 1235
+ 127 1238
= 1247 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1246 1255
all 1256
all 1257
all 1258
all 1259
imp 1255 1246
all 1261
all 1262
all 1263
all 1264
imp 1145 1141
all 1266
all 1267
+ 127 17
+ 1269 1151
= 1150 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 1122
imp 1122 1277
imp 1279 89
imp 1278 1280
imp 1281 89
all 1282
all 1283
all 1284
+ 1237 1
= 1286 5
imp 1287 89
all 1288
imp 1289 89
imp 201 1290
imp 1159 1291
all 1292
all 1293
all 1294
+ 5 127
= 184 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 123
imp 1159 1301
all 1302
all 1303
all 1304
imp 541 119
imp 854 1306
imp 1159 1307
all 1308
all 1309
all 1310
+ 127 1235
+ 17 1238
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1247 1313
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1320 1327
imp 1255 1328
all 1329
all 1330
all 1331
all 1332
+ 17 379
= 1133 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
all 1341
all 1342
* 0 5
+ 127 1344
+ 17 48
= 1345 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 119
imp 119 1353
imp 1355 89
imp 1354 1356
imp 1357 89
all 1358
all 1359
= 142 0
= 5 127
imp 1361 1362
= 257 490
imp 1364 89
all 1365
imp 1366 89
+ 1238 17
= 1368 142
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 629 1373
imp 1374 89
imp 1367 1375
imp 1376 89
imp 1363 1377
imp 1378 89
imp 1361 1047
+ 1238 5
= 1381 127
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1186 1386
imp 1387 89
imp 1367 1388
imp 1389 89
imp 1380 1390
imp 1391 89
* 292 5
+ 490 1393
* 292 1
+ 142 1395
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 119
imp 119 1403
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1392 1408
imp 1379 1409
all 1410
all 1411
all 1412
all 1413
all 1414
imp 994 1362
+ 379 17
= 1417 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 854 1422
imp 1423 89
imp 611 1424
imp 1425 89
imp 1416 1426
imp 1427 89
imp 1041 119
imp 1428 1429
all 1430
all 1431
all 1432
all 1433
= 1049 0
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 249 1439
imp 1440 89
imp 366 1441
imp 1442 89
imp 1018 1443
imp 1444 89
imp 1445 206
all 1446
all 1447
= 70 127
imp 1449 89
all 1450
imp 1451 89
imp 206 1452
imp 1452 206
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1060 1457
all 1458
all 1459
all 1460
+ 142 69
+ 127 70
= 1462 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 995 1028
= 1049 142
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 249 1476
imp 1477 89
imp 366 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 1047
all 1483
imp 201 1484
imp 1470 1485
all 1486
all 1487
all 1488
imp 1090 206
all 1490
imp 1099 1491
imp 1491 1099
imp 1493 89
imp 1492 1494
imp 1495 89
all 1496
imp 1099 89
imp 1090 301
all 1499
imp 1498 1500
imp 1500 1498
imp 1502 89
imp 1501 1503
imp 1504 89
all 1505
* 1066 5
+ 1507 51
= 1078 1508
imp 1509 89
all 1510
all 1511
imp 1511 89
imp 1513 89
all 1514
= 1508 1095
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
+ 1078 51
= 5 1522
imp 1523 89
all 1524
imp 1525 89
imp 1498 1526
imp 1526 1498
imp 1528 89
imp 1527 1529
imp 1530 89
all 1531
+ 1066 1
= 1533 5
imp 1534 89
all 1535
imp 1536 89
imp 301 89
imp 1538 1068
imp 409 1539
all 1540
imp 1541 89
imp 1537 1542
imp 1543 89
imp 1544 89
imp 1068 89
imp 1546 89
imp 1538 1547
imp 1548 89
imp 1549 89
imp 409 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1545 1555
imp 1537 1556
all 1557
= 48 5
imp 1559 89
all 1560
imp 1561 89
imp 1562 206
all 1563
imp 995 89
imp 207 1565
imp 1145 1566
all 1567
all 1568
imp 249 89
imp 1537 1570
imp 1571 89
imp 1572 89
imp 409 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1545 1578
imp 1537 1579
all 1580
imp 1145 1122
imp 383 1582
all 1583
all 1584
all 1585
* 0 0
+ 1587 1
= 1588 0
imp 1589 89
all 1590
imp 1591 89
* 51 51
= 257 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
s 465
+ 1601 1
* 6 6
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
all 1607
+ 465 1
= 1609 465
imp 1610 89
all 1611
imp 1612 89
imp 1607 89
imp 1613 1614
imp 1615 89
all 1616
= 1609 17
imp 1618 89
all 1619
imp 1620 89
= 184 1603
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1621 1626
imp 1627 89
= 1609 424
imp 1629 89
all 1630
imp 1631 89
= 945 1603
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1632 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1628 1642
all 1643
all 1644
imp 1628 89
all 1646
imp 1647 89
all 1648
= 5 51
imp 1650 89
imp 202 1545
imp 1651 1652
imp 1145 1653
all 1654
all 1655
= 1533 17
imp 1657 89
all 1658
imp 1659 89
imp 201 1545
imp 1660 1661
imp 1145 1662
all 1663
all 1664
= 676 127
imp 1666 89
all 1667
imp 1668 89
s 161
+ 1670 1
= 1671 163
imp 1672 89
all 1673
imp 1674 89
imp 123 1675
imp 366 1676
imp 1669 1677
all 1678
all 1679
all 1680
all 1681
= 7 465
imp 1683 89
all 1684
imp 1685 89
imp 1537 1686
all 1687
imp 1628 249
imp 1660 1689
all 1690
all 1691
all 1689
imp 1537 1693
all 1694
* 17 17
+ 1696 1
= 1697 127
imp 1698 89
all 1699
imp 1700 89
= 1609 127
imp 1702 89
all 1703
imp 1704 89
= 779 1603
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1705 1710
imp 1711 89
imp 1712 123
imp 1701 1713
all 1714
all 1715
all 1716
all 1713
imp 409 89
imp 1718 1719
imp 1537 1720
all 1721
imp 1722 89
imp 1537 1723
imp 1724 89
imp 1544 1725
imp 1725 1544
imp 1727 89
imp 1726 1728
imp 1729 89
all 1730
imp 300 89
imp 219 1732
imp 1537 1733
all 1734
imp 1538 1047
imp 300 1736
all 1737
imp 1738 89
imp 1660 1739
imp 1740 89
imp 1735 1741
imp 1625 1742
imp 1660 1743
all 1744
all 1745
= 1533 1066
imp 1747 89
all 1748
imp 1749 89
= 59 1066
imp 1751 89
all 1752
imp 1753 89
= 1 1066
imp 1538 1755
imp 1754 1756
all 1757
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1544 1719
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1538 1766
all 1767
imp 1103 89
imp 1526 1769
all 1770
= 17 1522
imp 1772 89
all 1773
imp 1774 89
imp 1145 1775
imp 1526 1776
all 1777
all 1778
imp 1755 89
imp 1780 1526
imp 1544 1781
all 1782
s 1066
+ 1784 1
= 1785 5
imp 1786 89
all 1787
imp 1788 89
s 1784
* 1790 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1526 89
imp 409 1797
imp 1798 89
imp 1799 89
imp 1544 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1796 1805
imp 1789 1806
all 1807
imp 501 216
imp 132 206
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
+ 127 1507
+ 17 1078
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 17 1095
imp 1828 89
all 1829
imp 1830 89
imp 1831 1099
imp 1099 1831
imp 1833 89
imp 1832 1834
imp 1835 89
imp 1827 1836
imp 1836 1827
imp 1838 89
imp 1837 1839
imp 1840 89
all 1841
all 1842
= 1151 5
imp 1844 89
all 1845
imp 1846 89
imp 1255 1847
imp 1847 1255
imp 1849 89
imp 1848 1850
imp 1851 89
imp 120 1852
all 1853
all 1854
all 1855
all 1856
imp 1813 1099
all 1858
imp 1859 1836
imp 1836 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 219 1864
all 1865
all 1866
imp 1797 1099
imp 1099 1797
imp 1869 89
imp 1868 1870
imp 1871 89
all 1872
imp 1775 1526
imp 1526 1775
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1859 1878
imp 1878 1859
imp 1880 89
imp 1879 1881
imp 1882 89
imp 219 1883
all 1884
all 1885
imp 1526 1859
imp 1775 1887
all 1888
all 1889
imp 366 367
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 1099
all 1900
imp 1780 1901
imp 1544 1902
all 1903
= 5 1066
imp 1905 89
imp 1145 1906
imp 1526 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1741 1915
all 1916
all 1917
= 59 636
imp 1919 89
all 1920
imp 1921 89
imp 1922 302
all 1923
imp 1924 322
imp 1924 89
imp 1926 336
imp 1927 89
imp 1925 1928
imp 1929 89
imp 291 1930
imp 276 1931
all 1932
all 1933
= 779 259
imp 1935 89
all 1936
imp 1937 89
+ 264 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 272 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 206
all 1959
all 1960
= 184 636
imp 1962 89
all 1963
imp 1964 89
= 59 837
imp 1966 89
all 1967
imp 1968 89
imp 1969 302
all 1970
imp 1971 322
imp 1971 89
imp 1973 336
imp 1974 89
imp 1972 1975
imp 1976 89
imp 291 1977
imp 1965 1978
all 1979
all 1980
* 677 5
s 1982
= 779 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 272 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 615 301
imp 494 2009
all 2010
imp 2011 209
imp 2011 89
imp 2013 119
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 2008 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 938 2023
all 2024
all 2025
all 2026
= 676 1983
imp 2028 89
all 2029
imp 2030 89
+ 1988 142
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1981 2040
imp 2041 89
imp 2042 89
imp 272 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2008 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
s 636
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 677
* 2066 5
s 2067
= 779 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 272 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1068
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 409 301
imp 300 2106
all 2107
imp 615 2106
all 2109
imp 2108 2110
imp 383 2111
all 2112
all 2113
all 2114
imp 409 302
all 2116
imp 2108 2117
all 2118
all 2119
imp 409 409
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 300 409
imp 615 2131
all 2132
imp 2133 89
imp 409 2134
imp 2135 89
imp 2136 89
imp 300 2137
imp 2138 89
imp 615 409
imp 300 2140
all 2141
imp 2142 89
imp 300 2143
imp 2144 89
imp 2145 89
imp 409 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1151 127
imp 2153 89
all 2154
imp 2155 89
imp 1159 1320
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 494 409
imp 615 2163
all 2164
imp 2165 89
imp 615 2166
imp 2167 89
imp 2168 89
imp 300 2169
imp 2170 89
imp 300 2163
all 2172
imp 2173 89
imp 615 2174
imp 2175 89
imp 2176 89
imp 409 2177
imp 2178 89
imp 2171 2179
imp 1255 2180
all 2181
all 2182
all 2183
all 2184
= 127 0
= 5 17
imp 2186 2187
= 184 142
imp 2189 89
all 2190
imp 2191 89
+ 1151 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 485 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 494 2140
all 2205
imp 2206 89
imp 300 2207
imp 2208 89
imp 2209 89
imp 615 2210
imp 2211 89
imp 2179 2212
imp 2204 2213
all 2214
all 2215
all 2216
all 2217
imp 2139 89
all 2219
imp 2220 89
imp 501 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 474 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1145 2232
all 2233
all 2234
all 2235
imp 994 89
imp 2232 1145
imp 2237 2238
all 2239
all 2240
all 2241
= 379 490
imp 2243 89
all 2244
imp 2245 89
= 379 142
imp 2247 89
all 2248
imp 2249 89
imp 494 615
imp 296 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 490
= 59 2260
imp 2261 89
all 2262
imp 2263 89
* 17 142
= 59 2265
imp 2266 89
all 2267
imp 2268 89
* 17 127
= 59 2270
imp 2271 89
all 2272
imp 2273 89
imp 2269 2274
imp 2264 2275
imp 2259 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 119 1145
all 2283
all 2284
= 55 17
imp 2286 89
all 2287
imp 2288 89
= 59 51
imp 2290 89
all 2291
imp 2292 89
imp 409 2293
imp 300 2294
all 2295
imp 2296 89
imp 97 2297
imp 2298 89
imp 2299 89
imp 2289 2300
imp 2301 89
imp 2108 2302
all 2303
all 2304
= 59 474
imp 2306 89
all 2307
imp 2308 89
imp 2309 300
imp 300 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 409 2009
all 2319
imp 2309 409
imp 409 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1177
imp 2330 89
all 2331
imp 2332 89
imp 2333 2106
all 2334
imp 2108 89
imp 2110 2336
imp 2337 89
imp 2335 2338
imp 2338 2335
imp 2340 89
imp 2339 2341
imp 2342 89
all 2343
all 2344
all 2345
= 1533 127
imp 2347 89
all 2348
imp 2349 89
imp 1538 1028
imp 615 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 383 89
* 837 636
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 837
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 302
all 2369
imp 2370 322
imp 2370 89
imp 2372 336
imp 2373 89
imp 2371 2374
imp 2375 89
imp 291 2376
imp 2362 2377
all 2378
all 2379
* 636 490
s 2381
* 2382 5
s 2383
= 676 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 142
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 272 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2362 1978
all 2410
all 2411
+ 142 127
s 2413
+ 2414 1
= 2415 2384
imp 2416 89
all 2417
imp 2418 89
+ 2389 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 272 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2008 2439
imp 2409 2440
all 2441
all 2442
s 2358
= 184 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 2377
all 2449
all 2450
s 2382
* 2452 5
s 2453
= 676 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2451 2468
imp 2469 89
imp 2470 89
imp 272 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2448 1978
all 2480
all 2481
= 2415 2454
imp 2483 89
all 2484
imp 2485 89
+ 2459 2413
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2482 2495
imp 2496 89
imp 2497 89
imp 272 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2093 2506
imp 2479 2507
all 2508
all 2509
imp 2443 2510
imp 2357 2511
imp 2356 2512
all 2513
all 2514
all 2515
imp 494 302
all 2517
= 184 804
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 302
all 2529
imp 2530 322
imp 2530 89
imp 2532 336
imp 2533 89
imp 2531 2534
imp 2535 89
imp 291 2536
imp 2522 2537
all 2538
all 2539
* 903 5
s 2541
= 676 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 272 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 59 2363
imp 2568 89
all 2569
imp 2570 89
imp 2571 302
all 2572
imp 2573 322
imp 2573 89
imp 2575 336
imp 2576 89
imp 2574 2577
imp 2578 89
imp 291 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 272 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2522 2580
all 2595
all 2596
= 2415 2542
imp 2598 89
all 2599
imp 2600 89
+ 2547 2413
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 272 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2594 2621
imp 2567 2622
all 2623
all 2624
s 804
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 903
* 2634 5
s 2635
= 676 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 142
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 272 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2630 2580
all 2662
all 2663
= 2415 2636
imp 2665 89
all 2666
imp 2667 89
+ 2641 2413
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2679 89
imp 272 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2594 2688
imp 2661 2689
all 2690
all 2691
imp 2625 2692
imp 2518 2693
all 2694
all 2695
all 2696
all 2697
* 2363 804
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 804 292
+ 2708 677
s 2709
* 2710 5
s 2711
= 676 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 142
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2707 2726
imp 2727 89
imp 2728 89
imp 272 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 779 2636
imp 2738 89
all 2739
imp 2740 89
+ 2641 127
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2664 2750
imp 2751 89
imp 2752 89
imp 272 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2704 2580
all 2762
all 2763
= 2415 2712
imp 2765 89
all 2766
imp 2767 89
+ 2717 2413
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 272 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2761 2788
imp 2737 2789
all 2790
all 2791
imp 1000 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1145 89
all 2443
imp 2801 2802
imp 1741 2803
all 2804
all 2805
imp 1122 1118
imp 383 2807
all 2808
all 2809
all 2810
= 59 1269
imp 2812 89
all 2813
imp 2814 89
imp 2815 301
imp 300 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 797 1931
all 2826
all 2827
imp 2828 888
imp 2829 89
imp 2830 89
imp 272 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 797 1978
all 2840
all 2841
imp 2842 888
imp 2843 89
imp 2844 89
imp 272 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 804 292
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 490 127
s 2862
+ 2863 1
+ 292 142
s 2865
* 2866 5
s 2867
= 2864 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2862
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2861 2882
imp 2883 89
imp 2884 89
imp 272 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2853 2893
all 2894
all 2895
imp 2839 2896
all 2897
all 2898
* 490 636
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 884
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 490
s 2911
* 2912 5
s 2913
= 2910 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2908
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2930 89
imp 272 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
all 2939
imp 2839 2940
all 2941
all 2942
= 1533 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1538 2948
imp 494 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 884
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 272 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 804 636
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 837 804
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 302
all 2980
imp 2981 322
imp 2981 89
imp 2983 336
imp 2984 89
imp 2982 2985
imp 2986 89
imp 291 2987
imp 2974 2988
all 2989
all 2990
* 292 490
s 2992
* 2993 5
s 2994
= 779 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 127
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2991 3009
imp 3010 89
imp 3011 89
imp 272 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 13 163
imp 3020 3021
imp 2969 3022
imp 2955 3023
imp 2954 3024
all 3025
all 3026
all 3027
all 3028
= 208 127
= 2910 2995
imp 3031 89
all 3032
imp 3033 89
+ 3000 2908
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2991 3043
imp 3044 89
imp 3045 89
imp 272 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 3054
imp 2969 3055
imp 2955 3056
imp 2954 3057
all 3058
all 3059
all 3060
all 3061
imp 797 2988
all 3063
all 3064
imp 3065 888
imp 3066 89
imp 3067 89
imp 272 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 899 3076
all 3077
all 3078
imp 1145 3079
all 3080
all 3081
imp 102 302
all 3083
imp 3084 322
imp 3084 89
imp 3086 336
imp 3087 89
imp 3085 3088
imp 3089 89
imp 291 3090
imp 276 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 272 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1145
imp 2969 3108
all 3109
all 3110
all 3111
all 3112
imp 2522 1978
all 3114
all 3115
imp 3116 2556
imp 3117 89
imp 3118 89
imp 272 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2958 1997
imp 3128 89
imp 3129 89
imp 272 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1145
imp 3127 3139
all 3140
all 3141
imp 1145 3142
all 3143
all 3144
imp 409 119
imp 1145 3146
all 3147
all 3148
imp 2293 301
all 3150
imp 2293 89
imp 1544 3152
all 3153
imp 2293 2106
all 3155
imp 89 89
imp 3156 3157
imp 3157 3156
imp 3159 89
imp 3158 3160
imp 3161 89
all 3162
imp 409 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 1099
all 3172
imp 1789 3173
all 3174
= 0 1522
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 1066
imp 3181 89
all 3182
imp 3183 89
imp 1754 302
all 3185
imp 3186 322
imp 3186 89
imp 3188 336
imp 3189 89
imp 3187 3190
imp 3191 89
imp 291 3192
imp 3184 3193
all 3194
all 3195
* 1784 5
s 3197
= 779 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3196 3212
imp 3213 89
imp 3214 89
imp 272 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 301
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 302
all 3230
imp 3231 322
imp 3231 89
imp 3233 336
imp 3234 89
imp 3232 3235
imp 3236 89
imp 291 3237
imp 3229 3238
all 3239
all 3240
s 1507
= 779 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3241 3256
imp 3257 89
imp 3258 89
imp 272 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 301
all 3268
imp 1651 1905
imp 2839 301
imp 3270 3271
all 3272
all 3273
imp 2839 1526
all 3275
imp 3276 1756
imp 1756 3276
imp 3278 89
imp 3277 3279
imp 3280 89
all 3281
all 3271
imp 3283 1756
imp 1756 3283
imp 3285 89
imp 3284 3286
imp 3287 89
all 3288
imp 3283 3276
imp 3276 3283
hyp
spec 3288 1 3292
mp 3285 3292 3292
intro 3294
intro 3295
mp 3287 3293 3296
intro 3297
dne 3298
spec 3281 1 3292
mp 3277 3292 3292
intro 3301
intro 3302
mp 3280 3300 3303
intro 3304
dne 3305
mp 3276 3306 3292
mp 1756 3299 3307
intro 3308
mp 3291 3292 3309
imp 3138 301
spec 3311 1 3292
mp 2839 3312 3292
refl 1
law 3314
subst 1068 1 51 3313 3315
* 1066 0
+ 3317 51
= 51 3318
= 51 1522
imp 3320 89
spec 3321 0 3292
= 1 3318
= 3318 1
+ 0 51
spec 3 51 3292
+ 1 51
= 3318 3327
= 3317 1
+ 51 51
* 3330 0
mul0 3330
law 3332
* 1 0
= 3317 3334
= 1 3330
= 3330 1
+ 51 0
s 3338
= 3339 208
add0 51
law 3341
refl 3339
law 3343
subst 3340 3338 51 3342 3344
addS 51 0
law 3346
subst 3337 3339 1066 3345 3347
refl 3330
law 3349
subst 3336 3330 1066 3348 3350
refl 3317
law 3352
subst 3335 1066 3330 3351 3353
subst 3329 3331 0 3333 3354
refl 3318
law 3356
subst 3328 3317 0 3355 3357
subst 3324 3325 51 3326 3358
subst 3323 3318 51 3359 3357
mp 3319 3322 3360
intro 3361
subst 1526 51 1 3316 3362
intro 3363
gen 3364
intro 3365
mp 3290 3310 3366
intro 3367
gen 3368
intro 3369
mp 3276 3306 3365
intro 3371
mp 3284 3292 3372
= 17 51
imp 3374 89
= 17 1066
imp 3375 3376
imp 3377 3311
spec 3273 5 3292
spec 3378 1 3379
mp 3270 3380 3292
mp 2839 3381 3292
intro 3382
gen 3383
intro 3384
mp 3285 3373 3385
intro 3386
gen 3387
mp 3289 3370 3388
intro 3389
= 8 1066
imp 3391 89
all 3392
imp 3393 89
spec 229 1 3292
spec 228 1066 3395
imp 1789 89
imp 3397 3394
spec 255 1066 3292
spec 3398 1 3399
imp 2839 89
all 3401
spec 978 1 3292
spec 977 1 3403
spec 1531 1 3292
mp 1528 3292 3292
intro 3406
intro 3407
mp 1530 3405 3408
intro 3409
dne 3410
imp 3138 1526
spec 3412 1 3292
mp 2839 3413 3292
mp 1526 3411 3414
imp 3138 1099
= 1785 17
imp 3417 89
all 3418
imp 3419 89
spec 3174 5 3292
mp 3420 3421 3292
spec 3416 1 3422
mp 2839 3423 3292
mp 1099 3415 3424
mp 89 3292 3425
intro 3426
gen 3427
mp 3402 3404 3428
intro 3429
dne 3430
intro 3431
mp 3397 3400 3432
mp 3394 3396 3433
= 51 1
imp 3435 89
imp 3436 1537
imp 370 3437
spec 225 51 3292
spec 3438 1 3439
= 0 1
imp 3441 89
imp 3442 370
imp 112 3443
spec 225 0 3292
spec 3444 1 3445
spec 112 1 3292
mp 112 3446 3447
imp 629 341
all 3449
all 3450
* 424 5
s 3452
= 257 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 0
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
imp 3451 3467
imp 3468 89
imp 3469 89
imp 272 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
spec 3275 0 3292
subst 1068 1 0 3292 3315
spec 356 0 3292
subst 3478 0 1 3480 3481
mp 3478 3479 3482
mp 3179 3292 3483
intro 3484
refl 0
law 3486
subst 206 0 1 3292 3487
mp 206 3485 3488
intro 3489
mp 3442 3448 3490
mp 370 3440 3491
refl 51
law 3493
subst 301 51 1 3292 3494
mp 301 3292 3495
intro 3496
mp 3436 3492 3497
mp 1537 3434 3498
intro 3499
intro 3500
mp 3277 3292 3501
subst 1068 1 51 3382 3315
subst 1526 51 1 3503 3362
intro 3504
gen 3505
intro 3506
mp 3278 3502 3507
intro 3508
gen 3509
mp 3282 3390 3510
intro 3511
spec 3224 1 3292
= 676 3453
imp 3514 89
all 3515
imp 3516 89
+ 3458 142
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 3451 3526
imp 3527 89
imp 3528 89
imp 272 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
mp 1651 3292 3292
subst 3537 5 1066 3538 3292
mp 3223 3513 3539
mp 301 3292 3540
intro 3541
spec 3268 1 3292
subst 3537 5 51 3292 3292
mp 3267 3543 3544
mp 301 3292 3545
intro 3546
mp 1651 3542 3547
intro 3548
dne 3549
intro 3550
intro 3551
gen 3552
gen 3553
mp 3274 3512 3554
intro 3555
= 1533 3242
imp 3557 89
all 3558
imp 3559 89
+ 3247 51
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 89
imp 3241 3569
imp 3570 89
imp 3571 89
imp 272 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 676 3242
imp 3581 89
all 3582
imp 3583 89
+ 3247 142
= 17 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 89
imp 3241 3593
imp 3594 89
imp 3595 89
imp 272 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3267 119
imp 3604 3605
all 3606
imp 1965 3238
all 3608
all 3609
imp 3610 2040
imp 3611 89
imp 3612 89
imp 272 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3610 1997
imp 3622 89
imp 3623 89
imp 272 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 119
imp 3621 3633
all 3634
all 3635
spec 2056 51 3292
spec 3636 51 3637
spec 3607 1 3638
spec 3606 51 3639
mp 3267 3640 3292
imp 102 301
imp 2293 3642
all 3643
imp 276 3238
all 3645
all 3646
imp 3647 345
imp 3648 89
imp 3649 89
imp 272 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3647 1947
imp 3659 89
imp 3660 89
imp 272 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
= 945 3242
imp 3670 89
all 3671
imp 3672 89
+ 3247 424
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 3241 3682
imp 3683 89
imp 3684 89
imp 272 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3644 3693
imp 3669 3694
imp 797 3238
all 3696
all 3697
imp 3698 888
imp 3699 89
imp 3700 89
imp 272 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 907 3238
all 3710
all 3711
imp 3712 958
imp 3713 89
imp 3714 89
imp 272 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3231 3723
imp 3709 3724
all 3725
spec 973 51 3292
spec 3726 0 3727
spec 3695 0 3728
spec 356 51 3292
mp 3658 3729 3730
imp 3644 3157
imp 3157 3644
imp 3733 89
imp 3732 3734
spec 3162 0 3292
mp 3733 3292 3292
intro 3737
intro 3738
mp 3735 3736 3739
intro 3740
dne 3741
intro 3292
mp 3157 3742 3743
mp 3644 3731 3744
mp 3580 3641 3745
intro 3746
gen 3747
mp 3269 3556 3748
intro 3749
= 1533 3198
imp 3751 89
all 3752
imp 3753 89
+ 3203 51
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 3196 3763
imp 3764 89
imp 3765 89
imp 272 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 676 3198
imp 3775 89
all 3776
imp 3777 89
+ 3203 142
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3196 3787
imp 3788 89
imp 3789 89
imp 272 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3223 119
imp 3798 3799
all 3800
imp 1965 3193
all 3802
all 3803
imp 3804 2040
imp 3805 89
imp 3806 89
imp 272 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3804 1997
imp 3816 89
imp 3817 89
imp 272 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 119
imp 3815 3827
all 3828
all 3829
spec 2056 1066 3292
spec 3830 1066 3831
spec 3801 1 3832
spec 3800 51 3833
mp 3223 3834 3292
imp 1754 3150
all 3836
imp 3229 3193
all 3838
all 3839
= 257 3242
imp 3841 89
all 3842
imp 3843 89
+ 3247 0
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
imp 3852 89
imp 3840 3853
imp 3854 89
imp 3855 89
imp 272 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3840 3256
imp 3865 89
imp 3866 89
imp 272 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
= 945 3198
imp 3876 89
all 3877
imp 3878 89
+ 3203 424
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3879 3885
imp 3886 89
imp 3887 89
imp 3196 3888
imp 3889 89
imp 3890 89
imp 272 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3837 3899
imp 3875 3900
imp 797 3193
all 3902
all 3903
imp 3904 888
imp 3905 89
imp 3906 89
imp 272 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 907 3193
all 3916
all 3917
imp 3918 958
imp 3919 89
imp 3920 89
imp 272 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3186 3929
imp 3915 3930
all 3931
spec 973 1066 3292
spec 3932 51 3933
spec 3901 0 3934
imp 1754 3642
all 3936
imp 3937 89
imp 276 3193
all 3939
all 3940
imp 3941 345
imp 3942 89
imp 3943 89
imp 272 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3941 1947
imp 3953 89
imp 3954 89
imp 272 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3938 3875
imp 3963 3964
imp 3918 927
imp 3966 89
imp 3967 89
imp 272 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3188 3976
imp 3915 3977
all 3978
spec 942 1066 3292
spec 3979 0 3980
spec 3965 0 3981
spec 356 1066 3292
mp 3952 3982 3983
= 1066 51
= 51 1066
imp 1537 3436
spec 204 51 3292
spec 3987 1066 3988
spec 107 1066 3292
mp 1750 3989 3990
refl 1066
law 3992
subst 1755 1066 51 3292 3993
mp 3986 3991 3994
intro 3995
= 1078 0
imp 3997 89
all 3998
imp 3999 89
= 1078 1066
imp 4001 89
all 4002
imp 4003 89
spec 3936 1066 3292
spec 92 1066 3292
mp 4004 4005 4006
spec 102 1066 3292
mp 4000 4007 4008
mp 3985 3996 4009
intro 4010
mp 3938 3984 4011
mp 3864 3935 4012
imp 3837 3157
imp 3157 3837
imp 4015 89
imp 4014 4016
spec 3170 1066 3292
mp 4015 3292 3292
intro 4019
intro 4020
mp 4017 4018 4021
intro 4022
dne 4023
mp 3157 4024 3743
mp 3837 4013 4025
mp 3774 3835 4026
intro 4027
gen 4028
mp 3225 3750 4029
intro 4030
= 0 1095
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4036 3179
imp 3179 4036
imp 4038 89
imp 4037 4039
spec 1531 0 3292
mp 4038 3292 3292
intro 4042
intro 4043
mp 4040 4041 4044
intro 4045
dne 4046
mp 3179 4047 3292
+ 0 0
= 0 4049
spec 4033 0 3292
= 1 4049
add0 0
law 4053
refl 4049
law 4055
subst 4052 4049 0 4054 4056
mp 4050 4051 4057
intro 4058
mp 4035 4048 4059
intro 4060
mp 3180 4031 4061
intro 4062
= 1791 17
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 300 1797
imp 4069 89
imp 4070 89
imp 1544 4071
imp 4072 89
imp 4073 89
all 4074
spec 1807 5 3292
mp 3420 4076 3292
mp 4068 4077 3292
imp 1899 89
all 4079
spec 1817 1 3292
spec 1816 51 4081
= 127 1095
imp 4083 89
all 4084
imp 4085 89
= 1078 127
imp 4087 89
all 4088
imp 4089 89
imp 4086 4090
imp 4090 4086
imp 4092 89
imp 4091 4093
spec 1108 17 3292
mp 4092 3292 3292
intro 4096
intro 4097
mp 4094 4095 4098
intro 4099
dne 4100
= 1078 17
imp 4102 89
all 4103
imp 4104 89
imp 1145 1103
imp 4105 4106
all 4107
spec 1585 1066 3292
spec 4108 1 4109
spec 4107 17 4110
spec 1108 1 3292
mp 1104 3292 3292
intro 4113
intro 4114
mp 1107 4112 4115
intro 4116
dne 4117
imp 611 363
= 128 51
imp 4120 89
all 4121
imp 4122 89
imp 4123 206
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 1099
spec 1903 5 3292
mp 1741 4129 3292
= 70 17
imp 4131 89
all 4132
imp 4133 89
imp 3376 89
imp 1122 4135
imp 1526 4136
spec 1909 5 3292
spec 4137 5 4138
mp 1775 4139 3292
spec 92 5 3292
mp 4134 4140 4141
mp 1906 4130 4142
spec 4128 1 4143
mp 1899 4144 3292
mp 1099 4118 4145
mp 1103 4111 4146
+ 677 1
= 4148 2542
imp 4149 89
all 4150
imp 4151 89
+ 2547 490
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 89
imp 3116 4161
imp 4162 89
imp 4163 89
imp 272 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
= 184 837
imp 4173 89
all 4174
imp 4175 89
imp 4176 2580
all 4177
all 4178
* 2058 5
s 4180
= 779 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 127
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 89
imp 4179 4195
imp 4196 89
imp 4197 89
imp 272 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 1145
imp 2969 4207
= 184 2363
imp 4209 89
all 4210
imp 4211 89
= 59 2523
imp 4213 89
all 4214
imp 4215 89
imp 4216 302
all 4217
imp 4218 322
imp 4218 89
imp 4220 336
imp 4221 89
imp 4219 4222
imp 4223 89
imp 291 4224
imp 4212 4225
all 4226
all 4227
* 2626 5
s 4229
= 779 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 127
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4228 4244
imp 4245 89
imp 4246 89
imp 272 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 1145
imp 3127 4256
all 4257
= 70 142
imp 4259 89
all 4260
imp 4261 89
= 676 4181
imp 4263 89
all 4264
imp 4265 89
+ 4186 142
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4266 4272
imp 4273 89
imp 4274 89
imp 4179 4275
imp 4276 89
imp 4277 89
imp 272 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 3139
all 4287
all 4288
imp 1122 4289
spec 3144 5 3292
spec 4290 127 4291
mp 4262 4292 3292
spec 4258 1 4293
spec 4208 17 4294
* 5 51
spec 53 5 3292
* 636 51
= 184 4298
imp 4299 89
all 4300
imp 4301 89
* 804 51
= 59 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 302
all 4308
imp 4309 322
imp 4309 89
imp 4311 336
imp 4312 89
imp 4310 4313
imp 4314 89
imp 291 4315
imp 4302 4316
all 4317
all 4318
* 490 51
s 4320
* 4321 5
s 4322
= 779 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 127
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
imp 4319 4337
imp 4338 89
imp 4339 89
imp 272 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
spec 53 1 3292
= 208 5
= 70 51
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
= 379 51
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
= 208 17
* 127 51
s 4362
+ 4363 1
= 4364 4323
imp 4365 89
all 4366
imp 4367 89
+ 4328 4362
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 4319 4377
imp 4378 89
imp 4379 89
imp 272 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4361 4388
imp 3580 4389
imp 4360 4390
imp 2356 4391
= 1151 51
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
= 184 4303
imp 4398 89
all 4399
imp 4400 89
* 837 51
= 59 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 302
all 4407
imp 4408 322
imp 4408 89
imp 4410 336
imp 4411 89
imp 4409 4412
imp 4413 89
imp 291 4414
imp 4401 4415
all 4416
all 4417
* 292 51
s 4419
* 4420 5
s 4421
= 2910 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 2908
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4418 4436
imp 4437 89
imp 4438 89
imp 272 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 3030 4447
imp 3604 4448
imp 4397 4449
imp 2954 4450
all 4451
= 1533 490
imp 4453 89
all 4454
imp 4455 89
= 1 490
imp 1538 4457
imp 296 4458
all 4459
imp 4460 89
imp 4456 4461
imp 4462 89
= 1238 127
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
= 208 142
= 59 2699
imp 4470 89
all 4471
imp 4472 89
imp 4473 302
all 4474
imp 4475 322
imp 4475 89
imp 4477 336
imp 4478 89
imp 4476 4479
imp 4480 89
imp 291 4481
imp 2362 4482
all 4483
all 4484
= 2910 2384
imp 4486 89
all 4487
imp 4488 89
+ 2389 2908
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 89
imp 4485 4498
imp 4499 89
imp 4500 89
imp 272 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4469 4509
imp 2969 4510
imp 4468 4511
imp 4463 4512
all 4513
all 4514
spec 3061 5 3292
spec 4515 51 4516
spec 4452 51 4517
spec 4392 1 4518
mp 1741 4519 3292
spec 3153 5 3292
mp 1741 4521 3292
mp 4355 4520 4522
mp 3580 4523 3745
= 6 1
mp 1891 3292 3292
intro 4526
intro 4527
mp 1898 3292 4528
intro 4529
dne 4530
imp 1537 370
imp 1073 4532
imp 123 370
imp 366 4534
all 4535
spec 140 51 3292
spec 4536 1066 4537
spec 4533 5 4538
spec 117 51 3292
mp 1073 4539 4540
mp 1660 3292 3292
intro 4542
intro 4543
mp 1740 3292 4544
intro 4545
dne 4546
mp 1660 4541 4547
mp 366 4531 4548
spec 15 1 3292
spec 14 51 4550
+ 5 51
= 1 4552
= 4552 1
+ 1 0
s 4555
+ 5 0
s 4557
= 4558 208
add0 1
law 4560
refl 4556
law 4562
subst 4559 4555 1 4561 4563
addS 1 0
law 4565
subst 4554 4556 208 4564 4566
refl 3327
law 4568
subst 4553 3327 208 4567 4569
subst 4525 3327 257 4551 4570
subst 4525 257 5 4549 4571
mp 4350 4524 4572
subst 4348 52 1 4349 4573
subst 3537 4296 5 4297 4574
mp 2839 4295 4575
mp 4172 4576 3292
mp 300 4147 4577
mp 4090 4101 4578
mp 4086 3292 4579
intro 4580
gen 4581
mp 4080 4082 4582
intro 4583
dne 4584
intro 4585
mp 1526 3292 3292
intro 4587
intro 4588
mp 4069 3292 4589
intro 4590
dne 4591
mp 1526 4586 4592
intro 4593
mp 300 3292 3292
intro 4595
intro 4596
mp 4069 3292 4597
intro 4598
dne 4599
mp 300 4594 4600
intro 4601
mp 4070 3292 3292
intro 4603
intro 4604
mp 4072 3292 4605
intro 4606
dne 4607
mp 4070 4602 4608
intro 4609
mp 1544 3292 3292
intro 4611
intro 4612
mp 4072 3292 4613
intro 4614
dne 4615
mp 1544 4610 4616
intro 4617
mp 4073 4618 3292
mp 1831 3292 4619
intro 4620
gen 4621
mp 4075 4078 4622
intro 4623
dne 4624
mp 1099 3292 4625
intro 4626
mp 1105 3292 3292
intro 4628
intro 4629
mp 1107 4112 4630
intro 4631
dne 4632
= 184 1790
imp 4634 89
all 4635
imp 4636 89
= 59 1790
imp 4638 89
all 4639
imp 4640 89
imp 4641 302
all 4642
imp 4643 322
imp 4643 89
imp 4645 336
imp 4646 89
imp 4644 4647
imp 4648 89
imp 291 4649
imp 4637 4650
all 4651
all 4652
s 1790
* 4654 5
s 4655
= 1785 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 1066
= 17 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 4669 89
imp 4653 4670
imp 4671 89
imp 4672 89
imp 272 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 3138 1103
imp 4681 4682
= 676 4656
imp 4684 89
all 4685
imp 4686 89
+ 4661 142
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 4653 4696
imp 4697 89
imp 4698 89
imp 272 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
= 779 2542
imp 4708 89
all 4709
imp 4710 89
+ 2547 127
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 89
imp 3116 4720
imp 4721 89
imp 4722 89
imp 272 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 1145
imp 4707 4732
all 4733
imp 4707 3139
all 4735
all 4736
imp 1795 4737
spec 3144 1790 3292
spec 4738 5 4739
mp 4067 4740 3292
spec 4734 1066 4741
spec 4683 1 4742
= 1785 3453
imp 4744 89
all 4745
imp 4746 89
+ 3458 1066
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4755 89
imp 3451 4756
imp 4757 89
imp 4758 89
imp 272 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
* 1066 1066
= 4768 1
+ 51 3330
+ 51 4770
= 1 1790
= 1790 1
+ 4770 51
= 4774 1
+ 3330 51
+ 51 4776
= 4777 257
+ 3330 1
+ 51 257
= 4779 4780
+ 51 5
+ 4782 1
+ 51 8
= 4783 4784
all 4785
spec 23 51 3292
spec 4786 51 4787
spec 4781 51 4788
refl 4777
law 4790
subst 4778 4776 4770 4789 4791
+ 4770 1
+ 51 4779
= 4793 4794
spec 4786 3330 4787
spec 4795 51 4796
subst 4775 4777 4771 4792 4797
s 4770
= 1 4774
+ 4770 0
s 4801
= 4802 208
add0 4770
law 4804
refl 4802
law 4806
subst 4803 4801 4770 4805 4807
addS 4770 0
law 4809
subst 4775 4802 4799 4808 4810
refl 4774
law 4812
subst 4800 4774 4799 4811 4813
= 1790 208
= 1784 1
s 3330
= 1 4776
= 4776 1
+ 3330 0
s 4820
= 4821 208
add0 3330
law 4823
refl 4821
law 4825
subst 4822 4820 3330 4824 4826
addS 3330 0
law 4828
subst 4819 4821 4817 4827 4829
refl 4776
law 4831
subst 4818 4776 4817 4830 4832
= 1784 208
refl 1784
law 4835
subst 4834 1066 3330 3351 4836
subst 4816 4817 4776 4833 4837
subst 4816 4776 4770 4789 4838
refl 1790
law 4840
subst 4815 1784 4770 4839 4841
subst 4773 4799 4774 4814 4842
subst 4773 4774 4771 4798 4843
subst 4772 1790 4771 4844 4841
* 3330 3330
= 4846 1
+ 3330 3330
spec 4781 3330 4788
* 51 3330
+ 4850 4850
= 4851 1
+ 3330 4850
= 4853 4779
= 4850 1
+ 1593 1593
= 4856 1
+ 51 1593
= 4858 257
spec 56 51 3292
refl 4858
law 4861
subst 4859 1593 51 4860 4862
+ 1 1593
= 4856 4864
refl 4856
law 4866
subst 4865 1593 51 4860 4867
subst 4857 4858 3330 4863 4868
* 51 257
+ 1593 55
= 4870 4871
* 51 8
+ 258 55
= 4873 4874
all 4875
spec 74 51 3292
spec 4876 51 4877
spec 4872 51 4878
subst 4855 4856 3330 4869 4879
refl 4853
law 4881
subst 4854 4850 3330 4880 4882
+ 1 4850
= 4851 4884
refl 4851
law 4886
subst 4885 4850 3330 4880 4887
subst 4852 4853 4848 4883 4888
* 3330 1
+ 55 55
= 4890 4891
* 4782 1
+ 55 59
= 4893 4894
all 4895
spec 80 51 3292
spec 4896 51 4897
spec 4892 3330 4898
subst 4847 4851 4848 4889 4899
subst 4847 4848 4771 4849 4900
* 3330 1066
= 4902 4890
refl 4902
law 4904
subst 4903 1066 3330 3351 4905
* 1 1066
= 4768 4907
refl 4768
law 4909
subst 4908 1066 3330 3351 4910
subst 4769 4902 4846 4906 4911
subst 4769 4846 4771 4901 4912
subst 4769 4771 1790 4845 4913
= 184 4768
imp 4915 89
all 4916
imp 4917 89
= 59 4768
imp 4919 89
all 4920
imp 4921 89
imp 4922 302
all 4923
imp 4924 322
imp 4924 89
imp 4926 336
imp 4927 89
imp 4925 4928
imp 4929 89
imp 291 4930
imp 4918 4931
all 4932
all 4933
s 4768
* 4935 5
s 4936
= 779 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 127
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
imp 4950 89
imp 4934 4951
imp 4952 89
imp 4953 89
imp 272 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
* 1066 51
= 4963 1
subst 1755 1066 3330 3351 3993
* 3330 51
= 4966 1
spec 4892 51 4898
subst 4967 4856 3330 4869 4968
= 4963 52
refl 4963
law 4971
subst 4970 1066 3330 3351 4972
subst 4964 4966 3330 4969 4973
subst 4964 3330 1066 4965 4974
imp 4918 3193
all 4976
all 4977
s 4963
+ 4979 1
= 4980 4937
imp 4981 89
all 4982
imp 4983 89
+ 4942 4963
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 4978 4993
imp 4994 89
imp 4995 89
imp 272 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4978 4951
imp 5005 89
imp 5006 89
imp 272 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 4962
imp 797 4931
all 5017
all 5018
imp 5019 888
imp 5020 89
imp 5021 89
imp 272 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 3915 5030
all 5031
* 1066 804
= 59 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 302
all 5038
imp 5039 322
imp 5039 89
imp 5041 336
imp 5042 89
imp 5040 5043
imp 5044 89
imp 291 5045
imp 797 5046
all 5047
all 5048
imp 5049 888
imp 5050 89
imp 5051 89
imp 272 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 899 5060
all 5061
all 5062
imp 1103 5063
spec 3081 1066 3292
spec 5064 1066 5065
mp 4004 5066 4006
spec 5032 4768 5067
spec 5016 4963 5068
* 490 1066
= 184 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 3193
all 5075
all 5076
* 127 1066
s 5078
* 5079 5
s 5080
= 4364 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 4362
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
imp 5094 89
imp 5077 5095
imp 5096 89
imp 5097 89
imp 272 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
= 2910 5081
imp 5107 89
all 5108
imp 5109 89
+ 5086 2908
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 5077 5119
imp 5120 89
imp 5121 89
imp 272 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
all 5130
imp 3223 5131
spec 2942 1066 3292
spec 5132 51 5133
mp 3774 5134 4026
spec 5106 1066 5135
mp 5004 5069 5136
subst 4962 4963 1066 4975 5137
subst 4767 4768 1790 4914 5138
mp 4681 4743 5139
mp 2839 5140 3292
mp 1103 4633 5141
mp 1099 3292 5142
intro 5143
mp 4068 4627 5144
intro 5145
dne 5146
intro 5147
gen 5148
intro 5149
gen 5150
mp 3175 4063 5151
intro 5152
intro 3743
mp 3166 3292 5154
spec 3150 1 3292
mp 2293 5156 3292
intro 5157
intro 5158
gen 5159
intro 5160
mp 3167 5155 5161
intro 5162
gen 5163
mp 3171 5153 5164
intro 5165
mp 3158 3292 5154
mp 3159 5167 5161
intro 5168
gen 5169
mp 3163 5166 5170
intro 5171
spec 3987 1 3988
mp 1537 3292 3292
intro 5174
intro 5175
mp 1543 3292 5176
intro 5177
dne 5178
mp 1537 5173 5179
subst 1068 1 51 3292 3315
mp 3435 5180 5181
intro 5182
mp 301 5183 5157
intro 5184
intro 5185
gen 5186
mp 3154 5172 5187
intro 5188
spec 3148 1 3292
spec 3147 51 5190
mp 2293 5191 3292
spec 97 1 3292
mp 97 5192 5193
intro 5194
gen 5195
mp 3151 5189 5196
intro 5197
imp 405 1193
imp 136 5199
spec 229 5 3292
spec 5200 1 5201
imp 207 136
imp 1122 5203
spec 1232 5 3292
spec 5204 1 5205
mp 1145 5206 3292
mp 207 5207 3292
mp 123 5202 5208
spec 1232 1 3292
spec 1231 5 5210
mp 409 5211 3292
mp 1565 5212 3292
mp 219 5209 5213
mp 119 3292 5214
intro 5215
refl 5
law 5217
subst 1047 5 0 3292 5218
subst 119 0 5 5219 3292
intro 5220
= 48 17
imp 5222 89
all 5223
imp 5224 89
spec 1563 5 3292
subst 300 1 0 3292 3292
mp 5225 5226 5227
mp 995 5221 5228
subst 1068 1 5 5229 3315
mp 119 3292 5230
intro 5231
mp 207 5216 5232
intro 5233
dne 5234
mp 119 3292 5235
intro 5236
subst 1193 0 1 3480 3292
intro 5238
spec 1563 1 3292
subst 409 5 0 3292 3292
mp 1562 5240 5241
mp 206 5239 5242
mp 119 3292 5243
intro 5244
mp 1565 5237 5245
intro 5246
dne 5247
intro 5248
intro 5249
gen 5250
gen 5251
mp 3149 5198 5252
intro 5253
* 490 837
= 184 5255
imp 5256 89
all 5257
imp 5258 89
* 292 2363
= 59 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 302
all 5265
imp 5266 322
imp 5266 89
imp 5268 336
imp 5269 89
imp 5267 5270
imp 5271 89
imp 291 5272
imp 5259 5273
all 5274
all 5275
* 127 636
s 5277
* 5278 5
s 5279
= 676 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 142
= 17 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 5293 89
imp 5276 5294
imp 5295 89
imp 5296 89
imp 272 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
= 4148 4181
imp 5306 89
all 5307
imp 5308 89
+ 4186 490
= 17 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5309 5315
imp 5316 89
imp 5317 89
imp 4179 5318
imp 5319 89
imp 5320 89
imp 272 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
+ 903 1
= 5330 4230
imp 5331 89
all 5332
imp 5333 89
+ 4235 292
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 4228 5343
imp 5344 89
imp 5345 89
imp 272 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
= 184 5260
imp 5355 89
all 5356
imp 5357 89
* 636 2523
= 59 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 302
all 5364
imp 5365 322
imp 5365 89
imp 5367 336
imp 5368 89
imp 5366 5369
imp 5370 89
imp 291 5371
imp 5358 5372
all 5373
all 5374
* 142 804
s 5376
* 5377 5
s 5378
= 779 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 127
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
imp 5392 89
imp 5375 5393
imp 5394 89
imp 5395 89
imp 272 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 1847
imp 5354 5405
= 184 2523
imp 5407 89
all 5408
imp 5409 89
v n12
= 59 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 302
all 5416
imp 5417 322
imp 5417 89
imp 5419 336
imp 5420 89
imp 5418 5421
imp 5422 89
imp 291 5423
imp 5410 5424
all 5425
all 5426
s 837
* 5428 5
s 5429
= 676 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 142
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 5427 5444
imp 5445 89
imp 5446 89
imp 272 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
= 184 5359
imp 5456 89
all 5457
imp 5458 89
* 804 5411
= 59 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 302
all 5465
imp 5466 322
imp 5466 89
imp 5468 336
imp 5469 89
imp 5467 5470
imp 5471 89
imp 291 5472
imp 5459 5473
all 5474
all 5475
s 5255
* 5477 5
s 5478
= 779 5479
imp 5480 89
all 5481
imp 5482 89
* 1 5479
+ 5484 127
= 17 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5483 5490
imp 5491 89
imp 5492 89
imp 5476 5493
imp 5494 89
imp 5495 89
imp 272 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 1145
imp 5455 5505
all 5506
spec 3112 1 3292
spec 3111 142 5508
spec 5507 17 5509
spec 5406 5 5510
mp 5329 5511 3292
= 4148 3453
imp 5513 89
all 5514
imp 5515 89
+ 3458 490
= 17 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5516 5522
imp 5523 89
imp 5524 89
imp 3451 5525
imp 5526 89
imp 5527 89
imp 272 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
* 1 142
= 142 1
* 1 490
= 1238 5539
spec 66 142 3292
spec 5540 1 5541
= 1 1235
refl 1151
law 5544
subst 5543 1151 127 3292 5545
subst 5538 1151 5537 5542 5546
subst 5536 127 5537 5547 3292
mp 5305 5512 5548
mp 383 3292 5549
intro 5550
gen 5551
mp 2155 3292 5552
intro 5553
dne 5554
intro 5555
intro 5556
gen 5557
gen 5558
intro 5559
gen 5560
gen 5561
mp 3145 5254 5562
intro 5563
imp 249 3112
all 5565
all 5566
= 7 6
imp 5568 89
all 5569
imp 5570 89
= 7 183
imp 5572 89
all 5573
imp 5574 89
imp 5575 3112
spec 5566 208 3292
spec 5576 1 5577
spec 107 208 3292
mp 5571 5578 5579
gen 5580
intro 5581
all 5576
imp 5566 5583
all 5584
= 7 0
imp 5586 89
all 5587
imp 5588 89
imp 5589 3112
all 5590
ind 5566
spec 196 1 3292
imp 112 201
imp 276 5594
= 779 17
imp 5596 89
all 5597
imp 5598 89
= 779 5
imp 5600 89
all 5601
imp 5602 89
imp 123 5603
imp 5599 5604
all 5605
spec 140 208 3292
spec 5606 0 5607
spec 5595 1 5608
mp 5589 5609 3292
mp 112 5610 3447
mp 195 5593 5611
intro 5612
dne 5613
intro 5614
gen 5615
mp 5591 5592 5616
spec 1767 1 3292
mp 1538 5618 3292
= 779 2384
imp 5620 89
all 5621
imp 5622 89
+ 2389 127
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
imp 5631 89
imp 4485 5632
imp 5633 89
imp 5634 89
imp 272 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 1145
imp 2969 5644
all 5645
all 5646
all 5647
* 2363 636
= 184 5649
imp 5650 89
all 5651
imp 5652 89
* 2523 804
= 59 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 302
all 5659
imp 5660 322
imp 5660 89
imp 5662 336
imp 5663 89
imp 5661 5664
imp 5665 89
imp 291 5666
imp 5653 5667
all 5668
all 5669
* 804 490
s 5671
* 5672 5
s 5673
= 779 5674
imp 5675 89
all 5676
imp 5677 89
* 1 5674
+ 5679 127
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5678 5685
imp 5686 89
imp 5687 89
imp 5670 5688
imp 5689 89
imp 5690 89
imp 272 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 1145
imp 2969 5700
all 5701
all 5702
all 5703
= 184 2975
imp 5705 89
all 5706
imp 5707 89
imp 5708 2377
all 5709
all 5710
* 636 292
s 5712
* 5713 5
s 5714
= 779 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 127
= 17 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
imp 5728 89
imp 5711 5729
imp 5730 89
imp 5731 89
imp 272 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 797 2537
all 5743
all 5744
imp 5745 888
imp 5746 89
imp 5747 89
imp 272 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
spec 978 474 3292
spec 5759 474 5760
* 490 142
= 1395 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
= 292 208
imp 5768 89
all 5769
= 490 0
imp 5771 89
spec 213 490 3292
= 0 490
= 257 292
imp 5775 89
all 5776
imp 5777 89
imp 370 3442
spec 204 0 3292
spec 5779 490 5780
= 1533 292
imp 5782 89
all 5783
imp 5784 89
spec 4533 490 4538
mp 1073 5786 4540
= 1 292
imp 1538 5788
imp 1922 5789
all 5790
imp 5791 89
imp 5785 5792
mp 5785 3292 3292
intro 5794
intro 5795
mp 5793 3292 5796
intro 5797
dne 5798
mp 5785 5787 5799
mp 5778 5781 5800
refl 490
law 5802
subst 5788 490 0 3292 5803
mp 5774 5801 5804
intro 5805
mp 5772 5773 5806
= 1238 5
imp 5808 89
all 5809
imp 5810 89
* 2523 2364
= 184 5812
imp 5813 89
all 5814
imp 5815 89
* 5411 2524
= 59 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 302
all 5822
imp 5823 322
imp 5823 89
imp 5825 336
imp 5826 89
imp 5824 5827
imp 5828 89
imp 291 5829
imp 5816 5830
all 5831
all 5832
* 837 2970
s 5834
* 5835 5
s 5836
= 4148 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 490
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5850 89
imp 5833 5851
imp 5852 89
imp 5853 89
imp 272 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
= 2910 5837
imp 5863 89
all 5864
imp 5865 89
+ 5842 2908
= 17 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5866 5872
imp 5873 89
imp 5874 89
imp 5833 5875
imp 5876 89
imp 5877 89
imp 272 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
= 184 5817
imp 5887 89
all 5888
imp 5889 89
v n13
* 5411 2523
* 5891 5892
= 59 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 302
all 5898
imp 5899 322
imp 5899 89
imp 5901 336
imp 5902 89
imp 5900 5903
imp 5904 89
imp 291 5905
imp 5890 5906
all 5907
all 5908
* 142 490
s 5910
+ 5911 1
* 2363 2975
s 5913
* 5914 5
s 5915
= 5912 5916
imp 5917 89
all 5918
imp 5919 89
* 1 5916
+ 5921 5910
= 17 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5920 5927
imp 5928 89
imp 5929 89
imp 5909 5930
imp 5931 89
imp 5932 89
imp 272 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 779 5916
imp 5942 89
all 5943
imp 5944 89
+ 5921 127
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
imp 5953 89
imp 5909 5954
imp 5955 89
imp 5956 89
imp 272 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
* 5 17
= 5966 1
imp 5965 5967
imp 5941 5968
= 184 5893
imp 5970 89
all 5971
imp 5972 89
v n14
* 5891 5411
* 5974 5975
= 59 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 302
all 5981
imp 5982 322
imp 5982 89
imp 5984 336
imp 5985 89
imp 5983 5986
imp 5987 89
imp 291 5988
imp 5973 5989
all 5990
all 5991
s 5812
* 5993 5
s 5994
= 676 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 142
= 17 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
imp 6008 89
imp 5992 6009
imp 6010 89
imp 6011 89
imp 272 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
= 779 5995
imp 6021 89
all 6022
imp 6023 89
+ 6000 127
= 17 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 6032 89
imp 5992 6033
imp 6034 89
imp 6035 89
imp 272 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 119
imp 6020 6045
all 6046
v n15
* 5974 5891
* 6048 6049
= 59 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 302
all 6055
imp 6056 322
imp 6056 89
imp 6058 336
imp 6059 89
imp 6057 6060
imp 6061 89
imp 291 6062
imp 1965 6063
all 6064
all 6065
imp 6066 2040
imp 6067 89
imp 6068 89
imp 272 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6066 1997
imp 6078 89
imp 6079 89
imp 272 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 119
imp 6077 6089
all 6090
all 6091
* 292 5762
spec 2056 6093 3292
spec 6092 6093 6094
spec 6047 64 6095
spec 5969 17 6096
= 208 292
= 184 2364
imp 6099 89
all 6100
imp 6101 89
imp 6102 2537
all 6103
all 6104
s 2970
* 6106 5
s 6107
= 676 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 142
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 89
imp 6105 6122
imp 6123 89
imp 6124 89
imp 272 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
* 636 1
= 6134 2992
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
= 1533 636
imp 6140 89
all 6141
imp 6142 89
= 1 636
imp 1538 6144
imp 875 6145
all 6146
imp 6147 89
imp 6143 6148
imp 6149 89
= 1533 804
imp 6151 89
all 6152
imp 6153 89
= 1 804
imp 1538 6155
imp 1969 6156
all 6157
imp 6158 89
imp 6154 6159
imp 6160 89
* 804 1
= 6162 5712
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
= 184 2524
imp 6168 89
all 6169
imp 6170 89
= 59 5892
imp 6172 89
all 6173
imp 6174 89
imp 6175 302
all 6176
imp 6177 322
imp 6177 89
imp 6179 336
imp 6180 89
imp 6178 6181
imp 6182 89
imp 291 6183
imp 6171 6184
all 6185
all 6186
s 2975
* 6188 5
s 6189
= 4148 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 490
= 17 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
imp 6203 89
imp 6187 6204
imp 6205 89
imp 6206 89
imp 272 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
= 208 636
+ 2912 1
= 6217 5916
imp 6218 89
all 6219
imp 6220 89
+ 5921 2911
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 89
imp 5909 6230
imp 6231 89
imp 6232 89
imp 272 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6216 6241
imp 6215 6242
imp 6167 6243
imp 6161 6244
= 1533 837
imp 6246 89
all 6247
imp 6248 89
= 1 837
imp 1538 6250
imp 2571 6251
all 6252
imp 6253 89
imp 6249 6254
imp 6255 89
* 837 1
= 6257 2970
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
= 184 5892
imp 6263 89
all 6264
imp 6265 89
= 59 5975
imp 6267 89
all 6268
imp 6269 89
imp 6270 302
all 6271
imp 6272 322
imp 6272 89
imp 6274 336
imp 6275 89
imp 6273 6276
imp 6277 89
imp 291 6278
imp 6266 6279
all 6280
all 6281
s 2364
* 6283 5
s 6284
= 676 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 142
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
imp 6298 89
imp 6282 6299
imp 6300 89
imp 6301 89
imp 272 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
= 208 804
= 2910 5995
imp 6312 89
all 6313
imp 6314 89
+ 6000 2908
= 17 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6315 6321
imp 6322 89
imp 6323 89
imp 5992 6324
imp 6325 89
imp 6326 89
imp 272 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6311 6335
imp 6310 6336
imp 6262 6337
imp 6256 6338
all 6339
= 1533 2363
imp 6341 89
all 6342
imp 6343 89
= 1 2363
imp 1538 6345
imp 4216 6346
all 6347
imp 6348 89
imp 6344 6349
imp 6350 89
* 2363 1
= 6352 127
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
= 208 837
* 5974 636
= 184 6359
imp 6360 89
all 6361
imp 6362 89
* 6048 804
= 59 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 302
all 6369
imp 6370 322
imp 6370 89
imp 6372 336
imp 6373 89
imp 6371 6374
imp 6375 89
imp 291 6376
imp 6363 6377
all 6378
all 6379
* 5411 490
s 6381
* 6382 5
s 6383
= 2910 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 2908
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 89
imp 6380 6398
imp 6399 89
imp 6400 89
imp 272 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6358 6409
imp 2969 6410
imp 6357 6411
imp 6351 6412
all 6413
all 6414
spec 3061 292 3292
spec 6415 5762 6416
spec 6340 5 6417
spec 6245 1 6418
mp 6150 6419 3292
mp 6139 6420 3292
mp 6133 6421 3292
refl 292
law 6423
subst 6144 292 208 3292 6424
mp 6098 6422 6425
mp 5886 6097 6426
= 5330 3453
imp 6428 89
all 6429
imp 6430 89
+ 3458 292
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 6439 89
imp 3451 6440
imp 6441 89
imp 6442 89
imp 272 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
* 2992 142
* 5712 490
= 6453 1
* 490 292
* 142 6455
* 636 2992
= 1 6457
= 6457 1
* 292 5910
* 636 6455
= 6461 1
* 142 2992
* 490 5712
= 6464 1238
* 1 636
= 6134 6466
spec 66 292 3292
spec 6467 490 6468
refl 6463
law 6470
subst 6465 2992 6455 6469 6471
* 142 292
* 6473 490
* 2900 1
* 490 6134
= 6475 6476
* 1393 1
* 292 59
= 6478 6479
all 6480
spec 86 142 3292
spec 6481 292 6482
spec 6477 490 6483
* 292 142
* 6485 490
* 2381 292
* 1 292
= 6487 6488
spec 6467 142 6468
refl 6486
law 6491
subst 6489 6485 6473 6490 6492
= 1 6487
* 2381 1
* 636 1238
= 6495 6496
* 804 5
* 6498 1
* 804 59
= 6499 6500
all 6501
spec 86 292 3292
spec 6502 142 6503
spec 6497 490 6504
subst 6494 6486 6460 6505 6492
subst 6462 6486 6474 6493 6506
subst 6462 6474 6463 6484 6507
subst 6462 6463 6456 6472 6508
= 6457 6134
= 1395 6488
spec 66 490 3292
spec 6511 142 6512
refl 6093
law 6514
subst 6510 5762 5910 6513 6515
subst 6459 6460 6456 6509 6516
subst 6458 6093 6456 6517 6515
* 6455 142
* 292 636
* 6520 490
= 6521 1
* 490 6473
* 292 2900
= 6524 1
* 5910 292
* 6455 1
* 490 1395
= 6527 6528
spec 6481 490 6482
spec 6529 292 6530
* 5762 292
* 2992 636
= 6533 6466
refl 6532
law 6535
subst 6534 5762 5910 6513 6536
= 1 6533
* 2992 1
* 292 1238
= 6539 6540
* 636 5
* 6542 1
* 636 59
= 6543 6544
all 6545
spec 86 490 3292
spec 6546 142 6547
spec 6541 292 6548
subst 6538 6532 6523 6549 6536
subst 6525 6532 6526 6537 6550
subst 6525 6526 6456 6531 6551
* 490 6485
* 292 2381
= 6554 1395
refl 6553
law 6556
subst 6555 6485 6473 6490 6557
* 6520 1
* 292 6134
= 6559 6560
spec 6546 292 6547
spec 6561 142 6562
subst 6522 6553 6523 6558 6563
subst 6522 6523 6456 6552 6564
= 6453 5539
refl 6452
law 6567
subst 6566 2992 6455 6469 6568
subst 6454 6519 6456 6565 6569
subst 6454 6456 6093 6518 6570
subst 6451 6452 6093 6571 3292
mp 5862 6427 6572
* 1 17
= 70 6574
spec 66 5 3292
spec 6575 1 6576
= 1151 17
imp 6578 89
all 6579
imp 6580 89
= 1238 163
imp 6582 89
all 6583
imp 6584 89
imp 4467 6585
= 1395 17
imp 6587 89
all 6588
imp 6589 89
= 1395 69
imp 6591 89
all 6592
imp 6593 89
imp 6590 6594
all 6595
spec 390 127 3292
spec 6596 5 6597
spec 6586 1 6598
= 5330 4181
imp 6600 89
all 6601
imp 6602 89
+ 4186 292
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 4179 6612
imp 6613 89
imp 6614 89
imp 272 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
+ 2058 1
= 6624 4230
imp 6625 89
all 6626
imp 6627 89
+ 4235 636
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 6636 89
imp 4228 6637
imp 6638 89
imp 6639 89
imp 272 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
= 779 6190
imp 6649 89
all 6650
imp 6651 89
+ 6195 127
= 17 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 89
imp 6187 6661
imp 6662 89
imp 6663 89
imp 272 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 5811
imp 6648 6673
= 779 6285
imp 6675 89
all 6676
imp 6677 89
+ 6290 127
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6678 6684
imp 6685 89
imp 6686 89
imp 6282 6687
imp 6688 89
imp 6689 89
imp 272 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 1145
imp 5455 6699
all 6700
* 5891 636
= 184 6702
imp 6703 89
all 6704
imp 6705 89
* 5974 804
= 59 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 302
all 6712
imp 6713 322
imp 6713 89
imp 6715 336
imp 6716 89
imp 6714 6717
imp 6718 89
imp 291 6719
imp 6706 6720
all 6721
all 6722
* 2523 490
s 6724
* 6725 5
s 6726
= 779 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 127
= 17 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
imp 6740 89
imp 6723 6741
imp 6742 89
imp 6743 89
imp 272 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 1145
imp 2969 6753
all 6754
all 6755
spec 6756 142 3292
spec 6701 127 6757
spec 6674 5 6758
mp 6623 6759 3292
mp 6133 6760 3292
mp 6581 6599 6761
subst 5811 59 64 6577 6762
subst 5811 64 17 6573 6763
mp 2156 3292 6764
intro 6765
gen 6766
mp 5770 5807 6767
intro 6768
dne 6769
mp 383 3292 6770
intro 6771
= 184 5913
imp 6773 89
all 6774
imp 6775 89
= 59 5812
imp 6777 89
all 6778
imp 6779 89
imp 6780 302
all 6781
imp 6782 322
imp 6782 89
imp 6784 336
imp 6785 89
imp 6783 6786
imp 6787 89
imp 291 6788
imp 6776 6789
all 6790
all 6791
* 804 5712
s 6793
* 6794 5
s 6795
= 676 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 142
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 89
imp 6792 6810
imp 6811 89
imp 6812 89
imp 272 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
* 804 127
s 6822
+ 6823 1
= 6824 6796
imp 6825 89
all 6826
imp 6827 89
+ 6801 6822
= 17 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 89
imp 6792 6837
imp 6838 89
imp 6839 89
imp 272 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
* 837 142
s 6849
+ 6850 1
= 6851 5837
imp 6852 89
all 6853
imp 6854 89
+ 5842 6849
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 6863 89
imp 5833 6864
imp 6865 89
imp 6866 89
imp 272 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
= 779 5837
imp 6876 89
all 6877
imp 6878 89
+ 5842 127
= 17 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6887 89
imp 5833 6888
imp 6889 89
imp 6890 89
imp 272 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
= 1393 1
imp 6899 6900
imp 6875 6901
= 676 5916
imp 6903 89
all 6904
imp 6905 89
+ 5921 142
= 17 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
imp 6914 89
imp 5909 6915
imp 6916 89
imp 6917 89
imp 272 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 5965 119
imp 6926 6927
all 6928
imp 1965 5989
all 6930
all 6931
imp 6932 2040
imp 6933 89
imp 6934 89
imp 272 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6932 1997
imp 6944 89
imp 6945 89
imp 272 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 119
imp 6943 6955
all 6956
all 6957
* 490 1177
spec 2056 6959 3292
spec 6958 6959 6960
spec 6929 1238 6961
spec 6902 5 6962
imp 6776 2377
all 6964
all 6965
imp 6966 6837
imp 6967 89
imp 6968 89
imp 272 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 5816 2537
all 6978
all 6979
imp 6980 6888
imp 6981 89
imp 6982 89
imp 272 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 6899
imp 797 6184
all 6993
all 6994
imp 6995 888
imp 6996 89
imp 6997 89
imp 272 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 797 5906
all 7007
all 7008
imp 7009 888
imp 7010 89
imp 7011 89
imp 272 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7006 7020
all 7021
= 6134 5
imp 7023 89
all 7024
imp 7025 89
imp 797 6720
all 7027
all 7028
imp 7029 888
imp 7030 89
imp 7031 89
imp 272 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 899 7040
all 7041
all 7042
imp 7026 7043
spec 3081 490 3292
spec 7044 1177 7045
mp 5766 7046 3292
spec 7022 6959 7047
spec 6992 1238 7048
* 490 2364
= 184 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 2537
all 7055
all 7056
* 127 2970
s 7058
* 7059 5
s 7060
= 2910 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 2908
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
imp 7074 89
imp 7057 7075
imp 7076 89
imp 7077 89
imp 272 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
= 779 6108
imp 7087 89
all 7088
imp 7089 89
+ 6113 127
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 89
imp 6105 7099
imp 7100 89
imp 7101 89
imp 272 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
* 490 2524
= 184 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 6184
all 7116
all 7117
* 127 2975
s 7119
* 7120 5
s 7121
= 2910 7122
imp 7123 89
all 7124
imp 7125 89
* 1 7122
+ 7127 2908
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7126 7133
imp 7134 89
imp 7135 89
imp 7118 7136
imp 7137 89
imp 7138 89
imp 272 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
all 7147
imp 7110 7148
spec 2942 1177 3292
spec 7149 1 7150
mp 5740 7151 3292
spec 7086 490 7152
mp 6977 7049 7153
mp 6848 6963 7154
* 5762 127
= 6452 1
* 127 5910
= 1 6093
= 6093 1
* 490 2908
= 6460 1
* 127 5762
= 6463 1151
refl 7163
law 7165
subst 7164 5762 5910 6513 7166
* 2911 142
* 6473 1
* 142 1395
= 7169 7170
* 1235 1
* 490 59
= 7172 7173
all 7174
spec 86 127 3292
spec 7175 490 7176
spec 7171 142 7177
* 490 127
* 7179 142
= 6486 5539
spec 6511 127 6512
refl 7180
law 7183
subst 7181 7179 2911 7182 7184
= 1 6486
* 6485 1
* 292 1151
= 7187 7188
spec 6546 127 6547
spec 7189 142 7190
subst 7186 7180 7161 7191 7184
subst 7162 7180 7168 7185 7192
subst 7162 7168 7163 7178 7193
subst 7162 7163 7158 7167 7194
= 6093 1395
spec 5540 127 5541
refl 6959
law 7198
subst 7196 1177 2908 7197 7199
subst 7160 7161 7158 7195 7200
subst 7159 6959 7158 7201 7199
* 5910 127
= 6519 1
* 142 2911
= 6523 1
* 2908 490
* 5910 1
* 142 1238
= 7208 7209
spec 7175 142 7176
spec 7210 490 7211
* 1177 490
= 6532 6488
refl 7213
law 7215
subst 7214 1177 2908 7197 7216
= 1 6532
* 5762 1
* 490 1151
= 7219 7220
spec 6481 127 6482
spec 7221 490 7222
subst 7218 7213 7205 7223 7216
subst 7206 7213 7207 7217 7224
subst 7206 7207 7158 7212 7225
* 142 7179
= 6553 1238
refl 7227
law 7229
subst 7228 7179 2911 7182 7230
spec 6529 127 6530
subst 7204 7227 7205 7231 7232
subst 7204 7205 7158 7226 7233
= 6452 5537
refl 7156
law 7236
subst 7235 5762 5910 6513 7237
subst 7157 7203 7158 7234 7238
subst 7157 7158 6959 7202 7239
subst 5536 7156 6959 7240 3292
mp 6821 7155 7241
= 1 1393
spec 6511 1 6512
refl 1238
law 7245
subst 7243 1238 5539 7244 7246
= 1151 69
imp 7248 89
all 7249
imp 7250 89
imp 6581 7251
= 1238 17
imp 7253 89
all 7254
imp 7255 89
= 1238 69
imp 7257 89
all 7258
imp 7259 89
imp 7256 7260
all 7261
spec 390 17 3292
spec 7262 1 7263
spec 7252 490 7264
imp 7110 1847
imp 6623 7266
= 676 4230
imp 7268 89
all 7269
imp 7270 89
+ 4235 142
= 17 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
imp 7279 89
imp 4228 7280
imp 7281 89
imp 7282 89
imp 272 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 6672 1145
imp 7291 7292
all 7293
* 5411 636
= 184 7295
imp 7296 89
all 7297
imp 7298 89
* 5891 804
= 59 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 302
all 7305
imp 7306 322
imp 7306 89
imp 7308 336
imp 7309 89
imp 7307 7310
imp 7311 89
imp 291 7312
imp 7299 7313
all 7314
all 7315
* 2363 490
s 7317
* 7318 5
s 7319
= 779 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 127
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 89
imp 7316 7334
imp 7335 89
imp 7336 89
imp 272 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 1145
imp 2969 7346
all 7347
all 7348
spec 7349 127 3292
spec 7294 17 7350
spec 7267 1 7351
mp 4172 7352 3292
mp 5740 7353 3292
mp 1122 7265 7354
subst 1847 5539 1238 7247 7355
subst 1847 1238 5 7242 7356
mp 383 3292 7357
intro 7358
mp 5767 6772 7359
intro 7360
dne 7361
mp 383 3292 7362
intro 7363
gen 7364
mp 5742 5761 7365
intro 7366
dne 7367
intro 7368
intro 7369
gen 7370
gen 7371
gen 7372
subst 3112 59 17 3292 7373
intro 7374
imp 1000 3112
spec 7376 1 3292
= 7 163
imp 7378 89
all 7379
imp 7380 89
imp 207 7381
imp 2356 7382
spec 1917 5 3292
spec 7383 1 7384
mp 1741 7385 3292
mp 207 7386 3292
subst 201 59 17 3292 7387
mp 541 7377 7388
mp 3112 7375 7389
intro 7390
spec 1568 1 3292
spec 1567 17 7392
= 64 17
spec 298 5 3292
= 1 69
refl 59
law 7397
subst 7396 59 64 6577 7398
subst 5967 59 17 3292 7399
mp 7394 7395 7400
intro 7401
mp 300 7393 7402
mp 2237 7403 3292
mp 207 7391 7404
mp 5704 3292 7405
intro 7406
gen 7407
mp 408 3292 7408
intro 7409
dne 7410
intro 7411
mp 409 3292 3292
intro 7413
intro 7414
mp 1762 3292 7415
intro 7416
dne 7417
mp 409 7412 7418
intro 7419
mp 1762 3292 4613
intro 7421
dne 7422
mp 1544 7420 7423
intro 7424
mp 1763 7425 3292
mp 5648 3292 7426
intro 7427
gen 7428
mp 1765 5619 7429
intro 7430
dne 7431
mp 3112 3292 7432
intro 7433
imp 4731 1193
imp 4172 7435
imp 4206 119
imp 4286 7437
all 7438
imp 1965 4225
all 7440
all 7441
imp 7442 2040
imp 7443 89
imp 7444 89
imp 272 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7442 1997
imp 7454 89
imp 7455 89
imp 272 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 119
imp 7453 7465
all 7466
all 7467
spec 2056 17 3292
spec 7468 17 7469
spec 7439 5 7470
spec 7436 1 7471
mp 2969 7472 3292
* 51 17
spec 56 17 3292
subst 3537 7474 17 7475 3292
mp 3138 7473 7476
subst 1122 5 1 7477 4141
intro 7478
intro 7479
gen 7480
gen 7481
gen 7482
subst 3112 51 1 5181 7483
mp 3112 3292 7484
intro 7485
mp 1538 7434 7486
intro 7487
dne 7488
mp 3112 3292 7489
intro 7490
spec 3106 1 3292
* 0 17
spec 49 17 3292
subst 3537 7493 0 7494 3292
mp 3105 7492 7495
subst 1068 1 0 7496 3315
spec 102 5 3292
subst 1122 0 1 7497 7498
intro 7499
intro 7500
gen 7501
gen 7502
gen 7503
subst 3112 0 1 3480 7504
mp 3112 3292 7505
intro 7506
mp 207 7491 7507
intro 7508
dne 7509
intro 7510
imp 136 201
imp 854 7512
spec 5606 5 5607
spec 7513 17 7514
mp 249 7515 3292
= 779 6
imp 7517 89
all 7518
imp 7519 89
imp 7520 136
spec 393 5 3292
spec 7521 17 7522
mp 700 7523 3292
mp 501 7516 7524
mp 541 7377 7525
intro 7526
gen 7527
mp 5566 7511 7528
intro 7529
gen 7530
intro 7531
gen 7532
mp 5585 5617 7533
mp 5567 5582 7534
mp 3113 5564 7535
intro 7536
imp 3094 345
imp 7538 89
imp 7539 89
imp 272 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
= 676 259
imp 7549 89
all 7550
imp 7551 89
+ 264 142
= 17 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7552 7558
imp 7559 89
imp 7560 89
imp 3094 7561
imp 7562 89
imp 7563 89
imp 272 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 3105 119
imp 7572 7573
all 7574
imp 1965 3091
all 7576
all 7577
imp 7578 2040
imp 7579 89
imp 7580 89
imp 272 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7578 1997
imp 7590 89
imp 7591 89
imp 272 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 119
imp 7589 7601
all 7602
all 7603
spec 2056 0 3292
spec 7604 0 7605
spec 7575 1 7606
spec 7574 0 7607
mp 3105 7608 3292
mp 7548 7609 3481
intro 7610
gen 7611
mp 3107 7537 7612
intro 7613
imp 907 2988
all 7615
all 7616
imp 7617 927
imp 7618 89
imp 7619 89
imp 272 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 938 7628
all 7629
imp 3078 7630
all 7631
= 59 2970
imp 7633 89
all 7634
imp 7635 89
imp 7636 302
all 7637
imp 7638 322
imp 7638 89
imp 7640 336
imp 7641 89
imp 7639 7642
imp 7643 89
imp 291 7644
imp 276 7645
all 7646
all 7647
imp 7648 1947
imp 7649 89
imp 7650 89
imp 272 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 1958 7659
all 7660
ind 3078
imp 276 2988
all 7663
all 7664
imp 7665 1947
imp 7666 89
imp 7667 89
imp 272 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 1934 345
imp 7677 89
imp 7678 89
imp 272 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 276 884
all 7688
all 7689
imp 7690 345
imp 7691 89
imp 7692 89
imp 272 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7690 1947
imp 7702 89
imp 7703 89
imp 272 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 3441
imp 7701 7713
imp 276 1978
all 7715
all 7716
imp 7717 7561
imp 7718 89
imp 7719 89
imp 272 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7717 1947
imp 7729 89
imp 7730 89
imp 272 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 119
imp 7728 7740
all 7741
imp 2583 2040
imp 7743 89
imp 7744 89
imp 272 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 2594 119
imp 7753 7754
all 7755
all 7756
spec 2056 5 3292
spec 7757 0 7758
spec 7742 0 7759
spec 7714 1 7760
spec 356 5 3292
mp 7687 7761 7762
mp 1958 7763 3292
spec 356 69 3292
subst 7676 0 1 7764 7765
intro 7766
gen 7767
mp 7661 7662 7768
imp 2008 89
all 7770
imp 797 2580
all 7772
all 7773
imp 7774 888
imp 7775 89
imp 7776 89
imp 272 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
spec 978 17 3292
spec 7788 5 7789
imp 2062 2377
all 7791
all 7792
= 676 2068
imp 7794 89
all 7795
imp 7796 89
+ 2073 142
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7797 7803
imp 7804 89
imp 7805 89
imp 7793 7806
imp 7807 89
imp 7808 89
imp 272 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 1965 2377
all 7818
all 7819
imp 7820 1997
imp 7821 89
imp 7822 89
imp 272 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 2633 2750
imp 7832 89
imp 7833 89
imp 272 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 2065 7806
imp 7843 89
imp 7844 89
imp 272 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 2597 2556
imp 7854 89
imp 7855 89
imp 272 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 494 301
imp 296 7865
all 7866
imp 7867 2094
imp 7867 89
imp 7869 1068
imp 7870 89
imp 7868 7871
imp 7872 89
imp 2761 7873
imp 7864 7874
imp 4176 4225
all 7876
all 7877
imp 7878 4275
imp 7879 89
imp 7880 89
imp 272 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
= 184 5428
imp 7890 89
all 7891
imp 7892 89
imp 7893 4225
all 7894
all 7895
s 2058
* 7897 5
s 7898
= 779 7899
imp 7900 89
all 7901
imp 7902 89
* 1 7899
+ 7904 127
= 17 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7903 7910
imp 7911 89
imp 7912 89
imp 7896 7913
imp 7914 89
imp 7915 89
imp 272 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 296 301
imp 1922 7925
all 7926
imp 7927 2094
imp 7927 89
imp 7929 1068
imp 7930 89
imp 7928 7931
imp 7932 89
imp 7924 7933
imp 7889 7934
all 7935
imp 1965 5424
all 7937
all 7938
imp 7939 2040
imp 7940 89
imp 7941 89
imp 272 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 2062 5424
all 7951
all 7952
imp 7953 2082
imp 7954 89
imp 7955 89
imp 272 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 875 2009
all 7965
imp 7966 2094
imp 7966 89
imp 7968 1068
imp 7969 89
imp 7967 7970
imp 7971 89
imp 7964 7972
imp 7950 7973
all 7974
all 7975
spec 2104 127 3292
spec 7976 17 7977
spec 7936 1 7978
spec 7875 5 7979
mp 2008 7980 3292
mp 7853 7981 3292
mp 2014 3292 3292
intro 7983
intro 7984
mp 2016 7982 7985
intro 7986
dne 7987
mp 2013 7988 3292
subst 1047 5 1 7989 5218
= 59 2992
imp 7991 89
all 7992
imp 7993 89
imp 7994 2009
all 7995
imp 7996 89
imp 2540 4720
imp 7998 89
imp 7999 89
imp 272 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 59 5712
imp 8009 89
all 8010
imp 8011 89
imp 8012 7865
all 8013
imp 8014 89
imp 8015 7842
imp 8008 8016
imp 907 6184
all 8018
all 8019
imp 8020 927
imp 8021 89
imp 8022 89
imp 272 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 7640 8031
imp 7006 8032
all 8033
spec 942 1177 3292
spec 8034 17 8035
spec 8017 1 8036
mp 7831 8037 3292
= 1151 5762
imp 8039 89
all 8040
imp 8041 89
= 1238 2992
imp 8043 89
all 8044
imp 8045 89
imp 8012 2106
all 8047
imp 296 2106
all 8049
imp 8048 8050
imp 8046 8051
imp 1922 2106
all 8053
imp 2108 8054
imp 6590 8055
all 8056
spec 2114 127 3292
spec 8057 1177 8058
spec 8052 17 8059
= 2908 1177
spec 8040 142 3292
= 1 5762
refl 1177
law 8064
subst 8063 1177 2908 7197 8065
mp 8061 8062 8066
intro 8067
mp 8042 8060 8068
mp 7996 8069 3292
mp 2011 3292 8070
intro 8071
mp 7997 8038 8072
subst 7842 1 5 7990 8073
mp 7817 3292 8074
intro 8075
mp 2012 3292 3292
intro 8077
intro 8078
mp 2016 7982 8079
intro 8080
dne 8081
mp 2011 8082 3292
subst 1047 5 208 8083 5218
= 945 2636
imp 8085 89
all 8086
imp 8087 89
+ 2641 424
= 17 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8088 8094
imp 8095 89
imp 8096 89
imp 2633 8097
imp 8098 89
imp 8099 89
imp 272 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8014 8108
imp 8008 8109
imp 8020 958
imp 8111 89
imp 8112 89
imp 272 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 7638 8121
imp 7006 8122
all 8123
spec 973 1177 3292
spec 8124 17 8125
spec 8110 1 8126
mp 7831 8127 3292
imp 296 2009
all 8129
imp 8130 2013
imp 8131 89
imp 7996 8132
imp 8132 7996
imp 8134 89
imp 8133 8135
imp 8050 89
imp 8054 8137
imp 8138 89
imp 8048 8139
imp 8139 8048
imp 8141 89
imp 8140 8142
imp 8143 89
= 59 6822
imp 8145 89
all 8146
imp 8147 89
imp 8148 2106
all 8149
imp 875 2106
all 8151
imp 8152 2336
imp 8153 89
imp 8150 8154
imp 8154 8150
imp 8156 89
imp 8155 8157
imp 8158 89
all 8159
spec 2345 142 3292
spec 8160 127 8161
spec 8144 17 8162
mp 8134 3292 3292
intro 8164
intro 8165
mp 8136 8163 8166
intro 8167
dne 8168
= 1238 142
imp 8170 89
all 8171
imp 8172 89
= 1395 490
imp 8174 89
all 8175
imp 8176 89
imp 8050 8054
imp 8177 8178
= 6134 17
imp 8180 89
all 8181
imp 8182 89
imp 2108 8152
imp 8183 8184
all 8185
spec 2114 142 3292
spec 8186 127 8187
spec 8179 17 8188
mp 8173 8189 3292
mp 2011 8190 3292
mp 8130 3292 8191
mp 2011 8192 3292
intro 8193
mp 8132 8169 8194
mp 7996 8128 8195
subst 7842 208 5 8084 8196
mp 7817 3292 8197
intro 8198
mp 2013 8076 8199
intro 8200
dne 8201
intro 8202
imp 2597 4720
imp 8204 89
imp 8205 89
imp 272 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 8008
spec 8215 1 3292
mp 2008 8216 3292
mp 7831 8203 8217
mp 7817 3292 8218
intro 8219
gen 8220
mp 7771 7790 8221
intro 8222
dne 8223
intro 8224
gen 8225
intro 8226
gen 8227
mp 7632 7769 8228
intro 8229
gen 8230
gen 8231
mp 3082 7614 8232
intro 8233
= 5912 5715
imp 8235 89
all 8236
imp 8237 89
+ 5720 5910
= 17 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8238 8244
imp 8245 89
imp 8246 89
imp 5711 8247
imp 8248 89
imp 8249 89
imp 272 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
+ 5966 17
= 42 8259
+ 2270 1
= 8 8261
= 5 2270
imp 8262 8263
spec 40 1 3292
spec 39 5966 8265
spec 8264 17 8266
= 1296 1
* 1 127
+ 2270 127
= 8269 8270
= 1 183
refl 6
law 8273
subst 8272 6 142 3292 8274
refl 142
law 8276
subst 4457 142 6 8275 8277
= 277 1
* 4782 17
+ 51 17
* 8281 127
= 8282 1
+ 17 5966
+ 1 127
= 128 8285
spec 15 17 3292
spec 8286 5966 8287
+ 7474 5966
* 51 127
+ 8290 2270
+ 1 2270
= 8291 8292
refl 8289
law 8294
subst 8293 7474 17 7475 8295
* 8281 1
+ 55 70
= 8297 8298
spec 4896 5 4897
spec 8299 17 8300
subst 8283 8289 8284 8296 8301
subst 8283 8284 8259 8288 8302
= 277 8269
= 183 1
= 25 42
spec 15 5 3292
spec 8306 51 8307
+ 17 51
= 1 8309
= 8309 1
+ 17 0
s 8312
= 8313 208
add0 5
law 8315
refl 4558
law 8317
subst 8314 4557 5 8316 8318
addS 5 0
law 8320
subst 8311 4558 6 8319 8321
refl 4552
law 8323
subst 8310 4552 6 8322 8324
subst 8305 4552 4782 8308 8325
* 6 17
refl 8327
law 8328
subst 8304 6 4782 8326 8329
subst 8279 8280 8259 8303 8330
subst 8271 6 142 8278 8331
imp 8173 89
imp 5793 89
imp 8177 89
= 8285 7179
imp 7110 8336
imp 6623 8337
imp 8335 8338
imp 8334 8339
= 6134 292
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
= 13 1393
imp 6672 8346
imp 7291 8347
imp 8345 8348
imp 6150 8349
all 8350
= 6162 127
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
= 13 6542
imp 7345 8357
imp 2969 8358
imp 8356 8359
imp 6161 8360
all 8361
all 8362
spec 3028 142 3292
spec 8363 127 8364
spec 8351 17 8365
spec 8340 1 8366
mp 4463 8367 3292
mp 8333 8368 3292
mp 4172 8369 3292
mp 5740 8370 3292
subst 8268 161 8259 8332 8371
mp 8260 8267 8372
subst 7110 1 5966 8373 3292
mp 8258 3292 8374
intro 8375
gen 8376
mp 5742 5761 8377
intro 8378
dne 8379
intro 8380
intro 8381
intro 8382
intro 8383
gen 8384
gen 8385
gen 8386
gen 8387
mp 3062 8234 8388
intro 8389
imp 2974 884
all 8391
all 8392
s 6485
+ 8394 1
= 8395 2995
imp 8396 89
all 8397
imp 8398 89
+ 3000 6485
= 17 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8399 8405
imp 8406 89
imp 8407 89
imp 8393 8408
imp 8409 89
imp 8410 89
imp 272 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
+ 127 142
s 8420
+ 8421 1
= 8422 2995
imp 8423 89
all 8424
imp 8425 89
+ 3000 8420
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
imp 8393 8435
imp 8436 89
imp 8437 89
imp 272 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 5708 1978
all 8447
all 8448
+ 142 490
s 8450
+ 8451 1
= 8452 5715
imp 8453 89
all 8454
imp 8455 89
+ 5720 8450
= 17 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8456 8462
imp 8463 89
imp 8464 89
imp 8449 8465
imp 8466 89
imp 8467 89
imp 272 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8449 5729
imp 8477 89
imp 8478 89
imp 272 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
+ 5 17
= 8488 1
imp 8487 8489
imp 8476 8490
imp 6102 2580
all 8492
all 8493
imp 8494 6122
imp 8495 89
imp 8496 89
imp 272 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8494 7099
imp 8506 89
imp 8507 89
imp 272 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 119
imp 8505 8517
all 8518
spec 7468 474 7469
spec 8519 13 8520
spec 8491 163 8521
= 676 5715
imp 8523 89
all 8524
imp 8525 89
+ 5720 142
= 17 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8526 8532
imp 8533 89
imp 8534 89
imp 5711 8535
imp 8536 89
imp 8537 89
imp 272 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
= 2415 5715
imp 8547 89
all 8548
imp 8549 89
+ 5720 2413
= 17 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8550 8556
imp 8557 89
imp 8558 89
imp 8449 8559
imp 8560 89
imp 8561 89
imp 272 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 4731 8570
imp 8546 8571
= 2415 6108
imp 8573 89
all 8574
imp 8575 89
+ 6113 2413
= 17 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8576 8582
imp 8583 89
imp 8584 89
imp 8494 8585
imp 8586 89
imp 8587 89
imp 272 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 4206 8596
imp 6133 8597
all 8598
* 2523 636
= 184 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 6184
all 8605
all 8606
* 837 490
s 8608
* 8609 5
s 8610
= 676 8611
imp 8612 89
all 8613
imp 8614 89
* 1 8611
+ 8616 142
= 17 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8615 8622
imp 8623 89
imp 8624 89
imp 8607 8625
imp 8626 89
imp 8627 89
imp 272 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8604 4225
all 8637
all 8638
= 2415 8611
imp 8640 89
all 8641
imp 8642 89
+ 8616 2413
= 17 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 89
imp 8639 8652
imp 8653 89
imp 8654 89
imp 272 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 7464 8663
imp 8636 8664
all 8665
all 8666
imp 5811 89
* 5891 837
= 59 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 302
all 8674
imp 8675 322
imp 8675 89
imp 8677 336
imp 8678 89
imp 8676 8679
imp 8680 89
imp 291 8681
imp 7299 8682
all 8683
all 8684
= 676 7320
imp 8686 89
all 8687
imp 8688 89
+ 7325 142
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 8685 8698
imp 8699 89
imp 8700 89
imp 272 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 7299 1978
all 8710
all 8711
= 2415 7320
imp 8713 89
all 8714
imp 8715 89
+ 7325 2413
= 17 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 89
imp 8712 8725
imp 8726 89
imp 8727 89
imp 272 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 2008 8736
imp 8709 8737
all 8738
all 8739
all 8740
imp 8668 8741
imp 4463 8742
spec 2805 127 3292
spec 8743 17 8744
mp 2954 8745 3292
mp 2955 8746 3292
spec 8667 17 8747
spec 8599 1 8748
spec 8572 5 8749
mp 3020 8750 3292
mp 2969 8751 3292
mp 8446 8522 8752
* 490 804
= 184 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 1978
all 8759
all 8760
* 127 292
s 8762
* 8763 5
s 8764
= 6217 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 2911
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 89
imp 8761 8779
imp 8780 89
imp 8781 89
imp 272 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 5259 2580
all 8791
all 8792
= 2910 5280
imp 8794 89
all 8795
imp 8796 89
+ 5285 2908
= 17 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
imp 8805 89
imp 8793 8806
imp 8807 89
imp 8808 89
imp 272 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
all 8817
imp 4731 8818
spec 2942 17 3292
spec 8819 5 8820
mp 2969 8821 3292
spec 8790 127 8822
mp 8419 8753 8823
intro 8824
intro 8825
intro 8826
intro 8827
gen 8828
gen 8829
gen 8830
gen 8831
mp 3029 8390 8832
intro 8833
* 677 636
= 184 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 884
all 8840
all 8841
+ 546 1
* 506 5
s 8844
= 8843 8845
imp 8846 89
all 8847
imp 8848 89
* 1 8845
+ 8850 545
= 17 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8849 8856
imp 8857 89
imp 8858 89
imp 8842 8859
imp 8860 89
imp 8861 89
imp 272 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 2939 8870
all 8871
* 0 292
= 184 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 1931
all 8878
all 8879
* 0 127
s 8881
+ 8882 1
* 0 142
s 8884
* 8885 5
s 8886
= 8883 8887
imp 8888 89
all 8889
imp 8890 89
* 1 8887
+ 8892 8881
= 17 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8891 8898
imp 8899 89
imp 8900 89
imp 8880 8901
imp 8902 89
imp 8903 89
imp 272 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
ind 2939
imp 629 884
all 8914
all 8915
+ 8885 1
= 8917 3453
imp 8918 89
all 8919
imp 8920 89
+ 3458 8884
= 17 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
imp 8916 8930
imp 8931 89
imp 8932 89
imp 272 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
= 1 7493
spec 49 5 3292
refl 1344
law 8944
subst 8942 1344 0 8943 8945
= 1 1344
spec 49 1 3292
refl 48
law 8949
subst 8947 48 0 8948 8950
subst 7712 0 48 8951 7762
subst 8941 0 1344 8946 8952
mp 8912 8913 8953
imp 629 1978
all 8955
all 8956
* 675 490
s 8958
+ 8959 1
= 8960 3453
imp 8961 89
all 8962
imp 8963 89
+ 3458 8958
= 17 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
imp 8972 89
imp 8957 8973
imp 8974 89
imp 8975 89
imp 272 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
+ 17 6574
* 208 17
* 5 127
+ 127 8987
= 8988 1
+ 6574 17
* 6 127
= 1 8991
= 8991 1
* 257 17
* 4782 127
= 8995 1
spec 8286 6574 8287
+ 7474 6574
+ 8290 8987
+ 1 8987
= 8999 9000
refl 8998
law 9002
subst 9001 7474 17 7475 9003
spec 4896 1 4897
spec 4895 17 9005
subst 8996 8998 8985 9004 9006
subst 8996 8985 8990 8997 9007
= 8991 8269
refl 8986
law 9010
subst 9009 208 257 4571 9011
subst 8993 8994 8990 9008 9012
subst 8992 8986 8990 9013 9011
subst 8989 8990 8986 9014 8997
* 292 804
+ 804 9016
= 184 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 1978
all 9022
all 9023
+ 292 6473
s 9025
* 9026 5
s 9027
= 779 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 127
= 17 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
imp 9041 89
imp 9024 9042
imp 9043 89
imp 9044 89
imp 272 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
+ 5 64
* 208 5
= 8284 1
+ 64 5
= 1 8327
= 8327 1
* 257 5
= 8280 1
spec 8306 64 8307
+ 258 64
+ 1 5966
= 8289 9064
spec 56 5 3292
refl 9063
law 9067
subst 9065 258 5 9066 9068
spec 4895 5 9005
subst 9061 9063 9054 9069 9070
subst 9061 9054 9057 9062 9071
= 8327 6574
refl 9055
law 9074
subst 9073 208 257 4571 9075
subst 9059 9060 9057 9072 9076
subst 9058 9055 9057 9077 9075
subst 9056 9057 9055 9078 9062
= 184 9016
imp 9080 89
all 9081
imp 9082 89
imp 9083 1978
all 9084
all 9085
s 6473
* 9087 5
s 9088
= 779 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 127
= 17 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
imp 9102 89
imp 9086 9103
imp 9104 89
imp 9105 89
imp 272 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
= 2864 9028
imp 9115 89
all 9116
imp 9117 89
+ 9033 2862
= 17 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9118 9124
imp 9125 89
imp 9126 89
imp 9024 9127
imp 9128 89
imp 9129 89
imp 272 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9114 9138
+ 837 292
= 184 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 2580
all 9145
all 9146
+ 292 127
s 9148
+ 9149 1
+ 636 142
s 9151
* 9152 5
s 9153
= 9150 9154
imp 9155 89
all 9156
imp 9157 89
* 1 9154
+ 9159 9148
= 17 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
imp 9167 89
imp 9147 9168
imp 9169 89
imp 9170 89
imp 272 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 7785 9179
all 9180
imp 797 4225
all 9182
all 9183
imp 9184 888
imp 9185 89
imp 9186 89
imp 272 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
+ 2363 292
= 184 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 4225
all 9201
all 9202
+ 804 142
s 9204
* 9205 5
s 9206
= 2864 9207
imp 9208 89
all 9209
imp 9210 89
* 1 9207
+ 9212 2862
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9211 9218
imp 9219 89
imp 9220 89
imp 9203 9221
imp 9222 89
imp 9223 89
imp 272 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9195 9232
all 9233
all 9234
imp 4731 9235
spec 2898 17 3292
spec 9236 5 9237
mp 2969 9238 3292
spec 9181 6574 9239
spec 9139 64 9240
mp 2939 9241 3292
subst 9053 9054 9055 9079 9242
subst 8984 8985 8986 9015 9243
intro 9244
gen 9245
mp 8872 8954 9246
intro 9247
gen 9248
gen 9249
mp 2943 8834 9250
intro 9251
imp 907 1978
all 9253
all 9254
imp 9255 927
imp 9256 89
imp 9257 89
imp 272 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
+ 804 903
= 184 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 1978
all 9272
all 9273
+ 292 675
s 9275
* 9276 5
s 9277
= 2864 9278
imp 9279 89
all 9280
imp 9281 89
* 1 9278
+ 9283 2862
= 17 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9282 9289
imp 9290 89
imp 9291 89
imp 9274 9292
imp 9293 89
imp 9294 89
imp 272 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9266 9303
all 9304
imp 2895 9305
all 9306
+ 636 0
= 184 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 884
all 9313
all 9314
+ 490 0
s 9316
* 9317 5
s 9318
= 2415 9319
imp 9320 89
all 9321
imp 9322 89
* 1 9319
+ 9324 2413
= 17 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9323 9330
imp 9331 89
imp 9332 89
imp 9315 9333
imp 9334 89
imp 9335 89
imp 272 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 7712 9344
all 9345
ind 2895
+ 804 0
= 184 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 1978
all 9353
all 9354
+ 292 0
s 9356
* 9357 5
s 9358
= 2864 9359
imp 9360 89
all 9361
imp 9362 89
* 1 9359
+ 9364 2862
= 17 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9363 9370
imp 9371 89
imp 9372 89
imp 9355 9373
imp 9374 89
imp 9375 89
imp 272 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 7717 345
imp 9385 89
imp 9386 89
imp 272 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 7739 3441
imp 9395 9396
imp 276 2580
all 9398
all 9399
imp 9400 7561
imp 9401 89
imp 9402 89
imp 272 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9400 1947
imp 9412 89
imp 9413 89
imp 272 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 119
imp 9411 9423
all 9424
spec 7468 0 7469
spec 9425 0 9426
spec 9397 1 9427
spec 356 17 3292
mp 7701 9428 9429
mp 7712 9430 3292
+ 9317 1
= 9432 3453
imp 9433 89
all 9434
imp 9435 89
+ 3458 9316
= 17 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9436 9442
imp 9443 89
imp 9444 89
imp 8957 9445
imp 9446 89
imp 9447 89
imp 272 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
+ 127 0
= 1 9457
add0 17
law 9459
refl 8312
law 9461
subst 9458 8312 17 9460 9462
= 1 8312
refl 4557
law 9465
subst 9464 4557 5 8316 9466
subst 4731 5 4557 9467 3292
subst 9456 17 8312 9463 9468
subst 9384 0 1 9431 9469
intro 9470
gen 9471
mp 9346 9347 9472
imp 2594 89
all 9474
imp 9195 89
all 9476
imp 9477 89
spec 978 127 3292
spec 9478 5 9479
+ 837 2058
= 184 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 2580
all 9486
all 9487
+ 2866 1
+ 636 677
s 9490
* 9491 5
s 9492
= 9489 9493
imp 9494 89
all 9495
imp 9496 89
* 1 9493
+ 9498 2865
= 17 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9497 9504
imp 9505 89
imp 9506 89
imp 9488 9507
imp 9508 89
imp 9509 89
imp 272 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
+ 837 636
= 184 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 2580
all 9524
all 9525
+ 636 490
s 9527
* 9528 5
s 9529
= 9150 9530
imp 9531 89
all 9532
imp 9533 89
* 1 9530
+ 9535 9148
= 17 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9534 9541
imp 9542 89
imp 9543 89
imp 9526 9544
imp 9545 89
imp 9546 89
imp 272 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 8130 89
+ 2363 2626
= 184 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 4225
all 9562
all 9563
+ 636 127
s 9565
+ 9566 1
s 9267
* 9568 5
s 9569
= 9567 9570
imp 9571 89
all 9572
imp 9573 89
* 1 9570
+ 9575 9565
= 17 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9574 9581
imp 9582 89
imp 9583 89
imp 9564 9584
imp 9585 89
imp 9586 89
imp 272 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 8130 209
imp 9556 119
imp 9597 89
imp 9596 9598
imp 2062 2580
all 9600
all 9601
imp 9602 7806
imp 9603 89
imp 9604 89
imp 272 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 2522 4225
all 9614
all 9615
imp 9616 2556
imp 9617 89
imp 9618 89
imp 272 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 2630 4225
all 9628
all 9629
imp 9630 2750
imp 9631 89
imp 9632 89
imp 272 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 1922 7865
all 9642
imp 9643 2094
imp 9643 89
imp 9645 1068
imp 9646 89
imp 9644 9647
imp 9648 89
imp 9641 9649
imp 9627 9650
imp 4176 5424
all 9652
all 9653
imp 9654 4275
imp 9655 89
imp 9656 89
imp 272 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 7893 5424
all 9666
all 9667
imp 9668 7913
imp 9669 89
imp 9670 89
imp 272 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 875 7925
all 9680
imp 9681 2094
imp 9681 89
imp 9683 1068
imp 9684 89
imp 9682 9685
imp 9686 89
imp 9679 9687
imp 9665 9688
all 9689
= 59 5891
imp 9691 89
all 9692
imp 9693 89
imp 9694 302
all 9695
imp 9696 322
imp 9696 89
imp 9698 336
imp 9699 89
imp 9697 9700
imp 9701 89
imp 291 9702
imp 1965 9703
all 9704
all 9705
imp 9706 2040
imp 9707 89
imp 9708 89
imp 272 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 2062 9703
all 9718
all 9719
imp 9720 2082
imp 9721 89
imp 9722 89
imp 272 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 1969 2009
all 9732
imp 9733 2094
imp 9733 89
imp 9735 1068
imp 9736 89
imp 9734 9737
imp 9738 89
imp 9731 9739
imp 9717 9740
all 9741
all 9742
spec 2104 142 3292
spec 9743 17 9744
spec 9690 1 9745
spec 9651 5 9746
mp 2594 9747 3292
mp 9613 9748 3292
mp 9597 3292 3292
intro 9750
intro 9751
mp 9599 9749 9752
intro 9753
dne 9754
mp 9556 9755 3292
subst 1047 5 1 9756 5218
imp 629 4225
all 9758
all 9759
+ 9152 1
= 9761 3453
imp 9762 89
all 9763
imp 9764 89
+ 3458 9151
= 17 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9773 89
imp 9760 9774
imp 9775 89
imp 9776 89
imp 272 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
s 148
+ 142 183
= 2863 1
+ 51 1234
+ 490 424
= 1 9790
= 9790 1
+ 142 8281
+ 51 127
+ 490 9794
= 9795 1
+ 51 148
+ 51 2862
= 9798 257
+ 490 1
+ 1 490
= 9800 9801
spec 15 142 3292
spec 9802 17 9803
refl 9797
law 9805
subst 9799 148 1234 9804 9806
+ 490 257
+ 51 9800
= 9808 9809
+ 292 8
+ 292 1
+ 5 9812
= 9811 9813
all 9814
spec 34 142 3292
spec 9815 51 9816
spec 9810 17 9817
subst 9796 9797 9789 9807 9818
= 9790 9800
= 424 1
spec 8286 51 8287
+ 127 51
= 1 9823
= 9823 1
s 9457
= 9826 208
refl 8313
law 9828
subst 9827 8312 17 9460 9829
addS 17 0
law 9831
subst 9825 8313 183 9830 9832
refl 8309
law 9834
subst 9824 8309 183 9833 9835
subst 9821 8309 8281 9822 9836
refl 9787
law 9838
subst 9820 183 8281 9837 9839
subst 9792 9793 9789 9819 9840
subst 9791 9787 9789 9841 9839
+ 1234 51
+ 127 490
+ 9844 51
= 9845 1
+ 51 142
+ 17 9847
+ 127 257
+ 51 128
= 9849 9850
+ 142 8
+ 5 143
= 9852 9853
all 9854
spec 34 17 3292
spec 9855 51 9856
spec 9851 142 9857
+ 142 51
+ 17 9859
+ 490 51
+ 127 9861
= 9862 128
spec 9802 51 9803
refl 9860
law 9865
subst 9863 9859 9847 9864 9866
+ 9844 1
+ 127 9800
= 9868 9869
+ 142 5
+ 9871 1
= 9872 9852
all 9873
spec 23 17 3292
spec 9874 142 9875
spec 9870 51 9876
subst 9846 9860 9848 9867 9877
subst 9846 9848 9789 9858 9878
s 1234
= 1 9845
+ 1234 0
s 9882
+ 9844 0
s 9884
= 9885 208
add0 1234
law 9887
refl 9883
law 9889
subst 9886 9882 1234 9888 9890
addS 1234 0
law 9892
subst 9846 9883 9880 9891 9893
refl 9843
law 9895
subst 9881 9843 9880 9894 9896
= 2863 208
refl 9786
law 9899
subst 9898 148 1234 9804 9900
subst 9788 9880 9843 9897 9901
subst 9788 9843 9789 9879 9902
subst 9788 9789 9787 9842 9903
+ 2363 804
s 9905
= 184 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 4225
all 9911
all 9912
s 2854
s 9914
* 9915 5
s 9916
= 779 9917
imp 9918 89
all 9919
imp 9920 89
* 1 9917
+ 9922 127
= 17 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9921 9928
imp 9929 89
imp 9930 89
imp 9913 9931
imp 9932 89
imp 9933 89
imp 272 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
refl 128
law 9943
= 59 2865
imp 9945 89
all 9946
imp 9947 89
imp 9948 301
imp 296 9949
all 9950
imp 9951 89
= 184 9905
imp 9953 89
all 9954
imp 9955 89
imp 9956 4225
all 9957
all 9958
* 9914 5
s 9960
= 779 9961
imp 9962 89
all 9963
imp 9964 89
* 1 9961
+ 9966 127
= 17 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9965 9972
imp 9973 89
imp 9974 89
imp 9959 9975
imp 9976 89
imp 9977 89
imp 272 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
= 59 9527
imp 9987 89
all 9988
imp 9989 89
imp 9990 301
imp 1922 9991
all 9992
imp 9993 89
imp 9994 9942
imp 9986 9995
imp 797 5424
all 9997
all 9998
imp 9999 888
imp 10000 89
imp 10001 89
imp 272 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 907 5424
all 10011
all 10012
imp 10013 927
imp 10014 89
imp 10015 89
imp 272 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 879 10024
imp 10010 10025
all 10026
spec 942 142 3292
spec 10027 148 10028
spec 9996 128 10029
mp 9555 10030 3292
imp 9951 8130
imp 8130 9951
imp 10033 89
imp 10032 10034
+ 636 17
= 59 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 301
imp 1922 10041
all 10042
imp 10043 8054
imp 8054 10043
imp 10045 89
imp 10044 10046
imp 10047 89
spec 2824 142 3292
spec 10048 17 10049
mp 10032 3292 3292
intro 10051
intro 10052
mp 10035 10050 10053
intro 10054
dne 10055
mp 9951 10056 3292
mp 8130 3292 10057
intro 10058
mp 9952 10031 10059
subst 9942 128 128 9944 10060
subst 9785 9786 9787 9904 10061
subst 9595 1 5 9757 10062
mp 9518 3292 10063
intro 10064
mp 9596 3292 3292
intro 10066
intro 10067
mp 9599 9749 10068
intro 10069
dne 10070
mp 8130 10071 3292
subst 1047 5 208 10072 5218
+ 636 675
s 10074
+ 10075 1
= 10076 3453
imp 10077 89
all 10078
imp 10079 89
+ 3458 10074
= 17 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10080 10086
imp 10087 89
imp 10088 89
imp 9760 10089
imp 10090 89
imp 10091 89
imp 272 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
s 128
+ 127 208
s 9871
= 10103 1
+ 51 8285
+ 142 6
= 1 10106
= 10106 1
+ 142 4782
= 10109 1
+ 51 9871
= 10111 257
+ 1 142
= 143 10113
spec 15 127 3292
spec 10114 1 10115
refl 9850
law 10117
subst 10112 128 8285 10116 10118
+ 142 257
+ 51 143
= 10120 10121
+ 490 8
+ 5 9800
= 10123 10124
all 10125
spec 34 127 3292
spec 10126 51 10127
spec 10122 1 10128
subst 10110 9850 10105 10119 10129
= 10106 143
refl 10102
law 10132
subst 10131 208 257 4571 10133
subst 10108 9849 10105 10130 10134
subst 10107 10102 10105 10135 10133
+ 8285 51
+ 5 142
+ 10138 51
= 10139 1
+ 1 9794
+ 5 257
= 10142 4784
spec 34 1 3292
spec 33 51 10144
spec 10143 127 10145
+ 1 9823
+ 5 9859
= 10148 8
spec 10114 51 10115
refl 10147
law 10151
subst 10149 9823 9794 10150 10152
+ 10138 1
= 10154 9853
spec 23 1 3292
spec 22 127 10156
spec 10155 51 10157
subst 10140 10147 10141 10153 10158
subst 10140 10141 10105 10146 10159
s 8285
= 1 10139
+ 8285 0
s 10163
+ 10138 0
s 10165
= 10166 208
add0 8285
law 10168
refl 10164
law 10170
subst 10167 10163 8285 10169 10171
addS 8285 0
law 10173
subst 10140 10164 10161 10172 10174
refl 10137
law 10176
subst 10162 10137 10161 10175 10177
= 10103 208
refl 10101
law 10180
subst 10179 128 8285 10116 10181
subst 10104 10161 10137 10178 10182
subst 10104 10137 10105 10160 10183
subst 10104 10105 10102 10136 10184
= 945 9917
imp 10186 89
all 10187
imp 10188 89
+ 9922 424
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
imp 9913 10198
imp 10199 89
imp 10200 89
imp 272 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 9993 10209
imp 9986 10210
imp 10013 958
imp 10212 89
imp 10213 89
imp 272 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 877 10222
imp 10010 10223
all 10224
spec 973 142 3292
spec 10225 148 10226
spec 10211 128 10227
mp 9555 10228 3292
mp 10033 3292 3292
intro 10230
intro 10231
mp 10035 10050 10232
intro 10233
dne 10234
mp 8130 10235 3292
mp 9951 10229 10236
subst 9942 10101 10102 10185 10237
subst 10100 9786 9787 9904 10238
subst 9595 208 5 10073 10239
mp 9518 3292 10240
intro 10241
mp 9556 10065 10242
intro 10243
dne 10244
intro 10245
imp 9616 4720
imp 10247 89
imp 10248 89
imp 272 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
= 9567 9961
imp 10258 89
all 10259
imp 10260 89
+ 9966 9565
= 17 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
imp 10269 89
imp 9959 10270
imp 10271 89
imp 10272 89
imp 272 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10257 10281
spec 10282 1 3292
mp 2594 10283 3292
mp 9555 10246 10284
mp 9518 3292 10285
intro 10286
gen 10287
mp 9475 9480 10288
intro 10289
dne 10290
intro 10291
gen 10292
intro 10293
gen 10294
mp 9307 9473 10295
intro 10296
gen 10297
gen 10298
mp 2899 9252 10299
intro 10300
= 59 2413
imp 10302 89
all 10303
imp 10304 89
imp 10305 301
imp 615 10306
spec 10307 1 3292
mp 300 10308 3292
= 70 9871
imp 10310 89
all 10311
imp 10312 89
imp 1145 10313
imp 4262 10314
spec 2810 1 3292
spec 2809 17 10316
spec 10315 5 10317
mp 300 10318 3292
mp 409 10319 3292
mp 2815 10309 10320
intro 10321
intro 10322
gen 10323
intro 10324
mp 2819 3292 10325
spec 900 1 3292
mp 300 10327 3292
imp 10313 1145
imp 4262 10329
spec 1126 1 3292
spec 1125 17 10331
spec 10330 5 10332
mp 300 10333 3292
mp 2815 10334 3292
mp 409 10328 10335
intro 10336
intro 10337
gen 10338
intro 10339
mp 2820 10326 10340
intro 10341
gen 10342
gen 10343
mp 2825 10301 10344
intro 10345
= 1151 1269
imp 10347 89
all 10348
imp 10349 89
= 1238 2413
imp 10351 89
all 10352
imp 10353 89
* 142 8
= 10355 1269
spec 10352 8 3292
* 490 18
= 10358 1
+ 1149 1151
* 490 17
+ 10361 1235
= 10362 1
= 1247 143
refl 1161
law 10365
subst 10364 1151 17 3292 10366
+ 1 1235
= 10362 10368
refl 10360
law 10370
subst 10369 1149 127 3292 10371
subst 10363 1161 1269 10367 10372
* 490 25
+ 10361 1238
= 10374 10375
* 292 8
+ 1393 1395
= 10377 10378
all 10379
spec 74 142 3292
spec 10380 5 10381
spec 10376 1 10382
subst 10359 10360 1269 10373 10383
mp 10356 10357 10384
intro 10385
mp 10354 3292 10386
intro 10387
gen 10388
mp 6580 3292 10389
intro 10390
dne 10391
mp 10350 3292 10392
intro 10393
gen 10394
mp 382 3292 10395
intro 10396
dne 10397
intro 10398
intro 10399
gen 10400
gen 10401
gen 10402
mp 2811 10346 10403
intro 10404
* 837 2058
= 184 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 2377
all 10411
all 10412
* 636 677
s 10414
* 10415 5
s 10416
= 676 10417
imp 10418 89
all 10419
imp 10420 89
* 1 10417
+ 10422 142
= 17 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10421 10428
imp 10429 89
imp 10430 89
imp 10413 10431
imp 10432 89
imp 10433 89
imp 272 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10410 1978
all 10443
all 10444
= 2415 10417
imp 10446 89
all 10447
imp 10448 89
+ 10422 2413
= 17 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 89
imp 10445 10458
imp 10459 89
imp 10460 89
imp 272 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 2093 10469
imp 10442 10470
all 10471
all 10472
imp 2443 10473
all 10474
* 804 0
= 184 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 2988
all 10481
all 10482
* 292 0
s 10484
* 10485 5
s 10486
= 676 10487
imp 10488 89
all 10489
imp 10490 89
* 1 10487
+ 10492 142
= 17 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10491 10498
imp 10499 89
imp 10500 89
imp 10483 10501
imp 10502 89
imp 10503 89
imp 272 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10480 884
all 10513
all 10514
= 2415 10487
imp 10516 89
all 10517
imp 10518 89
+ 10492 2413
= 17 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10519 10525
imp 10526 89
imp 10527 89
imp 10515 10528
imp 10529 89
imp 10530 89
imp 272 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 7712 10539
imp 10512 10540
all 10541
all 10542
ind 2443
imp 7820 2040
imp 10545 89
imp 10546 89
imp 272 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
= 2415 1983
imp 10556 89
all 10557
imp 10558 89
+ 1988 2413
= 17 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10559 10565
imp 10566 89
imp 10567 89
imp 1981 10568
imp 10569 89
imp 10570 89
imp 272 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 7739 10579
imp 10555 10580
all 10581
all 10582
* 5 0
* 17 0
= 1 10585
mul0 5
law 10587
refl 10584
law 10589
subst 10586 10584 0 10588 10590
= 1 18
= 13 5
imp 7665 7561
imp 10594 89
imp 10595 89
imp 272 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 276 2377
all 10605
all 10606
imp 10607 1947
imp 10608 89
imp 10609 89
imp 272 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 206
spec 1960 474 3292
spec 10619 5 10620
mp 10604 10621 3292
subst 1047 5 0 10622 5218
spec 3 1 3292
subst 10593 0 5 10623 10624
refl 8
law 10626
subst 10592 8 1 10625 10627
subst 7739 1 8 10628 3292
intro 10629
intro 10630
gen 10631
gen 10632
subst 10583 0 10584 10591 10633
mp 10543 10544 10634
= 127 208
imp 10636 89
all 10637
spec 213 17 3292
= 0 17
spec 5779 17 5780
spec 4533 17 4538
mp 1073 10642 4540
mp 2350 3292 3292
intro 10644
intro 10645
mp 2355 3292 10646
intro 10647
dne 10648
mp 2350 10643 10649
mp 611 10641 10650
refl 17
law 10652
subst 1028 17 0 3292 10653
mp 10640 10651 10654
intro 10655
mp 2237 10639 10656
* 2363 2626
= 184 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 2537
all 10663
all 10664
* 804 903
s 10666
* 10667 5
s 10668
= 676 10669
imp 10670 89
all 10671
imp 10672 89
* 1 10669
+ 10674 142
= 17 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 10673 10680
imp 10681 89
imp 10682 89
imp 10665 10683
imp 10684 89
imp 10685 89
imp 272 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10662 2580
all 10695
all 10696
= 2415 10669
imp 10698 89
all 10699
imp 10700 89
+ 10674 2413
= 17 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 89
imp 10697 10710
imp 10711 89
imp 10712 89
imp 272 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 2761 10721
imp 10694 10722
all 10723
all 10724
imp 1965 6184
all 10726
all 10727
imp 10728 2040
imp 10729 89
imp 10730 89
imp 272 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 7442 10568
imp 10740 89
imp 10741 89
imp 272 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 7924 10750
imp 10739 10751
all 10752
all 10753
+ 163 208
* 127 6
+ 6574 6
* 1 183
= 10757 10758
refl 127
law 10760
subst 2948 127 208 3292 10761
+ 8327 6
= 10763 1
+ 1 9057
+ 51 10765
* 208 6
* 6 183
= 1 10768
= 10768 1
* 257 4782
* 4782 8281
= 10772 1
+ 1 64
+ 4782 10774
+ 5 5966
+ 8281 10776
= 10777 1
+ 5 10774
+ 51 10779
+ 17 10776
+ 51 10781
= 10782 257
= 10781 1
+ 1 9054
+ 5 8284
= 10786 8
refl 10785
law 10788
subst 10787 9054 9057 9062 10789
+ 127 8
+ 5 128
= 10791 10792
all 10793
spec 34 5 3292
spec 10794 1 10795
spec 32 64 10796
subst 10784 10785 10765 10790 10797
refl 10780
law 10799
subst 10783 10779 10765 10798 10800
+ 8281 1
+ 51 25
= 10802 10803
spec 4786 5 4787
spec 10804 10774 10805
subst 10778 10780 10766 10801 10806
* 51 4782
* 1 4782
+ 10808 10809
* 51 8281
* 5 8281
+ 10811 10812
= 10813 1
+ 4782 10809
+ 8281 10812
= 10816 10802
= 10812 1
+ 52 64
+ 4296 5966
= 10820 9064
refl 10819
law 10822
subst 10821 52 1 4349 10823
* 5 257
+ 4296 59
= 10825 10826
spec 74 1 3292
spec 73 51 10828
spec 10827 5 10829
subst 10818 10819 10774 10824 10830
refl 10815
law 10832
subst 10817 10809 10774 10831 10833
+ 1 10812
= 10813 10835
= 10811 1
+ 1593 258
+ 1593 7474
= 10839 1
+ 51 258
+ 51 7474
= 10842 257
refl 10841
law 10844
subst 10843 258 5 9066 10845
+ 1 7474
= 10839 10847
refl 10838
law 10849
subst 10848 1593 51 4860 10850
subst 10840 10841 4782 10846 10851
spec 4872 5 4878
subst 10837 10838 4782 10852 10853
refl 10810
law 10855
subst 10836 10808 4782 10854 10856
subst 10814 10815 10775 10834 10857
spec 4895 4782 9005
subst 10773 10810 10775 10858 10859
subst 10773 10775 10766 10807 10860
* 257 6
* 4782 183
= 10863 4893
refl 10862
law 10865
subst 10864 6 4782 8326 10866
= 10768 10758
refl 10767
law 10869
subst 10868 208 257 4571 10870
subst 10770 10862 10771 10867 10871
subst 10770 10771 10766 10861 10872
subst 10769 10767 10766 10873 10870
+ 9057 257
+ 8259 4782
= 10876 1
+ 51 13
+ 64 10878
+ 51 8488
+ 5966 10880
= 10881 1
+ 64 13
+ 51 10883
+ 5966 8488
+ 51 10885
= 10886 257
+ 5966 8
+ 5966 1
+ 5 10889
= 10888 10890
+ 2270 8
+ 5 8261
= 10892 10893
all 10894
spec 34 64 3292
spec 10895 1 10896
spec 10891 5 10897
refl 10884
law 10899
subst 10887 10883 10765 10898 10900
+ 5966 257
+ 51 10889
= 10902 10903
spec 10895 51 10896
spec 10904 13 10905
subst 10882 10884 10766 10901 10906
+ 64 10142
+ 17 4782
+ 5966 10909
= 10910 10889
= 10909 1
+ 51 18
= 10913 257
spec 8306 1 8307
refl 4784
law 10916
subst 10914 8 13 10915 10917
+ 17 257
= 10919 10803
spec 10794 51 10795
spec 10920 1 10921
subst 10912 4784 10878 10918 10922
refl 10908
law 10924
subst 10911 10142 10878 10923 10925
+ 8259 1
+ 5966 25
= 10927 10928
+ 2270 5
+ 10930 1
= 10931 10892
all 10932
spec 23 64 3292
spec 10933 5 10934
spec 10929 257 10935
subst 10877 10908 10879 10926 10936
subst 10877 10879 10766 10907 10937
+ 9057 208
+ 8259 6
= 10940 10927
refl 10939
law 10942
subst 10941 208 257 4571 10943
+ 1 6
= 10763 10945
+ 9055 208
refl 10947
law 10948
subst 10946 9055 9057 9077 10949
subst 10764 10939 10875 10944 10950
subst 10764 10875 10766 10938 10951
subst 10764 10766 10767 10874 10952
subst 10759 208 127 10762 10953
* 2523 837
+ 10955 2058
= 184 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 6184
all 10961
all 10962
+ 2358 677
s 10964
* 10965 5
s 10966
= 676 10967
imp 10968 89
all 10969
imp 10970 89
* 1 10967
+ 10972 142
= 17 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10971 10978
imp 10979 89
imp 10980 89
imp 10963 10981
imp 10982 89
imp 10983 89
imp 272 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10960 4225
all 10993
all 10994
= 2415 10967
imp 10996 89
all 10997
imp 10998 89
+ 10972 2413
= 17 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 10999 11005
imp 11006 89
imp 11007 89
imp 10995 11008
imp 11009 89
imp 11010 89
imp 272 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 7924 11019
imp 10992 11020
all 11021
all 11022
imp 1186 11023
= 184 2699
imp 11025 89
all 11026
imp 11027 89
imp 11028 2537
all 11029
all 11030
s 2708
* 11032 5
s 11033
= 676 11034
imp 11035 89
all 11036
imp 11037 89
* 1 11034
+ 11039 142
= 17 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 11038 11045
imp 11046 89
imp 11047 89
imp 11031 11048
imp 11049 89
imp 11050 89
imp 272 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11028 2580
all 11060
all 11061
= 2415 11034
imp 11063 89
all 11064
imp 11065 89
+ 11039 2413
= 17 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11066 11072
imp 11073 89
imp 11074 89
imp 11062 11075
imp 11076 89
imp 11077 89
imp 272 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 8214 11086
imp 11059 11087
all 11088
all 11089
= 7 292
imp 11091 89
all 11092
imp 11093 89
* 5411 804
+ 11095 2058
= 184 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 6279
all 11101
all 11102
* 2363 292
+ 11104 677
s 11105
* 11106 5
s 11107
= 676 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 142
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
imp 11121 89
imp 11103 11122
imp 11123 89
imp 11124 89
imp 272 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 2630 5424
all 11134
all 11135
imp 11136 2750
imp 11137 89
imp 11138 89
imp 272 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11100 5424
all 11148
all 11149
= 2415 11108
imp 11151 89
all 11152
imp 11153 89
+ 11113 2413
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 89
imp 11150 11163
imp 11164 89
imp 11165 89
imp 272 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11147 11174
imp 11133 11175
all 11176
all 11177
imp 11094 11178
all 11179
imp 8667 11180
imp 8333 11181
imp 4463 11182
imp 6590 89
= 7 636
imp 11185 89
all 11186
imp 11187 89
+ 7300 2058
= 184 11189
imp 11190 89
all 11191
imp 11192 89
* 5974 2363
= 59 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 302
all 11199
imp 11200 322
imp 11200 89
imp 11202 336
imp 11203 89
imp 11201 11204
imp 11205 89
imp 291 11206
imp 11193 11207
all 11208
all 11209
* 2523 292
+ 11211 677
s 11212
* 11213 5
s 11214
= 676 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 142
= 17 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 11228 89
imp 11210 11229
imp 11230 89
imp 11231 89
imp 272 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11193 2580
all 11241
all 11242
= 2415 11215
imp 11244 89
all 11245
imp 11246 89
+ 11220 2413
= 17 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 11255 89
imp 11243 11256
imp 11257 89
imp 11258 89
imp 272 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 2761 11267
imp 11240 11268
all 11269
all 11270
imp 11188 11271
all 11272
imp 8740 11273
imp 11184 11274
imp 8334 11275
all 11276
spec 2799 127 3292
spec 11277 17 11278
spec 11183 5 11279
mp 2954 11280 3292
mp 2955 11281 3292
mp 11090 11282 3292
spec 11024 1 11283
imp 4525 201
spec 125 208 3292
spec 11285 127 11286
mp 3030 11287 10762
mp 1000 11284 11288
subst 10754 10755 10756 10954 11289
mp 10725 3292 11290
intro 11291
gen 11292
mp 10638 10657 11293
intro 11294
dne 11295
intro 11296
gen 11297
mp 10475 10635 11298
intro 11299
intro 11300
gen 11301
gen 11302
mp 2806 10405 11303
intro 11304
= 306 142
imp 11306 89
all 11307
imp 11308 89
+ 2699 7897
= 184 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 2537
all 11315
all 11316
+ 2708 2066
s 11318
* 11319 5
s 11320
= 676 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 142
= 17 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
imp 11334 89
imp 11317 11335
imp 11336 89
imp 11337 89
imp 272 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11314 2580
all 11347
all 11348
= 2415 11321
imp 11350 89
all 11351
imp 11352 89
+ 11326 2413
= 17 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 11361 89
imp 11349 11362
imp 11363 89
imp 11364 89
imp 272 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 2761 11373
imp 11346 11374
all 11375
all 11376
imp 11309 11377
imp 2793 11378
all 11379
+ 2358 51
= 184 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 2377
all 11386
all 11387
+ 2381 51
s 11389
* 11390 5
s 11391
= 676 11392
imp 11393 89
all 11394
imp 11395 89
* 1 11392
+ 11397 142
= 17 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11396 11403
imp 11404 89
imp 11405 89
imp 11388 11406
imp 11407 89
imp 11408 89
imp 272 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11385 1978
all 11418
all 11419
= 2415 11392
imp 11421 89
all 11422
imp 11423 89
+ 11397 2413
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 11420 11433
imp 11434 89
imp 11435 89
imp 272 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 2093 11444
imp 11417 11445
all 11446
all 11447
imp 611 11448
ind 2793
imp 1965 2537
all 11451
all 11452
imp 11453 2040
imp 11454 89
imp 11455 89
imp 272 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 2583 10568
imp 11465 89
imp 11466 89
imp 272 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 2761 11475
imp 11464 11476
all 11477
all 11478
+ 70 51
s 163
= 11481 1
+ 51 6574
+ 163 51
= 1 11484
= 11484 1
+ 6574 51
+ 8987 1
= 11488 9000
spec 15 6574 3292
spec 11489 51 11490
= 11484 3327
= 379 8269
spec 66 17 3292
spec 11493 1 11494
refl 11480
law 11496
subst 11492 70 6574 11495 11497
subst 11486 11487 11483 11491 11498
subst 11485 11480 11483 11499 11497
s 6574
+ 8987 51
= 1 11502
= 11502 1
+ 6574 0
s 11505
+ 8987 0
s 11507
= 11508 208
add0 6574
law 11510
refl 11506
law 11512
subst 11509 11505 6574 11511 11513
addS 6574 0
law 11515
subst 11504 11506 11501 11514 11516
refl 11487
law 11518
subst 11503 11487 11501 11517 11519
= 11481 208
refl 524
law 11522
subst 11521 70 6574 11495 11523
subst 11482 11501 11487 11520 11524
subst 11482 11487 11483 11491 11525
subst 11482 11483 11480 11500 11526
imp 5653 2537
all 11528
all 11529
= 676 5674
imp 11531 89
all 11532
imp 11533 89
+ 5679 142
= 17 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11534 11540
imp 11541 89
imp 11542 89
imp 11530 11543
imp 11544 89
imp 11545 89
imp 272 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 5653 2580
all 11555
all 11556
= 2415 5674
imp 11558 89
all 11559
imp 11560 89
+ 5679 2413
= 17 11562
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 11561 11567
imp 11568 89
imp 11569 89
imp 11557 11570
imp 11571 89
imp 11572 89
imp 272 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 2594 11581
imp 11554 11582
all 11583
all 11584
s 5649
= 184 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 2537
all 11591
all 11592
s 5672
* 11594 5
s 11595
= 676 11596
imp 11597 89
all 11598
imp 11599 89
* 1 11596
+ 11601 142
= 17 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11600 11607
imp 11608 89
imp 11609 89
imp 11593 11610
imp 11611 89
imp 11612 89
imp 272 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 9602 2082
imp 11622 89
imp 11623 89
imp 272 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11590 2580
all 11633
all 11634
= 2415 11596
imp 11636 89
all 11637
imp 11638 89
+ 11601 2413
= 17 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11639 11645
imp 11646 89
imp 11647 89
imp 11635 11648
imp 11649 89
imp 11650 89
imp 272 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11632 11659
imp 11621 11660
all 11661
all 11662
imp 11585 11663
imp 2955 11664
imp 2954 11665
imp 7256 89
* 5411 837
= 59 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 302
all 11673
imp 11674 322
imp 11674 89
imp 11676 336
imp 11677 89
imp 11675 11678
imp 11679 89
imp 291 11680
imp 8604 11681
all 11682
all 11683
imp 11684 8625
imp 11685 89
imp 11686 89
imp 272 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 8604 1978
all 11696
all 11697
imp 11698 8652
imp 11699 89
imp 11700 89
imp 272 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 2008 11709
imp 11695 11710
all 11711
all 11712
s 8600
= 184 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 11681
all 11719
all 11720
s 8609
* 11722 5
s 11723
= 676 11724
imp 11725 89
all 11726
imp 11727 89
* 1 11724
+ 11729 142
= 17 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11728 11735
imp 11736 89
imp 11737 89
imp 11721 11738
imp 11739 89
imp 11740 89
imp 272 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11718 1978
all 11750
all 11751
= 2415 11724
imp 11753 89
all 11754
imp 11755 89
+ 11729 2413
= 17 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 11756 11762
imp 11763 89
imp 11764 89
imp 11752 11765
imp 11766 89
imp 11767 89
imp 272 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 2093 11776
imp 11749 11777
all 11778
all 11779
imp 11713 11780
imp 11667 11781
imp 4463 11782
all 11783
spec 2515 17 3292
spec 11784 5 11785
spec 11666 1 11786
mp 2356 11787 3292
mp 2357 11788 3292
mp 2443 11789 3292
subst 11479 524 11480 11527 11790
intro 11791
mp 11449 11450 11792
s 10755
s 208
+ 163 11795
+ 161 6
s 11797
= 11798 1
+ 51 9000
+ 51 11800
+ 161 305
= 1 11802
= 11802 1
+ 8987 4780
+ 51 4782
+ 2265 11806
= 11807 1
+ 8987 257
+ 51 11809
+ 2265 4782
+ 51 11811
= 11812 257
= 11811 1
+ 51 11488
+ 2265 5
+ 51 11816
= 11817 257
+ 2265 1
+ 1 2265
= 11819 11820
spec 15 8987 3292
spec 11821 1 11822
refl 11815
law 11824
subst 11818 11488 9000 11823 11825
+ 2265 257
+ 51 11819
= 11827 11828
+ 2911 8
+ 2911 1
+ 5 11831
= 11830 11832
all 11833
spec 34 8987 3292
spec 11834 51 11835
spec 11829 1 11836
subst 11814 11815 11800 11826 11837
refl 11810
law 11839
subst 11813 11809 11800 11838 11840
spec 11829 257 11836
subst 11808 11810 11801 11841 11842
+ 8987 11795
+ 2265 305
= 11845 11819
= 305 1
+ 257 51
+ 4782 51
= 11849 1
+ 51 3327
+ 51 4552
= 11852 257
refl 11851
law 11854
subst 11853 3327 257 4551 11855
spec 4786 1 4787
spec 4785 51 11857
subst 11850 11851 4780 11856 11858
s 257
= 1 11849
+ 257 0
s 11862
+ 4782 0
s 11864
= 11865 208
add0 257
law 11867
refl 11863
law 11869
subst 11866 11862 257 11868 11870
addS 257 0
law 11872
subst 11850 11863 11860 11871 11873
refl 11848
law 11875
subst 11861 11848 11860 11874 11876
= 305 208
refl 11795
law 11879
subst 11878 208 257 4571 11880
subst 11847 11860 11848 11877 11881
subst 11847 11848 4780 11859 11882
refl 11844
law 11884
subst 11846 11795 4780 11883 11885
+ 1 305
= 11802 11887
= 1151 5537
spec 66 127 3292
spec 11889 5 11890
refl 11796
law 11892
subst 11888 163 8987 11891 11893
subst 11804 11844 11805 11886 11894
subst 11804 11805 11801 11843 11895
subst 11803 11796 11801 11896 11893
+ 11800 51
+ 5 2265
+ 51 11899
+ 11900 51
= 11901 1
+ 9000 51
+ 51 11903
+ 11899 51
+ 51 11905
= 11906 257
= 11905 1
+ 51 8987
+ 1 11909
spec 10143 8987 10145
+ 1 11502
+ 2265 51
+ 5 11913
= 11914 8
spec 11821 51 11822
refl 11912
law 11917
subst 11915 11502 11909 11916 11918
+ 11899 1
+ 5 11819
= 11920 11921
spec 22 8987 10156
spec 11922 51 11923
subst 11908 11912 11910 11919 11924
subst 11908 11910 11800 11911 11925
refl 11904
law 11927
subst 11907 11903 11800 11926 11928
+ 11900 1
+ 51 11920
= 11930 11931
spec 4786 9000 4787
spec 11932 51 11933
subst 11902 11904 11801 11929 11934
s 11800
= 1 11901
+ 11800 0
s 11938
+ 11900 0
s 11940
= 11941 208
add0 11800
law 11943
refl 11939
law 11945
subst 11942 11938 11800 11944 11946
addS 11800 0
law 11948
subst 11902 11939 11936 11947 11949
refl 11898
law 11951
subst 11937 11898 11936 11950 11952
= 11798 208
= 11797 1
+ 8987 208
+ 2265 6
= 11957 11819
refl 11956
law 11959
subst 11958 208 257 4571 11960
= 11797 10945
refl 10755
law 11963
subst 11962 163 8987 11891 11964
subst 11955 11956 11809 11961 11965
subst 11955 11809 11800 11838 11966
refl 11794
law 11968
subst 11954 10755 11800 11967 11969
subst 11799 11936 11898 11953 11970
subst 11799 11898 11801 11935 11971
subst 11799 11801 11796 11897 11972
+ 7179 183
= 59 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 301
imp 494 11979
all 11980
+ 6485 424
= 59 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 301
imp 296 11987
all 11988
+ 10955 2626
= 184 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 6184
all 11995
all 11996
+ 2358 903
s 11998
* 11999 5
s 12000
= 676 12001
imp 12002 89
all 12003
imp 12004 89
* 1 12001
+ 12006 142
= 17 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12005 12012
imp 12013 89
imp 12014 89
imp 11997 12015
imp 12016 89
imp 12017 89
imp 272 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 11994 4225
all 12027
all 12028
= 2415 12001
imp 12030 89
all 12031
imp 12032 89
+ 12006 2413
= 17 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12033 12039
imp 12040 89
imp 12041 89
imp 12029 12042
imp 12043 89
imp 12044 89
imp 272 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 7464 12053
imp 12026 12054
all 12055
all 12056
s 11990
= 184 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 6184
all 12063
all 12064
s 11999
* 12066 5
s 12067
= 676 12068
imp 12069 89
all 12070
imp 12071 89
* 1 12068
+ 12073 142
= 17 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12072 12079
imp 12080 89
imp 12081 89
imp 12065 12082
imp 12083 89
imp 12084 89
imp 272 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12062 4225
all 12094
all 12095
= 2415 12068
imp 12097 89
all 12098
imp 12099 89
+ 12073 2413
= 17 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
imp 12108 89
imp 12096 12109
imp 12110 89
imp 12111 89
imp 272 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 7464 12120
imp 12093 12121
all 12122
all 12123
imp 12057 12124
imp 11989 12125
imp 2522 6279
all 12127
all 12128
imp 12129 2556
imp 12130 89
imp 12131 89
imp 272 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 7939 1997
imp 12141 89
imp 12142 89
imp 272 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 2522 5424
all 12152
all 12153
imp 12154 2610
imp 12155 89
imp 12156 89
imp 272 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12151 12165
imp 12140 12166
all 12167
all 12168
imp 2630 6279
all 12170
all 12171
imp 12172 2650
imp 12173 89
imp 12174 89
imp 272 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 11136 2677
imp 12184 89
imp 12185 89
imp 272 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12151 12194
imp 12183 12195
all 12196
all 12197
imp 12169 12198
imp 1924 12199
all 12200
imp 2522 11207
all 12202
all 12203
imp 12204 2556
imp 12205 89
imp 12206 89
imp 272 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 2622
all 12216
all 12217
imp 2630 11207
all 12219
all 12220
imp 12221 2650
imp 12222 89
imp 12223 89
imp 272 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 2689
all 12233
all 12234
imp 12218 12235
imp 877 12236
all 12237
all 12238
spec 2697 127 3292
spec 12239 17 12240
spec 12201 10755 12241
spec 12126 6 12242
= 1238 11974
imp 12244 89
all 12245
imp 12246 89
+ 307 1
= 12248 183
imp 12249 89
all 12250
imp 12251 89
spec 196 6 3292
= 9800 183
imp 12254 89
all 12255
imp 12256 89
= 12248 490
imp 12258 89
all 12259
imp 12260 89
= 945 292
imp 12262 89
all 12263
imp 12264 89
= 9812 5
imp 12266 89
all 12267
imp 12268 89
= 945 5
imp 12270 89
all 12271
imp 12272 89
imp 12269 12273
imp 12265 12274
+ 911 1
= 12276 17
imp 12277 89
all 12278
imp 12279 89
= 12276 5
imp 12281 89
all 12282
imp 12283 89
imp 123 12284
imp 12280 12285
all 12286
spec 140 305 3292
spec 12287 142 12288
spec 12275 6 12289
mp 12261 12290 3292
= 6 0
imp 12292 89
= 1238 183
imp 12294 89
all 12295
imp 12296 89
= 1395 5
imp 12298 89
all 12299
imp 12300 89
imp 207 12269
imp 12301 12302
spec 1232 142 3292
spec 12303 6 12304
= 1238 7179
imp 12306 89
all 12307
imp 12308 89
= 1395 6485
imp 12310 89
all 12311
imp 12312 89
+ 6485 5
= 1395 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 12301
imp 12313 12319
= 6134 18
imp 12321 89
all 12322
imp 12323 89
imp 12324 7026
imp 8183 12325
all 12326
spec 1126 142 3292
spec 12327 161 12328
spec 12320 6 12329
= 161 161
spec 12307 17 3292
refl 161
law 12333
mp 12331 12332 12334
intro 12335
mp 12309 12330 12336
mp 12247 12337 3292
mp 12297 12305 12338
nz 5
law 12340
mp 12293 12339 12341
mp 12257 12291 12342
mp 12252 12253 12343
intro 12344
mp 4460 3292 3292
intro 12346
intro 12347
mp 4462 3292 12348
intro 12349
dne 12350
spec 4459 1 12351
mp 494 12352 3292
mp 1538 12353 3292
subst 11986 1 142 12354 3292
mp 12247 12345 12355
intro 12356
dne 12357
intro 12358
intro 12359
gen 12360
mp 11981 12243 12361
= 7 305
imp 12363 89
all 12364
imp 12365 89
= 184 307
imp 12367 89
all 12368
imp 12369 89
= 12248 5
imp 12371 89
all 12372
imp 12373 89
imp 12374 201
imp 12370 12375
spec 5606 11795 5607
spec 12376 127 12377
spec 190 1 3292
spec 189 208 12379
spec 117 1 3292
mp 117 12380 12381
mp 12366 12378 12382
mp 11309 12383 3292
mp 1000 3292 12384
mp 2792 12362 12385
subst 10754 11794 11796 11973 12386
intro 12387
intro 12388
gen 12389
mp 11380 11793 12390
intro 12391
intro 12392
intro 12393
gen 12394
gen 12395
gen 12396
mp 2800 11305 12397
intro 12398
imp 4176 6184
all 12400
all 12401
imp 12402 4195
imp 12403 89
imp 12404 89
imp 272 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 797 6279
all 12416
all 12417
imp 12418 888
imp 12419 89
imp 12420 89
imp 272 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
spec 978 5762 3292
spec 12432 127 12433
+ 490 142
s 12435
+ 12436 1
= 12437 7899
imp 12438 89
all 12439
imp 12440 89
+ 7904 12435
= 17 12442
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
imp 12441 12447
imp 12448 89
imp 12449 89
imp 7896 12450
imp 12451 89
imp 12452 89
imp 272 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
= 8422 4181
imp 12462 89
all 12463
imp 12464 89
+ 4186 8420
= 17 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12465 12471
imp 12472 89
imp 12473 89
imp 7878 12474
imp 12475 89
imp 12476 89
imp 272 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
s 2363
= 184 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 5424
all 12491
all 12492
s 2626
* 12494 5
s 12495
= 779 12496
imp 12497 89
all 12498
imp 12499 89
* 1 12496
+ 12501 127
= 17 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12500 12507
imp 12508 89
imp 12509 89
imp 12493 12510
imp 12511 89
imp 12512 89
imp 272 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
= 8488 42
imp 7636 7925
all 12523
imp 12524 89
= 17 208
imp 12524 12526
imp 12525 1193
imp 12528 89
imp 12527 12529
imp 7893 6184
all 12531
all 12532
= 4148 7899
imp 12534 89
all 12535
imp 12536 89
+ 7904 490
= 17 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 89
imp 12533 12546
imp 12547 89
imp 12548 89
imp 272 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 4212 6279
all 12558
all 12559
imp 12560 7280
imp 12561 89
imp 12562 89
imp 272 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12490 6279
all 12572
all 12573
imp 12574 12510
imp 12575 89
imp 12576 89
imp 272 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 1922 301
imp 2979 12586
all 12587
imp 12588 2094
imp 12588 89
imp 12590 1068
imp 12591 89
imp 12589 12592
imp 12593 89
imp 12585 12594
imp 12571 12595
= 59 6049
imp 12597 89
all 12598
imp 12599 89
imp 12600 302
all 12601
imp 12602 322
imp 12602 89
imp 12604 336
imp 12605 89
imp 12603 12606
imp 12607 89
imp 291 12608
imp 5410 12609
all 12610
all 12611
imp 12612 5444
imp 12613 89
imp 12614 89
imp 272 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
s 2523
= 184 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 12609
all 12629
all 12630
s 5428
* 12632 5
s 12633
= 779 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 127
= 17 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
imp 12647 89
imp 12631 12648
imp 12649 89
imp 12650 89
imp 272 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 875 301
imp 2368 12660
all 12661
imp 12662 2094
imp 12662 89
imp 12664 1068
imp 12665 89
imp 12663 12666
imp 12667 89
imp 12659 12668
imp 12623 12669
all 12670
* 6048 5974
= 59 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 302
all 12677
imp 12678 322
imp 12678 89
imp 12680 336
imp 12681 89
imp 12679 12682
imp 12683 89
imp 291 12684
imp 1965 12685
all 12686
all 12687
imp 12688 2040
imp 12689 89
imp 12690 89
imp 272 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 2062 12685
all 12700
all 12701
imp 12702 2082
imp 12703 89
imp 12704 89
imp 272 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 2528 2009
all 12714
imp 12715 2094
imp 12715 89
imp 12717 1068
imp 12718 89
imp 12716 12719
imp 12720 89
imp 12713 12721
imp 12699 12722
all 12723
all 12724
spec 2104 2992 3292
spec 12725 142 12726
spec 12671 1 12727
spec 12596 17 12728
mp 12413 12729 3292
mp 12557 12730 3292
mp 12528 3292 3292
intro 12732
intro 12733
mp 12530 12731 12734
intro 12735
dne 12736
= 1395 5712
imp 12738 89
all 12739
imp 12740 89
= 6134 2970
imp 12742 89
all 12743
imp 12744 89
imp 2979 2106
all 12746
imp 12747 8152
imp 12745 12748
= 6162 17
imp 12750 89
all 12751
imp 12752 89
imp 1969 2106
all 12754
imp 2108 12755
imp 12753 12756
all 12757
spec 2114 490 3292
spec 12758 2992 12759
spec 12749 142 12760
= 6455 2992
spec 12739 292 3292
= 1 5712
refl 2992
law 12765
subst 12764 2992 6455 6469 12766
mp 12762 12763 12767
intro 12768
mp 12741 12761 12769
mp 12524 12770 3292
mp 7927 3292 12771
intro 12772
mp 12525 12737 12773
subst 1028 17 1 12774 10653
refl 13
law 12776
subst 12522 1 17 12775 12777
imp 4212 5424
all 12779
all 12780
imp 12781 4244
imp 12782 89
imp 12783 89
imp 272 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 875 12586
all 12793
imp 12794 89
imp 12795 12521
imp 12792 12796
imp 797 9703
all 12798
all 12799
imp 12800 888
imp 12801 89
imp 12802 89
imp 272 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 907 9703
all 12812
all 12813
imp 12814 927
imp 12815 89
imp 12816 89
imp 272 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 1973 12825
imp 12811 12826
all 12827
spec 942 490 3292
spec 12828 142 12829
spec 12797 13 12830
mp 12485 12831 3292
mp 7929 12832 3292
subst 12521 13 18 12778 12833
mp 12461 3292 12834
intro 12835
s 13
s 8488
= 12838 42
mp 12527 3292 3292
intro 12840
intro 12841
mp 12530 12731 12842
intro 12843
dne 12844
imp 9681 7929
imp 12846 89
imp 12524 12847
imp 12847 12524
imp 12849 89
imp 12848 12850
imp 8152 89
imp 12755 12852
imp 12853 89
imp 12747 12854
imp 12854 12747
imp 12856 89
imp 12855 12857
imp 12858 89
* 2363 127
= 59 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 2106
all 12865
imp 2571 2106
all 12867
imp 12868 2336
imp 12869 89
imp 12866 12870
imp 12870 12866
imp 12872 89
imp 12871 12873
imp 12874 89
all 12875
spec 2345 292 3292
spec 12876 490 12877
spec 12859 142 12878
mp 12849 3292 3292
intro 12880
intro 12881
mp 12851 12879 12882
intro 12883
dne 12884
mp 9681 3292 3292
mp 7927 12886 3292
intro 12887
mp 12847 12885 12888
mp 12524 12845 12889
subst 1028 17 208 12890 10653
= 12838 1
+ 208 5
+ 6 17
= 1 12894
= 12894 1
+ 257 5
spec 4785 5 11857
= 12894 42
refl 12893
law 12900
subst 12899 208 257 4571 12901
subst 12896 12897 10878 12898 12902
subst 12895 12893 10878 12903 12901
+ 13 51
+ 8488 51
= 12906 1
+ 1 4782
spec 10143 5 10145
+ 1 4552
+ 5 8309
= 12911 8
refl 12910
law 12913
subst 12912 4552 4782 8308 12914
+ 8488 1
= 12916 31
spec 22 5 10156
spec 12917 51 12918
subst 12907 12910 12908 12915 12919
subst 12907 12908 10878 12909 12920
= 1 12906
+ 13 0
s 12923
+ 8488 0
s 12925
= 12926 208
add0 13
law 12928
refl 12924
law 12930
subst 12927 12923 13 12929 12931
addS 13 0
law 12933
subst 12907 12924 12837 12932 12934
refl 12905
law 12936
subst 12922 12905 12837 12935 12937
subst 12892 12905 10878 12921 12938
subst 12892 10878 12893 12904 12939
subst 12839 208 17 12891 12940
= 945 12496
imp 12942 89
all 12943
imp 12944 89
+ 12501 424
= 17 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12945 12951
imp 12952 89
imp 12953 89
imp 12493 12954
imp 12955 89
imp 12956 89
imp 272 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12794 12965
imp 12792 12966
imp 12814 958
imp 12968 89
imp 12969 89
imp 272 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 1971 12978
imp 12811 12979
all 12980
spec 973 490 3292
spec 12981 142 12982
spec 12967 13 12983
mp 12485 12984 3292
mp 7927 12985 3292
subst 12521 12837 18 12941 12986
mp 12461 3292 12987
intro 12988
mp 7929 12836 12989
intro 12990
dne 12991
intro 12992
imp 9654 4195
imp 12994 89
imp 12995 89
imp 272 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
= 2415 4230
imp 13005 89
all 13006
imp 13007 89
+ 4235 2413
= 17 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13008 13014
imp 13015 89
imp 13016 89
imp 12781 13017
imp 13018 89
imp 13019 89
imp 272 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13004 13028
imp 12571 13029
imp 4212 9703
all 13031
all 13032
imp 13033 4244
imp 13034 89
imp 13035 89
imp 272 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 5410 9703
all 13045
all 13046
= 2415 5430
imp 13048 89
all 13049
imp 13050 89
+ 5435 2413
= 17 13052
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 13051 13057
imp 13058 89
imp 13059 89
imp 13047 13060
imp 13061 89
imp 13062 89
imp 272 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13044 13071
imp 12623 13072
all 13073
spec 13074 1 3292
spec 13030 5 13075
mp 12413 13076 3292
mp 9627 13077 3292
mp 12485 12993 13078
mp 12461 3292 13079
intro 13080
gen 13081
mp 12415 12434 13082
intro 13083
dne 13084
intro 13085
intro 13086
gen 13087
gen 13088
intro 13089
intro 13090
gen 13091
gen 13092
gen 13093
gen 13094
mp 2698 12399 13095
intro 13096
= 779 11034
imp 13098 89
all 13099
imp 13100 89
+ 11039 127
= 17 13102
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 13101 13107
imp 13108 89
imp 13109 89
imp 11031 13110
imp 13111 89
imp 13112 89
imp 272 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 7006 89
all 13124
imp 13125 89
spec 978 1177 3292
spec 13126 161 13127
s 2699
= 184 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 2580
all 13134
all 13135
s 11032
* 13137 5
s 13138
= 12437 13139
imp 13140 89
all 13141
imp 13142 89
* 1 13139
+ 13144 12435
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13143 13150
imp 13151 89
imp 13152 89
imp 13136 13153
imp 13154 89
imp 13155 89
imp 272 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 7878 4195
imp 13165 89
imp 13166 89
imp 272 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 10010 89
all 13178
imp 13179 89
spec 978 142 3292
spec 13180 127 13181
s 10955
= 184 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 4225
all 13188
all 13189
+ 292 490
s 13191
+ 13192 1
s 2444
* 13194 5
s 13195
= 13193 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 13191
= 17 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
imp 13209 89
imp 13190 13210
imp 13211 89
imp 13212 89
imp 272 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
= 184 10955
imp 13222 89
all 13223
imp 13224 89
imp 13225 4225
all 13226
all 13227
* 2444 5
s 13229
= 2415 13230
imp 13231 89
all 13232
imp 13233 89
* 1 13230
+ 13235 2413
= 17 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13234 13241
imp 13242 89
imp 13243 89
imp 13228 13244
imp 13245 89
imp 13246 89
imp 272 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
* 5411 2363
s 13256
= 184 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 5424
all 13262
all 13263
s 13129
* 13265 5
s 13266
= 779 13267
imp 13268 89
all 13269
imp 13270 89
* 1 13267
+ 13272 127
= 17 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13271 13278
imp 13279 89
imp 13280 89
imp 13264 13281
imp 13282 89
imp 13283 89
imp 272 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
= 18 8285
= 59 2708
imp 13294 89
all 13295
imp 13296 89
imp 13297 301
imp 7636 13298
all 13299
imp 13300 89
= 127 6
imp 13300 13302
imp 13301 1192
imp 13304 89
imp 13303 13305
imp 13187 6184
all 13307
all 13308
= 5330 13196
imp 13310 89
all 13311
imp 13312 89
+ 13201 292
= 17 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13313 13319
imp 13320 89
imp 13321 89
imp 13309 13322
imp 13323 89
imp 13324 89
imp 272 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13225 6184
all 13334
all 13335
= 676 13230
imp 13337 89
all 13338
imp 13339 89
+ 13235 142
= 17 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
imp 13348 89
imp 13336 13349
imp 13350 89
imp 13351 89
imp 272 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
= 184 13256
imp 13361 89
all 13362
imp 13363 89
imp 13364 6279
all 13365
all 13366
* 13129 5
s 13368
= 4148 13369
imp 13370 89
all 13371
imp 13372 89
* 1 13369
+ 13374 490
= 17 13375
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 13373 13380
imp 13381 89
imp 13382 89
imp 13367 13383
imp 13384 89
imp 13385 89
imp 272 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13261 6279
all 13395
all 13396
imp 13397 13281
imp 13398 89
imp 13399 89
imp 272 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
= 59 2358
imp 13409 89
all 13410
imp 13411 89
imp 13412 301
imp 2979 13413
all 13414
imp 13415 8272
imp 13415 89
imp 13417 1047
imp 13418 89
imp 13416 13419
imp 13420 89
imp 13408 13421
imp 13394 13422
* 5891 2523
= 184 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 12609
all 13429
all 13430
* 13183 5
s 13432
= 676 13433
imp 13434 89
all 13435
imp 13436 89
* 1 13433
+ 13438 142
= 17 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13437 13444
imp 13445 89
imp 13446 89
imp 13431 13447
imp 13448 89
imp 13449 89
imp 272 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
s 13424
= 184 13459
imp 13460 89
all 13461
imp 13462 89
imp 13463 12609
all 13464
all 13465
s 13183
* 13467 5
s 13468
= 779 13469
imp 13470 89
all 13471
imp 13472 89
* 1 13469
+ 13474 127
= 17 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 13473 13480
imp 13481 89
imp 13482 89
imp 13466 13483
imp 13484 89
imp 13485 89
imp 272 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 4473 301
imp 2368 13495
all 13496
imp 13497 2094
imp 13497 89
imp 13499 1068
imp 13500 89
imp 13498 13501
imp 13502 89
imp 13494 13503
imp 13458 13504
all 13505
spec 12725 6485 12726
spec 13506 5 13507
spec 13423 127 13508
mp 13360 13509 3292
mp 13333 13510 3292
mp 13304 3292 3292
intro 13512
intro 13513
mp 13306 13511 13514
intro 13515
dne 13516
= 6134 2381
imp 13518 89
all 13519
imp 13520 89
= 292 51
= 51 292
spec 3987 292 3988
mp 6143 3292 3292
intro 13525
intro 13526
mp 6149 3292 13527
intro 13528
dne 13529
mp 6143 13524 13530
subst 6144 292 51 3292 6424
mp 13523 13531 13532
intro 13533
= 6134 636
imp 13535 89
all 13536
imp 13537 89
imp 875 13298
= 6134 5712
imp 13540 89
all 13541
imp 13542 89
= 6162 2970
imp 13544 89
all 13545
imp 13546 89
imp 12747 12755
imp 13547 13548
= 6257 17
imp 13550 89
all 13551
imp 13552 89
imp 2108 12868
imp 13553 13554
all 13555
spec 2114 292 3292
spec 13556 2992 13557
spec 13549 6485 13558
= 2992 2992
spec 13541 490 3292
mp 13560 13561 12766
intro 13562
mp 13543 13559 13563
mp 13300 13564 3292
spec 13539 292 13565
spec 92 292 3292
mp 13538 13566 13567
mp 13521 13568 3292
mp 13522 13534 13569
intro 13570
= 6485 6485
spec 13519 142 3292
refl 6485
law 13574
mp 13572 13573 13575
intro 13576
mp 13521 13571 13577
intro 13578
mp 13301 13517 13579
subst 2948 127 5 13580 10761
= 18 25
imp 7927 12526
imp 7929 1193
imp 13584 89
imp 13583 13585
imp 7896 12546
imp 13587 89
imp 13588 89
imp 272 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 12781 7280
imp 13598 89
imp 13599 89
imp 272 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 12794 2094
imp 12795 1068
imp 13610 89
imp 13609 13611
imp 13612 89
imp 12521 13613
imp 13608 13614
imp 13047 5444
imp 13616 89
imp 13617 89
imp 272 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 12628 9703
all 13627
all 13628
imp 13629 12648
imp 13630 89
imp 13631 89
imp 272 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 1969 12660
all 13641
imp 13642 2094
imp 13642 89
imp 13644 1068
imp 13645 89
imp 13643 13646
imp 13647 89
imp 13640 13648
imp 13626 13649
all 13650
= 59 5974
imp 13652 89
all 13653
imp 13654 89
imp 13655 302
all 13656
imp 13657 322
imp 13657 89
imp 13659 336
imp 13660 89
imp 13658 13661
imp 13662 89
imp 291 13663
imp 1965 13664
all 13665
all 13666
imp 13667 2040
imp 13668 89
imp 13669 89
imp 272 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 2062 13664
all 13679
all 13680
imp 13681 2082
imp 13682 89
imp 13683 89
imp 272 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 2571 2009
all 13693
imp 13694 2094
imp 13694 89
imp 13696 1068
imp 13697 89
imp 13695 13698
imp 13699 89
imp 13692 13700
imp 13678 13701
all 13702
all 13703
spec 2104 490 3292
spec 13704 142 13705
spec 13651 1 13706
spec 13615 17 13707
mp 13175 13708 3292
mp 13597 13709 3292
mp 13584 3292 3292
intro 13711
intro 13712
mp 13586 13710 13713
intro 13714
dne 13715
mp 7929 13716 3292
subst 1028 17 1 13717 10653
subst 13582 1 17 13718 10627
subst 13293 5 127 13581 13719
imp 1922 13298
all 13721
imp 13722 89
imp 13364 5424
all 13724
all 13725
= 779 13369
imp 13727 89
all 13728
imp 13729 89
+ 13374 127
= 17 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13730 13736
imp 13737 89
imp 13738 89
imp 13726 13739
imp 13740 89
imp 13741 89
imp 272 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 875 13413
all 13751
imp 13752 89
imp 13753 13292
imp 13750 13754
spec 12828 6485 12829
spec 13755 8 13756
mp 13255 13757 3292
imp 296 12586
all 13759
imp 409 12586
all 13761
imp 8054 13762
spec 2119 142 3292
spec 13763 490 13764
imp 13297 12586
all 13766
= 1238 2381
imp 13768 89
all 13769
imp 13770 89
= 1395 2708
imp 13772 89
all 13773
imp 13774 89
imp 13412 2106
all 13776
imp 13777 8054
imp 13775 13778
spec 8186 6485 8187
spec 13779 490 13780
= 6473 6485
spec 13769 292 3292
= 1 2381
subst 13784 6485 6473 6490 13575
mp 13782 13783 13785
intro 13786
mp 13771 13781 13787
imp 409 12660
all 13789
imp 8152 13790
spec 2119 490 3292
spec 13791 6485 13792
mp 13722 13793 3292
mp 13767 13788 13794
mp 13760 13765 13795
mp 7927 3292 13796
intro 13797
mp 13723 13758 13798
subst 13292 8 1269 13720 13799
mp 13221 3292 13800
intro 13801
s 18
= 13803 8285
= 13803 25
mp 13583 3292 3292
intro 13806
intro 13807
mp 13586 13710 13808
intro 13809
dne 13810
mp 7927 13811 3292
subst 1028 17 208 13812 10653
= 13803 1
+ 5 208
+ 17 6
= 1 13816
= 13816 1
= 13816 25
refl 13815
law 13820
subst 13819 208 257 4571 13821
subst 13818 10142 10878 10923 13822
subst 13817 13815 10878 13823 13821
= 13803 208
refl 9
law 13826
subst 13825 8 13 10915 13827
subst 13814 12837 12905 12938 13828
subst 13814 12905 10878 12921 13829
subst 13814 10878 13815 13824 13830
subst 13805 208 17 13813 13831
subst 13804 5 127 13581 13832
= 945 13267
imp 13834 89
all 13835
imp 13836 89
+ 13272 424
= 17 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13837 13843
imp 13844 89
imp 13845 89
imp 13264 13846
imp 13847 89
imp 13848 89
imp 272 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13752 13857
imp 13750 13858
spec 12981 6485 12982
spec 13859 8 13860
mp 13255 13861 3292
imp 409 13413
all 13863
imp 13777 13864
spec 2119 6485 3292
spec 13865 490 13866
imp 13760 89
imp 12794 13868
imp 13869 89
imp 13767 13870
imp 13870 13767
imp 13872 89
imp 13871 13873
imp 8054 89
imp 12755 13875
imp 13876 89
imp 13777 13877
imp 13877 13777
imp 13879 89
imp 13878 13880
imp 13881 89
spec 12876 142 12877
spec 13882 490 13883
mp 13872 3292 3292
intro 13885
intro 13886
mp 13874 13884 13887
intro 13888
dne 13889
= 6162 636
imp 13891 89
all 13892
imp 13893 89
mp 6158 3292 3292
intro 13895
intro 13896
mp 6160 3292 13897
intro 13898
dne 13899
spec 6157 1 13900
mp 875 13901 3292
mp 1538 13902 3292
subst 875 1 636 13903 3292
mp 13894 3292 13904
intro 13905
dne 13906
intro 13907
intro 13908
gen 13909
mp 12794 3292 13910
spec 13791 142 13792
mp 7927 13912 3292
mp 13760 13911 13913
intro 13914
mp 13870 13890 13915
mp 13767 13867 13916
mp 13722 13862 13917
subst 13292 9 1269 13833 13918
mp 13221 3292 13919
intro 13920
mp 7929 13802 13921
intro 13922
dne 13923
intro 13924
= 2864 13369
imp 13926 89
all 13927
imp 13928 89
+ 13374 2862
= 17 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
imp 13937 89
imp 13726 13938
imp 13939 89
imp 13940 89
imp 272 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 12792 13949
imp 13394 13950
= 779 5430
imp 13952 89
all 13953
imp 13954 89
+ 5435 127
= 17 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13955 13961
imp 13962 89
imp 13963 89
imp 13047 13964
imp 13965 89
imp 13966 89
imp 272 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13428 9703
all 13976
all 13977
= 2415 13433
imp 13979 89
all 13980
imp 13981 89
+ 13438 2413
= 17 13983
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 13982 13988
imp 13989 89
imp 13990 89
imp 13978 13991
imp 13992 89
imp 13993 89
imp 272 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 13975 14002
imp 13458 14003
all 14004
spec 14005 5 3292
spec 13951 1 14006
mp 13360 14007 3292
mp 13175 14008 3292
mp 13255 13925 14009
mp 13221 3292 14010
intro 14011
gen 14012
mp 13177 13182 14013
intro 14014
dne 14015
mp 13164 3292 14016
intro 14017
gen 14018
mp 13123 13128 14019
intro 14020
dne 14021
intro 14022
intro 14023
gen 14024
gen 14025
intro 14026
intro 14027
intro 14028
gen 14029
gen 14030
gen 14031
mp 2516 13097 14032
intro 14033
= 379 474
imp 14035 89
all 14036
imp 14037 89
= 1151 1177
imp 14039 89
all 14040
imp 14041 89
= 59 5762
imp 14043 89
all 14044
imp 14045 89
imp 14046 2106
all 14047
imp 494 2106
all 14049
imp 14048 14050
imp 14042 14051
imp 2108 8050
imp 7256 14053
all 14054
spec 2114 17 3292
spec 14055 69 14056
spec 14052 1 14057
= 69 69
spec 14036 5 3292
refl 69
law 14061
mp 14059 14060 14062
intro 14063
mp 14038 14058 14064
mp 2335 14065 3292
mp 2110 3292 14066
= 70 474
imp 14068 89
all 14069
imp 14070 89
= 379 1177
imp 14072 89
all 14073
imp 14074 89
imp 14048 2110
imp 14075 14076
imp 2108 14050
imp 6581 14078
all 14079
spec 2114 5 3292
spec 14080 69 14081
spec 14077 1 14082
= 5966 69
spec 14069 17 3292
= 1 474
spec 11493 5 11494
subst 14086 69 5966 14087 14062
mp 14084 14085 14088
intro 14089
mp 14071 14083 14090
mp 2335 14091 3292
mp 2108 14067 14092
intro 14093
intro 14094
mp 2339 3292 14095
imp 2333 300
imp 300 2333
imp 14098 89
imp 14097 14099
imp 409 7865
all 14101
imp 409 7925
all 14103
imp 14046 615
imp 615 14046
imp 14106 89
imp 14105 14107
imp 14108 89
imp 14104 14109
* 292 17
= 59 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 409
imp 409 14115
imp 14117 89
imp 14116 14118
imp 14119 89
imp 13762 14120
all 14121
spec 2328 127 3292
spec 14122 17 14123
spec 14110 1 14124
imp 300 7865
all 14126
imp 2110 2108
imp 1452 14128
spec 2114 1 3292
spec 2113 5 14130
spec 14129 127 14131
mp 409 14132 3292
imp 8050 14104
spec 2119 127 3292
spec 14134 5 14135
mp 2518 14136 3292
mp 14127 14133 14137
mp 14102 14125 14138
mp 14097 3292 3292
intro 14140
intro 14141
mp 14100 14139 14142
intro 14143
dne 14144
mp 2333 14145 3292
mp 300 10327 14146
mp 409 14147 3292
intro 14148
intro 14149
gen 14150
intro 14151
mp 2108 3292 3292
intro 14153
intro 14154
mp 2337 3292 14155
intro 14156
dne 14157
mp 2108 14152 14158
intro 14159
mp 2110 3292 3292
intro 14161
intro 14162
mp 2337 3292 14163
intro 14164
dne 14165
mp 2110 14160 14166
intro 14167
mp 2338 14168 3292
intro 14169
mp 2340 14096 14170
intro 14171
gen 14172
gen 14173
gen 14174
mp 2346 14034 14175
intro 14176
imp 2274 409
imp 409 2274
imp 14179 89
imp 14178 14180
= 59 2908
imp 14182 89
all 14183
imp 14184 89
imp 14185 300
imp 300 14185
imp 14187 89
imp 14186 14188
imp 14189 89
imp 14102 14190
= 59 161
imp 14192 89
all 14193
imp 14194 89
imp 14195 615
imp 615 14195
imp 14197 89
imp 14196 14198
imp 14199 89
imp 2117 14200
all 14201
spec 2317 5 3292
spec 14202 17 14203
spec 14191 1 14204
mp 2320 14205 3292
mp 14178 3292 3292
intro 14207
intro 14208
mp 14181 14206 14209
intro 14210
dne 14211
subst 1145 69 5966 14087 3292
mp 2274 14212 14213
intro 14214
mp 2321 3292 14215
= 70 163
imp 14217 89
all 14218
imp 14219 89
imp 1452 14220
spec 390 1 3292
spec 389 5 14222
spec 14221 17 14223
mp 409 14224 3292
subst 1145 5966 69 14088 14225
intro 14226
mp 2322 14216 14227
intro 14228
intro 14229
gen 14230
gen 14231
gen 14232
mp 2329 14177 14233
intro 14234
* 17 51
spec 53 17 3292
= 59 163
imp 14238 89
all 14239
imp 14240 89
imp 300 2293
imp 409 14242
all 14243
imp 14244 89
imp 2289 14245
imp 14246 89
imp 14247 89
imp 97 14248
imp 14249 89
= 55 127
imp 14251 89
all 14252
imp 14253 89
imp 615 2293
imp 300 14255
all 14256
imp 14257 89
imp 14254 14258
imp 14259 89
imp 14260 89
imp 2289 14261
imp 14262 89
* 142 51
= 59 14264
imp 14265 89
all 14266
imp 14267 89
imp 2333 14268
imp 14195 14269
imp 14263 14270
= 55 142
imp 14272 89
all 14273
imp 14274 89
imp 494 2293
imp 615 14276
all 14277
imp 14278 89
imp 14275 14279
imp 14280 89
imp 14281 89
imp 14254 14282
imp 14283 89
= 59 14236
imp 14285 89
all 14286
imp 14287 89
imp 2269 14288
imp 2274 14289
imp 14284 14290
all 14291
imp 296 615
imp 494 14293
all 14294
imp 14295 89
imp 2246 14296
imp 14297 89
imp 14298 89
imp 2250 14299
imp 14300 89
imp 2264 2274
imp 2269 14302
imp 14301 14303
all 14304
all 14305
spec 2281 1 3292
spec 2280 5 14307
spec 14306 51 14308
spec 14292 17 14309
spec 14271 1 14310
spec 2304 1 3292
spec 2303 5 14312
mp 2117 14313 3292
mp 14250 14311 14314
= 6574 70
spec 14239 17 3292
= 1 163
refl 70
law 14319
subst 14318 70 6574 11495 14320
mp 14316 14317 14321
intro 14322
mp 14241 14315 14323
mp 2309 14324 3292
subst 1145 14236 17 14237 14325
intro 14326
mp 2310 3292 14327
= 70 1149
imp 14329 89
all 14330
imp 14331 89
imp 4262 14332
spec 389 17 14222
spec 14333 5 14334
mp 300 14335 3292
intro 14336
mp 2311 14328 14337
intro 14338
intro 14339
gen 14340
gen 14341
gen 14342
mp 2318 14235 14343
intro 14344
spec 97 5 3292
mp 2289 3292 14346
mp 97 3292 5193
spec 2284 1 3292
spec 2283 51 14349
mp 409 10328 3292
mp 301 14350 14351
intro 14352
intro 14353
gen 14354
mp 2296 14348 14355
intro 14356
mp 2299 14347 14357
intro 14358
intro 14359
gen 14360
gen 14361
mp 2305 14345 14362
intro 14363
subst 1122 5 1 3292 4141
intro 14365
gen 14366
gen 14367
mp 2285 14364 14368
intro 14369
= 59 8762
imp 14371 89
all 14372
imp 14373 89
= 59 2911
imp 14375 89
all 14376
imp 14377 89
* 142 636
= 59 14379
imp 14380 89
all 14381
imp 14382 89
= 59 6473
imp 14384 89
all 14385
imp 14386 89
imp 14387 409
imp 14383 14388
all 14389
imp 14390 89
imp 14378 14391
imp 14392 89
imp 14393 89
imp 14374 14394
imp 14395 89
imp 14396 89
all 14397
= 59 8754
imp 14399 89
all 14400
imp 14401 89
imp 14402 2131
all 14403
imp 14404 89
imp 409 14405
imp 14406 89
imp 14407 89
imp 14383 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
* 5 142
spec 2226 14414 3292
spec 14413 8987 14415
= 70 2908
imp 14417 89
all 14418
imp 14419 89
= 379 2911
imp 14421 89
all 14422
imp 14423 89
= 379 8762
imp 14425 89
all 14426
imp 14427 89
mp 14393 3292 3292
intro 14429
intro 14430
mp 14395 3292 14431
intro 14432
dne 14433
mp 14390 3292 3292
intro 14435
intro 14436
mp 14392 14434 14437
intro 14438
dne 14439
spec 14389 17 14440
= 2260 2260
spec 14426 490 3292
refl 2260
law 14444
mp 14442 14443 14445
intro 14446
mp 14428 14441 14447
= 2265 2265
spec 14422 142 3292
refl 2265
law 14451
mp 14449 14450 14452
intro 14453
mp 14424 14448 14454
= 379 5910
imp 14456 89
all 14457
imp 14458 89
= 70 5910
imp 14460 89
all 14461
imp 14462 89
imp 1122 1847
imp 2156 14464
imp 1145 5811
imp 7256 14466
all 14467
spec 1585 17 3292
spec 14468 5 14469
spec 14465 2908 14470
= 379 6473
imp 14472 89
all 14473
imp 14474 89
= 379 14379
imp 14476 89
all 14477
imp 14478 89
= 59 2900
imp 14480 89
all 14481
imp 14482 89
imp 14483 300
imp 14402 14484
= 70 6473
imp 14486 89
all 14487
imp 14488 89
all 14485
imp 14490 89
imp 14489 14491
= 70 14379
imp 14493 89
all 14494
imp 14495 89
imp 14492 89
imp 14497 89
imp 14496 14498
mp 14497 3292 3292
intro 14500
intro 14501
mp 14499 3292 14502
intro 14503
dne 14504
mp 14490 3292 3292
intro 14506
intro 14507
mp 14492 14505 14508
intro 14509
dne 14510
spec 14485 17 14511
mp 14479 14512 3292
mp 14475 14513 3292
mp 383 14471 14514
= 59 6455
imp 14516 89
all 14517
imp 14518 89
* 10361 1
= 14520 1235
imp 14521 89
all 14522
imp 14523 89
imp 1145 14524
* 14111 1
= 14526 1393
imp 14527 89
all 14528
imp 14529 89
imp 1145 14530
all 14531
spec 2235 127 3292
spec 14532 1 14533
spec 14525 142 14534
imp 1922 296
imp 875 14536
= 1238 292
imp 14538 89
all 14539
imp 14540 89
all 14537
imp 14542 89
imp 14541 14543
= 1238 636
imp 14545 89
all 14546
imp 14547 89
imp 14544 89
imp 14549 89
imp 14548 14550
mp 14549 3292 3292
intro 14552
intro 14553
mp 14551 3292 14554
intro 14555
dne 14556
mp 14542 3292 3292
intro 14558
intro 14559
mp 14544 14557 14560
intro 14561
dne 14562
spec 14537 1 14563
* 1149 1
= 14565 14379
imp 14566 89
all 14567
imp 14568 89
imp 2186 89
imp 1361 89
imp 14524 1145
imp 14571 14572
imp 14530 1145
imp 5772 14574
all 14575
spec 2241 127 3292
spec 14576 1 14577
spec 14573 292 14578
mp 14570 14579 3292
= 1 1149
refl 379
law 14582
subst 14581 379 5 3292 14583
mp 14496 3292 3292
intro 14585
intro 14586
mp 14499 3292 14587
intro 14588
dne 14589
subst 14402 5 379 14584 14590
mp 14569 14580 14591
mp 1922 14564 14592
= 14565 6473
imp 14594 89
all 14595
imp 14596 89
spec 14573 490 14578
mp 14570 14598 3292
mp 14489 3292 3292
intro 14600
intro 14601
mp 14492 14505 14602
intro 14603
dne 14604
subst 14483 5 379 14584 14605
mp 14597 14599 14606
mp 296 14593 14607
mp 494 14535 14608
subst 14519 379 5 3292 14609
mp 14463 14515 14610
mp 14459 3292 14611
intro 14612
gen 14613
mp 1121 14455 14614
intro 14615
dne 14616
mp 14420 3292 14617
intro 14618
gen 14619
mp 14398 14416 14620
intro 14621
dne 14622
mp 2274 3292 14623
intro 14624
= 1 2270
= 8269 0
subst 14627 0 5 5219 7494
refl 5966
law 14629
subst 14626 5966 0 14628 14630
spec 102 1 3292
subst 1145 0 5966 14631 14632
mp 2274 3292 14633
intro 14634
mp 1565 14625 14635
intro 14636
dne 14637
intro 14638
intro 14639
intro 14640
gen 14641
gen 14642
gen 14643
gen 14644
gen 14645
mp 2282 14370 14646
intro 14647
spec 381 1 3292
= 142 208
imp 14650 89
all 14651
spec 213 127 3292
mp 14570 14653 3292
= 163 17
* 163 208
= 14656 235
* 161 208
* 127 208
= 14658 14659
= 161 127
imp 14660 14661
* 7179 208
= 14663 236
= 7179 5
imp 14664 14665
all 14666
spec 244 163 3292
spec 14667 17 14668
spec 14662 1 14669
* 161 1
= 14671 379
* 161 490
= 14673 1
* 1177 5
* 5762 17
= 14676 1
spec 5540 17 5541
subst 14677 161 2265 14678 3292
* 5 2908
= 1 14676
* 2908 5
* 5910 17
= 14683 1
* 127 14414
* 142 2260
= 14686 1
* 8987 142
* 2265 1
* 17 1151
= 14689 14690
* 163 1
* 127 59
= 14692 14693
all 14694
spec 86 5 3292
spec 14695 127 14696
spec 14691 142 14697
* 163 142
= 14673 5539
refl 14699
law 14701
subst 14700 163 8987 11891 14702
= 1 14673
* 142 70
= 14671 14705
spec 7175 5 7176
spec 14706 142 14707
subst 14704 14699 14685 14708 14702
subst 14687 14699 14688 14703 14709
subst 14687 14688 14680 14698 14710
* 127 1149
* 142 10361
= 14713 1151
spec 5540 5 5541
refl 14712
law 14716
subst 14714 1149 14414 14715 14717
spec 7210 5 7211
subst 14684 14712 14685 14718 14719
subst 14684 14685 14680 14711 14720
= 14676 6574
refl 14675
law 14723
subst 14722 1177 2908 7197 14724
subst 14677 14682 14680 14721 14725
subst 14681 14675 14680 14726 14724
subst 14674 14688 14680 14698 14703
subst 14674 14680 14675 14727 14728
subst 14674 14675 2265 14679 14729
subst 14672 142 208 3292 14730
mp 14657 14670 14731
mp 14655 3292 14732
intro 14733
gen 14734
mp 14652 14654 14735
intro 14736
dne 14737
mp 1142 14649 14738
intro 14739
mp 383 3292 14740
intro 14741
gen 14742
mp 2231 3292 14743
intro 14744
dne 14745
intro 14746
intro 14747
gen 14748
gen 14749
gen 14750
mp 2242 14648 14751
intro 14752
* 1177 1
= 14754 161
imp 14755 89
all 14756
imp 14757 89
spec 14756 1 3292
= 14675 1
* 127 70
* 142 163
= 14762 1151
refl 14761
law 14764
subst 14763 70 5 3292 14765
* 1 2270
= 1 14762
= 14762 1
* 127 6574
* 142 8987
= 14771 1
* 1 474
* 5 1177
= 14774 59
spec 11889 17 11890
refl 14773
law 14777
subst 14775 474 2270 14776 14778
* 8269 17
* 14414 1
* 5 1151
= 14781 14782
spec 86 1 3292
spec 85 127 14784
spec 14783 17 14785
* 379 17
* 1149 127
= 14788 8269
spec 11889 1 11890
refl 14787
law 14791
subst 14789 379 8269 14790 14792
= 1 14788
* 142 59
= 14565 14795
spec 7175 1 7176
spec 14796 17 14797
subst 14794 14787 14770 14798 14792
subst 14772 14787 14780 14793 14799
subst 14772 14780 14773 14786 14800
subst 14772 14773 14767 14779 14801
subst 14763 70 6574 11495 14765
subst 14769 14770 14767 14802 14803
subst 14768 14761 14767 14804 14765
* 2270 1
= 14682 1
* 17 8269
= 14685 1
* 6574 127
* 8987 1
* 5 379
= 14811 14812
spec 85 17 14784
spec 14813 127 14814
* 70 127
= 14699 5537
refl 14816
law 14818
subst 14817 70 6574 11495 14819
= 1 14699
all 14796
spec 86 17 3292
spec 14822 1 14823
spec 14694 127 14824
subst 14821 14816 14808 14825 14819
subst 14809 14816 14810 14820 14826
subst 14809 14810 14767 14815 14827
* 17 379
= 14712 379
refl 14829
law 14831
subst 14830 379 8269 14790 14832
* 2908 1
* 127 1151
= 14834 14835
spec 14822 127 14823
spec 14836 1 14837
subst 14807 14829 14808 14833 14838
subst 14807 14808 14767 14828 14839
= 14675 64
refl 2228
law 14842
subst 14841 474 2270 14776 14843
subst 14760 14806 14767 14840 14844
subst 14760 14767 14761 14805 14845
subst 14760 14761 163 14766 14846
mp 2229 14759 14847
intro 14848
mp 14758 3292 14849
intro 14850
gen 14851
mp 1144 3292 14852
intro 14853
dne 14854
intro 14855
gen 14856
gen 14857
gen 14858
mp 2236 14753 14859
intro 14860
= 25 17
imp 14862 89
all 14863
imp 14864 89
= 128 127
imp 14866 89
all 14867
imp 14868 89
imp 494 2131
all 14870
imp 14871 89
imp 409 14872
imp 14873 89
imp 14874 89
imp 615 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14869 14880
= 25 142
imp 14882 89
all 14883
imp 14884 89
imp 14885 2221
all 14886
spec 2224 5 3292
spec 14887 5 14888
spec 14881 1 14889
spec 107 5 3292
mp 14865 14890 14891
gen 14892
gen 14893
mp 2227 14861 14894
intro 14895
= 25 424
imp 14897 89
all 14898
imp 14899 89
imp 14900 2221
all 14901
all 14902
imp 2224 14903
all 14904
= 25 0
imp 14906 89
all 14907
imp 14908 89
imp 14909 2221
all 14910
all 14911
ind 2224
imp 300 2121
all 14914
imp 14915 89
imp 92 14916
imp 14917 89
imp 14918 89
imp 409 14919
imp 14920 89
spec 2219 1 3292
imp 300 300
imp 409 14923
all 14924
imp 14925 89
imp 4134 14926
imp 14927 89
imp 14928 89
imp 1145 14929
imp 14930 89
spec 1113 5 3292
mp 14909 14932 3292
subst 1047 5 0 14933 5218
spec 2129 1 3292
subst 14931 0 5 14934 14935
mp 14921 14922 14936
intro 14937
intro 14938
gen 14939
gen 14940
mp 14912 14913 14941
imp 994 1068
= 1030 17
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 541 14948
imp 14949 89
imp 611 14950
imp 14951 89
imp 14943 14952
imp 14953 89
imp 14954 89
all 14955
spec 1064 1 3292
spec 1063 5 14957
imp 2212 89
all 14959
imp 14960 89
imp 2179 89
all 14962
= 25 490
imp 14964 89
all 14965
imp 14966 89
imp 14967 2221
= 25 292
imp 14969 89
all 14970
imp 14971 89
imp 14972 2221
all 14973
spec 14974 1 3292
spec 14968 17 14975
= 7 675
imp 14977 89
all 14978
imp 14979 89
spec 393 1 3292
spec 392 127 14981
= 128 675
imp 14983 89
all 14984
imp 14985 89
imp 749 201
imp 2192 14987
spec 5606 17 5607
spec 14988 424 14989
mp 14951 3292 3292
intro 14991
intro 14992
mp 14953 3292 14993
intro 14994
dne 14995
imp 10640 89
= 2 127
imp 14998 89
all 14999
imp 15000 89
spec 3444 17 3445
spec 112 17 3292
mp 15001 15002 15003
subst 206 0 17 3292 3487
mp 994 3292 15005
intro 15006
mp 14997 15004 15007
mp 611 14996 15008
mp 541 3292 3292
intro 15010
intro 15011
mp 14949 15009 15012
intro 15013
dne 15014
mp 541 14990 15015
mp 14986 15016 3292
mp 14980 14982 15017
mp 489 14976 15018
imp 296 2163
all 15020
imp 15021 89
imp 615 15022
imp 15023 89
imp 15024 89
imp 494 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
spec 15028 1 3292
= 17 127
imp 1361 15032
+ 1238 127
= 15034 142
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 1176 15039
imp 15040 89
imp 1367 15041
imp 15042 89
imp 15033 15043
imp 15044 89
imp 296 409
imp 615 15046
all 15047
imp 15048 89
imp 494 15049
imp 15050 89
imp 15051 89
imp 300 15052
imp 15053 89
imp 15054 15027
imp 15045 15055
= 5 142
imp 5771 15057
+ 1395 17
= 15059 490
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 797 15064
imp 15065 89
imp 5778 15066
imp 15067 89
imp 15058 15068
imp 15069 89
imp 1922 409
imp 300 15071
all 15072
imp 15073 89
imp 296 15074
imp 15075 89
imp 15076 89
imp 409 15077
imp 15078 89
imp 1922 15046
all 15080
imp 15081 89
imp 494 15082
imp 15083 89
imp 15084 89
imp 296 15085
imp 15086 89
imp 15079 15087
imp 15070 15088
all 15089
= 292 0
imp 15091 2187
= 257 636
imp 15093 89
all 15094
imp 15095 89
+ 6134 17
= 15097 127
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 1965 15102
imp 15103 89
imp 15096 15104
imp 15105 89
imp 15092 15106
imp 15107 89
imp 875 409
imp 300 15109
all 15110
imp 15111 89
imp 1922 15112
imp 15113 89
imp 15114 89
imp 409 15115
imp 15116 89
imp 875 2140
all 15118
imp 15119 89
imp 300 15120
imp 15121 89
imp 15122 89
imp 1922 15123
imp 15124 89
imp 15117 15125
imp 15108 15126
all 15127
all 15128
spec 2217 127 3292
spec 15129 17 15130
spec 15090 5 15131
spec 15056 1 15132
mp 2204 15133 3292
mp 2179 15134 3292
mp 2212 15031 15135
intro 15136
mp 15030 3292 15137
intro 15138
gen 15139
mp 14963 15019 15140
intro 15141
dne 15142
mp 14961 3292 15143
intro 15144
gen 15145
mp 14956 14958 15146
intro 15147
dne 15148
mp 2221 3292 15149
intro 15150
subst 14931 0 5 5219 14935
mp 14921 14922 15152
intro 15153
mp 2221 3292 15154
intro 15155
mp 1565 15151 15156
intro 15157
dne 15158
intro 15159
gen 15160
gen 15161
intro 15162
gen 15163
mp 14905 14942 15164
mp 2225 14896 15165
intro 15166
imp 494 15046
all 15168
imp 15169 89
imp 494 15170
imp 15171 89
imp 15172 89
imp 615 15173
imp 15174 89
imp 15175 15027
imp 296 2131
all 15177
imp 15178 89
imp 409 15179
imp 15180 89
imp 15181 89
imp 494 15182
imp 15183 89
imp 300 15046
all 15185
imp 15186 89
imp 494 15187
imp 15188 89
imp 15189 89
imp 409 15190
imp 15191 89
imp 15184 15192
all 15193
spec 2151 17 3292
spec 15194 127 15195
spec 15176 1 15196
+ 142 1238
= 1312 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
+ 142 1393
+ 490 1395
= 15206 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15054 15175
imp 15214 15215
+ 490 6542
+ 127 6134
= 15217 15218
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 494 15071
all 15226
imp 15227 89
imp 296 15228
imp 15229 89
imp 15230 89
imp 615 15231
imp 15232 89
imp 15233 15079
imp 15225 15234
all 15235
+ 142 6498
+ 127 6162
= 15237 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 615 15109
all 15246
imp 15247 89
imp 1922 15248
imp 15249 89
imp 15250 89
imp 300 15251
imp 15252 89
imp 15253 15117
imp 15245 15254
all 15255
all 15256
spec 2184 127 3292
spec 15257 5 15258
spec 15236 17 15259
spec 15216 1 15260
imp 1361 1028
= 1381 142
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 1186 15267
imp 15268 89
imp 1367 15269
imp 15270 89
imp 15262 15271
imp 15272 89
+ 17 1393
= 15274 15207
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15273 15281
imp 995 2948
= 1049 490
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 249 15288
imp 15289 89
imp 366 15290
imp 15291 89
imp 15283 15292
imp 15293 89
+ 292 379
= 1133 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15294 15302
all 15303
spec 1228 17 3292
spec 15304 127 15305
spec 15282 5 15306
mp 2204 15307 3292
mp 15205 15261 15308
mp 2179 15309 3292
mp 2171 15197 15310
intro 15311
intro 15312
gen 15313
gen 15314
gen 15315
gen 15316
mp 2218 15167 15317
intro 15318
+ 127 69
+ 0 70
= 15320 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
spec 1147 1 3292
spec 1146 5 15329
= 1462 15321
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
+ 142 70
= 15320 15338
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
+ 142 163
+ 490 379
= 15346 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
+ 490 163
= 15355 1334
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
= 15346 1334
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15362 15369
imp 15354 15370
+ 490 1149
= 15372 1161
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
= 15372 1152
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 1159 15386
imp 15379 15387
all 15388
spec 1332 1 3292
spec 1331 5 15390
spec 15389 17 15391
spec 15371 0 15392
= 1133 15347
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15362 15400
spec 1171 1 3292
spec 1170 17 15402
spec 15401 5 15403
= 70 490
imp 15405 89
all 15406
imp 15407 89
+ 17 1395
= 1394 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 15362
imp 15408 15417
= 379 292
imp 15419 89
all 15420
imp 15421 89
+ 127 6542
+ 17 6134
= 15423 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 1159
imp 15422 15432
all 15433
spec 2161 1 3292
spec 2160 127 15435
spec 15434 17 15436
spec 15418 5 15437
mp 2168 3292 3292
intro 15439
intro 15440
mp 2170 3292 15441
intro 15442
dne 15443
mp 615 3292 3292
intro 15445
intro 15446
mp 2167 15444 15447
intro 15448
dne 15449
mp 615 15438 15450
mp 1255 15451 3292
mp 1470 15404 15452
mp 15345 15393 15453
spec 1267 1 3292
spec 1266 17 15455
mp 2170 3292 4597
intro 15457
dne 15458
mp 300 15456 15459
mp 15337 15454 15460
mp 15328 15330 15461
mp 409 3292 15462
mp 615 3292 15450
imp 296 300
imp 494 15465
all 15466
imp 15467 89
imp 15408 15468
imp 15469 89
imp 15470 89
imp 4262 15471
mp 15470 3292 3292
intro 15473
intro 15474
mp 15472 3292 15475
intro 15476
dne 15477
mp 15467 3292 3292
intro 15479
intro 15480
mp 15469 15478 15481
intro 15482
dne 15483
spec 15466 1 15484
+ 490 69
= 15486 15321
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
spec 1146 127 15329
= 15486 15338
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
+ 292 163
= 15502 15347
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
= 15502 1334
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15362 15516
imp 15509 15517
+ 636 1149
= 15519 1161
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
= 15519 1152
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 1159 15533
imp 15526 15534
all 15535
spec 1331 127 15390
spec 15536 17 15537
spec 15518 0 15538
+ 490 70
= 1462 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
spec 15401 127 15403
= 70 292
imp 15549 89
all 15550
imp 15551 89
= 15217 15424
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 15362
imp 15552 15560
= 379 636
imp 15562 89
all 15563
imp 15564 89
+ 127 6498
+ 17 6162
= 15566 15567
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 1159
imp 15565 15575
all 15576
spec 2160 142 15435
spec 15577 17 15578
spec 15561 127 15579
mp 494 15580 3292
+ 292 6542
= 15582 15424
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
+ 17 6542
+ 292 6134
= 15590 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 15589 15598
+ 17 6498
= 15600 15238
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15574 15607
all 15608
spec 1171 142 3292
spec 15609 127 15610
spec 15599 17 15611
mp 1403 15612 3292
mp 15214 15581 15613
mp 15547 15548 15614
mp 15501 15539 15615
mp 300 15456 3292
mp 15337 15616 15617
mp 15493 15494 15618
mp 615 15485 15619
mp 494 15620 3292
intro 15621
intro 15622
gen 15623
mp 2173 15464 15624
intro 15625
mp 2176 15463 15626
intro 15627
intro 15628
intro 15629
gen 15630
gen 15631
gen 15632
gen 15633
mp 2185 15319 15634
intro 15635
+ 127 1395
= 15206 15637
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
+ 142 6134
= 15217 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
+ 292 6498
+ 490 6162
= 15653 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
* 636 474
+ 490 15662
= 15663 15645
imp 15664 89
all 15665
imp 15666 89
spec 15659 69 3292
* 292 69
+ 142 15669
* 292 70
+ 127 15671
= 15670 15672
spec 15665 70 3292
= 15663 1
* 14111 5
+ 142 15676
* 636 127
* 15678 17
+ 490 15679
= 15680 1
+ 490 14111
= 15682 1
= 15206 1
+ 127 14526
* 15678 5
+ 142 15686
= 15687 1
* 17 292
* 1 15689
+ 15690 127
* 636 163
+ 142 15692
= 1 15693
= 15693 1
+ 127 15690
spec 10114 15690 10115
= 15693 143
= 15692 1
* 292 6574
* 636 8987
= 15701 1
* 1 14111
* 5 15678
= 15704 59
spec 6467 17 6468
refl 15703
law 15707
subst 15705 14111 15689 15706 15708
* 6488 17
* 5 636
* 15711 1
* 5 6134
= 15712 15713
spec 85 292 14784
spec 15714 17 15715
* 1395 17
* 6542 127
= 15718 8269
spec 6467 1 6468
refl 15717
law 15721
subst 15719 1395 6488 15720 15722
= 1 15718
spec 6502 1 6503
spec 6545 17 15725
subst 15724 15717 15700 15726 15722
subst 15702 15717 15710 15723 15727
subst 15702 15710 15703 15716 15728
subst 15702 15703 15690 15709 15729
= 15692 6134
refl 15671
law 15732
subst 15731 70 6574 11495 15733
subst 15699 15700 15690 15730 15734
refl 15672
law 15736
subst 15698 15671 15690 15735 15737
subst 15695 15696 15691 15697 15738
subst 15694 15672 15691 15739 15737
= 15687 143
= 15686 1
* 15689 1
* 5277 5
= 15744 1
* 17 6488
* 127 15711
= 15747 1
* 6574 292
spec 14813 292 14814
* 70 292
* 163 636
= 15752 6466
refl 15751
law 15754
subst 15753 70 6574 11495 15755
= 1 15752
spec 14694 292 14824
subst 15757 15751 15746 15758 15755
subst 15748 15751 15749 15756 15759
subst 15748 15749 15690 15750 15760
* 17 1395
* 127 6542
= 15763 379
refl 15762
law 15765
subst 15764 1395 6488 15720 15766
* 5277 1
* 127 6134
= 15768 15769
spec 14822 292 14823
spec 15770 1 15771
subst 15745 15762 15746 15767 15772
subst 15745 15746 15690 15761 15773
= 15686 64
refl 14526
law 15776
subst 15775 14111 15689 15706 15777
subst 15742 15743 15690 15774 15778
refl 15685
law 15780
subst 15741 14526 15690 15779 15781
subst 15688 15696 15691 15697 15782
subst 15688 15691 15672 15740 15783
+ 142 64
= 15206 15785
= 1 15678
refl 14111
law 15788
subst 15787 14111 490 3292 15789
refl 1248
law 15791
subst 15786 490 14111 15790 15792
subst 15684 15685 15672 15784 15793
subst 15683 1248 15672 15794 3292
+ 490 6574
= 15680 15796
refl 15677
law 15798
subst 15797 14111 490 3292 15799
subst 15681 1247 15672 15795 15800
* 5 15689
+ 15802 142
= 1 15680
+ 142 15802
spec 9802 15802 9803
= 15680 9800
= 15679 1
* 15689 5
* 5277 17
= 15810 1
* 5 292
* 17 15812
* 17 636
* 127 15814
= 15815 1
* 5966 292
= 14806 14829
spec 14695 17 14696
spec 15818 292 15819
* 69 292
* 474 636
= 15822 6466
refl 15821
law 15824
subst 15823 69 5966 14087 15825
= 1 15822
= 2228 14761
spec 14822 5 14823
spec 15828 292 15829
subst 15827 15821 15813 15830 15825
subst 15816 15821 15817 15826 15831
subst 15816 15817 15802 15820 15832
* 17 1393
* 636 17
* 127 15835
= 15836 379
spec 6467 5 6468
refl 15834
law 15839
subst 15837 1393 15812 15838 15840
spec 15770 5 15771
subst 15811 15834 15813 15841 15842
subst 15811 15813 15802 15833 15843
= 15679 6574
refl 15676
law 15846
subst 15845 14111 15689 15706 15847
subst 15808 15809 15802 15844 15848
subst 15807 15676 15802 15849 15799
subst 15681 15805 15803 15806 15850
subst 15804 15677 15803 15851 15799
= 15663 9800
= 15662 1
* 292 5966
* 636 2270
= 15856 1
* 5 14111
* 17 15678
= 15859 70
refl 15858
law 15861
subst 15860 14111 15689 15706 15862
* 15812 17
* 15814 1
* 17 6134
= 15865 15866
spec 14695 292 14696
spec 15867 17 15868
* 1393 17
* 15835 127
= 15871 8269
refl 15870
law 15873
subst 15872 1393 15812 15838 15874
= 1 15871
* 15835 1
* 636 70
= 15877 15878
spec 6502 5 6503
spec 15879 17 15880
subst 15876 15870 15855 15881 15874
subst 15857 15870 15864 15875 15882
subst 15857 15864 15858 15869 15883
subst 15857 15858 15802 15863 15884
= 15662 6134
refl 15669
law 15887
subst 15886 69 5966 14087 15888
subst 15854 15855 15802 15885 15889
refl 15670
law 15891
subst 15853 15669 15802 15890 15892
subst 15675 15805 15803 15806 15893
subst 15675 15803 15677 15852 15894
subst 15675 15677 15672 15801 15895
mp 15673 15674 15896
intro 15897
mp 15667 15668 15898
intro 15899
mp 15661 3292 15900
intro 15901
gen 15902
mp 1251 3292 15903
intro 15904
dne 15905
mp 15652 3292 15906
intro 15907
gen 15908
mp 1254 3292 15909
intro 15910
dne 15911
mp 15644 3292 15912
intro 15913
gen 15914
mp 2155 3292 15915
intro 15916
dne 15917
intro 15918
intro 15919
gen 15920
gen 15921
gen 15922
gen 15923
mp 2162 15636 15924
intro 15925
mp 2136 3292 3292
intro 15927
intro 15928
mp 2138 3292 15929
intro 15930
dne 15931
mp 2135 15932 7415
intro 15933
dne 15934
mp 409 3292 15935
mp 2138 3292 4597
intro 15937
dne 15938
mp 300 3292 15939
imp 615 300
imp 494 15941
all 15942
imp 15943 89
imp 1452 15944
imp 15945 89
imp 15946 89
imp 4262 15947
mp 15946 3292 3292
intro 15949
intro 15950
mp 15948 3292 15951
intro 15952
dne 15953
mp 15943 3292 3292
intro 15955
intro 15956
mp 15945 15954 15957
intro 15958
dne 15959
spec 15942 1 15960
mp 615 15961 3292
mp 300 15962 3292
intro 15963
intro 15964
gen 15965
mp 2142 15940 15966
intro 15967
mp 2145 15936 15968
intro 15969
intro 15970
gen 15971
gen 15972
gen 15973
mp 2152 15926 15974
intro 15975
mp 102 3292 14632
spec 92 1 3292
mp 92 3292 15978
gen 5154
mp 2123 15979 15980
intro 15981
mp 2126 15977 15982
intro 15983
gen 15984
mp 2130 15976 15985
intro 15986
intro 14351
intro 15988
gen 15989
intro 15990
gen 15991
gen 15992
mp 2120 15987 15993
intro 15994
imp 5811 1145
imp 15408 15996
spec 1585 1 3292
spec 1584 127 15998
spec 15997 17 15999
mp 615 16000 3292
mp 2156 16001 3292
mp 300 10327 16002
mp 409 16003 3292
intro 16004
intro 16005
gen 16006
intro 16007
intro 16008
gen 16009
gen 16010
gen 16011
mp 2115 15995 16012
intro 16013
= 12276 2068
imp 16015 89
all 16016
imp 16017 89
+ 2073 675
= 17 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16018 16024
imp 16025 89
imp 16026 89
imp 2065 16027
imp 16028 89
imp 16029 89
imp 272 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 2664 2650
imp 16039 89
imp 16040 89
imp 272 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 2761 119
imp 16049 16050
= 676 7899
imp 16052 89
all 16053
imp 16054 89
+ 7904 142
= 17 16056
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
imp 16055 16061
imp 16062 89
imp 16063 89
imp 7896 16064
imp 16065 89
imp 16066 89
imp 272 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 7924 119
imp 16075 16076
all 16077
imp 12151 119
imp 7950 16079
all 16080
all 16081
spec 2056 127 3292
spec 16082 183 16083
spec 16078 1 16084
spec 16051 6 16085
mp 2093 16086 3292
imp 2664 8097
imp 16088 89
imp 16089 89
imp 272 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
all 16096
imp 16097 89
imp 7867 16098
imp 8214 16099
imp 907 4225
all 16101
all 16102
imp 16103 958
imp 16104 89
imp 16105 89
imp 272 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 1924 16114
imp 9195 16115
all 16116
spec 973 127 3292
spec 16117 17 16118
spec 16100 5 16119
mp 2051 16120 3292
mp 2011 16121 3292
mp 16038 16087 16122
intro 16123
mp 2095 3292 16124
spec 16051 5 16085
mp 2093 16126 3292
imp 7869 2761
imp 8214 16128
imp 16103 927
imp 16130 89
imp 16131 89
imp 272 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 1926 16140
imp 9195 16141
all 16142
spec 942 127 3292
spec 16143 17 16144
spec 16129 5 16145
mp 2051 16146 3292
mp 2013 16147 3292
mp 7853 16127 16148
intro 16149
mp 2096 16125 16150
intro 16151
intro 16152
intro 16153
gen 16154
gen 16155
gen 16156
gen 16157
mp 2105 16014 16158
intro 16159
imp 2093 119
imp 7853 16161
all 16162
all 16163
imp 2055 16164
all 16165
imp 7690 7561
imp 16167 89
imp 16168 89
imp 272 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 7712 119
imp 16177 16178
all 16179
all 16180
ind 2055
imp 7739 206
spec 1960 17 3292
spec 16183 1 16184
mp 7712 16185 3292
subst 1068 1 0 16186 3315
spec 16183 5 16184
mp 16177 16188 3292
subst 1193 0 1 16187 16189
intro 16190
intro 16191
gen 16192
gen 16193
mp 16181 16182 16194
imp 7867 12526
imp 7869 1193
imp 16197 89
imp 16196 16198
imp 16199 89
imp 16200 89
imp 8214 16201
imp 16202 89
imp 16203 89
all 16204
imp 7927 209
imp 7929 119
imp 16207 89
imp 16206 16208
imp 16209 89
imp 16210 89
imp 13175 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 2761 16216
imp 7966 209
imp 7968 119
imp 16219 89
imp 16218 16220
imp 16221 89
imp 16222 89
imp 12151 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16140 16228
all 16229
spec 2026 127 3292
spec 16230 17 16231
spec 16217 5 16232
mp 7853 16233 3292
imp 13586 89
imp 16235 89
imp 13175 16236
imp 16237 89
imp 16238 89
all 16239
imp 12794 209
imp 12795 119
imp 16242 89
imp 16241 16243
imp 16244 89
imp 16245 89
imp 12792 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 7924 16251
imp 9706 1997
imp 16253 89
imp 16254 89
imp 272 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 9733 209
imp 9735 119
imp 16265 89
imp 16264 16266
imp 16267 89
imp 16268 89
imp 16263 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 10024 16274
all 16275
spec 2026 142 3292
spec 16276 127 16277
spec 16252 5 16278
mp 16049 16279 3292
= 127 17
mp 13586 3292 13713
intro 16282
dne 16283
mp 7929 16284 3292
subst 1028 17 1 16285 10653
= 4148 4230
imp 16287 89
all 16288
imp 16289 89
+ 4235 490
= 17 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16290 16296
imp 16297 89
imp 16298 89
imp 12781 16299
imp 16300 89
imp 16301 89
imp 272 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 12792 1193
imp 16310 16311
imp 13975 119
imp 13626 16313
all 16314
spec 16315 5 3292
spec 16312 1 16316
mp 7889 16317 3292
mp 13175 16318 3292
subst 1193 1 17 16286 16319
imp 7927 13302
imp 7929 1192
imp 16322 89
imp 16321 16323
mp 16322 3292 3292
intro 16325
intro 16326
mp 16324 3292 16327
intro 16328
dne 16329
mp 7929 16330 3292
subst 5538 5 17 16320 16331
mp 16281 3292 16332
intro 16333
mp 13586 3292 13808
intro 16335
dne 16336
mp 7927 16337 3292
subst 1028 17 208 16338 10653
= 183 208
subst 16340 5 1 16319 8274
subst 8305 208 17 16339 16341
mp 16321 3292 3292
intro 16343
intro 16344
mp 16324 3292 16345
intro 16346
dne 16347
mp 7927 16348 3292
subst 5538 6 17 16342 16349
mp 16281 3292 16350
intro 16351
mp 7929 16334 16352
intro 16353
dne 16354
intro 16355
mp 16235 3292 3292
intro 16357
intro 16358
mp 16237 3292 16359
intro 16360
dne 16361
mp 16235 16356 16362
intro 16363
mp 13175 3292 3292
intro 16365
intro 16366
mp 16237 3292 16367
intro 16368
dne 16369
mp 13175 16364 16370
intro 16371
mp 16238 16372 3292
mp 16281 3292 16373
intro 16374
gen 16375
mp 16240 16280 16376
intro 16377
dne 16378
intro 16379
mp 16200 3292 3292
intro 16381
intro 16382
mp 16202 3292 16383
intro 16384
dne 16385
mp 16200 16380 16386
intro 16387
mp 8214 3292 3292
intro 16389
intro 16390
mp 16202 3292 16391
intro 16392
dne 16393
mp 8214 16388 16394
intro 16395
mp 16203 16396 3292
mp 37 3292 16397
intro 16398
gen 16399
mp 16205 16234 16400
intro 16401
dne 16402
intro 16403
intro 16404
gen 16405
gen 16406
intro 16407
gen 16408
mp 16166 16195 16409
gen 16410
mp 2057 16160 16411
intro 16412
imp 16205 89
imp 7927 10636
= 127 1
imp 7929 16416
imp 16417 89
imp 16415 16418
imp 16419 89
imp 16420 89
imp 13175 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
* 677 17
s 16427
= 7 16428
imp 16429 89
all 16430
imp 16431 89
* 1 16428
+ 16433 5
= 127 16434
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 16432 16439
imp 16440 89
imp 16441 89
all 16442
= 490 284
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 282 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
all 16453
spec 461 5 3292
spec 16454 1 16455
spec 459 127 16456
imp 12794 14650
imp 12795 5538
imp 16459 89
imp 16458 16460
imp 16461 89
imp 16462 89
imp 12792 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
spec 16466 1 3292
= 142 265
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
imp 263 16474
imp 16475 89
= 292 284
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 282 16481
imp 16482 89
= 292 315
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 313 16488
imp 16489 89
imp 2573 16490
= 292 329
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 328 16496
imp 16497 89
imp 2575 16498
imp 16499 89
imp 16491 16500
imp 16501 89
imp 16483 16502
imp 2522 16503
all 16504
all 16505
= 184 2542
imp 16507 89
all 16508
imp 16509 89
+ 2547 17
= 142 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16518 89
imp 16506 16519
imp 16520 89
imp 16521 89
imp 16476 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
spec 13173 17 3292
s 7474
= 257 16529
imp 16530 89
all 16531
imp 16532 89
* 1 16529
+ 16534 0
= 127 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16533 16540
imp 16541 89
* 307 142
s 16543
= 306 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 6
= 490 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
imp 1971 16557
= 7 16544
imp 16559 89
all 16560
imp 16561 89
+ 16549 5
= 490 16563
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 16562 16568
imp 16569 89
imp 1973 16570
imp 16571 89
imp 16558 16572
imp 16573 89
imp 861 16574
imp 1965 16575
all 16576
all 16577
imp 16578 16442
imp 16579 89
imp 16580 89
imp 16542 16581
imp 16582 89
spec 16525 5 3292
mp 16542 3292 3292
= 779 2626
imp 16586 89
all 16587
imp 16588 89
= 7 506
imp 16590 89
all 16591
imp 16592 89
* 1 506
+ 16594 5
= 292 16595
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 16593 16600
imp 16601 89
* 944 490
s 16603
= 306 16604
imp 16605 89
all 16606
imp 16607 89
* 1 16604
+ 16609 6
= 292 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16608 16615
imp 16616 89
imp 13694 16617
= 7 16604
imp 16619 89
all 16620
imp 16621 89
+ 16609 5
= 292 16623
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16622 16628
imp 16629 89
imp 13696 16630
imp 16631 89
imp 16618 16632
imp 16633 89
imp 16602 16634
imp 16589 16635
* 307 292
s 16637
= 306 16638
imp 16639 89
all 16640
imp 16641 89
* 1 16638
+ 16643 6
= 636 16644
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 16642 16649
imp 16650 89
imp 4218 16651
= 7 16638
imp 16653 89
all 16654
imp 16655 89
+ 16643 5
= 636 16657
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 16656 16662
imp 16663 89
imp 4220 16664
imp 16665 89
imp 16652 16666
imp 16667 89
imp 645 16668
imp 7893 16669
all 16670
spec 16671 5 3292
spec 16636 1 16672
+ 636 1
= 16674 2058
imp 16675 89
all 16676
imp 16677 89
= 779 804
imp 16679 89
all 16680
imp 16681 89
+ 804 1
= 16683 5
imp 16684 89
all 16685
imp 16686 89
imp 16687 5603
imp 16682 16688
= 676 17
imp 16690 89
all 16691
imp 16692 89
= 676 5
imp 16694 89
all 16695
imp 16696 89
imp 123 16697
imp 16693 16698
all 16699
spec 140 6 3292
spec 16700 292 16701
spec 16689 903 16702
mp 1965 16703 3292
spec 117 292 3292
mp 16678 16704 16705
mp 2062 16673 16706
mp 861 16707 3292
intro 16708
intro 16709
gen 16710
gen 16711
mp 16578 3292 16712
mp 16441 16713 3292
intro 16714
mp 16580 16585 16715
intro 16716
mp 16583 16584 16717
intro 16718
mp 16527 16528 16719
intro 16720
mp 13175 3292 16721
* 2066 17
s 16723
= 306 16724
imp 16725 89
all 16726
imp 16727 89
* 1 16724
+ 16729 6
= 127 16730
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 16728 16735
imp 16736 89
= 676 16724
imp 16738 89
all 16739
imp 16740 89
+ 16729 142
= 127 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16741 16747
imp 16748 89
* 2634 127
s 16750
= 4148 16751
imp 16752 89
all 16753
imp 16754 89
* 1 16751
+ 16756 490
= 142 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16755 16762
imp 16763 89
= 7 16751
imp 16765 89
all 16766
imp 16767 89
+ 16756 5
= 142 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16768 16774
imp 16775 89
imp 16776 5538
imp 16764 16777
* 7897 142
s 16779
= 184 16780
imp 16781 89
all 16782
imp 16783 89
* 1 16780
+ 16785 17
= 490 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16784 16791
imp 16792 89
= 7 16780
imp 16794 89
all 16795
imp 16796 89
+ 16785 5
= 490 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16797 16803
imp 16804 89
imp 16805 119
imp 16793 16806
all 16807
= 184 506
imp 16809 89
all 16810
imp 16811 89
+ 16594 17
= 292 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16812 16818
imp 16819 89
imp 16602 119
imp 16820 16821
all 16822
all 16823
= 636 580
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 578 16829
imp 16830 89
= 636 731
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 730 16836
imp 16837 89
imp 16838 119
imp 16831 16839
all 16840
all 16841
all 16842
spec 744 17 3292
spec 16843 5 16844
spec 16824 675 16845
spec 16808 127 16846
spec 16778 208 16847
mp 16749 16848 3292
imp 7927 16737
= 7 16724
imp 16851 89
all 16852
imp 16853 89
+ 16729 5
= 127 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16854 16860
imp 16861 89
imp 7929 16862
imp 16863 89
imp 16850 16864
= 4148 677
imp 16866 89
all 16867
imp 16868 89
= 5330 903
imp 16870 89
all 16871
imp 16872 89
* 903 127
s 16874
= 7 16875
imp 16876 89
all 16877
imp 16878 89
* 1 16875
+ 16880 5
= 142 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 16879 16886
imp 16887 89
= 306 16751
imp 16889 89
all 16890
imp 16891 89
+ 16756 6
= 142 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16892 16898
imp 16899 89
imp 12794 16900
imp 12795 16776
imp 16902 89
imp 16901 16903
imp 16904 89
imp 16888 16905
imp 16873 16906
imp 2062 16575
all 16908
spec 16909 142 3292
spec 16907 1 16910
spec 107 675 3292
mp 16869 16911 16912
mp 16441 16913 3292
mp 16850 3292 3292
intro 16915
intro 16916
mp 16865 16914 16917
intro 16918
dne 16919
mp 7927 16920 3292
mp 16737 16849 16921
intro 16922
mp 16415 3292 16923
spec 16778 1 16847
mp 16749 16925 3292
mp 16863 3292 3292
intro 16927
intro 16928
mp 16865 16914 16929
intro 16930
dne 16931
mp 7929 16932 3292
mp 16862 16926 16933
intro 16934
mp 16417 16924 16935
intro 16936
mp 16420 16722 16937
intro 16938
mp 16423 16469 16939
intro 16940
mp 16468 3292 16941
intro 16942
gen 16943
mp 16443 16457 16944
intro 16945
dne 16946
intro 16947
mp 926 3292 3292
intro 16949
intro 16950
mp 928 3292 16951
intro 16952
dne 16953
mp 926 16948 16954
intro 16955
mp 910 3292 3292
intro 16957
intro 16958
mp 928 3292 16959
intro 16960
dne 16961
mp 910 16956 16962
intro 16963
mp 929 3292 3292
intro 16965
intro 16966
mp 931 3292 16967
intro 16968
dne 16969
mp 929 16964 16970
intro 16971
mp 272 3292 3292
intro 16973
intro 16974
mp 931 3292 16975
intro 16976
dne 16977
mp 272 16972 16978
intro 16979
mp 932 16980 3292
mp 16426 3292 16981
intro 16982
gen 16983
mp 934 3292 16984
intro 16985
dne 16986
mp 16414 3292 16987
intro 16988
gen 16989
mp 937 3292 16990
intro 16991
dne 16992
intro 16993
gen 16994
gen 16995
gen 16996
mp 2027 16413 16997
intro 16998
= 676 16529
imp 17000 89
all 17001
imp 17002 89
+ 16534 142
= 127 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 17003 17009
imp 17010 89
= 7 16529
imp 17012 89
all 17013
imp 17014 89
+ 16534 5
= 127 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17015 17021
imp 17022 89
imp 17023 16416
imp 17011 17024
s 8290
= 184 17026
imp 17027 89
all 17028
imp 17029 89
* 1 17026
+ 17031 17
= 142 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17030 17037
imp 17038 89
= 7 17026
imp 17040 89
all 17041
imp 17042 89
+ 17031 5
= 142 17044
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 17043 17049
imp 17050 89
imp 17051 119
imp 17039 17052
all 17053
= 292 580
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 578 17059
imp 17060 89
= 292 731
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 730 17066
imp 17067 89
imp 17068 119
imp 17061 17069
all 17070
all 17071
all 17072
spec 744 5 3292
spec 17073 1 17074
spec 742 0 17075
spec 17054 17 17076
spec 17025 0 17077
mp 1946 17078 3292
mp 272 17079 3292
intro 17080
mp 1946 3292 3292
intro 17082
intro 17083
mp 1948 3292 17084
intro 17085
dne 17086
mp 1946 17081 17087
intro 17088
mp 1934 3292 3292
intro 17090
intro 17091
mp 1948 3292 17092
intro 17093
dne 17094
mp 1934 17089 17095
intro 17096
mp 1949 3292 3292
intro 17098
intro 17099
mp 1951 3292 17100
intro 17101
dne 17102
mp 1949 17097 17103
intro 17104
mp 1951 3292 16975
intro 17106
dne 17107
mp 272 17105 17108
intro 17109
mp 1952 17110 3292
mp 994 3292 17111
intro 17112
gen 17113
mp 1954 3292 17114
intro 17115
dne 17116
mp 995 3292 17117
intro 17118
gen 17119
mp 1957 3292 17120
intro 17121
dne 17122
intro 17123
gen 17124
gen 17125
mp 1961 16999 17126
intro 17127
+ 259 1
= 17129 69
imp 17130 89
all 17131
imp 17132 89
= 7 259
imp 17134 89
all 17135
imp 17136 89
= 184 16529
imp 17138 89
all 17139
imp 17140 89
+ 16529 1
= 17142 5
imp 17143 89
all 17144
imp 17145 89
imp 17146 201
imp 17141 17147
s 55
spec 5606 17149 5607
spec 17148 59 17150
= 208 17149
spec 11285 17149 11286
= 1 259
= 259 1
= 259 208
spec 56 1 3292
refl 17149
law 17158
subst 17156 55 1 17157 17159
subst 17155 208 3327 4570 17160
subst 17155 3327 257 4551 17161
subst 17154 17149 257 17162 17159
subst 4525 257 17149 17163 4571
mp 17152 17153 17164
mp 17137 17151 17165
= 980 69
imp 17167 89
all 17168
imp 17169 89
= 17142 474
imp 17171 89
all 17172
imp 17173 89
= 1001 5
imp 17175 89
all 17176
imp 17177 89
imp 17178 17146
imp 17174 17179
+ 17026 1
= 17181 17
imp 17182 89
all 17183
imp 17184 89
= 17181 5
imp 17186 89
all 17187
imp 17188 89
imp 123 17189
imp 17185 17190
all 17191
spec 140 17149 3292
spec 17192 59 17193
spec 17180 59 17194
= 17142 163
imp 17196 89
all 17197
imp 17198 89
imp 123 17199
imp 366 17200
imp 2350 17201
= 17142 1149
imp 17203 89
all 17204
imp 17205 89
imp 123 17206
imp 366 17207
imp 2947 17208
all 17209
all 17202
all 17211
spec 1681 51 3292
spec 17212 5 17213
spec 17210 1 17214
spec 17202 1 17215
mp 1660 17216 4547
mp 206 3292 3488
intro 17218
mp 3442 3448 17219
mp 370 17217 17220
spec 107 1 3292
mp 107 17221 17222
mp 17133 17195 17223
= 59 59
= 69 1
imp 17226 17178
spec 125 59 3292
spec 17227 59 17228
mp 17225 17229 7398
mp 17170 17224 17230
mp 17133 17166 17231
intro 17232
intro 17233
gen 17234
gen 17235
mp 1918 17128 17236
intro 17237
spec 1770 1 3292
mp 1526 17239 3292
subst 409 5 1066 3292 3292
mp 1103 17240 17241
intro 17242
intro 17243
intro 17244
gen 17245
gen 17246
mp 1910 17238 17247
intro 17248
all 3321
imp 17250 89
spec 1889 1 3292
spec 1888 51 17252
mp 1527 3292 3292
intro 17254
intro 17255
mp 1530 3405 17256
intro 17257
dne 17258
imp 3985 89
mp 1541 3292 3292
intro 17261
intro 17262
mp 1543 3292 17263
intro 17264
dne 17265
spec 1540 1066 17266
mp 1099 4118 3292
mp 1103 17267 17268
mp 1750 3292 3292
intro 17270
intro 17271
mp 1760 3292 17272
intro 17273
dne 17274
mp 1750 3989 17275
mp 3986 17276 3994
intro 17277
mp 17260 17269 17278
subst 1755 1066 1 17279 3993
mp 1755 3292 17280
intro 17281
mp 1498 17259 17282
mp 1526 17253 17283
mp 17251 17284 3362
intro 17285
intro 17286
gen 17287
mp 1904 17249 17288
intro 17289
imp 501 89
mp 1810 3292 3292
intro 17292
intro 17293
mp 1812 3292 17294
intro 17295
dne 17296
imp 413 405
spec 221 5 3292
spec 17298 17 17299
mp 17291 17300 3292
mp 132 17297 17301
subst 1068 1 0 17302 3315
subst 1099 0 1 17303 4059
mp 1099 3292 17304
intro 17305
= 128 142
imp 17307 89
all 17308
imp 17309 89
imp 17310 498
imp 147 206
imp 17312 89
imp 17311 17313
imp 17314 89
imp 17315 1099
= 127 1522
imp 17317 89
all 17318
imp 17319 89
imp 17320 1775
imp 1775 17320
imp 17322 89
imp 17321 17323
imp 17324 89
all 17316
imp 17326 17325
imp 17325 17326
imp 17328 89
imp 17327 17329
imp 14967 486
= 9800 17
imp 17332 89
all 17333
imp 17334 89
imp 17335 206
imp 17336 89
imp 17331 17337
imp 17338 89
imp 17339 1099
all 17340
= 142 1522
imp 17342 89
all 17343
imp 17344 89
imp 17345 1526
imp 1526 17345
imp 17347 89
imp 17346 17348
imp 17349 89
imp 17341 17350
imp 17350 17341
imp 17352 89
imp 17351 17353
imp 17354 89
imp 489 17355
spec 1885 17 3292
spec 17356 5 17357
mp 501 17358 3292
mp 17328 3292 3292
intro 17360
intro 17361
mp 17330 17359 17362
intro 17363
dne 17364
mp 17321 3292 3743
mp 17322 17366 3743
intro 17367
mp 17325 17365 17368
spec 17316 1 17369
mp 1813 17370 3292
mp 1099 3292 17371
intro 17372
mp 17291 17306 17373
intro 17374
dne 17375
intro 17376
gen 17377
intro 17378
intro 17379
gen 17380
gen 17381
mp 1890 17290 17382
intro 17383
imp 1831 89
imp 17385 1775
imp 1775 17385
imp 17387 89
imp 17386 17388
spec 1531 5 3292
mp 17387 3292 3292
intro 17391
intro 17392
mp 17389 17390 17393
intro 17394
dne 17395
mp 1775 17396 3292
imp 14885 402
= 143 17
imp 17399 89
all 17400
imp 17401 89
imp 17402 206
imp 17403 89
imp 17398 17404
imp 17405 89
imp 17406 1099
all 17407
imp 4086 1099
imp 1099 4086
imp 17410 89
imp 17409 17411
imp 17412 89
imp 17408 17413
imp 17413 17408
imp 17415 89
imp 17414 17416
imp 17417 89
imp 405 17418
spec 1866 5 3292
spec 17419 1 17420
mp 219 17421 3292
mp 1860 3292 3292
intro 17423
intro 17424
mp 1863 17422 17425
intro 17426
dne 17427
mp 1859 17428 3292
mp 1833 3292 3292
intro 17430
intro 17431
mp 1835 17429 17432
intro 17433
dne 17434
mp 1099 17435 3292
mp 1831 17397 17436
intro 17437
mp 1498 17259 17438
intro 17439
mp 1874 3292 17440
mp 17386 3292 3292
intro 17442
intro 17443
mp 17389 17390 17444
intro 17445
dne 17446
mp 1526 3411 3292
mp 1832 3292 3292
intro 17449
intro 17450
mp 1835 17429 17451
intro 17452
dne 17453
mp 1831 17454 3292
mp 1099 17448 17455
intro 17456
mp 17385 17447 17457
intro 17458
mp 1875 17441 17459
intro 17460
intro 17461
mp 1879 3292 17462
mp 1861 3292 3292
intro 17464
intro 17465
mp 1863 17422 17466
intro 17467
dne 17468
spec 1872 1 3292
mp 1868 3292 3292
intro 17471
intro 17472
mp 1871 17470 17473
intro 17474
dne 17475
mp 1831 17397 3292
intro 17477
mp 1875 3292 3292
intro 17479
intro 17480
mp 1877 3292 17481
intro 17482
dne 17483
mp 1526 17484 3292
mp 1775 17478 17485
intro 17486
mp 1797 17476 17487
intro 17488
mp 1832 3292 17489
imp 1775 89
imp 17491 1831
imp 1831 17491
imp 17493 89
imp 17492 17494
spec 1872 5 3292
mp 17492 3292 3292
intro 17497
intro 17498
mp 17495 17496 17499
intro 17500
dne 17501
mp 1099 17448 3292
intro 17503
mp 1874 3292 3292
intro 17505
intro 17506
mp 1877 3292 17507
intro 17508
dne 17509
mp 1775 17510 3292
mp 1526 17504 17511
intro 17512
mp 17491 17502 17513
intro 17514
mp 1833 17490 17515
intro 17516
mp 1836 17469 17517
intro 17518
mp 1880 17463 17519
intro 17520
intro 17521
gen 17522
gen 17523
mp 1886 17384 17524
intro 17525
mp 1498 17259 3292
mp 1526 3292 17527
intro 17528
dne 17529
intro 17530
mp 1868 3292 17531
intro 17504
mp 1869 17532 17533
intro 17534
gen 17535
mp 1873 17526 17536
intro 17537
imp 17406 89
all 17539
imp 17540 89
spec 1817 5 3292
spec 17541 1 17542
imp 4086 1831
imp 1831 4086
imp 17545 89
imp 17544 17546
imp 17547 89
+ 142 1507
+ 127 1078
= 17549 17550
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17557 17548
imp 17548 17557
imp 17559 89
imp 17558 17560
+ 490 1507
= 17562 1820
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
= 142 1095
imp 17570 89
all 17571
imp 17572 89
imp 17573 1099
imp 1099 17573
imp 17575 89
imp 17574 17576
imp 17577 89
imp 17569 17578
imp 17578 17569
imp 17580 89
imp 17579 17581
imp 17582 89
spec 1842 17 3292
spec 17583 5 17584
mp 17558 3292 3292
intro 17586
intro 17587
mp 17561 17585 17588
intro 17589
dne 17590
+ 142 1078
= 1819 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
= 17549 1820
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
+ 17 1507
= 17607 17592
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17606 17614
= 17607 17550
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 1827 17622
all 17623
spec 1171 1066 3292
spec 17624 5 17625
spec 17615 17 17626
imp 17599 1103
imp 1103 17599
imp 17629 89
imp 17628 17630
+ 490 1078
= 17549 17632
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 1103
imp 1103 17639
imp 17641 89
imp 17640 17642
imp 17643 89
imp 498 17644
= 17562 17550
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 1103
imp 1103 17652
imp 17654 89
imp 17653 17655
imp 17656 89
imp 133 17657
all 17658
imp 17557 1103
imp 1103 17557
imp 17661 89
imp 17660 17662
imp 17663 89
imp 120 17664
all 17665
all 17666
spec 1856 1066 3292
spec 17667 5 17668
spec 17659 17 17669
spec 17645 1 17670
mp 1809 3292 3292
intro 17672
intro 17673
mp 1812 3292 17674
intro 17675
dne 17676
mp 501 17677 3292
mp 216 17671 17678
mp 17629 3292 3292
intro 17680
intro 17681
mp 17631 17679 17682
intro 17683
dne 17684
spec 17316 1 3292
mp 1813 17686 3292
mp 1099 4118 17687
mp 1103 17685 17688
mp 17599 17627 17689
mp 17557 17591 17690
mp 17548 3292 17691
intro 17692
gen 17693
mp 1815 17543 17694
intro 17695
dne 17696
intro 17697
mp 1860 3292 17698
mp 17628 3292 3292
intro 17700
intro 17701
mp 17631 17679 17702
intro 17703
dne 17704
= 17607 17632
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17569 17712
spec 17624 17 17625
spec 17713 5 17714
mp 17559 3292 3292
intro 17716
intro 17717
mp 17561 17585 17718
intro 17719
dne 17720
mp 17548 17721 3292
mp 17557 17715 17722
mp 17599 17705 17723
mp 1103 4633 17724
intro 17725
gen 17726
intro 17727
mp 1861 17699 17728
intro 17729
intro 17730
gen 17731
gen 17732
mp 1867 17538 17733
intro 17734
+ 148 1238
= 1247 17736
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 1847
imp 1847 17743
imp 17745 89
imp 17744 17746
+ 490 17
+ 17748 1395
= 1394 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 5811
imp 5811 17756
imp 17758 89
imp 17757 17759
imp 17760 89
+ 1269 6134
= 15423 17762
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 12301
imp 12301 17769
imp 17771 89
imp 17770 17772
imp 17773 89
all 17774
spec 1284 127 3292
spec 17775 17 17776
spec 17761 1 17777
mp 17744 3292 3292
intro 17779
intro 17780
mp 17747 17778 17781
intro 17782
dne 17783
= 1 150
refl 25
law 17786
subst 17785 25 5 3292 17787
subst 15416 5 25 17788 3292
mp 17743 17784 17789
intro 17790
mp 1848 3292 17791
mp 17745 3292 3292
intro 17793
intro 17794
mp 17747 17778 17795
intro 17796
dne 17797
mp 1847 17798 3292
subst 15416 25 5 3292 17799
intro 17800
mp 1849 17792 17801
intro 17802
intro 17803
gen 17804
gen 17805
gen 17806
gen 17807
mp 1857 17735 17808
intro 17809
+ 0 1078
= 17607 17811
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 17818 1103
spec 1147 1066 3292
spec 17819 1 17820
= 1819 17811
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17606 1827
imp 17599 17829
imp 1827 17606
imp 17557 17831
all 17832
all 17833
spec 1332 1066 3292
spec 17834 1 17835
spec 17833 5 17836
spec 17830 0 17837
spec 17615 1 17626
mp 1827 17839 3292
mp 17622 17838 17840
imp 1103 17818
spec 1267 1066 3292
spec 17842 5 17843
imp 1831 4105
imp 4105 1831
imp 17846 89
imp 17845 17847
spec 1108 5 3292
mp 17845 3292 3292
intro 17850
intro 17851
mp 17848 17849 17852
intro 17853
dne 17854
mp 1831 17855 3292
mp 4105 17844 17856
mp 17828 17841 17857
mp 17818 17821 17858
mp 1103 4633 17859
intro 17860
mp 1832 3292 17861
mp 17846 3292 3292
intro 17863
intro 17864
mp 17848 17849 17865
intro 17866
dne 17867
spec 17819 5 17820
imp 1827 17569
imp 17652 17870
all 17871
spec 17834 5 17835
spec 17872 1 17873
spec 17832 0 17874
spec 17624 1 17625
spec 17623 5 17876
mp 17622 17877 17840
mp 1827 17875 17878
spec 17842 1 17843
mp 1103 17880 17268
mp 17818 17879 17881
mp 17828 17869 17882
mp 4105 17868 17883
intro 17884
mp 1833 17862 17885
intro 17886
intro 17887
mp 1837 3292 17888
+ 51 1507
= 17890 1820
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
+ 51 1078
= 1819 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
= 17549 17898
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17897 17606
imp 17912 17913
spec 17872 51 17873
spec 17914 1 17915
imp 1067 1047
= 1079 127
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 1077 17922
imp 17923 89
imp 1073 17924
imp 17925 89
imp 17917 17926
imp 17927 89
imp 17928 89
all 17929
imp 1482 89
all 17931
imp 17932 89
spec 1064 5 3292
spec 17933 1066 17934
imp 1067 1028
= 1079 142
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
imp 1077 17941
imp 17942 89
imp 1073 17943
imp 17944 89
imp 17936 17945
imp 17946 89
imp 17947 301
imp 4086 89
all 17948
imp 17949 17950
imp 17950 17949
imp 17952 89
imp 17951 17953
spec 1505 17 3292
mp 17951 3292 3292
intro 17956
intro 17957
mp 17954 17955 17958
intro 17959
dne 17960
mp 17949 17961 3292
spec 17948 1 17962
mp 17928 17963 3292
spec 17623 17 17876
imp 17947 17712
spec 15304 1066 15305
spec 17966 1 17967
mp 17928 17968 3292
mp 17614 17965 17969
subst 17569 1 51 17964 17970
mp 17912 3292 17971
intro 17972
gen 17973
mp 17930 17935 17974
intro 17975
dne 17976
mp 17905 17916 17977
= 17607 17898
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
spec 17623 51 17876
imp 1090 89
all 17987
spec 1063 1066 14957
imp 17928 301
all 17990
imp 17385 17991
imp 17991 17385
imp 17993 89
imp 17992 17994
spec 1505 5 3292
mp 17992 3292 3292
intro 17997
intro 17998
mp 17995 17996 17999
intro 18000
dne 18001
mp 17545 3292 3292
intro 18003
intro 18004
mp 17547 3292 18005
intro 18006
dne 18007
mp 1831 18008 3292
mp 4086 3292 18009
intro 18010
mp 17385 18002 18011
spec 17990 1 18012
mp 1090 18013 3292
imp 17928 17614
imp 1482 15400
all 18016
spec 1228 5 3292
spec 18017 1066 18018
spec 18015 1 18019
mp 1090 18020 3292
mp 17622 17877 18021
subst 17606 1 51 18014 18022
mp 17905 3292 18023
intro 18024
gen 18025
mp 17988 17989 18026
intro 18027
dne 18028
mp 17985 17986 18029
mp 17897 17978 18030
mp 1827 3292 18031
intro 18032
+ 0 1507
= 18034 1820
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
= 17549 17811
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18041 17606
imp 18048 18049
spec 17872 0 17873
spec 18050 1 18051
mp 17828 18052 17857
spec 17623 0 17876
mp 1835 3292 17451
intro 18055
dne 18056
mp 1831 18057 3292
mp 1099 4118 18058
mp 1103 17880 18059
mp 17818 18054 18060
mp 18041 18053 18061
mp 1827 3292 18062
intro 18063
mp 17385 18033 18064
intro 18065
dne 18066
intro 18067
mp 1838 17889 18068
intro 18069
gen 18070
gen 18071
mp 1843 17810 18072
intro 18073
spec 17298 1 17299
mp 215 18075 3292
imp 17315 89
all 18077
imp 18078 89
spec 18077 1 3292
mp 1809 3292 3743
mp 132 3292 3292
intro 18082
dne 18083
intro 18084
mp 1810 18081 18085
intro 18086
mp 1813 18080 18087
intro 18088
mp 18079 3292 18089
intro 18090
gen 18091
mp 218 18076 18092
intro 18093
dne 18094
mp 1816 3292 18095
intro 18096
= 4555 5
imp 219 18098
= 0 0
imp 123 18100
imp 18101 89
imp 18099 18102
imp 18103 89
spec 1814 0 3292
= 4557 1
spec 228 5 3395
mp 219 18107 3292
mp 123 18108 3292
subst 18106 1 5 18109 4561
intro 18110
mp 18099 3292 18111
intro 3487
mp 18101 18112 18113
intro 18114
mp 18104 18105 18115
intro 18116
mp 1816 3292 18117
intro 18118
mp 215 18097 18119
intro 18120
dne 18121
gen 18122
gen 18123
mp 1818 18074 18124
intro 18125
= 1533 1784
imp 18127 89
all 18128
imp 18129 89
imp 1789 1537
imp 18130 18131
imp 123 1537
imp 1660 18133
all 18134
spec 140 1066 3292
spec 18135 1784 18136
spec 18132 1 18137
= 1533 6
imp 18139 89
all 18140
imp 18141 89
imp 370 18142
spec 190 51 3292
spec 18143 1066 18144
mp 1073 18145 4540
mp 18130 18138 18146
mp 1789 18147 3292
mp 1537 5173 18148
mp 3435 18149 5181
intro 18150
mp 1538 5618 18151
imp 4075 89
spec 4074 1 3292
spec 1778 1 3292
spec 1777 5 18155
mp 4105 3292 17856
intro 18157
mp 17385 17447 18158
mp 1775 18156 18159
mp 409 18160 3292
mp 1526 7413 18161
intro 18162
mp 1799 4611 18163
intro 18164
mp 1802 18154 18165
intro 18166
intro 18167
mp 409 18168 7418
intro 18169
mp 1544 18170 7423
intro 18171
mp 1763 18172 3292
mp 18153 3292 18173
intro 18174
gen 18175
mp 1765 18152 18176
intro 18177
dne 18178
mp 1805 3292 18179
intro 18180
= 1066 5
= 1066 1
imp 18183 89
imp 1789 18184
spec 204 1066 3292
spec 18185 5 18186
mp 3420 18187 3292
= 1 1507
subst 4001 51 1 5181 4975
refl 1078
law 18191
subst 18189 1078 1066 18190 18192
subst 18183 1078 5 3292 18193
mp 18182 18188 18194
intro 18195
mp 1538 5618 18196
imp 615 1797
imp 18198 89
imp 18199 89
imp 1544 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
spec 18203 1 3292
imp 1122 1145
imp 1452 18207
spec 1584 5 15998
spec 18208 17 18209
mp 409 18210 3292
* 5 1066
= 18212 17
spec 1450 1066 3292
* 17 1066
= 18215 1
+ 5 5
* 1066 17
= 1 18218
= 18218 1
* 3330 5
* 3330 17
= 18222 1
+ 258 258
+ 7474 7474
= 18225 1
+ 5 258
+ 17 7474
= 18228 25
refl 18227
law 18230
subst 18229 258 5 9066 18231
= 18225 10847
refl 18224
law 18234
subst 18233 258 5 9066 18235
subst 18226 18227 18217 18232 18236
spec 4892 5 4898
subst 18223 18224 18217 18237 18238
= 18218 6574
refl 1507
law 18241
subst 18240 1066 3330 3351 18242
subst 18220 18221 18217 18239 18243
subst 18219 1507 18217 18244 18242
* 5 3330
* 17 3330
= 18247 1
+ 4296 4296
+ 14236 14236
= 18250 1
+ 5 4296
+ 17 14236
= 18253 25
refl 18252
law 18255
subst 18254 4296 5 4297 18256
+ 1 14236
= 18250 18258
refl 18249
law 18260
subst 18259 4296 5 4297 18261
subst 18251 18252 18217 18257 18262
* 17 257
+ 14236 70
= 18264 18265
* 127 8
+ 163 379
= 18267 18268
all 18269
spec 74 5 3292
spec 18270 51 18271
spec 18266 51 18272
subst 18248 18249 18217 18263 18273
= 18215 70
refl 18212
law 18276
subst 18275 1066 3330 3351 18277
subst 18216 18246 18217 18274 18278
subst 18216 18217 1507 18245 18279
subst 18216 1507 17 3292 18280
mp 18213 18214 18281
intro 18282
mp 1452 18211 18283
mp 300 3292 18284
spec 1782 1 3292
mp 1544 18286 3292
= 1791 127
imp 18288 89
all 18289
imp 18290 89
= 1791 142
imp 18292 89
all 18293
imp 18294 89
spec 18293 1 3292
* 1790 5
= 18297 1
* 1066 59
* 1066 69
= 18300 1
= 18300 1078
refl 18299
law 18303
subst 18302 59 17 3292 18304
subst 18301 18218 127 3292 18305
= 1 18300
* 1066 64
= 18308 18297
subst 1047 5 1066 3292 5218
* 1066 1507
= 18311 1
+ 1 1095
+ 1 18313
= 1 18297
* 4771 1
* 4771 5
= 18317 1
* 4770 1
+ 55 18319
* 4770 5
+ 258 18321
= 18322 1
+ 1 18319
+ 5 18321
= 18325 8
= 18321 1
+ 55 4890
+ 258 18221
= 18329 1
+ 1 4890
+ 5 18221
= 18332 8
= 18221 1
= 18224 1
+ 1 55
= 18227 8
refl 18336
law 18338
subst 18337 55 1 17157 18339
+ 1 258
= 18224 18341
refl 4891
law 18343
subst 18342 55 1 17157 18344
subst 18335 18336 1095 18340 18345
spec 4892 1 4898
subst 18334 4891 1095 18346 18347
refl 18331
law 18349
subst 18333 4890 1095 18348 18350
+ 1 18221
= 18329 18352
refl 18328
law 18354
subst 18353 55 1 17157 18355
subst 18330 18331 18313 18351 18356
= 18319 18328
spec 4896 3330 4897
spec 18358 1 18359
subst 18327 18328 18313 18357 18360
refl 18324
law 18362
subst 18326 18319 18313 18361 18363
+ 1 18321
= 18322 18365
refl 18320
law 18367
subst 18366 55 1 17157 18368
subst 18323 18324 18314 18364 18369
= 18316 18320
spec 4896 4770 4897
spec 18371 1 18372
subst 18318 18320 18314 18370 18373
= 18297 64
refl 1791
law 18376
subst 18375 1790 4771 4844 18377
subst 18298 18316 18314 18374 18378
subst 18315 1791 18314 18379 18377
* 3330 1095
* 3330 18217
= 18382 1
+ 1095 1095
+ 18217 1
+ 5 8
= 18385 18386
spec 22 1 10156
spec 18387 1095 18388
* 51 1095
+ 18390 18390
* 51 18217
+ 18392 18392
= 18393 1
+ 1095 18390
+ 18217 18392
= 18396 18385
= 18392 1
spec 4876 1 4877
spec 4875 1 18399
subst 18398 4891 1095 18346 18400
refl 18395
law 18402
subst 18397 18390 1095 18401 18403
+ 1 18392
= 18393 18405
refl 18391
law 18407
subst 18406 18390 1095 18401 18408
subst 18394 18395 18384 18404 18409
spec 4892 1095 4898
subst 18383 18391 18384 18410 18411
subst 18383 18384 18314 18389 18412
* 3330 1078
* 3330 1507
= 18415 4890
= 1507 1
= 1507 64
subst 18418 1066 3330 3351 18192
subst 18417 4890 1095 18348 18419
refl 18414
law 18421
subst 18416 1078 1095 18420 18422
* 1 1507
= 18311 18424
* 1066 1078
refl 18426
law 18427
subst 18425 1066 3330 3351 18428
subst 18312 18414 18381 18423 18429
subst 18312 18381 18314 18413 18430
subst 18312 18314 1791 18380 18431
subst 18309 1066 5 18310 18432
subst 18307 18299 1791 18433 18304
subst 18298 18299 127 18306 18434
mp 18288 18296 18435
intro 18436
mp 18295 3292 18437
intro 18438
gen 18439
mp 408 3292 18440
intro 18441
dne 18442
mp 18291 3292 18443
intro 18444
mp 1780 18287 18445
mp 1526 18285 18446
intro 18447
mp 4070 4611 18448
intro 18449
mp 4073 18206 18450
intro 18451
intro 18452
mp 409 18453 7418
intro 18454
mp 1544 18455 7423
intro 18456
mp 1763 18457 3292
mp 18205 3292 18458
intro 18459
gen 18460
mp 1765 18197 18461
intro 18462
dne 18463
mp 18153 3292 18464
intro 18465
gen 18466
mp 1102 3292 18467
intro 18468
dne 18469
mp 1805 3292 18470
intro 18471
mp 1769 18181 18472
intro 18473
dne 18474
intro 18475
intro 18476
gen 18477
mp 1808 18126 18478
intro 18479
intro 17283
intro 18481
gen 18482
mp 1783 18480 18483
intro 18484
imp 1122 1103
imp 4090 18486
spec 4108 5 4109
spec 18487 1 18488
mp 4105 18489 17856
mp 1145 18490 3292
mp 1103 17240 18491
intro 18492
mp 17385 17447 18493
intro 18494
intro 18495
gen 18496
gen 18497
mp 1779 18485 18498
intro 18499
mp 1103 4633 3292
mp 1099 17448 18501
intro 18502
intro 18503
gen 18504
mp 1771 18500 18505
intro 18506
imp 249 1767
all 18508
all 18509
imp 5575 1767
spec 18509 208 3292
spec 18511 1 18512
mp 5571 18513 5579
gen 18514
intro 18515
all 18511
imp 18509 18517
all 18518
imp 5589 1767
all 18520
ind 18509
mp 18521 18522 5616
spec 1580 1 3292
mp 370 3440 17220
mp 3436 18525 3497
mp 1537 18524 18526
mp 1545 18527 3292
imp 1544 1732
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 541 1767
spec 18534 1 3292
mp 249 18535 3292
mp 1537 5173 3292
mp 3435 18537 5181
intro 18538
mp 1538 18536 18539
imp 615 89
imp 1544 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
spec 18544 1 3292
mp 1452 18211 3292
mp 300 4611 18548
intro 18549
mp 18530 18547 18550
intro 18551
intro 18552
mp 409 18553 7418
intro 18554
mp 1544 18555 7423
intro 18556
mp 1763 18557 3292
mp 18546 3292 18558
intro 18559
gen 18560
mp 1765 18540 18561
intro 18562
dne 18563
intro 18564
mp 249 3292 3292
intro 18566
intro 18567
mp 1571 3292 18568
intro 18569
dne 18570
mp 249 18565 18571
intro 18572
mp 1571 3292 5176
intro 18574
dne 18575
mp 1537 18573 18576
intro 18577
mp 1572 3292 3292
intro 18579
intro 18580
mp 1574 3292 18581
intro 18582
dne 18583
mp 1572 18578 18584
intro 18585
mp 1574 3292 7415
intro 18587
dne 18588
mp 409 18586 18589
intro 18590
mp 1575 18591 3292
mp 18533 3292 18592
intro 18593
gen 18594
mp 1577 18528 18595
intro 18596
dne 18597
mp 1766 3292 18598
intro 18599
imp 92 89
imp 1544 18601
imp 18602 89
spec 1764 1 3292
mp 92 4611 15978
intro 18605
mp 18603 18604 18606
intro 18607
mp 1766 3292 18608
intro 18609
mp 1545 18600 18610
intro 18611
dne 18612
mp 1766 3292 18613
intro 18614
imp 1761 1769
imp 18616 89
spec 1764 1066 3292
mp 1761 3292 3292
subst 1103 0 1 3480 4008
mp 1103 18619 18620
intro 18621
mp 18617 18618 18622
intro 18623
mp 1766 3292 18624
intro 18625
mp 207 18615 18626
intro 18627
dne 18628
intro 18629
intro 18630
imp 1000 1767
spec 18632 1 3292
mp 541 18633 7525
intro 18634
gen 18635
mp 18509 18631 18636
intro 18637
gen 18638
intro 18639
gen 18640
mp 18519 18523 18641
mp 18510 18516 18642
mp 1768 18507 18643
intro 18644
= 8 51
imp 18646 89
all 18647
imp 18648 89
imp 1754 89
imp 18649 18650
imp 1537 18651
all 18652
= 1785 4768
imp 18654 89
all 18655
imp 18656 89
= 1785 1603
imp 18658 89
all 18659
imp 18660 89
imp 219 18650
imp 1537 18662
all 18663
imp 18664 1761
imp 18661 18665
imp 1750 18666
spec 1745 1066 3292
spec 18667 51 18668
+ 1066 0
= 18670 1066
spec 1748 0 3292
= 18670 1
= 18670 4555
refl 18670
law 18675
subst 18674 1066 3330 3351 18676
subst 18673 4820 3330 4824 18677
subst 18673 3330 1066 4965 18678
mp 18671 18672 18679
intro 18680
mp 1750 18669 18681
+ 1784 51
= 18683 4768
spec 18655 51 3292
= 18683 1
= 1 4768
subst 18687 4768 4771 4913 4910
= 18683 3327
refl 18683
law 18690
subst 18689 1784 4770 4839 18691
subst 18686 4774 4771 4798 18692
subst 18686 4771 4768 18688 18693
mp 18684 18685 18694
intro 18695
mp 18657 18682 18696
= 1533 51
imp 18698 89
all 18699
imp 18700 89
spec 196 51 3292
spec 18135 1 18136
spec 18134 51 18703
mp 1537 18704 3292
mp 18649 18705 3292
mp 18701 18702 18706
intro 18707
intro 18708
intro 18709
gen 18710
mp 18653 18697 18711
mp 1761 18645 18712
intro 18713
= 1609 142
imp 18715 89
all 18716
imp 18717 89
= 676 1603
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 18718 18723
imp 18724 89
imp 18725 123
all 18726
imp 18727 1732
imp 1537 18728
all 18729
imp 18730 89
imp 1660 18731
imp 18732 89
imp 1741 18733
imp 18733 1741
imp 18735 89
imp 18734 18736
spec 1730 5 3292
mp 18735 3292 3292
intro 18739
intro 18740
mp 18737 18738 18741
intro 18742
dne 18743
imp 405 18541
imp 1537 18745
spec 18746 1 3292
mp 1537 18747 3292
imp 5603 89
imp 18749 405
spec 255 5 3292
spec 18750 1 18751
imp 18725 89
all 18753
spec 1648 17 3292
= 676 142
imp 18756 89
all 18757
imp 18758 89
spec 196 127 3292
* 424 424
+ 18761 1
= 18762 142
imp 18763 89
all 18764
imp 18765 89
= 676 18761
imp 18767 89
all 18768
imp 18769 89
* 675 675
= 4148 18771
imp 18772 89
all 18773
imp 18774 89
+ 18771 1
= 18776 5
imp 18777 89
all 18778
imp 18779 89
= 4148 5
imp 18781 89
all 18782
imp 18783 89
imp 18780 18784
imp 18775 18785
= 5330 17
imp 18787 89
all 18788
imp 18789 89
= 5330 5
imp 18791 89
all 18792
imp 18793 89
imp 123 18794
imp 18790 18795
all 18796
* 183 183
spec 140 424 3292
spec 18797 18798 18799
spec 18786 127 18800
mp 18770 18801 3292
= 18762 465
imp 18803 89
all 18804
imp 18805 89
= 18776 1696
imp 18807 89
all 18808
imp 18809 89
= 1697 5
imp 18811 89
all 18812
imp 18813 89
imp 18814 18780
imp 18810 18815
* 677 677
+ 18817 1
= 18818 17
imp 18819 89
all 18820
imp 18821 89
= 18818 5
imp 18823 89
all 18824
imp 18825 89
imp 123 18826
imp 18822 18827
all 18828
* 1 1
spec 140 18798 3292
spec 18829 18830 18831
spec 18816 127 18832
= 18776 69
imp 18834 89
all 18835
imp 18836 89
imp 16697 18837
imp 16693 18838
= 4148 127
imp 18840 89
all 18841
imp 18842 89
+ 16427 1
= 18844 163
imp 18845 89
all 18846
imp 18847 89
imp 123 18848
imp 18843 18849
all 18850
= 5330 127
imp 18852 89
all 18853
imp 18854 89
* 903 17
+ 18856 1
= 18857 163
imp 18858 89
all 18859
imp 18860 89
imp 123 18861
imp 18855 18862
all 18863
all 18864
spec 172 183 3292
spec 18865 1 18866
spec 18851 183 18867
spec 18839 1 18868
imp 136 16697
imp 1669 18870
= 4148 17
imp 18872 89
all 18873
imp 18874 89
imp 123 18784
imp 18875 18876
all 18877
spec 140 183 3292
spec 18878 5 18879
spec 18871 1 18880
mp 5599 18881 3292
= 1609 490
imp 18883 89
all 18884
imp 18885 89
= 4148 1603
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 18886 18891
imp 18892 89
imp 18893 136
spec 18894 1 3292
mp 18725 18895 3292
mp 123 18882 18896
mp 5603 18869 18897
mp 5603 18898 18897
mp 18806 18833 18899
mp 18718 3292 3292
intro 18901
intro 18902
mp 18724 3292 18903
intro 18904
dne 18905
mp 18718 18900 18906
mp 18766 18802 18907
mp 18759 18760 18908
mp 89 3292 18909
intro 18910
gen 18911
mp 18754 18755 18912
intro 18913
dne 18914
intro 18915
mp 253 18752 18916
mp 219 18748 18917
mp 300 18918 3292
intro 18919
intro 18920
intro 18921
gen 18922
mp 18730 4542 18923
intro 18924
mp 18733 18744 18925
intro 18926
intro 18927
intro 18928
gen 18929
gen 18930
mp 1746 18714 18931
intro 18932
mp 1537 3292 5179
imp 1712 89
all 18935
spec 1648 5 3292
imp 5603 1545
imp 2350 18938
imp 1122 18939
spec 1664 5 3292
spec 18940 17 18941
mp 1452 18942 3292
mp 1660 18943 3292
= 779 183
imp 18945 89
all 18946
imp 18947 89
imp 201 5603
imp 18948 18949
spec 16700 208 16701
spec 18950 17 18951
imp 136 7520
spec 190 5 3292
spec 18953 1 18954
imp 18725 136
spec 18956 1 3292
mp 1712 18957 3292
mp 123 18955 18958
mp 188 18952 18959
imp 18725 1000
spec 1694 17 3292
mp 2350 18962 10649
spec 18961 1 18963
mp 1712 18964 3292
mp 541 18960 18965
mp 854 18944 18966
mp 2356 18967 3292
mp 89 3292 18968
intro 18969
gen 18970
mp 18936 18937 18971
intro 18972
dne 18973
intro 18974
intro 18975
intro 18976
gen 18977
mp 1722 18934 18978
intro 18979
intro 18980
mp 1726 3292 18981
mp 1537 18524 3292
mp 1545 18983 3292
imp 18893 123
all 18985
imp 18986 18541
imp 1537 18987
spec 18988 1 3292
mp 2350 10643 3292
mp 611 10641 18990
mp 10640 18991 10654
intro 18992
mp 2237 7403 18993
mp 206 18994 3488
intro 18995
mp 3442 3448 18996
mp 370 3440 18997
imp 5603 1194
spec 204 5 3292
spec 18999 17 19000
mp 854 19001 3292
subst 4131 51 1 5181 4297
subst 7396 59 5 19003 7398
subst 1193 59 17 3292 19004
mp 2187 19002 19005
intro 19006
mp 301 19007 3495
intro 19008
mp 3436 18998 19009
mp 1537 18989 19010
= 1697 142
imp 19012 89
all 19013
imp 19014 89
* 127 127
+ 19016 1
= 19017 490
imp 19018 89
all 19019
imp 19020 89
imp 19021 18894
= 1697 292
imp 19023 89
all 19024
imp 19025 89
= 1609 292
imp 19027 89
all 19028
imp 19029 89
= 5330 1603
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 19030 19035
imp 19036 89
imp 19037 123
imp 19026 19038
all 19039
spec 1716 127 3292
spec 19040 5 19041
spec 19022 1 19042
all 1003
imp 19044 89
= 1697 474
imp 19046 89
all 19047
imp 19048 89
= 19017 1177
imp 19050 89
all 19051
imp 19052 89
+ 1177 1
= 19054 5
imp 19055 89
all 19056
imp 19057 89
= 19017 5
imp 19059 89
all 19060
imp 19061 89
imp 19058 19062
imp 19053 19063
* 142 142
+ 19065 1
= 19066 17
imp 19067 89
all 19068
imp 19069 89
= 19066 5
imp 19071 89
all 19072
imp 19073 89
imp 123 19074
imp 19070 19075
all 19076
spec 140 465 3292
spec 19077 69 19078
spec 19064 127 19079
= 19017 1149
imp 19081 89
all 19082
imp 19083 89
imp 136 19084
imp 17310 19085
= 143 490
imp 19087 89
all 19088
imp 19089 89
= 162 1235
imp 19091 89
all 19092
imp 19093 89
imp 123 19094
imp 19090 19095
all 19096
= 9800 127
imp 19098 89
all 19099
imp 19100 89
+ 10361 1
= 19102 163
imp 19103 89
all 19104
imp 19105 89
imp 123 19106
imp 19101 19107
all 19108
all 19109
spec 172 5 3292
spec 19110 17 19111
spec 19097 5 19112
spec 19086 5 19113
imp 132 89
imp 749 89
imp 19116 489
spec 221 17 3292
spec 19117 5 19118
mp 19115 19119 3292
mp 501 19114 19120
mp 14865 19121 14891
mp 19049 19080 19122
= 69 127
= 474 1
imp 19125 19058
spec 125 69 3292
spec 19126 127 19127
mp 19124 19128 3292
mp 19045 19123 19129
mp 19015 19043 19130
mp 18725 19131 3292
intro 19132
gen 19133
mp 18727 19011 19134
mp 300 19135 7402
mp 89 3292 19136
intro 19137
all 18956
spec 18988 5 3292
mp 1660 19140 3292
= 19017 142
imp 19142 89
all 19143
imp 19144 89
= 19066 490
imp 19146 89
all 19147
imp 19148 89
imp 18893 749
imp 19149 19150
spec 19040 17 19041
spec 19151 1 19152
= 19017 474
imp 19154 89
all 19155
imp 19156 89
= 19066 1177
imp 19158 89
all 19159
imp 19160 89
imp 19058 19074
imp 19161 19162
* 490 490
+ 19164 1
= 19165 17
imp 19166 89
all 19167
imp 19168 89
= 19165 5
imp 19170 89
all 19171
imp 19172 89
imp 123 19173
imp 19169 19174
all 19175
spec 140 1696 3292
spec 19176 69 19177
spec 19163 127 19178
= 143 142
imp 19180 89
all 19181
imp 19182 89
= 19066 1149
imp 19184 89
all 19185
imp 19186 89
imp 749 19187
imp 19183 19188
= 9800 490
imp 19190 89
all 19191
imp 19192 89
= 19102 1235
imp 19194 89
all 19195
imp 19196 89
imp 123 19197
imp 19193 19198
all 19199
= 9812 127
imp 19201 89
all 19202
imp 19203 89
+ 14111 1
= 19205 163
imp 19206 89
all 19207
imp 19208 89
imp 123 19209
imp 19204 19210
all 19211
all 19212
spec 172 17 3292
spec 19213 17 19214
spec 19200 17 19215
spec 19189 5 19216
spec 107 17 3292
mp 14869 19217 19218
mp 132 19219 3292
mp 19157 19179 19220
mp 19045 19221 19129
mp 19145 19153 19222
mp 18725 19223 3292
intro 19224
gen 19225
mp 19139 19141 19226
mp 1452 19227 3292
mp 89 3292 19228
intro 19229
mp 215 19138 19230
intro 19231
dne 19232
mp 89 3292 19233
intro 19234
gen 19235
mp 408 3292 19236
intro 19237
dne 19238
intro 19239
mp 249 19240 18571
intro 19241
mp 1537 19242 18576
intro 19243
mp 1572 19244 18584
intro 19245
mp 409 19246 18589
intro 19247
mp 1575 19248 3292
mp 89 3292 19249
intro 19250
gen 19251
mp 1577 18984 19252
intro 19253
dne 19254
intro 19255
dne 19256
intro 19257
mp 1722 3292 3292
intro 19259
intro 19260
mp 1724 3292 19261
intro 19262
dne 19263
mp 1722 19258 19264
intro 19265
mp 1724 3292 5176
intro 19267
dne 19268
mp 1537 19266 19269
intro 19270
mp 1725 19271 3292
intro 19272
mp 1727 18982 19273
intro 19274
gen 19275
mp 1731 18933 19276
intro 19277
spec 255 1 3292
spec 254 5 19279
= 779 127
imp 19281 89
all 19282
imp 19283 89
spec 196 17 3292
+ 1603 1
= 19286 127
imp 19287 89
all 19288
imp 19289 89
= 676 18798
imp 19291 89
all 19292
imp 19293 89
+ 18798 1
= 19295 5
imp 19296 89
all 19297
imp 19298 89
imp 19299 16697
imp 19294 19300
* 208 208
spec 18878 19302 18879
spec 19301 17 19303
mp 1709 3292 3292
intro 19305
intro 19306
mp 1711 3292 19307
intro 19308
dne 19309
mp 1709 19304 19310
= 19286 1696
imp 19312 89
all 19313
imp 19314 89
= 19295 19016
imp 19316 89
all 19317
imp 19318 89
imp 19062 19299
imp 19319 19320
= 18762 17
imp 19322 89
all 19323
imp 19324 89
= 18762 5
imp 19326 89
all 19327
imp 19328 89
imp 123 19329
imp 19325 19330
all 19331
spec 140 19302 3292
spec 19332 465 19333
spec 19321 17 19334
= 19295 163
imp 19336 89
all 19337
imp 19338 89
imp 201 19339
imp 854 19340
= 779 142
imp 19342 89
all 19343
imp 19344 89
* 424 17
+ 19346 1
= 19347 1149
imp 19348 89
all 19349
imp 19350 89
imp 123 19351
imp 19345 19352
all 19353
* 675 17
+ 19355 1
= 19356 163
imp 19357 89
all 19358
imp 19359 89
imp 123 19360
imp 1669 19361
all 19362
all 19363
spec 172 208 3292
spec 19364 5 19365
spec 19354 208 19366
spec 19341 5 19367
mp 249 19368 3292
mp 249 19369 3292
mp 19315 19335 19370
mp 1701 19371 3292
mp 19290 19311 19372
mp 19284 19285 19373
intro 19374
mp 1570 19280 19375
intro 19376
intro 19377
gen 19378
gen 19379
gen 19380
mp 1717 19278 19381
intro 19382
imp 1712 541
imp 2350 19384
spec 1691 5 3292
spec 19385 1 19386
mp 1660 19387 3292
mp 1628 19388 3292
intro 19389
gen 19390
intro 19391
gen 19392
mp 1695 19383 19393
intro 19394
imp 413 541
spec 251 5 3292
spec 19396 1 19397
= 184 17
imp 19399 89
all 19400
imp 19401 89
spec 196 5 3292
= 1697 17
imp 19404 89
all 19405
imp 19406 89
= 184 1696
imp 19408 89
all 19409
imp 19410 89
= 779 19016
imp 19412 89
all 19413
imp 19414 89
imp 19062 5603
imp 19415 19416
spec 16700 465 16701
spec 19417 5 19418
spec 1687 5 3292
mp 1660 19420 3292
mp 19411 19419 19421
= 1697 465
imp 19423 89
all 19424
imp 19425 89
= 19017 1696
imp 19427 89
all 19428
imp 19429 89
imp 18814 19062
imp 19430 19431
spec 19077 18830 19078
spec 19432 5 19433
= 19017 69
imp 19435 89
all 19436
imp 19437 89
imp 136 19438
imp 132 19439
spec 19110 1 19111
spec 170 5 19441
spec 19440 1 19442
mp 123 19443 3292
mp 123 19444 3292
mp 19426 19434 19445
mp 1621 3292 3292
intro 19447
intro 19448
mp 1627 3292 19449
intro 19450
dne 19451
mp 1621 19446 19452
mp 19407 19422 19453
mp 19402 19403 19454
intro 19455
mp 215 19398 19456
intro 19457
intro 19458
gen 19459
gen 19460
mp 1692 19395 19461
intro 19462
= 17129 465
imp 19464 89
all 19465
imp 19466 89
spec 17148 18830 17150
mp 17137 19468 17165
= 17142 1696
imp 19470 89
all 19471
imp 19472 89
imp 18814 17146
imp 19473 19474
spec 17192 18830 17193
spec 19475 18830 19476
= 17142 69
imp 19478 89
all 19479
imp 19480 89
imp 123 19481
imp 366 19482
imp 1660 19483
spec 17212 1 17213
spec 17211 1 19485
spec 19484 1 19486
mp 1537 19487 3292
spec 4533 1 4538
mp 1073 19489 4540
mp 1537 19490 3292
mp 370 19488 19491
mp 107 19492 17222
mp 19467 19477 19493
= 18830 18830
= 465 1
imp 19496 18814
spec 125 18830 3292
spec 19497 18830 19498
refl 18830
law 19500
mp 19495 19499 19501
mp 1613 19494 19502
mp 19467 19469 19503
intro 19504
gen 19505
mp 1688 19463 19506
intro 19507
= 1671 19355
imp 19509 89
all 19510
imp 19511 89
s 7179
+ 19513 1
* 677 127
= 19514 19515
imp 19516 89
all 19517
imp 19518 89
+ 19515 1
= 19520 5
imp 19521 89
all 19522
imp 19523 89
= 19514 5
imp 19525 89
all 19526
imp 19527 89
imp 19524 19528
imp 19519 19529
= 8395 17
imp 19531 89
all 19532
imp 19533 89
= 8395 5
imp 19535 89
all 19536
imp 19537 89
imp 123 19538
imp 19534 19539
all 19540
spec 140 11481 3292
spec 19541 3452 19542
spec 19530 70 19543
+ 161 51
+ 19545 1
= 19546 19355
imp 19547 89
all 19548
imp 19549 89
= 1671 19545
imp 19551 89
all 19552
imp 19553 89
+ 7179 51
= 19514 19555
imp 19556 89
all 19557
imp 19558 89
+ 19555 1
= 19560 5
imp 19561 89
all 19562
imp 19563 89
imp 19564 19528
imp 19559 19565
spec 19541 11484 19542
spec 19566 3452 19567
= 11481 11484
= 1670 1
imp 19570 19528
spec 125 11481 3292
spec 19571 11484 19572
= 1 19545
= 19545 1
= 19545 3327
refl 11484
law 19577
subst 19576 163 8987 11891 19578
subst 19575 11502 11909 11916 19579
subst 19574 11484 11909 19580 19578
s 8987
= 1 11913
= 11913 1
+ 2265 0
s 19585
= 19586 208
add0 8987
law 19588
refl 11508
law 19590
subst 19587 11507 8987 19589 19591
addS 8987 0
law 19593
subst 19584 11508 19582 19592 19594
refl 11502
law 19596
subst 19583 11502 19582 19595 19597
= 1670 208
refl 11481
law 19600
subst 19599 163 8987 11891 19601
subst 19570 19582 11502 19598 19602
subst 19570 11502 11909 11916 19603
subst 19570 11909 11484 19581 19604
mp 19569 19573 19605
mp 19554 19568 19606
+ 161 17
+ 19608 1
= 19609 19355
imp 19610 89
all 19611
imp 19612 89
= 19546 19608
imp 19614 89
all 19615
imp 19616 89
+ 7179 127
= 19560 19618
imp 19619 89
all 19620
imp 19621 89
+ 19618 1
= 19623 5
imp 19624 89
all 19625
imp 19626 89
imp 19627 19564
imp 19622 19628
+ 6485 51
+ 19630 1
= 19631 17
imp 19632 89
all 19633
imp 19634 89
= 19631 5
imp 19636 89
all 19637
imp 19638 89
imp 123 19639
imp 19635 19640
all 19641
+ 163 5
spec 140 11484 3292
spec 19642 19643 19644
spec 19629 3452 19645
= 162 161
imp 19647 89
all 19648
imp 19649 89
+ 7179 1
= 19651 7179
imp 19652 89
all 19653
imp 19654 89
+ 7179 5
= 19560 19656
imp 19657 89
all 19658
imp 19659 89
imp 370 19660
imp 19655 19661
+ 6485 1
= 19663 6485
imp 19664 89
all 19665
imp 19666 89
+ 6485 17
+ 19668 1
= 19669 12314
imp 19670 89
all 19671
imp 19672 89
imp 123 19673
imp 19667 19674
all 19675
+ 2381 1
= 19677 127
imp 19678 89
all 19679
imp 19680 89
+ 2381 17
+ 19682 1
= 19683 150
imp 19684 89
all 19685
imp 19686 89
imp 123 19687
imp 19681 19688
all 19689
all 19690
spec 159 163 3292
spec 19691 163 19692
spec 19676 51 19693
spec 19662 5 19694
spec 107 163 3292
mp 19650 19695 19696
mp 366 19697 3292
mp 19617 19646 19698
= 19643 3452
= 19608 1
imp 19701 19627
spec 125 19643 3292
spec 19702 3452 19703
+ 5 8987
= 1 19355
= 19355 1
* 9794 5
* 9847 17
= 19709 1
+ 258 163
+ 7474 161
= 19712 1
+ 5 163
+ 17 161
= 19715 25
refl 19714
law 19717
subst 19716 163 8987 11891 19718
+ 1 161
= 19712 19720
refl 19711
law 19722
subst 19721 258 5 9066 19723
subst 19713 19714 19705 19719 19724
* 9847 1
+ 55 1151
= 19726 19727
spec 4896 127 4897
spec 19728 5 19729
subst 19710 19711 19705 19725 19730
= 19355 6574
= 675 1
= 1 9859
= 9859 1
+ 142 0
s 19736
= 19737 208
add0 127
law 19739
refl 9826
law 19741
subst 19738 9457 127 19740 19742
addS 127 0
law 19744
subst 19735 9826 424 19743 19745
refl 9823
law 19747
subst 19734 9823 424 19746 19748
subst 19733 9823 9794 10150 19749
refl 3452
law 19751
subst 19732 424 9794 19750 19752
subst 19707 19708 19705 19731 19753
subst 19706 3452 19705 19754 19752
+ 8987 5
spec 11821 5 11822
= 19608 42
refl 19643
law 19759
subst 19758 163 8987 11891 19760
subst 19701 19756 19705 19757 19761
subst 19701 19705 3452 19755 19762
mp 19700 19704 19763
mp 19613 19699 19764
mp 19550 19607 19765
mp 19512 19544 19766
= 4148 142
imp 19768 89
all 19769
imp 19770 89
= 19520 1149
imp 19772 89
all 19773
imp 19774 89
imp 136 19775
imp 19771 19776
= 5330 490
imp 19778 89
all 19779
imp 19780 89
= 18857 1235
imp 19782 89
all 19783
imp 19784 89
imp 123 19785
imp 19781 19786
all 19787
= 6624 127
imp 19789 89
all 19790
imp 19791 89
* 2058 17
+ 19793 1
= 19794 163
imp 19795 89
all 19796
imp 19797 89
imp 123 19798
imp 19792 19799
all 19800
all 19801
spec 172 424 3292
spec 19802 17 19803
spec 19788 5 19804
spec 19777 1 19805
mp 1669 19806 3292
mp 123 19807 3292
mp 19360 19767 19808
intro 19809
intro 19810
intro 19811
gen 19812
gen 19813
gen 19814
gen 19815
mp 1682 19508 19816
intro 19817
imp 1194 1545
imp 3375 19819
imp 1122 19820
spec 1655 5 3292
spec 19821 1 19822
mp 1145 19823 3292
= 51 5
spec 3987 5 3988
mp 1660 19826 3292
subst 1047 5 51 3292 5218
mp 19825 19827 19828
intro 19829
mp 1651 19824 19830
spec 18999 1 19000
mp 201 19832 3292
mp 202 19831 19833
intro 19834
intro 19835
intro 19836
gen 19837
gen 19838
mp 1665 19818 19839
intro 19840
spec 1540 5 17266
mp 1145 19842 3292
mp 1651 19843 3292
mp 119 3292 19844
intro 19845
intro 19846
intro 19847
intro 19848
gen 19849
gen 19850
mp 1656 19841 19851
intro 19852
= 1609 183
imp 19854 89
all 19855
imp 19856 89
= 12248 1603
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 19857 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 1648 19867
all 19868
= 1609 0
imp 19870 89
all 19871
imp 19872 89
= 257 1603
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19873 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
ind 1648
spec 19881 0 3292
mp 1600 19885 3292
intro 19886
mp 19883 19884 19887
= 1609 675
imp 19889 89
all 19890
imp 19891 89
= 12276 1603
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19892 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 1712 19902
spec 1644 5 3292
spec 19903 1 19904
mp 1628 19905 3292
mp 1642 3292 19906
intro 19907
gen 19908
mp 1647 3292 19909
intro 19910
dne 19911
intro 19912
gen 19913
mp 19869 19888 19914
mp 1649 19853 19915
intro 19916
= 19286 183
imp 19918 89
all 19919
imp 19920 89
* 305 305
= 12248 19922
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 19921 19927
imp 19928 89
spec 1640 208 3292
* 307 307
= 7 19931
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 19299 19936
imp 19937 89
= 8 18798
imp 19939 89
all 19940
imp 19941 89
= 1603 1
imp 19942 19943
imp 19299 19944
spec 229 19302 3292
spec 19945 6 19946
imp 12273 89
= 8 424
imp 19949 89
all 19950
imp 19951 89
imp 19948 19952
spec 255 6 3292
spec 19953 19302 19954
mp 19862 19955 3292
mp 19921 19947 19956
mp 1625 3292 3292
intro 19958
intro 19959
mp 1627 3292 19960
intro 19961
dne 19962
mp 1625 19957 19963
spec 1616 208 3292
subst 19938 19302 6 19964 19965
mp 19929 19930 19966
intro 19967
mp 1642 3292 19968
intro 19969
spec 1640 1 3292
= 25 183
imp 19972 89
all 19973
imp 19974 89
imp 136 18814
imp 1701 19976
= 19017 17
imp 19978 89
all 19979
imp 19980 89
imp 123 19062
imp 19981 19982
all 19983
spec 140 18830 3292
spec 19984 5 19985
spec 19977 6 19986
mp 1621 19987 19452
spec 117 5 3292
mp 19975 19988 19989
mp 19857 3292 19990
mp 19861 19991 3292
intro 19992
mp 19864 19971 19993
intro 19994
mp 1642 3292 19995
intro 19996
mp 19862 19970 19997
intro 19998
dne 19999
intro 20000
gen 20001
gen 20002
mp 1645 19917 20003
intro 20004
spec 107 18830 3292
mp 1613 3292 20006
spec 1607 1 3292
mp 1607 20007 20008
intro 20009
gen 20010
mp 1617 20005 20011
intro 20012
s 18830
+ 20014 1095
= 20015 19302
spec 1605 1095 3292
+ 1601 18217
= 20018 1
+ 1 18830
+ 1 20020
+ 51 20021
= 1 1603
* 257 257
* 4782 4782
= 20025 1
+ 257 20020
spec 4785 20020 11857
* 1 257
+ 4870 20029
* 5 4782
+ 10808 20031
= 20032 1
+ 257 20029
+ 4782 20031
= 20035 4783
= 20031 1
+ 52 18830
+ 4296 465
+ 1 465
= 20039 20040
refl 20038
law 20042
subst 20041 52 1 4349 20043
spec 10827 1 10829
subst 20037 20038 20020 20044 20045
refl 20034
law 20047
subst 20036 20029 20020 20046 20048
+ 1 20031
= 20032 20050
= 10808 1
= 10838 1
+ 51 55
= 10841 257
refl 20054
law 20056
subst 20055 55 1 17157 20057
= 10838 18341
refl 4871
law 20060
subst 20059 1593 51 4860 20061
subst 20053 20054 257 20058 20062
spec 4872 1 4878
subst 20052 4871 257 20063 20064
refl 20030
law 20066
subst 20051 4870 257 20065 20067
subst 20033 20034 20027 20049 20068
spec 4895 257 9005
subst 20026 20030 20027 20069 20070
subst 20026 20027 20022 20028 20071
* 257 208
* 4782 6
= 20074 4893
refl 20073
law 20076
subst 20075 208 257 4571 20077
* 1 6
= 1603 20079
refl 19302
law 20081
subst 20080 208 257 4571 20082
subst 19943 20073 20024 20078 20083
subst 19943 20024 20022 20072 20084
subst 20023 19302 20022 20085 20082
+ 51 18830
+ 20087 1095
+ 51 465
+ 20089 18217
= 20090 1
+ 18830 1095
+ 51 20092
+ 465 18217
+ 51 20094
= 20095 257
= 20094 1
+ 18830 1
+ 1 20098
+ 465 5
+ 5 20100
= 20101 8
= 1609 20040
spec 15 18830 3292
spec 20103 1 20104
refl 20099
law 20106
subst 20102 20098 20020 20105 20107
+ 465 8
+ 5 1609
= 20109 20110
+ 1696 8
+ 5 1697
= 20112 20113
all 20114
spec 34 18830 3292
spec 20115 1 20116
spec 20111 1 20117
subst 20097 20099 20021 20108 20118
refl 20093
law 20120
subst 20096 20092 20021 20119 20121
+ 20089 1
+ 51 1609
= 20123 20124
spec 4786 18830 4787
spec 20125 1095 20126
subst 20091 20093 20022 20122 20127
+ 1 18217
= 20018 20129
= 1601 1
+ 18830 51
spec 20103 51 20104
+ 465 51
= 1 20134
= 20134 1
+ 18830 0
s 20137
+ 465 0
s 20139
= 20140 208
add0 18830
law 20142
refl 20138
law 20144
subst 20141 20137 18830 20143 20145
addS 18830 0
law 20147
subst 20136 20138 20014 20146 20148
refl 20132
law 20150
subst 20135 20132 20014 20149 20151
subst 20131 20132 20087 20133 20152
refl 20015
law 20154
subst 20130 20014 20087 20153 20155
subst 20019 20088 20022 20128 20156
subst 20019 20022 19302 20086 20157
mp 20016 20017 20158
intro 20159
gen 20160
mp 1608 20013 20161
intro 20162
+ 1587 0
= 20164 0
spec 1590 0 3292
= 20164 1
= 20164 4555
mul0 0
law 20169
refl 20164
law 20171
subst 20168 1587 0 20170 20172
subst 20167 4049 0 4054 20173
mp 20165 20166 20174
intro 20175
mp 1592 3292 20176
= 3338 1593
spec 1595 0 3292
= 3338 1
= 1 1593
refl 1593
law 20182
subst 20181 1593 51 4860 20183
subst 20180 51 1593 20184 3342
mp 20178 20179 20185
intro 20186
mp 1597 20177 20187
intro 20188
mp 1600 20163 20189
intro 20190
= 14795 17
spec 4465 59 3292
* 490 69
= 20194 1
* 10361 5
= 20196 1
= 20196 64
refl 14565
law 20199
subst 20198 1149 127 3292 20200
subst 20197 379 17 3292 20201
= 1 20196
* 490 70
= 14520 20204
spec 6481 5 6482
spec 20205 1 20206
subst 20203 14565 14795 20207 20200
subst 20195 14565 17 20202 20208
mp 20192 20193 20209
intro 20210
mp 4467 3292 20211
intro 20212
gen 20213
mp 382 3292 20214
intro 20215
dne 20216
mp 6581 3292 20217
intro 20218
gen 20219
mp 382 3292 20220
intro 20221
dne 20222
intro 20223
intro 20224
gen 20225
gen 20226
gen 20227
mp 1586 20191 20228
intro 20229
spec 1557 1 3292
mp 1537 20231 3292
mp 1545 20232 3292
imp 541 89
imp 1537 20234
imp 20235 89
imp 20236 89
imp 300 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
spec 20240 1 3292
spec 1567 5 7392
mp 409 20244 3292
= 0 5
spec 5779 5 5780
mp 1660 4541 3292
mp 366 20247 20248
mp 20246 20249 5219
intro 20250
mp 1565 20245 20251
mp 206 20252 3488
intro 20253
mp 3442 3448 20254
mp 370 3440 20255
mp 3436 20256 3497
mp 1537 3292 20257
spec 225 1 3292
spec 224 5 20259
mp 1565 5212 20251
mp 219 20260 20261
mp 1546 20262 3292
mp 249 20258 20263
intro 20264
mp 1572 7413 20265
intro 20266
mp 1575 20243 20267
intro 20268
intro 20269
mp 1546 3292 3292
intro 20271
intro 20272
mp 1548 3292 20273
intro 20274
dne 20275
mp 1546 20270 20276
intro 20277
mp 1538 3292 3292
intro 20279
intro 20280
mp 1548 3292 20281
intro 20282
dne 20283
mp 1538 20278 20284
intro 20285
mp 1549 3292 3292
intro 20287
intro 20288
mp 1551 3292 20289
intro 20290
dne 20291
mp 1549 20286 20292
intro 20293
mp 1551 3292 7415
intro 20295
dne 20296
mp 409 20294 20297
intro 20298
mp 1552 20299 3292
mp 20242 3292 20300
intro 20301
gen 20302
mp 1554 20233 20303
intro 20304
dne 20305
intro 20306
intro 20307
gen 20308
mp 1581 20230 20309
intro 20310
mp 206 3292 5242
intro 20312
intro 20313
intro 20314
gen 20315
gen 20316
mp 1569 20311 20317
intro 20318
subst 8947 48 5 3292 8950
subst 1193 48 0 8948 20320
mp 995 3292 20321
intro 20322
gen 20323
mp 1561 3292 20324
intro 20325
dne 20326
intro 20327
gen 20328
mp 1564 20319 20329
intro 20330
imp 1047 89
imp 20332 89
imp 1538 20333
imp 20334 89
imp 20335 89
imp 300 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
spec 20339 1 3292
mp 1546 20279 3292
intro 20343
mp 1549 7413 20344
intro 20345
mp 1552 20342 20346
intro 20347
mp 20341 3292 20348
intro 20349
dne 20350
intro 20351
intro 20352
gen 20353
mp 1541 5174 20354
intro 20355
mp 1544 3292 20356
intro 20357
dne 20358
intro 20359
intro 20360
gen 20361
mp 1558 20331 20362
intro 20363
imp 1067 206
+ 1507 1
= 20366 17
imp 20367 89
imp 1077 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 1073 20373
imp 20374 89
imp 20365 20375
imp 20376 89
imp 20377 89
all 20378
spec 1026 1 3292
spec 1025 1066 20380
= 17 1508
spec 17318 5 3292
+ 18218 51
= 1 20384
= 20384 1
imp 1067 995
+ 18218 1
= 20388 127
imp 20389 89
imp 1077 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 1073 20395
imp 20396 89
imp 20387 20397
imp 20398 89
imp 1067 994
* 1066 127
+ 20401 1
= 20402 142
imp 20403 89
imp 1077 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 1073 20409
imp 20410 89
imp 20400 20411
imp 20412 89
imp 17947 20389
imp 20413 20414
= 20388 490
imp 20416 89
imp 1077 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 1073 20422
imp 20423 89
imp 20387 20424
imp 20425 89
imp 1067 2948
= 1079 490
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 1077 20432
imp 20433 89
imp 1073 20434
imp 20435 89
imp 20427 20436
imp 20437 89
= 20366 142
imp 20438 20439
imp 20426 20440
all 20441
= 1001 292
imp 20443 89
imp 1000 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
imp 611 20449
imp 20450 89
imp 996 20451
imp 20452 89
imp 994 4457
= 1030 292
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 541 20459
imp 20460 89
imp 611 20461
imp 20462 89
imp 20454 20463
imp 20464 89
= 980 490
imp 20465 20466
imp 20453 20467
all 20468
all 20469
spec 1216 17 3292
spec 20470 1066 20471
spec 20442 5 20472
spec 20415 1 20473
mp 20399 20474 3292
mp 17928 20475 3292
= 20384 20388
subst 1068 1 51 17964 3315
refl 1508
law 20479
subst 20477 51 1 20478 20480
subst 20386 20366 17 20476 20481
subst 20385 1508 17 20482 20480
mp 20382 20383 20483
intro 20484
mp 17320 3292 20485
intro 20486
gen 20487
mp 17930 17935 20488
intro 20489
dne 20490
mp 1775 3292 20491
intro 20492
gen 20493
mp 20379 20381 20494
intro 20495
dne 20496
intro 20497
mp 1527 3292 20498
subst 1047 5 1522 3292 5218
spec 1520 1 3292
subst 1498 1522 5 20500 20501
mp 17385 3292 20502
intro 20503
gen 20504
mp 1525 3292 20505
intro 20506
dne 20507
intro 20508
mp 1528 20499 20509
intro 20510
gen 20511
mp 1532 20364 20512
intro 20513
spec 1514 1 3292
imp 1519 1513
imp 1513 1519
imp 20517 89
imp 20516 20518
spec 1108 1522 3292
mp 20516 3292 3292
intro 20521
intro 20522
mp 20519 20520 20523
intro 20524
dne 20525
mp 1519 20526 3292
mp 1513 20515 20527
intro 20528
gen 20529
mp 1521 20514 20530
intro 20531
= 1078 20384
imp 20533 89
spec 1511 5 3292
spec 20534 1 20535
mp 1509 20536 3292
mp 89 3292 20537
intro 20538
gen 20539
mp 1511 3292 20540
intro 20541
dne 20542
intro 20543
gen 20544
mp 1515 20532 20545
intro 20546
imp 219 89
s 20384
+ 20549 1
= 20550 20384
imp 20551 89
all 20552
imp 20553 89
spec 196 1508 3292
+ 20384 1
= 20556 20384
imp 20557 89
all 20558
imp 20559 89
+ 20401 51
s 20561
+ 20562 1
= 20563 20561
imp 20564 89
all 20565
imp 20566 89
+ 20561 1
= 20568 5
imp 20569 89
all 20570
imp 20571 89
= 20563 5
imp 20573 89
all 20574
imp 20575 89
imp 20572 20576
imp 20567 20577
* 1066 142
+ 20579 51
s 20580
+ 20581 1
= 20582 17
imp 20583 89
all 20584
imp 20585 89
= 20582 5
imp 20587 89
all 20588
imp 20589 89
imp 123 20590
imp 20586 20591
all 20592
s 1508
spec 140 20594 3292
spec 20593 1508 20595
spec 20578 1508 20596
* 1066 183
+ 20598 1
= 20599 20384
imp 20600 89
all 20601
imp 20602 89
= 20550 20598
imp 20604 89
all 20605
imp 20606 89
* 1066 424
= 20563 20608
imp 20609 89
all 20610
imp 20611 89
+ 20608 1
= 20613 5
imp 20614 89
all 20615
imp 20616 89
imp 20617 20576
imp 20612 20618
* 1066 6
spec 20593 20620 20595
spec 20619 1508 20621
= 20594 20620
= 20549 1
imp 20624 20576
spec 125 20594 3292
spec 20625 20620 20626
+ 51 18217
+ 51 20628
= 1 20598
= 20598 1
* 3330 4782
* 3330 8281
= 20633 1
+ 4782 4782
+ 8281 8281
= 20636 1
+ 5 4782
+ 51 20638
+ 17 8281
+ 51 20640
= 20641 257
spec 10920 5 10921
refl 20639
law 20644
subst 20642 20638 20628 20643 20645
spec 10804 4782 10805
subst 20637 20639 20629 20646 20647
+ 10808 10808
+ 10811 10811
= 20650 1
+ 4782 10808
+ 8281 10811
= 20653 10802
refl 20652
law 20655
subst 20654 10808 4782 10854 20656
+ 1 10811
= 20650 20658
refl 20649
law 20660
subst 20659 10808 4782 10854 20661
subst 20651 20652 20635 20657 20662
spec 4892 4782 4898
subst 20634 20649 20635 20663 20664
subst 20634 20635 20629 20648 20665
* 3330 6
* 3330 183
= 20668 4890
refl 20667
law 20670
subst 20669 6 4782 8326 20671
= 20598 10758
refl 20620
law 20674
subst 20673 1066 3330 3351 20675
subst 20631 20667 20632 20672 20676
subst 20631 20632 20629 20666 20677
subst 20630 20620 20629 20678 20675
+ 20628 51
+ 17 17
+ 51 20681
+ 20682 51
= 20683 1
+ 18217 51
+ 51 20685
+ 20681 51
+ 51 20687
= 20688 257
= 20687 1
+ 5 4552
+ 17 8309
= 20692 25
refl 20691
law 20694
subst 20693 4552 4782 8308 20695
+ 20681 1
+ 17 25
= 20697 20698
= 174 10791
all 20700
spec 23 5 3292
spec 20701 5 20702
spec 20699 51 20703
subst 20690 20691 20638 20696 20704
subst 20690 20638 20628 20643 20705
refl 20686
law 20707
subst 20689 20685 20628 20706 20708
+ 20682 1
+ 51 20697
= 20710 20711
spec 4786 18217 4787
spec 20712 51 20713
subst 20684 20686 20629 20709 20714
s 20628
= 1 20683
+ 20628 0
s 20718
+ 20682 0
s 20720
= 20721 208
add0 20628
law 20723
refl 20719
law 20725
subst 20722 20718 20628 20724 20726
addS 20628 0
law 20728
subst 20684 20719 20716 20727 20729
refl 20680
law 20731
subst 20717 20680 20716 20730 20732
= 20549 208
= 20384 3327
subst 20735 1507 18217 18244 20480
subst 20386 20685 20628 20706 20736
refl 20594
law 20738
subst 20734 1508 20628 20737 20739
subst 20624 20716 20680 20733 20740
subst 20624 20680 20629 20715 20741
subst 20624 20629 20620 20679 20742
mp 20623 20627 20743
mp 20607 20622 20744
= 20366 20384
imp 20746 89
all 20747
imp 20748 89
= 20599 1507
imp 20750 89
all 20751
imp 20752 89
= 20613 18218
imp 20754 89
all 20755
imp 20756 89
= 20388 5
imp 20758 89
all 20759
imp 20760 89
imp 20761 20617
imp 20757 20762
* 1066 675
+ 20764 1
= 20765 17
imp 20766 89
all 20767
imp 20768 89
= 20765 5
imp 20770 89
all 20771
imp 20772 89
imp 123 20773
imp 20769 20774
all 20775
spec 140 20620 3292
spec 20776 1078 20777
spec 20763 1508 20778
= 20613 1507
imp 20780 89
all 20781
imp 20782 89
imp 5603 20783
imp 1750 20784
= 20388 1507
imp 20786 89
all 20787
imp 20788 89
imp 123 20789
imp 1750 20790
all 20791
= 20388 163
imp 20793 89
all 20794
imp 20795 89
imp 123 20796
imp 2350 20797
all 20798
all 20799
spec 172 1066 3292
spec 20800 1066 20801
spec 20792 6 20802
spec 20785 1 20803
mp 1750 20804 3990
spec 251 1 3292
spec 250 5 20806
mp 20548 20807 3292
mp 201 20805 20808
mp 20753 20779 20809
imp 18417 20761
spec 125 1078 3292
spec 20811 1508 20812
mp 1509 20813 3292
mp 20749 20810 20814
mp 20603 20745 20815
mp 20554 20597 20816
spec 107 1508 3292
mp 20560 20817 20818
mp 20554 20555 20819
mp 89 3292 20820
intro 20821
s 18218
+ 20823 1
= 20824 18218
imp 20825 89
all 20826
imp 20827 89
spec 196 1507 3292
= 20388 18218
imp 20830 89
all 20831
imp 20832 89
s 20401
+ 20834 1
= 20835 20401
imp 20836 89
all 20837
imp 20838 89
= 20402 5
imp 20840 89
all 20841
imp 20842 89
= 20835 5
imp 20844 89
all 20845
imp 20846 89
imp 20843 20847
imp 20839 20848
s 20579
+ 20850 1
= 20851 17
imp 20852 89
all 20853
imp 20854 89
= 20851 5
imp 20856 89
all 20857
imp 20858 89
imp 123 20859
imp 20855 20860
all 20861
spec 140 3242 3292
spec 20862 1507 20863
spec 20849 1507 20864
= 20366 18218
imp 20866 89
all 20867
imp 20868 89
= 20824 1507
imp 20870 89
all 20871
imp 20872 89
= 20835 18218
imp 20874 89
all 20875
imp 20876 89
imp 20761 20847
imp 20877 20878
spec 20862 1078 20863
spec 20879 1507 20880
= 3242 1078
= 20823 1
imp 20883 20847
spec 125 3242 3292
spec 20884 1078 20885
subst 18189 1078 1508 3292 18192
subst 20385 1508 20628 20737 20480
s 18217
= 1 20687
+ 18217 0
s 20891
+ 20681 0
s 20893
= 20894 208
add0 18217
law 20896
refl 20892
law 20898
subst 20895 20891 18217 20897 20899
addS 18217 0
law 20901
subst 20690 20892 20889 20900 20902
refl 20685
law 20904
subst 20890 20685 20889 20903 20905
= 20823 208
refl 3242
law 20908
subst 20907 1507 18217 18244 20909
subst 20883 20889 20685 20906 20910
subst 20883 20685 20628 20706 20911
subst 20883 20628 1508 20888 20912
subst 20883 1508 1078 20887 20913
mp 20882 20886 20914
mp 20873 20881 20915
spec 20792 1 20802
spec 20791 5 20917
mp 1750 20918 3990
mp 219 20919 3292
mp 20869 20916 20920
mp 20828 20865 20921
spec 107 1507 3292
mp 20833 20922 20923
mp 20828 20829 20924
mp 89 3292 20925
intro 20926
mp 20548 20822 20927
intro 20928
dne 20929
intro 20930
gen 20931
gen 20932
mp 1512 20547 20933
intro 20934
imp 17928 1091
spec 1093 5 3292
spec 20936 1 20937
mp 1090 20938 3292
imp 206 4105
imp 4105 206
imp 20941 89
imp 20940 20942
imp 206 4090
imp 4090 206
imp 20945 89
imp 20944 20946
imp 20947 89
imp 17928 20948
imp 206 4262
imp 4262 206
imp 20951 89
imp 20950 20952
imp 20953 89
imp 1482 20954
all 20955
spec 1460 5 3292
spec 20956 1066 20957
spec 20949 1 20958
mp 1090 20959 3292
mp 20940 3292 3292
intro 20961
intro 20962
mp 20943 20960 20963
intro 20964
dne 20965
mp 206 20966 3292
mp 4105 17868 20967
mp 1831 3292 20968
intro 20969
mp 207 20939 20970
intro 20971
gen 20972
intro 20973
mp 1501 3292 20974
= 0 51
= 257 51
imp 20977 89
all 20978
imp 20979 89
spec 5779 51 5780
spec 361 0 3292
mp 20980 20981 20982
spec 17990 1 3292
mp 1090 20984 3292
imp 17928 206
all 20986
imp 1831 20987
imp 20987 1831
imp 20989 89
imp 20988 20990
spec 1496 5 3292
mp 20988 3292 3292
intro 20993
intro 20994
mp 20991 20992 20995
intro 20996
dne 20997
mp 1831 20998 3292
spec 20986 1 20999
mp 1090 21000 3292
subst 1068 1 0 21001 3315
subst 3441 1 51 20985 21002
mp 20976 20983 21003
mp 89 3292 21004
intro 21005
gen 21006
mp 17988 17989 21007
intro 21008
dne 21009
intro 21010
intro 21011
mp 1502 20975 21012
intro 21013
gen 21014
mp 1506 20935 21015
intro 21016
imp 1060 206
all 21018
imp 370 21019
imp 15328 21020
spec 1488 1 3292
spec 1487 0 21022
spec 21021 1066 21023
mp 17818 21024 17881
= 3330 1066
spec 1071 51 3292
mp 21026 21027 4965
intro 21028
mp 1073 21025 21029
intro 21030
mp 1492 3292 21031
spec 20986 1 3292
mp 1090 21033 3292
subst 17606 1 0 21034 18022
mp 17828 3292 21035
intro 21036
gen 21037
mp 17988 17989 21038
intro 21039
dne 21040
mp 17818 17821 21041
mp 1103 4633 21042
intro 21043
mp 1493 21032 21044
intro 21045
gen 21046
mp 1497 21017 21047
intro 21048
imp 1000 119
imp 2192 21050
imp 1320 21051
all 21052
spec 1310 5 3292
spec 21053 1 21054
spec 1308 17 21055
= 15355 1218
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
+ 292 1151
= 1150 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
+ 292 1149
= 21072 1152
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 21079 1159
imp 21071 21080
+ 127 1393
= 21082 15409
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
= 15206 15409
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21089 21096
imp 15644 21097
all 21098
all 21099
spec 1332 5 3292
spec 21100 1 21101
spec 1330 127 21102
spec 21081 17 21103
imp 994 2948
= 1030 490
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
imp 541 21110
imp 21111 89
imp 611 21112
imp 21113 89
imp 21105 21114
imp 21115 89
= 1160 21064
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21116 21123
imp 995 4457
= 1049 292
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 249 21130
imp 21131 89
imp 366 21132
imp 21133 89
imp 21125 21134
imp 21135 89
+ 636 379
= 1133 21137
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21136 21144
all 21145
spec 1228 127 3292
spec 21146 5 21147
spec 21124 1 21148
mp 1482 21149 3292
mp 15400 21104 21150
mp 21063 21151 3292
mp 1225 21056 21152
mp 1479 3292 3292
intro 21154
intro 21155
mp 1481 3292 21156
intro 21157
dne 21158
= 257 424
imp 21160 89
all 21161
imp 21162 89
= 257 675
imp 21164 89
all 21165
imp 21166 89
imp 16697 370
imp 21167 21168
spec 4536 183 4537
spec 21169 5 21170
imp 112 361
spec 190 0 3292
spec 21172 17 21173
mp 15001 21174 15003
mp 21163 21171 21175
mp 5599 21176 3292
mp 366 21159 21177
mp 1477 21178 18568
intro 21179
dne 21180
mp 249 21153 21181
mp 5599 21182 3292
intro 21183
gen 21184
intro 21185
intro 21186
gen 21187
gen 21188
gen 21189
mp 1489 21049 21190
intro 21191
= 15346 1134
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
+ 0 1151
= 1160 21200
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 1122
spec 1147 5 3292
spec 21208 17 21209
+ 17 1235
= 21211 1248
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 1320 21218
all 21219
spec 1171 5 3292
spec 21220 1 21221
spec 1169 17 21222
+ 490 1151
= 1160 21224
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 1041 21231
spec 15304 5 15305
spec 21232 1 21233
mp 1060 21234 3292
mp 1225 21223 21235
subst 15386 1 0 3292 21236
mp 21199 21210 21237
intro 21238
mp 1453 3292 21239
imp 994 206
= 1030 0
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 541 21246
imp 21247 89
imp 611 21248
imp 21249 89
imp 21241 21250
imp 21251 89
imp 21252 89
all 21253
imp 1445 89
all 21255
imp 21256 89
spec 1064 0 3292
spec 21257 5 21258
imp 2186 206
+ 1151 5
= 21261 0
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 1000 21266
imp 21267 89
imp 485 21268
imp 21269 89
imp 21260 21270
imp 21271 89
imp 21272 206
spec 1447 17 3292
spec 21273 1 21274
mp 21252 21275 3292
= 15372 21200
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 119
imp 119 21283
imp 21285 89
imp 21284 21286
= 17 142
imp 2186 21288
+ 1151 127
= 21290 490
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
imp 19345 21295
imp 21296 89
imp 485 21297
imp 21298 89
imp 21289 21299
imp 21300 89
+ 292 1235
+ 0 1238
= 21302 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21310 1193
imp 1193 21310
imp 21312 89
imp 21311 21313
imp 21314 89
imp 21272 21315
imp 21301 21316
= 5 490
imp 1361 21318
= 1368 292
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
imp 629 21324
imp 21325 89
imp 1367 21326
imp 21327 89
imp 21319 21328
imp 21329 89
imp 1361 206
= 1381 0
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 1186 21336
imp 21337 89
imp 1367 21338
imp 21339 89
imp 21331 21340
imp 21341 89
+ 636 1393
+ 0 1395
= 21343 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
imp 21351 119
imp 119 21351
imp 21353 89
imp 21352 21354
imp 21355 89
imp 21342 21356
imp 21330 21357
all 21358
= 5 292
imp 5771 21360
= 15059 636
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 797 21366
imp 21367 89
imp 5778 21368
imp 21369 89
imp 21361 21370
imp 21371 89
imp 5771 1047
+ 1395 5
= 21374 127
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 11094 21379
imp 21380 89
imp 5778 21381
imp 21382 89
imp 21373 21383
imp 21384 89
+ 804 6542
= 21386 15645
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 119
imp 119 21393
imp 21395 89
imp 21394 21396
imp 21397 89
imp 21385 21398
imp 21372 21399
all 21400
all 21401
imp 15091 1362
= 15097 142
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
imp 1965 21408
imp 21409 89
imp 15096 21410
imp 21411 89
imp 21403 21412
imp 21413 89
imp 15091 1047
+ 6134 5
= 21416 127
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 11188 21421
imp 21422 89
imp 15096 21423
imp 21424 89
imp 21415 21425
imp 21426 89
+ 490 6498
+ 142 6162
= 21428 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 21436 119
imp 119 21436
imp 21438 89
imp 21437 21439
imp 21440 89
imp 21427 21441
imp 21414 21442
all 21443
all 21444
all 21445
spec 1414 17 3292
spec 21446 127 21447
spec 21402 0 21448
spec 21359 5 21449
spec 21317 1 21450
mp 1428 21451 3292
mp 21252 21452 3292
mp 21284 3292 3292
intro 21454
intro 21455
mp 21287 21453 21456
intro 21457
dne 21458
= 21211 21303
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
imp 1847 21466
spec 1267 17 3292
spec 21467 127 21468
mp 2250 21469 3292
mp 21283 21459 21470
subst 1193 1 0 21276 21471
mp 995 3292 21472
intro 21473
gen 21474
mp 21254 21259 21475
intro 21476
dne 21477
intro 21478
mp 1454 21240 21479
intro 21480
intro 21481
gen 21482
gen 21483
gen 21484
mp 1461 21192 21485
intro 21486
imp 995 18100
+ 70 0
= 21489 0
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
imp 366 21494
imp 21495 89
imp 366 21496
imp 21497 89
imp 21488 21498
imp 21499 89
= 1417 0
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
imp 854 21505
imp 21506 89
imp 611 21507
imp 21508 89
imp 996 21509
imp 21510 89
imp 21252 119
imp 21511 21512
imp 2186 995
= 2193 0
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 2192 21519
imp 21520 89
imp 485 21521
imp 21522 89
imp 21514 21523
imp 21524 89
imp 21272 119
imp 21525 21526
all 21527
all 21513
all 21529
spec 1433 0 3292
spec 21530 5 21531
spec 21528 1 21532
spec 21513 0 21533
mp 1445 21534 3292
mp 21488 3292 18113
mp 366 3292 3292
+ 10584 0
= 21538 0
spec 21491 0 3292
+ 10585 0
= 21541 1
= 21541 4555
refl 21538
law 21544
subst 21543 10584 0 10588 21545
subst 21542 4049 0 4054 21546
mp 21539 21540 21547
intro 21548
mp 21493 21537 21549
intro 21550
intro 21551
mp 21497 21536 21552
intro 21553
mp 21500 21535 21554
intro 21555
gen 21556
gen 21557
mp 1448 21487 21558
intro 21559
imp 19345 1419
imp 21561 89
= 2193 490
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
imp 2192 21567
imp 21568 89
imp 1176 21564
imp 21570 89
imp 16281 89
imp 119 21572
= 676 490
imp 21574 89
all 21575
imp 21576 89
+ 1149 127
= 21578 490
imp 21579 89
imp 21577 21580
imp 21581 89
= 4148 292
imp 21583 89
all 21584
imp 21585 89
+ 10361 142
= 21587 292
imp 21588 89
imp 21586 21589
imp 21590 89
+ 1235 1
= 21592 292
imp 21593 89
imp 11094 21594
imp 21595 89
imp 5538 89
imp 37 21597
imp 21598 89
imp 21596 21599
imp 21591 21600
= 5330 636
imp 21602 89
all 21603
imp 21604 89
* 292 127
+ 21606 490
= 21607 636
imp 21608 89
imp 21605 21609
imp 21610 89
+ 1393 1
= 21612 636
imp 21613 89
imp 11188 21614
imp 21615 89
= 490 1
imp 21617 89
imp 1192 21618
imp 21619 89
imp 21616 21620
imp 21611 21621
all 21622
* 636 142
+ 21624 17
= 21625 804
imp 21626 89
imp 16682 21627
imp 21628 89
= 7 804
imp 21630 89
all 21631
imp 21632 89
+ 6542 1
= 21634 804
imp 21635 89
imp 21633 21636
imp 21637 89
= 142 5
imp 21639 1194
imp 21640 89
imp 21638 21641
imp 21629 21642
all 21643
all 21644
= 779 837
imp 21646 89
all 21647
imp 21648 89
+ 6822 17
= 21650 837
imp 21651 89
imp 21649 21652
imp 21653 89
= 7 837
imp 21655 89
all 21656
imp 21657 89
+ 6498 1
= 21659 837
imp 21660 89
imp 21658 21661
imp 21662 89
imp 21663 1196
imp 21654 21664
all 21665
all 21666
all 21667
= 1178 2363
imp 21669 89
imp 1176 21670
imp 21671 89
= 1187 2363
imp 21673 89
imp 1186 21674
imp 21675 89
imp 21676 1196
imp 21672 21677
all 21678
all 21679
all 21680
all 21681
spec 1203 490 3292
spec 21682 142 21683
spec 21668 5 21684
spec 21645 127 21685
spec 21623 1 21686
spec 21601 17 21687
mp 21582 21688 3292
mp 21571 21689 3292
mp 16281 3292 3292
intro 21691
intro 21692
mp 21573 21690 21693
intro 21694
dne 21695
intro 21696
mp 1176 3292 3292
mp 21563 21698 3292
intro 21699
mp 21571 21697 21700
mp 16281 3292 21701
intro 21702
gen 21703
mp 21565 3292 21704
intro 21705
dne 21706
intro 21707
mp 21566 3292 3292
intro 21709
intro 21710
mp 21568 3292 21711
intro 21712
dne 21713
mp 21566 21708 21714
intro 21715
mp 2192 3292 3292
intro 21717
intro 21718
mp 21568 3292 21719
intro 21720
dne 21721
mp 2192 21716 21722
intro 21723
imp 2186 15057
imp 485 21569
imp 21726 89
imp 21725 21727
mp 21726 3292 3292
intro 21729
intro 21730
mp 21728 3292 21731
intro 21732
dne 21733
= 0 127
imp 21735 89
= 2 142
imp 21737 89
all 21738
imp 21739 89
spec 3444 127 3445
spec 112 127 3292
mp 21740 21741 21742
subst 206 0 127 3292 3487
mp 2186 3292 21744
intro 21745
mp 21736 21743 21746
mp 485 21734 21747
mp 21569 21724 21748
intro 21749
mp 19345 3292 3292
mp 1418 21751 3292
intro 21752
mp 21562 21750 21753
mp 37 3292 21754
intro 21755
gen 21756
mp 1420 3292 21757
intro 21758
dne 21759
intro 21760
mp 1421 3292 3292
intro 21762
intro 21763
mp 1423 3292 21764
intro 21765
dne 21766
mp 1421 21761 21767
intro 21768
mp 854 3292 3292
intro 21770
intro 21771
mp 1423 3292 21772
intro 21773
dne 21774
mp 854 21769 21775
intro 21776
mp 1425 3292 3292
intro 21778
intro 21779
mp 1427 3292 21780
intro 21781
dne 21782
mp 611 21783 15008
mp 1424 21777 21784
mp 119 3292 21785
intro 21786
mp 1029 3292 3292
intro 21788
intro 21789
mp 1040 3292 21790
intro 21791
dne 21792
mp 994 21793 3292
subst 1068 1 127 21794 3315
mp 1416 3292 3292
intro 21796
intro 21797
mp 1427 3292 21798
intro 21799
dne 21800
mp 994 21801 3292
subst 1193 127 1 21795 21802
mp 119 3292 21803
intro 21804
mp 2237 21787 21805
intro 21806
dne 21807
intro 21808
intro 21809
gen 21810
gen 21811
gen 21812
gen 21813
mp 1434 21560 21814
intro 21815
+ 142 6542
= 21817 15424
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
= 779 292
imp 21825 89
all 21826
imp 21827 89
imp 11094 1193
imp 21828 21829
imp 21824 21830
imp 11188 119
imp 1965 21832
imp 15574 21833
all 21834
spec 1310 142 3292
spec 21835 5 21836
spec 21831 1 21837
= 21082 15207
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
= 21817 15591
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 15589 21824
imp 21852 21853
= 21428 15238
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
= 21428 15567
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 15574 21868
imp 21861 21869
all 21870
* 837 5
+ 142 21872
+ 127 6257
= 21873 21874
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
+ 127 21872
+ 17 6257
= 21882 21883
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
= 21873 21883
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21890 21897
imp 21881 21898
all 21899
all 21900
spec 1332 142 3292
spec 21901 5 21902
spec 21871 127 21903
spec 21854 1 21904
imp 5771 2948
= 21374 490
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 11094 21911
imp 21912 89
imp 5778 21913
imp 21914 89
imp 21906 21915
imp 21916 89
imp 21917 15598
spec 21146 142 21147
spec 21918 5 21919
mp 1379 21920 3292
mp 21845 21905 21921
+ 490 6134
= 15582 21923
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 15559 15589
imp 21930 21931
+ 636 6498
= 21933 15238
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
= 21933 15567
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 15574 21947
imp 21940 21948
all 21949
spec 21901 127 21902
spec 21950 17 21951
spec 21932 1 21952
mp 1403 21953 3292
= 15274 1396
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
= 15590 15218
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 15431 21968
spec 15609 1 15610
spec 21969 17 21970
imp 5771 1028
= 21374 142
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
imp 11094 21977
imp 21978 89
imp 5778 21979
imp 21980 89
imp 21972 21981
imp 21982 89
= 15590 21923
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21983 21990
spec 15304 142 15305
spec 21991 1 21992
mp 1392 21993 3292
mp 21961 21971 21994
mp 21096 21954 21995
mp 15416 21922 21996
mp 21089 21838 21997
mp 1376 3292 3292
intro 21999
intro 22000
mp 1378 3292 22001
intro 22002
dne 22003
= 0 142
imp 22005 89
= 2 490
imp 22007 89
all 22008
imp 22009 89
spec 3444 142 3445
spec 112 142 3292
mp 22010 22011 22012
subst 206 0 142 3292 3487
mp 1361 3292 22014
intro 22015
mp 22006 22013 22016
mp 1367 22004 22017
mp 629 3292 3292
intro 22019
intro 22020
mp 1374 22018 22021
intro 22022
dne 22023
mp 629 21998 22024
mp 1389 3292 3292
intro 22026
intro 22027
mp 1391 3292 22028
intro 22029
dne 22030
mp 1367 22031 22017
mp 1186 3292 3292
intro 22033
intro 22034
mp 1387 22032 22035
intro 22036
dne 22037
mp 1186 22025 22038
mp 119 3292 22039
intro 22040
mp 1380 3292 3292
intro 22042
intro 22043
mp 1391 3292 22044
intro 22045
dne 22046
mp 1361 22047 3292
subst 1068 1 17 22048 3315
+ 490 1344
+ 142 48
= 22050 22051
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 22058 16281
imp 16281 22058
imp 22060 89
imp 22059 22061
+ 292 1344
= 22063 1346
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
imp 22070 5538
imp 5538 22070
imp 22072 89
imp 22071 22073
imp 22074 89
spec 1359 127 3292
spec 22075 17 22076
mp 22059 3292 3292
intro 22078
intro 22079
mp 22062 22077 22080
intro 22081
dne 22082
+ 292 69
= 22084 15540
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
subst 22091 142 0 3292 3292
mp 22058 22083 22092
subst 5538 17 1 22049 22093
mp 1363 3292 3292
intro 22095
intro 22096
mp 1378 3292 22097
intro 22098
dne 22099
mp 1361 22100 3292
subst 1193 127 1 22094 22101
mp 119 3292 22102
intro 22103
mp 14571 22041 22104
intro 22105
dne 22106
intro 22107
mp 1404 3292 22108
= 21082 1396
imp 22110 89
all 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
= 1394 15637
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
= 15582 15645
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 21824 15589
imp 22130 22131
spec 21950 5 21951
spec 22132 17 22133
= 15590 15645
imp 22135 89
all 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
imp 21824 22141
spec 15609 5 15610
spec 22142 127 22143
mp 21845 22144 21921
mp 22123 22134 22145
subst 1047 5 1 3292 5218
subst 21990 1 5 22147 21994
mp 22116 22146 22148
intro 22149
mp 1405 22109 22150
intro 22151
intro 22152
intro 22153
gen 22154
gen 22155
gen 22156
gen 22157
gen 22158
mp 1415 21816 22159
intro 22160
+ 142 7493
= 22162 1
= 1345 1
= 1345 128
refl 1346
law 22166
subst 22165 48 0 8948 22167
subst 22164 8312 17 9460 22168
subst 22163 1346 17 22169 3292
= 1 22162
= 22162 143
refl 1345
law 22173
subst 22172 1344 0 8943 22174
subst 22163 9457 127 19740 22175
subst 22171 1345 127 22176 22174
subst 5538 1345 17 22170 22177
mp 16281 3292 22178
intro 22179
gen 22180
mp 1349 3292 22181
intro 22182
dne 22183
mp 37 3292 22184
intro 22185
gen 22186
mp 1352 3292 22187
intro 22188
dne 22189
intro 22190
mp 1354 3292 22191
+ 142 1344
= 22193 1346
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
+ 17 1344
= 22201 1346
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
spec 1342 0 3292
spec 22208 5 22209
subst 22200 5 1 3292 22210
intro 22211
mp 1355 22192 22212
intro 22213
gen 22214
gen 22215
mp 1360 22161 22216
intro 22217
+ 5 10585
+ 5 70
= 22219 22220
imp 22221 89
all 22222
imp 22223 89
spec 1339 0 3292
+ 1 10584
= 22226 22226
spec 22222 0 3292
refl 22226
law 22229
mp 22227 22228 22230
intro 22231
mp 22224 22225 22232
intro 22233
gen 22234
gen 22235
mp 1343 22218 22236
intro 22237
= 21933 15654
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
+ 804 21872
+ 292 6257
= 22246 22247
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
* 804 148
+ 636 22255
= 22256 15654
imp 22257 89
all 22258
imp 22259 89
spec 22252 150 3292
* 636 150
+ 292 22262
* 636 25
+ 142 22264
= 22263 22265
spec 22258 25 3292
= 22256 1
+ 292 15678
+ 22269 6542
* 804 142
+ 636 22271
* 804 17
+ 22272 22273
= 22274 1
+ 490 15835
+ 22276 6542
+ 292 6822
+ 22278 22273
= 22279 1
+ 15217 15835
+ 292 22273
+ 22282 6822
= 22283 1
+ 15645 15835
+ 21428 6822
= 22286 1
+ 15814 142
+ 6466 22288
* 804 150
+ 490 22290
= 1 22291
= 22291 1
+ 6466 15814
+ 142 22294
* 5 804
* 127 804
+ 22296 22297
+ 490 22298
= 22299 1
+ 142 15814
+ 6466 22301
+ 490 22297
+ 22296 22303
+ 22296 1
= 22304 22305
spec 9802 15814 9803
refl 22302
law 22308
subst 22306 22301 22288 22307 22309
+ 490 22305
+ 22296 9800
= 22311 22312
spec 9815 6466 9816
spec 22313 15814 22314
subst 22300 22302 22289 22310 22315
= 22291 9800
= 22290 1
* 636 42
* 804 1296
= 22320 1
+ 6134 15835
+ 6498 6822
= 22323 1
+ 6466 15835
+ 22296 6822
= 22326 22305
* 1 804
= 6162 22328
spec 66 636 3292
spec 22329 17 22330
refl 22325
law 22332
subst 22327 15835 15814 22331 22333
+ 1 6822
= 22323 22335
spec 22329 1 22330
refl 22322
law 22338
subst 22336 6134 6466 22337 22339
subst 22324 22325 22294 22334 22340
* 804 8
+ 6498 6162
= 22342 22343
* 837 8
+ 21872 6257
= 22345 22346
all 22347
spec 74 636 3292
spec 22348 1 22349
spec 22344 17 22350
subst 22321 22322 22294 22341 22351
= 22290 6162
spec 8286 1 8287
refl 22264
law 22355
subst 22353 25 42 22354 22356
subst 22318 22319 22294 22352 22357
refl 22265
law 22359
subst 22317 22264 22294 22358 22360
subst 22293 22295 22289 22316 22361
subst 22292 22265 22289 22362 22360
+ 6466 142
+ 22364 15814
+ 22296 490
+ 22366 22297
= 22367 1
+ 22366 1
= 22369 22312
* 17 837
+ 22371 5
+ 22372 1
+ 22371 8
= 22373 22374
all 22375
spec 23 6466 3292
spec 22376 142 22377
spec 22370 15814 22378
subst 22368 22302 22289 22310 22379
+ 22364 15835
+ 22366 6822
= 22382 22369
refl 22381
law 22384
subst 22383 15835 15814 22331 22385
= 22286 22335
= 21428 1
+ 142 6466
spec 9802 6466 9803
= 21428 9800
refl 15645
law 22392
subst 22391 6134 6466 22337 22393
subst 22388 22389 22364 22390 22394
refl 22285
law 22396
subst 22387 15645 22364 22395 22397
subst 22287 22381 22365 22386 22398
subst 22287 22365 22289 22380 22399
subst 22287 22289 22265 22363 22400
= 22283 22335
refl 22281
law 22403
subst 22402 15217 15645 3292 22404
subst 22284 22285 22265 22401 22405
+ 15814 490
+ 15711 22407
= 1 22283
+ 15711 490
+ 22410 15814
* 17 804
+ 22412 292
+ 22413 22297
= 22414 1
+ 490 15814
+ 15711 22416
+ 292 22297
+ 22412 22418
+ 22412 1
= 22419 22420
+ 1 292
= 9812 22422
spec 15 490 3292
spec 22423 15814 22424
refl 22417
law 22426
subst 22421 22416 22407 22425 22427
+ 22413 1
+ 22412 9812
= 22429 22430
* 127 837
+ 22432 5
+ 22433 1
+ 22432 8
= 22434 22435
all 22436
spec 23 15711 3292
spec 22437 490 22438
spec 22431 15814 22439
subst 22415 22417 22408 22428 22440
+ 22410 15835
+ 22413 6822
= 22443 22429
refl 22442
law 22445
subst 22444 15835 15814 22331 22446
= 22282 1
+ 490 15711
spec 22423 15711 22424
= 22282 9812
spec 22329 5 22330
refl 15217
law 22453
subst 22451 6542 15711 22452 22454
subst 22448 22449 22410 22450 22455
subst 22402 15217 22410 22456 22404
subst 22284 22442 22411 22447 22457
subst 22284 22411 22408 22441 22458
subst 22409 22281 22408 22459 22404
+ 22407 15711
+ 22297 292
+ 22462 22412
= 22463 1
+ 15814 22410
+ 22297 22420
+ 22297 1
+ 22412 22467
= 22466 22468
* 142 837
+ 22470 8
+ 22470 1
+ 5 22472
= 22471 22473
all 22474
spec 34 15814 3292
spec 22475 15711 22476
spec 22469 490 22477
+ 15814 22449
+ 292 22412
+ 22297 22480
= 22481 22467
refl 22479
law 22483
subst 22482 22449 22410 22450 22484
+ 22462 1
+ 22297 9812
= 22486 22487
+ 22470 5
+ 22489 1
= 22490 22471
all 22491
spec 23 15814 3292
spec 22492 490 22493
spec 22488 15711 22494
subst 22464 22479 22465 22485 22495
subst 22464 22465 22408 22478 22496
+ 22407 6542
+ 22462 22273
= 22499 22486
refl 22498
law 22501
subst 22500 6542 15711 22452 22502
+ 1 22273
= 22279 22504
= 22278 1
= 22278 9812
refl 22276
law 22508
subst 22507 15835 15814 22331 22509
subst 22506 22416 22407 22425 22510
refl 22277
law 22512
subst 22505 22276 22407 22511 22513
subst 22280 22498 22461 22503 22514
subst 22280 22461 22408 22497 22515
subst 22280 22408 22281 22460 22516
subst 22280 22281 22265 22406 22517
= 22274 22504
refl 22270
law 22520
subst 22519 22269 22276 3292 22521
subst 22275 22277 22265 22518 22522
+ 5277 292
+ 15711 22524
= 1 22274
+ 22524 15711
+ 5376 636
+ 22528 22412
= 22529 1
+ 15711 292
+ 5277 22531
+ 5376 22420
+ 5376 1
+ 22412 22534
= 22533 22535
+ 5255 8
+ 5255 1
+ 5 22538
= 22537 22539
all 22540
spec 34 5277 3292
spec 22541 15711 22542
spec 22536 292 22543
+ 292 15711
+ 5277 22545
+ 636 22412
+ 5376 22547
= 22548 22534
+ 1 636
= 16674 22550
spec 15 292 3292
spec 22551 15711 22552
refl 22546
law 22554
subst 22549 22545 22531 22553 22555
+ 22528 1
+ 5376 16674
= 22557 22558
+ 5255 5
+ 22560 1
= 22561 22537
all 22562
spec 23 5277 3292
spec 22563 292 22564
spec 22559 15711 22565
subst 22530 22546 22532 22556 22566
subst 22530 22532 22525 22544 22567
+ 22524 6542
+ 22528 22273
= 22570 22557
refl 22569
law 22572
subst 22571 6542 15711 22452 22573
= 22272 1
+ 292 5277
spec 22551 5277 22552
= 22272 16674
spec 22329 127 22330
refl 22269
law 22580
subst 22578 15678 5277 22579 22581
subst 22575 22576 22524 22577 22582
subst 22519 22269 22524 22583 22521
subst 22275 22569 22527 22574 22584
subst 22275 22527 22525 22568 22585
subst 22526 22270 22525 22586 22521
+ 15711 5277
+ 292 22588
+ 22412 5376
+ 636 22590
= 22591 1
+ 15711 22576
+ 636 5376
+ 22412 22594
= 22595 22420
refl 22593
law 22597
subst 22596 22576 22524 22577 22598
+ 636 22420
+ 22412 16674
= 22600 22601
+ 804 8
+ 5 16683
= 22603 22604
all 22605
spec 34 292 3292
spec 22606 15711 22607
spec 22602 5277 22608
subst 22592 22593 22525 22599 22609
= 22256 16674
= 22255 1
* 636 1296
* 804 1234
= 22614 1
+ 6542 15678
+ 22273 22271
= 22617 1
+ 15711 15678
+ 22412 22271
= 22620 22420
refl 22619
law 22622
subst 22621 15678 5277 22579 22623
+ 1 22271
= 22617 22625
refl 22616
law 22627
subst 22626 6542 15711 22452 22628
subst 22618 22619 22588 22624 22629
* 804 25
+ 22273 6162
= 22631 22632
spec 22348 5 22349
spec 22633 127 22634
subst 22615 22616 22588 22630 22635
= 22255 6162
spec 10114 5 10115
refl 22262
law 22639
subst 22637 150 1296 22638 22640
subst 22612 22613 22588 22636 22641
refl 22263
law 22643
subst 22611 22262 22588 22642 22644
subst 22268 22589 22525 22610 22645
subst 22268 22525 22270 22587 22646
subst 22268 22270 22265 22523 22647
mp 22266 22267 22648
intro 22649
mp 22260 22261 22650
intro 22651
mp 22254 3292 22652
intro 22653
gen 22654
mp 15648 3292 22655
intro 22656
dne 22657
mp 22245 3292 22658
intro 22659
gen 22660
mp 15651 3292 22661
intro 22662
dne 22663
mp 22130 3292 22664
intro 22665
gen 22666
mp 1251 3292 22667
intro 22668
dne 22669
mp 22123 3292 22670
intro 22671
gen 22672
mp 1254 3292 22673
intro 22674
dne 22675
intro 22676
intro 22677
gen 22678
gen 22679
gen 22680
gen 22681
mp 1333 22238 22682
intro 22683
= 779 10138
imp 22685 89
all 22686
imp 22687 89
imp 22688 136
imp 1327 22689
+ 5 490
= 184 22691
imp 22692 89
all 22693
imp 22694 89
imp 22695 123
imp 21089 22696
all 22697
spec 1304 17 3292
spec 22698 5 22699
spec 22690 1 22700
mp 1159 22701 3292
= 128 1296
imp 22703 89
all 22704
imp 22705 89
imp 749 5603
imp 19345 22707
spec 16700 17 16701
spec 22708 42 22709
mp 854 22710 3292
spec 22704 1 3292
mp 8306 22712 22354
intro 22713
mp 22706 22711 22714
mp 1300 22702 22715
mp 123 5202 22716
= 7 1237
imp 22718 89
all 22719
imp 22720 89
= 184 10138
imp 22722 89
all 22723
imp 22724 89
imp 22725 123
imp 1320 22726
spec 22698 1 22699
spec 22727 5 22728
= 21211 15198
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 1327 22736
= 15274 15637
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
imp 21089 22744
all 22745
spec 1171 17 3292
spec 22746 5 22747
spec 22737 1 22748
mp 1159 22749 3292
mp 1168 22729 22750
= 128 1237
imp 22752 89
all 22753
imp 22754 89
spec 14988 8488 14989
mp 541 22756 3292
= 18 8488
spec 22753 5 3292
spec 8286 5 8287
mp 22758 22759 22760
intro 22761
mp 22755 22757 22762
mp 22721 22751 22763
mp 219 22717 22764
intro 22765
intro 22766
intro 22767
gen 22768
gen 22769
gen 22770
mp 1311 22684 22771
intro 22772
+ 1296 1
= 22774 17
imp 22775 89
all 22776
imp 22777 89
= 779 1234
imp 22779 89
all 22780
imp 22781 89
+ 1234 1
= 22783 5
imp 22784 89
all 22785
imp 22786 89
imp 22787 5603
imp 22782 22788
spec 16700 42 16701
spec 22789 5 22790
mp 1300 22791 3292
imp 201 22787
imp 1320 22793
+ 17 490
+ 22795 1
= 22796 5
imp 22797 89
all 22798
imp 22799 89
imp 201 22800
imp 21089 22801
all 22802
spec 1294 17 3292
spec 22803 1 22804
spec 22794 5 22805
mp 1168 22806 22750
mp 215 19398 3292
mp 249 22807 22808
mp 22778 22792 22809
mp 19402 19403 22810
intro 22811
dne 22812
intro 22813
intro 22814
gen 22815
gen 22816
gen 22817
mp 1305 22773 22818
intro 22819
= 128 424
imp 22821 89
all 22822
imp 22823 89
imp 5603 136
imp 22824 22825
imp 123 749
imp 17402 22827
all 22828
spec 140 5 3292
spec 22829 6 22830
spec 22826 1 22831
mp 19975 22832 19989
mp 201 22833 3292
+ 8420 1
= 22835 17
imp 22836 89
all 22837
imp 22838 89
= 174 17
imp 22840 89
all 22841
imp 22842 89
= 22835 150
imp 22844 89
all 22845
imp 22846 89
+ 8450 1
= 22848 148
imp 22849 89
all 22850
imp 22851 89
= 149 5
imp 22853 89
all 22854
imp 22855 89
= 22848 5
imp 22857 89
all 22858
imp 22859 89
imp 22856 22860
imp 22852 22861
+ 490 292
+ 22863 1
= 22864 17
imp 22865 89
all 22866
imp 22867 89
= 22864 5
imp 22869 89
all 22870
imp 22871 89
imp 123 22872
imp 22868 22873
all 22874
spec 140 1237 3292
spec 22875 25 22876
spec 22862 5 22877
= 9800 5
imp 22879 89
all 22880
imp 22881 89
= 22848 9871
imp 22883 89
all 22884
imp 22885 89
imp 22882 22886
imp 19183 22887
+ 17748 1
= 22889 593
imp 22890 89
all 22891
imp 22892 89
imp 123 22893
imp 19193 22894
all 22895
+ 292 17
+ 22897 1
= 22898 150
imp 22899 89
all 22900
imp 22901 89
imp 123 22902
imp 19204 22903
all 22904
all 22905
spec 159 17 3292
spec 22906 17 22907
spec 22896 127 22908
spec 22888 1 22909
mp 14869 22910 19218
imp 207 22882
imp 5811 22912
spec 1232 127 3292
spec 22913 1 22914
mp 1847 22915 17790
mp 207 22916 3292
mp 749 22911 22917
mp 22847 22878 22918
= 150 1
imp 22920 22856
spec 125 25 3292
spec 22921 5 22922
mp 120 22923 3292
mp 22843 22919 22924
intro 22925
imp 16416 89
imp 16697 22927
spec 204 17 3292
spec 22928 5 22929
mp 5599 22930 3292
= 9457 1
= 9457 128
subst 22933 0 1 3480 9462
subst 22932 25 5 3292 22934
subst 16416 8312 5 22935 9463
mp 37 22931 22936
intro 22937
mp 207 22926 22938
mp 22839 3292 22939
intro 22940
gen 22941
mp 122 22834 22942
intro 22943
dne 22944
intro 22945
intro 22946
gen 22947
gen 22948
gen 22949
mp 1295 22820 22950
intro 22951
imp 21466 1847
spec 1147 17 3292
spec 22953 1 22954
+ 1269 1149
+ 9457 1151
= 22956 22957
imp 22958 89
all 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
+ 1237 1235
+ 8312 1238
= 22965 22966
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
= 1312 21303
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 22973 22980
+ 1234 1393
+ 1237 1395
= 22982 22983
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 22990 15644
all 22991
+ 1234 6542
+ 1237 6134
= 22993 22994
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
= 21817 15218
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
imp 23001 23008
all 23009
all 23010
spec 1259 17 3292
spec 23011 1 23012
spec 22992 0 23013
spec 22981 5 23014
+ 2413 1235
= 23016 1313
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
spec 22737 8 22748
mp 1277 23024 3292
subst 22736 8 8 10627 23025
subst 23023 5 4557 9467 23026
mp 22964 23015 23027
mp 21207 22955 23028
intro 23029
mp 1278 3292 23030
= 22956 1161
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
+ 2413 1238
= 21211 23039
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 23023 23046
spec 22746 8 22747
spec 23047 5 23048
+ 19736 1238
= 21211 23050
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
all 23055
imp 23056 89
imp 22980 22973
imp 15644 22990
all 23059
imp 23008 23001
all 23061
all 23062
spec 1264 17 3292
spec 23063 1 23064
spec 23060 0 23065
spec 23058 5 23066
spec 21467 1 21468
mp 1122 23068 3292
mp 21207 23067 23069
subst 23057 8 8 10627 23070
subst 23023 4557 5 8316 23071
mp 23038 23049 23072
intro 23073
mp 1279 23031 23074
intro 23075
gen 23076
gen 23077
gen 23078
mp 1285 22952 23079
intro 23080
= 1150 21200
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
* 127 0
+ 17 23089
= 23090 1134
imp 23091 89
all 23092
imp 23093 89
spec 23086 0 3292
= 22219 15321
spec 23092 1 3292
= 23090 1
= 163 1
+ 0 163
= 1 23100
= 23100 1
+ 0 6574
spec 3 6574 3292
= 23100 2
refl 15321
law 23106
subst 23105 70 6574 11495 23107
subst 23102 23103 6574 23104 23108
subst 23101 15321 6574 23109 23107
subst 23099 6574 15321 23110 11495
subst 14318 70 5 3292 14320
subst 1193 70 15321 23111 23112
= 23090 25
mul0 17
law 23115
refl 22219
law 23117
subst 23114 10585 0 23116 23118
subst 23098 4557 5 8316 23119
subst 23098 5 15321 23113 23120
mp 23096 23097 23121
intro 23122
mp 23094 23095 23123
intro 23124
mp 23088 3292 23125
intro 23126
gen 23127
mp 1144 3292 23128
intro 23129
dne 23130
intro 23131
gen 23132
gen 23133
mp 1268 23081 23134
intro 23135
+ 9844 1393
+ 8420 1395
= 23137 23138
imp 23139 89
all 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
+ 142 292
+ 23146 6542
+ 8450 6134
= 23147 23148
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
+ 9844 14111
= 23156 23138
imp 23157 89
all 23158
imp 23159 89
spec 23153 5 3292
spec 23158 1 3292
= 23156 1
+ 17 1247
+ 127 15682
= 23165 1
+ 17 1248
+ 127 15206
= 23168 1
+ 5539 1237
+ 8420 1393
= 1 23171
= 23171 1
+ 1237 5539
+ 8420 15812
= 23175 1
+ 5539 127
+ 17 23177
+ 15812 1
+ 127 23179
+ 15812 128
= 23180 23181
spec 9855 5539 9856
spec 23182 127 23183
+ 127 5539
+ 17 23185
+ 142 15812
+ 127 23187
= 23188 128
spec 10114 5539 10115
refl 23186
law 23191
subst 23189 23185 23177 23190 23192
+ 127 143
= 22835 23194
spec 9874 127 9875
spec 23195 5539 23196
subst 23176 23186 23178 23193 23197
subst 23176 23178 23170 23184 23198
= 23171 22835
refl 1239
law 23201
subst 23200 1238 5539 7244 23202
subst 23173 23174 23170 23199 23203
subst 23172 1239 23170 23204 23202
= 23168 128
= 15206 143
subst 23207 1238 5539 7244 15792
subst 15684 23185 23177 23190 23208
refl 23167
law 23210
subst 23206 1248 23177 23209 23211
subst 23169 23178 23170 23184 23212
subst 23169 23170 1239 23205 23213
= 23165 128
refl 23164
law 23216
subst 23215 1247 1248 3292 23217
subst 23166 23167 1239 23214 23218
* 5 490
+ 23220 1234
= 1 23165
+ 23220 142
+ 17 23223
+ 15689 1
+ 127 23225
+ 15689 128
= 23226 23227
spec 9855 23220 9856
spec 23228 142 23229
+ 142 23220
spec 9802 23220 9803
= 15682 9800
spec 6511 5 6512
refl 1247
law 23235
subst 23233 1235 23220 23234 23236
subst 15683 23231 23223 23232 23237
subst 23215 1247 23223 23238 23217
subst 23166 23224 23221 23230 23239
subst 23222 23164 23221 23240 23217
+ 1234 23220
+ 9844 15689
= 23243 1
+ 17 23231
+ 490 15689
+ 127 23246
= 23247 128
refl 23245
law 23249
subst 23248 23231 23223 23232 23250
spec 9870 23220 9876
subst 23244 23245 23224 23251 23252
subst 23244 23224 23221 23230 23253
= 23156 9868
refl 1236
law 23256
subst 23255 1235 23220 23234 23257
subst 23163 23242 23221 23254 23258
subst 23163 23221 23164 23241 23259
subst 23163 23164 1239 23219 23260
mp 1240 23162 23261
intro 23262
mp 23160 23161 23263
intro 23264
mp 23155 3292 23265
intro 23266
gen 23267
mp 1251 3292 23268
intro 23269
dne 23270
mp 23145 3292 23271
intro 23272
gen 23273
mp 1254 3292 23274
intro 23275
dne 23276
intro 23277
gen 23278
gen 23279
gen 23280
gen 23281
mp 1265 23136 23282
intro 23283
= 15682 1396
imp 23285 89
all 23286
imp 23287 89
spec 21928 5 3292
spec 23286 1 3292
= 23164 23167
+ 1 15682
+ 1 15206
= 23292 23293
= 15682 15206
imp 23294 23295
+ 1 22269
= 23297 13
= 22269 5
imp 23298 23299
all 23300
spec 46 1247 3292
spec 23301 1248 23302
spec 23296 17 23303
= 1 23168
subst 23305 23167 23170 23213 23211
subst 23173 23170 23167 23306 23204
subst 23163 1239 23167 23307 3292
= 1 23156
subst 23309 1236 23221 23259 23257
subst 23166 23221 1236 23310 23240
subst 23166 1236 23167 23308 23311
mp 23291 23304 23312
mp 1249 23290 23313
intro 23314
mp 23288 23289 23315
intro 23316
mp 21930 3292 23317
intro 23318
gen 23319
mp 1242 3292 23320
intro 23321
dne 23322
mp 1403 3292 23323
intro 23324
gen 23325
mp 1245 3292 23326
intro 23327
dne 23328
intro 23329
gen 23330
gen 23331
gen 23332
gen 23333
mp 1260 23284 23334
intro 23335
+ 163 1
= 23337 17
imp 23338 89
all 23339
imp 23340 89
= 128 163
imp 23342 89
all 23343
imp 23344 89
= 143 161
imp 23346 89
all 23347
imp 23348 89
= 162 5
imp 23350 89
all 23351
imp 23352 89
imp 23353 749
imp 23349 23354
imp 123 22882
imp 17335 23356
all 23357
spec 140 17 3292
spec 23358 70 23359
spec 23355 5 23360
= 143 1149
imp 23362 89
all 23363
imp 23364 89
imp 370 23365
spec 400 17 3292
spec 23366 1 23367
mp 370 23368 17220
mp 23345 23361 23369
imp 23099 23353
spec 125 70 3292
spec 23371 5 23372
mp 1142 23373 3292
mp 23341 23370 23374
intro 23375
= 163 379
subst 23377 1 0 3292 14320
subst 23099 10585 0 23116 23378
subst 1193 70 0 23379 23112
mp 995 3292 23380
intro 23381
mp 207 23376 23382
mp 132 3292 23383
intro 23384
gen 23385
mp 1144 3292 23386
intro 23387
dne 23388
intro 23389
intro 23390
gen 23391
gen 23392
mp 1233 23336 23393
intro 23394
= 23337 142
imp 23396 89
imp 1000 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 611 23402
imp 23403 89
imp 21241 23404
imp 23405 89
imp 23406 89
all 23407
imp 20466 89
imp 541 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 366 23414
imp 23415 89
imp 1018 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
spec 1026 17 3292
spec 23421 5 23422
= 1150 21224
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
spec 23428 1 3292
+ 127 10585
= 22220 23432
spec 1220 0 3292
= 1133 1
+ 163 17
= 23436 1
+ 142 23089
= 1 23438
= 23438 1
= 23438 143
refl 23432
law 23442
subst 23441 10585 0 23116 23443
subst 23440 9457 127 19740 23444
subst 23439 23432 127 23445 23443
= 162 490
imp 23447 89
imp 1186 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 485 23453
imp 23454 89
imp 21514 23455
imp 23456 89
imp 2186 2948
= 21261 490
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
imp 1000 23463
imp 23464 89
imp 485 23465
imp 23466 89
imp 23458 23467
imp 23468 89
imp 23469 23396
imp 23457 23470
imp 1361 995
= 19102 292
imp 23473 89
imp 11094 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 1367 23479
imp 23480 89
imp 23472 23481
imp 23482 89
imp 1361 4457
= 1381 292
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
imp 1186 23489
imp 23490 89
imp 1367 23491
imp 23492 89
imp 23484 23493
imp 23494 89
imp 23495 1188
imp 23483 23496
all 23497
= 1001 636
imp 23499 89
imp 1000 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 611 23505
imp 23506 89
imp 996 23507
imp 23508 89
imp 994 5788
= 1030 636
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
imp 541 23515
imp 23516 89
imp 611 23517
imp 23518 89
imp 23510 23519
imp 23520 89
= 980 292
imp 23521 23522
imp 23509 23523
all 23524
all 23525
spec 1216 127 3292
spec 23526 17 23527
spec 23498 1 23528
spec 23471 5 23529
mp 23406 23530 3292
mp 1428 23531 3292
subst 23437 127 23432 23446 23532
+ 6574 5
= 1 23436
= 23436 42
refl 1049
law 23537
subst 23536 70 6574 11495 23538
subst 23535 1049 23534 23539 23538
+ 5 6574
spec 8306 6574 8307
= 1133 25
refl 22220
law 23544
subst 23543 70 6574 11495 23545
subst 23435 23541 23534 23542 23546
subst 23435 23534 1049 23540 23547
subst 23435 1049 23432 23533 23548
mp 23433 23434 23549
intro 23550
mp 1222 23431 23551
intro 23552
mp 23430 3292 23553
intro 23554
gen 23555
mp 23408 23423 23556
intro 23557
dne 23558
intro 23559
gen 23560
gen 23561
gen 23562
mp 1229 23395 23563
intro 23564
imp 2186 994
= 19054 490
imp 23567 89
imp 1186 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 485 23573
imp 23574 89
imp 23566 23575
imp 23576 89
imp 23469 1005
imp 23577 23578
imp 485 23579
imp 23495 1191
imp 23483 23581
imp 1367 23582
all 23583
imp 23522 89
imp 541 23585
imp 23586 89
imp 23521 23587
imp 23509 23588
imp 611 23589
all 23590
all 23591
spec 1210 127 3292
spec 23592 17 23593
spec 23584 5 23594
spec 23580 1 23595
mp 611 23596 15008
mp 1012 23597 3292
mp 1041 23598 3292
mp 981 3292 3292
intro 23600
intro 23601
mp 983 23599 23602
intro 23603
dne 23604
mp 981 3292 23605
intro 23606
= 563 1
= 563 13
= 474 6574
subst 23610 17 0 3292 14062
subst 19125 1344 0 8943 23611
refl 980
law 23613
subst 23609 69 0 23612 23614
subst 23608 2 1 10624 23615
subst 23608 1 127 21794 23616
mp 981 3292 23617
intro 23618
mp 2237 23607 23619
intro 23620
dne 23621
intro 23622
intro 23623
gen 23624
gen 23625
gen 23626
gen 23627
mp 1217 23565 23628
intro 23629
mp 1009 3292 3292
intro 23631
intro 23632
mp 1011 3292 23633
intro 23634
dne 23635
mp 611 23636 3292
= 563 142
imp 23638 89
imp 2192 23639
imp 23640 89
+ 5762 1
= 23642 292
imp 23643 89
imp 11094 23644
imp 23645 89
imp 2187 89
imp 16416 23647
+ 1177 5
= 23649 490
imp 23650 89
imp 629 23651
imp 23652 89
+ 5762 17
= 23654 292
imp 23655 89
imp 21828 23656
imp 23657 89
imp 21596 21641
imp 23658 23659
= 676 636
imp 23661 89
all 23662
imp 23663 89
+ 2992 127
= 23665 636
imp 23666 89
imp 23664 23667
imp 23668 89
= 490 5
imp 23670 22927
imp 23671 89
imp 21616 23672
imp 23669 23673
all 23674
+ 5712 17
= 23676 804
imp 23677 89
imp 16682 23678
imp 23679 89
= 292 5
imp 23681 1194
imp 23682 89
imp 21638 23683
imp 23680 23684
all 23685
all 23686
spec 21668 127 21684
spec 23687 5 23688
spec 23675 1 23689
spec 23660 17 23690
mp 23653 23691 3292
mp 21571 23692 3292
mp 2187 3292 3292
intro 23694
intro 23695
mp 23648 23693 23696
intro 23697
dne 23698
subst 23646 5 17 23699 3292
intro 23700
mp 21571 23701 21700
mp 1182 3292 23702
intro 23703
gen 23704
mp 21565 3292 23705
intro 23706
dne 23707
intro 23708
mp 21566 23709 21714
intro 23710
mp 2192 23711 21722
intro 23712
mp 485 21734 3292
mp 21569 23713 23714
intro 23715
mp 1002 3292 3292
intro 23717
intro 23718
mp 1004 3292 23719
intro 23720
dne 23721
mp 1002 23716 23722
intro 23723
mp 1000 3292 3292
intro 23725
intro 23726
mp 1004 3292 23727
intro 23728
dne 23729
mp 1000 23724 23730
intro 23731
mp 1005 23732 3292
mp 23641 3292 23733
intro 23734
gen 23735
mp 1007 23637 23736
intro 23737
dne 23738
intro 23739
intro 23740
intro 23741
gen 23742
gen 23743
gen 23744
gen 23745
mp 1211 23630 23746
intro 23747
= 490 208
imp 23749 89
all 23750
spec 463 142 3292
spec 21169 142 21170
mp 21163 23753 21175
intro 21698
intro 23755
mp 1181 3292 23756
intro 23757
dne 23758
mp 1176 23754 23759
mp 1367 23752 23760
= 142 17
imp 1192 89
imp 23762 23763
imp 23764 89
= 676 6
imp 23766 89
all 23767
imp 23768 89
* 208 142
+ 23770 127
= 23771 292
imp 23772 89
imp 23769 23773
imp 23774 89
+ 8986 5
= 23776 292
imp 23777 89
imp 188 23778
imp 23779 89
= 128 490
imp 23781 89
all 23782
imp 23783 89
= 8 292
imp 23785 89
all 23786
imp 23787 89
imp 23788 21617
imp 12269 23789
spec 229 142 3292
spec 23790 17 23791
+ 8991 17
= 23793 636
+ 58 142
= 23795 636
imp 23796 489
imp 23794 23797
imp 18948 23798
= 676 424
imp 23800 89
all 23801
imp 23802 89
* 183 5
+ 23804 127
= 23805 804
* 183 1
+ 23807 490
= 23808 804
imp 23809 219
imp 23806 23810
imp 23803 23811
all 23812
= 4148 675
imp 23814 89
all 23815
imp 23816 89
+ 3452 142
= 23818 837
= 701 837
imp 23820 219
imp 23819 23821
imp 23817 23822
all 23823
all 23824
= 683 2363
= 686 2363
imp 23827 219
imp 23826 23828
imp 681 23829
all 23830
all 23831
all 23832
= 683 2523
= 686 2523
imp 23835 219
imp 23834 23836
imp 681 23837
all 23838
all 23839
all 23840
all 23841
spec 695 292 3292
spec 23842 1 23843
spec 23833 5 23844
spec 23825 127 23845
spec 23813 17 23846
spec 23799 142 23847
mp 188 23848 3292
mp 23777 23849 3292
mp 23772 23850 3292
mp 19101 23792 23851
= 4148 183
imp 23853 89
all 23854
imp 23855 89
* 6 490
+ 23857 142
= 23858 636
+ 58 17
= 23860 636
imp 23861 23788
imp 23859 23862
imp 23856 23863
= 5330 424
imp 23865 89
all 23866
imp 23867 89
+ 23804 490
= 23869 804
+ 23807 127
= 23871 804
imp 23872 219
imp 23870 23873
imp 23868 23874
all 23875
= 6624 675
imp 23877 89
all 23878
imp 23879 89
+ 3452 292
= 23881 837
imp 23882 23821
imp 23880 23883
all 23884
all 23885
spec 23833 127 23844
spec 23886 5 23887
spec 23876 142 23888
spec 23864 17 23889
mp 23769 23890 3292
mp 23772 23891 3292
mp 23777 23892 3292
mp 23784 23852 23893
mp 23762 3292 23894
+ 23770 5
= 23771 23896
= 10113 42
imp 23898 23762
= 9801 13
imp 23900 23670
all 23901
spec 46 127 3292
spec 23902 5 23903
spec 23899 23770 23904
= 23858 1
= 636 1
= 23793 23860
subst 4457 142 17 23894 8277
refl 23776
law 23910
subst 23908 17 142 23909 23911
= 1 23793
subst 23913 23776 292 3292 23911
subst 23907 23776 23896 23912 23914
subst 23906 292 23896 23915 3292
mp 23897 23905 23916
mp 1192 23895 23917
intro 23918
intro 23919
mp 23777 3292 3292
intro 23921
intro 23922
mp 23779 3292 23923
intro 23924
dne 23925
mp 23777 23920 23926
intro 23927
mp 188 3292 3292
intro 23929
intro 23930
mp 23779 3292 23931
intro 23932
dne 23933
mp 188 23928 23934
intro 23935
+ 8269 17
= 23937 636
imp 23938 89
imp 5603 23939
imp 23940 89
subst 23941 490 208 3292 3292
mp 23780 23936 23942
intro 23943
mp 23772 3292 3292
intro 23945
intro 23946
mp 23774 3292 23947
intro 23948
dne 23949
mp 23772 23944 23950
intro 23951
mp 23769 3292 3292
intro 23953
intro 23954
mp 23774 3292 23955
intro 23956
dne 23957
mp 23769 23952 23958
intro 23959
+ 5539 142
= 23961 636
imp 23962 89
imp 18784 23963
imp 23964 89
subst 23965 490 208 3292 3292
mp 23775 23960 23966
mp 23765 3292 23967
intro 23968
gen 23969
mp 23751 23761 23970
intro 23971
dne 23972
intro 23973
intro 23974
gen 23975
gen 23976
gen 23977
gen 23978
gen 23979
gen 23980
mp 1204 23748 23981
intro 23982
spec 15212 1 3292
= 1152 1150
spec 15200 5 3292
+ 142 10361
= 1 23987
refl 1150
law 23989
subst 23988 1150 1152 3292 23990
mp 23985 23986 23991
intro 23992
mp 15202 23984 23993
intro 23994
mp 15214 3292 23995
intro 23996
gen 23997
mp 1155 3292 23998
intro 23999
dne 24000
mp 15205 3292 24001
intro 24002
gen 24003
mp 1158 3292 24004
intro 24005
dne 24006
intro 24007
gen 24008
gen 24009
gen 24010
mp 1172 23983 24011
intro 24012
+ 127 161
= 1151 24014
imp 24015 89
all 24016
imp 24017 89
= 1151 161
imp 24019 89
all 24020
imp 24021 89
= 1238 9871
imp 24023 89
all 24024
imp 24025 89
imp 24026 8173
imp 5811 24027
= 1395 18
imp 24029 89
all 24030
imp 24031 89
imp 24032 6590
imp 12301 24033
all 24034
spec 1131 127 3292
spec 24035 17 24036
spec 24028 163 24037
= 163 163
spec 24020 5 3292
refl 163
law 24041
mp 24039 24040 24042
intro 24043
mp 24022 24038 24044
= 379 1133
spec 24016 1 3292
= 1149 1
= 1 24014
refl 1133
law 24050
subst 24049 1133 1134 3292 24051
+ 0 1149
= 1 24053
= 24053 1
+ 0 8269
spec 3 8269 3292
= 24053 2
refl 1134
law 24059
subst 24058 379 8269 14790 24060
subst 24055 24056 8269 24057 24061
subst 24054 1134 8269 24062 24060
subst 24048 8269 1134 24063 14790
subst 24048 1134 1133 24052 24064
mp 24046 24047 24065
intro 24066
mp 24018 24045 24067
mp 2156 3292 24068
intro 24069
gen 24070
mp 1137 3292 24071
intro 24072
dne 24073
mp 383 3292 24074
intro 24075
gen 24076
mp 1140 3292 24077
intro 24078
dne 24079
intro 24080
gen 24081
gen 24082
mp 1148 24013 24083
intro 24084
= 379 8488
imp 24086 89
all 24087
imp 24088 89
= 1151 18
imp 24090 89
all 24091
imp 24092 89
imp 24093 1847
imp 6581 24094
= 1238 18
imp 24096 89
all 24097
imp 24098 89
imp 24099 5811
imp 7256 24100
all 24101
spec 1126 17 3292
spec 24102 1 24103
spec 24095 5 24104
mp 1122 24105 3292
subst 1847 8 13 10915 3292
mp 24089 24106 24107
intro 24108
intro 24109
gen 24110
gen 24111
gen 24112
mp 1132 24085 24113
intro 24114
+ 2413 1
= 24116 142
imp 24117 89
all 24118
imp 24119 89
spec 102 142 3292
subst 12301 0 17 10654 24121
intro 24122
= 128 0
imp 24124 89
all 24125
imp 24126 89
spec 1113 17 3292
+ 0 142
= 22835 24129
imp 24130 89
all 24131
imp 24132 89
+ 0 5
= 9872 24134
imp 24135 89
all 24136
imp 24137 89
= 143 0
imp 24139 89
all 24140
imp 24141 89
imp 24138 24142
+ 593 1
= 24144 18
imp 24145 89
all 24146
imp 24147 89
imp 24148 17335
all 24149
spec 181 17 3292
spec 24150 0 24151
spec 24143 127 24152
= 24116 24129
imp 24154 89
all 24155
imp 24156 89
= 22835 2413
imp 24158 89
all 24159
imp 24160 89
= 22848 12435
imp 24162 89
all 24163
imp 24164 89
+ 12435 1
= 24166 5
imp 24167 89
all 24168
imp 24169 89
imp 24170 22860
imp 24165 24171
+ 0 127
spec 22875 1269 22876
spec 24172 24173 24174
= 1237 1269
= 8420 1
imp 24177 22860
spec 125 1237 3292
spec 24178 1269 24179
= 1 2413
spec 10114 17 10115
refl 1269
law 24183
subst 24181 1269 1237 24182 24184
mp 24176 24180 24185
mp 24161 24175 24186
= 143 24129
imp 24188 89
all 24189
imp 24190 89
= 24166 490
imp 24192 89
all 24193
imp 24194 89
imp 22882 24170
imp 24195 24196
+ 13191 1
= 24198 17
imp 24199 89
all 24200
imp 24201 89
= 24198 5
imp 24203 89
all 24204
imp 24205 89
imp 123 24206
imp 24202 24207
all 24208
spec 140 1269 3292
spec 24209 127 24210
spec 24197 24173 24211
mp 24120 24212 3292
= 127 24173
imp 5538 22882
spec 125 127 3292
spec 24215 24173 24216
= 1 24129
spec 3 127 3292
refl 24173
law 24220
subst 24218 24173 127 24219 24221
mp 24214 24217 24222
mp 24191 24213 24223
mp 24157 24187 24224
mp 24133 24153 24225
mp 24127 24128 24226
mp 994 24123 24227
intro 24228
= 21592 142
imp 24230 89
all 24231
imp 24232 89
= 24116 1235
imp 24234 89
all 24235
imp 24236 89
= 24166 14111
imp 24238 89
all 24239
imp 24240 89
= 19205 5
imp 24242 89
all 24243
imp 24244 89
imp 24245 24170
imp 24241 24246
spec 24209 1151 24210
spec 24247 127 24248
= 1269 1151
= 2413 1
imp 24251 24170
spec 125 1269 3292
spec 24252 1151 24253
subst 5543 1151 1269 3292 5545
mp 24250 24254 24255
mp 24237 24249 24256
= 19102 142
imp 24258 89
all 24259
imp 24260 89
= 21592 10361
imp 24262 89
all 24263
imp 24264 89
= 19205 21606
imp 24266 89
all 24267
imp 24268 89
+ 21606 1
= 24270 5
imp 24271 89
all 24272
imp 24273 89
imp 24274 24245
imp 24269 24275
+ 15678 1
= 24277 17
imp 24278 89
all 24279
imp 24280 89
= 24277 5
imp 24282 89
all 24283
imp 24284 89
imp 123 24285
imp 24281 24286
all 24287
spec 140 1151 3292
spec 24288 1149 24289
spec 24276 127 24290
= 9812 292
imp 24292 89
all 24293
imp 24294 89
= 19205 1393
imp 24296 89
all 24297
imp 24298 89
imp 123 24299
imp 24295 24300
= 16674 636
imp 24302 89
all 24303
imp 24304 89
+ 15835 1
= 24306 6542
imp 24307 89
all 24308
imp 24309 89
imp 123 24310
imp 24305 24311
all 24312
= 16683 127
imp 24314 89
all 24315
imp 24316 89
+ 22273 1
= 24318 163
imp 24319 89
all 24320
imp 24321 89
imp 123 24322
imp 24317 24323
all 24324
all 24325
spec 172 142 3292
spec 24326 142 24327
spec 24313 1 24328
spec 24301 5 24329
spec 107 142 3292
mp 19193 24330 24331
mp 219 24332 18076
mp 24265 24291 24333
= 1149 127
= 10361 1
imp 24336 24274
spec 125 1149 3292
spec 24337 127 24338
mp 24335 24339 3292
mp 24261 24334 24340
mp 24233 24257 24341
mp 24120 24229 24342
mp 4467 3292 24343
intro 24344
= 1395 142
imp 24346 89
all 24347
imp 24348 89
spec 24347 1 3292
= 15198 2413
+ 1 1393
= 24352 10113
= 1393 142
imp 24353 24354
+ 1 15835
= 24356 13
= 15835 5
imp 24357 24358
all 24359
spec 46 1238 3292
spec 24360 127 24361
spec 24355 142 24362
= 1394 1
+ 21606 1393
= 24365 1
* 292 150
= 24367 1
= 24367 1395
refl 10374
law 24370
subst 24369 25 5 3292 24371
subst 24368 1235 2413 3292 24372
= 1 24367
* 292 128
+ 21606 1395
= 24375 24376
* 636 8
+ 6542 6134
= 24378 24379
all 24380
spec 74 490 3292
spec 24381 17 24382
spec 24377 1 24383
subst 24374 10374 10375 24384 24371
subst 24366 10374 2413 24373 24385
= 1394 24352
= 1 21606
refl 10361
law 24389
subst 24388 10361 142 3292 24390
refl 15198
law 24392
subst 24387 142 10361 24391 24393
subst 24364 10375 2413 24386 24394
mp 24351 24363 24395
mp 4464 24350 24396
intro 24397
mp 24349 3292 24398
intro 24399
gen 24400
mp 122 3292 24401
intro 24402
dne 24403
mp 4467 3292 24404
intro 24405
mp 215 24345 24406
intro 24407
dne 24408
mp 4467 3292 24409
intro 24410
gen 24411
mp 10349 3292 24412
intro 24413
dne 24414
mp 6581 3292 24415
intro 24416
gen 24417
mp 382 3292 24418
intro 24419
dne 24420
intro 24421
intro 24422
gen 24423
gen 24424
gen 24425
mp 1127 24115 24426
intro 24427
spec 228 0 3395
mp 1112 24429 3292
mp 112 24430 3447
intro 24431
gen 24432
mp 1114 24428 24433
intro 24434
spec 4103 1 3292
subst 1047 5 1095 3292 5218
subst 18417 1095 5 24437 18420
mp 1100 24436 24438
intro 24439
mp 4105 3292 24440
intro 24441
gen 24442
mp 1098 3292 24443
intro 24444
dne 24445
intro 24446
mp 1104 3292 24447
spec 1829 1 3292
subst 18189 1078 5 3292 18192
subst 1193 1078 1095 18420 24450
mp 1096 24449 24451
intro 24452
mp 1831 3292 24453
intro 24454
gen 24455
mp 1102 3292 24456
intro 24457
dne 24458
intro 24459
mp 1105 24448 24460
intro 24461
gen 24462
mp 1109 24435 24463
intro 24464
spec 228 51 3395
spec 392 51 14981
mp 1087 3292 3292
intro 24468
intro 24469
mp 1089 3292 24470
intro 24471
dne 24472
spec 361 51 3292
mp 1073 24473 24474
mp 1077 3292 3292
intro 24476
intro 24477
mp 1085 24475 24478
intro 24479
dne 24480
mp 1077 24467 24481
mp 18649 24466 24482
mp 370 24483 17220
intro 24484
intro 24485
gen 24486
gen 24487
mp 1094 24465 24488
intro 24489
= 980 142
imp 24491 89
imp 541 24492
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
imp 370 24500
spec 992 5 3292
spec 24501 1 24502
mp 370 24503 17220
imp 1041 89
all 24505
imp 24506 89
imp 23469 89
all 24508
imp 24509 89
spec 24508 1 3292
imp 1005 23469
imp 1191 23495
all 24513
imp 23587 23521
all 24515
all 24516
spec 1045 127 3292
spec 24517 17 24518
spec 24514 5 24519
spec 24512 1 24520
mp 984 24521 3292
mp 1041 24511 24522
intro 24523
mp 24510 3292 24524
intro 24525
gen 24526
mp 986 3292 24527
intro 24528
dne 24529
mp 24507 3292 24530
intro 24531
gen 24532
mp 989 24504 24533
intro 24534
dne 24535
mp 1063 3292 24536
intro 24537
= 5 5
imp 206 24539
+ 59 17
= 24541 17
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 201 24546
imp 24547 89
imp 370 24548
imp 24549 89
imp 24540 24550
imp 24551 89
spec 1061 5 3292
intro 5218
mp 24540 3292 24554
spec 5779 1 5780
mp 370 24556 3292
mp 3441 24557 3480
intro 24558
dne 24559
intro 24560
mp 24549 24555 24561
intro 24562
mp 24552 24553 24563
intro 24564
mp 1063 3292 24565
intro 24566
mp 207 24538 24567
intro 24568
dne 24569
gen 24570
gen 24571
mp 1065 24490 24572
intro 24573
= 257 183
imp 24575 89
all 24576
imp 24577 89
imp 201 370
imp 24578 24579
spec 4536 208 4537
spec 24580 17 24581
spec 21172 1 21173
mp 112 24583 3447
mp 361 24582 24584
mp 983 3292 15012
intro 24586
dne 24587
mp 541 24585 24588
mp 611 10641 24589
mp 10640 24590 10654
intro 24591
dne 24592
intro 24593
mp 1029 3292 24594
mp 541 3292 24588
spec 1032 5 3292
mp 983 3292 23602
intro 24598
dne 24599
mp 981 24597 24600
intro 24601
mp 1034 24596 24602
intro 24603
intro 24604
mp 1038 24595 24605
intro 24606
intro 24607
gen 24608
gen 24609
gen 24610
gen 24611
mp 1046 24574 24612
intro 24613
imp 23408 89
imp 1191 89
all 24616
imp 24617 89
imp 485 24618
imp 24619 89
imp 21260 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
spec 24623 5 3292
imp 1005 23577
imp 1191 23483
all 24628
imp 23587 23509
all 24630
all 24631
spec 1016 127 3292
spec 24632 17 24633
spec 24629 5 24634
spec 24627 1 24635
mp 984 24636 3292
mp 1012 24626 24637
intro 24638
mp 24625 3292 24639
intro 24640
gen 24641
mp 986 3292 24642
intro 24643
dne 24644
mp 24615 3292 24645
intro 24646
gen 24647
mp 989 24504 24648
intro 24649
dne 24650
mp 1025 3292 24651
intro 24652
imp 206 18100
+ 10584 1
= 24655 17
imp 24656 89
imp 249 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 370 24662
imp 24663 89
imp 24654 24664
imp 24665 89
spec 1023 0 3292
mp 24654 3292 18113
mp 24663 24668 24561
intro 24669
mp 24666 24667 24670
intro 24671
mp 1025 3292 24672
intro 24673
mp 207 24653 24674
intro 24675
dne 24676
gen 24677
gen 24678
mp 1027 24614 24679
intro 24680
mp 996 3292 24594
spec 1006 1 3292
mp 984 24683 3292
intro 24684
intro 24685
mp 1009 24682 24686
intro 24687
intro 24688
gen 24689
gen 24690
gen 24691
gen 24692
mp 1017 24681 24693
intro 24694
spec 463 1 3292
mp 370 24696 3292
imp 23402 89
all 24698
imp 24699 89
imp 23414 89
all 24701
imp 24702 89
subst 1047 5 208 3292 5218
+ 23807 5
= 24705 142
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
imp 5575 24710
imp 24711 89
imp 24712 89
all 24713
spec 441 1 3292
spec 440 17 24715
+ 3452 1
= 24717 490
imp 24718 89
imp 14980 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
= 7 677
imp 24728 89
all 24729
imp 24730 89
+ 682 1
= 24732 292
imp 24733 89
imp 24731 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
spec 24740 1 3292
imp 700 24707
imp 24744 89
spec 24722 5 3292
mp 700 3292 3292
mp 24706 24747 3292
intro 24748
mp 24745 24746 24749
intro 24750
mp 24724 24743 24751
intro 24752
mp 24742 3292 24753
intro 24754
gen 24755
mp 24708 3292 24756
intro 24757
dne 24758
intro 24759
mp 24709 3292 3292
intro 24761
intro 24762
mp 24711 3292 24763
intro 24764
dne 24765
mp 24709 24760 24766
intro 24767
mp 5575 3292 3292
intro 24769
intro 24770
mp 24711 3292 24771
intro 24772
dne 24773
mp 5575 24768 24774
intro 24775
mp 24712 24776 3292
mp 24727 3292 24777
intro 24778
gen 24779
mp 24714 24716 24780
intro 24781
dne 24782
subst 24703 208 5 24704 24783
mp 24700 3292 24784
intro 24785
gen 24786
mp 211 24697 24787
intro 24788
dne 24789
intro 24790
gen 24791
gen 24792
mp 993 24695 24793
intro 24794
imp 938 89
all 24796
imp 24797 89
imp 977 24798
all 24799
imp 1958 89
all 24801
imp 24802 89
ind 977
spec 24801 0 3292
spec 356 1 3292
mp 356 24805 24806
intro 24807
mp 24803 24804 24808
imp 2093 89
all 24810
imp 24811 89
spec 24810 1 3292
imp 2013 2093
imp 2008 24814
imp 907 2580
all 24816
all 24817
imp 24818 927
imp 24819 89
imp 24820 89
imp 272 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 324 24829
imp 7785 24830
all 24831
spec 942 17 3292
spec 24832 5 24833
spec 24815 1 24834
mp 899 24835 3292
mp 902 24836 3292
mp 938 24813 24837
intro 24838
mp 24812 3292 24839
intro 24840
spec 24810 208 3292
= 945 2068
imp 24843 89
all 24844
imp 24845 89
+ 2073 424
= 17 24847
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
imp 24846 24852
imp 24853 89
imp 24854 89
imp 2065 24855
imp 24856 89
imp 24857 89
imp 272 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
all 24864
imp 24865 89
imp 2011 24866
imp 2008 24867
imp 24818 958
imp 24869 89
imp 24870 89
imp 272 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
all 24877
imp 24878 89
imp 304 24879
imp 7785 24880
all 24881
spec 973 17 3292
spec 24882 5 24883
spec 24868 1 24884
mp 899 24885 3292
mp 901 24886 3292
mp 969 24842 24887
intro 24888
mp 24812 3292 24889
intro 24890
mp 902 24841 24891
intro 24892
dne 24893
mp 24812 3292 24894
intro 24895
gen 24896
mp 976 3292 24897
intro 24898
dne 24899
intro 24900
gen 24901
mp 24800 24809 24902
gen 24903
mp 979 24795 24904
intro 24905
+ 2066 1
= 24907 2636
imp 24908 89
all 24909
imp 24910 89
+ 2641 677
= 17 24912
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
imp 24911 24917
imp 24918 89
imp 24919 89
imp 2664 24920
imp 24921 89
imp 24922 89
imp 272 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
= 7 503
imp 24932 89
all 24933
imp 24934 89
* 1 503
+ 24936 5
= 292 24937
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
imp 24935 24942
imp 24943 89
imp 24944 291
imp 2630 24945
all 24946
all 24947
imp 24948 89
imp 24919 24949
imp 24950 89
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
all 24955
imp 645 291
imp 7893 24957
all 24958
all 24959
imp 24960 89
imp 7912 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
= 837 806
imp 24970 89
all 24971
imp 24972 89
imp 24973 89
imp 803 24974
imp 24975 89
imp 24976 291
imp 797 24977
all 24978
all 24979
imp 24980 89
imp 793 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
all 24987
imp 24988 89
all 24989
all 24990
spec 829 5 3292
spec 24991 1 24992
spec 827 424 24993
spec 24969 183 24994
+ 2634 1
= 24996 7899
imp 24997 89
all 24998
imp 24999 89
+ 7904 903
= 17 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
imp 25000 25006
imp 25007 89
imp 25008 89
imp 7896 25009
imp 25010 89
imp 25011 89
imp 272 25012
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
+ 7897 1
= 25021 12496
imp 25022 89
all 25023
imp 25024 89
+ 12501 2058
= 17 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 89
imp 25025 25031
imp 25032 89
imp 25033 89
imp 12493 25034
imp 25035 89
imp 25036 89
imp 272 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
all 25043
imp 25044 89
imp 12794 24919
= 4148 2636
imp 25047 89
all 25048
imp 25049 89
+ 2641 490
= 17 25051
imp 25052 89
all 25053
imp 25054 89
imp 25055 89
imp 25050 25056
imp 25057 89
imp 12795 25058
imp 25059 89
imp 25046 25060
imp 25061 89
= 127 265
imp 25063 89
all 25064
imp 25065 89
imp 25066 89
imp 263 25067
imp 25068 89
= 490 315
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 313 25074
imp 25075 89
imp 4218 25076
= 490 329
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
imp 328 25082
imp 25083 89
imp 4220 25084
imp 25085 89
imp 25077 25086
imp 25087 89
imp 16450 25088
imp 7893 25089
all 25090
all 25091
= 127 25001
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
imp 25000 25097
imp 25098 89
imp 25099 89
imp 25092 25100
imp 25101 89
imp 25102 89
imp 25069 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
spec 25043 5 3292
spec 25106 1 3292
= 257 17026
imp 25111 89
all 25112
imp 25113 89
+ 17031 0
= 142 25115
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
imp 25114 25120
imp 25121 89
= 257 903
imp 25123 89
all 25124
imp 25125 89
= 257 2058
imp 25127 89
all 25128
imp 25129 89
* 51 142
s 25131
= 7 25132
imp 25133 89
all 25134
imp 25135 89
* 1 25132
+ 25137 5
= 490 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25136 25143
imp 25144 89
imp 25145 17023
imp 25130 25146
spec 24947 0 3292
spec 25147 0 25148
spec 361 490 3292
mp 25126 25149 25150
mp 25122 25151 3292
mp 272 3292 25152
= 5 636
imp 25154 89
* 307 490
s 25156
= 306 25157
imp 25158 89
all 25159
imp 25160 89
* 1 25157
+ 25162 6
= 292 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
imp 25161 25168
imp 25169 89
= 12248 2626
imp 25171 89
all 25172
imp 25173 89
= 945 5428
imp 25175 89
all 25176
imp 25177 89
* 944 292
s 25179
= 7 25180
imp 25181 89
all 25182
imp 25183 89
* 1 25180
+ 25185 5
= 636 25186
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
imp 25184 25191
imp 25192 89
* 944 142
s 25194
= 7 25195
imp 25196 89
all 25197
imp 25198 89
* 1 25195
+ 25200 5
= 490 25201
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 25199 25206
imp 25207 89
imp 25193 25208
imp 25178 25209
imp 813 24944
imp 12490 25211
all 25212
spec 25213 6 3292
spec 25210 208 25214
= 945 6
imp 25216 89
all 25217
imp 25218 89
imp 5603 25219
spec 190 6 3292
spec 25220 636 25221
mp 2522 25222 3292
mp 25174 25215 25223
imp 2573 25170
= 7 25157
imp 25226 89
all 25227
imp 25228 89
+ 25162 5
= 292 25230
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 25229 25235
imp 25236 89
imp 2575 25237
imp 25238 89
imp 25225 25239
* 424 292
s 25241
= 7 25242
imp 25243 89
all 25244
imp 25245 89
* 1 25242
+ 25247 5
= 636 25248
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 25246 25253
imp 25254 89
imp 4216 2009
all 25256
= 306 25180
imp 25258 89
all 25259
imp 25260 89
+ 25185 6
= 636 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25261 25267
imp 25268 89
imp 25257 25269
imp 25257 89
imp 25271 25193
imp 25272 89
imp 25270 25273
imp 25274 89
imp 25255 25275
imp 21649 25276
* 307 636
s 25278
= 306 25279
imp 25280 89
all 25281
imp 25282 89
* 1 25279
+ 25284 6
= 804 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
imp 25283 25290
imp 25291 89
imp 5417 25292
= 7 25279
imp 25294 89
all 25295
imp 25296 89
+ 25284 5
= 804 25298
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
imp 25297 25303
imp 25304 89
imp 5419 25305
imp 25306 89
imp 25293 25307
imp 25308 89
imp 813 25309
imp 4212 25310
all 25311
spec 25312 5 3292
spec 25277 1 25313
mp 2522 25314 3292
all 25213
imp 12628 847
all 25317
all 25318
= 779 5428
imp 25320 89
all 25321
imp 25322 89
imp 738 25255
imp 25323 25324
imp 25319 25325
s 5411
= 184 25327
imp 25328 89
all 25329
imp 25330 89
* 183 837
s 25332
= 7 25333
imp 25334 89
all 25335
imp 25336 89
* 1 25333
+ 25338 5
= 2363 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25337 25344
imp 25345 89
imp 25346 813
imp 25331 25347
all 25348
all 25349
imp 24944 813
imp 12490 25351
imp 25350 25352
all 25353
* 183 2363
s 25355
= 7 25356
imp 25357 89
all 25358
imp 25359 89
* 1 25356
+ 25361 5
= 2523 25362
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 25360 25367
imp 25368 89
imp 25369 846
imp 629 25370
all 25371
all 25372
imp 645 846
imp 854 25374
imp 25373 25375
all 25376
all 25377
* 183 2523
s 25379
= 7 25380
imp 25381 89
all 25382
imp 25383 89
* 1 25380
+ 25385 5
= 5411 25386
imp 25387 89
all 25388
imp 25389 89
imp 25390 89
imp 25384 25391
imp 25392 89
= 2363 638
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
imp 635 25398
imp 25399 89
imp 25393 25400
imp 629 25401
all 25402
all 25403
= 804 757
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
imp 755 25409
imp 25410 89
imp 25411 25346
imp 854 25412
imp 25404 25413
all 25414
all 25415
all 25416
* 183 5411
s 25418
= 7 25419
imp 25420 89
all 25421
imp 25422 89
* 1 25419
+ 25424 5
= 5891 25425
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
imp 25423 25430
imp 25431 89
imp 25432 645
imp 629 25433
all 25434
all 25435
imp 861 25369
imp 854 25437
imp 25436 25438
all 25439
all 25440
all 25441
all 25442
= 5974 839
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 836 25448
imp 25449 89
imp 25450 645
imp 629 25451
all 25452
all 25453
= 5411 638
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
imp 635 25459
imp 25460 89
imp 861 25461
imp 854 25462
imp 25454 25463
all 25464
all 25465
all 25466
all 25467
all 25468
spec 870 490 3292
spec 25469 142 25470
spec 25443 127 25471
spec 25417 17 25472
spec 25378 2058 25473
spec 25354 5 25474
spec 25326 1 25475
mp 25316 25476 3292
mp 2630 25477 3292
mp 291 25478 3292
mp 24944 25315 25479
mp 25225 3292 3292
intro 25481
intro 25482
mp 25240 25480 25483
intro 25484
dne 25485
mp 2573 25486 3292
mp 25170 25224 25487
intro 25488
mp 2574 3292 25489
spec 25210 1 25214
mp 25174 25491 25223
mp 25238 3292 3292
intro 25493
intro 25494
mp 25240 25480 25495
intro 25496
dne 25497
mp 2575 25498 3292
mp 25237 25492 25499
intro 25500
mp 2576 25490 25501
intro 25502
intro 25503
= 25 804
imp 25505 89
all 25506
imp 25507 89
imp 1194 5603
imp 136 25509
spec 225 5 3292
spec 25510 636 25511
spec 7521 636 7522
mp 2630 25513 3292
mp 25508 25512 25514
mp 25155 25515 3292
mp 2522 25504 25516
mp 2579 3292 25517
intro 25518
imp 4216 2106
all 25520
* 305 142
s 25522
= 12248 25523
imp 25524 89
all 25525
imp 25526 89
* 1 25523
+ 25528 183
= 490 25529
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 25527 25534
imp 25535 89
imp 25521 25536
imp 25521 89
= 184 25523
imp 25539 89
all 25540
imp 25541 89
+ 25528 17
= 490 25543
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25542 25548
imp 25549 89
imp 25538 25550
imp 25551 89
imp 25537 25552
imp 25553 89
subst 1047 5 636 3292 5218
imp 2571 301
imp 4216 25556
all 25557
* 12632 142
s 25559
= 306 25560
imp 25561 89
all 25562
imp 25563 89
* 1 25560
+ 25565 6
= 490 25566
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
imp 25564 25571
imp 25572 89
imp 25558 25573
imp 25558 89
= 7 25560
imp 25576 89
all 25577
imp 25578 89
+ 25565 5
= 490 25580
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
imp 25579 25585
imp 25586 89
imp 25575 25587
imp 25588 89
imp 25574 25589
imp 25590 89
* 2626 127
s 25592
= 7 25593
imp 25594 89
all 25595
imp 25596 89
* 1 25593
+ 25598 5
= 142 25599
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 25597 25604
imp 25605 89
= 6624 25593
imp 25607 89
all 25608
imp 25609 89
+ 25598 636
= 142 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 25610 25616
imp 25617 89
+ 2626 1
* 5428 142
s 25620
= 25619 25621
imp 25622 89
all 25623
imp 25624 89
* 1 25621
+ 25626 804
= 490 25627
imp 25628 89
all 25629
imp 25630 89
imp 25631 89
imp 25625 25632
imp 25633 89
= 7 25621
imp 25635 89
all 25636
imp 25637 89
+ 25626 5
= 490 25639
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
imp 25638 25644
imp 25645 89
imp 25646 23907
imp 25634 25647
* 12486 490
s 25649
= 184 25650
imp 25651 89
all 25652
imp 25653 89
* 1 25650
+ 25655 17
= 292 25656
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
imp 25654 25661
imp 25662 89
= 7 25650
imp 25664 89
all 25665
imp 25666 89
+ 25655 5
= 292 25668
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
imp 25667 25673
imp 25674 89
imp 25675 119
imp 25663 25676
all 25677
= 184 25242
imp 25679 89
all 25680
imp 25681 89
+ 25247 17
= 636 25683
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 25682 25688
imp 25689 89
imp 25255 119
imp 25690 25691
all 25692
all 25693
= 804 580
imp 25695 89
all 25696
imp 25697 89
imp 25698 89
imp 578 25699
imp 25700 89
= 804 731
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
imp 730 25706
imp 25707 89
imp 25708 119
imp 25701 25709
all 25710
all 25711
all 25712
spec 744 127 3292
spec 25713 17 25714
spec 25694 636 25715
spec 25678 292 25716
spec 25648 1 25717
* 2626 490
s 25719
= 6624 25720
imp 25721 89
all 25722
imp 25723 89
* 1 25720
+ 25725 636
= 292 25726
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
imp 25724 25731
imp 25732 89
= 25619 2626
imp 25734 89
all 25735
imp 25736 89
+ 5428 1
= 25738 5428
imp 25739 89
all 25740
imp 25741 89
* 5428 292
s 25743
= 7 25744
imp 25745 89
all 25746
imp 25747 89
* 1 25744
+ 25749 5
= 636 25750
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
imp 25748 25755
imp 25756 89
imp 25757 25646
imp 25742 25758
spec 25213 636 3292
spec 25759 292 25760
spec 107 2058 3292
mp 25737 25761 25762
mp 25733 25763 3292
mp 25618 25718 25764
= 184 543
imp 25766 89
all 25767
imp 25768 89
* 1 543
+ 25770 17
= 490 25771
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
imp 25769 25776
imp 25777 89
subst 25778 5 636 3292 3292
mp 25606 25765 25779
subst 25591 292 1 25780 3292
subst 25554 636 5 25555 25781
mp 2579 3292 25782
intro 25783
mp 25155 25519 25784
intro 25785
dne 25786
intro 25787
intro 25788
gen 25789
gen 25790
mp 2664 3292 25791
mp 24919 25792 3292
intro 25793
mp 24922 25153 25794
intro 25795
mp 24925 25110 25796
intro 25797
mp 25108 25109 25798
intro 25799
intro 25800
mp 25046 3292 3743
mp 12794 3292 3292
intro 25803
dne 25804
intro 25805
mp 25059 25802 25806
intro 25807
mp 25062 25801 25808
intro 25809
mp 24948 3292 3292
intro 25811
intro 25812
mp 24950 3292 25813
intro 25814
dne 25815
mp 24948 25810 25816
intro 25817
mp 24919 3292 3292
intro 25819
intro 25820
mp 24950 3292 25821
intro 25822
dne 25823
mp 24919 25818 25824
intro 25825
mp 24951 25826 3292
mp 25045 3292 25827
intro 25828
gen 25829
mp 24953 3292 25830
intro 25831
dne 25832
mp 25020 3292 25833
intro 25834
gen 25835
mp 24956 24995 25836
intro 25837
dne 25838
intro 25839
mp 793 3292 3292
intro 25841
intro 25842
mp 889 3292 25843
intro 25844
dne 25845
mp 793 25840 25846
intro 25847
mp 887 3292 3292
intro 25849
intro 25850
mp 889 3292 25851
intro 25852
dne 25853
mp 887 25848 25854
intro 25855
mp 890 3292 3292
intro 25857
intro 25858
mp 892 3292 25859
intro 25860
dne 25861
mp 890 25856 25862
intro 25863
mp 892 3292 16975
intro 25865
dne 25866
mp 272 25864 25867
intro 25868
mp 893 25869 3292
mp 24931 3292 25870
intro 25871
gen 25872
mp 895 3292 25873
intro 25874
dne 25875
mp 16038 3292 25876
intro 25877
gen 25878
mp 898 3292 25879
intro 25880
dne 25881
intro 25882
intro 25883
gen 25884
gen 25885
gen 25886
mp 974 24906 25887
intro 25888
imp 25058 89
imp 2664 25890
imp 25891 89
imp 25892 89
imp 272 25893
imp 25894 89
imp 25895 89
all 25896
imp 25897 89
imp 25898 89
all 25899
imp 25900 89
imp 25058 24949
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
spec 24969 17 24994
= 5330 7899
imp 25910 89
all 25911
imp 25912 89
+ 7904 292
= 17 25914
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
imp 25913 25919
imp 25920 89
imp 25921 89
imp 7896 25922
imp 25923 89
imp 25924 89
imp 272 25925
imp 25926 89
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
= 6624 12496
imp 25934 89
all 25935
imp 25936 89
+ 12501 636
= 17 25938
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 25937 25943
imp 25944 89
imp 25945 89
imp 12493 25946
imp 25947 89
imp 25948 89
imp 272 25949
imp 25950 89
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
= 127 25914
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 25913 25962
imp 25963 89
imp 25964 89
imp 25092 25965
imp 25966 89
imp 25967 89
imp 25069 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
spec 25955 5 3292
spec 25971 1 3292
mp 25058 25792 3292
intro 25976
mp 25892 25153 25977
intro 25978
mp 25895 25975 25979
intro 25980
mp 25973 25974 25981
intro 25982
intro 25983
mp 25046 3292 25806
mp 25059 25985 3743
intro 25986
mp 25062 25984 25987
intro 25988
mp 25902 3292 25813
intro 25990
dne 25991
mp 24948 25989 25992
intro 25993
mp 25058 3292 3292
intro 25995
intro 25996
mp 25902 3292 25997
intro 25998
dne 25999
mp 25058 25994 26000
intro 26001
mp 25903 26002 3292
mp 25957 3292 26003
intro 26004
gen 26005
mp 25905 3292 26006
intro 26007
dne 26008
mp 25933 3292 26009
intro 26010
gen 26011
mp 25908 25909 26012
intro 26013
dne 26014
intro 26015
mp 793 26016 25846
intro 26017
mp 887 26018 25854
intro 26019
mp 890 26020 25862
intro 26021
mp 272 26022 25867
intro 26023
mp 893 26024 3292
mp 25901 3292 26025
intro 26026
gen 26027
mp 895 3292 26028
intro 26029
dne 26030
mp 7853 3292 26031
intro 26032
gen 26033
mp 898 3292 26034
intro 26035
dne 26036
intro 26037
intro 26038
gen 26039
gen 26040
gen 26041
mp 943 25889 26042
intro 26043
* 424 636
s 26045
= 7 26046
imp 26047 89
all 26048
imp 26049 89
* 1 26046
+ 26051 5
= 804 26052
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
imp 26050 26057
imp 26058 89
imp 26059 89
all 26060
imp 846 89
all 26062
imp 26063 89
= 2363 284
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
imp 282 26069
imp 26070 89
imp 26071 89
all 26072
imp 26073 89
all 26074
spec 461 292 3292
spec 26075 490 26076
spec 26064 5 26077
= 184 26046
imp 26079 89
all 26080
imp 26081 89
+ 26051 17
= 804 26083
imp 26084 89
all 26085
imp 26086 89
imp 26087 89
imp 26082 26088
imp 26089 89
* 675 804
s 26091
= 7 26092
imp 26093 89
all 26094
imp 26095 89
* 1 26092
+ 26097 5
= 837 26098
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
imp 26096 26103
imp 26104 89
* 675 292
s 26106
= 184 26107
imp 26108 89
all 26109
imp 26110 89
* 1 26107
+ 26112 17
= 636 26113
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
imp 26111 26118
imp 26119 89
= 7 26107
imp 26121 89
all 26122
imp 26123 89
+ 26112 5
= 636 26125
imp 26126 89
all 26127
imp 26128 89
imp 26129 89
imp 26124 26130
imp 26131 89
imp 26132 119
imp 26120 26133
s 8835
= 184 26135
imp 26136 89
all 26137
imp 26138 89
* 1 26135
+ 26140 17
= 804 26141
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
imp 26139 26146
imp 26147 89
= 7 26135
imp 26149 89
all 26150
imp 26151 89
+ 26140 5
= 804 26153
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26152 26158
imp 26159 89
imp 26160 119
imp 26148 26161
all 26162
* 424 804
s 26164
= 184 26165
imp 26166 89
all 26167
imp 26168 89
* 1 26165
+ 26170 17
= 837 26171
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 26169 26176
imp 26177 89
= 7 26165
imp 26179 89
all 26180
imp 26181 89
+ 26170 5
= 837 26183
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
imp 26182 26188
imp 26189 89
imp 26190 119
imp 26178 26191
all 26192
all 26193
= 2363 580
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 578 26199
imp 26200 89
= 2363 731
imp 26202 89
all 26203
imp 26204 89
imp 26205 89
imp 730 26206
imp 26207 89
imp 26208 119
imp 26201 26209
all 26210
all 26211
all 26212
spec 744 490 3292
spec 26213 142 26214
spec 26194 17 26215
spec 26163 1 26216
spec 26134 5 26217
imp 26105 26132
imp 21577 26219
imp 797 25347
all 26221
spec 26222 17 3292
spec 26220 1 26223
mp 19345 26224 3292
mp 26059 26225 3292
mp 16602 26218 26226
mp 16820 26227 3292
subst 26105 1 5 26228 3292
mp 26090 3292 26229
intro 26230
gen 26231
mp 26061 26078 26232
intro 26233
dne 26234
intro 26235
intro 26236
intro 26237
gen 26238
gen 26239
gen 26240
gen 26241
gen 26242
gen 26243
gen 26244
mp 871 26044 26245
intro 26246
imp 489 409
imp 370 26248
all 26249
= 22889 5
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
imp 26250 26255
imp 26256 89
imp 26257 89
imp 370 26258
imp 26259 89
imp 26260 89
all 26261
+ 9148 1
= 26263 5
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
imp 412 26268
imp 26269 89
imp 26270 89
imp 370 26271
imp 26272 89
imp 26273 89
all 26274
imp 26275 89
spec 422 128 3292
spec 26276 5 26277
imp 846 291
imp 1965 26279
all 26280
all 26281
imp 26282 89
imp 2039 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
imp 813 764
imp 797 26292
all 26293
all 26294
imp 26295 89
all 26296
= 8 490
imp 26298 89
all 26299
imp 26300 89
imp 26301 409
imp 370 26302
all 26303
imp 846 764
imp 1965 26305
all 26306
all 26307
imp 26308 89
all 26309
imp 26310 89
imp 12269 26311
imp 26304 26312
imp 370 26313
= 16674 5
imp 26315 89
all 26316
imp 26317 89
imp 25346 764
imp 629 26319
all 26320
all 26321
imp 26322 89
all 26323
imp 26324 89
imp 26318 26325
imp 412 26326
imp 370 26327
all 26328
= 2523 638
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 635 26334
imp 26335 89
imp 26336 764
imp 629 26337
all 26338
all 26339
imp 26340 89
all 26341
imp 26342 89
imp 16687 26343
imp 412 26344
imp 370 26345
all 26346
all 26347
spec 777 142 3292
spec 26348 127 26349
spec 26329 17 26350
spec 26314 1 26351
mp 370 26352 3292
mp 26250 26353 3292
= 9800 17748
imp 26355 89
all 26356
imp 26357 89
= 9812 9148
imp 26359 89
all 26360
imp 26361 89
imp 26267 12269
imp 26362 26363
= 16674 17
imp 26365 89
all 26366
imp 26367 89
imp 123 26318
imp 26368 26369
all 26370
spec 140 142 3292
spec 26371 9871 26372
spec 26364 1 26373
= 9871 9871
spec 26356 5 3292
refl 9871
law 26377
mp 26375 26376 26378
intro 26379
mp 26358 26374 26380
mp 26254 26381 3292
mp 22882 26354 26382
imp 25346 291
imp 2522 26384
all 26385
all 26386
imp 26387 89
imp 4160 26388
imp 26389 89
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
s 19515
= 676 26397
imp 26398 89
all 26399
imp 26400 89
* 1 26397
+ 26402 142
= 5 26403
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
imp 26401 26408
imp 26409 89
= 142 24937
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 24935 26415
imp 26416 89
= 127 24937
imp 26418 89
all 26419
imp 26420 89
imp 26421 89
imp 24935 26422
imp 26423 89
imp 26417 26424
imp 1965 26425
all 26426
all 26427
imp 26428 89
imp 26410 26429
imp 26430 89
imp 26431 89
all 26432
imp 26301 300
imp 370 26434
all 26435
imp 23788 615
imp 370 26437
all 26438
* 903 142
s 26440
= 184 26441
imp 26442 89
all 26443
imp 26444 89
* 1 26441
+ 26446 17
= 5 26447
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
imp 26445 26452
imp 26453 89
= 490 638
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 635 26459
imp 26460 89
imp 26461 652
imp 2522 26462
all 26463
all 26464
imp 26465 89
imp 26454 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 405 26471
imp 26439 26472
imp 611 26473
imp 405 494
imp 370 26475
all 26476
= 5 16813
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
imp 16812 26482
imp 26483 89
= 292 806
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
imp 803 26489
imp 26490 89
= 127 806
imp 26492 89
all 26493
imp 26494 89
imp 26495 89
imp 803 26496
imp 26497 89
imp 26491 26498
imp 629 26499
all 26500
all 26501
imp 26502 89
imp 26484 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
imp 489 26508
imp 26477 26509
imp 485 26510
all 26511
spec 668 1 3292
spec 667 5 26513
spec 26512 127 26514
spec 26474 17 26515
mp 366 26516 3292
mp 26436 26517 3292
= 26263 17
imp 26519 89
all 26520
imp 26521 89
= 128 9148
imp 26523 89
all 26524
imp 26525 89
= 143 9151
imp 26527 89
all 26528
imp 26529 89
+ 9151 1
= 26531 5
imp 26532 89
all 26533
imp 26534 89
imp 26535 749
imp 26530 26536
spec 23358 17748 23359
spec 26537 5 26538
= 22795 17748
spec 26524 490 3292
spec 8286 490 8287
mp 26540 26541 26542
intro 26543
mp 26526 26539 26544
mp 26522 26545 3292
mp 132 26518 26546
imp 25369 291
imp 4176 26548
all 26549
all 26550
imp 26551 89
imp 6611 26552
imp 26553 89
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
all 26558
imp 26559 89
spec 26558 1 3292
imp 846 26424
imp 1965 26562
all 26563
all 26564
imp 26565 89
imp 26410 26566
imp 26567 89
spec 26391 17 3292
mp 26410 3292 3292
= 490 25248
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
imp 25246 26575
imp 26576 89
= 142 25248
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
imp 25246 26582
imp 26583 89
imp 26577 26584
imp 16682 26585
= 490 806
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
imp 803 26591
imp 26592 89
imp 26491 26593
imp 4176 26594
all 26595
spec 26596 5 3292
spec 26586 1 26597
mp 1965 26598 3292
* 424 837
s 26600
= 7 26601
imp 26602 89
all 26603
imp 26604 89
* 1 26601
+ 26606 5
= 2363 26607
imp 26608 89
all 26609
imp 26610 89
imp 26611 89
imp 26605 26612
imp 26613 89
imp 26614 26577
imp 16682 26615
imp 25369 26491
imp 4176 26617
all 26618
spec 26619 5 3292
spec 26616 1 26620
mp 1965 26621 3292
mp 846 26622 3292
mp 26417 26599 26623
intro 26624
intro 26625
gen 26626
gen 26627
mp 26565 26570 26628
intro 26629
mp 26568 26569 26630
intro 26631
mp 26393 26561 26632
intro 26633
intro 26634
mp 26428 3292 3292
intro 26636
intro 26637
mp 26430 3292 26638
intro 26639
dne 26640
mp 26428 26635 26641
intro 26642
intro 26570
intro 26644
mp 26430 3292 26645
intro 26646
dne 26647
mp 26410 26643 26648
intro 26649
mp 26431 26650 3292
mp 26560 3292 26651
intro 26652
gen 26653
mp 26433 26547 26654
intro 26655
dne 26656
mp 26396 3292 26657
intro 26658
gen 26659
mp 26297 26383 26660
intro 26661
dne 26662
intro 26663
mp 26254 3292 3292
intro 26665
intro 26666
mp 26256 3292 26667
intro 26668
dne 26669
mp 26254 26664 26670
intro 26671
mp 26250 3292 3292
intro 26673
intro 26674
mp 26256 3292 26675
intro 26676
dne 26677
mp 26250 26672 26678
intro 26679
mp 26257 3292 3292
intro 26681
intro 26682
mp 26259 3292 26683
intro 26684
dne 26685
mp 26257 26680 26686
intro 26687
mp 370 3292 3292
intro 26689
intro 26690
mp 26259 3292 26691
intro 26692
dne 26693
mp 370 26688 26694
intro 26695
mp 26260 26696 3292
mp 26291 3292 26697
intro 26698
gen 26699
mp 26262 26278 26700
intro 26701
dne 26702
gen 26703
gen 26704
gen 26705
gen 26706
mp 830 26247 26707
intro 26708
imp 813 26424
imp 2192 26710
all 26711
all 26712
imp 26713 89
all 26714
imp 26715 89
imp 405 26716
all 26717
spec 26717 5 3292
mp 14865 26719 14891
intro 26720
= 184 675
imp 26722 89
all 26723
imp 26724 89
imp 26725 26710
all 26726
all 26727
imp 26728 89
all 26729
imp 26730 89
imp 541 26731
imp 26717 26732
all 26733
= 2 17
imp 26735 89
all 26736
imp 26737 89
imp 276 765
all 26739
all 26740
imp 26741 89
all 26742
imp 26743 89
imp 26738 26744
ind 26717
= 0 284
imp 26747 89
all 26748
imp 26749 89
imp 26750 89
imp 282 26751
imp 26752 89
imp 24944 26753
imp 276 26754
all 26755
all 26756
spec 26742 0 3292
= 779 0
imp 26759 89
all 26760
imp 26761 89
imp 112 5603
imp 26762 26763
spec 16700 0 16701
spec 26764 5 26765
mp 276 26766 3292
spec 112 5 3292
mp 26738 26767 26768
mp 19402 19403 26769
intro 26770
dne 26771
intro 26772
intro 26773
gen 26774
gen 26775
mp 26757 26758 26776
intro 26777
intro 26778
mp 26745 26746 26779
mp 405 3292 3292
= 184 677
imp 26782 89
all 26783
imp 26784 89
imp 846 652
imp 26785 26786
all 26787
all 26788
imp 26789 89
all 26790
imp 26791 89
imp 25255 89
all 26793
imp 813 89
all 26795
imp 26796 89
= 837 284
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
imp 282 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
all 26807
spec 461 490 3292
spec 26808 142 26809
spec 26797 5 26810
imp 25346 26498
imp 907 26812
all 26813
all 26814
imp 26815 89
all 26816
imp 26817 89
= 184 8959
imp 26819 89
all 26820
imp 26821 89
* 1 8959
+ 26823 17
= 5 26824
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
imp 26822 26829
imp 26830 89
imp 26593 26498
imp 797 26832
all 26833
all 26834
imp 26835 89
imp 26831 26836
imp 26837 89
imp 26838 89
all 26839
imp 26301 296
imp 370 26841
all 26842
* 677 292
s 26844
= 184 26845
imp 26846 89
all 26847
imp 26848 89
* 1 26845
+ 26850 17
= 5 26851
imp 26852 89
all 26853
imp 26854 89
imp 26855 89
imp 26849 26856
imp 26857 89
= 292 839
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 836 26863
imp 26864 89
= 127 839
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 836 26870
imp 26871 89
imp 26865 26872
imp 1965 26873
all 26874
all 26875
imp 26876 89
imp 26858 26877
imp 26878 89
imp 26879 89
all 26880
imp 26881 89
imp 26301 26882
imp 26843 26883
imp 1367 26884
imp 405 1922
imp 370 26886
all 26887
= 5 26083
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 26082 26893
imp 26894 89
= 636 25339
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 25337 26900
imp 26901 89
= 127 25339
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
imp 25337 26907
imp 26908 89
imp 26902 26909
imp 629 26910
all 26911
all 26912
imp 26913 89
imp 26895 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 23788 26919
imp 26888 26920
imp 5778 26921
all 26922
= 804 638
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
imp 635 26928
imp 26929 89
imp 26930 652
imp 629 26931
all 26932
all 26933
imp 26934 89
imp 625 26935
imp 26936 89
imp 26937 89
all 26938
imp 26939 89
imp 405 26940
imp 618 26941
imp 611 26942
all 26943
all 26944
spec 668 5 3292
spec 26945 127 26946
spec 26923 17 26947
spec 26885 1 26948
mp 485 26949 3292
= 8 636
imp 26951 89
all 26952
imp 26953 89
imp 26954 296
imp 370 26955
spec 26956 1 3292
mp 370 26957 3292
= 143 292
imp 26959 89
all 26960
imp 26961 89
imp 22882 123
imp 14967 26963
spec 140 1 3292
spec 139 127 26965
spec 26964 490 26966
mp 489 26967 3292
mp 26962 26968 3292
mp 23788 26958 26969
intro 26970
intro 26971
gen 26972
mp 497 26950 26973
= 16674 142
imp 26975 89
all 26976
imp 26977 89
imp 16687 123
imp 25508 26979
spec 139 292 26965
spec 26980 127 26981
* 675 636
s 26983
= 7 26984
imp 26985 89
all 26986
imp 26987 89
* 1 26984
+ 26989 5
= 804 26990
imp 26991 89
all 26992
imp 26993 89
imp 26994 89
imp 26988 26995
imp 26996 89
= 8 804
imp 26998 89
all 26999
imp 27000 89
imp 26997 27001
= 8 837
imp 27003 89
all 27004
imp 27005 89
imp 846 27006
all 27007
= 8 2363
imp 27009 89
all 27010
imp 27011 89
imp 26071 27012
all 27013
all 27014
spec 673 292 3292
spec 27015 490 27016
spec 27008 17 27017
spec 27002 1 27018
mp 25255 27019 3292
mp 26954 26982 27020
mp 26978 27021 3292
mp 489 26974 27022
imp 25369 26872
imp 2062 27024
all 27025
all 27026
imp 27027 89
all 27028
imp 27029 89
spec 27028 1 3292
imp 21318 89
= 779 636
imp 27033 89
all 27034
imp 27035 89
= 292 26183
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 26182 27041
imp 27042 89
= 142 26183
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
imp 26182 27048
imp 27049 89
imp 27043 27050
imp 27036 27051
= 490 25339
imp 27053 89
all 27054
imp 27055 89
imp 27056 89
imp 25337 27057
imp 27058 89
imp 26902 27059
imp 2522 27060
all 27061
spec 27062 5 3292
spec 27052 1 27063
mp 797 27064 3292
* 424 2363
s 27066
= 7 27067
imp 27068 89
all 27069
imp 27070 89
* 1 27067
+ 27072 5
= 2523 27073
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
imp 27071 27078
imp 27079 89
imp 27080 27043
imp 27036 27081
imp 25393 26902
imp 2522 27083
all 27084
spec 27085 5 3292
spec 27082 1 27086
mp 797 27087 3292
mp 25346 27088 3292
mp 26593 27065 27089
intro 27090
spec 25510 490 25511
spec 7521 490 7522
mp 907 27093 3292
mp 14972 27092 27094
mp 27032 27095 3292
mp 797 27091 27096
mp 26498 3292 27097
intro 27098
* 6 804
s 27100
= 184 27101
imp 27102 89
all 27103
imp 27104 89
* 1 27101
+ 27106 17
= 142 27107
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 27105 27112
imp 27113 89
subst 1047 5 490 3292 5218
* 903 837
s 27116
= 7 27117
imp 27118 89
all 27119
imp 27120 89
* 1 27117
+ 27122 5
= 2363 27123
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27121 27128
imp 27129 89
* 2058 804
s 27131
= 7 27132
imp 27133 89
all 27134
imp 27135 89
* 1 27132
+ 27137 5
= 142 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 27136 27143
imp 27144 89
= 676 27117
imp 27146 89
all 27147
imp 27148 89
+ 27122 142
= 2363 27150
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
imp 27149 27155
imp 27156 89
* 2058 2363
s 27158
= 4148 27159
imp 27160 89
all 27161
imp 27162 89
* 1 27159
+ 27164 490
= 2523 27165
imp 27166 89
all 27167
imp 27168 89
imp 27169 89
imp 27163 27170
imp 27171 89
= 7 27159
imp 27173 89
all 27174
imp 27175 89
+ 27164 5
= 2523 27177
imp 27178 89
all 27179
imp 27180 89
imp 27181 89
imp 27176 27182
imp 27183 89
imp 27184 5538
imp 27172 27185
* 2626 2523
s 27187
= 184 27188
imp 27189 89
all 27190
imp 27191 89
* 1 27188
+ 27193 17
= 5411 27194
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
imp 27192 27199
imp 27200 89
= 7 27188
imp 27202 89
all 27203
imp 27204 89
+ 27193 5
= 5411 27206
imp 27207 89
all 27208
imp 27209 89
imp 27210 89
imp 27205 27211
imp 27212 89
imp 27213 119
imp 27201 27214
all 27215
* 424 5411
s 27217
= 184 27218
imp 27219 89
all 27220
imp 27221 89
* 1 27218
+ 27223 17
= 5891 27224
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 27222 27229
imp 27230 89
= 7 27218
imp 27232 89
all 27233
imp 27234 89
+ 27223 5
= 5891 27236
imp 27237 89
all 27238
imp 27239 89
imp 27240 89
imp 27235 27241
imp 27242 89
imp 27243 119
imp 27231 27244
all 27245
all 27246
= 5974 580
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
imp 578 27252
imp 27253 89
= 5974 731
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 730 27259
imp 27260 89
imp 27261 119
imp 27254 27262
all 27263
all 27264
all 27265
spec 744 837 3292
spec 27266 804 27267
spec 27247 490 27268
spec 27216 127 27269
spec 27186 1 27270
mp 27157 27271 3292
mp 27130 27272 3292
subst 27145 127 1 27273 3292
intro 27274
* 6 2363
s 27276
= 184 27277
imp 27278 89
all 27279
imp 27280 89
* 1 27277
+ 27282 17
= 2523 27283
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 27281 27288
imp 27289 89
subst 5788 490 5 27115 5803
subst 27290 5 490 27291 3292
mp 27130 27275 27292
subst 27114 490 5 27115 27293
mp 26498 3292 27294
intro 27295
mp 27032 27099 27296
intro 27297
dne 27298
intro 27299
intro 27300
gen 27301
gen 27302
mp 26815 27031 27303
intro 27304
intro 27305
mp 26835 3292 3292
intro 27307
intro 27308
mp 26837 3292 27309
intro 27310
dne 27311
mp 26835 27306 27312
intro 27313
mp 26831 3292 3292
intro 27315
intro 27316
mp 26837 3292 27317
intro 27318
dne 27319
mp 26831 27314 27320
intro 27321
mp 26838 27322 3292
mp 27030 3292 27323
intro 27324
gen 27325
mp 26840 27023 27326
intro 27327
dne 27328
mp 26818 3292 27329
intro 27330
gen 27331
mp 26794 26811 27332
intro 27333
dne 27334
mp 26792 3292 27335
intro 27336
gen 27337
mp 26715 26781 27338
intro 27339
dne 27340
intro 27341
imp 201 123
imp 19975 27343
spec 139 208 26965
spec 27344 17 27345
mp 117 27346 12381
mp 541 27347 3292
mp 405 27342 27348
intro 27349
intro 27350
gen 27351
mp 26734 26780 27352
mp 26718 26721 27353
intro 27354
intro 27355
intro 27356
gen 27357
gen 27358
gen 27359
gen 27360
mp 778 26709 27361
intro 27362
+ 588 5
= 27364 490
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
imp 730 27369
imp 27370 89
+ 588 17
= 27372 490
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
imp 578 27377
imp 27378 89
= 779 8959
imp 27380 89
all 27381
imp 27382 89
* 8959 1
+ 27384 127
= 27385 292
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
imp 27383 27390
imp 27391 89
= 7 8959
imp 27393 89
all 27394
imp 27395 89
+ 27384 5
= 27397 292
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27396 27402
imp 27403 89
imp 27404 1193
imp 27392 27405
* 26845 1
+ 27407 17
= 27408 636
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 26849 27413
imp 27414 89
= 7 26845
imp 27416 89
all 27417
imp 27418 89
+ 27407 5
= 27420 636
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
imp 27419 27425
imp 27426 89
imp 27427 119
imp 27415 27428
all 27429
= 701 804
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 700 27435
imp 27436 89
= 430 804
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
imp 428 27442
imp 27443 89
imp 27444 119
imp 27437 27445
all 27446
all 27447
spec 720 142 3292
spec 27448 277 27449
spec 27430 5 27450
spec 27406 1 27451
+ 26823 5
= 292 27453
imp 27454 89
all 27455
imp 27456 89
imp 27457 89
imp 27396 27458
imp 27459 89
imp 27460 27404
* 631 1
+ 27462 5
= 27463 636
imp 27464 89
all 27465
imp 27466 89
imp 27467 89
imp 635 27468
imp 27469 89
imp 645 27470
all 27471
= 804 284
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
imp 282 27477
imp 27478 89
= 444 804
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 282 27484
imp 27485 89
imp 27479 27486
all 27487
all 27488
spec 725 142 3292
spec 27489 127 27490
spec 27472 17 27491
spec 27461 5 27492
mp 587 27493 3292
mp 27379 27452 27494
spec 27461 1 27492
mp 738 27496 3292
mp 27371 27495 27497
intro 27498
intro 27499
gen 27500
gen 27501
gen 27502
gen 27503
gen 27504
mp 745 27363 27505
intro 27506
mp 282 3292 3292
intro 27508
intro 27509
mp 290 3292 27510
intro 27511
dne 27512
mp 282 3292 27513
mp 288 3292 3292
intro 27515
intro 27516
mp 290 3292 27517
intro 27518
dne 27519
spec 27374 1 3292
* 546 5
+ 27522 17
= 27523 1
subst 4457 142 284 3292 8277
= 27523 42
= 588 579
spec 66 278 3292
spec 27527 1 27528
refl 444
law 27530
subst 27526 443 283 27529 27531
subst 27524 284 142 27525 27532
mp 445 27521 27533
intro 27534
mp 27376 3292 27535
intro 27536
gen 27537
mp 287 27520 27538
intro 27539
dne 27540
mp 448 27514 27541
intro 27542
intro 27543
gen 27544
gen 27545
gen 27546
gen 27547
mp 726 27507 27548
intro 27549
imp 687 89
all 27551
+ 682 17
= 683 27553
= 10113 8285
= 142 127
imp 27555 27556
spec 23902 17 23903
spec 27557 682 27558
+ 16427 142
= 27560 1
= 292 1
* 677 1
+ 27563 127
+ 16427 127
= 27564 27565
= 779 677
imp 27567 89
all 27568
imp 27569 89
= 676 903
imp 27571 89
all 27572
imp 27573 89
+ 1982 127
= 27575 292
+ 27563 142
= 27577 292
imp 27578 219
imp 27576 27579
imp 27574 27580
= 4148 2058
imp 27582 89
all 27583
imp 27584 89
+ 2541 142
= 27586 636
* 903 1
+ 27588 490
= 27589 636
imp 27590 219
imp 27587 27591
imp 27585 27592
all 27593
= 5330 2626
imp 27595 89
all 27596
imp 27597 89
+ 4180 490
= 27599 804
* 2058 1
+ 27601 17
= 27602 804
imp 27603 219
imp 27600 27604
imp 27598 27605
all 27606
all 27607
= 676 5428
imp 27609 89
all 27610
imp 27611 89
+ 4229 127
= 27613 837
* 2626 1
+ 27615 17
= 27616 837
imp 27617 219
imp 27614 27618
imp 27612 27619
all 27620
all 27621
all 27622
all 23833
spec 695 490 3292
spec 27624 142 27625
spec 27623 17 27626
spec 27608 127 27627
spec 27594 1 27628
spec 27581 5 27629
mp 27570 27630 3292
mp 687 27631 3292
mp 684 27632 3292
mp 123 5202 27633
= 4148 903
imp 27635 89
all 27636
imp 27637 89
= 27560 292
= 27564 292
imp 27640 405
imp 27639 27641
imp 27638 27642
= 5330 2058
imp 27644 89
all 27645
imp 27646 89
+ 2541 490
= 27648 636
+ 27588 142
= 27650 636
imp 27651 219
imp 27649 27652
imp 27647 27653
all 27654
= 6624 2626
imp 27656 89
all 27657
imp 27658 89
+ 4180 292
= 27660 804
imp 27661 27604
imp 27659 27662
all 27663
all 27664
spec 27623 127 27626
spec 27665 17 27666
spec 27655 5 27667
spec 27643 1 27668
mp 681 27669 3292
mp 684 27670 3292
mp 687 27671 3292
mp 219 27634 27672
subst 1047 5 1 27673 5218
subst 1068 1 5 27674 3315
refl 27553
law 27676
subst 27566 5 1 27675 27677
= 1 27575
refl 686
law 27680
subst 27679 686 490 3292 27681
subst 27562 686 27553 27678 27682
subst 27561 490 27553 27683 3292
mp 27554 27559 27684
mp 16281 3292 27685
intro 27686
gen 27687
mp 27552 3292 27688
intro 27689
dne 27690
mp 37 3292 27691
intro 27692
gen 27693
mp 704 3292 27694
intro 27695
dne 27696
intro 27697
mp 712 3292 3292
intro 27699
intro 27700
mp 714 3292 27701
intro 27702
dne 27703
mp 712 27698 27704
intro 27705
mp 428 3292 3292
intro 27707
intro 27708
mp 714 3292 27709
intro 27710
dne 27711
mp 428 27706 27712
intro 27713
mp 715 27714 3292
intro 27715
mp 705 3292 3292
intro 27717
intro 27718
mp 707 3292 27719
intro 27720
dne 27721
mp 705 27716 27722
intro 27723
intro 24747
intro 27725
mp 707 3292 27726
intro 27727
dne 27728
mp 700 27724 27729
intro 27730
mp 708 27731 3292
intro 27732
intro 27733
gen 27734
gen 27735
gen 27736
gen 27737
mp 721 27550 27738
intro 27739
s 27560
+ 27741 1
= 27742 27560
imp 27743 89
all 27744
imp 27745 89
spec 196 683 3292
+ 27575 1
= 27748 27560
imp 27749 89
all 27750
imp 27751 89
= 27742 27575
imp 27753 89
all 27754
imp 27755 89
+ 16874 490
s 27757
+ 27758 1
+ 18856 142
= 27759 27760
imp 27761 89
all 27762
imp 27763 89
+ 27760 1
= 27765 5
imp 27766 89
all 27767
imp 27768 89
= 27759 5
imp 27770 89
all 27771
imp 27772 89
imp 27769 27773
imp 27764 27774
* 2058 142
+ 27776 292
s 27777
+ 27778 1
= 27779 17
imp 27780 89
all 27781
imp 27782 89
= 27779 5
imp 27784 89
all 27785
imp 27786 89
imp 123 27787
imp 27783 27788
all 27789
s 683
spec 140 27791 3292
spec 27790 686 27792
spec 27775 683 27793
+ 16427 677
+ 27795 1
= 27796 27575
imp 27797 89
all 27798
imp 27799 89
= 27742 27795
imp 27801 89
all 27802
imp 27803 89
+ 16874 903
= 27759 27805
imp 27806 89
all 27807
imp 27808 89
+ 27805 1
= 27810 5
imp 27811 89
all 27812
imp 27813 89
imp 27814 27773
imp 27809 27815
+ 682 675
spec 27790 27817 27792
spec 27816 686 27818
+ 16427 675
+ 27820 1
= 27821 27795
imp 27822 89
all 27823
imp 27824 89
= 27742 27820
imp 27826 89
all 27827
imp 27828 89
+ 16874 677
= 27759 27830
imp 27831 89
all 27832
imp 27833 89
+ 27830 1
= 27835 5
imp 27836 89
all 27837
imp 27838 89
imp 27839 27773
imp 27834 27840
+ 682 424
spec 27790 27842 27792
spec 27841 27817 27843
= 27791 27842
= 27741 1
imp 27846 27773
spec 125 27791 3292
spec 27847 27842 27848
= 1 27820
addS 682 127
law 27851
refl 27842
law 27853
subst 27850 27842 27791 27852 27854
mp 27845 27849 27855
mp 27829 27844 27856
= 18844 16427
imp 27858 89
all 27859
imp 27860 89
+ 16874 1
= 27862 16874
imp 27863 89
all 27864
imp 27865 89
+ 16874 5
= 27835 27867
imp 27868 89
all 27869
imp 27870 89
imp 18784 27871
imp 27866 27872
+ 27776 1
= 27874 27776
imp 27875 89
all 27876
imp 27877 89
+ 27776 17
+ 27879 1
+ 27776 5
= 27880 27881
imp 27882 89
all 27883
imp 27884 89
imp 123 27885
imp 27878 27886
all 27887
+ 25719 1
= 27889 127
imp 27890 89
all 27891
imp 27892 89
+ 25719 17
+ 27894 1
= 27895 150
imp 27896 89
all 27897
imp 27898 89
imp 123 27899
imp 27893 27900
all 27901
all 27902
spec 159 682 3292
spec 27903 682 27904
spec 27888 424 27905
spec 27873 675 27906
spec 107 682 3292
mp 27861 27907 27908
mp 681 27909 3292
mp 27825 27857 27910
mp 27804 27819 27911
+ 1982 1
= 27913 27575
imp 27914 89
all 27915
imp 27916 89
= 27796 1982
imp 27918 89
all 27919
imp 27920 89
= 27810 18856
imp 27922 89
all 27923
imp 27924 89
= 18857 5
imp 27926 89
all 27927
imp 27928 89
imp 27929 27814
imp 27925 27930
+ 27776 2058
+ 27932 1
= 27933 17
imp 27934 89
all 27935
imp 27936 89
= 27933 5
imp 27938 89
all 27939
imp 27940 89
imp 123 27941
imp 27937 27942
all 27943
spec 140 27817 3292
spec 27944 685 27945
spec 27931 686 27946
* 677 183
+ 27948 1
= 27949 1982
imp 27950 89
all 27951
imp 27952 89
= 27796 27948
imp 27954 89
all 27955
imp 27956 89
* 903 424
= 27810 27958
imp 27959 89
all 27960
imp 27961 89
+ 27958 1
= 27963 5
imp 27964 89
all 27965
imp 27966 89
imp 27967 27814
imp 27962 27968
* 675 6
spec 27944 27970 27945
spec 27969 685 27971
= 27817 27970
= 27795 1
imp 27974 27814
spec 125 27817 3292
spec 27975 27970 27976
= 1 27948
mulS 675 5
law 27979
refl 27970
law 27981
subst 27978 27970 27817 27980 27982
mp 27973 27977 27983
mp 27957 27972 27984
= 27963 2541
imp 27986 89
all 27987
imp 27988 89
imp 5603 27989
imp 16873 27990
= 6624 2058
imp 27992 89
all 27993
imp 27994 89
= 19794 4180
imp 27996 89
all 27997
imp 27998 89
imp 123 27999
imp 27995 28000
all 28001
= 25619 127
imp 28003 89
all 28004
imp 28005 89
* 2626 17
+ 28007 1
= 28008 163
imp 28009 89
all 28010
imp 28011 89
imp 123 28012
imp 28006 28013
all 28014
all 28015
spec 172 675 3292
spec 28016 675 28017
spec 28002 6 28018
spec 27991 1 28019
mp 16869 28020 16912
mp 201 28021 3292
mp 27953 27985 28022
mp 27921 27947 28023
= 686 686
spec 27915 17 3292
mp 28025 28026 27681
intro 28027
mp 27917 28024 28028
mp 27800 27912 28029
mp 27756 27794 28030
= 686 683
= 27575 1
imp 28033 27769
spec 125 686 3292
spec 28034 683 28035
= 1 27560
refl 683
law 28038
subst 28037 683 490 3292 28039
subst 28033 490 683 28040 3292
mp 28032 28036 28041
mp 27752 28031 28042
mp 27746 27747 28043
intro 28044
mp 201 28045 20808
intro 28046
dne 28047
intro 28048
intro 28049
intro 28050
gen 28051
gen 28052
gen 28053
gen 28054
gen 28055
gen 28056
mp 696 27740 28057
intro 28058
+ 5 283
= 28060 142
spec 14965 283 3292
* 5 546
+ 17 28063
= 28064 1
spec 8306 283 8307
subst 28065 284 142 27525 28066
mp 28061 28062 28067
intro 28068
mp 14967 3292 28069
intro 28070
gen 28071
mp 287 27520 28072
intro 28073
dne 28074
intro 28075
gen 28076
gen 28077
gen 28078
gen 28079
mp 674 28059 28080
intro 28081
s 23857
* 28083 1
* 8959 17
s 28085
= 28084 28086
imp 28087 89
all 28088
imp 28089 89
imp 1000 28090
all 28091
imp 28092 89
all 28093
imp 219 494
imp 370 28095
all 28096
* 6 292
s 28098
* 28099 1
* 25242 17
s 28101
= 28100 28102
imp 28103 89
all 28104
imp 28105 89
imp 541 28106
all 28107
imp 28108 89
all 28109
imp 28110 89
imp 28097 28111
imp 485 28112
spec 560 17 3292
spec 28113 5 28114
mp 611 28115 3292
mp 618 28116 3292
+ 26823 127
= 5 28118
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
imp 27383 28123
imp 28124 89
imp 813 26498
imp 797 28126
all 28127
all 28128
imp 28129 89
imp 28125 28130
imp 28131 89
imp 28132 89
all 28133
imp 28134 89
s 27522
* 545 490
+ 28137 17
* 28136 28138
+ 490 28139
= 28140 580
imp 28141 89
all 28142
imp 28143 89
imp 28144 89
imp 578 28145
imp 28146 89
* 26845 127
s 28148
* 26844 636
+ 28150 142
* 28149 28151
+ 636 28152
= 28153 638
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
imp 635 28158
imp 28159 89
imp 645 28160
imp 629 28161
all 28162
all 28163
imp 28164 89
imp 28147 28165
imp 28166 89
s 443
* 277 142
+ 28169 5
* 28168 28170
+ 142 28171
spec 28133 28172 3292
= 25 545
imp 28174 89
all 28175
imp 28176 89
spec 18953 277 18954
= 143 545
imp 28179 89
all 28180
imp 28181 89
imp 22882 136
imp 23784 28183
spec 22829 127 22830
spec 28184 277 28185
mp 14885 28186 3292
+ 25131 1
= 28188 545
imp 28189 89
all 28190
imp 28191 89
= 143 25131
imp 28193 89
all 28194
imp 28195 89
* 51 490
= 9800 28197
imp 28198 89
all 28199
imp 28200 89
+ 28197 1
= 28202 5
imp 28203 89
all 28204
imp 28205 89
imp 28206 22882
imp 28201 28207
= 9812 17
imp 28209 89
all 28210
imp 28211 89
imp 123 12269
imp 28212 28213
all 28214
spec 140 127 3292
spec 28215 8290 28216
spec 28208 277 28217
= 127 8290
spec 24215 8290 24216
= 1 25131
spec 56 127 3292
refl 8290
law 28223
subst 28221 8290 127 28222 28224
mp 28219 28220 28225
mp 28196 28218 28226
= 28202 682
imp 28228 89
all 28229
imp 28230 89
imp 22882 28231
imp 21167 28232
= 257 677
imp 28234 89
all 28235
imp 28236 89
+ 7474 1
= 28238 1982
imp 28239 89
all 28240
imp 28241 89
imp 123 28242
imp 28237 28243
all 28244
= 28238 163
imp 28246 89
all 28247
imp 28248 89
imp 123 28249
imp 611 28250
all 28251
all 28252
spec 172 51 3292
spec 28253 183 28254
spec 28245 127 28255
spec 28233 127 28256
spec 361 17 3292
mp 21163 28257 28258
spec 107 127 3292
mp 19183 28259 28260
mp 28192 28227 28261
mp 28182 28187 28262
mp 28177 28178 28263
mp 578 3292 28264
* 1 28170
+ 28266 142
* 28267 278
+ 28268 5
= 28172 28269
spec 28142 28267 3292
s 588
* 28272 28138
+ 490 28273
* 1 28138
+ 28275 490
* 28276 546
+ 28277 17
= 28274 28278
s 27384
* 8958 292
+ 28281 5
* 28280 28282
+ 292 28283
* 1 28282
+ 28285 292
* 28286 8959
+ 28287 5
= 28284 28288
all 28289
s 27407
* 26844 17
+ 28292 5
* 28291 28293
+ 17 28294
* 1 28293
+ 28296 17
* 28297 26845
+ 28298 5
= 28295 28299
all 28300
all 28301
spec 573 277 3292
spec 28302 142 28303
spec 28290 5 28304
spec 28279 1 28305
mp 28270 28271 28306
intro 28307
mp 28144 28265 28308
intro 28309
mp 28147 3292 28310
= 27462 28152
imp 28312 89
all 28313
imp 28314 89
* 26046 1
= 28316 5
imp 28317 89
all 28318
imp 28319 89
+ 804 5
= 28321 26083
imp 28322 89
all 28323
imp 28324 89
imp 28325 89
imp 26082 28326
imp 28327 89
imp 28320 28328
imp 26090 28329
+ 28281 127
* 28086 28331
= 184 26092
imp 28333 89
all 28334
imp 28335 89
+ 26097 17
= 837 28337
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
imp 28336 28342
imp 28343 89
* 26092 1
= 28345 5
imp 28346 89
all 28347
imp 28348 89
+ 837 5
= 28350 28337
imp 28351 89
all 28352
imp 28353 89
imp 28354 89
imp 28336 28355
imp 28356 89
imp 28349 28357
imp 28344 28358
all 28359
= 184 26601
imp 28361 89
all 28362
imp 28363 89
+ 26606 17
= 2363 28365
imp 28366 89
all 28367
imp 28368 89
imp 28369 89
imp 28364 28370
imp 28371 89
* 26601 1
= 28373 5
imp 28374 89
all 28375
imp 28376 89
+ 2363 5
= 28378 28365
imp 28379 89
all 28380
imp 28381 89
imp 28382 89
imp 28364 28383
imp 28384 89
imp 28377 28385
imp 28372 28386
all 28387
all 28388
= 2523 580
imp 28390 89
all 28391
imp 28392 89
imp 28393 89
imp 578 28394
imp 28395 89
+ 2523 5
= 28397 580
imp 28398 89
all 28399
imp 28400 89
imp 28401 89
imp 578 28402
imp 28403 89
imp 592 28404
imp 28396 28405
all 28406
all 28407
all 28408
spec 606 292 3292
spec 28409 490 28410
spec 28389 5 28411
spec 28360 1 28412
spec 28330 28332 28413
mp 645 28414 3292
= 27462 28149
imp 28416 89
all 28417
imp 28418 89
* 903 636
s 28420
* 28421 142
s 28422
= 28316 28423
imp 28424 89
all 28425
imp 28426 89
* 28423 5
= 28316 28428
imp 28429 89
all 28430
imp 28431 89
imp 28427 28432
= 28345 17
imp 28434 89
all 28435
imp 28436 89
= 28345 69
imp 28438 89
all 28439
imp 28440 89
imp 28437 28441
all 28442
spec 390 28083 3292
spec 28443 28086 28444
spec 28433 28331 28445
* 6 636
s 28447
* 28448 1
= 28449 28423
imp 28450 89
all 28451
imp 28452 89
imp 11094 28453
spec 28454 5 3292
mp 629 28455 3292
mp 28419 28446 28456
mp 28315 28415 28457
intro 28458
intro 28459
gen 28460
gen 28461
mp 28164 28311 28462
intro 28463
mp 28167 28173 28464
intro 28465
mp 28135 3292 28466
intro 28467
gen 28468
mp 28094 28117 28469
intro 28470
dne 28471
intro 28472
intro 28473
intro 28474
gen 28475
gen 28476
gen 28477
gen 28478
mp 669 28082 28479
intro 28480
mp 578 3292 3292
intro 28482
intro 28483
mp 586 3292 28484
intro 28485
dne 28486
mp 578 3292 28487
mp 584 3292 3292
intro 28489
intro 28490
mp 586 3292 28491
intro 28492
dne 28493
= 22897 28118
imp 28495 89
all 28496
imp 28497 89
= 27384 17
imp 28499 89
all 28500
+ 26850 142
= 9565 28502
imp 28503 89
all 28504
imp 28505 89
* 8 8959
+ 28507 127
= 22897 28508
spec 28504 8 3292
* 18 26845
+ 28511 142
= 8285 28512
* 5 8959
+ 28514 127
subst 6144 292 28515 3292 6424
* 17 26845
+ 28517 142
+ 28518 1
= 28519 28512
* 26845 5
= 1 28521
refl 27384
law 28523
subst 28522 27384 17 3292 28524
subst 1028 17 27384 28525 10653
+ 28518 28521
= 28527 1
* 1 5910
* 5 5910
+ 23220 127
+ 28530 28531
+ 5 28532
+ 5539 28533
+ 28529 28534
+ 1 28535
= 1 28512
= 28512 1
+ 28530 23220
+ 5 28539
+ 5539 28540
+ 28529 28541
+ 1 28542
+ 28543 127
* 5 6455
* 17 6455
+ 28546 15689
+ 17 28547
+ 15812 28548
+ 28545 28549
+ 5 28550
+ 28551 142
= 28552 1
+ 28542 127
+ 1 28554
+ 28550 142
+ 5 28556
= 28557 8
= 28556 1
+ 28541 127
+ 28529 28560
+ 28549 142
+ 28545 28562
+ 28545 1
= 28563 28564
= 28562 1
+ 28540 127
+ 5539 28567
+ 28548 142
+ 15812 28569
= 28570 23179
= 28569 1
+ 28539 127
+ 5 28573
+ 28547 142
+ 17 28575
= 28576 25
+ 28547 1
+ 28546 23225
= 28578 28579
* 127 6520
+ 28581 5
+ 28582 1
+ 28581 8
= 28583 28584
all 28585
spec 23 28530 3292
spec 28586 23220 28587
spec 28580 127 28588
refl 28574
law 28590
subst 28577 28573 28532 28589 28591
+ 28548 1
+ 17 28578
= 28593 28594
spec 20701 28539 20702
spec 28595 127 28596
subst 28572 28574 28533 28592 28597
refl 28568
law 28599
subst 28571 28567 28533 28598 28600
+ 28549 1
+ 15812 28593
= 28602 28603
+ 15814 5
+ 28605 1
+ 15814 8
= 28606 28607
all 28608
spec 23 5539 3292
spec 28609 28540 28610
spec 28604 127 28611
subst 28566 28568 28534 28601 28612
refl 28561
law 28614
subst 28565 28560 28534 28613 28615
+ 28550 1
+ 28545 28602
= 28617 28618
* 17 6520
+ 28620 5
+ 28621 1
+ 28620 8
= 28622 28623
all 28624
spec 23 28529 3292
spec 28625 28541 28626
spec 28619 127 28627
subst 28559 28561 28535 28616 28628
refl 28555
law 28630
subst 28558 28554 28535 28629 28631
+ 28551 1
+ 5 28617
= 28633 28634
spec 22 28542 10156
spec 28635 127 28636
subst 28553 28555 28536 28632 28637
= 28512 10113
= 28511 1
+ 5910 490
+ 51 28641
* 13 28642
+ 6455 292
+ 51 28644
* 8488 28645
= 28646 1
+ 28529 5539
+ 1 28648
+ 28649 28540
+ 28545 15812
+ 5 28651
+ 28652 28548
= 28653 1
+ 28648 28540
+ 1 28655
+ 28651 28548
+ 5 28657
= 28658 8
+ 28651 1
+ 28545 23179
= 28660 28661
spec 28625 5539 28626
spec 28662 28540 28663
refl 28656
law 28665
subst 28659 28655 28542 28664 28666
+ 28652 1
+ 5 28660
= 28668 28669
spec 22 28648 10156
spec 28670 28540 28671
subst 28654 28656 28543 28667 28672
* 1 28642
* 5 28642
+ 28674 28675
* 5 28645
* 17 28645
+ 28677 28678
= 28679 1
+ 28649 28675
+ 28652 28678
= 28682 28668
= 28678 1
* 5 28641
+ 4296 28685
* 17 28644
+ 14236 28687
= 28688 1
+ 5 28685
+ 17 28687
= 28691 25
+ 6455 1
* 17 28693
+ 28546 70
= 28694 28695
spec 18270 5910 18271
spec 28696 490 28697
refl 28690
law 28699
subst 28692 28685 28539 28698 28700
+ 1 28687
= 28688 28702
refl 28686
law 28704
subst 28703 4296 5 4297 28705
subst 28689 28690 28540 28701 28706
spec 18266 28641 18272
subst 28684 28686 28540 28707 28708
refl 28681
law 28710
subst 28683 28675 28540 28709 28711
+ 1 28678
= 28679 28713
= 28677 1
* 1 28641
+ 52 28716
* 5 28644
+ 4296 28718
= 28719 1
+ 1 28716
+ 5 28718
= 28722 8
* 5 28693
+ 28545 59
= 28724 28725
spec 73 5910 10828
spec 28726 490 28727
refl 28721
law 28729
subst 28723 28716 28648 28728 28730
+ 1 28718
= 28719 28732
refl 28717
law 28734
subst 28733 52 1 4349 28735
subst 28720 28721 28649 28731 28736
spec 10827 28641 10829
subst 28715 28717 28649 28737 28738
refl 28676
law 28740
subst 28714 28674 28649 28739 28741
subst 28680 28681 28650 28712 28742
* 8488 1
+ 59 70
= 28744 28745
spec 80 1 3292
spec 79 5 28747
spec 28746 28642 28748
subst 28647 28676 28650 28743 28749
subst 28647 28650 28543 28673 28750
* 13 8959
* 8488 26845
= 28753 28744
= 26845 1
+ 28641 51
+ 28644 51
= 28757 1
+ 51 490
+ 5910 28759
+ 6455 257
+ 51 28693
= 28761 28762
+ 6520 8
+ 6520 1
+ 5 28765
= 28764 28766
all 28767
spec 34 5910 3292
spec 28768 51 28769
spec 28763 490 28770
+ 5910 9861
+ 292 51
+ 6455 28773
= 28774 28693
spec 22423 51 22424
refl 28772
law 28777
subst 28775 9861 28759 28776 28778
+ 28644 1
+ 6455 9812
= 28780 28781
+ 6520 5
+ 28783 1
= 28784 28764
all 28785
spec 23 5910 3292
spec 28786 490 28787
spec 28782 51 28788
subst 28758 28772 28760 28779 28789
subst 28758 28760 28642 28771 28790
s 28641
= 1 28757
+ 28641 0
s 28794
+ 28644 0
s 28796
= 28797 208
add0 28641
law 28799
refl 28795
law 28801
subst 28798 28794 28641 28800 28802
addS 28641 0
law 28804
subst 28758 28795 28792 28803 28805
refl 28756
law 28807
subst 28793 28756 28792 28806 28808
= 26845 208
= 26844 1
* 9847 490
* 28759 292
= 28813 1
+ 490 5910
spec 22423 5910 22424
+ 28197 5910
* 51 292
+ 28818 6455
+ 1 6455
= 28819 28820
spec 56 490 3292
refl 28817
law 28823
subst 28821 28197 490 28822 28824
* 28759 1
+ 55 1238
= 28826 28827
spec 4896 142 4897
spec 28828 490 28829
subst 28814 28817 28815 28825 28830
subst 28814 28815 28641 28816 28831
= 26844 6488
= 677 1
= 1 9861
= 9861 1
= 9317 208
add0 142
law 28838
refl 19737
law 28840
subst 28837 19736 142 28839 28841
addS 142 0
law 28843
subst 28836 19737 675 28842 28844
refl 9859
law 28846
subst 28835 9859 675 28845 28847
subst 28834 9859 9847 9864 28848
refl 8958
law 28850
subst 28833 675 9847 28849 28851
subst 28811 28812 28641 28832 28852
refl 8959
law 28854
subst 28810 8958 28641 28853 28855
subst 28755 28792 28756 28809 28856
subst 28755 28756 28642 28791 28857
refl 28752
law 28859
subst 28754 8959 28642 28858 28860
= 28511 26850
refl 28507
law 28863
subst 28862 8 13 10915 28864
subst 28640 28752 28643 28861 28865
subst 28640 28643 28543 28751 28866
refl 28508
law 28868
subst 28639 28507 28543 28867 28869
subst 28538 28544 28536 28638 28870
subst 28537 28508 28536 28871 28869
+ 28533 28649
+ 15689 142
+ 28546 28874
+ 17 28875
+ 28876 28652
= 28877 1
+ 5539 28532
+ 28529 28879
+ 1 28880
+ 5 28881
+ 15812 28875
+ 28545 28883
+ 5 28884
+ 17 28885
= 28886 1
+ 5 28880
+ 1 28888
+ 17 28884
+ 5 28890
= 28891 8
= 28890 1
+ 5 28879
+ 28529 28894
+ 17 28883
+ 28545 28896
= 28897 28564
+ 17 23179
+ 15812 25
= 28899 28900
spec 10794 5539 10795
spec 28901 28532 28902
refl 28895
law 28904
subst 28898 28894 28534 28903 28905
+ 17 28564
+ 28545 25
= 28907 28908
spec 10794 28529 10795
spec 28909 28879 28910
subst 28893 28895 28535 28906 28911
refl 28889
law 28913
subst 28892 28888 28535 28912 28914
spec 32 28880 10796
subst 28887 28889 28536 28915 28916
+ 28532 28649
+ 5 28918
+ 28875 28652
+ 17 28920
= 28921 25
= 28920 1
+ 5539 28531
+ 28529 28924
+ 1 28925
+ 28530 28926
+ 15812 28874
+ 28545 28928
+ 5 28929
+ 28546 28930
= 28931 1
+ 28530 28925
+ 1 28933
+ 28546 28929
+ 5 28935
= 28936 8
= 28935 1
+ 28530 28924
+ 28529 28939
+ 28546 28928
+ 28545 28941
= 28942 28564
+ 28546 23179
+ 28546 1
+ 15812 28945
= 28944 28946
+ 28581 1
+ 5 28948
= 28584 28949
all 28950
spec 34 28530 3292
spec 28951 5539 28952
spec 28947 28531 28953
refl 28940
law 28955
subst 28943 28939 28879 28954 28956
+ 28546 28564
+ 28545 28945
= 28958 28959
spec 28951 28529 28952
spec 28960 28924 28961
subst 28938 28940 28880 28957 28962
refl 28934
law 28964
subst 28937 28933 28880 28963 28965
+ 28546 8
+ 5 28945
= 28967 28968
spec 28951 1 28952
spec 28969 28925 28970
subst 28932 28934 28881 28966 28971
+ 28531 28649
+ 28530 28973
+ 28874 28652
+ 28546 28975
= 28976 28945
= 28975 1
+ 28529 23177
+ 1 28979
+ 23220 28980
+ 15812 142
+ 28545 28982
+ 5 28983
+ 15689 28984
= 28985 1
+ 23220 28979
+ 1 28987
+ 15689 28983
+ 5 28989
= 28990 8
= 28989 1
+ 23220 23177
+ 28529 28993
+ 15689 28982
+ 28545 28995
= 28996 28564
+ 15689 23179
+ 15812 23225
= 28998 28999
+ 5277 8
+ 5277 1
+ 5 29002
= 29001 29003
all 29004
spec 34 23220 3292
spec 29005 5539 29006
spec 29000 127 29007
refl 28994
law 29009
subst 28997 28993 28924 29008 29010
+ 15689 28564
+ 28545 23225
= 29012 29013
spec 29005 28529 29006
spec 29014 23177 29015
subst 28992 28994 28925 29011 29016
refl 28988
law 29018
subst 28991 28987 28925 29017 29019
+ 15689 8
+ 5 23225
= 29021 29022
spec 29005 1 29006
spec 29023 28979 29024
subst 28986 28988 28926 29020 29025
+ 127 28649
+ 23220 29027
+ 142 28652
+ 15689 29029
= 29030 23225
= 29029 1
+ 127 28648
+ 1 29033
+ 142 28651
+ 5 29035
= 29036 8
= 29035 1
+ 28529 23185
+ 28545 23187
= 29040 28564
refl 29039
law 29042
subst 29041 23185 23177 23190 29043
+ 142 28564
+ 28545 143
= 29045 29046
spec 10126 28529 10127
spec 29047 5539 29048
subst 29038 29039 28979 29044 29049
refl 29034
law 29051
subst 29037 29033 28979 29050 29052
spec 10126 1 10127
spec 9854 28648 29054
subst 29032 29034 28980 29053 29055
refl 29028
law 29057
subst 29031 29027 28980 29056 29058
+ 28874 1
+ 15689 143
= 29060 29061
+ 5277 5
+ 29063 1
= 29064 29001
all 29065
spec 23 23220 3292
spec 29066 127 29067
spec 29062 28649 29068
subst 28978 29028 28981 29059 29069
subst 28978 28981 28926 29026 29070
refl 28974
law 29072
subst 28977 28973 28926 29071 29073
+ 28875 1
+ 28546 29060
= 29075 29076
spec 28586 28531 28587
spec 29077 28649 29078
subst 28923 28974 28927 29074 29079
subst 28923 28927 28881 28972 29080
refl 28919
law 29082
subst 28922 28918 28881 29081 29083
+ 28876 1
+ 17 29075
= 29085 29086
spec 20701 28532 20702
spec 29087 28649 29088
subst 28878 28919 28882 29084 29089
subst 28878 28882 28536 28917 29090
+ 28533 27384
+ 28876 28521
= 29093 29085
= 28521 1
* 28642 1
* 28645 5
= 29097 1
* 28641 1
+ 55 29099
* 28644 5
+ 258 29101
= 29102 1
+ 1 29099
+ 5 29101
= 29105 8
= 29101 1
+ 7208 1238
* 6455 5
+ 29109 1393
= 29110 1
+ 28529 1238
+ 28545 1393
= 29113 28564
refl 29112
law 29115
subst 29114 1238 5539 7244 29116
= 29110 24352
= 29109 1
* 142 5539
* 490 15812
= 29121 1
* 5537 490
* 23220 1
* 5 1238
= 29124 29125
spec 85 142 14784
spec 29126 490 29127
* 1151 490
* 1235 292
= 29130 6488
refl 29129
law 29132
subst 29131 1151 5537 5542 29133
= 1 29130
spec 6481 1 6482
spec 7174 490 29136
subst 29135 29129 29120 29137 29133
subst 29122 29129 29123 29134 29138
subst 29122 29123 28529 29128 29139
* 490 1393
= 29141 1238
refl 7209
law 29143
subst 29142 1238 5539 7244 29144
spec 6529 1 6530
subst 29119 7209 29120 29145 29146
subst 29119 29120 28529 29140 29147
refl 29108
law 29149
subst 29118 7208 28529 29148 29150
subst 29111 29112 28648 29117 29151
* 28644 1
+ 6527 1395
= 29153 29154
* 28783 1
+ 6559 59
= 29156 29157
all 29158
spec 80 5910 3292
spec 29159 490 29160
spec 29155 1 29161
subst 29107 29108 28648 29152 29162
refl 29104
law 29164
subst 29106 29099 28648 29163 29165
+ 1 29101
= 29102 29167
refl 29100
law 29169
subst 29168 55 1 17157 29170
subst 29103 29104 28649 29166 29171
* 28645 1
+ 55 29153
= 29173 29174
spec 4896 28641 4897
spec 29175 1 29176
subst 29098 29100 28649 29172 29177
= 28521 64
subst 29179 8959 28642 28858 28524
subst 29095 29096 28649 29178 29180
refl 29092
law 29182
subst 29094 27384 28649 29181 29183
+ 1 28521
= 28527 29185
= 28518 1
= 28518 10113
= 28517 1
= 28517 70
refl 28514
law 29191
subst 29190 8959 28642 28858 29192
subst 29189 28675 28540 28709 29193
refl 28515
law 29195
subst 29188 28514 28540 29194 29196
subst 29187 28567 28533 28598 29197
+ 28515 27384
refl 29199
law 29200
subst 29186 28515 28533 29198 29201
subst 28528 29092 28873 29184 29202
subst 28528 28873 28536 29091 29203
subst 28528 28536 28508 28872 29204
subst 28520 27384 17 28526 29205
subst 28513 28515 292 28516 29206
mp 28509 28510 29207
intro 29208
mp 28506 3292 29209
intro 29210
gen 29211
mp 28501 3292 29212
intro 29213
dne 29214
mp 28498 3292 29215
intro 29216
gen 29217
mp 583 28494 29218
intro 29219
dne 29220
mp 597 28488 29221
intro 29222
intro 29223
intro 29224
gen 29225
gen 29226
gen 29227
gen 29228
gen 29229
mp 607 28481 29230
intro 29231
* 780 1178
+ 127 29233
= 29234 1
* 1 8987
* 17 19016
* 1 29237
+ 17 2270
+ 5 29239
+ 29238 29240
+ 14767 29241
+ 29236 29242
+ 64 29243
* 5 1178
+ 29245 127
* 29246 675
+ 29247 17
= 1 29248
= 29248 1
+ 29238 29239
+ 14767 29251
+ 29236 29252
+ 64 29253
+ 29254 5
* 5 2265
* 127 19065
* 5 29257
+ 127 2908
+ 29258 29259
+ 14680 29260
+ 29256 29261
+ 5966 29262
+ 29263 17
= 29264 1
+ 29253 5
+ 64 29266
+ 29262 17
+ 5966 29268
= 29269 10889
= 29268 1
+ 29252 5
+ 29236 29272
+ 29261 17
+ 29256 29274
+ 29256 1
= 29275 29276
= 29274 1
+ 29251 5
+ 14767 29279
+ 29260 17
+ 14680 29281
+ 14680 1
= 29282 29283
= 29281 1
+ 29239 5
+ 29238 29286
+ 29259 17
+ 29258 29288
+ 29258 1
= 29289 29290
= 29288 1
+ 5 2270
+ 17 29293
+ 127 25
+ 17 128
= 29295 29296
spec 9855 5 9856
spec 29297 2270 29298
+ 17 10930
+ 2908 17
+ 127 29301
= 29302 128
+ 2908 1
+ 1 2908
= 29304 29305
spec 15 2270 3292
spec 29306 5 29307
refl 29300
law 29309
subst 29303 10930 29293 29308 29310
+ 29259 1
+ 127 29304
= 29312 29313
spec 9874 2270 9875
spec 29314 5 29315
subst 29292 29300 29294 29311 29316
subst 29292 29294 29240 29299 29317
refl 29287
law 29319
subst 29291 29286 29240 29318 29320
+ 29260 1
+ 29258 29312
= 29322 29323
* 142 19164
* 17 29325
+ 29326 5
+ 29327 1
+ 29326 8
= 29328 29329
all 29330
spec 23 29238 3292
spec 29331 29239 29332
spec 29324 5 29333
subst 29285 29287 29241 29321 29334
refl 29280
law 29336
subst 29284 29279 29241 29335 29337
+ 29261 1
+ 14680 29322
= 29339 29340
* 17 5910
+ 29342 5
+ 29343 1
+ 29342 8
= 29344 29345
all 29346
spec 23 14767 3292
spec 29347 29251 29348
spec 29341 5 29349
subst 29278 29280 29242 29338 29350
refl 29273
law 29352
subst 29277 29272 29242 29351 29353
+ 29262 1
+ 29256 29339
= 29355 29356
* 17 2911
+ 29358 5
+ 29359 1
+ 29358 8
= 29360 29361
all 29362
spec 23 29236 3292
spec 29363 29252 29364
spec 29357 5 29365
subst 29271 29273 29243 29354 29366
refl 29267
law 29368
subst 29270 29266 29243 29367 29369
+ 29263 1
+ 5966 29355
= 29371 29372
spec 10933 29253 10934
spec 29373 5 29374
subst 29265 29267 29244 29370 29375
= 29248 42
= 29247 1
+ 14767 17
+ 64 29379
* 29380 9794
+ 14680 127
+ 5966 29382
* 29383 9847
= 29384 1
+ 64 29236
+ 29386 29252
+ 5966 29256
+ 29388 1
+ 5966 29276
= 29389 29390
spec 10933 29236 10934
spec 29391 29252 29392
* 64 9794
* 29379 9794
+ 29394 29395
* 5966 9847
* 29382 9847
+ 29397 29398
= 29399 1
+ 29386 29395
+ 29388 29398
= 29402 29389
= 29398 1
+ 14767 29238
+ 29405 29239
+ 14680 29258
+ 29407 1
+ 14680 29290
= 29408 29409
spec 29347 29238 29348
spec 29410 29239 29411
* 14767 9794
* 17 9794
+ 29413 29414
* 14680 9847
* 127 9847
+ 29416 29417
= 29418 1
+ 29405 29414
+ 29407 29417
= 29421 29408
= 29417 1
+ 14236 2270
+ 4362 2908
= 29425 29305
refl 29424
law 29427
subst 29426 14236 17 14237 29428
* 127 257
+ 4362 379
= 29430 29431
= 10355 10360
all 29433
spec 74 17 3292
spec 29434 51 29435
spec 29432 127 29436
subst 29423 29424 29239 29429 29437
refl 29420
law 29439
subst 29422 29414 29239 29438 29440
+ 1 29417
= 29418 29442
= 29416 1
* 14767 51
* 14767 127
+ 29445 29446
* 14680 51
* 14680 142
+ 29448 29449
= 29450 1
+ 14767 29446
+ 14680 29449
= 29453 29283
= 29449 1
* 2270 127
* 1 29456
* 2908 142
* 5 29458
= 29459 59
spec 14836 127 14837
refl 29457
law 29462
subst 29460 29456 29237 29461 29463
* 14680 1
* 5 14834
= 29465 29466
spec 85 2270 14784
spec 29467 127 29468
subst 29455 29457 29238 29464 29469
refl 29452
law 29471
subst 29454 29446 29238 29470 29472
+ 1 29449
= 29450 29474
spec 53 14767 3292
refl 29447
law 29477
subst 29475 29445 14767 29476 29478
subst 29451 29452 29405 29473 29479
* 14680 257
+ 29448 29465
= 29481 29482
* 29342 8
* 29342 5
* 29342 1
+ 29485 29486
= 29484 29487
all 29488
spec 74 14767 3292
spec 29489 51 29490
spec 29483 127 29491
subst 29444 29447 29405 29480 29492
refl 29415
law 29494
subst 29443 29413 29405 29493 29495
subst 29419 29420 29406 29441 29496
* 29382 1
+ 29465 379
= 29498 29499
* 29343 1
+ 29486 59
= 29501 29502
all 29503
spec 80 14767 3292
spec 29504 17 29505
spec 29500 9794 29506
subst 29404 29415 29406 29497 29507
subst 29404 29406 29252 29412 29508
refl 29401
law 29510
subst 29403 29395 29252 29509 29511
+ 1 29398
= 29399 29513
= 29397 1
* 64 51
* 64 127
+ 29516 29517
* 5966 51
* 5966 142
+ 29519 29520
= 29521 1
+ 64 29517
+ 5966 29520
= 29524 10889
* 5966 1
* 5 70
= 29526 29527
spec 85 5 14784
spec 29528 127 29529
refl 29523
law 29531
subst 29525 29517 29236 29530 29532
+ 1 29520
= 29521 29534
spec 53 64 3292
refl 29518
law 29537
subst 29535 29516 64 29536 29538
subst 29522 29523 29386 29533 29539
* 5966 257
+ 29519 29526
= 29541 29542
* 2270 8
* 2270 5
+ 29545 14806
= 29544 29546
all 29547
spec 74 64 3292
spec 29548 51 29549
spec 29543 127 29550
subst 29515 29518 29386 29540 29551
refl 29396
law 29553
subst 29514 29394 29386 29552 29554
subst 29400 29401 29387 29512 29555
* 29383 1
+ 29526 29498
= 29557 29558
* 10930 1
+ 14806 59
= 29560 29561
all 29562
spec 80 64 3292
spec 29563 29379 29564
spec 29559 9794 29565
subst 29385 29396 29387 29556 29566
subst 29385 29387 29254 29393 29567
* 29380 424
* 29383 675
= 29570 29557
refl 29569
law 29572
subst 29571 424 9794 19750 29573
* 1 675
= 29247 29575
= 29246 1
+ 64 14767
+ 29578 17
+ 5966 14680
+ 29580 1
+ 5966 29283
= 29581 29582
spec 10933 14767 10934
spec 29583 17 29584
= 29246 8285
= 29245 1
* 1 29293
* 5 25
+ 5966 59
= 29589 29590
spec 73 5 10828
spec 29591 2270 29592
= 29245 59
= 1178 1
= 1178 42
refl 563
law 29597
subst 29596 474 2270 14776 29598
subst 29595 10930 29293 29308 29599
refl 566
law 29601
subst 29594 563 29293 29600 29602
subst 29587 29588 29578 29593 29603
refl 567
law 29605
subst 29586 566 29578 29604 29606
subst 29577 29579 29380 29585 29607
refl 568
law 29609
subst 29576 567 29380 29608 29610
subst 29378 29569 29381 29574 29611
subst 29378 29381 29254 29568 29612
refl 569
law 29614
subst 29377 568 29254 29613 29615
subst 29250 29255 29244 29376 29616
subst 29249 569 29244 29617 29615
+ 29238 29293
+ 14767 29619
+ 29236 29620
+ 64 29621
+ 17 29622
+ 17 2908
+ 29258 29624
+ 14680 29625
+ 29256 29626
+ 5966 29627
+ 127 29628
= 29629 1
+ 17 29621
+ 64 29631
+ 127 29627
+ 5966 29633
= 29634 10889
= 29633 1
+ 17 29620
+ 29236 29637
+ 127 29626
+ 29256 29639
= 29640 29276
= 29639 1
+ 17 29619
+ 14767 29643
+ 127 29625
+ 14680 29645
= 29646 29283
= 29645 1
+ 29238 29294
+ 127 29624
+ 29258 29650
= 29651 29290
refl 29649
law 29653
subst 29652 29294 29240 29299 29654
+ 127 29290
+ 29258 128
= 29656 29657
spec 9855 29238 9856
spec 29658 29293 29659
subst 29648 29649 29241 29655 29660
refl 29644
law 29662
subst 29647 29643 29241 29661 29663
+ 127 29283
+ 14680 128
= 29665 29666
spec 9855 14767 9856
spec 29667 29619 29668
subst 29642 29644 29242 29664 29669
refl 29638
law 29671
subst 29641 29637 29242 29670 29672
+ 127 29276
+ 29256 128
= 29674 29675
spec 9855 29236 9856
spec 29676 29620 29677
subst 29636 29638 29243 29673 29678
refl 29632
law 29680
subst 29635 29631 29243 29679 29681
+ 127 10889
+ 5966 128
= 29683 29684
spec 9855 64 9856
spec 29685 29621 29686
subst 29630 29632 29244 29682 29687
= 29234 128
= 29233 1
+ 1 8269
+ 51 29691
* 29692 29293
+ 5 14414
+ 51 29694
* 29695 29624
= 29696 1
+ 29236 29405
+ 64 29698
+ 29293 29699
+ 29256 29407
+ 5966 29701
+ 29624 29702
= 29703 1
+ 29238 2270
+ 14767 29705
+ 29236 29706
+ 64 29707
+ 5 29708
+ 29258 2908
+ 14680 29710
+ 29256 29711
+ 5966 29712
+ 17 29713
= 29714 1
+ 5 29707
+ 64 29716
+ 17 29712
+ 5966 29718
= 29719 10889
= 29718 1
+ 5 29706
+ 29236 29722
+ 17 29711
+ 29256 29724
= 29725 29276
= 29724 1
+ 5 29705
+ 14767 29728
+ 17 29710
+ 14680 29730
= 29731 29283
+ 17 29290
+ 29258 25
= 29733 29734
spec 10794 29238 10795
spec 29735 2270 29736
refl 29729
law 29738
subst 29732 29728 29619 29737 29739
+ 17 29283
+ 14680 25
= 29741 29742
spec 10794 14767 10795
spec 29743 29705 29744
subst 29727 29729 29620 29740 29745
refl 29723
law 29747
subst 29726 29722 29620 29746 29748
+ 17 29276
+ 29256 25
= 29750 29751
spec 10794 29236 10795
spec 29752 29706 29753
subst 29721 29723 29621 29749 29754
refl 29717
law 29756
subst 29720 29716 29621 29755 29757
+ 17 10889
= 29759 10928
spec 10794 64 10795
spec 29760 29707 29761
subst 29715 29717 29622 29758 29762
+ 2270 29699
+ 5 29764
+ 2908 29702
+ 17 29766
= 29767 25
= 29766 1
+ 2270 29698
+ 64 29770
+ 2908 29701
+ 5966 29772
= 29773 10889
= 29772 1
+ 2270 29405
+ 29236 29776
+ 2908 29407
+ 29256 29778
= 29779 29276
= 29778 1
+ 2270 29238
+ 14767 29782
+ 2908 29258
+ 14680 29784
= 29785 29283
spec 29306 29238 29307
refl 29783
law 29788
subst 29786 29782 29705 29787 29789
+ 2908 29283
+ 14680 29304
= 29791 29792
+ 5910 8
+ 5910 1
+ 5 29795
= 29794 29796
all 29797
spec 34 2270 3292
spec 29798 14767 29799
spec 29793 29238 29800
subst 29781 29783 29706 29790 29801
refl 29777
law 29803
subst 29780 29776 29706 29802 29804
+ 2908 29276
+ 29256 29304
= 29806 29807
spec 29798 29236 29799
spec 29808 29405 29809
subst 29775 29777 29707 29805 29810
refl 29771
law 29812
subst 29774 29770 29707 29811 29813
+ 2908 10889
+ 5966 29304
= 29815 29816
spec 29798 64 29799
spec 29817 29698 29818
subst 29769 29771 29708 29814 29819
refl 29765
law 29821
subst 29768 29764 29708 29820 29822
+ 29624 1
+ 17 29304
= 29824 29825
spec 20701 2270 20702
spec 29826 29699 29827
subst 29704 29765 29709 29823 29828
subst 29704 29709 29622 29763 29829
* 51 29293
* 29691 29293
+ 29831 29832
* 51 29624
* 29694 29624
+ 29834 29835
= 29836 1
+ 29293 29832
+ 29624 29835
= 29839 29824
= 29835 1
+ 29236 29238
+ 29578 29842
+ 29256 29258
+ 29580 29844
= 29845 1
+ 14767 29842
+ 64 29847
+ 14680 29844
+ 5966 29849
= 29850 10889
+ 14680 29276
+ 29256 29283
= 29852 29853
+ 29342 1
+ 5 29855
= 29345 29856
all 29857
spec 34 14767 3292
spec 29858 29236 29859
spec 29854 29238 29860
refl 29848
law 29862
subst 29851 29847 29698 29861 29863
spec 29583 29842 29584
subst 29846 29848 29699 29864 29865
* 8269 29293
+ 29588 29867
* 5 29624
* 14414 29624
+ 29869 29870
= 29871 1
+ 29578 29867
+ 29580 29870
= 29874 29581
= 29870 1
* 8269 5
* 8269 2270
+ 29877 29878
* 14414 17
* 14414 2908
+ 29880 29881
= 29882 1
+ 29236 29878
+ 29256 29881
= 29885 29276
= 29881 1
* 127 2270
* 1 29888
* 142 2908
* 5 29890
= 29891 59
= 29890 1
* 474 127
* 1177 142
= 29895 5537
refl 29894
law 29897
subst 29896 474 2270 14776 29898
= 1 29895
* 142 379
= 14754 29901
spec 7175 17 7176
spec 29902 127 29903
subst 29900 29894 29888 29904 29898
subst 29893 29894 29456 29899 29905
subst 29893 29456 29237 29461 29906
refl 29889
law 29908
subst 29892 29888 29237 29907 29909
spec 14783 2270 14785
subst 29887 29889 29238 29910 29911
refl 29884
law 29913
subst 29886 29878 29238 29912 29914
+ 1 29881
= 29882 29916
= 29880 1
* 1 163
* 5 161
= 29920 59
refl 29919
law 29922
subst 29921 163 8987 11891 29923
spec 14783 5 14785
subst 29918 29919 29236 29924 29925
refl 29879
law 29927
subst 29917 29877 29236 29926 29928
subst 29883 29884 29842 29915 29929
* 14414 25
+ 29880 14781
= 29931 29932
* 2260 8
* 2260 5
* 2260 1
+ 29935 29936
= 29934 29937
all 29938
spec 74 8269 3292
spec 29939 5 29940
spec 29933 2270 29941
subst 29876 29879 29842 29930 29942
refl 29873
law 29944
subst 29875 29867 29842 29943 29945
+ 1 29870
= 29871 29947
refl 29868
law 29949
subst 29948 29588 29578 29593 29950
subst 29872 29873 29843 29946 29951
* 29694 1
+ 59 14781
= 29953 29954
spec 79 8269 28747
spec 29955 29293 29956
subst 29841 29868 29843 29952 29957
subst 29841 29843 29699 29866 29958
refl 29838
law 29960
subst 29840 29832 29699 29959 29961
+ 1 29835
= 29836 29963
= 29834 1
* 51 2270
+ 258 29966
* 51 2908
+ 7474 29968
= 29969 1
+ 5 29966
+ 17 29968
= 29972 25
spec 56 2270 3292
refl 29971
law 29975
subst 29973 29966 2270 29974 29976
+ 1 29968
= 29969 29978
refl 29967
law 29980
subst 29979 258 5 9066 29981
subst 29970 29971 29293 29977 29982
* 51 25
+ 7474 55
= 29984 29985
spec 4876 5 4877
spec 29986 2270 29987
subst 29965 29967 29293 29983 29988
refl 29833
law 29990
subst 29964 29831 29293 29989 29991
subst 29837 29838 29700 29962 29992
* 29695 1
+ 55 29953
= 29994 29995
spec 4896 29691 4897
spec 29996 29293 29997
subst 29697 29833 29700 29993 29998
subst 29697 29700 29622 29830 29999
* 29692 563
* 29695 1178
= 30002 29994
refl 30001
law 30004
subst 30003 563 29293 29600 30005
* 1 1178
= 29233 30007
= 780 1
+ 29691 51
+ 29694 51
= 30011 1
+ 51 8269
+ 1 30013
spec 10143 8269 10145
+ 8269 51
+ 1 30016
+ 14414 51
+ 5 30018
= 30019 8
+ 14414 1
+ 1 14414
= 30021 30022
spec 15 8269 3292
spec 30023 51 30024
refl 30017
law 30026
subst 30020 30016 30013 30025 30027
+ 29694 1
+ 5 30021
= 30029 30030
spec 22 8269 10156
spec 30031 51 30032
subst 30012 30017 30014 30028 30033
subst 30012 30014 29692 30015 30034
s 29691
= 1 30011
+ 29691 0
s 30038
+ 29694 0
s 30040
= 30041 208
add0 29691
law 30043
refl 30039
law 30045
subst 30042 30038 29691 30044 30046
addS 29691 0
law 30048
subst 30012 30039 30036 30047 30049
refl 30010
law 30051
subst 30037 30010 30036 30050 30052
= 780 208
= 682 1
* 9794 1
* 9847 5
= 30057 1
+ 55 379
+ 258 1149
= 30060 1
+ 1 379
+ 5 1149
= 30063 8
refl 30062
law 30065
subst 30064 379 8269 14790 30066
+ 1 1149
= 30060 30068
refl 30059
law 30070
subst 30069 55 1 17157 30071
subst 30061 30062 29691 30067 30072
spec 19728 1 19729
subst 30058 30059 29691 30073 30074
= 682 64
refl 429
law 30077
subst 30076 424 9794 19750 30078
subst 30055 30056 29691 30075 30079
refl 562
law 30081
subst 30054 429 29691 30080 30082
subst 30009 30036 30010 30053 30083
subst 30009 30010 29692 30035 30084
refl 564
law 30086
subst 30008 562 29692 30085 30087
subst 29690 30001 29693 30006 30088
subst 29690 29693 29622 30000 30089
refl 565
law 30091
subst 29689 564 29622 30090 30092
subst 29235 29623 29244 29688 30093
subst 29235 29244 569 29618 30094
gen 30095
gen 30096
gen 30097
gen 30098
mp 574 29232 30099
intro 30100
imp 541 28090
all 30102
imp 30103 89
all 30104
imp 30105 89
imp 219 30106
all 30107
spec 30107 1 3292
mp 107 30109 17222
intro 30110
imp 428 28090
all 30112
imp 30113 89
all 30114
imp 30115 89
imp 249 30116
imp 30107 30117
all 30118
imp 5589 552
all 30120
imp 30121 89
all 30122
imp 30123 89
imp 112 30124
ind 30107
s 8991
* 30127 1
* 278 0
s 30129
= 30128 30130
imp 30131 89
all 30132
imp 30133 89
imp 5589 30134
all 30135
spec 30122 0 3292
mp 30136 30137 5616
intro 30138
intro 30139
mp 30125 30126 30140
spec 27344 5 27345
mp 117 30142 12381
mp 249 30143 3292
mp 219 3292 30144
* 26845 17
s 30146
= 28100 30147
imp 30148 89
all 30149
imp 30150 89
imp 14980 30151
all 30152
imp 30153 89
all 30154
imp 30155 89
= 8844 28280
imp 30157 89
all 30158
imp 30159 89
imp 30160 89
all 30161
* 631 5
= 30163 28291
imp 30164 89
all 30165
imp 30166 89
imp 30167 89
all 30168
imp 30169 89
imp 1000 30170
imp 19183 30171
imp 26843 30172
imp 1367 30173
imp 23788 1922
imp 370 30175
all 30176
* 799 5
s 28316
= 30178 30179
imp 30180 89
all 30181
imp 30182 89
imp 30183 89
all 30184
imp 30185 89
imp 249 30186
imp 14967 30187
imp 30177 30188
imp 5778 30189
all 30190
imp 489 875
imp 370 30192
all 30193
* 832 5
* 26165 1
s 30196
= 30195 30197
imp 30198 89
all 30199
imp 30200 89
imp 30201 89
all 30202
imp 30203 89
imp 249 30204
imp 501 30205
imp 30194 30206
imp 15096 30207
all 30208
all 30209
spec 522 127 3292
spec 30210 17 30211
spec 30191 17 30212
spec 30174 5 30213
mp 485 30214 3292
mp 497 30215 3292
mp 14869 30216 19218
mp 854 30217 3292
* 28421 17
s 30219
= 28449 30220
imp 30221 89
all 30222
imp 30223 89
imp 24731 30224
all 30225
imp 30226 89
all 30227
imp 30228 89
= 7 903
imp 30230 89
all 30231
imp 30232 89
* 27101 1
* 27132 17
s 30235
= 30234 30236
imp 30237 89
all 30238
imp 30239 89
imp 30233 30240
all 30241
imp 30242 89
all 30243
imp 30244 89
* 142 30220
+ 30246 17
* 28421 30247
s 30248
= 28449 30249
imp 30250 89
all 30251
imp 30252 89
imp 24731 30253
all 30254
* 17 28280
+ 30256 1
spec 30243 30257 3292
* 832 1
= 30259 5
imp 30260 89
all 30261
imp 30262 89
s 28521
* 28149 30264
* 127 30264
+ 30266 5
* 26845 30267
s 30268
= 1 30249
* 28421 1
s 30271
* 142 30272
+ 30273 1
* 28421 30274
s 30275
* 28423 30272
= 30276 30277
* 27132 1
s 30279
* 5 30280
+ 30281 1
* 27132 30282
s 30283
* 27132 5
s 30285
* 30286 30280
= 30284 30287
all 30288
spec 533 26845 3292
spec 30289 127 30290
spec 30278 5 30291
refl 30269
law 30293
subst 30270 30269 30265 30292 30294
imp 2948 89
* 28423 30220
= 28449 30297
imp 30298 89
all 30299
imp 30300 89
* 27132 490
s 30302
= 30259 30303
imp 30304 89
all 30305
imp 30306 89
* 30303 5
= 30259 30308
imp 30309 89
all 30310
imp 30311 89
imp 30307 30312
= 28373 17
imp 30314 89
all 30315
imp 30316 89
= 28373 69
imp 30318 89
all 30319
imp 30320 89
imp 30317 30321
all 30322
* 208 292
s 30324
spec 390 30325 3292
spec 30323 28149 30326
spec 30313 30264 30327
= 30234 30303
imp 30329 89
all 30330
imp 30331 89
imp 11094 30332
spec 30333 1 3292
spec 224 142 20259
spec 392 142 14981
mp 24731 30336 3292
mp 26301 30335 30337
mp 30296 30338 3292
mp 1186 30334 30339
mp 28453 30328 30340
mp 30301 3292 30341
intro 30342
* 27132 127
s 30344
* 30303 30345
= 30234 30346
imp 30347 89
all 30348
imp 30349 89
subst 1068 1 142 3292 3315
* 903 804
s 30352
* 30353 1
= 30354 5
imp 30355 89
all 30356
imp 30357 89
* 30264 28149
= 1 30297
* 28423 1
* 1 28423
= 30361 30362
spec 66 28149 3292
spec 30363 30264 30364
refl 30265
law 30366
subst 30360 30265 30359 30365 30367
* 26135 1
= 30369 30220
imp 30370 89
all 30371
imp 30372 89
= 30354 30345
imp 30374 89
all 30375
imp 30376 89
* 30345 5
= 30354 30378
imp 30379 89
all 30380
imp 30381 89
imp 30377 30382
* 2058 837
s 30384
* 30385 1
= 30386 17
imp 30387 89
all 30388
imp 30389 89
= 30386 69
imp 30391 89
all 30392
imp 30393 89
imp 30390 30394
all 30395
spec 390 26107 3292
spec 30396 30264 30397
spec 30383 28149 30398
* 26107 17
= 30400 30264
spec 30371 17 3292
mp 30401 30402 3292
intro 30403
mp 30373 30399 30404
subst 30358 30359 30265 30368 30405
subst 30350 142 1 30351 30406
mp 30301 3292 30407
intro 30408
mp 30296 30343 30409
intro 30410
dne 30411
subst 30263 30265 30269 30295 30412
intro 30413
gen 30414
mp 30255 30258 30415
intro 30416
mp 30245 3292 30417
intro 30418
gen 30419
mp 30159 3292 30420
intro 30421
dne 30422
mp 30229 3292 30423
intro 30424
gen 30425
mp 30162 30218 30426
intro 30427
dne 30428
mp 30156 3292 30429
intro 30430
gen 30431
mp 30105 30145 30432
intro 30433
dne 30434
intro 30435
intro 30436
gen 30437
mp 30119 30141 30438
mp 30108 30111 30439
intro 30440
intro 30441
gen 30442
gen 30443
mp 561 30101 30444
intro 30445
* 17 11481
+ 30447 5
* 127 30448
s 30449
= 30450 1
* 5 1696
* 1 30452
+ 6574 5966
+ 30453 30454
+ 51 30455
s 474
* 30457 11481
= 1 30458
= 30458 1
+ 51 5966
* 30461 11483
+ 51 2270
* 30463 11909
= 30464 1
+ 30453 5966
+ 11483 30466
* 5 29237
+ 30468 2270
+ 11909 30469
= 30470 1
+ 6574 30466
+ 51 30472
+ 8987 30469
+ 51 30474
= 30475 257
+ 30468 1
+ 8987 30477
+ 30468 11488
= 30478 30479
+ 2265 8
= 30481 11921
all 30482
spec 34 6574 3292
spec 30483 30453 30484
spec 30480 5966 30485
refl 30473
law 30487
subst 30476 30472 30455 30486 30488
+ 11909 1
= 30490 11815
spec 4786 6574 4787
spec 30491 30466 30492
subst 30471 30473 30456 30489 30493
* 51 11483
* 5966 11483
+ 30495 30496
* 51 11909
* 2270 11909
+ 30498 30499
= 30500 1
+ 11483 30496
+ 11909 30499
= 30503 30490
= 30499 1
+ 5966 30453
= 8261 8292
spec 15 5966 3292
spec 30507 30453 30508
* 5966 6574
+ 29519 30510
* 2270 51
* 2270 8987
+ 30512 30513
= 30514 1
+ 5966 30510
+ 2270 30513
= 30517 8261
= 30513 1
* 1 1696
* 5 30520
* 5 19016
* 17 30522
= 30523 1
* 64 1696
spec 29528 1696 29529
* 59 1696
* 69 19016
* 1 19016
= 30528 30529
refl 30527
law 30531
subst 30530 59 64 6577 30532
= 1 30528
spec 14695 1 14696
spec 84 1696 30535
subst 30534 30527 30521 30536 30532
subst 30524 30527 30525 30533 30537
subst 30524 30525 30453 30526 30538
* 17 6574
* 5 30540
* 127 8987
* 17 30542
= 30543 70
= 30542 1
* 6574 17
spec 14813 17 14814
* 70 17
* 163 127
= 30549 8269
refl 30548
law 30551
subst 30550 70 6574 11495 30552
= 1 30549
spec 14694 17 14824
subst 30554 30548 30540 30555 30552
subst 30545 30548 30546 30553 30556
subst 30545 30546 30520 30547 30557
refl 30541
law 30559
subst 30544 30540 30520 30558 30560
spec 15818 6574 15819
subst 30519 30541 30521 30561 30562
subst 30519 30521 30453 30539 30563
refl 30516
law 30565
subst 30518 30510 30453 30564 30566
+ 1 30513
= 30514 30568
spec 53 5966 3292
refl 30511
law 30571
subst 30569 29519 5966 30570 30572
subst 30515 30516 30506 30567 30573
* 2270 257
+ 30512 14806
= 30575 30576
* 2908 8
+ 14682 14834
= 30578 30579
all 30580
spec 74 5966 3292
spec 30581 51 30582
spec 30577 6574 30583
subst 30505 30511 30506 30574 30584
subst 30505 30506 30466 30509 30585
refl 30502
law 30587
subst 30504 30496 30466 30586 30588
+ 1 30499
= 30500 30590
= 30498 1
* 51 6574
+ 1593 30593
* 51 8987
+ 1593 30595
= 30596 1
+ 51 30593
+ 51 30595
= 30599 257
spec 56 6574 3292
refl 30598
law 30602
subst 30600 30593 6574 30601 30603
+ 1 30595
= 30596 30605
refl 30594
law 30607
subst 30606 1593 51 4860 30608
subst 30597 30598 11483 30604 30609
spec 4872 6574 4878
subst 30592 30594 11483 30610 30611
refl 30497
law 30613
subst 30591 30495 11483 30612 30614
subst 30501 30502 30467 30589 30615
* 30463 1
+ 55 14806
= 30617 30618
spec 4896 5966 4897
spec 30619 11483 30620
subst 30465 30497 30467 30616 30621
subst 30465 30467 30456 30494 30622
* 30461 524
* 30463 11481
= 30625 30617
refl 30624
law 30627
subst 30626 524 11483 11526 30628
* 1 11481
= 30458 30630
= 30457 1
+ 5966 51
spec 30507 51 30508
s 5966
+ 2270 51
= 1 30636
= 30636 1
+ 5966 0
s 30639
+ 2270 0
s 30641
= 30642 208
add0 5966
law 30644
refl 30640
law 30646
subst 30643 30639 5966 30645 30647
addS 5966 0
law 30649
subst 30638 30640 30635 30648 30650
refl 30633
law 30652
subst 30637 30633 30635 30651 30653
= 30457 208
refl 529
law 30656
subst 30655 69 5966 14087 30657
subst 30632 30635 30633 30654 30658
subst 30632 30633 30461 30634 30659
refl 530
law 30661
subst 30631 529 30461 30660 30662
subst 30460 30624 30462 30629 30663
subst 30460 30462 30456 30623 30664
subst 30459 530 30456 30665 30662
+ 30455 51
+ 8987 2270
+ 30468 30668
+ 30669 51
= 30670 1
+ 51 30454
+ 30453 30672
+ 30468 257
+ 51 30477
= 30674 30675
* 17 29257
+ 30677 8
+ 30677 1
+ 5 30679
= 30678 30680
all 30681
spec 34 30453 3292
spec 30682 51 30683
spec 30676 30454 30684
+ 30454 51
+ 30453 30686
+ 30668 51
+ 30468 30688
= 30689 30477
= 30688 1
+ 6574 30461
= 11809 11815
spec 30483 51 30484
spec 30693 5966 30694
+ 6574 30633
+ 8987 30636
= 30697 11488
refl 30696
law 30699
subst 30698 30633 30461 30634 30700
+ 30668 1
+ 8987 8261
= 30702 30703
+ 11816 1
= 30705 30481
all 30706
spec 23 6574 3292
spec 30707 5966 30708
spec 30704 51 30709
subst 30691 30696 30692 30701 30710
subst 30691 30692 30672 30695 30711
refl 30687
law 30713
subst 30690 30686 30672 30712 30714
+ 30669 1
+ 30468 30702
= 30716 30717
+ 30677 5
+ 30719 1
= 30720 30678
all 30721
spec 23 30453 3292
spec 30722 30454 30723
spec 30718 51 30724
subst 30671 30687 30673 30715 30725
subst 30671 30673 30456 30685 30726
s 30455
= 1 30670
+ 30455 0
s 30730
+ 30669 0
s 30732
= 30733 208
add0 30455
law 30735
refl 30731
law 30737
subst 30734 30730 30455 30736 30738
addS 30455 0
law 30740
subst 30671 30731 30728 30739 30741
refl 30667
law 30743
subst 30729 30667 30728 30742 30744
= 30450 208
= 30449 1
* 1 5966
+ 30748 5
+ 1 30749
* 17 30750
* 5 2270
+ 30752 17
+ 5 30753
* 127 30754
= 30755 1
* 17 30749
+ 70 30757
* 127 30753
+ 163 30759
= 30760 1
+ 6574 30757
+ 8987 30759
= 30763 11488
= 30759 1
* 17 30748
+ 30766 69
* 127 30752
+ 30768 474
= 30769 1
+ 30453 69
+ 30468 474
= 30772 30477
refl 30771
law 30774
subst 30773 69 5966 14087 30775
+ 1 474
= 30769 30777
= 30768 1
* 17 5966
* 1 30780
* 5 29888
= 30782 59
= 29888 1
* 5966 17
spec 15818 17 15819
* 69 17
= 29894 8269
refl 30787
law 30789
subst 30788 69 5966 14087 30790
= 1 29894
spec 15828 17 15829
subst 30792 30787 30780 30793 30790
subst 30784 30787 30785 30791 30794
subst 30784 30785 30452 30786 30795
refl 30781
law 30797
subst 30783 30780 30452 30796 30798
* 6574 5966
spec 14813 5966 14814
* 70 5966
* 163 2270
= 30803 14767
refl 30802
law 30805
subst 30804 70 6574 11495 30806
= 1 30803
spec 14694 5966 14824
subst 30808 30802 30766 30809 30806
subst 30779 30802 30800 30807 30810
subst 30779 30800 30781 30801 30811
subst 30779 30781 30453 30799 30812
refl 30767
law 30814
subst 30778 30766 30453 30813 30815
subst 30770 30771 30466 30776 30816
+ 30752 1
* 127 30818
+ 30768 379
= 30819 30820
spec 29434 30748 29435
spec 30821 5 30822
subst 30765 30767 30466 30817 30823
refl 30762
law 30825
subst 30764 30757 30466 30824 30826
+ 1 30759
= 30760 30828
refl 30758
law 30830
subst 30829 70 6574 11495 30831
subst 30761 30762 30472 30827 30832
spec 29434 1 29435
spec 18269 30749 30834
subst 30756 30758 30472 30833 30835
subst 30756 30472 30455 30486 30836
= 30449 379
= 30448 1
+ 30749 1
+ 30753 5
= 30841 1
+ 30748 13
+ 30752 8
+ 5 30818
= 30844 30845
* 17 2908
+ 30847 8
+ 30847 1
+ 5 30849
= 30848 30850
all 30851
spec 34 30748 3292
spec 30852 1 30853
spec 30846 5 30854
+ 30748 8
+ 30752 18
= 30857 30818
refl 30856
law 30859
subst 30858 8 13 10915 30860
+ 30753 1
+ 30752 25
= 30862 30863
+ 30847 5
+ 30865 1
= 30866 30848
all 30867
spec 23 30748 3292
spec 30868 5 30869
spec 30864 1 30870
subst 30842 30856 30843 30861 30871
subst 30842 30843 30750 30855 30872
= 30448 13
= 30447 1
* 5 11483
* 17 11909
= 30877 1
+ 5 30748
spec 8306 30748 8307
* 5 6574
+ 4296 30881
* 17 8987
+ 14236 30883
= 30884 1
+ 5 30881
+ 17 30883
= 30887 25
= 30883 1
* 64 17
spec 29528 17 29529
* 59 17
* 69 127
= 30893 8269
refl 30892
law 30895
subst 30894 59 64 6577 30896
= 1 30893
spec 84 17 30535
subst 30898 30892 30881 30899 30896
subst 30889 30892 30890 30897 30900
subst 30889 30890 30748 30891 30901
refl 30886
law 30903
subst 30888 30881 30748 30902 30904
+ 1 30883
= 30884 30906
refl 30882
law 30908
subst 30907 4296 5 4297 30909
subst 30885 30886 30879 30905 30910
spec 18266 6574 18272
subst 30878 30882 30879 30911 30912
subst 30878 30879 30749 30880 30913
= 30447 70
refl 525
law 30916
subst 30915 524 11483 11526 30917
subst 30875 30876 30749 30914 30918
refl 526
law 30920
subst 30874 525 30749 30919 30921
subst 30839 30840 30750 30873 30922
refl 527
law 30924
subst 30838 526 30750 30923 30925
subst 30747 30751 30455 30837 30926
refl 528
law 30928
subst 30746 527 30455 30927 30929
subst 30451 30728 30667 30745 30930
subst 30451 30667 30456 30727 30931
subst 30451 30456 530 30666 30932
gen 30933
gen 30934
gen 30935
mp 534 30446 30936
intro 30937
* 25242 5
* 26107 1
s 30940
= 30939 30941
imp 30942 89
all 30943
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
= 58 490
imp 30949 89
all 30950
spec 26842 208 3292
spec 361 1 3292
mp 361 30952 30953
spec 14988 127 14989
= 12893 17
spec 539 5 3292
+ 183 5
= 1 30958
= 30958 1
+ 8281 5
= 30961 1
spec 10804 1 10805
subst 30962 4784 10878 10918 30963
= 30958 13
refl 7
law 30966
subst 30965 6 4782 8326 30967
subst 30960 4783 10878 30964 30968
subst 30959 7 10878 30969 30967
subst 12896 10878 7 30970 12903
subst 12896 7 17 3292 30971
mp 30956 30957 30972
intro 30973
mp 541 30955 30974
mp 17310 30975 3292
mp 1000 30954 30976
* 26984 5
s 30369
= 30978 30979
imp 30980 89
all 30981
imp 30982 89
imp 30983 89
all 30984
imp 30985 89
* 25242 1
* 25241 25241
* 25241 30988
s 30989
= 30987 30990
imp 30991 89
all 30992
= 257 25241
imp 30994 89
all 30995
imp 30996 89
spec 472 502 3292
= 257 682
imp 30999 89
all 31000
imp 31001 89
imp 370 31002
imp 21167 31003
spec 377 183 3292
spec 31004 490 31005
mp 21163 31006 28258
mp 5778 31007 3292
mp 30997 30998 31008
* 677 804
s 31010
* 31011 5
s 30354
= 31012 31013
imp 31014 89
all 31015
imp 31016 89
imp 31017 89
all 31018
imp 31019 89
* 675 26983
* 19355 31021
+ 31022 5
* 26984 31023
= 31024 30979
imp 31025 89
all 31026
imp 31027 89
* 424 25241
* 3452 31029
+ 31030 1
spec 31018 31031 3292
* 25242 31031
* 26107 31030
s 31034
= 31033 31035
spec 31026 31030 3292
= 31024 1
* 25242 31030
+ 31039 30987
* 26984 31022
+ 31041 30978
= 31042 1
+ 31039 30990
* 26983 26983
* 26983 31045
s 31046
+ 31041 31047
= 31048 1
* 630 31030
s 31050
+ 31039 31051
* 26045 31022
s 31053
+ 31041 31054
= 31055 1
+ 25242 630
* 31057 31030
s 31058
+ 26984 26045
* 31060 31022
s 31061
* 1 31022
s 31063
= 31062 31064
= 1 26135
= 26135 1
+ 424 183
* 31068 292
s 31069
+ 675 424
* 31071 636
s 31072
= 31073 1
+ 25241 630
s 31075
= 1 31060
+ 26984 1
+ 26983 1
s 31079
= 31078 31080
spec 11 25241 3292
spec 31081 630 31082
refl 31057
law 31084
subst 31077 31057 31076 31083 31085
= 31073 208
* 31071 1
+ 685 429
= 31088 31089
+ 677 5
* 31091 1
+ 27563 59
= 31092 31093
all 31094
spec 80 424 3292
spec 31095 183 31096
spec 31090 292 31097
refl 31070
law 31099
subst 31087 31069 31075 31098 31100
subst 31074 31076 31057 31086 31101
s 6466
= 26135 31103
+ 424 17
s 31105
= 1 31071
addS 424 17
law 31108
refl 31068
law 31110
subst 31107 31068 31106 31109 31111
= 677 208
+ 675 127
= 1 31114
refl 31105
law 31116
subst 31115 31105 142 3292 31117
refl 675
law 31119
subst 31113 142 31105 31118 31120
subst 28834 31106 31068 31112 31121
refl 26107
law 31123
subst 31104 675 31068 31122 31124
subst 31067 31070 31057 31102 31125
subst 31066 26107 31057 31126 31124
refl 31059
law 31128
subst 31065 31057 26107 31127 31129
+ 31039 31050
s 31131
+ 31041 31053
s 31133
= 31134 208
= 1 31061
* 31060 1
* 26984 1
* 26045 1
+ 31138 31139
= 31137 31140
+ 31011 5
* 31142 1
* 31011 1
+ 31144 59
= 31143 31145
all 31146
spec 80 25242 3292
spec 31147 630 31148
spec 31141 31030 31149
refl 31058
law 31151
subst 31136 31058 31131 31150 31152
refl 31132
law 31154
subst 31135 31131 31058 31153 31155
addS 31039 31050
law 31157
subst 31056 31132 31059 31156 31158
subst 31056 31059 31035 31130 31159
+ 31041 208
= 31048 31161
= 1 31053
= 31053 1
* 183 3452
* 292 31029
* 31165 31166
* 636 31021
* 1 31168
= 31169 31046
* 424 19355
= 1 31171
= 31171 1
* 424 23804
* 675 19346
= 31175 685
refl 31174
law 31177
subst 31176 23804 292 3292 31178
+ 30752 8987
+ 5966 31180
+ 5 31181
= 1 31175
= 31175 1
* 9794 10776
* 9847 29239
= 31186 1
+ 10776 31180
+ 29239 1
+ 17 8261
= 31189 31190
spec 20701 5966 20702
spec 31191 31180 31192
* 51 10776
* 127 10776
+ 31194 31195
* 51 29239
* 142 29239
+ 31197 31198
= 31199 1
+ 10776 31195
+ 29239 31198
= 31202 31189
= 31198 1
+ 8987 30752
spec 11821 30752 11822
* 127 5966
+ 163 31207
* 142 2270
+ 161 31209
= 31210 1
+ 8987 31207
+ 2265 31209
= 31213 11819
= 31209 1
* 5 474
* 17 1177
= 31217 70
refl 31216
law 31219
subst 31218 474 2270 14776 31220
* 8987 17
spec 14691 17 14697
* 163 17
* 161 127
= 31225 8269
refl 31224
law 31227
subst 31226 163 8987 11891 31228
= 1 31225
spec 14706 17 14707
subst 31230 31224 31207 31231 31228
subst 31215 31224 31222 31229 31232
subst 31215 31222 31216 31223 31233
subst 31215 31216 30752 31221 31234
refl 31212
law 31236
subst 31214 31207 30752 31235 31237
+ 1 31209
= 31210 31239
refl 31208
law 31241
subst 31240 163 8987 11891 31242
subst 31211 31212 31205 31238 31243
* 142 25
+ 161 1151
= 31245 31246
* 490 8
+ 1235 1238
= 31248 31249
all 31250
spec 74 127 3292
spec 31251 5 31252
spec 31247 5966 31253
subst 31204 31208 31205 31244 31254
subst 31204 31205 31180 31206 31255
refl 31201
law 31257
subst 31203 31195 31180 31256 31258
+ 1 31198
= 31199 31260
= 31197 1
* 51 5966
+ 258 31263
+ 7474 29966
= 31265 1
+ 5 31263
+ 17 29966
= 31268 25
spec 56 5966 3292
refl 31267
law 31271
subst 31269 31263 5966 31270 31272
+ 1 29966
= 31265 31274
refl 31264
law 31276
subst 31275 258 5 9066 31277
subst 31266 31267 10776 31273 31278
spec 29986 5966 29987
subst 31262 31264 10776 31279 31280
refl 31196
law 31282
subst 31261 31194 10776 31281 31283
subst 31200 31201 31188 31259 31284
spec 19728 10776 19729
subst 31187 31196 31188 31285 31286
subst 31187 31188 31182 31193 31287
* 9794 23804
* 9847 19346
= 31290 19726
= 19346 1
* 8281 5
* 9794 17
= 31294 1
+ 258 69
+ 7474 474
= 31297 1
+ 5 69
+ 17 474
= 31300 25
refl 31299
law 31302
subst 31301 69 5966 14087 31303
= 31297 30777
refl 31296
law 31306
subst 31305 258 5 9066 31307
subst 31298 31299 10776 31304 31308
= 30056 30059
spec 4896 17 4897
spec 31310 5 31311
subst 31295 31296 10776 31309 31312
= 19346 6574
refl 23804
law 31315
subst 31314 183 8281 9837 31316
subst 31292 31293 10776 31313 31317
refl 31289
law 31319
subst 31291 23804 10776 31318 31320
* 1 19346
= 31175 31322
subst 31323 424 9794 19750 31178
subst 31184 31289 31185 31321 31324
subst 31184 31185 31182 31288 31325
subst 31183 31174 31182 31326 31178
* 8281 19705
+ 17 2265
* 9794 31329
= 31330 1
+ 5966 30752
+ 19705 31332
+ 2270 30847
+ 31329 31334
= 31335 1
+ 8987 31332
+ 5 31337
+ 2265 31334
+ 17 31339
= 31340 25
= 31339 1
+ 5966 31205
+ 2265 30847
+ 2270 31344
= 31345 8261
refl 31343
law 31347
subst 31346 31205 31180 31206 31348
+ 2265 8261
+ 2270 11819
= 31350 31351
spec 11834 5966 11835
spec 31352 30752 31353
subst 31342 31343 31181 31349 31354
refl 31338
law 31356
subst 31341 31337 31181 31355 31357
+ 31329 1
+ 17 11819
= 31359 31360
spec 20701 8987 20702
spec 31361 31332 31362
subst 31336 31338 31182 31358 31363
* 51 19705
* 17 19705
+ 31365 31366
* 51 31329
* 127 31329
+ 31368 31369
= 31370 1
+ 19705 31366
+ 31329 31369
= 31373 31359
= 31369 1
+ 69 30883
* 127 2265
+ 474 31377
= 31378 1
+ 5966 30883
+ 2270 31377
= 31381 8261
= 31377 1
* 5966 127
spec 15818 127 15819
* 474 142
= 31386 5537
refl 30893
law 31388
subst 31387 69 5966 14087 31389
= 1 31386
spec 15828 127 15829
subst 31391 30893 30883 31392 31389
subst 31383 30893 31384 31390 31393
subst 31383 31384 30752 31385 31394
refl 31380
law 31396
subst 31382 30883 30752 31395 31397
+ 1 31377
= 31378 31399
refl 31376
law 31401
subst 31400 69 5966 14087 31402
subst 31379 31380 31332 31398 31403
* 127 25
+ 474 379
= 31405 31406
spec 29434 5 29435
spec 31407 8987 31408
subst 31375 31376 31332 31404 31409
refl 31372
law 31411
subst 31374 31366 31332 31410 31412
+ 1 31369
= 31370 31414
= 31368 1
+ 258 30595
* 51 2265
+ 7474 31418
= 31419 1
+ 5 30595
+ 17 31418
= 31422 25
spec 56 8987 3292
refl 31421
law 31425
subst 31423 30595 8987 31424 31426
+ 1 31418
= 31419 31428
refl 31417
law 31430
subst 31429 258 5 9066 31431
subst 31420 31421 19705 31427 31432
spec 29986 8987 29987
subst 31416 31417 19705 31433 31434
refl 31367
law 31436
subst 31415 31365 19705 31435 31437
subst 31371 31372 31333 31413 31438
spec 31310 19705 31311
subst 31331 31367 31333 31439 31440
subst 31331 31333 31182 31364 31441
* 8281 3452
* 9794 19355
= 31444 30056
refl 31443
law 31446
subst 31445 3452 19705 19754 31447
* 1 19355
= 31171 31449
refl 31165
law 31451
subst 31450 183 8281 9837 31452
subst 31173 31443 31328 31448 31453
subst 31173 31328 31182 31442 31454
subst 31173 31182 31174 31327 31455
subst 31173 31174 25241 31179 31456
subst 31172 31165 25241 31457 31452
* 26983 1
= 31459 31046
= 1 31168
= 31168 1
* 292 424
* 31463 25241
* 636 675
* 31465 26983
* 1 26983
= 31466 31467
spec 6467 424 6468
refl 31464
law 31470
subst 31468 31463 25241 31469 31471
= 1 31466
* 31465 1
* 636 685
= 31474 31475
spec 6502 424 6503
spec 31476 25241 31477
subst 31473 31464 31166 31478 31471
subst 31462 31464 30988 31472 31479
refl 31166
law 31481
subst 31461 31166 30988 31480 31482
refl 30989
law 31484
subst 31460 30988 31166 31483 31485
subst 31170 25241 31165 31458 31486
* 19355 1
* 26045 31488
* 31171 6134
= 31489 31490
* 26091 59
* 682 6162
= 31492 31493
all 31494
* 16427 59
* 1982 70
= 31496 31497
all 31498
all 31499
spec 480 183 3292
spec 31500 292 31501
spec 31495 3452 31502
spec 31491 31029 31503
subst 31164 31167 30989 31487 31504
refl 31050
law 31506
subst 31163 31050 30989 31505 31507
refl 31044
law 31509
subst 31162 30989 31050 31508 31510
subst 31049 31052 31035 31160 31511
+ 31041 1
= 31042 31513
refl 31040
law 31515
subst 31514 30987 30990 3292 31516
subst 31043 31044 31035 31512 31517
+ 31022 1
* 26984 31519
+ 31041 31138
= 31520 31521
* 31011 8
+ 31012 31144
= 31523 31524
all 31525
spec 74 25242 3292
spec 31526 31030 31527
spec 31522 1 31528
subst 31038 31040 31035 31518 31529
mp 31036 31037 31530
intro 31531
mp 31028 31032 31532
intro 31533
mp 31020 3292 31534
intro 31535
gen 31536
mp 30993 31009 31537
intro 31538
dne 31539
mp 30986 3292 31540
intro 31541
gen 31542
mp 30951 30977 31543
intro 31544
dne 31545
mp 30948 3292 31546
intro 31547
gen 31548
mp 248 3292 31549
intro 31550
dne 31551
intro 31552
intro 31553
intro 31554
intro 31555
gen 31556
gen 31557
gen 31558
gen 31559
mp 523 30938 31560
intro 31561
* 1177 69
= 31563 1
* 127 83
* 127 69
* 142 31566
= 31567 1
* 127 29527
* 161 163
= 1 31570
spec 14706 70 14707
refl 476
law 31573
subst 31571 476 31569 31572 31574
= 31567 1151
= 31566 1
* 17 163
= 1 31578
= 31578 1
= 31578 70
refl 29527
law 31582
subst 31581 70 6574 11495 31583
subst 31580 30881 30748 30902 31584
subst 31579 29527 30748 31585 31583
* 17 64
= 31207 1
* 1 69
= 31216 59
refl 31589
law 31591
subst 31590 69 5966 14087 31592
* 6574 5
spec 14813 5 14814
* 70 5
= 31224 6574
refl 31596
law 31598
subst 31597 70 6574 11495 31599
= 1 31224
spec 14694 5 14824
subst 31601 31596 31587 31602 31599
subst 31588 31596 31594 31600 31603
subst 31588 31594 31589 31595 31604
subst 31588 31589 30748 31593 31605
= 31566 379
refl 83
law 31608
subst 31607 59 64 6577 31609
subst 31577 31587 30748 31606 31610
subst 31577 30748 29527 31586 31611
refl 31565
law 31613
subst 31576 83 29527 31612 31614
subst 31568 31569 476 31575 31615
spec 29902 59 29903
subst 31564 31565 476 31616 31617
gen 31618
gen 31619
gen 31620
gen 31621
mp 481 31562 31622
intro 31623
* 17 1696
s 31625
= 23807 31626
imp 31627 89
all 31628
imp 31629 89
s 59
* 6 31631
= 31632 467
spec 31628 31631 3292
s 64
* 208 31635
* 1 18830
s 31637
= 31636 31638
* 6 5
s 31640
* 305 31641
= 31642 1
+ 18830 31637
+ 18830 31644
+ 18830 31645
+ 1 31646
+ 1 31647
+ 1 31648
+ 51 31649
+ 51 31650
* 208 19302
s 31652
* 6 1603
s 31654
= 1 31655
= 31655 1
+ 31650 51
+ 465 466
+ 465 31659
+ 465 31660
+ 5 31661
+ 5 31662
+ 5 31663
+ 51 31664
+ 31665 51
= 31666 1
+ 31649 51
+ 51 31668
+ 31664 51
+ 51 31670
= 31671 257
= 31670 1
+ 51 31648
+ 1 31674
spec 10143 31648 10145
+ 31648 51
+ 1 31677
+ 31663 51
+ 5 31679
= 31680 8
= 31679 1
+ 51 31647
+ 1 31683
spec 10143 31647 10145
+ 31647 51
+ 1 31686
+ 31662 51
+ 5 31688
= 31689 8
= 31688 1
+ 51 31646
+ 1 31692
spec 10143 31646 10145
+ 31646 51
+ 1 31695
+ 31661 51
+ 5 31697
= 31698 8
= 31697 1
+ 51 31645
+ 18830 31701
+ 465 257
= 31703 20124
spec 20115 51 20116
spec 31704 31645 31705
+ 31645 51
+ 18830 31707
+ 31660 51
+ 465 31709
= 31710 1609
= 31709 1
+ 51 31644
+ 18830 31713
spec 31704 31644 31705
+ 31644 51
+ 18830 31716
+ 31659 51
+ 465 31718
= 31719 1609
= 31718 1
+ 51 31637
+ 18830 31722
spec 31704 31637 31705
+ 31637 51
+ 18830 31725
+ 466 51
+ 465 31727
= 31728 1609
+ 466 1
+ 1 466
= 31730 31731
spec 15 31637 3292
spec 31732 51 31733
refl 31726
law 31735
subst 31729 31725 31722 31734 31736
+ 31659 1
+ 465 31730
= 31738 31739
+ 1696 5
+ 31741 1
= 31742 20112
all 31743
spec 23 18830 3292
spec 31744 31637 31745
spec 31740 51 31746
subst 31721 31726 31723 31737 31747
subst 31721 31723 31713 31724 31748
refl 31717
law 31750
subst 31720 31716 31713 31749 31751
+ 31660 1
+ 465 31738
= 31753 31754
spec 31744 31644 31745
spec 31755 51 31756
subst 31712 31717 31714 31752 31757
subst 31712 31714 31701 31715 31758
refl 31708
law 31760
subst 31711 31707 31701 31759 31761
+ 31661 1
+ 465 31753
= 31763 31764
spec 31744 31645 31745
spec 31765 51 31766
subst 31700 31708 31702 31762 31767
subst 31700 31702 31692 31706 31768
refl 31696
law 31770
subst 31699 31695 31692 31769 31771
+ 31662 1
+ 5 31763
= 31773 31774
spec 22 31646 10156
spec 31775 51 31776
subst 31691 31696 31693 31772 31777
subst 31691 31693 31683 31694 31778
refl 31687
law 31780
subst 31690 31686 31683 31779 31781
+ 31663 1
+ 5 31773
= 31783 31784
spec 22 31647 10156
spec 31785 51 31786
subst 31682 31687 31684 31782 31787
subst 31682 31684 31674 31685 31788
refl 31678
law 31790
subst 31681 31677 31674 31789 31791
+ 31664 1
+ 5 31783
= 31793 31794
spec 22 31648 10156
spec 31795 51 31796
subst 31673 31678 31675 31792 31797
subst 31673 31675 31650 31676 31798
refl 31669
law 31800
subst 31672 31668 31650 31799 31801
+ 31665 1
+ 51 31793
= 31803 31804
spec 4786 31649 4787
spec 31805 51 31806
subst 31667 31669 31651 31802 31807
s 31650
= 1 31666
+ 31650 0
s 31811
+ 31665 0
s 31813
= 31814 208
add0 31650
law 31816
refl 31812
law 31818
subst 31815 31811 31650 31817 31819
addS 31650 0
law 31821
subst 31667 31812 31809 31820 31822
refl 31658
law 31824
subst 31810 31658 31809 31823 31825
= 31655 208
= 31654 1
* 257 20022
+ 5 465
+ 5 31830
+ 51 31831
* 4782 31832
= 31833 1
+ 1 31645
+ 20022 31835
+ 5 31660
+ 31832 31837
= 31838 1
+ 20021 31835
+ 51 31840
+ 31831 31837
+ 51 31842
= 31843 257
= 31842 1
+ 20020 31835
+ 1 31846
+ 31830 31837
+ 5 31848
= 31849 8
= 31848 1
+ 18830 31835
+ 1 31852
+ 465 31837
+ 5 31854
= 31855 8
spec 20111 31645 20117
refl 31853
law 31858
subst 31856 31852 31647 31857 31859
+ 31830 1
= 31861 20110
spec 22 18830 10156
spec 31862 31835 31863
subst 31851 31853 31648 31860 31864
refl 31847
law 31866
subst 31850 31846 31648 31865 31867
+ 31831 1
+ 5 31861
= 31869 31870
spec 22 20020 10156
spec 31871 31835 31872
subst 31845 31847 31649 31868 31873
refl 31841
law 31875
subst 31844 31840 31649 31874 31876
+ 31832 1
+ 51 31869
= 31878 31879
spec 4786 20021 4787
spec 31880 31835 31881
subst 31839 31841 31650 31877 31882
* 51 20022
* 1 20022
+ 31884 31885
* 51 31832
* 5 31832
+ 31887 31888
= 31889 1
+ 20022 31885
+ 31832 31888
= 31892 31878
= 31888 1
* 1 20021
+ 52 31895
* 5 31831
+ 4296 31897
= 31898 1
+ 1 31895
+ 5 31897
= 31901 8
= 31897 1
* 1 20020
+ 18830 31904
* 5 31830
+ 465 31906
= 31907 1609
* 5 8
+ 465 59
= 31909 31910
spec 73 1 10828
spec 31911 18830 31912
refl 31905
law 31914
subst 31908 31904 31644 31913 31915
spec 31911 20020 31912
subst 31903 31905 31645 31916 31917
refl 31900
law 31919
subst 31902 31895 31645 31918 31920
+ 1 31897
= 31898 31922
refl 31896
law 31924
subst 31923 52 1 4349 31925
subst 31899 31900 31835 31921 31926
spec 10827 20021 10829
subst 31894 31896 31835 31927 31928
refl 31891
law 31930
subst 31893 31885 31835 31929 31931
+ 1 31888
= 31889 31933
= 31887 1
* 51 20021
+ 1593 31936
* 51 31831
+ 1593 31938
= 31939 1
+ 51 31936
+ 51 31938
= 31942 257
= 31938 1
* 51 20020
+ 55 31945
* 51 31830
+ 258 31947
= 31948 1
+ 1 31945
+ 5 31947
= 31951 8
= 31947 1
* 51 18830
+ 55 31954
* 51 465
+ 258 31956
= 31957 1
+ 1 31954
+ 5 31956
= 31960 8
spec 56 18830 3292
refl 31959
law 31963
subst 31961 31954 18830 31962 31964
+ 1 31956
= 31957 31966
refl 31955
law 31968
subst 31967 55 1 17157 31969
subst 31958 31959 20020 31965 31970
spec 4875 18830 18399
subst 31953 31955 20020 31971 31972
refl 31950
law 31974
subst 31952 31945 20020 31973 31975
+ 1 31947
= 31948 31977
refl 31946
law 31979
subst 31978 55 1 17157 31980
subst 31949 31950 20021 31976 31981
spec 4875 20020 18399
subst 31944 31946 20021 31982 31983
refl 31941
law 31985
subst 31943 31936 20021 31984 31986
+ 1 31938
= 31939 31988
refl 31937
law 31990
subst 31989 1593 51 4860 31991
subst 31940 31941 20022 31987 31992
spec 4872 20021 4878
subst 31935 31937 20022 31993 31994
refl 31886
law 31996
subst 31934 31884 20022 31995 31997
subst 31890 31891 31836 31932 31998
spec 4895 20022 9005
subst 31834 31886 31836 31999 32000
subst 31834 31836 31650 31883 32001
* 257 19302
* 4782 1603
= 32004 4893
refl 32003
law 32006
subst 32005 19302 20022 20085 32007
* 1 1603
= 31654 32009
refl 31652
law 32011
subst 32010 208 257 4571 32012
subst 31828 32003 31829 32008 32013
subst 31828 31829 31650 32002 32014
refl 31653
law 32016
subst 31827 31652 31650 32015 32017
subst 31657 31809 31658 31826 32018
subst 31657 31658 31651 31808 32019
subst 31656 31653 31651 32020 32017
+ 51 20020
* 4780 32022
+ 51 31830
* 11806 32024
= 32025 1
+ 1 31835
+ 51 32027
+ 32022 32028
+ 5 31837
+ 51 32030
+ 32024 32031
= 32032 1
+ 20020 32028
+ 51 32034
+ 31830 32031
+ 51 32036
= 32037 257
= 32036 1
+ 18830 32028
+ 1 32040
+ 465 32031
+ 5 32042
= 32043 8
= 32042 1
+ 18830 32027
+ 51 32046
+ 465 32030
+ 51 32048
= 32049 257
= 32048 1
spec 20111 31835 20117
subst 32051 31853 31648 31860 32052
refl 32047
law 32054
subst 32050 32046 31648 32053 32055
spec 31704 32027 31705
subst 32045 32047 31674 32056 32057
refl 32041
law 32059
subst 32044 32040 31674 32058 32060
spec 31862 32028 31863
subst 32039 32041 31675 32061 32062
subst 32039 31675 31650 31676 32063
refl 32035
law 32065
subst 32038 32034 31650 32064 32066
+ 32024 1
+ 51 31861
= 32068 32069
spec 4786 20020 4787
spec 32070 32028 32071
subst 32033 32035 31651 32067 32072
* 51 32022
* 257 32022
+ 32074 32075
* 51 32024
* 4782 32024
+ 32077 32078
= 32079 1
+ 32022 32075
+ 32024 32078
= 32082 32068
= 32078 1
+ 1 31644
+ 32022 32085
+ 5 31659
+ 32024 32087
= 32088 1
+ 20020 32085
+ 51 32090
+ 31830 32087
+ 51 32092
= 32093 257
= 32092 1
+ 18830 32085
+ 1 32096
+ 465 32087
+ 5 32098
= 32099 8
spec 20111 31644 20117
refl 32097
law 32102
subst 32100 32096 31835 32101 32103
spec 31862 32085 31863
subst 32095 32097 32027 32104 32105
refl 32091
law 32107
subst 32094 32090 32027 32106 32108
spec 32070 32085 32071
subst 32089 32091 32028 32109 32110
* 1 32022
+ 32074 32112
* 5 32024
+ 32077 32114
= 32115 1
+ 32022 32112
+ 32024 32114
= 32118 32068
= 32114 1
+ 52 31904
+ 4296 31906
= 32122 1
+ 1 31904
+ 5 31906
= 32125 8
refl 32124
law 32127
subst 32126 31904 31644 31913 32128
+ 1 31906
= 32122 32130
refl 32121
law 32132
subst 32131 52 1 4349 32133
subst 32123 32124 32085 32129 32134
spec 10827 20020 10829
subst 32120 32121 32085 32135 32136
refl 32117
law 32138
subst 32119 32112 32085 32137 32139
+ 1 32114
= 32115 32141
= 32077 1
+ 1593 31945
+ 1593 31947
= 32145 1
+ 51 31945
+ 51 31947
= 32148 257
refl 32147
law 32150
subst 32149 31945 20020 31973 32151
= 32145 31977
refl 32144
law 32154
subst 32153 1593 51 4860 32155
subst 32146 32147 32022 32152 32156
spec 4872 20020 4878
subst 32143 32144 32022 32157 32158
refl 32113
law 32160
subst 32142 32074 32022 32159 32161
subst 32116 32117 32086 32140 32162
spec 4895 32022 9005
subst 32084 32113 32086 32163 32164
subst 32084 32086 32028 32111 32165
refl 32081
law 32167
subst 32083 32075 32028 32166 32168
+ 1 32078
= 32079 32170
refl 32076
law 32172
subst 32171 32074 32022 32159 32173
subst 32080 32081 32029 32169 32174
* 11806 1
+ 55 4893
= 32176 32177
spec 4896 257 4897
spec 32178 32022 32179
subst 32026 32076 32029 32175 32180
subst 32026 32029 31651 32073 32181
* 208 1
s 32183
* 4780 32184
* 11806 31641
= 32186 32176
= 31641 1
+ 20020 51
+ 31830 51
= 32190 1
+ 1 20087
spec 10143 18830 10145
+ 1 20132
+ 5 20134
= 32195 8
refl 32194
law 32197
subst 32196 20132 20087 20133 32198
spec 31862 51 31863
subst 32191 32194 32192 32199 32200
subst 32191 32192 32022 32193 32201
s 20020
= 1 32190
+ 20020 0
s 32205
+ 31830 0
s 32207
= 32208 208
add0 20020
law 32210
refl 32206
law 32212
subst 32209 32205 20020 32211 32213
addS 20020 0
law 32215
subst 32191 32206 32203 32214 32216
refl 32189
law 32218
subst 32204 32189 32203 32217 32219
= 31641 208
= 31640 1
* 257 1
* 4782 5
= 32224 1
+ 55 18830
+ 258 465
= 32227 20040
refl 32226
law 32229
subst 32228 55 1 17157 32230
spec 4895 1 9005
subst 32225 32226 20020 32231 32232
= 31640 64
refl 32183
law 32235
subst 32234 208 257 4571 32236
subst 32222 32223 20020 32233 32237
refl 32184
law 32239
subst 32221 32183 20020 32238 32240
subst 32188 32203 32189 32220 32241
subst 32188 32189 32022 32202 32242
refl 32185
law 32244
subst 32187 32184 32022 32243 32245
* 1 31641
= 31642 32247
* 11795 32184
refl 32249
law 32250
subst 32248 11795 4780 11883 32251
subst 31643 32185 32023 32246 32252
subst 31643 32023 31651 32182 32253
subst 31643 31651 31653 32021 32254
subst 31639 208 5 24704 32255
mp 31633 31634 32256
intro 32257
mp 31630 3292 32258
intro 32259
gen 32260
mp 211 24697 32261
intro 32262
dne 32263
intro 32264
gen 32265
mp 473 31624 32266
intro 32267
spec 213 1 3292
mp 207 32269 24559
intro 32270
gen 32271
mp 464 32268 32272
intro 32273
imp 451 89
all 32275
= 27364 17
imp 32277 89
all 32278
imp 32279 89
imp 32280 89
imp 730 32281
imp 32282 89
imp 32283 89
all 32284
imp 32285 89
spec 441 9055 3292
spec 32286 17 32287
imp 738 89
all 32289
imp 32290 89
spec 32289 1 3292
imp 27371 738
* 503 1
+ 32294 5
= 32295 292
imp 32296 89
all 32297
imp 32298 89
imp 32299 89
imp 24935 32300
imp 32301 89
imp 32302 24944
all 32303
= 444 636
imp 32305 89
all 32306
imp 32307 89
imp 32308 89
imp 282 32309
imp 32310 89
= 636 284
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
imp 282 32316
imp 32317 89
imp 32311 32318
all 32319
all 32320
spec 455 127 3292
spec 32321 17 32322
spec 32304 5 32323
spec 32293 1 32324
mp 451 32325 3292
mp 291 32292 32326
intro 32327
mp 32291 3292 32328
intro 32329
gen 32330
mp 32276 32288 32331
intro 32332
dne 32333
gen 32334
gen 32335
gen 32336
mp 462 32274 32337
intro 32338
mp 450 3292 27510
intro 32340
dne 32341
mp 282 3292 32342
mp 448 3292 3292
intro 32344
intro 32345
mp 450 3292 32346
intro 32347
dne 32348
spec 582 1 3292
= 1 27523
subst 32351 444 142 3292 27531
subst 21617 444 284 27532 32352
mp 285 32350 32353
intro 32354
mp 584 3292 32355
intro 32356
gen 32357
mp 447 32349 32358
intro 32359
dne 32360
mp 288 32343 32361
intro 32362
intro 32363
gen 32364
gen 32365
gen 32366
gen 32367
mp 456 32339 32368
intro 32369
= 430 183
imp 32371 89
all 32372
imp 32373 89
imp 32374 89
imp 428 32375
imp 32376 89
imp 32377 89
all 32378
imp 32379 89
imp 440 32380
all 32381
= 24705 0
imp 32383 89
all 32384
imp 32385 89
imp 32386 89
imp 5575 32387
imp 32388 89
imp 32389 89
all 32390
imp 32391 89
ind 440
+ 58 0
= 32394 0
imp 32395 89
all 32396
imp 32397 89
imp 32398 89
imp 361 32399
imp 32400 89
spec 32390 0 3292
mp 361 3292 30953
* 208 0
+ 32404 0
= 32405 0
spec 32396 0 3292
* 6 0
+ 32408 0
= 32409 1
mul0 208
law 32411
add0 32404
law 32413
subst 32410 32404 0 32412 32414
mp 32406 32407 32415
intro 32416
mp 32398 32403 32417
intro 32418
mp 32401 32402 32419
intro 32420
mp 32392 32393 32421
+ 685 5
= 32423 424
imp 32424 89
all 32425
imp 32426 89
imp 32427 89
imp 14980 32428
imp 32429 89
imp 32430 89
all 32431
imp 32432 89
mp 434 3292 3292
intro 32434
intro 32435
mp 436 3292 32436
intro 32437
dne 32438
+ 27563 5
= 32440 675
imp 32441 89
all 32442
imp 32443 89
imp 32444 89
imp 24731 32445
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
= 6 424
imp 32451 89
= 12248 675
imp 32453 89
all 32454
imp 32455 89
+ 685 183
= 32457 424
imp 32458 89
all 32459
imp 32460 89
imp 32461 89
imp 32456 32462
imp 32463 89
spec 32448 6 3292
imp 8305 89
imp 32466 12273
imp 5603 32467
spec 225 6 3292
spec 32468 424 32469
mp 26725 32470 3292
mp 32452 32471 3292
mp 32456 3292 32472
+ 429 6
= 32474 183
spec 32459 1 3292
+ 682 183
= 32477 1
s 430
s 27553
= 32480 208
refl 32479
law 32482
subst 32481 430 17 3292 32483
addS 429 5
law 32485
subst 32478 32479 183 32484 32486
mp 32475 32476 32487
intro 32488
mp 32461 32473 32489
intro 32490
mp 32464 32465 32491
intro 32492
mp 32450 3292 32493
intro 32494
+ 685 0
= 32496 424
imp 32497 89
all 32498
imp 32499 89
imp 32500 89
imp 21167 32501
imp 32502 89
spec 32448 0 3292
spec 361 127 3292
mp 21167 3292 32505
* 424 208
+ 32507 0
= 32508 183
spec 32498 208 3292
+ 27970 0
= 32511 1
+ 429 424
= 27817 1
+ 64 1
+ 64 183
= 32515 32516
= 1 675
subst 8272 6 424 3292 8274
refl 424
law 32520
subst 32518 424 6 32519 32521
+ 58 6
refl 32523
law 32524
subst 32517 6 424 32522 32525
subst 32514 32474 183 32487 32526
mulS 424 1
law 32528
add0 32507
law 32530
subst 32512 32507 32513 32529 32531
subst 32512 32513 183 32527 32532
mp 32509 32510 32533
intro 32534
mp 32500 32506 32535
intro 32536
mp 32503 32504 32537
intro 32538
mp 32450 3292 32539
intro 32540
mp 32452 32495 32541
intro 32542
dne 32543
mp 32450 3292 32544
intro 32545
gen 32546
mp 433 32439 32547
intro 32548
dne 32549
intro 32550
mp 436 3292 27709
intro 32552
dne 32553
mp 428 32551 32554
mp 32433 3292 32555
intro 32556
gen 32557
mp 439 3292 32558
intro 32559
dne 32560
intro 32561
gen 32562
mp 32382 32422 32563
gen 32564
mp 442 32370 32565
intro 32566
imp 19952 409
imp 370 32568
all 32569
imp 32570 413
imp 32571 89
imp 32572 89
imp 370 32573
imp 32574 89
imp 32575 89
all 32576
imp 32577 89
imp 421 32578
all 32579
imp 1112 409
imp 370 32581
all 32582
imp 32583 215
imp 32584 89
imp 32585 89
imp 370 32586
imp 32587 89
imp 32588 89
all 32589
imp 32590 89
ind 421
= 59 183
imp 32593 89
all 32594
imp 32595 89
imp 1112 32596
imp 370 32597
all 32598
imp 117 89
imp 32599 32600
imp 32601 89
imp 32602 89
imp 361 32603
imp 32604 89
spec 32589 208 3292
= 257 0
imp 32607 89
all 32608
imp 32609 89
spec 196 0 3292
spec 4536 1 4537
spec 4535 0 32612
mp 370 32613 3292
mp 1112 32614 3292
mp 32610 32611 32615
intro 32616
dne 32617
intro 32618
intro 32619
gen 32620
mp 32599 3292 32621
mp 117 32622 12381
intro 32623
mp 32602 32403 32624
intro 32625
mp 32605 32606 32626
intro 32627
mp 32591 32592 32628
= 8 675
imp 32630 89
all 32631
imp 32632 89
imp 32633 409
imp 370 32634
all 32635
imp 32636 19116
imp 32637 89
imp 32638 89
imp 370 32639
imp 32640 89
imp 32641 89
all 32642
imp 32643 89
* 5 183
= 257 32645
imp 32646 89
all 32647
imp 32648 89
* 17 424
= 59 32650
imp 32651 89
all 32652
imp 32653 89
imp 19952 32654
imp 370 32655
all 32656
= 128 32645
imp 32658 89
all 32659
imp 32660 89
imp 32661 89
imp 32657 32662
imp 32663 89
imp 32664 89
imp 32649 32665
imp 32666 89
spec 32642 20079 3292
spec 377 1 3292
spec 376 6 32669
mp 370 32670 3292
spec 361 5 3292
mp 24578 32671 32672
mp 32649 3292 32673
imp 8272 89
spec 14221 183 14223
imp 489 300
imp 370 32677
spec 32678 1 3292
mp 370 32679 3292
spec 392 17 14981
spec 224 183 20259
mp 19952 32682 3292
mp 32675 32683 3292
mp 428 32681 32684
mp 405 32680 32685
mp 409 32676 32686
mp 32654 3292 32687
intro 32688
= 64 32645
spec 32652 5 3292
= 6574 32650
subst 1068 1 183 3292 3315
* 1 424
= 429 32694
spec 66 183 3292
spec 32695 5 32696
subst 32692 183 1 32693 32697
mp 32690 32691 32698
intro 32699
mp 32654 3292 32700
intro 32701
mp 32675 32689 32702
intro 32703
dne 32704
intro 32705
intro 32706
gen 32707
mp 32657 3292 32708
= 8 32645
imp 32710 89
all 32711
imp 32712 89
spec 23358 1 23359
spec 22828 20079 32714
mp 136 32715 3292
spec 400 1 3292
spec 399 6 32717
mp 24578 32718 32672
mp 32713 32716 32719
mp 32661 32709 32720
intro 32721
mp 32664 32674 32722
intro 32723
mp 32667 32668 32724
intro 32725
intro 32726
mp 136 3292 3292
intro 32728
intro 32729
mp 414 3292 32730
intro 32731
dne 32732
mp 136 32727 32733
intro 32734
mp 412 3292 3292
intro 32736
intro 32737
mp 414 3292 32738
intro 32739
dne 32740
mp 412 32735 32741
intro 32742
mp 415 3292 3292
intro 32744
intro 32745
mp 417 3292 32746
intro 32747
dne 32748
mp 415 32743 32749
intro 32750
mp 417 3292 26691
intro 32752
dne 32753
mp 370 32751 32754
intro 32755
mp 418 32756 3292
mp 32644 3292 32757
intro 32758
gen 32759
mp 420 3292 32760
intro 32761
dne 32762
intro 32763
gen 32764
mp 32580 32629 32765
gen 32766
mp 423 32567 32767
intro 32768
+ 14236 1
= 32770 69
imp 32771 89
all 32772
imp 32773 89
= 25 14236
imp 32775 89
all 32776
imp 32777 89
= 128 4362
imp 32779 89
all 32780
imp 32781 89
+ 4362 1
= 32783 5
imp 32784 89
all 32785
imp 32786 89
imp 32787 136
imp 32782 32788
spec 22829 4296 22830
spec 32789 59 32790
= 5 4296
imp 1193 136
spec 125 5 3292
spec 32793 4296 32794
= 1 14236
refl 4296
law 32797
subst 32796 4296 5 4297 32798
mp 32792 32795 32799
mp 32778 32791 32800
= 32783 163
imp 32802 89
all 32803
imp 32804 89
imp 370 32805
imp 14869 32806
= 162 1149
imp 32808 89
all 32809
imp 32810 89
imp 123 32811
imp 19183 32812
all 32813
spec 19110 5 19111
spec 32814 51 32815
spec 32807 1 32816
mp 14865 32817 14891
mp 370 32818 3292
mp 32774 32801 32819
intro 32820
gen 32821
gen 32822
mp 401 32769 32823
intro 32824
+ 8309 1
= 32826 4552
imp 32827 89
all 32828
imp 32829 89
= 9872 18
imp 32831 89
all 32832
imp 32833 89
imp 32834 17402
all 32835
spec 181 5 3292
spec 32836 1 32837
spec 179 51 32838
= 184 4552
imp 32840 89
all 32841
imp 32842 89
= 32826 183
imp 32844 89
all 32845
imp 32846 89
+ 9823 1
= 32848 424
imp 32849 89
all 32850
imp 32851 89
= 32848 5
imp 32853 89
all 32854
imp 32855 89
imp 5603 32856
imp 32852 32857
+ 9859 1
= 32859 17
imp 32860 89
all 32861
imp 32862 89
= 32859 5
imp 32864 89
all 32865
imp 32866 89
imp 123 32867
imp 32863 32868
all 32869
spec 140 4552 3292
spec 32870 6 32871
spec 32858 3327 32872
= 4552 6
imp 8311 32856
spec 125 4552 3292
spec 32875 6 32876
subst 8272 6 4782 8326 8274
subst 8311 4782 6 32878 8308
mp 32874 32877 32879
mp 32847 32873 32880
= 7 4552
imp 32882 89
all 32883
imp 32884 89
spec 18950 3327 18951
mp 188 32886 3292
= 208 3327
spec 11285 3327 11286
subst 4553 3327 257 4551 4569
subst 4525 257 3327 32890 4571
mp 32888 32889 32891
mp 32885 32887 32892
mp 32843 32881 32893
mp 32830 32839 32894
intro 32895
gen 32896
gen 32897
mp 394 32825 32898
intro 32899
= 1151 474
imp 32901 89
all 32902
imp 32903 89
* 127 64
= 32905 69
spec 32902 64 3292
* 142 5966
= 32908 1
* 379 5
* 1149 17
= 32911 6574
refl 32910
law 32913
subst 32912 379 17 3292 32914
= 1 32911
spec 14796 5 14797
subst 32916 32910 32905 32917 32914
subst 32909 32910 69 32915 32918
mp 32906 32907 32919
intro 32920
mp 32904 3292 32921
intro 32922
gen 32923
mp 382 3292 32924
intro 32925
dne 32926
intro 32927
gen 32928
gen 32929
gen 32930
mp 391 32900 32931
intro 32932
+ 1593 1
= 32934 69
imp 32935 89
all 32936
imp 32937 89
= 32934 5
imp 32939 89
all 32940
imp 32941 89
imp 32942 370
imp 1597 32943
spec 4536 1593 4537
spec 32944 59 32945
= 51 1593
imp 3435 370
spec 125 51 3292
spec 32948 1593 32949
mp 32947 32950 20184
mp 1597 32946 32951
= 32934 163
imp 32953 89
all 32954
imp 32955 89
imp 370 32956
imp 611 32957
= 28238 1149
imp 32959 89
all 32960
imp 32961 89
imp 123 32962
imp 485 32963
all 32964
spec 28253 5 28254
spec 32965 51 32966
spec 32958 1 32967
mp 366 32968 3292
mp 370 32969 3292
mp 32938 32952 32970
intro 32971
intro 32972
gen 32973
gen 32974
mp 378 32933 32975
intro 32976
gen 24584
mp 362 32977 32978
intro 32979
= 0 265
imp 32981 89
all 32982
imp 32983 89
imp 32984 89
imp 263 32985
imp 32986 89
= 0 315
imp 32988 89
all 32989
imp 32990 89
imp 32991 89
imp 313 32992
imp 32993 89
imp 2518 32994
imp 2518 89
= 0 329
imp 32997 89
all 32998
imp 32999 89
imp 33000 89
imp 328 33001
imp 33002 89
imp 32996 33003
imp 33004 89
imp 32995 33005
imp 33006 89
imp 26753 33007
imp 276 33008
all 33009
all 33010
imp 32987 89
imp 33011 33012
imp 33013 89
imp 33014 89
imp 32987 33015
imp 33016 89
imp 33017 89
all 33018
imp 33019 89
spec 354 0 3292
* 51 0
s 33022
= 257 33023
imp 33024 89
all 33025
imp 33026 89
* 1 33023
+ 33028 0
= 0 33029
imp 33030 89
all 33031
imp 33032 89
imp 33033 89
imp 33027 33034
imp 33035 89
* 183 0
s 33037
= 7 33038
imp 33039 89
all 33040
imp 33041 89
* 1 33038
+ 33043 5
= 0 33044
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
imp 33042 33049
imp 33050 89
* 307 0
s 33052
= 306 33053
imp 33054 89
all 33055
imp 33056 89
* 1 33053
+ 33058 6
= 0 33059
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
imp 33057 33064
imp 33065 89
imp 901 33066
= 7 33053
imp 33068 89
all 33069
imp 33070 89
+ 33058 5
= 0 33072
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 33071 33077
imp 33078 89
imp 902 33079
imp 33080 89
imp 33067 33081
imp 33082 89
imp 33051 33083
imp 276 33084
all 33085
all 33086
imp 33036 89
imp 33087 33088
imp 33089 89
imp 33090 89
imp 33036 33091
imp 33092 89
spec 33018 0 3292
= 3338 33023
spec 33025 0 3292
= 1 33023
= 33023 208
mul0 51
law 33099
refl 33023
law 33101
subst 33098 33022 0 33100 33102
subst 33097 33023 51 33103 33102
subst 20180 51 33023 33104 3342
mp 33095 33096 33105
intro 33106
mp 33027 3292 33107
* 0 33023
+ 33109 0
= 0 33110
spec 33031 0 3292
= 1 33110
= 33110 1
= 33110 4555
= 33109 1
* 0 51
spec 49 51 3292
= 33109 48
refl 33109
law 33120
subst 33119 33023 51 33103 33121
subst 33116 33117 0 33118 33122
refl 33110
law 33124
subst 33115 33109 0 33123 33125
subst 33114 4049 0 4054 33126
subst 33113 33110 0 33127 33125
mp 33111 33112 33128
intro 33129
mp 33033 33108 33130
intro 33131
mp 33036 3292 33132
mp 33087 3292 26776
mp 33036 33134 33132
intro 33135
mp 33090 33133 33136
intro 33137
mp 33093 33094 33138
intro 33139
mp 33020 33021 33140
intro 33141
gen 33142
mp 357 32980 33143
intro 33144
mp 201 3292 20808
intro 33146
dne 33147
intro 33148
gen 33149
gen 33150
mp 256 33145 33151
intro 33152
mp 219 20260 18076
spec 32793 1 32794
subst 1068 1 5 3292 3315
mp 119 33155 33156
mp 123 3292 33157
intro 33158
mp 1546 33154 33159
intro 33160
gen 33161
gen 33162
mp 252 33153 33163
intro 33164
= 236 235
= 235 14659
imp 33167 15032
imp 17310 33168
= 14659 236
imp 33170 1192
imp 17402 33171
all 33172
spec 241 5 3292
spec 33173 17 33174
spec 33169 1 33175
mp 501 33176 19120
= 1 10756
refl 235
law 33179
subst 33178 235 236 3292 33180
mp 33166 33177 33181
subst 1047 5 17 33182 5218
mp 37 3292 33183
intro 33184
= 14659 235
imp 33186 16281
imp 147 33187
* 142 208
= 33189 236
imp 33190 21639
imp 17335 33191
all 33192
spec 241 17 3292
spec 33193 5 33194
spec 33188 1 33195
mp 132 33196 3292
mp 237 33197 3292
mp 37 3292 33198
intro 33199
mp 19115 33185 33200
intro 33201
dne 33202
intro 33203
gen 33204
gen 33205
gen 33206
mp 245 33165 33207
intro 33208
= 20079 0
= 142 143
= 1 19736
refl 9457
law 33213
subst 33212 9457 127 19740 33214
subst 33211 0 1 3480 33215
subst 5538 128 17 3292 33216
intro 33217
= 32515 0
= 10889 0
imp 33220 206
spec 233 64 3292
spec 33221 1 33222
+ 5966 5
= 33224 1
= 1 32645
mulS 1 5
law 33227
refl 20079
law 33229
subst 33226 20079 32515 33228 33230
subst 33225 20079 0 3292 33231
mp 33219 33223 33232
mp 206 33218 33233
intro 33234
+ 10756 20079
+ 10756 0
= 33236 33237
+ 1 32645
= 33239 4555
= 32645 0
imp 33240 33241
+ 1 32650
= 33243 13
= 32650 5
imp 33244 33245
all 33246
spec 46 20079 3292
spec 33247 0 33248
spec 33242 10756 33249
* 142 183
+ 33251 32645
= 33252 1
* 128 6
* 9871 183
= 33255 1
* 17 6
* 127 183
= 33258 1
+ 33251 0
= 1 33260
add0 10756
law 33262
refl 33237
law 33264
subst 33261 33237 10756 33263 33265
= 1 33251
refl 10756
law 33268
subst 33267 10756 33257 3292 33269
subst 33259 10756 33237 33266 33270
= 33255 10758
refl 33254
law 33273
subst 33272 128 17 3292 33274
subst 33256 33257 33237 33271 33275
+ 8987 127
+ 64 33277
+ 1 33278
= 1 33255
* 8285 4782
* 10138 8281
= 33282 1
+ 10774 33277
+ 10776 1
= 33285 10890
spec 22 64 10156
spec 33286 33277 33287
* 127 4782
+ 10809 33289
* 142 8281
+ 10812 33291
= 33292 1
+ 10774 33289
+ 10776 33291
= 33295 33285
= 33291 1
spec 10114 8987 10115
+ 4362 163
+ 14264 161
= 33300 1
+ 127 163
+ 142 161
= 33303 143
refl 33302
law 33305
subst 33304 163 8987 11891 33306
= 33300 19720
spec 53 127 3292
refl 33299
law 33310
subst 33308 4362 127 33309 33311
subst 33301 33302 8988 33307 33312
* 142 257
+ 14264 1151
= 33314 33315
spec 31251 51 31252
spec 33316 5 33317
subst 33297 33299 8988 33313 33318
subst 33297 8988 33277 33298 33319
refl 33294
law 33321
subst 33296 33289 33277 33320 33322
+ 1 33291
= 33292 33324
refl 33290
law 33326
subst 33325 10809 10774 10831 33327
subst 33293 33294 33284 33323 33328
* 10138 1
+ 59 1151
= 33330 33331
spec 79 127 28747
spec 33332 4782 33333
subst 33283 33290 33284 33329 33334
subst 33283 33284 33279 33288 33335
* 8285 6
* 10138 183
= 33338 33330
refl 33337
law 33340
subst 33339 6 4782 8326 33341
subst 33272 128 8285 10116 33274
subst 33256 33337 33281 33342 33343
subst 33256 33281 33279 33336 33344
subst 33280 33254 33279 33345 33274
+ 33277 10774
+ 2265 142
+ 33348 10776
= 33349 1
+ 64 127
+ 1 33351
+ 8987 33352
+ 5966 142
+ 5 33354
+ 2265 33355
= 33356 1
+ 8987 33351
+ 1 33358
+ 2265 33354
+ 5 33360
= 33361 8
+ 2265 10889
+ 5966 11819
= 33363 33364
spec 11834 64 11835
spec 33365 127 33366
refl 33359
law 33368
subst 33362 33358 33278 33367 33369
spec 11834 1 11835
spec 30482 33351 33371
subst 33357 33359 33279 33370 33372
+ 127 10774
+ 8987 33374
+ 142 10776
+ 2265 33376
= 33377 11819
= 33376 1
+ 127 64
+ 1 33380
+ 142 5966
+ 5 33382
= 33383 8
spec 10114 64 10115
refl 33381
law 33386
subst 33384 33380 33351 33385 33387
spec 9854 64 29054
subst 33379 33381 33352 33388 33389
refl 33375
law 33391
subst 33378 33374 33352 33390 33392
+ 33348 1
+ 2265 143
= 33394 33395
+ 2911 5
+ 33397 1
= 33398 11830
all 33399
spec 23 8987 3292
spec 33400 127 33401
spec 33396 10774 33402
subst 33350 33375 33353 33393 33403
subst 33350 33353 33279 33373 33404
+ 33277 20079
+ 33348 32645
= 33407 33394
= 32645 1
= 32645 59
subst 33410 6 4782 8326 33230
subst 33409 10809 10774 10831 33411
refl 33406
law 33413
subst 33408 20079 10774 33412 33414
= 33252 33239
= 33251 1
= 33251 1151
subst 33418 6 4782 8326 33269
subst 33417 33289 33277 33320 33419
refl 33236
law 33421
subst 33416 10756 33277 33420 33422
subst 33253 33406 33347 33415 33423
subst 33253 33347 33279 33405 33424
subst 33253 33279 33254 33346 33425
subst 33253 33254 33237 33276 33426
mp 33238 33250 33427
mp 33210 33235 33428
mp 16281 3292 33429
intro 33430
gen 33431
mp 131 3292 33432
intro 33433
dne 33434
intro 33435
intro 33436
gen 33437
gen 33438
gen 33439
mp 242 33209 33440
intro 33441
= 13815 0
= 208 0
imp 33443 33444
imp 232 33445
all 33446
= 4555 0
imp 33448 18100
ind 232
mp 33449 33450 18113
= 9 0
nz 8
law 33453
addS 5 1
law 33455
subst 13817 13815 9 33456 13821
subst 13814 13815 0 3292 33457
mp 33452 33454 33458
intro 33459
dne 33460
intro 33461
intro 33462
gen 33463
mp 33447 33451 33464
gen 33465
mp 234 33442 33466
intro 33467
spec 16700 1 16701
spec 5605 5 33469
spec 25510 1 25511
mp 123 33471 3292
mp 202 33472 3292
mp 201 33470 33473
mp 219 33474 3292
mp 19402 19403 33475
intro 33476
dne 33477
intro 33478
intro 33479
gen 33480
gen 33481
mp 230 33468 33482
intro 33483
mp 207 32269 3292
spec 1667 1 3292
+ 675 5
= 33487 1
= 1 148
refl 150
law 33490
subst 33489 150 17 3292 33491
subst 1028 17 150 33492 10653
= 33487 143
+ 9794 1
+ 9847 5
= 33496 1
+ 9847 1
= 33498 10121
spec 4786 127 4787
spec 33499 1 33500
subst 33497 9850 10105 10119 33501
= 33487 13
refl 779
law 33504
subst 33503 424 9794 19750 33505
subst 33488 33495 10105 33502 33506
subst 33488 10105 10102 10136 33507
subst 33494 208 5 24704 33508
subst 33488 150 17 33493 33509
mp 5596 33486 33510
intro 33511
mp 1669 3292 33512
intro 33513
gen 33514
mp 211 33485 33515
intro 33516
dne 33517
mp 5599 3292 33518
intro 33519
= 127 128
subst 33521 0 1 3480 9463
subst 16416 25 5 3292 33522
mp 37 3292 33523
intro 33524
dne 33525
mp 5599 3292 33526
intro 33527
mp 207 33520 33528
intro 33529
dne 33530
mp 5599 3292 33531
intro 33532
gen 33533
mp 122 3292 33534
intro 33535
dne 33536
intro 33537
intro 33538
gen 33539
gen 33540
mp 226 33484 33541
intro 33542
= 8 183
imp 33544 89
all 33545
imp 33546 89
imp 253 33547
all 33548
imp 221 33549
all 33550
imp 112 89
imp 33552 1112
all 33553
ind 221
mp 112 3292 3447
intro 33556
dne 33557
intro 33558
gen 33559
mp 33554 33555 33560
spec 189 17 12379
spec 19117 1 3292
imp 749 23769
spec 190 17 3292
spec 33564 1 33565
mp 136 33566 3292
subst 16697 208 5 24704 33567
mp 5599 3292 33568
intro 33569
mp 413 33563 33570
mp 405 33562 33571
subst 32633 208 5 24704 33572
mp 14900 3292 33573
intro 33574
gen 33575
mp 211 33485 33576
intro 33577
dne 33578
mp 33547 3292 33579
intro 33580
spec 112 6 3292
subst 19952 0 1 3480 33582
mp 33547 3292 33583
intro 33584
mp 207 33581 33585
intro 33586
dne 33587
intro 33588
gen 33589
intro 33590
gen 33591
mp 33551 33561 33592
mp 222 33543 33593
intro 33594
imp 33444 89
= 6 208
imp 33597 89
all 33598
imp 33599 89
imp 33596 33600
imp 213 33601
all 33602
imp 18100 89
= 0 208
imp 33605 89
all 33606
imp 33607 89
imp 33604 33608
ind 213
mp 18100 3292 3487
intro 33611
dne 33612
intro 33613
mp 33609 33610 33614
= 208 208
spec 33598 1 3292
refl 208
law 33618
mp 33616 33617 33619
intro 33620
intro 33621
intro 33622
gen 33623
mp 33603 33615 33624
mp 214 33595 33625
intro 33626
mp 201 33470 3292
spec 125 1 3292
spec 124 5 33629
mp 1068 33630 22147
mp 219 33628 33631
mp 19402 19403 33632
intro 33633
intro 33634
gen 33635
gen 33636
mp 205 33627 33637
intro 33638
nz 1
law 33640
= 13815 4557
= 10945 4555
imp 33643 12292
+ 1 183
= 33645 13
= 183 5
imp 33646 33647
all 33648
spec 46 208 3292
spec 33649 0 33650
spec 33644 5 33651
subst 30960 5 4557 9467 3292
subst 13818 10878 7 30970 13823
subst 13818 7 4557 33653 33654
mp 33642 33652 33655
mp 33444 33641 33656
mp 89 3292 33657
intro 33658
gen 33659
mp 194 3292 33660
intro 33661
dne 33662
intro 33663
gen 33664
mp 197 33639 33665
intro 33666
spec 18946 1 3292
+ 424 5
= 33669 208
subst 1047 5 25 17788 5218
= 33669 1
+ 51 42
s 25
s 150
= 1 33675
= 33675 1
+ 42 51
+ 1296 51
= 33679 1
+ 1 8281
spec 10143 17 10145
+ 1 8309
+ 5 9823
= 33684 8
refl 33683
law 33686
subst 33685 8309 8281 9822 33687
= 22774 10792
spec 22 17 10156
spec 33689 51 33690
subst 33680 33683 33681 33688 33691
subst 33680 33681 33673 33682 33692
s 42
= 1 33679
+ 42 0
s 33696
+ 1296 0
s 33698
= 33699 208
add0 42
law 33701
refl 33697
law 33703
subst 33700 33696 42 33702 33704
addS 42 0
law 33706
subst 33680 33697 33694 33705 33707
refl 33678
law 33709
subst 33695 33678 33694 33708 33710
= 33675 208
refl 33674
law 33713
subst 33712 25 42 22354 33714
subst 33677 33694 33678 33711 33715
subst 33677 33678 33673 33693 33716
subst 33676 33674 33673 33717 33714
+ 9794 5
= 33719 1
+ 51 150
= 33721 257
refl 10803
law 33723
subst 33722 25 42 22354 33724
= 33495 9850
spec 4786 17 4787
spec 33726 1 33727
subst 33720 10803 33673 33725 33728
= 33669 13
refl 184
law 33731
subst 33730 183 8281 9837 33732
subst 33672 10802 33673 33729 33733
subst 33672 33673 33674 33718 33734
subst 33670 25 5 33671 33735
mp 185 33668 33736
intro 33737
mp 18948 3292 33738
intro 33739
gen 33740
mp 122 3292 33741
intro 33742
dne 33743
intro 33744
gen 33745
gen 33746
mp 191 33667 33747
intro 33748
spec 145 1 3292
+ 128 5
= 33751 18
= 9872 128
= 9871 127
imp 33753 33754
= 22889 8
= 17748 5
imp 33756 33757
all 33758
spec 40 128 3292
spec 33759 17 33760
spec 33755 5 33761
+ 9871 17
= 33763 1
+ 1 1296
+ 148 5
= 1 33766
= 33766 1
+ 1234 5
= 33769 1
+ 5 8285
spec 32 127 10796
+ 17 9871
= 33773 25
refl 10792
law 33775
subst 33774 128 8285 10116 33776
+ 17 143
= 22783 33778
spec 20701 127 20702
spec 33779 1 33780
subst 33770 10792 33771 33777 33781
subst 33770 33771 33765 33772 33782
= 33766 13
refl 174
law 33785
subst 33784 150 1296 22638 33786
subst 33768 22774 33765 33783 33787
subst 33767 174 33765 33788 33786
+ 8285 5
+ 10138 17
= 33791 1
+ 1 150
+ 5 148
= 33794 8
refl 33793
law 33796
subst 33795 150 1296 22638 33797
spec 10155 5 10157
subst 33792 33793 33765 33798 33799
= 33763 42
refl 33751
law 33802
subst 33801 128 8285 10116 33803
subst 33764 33790 33765 33800 33804
subst 33764 33765 174 33789 33805
subst 33764 174 18 3292 33806
mp 33752 33762 33807
mp 129 33750 33808
intro 33809
mp 147 3292 33810
intro 33811
gen 33812
mp 177 3292 33813
intro 33814
dne 33815
intro 33816
gen 33817
gen 33818
gen 33819
mp 182 33749 33820
intro 33821
= 19651 161
imp 33823 89
all 33824
imp 33825 89
= 19663 7179
imp 33827 89
all 33828
imp 33829 89
+ 8987 1151
+ 7179 33831
= 33832 161
spec 33828 33831 3292
+ 2265 64
+ 6485 33835
= 33836 8269
= 1 22897
refl 593
law 33839
subst 33838 593 142 3292 33840
subst 4457 142 593 33841 8277
* 22897 5
+ 2265 33843
+ 6485 33844
* 22897 1
= 33845 33846
= 1 9871
subst 33848 128 17 3292 9944
subst 1028 17 128 33849 10653
= 33845 1
+ 8987 2911
+ 5539 33852
+ 64 33853
* 593 128
* 22897 9871
= 1 33856
= 33856 1
* 22691 8285
+ 17 292
* 33860 10138
= 33861 1
+ 64 8987
+ 5539 2911
+ 33863 33864
+ 5966 2265
+ 15812 6473
+ 33866 33867
= 33868 1
+ 8987 33864
+ 64 33870
+ 2265 33867
+ 5966 33872
= 33873 10889
+ 2265 23179
+ 15812 11819
= 33875 33876
spec 11834 5539 11835
spec 33877 2911 33878
refl 33871
law 33880
subst 33874 33870 33853 33879 33881
+ 33866 1
= 33883 33364
spec 10933 8987 10934
spec 33884 33864 33885
subst 33869 33871 33854 33882 33886
* 5 8285
* 490 8285
+ 33888 33889
* 17 10138
* 292 10138
+ 33891 33892
= 33893 1
+ 33863 33889
+ 33866 33892
= 33896 33883
= 33892 1
+ 1238 7179
+ 1393 6485
= 33900 1
+ 5539 7179
+ 15812 6485
= 33903 23179
refl 33902
law 33905
subst 33904 7179 2911 7182 33906
+ 1 6485
= 33900 33908
refl 33899
law 33910
subst 33909 1238 5539 7244 33911
subst 33901 33902 33864 33907 33912
spec 24381 1 24382
spec 10379 127 33914
subst 33898 33899 33864 33913 33915
refl 33895
law 33917
subst 33897 33889 33864 33916 33918
+ 1 33892
= 33893 33920
= 33891 1
+ 59 8987
+ 69 2265
= 33924 11820
refl 33923
law 33926
subst 33925 59 64 6577 33927
spec 18270 1 18271
spec 72 127 33929
subst 33922 33923 33863 33928 33930
refl 33890
law 33932
subst 33921 33888 33863 33931 33933
subst 33894 33895 33865 33919 33934
* 33860 1
+ 70 1395
= 33936 33937
* 150 1
+ 379 59
= 33939 33940
all 33941
spec 80 5 3292
spec 33942 490 33943
spec 33938 8285 33944
subst 33862 33890 33865 33935 33945
subst 33862 33865 33854 33887 33946
* 22691 128
* 33860 9871
= 33949 33936
refl 33948
law 33951
subst 33950 128 8285 10116 33952
* 1 9871
= 33856 33954
spec 22423 5 22424
refl 33855
law 33957
subst 33955 593 22691 33956 33958
subst 33858 33948 33859 33953 33959
subst 33858 33859 33854 33947 33960
subst 33857 33855 33854 33961 33958
+ 5539 8987
+ 64 33963
+ 2911 33964
+ 15812 2265
+ 5966 33966
+ 6473 33967
= 33968 1
+ 2911 33963
+ 64 33970
+ 6473 33966
+ 5966 33972
= 33973 10889
= 33972 1
+ 2911 8987
+ 5539 33976
+ 6473 2265
+ 15812 33978
= 33979 23179
+ 6473 1
+ 1 6473
= 33981 33982
spec 15 2911 3292
spec 33983 8987 33984
refl 33977
law 33986
subst 33980 33976 33852 33985 33987
+ 6473 23179
+ 15812 33981
= 33989 33990
+ 2900 8
+ 2900 1
+ 5 33993
= 33992 33994
all 33995
spec 34 2911 3292
spec 33996 5539 33997
spec 33991 8987 33998
subst 33975 33977 33853 33988 33999
refl 33971
law 34001
subst 33974 33970 33853 34000 34002
+ 6473 10889
+ 5966 33981
= 34004 34005
spec 33996 64 33997
spec 34006 33963 34007
subst 33969 33971 33854 34003 34008
* 593 1
+ 8987 34010
+ 2911 34011
+ 6473 33844
= 34013 33981
= 33844 1
+ 64 5539
+ 8987 34016
+ 5966 15812
+ 2265 34018
= 34019 1
+ 8987 5539
+ 64 34021
+ 2265 15812
+ 5966 34023
= 34024 10889
spec 11821 5539 11822
refl 34022
law 34027
subst 34025 34021 33963 34026 34028
spec 33365 5539 33366
subst 34020 34022 33964 34029 34030
= 33844 11819
= 33843 1
* 22691 1
* 33860 5
= 34035 1
+ 59 1238
+ 69 1393
= 34038 1
+ 64 1238
+ 5966 1393
= 34041 10889
refl 34040
law 34043
subst 34042 1238 5539 7244 34044
= 34038 24352
refl 34037
law 34047
subst 34046 59 64 6577 34048
subst 34039 34040 34016 34045 34049
spec 33938 1 33944
subst 34036 34037 34016 34050 34051
= 33843 64
refl 34010
law 34054
subst 34053 593 22691 33956 34055
subst 34033 34034 34016 34052 34056
refl 34011
law 34058
subst 34032 34010 34016 34057 34059
subst 34015 34017 33964 34031 34060
refl 34012
law 34062
subst 34014 34011 33964 34061 34063
+ 1 33844
= 33845 34065
+ 7179 34011
refl 34067
law 34068
subst 34066 7179 2911 7182 34069
subst 33851 34012 33965 34064 34070
subst 33851 33965 33854 34009 34071
subst 33851 33854 33855 33962 34072
subst 33847 128 17 33850 34073
subst 33837 593 142 33842 34074
mp 33833 33834 34075
intro 34076
mp 33830 3292 34077
intro 34078
gen 34079
mp 131 3292 34080
intro 34081
dne 34082
mp 33826 3292 34083
intro 34084
gen 34085
mp 146 3292 34086
intro 34087
dne 34088
intro 34089
intro 34090
gen 34091
gen 34092
gen 34093
gen 34094
mp 173 33822 34095
intro 34096
+ 2862 1
= 34098 148
imp 34099 89
all 34100
imp 34101 89
+ 2865 1
= 34103 2862
imp 34104 89
all 34105
imp 34106 89
+ 2862 8
= 34108 148
spec 34105 8 3292
+ 2865 18
= 34111 8285
= 34111 22898
= 34111 1
+ 5 9844
+ 1 34115
+ 593 128
+ 22897 9871
= 1 34118
= 34118 1
+ 22691 8285
+ 33860 10138
= 34122 1
+ 1 9844
+ 5 34124
spec 32 9844 10796
+ 490 8285
+ 5 34127
+ 292 10138
+ 17 34129
= 34130 25
= 34129 1
+ 1 2862
+ 5 2865
= 34134 8
spec 22423 127 22424
refl 34133
law 34137
subst 34135 2862 9844 34136 34138
+ 636 8
+ 5 16674
= 34140 34141
all 34142
spec 34 490 3292
spec 34143 1 34144
spec 9814 127 34145
subst 34132 34133 34124 34139 34146
refl 34128
law 34148
subst 34131 34127 34124 34147 34149
+ 33860 1
+ 17 9812
= 34151 34152
spec 20701 490 20702
spec 34153 8285 34154
subst 34123 34128 34125 34150 34155
subst 34123 34125 34116 34126 34156
+ 22691 128
+ 33860 9871
= 34159 34151
refl 34158
law 34161
subst 34160 128 8285 10116 34162
+ 1 9871
= 34118 34164
refl 34117
law 34166
subst 34165 593 22691 33956 34167
subst 34120 34158 34121 34163 34168
subst 34120 34121 34116 34157 34169
subst 34119 34117 34116 34170 34167
+ 9844 13
+ 23146 8488
= 34173 1
+ 1 22691
+ 127 34175
+ 5 33860
+ 142 34177
= 34178 1
+ 127 22691
+ 1 34180
+ 142 33860
+ 5 34182
= 34183 8
+ 142 25
= 34185 33778
spec 10126 5 10127
spec 34186 490 34187
refl 34181
law 34189
subst 34184 34180 34115 34188 34190
spec 9854 22691 29054
subst 34179 34181 34116 34191 34192
+ 490 13
+ 127 34194
+ 292 8488
+ 142 34196
= 34197 143
= 34196 1
+ 1 593
+ 5 22897
= 34201 8
refl 34200
law 34203
subst 34202 593 22691 33956 34204
spec 9814 5 34145
subst 34199 34200 34175 34205 34206
refl 34195
law 34208
subst 34198 34194 34175 34207 34209
+ 23146 1
+ 142 9812
= 34211 34212
= 24144 10123
all 34214
spec 23 127 3292
spec 34215 490 34216
spec 34213 13 34217
subst 34174 34195 34176 34210 34218
subst 34174 34176 34116 34193 34219
+ 9844 8
+ 23146 18
= 34222 34211
refl 34221
law 34224
subst 34223 8 13 10915 34225
+ 1 18
= 34111 34227
refl 34108
law 34229
subst 34228 2862 9844 34136 34230
subst 34114 34221 34172 34226 34231
subst 34114 34172 34116 34220 34232
subst 34114 34116 34117 34171 34233
subst 34113 128 17 33850 34234
subst 34112 593 142 33842 34235
mp 34109 34110 34236
intro 34237
mp 34107 3292 34238
intro 34239
gen 34240
mp 131 3292 34241
intro 34242
dne 34243
mp 34102 3292 34244
intro 34245
gen 34246
mp 146 3292 34247
intro 34248
dne 34249
intro 34250
intro 34251
gen 34252
gen 34253
gen 34254
gen 34255
mp 160 34097 34256
intro 34257
= 9852 17
spec 19099 8 3292
+ 490 18
= 34261 1
= 34261 13
= 1 17748
subst 34264 9871 127 3292 26378
subst 2948 127 9871 34265 10761
+ 1 10138
+ 17748 5
= 1 34268
= 34268 1
+ 22795 5
= 34271 1
+ 5 10113
spec 32 142 10796
+ 17 593
= 34275 25
spec 9802 1 9803
refl 9853
law 34278
subst 34276 143 10113 34277 34279
+ 17 9800
= 22796 34281
spec 20701 142 20702
spec 34282 1 34283
subst 34272 9853 34273 34280 34284
subst 34272 34273 34267 34274 34285
= 34268 13
spec 9802 5 9803
refl 9872
law 34289
subst 34287 9871 10138 34288 34290
subst 34270 10154 34267 34286 34291
subst 34269 9872 34267 34292 34290
+ 142 13
+ 490 8488
= 34295 1
+ 5 17748
= 34297 8
refl 34164
law 34299
subst 34298 9871 10138 34288 34300
spec 9815 1 9816
spec 10125 5 34302
subst 34296 34164 34267 34301 34303
= 34261 9800
refl 9852
law 34306
subst 34305 8 13 10915 34307
subst 34262 34294 34267 34304 34308
subst 34262 34267 9872 34293 34309
subst 34263 9871 127 34266 34310
subst 34262 128 17 33850 34311
mp 34259 34260 34312
intro 34313
mp 19101 3292 34314
intro 34315
gen 34316
mp 131 3292 34317
intro 34318
dne 34319
mp 17402 3292 34320
intro 34321
gen 34322
mp 131 3292 34323
intro 34324
dne 34325
intro 34326
intro 34327
gen 34328
gen 34329
gen 34330
mp 141 34258 34331
intro 34332
spec 121 0 3292
= 8312 1
subst 34335 5 1 3292 8316
mp 18106 34334 34336
intro 34337
intro 34338
gen 34339
gen 34340
mp 126 34333 34341
intro 34342
= 3327 208
spec 115 51 3292
subst 2094 208 257 4571 33619
subst 4554 257 208 34346 4551
mp 34344 34345 34347
intro 34348
gen 34349
mp 118 34343 34350
intro 34351
spec 110 1 3292
mp 3 34353 10624
intro 34354
gen 34355
mp 113 34352 34356
intro 34357
= 4555 1
spec 105 0 3292
mp 34359 34360 4561
intro 34361
gen 34362
mp 108 34358 34363
intro 34364
= 3334 0
spec 100 0 3292
mul0 1
law 34368
mp 34366 34367 34369
intro 34370
gen 34371
mp 103 34365 34372
intro 34373
spec 95 1 3292
mp 56 34375 17157
intro 34376
gen 34377
mp 98 34374 34378
intro 34379
spec 90 51 3292
mp 53 34381 4349
intro 34382
gen 34383
mp 93 34380 34384
intro 34385
* 69 208
* 17 236
= 34387 34388
imp 84 34389
all 34390
* 59 0
* 5 3334
= 34392 34393
ind 84
* 69 0
= 34396 1
= 10585 70
= 1 10584
refl 3334
law 34400
subst 34399 3334 0 34369 34401
subst 34398 0 3334 34402 10590
subst 3441 10584 34393 34403 10591
mul0 59
law 34405
subst 34397 0 34393 34404 34406
mp 34394 34395 34407
* 474 6
= 34409 1
+ 82 69
* 474 5
+ 34412 474
= 34413 1
+ 83 69
+ 31566 474
= 34416 1
+ 59 5
* 17 34418
+ 69 17
* 127 34420
= 34421 379
= 1 33257
mulS 5 1
law 34424
refl 236
law 34426
subst 34423 236 34418 34425 34427
refl 34419
law 34429
subst 34422 34418 236 34428 34430
= 1 34421
* 127 980
+ 31566 379
= 34433 34434
spec 29434 59 29435
spec 34435 5 34436
subst 34432 34419 34415 34437 34430
subst 34417 34419 34388 34431 34438
= 34413 30777
refl 34411
law 34441
subst 34440 82 83 3292 34442
subst 34414 34415 34388 34439 34443
mulS 69 1
law 34445
subst 34410 34411 34388 34444 34446
intro 34447
gen 34448
mp 34391 34408 34449
gen 34450
gen 34451
mp 87 34386 34452
intro 34453
* 1269 5
= 34455 1
* 1 18
* 5 1269
= 34458 1
+ 6574 64
+ 8987 5966
= 34461 1
+ 70 64
+ 163 5966
= 34464 23337
spec 66 1 3292
spec 65 5 34466
refl 34463
law 34468
subst 34465 64 59 34467 34469
= 34461 9064
spec 65 17 34466
refl 34460
law 34473
subst 34471 6574 70 34472 34474
subst 34462 34463 77 34470 34475
* 5 128
+ 8987 59
= 34477 34478
spec 73 17 10828
spec 34479 5 34480
subst 34459 34460 77 34476 34481
* 1269 1
* 1 1269
= 34483 34484
spec 66 18 3292
spec 34485 1 34486
subst 34456 34457 77 34482 34487
gen 34488
gen 34489
gen 34490
mp 81 34454 34491
intro 34492
* 17 13815
+ 69 235
= 34494 34495
imp 72 34496
all 34497
* 5 4555
+ 59 10584
= 34499 34500
ind 72
* 17 4557
= 34503 1
+ 59 0
+ 69 0
= 34506 980
refl 34505
law 34508
subst 34507 0 10584 10591 34509
= 1 34506
add0 59
law 34512
subst 34511 34505 59 34513 34509
subst 17226 34505 34500 34510 34514
= 34503 70
refl 34499
law 34517
subst 34516 4555 1 4561 34518
subst 34504 59 34500 34515 34519
mp 34501 34502 34520
* 127 13816
= 34522 1
* 17 9
* 127 13803
= 34525 1
+ 68 17
* 127 18
+ 34528 127
= 34529 1
+ 71 17
+ 474 163
+ 34532 127
= 34533 1
+ 70 17
+ 69 34535
+ 163 127
+ 474 34537
= 34538 1001
mulS 17 1
law 34540
subst 33178 235 34535 34541 33180
refl 34536
law 34543
subst 34539 34535 235 34542 34544
+ 34532 1
+ 474 23337
= 34546 34547
+ 23649 1
+ 1177 8
= 34549 34550
all 34551
spec 23 69 3292
spec 34552 70 34553
spec 34548 17 34554
subst 34534 34536 34495 34545 34555
= 34529 8285
refl 34527
law 34558
subst 34557 68 71 3292 34559
subst 34530 34531 34495 34556 34560
mulS 17 8
law 34562
subst 34526 34527 34495 34561 34563
= 34522 379
refl 34494
law 34566
subst 34565 13815 9 33456 34567
subst 34523 34524 34495 34564 34568
intro 34569
gen 34570
mp 34498 34521 34571
gen 34572
gen 34573
mp 75 34493 34574
intro 34575
= 236 9055
imp 65 34577
all 34578
= 3334 48
ind 65
= 10584 1
subst 34582 0 48 8951 34369
mp 34580 34581 34583
= 33257 1
= 34420 1
spec 62 1 3292
spec 61 5 34587
subst 9058 9055 9057 34588 9075
= 34420 42
refl 34418
law 34591
subst 34590 59 64 3292 34592
subst 34586 9057 9055 34589 34593
subst 34585 34418 9055 34594 34425
intro 34595
gen 34596
mp 34579 34584 34597
gen 34598
mp 67 34576 34599
intro 34600
* 6 208
+ 236 208
= 34602 34603
imp 61 34604
all 34605
+ 3334 0
= 32404 34607
ind 61
= 32408 1
= 1 21538
add0 3334
law 34612
refl 34607
law 34614
subst 34611 34607 3334 34613 34615
subst 3441 3334 34607 34616 34402
subst 34610 0 34607 34617 32412
mp 34608 34609 34618
* 183 6
= 34620 1
+ 23804 183
= 34622 1
+ 60 6
+ 69 5
+ 34625 183
= 34626 1
+ 60 5
s 34628
+ 34625 17
s 34630
= 34631 1
+ 34418 1
s 34633
+ 34420 5
s 34635
= 34636 1
+ 34418 208
+ 34420 6
= 34639 10945
refl 34638
law 34641
subst 34640 34418 236 34428 34642
= 1 34639
addS 34418 1
law 34645
subst 34644 34638 34634 34646 34642
subst 34637 34638 34603 34643 34647
= 34631 208
+ 34625 1
+ 980 5
= 34650 34651
+ 563 1
+ 1001 5
= 34653 34654
all 34655
spec 29 59 3292
spec 34656 1 34657
spec 34652 5 34658
refl 34629
law 34660
subst 34649 34628 34633 34659 34661
subst 34632 34634 34603 34648 34662
addS 60 5
law 34664
subst 34627 34629 34603 34663 34665
= 34622 33645
subst 34667 58 60 3292 32525
subst 34623 34624 34603 34666 34668
mulS 6 1
law 34670
subst 34621 32523 34603 34669 34671
intro 34672
gen 34673
mp 34606 34619 34674
gen 34675
mp 63 34601 34676
intro 34677
* 51 208
= 34679 208
imp 56 34680
all 34681
= 33022 0
ind 56
mp 34683 34684 33100
* 51 6
= 34686 1
+ 55 51
+ 258 51
= 34689 1
+ 55 0
s 34691
+ 258 0
s 34693
= 34694 1
subst 17156 55 1 3292 17159
= 34694 208
add0 55
law 34698
refl 34692
law 34700
subst 34697 34691 55 34699 34701
subst 34695 17149 208 34696 34702
addS 55 0
law 34704
subst 34690 34692 208 34703 34705
mulS 51 1
law 34707
subst 34687 34688 208 34706 34708
intro 34709
gen 34710
mp 34682 34685 34711
mp 57 34678 34712
intro 34713
= 4296 1
+ 3334 1
+ 10584 5
= 34717 1
= 34717 13
refl 34716
law 34720
subst 34719 3334 0 34369 34721
subst 34718 2 1 10624 34722
mulS 1 0
law 34724
subst 34715 34716 1 34723 34725
gen 34726
mp 54 34714 34727
intro 34728
* 0 208
= 34730 0
imp 49 34731
all 34732
= 1587 0
ind 49
mp 34734 34735 20170
* 0 6
= 34737 1
+ 48 0
+ 1344 0
= 34740 1
add0 48
law 34742
subst 34741 48 0 3292 34743
mulS 0 1
law 34745
subst 34738 34739 0 34744 34746
intro 34747
gen 34748
mp 34733 34736 34749
mp 50 34729 34750
intro 34751
= 128 25
imp 34753 16281
= 143 8
imp 34755 21639
all 34756
spec 40 17 3292
spec 34757 5 34758
spec 34754 1 34759
spec 14 5 4550
subst 8268 13 8 34761 3292
subst 22920 42 8 34762 22354
mp 36 34760 34763
intro 34764
gen 34765
gen 34766
gen 34767
mp 47 34752 34768
intro 34769
+ 17 208
= 34771 13815
imp 34772 37
imp 38 34773
all 34774
= 4557 4555
imp 34776 119
ind 38
subst 34335 4555 1 4561 3292
subst 1193 4557 1 34779 9467
intro 34780
mp 34777 34778 34781
= 33674 9
inj 25 8
law 34784
+ 127 6
= 34786 1
subst 34787 13815 9 33456 3292
= 1 34786
addS 17 1
law 34790
refl 34771
law 34792
subst 34789 34771 33674 34791 34793
subst 33677 34771 9 34788 34794
mp 34783 34785 34795
mp 36 3292 34796
intro 34797
intro 34798
gen 34799
mp 34775 34782 34800
gen 34801
gen 34802
mp 41 34770 34803
intro 34804
+ 127 18
= 34806 1
+ 1269 5
= 34808 1
= 1286 29296
spec 20701 17 20702
spec 34810 1 34811
= 34808 13
refl 19
law 34814
subst 34813 18 8488 22760 34815
subst 34809 12916 31 34812 34816
= 1 34808
+ 1269 1
= 34819 29295
spec 9874 5 9875
spec 34820 1 34821
subst 34818 19 20 34822 34815
subst 34807 19 31 34817 34823
gen 34824
gen 34825
gen 34826
mp 35 34805 34827
intro 34828
+ 17 13
+ 150 17
= 1 34831
spec 9874 1 9875
spec 20700 5 34833
refl 26
law 34835
subst 34832 26 34830 34834 34836
= 34806 128
refl 20
law 34839
subst 34838 8 13 10915 34840
subst 34807 34830 26 34837 34841
subst 34809 20 26 34842 34822
gen 34843
gen 34844
gen 34845
mp 30 34829 34846
intro 34847
+ 18 208
+ 17 13815
= 34849 34850
imp 21 34851
all 34852
+ 8 0
+ 5 4555
= 34854 34855
ind 21
+ 18 0
= 34858 1
= 1 4557
refl 4555
law 34861
subst 34860 4555 1 4561 34862
subst 13582 1 4555 34863 10627
add0 8
law 34865
subst 34859 8 34855 34864 34866
mp 34856 34857 34867
+ 1269 6
= 34869 1
s 19
s 34808
= 34872 1
s 20
s 34806
= 34875 1
+ 17 9
+ 127 13803
= 34878 128
refl 34877
law 34880
subst 34879 9 13815 33457 34881
= 1 34878
addS 17 8
law 34884
subst 34883 34877 34874 34885 34881
subst 34876 34877 34850 34882 34886
= 34872 208
refl 34871
law 34889
subst 34888 19 20 3292 34890
subst 34873 34874 34850 34887 34891
addS 18 1
law 34893
subst 34870 34871 34850 34892 34894
intro 34895
gen 34896
mp 34853 34868 34897
gen 34898
gen 34899
mp 24 34848 34900
intro 34901
= 13815 12893
imp 14 34903
all 34904
= 4555 2
ind 14
= 1 24134
refl 2
law 34909
subst 34908 2 1 10624 34910
subst 18106 1 2 34911 4561
mp 34906 34907 34912
spec 11 1 3292
spec 10 5 34914
subst 12895 12893 12837 34915 12901
subst 13825 8 13 3292 13827
subst 13814 12837 12893 34916 34917
subst 13818 9 12893 34918 33456
intro 34919
gen 34920
mp 34905 34913 34921
gen 34922
mp 16 34902 34923
intro 34924
+ 6 208
s 13815
= 34926 34927
imp 10 34928
all 34929
+ 208 0
= 34931 4556
ind 10
+ 6 0
= 34934 1
subst 33597 1 4555 34863 33619
add0 208
law 34937
subst 34935 208 4556 34936 34938
mp 34932 34933 34939
+ 183 6
= 34941 1
s 7
s 30958
= 34944 1
s 9
s 13803
= 34947 208
refl 34946
law 34949
subst 34948 9 13815 33457 34950
= 34944 208
refl 34943
law 34953
subst 34952 7 9 3292 34954
subst 34945 34946 34927 34951 34955
addS 6 1
law 34957
subst 34942 34943 34927 34956 34958
intro 34959
gen 34960
mp 34930 34940 34961
gen 34962
mp 12 34925 34963
intro 34964
+ 0 208
= 34966 208
imp 3 34967
all 34968
= 4049 0
ind 3
mp 34970 34971 4054
+ 0 6
= 34973 1
s 2
s 24134
= 34976 208
refl 34975
law 34978
subst 34977 2 1 3292 34979
addS 0 1
law 34981
subst 34974 34975 208 34980 34982
intro 34983
gen 34984
mp 34969 34972 34985
mp 4 34965 34986"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 11
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 7
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 11 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 7 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False))) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))))) :=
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
