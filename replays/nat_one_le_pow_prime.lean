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
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n6
+ 49 1
* 5 50
s 51
+ 52 3
s 23
* 54 32
s 55
= 53 56
imp 57 9
all 58
imp 59 9
* 3 56
+ 61 51
= 39 62
imp 63 9
all 64
imp 65 9
imp 66 9
imp 60 67
imp 68 9
imp 48 69
imp 29 70
all 71
all 72
s 32
+ 74 3
v n5
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 32
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 73 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 1 3
= 105 5
imp 106 9
all 107
imp 108 9
imp 104 109
all 110
all 111
all 112"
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
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 7 17
imp 195 80
all 196
imp 197 80
imp 174 198
all 199
all 200
s 118
+ 202 1
v n5
s 204
= 203 205
imp 206 80
all 207
imp 208 80
* 202 5
+ 210 103
= 211 204
* 202 1
+ 213 17
= 214 204
imp 215 178
imp 212 216
imp 209 217
all 218
all 219
all 220
all 221
all 222
all 223
s 103
= 151 225
imp 226 80
all 227
imp 228 80
* 225 1
+ 230 17
= 231 118
imp 232 80
all 233
imp 234 80
imp 235 80
imp 229 236
imp 237 80
= 7 225
imp 239 80
all 240
imp 241 80
+ 230 5
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 242 248
imp 249 80
imp 250 95
imp 238 251
all 252
all 253
all 254
all 255
* 150 103
s 257
= 7 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 5
= 118 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
* 258 1
+ 272 5
= 273 118
imp 274 80
all 275
imp 276 80
imp 277 80
imp 262 278
imp 279 80
imp 271 280
all 281
all 282
all 283
all 284
* 225 118
s 286
= 151 287
imp 288 80
all 289
imp 290 80
* 1 287
+ 292 17
= 204 293
imp 294 80
all 295
imp 296 80
imp 297 80
imp 291 298
imp 299 80
= 7 287
imp 301 80
all 302
imp 303 80
+ 292 5
= 204 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 304 310
imp 311 80
imp 312 95
imp 300 313
all 314
all 315
all 316
all 317
all 318
s 51
+ 320 1
* 51 5
s 322
= 321 323
imp 324 80
all 325
imp 326 80
* 1 323
+ 328 51
= 17 329
imp 330 80
all 331
imp 332 80
imp 333 80
imp 327 334
imp 335 80
= 151 0
imp 337 80
all 338
imp 339 80
v n6
* 5 341
s 342
+ 343 1
s 150
* 345 103
s 346
= 344 347
imp 348 80
all 349
imp 350 80
* 1 347
+ 352 342
= 118 353
imp 354 80
all 355
imp 356 80
imp 357 80
imp 351 358
imp 359 80
imp 271 360
imp 340 361
all 362
all 363
+ 225 1
= 365 323
imp 366 80
all 367
imp 368 80
+ 328 103
= 17 370
imp 371 80
all 372
imp 373 80
imp 374 80
imp 369 375
imp 376 80
imp 377 80
imp 364 378
imp 379 80
imp 380 80
imp 336 381
imp 382 80
imp 383 80
all 384
imp 385 80
imp 386 80
all 387
imp 388 80
= 1 51
imp 389 390
all 391
all 392
+ 51 1
= 394 6
imp 395 80
all 396
imp 397 80
all 398
= 243 17
imp 400 80
all 401
imp 402 80
imp 403 80
imp 242 404
imp 405 80
imp 406 80
all 407
imp 408 80
all 409
all 410
imp 280 271
all 412
all 413
all 414
all 415
imp 271 80
all 417
imp 418 80
all 419
all 420
all 421
s 341
= 151 423
imp 424 80
all 425
imp 426 80
v n7
* 5 428
s 429
+ 430 1
= 431 347
imp 432 80
all 433
imp 434 80
+ 352 429
= 118 436
imp 437 80
all 438
imp 439 80
imp 440 80
imp 435 441
imp 442 80
imp 271 443
imp 427 444
all 445
all 446
s 202
* 448 5
s 449
= 365 450
imp 451 80
all 452
imp 453 80
* 1 450
+ 455 103
= 17 456
imp 457 80
all 458
imp 459 80
imp 460 80
imp 454 461
imp 462 80
imp 463 80
imp 447 464
imp 465 80
imp 466 80
imp 336 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 472 80
all 473
imp 474 80
= 151 428
imp 476 80
all 477
imp 478 80
v n8
* 5 480
s 481
+ 482 1
= 483 347
imp 484 80
all 485
imp 486 80
+ 352 481
= 118 488
imp 489 80
all 490
imp 491 80
imp 492 80
imp 487 493
imp 494 80
imp 271 495
imp 479 496
all 497
all 498
* 205 5
s 500
= 365 501
imp 502 80
all 503
imp 504 80
* 1 501
+ 506 103
= 17 507
imp 508 80
all 509
imp 510 80
imp 511 80
imp 505 512
imp 513 80
imp 514 80
imp 499 515
imp 516 80
imp 517 80
imp 336 518
imp 519 80
imp 520 80
all 521
imp 522 80
imp 523 80
all 524
imp 525 80
* 1 103
= 5 527
imp 528 80
imp 526 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 475 534
all 535
all 536
all 537
= 394 17
imp 539 80
all 540
imp 541 80
= 394 5
imp 543 80
all 544
imp 545 80
= 394 66
imp 547 80
all 548
imp 549 80
imp 546 550
imp 542 551
all 552
all 553
= 151 341
imp 555 80
all 556
imp 557 80
imp 558 444
all 559
all 560
s 210
= 365 562
imp 563 80
all 564
imp 565 80
* 1 562
+ 567 103
= 17 568
imp 569 80
all 570
imp 571 80
imp 572 80
imp 566 573
imp 574 80
imp 575 80
imp 561 576
imp 577 80
imp 578 80
imp 336 579
imp 580 80
imp 581 80
all 582
imp 583 80
imp 584 80
all 585
imp 586 80
imp 587 546
all 588
all 589
imp 546 590
all 591
+ 341 51
* 5 593
s 594
+ 595 1
= 596 347
imp 597 80
all 598
imp 599 80
+ 352 594
= 118 601
imp 602 80
all 603
imp 604 80
imp 605 80
imp 600 606
imp 607 80
imp 271 608
imp 479 609
all 610
all 611
imp 612 515
imp 613 80
imp 614 80
imp 336 615
imp 616 80
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
= 151 480
imp 624 80
all 625
imp 626 80
+ 428 51
* 5 628
s 629
+ 630 1
= 631 347
imp 632 80
all 633
imp 634 80
+ 352 629
= 118 636
imp 637 80
all 638
imp 639 80
imp 640 80
imp 635 641
imp 642 80
imp 271 643
imp 627 644
all 645
all 646
* 423 5
s 648
= 365 649
imp 650 80
all 651
imp 652 80
* 1 649
+ 654 103
= 17 655
imp 656 80
all 657
imp 658 80
imp 659 80
imp 653 660
imp 661 80
imp 662 80
imp 647 663
imp 664 80
imp 665 80
imp 336 666
imp 667 80
imp 668 80
all 669
imp 670 80
imp 671 80
all 672
imp 673 80
imp 674 546
+ 480 51
* 5 676
s 677
+ 678 1
= 679 347
imp 680 80
all 681
imp 682 80
+ 352 677
= 118 684
imp 685 80
all 686
imp 687 80
imp 688 80
imp 683 689
imp 690 80
imp 271 691
imp 558 692
all 693
all 694
imp 695 576
imp 696 80
imp 697 80
imp 336 698
imp 699 80
imp 700 80
all 701
imp 702 80
imp 703 80
all 704
imp 705 80
imp 706 546
all 707
+ 17 51
= 394 709
imp 710 80
all 711
imp 712 80
+ 5 51
hyp
spec 591 714 715
= 150 1
+ 51 5
= 1 709
= 25 42
spec 15 5 715
spec 720 51 721
refl 714
law 723
subst 719 714 718 722 724
= 709 1
+ 5 0
s 727
+ 17 0
s 729
= 730 167
add0 5
law 732
refl 728
law 734
subst 731 727 5 733 735
addS 5 0
law 737
subst 726 728 6 736 738
subst 719 714 6 739 724
subst 717 714 718 722 740
subst 717 718 714 725 741
spec 398 5 715
subst 546 6 714 742 743
mp 713 716 744
spec 708 17 745
spec 675 1 746
mp 623 747 715
intro 748
gen 749
gen 750
gen 751
intro 752
imp 475 546
all 754
imp 589 755
all 756
imp 389 546
all 758
ind 589
= 1 5
imp 340 444
all 762
all 763
imp 764 378
imp 765 80
imp 766 80
imp 336 767
imp 768 80
imp 769 80
all 770
imp 771 80
imp 772 80
all 773
imp 774 80
imp 775 390
spec 392 5 715
spec 776 1 777
mp 389 778 715
refl 1
law 780
subst 761 1 51 779 781
spec 83 51 715
subst 546 51 1 782 783
intro 784
gen 785
mp 759 760 786
s 428
= 151 788
imp 789 80
all 790
imp 791 80
imp 792 496
all 793
all 794
s 205
* 796 5
s 797
= 365 798
imp 799 80
all 800
imp 801 80
* 1 798
+ 803 103
= 17 804
imp 805 80
all 806
imp 807 80
imp 808 80
imp 802 809
imp 810 80
imp 811 80
imp 795 812
imp 813 80
imp 814 80
imp 336 815
imp 816 80
imp 817 80
all 818
imp 819 80
imp 820 80
all 821
imp 822 80
v n9
* 5 824
s 825
+ 826 1
= 827 347
imp 828 80
all 829
imp 830 80
+ 352 825
= 118 832
imp 833 80
all 834
imp 835 80
imp 836 80
imp 831 837
imp 838 80
imp 271 839
imp 627 840
all 841
all 842
imp 843 663
imp 844 80
imp 845 80
imp 336 846
imp 847 80
imp 848 80
all 849
imp 850 80
imp 851 80
all 852
imp 853 80
* 1 118
= 5 855
imp 856 80
imp 854 857
imp 858 80
imp 859 80
all 860
imp 861 80
imp 823 862
imp 427 840
all 864
all 865
imp 866 464
imp 867 80
imp 868 80
imp 336 869
imp 870 80
imp 871 80
all 872
imp 873 80
imp 874 80
all 875
imp 876 80
v n10
* 5 878
s 879
+ 880 1
= 881 347
imp 882 80
all 883
imp 884 80
+ 352 879
= 118 886
imp 887 80
all 888
imp 889 80
imp 890 80
imp 885 891
imp 892 80
imp 271 893
imp 479 894
all 895
all 896
imp 897 515
imp 898 80
imp 899 80
imp 336 900
imp 901 80
imp 902 80
all 903
imp 904 80
imp 905 80
all 906
imp 907 80
* 1 204
= 5 909
imp 910 80
imp 908 911
imp 912 80
imp 913 80
all 914
imp 915 80
imp 877 916
all 917
spec 537 17 715
spec 918 5 919
spec 863 1 920
mp 475 921 715
= 1 17
mp 528 715 715
intro 924
intro 925
mp 530 715 926
intro 927
dne 928
refl 5
law 930
subst 923 5 527 929 931
= 394 118
imp 933 80
all 934
imp 935 80
spec 553 1 715
spec 552 103 937
imp 854 546
spec 939 1 715
mp 526 715 715
intro 941
intro 942
mp 530 715 943
intro 944
dne 945
mp 526 940 946
mp 546 938 947
mp 936 948 715
subst 546 527 5 932 949
mp 542 715 950
intro 951
gen 952
mp 533 922 953
intro 954
dne 955
intro 956
gen 957
intro 958
gen 959
mp 757 787 960
intro 961
gen 962
mp 592 753 963
intro 964
* 51 51
+ 966 1
= 967 66
imp 968 80
all 969
imp 970 80
= 394 966
imp 972 80
all 973
imp 974 80
= 967 5
imp 976 80
all 977
imp 978 80
imp 979 546
imp 975 980
imp 99 546
imp 542 982
all 983
spec 116 51 715
spec 984 966 985
spec 981 56 986
= 51 966
= 51 1
imp 989 546
spec 101 51 715
spec 990 966 991
= 1 966
spec 53 51 715
refl 966
law 995
subst 993 966 51 994 996
mp 988 992 997
mp 975 987 998
= 394 103
imp 1000 80
all 1001
imp 1002 80
= 967 139
imp 1004 80
all 1005
imp 1006 80
imp 546 1007
imp 1003 1008
* 51 17
+ 1010 1
* 118 5
= 1011 1012
imp 1013 80
all 1014
imp 1015 80
imp 99 1016
imp 936 1017
all 1018
= 1011 139
imp 1020 80
all 1021
imp 1022 80
imp 99 1023
imp 1003 1024
all 1025
all 1026
spec 148 51 715
spec 1027 5 1028
spec 1019 51 1029
spec 1009 1 1030
mp 542 1031 715
mp 546 1032 715
mp 971 999 1033
intro 1034
intro 1035
gen 1036
gen 1037
mp 554 965 1038
intro 1039
= 17 855
imp 1041 80
imp 854 1042
imp 1043 80
imp 1044 80
all 1045
imp 1046 80
= 151 824
imp 1048 80
all 1049
imp 1050 80
imp 1051 894
all 1052
all 1053
* 788 5
s 1055
= 365 1056
imp 1057 80
all 1058
imp 1059 80
* 1 1056
+ 1061 103
= 17 1062
imp 1063 80
all 1064
imp 1065 80
imp 1066 80
imp 1060 1067
imp 1068 80
imp 1069 80
imp 1054 1070
imp 1071 80
imp 1072 80
imp 336 1073
imp 1074 80
imp 1075 80
all 1076
imp 1077 80
imp 1078 80
all 1079
imp 1080 80
= 103 909
imp 1082 80
imp 1081 1083
imp 1084 80
imp 1085 80
all 1086
imp 1087 80
* 205 17
s 1089
= 7 1090
imp 1091 80
all 1092
imp 1093 80
* 1 1090
+ 1095 5
= 103 1096
imp 1097 80
all 1098
imp 1099 80
imp 1100 80
imp 1094 1101
imp 1102 80
imp 1103 80
all 1104
= 204 264
imp 1106 80
all 1107
imp 1108 80
imp 1109 80
imp 262 1110
imp 1111 80
imp 1112 80
all 1113
imp 1114 80
all 1115
spec 421 5 715
spec 1116 1 1117
spec 419 103 1118
= 151 878
imp 1120 80
all 1121
imp 1122 80
v n11
* 5 1124
s 1125
+ 1126 1
= 1127 347
imp 1128 80
all 1129
imp 1130 80
+ 352 1125
= 118 1132
imp 1133 80
all 1134
imp 1135 80
imp 1136 80
imp 1131 1137
imp 1138 80
imp 271 1139
imp 1123 1140
all 1141
all 1142
s 480
* 1144 5
s 1145
= 365 1146
imp 1147 80
all 1148
imp 1149 80
* 1 1146
+ 1151 103
= 17 1152
imp 1153 80
all 1154
imp 1155 80
imp 1156 80
imp 1150 1157
imp 1158 80
imp 1159 80
imp 1143 1160
imp 1161 80
imp 1162 80
imp 336 1163
imp 1164 80
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
all 1169
imp 1170 80
* 1 341
= 118 1172
imp 1173 80
imp 1171 1174
imp 1175 80
imp 1176 80
all 1177
imp 1178 80
spec 1177 1 715
= 118 329
imp 1181 80
all 1182
imp 1183 80
imp 1184 80
imp 327 1185
imp 1186 80
= 341 264
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
imp 262 1192
imp 1193 80
= 341 832
imp 1195 80
all 1196
imp 1197 80
imp 1198 80
imp 831 1199
imp 1200 80
imp 1194 1201
imp 627 1202
all 1203
all 1204
= 151 649
imp 1206 80
all 1207
imp 1208 80
+ 654 17
= 118 1210
imp 1211 80
all 1212
imp 1213 80
imp 1214 80
imp 1209 1215
imp 1216 80
imp 1217 80
imp 1205 1218
imp 1219 80
imp 1220 80
imp 1187 1221
imp 1222 80
imp 1223 80
all 1224
imp 1225 80
spec 1079 17 715
s 1010
= 321 1228
imp 1229 80
all 1230
imp 1231 80
* 1 1228
+ 1233 51
= 103 1234
imp 1235 80
all 1236
imp 1237 80
imp 1238 80
imp 1232 1239
imp 1240 80
* 150 118
s 1242
= 7 1243
imp 1244 80
all 1245
imp 1246 80
* 1 1243
+ 1248 5
= 204 1249
imp 1250 80
all 1251
imp 1252 80
imp 1253 80
imp 1247 1254
imp 1255 80
* 345 118
s 1257
= 483 1258
imp 1259 80
all 1260
imp 1261 80
* 1 1258
+ 1263 481
= 204 1264
imp 1265 80
all 1266
imp 1267 80
imp 1268 80
imp 1262 1269
imp 1270 80
imp 1256 1271
imp 479 1272
all 1273
all 1274
imp 1275 1104
imp 1276 80
imp 1277 80
imp 1241 1278
imp 1279 80
spec 1224 5 715
mp 1241 715 715
= 365 1144
imp 1283 80
all 1284
imp 1285 80
* 225 204
s 1287
= 7 1288
imp 1289 80
all 1290
imp 1291 80
* 1 1288
+ 1293 5
= 341 1294
imp 1295 80
all 1296
imp 1297 80
imp 1298 80
imp 1292 1299
imp 1300 80
s 225
* 1302 204
s 1303
= 827 1304
imp 1305 80
all 1306
imp 1307 80
* 1 1304
+ 1309 825
= 341 1310
imp 1311 80
all 1312
imp 1313 80
imp 1314 80
imp 1308 1315
imp 1316 80
imp 1301 1317
imp 1286 1318
s 824
= 151 1320
imp 1321 80
all 1322
imp 1323 80
* 150 341
s 1325
= 7 1326
imp 1327 80
all 1328
imp 1329 80
* 1 1326
+ 1331 5
= 428 1332
imp 1333 80
all 1334
imp 1335 80
imp 1336 80
imp 1330 1337
imp 1338 80
* 345 341
s 1340
= 881 1341
imp 1342 80
all 1343
imp 1344 80
* 1 1341
+ 1346 879
= 428 1347
imp 1348 80
all 1349
imp 1350 80
imp 1351 80
imp 1345 1352
imp 1353 80
imp 1339 1354
imp 1324 1355
all 1356
spec 1357 5 715
spec 1319 1 1358
+ 428 1
= 1360 788
imp 1361 80
all 1362
imp 1363 80
= 365 480
imp 1365 80
all 1366
imp 1367 80
+ 480 1
= 1369 5
imp 1370 80
all 1371
imp 1372 80
= 365 5
imp 1374 80
all 1375
imp 1376 80
imp 1373 1377
imp 1368 1378
= 203 17
imp 1380 80
all 1381
imp 1382 80
= 203 5
imp 1384 80
all 1385
imp 1386 80
imp 99 1387
imp 1383 1388
all 1389
spec 116 6 715
spec 1390 341 1391
spec 1379 423 1392
mp 479 1393 715
spec 93 341 715
mp 1364 1394 1395
mp 792 1359 1396
mp 1256 1397 715
intro 1398
intro 1399
gen 1400
gen 1401
mp 1275 715 1402
mp 1103 1403 715
intro 1404
mp 1277 1282 1405
intro 1406
mp 1280 1281 1407
intro 1408
mp 1226 1227 1409
intro 1410
mp 1081 715 1411
* 796 17
s 1413
= 344 1414
imp 1415 80
all 1416
imp 1417 80
* 1 1414
+ 1419 342
= 103 1420
imp 1421 80
all 1422
imp 1423 80
imp 1424 80
imp 1418 1425
imp 1426 80
= 203 1414
imp 1428 80
all 1429
imp 1430 80
+ 1419 118
= 103 1432
imp 1433 80
all 1434
imp 1435 80
imp 1436 80
imp 1431 1437
imp 1438 80
+ 205 1
s 423
* 1441 103
s 1442
= 1440 1443
imp 1444 80
all 1445
imp 1446 80
* 1 1443
+ 1448 204
= 118 1449
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
imp 1447 1454
imp 1455 80
= 7 1443
imp 1457 80
all 1458
imp 1459 80
+ 1448 5
= 118 1461
imp 1462 80
all 1463
imp 1464 80
imp 1465 80
imp 1460 1466
imp 1467 80
= 118 1
imp 1468 1469
imp 1456 1470
s 788
* 1472 118
s 1473
= 151 1474
imp 1475 80
all 1476
imp 1477 80
* 1 1474
+ 1479 17
= 204 1480
imp 1481 80
all 1482
imp 1483 80
imp 1484 80
imp 1478 1485
imp 1486 80
= 7 1474
imp 1488 80
all 1489
imp 1490 80
+ 1479 5
= 204 1492
imp 1493 80
all 1494
imp 1495 80
imp 1496 80
imp 1491 1497
imp 1498 80
imp 1499 95
imp 1487 1500
all 1501
= 151 1288
imp 1503 80
all 1504
imp 1505 80
+ 1293 17
= 341 1507
imp 1508 80
all 1509
imp 1510 80
imp 1511 80
imp 1506 1512
imp 1513 80
imp 1301 95
imp 1514 1515
all 1516
all 1517
= 428 293
imp 1519 80
all 1520
imp 1521 80
imp 1522 80
imp 291 1523
imp 1524 80
= 428 305
imp 1526 80
all 1527
imp 1528 80
imp 1529 80
imp 304 1530
imp 1531 80
imp 1532 95
imp 1525 1533
all 1534
all 1535
all 1536
spec 318 17 715
spec 1537 5 1538
spec 1518 202 1539
spec 1502 103 1540
spec 1471 909 1541
mp 1439 1542 715
= 1440 205
imp 1544 80
all 1545
imp 1546 80
+ 423 1
= 1548 423
imp 1549 80
all 1550
imp 1551 80
* 423 103
s 1553
= 7 1554
imp 1555 80
all 1556
imp 1557 80
* 1 1554
+ 1559 5
= 118 1560
imp 1561 80
all 1562
imp 1563 80
imp 1564 80
imp 1558 1565
imp 1566 80
= 431 1443
imp 1568 80
all 1569
imp 1570 80
+ 1448 429
= 118 1572
imp 1573 80
all 1574
imp 1575 80
imp 1576 80
imp 1571 1577
imp 1578 80
imp 1567 1579
imp 1552 1580
imp 792 1272
all 1582
spec 1583 118 715
spec 1581 1 1584
spec 83 202 715
mp 1547 1585 1586
mp 1103 1587 715
mp 1427 1543 1588
mp 1082 1412 1589
intro 1590
mp 1085 1180 1591
intro 1592
mp 1179 715 1593
intro 1594
gen 1595
mp 1105 1119 1596
intro 1597
dne 1598
intro 1599
mp 463 715 715
intro 1601
intro 1602
mp 465 715 1603
intro 1604
dne 1605
mp 463 1600 1606
intro 1607
mp 447 715 715
intro 1609
intro 1610
mp 465 715 1611
intro 1612
dne 1613
mp 447 1608 1614
intro 1615
mp 466 715 715
intro 1617
intro 1618
mp 468 715 1619
intro 1620
dne 1621
mp 466 1616 1622
intro 1623
mp 336 715 715
intro 1625
intro 1626
mp 468 715 1627
intro 1628
dne 1629
mp 336 1624 1630
intro 1631
mp 469 1632 715
mp 1088 715 1633
intro 1634
gen 1635
mp 471 715 1636
intro 1637
dne 1638
mp 1047 715 1639
intro 1640
gen 1641
mp 474 715 1642
intro 1643
dne 1644
intro 1645
gen 1646
gen 1647
gen 1648
mp 538 1040 1649
intro 1650
imp 280 80
all 1652
* 287 1
+ 1654 5
= 1655 17
imp 1656 80
all 1657
imp 1658 80
imp 1659 80
imp 304 1660
imp 1661 80
imp 1662 80
all 1663
imp 1664 80
* 167 5
spec 410 1666 715
spec 1665 17 1667
imp 312 80
all 1669
imp 1670 80
spec 1669 1 715
= 1655 204
imp 1673 80
all 1674
imp 1675 80
imp 1676 80
imp 304 1677
imp 1678 80
imp 1679 312
* 150 204
s 1681
= 7 1682
imp 1683 80
all 1684
imp 1685 80
* 1682 1
+ 1687 5
= 1688 341
imp 1689 80
all 1690
imp 1691 80
imp 1692 80
imp 1686 1693
imp 1694 80
* 1 1682
+ 1696 5
= 341 1697
imp 1698 80
all 1699
imp 1700 80
imp 1701 80
imp 1686 1702
imp 1703 80
imp 1695 1704
all 1705
= 273 428
imp 1707 80
all 1708
imp 1709 80
imp 1710 80
imp 262 1711
imp 1712 80
= 428 264
imp 1714 80
all 1715
imp 1716 80
imp 1717 80
imp 262 1718
imp 1719 80
imp 1713 1720
all 1721
all 1722
spec 415 103 715
spec 1723 17 1724
spec 1706 5 1725
spec 1680 1 1726
mp 280 1727 715
mp 271 1672 1728
intro 1729
mp 1671 715 1730
intro 1731
gen 1732
mp 1653 1668 1733
intro 1734
dne 1735
gen 1736
gen 1737
gen 1738
mp 422 1651 1739
intro 1740
mp 262 715 715
intro 1742
intro 1743
mp 279 715 1744
intro 1745
dne 1746
mp 262 715 1747
mp 277 715 715
intro 1749
intro 1750
mp 279 715 1751
intro 1752
dne 1753
spec 295 1 715
= 204 1
* 287 5
+ 1757 17
= 1758 42
= 1654 292
spec 63 258 715
spec 1760 1 1761
refl 273
law 1763
subst 1759 272 263 1762 1764
= 1 1758
subst 1766 273 118 715 1764
subst 1756 273 264 1765 1767
mp 265 1755 1768
intro 1769
mp 297 715 1770
intro 1771
gen 1772
mp 276 1754 1773
intro 1774
dne 1775
mp 268 1748 1776
intro 1777
intro 1778
gen 1779
gen 1780
gen 1781
gen 1782
mp 416 1741 1783
intro 1784
= 243 150
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
imp 242 1790
imp 1791 80
imp 1792 80
all 1793
imp 1794 80
imp 409 1795
all 1796
= 7 150
imp 1798 80
all 1799
imp 1800 80
* 150 1
+ 1802 5
= 1803 0
imp 1804 80
all 1805
imp 1806 80
imp 1807 80
imp 1801 1808
imp 1809 80
imp 1810 80
all 1811
imp 1812 80
ind 409
+ 55 0
= 1815 0
imp 1816 80
all 1817
imp 1818 80
imp 1819 80
imp 398 1820
imp 1821 80
spec 1811 0 715
spec 398 1 715
mp 398 715 1824
* 167 0
+ 1826 0
= 1827 0
spec 1817 0 715
* 6 0
+ 1830 0
= 1831 1
mul0 167
law 1833
add0 1826
law 1835
subst 1832 1826 0 1834 1836
mp 1828 1829 1837
intro 1838
mp 1819 1825 1839
intro 1840
mp 1822 1823 1841
intro 1842
mp 1813 1814 1843
= 7 202
imp 1845 80
all 1846
imp 1847 80
+ 213 5
= 1849 225
imp 1850 80
all 1851
imp 1852 80
imp 1853 80
imp 1848 1854
imp 1855 80
imp 1856 80
all 1857
imp 1858 80
mp 403 715 715
intro 1860
intro 1861
mp 405 715 1862
intro 1863
dne 1864
= 7 205
imp 1866 80
all 1867
imp 1868 80
* 205 1
+ 1870 5
= 1871 202
imp 1872 80
all 1873
imp 1874 80
imp 1875 80
imp 1869 1876
imp 1877 80
imp 1878 80
all 1879
imp 1880 80
= 6 225
imp 1882 80
+ 345 1
= 1884 202
imp 1885 80
all 1886
imp 1887 80
+ 213 150
= 1889 225
imp 1890 80
all 1891
imp 1892 80
imp 1893 80
imp 1888 1894
imp 1895 80
spec 1879 6 715
= 151 202
imp 1898 80
all 1899
imp 1900 80
imp 717 80
+ 1302 1
= 1903 5
imp 1904 80
all 1905
imp 1906 80
imp 1902 1907
imp 1377 1908
spec 189 6 715
spec 1909 225 1910
mp 1901 1911 715
mp 1883 1912 715
mp 1888 715 1913
+ 230 6
= 1915 150
spec 1891 1 715
+ 210 150
= 1918 1
s 243
+ 210 17
s 1921
= 1922 167
refl 1920
law 1924
subst 1923 243 17 715 1925
addS 230 5
law 1927
subst 1919 1920 150 1926 1928
mp 1916 1917 1929
intro 1930
mp 1893 1914 1931
intro 1932
mp 1896 1897 1933
intro 1934
mp 1881 715 1935
intro 1936
= 394 202
imp 1938 80
all 1939
imp 1940 80
+ 213 0
= 1942 225
imp 1943 80
all 1944
imp 1945 80
imp 1946 80
imp 1941 1947
imp 1948 80
spec 1879 0 715
spec 398 103 715
mp 1941 715 1951
* 225 167
+ 1953 0
= 1954 150
spec 1944 167 715
* 202 6
+ 1957 0
= 1958 1
+ 230 225
+ 210 202
= 1961 1
+ 61 1
+ 61 150
= 1963 1964
= 1 202
= 1 150
refl 6
law 1968
subst 1967 6 225 715 1969
refl 225
law 1971
subst 1966 225 6 1970 1972
+ 55 6
refl 1974
law 1975
subst 1965 6 225 1973 1976
subst 1962 1915 150 1929 1977
mulS 225 1
law 1979
add0 1953
law 1981
subst 1959 1953 1960 1980 1982
subst 1959 1960 150 1978 1983
mp 1955 1956 1984
intro 1985
mp 1946 1952 1986
intro 1987
mp 1949 1950 1988
intro 1989
mp 1881 715 1990
intro 1991
mp 1883 1937 1992
intro 1993
dne 1994
mp 1881 715 1995
intro 1996
gen 1997
mp 402 1865 1998
intro 1999
dne 2000
intro 2001
mp 242 715 715
intro 2003
intro 2004
mp 405 715 2005
intro 2006
dne 2007
mp 242 2002 2008
mp 1859 715 2009
intro 2010
gen 2011
mp 408 715 2012
intro 2013
dne 2014
intro 2015
gen 2016
mp 1797 1844 2017
gen 2018
mp 411 1785 2019
intro 2020
imp 88 398
spec 157 0 715
spec 2022 1 2023
spec 88 1 715
mp 88 2024 2025
gen 2026
mp 399 2021 2027
intro 2028
= 5 51
= 17 51
= 203 1228
imp 2032 80
all 2033
imp 2034 80
+ 1233 118
= 103 2036
imp 2037 80
all 2038
imp 2039 80
imp 2040 80
imp 2035 2041
imp 2042 80
= 7 1228
imp 2044 80
all 2045
imp 2046 80
+ 1233 5
= 103 2048
imp 2049 80
all 2050
imp 2051 80
imp 2052 80
imp 2047 2053
imp 2054 80
= 103 1
imp 2055 2056
imp 2043 2057
* 51 103
s 2059
= 151 2060
imp 2061 80
all 2062
imp 2063 80
* 1 2060
+ 2065 17
= 118 2066
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
imp 2064 2071
imp 2072 80
= 7 2060
imp 2074 80
all 2075
imp 2076 80
+ 2065 5
= 118 2078
imp 2079 80
all 2080
imp 2081 80
imp 2082 80
imp 2077 2083
imp 2084 80
imp 2085 95
imp 2073 2086
all 2087
= 341 293
imp 2089 80
all 2090
imp 2091 80
imp 2092 80
imp 291 2093
imp 2094 80
= 341 305
imp 2096 80
all 2097
imp 2098 80
imp 2099 80
imp 304 2100
imp 2101 80
imp 2102 95
imp 2095 2103
all 2104
all 2105
all 2106
spec 318 5 715
spec 2107 1 2108
spec 316 0 2109
spec 2088 17 2110
spec 2058 51 2111
mp 377 2112 715
mp 336 2113 715
intro 2114
mp 377 715 715
intro 2116
intro 2117
mp 379 715 2118
intro 2119
dne 2120
mp 377 2115 2121
intro 2122
mp 364 715 715
intro 2124
intro 2125
mp 379 715 2126
intro 2127
dne 2128
mp 364 2123 2129
intro 2130
mp 380 715 715
intro 2132
intro 2133
mp 382 715 2134
intro 2135
dne 2136
mp 380 2131 2137
intro 2138
mp 382 715 1627
intro 2140
dne 2141
mp 336 2139 2142
intro 2143
mp 383 2144 715
mp 2031 715 2145
intro 2146
gen 2147
mp 385 715 2148
intro 2149
dne 2150
mp 2030 715 2151
intro 2152
gen 2153
mp 388 715 2154
intro 2155
dne 2156
intro 2157
gen 2158
gen 2159
mp 393 2029 2160
intro 2161
+ 1654 17
= 2163 204
imp 2164 80
all 2165
imp 2166 80
imp 2167 80
imp 291 2168
imp 2169 80
* 202 204
s 2171
= 365 2172
imp 2173 80
all 2174
imp 2175 80
* 2172 1
+ 2177 103
= 2178 341
imp 2179 80
all 2180
imp 2181 80
imp 2182 80
imp 2176 2183
imp 2184 80
= 7 2172
imp 2186 80
all 2187
imp 2188 80
+ 2177 5
= 2190 341
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
imp 2189 2195
imp 2196 80
= 17 1
imp 2197 2198
imp 2185 2199
* 205 341
s 2201
= 151 2202
imp 2203 80
all 2204
imp 2205 80
* 2202 1
+ 2207 17
= 2208 428
imp 2209 80
all 2210
imp 2211 80
imp 2212 80
imp 2206 2213
imp 2214 80
= 7 2202
imp 2216 80
all 2217
imp 2218 80
+ 2207 5
= 2220 428
imp 2221 80
all 2222
imp 2223 80
imp 2224 80
imp 2219 2225
imp 2226 80
imp 2227 95
imp 2215 2228
all 2229
= 231 480
imp 2231 80
all 2232
imp 2233 80
imp 2234 80
imp 229 2235
imp 2236 80
= 243 480
imp 2238 80
all 2239
imp 2240 80
imp 2241 80
imp 242 2242
imp 2243 80
imp 2244 95
imp 2237 2245
all 2246
all 2247
spec 255 118 715
spec 2248 257 2249
spec 2230 5 2250
spec 2200 1 2251
* 1 2172
+ 2253 5
= 341 2254
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
imp 2189 2259
imp 2260 80
imp 2261 2197
* 1326 1
+ 2263 5
= 2264 428
imp 2265 80
all 2266
imp 2267 80
imp 2268 80
imp 1330 2269
imp 2270 80
imp 1339 2271
all 2272
= 480 264
imp 2274 80
all 2275
imp 2276 80
imp 2277 80
imp 262 2278
imp 2279 80
= 273 480
imp 2281 80
all 2282
imp 2283 80
imp 2284 80
imp 262 2285
imp 2286 80
imp 2280 2287
all 2288
all 2289
spec 284 118 715
spec 2290 103 2291
spec 2273 17 2292
spec 2262 5 2293
mp 300 2294 715
mp 2170 2252 2295
spec 2262 1 2293
mp 312 2297 715
mp 1679 2296 2298
intro 2299
intro 2300
gen 2301
gen 2302
gen 2303
gen 2304
gen 2305
mp 319 2162 2306
intro 2307
mp 270 715 1744
intro 2309
dne 2310
mp 262 715 2311
mp 268 715 715
intro 2313
intro 2314
mp 270 715 2315
intro 2316
dne 2317
spec 2165 1 715
= 1758 1
= 1 204
refl 118
law 2322
subst 2321 118 264 715 2323
subst 2320 264 118 2324 1765
mp 274 2319 2325
intro 2326
mp 2167 715 2327
intro 2328
gen 2329
mp 267 2318 2330
intro 2331
dne 2332
mp 277 2312 2333
intro 2334
intro 2335
gen 2336
gen 2337
gen 2338
gen 2339
mp 285 2308 2340
intro 2341
imp 215 80
all 2343
= 103 17
= 211 1921
+ 1 118
+ 1 103
= 2347 2348
= 118 103
imp 2349 2350
+ 1 204
= 2352 13
= 204 5
imp 2353 2354
all 2355
spec 46 103 715
spec 2356 17 2357
spec 2351 210 2358
+ 1089 118
= 2360 1
= 341 1
+ 1870 103
+ 1089 103
= 2363 2364
= 8 103
imp 2366 80
all 2367
imp 2368 80
imp 2369 2198
imp 112 2370
spec 193 5 715
spec 2371 1 2372
= 365 205
imp 2374 80
all 2375
imp 2376 80
= 203 423
imp 2378 80
all 2379
imp 2380 80
+ 500 103
= 2382 341
+ 1870 118
= 2384 341
imp 2385 178
imp 2383 2386
imp 2381 2387
= 1440 788
imp 2389 80
all 2390
imp 2391 80
+ 648 118
= 2393 428
* 423 1
+ 2395 204
= 2396 428
imp 2397 178
imp 2394 2398
imp 2392 2399
all 2400
= 1548 1144
imp 2402 80
all 2403
imp 2404 80
+ 1055 204
= 2406 480
* 788 1
+ 2408 17
= 2409 480
imp 2410 178
imp 2407 2411
imp 2405 2412
all 2413
all 2414
= 203 1320
imp 2416 80
all 2417
imp 2418 80
+ 1145 103
= 2420 824
* 1144 1
+ 2422 17
= 2423 824
imp 2424 178
imp 2421 2425
imp 2419 2426
all 2427
all 2428
all 2429
= 211 878
= 214 878
imp 2432 178
imp 2431 2433
imp 209 2434
all 2435
all 2436
all 2437
all 2438
spec 223 204 715
spec 2439 118 2440
spec 2430 17 2441
spec 2415 103 2442
spec 2401 1 2443
spec 2388 5 2444
mp 2377 2445 715
mp 215 2446 715
mp 212 2447 715
mp 99 2373 2448
= 1440 423
imp 2450 80
all 2451
imp 2452 80
= 2360 341
= 2363 341
imp 2455 2369
imp 2454 2456
imp 2453 2457
= 1548 788
imp 2459 80
all 2460
imp 2461 80
+ 648 204
= 2463 428
+ 2395 118
= 2465 428
imp 2466 178
imp 2464 2467
imp 2462 2468
all 2469
+ 788 1
= 2471 1144
imp 2472 80
all 2473
imp 2474 80
+ 1055 341
= 2476 480
imp 2477 2411
imp 2475 2478
all 2479
all 2480
spec 2430 103 2441
spec 2481 17 2482
spec 2470 5 2483
spec 2458 1 2484
mp 209 2485 715
mp 212 2486 715
mp 215 2487 715
mp 178 2449 2488
subst 923 5 1 2489 931
subst 761 1 5 2490 781
refl 1921
law 2492
subst 2365 5 1 2491 2493
= 1 2382
refl 214
law 2496
subst 2495 214 204 715 2497
subst 2362 214 1921 2494 2498
subst 2361 204 1921 2499 715
mp 2346 2359 2500
mp 2345 715 2501
intro 2502
gen 2503
mp 2344 715 2504
intro 2505
dne 2506
mp 37 715 2507
intro 2508
gen 2509
mp 234 715 2510
intro 2511
dne 2512
intro 2513
mp 247 715 715
intro 2515
intro 2516
mp 249 715 2517
intro 2518
dne 2519
mp 247 2514 2520
intro 2521
mp 249 715 2005
intro 2523
dne 2524
mp 242 2522 2525
intro 2526
mp 250 2527 715
intro 2528
mp 235 715 715
intro 2530
intro 2531
mp 237 715 2532
intro 2533
dne 2534
mp 235 2529 2535
intro 2536
mp 229 715 715
intro 2538
intro 2539
mp 237 715 2540
intro 2541
dne 2542
mp 229 2537 2543
intro 2544
mp 238 2545 715
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
gen 2551
mp 256 2342 2552
intro 2553
s 2360
+ 2555 1
= 2556 2360
imp 2557 80
all 2558
imp 2559 80
spec 163 211 715
+ 2382 1
= 2562 2360
imp 2563 80
all 2564
imp 2565 80
= 2556 2382
imp 2567 80
all 2568
imp 2569 80
+ 1553 204
s 2571
+ 2572 1
* 423 17
+ 2574 118
= 2573 2575
imp 2576 80
all 2577
imp 2578 80
+ 2575 1
= 2580 5
imp 2581 80
all 2582
imp 2583 80
= 2573 5
imp 2585 80
all 2586
imp 2587 80
imp 2584 2588
imp 2579 2589
* 788 118
+ 2591 341
s 2592
+ 2593 1
= 2594 17
imp 2595 80
all 2596
imp 2597 80
= 2594 5
imp 2599 80
all 2600
imp 2601 80
imp 99 2602
imp 2598 2603
all 2604
s 211
spec 116 2606 715
spec 2605 214 2607
spec 2590 211 2608
+ 1089 205
+ 2610 1
= 2611 2382
imp 2612 80
all 2613
imp 2614 80
= 2556 2610
imp 2616 80
all 2617
imp 2618 80
+ 1553 423
= 2573 2620
imp 2621 80
all 2622
imp 2623 80
+ 2620 1
= 2625 5
imp 2626 80
all 2627
imp 2628 80
imp 2629 2588
imp 2624 2630
spec 2605 1961 2607
spec 2631 214 2632
+ 1089 202
+ 2634 1
= 2635 2610
imp 2636 80
all 2637
imp 2638 80
= 2556 2634
imp 2640 80
all 2641
imp 2642 80
+ 1553 205
= 2573 2644
imp 2645 80
all 2646
imp 2647 80
+ 2644 1
= 2649 5
imp 2650 80
all 2651
imp 2652 80
imp 2653 2588
imp 2648 2654
+ 210 225
spec 2605 2656 2607
spec 2655 1961 2657
= 2606 2656
= 2555 1
imp 2660 2588
spec 101 2606 715
spec 2661 2656 2662
= 1 2634
addS 210 103
law 2665
refl 2656
law 2667
subst 2664 2656 2606 2666 2668
mp 2659 2663 2669
mp 2643 2658 2670
+ 1089 1
= 2672 1089
imp 2673 80
all 2674
imp 2675 80
+ 1553 1
= 2677 1553
imp 2678 80
all 2679
imp 2680 80
= 1440 5
imp 2682 80
all 2683
imp 2684 80
+ 1553 5
= 2649 2686
imp 2687 80
all 2688
imp 2689 80
imp 2685 2690
imp 2681 2691
+ 2591 1
= 2693 2591
imp 2694 80
all 2695
imp 2696 80
+ 2591 17
+ 2698 1
+ 2591 5
= 2699 2700
imp 2701 80
all 2702
imp 2703 80
imp 99 2704
imp 2697 2705
all 2706
* 1144 204
+ 2708 1
= 2709 103
imp 2710 80
all 2711
imp 2712 80
+ 2708 17
+ 2714 1
= 2715 126
imp 2716 80
all 2717
imp 2718 80
imp 99 2719
imp 2713 2720
all 2721
all 2722
spec 135 210 715
spec 2723 210 2724
spec 2707 225 2725
spec 2692 202 2726
spec 83 210 715
mp 2676 2727 2728
mp 209 2729 715
mp 2639 2671 2730
mp 2619 2633 2731
+ 500 1
= 2733 2382
imp 2734 80
all 2735
imp 2736 80
= 2611 500
imp 2738 80
all 2739
imp 2740 80
= 2625 2574
imp 2742 80
all 2743
imp 2744 80
+ 2574 1
= 2746 5
imp 2747 80
all 2748
imp 2749 80
imp 2750 2629
imp 2745 2751
+ 2591 788
+ 2753 1
= 2754 17
imp 2755 80
all 2756
imp 2757 80
= 2754 5
imp 2759 80
all 2760
imp 2761 80
imp 99 2762
imp 2758 2763
all 2764
spec 116 1961 715
spec 2765 213 2766
spec 2752 214 2767
* 205 150
+ 2769 1
= 2770 500
imp 2771 80
all 2772
imp 2773 80
= 2611 2769
imp 2775 80
all 2776
imp 2777 80
* 423 225
= 2625 2779
imp 2780 80
all 2781
imp 2782 80
+ 2779 1
= 2784 5
imp 2785 80
all 2786
imp 2787 80
imp 2788 2629
imp 2783 2789
spec 2765 1957 2766
spec 2790 213 2791
= 1961 1957
= 2610 1
imp 2794 2629
spec 101 1961 715
spec 2795 1957 2796
= 1 2769
mulS 202 5
law 2799
refl 1957
law 2801
subst 2798 1957 1961 2800 2802
mp 2793 2797 2803
mp 2778 2792 2804
= 2784 648
imp 2806 80
all 2807
imp 2808 80
imp 1377 2809
imp 1552 2810
= 2471 788
imp 2812 80
all 2813
imp 2814 80
* 788 17
+ 2816 1
= 2817 1055
imp 2818 80
all 2819
imp 2820 80
imp 99 2821
imp 2815 2822
all 2823
+ 1144 1
= 2825 103
imp 2826 80
all 2827
imp 2828 80
* 1144 17
+ 2830 1
= 2831 139
imp 2832 80
all 2833
imp 2834 80
imp 99 2835
imp 2829 2836
all 2837
all 2838
spec 148 202 715
spec 2839 202 2840
spec 2824 6 2841
spec 2811 1 2842
mp 1547 2843 1586
mp 186 2844 715
mp 2774 2805 2845
mp 2741 2768 2846
= 214 214
spec 2735 17 715
mp 2848 2849 2497
intro 2850
mp 2737 2847 2851
mp 2615 2732 2852
mp 2570 2609 2853
= 214 211
= 2382 1
imp 2856 2584
spec 101 214 715
spec 2857 211 2858
= 1 2360
refl 211
law 2861
subst 2860 211 204 715 2862
subst 2856 204 211 2863 715
mp 2855 2859 2864
mp 2566 2854 2865
mp 2560 2561 2866
intro 2867
imp 178 80
spec 200 1 715
spec 199 5 2870
mp 2869 2871 715
mp 186 2868 2872
intro 2873
dne 2874
intro 2875
intro 2876
intro 2877
gen 2878
gen 2879
gen 2880
gen 2881
gen 2882
gen 2883
mp 224 2554 2884
intro 2885
imp 761 80
spec 189 1 715
spec 188 5 2888
imp 112 80
imp 2890 2369
spec 180 5 715
spec 2891 1 2892
mp 174 2893 715
mp 178 2889 2894
imp 2198 112
spec 101 5 715
spec 2896 1 2897
subst 761 1 5 715 781
mp 95 2898 2899
mp 99 715 2900
intro 2901
mp 2887 2895 2902
intro 2903
gen 2904
gen 2905
mp 201 2886 2906
intro 2907
= 151 17
imp 2909 80
all 2910
imp 2911 80
spec 163 5 715
= 365 17
imp 2914 80
all 2915
imp 2916 80
imp 99 1377
imp 2917 2918
spec 1390 1 1391
spec 2919 5 2920
imp 2198 80
imp 2922 1377
imp 112 2923
spec 189 5 715
spec 2924 1 2925
mp 99 2926 715
mp 182 2927 715
mp 186 2921 2928
mp 178 2929 715
mp 2912 2913 2930
intro 2931
dne 2932
intro 2933
intro 2934
gen 2935
gen 2936
mp 194 2908 2937
intro 2938
spec 172 1 715
mp 166 2940 715
= 203 103
imp 2942 80
all 2943
imp 2944 80
spec 2943 1 715
+ 202 5
= 2947 1
= 1 103
= 1 124
refl 126
law 2951
subst 2950 126 17 715 2952
refl 17
law 2954
subst 2949 17 126 2953 2955
= 2947 119
subst 923 5 167 715 931
+ 51 2348
+ 103 167
+ 118 6
= 1 2961
= 2961 1
+ 103 394
+ 118 718
= 2965 1
+ 51 104
+ 118 5
+ 51 2968
= 2969 394
= 119 2347
spec 15 103 715
spec 2971 1 2972
refl 2967
law 2974
subst 2970 104 2348 2973 2975
+ 118 394
+ 51 119
= 2977 2978
+ 204 8
+ 204 1
+ 5 2981
= 2980 2982
all 2983
spec 34 103 715
spec 2984 51 2985
spec 2979 1 2986
subst 2966 2967 2959 2976 2987
= 2961 119
= 6 1
+ 1 51
spec 15 1 715
spec 14 51 2992
= 1 714
= 714 1
+ 1 0
s 2996
= 728 167
add0 1
law 2999
refl 2997
law 3001
subst 2998 2996 1 3000 3002
addS 1 0
law 3004
subst 2995 2997 167 3003 3005
refl 2991
law 3007
subst 2994 2991 167 3006 3008
subst 2990 2991 394 2993 3009
refl 2960
law 3011
subst 2989 167 394 3010 3012
subst 2963 2964 2959 2988 3013
subst 2962 2960 2959 3014 3012
+ 51 103
+ 3016 1
+ 51 118
+ 3018 5
= 3019 1
+ 3018 1
= 3021 2978
+ 718 1
+ 51 8
= 3023 3024
all 3025
spec 23 51 715
spec 3026 103 3027
spec 3022 1 3028
subst 3020 2967 2959 2976 3029
= 2947 13
= 202 1
+ 103 51
spec 2971 51 2972
+ 118 51
= 1 3035
= 3035 1
+ 103 0
s 3038
+ 118 0
s 3040
= 3041 167
add0 103
law 3043
refl 3039
law 3045
subst 3042 3038 103 3044 3046
addS 103 0
law 3048
subst 3037 3039 225 3047 3049
refl 3033
law 3051
subst 3036 3033 225 3050 3052
subst 3032 3033 3016 3034 3053
refl 365
law 3055
subst 3031 225 3016 3054 3056
subst 2948 3017 2959 3030 3057
subst 2948 2959 2960 3015 3058
subst 2957 167 5 2958 3059
subst 2948 126 17 2956 3060
mp 2914 2946 3061
intro 3062
mp 2945 715 3063
intro 3064
gen 3065
mp 170 2941 3066
intro 3067
dne 3068
mp 2917 715 3069
intro 3070
= 103 104
subst 761 1 0 715 781
= 1 3038
add0 17
law 3075
refl 729
law 3077
subst 3074 729 17 3076 3078
subst 3072 0 1 3073 3079
subst 2056 25 5 715 3080
mp 37 715 3081
intro 3082
dne 3083
mp 2917 715 3084
intro 3085
mp 166 3071 3086
intro 3087
dne 3088
mp 2917 715 3089
intro 3090
gen 3091
mp 98 715 3092
intro 3093
dne 3094
intro 3095
intro 3096
gen 3097
gen 3098
mp 190 2939 3099
intro 3100
imp 186 80
= 8 150
imp 3103 80
all 3104
imp 3105 80
imp 3102 3106
all 3107
imp 180 3108
all 3109
imp 88 80
= 8 0
imp 3112 80
all 3113
imp 3114 80
imp 3111 3115
all 3116
ind 180
mp 88 715 2025
intro 3119
dne 3120
intro 3121
gen 3122
mp 3117 3118 3123
= 25 225
imp 3125 80
all 3126
imp 3127 80
= 8 202
imp 3129 80
all 3130
imp 3131 80
spec 157 1 715
spec 156 17 3133
= 119 5
imp 3135 80
all 3136
imp 3137 80
imp 3138 80
= 8 118
imp 3140 80
all 3141
imp 3142 80
imp 3139 3143
spec 3144 1 715
= 203 6
imp 3146 80
all 3147
imp 3148 80
imp 3138 3149
spec 157 17 715
spec 3150 1 3151
mp 112 3152 715
subst 1387 167 5 2958 3153
mp 2917 715 3154
intro 3155
mp 2890 3145 3156
mp 2369 3134 3157
subst 3132 167 5 2958 3158
mp 3128 715 3159
intro 3160
gen 3161
mp 170 2941 3162
intro 3163
dne 3164
mp 3106 715 3165
intro 3166
= 8 225
imp 3168 80
all 3169
imp 3170 80
spec 88 6 715
subst 3171 0 1 3073 3172
mp 3106 715 3173
intro 3174
mp 166 3167 3175
intro 3176
dne 3177
intro 3178
gen 3179
intro 3180
gen 3181
mp 3110 3124 3182
mp 181 3101 3183
intro 3184
= 167 0
imp 3186 80
= 6 167
imp 3188 80
all 3189
imp 3190 80
imp 3187 3191
imp 172 3192
all 3193
= 0 0
imp 3195 80
= 0 167
imp 3197 80
all 3198
imp 3199 80
imp 3196 3200
ind 172
refl 0
law 3203
mp 3195 715 3204
intro 3205
dne 3206
intro 3207
mp 3201 3202 3208
= 167 167
spec 3189 1 715
refl 167
law 3212
mp 3210 3211 3213
intro 3214
intro 3215
intro 3216
gen 3217
mp 3194 3209 3218
mp 173 3185 3219
intro 3220
nz 1
law 3222
+ 5 167
= 3224 727
+ 1 6
= 3226 2996
= 6 0
imp 3227 3228
+ 1 150
= 3230 13
= 150 5
imp 3231 3232
all 3233
spec 46 167 715
spec 3234 0 3235
spec 3229 5 3236
+ 17 6
= 3238 1
+ 150 5
= 3240 1
= 1 729
refl 727
law 3243
subst 3242 727 5 733 3244
subst 3241 5 727 3245 715
+ 51 13
= 1 3240
+ 51 17
+ 3249 5
= 3250 1
+ 51 18
= 3252 394
spec 720 1 721
refl 3024
law 3255
subst 3253 8 13 3254 3256
+ 3249 1
+ 51 25
= 3258 3259
spec 3026 5 3027
spec 3260 1 3261
subst 3251 3024 3247 3257 3262
= 3240 13
refl 7
law 3265
subst 3264 6 718 741 3266
subst 3241 3023 3247 3263 3267
subst 3248 7 3247 3268 3266
+ 5 394
+ 17 718
= 3271 1
+ 17 394
= 3273 3259
+ 103 8
+ 5 104
= 3275 3276
all 3277
spec 34 5 715
spec 3278 51 3279
spec 3274 1 3280
subst 3272 3024 3247 3257 3281
= 3238 25
refl 3224
law 3284
subst 3283 167 394 3010 3285
subst 3239 3270 3247 3282 3286
subst 3239 3247 7 3269 3287
subst 3239 7 727 3246 3288
mp 3225 3237 3289
mp 3186 3223 3290
mp 80 715 3291
intro 3292
gen 3293
mp 161 715 3294
intro 3295
dne 3296
intro 3297
gen 3298
mp 164 3221 3299
intro 3300
= 365 150
imp 3302 80
all 3303
imp 3304 80
spec 3303 1 715
+ 225 5
= 3307 167
= 1 126
refl 25
law 3310
subst 3309 25 5 715 3311
subst 923 5 25 3312 931
= 3307 1
+ 51 42
s 25
s 126
= 1 3317
= 3317 1
+ 42 51
+ 5 103
+ 3321 51
= 3322 1
+ 1 3249
= 3270 3024
spec 34 1 715
spec 33 51 3326
spec 3325 17 3327
+ 1 709
+ 5 3033
= 3330 8
= 104 2348
spec 15 17 715
spec 3332 51 3333
refl 3329
law 3335
subst 3331 709 3249 3334 3336
+ 3321 1
= 3338 3276
spec 23 1 715
spec 22 17 3340
spec 3339 51 3341
subst 3323 3329 3324 3337 3342
subst 3323 3324 3315 3328 3343
s 42
= 1 3322
+ 42 0
s 3347
+ 3321 0
s 3349
= 3350 167
add0 42
law 3352
refl 3348
law 3354
subst 3351 3347 42 3353 3355
addS 42 0
law 3357
subst 3323 3348 3345 3356 3358
refl 3320
law 3360
subst 3346 3320 3345 3359 3361
= 3317 167
spec 3332 1 3333
refl 3316
law 3365
subst 3363 25 42 3364 3366
subst 3319 3345 3320 3362 3367
subst 3319 3320 3315 3344 3368
subst 3318 3316 3315 3369 3366
+ 3016 5
= 3371 1
+ 51 126
= 3373 394
refl 3259
law 3375
subst 3374 25 42 3364 3376
= 3017 2967
spec 3026 17 3027
spec 3378 1 3379
subst 3372 3259 3315 3377 3380
= 3307 13
= 225 1
= 1 3033
= 3033 1
= 3039 167
refl 730
law 3387
subst 3386 729 17 3076 3388
addS 17 0
law 3390
subst 3385 730 150 3389 3391
refl 709
law 3393
subst 3384 709 150 3392 3394
subst 3383 709 3249 3334 3395
refl 151
law 3397
subst 3382 150 3249 3396 3398
subst 3314 3258 3315 3381 3399
subst 3314 3315 3316 3370 3400
subst 3308 25 5 3313 3401
mp 152 3306 3402
intro 3403
mp 3305 715 3404
intro 3405
gen 3406
mp 98 715 3407
intro 3408
dne 3409
intro 3410
gen 3411
gen 3412
mp 158 3301 3413
intro 3414
* 204 103
+ 3416 1
= 3417 137
imp 3418 80
all 3419
imp 3420 80
* 341 118
+ 3422 1
= 3423 3416
imp 3424 80
all 3425
imp 3426 80
* 5 103
* 118 1
+ 3428 3429
+ 3416 3430
= 3431 137
spec 3425 3430 715
* 17 118
+ 3434 61
+ 3422 3435
= 3436 527
+ 204 5
+ 341 17
= 1 3439
refl 3438
law 3441
subst 3440 3438 118 715 3442
subst 2321 118 3438 3443 2323
* 3439 5
+ 3434 3445
+ 3422 3446
* 3439 1
= 3447 3448
= 1 2968
refl 104
law 3451
subst 3450 104 17 715 3452
subst 2949 17 104 3453 2955
= 3447 1
* 103 204
+ 3428 3456
+ 909 3457
+ 61 3458
* 3438 104
* 3439 2968
= 1 3461
= 3461 1
+ 5 204
* 3464 2348
+ 17 341
+ 5 118
* 3466 3467
= 3468 1
+ 61 3428
+ 909 3456
+ 3470 3471
* 5 17
+ 3473 3434
* 118 341
+ 342 3475
+ 3474 3476
= 3477 1
+ 3428 3471
+ 61 3479
+ 3434 3476
+ 3473 3481
+ 3473 1
= 3482 3483
+ 342 1
+ 3434 3485
+ 3434 1
+ 342 3487
= 3486 3488
+ 3456 8
+ 3456 1
+ 5 3491
= 3490 3492
all 3493
spec 34 3428 715
spec 3494 909 3495
spec 3489 3456 3496
refl 3480
law 3498
subst 3484 3479 3458 3497 3499
+ 3474 1
+ 3473 3487
= 3501 3502
* 17 103
+ 3504 5
+ 3505 1
+ 3504 8
= 3506 3507
all 3508
spec 23 61 715
spec 3509 3428 3510
spec 3503 3471 3511
subst 3478 3480 3459 3500 3512
* 5 2348
* 204 2348
+ 3514 3515
* 17 3467
* 341 3467
+ 3517 3518
= 3519 1
+ 3470 3515
+ 3474 3518
= 3522 3501
= 3518 1
* 204 1
+ 3525 3416
* 341 5
+ 3527 3422
= 3528 1
+ 909 3416
+ 342 3422
= 3531 3485
* 341 1
= 3533 1172
spec 63 204 715
spec 3534 103 3535
refl 3530
law 3537
subst 3532 3416 3456 3536 3538
+ 1 3422
= 3528 3540
spec 3534 1 3535
refl 3526
law 3543
subst 3541 3525 909 3542 3544
subst 3529 3530 3471 3539 3545
* 341 8
+ 3527 3533
= 3547 3548
* 428 8
* 428 5
* 428 1
+ 3551 3552
= 3550 3553
all 3554
spec 71 204 715
spec 3555 1 3556
spec 3549 103 3557
subst 3524 3526 3471 3546 3558
refl 3521
law 3560
subst 3523 3515 3471 3559 3561
+ 1 3518
= 3519 3563
= 3517 1
+ 56 3428
+ 66 3434
+ 1 3434
= 3567 3568
* 1 17
= 67 3570
spec 63 5 715
spec 3571 1 3572
refl 3566
law 3574
subst 3569 56 61 3573 3575
* 103 8
* 103 1
+ 139 3578
= 3577 3579
all 3580
spec 71 5 715
spec 3581 1 3582
spec 69 103 3583
subst 3565 3566 3470 3576 3584
refl 3516
law 3586
subst 3564 3514 3470 3585 3587
subst 3520 3521 3472 3562 3588
* 3466 1
+ 67 3533
= 3590 3591
* 126 1
+ 3578 56
= 3593 3594
all 3595
spec 77 5 715
spec 3596 204 3597
spec 3592 2348 3598
subst 3469 3516 3472 3589 3599
subst 3469 3472 3459 3513 3600
* 3464 104
* 3466 2968
= 3603 3590
refl 3602
law 3605
subst 3604 104 2348 2973 3606
* 1 2968
= 3461 3608
+ 341 1
+ 1 341
= 3610 3611
spec 15 204 715
spec 3612 5 3613
refl 3460
law 3615
subst 3609 3438 3464 3614 3616
subst 3463 3602 3465 3607 3617
subst 3463 3465 3459 3601 3618
subst 3462 3460 3459 3619 3616
+ 909 3428
+ 61 3621
+ 3456 3622
+ 342 3434
+ 3473 3624
+ 3475 3625
= 3626 1
+ 3456 3621
+ 61 3628
+ 3475 3624
+ 3473 3630
= 3631 3483
= 3630 1
+ 3456 3428
+ 909 3634
+ 3475 3434
+ 342 3636
= 3637 3485
+ 3475 1
+ 1 3475
= 3639 3640
spec 15 3456 715
spec 3641 3428 3642
refl 3635
law 3644
subst 3638 3634 3457 3643 3645
+ 3475 3485
+ 342 3639
= 3647 3648
* 204 428
+ 3650 8
+ 3650 1
+ 5 3652
= 3651 3653
all 3654
spec 34 3456 715
spec 3655 909 3656
spec 3649 3428 3657
subst 3633 3635 3458 3646 3658
refl 3629
law 3660
subst 3632 3628 3458 3659 3661
+ 3475 3483
+ 3473 3639
= 3663 3664
spec 3655 61 3656
spec 3665 3621 3666
subst 3627 3629 3459 3662 3667
* 3438 1
+ 3428 3669
+ 3456 3670
+ 3475 3446
= 3672 3639
= 3446 1
+ 61 909
+ 3428 3675
+ 3473 342
+ 3434 3677
= 3678 1
+ 3428 909
+ 61 3680
+ 3434 342
+ 3473 3682
= 3683 3483
= 3487 3568
spec 15 3428 715
spec 3685 909 3686
refl 3681
law 3688
subst 3684 3680 3621 3687 3689
+ 3434 3483
= 3691 3502
spec 3494 61 3495
spec 3692 909 3693
subst 3679 3681 3622 3690 3694
= 3446 3487
= 3445 1
* 3464 1
* 3466 5
= 3699 1
+ 56 3525
+ 66 3527
= 3702 1
+ 61 3525
+ 3473 3527
= 3705 3483
refl 3704
law 3707
subst 3706 3525 909 3542 3708
+ 1 3527
= 3702 3710
refl 3701
law 3712
subst 3711 56 61 3573 3713
subst 3703 3704 3675 3709 3714
spec 3592 1 3598
subst 3700 3701 3675 3715 3716
= 3445 61
refl 3669
law 3719
subst 3718 3438 3464 3614 3720
subst 3697 3698 3675 3717 3721
refl 3670
law 3723
subst 3696 3669 3675 3722 3724
subst 3674 3676 3622 3695 3725
refl 3671
law 3727
subst 3673 3670 3622 3726 3728
+ 1 3446
= 3447 3730
+ 3416 3670
refl 3732
law 3733
subst 3731 3416 3456 3536 3734
subst 3455 3671 3623 3729 3735
subst 3455 3623 3459 3668 3736
subst 3455 3459 3460 3620 3737
subst 3449 104 17 3454 3738
subst 3437 3438 118 3444 3739
mp 3432 3433 3740
intro 3741
mp 3427 715 3742
intro 3743
gen 3744
mp 107 715 3745
intro 3746
dne 3747
mp 3421 715 3748
intro 3749
gen 3750
mp 122 715 3751
intro 3752
dne 3753
intro 3754
intro 3755
gen 3756
gen 3757
gen 3758
gen 3759
mp 149 3415 3760
intro 3761
+ 204 103
+ 3763 1
= 3764 124
imp 3765 80
all 3766
imp 3767 80
+ 341 118
+ 3769 1
= 3770 3763
imp 3771 80
all 3772
imp 3773 80
+ 3763 8
= 3775 124
spec 3772 8 715
+ 3769 18
= 3778 2348
+ 3439 1
= 3778 3780
= 3778 1
+ 103 204
+ 5 3783
+ 1 3784
+ 3438 104
+ 3439 2968
= 1 3787
= 3787 1
+ 3464 2348
+ 3466 3467
= 3791 1
+ 1 3783
+ 5 3793
spec 3278 1 3279
spec 32 3783 3795
+ 204 2348
+ 5 3797
+ 341 3467
+ 17 3799
= 3800 25
= 3799 1
+ 1 3763
+ 5 3769
= 3804 8
spec 3612 103 3613
refl 3803
law 3807
subst 3805 3763 3783 3806 3808
+ 341 8
+ 5 3610
= 3810 3811
+ 428 8
+ 5 1360
= 3813 3814
all 3815
spec 34 204 715
spec 3816 1 3817
spec 3812 103 3818
subst 3802 3803 3793 3809 3819
refl 3798
law 3821
subst 3801 3797 3793 3820 3822
+ 3466 1
+ 17 3610
= 3824 3825
+ 126 1
= 3827 3275
all 3828
spec 23 5 715
spec 3829 204 3830
spec 3826 2348 3831
subst 3792 3798 3794 3823 3832
subst 3792 3794 3785 3796 3833
+ 3464 104
+ 3466 2968
= 3836 3824
refl 3835
law 3838
subst 3837 104 2348 2973 3839
+ 1 2968
= 3787 3841
refl 3786
law 3843
subst 3842 3438 3464 3614 3844
subst 3789 3835 3790 3840 3845
subst 3789 3790 3785 3834 3846
subst 3788 3786 3785 3847 3844
+ 3783 13
+ 118 341
+ 5 17
+ 3850 3851
= 3852 1
+ 1 3464
+ 103 3854
+ 5 3466
+ 118 3856
= 3857 1
+ 103 3464
+ 1 3859
+ 118 3466
+ 5 3861
= 3862 8
+ 118 25
+ 17 119
= 3864 3865
spec 2984 5 2985
spec 3866 204 3867
refl 3860
law 3869
subst 3863 3859 3784 3868 3870
+ 118 8
+ 5 119
= 3872 3873
spec 2984 1 2985
spec 3874 3464 3875
subst 3858 3860 3785 3871 3876
+ 204 13
+ 103 3878
+ 341 3851
+ 118 3880
= 3881 119
= 3880 1
+ 1 3438
+ 5 3439
= 3885 8
refl 3884
law 3887
subst 3886 3438 3464 3614 3888
spec 3812 5 3818
subst 3883 3884 3854 3889 3890
refl 3879
law 3892
subst 3882 3878 3854 3891 3893
+ 3850 1
+ 118 3610
= 3895 3896
+ 3438 1
= 3898 2980
all 3899
spec 23 103 715
spec 3900 204 3901
spec 3897 13 3902
subst 3853 3879 3855 3894 3903
subst 3853 3855 3785 3877 3904
+ 3783 8
+ 3850 18
= 3907 3895
refl 3906
law 3909
subst 3908 8 13 3254 3910
+ 1 18
= 3778 3912
refl 3775
law 3914
subst 3913 3763 3783 3806 3915
subst 3782 3906 3849 3911 3916
subst 3782 3849 3785 3905 3917
subst 3782 3785 3786 3848 3918
subst 3781 104 17 3454 3919
subst 3779 3438 118 3444 3920
mp 3776 3777 3921
intro 3922
mp 3774 715 3923
intro 3924
gen 3925
mp 107 715 3926
intro 3927
dne 3928
mp 3768 715 3929
intro 3930
gen 3931
mp 122 715 3932
intro 3933
dne 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
mp 136 3762 3941
intro 3942
= 119 17
imp 3944 80
all 3945
imp 3946 80
= 2981 103
imp 3948 80
all 3949
imp 3950 80
= 3872 17
spec 3949 8 715
+ 204 18
= 3954 1
= 3954 13
= 1 118
+ 204 17
= 1 3958
refl 2968
law 3960
subst 3959 2968 103 715 3961
refl 103
law 3963
subst 3957 103 2968 3962 3964
+ 1 3467
+ 2968 1
+ 3958 5
= 1 3968
= 3968 1
+ 3467 1
+ 17 204
+ 3972 5
= 3973 1
+ 5 2347
spec 32 118 3795
+ 17 3438
= 3977 25
= 2981 2352
spec 15 118 715
spec 3979 1 3980
refl 3873
law 3982
subst 3978 119 2347 3981 3983
+ 3972 1
+ 17 2981
= 3985 3986
spec 3829 118 3830
spec 3987 1 3988
subst 3974 3873 3975 3984 3989
subst 3974 3975 3966 3976 3990
= 3968 13
spec 3979 5 3980
refl 3967
law 3994
subst 3992 2968 3467 3993 3995
subst 3970 3971 3966 3991 3996
subst 3969 3967 3966 3997 3995
+ 118 13
+ 204 3851
= 4000 1
+ 5 3958
= 4002 8
refl 3841
law 4004
subst 4003 2968 3467 3993 4005
all 3812
spec 34 118 715
spec 4007 1 4008
spec 2983 5 4009
subst 4001 3841 3966 4006 4010
= 3954 2981
refl 3872
law 4013
subst 4012 8 13 3254 4014
subst 3955 3999 3966 4011 4015
subst 3955 3966 3967 3998 4016
subst 3956 2968 103 3965 4017
subst 3955 104 17 3454 4018
mp 3952 3953 4019
intro 4020
mp 3951 715 4021
intro 4022
gen 4023
mp 107 715 4024
intro 4025
dne 4026
mp 3947 715 4027
intro 4028
gen 4029
mp 107 715 4030
intro 4031
dne 4032
intro 4033
intro 4034
gen 4035
gen 4036
gen 4037
mp 117 3943 4038
intro 4039
= 727 1
spec 97 0 715
= 729 1
subst 4043 5 1 715 733
mp 4041 4042 4044
intro 4045
intro 4046
gen 4047
gen 4048
mp 102 4040 4049
intro 4050
= 2991 167
spec 91 51 715
= 1 6
subst 4054 167 394 3010 3213
subst 2995 394 167 4055 2993
mp 4052 4053 4056
intro 4057
gen 4058
mp 94 4051 4059
intro 4060
spec 86 1 715
spec 3 1 715
mp 3 4062 4063
intro 4064
gen 4065
mp 89 4061 4066
intro 4067
= 2996 1
spec 81 0 715
mp 4069 4070 3000
intro 4071
gen 4072
mp 84 4068 4073
intro 4074
+ 103 17
* 4076 5
= 4077 1
* 1 18
* 5 4076
= 4080 1
+ 3570 61
+ 3428 3473
= 4083 1
+ 67 61
+ 139 3473
+ 139 1
= 4086 4087
spec 63 1 715
spec 62 5 4089
refl 4085
law 4091
subst 4088 61 56 4090 4092
+ 1 3473
= 4083 4094
spec 62 17 4089
refl 4082
law 4097
subst 4095 3570 67 4096 4098
subst 4084 4085 74 4093 4099
* 5 104
+ 3428 56
= 4101 4102
spec 71 1 715
spec 70 17 4104
spec 4103 5 4105
subst 4081 4082 74 4100 4106
* 4076 1
* 1 4076
= 4108 4109
spec 63 18 715
spec 4110 1 4111
subst 4078 4079 74 4107 4112
gen 4113
gen 4114
gen 4115
mp 78 4075 4116
intro 4117
* 17 3224
* 17 167
+ 66 4120
= 4119 4121
imp 69 4122
all 4123
* 5 2996
* 5 0
+ 56 4126
= 4125 4127
ind 69
* 17 727
= 4130 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4134 4135
* 17 0
= 1 4137
mul0 5
law 4139
refl 4126
law 4141
subst 4138 4126 0 4140 4142
refl 4133
law 4144
subst 4136 0 4126 4143 4145
= 1 4134
add0 56
law 4148
subst 4147 4133 56 4149 4145
subst 4132 4133 4127 4146 4150
= 4130 67
refl 4125
law 4153
subst 4152 2996 1 3000 4154
subst 4131 56 4127 4151 4155
mp 4128 4129 4156
* 103 3238
= 4158 1
* 17 9
s 18
* 103 4161
= 4162 1
+ 65 17
* 103 18
+ 4165 103
= 4166 1
+ 68 17
* 103 17
+ 4169 139
+ 4170 103
= 4171 1
+ 67 17
+ 66 4173
+ 139 103
+ 4169 4175
+ 4169 1
= 4176 4177
* 103 6
= 1 4179
mulS 17 1
law 4181
refl 4120
law 4183
subst 4180 4120 4173 4182 4184
refl 4174
law 4186
subst 4178 4173 4120 4185 4187
+ 4170 1
+ 4169 4087
= 4189 4190
* 118 103
+ 4192 5
+ 4193 1
+ 4192 8
= 4194 4195
all 4196
spec 23 66 715
spec 4197 67 4198
spec 4191 17 4199
subst 4172 4174 4121 4188 4200
= 4166 2348
refl 4164
law 4203
subst 4202 65 68 715 4204
subst 4167 4168 4121 4201 4205
mulS 17 8
law 4207
subst 4163 4164 4121 4206 4208
= 4158 3578
addS 5 1
law 4211
refl 4119
law 4213
subst 4210 3224 9 4212 4214
subst 4159 4160 4121 4209 4215
intro 4216
gen 4217
mp 4124 4157 4218
gen 4219
gen 4220
mp 72 4118 4221
intro 4222
* 5 167
= 4224 1666
imp 62 4225
all 4226
* 1 0
= 4228 48
ind 62
= 4126 1
* 0 5
= 1 4232
spec 49 1 715
refl 48
law 4235
subst 4233 48 0 4234 4236
mul0 1
law 4238
subst 4231 0 48 4237 4239
mp 4229 4230 4240
* 17 6
= 4242 1
+ 56 5
+ 66 17
= 4245 1
+ 61 5
* 6 17
= 1 4248
spec 59 1 715
spec 58 5 4250
refl 1666
law 4252
subst 4249 1666 4247 4251 4253
= 4245 42
refl 4244
law 4256
subst 4255 56 61 715 4257
subst 4246 4247 1666 4254 4258
mulS 5 1
law 4260
subst 4243 4244 1666 4259 4261
intro 4262
gen 4263
mp 4227 4241 4264
gen 4265
mp 64 4223 4266
intro 4267
* 6 167
+ 4224 167
= 4269 4270
imp 58 4271
all 4272
+ 4228 0
= 1826 4274
ind 58
= 1830 1
= 0 1
+ 4126 0
= 1 4279
add0 4228
law 4281
refl 4274
law 4283
subst 4280 4274 4228 4282 4284
= 1 4126
refl 4228
law 4287
subst 4286 4228 0 4239 4288
subst 4278 4228 4274 4285 4289
subst 4277 0 4274 4290 1834
mp 4275 4276 4291
* 150 6
= 4293 1
* 150 5
+ 4295 150
= 4296 1
+ 57 6
+ 66 5
+ 4299 150
= 4300 1
+ 57 5
s 4302
+ 4299 17
s 4304
= 4305 1
+ 4244 1
s 4307
+ 4245 5
s 4309
= 4310 1
+ 4244 167
+ 4245 6
= 4313 3226
= 1 4242
refl 4224
law 4316
subst 4315 4224 4244 4261 4317
refl 4312
law 4319
subst 4314 4244 4224 4318 4320
= 1 4313
addS 4244 1
law 4323
subst 4322 4312 4308 4324 4320
subst 4311 4312 4270 4321 4325
= 4305 167
+ 4299 1
+ 4135 5
= 4328 4329
+ 4169 5
+ 4331 1
+ 4177 5
= 4332 4333
all 4334
spec 29 56 715
spec 4335 1 4336
spec 4330 5 4337
refl 4303
law 4339
subst 4327 4302 4307 4338 4340
subst 4306 4308 4270 4326 4341
addS 57 5
law 4343
subst 4301 4303 4270 4342 4344
= 4296 3230
subst 4346 55 57 715 1976
subst 4297 4298 4270 4345 4347
mulS 6 1
law 4349
subst 4294 1974 4270 4348 4350
intro 4351
gen 4352
mp 4273 4292 4353
gen 4354
mp 60 4268 4355
intro 4356
* 51 167
= 4358 167
imp 53 4359
all 4360
* 51 0
= 4362 0
ind 53
mul0 51
law 4365
mp 4363 4364 4366
* 51 6
= 4368 1
+ 52 51
+ 322 51
= 4371 1
+ 52 0
s 4373
+ 322 0
s 4375
= 4376 1
s 52
= 323 167
refl 4378
law 4380
subst 4379 52 1 715 4381
= 4376 167
add0 52
law 4384
refl 4374
law 4386
subst 4383 4373 52 4385 4387
subst 4377 4378 167 4382 4388
addS 52 0
law 4390
subst 4372 4374 167 4389 4391
mulS 51 1
law 4393
subst 4369 4370 167 4392 4394
intro 4395
gen 4396
mp 4361 4367 4397
mp 54 4357 4398
intro 4399
* 0 167
= 4401 0
imp 49 4402
all 4403
* 0 0
= 4405 0
ind 49
mul0 0
law 4408
mp 4406 4407 4409
* 0 6
= 4411 1
+ 48 0
+ 4232 0
= 4414 1
add0 48
law 4416
subst 4415 48 0 715 4417
mulS 0 1
law 4419
subst 4412 4413 0 4418 4420
intro 4421
gen 4422
mp 4404 4410 4423
mp 50 4400 4424
intro 4425
= 104 25
imp 4427 2345
= 119 8
= 118 5
imp 4429 4430
all 4431
spec 40 17 715
spec 4432 5 4433
spec 4428 1 4434
= 126 1
= 3321 1
spec 14 5 2992
subst 4437 13 8 4438 715
subst 4436 42 8 4439 3364
mp 36 4435 4440
intro 4441
gen 4442
gen 4443
gen 4444
mp 47 4426 4445
intro 4446
+ 17 167
= 4448 3224
imp 4449 37
imp 38 4450
all 4451
= 727 2996
imp 4453 95
ind 38
subst 4043 2996 1 3000 715
subst 2198 727 1 4456 3245
intro 4457
mp 4454 4455 4458
= 3316 9
inj 25 8
law 4461
+ 103 6
= 4463 1
subst 4464 3224 9 4212 715
= 1 4463
addS 17 1
law 4467
refl 4448
law 4469
subst 4466 4448 3316 4468 4470
subst 3319 4448 9 4465 4471
mp 4460 4462 4472
mp 36 715 4473
intro 4474
intro 4475
gen 4476
mp 4452 4459 4477
gen 4478
gen 4479
mp 41 4447 4480
intro 4481
+ 103 18
= 4483 1
+ 4076 5
= 4485 1
+ 3851 1
+ 17 103
+ 4488 1
+ 17 104
= 4489 4490
spec 3829 17 3830
spec 4491 1 4492
= 4485 13
spec 3332 5 3333
refl 19
law 4496
subst 4494 18 3851 4495 4497
subst 4486 4487 31 4493 4498
= 1 4485
+ 4076 1
+ 103 25
= 4501 4502
= 3967 3872
all 4504
spec 23 17 715
spec 4505 5 4506
spec 4503 1 4507
subst 4500 19 20 4508 4497
subst 4484 19 31 4499 4509
gen 4510
gen 4511
gen 4512
mp 35 4482 4513
intro 4514
+ 17 13
+ 126 17
= 1 4517
spec 4505 1 4506
spec 3828 5 4519
refl 26
law 4521
subst 4518 26 4516 4520 4522
= 4483 104
refl 20
law 4525
subst 4524 8 13 3254 4526
subst 4484 4516 26 4523 4527
subst 4486 20 26 4528 4508
gen 4529
gen 4530
gen 4531
mp 30 4515 4532
intro 4533
+ 18 167
+ 17 3224
= 4535 4536
imp 21 4537
all 4538
+ 8 0
+ 5 2996
= 4540 4541
ind 21
+ 18 0
= 4544 1
= 18 25
= 1 727
refl 2996
law 4548
subst 4547 2996 1 3000 4549
refl 8
law 4551
subst 4546 1 2996 4550 4552
add0 8
law 4554
subst 4545 8 4541 4553 4555
mp 4542 4543 4556
+ 4076 6
= 4558 1
s 19
s 4485
= 4561 1
s 20
s 4483
= 4564 1
+ 17 9
+ 103 4161
= 4567 104
= 1 3238
subst 4569 3224 9 4212 3285
refl 4566
law 4571
subst 4568 9 3224 4570 4572
= 1 4567
addS 17 8
law 4575
subst 4574 4566 4563 4576 4572
subst 4565 4566 4536 4573 4577
= 4561 167
refl 4560
law 4580
subst 4579 19 20 715 4581
subst 4562 4563 4536 4578 4582
addS 18 1
law 4584
subst 4559 4560 4536 4583 4585
intro 4586
gen 4587
mp 4539 4557 4588
gen 4589
gen 4590
mp 24 4534 4591
intro 4592
+ 167 5
= 3224 4594
imp 14 4595
all 4596
= 2996 2
ind 14
+ 0 5
= 1 4600
refl 2
law 4602
subst 4601 2 1 4063 4603
subst 4041 1 2 4604 3000
mp 4598 4599 4605
= 4161 1
s 13
+ 6 17
= 1 4609
spec 11 1 715
spec 10 5 4611
refl 4594
law 4613
subst 4610 4594 4608 4612 4614
= 4161 167
refl 9
law 4617
subst 4616 8 13 715 4618
subst 4607 4608 4594 4615 4619
subst 3239 9 4594 4620 4212
intro 4621
gen 4622
mp 4597 4606 4623
gen 4624
mp 16 4593 4625
intro 4626
+ 6 167
s 3224
= 4628 4629
imp 10 4630
all 4631
+ 167 0
= 4633 2997
ind 10
+ 6 0
= 4636 1
subst 3188 1 2996 4550 3213
add0 167
law 4639
subst 4637 167 2997 4638 4640
mp 4634 4635 4641
+ 150 6
= 4643 1
s 7
s 3240
= 4646 1
s 9
s 4161
= 4649 167
refl 4648
law 4651
subst 4650 9 3224 4570 4652
= 4646 167
refl 4645
law 4655
subst 4654 7 9 715 4656
subst 4647 4648 4629 4653 4657
addS 6 1
law 4659
subst 4644 4645 4629 4658 4660
intro 4661
gen 4662
mp 4632 4642 4663
gen 4664
mp 12 4627 4665
intro 4666
+ 0 167
= 4668 167
imp 3 4669
all 4670
+ 0 0
= 4672 0
ind 3
add0 0
law 4675
mp 4673 4674 4676
+ 0 6
= 4678 1
s 2
s 4600
= 4681 167
refl 4680
law 4683
subst 4682 2 1 715 4684
addS 0 1
law 4686
subst 4679 4680 167 4685 4687
intro 4688
gen 4689
mp 4671 4677 4690
mp 4 4667 4691"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))) :=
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
