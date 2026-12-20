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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n4
+ 5 0
s 1
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 2
v n1
= 13 1
imp 14 2
s 7
+ 16 0
= 17 5
imp 18 3
all 19
imp 20 3
+ 7 0
v n2
= 22 23
imp 24 3
all 25
imp 26 3
* 7 13
s 28
= 17 29
imp 30 3
all 31
imp 32 3
* 0 29
+ 34 7
= 23 35
imp 36 3
all 37
imp 38 3
imp 39 3
imp 33 40
imp 41 3
s 23
+ 43 0
v n6
= 44 45
imp 46 3
all 47
imp 48 3
s 13
+ 50 0
v n3
* 43 52
s 53
= 51 54
imp 55 3
all 56
imp 57 3
* 0 54
+ 59 13
= 5 60
imp 61 3
all 62
imp 63 3
imp 64 3
imp 58 65
imp 66 3
v n9
* 13 68
s 69
+ 70 0
s 43
* 72 52
s 73
= 71 74
imp 75 3
all 76
imp 77 3
* 0 74
+ 79 69
= 5 80
imp 81 3
all 82
imp 83 3
imp 84 3
imp 78 85
imp 86 3
imp 67 87
imp 49 88
all 89
all 90
s 52
+ 92 0
s 5
* 94 13
s 95
= 93 96
imp 97 3
all 98
imp 99 3
* 0 96
+ 101 52
= 23 102
imp 103 3
all 104
imp 105 3
imp 106 3
imp 100 107
imp 108 3
imp 109 3
imp 91 110
imp 111 3
imp 112 3
imp 42 113
imp 114 3
imp 115 3
all 116
imp 117 3
imp 118 3
all 119
imp 120 3
+ 13 0
= 122 52
imp 123 3
all 124
imp 125 3
v n5
* 13 127
= 93 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 135 3
imp 121 136
imp 137 3
imp 138 3
all 139
imp 140 3
imp 27 141
imp 21 142
imp 143 3
imp 15 144
imp 145 3
imp 146 3
imp 12 147
imp 148 3
+ 52 0
= 150 13
imp 151 3
all 152
imp 153 3
imp 149 154
all 155
v n7
= 44 157
imp 158 3
all 159
imp 160 3
v n8
* 13 162
s 163
+ 164 0
= 165 74
imp 166 3
all 167
imp 168 3
+ 79 163
= 5 170
imp 171 3
all 172
imp 173 3
imp 174 3
imp 169 175
imp 176 3
imp 67 177
imp 161 178
all 179
all 180
s 127
* 182 13
s 183
= 93 184
imp 185 3
all 186
imp 187 3
* 0 184
+ 189 52
= 23 190
imp 191 3
all 192
imp 193 3
imp 194 3
imp 188 195
imp 196 3
imp 197 3
imp 181 198
imp 199 3
imp 200 3
imp 42 201
imp 202 3
imp 203 3
all 204
imp 205 3
imp 206 3
all 207
imp 208 3
= 122 23
imp 210 3
all 211
imp 212 3
imp 209 213
all 214
imp 156 215
imp 4 216
all 217
all 218
all 219"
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
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 232 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 400
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
imp 1394 562
imp 956 1579
imp 1578 1580
imp 945 1581
imp 1500 1582
all 1583
all 1584
all 1585
all 1586
all 1587
imp 1306 191
all 1589
imp 473 191
imp 391 1591
all 1592
all 1593
all 1594
all 1582
all 1596
all 1597
all 1598
all 1599
imp 1505 191
imp 505 191
imp 399 1525
all 1603
all 1604
imp 1605 436
imp 1606 89
imp 1607 89
imp 232 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 563 691
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 562 1621
imp 1622 89
imp 1623 89
imp 1616 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 499 1629
imp 1500 1630
imp 1631 89
imp 1602 1632
imp 1633 89
imp 1634 89
imp 1601 1635
imp 1636 89
imp 1637 89
all 1638
+ 395 1
= 1640 51
imp 1641 89
all 1642
imp 1643 89
imp 1644 191
= 217 395
imp 1646 89
all 1647
imp 1648 89
v n11
* 5 1650
s 1651
+ 1652 1
= 1653 258
imp 1654 89
all 1655
imp 1656 89
+ 263 1651
= 127 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
imp 251 1665
imp 399 1666
all 1667
all 1668
imp 1669 436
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
= 330 310
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 451 1685
imp 1686 89
imp 1687 89
imp 1680 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 387 1693
imp 1649 1694
imp 1695 89
imp 394 1696
imp 1697 89
imp 1698 89
imp 1645 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
hyp
spec 1336 112 1705
spec 1704 5 1706
imp 1644 393
imp 1507 393
imp 510 1666
all 1710
all 1711
imp 1712 547
imp 1713 89
imp 1714 89
imp 232 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
= 1557 310
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1556 1728
imp 1729 89
imp 1730 89
imp 1723 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 945 1736
imp 1649 1737
imp 1738 89
imp 1709 1739
imp 1740 89
imp 1741 89
imp 1708 1742
imp 1743 89
= 1501 17
imp 1745 89
all 1746
imp 1747 89
= 169 511
imp 1749 89
all 1750
imp 1751 89
imp 1752 1525
all 1753
all 1754
s 309
* 1756 5
s 1757
= 330 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 112
= 17 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1755 1772
imp 1773 89
imp 1774 89
imp 232 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 562
imp 1748 1784
imp 1744 1785
imp 945 1786
+ 309 1
= 1788 51
imp 1789 89
all 1790
imp 1791 89
imp 1792 505
= 127 0
imp 1794 505
= 217 309
imp 1796 89
all 1797
imp 1798 89
v n12
* 5 1800
s 1801
+ 1802 1
= 1803 258
imp 1804 89
all 1805
imp 1806 89
+ 263 1801
= 127 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 251 1815
imp 1445 1816
all 1817
all 1818
imp 1819 1541
imp 1820 89
imp 1821 89
imp 232 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 8 395
imp 1831 89
all 1832
imp 1833 89
+ 748 1
= 1835 401
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1830 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1487 1848
imp 1799 1849
imp 1850 89
imp 1795 1851
imp 1852 89
imp 1853 89
imp 1793 1854
imp 1855 89
imp 1680 1556
imp 956 1857
imp 1856 1858
imp 1487 1859
all 1860
= 304 395
imp 1862 89
all 1863
imp 1864 89
+ 400 1
= 1866 51
imp 1867 89
all 1868
imp 1869 89
imp 1870 505
= 252 0
imp 1872 505
= 217 400
imp 1874 89
all 1875
imp 1876 89
v n13
* 5 1878
s 1879
+ 1880 1
= 1881 258
imp 1882 89
all 1883
imp 1884 89
+ 263 1879
= 127 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 251 1893
imp 1445 1894
all 1895
all 1896
imp 1897 1541
imp 1898 89
imp 1899 89
imp 232 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
= 8 309
imp 1909 89
all 1910
imp 1911 89
+ 1756 1
= 1913 512
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 89
imp 1908 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1865 1926
imp 1877 1927
imp 1928 89
imp 1873 1929
imp 1930 89
imp 1931 89
imp 1871 1932
imp 1933 89
imp 399 1816
all 1935
all 1936
imp 1937 436
imp 1938 89
imp 1939 89
imp 232 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1834
imp 956 1949
imp 1934 1950
imp 1865 1951
all 1952
all 1953
+ 511 1
= 1955 51
imp 1956 89
all 1957
imp 1958 89
imp 1959 505
= 217 511
imp 1961 89
all 1962
imp 1963 89
v n14
* 5 1965
s 1966
+ 1967 1
= 1968 258
imp 1969 89
all 1970
imp 1971 89
+ 263 1966
= 127 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 251 1980
imp 1445 1981
all 1982
all 1983
imp 1984 1541
imp 1985 89
imp 1986 89
imp 232 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
= 1557 1510
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1556 2000
imp 2001 89
imp 2002 89
imp 1995 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 945 2008
imp 1964 2009
imp 2010 89
imp 1508 2011
imp 2012 89
imp 2013 89
imp 1960 2014
imp 2015 89
imp 399 1894
all 2017
all 2018
imp 2019 436
imp 2020 89
imp 2021 89
imp 232 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 562
imp 956 2031
imp 2016 2032
imp 945 2033
all 2034
all 2035
all 2036
spec 1599 127 1705
spec 2037 17 2038
spec 1954 1 2039
spec 1861 112 2040
spec 1787 5 2041
= 0 17
imp 2043 89
= 2 112
imp 2045 89
all 2046
imp 2047 89
= 0 1
imp 2049 89
imp 2050 308
imp 97 2051
spec 210 0 1705
spec 2052 17 2053
spec 97 17 1705
mp 2048 2054 2055
refl 0
law 2057
subst 191 0 17 1705 2058
mp 505 1705 2059
intro 2060
mp 2044 2056 2061
mp 499 2042 2062
mp 1637 2063 1705
imp 1507 191
imp 1680 1731
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 945 2070
imp 1649 2071
imp 2072 89
imp 2065 2073
imp 2074 89
imp 2075 89
imp 1645 2076
imp 2077 89
= 1501 5
imp 2079 89
all 2080
imp 2081 89
imp 2078 2082
spec 2083 1 1705
mp 1637 2084 1705
mp 1117 2064 2085
mp 1475 2086 1705
mp 956 1705 2087
intro 2088
gen 2089
mp 1639 1707 2090
intro 2091
dne 2092
intro 2093
gen 2094
intro 2095
intro 2096
gen 2097
gen 2098
gen 2099
intro 2100
imp 1505 89
imp 1644 1507
imp 1794 1507
imp 1752 1666
all 2105
all 2106
imp 2107 1772
imp 2108 89
imp 2109 89
imp 232 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
= 1835 310
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 1834 2123
imp 2124 89
imp 2125 89
imp 2118 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1487 2131
imp 1649 2132
imp 2133 89
imp 2104 2134
imp 2135 89
imp 2136 89
imp 2103 2137
imp 2138 89
= 113 127
imp 2140 89
all 2141
imp 2142 89
imp 510 1525
all 2144
all 2145
imp 2146 547
imp 2147 89
imp 2148 89
imp 232 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 1556
imp 2143 2158
imp 2139 2159
imp 1487 2160
imp 1649 2161
imp 1792 1794
imp 1872 1794
= 169 1509
imp 2165 89
all 2166
imp 2167 89
imp 2168 1816
all 2169
all 2170
s 400
* 2172 5
s 2173
= 330 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 112
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
imp 2187 89
imp 2171 2188
imp 2189 89
imp 2190 89
imp 232 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
= 1913 401
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 1912 2204
imp 2205 89
imp 2206 89
imp 2199 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 1865 2212
imp 1799 2213
imp 2214 89
imp 2164 2215
imp 2216 89
imp 2217 89
imp 2163 2218
imp 2219 89
= 25 252
imp 2221 89
all 2222
imp 2223 89
imp 1680 1834
imp 2224 2225
imp 2220 2226
imp 1865 2227
imp 1799 2228
all 2229
= 304 309
imp 2231 89
all 2232
imp 2233 89
= 395 0
imp 2235 505
= 8 400
imp 2237 89
all 2238
imp 2239 89
+ 2172 1
= 2241 512
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 1908 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2234 2254
imp 1877 2255
imp 2256 89
imp 2236 2257
imp 2258 89
imp 2259 89
imp 1871 2260
imp 2261 89
imp 1948 1912
imp 956 2263
imp 2262 2264
imp 2234 2265
imp 1877 2266
all 2267
all 2268
imp 1964 2034
all 2270
all 2271
all 2272
spec 1587 127 1705
spec 2273 112 2274
spec 2269 17 2275
spec 2230 5 2276
spec 2162 1 2277
= 1640 5
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
= 7 395
imp 2284 89
all 2285
imp 2286 89
imp 2283 2287
spec 486 127 1705
spec 2288 51 2289
mp 2102 2290 1705
mp 1500 2278 2291
mp 945 2292 1705
mp 1578 2293 1705
mp 956 2294 1705
mp 1394 2295 1705
mp 562 1705 2296
intro 2297
= 1 5
imp 236 527
all 2300
all 2301
imp 2302 343
imp 2303 89
imp 2304 89
imp 232 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 236 1525
all 2314
all 2315
imp 2316 343
imp 2317 89
imp 2318 89
imp 232 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 721
spec 723 127 1705
spec 2328 1 2329
imp 1069 1525
all 2331
all 2332
* 329 5
s 2334
= 563 2335
imp 2336 89
all 2337
imp 2338 89
* 1 2335
+ 2340 127
= 17 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
imp 2348 89
imp 2333 2349
imp 2350 89
imp 2351 89
imp 232 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
= 25 0
imp 2361 89
all 2362
imp 2363 89
spec 1589 5 1705
imp 1794 191
imp 1680 2126
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 1487 2371
imp 1649 2372
imp 2373 89
imp 2366 2374
imp 2375 89
imp 2376 89
imp 1645 2377
imp 2378 89
imp 2379 191
imp 1644 2380
imp 1792 191
= 330 401
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 451 2387
imp 2388 89
imp 2389 89
imp 1948 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 387 2395
imp 1799 2396
imp 2397 89
imp 394 2398
imp 2399 89
imp 2400 89
imp 2382 2401
imp 2402 89
imp 2403 191
imp 1792 2404
all 2405
spec 1594 127 1705
spec 2406 112 2407
spec 2381 17 2408
mp 1505 2409 1705
mp 1578 2410 1705
subst 121 17 0 2411 1705
mp 2364 2365 2412
subst 2360 5 0 2413 1705
mp 2313 2330 2414
refl 1
law 2416
subst 2299 1 51 2415 2417
subst 1556 51 1 2418 1705
mp 562 1705 2419
intro 2420
mp 2102 2298 2421
intro 2422
dne 2423
intro 2424
intro 2425
intro 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
gen 2432
mp 1600 2101 2433
intro 2434
mp 392 1705 1705
intro 2436
intro 2437
mp 472 1705 2438
intro 2439
dne 2440
mp 391 2441 1705
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
mp 1595 2435 2447
intro 2448
spec 214 1 1705
spec 213 0 2450
mp 1306 2451 1705
spec 97 1 1705
mp 97 2452 2453
intro 2454
gen 2455
mp 1590 2449 2456
intro 2457
imp 2379 2371
imp 1487 2459
imp 1649 2460
imp 2403 2395
imp 387 2462
imp 1799 2463
all 2464
spec 478 127 1705
spec 2465 112 2466
spec 2461 17 2467
mp 1500 2468 1705
mp 945 2469 1705
mp 1578 2470 1705
= 128 17
imp 2472 89
all 2473
imp 2474 89
imp 108 1117
imp 2475 2476
all 2477
spec 125 5 1705
spec 2478 1 2479
spec 123 127 2480
imp 2146 1363
imp 2482 89
imp 2483 89
imp 232 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 128 252
imp 2493 89
all 2494
imp 2495 89
imp 1445 1666
all 2497
all 2498
= 1557 1450
imp 2500 89
all 2501
imp 2502 89
+ 1455 252
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 2499 2512
imp 2513 89
imp 2514 89
imp 232 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2118 121
imp 2523 2524
imp 2496 2525
imp 2234 2526
= 304 400
imp 2528 89
all 2529
imp 2530 89
= 1501 395
imp 2532 89
all 2533
imp 2534 89
imp 1752 1816
all 2536
all 2537
= 563 1758
imp 2539 89
all 2540
imp 2541 89
+ 1763 127
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 2550 89
imp 2538 2551
imp 2552 89
imp 2553 89
imp 232 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2199 108
imp 2562 2563
imp 2535 2564
imp 2531 2565
all 2566
= 304 511
imp 2568 89
all 2569
imp 2570 89
= 1640 112
imp 2572 89
all 2573
imp 2574 89
imp 2168 1894
all 2576
all 2577
= 563 2174
imp 2579 89
all 2580
imp 2581 89
+ 2179 127
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 2578 2591
imp 2592 89
imp 2593 89
imp 232 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 510 1894
all 2603
all 2604
imp 2605 547
imp 2606 89
imp 2607 89
imp 232 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 108
imp 2602 2617
imp 2575 2618
imp 2571 2619
all 2620
all 2621
= 304 1509
imp 2623 89
all 2624
imp 2625 89
imp 1984 1464
imp 2627 89
imp 2628 89
imp 232 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 510 1981
all 2638
all 2639
imp 2640 547
imp 2641 89
imp 2642 89
imp 232 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 108
imp 2637 2652
imp 132 2653
imp 2626 2654
all 2655
all 2656
all 2657
spec 1495 252 1705
spec 2658 17 2659
spec 2622 112 2660
spec 2567 5 2661
spec 2527 1 2662
= 304 216
imp 2664 89
all 2665
imp 2666 89
imp 1253 308
imp 2667 2668
imp 108 308
imp 387 2670
all 2671
spec 125 51 1705
spec 2672 216 2673
spec 2669 252 2674
spec 102 51 1705
mp 2667 2675 2676
mp 1649 2677 1705
mp 1865 2663 2678
mp 2143 2679 1705
mp 2492 2680 1705
mp 1552 2681 1705
mp 108 2481 2682
mp 1556 2683 1705
intro 2684
mp 1561 1705 1705
intro 2686
intro 2687
mp 1563 1705 2688
intro 2689
dne 2690
mp 1561 2685 2691
intro 2692
mp 1556 1705 1705
intro 2694
intro 2695
mp 1563 1705 2696
intro 2697
dne 2698
mp 1556 2693 2699
intro 2700
mp 1564 1705 1705
intro 2702
intro 2703
mp 1566 1705 2704
intro 2705
dne 2706
mp 1564 2701 2707
intro 2708
mp 1552 1705 1705
intro 2710
intro 2711
mp 1566 1705 2712
intro 2713
dne 2714
mp 1552 2709 2715
intro 2716
mp 1567 2717 1705
mp 2224 1705 2718
intro 2719
gen 2720
mp 1569 2471 2721
intro 2722
dne 2723
intro 2724
intro 2725
intro 2726
intro 2727
intro 2728
gen 2729
gen 2730
gen 2731
gen 2732
gen 2733
mp 1588 2458 2734
intro 2735
= 882 5
imp 2737 89
all 2738
imp 2739 89
imp 192 121
imp 2740 2741
spec 1344 5 1705
spec 2742 1 2743
= 1501 127
imp 2745 89
all 2746
imp 2747 89
= 1557 1758
imp 2749 89
all 2750
imp 2751 89
+ 1763 252
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 1755 2761
imp 2762 89
imp 2763 89
imp 232 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 1552 2740
imp 2772 2773
imp 2748 2774
= 1640 252
imp 2776 89
all 2777
imp 2778 89
imp 2168 1666
all 2780
all 2781
imp 2782 2591
imp 2783 89
imp 2784 89
imp 232 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2118 1341
imp 2793 2794
imp 2779 2795
all 2796
= 1788 112
imp 2798 89
all 2799
imp 2800 89
= 169 1650
imp 2802 89
all 2803
imp 2804 89
imp 2805 1816
all 2806
all 2807
s 511
* 2809 5
s 2810
= 563 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 127
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2808 2825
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
imp 510 1816
all 2837
all 2838
imp 2839 547
imp 2840 89
imp 2841 89
imp 232 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 1341
imp 2836 2851
imp 2801 2852
all 2853
all 2854
imp 1897 1464
imp 2856 89
imp 2857 89
imp 232 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2616 1341
imp 2866 2867
imp 132 2868
all 2869
all 2870
all 2871
spec 1482 127 1705
spec 2872 112 2873
spec 2855 17 2874
spec 2797 5 2875
spec 2775 1 2876
mp 132 2877 1705
mp 1475 2878 1705
mp 558 2879 1705
mp 1341 2744 2880
imp 308 2050
spec 189 0 1705
spec 2882 1 2883
imp 1552 308
imp 1680 308
all 2886
spec 835 127 1705
mp 1487 2888 1705
spec 2887 17 2889
spec 2885 1 2890
mp 558 2891 1705
mp 308 2884 2892
subst 2299 1 0 1705 2417
mp 2049 2893 2894
intro 2895
mp 192 2881 2896
intro 2897
intro 2898
intro 2899
intro 2900
gen 2901
gen 2902
gen 2903
gen 2904
gen 2905
mp 1496 2736 2906
intro 2907
imp 1680 89
all 2909
imp 1948 89
all 2911
imp 2912 89
spec 1349 252 1705
spec 2913 1 2914
* 127 1
= 2916 112
imp 2917 89
all 2918
imp 2919 89
* 252 1
= 2921 5
imp 2922 89
all 2923
imp 2924 89
imp 2107 2761
imp 2926 89
imp 2927 89
imp 232 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
* 395 112
s 2937
+ 2938 1
= 2939 1758
imp 2940 89
all 2941
imp 2942 89
+ 1763 2937
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
imp 2951 89
imp 2107 2952
imp 2953 89
imp 2954 89
imp 232 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
* 309 127
s 2964
+ 2965 1
= 2966 2174
imp 2967 89
all 2968
imp 2969 89
+ 2179 2964
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 2171 2979
imp 2980 89
imp 2981 89
imp 232 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
* 127 5
= 2991 1
imp 2199 2992
imp 2990 2993
imp 2805 1894
all 2995
all 2996
imp 2997 2825
imp 2998 89
imp 2999 89
imp 232 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
= 330 2811
imp 3009 89
all 3010
imp 3011 89
+ 2816 112
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 2997 3021
imp 3022 89
imp 3023 89
imp 232 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 104
imp 3008 3033
all 3034
imp 2640 1363
imp 3036 89
imp 3037 89
imp 232 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 2651 104
imp 3046 3047
all 3048
all 3049
spec 1379 395 1705
spec 3050 127 3051
spec 3035 882 3052
spec 2994 17 3053
imp 1069 1816
all 3055
all 3056
= 2966 2335
imp 3058 89
all 3059
imp 3060 89
+ 2340 2964
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 3057 3070
imp 3071 89
imp 3072 89
imp 232 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
+ 1650 309
= 169 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 1816
all 3087
all 3088
* 309 112
s 3090
+ 3091 1
+ 511 252
s 3093
* 3094 5
s 3095
= 3092 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 3090
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
imp 3109 89
imp 3089 3110
imp 3111 89
imp 3112 89
imp 232 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 2850 3121
+ 1800 395
= 169 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 1894
all 3128
all 3129
* 400 112
s 3131
+ 3132 1
+ 1509 127
s 3134
* 3135 5
s 3136
= 3133 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 3131
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
imp 3150 89
imp 3130 3151
imp 3152 89
imp 3153 89
imp 232 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2030 3162
all 3163
= 1835 2174
imp 3165 89
all 3166
imp 3167 89
+ 2179 395
= 17 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3168 3174
imp 3175 89
imp 3176 89
imp 2782 3177
imp 3178 89
imp 3179 89
imp 232 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 2808 3021
imp 3189 89
imp 3190 89
imp 232 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 399 1981
all 3200
all 3201
imp 3202 436
imp 3203 89
imp 3204 89
imp 232 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
+ 1878 395
= 169 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 1981
all 3219
all 3220
+ 1650 127
s 3222
* 3223 5
s 3224
= 1405 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 1403
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
imp 3221 3239
imp 3240 89
imp 3241 89
imp 232 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3213 3250
all 3251
all 3252
imp 3199 3253
v n15
* 5 3255
s 3256
+ 3257 1
= 3258 258
imp 3259 89
all 3260
imp 3261 89
+ 263 3256
= 127 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 251 3270
imp 399 3271
all 3272
all 3273
imp 3274 436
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
imp 1399 3271
all 3286
all 3287
imp 3288 1423
imp 3289 89
imp 3290 89
imp 232 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3285 3299
all 3300
all 3301
imp 2030 3302
all 3303
spec 1440 395 1705
spec 3304 252 3305
spec 3254 112 3306
mp 3188 3307 1705
spec 3164 5 3308
spec 3122 1 3309
mp 1680 3310 1705
subst 3081 1037 127 1705 3311
mp 2963 3054 3312
mp 2936 3313 1705
= 882 882
= 2916 2991
imp 3316 89
spec 3317 1 1705
refl 882
law 3319
mp 3315 3318 3320
intro 3321
subst 2925 882 17 3314 3322
mp 2920 1705 3323
intro 3324
gen 3325
mp 2910 2915 3326
intro 3327
dne 3328
mp 886 1705 3329
intro 3330
gen 3331
mp 131 1705 3332
intro 3333
dne 3334
intro 3335
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
gen 3341
gen 3342
mp 1483 2908 3343
intro 3344
imp 752 527
all 3346
all 3347
imp 3348 772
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
+ 400 748
= 169 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 527
all 3365
all 3366
+ 395 420
s 3368
* 3369 5
s 3370
= 1405 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 1403
= 17 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 3384 89
imp 3367 3385
imp 3386 89
imp 3387 89
imp 232 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3359 3396
all 3397
imp 1436 3398
all 3399
imp 236 416
all 3401
all 3402
imp 3403 343
imp 3404 89
imp 3405 89
imp 232 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
+ 309 0
= 169 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 416
all 3420
all 3421
* 127 112
s 3423
+ 3424 1
+ 252 0
s 3426
* 3427 5
s 3428
= 3425 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 3423
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3422 3443
imp 3444 89
imp 3445 89
imp 232 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3414 3454
all 3455
ind 1436
+ 400 0
= 169 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 527
all 3463
all 3464
+ 395 0
s 3466
* 3467 5
s 3468
= 330 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 112
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 3465 3483
imp 3484 89
imp 3485 89
imp 232 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 1 69
= 70 17
imp 2313 721
spec 723 112 1705
spec 3497 1 3498
mp 3414 3499 1705
subst 2299 1 51 3500 2417
spec 53 5 1705
subst 3496 51 1 3501 3502
refl 59
law 3504
subst 3495 59 5 3503 3505
imp 1069 527
all 3507
all 3508
= 1557 2335
imp 3510 89
all 3511
imp 3512 89
+ 2340 252
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 3509 3522
imp 3523 89
imp 3524 89
imp 232 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
+ 17 0
+ 112 0
= 1 3535
add0 17
law 3537
refl 3534
law 3539
subst 3536 3534 17 3538 3540
subst 3533 17 3534 3541 1705
subst 3494 5 59 3506 3542
intro 3543
gen 3544
mp 3456 3457 3545
* 1 252
= 5 3547
imp 3548 89
imp 2157 3549
imp 3550 89
imp 3551 89
all 3552
= 169 1756
imp 3554 89
all 3555
imp 3556 89
imp 3557 1525
all 3558
all 3559
s 531
* 3561 5
s 3562
= 330 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 112
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3560 3577
imp 3578 89
imp 3579 89
imp 232 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 2499 1541
imp 3589 89
imp 3590 89
imp 232 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
* 1 395
= 5 3600
imp 3601 89
imp 3599 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3588 3607
imp 752 1666
all 3609
all 3610
imp 3611 772
imp 3612 89
imp 3613 89
imp 232 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
* 1 309
= 5 3623
imp 3624 89
imp 2850 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3622 3630
all 3631
spec 808 127 1705
spec 3632 5 3633
spec 3608 1 3634
mp 3359 3635 1705
+ 511 1756
= 169 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 1525
all 3642
all 3643
* 395 127
s 3645
+ 3646 1
+ 309 531
s 3648
* 3649 5
s 3650
= 3647 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 3645
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3644 3665
imp 3666 89
imp 3667 89
imp 232 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
+ 1509 2172
= 169 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 1666
all 3682
all 3683
s 3360
* 3685 5
s 3686
= 330 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 112
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
imp 3700 89
imp 3684 3701
imp 3702 89
imp 3703 89
imp 232 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
* 882 252
* 2991 395
= 3714 1
* 112 3547
* 127 691
= 3717 2916
= 1 17
refl 5
law 3720
subst 3719 5 3547 1705 3721
refl 3716
law 3723
subst 3718 3547 5 3722 3724
* 1 1219
= 1 3717
= 3717 1
* 798 252
* 452 1
* 5 2916
= 3730 3731
spec 86 1 1705
spec 85 112 3733
spec 3732 252 3734
= 3714 3600
* 1 127
= 2916 3737
spec 66 112 1705
spec 3738 1 3739
refl 3713
law 3741
subst 3736 882 798 3740 3742
= 1 3714
* 2991 1
* 127 59
= 3745 3746
* 252 5
* 3748 1
* 252 59
= 3749 3750
all 3751
spec 86 112 1705
spec 3752 1 3753
spec 3747 252 3754
subst 3744 3713 3716 3755 3742
subst 3728 3713 3729 3743 3756
subst 3728 3729 3726 3735 3757
subst 3727 3716 3726 3758 3724
subst 3715 3729 3726 3735 3743
subst 3715 3726 3716 3759 3760
subst 3715 3716 148 3725 3761
imp 1069 1666
all 3763
all 3764
* 2964 511
s 3766
+ 3767 1
= 3768 2335
imp 3769 89
all 3770
imp 3771 89
+ 2340 3766
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
imp 3780 89
imp 3765 3781
imp 3782 89
imp 3783 89
imp 232 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
s 133
+ 127 168
+ 252 112
s 3795
= 3796 1
+ 17 127
+ 51 3798
+ 252 329
= 1 3800
= 3800 1
+ 51 17
+ 127 3803
+ 51 112
+ 252 3805
= 3806 1
+ 51 133
+ 51 3795
= 3809 304
+ 1 252
= 1501 3811
spec 15 127 1705
spec 3812 17 3813
refl 3808
law 3815
subst 3810 133 3798 3814 3816
+ 252 304
+ 51 1501
= 3818 3819
+ 395 8
+ 5 1640
= 3821 3822
all 3823
spec 34 127 1705
spec 3824 51 3825
spec 3820 17 3826
subst 3807 3808 3799 3817 3827
= 3800 1501
= 329 1
+ 17 51
+ 1 112
= 113 3832
spec 15 17 1705
spec 3833 51 3834
+ 112 51
= 1 3836
= 3836 1
s 3534
s 3535
= 3840 193
refl 3839
law 3842
subst 3841 3534 17 3538 3843
addS 17 0
law 3845
subst 3838 3839 168 3844 3846
refl 3831
law 3848
subst 3837 3831 168 3847 3849
subst 3830 3831 3803 3835 3850
refl 3794
law 3852
subst 3829 168 3803 3851 3853
subst 3802 3804 3799 3828 3854
subst 3801 3794 3799 3855 3853
+ 3798 51
+ 112 252
+ 3858 51
= 3859 1
+ 51 127
+ 17 3861
+ 112 304
+ 51 113
= 3863 3864
+ 127 8
+ 5 128
= 3866 3867
all 3868
spec 34 17 1705
spec 3869 51 3870
spec 3865 127 3871
+ 127 51
+ 17 3873
+ 252 51
+ 112 3875
= 3876 113
spec 3812 51 3813
refl 3874
law 3879
subst 3877 3873 3861 3878 3880
+ 3858 1
+ 112 1501
= 3882 3883
+ 127 5
+ 3885 1
= 3886 3866
all 3887
spec 23 17 1705
spec 3888 127 3889
spec 3884 51 3890
subst 3860 3874 3862 3881 3891
subst 3860 3862 3799 3872 3892
s 3798
= 1 3859
+ 3798 0
s 3896
+ 3858 0
s 3898
= 3899 193
add0 3798
law 3901
refl 3897
law 3903
subst 3900 3896 3798 3902 3904
addS 3798 0
law 3906
subst 3860 3897 3894 3905 3907
refl 3857
law 3909
subst 3895 3857 3894 3908 3910
= 3796 193
refl 3793
law 3913
subst 3912 133 3798 3814 3914
subst 3797 3894 3857 3911 3915
subst 3797 3857 3799 3893 3916
subst 3797 3799 3794 3856 3917
+ 511 309
= 169 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 1525
all 3924
all 3925
+ 309 252
s 3927
* 3928 5
s 3929
= 2939 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 2937
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
imp 3943 89
imp 3926 3944
imp 3945 89
imp 3946 89
imp 232 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
+ 1509 400
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 1666
all 3961
all 3962
s 1395
* 3964 5
s 3965
= 330 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 112
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 89
imp 3963 3980
imp 3981 89
imp 3982 89
imp 232 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
s 3956
= 169 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 1666
all 3997
all 3998
* 112 511
s 4000
+ 4001 1
s 3964
* 4003 5
s 4004
= 4002 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 4000
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
imp 4018 89
imp 3999 4019
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3991 4030
imp 752 1816
all 4032
all 4033
* 112 1509
s 4035
+ 4036 1
= 4037 758
imp 4038 89
all 4039
imp 4040 89
+ 763 4035
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
imp 4034 4050
imp 4051 89
imp 4052 89
imp 232 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 1948 4061
all 4062
spec 1248 252 1705
spec 4063 133 4064
spec 4031 882 4065
= 3092 3966
imp 4067 89
all 4068
imp 4069 89
+ 3971 3090
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
imp 4078 89
imp 3963 4079
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3599 4090
spec 4091 1 1705
mp 2157 4092 1705
mp 3955 4066 4093
subst 3792 3793 3794 3918 4094
subst 3712 3713 148 3762 4095
intro 4096
mp 3548 1705 1705
intro 4098
intro 4099
mp 3550 1705 4100
intro 4101
dne 4102
mp 3548 4097 4103
intro 4104
mp 2157 1705 1705
intro 4106
intro 4107
mp 3550 1705 4108
intro 4109
dne 4110
mp 2157 4105 4111
intro 4112
mp 3551 4113 1705
mp 3676 1705 4114
intro 4115
gen 4116
mp 3553 3636 4117
intro 4118
dne 4119
intro 4120
gen 4121
intro 4122
gen 4123
mp 3400 3546 4124
intro 4125
gen 4126
gen 4127
gen 4128
mp 1441 3345 4129
intro 4130
imp 3557 416
all 4132
all 4133
= 563 3563
imp 4135 89
all 4136
imp 4137 89
+ 3568 127
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
imp 4134 4147
imp 4148 89
imp 4149 89
imp 232 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4134 3577
imp 4159 89
imp 4160 89
imp 232 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 104
imp 4158 4170
all 4171
all 4172
imp 1378 4173
all 4174
= 563 219
imp 4176 89
all 4177
imp 4178 89
+ 224 127
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 328 4188
imp 4189 89
imp 4190 89
imp 232 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 354 104
imp 4199 4200
all 4201
all 4202
ind 1378
= 17 1
imp 3414 721
spec 723 17 1705
spec 4206 1 4207
mp 354 4208 1705
subst 2299 1 51 4209 2417
spec 4206 5 4207
mp 4199 4211 1705
subst 4205 51 1 4210 4212
intro 4213
intro 4214
gen 4215
gen 4216
mp 4203 4204 4217
imp 1448 1541
imp 4219 89
imp 4220 89
imp 232 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
= 17 3737
imp 4230 89
imp 4229 4231
imp 4232 89
imp 4233 89
all 4234
= 169 2172
imp 4236 89
all 4237
imp 4238 89
imp 4239 527
all 4240
all 4241
s 748
* 4243 5
s 4244
= 330 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 112
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
imp 4258 89
imp 4242 4259
imp 4260 89
imp 4261 89
imp 232 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 1783 3549
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4270 4275
imp 752 1525
all 4277
all 4278
imp 4279 772
imp 4280 89
imp 4281 89
imp 232 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 1723 3602
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4290 4295
all 4296
spec 808 112 1705
spec 4297 17 4298
spec 4276 5 4299
mp 4158 4300 1705
= 17 3547
imp 4302 89
imp 1783 4303
imp 4304 89
imp 4305 89
all 4306
= 563 4245
imp 4308 89
all 4309
imp 4310 89
+ 4250 127
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 4242 4320
imp 4321 89
imp 4322 89
imp 232 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
= 169 2809
imp 4332 89
all 4333
imp 4334 89
imp 4335 1525
all 4336
all 4337
s 1756
* 4339 5
s 4340
= 330 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 112
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 89
imp 4338 4355
imp 4356 89
imp 4357 89
imp 232 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 2782 2188
imp 4367 89
imp 4368 89
imp 232 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 3602
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4366 4382
spec 3632 112 3633
spec 4383 5 4384
mp 4331 4385 1705
= 112 17
= 127 1
* 17 395
= 4389 1
= 1 112
mp 4302 1705 1705
intro 4392
intro 4393
mp 4304 1705 4394
intro 4395
dne 4396
refl 17
law 4398
subst 4391 17 3547 4397 4399
= 4389 3600
imp 1755 2551
imp 4402 89
imp 4403 89
imp 232 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 1557 2174
imp 4413 89
all 4414
imp 4415 89
+ 2179 252
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
imp 4424 89
imp 2782 4425
imp 4426 89
imp 4427 89
imp 232 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4377 4205
imp 4436 4437
imp 3199 104
imp 2836 4439
all 4440
spec 4441 5 1705
spec 4438 1 4442
= 112 253
imp 4444 89
imp 4412 4445
mp 4412 1705 1705
intro 4447
intro 4448
mp 4446 1705 4449
intro 4450
dne 4451
mp 4412 4443 4452
mp 1783 1705 1705
intro 4454
intro 4455
mp 4304 1705 4456
intro 4457
dne 4458
mp 1783 4453 4459
refl 253
law 4461
subst 4401 5 1 4460 4462
subst 4390 3547 17 4400 4463
mp 4444 1705 1705
intro 4465
intro 4466
mp 4446 1705 4467
intro 4468
dne 4469
subst 4388 253 17 4464 4470
mp 4387 1705 4471
intro 4472
gen 4473
mp 4307 4386 4474
intro 4475
dne 4476
mp 37 1705 4477
intro 4478
gen 4479
mp 4235 4301 4480
intro 4481
dne 4482
intro 4483
intro 4484
gen 4485
gen 4486
intro 4487
gen 4488
mp 4175 4218 4489
gen 4490
mp 1380 4131 4491
intro 4492
imp 783 89
all 4494
imp 4495 89
imp 1348 4496
all 4497
imp 720 89
all 4499
imp 4500 89
ind 1348
spec 4499 51 1705
spec 287 1 1705
mp 287 4503 4504
intro 4505
mp 4501 4502 4506
imp 4169 89
all 4508
imp 4509 89
* 1 17
spec 4508 4511 1705
* 112 395
s 4513
+ 4514 1
= 4515 3563
imp 4516 89
all 4517
imp 4518 89
+ 3568 4513
= 17 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 89
imp 4134 4528
imp 4529 89
imp 4530 89
imp 232 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 797 4539
* 112 309
s 4541
+ 4542 1
= 4543 758
imp 4544 89
all 4545
imp 4546 89
+ 763 4541
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 89
imp 3348 4556
imp 4557 89
imp 4558 89
imp 232 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 1394 4567
all 4568
spec 1248 17 1705
spec 4569 5 4570
spec 4540 1 4571
mp 831 4572 1705
mp 1245 4512 4573
intro 4574
mp 4510 1705 4575
intro 4576
gen 4577
mp 1347 1705 4578
intro 4579
dne 4580
intro 4581
gen 4582
mp 4498 4507 4583
gen 4584
mp 1350 4493 4585
intro 4586
+ 148 1
= 4588 17
imp 4589 89
all 4590
imp 4591 89
= 113 148
imp 4593 89
all 4594
imp 4595 89
= 128 146
imp 4597 89
all 4598
imp 4599 89
= 147 5
imp 4601 89
all 4602
imp 4603 89
imp 4604 1117
imp 4600 4605
imp 108 2082
imp 1748 4607
all 4608
spec 125 17 1705
spec 4609 70 4610
spec 4606 5 4611
= 128 2991
imp 4613 89
all 4614
imp 4615 89
imp 308 4616
spec 903 17 1705
spec 4617 1 4618
spec 2052 1 2053
mp 97 4620 2453
subst 191 0 1 1705 2058
mp 191 1705 4622
intro 4623
mp 2050 4621 4624
mp 308 4619 4625
mp 4596 4612 4626
= 148 1
imp 4628 4604
spec 110 70 1705
spec 4629 5 4630
mp 1338 4631 1705
mp 4592 4627 4632
intro 4633
* 17 0
mul0 17
law 4636
= 148 882
refl 70
law 4639
subst 4638 1 0 1705 4640
subst 4628 4635 0 4637 4641
= 1 148
subst 4643 70 5 1705 4640
subst 4205 70 0 4642 4644
mp 393 1705 4645
intro 4646
mp 192 4634 4647
mp 117 1705 4648
intro 4649
gen 4650
mp 1340 1705 4651
intro 4652
dne 4653
intro 4654
intro 4655
gen 4656
gen 4657
mp 1345 4587 4658
intro 4659
imp 296 89
spec 198 1 1705
mp 192 4662 1705
imp 503 191
imp 1394 571
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 499 4669
imp 495 4670
imp 4671 89
imp 1602 4672
imp 4673 89
imp 4674 89
imp 4664 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
= 330 691
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 451 4685
imp 4686 89
imp 4687 89
imp 1616 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 387 4693
imp 1500 4694
imp 4695 89
imp 394 4696
imp 4697 89
imp 4698 89
imp 1601 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
subst 3719 5 193 1705 3721
= 1265 691
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 1263 4710
imp 4711 89
imp 4712 89
imp 1616 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1259 4718
imp 1500 4719
imp 4720 89
imp 1255 4721
imp 4722 89
imp 4723 89
imp 1601 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
spec 1291 17 1705
imp 391 89
imp 1117 89
= 7 127
imp 4733 89
all 4734
imp 4735 89
imp 4732 4736
spec 486 17 1705
spec 4737 51 4738
mp 4731 4739 1705
mp 383 4730 4740
spec 4729 1 4741
subst 4704 193 5 4705 4742
mp 4680 1705 4743
intro 4744
gen 4745
mp 196 4663 4746
intro 4747
dne 4748
mp 1335 1705 4749
intro 4750
spec 1333 0 1705
imp 391 297
imp 3414 863
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 308 4758
imp 383 4759
imp 4760 89
imp 299 4761
imp 4762 89
imp 4763 89
imp 4753 4764
imp 4765 89
spec 1328 5 1705
subst 4766 0 1 2894 4767
mp 376 4752 4768
intro 4769
mp 1335 1705 4770
intro 4771
mp 192 4751 4772
intro 4773
dne 4774
mp 1335 1705 4775
intro 4776
imp 391 4766
spec 1331 5 1705
spec 4778 1 4779
mp 296 4780 1705
mp 376 4752 4781
intro 4782
mp 1335 1705 4783
intro 4784
mp 4661 4777 4785
intro 4786
dne 4787
gen 4788
gen 4789
mp 1337 4660 4790
intro 4791
intro 2058
mp 298 1705 4793
mp 299 1705 4793
= 217 51
imp 4796 89
all 4797
imp 4798 89
spec 181 51 1705
imp 121 1253
imp 383 4801
imp 108 1253
imp 303 4803
all 4804
spec 125 216 1705
spec 4805 5 4806
spec 4802 51 4807
mp 303 4808 1705
mp 296 4809 1705
mp 4799 4800 4810
intro 4811
dne 4812
intro 4813
intro 4814
mp 370 4795 4815
intro 4816
mp 373 4794 4817
intro 4818
intro 4819
gen 4820
gen 4821
mp 1332 4792 4822
intro 4823
mp 1297 1705 4793
mp 1298 1705 4793
spec 181 0 1705
= 2 0
imp 4828 89
all 4829
imp 4830 89
imp 97 308
imp 1302 4832
spec 2672 0 2673
spec 4833 0 4834
mp 1302 4835 1705
spec 92 0 1705
mp 4831 4836 4837
mp 1302 4827 4838
intro 4839
dne 4840
intro 4841
intro 4842
mp 1322 4826 4843
intro 4844
mp 1325 4825 4845
intro 4846
gen 4847
mp 1329 4824 4848
intro 4849
s 6
= 4851 0
imp 4852 191
= 304 256
imp 4854 89
all 4855
imp 4856 89
= 8 1264
imp 4858 89
all 4859
imp 4860 89
s 1264
+ 4862 1
= 4863 452
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
imp 4870 89
imp 447 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4857 4876
imp 383 4877
imp 4878 89
imp 4853 4879
imp 4880 89
imp 4881 89
imp 392 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 1289 4887
all 4888
imp 296 191
= 51 0
imp 4891 191
= 304 51
imp 4893 89
all 4894
imp 4895 89
= 217 355
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 1296 4901
imp 4902 89
imp 4903 89
imp 831 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4896 4909
imp 303 4910
imp 4911 89
imp 4892 4912
imp 4913 89
imp 4914 89
imp 4890 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
ind 1289
imp 4891 297
= 217 1307
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 1296 4927
imp 4928 89
imp 4929 89
imp 720 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4896 4935
imp 1253 4936
imp 4937 89
imp 4922 4938
imp 4939 89
imp 4940 89
imp 1297 4941
imp 4942 89
spec 4918 0 1705
spec 378 1 1705
spec 377 51 4945
mp 1253 4946 1705
mp 4943 4944 4947
intro 4948
mp 4920 4921 4949
= 256 0
imp 4951 191
= 304 1264
imp 4953 89
all 4954
imp 4955 89
= 8 756
imp 4957 89
all 4958
imp 4959 89
s 756
+ 4961 1
= 4962 253
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
imp 4969 89
imp 1394 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4956 4975
imp 495 4976
imp 4977 89
imp 4952 4978
imp 4979 89
imp 4980 89
imp 4664 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
= 304 329
imp 4987 89
all 4988
imp 4989 89
= 168 0
imp 4991 191
= 8 420
imp 4993 89
all 4994
imp 4995 89
+ 756 1
= 4997 253
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 1394 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4990 5010
imp 495 5011
imp 5012 89
imp 4992 5013
imp 5014 89
imp 5015 89
imp 4664 5016
imp 5017 89
imp 5018 5010
imp 4990 5019
imp 495 5020
imp 4701 4693
imp 387 5022
imp 1500 5023
all 5024
spec 478 17 1705
spec 5025 6 5026
spec 5021 1 5027
mp 383 5028 1705
spec 483 5 1705
mp 1259 5029 5030
mp 1286 5031 1705
= 1264 0
imp 5033 191
= 304 756
imp 5035 89
all 5036
imp 5037 89
= 8 3561
imp 5039 89
all 5040
imp 5041 89
s 3561
+ 5043 1
= 5044 691
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
imp 5051 89
imp 1616 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5038 5057
imp 1500 5058
imp 5059 89
imp 5034 5060
imp 5061 89
imp 5062 89
imp 1601 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 503 1254
imp 4951 1254
imp 3557 527
all 5071
all 5072
imp 5073 3577
imp 5074 89
imp 5075 89
imp 232 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 4970
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 4956 5089
imp 495 5090
imp 5091 89
imp 5070 5092
imp 5093 89
imp 5094 89
imp 5069 5095
imp 5096 89
spec 5066 6 1705
imp 1505 4991
imp 191 4991
imp 4239 1525
all 5101
all 5102
imp 5103 4259
imp 5104 89
imp 5105 89
imp 232 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 169 691
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 204 5119
imp 5120 89
imp 5121 89
imp 5114 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 308 5127
imp 1500 5128
imp 5129 89
imp 5100 5130
imp 5131 89
imp 5132 89
imp 5099 5133
imp 5134 89
+ 452 1
= 5136 1264
imp 5137 89
all 5138
imp 5139 89
* 17 252
+ 5141 1
= 5142 5
imp 5143 89
all 5144
imp 5145 89
= 8 5141
imp 5147 89
all 5148
imp 5149 89
= 452 1
imp 5150 5151
imp 5146 5152
spec 214 798 1705
spec 5153 256 5154
= 4962 5
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5160 4960
spec 490 256 1705
spec 5161 798 5162
mp 4868 5163 1705
mp 5140 5155 5164
mp 1269 5165 1705
imp 752 416
all 5167
all 5168
= 4515 758
imp 5170 89
all 5171
imp 5172 89
+ 763 4513
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 5169 5182
imp 5183 89
imp 5184 89
imp 232 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5084 5135
imp 1500 5194
= 169 310
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 204 5200
imp 5201 89
imp 5202 89
imp 1723 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 308 5208
imp 1649 5209
imp 5210 89
imp 855 5211
imp 5212 89
imp 5213 89
imp 1708 5214
imp 5215 89
imp 1616 5216
imp 1649 5217
all 5218
spec 880 112 1705
spec 5219 6 5220
spec 5195 798 5221
mp 495 5222 1705
= 4543 3563
imp 5224 89
all 5225
imp 5226 89
+ 3568 4541
= 17 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5235 89
imp 5073 5236
imp 5237 89
imp 5238 89
imp 232 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 558 5247
* 112 400
s 5249
+ 5250 1
= 5251 758
imp 5252 89
all 5253
imp 5254 89
+ 763 5249
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 4279 5264
imp 5265 89
imp 5266 89
imp 232 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 1616 5275
all 5276
spec 1248 112 1705
spec 5277 5 5278
spec 5248 1 5279
mp 447 5280 1705
mp 5193 5223 5281
subst 5135 798 256 5166 5282
mp 5097 5098 5283
intro 5284
mp 5068 1705 5285
intro 5286
imp 4951 393
imp 558 4970
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 4956 5293
imp 495 5294
imp 5295 89
imp 5288 5296
imp 5297 89
imp 5298 89
imp 504 5299
imp 5300 89
spec 5066 5 1705
imp 5033 505
imp 1552 5052
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5038 5308
imp 1500 5309
imp 5310 89
imp 5303 5311
imp 5312 89
imp 5313 89
imp 1506 5314
imp 5315 89
imp 4966 5316
imp 4960 5317
imp 558 5318
imp 5038 5319
imp 1500 5320
= 304 3561
imp 5322 89
all 5323
imp 5324 89
= 756 0
imp 5326 393
= 8 4243
imp 5328 89
all 5329
imp 5330 89
s 4243
+ 5332 1
= 5333 310
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
imp 5340 89
imp 1723 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5325 5346
imp 1649 5347
imp 5348 89
imp 5327 5349
imp 5350 89
imp 5351 89
imp 1708 5352
imp 5353 89
imp 5048 5354
imp 5042 5355
imp 1616 5356
imp 5325 5357
imp 1649 5358
all 5359
imp 1792 393
= 563 401
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 562 5366
imp 5367 89
imp 5368 89
imp 2850 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 499 5374
imp 1799 5375
imp 5376 89
imp 506 5377
imp 5378 89
imp 5379 89
imp 5361 5380
imp 5381 89
imp 1684 5382
imp 451 5383
imp 1680 5384
imp 499 5385
imp 1799 5386
all 5387
all 5388
spec 592 112 1705
spec 5389 256 5390
spec 5360 5 5391
spec 5321 1 5392
mp 495 5393 1705
spec 483 168 1705
mp 4956 5394 5395
mp 447 5396 1705
= 330 1264
imp 5398 89
all 5399
imp 5400 89
= 25 420
imp 5402 89
all 5403
imp 5404 89
= 563 5
imp 5406 89
all 5407
imp 5408 89
imp 5409 108
imp 5405 5410
spec 125 1 1705
spec 124 168 5412
spec 5411 256 5413
mp 1263 5414 1705
spec 102 168 1705
mp 5401 5415 5416
mp 4861 5397 5417
mp 4867 5418 1705
mp 5301 5302 5419
intro 5420
mp 5068 1705 5421
intro 5422
mp 4868 5287 5423
intro 5424
dne 5425
intro 5426
mp 1269 1705 1705
intro 5428
intro 5429
mp 1271 1705 5430
intro 5431
dne 5432
mp 1269 5427 5433
intro 5434
mp 1263 1705 1705
intro 5436
intro 5437
mp 1271 1705 5438
intro 5439
dne 5440
mp 1263 5435 5441
intro 5442
mp 1272 1705 1705
intro 5444
intro 5445
mp 1274 1705 5446
intro 5447
dne 5448
mp 1272 5443 5449
intro 5450
mp 447 1705 1705
intro 5452
intro 5453
mp 1274 1705 5454
intro 5455
dne 5456
mp 447 5451 5457
intro 5458
mp 1275 5459 1705
mp 5068 1705 5460
intro 5461
gen 5462
mp 1277 5032 5463
intro 5464
dne 5465
mp 4986 1705 5466
intro 5467
gen 5468
mp 1288 1705 5469
intro 5470
dne 5471
intro 5472
gen 5473
mp 4889 4950 5474
intro 5475
gen 5476
mp 1292 4850 5477
intro 5478
* 127 395
s 5480
+ 5481 1
= 5482 3563
imp 5483 89
all 5484
imp 5485 89
+ 3568 5480
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 4134 5495
imp 5496 89
imp 5497 89
imp 232 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
* 252 309
s 5507
+ 5508 1
= 5509 4245
imp 5510 89
all 5511
imp 5512 89
+ 4250 5507
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 4242 5522
imp 5523 89
imp 5524 89
imp 232 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
= 7 958
imp 5534 89
all 5535
imp 5536 89
* 1 958
+ 5538 5
= 395 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
imp 5546 251
imp 4239 5547
all 5548
all 5549
imp 5550 89
imp 5521 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 1084 251
imp 4335 5559
all 5560
all 5561
imp 5562 89
imp 4354 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
* 17 127
= 511 1154
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 1152 5577
imp 5578 89
imp 5579 251
imp 399 5580
all 5581
all 5582
imp 5583 89
imp 435 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
all 5592
all 5593
spec 1177 5 1705
spec 5594 1 5595
spec 1175 329 5596
spec 5571 5572 5597
* 395 400
s 5599
+ 5600 1
= 5601 4341
imp 5602 89
all 5603
imp 5604 89
+ 4346 5599
= 17 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
imp 5613 89
imp 4338 5614
imp 5615 89
imp 5616 89
imp 232 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
s 1509
= 169 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 1666
all 5631
all 5632
* 309 511
s 5634
+ 5635 1
s 2172
* 5637 5
s 5638
= 5636 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5634
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
imp 5652 89
imp 5633 5653
imp 5654 89
imp 5655 89
imp 232 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
= 112 225
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 223 5669
imp 5670 89
= 252 244
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 242 5676
imp 5677 89
= 252 1517
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 1516 5683
imp 5684 89
imp 5678 5685
imp 4335 5686
all 5687
all 5688
= 112 5606
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5605 5694
imp 5695 89
imp 5696 89
imp 5689 5697
imp 5698 89
imp 5699 89
imp 5671 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
spec 5662 5 1705
spec 5703 1 1705
* 51 112
s 5708
= 217 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 51
= 127 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
= 304 748
imp 5723 89
all 5724
imp 5725 89
= 304 1756
imp 5727 89
all 5728
imp 5729 89
* 51 127
s 5731
= 7 5732
imp 5733 89
all 5734
imp 5735 89
* 1 5732
+ 5737 5
= 252 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5736 5743
imp 5744 89
* 51 17
s 5746
= 7 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 5
= 112 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5745 5760
imp 5730 5761
spec 5549 0 1705
spec 5762 51 5763
spec 483 252 1705
mp 5726 5764 5765
mp 5722 5766 1705
mp 232 1705 5767
= 5 309
imp 5769 89
* 256 252
s 5771
= 514 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 512
= 395 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
+ 256 1
= 5786 2172
imp 5787 89
all 5788
imp 5789 89
= 1265 2809
imp 5791 89
all 5792
imp 5793 89
* 1264 395
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 5
= 309 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
* 1264 127
s 5810
= 7 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 5
= 252 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5809 5824
imp 5794 5825
* 1 400
imp 1161 5546
imp 5630 5828
all 5829
spec 5830 6 1705
spec 5826 5827 5831
= 330 5
imp 5833 89
all 5834
imp 5835 89
= 1265 6
imp 5837 89
all 5838
imp 5839 89
imp 5836 5840
spec 175 6 1705
spec 5841 309 5842
mp 1445 5843 1705
mp 5790 5832 5844
= 330 511
imp 5846 89
all 5847
imp 5848 89
* 329 395
s 5850
= 7 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 5
= 309 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
= 1512 5796
imp 5865 89
all 5866
imp 5867 89
+ 5801 1510
= 309 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5864 5876
imp 5849 5877
* 256 309
s 5879
= 1653 5880
imp 5881 89
all 5882
imp 5883 89
* 1 5880
+ 5885 1651
= 400 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5884 5891
imp 5892 89
imp 1161 5893
imp 2168 5894
all 5895
spec 5896 5 1705
spec 5878 1 5897
mp 1445 5898 1705
all 5830
s 1650
= 169 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 1194
all 5906
all 5907
= 330 2809
imp 5909 89
all 5910
imp 5911 89
imp 683 5864
imp 5912 5913
imp 5908 5914
s 1800
= 169 5916
imp 5917 89
all 5918
imp 5919 89
* 168 511
s 5921
= 7 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 5
= 1509 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5935 1161
imp 5920 5936
all 5937
all 5938
imp 5546 1161
imp 5630 5940
imp 5939 5941
all 5942
* 168 1509
s 5944
= 7 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 5
= 1650 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 1193
imp 1069 5959
all 5960
all 5961
imp 1084 1193
imp 1201 5963
imp 5962 5964
all 5965
all 5966
* 168 1650
s 5968
= 7 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 5
= 1800 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
= 1509 1077
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 1075 5987
imp 5988 89
imp 5982 5989
imp 1069 5990
all 5991
all 5992
= 400 1125
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 1123 5998
imp 5999 89
imp 6000 5935
imp 1201 6001
imp 5993 6002
all 6003
all 6004
all 6005
* 168 1800
s 6007
= 7 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 5
= 1878 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 1084
imp 1069 6022
all 6023
all 6024
imp 1208 5958
imp 1201 6026
imp 6025 6027
all 6028
all 6029
all 6030
all 6031
= 1965 1186
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 1184 6037
imp 6038 89
imp 6039 1084
imp 1069 6040
all 6041
all 6042
= 1800 1077
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 1075 6048
imp 6049 89
imp 1208 6050
imp 1201 6051
imp 6043 6052
all 6053
all 6054
all 6055
all 6056
all 6057
spec 1217 252 1705
spec 6058 127 6059
spec 6032 112 6060
spec 6006 17 6061
spec 5967 1756 6062
spec 5943 5 6063
spec 5915 1 6064
mp 5900 6065 1705
mp 4239 6066 1705
mp 251 6067 1705
mp 5546 5899 6068
mp 5785 5845 6069
intro 6070
= 25 400
imp 6072 89
all 6073
imp 6074 89
imp 4205 89
imp 6076 5836
imp 121 6077
spec 210 5 1705
spec 6078 309 6079
= 330 6
imp 6081 89
all 6082
imp 6083 89
imp 6084 121
spec 896 5 1705
spec 6085 309 6086
mp 4239 6087 1705
mp 6075 6080 6088
mp 5770 6089 1705
mp 1445 6071 6090
mp 526 1705 6091
intro 6092
* 17 1509
s 6094
+ 6095 1
* 4851 127
s 6097
= 6096 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 6094
= 252 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
subst 3719 5 309 1705 3721
s 2809
* 6113 127
s 6114
= 1512 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 1510
= 252 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
* 2172 112
s 6129
= 7 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 5
= 127 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
= 1913 6130
imp 6144 89
all 6145
imp 6146 89
+ 6135 309
= 127 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
* 2809 127
s 6156
= 2241 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 400
= 252 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
= 7 6157
imp 6171 89
all 6172
imp 6173 89
+ 6162 5
= 252 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
= 309 1
imp 6182 6183
imp 6170 6184
* 5626 252
s 6186
= 169 6187
imp 6188 89
all 6189
imp 6190 89
* 1 6187
+ 6192 17
= 395 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6191 6198
imp 6199 89
= 7 6187
imp 6201 89
all 6202
imp 6203 89
+ 6192 5
= 395 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 104
imp 6200 6213
all 6214
= 169 5851
imp 6216 89
all 6217
imp 6218 89
+ 5856 17
= 309 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6219 6225
imp 6226 89
imp 5864 104
imp 6227 6228
all 6229
all 6230
= 400 664
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 662 6236
imp 6237 89
= 400 676
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 675 6243
imp 6244 89
imp 6245 104
imp 6238 6246
all 6247
all 6248
all 6249
spec 689 112 1705
spec 6250 17 6251
spec 6231 309 6252
spec 6215 395 6253
spec 6185 1 6254
* 2172 252
s 6256
= 1913 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 309
= 395 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
= 2241 2172
imp 6271 89
all 6272
imp 6273 89
+ 2809 1
= 6275 2809
imp 6276 89
all 6277
imp 6278 89
* 2809 395
s 6280
= 7 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 5
= 309 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
imp 6294 6182
imp 6279 6295
spec 5830 309 1705
spec 6296 395 6297
spec 92 1756 1705
mp 6274 6298 6299
mp 6270 6300 1705
mp 6155 6255 6301
= 169 1002
imp 6303 89
all 6304
imp 6305 89
* 1 1002
+ 6307 17
= 252 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
subst 6315 5 309 1705 1705
mp 6143 6302 6316
subst 6128 395 1 6317 1705
subst 6111 309 5 6112 6318
mp 526 1705 6319
intro 6320
mp 5770 6093 6321
intro 6322
dne 6323
intro 6324
intro 6325
gen 6326
gen 6327
mp 4242 1705 6328
mp 5521 6329 1705
intro 6330
mp 5524 5768 6331
intro 6332
mp 5527 5707 6333
intro 6334
mp 5705 5706 6335
intro 6336
intro 6337
mp 5550 1705 1705
intro 6339
intro 6340
mp 5552 1705 6341
intro 6342
dne 6343
mp 5550 6338 6344
intro 6345
mp 5521 1705 1705
intro 6347
intro 6348
mp 5552 1705 6349
intro 6350
dne 6351
mp 5521 6346 6352
intro 6353
mp 5553 6354 1705
mp 5664 1705 6355
intro 6356
gen 6357
mp 5555 1705 6358
intro 6359
dne 6360
mp 5625 1705 6361
intro 6362
gen 6363
mp 5558 5598 6364
intro 6365
dne 6366
intro 6367
mp 435 1705 1705
intro 6369
intro 6370
mp 821 1705 6371
intro 6372
dne 6373
mp 435 6368 6374
intro 6375
mp 820 1705 1705
intro 6377
intro 6378
mp 821 1705 6379
intro 6380
dne 6381
mp 820 6376 6382
intro 6383
mp 822 1705 1705
intro 6385
intro 6386
mp 824 1705 6387
intro 6388
dne 6389
mp 822 6384 6390
intro 6391
mp 232 1705 1705
intro 6393
intro 6394
mp 824 1705 6395
intro 6396
dne 6397
mp 232 6392 6398
intro 6399
mp 825 6400 1705
mp 5533 1705 6401
intro 6402
gen 6403
mp 827 1705 6404
intro 6405
dne 6406
mp 5506 1705 6407
intro 6408
gen 6409
mp 830 1705 6410
intro 6411
dne 6412
intro 6413
gen 6414
gen 6415
gen 6416
mp 1249 5479 6417
intro 6418
* 329 309
s 6420
= 7 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 5
= 400 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
imp 6434 89
all 6435
imp 1193 89
all 6437
imp 6438 89
= 1509 244
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 242 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
all 6449
spec 746 395 1705
spec 6450 252 6451
spec 6439 5 6452
= 169 6421
imp 6454 89
all 6455
imp 6456 89
+ 6426 17
= 400 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
* 420 400
s 6466
= 7 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 5
= 511 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
= 169 961
imp 6481 89
all 6482
imp 6483 89
* 1 961
+ 6485 17
= 395 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
= 7 961
imp 6494 89
all 6495
imp 6496 89
+ 6485 5
= 395 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
* 420 395
s 6506
= 169 6507
imp 6508 89
all 6509
imp 6510 89
* 1 6507
+ 6512 17
= 309 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6511 6518
imp 6519 89
= 7 6507
imp 6521 89
all 6522
imp 6523 89
+ 6512 5
= 309 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
imp 6532 104
imp 6520 6533
* 531 309
s 6535
= 169 6536
imp 6537 89
all 6538
imp 6539 89
* 1 6536
+ 6541 17
= 400 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6540 6547
imp 6548 89
= 7 6536
imp 6550 89
all 6551
imp 6552 89
+ 6541 5
= 400 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 104
imp 6549 6562
all 6563
* 329 400
s 6565
= 169 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 17
= 511 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
= 7 6566
imp 6580 89
all 6581
imp 6582 89
+ 6571 5
= 511 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 104
imp 6579 6592
all 6593
all 6594
= 1509 664
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 662 6600
imp 6601 89
= 1509 676
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 675 6607
imp 6608 89
imp 6609 104
imp 6602 6610
all 6611
all 6612
all 6613
spec 689 252 1705
spec 6614 127 6615
spec 6595 17 6616
spec 6564 1 6617
spec 6534 5 6618
= 330 127
imp 6620 89
all 6621
imp 6622 89
= 563 252
imp 6624 89
all 6625
imp 6626 89
imp 6480 6532
imp 6627 6628
imp 399 5936
all 6630
spec 6631 17 1705
spec 6629 1 6632
mp 6623 6633 1705
mp 6434 6634 1705
mp 6505 6619 6635
mp 6493 6636 1705
subst 6480 1 5 6637 1705
mp 6465 1705 6638
intro 6639
gen 6640
mp 6436 6453 6641
intro 6642
dne 6643
intro 6644
intro 6645
intro 6646
gen 6647
gen 6648
gen 6649
gen 6650
gen 6651
gen 6652
gen 6653
mp 1218 6419 6654
intro 6655
imp 562 908
imp 308 6657
all 6658
+ 252 17
+ 6660 1
= 6661 5
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 89
imp 308 6669
imp 6670 89
imp 6671 89
all 6672
+ 395 112
+ 6674 1
= 6675 5
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 911 6680
imp 6681 89
imp 6682 89
imp 308 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
spec 921 113 1705
spec 6688 5 6689
imp 1193 251
imp 510 6691
all 6692
all 6693
imp 6694 89
imp 1362 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 1161 1132
imp 399 6704
all 6705
all 6706
imp 6707 89
all 6708
imp 1556 908
imp 308 6710
all 6711
imp 1193 1132
imp 510 6713
all 6714
all 6715
imp 6716 89
all 6717
imp 6718 89
imp 2282 6719
imp 6712 6720
imp 308 6721
= 1788 5
imp 6723 89
all 6724
imp 6725 89
imp 5935 1132
imp 1069 6727
all 6728
all 6729
imp 6730 89
all 6731
imp 6732 89
imp 6726 6733
imp 911 6734
imp 308 6735
all 6736
= 1866 5
imp 6738 89
all 6739
imp 6740 89
= 1650 1077
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 1075 6746
imp 6747 89
imp 6748 1132
imp 1069 6749
all 6750
all 6751
imp 6752 89
all 6753
imp 6754 89
imp 6741 6755
imp 911 6756
imp 308 6757
all 6758
all 6759
spec 1145 127 1705
spec 6760 112 6761
spec 6737 17 6762
spec 6722 1 6763
mp 308 6764 1705
mp 6659 6765 1705
= 1501 6660
imp 6767 89
all 6768
imp 6769 89
= 1640 6674
imp 6771 89
all 6772
imp 6773 89
imp 6679 2282
imp 6774 6775
= 1788 17
imp 6777 89
all 6778
imp 6779 89
imp 108 6726
imp 6780 6781
all 6782
spec 125 127 1705
spec 6783 3885 6784
spec 6776 1 6785
= 3885 3885
spec 6768 5 1705
refl 3885
law 6789
mp 6787 6788 6790
intro 6791
mp 6770 6786 6792
mp 6665 6793 1705
mp 2082 6766 6794
imp 5935 251
imp 1445 6796
all 6797
all 6798
imp 6799 89
imp 2511 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
* 531 112
s 6809
= 563 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 127
= 5 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
= 127 5539
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 5537 6828
imp 6829 89
= 112 5539
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 5537 6835
imp 6836 89
imp 6830 6837
imp 510 6838
all 6839
all 6840
imp 6841 89
imp 6823 6842
imp 6843 89
imp 6844 89
all 6845
imp 1556 993
imp 308 6847
all 6848
imp 1834 1055
imp 308 6850
all 6851
* 748 127
s 6853
= 169 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 17
= 5 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
= 252 1077
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 1075 6872
imp 6873 89
imp 6874 1091
imp 1445 6875
all 6876
all 6877
imp 6878 89
imp 6867 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 451 6884
imp 6852 6885
imp 499 6886
imp 451 949
imp 308 6888
all 6889
= 5 6486
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6484 6895
imp 6896 89
= 395 1154
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 1152 6902
imp 6903 89
= 112 1154
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 1152 6909
imp 6910 89
imp 6904 6911
imp 1069 6912
all 6913
all 6914
imp 6915 89
imp 6897 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 562 6921
imp 6890 6922
imp 945 6923
all 6924
spec 1107 1 1705
spec 1106 5 6926
spec 6925 112 6927
spec 6887 17 6928
mp 387 6929 1705
mp 6849 6930 1705
= 6675 17
imp 6932 89
all 6933
imp 6934 89
= 113 6674
imp 6936 89
all 6937
imp 6938 89
+ 309 127
= 128 6940
imp 6941 89
all 6942
imp 6943 89
+ 6940 1
= 6945 5
imp 6946 89
all 6947
imp 6948 89
imp 6949 1117
imp 6944 6950
spec 4609 6660 4610
spec 6951 5 6952
+ 17 252
= 6954 6660
spec 6937 252 1705
spec 3833 252 3834
mp 6955 6956 6957
intro 6958
mp 6939 6953 6959
mp 6935 6960 1705
mp 117 6931 6961
= 1835 1758
imp 6963 89
all 6964
imp 6965 89
+ 1763 395
= 17 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6966 6972
imp 6973 89
imp 5958 251
imp 1752 6975
all 6976
all 6977
imp 6978 89
imp 6974 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
spec 6985 1 1705
imp 1193 6837
imp 510 6989
all 6990
all 6991
imp 6992 89
imp 6823 6993
imp 6994 89
spec 6803 17 1705
mp 6823 1705 1705
= 330 400
imp 6998 89
all 6999
imp 7000 89
= 252 5857
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 5855 7006
imp 7007 89
= 127 5857
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 5855 7013
imp 7014 89
imp 7008 7015
imp 7001 7016
= 252 1154
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 1152 7022
imp 7023 89
imp 6904 7024
imp 1752 7025
all 7026
spec 7027 5 1705
spec 7017 1 7028
mp 510 7029 1705
* 329 511
s 7031
= 7 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 5
= 1509 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 7008
imp 7001 7046
imp 5958 6904
imp 1752 7048
all 7049
spec 7050 5 1705
spec 7047 1 7051
mp 510 7052 1705
mp 1193 7053 1705
mp 6830 7030 7054
intro 7055
intro 7056
gen 7057
gen 7058
mp 6992 6997 7059
intro 7060
mp 6995 6996 7061
intro 7062
mp 6805 6988 7063
intro 7064
intro 7065
mp 6841 1705 1705
intro 7067
intro 7068
mp 6843 1705 7069
intro 7070
dne 7071
mp 6841 7066 7072
intro 7073
intro 6997
intro 7075
mp 6843 1705 7076
intro 7077
dne 7078
mp 6823 7074 7079
intro 7080
mp 6844 7081 1705
mp 6987 1705 7082
intro 7083
gen 7084
mp 6846 6962 7085
intro 7086
dne 7087
mp 6808 1705 7088
intro 7089
gen 7090
mp 6709 6795 7091
intro 7092
dne 7093
intro 7094
mp 6665 1705 1705
intro 7096
intro 7097
mp 6667 1705 7098
intro 7099
dne 7100
mp 6665 7095 7101
intro 7102
mp 6659 1705 1705
intro 7104
intro 7105
mp 6667 1705 7106
intro 7107
dne 7108
mp 6659 7103 7109
intro 7110
mp 6668 1705 1705
intro 7112
intro 7113
mp 6670 1705 7114
intro 7115
dne 7116
mp 6668 7111 7117
intro 7118
mp 308 1705 1705
intro 7120
intro 7121
mp 6670 1705 7122
intro 7123
dne 7124
mp 308 7119 7125
intro 7126
mp 6671 7127 1705
mp 6703 1705 7128
intro 7129
gen 7130
mp 6673 6690 7131
intro 7132
dne 7133
gen 7134
gen 7135
gen 7136
gen 7137
mp 1178 6656 7138
intro 7139
= 169 127
imp 7141 89
all 7142
imp 7143 89
imp 1161 6837
imp 7144 7145
all 7146
all 7147
imp 7148 89
all 7149
imp 7150 89
imp 451 7151
all 7152
= 25 17
imp 7154 89
all 7155
imp 7156 89
spec 7152 5 1705
spec 92 5 1705
mp 7157 7158 7159
intro 7160
= 169 420
imp 7162 89
all 7163
imp 7164 89
imp 7165 7145
all 7166
all 7167
imp 7168 89
all 7169
imp 7170 89
imp 1000 7171
imp 7152 7172
all 7173
= 2 17
imp 7175 89
all 7176
imp 7177 89
imp 236 1133
all 7179
all 7180
imp 7181 89
all 7182
imp 7183 89
imp 7178 7184
ind 7152
= 0 244
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 242 7191
imp 7192 89
imp 5546 7193
imp 236 7194
all 7195
all 7196
spec 7182 0 1705
= 169 17
imp 7199 89
all 7200
imp 7201 89
spec 181 5 1705
= 330 0
imp 7204 89
all 7205
imp 7206 89
imp 97 5836
imp 7207 7208
= 563 17
imp 7210 89
all 7211
imp 7212 89
imp 108 5409
imp 7213 7214
all 7215
spec 125 6 1705
spec 7216 0 7217
spec 7209 5 7218
mp 236 7219 1705
spec 97 5 1705
mp 7178 7220 7221
mp 7202 7203 7222
intro 7223
dne 7224
intro 7225
intro 7226
gen 7227
gen 7228
mp 7197 7198 7229
intro 7230
intro 7231
mp 7185 7186 7232
mp 451 1705 1705
= 169 531
imp 7235 89
all 7236
imp 7237 89
imp 1193 1091
imp 7238 7239
all 7240
all 7241
imp 7242 89
all 7243
imp 7244 89
imp 5864 89
all 7246
imp 1161 89
all 7248
imp 7249 89
= 511 244
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 242 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
all 7260
spec 746 252 1705
spec 7261 127 7262
spec 7250 5 7263
imp 5935 6911
imp 752 7265
all 7266
all 7267
imp 7268 89
all 7269
imp 7270 89
* 420 252
s 7272
= 169 7273
imp 7274 89
all 7275
imp 7276 89
* 1 7273
+ 7278 17
= 5 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7277 7284
imp 7285 89
imp 7024 6911
imp 399 7287
all 7288
all 7289
imp 7290 89
imp 7286 7291
imp 7292 89
imp 7293 89
all 7294
= 59 395
imp 7296 89
all 7297
imp 7298 89
imp 1556 7299
imp 308 7300
all 7301
* 531 395
s 7303
= 169 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 17
= 5 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
= 395 1186
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 1184 7322
imp 7323 89
= 112 1186
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 1184 7329
imp 7330 89
imp 7324 7331
imp 510 7332
all 7333
all 7334
imp 7335 89
imp 7317 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 1556 7341
imp 7302 7342
imp 1487 7343
= 59 309
imp 7345 89
all 7346
imp 7347 89
imp 451 7348
imp 308 7349
all 7350
= 5 6458
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 6457 7356
imp 7357 89
= 309 5928
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 5926 7363
imp 7364 89
= 112 5928
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 5926 7370
imp 7371 89
imp 7365 7372
imp 1069 7373
all 7374
all 7375
imp 7376 89
imp 7358 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 1834 7382
imp 7351 7383
imp 1865 7384
all 7385
= 400 1077
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 1075 7391
imp 7392 89
imp 7393 1091
imp 1069 7394
all 7395
all 7396
imp 7397 89
imp 1065 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 451 7403
imp 1058 7404
imp 499 7405
all 7406
all 7407
spec 1107 5 1705
spec 7408 112 7409
spec 7386 17 7410
spec 7344 1 7411
mp 945 7412 1705
imp 1912 7299
imp 308 7414
spec 7415 1 1705
mp 308 7416 1705
= 128 395
imp 7418 89
all 7419
imp 7420 89
imp 2082 108
imp 2224 7422
spec 124 112 5412
spec 7423 252 7424
mp 562 7425 1705
mp 7421 7426 1705
mp 1834 7417 7427
intro 7428
intro 7429
gen 7430
mp 952 7413 7431
= 1788 127
imp 7433 89
all 7434
imp 7435 89
imp 6741 108
imp 6075 7437
spec 124 395 5412
spec 7438 112 7439
* 420 309
s 7441
= 7 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 5
= 400 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
imp 7455 2240
= 8 511
imp 7457 89
all 7458
imp 7459 89
imp 1193 7460
all 7461
= 8 1509
imp 7463 89
all 7464
imp 7465 89
imp 6446 7466
all 7467
all 7468
spec 1112 395 1705
spec 7469 252 7470
spec 7462 17 7471
spec 7456 1 7472
mp 5864 7473 1705
mp 1912 7440 7474
mp 7436 7475 1705
mp 562 7432 7476
imp 5958 7331
imp 3557 7478
all 7479
all 7480
imp 7481 89
all 7482
imp 7483 89
spec 7482 1 1705
= 5 252
imp 7486 89
= 330 309
imp 7488 89
all 7489
imp 7490 89
= 395 6584
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 6583 7496
imp 7497 89
= 127 6584
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 6583 7503
imp 7504 89
imp 7498 7505
imp 7491 7506
= 252 5928
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 5926 7512
imp 7513 89
imp 7365 7514
imp 1445 7515
all 7516
spec 7517 5 1705
spec 7507 1 7518
mp 399 7519 1705
* 329 1509
s 7521
= 7 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 5
= 1650 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
imp 7535 7498
imp 7491 7536
imp 5982 7365
imp 1445 7538
all 7539
spec 7540 5 1705
spec 7537 1 7541
mp 399 7542 1705
mp 5935 7543 1705
mp 7024 7520 7544
intro 7545
= 25 395
imp 7547 89
all 7548
imp 7549 89
spec 6078 252 6079
spec 6085 252 6086
mp 752 7552 1705
mp 7550 7551 7553
mp 7487 7554 1705
mp 399 7546 7555
mp 6911 1705 7556
intro 7557
* 6 400
s 7559
= 169 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 17
= 127 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
subst 3719 5 252 1705 3721
* 748 511
s 7575
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 5
= 1509 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
* 1756 400
s 7590
= 7 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 5
= 127 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
= 563 7576
imp 7605 89
all 7606
imp 7607 89
+ 7581 127
= 1509 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
* 1756 1509
s 7617
= 1557 7618
imp 7619 89
all 7620
imp 7621 89
* 1 7618
+ 7623 252
= 1650 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
= 7 7618
imp 7632 89
all 7633
imp 7634 89
+ 7623 5
= 1650 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 4388
imp 7631 7644
* 2172 1650
s 7646
= 169 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 17
= 1800 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
= 7 7647
imp 7661 89
all 7662
imp 7663 89
+ 7652 5
= 1800 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7664 7670
imp 7671 89
imp 7672 104
imp 7660 7673
all 7674
* 329 1800
s 7676
= 169 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 17
= 1878 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
= 7 7677
imp 7691 89
all 7692
imp 7693 89
+ 7682 5
= 1878 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7694 7700
imp 7701 89
imp 7702 104
imp 7690 7703
all 7704
all 7705
= 1965 664
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 662 7711
imp 7712 89
= 1965 676
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 675 7718
imp 7719 89
imp 7720 104
imp 7713 7721
all 7722
all 7723
all 7724
spec 689 511 1705
spec 7725 400 7726
spec 7706 252 7727
spec 7675 112 7728
spec 7645 1 7729
mp 7616 7730 1705
mp 7589 7731 1705
subst 7604 112 1 7732 1705
intro 7733
* 6 1509
s 7735
= 169 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 17
= 1650 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
= 1 395
refl 252
law 7751
subst 7750 252 5 7574 7752
subst 7749 5 252 7753 1705
mp 7589 7734 7754
subst 7573 252 5 7574 7755
mp 6911 1705 7756
intro 7757
mp 7487 7558 7758
intro 7759
dne 7760
intro 7761
intro 7762
gen 7763
gen 7764
mp 7268 7485 7765
intro 7766
intro 7767
mp 7290 1705 1705
intro 7769
intro 7770
mp 7292 1705 7771
intro 7772
dne 7773
mp 7290 7768 7774
intro 7775
mp 7286 1705 1705
intro 7777
intro 7778
mp 7292 1705 7779
intro 7780
dne 7781
mp 7286 7776 7782
intro 7783
mp 7293 7784 1705
mp 7484 1705 7785
intro 7786
gen 7787
mp 7295 7477 7788
intro 7789
dne 7790
mp 7271 1705 7791
intro 7792
gen 7793
mp 7247 7264 7794
intro 7795
dne 7796
mp 7245 1705 7797
intro 7798
gen 7799
mp 7150 7234 7800
intro 7801
dne 7802
intro 7803
= 25 168
imp 7805 89
all 7806
imp 7807 89
imp 186 108
imp 7808 7809
spec 124 193 5412
spec 7810 17 7811
spec 102 1 1705
mp 102 7812 7813
mp 1000 7814 1705
mp 451 7804 7815
intro 7816
intro 7817
gen 7818
mp 7174 7233 7819
mp 7153 7161 7820
intro 7821
intro 7822
intro 7823
gen 7824
gen 7825
gen 7826
gen 7827
mp 1146 7140 7828
intro 7829
mp 248 1705 1705
intro 7831
intro 7832
mp 250 1705 7833
intro 7834
dne 7835
+ 5 243
= 7837 127
spec 2222 243 1705
* 5 658
+ 17 7840
= 7841 1
= 1 252
refl 127
law 7844
subst 7843 127 244 1705 7845
= 25 42
spec 15 5 1705
spec 7847 243 7848
subst 7842 244 127 7846 7849
mp 7838 7839 7850
intro 7851
mp 2224 1705 7852
intro 7853
gen 7854
mp 247 7836 7855
intro 7856
dne 7857
intro 7858
gen 7859
gen 7860
gen 7861
gen 7862
mp 1113 7830 7863
intro 7864
* 6 252
s 7866
* 7867 1
* 7273 17
s 7869
= 7868 7870
imp 7871 89
all 7872
imp 7873 89
imp 4736 7874
all 7875
imp 7876 89
all 7877
imp 204 949
imp 308 7879
all 7880
* 6 395
s 7882
* 7883 1
* 5851 17
s 7885
= 7884 7886
imp 7887 89
all 7888
imp 7889 89
imp 1000 7890
all 7891
imp 7892 89
all 7893
imp 7894 89
imp 7881 7895
imp 945 7896
spec 1017 17 1705
spec 7897 5 7898
mp 499 7899 1705
mp 1058 7900 1705
= 330 7273
imp 7902 89
all 7903
imp 7904 89
+ 7278 112
= 5 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
imp 1161 6911
imp 399 7914
all 7915
all 7916
imp 7917 89
imp 7913 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
* 658 5
s 7924
* 657 252
+ 7926 17
* 7925 7927
+ 252 7928
= 7929 664
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 662 7934
imp 7935 89
* 7304 112
s 7937
* 7303 309
+ 7939 127
* 7938 7940
+ 309 7941
= 7942 1077
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 1075 7947
imp 7948 89
imp 1084 7949
imp 1069 7950
all 7951
all 7952
imp 7953 89
imp 7936 7954
imp 7955 89
s 643
* 237 127
+ 7958 5
* 7957 7959
+ 127 7960
spec 7921 7961 1705
= 25 657
imp 7963 89
all 7964
imp 7965 89
imp 121 6084
spec 175 5 1705
spec 7967 237 7968
= 128 657
imp 7970 89
all 7971
imp 7972 89
= 25 127
imp 7974 89
all 7975
imp 7976 89
= 113 252
imp 7978 89
all 7979
imp 7980 89
imp 2082 121
imp 7981 7982
spec 2478 112 2479
spec 7983 237 7984
mp 7977 7985 1705
+ 5731 1
= 7987 657
imp 7988 89
all 7989
imp 7990 89
= 128 5731
imp 7992 89
all 7993
imp 7994 89
* 51 252
= 1501 7996
imp 7997 89
all 7998
imp 7999 89
+ 7996 1
= 8001 5
imp 8002 89
all 8003
imp 8004 89
imp 8005 2082
imp 8000 8006
= 1640 17
imp 8008 89
all 8009
imp 8010 89
imp 108 2282
imp 8011 8012
all 8013
spec 125 112 1705
spec 8014 5708 8015
spec 8007 237 8016
= 112 5708
imp 4388 2082
spec 110 112 1705
spec 8019 5708 8020
= 1 5731
spec 56 112 1705
refl 5708
law 8024
subst 8022 5708 112 8023 8025
mp 8018 8021 8026
mp 7995 8017 8027
= 128 127
imp 8029 89
all 8030
imp 8031 89
= 304 420
imp 8033 89
all 8034
imp 8035 89
= 8001 421
imp 8037 89
all 8038
imp 8039 89
imp 2082 8040
imp 8036 8041
= 304 531
imp 8043 89
all 8044
imp 8045 89
+ 5746 1
= 8047 532
imp 8048 89
all 8049
imp 8050 89
imp 108 8051
imp 8046 8052
all 8053
= 8047 148
imp 8055 89
all 8056
imp 8057 89
imp 108 8058
imp 499 8059
all 8060
all 8061
spec 157 51 1705
spec 8062 168 8063
spec 8054 112 8064
spec 8042 112 8065
spec 483 17 1705
mp 4990 8066 8067
spec 92 112 1705
mp 8032 8068 8069
mp 7991 8028 8070
mp 7973 7986 8071
mp 7966 7969 8072
mp 662 1705 8073
* 1 7959
+ 8075 127
* 8076 238
+ 8077 5
= 7961 8078
spec 7931 8076 1705
s 1032
* 8081 7927
+ 252 8082
* 1 7927
+ 8084 252
* 8085 658
+ 8086 17
= 8083 8087
* 7273 1
s 8089
* 7272 395
+ 8091 5
* 8090 8092
+ 395 8093
* 1 8092
+ 8095 395
* 8096 7273
+ 8097 5
= 8094 8098
all 8099
* 7304 1
s 8101
* 7303 17
+ 8103 5
* 8102 8104
+ 17 8105
* 1 8104
+ 8107 17
* 8108 7304
+ 8109 5
= 8106 8110
all 8111
all 8112
spec 1030 237 1705
spec 8113 127 8114
spec 8100 5 8115
spec 8088 1 8116
mp 8079 8080 8117
intro 8118
mp 7933 8074 8119
intro 8120
mp 7936 1705 8121
* 1071 1
= 8123 7941
imp 8124 89
all 8125
imp 8126 89
* 6421 1
= 8128 5
imp 8129 89
all 8130
imp 8131 89
+ 400 5
= 8133 6458
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 6457 8138
imp 8139 89
imp 8132 8140
imp 6465 8141
+ 8091 112
* 7870 8143
= 169 6467
imp 8145 89
all 8146
imp 8147 89
+ 6472 17
= 511 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8148 8154
imp 8155 89
* 6467 1
= 8157 5
imp 8158 89
all 8159
imp 8160 89
+ 511 5
= 8162 8149
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8148 8167
imp 8168 89
imp 8161 8169
imp 8156 8170
all 8171
= 169 7032
imp 8173 89
all 8174
imp 8175 89
+ 7037 17
= 1509 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
* 7032 1
= 8185 5
imp 8186 89
all 8187
imp 8188 89
+ 1509 5
= 8190 8177
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8176 8195
imp 8196 89
imp 8189 8197
imp 8184 8198
all 8199
all 8200
= 1650 664
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 662 8206
imp 8207 89
+ 1650 5
= 8209 664
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 662 8214
imp 8215 89
imp 1036 8216
imp 8208 8217
all 8218
all 8219
all 8220
spec 1050 395 1705
spec 8221 252 8222
spec 8201 5 8223
spec 8172 1 8224
spec 8142 8144 8225
mp 1084 8226 1705
= 8123 7938
imp 8228 89
all 8229
imp 8230 89
* 748 309
s 8232
* 8233 127
s 8234
= 8128 8235
imp 8236 89
all 8237
imp 8238 89
* 8235 5
= 8128 8240
imp 8241 89
all 8242
imp 8243 89
imp 8239 8244
= 8157 17
imp 8246 89
all 8247
imp 8248 89
= 8157 69
imp 8250 89
all 8251
imp 8252 89
imp 8249 8253
all 8254
spec 893 7867 1705
spec 8255 7870 8256
spec 8245 8143 8257
* 6 309
s 8259
* 8260 1
= 8261 8235
imp 8262 89
all 8263
imp 8264 89
imp 2287 8265
spec 8266 5 1705
mp 1069 8267 1705
mp 8231 8258 8268
mp 8127 8227 8269
intro 8270
intro 8271
gen 8272
gen 8273
mp 7953 8122 8274
intro 8275
mp 7956 7962 8276
intro 8277
mp 7923 1705 8278
intro 8279
gen 8280
mp 7878 7901 8281
intro 8282
dne 8283
intro 8284
intro 8285
intro 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 1108 7865 8291
intro 8292
mp 662 1705 1705
intro 8294
intro 8295
mp 670 1705 8296
intro 8297
dne 8298
mp 662 1705 8299
mp 668 1705 1705
intro 8301
intro 8302
mp 670 1705 8303
intro 8304
dne 8305
+ 395 17
= 8307 7906
imp 8308 89
all 8309
imp 8310 89
= 8089 17
imp 8312 89
all 8313
+ 309 112
+ 7309 127
= 8315 8316
imp 8317 89
all 8318
imp 8319 89
* 8 7273
+ 8321 112
= 8307 8322
spec 8318 8 1705
* 18 7304
+ 8325 127
= 3832 8326
* 5 7273
+ 8328 112
= 1 309
refl 395
law 8331
subst 8330 395 8329 1705 8332
* 17 7304
+ 8334 127
+ 8335 1
= 8336 8326
* 7304 5
= 1 8338
refl 8089
law 8340
subst 8339 8089 17 1705 8341
subst 4391 17 8089 8342 4399
+ 8335 8338
= 8344 1
* 127 252
* 1 8346
* 5 8346
+ 253 112
+ 8348 8349
+ 5 8350
+ 3547 8351
+ 8347 8352
+ 1 8353
= 1 8326
= 8326 1
+ 8348 253
+ 5 8357
+ 3547 8358
+ 8347 8359
+ 1 8360
+ 8361 112
* 252 395
* 5 8363
* 17 8363
+ 8365 4389
+ 17 8366
+ 691 8367
+ 8364 8368
+ 5 8369
+ 8370 127
= 8371 1
+ 8360 112
+ 1 8373
+ 8369 127
+ 5 8375
= 8376 8
= 8375 1
+ 8359 112
+ 8347 8379
+ 8368 127
+ 8364 8381
+ 8364 1
= 8382 8383
= 8381 1
+ 8358 112
+ 3547 8386
+ 8367 127
+ 691 8388
+ 691 1
= 8389 8390
= 8388 1
+ 8357 112
+ 5 8393
+ 8366 127
+ 17 8395
= 8396 25
+ 8366 1
+ 4389 1
+ 8365 8399
= 8398 8400
* 395 309
* 112 8402
+ 8403 5
+ 8404 1
+ 8403 8
= 8405 8406
all 8407
spec 23 8348 1705
spec 8408 253 8409
spec 8401 112 8410
refl 8394
law 8412
subst 8397 8393 8350 8411 8413
+ 8367 1
+ 17 8398
= 8415 8416
+ 112 8
= 159 8418
all 8419
spec 23 5 1705
spec 8420 8357 8421
spec 8417 112 8422
subst 8392 8394 8351 8414 8423
refl 8387
law 8425
subst 8391 8386 8351 8424 8426
+ 8368 1
+ 691 8415
= 8428 8429
* 17 309
+ 8431 5
+ 8432 1
+ 8431 8
= 8433 8434
all 8435
spec 23 3547 1705
spec 8436 8358 8437
spec 8430 112 8438
subst 8385 8387 8352 8427 8439
refl 8380
law 8441
subst 8384 8379 8352 8440 8442
+ 8369 1
+ 8364 8428
= 8444 8445
* 17 8402
+ 8447 5
+ 8448 1
+ 8447 8
= 8449 8450
all 8451
spec 23 8347 1705
spec 8452 8359 8453
spec 8446 112 8454
subst 8378 8380 8353 8443 8455
refl 8374
law 8457
subst 8377 8373 8353 8456 8458
+ 8370 1
+ 5 8444
= 8460 8461
spec 23 1 1705
spec 22 8360 8463
spec 8462 112 8464
subst 8372 8374 8354 8459 8465
+ 1 127
= 8326 8467
= 8325 1
+ 8346 252
+ 51 8470
* 13 8471
+ 5 17
+ 8363 395
+ 51 8474
* 8473 8475
= 8476 1
+ 8347 3547
+ 1 8478
+ 8479 8358
+ 8364 691
+ 5 8481
+ 8482 8367
= 8483 1
+ 8478 8358
+ 1 8485
+ 8481 8367
+ 5 8487
= 8488 8
+ 8481 1
+ 8364 8390
= 8490 8491
spec 8452 3547 8453
spec 8492 8358 8493
refl 8486
law 8495
subst 8489 8485 8360 8494 8496
+ 8482 1
+ 5 8490
= 8498 8499
spec 22 8478 8463
spec 8500 8358 8501
subst 8484 8486 8361 8497 8502
* 1 8471
* 5 8471
+ 8504 8505
* 5 8475
* 17 8475
+ 8507 8508
= 8509 1
+ 8479 8505
+ 8482 8508
= 8512 8498
= 8508 1
* 5 51
* 5 8470
+ 8515 8516
* 17 51
* 17 8474
+ 8518 8519
= 8520 1
+ 5 8516
+ 17 8519
= 8523 25
+ 8363 1
* 17 8525
+ 8365 70
= 8526 8527
* 112 8
+ 148 882
= 8529 8530
all 8531
spec 74 5 1705
spec 8532 8346 8533
spec 8528 252 8534
refl 8522
law 8536
subst 8524 8516 8357 8535 8537
+ 1 8519
= 8520 8539
refl 8517
law 8541
subst 8540 8515 5 3502 8542
subst 8521 8522 8358 8538 8543
* 17 304
+ 8518 70
= 8545 8546
spec 8532 51 8533
spec 8547 8470 8548
subst 8514 8517 8358 8544 8549
refl 8511
law 8551
subst 8513 8505 8358 8550 8552
+ 1 8508
= 8509 8554
= 8507 1
* 1 8470
+ 52 8557
* 5 8474
+ 8515 8559
= 8560 1
+ 1 8557
+ 5 8559
= 8563 8
* 5 8525
+ 8364 59
= 8565 8566
spec 74 1 1705
spec 73 8346 8568
spec 8567 252 8569
refl 8562
law 8571
subst 8564 8557 8478 8570 8572
+ 1 8559
= 8560 8574
spec 53 1 1705
refl 8558
law 8577
subst 8575 52 1 8576 8578
subst 8561 8562 8479 8573 8579
* 5 304
+ 8515 59
= 8581 8582
spec 73 51 8568
spec 8583 8470 8584
subst 8556 8558 8479 8580 8585
refl 8506
law 8587
subst 8555 8504 8479 8586 8588
subst 8510 8511 8480 8553 8589
* 8473 1
+ 59 70
= 8591 8592
spec 80 1 1705
spec 79 5 8594
spec 8593 8471 8595
subst 8477 8506 8480 8590 8596
subst 8477 8480 8361 8503 8597
* 13 7273
* 8473 7304
= 8600 8591
= 7304 1
+ 8470 51
+ 8474 51
= 8604 1
+ 51 252
+ 8346 8606
+ 8363 304
+ 51 8525
= 8608 8609
+ 8402 8
+ 8402 1
+ 5 8612
= 8611 8613
all 8614
spec 34 8346 1705
spec 8615 51 8616
spec 8610 252 8617
+ 8346 3875
+ 395 51
+ 8363 8620
= 8621 8525
+ 1 395
= 1640 8623
spec 15 252 1705
spec 8624 51 8625
refl 8619
law 8627
subst 8622 3875 8606 8626 8628
+ 8474 1
+ 8363 1640
= 8630 8631
+ 8402 5
+ 8633 1
= 8634 8611
all 8635
spec 23 8346 1705
spec 8636 252 8637
spec 8632 51 8638
subst 8605 8619 8607 8629 8639
subst 8605 8607 8471 8618 8640
s 8470
= 1 8604
+ 8470 0
s 8644
+ 8474 0
s 8646
= 8647 193
add0 8470
law 8649
refl 8645
law 8651
subst 8648 8644 8470 8650 8652
addS 8470 0
law 8654
subst 8605 8645 8642 8653 8655
refl 8603
law 8657
subst 8643 8603 8642 8656 8658
= 7304 193
= 7303 1
* 3861 252
* 8606 395
= 8663 1
+ 252 8346
spec 8624 8346 8625
+ 7996 8346
* 51 395
+ 8668 8363
+ 1 8363
= 8669 8670
spec 56 252 1705
refl 8667
law 8673
subst 8671 7996 252 8672 8674
* 8606 1
+ 55 2921
= 8676 8677
+ 51 5
* 8679 1
+ 55 59
= 8680 8681
all 8682
spec 80 51 1705
spec 8683 127 8684
spec 8678 252 8685
subst 8664 8667 8665 8675 8686
subst 8664 8665 8470 8666 8687
= 7303 3600
= 531 1
= 1 3875
= 3875 1
+ 127 0
s 8693
= 3427 193
add0 127
law 8696
refl 8694
law 8698
subst 8695 8693 127 8697 8699
addS 127 0
law 8701
subst 8692 8694 420 8700 8702
refl 3873
law 8704
subst 8691 3873 420 8703 8705
subst 8690 3873 3861 3878 8706
refl 7272
law 8708
subst 8689 420 3861 8707 8709
subst 8661 8662 8470 8688 8710
refl 7273
law 8712
subst 8660 7272 8470 8711 8713
subst 8602 8642 8603 8659 8714
subst 8602 8603 8471 8641 8715
refl 8599
law 8717
subst 8601 7273 8471 8716 8718
= 8325 7309
spec 7847 1 7848
refl 8321
law 8722
subst 8720 8 13 8721 8723
subst 8469 8599 8472 8719 8724
subst 8469 8472 8361 8598 8725
refl 8322
law 8727
subst 8468 8321 8361 8726 8728
subst 8356 8362 8354 8466 8729
subst 8355 8322 8354 8730 8728
+ 8351 8479
+ 4389 127
+ 8365 8733
+ 17 8734
+ 8735 8482
= 8736 1
+ 3547 8350
+ 8347 8738
+ 1 8739
+ 5 8740
+ 691 8734
+ 8364 8742
+ 5 8743
+ 17 8744
= 8745 1
+ 5 8739
+ 1 8747
+ 17 8743
+ 5 8749
= 8750 8
= 8749 1
+ 5 8738
+ 8347 8753
+ 17 8742
+ 8364 8755
= 8756 8383
+ 17 8390
+ 691 25
= 8758 8759
+ 5 113
= 8418 8761
all 8762
spec 34 5 1705
spec 8763 3547 8764
spec 8760 8350 8765
refl 8754
law 8767
subst 8757 8753 8352 8766 8768
+ 17 8383
+ 8364 25
= 8770 8771
spec 8763 8347 8764
spec 8772 8738 8773
subst 8752 8754 8353 8769 8774
refl 8748
law 8776
subst 8751 8747 8353 8775 8777
spec 8763 1 8764
spec 32 8739 8779
subst 8746 8748 8354 8778 8780
+ 8350 8479
+ 5 8782
+ 8734 8482
+ 17 8784
= 8785 25
= 8784 1
+ 3547 8349
+ 8347 8788
+ 1 8789
+ 8348 8790
+ 691 8733
+ 8364 8792
+ 5 8793
+ 8365 8794
= 8795 1
+ 8348 8789
+ 1 8797
+ 8365 8793
+ 5 8799
= 8800 8
= 8799 1
+ 8348 8788
+ 8347 8803
+ 8365 8792
+ 8364 8805
= 8806 8383
+ 8365 8390
+ 8365 1
+ 691 8809
= 8808 8810
+ 8403 1
+ 5 8812
= 8406 8813
all 8814
spec 34 8348 1705
spec 8815 3547 8816
spec 8811 8349 8817
refl 8804
law 8819
subst 8807 8803 8738 8818 8820
+ 8365 8383
+ 8364 8809
= 8822 8823
spec 8815 8347 8816
spec 8824 8788 8825
subst 8802 8804 8739 8821 8826
refl 8798
law 8828
subst 8801 8797 8739 8827 8829
+ 8365 8
+ 5 8809
= 8831 8832
spec 8815 1 8816
spec 8833 8789 8834
subst 8796 8798 8740 8830 8835
+ 8349 8479
+ 8348 8837
+ 8733 8482
+ 8365 8839
= 8840 8809
= 8839 1
+ 3547 112
+ 8347 8843
+ 1 8844
+ 253 8845
+ 691 127
+ 8364 8847
+ 5 8848
+ 4389 8849
= 8850 1
+ 253 8844
+ 1 8852
+ 4389 8848
+ 5 8854
= 8855 8
= 8854 1
+ 253 8843
+ 8347 8858
+ 4389 8847
+ 8364 8860
= 8861 8383
+ 4389 8390
+ 691 8399
= 8863 8864
+ 4541 8
+ 4541 1
+ 5 8867
= 8866 8868
all 8869
spec 34 253 1705
spec 8870 3547 8871
spec 8865 112 8872
refl 8859
law 8874
subst 8862 8858 8788 8873 8875
+ 4389 8383
+ 8364 8399
= 8877 8878
spec 8870 8347 8871
spec 8879 8843 8880
subst 8857 8859 8789 8876 8881
refl 8853
law 8883
subst 8856 8852 8789 8882 8884
+ 4389 8
+ 5 8399
= 8886 8887
spec 8870 1 8871
spec 8888 8844 8889
subst 8851 8853 8790 8885 8890
+ 112 8479
+ 253 8892
+ 127 8482
+ 4389 8894
= 8895 8399
= 8894 1
+ 112 8478
+ 1 8898
+ 127 8481
+ 5 8900
= 8901 8
= 8900 1
+ 112 3547
+ 8347 8904
+ 127 691
+ 8364 8906
= 8907 8383
= 128 8467
spec 15 112 1705
spec 8909 3547 8910
refl 8905
law 8912
subst 8908 8904 8843 8911 8913
+ 127 8383
+ 8364 128
= 8915 8916
+ 252 8
+ 5 1501
= 8918 8919
all 8920
spec 34 112 1705
spec 8921 8347 8922
spec 8917 3547 8923
subst 8903 8905 8844 8914 8924
refl 8899
law 8926
subst 8902 8898 8844 8925 8927
spec 8921 1 8922
spec 3868 8478 8929
subst 8897 8899 8845 8928 8930
refl 8893
law 8932
subst 8896 8892 8845 8931 8933
+ 8733 1
+ 4389 128
= 8935 8936
+ 4541 5
+ 8938 1
= 8939 8866
all 8940
spec 23 253 1705
spec 8941 112 8942
spec 8937 8479 8943
subst 8842 8893 8846 8934 8944
subst 8842 8846 8790 8891 8945
refl 8838
law 8947
subst 8841 8837 8790 8946 8948
+ 8734 1
+ 8365 8935
= 8950 8951
spec 8408 8349 8409
spec 8952 8479 8953
subst 8787 8838 8791 8949 8954
subst 8787 8791 8740 8836 8955
refl 8783
law 8957
subst 8786 8782 8740 8956 8958
+ 8735 1
+ 17 8950
= 8960 8961
spec 8420 8350 8421
spec 8962 8479 8963
subst 8737 8783 8741 8959 8964
subst 8737 8741 8354 8781 8965
+ 8351 8089
+ 8735 8338
= 8968 8960
= 8338 1
* 8471 1
* 8475 5
= 8972 1
* 8470 1
+ 55 8974
* 8474 5
+ 218 8976
= 8977 1
+ 1 8974
+ 5 8976
= 8980 8
= 8976 1
* 8346 1
+ 8983 2921
* 8363 5
* 395 5
+ 8985 8986
= 8987 1
+ 8347 2921
+ 8364 8986
= 8990 8383
* 395 1
= 8992 3600
spec 66 252 1705
spec 8993 1 8994
refl 8989
law 8996
subst 8991 2921 3547 8995 8997
+ 1 8986
= 8987 8999
= 8985 1
* 127 3547
* 252 691
= 9003 1
* 3737 252
* 253 1
* 5 2921
= 9006 9007
spec 85 127 3733
spec 9008 252 9009
* 2916 252
* 3748 395
= 9012 3600
= 2921 3547
spec 66 127 1705
spec 9014 1 9015
refl 9011
law 9017
subst 9013 2916 3737 9016 9018
= 1 9012
* 8986 1
* 395 59
= 9021 9022
all 9023
spec 86 127 1705
spec 9024 1 9025
spec 3751 252 9026
subst 9020 9011 9002 9027 9018
subst 9004 9011 9005 9019 9028
subst 9004 9005 8347 9010 9029
* 127 2921
* 252 8986
= 9032 2921
refl 9031
law 9034
subst 9033 2921 3547 8995 9035
* 8363 1
* 252 8992
= 9037 9038
spec 9024 252 9025
spec 9039 1 9040
subst 9001 9031 9002 9036 9041
subst 9001 9002 8347 9030 9042
refl 8984
law 9044
subst 9000 8983 8347 9043 9045
subst 8988 8989 8478 8998 9046
* 8474 1
+ 9037 8992
= 9048 9049
* 8633 1
* 8402 1
+ 9052 59
= 9051 9053
all 9054
spec 80 8346 1705
spec 9055 252 9056
spec 9050 1 9057
subst 8982 8984 8478 9047 9058
refl 8979
law 9060
subst 8981 8974 8478 9059 9061
+ 1 8976
= 8977 9063
spec 56 1 1705
refl 8975
law 9066
subst 9064 55 1 9065 9067
subst 8978 8979 8479 9062 9068
* 8475 1
+ 55 9048
= 9070 9071
spec 8683 8470 8684
spec 9072 1 9073
subst 8973 8975 8479 9069 9074
= 8338 64
subst 9076 7273 8471 8716 8341
subst 8970 8971 8479 9075 9077
refl 8967
law 9079
subst 8969 8089 8479 9078 9080
+ 1 8338
= 8344 9082
= 8335 1
= 8335 8467
= 8334 1
= 8334 70
refl 8328
law 9088
subst 9087 7273 8471 8716 9089
subst 9086 8505 8358 8550 9090
refl 8329
law 9092
subst 9085 8328 8358 9091 9093
subst 9084 8386 8351 8424 9094
+ 8329 8089
refl 9096
law 9097
subst 9083 8329 8351 9095 9098
subst 8345 8967 8732 9081 9099
subst 8345 8732 8354 8966 9100
subst 8345 8354 8322 8731 9101
subst 8337 8089 17 8343 9102
subst 8327 8329 395 8333 9103
mp 8323 8324 9104
intro 9105
mp 8320 1705 9106
intro 9107
gen 9108
mp 8314 1705 9109
intro 9110
dne 9111
mp 8311 1705 9112
intro 9113
gen 9114
mp 667 8306 9115
intro 9116
dne 9117
mp 1041 8300 9118
intro 9119
intro 9120
intro 9121
gen 9122
gen 9123
gen 9124
gen 9125
gen 9126
mp 1051 8293 9127
intro 9128
+ 3423 17
* 422 9130
+ 112 9131
= 9132 1
* 1 355
* 17 112
* 1 9135
* 112 112
* 17 9137
* 1 9138
+ 17 9135
+ 5 9140
+ 9139 9141
+ 9136 9142
+ 9134 9143
+ 64 9144
* 5 9130
+ 9146 112
* 9147 420
+ 9148 17
= 1 9149
= 9149 1
+ 9139 9140
+ 9136 9152
+ 9134 9153
+ 64 9154
+ 9155 5
* 5 5572
* 112 127
* 5 9158
* 127 127
* 112 9160
* 5 9161
+ 112 9158
+ 9162 9163
+ 9159 9164
+ 9157 9165
+ 1307 9166
+ 9167 17
= 9168 1
+ 9154 5
+ 64 9170
+ 9166 17
+ 1307 9172
+ 1307 1
= 9173 9174
= 9172 1
+ 9153 5
+ 9134 9177
+ 9165 17
+ 9157 9179
+ 9157 1
= 9180 9181
= 9179 1
+ 9152 5
+ 9136 9184
+ 9164 17
+ 9159 9186
+ 9159 1
= 9187 9188
= 9186 1
+ 9140 5
+ 9139 9191
+ 9163 17
+ 9162 9193
+ 9162 1
= 9194 9195
= 9193 1
+ 5 9135
+ 17 9198
+ 112 25
+ 17 113
= 9200 9201
spec 3869 5 3870
spec 9202 9135 9203
+ 9135 5
+ 17 9205
+ 9158 17
+ 112 9207
= 9208 113
+ 9158 1
+ 1 9158
= 9210 9211
spec 15 9135 1705
spec 9212 5 9213
refl 9206
law 9215
subst 9209 9205 9198 9214 9216
+ 9163 1
+ 112 9210
= 9218 9219
spec 3888 9135 3889
spec 9220 5 9221
subst 9197 9206 9199 9217 9222
subst 9197 9199 9141 9204 9223
refl 9192
law 9225
subst 9196 9191 9141 9224 9226
+ 9164 1
+ 9162 9218
= 9228 9229
* 252 252
* 127 9231
* 17 9232
+ 9233 5
+ 9234 1
+ 9233 8
= 9235 9236
all 9237
spec 23 9139 1705
spec 9238 9140 9239
spec 9230 5 9240
subst 9190 9192 9142 9227 9241
refl 9185
law 9243
subst 9189 9184 9142 9242 9244
+ 9165 1
+ 9159 9228
= 9246 9247
* 17 8346
+ 9249 5
+ 9250 1
+ 9249 8
= 9251 9252
all 9253
spec 23 9136 1705
spec 9254 9152 9255
spec 9248 5 9256
subst 9183 9185 9143 9245 9257
refl 9178
law 9259
subst 9182 9177 9143 9258 9260
+ 9166 1
+ 9157 9246
= 9262 9263
* 17 1219
+ 9265 5
+ 9266 1
+ 9265 8
= 9267 9268
all 9269
spec 23 9134 1705
spec 9270 9153 9271
spec 9264 5 9272
subst 9176 9178 9144 9261 9273
refl 9171
law 9275
subst 9175 9170 9144 9274 9276
+ 9167 1
+ 1307 9262
= 9278 9279
+ 9205 1
+ 9135 8
= 9281 9282
all 9283
spec 23 64 1705
spec 9284 9154 9285
spec 9280 5 9286
subst 9169 9171 9145 9277 9287
= 9149 42
= 9148 1
+ 9136 17
+ 64 9291
* 9292 3805
+ 9159 112
+ 1307 9294
* 9295 3861
= 9296 1
+ 64 9134
+ 9298 9153
+ 1307 9157
+ 9300 1
+ 1307 9181
= 9301 9302
spec 9284 9134 9285
spec 9303 9153 9304
* 64 3805
* 9291 3805
+ 9306 9307
* 1307 3861
* 9294 3861
+ 9309 9310
= 9311 1
+ 9298 9307
+ 9300 9310
= 9314 9301
= 9310 1
+ 9136 9139
+ 9317 9140
+ 9159 9162
+ 9319 1
+ 9159 9195
= 9320 9321
spec 9254 9139 9255
spec 9322 9140 9323
* 9136 3805
* 17 3805
+ 9325 9326
* 9159 3861
* 112 3861
+ 9328 9329
= 9330 1
+ 9317 9326
+ 9319 9329
= 9333 9320
= 9329 1
+ 8518 9135
* 112 51
+ 9337 9158
= 9338 9211
spec 53 17 1705
refl 9336
law 9341
subst 9339 8518 17 9340 9342
* 112 304
+ 9337 882
= 9344 9345
* 127 8
+ 2991 2916
= 9347 9348
all 9349
spec 74 17 1705
spec 9350 51 9351
spec 9346 112 9352
subst 9335 9336 9140 9343 9353
refl 9332
law 9355
subst 9334 9326 9140 9354 9356
+ 1 9329
= 9330 9358
= 9328 1
* 9136 51
* 9136 112
+ 9361 9362
* 9159 51
* 9159 127
+ 9364 9365
= 9366 1
+ 9136 9362
+ 9159 9365
= 9369 9188
= 9365 1
* 9135 112
* 1 9372
* 9158 127
* 5 9374
= 9375 59
* 9158 1
* 112 2916
= 9377 9378
all 3747
spec 86 17 1705
spec 9380 112 9381
spec 9379 112 9382
refl 9373
law 9384
subst 9376 9372 9138 9383 9385
* 9159 1
* 5 9377
= 9387 9388
spec 85 9135 3733
spec 9389 112 9390
subst 9371 9373 9139 9386 9391
refl 9368
law 9393
subst 9370 9362 9139 9392 9394
+ 1 9365
= 9366 9396
spec 53 9136 1705
refl 9363
law 9399
subst 9397 9361 9136 9398 9400
subst 9367 9368 9317 9395 9401
* 9159 304
+ 9364 9387
= 9403 9404
* 9249 8
* 9249 5
* 9249 1
+ 9407 9408
= 9406 9409
all 9410
spec 74 9136 1705
spec 9411 51 9412
spec 9405 112 9413
subst 9360 9363 9317 9402 9414
refl 9327
law 9416
subst 9359 9325 9317 9415 9417
subst 9331 9332 9318 9357 9418
* 9294 1
+ 9387 882
= 9420 9421
* 9250 1
+ 9408 59
= 9423 9424
all 9425
spec 80 9136 1705
spec 9426 17 9427
spec 9422 3805 9428
subst 9316 9327 9318 9419 9429
subst 9316 9318 9153 9324 9430
refl 9313
law 9432
subst 9315 9307 9153 9431 9433
+ 1 9310
= 9311 9435
= 9309 1
* 64 51
* 64 112
+ 9438 9439
* 1307 51
* 1307 127
+ 9441 9442
= 9443 1
+ 64 9439
+ 1307 9442
= 9446 9174
* 1307 1
* 5 70
= 9448 9449
spec 85 5 3733
spec 9450 112 9451
refl 9445
law 9453
subst 9447 9439 9134 9452 9454
+ 1 9442
= 9443 9456
spec 53 64 1705
refl 9440
law 9459
subst 9457 9438 64 9458 9460
subst 9444 9445 9298 9455 9461
* 1307 304
+ 9441 9448
= 9463 9464
* 9135 8
* 9135 5
* 9135 1
+ 9467 9468
= 9466 9469
all 9470
spec 74 64 1705
spec 9471 51 9472
spec 9465 112 9473
subst 9437 9440 9298 9462 9474
refl 9308
law 9476
subst 9436 9306 9298 9475 9477
subst 9312 9313 9299 9434 9478
* 9295 1
+ 9448 9420
= 9480 9481
* 9205 1
+ 9468 59
= 9483 9484
all 9485
spec 80 64 1705
spec 9486 9291 9487
spec 9482 3805 9488
subst 9297 9308 9299 9479 9489
subst 9297 9299 9155 9305 9490
* 9292 329
* 9295 420
= 9493 9480
= 420 1
spec 8909 51 8910
= 1 3873
= 3873 1
= 8694 193
add0 112
law 9500
refl 3840
law 9502
subst 9499 3535 112 9501 9503
addS 112 0
law 9505
subst 9498 3840 329 9504 9506
refl 3836
law 9508
subst 9497 3836 329 9507 9509
subst 9495 3836 3805 9496 9510
refl 9492
law 9512
subst 9494 329 3805 9511 9513
* 1 420
= 9148 9515
= 9147 1
+ 64 9136
+ 9518 17
+ 1307 9159
+ 9520 1
+ 1307 9188
= 9521 9522
spec 9284 9136 9285
spec 9523 17 9524
= 9147 3832
= 9146 1
* 1 9198
* 5 25
+ 1307 59
= 9529 9530
spec 73 5 8568
spec 9531 9135 9532
= 9146 59
= 9130 1
= 9130 42
spec 3738 17 3739
refl 1020
law 9538
subst 9536 934 9135 9537 9539
subst 9535 9205 9198 9214 9540
refl 1023
law 9542
subst 9534 1020 9198 9541 9543
subst 9527 9528 9518 9533 9544
refl 1024
law 9546
subst 9526 1023 9518 9545 9547
subst 9517 9519 9292 9525 9548
refl 1025
law 9550
subst 9516 1024 9292 9549 9551
subst 9290 9492 9293 9514 9552
subst 9290 9293 9155 9491 9553
refl 1026
law 9555
subst 9289 1025 9155 9554 9556
subst 9151 9156 9145 9288 9557
subst 9150 1026 9145 9558 9556
+ 9139 9198
+ 9136 9560
+ 9134 9561
+ 64 9562
+ 17 9563
+ 17 9158
+ 9162 9565
+ 9159 9566
+ 9157 9567
+ 1307 9568
+ 112 9569
= 9570 1
+ 17 9562
+ 64 9572
+ 112 9568
+ 1307 9574
= 9575 9174
= 9574 1
+ 17 9561
+ 9134 9578
+ 112 9567
+ 9157 9580
= 9581 9181
= 9580 1
+ 17 9560
+ 9136 9584
+ 112 9566
+ 9159 9586
= 9587 9188
= 9586 1
+ 9139 9199
+ 112 9565
+ 9162 9591
= 9592 9195
refl 9590
law 9594
subst 9593 9199 9141 9204 9595
+ 112 9195
+ 9162 113
= 9597 9598
spec 3869 9139 3870
spec 9599 9198 9600
subst 9589 9590 9142 9596 9601
refl 9585
law 9603
subst 9588 9584 9142 9602 9604
+ 112 9188
+ 9159 113
= 9606 9607
spec 3869 9136 3870
spec 9608 9560 9609
subst 9583 9585 9143 9605 9610
refl 9579
law 9612
subst 9582 9578 9143 9611 9613
+ 112 9181
+ 9157 113
= 9615 9616
spec 3869 9134 3870
spec 9617 9561 9618
subst 9577 9579 9144 9614 9619
refl 9573
law 9621
subst 9576 9572 9144 9620 9622
+ 112 9174
+ 1307 113
= 9624 9625
spec 3869 64 3870
spec 9626 9562 9627
subst 9571 9573 9145 9623 9628
= 9132 113
= 9131 1
+ 1 798
+ 51 9632
* 9633 9198
+ 5 452
+ 51 9635
* 9636 9565
= 9637 1
+ 9134 9317
+ 64 9639
+ 9198 9640
+ 9157 9319
+ 1307 9642
+ 9565 9643
= 9644 1
+ 9139 9135
+ 9136 9646
+ 9134 9647
+ 64 9648
+ 5 9649
+ 9162 9158
+ 9159 9651
+ 9157 9652
+ 1307 9653
+ 17 9654
= 9655 1
+ 5 9648
+ 64 9657
+ 17 9653
+ 1307 9659
= 9660 9174
= 9659 1
+ 5 9647
+ 9134 9663
+ 17 9652
+ 9157 9665
= 9666 9181
= 9665 1
+ 5 9646
+ 9136 9669
+ 17 9651
+ 9159 9671
= 9672 9188
+ 17 9195
+ 9162 25
= 9674 9675
spec 8763 9139 8764
spec 9676 9135 9677
refl 9670
law 9679
subst 9673 9669 9560 9678 9680
+ 17 9188
+ 9159 25
= 9682 9683
spec 8763 9136 8764
spec 9684 9646 9685
subst 9668 9670 9561 9681 9686
refl 9664
law 9688
subst 9667 9663 9561 9687 9689
+ 17 9181
+ 9157 25
= 9691 9692
spec 8763 9134 8764
spec 9693 9647 9694
subst 9662 9664 9562 9690 9695
refl 9658
law 9697
subst 9661 9657 9562 9696 9698
+ 17 9174
+ 1307 25
= 9700 9701
spec 8763 64 8764
spec 9702 9648 9703
subst 9656 9658 9563 9699 9704
+ 9135 9640
+ 5 9706
+ 9158 9643
+ 17 9708
= 9709 25
= 9708 1
+ 9135 9639
+ 64 9712
+ 9158 9642
+ 1307 9714
= 9715 9174
= 9714 1
+ 9135 9317
+ 9134 9718
+ 9158 9319
+ 9157 9720
= 9721 9181
= 9720 1
+ 9135 9139
+ 9136 9724
+ 9158 9162
+ 9159 9726
= 9727 9188
spec 9212 9139 9213
refl 9725
law 9730
subst 9728 9724 9646 9729 9731
+ 9158 9188
+ 9159 9210
= 9733 9734
+ 8346 8
+ 8346 1
+ 5 9737
= 9736 9738
all 9739
spec 34 9135 1705
spec 9740 9136 9741
spec 9735 9139 9742
subst 9723 9725 9647 9732 9743
refl 9719
law 9745
subst 9722 9718 9647 9744 9746
+ 9158 9181
+ 9157 9210
= 9748 9749
spec 9740 9134 9741
spec 9750 9317 9751
subst 9717 9719 9648 9747 9752
refl 9713
law 9754
subst 9716 9712 9648 9753 9755
+ 9158 9174
+ 1307 9210
= 9757 9758
spec 9740 64 9741
spec 9759 9639 9760
subst 9711 9713 9649 9756 9761
refl 9707
law 9763
subst 9710 9706 9649 9762 9764
+ 9565 1
+ 17 9210
= 9766 9767
spec 8420 9135 8421
spec 9768 9640 9769
subst 9645 9707 9650 9765 9770
subst 9645 9650 9563 9705 9771
* 51 9198
* 9632 9198
+ 9773 9774
* 51 9565
* 9635 9565
+ 9776 9777
= 9778 1
+ 9198 9774
+ 9565 9777
= 9781 9766
= 9777 1
+ 9134 9139
+ 9518 9784
+ 9157 9162
+ 9520 9786
= 9787 1
+ 9136 9784
+ 64 9789
+ 9159 9786
+ 1307 9791
= 9792 9174
+ 9159 9181
+ 9157 9188
= 9794 9795
+ 9249 1
+ 5 9797
= 9252 9798
all 9799
spec 34 9136 1705
spec 9800 9134 9801
spec 9796 9139 9802
refl 9790
law 9804
subst 9793 9789 9639 9803 9805
spec 9523 9784 9524
subst 9788 9790 9640 9806 9807
* 798 9198
+ 9528 9809
* 5 9565
* 452 9565
+ 9811 9812
= 9813 1
+ 9518 9809
+ 9520 9812
= 9816 9521
= 9812 1
* 798 5
* 798 9135
+ 9819 9820
* 452 17
* 452 9158
+ 9822 9823
= 9824 1
+ 9134 9820
+ 9157 9823
= 9827 9181
= 9823 1
* 112 9135
* 1 9830
* 127 9158
* 5 9832
= 9833 59
= 9832 1
* 934 112
* 3423 127
= 9837 3737
refl 9836
law 9839
subst 9838 934 9135 9537 9840
= 1 9837
* 3423 1
* 127 882
= 9843 9844
spec 3752 17 3753
spec 9845 112 9846
subst 9842 9836 9830 9847 9840
subst 9835 9836 9372 9841 9848
subst 9835 9372 9138 9383 9849
refl 9831
law 9851
subst 9834 9830 9138 9850 9852
spec 3732 9135 3734
subst 9829 9831 9139 9853 9854
refl 9826
law 9856
subst 9828 9820 9139 9855 9857
+ 1 9823
= 9824 9859
= 9822 1
* 1 148
* 5 146
= 9863 59
spec 3738 5 3739
refl 9862
law 9866
subst 9864 148 355 9865 9867
spec 3732 5 3734
subst 9861 9862 9134 9868 9869
refl 9821
law 9871
subst 9860 9819 9134 9870 9872
subst 9825 9826 9784 9858 9873
* 452 25
+ 9822 3730
= 9875 9876
* 5141 8
* 5141 5
* 5141 1
+ 9879 9880
= 9878 9881
all 9882
spec 74 798 1705
spec 9883 5 9884
spec 9877 9135 9885
subst 9818 9821 9784 9874 9886
refl 9815
law 9888
subst 9817 9809 9784 9887 9889
+ 1 9812
= 9813 9891
refl 9810
law 9893
subst 9892 9528 9518 9533 9894
subst 9814 9815 9785 9890 9895
* 9635 1
+ 59 3730
= 9897 9898
spec 79 798 8594
spec 9899 9198 9900
subst 9783 9810 9785 9896 9901
subst 9783 9785 9640 9808 9902
refl 9780
law 9904
subst 9782 9774 9640 9903 9905
+ 1 9777
= 9778 9907
= 9776 1
* 51 9135
+ 218 9910
* 51 9158
+ 5746 9912
= 9913 1
+ 5 9910
+ 17 9912
= 9916 25
spec 56 9135 1705
refl 9915
law 9919
subst 9917 9910 9135 9918 9920
+ 1 9912
= 9913 9922
spec 56 5 1705
refl 9911
law 9925
subst 9923 218 5 9924 9926
subst 9914 9915 9198 9921 9927
* 51 25
+ 5746 55
= 9929 9930
* 51 8
+ 218 55
= 9932 9933
all 9934
spec 74 51 1705
spec 9935 5 9936
spec 9931 9135 9937
subst 9909 9911 9198 9928 9938
refl 9775
law 9940
subst 9908 9773 9198 9939 9941
subst 9779 9780 9641 9906 9942
* 9636 1
+ 55 9897
= 9944 9945
spec 8683 9632 8684
spec 9946 9198 9947
subst 9638 9775 9641 9943 9948
subst 9638 9641 9563 9772 9949
* 9633 1020
* 9636 9130
= 9952 9944
refl 9951
law 9954
subst 9953 1020 9198 9541 9955
* 1 9130
= 9131 9957
= 422 1
+ 9632 51
+ 9635 51
= 9961 1
+ 51 798
+ 1 9963
+ 5 304
+ 51 8
= 9965 9966
spec 34 1 1705
spec 33 51 9968
spec 9967 798 9969
+ 798 51
+ 1 9971
+ 452 51
+ 5 9973
= 9974 8
+ 1 452
= 5136 9976
spec 15 798 1705
spec 9977 51 9978
refl 9972
law 9980
subst 9975 9971 9963 9979 9981
+ 9635 1
+ 5 5136
= 9983 9984
spec 22 798 8463
spec 9985 51 9986
subst 9962 9972 9964 9982 9987
subst 9962 9964 9633 9970 9988
s 9632
= 1 9961
+ 9632 0
s 9992
+ 9635 0
s 9994
= 9995 193
add0 9632
law 9997
refl 9993
law 9999
subst 9996 9992 9632 9998 10000
addS 9632 0
law 10002
subst 9962 9993 9990 10001 10003
refl 9960
law 10005
subst 9991 9960 9990 10004 10006
= 422 193
= 421 1
* 3805 1
* 3861 5
= 10011 1
+ 55 882
+ 218 2991
= 10014 1
+ 1 882
+ 5 2991
= 10017 8
refl 10016
law 10019
subst 10018 882 798 3740 10020
+ 1 2991
= 10014 10022
refl 10013
law 10024
subst 10023 55 1 9065 10025
subst 10015 10016 9632 10021 10026
* 3861 1
+ 55 2916
= 10028 10029
spec 8683 112 8684
spec 10030 1 10031
subst 10012 10013 9632 10027 10032
= 421 64
refl 616
law 10035
subst 10034 329 3805 9511 10036
subst 10009 10010 9632 10033 10037
refl 1019
law 10039
subst 10008 616 9632 10038 10040
subst 9959 9990 9960 10007 10041
subst 9959 9960 9633 9989 10042
refl 1021
law 10044
subst 9958 1019 9633 10043 10045
subst 9631 9951 9634 9956 10046
subst 9631 9634 9563 9950 10047
refl 1022
law 10049
subst 9630 1021 9563 10048 10050
subst 9133 9564 9145 9629 10051
subst 9133 9145 1026 9559 10052
gen 10053
gen 10054
gen 10055
gen 10056
mp 1031 9129 10057
intro 10058
imp 1000 7874
all 10060
imp 10061 89
all 10062
imp 10063 89
imp 204 10064
all 10065
spec 10065 1 1705
spec 92 1 1705
mp 92 10067 10068
intro 10069
imp 628 7874
all 10071
imp 10072 89
all 10073
imp 10074 89
imp 292 10075
imp 10065 10076
all 10077
= 7 0
imp 10079 89
all 10080
imp 10081 89
imp 10082 1009
all 10083
imp 10084 89
all 10085
imp 10086 89
imp 97 10087
ind 10065
* 6 112
s 10090
* 10091 1
* 238 0
s 10093
= 10092 10094
imp 10095 89
all 10096
imp 10097 89
imp 10082 10098
all 10099
spec 10085 0 1705
spec 181 1 1705
imp 97 186
imp 236 10103
= 330 17
imp 10105 89
all 10106
imp 10107 89
imp 108 5836
imp 10108 10109
all 10110
spec 125 193 1705
spec 10111 0 10112
spec 10104 1 10113
mp 10082 10114 1705
mp 97 10115 2453
mp 180 10102 10116
intro 10117
dne 10118
intro 10119
gen 10120
mp 10100 10101 10121
intro 10122
intro 10123
mp 10088 10089 10124
spec 7810 5 7811
mp 102 10126 7813
mp 292 10127 1705
mp 204 1705 10128
= 7 420
imp 10130 89
all 10131
imp 10132 89
* 7304 17
s 10134
= 7884 10135
imp 10136 89
all 10137
imp 10138 89
imp 10133 10139
all 10140
imp 10141 89
all 10142
imp 10143 89
* 961 5
= 10145 8090
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
= 113 112
imp 10152 89
all 10153
imp 10154 89
* 1071 5
= 10156 8102
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 4736 10163
imp 8032 10164
imp 7302 10165
imp 1487 10166
imp 1834 7348
imp 308 10168
all 10169
* 1148 5
s 8128
= 10171 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 292 10179
imp 2224 10180
imp 10170 10181
imp 1865 10182
all 10183
= 59 400
imp 10185 89
all 10186
imp 10187 89
imp 562 10188
imp 308 10189
all 10190
* 1180 5
* 6566 1
s 10193
= 10192 10194
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 292 10201
imp 956 10202
imp 10191 10203
imp 2234 10204
all 10205
all 10206
spec 977 112 1705
spec 10207 17 10208
spec 10184 17 10209
spec 10167 5 10210
mp 945 10211 1705
mp 952 10212 1705
spec 92 17 1705
mp 10155 10213 10214
mp 1201 10215 1705
= 7 531
imp 10217 89
all 10218
imp 10219 89
* 8233 17
s 10221
= 8261 10222
imp 10223 89
all 10224
imp 10225 89
imp 10220 10226
all 10227
imp 10228 89
all 10229
imp 10230 89
= 7 748
imp 10232 89
all 10233
imp 10234 89
* 7560 1
* 7591 17
s 10237
= 10236 10238
imp 10239 89
all 10240
imp 10241 89
imp 10235 10242
all 10243
imp 10244 89
all 10245
imp 10246 89
* 127 10222
+ 10248 17
* 8233 10249
s 10250
= 8261 10251
imp 10252 89
all 10253
imp 10254 89
imp 10220 10255
all 10256
* 17 8090
+ 10258 1
spec 10245 10259 1705
* 1180 1
= 10261 5
imp 10262 89
all 10263
imp 10264 89
s 8338
* 7938 10266
* 112 10266
+ 10268 5
* 7304 10269
s 10270
= 1 10251
* 8233 1
s 10273
* 127 10274
+ 10275 1
* 8233 10276
s 10277
* 8235 10274
= 10278 10279
* 7591 1
s 10281
* 5 10282
+ 10283 1
* 7591 10284
s 10285
* 7591 5
s 10287
* 10288 10282
= 10286 10289
all 10290
spec 988 7304 1705
spec 10291 112 10292
spec 10280 5 10293
refl 10271
law 10295
subst 10272 10271 10267 10294 10296
= 1 127
imp 10298 89
* 8235 10222
= 8261 10300
imp 10301 89
all 10302
imp 10303 89
* 7591 252
s 10305
= 10261 10306
imp 10307 89
all 10308
imp 10309 89
* 10306 5
= 10261 10311
imp 10312 89
all 10313
imp 10314 89
imp 10310 10315
= 8185 17
imp 10317 89
all 10318
imp 10319 89
= 8185 69
imp 10321 89
all 10322
imp 10323 89
imp 10320 10324
all 10325
* 193 395
s 10327
spec 893 10328 1705
spec 10326 7938 10329
spec 10316 10266 10330
= 7 252
imp 10332 89
all 10333
imp 10334 89
= 10236 10306
imp 10336 89
all 10337
imp 10338 89
imp 2287 10339
spec 10340 1 1705
spec 210 1 1705
spec 209 127 10342
spec 896 1 1705
spec 895 127 10344
mp 10220 10345 1705
mp 1556 10343 10346
mp 10299 10347 1705
mp 10335 10341 10348
mp 8265 10331 10349
mp 10304 1705 10350
intro 10351
* 7591 112
s 10353
* 10306 10354
= 10236 10355
imp 10356 89
all 10357
imp 10358 89
subst 2299 1 127 1705 2417
* 748 400
s 10361
* 10362 1
= 10363 5
imp 10364 89
all 10365
imp 10366 89
* 10266 7938
= 1 10300
* 8235 1
* 1 8235
= 10370 10371
spec 66 7938 1705
spec 10372 10266 10373
refl 10267
law 10375
subst 10369 10267 10368 10374 10376
* 6536 1
= 10378 10222
imp 10379 89
all 10380
imp 10381 89
= 10363 10354
imp 10383 89
all 10384
imp 10385 89
* 10354 5
= 10363 10387
imp 10388 89
all 10389
imp 10390 89
imp 10386 10391
* 1756 511
s 10393
* 10394 1
= 10395 17
imp 10396 89
all 10397
imp 10398 89
= 10395 69
imp 10400 89
all 10401
imp 10402 89
imp 10399 10403
all 10404
spec 893 6507 1705
spec 10405 10266 10406
spec 10392 7938 10407
* 6507 17
= 10409 10266
spec 10380 17 1705
mp 10410 10411 1705
intro 10412
mp 10382 10408 10413
subst 10367 10368 10267 10377 10414
subst 10359 127 1 10360 10415
mp 10304 1705 10416
intro 10417
mp 10299 10352 10418
intro 10419
dne 10420
subst 10265 10267 10271 10297 10421
intro 10422
gen 10423
mp 10257 10260 10424
intro 10425
mp 10247 1705 10426
intro 10427
gen 10428
mp 10148 1705 10429
intro 10430
dne 10431
mp 10231 1705 10432
intro 10433
gen 10434
mp 10151 10216 10435
intro 10436
dne 10437
mp 10144 1705 10438
intro 10439
gen 10440
mp 10063 10129 10441
intro 10442
dne 10443
intro 10444
intro 10445
gen 10446
mp 10078 10125 10447
mp 10066 10070 10448
intro 10449
intro 10450
gen 10451
gen 10452
mp 1018 10059 10453
intro 10454
s 148
* 17 10456
+ 10457 5
* 112 10458
s 10459
= 10460 1
* 17 17
* 5 10462
* 1 10463
+ 4511 1307
+ 10464 10465
+ 51 10466
s 934
* 10468 10456
= 1 10469
= 10469 1
+ 51 1307
+ 51 4511
* 10472 10473
+ 51 9135
+ 51 355
* 10475 10476
= 10477 1
+ 10464 1307
+ 10473 10479
* 5 9138
+ 10481 9135
+ 10476 10482
= 10483 1
+ 4511 10479
+ 51 10485
+ 355 10482
+ 51 10487
= 10488 304
+ 10481 1
+ 355 10490
+ 355 1
+ 10481 10492
= 10491 10493
+ 5572 8
+ 5572 1
+ 5 10496
= 10495 10497
all 10498
spec 34 4511 1705
spec 10499 10464 10500
spec 10494 1307 10501
refl 10486
law 10503
subst 10489 10485 10466 10502 10504
+ 10476 1
+ 51 10492
= 10506 10507
+ 8679 1
= 10509 9966
all 10510
spec 23 51 1705
spec 10511 4511 10512
spec 10508 10479 10513
subst 10484 10486 10467 10505 10514
* 51 10473
* 1307 10473
+ 10516 10517
* 51 10476
* 9135 10476
+ 10519 10520
= 10521 1
+ 10473 10517
+ 10476 10520
= 10524 10506
= 10520 1
+ 1307 10464
+ 9135 1
+ 1 9135
= 10528 10529
spec 15 1307 1705
spec 10530 10464 10531
* 1307 4511
+ 9441 10533
* 9135 51
* 9135 355
+ 10535 10536
= 10537 1
+ 1307 10533
+ 9135 10536
= 10540 10528
= 10536 1
* 1 10462
* 5 10543
* 5 9137
* 17 10545
= 10546 1
* 64 10462
spec 9450 10462 9451
* 59 10462
* 69 9137
* 1 9137
= 10551 10552
= 70 4511
spec 66 5 1705
spec 10554 1 10555
refl 10550
law 10557
subst 10553 59 64 10556 10558
= 1 10551
* 148 1
* 112 59
= 10561 10562
all 10563
spec 86 5 1705
spec 10564 1 10565
spec 84 10462 10566
subst 10560 10550 10544 10567 10558
subst 10547 10550 10548 10559 10568
subst 10547 10548 10464 10549 10569
* 17 4511
* 5 10571
* 112 355
* 17 10573
= 10574 70
= 10573 1
* 4511 17
* 355 1
* 5 882
= 10578 10579
spec 85 17 3733
spec 10580 17 10581
* 70 17
* 148 112
= 10584 798
= 882 798
spec 66 17 1705
spec 10586 1 10587
refl 10583
law 10589
subst 10585 70 4511 10588 10590
= 1 10584
spec 9380 1 9381
spec 10563 17 10593
subst 10592 10583 10571 10594 10590
subst 10576 10583 10577 10591 10595
subst 10576 10577 10543 10582 10596
refl 10572
law 10598
subst 10575 10571 10543 10597 10599
* 17 882
= 9468 10601
spec 10564 17 10565
spec 10602 4511 10603
subst 10542 10572 10544 10600 10604
subst 10542 10544 10464 10570 10605
refl 10539
law 10607
subst 10541 10533 10464 10606 10608
+ 1 10536
= 10537 10610
spec 53 1307 1705
refl 10534
law 10613
subst 10611 9441 1307 10612 10614
subst 10538 10539 10527 10609 10615
* 9135 304
+ 10535 9468
= 10617 10618
* 9158 8
* 9158 5
+ 10621 9377
= 10620 10622
all 10623
spec 74 1307 1705
spec 10624 51 10625
spec 10619 4511 10626
subst 10526 10534 10527 10616 10627
subst 10526 10527 10479 10532 10628
refl 10523
law 10630
subst 10525 10517 10479 10629 10631
+ 1 10520
= 10521 10633
= 10519 1
* 51 51
* 51 4511
+ 10636 10637
* 51 355
+ 10636 10639
= 10640 1
+ 51 10637
+ 51 10639
= 10643 304
spec 56 4511 1705
refl 10642
law 10646
subst 10644 10637 4511 10645 10647
+ 1 10639
= 10640 10649
spec 56 51 1705
refl 10638
law 10652
subst 10650 10636 51 10651 10653
subst 10641 10642 10473 10648 10654
* 51 304
+ 10636 55
= 10656 10657
spec 9935 51 9936
spec 10658 4511 10659
subst 10635 10638 10473 10655 10660
refl 10518
law 10662
subst 10634 10516 10473 10661 10663
subst 10522 10523 10480 10632 10664
* 10475 1
+ 55 9468
= 10666 10667
spec 8683 1307 8684
spec 10668 10473 10669
subst 10478 10518 10480 10665 10670
subst 10478 10480 10467 10515 10671
* 10472 979
* 10475 10456
= 10674 10666
= 10456 1
+ 4511 51
+ 1 355
= 10492 10678
spec 15 4511 1705
spec 10679 51 10680
s 4511
+ 355 51
= 1 10683
= 10683 1
+ 4511 0
s 10686
+ 355 0
s 10688
= 10689 193
add0 4511
law 10691
refl 10687
law 10693
subst 10690 10686 4511 10692 10694
addS 4511 0
law 10696
subst 10685 10687 10682 10695 10697
refl 10677
law 10699
subst 10684 10677 10682 10698 10700
= 10456 193
refl 979
law 10703
subst 10702 70 4511 10588 10704
subst 10676 10682 10677 10701 10705
subst 10676 10677 10473 10681 10706
refl 10673
law 10708
subst 10675 979 10473 10707 10709
* 1 10456
= 10469 10711
= 10468 1
+ 1307 51
spec 10530 51 10531
s 1307
+ 9135 51
= 1 10717
= 10717 1
+ 1307 0
s 10720
+ 9135 0
s 10722
= 10723 193
add0 1307
law 10725
refl 10721
law 10727
subst 10724 10720 1307 10726 10728
addS 1307 0
law 10730
subst 10719 10721 10716 10729 10731
refl 10714
law 10733
subst 10718 10714 10716 10732 10734
= 10468 193
spec 10586 5 10587
refl 984
law 10738
subst 10736 69 1307 10737 10739
subst 10713 10716 10714 10735 10740
subst 10713 10714 10472 10715 10741
refl 985
law 10743
subst 10712 984 10472 10742 10744
subst 10471 10673 10474 10710 10745
subst 10471 10474 10467 10672 10746
subst 10470 985 10467 10747 10744
+ 10466 51
+ 355 9135
+ 10481 10750
+ 10751 51
= 10752 1
+ 51 10465
+ 10464 10754
+ 10481 304
+ 51 10490
= 10756 10757
* 17 9161
+ 10759 8
+ 10759 1
+ 5 10761
= 10760 10762
all 10763
spec 34 10464 1705
spec 10764 51 10765
spec 10758 10465 10766
+ 10465 51
+ 10464 10768
+ 10750 51
+ 10481 10770
= 10771 10490
= 10770 1
+ 4511 10472
+ 355 304
= 10775 10507
spec 10499 51 10500
spec 10776 1307 10777
+ 4511 10714
+ 355 10717
= 10780 10492
refl 10779
law 10782
subst 10781 10714 10472 10715 10783
+ 10750 1
+ 355 10528
= 10785 10786
+ 5572 5
+ 10788 1
= 10789 10495
all 10790
spec 23 4511 1705
spec 10791 1307 10792
spec 10787 51 10793
subst 10773 10779 10774 10784 10794
subst 10773 10774 10754 10778 10795
refl 10769
law 10797
subst 10772 10768 10754 10796 10798
+ 10751 1
+ 10481 10785
= 10800 10801
+ 10759 5
+ 10803 1
= 10804 10760
all 10805
spec 23 10464 1705
spec 10806 10465 10807
spec 10802 51 10808
subst 10753 10769 10755 10799 10809
subst 10753 10755 10467 10767 10810
s 10466
= 1 10752
+ 10466 0
s 10814
+ 10751 0
s 10816
= 10817 193
add0 10466
law 10819
refl 10815
law 10821
subst 10818 10814 10466 10820 10822
addS 10466 0
law 10824
subst 10753 10815 10812 10823 10825
refl 10749
law 10827
subst 10813 10749 10812 10826 10828
= 10460 193
= 10459 1
* 1 1307
+ 10832 5
+ 1 10833
* 17 10834
* 5 9135
+ 10836 17
+ 5 10837
* 112 10838
= 10839 1
* 17 10833
+ 70 10841
* 112 10837
+ 148 10843
= 10844 1
+ 4511 10841
+ 355 10843
= 10847 10492
= 10843 1
* 17 10832
+ 10850 69
* 112 10836
+ 10852 934
= 10853 1
+ 10464 69
+ 10481 934
= 10856 10490
refl 10855
law 10858
subst 10857 69 1307 10737 10859
+ 1 934
= 10853 10861
= 10852 1
* 17 1307
* 1 10864
* 5 9830
= 10866 59
= 9830 1
* 1307 17
spec 10602 17 10603
* 69 17
= 9836 798
refl 10871
law 10873
subst 10872 69 1307 10737 10874
= 1 9836
* 934 1
* 112 70
= 10877 10878
spec 9380 5 9381
spec 10879 17 10880
subst 10876 10871 10864 10881 10874
subst 10868 10871 10869 10875 10882
subst 10868 10869 10463 10870 10883
refl 10865
law 10885
subst 10867 10864 10463 10884 10886
* 4511 1307
spec 10580 1307 10581
* 70 1307
* 148 9135
= 10891 9136
refl 10890
law 10893
subst 10892 70 4511 10588 10894
= 1 10891
spec 10563 1307 10593
subst 10896 10890 10850 10897 10894
subst 10863 10890 10888 10895 10898
subst 10863 10888 10865 10889 10899
subst 10863 10865 10464 10887 10900
refl 10851
law 10902
subst 10862 10850 10464 10901 10903
subst 10854 10855 10479 10860 10904
+ 10836 1
* 112 10906
+ 10852 882
= 10907 10908
spec 9350 10832 9351
spec 10909 5 10910
subst 10849 10851 10479 10905 10911
refl 10846
law 10913
subst 10848 10841 10479 10912 10914
+ 1 10843
= 10844 10916
refl 10842
law 10918
subst 10917 70 4511 10588 10919
subst 10845 10846 10485 10915 10920
spec 9350 1 9351
spec 8531 10833 10922
subst 10840 10842 10485 10921 10923
subst 10840 10485 10466 10502 10924
= 10459 882
= 10458 1
+ 10833 1
+ 10837 5
= 10929 1
+ 10832 13
+ 10836 8
+ 5 10906
= 10932 10933
* 17 9158
+ 10935 8
+ 10935 1
+ 5 10937
= 10936 10938
all 10939
spec 34 10832 1705
spec 10940 1 10941
spec 10934 5 10942
+ 10832 8
+ 10836 18
= 10945 10906
refl 10944
law 10947
subst 10946 8 13 8721 10948
+ 10837 1
+ 10836 25
= 10950 10951
+ 10935 5
+ 10953 1
= 10954 10936
all 10955
spec 23 10832 1705
spec 10956 5 10957
spec 10952 1 10958
subst 10930 10944 10931 10949 10959
subst 10930 10931 10834 10943 10960
= 10458 13
= 10457 1
* 5 10473
* 17 10476
= 10965 1
+ 5 10832
spec 7847 10832 7848
* 5 4511
+ 8515 10969
* 17 355
+ 8518 10971
= 10972 1
+ 5 10969
+ 17 10971
= 10975 25
= 10971 1
* 64 17
spec 9450 17 9451
* 59 17
* 69 112
= 10981 798
refl 10980
law 10983
subst 10982 59 64 10556 10984
= 1 10981
spec 84 17 10566
subst 10986 10980 10969 10987 10984
subst 10977 10980 10978 10985 10988
subst 10977 10978 10832 10979 10989
refl 10974
law 10991
subst 10976 10969 10832 10990 10992
+ 1 10971
= 10972 10994
refl 10970
law 10996
subst 10995 8515 5 3502 10997
subst 10973 10974 10967 10993 10998
spec 8547 4511 8548
subst 10966 10970 10967 10999 11000
subst 10966 10967 10833 10968 11001
= 10457 70
refl 980
law 11004
subst 11003 979 10473 10707 11005
subst 10963 10964 10833 11002 11006
refl 981
law 11008
subst 10962 980 10833 11007 11009
subst 10927 10928 10834 10961 11010
refl 982
law 11012
subst 10926 981 10834 11011 11013
subst 10831 10835 10466 10925 11014
refl 983
law 11016
subst 10830 982 10466 11015 11017
subst 10461 10812 10749 10829 11018
subst 10461 10749 10467 10811 11019
subst 10461 10467 985 10748 11020
gen 11021
gen 11022
gen 11023
mp 989 10455 11024
intro 11025
* 5851 5
* 6507 1
s 11028
= 11027 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
= 58 252
imp 11037 89
all 11038
spec 7301 193 1705
spec 483 1 1705
mp 483 11040 11041
imp 1117 186
imp 7144 11043
spec 10111 17 10112
spec 11044 112 11045
+ 193 5
= 11047 17
spec 998 5 1705
+ 6 17
= 11050 1
+ 51 13
+ 168 5
= 1 11053
= 11053 1
+ 3803 5
= 11056 1
+ 51 18
= 11058 304
refl 9966
law 11060
subst 11059 8 13 8721 11061
+ 3803 1
+ 51 25
= 11063 11064
spec 10511 5 10512
spec 11065 1 11066
subst 11057 9966 11052 11062 11067
= 11053 13
= 168 1
+ 5 51
spec 7847 51 7848
= 1 3831
= 3831 1
+ 5 0
s 11075
= 3839 193
add0 5
law 11078
refl 11076
law 11080
subst 11077 11075 5 11079 11081
addS 5 0
law 11083
subst 11074 11076 6 11082 11084
refl 11071
law 11086
subst 11073 11071 6 11085 11087
subst 11070 11071 8679 11072 11088
refl 7
law 11090
subst 11069 6 8679 11089 11091
subst 11055 10509 11052 11068 11092
subst 11054 7 11052 11093 11091
+ 304 5
spec 10511 1 10512
spec 10510 5 11096
= 11050 42
= 6 1
+ 1 51
spec 15 1 1705
spec 14 51 11101
= 1 11071
= 11071 1
+ 1 0
s 11105
= 11076 193
add0 1
law 11108
refl 11106
law 11110
subst 11107 11105 1 11109 11111
addS 1 0
law 11113
subst 11104 11106 193 11112 11114
refl 11100
law 11116
subst 11103 11100 193 11115 11117
subst 11099 11100 304 11102 11118
refl 11047
law 11120
subst 11098 193 304 11119 11121
subst 11051 11095 11052 11097 11122
subst 11051 11052 7 11094 11123
subst 11051 7 17 1705 11124
mp 11048 11049 11125
intro 11126
mp 1000 11046 11127
mp 2143 11128 1705
mp 4736 11042 11129
* 7442 5
s 10378
= 11131 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
* 5851 1
* 5850 5850
* 5850 11141
s 11142
= 11140 11143
imp 11144 89
all 11145
= 304 5850
imp 11147 89
all 11148
imp 11149 89
spec 932 957 1705
= 304 421
imp 11152 89
all 11153
imp 11154 89
imp 308 11155
imp 8036 11156
spec 816 168 1705
spec 11157 252 11158
mp 4990 11159 8067
mp 1865 11160 1705
mp 11150 11151 11161
* 531 400
s 11163
* 11164 5
s 10363
= 11165 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
* 420 17
* 420 7441
* 11174 11175
+ 11176 5
* 7442 11177
= 11178 11132
imp 11179 89
all 11180
imp 11181 89
* 329 5850
* 2334 11183
+ 11184 1
spec 11171 11185 1705
* 5851 11185
* 6507 11184
s 11188
= 11187 11189
spec 11180 11184 1705
= 11178 1
* 5851 11184
+ 11193 11140
* 7442 11176
+ 11195 11131
= 11196 1
+ 11193 11143
* 7441 7441
* 7441 11199
s 11200
+ 11195 11201
= 11202 1
* 1070 11184
s 11204
+ 11193 11205
* 6420 11176
s 11207
+ 11195 11208
= 11209 1
+ 5851 1070
* 11211 11184
s 11212
+ 7442 6420
* 11214 11176
s 11215
* 1 11176
s 11217
= 11216 11218
= 1 6536
= 6536 1
+ 329 168
* 11222 395
s 11223
+ 420 329
* 11225 309
s 11226
= 11227 1
+ 5850 1070
s 11229
= 1 11214
+ 7442 1
+ 7441 1
s 11233
= 11232 11234
spec 11 5850 1705
spec 11235 1070 11236
refl 11211
law 11238
subst 11231 11211 11230 11237 11239
= 11227 193
* 11225 1
+ 600 616
= 11242 11243
+ 531 5
* 11245 1
* 531 1
+ 11247 59
= 11246 11248
all 11249
spec 80 329 1705
spec 11250 168 11251
spec 11244 395 11252
refl 11224
law 11254
subst 11241 11223 11229 11253 11255
subst 11228 11230 11211 11240 11256
s 3623
= 6536 11258
+ 329 17
s 11260
= 1 11225
addS 329 17
law 11263
refl 11222
law 11265
subst 11262 11222 11261 11264 11266
= 531 193
+ 420 112
= 1 11269
refl 11260
law 11271
subst 11270 11260 127 1705 11272
refl 420
law 11274
subst 11268 127 11260 11273 11275
subst 8690 11261 11222 11267 11276
refl 6507
law 11278
subst 11259 420 11222 11277 11279
subst 11221 11224 11211 11257 11280
subst 11220 6507 11211 11281 11279
refl 11213
law 11283
subst 11219 11211 6507 11282 11284
+ 11193 11204
s 11286
+ 11195 11207
s 11288
= 11289 193
= 1 11215
* 11214 1
* 7442 1
* 6420 1
+ 11293 11294
= 11292 11295
+ 11164 5
* 11297 1
* 11164 1
+ 11299 59
= 11298 11300
all 11301
spec 80 5851 1705
spec 11302 1070 11303
spec 11296 11184 11304
refl 11212
law 11306
subst 11291 11212 11286 11305 11307
refl 11287
law 11309
subst 11290 11286 11212 11308 11310
addS 11193 11204
law 11312
subst 11210 11287 11213 11311 11313
subst 11210 11213 11189 11285 11314
+ 11195 193
= 11202 11316
= 1 11207
= 11207 1
* 168 2334
* 395 11183
* 11320 11321
* 309 11175
* 1 11323
= 11324 11200
* 329 11174
= 1 11326
= 11326 1
* 168 5
* 329 11329
* 329 17
* 420 11331
= 11332 600
refl 11330
law 11334
subst 11333 11329 395 1705 11335
+ 10836 355
+ 1307 11337
+ 5 11338
= 1 11332
= 11332 1
+ 5 1307
* 3805 11342
* 3861 9140
= 11344 1
+ 11342 11337
+ 9140 1
+ 17 10528
= 11347 11348
spec 8420 1307 8421
spec 11349 11337 11350
* 51 11342
* 112 11342
+ 11352 11353
* 51 9140
* 127 9140
+ 11355 11356
= 11357 1
+ 11342 11353
+ 9140 11356
= 11360 11347
= 11356 1
+ 355 10836
+ 1 5572
= 10496 11364
spec 15 355 1705
spec 11365 10836 11366
* 112 1307
+ 148 11368
* 127 9135
+ 146 11370
= 11371 1
+ 355 11368
+ 5572 11370
= 11374 10496
= 11370 1
* 5 934
* 17 3423
= 11378 70
refl 11377
law 11380
subst 11379 934 9135 9537 11381
* 355 17
* 5572 1
* 17 2916
= 11384 11385
spec 10564 112 10565
spec 11386 17 11387
* 148 17
* 146 112
= 11390 798
refl 11389
law 11392
subst 11391 148 355 9865 11393
= 1 11390
* 146 1
* 127 70
= 11396 11397
spec 3752 5 3753
spec 11398 17 11399
subst 11395 11389 11368 11400 11393
subst 11376 11389 11383 11394 11401
subst 11376 11383 11377 11388 11402
subst 11376 11377 10836 11382 11403
refl 11373
law 11405
subst 11375 11368 10836 11404 11406
+ 1 11370
= 11371 11408
refl 11369
law 11410
subst 11409 148 355 9865 11411
subst 11372 11373 11363 11407 11412
* 127 25
+ 146 2916
= 11414 11415
* 252 8
+ 3748 2921
= 11417 11418
all 11419
spec 74 112 1705
spec 11420 5 11421
spec 11416 1307 11422
subst 11362 11369 11363 11413 11423
subst 11362 11363 11337 11367 11424
refl 11359
law 11426
subst 11361 11353 11337 11425 11427
+ 1 11356
= 11357 11429
= 11355 1
* 51 1307
+ 218 11432
+ 5746 9910
= 11434 1
+ 5 11432
+ 17 9910
= 11437 25
spec 56 1307 1705
refl 11436
law 11440
subst 11438 11432 1307 11439 11441
+ 1 9910
= 11434 11443
refl 11433
law 11445
subst 11444 218 5 9924 11446
subst 11435 11436 11342 11442 11447
spec 9931 1307 9937
subst 11431 11433 11342 11448 11449
refl 11354
law 11451
subst 11430 11352 11342 11450 11452
subst 11358 11359 11346 11428 11453
spec 10030 11342 10031
subst 11345 11354 11346 11454 11455
subst 11345 11346 11339 11351 11456
* 3805 11329
* 3861 11331
= 11459 10028
= 11331 1
* 3803 5
* 3805 17
= 11463 1
+ 218 69
+ 5746 934
= 11466 1
+ 5 69
+ 17 934
= 11469 25
refl 11468
law 11471
subst 11470 69 1307 10737 11472
= 11466 10861
refl 11465
law 11475
subst 11474 218 5 9924 11476
subst 11467 11468 11342 11473 11477
= 10010 10013
spec 8683 17 8684
spec 11479 5 11480
subst 11464 11465 11342 11478 11481
= 11331 4511
refl 11329
law 11484
subst 11483 168 3803 3851 11485
subst 11461 11462 11342 11482 11486
refl 11458
law 11488
subst 11460 11329 11342 11487 11489
* 1 11331
= 11332 11491
subst 11492 329 3805 9511 11335
subst 11341 11458 11343 11490 11493
subst 11341 11343 11339 11457 11494
subst 11340 11330 11339 11495 11335
+ 5 355
* 3803 11497
+ 17 5572
* 3805 11499
= 11500 1
+ 1307 10836
+ 11497 11502
+ 9135 10935
+ 11499 11504
= 11505 1
+ 355 11502
+ 5 11507
+ 5572 11504
+ 17 11509
= 11510 25
= 11509 1
+ 1307 11363
+ 5572 10935
+ 9135 11514
= 11515 10528
refl 11513
law 11517
subst 11516 11363 11337 11367 11518
+ 5572 10528
+ 9135 10496
= 11520 11521
+ 1219 8
+ 1219 1
+ 5 11524
= 11523 11525
all 11526
spec 34 355 1705
spec 11527 1307 11528
spec 11522 10836 11529
subst 11512 11513 11338 11519 11530
refl 11508
law 11532
subst 11511 11507 11338 11531 11533
+ 11499 1
+ 17 10496
= 11535 11536
spec 8420 355 8421
spec 11537 11502 11538
subst 11506 11508 11339 11534 11539
* 51 11497
* 17 11497
+ 11541 11542
* 51 11499
* 112 11499
+ 11544 11545
= 11546 1
+ 11497 11542
+ 11499 11545
= 11549 11535
= 11545 1
+ 69 10971
* 112 5572
+ 934 11553
= 11554 1
+ 1307 10971
+ 9135 11553
= 11557 10528
= 11553 1
* 1307 112
spec 10602 112 10603
* 934 127
= 11562 3737
refl 10981
law 11564
subst 11563 69 1307 10737 11565
= 1 11562
spec 10879 112 10880
subst 11567 10981 10971 11568 11565
subst 11559 10981 11560 11566 11569
subst 11559 11560 10836 11561 11570
refl 11556
law 11572
subst 11558 10971 10836 11571 11573
+ 1 11553
= 11554 11575
refl 11552
law 11577
subst 11576 69 1307 10737 11578
subst 11555 11556 11502 11574 11579
* 112 25
+ 934 882
= 11581 11582
spec 9350 5 9351
spec 11583 355 11584
subst 11551 11552 11502 11580 11585
refl 11548
law 11587
subst 11550 11542 11502 11586 11588
+ 1 11545
= 11546 11590
= 11544 1
+ 218 10639
* 51 5572
+ 5746 11594
= 11595 1
+ 5 10639
+ 17 11594
= 11598 25
spec 56 355 1705
refl 11597
law 11601
subst 11599 10639 355 11600 11602
+ 1 11594
= 11595 11604
refl 11593
law 11606
subst 11605 218 5 9924 11607
subst 11596 11597 11497 11603 11608
spec 9931 355 9937
subst 11592 11593 11497 11609 11610
refl 11543
law 11612
subst 11591 11541 11497 11611 11613
subst 11547 11548 11503 11589 11614
spec 11479 11497 11480
subst 11501 11543 11503 11615 11616
subst 11501 11503 11339 11540 11617
* 3803 2334
* 3805 11174
= 11620 10010
= 11174 1
* 3805 5
* 3861 17
= 11624 1
+ 218 148
+ 5746 146
= 11627 1
+ 5 148
+ 17 146
= 11630 25
refl 11629
law 11632
subst 11631 148 355 9865 11633
+ 1 146
= 11627 11635
refl 11626
law 11637
subst 11636 218 5 9924 11638
subst 11628 11629 11497 11634 11639
spec 10030 5 10031
subst 11625 11626 11497 11640 11641
= 11174 4511
refl 2334
law 11644
subst 11643 329 3805 9511 11645
subst 11622 11623 11497 11642 11646
refl 11619
law 11648
subst 11621 2334 11497 11647 11649
* 1 11174
= 11326 11651
refl 11320
law 11653
subst 11652 168 3803 3851 11654
subst 11328 11619 11498 11650 11655
subst 11328 11498 11339 11618 11656
subst 11328 11339 11330 11496 11657
subst 11328 11330 5850 11336 11658
subst 11327 11320 5850 11659 11654
* 7441 1
= 11661 11200
= 1 11323
= 11323 1
* 395 329
* 11665 5850
* 309 420
* 11667 7441
* 1 7441
= 11668 11669
* 309 1
= 11671 3623
spec 66 395 1705
spec 11672 329 11673
refl 11666
law 11675
subst 11670 11665 5850 11674 11676
= 1 11668
* 11667 1
* 309 600
= 11679 11680
* 400 5
* 11682 1
* 400 59
= 11683 11684
all 11685
spec 86 395 1705
spec 11686 329 11687
spec 11681 5850 11688
subst 11678 11666 11321 11689 11676
subst 11664 11666 11141 11677 11690
refl 11321
law 11692
subst 11663 11321 11141 11691 11693
refl 11142
law 11695
subst 11662 11141 11321 11694 11696
subst 11325 5850 11320 11660 11697
* 11174 1
* 6420 11699
* 11326 11671
= 11700 11701
* 6466 59
* 400 1
* 421 11704
= 11703 11705
all 11706
* 531 17
* 11708 59
* 532 70
= 11709 11710
all 11711
all 11712
spec 940 168 1705
spec 11713 395 11714
spec 11707 2334 11715
spec 11702 11183 11716
subst 11319 11322 11142 11698 11717
refl 11204
law 11719
subst 11318 11204 11142 11718 11720
refl 11198
law 11722
subst 11317 11142 11204 11721 11723
subst 11203 11206 11189 11315 11724
+ 11195 1
= 11196 11726
refl 11194
law 11728
subst 11727 11140 11143 1705 11729
subst 11197 11198 11189 11725 11730
+ 11176 1
* 7442 11732
+ 11195 11293
= 11733 11734
* 11164 8
+ 11165 11299
= 11736 11737
all 11738
spec 74 5851 1705
spec 11739 11184 11740
spec 11735 1 11741
subst 11192 11194 11189 11731 11742
mp 11190 11191 11743
intro 11744
mp 11182 11186 11745
intro 11746
mp 11173 1705 11747
intro 11748
gen 11749
mp 11146 11162 11750
intro 11751
dne 11752
mp 11139 1705 11753
intro 11754
gen 11755
mp 11039 11130 11756
intro 11757
dne 11758
mp 11036 1705 11759
intro 11760
gen 11761
mp 291 1705 11762
intro 11763
dne 11764
intro 11765
intro 11766
intro 11767
intro 11768
gen 11769
gen 11770
gen 11771
gen 11772
mp 978 11026 11773
intro 11774
* 3423 69
= 11776 1
* 112 83
* 112 69
* 127 11779
= 11780 1
* 112 9449
* 146 148
= 1 11783
spec 11398 70 11399
refl 936
law 11786
subst 11784 936 11782 11785 11787
= 11780 2916
= 11779 1
* 17 148
= 1 11791
= 11791 1
= 11791 70
refl 9449
law 11795
subst 11794 70 4511 10588 11796
subst 11793 10969 10832 10990 11797
subst 11792 9449 10832 11798 11796
* 17 64
= 11368 1
* 1 69
= 11377 59
refl 11802
law 11804
subst 11803 69 1307 10737 11805
* 4511 5
spec 10580 5 10581
* 70 5
= 11389 4511
refl 11809
law 11811
subst 11810 70 4511 10588 11812
= 1 11389
spec 10563 5 10593
subst 11814 11809 11800 11815 11812
subst 11801 11809 11807 11813 11816
subst 11801 11807 11802 11808 11817
subst 11801 11802 10832 11806 11818
= 11779 882
refl 83
law 11821
subst 11820 59 64 10556 11822
subst 11790 11800 10832 11819 11823
subst 11790 10832 9449 11799 11824
refl 11778
law 11826
subst 11789 83 9449 11825 11827
subst 11781 11782 936 11788 11828
spec 9845 59 9846
subst 11777 11778 936 11829 11830
gen 11831
gen 11832
gen 11833
gen 11834
mp 941 11775 11835
intro 11836
spec 923 1 1705
mp 308 11838 1705
* 168 1
* 17 10462
s 11841
= 11840 11842
imp 11843 89
all 11844
imp 11845 89
s 59
* 6 11847
= 11848 927
spec 11844 11847 1705
s 64
* 193 11851
* 1 1
* 1 11853
s 11854
= 11852 11855
* 6 5
s 11857
* 4851 11858
= 11859 1
+ 11853 11854
+ 11853 11861
+ 11853 11862
+ 1 11863
+ 1 11864
+ 1 11865
+ 51 11866
+ 51 11867
* 193 193
* 193 11869
s 11870
* 6 6
* 6 11872
s 11873
= 1 11874
= 11874 1
+ 11867 51
+ 925 926
+ 925 11878
+ 925 11879
+ 5 11880
+ 5 11881
+ 5 11882
+ 51 11883
+ 11884 51
= 11885 1
+ 11866 51
+ 51 11887
+ 11883 51
+ 51 11889
= 11890 304
= 11889 1
+ 51 11865
+ 1 11893
spec 9967 11865 9969
+ 11865 51
+ 1 11896
+ 11882 51
+ 5 11898
= 11899 8
= 11898 1
+ 51 11864
+ 1 11902
spec 9967 11864 9969
+ 11864 51
+ 1 11905
+ 11881 51
+ 5 11907
= 11908 8
= 11907 1
+ 51 11863
+ 1 11911
spec 9967 11863 9969
+ 11863 51
+ 1 11914
+ 11880 51
+ 5 11916
= 11917 8
= 11916 1
+ 51 11862
+ 11853 11920
+ 925 304
+ 925 1
+ 51 11923
= 11922 11924
+ 10462 8
+ 10462 1
+ 5 11927
= 11926 11928
all 11929
spec 34 11853 1705
spec 11930 51 11931
spec 11925 11862 11932
+ 11862 51
+ 11853 11934
+ 11879 51
+ 925 11936
= 11937 11923
= 11936 1
+ 51 11861
+ 11853 11940
spec 11925 11861 11932
+ 11861 51
+ 11853 11943
+ 11878 51
+ 925 11945
= 11946 11923
= 11945 1
+ 51 11854
+ 11853 11949
spec 11925 11854 11932
+ 11854 51
+ 11853 11952
+ 926 51
+ 925 11954
= 11955 11923
+ 926 1
+ 1 926
= 11957 11958
spec 15 11854 1705
spec 11959 51 11960
refl 11953
law 11962
subst 11956 11952 11949 11961 11963
+ 11878 1
+ 925 11957
= 11965 11966
+ 10462 5
+ 11968 1
= 11969 11926
all 11970
spec 23 11853 1705
spec 11971 11854 11972
spec 11967 51 11973
subst 11948 11953 11950 11964 11974
subst 11948 11950 11940 11951 11975
refl 11944
law 11977
subst 11947 11943 11940 11976 11978
+ 11879 1
+ 925 11965
= 11980 11981
spec 11971 11861 11972
spec 11982 51 11983
subst 11939 11944 11941 11979 11984
subst 11939 11941 11920 11942 11985
refl 11935
law 11987
subst 11938 11934 11920 11986 11988
+ 11880 1
+ 925 11980
= 11990 11991
spec 11971 11862 11972
spec 11992 51 11993
subst 11919 11935 11921 11989 11994
subst 11919 11921 11911 11933 11995
refl 11915
law 11997
subst 11918 11914 11911 11996 11998
+ 11881 1
+ 5 11990
= 12000 12001
spec 22 11863 8463
spec 12002 51 12003
subst 11910 11915 11912 11999 12004
subst 11910 11912 11902 11913 12005
refl 11906
law 12007
subst 11909 11905 11902 12006 12008
+ 11882 1
+ 5 12000
= 12010 12011
spec 22 11864 8463
spec 12012 51 12013
subst 11901 11906 11903 12009 12014
subst 11901 11903 11893 11904 12015
refl 11897
law 12017
subst 11900 11896 11893 12016 12018
+ 11883 1
+ 5 12010
= 12020 12021
spec 22 11865 8463
spec 12022 51 12023
subst 11892 11897 11894 12019 12024
subst 11892 11894 11867 11895 12025
refl 11888
law 12027
subst 11891 11887 11867 12026 12028
+ 11884 1
+ 51 12020
= 12030 12031
spec 10511 11866 10512
spec 12032 51 12033
subst 11886 11888 11868 12029 12034
s 11867
= 1 11885
+ 11867 0
s 12038
+ 11884 0
s 12040
= 12041 193
add0 11867
law 12043
refl 12039
law 12045
subst 12042 12038 11867 12044 12046
addS 11867 0
law 12048
subst 11886 12039 12036 12047 12049
refl 11877
law 12051
subst 12037 11877 12036 12050 12052
= 11874 193
= 11873 1
+ 1 11853
+ 1 12056
+ 51 12057
* 304 12058
+ 5 925
+ 5 12060
+ 51 12061
* 8679 12062
= 12063 1
+ 1 11862
+ 12058 12065
+ 5 11879
+ 12062 12067
= 12068 1
+ 12057 12065
+ 51 12070
+ 12061 12067
+ 51 12072
= 12073 304
= 12072 1
+ 12056 12065
+ 1 12076
+ 12060 12067
+ 5 12078
= 12079 8
= 12078 1
+ 11853 12065
+ 1 12082
+ 925 12067
+ 5 12084
= 12085 8
+ 925 8
+ 5 11923
= 12087 12088
spec 11930 1 11931
spec 12089 11862 12090
refl 12083
law 12092
subst 12086 12082 11864 12091 12093
+ 12060 1
= 12095 12088
spec 22 11853 8463
spec 12096 12065 12097
subst 12081 12083 11865 12094 12098
refl 12077
law 12100
subst 12080 12076 11865 12099 12101
+ 12061 1
+ 5 12095
= 12103 12104
spec 22 12056 8463
spec 12105 12065 12106
subst 12075 12077 11866 12102 12107
refl 12071
law 12109
subst 12074 12070 11866 12108 12110
+ 12062 1
+ 51 12103
= 12112 12113
spec 10511 12057 10512
spec 12114 12065 12115
subst 12069 12071 11867 12111 12116
* 51 12058
* 1 12058
+ 12118 12119
* 51 12062
* 5 12062
+ 12121 12122
= 12123 1
+ 12058 12119
+ 12062 12122
= 12126 12112
= 12122 1
* 1 12057
+ 52 12129
* 5 12061
+ 8515 12131
= 12132 1
+ 1 12129
+ 5 12131
= 12135 8
= 12131 1
* 1 12056
+ 11853 12138
* 5 12060
+ 925 12140
= 12141 11923
* 5 8
+ 925 59
= 12143 12144
spec 73 1 8568
spec 12145 11853 12146
refl 12139
law 12148
subst 12142 12138 11861 12147 12149
spec 12145 12056 12146
subst 12137 12139 11862 12150 12151
refl 12134
law 12153
subst 12136 12129 11862 12152 12154
+ 1 12131
= 12132 12156
refl 12130
law 12158
subst 12157 52 1 8576 12159
subst 12133 12134 12065 12155 12160
spec 8583 12057 8584
subst 12128 12130 12065 12161 12162
refl 12125
law 12164
subst 12127 12119 12065 12163 12165
+ 1 12122
= 12123 12167
= 12121 1
* 51 12057
+ 10636 12170
* 51 12061
+ 10636 12172
= 12173 1
+ 51 12170
+ 51 12172
= 12176 304
= 12172 1
* 51 12056
+ 55 12179
* 51 12060
+ 218 12181
= 12182 1
+ 1 12179
+ 5 12181
= 12185 8
= 12181 1
* 51 11853
+ 55 12188
* 51 925
+ 218 12190
= 12191 1
+ 1 12188
+ 5 12190
= 12194 8
spec 56 11853 1705
refl 12193
law 12197
subst 12195 12188 11853 12196 12198
+ 1 12190
= 12191 12200
refl 12189
law 12202
subst 12201 55 1 9065 12203
subst 12192 12193 12056 12199 12204
spec 9935 1 9936
spec 9934 11853 12206
subst 12187 12189 12056 12205 12207
refl 12184
law 12209
subst 12186 12179 12056 12208 12210
+ 1 12181
= 12182 12212
refl 12180
law 12214
subst 12213 55 1 9065 12215
subst 12183 12184 12057 12211 12216
spec 9934 12056 12206
subst 12178 12180 12057 12217 12218
refl 12175
law 12220
subst 12177 12170 12057 12219 12221
+ 1 12172
= 12173 12223
refl 12171
law 12225
subst 12224 10636 51 10651 12226
subst 12174 12175 12058 12222 12227
spec 10658 12057 10659
subst 12169 12171 12058 12228 12229
refl 12120
law 12231
subst 12168 12118 12058 12230 12232
subst 12124 12125 12066 12166 12233
spec 8683 1 8684
spec 8682 12058 12235
subst 12064 12120 12066 12234 12236
subst 12064 12066 11867 12117 12237
* 304 11869
* 8679 11872
= 12240 8680
= 11872 1
* 304 304
* 8679 8679
= 12244 1
+ 304 12056
spec 10510 12056 11096
* 1 304
+ 10656 12248
* 51 8679
* 5 8679
+ 12250 12251
= 12252 1
+ 304 12248
+ 8679 12251
= 12255 10509
= 12251 1
+ 52 11853
+ 8515 925
+ 1 925
= 12259 12260
refl 12258
law 12262
subst 12261 52 1 8576 12263
spec 8583 1 8584
subst 12257 12258 12056 12264 12265
refl 12254
law 12267
subst 12256 12248 12056 12266 12268
+ 1 12251
= 12252 12270
= 12250 1
+ 10636 218
= 12273 1
+ 51 55
+ 51 218
= 12276 304
refl 12275
law 12278
subst 12277 55 1 9065 12279
+ 1 218
= 12273 12281
refl 10657
law 12283
subst 12282 10636 51 10651 12284
subst 12274 12275 304 12280 12285
spec 10658 1 10659
subst 12272 10657 304 12286 12287
refl 12249
law 12289
subst 12271 10656 304 12288 12290
subst 12253 12254 12246 12269 12291
spec 8682 304 12235
subst 12245 12249 12246 12292 12293
subst 12245 12246 12058 12247 12294
* 304 193
* 8679 6
= 12297 8680
refl 12296
law 12299
subst 12298 193 304 11119 12300
* 1 6
= 11872 12302
refl 11869
law 12304
subst 12303 193 304 11119 12305
subst 12242 12296 12243 12301 12306
subst 12242 12243 12058 12295 12307
refl 12239
law 12309
subst 12241 11869 12058 12308 12310
* 1 11872
= 11873 12312
refl 11870
law 12314
subst 12313 193 304 11119 12315
subst 12055 12239 12059 12311 12316
subst 12055 12059 11867 12238 12317
refl 11871
law 12319
subst 12054 11870 11867 12318 12320
subst 11876 12036 11877 12053 12321
subst 11876 11877 11868 12035 12322
subst 11875 11871 11868 12323 12320
+ 51 304
+ 51 12056
* 12325 12326
+ 51 8679
+ 51 12060
* 12328 12329
= 12330 1
+ 1 12065
+ 51 12332
+ 12326 12333
+ 5 12067
+ 51 12335
+ 12329 12336
= 12337 1
+ 12056 12333
+ 51 12339
+ 12060 12336
+ 51 12341
= 12342 304
= 12341 1
+ 11853 12333
+ 1 12345
+ 925 12336
+ 5 12347
= 12348 8
= 12347 1
+ 11853 12332
+ 51 12351
+ 925 12335
+ 51 12353
= 12354 304
= 12353 1
spec 12089 12065 12090
subst 12356 12083 11865 12094 12357
refl 12352
law 12359
subst 12355 12351 11865 12358 12360
spec 11925 12332 11932
subst 12350 12352 11893 12361 12362
refl 12346
law 12364
subst 12349 12345 11893 12363 12365
spec 12096 12333 12097
subst 12344 12346 11894 12366 12367
subst 12344 11894 11867 11895 12368
refl 12340
law 12370
subst 12343 12339 11867 12369 12371
+ 12329 1
+ 51 12095
= 12373 12374
spec 10511 12056 10512
spec 12375 12333 12376
subst 12338 12340 11868 12372 12377
* 51 12326
* 304 12326
+ 12379 12380
* 51 12329
* 8679 12329
+ 12382 12383
= 12384 1
+ 12326 12380
+ 12329 12383
= 12387 12373
= 12383 1
+ 1 11861
+ 12326 12390
+ 5 11878
+ 12329 12392
= 12393 1
+ 12056 12390
+ 51 12395
+ 12060 12392
+ 51 12397
= 12398 304
= 12397 1
+ 11853 12390
+ 1 12401
+ 925 12392
+ 5 12403
= 12404 8
spec 12089 11861 12090
refl 12402
law 12407
subst 12405 12401 12065 12406 12408
spec 12096 12390 12097
subst 12400 12402 12332 12409 12410
refl 12396
law 12412
subst 12399 12395 12332 12411 12413
spec 12375 12390 12376
subst 12394 12396 12333 12414 12415
* 1 12326
+ 12379 12417
* 5 12329
+ 12382 12419
= 12420 1
+ 12326 12417
+ 12329 12419
= 12423 12373
= 12419 1
+ 52 12138
+ 8515 12140
= 12427 1
+ 1 12138
+ 5 12140
= 12430 8
refl 12429
law 12432
subst 12431 12138 11861 12147 12433
+ 1 12140
= 12427 12435
refl 12426
law 12437
subst 12436 52 1 8576 12438
subst 12428 12429 12390 12434 12439
spec 8583 12056 8584
subst 12425 12426 12390 12440 12441
refl 12422
law 12443
subst 12424 12417 12390 12442 12444
+ 1 12419
= 12420 12446
= 12382 1
+ 10636 12179
+ 10636 12181
= 12450 1
+ 51 12179
+ 51 12181
= 12453 304
refl 12452
law 12455
subst 12454 12179 12056 12208 12456
= 12450 12212
refl 12449
law 12459
subst 12458 10636 51 10651 12460
subst 12451 12452 12326 12457 12461
spec 10658 12056 10659
subst 12448 12449 12326 12462 12463
refl 12418
law 12465
subst 12447 12379 12326 12464 12466
subst 12421 12422 12391 12445 12467
spec 8682 12326 12235
subst 12389 12418 12391 12468 12469
subst 12389 12391 12333 12416 12470
refl 12386
law 12472
subst 12388 12380 12333 12471 12473
+ 1 12383
= 12384 12475
refl 12381
law 12477
subst 12476 12379 12326 12464 12478
subst 12385 12386 12334 12474 12479
* 12328 1
+ 55 8680
= 12481 12482
spec 8683 304 8684
spec 12483 12326 12484
subst 12331 12381 12334 12480 12485
subst 12331 12334 11868 12378 12486
* 193 1
s 12488
* 12325 12489
* 12328 11858
= 12491 12481
= 11858 1
+ 12056 51
+ 12060 51
= 12495 1
+ 51 11853
+ 1 12497
spec 9967 11853 9969
+ 11853 51
+ 1 12500
+ 925 51
+ 5 12502
= 12503 8
= 11923 12260
spec 15 11853 1705
spec 12505 51 12506
refl 12501
law 12508
subst 12504 12500 12497 12507 12509
spec 12096 51 12097
subst 12496 12501 12498 12510 12511
subst 12496 12498 12326 12499 12512
s 12056
= 1 12495
+ 12056 0
s 12516
+ 12060 0
s 12518
= 12519 193
add0 12056
law 12521
refl 12517
law 12523
subst 12520 12516 12056 12522 12524
addS 12056 0
law 12526
subst 12496 12517 12514 12525 12527
refl 12494
law 12529
subst 12515 12494 12514 12528 12530
= 11858 193
= 11857 1
* 304 1
* 8679 5
= 12535 1
+ 55 11853
+ 218 925
= 12538 12260
refl 12537
law 12540
subst 12539 55 1 9065 12541
spec 8682 1 12235
subst 12536 12537 12056 12542 12543
= 11857 64
refl 12488
law 12546
subst 12545 193 304 11119 12547
subst 12533 12534 12056 12544 12548
refl 12489
law 12550
subst 12532 12488 12056 12549 12551
subst 12493 12514 12494 12531 12552
subst 12493 12494 12326 12513 12553
refl 12490
law 12555
subst 12492 12489 12326 12554 12556
* 1 11858
= 11859 12558
s 193
= 4851 1
+ 304 51
+ 8679 51
= 12563 1
+ 51 11100
+ 51 11071
= 12566 304
refl 12565
law 12568
subst 12567 11100 304 11102 12569
spec 10510 51 11096
subst 12564 12565 12325 12570 12571
s 304
= 1 12563
+ 304 0
s 12575
+ 8679 0
s 12577
= 12578 193
add0 304
law 12580
refl 12576
law 12582
subst 12579 12575 304 12581 12583
addS 304 0
law 12585
subst 12564 12576 12573 12584 12586
refl 12562
law 12588
subst 12574 12562 12573 12587 12589
= 4851 193
refl 12560
law 12592
subst 12591 193 304 11119 12593
subst 12561 12573 12562 12590 12594
subst 12561 12562 12325 12572 12595
* 12560 12489
refl 12597
law 12598
subst 12559 12560 12325 12596 12599
subst 11860 12490 12327 12557 12600
subst 11860 12327 11868 12487 12601
subst 11860 11868 11871 12324 12602
subst 11856 193 5 4705 12603
mp 11849 11850 12604
intro 12605
mp 11846 1705 12606
intro 12607
gen 12608
mp 196 11839 12609
intro 12610
dne 12611
intro 12612
gen 12613
mp 933 11837 12614
intro 12615
mp 308 2884 1705
mp 2049 12617 2894
intro 12618
mp 192 4662 12619
intro 12620
gen 12621
mp 924 12616 12622
intro 12623
imp 1263 908
imp 308 12625
all 12626
imp 12627 912
imp 12628 89
imp 12629 89
imp 308 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 920 12635
all 12636
imp 1306 908
imp 308 12638
all 12639
imp 12640 200
imp 12641 89
imp 12642 89
imp 308 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
ind 920
= 59 168
imp 12650 89
all 12651
imp 12652 89
imp 1306 12653
imp 308 12654
all 12655
imp 102 89
imp 12656 12657
imp 12658 89
imp 12659 89
imp 483 12660
imp 12661 89
spec 12646 193 1705
mp 483 1705 11041
spec 2672 1 2673
spec 2671 0 12665
mp 308 12666 1705
mp 1306 12667 1705
mp 1302 4827 12668
intro 12669
dne 12670
intro 12671
intro 12672
gen 12673
mp 12656 1705 12674
mp 102 12675 7813
intro 12676
mp 12659 12664 12677
intro 12678
mp 12662 12663 12679
intro 12680
mp 12648 12649 12681
imp 4996 908
imp 308 12683
all 12684
imp 12685 4732
imp 12686 89
imp 12687 89
imp 308 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
* 5 168
= 304 12694
imp 12695 89
all 12696
imp 12697 89
* 17 329
= 59 12699
imp 12700 89
all 12701
imp 12702 89
imp 1263 12703
imp 308 12704
all 12705
= 113 12694
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12706 12711
imp 12712 89
imp 12713 89
imp 12698 12714
imp 12715 89
spec 12691 12302 1705
spec 816 1 1705
spec 815 6 12718
mp 308 12719 1705
mp 1259 12720 5030
mp 12698 1705 12721
= 1 168
imp 12723 89
= 70 112
imp 12725 89
all 12726
imp 12727 89
= 70 148
imp 12729 89
all 12730
imp 12731 89
imp 12728 12732
spec 893 1 1705
spec 892 5 12734
spec 12733 168 12735
imp 562 993
imp 308 12737
spec 12738 1 1705
mp 308 12739 1705
spec 895 17 10344
spec 209 168 10342
mp 1263 12742 1705
mp 12724 12743 1705
mp 628 12741 12744
mp 451 12740 12745
mp 908 12736 12746
mp 12703 1705 12747
intro 12748
= 64 12694
spec 12701 5 1705
= 4511 12699
subst 2299 1 168 1705 2417
* 1 329
= 616 12754
spec 66 168 1705
spec 12755 5 12756
subst 12752 168 1 12753 12757
mp 12750 12751 12758
intro 12759
mp 12703 1705 12760
intro 12761
mp 12724 12749 12762
intro 12763
dne 12764
intro 12765
intro 12766
gen 12767
mp 12706 1705 12768
= 8 12694
imp 12770 89
all 12771
imp 12772 89
spec 4609 1 4610
spec 2477 12302 12774
mp 121 12775 1705
spec 903 1 1705
spec 902 6 12777
mp 1259 12778 5030
mp 12773 12776 12779
mp 12710 12769 12780
intro 12781
mp 12713 12722 12782
intro 12783
mp 12716 12717 12784
intro 12785
intro 12786
mp 121 1705 1705
intro 12788
intro 12789
mp 913 1705 12790
intro 12791
dne 12792
mp 121 12787 12793
intro 12794
mp 911 1705 1705
intro 12796
intro 12797
mp 913 1705 12798
intro 12799
dne 12800
mp 911 12795 12801
intro 12802
mp 914 1705 1705
intro 12804
intro 12805
mp 916 1705 12806
intro 12807
dne 12808
mp 914 12803 12809
intro 12810
mp 916 1705 7122
intro 12812
dne 12813
mp 308 12811 12814
intro 12815
mp 917 12816 1705
mp 12693 1705 12817
intro 12818
gen 12819
mp 919 1705 12820
intro 12821
dne 12822
intro 12823
gen 12824
mp 12637 12682 12825
gen 12826
mp 922 12624 12827
intro 12828
+ 8518 1
= 12830 69
imp 12831 89
all 12832
imp 12833 89
= 25 8518
imp 12835 89
all 12836
imp 12837 89
= 113 9337
imp 12839 89
all 12840
imp 12841 89
+ 9337 1
= 12843 5
imp 12844 89
all 12845
imp 12846 89
imp 12847 121
imp 12842 12848
spec 2478 8515 2479
spec 12849 59 12850
= 5 8515
imp 4205 121
spec 110 5 1705
spec 12853 8515 12854
= 1 8518
refl 8515
law 12857
subst 12856 8515 5 3502 12858
mp 12852 12855 12859
mp 12838 12851 12860
= 12843 148
imp 12862 89
all 12863
imp 12864 89
imp 308 12865
imp 10155 12866
= 147 2991
imp 12868 89
all 12869
imp 12870 89
imp 108 12871
imp 8032 12872
all 12873
= 1501 112
imp 12875 89
all 12876
imp 12877 89
* 252 17
+ 12879 1
= 12880 148
imp 12881 89
all 12882
imp 12883 89
imp 108 12884
imp 12878 12885
all 12886
all 12887
spec 157 5 1705
spec 12888 5 12889
spec 12874 51 12890
spec 12867 1 12891
mp 7157 12892 7159
mp 308 12893 1705
mp 12834 12861 12894
intro 12895
gen 12896
gen 12897
mp 904 12829 12898
intro 12899
+ 3831 1
= 12901 11071
imp 12902 89
all 12903
imp 12904 89
= 3886 18
imp 12906 89
all 12907
imp 12908 89
imp 12909 2475
all 12910
spec 166 5 1705
spec 12911 1 12912
spec 164 51 12913
= 169 11071
imp 12915 89
all 12916
imp 12917 89
= 12901 168
imp 12919 89
all 12920
imp 12921 89
+ 3836 1
= 12923 329
imp 12924 89
all 12925
imp 12926 89
= 12923 5
imp 12928 89
all 12929
imp 12930 89
imp 5836 12931
imp 12927 12932
+ 3873 1
= 12934 17
imp 12935 89
all 12936
imp 12937 89
= 12934 5
imp 12939 89
all 12940
imp 12941 89
imp 108 12942
imp 12938 12943
all 12944
spec 125 11071 1705
spec 12945 6 12946
spec 12933 11100 12947
= 11071 6
imp 11074 12931
spec 110 11071 1705
spec 12950 6 12951
refl 6
law 12953
subst 12723 6 8679 11089 12954
subst 11074 8679 6 12955 11072
mp 12949 12952 12956
mp 12922 12948 12957
= 7 11071
imp 12959 89
all 12960
imp 12961 89
= 330 168
imp 12963 89
all 12964
imp 12965 89
imp 186 5836
imp 12966 12967
spec 7216 193 7217
spec 12968 11100 12969
mp 173 12970 1705
= 193 11100
imp 11099 186
spec 110 193 1705
spec 12973 11100 12974
subst 11103 11100 304 11102 11117
subst 11099 304 11100 12976 11119
mp 12972 12975 12977
mp 12962 12971 12978
mp 12918 12958 12979
mp 12905 12914 12980
intro 12981
gen 12982
gen 12983
mp 897 12900 12984
intro 12985
= 2916 934
imp 12987 89
all 12988
imp 12989 89
* 112 64
= 12991 69
spec 12988 64 1705
* 127 1307
= 12994 1
* 882 5
* 2991 17
= 12997 4511
refl 12996
law 12999
subst 12998 882 17 1705 13000
= 1 12997
spec 3747 5 3754
subst 13002 12996 12991 13003 13000
subst 12995 12996 69 13001 13004
mp 12992 12993 13005
intro 13006
mp 12990 1705 13007
intro 13008
gen 13009
mp 885 1705 13010
intro 13011
dne 13012
intro 13013
gen 13014
gen 13015
gen 13016
mp 894 12986 13017
intro 13018
= 7 355
imp 13020 89
all 13021
imp 13022 89
imp 503 505
imp 393 505
= 330 253
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 451 13030
imp 13031 89
imp 13032 89
imp 4229 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 387 13038
imp 495 13039
imp 13040 89
imp 13025 13041
imp 13042 89
imp 13043 89
imp 13024 13044
imp 13045 89
imp 859 13046
imp 204 13047
imp 797 13048
imp 387 13049
imp 495 13050
imp 1505 393
imp 2157 1624
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 499 13057
imp 1500 13058
imp 13059 89
imp 506 13060
imp 13061 89
imp 13062 89
imp 13052 13063
imp 13064 89
imp 13029 13065
imp 451 13066
imp 1394 13067
imp 499 13068
imp 1500 13069
all 13070
= 563 310
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 562 13076
imp 13077 89
imp 13078 89
imp 1723 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 499 13084
imp 1649 13085
imp 13086 89
imp 506 13087
imp 13088 89
imp 13089 89
imp 1708 13090
imp 13091 89
imp 4684 13092
imp 451 13093
imp 1616 13094
imp 499 13095
imp 1649 13096
all 13097
all 13098
spec 592 17 1705
spec 13099 1 13100
spec 13071 5 13101
spec 13051 1 13102
mp 383 13103 1705
imp 797 308
imp 1394 308
all 13106
spec 835 17 1705
spec 2669 17 2674
mp 2667 13109 2676
mp 383 13110 1705
mp 499 13108 13111
spec 13107 5 13112
spec 13105 1 13113
mp 831 13114 1705
mp 308 13104 13115
mp 831 13116 1705
mp 92 13117 10068
+ 219 1
= 13119 355
imp 13120 89
all 13121
imp 13122 89
= 7 219
imp 13124 89
all 13125
imp 13126 89
= 169 5747
imp 13128 89
all 13129
imp 13130 89
+ 5747 1
= 13132 5
imp 13133 89
all 13134
imp 13135 89
imp 13136 186
imp 13131 13137
s 55
spec 10111 13139 10112
spec 13138 4511 13140
= 193 13139
spec 12973 13139 12974
= 1 219
= 219 1
= 219 193
refl 13139
law 13147
subst 13146 55 1 9065 13148
subst 13145 193 11100 11118 13149
subst 13145 11100 304 11102 13150
subst 13144 13139 304 13151 13148
subst 11099 304 13139 13152 11119
mp 13142 13143 13153
mp 13127 13141 13154
= 4588 355
imp 13156 89
all 13157
imp 13158 89
= 13119 148
imp 13160 89
all 13161
imp 13162 89
= 13132 146
imp 13164 89
all 13165
imp 13166 89
imp 4604 13136
imp 13167 13168
+ 5709 1
= 13170 17
imp 13171 89
all 13172
imp 13173 89
= 13170 5
imp 13175 89
all 13176
imp 13177 89
imp 108 13178
imp 13174 13179
all 13180
spec 125 13139 1705
spec 13181 70 13182
spec 13169 4511 13183
= 13132 2991
imp 13185 89
all 13186
imp 13187 89
imp 108 13188
imp 387 13189
imp 495 13190
= 13132 3748
imp 13192 89
all 13193
imp 13194 89
imp 108 13195
imp 387 13196
imp 1500 13197
all 13198
= 13132 148
imp 13200 89
all 13201
imp 13202 89
imp 108 13203
imp 387 13204
imp 383 13205
all 13206
all 13207
spec 852 51 1705
spec 13208 17 13209
spec 13199 1 13210
spec 13191 1 13211
mp 383 13212 1705
mp 308 13213 13115
mp 92 13214 10068
mp 13163 13184 13215
spec 4629 4511 4630
mp 10554 13217 10588
mp 13159 13216 13218
mp 13123 13155 13219
mp 13023 13118 13220
intro 13221
intro 13222
gen 13223
gen 13224
gen 13225
mp 881 13019 13226
intro 13227
+ 11174 1
= 13229 148
imp 13230 89
all 13231
imp 13232 89
= 842 11174
imp 13234 89
all 13235
imp 13236 89
= 1405 6809
imp 13238 89
all 13239
imp 13240 89
+ 6809 1
= 13242 5
imp 13243 89
all 13244
imp 13245 89
= 1405 5
imp 13247 89
all 13248
imp 13249 89
imp 13246 13250
imp 13241 13251
= 3647 17
imp 13253 89
all 13254
imp 13255 89
= 3647 5
imp 13257 89
all 13258
imp 13259 89
imp 108 13260
imp 13256 13261
all 13262
spec 125 10456 1705
spec 13263 2334 13264
spec 13252 70 13265
+ 146 51
+ 13267 1
= 13268 11174
imp 13269 89
all 13270
imp 13271 89
= 842 13267
imp 13273 89
all 13274
imp 13275 89
+ 1403 51
= 1405 13277
imp 13278 89
all 13279
imp 13280 89
+ 13277 1
= 13282 5
imp 13283 89
all 13284
imp 13285 89
imp 13286 13250
imp 13281 13287
+ 148 51
spec 13263 13289 13264
spec 13288 2334 13290
= 10456 13289
= 841 1
imp 13293 13250
spec 110 10456 1705
spec 13294 13289 13295
= 1 13267
= 13267 1
spec 11365 51 11366
= 13267 11100
refl 13289
law 13301
subst 13300 148 355 9865 13302
subst 13298 10683 10476 13299 13303
subst 13297 13289 10476 13304 13302
s 355
+ 5572 51
= 1 13307
= 13307 1
+ 5572 0
s 13310
= 13311 193
add0 355
law 13313
refl 10689
law 13315
subst 13312 10688 355 13314 13316
addS 355 0
law 13318
subst 13309 10689 13306 13317 13319
refl 10683
law 13321
subst 13308 10683 13306 13320 13322
= 841 193
refl 10456
law 13325
subst 13324 148 355 9865 13326
subst 13293 13306 10683 13323 13327
subst 13293 10683 10476 13299 13328
subst 13293 10476 13289 13305 13329
mp 13292 13296 13330
mp 13276 13291 13331
+ 146 17
+ 13333 1
= 13334 11174
imp 13335 89
all 13336
imp 13337 89
= 13268 13333
imp 13339 89
all 13340
imp 13341 89
+ 1403 112
= 13282 13343
imp 13344 89
all 13345
imp 13346 89
+ 13343 1
= 13348 5
imp 13349 89
all 13350
imp 13351 89
imp 13352 13286
imp 13347 13353
+ 3645 51
+ 13355 1
= 13356 17
imp 13357 89
all 13358
imp 13359 89
= 13356 5
imp 13361 89
all 13362
imp 13363 89
imp 108 13364
imp 13360 13365
all 13366
+ 148 5
spec 125 13289 1705
spec 13367 13368 13369
spec 13354 2334 13370
= 147 146
imp 13372 89
all 13373
imp 13374 89
+ 1403 1
= 13376 1403
imp 13377 89
all 13378
imp 13379 89
+ 1403 5
= 13282 13381
imp 13382 89
all 13383
imp 13384 89
imp 308 13385
imp 13380 13386
+ 3645 1
= 13388 3645
imp 13389 89
all 13390
imp 13391 89
+ 3645 17
+ 13393 1
+ 3645 5
= 13394 13395
imp 13396 89
all 13397
imp 13398 89
imp 108 13399
imp 13392 13400
all 13401
* 309 252
+ 13403 1
= 13404 112
imp 13405 89
all 13406
imp 13407 89
+ 13403 17
+ 13409 1
= 13410 135
imp 13411 89
all 13412
imp 13413 89
imp 108 13414
imp 13408 13415
all 13416
all 13417
spec 144 148 1705
spec 13418 148 13419
spec 13402 51 13420
spec 13387 5 13421
spec 92 148 1705
mp 13375 13422 13423
mp 387 13424 1705
mp 13342 13371 13425
= 13368 2334
= 13333 1
imp 13428 13352
spec 110 13368 1705
spec 13429 2334 13430
= 1 11174
subst 13432 2334 11497 11647 11645
+ 355 5
spec 11365 5 11366
= 13333 42
refl 13368
law 13437
subst 13436 148 355 9865 13438
subst 13428 13434 11497 13435 13439
subst 13428 11497 2334 13433 13440
mp 13427 13431 13441
mp 13338 13426 13442
mp 13272 13332 13443
mp 13237 13266 13444
= 1557 127
imp 13446 89
all 13447
imp 13448 89
= 13242 2991
imp 13450 89
all 13451
imp 13452 89
imp 121 13453
imp 13449 13454
= 1835 252
imp 13456 89
all 13457
imp 13458 89
* 748 17
+ 13460 1
= 13461 3748
imp 13462 89
all 13463
imp 13464 89
imp 108 13465
imp 13459 13466
all 13467
= 1913 112
imp 13469 89
all 13470
imp 13471 89
* 1756 17
+ 13473 1
= 13474 148
imp 13475 89
all 13476
imp 13477 89
imp 108 13478
imp 13472 13479
all 13480
all 13481
spec 157 329 1705
spec 13482 17 13483
spec 13468 5 13484
spec 13455 1 13485
mp 840 13486 1705
mp 108 13487 1705
mp 13233 13445 13488
intro 13489
intro 13490
intro 13491
gen 13492
gen 13493
gen 13494
gen 13495
mp 853 13228 13496
intro 13497
imp 783 308
all 13499
imp 833 13500
all 13501
imp 720 308
all 13503
ind 833
imp 354 721
spec 723 5 1705
spec 13506 1 13507
mp 720 13508 1705
subst 2299 1 51 13509 2417
spec 92 51 1705
subst 308 51 1 13510 13511
intro 13512
gen 13513
mp 13504 13505 13514
= 5 3737
imp 13516 89
imp 4229 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 4169 13522
imp 3553 89
imp 3359 13524
all 13525
spec 808 17 1705
spec 13526 5 13527
spec 13523 1 13528
mp 783 13529 1705
mp 799 1705 1705
intro 13531
intro 13532
mp 801 1705 13533
intro 13534
dne 13535
subst 3719 5 798 13536 3721
spec 815 112 12718
imp 4229 308
spec 13539 1 1705
mp 797 1705 1705
intro 13541
intro 13542
mp 801 1705 13543
intro 13544
dne 13545
mp 797 13540 13546
mp 308 13538 13547
mp 945 13548 1705
subst 308 798 5 13537 13549
mp 387 1705 13550
intro 13551
gen 13552
mp 804 13530 13553
intro 13554
dne 13555
intro 13556
gen 13557
intro 13558
gen 13559
mp 13502 13515 13560
intro 13561
gen 13562
mp 836 13498 13563
intro 13564
+ 10636 1
= 13566 69
imp 13567 89
all 13568
imp 13569 89
= 304 10636
imp 13571 89
all 13572
imp 13573 89
= 13566 5
imp 13575 89
all 13576
imp 13577 89
imp 13578 308
imp 13574 13579
spec 2672 10636 2673
spec 13580 59 13581
= 51 10636
= 51 1
imp 13584 308
spec 110 51 1705
spec 13585 10636 13586
= 1 10636
refl 10636
law 13589
subst 13588 10636 51 10651 13590
mp 13583 13587 13591
mp 13574 13582 13592
= 13566 148
imp 13594 89
all 13595
imp 13596 89
imp 308 13597
imp 499 13598
= 8047 2991
imp 13600 89
all 13601
imp 13602 89
imp 108 13603
imp 945 13604
all 13605
spec 8062 5 8063
spec 13606 51 13607
spec 13599 1 13608
mp 387 13609 1705
mp 308 13610 1705
mp 13570 13593 13611
intro 13612
intro 13613
gen 13614
gen 13615
mp 817 13565 13616
intro 13617
imp 4235 89
= 112 3547
imp 13620 89
imp 1783 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
s 11708
= 7 13627
imp 13628 89
all 13629
imp 13630 89
* 1 13627
+ 13632 5
= 112 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13631 13638
imp 13639 89
imp 13640 89
all 13641
imp 5678 89
all 13643
imp 13644 89
all 13645
spec 746 5 1705
spec 13646 1 13647
spec 744 112 13648
= 127 3600
imp 13650 89
imp 4377 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
spec 13654 1 1705
= 127 225
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 223 13662
imp 13663 89
= 395 244
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 242 13669
imp 13670 89
= 395 519
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 518 13676
imp 13677 89
imp 13671 13678
imp 1445 13679
all 13680
all 13681
= 169 1450
imp 13683 89
all 13684
imp 13685 89
+ 1455 17
= 127 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 13694 89
imp 13682 13695
imp 13696 89
imp 13697 89
imp 13664 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
spec 1781 17 1705
= 217 5747
imp 13705 89
all 13706
imp 13707 89
+ 5752 51
= 112 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
* 256 127
s 13717
= 403 13718
imp 13719 89
all 13720
imp 13721 89
* 1 13718
+ 13723 401
= 252 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13722 13729
imp 13730 89
imp 1208 13731
imp 510 13732
all 13733
all 13734
imp 13735 13641
imp 13736 89
imp 13737 89
imp 13716 13738
imp 13739 89
spec 13701 5 1705
mp 13716 1705 1705
= 330 2172
imp 13743 89
all 13744
imp 13745 89
* 1264 252
s 13747
= 514 13748
imp 13749 89
all 13750
imp 13751 89
* 1 13748
+ 13753 512
= 395 13754
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 13752 13759
imp 13760 89
imp 6505 13761
imp 13746 13762
* 256 395
s 13764
= 1512 13765
imp 13766 89
all 13767
imp 13768 89
* 1 13765
+ 13770 1510
= 309 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13769 13776
imp 13777 89
imp 1084 13778
imp 4335 13779
all 13780
spec 13781 5 1705
spec 13763 1 13782
= 1788 1756
imp 13784 89
all 13785
imp 13786 89
imp 6741 5836
imp 7001 13788
spec 7216 395 7217
spec 13789 748 13790
mp 510 13791 1705
spec 102 395 1705
mp 13787 13792 13793
mp 3557 13783 13794
mp 1208 13795 1705
intro 13796
intro 13797
gen 13798
gen 13799
mp 13735 1705 13800
mp 13640 13801 1705
intro 13802
mp 13737 13742 13803
intro 13804
mp 13740 13741 13805
intro 13806
mp 13703 13704 13807
intro 13808
mp 1783 1705 13809
* 3561 17
s 13811
= 693 13812
imp 13813 89
all 13814
imp 13815 89
* 1 13812
+ 13817 691
= 112 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13816 13823
imp 13824 89
= 563 13812
imp 13826 89
all 13827
imp 13828 89
+ 13817 127
= 112 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13829 13835
imp 13836 89
* 4243 112
s 13838
= 1557 13839
imp 13840 89
all 13841
imp 13842 89
* 1 13839
+ 13844 252
= 127 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13843 13850
imp 13851 89
= 7 13839
imp 13853 89
all 13854
imp 13855 89
+ 13844 5
= 127 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
imp 13864 4388
imp 13852 13865
* 4339 127
s 13867
= 169 13868
imp 13869 89
all 13870
imp 13871 89
* 1 13868
+ 13873 17
= 252 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13872 13879
imp 13880 89
= 7 13868
imp 13882 89
all 13883
imp 13884 89
+ 13873 5
= 252 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 104
imp 13881 13894
all 13895
imp 6505 104
imp 6493 13897
all 13898
all 13899
= 309 664
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 662 13905
imp 13906 89
= 309 676
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 675 13912
imp 13913 89
imp 13914 104
imp 13907 13915
all 13916
all 13917
all 13918
spec 689 17 1705
spec 13919 5 13920
spec 13900 420 13921
spec 13896 112 13922
spec 13866 3547 13923
mp 13837 13924 1705
= 1557 531
imp 13926 89
all 13927
imp 13928 89
= 1835 748
imp 13930 89
all 13931
imp 13932 89
* 748 112
s 13934
= 7 13935
imp 13936 89
all 13937
imp 13938 89
* 1 13935
+ 13940 5
= 127 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13939 13946
imp 13947 89
= 312 13839
imp 13949 89
all 13950
imp 13951 89
+ 13844 310
= 127 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 13952 13958
imp 13959 89
imp 13948 13960
imp 13933 13961
imp 3557 13732
all 13963
spec 13964 127 1705
spec 13962 1 13965
spec 92 420 1705
mp 13929 13966 13967
mp 13640 13968 1705
mp 13825 13925 13969
mp 13620 13810 13970
intro 13971
mp 13623 13657 13972
intro 13973
mp 13656 1705 13974
intro 13975
gen 13976
mp 13642 13649 13977
intro 13978
dne 13979
intro 13980
mp 771 1705 1705
intro 13982
intro 13983
mp 773 1705 13984
intro 13985
dne 13986
mp 771 13981 13987
intro 13988
mp 755 1705 1705
intro 13990
intro 13991
mp 773 1705 13992
intro 13993
dne 13994
mp 755 13989 13995
intro 13996
mp 774 1705 1705
intro 13998
intro 13999
mp 776 1705 14000
intro 14001
dne 14002
mp 774 13997 14003
intro 14004
mp 776 1705 6395
intro 14006
dne 14007
mp 232 14005 14008
intro 14009
mp 777 14010 1705
mp 13626 1705 14011
intro 14012
gen 14013
mp 779 1705 14014
intro 14015
dne 14016
mp 13619 1705 14017
intro 14018
gen 14019
mp 782 1705 14020
intro 14021
dne 14022
intro 14023
gen 14024
gen 14025
gen 14026
mp 809 13618 14027
intro 14028
imp 651 89
all 14030
+ 1032 5
= 14032 17
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 675 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
* 193 5
spec 735 14043 1705
spec 14042 17 14044
imp 683 89
all 14046
imp 14047 89
spec 14046 1 1705
= 14032 252
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 675 14054
imp 14055 89
imp 14056 683
* 958 1
+ 14058 5
= 14059 395
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 5537 14064
imp 14065 89
imp 14066 5546
all 14067
= 644 309
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 242 14073
imp 14074 89
= 309 244
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 242 14080
imp 14081 89
imp 14075 14082
all 14083
all 14084
spec 740 112 1705
spec 14085 17 14086
spec 14068 5 14087
spec 14057 1 14088
mp 651 14089 1705
mp 251 14049 14090
intro 14091
mp 14048 1705 14092
intro 14093
gen 14094
mp 14031 14045 14095
intro 14096
dne 14097
gen 14098
gen 14099
gen 14100
mp 747 14029 14101
intro 14102
mp 242 1705 1705
intro 14104
intro 14105
mp 650 1705 14106
intro 14107
dne 14108
mp 242 1705 14109
mp 648 1705 1705
intro 14111
intro 14112
mp 650 1705 14113
intro 14114
dne 14115
spec 666 1 1705
= 252 1
+ 7924 17
= 14119 42
= 1032 663
spec 66 238 1705
spec 14121 1 14122
refl 644
law 14124
subst 14120 643 243 14123 14125
= 1 14119
subst 14127 644 127 1705 14125
subst 14118 644 244 14126 14128
mp 245 14117 14129
intro 14130
mp 668 1705 14131
intro 14132
gen 14133
mp 647 14116 14134
intro 14135
dne 14136
mp 248 14110 14137
intro 14138
intro 14139
gen 14140
gen 14141
gen 14142
gen 14143
mp 741 14103 14144
intro 14145
= 629 168
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 628 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 734 14156
all 14157
= 7 168
imp 14159 89
all 14160
imp 14161 89
+ 11840 5
= 14163 0
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14162 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
ind 734
+ 58 0
= 14175 0
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 483 14180
imp 14181 89
spec 14171 0 1705
* 193 0
+ 14184 0
= 14185 0
spec 14177 0 1705
* 6 0
+ 14188 0
= 14189 1
mul0 193
law 14191
add0 14184
law 14193
subst 14190 14184 0 14192 14194
mp 14186 14187 14195
intro 14196
mp 14179 12664 14197
intro 14198
mp 14182 14183 14199
intro 14200
mp 14173 14174 14201
+ 600 5
= 14203 329
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 10133 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
mp 728 1705 1705
intro 14214
intro 14215
mp 730 1705 14216
intro 14217
dne 14218
+ 11247 5
= 14220 420
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 10220 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
= 6 329
imp 14231 89
= 5786 420
imp 14233 89
all 14234
imp 14235 89
+ 600 168
= 14237 329
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14236 14242
imp 14243 89
spec 14228 6 1705
imp 11070 89
= 1265 5
imp 14247 89
all 14248
imp 14249 89
imp 14246 14250
imp 5836 14251
spec 210 6 1705
spec 14252 329 14253
mp 7165 14254 1705
mp 14232 14255 1705
mp 14236 1705 14256
+ 616 6
= 14258 168
spec 14239 1 1705
+ 421 168
= 14261 1
s 629
+ 421 17
s 14264
= 14265 193
refl 14263
law 14267
subst 14266 629 17 1705 14268
addS 616 5
law 14270
subst 14262 14263 168 14269 14271
mp 14259 14260 14272
intro 14273
mp 14241 14257 14274
intro 14275
mp 14244 14245 14276
intro 14277
mp 14230 1705 14278
intro 14279
+ 600 0
= 14281 329
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 8036 14286
imp 14287 89
spec 14228 0 1705
spec 483 112 1705
mp 8036 1705 14290
* 329 193
+ 14292 0
= 14293 168
spec 14283 193 1705
* 420 6
+ 14296 0
= 14297 1
+ 616 329
+ 421 420
= 14300 1
+ 64 1
+ 64 168
= 14302 14303
= 1 420
subst 12723 6 329 1705 12954
refl 329
law 14307
subst 14305 329 6 14306 14308
+ 58 6
refl 14310
law 14311
subst 14304 6 329 14309 14312
subst 14301 14258 168 14272 14313
mulS 329 1
law 14315
add0 14292
law 14317
subst 14298 14292 14299 14316 14318
subst 14298 14299 168 14314 14319
mp 14294 14295 14320
intro 14321
mp 14285 14291 14322
intro 14323
mp 14288 14289 14324
intro 14325
mp 14230 1705 14326
intro 14327
mp 14232 14280 14328
intro 14329
dne 14330
mp 14230 1705 14331
intro 14332
gen 14333
mp 727 14219 14334
intro 14335
dne 14336
intro 14337
mp 628 1705 1705
intro 14339
intro 14340
mp 730 1705 14341
intro 14342
dne 14343
mp 628 14338 14344
mp 14213 1705 14345
intro 14346
gen 14347
mp 733 1705 14348
intro 14349
dne 14350
intro 14351
gen 14352
mp 14158 14202 14353
gen 14354
mp 736 14146 14355
intro 14356
= 5 51
= 17 51
= 563 5747
imp 14360 89
all 14361
imp 14362 89
+ 5752 127
= 112 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
= 112 1
imp 5760 14372
imp 14371 14373
= 169 5709
imp 14375 89
all 14376
imp 14377 89
+ 5714 17
= 127 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14378 14384
imp 14385 89
= 7 5709
imp 14387 89
all 14388
imp 14389 89
+ 5714 5
= 127 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 104
imp 14386 14399
all 14400
= 395 664
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 662 14406
imp 14407 89
= 395 676
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 675 14413
imp 14414 89
imp 14415 104
imp 14408 14416
all 14417
all 14418
all 14419
spec 689 5 1705
spec 14420 1 14421
spec 687 0 14422
spec 14401 17 14423
spec 14374 51 14424
mp 342 14425 1705
mp 232 14426 1705
intro 14427
mp 342 1705 1705
intro 14429
intro 14430
mp 710 1705 14431
intro 14432
dne 14433
mp 342 14428 14434
intro 14435
mp 709 1705 1705
intro 14437
intro 14438
mp 710 1705 14439
intro 14440
dne 14441
mp 709 14436 14442
intro 14443
mp 711 1705 1705
intro 14445
intro 14446
mp 713 1705 14447
intro 14448
dne 14449
mp 711 14444 14450
intro 14451
mp 713 1705 6395
intro 14453
dne 14454
mp 232 14452 14455
intro 14456
mp 714 14457 1705
mp 14359 1705 14458
intro 14459
gen 14460
mp 716 1705 14461
intro 14462
dne 14463
mp 14358 1705 14464
intro 14465
gen 14466
mp 719 1705 14467
intro 14468
dne 14469
intro 14470
gen 14471
gen 14472
mp 724 14357 14473
intro 14474
+ 1032 17
= 14476 252
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 662 14481
imp 14482 89
+ 8089 112
= 14484 395
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 7905 14489
imp 14490 89
= 7 7273
imp 14492 89
all 14493
imp 14494 89
+ 8089 5
= 14496 395
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 14495 14501
imp 14502 89
imp 14503 4205
imp 14491 14504
+ 8101 17
= 14506 309
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 7308 14511
imp 14512 89
= 7 7304
imp 14514 89
all 14515
imp 14516 89
+ 8101 5
= 14518 309
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 14517 14523
imp 14524 89
imp 14525 104
imp 14513 14526
all 14527
= 617 400
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 615 14533
imp 14534 89
= 629 400
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 628 14540
imp 14541 89
imp 14542 104
imp 14535 14543
all 14544
all 14545
spec 641 127 1705
spec 14546 237 14547
spec 14528 5 14548
spec 14505 1 14549
+ 7278 5
= 395 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14495 14556
imp 14557 89
imp 14558 14503
+ 8123 5
= 14560 309
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 1075 14565
imp 14566 89
imp 1084 14567
all 14568
= 400 244
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 242 14574
imp 14575 89
= 644 400
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 242 14581
imp 14582 89
imp 14576 14583
all 14584
all 14585
spec 655 127 1705
spec 14586 112 14587
spec 14569 17 14588
spec 14559 5 14589
mp 671 14590 1705
mp 14483 14550 14591
spec 14559 1 14589
mp 683 14593 1705
mp 14056 14592 14594
intro 14595
intro 14596
gen 14597
gen 14598
gen 14599
gen 14600
gen 14601
mp 690 14475 14602
intro 14603
mp 250 1705 14106
intro 14605
dne 14606
mp 242 1705 14607
spec 14478 1 1705
= 14119 1
subst 14610 244 127 7846 14126
mp 645 14609 14611
intro 14612
mp 14480 1705 14613
intro 14614
gen 14615
mp 247 7836 14616
intro 14617
dne 14618
mp 648 14608 14619
intro 14620
intro 14621
gen 14622
gen 14623
gen 14624
gen 14625
mp 656 14604 14626
intro 14627
imp 602 89
all 14629
= 598 14264
= 8467 3832
= 127 112
imp 14632 14633
= 3811 13
= 252 5
imp 14635 14636
all 14637
spec 46 112 1705
spec 14638 17 14639
spec 14634 421 14640
+ 11708 127
= 14642 1
= 395 1
+ 11247 112
+ 11708 112
= 14645 14646
imp 451 4205
imp 121 14648
spec 214 5 1705
spec 14649 1 14650
= 330 531
imp 14652 89
all 14653
imp 14654 89
= 563 748
imp 14656 89
all 14657
imp 14658 89
+ 532 112
= 14660 395
+ 11247 127
= 14662 395
imp 14663 204
imp 14661 14664
imp 14659 14665
= 1557 1756
imp 14667 89
all 14668
imp 14669 89
+ 1449 127
= 14671 309
* 748 1
+ 14673 252
= 14674 309
imp 14675 204
imp 14672 14676
imp 14670 14677
all 14678
= 1835 2172
imp 14680 89
all 14681
imp 14682 89
+ 1757 252
= 14684 400
* 1756 1
+ 14686 17
= 14687 400
imp 14688 204
imp 14685 14689
imp 14683 14690
all 14691
all 14692
= 563 2809
imp 14694 89
all 14695
imp 14696 89
+ 2173 112
= 14698 511
* 2172 1
+ 14700 17
= 14701 511
imp 14702 204
imp 14699 14703
imp 14697 14704
all 14705
all 14706
all 14707
= 598 1509
= 601 1509
imp 14710 204
imp 14709 14711
imp 597 14712
all 14713
all 14714
all 14715
all 14716
spec 610 252 1705
spec 14717 127 14718
spec 14708 17 14719
spec 14693 112 14720
spec 14679 1 14721
spec 14666 5 14722
mp 14655 14723 1705
mp 602 14724 1705
mp 599 14725 1705
mp 108 14651 14726
= 1557 748
imp 14728 89
all 14729
imp 14730 89
= 14642 395
= 14645 395
imp 14733 451
imp 14732 14734
imp 14731 14735
= 1835 1756
imp 14737 89
all 14738
imp 14739 89
+ 1449 252
= 14741 309
+ 14673 127
= 14743 309
imp 14744 204
imp 14742 14745
imp 14740 14746
all 14747
= 1913 2172
imp 14749 89
all 14750
imp 14751 89
+ 1757 395
= 14753 400
imp 14754 14689
imp 14752 14755
all 14756
all 14757
spec 14708 112 14719
spec 14758 17 14759
spec 14748 5 14760
spec 14736 1 14761
mp 597 14762 1705
mp 599 14763 1705
mp 602 14764 1705
mp 204 14727 14765
subst 3719 5 1 14766 3721
subst 2299 1 5 14767 2417
refl 14264
law 14769
subst 14647 5 1 14768 14770
= 1 14660
refl 601
law 14773
subst 14772 601 252 1705 14774
subst 14644 601 14264 14771 14775
subst 14643 252 14264 14776 1705
mp 14631 14641 14777
mp 4387 1705 14778
intro 14779
gen 14780
mp 14630 1705 14781
intro 14782
dne 14783
mp 37 1705 14784
intro 14785
gen 14786
mp 620 1705 14787
intro 14788
dne 14789
intro 14790
mp 633 1705 1705
intro 14792
intro 14793
mp 635 1705 14794
intro 14795
dne 14796
mp 633 14791 14797
intro 14798
mp 635 1705 14341
intro 14800
dne 14801
mp 628 14799 14802
intro 14803
mp 636 14804 1705
intro 14805
mp 621 1705 1705
intro 14807
intro 14808
mp 623 1705 14809
intro 14810
dne 14811
mp 621 14806 14812
intro 14813
mp 615 1705 1705
intro 14815
intro 14816
mp 623 1705 14817
intro 14818
dne 14819
mp 615 14814 14820
intro 14821
mp 624 14822 1705
intro 14823
intro 14824
gen 14825
gen 14826
gen 14827
gen 14828
mp 642 14628 14829
intro 14830
s 14642
+ 14832 1
= 14833 14642
imp 14834 89
all 14835
imp 14836 89
spec 181 598 1705
+ 14660 1
= 14839 14642
imp 14840 89
all 14841
imp 14842 89
= 14833 14660
imp 14844 89
all 14845
imp 14846 89
+ 13934 252
s 14848
+ 14849 1
+ 13460 127
= 14850 14851
imp 14852 89
all 14853
imp 14854 89
+ 14851 1
= 14856 5
imp 14857 89
all 14858
imp 14859 89
= 14850 5
imp 14861 89
all 14862
imp 14863 89
imp 14860 14864
imp 14855 14865
* 1756 127
+ 14867 395
s 14868
+ 14869 1
= 14870 17
imp 14871 89
all 14872
imp 14873 89
= 14870 5
imp 14875 89
all 14876
imp 14877 89
imp 108 14878
imp 14874 14879
all 14880
s 598
spec 125 14882 1705
spec 14881 601 14883
spec 14866 598 14884
+ 11708 531
+ 14886 1
= 14887 14660
imp 14888 89
all 14889
imp 14890 89
= 14833 14886
imp 14892 89
all 14893
imp 14894 89
+ 13934 748
= 14850 14896
imp 14897 89
all 14898
imp 14899 89
+ 14896 1
= 14901 5
imp 14902 89
all 14903
imp 14904 89
imp 14905 14864
imp 14900 14906
spec 14881 14300 14883
spec 14907 601 14908
+ 11708 420
+ 14910 1
= 14911 14886
imp 14912 89
all 14913
imp 14914 89
= 14833 14910
imp 14916 89
all 14917
imp 14918 89
+ 13934 531
= 14850 14920
imp 14921 89
all 14922
imp 14923 89
+ 14920 1
= 14925 5
imp 14926 89
all 14927
imp 14928 89
imp 14929 14864
imp 14924 14930
+ 421 329
spec 14881 14932 14883
spec 14931 14300 14933
= 14882 14932
= 14832 1
imp 14936 14864
spec 110 14882 1705
spec 14937 14932 14938
= 1 14910
addS 421 112
law 14941
refl 14932
law 14943
subst 14940 14932 14882 14942 14944
mp 14935 14939 14945
mp 14919 14934 14946
+ 11708 1
= 14948 11708
imp 14949 89
all 14950
imp 14951 89
+ 13934 1
= 14953 13934
imp 14954 89
all 14955
imp 14956 89
= 1557 5
imp 14958 89
all 14959
imp 14960 89
+ 13934 5
= 14925 14962
imp 14963 89
all 14964
imp 14965 89
imp 14961 14966
imp 14957 14967
+ 14867 1
= 14969 14867
imp 14970 89
all 14971
imp 14972 89
+ 14867 17
+ 14974 1
+ 14867 5
= 14975 14976
imp 14977 89
all 14978
imp 14979 89
imp 108 14980
imp 14973 14981
all 14982
+ 6256 1
= 14984 112
imp 14985 89
all 14986
imp 14987 89
+ 6256 17
+ 14989 1
= 14990 135
imp 14991 89
all 14992
imp 14993 89
imp 108 14994
imp 14988 14995
all 14996
all 14997
spec 144 421 1705
spec 14998 421 14999
spec 14983 329 15000
spec 14968 420 15001
spec 92 421 1705
mp 14952 15002 15003
mp 597 15004 1705
mp 14915 14947 15005
mp 14895 14909 15006
+ 532 1
= 15008 14660
imp 15009 89
all 15010
imp 15011 89
= 14887 532
imp 15013 89
all 15014
imp 15015 89
= 14901 13460
imp 15017 89
all 15018
imp 15019 89
= 13461 5
imp 15021 89
all 15022
imp 15023 89
imp 15024 14905
imp 15020 15025
+ 14867 1756
+ 15027 1
= 15028 17
imp 15029 89
all 15030
imp 15031 89
= 15028 5
imp 15033 89
all 15034
imp 15035 89
imp 108 15036
imp 15032 15037
all 15038
spec 125 14300 1705
spec 15039 600 15040
spec 15026 601 15041
* 531 168
+ 15043 1
= 15044 532
imp 15045 89
all 15046
imp 15047 89
= 14887 15043
imp 15049 89
all 15050
imp 15051 89
* 748 329
= 14901 15053
imp 15054 89
all 15055
imp 15056 89
+ 15053 1
= 15058 5
imp 15059 89
all 15060
imp 15061 89
imp 15062 14905
imp 15057 15063
spec 15039 14296 15040
spec 15064 600 15065
= 14300 14296
= 14886 1
imp 15068 14905
spec 110 14300 1705
spec 15069 14296 15070
= 1 15043
mulS 420 5
law 15073
refl 14296
law 15075
subst 15072 14296 14300 15074 15076
mp 15067 15071 15077
mp 15052 15066 15078
= 15058 1449
imp 15080 89
all 15081
imp 15082 89
imp 5836 15083
imp 13933 15084
= 1913 1756
imp 15086 89
all 15087
imp 15088 89
= 13474 1757
imp 15090 89
all 15091
imp 15092 89
imp 108 15093
imp 15089 15094
all 15095
= 2241 112
imp 15097 89
all 15098
imp 15099 89
* 2172 17
+ 15101 1
= 15102 148
imp 15103 89
all 15104
imp 15105 89
imp 108 15106
imp 15100 15107
all 15108
all 15109
spec 157 420 1705
spec 15110 420 15111
spec 15096 6 15112
spec 15085 1 15113
mp 13929 15114 13967
mp 186 15115 1705
mp 15048 15079 15116
mp 15016 15042 15117
= 601 601
spec 15010 17 1705
mp 15119 15120 14774
intro 15121
mp 15012 15118 15122
mp 14891 15007 15123
mp 14847 14885 15124
= 601 598
= 14660 1
imp 15127 14860
spec 110 601 1705
spec 15128 598 15129
= 1 14642
refl 598
law 15132
subst 15131 598 252 1705 15133
subst 15127 252 598 15134 1705
mp 15126 15130 15135
mp 14843 15125 15136
mp 14837 14838 15137
intro 15138
imp 204 89
spec 486 1 1705
spec 485 5 15141
mp 15140 15142 1705
mp 186 15139 15143
intro 15144
dne 15145
intro 15146
intro 15147
intro 15148
gen 15149
gen 15150
gen 15151
gen 15152
gen 15153
gen 15154
mp 611 14831 15155
intro 15156
imp 2082 1253
imp 1500 15158
spec 4805 112 4806
spec 15159 51 15160
mp 495 15161 1705
mp 503 15162 1705
mp 4799 4800 15163
intro 15164
dne 15165
intro 15166
mp 504 1705 15167
= 113 0
imp 15169 89
all 15170
imp 15171 89
imp 1117 308
imp 945 15173
spec 2672 17 2673
spec 15174 0 15175
mp 499 15176 1705
imp 14372 1117
spec 110 17 1705
spec 15178 0 15179
mp 505 15180 1705
mp 15172 15177 15181
mp 1302 4827 15182
intro 15183
dne 15184
intro 15185
mp 506 1705 15186
spec 574 1 1705
mp 456 7234 1705
intro 15189
mp 459 5452 15190
intro 15191
mp 462 15188 15192
intro 15193
intro 15194
intro 15195
mp 578 15187 15196
intro 15197
mp 581 15168 15198
intro 15199
intro 15200
intro 15201
intro 15202
intro 15203
intro 15204
gen 15205
gen 15206
gen 15207
gen 15208
mp 593 15157 15209
intro 15210
mp 186 1705 15143
intro 15212
dne 15213
intro 15214
gen 15215
gen 15216
mp 491 15211 15217
intro 15218
imp 2299 89
spec 209 5 10342
imp 912 451
spec 206 5 1705
spec 15222 1 15223
mp 200 15224 1705
mp 204 15221 15225
spec 12853 1 12854
subst 2299 1 5 1705 2417
mp 104 15227 15228
mp 108 1705 15229
intro 15230
mp 15220 15226 15231
intro 15232
gen 15233
gen 15234
mp 487 15219 15235
intro 15236
imp 97 483
spec 175 0 1705
spec 15238 1 15239
mp 97 15240 2453
gen 15241
mp 484 15237 15242
intro 15243
mp 470 1705 1705
intro 15245
intro 15246
mp 472 1705 15247
intro 15248
dne 15249
mp 467 1705 1705
intro 15251
intro 15252
mp 469 15250 15253
intro 15254
dne 15255
mp 383 15256 1705
mp 387 15257 1705
intro 15258
intro 15259
intro 15260
gen 15261
gen 15262
gen 15263
mp 479 15244 15264
intro 15265
imp 709 276
imp 15267 89
imp 15268 89
imp 232 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
= 7 5746
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 308 15282
imp 15283 89
imp 15284 89
imp 15277 15285
imp 15286 89
spec 366 51 1705
spec 287 5 1705
mp 15277 1705 15289
= 1 5746
refl 218
law 15292
subst 15291 218 5 9924 15293
subst 186 5 218 15294 1705
mp 15281 7120 15295
intro 15296
mp 15284 15290 15297
intro 15298
mp 15287 15288 15299
intro 15300
intro 15301
intro 15302
mp 370 4795 15303
intro 15304
mp 373 4794 15305
intro 15306
intro 15307
gen 15308
gen 15309
mp 379 15266 15310
intro 15311
= 51 225
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 223 15317
imp 15318 89
= 51 244
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 242 15324
imp 15325 89
s 452
+ 15327 1
= 15328 258
imp 15329 89
all 15330
imp 15331 89
+ 263 452
= 51 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15332 15338
imp 15339 89
imp 15326 15340
imp 236 15341
all 15342
all 15343
imp 15319 89
imp 15344 15345
imp 15346 89
imp 15347 89
imp 15319 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
spec 285 51 1705
s 10636
= 217 15355
imp 15356 89
all 15357
imp 15358 89
* 1 15355
+ 15360 51
= 51 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15359 15366
imp 15367 89
* 168 51
s 15369
= 7 15370
imp 15371 89
all 15372
imp 15373 89
* 1 15370
+ 15375 5
= 51 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
+ 13306 1
* 256 51
s 15385
= 15384 15386
imp 15387 89
all 15388
imp 15389 89
* 1 15386
+ 15391 355
= 51 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 15390 15397
imp 15398 89
imp 15383 15399
imp 236 15400
all 15401
all 15402
imp 15368 89
imp 15403 15404
imp 15405 89
imp 15406 89
imp 15368 15407
imp 15408 89
spec 15351 51 1705
+ 216 0
= 15411 15355
spec 15357 0 1705
= 15411 1
+ 51 51
= 1 15355
= 15355 1
= 1 15415
= 15415 1
+ 51 0
s 15420
= 15421 193
add0 51
law 15423
refl 15421
law 15425
subst 15422 15420 51 15424 15426
addS 51 0
law 15428
subst 15419 15421 216 15427 15429
refl 15415
law 15431
subst 15418 15415 216 15430 15432
= 15355 193
refl 15355
law 15435
subst 15434 10636 51 10651 15436
subst 15417 216 15415 15433 15437
subst 15416 15355 15415 15438 15436
+ 15415 0
add0 15415
law 15441
= 15411 11105
refl 15411
law 15444
subst 15443 216 15415 15433 15445
subst 15414 15440 15415 15442 15446
subst 15414 15415 15355 15439 15447
mp 15412 15413 15448
intro 15449
mp 15359 1705 15450
* 0 15355
+ 15452 51
= 51 15453
spec 15363 0 1705
= 1 15453
= 15453 1
+ 0 51
spec 3 51 1705
= 15453 11100
= 15452 1
* 0 15415
spec 49 15415 1705
= 15452 48
refl 15452
law 15465
subst 15464 15355 15415 15438 15466
subst 15461 15462 0 15463 15467
refl 15453
law 15469
subst 15460 15452 0 15468 15470
subst 15457 15458 51 15459 15471
subst 15456 15453 51 15472 15470
mp 15454 15455 15473
intro 15474
mp 15365 15451 15475
intro 15476
mp 15368 1705 15477
mp 15403 1705 7229
mp 15368 15479 15477
intro 15480
mp 15406 15478 15481
intro 15482
mp 15409 15410 15483
intro 15484
mp 15353 15354 15485
intro 15486
gen 15487
mp 288 15312 15488
intro 15489
spec 7216 1 7217
spec 10110 5 15491
spec 6078 1 6079
mp 108 15493 1705
mp 187 15494 1705
mp 186 15492 15495
mp 204 15496 1705
mp 7202 7203 15497
intro 15498
dne 15499
intro 15500
intro 15501
gen 15502
gen 15503
mp 215 15490 15504
intro 15505
spec 838 1 1705
+ 420 5
= 15508 1
= 1 133
refl 135
law 15511
subst 15510 135 17 1705 15512
subst 4391 17 135 15513 4399
= 15508 128
+ 51 3832
+ 112 193
+ 127 6
= 1 15518
= 15518 1
+ 127 8679
= 15521 1
+ 51 3885
= 15523 304
spec 8909 1 8910
refl 3864
law 15526
subst 15524 113 3832 15525 15527
+ 127 304
+ 51 128
= 15529 15530
spec 8921 51 8922
spec 15531 1 15532
subst 15522 3864 15516 15528 15533
= 15518 128
refl 15517
law 15536
subst 15535 193 304 11119 15537
subst 15520 3863 15516 15534 15538
subst 15519 15517 15516 15539 15537
+ 3805 1
+ 3861 5
= 15542 1
+ 3861 1
= 15544 15530
spec 10511 112 10512
spec 15545 1 15546
subst 15543 3864 15516 15528 15547
= 15508 13
refl 330
law 15550
subst 15549 329 3805 9511 15551
subst 15509 15541 15516 15548 15552
subst 15509 15516 15517 15540 15553
subst 15515 193 5 4705 15554
subst 15509 135 17 15514 15555
mp 10105 15507 15556
intro 15557
mp 840 1705 15558
intro 15559
gen 15560
mp 196 4663 15561
intro 15562
dne 15563
mp 10108 1705 15564
intro 15565
= 112 113
subst 15567 0 1 2894 3541
subst 14372 25 5 1705 15568
mp 37 1705 15569
intro 15570
dne 15571
mp 10108 1705 15572
intro 15573
mp 192 15566 15574
intro 15575
dne 15576
mp 10108 1705 15577
intro 15578
gen 15579
mp 107 1705 15580
intro 15581
dne 15582
intro 15583
intro 15584
gen 15585
gen 15586
mp 211 15506 15587
intro 15588
= 8 168
imp 15590 89
all 15591
imp 15592 89
imp 488 15593
all 15594
imp 206 15595
all 15596
imp 97 89
imp 15598 1306
all 15599
ind 206
mp 97 1705 2453
intro 15602
dne 15603
intro 15604
gen 15605
mp 15600 15601 15606
= 25 329
imp 15608 89
all 15609
imp 15610 89
spec 175 1 1705
spec 174 17 15612
imp 4732 562
spec 15614 1 1705
= 563 6
imp 15616 89
all 15617
imp 15618 89
imp 1117 15619
spec 175 17 1705
spec 15620 1 15621
mp 121 15622 1705
subst 5409 193 5 4705 15623
mp 10108 1705 15624
intro 15625
mp 912 15615 15626
mp 451 15613 15627
subst 4996 193 5 4705 15628
mp 15611 1705 15629
intro 15630
gen 15631
mp 196 4663 15632
intro 15633
dne 15634
mp 15593 1705 15635
intro 15636
spec 97 6 1705
subst 1263 0 1 2894 15638
mp 15593 1705 15639
intro 15640
mp 192 15637 15641
intro 15642
dne 15643
intro 15644
gen 15645
intro 15646
gen 15647
mp 15597 15607 15648
mp 207 15589 15649
intro 15650
= 193 0
imp 15652 89
= 6 193
imp 15654 89
all 15655
imp 15656 89
imp 15653 15657
imp 198 15658
all 15659
imp 297 89
= 0 193
imp 15662 89
all 15663
imp 15664 89
imp 15661 15665
ind 198
mp 297 1705 2058
intro 15668
dne 15669
intro 15670
mp 15666 15667 15671
= 193 193
spec 15655 1 1705
refl 193
law 15675
mp 15673 15674 15676
intro 15677
intro 15678
intro 15679
gen 15680
mp 15660 15672 15681
mp 199 15651 15682
intro 15683
mp 186 15492 1705
spec 110 1 1705
spec 109 5 15686
subst 3719 5 1 1705 3721
mp 2299 15687 15688
mp 204 15685 15689
mp 7202 7203 15690
intro 15691
intro 15692
gen 15693
gen 15694
mp 190 15684 15695
intro 15696
nz 1
law 15698
+ 5 193
= 15700 11075
+ 1 6
= 15702 11105
imp 15703 1254
+ 1 168
= 15705 13
= 168 5
imp 15706 15707
all 15708
spec 46 193 1705
spec 15709 0 15710
spec 15704 5 15711
+ 17 6
= 15713 1
= 1 3534
refl 11075
law 15716
subst 15715 11075 5 11079 15717
subst 11055 5 11075 15718 1705
+ 17 8679
= 15720 1
+ 17 304
= 15722 11064
spec 8763 51 8764
spec 15723 1 15724
subst 15721 9966 11052 11062 15725
= 15713 25
refl 15700
law 15728
subst 15727 193 304 11119 15729
subst 15714 9965 11052 15726 15730
subst 15714 11052 7 11094 15731
subst 15714 7 11075 15719 15732
mp 15701 15712 15733
mp 15652 15699 15734
mp 89 1705 15735
intro 15736
gen 15737
mp 179 1705 15738
intro 15739
dne 15740
intro 15741
gen 15742
mp 182 15697 15743
intro 15744
spec 12964 1 1705
+ 329 5
= 15747 193
= 1 135
refl 25
law 15750
subst 15749 25 5 1705 15751
subst 3719 5 25 15752 3721
= 15747 1
+ 51 42
s 25
s 135
= 1 15757
= 15757 1
+ 42 51
+ 5 112
+ 15761 51
= 15762 1
+ 1 3803
spec 9967 17 9969
+ 1 3831
+ 5 3836
= 15767 8
refl 15766
law 15769
subst 15768 3831 3803 3835 15770
+ 15761 1
= 15772 8761
spec 22 17 8463
spec 15773 51 15774
subst 15763 15766 15764 15771 15775
subst 15763 15764 15755 15765 15776
s 42
= 1 15762
+ 42 0
s 15780
+ 15761 0
s 15782
= 15783 193
add0 42
law 15785
refl 15781
law 15787
subst 15784 15780 42 15786 15788
addS 42 0
law 15790
subst 15763 15781 15778 15789 15791
refl 15760
law 15793
subst 15779 15760 15778 15792 15794
= 15757 193
spec 3833 1 3834
refl 15756
law 15798
subst 15796 25 42 15797 15799
subst 15759 15778 15760 15795 15800
subst 15759 15760 15755 15777 15801
subst 15758 15756 15755 15802 15799
+ 3805 5
= 15804 1
+ 51 135
= 15806 304
refl 11064
law 15808
subst 15807 25 42 15797 15809
= 15541 3864
spec 10511 17 10512
spec 15811 1 15812
subst 15805 11064 15755 15810 15813
= 15747 13
refl 169
law 15816
subst 15815 168 3803 3851 15817
subst 15754 11063 15755 15814 15818
subst 15754 15755 15756 15803 15819
subst 15748 25 5 15753 15820
mp 170 15746 15821
intro 15822
mp 12966 1705 15823
intro 15824
gen 15825
mp 107 1705 15826
intro 15827
dne 15828
intro 15829
gen 15830
gen 15831
mp 176 15745 15832
intro 15833
spec 130 1 1705
+ 113 5
= 15836 18
= 3886 113
= 3885 112
imp 15838 15839
= 6661 8
= 6660 5
imp 15841 15842
all 15843
spec 40 113 1705
spec 15844 17 15845
spec 15840 5 15846
+ 3885 17
= 15848 1
+ 1 15761
+ 133 5
= 1 15851
= 15851 1
+ 3798 5
= 15854 1
+ 5 3832
spec 32 112 8779
+ 17 3885
= 15858 25
refl 8761
law 15860
subst 15859 113 3832 15525 15861
+ 3798 1
+ 17 128
= 15863 15864
spec 8420 112 8421
spec 15865 1 15866
subst 15855 8761 15856 15862 15867
subst 15855 15856 15850 15857 15868
= 15851 13
spec 8909 5 8910
refl 159
law 15872
subst 15870 135 15761 15871 15873
subst 15853 15772 15850 15869 15874
subst 15852 159 15850 15875 15873
+ 3832 5
+ 5 127
+ 15878 17
= 15879 1
+ 1 135
+ 5 133
= 15882 8
refl 15881
law 15884
subst 15883 135 15761 15871 15885
+ 15878 1
= 15887 3867
spec 22 112 8463
spec 15888 5 15889
subst 15880 15881 15850 15886 15890
= 15848 42
refl 15836
law 15893
subst 15892 113 3832 15525 15894
subst 15849 15877 15850 15891 15895
subst 15849 15850 159 15876 15896
subst 15849 159 18 1705 15897
mp 15837 15847 15898
mp 114 15835 15899
intro 15900
mp 132 1705 15901
intro 15902
gen 15903
mp 162 1705 15904
intro 15905
dne 15906
intro 15907
gen 15908
gen 15909
gen 15910
mp 167 15834 15911
intro 15912
= 13376 146
imp 15914 89
all 15915
imp 15916 89
= 13388 1403
imp 15918 89
all 15919
imp 15920 89
+ 355 2916
+ 1403 15922
= 15923 146
spec 15919 15922 1705
+ 5572 64
+ 3645 15926
= 15927 798
= 1 8307
refl 1037
law 15930
subst 15929 1037 127 1705 15931
subst 7843 127 1037 15932 7845
* 8307 5
+ 5572 15934
+ 3645 15935
* 8307 1
= 15936 15937
= 1 3885
refl 113
law 15940
subst 15939 113 17 1705 15941
subst 4391 17 113 15942 4399
= 15936 1
+ 355 1219
+ 3547 15945
+ 64 15946
* 1037 113
* 8307 3885
= 1 15949
= 15949 1
+ 5 252
* 15952 3832
+ 17 395
* 15954 15878
= 15955 1
+ 64 355
+ 3547 1219
+ 15957 15958
+ 1307 5572
+ 691 5480
+ 15960 15961
= 15962 1
+ 355 15958
+ 64 15964
+ 5572 15961
+ 1307 15966
= 15967 9174
+ 5572 8390
+ 691 10496
= 15969 15970
spec 11527 3547 11528
spec 15971 1219 15972
refl 15965
law 15974
subst 15968 15964 15946 15973 15975
+ 15960 1
+ 1307 10496
= 15977 15978
spec 9284 355 9285
spec 15979 15958 15980
subst 15963 15965 15947 15976 15981
* 5 3832
* 252 3832
+ 15983 15984
* 17 15878
* 395 15878
+ 15986 15987
= 15988 1
+ 15957 15984
+ 15960 15987
= 15991 15977
= 15987 1
+ 2921 1403
+ 8986 3645
= 15995 1
+ 3547 1403
+ 691 3645
= 15998 8390
spec 8993 112 8994
refl 15997
law 16001
subst 15999 1403 1219 16000 16002
+ 1 3645
= 15995 16004
refl 15994
law 16006
subst 16005 2921 3547 8995 16007
subst 15996 15997 15958 16003 16008
* 395 8
+ 8986 8992
= 16010 16011
* 309 8
* 309 5
+ 16014 11671
= 16013 16015
all 16016
spec 74 252 1705
spec 16017 1 16018
spec 16012 112 16019
subst 15993 15994 15958 16009 16020
refl 15990
law 16022
subst 15992 15984 15958 16021 16023
+ 1 15987
= 15988 16025
= 15986 1
+ 59 355
+ 69 5572
= 16029 11364
refl 16028
law 16031
subst 16030 59 64 10556 16032
spec 8532 1 8533
spec 72 112 16034
subst 16027 16028 15957 16033 16035
refl 15985
law 16037
subst 16026 15983 15957 16036 16038
subst 15989 15990 15959 16024 16039
* 15954 1
+ 70 8992
= 16041 16042
* 135 1
+ 882 59
= 16044 16045
all 16046
spec 80 5 1705
spec 16047 252 16048
spec 16043 3832 16049
subst 15956 15985 15959 16040 16050
subst 15956 15959 15947 15982 16051
* 15952 113
* 15954 3885
= 16054 16041
refl 16053
law 16056
subst 16055 113 3832 15525 16057
* 1 3885
= 15949 16059
spec 8624 5 8625
refl 15948
law 16062
subst 16060 1037 15952 16061 16063
subst 15951 16053 15953 16058 16064
subst 15951 15953 15947 16052 16065
subst 15950 15948 15947 16066 16063
+ 3547 355
+ 64 16068
+ 1219 16069
+ 691 5572
+ 1307 16071
+ 5480 16072
= 16073 1
+ 1219 16068
+ 64 16075
+ 5480 16071
+ 1307 16077
= 16078 9174
= 16077 1
+ 1219 355
+ 3547 16081
+ 5480 5572
+ 691 16083
= 16084 8390
+ 5480 1
+ 1 5480
= 16086 16087
spec 15 1219 1705
spec 16088 355 16089
refl 16082
law 16091
subst 16085 16081 15945 16090 16092
+ 5480 8390
+ 691 16086
= 16094 16095
+ 5507 8
+ 5507 1
+ 5 16098
= 16097 16099
all 16100
spec 34 1219 1705
spec 16101 3547 16102
spec 16096 355 16103
subst 16080 16082 15946 16093 16104
refl 16076
law 16106
subst 16079 16075 15946 16105 16107
+ 5480 9174
+ 1307 16086
= 16109 16110
spec 16101 64 16102
spec 16111 16068 16112
subst 16074 16076 15947 16108 16113
* 1037 1
+ 355 16115
+ 1219 16116
+ 5480 15935
= 16118 16086
= 15935 1
+ 64 3547
+ 355 16121
+ 1307 691
+ 5572 16123
= 16124 1
+ 355 3547
+ 64 16126
+ 5572 691
+ 1307 16128
= 16129 9174
spec 11365 3547 11366
refl 16127
law 16132
subst 16130 16126 16068 16131 16133
+ 5572 9174
= 16135 15978
spec 11527 64 11528
spec 16136 3547 16137
subst 16125 16127 16069 16134 16138
= 15935 10496
= 15934 1
* 15952 1
* 15954 5
= 16143 1
+ 59 2921
+ 69 8986
= 16146 1
+ 64 2921
+ 1307 8986
= 16149 9174
refl 16148
law 16151
subst 16150 2921 3547 8995 16152
= 16146 8999
refl 16145
law 16155
subst 16154 59 64 10556 16156
subst 16147 16148 16121 16153 16157
spec 16043 1 16049
subst 16144 16145 16121 16158 16159
= 15934 64
refl 16115
law 16162
subst 16161 1037 15952 16061 16163
subst 16141 16142 16121 16160 16164
refl 16116
law 16166
subst 16140 16115 16121 16165 16167
subst 16120 16122 16069 16139 16168
refl 16117
law 16170
subst 16119 16116 16069 16169 16171
+ 1 15935
= 15936 16173
+ 1403 16116
refl 16175
law 16176
subst 16174 1403 1219 16000 16177
subst 15944 16117 16070 16172 16178
subst 15944 16070 15947 16114 16179
subst 15944 15947 15948 16067 16180
subst 15938 113 17 15943 16181
subst 15928 1037 127 15933 16182
mp 15924 15925 16183
intro 16184
mp 15921 1705 16185
intro 16186
gen 16187
mp 116 1705 16188
intro 16189
dne 16190
mp 15917 1705 16191
intro 16192
gen 16193
mp 131 1705 16194
intro 16195
dne 16196
intro 16197
intro 16198
gen 16199
gen 16200
gen 16201
gen 16202
mp 158 15913 16203
intro 16204
+ 3795 1
= 16206 133
imp 16207 89
all 16208
imp 16209 89
+ 1406 1
= 16211 3795
imp 16212 89
all 16213
imp 16214 89
+ 3795 8
= 16216 133
spec 16213 8 1705
+ 1406 18
= 16219 3832
+ 8307 1
= 16219 16221
= 16219 1
+ 5 3858
+ 1 16224
+ 1037 113
+ 8307 3885
= 1 16227
= 16227 1
+ 15952 3832
+ 15954 15878
= 16231 1
+ 1 3858
+ 5 16233
spec 32 3858 8779
+ 252 3832
+ 5 16236
+ 395 15878
+ 17 16238
= 16239 25
= 16238 1
+ 1 3795
+ 5 1406
= 16243 8
spec 8624 112 8625
refl 16242
law 16246
subst 16244 3795 3858 16245 16247
+ 309 8
+ 5 1788
= 16249 16250
all 16251
spec 34 252 1705
spec 16252 1 16253
spec 3823 112 16254
subst 16241 16242 16233 16248 16255
refl 16237
law 16257
subst 16240 16236 16233 16256 16258
+ 15954 1
+ 17 1640
= 16260 16261
spec 8420 252 8421
spec 16262 3832 16263
subst 16232 16237 16234 16259 16264
subst 16232 16234 16225 16235 16265
+ 15952 113
+ 15954 3885
= 16268 16260
refl 16267
law 16270
subst 16269 113 3832 15525 16271
+ 1 3885
= 16227 16273
refl 16226
law 16275
subst 16274 1037 15952 16061 16276
subst 16229 16267 16230 16272 16277
subst 16229 16230 16225 16266 16278
subst 16228 16226 16225 16279 16276
+ 3858 13
+ 127 395
+ 16282 8473
= 16283 1
+ 1 15952
+ 112 16285
+ 5 15954
+ 127 16287
= 16288 1
+ 112 15952
+ 1 16290
+ 127 15954
+ 5 16292
= 16293 8
+ 127 25
= 16295 15864
spec 8921 5 8922
spec 16296 252 16297
refl 16291
law 16299
subst 16294 16290 16224 16298 16300
spec 3868 15952 8929
subst 16289 16291 16225 16301 16302
+ 252 13
+ 112 16304
+ 395 8473
+ 127 16306
= 16307 128
= 16306 1
+ 1 1037
+ 5 8307
= 16311 8
refl 16310
law 16313
subst 16312 1037 15952 16061 16314
spec 3823 5 16254
subst 16309 16310 16285 16315 16316
refl 16305
law 16318
subst 16308 16304 16285 16317 16319
+ 16282 1
+ 127 1640
= 16321 16322
+ 1037 1
= 16324 8918
all 16325
spec 23 112 1705
spec 16326 252 16327
spec 16323 13 16328
subst 16284 16305 16286 16320 16329
subst 16284 16286 16225 16303 16330
+ 3858 8
+ 16282 18
= 16333 16321
refl 16332
law 16335
subst 16334 8 13 8721 16336
+ 1 18
= 16219 16338
refl 16216
law 16340
subst 16339 3795 3858 16245 16341
subst 16223 16332 16281 16337 16342
subst 16223 16281 16225 16331 16343
subst 16223 16225 16226 16280 16344
subst 16222 113 17 15943 16345
subst 16220 1037 127 15933 16346
mp 16217 16218 16347
intro 16348
mp 16215 1705 16349
intro 16350
gen 16351
mp 116 1705 16352
intro 16353
dne 16354
mp 16210 1705 16355
intro 16356
gen 16357
mp 131 1705 16358
intro 16359
dne 16360
intro 16361
intro 16362
gen 16363
gen 16364
gen 16365
gen 16366
mp 145 16205 16367
intro 16368
= 3866 17
spec 12876 8 1705
+ 252 18
= 16372 1
= 16372 13
= 1 6660
subst 16375 3885 112 1705 6790
refl 112
law 16377
subst 10298 112 3885 16376 16378
+ 1 15878
+ 6660 5
= 1 16381
= 16381 1
+ 6954 5
= 16384 1
+ 5 8467
spec 32 127 8779
+ 17 1037
= 16388 25
spec 3812 1 3813
refl 3867
law 16391
subst 16389 128 8467 16390 16392
+ 6954 1
+ 17 1501
= 16394 16395
spec 8420 127 8421
spec 16396 1 16397
subst 16385 3867 16386 16393 16398
subst 16385 16386 16380 16387 16399
= 16381 13
spec 3812 5 3813
refl 3886
law 16403
subst 16401 3885 15878 16402 16404
subst 16383 15887 16380 16400 16405
subst 16382 3886 16380 16406 16404
+ 127 13
+ 252 8473
= 16409 1
+ 5 6660
= 16411 8
refl 16273
law 16413
subst 16412 3885 15878 16402 16414
spec 3824 1 3825
spec 8920 5 16416
subst 16410 16273 16380 16415 16417
= 16372 1501
refl 3866
law 16420
subst 16419 8 13 8721 16421
subst 16373 16408 16380 16418 16422
subst 16373 16380 3886 16407 16423
subst 16374 3885 112 16379 16424
subst 16373 113 17 15943 16425
mp 16370 16371 16426
intro 16427
mp 12878 1705 16428
intro 16429
gen 16430
mp 116 1705 16431
intro 16432
dne 16433
mp 2475 1705 16434
intro 16435
gen 16436
mp 116 1705 16437
intro 16438
dne 16439
intro 16440
intro 16441
gen 16442
gen 16443
gen 16444
mp 126 16369 16445
intro 16446
= 11075 1
spec 106 0 1705
= 3534 1
subst 16450 5 1 1705 11079
mp 16448 16449 16451
intro 16452
intro 16453
gen 16454
gen 16455
mp 111 16447 16456
intro 16457
= 11100 193
spec 100 51 1705
= 1 6
subst 16461 193 304 11119 15676
subst 11104 304 193 16462 11102
mp 16459 16460 16463
intro 16464
gen 16465
mp 103 16458 16466
intro 16467
spec 95 1 1705
spec 3 1 1705
mp 3 16469 16470
intro 16471
gen 16472
mp 98 16468 16473
intro 16474
= 11105 1
spec 90 0 1705
mp 16476 16477 11109
intro 16478
gen 16479
mp 93 16475 16480
intro 16481
* 69 193
* 5 193
* 17 16484
= 16483 16485
imp 84 16486
all 16487
* 59 0
* 1 0
* 5 16490
= 16489 16491
ind 84
* 69 0
= 16494 1
* 5 0
= 4635 70
= 1 16496
mul0 1
law 16499
refl 16490
law 16501
subst 16498 16490 0 16500 16502
refl 16496
law 16504
subst 16497 0 16490 16503 16505
= 1 4635
mul0 5
law 16508
subst 16507 16496 0 16509 16505
subst 2049 16496 16491 16506 16510
mul0 59
law 16512
subst 16495 0 16491 16511 16513
mp 16492 16493 16514
* 934 6
= 16516 1
+ 82 69
* 934 5
+ 16519 934
= 16520 1
+ 83 69
+ 11779 934
= 16523 1
+ 59 5
* 17 16525
+ 69 17
* 112 16527
= 16528 882
* 17 6
= 1 16530
mulS 5 1
law 16532
refl 16484
law 16534
subst 16531 16484 16525 16533 16535
refl 16526
law 16537
subst 16529 16525 16484 16536 16538
= 1 16528
+ 69 1
* 112 16541
+ 11779 882
= 16542 16543
spec 9350 59 9351
spec 16544 5 16545
subst 16540 16526 16522 16546 16538
subst 16524 16526 16485 16539 16547
= 16520 10861
refl 16518
law 16550
subst 16549 82 83 1705 16551
subst 16521 16522 16485 16548 16552
mulS 69 1
law 16554
subst 16517 16518 16485 16553 16555
intro 16556
gen 16557
mp 16488 16515 16558
gen 16559
gen 16560
mp 87 16482 16561
intro 16562
+ 112 17
* 16564 5
= 16565 1
* 1 18
* 5 16564
= 16568 1
+ 4511 64
+ 355 1307
= 16571 1
+ 70 64
+ 148 1307
= 16574 4588
spec 66 1 1705
spec 65 5 16576
refl 16573
law 16578
subst 16575 64 59 16577 16579
+ 1 1307
= 16571 16581
spec 65 17 16576
refl 16570
law 16584
subst 16582 4511 70 16583 16585
subst 16572 16573 77 16580 16586
* 5 113
+ 355 59
= 16588 16589
spec 73 17 8568
spec 16590 5 16591
subst 16569 16570 77 16587 16592
* 16564 1
* 1 16564
= 16594 16595
spec 66 18 1705
spec 16596 1 16597
subst 16566 16567 77 16593 16598
gen 16599
gen 16600
gen 16601
mp 81 16563 16602
intro 16603
* 17 15700
* 17 193
+ 69 16606
= 16605 16607
imp 72 16608
all 16609
* 5 11105
+ 59 16496
= 16611 16612
ind 72
* 17 11075
= 16615 1
= 69 1
+ 59 0
+ 69 0
= 16619 16541
refl 16618
law 16621
subst 16620 0 16496 16510 16622
= 1 16619
add0 59
law 16625
subst 16624 16618 59 16626 16622
subst 16617 16618 16612 16623 16627
= 16615 70
refl 16611
law 16630
subst 16629 11105 1 11109 16631
subst 16616 59 16612 16628 16632
mp 16613 16614 16633
* 112 15713
= 16635 1
* 17 9
s 18
* 112 16638
= 16639 1
+ 68 17
* 112 18
+ 16642 112
= 16643 1
+ 71 17
+ 934 148
+ 16646 112
= 16647 1
+ 70 17
+ 69 16649
+ 148 112
+ 934 16651
+ 934 1
= 16652 16653
* 112 6
= 1 16655
mulS 17 1
law 16657
refl 16606
law 16659
subst 16656 16606 16649 16658 16660
refl 16650
law 16662
subst 16654 16649 16606 16661 16663
+ 16646 1
+ 934 4588
= 16665 16666
+ 3423 5
+ 16668 1
+ 3423 8
= 16669 16670
all 16671
spec 23 69 1705
spec 16672 70 16673
spec 16667 17 16674
subst 16648 16650 16607 16664 16675
= 16643 3832
refl 16641
law 16678
subst 16677 68 71 1705 16679
subst 16644 16645 16607 16676 16680
mulS 17 8
law 16682
subst 16640 16641 16607 16681 16683
= 16635 882
addS 5 1
law 16686
refl 16605
law 16688
subst 16685 15700 9 16687 16689
subst 16636 16637 16607 16684 16690
intro 16691
gen 16692
mp 16610 16634 16693
gen 16694
gen 16695
mp 75 16604 16696
intro 16697
= 16484 14043
imp 65 16699
all 16700
= 16490 48
ind 65
= 16496 1
* 0 5
= 1 16705
spec 49 1 1705
refl 48
law 16708
subst 16706 48 0 16707 16709
subst 16704 0 48 16710 16500
mp 16702 16703 16711
= 16530 1
= 16527 1
+ 64 5
* 6 17
= 1 16716
spec 62 1 1705
spec 61 5 16718
refl 14043
law 16720
subst 16717 14043 16715 16719 16721
= 16527 42
refl 16525
law 16724
subst 16723 59 64 1705 16725
subst 16714 16715 14043 16722 16726
subst 16713 16525 14043 16727 16533
intro 16728
gen 16729
mp 16701 16712 16730
gen 16731
mp 67 16698 16732
intro 16733
* 6 193
+ 16484 193
= 16735 16736
imp 61 16737
all 16738
+ 16490 0
= 14184 16740
ind 61
= 14188 1
+ 16496 0
= 1 16744
add0 16490
law 16746
refl 16740
law 16748
subst 16745 16740 16490 16747 16749
subst 2049 16490 16740 16750 16503
subst 16743 0 16740 16751 14192
mp 16741 16742 16752
* 168 6
= 16754 1
+ 11329 168
= 16756 1
+ 60 6
+ 69 5
+ 16759 168
= 16760 1
+ 60 5
s 16762
+ 16759 17
s 16764
= 16765 1
+ 16525 1
s 16767
+ 16527 5
s 16769
= 16770 1
+ 16525 193
+ 16527 6
= 16773 15702
refl 16772
law 16775
subst 16774 16525 16484 16536 16776
= 1 16773
addS 16525 1
law 16779
subst 16778 16772 16768 16780 16776
subst 16771 16772 16736 16777 16781
= 16765 193
+ 16759 1
+ 16541 5
= 16784 16785
+ 1020 1
+ 16653 5
= 16787 16788
all 16789
spec 29 59 1705
spec 16790 1 16791
spec 16786 5 16792
refl 16763
law 16794
subst 16783 16762 16767 16793 16795
subst 16766 16768 16736 16782 16796
addS 60 5
law 16798
subst 16761 16763 16736 16797 16799
= 16756 15705
subst 16801 58 60 1705 14312
subst 16757 16758 16736 16800 16802
mulS 6 1
law 16804
subst 16755 14310 16736 16803 16805
intro 16806
gen 16807
mp 16739 16753 16808
gen 16809
mp 63 16734 16810
intro 16811
* 51 193
= 16813 193
imp 56 16814
all 16815
* 51 0
= 16817 0
ind 56
mul0 51
law 16820
mp 16818 16819 16821
* 51 6
= 16823 1
+ 55 51
+ 218 51
= 16826 1
+ 55 0
s 16828
+ 218 0
s 16830
= 16831 1
subst 13146 55 1 1705 13148
= 16831 193
add0 55
law 16835
refl 16829
law 16837
subst 16834 16828 55 16836 16838
subst 16832 13139 193 16833 16839
addS 55 0
law 16841
subst 16827 16829 193 16840 16842
mulS 51 1
law 16844
subst 16824 16825 193 16843 16845
intro 16846
gen 16847
mp 16816 16822 16848
mp 57 16812 16849
intro 16850
= 8515 1
+ 16490 1
+ 16496 5
= 16854 1
= 16854 13
refl 16853
law 16857
subst 16856 16490 0 16500 16858
subst 16855 2 1 16470 16859
mulS 1 0
law 16861
subst 16852 16853 1 16860 16862
gen 16863
mp 54 16851 16864
intro 16865
* 0 193
= 16867 0
imp 49 16868
all 16869
* 0 0
= 16871 0
ind 49
mul0 0
law 16874
mp 16872 16873 16875
* 0 6
= 16877 1
+ 48 0
+ 16705 0
= 16880 1
add0 48
law 16882
subst 16881 48 0 1705 16883
mulS 0 1
law 16885
subst 16878 16879 0 16884 16886
intro 16887
gen 16888
mp 16870 16876 16889
mp 50 16866 16890
intro 16891
= 113 25
imp 16893 4387
= 128 8
= 127 5
imp 16895 16896
all 16897
spec 40 17 1705
spec 16898 5 16899
spec 16894 1 16900
= 135 1
= 15761 1
spec 14 5 11101
subst 16903 13 8 16904 1705
subst 16902 42 8 16905 15797
mp 36 16901 16906
intro 16907
gen 16908
gen 16909
gen 16910
mp 47 16892 16911
intro 16912
+ 17 193
= 16914 15700
imp 16915 37
imp 38 16916
all 16917
= 11075 11105
imp 16919 104
ind 38
subst 16450 11105 1 11109 1705
subst 4205 11075 1 16922 15718
intro 16923
mp 16920 16921 16924
= 15756 9
inj 25 8
law 16927
+ 112 6
= 16929 1
subst 16930 15700 9 16687 1705
= 1 16929
addS 17 1
law 16933
refl 16914
law 16935
subst 16932 16914 15756 16934 16936
subst 15759 16914 9 16931 16937
mp 16926 16928 16938
mp 36 1705 16939
intro 16940
intro 16941
gen 16942
mp 16918 16925 16943
gen 16944
gen 16945
mp 41 16913 16946
intro 16947
+ 112 18
= 16949 1
+ 16564 5
= 16951 1
+ 8473 1
+ 17 112
+ 16954 1
= 16955 9201
spec 8420 17 8421
spec 16956 1 16957
= 16951 13
spec 3833 5 3834
refl 19
law 16961
subst 16959 18 8473 16960 16962
subst 16952 16953 31 16958 16963
= 1 16951
+ 16564 1
= 16966 9200
spec 3888 5 3889
spec 16967 1 16968
subst 16965 19 20 16969 16962
subst 16950 19 31 16964 16970
gen 16971
gen 16972
gen 16973
mp 35 16948 16974
intro 16975
+ 17 13
+ 135 17
= 1 16978
spec 3888 1 3889
spec 8419 5 16980
refl 26
law 16982
subst 16979 26 16977 16981 16983
= 16949 113
refl 20
law 16986
subst 16985 8 13 8721 16987
subst 16950 16977 26 16984 16988
subst 16952 20 26 16989 16969
gen 16990
gen 16991
gen 16992
mp 30 16976 16993
intro 16994
+ 18 193
+ 17 15700
= 16996 16997
imp 21 16998
all 16999
+ 8 0
+ 5 11105
= 17001 17002
ind 21
+ 18 0
= 17005 1
= 18 25
= 1 11075
refl 11105
law 17009
subst 17008 11105 1 11109 17010
refl 8
law 17012
subst 17007 1 11105 17011 17013
add0 8
law 17015
subst 17006 8 17002 17014 17016
mp 17003 17004 17017
+ 16564 6
= 17019 1
s 19
s 16951
= 17022 1
s 20
s 16949
= 17025 1
+ 17 9
+ 112 16638
= 17028 113
= 1 15713
subst 17030 15700 9 16687 15729
refl 17027
law 17032
subst 17029 9 15700 17031 17033
= 1 17028
addS 17 8
law 17036
subst 17035 17027 17024 17037 17033
subst 17026 17027 16997 17034 17038
= 17022 193
refl 17021
law 17041
subst 17040 19 20 1705 17042
subst 17023 17024 16997 17039 17043
addS 18 1
law 17045
subst 17020 17021 16997 17044 17046
intro 17047
gen 17048
mp 17000 17018 17049
gen 17050
gen 17051
mp 24 16995 17052
intro 17053
= 15700 11047
imp 14 17055
all 17056
= 11105 2
ind 14
+ 0 5
= 1 17060
refl 2
law 17062
subst 17061 2 1 16470 17063
subst 16448 1 2 17064 11109
mp 17058 17059 17065
= 16638 1
s 13
= 1 11050
spec 11 1 1705
spec 10 5 17070
subst 17069 11047 17068 17071 11121
= 16638 193
refl 9
law 17074
subst 17073 8 13 1705 17075
subst 17067 17068 11047 17072 17076
subst 15714 9 11047 17077 16687
intro 17078
gen 17079
mp 17057 17066 17080
gen 17081
mp 16 17054 17082
intro 17083
+ 6 193
s 15700
= 17085 17086
imp 10 17087
all 17088
+ 193 0
= 17090 11106
ind 10
+ 6 0
= 17093 1
subst 15654 1 11105 17011 15676
add0 193
law 17096
subst 17094 193 11106 17095 17097
mp 17091 17092 17098
+ 168 6
= 17100 1
s 7
s 11053
= 17103 1
s 9
s 16638
= 17106 193
refl 17105
law 17108
subst 17107 9 15700 17031 17109
= 17103 193
refl 17102
law 17112
subst 17111 7 9 1705 17113
subst 17104 17105 17086 17110 17114
addS 6 1
law 17116
subst 17101 17102 17086 17115 17117
intro 17118
gen 17119
mp 17089 17099 17120
gen 17121
mp 12 17084 17122
intro 17123
+ 0 193
= 17125 193
imp 3 17126
all 17127
+ 0 0
= 17129 0
ind 3
add0 0
law 17132
mp 17130 17131 17133
+ 0 6
= 17135 1
s 2
s 17060
= 17138 193
refl 17137
law 17140
subst 17139 2 1 1705 17141
addS 0 1
law 17143
subst 17136 17137 193 17142 17144
intro 17145
gen 17146
mp 17128 17134 17147
mp 4 17124 17148"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2))))))))) :=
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
