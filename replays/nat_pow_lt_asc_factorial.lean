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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
+ 53 1
* 5 54
s 55
+ 56 3
s 27
* 58 36
s 59
= 57 60
imp 61 7
all 62
imp 63 7
* 3 60
+ 65 55
= 43 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
imp 52 73
imp 33 74
all 75
all 76
s 43
+ 78 3
v n5
s 80
* 81 5
s 82
= 79 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 43
= 17 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 96 7
imp 77 97
imp 98 7
imp 99 7
imp 26 100
imp 101 7
imp 102 7
all 103
imp 104 7
imp 105 7
all 106
imp 107 7
v n9
= 28 109
imp 110 7
all 111
imp 112 7
* 27 5
s 114
+ 115 3
= 116 60
imp 117 7
all 118
imp 119 7
+ 65 114
= 43 121
imp 122 7
all 123
imp 124 7
imp 125 7
imp 120 126
imp 127 7
imp 52 128
imp 113 129
all 130
all 131
s 29
* 133 5
s 134
= 79 135
imp 136 7
all 137
imp 138 7
* 3 135
+ 140 43
= 17 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
imp 148 7
imp 132 149
imp 150 7
imp 151 7
imp 26 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 157 7
all 158
imp 159 7
+ 1 3
+ 29 1
v n6
+ 162 163
= 161 164
imp 165 7
all 166
imp 167 7
+ 163 1
+ 169 80
= 161 170
imp 168 171
+ 164 3
= 173 1
imp 174 7
all 175
imp 176 7
= 3 0
imp 177 178
imp 179 7
imp 172 180
imp 181 7
= 35 163
imp 183 7
all 184
imp 185 7
= 5 0
imp 186 187
+ 163 3
= 189 5
imp 190 7
all 191
imp 192 7
+ 109 36
= 194 43
+ 81 3
= 196 135
imp 197 7
all 198
imp 199 7
+ 140 80
= 17 201
imp 202 7
all 203
imp 204 7
imp 205 7
imp 200 206
imp 207 7
imp 208 7
imp 132 209
imp 210 7
imp 211 7
imp 26 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
v n14
= 28 221
imp 222 7
all 223
imp 224 7
imp 225 129
all 226
all 227
v n12
s 229
* 230 5
s 231
= 79 232
imp 233 7
all 234
imp 235 7
* 3 232
+ 237 43
= 17 238
imp 239 7
all 240
imp 241 7
imp 242 7
imp 236 243
imp 244 7
imp 245 7
imp 228 246
imp 247 7
imp 248 7
imp 26 249
imp 250 7
imp 251 7
all 252
imp 253 7
imp 254 7
all 255
imp 256 7
= 28 53
imp 258 7
all 259
imp 260 7
imp 261 129
all 262
all 263
s 36
+ 265 3
s 163
* 267 5
s 268
= 266 269
imp 270 7
all 271
imp 272 7
* 3 269
+ 274 36
= 17 275
imp 276 7
all 277
imp 278 7
imp 279 7
imp 273 280
imp 281 7
imp 282 7
imp 264 283
imp 284 7
imp 285 7
imp 26 286
imp 287 7
imp 288 7
all 289
imp 290 7
imp 291 7
all 292
imp 293 7
* 5 3
* 295 80
= 296 17
imp 297 7
imp 294 298
imp 299 7
imp 300 7
imp 257 301
imp 302 7
imp 303 7
imp 220 304
imp 305 7
imp 306 7
imp 195 307
imp 308 7
imp 309 7
all 310
imp 311 7
imp 312 7
all 313
imp 314 7
imp 315 7
all 316
imp 317 7
imp 318 7
all 319
imp 320 7
imp 193 321
imp 322 7
imp 188 323
imp 324 7
imp 325 7
imp 182 326
imp 327 7
imp 328 7
all 329
imp 330 7
= 17 295
imp 332 7
imp 331 333
imp 334 7
imp 335 7
imp 160 336
imp 337 7
imp 338 7
all 339
imp 340 7
imp 341 7
all 342
imp 343 7
= 28 5
imp 345 7
all 346
imp 347 7
imp 344 348
imp 108 349
all 350
all 351
imp 10 352
all 353
all 354"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
imp 447 201
imp 117 191
imp 991 89
imp 990 992
imp 993 89
imp 994 89
all 995
imp 996 89
all 997
all 998
= 0 0
imp 186 1000
+ 127 112
= 1002 274
v n10
= 169 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 924
all 1009
all 1010
+ 635 1
s 762
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 274
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1011 1029
imp 1030 89
imp 1031 89
imp 254 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 169 795
imp 1041 89
all 1042
imp 1043 89
imp 1044 924
all 1045
all 1046
s 591
* 1048 5
s 1049
= 634 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 762
imp 1076 89
all 1077
imp 1078 89
imp 1079 924
all 1080
all 1081
* 861 5
s 1083
= 737 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 254 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 0
= 1110 17
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
imp 1075 1115
imp 1116 89
imp 1117 89
imp 1040 1118
imp 1119 89
imp 1120 89
imp 1003 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 204 1135
imp 1136 89
imp 1001 1137
imp 1138 89
imp 186 1139
all 1140
all 1141
+ 274 112
= 1143 584
v n11
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 924
all 1150
all 1151
s 795
* 1153 5
s 1154
= 1012 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 274
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1152 1169
imp 1170 89
imp 1171 89
imp 254 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 634 1015
imp 1181 89
all 1182
imp 1183 89
+ 1020 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1011 1193
imp 1194 89
imp 1195 89
imp 254 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
+ 1048 1
= 1207 584
imp 1208 89
all 1209
imp 1210 89
= 127 0
imp 1211 1212
+ 584 1
= 1214 591
imp 1215 89
all 1216
imp 1217 89
+ 795 112
= 1219 1004
v n15
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 924
all 1226
all 1227
v n13
s 1229
* 1230 5
s 1231
= 1012 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 274
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 254 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
v n14
= 169 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 924
all 1263
all 1264
v n12
s 1266
* 1267 5
s 1268
= 634 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1265 1283
imp 1284 89
imp 1285 89
imp 254 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 762
= 1295 17
imp 1296 89
imp 1109 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1305 89
imp 1220 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1218 1320
imp 1321 89
imp 1213 1322
imp 1323 89
imp 1206 1324
imp 1109 1325
imp 1204 1326
imp 1180 1327
imp 1144 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
= 7 0
imp 1337 89
all 1338
imp 1339 89
= 51 0
imp 1340 1341
+ 0 112
= 1343 127
= 1012 1050
imp 1345 89
all 1346
imp 1347 89
+ 1055 274
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1047 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 241
imp 1369 89
all 1370
imp 1371 89
+ 246 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 927 1381
imp 1382 89
imp 1383 89
imp 254 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 59 51
= 1393 17
imp 1394 89
imp 1109 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1368 1401
imp 1402 89
imp 1403 89
imp 1344 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 97 1418
imp 1419 89
imp 1342 1420
imp 1421 89
all 1422
imp 186 89
imp 1424 204
all 1425
all 1426
= 737 241
imp 1428 89
all 1429
imp 1430 89
+ 246 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 927 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 1 51
imp 1451 1452
all 1453
= 737 874
imp 1455 89
all 1456
imp 1457 89
+ 879 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 955 1467
imp 1468 89
imp 1469 89
imp 254 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 169 591
imp 1479 89
all 1480
imp 1481 89
imp 1482 924
all 1483
all 1484
* 635 5
s 1486
= 737 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 112
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 254 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
* 168 1
= 5 1513
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1478 1520
all 1521
all 1522
= 634 1487
imp 1524 89
all 1525
imp 1526 89
+ 1492 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1485 1536
imp 1537 89
imp 1538 89
imp 254 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1512 104
imp 1547 1548
all 1549
all 1550
all 1551
imp 1109 1206
imp 1204 1553
imp 1180 1554
imp 1144 1555
imp 1324 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
+ 373 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 274
imp 1573 89
all 1574
imp 1575 89
+ 591 112
= 1577 762
= 169 1229
imp 1579 89
all 1580
imp 1581 89
imp 1582 924
all 1583
all 1584
s 1145
* 1586 5
s 1587
= 1012 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 274
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1585 1602
imp 1603 89
imp 1604 89
imp 254 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 169 1266
imp 1614 89
all 1615
imp 1616 89
imp 1617 924
all 1618
all 1619
s 1004
* 1621 5
s 1622
= 634 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 274
= 1649 17
imp 1650 89
imp 1109 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1613 1657
imp 1658 89
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1576 1674
imp 1675 89
imp 1572 1676
imp 1677 89
= 1012 633
imp 1679 89
all 1680
imp 1681 89
imp 1682 191
= 634 274
imp 1684 89
all 1685
imp 1686 89
+ 1048 112
= 1688 762
= 169 1267
imp 1690 89
all 1691
imp 1692 89
imp 1693 924
all 1694
all 1695
s 1621
* 1697 5
s 1698
= 634 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 127
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1696 1713
imp 1714 89
imp 1715 89
imp 254 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1206 89
imp 1109 1725
imp 1726 89
imp 1727 89
imp 1724 1728
imp 1729 89
imp 1730 89
imp 1613 1731
imp 1732 89
imp 1733 89
imp 1689 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1687 1748
imp 1749 89
imp 1683 1750
imp 1751 89
s 635
+ 1753 1
= 1754 633
imp 1755 89
all 1756
imp 1757 89
imp 1758 216
= 1688 1013
= 169 1230
imp 1761 89
all 1762
imp 1763 89
imp 1764 924
all 1765
all 1766
s 1586
* 1768 5
s 1769
= 1012 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 274
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 254 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 274 127
* 59 1796
= 1797 17
imp 1798 89
imp 1109 1799
imp 1800 89
imp 1801 89
imp 1724 1802
imp 1803 89
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1807 89
imp 1760 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 639 1822
imp 1823 89
imp 1759 1824
imp 1825 89
imp 1752 1826
imp 1678 1827
imp 1566 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 952 235
all 1835
all 1836
= 737 17
imp 1838 89
all 1839
imp 1840 89
imp 1841 191
imp 1204 1728
imp 1843 89
imp 1844 89
imp 1180 1845
imp 1846 89
imp 1847 89
imp 1144 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 447 1862
imp 1863 89
imp 1842 1864
imp 1865 89
imp 1866 191
imp 1841 1867
all 1868
all 1869
all 1870
= 634 112
imp 1872 89
all 1873
imp 1874 89
imp 1875 1571
= 113 127
imp 1877 89
all 1878
imp 1879 89
+ 584 112
= 1881 591
= 1012 1623
imp 1883 89
all 1884
imp 1885 89
+ 1628 274
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 89
imp 1620 1895
imp 1896 89
imp 1897 89
imp 254 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
= 634 1155
imp 1907 89
all 1908
imp 1909 89
+ 1160 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1152 1919
imp 1920 89
imp 1921 89
imp 254 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1654
imp 1931 89
imp 1932 89
imp 1906 1933
imp 1934 89
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1880 1950
imp 1951 89
imp 1876 1952
imp 1953 89
imp 1875 191
imp 1930 1728
imp 1956 89
imp 1957 89
imp 1906 1958
imp 1959 89
imp 1960 89
imp 1882 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1880 1975
imp 1976 89
imp 1955 1977
imp 1978 89
imp 1979 104
imp 1954 1980
all 1981
all 1982
all 1983
all 1984
imp 180 1341
= 1002 127
imp 1075 1398
imp 1988 89
imp 1989 89
imp 1368 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 92 2007
imp 2008 89
imp 1986 2009
imp 2010 89
all 2011
= 634 373
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 737 127
imp 2018 89
all 2019
imp 2020 89
+ 861 112
= 2022 591
= 169 1586
imp 2024 89
all 2025
imp 2026 89
imp 2027 924
all 2028
all 2029
s 1153
* 2031 5
s 2032
= 634 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 254 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1728
imp 2059 89
imp 2060 89
imp 1906 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 872 1
= 2083 373
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 737 633
imp 2089 89
all 2090
imp 2091 89
= 2022 1048
= 1012 1699
imp 2094 89
all 2095
imp 2096 89
+ 1704 274
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1696 2106
imp 2107 89
imp 2108 89
imp 254 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2058 1802
imp 2118 89
imp 2119 89
imp 2117 2120
imp 2121 89
imp 2122 89
imp 2093 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2092 2137
imp 2138 89
imp 2088 2139
imp 2140 89
imp 2082 2141
imp 1954 2142
all 2143
all 2144
all 2145
all 2146
imp 1866 89
all 2148
imp 2149 89
all 2150
all 2151
= 231 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 231 2157
imp 2156 2158
+ 1002 1
= 2160 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 191
imp 2165 89
imp 2159 2166
imp 2167 89
imp 495 1571
= 1881 127
imp 1368 1933
imp 2171 89
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 121 2187
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
all 2201
= 634 1084
imp 2203 89
all 2204
imp 2205 89
+ 1089 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1082 2215
imp 2216 89
imp 2217 89
imp 254 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 274
= 231 2227
imp 2228 89
all 2229
imp 2230 89
= 231 1796
imp 2231 2232
+ 2227 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 274
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 274 1
= 2248 5
imp 2249 89
all 2250
imp 2251 89
+ 762 112
= 2253 127
= 634 1588
imp 2255 89
all 2256
imp 2257 89
+ 1593 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1585 2267
imp 2268 89
imp 2269 89
imp 254 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1654
imp 2279 89
imp 2280 89
imp 1368 2281
imp 2282 89
imp 2283 89
imp 2254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2252 2298
imp 2299 89
imp 2247 2300
imp 2301 89
imp 2302 89
imp 2242 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 17 59
imp 2309 89
imp 2308 2310
imp 2311 89
imp 2312 89
imp 2226 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
* 5 584
s 2327
+ 2328 1
= 2329 280
imp 2330 89
all 2331
imp 2332 89
+ 285 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 273 2341
imp 258 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 254 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1452
all 2357
all 2358
imp 868 1467
imp 2360 89
imp 2361 89
imp 254 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 5 762
s 2371
+ 2372 1
= 2373 280
imp 2374 89
all 2375
imp 2376 89
+ 285 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 273 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 254 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 1 112
= 5 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2370 2408
all 2409
all 2410
all 2411
imp 2389 1536
imp 2413 89
imp 2414 89
imp 254 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2400 104
imp 2423 2424
all 2425
all 2426
all 2427
all 2428
= 169 1048
imp 2430 89
all 2431
imp 2432 89
imp 2433 2386
all 2434
all 2435
* 1753 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2436 2452
imp 2453 89
imp 2454 89
imp 254 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 5 112
= 1 2464
imp 2463 2465
imp 2423 2466
all 2467
all 2468
all 2469
all 2470
s 146
+ 2472 1
= 2473 148
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 319 2478
imp 1875 2479
all 2480
all 2481
all 2482
all 2483
s 133
+ 2485 1
= 2486 135
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 1875 2491
all 2492
all 2493
all 2494
all 2495
imp 860 235
all 2497
all 2498
imp 235 2499
all 2500
imp 1211 191
imp 1294 1728
imp 2503 89
imp 2504 89
imp 1257 2505
imp 2506 89
imp 2507 89
imp 1220 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1218 2522
imp 2523 89
imp 2502 2524
imp 2525 89
= 127 59
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2530 89
imp 1204 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1570 191
imp 1648 1728
imp 2541 89
imp 2542 89
imp 1613 2543
imp 2544 89
imp 2545 89
imp 1578 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 1576 2560
imp 2561 89
imp 2540 2562
imp 2563 89
imp 2564 2309
imp 2226 2565
imp 2539 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 634 0
imp 2573 89
all 2574
imp 2575 89
imp 2576 191
= 2 127
imp 2578 89
all 2579
imp 2580 89
= 1343 591
imp 1392 1728
imp 2583 89
imp 2584 89
imp 1906 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2581 2602
imp 2603 89
imp 2577 2604
imp 2605 89
imp 2606 2310
imp 2607 89
imp 2608 89
imp 1392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1452
all 2618
all 2619
= 18 112
imp 1880 2621
imp 132 1571
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1880 444
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
imp 2232 89
all 2638
imp 2639 89
imp 2640 2153
+ 1796 1
= 2642 51
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 127
imp 2651 89
all 2652
imp 2653 89
= 17 0
imp 2654 2655
= 1577 127
* 59 584
= 2658 17
imp 2659 89
imp 1109 2660
imp 2661 89
imp 2662 89
imp 1648 2663
imp 2664 89
imp 2665 89
imp 1368 2666
imp 2667 89
imp 2668 89
imp 2657 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 707 2683
imp 2684 89
imp 2656 2685
imp 2686 89
imp 2687 89
imp 2650 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2168 2191
imp 2693 2694
all 2695
all 2696
all 2697
all 2698
imp 2654 1571
imp 1368 1657
imp 2701 89
imp 2702 89
imp 2657 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 707 2717
imp 2718 89
imp 2700 2719
imp 2720 89
imp 2721 89
imp 2650 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 104
imp 2693 2728
all 2729
all 2730
all 2731
all 2732
+ 762 591
= 231 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 231 2739
imp 2738 2740
+ 2734 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 191
imp 2747 89
imp 2741 2748
imp 2749 89
= 7 591
imp 2751 89
all 2752
imp 2753 89
imp 2754 1571
+ 591 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
+ 1004 112
= 2761 127
= 634 1232
imp 2763 89
all 2764
imp 2765 89
+ 1237 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1228 2775
imp 2776 89
imp 2777 89
imp 254 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1654
imp 2787 89
imp 2788 89
imp 1368 2789
imp 2790 89
imp 2791 89
imp 2762 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2755 2808
imp 2809 89
imp 2810 89
imp 2750 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2528
imp 2817 89
imp 2818 89
imp 1204 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2308 2309
imp 2226 2828
imp 2827 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 2740 89
all 2836
imp 2837 89
imp 2838 2228
+ 2739 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 191
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 584
imp 2849 89
all 2850
imp 2851 89
imp 2852 1571
= 1214 5
imp 2854 89
all 2855
imp 2856 89
= 1219 127
imp 1294 1654
imp 2859 89
imp 2860 89
imp 1368 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2857 2878
imp 2879 89
imp 2853 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 112 59
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
imp 1075 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 737 274
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
= 2248 112
imp 2907 89
all 2908
imp 2909 89
= 2253 584
imp 2278 1728
imp 2912 89
imp 2913 89
imp 1180 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 2890
imp 2936 89
imp 2937 89
imp 1075 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2168 2946
imp 2901 2947
all 2948
all 2949
all 2950
all 2951
+ 274 0
= 231 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 231 2958
imp 2957 2959
+ 2953 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 1340 1571
imp 1392 1654
imp 2971 89
imp 2972 89
imp 1368 2973
imp 2974 89
imp 2975 89
imp 1344 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 97 2990
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
imp 2969 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2310
imp 3001 89
imp 3002 89
imp 1392 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1452
all 3012
all 3013
imp 2087 191
imp 2117 2061
imp 3016 89
imp 3017 89
imp 2093 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2092 3032
imp 3033 89
imp 3015 3034
imp 3035 89
* 373 5
* 1 168
= 3037 3038
imp 3036 3039
imp 1954 3040
all 3041
all 3042
all 3043
all 3044
+ 127 51
s 3046
+ 3047 1
+ 112 51
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
+ 3049 1
= 3055 3046
imp 3056 89
all 3057
imp 3058 89
+ 584 51
+ 3060 112
+ 591 51
= 3061 3062
+ 1266 51
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 924
all 3069
all 3070
+ 1004 51
s 3072
* 3073 5
s 3074
= 1012 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 274
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 254 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1145 51
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 924
all 3106
all 3107
+ 795 51
s 3109
* 3110 5
s 3111
= 634 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3108 3126
imp 3127 89
imp 3128 89
imp 254 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1728
imp 3138 89
imp 3139 89
imp 3100 3140
imp 3141 89
imp 3142 89
imp 3063 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3059 3157
imp 3158 89
imp 3054 3159
imp 3160 89
* 3049 5
+ 17 51
* 1 3163
= 3162 3164
imp 3161 3165
imp 1954 3166
all 3167
all 3168
all 3169
all 3170
= 169 3109
imp 3172 89
all 3173
imp 3174 89
imp 3175 924
all 3176
all 3177
s 3062
* 3179 5
s 3180
= 634 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 254 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 274 51
= 3208 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
+ 3209 1
= 3215 3060
imp 3216 89
all 3217
imp 3218 89
+ 762 51
+ 3220 112
= 3221 3109
+ 1258 51
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 924
all 3228
all 3229
s 3064
* 3231 5
s 3232
= 1012 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 274
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 254 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 1229 51
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 924
all 3264
all 3265
s 3101
* 3267 5
s 3268
= 634 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 254 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1728
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
imp 3222 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3219 3314
imp 3315 89
imp 3214 3316
imp 3317 89
imp 3318 2890
imp 3319 89
imp 3320 89
imp 3206 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 861 1
= 3330 274
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 2248 584
imp 3336 89
all 3337
imp 3338 89
= 2253 795
= 1012 1269
imp 3341 89
all 3342
imp 3343 89
+ 1274 274
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1265 3353
imp 3354 89
imp 3355 89
imp 254 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2914
imp 3365 89
imp 3366 89
imp 3340 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3339 3381
imp 3382 89
imp 3335 3383
imp 3384 89
imp 3385 2310
imp 3386 89
imp 3387 89
imp 1075 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
* 3049 1
= 5 3397
imp 3396 3398
imp 3329 3399
all 3400
all 3401
all 3402
all 3403
imp 201 994
all 3405
all 3406
all 3407
imp 2564 2310
imp 3409 89
imp 3410 89
imp 2226 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 191
imp 1841 3420
all 3421
all 3422
all 3423
= 169 1153
imp 3425 89
all 3426
imp 3427 89
imp 3428 924
all 3429
all 3430
s 1048
* 3432 5
s 3433
= 634 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 127
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 254 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 231 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 231 3465
imp 3464 3466
+ 3460 1
= 3468 51
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 861
imp 3477 89
all 3478
imp 3479 89
imp 3480 1571
= 3330 5
imp 3482 89
all 3483
imp 3484 89
+ 1153 112
= 3486 127
s 1258
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 924
all 3493
all 3494
s 1267
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 254 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 1654
imp 3524 89
imp 3525 89
imp 1368 3526
imp 3527 89
imp 3528 89
imp 3487 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3485 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
imp 3476 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2890
imp 3554 89
imp 3555 89
imp 3459 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 2888 2310
imp 3565 89
imp 3566 89
imp 1075 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 2157 1
= 5 3576
imp 3575 3577
imp 3564 3578
all 3579
all 3580
all 3581
all 3582
imp 3575 108
imp 2423 3584
all 3585
all 3586
all 3587
all 3588
= 634 2438
imp 3590 89
all 3591
imp 3592 89
+ 2443 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 2436 3602
imp 3603 89
imp 3604 89
imp 254 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3553 2310
imp 3614 89
imp 3615 89
imp 3459 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 186
imp 3613 3625
imp 565 3626
imp 432 3627
all 3628
all 3629
all 3630
all 3631
= 239 112
imp 3633 89
all 3634
imp 3635 89
imp 3575 186
imp 2423 3637
imp 3636 3638
imp 432 3639
all 3640
all 3641
all 3642
all 3643
+ 3062 584
= 231 3645
imp 3646 89
all 3647
imp 3648 89
+ 3060 274
= 231 3650
imp 3649 3651
+ 3645 1
= 3653 51
imp 3654 89
all 3655
imp 3656 89
imp 3657 191
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 2883
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 2310
imp 3667 89
imp 3668 89
imp 1075 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
* 5 3220
s 3678
+ 3679 1
= 3680 280
imp 3681 89
all 3682
imp 3683 89
+ 285 3678
= 127 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
imp 273 3692
imp 1482 3693
all 3694
all 3695
imp 3696 1536
imp 3697 89
imp 3698 89
imp 254 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
= 231 3046
imp 3708 89
all 3709
imp 3710 89
= 231 3209
imp 3712 89
all 3713
imp 3714 89
= 239 127
imp 3716 89
all 3717
imp 3718 89
* 5 3109
s 3720
+ 3721 1
= 3722 280
imp 3723 89
all 3724
imp 3725 89
+ 285 3720
= 127 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 273 3734
imp 1079 3735
all 3736
all 3737
= 1012 1084
imp 3739 89
all 3740
imp 3741 89
+ 1089 274
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 3738 3751
imp 3752 89
imp 3753 89
imp 254 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
+ 3220 591
= 231 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 3646
+ 3763 1
= 3769 51
imp 3770 89
all 3771
imp 3772 89
imp 3773 191
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 2811
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 2310
imp 3783 89
imp 3784 89
imp 1204 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
= 737 5
imp 3794 89
all 3795
imp 3796 89
imp 3793 3797
imp 3762 3798
imp 3719 3799
imp 3715 3800
= 231 3060
imp 3802 89
all 3803
imp 3804 89
= 239 274
imp 3806 89
all 3807
imp 3808 89
* 5 3072
s 3810
+ 3811 1
= 3812 280
imp 3813 89
all 3814
imp 3815 89
+ 285 3810
= 127 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 273 3824
imp 1044 3825
all 3826
all 3827
imp 3828 1064
imp 3829 89
imp 3830 89
imp 254 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
+ 3109 762
= 231 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 3764
+ 3840 1
= 3846 51
imp 3847 89
all 3848
imp 3849 89
imp 3850 191
imp 3851 89
imp 3845 3852
imp 3853 89
= 7 762
imp 3855 89
all 3856
imp 3857 89
imp 3858 1571
+ 762 1
= 3860 5
imp 3861 89
all 3862
imp 3863 89
+ 1145 112
= 3865 127
v n16
= 169 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 924
all 3872
all 3873
* 3488 5
s 3875
= 634 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 127
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3874 3890
imp 3891 89
imp 3892 89
imp 254 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 1654
imp 3902 89
imp 3903 89
imp 1368 3904
imp 3905 89
imp 3906 89
imp 3866 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3864 3921
imp 3922 89
imp 3859 3923
imp 3924 89
imp 3925 89
imp 3854 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 2310
imp 3932 89
imp 3933 89
imp 1930 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 186
imp 3839 3943
imp 3809 3944
imp 3805 3945
all 3946
= 231 3062
imp 3948 89
all 3949
imp 3950 89
* 5 3101
s 3952
+ 3953 1
= 3954 280
imp 3955 89
all 3956
imp 3957 89
+ 285 3952
= 127 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 273 3966
imp 1482 3967
all 3968
all 3969
imp 3970 1536
imp 3971 89
imp 3972 89
imp 254 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
+ 3072 584
= 231 3982
imp 3983 89
all 3984
imp 3985 89
+ 3109 274
= 231 3987
imp 3986 3988
+ 3982 1
= 3990 51
imp 3991 89
all 3992
imp 3993 89
imp 3994 191
imp 3995 89
imp 3989 3996
imp 3997 89
imp 3998 2883
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 2310
imp 4004 89
imp 4005 89
imp 1075 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 186
imp 3981 4015
imp 3636 4016
imp 3951 4017
all 4018
all 4019
hyp
spec 3643 3049 4021
spec 4020 17 4022
spec 3947 5 4023
spec 3801 1 4024
= 231 51
imp 4026 89
all 4027
imp 4028 89
imp 235 235
imp 4029 4030
imp 108 235
imp 319 4032
all 4033
spec 125 51 4021
spec 4034 51 4035
spec 4031 3049 4036
= 51 51
= 51 1
imp 4039 235
spec 110 51 4021
spec 4040 51 4041
refl 51
law 4043
mp 4038 4042 4044
mp 4029 4037 4045
= 634 3046
imp 4047 89
all 4048
imp 4049 89
= 231 633
imp 4051 89
all 4052
imp 4053 89
= 231 635
imp 4055 89
all 4056
imp 4057 89
= 1012 5
imp 4059 89
all 4060
imp 4061 89
imp 4062 235
imp 4058 4063
spec 4034 373 4035
spec 4064 3049 4065
spec 314 112 4021
mp 4054 4066 4067
= 373 3049
= 633 1
imp 4070 4062
spec 110 373 4021
spec 4071 3049 4072
+ 51 112
= 1 3046
+ 1 127
= 128 4076
spec 15 112 4021
spec 4077 51 4078
refl 3049
law 4080
subst 4075 3049 4074 4079 4081
= 3046 1
+ 112 0
s 4084
s 2958
= 4086 193
add0 112
law 4088
refl 4085
law 4090
subst 4087 4084 112 4089 4091
addS 112 0
law 4093
subst 4083 4085 373 4092 4094
subst 4075 3049 373 4095 4081
subst 4070 3049 4074 4079 4096
subst 4070 4074 3049 4082 4097
mp 4069 4073 4098
mp 4050 4068 4099
mp 3711 4046 4100
mp 3711 4025 4101
mp 3636 4102 4021
mp 3707 4103 4021
mp 3677 4104 4021
intro 4105
intro 4106
gen 4107
gen 4108
intro 4109
gen 4110
gen 4111
intro 4112
= 112 193
imp 4114 89
all 4115
spec 236 17 4021
= 231 238
imp 4118 89
all 4119
imp 4120 89
= 239 5
imp 4122 89
all 4123
imp 4124 89
imp 4125 235
imp 4121 4126
spec 4034 238 4035
spec 4127 17 4128
spec 102 51 4021
mp 4121 4129 4130
mp 3636 4131 4021
mp 565 4117 4132
imp 2433 924
all 4134
all 4135
imp 4136 3602
imp 4137 89
imp 4138 89
imp 254 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
+ 762 633
= 231 4148
imp 4149 89
all 4150
imp 4151 89
+ 591 373
= 231 4153
imp 4152 4154
+ 4148 1
= 4156 51
imp 4157 89
all 4158
imp 4159 89
imp 4160 191
imp 4161 89
imp 4155 4162
imp 4163 89
= 7 633
imp 4165 89
all 4166
imp 4167 89
imp 4168 1571
= 634 5
imp 4170 89
all 4171
imp 4172 89
= 1688 127
imp 1724 1654
imp 4175 89
imp 4176 89
imp 1368 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4173 4194
imp 4195 89
imp 4169 4196
imp 4197 89
imp 4198 89
imp 4164 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 2890
imp 4205 89
imp 4206 89
imp 4147 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 169 635
imp 4216 89
all 4217
imp 4218 89
* 5 795
s 4220
+ 4221 1
= 4222 280
imp 4223 89
all 4224
imp 4225 89
+ 285 4220
= 127 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 273 4234
imp 4219 4235
all 4236
all 4237
s 373
* 4239 5
s 4240
= 1012 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 274
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4238 4255
imp 4256 89
imp 4257 89
imp 254 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 231 274
imp 4267 89
all 4268
imp 4269 89
= 231 584
imp 4271 89
all 4272
imp 4273 89
* 5 1004
s 4275
+ 4276 1
= 4277 280
imp 4278 89
all 4279
imp 4280 89
+ 285 4275
= 127 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 273 4289
imp 865 4290
all 4291
all 4292
= 3330 874
imp 4294 89
all 4295
imp 4296 89
+ 879 584
= 17 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
imp 4305 89
imp 4293 4306
imp 4307 89
imp 4308 89
imp 254 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
= 169 1013
imp 4318 89
all 4319
imp 4320 89
imp 4321 924
all 4322
all 4323
s 861
* 4325 5
s 4326
= 634 4327
imp 4328 89
all 4329
imp 4330 89
* 1 4327
+ 4332 127
= 17 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4331 4338
imp 4339 89
imp 4340 89
imp 4324 4341
imp 4342 89
imp 4343 89
imp 254 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
+ 795 635
= 231 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 4149
+ 4353 1
= 4359 51
imp 4360 89
all 4361
imp 4362 89
imp 4363 191
imp 4364 89
imp 4358 4365
imp 4366 89
= 7 635
imp 4368 89
all 4369
imp 4370 89
imp 4371 1571
+ 1013 112
= 4373 127
= 634 1770
imp 4375 89
all 4376
imp 4377 89
+ 1775 127
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
imp 1767 4387
imp 4388 89
imp 4389 89
imp 254 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 1654
imp 4399 89
imp 4400 89
imp 1368 4401
imp 4402 89
imp 4403 89
imp 4374 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4062 4418
imp 4419 89
imp 4372 4420
imp 4421 89
imp 4422 89
imp 4367 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 2310
imp 4429 89
imp 4430 89
imp 4352 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 4173
imp 4317 4440
imp 319 4441
imp 4274 4442
= 231 591
imp 4444 89
all 4445
imp 4446 89
* 5 1145
s 4448
+ 4449 1
= 4450 280
imp 4451 89
all 4452
imp 4453 89
+ 285 4448
= 127 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 273 4462
imp 2433 4463
all 4464
all 4465
imp 4466 3602
imp 4467 89
imp 4468 89
imp 254 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
+ 1004 861
= 231 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 4354
+ 4478 1
= 4484 51
imp 4485 89
all 4486
imp 4487 89
imp 4488 191
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 3548
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 2310
imp 4498 89
imp 4499 89
imp 3459 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 186
imp 4477 4509
imp 565 4510
imp 4447 4511
all 4512
= 231 762
imp 4514 89
all 4515
imp 4516 89
* 5 1266
s 4518
+ 4519 1
= 4520 280
imp 4521 89
all 4522
imp 4523 89
+ 285 4518
= 127 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 273 4532
imp 2433 4533
all 4534
all 4535
imp 4536 3602
imp 4537 89
imp 4538 89
imp 254 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 1145 861
= 231 4548
imp 4549 89
all 4550
imp 4551 89
+ 1004 635
= 231 4553
imp 4552 4554
+ 4548 1
= 4556 51
imp 4557 89
all 4558
imp 4559 89
imp 4560 191
imp 4561 89
imp 4555 4562
imp 4563 89
imp 4564 3548
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 2310
imp 4570 89
imp 4571 89
imp 3459 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 186
imp 4547 4581
imp 565 4582
imp 4517 4583
all 4584
all 4585
spec 3631 127 4021
spec 4586 1 4587
spec 4513 17 4588
spec 4443 5 4589
mp 4270 4590 4021
= 239 6
imp 4592 89
all 4593
imp 4594 89
imp 4595 235
spec 342 51 4021
spec 4596 1 4597
subst 4125 112 193 4021 4021
mp 4595 4598 4599
mp 235 4591 4600
imp 583 4290
all 4602
all 4603
s 3037
= 3330 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 584
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4604 4619
imp 4620 89
imp 4621 89
imp 254 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
subst 4630 112 193 4021 4021
mp 4266 4601 4631
+ 795 127
= 231 4633
imp 4634 89
all 4635
imp 4636 89
= 231 2253
imp 4637 4638
+ 4633 1
= 4640 51
imp 4641 89
all 4642
imp 4643 89
imp 4644 191
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 2722
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 2528
imp 4654 89
imp 4655 89
imp 1547 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
subst 4664 112 193 4021 4021
mp 4215 4632 4665
mp 1841 4021 4666
intro 4667
gen 4668
mp 4116 4133 4669
intro 4670
dne 4671
intro 4672
intro 4673
intro 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
mp 3644 4113 4680
intro 4681
imp 1079 4235
all 4683
all 4684
imp 4685 1098
imp 4686 89
imp 4687 89
imp 254 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 755 4290
all 4699
all 4700
imp 4701 849
imp 4702 89
imp 4703 89
imp 254 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
spec 907 112 4021
spec 4715 17 4716
+ 795 762
= 231 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 2735
+ 4718 1
= 4724 51
imp 4725 89
all 4726
imp 4727 89
imp 4728 191
imp 4729 89
imp 4723 4730
imp 4731 89
imp 4732 3926
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 2310
imp 4738 89
imp 4739 89
imp 1930 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
+ 1004 274
= 231 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 4634
+ 4751 1
= 4757 51
imp 4758 89
all 4759
imp 4760 89
imp 4761 191
imp 4762 89
imp 4756 4763
imp 4764 89
imp 4765 2303
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 2310
imp 4771 89
imp 4772 89
imp 2226 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
spec 2325 127 4021
spec 4784 112 4785
* 584 17
s 4787
+ 4788 1
= 4789 112
imp 4790 89
all 4791
imp 4792 89
= 634 4788
imp 4794 89
all 4795
imp 4796 89
* 591 112
s 4798
= 1012 4799
imp 4800 89
all 4801
imp 4802 89
+ 4799 1
= 4804 5
imp 4805 89
all 4806
imp 4807 89
imp 4808 4062
imp 4803 4809
= 3330 17
imp 4811 89
all 4812
imp 4813 89
imp 108 3485
imp 4814 4815
all 4816
* 274 5
s 4818
spec 125 373 4021
spec 4817 4819 4820
spec 4810 17 4821
= 373 4819
spec 4071 4819 4072
= 633 193
= 127 1
= 1 4787
* 584 1
* 1 584
= 4828 4829
spec 66 274 4021
spec 4830 5 4831
refl 4818
law 4833
subst 4827 4818 275 4832 4834
imp 3428 4290
all 4836
all 4837
= 3330 3434
imp 4839 89
all 4840
imp 4841 89
+ 3439 584
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
imp 4838 4851
imp 4852 89
imp 4853 89
imp 254 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 1044 4290
all 4863
all 4864
imp 4865 1064
imp 4866 89
imp 4867 89
imp 254 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 1008 4463
all 4877
all 4878
imp 4879 1029
imp 4880 89
imp 4881 89
imp 254 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
= 169 1621
imp 4891 89
all 4892
imp 4893 89
imp 4894 4463
all 4895
all 4896
s 1013
* 4898 5
s 4899
= 737 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 112
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 89
imp 4897 4914
imp 4915 89
imp 4916 89
imp 254 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
* 17 584
= 1 4926
imp 4925 4927
imp 4890 4928
imp 1149 4533
all 4930
all 4931
imp 4932 1919
imp 4933 89
imp 4934 89
imp 254 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 2027 4533
all 4944
all 4945
= 737 2033
imp 4947 89
all 4948
imp 4949 89
+ 2038 112
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 89
imp 4946 4959
imp 4960 89
imp 4961 89
imp 254 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
= 1 830
imp 4970 4971
imp 4943 4972
all 4973
* 5 1229
s 4975
+ 4976 1
= 4977 280
imp 4978 89
all 4979
imp 4980 89
+ 285 4975
= 127 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4981 4987
imp 4988 89
imp 273 4989
imp 1482 4990
all 4991
all 4992
imp 4993 1536
imp 4994 89
imp 4995 89
imp 254 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 2433 4990
all 5005
all 5006
imp 5007 2452
imp 5008 89
imp 5009 89
imp 254 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
= 1 2371
imp 5018 5019
imp 5004 5020
all 5021
all 5022
spec 2470 274 4021
spec 5023 127 5024
spec 4974 5 5025
spec 4929 112 5026
mp 4876 5027 4021
mp 4862 5028 4021
subst 4826 275 4818 4835 5029
refl 373
law 5031
subst 4825 112 4818 5030 5032
mp 4823 4824 5033
mp 4797 4822 5034
* 2227 5
+ 5036 1
= 5037 112
imp 5038 89
all 5039
imp 5040 89
= 4789 5036
imp 5042 89
all 5043
imp 5044 89
* 2739 17
= 4804 5046
imp 5047 89
all 5048
imp 5049 89
+ 5046 1
= 5051 5
imp 5052 89
all 5053
imp 5054 89
imp 5055 4808
imp 5050 5056
* 762 127
s 5058
+ 5059 1
= 5060 17
imp 5061 89
all 5062
imp 5063 89
= 5060 5
imp 5065 89
all 5066
imp 5067 89
imp 108 5068
imp 5064 5069
all 5070
* 1796 1
spec 125 4819 4021
spec 5071 5072 5073
spec 5057 17 5074
= 3330 2227
imp 5076 89
all 5077
imp 5078 89
= 1207 2739
imp 5080 89
all 5081
imp 5082 89
* 2739 5
= 4804 5084
imp 5085 89
all 5086
imp 5087 89
imp 121 5088
imp 565 5089
imp 5083 5090
+ 1013 1
= 5092 2734
imp 5093 89
all 5094
imp 5095 89
* 762 17
s 5097
+ 5098 1
* 2734 5
= 5099 5100
imp 5101 89
all 5102
imp 5103 89
imp 108 5104
imp 319 5105
imp 5096 5106
all 5107
+ 1153 1
= 5109 112
imp 5110 89
all 5111
imp 5112 89
* 795 17
s 5114
+ 5115 1
= 5116 148
imp 5117 89
all 5118
imp 5119 89
imp 108 5120
imp 319 5121
imp 5113 5122
all 5123
all 5124
spec 2483 274 4021
spec 5125 1796 5126
spec 5108 5 5127
spec 5091 1 5128
+ 0 584
s 5130
+ 5131 1
= 5132 2227
imp 5133 89
all 5134
imp 5135 89
= 3330 5131
imp 5137 89
all 5138
imp 5139 89
+ 0 591
s 5141
= 1207 5142
imp 5143 89
all 5144
imp 5145 89
+ 5142 1
= 5147 5
imp 5148 89
all 5149
imp 5150 89
= 1207 5
imp 5152 89
all 5153
imp 5154 89
imp 5151 5155
imp 5146 5156
= 5092 17
imp 5158 89
all 5159
imp 5160 89
= 5092 5
imp 5162 89
all 5163
imp 5164 89
imp 108 5165
imp 5161 5166
all 5167
+ 0 274
s 5169
spec 125 635 4021
spec 5168 5170 5171
spec 5157 1796 5172
= 635 5170
= 861 1
imp 5175 5155
spec 110 635 4021
spec 5176 5170 5177
+ 51 274
= 1 5131
= 5131 1
+ 1 584
= 1214 5182
spec 15 274 4021
spec 5183 51 5184
= 1 3060
= 3060 1
s 2953
+ 584 0
s 5189
= 5190 193
add0 274
law 5192
refl 5188
law 5194
subst 5191 2953 274 5193 5195
addS 274 0
law 5197
subst 5187 5188 635 5196 5198
refl 3209
law 5200
subst 5186 3209 635 5199 5201
= 5131 193
spec 3 274 4021
refl 5170
law 5205
subst 5203 5169 274 5204 5206
subst 5181 635 3209 5202 5207
subst 5181 3209 5179 5185 5208
subst 5180 5170 5179 5209 5206
subst 5175 3209 5179 5185 5202
subst 5175 5179 5170 5210 5211
mp 5174 5178 5212
mp 5140 5173 5213
+ 274 584
+ 5215 1
= 5216 2227
imp 5217 89
all 5218
imp 5219 89
= 5132 5215
imp 5221 89
all 5222
imp 5223 89
+ 584 591
= 5147 5225
imp 5226 89
all 5227
imp 5228 89
+ 5225 1
= 5230 5
imp 5231 89
all 5232
imp 5233 89
imp 5234 5151
imp 5229 5235
+ 0 762
s 5237
+ 5238 1
= 5239 17
imp 5240 89
all 5241
imp 5242 89
= 5239 5
imp 5244 89
all 5245
imp 5246 89
imp 108 5247
imp 5243 5248
all 5249
+ 127 274
spec 125 5170 4021
spec 5250 5251 5252
spec 5236 1796 5253
= 1214 584
imp 5255 89
all 5256
imp 5257 89
+ 584 5
= 5147 5259
imp 5260 89
all 5261
imp 5262 89
imp 2760 5263
imp 4274 5264
+ 0 17
s 5266
+ 5267 1
+ 591 5
= 5268 5269
imp 5270 89
all 5271
imp 5272 89
imp 108 5273
imp 4447 5274
all 5275
= 5268 135
imp 5277 89
all 5278
imp 5279 89
imp 108 5280
imp 565 5281
all 5282
all 5283
spec 2495 0 4021
spec 5284 127 5285
spec 5276 274 5286
spec 5265 274 5287
mp 4270 5288 4021
spec 92 274 4021
mp 5258 5289 5290
mp 5224 5254 5291
= 5251 1796
= 5215 1
imp 5294 5234
spec 110 5251 4021
spec 5295 1796 5296
= 1 2227
spec 5183 127 5184
refl 1796
law 5300
subst 5298 1796 5251 5299 5301
mp 5293 5297 5302
mp 5220 5292 5303
mp 5136 5214 5304
mp 5079 5129 5305
= 737 1015
imp 5307 89
all 5308
imp 5309 89
+ 1020 112
= 17 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
imp 5318 89
imp 4879 5319
imp 5320 89
imp 5321 89
imp 254 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 235
imp 755 4533
all 5332
all 5333
imp 5334 849
imp 5335 89
imp 5336 89
imp 254 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 235
all 5346
spec 2500 274 4021
mp 4274 5348 4021
spec 5347 127 5349
spec 5331 5 5350
mp 4876 5351 4021
mp 319 5306 5352
+ 1004 795
= 231 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 4719
+ 5354 1
= 5360 51
imp 5361 89
all 5362
imp 5363 89
imp 5364 191
imp 5365 89
imp 5359 5366
imp 5367 89
= 7 795
imp 5369 89
all 5370
imp 5371 89
imp 5372 1571
+ 795 1
= 5374 5
imp 5375 89
all 5376
imp 5377 89
+ 1266 112
= 5379 127
v n17
= 169 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 924
all 5386
all 5387
s 1221
* 5389 5
s 5390
= 634 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 127
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 5404 89
imp 5388 5405
imp 5406 89
imp 5407 89
imp 254 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 1654
imp 5417 89
imp 5418 89
imp 1368 5419
imp 5420 89
imp 5421 89
imp 5380 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5378 5436
imp 5437 89
imp 5373 5438
imp 5439 89
imp 5440 89
imp 5368 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 2310
imp 5447 89
imp 5448 89
imp 1648 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 121
imp 4890 5458
+ 1145 1004
= 231 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 5355
+ 5460 1
= 5466 51
imp 5467 89
all 5468
imp 5469 89
imp 5470 191
imp 5471 89
imp 5465 5472
imp 5473 89
= 7 1004
imp 5475 89
all 5476
imp 5477 89
imp 5478 1571
+ 1004 1
= 5480 5
imp 5481 89
all 5482
imp 5483 89
+ 1229 112
= 5485 127
v n18
= 169 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 924
all 5492
all 5493
s 3867
* 5495 5
s 5496
= 634 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 127
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 5494 5511
imp 5512 89
imp 5513 89
imp 254 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 1654
imp 5523 89
imp 5524 89
imp 1368 5525
imp 5526 89
imp 5527 89
imp 5486 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5484 5542
imp 5543 89
imp 5479 5544
imp 5545 89
imp 5546 89
imp 5474 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 2310
imp 5553 89
imp 5554 89
imp 2278 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 108
imp 4943 5564
all 5565
+ 1266 584
= 231 5567
imp 5568 89
all 5569
imp 5570 89
+ 1145 274
= 231 5572
imp 5571 5573
+ 5567 1
= 5575 51
imp 5576 89
all 5577
imp 5578 89
imp 5579 191
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 2883
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 2310
imp 5589 89
imp 5590 89
imp 1075 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 108
imp 5004 5600
all 5601
all 5602
spec 3588 274 4021
spec 5603 127 5604
spec 5566 5 5605
spec 5459 1 5606
mp 4876 5607 4021
mp 4748 5608 4021
mp 108 5353 5609
mp 5045 5075 5610
= 5072 17
= 5036 1
imp 5613 5055
spec 110 5072 4021
spec 5614 17 5615
= 1 112
+ 795 1013
= 231 5618
imp 5619 89
all 5620
imp 5621 89
+ 762 1048
= 231 5623
imp 5622 5624
+ 5618 1
= 5626 51
imp 5627 89
all 5628
imp 5629 89
imp 5630 191
imp 5631 89
imp 5625 5632
imp 5633 89
= 7 1013
imp 5635 89
all 5636
imp 5637 89
imp 5638 1571
+ 1586 112
= 5640 127
= 169 5495
imp 5642 89
all 5643
imp 5644 89
imp 5645 924
all 5646
all 5647
s 3488
* 5649 5
s 5650
= 634 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 127
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 89
imp 5648 5665
imp 5666 89
imp 5667 89
imp 254 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 1654
imp 5677 89
imp 5678 89
imp 1368 5679
imp 5680 89
imp 5681 89
imp 5641 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5165 5696
imp 5697 89
imp 5639 5698
imp 5699 89
imp 5700 89
imp 5634 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 2528
imp 5707 89
imp 5708 89
imp 2058 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
+ 1004 1153
= 231 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 5619
+ 5718 1
= 5724 51
imp 5725 89
all 5726
imp 5727 89
imp 5728 191
imp 5729 89
imp 5723 5730
imp 5731 89
= 7 1153
imp 5733 89
all 5734
imp 5735 89
imp 5736 1571
= 5109 5
imp 5738 89
all 5739
imp 5740 89
+ 1267 112
= 5742 127
s 5381
= 169 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 924
all 5749
all 5750
s 5389
* 5752 5
s 5753
= 634 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 127
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5751 5768
imp 5769 89
imp 5770 89
imp 254 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 1654
imp 5780 89
imp 5781 89
imp 1368 5782
imp 5783 89
imp 5784 89
imp 5743 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5741 5799
imp 5800 89
imp 5737 5801
imp 5802 89
imp 5803 89
imp 5732 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
= 274 59
imp 5810 89
imp 5809 5811
imp 5812 89
imp 5813 89
imp 1724 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
* 2227 1
= 112 5823
imp 5457 5824
imp 5822 5825
+ 1145 1621
= 231 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 5719
+ 5827 1
= 5833 51
imp 5834 89
all 5835
imp 5836 89
imp 5837 191
imp 5838 89
imp 5832 5839
imp 5840 89
= 7 1621
imp 5842 89
all 5843
imp 5844 89
imp 5845 1571
+ 1621 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
+ 1230 112
= 5852 127
s 5487
= 169 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 924
all 5859
all 5860
s 5495
* 5862 5
s 5863
= 634 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 127
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 89
imp 5861 5878
imp 5879 89
imp 5880 89
imp 254 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 1654
imp 5890 89
imp 5891 89
imp 1368 5892
imp 5893 89
imp 5894 89
imp 5853 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5851 5909
imp 5910 89
imp 5846 5911
imp 5912 89
imp 5913 89
imp 5841 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 2890
imp 5920 89
imp 5921 89
imp 4398 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
* 2739 1
= 5 5931
imp 5563 5932
imp 5930 5933
all 5934
+ 1266 861
= 231 5936
imp 5937 89
all 5938
imp 5939 89
+ 1145 635
= 231 5941
imp 5940 5942
+ 5936 1
= 5944 51
imp 5945 89
all 5946
imp 5947 89
imp 5948 191
imp 5949 89
imp 5943 5950
imp 5951 89
imp 5952 3548
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 2890
imp 5958 89
imp 5959 89
imp 3459 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
+ 762 17
* 5969 1
= 5 5970
imp 5599 5971
imp 5968 5972
all 5973
all 5974
spec 3582 274 4021
spec 5975 127 5976
spec 5935 17 5977
spec 5826 1 5978
mp 5717 5979 4021
mp 4748 5980 4021
refl 17
law 5982
subst 5617 17 5072 5981 5983
mp 5612 5616 5984
mp 5041 5611 5985
mp 4793 5035 5986
mp 1875 4021 5987
intro 5988
gen 5989
mp 4750 4786 5990
intro 5991
dne 5992
mp 1841 4021 5993
intro 5994
gen 5995
mp 4698 4717 5996
intro 5997
dne 5998
intro 5999
intro 6000
intro 6001
intro 6002
gen 6003
gen 6004
gen 6005
gen 6006
mp 3632 4682 6007
intro 6008
imp 3624 108
imp 3613 6010
all 6011
all 6012
imp 3587 6013
all 6014
imp 258 845
all 6016
all 6017
imp 6018 1381
imp 6019 89
imp 6020 89
imp 254 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
= 231 5189
imp 6030 89
all 6031
imp 6032 89
imp 6033 2954
+ 5189 1
= 6035 51
imp 6036 89
all 6037
imp 6038 89
imp 6039 191
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 2995
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 2310
imp 6049 89
imp 6050 89
imp 1392 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 108
imp 6029 6060
all 6061
all 6062
ind 3587
= 17 1
imp 6065 121
spec 110 5 4021
spec 6066 1 6067
= 1 5
+ 591 0
= 231 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 6030
+ 6070 1
= 6076 51
imp 6077 89
all 6078
imp 6079 89
imp 6080 191
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 2995
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 2310
imp 6090 89
imp 6091 89
imp 1392 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 1452
spec 3013 17 4021
spec 6101 1 6102
mp 6059 6103 4021
refl 1
law 6105
subst 6069 1 51 6104 6106
imp 258 2386
all 6108
all 6109
imp 6110 1440
imp 6111 89
imp 6112 89
imp 254 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 1452
spec 2358 17 4021
spec 6122 5 6123
mp 6029 6124 4021
subst 6065 51 1 6107 6125
mp 104 6068 6126
intro 6127
intro 6128
gen 6129
gen 6130
mp 6063 6064 6131
+ 4787 1
= 6133 112
imp 6134 89
all 6135
imp 6136 89
= 128 4787
imp 6138 89
all 6139
imp 6140 89
= 2248 4798
imp 6142 89
all 6143
imp 6144 89
+ 4798 1
= 6146 5
imp 6147 89
all 6148
imp 6149 89
imp 6150 2252
imp 6145 6151
= 1214 17
imp 6153 89
all 6154
imp 6155 89
imp 108 2857
imp 6156 6157
all 6158
spec 125 112 4021
spec 6159 4818 6160
spec 6152 17 6161
= 112 4818
imp 4826 2252
spec 110 112 4021
spec 6164 4818 6165
mp 6163 6166 5030
mp 6141 6162 6167
= 6133 5036
imp 6169 89
all 6170
imp 6171 89
= 6146 5046
imp 6173 89
all 6174
imp 6175 89
imp 5055 6150
imp 6176 6177
+ 5058 1
= 6179 17
imp 6180 89
all 6181
imp 6182 89
= 6179 5
imp 6184 89
all 6185
imp 6186 89
imp 108 6187
imp 6183 6188
all 6189
spec 125 4818 4021
spec 6190 5072 6191
spec 6178 17 6192
= 1214 2227
imp 6194 89
all 6195
imp 6196 89
= 2756 2739
imp 6198 89
all 6199
imp 6200 89
= 6146 5084
imp 6202 89
all 6203
imp 6204 89
imp 121 6205
imp 6201 6206
= 3860 2734
imp 6208 89
all 6209
imp 6210 89
+ 5097 1
= 6212 5100
imp 6213 89
all 6214
imp 6215 89
imp 108 6216
imp 6211 6217
all 6218
= 5374 112
imp 6220 89
all 6221
imp 6222 89
+ 5114 1
= 6224 148
imp 6225 89
all 6226
imp 6227 89
imp 108 6228
imp 6223 6229
all 6230
all 6231
spec 157 274 4021
spec 6232 1796 6233
spec 6219 5 6234
spec 6207 1 6235
= 1796 1796
spec 6195 127 4021
mp 6237 6238 5301
intro 6239
mp 6197 6236 6240
spec 5566 5 4021
spec 5459 1 6242
mp 4876 6243 4021
mp 4748 6244 4021
mp 108 6241 6245
mp 6172 6193 6246
mp 5041 6247 5985
mp 6137 6168 6248
mp 132 4021 6249
intro 6250
gen 6251
mp 4750 4786 6252
intro 6253
dne 6254
mp 117 4021 6255
intro 6256
gen 6257
mp 4698 4717 6258
intro 6259
dne 6260
intro 6261
intro 6262
gen 6263
gen 6264
intro 6265
gen 6266
mp 6015 6132 6267
gen 6268
mp 3589 6009 6269
intro 6270
= 2157 0
imp 6272 89
= 1002 193
imp 6274 89
all 6275
spec 198 2157 4021
mp 6273 6277 4021
* 1002 5
= 17 6279
= 112 1
+ 1 51
* 6282 5
* 1796 17
= 1 6284
* 1 17
+ 5 51
* 6287 17
= 6286 6288
= 1 1796
refl 1002
law 6291
subst 6290 1002 193 4021 6292
* 6 17
= 6294 1
+ 64 5
= 1 6288
= 6288 1
* 231 5
+ 51 5
* 6300 17
= 6301 1
+ 5 64
= 25 42
spec 15 5 4021
spec 6304 64 6305
+ 240 64
* 51 17
* 5 17
+ 6308 6309
+ 1 6309
= 6310 6311
spec 56 5 4021
refl 6307
law 6314
subst 6312 240 5 6313 6315
* 6300 1
+ 55 59
= 6317 6318
all 6319
spec 80 51 4021
spec 6320 1 6321
spec 6319 5 6322
subst 6302 6307 6303 6316 6323
subst 6302 6303 6296 6306 6324
= 6288 6286
spec 15 1 4021
spec 14 51 6327
refl 6283
law 6329
subst 6326 6282 231 6328 6330
subst 6298 6299 6296 6325 6331
subst 6297 6283 6296 6332 6330
= 6294 6286
= 6 1
= 1 6287
= 6287 1
+ 1 0
s 6338
+ 5 0
s 6340
= 6341 193
add0 1
law 6343
refl 6339
law 6345
subst 6342 6338 1 6344 6346
addS 1 0
law 6348
subst 6337 6339 193 6347 6349
refl 6282
law 6351
subst 6336 6282 193 6350 6352
subst 6335 6282 231 6328 6353
* 193 5
refl 6355
law 6356
subst 6334 193 231 6354 6357
subst 6295 6299 6296 6325 6358
subst 6295 6296 6283 6333 6359
subst 6289 193 1002 6293 6360
refl 6279
law 6362
subst 6285 6279 6283 6361 6363
= 737 584
imp 6365 89
all 6366
imp 6367 89
imp 6368 191
= 1214 112
imp 6370 89
all 6371
imp 6372 89
= 1219 584
imp 1180 2505
imp 6375 89
imp 6376 89
imp 6374 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6373 6391
imp 6392 89
imp 6369 6393
imp 6394 89
imp 6395 2890
imp 6396 89
imp 6397 89
imp 1204 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 169 3072
imp 6407 89
all 6408
imp 6409 89
imp 6410 924
all 6411
all 6412
s 3220
* 6414 5
s 6415
= 634 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 127
= 17 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
imp 6429 89
imp 6413 6430
imp 6431 89
imp 6432 89
imp 254 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
s 3049
+ 6442 1
= 6443 3060
imp 6444 89
all 6445
imp 6446 89
imp 6447 191
+ 3060 1
= 6449 3049
imp 6450 89
all 6451
imp 6452 89
+ 3109 112
= 6454 3060
= 1012 3112
imp 6456 89
all 6457
imp 6458 89
+ 3117 274
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6467 89
imp 3108 6468
imp 6469 89
imp 6470 89
imp 254 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
= 634 3233
imp 6480 89
all 6481
imp 6482 89
+ 3238 127
= 17 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6491 89
imp 3230 6492
imp 6493 89
imp 6494 89
imp 254 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 1728
imp 6504 89
imp 6505 89
imp 6479 6506
imp 6507 89
imp 6508 89
imp 6455 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6453 6523
imp 6524 89
imp 6448 6525
imp 6526 89
imp 6527 2528
imp 6528 89
imp 6529 89
imp 6441 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
= 3048 3062
imp 6539 89
all 6540
imp 6541 89
imp 6542 191
+ 3062 1
= 6544 3046
imp 6545 89
all 6546
imp 6547 89
+ 3072 112
= 6549 3062
+ 1221 51
= 169 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 924
all 6556
all 6557
s 3259
* 6559 5
s 6560
= 634 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 127
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
imp 6574 89
imp 6558 6575
imp 6576 89
imp 6577 89
imp 254 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 1728
imp 6587 89
imp 6588 89
imp 3100 6589
imp 6590 89
imp 6591 89
imp 6550 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6548 6606
imp 6607 89
imp 6543 6608
imp 6609 89
imp 6610 5811
imp 6611 89
imp 6612 89
imp 3137 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
= 634 591
imp 6622 89
all 6623
imp 6624 89
imp 6625 191
= 2756 127
imp 6627 89
all 6628
imp 6629 89
= 2761 591
imp 2786 1728
imp 6632 89
imp 6633 89
imp 1906 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6630 6651
imp 6652 89
imp 6626 6653
imp 6654 89
imp 6655 2310
imp 6656 89
imp 6657 89
imp 1930 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
* 6287 1
= 112 6667
imp 6666 6668
imp 6621 6669
= 634 3075
imp 6671 89
all 6672
imp 6673 89
+ 3080 127
= 17 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 6682 89
imp 3071 6683
imp 6684 89
imp 6685 89
imp 254 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
s 3209
+ 6695 1
= 6696 3220
imp 6697 89
all 6698
imp 6699 89
imp 6700 191
+ 3220 1
= 6702 3209
imp 6703 89
all 6704
imp 6705 89
+ 3101 112
= 6707 3220
= 1012 3269
imp 6709 89
all 6710
imp 6711 89
+ 3274 274
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6712 6718
imp 6719 89
imp 6720 89
imp 3266 6721
imp 6722 89
imp 6723 89
imp 254 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
+ 3867 51
= 169 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 924
all 6738
all 6739
s 3223
* 6741 5
s 6742
= 634 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 127
= 17 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
imp 6756 89
imp 6740 6757
imp 6758 89
imp 6759 89
imp 254 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 1728
imp 6769 89
imp 6770 89
imp 6732 6771
imp 6772 89
imp 6773 89
imp 6708 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6706 6788
imp 6789 89
imp 6701 6790
imp 6791 89
imp 6792 2890
imp 6793 89
imp 6794 89
imp 6694 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
= 1012 762
imp 6804 89
all 6805
imp 6806 89
imp 6807 191
= 3860 274
imp 6809 89
all 6810
imp 6811 89
= 3865 762
imp 3901 1728
imp 6814 89
imp 6815 89
imp 1613 6816
imp 6817 89
imp 6818 89
imp 6813 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6812 6833
imp 6834 89
imp 6808 6835
imp 6836 89
imp 6837 2310
imp 6838 89
imp 6839 89
imp 1648 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
* 3163 1
= 5 6849
imp 6848 6850
imp 6803 6851
all 6852
spec 3403 1 4021
spec 3402 112 6854
spec 6853 17 6855
spec 6670 5 6856
= 737 3062
imp 6858 89
all 6859
imp 6860 89
imp 6861 191
= 6544 112
imp 6863 89
all 6864
imp 6865 89
= 6549 584
imp 1180 6589
imp 6868 89
imp 6869 89
imp 6867 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6866 6884
imp 6885 89
imp 6862 6886
imp 6887 89
imp 6888 5811
imp 6889 89
imp 6890 89
imp 3137 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
subst 6336 6282 231 6328 6352
subst 6335 231 6282 6900 6354
subst 6336 193 1002 6293 6901
s 2734
+ 6903 1
= 6904 112
imp 6905 89
all 6906
imp 6907 89
imp 6908 191
= 113 2734
imp 6910 89
all 6911
imp 6912 89
= 1881 5460
+ 3867 1221
= 169 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 924
all 6920
all 6921
+ 1258 1229
s 6923
* 6924 5
s 6925
= 1012 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 274
= 17 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6939 89
imp 6922 6940
imp 6941 89
imp 6942 89
imp 254 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 1958
imp 6952 89
imp 6953 89
imp 6914 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6913 6968
imp 6969 89
imp 6909 6970
imp 6971 89
imp 6972 5811
imp 6973 89
imp 6974 89
imp 1547 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
+ 274 633
= 231 6984
imp 6985 89
all 6986
imp 6987 89
+ 51 1002
+ 127 373
= 6989 6990
imp 6988 6991
+ 6984 1
= 6993 51
imp 6994 89
all 6995
imp 6996 89
= 1002 0
imp 6997 6998
imp 6999 89
imp 6992 7000
imp 7001 89
imp 4894 924
all 7003
all 7004
= 634 4900
imp 7006 89
all 7007
imp 7008 89
+ 4905 127
= 17 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7009 7015
imp 7016 89
imp 7017 89
imp 7005 7018
imp 7019 89
imp 7020 89
imp 254 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 5624 89
all 7030
imp 7031 89
imp 7032 3461
+ 5623 1
= 7034 51
imp 7035 89
all 7036
imp 7037 89
imp 7038 191
imp 7039 89
imp 7033 7040
imp 7041 89
= 7 1048
imp 7043 89
all 7044
imp 7045 89
imp 7046 1571
+ 1621 112
= 7048 127
= 169 5389
imp 7050 89
all 7051
imp 7052 89
imp 7053 924
all 7054
all 7055
s 1230
* 7057 5
s 7058
= 634 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 127
= 17 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 89
imp 7056 7073
imp 7074 89
imp 7075 89
imp 254 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 1654
imp 7085 89
imp 7086 89
imp 1368 7087
imp 7088 89
imp 7089 89
imp 7049 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 5155 7104
imp 7105 89
imp 7047 7106
imp 7107 89
imp 7108 89
imp 7042 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 2528
imp 7115 89
imp 7116 89
imp 7029 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 5706 5811
imp 7126 89
imp 7127 89
imp 2058 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 3466 89
all 7137
imp 7138 89
imp 7139 6985
+ 3465 1
= 7141 51
imp 7142 89
all 7143
imp 7144 89
imp 7145 191
imp 7146 89
imp 7140 7147
imp 7148 89
= 737 1048
imp 7150 89
all 7151
imp 7152 89
imp 7153 191
= 1207 112
imp 7155 89
all 7156
imp 7157 89
= 7048 584
imp 7084 1728
imp 7160 89
imp 7161 89
imp 1180 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7158 7179
imp 7180 89
imp 7154 7181
imp 7182 89
imp 7183 5811
imp 7184 89
imp 7185 89
imp 2058 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7149 7194
imp 7136 7195
imp 5809 2890
imp 7197 89
imp 7198 89
imp 1724 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
= 737 1013
imp 7208 89
all 7209
imp 7210 89
imp 7211 191
= 5092 112
imp 7213 89
all 7214
imp 7215 89
= 5640 584
imp 5676 1728
imp 7218 89
imp 7219 89
imp 1180 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7216 7237
imp 7238 89
imp 7212 7239
imp 7240 89
imp 7241 2890
imp 7242 89
imp 7243 89
imp 1724 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 3476 7252
imp 7207 7253
all 7254
+ 1145 584
= 231 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 4752
+ 7256 1
= 7262 51
imp 7263 89
all 7264
imp 7265 89
imp 7266 191
imp 7267 89
imp 7261 7268
imp 7269 89
imp 7270 2883
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 2890
imp 7276 89
imp 7277 89
imp 1075 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 4638 89
all 7287
imp 7288 89
+ 591 17
= 231 7290
imp 7289 7291
+ 2253 1
= 7293 51
imp 7294 89
all 7295
imp 7296 89
imp 7297 191
imp 7298 89
imp 7292 7299
imp 7300 89
imp 7301 2946
imp 7286 7302
all 7303
all 7304
spec 2951 127 4021
spec 7305 373 7306
spec 7255 17 7307
spec 7196 1002 7308
mp 7125 7309 4021
imp 6985 7149
= 8 3465
= 25 3460
imp 7313 89
all 7314
imp 7315 89
imp 7316 7312
= 3468 17
imp 7318 89
all 7319
imp 7320 89
imp 7321 191
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7312 7325
all 7326
spec 3407 6990 4021
spec 7327 51 7328
spec 7311 1002 7329
+ 51 1796
= 7331 1
+ 112 127
+ 51 7333
= 1 6984
= 6984 1
+ 127 4074
+ 51 127
+ 274 7338
= 7339 1
= 7331 231
+ 1 274
= 2248 7342
spec 15 127 4021
spec 7343 112 7344
refl 6989
law 7346
subst 7341 1002 7333 7345 7347
+ 274 231
+ 51 2248
= 7349 7350
+ 584 8
+ 5 1214
= 7352 7353
all 7354
spec 34 127 4021
spec 7355 51 7356
spec 7351 112 7357
subst 7340 6989 7334 7348 7358
= 6984 2248
refl 6990
law 7361
subst 7360 373 4074 4097 7362
subst 7336 7337 7334 7359 7363
subst 7335 6990 7334 7364 7362
subst 7332 7334 6990 7365 7348
mp 6991 7330 7366
mp 7002 7310 7367
subst 6983 373 3049 4098 7368
subst 6899 1002 6282 6902 7369
mp 6538 6857 7370
imp 2816 2890
imp 7372 89
imp 7373 89
imp 1204 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 4737 2528
imp 7383 89
imp 7384 89
imp 1930 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
= 737 591
imp 7394 89
all 7395
imp 7396 89
imp 7397 191
= 2756 112
imp 7399 89
all 7400
imp 7401 89
= 2761 584
imp 1180 6634
imp 7404 89
imp 7405 89
imp 7403 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7402 7420
imp 7421 89
imp 7398 7422
imp 7423 89
imp 7424 2528
imp 7425 89
imp 7426 89
imp 1930 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 2242 7435
imp 7393 7436
imp 5446 2890
imp 7438 89
imp 7439 89
imp 1648 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
= 737 762
imp 7449 89
all 7450
imp 7451 89
imp 7452 191
= 3860 112
imp 7454 89
all 7455
imp 7456 89
= 3865 584
imp 1180 6816
imp 7459 89
imp 7460 89
imp 7458 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7457 7475
imp 7476 89
imp 7453 7477
imp 7478 89
imp 7479 2890
imp 7480 89
imp 7481 89
imp 1648 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 2848 7490
imp 7448 7491
all 7492
spec 7305 112 7306
spec 7493 5 7494
spec 7437 1 7495
mp 7382 7496 4021
imp 2232 2242
= 8 2227
= 25 2739
imp 7500 89
all 7501
imp 7502 89
imp 7503 7499
= 2840 17
imp 7505 89
all 7506
imp 7507 89
imp 7508 191
imp 7509 89
imp 7504 7510
imp 7511 89
imp 7499 7512
all 7513
spec 3407 1002 4021
spec 7514 51 7515
spec 7498 1 7516
= 6300 1
subst 6290 1002 6282 6902 6292
subst 7518 6282 1002 7519 6900
mp 2153 7517 7520
mp 2650 7497 7521
mp 6406 7371 7522
subst 6281 6283 6279 6364 7523
mp 6280 4021 7524
intro 7525
gen 7526
mp 6276 6278 7527
intro 7528
dne 7529
mp 3577 4021 7530
intro 7531
= 1 6279
= 64 0
= 1 1002
refl 2157
law 7536
subst 7535 2157 0 4021 7537
spec 49 1 4021
subst 7534 0 2157 7538 7539
refl 3576
law 7541
subst 7533 3576 0 7540 7542
s 2227
+ 7544 1
= 7545 635
imp 7546 89
all 7547
imp 7548 89
imp 7549 191
= 1012 2227
imp 7551 89
all 7552
imp 7553 89
= 4373 4718
= 169 6923
imp 7556 89
all 7557
imp 7558 89
imp 7559 924
all 7560
all 7561
+ 1266 1145
s 7563
* 7564 5
s 7565
= 1012 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 274
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
imp 7579 89
imp 7562 7580
imp 7581 89
imp 7582 89
imp 254 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 4398 1728
imp 7592 89
imp 7593 89
imp 7591 7594
imp 7595 89
imp 7596 89
imp 7555 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7554 7611
imp 7612 89
imp 7550 7613
imp 7614 89
imp 7615 2890
imp 7616 89
imp 7617 89
imp 3459 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
s 1002
+ 7627 1
= 7628 373
imp 7629 89
all 7630
imp 7631 89
s 1796
+ 7633 1
= 7634 633
imp 7635 89
all 7636
imp 7637 89
s 2739
+ 7639 1
= 7640 861
imp 7641 89
all 7642
imp 7643 89
imp 7644 191
= 3330 2739
imp 7646 89
all 7647
imp 7648 89
= 3486 5354
+ 1221 1258
= 169 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 924
all 7656
all 7657
+ 1229 1266
s 7659
* 7660 5
s 7661
= 1012 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 274
= 17 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
imp 7675 89
imp 7658 7676
imp 7677 89
imp 7678 89
imp 254 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 3523 1728
imp 7688 89
imp 7689 89
imp 7687 7690
imp 7691 89
imp 7692 89
imp 7650 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7649 7707
imp 7708 89
imp 7645 7709
imp 7710 89
imp 7711 2310
imp 7712 89
imp 7713 89
imp 7029 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 191
imp 7638 7723
= 7545 17
imp 7725 89
all 7726
imp 7727 89
= 6904 127
imp 7729 89
all 7730
imp 7731 89
imp 7732 191
= 128 2734
imp 7734 89
all 7735
imp 7736 89
= 1577 5460
imp 6951 2543
imp 7739 89
imp 7740 89
imp 7738 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7737 7755
imp 7756 89
imp 7733 7757
imp 7758 89
imp 7759 2310
imp 7760 89
imp 7761 89
imp 2226 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 191
imp 7728 7771
all 7772
spec 3423 2157 4021
spec 7773 168 7774
spec 7724 5 7775
spec 314 17 4021
subst 4168 0 2157 7538 7777
mp 7632 7776 7778
= 231 6990
imp 7780 89
all 7781
imp 7782 89
+ 51 2157
+ 112 168
= 7784 7785
imp 7783 7786
+ 6990 1
= 7788 51
imp 7789 89
all 7790
imp 7791 89
imp 7792 6272
imp 7793 89
imp 7787 7794
imp 7795 89
imp 6988 7780
imp 6997 191
imp 7798 89
imp 7797 7799
imp 7800 89
= 737 861
imp 7802 89
all 7803
imp 7804 89
imp 7805 191
= 3330 112
imp 7807 89
all 7808
imp 7809 89
= 3486 584
imp 1180 7690
imp 7812 89
imp 7813 89
imp 7811 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7810 7828
imp 7829 89
imp 7806 7830
imp 7831 89
imp 7832 2528
imp 7833 89
imp 7834 89
imp 7029 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7801 7843
imp 7125 7844
imp 5706 2890
imp 7846 89
imp 7847 89
imp 2058 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7183 2890
imp 7857 89
imp 7858 89
imp 2058 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7149 7867
imp 7856 7868
all 7869
+ 1004 584
= 231 7871
imp 7872 89
all 7873
imp 7874 89
+ 795 274
= 231 7876
imp 7875 7877
+ 7871 1
= 7879 51
imp 7880 89
all 7881
imp 7882 89
imp 7883 191
imp 7884 89
imp 7878 7885
imp 7886 89
imp 7887 2883
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 2890
imp 7893 89
imp 7894 89
imp 1075 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
= 231 1577
imp 7904 89
all 7905
imp 7906 89
+ 584 17
= 231 7908
imp 7907 7909
+ 1577 1
= 7911 51
imp 7912 89
all 7913
imp 7914 89
imp 7915 191
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 2946
imp 7903 7920
all 7921
all 7922
spec 2951 112 4021
spec 7923 168 7924
spec 7870 5 7925
spec 7845 2157 7926
mp 3564 7927 4021
imp 7780 7801
= 8 6984
= 25 3465
imp 7931 89
all 7932
imp 7933 89
imp 7934 7930
= 7141 17
imp 7936 89
all 7937
imp 7938 89
imp 7939 191
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7930 7943
all 7944
spec 3407 7785 4021
spec 7945 51 7946
spec 7929 2157 7947
= 6989 1
+ 17 112
+ 51 7950
= 1 6990
= 6990 1
+ 51 17
+ 112 7954
= 7337 1
= 6989 231
spec 4077 17 4078
refl 7784
law 7959
subst 7957 2157 7950 7958 7960
+ 127 231
+ 51 128
= 7962 7963
+ 274 8
+ 5 2248
= 7965 7966
all 7967
spec 34 112 4021
spec 7968 51 7969
spec 7964 17 7970
subst 7956 7784 7951 7961 7971
= 6990 128
= 373 1
+ 1 112
= 113 7975
spec 15 17 4021
spec 7976 51 7977
= 1 3049
= 3049 1
+ 17 0
s 7981
= 4085 193
add0 17
law 7984
refl 7982
law 7986
subst 7983 7981 17 7985 7987
addS 17 0
law 7989
subst 7980 7982 168 7988 7990
refl 3163
law 7992
subst 7979 3163 168 7991 7993
subst 7974 3163 7954 7978 7994
refl 7785
law 7996
subst 7973 168 7954 7995 7997
subst 7953 7955 7951 7972 7998
subst 7952 7785 7951 7999 7997
subst 7949 7951 7785 8000 7961
mp 7786 7948 8001
mp 7796 7928 8002
mp 7626 7779 8003
subst 6065 0 3576 7543 8004
mp 3577 4021 8005
intro 8006
mp 6273 7532 8007
intro 8008
dne 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
mp 3583 6271 8016
intro 8017
imp 1512 89
all 8019
spec 988 5 4021
* 1 0
mul0 1
law 8023
imp 1875 1000
imp 1930 1115
imp 8026 89
imp 8027 89
imp 1906 8028
imp 8029 89
imp 8030 89
imp 1882 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 1880 8045
imp 8046 89
imp 8025 8047
imp 8048 89
imp 3385 2890
imp 8050 89
imp 8051 89
imp 1075 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
= 5092 591
imp 8061 89
all 8062
imp 8063 89
imp 8064 191
= 2756 762
imp 8066 89
all 8067
imp 8068 89
= 2761 1145
= 1012 3876
imp 8071 89
all 8072
imp 8073 89
+ 3881 274
= 17 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8074 8080
imp 8081 89
imp 8082 89
imp 3874 8083
imp 8084 89
imp 8085 89
imp 254 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 6634
imp 8095 89
imp 8096 89
imp 8070 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8069 8111
imp 8112 89
imp 8065 8113
imp 8114 89
imp 8115 5811
imp 8116 89
imp 8117 89
imp 1930 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 3385 2889
imp 1075 8127
imp 8126 8128
all 8129
= 5109 762
imp 8131 89
all 8132
imp 8133 89
imp 8134 191
= 3860 795
imp 8136 89
all 8137
imp 8138 89
= 3865 1266
= 1012 5391
imp 8141 89
all 8142
imp 8143 89
+ 5396 274
= 17 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
imp 8152 89
imp 5388 8153
imp 8154 89
imp 8155 89
imp 254 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 6816
imp 8165 89
imp 8166 89
imp 8140 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8139 8181
imp 8182 89
imp 8135 8183
imp 8184 89
imp 8185 2528
imp 8186 89
imp 8187 89
imp 1648 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 2526 2309
imp 1204 8197
imp 8196 8198
all 8199
all 8200
= 5847 584
imp 8202 89
all 8203
imp 8204 89
imp 8205 191
= 1214 1004
imp 8207 89
all 8208
imp 8209 89
= 1219 1229
= 1012 5497
imp 8212 89
all 8213
imp 8214 89
+ 5502 274
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 89
imp 5494 8224
imp 8225 89
imp 8226 89
imp 254 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 2505
imp 8236 89
imp 8237 89
imp 8211 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8210 8252
imp 8253 89
imp 8206 8254
imp 8255 89
imp 8256 2528
imp 8257 89
imp 8258 89
imp 1204 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
= 5092 127
imp 8268 89
all 8269
imp 8270 89
imp 8271 191
= 128 762
imp 8273 89
all 8274
imp 8275 89
= 1577 1145
imp 8094 2543
imp 8278 89
imp 8279 89
imp 8277 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8276 8294
imp 8295 89
imp 8272 8296
imp 8297 89
imp 8298 2309
imp 2226 8299
imp 8267 8300
all 8301
all 8302
all 8303
spec 2571 112 4021
spec 8304 17 8305
spec 8201 5 8306
spec 8130 1 8307
spec 2567 0 8308
mp 8060 8309 4021
mp 1512 8310 4021
imp 4062 1000
= 8 274
imp 8313 89
all 8314
imp 8315 89
= 1002 762
imp 1613 1118
imp 8318 89
imp 8319 89
imp 8317 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8316 8334
imp 8335 89
imp 8312 8336
imp 8337 89
imp 4062 8338
spec 1141 112 4021
spec 8339 17 8340
mp 1875 8341 4021
mp 8049 8311 8342
subst 6065 8022 0 8024 8343
mp 1571 4021 8344
intro 8345
gen 8346
mp 8020 8021 8347
intro 8348
dne 8349
intro 8350
intro 8351
gen 8352
gen 8353
gen 8354
mp 3424 8018 8355
intro 8356
imp 2631 89
all 8358
= 25 274
imp 8360 89
all 8361
imp 8362 89
imp 8363 433
= 2248 17
imp 8365 89
all 8366
imp 8367 89
imp 8368 191
imp 8369 89
imp 8364 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
spec 998 17 4021
spec 8375 5 8376
imp 1576 1877
= 2248 127
imp 8379 89
all 8380
imp 8381 89
imp 8382 191
imp 8383 89
imp 8378 8384
imp 8385 89
= 25 18
= 13 42
= 5 17
imp 8388 8389
spec 46 1 4021
spec 45 5 8391
spec 8390 17 8392
= 135 1
= 1 2157
refl 18
law 8396
subst 8395 18 112 4021 8397
mp 2627 4021 4021
intro 8399
intro 8400
mp 2630 4021 8401
intro 8402
dne 8403
spec 1878 5 4021
mp 2621 8405 4021
intro 8406
mp 1880 8404 8407
subst 8394 112 18 8398 8408
mp 8387 8393 8409
subst 8386 1 5 8410 4021
mp 2626 4021 8411
intro 8412
gen 8413
mp 8359 8377 8414
intro 8415
dne 8416
intro 8417
gen 8418
gen 8419
gen 8420
mp 3408 8357 8421
intro 8422
imp 1109 89
all 8424
spec 988 17 4021
* 3046 5
= 17 8427
imp 3385 89
all 8429
= 1207 17
imp 8431 89
all 8432
imp 8433 89
imp 8434 191
= 25 591
imp 8436 89
all 8437
imp 8438 89
= 1143 1004
imp 1257 1845
imp 8441 89
imp 8442 89
imp 8440 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8439 8457
imp 8458 89
imp 8435 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
spec 2151 127 4021
spec 8464 112 8465
* 3209 17
= 112 8467
+ 3179 1
= 8469 3060
imp 8470 89
all 8471
imp 8472 89
imp 8473 191
= 6449 3062
imp 8475 89
all 8476
imp 8477 89
= 6454 3072
= 1012 6561
imp 8480 89
all 8481
imp 8482 89
+ 6566 274
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8483 8489
imp 8490 89
imp 8491 89
imp 6558 8492
imp 8493 89
imp 8494 89
imp 254 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 6506
imp 8504 89
imp 8505 89
imp 8479 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8478 8520
imp 8521 89
imp 8474 8522
imp 8523 89
imp 8524 89
all 8525
+ 6414 1
= 8527 17
imp 8528 89
all 8529
imp 8530 89
imp 8531 191
= 25 3220
imp 8533 89
all 8534
imp 8535 89
= 1143 3101
= 1012 6743
imp 8538 89
all 8539
imp 8540 89
+ 6748 274
= 17 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
imp 8549 89
imp 6740 8550
imp 8551 89
imp 8552 89
imp 254 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 1845
imp 8562 89
imp 8563 89
imp 8537 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8536 8578
imp 8579 89
imp 8532 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
spec 2151 3209 4021
spec 8585 3046 8586
* 3060 112
= 127 8588
= 274 1
* 635 17
* 8591 1
* 861 112
* 8593 5
= 8594 1
* 1 635
* 17 8596
* 5 861
* 112 8598
= 8599 1
* 5 3060
* 17 8601
* 3062 127
= 1 8603
* 3062 1
* 17 3062
* 112 8606
= 8605 8607
= 1 127
imp 1211 1571
imp 1257 2861
imp 8611 89
imp 8612 89
imp 1220 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 1218 8627
imp 8628 89
imp 8610 8629
imp 8630 89
imp 8185 5811
imp 8632 89
imp 8633 89
imp 1648 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
= 5847 795
imp 8643 89
all 8644
imp 8645 89
imp 8646 191
= 5374 1004
imp 8648 89
all 8649
imp 8650 89
= 5379 1229
imp 5416 1728
imp 8653 89
imp 8654 89
imp 8235 8655
imp 8656 89
imp 8657 89
imp 8652 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8651 8672
imp 8673 89
imp 8647 8674
imp 8675 89
= 584 59
imp 8677 89
imp 8676 8678
imp 8679 89
imp 8680 89
imp 2278 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
= 3330 1155
imp 8690 89
all 8691
imp 8692 89
+ 1160 584
= 17 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
imp 8701 89
imp 1152 8702
imp 8703 89
imp 8704 89
imp 254 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
= 127 328
imp 8115 8714
imp 8713 8715
imp 8689 8716
+ 1586 1
= 8718 1004
imp 8719 89
all 8720
imp 8721 89
imp 8722 191
= 5480 1145
imp 8724 89
all 8725
imp 8726 89
= 5485 1258
v n19
= 169 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 924
all 8734
all 8735
* 5744 5
s 8737
= 1012 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 274
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
imp 8751 89
imp 8736 8752
imp 8753 89
imp 8754 89
imp 254 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 5522 1728
imp 8764 89
imp 8765 89
imp 8763 8766
imp 8767 89
imp 8768 89
imp 8728 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8727 8783
imp 8784 89
imp 8723 8785
imp 8786 89
= 591 59
imp 8788 89
imp 8787 8789
imp 8790 89
imp 8791 89
imp 1294 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8185 5810
imp 1648 8801
imp 8800 8802
all 8803
+ 1267 1
= 8805 1145
imp 8806 89
all 8807
imp 8808 89
imp 8809 191
+ 1145 1
= 8811 1266
imp 8812 89
all 8813
imp 8814 89
+ 1258 112
= 8816 1221
v n20
= 169 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 924
all 8823
all 8824
* 5854 5
s 8826
= 1012 8827
imp 8828 89
all 8829
imp 8830 89
* 1 8827
+ 8832 274
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8831 8838
imp 8839 89
imp 8840 89
imp 8825 8841
imp 8842 89
imp 8843 89
imp 254 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
= 634 8738
imp 8853 89
all 8854
imp 8855 89
+ 8743 127
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 8736 8865
imp 8866 89
imp 8867 89
imp 254 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 1728
imp 8877 89
imp 8878 89
imp 8852 8879
imp 8880 89
imp 8881 89
imp 8817 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8815 8896
imp 8897 89
imp 8810 8898
imp 8899 89
imp 8900 2528
imp 8901 89
imp 8902 89
imp 2786 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8676 2309
imp 2278 8912
imp 8911 8913
all 8914
all 8915
+ 1230 1
= 8917 584
imp 8918 89
all 8919
imp 8920 89
imp 8921 191
= 1214 1229
imp 8923 89
all 8924
imp 8925 89
= 1219 3867
v n21
= 169 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 924
all 8933
all 8934
s 8729
* 8936 5
s 8937
= 1012 8938
imp 8939 89
all 8940
imp 8941 89
* 1 8938
+ 8943 274
= 17 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
imp 8951 89
imp 8935 8952
imp 8953 89
imp 8954 89
imp 254 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 2505
imp 8964 89
imp 8965 89
imp 8927 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8926 8980
imp 8981 89
imp 8922 8982
imp 8983 89
imp 8984 2528
imp 8985 89
imp 8986 89
imp 1204 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
= 8718 127
imp 8996 89
all 8997
imp 8998 89
imp 8999 191
= 128 1145
imp 9001 89
all 9002
imp 9003 89
= 1577 1258
imp 8763 2543
imp 9006 89
imp 9007 89
imp 9005 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9004 9022
imp 9023 89
imp 9000 9024
imp 9025 89
imp 9026 2309
imp 2226 9027
imp 8995 9028
all 9029
all 9030
all 9031
spec 2571 584 4021
spec 9032 274 9033
spec 8916 112 9034
spec 8804 17 9035
spec 8717 5 9036
mp 8642 9037 4021
mp 1040 9038 4021
mp 8631 9039 4021
refl 112
law 9041
subst 8609 112 69 9040 9042
* 3062 421
= 9044 1
* 5 4926
+ 6309 9046
= 1 8607
= 8607 1
+ 5 2327
* 17 9050
* 17 591
+ 17 9052
* 112 9053
= 9054 1
* 17 2327
+ 69 9056
* 112 9052
+ 421 9058
= 9059 1
+ 6309 9056
* 17 112
+ 9062 9058
+ 9062 1
= 9063 9064
= 9058 1
* 6309 584
* 9062 1
* 17 328
= 9068 9069
* 148 1
* 112 59
= 9071 9072
all 9073
spec 86 5 4021
spec 9074 17 9075
spec 9070 584 9076
* 69 584
* 421 591
* 1 591
= 9079 9080
= 328 2401
spec 66 17 4021
spec 9082 5 9083
refl 9078
law 9085
subst 9081 69 6309 9084 9086
= 1 9079
* 421 1
* 112 70
= 9089 9090
* 127 5
* 9092 1
* 127 59
= 9093 9094
all 9095
spec 86 17 4021
spec 9096 5 9097
spec 9091 584 9098
subst 9088 9078 9056 9099 9086
subst 9066 9078 9067 9087 9100
subst 9066 9067 9046 9077 9101
refl 9061
law 9103
subst 9065 9056 9046 9102 9104
+ 1 9058
= 9059 9106
refl 9057
law 9108
subst 9107 69 6309 9084 9109
subst 9060 9061 9047 9105 9110
* 112 25
+ 421 328
= 9112 9113
* 127 8
* 127 1
+ 9092 9116
= 9115 9117
all 9118
spec 74 17 4021
spec 9119 5 9120
spec 9114 2327 9121
subst 9055 9057 9047 9111 9122
= 8607 328
= 8606 1
+ 51 584
* 5 9126
+ 51 591
* 17 9128
= 9129 1
* 5 51
+ 9131 2327
* 17 51
+ 9133 9052
+ 1 9052
= 9134 9135
spec 53 5 4021
refl 9132
law 9138
subst 9136 9131 5 9137 9139
* 17 231
+ 9133 70
= 9141 9142
* 112 8
+ 148 328
= 9144 9145
all 9146
spec 74 5 4021
spec 9147 51 9148
spec 9143 584 9149
subst 9130 9132 9050 9140 9150
= 8606 70
+ 1 591
= 2756 9153
spec 15 584 4021
spec 9154 51 9155
refl 8601
law 9157
subst 9152 3060 9126 9156 9158
subst 9125 9127 9050 9151 9159
refl 8602
law 9161
subst 9124 8601 9050 9160 9162
subst 9049 9051 9047 9123 9163
subst 9048 8602 9047 9164 9162
* 9126 6309
* 9128 9062
= 9167 1
* 51 6309
* 584 6309
+ 9169 9170
* 51 9062
* 591 9062
+ 9172 9173
= 9174 1
+ 6309 9170
+ 9062 9173
= 9177 9064
= 9173 1
* 5 4787
* 17 4798
= 9181 70
* 591 1
= 9183 9080
spec 66 584 4021
spec 9184 17 9185
refl 9180
law 9187
subst 9182 4787 4926 9186 9188
* 2327 17
* 9052 1
* 17 9183
= 9191 9192
spec 9074 584 9075
spec 9193 17 9194
* 584 5
* 9196 17
* 591 17
* 9198 112
= 9199 2401
spec 9184 5 9185
refl 9197
law 9202
subst 9200 9196 2327 9201 9203
= 1 9199
* 9198 1
* 591 70
= 9206 9207
* 762 5
* 9209 1
* 762 59
= 9210 9211
all 9212
spec 86 584 4021
spec 9213 5 9214
spec 9208 17 9215
subst 9205 9197 9170 9216 9203
subst 9179 9197 9190 9204 9217
subst 9179 9190 9180 9195 9218
subst 9179 9180 9046 9189 9219
refl 9176
law 9221
subst 9178 9170 9046 9220 9222
+ 1 9173
= 9174 9224
spec 56 6309 4021
refl 9171
law 9227
subst 9225 9169 6309 9226 9228
subst 9175 9176 9047 9223 9229
* 9128 1
+ 55 9183
= 9231 9232
spec 6320 584 6321
spec 9233 6309 9234
subst 9168 9171 9047 9230 9235
* 9126 69
* 9128 421
= 9238 9231
refl 9237
law 9240
subst 9239 69 6309 9084 9241
* 1 421
= 9044 9243
* 3060 69
refl 9245
law 9246
subst 9244 3060 9126 9156 9247
subst 9045 9237 9166 9242 9248
subst 9045 9166 9047 9236 9249
subst 9045 9047 8602 9165 9250
subst 8608 69 112 9043 9251
refl 8588
law 9253
subst 8604 8588 8602 9252 9254
= 8599 328
= 8598 1
* 1 3209
= 8601 1
* 3060 5
* 3062 17
= 9261 1
= 1 8606
subst 9263 8601 9050 9160 9158
* 9126 5
* 9128 17
= 9266 1
+ 240 9196
+ 6308 9198
= 9269 1
+ 5 9196
+ 17 9198
= 9272 25
refl 9271
law 9274
subst 9273 9196 2327 9201 9275
+ 1 9198
= 9269 9277
refl 9268
law 9279
subst 9278 240 5 6313 9280
subst 9270 9271 9050 9276 9281
spec 9233 5 9234
subst 9267 9268 9050 9282 9283
= 9261 6286
refl 9260
law 9286
subst 9285 3060 9126 9156 9287
subst 9262 9265 9050 9284 9288
subst 9262 9050 8601 9264 9289
= 1 9261
imp 8064 2655
imp 2786 2663
imp 9293 89
imp 9294 89
imp 8094 9295
imp 9296 89
imp 9297 89
imp 8070 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 8069 9312
imp 9313 89
imp 9292 9314
imp 9315 89
= 8527 3062
imp 9317 89
all 9318
imp 9319 89
imp 9320 191
= 6544 3220
imp 9322 89
all 9323
imp 9324 89
= 6549 3101
imp 8561 6589
imp 9327 89
imp 9328 89
imp 9326 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9325 9343
imp 9344 89
imp 9321 9345
imp 9346 89
* 1 3060
= 9261 9348
imp 9347 9349
imp 9316 9350
imp 8134 1571
imp 8164 3904
imp 9353 89
imp 9354 89
imp 8140 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 8139 9369
imp 9370 89
imp 9352 9371
imp 9372 89
+ 3110 1
= 9374 3220
imp 9375 89
all 9376
imp 9377 89
imp 9378 191
= 6702 3109
imp 9380 89
all 9381
imp 9382 89
= 6707 3064
+ 5381 51
= 169 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 924
all 9390
all 9391
s 6551
* 9393 5
s 9394
= 1012 9395
imp 9396 89
all 9397
imp 9398 89
* 1 9395
+ 9400 274
= 17 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9399 9406
imp 9407 89
imp 9408 89
imp 9392 9409
imp 9410 89
imp 9411 89
imp 254 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 6771
imp 9421 89
imp 9422 89
imp 9384 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9383 9437
imp 9438 89
imp 9379 9439
imp 9440 89
* 3220 5
* 1 3062
= 9442 9443
imp 9441 9444
imp 9373 9445
all 9446
= 5847 112
imp 9448 89
all 9449
imp 9450 89
imp 9451 1571
= 113 1004
imp 9453 89
all 9454
imp 9455 89
= 1881 1229
imp 8235 1933
imp 9458 89
imp 9459 89
imp 9457 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9456 9474
imp 9475 89
imp 9452 9476
imp 9477 89
+ 3073 1
= 9479 3049
imp 9480 89
all 9481
imp 9482 89
imp 9483 191
= 3055 3072
imp 9485 89
all 9486
imp 9487 89
= 3061 3259
+ 5487 51
= 169 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 924
all 9495
all 9496
s 6733
* 9498 5
s 9499
= 1012 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 274
= 17 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
imp 9513 89
imp 9497 9514
imp 9515 89
imp 9516 89
imp 254 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 3140
imp 9526 89
imp 9527 89
imp 9489 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9488 9542
imp 9543 89
imp 9484 9544
imp 9545 89
* 3109 5
= 9547 3164
imp 9546 9548
imp 9478 9549
all 9550
all 9551
spec 3170 584 4021
spec 9552 274 9553
spec 9447 5 9554
spec 9351 1 9555
mp 8631 9556 4021
mp 8524 9557 4021
subst 9291 9260 9258 9558 9287
subst 9259 9260 8601 9290 9559
* 1 274
+ 1 9561
= 1 8601
* 1 5179
= 9127 1
+ 52 9561
+ 1 2327
= 9132 9567
spec 53 1 4021
refl 9566
law 9570
subst 9568 52 1 9569 9571
* 5 231
+ 9131 59
= 9573 9574
spec 74 1 4021
spec 73 51 9576
spec 9575 274 9577
subst 9565 9566 9562 9572 9578
= 8601 59
refl 9258
law 9581
subst 9580 3209 5179 5185 9582
subst 9259 9564 9562 9579 9583
subst 9563 9258 9562 9584 9582
= 8598 59
refl 8596
law 9587
subst 9586 635 5179 5211 9588
subst 9257 9564 9562 9579 9589
subst 9257 9562 9258 9585 9590
subst 9257 9258 8601 9560 9591
refl 8597
law 9593
subst 9256 8596 8601 9592 9594
subst 8600 8602 8588 9255 9595
* 17 274
* 1 9597
+ 6286 9598
= 1 8599
* 17 9562
* 112 9050
= 9602 1
* 17 9561
+ 70 9604
* 112 2327
+ 148 9606
= 9607 1
+ 6286 9604
+ 2464 9606
+ 2464 1
= 9610 9611
= 9606 1
* 6286 274
* 2464 1
* 5 328
= 9615 9616
spec 86 1 4021
spec 85 17 9618
spec 9617 274 9619
* 70 274
* 148 584
= 9622 4829
spec 9082 1 9083
refl 9621
law 9625
subst 9623 70 6286 9624 9626
= 1 9622
spec 9096 1 9097
spec 9073 274 9629
subst 9628 9621 9604 9630 9626
subst 9613 9621 9614 9627 9631
subst 9613 9614 9598 9620 9632
refl 9609
law 9634
subst 9612 9604 9598 9633 9635
+ 1 9606
= 9607 9637
refl 9605
law 9639
subst 9638 70 6286 9624 9640
subst 9608 9609 9599 9636 9641
spec 9119 1 9120
spec 9146 9561 9643
subst 9603 9605 9599 9642 9644
subst 9256 8596 9562 9590 9594
subst 8600 9601 9599 9645 9646
subst 9600 8597 9599 9647 9594
+ 17 9597
* 9649 1
* 112 584
+ 112 9651
* 9652 5
= 9653 1
* 9597 1
+ 70 9655
* 9651 5
+ 148 9657
= 9658 1
+ 6286 9655
+ 2464 9657
= 9661 9611
= 9657 1
* 274 1
* 17 9664
* 112 9196
= 9666 328
spec 4830 1 4831
refl 9665
law 9669
subst 9667 9664 9561 9668 9670
* 9651 1
* 112 4828
= 9672 9673
spec 9096 274 9097
spec 9674 1 9675
subst 9663 9665 9604 9671 9676
subst 9663 9604 9598 9633 9677
refl 9660
law 9679
subst 9662 9655 9598 9678 9680
+ 1 9657
= 9658 9682
refl 9656
law 9684
subst 9683 70 6286 9624 9685
subst 9659 9660 9599 9681 9686
* 9652 1
+ 328 9672
= 9688 9689
+ 127 5
* 9691 1
+ 9116 59
= 9692 9693
all 9694
spec 80 17 4021
spec 9695 9597 9696
spec 9690 1 9697
subst 9654 9656 9599 9687 9698
= 8594 64
= 8593 1
* 5179 17
* 9126 112
= 9703 1
* 274 17
+ 6308 9705
* 51 112
* 584 112
+ 9707 9708
= 9709 1
+ 17 9705
+ 112 9708
= 9712 113
spec 4830 17 4831
refl 9711
law 9715
subst 9713 9705 9597 9714 9716
+ 1 9708
= 9709 9718
spec 56 17 4021
refl 9706
law 9721
subst 9719 6308 17 9720 9722
subst 9710 9711 9649 9717 9723
* 9126 1
+ 55 4828
= 9725 9726
spec 6320 274 6321
spec 9727 17 9728
subst 9704 9706 9649 9724 9729
= 8593 2401
refl 8591
law 9732
subst 9731 635 5179 5211 9733
subst 9701 9702 9649 9730 9734
refl 8592
law 9736
subst 9700 8591 9649 9735 9737
subst 8595 9650 9599 9699 9738
subst 8595 9599 8597 9648 9739
subst 8595 8597 8588 9596 9740
* 1013 274
s 9742
+ 9743 1
= 9744 6416
imp 9745 89
all 9746
imp 9747 89
+ 6421 9742
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 89
imp 6413 9757
imp 9758 89
imp 9759 89
imp 254 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9441 8678
imp 9769 89
imp 9770 89
imp 6694 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
= 9479 3109
imp 9780 89
all 9781
imp 9782 89
imp 9783 191
+ 3109 1
= 9785 3072
imp 9786 89
all 9787
imp 9788 89
+ 3064 112
= 9790 3259
= 634 9395
imp 9792 89
all 9793
imp 9794 89
+ 9400 127
= 17 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
imp 9803 89
imp 9392 9804
imp 9805 89
imp 9806 89
imp 254 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 1728
imp 9816 89
imp 9817 89
imp 9525 9818
imp 9819 89
imp 9820 89
imp 9791 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9789 9835
imp 9836 89
imp 9784 9837
imp 9838 89
imp 9839 8789
imp 9840 89
imp 9841 89
imp 3294 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
* 1153 584
s 9851
+ 9852 1
= 9853 3112
imp 9854 89
all 9855
imp 9856 89
+ 3117 9851
= 17 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9865 89
imp 3108 9866
imp 9867 89
imp 9868 89
imp 254 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
* 8593 1
= 274 9878
imp 9347 9879
imp 9877 9880
imp 9850 9881
+ 3267 1
= 9883 3072
imp 9884 89
all 9885
imp 9886 89
imp 9887 191
+ 3072 1
= 9889 3101
imp 9890 89
all 9891
imp 9892 89
+ 3259 112
= 9894 3223
+ 8729 51
= 169 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 924
all 9901
all 9902
s 9385
* 9904 5
s 9905
= 1012 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 274
= 17 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
imp 9919 89
imp 9903 9920
imp 9921 89
imp 9922 89
imp 254 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
= 634 9500
imp 9932 89
all 9933
imp 9934 89
+ 9505 127
= 17 9936
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 9935 9941
imp 9942 89
imp 9943 89
imp 9497 9944
imp 9945 89
imp 9946 89
imp 254 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 1728
imp 9956 89
imp 9957 89
imp 9931 9958
imp 9959 89
imp 9960 89
imp 9895 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9893 9975
imp 9976 89
imp 9888 9977
imp 9978 89
= 762 59
imp 9980 89
imp 9979 9981
imp 9982 89
imp 9983 89
imp 6503 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9441 8677
imp 6694 9993
imp 9992 9994
all 9995
+ 3231 1
= 9997 3101
imp 9998 89
all 9999
imp 10000 89
imp 10001 191
+ 3101 1
= 10003 3064
imp 10004 89
all 10005
imp 10006 89
+ 3223 112
= 10008 6551
+ 8818 51
= 169 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 924
all 10015
all 10016
s 9490
* 10018 5
s 10019
= 1012 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 274
= 17 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 89
imp 10017 10034
imp 10035 89
imp 10036 89
imp 254 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
= 634 9906
imp 10046 89
all 10047
imp 10048 89
+ 9911 127
= 17 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10049 10055
imp 10056 89
imp 10057 89
imp 9903 10058
imp 10059 89
imp 10060 89
imp 254 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 1728
imp 10070 89
imp 10071 89
imp 10045 10072
imp 10073 89
imp 10074 89
imp 10009 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10007 10089
imp 10090 89
imp 10002 10091
imp 10092 89
imp 10093 2528
imp 10094 89
imp 10095 89
imp 6586 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 9839 2309
imp 3294 10105
imp 10104 10106
all 10107
all 10108
+ 6559 1
= 10110 584
imp 10111 89
all 10112
imp 10113 89
imp 10114 191
= 1214 3259
imp 10116 89
all 10117
imp 10118 89
= 1219 6733
+ 8928 51
= 169 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 924
all 10126
all 10127
s 9896
* 10129 5
s 10130
= 1012 10131
imp 10132 89
all 10133
imp 10134 89
* 1 10131
+ 10136 274
= 17 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10135 10142
imp 10143 89
imp 10144 89
imp 10128 10145
imp 10146 89
imp 10147 89
imp 254 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 2505
imp 10157 89
imp 10158 89
imp 10120 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10119 10173
imp 10174 89
imp 10115 10175
imp 10176 89
imp 10177 2528
imp 10178 89
imp 10179 89
imp 1204 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
= 9883 127
imp 10189 89
all 10190
imp 10191 89
imp 10192 191
= 128 3101
imp 10194 89
all 10195
imp 10196 89
= 1577 3223
imp 9931 2543
imp 10199 89
imp 10200 89
imp 10198 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10197 10215
imp 10216 89
imp 10193 10217
imp 10218 89
imp 10219 2309
imp 2226 10220
imp 10188 10221
all 10222
all 10223
all 10224
spec 2571 3060 4021
spec 10225 3209 10226
spec 10109 127 10227
spec 9996 8591 10228
spec 9882 1 10229
mp 9779 10230 4021
imp 583 924
all 10232
all 10233
= 9853 4605
imp 10235 89
all 10236
imp 10237 89
+ 4610 9851
= 17 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
imp 10246 89
imp 10234 10247
imp 10248 89
imp 10249 89
imp 254 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
subst 5186 3209 5179 5185 5201
subst 5175 5179 3209 10259 5211
= 737 1155
imp 10261 89
all 10262
imp 10263 89
+ 1160 112
= 17 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10264 10270
imp 10271 89
imp 10272 89
imp 1152 10273
imp 10274 89
imp 10275 89
imp 254 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
* 1153 112
s 10285
+ 10286 1
= 10287 2033
imp 10288 89
all 10289
imp 10290 89
+ 2038 10285
= 17 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10291 10297
imp 10298 89
imp 10299 89
imp 2030 10300
imp 10301 89
imp 10302 89
imp 254 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10284 10311
spec 984 274 4021
spec 10312 17 10313
mp 1040 10314 4021
subst 10258 635 3209 10260 10315
mp 9768 10231 10316
mp 8524 10317 4021
subst 8590 8592 8588 9741 10318
mp 8589 4021 10319
intro 10320
gen 10321
mp 8526 8587 10322
intro 10323
dne 10324
mp 8468 4021 10325
intro 10326
gen 10327
mp 8430 8466 10328
intro 10329
dne 10330
mp 8428 4021 10331
intro 10332
gen 10333
mp 8425 8426 10334
intro 10335
dne 10336
intro 10337
intro 10338
gen 10339
gen 10340
gen 10341
gen 10342
mp 3404 8423 10343
intro 10344
* 3046 17
= 10346 1
* 633 17
= 10348 1
* 5 373
= 10350 1
+ 1 6286
* 5 3049
= 1 10353
= 10353 1
* 1 7954
* 5 4074
= 10357 1
+ 52 6286
+ 9131 2464
+ 1 2464
= 10360 10361
refl 10359
law 10363
subst 10362 52 1 9569 10364
spec 9575 17 9577
subst 10358 10359 10352 10365 10366
= 10353 59
refl 3164
law 10369
subst 10368 3163 7954 7978 10370
subst 10355 10356 10352 10367 10371
subst 10354 3164 10352 10372 10370
= 10350 59
refl 3038
law 10375
subst 10374 168 7954 7995 10376
subst 10351 10356 10352 10367 10377
subst 10351 10352 3164 10373 10378
imp 1570 2655
imp 1613 2666
imp 10381 89
imp 10382 89
imp 1578 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 1576 10397
imp 10398 89
imp 10380 10399
imp 10400 89
imp 1758 191
imp 1795 1731
imp 10403 89
imp 10404 89
imp 1760 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 639 10419
imp 10420 89
imp 10402 10421
imp 10422 89
* 1 373
= 10348 10424
imp 10423 10425
imp 10401 10426
imp 3334 1571
imp 3364 2281
imp 10429 89
imp 10430 89
imp 3340 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 3339 10445
imp 10446 89
imp 10428 10447
imp 10448 89
+ 4325 1
= 10450 635
imp 10451 89
all 10452
imp 10453 89
imp 10454 191
= 1012 861
imp 10456 89
all 10457
imp 10458 89
= 4373 1153
= 1012 3498
imp 10461 89
all 10462
imp 10463 89
+ 3503 274
= 17 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10464 10470
imp 10471 89
imp 10472 89
imp 3495 10473
imp 10474 89
imp 10475 89
imp 254 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 7594
imp 10485 89
imp 10486 89
imp 10460 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10459 10501
imp 10502 89
imp 10455 10503
imp 10504 89
* 1 633
= 1486 10506
imp 10505 10507
imp 10449 10508
all 10509
imp 7158 1571
= 113 591
imp 10512 89
all 10513
imp 10514 89
= 1881 1004
imp 1257 1933
imp 10517 89
imp 10518 89
imp 10516 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10515 10533
imp 10534 89
imp 10511 10535
imp 10536 89
+ 3432 1
= 10538 373
imp 10539 89
all 10540
imp 10541 89
imp 10542 191
= 2022 1621
= 1012 7059
imp 10545 89
all 10546
imp 10547 89
+ 7064 274
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10556 89
imp 7056 10557
imp 10558 89
imp 10559 89
imp 254 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 2061
imp 10569 89
imp 10570 89
imp 10544 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 7153 10585
imp 10586 89
imp 10543 10587
imp 10588 89
= 1083 3038
imp 10589 10590
imp 10537 10591
all 10592
all 10593
spec 3044 112 4021
spec 10594 17 10595
spec 10510 5 10596
spec 10427 1 10597
mp 1954 10598 4021
= 1754 5
imp 10600 89
all 10601
imp 10602 89
imp 10603 1571
= 8 635
imp 10605 89
all 10606
imp 10607 89
= 1002 1013
imp 1075 1654
imp 10610 89
imp 10611 89
imp 1795 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10608 10629
imp 10630 89
imp 10604 10631
imp 10632 89
= 1 373
refl 168
law 10635
subst 10634 168 7954 7995 10636
subst 7980 7954 168 10637 7978
= 7 3046
imp 10639 89
all 10640
imp 10641 89
imp 10642 1571
+ 3046 1
= 10644 5
imp 10645 89
all 10646
imp 10647 89
+ 3062 112
= 10649 127
imp 6694 1654
imp 10651 89
imp 10652 89
imp 1368 10653
imp 10654 89
imp 10655 89
imp 10650 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10648 10670
imp 10671 89
imp 10643 10672
imp 10673 89
= 1 633
subst 10675 373 4074 4097 5032
subst 4083 4074 373 10676 4079
subst 10674 3049 373 10677 4021
subst 10633 3163 168 10638 10678
mp 3036 10599 10679
subst 10349 3038 3164 10379 10680
+ 5 2464
= 1 10348
* 4074 5
* 7338 17
= 10685 1
+ 240 148
+ 6308 146
= 10688 1
+ 5 148
+ 17 146
= 10691 25
* 1 127
= 9116 10693
spec 66 112 4021
spec 10694 5 10695
refl 10690
law 10697
subst 10692 148 2464 10696 10698
+ 1 146
= 10688 10700
refl 10687
law 10702
subst 10701 240 5 6313 10703
subst 10689 10690 10682 10699 10704
* 7338 1
+ 55 9116
= 10706 10707
spec 6320 112 6321
spec 10708 5 10709
subst 10686 10687 10682 10705 10710
= 10348 6286
refl 3037
law 10713
subst 10712 373 4074 4097 10714
subst 10349 10684 10682 10711 10715
subst 10683 3037 10682 10716 10714
= 10346 6286
refl 3162
law 10719
subst 10718 3049 4074 4079 10720
subst 10347 10684 10682 10711 10721
subst 10347 10682 3037 10717 10722
subst 10347 3037 3164 10681 10723
intro 10724
intro 10725
gen 10726
gen 10727
gen 10728
gen 10729
mp 3171 10345 10730
intro 10731
imp 1875 89
imp 4062 89
imp 10734 8316
spec 1426 112 4021
spec 10735 17 10736
mp 10733 10737 4021
= 10348 10350
imp 1011 5319
imp 10740 89
imp 10741 89
imp 254 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
spec 988 127 4021
* 635 112
* 17 633
= 10754 10755
* 861 127
* 112 635
= 10757 10758
* 1048 274
* 127 861
= 10760 10761
= 69 193
imp 10763 89
all 10764
= 59 0
imp 10766 89
spec 198 59 4021
= 0 59
= 0 1
imp 10770 89
imp 235 10771
spec 189 0 4021
spec 10772 59 10773
= 231 148
imp 10775 89
all 10776
imp 10777 89
imp 235 10778
imp 565 10779
spec 326 5 4021
spec 10780 1 10781
= 737 1623
imp 10783 89
all 10784
imp 10785 89
+ 1628 112
= 17 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10786 10792
imp 10793 89
imp 10794 89
imp 1620 10795
imp 10796 89
imp 10797 89
imp 254 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 235
spec 1836 584 4021
spec 10807 5 10808
mp 1930 10809 4021
mp 319 10782 10810
= 737 1050
imp 10812 89
all 10813
imp 10814 89
+ 1055 112
= 17 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10815 10821
imp 10822 89
imp 10823 89
imp 1047 10824
imp 10825 89
imp 10826 89
imp 254 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 235
spec 1836 112 4021
spec 10836 1 10837
mp 1109 10838 4021
mp 235 10811 10839
mp 323 10774 10840
= 1 69
refl 59
law 10843
subst 10842 59 0 4021 10844
mp 10769 10841 10845
intro 10846
mp 10767 10768 10847
* 1013 584
* 274 1048
= 10849 10850
* 10849 193
* 10850 193
= 10852 10853
* 1153 591
* 10855 193
* 584 1013
* 10857 193
= 10856 10858
= 10855 10857
imp 10859 10860
* 1621 762
* 10862 193
= 10863 221
= 10862 5
imp 10864 10865
all 10866
spec 229 10849 4021
spec 10867 10850 10868
spec 10861 1 10869
* 10855 1
* 10857 1
= 10871 10872
* 10855 421
= 10874 1
* 1013 9078
* 10850 69
* 1153 9079
= 10878 1
* 1013 112
* 1153 127
= 10881 1
* 1048 17
* 10883 5
* 10884 274
* 10880 17
* 10886 584
= 10887 1
* 5 9597
* 274 591
* 17 10890
* 5 10891
+ 10889 10892
* 10857 421
= 1 10894
= 10894 1
+ 274 10890
* 10897 6309
* 584 762
+ 584 10899
* 10900 9062
= 10901 1
* 274 6309
* 10890 6309
+ 10903 10904
* 584 9062
* 10899 9062
+ 10906 10907
= 10908 1
+ 10889 10904
* 17 9651
+ 10911 10907
+ 10911 1
= 10912 10913
= 10907 1
* 5 9052
* 274 10916
* 112 762
* 17 10918
* 584 10919
= 10920 1
* 274 9052
* 5 10922
* 584 10918
* 17 10924
= 10925 70
= 10924 1
* 9597 591
spec 9674 591 9675
* 9705 591
* 9708 762
* 1 762
= 10931 10932
refl 10930
law 10934
subst 10933 9705 9597 9714 10935
= 1 10931
* 9708 1
* 584 328
= 10938 10939
* 591 5
* 10941 1
* 591 59
= 10942 10943
all 10944
spec 86 274 4021
spec 10945 17 10946
spec 10940 591 10947
subst 10937 10930 10922 10948 10935
subst 10927 10930 10928 10936 10949
subst 10927 10928 10891 10929 10950
refl 10923
law 10952
subst 10926 10922 10891 10951 10953
* 275 9052
* 4926 1
* 17 4828
= 10956 10957
spec 9074 274 9075
spec 10958 9052 10959
* 4818 9052
* 4787 10918
* 1 10918
= 10962 10963
refl 10961
law 10965
subst 10964 4818 275 4832 10966
= 1 10962
* 4787 1
* 584 70
= 10969 10970
spec 10945 5 10946
spec 10971 9052 10972
subst 10968 10961 10917 10973 10966
subst 10921 10961 10955 10967 10974
subst 10921 10955 10923 10960 10975
subst 10921 10923 10892 10954 10976
* 591 6309
* 274 10978
* 762 9062
* 584 10980
= 10981 4828
= 10980 1
* 5 9198
* 762 112
* 17 10985
= 10986 70
* 762 1
= 10988 10932
spec 66 591 4021
spec 10989 17 10990
refl 10984
law 10992
subst 10987 9198 9052 10991 10993
* 830 17
* 17 762
* 10996 1
* 17 10988
= 10997 10998
spec 9074 591 9075
spec 10999 17 11000
* 10941 17
* 5097 112
= 11003 2401
spec 10989 5 10990
refl 11002
law 11006
subst 11004 10941 830 11005 11007
= 1 11003
* 5097 1
* 762 70
= 11010 11011
* 795 5
* 11013 1
* 795 59
= 11014 11015
all 11016
spec 86 591 4021
spec 11017 5 11018
spec 11012 17 11019
subst 11009 11002 10978 11020 11007
subst 10983 11002 10995 11008 11021
subst 10983 10995 10984 11001 11022
subst 10983 10984 10916 10994 11023
refl 10979
law 11025
subst 10982 10978 10916 11024 11026
* 10899 1
* 584 10988
= 11028 11029
spec 10945 591 10946
spec 11030 6309 11031
subst 10915 10979 10917 11027 11032
subst 10915 10917 10892 10977 11033
refl 10910
law 11035
subst 10914 10904 10892 11034 11036
+ 1 10907
= 10908 11038
= 10906 1
* 5 9705
* 17 9708
= 11042 70
refl 11041
law 11044
subst 11043 9705 9597 9714 11045
* 275 17
spec 10958 17 10959
* 4818 17
* 4787 112
= 11050 2401
refl 11049
law 11052
subst 11051 4818 275 4832 11053
= 1 11050
spec 10971 17 10972
subst 11055 11049 10903 11056 11053
subst 11040 11049 11047 11054 11057
subst 11040 11047 11041 11048 11058
subst 11040 11041 10889 11046 11059
refl 10905
law 11061
subst 11039 10903 10889 11060 11062
subst 10909 10910 10893 11037 11063
* 10900 1
+ 4828 11028
= 11065 11066
* 5269 1
+ 9183 59
= 11068 11069
all 11070
spec 80 274 4021
spec 11071 10890 11072
spec 11067 6309 11073
subst 10902 10905 10893 11064 11074
* 10897 69
* 10900 421
= 11077 11065
refl 11076
law 11079
subst 11078 69 6309 9084 11080
= 10894 9243
= 10857 1
* 274 9128
+ 51 762
* 584 11085
= 11086 1
* 274 51
+ 11088 10890
* 584 51
+ 11090 10899
+ 1 10899
= 11091 11092
spec 53 274 4021
refl 11089
law 11095
subst 11093 11088 274 11094 11096
* 584 231
+ 11090 4828
= 11098 11099
* 591 8
+ 10941 9183
= 11101 11102
all 11103
spec 74 274 4021
spec 11104 51 11105
spec 11100 591 11106
subst 11087 11089 10897 11097 11107
= 10857 4828
= 1013 1
+ 1 762
= 3860 11111
spec 15 591 4021
spec 11112 51 11113
= 1 3220
= 3220 1
s 6070
+ 762 0
s 11118
= 11119 193
add0 591
law 11121
refl 11117
law 11123
subst 11120 6070 591 11122 11124
addS 591 0
law 11126
subst 11116 11117 1048 11125 11127
refl 3062
law 11129
subst 11115 3062 1048 11128 11130
subst 11110 3062 9128 11114 11131
refl 10850
law 11133
subst 11109 1048 9128 11132 11134
subst 11083 11084 10897 11108 11135
refl 10877
law 11137
subst 11082 10850 10897 11136 11138
subst 10896 11076 10898 11081 11139
subst 10896 10898 10893 11075 11140
subst 10895 10877 10893 11141 11138
+ 6309 10916
* 11143 274
+ 9062 10919
* 11145 584
= 11146 1
* 6309 274
* 10916 274
+ 11148 11149
* 9062 584
* 10919 584
+ 11151 11152
= 11153 1
+ 10889 11149
+ 10911 11152
= 11156 10913
= 11152 1
* 9052 274
* 5 11159
* 10918 584
* 17 11161
= 11162 70
= 11161 1
* 591 274
* 17 11165
* 762 584
* 112 11167
= 11168 328
spec 10989 274 10990
refl 11166
law 11171
subst 11169 11165 10890 11170 11172
* 10918 1
* 112 10988
= 11174 11175
spec 9096 591 9097
spec 11176 274 11177
subst 11164 11166 10891 11173 11178
refl 11160
law 11180
subst 11163 11159 10891 11179 11181
* 10919 1
* 17 11174
= 11183 11184
spec 9074 9052 9075
spec 11185 274 11186
subst 11158 11160 10892 11182 11187
refl 11155
law 11189
subst 11157 11149 10892 11188 11190
+ 1 11152
= 11153 11192
spec 9070 274 9076
refl 11150
law 11195
subst 11193 11148 10889 11194 11196
subst 11154 11155 10893 11191 11197
* 11145 1
+ 9068 11183
= 11199 11200
* 112 127
+ 11202 5
* 11203 1
* 11202 1
+ 11205 59
= 11204 11206
all 11207
spec 80 6309 4021
spec 11208 10916 11209
spec 11201 274 11210
subst 11147 11150 10893 11198 11211
= 10887 4829
= 10886 1
* 9053 5
+ 112 10918
* 11216 17
= 11217 1
* 9052 5
+ 69 11219
* 10918 17
+ 421 11221
= 11222 1
+ 6309 11219
+ 9062 11221
= 11225 9064
= 11221 1
* 17 830
* 112 10996
= 11229 1
* 6309 591
spec 9070 591 9076
* 69 591
* 421 762
= 11234 10932
refl 11233
law 11236
subst 11235 69 6309 9084 11237
= 1 11234
spec 9091 591 9098
subst 11239 11233 11228 11240 11237
subst 11230 11233 11231 11238 11241
subst 11230 11231 10916 11232 11242
* 17 10941
* 112 5097
= 11245 328
refl 11244
law 11247
subst 11246 10941 830 11005 11248
spec 11176 5 11177
subst 11227 11244 11228 11249 11250
subst 11227 11228 10916 11243 11251
refl 11224
law 11253
subst 11226 11219 10916 11252 11254
+ 1 11221
= 11222 11256
refl 11220
law 11258
subst 11257 69 6309 9084 11259
subst 11223 11224 11143 11255 11260
* 11216 1
+ 328 11174
= 11262 11263
spec 9695 9052 9696
spec 11264 5 11265
subst 11218 11220 11143 11261 11266
= 10886 6286
= 10880 1
* 11085 112
= 11270 1
+ 9707 10985
= 11272 1
+ 112 10985
= 11274 113
refl 9272
law 11276
subst 11275 9198 9052 10991 11277
+ 1 10985
= 11272 11279
refl 9269
law 11281
subst 11280 6308 17 9720 11282
subst 11273 9272 9053 11278 11283
* 11085 1
+ 55 10988
= 11285 11286
spec 6320 591 6321
spec 11287 17 11288
subst 11271 9269 9053 11284 11289
= 10880 2401
refl 10883
law 11292
subst 11291 1048 9128 11132 11293
subst 11269 9266 9053 11290 11294
refl 10884
law 11296
subst 11268 10883 9053 11295 11297
subst 11214 11215 11143 11267 11298
refl 10885
law 11300
subst 11213 10884 11143 11299 11301
subst 10888 11144 10893 11212 11302
subst 10888 10893 10877 11142 11303
= 1 10887
* 1621 274
s 11306
+ 11307 1
= 11308 1699
imp 11309 89
all 11310
imp 11311 89
+ 1704 11306
= 17 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11320 89
imp 1696 11321
imp 11322 89
imp 11323 89
imp 254 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
* 1586 584
s 11333
+ 11334 1
= 11335 1770
imp 11336 89
all 11337
imp 11338 89
+ 1775 11333
= 17 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11339 11345
imp 11346 89
imp 11347 89
imp 1767 11348
imp 11349 89
imp 11350 89
imp 254 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
+ 1048 127
= 11360 1013
+ 2031 1
= 11362 1013
imp 11363 89
all 11364
imp 11365 89
= 274 0
imp 11366 11367
= 5092 1153
imp 11369 89
all 11370
imp 11371 89
= 5640 1267
= 1012 5754
imp 11374 89
all 11375
imp 11376 89
+ 5759 274
= 17 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11377 11383
imp 11384 89
imp 11385 89
imp 5751 11386
imp 11387 89
imp 11388 89
imp 254 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
* 59 795
= 11398 17
imp 11399 89
imp 1109 11400
imp 11401 89
imp 11402 89
imp 5676 11403
imp 11404 89
imp 11405 89
imp 11397 11406
imp 11407 89
imp 11408 89
imp 11373 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11372 11423
imp 11424 89
imp 11368 11425
imp 11426 89
+ 1697 1
= 11428 1153
imp 11429 89
all 11430
imp 11431 89
= 584 0
imp 11432 11433
= 5109 1621
imp 11435 89
all 11436
imp 11437 89
= 5742 1230
= 1012 5864
imp 11440 89
all 11441
imp 11442 89
+ 5869 274
= 17 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11443 11449
imp 11450 89
imp 11451 89
imp 5861 11452
imp 11453 89
imp 11454 89
imp 254 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
* 59 1004
= 11464 17
imp 11465 89
imp 1109 11466
imp 11467 89
imp 11468 89
imp 5779 11469
imp 11470 89
imp 11471 89
imp 11463 11472
imp 11473 89
imp 11474 89
imp 11439 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11438 11489
imp 11490 89
imp 11434 11491
imp 11492 89
+ 1013 274
= 11494 1153
* 1267 591
s 11496
+ 11497 1
= 11498 3498
imp 11499 89
all 11500
imp 11501 89
+ 3503 11496
= 17 11503
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 11502 11508
imp 11509 89
imp 11510 89
imp 3495 11511
imp 11512 89
imp 11513 89
imp 254 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
* 10880 1
* 11523 584
= 11524 10881
imp 10750 11525
imp 11359 11526
imp 11522 11527
imp 11495 11528
imp 11493 11529
+ 1768 1
= 11531 1621
imp 11532 89
all 11533
imp 11534 89
= 591 0
imp 11535 11536
= 5847 1586
imp 11538 89
all 11539
imp 11540 89
= 5852 3488
= 169 8936
imp 11543 89
all 11544
imp 11545 89
imp 11546 924
all 11547
all 11548
s 5744
* 11550 5
s 11551
= 1012 11552
imp 11553 89
all 11554
imp 11555 89
* 1 11552
+ 11557 274
= 17 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11556 11563
imp 11564 89
imp 11565 89
imp 11549 11566
imp 11567 89
imp 11568 89
imp 254 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
* 59 1145
= 11578 17
imp 11579 89
imp 1109 11580
imp 11581 89
imp 11582 89
imp 5889 11583
imp 11584 89
imp 11585 89
imp 11577 11586
imp 11587 89
imp 11588 89
imp 11542 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11541 11603
imp 11604 89
imp 11537 11605
imp 11606 89
+ 1153 584
= 11608 1621
* 1230 762
s 11610
+ 11611 1
= 11612 7059
imp 11613 89
all 11614
imp 11615 89
+ 7064 11610
= 17 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 89
imp 7056 11625
imp 11626 89
imp 11627 89
imp 254 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
* 59 591
= 11637 11306
imp 10284 11638
imp 3523 11639
imp 11636 11640
imp 11609 11641
imp 11607 11642
all 11643
+ 3496 1
= 11645 1586
imp 11646 89
all 11647
imp 11648 89
= 762 0
imp 11649 11650
= 8718 1267
imp 11652 89
all 11653
imp 11654 89
+ 3488 112
= 11656 5389
s 8818
= 169 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 924
all 11663
all 11664
s 5854
* 11666 5
s 11667
= 1012 11668
imp 11669 89
all 11670
imp 11671 89
* 1 11668
+ 11673 274
= 17 11674
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 11672 11679
imp 11680 89
imp 11681 89
imp 11665 11682
imp 11683 89
imp 11684 89
imp 254 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
= 634 11552
imp 11694 89
all 11695
imp 11696 89
+ 11557 127
= 17 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11697 11703
imp 11704 89
imp 11705 89
imp 11549 11706
imp 11707 89
imp 11708 89
imp 254 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
* 59 1266
= 11718 17
imp 11719 89
imp 1109 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11725 89
imp 11693 11726
imp 11727 89
imp 11728 89
imp 11657 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11655 11743
imp 11744 89
imp 11651 11745
imp 11746 89
+ 1621 591
= 11748 1586
= 1012 5651
imp 11750 89
all 11751
imp 11752 89
+ 5656 274
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11761 89
imp 5648 11762
imp 11763 89
imp 11764 89
imp 254 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 10806 1296
imp 7084 11774
imp 11773 11775
imp 11749 11776
imp 11747 11777
all 11778
all 11779
+ 7057 1
= 11781 1267
imp 11782 89
all 11783
imp 11784 89
= 795 0
imp 11785 11786
= 8805 1230
imp 11788 89
all 11789
imp 11790 89
+ 5389 112
= 11792 5495
s 8928
= 169 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 924
all 11799
all 11800
s 8936
* 11802 5
s 11803
= 1012 11804
imp 11805 89
all 11806
imp 11807 89
* 1 11804
+ 11809 274
= 17 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
imp 11817 89
imp 11801 11818
imp 11819 89
imp 11820 89
imp 254 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
= 634 11668
imp 11830 89
all 11831
imp 11832 89
+ 11673 127
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11841 89
imp 11665 11842
imp 11843 89
imp 11844 89
imp 254 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
* 59 1229
= 11854 17
imp 11855 89
imp 1109 11856
imp 11857 89
imp 11858 89
imp 11853 11859
imp 11860 89
imp 11861 89
imp 11829 11862
imp 11863 89
imp 11864 89
imp 11793 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11791 11879
imp 11880 89
imp 11787 11881
imp 11882 89
imp 1109 11399
imp 5676 11884
imp 11397 11885
imp 11373 11886
imp 11883 11887
all 11888
all 11889
all 11890
+ 5649 1
= 11892 1230
imp 11893 89
all 11894
imp 11895 89
imp 11896 1212
= 8917 3488
imp 11898 89
all 11899
imp 11900 89
+ 5495 112
= 11902 5744
v n22
s 11904
= 169 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 924
all 11910
all 11911
s 11658
* 11913 5
s 11914
= 1012 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 274
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
imp 11928 89
imp 11912 11929
imp 11930 89
imp 11931 89
imp 254 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
= 634 11804
imp 11941 89
all 11942
imp 11943 89
+ 11809 127
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11944 11950
imp 11951 89
imp 11952 89
imp 11801 11953
imp 11954 89
imp 11955 89
imp 254 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 1300
imp 11965 89
imp 11966 89
imp 11940 11967
imp 11968 89
imp 11969 89
imp 11903 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11901 11984
imp 11985 89
imp 11897 11986
imp 11987 89
imp 5779 1553
imp 11463 11989
imp 11439 11990
imp 11988 11991
all 11992
all 11993
all 11994
all 11995
+ 5752 1
= 11997 584
imp 11998 89
all 11999
imp 12000 89
imp 12001 1212
= 1214 5389
imp 12003 89
all 12004
imp 12005 89
= 1219 5854
v n23
s 12008
= 169 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 924
all 12014
all 12015
s 11794
* 12017 5
s 12018
= 1012 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 274
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
imp 12032 89
imp 12016 12033
imp 12034 89
imp 12035 89
imp 254 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 1303
imp 12045 89
imp 12046 89
imp 12007 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12006 12061
imp 12062 89
imp 12002 12063
imp 12064 89
= 1143 3488
imp 11577 1554
imp 12066 12067
imp 12065 12068
all 12069
all 12070
all 12071
all 12072
all 12073
spec 1563 1013 4021
spec 12074 1048 12075
spec 11996 274 12076
spec 11891 127 12077
spec 11780 10880 12078
spec 11644 10883 12079
spec 11530 5 12080
mp 11427 12081 4021
= 11494 1
+ 591 127
s 12084
+ 762 274
s 12086
= 12087 193
refl 12085
law 12089
subst 12088 12084 762 4021 12090
+ 127 591
+ 51 12092
= 1 12087
= 12087 1
+ 12092 51
+ 274 762
+ 12097 51
= 12098 1
+ 127 9128
spec 7351 591 7357
+ 127 3062
+ 274 3220
= 12103 2248
refl 12102
law 12105
subst 12104 3062 9128 11114 12106
+ 12097 1
+ 274 3860
= 12108 12109
+ 5259 1
= 12111 7352
all 12112
spec 23 127 4021
spec 12113 591 12114
spec 12110 51 12115
subst 12099 12102 12100 12107 12116
subst 12099 12100 12093 12101 12117
s 12092
= 1 12098
+ 12092 0
s 12121
+ 12097 0
s 12123
= 12124 193
add0 12092
law 12126
refl 12122
law 12128
subst 12125 12121 12092 12127 12129
addS 12092 0
law 12131
subst 12099 12122 12119 12130 12132
refl 12096
law 12134
subst 12120 12096 12119 12133 12135
spec 11112 127 11113
subst 12088 12084 12092 12137 12090
subst 12095 12119 12096 12136 12138
subst 12095 12096 12093 12118 12139
subst 12094 12085 12093 12140 12090
+ 9128 127
+ 11085 274
= 12143 1
+ 51 12084
+ 51 12086
= 12146 231
refl 12145
law 12148
subst 12147 12084 12092 12137 12149
+ 11085 1
+ 51 3860
= 12151 12152
+ 6300 1
+ 51 8
= 12154 12155
all 12156
spec 23 51 4021
spec 12157 591 12158
spec 12153 127 12159
subst 12144 12145 12093 12150 12160
= 11494 7342
refl 11360
law 12163
subst 12162 1048 9128 11132 12164
subst 12083 12142 12093 12161 12165
subst 12083 12093 12085 12141 12166
subst 12083 12085 1013 12091 12167
mp 11361 12082 12168
= 3330 1588
imp 12170 89
all 12171
imp 12172 89
+ 1593 584
= 17 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12173 12179
imp 12180 89
imp 12181 89
imp 1585 12182
imp 12183 89
imp 12184 89
imp 254 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
= 737 1269
imp 12194 89
all 12195
imp 12196 89
+ 1274 112
= 17 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 12197 12203
imp 12204 89
imp 12205 89
imp 1265 12206
imp 12207 89
imp 12208 89
imp 254 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
* 1267 112
s 12218
+ 12219 1
= 12220 3498
imp 12221 89
all 12222
imp 12223 89
+ 3503 12218
= 17 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12224 12230
imp 12231 89
imp 12232 89
imp 3495 12233
imp 12234 89
imp 12235 89
imp 254 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12217 12244
spec 984 762 4021
spec 12245 112 12246
mp 12193 12247 4021
mp 11359 12169 12248
= 737 1588
imp 12250 89
all 12251
imp 12252 89
+ 1593 112
= 17 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12253 12259
imp 12260 89
imp 12261 89
imp 1585 12262
imp 12263 89
imp 12264 89
imp 254 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
* 1586 112
s 12274
+ 12275 1
= 12276 1770
imp 12277 89
all 12278
imp 12279 89
+ 1775 12274
= 17 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12280 12286
imp 12287 89
imp 12288 89
imp 1767 12289
imp 12290 89
imp 12291 89
imp 254 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12273 12300
spec 984 591 4021
spec 12301 17 12302
mp 1906 12303 4021
mp 11332 12249 12304
mp 1075 12305 4021
subst 11305 10885 10880 12306 11301
subst 10882 10885 10877 11304 12307
* 1153 1
= 10878 12309
= 12084 762
imp 8134 11433
imp 3901 11469
imp 12313 89
imp 12314 89
imp 8164 12315
imp 12316 89
imp 12317 89
imp 8140 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 8139 12332
imp 12333 89
imp 12312 12334
imp 12335 89
imp 8646 11536
imp 5416 11583
imp 12338 89
imp 12339 89
imp 8235 12340
imp 12341 89
imp 12342 89
imp 8652 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 8651 12357
imp 12358 89
imp 12337 12359
imp 12360 89
= 12086 795
= 1207 1269
imp 12363 89
all 12364
imp 12365 89
+ 1274 591
= 17 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 89
imp 1265 12375
imp 12376 89
imp 12377 89
imp 254 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
* 328 591
= 12387 127
imp 10750 12388
imp 12193 12389
imp 12386 12390
imp 12362 12391
imp 12361 12392
imp 8722 11650
imp 5522 11723
imp 12395 89
imp 12396 89
imp 8763 12397
imp 12398 89
imp 12399 89
imp 8728 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 8727 12414
imp 12415 89
imp 12394 12416
imp 12417 89
+ 795 584
= 12419 1004
= 5092 1232
imp 12421 89
all 12422
imp 12423 89
+ 1237 762
= 17 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 89
imp 1228 12433
imp 12434 89
imp 12435 89
imp 254 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
= 1295 274
imp 10284 12445
imp 1294 12446
imp 12444 12447
imp 12420 12448
imp 12418 12449
all 12450
imp 8809 11786
imp 8876 11859
imp 12453 89
imp 12454 89
imp 8852 12455
imp 12456 89
imp 12457 89
imp 8817 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 8815 12472
imp 12473 89
imp 12452 12474
imp 12475 89
+ 1004 591
= 12477 1145
imp 10806 11399
imp 2786 12479
imp 8094 12480
imp 12478 12481
imp 12476 12482
all 12483
all 12484
= 8917 1266
imp 12486 89
all 12487
imp 12488 89
= 1004 0
imp 12489 12490
+ 1266 1
= 12492 1229
imp 12493 89
all 12494
imp 12495 89
+ 1221 112
= 12497 3867
= 634 8827
imp 12499 89
all 12500
imp 12501 89
+ 8832 127
= 17 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12502 12508
imp 12509 89
imp 12510 89
imp 8825 12511
imp 12512 89
imp 12513 89
imp 254 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
* 59 1258
= 12523 17
imp 12524 89
imp 1109 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
imp 12530 89
imp 8963 12531
imp 12532 89
imp 12533 89
imp 12498 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12496 12548
imp 12549 89
imp 12491 12550
imp 12551 89
imp 1109 11465
imp 3901 12553
imp 8164 12554
imp 8140 12555
imp 12552 12556
all 12557
all 12558
all 12559
+ 3488 1
= 12561 1229
imp 12562 89
all 12563
imp 12564 89
imp 12565 1212
+ 1229 1
= 12567 1258
imp 12568 89
all 12569
imp 12570 89
+ 3867 112
= 12572 5381
= 169 11904
imp 12574 89
all 12575
imp 12576 89
imp 12577 924
all 12578
all 12579
* 11658 5
s 12581
= 1012 12582
imp 12583 89
all 12584
imp 12585 89
* 1 12582
+ 12587 274
= 17 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12586 12593
imp 12594 89
imp 12595 89
imp 12580 12596
imp 12597 89
imp 12598 89
imp 254 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
= 634 8938
imp 12608 89
all 12609
imp 12610 89
+ 8943 127
= 17 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12611 12617
imp 12618 89
imp 12619 89
imp 8935 12620
imp 12621 89
imp 12622 89
imp 254 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 1300
imp 12632 89
imp 12633 89
imp 12607 12634
imp 12635 89
imp 12636 89
imp 12573 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12571 12651
imp 12652 89
imp 12566 12653
imp 12654 89
imp 5416 1553
imp 8235 12656
imp 8652 12657
imp 12655 12658
all 12659
all 12660
all 12661
all 12662
+ 5389 1
= 12664 584
imp 12665 89
all 12666
imp 12667 89
imp 12668 1212
= 1214 1221
imp 12670 89
all 12671
imp 12672 89
= 1219 5487
= 169 12008
imp 12675 89
all 12676
imp 12677 89
imp 12678 924
all 12679
all 12680
* 11794 5
s 12682
= 1012 12683
imp 12684 89
all 12685
imp 12686 89
* 1 12683
+ 12688 274
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12687 12694
imp 12695 89
imp 12696 89
imp 12681 12697
imp 12698 89
imp 12699 89
imp 254 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 1303
imp 12709 89
imp 12710 89
imp 12674 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12673 12725
imp 12726 89
imp 12669 12727
imp 12728 89
= 1143 1258
imp 8763 1554
imp 12730 12731
imp 12729 12732
all 12733
all 12734
all 12735
all 12736
all 12737
spec 1563 762 4021
spec 12738 591 12739
spec 12663 584 12740
spec 12560 127 12741
spec 12485 112 12742
spec 12451 17 12743
spec 12393 5 12744
mp 12336 12745 4021
mp 12311 12746 4021
mp 12193 12747 4021
mp 1906 12748 4021
mp 1075 12749 4021
refl 10876
law 12751
subst 12310 9078 112 12750 12752
subst 10879 10880 10877 12308 12753
* 17 10899
* 5 12755
+ 9046 12756
= 1 10878
* 11085 9046
+ 51 795
* 112 591
* 17 12761
* 12760 12762
= 12763 1
* 51 9046
* 762 9046
+ 12765 12766
* 51 12762
* 795 12762
+ 12768 12769
= 12770 1
+ 9046 12766
+ 12762 12769
+ 12762 1
= 12773 12774
= 12769 1
* 762 4926
* 5 12777
* 795 12761
* 17 12779
= 12780 70
= 12779 1
* 17 11167
* 795 591
* 112 12784
= 12785 328
* 795 1
* 1 795
= 12787 12788
spec 66 762 4021
spec 12789 584 12790
refl 12783
law 12792
subst 12786 11167 10899 12791 12793
* 10996 584
* 112 795
* 12796 1
* 112 12787
= 12797 12798
spec 9096 762 9097
spec 12799 584 12800
* 5097 584
* 795 112
* 12803 591
= 12804 9080
spec 12789 17 12790
refl 12802
law 12807
subst 12805 5097 10996 12806 12808
= 1 12804
* 12803 1
* 795 328
= 12811 12812
* 1004 5
* 12814 1
* 1004 59
= 12815 12816
all 12817
spec 86 762 4021
spec 12818 17 12819
spec 12813 584 12820
subst 12810 12802 12777 12821 12808
subst 12782 12802 12795 12809 12822
subst 12782 12795 12783 12801 12823
subst 12782 12783 12755 12794 12824
refl 12778
law 12826
subst 12781 12777 12755 12825 12827
* 2371 4926
* 17 795
* 12830 1
* 17 12787
= 12831 12832
spec 9074 762 9075
spec 12833 4926 12834
* 9209 4926
* 5114 12761
* 1 12761
= 12837 12838
spec 12789 5 12790
refl 12836
law 12841
subst 12839 9209 2371 12840 12842
= 1 12837
* 5114 1
* 795 70
= 12845 12846
spec 12818 5 12819
spec 12847 4926 12848
subst 12844 12836 12766 12849 12842
subst 12776 12836 12829 12843 12850
subst 12776 12829 12778 12835 12851
subst 12776 12778 12756 12828 12852
refl 12772
law 12854
subst 12775 12766 12756 12853 12855
+ 1 12769
= 12770 12857
spec 56 9046 4021
refl 12767
law 12860
subst 12858 12765 9046 12859 12861
subst 12771 12772 12757 12856 12862
* 12760 1
+ 55 12787
= 12864 12865
spec 6320 762 6321
spec 12866 9046 12867
subst 12764 12767 12757 12863 12868
* 11085 9078
* 12760 9079
= 12871 12864
= 9079 1
subst 12873 9067 9046 9077 9087
refl 12870
law 12875
subst 12872 9078 9046 12874 12876
* 1 9079
= 10878 12878
= 1153 1
+ 1 795
= 5374 12881
spec 15 762 4021
spec 12882 51 12883
= 1 3109
= 3109 1
+ 795 0
s 12887
= 12888 193
add0 762
law 12890
refl 11119
law 12892
subst 12889 11118 762 12891 12893
addS 762 0
law 12895
subst 12886 11119 1013 12894 12896
refl 3220
law 12898
subst 12885 3220 1013 12897 12899
subst 12880 3220 11085 12884 12900
subst 12879 1013 11085 12901 12752
subst 10879 12870 12759 12877 12902
subst 10879 12759 12757 12869 12903
subst 12758 10876 12757 12904 12752
* 10900 6309
* 591 795
+ 591 12907
* 12908 9062
= 12909 1
* 10899 6309
+ 9170 12911
* 12907 9062
+ 9173 12913
= 12914 1
+ 9046 12911
+ 12762 12913
= 12917 12774
= 12913 1
* 5 10996
* 584 12920
* 17 12796
* 591 12922
= 12923 1
* 584 10996
* 5 12925
* 591 12796
* 17 12927
= 12928 70
= 12927 1
* 4926 762
* 12761 1
* 112 9183
= 12932 12933
spec 9096 584 9097
spec 12934 762 12935
* 4787 762
* 4798 795
= 12938 12788
refl 12937
law 12940
subst 12939 4787 4926 9186 12941
= 1 12938
* 4798 1
* 591 328
= 12944 12945
spec 9213 17 9214
spec 12946 762 12947
subst 12943 12937 12925 12948 12941
subst 12930 12937 12931 12942 12949
subst 12930 12931 12755 12936 12950
refl 12926
law 12952
subst 12929 12925 12755 12951 12953
* 2327 10996
spec 9193 10996 9194
* 9196 10996
* 9198 12796
* 1 12796
= 12958 12959
refl 12957
law 12961
subst 12960 9196 2327 9201 12962
= 1 12958
spec 9208 10996 9215
subst 12964 12957 12921 12965 12962
subst 12924 12957 12955 12963 12966
subst 12924 12955 12926 12956 12967
subst 12924 12926 12756 12954 12968
* 762 6309
* 584 12970
* 795 9062
* 591 12972
= 12973 9183
= 12972 1
* 5 5097
* 17 12803
= 12977 70
refl 12976
law 12979
subst 12978 5097 10996 12806 12980
* 2371 17
spec 12833 17 12834
* 9209 17
* 5114 112
= 12985 2401
refl 12984
law 12987
subst 12986 9209 2371 12840 12988
= 1 12985
spec 12847 17 12848
subst 12990 12984 12970 12991 12988
subst 12975 12984 12982 12989 12992
subst 12975 12982 12976 12983 12993
subst 12975 12976 12920 12981 12994
refl 12971
law 12996
subst 12974 12970 12920 12995 12997
* 12907 1
* 591 12787
= 12999 13000
spec 9213 762 9214
spec 13001 6309 13002
subst 12919 12971 12921 12998 13003
subst 12919 12921 12756 12969 13004
refl 12916
law 13006
subst 12918 12911 12756 13005 13007
+ 1 12913
= 12914 13009
refl 12912
law 13011
subst 13010 9170 9046 9220 13012
subst 12915 12916 12757 13008 13013
* 12908 1
+ 9183 12999
= 13015 13016
+ 762 5
* 13018 1
+ 10988 59
= 13019 13020
all 13021
spec 80 584 4021
spec 13022 10899 13023
spec 13017 6309 13024
subst 12910 12912 12757 13014 13025
* 10900 69
* 12908 421
= 13028 13015
refl 13027
law 13030
subst 13029 69 6309 9084 13031
= 10874 9243
= 10855 1
* 11085 584
* 12760 591
= 13036 1
* 51 584
+ 13038 11167
* 51 591
+ 13040 12784
= 13041 1
+ 584 11167
+ 591 12784
= 13044 2756
refl 13043
law 13046
subst 13045 11167 10899 12791 13047
+ 1 12784
= 13041 13049
spec 56 584 4021
refl 13039
law 13052
subst 13050 13038 584 13051 13053
subst 13042 13043 10900 13048 13054
spec 12866 584 12867
subst 13037 13039 10900 13055 13056
= 10855 9080
refl 10849
law 13059
subst 13058 1013 11085 12901 13060
subst 13034 13035 10900 13057 13061
* 10849 69
refl 13063
law 13064
subst 13033 10849 10900 13062 13065
subst 10875 13027 12906 13032 13066
subst 10875 12906 12757 13026 13067
subst 10875 12757 10876 12905 13068
subst 10875 10876 10877 12754 13069
subst 10873 69 193 4021 13070
mp 10854 10870 13071
mp 10851 4021 13072
intro 13073
gen 13074
mp 10765 10848 13075
intro 13076
dne 13077
mp 10762 4021 13078
intro 13079
gen 13080
mp 8425 8426 13081
intro 13082
dne 13083
mp 10759 4021 13084
intro 13085
gen 13086
mp 10752 10753 13087
intro 13088
dne 13089
mp 10756 4021 13090
intro 13091
gen 13092
mp 10752 10753 13093
intro 13094
dne 13095
mp 10739 4021 13096
intro 13097
gen 13098
mp 1879 10738 13099
intro 13100
dne 13101
mp 3039 4021 13102
intro 13103
= 643 10350
= 1 17
imp 2564 191
imp 1570 13107
imp 4814 191
= 25 584
imp 13110 89
all 13111
imp 13112 89
= 1143 795
imp 3364 1845
imp 13115 89
imp 13116 89
imp 13114 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13113 13131
imp 13132 89
imp 13109 13133
imp 13134 89
imp 13135 191
imp 4814 13136
all 13137
spec 1870 112 4021
spec 13138 17 13139
spec 13108 5 13140
mp 1875 13141 4021
mp 1954 13142 4021
refl 5
law 13144
subst 13106 5 0 13143 13145
* 633 0
= 13147 10424
imp 10423 191
imp 1758 13149
= 10450 17
imp 13151 89
all 13152
imp 13153 89
imp 13154 191
= 25 861
imp 13156 89
all 13157
imp 13158 89
= 1143 1153
imp 10484 1845
imp 13161 89
imp 13162 89
imp 13160 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13159 13177
imp 13178 89
imp 13155 13179
imp 13180 89
imp 13181 191
imp 13154 13182
all 13183
spec 1870 373 4021
spec 13184 168 13185
spec 13150 1 13186
= 1754 6
imp 13188 89
all 13189
imp 13190 89
imp 4062 13191
spec 175 373 4021
spec 13192 17 13193
mp 1875 13194 4021
mp 2087 13187 13195
mp 3036 13196 4021
subst 6069 1 0 13197 6106
= 13147 1
* 0 168
* 0 373
= 1 13201
= 13201 1
* 0 7954
spec 49 7954 4021
= 13201 48
refl 13200
law 13207
subst 13206 168 7954 7995 13208
subst 13203 13204 0 13205 13209
subst 13202 13200 0 13210 13208
* 4074 0
mul0 4074
law 13213
= 13147 8022
* 373 0
refl 13216
law 13217
subst 13215 373 4074 4097 13218
subst 13199 13212 0 13214 13219
subst 13199 0 13200 13211 13220
subst 13148 0 1 13198 13221
subst 13105 0 5 13146 13222
mp 3039 4021 13223
intro 13224
mp 10733 13104 13225
intro 13226
dne 13227
intro 13228
intro 13229
gen 13230
gen 13231
gen 13232
gen 13233
mp 3045 10732 13234
intro 13235
imp 565 316
= 113 51
imp 13238 89
all 13239
imp 13240 89
imp 13241 191
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
all 13246
= 25 127
imp 13248 89
all 13249
imp 13250 89
imp 13251 351
= 128 17
imp 13253 89
all 13254
imp 13255 89
imp 13256 191
imp 13257 89
imp 13252 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
spec 998 5 4021
spec 13263 51 13264
= 5 51
= 737 0
imp 13267 89
all 13268
imp 13269 89
imp 13270 191
= 2 112
imp 13272 89
all 13273
imp 13274 89
= 1343 584
imp 1180 2585
imp 13277 89
imp 13278 89
imp 13276 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13275 13293
imp 13294 89
imp 13271 13295
imp 13296 89
imp 13297 2890
imp 13298 89
imp 13299 89
imp 1392 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
spec 2619 1 4021
spec 2618 5 13309
= 231 4084
imp 13311 89
all 13312
imp 13313 89
= 231 7981
imp 13314 13315
+ 4084 1
= 13317 51
imp 13318 89
all 13319
imp 13320 89
imp 13321 191
imp 13322 89
imp 13316 13323
imp 13324 89
imp 6048 2890
imp 13326 89
imp 13327 89
imp 1392 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 6089 2528
imp 13337 89
imp 13338 89
imp 1392 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 2959 89
all 13348
imp 13349 89
imp 13350 13311
+ 2958 1
= 13352 51
imp 13353 89
all 13354
imp 13355 89
imp 13356 191
imp 13357 89
imp 13351 13358
imp 13359 89
imp 13297 2528
imp 13361 89
imp 13362 89
imp 1392 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13360 13371
imp 13347 13372
= 231 11118
imp 13374 89
all 13375
imp 13376 89
imp 13377 6071
+ 11118 1
= 13379 51
imp 13380 89
all 13381
imp 13382 89
imp 13383 191
imp 13384 89
imp 13378 13385
imp 13386 89
imp 13387 2995
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 2890
imp 13393 89
imp 13394 89
imp 1392 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 2969 13308
imp 13403 13404
all 13405
= 231 12419
imp 13407 89
all 13408
imp 13409 89
= 231 12086
imp 13410 13411
+ 12419 1
= 13413 51
imp 13414 89
all 13415
imp 13416 89
imp 13417 191
imp 13418 89
imp 13412 13419
imp 13420 89
imp 13421 2883
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 2890
imp 13427 89
imp 13428 89
imp 1075 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
= 231 1881
imp 13438 89
all 13439
imp 13440 89
+ 274 17
= 231 13442
imp 13441 13443
+ 1881 1
= 13445 51
imp 13446 89
all 13447
imp 13448 89
imp 13449 191
imp 13450 89
imp 13444 13451
imp 13452 89
imp 13453 2946
imp 13437 13454
all 13455
all 13456
spec 2951 17 4021
spec 13457 0 13458
spec 13406 5 13459
spec 13373 1 13460
mp 13336 13461 4021
imp 235 7518
= 8 51
imp 13464 89
all 13465
imp 13466 89
imp 13467 1571
imp 13468 89
imp 13463 13469
imp 13470 89
= 1 4084
refl 7981
law 13473
subst 13472 7981 17 7985 13474
subst 13471 17 7981 13475 4021
mp 13325 13462 13476
mp 13308 13310 13477
mp 13266 4021 13478
intro 13479
gen 13480
mp 13247 13265 13481
intro 13482
dne 13483
intro 13484
gen 13485
gen 13486
mp 3014 13236 13487
intro 13488
= 634 584
imp 13490 89
all 13491
imp 13492 89
imp 13493 191
= 1214 127
imp 13495 89
all 13496
imp 13497 89
= 1219 591
imp 1906 2505
imp 13500 89
imp 13501 89
imp 13499 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13498 13516
imp 13517 89
imp 13494 13518
imp 13519 89
imp 13520 2528
imp 13521 89
imp 13522 89
imp 1204 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 2888 89
all 13532
imp 7301 2192
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
spec 2201 127 4021
spec 13541 112 13542
= 1012 591
imp 13544 89
all 13545
imp 13546 89
imp 13547 191
= 2756 274
imp 13549 89
all 13550
imp 13551 89
= 2761 762
imp 1613 6634
imp 13554 89
imp 13555 89
imp 13553 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13552 13570
imp 13571 89
imp 13548 13572
imp 13573 89
imp 13574 5811
imp 13575 89
imp 13576 89
imp 1930 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
= 127 70
imp 13586 89
imp 13520 13587
imp 13588 89
imp 13589 89
imp 1040 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
spec 13583 5 4021
spec 13593 1 4021
mp 1075 4021 4021
= 7954 1796
imp 2231 13599
imp 2238 2655
imp 13601 89
imp 13600 13602
imp 13603 89
imp 2754 2655
imp 1368 9295
imp 13606 89
imp 13607 89
imp 2762 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 2760 13622
imp 13623 89
imp 13605 13624
imp 13625 89
imp 13626 89
imp 2750 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 2848 2882
imp 13632 13633
imp 3858 2655
imp 3901 2663
imp 13636 89
imp 13637 89
imp 1368 13638
imp 13639 89
imp 13640 89
imp 3866 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 3864 13655
imp 13656 89
imp 13635 13657
imp 13658 89
imp 13659 89
imp 4732 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 2750 2810
imp 13665 13666
all 13667
+ 1004 127
= 231 13669
imp 13670 89
all 13671
imp 13672 89
= 231 1219
imp 13673 13674
+ 13669 1
= 13676 51
imp 13677 89
all 13678
imp 13679 89
imp 13680 191
imp 13681 89
imp 13675 13682
imp 13683 89
imp 13684 2688
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13674 89
all 13690
imp 13691 89
= 231 5969
imp 13692 13693
+ 1219 1
= 13695 51
imp 13696 89
all 13697
imp 13698 89
imp 13699 191
imp 13700 89
imp 13694 13701
imp 13702 89
imp 13703 2191
imp 13689 13704
all 13705
all 13706
spec 2698 274 4021
spec 13707 127 13708
spec 13668 1 13709
spec 13634 17 13710
mp 2888 13711 4021
mp 13604 13712 4021
mp 2935 4021 13713
imp 4737 5811
imp 13715 89
imp 13716 89
imp 1930 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 5446 8678
imp 13726 89
imp 13727 89
imp 1648 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 2816 13586
imp 1040 13737
imp 13736 13738
imp 5552 8789
imp 13740 89
imp 13741 89
imp 2278 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 4737 5810
imp 1930 13751
imp 13750 13752
all 13753
= 231 7563
imp 13755 89
all 13756
imp 13757 89
imp 13758 5461
+ 7563 1
= 13760 51
imp 13761 89
all 13762
imp 13763 89
imp 13764 191
imp 13765 89
imp 13759 13766
imp 13767 89
= 7 1145
imp 13769 89
all 13770
imp 13771 89
imp 13772 1571
= 8811 5
imp 13774 89
all 13775
imp 13776 89
= 8816 127
imp 8876 1654
imp 13779 89
imp 13780 89
imp 1368 13781
imp 13782 89
imp 13783 89
imp 13778 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13777 13798
imp 13799 89
imp 13773 13800
imp 13801 89
imp 13802 89
imp 13768 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 2528
imp 13809 89
imp 13810 89
imp 1294 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 5446 2309
imp 1648 13820
imp 13819 13821
all 13822
all 13823
+ 1229 591
= 231 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 5568
+ 13825 1
= 13831 51
imp 13832 89
all 13833
imp 13834 89
imp 13835 191
imp 13836 89
imp 13830 13837
imp 13838 89
imp 13839 2811
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 2528
imp 13845 89
imp 13846 89
imp 1204 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 5573 89
all 13856
imp 13857 89
imp 13858 13670
+ 5572 1
= 13860 51
imp 13861 89
all 13862
imp 13863 89
imp 13864 191
imp 13865 89
imp 13859 13866
imp 13867 89
imp 13868 2303
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 2309
imp 2226 13874
imp 13855 13875
all 13876
all 13877
all 13878
spec 2834 274 4021
spec 13879 127 13880
spec 13824 112 13881
spec 13754 5 13882
spec 13739 1 13883
mp 13725 13884 4021
mp 1075 13885 4021
mp 2888 13886 4021
mp 2889 13714 13887
intro 13888
mp 2937 13598 13889
intro 13890
mp 2940 13597 13891
intro 13892
mp 13595 13596 13893
intro 13894
mp 13585 4021 13895
intro 13896
gen 13897
mp 13533 13543 13898
intro 13899
dne 13900
mp 13531 4021 13901
intro 13902
gen 13903
mp 8425 8426 13904
intro 13905
dne 13906
intro 13907
intro 13908
gen 13909
gen 13910
gen 13911
gen 13912
mp 2952 13489 13913
intro 13914
= 112 69
= 127 421
* 127 112
= 64 13918
= 3330 1015
imp 13920 89
all 13921
imp 13922 89
+ 1020 584
= 17 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 89
imp 1011 13932
imp 13933 89
imp 13934 89
imp 254 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 10284 6065
imp 1180 13944
imp 10806 104
imp 1648 13946
all 13947
spec 1551 274 4021
spec 13948 5 13949
spec 13945 112 13950
mp 1204 13951 4021
mp 13943 13952 4021
subst 13106 5 112 13953 13145
= 9116 13918
= 112 0
imp 2754 13956
= 11637 17
imp 13958 89
imp 1109 13959
imp 13960 89
imp 13961 89
imp 2786 13962
imp 13963 89
imp 13964 89
imp 1368 13965
imp 13966 89
imp 13967 89
imp 2762 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 2760 13982
imp 13983 89
imp 13957 13984
imp 13985 89
imp 13986 89
imp 2750 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 4737 104
imp 13665 13993
imp 5372 2655
imp 5416 2663
imp 13996 89
imp 13997 89
imp 1368 13998
imp 13999 89
imp 14000 89
imp 5380 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 5378 14015
imp 14016 89
imp 13995 14017
imp 14018 89
imp 14019 89
imp 5368 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 5446 104
imp 14025 14026
all 14027
+ 1145 127
= 231 14029
imp 14030 89
all 14031
imp 14032 89
= 231 2761
imp 14033 14034
+ 14029 1
= 14036 51
imp 14037 89
all 14038
imp 14039 89
imp 14040 191
imp 14041 89
imp 14035 14042
imp 14043 89
imp 14044 2688
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14044 2722
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14054 104
imp 14049 14055
all 14056
all 14057
spec 2732 584 4021
spec 14058 274 14059
spec 14028 1 14060
spec 13994 17 14061
mp 2816 14062 4021
mp 13992 14063 4021
subst 6069 1 17 14064 6106
refl 421
law 14066
subst 13955 17 1 14065 14067
subst 13919 112 5 13954 14068
subst 8590 59 421 14069 4021
intro 14070
mp 2527 4021 4021
intro 14072
intro 14073
mp 2817 4021 14074
intro 14075
dne 14076
mp 2527 14071 14077
intro 14078
mp 2816 4021 4021
intro 14080
intro 14081
mp 2817 4021 14082
intro 14083
dne 14084
mp 2816 14079 14085
intro 14086
mp 2818 4021 4021
intro 14088
intro 14089
mp 2820 4021 14090
intro 14091
dne 14092
mp 2818 14087 14093
intro 14094
mp 1204 4021 4021
intro 14096
intro 14097
mp 2820 4021 14098
intro 14099
dne 14100
mp 1204 14095 14101
intro 14102
mp 2821 14103 4021
mp 13917 4021 14104
intro 14105
gen 14106
mp 2823 4021 14107
intro 14108
dne 14109
mp 13916 4021 14110
intro 14111
gen 14112
mp 2826 4021 14113
intro 14114
dne 14115
intro 14116
intro 14117
intro 14118
gen 14119
gen 14120
gen 14121
gen 14122
gen 14123
mp 2835 13915 14124
intro 14125
imp 583 13956
= 2253 274
imp 2278 13962
imp 14129 89
imp 14130 89
imp 1040 14131
imp 14132 89
imp 14133 89
imp 14128 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 8368 14148
imp 14149 89
imp 14127 14150
imp 14151 89
imp 583 191
imp 1040 2914
imp 14154 89
imp 14155 89
imp 14128 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 8368 14170
imp 14171 89
imp 14153 14172
imp 14173 89
imp 14174 6281
imp 14152 14175
imp 6368 1571
imp 1180 2861
imp 14178 89
imp 14179 89
imp 6374 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 6373 14194
imp 14195 89
imp 14177 14196
imp 14197 89
imp 6395 104
imp 14198 14199
all 14200
spec 1984 1 4021
spec 1983 112 14202
spec 14201 17 14203
spec 14176 5 14204
mp 2687 14205 4021
imp 2246 2655
imp 2278 2663
imp 14208 89
imp 14209 89
imp 1368 14210
imp 14211 89
imp 14212 89
imp 2254 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 2252 14227
imp 14228 89
imp 14207 14229
imp 14230 89
imp 14231 89
imp 2242 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 2852 13956
imp 1294 13962
imp 14239 89
imp 14240 89
imp 1368 14241
imp 14242 89
imp 14243 89
imp 2858 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 2857 14258
imp 14259 89
imp 14238 14260
imp 14261 89
imp 14262 89
imp 2848 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 2242 14231
imp 14268 14269
all 13634
imp 4648 2688
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 7301 2191
imp 14276 14277
all 14278
all 14279
spec 2698 127 4021
spec 14280 112 14281
spec 14271 5 14282
spec 14270 1 14283
mp 14237 14284 4021
mp 2650 14285 4021
mp 2721 14206 14286
intro 14287
mp 2687 4021 4021
intro 14289
intro 14290
mp 2689 4021 14291
intro 14292
dne 14293
mp 2687 14288 14294
intro 14295
mp 2650 4021 4021
intro 14297
intro 14298
mp 2689 4021 14299
intro 14300
dne 14301
mp 2650 14296 14302
intro 14303
mp 2690 14304 4021
mp 37 4021 14305
intro 14306
gen 14307
mp 2692 4021 14308
intro 14309
dne 14310
intro 14311
intro 14312
gen 14313
gen 14314
gen 14315
gen 14316
mp 2733 14126 14317
intro 14318
= 169 127
imp 14320 89
all 14321
imp 14322 89
imp 14323 2655
= 1577 274
imp 1040 2666
imp 14326 89
imp 14327 89
imp 14325 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 13256 14342
imp 14343 89
imp 14324 14344
imp 14345 89
imp 2246 13956
imp 1368 14131
imp 14348 89
imp 14349 89
imp 2254 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 2252 14364
imp 14365 89
imp 14347 14366
imp 14367 89
= 6300 1002
imp 2640 14369
imp 2646 1571
imp 14371 89
imp 14370 14372
imp 14373 89
= 6300 1796
imp 2231 14375
imp 2238 1571
imp 14377 89
imp 14376 14378
imp 14379 89
imp 2242 104
imp 14380 14381
= 6300 2227
imp 2838 14383
imp 2844 1571
imp 14385 89
imp 14384 14386
imp 14387 89
imp 2848 104
imp 14388 14389
all 14390
= 18 2739
imp 6913 14392
= 2742 112
imp 14394 89
all 14395
imp 14396 89
imp 14397 1571
imp 14398 89
imp 14393 14399
imp 14400 89
imp 6913 7500
imp 14397 191
imp 14403 89
imp 14402 14404
imp 14405 89
imp 14406 104
imp 14401 14407
all 14408
all 14409
spec 2636 1002 4021
spec 14410 51 14411
spec 14391 1 14412
spec 14382 5 14413
mp 2650 14414 4021
mp 14374 14415 4021
subst 14368 1 5 14416 4021
intro 14417
mp 2687 14418 14294
intro 14419
mp 2650 14420 14302
intro 14421
mp 2690 14422 4021
mp 14346 4021 14423
intro 14424
gen 14425
mp 2692 4021 14426
intro 14427
dne 14428
intro 14429
intro 14430
gen 14431
gen 14432
gen 14433
gen 14434
mp 2699 14319 14435
intro 14436
imp 132 89
= 18 25
= 7975 13
= 112 5
imp 14440 14441
all 14442
spec 46 5 4021
spec 14443 1 14444
spec 44 17 14445
= 2157 1
= 1 135
imp 2252 89
imp 14449 8316
spec 206 112 4021
spec 14450 17 14451
mp 14438 14452 4021
mp 1880 8404 14453
refl 25
law 14455
subst 14448 25 112 14454 14456
mp 2622 4021 4021
intro 14458
intro 14459
mp 2625 4021 14460
intro 14461
dne 14462
mp 1880 14463 14453
subst 14447 112 25 14457 14464
mp 14439 14446 14465
mp 104 4021 14466
intro 14467
mp 2628 4021 4021
intro 14469
intro 14470
mp 2630 4021 14471
intro 14472
dne 14473
mp 132 14474 4021
subst 6069 1 0 14475 6106
mp 2623 4021 4021
intro 14477
intro 14478
mp 2625 4021 14479
intro 14480
dne 14481
mp 132 14482 4021
subst 6065 0 1 14476 14483
mp 104 4021 14484
intro 14485
mp 14438 14468 14486
intro 14487
dne 14488
intro 14489
intro 14490
gen 14491
gen 14492
gen 14493
gen 14494
mp 2637 14437 14495
intro 14496
* 51 51
spec 56 51 4021
imp 258 1341
= 2 17
imp 14501 89
all 14502
imp 14503 89
= 1343 274
imp 1040 1401
imp 14506 89
imp 14507 89
imp 14505 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14504 14522
imp 14523 89
imp 14500 14524
imp 14525 89
= 1012 0
imp 14527 89
all 14528
imp 14529 89
imp 14530 191
= 2 274
imp 14532 89
all 14533
imp 14534 89
= 1343 762
imp 1613 2585
imp 14537 89
imp 14538 89
imp 14536 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14535 14553
imp 14554 89
imp 14531 14555
imp 14556 89
imp 14557 2890
imp 14558 89
imp 14559 89
imp 1392 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
= 5 55
imp 13297 14569
imp 938 14570
imp 14568 14571
= 3330 0
imp 14573 89
all 14574
imp 14575 89
imp 14576 191
= 2 584
imp 14578 89
all 14579
imp 14580 89
= 1343 795
imp 3364 2585
imp 14583 89
imp 14584 89
imp 14582 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14581 14599
imp 14600 89
imp 14577 14601
imp 14602 89
imp 14603 2528
imp 14604 89
imp 14605 89
imp 1392 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 2606 2309
imp 1392 14615
imp 14614 14616
all 14617
= 1207 0
imp 14619 89
all 14620
imp 14621 89
imp 14622 191
= 2 591
imp 14624 89
all 14625
imp 14626 89
= 1343 1004
imp 1257 2585
imp 14629 89
imp 14630 89
imp 14628 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14627 14645
imp 14646 89
imp 14623 14647
imp 14648 89
imp 14649 2528
imp 14650 89
imp 14651 89
imp 1392 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14557 2309
imp 1392 14661
imp 14660 14662
all 14663
all 14664
= 5092 584
imp 14666 89
all 14667
imp 14668 89
imp 14669 191
= 1214 762
imp 14671 89
all 14672
imp 14673 89
= 1219 1145
imp 8094 2505
imp 14676 89
imp 14677 89
imp 14675 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14674 14692
imp 14693 89
imp 14670 14694
imp 14695 89
imp 14696 2528
imp 14697 89
imp 14698 89
imp 1204 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
= 3330 127
imp 14708 89
all 14709
imp 14710 89
imp 14711 191
= 128 584
imp 14713 89
all 14714
imp 14715 89
= 1577 795
imp 3364 2543
imp 14718 89
imp 14719 89
imp 14717 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14716 14734
imp 14735 89
imp 14712 14736
imp 14737 89
imp 14738 2309
imp 2226 14739
imp 14707 14740
all 14741
all 14742
all 14743
spec 2571 5 4021
spec 14744 0 14745
spec 14665 1 14746
spec 14618 51 14747
spec 14572 51 14748
mp 2617 14749 4021
mp 938 14750 4021
spec 1422 5 4021
mp 14526 14751 14752
subst 104 14498 51 14499 14753
intro 14754
gen 14755
gen 14756
mp 2620 14497 14757
intro 14758
imp 1211 2655
imp 1294 2663
imp 14761 89
imp 14762 89
imp 1257 14763
imp 14764 89
imp 14765 89
imp 1220 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 1218 14780
imp 14781 89
imp 14760 14782
imp 14783 89
imp 8064 1571
imp 8094 2789
imp 14786 89
imp 14787 89
imp 8070 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 8069 14802
imp 14803 89
imp 14785 14804
imp 14805 89
imp 8115 104
imp 14806 14807
imp 8185 104
imp 9373 14809
all 14810
imp 9451 191
imp 8235 1958
imp 14813 89
imp 14814 89
imp 9457 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 9456 14829
imp 14830 89
imp 14812 14831
imp 14832 89
imp 14833 104
imp 9478 14834
all 14835
all 14836
spec 1984 584 4021
spec 14837 274 14838
spec 14811 1 14839
spec 14808 17 14840
mp 2526 14841 4021
mp 14784 14842 4021
subst 6069 1 17 14843 6106
subst 13955 17 1 14844 14067
subst 13919 112 5 13954 14845
subst 8590 59 421 14846 4021
intro 14847
mp 2529 4021 14074
intro 14849
dne 14850
mp 2527 14848 14851
intro 14852
mp 2526 4021 4021
intro 14854
intro 14855
mp 2529 4021 14856
intro 14857
dne 14858
mp 2526 14853 14859
intro 14860
mp 2530 4021 4021
intro 14862
intro 14863
mp 2532 4021 14864
intro 14865
dne 14866
mp 2530 14861 14867
intro 14868
mp 2532 4021 14098
intro 14870
dne 14871
mp 1204 14869 14872
intro 14873
mp 2533 14874 4021
mp 13917 4021 14875
intro 14876
gen 14877
mp 2535 4021 14878
intro 14879
dne 14880
mp 13916 4021 14881
intro 14882
gen 14883
mp 2538 4021 14884
intro 14885
dne 14886
intro 14887
intro 14888
intro 14889
gen 14890
gen 14891
gen 14892
gen 14893
gen 14894
mp 2572 14759 14895
intro 14896
imp 2370 235
all 14898
imp 2498 14899
all 14900
imp 2356 235
all 14902
ind 2498
imp 6018 1440
imp 14905 89
imp 14906 89
imp 254 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 1452
spec 2358 5 4021
spec 14916 1 14917
mp 2356 14918 4021
subst 6069 1 51 14919 6106
spec 92 51 4021
subst 235 51 1 14920 14921
intro 14922
gen 14923
mp 14903 14904 14924
= 5 10693
imp 14926 89
imp 4696 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 2463 14932
imp 865 4235
all 14934
all 14935
imp 14936 1467
imp 14937 89
imp 14938 89
imp 254 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 1482 4290
all 14948
all 14949
imp 14950 1501
imp 14951 89
imp 14952 89
imp 254 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
= 5 9561
imp 14962 89
imp 14961 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14947 14968
all 14969
spec 2411 17 4021
spec 14970 5 14971
spec 14933 1 14972
mp 2370 14973 4021
mp 2402 4021 4021
intro 14975
intro 14976
mp 2404 4021 14977
intro 14978
dne 14979
subst 13106 5 2401 14980 13145
spec 326 1 4021
spec 325 112 14982
imp 4696 235
spec 14984 1 4021
mp 2400 4021 4021
intro 14986
intro 14987
mp 2404 4021 14988
intro 14989
dne 14990
mp 2400 14985 14991
mp 235 14983 14992
mp 432 14993 4021
subst 235 2401 5 14981 14994
mp 319 4021 14995
intro 14996
gen 14997
mp 2407 14974 14998
intro 14999
dne 15000
intro 15001
gen 15002
intro 15003
gen 15004
mp 14901 14925 15005
intro 15006
gen 15007
mp 2501 14897 15008
intro 15009
+ 633 17
+ 15011 1
= 15012 135
imp 15013 89
all 15014
imp 15015 89
= 2486 15011
imp 15017 89
all 15018
imp 15019 89
s 1143
+ 15021 1
+ 635 112
= 15022 15023
imp 15024 89
all 15025
imp 15026 89
+ 15023 1
= 15028 5
imp 15029 89
all 15030
imp 15031 89
= 15022 5
imp 15033 89
all 15034
imp 15035 89
imp 15032 15036
imp 15027 15037
+ 584 127
s 15039
+ 15040 1
= 15041 17
imp 15042 89
all 15043
imp 15044 89
= 15041 5
imp 15046 89
all 15047
imp 15048 89
imp 108 15049
imp 15045 15050
all 15051
+ 373 5
s 135
spec 125 15054 4021
spec 15052 15053 15055
spec 15038 25 15056
= 15054 15053
= 2485 1
imp 15059 15036
spec 110 15054 4021
spec 15060 15053 15061
= 1 15011
s 128
= 634 15064
spec 11 112 4021
spec 15065 5 15066
refl 15053
law 15068
subst 15063 15053 15054 15067 15069
mp 15058 15062 15070
mp 15020 15057 15071
= 15028 9691
imp 15073 89
all 15074
imp 15075 89
imp 121 15076
imp 1570 15077
+ 861 17
+ 15079 1
= 15080 547
imp 15081 89
all 15082
imp 15083 89
imp 108 15084
imp 3334 15085
all 15086
+ 1048 17
+ 15088 1
= 15089 135
imp 15090 89
all 15091
imp 15092 89
imp 108 15093
imp 7158 15094
all 15095
all 15096
spec 144 373 4021
spec 15097 17 15098
spec 15087 5 15099
spec 15078 1 15100
mp 1875 15101 4021
mp 108 15102 4021
mp 15016 15072 15103
intro 15104
intro 15105
gen 15106
gen 15107
gen 15108
gen 15109
mp 2496 15010 15110
intro 15111
+ 10348 1
= 15113 148
imp 15114 89
all 15115
imp 15116 89
= 2473 10348
imp 15118 89
all 15119
imp 15120 89
* 274 112
s 15122
+ 15123 1
= 15124 10754
imp 15125 89
all 15126
imp 15127 89
+ 10754 1
= 15129 5
imp 15130 89
all 15131
imp 15132 89
= 15124 5
imp 15134 89
all 15135
imp 15136 89
imp 15133 15137
imp 15128 15138
* 584 127
s 15140
+ 15141 1
= 15142 17
imp 15143 89
all 15144
imp 15145 89
= 15142 5
imp 15147 89
all 15148
imp 15149 89
imp 108 15150
imp 15146 15151
all 15152
s 148
spec 125 15154 4021
spec 15153 3037 15155
spec 15139 70 15156
+ 146 51
+ 15158 1
= 15159 10348
imp 15160 89
all 15161
imp 15162 89
= 2473 15158
imp 15164 89
all 15165
imp 15166 89
+ 15122 51
= 15124 15168
imp 15169 89
all 15170
imp 15171 89
+ 15168 1
= 15173 5
imp 15174 89
all 15175
imp 15176 89
imp 15177 15137
imp 15172 15178
+ 148 51
spec 15153 15180 15155
spec 15179 3037 15181
= 15154 15180
= 2472 1
imp 15184 15137
spec 110 15154 4021
spec 15185 15180 15186
+ 51 2464
= 1 15158
= 15158 1
+ 2464 51
* 17 127
+ 15192 1
+ 1 15192
= 15193 15194
spec 15 2464 4021
spec 15195 51 15196
= 15158 6282
refl 15180
law 15199
subst 15198 148 2464 10696 15200
subst 15190 15191 15188 15197 15201
subst 15189 15180 15188 15202 15200
s 2464
+ 15192 51
= 1 15205
= 15205 1
+ 2464 0
s 15208
+ 15192 0
s 15210
= 15211 193
add0 2464
law 15213
refl 15209
law 15215
subst 15212 15208 2464 15214 15216
addS 2464 0
law 15218
subst 15207 15209 15204 15217 15219
refl 15191
law 15221
subst 15206 15191 15204 15220 15222
= 2472 193
refl 15154
law 15225
subst 15224 148 2464 10696 15226
subst 15184 15204 15191 15223 15227
subst 15184 15191 15188 15197 15228
subst 15184 15188 15180 15203 15229
mp 15183 15187 15230
mp 15167 15182 15231
+ 146 17
+ 15233 1
= 15234 10348
imp 15235 89
all 15236
imp 15237 89
= 15159 15233
imp 15239 89
all 15240
imp 15241 89
+ 15122 112
= 15173 15243
imp 15244 89
all 15245
imp 15246 89
+ 15243 1
= 15248 5
imp 15249 89
all 15250
imp 15251 89
imp 15252 15177
imp 15247 15253
+ 15140 51
+ 15255 1
= 15256 17
imp 15257 89
all 15258
imp 15259 89
= 15256 5
imp 15261 89
all 15262
imp 15263 89
imp 108 15264
imp 15260 15265
all 15266
+ 148 5
spec 125 15180 4021
spec 15267 15268 15269
spec 15254 3037 15270
= 147 146
imp 15272 89
all 15273
imp 15274 89
+ 15122 1
= 15276 15122
imp 15277 89
all 15278
imp 15279 89
+ 15122 5
= 15173 15281
imp 15282 89
all 15283
imp 15284 89
imp 235 15285
imp 15280 15286
+ 15140 1
= 15288 15140
imp 15289 89
all 15290
imp 15291 89
+ 15140 17
+ 15293 1
+ 15140 5
= 15294 15295
imp 15296 89
all 15297
imp 15298 89
imp 108 15299
imp 15292 15300
all 15301
+ 11165 1
= 15303 112
imp 15304 89
all 15305
imp 15306 89
+ 11165 17
+ 15308 1
= 15309 135
imp 15310 89
all 15311
imp 15312 89
imp 108 15313
imp 15307 15314
all 15315
all 15316
spec 144 148 4021
spec 15317 148 15318
spec 15302 51 15319
spec 15287 5 15320
spec 92 148 4021
mp 15275 15321 15322
mp 319 15323 4021
mp 15242 15271 15324
= 15268 3037
= 15233 1
imp 15327 15252
spec 110 15268 4021
spec 15328 3037 15329
+ 2464 5
spec 15195 5 15196
= 15233 42
refl 15268
law 15334
subst 15333 148 2464 10696 15335
subst 15327 15331 10682 15332 15336
subst 15327 10682 3037 10717 15337
mp 15326 15330 15338
mp 15238 15325 15339
mp 15163 15232 15340
mp 15121 15157 15341
= 15129 9092
imp 15343 89
all 15344
imp 15345 89
imp 121 15346
imp 1570 15347
* 861 17
+ 15349 1
= 15350 4818
imp 15351 89
all 15352
imp 15353 89
imp 108 15354
imp 3334 15355
all 15356
+ 10883 1
= 15358 148
imp 15359 89
all 15360
imp 15361 89
imp 108 15362
imp 7158 15363
all 15364
all 15365
spec 157 373 4021
spec 15366 17 15367
spec 15357 5 15368
spec 15348 1 15369
mp 1875 15370 4021
mp 108 15371 4021
mp 15117 15342 15372
intro 15373
intro 15374
intro 15375
gen 15376
gen 15377
gen 15378
gen 15379
mp 2484 15112 15380
intro 15381
* 127 584
s 15383
+ 15384 1
= 15385 2438
imp 15386 89
all 15387
imp 15388 89
+ 2443 15383
= 17 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15389 15395
imp 15396 89
imp 15397 89
imp 2436 15398
imp 15399 89
imp 15400 89
imp 254 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 4321 4235
all 15410
all 15411
imp 15412 4341
imp 15413 89
imp 15414 89
imp 254 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
= 737 4327
imp 15424 89
all 15425
imp 15426 89
+ 4332 112
= 17 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15427 15433
imp 15434 89
imp 15435 89
imp 15412 15436
imp 15437 89
imp 15438 89
imp 254 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 104
imp 15423 15448
imp 4838 3448
imp 15450 89
imp 15451 89
imp 254 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
= 737 3434
imp 15461 89
all 15462
imp 15463 89
+ 3439 112
= 17 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15464 15470
imp 15471 89
imp 15472 89
imp 4838 15473
imp 15474 89
imp 15475 89
imp 254 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 104
imp 15460 15485
all 15486
imp 1482 4463
all 15488
all 15489
imp 15490 1536
imp 15491 89
imp 15492 89
imp 254 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15490 1501
imp 15502 89
imp 15503 89
imp 254 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 104
imp 15501 15513
all 15514
all 15515
spec 2428 112 4021
spec 15516 168 15517
spec 15487 1 15518
spec 15449 2464 15519
mp 2463 15520 4021
s 12761
+ 15522 1
= 15523 4327
imp 15524 89
all 15525
imp 15526 89
+ 4332 12761
= 17 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
imp 15535 89
imp 15412 15536
imp 15537 89
imp 15538 89
imp 254 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 4696 15547
s 10918
+ 15549 1
= 15550 874
imp 15551 89
all 15552
imp 15553 89
+ 879 10918
= 17 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 15554 15560
imp 15561 89
imp 15562 89
imp 4293 15563
imp 15564 89
imp 15565 89
imp 254 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 4712 15574
all 15575
spec 902 112 4021
spec 15576 17 15577
spec 15548 5 15578
mp 2423 15579 4021
mp 15409 15521 15580
intro 15581
intro 15582
gen 15583
gen 15584
gen 15585
gen 15586
mp 2471 15382 15587
intro 15588
imp 2463 104
imp 3613 15590
all 15591
all 15592
imp 2427 15593
all 15594
imp 14915 104
imp 6029 15596
all 15597
all 15598
ind 2427
spec 6122 1 6123
mp 14915 15601 4021
subst 6069 1 51 15602 6106
subst 6065 51 1 15603 6125
intro 15604
intro 15605
gen 15606
gen 15607
mp 15599 15600 15608
= 17 10693
imp 15610 89
imp 4696 15611
imp 15612 89
imp 15613 89
all 15614
imp 4865 10824
imp 15616 89
imp 15617 89
imp 254 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 14963
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15447 15631
imp 4293 1467
imp 15633 89
imp 15634 89
imp 254 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
= 5 4829
imp 15644 89
imp 15512 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15643 15650
all 15651
spec 2411 112 4021
spec 15652 17 15653
spec 15632 5 15654
mp 3613 15655 4021
= 17 9561
imp 15657 89
imp 15626 15658
imp 15659 89
imp 15660 89
all 15661
imp 5330 15645
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15484 15667
imp 865 4463
all 15669
all 15670
imp 15671 1467
imp 15672 89
imp 15673 89
imp 254 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 1482 4533
all 15683
all 15684
imp 15685 1501
imp 15686 89
imp 15687 89
imp 254 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
= 5 9080
imp 15697 89
imp 15696 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15682 15703
all 15704
spec 2411 127 4021
spec 15705 112 15706
spec 15668 5 15707
mp 15423 15708 4021
= 112 17
= 4926 1
mp 15657 4021 4021
intro 15712
intro 15713
mp 15659 4021 15714
intro 15715
dne 15716
subst 5617 17 9561 15717 5983
= 4926 4829
imp 5330 6065
imp 4890 15720
imp 4932 10273
imp 15722 89
imp 15723 89
imp 254 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 104
imp 4943 15733
all 15734
spec 15735 5 4021
spec 15721 1 15736
= 112 275
imp 15738 89
imp 4876 15739
mp 4876 4021 4021
intro 15741
intro 15742
mp 15740 4021 15743
intro 15744
dne 15745
mp 4876 15737 15746
mp 15626 4021 4021
intro 15748
intro 15749
mp 15659 4021 15750
intro 15751
dne 15752
mp 15626 15747 15753
refl 275
law 15755
subst 15719 5 1 15754 15756
subst 15711 9561 17 15718 15757
mp 15738 4021 4021
intro 15759
intro 15760
mp 15740 4021 15761
intro 15762
dne 15763
subst 4826 275 17 15758 15764
mp 15710 4021 15765
intro 15766
gen 15767
mp 15662 15709 15768
intro 15769
dne 15770
mp 37 4021 15771
intro 15772
gen 15773
mp 15615 15656 15774
intro 15775
dne 15776
intro 15777
intro 15778
gen 15779
gen 15780
intro 15781
gen 15782
mp 15595 15609 15783
gen 15784
mp 2429 15589 15785
intro 15786
imp 15615 89
= 112 9561
imp 15789 89
imp 15626 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
s 8591
= 7 15796
imp 15797 89
all 15798
imp 15799 89
* 1 15796
+ 15801 5
= 112 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15800 15807
imp 15808 89
imp 15809 89
all 15810
= 274 266
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 264 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
all 15821
spec 410 5 4021
spec 15822 1 15823
spec 408 112 15824
= 127 4829
imp 15826 89
imp 5330 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
spec 15830 1 4021
= 127 247
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 245 15838
imp 15839 89
= 584 266
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 264 15845
imp 15846 89
= 584 4227
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 4226 15852
imp 15853 89
imp 15847 15854
imp 1079 15855
all 15856
all 15857
= 169 1084
imp 15859 89
all 15860
imp 15861 89
+ 1089 17
= 127 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15862 15868
imp 15869 89
imp 15870 89
imp 15858 15871
imp 15872 89
imp 15873 89
imp 15840 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
spec 15624 17 4021
s 6308
= 239 15881
imp 15882 89
all 15883
imp 15884 89
* 1 15881
+ 15886 51
= 112 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15885 15892
imp 15893 89
* 278 127
s 15895
= 2373 15896
imp 15897 89
all 15898
imp 15899 89
* 1 15896
+ 15901 2371
= 274 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15900 15907
imp 15908 89
imp 819 15909
imp 1482 15910
all 15911
all 15912
imp 15913 15810
imp 15914 89
imp 15915 89
imp 15894 15916
imp 15917 89
spec 15877 5 4021
mp 15894 4021 4021
= 7 456
imp 15921 89
all 15922
imp 15923 89
* 1 456
+ 15925 5
= 584 15926
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 15924 15931
imp 15932 89
* 4239 274
s 15934
= 4222 15935
imp 15936 89
all 15937
imp 15938 89
* 1 15935
+ 15940 4220
= 584 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15939 15946
imp 15947 89
imp 15933 15948
imp 7211 15949
* 278 584
s 15951
= 4277 15952
imp 15953 89
all 15954
imp 15955 89
* 1 15952
+ 15957 4275
= 591 15958
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15956 15963
imp 15964 89
imp 600 15965
imp 3428 15966
all 15967
spec 15968 5 4021
spec 15950 1 15969
= 2756 1048
imp 15971 89
all 15972
imp 15973 89
imp 3864 3797
imp 7452 15975
= 634 17
imp 15977 89
all 15978
imp 15979 89
imp 108 4173
imp 15980 15981
all 15982
spec 125 6 4021
spec 15983 584 15984
spec 15976 861 15985
mp 1482 15986 4021
spec 102 584 4021
mp 15974 15987 15988
mp 2433 15970 15989
mp 819 15990 4021
intro 15991
intro 15992
gen 15993
gen 15994
mp 15913 4021 15995
mp 15809 15996 4021
intro 15997
mp 15915 15920 15998
intro 15999
mp 15918 15919 16000
intro 16001
mp 15879 15880 16002
intro 16003
mp 15626 4021 16004
* 1753 17
s 16006
= 2329 16007
imp 16008 89
all 16009
imp 16010 89
* 1 16007
+ 16012 2327
= 112 16013
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 16011 16018
imp 16019 89
= 634 16007
imp 16021 89
all 16022
imp 16023 89
+ 16012 127
= 112 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16024 16030
imp 16031 89
* 4325 112
s 16033
= 1012 16034
imp 16035 89
all 16036
imp 16037 89
* 1 16034
+ 16039 274
= 127 16040
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 16038 16045
imp 16046 89
= 7 16034
imp 16048 89
all 16049
imp 16050 89
+ 16039 5
= 127 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16051 16057
imp 16058 89
imp 16059 4826
imp 16047 16060
* 3432 127
s 16062
= 169 16063
imp 16064 89
all 16065
imp 16066 89
* 1 16063
+ 16068 17
= 274 16069
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 16067 16074
imp 16075 89
= 7 16063
imp 16077 89
all 16078
imp 16079 89
+ 16068 5
= 274 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16080 16086
imp 16087 89
imp 16088 104
imp 16076 16089
all 16090
= 169 456
imp 16092 89
all 16093
imp 16094 89
+ 15925 17
= 584 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16095 16101
imp 16102 89
imp 15933 104
imp 16103 16104
all 16105
all 16106
= 591 534
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 532 16112
imp 16113 89
= 591 689
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 688 16119
imp 16120 89
imp 16121 104
imp 16114 16122
all 16123
all 16124
all 16125
spec 702 17 4021
spec 16126 5 16127
spec 16107 633 16128
spec 16091 112 16129
spec 16061 9561 16130
mp 16032 16131 4021
= 1012 635
imp 16133 89
all 16134
imp 16135 89
= 3330 861
imp 16137 89
all 16138
imp 16139 89
s 8593
= 7 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 5
= 127 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
= 832 16034
imp 16155 89
all 16156
imp 16157 89
+ 16039 830
= 127 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16154 16166
imp 16140 16167
imp 2433 15910
all 16169
spec 16170 127 4021
spec 16168 1 16171
spec 92 633 4021
mp 16136 16172 16173
mp 15809 16174 4021
mp 16020 16132 16175
mp 15789 16005 16176
intro 16177
mp 15792 15833 16178
intro 16179
mp 15832 4021 16180
intro 16181
gen 16182
mp 15811 15825 16183
intro 16184
dne 16185
intro 16186
mp 1466 4021 4021
intro 16188
intro 16189
mp 2360 4021 16190
intro 16191
dne 16192
mp 1466 16187 16193
intro 16194
mp 868 4021 4021
intro 16196
intro 16197
mp 2360 4021 16198
intro 16199
dne 16200
mp 868 16195 16201
intro 16202
mp 2361 4021 4021
intro 16204
intro 16205
mp 2363 4021 16206
intro 16207
dne 16208
mp 2361 16203 16209
intro 16210
mp 254 4021 4021
intro 16212
intro 16213
mp 2363 4021 16214
intro 16215
dne 16216
mp 254 16211 16217
intro 16218
mp 2364 16219 4021
mp 15795 4021 16220
intro 16221
gen 16222
mp 2366 4021 16223
intro 16224
dne 16225
mp 15788 4021 16226
intro 16227
gen 16228
mp 2369 4021 16229
intro 16230
dne 16231
intro 16232
gen 16233
gen 16234
gen 16235
mp 2412 15787 16236
intro 16237
= 17 51
= 634 15881
imp 16240 89
all 16241
imp 16242 89
+ 15886 127
= 112 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16243 16249
imp 16250 89
= 7 15881
imp 16252 89
all 16253
imp 16254 89
+ 15886 5
= 112 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16255 16261
imp 16262 89
imp 16263 6281
imp 16251 16264
s 9707
= 169 16266
imp 16267 89
all 16268
imp 16269 89
* 1 16266
+ 16271 17
= 127 16272
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 16270 16277
imp 16278 89
= 7 16266
imp 16280 89
all 16281
imp 16282 89
+ 16271 5
= 127 16284
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16283 16289
imp 16290 89
imp 16291 104
imp 16279 16292
all 16293
= 584 534
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 532 16299
imp 16300 89
= 584 689
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 688 16306
imp 16307 89
imp 16308 104
imp 16301 16309
all 16310
all 16311
all 16312
spec 702 5 4021
spec 16313 1 16314
spec 700 0 16315
spec 16294 17 16316
spec 16265 51 16317
mp 1439 16318 4021
mp 254 16319 4021
intro 16320
mp 1439 4021 4021
intro 16322
intro 16323
mp 2346 4021 16324
intro 16325
dne 16326
mp 1439 16321 16327
intro 16328
mp 2345 4021 4021
intro 16330
intro 16331
mp 2346 4021 16332
intro 16333
dne 16334
mp 2345 16329 16335
intro 16336
mp 2347 4021 4021
intro 16338
intro 16339
mp 2349 4021 16340
intro 16341
dne 16342
mp 2347 16337 16343
intro 16344
mp 2349 4021 16214
intro 16346
dne 16347
mp 254 16345 16348
intro 16349
mp 2350 16350 4021
mp 16239 4021 16351
intro 16352
gen 16353
mp 2352 4021 16354
intro 16355
dne 16356
mp 13266 4021 16357
intro 16358
gen 16359
mp 2355 4021 16360
intro 16361
dne 16362
intro 16363
gen 16364
gen 16365
mp 2359 16238 16366
intro 16367
spec 988 1 4021
imp 3575 89
all 16370
imp 16371 89
imp 2727 89
all 16373
imp 13453 2192
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
spec 2201 17 4021
spec 16382 5 16383
imp 2816 2310
imp 16385 89
imp 16386 89
imp 1204 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
= 421 59
imp 16399 89
imp 2888 16400
imp 16401 89
imp 16402 89
imp 1075 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
spec 16396 59 4021
imp 1082 3751
imp 16413 89
imp 16414 89
imp 254 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
= 69 70
imp 16424 89
imp 2308 16425
imp 16426 89
imp 16427 89
imp 16423 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
spec 16409 5 4021
= 59 59
imp 16435 89
imp 2727 16436
imp 16437 89
imp 16438 89
imp 1547 16439
imp 16440 89
spec 16431 1 4021
mp 1547 4021 4021
mp 2727 4021 4021
mp 16435 16444 10844
intro 16445
mp 16438 16443 16446
intro 16447
mp 16441 16442 16448
intro 16449
mp 16433 16434 16450
intro 16451
mp 16411 16412 16452
intro 16453
mp 16398 4021 16454
intro 16455
gen 16456
mp 16374 16384 16457
intro 16458
dne 16459
mp 16372 4021 16460
intro 16461
gen 16462
mp 987 16369 16463
intro 16464
dne 16465
gen 16466
gen 16467
mp 2326 16368 16468
intro 16469
imp 2158 89
all 16471
imp 16472 89
= 231 18
imp 16473 16474
+ 2157 1
= 16476 51
imp 16477 89
all 16478
imp 16479 89
imp 16480 191
imp 16481 89
imp 16475 16482
imp 16483 89
imp 16484 89
all 16485
= 25 1002
imp 16487 89
all 16488
imp 16489 89
= 8 2157
imp 16490 16491
= 2160 17
imp 16493 89
all 16494
imp 16495 89
imp 16496 191
imp 16497 89
imp 16492 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
spec 998 8 4021
spec 16503 51 16504
imp 16374 89
imp 812 191
= 1881 274
imp 1040 1958
imp 16509 89
imp 16510 89
imp 16508 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 117 16525
imp 16526 89
imp 16507 16527
imp 16528 89
imp 16529 89
all 16530
spec 2151 1 4021
spec 2150 5 16532
imp 2308 89
all 16534
imp 16535 89
spec 16534 1 4021
= 6300 2157
imp 2156 16538
imp 2164 1571
imp 16540 89
imp 16539 16541
imp 16542 89
imp 16543 16530
imp 16544 89
spec 2725 5 4021
mp 16543 4021 4021
mp 16529 16547 4021
intro 16548
mp 16545 16546 16549
intro 16550
mp 2727 16537 16551
intro 16552
mp 16536 4021 16553
intro 16554
gen 16555
mp 16531 16533 16556
intro 16557
dne 16558
mp 16506 4021 16559
intro 16560
gen 16561
mp 16486 16505 16562
intro 16563
dne 16564
gen 16565
gen 16566
mp 2202 16470 16567
intro 16568
+ 4239 1
= 16570 17
imp 16571 89
all 16572
imp 16573 89
imp 16574 191
= 25 373
imp 16576 89
all 16577
imp 16578 89
= 1143 861
= 1012 2033
imp 16581 89
all 16582
imp 16583 89
+ 2038 274
= 17 16585
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 16584 16590
imp 16591 89
imp 16592 89
imp 2030 16593
imp 16594 89
imp 16595 89
imp 254 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 1845
imp 16605 89
imp 16606 89
imp 16580 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16579 16621
imp 16622 89
imp 16575 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
all 16628
imp 2151 16629
all 16630
imp 319 191
= 25 0
imp 16633 89
all 16634
imp 16635 89
= 1143 0
= 1012 241
imp 16638 89
all 16639
imp 16640 89
+ 246 274
= 17 16642
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16641 16647
imp 16648 89
imp 16649 89
imp 927 16650
imp 16651 89
imp 16652 89
imp 254 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
imp 16661 1845
imp 16662 89
imp 16663 89
imp 16637 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16636 16678
imp 16679 89
imp 16632 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
all 16685
ind 2151
imp 235 1000
imp 216 89
all 16689
imp 16690 89
imp 16661 1118
imp 16692 89
imp 16693 89
imp 6998 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16691 16708
imp 16709 89
imp 16688 16710
imp 16711 89
spec 16683 0 4021
imp 235 16712
spec 1141 0 4021
spec 16714 1 16715
imp 10771 235
imp 97 16717
spec 210 0 4021
spec 16718 1 16719
spec 97 1 4021
mp 97 16720 16721
refl 0
law 16723
subst 191 0 1 4021 16724
mp 191 4021 16725
intro 16726
mp 10771 16722 16727
mp 235 16716 16728
mp 16712 16713 16729
intro 16730
mp 16685 4021 16731
intro 16732
imp 235 1341
imp 16661 1990
imp 16735 89
imp 16736 89
imp 6998 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16691 16751
imp 16752 89
imp 16734 16753
imp 16754 89
spec 16683 51 4021
subst 6069 1 0 4021 6106
spec 1422 0 4021
subst 16755 0 1 16757 16758
mp 16755 16756 16759
intro 16760
mp 16685 4021 16761
intro 16762
mp 192 16733 16763
intro 16764
dne 16765
gen 16766
mp 16686 16687 16767
spec 198 1 4021
mp 192 16769 4021
= 2083 112
imp 16771 89
all 16772
imp 16773 89
imp 16774 191
= 113 633
imp 16776 89
all 16777
imp 16778 89
= 1881 1048
imp 2117 1958
imp 16781 89
imp 16782 89
imp 16780 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16779 16797
imp 16798 89
imp 16775 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 15980 191
= 1143 591
imp 1906 1845
imp 16807 89
imp 16808 89
imp 16806 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 13251 16823
imp 16824 89
imp 16805 16825
imp 16826 89
imp 16827 89
all 16828
= 1012 17
imp 16830 89
all 16831
imp 16832 89
imp 16833 191
= 1143 762
imp 1613 1845
imp 16836 89
imp 16837 89
imp 16835 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 8363 16852
imp 16853 89
imp 16834 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
spec 16859 1 4021
= 1754 127
imp 16861 89
all 16862
imp 16863 89
imp 16864 191
= 128 635
imp 16866 89
all 16867
imp 16868 89
= 1577 1013
imp 1795 2543
imp 16871 89
imp 16872 89
imp 16870 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16869 16887
imp 16888 89
imp 16865 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
= 1012 373
imp 16895 89
all 16896
imp 16897 89
imp 16898 191
= 2022 762
imp 1613 2061
imp 16901 89
imp 16902 89
imp 16900 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 2905 16917
imp 16918 89
imp 16899 16919
imp 16920 89
imp 16921 89
all 16922
imp 13135 89
all 16924
imp 16925 89
spec 16926 6 4021
= 10450 274
imp 16928 89
all 16929
imp 16930 89
imp 16931 191
= 2248 861
imp 16933 89
all 16934
imp 16935 89
= 2253 1153
imp 10484 2914
imp 16938 89
imp 16939 89
imp 16937 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16936 16954
imp 16955 89
imp 16932 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16864 216
imp 1648 1802
imp 16963 89
imp 16964 89
imp 1795 16965
imp 16966 89
imp 16967 89
imp 16870 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16869 16982
imp 16983 89
imp 16962 16984
imp 16985 89
spec 16959 8 4021
= 10450 5
imp 16988 89
all 16989
imp 16990 89
= 18 0
imp 16991 16992
= 8 861
imp 16994 89
all 16995
imp 16996 89
= 1002 1153
* 59 2227
= 16999 17
imp 17000 89
imp 1109 17001
imp 17002 89
imp 17003 89
imp 1075 17004
imp 17005 89
imp 17006 89
imp 10484 17007
imp 17008 89
imp 17009 89
imp 16998 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 16997 17024
imp 17025 89
imp 16993 17026
imp 17027 89
subst 8609 112 168 4021 9042
= 1012 112
imp 17030 89
all 17031
imp 17032 89
imp 17033 1571
= 113 274
imp 17035 89
all 17036
imp 17037 89
= 1881 762
imp 1613 1933
imp 17040 89
imp 17041 89
imp 17039 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17038 17056
imp 17057 89
imp 17034 17058
imp 17059 89
imp 14711 2655
imp 3364 2666
imp 17062 89
imp 17063 89
imp 14717 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 14716 17078
imp 17079 89
imp 17061 17080
imp 17081 89
= 3330 633
imp 17083 89
all 17084
imp 17085 89
imp 17086 191
= 1688 795
imp 3364 1731
imp 17089 89
imp 17090 89
imp 17088 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 13493 17105
imp 17106 89
imp 17087 17107
imp 17108 89
= 10450 633
imp 17110 89
all 17111
imp 17112 89
imp 17113 16633
= 634 861
imp 17115 89
all 17116
imp 17117 89
= 1688 1153
* 59 15039
= 17120 17
imp 17121 89
imp 1109 17122
imp 17123 89
imp 17124 89
imp 1724 17125
imp 17126 89
imp 17127 89
imp 10484 17128
imp 17129 89
imp 17130 89
imp 17119 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17118 17145
imp 17146 89
imp 17114 17147
imp 17148 89
imp 17109 17149
imp 17082 17150
= 1207 274
imp 17152 89
all 17153
imp 17154 89
imp 17155 1571
= 2248 591
imp 17157 89
all 17158
imp 17159 89
= 2253 1004
imp 1257 2281
imp 17162 89
imp 17163 89
imp 17161 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17160 17178
imp 17179 89
imp 17156 17180
imp 17181 89
= 1207 635
imp 17183 89
all 17184
imp 17185 89
imp 17186 191
= 4373 1004
imp 1257 7594
imp 17189 89
imp 17190 89
imp 17188 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 13547 17205
imp 17206 89
imp 17187 17207
imp 17208 89
= 10538 635
imp 17210 89
all 17211
imp 17212 89
imp 17213 216
= 1012 1048
imp 17215 89
all 17216
imp 17217 89
= 4373 1621
imp 4398 1802
imp 17220 89
imp 17221 89
imp 10568 17222
imp 17223 89
imp 17224 89
imp 17219 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 17218 17239
imp 17240 89
imp 17214 17241
imp 17242 89
imp 17209 17243
imp 17182 17244
all 17245
imp 7216 1571
= 113 762
imp 17248 89
all 17249
imp 17250 89
= 1881 1145
imp 8094 1933
imp 17253 89
imp 17254 89
imp 17252 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17251 17269
imp 17270 89
imp 17247 17271
imp 17272 89
= 5092 373
imp 17274 89
all 17275
imp 17276 89
imp 17277 191
= 2022 1145
imp 8094 2061
imp 17280 89
imp 17281 89
imp 17279 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 7452 17296
imp 17297 89
imp 17278 17298
imp 17299 89
+ 4898 1
= 17301 373
imp 17302 89
all 17303
imp 17304 89
imp 17305 216
= 2022 1586
imp 11773 2120
imp 17308 89
imp 17309 89
imp 17307 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 7211 17324
imp 17325 89
imp 17306 17326
imp 17327 89
imp 17300 17328
imp 17273 17329
all 17330
all 17331
spec 2146 127 4021
spec 17332 17 17333
spec 17246 5 17334
spec 17151 1 17335
mp 17060 17336 4021
mp 16921 17337 4021
subst 17028 168 112 17029 17338
mp 16986 16987 17339
intro 17340
mp 16961 4021 17341
intro 17342
gen 17343
mp 16923 16927 17344
intro 17345
dne 17346
mp 16894 4021 17347
intro 17348
gen 17349
mp 16829 16860 17350
intro 17351
dne 17352
mp 16804 4021 17353
intro 17354
gen 17355
mp 196 16770 17356
intro 17357
dne 17358
mp 16628 4021 17359
intro 17360
+ 278 1
= 17362 5
imp 17363 89
all 17364
imp 17365 89
imp 17366 1341
= 8 168
imp 17368 89
all 17369
imp 17370 89
= 1002 635
= 1012 4900
imp 17373 89
all 17374
imp 17375 89
+ 4905 274
= 17 17377
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
imp 17376 17382
imp 17383 89
imp 17384 89
imp 7005 17385
imp 17386 89
imp 17387 89
imp 254 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17396 1990
imp 17397 89
imp 17398 89
imp 17372 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 17371 17413
imp 17414 89
imp 17367 17415
imp 17416 89
spec 16626 51 4021
= 16570 5
imp 17419 89
all 17420
imp 17421 89
imp 17422 1341
= 8 373
imp 17424 89
all 17425
imp 17426 89
= 1002 861
imp 16604 1990
imp 17429 89
imp 17430 89
imp 17428 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17427 17445
imp 17446 89
imp 17423 17447
imp 17448 89
spec 1422 6 4021
subst 17449 0 1 16757 17450
mp 17417 17418 17451
intro 17452
mp 16628 4021 17453
intro 17454
mp 192 17361 17455
intro 17456
dne 17457
gen 17458
intro 17459
gen 17460
mp 16631 16768 17461
mp 2152 16569 17462
intro 17463
imp 15710 89
= 17 112
imp 17466 89
imp 6281 89
imp 17468 4173
imp 707 17469
spec 210 17 4021
spec 17470 112 17471
mp 1880 17472 10738
subst 5617 17 112 4021 5983
mp 15710 4021 17474
intro 17475
mp 17467 17473 17476
imp 1758 16992
imp 1724 17004
imp 17479 89
imp 17480 89
imp 1795 17481
imp 17482 89
imp 17483 89
imp 1760 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 639 17498
imp 17499 89
imp 17478 17500
imp 17501 89
imp 1682 1571
imp 1613 4177
imp 17504 89
imp 17505 89
imp 1689 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 1687 17520
imp 17521 89
imp 17503 17522
imp 17523 89
+ 633 5
= 17525 274
imp 3334 13956
imp 3364 14131
imp 17528 89
imp 17529 89
imp 3340 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 3339 17544
imp 17545 89
imp 17527 17546
imp 17547 89
= 3330 635
imp 17549 89
all 17550
imp 17551 89
imp 17552 191
= 1012 584
imp 17554 89
all 17555
imp 17556 89
= 4373 795
imp 3364 7594
imp 17559 89
imp 17560 89
imp 17558 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17557 17575
imp 17576 89
imp 17553 17577
imp 17578 89
= 113 0
imp 10454 17580
* 59 12084
= 17582 17
imp 17583 89
imp 1109 17584
imp 17585 89
imp 17586 89
imp 4398 17587
imp 17588 89
imp 17589 89
imp 10484 17590
imp 17591 89
imp 17592 89
imp 10460 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 10459 17607
imp 17608 89
imp 17581 17609
imp 17610 89
imp 17579 17611
imp 17548 17612
imp 17526 17613
+ 635 17
= 17615 584
= 1207 861
imp 17617 89
all 17618
imp 17619 89
imp 17620 191
= 3330 591
imp 17622 89
all 17623
imp 17624 89
= 3486 1004
imp 1257 7690
imp 17627 89
imp 17628 89
imp 17626 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17625 17643
imp 17644 89
imp 17621 17645
imp 17646 89
= 10538 861
imp 17648 89
all 17649
imp 17650 89
imp 17651 216
= 3330 1048
imp 17653 89
all 17654
imp 17655 89
= 3486 1621
imp 3523 1802
imp 17658 89
imp 17659 89
imp 10568 17660
imp 17661 89
imp 17662 89
imp 17657 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17656 17677
imp 17678 89
imp 17652 17679
imp 17680 89
imp 17647 17681
imp 8631 17682
imp 17616 17683
all 17684
= 15079 591
= 5092 1048
imp 17687 89
all 17688
imp 17689 89
imp 17690 191
= 1207 762
imp 17692 89
all 17693
imp 17694 89
= 7048 1145
imp 8094 7162
imp 17697 89
imp 17698 89
imp 17696 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
imp 17695 17713
imp 17714 89
imp 17691 17715
imp 17716 89
= 17301 1048
imp 17718 89
all 17719
imp 17720 89
imp 17721 216
= 1207 1013
imp 17723 89
all 17724
imp 17725 89
= 7048 1586
imp 7084 1802
imp 17728 89
imp 17729 89
imp 11773 17730
imp 17731 89
imp 17732 89
imp 17727 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17726 17747
imp 17748 89
imp 17722 17749
imp 17750 89
imp 17717 17751
imp 14806 17752
imp 17686 17753
all 17754
all 17755
= 1565 762
= 5109 127
imp 17758 89
all 17759
imp 17760 89
imp 17761 1571
= 128 795
imp 17763 89
all 17764
imp 17765 89
= 1577 1266
imp 8164 1657
imp 17768 89
imp 17769 89
imp 17767 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17766 17784
imp 17785 89
imp 17762 17786
imp 17787 89
= 5109 633
imp 17789 89
all 17790
imp 17791 89
imp 17792 191
= 634 795
imp 17794 89
all 17795
imp 17796 89
= 1688 1266
imp 8164 1731
imp 17799 89
imp 17800 89
imp 17798 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17797 17815
imp 17816 89
imp 17793 17817
imp 17818 89
= 11362 633
imp 17820 89
all 17821
imp 17822 89
imp 17823 216
= 634 1153
imp 17825 89
all 17826
imp 17827 89
= 1688 1267
imp 11397 1805
imp 17830 89
imp 17831 89
imp 17829 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17828 17846
imp 17847 89
imp 17824 17848
imp 17849 89
imp 17819 17850
imp 17788 17851
imp 17757 17852
all 17853
all 17854
all 17855
spec 1833 127 4021
spec 17856 112 17857
spec 17756 1 17858
spec 17685 17 17859
spec 17614 5 17860
mp 2018 17861 4021
mp 10401 17862 4021
mp 17524 17863 4021
mp 17502 4021 17864
intro 17865
gen 17866
mp 2020 17477 17867
intro 17868
dne 17869
mp 2141 4021 17870
intro 17871
= 1 18
= 13 51
= 737 112
imp 17875 89
all 17876
imp 17877 89
imp 17878 1341
= 113 112
imp 17880 89
all 17881
imp 17882 89
= 1881 584
imp 1930 1398
imp 17885 89
imp 17886 89
imp 1180 17887
imp 17888 89
imp 17889 89
imp 17884 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17883 17904
imp 17905 89
imp 17879 17906
imp 17907 89
imp 17878 1571
imp 1180 1933
imp 17910 89
imp 17911 89
imp 17884 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17883 17926
imp 17927 89
imp 17909 17928
imp 17929 89
= 634 127
imp 17931 89
all 17932
imp 17933 89
imp 17934 2655
= 128 127
imp 17936 89
all 17937
imp 17938 89
= 1577 591
imp 1906 2666
imp 17941 89
imp 17942 89
imp 17940 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17939 17957
imp 17958 89
imp 17935 17959
imp 17960 89
imp 17934 191
imp 1906 2543
imp 17963 89
imp 17964 89
imp 17940 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 17939 17979
imp 17980 89
imp 17962 17981
imp 17982 89
imp 17983 6065
imp 17961 17984
= 1012 274
imp 17986 89
all 17987
imp 17988 89
imp 17989 1571
= 2248 274
imp 17991 89
all 17992
imp 17993 89
= 2253 762
imp 1613 2281
imp 17996 89
imp 17997 89
imp 17995 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 17994 18012
imp 18013 89
imp 17990 18014
imp 18015 89
imp 17989 191
imp 1613 2914
imp 18018 89
imp 18019 89
imp 17995 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 17994 18034
imp 18035 89
imp 18017 18036
imp 18037 89
imp 18038 104
imp 18016 18039
all 18040
imp 7810 1571
= 113 584
imp 18043 89
all 18044
imp 18045 89
= 1881 795
imp 3364 1933
imp 18048 89
imp 18049 89
imp 18047 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18046 18064
imp 18065 89
imp 18042 18066
imp 18067 89
imp 7810 191
imp 3364 1958
imp 18070 89
imp 18071 89
imp 18047 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18046 18086
imp 18087 89
imp 18069 18088
imp 18089 89
imp 18090 104
imp 18068 18091
all 18092
all 18093
spec 1984 17 4021
spec 18094 17 18095
spec 18041 5 18096
spec 17985 51 18097
subst 2687 112 17 4021 4021
mp 17930 18098 18099
spec 2011 17 4021
mp 17908 18100 18101
subst 13106 5 51 18102 13145
imp 1752 191
imp 1682 18104
spec 13138 168 13139
spec 18105 1 18106
subst 8609 112 17 4021 9042
spec 92 168 4021
subst 4168 17 112 18108 18109
mp 2016 18107 18110
mp 2082 18111 4021
subst 6069 1 0 18112 6106
add0 51
law 18114
subst 4026 0 1 18113 18115
subst 17874 51 5 18103 18116
refl 8
law 18118
subst 17873 8 51 18117 18119
imp 4168 1341
imp 1724 1398
imp 18122 89
imp 18123 89
imp 1368 18124
imp 18125 89
imp 18126 89
imp 4174 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 4173 18141
imp 18142 89
imp 18121 18143
imp 18144 89
= 373 193
subst 18146 17 112 18108 10636
spec 2011 168 4021
subst 18145 168 373 18147 18148
subst 10423 51 8 18120 18149
mp 2141 4021 18150
intro 18151
mp 17465 17872 18152
intro 18153
dne 18154
mp 2141 4021 18155
intro 18156
= 13 0
= 2 0
= 113 373
imp 18160 89
all 18161
imp 18162 89
imp 707 4062
imp 1570 18164
spec 4817 17 4820
spec 18165 168 18166
mp 1875 18167 4021
spec 102 17 4021
mp 18163 18168 18169
mp 2016 18107 18170
mp 2082 18171 4021
subst 6069 1 0 18172 6106
add0 0
law 18174
subst 18159 0 1 18173 18175
subst 18158 0 5 13146 18176
subst 17873 8 0 18177 18119
imp 10603 1000
imp 1795 1118
imp 18180 89
imp 18181 89
imp 10609 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 10608 18196
imp 18197 89
imp 18179 18198
imp 18199 89
imp 10603 18200
spec 1141 373 4021
spec 18201 168 18202
mp 2087 18203 13195
subst 10423 0 8 18178 18204
mp 2141 4021 18205
intro 18206
mp 10733 18157 18207
intro 18208
dne 18209
intro 18210
intro 18211
gen 18212
gen 18213
gen 18214
gen 18215
mp 2147 17464 18216
intro 18217
= 169 17
imp 18219 89
all 18220
imp 18221 89
imp 18222 1341
= 25 17
imp 18224 89
all 18225
imp 18226 89
= 1143 274
imp 1204 1398
imp 18229 89
imp 18230 89
imp 1040 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18227 18248
imp 18249 89
imp 18223 18250
imp 18251 89
* 52 51
= 18253 1
= 6340 5
= 7981 17
= 1393 5
imp 18257 17908
imp 1451 18258
imp 1547 18259
imp 1547 18260
imp 18256 18261
= 4084 112
imp 17934 1341
imp 1648 1398
imp 18265 89
imp 18266 89
imp 1906 18267
imp 18268 89
imp 18269 89
imp 17940 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 17939 18284
imp 18285 89
imp 18264 18286
imp 18287 89
imp 1394 18288
imp 1451 18289
imp 2226 18290
imp 16423 18291
imp 18263 18292
all 18293
= 2958 127
imp 17989 1341
imp 2278 1398
imp 18297 89
imp 18298 89
imp 1613 18299
imp 18300 89
imp 18301 89
imp 17995 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 17994 18316
imp 18317 89
imp 18296 18318
imp 18319 89
imp 1394 18320
imp 1451 18321
imp 1075 18322
imp 1368 18323
imp 18295 18324
all 18325
all 18326
= 3330 584
imp 18328 89
all 18329
imp 18330 89
imp 18331 1341
= 1219 795
imp 1294 1398
imp 18334 89
imp 18335 89
imp 3364 18336
imp 18337 89
imp 18338 89
imp 18333 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 5258 18353
imp 18354 89
imp 18332 18355
imp 18356 89
imp 1394 18357
imp 1109 18358
imp 1204 18359
imp 1040 18360
imp 18228 18361
all 18362
all 18363
all 18364
= 1207 591
imp 18366 89
all 18367
imp 18368 89
imp 18369 1212
= 2756 591
imp 18371 89
all 18372
imp 18373 89
= 2761 1004
imp 2786 1300
imp 18376 89
imp 18377 89
imp 1257 18378
imp 18379 89
imp 18380 89
imp 18375 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18374 18395
imp 18396 89
imp 18370 18397
imp 18398 89
imp 1206 18399
imp 1109 18400
imp 1930 18401
imp 1180 18402
imp 17884 18403
all 18404
all 18405
all 18406
all 18407
imp 14669 1212
imp 8094 1303
imp 18410 89
imp 18411 89
imp 14675 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 14674 18426
imp 18427 89
imp 18409 18428
imp 18429 89
imp 1206 18430
imp 1109 18431
imp 1204 18432
imp 1906 18433
imp 16806 18434
all 18435
all 18436
all 18437
all 18438
all 18439
spec 1335 5 4021
spec 18440 5 18441
spec 18408 51 18442
spec 18365 0 18443
spec 18327 1 18444
spec 18294 1 18445
spec 18262 51 18446
add0 5
law 18448
mp 18255 18447 18449
mp 952 18450 4021
mp 952 18451 4021
mp 938 18452 4021
* 9131 51
= 18454 1
= 18454 52
refl 18253
law 18457
subst 18456 52 1 9569 18458
subst 18455 52 1 9569 18459
mp 18254 18453 18460
mp 18252 4021 18461
intro 18462
gen 18463
mp 987 16369 18464
intro 18465
dne 18466
gen 18467
mp 2012 18218 18468
intro 18469
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 18474 18475
* 591 193
= 18477 18474
= 591 584
imp 18478 18479
* 762 193
= 18481 221
= 762 5
imp 18482 18483
all 18484
spec 229 584 4021
spec 18485 274 18486
spec 18480 1 18487
= 9183 4828
* 591 421
= 18490 1
* 274 69
* 69 274
* 421 584
= 18494 1
* 584 421
= 1 18496
= 18496 1
= 18496 4828
refl 18492
law 18500
subst 18499 69 6309 9084 18501
subst 18498 10903 10889 11060 18502
subst 18497 18492 10889 18503 18501
= 18494 4829
refl 18493
law 18506
subst 18505 69 6309 9084 18507
subst 18495 11148 10889 11194 18508
subst 18495 10889 18492 18504 18509
= 1 18494
imp 8134 11367
imp 3901 11403
imp 18513 89
imp 18514 89
imp 8164 18515
imp 18516 89
imp 18517 89
imp 8140 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
imp 8139 18532
imp 18533 89
imp 18512 18534
imp 18535 89
imp 8646 11433
imp 5416 11469
imp 18538 89
imp 18539 89
imp 8235 18540
imp 18541 89
imp 18542 89
imp 8652 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 8651 18557
imp 18558 89
imp 18537 18559
imp 18560 89
* 328 584
= 18562 127
imp 10750 18563
imp 12193 18564
imp 12386 18565
imp 12362 18566
imp 18561 18567
imp 8722 11536
imp 5522 11583
imp 18570 89
imp 18571 89
imp 8763 18572
imp 18573 89
imp 18574 89
imp 8728 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 8727 18589
imp 18590 89
imp 18569 18591
imp 18592 89
= 11637 274
imp 10284 18594
imp 1294 18595
imp 12444 18596
imp 12420 18597
imp 18593 18598
all 18599
imp 8809 11650
imp 8876 11723
imp 18602 89
imp 18603 89
imp 8852 18604
imp 18605 89
imp 18606 89
imp 8817 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 8815 18621
imp 18622 89
imp 18601 18623
imp 18624 89
imp 2786 11774
imp 8094 18626
imp 12478 18627
imp 18625 18628
all 18629
all 18630
imp 12489 11786
imp 12522 11859
imp 18633 89
imp 18634 89
imp 8963 18635
imp 18636 89
imp 18637 89
imp 12498 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 12496 18652
imp 18653 89
imp 18632 18654
imp 18655 89
imp 3901 11884
imp 8164 18657
imp 8140 18658
imp 18656 18659
all 18660
all 18661
all 18662
spec 12663 274 12740
spec 18663 127 18664
spec 18631 112 18665
spec 18600 17 18666
spec 18568 5 18667
mp 18536 18668 4021
mp 12311 18669 4021
mp 12193 18670 4021
mp 1906 18671 4021
mp 1075 18672 4021
subst 18511 18493 112 18673 18507
subst 4826 18493 18492 18510 18674
subst 12873 112 18492 18675 12750
subst 9088 9078 9046 12874 9086
= 18490 9183
* 584 69
refl 18679
law 18680
subst 18678 69 6309 9084 18681
subst 18491 9170 9046 9220 18682
subst 18491 9046 9078 18677 18683
subst 18491 9078 18492 18676 18684
subst 18489 69 193 4021 18685
mp 18476 18488 18686
mp 18473 4021 18687
intro 18688
gen 18689
mp 10765 10848 18690
intro 18691
dne 18692
mp 18472 4021 18693
intro 18694
gen 18695
mp 8425 8426 18696
intro 18697
dne 18698
mp 18471 4021 18699
intro 18700
gen 18701
mp 10752 10753 18702
intro 18703
dne 18704
mp 15710 4021 18705
intro 18706
gen 18707
mp 10752 10753 18708
intro 18709
dne 18710
mp 37 4021 18711
intro 18712
gen 18713
mp 1879 10738 18714
intro 18715
dne 18716
mp 104 4021 18717
intro 18718
spec 13108 1 13140
mp 1875 18720 4021
mp 1979 18721 4021
subst 6069 1 0 18722 6106
subst 6065 0 1 18723 13143
mp 104 4021 18724
intro 18725
mp 10733 18719 18726
intro 18727
dne 18728
intro 18729
intro 18730
gen 18731
gen 18732
gen 18733
gen 18734
mp 1985 18470 18735
intro 18736
mp 1842 4021 4021
intro 18738
intro 18739
mp 1865 4021 18740
intro 18741
dne 18742
mp 1841 18743 4021
intro 18744
intro 18745
gen 18746
gen 18747
gen 18748
mp 1871 18737 18749
intro 18750
imp 1478 235
all 18752
imp 1836 18753
all 18754
imp 1451 235
all 18756
ind 1836
spec 1453 1 4021
mp 1451 18759 4021
subst 6069 1 51 18760 6106
spec 314 0 4021
subst 235 51 1 18761 18762
intro 18763
gen 18764
mp 18757 18758 18765
imp 4136 2452
imp 18767 89
imp 18768 89
imp 254 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
= 5 378
imp 18778 89
imp 1109 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18777 18784
spec 1522 5 4021
spec 18785 1 18786
mp 1478 18787 4021
subst 13106 5 1513 4021 13145
= 231 373
imp 18790 89
all 18791
imp 18792 89
= 231 640
imp 18794 89
all 18795
imp 18796 89
imp 235 18797
imp 4054 18798
spec 326 168 4021
spec 18799 1 18800
mp 18793 18801 7777
imp 1109 235
spec 18803 1 4021
mp 1512 18804 4021
mp 235 18802 18805
subst 235 1513 5 18789 18806
intro 18807
mp 1514 4021 4021
intro 18809
intro 18810
mp 1516 4021 18811
intro 18812
dne 18813
mp 1514 18808 18814
intro 18815
mp 1512 4021 4021
intro 18817
intro 18818
mp 1516 4021 18819
intro 18820
dne 18821
mp 1512 18816 18822
intro 18823
mp 1517 18824 4021
mp 319 4021 18825
intro 18826
gen 18827
mp 1519 18788 18828
intro 18829
dne 18830
intro 18831
gen 18832
intro 18833
gen 18834
mp 18755 18766 18835
mp 1837 18751 18836
intro 18837
imp 10454 16992
imp 4398 17004
imp 18840 89
imp 18841 89
imp 10484 18842
imp 18843 89
imp 18844 89
imp 10460 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
imp 10459 18859
imp 18860 89
imp 18839 18861
imp 18862 89
imp 17651 6272
* 59 2739
= 18865 17
imp 18866 89
imp 1109 18867
imp 18868 89
imp 18869 89
imp 3523 18870
imp 18871 89
imp 18872 89
imp 10568 18873
imp 18874 89
imp 18875 89
imp 17657 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 17656 18890
imp 18891 89
imp 18864 18892
imp 18893 89
imp 17721 6998
* 59 2734
= 18896 17
imp 18897 89
imp 1109 18898
imp 18899 89
imp 18900 89
imp 7084 18901
imp 18902 89
imp 18903 89
imp 11773 18904
imp 18905 89
imp 18906 89
imp 17727 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 17726 18921
imp 18922 89
imp 18895 18923
imp 18924 89
* 635 1
* 1083 18926
* 18927 1002
= 18928 10883
s 10880
+ 18930 1
= 18931 4900
imp 18932 89
all 18933
imp 18934 89
+ 4905 10880
= 17 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
imp 18935 18941
imp 18942 89
imp 18943 89
imp 7005 18944
imp 18945 89
imp 18946 89
imp 254 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
s 10881
+ 18956 1
= 18957 2033
imp 18958 89
all 18959
imp 18960 89
+ 2038 10881
= 17 18962
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
imp 18961 18967
imp 18968 89
imp 18969 89
imp 2030 18970
imp 18971 89
imp 18972 89
imp 254 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
+ 861 635
= 18982 1048
+ 1048 861
= 18984 1013
imp 2030 4959
imp 18986 89
imp 18987 89
imp 254 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
* 10883 1
* 18997 1796
= 18998 10880
= 1796 0
imp 11366 19000
* 59 4718
= 19002 17
imp 19003 89
imp 1109 19004
imp 19005 89
imp 19006 89
imp 5676 19007
imp 19008 89
imp 19009 89
imp 11397 19010
imp 19011 89
imp 19012 89
imp 11373 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 11372 19027
imp 19028 89
imp 19001 19029
imp 19030 89
imp 18999 19031
imp 18996 19032
imp 11332 19033
imp 11359 19034
imp 18985 19035
+ 1013 1048
= 19037 1153
= 737 1699
imp 19039 89
all 19040
imp 19041 89
+ 1704 112
= 17 19043
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
imp 19042 19048
imp 19049 89
imp 19050 89
imp 1696 19051
imp 19052 89
imp 19053 89
imp 254 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
= 16999 10881
= 2227 0
imp 11432 19064
* 59 5354
= 19066 17
imp 19067 89
imp 1109 19068
imp 19069 89
imp 19070 89
imp 5779 19071
imp 19072 89
imp 19073 89
imp 11463 19074
imp 19075 89
imp 19076 89
imp 11439 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 11438 19091
imp 19092 89
imp 19065 19093
imp 19094 89
imp 19063 19095
imp 19062 19096
imp 4398 19097
imp 11522 19098
imp 19038 19099
all 19100
+ 1153 1013
= 19102 1621
= 737 1770
imp 19104 89
all 19105
imp 19106 89
+ 1775 112
= 17 19108
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
imp 19107 19113
imp 19114 89
imp 19115 89
imp 1767 19116
imp 19117 89
imp 19118 89
imp 254 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
= 2739 0
imp 11535 19128
* 59 5460
= 19130 17
imp 19131 89
imp 1109 19132
imp 19133 89
imp 19134 89
imp 5889 19135
imp 19136 89
imp 19137 89
imp 11577 19138
imp 19139 89
imp 19140 89
imp 11542 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 11541 19155
imp 19156 89
imp 19129 19157
imp 19158 89
imp 18866 19159
imp 19127 19160
imp 3523 19161
imp 10568 19162
imp 19103 19163
all 19164
all 19165
= 2734 0
imp 11649 19167
* 59 7563
= 19169 17
imp 19170 89
imp 1109 19171
imp 19172 89
imp 19173 89
imp 11717 19174
imp 19175 89
imp 19176 89
imp 11693 19177
imp 19178 89
imp 19179 89
imp 11657 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 11655 19194
imp 19195 89
imp 19168 19196
imp 19197 89
imp 18897 19198
imp 1109 19199
imp 7084 19200
imp 11773 19201
imp 17727 19202
all 19203
all 19204
all 19205
imp 11785 1212
imp 11853 1300
imp 19208 89
imp 19209 89
imp 11829 19210
imp 19211 89
imp 19212 89
imp 11793 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 11791 19227
imp 19228 89
imp 19207 19229
imp 19230 89
imp 1206 19231
imp 1109 19232
imp 5676 19233
imp 11397 19234
imp 11373 19235
all 19236
all 19237
all 19238
all 19239
= 1143 1230
= 11892 584
imp 19242 89
all 19243
imp 19244 89
imp 19245 1212
= 1214 3488
imp 19247 89
all 19248
imp 19249 89
= 1219 5744
imp 11940 1303
imp 19252 89
imp 19253 89
imp 19251 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19250 19268
imp 19269 89
imp 19246 19270
imp 19271 89
imp 1206 19272
imp 1109 19273
imp 1204 19274
imp 11463 19275
imp 19241 19276
all 19277
all 19278
all 19279
all 19280
all 19281
spec 1335 1048 4021
spec 19282 861 19283
spec 19240 1002 19284
spec 19206 635 19285
spec 19166 10883 19286
spec 19101 1083 19287
spec 19036 18926 19288
= 18984 1
+ 861 274
s 19291
+ 1048 584
s 19293
= 19294 193
refl 19292
law 19296
subst 19295 19291 591 4021 19297
+ 51 5215
+ 51 19299
= 1 19294
= 19294 1
+ 19299 51
+ 51 5225
+ 19304 51
= 19305 1
+ 5215 51
+ 51 19307
+ 5225 51
+ 51 19309
= 19310 231
= 19309 1
+ 274 9126
+ 584 231
+ 51 1214
= 19314 19315
+ 591 8
+ 5 2756
= 19317 19318
all 19319
spec 34 274 4021
spec 19320 51 19321
spec 19316 584 19322
+ 274 3060
+ 584 3062
= 19325 1214
refl 19324
law 19327
subst 19326 3060 9126 9156 19328
+ 584 2756
= 5230 19330
+ 5269 1
= 19332 19317
all 19333
spec 23 274 4021
spec 19334 584 19335
spec 19331 51 19336
subst 19312 19324 19313 19329 19337
subst 19312 19313 19299 19323 19338
refl 19308
law 19340
subst 19311 19307 19299 19339 19341
+ 19304 1
+ 51 5230
= 19343 19344
spec 12157 5215 12158
spec 19345 51 19346
subst 19306 19308 19300 19342 19347
s 19299
= 1 19305
+ 19299 0
s 19351
+ 19304 0
s 19353
= 19354 193
add0 19299
law 19356
refl 19352
law 19358
subst 19355 19351 19299 19357 19359
addS 19299 0
law 19361
subst 19306 19352 19349 19360 19362
refl 19303
law 19364
subst 19350 19303 19349 19363 19365
= 19293 1
+ 9126 274
+ 9128 584
= 19369 1
+ 51 2227
+ 51 2739
= 19372 231
spec 9154 274 9155
refl 19371
law 19375
subst 19373 2227 5215 19374 19376
+ 9128 1
+ 51 2756
= 19378 19379
spec 12157 584 12158
spec 19380 274 19381
subst 19370 19371 19299 19377 19382
= 19293 5182
= 1048 1
= 1 3062
= 3062 1
= 11117 193
add0 584
law 19389
refl 5190
law 19391
subst 19388 5189 584 19390 19392
addS 584 0
law 19394
subst 19387 5190 861 19393 19395
refl 3060
law 19397
subst 19386 3060 861 19396 19398
subst 19385 3060 9126 9156 19399
refl 19291
law 19401
subst 19384 861 9126 19400 19402
subst 19367 19368 19299 19383 19403
subst 19295 19291 19299 19404 19297
subst 19302 19349 19303 19366 19405
subst 19302 19303 19300 19348 19406
subst 19301 19292 19300 19407 19297
+ 9126 5179
+ 9128 9126
= 19410 1
+ 584 5179
+ 51 19412
+ 591 9126
+ 51 19414
= 19415 231
= 19414 1
+ 591 231
= 19418 19379
+ 762 8
+ 5 3860
= 19420 19421
all 19422
spec 34 584 4021
spec 19423 51 19424
spec 19419 274 19425
subst 19417 19371 19299 19377 19426
refl 19413
law 19428
subst 19416 19412 19299 19427 19429
spec 19380 5179 19381
subst 19411 19413 19300 19430 19431
+ 9126 635
+ 9128 861
= 19434 19378
refl 19433
law 19436
subst 19435 635 5179 5211 19437
+ 1 861
= 18984 19439
refl 18982
law 19441
subst 19440 861 9126 19400 19442
subst 19290 19433 19409 19438 19443
subst 19290 19409 19300 19432 19444
subst 19290 19300 19292 19408 19445
subst 19290 19292 1048 19298 19446
mp 18983 19289 19447
mp 11332 19448 12304
* 1621 112
s 19450
+ 19451 1
= 19452 1699
imp 19453 89
all 19454
imp 19455 89
+ 1704 19450
= 17 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
imp 19464 89
imp 1696 19465
imp 19466 89
imp 19467 89
imp 254 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 10806 19476
spec 984 584 4021
spec 19477 5 19478
mp 1930 19479 4021
mp 18981 19449 19480
spec 10312 1 10313
mp 10750 19482 4021
mp 18955 19481 19483
* 10883 1083
* 19485 1796
= 19486 1
* 5 18926
* 19488 127
* 861 19489
* 1083 1
* 19491 112
* 635 19492
+ 19490 19493
* 17 1083
* 19495 274
* 1048 19496
* 10884 127
* 861 19498
+ 19497 19499
= 19500 1
+ 15349 8591
* 1048 112
+ 19503 8593
* 193 112
= 19504 19505
= 1 762
= 1 19293
subst 19508 19291 591 4021 19402
refl 591
law 19510
subst 19507 591 19291 19509 19511
= 19504 1
+ 9597 4926
+ 17 19514
+ 17 19515
* 19292 17
* 19294 112
= 1 19518
= 19518 1
* 19300 17
+ 51 19304
* 19522 112
= 19523 1
* 19299 17
+ 6308 19525
* 19304 112
+ 9707 19527
= 19528 1
+ 17 19525
+ 112 19527
= 19531 113
= 19527 1
* 5215 17
+ 6308 19534
* 5225 112
+ 9707 19536
= 19537 1
+ 17 19534
+ 112 19536
= 19540 113
= 19536 1
+ 9705 4787
+ 9708 4798
= 19544 1
+ 9597 4787
+ 9651 4798
+ 9651 1
= 19547 19548
refl 19546
law 19550
subst 19549 4787 4926 9186 19551
+ 1 4798
= 19544 19553
refl 19543
law 19555
subst 19554 9705 9597 9714 19556
subst 19545 19546 19514 19552 19557
* 5225 1
+ 4828 9183
= 19559 19560
spec 11071 584 11072
spec 19561 17 19562
subst 19542 19543 19514 19558 19563
refl 19539
law 19565
subst 19541 19534 19514 19564 19566
+ 1 19536
= 19537 19568
refl 19535
law 19570
subst 19569 6308 17 9720 19571
subst 19538 19539 19515 19567 19572
* 19304 1
+ 55 19559
= 19574 19575
spec 6320 5215 6321
spec 19576 17 19577
subst 19533 19535 19515 19573 19578
refl 19530
law 19580
subst 19532 19525 19515 19579 19581
+ 1 19527
= 19528 19583
refl 19526
law 19585
subst 19584 6308 17 9720 19586
subst 19529 19530 19516 19582 19587
* 19522 1
+ 55 19574
= 19589 19590
spec 6320 19299 6321
spec 19591 17 19592
subst 19524 19526 19516 19588 19593
= 19518 2401
refl 19517
law 19596
subst 19595 19292 19300 19407 19597
subst 19520 19521 19516 19594 19598
subst 19519 19517 19516 19599 19597
+ 17 4926
+ 19601 9649
+ 112 12761
+ 19603 9652
= 19604 1
+ 4926 9649
+ 17 19606
+ 12761 9652
+ 112 19608
= 19609 113
= 19608 1
+ 4926 9597
+ 17 19612
+ 12761 9651
+ 112 19614
= 19615 113
+ 12761 1
+ 1 12761
= 19617 19618
spec 15 4926 4021
spec 19619 9597 19620
refl 19613
law 19622
subst 19616 19612 19514 19621 19623
+ 12761 113
+ 112 19617
= 19625 19626
* 127 762
+ 19628 8
+ 19628 1
+ 5 19630
= 19629 19631
all 19632
spec 34 4926 4021
spec 19633 17 19634
spec 19627 9597 19635
subst 19611 19613 19515 19624 19636
refl 19607
law 19638
subst 19610 19606 19515 19637 19639
+ 19603 1
= 19641 19626
+ 9691 1
+ 127 8
= 19643 19644
all 19645
spec 23 17 4021
spec 19646 4926 19647
spec 19642 9649 19648
subst 19605 19607 19516 19640 19649
+ 19601 8591
+ 19603 8593
= 19652 19641
refl 19651
law 19654
subst 19653 8591 9649 9735 19655
+ 1 8593
= 19504 19657
= 19503 1
* 9126 17
* 9128 112
= 19661 1
+ 6308 4787
+ 9707 4798
= 19664 1
+ 17 4787
+ 112 4798
= 19667 113
refl 19666
law 19669
subst 19668 4787 4926 9186 19670
= 19664 19553
refl 19663
law 19673
subst 19672 6308 17 9720 19674
subst 19665 19666 19601 19671 19675
spec 9233 17 9234
subst 19662 19663 19601 19676 19677
= 19503 2401
refl 15349
law 19680
subst 19679 861 9126 19400 19681
subst 19659 19660 19601 19678 19682
refl 19502
law 19684
subst 19658 15349 19601 19683 19685
subst 19513 19651 19602 19656 19686
subst 19513 19602 19516 19650 19687
subst 19513 19516 19517 19600 19688
subst 19506 19291 591 19512 19689
* 1048 1
+ 19691 19499
= 19692 19504
= 1 19496
= 3465 591
imp 8064 1212
imp 8094 18378
imp 19697 89
imp 19698 89
imp 8070 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 8069 19713
imp 19714 89
imp 19696 19715
imp 19716 89
= 3460 762
= 9621 112
imp 18996 19719
imp 1906 19720
imp 12193 19721
imp 19718 19722
imp 18536 19723
= 5623 795
= 2658 127
imp 19062 19726
imp 2278 19727
imp 12386 19728
imp 19725 19729
imp 18561 19730
all 19731
= 5618 1004
imp 19127 13958
imp 1294 19734
imp 1257 19735
imp 19733 19736
imp 18593 19737
all 19738
all 19739
imp 1109 1296
imp 2786 19741
imp 8094 19742
imp 8070 19743
imp 18625 19744
all 19745
all 19746
all 19747
imp 12489 1212
imp 12522 1300
imp 19750 89
imp 19751 89
imp 8963 19752
imp 19753 89
imp 19754 89
imp 12498 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
imp 12496 19769
imp 19770 89
imp 19749 19771
imp 19772 89
imp 3901 1553
imp 8164 19774
imp 8140 19775
imp 19773 19776
all 19777
all 19778
all 19779
all 19780
= 12561 584
imp 19782 89
all 19783
imp 19784 89
imp 19785 1212
= 1214 1258
imp 19787 89
all 19788
imp 19789 89
= 1219 5381
imp 12607 1303
imp 19792 89
imp 19793 89
imp 19791 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 19790 19808
imp 19809 89
imp 19786 19810
imp 19811 89
= 1143 1229
imp 8235 1554
imp 19813 19814
imp 19812 19815
all 19816
all 19817
all 19818
all 19819
all 19820
spec 1563 591 4021
spec 19821 584 19822
spec 19781 127 19823
spec 19748 635 19824
spec 19740 17 19825
spec 19732 5 19826
spec 19724 18926 19827
mp 19717 19828 4021
= 3460 1
subst 19508 19291 19299 19404 19402
= 3460 2756
refl 3465
law 19833
subst 19832 635 5179 5211 19834
subst 19830 19412 19299 19427 19835
subst 19830 19299 19291 19831 19836
subst 19830 19291 591 4021 19837
mp 19695 19829 19838
mp 1906 19839 4021
mp 1930 19840 4021
mp 18955 19841 19483
refl 19489
law 19843
subst 19694 19489 17 19842 19844
* 861 1
+ 19503 19846
= 19847 19504
= 1 19498
= 19291 591
imp 17690 13956
imp 7084 13962
imp 19852 89
imp 19853 89
imp 8094 19854
imp 19855 89
imp 19856 89
imp 17696 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 17695 19871
imp 19872 89
imp 19851 19873
imp 19874 89
= 5109 1013
imp 19876 89
all 19877
imp 19878 89
imp 19879 1212
= 5092 795
imp 19881 89
all 19882
imp 19883 89
= 5640 1266
imp 5676 1300
imp 19886 89
imp 19887 89
imp 8164 19888
imp 19889 89
imp 19890 89
imp 19885 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19884 19905
imp 19906 89
imp 19880 19907
imp 19908 89
= 19293 762
* 18997 127
= 19911 112
imp 10284 19912
imp 11332 19913
imp 12193 19914
imp 19910 19915
imp 19909 19916
= 5847 1153
imp 19918 89
all 19919
imp 19920 89
imp 19921 11367
= 5109 1004
imp 19923 89
all 19924
imp 19925 89
= 5742 1229
imp 5779 11403
imp 19928 89
imp 19929 89
imp 8235 19930
imp 19931 89
imp 19932 89
imp 19927 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19926 19947
imp 19948 89
imp 19922 19949
imp 19950 89
+ 1013 591
= 19952 795
= 1649 127
imp 10806 19954
imp 4398 19955
imp 12386 19956
imp 19953 19957
imp 19951 19958
all 19959
= 8718 1621
imp 19961 89
all 19962
imp 19963 89
imp 19964 11433
= 5847 1145
imp 19966 89
all 19967
imp 19968 89
= 5852 1258
imp 5889 11469
imp 19971 89
imp 19972 89
imp 8763 19973
imp 19974 89
imp 19975 89
imp 19970 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19969 19990
imp 19991 89
imp 19965 19992
imp 19993 89
+ 1153 762
= 19995 1004
imp 12273 2659
imp 3523 19997
imp 1257 19998
imp 19996 19999
imp 19994 20000
all 20001
all 20002
= 8805 1586
imp 20004 89
all 20005
imp 20006 89
imp 20007 11536
= 8718 1266
imp 20009 89
all 20010
imp 20011 89
= 11656 1221
imp 11717 11583
imp 20014 89
imp 20015 89
imp 8852 20016
imp 20017 89
imp 20018 89
imp 20013 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 20012 20033
imp 20034 89
imp 20008 20035
imp 20036 89
imp 1109 13958
imp 7084 20038
imp 8094 20039
imp 17696 20040
imp 20037 20041
all 20042
all 20043
all 20044
= 8917 1267
imp 20046 89
all 20047
imp 20048 89
imp 20049 1212
= 8805 1229
imp 20051 89
all 20052
imp 20053 89
= 11792 3867
imp 8963 19210
imp 20056 89
imp 20057 89
imp 20055 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20054 20072
imp 20073 89
imp 20050 20074
imp 20075 89
imp 5676 1553
imp 8164 20077
imp 19885 20078
imp 20076 20079
all 20080
all 20081
all 20082
all 20083
spec 19821 861 19822
spec 20084 112 20085
spec 20045 274 20086
spec 20003 17 20087
spec 19960 1083 20088
spec 19917 1 20089
mp 19875 20090 4021
mp 19850 20091 4021
mp 1906 20092 4021
mp 18981 20093 19480
mp 10750 20094 4021
refl 19492
law 20096
subst 19849 19492 17 20095 20097
subst 19848 17 19492 20098 19685
subst 19693 17 19489 19845 20099
subst 19501 19502 10883 19690 20100
* 1 2464
* 5 869
* 1 20103
* 274 584
* 112 20105
* 5 20106
* 1 20107
* 5 9651
* 1 20109
* 5 127
* 1 20111
* 127 274
* 5 20113
* 1 20114
* 127 20105
* 5 20116
* 1 20117
* 5 15383
* 1 20119
+ 20118 20120
+ 20115 20121
+ 20112 20122
+ 20110 20123
+ 20108 20124
+ 20104 20125
+ 20102 20126
= 1 19500
+ 20108 20110
+ 20104 20129
+ 20102 20130
+ 20123 20131
* 17 20105
* 5 20133
* 584 591
* 274 20135
* 17 20136
* 5 20137
+ 20138 10892
+ 20134 20139
+ 10889 20140
* 5 15192
* 17 15383
* 5 20143
* 127 20135
* 17 20145
* 5 20146
* 127 591
* 17 20148
* 5 20149
+ 20147 20150
+ 20144 20151
+ 20142 20152
+ 20141 20153
= 20154 1
+ 20110 20122
+ 20108 20156
+ 20104 20157
+ 20102 20158
+ 20112 20159
+ 20150 20140
+ 20147 20161
+ 20144 20162
+ 20142 20163
+ 10889 20164
= 20165 1
+ 20112 20158
+ 20102 20167
+ 10889 20163
+ 20142 20169
+ 20142 1
= 20170 20171
= 20169 1
+ 20112 20157
+ 20104 20174
+ 10889 20162
+ 20144 20176
+ 20144 1
= 20177 20178
= 20176 1
+ 20112 20156
+ 20108 20181
+ 10889 20161
+ 20147 20183
+ 20147 1
= 20184 20185
+ 20150 1
+ 10889 20187
+ 10889 1
+ 20150 20189
= 20188 20190
+ 10911 8
+ 5 10913
= 20192 20193
all 20194
spec 34 20112 4021
spec 20195 20110 20196
spec 20191 20122 20197
refl 20182
law 20199
subst 20186 20181 20124 20198 20200
+ 10889 20185
+ 20147 20189
= 20202 20203
spec 20195 20108 20196
spec 20204 20156 20205
subst 20180 20182 20125 20201 20206
refl 20175
law 20208
subst 20179 20174 20125 20207 20209
+ 10889 20178
+ 20144 20189
= 20211 20212
spec 20195 20104 20196
spec 20213 20157 20214
subst 20173 20175 20126 20210 20215
refl 20168
law 20217
subst 20172 20167 20126 20216 20218
+ 10889 20171
+ 20142 20189
= 20220 20221
spec 20195 20102 20196
spec 20222 20158 20223
subst 20166 20168 20127 20219 20224
+ 20122 20131
+ 20112 20226
+ 20140 20153
+ 10889 20228
= 20229 20189
= 20228 1
+ 20110 20121
+ 20108 20232
+ 20104 20233
+ 20102 20234
+ 20115 20235
+ 20150 20139
+ 20147 20237
+ 20144 20238
+ 20142 20239
+ 20134 20240
= 20241 1
+ 20115 20234
+ 20102 20243
+ 20134 20239
+ 20142 20245
= 20246 20171
= 20245 1
+ 20115 20233
+ 20104 20249
+ 20134 20238
+ 20144 20251
= 20252 20178
= 20251 1
+ 20115 20232
+ 20108 20255
+ 20134 20237
+ 20147 20257
= 20258 20185
+ 20134 20187
+ 20134 1
+ 20150 20261
= 20260 20262
* 112 20135
* 17 20264
+ 20265 8
+ 20265 1
+ 5 20267
= 20266 20268
all 20269
spec 34 20115 4021
spec 20270 20110 20271
spec 20263 20121 20272
refl 20256
law 20274
subst 20259 20255 20156 20273 20275
+ 20134 20185
+ 20147 20261
= 20277 20278
spec 20270 20108 20271
spec 20279 20232 20280
subst 20254 20256 20157 20276 20281
refl 20250
law 20283
subst 20253 20249 20157 20282 20284
+ 20134 20178
+ 20144 20261
= 20286 20287
spec 20270 20104 20271
spec 20288 20233 20289
subst 20248 20250 20158 20285 20290
refl 20244
law 20292
subst 20247 20243 20158 20291 20293
+ 20134 20171
+ 20142 20261
= 20295 20296
spec 20270 20102 20271
spec 20297 20234 20298
subst 20242 20244 20159 20294 20299
+ 20121 20131
+ 20115 20301
+ 20139 20153
+ 20134 20303
= 20304 20261
= 20303 1
+ 20110 20120
+ 20108 20307
+ 20104 20308
+ 20102 20309
+ 20118 20310
+ 20150 10892
+ 20147 20312
+ 20144 20313
+ 20142 20314
+ 20138 20315
= 20316 1
+ 20118 20309
+ 20102 20318
+ 20138 20314
+ 20142 20320
= 20321 20171
= 20320 1
+ 20118 20308
+ 20104 20324
+ 20138 20313
+ 20144 20326
= 20327 20178
= 20326 1
+ 20118 20307
+ 20108 20330
+ 20138 20312
+ 20147 20332
= 20333 20185
+ 20138 20187
+ 20138 1
+ 20150 20336
= 20335 20337
* 591 762
* 584 20339
* 112 20340
* 17 20341
+ 20342 8
+ 20342 1
+ 5 20344
= 20343 20345
all 20346
spec 34 20118 4021
spec 20347 20110 20348
spec 20338 20120 20349
refl 20331
law 20351
subst 20334 20330 20232 20350 20352
+ 20138 20185
+ 20147 20336
= 20354 20355
spec 20347 20108 20348
spec 20356 20307 20357
subst 20329 20331 20233 20353 20358
refl 20325
law 20360
subst 20328 20324 20233 20359 20361
+ 20138 20178
+ 20144 20336
= 20363 20364
spec 20347 20104 20348
spec 20365 20308 20366
subst 20323 20325 20234 20362 20367
refl 20319
law 20369
subst 20322 20318 20234 20368 20370
+ 20138 20171
+ 20142 20336
= 20372 20373
spec 20347 20102 20348
spec 20374 20309 20375
subst 20317 20319 20235 20371 20376
+ 20120 20131
+ 20118 20378
+ 10892 20153
+ 20138 20380
= 20381 20336
= 20380 1
+ 20120 20130
+ 20102 20384
+ 10892 20152
+ 20142 20386
= 20387 20171
= 20386 1
+ 20120 20129
+ 20104 20390
+ 10892 20151
+ 20144 20392
= 20393 20178
= 20392 1
+ 20120 20110
+ 20108 20396
+ 10892 20150
+ 20147 20398
= 20399 20185
+ 10892 1
+ 1 10892
= 20401 20402
spec 15 20120 4021
spec 20403 20110 20404
refl 20397
law 20406
subst 20400 20396 20307 20405 20407
+ 10892 20185
+ 20147 20401
= 20409 20410
* 112 10899
* 17 20412
+ 20413 8
+ 20413 1
+ 5 20415
= 20414 20416
all 20417
spec 34 20120 4021
spec 20418 20108 20419
spec 20411 20110 20420
subst 20395 20397 20308 20408 20421
refl 20391
law 20423
subst 20394 20390 20308 20422 20424
+ 10892 20178
+ 20144 20401
= 20426 20427
spec 20418 20104 20419
spec 20428 20129 20429
subst 20389 20391 20309 20425 20430
refl 20385
law 20432
subst 20388 20384 20309 20431 20433
+ 10892 20171
+ 20142 20401
= 20435 20436
spec 20418 20102 20419
spec 20437 20130 20438
subst 20383 20385 20310 20434 20439
refl 20379
law 20441
subst 20382 20378 20310 20440 20442
+ 20139 1
+ 20138 20401
= 20444 20445
+ 20342 5
+ 20447 1
= 20448 20343
all 20449
spec 23 20118 4021
spec 20450 20120 20451
spec 20446 20131 20452
subst 20306 20379 20311 20443 20453
subst 20306 20311 20235 20377 20454
refl 20302
law 20456
subst 20305 20301 20235 20455 20457
+ 20140 1
+ 20134 20444
= 20459 20460
+ 20265 5
+ 20462 1
= 20463 20266
all 20464
spec 23 20115 4021
spec 20465 20121 20466
spec 20461 20131 20467
subst 20231 20302 20236 20458 20468
subst 20231 20236 20159 20300 20469
refl 20227
law 20471
subst 20230 20226 20159 20470 20472
+ 20141 1
+ 10889 20459
= 20474 20475
+ 10911 5
+ 20477 1
= 20478 20192
all 20479
spec 23 20112 4021
spec 20480 20122 20481
spec 20476 20131 20482
subst 20155 20227 20160 20473 20483
subst 20155 20160 20127 20225 20484
+ 20123 19493
+ 20141 19499
= 20487 20474
= 19499 1
+ 20102 20110
* 5179 20490
+ 20142 20150
* 9126 20492
= 20493 1
+ 20104 20108
+ 20490 20495
+ 20144 20147
+ 20492 20497
= 20498 1
+ 20110 20495
+ 20102 20500
+ 20150 20497
+ 20142 20502
= 20503 20171
= 20502 1
+ 20110 20108
+ 20104 20506
+ 20150 20147
+ 20144 20508
= 20509 20178
+ 1 20150
= 20187 20511
spec 15 20110 4021
spec 20512 20108 20513
refl 20507
law 20515
subst 20510 20506 20129 20514 20516
+ 20150 20178
+ 20144 20187
= 20518 20519
* 274 762
* 112 20521
* 17 20522
+ 20523 8
+ 20523 1
+ 5 20525
= 20524 20526
all 20527
spec 34 20110 4021
spec 20528 20104 20529
spec 20520 20108 20530
subst 20505 20507 20130 20517 20531
refl 20501
law 20533
subst 20504 20500 20130 20532 20534
+ 20492 1
+ 20142 20187
= 20536 20537
* 17 869
+ 20539 5
+ 20540 1
+ 20539 8
= 20541 20542
all 20543
spec 23 20102 4021
spec 20544 20110 20545
spec 20538 20495 20546
subst 20499 20501 20131 20535 20547
* 51 20490
* 274 20490
+ 20549 20550
* 51 20492
* 584 20492
+ 20552 20553
= 20554 1
+ 20490 20550
+ 20492 20553
= 20557 20536
= 20553 1
* 274 20102
* 274 20110
+ 20560 20561
* 584 20142
* 584 20150
+ 20563 20564
= 20565 1
+ 20104 20561
+ 20144 20564
= 20568 20178
= 20564 1
* 274 20109
* 1 20571
* 584 20149
* 5 20573
= 20574 59
= 20573 1
* 274 9651
* 5 20577
* 584 20148
* 17 20579
= 20580 70
= 20579 1
* 869 584
* 15383 1
* 127 4828
= 20584 20585
* 4818 1
* 274 59
= 20587 20588
all 20589
spec 86 112 4021
spec 20590 274 20591
spec 20586 584 20592
* 15122 584
* 15140 591
= 20595 9080
spec 4830 112 4831
refl 20594
law 20598
subst 20596 15122 869 20597 20599
= 1 20595
* 15140 1
* 584 9116
= 20602 20603
spec 10945 112 10946
spec 20604 584 20605
subst 20601 20594 20577 20606 20599
subst 20582 20594 20583 20600 20607
subst 20582 20583 20106 20593 20608
refl 20578
law 20610
subst 20581 20577 20106 20609 20611
* 275 9651
spec 10958 9651 10959
* 4818 9651
* 4787 20148
* 1 20148
= 20616 20617
refl 20615
law 20619
subst 20618 4818 275 4832 20620
= 1 20616
spec 10971 9651 10972
subst 20622 20615 20571 20623 20620
subst 20576 20615 20613 20621 20624
subst 20576 20613 20578 20614 20625
subst 20576 20578 20107 20612 20626
refl 20572
law 20628
subst 20575 20571 20107 20627 20629
* 9561 20109
* 2327 1
* 5 4828
= 20632 20633
spec 85 274 9618
spec 20634 20109 20635
* 9664 20109
* 9196 20149
* 1 20149
= 20638 20639
refl 20637
law 20641
subst 20640 9664 9561 9668 20642
= 1 20638
* 9196 1
* 584 59
= 20645 20646
spec 10945 1 10946
spec 20647 20109 20648
subst 20644 20637 20561 20649 20642
subst 20570 20637 20631 20643 20650
subst 20570 20631 20572 20636 20651
subst 20570 20572 20108 20630 20652
refl 20567
law 20654
subst 20569 20561 20108 20653 20655
+ 1 20564
= 20565 20657
= 20563 1
* 274 2464
* 1 20660
* 584 15192
* 5 20662
= 20663 59
= 20662 1
* 5 15122
* 17 15140
= 20667 70
refl 20666
law 20669
subst 20668 15122 869 20597 20670
* 275 112
spec 10958 112 10959
* 4818 112
* 4787 127
= 20675 10693
refl 20674
law 20677
subst 20676 4818 275 4832 20678
= 1 20675
spec 10971 112 10972
subst 20680 20674 20660 20681 20678
subst 20665 20674 20672 20679 20682
subst 20665 20672 20666 20673 20683
subst 20665 20666 20103 20671 20684
refl 20661
law 20686
subst 20664 20660 20103 20685 20687
* 9561 2464
spec 20634 2464 20635
* 9664 2464
* 9196 15192
* 1 15192
= 20692 20693
refl 20691
law 20695
subst 20694 9664 9561 9668 20696
= 1 20692
spec 20647 2464 20648
subst 20698 20691 20560 20699 20696
subst 20659 20691 20689 20697 20700
subst 20659 20689 20661 20690 20701
subst 20659 20661 20104 20688 20702
refl 20562
law 20704
subst 20658 20560 20104 20703 20705
subst 20566 20567 20495 20656 20706
* 584 20171
+ 20563 4828
= 20708 20709
spec 11104 20102 11105
spec 20710 20110 20711
subst 20559 20562 20495 20707 20712
refl 20556
law 20714
subst 20558 20550 20495 20713 20715
+ 1 20553
= 20554 20717
= 20552 1
* 51 20102
* 51 20110
+ 20720 20721
* 51 20142
* 51 20150
+ 20723 20724
= 20725 1
+ 20102 20721
+ 20142 20724
= 20728 20171
spec 56 20110 4021
refl 20727
law 20731
subst 20729 20721 20110 20730 20732
+ 1 20724
= 20725 20734
spec 56 20102 4021
refl 20722
law 20737
subst 20735 20720 20102 20736 20738
subst 20726 20727 20490 20733 20739
* 51 20171
+ 20723 55
= 20741 20742
* 51 8
+ 240 55
= 20744 20745
all 20746
spec 74 51 4021
spec 20747 20102 20748
spec 20743 20110 20749
subst 20719 20722 20490 20740 20750
refl 20551
law 20752
subst 20718 20549 20490 20751 20753
subst 20555 20556 20496 20716 20754
spec 9727 20490 9728
subst 20494 20551 20496 20755 20756
subst 20494 20496 20131 20548 20757
* 5179 19492
* 9126 19498
= 20760 9725
= 19498 1
* 1 2327
+ 64 20763
* 20764 112
* 11143 127
= 20766 1
* 64 112
* 20763 112
+ 20768 20769
* 6309 127
* 10916 127
+ 20771 20772
= 20773 1
+ 20102 20769
+ 20142 20772
= 20776 20171
= 20772 1
* 2327 112
* 1 20779
* 9052 127
* 5 20781
= 20782 59
= 20781 1
* 5 9708
* 591 127
* 17 20786
= 20787 70
spec 9184 112 9185
refl 20785
law 20790
subst 20788 9708 9651 20789 20791
spec 9193 112 9194
subst 20784 20785 20109 20792 20793
refl 20780
law 20795
subst 20783 20779 20109 20794 20796
* 10916 1
* 5 9191
= 20798 20799
spec 85 2327 9618
spec 20800 112 20801
subst 20778 20780 20110 20797 20802
refl 20775
law 20804
subst 20777 20769 20110 20803 20805
+ 1 20772
= 20773 20807
* 6309 1
* 5 70
= 20809 20810
spec 85 5 9618
spec 20811 112 20812
refl 20770
law 20814
subst 20808 20768 20102 20813 20815
subst 20774 20775 20490 20806 20816
* 11143 1
+ 20809 20798
= 20818 20819
+ 9062 5
* 20821 1
+ 9068 59
= 20822 20823
all 20824
spec 80 64 4021
spec 20825 20763 20826
spec 20820 112 20827
subst 20767 20770 20490 20817 20828
= 19498 10693
= 10884 1
* 9050 1
= 11215 1
+ 59 20632
= 11220 1
+ 64 20632
+ 6309 1
= 11224 20837
= 11219 1
* 5 4829
= 11228 1
* 64 584
spec 20811 584 20812
= 11233 9080
= 70 6286
spec 66 5 4021
spec 20845 1 20846
refl 2658
law 20848
subst 20844 59 64 20847 20849
= 1 11233
spec 9074 1 9075
spec 84 584 20852
subst 20851 2658 20840 20853 20849
subst 20841 2658 20842 20850 20854
subst 20841 20842 20763 20843 20855
= 11244 70
spec 9184 1 9185
refl 20633
law 20859
subst 20857 4828 4829 20858 20860
spec 9193 1 9194
subst 20839 20633 20840 20861 20862
subst 20839 20840 20763 20856 20863
refl 20836
law 20865
subst 20838 20632 20763 20864 20866
+ 1 11219
= 11220 20868
refl 20834
law 20870
subst 20869 59 64 20847 20871
subst 20835 20836 20764 20867 20872
* 9053 1
+ 70 9191
= 20874 20875
* 135 1
+ 328 59
= 20877 20878
all 20879
spec 80 5 4021
spec 20880 2327 20881
spec 20876 1 20882
subst 20833 20834 20764 20873 20883
= 10884 64
= 10883 1
= 10883 6286
refl 1083
law 20888
subst 20887 861 9126 19400 20889
subst 20886 9265 9050 9284 20890
refl 19491
law 20892
subst 20885 1083 9050 20891 20893
subst 20831 20832 20764 20884 20894
subst 20830 19491 20764 20895 20097
subst 20762 20765 20490 20829 20896
refl 20759
law 20898
subst 20761 19492 20490 20897 20899
* 1 19498
= 19499 20901
refl 19493
law 20903
subst 20902 635 5179 5211 20904
subst 20489 20759 20491 20900 20905
subst 20489 20491 20131 20758 20906
refl 20486
law 20908
subst 20488 19493 20131 20907 20909
+ 1 19499
= 19500 20911
= 19497 1
+ 20112 20115
* 9126 20914
+ 10889 20134
* 9128 20916
= 20917 1
+ 20914 20121
+ 20916 1
+ 10889 20261
= 20920 20921
spec 20480 20115 20481
spec 20922 20121 20923
* 51 20914
* 584 20914
+ 20925 20926
* 51 20916
* 591 20916
+ 20928 20929
= 20930 1
+ 20914 20926
+ 20916 20929
= 20933 20920
= 20929 1
+ 20120 20118
spec 20403 20118 20404
* 584 20112
* 584 20115
+ 20938 20939
* 591 10889
* 591 20134
+ 20941 20942
= 20943 1
+ 20120 20939
+ 10892 20942
= 20946 20401
= 20942 1
* 584 20114
* 1 20949
* 591 20133
* 5 20951
= 20952 59
= 20951 1
* 584 20113
* 5 20955
* 591 20105
* 17 20957
= 20958 70
= 20957 1
* 584 274
* 127 20961
* 591 584
* 274 20963
= 20964 9664
spec 9184 274 9185
refl 20962
law 20967
subst 20965 20961 20105 20966 20968
* 15383 274
* 10890 1
* 274 9183
= 20971 20972
all 20647
spec 86 127 4021
spec 20974 584 20975
spec 20973 274 20976
* 15140 274
* 11165 584
= 20979 4829
spec 9184 127 9185
refl 20978
law 20982
subst 20980 15140 15383 20981 20983
= 1 20979
* 11165 1
* 591 9664
= 20986 20987
spec 9213 127 9214
spec 20988 274 20989
subst 20985 20978 20955 20990 20983
subst 20960 20978 20970 20984 20991
subst 20960 20970 20962 20977 20992
subst 20960 20962 20116 20969 20993
refl 20956
law 20995
subst 20959 20955 20116 20994 20996
* 2327 20113
spec 9193 20113 9194
* 9196 20113
* 9198 20105
* 1 20105
= 21001 21002
refl 21000
law 21004
subst 21003 9196 2327 9201 21005
= 1 21001
spec 9208 20113 9215
subst 21007 21000 20949 21008 21005
subst 20954 21000 20998 21006 21009
subst 20954 20998 20956 20999 21010
subst 20954 20956 20117 20997 21011
refl 20950
law 21013
subst 20953 20949 20117 21012 21014
* 4829 20114
* 830 1
* 5 9183
= 21017 21018
spec 85 584 9618
spec 21019 20114 21020
* 4828 20114
* 10941 20133
* 1 20133
= 21023 21024
refl 21022
law 21026
subst 21025 4828 4829 20858 21027
= 1 21023
spec 9213 1 9214
spec 10944 20114 21030
subst 21029 21022 20939 21031 21027
subst 20948 21022 21016 21028 21032
subst 20948 21016 20950 21021 21033
subst 20948 20950 20118 21015 21034
refl 20945
law 21036
subst 20947 20939 20118 21035 21037
+ 1 20942
= 20943 21039
= 20941 1
* 584 20111
* 1 21042
* 591 9597
* 5 21044
= 21045 59
= 21044 1
* 5 15140
= 11166 70
refl 21048
law 21050
subst 21049 15140 15383 20981 21051
* 2327 127
spec 9193 127 9194
* 9196 127
* 9198 274
= 21056 9561
refl 21055
law 21058
subst 21057 9196 2327 9201 21059
= 1 21056
spec 9208 127 9215
subst 21061 21055 21042 21062 21059
subst 21047 21055 21053 21060 21063
subst 21047 21053 21048 21054 21064
subst 21047 21048 20119 21052 21065
refl 21043
law 21067
subst 21046 21042 20119 21066 21068
* 4829 20111
spec 21019 20111 21020
* 4828 20111
* 10941 9597
= 21073 9598
refl 21072
law 21075
subst 21074 4828 4829 20858 21076
= 1 21073
spec 10944 20111 21030
subst 21078 21072 20938 21079 21076
subst 21041 21072 21070 21077 21080
subst 21041 21070 21043 21071 21081
subst 21041 21043 20120 21069 21082
refl 20940
law 21084
subst 21040 20938 20120 21083 21085
subst 20944 20945 20936 21038 21086
* 591 20189
+ 20941 9183
= 21088 21089
* 762 8
+ 9209 10988
= 21091 21092
all 21093
spec 74 584 4021
spec 21094 20112 21095
spec 21090 20115 21096
subst 20935 20940 20936 21087 21097
subst 20935 20936 20121 20937 21098
refl 20932
law 21100
subst 20934 20926 20121 21099 21101
+ 1 20929
= 20930 21103
= 20928 1
* 51 20112
* 51 20115
+ 21106 21107
* 51 10889
* 51 20134
+ 21109 21110
= 21111 1
+ 20112 21107
+ 10889 21110
= 21114 20189
spec 56 20115 4021
refl 21113
law 21117
subst 21115 21107 20115 21116 21118
+ 1 21110
= 21111 21120
spec 56 20112 4021
refl 21108
law 21123
subst 21121 21106 20112 21122 21124
subst 21112 21113 20914 21119 21125
* 51 20189
+ 21109 55
= 21127 21128
spec 20747 20112 20748
spec 21129 20115 21130
subst 21105 21108 20914 21126 21131
refl 20927
law 21133
subst 21104 20925 20914 21132 21134
subst 20931 20932 20919 21102 21135
spec 9233 20914 9234
subst 20918 20927 20919 21136 21137
subst 20918 20919 20123 20924 21138
* 9126 19489
* 9128 19496
= 21141 9231
= 19496 1
* 1 275
+ 64 21144
* 21145 127
* 9047 274
= 21147 1
* 64 127
* 21144 127
+ 21149 21150
* 9046 274
+ 11148 21152
= 21153 1
+ 20112 21150
+ 10889 21152
= 21156 20189
= 21152 1
* 275 127
* 1 21159
* 4926 274
* 5 21161
= 21162 59
= 21161 1
* 274 127
* 5 21165
* 17 20961
= 21167 70
spec 4830 127 4831
refl 21166
law 21170
subst 21168 21165 20113 21169 21171
spec 10958 127 10959
subst 21164 21166 20114 21172 21173
refl 21160
law 21175
subst 21163 21159 20114 21174 21176
* 9046 1
* 5 10956
= 21178 21179
spec 85 275 9618
spec 21180 127 21181
subst 21158 21160 20115 21177 21182
refl 21155
law 21184
subst 21157 21150 20115 21183 21185
+ 1 21152
= 21153 21187
spec 20811 127 20812
refl 21151
law 21190
subst 21188 21149 20112 21189 21191
subst 21154 21155 20914 21186 21192
* 9047 1
+ 20809 21178
= 21194 21195
spec 20825 21144 20826
spec 21196 127 21197
subst 21148 21151 20914 21193 21198
= 19496 9561
= 19495 1
* 5 9562
= 9051 1
* 5 9561
+ 59 21204
= 9057 1
+ 64 21204
= 9061 20837
= 9056 1
* 64 274
spec 20811 274 20812
= 9078 4829
refl 1649
law 21213
subst 21212 59 64 20847 21214
= 1 9078
spec 84 274 20852
subst 21216 1649 21204 21217 21214
subst 21209 1649 21210 21215 21218
subst 21209 21210 21144 21211 21219
refl 21207
law 21221
subst 21208 21204 21144 21220 21222
+ 1 9056
= 9057 21224
refl 21205
law 21226
subst 21225 59 64 20847 21227
subst 21206 21207 21145 21223 21228
spec 9147 1 9148
spec 72 9561 21230
subst 21203 21205 21145 21229 21231
= 19495 70
= 1083 1
* 5179 1
= 9265 1
+ 55 9664
= 9268 1
+ 1 9664
= 9271 8
refl 21239
law 21241
subst 21240 9664 9561 9668 21242
+ 1 9196
= 9268 21244
spec 56 1 4021
refl 21237
law 21247
subst 21245 55 1 21246 21248
subst 21238 21239 9562 21243 21249
spec 9727 1 9728
subst 21236 21237 9562 21250 21251
= 1083 64
refl 18926
law 21254
subst 21253 635 5179 5211 21255
subst 21234 21235 9562 21252 21256
refl 19488
law 21258
subst 21233 18926 9562 21257 21259
subst 21201 21202 21145 21232 21260
subst 21200 19488 21145 21261 19844
subst 21143 21146 20914 21199 21262
refl 21140
law 21264
subst 21142 19489 20914 21263 21265
* 1 19496
= 19497 21267
refl 19490
law 21269
subst 21268 861 9126 19400 21270
subst 20913 21140 20915 21266 21271
subst 20913 20915 20123 21139 21272
refl 19494
law 21274
subst 20912 19490 20123 21273 21275
subst 19501 20486 20132 20910 21276
subst 19501 20132 20127 20485 21277
subst 20128 19494 20127 21278 21275
* 5 20105
* 1 21280
+ 21281 20763
+ 21144 21282
+ 64 21283
* 21284 7333
* 17 20135
* 5 21286
+ 21287 10916
+ 9046 21288
+ 6309 21289
* 21290 5251
= 21291 1
+ 20102 20112
+ 21293 20158
+ 20142 10889
+ 21295 20163
= 21296 1
+ 21295 1
= 21298 20221
spec 20544 20112 20545
spec 21299 20158 21300
subst 21297 20168 20127 20219 21301
* 64 7333
* 21283 7333
+ 21303 21304
* 6309 5251
* 21289 5251
+ 21306 21307
= 21308 1
+ 21293 21304
+ 21295 21307
= 21311 21298
= 21307 1
+ 20104 20115
+ 21314 20233
+ 20144 20134
+ 21316 20238
= 21317 1
+ 21316 1
= 21319 20287
* 112 10890
* 17 21321
+ 21322 5
+ 21323 1
+ 21322 8
= 21324 21325
all 21326
spec 23 20104 4021
spec 21327 20115 21328
spec 21320 20233 21329
subst 21318 20250 20158 20285 21330
* 21144 7333
* 21282 7333
+ 21332 21333
* 9046 5251
* 21288 5251
+ 21335 21336
= 21337 1
+ 21314 21333
+ 21316 21336
= 21340 21319
= 21336 1
+ 20108 20118
+ 21343 20307
+ 20147 20138
+ 21345 20312
= 21346 1
+ 21345 1
= 21348 20355
* 274 20339
* 112 21350
* 17 21351
+ 21352 5
+ 21353 1
+ 21352 8
= 21354 21355
all 21356
spec 23 20108 4021
spec 21357 20118 21358
spec 21349 20307 21359
subst 21347 20331 20233 20353 21360
* 21281 7333
* 20763 7333
+ 21362 21363
* 21287 5251
* 10916 5251
+ 21365 21366
= 21367 1
+ 21343 21363
+ 21345 21366
= 21370 21348
= 21366 1
* 20763 127
+ 20769 21373
+ 20772 11149
= 21375 1
+ 20110 21373
+ 20150 11149
= 21378 20187
= 11149 1
* 1 21053
= 11160 59
= 11159 1
subst 21383 21048 20119 21052 21054
refl 21381
law 21385
subst 21382 21053 20119 21384 21386
spec 20800 127 20801
subst 21380 21381 20120 21387 21388
refl 21377
law 21390
subst 21379 21373 20120 21389 21391
+ 1 11149
= 21375 21393
refl 21374
law 21395
subst 21394 20769 20110 20803 21396
subst 21376 21377 20307 21392 21397
* 10916 128
+ 20772 20798
= 21399 21400
* 10919 8
* 10919 5
+ 21403 11183
= 21402 21404
all 21405
spec 74 20763 4021
spec 21406 112 21407
spec 21401 127 21408
subst 21372 21374 20307 21398 21409
refl 21369
law 21411
subst 21371 21363 20307 21410 21412
+ 1 21366
= 21367 21414
= 21365 1
* 21281 112
* 21281 127
+ 21417 21418
* 21287 127
* 21287 274
+ 21420 21421
= 21422 1
+ 20108 21418
+ 20147 21421
= 21425 20185
= 21421 1
* 21280 127
* 1 21428
* 21286 274
* 5 21430
= 21431 59
= 21430 1
* 20105 127
* 5 21434
* 20135 274
* 17 21436
= 21437 70
= 21436 1
* 274 15383
* 584 10890
= 21441 1
* 20113 584
* 20105 1
* 274 4828
= 21444 21445
spec 20974 274 20975
spec 21446 584 21447
* 21165 584
* 20961 591
= 21450 9080
refl 21449
law 21452
subst 21451 21165 20113 21169 21453
= 1 21450
* 20961 1
* 584 9664
= 21456 21457
spec 10945 127 10946
spec 21458 584 21459
subst 21455 21449 21440 21460 21453
subst 21442 21449 21443 21454 21461
subst 21442 21443 20116 21448 21462
* 274 15140
* 584 11165
= 21465 4828
refl 21464
law 21467
subst 21466 15140 15383 20981 21468
* 20135 1
* 584 9183
= 21470 21471
spec 10945 584 10946
spec 21472 127 21473
subst 21439 21464 21440 21469 21474
subst 21439 21440 20116 21463 21475
refl 21435
law 21477
subst 21438 21434 20116 21476 21478
* 21286 1
* 17 21470
= 21480 21481
spec 9074 20105 9075
spec 21482 127 21483
subst 21433 21435 20117 21479 21484
refl 21429
law 21486
subst 21432 21428 20117 21485 21487
* 21287 1
* 5 21480
= 21489 21490
spec 85 21280 9618
spec 21491 127 21492
subst 21427 21429 20118 21488 21493
refl 21424
law 21495
subst 21426 21418 20118 21494 21496
+ 1 21421
= 21422 21498
= 21420 1
* 21280 112
* 1 21501
* 21286 127
* 5 21503
= 21504 59
= 21503 1
* 20105 112
* 5 21507
* 20135 127
* 17 21509
= 21510 70
= 21509 1
* 274 9708
* 584 20786
= 21514 4828
refl 21513
law 21516
subst 21515 9708 9651 20789 21517
spec 21472 112 21473
subst 21512 21513 20577 21518 21519
subst 21512 20577 20106 20609 21520
refl 21508
law 21522
subst 21511 21507 20106 21521 21523
spec 21482 112 21483
subst 21506 21508 20107 21524 21525
refl 21502
law 21527
subst 21505 21501 20107 21526 21528
spec 21491 112 21492
subst 21500 21502 20108 21529 21530
refl 21419
law 21532
subst 21499 21417 20108 21531 21533
subst 21423 21424 21343 21497 21534
* 21287 128
+ 21420 21489
= 21536 21537
* 112 20339
* 17 21539
* 21540 8
* 21540 5
* 21540 1
+ 21542 21543
= 21541 21544
all 21545
spec 74 21281 4021
spec 21546 112 21547
spec 21538 127 21548
subst 21416 21419 21343 21535 21549
refl 21364
law 21551
subst 21415 21362 21343 21550 21552
subst 21368 21369 21344 21413 21553
* 21288 1
+ 21489 20798
= 21555 21556
+ 21540 5
* 21558 1
+ 21543 59
= 21559 21560
all 21561
spec 80 21281 4021
spec 21562 20763 21563
spec 21557 7333 21564
subst 21342 21364 21344 21554 21565
subst 21342 21344 20233 21361 21566
refl 21339
law 21568
subst 21341 21333 20233 21567 21569
+ 1 21336
= 21337 21571
= 21335 1
* 21144 112
+ 21574 21150
* 9046 127
+ 21576 21152
= 21577 1
+ 20104 21150
+ 20144 21152
= 21580 20178
refl 21579
law 21582
subst 21581 21150 20115 21183 21583
= 21577 21187
= 21576 1
* 1 20672
* 4926 127
* 5 21588
= 21589 59
= 21588 1
subst 21591 20666 20103 20671 20673
refl 21587
law 21593
subst 21590 20672 20103 21592 21594
spec 21180 112 21181
subst 21586 21587 20104 21595 21596
refl 21575
law 21598
subst 21585 21574 20104 21597 21599
subst 21578 21579 21314 21584 21600
* 9046 128
+ 21576 21178
= 21602 21603
* 12762 8
* 12762 5
* 12762 1
+ 21606 21607
= 21605 21608
all 21609
spec 74 21144 4021
spec 21610 112 21611
spec 21604 127 21612
subst 21573 21575 21314 21601 21613
refl 21334
law 21615
subst 21572 21332 21314 21614 21616
subst 21338 21339 21315 21570 21617
* 21289 1
+ 21178 21555
= 21619 21620
+ 12762 5
* 21622 1
+ 21607 59
= 21623 21624
all 21625
spec 80 21144 4021
spec 21626 21282 21627
spec 21621 7333 21628
subst 21313 21334 21315 21618 21629
subst 21313 21315 20158 21331 21630
refl 21310
law 21632
subst 21312 21304 20158 21631 21633
+ 1 21307
= 21308 21635
= 21306 1
+ 20768 21149
+ 20771 11148
= 21639 1
+ 20102 21149
+ 20142 11148
= 21642 20171
refl 21641
law 21644
subst 21643 21149 20112 21189 21645
+ 1 11148
= 21639 21647
refl 21638
law 21649
subst 21648 20768 20102 20813 21650
subst 21640 21641 21293 21646 21651
* 6309 128
+ 20771 20809
= 21653 21654
* 9062 8
* 9062 5
+ 21657 9068
= 21656 21658
all 21659
spec 74 64 4021
spec 21660 112 21661
spec 21655 127 21662
subst 21637 21638 21293 21652 21663
refl 21305
law 21665
subst 21636 21303 21293 21664 21666
subst 21309 21310 21294 21634 21667
* 21290 1
+ 20809 21619
= 21669 21670
spec 20825 21283 20826
spec 21671 7333 21672
subst 21292 21305 21294 21668 21673
subst 21292 21294 20127 21302 21674
* 21284 1002
* 21290 1796
= 21677 21669
refl 21676
law 21679
subst 21678 1002 7333 7345 21680
* 1 1796
= 19486 21682
= 19485 1
* 9050 9562
* 9053 9050
= 21686 1
+ 21145 21282
+ 9047 1
+ 9046 1
+ 6309 21690
= 21689 21691
+ 20821 1
+ 9062 8
= 21693 21694
all 21695
spec 23 64 4021
spec 21696 21144 21697
spec 21692 21282 21698
* 2327 9562
+ 21202 21700
* 9052 9050
+ 9051 21702
= 21703 1
+ 21145 21700
+ 9047 21702
= 21706 21689
= 21702 1
+ 20763 21281
+ 10916 1
+ 1 10916
= 21710 21711
spec 15 20763 4021
spec 21712 21281 21713
* 2327 9561
+ 20632 21715
* 9052 2327
+ 11219 21717
= 21718 1
+ 20763 21715
+ 10916 21717
= 21721 21710
= 21717 1
* 5 21002
* 5 20135
* 17 21725
= 21726 1
* 64 20105
spec 20811 20105 20812
* 59 20105
* 69 20135
* 1 20135
= 21731 21732
refl 21730
law 21734
subst 21733 59 64 20847 21735
= 1 21731
spec 84 20105 20852
subst 21737 21730 21724 21738 21735
subst 21727 21730 21728 21736 21739
subst 21727 21728 21281 21729 21740
* 584 9561
* 5 21742
* 591 2327
* 17 21744
= 21745 70
= 21744 1
* 1 20961
* 5 20963
= 21749 59
refl 21748
law 21751
subst 21750 20961 20105 20966 21752
* 4829 274
spec 21019 274 21020
* 4828 274
* 10941 584
= 21757 4829
refl 21756
law 21759
subst 21758 4828 4829 20858 21760
= 1 21757
spec 10944 274 21030
subst 21762 21756 21742 21763 21760
subst 21747 21756 21754 21761 21764
subst 21747 21754 21748 21755 21765
subst 21747 21748 21002 21753 21766
refl 21743
law 21768
subst 21746 21742 21002 21767 21769
spec 9193 9561 9194
subst 21723 21743 21724 21770 21771
subst 21723 21724 21281 21741 21772
refl 21720
law 21774
subst 21722 21715 21281 21773 21775
+ 1 21717
= 21718 21777
refl 21716
law 21779
subst 21778 20632 20763 20864 21780
subst 21719 21720 21709 21776 21781
* 9052 8
+ 11219 9191
= 21783 21784
* 10918 8
* 10918 5
+ 21787 11174
= 21786 21788
all 21789
spec 74 2327 4021
spec 21790 1 21791
spec 21785 9561 21792
subst 21708 21716 21709 21782 21793
subst 21708 21709 21282 21714 21794
refl 21705
law 21796
subst 21707 21700 21282 21795 21797
+ 1 21702
= 21703 21799
refl 21701
law 21801
subst 21800 21202 21145 21232 21802
subst 21704 21705 21688 21798 21803
spec 20876 9562 20882
subst 21687 21701 21688 21804 21805
subst 21687 21688 21284 21699 21806
* 9050 18926
* 9053 1083
= 21809 20874
refl 21808
law 21811
subst 21810 18926 9562 21257 21812
* 1 1083
= 19485 21814
refl 18927
law 21816
subst 21815 1083 9050 20891 21817
subst 21684 21808 21685 21813 21818
subst 21684 21685 21284 21807 21819
refl 18928
law 21821
subst 21683 18927 21284 21820 21822
subst 19487 21676 21285 21681 21823
subst 19487 21285 20127 21675 21824
subst 19487 20127 19494 21279 21825
subst 19487 19494 10883 20101 21826
mp 18929 19484 21827
mp 18925 4021 21828
intro 21829
gen 21830
mp 10752 10753 21831
intro 21832
dne 21833
mp 18894 4021 21834
intro 21835
gen 21836
mp 10752 10753 21837
intro 21838
dne 21839
mp 18863 4021 21840
intro 21841
gen 21842
mp 10752 10753 21843
intro 21844
dne 21845
intro 21846
intro 21847
intro 21848
gen 21849
gen 21850
gen 21851
gen 21852
gen 21853
mp 1834 18838 21854
intro 21855
mp 1321 4021 4021
intro 21857
intro 21858
mp 1323 4021 21859
intro 21860
dne 21861
spec 1216 112 4021
mp 1144 21863 4021
intro 21864
mp 1218 21862 21865
= 18493 112
= 18494 127
* 13918 591
= 21869 274
* 21165 762
= 21871 584
* 20961 795
= 21873 1
= 1 591
= 5109 1232
imp 21876 89
all 21877
imp 21878 89
+ 1237 795
= 17 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21879 21885
imp 21886 89
imp 21887 89
imp 1228 21888
imp 21889 89
imp 21890 89
imp 254 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
= 5847 3876
imp 21900 89
all 21901
imp 21902 89
+ 3881 1004
= 17 21904
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
imp 21903 21909
imp 21910 89
imp 21911 89
imp 3874 21912
imp 21913 89
imp 21914 89
imp 254 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
= 737 3876
imp 21924 89
all 21925
imp 21926 89
+ 3881 112
= 17 21928
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
imp 21927 21933
imp 21934 89
imp 21935 89
imp 3874 21936
imp 21937 89
imp 21938 89
imp 254 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
= 591 1
imp 21947 21948
imp 21923 21949
= 737 5391
imp 21951 89
all 21952
imp 21953 89
+ 5396 112
= 17 21955
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
imp 21954 21960
imp 21961 89
imp 21962 89
imp 5388 21963
imp 21964 89
imp 21965 89
imp 254 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 104
imp 5416 21975
all 21976
spec 1551 1004 4021
spec 21977 584 21978
spec 21950 17 21979
mp 21899 21980 4021
mp 1257 21981 4021
refl 584
law 21983
subst 21875 584 17 21982 21984
* 9561 795
= 21986 112
= 1 584
= 5092 1269
imp 21989 89
all 21990
imp 21991 89
+ 1274 762
= 17 21993
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
imp 22000 89
imp 1265 22001
imp 22002 89
imp 22003 89
imp 254 22004
imp 22005 89
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
= 737 1232
imp 22013 89
all 22014
imp 22015 89
+ 1237 112
= 17 22017
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
imp 22016 22022
imp 22023 89
imp 22024 89
imp 1228 22025
imp 22026 89
imp 22027 89
imp 254 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
= 584 1
imp 22036 22037
imp 21899 22038
imp 21947 104
imp 3901 22040
all 22041
spec 1551 795 4021
spec 22042 274 22043
spec 22039 5 22044
mp 22012 22045 4021
mp 1294 22046 4021
refl 274
law 22048
subst 21988 274 5 22047 22049
* 70 795
= 22051 112
= 1 274
= 1207 1623
imp 22054 89
all 22055
imp 22056 89
+ 1628 591
= 17 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
imp 22057 22063
imp 22064 89
imp 22065 89
imp 1620 22066
imp 22067 89
imp 22068 89
imp 254 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
= 5092 1588
imp 22078 89
all 22079
imp 22080 89
+ 1593 762
= 17 22082
imp 22083 89
all 22084
imp 22085 89
imp 22086 89
imp 22081 22087
imp 22088 89
imp 22089 89
imp 1585 22090
imp 22091 89
imp 22092 89
imp 254 22093
imp 22094 89
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 12273 8590
imp 22101 22102
imp 12217 104
imp 1294 22104
all 22105
spec 1551 591 4021
spec 22106 127 22107
spec 22103 1 22108
mp 22077 22109 4021
= 634 4605
imp 22111 89
all 22112
imp 22113 89
+ 4610 127
= 17 22115
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
imp 22114 22120
imp 22121 89
imp 22122 89
imp 10234 22123
imp 22124 89
imp 22125 89
imp 254 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
+ 795 591
= 1219 22135
= 4076 11111
= 127 762
imp 22137 22138
= 7342 13
= 274 5
imp 22140 22141
all 22142
spec 46 112 4021
spec 22143 591 22144
spec 22139 795 22145
= 13669 1
+ 1004 762
= 1 22148
refl 22135
law 22150
subst 22149 22135 1004 4021 22151
subst 22147 1004 22135 22152 4021
mp 22136 22146 22153
subst 22134 112 591 22154 4021
mp 10806 22110 22155
refl 127
law 22157
subst 22053 127 1 22156 22158
subst 22052 1 127 22159 4021
subst 21987 5 274 22050 22160
subst 21874 17 584 21985 22161
intro 22162
mp 1296 4021 4021
intro 22164
intro 22165
mp 1298 4021 22166
intro 22167
dne 22168
mp 1296 22163 22169
intro 22170
mp 1109 4021 4021
intro 22172
intro 22173
mp 1298 4021 22174
intro 22175
dne 22176
mp 1109 22171 22177
intro 22178
mp 1299 4021 4021
intro 22180
intro 22181
mp 1301 4021 22182
intro 22183
dne 22184
mp 1299 22179 22185
intro 22186
mp 1294 4021 4021
intro 22188
intro 22189
mp 1301 4021 22190
intro 22191
dne 22192
mp 1294 22187 22193
intro 22194
mp 1302 4021 4021
intro 22196
intro 22197
mp 1304 4021 22198
intro 22199
dne 22200
mp 1302 22195 22201
intro 22202
mp 1257 4021 4021
intro 22204
intro 22205
mp 1304 4021 22206
intro 22207
dne 22208
mp 1257 22203 22209
intro 22210
mp 1305 4021 4021
intro 22212
intro 22213
mp 1307 4021 22214
intro 22215
dne 22216
mp 1305 22211 22217
intro 22218
mp 1220 4021 4021
intro 22220
intro 22221
mp 1307 4021 22222
intro 22223
dne 22224
mp 1220 22219 22225
intro 22226
mp 1308 22227 4021
mp 21872 4021 22228
intro 22229
gen 22230
mp 1310 4021 22231
intro 22232
dne 22233
mp 21870 4021 22234
intro 22235
gen 22236
mp 1313 4021 22237
intro 22238
dne 22239
mp 21868 4021 22240
intro 22241
gen 22242
mp 1316 4021 22243
intro 22244
dne 22245
mp 21867 4021 22246
intro 22247
gen 22248
mp 1319 21866 22249
intro 22250
dne 22251
intro 22252
intro 22253
intro 22254
intro 22255
intro 22256
gen 22257
gen 22258
gen 22259
gen 22260
gen 22261
gen 22262
gen 22263
mp 1564 21856 22264
intro 22265
imp 18777 104
imp 4147 22267
all 22268
all 22269
imp 1551 22270
all 22271
imp 1451 104
imp 1392 22273
all 22274
all 22275
ind 1551
spec 1453 5 4021
mp 1392 22278 4021
subst 6065 51 1 18761 22279
intro 22280
intro 22281
gen 22282
gen 22283
mp 22276 22277 22284
= 17 378
imp 22286 89
imp 1109 22287
imp 22288 89
imp 22289 89
all 22290
imp 4324 15436
imp 22292 89
imp 22293 89
imp 254 22294
imp 22295 89
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
= 5 643
imp 22303 89
imp 10835 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 22302 22309
spec 1522 17 4021
spec 22310 5 22311
mp 4147 22312 4021
= 17 643
imp 22314 89
imp 10835 22315
imp 22316 89
imp 22317 89
all 22318
imp 3431 15473
imp 22320 89
imp 22321 89
imp 254 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
= 5 18926
imp 22331 89
imp 10750 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22330 22337
spec 1522 112 4021
spec 22338 5 22339
mp 4352 22340 4021
= 8591 1
mp 22314 4021 4021
intro 22343
intro 22344
mp 22316 4021 22345
intro 22346
dne 22347
subst 5617 17 643 22348 5983
= 8591 18926
imp 10750 6065
imp 1040 22351
imp 10284 104
imp 1930 22353
all 22354
spec 22355 5 4021
spec 22352 1 22356
= 112 640
imp 22358 89
imp 1075 22359
intro 13598
intro 22361
mp 22360 4021 22362
intro 22363
dne 22364
mp 1075 22357 22365
mp 10835 4021 4021
intro 22367
intro 22368
mp 22316 4021 22369
intro 22370
dne 22371
mp 10835 22366 22372
refl 640
law 22374
subst 22350 5 1 22373 22375
subst 22342 643 17 22349 22376
mp 22358 4021 4021
intro 22378
intro 22379
mp 22360 4021 22380
intro 22381
dne 22382
subst 4826 640 17 22377 22383
mp 15710 4021 22384
intro 22385
gen 22386
mp 22319 22341 22387
intro 22388
dne 22389
mp 37 4021 22390
intro 22391
gen 22392
mp 22291 22313 22393
intro 22394
dne 22395
intro 22396
intro 22397
gen 22398
gen 22399
intro 22400
gen 22401
mp 22272 22285 22402
mp 1552 22266 22403
intro 22404
imp 22291 89
= 112 643
imp 22407 89
imp 10835 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
= 127 18926
imp 22414 89
imp 10750 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
spec 22418 1 4021
= 584 916
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 915 22426
imp 22427 89
imp 15847 22428
imp 1079 22429
all 22430
all 22431
imp 22432 15871
imp 22433 89
imp 22434 89
imp 15840 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
spec 10833 17 4021
= 911 15896
imp 22442 89
all 22443
imp 22444 89
+ 15901 909
= 274 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22445 22451
imp 22452 89
imp 819 22453
imp 1482 22454
all 22455
all 22456
imp 22457 15810
imp 22458 89
imp 22459 89
imp 15894 22460
imp 22461 89
spec 22438 5 4021
+ 4605 1
= 22464 15935
imp 22465 89
all 22466
imp 22467 89
+ 15940 3037
= 584 22469
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
imp 22468 22474
imp 22475 89
imp 15933 22476
imp 7211 22477
= 911 15952
imp 22479 89
all 22480
imp 22481 89
+ 15957 909
= 591 22483
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
imp 22482 22488
imp 22489 89
imp 600 22490
imp 3428 22491
all 22492
spec 22493 5 4021
spec 22478 1 22494
mp 2433 22495 15989
mp 819 22496 4021
intro 22497
intro 22498
gen 22499
gen 22500
mp 22457 4021 22501
mp 15809 22502 4021
intro 22503
mp 22459 15920 22504
intro 22505
mp 22462 22463 22506
intro 22507
mp 22440 22441 22508
intro 22509
mp 10835 4021 22510
+ 1487 1
= 22512 16007
imp 22513 89
all 22514
imp 22515 89
+ 16012 1486
= 112 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
imp 22516 22522
imp 22523 89
spec 16061 643 16130
mp 16032 22525 4021
+ 1084 1
= 22527 16034
imp 22528 89
all 22529
imp 22530 89
+ 16039 1083
= 127 22532
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
imp 22531 22537
imp 22538 89
imp 16154 22539
imp 16140 22540
imp 2433 22454
all 22542
spec 22543 127 4021
spec 22541 1 22544
mp 16136 22545 16173
mp 15809 22546 4021
mp 22524 22526 22547
mp 22407 22511 22548
intro 22549
mp 22410 22421 22550
intro 22551
mp 22420 4021 22552
intro 22553
gen 22554
mp 15811 15825 22555
intro 22556
dne 22557
intro 22558
mp 1468 4021 16190
intro 22560
dne 22561
mp 1466 22559 22562
intro 22563
mp 955 4021 4021
intro 22565
intro 22566
mp 1468 4021 22567
intro 22568
dne 22569
mp 955 22564 22570
intro 22571
mp 1469 4021 4021
intro 22573
intro 22574
mp 1471 4021 22575
intro 22576
dne 22577
mp 1469 22572 22578
intro 22579
mp 1471 4021 16214
intro 22581
dne 22582
mp 254 22580 22583
intro 22584
mp 1472 22585 4021
mp 22413 4021 22586
intro 22587
gen 22588
mp 1474 4021 22589
intro 22590
dne 22591
mp 22406 4021 22592
intro 22593
gen 22594
mp 1477 4021 22595
intro 22596
dne 22597
intro 22598
gen 22599
gen 22600
mp 1523 22405 22601
intro 22602
mp 1441 4021 16324
intro 22604
dne 22605
mp 1439 16321 22606
intro 22607
mp 927 4021 4021
intro 22609
intro 22610
mp 1441 4021 22611
intro 22612
dne 22613
mp 927 22608 22614
intro 22615
mp 1442 4021 4021
intro 22617
intro 22618
mp 1444 4021 22619
intro 22620
dne 22621
mp 1442 22616 22622
intro 22623
mp 1444 4021 16214
intro 22625
dne 22626
mp 254 22624 22627
intro 22628
mp 1445 22629 4021
mp 16239 4021 22630
intro 22631
gen 22632
mp 1447 4021 22633
intro 22634
dne 22635
mp 13266 4021 22636
intro 22637
gen 22638
mp 1450 4021 22639
intro 22640
dne 22641
intro 22642
gen 22643
mp 1454 22603 22644
intro 22645
imp 204 89
spec 631 1 4021
spec 630 5 22648
mp 22647 22649 4021
mp 186 4021 22650
intro 22651
dne 22652
intro 22653
gen 22654
gen 22655
mp 1427 22646 22656
intro 22657
* 55 51
= 22659 1
+ 0 5
= 22661 5
= 5266 17
= 22659 5
imp 13270 1341
imp 1180 1401
imp 22666 89
imp 22667 89
imp 13276 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 13275 22682
imp 22683 89
imp 22665 22684
imp 22685 89
imp 22664 22686
imp 1512 22687
imp 938 22688
imp 1547 22689
imp 22663 22690
= 1343 112
imp 2576 1341
imp 1906 1401
imp 22694 89
imp 22695 89
imp 2582 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
imp 2581 22710
imp 22711 89
imp 22693 22712
imp 22713 89
imp 1394 22714
imp 1109 22715
imp 1392 22716
imp 16423 22717
imp 22692 22718
all 22719
+ 0 127
= 22721 127
imp 14530 1341
imp 1613 1401
imp 22724 89
imp 22725 89
imp 14536 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 14535 22740
imp 22741 89
imp 22723 22742
imp 22743 89
imp 1394 22744
imp 10835 22745
imp 1392 22746
imp 1368 22747
imp 22722 22748
all 22749
all 22750
imp 14576 1341
imp 3364 1401
imp 22753 89
imp 22754 89
imp 14582 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
all 22767
imp 22768 89
imp 14581 22769
imp 22770 89
imp 22752 22771
imp 22772 89
imp 1394 22773
imp 1109 22774
imp 1392 22775
imp 1040 22776
imp 14505 22777
all 22778
all 22779
all 22780
imp 14622 1212
imp 1392 1300
imp 22783 89
imp 22784 89
imp 1257 22785
imp 22786 89
imp 22787 89
imp 14628 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 14627 22802
imp 22803 89
imp 22782 22804
imp 22805 89
imp 1206 22806
imp 1109 22807
imp 1392 22808
imp 1180 22809
imp 13276 22810
all 22811
all 22812
all 22813
all 22814
spec 18440 0 18441
spec 22815 51 22816
spec 22781 5 22817
spec 22751 1 22818
spec 22720 51 22819
spec 22691 1 22820
spec 3 5 4021
mp 22662 22821 22822
mp 952 22823 4021
mp 938 22824 4021
mp 952 22825 4021
* 240 51
= 22827 1
= 22827 52
refl 22659
law 22830
subst 22829 55 1 21246 22831
subst 22828 52 1 9569 22832
mp 22660 22826 22833
mp 14526 4021 22834
intro 22835
gen 22836
mp 987 16369 22837
intro 22838
dne 22839
gen 22840
mp 1423 22658 22841
intro 22842
spec 181 584 4021
imp 2760 5165
imp 8064 22845
= 5109 17
imp 22847 89
all 22848
imp 22849 89
imp 108 5741
imp 22850 22851
all 22852
spec 125 861 4021
spec 22853 274 22854
spec 22846 584 22855
mp 1211 22856 4021
mp 1218 22857 21865
mp 18369 22844 22858
intro 22859
dne 22860
intro 22861
mp 1213 4021 22862
+ 762 584
= 22864 795
imp 10284 13959
imp 22866 89
imp 22867 89
imp 2278 22868
imp 22869 89
imp 22870 89
imp 3364 22871
imp 22872 89
imp 22873 89
imp 22865 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
spec 1318 112 4021
+ 591 274
= 22887 762
= 1207 1588
imp 22889 89
all 22890
imp 22891 89
+ 1593 591
= 17 22893
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 22892 22898
imp 22899 89
imp 22900 89
imp 1585 22901
imp 22902 89
imp 22903 89
imp 254 22904
imp 22905 89
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 19726 89
imp 10750 22913
imp 22914 89
imp 22915 89
imp 1648 22916
imp 22917 89
imp 22918 89
imp 22912 22919
imp 22920 89
imp 22921 89
imp 22888 22922
imp 22923 89
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
spec 22883 17 4021
= 15039 591
= 3330 1623
imp 22933 89
all 22934
imp 22935 89
+ 1628 584
= 17 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 22936 22942
imp 22943 89
imp 22944 89
imp 1620 22945
imp 22946 89
imp 22947 89
imp 254 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 19719 89
imp 10835 22957
imp 22958 89
imp 22959 89
imp 1180 22960
imp 22961 89
imp 22962 89
imp 22956 22963
imp 22964 89
imp 22965 89
imp 22932 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
spec 22928 5 4021
spec 22969 1 4021
mp 1144 4021 4021
mp 1180 4021 4021
mp 1206 22172 4021
intro 22976
mp 1727 14096 22977
intro 22978
mp 1844 22975 22979
intro 22980
mp 1847 22974 22981
intro 22982
mp 1850 22973 22983
intro 22984
mp 22971 22972 22985
intro 22986
mp 22930 22931 22987
intro 22988
mp 22885 22886 22989
intro 22990
intro 22991
mp 1321 22863 22992
intro 22993
intro 22994
intro 22995
intro 22996
intro 22997
intro 22998
gen 22999
gen 23000
gen 23001
gen 23002
gen 23003
gen 23004
gen 23005
mp 1336 22843 23006
intro 23007
intro 16724
mp 1001 4021 23009
spec 181 5 4021
imp 108 3797
imp 1841 23012
spec 15983 1 15984
spec 23013 5 23014
mp 186 23015 4021
mp 204 23016 4021
mp 18222 23011 23017
intro 23018
dne 23019
intro 23020
mp 1136 23010 23021
intro 23022
intro 23023
gen 23024
gen 23025
mp 1142 23008 23026
intro 23027
imp 362 354
spec 206 5 4021
spec 23029 1 23030
mp 200 23031 4021
imp 8359 89
spec 8358 1 4021
intro 4021
mp 990 4021 23035
mp 117 4021 4021
intro 23037
dne 23038
intro 23039
mp 991 23036 23040
intro 23041
mp 994 23034 23042
intro 23043
mp 23033 4021 23044
intro 23045
gen 23046
mp 203 23032 23047
intro 23048
dne 23049
mp 997 4021 23050
intro 23051
= 6338 5
imp 204 23053
imp 108 1000
imp 23055 89
imp 23054 23056
imp 23057 89
spec 995 0 4021
= 6340 1
spec 214 1 4021
spec 213 5 23061
mp 204 23062 4021
mp 108 23063 4021
subst 23060 1 5 23064 6344
intro 23065
mp 23054 4021 23066
mp 23055 23067 23009
intro 23068
mp 23058 23059 23069
intro 23070
mp 997 4021 23071
intro 23072
mp 200 23052 23073
intro 23074
dne 23075
gen 23076
gen 23077
mp 999 23028 23078
intro 23079
imp 1478 89
all 23081
imp 23082 89
imp 988 23083
all 23084
imp 1451 89
all 23086
imp 23087 89
ind 988
spec 23086 51 4021
mp 938 23090 4021
intro 23091
mp 23088 23089 23092
imp 18777 89
all 23094
imp 23095 89
spec 23094 58 4021
s 10754
+ 23098 1
= 23099 2438
imp 23100 89
all 23101
imp 23102 89
+ 2443 10754
= 17 23104
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
imp 23103 23109
imp 23110 89
imp 23111 89
imp 4136 23112
imp 23113 89
imp 23114 89
imp 254 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 1512 23123
spec 984 5 4021
spec 23124 1 23125
mp 952 23126 4021
mp 982 23097 23127
intro 23128
mp 23096 4021 23129
intro 23130
gen 23131
mp 987 4021 23132
intro 23133
dne 23134
intro 23135
gen 23136
mp 23085 23093 23137
mp 989 23080 23138
intro 23139
* 635 127
s 23141
+ 23142 1
= 23143 2438
imp 23144 89
all 23145
imp 23146 89
+ 2443 23141
= 17 23148
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
imp 23147 23153
imp 23154 89
imp 23155 89
imp 4136 23156
imp 23157 89
imp 23158 89
imp 254 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
* 861 274
s 23168
+ 23169 1
= 23170 4327
imp 23171 89
all 23172
imp 23173 89
+ 4332 23168
= 17 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 23174 23180
imp 23181 89
imp 23182 89
imp 4324 23183
imp 23184 89
imp 23185 89
imp 254 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
= 7 453
imp 23195 89
all 23196
imp 23197 89
* 1 453
+ 23199 5
= 584 23200
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 23198 23205
imp 23206 89
imp 23207 273
imp 4321 23208
all 23209
all 23210
imp 23211 89
imp 23182 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
all 23218
imp 600 273
imp 3428 23220
all 23221
all 23222
imp 23223 89
imp 15472 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
* 373 17
= 795 764
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
imp 761 23238
imp 23239 89
imp 23240 273
imp 755 23241
all 23242
all 23243
imp 23244 89
imp 751 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
all 23253
all 23254
spec 787 5 4021
spec 23255 1 23256
spec 785 373 23257
spec 23232 23233 23258
* 1048 584
s 23260
+ 23261 1
= 23262 3434
imp 23263 89
all 23264
imp 23265 89
+ 3439 23260
= 17 23267
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
imp 23266 23272
imp 23273 89
imp 23274 89
imp 3431 23275
imp 23276 89
imp 23277 89
imp 254 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
* 1013 591
s 23287
+ 23288 1
= 23289 4900
imp 23290 89
all 23291
imp 23292 89
+ 4905 23287
= 17 23294
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
imp 23293 23299
imp 23300 89
imp 23301 89
imp 7005 23302
imp 23303 89
imp 23304 89
imp 254 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
= 112 247
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 245 23318
imp 23319 89
= 274 916
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
imp 915 23325
imp 23326 89
imp 15818 23327
imp 3428 23328
all 23329
all 23330
= 112 23267
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23266 23336
imp 23337 89
imp 23338 89
imp 23331 23339
imp 23340 89
imp 23341 89
imp 23320 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
spec 23311 5 4021
spec 23345 1 4021
= 239 16266
imp 23350 89
all 23351
imp 23352 89
+ 16271 51
= 127 23354
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 23353 23359
imp 23360 89
= 231 861
imp 23362 89
all 23363
imp 23364 89
= 231 1048
imp 23366 89
all 23367
imp 23368 89
* 51 127
s 23370
= 7 23371
imp 23372 89
all 23373
imp 23374 89
* 1 23371
+ 23376 5
= 274 23377
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23375 23382
imp 23383 89
imp 23384 16263
imp 23369 23385
spec 23210 0 4021
spec 23386 51 23387
spec 314 274 4021
mp 23365 23388 23389
mp 23361 23390 4021
mp 254 4021 23391
= 5 591
imp 23393 89
* 278 274
s 23395
= 911 23396
imp 23397 89
all 23398
imp 23399 89
* 1 23396
+ 23401 909
= 584 23402
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 23400 23407
imp 23408 89
= 17362 1013
imp 23410 89
all 23411
imp 23412 89
= 16570 1153
imp 23414 89
all 23415
imp 23416 89
* 4239 584
s 23418
= 7 23419
imp 23420 89
all 23421
imp 23422 89
* 1 23419
+ 23424 5
= 591 23425
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 23423 23430
imp 23431 89
* 4239 127
s 23433
= 7 23434
imp 23435 89
all 23436
imp 23437 89
* 1 23434
+ 23439 5
= 274 23440
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
imp 23438 23445
imp 23446 89
imp 23432 23447
imp 23417 23448
imp 771 23207
imp 4894 23450
all 23451
spec 23452 6 4021
spec 23449 58 23453
= 16570 6
imp 23455 89
all 23456
imp 23457 89
imp 3797 23458
spec 175 6 4021
spec 23459 591 23460
mp 1079 23461 4021
mp 23413 23454 23462
= 737 795
imp 23464 89
all 23465
imp 23466 89
* 373 584
s 23468
= 7 23469
imp 23470 89
all 23471
imp 23472 89
* 1 23469
+ 23474 5
= 591 23475
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
imp 23473 23480
imp 23481 89
= 22464 23419
imp 23483 89
all 23484
imp 23485 89
+ 23424 3037
= 591 23487
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
imp 23486 23492
imp 23493 89
imp 23482 23494
imp 23467 23495
* 278 591
s 23497
= 911 23498
imp 23499 89
all 23500
imp 23501 89
* 1 23498
+ 23503 909
= 762 23504
imp 23505 89
all 23506
imp 23507 89
imp 23508 89
imp 23502 23509
imp 23510 89
imp 771 23511
imp 1008 23512
all 23513
spec 23514 5 4021
spec 23496 1 23515
mp 1079 23516 4021
all 23452
imp 2027 805
all 23519
all 23520
= 737 1153
imp 23522 89
all 23523
imp 23524 89
imp 696 23482
imp 23525 23526
imp 23521 23527
* 168 795
s 23529
= 7 23530
imp 23531 89
all 23532
imp 23533 89
* 1 23530
+ 23535 5
= 1004 23536
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 23534 23541
imp 23542 89
imp 23543 771
imp 1693 23544
all 23545
all 23546
imp 23207 771
imp 4894 23548
imp 23547 23549
all 23550
* 168 1004
s 23552
= 7 23553
imp 23554 89
all 23555
imp 23556 89
* 1 23553
+ 23558 5
= 1145 23559
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
imp 23557 23564
imp 23565 89
imp 23566 804
imp 583 23567
all 23568
all 23569
imp 600 804
imp 812 23571
imp 23570 23572
all 23573
all 23574
* 168 1145
s 23576
= 7 23577
imp 23578 89
all 23579
imp 23580 89
* 1 23577
+ 23582 5
= 1266 23583
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 23581 23588
imp 23589 89
= 1004 593
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
imp 590 23595
imp 23596 89
imp 23590 23597
imp 583 23598
all 23599
all 23600
= 762 715
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
imp 713 23606
imp 23607 89
imp 23608 23543
imp 812 23609
imp 23601 23610
all 23611
all 23612
all 23613
* 168 1266
s 23615
= 7 23616
imp 23617 89
all 23618
imp 23619 89
* 1 23616
+ 23621 5
= 1229 23622
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
imp 23620 23627
imp 23628 89
imp 23629 600
imp 583 23630
all 23631
all 23632
imp 819 23566
imp 812 23634
imp 23633 23635
all 23636
all 23637
all 23638
all 23639
= 1258 797
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
imp 794 23645
imp 23646 89
imp 23647 600
imp 583 23648
all 23649
all 23650
= 1266 593
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 590 23656
imp 23657 89
imp 819 23658
imp 812 23659
imp 23651 23660
all 23661
all 23662
all 23663
all 23664
all 23665
spec 828 274 4021
spec 23666 127 23667
spec 23640 112 23668
spec 23614 17 23669
spec 23575 1048 23670
spec 23551 5 23671
spec 23528 1 23672
mp 23518 23673 4021
mp 4321 23674 4021
mp 273 23675 4021
mp 23207 23517 23676
mp 23409 23463 23677
intro 23678
= 25 762
imp 23680 89
all 23681
imp 23682 89
imp 6065 89
imp 23684 3797
imp 121 23685
spec 210 5 4021
spec 23686 591 23687
= 737 6
imp 23689 89
all 23690
imp 23691 89
imp 23692 121
spec 342 5 4021
spec 23693 591 23694
mp 4321 23695 4021
mp 23683 23688 23696
mp 23394 23697 4021
mp 1079 23679 23698
mp 923 4021 23699
intro 23700
s 6294
+ 23702 1
s 6
* 23704 127
s 23705
= 23703 23706
imp 23707 89
all 23708
imp 23709 89
* 1 23706
+ 23711 6294
= 274 23712
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 23710 23717
imp 23718 89
subst 13106 5 591 4021 13145
+ 1155 1
* 2031 127
s 23722
= 23721 23723
imp 23724 89
all 23725
imp 23726 89
* 1 23723
+ 23728 1154
= 274 23729
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
imp 23727 23734
imp 23735 89
= 7 18930
imp 23737 89
all 23738
imp 23739 89
* 1 18930
+ 23741 5
= 127 23742
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 23740 23747
imp 23748 89
= 1207 18930
imp 23750 89
all 23751
imp 23752 89
+ 23741 591
= 127 23754
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 23753 23759
imp 23760 89
= 5092 18956
imp 23762 89
all 23763
imp 23764 89
* 1 18956
+ 23766 762
= 274 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 23765 23772
imp 23773 89
= 7 18956
imp 23775 89
all 23776
imp 23777 89
+ 23766 5
= 274 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
imp 23786 21948
imp 23774 23787
= 169 11307
imp 23789 89
all 23790
imp 23791 89
* 1 11307
+ 23793 17
= 584 23794
imp 23795 89
all 23796
imp 23797 89
imp 23798 89
imp 23792 23799
imp 23800 89
= 7 11307
imp 23802 89
all 23803
imp 23804 89
+ 23793 5
= 584 23806
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
imp 23805 23811
imp 23812 89
imp 23813 104
imp 23801 23814
all 23815
= 169 23469
imp 23817 89
all 23818
imp 23819 89
+ 23474 17
= 591 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23820 23826
imp 23827 89
imp 23482 104
imp 23828 23829
all 23830
all 23831
= 762 534
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
imp 532 23837
imp 23838 89
= 762 689
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
imp 688 23844
imp 23845 89
imp 23846 104
imp 23839 23847
all 23848
all 23849
all 23850
spec 702 112 4021
spec 23851 17 23852
spec 23832 591 23853
spec 23816 584 23854
spec 23788 1 23855
= 1207 9743
imp 23857 89
all 23858
imp 23859 89
* 1 9743
+ 23861 591
= 584 23862
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
imp 23860 23867
imp 23868 89
= 5092 1013
imp 23870 89
all 23871
imp 23872 89
= 5109 1153
imp 23874 89
all 23875
imp 23876 89
= 7 9852
imp 23878 89
all 23879
imp 23880 89
* 1 9852
+ 23882 5
= 591 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23881 23888
imp 23889 89
imp 23890 23786
imp 23877 23891
spec 23452 591 4021
spec 23892 584 23893
spec 92 1048 4021
mp 23873 23894 23895
mp 23869 23896 4021
mp 23761 23856 23897
= 169 497
imp 23899 89
all 23900
imp 23901 89
* 1 497
+ 23903 17
= 274 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23902 23909
imp 23910 89
subst 23911 5 591 4021 4021
mp 23749 23898 23912
subst 23736 584 1 23913 4021
subst 23719 591 5 23720 23914
mp 923 4021 23915
intro 23916
mp 23394 23701 23917
intro 23918
dne 23919
intro 23920
intro 23921
gen 23922
gen 23923
mp 4324 4021 23924
mp 23182 23925 4021
intro 23926
mp 23185 23392 23927
intro 23928
mp 23188 23349 23929
intro 23930
mp 23347 23348 23931
intro 23932
intro 23933
mp 23211 4021 4021
intro 23935
intro 23936
mp 23213 4021 23937
intro 23938
dne 23939
mp 23211 23934 23940
intro 23941
mp 23182 4021 4021
intro 23943
intro 23944
mp 23213 4021 23945
intro 23946
dne 23947
mp 23182 23942 23948
intro 23949
mp 23214 23950 4021
mp 23313 4021 23951
intro 23952
gen 23953
mp 23216 4021 23954
intro 23955
dne 23956
mp 23286 4021 23957
intro 23958
gen 23959
mp 23219 23259 23960
intro 23961
dne 23962
intro 23963
mp 751 4021 4021
intro 23965
intro 23966
mp 942 4021 23967
intro 23968
dne 23969
mp 751 23964 23970
intro 23971
mp 941 4021 4021
intro 23973
intro 23974
mp 942 4021 23975
intro 23976
dne 23977
mp 941 23972 23978
intro 23979
mp 943 4021 4021
intro 23981
intro 23982
mp 945 4021 23983
intro 23984
dne 23985
mp 943 23980 23986
intro 23987
mp 945 4021 16214
intro 23989
dne 23990
mp 254 23988 23991
intro 23992
mp 946 23993 4021
mp 23194 4021 23994
intro 23995
gen 23996
mp 948 4021 23997
intro 23998
dne 23999
mp 23167 4021 24000
intro 24001
gen 24002
mp 951 4021 24003
intro 24004
dne 24005
intro 24006
gen 24007
gen 24008
mp 985 23140 24009
intro 24010
= 51 247
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
imp 245 24016
imp 24017 89
= 51 266
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 264 24023
imp 24024 89
= 51 916
imp 24026 89
all 24027
imp 24028 89
imp 24029 89
imp 915 24030
imp 24031 89
imp 24025 24032
imp 258 24033
all 24034
all 24035
imp 24018 89
imp 24036 24037
imp 24038 89
imp 24039 89
imp 24018 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
spec 936 51 4021
s 14498
= 239 24047
imp 24048 89
all 24049
imp 24050 89
* 1 24047
+ 24052 51
= 51 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
imp 24051 24058
imp 24059 89
* 168 51
s 24061
= 7 24062
imp 24063 89
all 24064
imp 24065 89
* 1 24062
+ 24067 5
= 51 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
imp 24066 24073
imp 24074 89
* 278 51
s 24076
= 911 24077
imp 24078 89
all 24079
imp 24080 89
* 1 24077
+ 24082 909
= 51 24083
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24081 24088
imp 24089 89
imp 24075 24090
imp 258 24091
all 24092
all 24093
imp 24060 89
imp 24094 24095
imp 24096 89
imp 24097 89
imp 24060 24098
imp 24099 89
spec 24043 51 4021
+ 238 0
= 24102 24047
spec 24049 0 4021
= 24102 1
+ 51 51
= 1 24047
= 24047 1
= 1 24106
= 24106 1
+ 51 0
s 24111
= 24112 193
refl 24112
law 24114
subst 24113 24111 51 18115 24115
addS 51 0
law 24117
subst 24110 24112 238 24116 24118
refl 24106
law 24120
subst 24109 24106 238 24119 24121
= 24047 193
refl 24047
law 24124
subst 24123 14498 51 14499 24125
subst 24108 238 24106 24122 24126
subst 24107 24047 24106 24127 24125
+ 24106 0
add0 24106
law 24130
= 24102 6338
refl 24102
law 24133
subst 24132 238 24106 24122 24134
subst 24105 24129 24106 24131 24135
subst 24105 24106 24047 24128 24136
mp 24103 24104 24137
intro 24138
mp 24051 4021 24139
* 0 24047
+ 24141 51
= 51 24142
spec 24055 0 4021
= 1 24142
= 24142 1
+ 0 51
spec 3 51 4021
= 24142 6282
= 24141 1
* 0 24106
spec 49 24106 4021
= 24141 48
refl 24141
law 24154
subst 24153 24047 24106 24127 24155
subst 24150 24151 0 24152 24156
refl 24142
law 24158
subst 24149 24141 0 24157 24159
subst 24146 24147 51 24148 24160
subst 24145 24142 51 24161 24159
mp 24143 24144 24162
intro 24163
mp 24057 24140 24164
intro 24165
mp 24060 4021 24166
imp 97 3797
imp 13270 24168
spec 15983 0 15984
spec 24169 5 24170
mp 258 24171 4021
spec 97 5 4021
mp 14504 24172 24173
mp 18222 23011 24174
intro 24175
dne 24176
intro 24177
intro 24178
gen 24179
gen 24180
mp 24094 4021 24181
mp 24060 24182 24166
intro 24183
mp 24097 24167 24184
intro 24185
mp 24100 24101 24186
intro 24187
mp 24045 24046 24188
intro 24189
mp 938 24011 24190
intro 24191
imp 2370 89
all 24193
imp 24194 89
imp 906 24195
all 24196
imp 2356 89
all 24198
imp 24199 89
ind 906
spec 24198 51 4021
spec 309 1 4021
mp 309 24202 24203
intro 24204
mp 24200 24201 24205
imp 2463 89
all 24207
imp 24208 89
spec 24207 6286 4021
s 9651
+ 24211 1
= 24212 2438
imp 24213 89
all 24214
imp 24215 89
+ 2443 9651
= 17 24217
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
imp 24216 24222
imp 24223 89
imp 24224 89
imp 2436 24225
imp 24226 89
imp 24227 89
imp 254 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
imp 2400 24236
imp 755 4235
all 24238
all 24239
imp 24240 849
imp 24241 89
imp 24242 89
imp 254 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
= 15523 874
imp 24252 89
all 24253
imp 24254 89
+ 879 12761
= 17 24256
imp 24257 89
all 24258
imp 24259 89
imp 24260 89
imp 24255 24261
imp 24262 89
imp 24263 89
imp 14936 24264
imp 24265 89
imp 24266 89
imp 254 24267
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 24251 24275
all 24276
spec 902 17 4021
spec 24277 5 24278
spec 24237 1 24279
mp 860 24280 4021
mp 899 24210 24281
intro 24282
mp 24209 4021 24283
intro 24284
gen 24285
mp 905 4021 24286
intro 24287
dne 24288
intro 24289
gen 24290
mp 24197 24206 24291
gen 24292
mp 908 24192 24293
intro 24294
s 10890
+ 24296 1
= 24297 4327
imp 24298 89
all 24299
imp 24300 89
+ 4332 10890
= 17 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 24301 24307
imp 24308 89
imp 24309 89
imp 15412 24310
imp 24311 89
imp 24312 89
imp 254 24313
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 24309 23212
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
all 24327
spec 23232 15192 23258
s 10899
+ 24330 1
= 24331 3434
imp 24332 89
all 24333
imp 24334 89
+ 3439 10899
= 17 24336
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
imp 24335 24341
imp 24342 89
imp 24343 89
imp 4838 24344
imp 24345 89
imp 24346 89
imp 254 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
s 12907
+ 24356 1
= 24357 4900
imp 24358 89
all 24359
imp 24360 89
+ 4905 12907
= 17 24362
imp 24363 89
all 24364
imp 24365 89
imp 24366 89
imp 24361 24367
imp 24368 89
imp 24369 89
imp 4897 24370
imp 24371 89
imp 24372 89
imp 254 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
= 274 4282
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 4281 24386
imp 24387 89
imp 15818 24388
imp 3428 24389
all 24390
all 24391
= 112 24336
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
imp 24335 24397
imp 24398 89
imp 24399 89
imp 24392 24400
imp 24401 89
imp 24402 89
imp 23320 24403
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
spec 24379 5 4021
spec 24406 1 4021
= 4222 23396
imp 24411 89
all 24412
imp 24413 89
+ 23401 4220
= 584 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 24414 24420
imp 24421 89
spec 23449 10932 23453
mp 23413 24423 23462
= 4277 23419
imp 24425 89
all 24426
imp 24427 89
+ 23424 4275
= 591 24429
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
imp 24428 24434
imp 24435 89
imp 23482 24436
imp 23467 24437
= 4450 23498
imp 24439 89
all 24440
imp 24441 89
+ 23503 4448
= 762 24443
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
imp 24442 24448
imp 24449 89
imp 771 24450
imp 1008 24451
all 24452
spec 24453 5 4021
spec 24438 1 24454
mp 1079 24455 4021
mp 23207 24456 23676
mp 24422 24424 24457
intro 24458
mp 1079 24459 23698
mp 4234 4021 24460
intro 24461
* 17 1004
s 24463
+ 24464 1
= 24465 23706
imp 24466 89
all 24467
imp 24468 89
+ 23711 24463
= 274 24470
imp 24471 89
all 24472
imp 24473 89
imp 24474 89
imp 24469 24475
imp 24476 89
= 4277 23723
imp 24478 89
all 24479
imp 24480 89
+ 23728 4275
= 274 24482
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
imp 24481 24487
imp 24488 89
subst 24489 584 1 23913 4021
subst 24477 591 5 23720 24490
mp 4234 4021 24491
intro 24492
mp 23394 24462 24493
intro 24494
dne 24495
intro 24496
intro 24497
gen 24498
gen 24499
mp 15412 4021 24500
mp 24309 24501 4021
intro 24502
mp 24312 23392 24503
intro 24504
mp 24315 24410 24505
intro 24506
mp 24408 24409 24507
intro 24508
intro 24509
mp 24322 4021 23937
intro 24511
dne 24512
mp 23211 24510 24513
intro 24514
mp 24309 4021 4021
intro 24516
intro 24517
mp 24322 4021 24518
intro 24519
dne 24520
mp 24309 24515 24521
intro 24522
mp 24323 24523 4021
mp 24381 4021 24524
intro 24525
gen 24526
mp 24325 4021 24527
intro 24528
dne 24529
mp 24355 4021 24530
intro 24531
gen 24532
mp 24328 24329 24533
intro 24534
dne 24535
intro 24536
mp 850 4021 23967
intro 24538
dne 24539
mp 751 24537 24540
intro 24541
mp 848 4021 4021
intro 24543
intro 24544
mp 850 4021 24545
intro 24546
dne 24547
mp 848 24542 24548
intro 24549
mp 851 4021 4021
intro 24551
intro 24552
mp 853 4021 24553
intro 24554
dne 24555
mp 851 24550 24556
intro 24557
mp 853 4021 16214
intro 24559
dne 24560
mp 254 24558 24561
intro 24562
mp 854 24563 4021
mp 24321 4021 24564
intro 24565
gen 24566
mp 856 4021 24567
intro 24568
dne 24569
mp 15409 4021 24570
intro 24571
gen 24572
mp 859 4021 24573
intro 24574
dne 24575
intro 24576
gen 24577
gen 24578
gen 24579
mp 903 24295 24580
intro 24581
* 373 591
s 24583
= 7 24584
imp 24585 89
all 24586
imp 24587 89
* 1 24584
+ 24589 5
= 762 24590
imp 24591 89
all 24592
imp 24593 89
imp 24594 89
imp 24588 24595
imp 24596 89
imp 24597 89
all 24598
imp 804 89
all 24600
imp 24601 89
= 1004 266
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
imp 264 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
all 24612
spec 410 584 4021
spec 24613 274 24614
spec 24602 5 24615
= 169 24584
imp 24617 89
all 24618
imp 24619 89
+ 24589 17
= 762 24621
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 24620 24626
imp 24627 89
* 633 762
s 24629
= 7 24630
imp 24631 89
all 24632
imp 24633 89
* 1 24630
+ 24635 5
= 795 24636
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 24634 24641
imp 24642 89
* 633 584
s 24644
= 169 24645
imp 24646 89
all 24647
imp 24648 89
* 1 24645
+ 24650 17
= 591 24651
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
imp 24649 24656
imp 24657 89
= 7 24645
imp 24659 89
all 24660
imp 24661 89
+ 24650 5
= 591 24663
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 24662 24668
imp 24669 89
imp 24670 104
imp 24658 24671
* 635 591
s 24673
= 169 24674
imp 24675 89
all 24676
imp 24677 89
* 1 24674
+ 24679 17
= 762 24680
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
imp 24678 24685
imp 24686 89
= 7 24674
imp 24688 89
all 24689
imp 24690 89
+ 24679 5
= 762 24692
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
imp 24691 24697
imp 24698 89
imp 24699 104
imp 24687 24700
all 24701
* 373 762
s 24703
= 169 24704
imp 24705 89
all 24706
imp 24707 89
* 1 24704
+ 24709 17
= 795 24710
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
imp 24708 24715
imp 24716 89
= 7 24704
imp 24718 89
all 24719
imp 24720 89
+ 24709 5
= 795 24722
imp 24723 89
all 24724
imp 24725 89
imp 24726 89
imp 24721 24727
imp 24728 89
imp 24729 104
imp 24717 24730
all 24731
all 24732
= 1004 534
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
imp 532 24738
imp 24739 89
= 1004 689
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 688 24745
imp 24746 89
imp 24747 104
imp 24740 24748
all 24749
all 24750
all 24751
spec 702 274 4021
spec 24752 127 24753
spec 24733 17 24754
spec 24702 1 24755
spec 24672 5 24756
imp 24643 24670
imp 1687 24758
imp 755 23544
all 24760
spec 24761 17 4021
spec 24759 1 24762
mp 2021 24763 4021
mp 24597 24764 4021
mp 15933 24757 24765
mp 16103 24766 4021
subst 24643 1 5 24767 4021
mp 24628 4021 24768
intro 24769
gen 24770
mp 24599 24616 24771
intro 24772
dne 24773
intro 24774
intro 24775
intro 24776
gen 24777
gen 24778
gen 24779
gen 24780
gen 24781
gen 24782
gen 24783
mp 829 24582 24784
intro 24785
imp 436 358
imp 235 24787
all 24788
+ 13442 1
= 24790 5
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 24789 24795
imp 24796 89
imp 24797 89
imp 235 24798
imp 24799 89
imp 24800 89
all 24801
= 13445 5
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 361 24807
imp 24808 89
imp 24809 89
imp 235 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
spec 371 113 4021
spec 24815 5 24816
imp 804 273
imp 1482 24818
all 24819
all 24820
imp 24821 89
imp 1535 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 771 722
imp 755 24831
all 24832
all 24833
imp 24834 89
all 24835
imp 8316 358
imp 235 24837
all 24838
imp 804 722
imp 1482 24840
all 24841
all 24842
imp 24843 89
all 24844
imp 24845 89
imp 2857 24846
imp 24839 24847
imp 235 24848
imp 23543 722
imp 583 24850
all 24851
all 24852
imp 24853 89
all 24854
imp 24855 89
imp 2760 24856
imp 361 24857
imp 235 24858
all 24859
= 1145 593
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
imp 590 24865
imp 24866 89
imp 24867 722
imp 583 24868
all 24869
all 24870
imp 24871 89
all 24872
imp 24873 89
imp 3864 24874
imp 361 24875
imp 235 24876
all 24877
all 24878
spec 735 127 4021
spec 24879 112 24880
spec 24860 17 24881
spec 24849 1 24882
mp 235 24883 4021
mp 24789 24884 4021
= 2248 13442
imp 24886 89
all 24887
imp 24888 89
= 1214 1881
imp 24890 89
all 24891
imp 24892 89
imp 24806 2857
imp 24893 24894
= 2756 17
imp 24896 89
all 24897
imp 24898 89
imp 108 2760
imp 24899 24900
all 24901
spec 125 127 4021
spec 24902 9691 24903
spec 24895 1 24904
= 9691 9691
spec 24887 5 4021
refl 9691
law 24908
mp 24906 24907 24909
intro 24910
mp 24889 24905 24911
mp 24794 24912 4021
mp 2252 24885 24913
imp 23543 273
imp 1079 24915
all 24916
all 24917
imp 24918 89
imp 3750 24919
imp 24920 89
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
all 24925
imp 24926 89
= 634 23098
imp 24928 89
all 24929
imp 24930 89
* 1 23098
+ 24932 127
= 5 24933
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
imp 24931 24938
imp 24939 89
= 127 23200
imp 24941 89
all 24942
imp 24943 89
imp 24944 89
imp 23198 24945
imp 24946 89
= 112 23200
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 23198 24952
imp 24953 89
imp 24947 24954
imp 1482 24955
all 24956
all 24957
imp 24958 89
imp 24940 24959
imp 24960 89
imp 24961 89
all 24962
imp 8316 488
imp 235 24964
all 24965
= 8 584
imp 24967 89
all 24968
imp 24969 89
imp 24970 569
imp 235 24971
all 24972
s 10757
= 169 24974
imp 24975 89
all 24976
imp 24977 89
* 1 24974
+ 24979 17
= 5 24980
imp 24981 89
all 24982
imp 24983 89
imp 24984 89
imp 24978 24985
imp 24986 89
= 274 593
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
imp 590 24992
imp 24993 89
imp 24994 607
imp 1079 24995
all 24996
all 24997
imp 24998 89
imp 24987 24999
imp 25000 89
imp 25001 89
all 25002
imp 25003 89
imp 354 25004
imp 24973 25005
imp 565 25006
imp 354 440
imp 235 25008
all 25009
= 5 16096
imp 25011 89
all 25012
imp 25013 89
imp 25014 89
imp 16095 25015
imp 25016 89
= 584 764
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 761 25022
imp 25023 89
= 112 764
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 761 25029
imp 25030 89
imp 25024 25031
imp 583 25032
all 25033
all 25034
imp 25035 89
imp 25017 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 436 25041
imp 25010 25042
imp 432 25043
all 25044
spec 623 1 4021
spec 622 5 25046
spec 25045 112 25047
spec 25007 17 25048
mp 319 25049 4021
mp 24966 25050 4021
= 13445 17
imp 25052 89
all 25053
imp 25054 89
= 113 1881
imp 25056 89
all 25057
imp 25058 89
= 128 12084
imp 25060 89
all 25061
imp 25062 89
+ 12084 1
= 25064 5
imp 25065 89
all 25066
imp 25067 89
imp 25068 707
imp 25063 25069
imp 108 2252
imp 8368 25071
all 25072
spec 125 17 4021
spec 25073 13442 25074
spec 25070 5 25075
+ 17 274
= 25077 13442
spec 25057 274 4021
spec 7976 274 7977
mp 25078 25079 25080
intro 25081
mp 25059 25076 25082
mp 25055 25083 4021
mp 117 25051 25084
= 3330 1050
imp 25086 89
all 25087
imp 25088 89
+ 1055 584
= 17 25090
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25089 25095
imp 25096 89
imp 23566 273
imp 1044 25098
all 25099
all 25100
imp 25101 89
imp 25097 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
spec 25108 1 4021
imp 804 24954
imp 1482 25112
all 25113
all 25114
imp 25115 89
imp 24940 25116
imp 25117 89
spec 24922 17 4021
mp 24940 4021 4021
= 274 23475
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
imp 23473 25125
imp 25126 89
= 127 23475
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
imp 23473 25132
imp 25133 89
imp 25127 25134
imp 7452 25135
= 274 764
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
imp 761 25141
imp 25142 89
imp 25024 25143
imp 1044 25144
all 25145
spec 25146 5 4021
spec 25136 1 25147
mp 1482 25148 4021
* 373 795
s 25150
= 7 25151
imp 25152 89
all 25153
imp 25154 89
* 1 25151
+ 25156 5
= 1004 25157
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 25155 25162
imp 25163 89
imp 25164 25127
imp 7452 25165
imp 23566 25024
imp 1044 25167
all 25168
spec 25169 5 4021
spec 25166 1 25170
mp 1482 25171 4021
mp 804 25172 4021
mp 24947 25149 25173
intro 25174
intro 25175
gen 25176
gen 25177
mp 25115 25120 25178
intro 25179
mp 25118 25119 25180
intro 25181
mp 24924 25111 25182
intro 25183
intro 25184
mp 24958 4021 4021
intro 25186
intro 25187
mp 24960 4021 25188
intro 25189
dne 25190
mp 24958 25185 25191
intro 25192
intro 25120
intro 25194
mp 24960 4021 25195
intro 25196
dne 25197
mp 24940 25193 25198
intro 25199
mp 24961 25200 4021
mp 25110 4021 25201
intro 25202
gen 25203
mp 24963 25085 25204
intro 25205
dne 25206
mp 24927 4021 25207
intro 25208
gen 25209
mp 24836 24914 25210
intro 25211
dne 25212
intro 25213
mp 24794 4021 4021
intro 25215
intro 25216
mp 24796 4021 25217
intro 25218
dne 25219
mp 24794 25214 25220
intro 25221
mp 24789 4021 4021
intro 25223
intro 25224
mp 24796 4021 25225
intro 25226
dne 25227
mp 24789 25222 25228
intro 25229
mp 24797 4021 4021
intro 25231
intro 25232
mp 24799 4021 25233
intro 25234
dne 25235
mp 24797 25230 25236
intro 25237
mp 235 4021 4021
intro 25239
intro 25240
mp 24799 4021 25241
intro 25242
dne 25243
mp 235 25238 25244
intro 25245
mp 24800 25246 4021
mp 24830 4021 25247
intro 25248
gen 25249
mp 24802 24817 25250
intro 25251
dne 25252
gen 25253
gen 25254
gen 25255
gen 25256
mp 788 24786 25257
intro 25258
imp 771 24954
imp 14323 25260
all 25261
all 25262
imp 25263 89
all 25264
imp 25265 89
imp 354 25266
all 25267
spec 25267 5 4021
spec 92 5 4021
mp 18227 25269 25270
intro 25271
= 169 633
imp 25273 89
all 25274
imp 25275 89
imp 25276 25260
all 25277
all 25278
imp 25279 89
all 25280
imp 25281 89
imp 495 25282
imp 25267 25283
all 25284
imp 258 723
all 25286
all 25287
imp 25288 89
all 25289
imp 25290 89
imp 14504 25291
ind 25267
= 0 266
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
imp 264 25298
imp 25299 89
imp 23207 25300
imp 258 25301
all 25302
all 25303
spec 25289 0 4021
mp 25304 25305 24181
intro 25306
intro 25307
mp 25292 25293 25308
mp 354 4021 4021
imp 804 607
imp 4219 25311
all 25312
all 25313
imp 25314 89
all 25315
imp 25316 89
imp 23482 89
all 25318
imp 771 89
all 25320
imp 25321 89
= 795 266
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 264 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
all 25332
spec 410 274 4021
spec 25333 127 25334
spec 25322 5 25335
imp 23543 25031
imp 865 25337
all 25338
all 25339
imp 25340 89
all 25341
imp 25342 89
* 633 274
s 25344
= 169 25345
imp 25346 89
all 25347
imp 25348 89
* 1 25345
+ 25350 17
= 5 25351
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 25349 25356
imp 25357 89
imp 25143 25031
imp 755 25359
all 25360
all 25361
imp 25362 89
imp 25358 25363
imp 25364 89
imp 25365 89
all 25366
= 59 584
imp 25368 89
all 25369
imp 25370 89
imp 8316 25371
imp 235 25372
all 25373
* 635 584
s 25375
= 169 25376
imp 25377 89
all 25378
imp 25379 89
* 1 25376
+ 25381 17
= 5 25382
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
imp 25380 25387
imp 25388 89
= 584 797
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 794 25394
imp 25395 89
= 112 797
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
imp 794 25401
imp 25402 89
imp 25396 25403
imp 1482 25404
all 25405
all 25406
imp 25407 89
imp 25389 25408
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 8316 25413
imp 25374 25414
imp 4270 25415
= 59 591
imp 25417 89
all 25418
imp 25419 89
imp 354 25420
imp 235 25421
all 25422
= 5 24621
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
imp 24620 25428
imp 25429 89
= 591 23536
imp 25431 89
all 25432
imp 25433 89
imp 25434 89
imp 23534 25435
imp 25436 89
= 112 23536
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
imp 23534 25442
imp 25443 89
imp 25437 25444
imp 583 25445
all 25446
all 25447
imp 25448 89
imp 25430 25449
imp 25450 89
imp 25451 89
all 25452
imp 25453 89
imp 24970 25454
imp 25423 25455
imp 4274 25456
all 25457
= 762 593
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 590 25463
imp 25464 89
imp 25465 607
imp 583 25466
all 25467
all 25468
imp 25469 89
imp 579 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
imp 354 25475
imp 572 25476
imp 565 25477
all 25478
all 25479
spec 623 5 4021
spec 25480 112 25481
spec 25458 17 25482
spec 25416 1 25483
mp 432 25484 4021
= 8 591
imp 25486 89
all 25487
imp 25488 89
imp 25489 25371
imp 235 25490
spec 25491 1 4021
mp 235 25492 4021
imp 2252 108
imp 8363 25494
spec 125 1 4021
spec 124 112 25496
spec 25495 274 25497
mp 436 25498 4021
mp 14716 25499 4021
mp 24970 25493 25500
intro 25501
intro 25502
gen 25503
mp 443 25485 25504
imp 3864 108
imp 23683 25506
spec 124 584 25496
spec 25507 112 25508
* 633 591
s 25510
= 7 25511
imp 25512 89
all 25513
imp 25514 89
* 1 25511
+ 25516 5
= 762 25517
imp 25518 89
all 25519
imp 25520 89
imp 25521 89
imp 25515 25522
imp 25523 89
= 8 762
imp 25525 89
all 25526
imp 25527 89
imp 25524 25528
= 8 795
imp 25530 89
all 25531
imp 25532 89
imp 804 25533
all 25534
= 8 1004
imp 25536 89
all 25537
imp 25538 89
imp 24609 25539
all 25540
all 25541
spec 628 584 4021
spec 25542 274 25543
spec 25535 17 25544
spec 25529 1 25545
mp 23482 25546 4021
mp 25489 25509 25547
mp 6630 25548 4021
mp 436 25505 25549
imp 23566 25403
imp 2433 25551
all 25552
all 25553
imp 25554 89
all 25555
imp 25556 89
spec 25555 1 4021
= 5 274
imp 25559 89
= 584 24722
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 24721 25565
imp 25566 89
= 127 24722
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 24721 25572
imp 25573 89
imp 25567 25574
imp 7397 25575
= 274 23536
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
imp 23534 25581
imp 25582 89
imp 25437 25583
imp 1079 25584
all 25585
spec 25586 5 4021
spec 25576 1 25587
mp 755 25588 4021
* 373 1004
s 25590
= 7 25591
imp 25592 89
all 25593
imp 25594 89
* 1 25591
+ 25596 5
= 1145 25597
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
imp 25595 25602
imp 25603 89
imp 25604 25567
imp 7397 25605
imp 23590 25437
imp 1079 25607
all 25608
spec 25609 5 4021
spec 25606 1 25610
mp 755 25611 4021
mp 23543 25612 4021
mp 25143 25589 25613
intro 25614
spec 23686 274 23687
spec 23693 274 23694
mp 865 25617 4021
mp 13113 25616 25618
mp 25560 25619 4021
mp 755 25615 25620
mp 25031 4021 25621
intro 25622
* 6 762
s 25624
= 169 25625
imp 25626 89
all 25627
imp 25628 89
* 1 25625
+ 25630 17
= 127 25631
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 25629 25636
imp 25637 89
subst 13106 5 274 4021 13145
* 861 795
s 25640
= 7 25641
imp 25642 89
all 25643
imp 25644 89
* 1 25641
+ 25646 5
= 1004 25647
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
imp 25645 25652
imp 25653 89
* 1048 762
s 25655
= 7 25656
imp 25657 89
all 25658
imp 25659 89
* 1 25656
+ 25661 5
= 127 25662
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
imp 25660 25667
imp 25668 89
= 634 25641
imp 25670 89
all 25671
imp 25672 89
+ 25646 127
= 1004 25674
imp 25675 89
all 25676
imp 25677 89
imp 25678 89
imp 25673 25679
imp 25680 89
* 1048 1004
s 25682
= 1012 25683
imp 25684 89
all 25685
imp 25686 89
* 1 25683
+ 25688 274
= 1145 25689
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 25687 25694
imp 25695 89
= 7 25683
imp 25697 89
all 25698
imp 25699 89
+ 25688 5
= 1145 25701
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
imp 25700 25706
imp 25707 89
imp 25708 4826
imp 25696 25709
* 1013 1145
s 25711
= 169 25712
imp 25713 89
all 25714
imp 25715 89
* 1 25712
+ 25717 17
= 1266 25718
imp 25719 89
all 25720
imp 25721 89
imp 25722 89
imp 25716 25723
imp 25724 89
= 7 25712
imp 25726 89
all 25727
imp 25728 89
+ 25717 5
= 1266 25730
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
imp 25729 25735
imp 25736 89
imp 25737 104
imp 25725 25738
all 25739
* 373 1266
s 25741
= 169 25742
imp 25743 89
all 25744
imp 25745 89
* 1 25742
+ 25747 17
= 1229 25748
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
imp 25746 25753
imp 25754 89
= 7 25742
imp 25756 89
all 25757
imp 25758 89
+ 25747 5
= 1229 25760
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 25759 25765
imp 25766 89
imp 25767 104
imp 25755 25768
all 25769
all 25770
= 1258 534
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
imp 532 25776
imp 25777 89
= 1258 689
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
imp 688 25783
imp 25784 89
imp 25785 104
imp 25778 25786
all 25787
all 25788
all 25789
spec 702 795 4021
spec 25790 762 25791
spec 25771 274 25792
spec 25740 112 25793
spec 25710 1 25794
mp 25681 25795 4021
mp 25654 25796 4021
subst 25669 112 1 25797 4021
intro 25798
* 6 1004
s 25800
= 169 25801
imp 25802 89
all 25803
imp 25804 89
* 1 25801
+ 25806 17
= 1145 25807
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 25805 25812
imp 25813 89
subst 21988 274 5 25639 22049
subst 25814 5 274 25815 4021
mp 25654 25799 25816
subst 25638 274 5 25639 25817
mp 25031 4021 25818
intro 25819
mp 25560 25623 25820
intro 25821
dne 25822
intro 25823
intro 25824
gen 25825
gen 25826
mp 25340 25558 25827
intro 25828
intro 25829
mp 25362 4021 4021
intro 25831
intro 25832
mp 25364 4021 25833
intro 25834
dne 25835
mp 25362 25830 25836
intro 25837
mp 25358 4021 4021
intro 25839
intro 25840
mp 25364 4021 25841
intro 25842
dne 25843
mp 25358 25838 25844
intro 25845
mp 25365 25846 4021
mp 25557 4021 25847
intro 25848
gen 25849
mp 25367 25550 25850
intro 25851
dne 25852
mp 25343 4021 25853
intro 25854
gen 25855
mp 25319 25336 25856
intro 25857
dne 25858
mp 25317 4021 25859
intro 25860
gen 25861
mp 25265 25310 25862
intro 25863
dne 25864
intro 25865
= 25 168
imp 25867 89
all 25868
imp 25869 89
imp 186 108
imp 25870 25871
spec 124 193 25496
spec 25872 17 25873
spec 102 1 4021
mp 102 25874 25875
mp 495 25876 4021
mp 354 25866 25877
intro 25878
intro 25879
gen 25880
mp 25285 25309 25881
mp 25268 25272 25882
intro 25883
intro 25884
intro 25885
gen 25886
gen 25887
gen 25888
gen 25889
mp 736 25259 25890
intro 25891
+ 542 5
= 25893 274
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 688 25898
imp 25899 89
+ 542 17
= 25901 274
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
imp 532 25906
imp 25907 89
= 737 25345
imp 25909 89
all 25910
imp 25911 89
* 25345 1
+ 25913 112
= 25914 584
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
imp 25912 25919
imp 25920 89
= 7 25345
imp 25922 89
all 25923
imp 25924 89
+ 25913 5
= 25926 584
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
imp 25925 25931
imp 25932 89
imp 25933 6065
imp 25921 25934
* 25376 1
+ 25936 17
= 25937 591
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
imp 25380 25942
imp 25943 89
= 7 25376
imp 25945 89
all 25946
imp 25947 89
+ 25936 5
= 25949 591
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
imp 25948 25954
imp 25955 89
imp 25956 104
imp 25944 25957
all 25958
= 659 762
imp 25960 89
all 25961
imp 25962 89
imp 25963 89
imp 658 25964
imp 25965 89
= 379 762
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 377 25971
imp 25972 89
imp 25973 104
imp 25966 25974
all 25975
all 25976
spec 678 127 4021
spec 25977 259 25978
spec 25959 5 25979
spec 25935 1 25980
+ 25350 5
= 584 25982
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
imp 25925 25987
imp 25988 89
imp 25989 25933
* 586 1
+ 25991 5
= 25992 591
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 590 25997
imp 25998 89
imp 600 25999
all 26000
= 762 266
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
imp 264 26006
imp 26007 89
= 393 762
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 264 26013
imp 26014 89
imp 26008 26015
all 26016
all 26017
spec 683 127 4021
spec 26018 112 26019
spec 26001 17 26020
spec 25990 5 26021
mp 541 26022 4021
mp 25908 25981 26023
spec 25990 1 26021
mp 696 26025 4021
mp 25900 26024 26026
intro 26027
intro 26028
gen 26029
gen 26030
gen 26031
gen 26032
gen 26033
mp 703 25892 26034
intro 26035
mp 264 4021 4021
intro 26037
intro 26038
mp 272 4021 26039
intro 26040
dne 26041
mp 264 4021 26042
mp 270 4021 4021
intro 26044
intro 26045
mp 272 4021 26046
intro 26047
dne 26048
spec 25903 1 4021
* 500 5
+ 26051 17
= 26052 1
subst 22053 127 266 4021 22158
= 26052 42
= 542 533
spec 66 260 4021
spec 26056 1 26057
refl 393
law 26059
subst 26055 392 265 26058 26060
subst 26053 266 127 26054 26061
mp 394 26050 26062
intro 26063
mp 25905 4021 26064
intro 26065
gen 26066
mp 269 26049 26067
intro 26068
dne 26069
mp 397 26043 26070
intro 26071
intro 26072
gen 26073
gen 26074
gen 26075
gen 26076
mp 684 26036 26077
intro 26078
imp 645 89
all 26080
+ 640 17
= 641 26082
= 4076 7975
imp 26084 18471
spec 22143 17 22144
spec 26085 640 26086
+ 8591 127
= 26088 1
+ 18926 112
+ 8591 112
= 26090 26091
imp 354 6065
imp 121 26093
spec 214 5 4021
spec 26094 1 26095
= 737 635
imp 26097 89
all 26098
imp 26099 89
+ 1486 112
= 26101 584
+ 18926 127
= 26103 584
imp 26104 204
imp 26102 26105
imp 17118 26106
+ 1083 127
= 26108 591
+ 19846 274
= 26110 591
imp 26111 204
imp 26109 26112
imp 17218 26113
all 26114
= 3330 1013
imp 26116 89
all 26117
imp 26118 89
+ 1049 274
= 26120 762
+ 19691 17
= 26122 762
imp 26123 204
imp 26121 26124
imp 26119 26125
all 26126
all 26127
+ 1014 112
= 26129 795
* 1013 1
+ 26131 17
= 26132 795
imp 26133 204
imp 26130 26134
imp 17828 26135
all 26136
all 26137
all 26138
= 641 1004
= 644 1004
imp 26141 204
imp 26140 26142
imp 639 26143
all 26144
all 26145
all 26146
all 26147
spec 653 274 4021
spec 26148 127 26149
spec 26139 17 26150
spec 26128 112 26151
spec 26115 1 26152
spec 26107 5 26153
mp 26100 26154 4021
mp 645 26155 4021
mp 642 26156 4021
mp 108 26096 26157
= 26088 584
= 26090 584
imp 26160 354
imp 26159 26161
imp 10459 26162
+ 1083 274
= 26164 591
+ 19846 127
= 26166 591
imp 26167 204
imp 26165 26168
imp 17656 26169
all 26170
+ 1049 584
= 26172 762
imp 26173 26124
imp 17726 26174
all 26175
all 26176
spec 26139 112 26150
spec 26177 17 26178
spec 26171 5 26179
spec 26163 1 26180
mp 639 26181 4021
mp 642 26182 4021
mp 645 26183 4021
mp 204 26158 26184
subst 13106 5 1 26185 13145
subst 6069 1 5 26186 6106
refl 26082
law 26188
subst 26092 5 1 26187 26189
= 1 26101
refl 644
law 26192
subst 26191 644 274 4021 26193
subst 22037 644 26082 26190 26194
subst 26089 274 26082 26195 4021
mp 26083 26087 26196
mp 15710 4021 26197
intro 26198
gen 26199
mp 26081 4021 26200
intro 26201
dne 26202
mp 37 4021 26203
intro 26204
gen 26205
mp 662 4021 26206
intro 26207
dne 26208
intro 26209
mp 670 4021 4021
intro 26211
intro 26212
mp 672 4021 26213
intro 26214
dne 26215
mp 670 26210 26216
intro 26217
mp 377 4021 4021
intro 26219
intro 26220
mp 672 4021 26221
intro 26222
dne 26223
mp 377 26218 26224
intro 26225
mp 673 26226 4021
intro 26227
mp 663 4021 4021
intro 26229
intro 26230
mp 665 4021 26231
intro 26232
dne 26233
mp 663 26228 26234
intro 26235
mp 658 4021 4021
intro 26237
intro 26238
mp 665 4021 26239
intro 26240
dne 26241
mp 658 26236 26242
intro 26243
mp 666 26244 4021
intro 26245
intro 26246
gen 26247
gen 26248
gen 26249
gen 26250
mp 679 26079 26251
intro 26252
s 26088
+ 26254 1
= 26255 26088
imp 26256 89
all 26257
imp 26258 89
spec 181 641 4021
+ 26101 1
= 26261 26088
imp 26262 89
all 26263
imp 26264 89
= 26255 26101
imp 26266 89
all 26267
imp 26268 89
+ 8593 274
s 26270
+ 26271 1
+ 15349 127
= 26272 26273
imp 26274 89
all 26275
imp 26276 89
+ 26273 1
= 26278 5
imp 26279 89
all 26280
imp 26281 89
= 26272 5
imp 26283 89
all 26284
imp 26285 89
imp 26282 26286
imp 26277 26287
* 1048 127
+ 26289 584
s 26290
+ 26291 1
= 26292 17
imp 26293 89
all 26294
imp 26295 89
= 26292 5
imp 26297 89
all 26298
imp 26299 89
imp 108 26300
imp 26296 26301
all 26302
s 641
spec 125 26304 4021
spec 26303 644 26305
spec 26288 641 26306
+ 8591 635
+ 26308 1
= 26309 26101
imp 26310 89
all 26311
imp 26312 89
= 26255 26308
imp 26314 89
all 26315
imp 26316 89
+ 8593 861
= 26272 26318
imp 26319 89
all 26320
imp 26321 89
+ 26318 1
= 26323 5
imp 26324 89
all 26325
imp 26326 89
imp 26327 26286
imp 26322 26328
+ 640 633
spec 26303 26330 26305
spec 26329 644 26331
+ 8591 633
+ 26333 1
= 26334 26308
imp 26335 89
all 26336
imp 26337 89
= 26255 26333
imp 26339 89
all 26340
imp 26341 89
+ 8593 635
= 26272 26343
imp 26344 89
all 26345
imp 26346 89
+ 26343 1
= 26348 5
imp 26349 89
all 26350
imp 26351 89
imp 26352 26286
imp 26347 26353
+ 640 373
spec 26303 26355 26305
spec 26354 26330 26356
= 26304 26355
= 26254 1
imp 26359 26286
spec 110 26304 4021
spec 26360 26355 26361
= 1 26333
addS 640 112
law 26364
refl 26355
law 26366
subst 26363 26355 26304 26365 26367
mp 26358 26362 26368
mp 26342 26357 26369
+ 8591 1
= 26371 8591
imp 26372 89
all 26373
imp 26374 89
+ 8593 1
= 26376 8593
imp 26377 89
all 26378
imp 26379 89
+ 8593 5
= 26348 26381
imp 26382 89
all 26383
imp 26384 89
imp 4062 26385
imp 26380 26386
+ 26289 1
= 26388 26289
imp 26389 89
all 26390
imp 26391 89
+ 26289 17
+ 26393 1
+ 26289 5
= 26394 26395
imp 26396 89
all 26397
imp 26398 89
imp 108 26399
imp 26392 26400
all 26401
+ 9742 1
= 26403 112
imp 26404 89
all 26405
imp 26406 89
+ 9742 17
+ 26408 1
= 26409 135
imp 26410 89
all 26411
imp 26412 89
imp 108 26413
imp 26407 26414
all 26415
all 26416
spec 144 640 4021
spec 26417 640 26418
spec 26402 373 26419
spec 26387 633 26420
spec 92 640 4021
mp 26375 26421 26422
mp 639 26423 4021
mp 26338 26370 26424
mp 26317 26332 26425
+ 1486 1
= 26427 26101
imp 26428 89
all 26429
imp 26430 89
= 26309 1486
imp 26432 89
all 26433
imp 26434 89
= 26323 15349
imp 26436 89
all 26437
imp 26438 89
= 15350 5
imp 26440 89
all 26441
imp 26442 89
imp 26443 26327
imp 26439 26444
+ 26289 1048
+ 26446 1
= 26447 17
imp 26448 89
all 26449
imp 26450 89
= 26447 5
imp 26452 89
all 26453
imp 26454 89
imp 108 26455
imp 26451 26456
all 26457
spec 125 26330 4021
spec 26458 643 26459
spec 26445 644 26460
* 635 168
+ 26462 1
= 26463 1486
imp 26464 89
all 26465
imp 26466 89
= 26309 26462
imp 26468 89
all 26469
imp 26470 89
* 861 373
= 26323 26472
imp 26473 89
all 26474
imp 26475 89
+ 26472 1
= 26477 5
imp 26478 89
all 26479
imp 26480 89
imp 26481 26327
imp 26476 26482
* 633 6
spec 26458 26484 26459
spec 26483 643 26485
= 26330 26484
= 26308 1
imp 26488 26327
spec 110 26330 4021
spec 26489 26484 26490
= 1 26462
mulS 633 5
law 26493
refl 26484
law 26495
subst 26492 26484 26330 26494 26496
mp 26487 26491 26497
mp 26471 26486 26498
= 26477 1083
imp 26500 89
all 26501
imp 26502 89
imp 3797 26503
imp 16140 26504
= 1207 1048
imp 26506 89
all 26507
imp 26508 89
= 15358 1049
imp 26510 89
all 26511
imp 26512 89
imp 108 26513
imp 26509 26514
all 26515
* 1013 17
+ 26517 1
= 26518 148
imp 26519 89
all 26520
imp 26521 89
imp 108 26522
imp 7216 26523
all 26524
all 26525
spec 157 633 4021
spec 26526 633 26527
spec 26516 6 26528
spec 26505 1 26529
mp 16136 26530 16173
mp 186 26531 4021
mp 26467 26499 26532
mp 26435 26461 26533
= 644 644
spec 26429 17 4021
mp 26535 26536 26193
intro 26537
mp 26431 26534 26538
mp 26313 26426 26539
mp 26269 26307 26540
= 644 641
= 26101 1
imp 26543 26282
spec 110 644 4021
spec 26544 641 26545
= 1 26088
refl 641
law 26548
subst 26547 641 274 4021 26549
subst 26543 274 641 26550 4021
mp 26542 26546 26551
mp 26265 26541 26552
mp 26259 26260 26553
intro 26554
mp 186 26555 22650
intro 26556
dne 26557
intro 26558
intro 26559
intro 26560
gen 26561
gen 26562
gen 26563
gen 26564
gen 26565
gen 26566
mp 654 26253 26567
intro 26568
imp 6069 89
spec 210 1 4021
spec 209 5 26571
mp 204 26572 23032
subst 6069 1 5 4021 6106
mp 104 6068 26574
mp 108 4021 26575
intro 26576
mp 26570 26573 26577
intro 26578
gen 26579
gen 26580
mp 632 26569 26581
intro 26582
+ 5 265
= 26584 127
spec 8361 265 4021
* 5 500
+ 17 26587
= 26588 1
spec 6304 265 6305
subst 26589 266 127 26054 26590
mp 26585 26586 26591
intro 26592
mp 8363 4021 26593
intro 26594
gen 26595
mp 269 26049 26596
intro 26597
dne 26598
intro 26599
gen 26600
gen 26601
gen 26602
gen 26603
mp 629 26583 26604
intro 26605
* 6 274
s 26607
* 26608 1
* 25345 17
s 26610
= 26609 26611
imp 26612 89
all 26613
imp 26614 89
imp 2654 26615
all 26616
imp 26617 89
all 26618
imp 204 440
imp 235 26620
all 26621
* 6 584
s 26623
* 26624 1
* 23469 17
s 26626
= 26625 26627
imp 26628 89
all 26629
imp 26630 89
imp 495 26631
all 26632
imp 26633 89
all 26634
imp 26635 89
imp 26622 26636
imp 432 26637
spec 514 17 4021
spec 26638 5 26639
mp 565 26640 4021
mp 572 26641 4021
+ 25350 112
= 5 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 89
imp 25912 26648
imp 26649 89
imp 771 25031
imp 755 26651
all 26652
all 26653
imp 26654 89
imp 26650 26655
imp 26656 89
imp 26657 89
all 26658
imp 26659 89
s 26051
* 499 274
+ 26662 17
* 26661 26663
+ 274 26664
= 26665 534
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 532 26670
imp 26671 89
* 25376 112
s 26673
* 25375 591
+ 26675 127
* 26674 26676
+ 591 26677
= 26678 593
imp 26679 89
all 26680
imp 26681 89
imp 26682 89
imp 590 26683
imp 26684 89
imp 600 26685
imp 583 26686
all 26687
all 26688
imp 26689 89
imp 26672 26690
imp 26691 89
s 392
* 259 127
+ 26694 5
* 26693 26695
+ 127 26696
spec 26658 26697 4021
= 25 499
imp 26699 89
all 26700
imp 26701 89
imp 121 23692
spec 175 5 4021
spec 26703 259 26704
= 128 499
imp 26706 89
all 26707
imp 26708 89
imp 2252 121
imp 17038 26710
imp 108 707
imp 13256 26712
all 26713
spec 125 5 4021
spec 26714 112 26715
spec 26711 259 26716
mp 13251 26717 4021
+ 23370 1
= 26719 499
imp 26720 89
all 26721
imp 26722 89
= 128 23370
imp 26724 89
all 26725
imp 26726 89
* 51 274
= 2248 26728
imp 26729 89
all 26730
imp 26731 89
+ 26728 1
= 26733 5
imp 26734 89
all 26735
imp 26736 89
imp 26737 2252
imp 26732 26738
spec 6159 9707 6160
spec 26739 259 26740
= 112 9707
spec 6164 9707 6165
= 1 23370
spec 56 112 4021
refl 9707
law 26746
subst 26744 9707 112 26745 26747
mp 26742 26743 26748
mp 26727 26741 26749
= 26733 640
imp 26751 89
all 26752
imp 26753 89
imp 2252 26754
imp 4054 26755
+ 6308 1
= 26757 1486
imp 26758 89
all 26759
imp 26760 89
imp 108 26761
imp 4058 26762
all 26763
= 26757 148
imp 26765 89
all 26766
imp 26767 89
imp 108 26768
imp 565 26769
all 26770
all 26771
spec 157 51 4021
spec 26772 168 26773
spec 26764 112 26774
spec 26756 112 26775
mp 18793 26776 7777
spec 92 112 4021
mp 17939 26777 26778
mp 26723 26750 26779
mp 26709 26718 26780
mp 26702 26705 26781
mp 532 4021 26782
* 1 26695
+ 26784 127
* 26785 260
+ 26786 5
= 26697 26787
spec 26667 26785 4021
s 542
* 26790 26663
+ 274 26791
* 1 26663
+ 26793 274
* 26794 500
+ 26795 17
= 26792 26796
s 25913
* 25344 584
+ 26799 5
* 26798 26800
+ 584 26801
* 1 26800
+ 26803 584
* 26804 25345
+ 26805 5
= 26802 26806
all 26807
s 25936
* 25375 17
+ 26810 5
* 26809 26811
+ 17 26812
* 1 26811
+ 26814 17
* 26815 25376
+ 26816 5
= 26813 26817
all 26818
all 26819
spec 527 259 4021
spec 26820 127 26821
spec 26808 5 26822
spec 26797 1 26823
mp 26788 26789 26824
intro 26825
mp 26669 26783 26826
intro 26827
mp 26672 4021 26828
= 25991 26677
imp 26830 89
all 26831
imp 26832 89
* 24584 1
= 26834 5
imp 26835 89
all 26836
imp 26837 89
= 13018 24621
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
imp 24620 26843
imp 26844 89
imp 26838 26845
imp 24628 26846
+ 26799 112
* 26611 26848
= 169 24630
imp 26850 89
all 26851
imp 26852 89
+ 24635 17
= 795 26854
imp 26855 89
all 26856
imp 26857 89
imp 26858 89
imp 26853 26859
imp 26860 89
* 24630 1
= 26862 5
imp 26863 89
all 26864
imp 26865 89
+ 795 5
= 26867 26854
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
imp 26853 26872
imp 26873 89
imp 26866 26874
imp 26861 26875
all 26876
= 169 25151
imp 26878 89
all 26879
imp 26880 89
+ 25156 17
= 1004 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 26881 26887
imp 26888 89
* 25151 1
= 26890 5
imp 26891 89
all 26892
imp 26893 89
+ 1004 5
= 26895 26882
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 26881 26900
imp 26901 89
imp 26894 26902
imp 26889 26903
all 26904
all 26905
= 1145 534
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
imp 532 26911
imp 26912 89
+ 1145 5
= 26914 534
imp 26915 89
all 26916
imp 26917 89
imp 26918 89
imp 532 26919
imp 26920 89
imp 546 26921
imp 26913 26922
all 26923
all 26924
all 26925
spec 560 584 4021
spec 26926 274 26927
spec 26906 5 26928
spec 26877 1 26929
spec 26847 26849 26930
mp 600 26931 4021
= 25991 26674
imp 26933 89
all 26934
imp 26935 89
* 861 591
s 26937
* 26938 127
s 26939
= 26834 26940
imp 26941 89
all 26942
imp 26943 89
* 26940 5
= 26834 26945
imp 26946 89
all 26947
imp 26948 89
imp 26944 26949
= 26862 17
imp 26951 89
all 26952
imp 26953 89
= 26862 69
imp 26955 89
all 26956
imp 26957 89
imp 26954 26958
all 26959
spec 339 26608 4021
spec 26960 26611 26961
spec 26950 26848 26962
* 6 591
s 26964
* 26965 1
= 26966 26940
imp 26967 89
all 26968
imp 26969 89
imp 2852 26970
spec 26971 5 4021
mp 583 26972 4021
mp 26936 26963 26973
mp 26833 26932 26974
intro 26975
intro 26976
gen 26977
gen 26978
mp 26689 26829 26979
intro 26980
mp 26692 26698 26981
intro 26982
mp 26660 4021 26983
intro 26984
gen 26985
mp 26619 26642 26986
intro 26987
dne 26988
intro 26989
intro 26990
intro 26991
gen 26992
gen 26993
gen 26994
gen 26995
mp 624 26606 26996
intro 26997
mp 532 4021 4021
intro 26999
intro 27000
mp 540 4021 27001
intro 27002
dne 27003
mp 532 4021 27004
mp 538 4021 4021
intro 27006
intro 27007
mp 540 4021 27008
intro 27009
dne 27010
= 7908 26643
imp 27012 89
all 27013
imp 27014 89
= 25913 17
imp 27016 89
all 27017
+ 25381 127
= 1577 27019
imp 27020 89
all 27021
imp 27022 89
* 8 25345
+ 27024 112
= 7908 27025
spec 27021 8 4021
* 18 25376
+ 27028 127
= 7975 27029
* 5 25345
+ 27031 112
subst 21875 584 27032 4021 21984
* 17 25376
+ 27034 127
+ 27035 1
= 27036 27029
* 25376 5
= 1 27038
refl 25913
law 27040
subst 27039 25913 17 4021 27041
subst 5617 17 25913 27042 5983
+ 27035 27038
= 27044 1
* 1 20113
+ 275 112
+ 20114 27047
+ 5 27048
+ 9561 27049
+ 27046 27050
+ 1 27051
= 1 27029
= 27029 1
+ 20114 275
+ 5 27055
+ 9561 27056
+ 27046 27057
+ 1 27058
+ 27059 112
+ 20133 4926
+ 17 27061
+ 2327 27062
+ 21280 27063
+ 5 27064
+ 27065 127
= 27066 1
+ 27058 112
+ 1 27068
+ 27064 127
+ 5 27070
= 27071 8
= 27070 1
+ 27057 112
+ 27046 27074
+ 27063 127
+ 21280 27076
+ 21280 1
= 27077 27078
= 27076 1
+ 27056 112
+ 9561 27081
+ 27062 127
+ 2327 27083
+ 2327 1
= 27084 27085
= 27083 1
+ 27055 112
+ 5 27088
+ 27061 127
+ 17 27090
= 27091 25
+ 27061 1
+ 4926 1
+ 20133 27094
= 27093 27095
+ 20264 5
+ 27097 1
+ 20264 8
= 27098 27099
all 27100
spec 23 20114 4021
spec 27101 275 27102
spec 27096 112 27103
refl 27089
law 27105
subst 27092 27088 27048 27104 27106
+ 27062 1
+ 17 27093
= 27108 27109
+ 112 8
= 159 27111
all 27112
spec 23 5 4021
spec 27113 27055 27114
spec 27110 112 27115
subst 27087 27089 27049 27107 27116
refl 27082
law 27118
subst 27086 27081 27049 27117 27119
+ 27063 1
+ 2327 27108
= 27121 27122
+ 9052 5
+ 27124 1
+ 9052 8
= 27125 27126
all 27127
spec 23 9561 4021
spec 27128 27056 27129
spec 27123 112 27130
subst 27080 27082 27050 27120 27131
refl 27075
law 27133
subst 27079 27074 27050 27132 27134
+ 27064 1
+ 21280 27121
= 27136 27137
+ 21286 5
+ 27139 1
+ 21286 8
= 27140 27141
all 27142
spec 23 27046 4021
spec 27143 27057 27144
spec 27138 112 27145
subst 27073 27075 27051 27135 27146
refl 27069
law 27148
subst 27072 27068 27051 27147 27149
+ 27065 1
+ 5 27136
= 27151 27152
spec 23 1 4021
spec 22 27058 27154
spec 27153 112 27155
subst 27067 27069 27052 27150 27156
= 27029 4076
= 27028 1
+ 20113 274
+ 51 27160
* 13 27161
+ 5 17
+ 20105 584
+ 51 27164
* 27163 27165
= 27166 1
+ 27046 9561
+ 1 27168
+ 27169 27056
+ 21280 2327
+ 5 27171
+ 27172 27062
= 27173 1
+ 27168 27056
+ 1 27175
+ 27171 27062
+ 5 27177
= 27178 8
+ 27171 1
+ 21280 27085
= 27180 27181
spec 27143 9561 27144
spec 27182 27056 27183
refl 27176
law 27185
subst 27179 27175 27058 27184 27186
+ 27172 1
+ 5 27180
= 27188 27189
spec 22 27168 27154
spec 27190 27056 27191
subst 27174 27176 27059 27187 27192
* 1 27161
* 5 27161
+ 27194 27195
* 5 27165
* 17 27165
+ 27197 27198
= 27199 1
+ 27169 27195
+ 27172 27198
= 27202 27188
= 27198 1
* 5 27160
+ 9131 27205
* 17 27164
+ 9133 27207
= 27208 1
+ 5 27205
+ 17 27207
= 27211 25
+ 20105 1
* 17 27213
+ 20133 70
= 27214 27215
spec 9147 20113 9148
spec 27216 274 27217
refl 27210
law 27219
subst 27212 27205 27055 27218 27220
+ 1 27207
= 27208 27222
refl 27206
law 27224
subst 27223 9131 5 9137 27225
subst 27209 27210 27056 27221 27226
spec 9143 27160 9149
subst 27204 27206 27056 27227 27228
refl 27201
law 27230
subst 27203 27195 27056 27229 27231
+ 1 27198
= 27199 27233
= 27197 1
* 1 27160
+ 52 27236
* 5 27164
+ 9131 27238
= 27239 1
+ 1 27236
+ 5 27238
= 27242 8
* 5 27213
+ 21280 59
= 27244 27245
spec 73 20113 9576
spec 27246 274 27247
refl 27241
law 27249
subst 27243 27236 27168 27248 27250
+ 1 27238
= 27239 27252
refl 27237
law 27254
subst 27253 52 1 9569 27255
subst 27240 27241 27169 27251 27256
spec 9575 27160 9577
subst 27235 27237 27169 27257 27258
refl 27196
law 27260
subst 27234 27194 27169 27259 27261
subst 27200 27201 27170 27232 27262
* 27163 1
+ 59 70
= 27264 27265
spec 80 1 4021
spec 79 5 27267
spec 27266 27161 27268
subst 27167 27196 27170 27263 27269
subst 27167 27170 27059 27193 27270
* 13 25345
* 27163 25376
= 27273 27264
= 25376 1
+ 27160 51
+ 27164 51
= 27277 1
+ 20113 5179
+ 20105 231
+ 51 27213
= 27280 27281
+ 20135 8
+ 20135 1
+ 5 27284
= 27283 27285
all 27286
spec 34 20113 4021
spec 27287 51 27288
spec 27282 274 27289
+ 20113 3209
+ 20105 3060
= 27292 27213
refl 27291
law 27294
subst 27293 3209 5179 5185 27295
+ 27164 1
+ 20105 1214
= 27297 27298
+ 20135 5
+ 27300 1
= 27301 27283
all 27302
spec 23 20113 4021
spec 27303 274 27304
spec 27299 51 27305
subst 27278 27291 27279 27296 27306
subst 27278 27279 27161 27290 27307
s 27160
= 1 27277
+ 27160 0
s 27311
+ 27164 0
s 27313
= 27314 193
add0 27160
law 27316
refl 27312
law 27318
subst 27315 27311 27160 27317 27319
addS 27160 0
law 27321
subst 27278 27312 27309 27320 27322
refl 27276
law 27324
subst 27310 27276 27309 27323 27325
= 25376 193
= 25375 1
* 7338 274
* 5179 584
= 27330 1
+ 274 20113
spec 5183 20113 5184
+ 26728 20113
+ 13038 20105
+ 1 20105
= 27335 27336
spec 56 274 4021
refl 27334
law 27339
subst 27337 26728 274 27338 27340
= 21235 21237
spec 6320 127 6321
spec 27342 274 27343
subst 27331 27334 27332 27341 27344
subst 27331 27332 27160 27333 27345
= 25375 4829
= 635 1
spec 7343 51 7344
= 1 3209
= 3209 1
= 5188 193
add0 127
law 27353
refl 4086
law 27355
subst 27352 2958 127 27354 27356
addS 127 0
law 27358
subst 27351 4086 633 27357 27359
refl 3046
law 27361
subst 27350 3046 633 27360 27362
subst 27348 3046 7338 27349 27363
refl 25344
law 27365
subst 27347 633 7338 27364 27366
subst 27328 27329 27160 27346 27367
refl 25345
law 27369
subst 27327 25344 27160 27368 27370
subst 27275 27309 27276 27326 27371
subst 27275 27276 27161 27308 27372
refl 27272
law 27374
subst 27274 25345 27161 27373 27375
= 27028 25381
spec 6304 1 6305
refl 27024
law 27379
subst 27377 8 13 27378 27380
subst 27159 27272 27162 27376 27381
subst 27159 27162 27059 27271 27382
refl 27025
law 27384
subst 27158 27024 27059 27383 27385
subst 27054 27060 27052 27157 27386
subst 27053 27025 27052 27387 27385
+ 27049 27169
+ 4926 127
+ 20133 27390
+ 17 27391
+ 27392 27172
= 27393 1
+ 9561 27048
+ 27046 27395
+ 1 27396
+ 5 27397
+ 2327 27391
+ 21280 27399
+ 5 27400
+ 17 27401
= 27402 1
+ 5 27396
+ 1 27404
+ 17 27400
+ 5 27406
= 27407 8
= 27406 1
+ 5 27395
+ 27046 27410
+ 17 27399
+ 21280 27412
= 27413 27078
+ 17 27085
+ 2327 25
= 27415 27416
+ 5 113
= 27111 27418
all 27419
spec 34 5 4021
spec 27420 9561 27421
spec 27417 27048 27422
refl 27411
law 27424
subst 27414 27410 27050 27423 27425
+ 17 27078
+ 21280 25
= 27427 27428
spec 27420 27046 27421
spec 27429 27395 27430
subst 27409 27411 27051 27426 27431
refl 27405
law 27433
subst 27408 27404 27051 27432 27434
spec 27420 1 27421
spec 32 27396 27436
subst 27403 27405 27052 27435 27437
+ 27048 27169
+ 5 27439
+ 27391 27172
+ 17 27441
= 27442 25
= 27441 1
+ 9561 27047
+ 27046 27445
+ 1 27446
+ 20114 27447
+ 2327 27390
+ 21280 27449
+ 5 27450
+ 20133 27451
= 27452 1
+ 20114 27446
+ 1 27454
+ 20133 27450
+ 5 27456
= 27457 8
= 27456 1
+ 20114 27445
+ 27046 27460
+ 20133 27449
+ 21280 27462
= 27463 27078
+ 20133 27085
+ 20133 1
+ 2327 27466
= 27465 27467
+ 20264 1
+ 5 27469
= 27099 27470
all 27471
spec 34 20114 4021
spec 27472 9561 27473
spec 27468 27047 27474
refl 27461
law 27476
subst 27464 27460 27395 27475 27477
+ 20133 27078
+ 21280 27466
= 27479 27480
spec 27472 27046 27473
spec 27481 27445 27482
subst 27459 27461 27396 27478 27483
refl 27455
law 27485
subst 27458 27454 27396 27484 27486
+ 20133 8
+ 5 27466
= 27488 27489
spec 27472 1 27473
spec 27490 27446 27491
subst 27453 27455 27397 27487 27492
+ 27047 27169
+ 20114 27494
+ 27390 27172
+ 20133 27496
= 27497 27466
= 27496 1
+ 9561 112
+ 27046 27500
+ 1 27501
+ 275 27502
+ 2327 127
+ 21280 27504
+ 5 27505
+ 4926 27506
= 27507 1
+ 275 27501
+ 1 27509
+ 4926 27505
+ 5 27511
= 27512 8
= 27511 1
+ 275 27500
+ 27046 27515
+ 4926 27504
+ 21280 27517
= 27518 27078
+ 4926 27085
+ 2327 27094
= 27520 27521
+ 12761 8
+ 5 19617
= 27523 27524
all 27525
spec 34 275 4021
spec 27526 9561 27527
spec 27522 112 27528
refl 27516
law 27530
subst 27519 27515 27445 27529 27531
+ 4926 27078
+ 21280 27094
= 27533 27534
spec 27526 27046 27527
spec 27535 27500 27536
subst 27514 27516 27446 27532 27537
refl 27510
law 27539
subst 27513 27509 27446 27538 27540
+ 4926 8
+ 5 27094
= 27542 27543
spec 27526 1 27527
spec 27544 27501 27545
subst 27508 27510 27447 27541 27546
+ 112 27169
+ 275 27548
+ 127 27172
+ 4926 27550
= 27551 27094
= 27550 1
+ 112 27168
+ 1 27554
+ 127 27171
+ 5 27556
= 27557 8
= 27556 1
+ 112 9561
+ 27046 27560
+ 127 2327
+ 21280 27562
= 27563 27078
spec 4077 9561 4078
refl 27561
law 27566
subst 27564 27560 27500 27565 27567
+ 127 27078
+ 21280 128
= 27569 27570
spec 7968 27046 7969
spec 27571 9561 27572
subst 27559 27561 27501 27568 27573
refl 27555
law 27575
subst 27558 27554 27501 27574 27576
+ 5 128
= 19644 27578
spec 7968 1 7969
spec 27579 27168 27580
subst 27553 27555 27502 27577 27581
refl 27549
law 27583
subst 27552 27548 27502 27582 27584
+ 27390 1
+ 4926 128
= 27586 27587
+ 12761 5
+ 27589 1
= 27590 27523
all 27591
spec 23 275 4021
spec 27592 112 27593
spec 27588 27169 27594
subst 27499 27549 27503 27585 27595
subst 27499 27503 27447 27547 27596
refl 27495
law 27598
subst 27498 27494 27447 27597 27599
+ 27391 1
+ 20133 27586
= 27601 27602
spec 27101 27047 27102
spec 27603 27169 27604
subst 27444 27495 27448 27600 27605
subst 27444 27448 27397 27493 27606
refl 27440
law 27608
subst 27443 27439 27397 27607 27609
+ 27392 1
+ 17 27601
= 27611 27612
spec 27113 27048 27114
spec 27613 27169 27614
subst 27394 27440 27398 27610 27615
subst 27394 27398 27052 27438 27616
+ 27049 25913
+ 27392 27038
= 27619 27611
= 27038 1
* 27161 1
* 27165 5
= 27623 1
* 27160 1
+ 55 27625
* 27164 5
+ 240 27627
= 27628 1
+ 1 27625
+ 5 27627
= 27631 8
= 27627 1
* 20113 1
+ 27634 9664
* 20105 5
+ 27636 9196
= 27637 1
+ 27046 9664
+ 21280 9196
= 27640 27078
refl 27639
law 27642
subst 27641 9664 9561 9668 27643
= 27637 21244
= 27636 1
* 127 9561
* 274 2327
= 27648 1
* 10693 274
* 275 1
* 5 9664
= 27651 27652
spec 85 127 9618
spec 27653 274 27654
* 9116 274
* 4818 584
= 27657 4829
= 9664 9561
spec 66 127 4021
spec 27659 1 27660
refl 27656
law 27662
subst 27658 9116 10693 27661 27663
= 1 27657
spec 20974 1 20975
spec 20589 274 27666
subst 27665 27656 27647 27667 27663
subst 27649 27656 27650 27664 27668
subst 27649 27650 27046 27655 27669
* 127 9664
* 274 9196
= 27672 9664
refl 27671
law 27674
subst 27673 9664 9561 9668 27675
spec 21446 1 21447
subst 27646 27671 27647 27676 27677
subst 27646 27647 27046 27670 27678
refl 27635
law 27680
subst 27645 27634 27046 27679 27681
subst 27638 27639 27168 27644 27682
* 27164 1
+ 21444 4828
= 27684 27685
* 27300 1
+ 21470 59
= 27687 27688
all 27689
spec 80 20113 4021
spec 27690 274 27691
spec 27686 1 27692
subst 27633 27635 27168 27683 27693
refl 27630
law 27695
subst 27632 27625 27168 27694 27696
+ 1 27627
= 27628 27698
refl 27626
law 27700
subst 27699 55 1 21246 27701
subst 27629 27630 27169 27697 27702
* 27165 1
+ 55 27684
= 27704 27705
spec 6320 27160 6321
spec 27706 1 27707
subst 27624 27626 27169 27703 27708
= 27038 64
subst 27710 25345 27161 27373 27041
subst 27621 27622 27169 27709 27711
refl 27618
law 27713
subst 27620 25913 27169 27712 27714
+ 1 27038
= 27044 27716
= 27035 1
= 27035 4076
= 27034 1
= 27034 70
refl 27031
law 27722
subst 27721 25345 27161 27373 27723
subst 27720 27195 27056 27229 27724
refl 27032
law 27726
subst 27719 27031 27056 27725 27727
subst 27718 27081 27049 27117 27728
+ 27032 25913
refl 27730
law 27731
subst 27717 27032 27049 27729 27732
subst 27045 27618 27389 27715 27733
subst 27045 27389 27052 27617 27734
subst 27045 27052 27025 27388 27735
subst 27037 25913 17 27043 27736
subst 27030 27032 584 27033 27737
mp 27026 27027 27738
intro 27739
mp 27023 4021 27740
intro 27741
gen 27742
mp 27018 4021 27743
intro 27744
dne 27745
mp 27015 4021 27746
intro 27747
gen 27748
mp 537 27011 27749
intro 27750
dne 27751
mp 551 27005 27752
intro 27753
intro 27754
intro 27755
gen 27756
gen 27757
gen 27758
gen 27759
gen 27760
mp 561 26998 27761
intro 27762
+ 13918 17
* 738 27764
+ 112 27765
= 27766 1
* 1 9062
* 112 112
* 17 27769
* 1 27770
+ 17 9062
+ 5 27772
+ 27771 27773
+ 27768 27774
+ 20102 27775
+ 64 27776
* 5 27764
+ 27778 112
* 27779 633
+ 27780 17
= 1 27781
= 27781 1
+ 27771 27772
+ 27768 27784
+ 20102 27785
+ 64 27786
+ 27787 5
* 5 11202
* 127 127
* 112 27790
* 5 27791
+ 112 11202
+ 27792 27793
+ 27789 27794
+ 20142 27795
+ 6309 27796
+ 27797 17
= 27798 1
+ 27786 5
+ 64 27800
+ 27796 17
+ 6309 27802
= 27803 20837
= 27802 1
+ 27785 5
+ 20102 27806
+ 27795 17
+ 20142 27808
= 27809 20171
= 27808 1
+ 27784 5
+ 27768 27812
+ 27794 17
+ 27789 27814
+ 27789 1
= 27815 27816
= 27814 1
+ 27772 5
+ 27771 27819
+ 27793 17
+ 27792 27821
+ 27792 1
= 27822 27823
= 27821 1
+ 5 9062
+ 17 27826
+ 112 25
+ 17 113
= 27828 27829
all 27579
spec 34 17 4021
spec 27831 5 27832
spec 27830 9062 27833
+ 17 20821
+ 11202 17
+ 112 27836
= 27837 113
+ 11202 1
+ 1 11202
= 27839 27840
spec 15 9062 4021
spec 27841 5 27842
refl 27835
law 27844
subst 27838 20821 27826 27843 27845
+ 27793 1
+ 112 27839
= 27847 27848
spec 19646 9062 19647
spec 27849 5 27850
subst 27825 27835 27827 27846 27851
subst 27825 27827 27773 27834 27852
refl 27820
law 27854
subst 27824 27819 27773 27853 27855
+ 27794 1
+ 27792 27847
= 27857 27858
* 274 274
* 127 27860
* 17 27861
+ 27862 5
+ 27863 1
+ 27862 8
= 27864 27865
all 27866
spec 23 27771 4021
spec 27867 27772 27868
spec 27859 5 27869
subst 27818 27820 27774 27856 27870
refl 27813
law 27872
subst 27817 27812 27774 27871 27873
+ 27795 1
+ 27789 27857
= 27875 27876
* 17 20113
+ 27878 5
+ 27879 1
+ 27878 8
= 27880 27881
all 27882
spec 23 27768 4021
spec 27883 27784 27884
spec 27877 5 27885
subst 27811 27813 27775 27874 27886
refl 27807
law 27888
subst 27810 27806 27775 27887 27889
+ 27796 1
+ 20142 27875
= 27891 27892
spec 20544 27785 20545
spec 27893 5 27894
subst 27805 27807 27776 27890 27895
refl 27801
law 27897
subst 27804 27800 27776 27896 27898
+ 27797 1
+ 6309 27891
= 27900 27901
spec 21696 27786 21697
spec 27902 5 27903
subst 27799 27801 27777 27899 27904
= 27781 42
= 27780 1
+ 27768 17
+ 64 27908
* 27909 4074
+ 27789 112
+ 6309 27911
* 27912 7338
= 27913 1
+ 64 20102
+ 27915 27785
+ 6309 20142
+ 27917 1
+ 6309 20171
= 27918 27919
spec 21696 20102 21697
spec 27920 27785 27921
* 64 4074
* 27908 4074
+ 27923 27924
* 6309 7338
* 27911 7338
+ 27926 27927
= 27928 1
+ 27915 27924
+ 27917 27927
= 27931 27918
= 27927 1
+ 27768 27771
+ 27934 27772
+ 27789 27792
+ 27936 1
+ 27789 27823
= 27937 27938
spec 27883 27771 27884
spec 27939 27772 27940
* 27768 4074
* 17 4074
+ 27942 27943
* 27789 7338
* 112 7338
+ 27945 27946
= 27947 1
+ 27934 27943
+ 27936 27946
= 27950 27937
= 27946 1
+ 9133 9062
* 112 51
+ 27954 11202
= 27955 27840
spec 53 17 4021
refl 27953
law 27958
subst 27956 9133 17 27957 27959
* 112 231
+ 27954 328
= 27961 27962
spec 9119 51 9120
spec 27963 112 27964
subst 27952 27953 27772 27960 27965
refl 27949
law 27967
subst 27951 27943 27772 27966 27968
+ 1 27946
= 27947 27970
= 27945 1
* 27768 51
* 27768 112
+ 27973 27974
* 27789 51
* 27789 127
+ 27976 27977
= 27978 1
+ 27768 27974
+ 27789 27977
= 27981 27816
= 27977 1
* 9062 112
* 1 27984
* 11202 127
* 5 27986
= 27987 59
* 112 9116
= 11205 27989
spec 9096 112 9097
spec 27990 112 27991
refl 27985
law 27993
subst 27988 27984 27770 27992 27994
* 27789 1
* 5 11205
= 27996 27997
spec 85 9062 9618
spec 27998 112 27999
subst 27983 27985 27771 27995 28000
refl 27980
law 28002
subst 27982 27974 27771 28001 28003
+ 1 27977
= 27978 28005
spec 53 27768 4021
refl 27975
law 28008
subst 28006 27973 27768 28007 28009
subst 27979 27980 27934 28004 28010
* 27789 231
+ 27976 27996
= 28012 28013
* 27878 8
* 27878 5
* 27878 1
+ 28016 28017
= 28015 28018
all 28019
spec 74 27768 4021
spec 28020 51 28021
spec 28014 112 28022
subst 27972 27975 27934 28011 28023
refl 27944
law 28025
subst 27971 27942 27934 28024 28026
subst 27948 27949 27935 27969 28027
* 27911 1
+ 27996 328
= 28029 28030
* 27879 1
+ 28017 59
= 28032 28033
all 28034
spec 80 27768 4021
spec 28035 17 28036
spec 28031 4074 28037
subst 27933 27944 27935 28028 28038
subst 27933 27935 27785 27941 28039
refl 27930
law 28041
subst 27932 27924 27785 28040 28042
+ 1 27927
= 27928 28044
= 27926 1
* 64 51
+ 28047 20768
* 6309 51
+ 28049 20771
= 28050 1
+ 64 20768
+ 6309 20771
= 28053 20837
refl 28052
law 28055
subst 28054 20768 20102 20813 28056
+ 1 20771
= 28050 28058
spec 53 64 4021
refl 28048
law 28061
subst 28059 28047 64 28060 28062
subst 28051 28052 27915 28057 28063
* 6309 231
+ 28049 20809
= 28065 28066
spec 21660 51 21661
spec 28067 112 28068
subst 28046 28048 27915 28064 28069
refl 27925
law 28071
subst 28045 27923 27915 28070 28072
subst 27929 27930 27916 28043 28073
* 27912 1
+ 20809 28029
= 28075 28076
spec 20825 27908 20826
spec 28077 4074 28078
subst 27914 27925 27916 28074 28079
subst 27914 27916 27787 27922 28080
* 27909 373
* 27912 633
= 28083 28075
refl 28082
law 28085
subst 28084 373 4074 4097 28086
= 27780 10506
= 27779 1
+ 64 27768
+ 28090 17
+ 6309 27789
+ 28092 1
+ 6309 27816
= 28093 28094
spec 21696 27768 21697
spec 28095 17 28096
= 27779 7975
= 27778 1
* 1 27826
* 5 25
+ 6309 59
= 28101 28102
spec 73 5 9576
spec 28103 9062 28104
= 27778 59
= 27764 1
= 27764 42
spec 10694 17 10695
refl 517
law 28110
subst 28108 421 9062 28109 28111
subst 28107 20821 27826 27843 28112
refl 520
law 28114
subst 28106 517 27826 28113 28115
subst 28099 28100 28090 28105 28116
refl 521
law 28118
subst 28098 520 28090 28117 28119
subst 28089 28091 27909 28097 28120
refl 522
law 28122
subst 28088 521 27909 28121 28123
subst 27907 28082 27910 28087 28124
subst 27907 27910 27787 28081 28125
refl 523
law 28127
subst 27906 522 27787 28126 28128
subst 27783 27788 27777 27905 28129
subst 27782 523 27777 28130 28128
+ 27771 27826
+ 27768 28132
+ 20102 28133
+ 64 28134
+ 17 28135
+ 17 11202
+ 27792 28137
+ 27789 28138
+ 20142 28139
+ 6309 28140
+ 112 28141
= 28142 1
+ 17 28134
+ 64 28144
+ 112 28140
+ 6309 28146
= 28147 20837
= 28146 1
+ 17 28133
+ 20102 28150
+ 112 28139
+ 20142 28152
= 28153 20171
= 28152 1
+ 17 28132
+ 27768 28156
+ 112 28138
+ 27789 28158
= 28159 27816
= 28158 1
+ 27771 27827
+ 112 28137
+ 27792 28163
= 28164 27823
refl 28162
law 28166
subst 28165 27827 27773 27834 28167
+ 112 27823
+ 27792 113
= 28169 28170
spec 27831 27771 27832
spec 28171 27826 28172
subst 28161 28162 27774 28168 28173
refl 28157
law 28175
subst 28160 28156 27774 28174 28176
+ 112 27816
+ 27789 113
= 28178 28179
spec 27831 27768 27832
spec 28180 28132 28181
subst 28155 28157 27775 28177 28182
refl 28151
law 28184
subst 28154 28150 27775 28183 28185
+ 112 20171
+ 20142 113
= 28187 28188
spec 27831 20102 27832
spec 28189 28133 28190
subst 28149 28151 27776 28186 28191
refl 28145
law 28193
subst 28148 28144 27776 28192 28194
+ 112 20837
+ 6309 113
= 28196 28197
spec 27831 64 27832
spec 28198 28134 28199
subst 28143 28145 27777 28195 28200
= 27766 113
= 27765 1
+ 1 2401
+ 51 28204
* 28205 27826
+ 5 20111
+ 51 28207
* 28208 28137
= 28209 1
+ 20102 27934
+ 64 28211
+ 27826 28212
+ 20142 27936
+ 6309 28214
+ 28137 28215
= 28216 1
+ 27771 9062
+ 27768 28218
+ 20102 28219
+ 64 28220
+ 5 28221
+ 27792 11202
+ 27789 28223
+ 20142 28224
+ 6309 28225
+ 17 28226
= 28227 1
+ 5 28220
+ 64 28229
+ 17 28225
+ 6309 28231
= 28232 20837
= 28231 1
+ 5 28219
+ 20102 28235
+ 17 28224
+ 20142 28237
= 28238 20171
= 28237 1
+ 5 28218
+ 27768 28241
+ 17 28223
+ 27789 28243
= 28244 27816
+ 17 27823
+ 27792 25
= 28246 28247
spec 27420 27771 27421
spec 28248 9062 28249
refl 28242
law 28251
subst 28245 28241 28132 28250 28252
+ 17 27816
+ 27789 25
= 28254 28255
spec 27420 27768 27421
spec 28256 28218 28257
subst 28240 28242 28133 28253 28258
refl 28236
law 28260
subst 28239 28235 28133 28259 28261
+ 17 20171
+ 20142 25
= 28263 28264
spec 27420 20102 27421
spec 28265 28219 28266
subst 28234 28236 28134 28262 28267
refl 28230
law 28269
subst 28233 28229 28134 28268 28270
+ 17 20837
+ 6309 25
= 28272 28273
spec 27420 64 27421
spec 28274 28220 28275
subst 28228 28230 28135 28271 28276
+ 9062 28212
+ 5 28278
+ 11202 28215
+ 17 28280
= 28281 25
= 28280 1
+ 9062 28211
+ 64 28284
+ 11202 28214
+ 6309 28286
= 28287 20837
= 28286 1
+ 9062 27934
+ 20102 28290
+ 11202 27936
+ 20142 28292
= 28293 20171
= 28292 1
+ 9062 27771
+ 27768 28296
+ 11202 27792
+ 27789 28298
= 28299 27816
spec 27841 27771 27842
refl 28297
law 28302
subst 28300 28296 28218 28301 28303
+ 11202 27816
+ 27789 27839
= 28305 28306
+ 20113 8
+ 20113 1
+ 5 28309
= 28308 28310
all 28311
spec 34 9062 4021
spec 28312 27768 28313
spec 28307 27771 28314
subst 28295 28297 28219 28304 28315
refl 28291
law 28317
subst 28294 28290 28219 28316 28318
+ 11202 20171
+ 20142 27839
= 28320 28321
spec 28312 20102 28313
spec 28322 27934 28323
subst 28289 28291 28220 28319 28324
refl 28285
law 28326
subst 28288 28284 28220 28325 28327
+ 11202 20837
+ 6309 27839
= 28329 28330
spec 28312 64 28313
spec 28331 28211 28332
subst 28283 28285 28221 28328 28333
refl 28279
law 28335
subst 28282 28278 28221 28334 28336
+ 28137 1
+ 17 27839
= 28338 28339
spec 27113 9062 27114
spec 28340 28212 28341
subst 28217 28279 28222 28337 28342
subst 28217 28222 28135 28277 28343
* 51 27826
* 28204 27826
+ 28345 28346
* 51 28137
* 28207 28137
+ 28348 28349
= 28350 1
+ 27826 28346
+ 28137 28349
= 28353 28338
= 28349 1
+ 20102 27771
+ 28090 28356
+ 20142 27792
+ 28092 28358
= 28359 1
+ 27768 28356
+ 64 28361
+ 27789 28358
+ 6309 28363
= 28364 20837
+ 27789 20171
+ 20142 27816
= 28366 28367
+ 27878 1
+ 5 28369
= 27881 28370
all 28371
spec 34 27768 4021
spec 28372 20102 28373
spec 28368 27771 28374
refl 28362
law 28376
subst 28365 28361 28211 28375 28377
spec 28095 28356 28096
subst 28360 28362 28212 28378 28379
* 2401 27826
+ 28100 28381
* 5 28137
* 20111 28137
+ 28383 28384
= 28385 1
+ 28090 28381
+ 28092 28384
= 28388 28093
= 28384 1
* 2401 5
* 2401 9062
+ 28391 28392
* 20111 17
* 20111 11202
+ 28394 28395
= 28396 1
+ 20102 28392
+ 20142 28395
= 28399 20171
= 28395 1
* 112 9062
* 1 28402
* 127 11202
* 5 28404
= 28405 59
= 28404 1
* 421 112
* 13918 127
= 28409 10693
refl 28408
law 28411
subst 28410 421 9062 28109 28412
= 1 28409
* 13918 1
* 127 328
= 28415 28416
spec 20590 17 20591
spec 28417 112 28418
subst 28414 28408 28402 28419 28412
subst 28407 28408 27984 28413 28420
subst 28407 27984 27770 27992 28421
refl 28403
law 28423
subst 28406 28402 27770 28422 28424
* 20111 1
* 5 9116
= 28426 28427
spec 85 112 9618
spec 28428 9062 28429
subst 28401 28403 27771 28425 28430
refl 28398
law 28432
subst 28400 28392 27771 28431 28433
+ 1 28395
= 28396 28435
= 28394 1
* 1 148
* 5 146
= 28439 59
refl 28438
law 28441
subst 28440 148 2464 10696 28442
spec 28428 5 28429
subst 28437 28438 20102 28443 28444
refl 28393
law 28446
subst 28436 28391 20102 28445 28447
subst 28397 28398 28356 28434 28448
* 20111 25
+ 28394 28426
= 28450 28451
* 9597 8
* 9597 5
+ 28454 9655
= 28453 28455
all 28456
spec 74 2401 4021
spec 28457 5 28458
spec 28452 9062 28459
subst 28390 28393 28356 28449 28460
refl 28387
law 28462
subst 28389 28381 28356 28461 28463
+ 1 28384
= 28385 28465
refl 28382
law 28467
subst 28466 28100 28090 28105 28468
subst 28386 28387 28357 28464 28469
* 28207 1
+ 59 28426
= 28471 28472
spec 79 2401 27267
spec 28473 27826 28474
subst 28355 28382 28357 28470 28475
subst 28355 28357 28212 28380 28476
refl 28352
law 28478
subst 28354 28346 28212 28477 28479
+ 1 28349
= 28350 28481
= 28348 1
+ 240 9172
* 51 11202
+ 6308 28485
= 28486 1
+ 5 9172
+ 17 28485
= 28489 25
spec 56 9062 4021
refl 28488
law 28492
subst 28490 9172 9062 28491 28493
+ 1 28485
= 28486 28495
refl 28484
law 28497
subst 28496 240 5 6313 28498
subst 28487 28488 27826 28494 28499
* 51 25
+ 6308 55
= 28501 28502
spec 20747 5 20748
spec 28503 9062 28504
subst 28483 28484 27826 28500 28505
refl 28347
law 28507
subst 28482 28345 27826 28506 28508
subst 28351 28352 28213 28480 28509
* 28208 1
+ 55 28471
= 28511 28512
spec 6320 28204 6321
spec 28513 27826 28514
subst 28210 28347 28213 28510 28515
subst 28210 28213 28135 28344 28516
* 28205 517
* 28208 27764
= 28519 28511
refl 28518
law 28521
subst 28520 517 27826 28113 28522
* 1 27764
= 27765 28524
= 738 1
+ 28204 51
+ 28207 51
= 28528 1
+ 51 2401
+ 1 28530
+ 5 231
= 28532 12155
spec 34 1 4021
spec 33 51 28534
spec 28533 2401 28535
+ 2401 51
+ 1 28537
+ 20111 51
+ 5 28539
= 28540 8
+ 20111 1
+ 1 20111
= 28542 28543
spec 15 2401 4021
spec 28544 51 28545
refl 28538
law 28547
subst 28541 28537 28530 28546 28548
+ 28207 1
+ 5 28542
= 28550 28551
spec 22 2401 27154
spec 28552 51 28553
subst 28529 28538 28531 28549 28554
subst 28529 28531 28205 28536 28555
s 28204
= 1 28528
+ 28204 0
s 28559
+ 28207 0
s 28561
= 28562 193
add0 28204
law 28564
refl 28560
law 28566
subst 28563 28559 28204 28565 28567
addS 28204 0
law 28569
subst 28529 28560 28557 28568 28570
refl 28527
law 28572
subst 28558 28527 28557 28571 28573
= 738 193
= 640 1
* 4074 1
* 7338 5
= 28578 1
+ 55 328
+ 240 9092
= 28581 1
+ 1 328
+ 5 9092
= 28584 8
spec 10694 1 10695
refl 28583
law 28587
subst 28585 328 2401 28586 28588
+ 1 9092
= 28581 28590
refl 28580
law 28592
subst 28591 55 1 21246 28593
subst 28582 28583 28204 28589 28594
spec 10708 1 10709
subst 28579 28580 28204 28595 28596
= 640 64
refl 378
law 28599
subst 28598 373 4074 4097 28600
subst 28576 28577 28204 28597 28601
refl 516
law 28603
subst 28575 378 28204 28602 28604
subst 28526 28557 28527 28574 28605
subst 28526 28527 28205 28556 28606
refl 518
law 28608
subst 28525 516 28205 28607 28609
subst 28203 28518 28206 28523 28610
subst 28203 28206 28135 28517 28611
refl 519
law 28613
subst 28202 518 28135 28612 28614
subst 27767 28136 27777 28201 28615
subst 27767 27777 523 28131 28616
gen 28617
gen 28618
gen 28619
gen 28620
mp 528 27763 28621
intro 28622
imp 495 26615
all 28624
imp 28625 89
all 28626
imp 28627 89
imp 204 28628
all 28629
spec 28629 1 4021
spec 92 1 4021
mp 92 28631 28632
intro 28633
imp 377 26615
all 28635
imp 28636 89
all 28637
imp 28638 89
imp 451 28639
imp 28629 28640
all 28641
imp 1340 506
all 28643
imp 28644 89
all 28645
imp 28646 89
imp 97 28647
ind 28629
* 6 112
s 28650
* 28651 1
* 260 0
s 28653
= 28652 28654
imp 28655 89
all 28656
imp 28657 89
imp 1340 28658
all 28659
spec 28645 0 4021
spec 181 1 4021
imp 97 186
imp 258 28663
all 23013
spec 125 193 4021
spec 28665 0 28666
spec 28664 1 28667
mp 1340 28668 4021
mp 97 28669 16721
mp 180 28662 28670
intro 28671
dne 28672
intro 28673
gen 28674
mp 28660 28661 28675
intro 28676
intro 28677
mp 28648 28649 28678
spec 25872 5 25873
mp 102 28680 25875
mp 451 28681 4021
mp 204 4021 28682
* 25376 17
s 28684
= 26625 28685
imp 28686 89
all 28687
imp 28688 89
imp 4168 28689
all 28690
imp 28691 89
all 28692
imp 28693 89
* 456 5
= 28695 26798
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
all 28700
* 586 5
= 28702 26809
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
all 28707
imp 28708 89
imp 2654 28709
imp 17939 28710
imp 25374 28711
imp 4270 28712
imp 24970 25420
imp 235 28714
all 28715
* 757 5
s 26834
= 28717 28718
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
all 28723
imp 28724 89
imp 451 28725
imp 8363 28726
imp 28716 28727
imp 4274 28728
all 28729
= 59 762
imp 28731 89
all 28732
imp 28733 89
imp 436 28734
imp 235 28735
all 28736
* 790 5
* 24704 1
s 28739
= 28738 28740
imp 28741 89
all 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 451 28747
imp 447 28748
imp 28737 28749
imp 4447 28750
all 28751
all 28752
spec 472 112 4021
spec 28753 17 28754
spec 28730 17 28755
spec 28713 5 28756
mp 432 28757 4021
mp 443 28758 4021
spec 92 17 4021
mp 17883 28759 28760
mp 812 28761 4021
* 26938 17
s 28763
= 26966 28764
imp 28765 89
all 28766
imp 28767 89
imp 4371 28768
all 28769
imp 28770 89
all 28771
imp 28772 89
* 25625 1
* 25656 17
s 28775
= 28774 28776
imp 28777 89
all 28778
imp 28779 89
imp 3480 28780
all 28781
imp 28782 89
all 28783
imp 28784 89
* 127 28764
+ 28786 17
* 26938 28787
s 28788
= 26966 28789
imp 28790 89
all 28791
imp 28792 89
imp 4371 28793
all 28794
* 17 26798
+ 28796 1
spec 28783 28797 4021
* 790 1
= 28799 5
imp 28800 89
all 28801
imp 28802 89
s 27038
* 26674 28804
* 112 28804
+ 28806 5
* 25376 28807
s 28808
= 1 28789
* 26938 1
s 28811
* 127 28812
+ 28813 1
* 26938 28814
s 28815
* 26940 28812
= 28816 28817
* 25656 1
s 28819
* 5 28820
+ 28821 1
* 25656 28822
s 28823
* 25656 5
s 28825
* 28826 28820
= 28824 28827
all 28828
spec 483 25376 4021
spec 28829 112 28830
spec 28818 5 28831
refl 28809
law 28833
subst 28810 28809 28805 28832 28834
imp 8609 89
* 26940 28764
= 26966 28837
imp 28838 89
all 28839
imp 28840 89
* 25656 274
s 28842
= 28799 28843
imp 28844 89
all 28845
imp 28846 89
* 28843 5
= 28799 28848
imp 28849 89
all 28850
imp 28851 89
imp 28847 28852
= 26890 17
imp 28854 89
all 28855
imp 28856 89
= 26890 69
imp 28858 89
all 28859
imp 28860 89
imp 28857 28861
all 28862
* 193 584
s 28864
spec 339 28865 4021
spec 28863 26674 28866
spec 28853 28804 28867
= 28774 28843
imp 28869 89
all 28870
imp 28871 89
imp 2852 28872
spec 28873 1 4021
spec 209 127 26571
spec 342 1 4021
spec 341 127 28876
mp 4371 28877 4021
mp 8316 28875 28878
mp 28836 28879 4021
mp 2246 28874 28880
mp 26970 28868 28881
mp 28841 4021 28882
intro 28883
* 25656 112
s 28885
* 28843 28886
= 28774 28887
imp 28888 89
all 28889
imp 28890 89
subst 6069 1 127 4021 6106
* 861 762
s 28893
* 28894 1
= 28895 5
imp 28896 89
all 28897
imp 28898 89
* 28804 26674
= 1 28837
* 26940 1
* 1 26940
= 28902 28903
spec 66 26674 4021
spec 28904 28804 28905
refl 28805
law 28907
subst 28901 28805 28900 28906 28908
* 24674 1
= 28910 28764
imp 28911 89
all 28912
imp 28913 89
= 28895 28886
imp 28915 89
all 28916
imp 28917 89
* 28886 5
= 28895 28919
imp 28920 89
all 28921
imp 28922 89
imp 28918 28923
* 1048 795
s 28925
* 28926 1
= 28927 17
imp 28928 89
all 28929
imp 28930 89
= 28927 69
imp 28932 89
all 28933
imp 28934 89
imp 28931 28935
all 28936
spec 339 24645 4021
spec 28937 28804 28938
spec 28924 26674 28939
* 24645 17
= 28941 28804
spec 28912 17 4021
mp 28942 28943 4021
intro 28944
mp 28914 28940 28945
subst 28899 28900 28805 28909 28946
subst 28891 127 1 28892 28947
mp 28841 4021 28948
intro 28949
mp 28836 28884 28950
intro 28951
dne 28952
subst 28803 28805 28809 28835 28953
intro 28954
gen 28955
mp 28795 28798 28956
intro 28957
mp 28785 4021 28958
intro 28959
gen 28960
mp 28698 4021 28961
intro 28962
dne 28963
mp 28773 4021 28964
intro 28965
gen 28966
mp 28701 28762 28967
intro 28968
dne 28969
mp 28694 4021 28970
intro 28971
gen 28972
mp 28627 28683 28973
intro 28974
dne 28975
intro 28976
intro 28977
gen 28978
mp 28642 28679 28979
mp 28630 28634 28980
intro 28981
intro 28982
gen 28983
gen 28984
mp 515 28623 28985
intro 28986
* 17 15154
+ 28988 5
* 112 28989
s 28990
= 28991 1
* 17 17
* 5 28993
* 1 28994
+ 6286 6309
+ 28995 28996
+ 51 28997
s 421
* 28999 15154
= 1 29000
= 29000 1
+ 51 6309
+ 51 6286
* 29003 29004
+ 51 9062
* 29006 15188
= 29007 1
+ 28995 6309
+ 29004 29009
* 5 27770
+ 29011 9062
+ 15188 29012
= 29013 1
+ 6286 29009
+ 51 29015
+ 2464 29012
+ 51 29017
= 29018 231
+ 29011 1
+ 2464 29020
+ 29011 9611
= 29021 29022
+ 15192 8
+ 5 15193
= 29024 29025
all 29026
spec 34 6286 4021
spec 29027 28995 29028
spec 29023 6309 29029
refl 29016
law 29031
subst 29019 29015 28997 29030 29032
+ 15188 1
+ 51 9611
= 29034 29035
spec 12157 6286 12158
spec 29036 29009 29037
subst 29014 29016 28998 29033 29038
* 51 29004
* 6309 29004
+ 29040 29041
* 51 15188
* 9062 15188
+ 29043 29044
= 29045 1
+ 29004 29041
+ 15188 29044
= 29048 29034
= 29044 1
+ 6309 28995
+ 1 9062
= 9064 29052
spec 15 6309 4021
spec 29053 28995 29054
* 6309 6286
+ 28049 29056
* 9062 51
* 9062 2464
+ 29058 29059
= 29060 1
+ 6309 29056
+ 9062 29059
= 29063 9064
= 29059 1
* 1 28993
* 5 29066
* 5 27769
* 17 29068
= 29069 1
* 64 28993
spec 20811 28993 20812
* 59 28993
* 69 27769
* 1 27769
= 29074 29075
refl 29073
law 29077
subst 29076 59 64 20847 29078
= 1 29074
spec 84 28993 20852
subst 29080 29073 29067 29081 29078
subst 29070 29073 29071 29079 29082
subst 29070 29071 28995 29072 29083
* 17 6286
* 5 29085
* 112 2464
* 17 29087
= 29088 70
= 29087 1
* 6286 17
spec 9617 17 9619
* 70 17
* 148 112
= 29094 2401
refl 29093
law 29096
subst 29095 70 6286 9624 29097
= 1 29094
spec 9073 17 9629
subst 29099 29093 29085 29100 29097
subst 29090 29093 29091 29098 29101
subst 29090 29091 29066 29092 29102
refl 29086
law 29104
subst 29089 29085 29066 29103 29105
spec 9070 6286 9076
subst 29065 29086 29067 29106 29107
subst 29065 29067 28995 29084 29108
refl 29062
law 29110
subst 29064 29056 28995 29109 29111
+ 1 29059
= 29060 29113
spec 53 6309 4021
refl 29057
law 29116
subst 29114 28049 6309 29115 29117
subst 29061 29062 29051 29112 29118
* 9062 231
+ 29058 9068
= 29120 29121
* 11202 8
* 11202 5
+ 29124 11205
= 29123 29125
all 29126
spec 74 6309 4021
spec 29127 51 29128
spec 29122 6286 29129
subst 29050 29057 29051 29119 29130
subst 29050 29051 29009 29055 29131
refl 29047
law 29133
subst 29049 29041 29009 29132 29134
+ 1 29044
= 29045 29136
= 29043 1
* 51 6286
+ 14498 29139
* 51 2464
+ 14498 29141
= 29142 1
+ 51 29139
+ 51 29141
= 29145 231
spec 56 6286 4021
refl 29144
law 29148
subst 29146 29139 6286 29147 29149
+ 1 29141
= 29142 29151
refl 29140
law 29153
subst 29152 14498 51 14499 29154
subst 29143 29144 29004 29150 29155
* 51 231
+ 14498 55
= 29157 29158
spec 20747 51 20748
spec 29159 6286 29160
subst 29138 29140 29004 29156 29161
refl 29042
law 29163
subst 29137 29040 29004 29162 29164
subst 29046 29047 29010 29135 29165
* 29006 1
+ 55 9068
= 29167 29168
spec 6320 6309 6321
spec 29169 29004 29170
subst 29008 29042 29010 29166 29171
subst 29008 29010 28998 29039 29172
* 29003 474
* 29006 15154
= 29175 29167
= 15154 1
+ 6286 51
= 9611 10361
spec 15 6286 4021
spec 29179 51 29180
s 6286
= 1 15191
= 15191 1
+ 6286 0
s 29185
= 15209 193
add0 6286
law 29188
refl 29186
law 29190
subst 29187 29185 6286 29189 29191
addS 6286 0
law 29193
subst 29184 29186 29182 29192 29194
refl 29178
law 29196
subst 29183 29178 29182 29195 29197
= 15154 193
refl 474
law 29200
subst 29199 70 6286 9624 29201
subst 29177 29182 29178 29198 29202
subst 29177 29178 29004 29181 29203
refl 29174
law 29205
subst 29176 474 29004 29204 29206
* 1 15154
= 29000 29208
= 28999 1
+ 6309 51
spec 29053 51 29054
s 6309
+ 9062 51
= 1 29214
= 29214 1
+ 6309 0
s 29217
+ 9062 0
s 29219
= 29220 193
add0 6309
law 29222
refl 29218
law 29224
subst 29221 29217 6309 29223 29225
addS 6309 0
law 29227
subst 29216 29218 29213 29226 29228
refl 29211
law 29230
subst 29215 29211 29213 29229 29231
= 28999 193
refl 479
law 29234
subst 29233 69 6309 9084 29235
subst 29210 29213 29211 29232 29236
subst 29210 29211 29003 29212 29237
refl 480
law 29239
subst 29209 479 29003 29238 29240
subst 29002 29174 29005 29207 29241
subst 29002 29005 28998 29173 29242
subst 29001 480 28998 29243 29240
+ 28997 51
+ 2464 9062
+ 29011 29246
+ 29247 51
= 29248 1
+ 51 28996
+ 28995 29250
+ 29011 231
+ 51 29020
= 29252 29253
* 17 27791
+ 29255 8
+ 29255 1
+ 5 29257
= 29256 29258
all 29259
spec 34 28995 4021
spec 29260 51 29261
spec 29254 28996 29262
+ 28996 51
+ 28995 29264
+ 29246 51
+ 29011 29266
= 29267 29020
= 29266 1
+ 6286 29003
+ 2464 231
= 29271 29035
spec 29027 51 29028
spec 29272 6309 29273
+ 6286 29211
+ 2464 29214
= 29276 9611
refl 29275
law 29278
subst 29277 29211 29003 29212 29279
+ 29246 1
+ 2464 9064
= 29281 29282
+ 15192 5
+ 29284 1
= 29285 29024
all 29286
spec 23 6286 4021
spec 29287 6309 29288
spec 29283 51 29289
subst 29269 29275 29270 29280 29290
subst 29269 29270 29250 29274 29291
refl 29265
law 29293
subst 29268 29264 29250 29292 29294
+ 29247 1
+ 29011 29281
= 29296 29297
+ 29255 5
+ 29299 1
= 29300 29256
all 29301
spec 23 28995 4021
spec 29302 28996 29303
spec 29298 51 29304
subst 29249 29265 29251 29295 29305
subst 29249 29251 28998 29263 29306
s 28997
= 1 29248
+ 28997 0
s 29310
+ 29247 0
s 29312
= 29313 193
add0 28997
law 29315
refl 29311
law 29317
subst 29314 29310 28997 29316 29318
addS 28997 0
law 29320
subst 29249 29311 29308 29319 29321
refl 29245
law 29323
subst 29309 29245 29308 29322 29324
= 28991 193
= 28990 1
* 1 6309
+ 29328 5
+ 1 29329
* 17 29330
* 5 9062
+ 29332 17
+ 5 29333
* 112 29334
= 29335 1
* 17 29329
+ 70 29337
* 112 29333
+ 148 29339
= 29340 1
+ 6286 29337
+ 2464 29339
= 29343 9611
= 29339 1
* 17 29328
+ 29346 69
* 112 29332
+ 29348 421
= 29349 1
+ 28995 69
+ 29011 421
= 29352 29020
refl 29351
law 29354
subst 29353 69 6309 9084 29355
+ 1 421
= 29349 29357
= 29348 1
* 17 6309
* 1 29360
* 5 28402
= 29362 59
= 28402 1
* 6309 17
spec 9070 17 9076
* 69 17
= 28408 2401
refl 29367
law 29369
subst 29368 69 6309 9084 29370
= 1 28408
spec 9091 17 9098
subst 29372 29367 29360 29373 29370
subst 29364 29367 29365 29371 29374
subst 29364 29365 28994 29366 29375
refl 29361
law 29377
subst 29363 29360 28994 29376 29378
* 6286 6309
spec 9617 6309 9619
* 70 6309
* 148 9062
= 29383 27768
refl 29382
law 29385
subst 29384 70 6286 9624 29386
= 1 29383
spec 9073 6309 9629
subst 29388 29382 29346 29389 29386
subst 29359 29382 29380 29387 29390
subst 29359 29380 29361 29381 29391
subst 29359 29361 28995 29379 29392
refl 29347
law 29394
subst 29358 29346 28995 29393 29395
subst 29350 29351 29009 29356 29396
+ 29332 1
* 112 29398
+ 29348 328
= 29399 29400
spec 9119 29328 9120
spec 29401 5 29402
subst 29345 29347 29009 29397 29403
refl 29342
law 29405
subst 29344 29337 29009 29404 29406
+ 1 29339
= 29340 29408
refl 29338
law 29410
subst 29409 70 6286 9624 29411
subst 29341 29342 29015 29407 29412
spec 9146 29329 9643
subst 29336 29338 29015 29413 29414
subst 29336 29015 28997 29030 29415
= 28990 328
= 28989 1
+ 29329 1
+ 29333 5
= 29420 1
+ 29328 13
+ 29332 8
+ 5 29398
= 29423 29424
* 17 11202
+ 29426 8
+ 29426 1
+ 5 29428
= 29427 29429
all 29430
spec 34 29328 4021
spec 29431 1 29432
spec 29425 5 29433
+ 29328 8
+ 29332 18
= 29436 29398
refl 29435
law 29438
subst 29437 8 13 27378 29439
+ 29333 1
+ 29332 25
= 29441 29442
+ 29426 5
+ 29444 1
= 29445 29427
all 29446
spec 23 29328 4021
spec 29447 5 29448
spec 29443 1 29449
subst 29421 29435 29422 29440 29450
subst 29421 29422 29330 29434 29451
= 28989 13
= 28988 1
* 5 29004
* 17 15188
= 29456 1
+ 5 29328
spec 6304 29328 6305
* 5 6286
+ 9131 29460
* 17 2464
+ 9133 29462
= 29463 1
+ 5 29460
+ 17 29462
= 29466 25
= 29462 1
* 64 17
spec 20811 17 20812
* 59 17
* 69 112
= 29472 2401
refl 29471
law 29474
subst 29473 59 64 20847 29475
= 1 29472
spec 84 17 20852
subst 29477 29471 29460 29478 29475
subst 29468 29471 29469 29476 29479
subst 29468 29469 29328 29470 29480
refl 29465
law 29482
subst 29467 29460 29328 29481 29483
+ 1 29462
= 29463 29485
refl 29461
law 29487
subst 29486 9131 5 9137 29488
subst 29464 29465 29458 29484 29489
spec 9143 6286 9149
subst 29457 29461 29458 29490 29491
subst 29457 29458 29329 29459 29492
= 28988 70
refl 475
law 29495
subst 29494 474 29004 29204 29496
subst 29454 29455 29329 29493 29497
refl 476
law 29499
subst 29453 475 29329 29498 29500
subst 29418 29419 29330 29452 29501
refl 477
law 29503
subst 29417 476 29330 29502 29504
subst 29327 29331 28997 29416 29505
refl 478
law 29507
subst 29326 477 28997 29506 29508
subst 28992 29308 29245 29325 29509
subst 28992 29245 28998 29307 29510
subst 28992 28998 480 29244 29511
gen 29512
gen 29513
gen 29514
mp 484 28987 29515
intro 29516
* 23469 5
* 24645 1
s 29519
= 29518 29520
imp 29521 89
all 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
= 58 274
imp 29528 89
all 29529
spec 25373 193 4021
spec 314 1 4021
mp 314 29531 29532
imp 707 186
imp 14323 29534
spec 28665 17 28666
spec 29535 112 29536
+ 193 5
= 29538 17
spec 493 5 4021
+ 6 17
= 29541 1
+ 51 13
+ 168 5
= 1 29544
= 29544 1
+ 7954 5
= 29547 1
+ 51 18
= 29549 231
refl 12155
law 29551
subst 29550 8 13 27378 29552
+ 7954 1
+ 51 25
= 29554 29555
spec 12157 5 12158
spec 29556 1 29557
subst 29548 12155 29543 29553 29558
= 29544 13
= 168 1
spec 6304 51 6305
= 1 3163
= 3163 1
= 7982 193
refl 6341
law 29566
subst 29565 6340 5 18449 29567
addS 5 0
law 29569
subst 29564 6341 6 29568 29570
refl 6287
law 29572
subst 29563 6287 6 29571 29573
subst 29561 6287 6300 29562 29574
refl 7
law 29576
subst 29560 6 6300 29575 29577
subst 29546 12154 29543 29559 29578
subst 29545 7 29543 29579 29577
+ 231 5
spec 12157 1 12158
spec 12156 5 29582
= 29541 42
refl 29538
law 29585
subst 29584 193 231 6354 29586
subst 29542 29581 29543 29583 29587
subst 29542 29543 7 29580 29588
subst 29542 7 17 4021 29589
mp 29539 29540 29590
intro 29591
mp 495 29537 29592
mp 1880 29593 4021
mp 2654 29533 29594
* 25511 5
s 28910
= 29596 29597
imp 29598 89
all 29599
imp 29600 89
imp 29601 89
all 29602
imp 29603 89
* 23469 1
* 23468 23468
* 23468 29606
s 29607
= 29605 29608
imp 29609 89
all 29610
= 231 23468
imp 29612 89
all 29613
imp 29614 89
spec 419 452 4021
spec 18799 274 18800
mp 18793 29617 7777
mp 4274 29618 4021
mp 29615 29616 29619
* 635 762
s 29621
* 29622 5
s 28895
= 29623 29624
imp 29625 89
all 29626
imp 29627 89
imp 29628 89
all 29629
imp 29630 89
* 633 25510
* 10348 29632
+ 29633 5
* 25511 29634
= 29635 29597
imp 29636 89
all 29637
imp 29638 89
* 373 23468
* 3037 29640
+ 29641 1
spec 29629 29642 4021
* 23469 29642
* 24645 29641
s 29645
= 29644 29646
spec 29637 29641 4021
= 29635 1
* 23469 29641
+ 29650 29605
* 25511 29633
+ 29652 29596
= 29653 1
+ 29650 29608
* 25510 25510
* 25510 29656
s 29657
+ 29652 29658
= 29659 1
* 585 29641
s 29661
+ 29650 29662
* 24583 29633
s 29664
+ 29652 29665
= 29666 1
+ 23469 585
* 29668 29641
s 29669
+ 25511 24583
* 29671 29633
s 29672
* 1 29633
s 29674
= 29673 29675
= 1 24674
= 24674 1
+ 373 168
* 29679 584
s 29680
+ 633 373
* 29682 591
s 29683
= 29684 1
+ 23468 585
s 29686
= 1 29671
+ 25511 1
+ 25510 1
s 29690
= 29689 29691
spec 11 23468 4021
spec 29692 585 29693
refl 29668
law 29695
subst 29688 29668 29687 29694 29696
= 29684 193
* 29682 1
+ 643 378
= 29699 29700
+ 635 5
* 29702 1
+ 18926 59
= 29703 29704
all 29705
spec 80 373 4021
spec 29706 168 29707
spec 29701 584 29708
refl 29681
law 29710
subst 29698 29680 29686 29709 29711
subst 29685 29687 29668 29697 29712
s 9080
= 24674 29714
s 1565
= 1 29682
addS 373 17
law 29718
refl 29679
law 29720
subst 29717 29679 29716 29719 29721
= 635 193
+ 633 112
= 1 29724
refl 1565
law 29726
subst 29725 1565 127 4021 29727
refl 633
law 29729
subst 29723 127 1565 29728 29730
subst 27348 29716 29679 29722 29731
refl 24645
law 29733
subst 29715 633 29679 29732 29734
subst 29678 29681 29668 29713 29735
subst 29677 24645 29668 29736 29734
refl 29670
law 29738
subst 29676 29668 24645 29737 29739
+ 29650 29661
s 29741
+ 29652 29664
s 29743
= 29744 193
= 1 29672
* 29671 1
* 25511 1
* 24583 1
+ 29748 29749
= 29747 29750
+ 29622 5
* 29752 1
* 29622 1
+ 29754 59
= 29753 29755
all 29756
spec 80 23469 4021
spec 29757 585 29758
spec 29751 29641 29759
refl 29669
law 29761
subst 29746 29669 29741 29760 29762
refl 29742
law 29764
subst 29745 29741 29669 29763 29765
addS 29650 29661
law 29767
subst 29667 29742 29670 29766 29768
subst 29667 29670 29646 29740 29769
+ 29652 193
= 29659 29771
= 1 29664
= 29664 1
* 168 3037
* 584 29640
* 29775 29776
* 591 29632
* 1 29778
= 29779 29657
* 373 10348
= 1 29781
= 29781 1
* 373 909
* 633 23233
= 29785 643
refl 29784
law 29787
subst 29786 909 584 4021 29788
+ 29332 2464
+ 6309 29790
+ 5 29791
= 1 29785
= 29785 1
+ 5 6309
* 4074 29795
* 7338 27772
= 29797 1
+ 29795 29790
+ 27772 1
+ 17 9064
= 29800 29801
spec 27113 6309 27114
spec 29802 29790 29803
* 51 29795
* 112 29795
+ 29805 29806
* 51 27772
* 127 27772
+ 29808 29809
= 29810 1
+ 29795 29806
+ 27772 29809
= 29813 29800
= 29809 1
+ 2464 29332
spec 15195 29332 15196
* 112 6309
+ 148 29818
* 127 9062
+ 146 29820
= 29821 1
+ 2464 29818
+ 15192 29820
= 29824 15193
= 29820 1
* 5 421
* 17 13918
= 29828 70
refl 29827
law 29830
subst 29829 421 9062 28109 29831
* 2464 17
* 15192 1
* 17 9116
= 29834 29835
spec 9074 112 9075
spec 29836 17 29837
* 148 17
* 146 112
= 29840 2401
refl 29839
law 29842
subst 29841 148 2464 10696 29843
= 1 29840
* 146 1
* 127 70
= 29846 29847
spec 20590 5 20591
spec 29848 17 29849
subst 29845 29839 29818 29850 29843
subst 29826 29839 29833 29844 29851
subst 29826 29833 29827 29838 29852
subst 29826 29827 29332 29832 29853
refl 29823
law 29855
subst 29825 29818 29332 29854 29856
+ 1 29820
= 29821 29858
refl 29819
law 29860
subst 29859 148 2464 10696 29861
subst 29822 29823 29816 29857 29862
* 127 25
+ 146 9116
= 29864 29865
* 274 8
+ 4818 9664
= 29867 29868
all 29869
spec 74 112 4021
spec 29870 5 29871
spec 29866 6309 29872
subst 29815 29819 29816 29863 29873
subst 29815 29816 29790 29817 29874
refl 29812
law 29876
subst 29814 29806 29790 29875 29877
+ 1 29809
= 29810 29879
= 29808 1
+ 240 9169
+ 6308 9172
= 29883 1
+ 5 9169
+ 17 9172
= 29886 25
refl 29885
law 29888
subst 29887 9169 6309 9226 29889
+ 1 9172
= 29883 29891
refl 29882
law 29893
subst 29892 240 5 6313 29894
subst 29884 29885 29795 29890 29895
spec 28503 6309 28504
subst 29881 29882 29795 29896 29897
refl 29807
law 29899
subst 29880 29805 29795 29898 29900
subst 29811 29812 29799 29878 29901
spec 10708 29795 10709
subst 29798 29807 29799 29902 29903
subst 29798 29799 29792 29804 29904
* 4074 909
* 7338 23233
= 29907 10706
= 23233 1
* 7954 5
* 4074 17
= 29911 1
+ 240 69
+ 6308 421
= 29914 1
+ 5 69
+ 17 421
= 29917 25
refl 29916
law 29919
subst 29918 69 6309 9084 29920
= 29914 29357
refl 29913
law 29923
subst 29922 240 5 6313 29924
subst 29915 29916 29795 29921 29925
= 28577 28580
spec 6320 17 6321
spec 29927 5 29928
subst 29912 29913 29795 29926 29929
= 23233 6286
refl 909
law 29932
subst 29931 168 7954 7995 29933
subst 29909 29910 29795 29930 29934
refl 29906
law 29936
subst 29908 909 29795 29935 29937
* 1 23233
= 29785 29939
subst 29940 373 4074 4097 29788
subst 29794 29906 29796 29938 29941
subst 29794 29796 29792 29905 29942
subst 29793 29784 29792 29943 29788
* 7954 10682
+ 17 15192
* 4074 29946
= 29947 1
+ 6309 29332
+ 10682 29949
+ 9062 29426
+ 29946 29951
= 29952 1
+ 2464 29949
+ 5 29954
+ 15192 29951
+ 17 29956
= 29957 25
= 29956 1
+ 6309 29816
+ 15192 29426
+ 9062 29961
= 29962 9064
refl 29960
law 29964
subst 29963 29816 29790 29817 29965
+ 15192 9064
+ 9062 15193
= 29967 29968
+ 869 8
+ 869 1
+ 5 29971
= 29970 29972
all 29973
spec 34 2464 4021
spec 29974 6309 29975
spec 29969 29332 29976
subst 29959 29960 29791 29966 29977
refl 29955
law 29979
subst 29958 29954 29791 29978 29980
+ 29946 1
+ 17 15193
= 29982 29983
spec 27113 2464 27114
spec 29984 29949 29985
subst 29953 29955 29792 29981 29986
* 51 10682
* 17 10682
+ 29988 29989
* 51 29946
* 112 29946
+ 29991 29992
= 29993 1
+ 10682 29989
+ 29946 29992
= 29996 29982
= 29992 1
+ 69 29462
* 112 15192
+ 421 30000
= 30001 1
+ 6309 29462
+ 9062 30000
= 30004 9064
= 30000 1
* 6309 112
spec 9070 112 9076
* 421 127
= 30009 10693
refl 29472
law 30011
subst 30010 69 6309 9084 30012
= 1 30009
spec 9091 112 9098
subst 30014 29472 29462 30015 30012
subst 30006 29472 30007 30013 30016
subst 30006 30007 29332 30008 30017
refl 30003
law 30019
subst 30005 29462 29332 30018 30020
+ 1 30000
= 30001 30022
refl 29999
law 30024
subst 30023 69 6309 9084 30025
subst 30002 30003 29949 30021 30026
spec 9114 2464 9121
subst 29998 29999 29949 30027 30028
refl 29995
law 30030
subst 29997 29989 29949 30029 30031
+ 1 29992
= 29993 30033
= 29991 1
+ 240 29141
* 51 15192
+ 6308 30037
= 30038 1
+ 5 29141
+ 17 30037
= 30041 25
spec 56 2464 4021
refl 30040
law 30044
subst 30042 29141 2464 30043 30045
+ 1 30037
= 30038 30047
refl 30036
law 30049
subst 30048 240 5 6313 30050
subst 30039 30040 10682 30046 30051
spec 28503 2464 28504
subst 30035 30036 10682 30052 30053
refl 29990
law 30055
subst 30034 29988 10682 30054 30056
subst 29994 29995 29950 30032 30057
spec 29927 10682 29928
subst 29948 29990 29950 30058 30059
subst 29948 29950 29792 29987 30060
* 7954 3037
* 4074 10348
= 30063 28577
refl 30062
law 30065
subst 30064 3037 10682 10716 30066
* 1 10348
= 29781 30068
refl 29775
law 30070
subst 30069 168 7954 7995 30071
subst 29783 30062 29945 30067 30072
subst 29783 29945 29792 30061 30073
subst 29783 29792 29784 29944 30074
subst 29783 29784 23468 29789 30075
subst 29782 29775 23468 30076 30071
* 25510 1
= 30078 29657
= 1 29778
= 29778 1
* 584 373
* 30082 23468
* 591 633
* 30084 25510
* 1 25510
= 30085 30086
spec 9184 373 9185
refl 30083
law 30089
subst 30087 30082 23468 30088 30090
= 1 30085
* 30084 1
* 591 643
= 30093 30094
spec 9213 373 9214
spec 30095 23468 30096
subst 30092 30083 29776 30097 30090
subst 30081 30083 29606 30091 30098
refl 29776
law 30100
subst 30080 29776 29606 30099 30101
refl 29607
law 30103
subst 30079 29606 29776 30102 30104
subst 29780 23468 29775 30077 30105
* 10348 1
* 24583 30107
* 29781 9183
= 30108 30109
* 24629 59
* 640 10988
= 30111 30112
all 30113
* 8591 59
* 1486 70
= 30115 30116
all 30117
all 30118
spec 427 168 4021
spec 30119 584 30120
spec 30114 3037 30121
spec 30110 29640 30122
subst 29774 29777 29607 30106 30123
refl 29661
law 30125
subst 29773 29661 29607 30124 30126
refl 29655
law 30128
subst 29772 29607 29661 30127 30129
subst 29660 29663 29646 29770 30130
+ 29652 1
= 29653 30132
refl 29651
law 30134
subst 30133 29605 29608 4021 30135
subst 29654 29655 29646 30131 30136
+ 29633 1
* 25511 30138
+ 29652 29748
= 30139 30140
* 29622 8
+ 29623 29754
= 30142 30143
all 30144
spec 74 23469 4021
spec 30145 29641 30146
spec 30141 1 30147
subst 29649 29651 29646 30137 30148
mp 29647 29648 30149
intro 30150
mp 29639 29643 30151
intro 30152
mp 29631 4021 30153
intro 30154
gen 30155
mp 29611 29620 30156
intro 30157
dne 30158
mp 29604 4021 30159
intro 30160
gen 30161
mp 29530 29595 30162
intro 30163
dne 30164
mp 29527 4021 30165
intro 30166
gen 30167
mp 450 4021 30168
intro 30169
dne 30170
intro 30171
intro 30172
intro 30173
intro 30174
gen 30175
gen 30176
gen 30177
gen 30178
mp 473 29517 30179
intro 30180
* 13918 69
= 30182 1
* 112 83
* 112 69
* 127 30185
= 30186 1
* 112 20810
* 146 148
= 1 30189
spec 29848 70 29849
refl 423
law 30192
subst 30190 423 30188 30191 30193
= 30186 9116
= 30185 1
* 17 148
= 1 30197
= 30197 1
= 30197 70
refl 20810
law 30201
subst 30200 70 6286 9624 30202
subst 30199 29460 29328 29481 30203
subst 30198 20810 29328 30204 30202
* 17 64
= 29818 1
* 1 69
= 29827 59
refl 30208
law 30210
subst 30209 69 6309 9084 30211
* 6286 5
spec 9617 5 9619
* 70 5
= 29839 6286
refl 30215
law 30217
subst 30216 70 6286 9624 30218
= 1 29839
spec 9073 5 9629
subst 30220 30215 30206 30221 30218
subst 30207 30215 30213 30219 30222
subst 30207 30213 30208 30214 30223
subst 30207 30208 29328 30212 30224
= 30185 328
refl 83
law 30227
subst 30226 59 64 20847 30228
subst 30196 30206 29328 30225 30229
subst 30196 29328 20810 30205 30230
refl 30184
law 30232
subst 30195 83 20810 30231 30233
subst 30187 30188 423 30194 30234
spec 28417 59 28418
subst 30183 30184 423 30235 30236
gen 30237
gen 30238
gen 30239
gen 30240
mp 428 30181 30241
intro 30242
spec 236 1 4021
mp 235 30244 4021
* 17 28993
s 30246
= 1513 30247
imp 30248 89
all 30249
imp 30250 89
s 59
* 6 30252
= 30253 414
spec 30249 30252 4021
s 64
* 193 30256
* 1 1
* 1 30258
s 30259
= 30257 30260
subst 13106 5 193 4021 13145
* 6 5
s 30263
* 23704 30264
= 30265 1
+ 30258 30259
+ 30258 30267
+ 30258 30268
+ 1 30269
+ 1 30270
+ 1 30271
+ 51 30272
+ 51 30273
* 193 193
* 193 30275
s 30276
* 6 6
* 6 30278
s 30279
= 1 30280
= 30280 1
+ 30273 51
+ 412 413
+ 412 30284
+ 412 30285
+ 5 30286
+ 5 30287
+ 5 30288
+ 51 30289
+ 30290 51
= 30291 1
+ 30272 51
+ 51 30293
+ 30289 51
+ 51 30295
= 30296 231
= 30295 1
+ 51 30271
+ 1 30299
spec 28533 30271 28535
+ 30271 51
+ 1 30302
+ 30288 51
+ 5 30304
= 30305 8
= 30304 1
+ 51 30270
+ 1 30308
spec 28533 30270 28535
+ 30270 51
+ 1 30311
+ 30287 51
+ 5 30313
= 30314 8
= 30313 1
+ 51 30269
+ 1 30317
spec 28533 30269 28535
+ 30269 51
+ 1 30320
+ 30286 51
+ 5 30322
= 30323 8
= 30322 1
+ 51 30268
+ 30258 30326
+ 412 231
+ 412 1
+ 51 30329
= 30328 30330
+ 28993 8
+ 28993 1
+ 5 30333
= 30332 30334
all 30335
spec 34 30258 4021
spec 30336 51 30337
spec 30331 30268 30338
+ 30268 51
+ 30258 30340
+ 30285 51
+ 412 30342
= 30343 30329
= 30342 1
+ 51 30267
+ 30258 30346
spec 30331 30267 30338
+ 30267 51
+ 30258 30349
+ 30284 51
+ 412 30351
= 30352 30329
= 30351 1
+ 51 30259
+ 30258 30355
spec 30331 30259 30338
+ 30259 51
+ 30258 30358
+ 413 51
+ 412 30360
= 30361 30329
+ 413 1
+ 1 413
= 30363 30364
spec 15 30259 4021
spec 30365 51 30366
refl 30359
law 30368
subst 30362 30358 30355 30367 30369
+ 30284 1
+ 412 30363
= 30371 30372
+ 28993 5
+ 30374 1
= 30375 30332
all 30376
spec 23 30258 4021
spec 30377 30259 30378
spec 30373 51 30379
subst 30354 30359 30356 30370 30380
subst 30354 30356 30346 30357 30381
refl 30350
law 30383
subst 30353 30349 30346 30382 30384
+ 30285 1
+ 412 30371
= 30386 30387
spec 30377 30267 30378
spec 30388 51 30389
subst 30345 30350 30347 30385 30390
subst 30345 30347 30326 30348 30391
refl 30341
law 30393
subst 30344 30340 30326 30392 30394
+ 30286 1
+ 412 30386
= 30396 30397
spec 30377 30268 30378
spec 30398 51 30399
subst 30325 30341 30327 30395 30400
subst 30325 30327 30317 30339 30401
refl 30321
law 30403
subst 30324 30320 30317 30402 30404
+ 30287 1
+ 5 30396
= 30406 30407
spec 22 30269 27154
spec 30408 51 30409
subst 30316 30321 30318 30405 30410
subst 30316 30318 30308 30319 30411
refl 30312
law 30413
subst 30315 30311 30308 30412 30414
+ 30288 1
+ 5 30406
= 30416 30417
spec 22 30270 27154
spec 30418 51 30419
subst 30307 30312 30309 30415 30420
subst 30307 30309 30299 30310 30421
refl 30303
law 30423
subst 30306 30302 30299 30422 30424
+ 30289 1
+ 5 30416
= 30426 30427
spec 22 30271 27154
spec 30428 51 30429
subst 30298 30303 30300 30425 30430
subst 30298 30300 30273 30301 30431
refl 30294
law 30433
subst 30297 30293 30273 30432 30434
+ 30290 1
+ 51 30426
= 30436 30437
spec 12157 30272 12158
spec 30438 51 30439
subst 30292 30294 30274 30435 30440
s 30273
= 1 30291
+ 30273 0
s 30444
+ 30290 0
s 30446
= 30447 193
add0 30273
law 30449
refl 30445
law 30451
subst 30448 30444 30273 30450 30452
addS 30273 0
law 30454
subst 30292 30445 30442 30453 30455
refl 30283
law 30457
subst 30443 30283 30442 30456 30458
= 30280 193
= 30279 1
+ 1 30258
+ 1 30462
+ 51 30463
* 231 30464
+ 5 412
+ 5 30466
+ 51 30467
* 6300 30468
= 30469 1
+ 1 30268
+ 30464 30471
+ 5 30285
+ 30468 30473
= 30474 1
+ 30463 30471
+ 51 30476
+ 30467 30473
+ 51 30478
= 30479 231
= 30478 1
+ 30462 30471
+ 1 30482
+ 30466 30473
+ 5 30484
= 30485 8
= 30484 1
+ 30258 30471
+ 1 30488
+ 412 30473
+ 5 30490
= 30491 8
+ 412 8
+ 5 30329
= 30493 30494
spec 30336 1 30337
spec 30495 30268 30496
refl 30489
law 30498
subst 30492 30488 30270 30497 30499
+ 30466 1
= 30501 30494
spec 22 30258 27154
spec 30502 30471 30503
subst 30487 30489 30271 30500 30504
refl 30483
law 30506
subst 30486 30482 30271 30505 30507
+ 30467 1
+ 5 30501
= 30509 30510
spec 22 30462 27154
spec 30511 30471 30512
subst 30481 30483 30272 30508 30513
refl 30477
law 30515
subst 30480 30476 30272 30514 30516
+ 30468 1
+ 51 30509
= 30518 30519
spec 12157 30463 12158
spec 30520 30471 30521
subst 30475 30477 30273 30517 30522
* 51 30464
* 1 30464
+ 30524 30525
* 51 30468
* 5 30468
+ 30527 30528
= 30529 1
+ 30464 30525
+ 30468 30528
= 30532 30518
= 30528 1
* 1 30463
+ 52 30535
* 5 30467
+ 9131 30537
= 30538 1
+ 1 30535
+ 5 30537
= 30541 8
= 30537 1
* 1 30462
+ 30258 30544
* 5 30466
+ 412 30546
= 30547 30329
* 5 8
+ 412 59
= 30549 30550
spec 73 1 9576
spec 30551 30258 30552
refl 30545
law 30554
subst 30548 30544 30267 30553 30555
spec 30551 30462 30552
subst 30543 30545 30268 30556 30557
refl 30540
law 30559
subst 30542 30535 30268 30558 30560
+ 1 30537
= 30538 30562
refl 30536
law 30564
subst 30563 52 1 9569 30565
subst 30539 30540 30471 30561 30566
spec 9575 30463 9577
subst 30534 30536 30471 30567 30568
refl 30531
law 30570
subst 30533 30525 30471 30569 30571
+ 1 30528
= 30529 30573
= 30527 1
* 51 30463
+ 14498 30576
* 51 30467
+ 14498 30578
= 30579 1
+ 51 30576
+ 51 30578
= 30582 231
= 30578 1
* 51 30462
+ 55 30585
* 51 30466
+ 240 30587
= 30588 1
+ 1 30585
+ 5 30587
= 30591 8
= 30587 1
* 51 30258
+ 55 30594
* 51 412
+ 240 30596
= 30597 1
+ 1 30594
+ 5 30596
= 30600 8
spec 56 30258 4021
refl 30599
law 30603
subst 30601 30594 30258 30602 30604
+ 1 30596
= 30597 30606
refl 30595
law 30608
subst 30607 55 1 21246 30609
subst 30598 30599 30462 30605 30610
spec 20747 1 20748
spec 20746 30258 30612
subst 30593 30595 30462 30611 30613
refl 30590
law 30615
subst 30592 30585 30462 30614 30616
+ 1 30587
= 30588 30618
refl 30586
law 30620
subst 30619 55 1 21246 30621
subst 30589 30590 30463 30617 30622
spec 20746 30462 30612
subst 30584 30586 30463 30623 30624
refl 30581
law 30626
subst 30583 30576 30463 30625 30627
+ 1 30578
= 30579 30629
refl 30577
law 30631
subst 30630 14498 51 14499 30632
subst 30580 30581 30464 30628 30633
spec 29159 30463 29160
subst 30575 30577 30464 30634 30635
refl 30526
law 30637
subst 30574 30524 30464 30636 30638
subst 30530 30531 30472 30572 30639
spec 6319 30464 6322
subst 30470 30526 30472 30640 30641
subst 30470 30472 30273 30523 30642
* 231 30275
* 6300 30278
= 30645 6317
= 30278 1
* 231 231
* 6300 6300
= 30649 1
+ 231 30462
spec 12156 30462 29582
* 1 231
+ 29157 30653
* 51 6300
* 5 6300
+ 30655 30656
= 30657 1
+ 231 30653
+ 6300 30656
= 30660 12154
= 30656 1
+ 52 30258
+ 9131 412
+ 1 412
= 30664 30665
refl 30663
law 30667
subst 30666 52 1 9569 30668
spec 9575 1 9577
subst 30662 30663 30462 30669 30670
refl 30659
law 30672
subst 30661 30653 30462 30671 30673
+ 1 30656
= 30657 30675
= 30655 1
+ 14498 240
= 30678 1
+ 51 55
+ 51 240
= 30681 231
refl 30680
law 30683
subst 30682 55 1 21246 30684
+ 1 240
= 30678 30686
refl 29158
law 30688
subst 30687 14498 51 14499 30689
subst 30679 30680 231 30685 30690
spec 29159 1 29160
subst 30677 29158 231 30691 30692
refl 30654
law 30694
subst 30676 29157 231 30693 30695
subst 30658 30659 30651 30674 30696
spec 6319 231 6322
subst 30650 30654 30651 30697 30698
subst 30650 30651 30464 30652 30699
* 231 193
* 6300 6
= 30702 6317
refl 30701
law 30704
subst 30703 193 231 6354 30705
* 1 6
= 30278 30707
refl 30275
law 30709
subst 30708 193 231 6354 30710
subst 30647 30701 30648 30706 30711
subst 30647 30648 30464 30700 30712
refl 30644
law 30714
subst 30646 30275 30464 30713 30715
* 1 30278
= 30279 30717
refl 30276
law 30719
subst 30718 193 231 6354 30720
subst 30461 30644 30465 30716 30721
subst 30461 30465 30273 30643 30722
refl 30277
law 30724
subst 30460 30276 30273 30723 30725
subst 30282 30442 30283 30459 30726
subst 30282 30283 30274 30441 30727
subst 30281 30277 30274 30728 30725
+ 51 231
+ 51 30462
* 30730 30731
+ 51 6300
+ 51 30466
* 30733 30734
= 30735 1
+ 1 30471
+ 51 30737
+ 30731 30738
+ 5 30473
+ 51 30740
+ 30734 30741
= 30742 1
+ 30462 30738
+ 51 30744
+ 30466 30741
+ 51 30746
= 30747 231
= 30746 1
+ 30258 30738
+ 1 30750
+ 412 30741
+ 5 30752
= 30753 8
= 30752 1
+ 30258 30737
+ 51 30756
+ 412 30740
+ 51 30758
= 30759 231
= 30758 1
spec 30495 30471 30496
subst 30761 30489 30271 30500 30762
refl 30757
law 30764
subst 30760 30756 30271 30763 30765
spec 30331 30737 30338
subst 30755 30757 30299 30766 30767
refl 30751
law 30769
subst 30754 30750 30299 30768 30770
spec 30502 30738 30503
subst 30749 30751 30300 30771 30772
subst 30749 30300 30273 30301 30773
refl 30745
law 30775
subst 30748 30744 30273 30774 30776
+ 30734 1
+ 51 30501
= 30778 30779
spec 12157 30462 12158
spec 30780 30738 30781
subst 30743 30745 30274 30777 30782
* 51 30731
* 231 30731
+ 30784 30785
* 51 30734
* 6300 30734
+ 30787 30788
= 30789 1
+ 30731 30785
+ 30734 30788
= 30792 30778
= 30788 1
+ 1 30267
+ 30731 30795
+ 5 30284
+ 30734 30797
= 30798 1
+ 30462 30795
+ 51 30800
+ 30466 30797
+ 51 30802
= 30803 231
= 30802 1
+ 30258 30795
+ 1 30806
+ 412 30797
+ 5 30808
= 30809 8
spec 30495 30267 30496
refl 30807
law 30812
subst 30810 30806 30471 30811 30813
spec 30502 30795 30503
subst 30805 30807 30737 30814 30815
refl 30801
law 30817
subst 30804 30800 30737 30816 30818
spec 30780 30795 30781
subst 30799 30801 30738 30819 30820
* 1 30731
+ 30784 30822
* 5 30734
+ 30787 30824
= 30825 1
+ 30731 30822
+ 30734 30824
= 30828 30778
= 30824 1
+ 52 30544
+ 9131 30546
= 30832 1
+ 1 30544
+ 5 30546
= 30835 8
refl 30834
law 30837
subst 30836 30544 30267 30553 30838
+ 1 30546
= 30832 30840
refl 30831
law 30842
subst 30841 52 1 9569 30843
subst 30833 30834 30795 30839 30844
spec 9575 30462 9577
subst 30830 30831 30795 30845 30846
refl 30827
law 30848
subst 30829 30822 30795 30847 30849
+ 1 30824
= 30825 30851
= 30787 1
+ 14498 30585
+ 14498 30587
= 30855 1
+ 51 30585
+ 51 30587
= 30858 231
refl 30857
law 30860
subst 30859 30585 30462 30614 30861
= 30855 30618
refl 30854
law 30864
subst 30863 14498 51 14499 30865
subst 30856 30857 30731 30862 30866
spec 29159 30462 29160
subst 30853 30854 30731 30867 30868
refl 30823
law 30870
subst 30852 30784 30731 30869 30871
subst 30826 30827 30796 30850 30872
spec 6319 30731 6322
subst 30794 30823 30796 30873 30874
subst 30794 30796 30738 30821 30875
refl 30791
law 30877
subst 30793 30785 30738 30876 30878
+ 1 30788
= 30789 30880
refl 30786
law 30882
subst 30881 30784 30731 30869 30883
subst 30790 30791 30739 30879 30884
* 30733 1
+ 55 6317
= 30886 30887
spec 6320 231 6321
spec 30888 30731 30889
subst 30736 30786 30739 30885 30890
subst 30736 30739 30274 30783 30891
* 193 1
s 30893
* 30730 30894
* 30733 30264
= 30896 30886
= 30264 1
+ 30462 51
+ 30466 51
= 30900 1
+ 51 30258
+ 1 30902
spec 28533 30258 28535
+ 30258 51
+ 1 30905
+ 412 51
+ 5 30907
= 30908 8
= 30329 30665
spec 15 30258 4021
spec 30910 51 30911
refl 30906
law 30913
subst 30909 30905 30902 30912 30914
spec 30502 51 30503
subst 30901 30906 30903 30915 30916
subst 30901 30903 30731 30904 30917
s 30462
= 1 30900
+ 30462 0
s 30921
+ 30466 0
s 30923
= 30924 193
add0 30462
law 30926
refl 30922
law 30928
subst 30925 30921 30462 30927 30929
addS 30462 0
law 30931
subst 30901 30922 30919 30930 30932
refl 30899
law 30934
subst 30920 30899 30919 30933 30935
= 30264 193
= 30263 1
* 231 1
* 6300 5
= 30940 1
+ 55 30258
+ 240 412
= 30943 30665
refl 30942
law 30945
subst 30944 55 1 21246 30946
spec 6319 1 6322
subst 30941 30942 30462 30947 30948
= 30263 64
refl 30893
law 30951
subst 30950 193 231 6354 30952
subst 30938 30939 30462 30949 30953
refl 30894
law 30955
subst 30937 30893 30462 30954 30956
subst 30898 30919 30899 30936 30957
subst 30898 30899 30731 30918 30958
refl 30895
law 30960
subst 30897 30894 30731 30959 30961
* 1 30264
= 30265 30963
s 193
= 23704 1
+ 231 51
+ 6300 51
= 30968 1
+ 51 6282
+ 51 6287
= 30971 231
refl 30970
law 30973
subst 30972 6282 231 6328 30974
spec 12156 51 29582
subst 30969 30970 30730 30975 30976
s 231
= 1 30968
+ 231 0
s 30980
+ 6300 0
s 30982
= 30983 193
add0 231
law 30985
refl 30981
law 30987
subst 30984 30980 231 30986 30988
addS 231 0
law 30990
subst 30969 30981 30978 30989 30991
refl 30967
law 30993
subst 30979 30967 30978 30992 30994
= 23704 193
refl 30965
law 30997
subst 30996 193 231 6354 30998
subst 30966 30978 30967 30995 30999
subst 30966 30967 30730 30977 31000
* 30965 30894
refl 31002
law 31003
subst 30964 30965 30730 31001 31004
subst 30266 30895 30732 30962 31005
subst 30266 30732 30274 30892 31006
subst 30266 30274 30277 30729 31007
subst 30261 193 5 30262 31008
mp 30254 30255 31009
intro 31010
mp 30251 4021 31011
intro 31012
gen 31013
mp 196 30245 31014
intro 31015
dne 31016
intro 31017
gen 31018
mp 420 30243 31019
intro 31020
imp 400 89
all 31022
= 25893 17
imp 31024 89
all 31025
imp 31026 89
imp 31027 89
imp 688 31028
imp 31029 89
imp 31030 89
all 31031
imp 31032 89
spec 390 6355 4021
spec 31033 17 31034
imp 696 89
all 31036
imp 31037 89
spec 31036 1 4021
imp 25900 696
* 453 1
+ 31041 5
= 31042 584
imp 31043 89
all 31044
imp 31045 89
imp 31046 89
imp 23198 31047
imp 31048 89
imp 31049 23207
all 31050
= 393 591
imp 31052 89
all 31053
imp 31054 89
imp 31055 89
imp 264 31056
imp 31057 89
= 591 266
imp 31059 89
all 31060
imp 31061 89
imp 31062 89
imp 264 31063
imp 31064 89
imp 31058 31065
all 31066
all 31067
spec 404 112 4021
spec 31068 17 31069
spec 31051 5 31070
spec 31040 1 31071
mp 400 31072 4021
mp 273 31039 31073
intro 31074
mp 31038 4021 31075
intro 31076
gen 31077
mp 31023 31035 31078
intro 31079
dne 31080
gen 31081
gen 31082
gen 31083
mp 411 31021 31084
intro 31085
mp 399 4021 26039
intro 31087
dne 31088
mp 264 4021 31089
mp 397 4021 4021
intro 31091
intro 31092
mp 399 4021 31093
intro 31094
dne 31095
spec 536 1 4021
= 1 26052
subst 31098 393 127 4021 26060
subst 8590 393 266 26061 31099
mp 267 31097 31100
intro 31101
mp 538 4021 31102
intro 31103
gen 31104
mp 396 31096 31105
intro 31106
dne 31107
mp 270 31090 31108
intro 31109
intro 31110
gen 31111
gen 31112
gen 31113
gen 31114
mp 405 31086 31115
intro 31116
= 379 168
imp 31118 89
all 31119
imp 31120 89
imp 31121 89
imp 377 31122
imp 31123 89
imp 31124 89
all 31125
imp 31126 89
imp 389 31127
all 31128
= 7 168
imp 31130 89
all 31131
imp 31132 89
+ 1513 5
= 31134 0
imp 31135 89
all 31136
imp 31137 89
imp 31138 89
imp 31133 31139
imp 31140 89
imp 31141 89
all 31142
imp 31143 89
ind 389
+ 58 0
= 31146 0
imp 31147 89
all 31148
imp 31149 89
imp 31150 89
imp 314 31151
imp 31152 89
spec 31142 0 4021
mp 314 4021 29532
* 193 0
+ 31156 0
= 31157 0
spec 31148 0 4021
* 6 0
+ 31160 0
= 31161 1
mul0 193
law 31163
add0 31156
law 31165
subst 31162 31156 0 31164 31166
mp 31158 31159 31167
intro 31168
mp 31150 31155 31169
intro 31170
mp 31153 31154 31171
intro 31172
mp 31144 31145 31173
+ 643 5
= 31175 373
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
imp 4168 31180
imp 31181 89
imp 31182 89
all 31183
imp 31184 89
mp 383 4021 4021
intro 31186
intro 31187
mp 385 4021 31188
intro 31189
dne 31190
+ 18926 5
= 31192 633
imp 31193 89
all 31194
imp 31195 89
imp 31196 89
imp 4371 31197
imp 31198 89
imp 31199 89
all 31200
imp 31201 89
= 6 373
imp 31203 89
= 17362 633
imp 31205 89
all 31206
imp 31207 89
+ 643 168
= 31209 373
imp 31210 89
all 31211
imp 31212 89
imp 31213 89
imp 31208 31214
imp 31215 89
spec 31200 6 4021
imp 29561 89
imp 31218 17422
imp 3797 31219
spec 210 6 4021
spec 31220 373 31221
mp 25276 31222 4021
mp 31204 31223 4021
mp 31208 4021 31224
+ 378 6
= 31226 168
spec 31211 1 4021
+ 640 168
= 31229 1
s 379
s 26082
= 31232 193
refl 31231
law 31234
subst 31233 379 17 4021 31235
addS 378 5
law 31237
subst 31230 31231 168 31236 31238
mp 31227 31228 31239
intro 31240
mp 31213 31225 31241
intro 31242
mp 31216 31217 31243
intro 31244
mp 31202 4021 31245
intro 31246
+ 643 0
= 31248 373
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
imp 4054 31253
imp 31254 89
spec 31200 0 4021
mp 4054 4021 4067
* 373 193
+ 31258 0
= 31259 168
spec 31250 193 4021
+ 26484 0
= 31262 1
+ 378 373
= 26330 1
+ 64 1
+ 64 168
= 31266 31267
= 1 168
refl 6
law 31270
subst 31269 6 373 4021 31271
subst 10675 373 6 31272 5032
+ 58 6
refl 31274
law 31275
subst 31268 6 373 31273 31276
subst 31265 31226 168 31239 31277
mulS 373 1
law 31279
add0 31258
law 31281
subst 31263 31258 31264 31280 31282
subst 31263 31264 168 31278 31283
mp 31260 31261 31284
intro 31285
mp 31252 31257 31286
intro 31287
mp 31255 31256 31288
intro 31289
mp 31202 4021 31290
intro 31291
mp 31204 31247 31292
intro 31293
dne 31294
mp 31202 4021 31295
intro 31296
gen 31297
mp 382 31191 31298
intro 31299
dne 31300
intro 31301
mp 385 4021 26221
intro 31303
dne 31304
mp 377 31302 31305
mp 31185 4021 31306
intro 31307
gen 31308
mp 388 4021 31309
intro 31310
dne 31311
intro 31312
gen 31313
mp 31129 31174 31314
gen 31315
mp 391 31117 31316
intro 31317
imp 17427 358
imp 235 31319
all 31320
imp 31321 362
imp 31322 89
imp 31323 89
imp 235 31324
imp 31325 89
imp 31326 89
all 31327
imp 31328 89
imp 370 31329
all 31330
imp 16691 358
imp 235 31332
all 31333
imp 31334 200
imp 31335 89
imp 31336 89
imp 235 31337
imp 31338 89
imp 31339 89
all 31340
imp 31341 89
ind 370
= 59 168
imp 31344 89
all 31345
imp 31346 89
imp 16691 31347
imp 235 31348
all 31349
imp 102 89
imp 31350 31351
imp 31352 89
imp 31353 89
imp 314 31354
imp 31355 89
spec 31340 193 4021
= 231 0
imp 31358 89
all 31359
imp 31360 89
spec 181 0 4021
spec 4034 1 4035
spec 4033 0 31363
mp 235 31364 4021
mp 16691 31365 4021
mp 31361 31362 31366
intro 31367
dne 31368
intro 31369
intro 31370
gen 31371
mp 31350 4021 31372
mp 102 31373 25875
intro 31374
mp 31353 31155 31375
intro 31376
mp 31356 31357 31377
intro 31378
mp 31342 31343 31379
= 8 633
imp 31381 89
all 31382
imp 31383 89
imp 31384 358
imp 235 31385
all 31386
imp 707 89
imp 31387 31388
imp 31389 89
imp 31390 89
imp 235 31391
imp 31392 89
imp 31393 89
all 31394
imp 31395 89
* 5 168
= 231 31397
imp 31398 89
all 31399
imp 31400 89
* 17 373
= 59 31402
imp 31403 89
all 31404
imp 31405 89
imp 17427 31406
imp 235 31407
all 31408
= 113 31397
imp 31410 89
all 31411
imp 31412 89
imp 31413 89
imp 31409 31414
imp 31415 89
imp 31416 89
imp 31401 31417
imp 31418 89
spec 31394 30707 4021
= 231 168
imp 31421 89
all 31422
imp 31423 89
spec 325 6 14982
mp 235 31425 4021
spec 314 5 4021
mp 31424 31426 31427
mp 31401 4021 31428
imp 31269 89
= 70 112
imp 31431 89
all 31432
imp 31433 89
= 70 148
imp 31435 89
all 31436
imp 31437 89
imp 31434 31438
spec 339 1 4021
spec 338 5 31440
spec 31439 168 31441
imp 436 488
imp 235 31443
spec 31444 1 4021
mp 235 31445 4021
spec 341 17 28876
spec 209 168 26571
mp 17427 31448 4021
mp 31430 31449 4021
mp 377 31447 31450
mp 354 31446 31451
mp 358 31442 31452
mp 31406 4021 31453
intro 31454
= 64 31397
spec 31404 5 4021
= 6286 31402
subst 6069 1 168 4021 6106
= 378 10424
spec 66 168 4021
spec 31460 5 31461
subst 31458 168 1 31459 31462
mp 31456 31457 31463
intro 31464
mp 31406 4021 31465
intro 31466
mp 31430 31455 31467
intro 31468
dne 31469
intro 31470
intro 31471
gen 31472
mp 31409 4021 31473
= 8 31397
imp 31475 89
all 31476
imp 31477 89
spec 25073 1 25074
spec 26713 30707 31479
mp 121 31480 4021
spec 349 1 4021
spec 348 6 31482
mp 31424 31483 31427
mp 31478 31481 31484
mp 31413 31474 31485
intro 31486
mp 31416 31429 31487
intro 31488
mp 31419 31420 31489
intro 31490
intro 31491
mp 121 4021 4021
intro 31493
intro 31494
mp 363 4021 31495
intro 31496
dne 31497
mp 121 31492 31498
intro 31499
mp 361 4021 4021
intro 31501
intro 31502
mp 363 4021 31503
intro 31504
dne 31505
mp 361 31500 31506
intro 31507
mp 364 4021 4021
intro 31509
intro 31510
mp 366 4021 31511
intro 31512
dne 31513
mp 364 31508 31514
intro 31515
mp 366 4021 25241
intro 31517
dne 31518
mp 235 31516 31519
intro 31520
mp 367 31521 4021
mp 31396 4021 31522
intro 31523
gen 31524
mp 369 4021 31525
intro 31526
dne 31527
intro 31528
gen 31529
mp 31331 31380 31530
gen 31531
mp 372 31318 31532
intro 31533
+ 9133 1
= 31535 69
imp 31536 89
all 31537
imp 31538 89
= 25 9133
imp 31540 89
all 31541
imp 31542 89
= 113 27954
imp 31544 89
all 31545
imp 31546 89
+ 27954 1
= 31548 5
imp 31549 89
all 31550
imp 31551 89
imp 31552 121
imp 31547 31553
spec 26714 9131 26715
spec 31554 59 31555
= 5 9131
spec 6066 9131 6067
= 1 9133
refl 9131
law 31560
subst 31559 9131 5 9137 31561
mp 31557 31558 31562
mp 31543 31556 31563
= 31548 148
imp 31565 89
all 31566
imp 31567 89
imp 235 31568
imp 17883 31569
= 147 9092
imp 31571 89
all 31572
imp 31573 89
imp 108 31574
imp 17939 31575
all 31576
+ 9705 1
= 31578 148
imp 31579 89
all 31580
imp 31581 89
imp 108 31582
imp 2910 31583
all 31584
all 31585
spec 157 5 4021
spec 31586 5 31587
spec 31577 51 31588
spec 31570 1 31589
mp 18227 31590 25270
mp 235 31591 4021
mp 31539 31564 31592
intro 31593
gen 31594
gen 31595
mp 350 31534 31596
intro 31597
+ 3163 1
= 31599 6287
imp 31600 89
all 31601
imp 31602 89
= 19643 18
imp 31604 89
all 31605
imp 31606 89
imp 31607 13256
all 31608
spec 166 5 4021
spec 31609 1 31610
spec 164 51 31611
= 169 6287
imp 31613 89
all 31614
imp 31615 89
= 31599 168
imp 31617 89
all 31618
imp 31619 89
= 3055 373
imp 31621 89
all 31622
imp 31623 89
= 3055 5
imp 31625 89
all 31626
imp 31627 89
imp 3797 31628
imp 31624 31629
= 10644 17
imp 31631 89
all 31632
imp 31633 89
imp 108 10648
imp 31634 31635
all 31636
spec 125 6287 4021
spec 31637 6 31638
spec 31630 6282 31639
= 6287 6
imp 29564 31628
spec 110 6287 4021
spec 31642 6 31643
subst 31269 6 6300 29575 31271
subst 29564 6300 6 31645 29562
mp 31641 31644 31646
mp 31620 31640 31647
= 7 6287
imp 31649 89
all 31650
imp 31651 89
= 737 168
imp 31653 89
all 31654
imp 31655 89
imp 186 3797
imp 31656 31657
spec 15983 193 15984
spec 31658 6282 31659
mp 173 31660 4021
= 193 6282
imp 6335 186
spec 110 193 4021
spec 31663 6282 31664
mp 31662 31665 6901
mp 31652 31661 31666
mp 31616 31648 31667
mp 31603 31612 31668
intro 31669
gen 31670
gen 31671
mp 343 31598 31672
intro 31673
= 9116 421
imp 31675 89
all 31676
imp 31677 89
* 112 64
= 31679 69
spec 31676 64 4021
* 127 6309
= 31682 1
* 328 5
* 9092 17
= 31685 6286
refl 31684
law 31687
subst 31686 328 17 4021 31688
= 1 31685
spec 20590 1 20591
spec 9095 5 31691
subst 31690 31684 31679 31692 31688
subst 31683 31684 69 31689 31693
mp 31680 31681 31694
intro 31695
mp 31678 4021 31696
intro 31697
gen 31698
mp 331 4021 31699
intro 31700
dne 31701
intro 31702
gen 31703
gen 31704
gen 31705
mp 340 31674 31706
intro 31707
+ 14498 1
= 31709 69
imp 31710 89
all 31711
imp 31712 89
= 231 14498
imp 31714 89
all 31715
imp 31716 89
= 31709 5
imp 31718 89
all 31719
imp 31720 89
imp 31721 235
imp 31717 31722
spec 4034 14498 4035
spec 31723 59 31724
= 51 14498
spec 4040 14498 4041
= 1 14498
refl 14498
law 31729
subst 31728 14498 51 14499 31730
mp 31726 31727 31731
mp 31717 31725 31732
= 31709 148
imp 31734 89
all 31735
imp 31736 89
imp 235 31737
imp 565 31738
= 26757 9092
imp 31740 89
all 31741
imp 31742 89
imp 108 31743
imp 432 31744
all 31745
spec 26772 5 26773
spec 31746 51 31747
spec 31739 1 31748
mp 319 31749 4021
mp 235 31750 4021
mp 31713 31733 31751
intro 31752
intro 31753
gen 31754
gen 31755
mp 327 31708 31756
intro 31757
imp 97 314
spec 175 0 4021
spec 31759 1 31760
mp 97 31761 16721
gen 31762
mp 315 31758 31763
intro 31764
s 20111
+ 31766 1
= 31767 280
imp 31768 89
all 31769
imp 31770 89
+ 285 20111
= 51 31772
imp 31773 89
all 31774
imp 31775 89
imp 31776 89
imp 31771 31777
imp 31778 89
imp 24025 31779
imp 258 31780
all 31781
all 31782
imp 31783 24037
imp 31784 89
imp 31785 89
imp 24018 31786
imp 31787 89
imp 31788 89
all 31789
imp 31790 89
spec 307 51 4021
+ 15204 1
= 31793 24077
imp 31794 89
all 31795
imp 31796 89
+ 24082 2464
= 51 31798
imp 31799 89
all 31800
imp 31801 89
imp 31802 89
imp 31797 31803
imp 31804 89
imp 24075 31805
imp 258 31806
all 31807
all 31808
imp 31809 24095
imp 31810 89
imp 31811 89
imp 24060 31812
imp 31813 89
spec 31789 51 4021
mp 31809 4021 24181
mp 24060 31816 24166
intro 31817
mp 31811 24167 31818
intro 31819
mp 31814 31815 31820
intro 31821
mp 31791 31792 31822
intro 31823
gen 31824
mp 310 31765 31825
intro 31826
spec 10772 1 10773
mp 235 31828 4021
mp 10770 31829 16757
intro 31830
mp 192 16769 31831
intro 31832
gen 31833
mp 237 31827 31834
intro 31835
imp 117 89
= 221 220
* 112 193
= 220 31839
imp 31840 17466
imp 1880 31841
= 31839 221
imp 31843 14441
imp 13256 31844
all 31845
spec 226 5 4021
spec 31846 17 31847
spec 31842 1 31848
imp 31388 436
spec 206 17 4021
spec 31850 5 31851
mp 31837 31852 4021
mp 447 31849 31853
* 112 6
= 1 31855
refl 220
law 31857
subst 31856 220 221 4021 31858
mp 31838 31854 31859
subst 13106 5 17 31860 13145
mp 37 4021 31861
intro 31862
= 31839 220
imp 31864 15710
imp 132 31865
* 127 193
= 31867 221
= 127 5
imp 31868 31869
imp 8368 31870
all 31871
spec 226 17 4021
spec 31872 5 31873
spec 31866 1 31874
mp 117 31875 4021
mp 222 31876 4021
mp 37 4021 31877
intro 31878
mp 31837 31863 31879
intro 31880
dne 31881
intro 31882
gen 31883
gen 31884
gen 31885
mp 230 31836 31886
intro 31887
= 30707 0
= 127 128
= 1 2958
refl 4084
law 31892
subst 31891 4084 112 4089 31893
subst 31890 0 1 16757 31894
subst 4826 113 17 4021 31895
intro 31896
= 31266 0
= 20837 0
imp 31899 191
spec 218 64 4021
spec 31900 1 31901
+ 6309 5
= 31903 1
= 1 31397
mulS 1 5
law 31906
refl 30707
law 31908
subst 31905 30707 31266 31907 31909
subst 31904 30707 0 4021 31910
mp 31898 31902 31911
mp 191 31897 31912
intro 31913
+ 31855 30707
+ 31855 0
= 31915 31916
+ 1 31397
= 31918 6338
= 31397 0
imp 31919 31920
+ 1 31402
= 31922 13
= 31402 5
imp 31923 31924
all 31925
spec 46 30707 4021
spec 31926 0 31927
spec 31921 31855 31928
* 127 168
+ 31930 31397
= 31931 1
* 113 6
* 9691 168
= 31934 1
* 17 6
* 112 168
= 31937 1
+ 31930 0
= 1 31939
add0 31855
law 31941
refl 31916
law 31943
subst 31940 31916 31855 31942 31944
= 1 31930
refl 31855
law 31947
subst 31946 31855 31936 4021 31948
subst 31938 31855 31916 31945 31949
= 31934 3038
refl 31933
law 31952
subst 31951 113 17 4021 31953
subst 31935 31936 31916 31950 31954
+ 2464 112
+ 64 31956
+ 1 31957
= 1 31934
* 7975 6300
+ 5 127
* 31961 7954
= 31962 1
+ 1 64
+ 31964 31956
+ 29795 1
+ 5 20837
= 31966 31967
spec 22 64 27154
spec 31968 31956 31969
* 1 6300
* 112 6300
+ 31971 31972
* 5 7954
* 127 7954
+ 31974 31975
= 31976 1
+ 31964 31972
+ 29795 31975
= 31979 31966
= 31975 1
+ 112 2464
spec 4077 2464 4078
+ 27954 148
* 127 51
+ 31985 146
= 31986 1
+ 112 148
+ 127 146
= 31989 128
refl 31988
law 31991
subst 31990 148 2464 10696 31992
= 31986 10700
spec 53 112 4021
refl 31984
law 31996
subst 31994 27954 112 31995 31997
subst 31987 31988 31982 31993 31998
* 127 231
+ 31985 9116
= 32000 32001
spec 29870 51 29871
spec 32002 5 32003
subst 31981 31984 31982 31999 32004
subst 31981 31982 31956 31983 32005
refl 31978
law 32007
subst 31980 31972 31956 32006 32008
+ 1 31975
= 31976 32010
= 31974 1
+ 52 64
+ 9131 6309
= 32014 6311
refl 32013
law 32016
subst 32015 52 1 9569 32017
spec 9575 5 9577
subst 32012 32013 31964 32018 32019
refl 31973
law 32021
subst 32011 31971 31964 32020 32022
subst 31977 31978 31965 32009 32023
* 31961 1
+ 59 9116
= 32025 32026
spec 79 112 27267
spec 32027 6300 32028
subst 31963 31973 31965 32024 32029
subst 31963 31965 31958 31970 32030
* 7975 6
* 31961 168
= 32033 32025
refl 32032
law 32035
subst 32034 6 6300 29575 32036
spec 4077 1 4078
subst 31951 113 7975 32038 31953
subst 31935 32032 31960 32037 32039
subst 31935 31960 31958 32031 32040
subst 31959 31933 31958 32041 31953
+ 31956 31964
+ 15192 127
+ 32044 29795
= 32045 1
+ 64 112
+ 1 32047
+ 2464 32048
+ 6309 127
+ 5 32050
+ 15192 32051
= 32052 1
+ 2464 32047
+ 1 32054
+ 15192 32050
+ 5 32056
= 32057 8
+ 15192 20837
+ 6309 15193
= 32059 32060
spec 29974 64 29975
spec 32061 112 32062
refl 32055
law 32064
subst 32058 32054 31957 32063 32065
spec 29974 1 29975
spec 29026 32047 32067
subst 32053 32055 31958 32066 32068
+ 112 31964
+ 2464 32070
+ 127 29795
+ 15192 32072
= 32073 15193
= 32072 1
+ 112 64
+ 1 32076
+ 127 6309
+ 5 32078
= 32079 8
spec 4077 64 4078
refl 32077
law 32082
subst 32080 32076 32047 32081 32083
spec 27579 64 27580
subst 32075 32077 32048 32084 32085
refl 32071
law 32087
subst 32074 32070 32048 32086 32088
+ 32044 1
+ 15192 128
= 32090 32091
+ 869 5
+ 32093 1
= 32094 29970
all 32095
spec 23 2464 4021
spec 32096 112 32097
spec 32092 31964 32098
subst 32046 32071 32049 32089 32099
subst 32046 32049 31958 32069 32100
+ 31956 30707
+ 32044 31397
= 32103 32090
= 31397 1
= 31397 59
subst 32106 6 6300 29575 31909
subst 32105 31971 31964 32020 32107
refl 32102
law 32109
subst 32104 30707 31964 32108 32110
= 31931 31918
= 31930 1
= 31930 9116
subst 32114 6 6300 29575 31948
subst 32113 31972 31956 32006 32115
refl 31915
law 32117
subst 32112 31855 31956 32116 32118
subst 31932 32102 32043 32111 32119
subst 31932 32043 31958 32101 32120
subst 31932 31958 31933 32042 32121
subst 31932 31933 31916 31955 32122
mp 31917 31929 32123
mp 31889 31914 32124
mp 15710 4021 32125
intro 32126
gen 32127
mp 116 4021 32128
intro 32129
dne 32130
intro 32131
intro 32132
gen 32133
gen 32134
gen 32135
mp 227 31888 32136
intro 32137
+ 5 193
= 32139 0
= 193 0
imp 32140 32141
imp 217 32142
all 32143
= 6338 0
imp 32145 1000
ind 217
mp 32146 32147 23009
= 9 0
nz 8
law 32150
s 18
= 32152 1
+ 17 6
= 1 32154
addS 5 1
law 32156
refl 32139
law 32158
subst 32155 32139 9 32157 32159
subst 32153 32139 0 4021 32160
mp 32149 32151 32161
intro 32162
dne 32163
intro 32164
intro 32165
gen 32166
mp 32144 32148 32167
gen 32168
mp 219 32138 32169
intro 32170
spec 23686 1 23687
mp 108 32172 4021
mp 187 32173 4021
mp 186 23015 32174
mp 204 32175 4021
mp 18222 23011 32176
intro 32177
dne 32178
intro 32179
intro 32180
gen 32181
gen 32182
mp 215 32171 32183
intro 32184
spec 1873 1 4021
= 17525 1
= 1 133
refl 135
law 32189
subst 32188 135 17 4021 32190
subst 5617 17 135 32191 5983
= 17525 128
+ 51 7975
+ 112 193
+ 127 6
= 1 32196
= 32196 1
+ 112 231
+ 127 6300
= 32200 1
+ 51 113
+ 51 9691
= 32203 231
refl 32202
law 32205
subst 32204 113 7975 32038 32206
spec 7964 1 7970
subst 32201 32202 32194 32207 32208
= 32196 128
refl 32195
law 32211
subst 32210 193 231 6354 32212
subst 32198 32199 32194 32209 32213
subst 32197 32195 32194 32214 32212
+ 4074 1
+ 7338 5
= 32217 1
+ 7338 1
= 32219 7963
spec 12157 112 12158
spec 32220 1 32221
subst 32218 32202 32194 32207 32222
= 17525 13
refl 737
law 32225
subst 32224 373 4074 4097 32226
subst 32187 32216 32194 32223 32227
subst 32187 32194 32195 32215 32228
subst 32193 193 5 30262 32229
subst 32187 135 17 32192 32230
mp 1838 32186 32231
intro 32232
mp 1875 4021 32233
intro 32234
gen 32235
mp 196 16770 32236
intro 32237
dne 32238
mp 1841 4021 32239
intro 32240
= 112 113
subst 32242 0 1 16757 13475
subst 6281 25 5 4021 32243
mp 37 4021 32244
intro 32245
dne 32246
mp 1841 4021 32247
intro 32248
mp 192 32241 32249
intro 32250
dne 32251
mp 1841 4021 32252
intro 32253
gen 32254
mp 107 4021 32255
intro 32256
dne 32257
intro 32258
intro 32259
gen 32260
gen 32261
mp 211 32185 32262
intro 32263
imp 1424 17371
all 32265
imp 206 32266
all 32267
imp 97 89
imp 32269 16691
all 32270
ind 206
mp 97 4021 16721
intro 32273
dne 32274
intro 32275
gen 32276
mp 32271 32272 32277
spec 175 1 4021
spec 174 17 32279
spec 31850 1 4021
= 634 6
imp 32282 89
all 32283
imp 32284 89
imp 707 32285
spec 175 17 4021
spec 32286 1 32287
mp 121 32288 4021
subst 4173 193 5 30262 32289
mp 1841 4021 32290
intro 32291
mp 362 32281 32292
mp 354 32280 32293
subst 31384 193 5 30262 32294
mp 16579 4021 32295
intro 32296
gen 32297
mp 196 16770 32298
intro 32299
dne 32300
mp 17371 4021 32301
intro 32302
spec 97 6 4021
subst 17427 0 1 16757 32304
mp 17371 4021 32305
intro 32306
mp 192 32303 32307
intro 32308
dne 32309
intro 32310
gen 32311
intro 32312
gen 32313
mp 32268 32278 32314
mp 207 32264 32315
intro 32316
imp 32141 89
= 6 193
imp 32319 89
all 32320
imp 32321 89
imp 32318 32322
imp 198 32323
all 32324
imp 1000 89
= 0 193
imp 32327 89
all 32328
imp 32329 89
imp 32326 32330
ind 198
mp 1000 4021 16724
intro 32333
dne 32334
intro 32335
mp 32331 32332 32336
= 193 193
spec 32320 1 4021
refl 193
law 32340
mp 32338 32339 32341
intro 32342
intro 32343
intro 32344
gen 32345
mp 32325 32337 32346
mp 199 32317 32347
intro 32348
spec 110 1 4021
spec 109 5 32350
subst 13106 5 1 4021 13145
mp 6069 32351 32352
mp 204 23016 32353
mp 18222 23011 32354
intro 32355
intro 32356
gen 32357
gen 32358
mp 190 32349 32359
intro 32360
nz 1
law 32362
= 32139 6340
+ 1 6
= 32365 6338
= 6 0
imp 32366 32367
+ 1 168
= 32369 13
= 168 5
imp 32370 32371
all 32372
spec 46 193 4021
spec 32373 0 32374
spec 32368 5 32375
= 32154 1
= 1 7981
refl 6340
law 32379
subst 32378 6340 5 18449 32380
subst 29546 5 6340 32381 4021
+ 17 6300
= 32383 1
+ 17 231
= 32385 29555
spec 27420 51 27421
spec 32386 1 32387
subst 32384 12155 29543 29553 32388
= 32154 25
subst 32390 193 231 6354 32159
subst 32377 28532 29543 32389 32391
subst 32377 29543 7 29580 32392
subst 32377 7 6340 32382 32393
mp 32364 32376 32394
mp 32141 32363 32395
mp 89 4021 32396
intro 32397
gen 32398
mp 179 4021 32399
intro 32400
dne 32401
intro 32402
gen 32403
mp 182 32361 32404
intro 32405
spec 31654 1 4021
= 15053 193
subst 14448 25 5 4021 14456
subst 13106 5 25 32409 13145
= 15053 1
+ 51 42
s 25
= 1 15054
= 15054 1
+ 42 51
+ 5 112
+ 32417 51
= 32418 1
+ 1 7954
spec 28533 17 28535
+ 1 3163
+ 5 3049
= 32423 8
refl 32422
law 32425
subst 32424 3163 7954 7978 32426
+ 32417 1
= 32428 27418
spec 22 17 27154
spec 32429 51 32430
subst 32419 32422 32420 32427 32431
subst 32419 32420 32412 32421 32432
s 42
= 1 32418
+ 42 0
s 32436
+ 32417 0
s 32438
= 32439 193
add0 42
law 32441
refl 32437
law 32443
subst 32440 32436 42 32442 32444
addS 42 0
law 32446
subst 32419 32437 32434 32445 32447
refl 32416
law 32449
subst 32435 32416 32434 32448 32450
= 15054 193
spec 7976 1 7977
refl 32413
law 32454
subst 32452 25 42 32453 32455
subst 32415 32434 32416 32451 32456
subst 32415 32416 32412 32433 32457
subst 32414 32413 32412 32458 32455
+ 4074 5
= 32460 1
+ 51 135
= 32462 231
refl 29555
law 32464
subst 32463 25 42 32453 32465
= 32216 32202
spec 12157 17 12158
spec 32467 1 32468
subst 32461 29555 32412 32466 32469
= 15053 13
refl 169
law 32472
subst 32471 168 7954 7995 32473
subst 32411 29554 32412 32470 32474
subst 32411 32412 32413 32459 32475
subst 32408 25 5 32410 32476
mp 170 32407 32477
intro 32478
mp 31656 4021 32479
intro 32480
gen 32481
mp 107 4021 32482
intro 32483
dne 32484
intro 32485
gen 32486
gen 32487
mp 176 32406 32488
intro 32489
spec 130 1 4021
+ 113 5
= 32492 18
= 19643 113
= 9691 112
imp 32494 32495
= 24790 8
= 13442 5
imp 32497 32498
all 32499
spec 40 113 4021
spec 32500 17 32501
spec 32496 5 32502
+ 9691 17
= 32504 1
+ 1 32417
+ 133 5
= 1 32507
= 32507 1
+ 17 127
+ 32510 5
= 32511 1
+ 5 7975
spec 32 112 27436
+ 17 9691
= 32515 25
refl 27418
law 32517
subst 32516 113 7975 32038 32518
+ 32510 1
+ 17 128
= 32520 32521
spec 27113 112 27114
spec 32522 1 32523
subst 32512 27418 32513 32519 32524
subst 32512 32513 32506 32514 32525
= 32507 13
spec 4077 5 4078
refl 159
law 32529
subst 32527 135 32417 32528 32530
subst 32509 32428 32506 32526 32531
subst 32508 159 32506 32532 32530
+ 7975 5
+ 31961 17
= 32535 1
+ 1 135
+ 5 133
= 32538 8
refl 32537
law 32540
subst 32539 135 32417 32528 32541
+ 31961 1
= 32543 27578
spec 22 112 27154
spec 32544 5 32545
subst 32536 32537 32506 32542 32546
= 32504 42
refl 32492
law 32549
subst 32548 113 7975 32038 32550
subst 32505 32534 32506 32547 32551
subst 32505 32506 159 32533 32552
subst 32505 159 18 4021 32553
mp 32493 32503 32554
mp 114 32491 32555
intro 32556
mp 132 4021 32557
intro 32558
gen 32559
mp 162 4021 32560
intro 32561
dne 32562
intro 32563
gen 32564
gen 32565
gen 32566
mp 167 32490 32567
intro 32568
= 15276 146
imp 32570 89
all 32571
imp 32572 89
= 15288 15122
imp 32574 89
all 32575
imp 32576 89
+ 2464 9116
+ 15122 32578
= 32579 146
spec 32575 32578 4021
+ 15192 64
+ 15140 32582
= 32583 2401
= 1 7908
refl 547
law 32586
subst 32585 547 127 4021 32587
subst 22053 127 547 32588 22158
* 7908 5
+ 15192 32590
+ 15140 32591
* 7908 1
= 32592 32593
= 1 9691
refl 113
law 32596
subst 32595 113 17 4021 32597
subst 5617 17 113 32598 5983
= 32592 1
+ 2464 869
+ 9561 32601
+ 64 32602
* 547 113
* 7908 9691
= 1 32605
= 32605 1
+ 5 274
* 32608 7975
+ 17 584
* 32610 31961
= 32611 1
+ 64 2464
+ 9561 869
+ 32613 32614
+ 6309 15192
+ 2327 15383
+ 32616 32617
= 32618 1
+ 2464 32614
+ 64 32620
+ 15192 32617
+ 6309 32622
= 32623 20837
+ 15192 27085
+ 2327 15193
= 32625 32626
spec 29974 9561 29975
spec 32627 869 32628
refl 32621
law 32630
subst 32624 32620 32602 32629 32631
+ 32616 1
= 32633 32060
spec 21696 2464 21697
spec 32634 32614 32635
subst 32619 32621 32603 32632 32636
* 5 7975
* 274 7975
+ 32638 32639
* 17 31961
* 584 31961
+ 32641 32642
= 32643 1
+ 32613 32639
+ 32616 32642
= 32646 32633
= 32642 1
+ 9664 15122
+ 9196 15140
= 32650 1
+ 9561 15122
+ 2327 15140
= 32653 27085
refl 32652
law 32655
subst 32654 15122 869 20597 32656
+ 1 15140
= 32650 32658
refl 32649
law 32660
subst 32659 9664 9561 9668 32661
subst 32651 32652 32614 32657 32662
* 584 8
+ 9196 4828
= 32664 32665
spec 11104 1 11105
spec 32666 112 32667
subst 32648 32649 32614 32663 32668
refl 32645
law 32670
subst 32647 32639 32614 32669 32671
+ 1 32642
= 32643 32673
= 32641 1
+ 59 2464
+ 69 15192
= 32677 15194
refl 32676
law 32679
subst 32678 59 64 20847 32680
spec 72 112 21230
subst 32675 32676 32613 32681 32682
refl 32640
law 32684
subst 32674 32638 32613 32683 32685
subst 32644 32645 32615 32672 32686
* 32610 1
+ 70 4828
= 32688 32689
spec 20880 274 20881
spec 32690 7975 32691
subst 32612 32640 32615 32687 32692
subst 32612 32615 32603 32637 32693
* 32608 113
* 32610 9691
= 32696 32688
refl 32695
law 32698
subst 32697 113 7975 32038 32699
* 1 9691
= 32605 32701
spec 5183 5 5184
refl 32604
law 32704
subst 32702 547 32608 32703 32705
subst 32607 32695 32609 32700 32706
subst 32607 32609 32603 32694 32707
subst 32606 32604 32603 32708 32705
+ 9561 2464
+ 64 32710
+ 869 32711
+ 2327 15192
+ 6309 32713
+ 15383 32714
= 32715 1
+ 869 32710
+ 64 32717
+ 15383 32713
+ 6309 32719
= 32720 20837
= 32719 1
+ 869 2464
+ 9561 32723
+ 15383 15192
+ 2327 32725
= 32726 27085
+ 15383 1
+ 1 15383
= 32728 32729
spec 15 869 4021
spec 32730 2464 32731
refl 32724
law 32733
subst 32727 32723 32601 32732 32734
+ 15383 27085
+ 2327 32728
= 32736 32737
+ 10890 8
+ 10890 1
+ 5 32740
= 32739 32741
all 32742
spec 34 869 4021
spec 32743 9561 32744
spec 32738 2464 32745
subst 32722 32724 32602 32735 32746
refl 32718
law 32748
subst 32721 32717 32602 32747 32749
+ 15383 20837
+ 6309 32728
= 32751 32752
spec 32743 64 32744
spec 32753 32710 32754
subst 32716 32718 32603 32750 32755
* 547 1
+ 2464 32757
+ 869 32758
+ 15383 32591
= 32760 32728
= 32591 1
+ 64 9561
+ 2464 32763
+ 6309 2327
+ 15192 32765
= 32766 1
+ 2464 9561
+ 64 32768
+ 15192 2327
+ 6309 32770
= 32771 20837
spec 15195 9561 15196
refl 32769
law 32774
subst 32772 32768 32710 32773 32775
spec 32061 9561 32062
subst 32767 32769 32711 32776 32777
= 32591 15193
= 32590 1
* 32608 1
* 32610 5
= 32782 1
+ 59 9664
+ 69 9196
= 32785 1
+ 64 9664
+ 6309 9196
= 32788 20837
refl 32787
law 32790
subst 32789 9664 9561 9668 32791
= 32785 21244
refl 32784
law 32794
subst 32793 59 64 20847 32795
subst 32786 32787 32763 32792 32796
spec 32690 1 32691
subst 32783 32784 32763 32797 32798
= 32590 64
refl 32757
law 32801
subst 32800 547 32608 32703 32802
subst 32780 32781 32763 32799 32803
refl 32758
law 32805
subst 32779 32757 32763 32804 32806
subst 32762 32764 32711 32778 32807
refl 32759
law 32809
subst 32761 32758 32711 32808 32810
+ 1 32591
= 32592 32812
+ 15122 32758
refl 32814
law 32815
subst 32813 15122 869 20597 32816
subst 32600 32759 32712 32811 32817
subst 32600 32712 32603 32756 32818
subst 32600 32603 32604 32709 32819
subst 32594 113 17 32599 32820
subst 32584 547 127 32589 32821
mp 32580 32581 32822
intro 32823
mp 32577 4021 32824
intro 32825
gen 32826
mp 116 4021 32827
intro 32828
dne 32829
mp 32573 4021 32830
intro 32831
gen 32832
mp 131 4021 32833
intro 32834
dne 32835
intro 32836
intro 32837
gen 32838
gen 32839
gen 32840
gen 32841
mp 158 32569 32842
intro 32843
+ 1143 1
= 32845 133
imp 32846 89
all 32847
imp 32848 89
+ 15039 1
= 32850 1143
imp 32851 89
all 32852
imp 32853 89
+ 1143 8
= 32855 133
spec 32852 8 4021
+ 15039 18
= 32858 7975
+ 7908 1
= 32858 32860
= 32858 1
+ 112 274
+ 5 32863
+ 1 32864
+ 547 113
+ 7908 9691
= 1 32867
= 32867 1
+ 32608 7975
+ 32610 31961
= 32871 1
+ 1 32863
+ 5 32873
spec 32 32863 27436
+ 274 7975
+ 5 32876
+ 584 31961
+ 17 32878
= 32879 25
= 32878 1
+ 1 1143
+ 5 15039
= 32883 8
spec 5183 112 5184
refl 32882
law 32886
subst 32884 1143 32863 32885 32887
spec 19320 1 19321
spec 7354 112 32889
subst 32881 32882 32873 32888 32890
refl 32877
law 32892
subst 32880 32876 32873 32891 32893
+ 32610 1
+ 17 1214
= 32895 32896
spec 27113 274 27114
spec 32897 7975 32898
subst 32872 32877 32874 32894 32899
subst 32872 32874 32865 32875 32900
+ 32608 113
+ 32610 9691
= 32903 32895
refl 32902
law 32905
subst 32904 113 7975 32038 32906
+ 1 9691
= 32867 32908
refl 32866
law 32910
subst 32909 547 32608 32703 32911
subst 32869 32902 32870 32907 32912
subst 32869 32870 32865 32901 32913
subst 32868 32866 32865 32914 32911
+ 32863 13
+ 127 584
+ 32917 27163
= 32918 1
+ 1 32608
+ 112 32920
+ 5 32610
+ 127 32922
= 32923 1
+ 112 32608
+ 1 32925
+ 127 32610
+ 5 32927
= 32928 8
+ 127 25
= 32930 32521
spec 7968 5 7969
spec 32931 274 32932
refl 32926
law 32934
subst 32929 32925 32864 32933 32935
spec 27579 32608 27580
subst 32924 32926 32865 32936 32937
+ 274 13
+ 112 32939
+ 584 27163
+ 127 32941
= 32942 128
= 32941 1
+ 1 547
+ 5 7908
= 32946 8
refl 32945
law 32948
subst 32947 547 32608 32703 32949
spec 7354 5 32889
subst 32944 32945 32920 32950 32951
refl 32940
law 32953
subst 32943 32939 32920 32952 32954
+ 32917 1
+ 127 1214
= 32956 32957
+ 547 1
= 32959 7965
all 32960
spec 23 112 4021
spec 32961 274 32962
spec 32958 13 32963
subst 32919 32940 32921 32955 32964
subst 32919 32921 32865 32938 32965
+ 32863 8
+ 32917 18
= 32968 32956
refl 32967
law 32970
subst 32969 8 13 27378 32971
+ 1 18
= 32858 32973
refl 32855
law 32975
subst 32974 1143 32863 32885 32976
subst 32862 32967 32916 32972 32977
subst 32862 32916 32865 32966 32978
subst 32862 32865 32866 32915 32979
subst 32861 113 17 32599 32980
subst 32859 547 127 32589 32981
mp 32856 32857 32982
intro 32983
mp 32854 4021 32984
intro 32985
gen 32986
mp 116 4021 32987
intro 32988
dne 32989
mp 32849 4021 32990
intro 32991
gen 32992
mp 131 4021 32993
intro 32994
dne 32995
intro 32996
intro 32997
gen 32998
gen 32999
gen 33000
gen 33001
mp 145 32844 33002
intro 33003
= 19644 17
spec 2908 8 4021
+ 274 18
= 33007 1
= 33007 13
= 1 13442
subst 33010 9691 112 4021 24909
subst 8609 112 9691 33011 9042
+ 1 31961
+ 13442 5
= 1 33014
= 33014 1
+ 25077 5
= 33017 1
+ 5 4076
spec 32 127 27436
+ 17 547
= 33021 25
spec 7343 1 7344
refl 27578
law 33024
subst 33022 128 4076 33023 33025
+ 25077 1
+ 17 2248
= 33027 33028
spec 27113 127 27114
spec 33029 1 33030
subst 33018 27578 33019 33026 33031
subst 33018 33019 33013 33020 33032
= 33014 13
spec 7343 5 7344
refl 19643
law 33036
subst 33034 9691 31961 33035 33037
subst 33016 32543 33013 33033 33038
subst 33015 19643 33013 33039 33037
+ 127 13
+ 274 27163
= 33042 1
+ 5 13442
= 33044 8
refl 32908
law 33046
subst 33045 9691 31961 33035 33047
spec 7355 1 7356
spec 7967 5 33049
subst 33043 32908 33013 33048 33050
= 33007 2248
refl 19644
law 33053
subst 33052 8 13 27378 33054
subst 33008 33041 33013 33051 33055
subst 33008 33013 19643 33040 33056
subst 33009 9691 112 33012 33057
subst 33008 113 17 32599 33058
mp 33005 33006 33059
intro 33060
mp 2910 4021 33061
intro 33062
gen 33063
mp 116 4021 33064
intro 33065
dne 33066
mp 13256 4021 33067
intro 33068
gen 33069
mp 116 4021 33070
intro 33071
dne 33072
intro 33073
intro 33074
gen 33075
gen 33076
gen 33077
mp 126 33004 33078
intro 33079
spec 106 0 4021
= 7981 1
subst 33082 5 1 4021 18449
mp 23060 33081 33083
intro 33084
intro 33085
gen 33086
gen 33087
mp 111 33080 33088
intro 33089
= 6282 193
spec 100 51 4021
= 1 6
subst 33093 193 231 6354 32341
subst 6337 231 193 33094 6328
mp 33091 33092 33095
intro 33096
gen 33097
mp 103 33090 33098
intro 33099
spec 95 1 4021
spec 3 1 4021
mp 3 33101 33102
intro 33103
gen 33104
mp 98 33100 33105
intro 33106
= 6338 1
spec 90 0 4021
mp 33108 33109 6344
intro 33110
gen 33111
mp 93 33107 33112
intro 33113
* 69 193
* 17 221
= 33115 33116
imp 84 33117
all 33118
* 5 8022
= 1110 33120
ind 84
* 69 0
= 33123 1
* 5 0
* 17 0
= 33126 70
= 1 33125
refl 8022
law 33129
subst 33128 8022 0 8024 33130
refl 33125
law 33132
subst 33127 0 8022 33131 33133
= 1 33126
mul0 5
law 33136
subst 33135 33125 0 33137 33133
subst 10770 33125 33120 33134 33138
mul0 59
law 33140
subst 33124 0 33120 33139 33141
mp 33121 33122 33142
* 421 6
= 33144 1
+ 82 69
* 421 5
+ 33147 421
= 33148 1
+ 83 69
+ 30185 421
= 33151 1
+ 59 5
* 17 33153
+ 69 17
* 112 33155
= 33156 328
= 1 31936
mulS 5 1
law 33159
refl 221
law 33161
subst 33158 221 33153 33160 33162
refl 33154
law 33164
subst 33157 33153 221 33163 33165
= 1 33156
+ 69 1
* 112 33168
+ 30185 328
= 33169 33170
spec 9119 59 9120
spec 33171 5 33172
subst 33167 33154 33150 33173 33165
subst 33152 33154 33116 33166 33174
= 33148 29357
refl 33146
law 33177
subst 33176 82 83 4021 33178
subst 33149 33150 33116 33175 33179
mulS 69 1
law 33181
subst 33145 33146 33116 33180 33182
intro 33183
gen 33184
mp 33119 33143 33185
gen 33186
gen 33187
mp 87 33114 33188
intro 33189
* 2157 5
= 33191 1
* 1 18
* 5 2157
= 33194 1
+ 6286 64
+ 2464 6309
= 33197 1
+ 70 64
+ 148 6309
+ 148 1
= 33200 33201
spec 66 1 4021
spec 65 5 33203
refl 33199
law 33205
subst 33202 64 59 33204 33206
= 33197 6311
spec 65 17 33203
refl 33196
law 33210
subst 33208 6286 70 33209 33211
subst 33198 33199 77 33207 33212
* 5 113
+ 2464 59
= 33214 33215
spec 73 17 9576
spec 33216 5 33217
subst 33195 33196 77 33213 33218
* 1 2157
= 3576 33220
spec 66 18 4021
spec 33221 1 33222
subst 33192 33193 77 33219 33223
gen 33224
gen 33225
gen 33226
mp 81 33190 33227
intro 33228
* 17 32139
+ 69 220
= 33230 33231
imp 72 33232
all 33233
* 5 6338
+ 59 33125
= 33235 33236
ind 72
* 17 6340
= 33239 1
= 69 1
+ 59 0
+ 69 0
= 33243 33168
refl 33242
law 33245
subst 33244 0 33125 33138 33246
= 1 33243
add0 59
law 33249
subst 33248 33242 59 33250 33246
subst 33241 33242 33236 33247 33251
= 33239 70
refl 33235
law 33254
subst 33253 6338 1 6344 33255
subst 33240 59 33236 33252 33256
mp 33237 33238 33257
* 112 32154
= 33259 1
* 17 9
* 112 32152
= 33262 1
+ 68 17
* 112 18
+ 33265 112
= 33266 1
+ 71 17
+ 421 148
+ 33269 112
= 33270 1
+ 70 17
+ 69 33272
+ 148 112
+ 421 33274
+ 421 1
= 33275 33276
mulS 17 1
law 33278
subst 31856 220 33272 33279 31858
refl 33273
law 33281
subst 33277 33272 220 33280 33282
+ 33269 1
+ 421 33201
= 33284 33285
+ 13918 5
+ 33287 1
+ 13918 8
= 33288 33289
all 33290
spec 23 69 4021
spec 33291 70 33292
spec 33286 17 33293
subst 33271 33273 33231 33283 33294
= 33266 7975
refl 33264
law 33297
subst 33296 68 71 4021 33298
subst 33267 33268 33231 33295 33299
mulS 17 8
law 33301
subst 33263 33264 33231 33300 33302
= 33259 328
refl 33230
law 33305
subst 33304 32139 9 32157 33306
subst 33260 33261 33231 33303 33307
intro 33308
gen 33309
mp 33234 33258 33310
gen 33311
gen 33312
mp 75 33229 33313
intro 33314
= 221 6355
imp 65 33316
all 33317
= 8022 48
ind 65
= 33125 1
* 0 5
= 1 33322
refl 48
law 33324
subst 33323 48 0 7539 33325
subst 33321 0 48 33326 8024
mp 33319 33320 33327
= 31936 1
= 33155 1
= 1 6294
spec 62 1 4021
spec 61 5 33332
subst 33331 6355 6296 33333 6357
= 33155 42
refl 33153
law 33336
subst 33335 59 64 4021 33337
subst 33330 6296 6355 33334 33338
subst 33329 33153 6355 33339 33160
intro 33340
gen 33341
mp 33318 33328 33342
gen 33343
mp 67 33315 33344
intro 33345
* 6 193
+ 221 193
= 33347 33348
imp 61 33349
all 33350
+ 8022 0
= 31156 33352
ind 61
= 31160 1
+ 33125 0
= 1 33356
add0 8022
law 33358
refl 33352
law 33360
subst 33357 33352 8022 33359 33361
subst 10770 8022 33352 33362 33131
subst 33355 0 33352 33363 31164
mp 33353 33354 33364
* 168 6
= 33366 1
+ 909 168
= 33368 1
+ 60 6
+ 69 5
+ 33371 168
= 33372 1
+ 60 5
s 33374
+ 33371 17
s 33376
= 33377 1
+ 33153 1
s 33379
+ 33155 5
s 33381
= 33382 1
+ 33153 193
+ 33155 6
= 33385 32365
refl 33384
law 33387
subst 33386 33153 221 33163 33388
= 1 33385
addS 33153 1
law 33391
subst 33390 33384 33380 33392 33388
subst 33383 33384 33348 33389 33393
= 33377 193
+ 33371 1
+ 33168 5
= 33396 33397
+ 517 1
+ 33276 5
= 33399 33400
all 33401
spec 29 59 4021
spec 33402 1 33403
spec 33398 5 33404
refl 33375
law 33406
subst 33395 33374 33379 33405 33407
subst 33378 33380 33348 33394 33408
addS 60 5
law 33410
subst 33373 33375 33348 33409 33411
= 33368 32369
subst 33413 58 60 4021 31276
subst 33369 33370 33348 33412 33414
mulS 6 1
law 33416
subst 33367 31274 33348 33415 33417
intro 33418
gen 33419
mp 33351 33365 33420
gen 33421
mp 63 33346 33422
intro 33423
* 51 193
= 33425 193
imp 56 33426
all 33427
* 51 0
= 33429 0
ind 56
mul0 51
law 33432
mp 33430 33431 33433
* 51 6
= 33435 1
+ 55 51
+ 240 51
= 33438 1
+ 55 0
s 33440
+ 240 0
s 33442
= 33443 1
s 55
= 241 193
refl 33445
law 33447
subst 33446 55 1 4021 33448
= 33443 193
add0 55
law 33451
refl 33441
law 33453
subst 33450 33440 55 33452 33454
subst 33444 33445 193 33449 33455
addS 55 0
law 33457
subst 33439 33441 193 33456 33458
mulS 51 1
law 33460
subst 33436 33437 193 33459 33461
intro 33462
gen 33463
mp 33428 33434 33464
mp 57 33424 33465
intro 33466
= 9131 1
+ 8022 1
+ 33125 5
= 33470 1
= 33470 13
refl 33469
law 33473
subst 33472 8022 0 8024 33474
subst 33471 2 1 33102 33475
mulS 1 0
law 33477
subst 33468 33469 1 33476 33478
gen 33479
mp 54 33467 33480
intro 33481
* 0 193
= 33483 0
imp 49 33484
all 33485
* 0 0
= 33487 0
ind 49
mul0 0
law 33490
mp 33488 33489 33491
* 0 6
= 33493 1
+ 48 0
+ 33322 0
= 33496 1
add0 48
law 33498
subst 33497 48 0 4021 33499
mulS 0 1
law 33501
subst 33494 33495 0 33500 33502
intro 33503
gen 33504
mp 33486 33492 33505
mp 50 33482 33506
intro 33507
= 113 25
imp 33509 15710
= 128 8
imp 33511 31869
all 33512
spec 40 17 4021
spec 33513 5 33514
spec 33510 1 33515
= 32417 1
spec 14 5 6327
subst 33517 13 8 33518 4021
subst 8394 42 8 33519 32453
mp 36 33516 33520
intro 33521
gen 33522
gen 33523
gen 33524
mp 47 33508 33525
intro 33526
+ 17 193
= 33528 32139
imp 33529 37
imp 38 33530
all 33531
= 6340 6338
imp 33533 104
ind 38
subst 33082 6338 1 6344 4021
subst 6065 6340 1 33536 32381
intro 33537
mp 33534 33535 33538
= 32413 9
inj 25 8
law 33541
+ 112 6
= 33543 1
subst 33544 32139 9 32157 4021
= 1 33543
addS 17 1
law 33547
refl 33528
law 33549
subst 33546 33528 32413 33548 33550
subst 32415 33528 9 33545 33551
mp 33540 33542 33552
mp 36 4021 33553
intro 33554
intro 33555
gen 33556
mp 33532 33539 33557
gen 33558
gen 33559
mp 41 33527 33560
intro 33561
+ 112 18
= 33563 1
+ 2157 5
= 33565 1
+ 27163 1
+ 7950 1
= 33568 27829
spec 27113 17 27114
spec 33569 1 33570
= 33565 13
spec 7976 5 7977
refl 19
law 33574
subst 33572 18 27163 33573 33575
subst 33566 33567 31 33571 33576
= 1 33565
= 16476 27828
spec 19646 5 19647
spec 33579 1 33580
subst 33578 19 20 33581 33575
subst 33564 19 31 33577 33582
gen 33583
gen 33584
gen 33585
mp 35 33562 33586
intro 33587
+ 17 13
+ 135 17
= 1 33590
spec 19646 1 19647
spec 27112 5 33592
refl 26
law 33594
subst 33591 26 33589 33593 33595
= 33563 113
refl 20
law 33598
subst 33597 8 13 27378 33599
subst 33564 33589 26 33596 33600
subst 33566 20 26 33601 33581
gen 33602
gen 33603
gen 33604
mp 30 33588 33605
intro 33606
+ 18 193
+ 17 32139
= 33608 33609
imp 21 33610
all 33611
+ 8 0
+ 5 6338
= 33613 33614
ind 21
+ 18 0
= 33617 1
= 1 6340
refl 6338
law 33620
subst 33619 6338 1 6344 33621
subst 14439 1 6338 33622 18119
add0 8
law 33624
subst 33618 8 33614 33623 33625
mp 33615 33616 33626
+ 2157 6
= 33628 1
s 19
s 33565
= 33631 1
s 20
s 33563
= 33634 1
+ 17 9
+ 112 32152
= 33637 113
refl 33636
law 33639
subst 33638 9 32139 32160 33640
= 1 33637
addS 17 8
law 33643
subst 33642 33636 33633 33644 33640
subst 33635 33636 33609 33641 33645
= 33631 193
refl 33630
law 33648
subst 33647 19 20 4021 33649
subst 33632 33633 33609 33646 33650
addS 18 1
law 33652
subst 33629 33630 33609 33651 33653
intro 33654
gen 33655
mp 33612 33627 33656
gen 33657
gen 33658
mp 24 33607 33659
intro 33660
= 32139 29538
imp 14 33662
all 33663
= 6338 2
ind 14
= 1 22661
refl 2
law 33668
subst 33667 2 1 33102 33669
subst 23060 1 2 33670 6344
mp 33665 33666 33671
s 13
= 1 29541
spec 11 1 4021
spec 10 5 33675
subst 33674 29538 33673 33676 29586
= 32152 193
refl 9
law 33679
subst 33678 8 13 4021 33680
subst 32153 33673 29538 33677 33681
subst 32377 9 29538 33682 32157
intro 33683
gen 33684
mp 33664 33672 33685
gen 33686
mp 16 33661 33687
intro 33688
+ 6 193
s 32139
= 33690 33691
imp 10 33692
all 33693
+ 193 0
= 33695 6339
ind 10
+ 6 0
= 33698 1
subst 32319 1 6338 33622 32341
add0 193
law 33701
subst 33699 193 6339 33700 33702
mp 33696 33697 33703
+ 168 6
= 33705 1
s 7
s 29544
= 33708 1
s 9
s 32152
= 33711 193
refl 33710
law 33713
subst 33712 9 32139 32160 33714
= 33708 193
refl 33707
law 33717
subst 33716 7 9 4021 33718
subst 33709 33710 33691 33715 33719
addS 6 1
law 33721
subst 33706 33707 33691 33720 33722
intro 33723
gen 33724
mp 33694 33704 33725
gen 33726
mp 12 33689 33727
intro 33728
+ 0 193
= 33730 193
imp 3 33731
all 33732
+ 0 0
= 33734 0
ind 3
mp 33735 33736 18175
+ 0 6
= 33738 1
s 2
s 22661
= 33741 193
refl 33740
law 33743
subst 33742 2 1 4021 33744
addS 0 1
law 33746
subst 33739 33740 193 33745 33747
intro 33748
gen 33749
mp 33733 33737 33750
mp 4 33729 33751"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
