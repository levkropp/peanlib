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
v n5
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
v n2
= 17 0
imp 16 18
v n4
+ 20 3
= 21 1
imp 22 7
all 23
imp 24 7
imp 25 18
= 4 11
imp 27 7
all 28
imp 29 7
= 4 20
imp 31 7
all 32
imp 33 7
s 5
= 35 20
* 1 5
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 17 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 17
+ 52 3
v n6
= 53 54
imp 55 7
all 56
imp 57 7
+ 35 3
v n3
* 52 60
s 61
= 59 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 5
= 20 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
v n11
* 5 76
s 77
+ 78 3
s 52
* 80 60
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 20 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 58 96
all 97
all 98
s 60
+ 100 3
s 20
* 102 5
s 103
= 101 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 60
= 17 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 117 7
imp 99 118
imp 119 7
imp 120 7
imp 51 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
all 127
imp 128 7
= 59 54
imp 130 7
all 131
imp 132 7
+ 54 3
v n7
* 5 135
= 134 136
imp 137 7
all 138
imp 139 7
imp 140 7
imp 133 141
imp 142 7
imp 143 7
imp 129 144
imp 145 7
imp 146 7
imp 36 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 152 7
all 153
imp 154 7
imp 34 155
imp 30 156
imp 157 7
imp 26 158
imp 159 7
imp 160 7
imp 19 161
imp 162 7
+ 1 3
= 164 60
imp 165 7
all 166
imp 167 7
+ 1 5
= 169 17
imp 168 170
+ 60 3
= 172 1
imp 173 7
all 174
imp 175 7
= 5 0
imp 176 177
imp 178 7
imp 171 179
imp 180 7
v n9
* 5 182
s 183
+ 184 3
= 185 82
imp 186 7
all 187
imp 188 7
+ 87 183
= 20 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 189 195
imp 196 7
imp 75 197
imp 58 198
all 199
all 200
imp 201 118
imp 202 7
imp 203 7
imp 51 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
= 59 20
imp 213 7
all 214
imp 215 7
imp 212 216
imp 181 217
imp 163 218
all 219
all 220
all 221
imp 10 222
all 223
imp 10 224
all 225"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 51
+ 223 1
= 224 112
imp 225 89
all 226
imp 227 89
= 224 17
imp 229 89
all 230
imp 231 89
= 113 51
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 6 17
* 51 5
s 244
= 224 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n6
= 169 259
imp 260 89
all 261
imp 262 89
* 168 112
s 264
= 7 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 5
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n9
* 5 279
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 278 298
imp 263 299
all 300
all 301
s 112
+ 303 1
s 127
* 305 5
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 112
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 320 89
imp 302 321
imp 322 89
imp 323 89
imp 258 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 7 127
imp 333 89
all 334
imp 335 89
v n5
* 5 337
= 128 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
imp 332 346
imp 347 89
imp 348 89
imp 243 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 232 357
imp 228 358
imp 359 89
imp 242 360
imp 361 89
imp 362 89
imp 237 363
imp 364 89
imp 365 357
imp 232 366
imp 228 367
all 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 338
+ 396 1
= 397 285
imp 398 89
all 399
imp 400 89
+ 290 338
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 278 409
imp 395 410
all 411
all 412
imp 258 89
imp 413 414
imp 415 89
imp 416 89
imp 258 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 303
imp 482 89
all 483
imp 484 89
* 303 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 265 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 269 506
imp 507 89
imp 508 278
all 509
all 510
all 511
all 512
imp 278 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 337
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 337
s 558
* 559 5
* 303 337
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 219 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 303 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 303
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 337 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 337 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 337
imp 686 89
all 687
imp 688 89
* 168 259
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 278 546
all 730
all 731
all 732
all 733
+ 305 1
s 337
= 735 736
imp 737 89
all 738
imp 739 89
+ 306 112
= 741 337
* 305 1
+ 743 17
= 744 337
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 303
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 278 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 337 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 278
imp 263 853
all 854
all 855
imp 856 89
imp 320 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 279 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 337 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 285
imp 913 89
all 914
imp 915 89
+ 290 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 278 924
imp 263 925
all 926
all 927
imp 928 321
imp 929 89
imp 930 89
imp 258 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 259
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 337
s 948
+ 949 1
s 305
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 259
s 988
+ 989 1
= 990 285
imp 991 89
all 992
imp 993 89
+ 290 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 278 1002
imp 395 1003
all 1004
all 1005
= 304 245
imp 1007 89
all 1008
imp 1009 89
+ 250 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 258 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 304 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 258 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 285
imp 1066 89
all 1067
imp 1068 89
+ 290 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 278 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 304 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 258 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 258 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 259
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 299
all 1156
all 1157
* 337 112
s 1159
+ 1160 1
+ 259 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 258 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 332 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 299
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 258 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 299
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 258 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 337
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
imp 365 191
imp 241 1272
all 1273
all 1274
all 1275
imp 236 1272
all 1277
all 1278
all 1279
+ 337 1
= 1281 51
imp 1282 89
all 1283
imp 1284 89
= 17 0
imp 1285 1286
= 128 51
imp 1288 89
all 1289
imp 1290 89
imp 1291 1286
= 224 337
imp 1293 89
all 1294
imp 1295 89
= 224 127
imp 1297 89
all 1298
imp 1299 89
= 6 127
v n11
* 5 1302
s 1303
+ 1304 1
= 1305 285
imp 1306 89
all 1307
imp 1308 89
+ 290 1303
= 127 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 278 1317
imp 263 1318
all 1319
all 1320
imp 1321 321
imp 1322 89
imp 1323 89
imp 258 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
= 7 259
imp 1333 89
all 1334
imp 1335 89
+ 259 1
= 1337 910
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 1332 1345
imp 1346 89
imp 1347 89
imp 1301 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1300 1356
imp 1296 1357
imp 1358 89
imp 1292 1359
imp 1360 89
imp 1361 89
imp 1287 1362
imp 1363 89
imp 332 336
imp 892 1365
imp 1364 1366
all 1367
all 1368
all 1369
all 1370
all 1371
imp 332 807
imp 117 1373
imp 1364 1374
imp 1296 1375
all 1376
all 1377
all 1378
all 1379
all 1380
imp 336 892
imp 332 1382
imp 1364 1383
imp 1296 1384
all 1385
all 1386
all 1387
all 1388
all 1389
imp 365 376
imp 232 1391
imp 228 1392
all 1393
all 1394
all 1395
= 1337 51
imp 1397 89
all 1398
imp 1399 89
= 112 0
imp 1400 1401
imp 1285 1401
= 224 259
imp 1404 89
all 1405
imp 1406 89
= 6 337
v n12
* 5 1409
s 1410
+ 1411 1
= 1412 285
imp 1413 89
all 1414
imp 1415 89
+ 290 1410
= 127 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
imp 278 1424
imp 263 1425
all 1426
all 1427
imp 1428 321
imp 1429 89
imp 1430 89
imp 258 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
= 7 696
imp 1440 89
all 1441
imp 1442 89
+ 696 1
= 1444 1063
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 1439 1452
imp 1453 89
imp 1454 89
imp 1408 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1296 1463
imp 1407 1464
imp 1465 89
imp 1403 1466
imp 1467 89
imp 1468 89
imp 1402 1469
imp 1470 89
= 304 127
imp 1472 89
all 1473
imp 1474 89
v n10
* 5 1476
s 1477
+ 1478 1
= 1479 285
imp 1480 89
all 1481
imp 1482 89
+ 290 1477
= 127 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 278 1491
imp 1062 1492
all 1493
all 1494
imp 1495 1097
imp 1496 89
imp 1497 89
imp 258 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
= 7 337
imp 1507 89
all 1508
imp 1509 89
imp 1506 1510
imp 1475 1511
imp 1471 1512
= 1444 51
imp 1514 89
all 1515
imp 1516 89
= 127 0
imp 1517 1518
imp 1400 1518
= 224 696
imp 1521 89
all 1522
imp 1523 89
= 6 259
v n13
* 5 1526
s 1527
+ 1528 1
= 1529 285
imp 1530 89
all 1531
imp 1532 89
+ 290 1527
= 127 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 278 1541
imp 263 1542
all 1543
all 1544
imp 1545 321
imp 1546 89
imp 1547 89
imp 258 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 7 843
imp 1557 89
all 1558
imp 1559 89
+ 843 1
= 1561 280
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1556 1569
imp 1570 89
imp 1571 89
imp 1525 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1407 1580
imp 1524 1581
imp 1582 89
imp 1520 1583
imp 1584 89
imp 1585 89
imp 1519 1586
imp 1587 89
imp 1332 1336
imp 689 1589
imp 1588 1590
all 1591
= 1561 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1286
imp 1517 1286
= 224 843
imp 1599 89
all 1600
imp 1601 89
v n14
* 5 1603
s 1604
+ 1605 1
= 1606 285
imp 1607 89
all 1608
imp 1609 89
+ 290 1604
= 127 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 278 1618
imp 263 1619
all 1620
all 1621
imp 1622 321
imp 1623 89
imp 1624 89
imp 258 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 7 279
imp 1634 89
all 1635
imp 1636 89
+ 279 1
= 1638 1477
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 89
imp 1633 1646
imp 1647 89
imp 1648 89
imp 1301 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1524 1657
imp 1602 1658
imp 1659 89
imp 1598 1660
imp 1661 89
imp 1662 89
imp 1597 1663
imp 1664 89
imp 1439 1443
imp 892 1666
imp 1665 1667
all 1668
all 1669
= 1638 51
imp 1671 89
all 1672
imp 1673 89
imp 1674 1286
= 224 279
imp 1676 89
all 1677
imp 1678 89
v n15
* 5 1680
s 1681
+ 1682 1
= 1683 285
imp 1684 89
all 1685
imp 1686 89
+ 290 1681
= 127 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 278 1695
imp 263 1696
all 1697
all 1698
imp 1699 321
imp 1700 89
imp 1701 89
imp 258 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 1337 1303
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1336 1715
imp 1716 89
imp 1717 89
imp 1710 1718
imp 1719 89
imp 1720 89
imp 1301 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1300 1729
imp 1679 1730
imp 1731 89
imp 1292 1732
imp 1733 89
imp 1734 89
imp 1675 1735
imp 1736 89
imp 1556 336
imp 892 1738
imp 1737 1739
all 1740
all 1741
all 1742
hyp
spec 1371 127 1744
spec 1743 112 1745
spec 1670 17 1746
spec 1592 5 1747
spec 1513 1 1748
mp 1364 1749 1744
= 168 1
= 304 5
imp 1752 89
all 1753
imp 1754 89
imp 1751 1755
spec 110 6 1744
spec 1756 17 1757
+ 51 5
= 1759 17
imp 671 1760
= 5 0
imp 236 1762
imp 1763 89
imp 1761 1764
mp 1761 1744 1744
intro 1766
intro 1767
mp 1765 1744 1768
intro 1769
dne 1770
imp 1400 191
imp 1285 191
imp 243 1455
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1296 1781
imp 1407 1782
imp 1783 89
imp 1773 1784
imp 1785 89
imp 1786 89
imp 1772 1787
imp 1788 89
imp 1789 376
imp 1296 1790
imp 1407 1791
imp 1517 191
= 128 280
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 336 1798
imp 1799 89
imp 1800 89
imp 1556 1801
imp 1802 89
imp 1803 89
imp 243 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 232 1812
imp 1524 1813
imp 1814 89
imp 242 1815
imp 1816 89
imp 1817 89
imp 1793 1818
imp 1819 89
imp 1820 376
imp 232 1821
imp 1524 1822
all 1823
spec 1395 127 1744
spec 1824 112 1825
spec 1792 17 1826
mp 1296 1827 1744
mp 1300 1828 1744
mp 1364 1829 1744
mp 671 1771 1830
+ 5 51
= 25 42
spec 15 5 1744
spec 1833 51 1834
+ 17 51
= 1 1836
= 1836 1
+ 5 0
s 1839
+ 17 0
s 1841
= 1842 193
add0 5
law 1844
refl 1840
law 1846
subst 1843 1839 5 1845 1847
addS 5 0
law 1849
subst 1838 1840 6 1848 1850
refl 1832
law 1852
subst 1837 1832 6 1851 1853
subst 1751 1832 1759 1835 1854
subst 1751 1759 17 1831 1855
mp 243 1758 1856
mp 892 1750 1857
mp 332 1858 1744
intro 1859
intro 1860
intro 1861
gen 1862
gen 1863
gen 1864
intro 1865
gen 1866
intro 1867
gen 1868
intro 1869
imp 395 925
all 1871
all 1872
imp 1873 414
imp 1874 89
imp 1875 89
imp 258 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1291 1762
= 6 112
imp 263 1492
all 1887
all 1888
imp 1889 321
imp 1890 89
imp 1891 89
imp 258 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 1281 988
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1510 1905
imp 1906 89
imp 1907 89
imp 1900 1908
imp 1909 89
imp 1910 89
imp 1886 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 228 1919
imp 1300 1920
imp 1921 89
imp 1763 1922
imp 1923 89
imp 1924 89
imp 1885 1925
imp 1926 89
imp 395 1078
all 1928
all 1929
imp 1930 1019
imp 1931 89
imp 1932 89
imp 258 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 601 435
imp 1941 1942
imp 1927 1943
imp 1300 1944
imp 1400 1286
imp 1301 1455
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1296 1954
imp 1407 1955
imp 1956 89
imp 1287 1957
imp 1958 89
imp 1959 89
imp 1946 1960
imp 1961 89
imp 1510 892
imp 1900 1963
imp 1962 1964
imp 1407 1965
all 1966
all 1967
= 1337 280
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1336 1973
imp 1974 89
imp 1975 89
imp 1556 1976
imp 1977 89
imp 1978 89
imp 1301 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1300 1987
imp 1524 1988
imp 1989 89
imp 1292 1990
imp 1991 89
imp 1992 89
imp 1598 1993
imp 1994 89
imp 1332 1382
imp 1995 1996
imp 1524 1997
all 1998
all 1999
all 2000
spec 1389 17 1744
spec 2001 5 2002
spec 1968 1 2003
spec 1386 0 2004
spec 1945 51 2005
mp 228 2006 1744
mp 365 2007 1744
spec 425 17 1744
mp 1884 2008 2009
mp 232 2010 1744
intro 2011
intro 2012
intro 2013
gen 2014
gen 2015
gen 2016
mp 1396 1870 2017
intro 2018
imp 117 89
imp 807 89
imp 2021 336
spec 221 17 1744
spec 2022 5 2023
spec 181 1 1744
= 1281 5
imp 2026 89
all 2027
imp 2028 89
imp 2029 186
imp 689 2030
= 304 17
imp 2032 89
all 2033
imp 2034 89
imp 108 1755
imp 2035 2036
all 2037
spec 125 193 1744
spec 2038 112 2039
spec 2031 1 2040
mp 336 2041 1744
imp 1506 2029
imp 132 2043
imp 1471 2044
imp 1407 2045
= 1281 17
imp 2047 89
all 2048
imp 2049 89
= 1337 5
imp 2051 89
all 2052
imp 2053 89
imp 1332 2054
imp 2050 2055
imp 1588 2056
imp 1524 2057
all 2058
= 1444 5
imp 2060 89
all 2061
imp 2062 89
imp 1439 2063
imp 117 2064
imp 1665 2065
imp 1602 2066
all 2067
all 2068
imp 1556 807
imp 117 2070
imp 1737 2071
imp 1679 2072
all 2073
all 2074
all 2075
spec 1380 127 1744
spec 2076 112 2077
spec 2069 17 2078
spec 2059 5 2079
spec 2046 1 2080
mp 1296 2081 1744
mp 1364 2082 1744
mp 117 2083 1744
mp 332 2084 1744
mp 807 2042 2085
mp 180 2025 2086
intro 2087
mp 2020 2024 2088
intro 2089
intro 2090
intro 2091
intro 2092
gen 2093
gen 2094
gen 2095
gen 2096
gen 2097
mp 1390 2019 2098
intro 2099
imp 1291 89
imp 1789 1781
imp 1296 2102
imp 1407 2103
imp 1820 1812
imp 232 2105
imp 1524 2106
all 2107
spec 370 127 1744
spec 2108 112 2109
spec 2104 17 2110
mp 1296 2111 1744
imp 2029 89
imp 2113 1510
spec 221 112 1744
spec 2114 51 2115
mp 2101 2116 1744
mp 1300 2112 2117
mp 1364 2118 1744
= 1337 112
imp 2120 89
all 2121
imp 2122 89
+ 910 1
= 2124 112
imp 2125 89
all 2126
imp 2127 89
* 17 843
= 1444 2129
imp 2130 89
all 2131
imp 2132 89
+ 2129 1
= 2134 5
imp 2135 89
all 2136
imp 2137 89
imp 2138 2063
imp 2133 2139
= 1561 17
imp 2141 89
all 2142
imp 2143 89
= 1561 5
imp 2145 89
all 2146
imp 2147 89
imp 108 2148
imp 2144 2149
all 2150
* 1 259
spec 125 337 1744
spec 2151 2152 2153
spec 2140 17 2154
mp 1341 2155 1744
imp 1201 1318
all 2157
all 2158
+ 736 1
= 2160 1206
imp 2161 89
all 2162
imp 2163 89
+ 1211 337
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 2159 2173
imp 2174 89
imp 2175 89
imp 258 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 944 1318
all 2185
all 2186
* 112 279
s 2188
+ 2189 1
= 2190 953
imp 2191 89
all 2192
imp 2193 89
+ 958 2188
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 2187 2203
imp 2204 89
imp 2205 89
imp 258 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 169 127
imp 2215 89
all 2216
imp 2217 89
= 372 696
imp 2219 89
all 2220
imp 2221 89
= 372 843
imp 2223 89
all 2224
imp 2225 89
= 304 337
imp 2227 89
all 2228
imp 2229 89
s 696
= 169 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 1425
all 2236
all 2237
* 127 1476
s 2239
+ 2240 1
s 736
* 2242 5
s 2243
= 2241 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 2239
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
imp 2257 89
imp 2238 2258
imp 2259 89
imp 2260 89
imp 258 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 169 279
imp 2270 89
all 2271
imp 2272 89
imp 2273 1425
all 2274
all 2275
* 2231 5
s 2277
= 304 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 112
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 89
imp 2276 2292
imp 2293 89
imp 2294 89
imp 258 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 2138
imp 2269 2304
imp 2230 2305
imp 2226 2306
= 372 279
imp 2308 89
all 2309
imp 2310 89
= 735 259
imp 2312 89
all 2313
imp 2314 89
s 843
= 169 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 1542
all 2321
all 2322
s 940
* 2324 5
s 2325
= 735 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 127
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2323 2340
imp 2341 89
imp 2342 89
imp 258 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 169 1476
imp 2352 89
all 2353
imp 2354 89
imp 2355 1542
all 2356
all 2357
* 2316 5
s 2359
= 304 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 112
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 89
imp 2358 2374
imp 2375 89
imp 2376 89
imp 258 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 108
imp 2351 2386
imp 2315 2387
imp 2311 2388
all 2389
= 372 1476
imp 2391 89
all 2392
imp 2393 89
= 2160 112
imp 2395 89
all 2396
imp 2397 89
s 279
= 169 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 1619
all 2404
all 2405
s 2231
* 2407 5
s 2408
= 735 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 127
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
imp 2422 89
imp 2406 2423
imp 2424 89
imp 2425 89
imp 258 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 1062 1619
all 2435
all 2436
imp 2437 1097
imp 2438 89
imp 2439 89
imp 258 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 108
imp 2434 2449
imp 2398 2450
imp 2394 2451
all 2452
all 2453
= 372 1302
imp 2455 89
all 2456
imp 2457 89
imp 1201 1696
all 2459
all 2460
imp 2461 1220
imp 2462 89
imp 2463 89
imp 258 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 1062 1696
all 2473
all 2474
imp 2475 1097
imp 2476 89
imp 2477 89
imp 258 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 108
imp 2472 2487
imp 132 2488
imp 2458 2489
all 2490
all 2491
all 2492
spec 1270 259 1744
spec 2493 6 2494
spec 2454 112 2495
spec 2390 2152 2496
spec 2307 17 2497
= 372 223
imp 2499 89
all 2500
imp 2501 89
= 224 5
imp 2503 89
all 2504
imp 2505 89
imp 2506 376
imp 2502 2507
imp 108 376
imp 435 2509
all 2510
spec 125 51 1744
spec 2511 223 2512
spec 2508 259 2513
spec 102 51 1744
mp 2502 2514 2515
mp 1524 2516 1744
mp 2222 2498 2517
= 8 337
imp 2519 89
all 2520
imp 2521 89
= 1 168
refl 6
law 2524
subst 2523 6 127 1744 2525
subst 2522 127 6 2526 1744
mp 2218 2518 2527
imp 1062 1425
all 2529
all 2530
imp 2531 1097
imp 2532 89
imp 2533 89
imp 258 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
* 112 1476
s 2543
+ 2544 1
= 2545 2244
imp 2546 89
all 2547
imp 2548 89
+ 2249 2543
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 2238 2558
imp 2559 89
imp 2560 89
imp 258 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2542 2569
imp 944 1542
all 2571
all 2572
* 112 1302
s 2574
+ 2575 1
= 2576 953
imp 2577 89
all 2578
imp 2579 89
+ 958 2574
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 2573 2589
imp 2590 89
imp 2591 89
imp 258 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 1556 2600
all 2601
spec 981 259 1744
spec 2602 5 2603
spec 2570 1 2604
mp 1332 2605 1744
mp 2214 2528 2606
mp 2184 2607 1744
mp 2128 2156 2608
intro 2609
mp 1341 1744 1744
intro 2611
intro 2612
mp 1343 1744 2613
intro 2614
dne 2615
mp 1341 2610 2616
intro 2617
mp 1336 1744 1744
intro 2619
intro 2620
mp 1343 1744 2621
intro 2622
dne 2623
mp 1336 2618 2624
intro 2625
mp 1344 1744 1744
intro 2627
intro 2628
mp 1346 1744 2629
intro 2630
dne 2631
mp 1344 2626 2632
intro 2633
mp 1332 1744 1744
intro 2635
intro 2636
mp 1346 1744 2637
intro 2638
dne 2639
mp 1332 2634 2640
intro 2641
mp 1347 1744 1744
intro 2643
intro 2644
mp 1349 1744 2645
intro 2646
dne 2647
mp 1347 2642 2648
intro 2649
mp 1301 1744 1744
intro 2651
intro 2652
mp 1349 1744 2653
intro 2654
dne 2655
mp 1301 2650 2656
intro 2657
mp 1350 2658 1744
mp 2123 1744 2659
intro 2660
gen 2661
mp 1352 1744 2662
intro 2663
dne 2664
mp 2050 1744 2665
intro 2666
gen 2667
mp 1355 2119 2668
intro 2669
dne 2670
mp 807 1744 2671
intro 2672
imp 376 2029
imp 1285 2674
= 1337 17
imp 2676 89
all 2677
imp 2678 89
imp 108 2054
imp 2679 2680
all 2681
spec 125 112 1744
spec 2682 51 2683
spec 2675 1 2684
mp 1291 2685 1744
imp 1506 376
imp 1332 376
all 2688
spec 1257 127 1744
spec 2508 127 2513
mp 2502 2691 2515
mp 1296 2692 1744
mp 1262 2690 2693
spec 2689 5 2694
spec 2687 1 2695
mp 332 2696 1744
mp 376 2686 2697
mp 807 1744 2698
intro 2699
mp 2101 2673 2700
intro 2701
dne 2702
intro 2703
intro 2704
intro 2705
intro 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
mp 1381 2100 2712
intro 2713
imp 1285 89
= 304 259
imp 2716 89
all 2717
imp 2718 89
= 304 6
imp 2720 89
all 2721
imp 2722 89
= 735 168
imp 2724 89
all 2725
imp 2726 89
= 735 5
imp 2728 89
all 2729
imp 2730 89
imp 186 2731
imp 2727 2732
= 2160 17
imp 2734 89
all 2735
imp 2736 89
= 2160 5
imp 2738 89
all 2739
imp 2740 89
imp 108 2741
imp 2737 2742
all 2743
spec 125 168 1744
spec 2744 193 2745
spec 2733 337 2746
= 735 6
imp 2748 89
all 2749
imp 2750 89
imp 807 2751
spec 175 17 1744
spec 2752 1 2753
= 128 17
imp 2755 89
all 2756
imp 2757 89
= 1281 112
imp 2759 89
all 2760
imp 2761 89
+ 940 1
= 2763 2278
imp 2764 89
all 2765
imp 2766 89
+ 2283 259
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 2276 2776
imp 2777 89
imp 2778 89
imp 258 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2542 807
imp 2787 2788
imp 2762 2789
imp 2226 2790
= 1337 127
imp 2792 89
all 2793
imp 2794 89
= 735 2360
imp 2796 89
all 2797
imp 2798 89
+ 2365 127
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2807 89
imp 2358 2808
imp 2809 89
imp 2810 89
imp 258 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 1201 1542
all 2820
all 2821
= 304 1206
imp 2823 89
all 2824
imp 2825 89
+ 1211 112
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 2822 2835
imp 2836 89
imp 2837 89
imp 258 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 108
imp 2819 2847
imp 2795 2848
imp 2311 2849
all 2850
= 1444 112
imp 2852 89
all 2853
imp 2854 89
= 169 1302
imp 2856 89
all 2857
imp 2858 89
imp 2859 1619
all 2860
all 2861
* 2399 5
s 2863
= 735 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 2862 2878
imp 2879 89
imp 2880 89
imp 258 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 2449
imp 2855 2890
imp 2394 2891
all 2892
all 2893
spec 2493 112 2494
spec 2894 5 2895
spec 2851 17 2896
spec 2791 1 2897
mp 2222 2898 2517
= 2160 6
imp 2900 89
all 2901
imp 2902 89
imp 2903 2029
spec 458 112 1744
spec 2904 5 2905
subst 2741 127 6 2526 1744
mp 2727 2906 2907
mp 2758 2899 2908
mp 2184 2909 1744
mp 1332 2910 1744
mp 121 2754 2911
mp 2723 2747 2912
mp 1336 2913 1744
intro 2914
mp 1341 2915 2616
intro 2916
mp 1336 2917 2624
intro 2918
mp 1344 2919 2632
intro 2920
mp 1332 2921 2640
intro 2922
mp 1347 2923 2648
intro 2924
mp 1301 2925 2656
intro 2926
mp 1350 2927 1744
mp 2719 1744 2928
intro 2929
gen 2930
mp 1352 1744 2931
intro 2932
dne 2933
mp 689 1744 2934
intro 2935
gen 2936
mp 1355 2119 2937
intro 2938
dne 2939
intro 2940
imp 2054 89
imp 2942 1336
spec 221 127 1744
spec 2943 51 2944
mp 2715 2945 1744
mp 1296 2941 2946
mp 336 1744 2947
intro 2948
= 169 17
imp 2950 89
all 2951
imp 2952 89
spec 181 5 1744
imp 807 1755
imp 1475 2955
= 735 17
imp 2957 89
all 2958
imp 2959 89
imp 108 2731
imp 2960 2961
all 2962
spec 125 6 1744
spec 2963 17 2964
spec 2956 5 2965
mp 892 2966 1744
= 1 112
imp 1789 191
imp 1285 2969
imp 1820 191
imp 241 2971
all 2972
spec 1275 127 1744
spec 2973 112 2974
spec 2970 17 2975
mp 1291 2976 1744
mp 1364 2977 1744
refl 17
law 2979
subst 2968 17 0 2978 2980
spec 97 5 1744
subst 463 0 17 2981 2982
mp 117 2967 2983
mp 2953 2954 2984
intro 2985
dne 2986
mp 336 1744 2987
intro 2988
mp 2101 2949 2989
intro 2990
dne 2991
mp 336 1744 2992
intro 2993
imp 1400 2969
imp 1517 2971
all 2996
spec 1279 127 1744
spec 2997 112 2998
spec 2995 17 2999
mp 1285 3000 1744
mp 1364 3001 1744
subst 2968 17 0 3002 2980
subst 463 0 17 3003 2982
mp 117 2967 3004
mp 2953 2954 3005
intro 3006
dne 3007
mp 336 1744 3008
intro 3009
mp 2715 2994 3010
intro 3011
dne 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
gen 3018
gen 3019
gen 3020
mp 1372 2714 3021
intro 3022
mp 237 1744 1744
intro 3024
intro 3025
mp 364 1744 3026
intro 3027
dne 3028
mp 236 3029 1744
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
mp 1280 3023 3035
intro 3036
mp 362 1744 1744
intro 3038
intro 3039
mp 364 1744 3040
intro 3041
dne 3042
mp 242 1744 1744
intro 3044
intro 3045
mp 361 3043 3046
intro 3047
dne 3048
mp 241 3049 1744
intro 3050
intro 3051
gen 3052
gen 3053
gen 3054
mp 1276 3037 3055
intro 3056
= 444 5
imp 3058 89
all 3059
imp 3060 89
imp 192 121
imp 3061 3062
spec 390 5 1744
spec 3063 1 3064
= 1281 127
imp 3066 89
all 3067
imp 3068 89
imp 2273 1492
all 3070
all 3071
= 2160 2278
imp 3073 89
all 3074
imp 3075 89
+ 2283 337
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 3084 89
imp 3072 3085
imp 3086 89
imp 3087 89
imp 258 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 1201 1492
all 3097
all 3098
imp 3099 2835
imp 3100 89
imp 3101 89
imp 258 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 3061
imp 3096 3111
imp 3069 3112
= 1337 337
imp 3114 89
all 3115
imp 3116 89
imp 2355 1318
all 3118
all 3119
imp 3120 2808
imp 3121 89
imp 3122 89
imp 258 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 2273 1318
all 3132
all 3133
imp 3134 2292
imp 3135 89
imp 3136 89
imp 258 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 387
imp 3131 3146
imp 3117 3147
all 3148
imp 2859 1425
all 3150
all 3151
imp 3152 2878
imp 3153 89
imp 3154 89
imp 258 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 2542 387
imp 3163 3164
imp 2855 3165
all 3166
all 3167
imp 2822 1220
imp 3169 89
imp 3170 89
imp 258 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 1062 1542
all 3180
all 3181
imp 3182 1097
imp 3183 89
imp 3184 89
imp 258 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 387
imp 3179 3194
imp 132 3195
all 3196
all 3197
all 3198
spec 1252 127 1744
spec 3199 112 3200
spec 3168 17 3201
spec 3149 5 3202
spec 3113 1 3203
mp 132 3204 1744
mp 1231 3205 1744
mp 1245 3206 1744
mp 387 3065 3207
= 0 1
imp 3209 89
imp 376 3210
spec 189 0 1744
spec 3211 1 3212
imp 3110 376
mp 1262 2690 1744
spec 2689 17 3215
spec 3214 1 3216
mp 1245 3217 1744
mp 376 3213 3218
= 1 5
refl 1
law 3221
subst 3220 1 0 1744 3222
mp 3209 3219 3223
intro 3224
mp 192 3208 3225
intro 3226
intro 3227
intro 3228
intro 3229
gen 3230
gen 3231
gen 3232
gen 3233
gen 3234
mp 1271 3057 3235
intro 3236
imp 1058 376
all 3238
imp 1255 3239
all 3240
imp 1030 376
all 3242
ind 1255
imp 1873 1019
imp 3245 89
imp 3246 89
imp 258 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 1031
spec 1033 5 1744
spec 3256 1 3257
mp 1030 3258 1744
subst 3220 1 51 3259 3222
spec 92 51 1744
subst 376 51 1 3260 3261
intro 3262
gen 3263
mp 3243 3244 3264
imp 2235 1078
all 3266
all 3267
= 304 2244
imp 3269 89
all 3270
imp 3271 89
+ 2249 112
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3272 3278
imp 3279 89
imp 3280 89
imp 3268 3281
imp 3282 89
imp 3283 89
imp 258 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 1204 2835
imp 3293 89
imp 3294 89
imp 258 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
* 1 127
= 5 3304
imp 3305 89
imp 3303 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3292 3311
imp 944 299
all 3313
all 3314
imp 3315 1047
imp 3316 89
imp 3317 89
imp 258 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
* 1 337
= 5 3327
imp 3328 89
imp 1506 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3326 3334
all 3335
spec 1119 17 1744
spec 3336 5 3337
spec 3312 1 3338
mp 1058 3339 1744
= 1 17
mp 1110 1744 1744
intro 3342
intro 3343
mp 1112 1744 3344
intro 3345
dne 3346
refl 5
law 3348
subst 3341 5 1109 3347 3349
spec 442 1 1744
spec 441 112 3351
imp 3303 376
spec 3353 1 1744
mp 1108 1744 1744
intro 3355
intro 3356
mp 1112 1744 3357
intro 3358
dne 3359
mp 1108 3354 3360
mp 376 3352 3361
mp 542 3362 1744
subst 376 1109 5 3350 3363
mp 435 1744 3364
intro 3365
gen 3366
mp 1115 3340 3367
intro 3368
dne 3369
intro 3370
gen 3371
intro 3372
gen 3373
mp 3241 3265 3374
intro 3375
gen 3376
mp 1258 3237 3377
intro 3378
imp 1332 89
all 3380
imp 1439 89
all 3382
imp 3383 89
spec 986 337 1744
spec 3384 1 3385
* 127 1
= 3387 112
imp 3388 89
all 3389
imp 3390 89
* 337 1
= 3392 5
imp 3393 89
all 3394
imp 3395 89
imp 3134 3085
imp 3397 89
imp 3398 89
imp 258 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
* 259 112
s 3408
+ 3409 1
= 3410 2278
imp 3411 89
all 3412
imp 3413 89
+ 2283 3408
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 3134 3423
imp 3424 89
imp 3425 89
imp 258 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 2355 1425
all 3435
all 3436
* 696 127
s 3438
+ 3439 1
= 3440 2360
imp 3441 89
all 3442
imp 3443 89
+ 2365 3438
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 3437 3453
imp 3454 89
imp 3455 89
imp 258 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3437 2374
imp 3465 89
imp 3466 89
imp 258 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
* 127 5
= 3476 1
imp 3475 3477
imp 3464 3478
imp 2859 1542
all 3480
all 3481
imp 3482 2878
imp 3483 89
imp 3484 89
imp 258 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
= 304 2864
imp 3494 89
all 3495
imp 3496 89
+ 2869 112
= 17 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3497 3503
imp 3504 89
imp 3505 89
imp 3482 3506
imp 3507 89
imp 3508 89
imp 258 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 104
imp 3493 3518
all 3519
imp 2437 1133
imp 3521 89
imp 3522 89
imp 258 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2448 104
imp 3531 3532
all 3533
all 3534
spec 1149 259 1744
spec 3535 127 3536
spec 3520 444 3537
spec 3479 17 3538
imp 689 1425
all 3540
all 3541
* 303 5
s 3543
= 3440 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 3438
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3542 3558
imp 3559 89
imp 3560 89
imp 258 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
+ 1302 696
= 169 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 1425
all 3575
all 3576
* 696 112
s 3578
+ 3579 1
+ 279 337
s 3581
* 3582 5
s 3583
= 3580 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 3578
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3597 89
imp 3577 3598
imp 3599 89
imp 3600 89
imp 258 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 2542 3609
+ 1409 259
= 169 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 1542
all 3616
all 3617
* 843 112
s 3619
+ 3620 1
+ 1476 127
s 3622
* 3623 5
s 3624
= 3621 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 3619
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 89
imp 3618 3639
imp 3640 89
imp 3641 89
imp 258 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 1556 3650
all 3651
= 2763 2360
imp 3653 89
all 3654
imp 3655 89
+ 2365 259
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3664 89
imp 3120 3665
imp 3666 89
imp 3667 89
imp 258 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3152 3506
imp 3677 89
imp 3678 89
imp 258 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
+ 1526 259
= 169 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 1619
all 3693
all 3694
+ 1302 127
s 3696
* 3697 5
s 3698
= 1161 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 1159
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
imp 3712 89
imp 3695 3713
imp 3714 89
imp 3715 89
imp 258 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 1633 3724
all 3725
all 3726
imp 3687 3727
imp 1155 1696
all 3729
all 3730
imp 3731 1179
imp 3732 89
imp 3733 89
imp 258 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 1710 3742
all 3743
all 3744
imp 1556 3745
all 3746
spec 1196 259 1744
spec 3747 337 3748
spec 3728 112 3749
mp 3676 3750 1744
spec 3652 5 3751
spec 3610 1 3752
mp 1332 3753 1744
subst 3569 653 127 1744 3754
mp 3434 3539 3755
mp 3407 3756 1744
= 444 444
= 3387 3476
imp 3759 89
spec 3760 1 1744
refl 444
law 3762
mp 3758 3761 3763
intro 3764
subst 3396 444 17 3757 3765
mp 3391 1744 3766
intro 3767
gen 3768
mp 3381 3386 3769
intro 3770
dne 3771
mp 448 1744 3772
intro 3773
gen 3774
mp 131 1744 3775
intro 3776
dne 3777
intro 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
gen 3785
mp 1253 3379 3786
intro 3787
+ 843 940
= 169 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 299
all 3794
all 3795
+ 259 305
s 3797
* 3798 5
s 3799
= 1161 3800
imp 3801 89
all 3802
imp 3803 89
* 1 3800
+ 3805 1159
= 17 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3804 3811
imp 3812 89
imp 3813 89
imp 3796 3814
imp 3815 89
imp 3816 89
imp 258 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3326 3825
all 3826
imp 1192 3827
all 3828
+ 696 0
= 169 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 1078
all 3835
all 3836
* 127 112
s 3838
+ 3839 1
+ 337 0
s 3841
* 3842 5
s 3843
= 3840 3844
imp 3845 89
all 3846
imp 3847 89
* 1 3844
+ 3849 3838
= 17 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3848 3855
imp 3856 89
imp 3857 89
imp 3837 3858
imp 3859 89
imp 3860 89
imp 258 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 1941 3869
all 3870
ind 1192
+ 843 0
= 169 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 299
all 3878
all 3879
+ 259 0
s 3881
* 3882 5
s 3883
= 304 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 112
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
imp 3897 89
imp 3880 3898
imp 3899 89
imp 3900 89
imp 258 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 1 69
= 70 17
imp 395 299
all 3912
all 3913
imp 3914 1019
imp 3915 89
imp 3916 89
imp 258 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 1031
spec 1033 112 1744
spec 3926 1 3927
mp 1941 3928 1744
subst 3220 1 51 3929 3222
spec 53 5 1744
subst 3911 51 1 3930 3931
refl 59
law 3933
subst 3910 59 5 3932 3934
imp 689 299
all 3936
all 3937
= 2160 3544
imp 3939 89
all 3940
imp 3941 89
+ 3549 337
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
imp 3938 3951
imp 3952 89
imp 3953 89
imp 258 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
+ 112 0
= 1 3963
add0 17
law 3965
refl 1841
law 3967
subst 3964 1841 17 3966 3968
subst 3962 17 1841 3969 1744
subst 3909 5 59 3935 3970
intro 3971
gen 3972
mp 3871 3872 3973
imp 2235 1492
all 3975
all 3976
imp 3977 3281
imp 3978 89
imp 3979 89
imp 258 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 2159 2835
imp 3989 89
imp 3990 89
imp 258 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 5 2152
imp 4000 89
imp 3999 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3988 4006
imp 2187 1047
imp 4008 89
imp 4009 89
imp 258 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
* 1 696
= 5 4019
imp 4020 89
imp 2542 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4018 4026
all 4027
spec 1119 127 1744
spec 4028 5 4029
spec 4007 1 4030
mp 3326 4031 1744
+ 279 2231
= 169 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 1492
all 4038
all 4039
* 259 127
s 4041
+ 4042 1
+ 696 736
s 4044
* 4045 5
s 4046
= 4043 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 4041
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 4060 89
imp 4040 4061
imp 4062 89
imp 4063 89
imp 258 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
+ 1476 2316
= 169 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 1318
all 4078
all 4079
s 3789
* 4081 5
s 4082
= 304 4083
imp 4084 89
all 4085
imp 4086 89
* 1 4083
+ 4088 112
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4087 4094
imp 4095 89
imp 4096 89
imp 4080 4097
imp 4098 89
imp 4099 89
imp 258 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
* 444 337
* 3476 259
= 4110 1
* 112 3327
* 127 988
= 4113 3387
subst 3341 5 3327 1744 3349
refl 4112
law 4116
subst 4114 3327 5 4115 4117
* 1 948
= 1 4113
= 4113 1
* 1109 337
* 5 127
* 4123 1
* 5 3387
= 4124 4125
spec 86 1 1744
spec 85 112 4127
spec 4126 337 4128
= 4110 2152
= 3387 3304
spec 66 112 1744
spec 4131 1 4132
refl 4109
law 4134
subst 4130 444 1109 4133 4135
= 1 4110
* 3476 1
* 127 59
= 4138 4139
* 337 5
* 4141 1
* 337 59
= 4142 4143
all 4144
spec 86 112 1744
spec 4145 1 4146
spec 4140 337 4147
subst 4137 4109 4112 4148 4135
subst 4121 4109 4122 4136 4149
subst 4121 4122 4119 4129 4150
subst 4120 4112 4119 4151 4117
subst 4111 4122 4119 4129 4136
subst 4111 4119 4112 4152 4153
subst 4111 4112 148 4118 4154
imp 689 1318
all 4156
all 4157
* 3438 279
s 4159
+ 4160 1
= 4161 3544
imp 4162 89
all 4163
imp 4164 89
+ 3549 4159
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4173 89
imp 4158 4174
imp 4175 89
imp 4176 89
imp 258 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
s 133
+ 127 168
+ 337 112
s 4188
= 4189 1
+ 17 127
+ 51 4191
+ 337 303
= 1 4193
= 4193 1
+ 51 17
+ 127 4196
+ 51 112
+ 337 4198
= 4199 1
+ 51 133
+ 51 4188
= 4202 372
+ 1 337
= 1281 4204
spec 15 127 1744
spec 4205 17 4206
refl 4201
law 4208
subst 4203 133 4191 4207 4209
+ 337 372
+ 51 1281
= 4211 4212
+ 259 8
+ 5 1337
= 4214 4215
all 4216
spec 34 127 1744
spec 4217 51 4218
spec 4213 17 4219
subst 4200 4201 4192 4210 4220
= 4193 1281
= 303 1
+ 1 112
= 113 4224
spec 15 17 1744
spec 4225 51 4226
+ 112 51
= 1 4228
= 4228 1
s 3963
= 4231 193
refl 1842
law 4233
subst 4232 1841 17 3966 4234
addS 17 0
law 4236
subst 4230 1842 168 4235 4237
refl 1836
law 4239
subst 4229 1836 168 4238 4240
subst 4223 1836 4196 4227 4241
refl 4187
law 4243
subst 4222 168 4196 4242 4244
subst 4195 4197 4192 4221 4245
subst 4194 4187 4192 4246 4244
+ 4191 51
+ 112 337
+ 4249 51
= 4250 1
+ 51 127
+ 17 4252
+ 112 372
+ 51 113
= 4254 4255
+ 127 8
+ 5 128
= 4257 4258
all 4259
spec 34 17 1744
spec 4260 51 4261
spec 4256 127 4262
+ 127 51
+ 17 4264
+ 337 51
+ 112 4266
= 4267 113
spec 4205 51 4206
refl 4265
law 4270
subst 4268 4264 4252 4269 4271
+ 4249 1
+ 112 1281
= 4273 4274
+ 127 5
+ 4276 1
= 4277 4257
all 4278
spec 23 17 1744
spec 4279 127 4280
spec 4275 51 4281
subst 4251 4265 4253 4272 4282
subst 4251 4253 4192 4263 4283
s 4191
= 1 4250
+ 4191 0
s 4287
+ 4249 0
s 4289
= 4290 193
add0 4191
law 4292
refl 4288
law 4294
subst 4291 4287 4191 4293 4295
addS 4191 0
law 4297
subst 4251 4288 4285 4296 4298
refl 4248
law 4300
subst 4286 4248 4285 4299 4301
= 4189 193
refl 4186
law 4304
subst 4303 133 4191 4207 4305
subst 4190 4285 4248 4302 4306
subst 4190 4248 4192 4284 4307
subst 4190 4192 4187 4247 4308
+ 279 696
= 169 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 1492
all 4315
all 4316
+ 696 337
s 4318
* 4319 5
s 4320
= 3410 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 3408
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4317 4335
imp 4336 89
imp 4337 89
imp 258 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
+ 1476 843
= 169 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 1318
all 4352
all 4353
s 1151
* 4355 5
s 4356
= 304 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 112
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4354 4371
imp 4372 89
imp 4373 89
imp 258 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
s 4347
= 169 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 1318
all 4388
all 4389
s 4355
* 4391 5
s 4392
= 2190 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 2188
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 4406 89
imp 4390 4407
imp 4408 89
imp 4409 89
imp 258 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4382 4418
imp 944 1425
all 4420
all 4421
= 2545 953
imp 4423 89
all 4424
imp 4425 89
+ 958 2543
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 4422 4435
imp 4436 89
imp 4437 89
imp 258 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 1439 4446
all 4447
spec 981 337 1744
spec 4448 133 4449
spec 4419 444 4450
= 3580 4357
imp 4452 89
all 4453
imp 4454 89
+ 4362 3578
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4455 4461
imp 4462 89
imp 4463 89
imp 4354 4464
imp 4465 89
imp 4466 89
imp 258 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 3999 4475
spec 4476 1 1744
mp 1506 4477 1744
mp 4346 4451 4478
subst 4185 4186 4187 4309 4479
subst 4108 4109 148 4155 4480
intro 4481
mp 3328 1744 1744
intro 4483
intro 4484
mp 3330 1744 4485
intro 4486
dne 4487
mp 3328 4482 4488
intro 4489
mp 1506 1744 1744
intro 4491
intro 4492
mp 3330 1744 4493
intro 4494
dne 4495
mp 1506 4490 4496
intro 4497
mp 3331 4498 1744
mp 4072 1744 4499
intro 4500
gen 4501
mp 3333 4032 4502
intro 4503
dne 4504
intro 4505
gen 4506
intro 4507
gen 4508
mp 3829 3974 4509
intro 4510
gen 4511
gen 4512
gen 4513
mp 1197 3788 4514
intro 4515
= 735 2244
imp 4517 89
all 4518
imp 4519 89
+ 2249 127
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 3268 4529
imp 4530 89
imp 4531 89
imp 258 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 3292 104
imp 4540 4541
all 4542
all 4543
imp 1148 4544
all 4545
= 735 245
imp 4547 89
all 4548
imp 4549 89
+ 250 127
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 89
imp 1873 4559
imp 4560 89
imp 4561 89
imp 258 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 3255 104
imp 4570 4571
all 4572
all 4573
ind 1148
= 17 1
imp 1941 1031
spec 1033 17 1744
spec 4577 1 4578
mp 3255 4579 1744
subst 3220 1 51 4580 3222
spec 4577 5 4578
mp 4570 4582 1744
subst 4576 51 1 4581 4583
intro 4584
intro 4585
gen 4586
gen 4587
mp 4574 4575 4588
= 17 3304
imp 4590 89
imp 3303 4591
imp 4592 89
imp 4593 89
all 4594
imp 2320 299
all 4596
all 4597
= 304 2326
imp 4599 89
all 4600
imp 4601 89
+ 2331 112
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 4610 89
imp 4598 4611
imp 4612 89
imp 4613 89
imp 258 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 3072 2292
imp 4623 89
imp 4624 89
imp 258 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 3329
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4622 4638
imp 944 1492
all 4640
all 4641
imp 4642 1047
imp 4643 89
imp 4644 89
imp 258 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 1062 1318
all 4654
all 4655
imp 4656 1097
imp 4657 89
imp 4658 89
imp 258 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 4001
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4653 4672
all 4673
spec 1119 112 1744
spec 4674 17 4675
spec 4639 5 4676
mp 4540 4677 1744
= 17 3327
imp 4679 89
imp 4633 4680
imp 4681 89
imp 4682 89
all 4683
imp 4598 2340
imp 4685 89
imp 4686 89
imp 258 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 2403 1492
all 4696
all 4697
= 304 2409
imp 4699 89
all 4700
imp 4701 89
+ 2414 112
= 17 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4702 4708
imp 4709 89
imp 4710 89
imp 4698 4711
imp 4712 89
imp 4713 89
imp 258 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 3120 2374
imp 4723 89
imp 4724 89
imp 258 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 4001
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4722 4738
spec 4028 112 4029
spec 4739 5 4740
mp 4695 4741 1744
= 112 17
= 127 1
* 17 259
= 4745 1
mp 4679 1744 1744
intro 4747
intro 4748
mp 4681 1744 4749
intro 4750
dne 4751
subst 2968 17 3327 4752 2980
= 4745 2152
= 735 2278
imp 4755 89
all 4756
imp 4757 89
+ 2283 127
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4766 89
imp 3072 4767
imp 4768 89
imp 4769 89
imp 258 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
= 2160 2360
imp 4779 89
all 4780
imp 4781 89
+ 2365 337
= 17 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
imp 4790 89
imp 3120 4791
imp 4792 89
imp 4793 89
imp 258 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4733 4576
imp 4802 4803
imp 3687 104
imp 3163 4805
all 4806
spec 4807 5 1744
spec 4804 1 4808
= 112 338
imp 4810 89
imp 4778 4811
mp 4778 1744 1744
intro 4813
intro 4814
mp 4812 1744 4815
intro 4816
dne 4817
mp 4778 4809 4818
mp 4633 1744 1744
intro 4820
intro 4821
mp 4681 1744 4822
intro 4823
dne 4824
mp 4633 4819 4825
refl 338
law 4827
subst 4754 5 1 4826 4828
subst 4746 3327 17 4753 4829
mp 4810 1744 1744
intro 4831
intro 4832
mp 4812 1744 4833
intro 4834
dne 4835
subst 4744 338 17 4830 4836
mp 4743 1744 4837
intro 4838
gen 4839
mp 4684 4742 4840
intro 4841
dne 4842
mp 37 1744 4843
intro 4844
gen 4845
mp 4595 4678 4846
intro 4847
dne 4848
intro 4849
intro 4850
gen 4851
gen 4852
intro 4853
gen 4854
mp 4546 4589 4855
gen 4856
mp 1150 4516 4857
intro 4858
imp 4595 89
= 112 3327
imp 4861 89
imp 4633 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
* 736 17
s 4868
= 7 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 5
= 112 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
imp 4882 89
all 4883
= 337 271
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 269 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
all 4894
spec 518 5 1744
spec 4895 1 4896
spec 516 112 4897
= 127 2152
imp 4899 89
imp 4733 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
spec 4903 1 1744
= 127 251
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 249 4911
imp 4912 89
= 259 271
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 269 4918
imp 4919 89
= 259 291
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 289 4925
imp 4926 89
imp 4920 4927
imp 1201 4928
all 4929
all 4930
= 169 1206
imp 4932 89
all 4933
imp 4934 89
+ 1211 17
= 127 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 89
imp 4931 4944
imp 4945 89
imp 4946 89
imp 4913 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
spec 4631 17 1744
* 51 17
s 4954
= 224 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 51
= 112 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
* 283 127
s 4969
= 1065 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 1063
= 337 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 899 4983
imp 1062 4984
all 4985
all 4986
imp 4987 4883
imp 4988 89
imp 4989 89
imp 4968 4990
imp 4991 89
spec 4950 5 1744
mp 4968 1744 1744
= 304 2316
imp 4995 89
all 4996
imp 4997 89
= 7 562
imp 4999 89
all 5000
imp 5001 89
* 1 562
+ 5003 5
= 259 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
s 303
* 5012 337
s 5013
= 282 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 280
= 259 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5011 5027
imp 4998 5028
* 283 259
s 5030
= 1479 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 1477
= 696 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 705 5044
imp 2403 5045
all 5046
spec 5047 5 1744
spec 5029 1 5048
= 1444 2231
imp 5050 89
all 5051
imp 5052 89
= 304 843
imp 5054 89
all 5055
imp 5056 89
imp 2148 1755
imp 5057 5058
spec 2963 259 2964
spec 5059 940 5060
mp 1062 5061 1744
spec 102 259 1744
mp 5053 5062 5063
mp 2235 5049 5064
mp 899 5065 1744
intro 5066
intro 5067
gen 5068
gen 5069
mp 4987 1744 5070
mp 4882 5071 1744
intro 5072
mp 4989 4994 5073
intro 5074
mp 4992 4993 5075
intro 5076
mp 4952 4953 5077
intro 5078
mp 4633 1744 5079
* 2242 17
s 5081
= 990 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 988
= 112 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
= 735 5082
imp 5096 89
all 5097
imp 5098 89
+ 5087 127
= 112 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
* 2324 112
s 5108
= 2160 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 337
= 127 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
= 7 5109
imp 5123 89
all 5124
imp 5125 89
+ 5114 5
= 127 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 4744
imp 5122 5135
* 2407 127
s 5137
= 169 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 17
= 337 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
= 7 5138
imp 5152 89
all 5153
imp 5154 89
+ 5143 5
= 337 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 104
imp 5151 5164
all 5165
= 169 562
imp 5167 89
all 5168
imp 5169 89
+ 5003 17
= 259 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5011 104
imp 5178 5179
all 5180
all 5181
= 696 640
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 638 5187
imp 5188 89
= 696 789
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 788 5194
imp 5195 89
imp 5196 104
imp 5189 5197
all 5198
all 5199
all 5200
spec 802 17 1744
spec 5201 5 5202
spec 5182 305 5203
spec 5166 112 5204
spec 5136 3327 5205
mp 5107 5206 1744
= 2160 736
imp 5208 89
all 5209
imp 5210 89
= 2763 940
imp 5212 89
all 5213
imp 5214 89
* 940 112
s 5216
= 7 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 5
= 127 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
= 912 5109
imp 5231 89
all 5232
imp 5233 89
+ 5114 910
= 127 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5230 5242
imp 5215 5243
imp 2235 4984
all 5245
spec 5246 127 1744
spec 5244 1 5247
spec 92 305 1744
mp 5211 5248 5249
mp 4882 5250 1744
mp 5095 5207 5251
mp 4861 5080 5252
intro 5253
mp 4864 4906 5254
intro 5255
mp 4905 1744 5256
intro 5257
gen 5258
mp 4884 4898 5259
intro 5260
dne 5261
intro 5262
mp 1046 1744 1744
intro 5264
intro 5265
mp 1048 1744 5266
intro 5267
dne 5268
mp 1046 5263 5269
intro 5270
mp 947 1744 1744
intro 5272
intro 5273
mp 1048 1744 5274
intro 5275
dne 5276
mp 947 5271 5277
intro 5278
mp 1049 1744 1744
intro 5280
intro 5281
mp 1051 1744 5282
intro 5283
dne 5284
mp 1049 5279 5285
intro 5286
mp 258 1744 1744
intro 5288
intro 5289
mp 1051 1744 5290
intro 5291
dne 5292
mp 258 5287 5293
intro 5294
mp 1052 5295 1744
mp 4867 1744 5296
intro 5297
gen 5298
mp 1054 1744 5299
intro 5300
dne 5301
mp 4860 1744 5302
intro 5303
gen 5304
mp 1057 1744 5305
intro 5306
dne 5307
intro 5308
gen 5309
gen 5310
gen 5311
mp 1120 4859 5312
intro 5313
= 5 51
= 17 51
= 735 4955
imp 5317 89
all 5318
imp 5319 89
+ 4960 127
= 112 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5320 5326
imp 5327 89
= 7 4955
imp 5329 89
all 5330
imp 5331 89
+ 4960 5
= 112 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
= 112 1
imp 5340 5341
imp 5328 5342
* 51 112
s 5344
= 169 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 17
= 127 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 7 5345
imp 5359 89
all 5360
imp 5361 89
+ 5350 5
= 127 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 104
imp 5358 5371
all 5372
= 259 640
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 638 5378
imp 5379 89
= 259 789
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 788 5385
imp 5386 89
imp 5387 104
imp 5380 5388
all 5389
all 5390
all 5391
spec 802 5 1744
spec 5392 1 5393
spec 800 0 5394
spec 5373 17 5395
spec 5343 51 5396
mp 1018 5397 1744
mp 258 5398 1744
intro 5399
mp 1018 1744 1744
intro 5401
intro 5402
mp 1020 1744 5403
intro 5404
dne 5405
mp 1018 5400 5406
intro 5407
mp 1006 1744 1744
intro 5409
intro 5410
mp 1020 1744 5411
intro 5412
dne 5413
mp 1006 5408 5414
intro 5415
mp 1021 1744 1744
intro 5417
intro 5418
mp 1023 1744 5419
intro 5420
dne 5421
mp 1021 5416 5422
intro 5423
mp 1023 1744 5290
intro 5425
dne 5426
mp 258 5424 5427
intro 5428
mp 1024 5429 1744
mp 5316 1744 5430
intro 5431
gen 5432
mp 1026 1744 5433
intro 5434
dne 5435
mp 5315 1744 5436
intro 5437
gen 5438
mp 1029 1744 5439
intro 5440
dne 5441
intro 5442
gen 5443
gen 5444
mp 1034 5314 5445
intro 5446
imp 1058 89
all 5448
imp 5449 89
imp 985 5450
all 5451
imp 1030 89
all 5453
imp 5454 89
ind 985
spec 5453 51 1744
spec 425 1 1744
mp 425 5457 5458
intro 5459
mp 5455 5456 5460
imp 3292 89
all 5462
imp 5463 89
* 1 17
spec 5462 5465 1744
* 112 259
s 5467
+ 5468 1
= 5469 2244
imp 5470 89
all 5471
imp 5472 89
+ 2249 5467
= 17 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
imp 5481 89
imp 3268 5482
imp 5483 89
imp 5484 89
imp 258 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 1108 5493
* 112 696
s 5495
+ 5496 1
= 5497 953
imp 5498 89
all 5499
imp 5500 89
+ 958 5495
= 17 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5509 89
imp 3315 5510
imp 5511 89
imp 5512 89
imp 258 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 332 5521
all 5522
spec 981 17 1744
spec 5523 5 5524
spec 5494 1 5525
mp 939 5526 1744
mp 978 5466 5527
intro 5528
mp 5464 1744 5529
intro 5530
gen 5531
mp 984 1744 5532
intro 5533
dne 5534
intro 5535
gen 5536
mp 5452 5461 5537
gen 5538
mp 987 5447 5539
intro 5540
* 127 259
s 5542
+ 5543 1
= 5544 2244
imp 5545 89
all 5546
imp 5547 89
+ 2249 5542
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
imp 3268 5557
imp 5558 89
imp 5559 89
imp 258 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
* 337 696
s 5569
+ 5570 1
= 5571 2326
imp 5572 89
all 5573
imp 5574 89
+ 2331 5569
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 89
imp 4598 5584
imp 5585 89
imp 5586 89
imp 258 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 7 559
imp 5596 89
all 5597
imp 5598 89
* 1 559
+ 5600 5
= 259 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 278
imp 2320 5609
all 5610
all 5611
imp 5612 89
imp 5583 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 705 278
imp 2403 5621
all 5622
all 5623
imp 5624 89
imp 4710 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
* 17 127
= 279 845
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 842 5639
imp 5640 89
imp 5641 278
imp 263 5642
all 5643
all 5644
imp 5645 89
imp 320 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
all 5654
all 5655
spec 868 5 1744
spec 5656 1 5657
spec 866 303 5658
spec 5633 5634 5659
* 259 843
s 5661
+ 5662 1
= 5663 2409
imp 5664 89
all 5665
imp 5666 89
+ 2414 5661
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 4698 5676
imp 5677 89
imp 5678 89
imp 258 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
s 1476
= 169 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 1318
all 5693
all 5694
* 696 279
s 5696
+ 5697 1
s 2316
* 5699 5
s 5700
= 5698 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 5696
= 17 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
imp 5714 89
imp 5695 5715
imp 5716 89
imp 5717 89
imp 258 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
= 112 251
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 249 5731
imp 5732 89
= 337 1484
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 1483 5738
imp 5739 89
imp 4891 5740
imp 2403 5741
all 5742
all 5743
= 112 5668
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5667 5749
imp 5750 89
imp 5751 89
imp 5744 5752
imp 5753 89
imp 5754 89
imp 5733 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
spec 5724 5 1744
spec 5758 1 1744
= 224 5345
imp 5763 89
all 5764
imp 5765 89
+ 5350 51
= 127 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
= 372 940
imp 5775 89
all 5776
imp 5777 89
= 372 2231
imp 5779 89
all 5780
imp 5781 89
* 51 127
s 5783
= 7 5784
imp 5785 89
all 5786
imp 5787 89
* 1 5784
+ 5789 5
= 337 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5788 5795
imp 5796 89
imp 5797 5340
imp 5782 5798
spec 5611 0 1744
spec 5799 51 5800
spec 430 337 1744
mp 5778 5801 5802
mp 5774 5803 1744
mp 258 1744 5804
= 5 696
imp 5806 89
* 283 337
s 5808
= 282 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 280
= 259 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
+ 283 1
= 5823 2316
imp 5824 89
all 5825
imp 5826 89
+ 5012 1
= 5828 2399
imp 5829 89
all 5830
imp 5831 89
* 5012 259
s 5833
= 7 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 5
= 696 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
* 5012 127
s 5848
= 7 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 5
= 337 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
imp 5847 5862
imp 5832 5863
* 1 843
imp 852 5608
imp 5692 5866
all 5867
spec 5868 6 1744
spec 5864 5865 5869
= 5828 6
imp 5871 89
all 5872
imp 5873 89
imp 1755 5874
spec 175 6 1744
spec 5875 696 5876
mp 1201 5877 1744
mp 5827 5870 5878
= 304 279
imp 5880 89
all 5881
imp 5882 89
* 303 259
s 5884
= 7 5885
imp 5886 89
all 5887
imp 5888 89
* 1 5885
+ 5890 5
= 696 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5889 5896
imp 5897 89
= 1479 5834
imp 5899 89
all 5900
imp 5901 89
+ 5839 1477
= 696 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 5898 5910
imp 5883 5911
* 283 696
s 5913
= 1305 5914
imp 5915 89
all 5916
imp 5917 89
* 1 5914
+ 5919 1303
= 843 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5918 5925
imp 5926 89
imp 852 5927
imp 2355 5928
all 5929
spec 5930 5 1744
spec 5912 1 5931
mp 1201 5932 1744
all 5868
s 1302
= 169 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 885
all 5940
all 5941
= 304 2399
imp 5943 89
all 5944
imp 5945 89
imp 796 5898
imp 5946 5947
imp 5942 5948
s 1409
= 169 5950
imp 5951 89
all 5952
imp 5953 89
* 168 279
s 5955
= 7 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 5
= 1476 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
imp 5969 852
imp 5954 5970
all 5971
all 5972
imp 5608 852
imp 5692 5974
imp 5973 5975
all 5976
* 168 1476
s 5978
= 7 5979
imp 5980 89
all 5981
imp 5982 89
* 1 5979
+ 5984 5
= 1302 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5983 5990
imp 5991 89
imp 5992 884
imp 689 5993
all 5994
all 5995
imp 705 884
imp 892 5997
imp 5996 5998
all 5999
all 6000
* 168 1302
s 6002
= 7 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 5
= 1409 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
= 1476 698
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 695 6021
imp 6022 89
imp 6016 6023
imp 689 6024
all 6025
all 6026
= 843 815
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 813 6032
imp 6033 89
imp 6034 5969
imp 892 6035
imp 6027 6036
all 6037
all 6038
all 6039
* 168 1409
s 6041
= 7 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 5
= 1526 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
imp 6055 705
imp 689 6056
all 6057
all 6058
imp 899 5992
imp 892 6060
imp 6059 6061
all 6062
all 6063
all 6064
all 6065
= 1603 877
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 875 6071
imp 6072 89
imp 6073 705
imp 689 6074
all 6075
all 6076
= 1409 698
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 695 6082
imp 6083 89
imp 899 6084
imp 892 6085
imp 6077 6086
all 6087
all 6088
all 6089
all 6090
all 6091
spec 908 337 1744
spec 6092 127 6093
spec 6066 112 6094
spec 6040 17 6095
spec 6001 2231 6096
spec 5977 5 6097
spec 5949 1 6098
mp 5934 6099 1744
mp 2320 6100 1744
mp 278 6101 1744
mp 5608 5933 6102
mp 5822 5879 6103
intro 6104
= 25 843
imp 6106 89
all 6107
imp 6108 89
imp 4576 89
imp 6110 1755
imp 121 6111
spec 210 5 1744
spec 6112 696 6113
imp 2723 121
spec 458 5 1744
spec 6115 696 6116
mp 2320 6117 1744
mp 6109 6114 6118
mp 5807 6119 1744
mp 1201 6105 6120
mp 298 1744 6121
intro 6122
* 17 1476
s 6124
+ 6125 1
s 6
* 6127 127
s 6128
= 6126 6129
imp 6130 89
all 6131
imp 6132 89
* 1 6129
+ 6134 6124
= 337 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
subst 3341 5 696 1744 3349
s 2399
* 6144 127
s 6145
= 1479 6146
imp 6147 89
all 6148
imp 6149 89
* 1 6146
+ 6151 1477
= 337 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
* 2316 112
s 6160
= 7 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 5
= 127 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
+ 2231 1
= 6175 6161
imp 6176 89
all 6177
imp 6178 89
+ 6166 696
= 127 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
+ 2316 1
* 2399 127
s 6189
= 6188 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 843
= 337 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
= 7 6190
imp 6204 89
all 6205
imp 6206 89
+ 6195 5
= 337 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
= 696 1
imp 6215 6216
imp 6203 6217
* 5688 337
s 6219
= 169 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 17
= 259 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
= 7 6220
imp 6234 89
all 6235
imp 6236 89
+ 6225 5
= 259 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 104
imp 6233 6246
all 6247
= 169 5885
imp 6249 89
all 6250
imp 6251 89
+ 5890 17
= 696 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6252 6258
imp 6259 89
imp 5898 104
imp 6260 6261
all 6262
all 6263
= 843 640
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 638 6269
imp 6270 89
= 843 789
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 788 6276
imp 6277 89
imp 6278 104
imp 6271 6279
all 6280
all 6281
all 6282
spec 802 112 1744
spec 6283 17 6284
spec 6264 696 6285
spec 6248 259 6286
spec 6218 1 6287
* 2316 337
s 6289
= 6175 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 696
= 259 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
= 6188 2316
imp 6304 89
all 6305
imp 6306 89
+ 2399 1
= 6308 2399
imp 6309 89
all 6310
imp 6311 89
* 2399 259
s 6313
= 7 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 5
= 696 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 6215
imp 6312 6328
spec 5868 696 1744
spec 6329 259 6330
spec 92 2231 1744
mp 6307 6331 6332
mp 6303 6333 1744
mp 6187 6288 6334
= 169 603
imp 6336 89
all 6337
imp 6338 89
* 1 603
+ 6340 17
= 337 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
subst 6348 5 696 1744 1744
mp 6174 6335 6349
subst 6159 259 1 6350 1744
subst 6142 696 5 6143 6351
mp 298 1744 6352
intro 6353
mp 5807 6123 6354
intro 6355
dne 6356
intro 6357
intro 6358
gen 6359
gen 6360
mp 4598 1744 6361
mp 5583 6362 1744
intro 6363
mp 5586 5805 6364
intro 6365
mp 5589 5762 6366
intro 6367
mp 5760 5761 6368
intro 6369
intro 6370
mp 5612 1744 1744
intro 6372
intro 6373
mp 5614 1744 6374
intro 6375
dne 6376
mp 5612 6371 6377
intro 6378
mp 5583 1744 1744
intro 6380
intro 6381
mp 5614 1744 6382
intro 6383
dne 6384
mp 5583 6379 6385
intro 6386
mp 5615 6387 1744
mp 5726 1744 6388
intro 6389
gen 6390
mp 5617 1744 6391
intro 6392
dne 6393
mp 5687 1744 6394
intro 6395
gen 6396
mp 5620 5660 6397
intro 6398
dne 6399
intro 6400
mp 320 1744 1744
intro 6402
intro 6403
mp 929 1744 6404
intro 6405
dne 6406
mp 320 6401 6407
intro 6408
mp 928 1744 1744
intro 6410
intro 6411
mp 929 1744 6412
intro 6413
dne 6414
mp 928 6409 6415
intro 6416
mp 930 1744 1744
intro 6418
intro 6419
mp 932 1744 6420
intro 6421
dne 6422
mp 930 6417 6423
intro 6424
mp 932 1744 5290
intro 6426
dne 6427
mp 258 6425 6428
intro 6429
mp 933 6430 1744
mp 5595 1744 6431
intro 6432
gen 6433
mp 935 1744 6434
intro 6435
dne 6436
mp 5568 1744 6437
intro 6438
gen 6439
mp 938 1744 6440
intro 6441
dne 6442
intro 6443
gen 6444
gen 6445
gen 6446
mp 982 5541 6447
intro 6448
* 303 696
s 6450
= 7 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 5
= 843 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
all 6465
imp 884 89
all 6467
imp 6468 89
= 1476 271
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 269 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
all 6479
spec 518 259 1744
spec 6480 337 6481
spec 6469 5 6482
= 169 6451
imp 6484 89
all 6485
imp 6486 89
+ 6456 17
= 843 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
* 305 843
s 6496
= 7 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 5
= 279 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
* 305 259
s 6511
= 169 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 17
= 696 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
= 7 6512
imp 6526 89
all 6527
imp 6528 89
+ 6517 5
= 696 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 104
imp 6525 6538
* 736 696
s 6540
= 169 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 17
= 843 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
= 7 6541
imp 6555 89
all 6556
imp 6557 89
+ 6546 5
= 843 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 104
imp 6554 6567
all 6568
* 303 843
s 6570
= 169 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 17
= 279 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 7 6571
imp 6585 89
all 6586
imp 6587 89
+ 6576 5
= 279 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
imp 6596 104
imp 6584 6597
all 6598
all 6599
= 1476 640
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 638 6605
imp 6606 89
= 1476 789
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 788 6612
imp 6613 89
imp 6614 104
imp 6607 6615
all 6616
all 6617
all 6618
spec 802 337 1744
spec 6619 127 6620
spec 6600 17 6621
spec 6569 1 6622
spec 6539 5 6623
= 735 337
imp 6625 89
all 6626
imp 6627 89
imp 6510 6537
imp 6628 6629
imp 263 5970
all 6631
spec 6632 17 1744
spec 6630 1 6633
mp 1475 6634 1744
mp 6464 6635 1744
mp 5011 6624 6636
mp 5178 6637 1744
subst 6510 1 5 6638 1744
mp 6495 1744 6639
intro 6640
gen 6641
mp 6466 6483 6642
intro 6643
dne 6644
intro 6645
intro 6646
intro 6647
gen 6648
gen 6649
gen 6650
gen 6651
gen 6652
gen 6653
gen 6654
mp 909 6449 6655
intro 6656
imp 546 467
imp 376 6658
all 6659
+ 337 17
+ 6661 1
= 6662 5
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 6669 89
imp 376 6670
imp 6671 89
imp 6672 89
all 6673
+ 259 112
+ 6675 1
= 6676 5
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 470 6681
imp 6682 89
imp 6683 89
imp 376 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
spec 480 113 1744
spec 6689 5 6690
imp 884 278
imp 1062 6692
all 6693
all 6694
imp 6695 89
imp 1132 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 852 822
imp 263 6705
all 6706
all 6707
imp 6708 89
all 6709
imp 2522 467
imp 376 6711
all 6712
imp 884 822
imp 1062 6714
all 6715
all 6716
imp 6717 89
all 6718
imp 6719 89
imp 2054 6720
imp 6713 6721
imp 376 6722
imp 5969 822
imp 689 6724
all 6725
all 6726
imp 6727 89
all 6728
imp 6729 89
imp 2063 6730
imp 470 6731
imp 376 6732
all 6733
= 1302 698
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 695 6739
imp 6740 89
imp 6741 822
imp 689 6742
all 6743
all 6744
imp 6745 89
all 6746
imp 6747 89
imp 2148 6748
imp 470 6749
imp 376 6750
all 6751
all 6752
spec 835 127 1744
spec 6753 112 6754
spec 6734 17 6755
spec 6723 1 6756
mp 376 6757 1744
mp 6660 6758 1744
= 1281 6661
imp 6760 89
all 6761
imp 6762 89
= 1337 6675
imp 6764 89
all 6765
imp 6766 89
imp 6680 2054
imp 6767 6768
= 1444 17
imp 6770 89
all 6771
imp 6772 89
imp 108 2063
imp 6773 6774
all 6775
spec 125 127 1744
spec 6776 4276 6777
spec 6769 1 6778
= 4276 4276
spec 6761 5 1744
refl 4276
law 6782
mp 6780 6781 6783
intro 6784
mp 6763 6779 6785
mp 6666 6786 1744
mp 2029 6759 6787
imp 5969 278
imp 1201 6789
all 6790
all 6791
imp 6792 89
imp 2172 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
* 736 112
s 6802
= 735 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 127
= 5 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
= 127 5601
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 5599 6821
imp 6822 89
= 112 5601
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 5599 6828
imp 6829 89
imp 6823 6830
imp 1062 6831
all 6832
all 6833
imp 6834 89
imp 6816 6835
imp 6836 89
imp 6837 89
all 6838
imp 2522 594
imp 376 6840
all 6841
= 8 259
imp 6843 89
all 6844
imp 6845 89
imp 6846 675
imp 376 6847
all 6848
* 940 127
s 6850
= 169 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 17
= 5 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
= 337 698
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 695 6869
imp 6870 89
imp 6871 712
imp 1201 6872
all 6873
all 6874
imp 6875 89
imp 6864 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 463 6881
imp 6849 6882
imp 671 6883
imp 463 550
imp 376 6885
all 6886
= 5 5171
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 5170 6892
imp 6893 89
= 259 845
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 842 6899
imp 6900 89
= 112 845
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 842 6906
imp 6907 89
imp 6901 6908
imp 689 6909
all 6910
all 6911
imp 6912 89
imp 6894 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 546 6918
imp 6887 6919
imp 542 6920
all 6921
spec 728 1 1744
spec 727 5 6923
spec 6922 112 6924
spec 6884 17 6925
mp 435 6926 1744
mp 6842 6927 1744
= 6676 17
imp 6929 89
all 6930
imp 6931 89
= 113 6675
imp 6933 89
all 6934
imp 6935 89
+ 696 127
= 128 6937
imp 6938 89
all 6939
imp 6940 89
+ 6937 1
= 6942 5
imp 6943 89
all 6944
imp 6945 89
imp 6946 807
imp 6941 6947
imp 108 2029
imp 2050 6949
all 6950
spec 125 17 1744
spec 6951 6661 6952
spec 6948 5 6953
+ 17 337
= 6955 6661
spec 6934 337 1744
spec 4225 337 4226
mp 6956 6957 6958
intro 6959
mp 6936 6954 6960
mp 6932 6961 1744
mp 117 6928 6962
imp 5992 278
imp 2273 6964
all 6965
all 6966
imp 6967 89
imp 2775 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
spec 6974 1 1744
imp 884 6830
imp 1062 6978
all 6979
all 6980
imp 6981 89
imp 6816 6982
imp 6983 89
spec 6796 17 1744
mp 6816 1744 1744
= 337 5891
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 5889 6991
imp 6992 89
= 127 5891
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 5889 6998
imp 6999 89
imp 6993 7000
imp 5057 7001
= 337 845
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 842 7007
imp 7008 89
imp 6901 7009
imp 2273 7010
all 7011
spec 7012 5 1744
spec 7002 1 7013
mp 1062 7014 1744
* 303 279
s 7016
= 7 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 5
= 1476 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 7030 6993
imp 5057 7031
imp 5992 6901
imp 2273 7033
all 7034
spec 7035 5 1744
spec 7032 1 7036
mp 1062 7037 1744
mp 884 7038 1744
mp 6823 7015 7039
intro 7040
intro 7041
gen 7042
gen 7043
mp 6981 6986 7044
intro 7045
mp 6984 6985 7046
intro 7047
mp 6798 6977 7048
intro 7049
intro 7050
mp 6834 1744 1744
intro 7052
intro 7053
mp 6836 1744 7054
intro 7055
dne 7056
mp 6834 7051 7057
intro 7058
intro 6986
intro 7060
mp 6836 1744 7061
intro 7062
dne 7063
mp 6816 7059 7064
intro 7065
mp 6837 7066 1744
mp 6976 1744 7067
intro 7068
gen 7069
mp 6839 6963 7070
intro 7071
dne 7072
mp 6801 1744 7073
intro 7074
gen 7075
mp 6710 6788 7076
intro 7077
dne 7078
intro 7079
mp 6666 1744 1744
intro 7081
intro 7082
mp 6668 1744 7083
intro 7084
dne 7085
mp 6666 7080 7086
intro 7087
mp 6660 1744 1744
intro 7089
intro 7090
mp 6668 1744 7091
intro 7092
dne 7093
mp 6660 7088 7094
intro 7095
mp 6669 1744 1744
intro 7097
intro 7098
mp 6671 1744 7099
intro 7100
dne 7101
mp 6669 7096 7102
intro 7103
mp 376 1744 1744
intro 7105
intro 7106
mp 6671 1744 7107
intro 7108
dne 7109
mp 376 7104 7110
intro 7111
mp 6672 7112 1744
mp 6704 1744 7113
intro 7114
gen 7115
mp 6674 6691 7116
intro 7117
dne 7118
gen 7119
gen 7120
gen 7121
gen 7122
mp 869 6657 7123
intro 7124
imp 852 6830
imp 2218 7126
all 7127
all 7128
imp 7129 89
all 7130
imp 7131 89
imp 463 7132
all 7133
= 25 17
imp 7135 89
all 7136
imp 7137 89
spec 7133 5 1744
spec 92 5 1744
mp 7138 7139 7140
intro 7141
= 169 305
imp 7143 89
all 7144
imp 7145 89
imp 7146 7126
all 7147
all 7148
imp 7149 89
all 7150
imp 7151 89
imp 601 7152
imp 7133 7153
all 7154
= 2 17
imp 7156 89
all 7157
imp 7158 89
imp 395 823
all 7160
all 7161
imp 7162 89
all 7163
imp 7164 89
imp 7159 7165
ind 7133
= 0 271
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 269 7172
imp 7173 89
imp 5608 7174
imp 395 7175
all 7176
all 7177
spec 7163 0 1744
= 304 0
imp 7180 89
all 7181
imp 7182 89
imp 97 1755
imp 7183 7184
spec 2963 0 2964
spec 7185 5 7186
mp 395 7187 1744
mp 7159 7188 2982
mp 2953 2954 7189
intro 7190
dne 7191
intro 7192
intro 7193
gen 7194
gen 7195
mp 7178 7179 7196
intro 7197
intro 7198
mp 7166 7167 7199
mp 463 1744 1744
= 169 736
imp 7202 89
all 7203
imp 7204 89
imp 884 712
imp 7205 7206
all 7207
all 7208
imp 7209 89
all 7210
imp 7211 89
imp 5898 89
all 7213
imp 852 89
all 7215
imp 7216 89
= 279 271
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 269 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
all 7227
spec 518 337 1744
spec 7228 127 7229
spec 7217 5 7230
imp 5969 6908
imp 944 7232
all 7233
all 7234
imp 7235 89
all 7236
imp 7237 89
* 305 337
s 7239
= 169 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 17
= 5 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
imp 7009 6908
imp 263 7254
all 7255
all 7256
imp 7257 89
imp 7253 7258
imp 7259 89
imp 7260 89
all 7261
= 59 259
imp 7263 89
all 7264
imp 7265 89
imp 2522 7266
imp 376 7267
all 7268
* 736 259
s 7270
= 169 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 17
= 5 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 259 877
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 875 7289
imp 7290 89
= 112 877
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 875 7296
imp 7297 89
imp 7291 7298
imp 1062 7299
all 7300
all 7301
imp 7302 89
imp 7284 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 2522 7308
imp 7269 7309
imp 1262 7310
= 372 259
imp 7312 89
all 7313
imp 7314 89
= 59 696
imp 7316 89
all 7317
imp 7318 89
imp 463 7319
imp 376 7320
all 7321
= 5 6488
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 6487 7327
imp 7328 89
= 696 5962
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 5960 7334
imp 7335 89
= 112 5962
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 5960 7341
imp 7342 89
imp 7336 7343
imp 689 7344
all 7345
all 7346
imp 7347 89
imp 7329 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 6846 7353
imp 7322 7354
imp 7315 7355
all 7356
= 843 698
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 695 7362
imp 7363 89
imp 7364 712
imp 689 7365
all 7366
all 7367
imp 7368 89
imp 685 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 463 7374
imp 678 7375
imp 671 7376
all 7377
all 7378
spec 728 5 1744
spec 7379 112 7380
spec 7357 17 7381
spec 7311 1 7382
mp 542 7383 1744
= 8 696
imp 7385 89
all 7386
imp 7387 89
imp 7388 7266
imp 376 7389
spec 7390 1 1744
mp 376 7391 1744
= 128 259
imp 7393 89
all 7394
imp 7395 89
= 25 337
imp 7397 89
all 7398
imp 7399 89
imp 2029 108
imp 7400 7401
spec 125 1 1744
spec 124 112 7403
spec 7402 337 7404
mp 546 7405 1744
mp 7396 7406 1744
mp 6846 7392 7407
intro 7408
intro 7409
gen 7410
mp 553 7384 7411
= 1444 127
imp 7413 89
all 7414
imp 7415 89
imp 2148 108
imp 6109 7417
spec 124 259 7403
spec 7418 112 7419
* 305 696
s 7421
= 7 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 5
= 843 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
= 8 843
imp 7436 89
all 7437
imp 7438 89
imp 7435 7439
= 8 279
imp 7441 89
all 7442
imp 7443 89
imp 884 7444
all 7445
= 8 1476
imp 7447 89
all 7448
imp 7449 89
imp 6476 7450
all 7451
all 7452
spec 733 259 1744
spec 7453 337 7454
spec 7446 17 7455
spec 7440 1 7456
mp 5898 7457 1744
mp 7388 7420 7458
mp 7416 7459 1744
mp 546 7412 7460
imp 5992 7298
imp 2235 7462
all 7463
all 7464
imp 7465 89
all 7466
imp 7467 89
spec 7466 1 1744
= 5 337
imp 7470 89
= 304 696
imp 7472 89
all 7473
imp 7474 89
= 259 6589
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 6588 7480
imp 7481 89
= 127 6589
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 6588 7487
imp 7488 89
imp 7482 7489
imp 7475 7490
= 337 5962
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 5960 7496
imp 7497 89
imp 7336 7498
imp 1201 7499
all 7500
spec 7501 5 1744
spec 7491 1 7502
mp 263 7503 1744
* 303 1476
s 7505
= 7 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 5
= 1302 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
imp 7519 7482
imp 7475 7520
imp 6016 7336
imp 1201 7522
all 7523
spec 7524 5 1744
spec 7521 1 7525
mp 263 7526 1744
mp 5969 7527 1744
mp 7009 7504 7528
intro 7529
= 25 259
imp 7531 89
all 7532
imp 7533 89
spec 6112 337 6113
spec 6115 337 6116
mp 944 7536 1744
mp 7534 7535 7537
mp 7471 7538 1744
mp 263 7530 7539
mp 6908 1744 7540
intro 7541
* 6 843
s 7543
= 169 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 17
= 127 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
subst 3341 5 337 1744 3349
* 940 279
s 7559
= 7 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 5
= 1476 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
* 2231 843
s 7574
= 7 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 5
= 127 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 735 7560
imp 7589 89
all 7590
imp 7591 89
+ 7565 127
= 1476 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7592 7598
imp 7599 89
* 2231 1476
s 7601
= 2160 7602
imp 7603 89
all 7604
imp 7605 89
* 1 7602
+ 7607 337
= 1302 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7606 7613
imp 7614 89
= 7 7602
imp 7616 89
all 7617
imp 7618 89
+ 7607 5
= 1302 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7619 7625
imp 7626 89
imp 7627 4744
imp 7615 7628
* 2316 1302
s 7630
= 169 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 17
= 1409 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
= 7 7631
imp 7645 89
all 7646
imp 7647 89
+ 7636 5
= 1409 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7648 7654
imp 7655 89
imp 7656 104
imp 7644 7657
all 7658
* 303 1409
s 7660
= 169 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 17
= 1526 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
= 7 7661
imp 7675 89
all 7676
imp 7677 89
+ 7666 5
= 1526 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 104
imp 7674 7687
all 7688
all 7689
= 1603 640
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 638 7695
imp 7696 89
= 1603 789
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 788 7702
imp 7703 89
imp 7704 104
imp 7697 7705
all 7706
all 7707
all 7708
spec 802 279 1744
spec 7709 843 7710
spec 7690 337 7711
spec 7659 112 7712
spec 7629 1 7713
mp 7600 7714 1744
mp 7573 7715 1744
subst 7588 112 1 7716 1744
intro 7717
* 6 1476
s 7719
= 169 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 1302 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
= 1 259
refl 337
law 7735
subst 7734 337 5 7558 7736
subst 7733 5 337 7737 1744
mp 7573 7718 7738
subst 7557 337 5 7558 7739
mp 6908 1744 7740
intro 7741
mp 7471 7542 7742
intro 7743
dne 7744
intro 7745
intro 7746
gen 7747
gen 7748
mp 7235 7469 7749
intro 7750
intro 7751
mp 7257 1744 1744
intro 7753
intro 7754
mp 7259 1744 7755
intro 7756
dne 7757
mp 7257 7752 7758
intro 7759
mp 7253 1744 1744
intro 7761
intro 7762
mp 7259 1744 7763
intro 7764
dne 7765
mp 7253 7760 7766
intro 7767
mp 7260 7768 1744
mp 7468 1744 7769
intro 7770
gen 7771
mp 7262 7461 7772
intro 7773
dne 7774
mp 7238 1744 7775
intro 7776
gen 7777
mp 7214 7231 7778
intro 7779
dne 7780
mp 7212 1744 7781
intro 7782
gen 7783
mp 7131 7201 7784
intro 7785
dne 7786
intro 7787
= 25 168
imp 7789 89
all 7790
imp 7791 89
imp 186 108
imp 7792 7793
spec 124 193 7403
spec 7794 17 7795
spec 102 1 1744
mp 102 7796 7797
mp 601 7798 1744
mp 463 7788 7799
intro 7800
intro 7801
gen 7802
mp 7155 7200 7803
mp 7134 7142 7804
intro 7805
intro 7806
intro 7807
gen 7808
gen 7809
gen 7810
gen 7811
mp 836 7125 7812
intro 7813
+ 648 5
= 7815 337
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 788 7820
imp 7821 89
+ 648 17
= 7823 337
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 638 7828
imp 7829 89
= 304 7240
imp 7831 89
all 7832
imp 7833 89
* 7240 1
+ 7835 112
= 7836 259
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7834 7841
imp 7842 89
= 7 7240
imp 7844 89
all 7845
imp 7846 89
+ 7835 5
= 7848 259
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 4576
imp 7843 7856
* 7271 1
+ 7858 17
= 7859 696
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7275 7864
imp 7865 89
= 7 7271
imp 7867 89
all 7868
imp 7869 89
+ 7858 5
= 7871 696
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
imp 7878 104
imp 7866 7879
all 7880
= 759 843
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 758 7886
imp 7887 89
= 487 843
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 485 7893
imp 7894 89
imp 7895 104
imp 7888 7896
all 7897
all 7898
spec 778 127 1744
spec 7899 264 7900
spec 7881 5 7901
spec 7857 1 7902
+ 7245 5
= 259 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7847 7909
imp 7910 89
imp 7911 7855
* 691 1
+ 7913 5
= 7914 696
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 695 7919
imp 7920 89
imp 705 7921
all 7922
= 843 271
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 269 7928
imp 7929 89
= 501 843
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 269 7935
imp 7936 89
imp 7930 7937
all 7938
all 7939
spec 783 127 1744
spec 7940 112 7941
spec 7923 17 7942
spec 7912 5 7943
mp 647 7944 1744
mp 7830 7903 7945
spec 7912 1 7943
mp 796 7947 1744
mp 7822 7946 7948
intro 7949
intro 7950
gen 7951
gen 7952
gen 7953
gen 7954
gen 7955
mp 803 7814 7956
intro 7957
mp 269 1744 1744
intro 7959
intro 7960
mp 277 1744 7961
intro 7962
dne 7963
mp 269 1744 7964
mp 275 1744 1744
intro 7966
intro 7967
mp 277 1744 7968
intro 7969
dne 7970
spec 7825 1 1744
* 606 5
+ 7973 17
= 7974 1
= 1 337
refl 127
law 7977
subst 7976 127 271 1744 7978
= 7974 42
= 648 639
spec 66 265 1744
spec 7981 1 7982
refl 501
law 7984
subst 7980 500 270 7983 7985
subst 7975 271 127 7979 7986
mp 502 7972 7987
intro 7988
mp 7827 1744 7989
intro 7990
gen 7991
mp 274 7971 7992
intro 7993
dne 7994
mp 505 7965 7995
intro 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 784 7958 8002
intro 8003
imp 745 89
all 8005
+ 306 17
= 741 8007
+ 1 127
= 8009 4224
= 127 112
imp 8010 8011
= 4204 13
= 337 5
imp 8013 8014
all 8015
spec 46 112 1744
spec 8016 17 8017
spec 8012 306 8018
+ 4868 127
= 8020 1
= 259 1
* 736 1
+ 8023 112
+ 4868 112
= 8024 8025
imp 463 4576
imp 121 8027
spec 214 5 1744
spec 8028 1 8029
= 304 736
imp 8031 89
all 8032
imp 8033 89
= 735 940
imp 8035 89
all 8036
imp 8037 89
+ 1082 112
= 8039 259
+ 8023 127
= 8041 259
imp 8042 204
imp 8040 8043
imp 8038 8044
= 2160 2231
imp 8046 89
all 8047
imp 8048 89
+ 1205 127
= 8050 696
* 940 1
+ 8052 337
= 8053 696
imp 8054 204
imp 8051 8055
imp 8049 8056
all 8057
= 2763 2316
imp 8059 89
all 8060
imp 8061 89
+ 2277 337
= 8063 843
* 2231 1
+ 8065 17
= 8066 843
imp 8067 204
imp 8064 8068
imp 8062 8069
all 8070
all 8071
= 735 2399
imp 8073 89
all 8074
imp 8075 89
+ 2359 112
= 8077 279
* 2316 1
+ 8079 17
= 8080 279
imp 8081 204
imp 8078 8082
imp 8076 8083
all 8084
all 8085
all 8086
= 741 1476
= 744 1476
imp 8089 204
imp 8088 8090
imp 740 8091
all 8092
all 8093
all 8094
all 8095
spec 753 337 1744
spec 8096 127 8097
spec 8087 17 8098
spec 8072 112 8099
spec 8058 1 8100
spec 8045 5 8101
mp 8034 8102 1744
mp 745 8103 1744
mp 742 8104 1744
mp 108 8030 8105
= 2160 940
imp 8107 89
all 8108
imp 8109 89
= 8020 259
= 8024 259
imp 8112 463
imp 8111 8113
imp 8110 8114
= 2763 2231
imp 8116 89
all 8117
imp 8118 89
+ 1205 337
= 8120 696
+ 8052 127
= 8122 696
imp 8123 204
imp 8121 8124
imp 8119 8125
all 8126
= 6175 2316
imp 8128 89
all 8129
imp 8130 89
+ 2277 259
= 8132 843
imp 8133 8068
imp 8131 8134
all 8135
all 8136
spec 8087 112 8098
spec 8137 17 8138
spec 8127 5 8139
spec 8115 1 8140
mp 740 8141 1744
mp 742 8142 1744
mp 745 8143 1744
mp 204 8106 8144
subst 3341 5 1 8145 3349
subst 3220 1 5 8146 3222
refl 8007
law 8148
subst 8026 5 1 8147 8149
= 1 8039
refl 744
law 8152
subst 8151 744 337 1744 8153
subst 8022 744 8007 8150 8154
subst 8021 337 8007 8155 1744
mp 8008 8019 8156
mp 4743 1744 8157
intro 8158
gen 8159
mp 8006 1744 8160
intro 8161
dne 8162
mp 37 1744 8163
intro 8164
gen 8165
mp 762 1744 8166
intro 8167
dne 8168
intro 8169
mp 770 1744 1744
intro 8171
intro 8172
mp 772 1744 8173
intro 8174
dne 8175
mp 770 8170 8176
intro 8177
mp 485 1744 1744
intro 8179
intro 8180
mp 772 1744 8181
intro 8182
dne 8183
mp 485 8178 8184
intro 8185
mp 773 8186 1744
intro 8187
mp 763 1744 1744
intro 8189
intro 8190
mp 765 1744 8191
intro 8192
dne 8193
mp 763 8188 8194
intro 8195
mp 758 1744 1744
intro 8197
intro 8198
mp 765 1744 8199
intro 8200
dne 8201
mp 758 8196 8202
intro 8203
mp 766 8204 1744
intro 8205
intro 8206
gen 8207
gen 8208
gen 8209
gen 8210
mp 779 8004 8211
intro 8212
s 8020
+ 8214 1
= 8215 8020
imp 8216 89
all 8217
imp 8218 89
spec 181 741 1744
+ 8039 1
= 8221 8020
imp 8222 89
all 8223
imp 8224 89
= 8215 8039
imp 8226 89
all 8227
imp 8228 89
+ 5216 337
s 8230
+ 8231 1
* 940 17
+ 8233 127
= 8232 8234
imp 8235 89
all 8236
imp 8237 89
+ 8234 1
= 8239 5
imp 8240 89
all 8241
imp 8242 89
= 8232 5
imp 8244 89
all 8245
imp 8246 89
imp 8243 8247
imp 8238 8248
* 2231 127
+ 8250 259
s 8251
+ 8252 1
= 8253 17
imp 8254 89
all 8255
imp 8256 89
= 8253 5
imp 8258 89
all 8259
imp 8260 89
imp 108 8261
imp 8257 8262
all 8263
s 741
spec 125 8265 1744
spec 8264 744 8266
spec 8249 741 8267
+ 4868 736
+ 8269 1
= 8270 8039
imp 8271 89
all 8272
imp 8273 89
= 8215 8269
imp 8275 89
all 8276
imp 8277 89
+ 5216 940
= 8232 8279
imp 8280 89
all 8281
imp 8282 89
+ 8279 1
= 8284 5
imp 8285 89
all 8286
imp 8287 89
imp 8288 8247
imp 8283 8289
+ 306 305
spec 8264 8291 8266
spec 8290 744 8292
+ 4868 305
+ 8294 1
= 8295 8269
imp 8296 89
all 8297
imp 8298 89
= 8215 8294
imp 8300 89
all 8301
imp 8302 89
+ 5216 736
= 8232 8304
imp 8305 89
all 8306
imp 8307 89
+ 8304 1
= 8309 5
imp 8310 89
all 8311
imp 8312 89
imp 8313 8247
imp 8308 8314
+ 306 303
spec 8264 8316 8266
spec 8315 8291 8317
= 8265 8316
= 8214 1
imp 8320 8247
spec 110 8265 1744
spec 8321 8316 8322
= 1 8294
addS 306 112
law 8325
refl 8316
law 8327
subst 8324 8316 8265 8326 8328
mp 8319 8323 8329
mp 8303 8318 8330
+ 4868 1
= 8332 4868
imp 8333 89
all 8334
imp 8335 89
+ 5216 1
= 8337 5216
imp 8338 89
all 8339
imp 8340 89
+ 5216 5
= 8309 8342
imp 8343 89
all 8344
imp 8345 89
imp 2741 8346
imp 8341 8347
+ 8250 1
= 8349 8250
imp 8350 89
all 8351
imp 8352 89
+ 8250 17
+ 8354 1
+ 8250 5
= 8355 8356
imp 8357 89
all 8358
imp 8359 89
imp 108 8360
imp 8353 8361
all 8362
+ 6289 1
= 8364 112
imp 8365 89
all 8366
imp 8367 89
+ 6289 17
+ 8369 1
= 8370 135
imp 8371 89
all 8372
imp 8373 89
imp 108 8374
imp 8368 8375
all 8376
all 8377
spec 144 306 1744
spec 8378 306 8379
spec 8363 303 8380
spec 8348 305 8381
spec 92 306 1744
mp 8336 8382 8383
mp 740 8384 1744
mp 8299 8331 8385
mp 8278 8293 8386
+ 1082 1
= 8388 8039
imp 8389 89
all 8390
imp 8391 89
= 8270 1082
imp 8393 89
all 8394
imp 8395 89
= 8284 8233
imp 8397 89
all 8398
imp 8399 89
+ 8233 1
= 8401 5
imp 8402 89
all 8403
imp 8404 89
imp 8405 8288
imp 8400 8406
+ 8250 2231
+ 8408 1
= 8409 17
imp 8410 89
all 8411
imp 8412 89
= 8409 5
imp 8414 89
all 8415
imp 8416 89
imp 108 8417
imp 8413 8418
all 8419
spec 125 8291 1744
spec 8420 743 8421
spec 8407 744 8422
* 736 168
+ 8424 1
= 8425 1082
imp 8426 89
all 8427
imp 8428 89
= 8270 8424
imp 8430 89
all 8431
imp 8432 89
* 940 303
= 8284 8434
imp 8435 89
all 8436
imp 8437 89
+ 8434 1
= 8439 5
imp 8440 89
all 8441
imp 8442 89
imp 8443 8288
imp 8438 8444
* 305 6
spec 8420 8446 8421
spec 8445 743 8447
= 8291 8446
= 8269 1
imp 8450 8288
spec 110 8291 1744
spec 8451 8446 8452
= 1 8424
mulS 305 5
law 8455
refl 8446
law 8457
subst 8454 8446 8291 8456 8458
mp 8449 8453 8459
mp 8433 8448 8460
= 8439 1205
imp 8462 89
all 8463
imp 8464 89
imp 1755 8465
imp 5215 8466
= 6175 2231
imp 8468 89
all 8469
imp 8470 89
* 2231 17
+ 8472 1
= 8473 2277
imp 8474 89
all 8475
imp 8476 89
imp 108 8477
imp 8471 8478
all 8479
= 6188 112
imp 8481 89
all 8482
imp 8483 89
* 2316 17
+ 8485 1
= 8486 148
imp 8487 89
all 8488
imp 8489 89
imp 108 8490
imp 8484 8491
all 8492
all 8493
spec 157 305 1744
spec 8494 305 8495
spec 8480 6 8496
spec 8467 1 8497
mp 5211 8498 5249
mp 186 8499 1744
mp 8429 8461 8500
mp 8396 8423 8501
= 744 744
spec 8390 17 1744
mp 8503 8504 8153
intro 8505
mp 8392 8502 8506
mp 8274 8387 8507
mp 8229 8268 8508
= 744 741
= 8039 1
imp 8511 8243
spec 110 744 1744
spec 8512 741 8513
= 1 8020
refl 741
law 8516
subst 8515 741 337 1744 8517
subst 8511 337 741 8518 1744
mp 8510 8514 8519
mp 8225 8509 8520
mp 8219 8220 8521
intro 8522
imp 204 89
spec 221 1 1744
spec 220 5 8525
mp 8524 8526 1744
mp 186 8523 8527
intro 8528
dne 8529
intro 8530
intro 8531
intro 8532
gen 8533
gen 8534
gen 8535
gen 8536
gen 8537
gen 8538
mp 754 8213 8539
intro 8540
+ 5 270
= 8542 127
spec 7398 270 1744
* 5 606
+ 17 8545
= 8546 1
spec 1833 270 1834
subst 8547 271 127 7979 8548
mp 8543 8544 8549
intro 8550
mp 7400 1744 8551
intro 8552
gen 8553
mp 274 7971 8554
intro 8555
dne 8556
intro 8557
gen 8558
gen 8559
gen 8560
gen 8561
mp 734 8541 8562
intro 8563
* 6 337
s 8565
* 8566 1
* 7240 17
s 8568
= 8567 8569
imp 8570 89
all 8571
imp 8572 89
imp 336 8573
all 8574
imp 8575 89
all 8576
imp 204 550
imp 376 8578
all 8579
* 6 259
s 8581
* 8582 1
* 5885 17
s 8584
= 8583 8585
imp 8586 89
all 8587
imp 8588 89
imp 601 8589
all 8590
imp 8591 89
all 8592
imp 8593 89
imp 8580 8594
imp 542 8595
spec 620 17 1744
spec 8596 5 8597
mp 671 8598 1744
mp 678 8599 1744
+ 7245 112
= 5 8601
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 7834 8606
imp 8607 89
imp 852 6908
imp 263 8609
all 8610
all 8611
imp 8612 89
imp 8608 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
s 7973
* 605 337
+ 8620 17
* 8619 8621
+ 337 8622
= 8623 640
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 638 8628
imp 8629 89
* 7271 112
s 8631
* 7270 696
+ 8633 127
* 8632 8634
+ 696 8635
= 8636 698
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 695 8641
imp 8642 89
imp 705 8643
imp 689 8644
all 8645
all 8646
imp 8647 89
imp 8630 8648
imp 8649 89
s 500
* 264 127
+ 8652 5
* 8651 8653
+ 127 8654
spec 8616 8655 1744
= 25 605
imp 8657 89
all 8658
imp 8659 89
imp 121 2723
spec 175 5 1744
spec 8661 264 8662
= 128 605
imp 8664 89
all 8665
imp 8666 89
= 25 127
imp 8668 89
all 8669
imp 8670 89
= 113 337
imp 8672 89
all 8673
imp 8674 89
imp 2029 121
imp 8675 8676
imp 108 807
imp 2758 8678
all 8679
spec 125 5 1744
spec 8680 112 8681
spec 8677 264 8682
mp 8671 8683 1744
+ 5783 1
= 8685 605
imp 8686 89
all 8687
imp 8688 89
= 128 5783
imp 8690 89
all 8691
imp 8692 89
* 51 337
= 1281 8694
imp 8695 89
all 8696
imp 8697 89
+ 8694 1
= 8699 5
imp 8700 89
all 8701
imp 8702 89
imp 8703 2029
imp 8698 8704
spec 2682 5344 2683
spec 8705 264 8706
= 112 5344
imp 4744 2029
spec 110 112 1744
spec 8709 5344 8710
= 1 5783
spec 56 112 1744
refl 5344
law 8714
subst 8712 5344 112 8713 8715
mp 8708 8711 8716
mp 8693 8707 8717
= 128 127
imp 8719 89
all 8720
imp 8721 89
= 372 303
imp 8723 89
all 8724
imp 8725 89
= 372 305
imp 8727 89
all 8728
imp 8729 89
= 8699 306
imp 8731 89
all 8732
imp 8733 89
imp 2029 8734
imp 8730 8735
= 372 736
imp 8737 89
all 8738
imp 8739 89
+ 4954 1
= 8741 1082
imp 8742 89
all 8743
imp 8744 89
imp 108 8745
imp 8740 8746
all 8747
= 8741 148
imp 8749 89
all 8750
imp 8751 89
imp 108 8752
imp 671 8753
all 8754
all 8755
spec 157 51 1744
spec 8756 168 8757
spec 8748 112 8758
spec 8736 112 8759
spec 430 17 1744
mp 8726 8760 8761
spec 92 112 1744
mp 8722 8762 8763
mp 8689 8718 8764
mp 8667 8684 8765
mp 8660 8663 8766
mp 638 1744 8767
* 1 8653
+ 8769 127
* 8770 265
+ 8771 5
= 8655 8772
spec 8625 8770 1744
s 648
* 8775 8621
+ 337 8776
* 1 8621
+ 8778 337
* 8779 606
+ 8780 17
= 8777 8781
s 7835
* 7239 259
+ 8784 5
* 8783 8785
+ 259 8786
* 1 8785
+ 8788 259
* 8789 7240
+ 8790 5
= 8787 8791
all 8792
s 7858
* 7270 17
+ 8795 5
* 8794 8796
+ 17 8797
* 1 8796
+ 8799 17
* 8800 7271
+ 8801 5
= 8798 8802
all 8803
all 8804
spec 633 264 1744
spec 8805 127 8806
spec 8793 5 8807
spec 8782 1 8808
mp 8773 8774 8809
intro 8810
mp 8627 8768 8811
intro 8812
mp 8630 1744 8813
= 7913 8635
imp 8815 89
all 8816
imp 8817 89
* 6451 1
= 8819 5
imp 8820 89
all 8821
imp 8822 89
+ 843 5
= 8824 6488
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 6487 8829
imp 8830 89
imp 8823 8831
imp 6495 8832
+ 8784 112
* 8569 8834
= 169 6497
imp 8836 89
all 8837
imp 8838 89
+ 6502 17
= 279 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8839 8845
imp 8846 89
* 6497 1
= 8848 5
imp 8849 89
all 8850
imp 8851 89
+ 279 5
= 8853 8840
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8839 8858
imp 8859 89
imp 8852 8860
imp 8847 8861
all 8862
= 169 7017
imp 8864 89
all 8865
imp 8866 89
+ 7022 17
= 1476 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
* 7017 1
= 8876 5
imp 8877 89
all 8878
imp 8879 89
+ 1476 5
= 8881 8868
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8867 8886
imp 8887 89
imp 8880 8888
imp 8875 8889
all 8890
all 8891
= 1302 640
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 638 8897
imp 8898 89
+ 1302 5
= 8900 640
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 638 8905
imp 8906 89
imp 652 8907
imp 8899 8908
all 8909
all 8910
all 8911
spec 666 259 1744
spec 8912 337 8913
spec 8892 5 8914
spec 8863 1 8915
spec 8833 8835 8916
mp 705 8917 1744
= 7913 8632
imp 8919 89
all 8920
imp 8921 89
* 940 696
s 8923
* 8924 127
s 8925
= 8819 8926
imp 8927 89
all 8928
imp 8929 89
* 8926 5
= 8819 8931
imp 8932 89
all 8933
imp 8934 89
imp 8930 8935
= 8848 17
imp 8937 89
all 8938
imp 8939 89
= 8848 69
imp 8941 89
all 8942
imp 8943 89
imp 8940 8944
all 8945
spec 455 8566 1744
spec 8946 8569 8947
spec 8936 8834 8948
* 6 696
s 8950
* 8951 1
= 8952 8926
imp 8953 89
all 8954
imp 8955 89
imp 1336 8956
spec 8957 5 1744
mp 689 8958 1744
mp 8922 8949 8959
mp 8818 8918 8960
intro 8961
intro 8962
gen 8963
gen 8964
mp 8647 8814 8965
intro 8966
mp 8650 8656 8967
intro 8968
mp 8618 1744 8969
intro 8970
gen 8971
mp 8577 8600 8972
intro 8973
dne 8974
intro 8975
intro 8976
intro 8977
gen 8978
gen 8979
gen 8980
gen 8981
mp 729 8564 8982
intro 8983
mp 638 1744 1744
intro 8985
intro 8986
mp 646 1744 8987
intro 8988
dne 8989
mp 638 1744 8990
mp 644 1744 1744
intro 8992
intro 8993
mp 646 1744 8994
intro 8995
dne 8996
+ 259 17
= 8998 8601
imp 8999 89
all 9000
imp 9001 89
= 7835 17
imp 9003 89
all 9004
+ 696 112
+ 7276 127
= 9006 9007
imp 9008 89
all 9009
imp 9010 89
* 8 7240
+ 9012 112
= 8998 9013
spec 9009 8 1744
* 18 7271
+ 9016 127
= 4224 9017
* 5 7240
+ 9019 112
= 1 696
refl 259
law 9022
subst 9021 259 9020 1744 9023
* 17 7271
+ 9025 127
+ 9026 1
= 9027 9017
* 7271 5
= 1 9029
refl 7835
law 9031
subst 9030 7835 17 1744 9032
subst 2968 17 7835 9033 2980
+ 9026 9029
= 9035 1
* 127 337
* 1 9037
* 5 9037
+ 338 112
+ 9039 9040
+ 5 9041
+ 3327 9042
+ 9038 9043
+ 1 9044
= 1 9017
= 9017 1
+ 9039 338
+ 5 9048
+ 3327 9049
+ 9038 9050
+ 1 9051
+ 9052 112
* 337 259
* 5 9054
* 17 9054
+ 9056 4745
+ 17 9057
+ 988 9058
+ 9055 9059
+ 5 9060
+ 9061 127
= 9062 1
+ 9051 112
+ 1 9064
+ 9060 127
+ 5 9066
= 9067 8
= 9066 1
+ 9050 112
+ 9038 9070
+ 9059 127
+ 9055 9072
+ 9055 1
= 9073 9074
= 9072 1
+ 9049 112
+ 3327 9077
+ 9058 127
+ 988 9079
+ 988 1
= 9080 9081
= 9079 1
+ 9048 112
+ 5 9084
+ 9057 127
+ 17 9086
= 9087 25
+ 9057 1
+ 4745 1
+ 9056 9090
= 9089 9091
* 259 696
* 112 9093
+ 9094 5
+ 9095 1
+ 9094 8
= 9096 9097
all 9098
spec 23 9039 1744
spec 9099 338 9100
spec 9092 112 9101
refl 9085
law 9103
subst 9088 9084 9041 9102 9104
+ 9058 1
+ 17 9089
= 9106 9107
+ 112 8
= 159 9109
all 9110
spec 23 5 1744
spec 9111 9048 9112
spec 9108 112 9113
subst 9083 9085 9042 9105 9114
refl 9078
law 9116
subst 9082 9077 9042 9115 9117
+ 9059 1
+ 988 9106
= 9119 9120
* 17 696
+ 9122 5
+ 9123 1
+ 9122 8
= 9124 9125
all 9126
spec 23 3327 1744
spec 9127 9049 9128
spec 9121 112 9129
subst 9076 9078 9043 9118 9130
refl 9071
law 9132
subst 9075 9070 9043 9131 9133
+ 9060 1
+ 9055 9119
= 9135 9136
* 17 9093
+ 9138 5
+ 9139 1
+ 9138 8
= 9140 9141
all 9142
spec 23 9038 1744
spec 9143 9050 9144
spec 9137 112 9145
subst 9069 9071 9044 9134 9146
refl 9065
law 9148
subst 9068 9064 9044 9147 9149
+ 9061 1
+ 5 9135
= 9151 9152
spec 23 1 1744
spec 22 9051 9154
spec 9153 112 9155
subst 9063 9065 9045 9150 9156
= 9017 8009
= 9016 1
+ 9037 337
+ 51 9160
* 13 9161
+ 5 17
+ 9054 259
+ 51 9164
* 9163 9165
= 9166 1
+ 9038 3327
+ 1 9168
+ 9169 9049
+ 9055 988
+ 5 9171
+ 9172 9058
= 9173 1
+ 9168 9049
+ 1 9175
+ 9171 9058
+ 5 9177
= 9178 8
+ 9171 1
+ 9055 9081
= 9180 9181
spec 9143 3327 9144
spec 9182 9049 9183
refl 9176
law 9185
subst 9179 9175 9051 9184 9186
+ 9172 1
+ 5 9180
= 9188 9189
spec 22 9168 9154
spec 9190 9049 9191
subst 9174 9176 9052 9187 9192
* 1 9161
* 5 9161
+ 9194 9195
* 5 9165
* 17 9165
+ 9197 9198
= 9199 1
+ 9169 9195
+ 9172 9198
= 9202 9188
= 9198 1
* 5 51
* 5 9160
+ 9205 9206
* 17 51
* 17 9164
+ 9208 9209
= 9210 1
+ 5 9206
+ 17 9209
= 9213 25
+ 9054 1
* 17 9215
+ 9056 70
= 9216 9217
* 112 8
+ 148 444
= 9219 9220
all 9221
spec 74 5 1744
spec 9222 9037 9223
spec 9218 337 9224
refl 9212
law 9226
subst 9214 9206 9048 9225 9227
+ 1 9209
= 9210 9229
refl 9207
law 9231
subst 9230 9205 5 3931 9232
subst 9211 9212 9049 9228 9233
* 17 372
+ 9208 70
= 9235 9236
spec 9222 51 9223
spec 9237 9160 9238
subst 9204 9207 9049 9234 9239
refl 9201
law 9241
subst 9203 9195 9049 9240 9242
+ 1 9198
= 9199 9244
= 9197 1
* 1 9160
+ 52 9247
* 5 9164
+ 9205 9249
= 9250 1
+ 1 9247
+ 5 9249
= 9253 8
* 5 9215
+ 9055 59
= 9255 9256
spec 74 1 1744
spec 73 9037 9258
spec 9257 337 9259
refl 9252
law 9261
subst 9254 9247 9168 9260 9262
+ 1 9249
= 9250 9264
spec 53 1 1744
refl 9248
law 9267
subst 9265 52 1 9266 9268
subst 9251 9252 9169 9263 9269
* 5 372
+ 9205 59
= 9271 9272
spec 73 51 9258
spec 9273 9160 9274
subst 9246 9248 9169 9270 9275
refl 9196
law 9277
subst 9245 9194 9169 9276 9278
subst 9200 9201 9170 9243 9279
* 9163 1
+ 59 70
= 9281 9282
spec 80 1 1744
spec 79 5 9284
spec 9283 9161 9285
subst 9167 9196 9170 9280 9286
subst 9167 9170 9052 9193 9287
* 13 7240
* 9163 7271
= 9290 9281
= 7271 1
+ 9160 51
+ 9164 51
= 9294 1
+ 51 337
+ 9037 9296
+ 9054 372
+ 51 9215
= 9298 9299
+ 9093 8
+ 9093 1
+ 5 9302
= 9301 9303
all 9304
spec 34 9037 1744
spec 9305 51 9306
spec 9300 337 9307
+ 9037 4266
+ 259 51
+ 9054 9310
= 9311 9215
+ 1 259
= 1337 9313
spec 15 337 1744
spec 9314 51 9315
refl 9309
law 9317
subst 9312 4266 9296 9316 9318
+ 9164 1
+ 9054 1337
= 9320 9321
+ 9093 5
+ 9323 1
= 9324 9301
all 9325
spec 23 9037 1744
spec 9326 337 9327
spec 9322 51 9328
subst 9295 9309 9297 9319 9329
subst 9295 9297 9161 9308 9330
s 9160
= 1 9294
+ 9160 0
s 9334
+ 9164 0
s 9336
= 9337 193
add0 9160
law 9339
refl 9335
law 9341
subst 9338 9334 9160 9340 9342
addS 9160 0
law 9344
subst 9295 9335 9332 9343 9345
refl 9293
law 9347
subst 9333 9293 9332 9346 9348
= 7271 193
= 7270 1
* 4252 337
* 9296 259
= 9353 1
+ 337 9037
spec 9314 9037 9315
+ 8694 9037
* 51 259
+ 9358 9054
+ 1 9054
= 9359 9360
spec 56 337 1744
refl 9357
law 9363
subst 9361 8694 337 9362 9364
* 9296 1
+ 55 3392
= 9366 9367
* 1759 1
+ 55 59
= 9369 9370
all 9371
spec 80 51 1744
spec 9372 127 9373
spec 9368 337 9374
subst 9354 9357 9355 9365 9375
subst 9354 9355 9160 9356 9376
= 7270 2152
= 736 1
= 1 4266
= 4266 1
+ 127 0
s 9382
= 3842 193
add0 127
law 9385
refl 9383
law 9387
subst 9384 9382 127 9386 9388
addS 127 0
law 9390
subst 9381 9383 305 9389 9391
refl 4264
law 9393
subst 9380 4264 305 9392 9394
subst 9379 4264 4252 4269 9395
refl 7239
law 9397
subst 9378 305 4252 9396 9398
subst 9351 9352 9160 9377 9399
refl 7240
law 9401
subst 9350 7239 9160 9400 9402
subst 9292 9332 9293 9349 9403
subst 9292 9293 9161 9331 9404
refl 9289
law 9406
subst 9291 7240 9161 9405 9407
= 9016 7276
spec 1833 1 1834
refl 9012
law 9411
subst 9409 8 13 9410 9412
subst 9159 9289 9162 9408 9413
subst 9159 9162 9052 9288 9414
refl 9013
law 9416
subst 9158 9012 9052 9415 9417
subst 9047 9053 9045 9157 9418
subst 9046 9013 9045 9419 9417
+ 9042 9169
+ 4745 127
+ 9056 9422
+ 17 9423
+ 9424 9172
= 9425 1
+ 3327 9041
+ 9038 9427
+ 1 9428
+ 5 9429
+ 988 9423
+ 9055 9431
+ 5 9432
+ 17 9433
= 9434 1
+ 5 9428
+ 1 9436
+ 17 9432
+ 5 9438
= 9439 8
= 9438 1
+ 5 9427
+ 9038 9442
+ 17 9431
+ 9055 9444
= 9445 9074
+ 17 9081
+ 988 25
= 9447 9448
+ 5 113
= 9109 9450
all 9451
spec 34 5 1744
spec 9452 3327 9453
spec 9449 9041 9454
refl 9443
law 9456
subst 9446 9442 9043 9455 9457
+ 17 9074
+ 9055 25
= 9459 9460
spec 9452 9038 9453
spec 9461 9427 9462
subst 9441 9443 9044 9458 9463
refl 9437
law 9465
subst 9440 9436 9044 9464 9466
spec 9452 1 9453
spec 32 9428 9468
subst 9435 9437 9045 9467 9469
+ 9041 9169
+ 5 9471
+ 9423 9172
+ 17 9473
= 9474 25
= 9473 1
+ 3327 9040
+ 9038 9477
+ 1 9478
+ 9039 9479
+ 988 9422
+ 9055 9481
+ 5 9482
+ 9056 9483
= 9484 1
+ 9039 9478
+ 1 9486
+ 9056 9482
+ 5 9488
= 9489 8
= 9488 1
+ 9039 9477
+ 9038 9492
+ 9056 9481
+ 9055 9494
= 9495 9074
+ 9056 9081
+ 9056 1
+ 988 9498
= 9497 9499
+ 9094 1
+ 5 9501
= 9097 9502
all 9503
spec 34 9039 1744
spec 9504 3327 9505
spec 9500 9040 9506
refl 9493
law 9508
subst 9496 9492 9427 9507 9509
+ 9056 9074
+ 9055 9498
= 9511 9512
spec 9504 9038 9505
spec 9513 9477 9514
subst 9491 9493 9428 9510 9515
refl 9487
law 9517
subst 9490 9486 9428 9516 9518
+ 9056 8
+ 5 9498
= 9520 9521
spec 9504 1 9505
spec 9522 9478 9523
subst 9485 9487 9429 9519 9524
+ 9040 9169
+ 9039 9526
+ 9422 9172
+ 9056 9528
= 9529 9498
= 9528 1
+ 3327 112
+ 9038 9532
+ 1 9533
+ 338 9534
+ 988 127
+ 9055 9536
+ 5 9537
+ 4745 9538
= 9539 1
+ 338 9533
+ 1 9541
+ 4745 9537
+ 5 9543
= 9544 8
= 9543 1
+ 338 9532
+ 9038 9547
+ 4745 9536
+ 9055 9549
= 9550 9074
+ 4745 9081
+ 988 9090
= 9552 9553
+ 5495 8
+ 5495 1
+ 5 9556
= 9555 9557
all 9558
spec 34 338 1744
spec 9559 3327 9560
spec 9554 112 9561
refl 9548
law 9563
subst 9551 9547 9477 9562 9564
+ 4745 9074
+ 9055 9090
= 9566 9567
spec 9559 9038 9560
spec 9568 9532 9569
subst 9546 9548 9478 9565 9570
refl 9542
law 9572
subst 9545 9541 9478 9571 9573
+ 4745 8
+ 5 9090
= 9575 9576
spec 9559 1 9560
spec 9577 9533 9578
subst 9540 9542 9479 9574 9579
+ 112 9169
+ 338 9581
+ 127 9172
+ 4745 9583
= 9584 9090
= 9583 1
+ 112 9168
+ 1 9587
+ 127 9171
+ 5 9589
= 9590 8
= 9589 1
+ 112 3327
+ 9038 9593
+ 127 988
+ 9055 9595
= 9596 9074
= 128 8009
spec 15 112 1744
spec 9598 3327 9599
refl 9594
law 9601
subst 9597 9593 9532 9600 9602
+ 127 9074
+ 9055 128
= 9604 9605
+ 337 8
+ 5 1281
= 9607 9608
all 9609
spec 34 112 1744
spec 9610 9038 9611
spec 9606 3327 9612
subst 9592 9594 9533 9603 9613
refl 9588
law 9615
subst 9591 9587 9533 9614 9616
spec 9610 1 9611
spec 4259 9168 9618
subst 9586 9588 9534 9617 9619
refl 9582
law 9621
subst 9585 9581 9534 9620 9622
+ 9422 1
+ 4745 128
= 9624 9625
+ 5495 5
+ 9627 1
= 9628 9555
all 9629
spec 23 338 1744
spec 9630 112 9631
spec 9626 9169 9632
subst 9531 9582 9535 9623 9633
subst 9531 9535 9479 9580 9634
refl 9527
law 9636
subst 9530 9526 9479 9635 9637
+ 9423 1
+ 9056 9624
= 9639 9640
spec 9099 9040 9100
spec 9641 9169 9642
subst 9476 9527 9480 9638 9643
subst 9476 9480 9429 9525 9644
refl 9472
law 9646
subst 9475 9471 9429 9645 9647
+ 9424 1
+ 17 9639
= 9649 9650
spec 9111 9041 9112
spec 9651 9169 9652
subst 9426 9472 9430 9648 9653
subst 9426 9430 9045 9470 9654
+ 9042 7835
+ 9424 9029
= 9657 9649
= 9029 1
* 9161 1
* 9165 5
= 9661 1
* 9160 1
+ 55 9663
* 9164 5
+ 244 9665
= 9666 1
+ 1 9663
+ 5 9665
= 9669 8
= 9665 1
* 9037 1
+ 9672 3392
* 9054 5
* 259 5
+ 9674 9675
= 9676 1
+ 9038 3392
+ 9055 9675
= 9679 9074
* 259 1
= 9681 2152
spec 66 337 1744
spec 9682 1 9683
refl 9678
law 9685
subst 9680 3392 3327 9684 9686
+ 1 9675
= 9676 9688
= 9674 1
* 127 3327
* 337 988
= 9692 1
* 3304 337
* 338 1
* 5 3392
= 9695 9696
spec 85 127 4127
spec 9697 337 9698
* 3387 337
* 4141 259
= 9701 2152
= 3392 3327
spec 66 127 1744
spec 9703 1 9704
refl 9700
law 9706
subst 9702 3387 3304 9705 9707
= 1 9701
* 9675 1
* 259 59
= 9710 9711
all 9712
spec 86 127 1744
spec 9713 1 9714
spec 4144 337 9715
subst 9709 9700 9691 9716 9707
subst 9693 9700 9694 9708 9717
subst 9693 9694 9038 9699 9718
* 127 3392
* 337 9675
= 9721 3392
refl 9720
law 9723
subst 9722 3392 3327 9684 9724
* 9054 1
* 337 9681
= 9726 9727
spec 9713 337 9714
spec 9728 1 9729
subst 9690 9720 9691 9725 9730
subst 9690 9691 9038 9719 9731
refl 9673
law 9733
subst 9689 9672 9038 9732 9734
subst 9677 9678 9168 9687 9735
* 9164 1
+ 9726 9681
= 9737 9738
* 9323 1
* 9093 1
+ 9741 59
= 9740 9742
all 9743
spec 80 9037 1744
spec 9744 337 9745
spec 9739 1 9746
subst 9671 9673 9168 9736 9747
refl 9668
law 9749
subst 9670 9663 9168 9748 9750
+ 1 9665
= 9666 9752
spec 56 1 1744
refl 9664
law 9755
subst 9753 55 1 9754 9756
subst 9667 9668 9169 9751 9757
* 9165 1
+ 55 9737
= 9759 9760
spec 9372 9160 9373
spec 9761 1 9762
subst 9662 9664 9169 9758 9763
= 9029 64
subst 9765 7240 9161 9405 9032
subst 9659 9660 9169 9764 9766
refl 9656
law 9768
subst 9658 7835 9169 9767 9769
+ 1 9029
= 9035 9771
= 9026 1
= 9026 8009
= 9025 1
= 9025 70
refl 9019
law 9777
subst 9776 7240 9161 9405 9778
subst 9775 9195 9049 9240 9779
refl 9020
law 9781
subst 9774 9019 9049 9780 9782
subst 9773 9077 9042 9115 9783
+ 9020 7835
refl 9785
law 9786
subst 9772 9020 9042 9784 9787
subst 9036 9656 9421 9770 9788
subst 9036 9421 9045 9655 9789
subst 9036 9045 9013 9420 9790
subst 9028 7835 17 9034 9791
subst 9018 9020 259 9024 9792
mp 9014 9015 9793
intro 9794
mp 9011 1744 9795
intro 9796
gen 9797
mp 9005 1744 9798
intro 9799
dne 9800
mp 9002 1744 9801
intro 9802
gen 9803
mp 643 8997 9804
intro 9805
dne 9806
mp 657 8991 9807
intro 9808
intro 9809
intro 9810
gen 9811
gen 9812
gen 9813
gen 9814
gen 9815
mp 667 8984 9816
intro 9817
+ 3838 17
* 307 9819
+ 112 9820
= 9821 1
* 5 112
* 1 9823
* 17 112
* 1 9825
* 112 112
* 17 9827
* 1 9828
+ 17 9825
+ 5 9830
+ 9829 9831
+ 9826 9832
+ 9824 9833
+ 64 9834
* 5 9819
+ 9836 112
* 9837 305
+ 9838 17
= 1 9839
= 9839 1
+ 9829 9830
+ 9826 9842
+ 9824 9843
+ 64 9844
+ 9845 5
* 5 17
* 5 5634
* 112 127
* 5 9849
* 127 127
* 112 9851
* 5 9852
+ 112 9849
+ 9853 9854
+ 9850 9855
+ 9848 9856
+ 9847 9857
+ 9858 17
= 9859 1
+ 9844 5
+ 64 9861
+ 9857 17
+ 9847 9863
+ 9847 1
= 9864 9865
= 9863 1
+ 9843 5
+ 9824 9868
+ 9856 17
+ 9848 9870
+ 9848 1
= 9871 9872
= 9870 1
+ 9842 5
+ 9826 9875
+ 9855 17
+ 9850 9877
+ 9850 1
= 9878 9879
= 9877 1
+ 9830 5
+ 9829 9882
+ 9854 17
+ 9853 9884
+ 9853 1
= 9885 9886
= 9884 1
+ 5 9825
+ 17 9889
+ 112 25
+ 17 113
= 9891 9892
spec 4260 5 4261
spec 9893 9825 9894
+ 9825 5
+ 17 9896
+ 9849 17
+ 112 9898
= 9899 113
+ 9849 1
+ 1 9849
= 9901 9902
spec 15 9825 1744
spec 9903 5 9904
refl 9897
law 9906
subst 9900 9896 9889 9905 9907
+ 9854 1
+ 112 9901
= 9909 9910
spec 4279 9825 4280
spec 9911 5 9912
subst 9888 9897 9890 9908 9913
subst 9888 9890 9831 9895 9914
refl 9883
law 9916
subst 9887 9882 9831 9915 9917
+ 9855 1
+ 9853 9909
= 9919 9920
* 337 337
* 127 9922
* 17 9923
+ 9924 5
+ 9925 1
+ 9924 8
= 9926 9927
all 9928
spec 23 9829 1744
spec 9929 9830 9930
spec 9921 5 9931
subst 9881 9883 9832 9918 9932
refl 9876
law 9934
subst 9880 9875 9832 9933 9935
+ 9856 1
+ 9850 9919
= 9937 9938
* 17 9037
+ 9940 5
+ 9941 1
+ 9940 8
= 9942 9943
all 9944
spec 23 9826 1744
spec 9945 9842 9946
spec 9939 5 9947
subst 9874 9876 9833 9936 9948
refl 9869
law 9950
subst 9873 9868 9833 9949 9951
+ 9857 1
+ 9848 9937
= 9953 9954
* 17 948
+ 9956 5
+ 9957 1
+ 9956 8
= 9958 9959
all 9960
spec 23 9824 1744
spec 9961 9843 9962
spec 9955 5 9963
subst 9867 9869 9834 9952 9964
refl 9862
law 9966
subst 9866 9861 9834 9965 9967
+ 9858 1
+ 9847 9953
= 9969 9970
+ 9896 1
+ 9825 8
= 9972 9973
all 9974
spec 23 64 1744
spec 9975 9844 9976
spec 9971 5 9977
subst 9860 9862 9835 9968 9978
= 9839 42
= 9838 1
+ 9826 17
+ 64 9982
* 9983 4198
+ 9850 112
+ 9847 9985
* 9986 4252
= 9987 1
+ 64 9824
+ 9989 9843
+ 9847 9848
+ 9991 1
+ 9847 9872
= 9992 9993
spec 9975 9824 9976
spec 9994 9843 9995
* 64 4198
* 9982 4198
+ 9997 9998
* 9847 4252
* 9985 4252
+ 10000 10001
= 10002 1
+ 9989 9998
+ 9991 10001
= 10005 9992
= 10001 1
+ 9826 9829
+ 10008 9830
+ 9850 9853
+ 10010 1
+ 9850 9886
= 10011 10012
spec 9945 9829 9946
spec 10013 9830 10014
* 9826 4198
* 17 4198
+ 10016 10017
* 9850 4252
* 112 4252
+ 10019 10020
= 10021 1
+ 10008 10017
+ 10010 10020
= 10024 10011
= 10020 1
+ 9208 9825
* 112 51
+ 10028 9849
= 10029 9902
spec 53 17 1744
refl 10027
law 10032
subst 10030 9208 17 10031 10033
* 112 372
+ 10028 444
= 10035 10036
* 127 8
+ 3476 3387
= 10038 10039
all 10040
spec 74 17 1744
spec 10041 51 10042
spec 10037 112 10043
subst 10026 10027 9830 10034 10044
refl 10023
law 10046
subst 10025 10017 9830 10045 10047
+ 1 10020
= 10021 10049
= 10019 1
* 9826 51
* 9826 112
+ 10052 10053
* 9850 51
* 9850 127
+ 10055 10056
= 10057 1
+ 9826 10053
+ 9850 10056
= 10060 9879
= 10056 1
* 9825 112
* 1 10063
* 9849 127
* 5 10065
= 10066 59
* 9849 1
* 112 3387
= 10068 10069
all 4140
spec 86 17 1744
spec 10071 112 10072
spec 10070 112 10073
refl 10064
law 10075
subst 10067 10063 9828 10074 10076
* 9850 1
* 5 10068
= 10078 10079
spec 85 9825 4127
spec 10080 112 10081
subst 10062 10064 9829 10077 10082
refl 10059
law 10084
subst 10061 10053 9829 10083 10085
+ 1 10056
= 10057 10087
spec 53 9826 1744
refl 10054
law 10090
subst 10088 10052 9826 10089 10091
subst 10058 10059 10008 10086 10092
* 9850 372
+ 10055 10078
= 10094 10095
* 9940 8
* 9940 5
* 9940 1
+ 10098 10099
= 10097 10100
all 10101
spec 74 9826 1744
spec 10102 51 10103
spec 10096 112 10104
subst 10051 10054 10008 10093 10105
refl 10018
law 10107
subst 10050 10016 10008 10106 10108
subst 10022 10023 10009 10048 10109
* 9985 1
+ 10078 444
= 10111 10112
* 9941 1
+ 10099 59
= 10114 10115
all 10116
spec 80 9826 1744
spec 10117 17 10118
spec 10113 4198 10119
subst 10007 10018 10009 10110 10120
subst 10007 10009 9843 10015 10121
refl 10004
law 10123
subst 10006 9998 9843 10122 10124
+ 1 10001
= 10002 10126
= 10000 1
* 64 51
* 64 112
+ 10129 10130
* 9847 51
* 9847 127
+ 10132 10133
= 10134 1
+ 64 10130
+ 9847 10133
= 10137 9865
* 9847 1
* 5 70
= 10139 10140
spec 85 5 4127
spec 10141 112 10142
refl 10136
law 10144
subst 10138 10130 9824 10143 10145
+ 1 10133
= 10134 10147
spec 53 64 1744
refl 10131
law 10150
subst 10148 10129 64 10149 10151
subst 10135 10136 9989 10146 10152
* 9847 372
+ 10132 10139
= 10154 10155
* 9825 8
* 9825 5
* 9825 1
+ 10158 10159
= 10157 10160
all 10161
spec 74 64 1744
spec 10162 51 10163
spec 10156 112 10164
subst 10128 10131 9989 10153 10165
refl 9999
law 10167
subst 10127 9997 9989 10166 10168
subst 10003 10004 9990 10125 10169
* 9986 1
+ 10139 10111
= 10171 10172
* 9896 1
+ 10159 59
= 10174 10175
all 10176
spec 80 64 1744
spec 10177 9982 10178
spec 10173 4198 10179
subst 9988 9999 9990 10170 10180
subst 9988 9990 9845 9996 10181
* 9983 303
* 9986 305
= 10184 10171
= 305 1
spec 9598 51 9599
= 1 4264
= 4264 1
= 9383 193
add0 112
law 10191
refl 4231
law 10193
subst 10190 3963 112 10192 10194
addS 112 0
law 10196
subst 10189 4231 303 10195 10197
refl 4228
law 10199
subst 10188 4228 303 10198 10200
subst 10186 4228 4198 10187 10201
refl 10183
law 10203
subst 10185 303 4198 10202 10204
* 1 305
= 9838 10206
= 9837 1
+ 64 9826
+ 10209 17
+ 9847 9850
+ 10211 1
+ 9847 9879
= 10212 10213
spec 9975 9826 9976
spec 10214 17 10215
= 9837 4224
= 9836 1
* 1 9889
* 5 25
+ 9847 59
= 10220 10221
spec 73 5 9258
spec 10222 9825 10223
= 9836 59
= 9819 1
= 9819 42
spec 4131 17 4132
refl 623
law 10229
subst 10227 531 9825 10228 10230
subst 10226 9896 9889 9905 10231
refl 626
law 10233
subst 10225 623 9889 10232 10234
subst 10218 10219 10209 10224 10235
refl 627
law 10237
subst 10217 626 10209 10236 10238
subst 10208 10210 9983 10216 10239
refl 628
law 10241
subst 10207 627 9983 10240 10242
subst 9981 10183 9984 10205 10243
subst 9981 9984 9845 10182 10244
refl 629
law 10246
subst 9980 628 9845 10245 10247
subst 9841 9846 9835 9979 10248
subst 9840 629 9835 10249 10247
+ 9829 9889
+ 9826 10251
+ 9824 10252
+ 64 10253
+ 17 10254
+ 17 9849
+ 9853 10256
+ 9850 10257
+ 9848 10258
+ 9847 10259
+ 112 10260
= 10261 1
+ 17 10253
+ 64 10263
+ 112 10259
+ 9847 10265
= 10266 9865
= 10265 1
+ 17 10252
+ 9824 10269
+ 112 10258
+ 9848 10271
= 10272 9872
= 10271 1
+ 17 10251
+ 9826 10275
+ 112 10257
+ 9850 10277
= 10278 9879
= 10277 1
+ 9829 9890
+ 112 10256
+ 9853 10282
= 10283 9886
refl 10281
law 10285
subst 10284 9890 9831 9895 10286
+ 112 9886
+ 9853 113
= 10288 10289
spec 4260 9829 4261
spec 10290 9889 10291
subst 10280 10281 9832 10287 10292
refl 10276
law 10294
subst 10279 10275 9832 10293 10295
+ 112 9879
+ 9850 113
= 10297 10298
spec 4260 9826 4261
spec 10299 10251 10300
subst 10274 10276 9833 10296 10301
refl 10270
law 10303
subst 10273 10269 9833 10302 10304
+ 112 9872
+ 9848 113
= 10306 10307
spec 4260 9824 4261
spec 10308 10252 10309
subst 10268 10270 9834 10305 10310
refl 10264
law 10312
subst 10267 10263 9834 10311 10313
+ 112 9865
+ 9847 113
= 10315 10316
spec 4260 64 4261
spec 10317 10253 10318
subst 10262 10264 9835 10314 10319
= 9821 113
= 9820 1
+ 1 1109
+ 51 10323
* 10324 9889
+ 5 4123
+ 51 10326
* 10327 10256
= 10328 1
+ 9824 10008
+ 64 10330
+ 9889 10331
+ 9848 10010
+ 9847 10333
+ 10256 10334
= 10335 1
+ 9829 9825
+ 9826 10337
+ 9824 10338
+ 64 10339
+ 5 10340
+ 9853 9849
+ 9850 10342
+ 9848 10343
+ 9847 10344
+ 17 10345
= 10346 1
+ 5 10339
+ 64 10348
+ 17 10344
+ 9847 10350
= 10351 9865
= 10350 1
+ 5 10338
+ 9824 10354
+ 17 10343
+ 9848 10356
= 10357 9872
= 10356 1
+ 5 10337
+ 9826 10360
+ 17 10342
+ 9850 10362
= 10363 9879
+ 17 9886
+ 9853 25
= 10365 10366
spec 9452 9829 9453
spec 10367 9825 10368
refl 10361
law 10370
subst 10364 10360 10251 10369 10371
+ 17 9879
+ 9850 25
= 10373 10374
spec 9452 9826 9453
spec 10375 10337 10376
subst 10359 10361 10252 10372 10377
refl 10355
law 10379
subst 10358 10354 10252 10378 10380
+ 17 9872
+ 9848 25
= 10382 10383
spec 9452 9824 9453
spec 10384 10338 10385
subst 10353 10355 10253 10381 10386
refl 10349
law 10388
subst 10352 10348 10253 10387 10389
+ 17 9865
+ 9847 25
= 10391 10392
spec 9452 64 9453
spec 10393 10339 10394
subst 10347 10349 10254 10390 10395
+ 9825 10331
+ 5 10397
+ 9849 10334
+ 17 10399
= 10400 25
= 10399 1
+ 9825 10330
+ 64 10403
+ 9849 10333
+ 9847 10405
= 10406 9865
= 10405 1
+ 9825 10008
+ 9824 10409
+ 9849 10010
+ 9848 10411
= 10412 9872
= 10411 1
+ 9825 9829
+ 9826 10415
+ 9849 9853
+ 9850 10417
= 10418 9879
spec 9903 9829 9904
refl 10416
law 10421
subst 10419 10415 10337 10420 10422
+ 9849 9879
+ 9850 9901
= 10424 10425
+ 9037 8
+ 9037 1
+ 5 10428
= 10427 10429
all 10430
spec 34 9825 1744
spec 10431 9826 10432
spec 10426 9829 10433
subst 10414 10416 10338 10423 10434
refl 10410
law 10436
subst 10413 10409 10338 10435 10437
+ 9849 9872
+ 9848 9901
= 10439 10440
spec 10431 9824 10432
spec 10441 10008 10442
subst 10408 10410 10339 10438 10443
refl 10404
law 10445
subst 10407 10403 10339 10444 10446
+ 9849 9865
+ 9847 9901
= 10448 10449
spec 10431 64 10432
spec 10450 10330 10451
subst 10402 10404 10340 10447 10452
refl 10398
law 10454
subst 10401 10397 10340 10453 10455
+ 10256 1
+ 17 9901
= 10457 10458
spec 9111 9825 9112
spec 10459 10331 10460
subst 10336 10398 10341 10456 10461
subst 10336 10341 10254 10396 10462
* 51 9889
* 10323 9889
+ 10464 10465
* 51 10256
* 10326 10256
+ 10467 10468
= 10469 1
+ 9889 10465
+ 10256 10468
= 10472 10457
= 10468 1
+ 9824 9829
+ 10209 10475
+ 9848 9853
+ 10211 10477
= 10478 1
+ 9826 10475
+ 64 10480
+ 9850 10477
+ 9847 10482
= 10483 9865
+ 9850 9872
+ 9848 9879
= 10485 10486
+ 9940 1
+ 5 10488
= 9943 10489
all 10490
spec 34 9826 1744
spec 10491 9824 10492
spec 10487 9829 10493
refl 10481
law 10495
subst 10484 10480 10330 10494 10496
spec 10214 10475 10215
subst 10479 10481 10331 10497 10498
* 1109 9889
+ 10219 10500
* 5 10256
* 4123 10256
+ 10502 10503
= 10504 1
+ 10209 10500
+ 10211 10503
= 10507 10212
= 10503 1
* 1109 5
* 1109 9825
+ 10510 10511
* 4123 17
* 4123 9849
+ 10513 10514
= 10515 1
+ 9824 10511
+ 9848 10514
= 10518 9872
= 10514 1
* 112 9825
* 1 10521
* 127 9849
* 5 10523
= 10524 59
= 10523 1
* 531 112
* 3838 127
= 10528 3304
refl 10527
law 10530
subst 10529 531 9825 10228 10531
= 1 10528
* 3838 1
* 127 444
= 10534 10535
spec 4145 17 4146
spec 10536 112 10537
subst 10533 10527 10521 10538 10531
subst 10526 10527 10063 10532 10539
subst 10526 10063 9828 10074 10540
refl 10522
law 10542
subst 10525 10521 9828 10541 10543
spec 4126 9825 4128
subst 10520 10522 9829 10544 10545
refl 10517
law 10547
subst 10519 10511 9829 10546 10548
+ 1 10514
= 10515 10550
= 10513 1
* 1 148
* 5 146
= 10554 59
spec 4131 5 4132
refl 10553
law 10557
subst 10555 148 9823 10556 10558
spec 4126 5 4128
subst 10552 10553 9824 10559 10560
refl 10512
law 10562
subst 10551 10510 9824 10561 10563
subst 10516 10517 10475 10549 10564
* 4123 25
+ 10513 4124
= 10566 10567
* 17 337
* 10569 8
* 10569 5
* 10569 1
+ 10571 10572
= 10570 10573
all 10574
spec 74 1109 1744
spec 10575 5 10576
spec 10568 9825 10577
subst 10509 10512 10475 10565 10578
refl 10506
law 10580
subst 10508 10500 10475 10579 10581
+ 1 10503
= 10504 10583
refl 10501
law 10585
subst 10584 10219 10209 10224 10586
subst 10505 10506 10476 10582 10587
* 10326 1
+ 59 4124
= 10589 10590
spec 79 1109 9284
spec 10591 9889 10592
subst 10474 10501 10476 10588 10593
subst 10474 10476 10331 10499 10594
refl 10471
law 10596
subst 10473 10465 10331 10595 10597
+ 1 10468
= 10469 10599
= 10467 1
* 51 9825
+ 244 10602
* 51 9849
+ 4954 10604
= 10605 1
+ 5 10602
+ 17 10604
= 10608 25
spec 56 9825 1744
refl 10607
law 10611
subst 10609 10602 9825 10610 10612
+ 1 10604
= 10605 10614
spec 56 5 1744
refl 10603
law 10617
subst 10615 244 5 10616 10618
subst 10606 10607 9889 10613 10619
* 51 25
+ 4954 55
= 10621 10622
* 51 8
+ 244 55
= 10624 10625
all 10626
spec 74 51 1744
spec 10627 5 10628
spec 10623 9825 10629
subst 10601 10603 9889 10620 10630
refl 10466
law 10632
subst 10600 10464 9889 10631 10633
subst 10470 10471 10332 10598 10634
* 10327 1
+ 55 10589
= 10636 10637
spec 9372 10323 9373
spec 10638 9889 10639
subst 10329 10466 10332 10635 10640
subst 10329 10332 10254 10463 10641
* 10324 623
* 10327 9819
= 10644 10636
refl 10643
law 10646
subst 10645 623 9889 10232 10647
* 1 9819
= 9820 10649
= 307 1
+ 10323 51
+ 10326 51
= 10653 1
+ 51 1109
+ 1 10655
+ 5 372
+ 51 8
= 10657 10658
spec 34 1 1744
spec 33 51 10660
spec 10659 1109 10661
+ 1109 51
+ 1 10663
+ 4123 51
+ 5 10665
= 10666 8
+ 4123 1
+ 1 4123
= 10668 10669
spec 15 1109 1744
spec 10670 51 10671
refl 10664
law 10673
subst 10667 10663 10655 10672 10674
+ 10326 1
+ 5 10668
= 10676 10677
spec 22 1109 9154
spec 10678 51 10679
subst 10654 10664 10656 10675 10680
subst 10654 10656 10324 10662 10681
s 10323
= 1 10653
+ 10323 0
s 10685
+ 10326 0
s 10687
= 10688 193
add0 10323
law 10690
refl 10686
law 10692
subst 10689 10685 10323 10691 10693
addS 10323 0
law 10695
subst 10654 10686 10683 10694 10696
refl 10652
law 10698
subst 10684 10652 10683 10697 10699
= 307 193
= 306 1
* 4198 1
* 4252 5
= 10704 1
+ 55 444
+ 244 3476
= 10707 1
+ 1 444
+ 5 3476
= 10710 8
refl 10709
law 10712
subst 10711 444 1109 4133 10713
+ 1 3476
= 10707 10715
refl 10706
law 10717
subst 10716 55 1 9754 10718
subst 10708 10709 10323 10714 10719
* 4252 1
+ 55 3387
= 10721 10722
spec 9372 112 9373
spec 10723 1 10724
subst 10705 10706 10323 10720 10725
= 306 64
refl 486
law 10728
subst 10727 303 4198 10202 10729
subst 10702 10703 10323 10726 10730
refl 622
law 10732
subst 10701 486 10323 10731 10733
subst 10651 10683 10652 10700 10734
subst 10651 10652 10324 10682 10735
refl 624
law 10737
subst 10650 622 10324 10736 10738
subst 10322 10643 10325 10648 10739
subst 10322 10325 10254 10642 10740
refl 625
law 10742
subst 10321 624 10254 10741 10743
subst 9822 10255 9835 10320 10744
subst 9822 9835 629 10250 10745
gen 10746
gen 10747
gen 10748
gen 10749
mp 634 9818 10750
intro 10751
imp 601 8573
all 10753
imp 10754 89
all 10755
imp 10756 89
imp 204 10757
all 10758
spec 10758 1 1744
spec 92 1 1744
mp 92 10760 10761
intro 10762
imp 485 8573
all 10764
imp 10765 89
all 10766
imp 10767 89
imp 219 10768
imp 10758 10769
all 10770
= 7 0
imp 10772 89
all 10773
imp 10774 89
imp 10775 612
all 10776
imp 10777 89
all 10778
imp 10779 89
imp 97 10780
ind 10758
* 6 112
s 10783
* 10784 1
* 265 0
s 10786
= 10785 10787
imp 10788 89
all 10789
imp 10790 89
imp 10775 10791
all 10792
spec 10778 0 1744
imp 97 186
imp 395 10795
spec 2038 0 2039
spec 10796 1 10797
mp 10775 10798 1744
spec 97 1 1744
mp 97 10799 10800
mp 180 2025 10801
intro 10802
dne 10803
intro 10804
gen 10805
mp 10793 10794 10806
intro 10807
intro 10808
mp 10781 10782 10809
spec 7794 5 7795
mp 102 10811 7797
mp 219 10812 1744
mp 204 1744 10813
= 7 305
imp 10815 89
all 10816
imp 10817 89
* 7271 17
s 10819
= 8583 10820
imp 10821 89
all 10822
imp 10823 89
imp 10818 10824
all 10825
imp 10826 89
all 10827
imp 10828 89
* 562 5
= 10830 8783
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
= 113 112
imp 10837 89
all 10838
imp 10839 89
* 691 5
= 10841 8794
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 336 10848
imp 8722 10849
imp 7269 10850
imp 1262 10851
imp 6846 7319
imp 376 10853
all 10854
* 838 5
s 8819
= 10856 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 219 10864
imp 7400 10865
imp 10855 10866
imp 7315 10867
all 10868
= 59 843
imp 10870 89
all 10871
imp 10872 89
imp 546 10873
imp 376 10874
all 10875
* 871 5
* 6571 1
s 10878
= 10877 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 219 10886
imp 557 10887
imp 10876 10888
imp 2222 10889
all 10890
all 10891
spec 578 112 1744
spec 10892 17 10893
spec 10869 17 10894
spec 10852 5 10895
mp 542 10896 1744
mp 553 10897 1744
spec 92 17 1744
mp 10840 10898 10899
mp 892 10900 1744
= 7 736
imp 10902 89
all 10903
imp 10904 89
* 8924 17
s 10906
= 8952 10907
imp 10908 89
all 10909
imp 10910 89
imp 10905 10911
all 10912
imp 10913 89
all 10914
imp 10915 89
= 7 940
imp 10917 89
all 10918
imp 10919 89
* 7544 1
* 7575 17
s 10922
= 10921 10923
imp 10924 89
all 10925
imp 10926 89
imp 10920 10927
all 10928
imp 10929 89
all 10930
imp 10931 89
* 127 10907
+ 10933 17
* 8924 10934
s 10935
= 8952 10936
imp 10937 89
all 10938
imp 10939 89
imp 10905 10940
all 10941
* 17 8783
+ 10943 1
spec 10930 10944 1744
* 871 1
= 10946 5
imp 10947 89
all 10948
imp 10949 89
s 9029
* 8632 10951
* 112 10951
+ 10953 5
* 7271 10954
s 10955
= 1 10936
* 8924 1
s 10958
* 127 10959
+ 10960 1
* 8924 10961
s 10962
* 8926 10959
= 10963 10964
* 7575 1
s 10966
* 5 10967
+ 10968 1
* 7575 10969
s 10970
* 7575 5
s 10972
* 10973 10967
= 10971 10974
all 10975
spec 589 7271 1744
spec 10976 112 10977
spec 10965 5 10978
refl 10956
law 10980
subst 10957 10956 10952 10979 10981
= 1 127
imp 10983 89
* 8926 10907
= 8952 10985
imp 10986 89
all 10987
imp 10988 89
* 7575 337
s 10990
= 10946 10991
imp 10992 89
all 10993
imp 10994 89
* 10991 5
= 10946 10996
imp 10997 89
all 10998
imp 10999 89
imp 10995 11000
= 8876 17
imp 11002 89
all 11003
imp 11004 89
= 8876 69
imp 11006 89
all 11007
imp 11008 89
imp 11005 11009
all 11010
* 193 259
s 11012
spec 455 11013 1744
spec 11011 8632 11014
spec 11001 10951 11015
= 10921 10991
imp 11017 89
all 11018
imp 11019 89
imp 1336 11020
spec 11021 1 1744
spec 210 1 1744
spec 209 127 11023
spec 458 1 1744
spec 457 127 11025
mp 10905 11026 1744
mp 2522 11024 11027
mp 10984 11028 1744
mp 1510 11022 11029
mp 8956 11016 11030
mp 10989 1744 11031
intro 11032
* 7575 112
s 11034
* 10991 11035
= 10921 11036
imp 11037 89
all 11038
imp 11039 89
subst 3220 1 127 1744 3222
* 940 843
s 11042
* 11043 1
= 11044 5
imp 11045 89
all 11046
imp 11047 89
* 10951 8632
= 1 10985
* 8926 1
* 1 8926
= 11051 11052
spec 66 8632 1744
spec 11053 10951 11054
refl 10952
law 11056
subst 11050 10952 11049 11055 11057
* 6541 1
= 11059 10907
imp 11060 89
all 11061
imp 11062 89
= 11044 11035
imp 11064 89
all 11065
imp 11066 89
* 11035 5
= 11044 11068
imp 11069 89
all 11070
imp 11071 89
imp 11067 11072
* 2231 279
s 11074
* 11075 1
= 11076 17
imp 11077 89
all 11078
imp 11079 89
= 11076 69
imp 11081 89
all 11082
imp 11083 89
imp 11080 11084
all 11085
spec 455 6512 1744
spec 11086 10951 11087
spec 11073 8632 11088
* 6512 17
= 11090 10951
spec 11061 17 1744
mp 11091 11092 1744
intro 11093
mp 11063 11089 11094
subst 11048 11049 10952 11058 11095
subst 11040 127 1 11041 11096
mp 10989 1744 11097
intro 11098
mp 10984 11033 11099
intro 11100
dne 11101
subst 10950 10952 10956 10982 11102
intro 11103
gen 11104
mp 10942 10945 11105
intro 11106
mp 10932 1744 11107
intro 11108
gen 11109
mp 10833 1744 11110
intro 11111
dne 11112
mp 10916 1744 11113
intro 11114
gen 11115
mp 10836 10901 11116
intro 11117
dne 11118
mp 10829 1744 11119
intro 11120
gen 11121
mp 10756 10814 11122
intro 11123
dne 11124
intro 11125
intro 11126
gen 11127
mp 10771 10810 11128
mp 10759 10763 11129
intro 11130
intro 11131
gen 11132
gen 11133
mp 621 10752 11134
intro 11135
s 148
* 17 11137
+ 11138 5
* 112 11139
s 11140
= 11141 1
* 17 17
* 5 11143
* 1 11144
+ 5465 9847
+ 11145 11146
+ 51 11147
s 531
* 11149 11137
= 1 11150
= 11150 1
+ 51 9847
+ 51 5465
* 11153 11154
+ 51 9825
+ 51 9823
* 11156 11157
= 11158 1
+ 11145 9847
+ 11154 11160
* 5 9828
+ 11162 9825
+ 11157 11163
= 11164 1
+ 5465 11160
+ 51 11166
+ 9823 11163
+ 51 11168
= 11169 372
+ 11162 1
+ 9823 11171
+ 9823 1
+ 11162 11173
= 11172 11174
+ 5634 8
+ 5634 1
+ 5 11177
= 11176 11178
all 11179
spec 34 5465 1744
spec 11180 11145 11181
spec 11175 9847 11182
refl 11167
law 11184
subst 11170 11166 11147 11183 11185
+ 11157 1
+ 51 11173
= 11187 11188
+ 1759 1
= 11190 10658
all 11191
spec 23 51 1744
spec 11192 5465 11193
spec 11189 11160 11194
subst 11165 11167 11148 11186 11195
* 51 11154
* 9847 11154
+ 11197 11198
* 51 11157
* 9825 11157
+ 11200 11201
= 11202 1
+ 11154 11198
+ 11157 11201
= 11205 11187
= 11201 1
+ 9847 11145
+ 9825 1
+ 1 9825
= 11209 11210
spec 15 9847 1744
spec 11211 11145 11212
* 9847 5465
+ 10132 11214
* 9825 51
* 9825 9823
+ 11216 11217
= 11218 1
+ 9847 11214
+ 9825 11217
= 11221 11209
= 11217 1
* 1 11143
* 5 11224
* 5 9827
* 17 11226
= 11227 1
* 64 11143
spec 10141 11143 10142
* 59 11143
* 69 9827
* 1 9827
= 11232 11233
= 70 5465
spec 66 5 1744
spec 11235 1 11236
refl 11231
law 11238
subst 11234 59 64 11237 11239
= 1 11232
* 148 1
* 112 59
= 11242 11243
all 11244
spec 86 5 1744
spec 11245 1 11246
spec 84 11143 11247
subst 11241 11231 11225 11248 11239
subst 11228 11231 11229 11240 11249
subst 11228 11229 11145 11230 11250
* 17 5465
* 5 11252
* 112 9823
* 17 11254
= 11255 70
= 11254 1
* 5465 17
* 9823 1
* 5 444
= 11259 11260
spec 85 17 4127
spec 11261 17 11262
* 70 17
* 148 112
= 11265 1109
= 444 1109
spec 66 17 1744
spec 11267 1 11268
refl 11264
law 11270
subst 11266 70 5465 11269 11271
= 1 11265
spec 10071 1 10072
spec 11244 17 11274
subst 11273 11264 11252 11275 11271
subst 11257 11264 11258 11272 11276
subst 11257 11258 11224 11263 11277
refl 11253
law 11279
subst 11256 11252 11224 11278 11280
* 17 444
= 10159 11282
spec 11245 17 11246
spec 11283 5465 11284
subst 11223 11253 11225 11281 11285
subst 11223 11225 11145 11251 11286
refl 11220
law 11288
subst 11222 11214 11145 11287 11289
+ 1 11217
= 11218 11291
spec 53 9847 1744
refl 11215
law 11294
subst 11292 10132 9847 11293 11295
subst 11219 11220 11208 11290 11296
* 9825 372
+ 11216 10159
= 11298 11299
* 9849 8
* 9849 5
+ 11302 10068
= 11301 11303
all 11304
spec 74 9847 1744
spec 11305 51 11306
spec 11300 5465 11307
subst 11207 11215 11208 11297 11308
subst 11207 11208 11160 11213 11309
refl 11204
law 11311
subst 11206 11198 11160 11310 11312
+ 1 11201
= 11202 11314
= 11200 1
* 51 51
* 51 5465
+ 11317 11318
* 51 9823
+ 11317 11320
= 11321 1
+ 51 11318
+ 51 11320
= 11324 372
spec 56 5465 1744
refl 11323
law 11327
subst 11325 11318 5465 11326 11328
+ 1 11320
= 11321 11330
spec 56 51 1744
refl 11319
law 11333
subst 11331 11317 51 11332 11334
subst 11322 11323 11154 11329 11335
* 51 372
+ 11317 55
= 11337 11338
spec 10627 51 10628
spec 11339 5465 11340
subst 11316 11319 11154 11336 11341
refl 11199
law 11343
subst 11315 11197 11154 11342 11344
subst 11203 11204 11161 11313 11345
* 11156 1
+ 55 10159
= 11347 11348
spec 9372 9847 9373
spec 11349 11154 11350
subst 11159 11199 11161 11346 11351
subst 11159 11161 11148 11196 11352
* 11153 580
* 11156 11137
= 11355 11347
= 11137 1
+ 5465 51
+ 1 9823
= 11173 11359
spec 15 5465 1744
spec 11360 51 11361
s 5465
+ 9823 51
= 1 11364
= 11364 1
+ 5465 0
s 11367
+ 9823 0
s 11369
= 11370 193
add0 5465
law 11372
refl 11368
law 11374
subst 11371 11367 5465 11373 11375
addS 5465 0
law 11377
subst 11366 11368 11363 11376 11378
refl 11358
law 11380
subst 11365 11358 11363 11379 11381
= 11137 193
refl 580
law 11384
subst 11383 70 5465 11269 11385
subst 11357 11363 11358 11382 11386
subst 11357 11358 11154 11362 11387
refl 11354
law 11389
subst 11356 580 11154 11388 11390
* 1 11137
= 11150 11392
= 11149 1
+ 9847 51
spec 11211 51 11212
s 9847
+ 9825 51
= 1 11398
= 11398 1
+ 9847 0
s 11401
+ 9825 0
s 11403
= 11404 193
add0 9847
law 11406
refl 11402
law 11408
subst 11405 11401 9847 11407 11409
addS 9847 0
law 11411
subst 11400 11402 11397 11410 11412
refl 11395
law 11414
subst 11399 11395 11397 11413 11415
= 11149 193
spec 11267 5 11268
refl 585
law 11419
subst 11417 69 9847 11418 11420
subst 11394 11397 11395 11416 11421
subst 11394 11395 11153 11396 11422
refl 586
law 11424
subst 11393 585 11153 11423 11425
subst 11152 11354 11155 11391 11426
subst 11152 11155 11148 11353 11427
subst 11151 586 11148 11428 11425
+ 11147 51
+ 9823 9825
+ 11162 11431
+ 11432 51
= 11433 1
+ 51 11146
+ 11145 11435
+ 11162 372
+ 51 11171
= 11437 11438
* 17 9852
+ 11440 8
+ 11440 1
+ 5 11442
= 11441 11443
all 11444
spec 34 11145 1744
spec 11445 51 11446
spec 11439 11146 11447
+ 11146 51
+ 11145 11449
+ 11431 51
+ 11162 11451
= 11452 11171
= 11451 1
+ 5465 11153
+ 9823 372
= 11456 11188
spec 11180 51 11181
spec 11457 9847 11458
+ 5465 11395
+ 9823 11398
= 11461 11173
refl 11460
law 11463
subst 11462 11395 11153 11396 11464
+ 11431 1
+ 9823 11209
= 11466 11467
+ 5634 5
+ 11469 1
= 11470 11176
all 11471
spec 23 5465 1744
spec 11472 9847 11473
spec 11468 51 11474
subst 11454 11460 11455 11465 11475
subst 11454 11455 11435 11459 11476
refl 11450
law 11478
subst 11453 11449 11435 11477 11479
+ 11432 1
+ 11162 11466
= 11481 11482
+ 11440 5
+ 11484 1
= 11485 11441
all 11486
spec 23 11145 1744
spec 11487 11146 11488
spec 11483 51 11489
subst 11434 11450 11436 11480 11490
subst 11434 11436 11148 11448 11491
s 11147
= 1 11433
+ 11147 0
s 11495
+ 11432 0
s 11497
= 11498 193
add0 11147
law 11500
refl 11496
law 11502
subst 11499 11495 11147 11501 11503
addS 11147 0
law 11505
subst 11434 11496 11493 11504 11506
refl 11430
law 11508
subst 11494 11430 11493 11507 11509
= 11141 193
= 11140 1
* 1 9847
+ 11513 5
+ 1 11514
* 17 11515
* 5 9825
+ 11517 17
+ 5 11518
* 112 11519
= 11520 1
* 17 11514
+ 70 11522
* 112 11518
+ 148 11524
= 11525 1
+ 5465 11522
+ 9823 11524
= 11528 11173
= 11524 1
* 17 11513
+ 11531 69
* 112 11517
+ 11533 531
= 11534 1
+ 11145 69
+ 11162 531
= 11537 11171
refl 11536
law 11539
subst 11538 69 9847 11418 11540
+ 1 531
= 11534 11542
= 11533 1
* 17 9847
* 1 11545
* 5 10521
= 11547 59
= 10521 1
* 9847 17
spec 11283 17 11284
* 69 17
= 10527 1109
refl 11552
law 11554
subst 11553 69 9847 11418 11555
= 1 10527
* 531 1
* 112 70
= 11558 11559
spec 10071 5 10072
spec 11560 17 11561
subst 11557 11552 11545 11562 11555
subst 11549 11552 11550 11556 11563
subst 11549 11550 11144 11551 11564
refl 11546
law 11566
subst 11548 11545 11144 11565 11567
* 5465 9847
spec 11261 9847 11262
* 70 9847
* 148 9825
= 11572 9826
refl 11571
law 11574
subst 11573 70 5465 11269 11575
= 1 11572
spec 11244 9847 11274
subst 11577 11571 11531 11578 11575
subst 11544 11571 11569 11576 11579
subst 11544 11569 11546 11570 11580
subst 11544 11546 11145 11568 11581
refl 11532
law 11583
subst 11543 11531 11145 11582 11584
subst 11535 11536 11160 11541 11585
+ 11517 1
* 112 11587
+ 11533 444
= 11588 11589
spec 10041 11513 10042
spec 11590 5 11591
subst 11530 11532 11160 11586 11592
refl 11527
law 11594
subst 11529 11522 11160 11593 11595
+ 1 11524
= 11525 11597
refl 11523
law 11599
subst 11598 70 5465 11269 11600
subst 11526 11527 11166 11596 11601
spec 10041 1 10042
spec 9221 11514 11603
subst 11521 11523 11166 11602 11604
subst 11521 11166 11147 11183 11605
= 11140 444
= 11139 1
+ 11514 1
+ 11518 5
= 11610 1
+ 11513 13
+ 11517 8
+ 5 11587
= 11613 11614
* 17 9849
+ 11616 8
+ 11616 1
+ 5 11618
= 11617 11619
all 11620
spec 34 11513 1744
spec 11621 1 11622
spec 11615 5 11623
+ 11513 8
+ 11517 18
= 11626 11587
refl 11625
law 11628
subst 11627 8 13 9410 11629
+ 11518 1
+ 11517 25
= 11631 11632
+ 11616 5
+ 11634 1
= 11635 11617
all 11636
spec 23 11513 1744
spec 11637 5 11638
spec 11633 1 11639
subst 11611 11625 11612 11630 11640
subst 11611 11612 11515 11624 11641
= 11139 13
= 11138 1
* 5 11154
* 17 11157
= 11646 1
+ 5 11513
spec 1833 11513 1834
* 5 5465
+ 9205 11650
* 17 9823
+ 9208 11652
= 11653 1
+ 5 11650
+ 17 11652
= 11656 25
= 11652 1
* 64 17
spec 10141 17 10142
* 59 17
* 69 112
= 11662 1109
refl 11661
law 11664
subst 11663 59 64 11237 11665
= 1 11662
spec 84 17 11247
subst 11667 11661 11650 11668 11665
subst 11658 11661 11659 11666 11669
subst 11658 11659 11513 11660 11670
refl 11655
law 11672
subst 11657 11650 11513 11671 11673
+ 1 11652
= 11653 11675
refl 11651
law 11677
subst 11676 9205 5 3931 11678
subst 11654 11655 11648 11674 11679
spec 9237 5465 9238
subst 11647 11651 11648 11680 11681
subst 11647 11648 11514 11649 11682
= 11138 70
refl 581
law 11685
subst 11684 580 11154 11388 11686
subst 11644 11645 11514 11683 11687
refl 582
law 11689
subst 11643 581 11514 11688 11690
subst 11608 11609 11515 11642 11691
refl 583
law 11693
subst 11607 582 11515 11692 11694
subst 11512 11516 11147 11606 11695
refl 584
law 11697
subst 11511 583 11147 11696 11698
subst 11142 11493 11430 11510 11699
subst 11142 11430 11148 11492 11700
subst 11142 11148 586 11429 11701
gen 11702
gen 11703
gen 11704
mp 590 11136 11705
intro 11706
* 5885 5
* 6512 1
s 11709
= 11708 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
= 58 337
imp 11718 89
all 11719
spec 7268 193 1744
spec 430 1 1744
mp 430 11721 11722
= 113 127
imp 11724 89
all 11725
imp 11726 89
imp 807 186
imp 2218 11728
spec 2038 17 2039
spec 11729 112 11730
+ 193 5
= 11732 17
spec 599 5 1744
+ 6 17
= 11735 1
+ 51 13
+ 168 5
= 1 11738
= 11738 1
+ 4196 5
= 11741 1
+ 51 18
= 11743 372
refl 10658
law 11745
subst 11744 8 13 9410 11746
+ 4196 1
+ 51 25
= 11748 11749
spec 11192 5 11193
spec 11750 1 11751
subst 11742 10658 11737 11747 11752
= 11738 13
refl 7
law 11755
subst 11754 6 1759 1855 11756
subst 11740 11190 11737 11753 11757
subst 11739 7 11737 11758 11756
+ 372 5
spec 11192 1 11193
spec 11191 5 11761
= 11735 42
= 6 1
+ 1 51
spec 15 1 1744
spec 14 51 11766
= 1 1832
= 1832 1
+ 1 0
s 11770
= 1840 193
add0 1
law 11773
refl 11771
law 11775
subst 11772 11770 1 11774 11776
addS 1 0
law 11778
subst 11769 11771 193 11777 11779
refl 11765
law 11781
subst 11768 11765 193 11780 11782
subst 11764 11765 372 11767 11783
refl 11732
law 11785
subst 11763 193 372 11784 11786
subst 11736 11760 11737 11762 11787
subst 11736 11737 7 11759 11788
subst 11736 7 17 1744 11789
mp 11733 11734 11790
intro 11791
mp 601 11731 11792
mp 11727 11793 1744
mp 336 11723 11794
* 7422 5
s 11059
= 11796 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
* 5885 1
* 5884 5884
* 5884 11806
s 11807
= 11805 11808
imp 11809 89
all 11810
= 372 5884
imp 11812 89
all 11813
imp 11814 89
spec 529 558 1744
= 372 306
imp 11817 89
all 11818
imp 11819 89
imp 376 11820
imp 8730 11821
spec 442 168 1744
spec 11822 337 11823
mp 8726 11824 8761
mp 7315 11825 1744
mp 11815 11816 11826
* 736 843
s 11828
* 11829 5
s 11044
= 11830 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
* 305 17
* 305 7421
* 11839 11840
+ 11841 5
* 7422 11842
= 11843 11797
imp 11844 89
all 11845
imp 11846 89
* 303 5884
* 3543 11848
+ 11849 1
spec 11836 11850 1744
* 5885 11850
* 6512 11849
s 11853
= 11852 11854
spec 11845 11849 1744
= 11843 1
* 5885 11849
+ 11858 11805
* 7422 11841
+ 11860 11796
= 11861 1
+ 11858 11808
* 7421 7421
* 7421 11864
s 11865
+ 11860 11866
= 11867 1
* 690 11849
s 11869
+ 11858 11870
* 6450 11841
s 11872
+ 11860 11873
= 11874 1
+ 5885 690
* 11876 11849
s 11877
+ 7422 6450
* 11879 11841
s 11880
* 1 11841
s 11882
= 11881 11883
= 1 6541
= 6541 1
+ 303 168
* 11887 259
s 11888
+ 305 303
* 11890 696
s 11891
= 11892 1
+ 5884 690
s 11894
= 1 11879
+ 7422 1
+ 7421 1
s 11898
= 11897 11899
spec 11 5884 1744
spec 11900 690 11901
refl 11876
law 11903
subst 11896 11876 11895 11902 11904
= 11892 193
* 11890 1
+ 743 486
= 11907 11908
+ 736 5
* 11910 1
+ 8023 59
= 11911 11912
all 11913
spec 80 303 1744
spec 11914 168 11915
spec 11909 259 11916
refl 11889
law 11918
subst 11906 11888 11894 11917 11919
subst 11893 11895 11876 11905 11920
s 4019
= 6541 11922
+ 303 17
s 11924
= 1 11890
addS 303 17
law 11927
refl 11887
law 11929
subst 11926 11887 11925 11928 11930
= 736 193
+ 305 112
= 1 11933
refl 11924
law 11935
subst 11934 11924 127 1744 11936
refl 305
law 11938
subst 11932 127 11924 11937 11939
subst 9379 11925 11887 11931 11940
refl 6512
law 11942
subst 11923 305 11887 11941 11943
subst 11886 11889 11876 11921 11944
subst 11885 6512 11876 11945 11943
refl 11878
law 11947
subst 11884 11876 6512 11946 11948
+ 11858 11869
s 11950
+ 11860 11872
s 11952
= 11953 193
= 1 11880
* 11879 1
* 7422 1
* 6450 1
+ 11957 11958
= 11956 11959
+ 11829 5
* 11961 1
* 11829 1
+ 11963 59
= 11962 11964
all 11965
spec 80 5885 1744
spec 11966 690 11967
spec 11960 11849 11968
refl 11877
law 11970
subst 11955 11877 11950 11969 11971
refl 11951
law 11973
subst 11954 11950 11877 11972 11974
addS 11858 11869
law 11976
subst 11875 11951 11878 11975 11977
subst 11875 11878 11854 11949 11978
+ 11860 193
= 11867 11980
= 1 11872
= 11872 1
* 168 3543
* 259 11848
* 11984 11985
* 696 11840
* 1 11987
= 11988 11865
* 303 11839
= 1 11990
= 11990 1
* 168 5
* 303 11993
* 303 17
* 305 11995
= 11996 743
refl 11994
law 11998
subst 11997 11993 259 1744 11999
+ 11517 9823
+ 9847 12001
+ 5 12002
= 1 11996
= 11996 1
+ 5 9847
* 4198 12006
* 4252 9830
= 12008 1
+ 12006 12001
+ 9830 1
+ 17 11209
= 12011 12012
spec 9111 9847 9112
spec 12013 12001 12014
* 51 12006
* 112 12006
+ 12016 12017
* 51 9830
* 127 9830
+ 12019 12020
= 12021 1
+ 12006 12017
+ 9830 12020
= 12024 12011
= 12020 1
+ 9823 11517
+ 1 5634
= 11177 12028
spec 15 9823 1744
spec 12029 11517 12030
* 112 9847
+ 148 12032
* 127 9825
+ 146 12034
= 12035 1
+ 9823 12032
+ 5634 12034
= 12038 11177
= 12034 1
* 5 531
* 17 3838
= 12042 70
refl 12041
law 12044
subst 12043 531 9825 10228 12045
* 9823 17
* 5634 1
* 17 3387
= 12048 12049
spec 11245 112 11246
spec 12050 17 12051
* 148 17
* 146 112
= 12054 1109
refl 12053
law 12056
subst 12055 148 9823 10556 12057
= 1 12054
* 146 1
* 127 70
= 12060 12061
spec 4145 5 4146
spec 12062 17 12063
subst 12059 12053 12032 12064 12057
subst 12040 12053 12047 12058 12065
subst 12040 12047 12041 12052 12066
subst 12040 12041 11517 12046 12067
refl 12037
law 12069
subst 12039 12032 11517 12068 12070
+ 1 12034
= 12035 12072
refl 12033
law 12074
subst 12073 148 9823 10556 12075
subst 12036 12037 12027 12071 12076
* 127 25
+ 146 3387
= 12078 12079
* 337 8
+ 4141 3392
= 12081 12082
all 12083
spec 74 112 1744
spec 12084 5 12085
spec 12080 9847 12086
subst 12026 12033 12027 12077 12087
subst 12026 12027 12001 12031 12088
refl 12023
law 12090
subst 12025 12017 12001 12089 12091
+ 1 12020
= 12021 12093
= 12019 1
* 51 9847
+ 244 12096
+ 4954 10602
= 12098 1
+ 5 12096
+ 17 10602
= 12101 25
spec 56 9847 1744
refl 12100
law 12104
subst 12102 12096 9847 12103 12105
+ 1 10602
= 12098 12107
refl 12097
law 12109
subst 12108 244 5 10616 12110
subst 12099 12100 12006 12106 12111
spec 10623 9847 10629
subst 12095 12097 12006 12112 12113
refl 12018
law 12115
subst 12094 12016 12006 12114 12116
subst 12022 12023 12010 12092 12117
spec 10723 12006 10724
subst 12009 12018 12010 12118 12119
subst 12009 12010 12003 12015 12120
* 4198 11993
* 4252 11995
= 12123 10721
= 11995 1
* 4196 5
* 4198 17
= 12127 1
+ 244 69
+ 4954 531
= 12130 1
+ 5 69
+ 17 531
= 12133 25
refl 12132
law 12135
subst 12134 69 9847 11418 12136
= 12130 11542
refl 12129
law 12139
subst 12138 244 5 10616 12140
subst 12131 12132 12006 12137 12141
= 10703 10706
spec 9372 17 9373
spec 12143 5 12144
subst 12128 12129 12006 12142 12145
= 11995 5465
refl 11993
law 12148
subst 12147 168 4196 4242 12149
subst 12125 12126 12006 12146 12150
refl 12122
law 12152
subst 12124 11993 12006 12151 12153
* 1 11995
= 11996 12155
subst 12156 303 4198 10202 11999
subst 12005 12122 12007 12154 12157
subst 12005 12007 12003 12121 12158
subst 12004 11994 12003 12159 11999
+ 5 9823
* 4196 12161
+ 17 5634
* 4198 12163
= 12164 1
+ 9847 11517
+ 12161 12166
+ 9825 11616
+ 12163 12168
= 12169 1
+ 9823 12166
+ 5 12171
+ 5634 12168
+ 17 12173
= 12174 25
= 12173 1
+ 9847 12027
+ 5634 11616
+ 9825 12178
= 12179 11209
refl 12177
law 12181
subst 12180 12027 12001 12031 12182
+ 5634 11209
+ 9825 11177
= 12184 12185
+ 948 8
+ 948 1
+ 5 12188
= 12187 12189
all 12190
spec 34 9823 1744
spec 12191 9847 12192
spec 12186 11517 12193
subst 12176 12177 12002 12183 12194
refl 12172
law 12196
subst 12175 12171 12002 12195 12197
+ 12163 1
+ 17 11177
= 12199 12200
spec 9111 9823 9112
spec 12201 12166 12202
subst 12170 12172 12003 12198 12203
* 51 12161
* 17 12161
+ 12205 12206
* 51 12163
* 112 12163
+ 12208 12209
= 12210 1
+ 12161 12206
+ 12163 12209
= 12213 12199
= 12209 1
+ 69 11652
* 112 5634
+ 531 12217
= 12218 1
+ 9847 11652
+ 9825 12217
= 12221 11209
= 12217 1
* 9847 112
spec 11283 112 11284
* 531 127
= 12226 3304
refl 11662
law 12228
subst 12227 69 9847 11418 12229
= 1 12226
spec 11560 112 11561
subst 12231 11662 11652 12232 12229
subst 12223 11662 12224 12230 12233
subst 12223 12224 11517 12225 12234
refl 12220
law 12236
subst 12222 11652 11517 12235 12237
+ 1 12217
= 12218 12239
refl 12216
law 12241
subst 12240 69 9847 11418 12242
subst 12219 12220 12166 12238 12243
* 112 25
+ 531 444
= 12245 12246
spec 10041 5 10042
spec 12247 9823 12248
subst 12215 12216 12166 12244 12249
refl 12212
law 12251
subst 12214 12206 12166 12250 12252
+ 1 12209
= 12210 12254
= 12208 1
+ 244 11320
* 51 5634
+ 4954 12258
= 12259 1
+ 5 11320
+ 17 12258
= 12262 25
spec 56 9823 1744
refl 12261
law 12265
subst 12263 11320 9823 12264 12266
+ 1 12258
= 12259 12268
refl 12257
law 12270
subst 12269 244 5 10616 12271
subst 12260 12261 12161 12267 12272
spec 10623 9823 10629
subst 12256 12257 12161 12273 12274
refl 12207
law 12276
subst 12255 12205 12161 12275 12277
subst 12211 12212 12167 12253 12278
spec 12143 12161 12144
subst 12165 12207 12167 12279 12280
subst 12165 12167 12003 12204 12281
* 4196 3543
* 4198 11839
= 12284 10703
= 11839 1
* 4198 5
* 4252 17
= 12288 1
+ 244 148
+ 4954 146
= 12291 1
+ 5 148
+ 17 146
= 12294 25
refl 12293
law 12296
subst 12295 148 9823 10556 12297
+ 1 146
= 12291 12299
refl 12290
law 12301
subst 12300 244 5 10616 12302
subst 12292 12293 12161 12298 12303
spec 10723 5 10724
subst 12289 12290 12161 12304 12305
= 11839 5465
refl 3543
law 12308
subst 12307 303 4198 10202 12309
subst 12286 12287 12161 12306 12310
refl 12283
law 12312
subst 12285 3543 12161 12311 12313
* 1 11839
= 11990 12315
refl 11984
law 12317
subst 12316 168 4196 4242 12318
subst 11992 12283 12162 12314 12319
subst 11992 12162 12003 12282 12320
subst 11992 12003 11994 12160 12321
subst 11992 11994 5884 12000 12322
subst 11991 11984 5884 12323 12318
* 7421 1
= 12325 11865
= 1 11987
= 11987 1
* 259 303
* 12329 5884
* 696 305
* 12331 7421
* 1 7421
= 12332 12333
* 696 1
= 12335 4019
spec 66 259 1744
spec 12336 303 12337
refl 12330
law 12339
subst 12334 12329 5884 12338 12340
= 1 12332
* 12331 1
* 696 743
= 12343 12344
* 843 5
* 12346 1
* 843 59
= 12347 12348
all 12349
spec 86 259 1744
spec 12350 303 12351
spec 12345 5884 12352
subst 12342 12330 11985 12353 12340
subst 12328 12330 11806 12341 12354
refl 11985
law 12356
subst 12327 11985 11806 12355 12357
refl 11807
law 12359
subst 12326 11806 11985 12358 12360
subst 11989 5884 11984 12324 12361
* 11839 1
* 6450 12363
* 11990 12335
= 12364 12365
* 6496 59
* 843 1
* 306 12368
= 12367 12369
all 12370
* 4868 59
* 1082 70
= 12372 12373
all 12374
all 12375
spec 537 168 1744
spec 12376 259 12377
spec 12371 3543 12378
spec 12366 11848 12379
subst 11983 11986 11807 12362 12380
refl 11869
law 12382
subst 11982 11869 11807 12381 12383
refl 11863
law 12385
subst 11981 11807 11869 12384 12386
subst 11868 11871 11854 11979 12387
+ 11860 1
= 11861 12389
refl 11859
law 12391
subst 12390 11805 11808 1744 12392
subst 11862 11863 11854 12388 12393
+ 11841 1
* 7422 12395
+ 11860 11957
= 12396 12397
* 11829 8
+ 11830 11963
= 12399 12400
all 12401
spec 74 5885 1744
spec 12402 11849 12403
spec 12398 1 12404
subst 11857 11859 11854 12394 12405
mp 11855 11856 12406
intro 12407
mp 11847 11851 12408
intro 12409
mp 11838 1744 12410
intro 12411
gen 12412
mp 11811 11827 12413
intro 12414
dne 12415
mp 11804 1744 12416
intro 12417
gen 12418
mp 11720 11795 12419
intro 12420
dne 12421
mp 11717 1744 12422
intro 12423
gen 12424
mp 218 1744 12425
intro 12426
dne 12427
intro 12428
intro 12429
intro 12430
intro 12431
gen 12432
gen 12433
gen 12434
gen 12435
mp 579 11707 12436
intro 12437
* 3838 69
= 12439 1
* 112 83
* 112 69
* 127 12442
= 12443 1
* 112 10140
* 146 148
= 1 12446
spec 12062 70 12063
refl 533
law 12449
subst 12447 533 12445 12448 12450
= 12443 3387
= 12442 1
* 17 148
= 1 12454
= 12454 1
= 12454 70
refl 10140
law 12458
subst 12457 70 5465 11269 12459
subst 12456 11650 11513 11671 12460
subst 12455 10140 11513 12461 12459
* 17 64
= 12032 1
* 1 69
= 12041 59
refl 12465
law 12467
subst 12466 69 9847 11418 12468
* 5465 5
spec 11261 5 11262
* 70 5
= 12053 5465
refl 12472
law 12474
subst 12473 70 5465 11269 12475
= 1 12053
spec 11244 5 11274
subst 12477 12472 12463 12478 12475
subst 12464 12472 12470 12476 12479
subst 12464 12470 12465 12471 12480
subst 12464 12465 11513 12469 12481
= 12442 444
refl 83
law 12484
subst 12483 59 64 11237 12485
subst 12453 12463 11513 12482 12486
subst 12453 11513 10140 12462 12487
refl 12441
law 12489
subst 12452 83 10140 12488 12490
subst 12444 12445 533 12451 12491
spec 10536 59 10537
subst 12440 12441 533 12492 12493
gen 12494
gen 12495
gen 12496
gen 12497
mp 538 12438 12498
intro 12499
spec 520 1 1744
mp 376 12501 1744
* 168 1
* 17 11143
s 12504
= 12503 12505
imp 12506 89
all 12507
imp 12508 89
s 59
* 6 12510
= 12511 524
spec 12507 12510 1744
s 64
* 193 12514
* 1 1
* 1 12516
s 12517
= 12515 12518
subst 3341 5 193 1744 3349
* 6 5
s 12521
* 6127 12522
= 12523 1
+ 12516 12517
+ 12516 12525
+ 12516 12526
+ 1 12527
+ 1 12528
+ 1 12529
+ 51 12530
+ 51 12531
* 193 193
* 193 12533
s 12534
* 6 6
* 6 12536
s 12537
= 1 12538
= 12538 1
+ 12531 51
+ 522 523
+ 522 12542
+ 522 12543
+ 5 12544
+ 5 12545
+ 5 12546
+ 51 12547
+ 12548 51
= 12549 1
+ 12530 51
+ 51 12551
+ 12547 51
+ 51 12553
= 12554 372
= 12553 1
+ 51 12529
+ 1 12557
spec 10659 12529 10661
+ 12529 51
+ 1 12560
+ 12546 51
+ 5 12562
= 12563 8
= 12562 1
+ 51 12528
+ 1 12566
spec 10659 12528 10661
+ 12528 51
+ 1 12569
+ 12545 51
+ 5 12571
= 12572 8
= 12571 1
+ 51 12527
+ 1 12575
spec 10659 12527 10661
+ 12527 51
+ 1 12578
+ 12544 51
+ 5 12580
= 12581 8
= 12580 1
+ 51 12526
+ 12516 12584
+ 522 372
+ 522 1
+ 51 12587
= 12586 12588
+ 11143 8
+ 11143 1
+ 5 12591
= 12590 12592
all 12593
spec 34 12516 1744
spec 12594 51 12595
spec 12589 12526 12596
+ 12526 51
+ 12516 12598
+ 12543 51
+ 522 12600
= 12601 12587
= 12600 1
+ 51 12525
+ 12516 12604
spec 12589 12525 12596
+ 12525 51
+ 12516 12607
+ 12542 51
+ 522 12609
= 12610 12587
= 12609 1
+ 51 12517
+ 12516 12613
spec 12589 12517 12596
+ 12517 51
+ 12516 12616
+ 523 51
+ 522 12618
= 12619 12587
+ 523 1
+ 1 523
= 12621 12622
spec 15 12517 1744
spec 12623 51 12624
refl 12617
law 12626
subst 12620 12616 12613 12625 12627
+ 12542 1
+ 522 12621
= 12629 12630
+ 11143 5
+ 12632 1
= 12633 12590
all 12634
spec 23 12516 1744
spec 12635 12517 12636
spec 12631 51 12637
subst 12612 12617 12614 12628 12638
subst 12612 12614 12604 12615 12639
refl 12608
law 12641
subst 12611 12607 12604 12640 12642
+ 12543 1
+ 522 12629
= 12644 12645
spec 12635 12525 12636
spec 12646 51 12647
subst 12603 12608 12605 12643 12648
subst 12603 12605 12584 12606 12649
refl 12599
law 12651
subst 12602 12598 12584 12650 12652
+ 12544 1
+ 522 12644
= 12654 12655
spec 12635 12526 12636
spec 12656 51 12657
subst 12583 12599 12585 12653 12658
subst 12583 12585 12575 12597 12659
refl 12579
law 12661
subst 12582 12578 12575 12660 12662
+ 12545 1
+ 5 12654
= 12664 12665
spec 22 12527 9154
spec 12666 51 12667
subst 12574 12579 12576 12663 12668
subst 12574 12576 12566 12577 12669
refl 12570
law 12671
subst 12573 12569 12566 12670 12672
+ 12546 1
+ 5 12664
= 12674 12675
spec 22 12528 9154
spec 12676 51 12677
subst 12565 12570 12567 12673 12678
subst 12565 12567 12557 12568 12679
refl 12561
law 12681
subst 12564 12560 12557 12680 12682
+ 12547 1
+ 5 12674
= 12684 12685
spec 22 12529 9154
spec 12686 51 12687
subst 12556 12561 12558 12683 12688
subst 12556 12558 12531 12559 12689
refl 12552
law 12691
subst 12555 12551 12531 12690 12692
+ 12548 1
+ 51 12684
= 12694 12695
spec 11192 12530 11193
spec 12696 51 12697
subst 12550 12552 12532 12693 12698
s 12531
= 1 12549
+ 12531 0
s 12702
+ 12548 0
s 12704
= 12705 193
add0 12531
law 12707
refl 12703
law 12709
subst 12706 12702 12531 12708 12710
addS 12531 0
law 12712
subst 12550 12703 12700 12711 12713
refl 12541
law 12715
subst 12701 12541 12700 12714 12716
= 12538 193
= 12537 1
+ 1 12516
+ 1 12720
+ 51 12721
* 372 12722
+ 5 522
+ 5 12724
+ 51 12725
* 1759 12726
= 12727 1
+ 1 12526
+ 12722 12729
+ 5 12543
+ 12726 12731
= 12732 1
+ 12721 12729
+ 51 12734
+ 12725 12731
+ 51 12736
= 12737 372
= 12736 1
+ 12720 12729
+ 1 12740
+ 12724 12731
+ 5 12742
= 12743 8
= 12742 1
+ 12516 12729
+ 1 12746
+ 522 12731
+ 5 12748
= 12749 8
+ 522 8
+ 5 12587
= 12751 12752
spec 12594 1 12595
spec 12753 12526 12754
refl 12747
law 12756
subst 12750 12746 12528 12755 12757
+ 12724 1
= 12759 12752
spec 22 12516 9154
spec 12760 12729 12761
subst 12745 12747 12529 12758 12762
refl 12741
law 12764
subst 12744 12740 12529 12763 12765
+ 12725 1
+ 5 12759
= 12767 12768
spec 22 12720 9154
spec 12769 12729 12770
subst 12739 12741 12530 12766 12771
refl 12735
law 12773
subst 12738 12734 12530 12772 12774
+ 12726 1
+ 51 12767
= 12776 12777
spec 11192 12721 11193
spec 12778 12729 12779
subst 12733 12735 12531 12775 12780
* 51 12722
* 1 12722
+ 12782 12783
* 51 12726
* 5 12726
+ 12785 12786
= 12787 1
+ 12722 12783
+ 12726 12786
= 12790 12776
= 12786 1
* 1 12721
+ 52 12793
* 5 12725
+ 9205 12795
= 12796 1
+ 1 12793
+ 5 12795
= 12799 8
= 12795 1
* 1 12720
+ 12516 12802
* 5 12724
+ 522 12804
= 12805 12587
* 5 8
+ 522 59
= 12807 12808
spec 73 1 9258
spec 12809 12516 12810
refl 12803
law 12812
subst 12806 12802 12525 12811 12813
spec 12809 12720 12810
subst 12801 12803 12526 12814 12815
refl 12798
law 12817
subst 12800 12793 12526 12816 12818
+ 1 12795
= 12796 12820
refl 12794
law 12822
subst 12821 52 1 9266 12823
subst 12797 12798 12729 12819 12824
spec 9273 12721 9274
subst 12792 12794 12729 12825 12826
refl 12789
law 12828
subst 12791 12783 12729 12827 12829
+ 1 12786
= 12787 12831
= 12785 1
* 51 12721
+ 11317 12834
* 51 12725
+ 11317 12836
= 12837 1
+ 51 12834
+ 51 12836
= 12840 372
= 12836 1
* 51 12720
+ 55 12843
* 51 12724
+ 244 12845
= 12846 1
+ 1 12843
+ 5 12845
= 12849 8
= 12845 1
* 51 12516
+ 55 12852
* 51 522
+ 244 12854
= 12855 1
+ 1 12852
+ 5 12854
= 12858 8
spec 56 12516 1744
refl 12857
law 12861
subst 12859 12852 12516 12860 12862
+ 1 12854
= 12855 12864
refl 12853
law 12866
subst 12865 55 1 9754 12867
subst 12856 12857 12720 12863 12868
spec 10627 1 10628
spec 10626 12516 12870
subst 12851 12853 12720 12869 12871
refl 12848
law 12873
subst 12850 12843 12720 12872 12874
+ 1 12845
= 12846 12876
refl 12844
law 12878
subst 12877 55 1 9754 12879
subst 12847 12848 12721 12875 12880
spec 10626 12720 12870
subst 12842 12844 12721 12881 12882
refl 12839
law 12884
subst 12841 12834 12721 12883 12885
+ 1 12836
= 12837 12887
refl 12835
law 12889
subst 12888 11317 51 11332 12890
subst 12838 12839 12722 12886 12891
spec 11339 12721 11340
subst 12833 12835 12722 12892 12893
refl 12784
law 12895
subst 12832 12782 12722 12894 12896
subst 12788 12789 12730 12830 12897
spec 9372 1 9373
spec 9371 12722 12899
subst 12728 12784 12730 12898 12900
subst 12728 12730 12531 12781 12901
* 372 12533
* 1759 12536
= 12904 9369
= 12536 1
* 372 372
* 1759 1759
= 12908 1
+ 372 12720
spec 11191 12720 11761
* 1 372
+ 11337 12912
* 51 1759
* 5 1759
+ 12914 12915
= 12916 1
+ 372 12912
+ 1759 12915
= 12919 11190
= 12915 1
+ 52 12516
+ 9205 522
+ 1 522
= 12923 12924
refl 12922
law 12926
subst 12925 52 1 9266 12927
spec 9273 1 9274
subst 12921 12922 12720 12928 12929
refl 12918
law 12931
subst 12920 12912 12720 12930 12932
+ 1 12915
= 12916 12934
= 12914 1
+ 11317 244
= 12937 1
+ 51 55
+ 51 244
= 12940 372
refl 12939
law 12942
subst 12941 55 1 9754 12943
+ 1 244
= 12937 12945
refl 11338
law 12947
subst 12946 11317 51 11332 12948
subst 12938 12939 372 12944 12949
spec 11339 1 11340
subst 12936 11338 372 12950 12951
refl 12913
law 12953
subst 12935 11337 372 12952 12954
subst 12917 12918 12910 12933 12955
spec 9371 372 12899
subst 12909 12913 12910 12956 12957
subst 12909 12910 12722 12911 12958
* 372 193
* 1759 6
= 12961 9369
refl 12960
law 12963
subst 12962 193 372 11784 12964
* 1 6
= 12536 12966
refl 12533
law 12968
subst 12967 193 372 11784 12969
subst 12906 12960 12907 12965 12970
subst 12906 12907 12722 12959 12971
refl 12903
law 12973
subst 12905 12533 12722 12972 12974
* 1 12536
= 12537 12976
refl 12534
law 12978
subst 12977 193 372 11784 12979
subst 12719 12903 12723 12975 12980
subst 12719 12723 12531 12902 12981
refl 12535
law 12983
subst 12718 12534 12531 12982 12984
subst 12540 12700 12541 12717 12985
subst 12540 12541 12532 12699 12986
subst 12539 12535 12532 12987 12984
+ 51 372
+ 51 12720
* 12989 12990
+ 51 1759
+ 51 12724
* 12992 12993
= 12994 1
+ 1 12729
+ 51 12996
+ 12990 12997
+ 5 12731
+ 51 12999
+ 12993 13000
= 13001 1
+ 12720 12997
+ 51 13003
+ 12724 13000
+ 51 13005
= 13006 372
= 13005 1
+ 12516 12997
+ 1 13009
+ 522 13000
+ 5 13011
= 13012 8
= 13011 1
+ 12516 12996
+ 51 13015
+ 522 12999
+ 51 13017
= 13018 372
= 13017 1
spec 12753 12729 12754
subst 13020 12747 12529 12758 13021
refl 13016
law 13023
subst 13019 13015 12529 13022 13024
spec 12589 12996 12596
subst 13014 13016 12557 13025 13026
refl 13010
law 13028
subst 13013 13009 12557 13027 13029
spec 12760 12997 12761
subst 13008 13010 12558 13030 13031
subst 13008 12558 12531 12559 13032
refl 13004
law 13034
subst 13007 13003 12531 13033 13035
+ 12993 1
+ 51 12759
= 13037 13038
spec 11192 12720 11193
spec 13039 12997 13040
subst 13002 13004 12532 13036 13041
* 51 12990
* 372 12990
+ 13043 13044
* 51 12993
* 1759 12993
+ 13046 13047
= 13048 1
+ 12990 13044
+ 12993 13047
= 13051 13037
= 13047 1
+ 1 12525
+ 12990 13054
+ 5 12542
+ 12993 13056
= 13057 1
+ 12720 13054
+ 51 13059
+ 12724 13056
+ 51 13061
= 13062 372
= 13061 1
+ 12516 13054
+ 1 13065
+ 522 13056
+ 5 13067
= 13068 8
spec 12753 12525 12754
refl 13066
law 13071
subst 13069 13065 12729 13070 13072
spec 12760 13054 12761
subst 13064 13066 12996 13073 13074
refl 13060
law 13076
subst 13063 13059 12996 13075 13077
spec 13039 13054 13040
subst 13058 13060 12997 13078 13079
* 1 12990
+ 13043 13081
* 5 12993
+ 13046 13083
= 13084 1
+ 12990 13081
+ 12993 13083
= 13087 13037
= 13083 1
+ 52 12802
+ 9205 12804
= 13091 1
+ 1 12802
+ 5 12804
= 13094 8
refl 13093
law 13096
subst 13095 12802 12525 12811 13097
+ 1 12804
= 13091 13099
refl 13090
law 13101
subst 13100 52 1 9266 13102
subst 13092 13093 13054 13098 13103
spec 9273 12720 9274
subst 13089 13090 13054 13104 13105
refl 13086
law 13107
subst 13088 13081 13054 13106 13108
+ 1 13083
= 13084 13110
= 13046 1
+ 11317 12843
+ 11317 12845
= 13114 1
+ 51 12843
+ 51 12845
= 13117 372
refl 13116
law 13119
subst 13118 12843 12720 12872 13120
= 13114 12876
refl 13113
law 13123
subst 13122 11317 51 11332 13124
subst 13115 13116 12990 13121 13125
spec 11339 12720 11340
subst 13112 13113 12990 13126 13127
refl 13082
law 13129
subst 13111 13043 12990 13128 13130
subst 13085 13086 13055 13109 13131
spec 9371 12990 12899
subst 13053 13082 13055 13132 13133
subst 13053 13055 12997 13080 13134
refl 13050
law 13136
subst 13052 13044 12997 13135 13137
+ 1 13047
= 13048 13139
refl 13045
law 13141
subst 13140 13043 12990 13128 13142
subst 13049 13050 12998 13138 13143
* 12992 1
+ 55 9369
= 13145 13146
spec 9372 372 9373
spec 13147 12990 13148
subst 12995 13045 12998 13144 13149
subst 12995 12998 12532 13042 13150
* 193 1
s 13152
* 12989 13153
* 12992 12522
= 13155 13145
= 12522 1
+ 12720 51
+ 12724 51
= 13159 1
+ 51 12516
+ 1 13161
spec 10659 12516 10661
+ 12516 51
+ 1 13164
+ 522 51
+ 5 13166
= 13167 8
= 12587 12924
spec 15 12516 1744
spec 13169 51 13170
refl 13165
law 13172
subst 13168 13164 13161 13171 13173
spec 12760 51 12761
subst 13160 13165 13162 13174 13175
subst 13160 13162 12990 13163 13176
s 12720
= 1 13159
+ 12720 0
s 13180
+ 12724 0
s 13182
= 13183 193
add0 12720
law 13185
refl 13181
law 13187
subst 13184 13180 12720 13186 13188
addS 12720 0
law 13190
subst 13160 13181 13178 13189 13191
refl 13158
law 13193
subst 13179 13158 13178 13192 13194
= 12522 193
= 12521 1
* 372 1
* 1759 5
= 13199 1
+ 55 12516
+ 244 522
= 13202 12924
refl 13201
law 13204
subst 13203 55 1 9754 13205
spec 9371 1 12899
subst 13200 13201 12720 13206 13207
= 12521 64
refl 13152
law 13210
subst 13209 193 372 11784 13211
subst 13197 13198 12720 13208 13212
refl 13153
law 13214
subst 13196 13152 12720 13213 13215
subst 13157 13178 13158 13195 13216
subst 13157 13158 12990 13177 13217
refl 13154
law 13219
subst 13156 13153 12990 13218 13220
* 1 12522
= 12523 13222
s 193
= 6127 1
+ 372 51
+ 1759 51
= 13227 1
+ 51 11765
+ 51 1832
= 13230 372
refl 13229
law 13232
subst 13231 11765 372 11767 13233
spec 11191 51 11761
subst 13228 13229 12989 13234 13235
s 372
= 1 13227
+ 372 0
s 13239
+ 1759 0
s 13241
= 13242 193
add0 372
law 13244
refl 13240
law 13246
subst 13243 13239 372 13245 13247
addS 372 0
law 13249
subst 13228 13240 13237 13248 13250
refl 13226
law 13252
subst 13238 13226 13237 13251 13253
= 6127 193
refl 13224
law 13256
subst 13255 193 372 11784 13257
subst 13225 13237 13226 13254 13258
subst 13225 13226 12989 13236 13259
* 13224 13153
refl 13261
law 13262
subst 13223 13224 12989 13260 13263
subst 12524 13154 12991 13221 13264
subst 12524 12991 12532 13151 13265
subst 12524 12532 12535 12988 13266
subst 12519 193 5 12520 13267
mp 12512 12513 13268
intro 13269
mp 12509 1744 13270
intro 13271
gen 13272
mp 196 12502 13273
intro 13274
dne 13275
intro 13276
gen 13277
mp 530 12500 13278
intro 13279
spec 198 1 1744
mp 376 3213 1744
mp 3209 13282 3223
intro 13283
mp 192 13281 13284
intro 13285
gen 13286
mp 521 13280 13287
intro 13288
imp 508 89
all 13290
= 7815 17
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 788 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
* 193 5
spec 498 13302 1744
spec 13301 17 13303
imp 796 89
all 13305
imp 13306 89
spec 13305 1 1744
imp 7822 796
* 559 1
+ 13310 5
= 13311 259
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 5599 13316
imp 13317 89
imp 13318 5608
all 13319
= 501 696
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 269 13325
imp 13326 89
= 696 271
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 269 13332
imp 13333 89
imp 13327 13334
all 13335
all 13336
spec 512 112 1744
spec 13337 17 13338
spec 13320 5 13339
spec 13309 1 13340
mp 508 13341 1744
mp 278 13308 13342
intro 13343
mp 13307 1744 13344
intro 13345
gen 13346
mp 13291 13304 13347
intro 13348
dne 13349
gen 13350
gen 13351
gen 13352
mp 519 13289 13353
intro 13354
mp 507 1744 7961
intro 13356
dne 13357
mp 269 1744 13358
mp 505 1744 1744
intro 13360
intro 13361
mp 507 1744 13362
intro 13363
dne 13364
spec 642 1 1744
= 337 1
= 1 7974
subst 13368 501 127 1744 7985
subst 13367 501 271 7986 13369
mp 272 13366 13370
intro 13371
mp 644 1744 13372
intro 13373
gen 13374
mp 504 13365 13375
intro 13376
dne 13377
mp 275 13359 13378
intro 13379
intro 13380
gen 13381
gen 13382
gen 13383
gen 13384
mp 513 13355 13385
intro 13386
= 487 168
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 485 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 497 13397
all 13398
= 7 168
imp 13400 89
all 13401
imp 13402 89
+ 12503 5
= 13404 0
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
ind 497
+ 58 0
= 13416 0
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 430 13421
imp 13422 89
spec 13412 0 1744
mp 430 1744 11722
* 193 0
+ 13426 0
= 13427 0
spec 13418 0 1744
* 6 0
+ 13430 0
= 13431 1
mul0 193
law 13433
add0 13426
law 13435
subst 13432 13426 0 13434 13436
mp 13428 13429 13437
intro 13438
mp 13420 13425 13439
intro 13440
mp 13423 13424 13441
intro 13442
mp 13414 13415 13443
+ 743 5
= 13445 303
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 10818 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
mp 491 1744 1744
intro 13456
intro 13457
mp 493 1744 13458
intro 13459
dne 13460
+ 8023 5
= 13462 305
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 10905 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
= 6 303
imp 13473 89
= 5823 305
imp 13475 89
all 13476
imp 13477 89
+ 743 168
= 13479 303
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13478 13484
imp 13485 89
spec 13470 6 1744
imp 1751 89
= 5828 5
imp 13489 89
all 13490
imp 13491 89
imp 13488 13492
imp 1755 13493
spec 210 6 1744
spec 13494 303 13495
mp 7146 13496 1744
mp 13474 13497 1744
mp 13478 1744 13498
+ 486 6
= 13500 168
spec 13481 1 1744
+ 306 168
= 13503 1
s 487
s 8007
= 13506 193
refl 13505
law 13508
subst 13507 487 17 1744 13509
addS 486 5
law 13511
subst 13504 13505 168 13510 13512
mp 13501 13502 13513
intro 13514
mp 13483 13499 13515
intro 13516
mp 13486 13487 13517
intro 13518
mp 13472 1744 13519
intro 13520
+ 743 0
= 13522 303
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 8730 13527
imp 13528 89
spec 13470 0 1744
spec 430 112 1744
mp 8730 1744 13531
* 303 193
+ 13533 0
= 13534 168
spec 13524 193 1744
+ 8446 0
= 13537 1
+ 486 303
= 8291 1
+ 64 1
+ 64 168
= 13541 13542
= 1 305
subst 2523 6 303 1744 2525
refl 303
law 13546
subst 13544 303 6 13545 13547
+ 58 6
refl 13549
law 13550
subst 13543 6 303 13548 13551
subst 13540 13500 168 13513 13552
mulS 303 1
law 13554
add0 13533
law 13556
subst 13538 13533 13539 13555 13557
subst 13538 13539 168 13553 13558
mp 13535 13536 13559
intro 13560
mp 13526 13532 13561
intro 13562
mp 13529 13530 13563
intro 13564
mp 13472 1744 13565
intro 13566
mp 13474 13521 13567
intro 13568
dne 13569
mp 13472 1744 13570
intro 13571
gen 13572
mp 490 13461 13573
intro 13574
dne 13575
intro 13576
mp 493 1744 8181
intro 13578
dne 13579
mp 485 13577 13580
mp 13455 1744 13581
intro 13582
gen 13583
mp 496 1744 13584
intro 13585
dne 13586
intro 13587
gen 13588
mp 13399 13444 13589
gen 13590
mp 499 13387 13591
intro 13592
= 8 303
imp 13594 89
all 13595
imp 13596 89
imp 13597 467
imp 376 13598
all 13599
imp 13600 471
imp 13601 89
imp 13602 89
imp 376 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 479 13608
all 13609
= 8 0
imp 13611 89
all 13612
imp 13613 89
imp 13614 467
imp 376 13615
all 13616
imp 13617 200
imp 13618 89
imp 13619 89
imp 376 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
ind 479
= 59 168
imp 13627 89
all 13628
imp 13629 89
imp 13614 13630
imp 376 13631
all 13632
imp 102 89
imp 13633 13634
imp 13635 89
imp 13636 89
imp 430 13637
imp 13638 89
spec 13623 193 1744
= 372 0
imp 13641 89
all 13642
imp 13643 89
spec 181 0 1744
spec 2511 1 2512
spec 2510 0 13646
mp 376 13647 1744
mp 13614 13648 1744
mp 13644 13645 13649
intro 13650
dne 13651
intro 13652
intro 13653
gen 13654
mp 13633 1744 13655
mp 102 13656 7797
intro 13657
mp 13636 13425 13658
intro 13659
mp 13639 13640 13660
intro 13661
mp 13625 13626 13662
= 8 305
imp 13664 89
all 13665
imp 13666 89
imp 13667 467
imp 376 13668
all 13669
imp 13670 2021
imp 13671 89
imp 13672 89
imp 376 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
* 5 168
= 372 13679
imp 13680 89
all 13681
imp 13682 89
* 17 303
= 59 13684
imp 13685 89
all 13686
imp 13687 89
imp 13597 13688
imp 376 13689
all 13690
= 113 13679
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13691 13696
imp 13697 89
imp 13698 89
imp 13683 13699
imp 13700 89
spec 13676 12966 1744
= 372 168
imp 13703 89
all 13704
imp 13705 89
spec 441 6 3351
mp 376 13707 1744
spec 430 5 1744
mp 13706 13708 13709
mp 13683 1744 13710
imp 2523 89
= 70 112
imp 13713 89
all 13714
imp 13715 89
= 70 148
imp 13717 89
all 13718
imp 13719 89
imp 13716 13720
spec 455 1 1744
spec 454 5 13722
spec 13721 168 13723
imp 546 594
imp 376 13725
spec 13726 1 1744
mp 376 13727 1744
spec 457 17 11025
spec 209 168 11023
mp 13597 13730 1744
mp 13712 13731 1744
mp 485 13729 13732
mp 463 13728 13733
mp 467 13724 13734
mp 13688 1744 13735
intro 13736
= 64 13679
spec 13686 5 1744
= 5465 13684
subst 3220 1 168 1744 3222
* 1 303
= 486 13742
spec 66 168 1744
spec 13743 5 13744
subst 13740 168 1 13741 13745
mp 13738 13739 13746
intro 13747
mp 13688 1744 13748
intro 13749
mp 13712 13737 13750
intro 13751
dne 13752
intro 13753
intro 13754
gen 13755
mp 13691 1744 13756
= 8 13679
imp 13758 89
all 13759
imp 13760 89
spec 6951 1 6952
spec 8679 12966 13762
mp 121 13763 1744
spec 382 1 1744
spec 381 6 13765
mp 13706 13766 13709
mp 13761 13764 13767
mp 13695 13757 13768
intro 13769
mp 13698 13711 13770
intro 13771
mp 13701 13702 13772
intro 13773
intro 13774
mp 121 1744 1744
intro 13776
intro 13777
mp 472 1744 13778
intro 13779
dne 13780
mp 121 13775 13781
intro 13782
mp 470 1744 1744
intro 13784
intro 13785
mp 472 1744 13786
intro 13787
dne 13788
mp 470 13783 13789
intro 13790
mp 473 1744 1744
intro 13792
intro 13793
mp 475 1744 13794
intro 13795
dne 13796
mp 473 13791 13797
intro 13798
mp 475 1744 7107
intro 13800
dne 13801
mp 376 13799 13802
intro 13803
mp 476 13804 1744
mp 13678 1744 13805
intro 13806
gen 13807
mp 478 1744 13808
intro 13809
dne 13810
intro 13811
gen 13812
mp 13610 13663 13813
gen 13814
mp 481 13593 13815
intro 13816
+ 1836 1
= 13818 1832
imp 13819 89
all 13820
imp 13821 89
= 4277 18
imp 13823 89
all 13824
imp 13825 89
imp 13826 2758
all 13827
spec 166 5 1744
spec 13828 1 13829
spec 164 51 13830
= 169 1832
imp 13832 89
all 13833
imp 13834 89
= 13818 168
imp 13836 89
all 13837
imp 13838 89
+ 4228 1
= 13840 303
imp 13841 89
all 13842
imp 13843 89
= 13840 5
imp 13845 89
all 13846
imp 13847 89
imp 1755 13848
imp 13844 13849
+ 4264 1
= 13851 17
imp 13852 89
all 13853
imp 13854 89
= 13851 5
imp 13856 89
all 13857
imp 13858 89
imp 108 13859
imp 13855 13860
all 13861
spec 125 1832 1744
spec 13862 6 13863
spec 13850 11765 13864
= 1832 6
imp 1838 13848
spec 110 1832 1744
spec 13867 6 13868
subst 2523 6 1759 1855 2525
subst 1838 1759 6 13870 1835
mp 13866 13869 13871
mp 13839 13865 13872
= 7 1832
imp 13874 89
all 13875
imp 13876 89
= 304 168
imp 13878 89
all 13879
imp 13880 89
imp 186 1755
imp 13881 13882
spec 2963 193 2964
spec 13883 11765 13884
mp 173 13885 1744
= 193 11765
imp 11764 186
spec 110 193 1744
spec 13888 11765 13889
subst 11768 11765 372 11767 11782
subst 11764 372 11765 13891 11784
mp 13887 13890 13892
mp 13877 13886 13893
mp 13835 13873 13894
mp 13822 13831 13895
intro 13896
gen 13897
gen 13898
mp 459 13817 13899
intro 13900
= 3387 531
imp 13902 89
all 13903
imp 13904 89
* 112 64
= 13906 69
spec 13903 64 1744
* 127 9847
= 13909 1
* 444 5
* 3476 17
= 13912 5465
refl 13911
law 13914
subst 13913 444 17 1744 13915
= 1 13912
spec 4140 5 4147
subst 13917 13911 13906 13918 13915
subst 13910 13911 69 13916 13919
mp 13907 13908 13920
intro 13921
mp 13905 1744 13922
intro 13923
gen 13924
mp 447 1744 13925
intro 13926
dne 13927
intro 13928
gen 13929
gen 13930
gen 13931
mp 456 13901 13932
intro 13933
+ 11317 1
= 13935 69
imp 13936 89
all 13937
imp 13938 89
= 372 11317
imp 13940 89
all 13941
imp 13942 89
= 13935 5
imp 13944 89
all 13945
imp 13946 89
imp 13947 376
imp 13943 13948
spec 2511 11317 2512
spec 13949 59 13950
= 51 11317
= 51 1
imp 13953 376
spec 110 51 1744
spec 13954 11317 13955
= 1 11317
refl 11317
law 13958
subst 13957 11317 51 11332 13959
mp 13952 13956 13960
mp 13943 13951 13961
= 13935 148
imp 13963 89
all 13964
imp 13965 89
imp 376 13966
imp 671 13967
= 8741 3476
imp 13969 89
all 13970
imp 13971 89
imp 108 13972
imp 542 13973
all 13974
spec 8756 5 8757
spec 13975 51 13976
spec 13968 1 13977
mp 435 13978 1744
mp 376 13979 1744
mp 13939 13962 13980
intro 13981
intro 13982
gen 13983
gen 13984
mp 443 13934 13985
intro 13986
imp 97 430
spec 175 0 1744
spec 13988 1 13989
mp 97 13990 10800
gen 13991
mp 431 13987 13992
intro 13993
= 51 251
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 249 13999
imp 14000 89
= 51 271
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 269 14006
imp 14007 89
s 4123
+ 14009 1
= 14010 285
imp 14011 89
all 14012
imp 14013 89
+ 290 4123
= 51 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 14008 14022
imp 395 14023
all 14024
all 14025
imp 14001 89
imp 14026 14027
imp 14028 89
imp 14029 89
imp 14001 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
spec 423 51 1744
s 11317
= 224 14037
imp 14038 89
all 14039
imp 14040 89
* 1 14037
+ 14042 51
= 51 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14041 14048
imp 14049 89
* 168 51
s 14051
= 7 14052
imp 14053 89
all 14054
imp 14055 89
* 1 14052
+ 14057 5
= 51 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14056 14063
imp 14064 89
s 9823
+ 14066 1
* 283 51
s 14068
= 14067 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 9823
= 51 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
imp 14065 14082
imp 395 14083
all 14084
all 14085
imp 14050 89
imp 14086 14087
imp 14088 89
imp 14089 89
imp 14050 14090
imp 14091 89
spec 14033 51 1744
+ 223 0
= 14094 14037
spec 14039 0 1744
= 14094 1
+ 51 51
= 1 14037
= 14037 1
= 1 14098
= 14098 1
+ 51 0
s 14103
= 14104 193
add0 51
law 14106
refl 14104
law 14108
subst 14105 14103 51 14107 14109
addS 51 0
law 14111
subst 14102 14104 223 14110 14112
refl 14098
law 14114
subst 14101 14098 223 14113 14115
= 14037 193
refl 14037
law 14118
subst 14117 11317 51 11332 14119
subst 14100 223 14098 14116 14120
subst 14099 14037 14098 14121 14119
+ 14098 0
add0 14098
law 14124
= 14094 11770
refl 14094
law 14127
subst 14126 223 14098 14116 14128
subst 14097 14123 14098 14125 14129
subst 14097 14098 14037 14122 14130
mp 14095 14096 14131
intro 14132
mp 14041 1744 14133
* 0 14037
+ 14135 51
= 51 14136
spec 14045 0 1744
= 1 14136
= 14136 1
+ 0 51
spec 3 51 1744
= 14136 11765
= 14135 1
* 0 14098
spec 49 14098 1744
= 14135 48
refl 14135
law 14148
subst 14147 14037 14098 14121 14149
subst 14144 14145 0 14146 14150
refl 14136
law 14152
subst 14143 14135 0 14151 14153
subst 14140 14141 51 14142 14154
subst 14139 14136 51 14155 14153
mp 14137 14138 14156
intro 14157
mp 14047 14134 14158
intro 14159
mp 14050 1744 14160
mp 14086 1744 7196
mp 14050 14162 14160
intro 14163
mp 14089 14161 14164
intro 14165
mp 14092 14093 14166
intro 14167
mp 14035 14036 14168
intro 14169
gen 14170
mp 426 13994 14171
intro 14172
+ 148 1
= 14174 17
imp 14175 89
all 14176
imp 14177 89
= 113 148
imp 14179 89
all 14180
imp 14181 89
= 128 146
imp 14183 89
all 14184
imp 14185 89
= 147 5
imp 14187 89
all 14188
imp 14189 89
imp 14190 807
imp 14186 14191
spec 6951 70 6952
spec 14192 5 14193
= 128 3476
imp 14195 89
all 14196
imp 14197 89
imp 376 14198
spec 382 17 1744
spec 14199 1 14200
imp 3210 376
imp 97 14202
spec 210 0 1744
spec 14203 1 14204
mp 97 14205 10800
refl 0
law 14207
subst 191 0 1 1744 14208
mp 191 1744 14209
intro 14210
mp 3210 14206 14211
mp 376 14201 14212
mp 14182 14194 14213
= 148 1
imp 14215 14190
spec 110 70 1744
spec 14216 5 14217
mp 384 14218 1744
mp 14178 14214 14219
intro 14220
* 17 0
mul0 17
law 14223
= 148 444
refl 70
law 14226
subst 14225 1 0 1744 14227
subst 14215 14222 0 14224 14228
= 1 148
subst 14230 70 5 1744 14227
subst 4576 70 0 14229 14231
mp 1762 1744 14232
intro 14233
mp 192 14221 14234
mp 117 1744 14235
intro 14236
gen 14237
mp 386 1744 14238
intro 14239
dne 14240
intro 14241
intro 14242
gen 14243
gen 14244
mp 391 14173 14245
intro 14246
+ 9208 1
= 14248 69
imp 14249 89
all 14250
imp 14251 89
= 25 9208
imp 14253 89
all 14254
imp 14255 89
= 113 10028
imp 14257 89
all 14258
imp 14259 89
+ 10028 1
= 14261 5
imp 14262 89
all 14263
imp 14264 89
imp 14265 121
imp 14260 14266
spec 8680 9205 8681
spec 14267 59 14268
= 5 9205
imp 4576 121
spec 110 5 1744
spec 14271 9205 14272
= 1 9208
refl 9205
law 14275
subst 14274 9205 5 3931 14276
mp 14270 14273 14277
mp 14256 14269 14278
= 14261 148
imp 14280 89
all 14281
imp 14282 89
imp 376 14283
imp 10840 14284
= 147 3476
imp 14286 89
all 14287
imp 14288 89
imp 108 14289
imp 8722 14290
all 14291
* 337 17
+ 14293 1
= 14294 148
imp 14295 89
all 14296
imp 14297 89
imp 108 14298
imp 2762 14299
all 14300
all 14301
spec 157 5 1744
spec 14302 5 14303
spec 14292 51 14304
spec 14285 1 14305
mp 7138 14306 7140
mp 376 14307 1744
mp 14252 14279 14308
intro 14309
gen 14310
gen 14311
mp 383 14247 14312
intro 14313
mp 359 1744 1744
intro 14315
intro 14316
mp 361 3043 14317
intro 14318
dne 14319
mp 228 14320 1744
mp 232 14321 1744
intro 14322
intro 14323
intro 14324
gen 14325
gen 14326
gen 14327
mp 371 14314 14328
intro 14329
imp 3220 89
spec 209 5 11023
imp 471 463
spec 206 5 1744
spec 14333 1 14334
mp 200 14335 1744
mp 204 14332 14336
spec 14271 1 14272
subst 3220 1 5 1744 3222
mp 104 14338 14339
mp 108 1744 14340
intro 14341
mp 14331 14337 14342
intro 14343
gen 14344
gen 14345
mp 222 14330 14346
intro 14347
spec 2963 1 2964
spec 2037 5 14349
spec 6112 1 6113
mp 108 14351 1744
mp 187 14352 1744
mp 186 14350 14353
mp 204 14354 1744
mp 2953 2954 14355
intro 14356
dne 14357
intro 14358
intro 14359
gen 14360
gen 14361
mp 215 14348 14362
intro 14363
mp 192 13281 1744
= 735 112
imp 14366 89
all 14367
imp 14368 89
spec 14367 1 1744
+ 305 5
= 14371 1
= 1 133
refl 135
law 14374
subst 14373 135 17 1744 14375
subst 2968 17 135 14376 2980
= 14371 128
+ 51 4224
+ 112 193
+ 127 6
= 1 14381
= 14381 1
+ 127 1759
= 14384 1
+ 51 4276
= 14386 372
spec 9598 1 9599
refl 4255
law 14389
subst 14387 113 4224 14388 14390
+ 127 372
+ 51 128
= 14392 14393
spec 9610 51 9611
spec 14394 1 14395
subst 14385 4255 14379 14391 14396
= 14381 128
refl 14380
law 14399
subst 14398 193 372 11784 14400
subst 14383 4254 14379 14397 14401
subst 14382 14380 14379 14402 14400
+ 4198 1
+ 4252 5
= 14405 1
+ 4252 1
= 14407 14393
spec 11192 112 11193
spec 14408 1 14409
subst 14406 4255 14379 14391 14410
= 14371 13
refl 304
law 14413
subst 14412 303 4198 10202 14414
subst 14372 14404 14379 14411 14415
subst 14372 14379 14380 14403 14416
subst 14378 193 5 12520 14417
subst 14372 135 17 14377 14418
mp 2032 14370 14419
intro 14420
mp 14369 1744 14421
intro 14422
gen 14423
mp 196 14365 14424
intro 14425
dne 14426
mp 2035 1744 14427
intro 14428
= 112 113
subst 14430 0 1 3223 3969
subst 5341 25 5 1744 14431
mp 37 1744 14432
intro 14433
dne 14434
mp 2035 1744 14435
intro 14436
mp 192 14429 14437
intro 14438
dne 14439
mp 2035 1744 14440
intro 14441
gen 14442
mp 107 1744 14443
intro 14444
dne 14445
intro 14446
intro 14447
gen 14448
gen 14449
mp 211 14364 14450
intro 14451
imp 186 89
= 8 168
imp 14454 89
all 14455
imp 14456 89
imp 14453 14457
all 14458
imp 206 14459
all 14460
imp 97 89
imp 14462 13614
all 14463
ind 206
mp 97 1744 10800
intro 14466
dne 14467
intro 14468
gen 14469
mp 14464 14465 14470
= 25 303
imp 14472 89
all 14473
imp 14474 89
spec 175 1 1744
spec 174 17 14476
imp 2021 546
spec 14478 1 1744
mp 121 2754 1744
subst 2731 193 5 12520 14480
mp 2035 1744 14481
intro 14482
mp 471 14479 14483
mp 463 14477 14484
subst 13667 193 5 12520 14485
mp 14475 1744 14486
intro 14487
gen 14488
mp 196 14365 14489
intro 14490
dne 14491
mp 14457 1744 14492
intro 14493
spec 97 6 1744
subst 13597 0 1 3223 14495
mp 14457 1744 14496
intro 14497
mp 192 14494 14498
intro 14499
dne 14500
intro 14501
gen 14502
intro 14503
gen 14504
mp 14461 14471 14505
mp 207 14452 14506
intro 14507
= 193 0
imp 14509 89
= 6 193
imp 14511 89
all 14512
imp 14513 89
imp 14510 14514
imp 198 14515
all 14516
= 0 0
imp 14518 89
= 0 193
imp 14520 89
all 14521
imp 14522 89
imp 14519 14523
ind 198
mp 14518 1744 14208
intro 14526
dne 14527
intro 14528
mp 14524 14525 14529
= 193 193
spec 14512 1 1744
refl 193
law 14533
mp 14531 14532 14534
intro 14535
intro 14536
intro 14537
gen 14538
mp 14517 14530 14539
mp 199 14508 14540
intro 14541
mp 186 14350 1744
spec 110 1 1744
spec 109 5 14544
subst 3341 5 1 1744 3349
mp 3220 14545 14546
mp 204 14543 14547
mp 2953 2954 14548
intro 14549
intro 14550
gen 14551
gen 14552
mp 190 14542 14553
intro 14554
nz 1
law 14556
+ 5 193
= 14558 1839
+ 1 6
= 14560 11770
= 6 0
imp 14561 14562
+ 1 168
= 14564 13
= 168 5
imp 14565 14566
all 14567
spec 46 193 1744
spec 14568 0 14569
spec 14563 5 14570
+ 17 6
= 14572 1
= 1 1841
refl 1839
law 14575
subst 14574 1839 5 1845 14576
subst 11740 5 1839 14577 1744
+ 17 1759
= 14579 1
+ 17 372
= 14581 11749
spec 9452 51 9453
spec 14582 1 14583
subst 14580 10658 11737 11747 14584
= 14572 25
refl 14558
law 14587
subst 14586 193 372 11784 14588
subst 14573 10657 11737 14585 14589
subst 14573 11737 7 11759 14590
subst 14573 7 1839 14578 14591
mp 14559 14571 14592
mp 14509 14557 14593
mp 89 1744 14594
intro 14595
gen 14596
mp 179 1744 14597
intro 14598
dne 14599
intro 14600
gen 14601
mp 182 14555 14602
intro 14603
spec 13879 1 1744
+ 303 5
= 14606 193
= 1 135
refl 25
law 14609
subst 14608 25 5 1744 14610
subst 3341 5 25 14611 3349
= 14606 1
+ 51 42
s 25
s 135
= 1 14616
= 14616 1
+ 42 51
+ 5 112
+ 14620 51
= 14621 1
+ 1 4196
spec 10659 17 10661
+ 1 1836
+ 5 4228
= 14626 8
refl 14625
law 14628
subst 14627 1836 4196 4227 14629
+ 14620 1
= 14631 9450
spec 22 17 9154
spec 14632 51 14633
subst 14622 14625 14623 14630 14634
subst 14622 14623 14614 14624 14635
s 42
= 1 14621
+ 42 0
s 14639
+ 14620 0
s 14641
= 14642 193
add0 42
law 14644
refl 14640
law 14646
subst 14643 14639 42 14645 14647
addS 42 0
law 14649
subst 14622 14640 14637 14648 14650
refl 14619
law 14652
subst 14638 14619 14637 14651 14653
= 14616 193
spec 4225 1 4226
refl 14615
law 14657
subst 14655 25 42 14656 14658
subst 14618 14637 14619 14654 14659
subst 14618 14619 14614 14636 14660
subst 14617 14615 14614 14661 14658
+ 4198 5
= 14663 1
+ 51 135
= 14665 372
refl 11749
law 14667
subst 14666 25 42 14656 14668
= 14404 4255
spec 11192 17 11193
spec 14670 1 14671
subst 14664 11749 14614 14669 14672
= 14606 13
refl 169
law 14675
subst 14674 168 4196 4242 14676
subst 14613 11748 14614 14673 14677
subst 14613 14614 14615 14662 14678
subst 14607 25 5 14612 14679
mp 170 14605 14680
intro 14681
mp 13881 1744 14682
intro 14683
gen 14684
mp 107 1744 14685
intro 14686
dne 14687
intro 14688
gen 14689
gen 14690
mp 176 14604 14691
intro 14692
spec 130 1 1744
+ 113 5
= 14695 18
= 4277 113
= 4276 112
imp 14697 14698
= 6662 8
= 6661 5
imp 14700 14701
all 14702
spec 40 113 1744
spec 14703 17 14704
spec 14699 5 14705
+ 4276 17
= 14707 1
+ 1 14620
+ 133 5
= 1 14710
= 14710 1
+ 4191 5
= 14713 1
+ 5 4224
spec 32 112 9468
+ 17 4276
= 14717 25
refl 9450
law 14719
subst 14718 113 4224 14388 14720
+ 4191 1
+ 17 128
= 14722 14723
spec 9111 112 9112
spec 14724 1 14725
subst 14714 9450 14715 14721 14726
subst 14714 14715 14709 14716 14727
= 14710 13
spec 9598 5 9599
refl 159
law 14731
subst 14729 135 14620 14730 14732
subst 14712 14631 14709 14728 14733
subst 14711 159 14709 14734 14732
+ 4224 5
+ 5 127
+ 14737 17
= 14738 1
+ 1 135
+ 5 133
= 14741 8
refl 14740
law 14743
subst 14742 135 14620 14730 14744
+ 14737 1
= 14746 4258
spec 22 112 9154
spec 14747 5 14748
subst 14739 14740 14709 14745 14749
= 14707 42
refl 14695
law 14752
subst 14751 113 4224 14388 14753
subst 14708 14736 14709 14750 14754
subst 14708 14709 159 14735 14755
subst 14708 159 18 1744 14756
mp 14696 14706 14757
mp 114 14694 14758
intro 14759
mp 132 1744 14760
intro 14761
gen 14762
mp 162 1744 14763
intro 14764
dne 14765
intro 14766
gen 14767
gen 14768
gen 14769
mp 167 14693 14770
intro 14771
+ 1159 1
= 14773 146
imp 14774 89
all 14775
imp 14776 89
+ 4041 1
= 14778 1159
imp 14779 89
all 14780
imp 14781 89
+ 9823 3387
+ 1159 14783
= 14784 146
spec 14780 14783 1744
+ 5634 64
+ 4041 14787
= 14788 1109
= 1 8998
refl 653
law 14791
subst 14790 653 127 1744 14792
subst 7976 127 653 14793 7978
* 8998 5
+ 5634 14795
+ 4041 14796
* 8998 1
= 14797 14798
= 1 4276
refl 113
law 14801
subst 14800 113 17 1744 14802
subst 2968 17 113 14803 2980
= 14797 1
+ 9823 948
+ 3327 14806
+ 64 14807
* 653 113
* 8998 4276
= 1 14810
= 14810 1
+ 5 337
* 14813 4224
+ 17 259
* 14815 14737
= 14816 1
+ 64 9823
+ 3327 948
+ 14818 14819
+ 9847 5634
+ 988 5542
+ 14821 14822
= 14823 1
+ 9823 14819
+ 64 14825
+ 5634 14822
+ 9847 14827
= 14828 9865
+ 5634 9081
+ 988 11177
= 14830 14831
spec 12191 3327 12192
spec 14832 948 14833
refl 14826
law 14835
subst 14829 14825 14807 14834 14836
+ 14821 1
+ 9847 11177
= 14838 14839
spec 9975 9823 9976
spec 14840 14819 14841
subst 14824 14826 14808 14837 14842
* 5 4224
* 337 4224
+ 14844 14845
* 17 14737
* 259 14737
+ 14847 14848
= 14849 1
+ 14818 14845
+ 14821 14848
= 14852 14838
= 14848 1
+ 3392 1159
+ 9675 4041
= 14856 1
+ 3327 1159
+ 988 4041
= 14859 9081
spec 9682 112 9683
refl 14858
law 14862
subst 14860 1159 948 14861 14863
+ 1 4041
= 14856 14865
refl 14855
law 14867
subst 14866 3392 3327 9684 14868
subst 14857 14858 14819 14864 14869
* 259 8
+ 9675 9681
= 14871 14872
* 696 8
* 696 5
+ 14875 12335
= 14874 14876
all 14877
spec 74 337 1744
spec 14878 1 14879
spec 14873 112 14880
subst 14854 14855 14819 14870 14881
refl 14851
law 14883
subst 14853 14845 14819 14882 14884
+ 1 14848
= 14849 14886
= 14847 1
+ 59 9823
+ 69 5634
= 14890 12028
refl 14889
law 14892
subst 14891 59 64 11237 14893
spec 9222 1 9223
spec 72 112 14895
subst 14888 14889 14818 14894 14896
refl 14846
law 14898
subst 14887 14844 14818 14897 14899
subst 14850 14851 14820 14885 14900
* 14815 1
+ 70 9681
= 14902 14903
* 135 1
+ 444 59
= 14905 14906
all 14907
spec 80 5 1744
spec 14908 337 14909
spec 14904 4224 14910
subst 14817 14846 14820 14901 14911
subst 14817 14820 14808 14843 14912
* 14813 113
* 14815 4276
= 14915 14902
refl 14914
law 14917
subst 14916 113 4224 14388 14918
* 1 4276
= 14810 14920
spec 9314 5 9315
refl 14809
law 14923
subst 14921 653 14813 14922 14924
subst 14812 14914 14814 14919 14925
subst 14812 14814 14808 14913 14926
subst 14811 14809 14808 14927 14924
+ 3327 9823
+ 64 14929
+ 948 14930
+ 988 5634
+ 9847 14932
+ 5542 14933
= 14934 1
+ 948 14929
+ 64 14936
+ 5542 14932
+ 9847 14938
= 14939 9865
= 14938 1
+ 948 9823
+ 3327 14942
+ 5542 5634
+ 988 14944
= 14945 9081
+ 5542 1
+ 1 5542
= 14947 14948
spec 15 948 1744
spec 14949 9823 14950
refl 14943
law 14952
subst 14946 14942 14806 14951 14953
+ 5542 9081
+ 988 14947
= 14955 14956
+ 5569 8
+ 5569 1
+ 5 14959
= 14958 14960
all 14961
spec 34 948 1744
spec 14962 3327 14963
spec 14957 9823 14964
subst 14941 14943 14807 14954 14965
refl 14937
law 14967
subst 14940 14936 14807 14966 14968
+ 5542 9865
+ 9847 14947
= 14970 14971
spec 14962 64 14963
spec 14972 14929 14973
subst 14935 14937 14808 14969 14974
* 653 1
+ 9823 14976
+ 948 14977
+ 5542 14796
= 14979 14947
= 14796 1
+ 64 3327
+ 9823 14982
+ 9847 988
+ 5634 14984
= 14985 1
+ 9823 3327
+ 64 14987
+ 5634 988
+ 9847 14989
= 14990 9865
spec 12029 3327 12030
refl 14988
law 14993
subst 14991 14987 14929 14992 14994
+ 5634 9865
= 14996 14839
spec 12191 64 12192
spec 14997 3327 14998
subst 14986 14988 14930 14995 14999
= 14796 11177
= 14795 1
* 14813 1
* 14815 5
= 15004 1
+ 59 3392
+ 69 9675
= 15007 1
+ 64 3392
+ 9847 9675
= 15010 9865
refl 15009
law 15012
subst 15011 3392 3327 9684 15013
= 15007 9688
refl 15006
law 15016
subst 15015 59 64 11237 15017
subst 15008 15009 14982 15014 15018
spec 14904 1 14910
subst 15005 15006 14982 15019 15020
= 14795 64
refl 14976
law 15023
subst 15022 653 14813 14922 15024
subst 15002 15003 14982 15021 15025
refl 14977
law 15027
subst 15001 14976 14982 15026 15028
subst 14981 14983 14930 15000 15029
refl 14978
law 15031
subst 14980 14977 14930 15030 15032
+ 1 14796
= 14797 15034
+ 1159 14977
refl 15036
law 15037
subst 15035 1159 948 14861 15038
subst 14805 14978 14931 15033 15039
subst 14805 14931 14808 14975 15040
subst 14805 14808 14809 14928 15041
subst 14799 113 17 14804 15042
subst 14789 653 127 14794 15043
mp 14785 14786 15044
intro 15045
mp 14782 1744 15046
intro 15047
gen 15048
mp 116 1744 15049
intro 15050
dne 15051
mp 14777 1744 15052
intro 15053
gen 15054
mp 131 1744 15055
intro 15056
dne 15057
intro 15058
intro 15059
gen 15060
gen 15061
gen 15062
gen 15063
mp 158 14772 15064
intro 15065
+ 4188 1
= 15067 133
imp 15068 89
all 15069
imp 15070 89
+ 1162 1
= 15072 4188
imp 15073 89
all 15074
imp 15075 89
+ 4188 8
= 15077 133
spec 15074 8 1744
+ 1162 18
= 15080 4224
+ 8998 1
= 15080 15082
= 15080 1
+ 5 4249
+ 1 15085
+ 653 113
+ 8998 4276
= 1 15088
= 15088 1
+ 14813 4224
+ 14815 14737
= 15092 1
+ 1 4249
+ 5 15094
spec 32 4249 9468
+ 337 4224
+ 5 15097
+ 259 14737
+ 17 15099
= 15100 25
= 15099 1
+ 1 4188
+ 5 1162
= 15104 8
spec 9314 112 9315
refl 15103
law 15107
subst 15105 4188 4249 15106 15108
+ 696 8
+ 5 1444
= 15110 15111
all 15112
spec 34 337 1744
spec 15113 1 15114
spec 4216 112 15115
subst 15102 15103 15094 15109 15116
refl 15098
law 15118
subst 15101 15097 15094 15117 15119
+ 14815 1
+ 17 1337
= 15121 15122
spec 9111 337 9112
spec 15123 4224 15124
subst 15093 15098 15095 15120 15125
subst 15093 15095 15086 15096 15126
+ 14813 113
+ 14815 4276
= 15129 15121
refl 15128
law 15131
subst 15130 113 4224 14388 15132
+ 1 4276
= 15088 15134
refl 15087
law 15136
subst 15135 653 14813 14922 15137
subst 15090 15128 15091 15133 15138
subst 15090 15091 15086 15127 15139
subst 15089 15087 15086 15140 15137
+ 4249 13
+ 127 259
+ 15143 9163
= 15144 1
+ 1 14813
+ 112 15146
+ 5 14815
+ 127 15148
= 15149 1
+ 112 14813
+ 1 15151
+ 127 14815
+ 5 15153
= 15154 8
+ 127 25
= 15156 14723
spec 9610 5 9611
spec 15157 337 15158
refl 15152
law 15160
subst 15155 15151 15085 15159 15161
spec 4259 14813 9618
subst 15150 15152 15086 15162 15163
+ 337 13
+ 112 15165
+ 259 9163
+ 127 15167
= 15168 128
= 15167 1
+ 1 653
+ 5 8998
= 15172 8
refl 15171
law 15174
subst 15173 653 14813 14922 15175
spec 4216 5 15115
subst 15170 15171 15146 15176 15177
refl 15166
law 15179
subst 15169 15165 15146 15178 15180
+ 15143 1
+ 127 1337
= 15182 15183
+ 653 1
= 15185 9607
all 15186
spec 23 112 1744
spec 15187 337 15188
spec 15184 13 15189
subst 15145 15166 15147 15181 15190
subst 15145 15147 15086 15164 15191
+ 4249 8
+ 15143 18
= 15194 15182
refl 15193
law 15196
subst 15195 8 13 9410 15197
+ 1 18
= 15080 15199
refl 15077
law 15201
subst 15200 4188 4249 15106 15202
subst 15084 15193 15142 15198 15203
subst 15084 15142 15086 15192 15204
subst 15084 15086 15087 15141 15205
subst 15083 113 17 14804 15206
subst 15081 653 127 14794 15207
mp 15078 15079 15208
intro 15209
mp 15076 1744 15210
intro 15211
gen 15212
mp 116 1744 15213
intro 15214
dne 15215
mp 15071 1744 15216
intro 15217
gen 15218
mp 131 1744 15219
intro 15220
dne 15221
intro 15222
intro 15223
gen 15224
gen 15225
gen 15226
gen 15227
mp 145 15066 15228
intro 15229
= 4257 17
spec 2760 8 1744
+ 337 18
= 15233 1
= 15233 13
= 1 6661
subst 15236 4276 112 1744 6783
refl 112
law 15238
subst 10983 112 4276 15237 15239
+ 1 14737
+ 6661 5
= 1 15242
= 15242 1
+ 6955 5
= 15245 1
+ 5 8009
spec 32 127 9468
+ 17 653
= 15249 25
spec 4205 1 4206
refl 4258
law 15252
subst 15250 128 8009 15251 15253
+ 6955 1
+ 17 1281
= 15255 15256
spec 9111 127 9112
spec 15257 1 15258
subst 15246 4258 15247 15254 15259
subst 15246 15247 15241 15248 15260
= 15242 13
spec 4205 5 4206
refl 4277
law 15264
subst 15262 4276 14737 15263 15265
subst 15244 14746 15241 15261 15266
subst 15243 4277 15241 15267 15265
+ 127 13
+ 337 9163
= 15270 1
+ 5 6661
= 15272 8
refl 15134
law 15274
subst 15273 4276 14737 15263 15275
spec 4217 1 4218
spec 9609 5 15277
subst 15271 15134 15241 15276 15278
= 15233 1281
refl 4257
law 15281
subst 15280 8 13 9410 15282
subst 15234 15269 15241 15279 15283
subst 15234 15241 4277 15268 15284
subst 15235 4276 112 15240 15285
subst 15234 113 17 14804 15286
mp 15231 15232 15287
intro 15288
mp 2762 1744 15289
intro 15290
gen 15291
mp 116 1744 15292
intro 15293
dne 15294
mp 2758 1744 15295
intro 15296
gen 15297
mp 116 1744 15298
intro 15299
dne 15300
intro 15301
intro 15302
gen 15303
gen 15304
gen 15305
mp 126 15230 15306
intro 15307
= 1839 1
spec 106 0 1744
= 1841 1
subst 15311 5 1 1744 1845
mp 15309 15310 15312
intro 15313
intro 15314
gen 15315
gen 15316
mp 111 15308 15317
intro 15318
= 11765 193
spec 100 51 1744
= 1 6
subst 15322 193 372 11784 14534
subst 11769 372 193 15323 11767
mp 15320 15321 15324
intro 15325
gen 15326
mp 103 15319 15327
intro 15328
spec 95 1 1744
spec 3 1 1744
mp 3 15330 15331
intro 15332
gen 15333
mp 98 15329 15334
intro 15335
= 11770 1
spec 90 0 1744
mp 15337 15338 11774
intro 15339
gen 15340
mp 93 15336 15341
intro 15342
* 69 193
* 5 193
* 17 15345
= 15344 15346
imp 84 15347
all 15348
* 59 0
* 1 0
* 5 15351
= 15350 15352
ind 84
* 69 0
= 15355 1
* 5 0
= 14222 70
= 1 15357
mul0 1
law 15360
refl 15351
law 15362
subst 15359 15351 0 15361 15363
refl 15357
law 15365
subst 15358 0 15351 15364 15366
= 1 14222
mul0 5
law 15369
subst 15368 15357 0 15370 15366
subst 3209 15357 15352 15367 15371
mul0 59
law 15373
subst 15356 0 15352 15372 15374
mp 15353 15354 15375
* 531 6
= 15377 1
+ 82 69
* 531 5
+ 15380 531
= 15381 1
+ 83 69
+ 12442 531
= 15384 1
+ 59 5
* 17 15386
+ 69 17
* 112 15388
= 15389 444
* 17 6
= 1 15391
mulS 5 1
law 15393
refl 15345
law 15395
subst 15392 15345 15386 15394 15396
refl 15387
law 15398
subst 15390 15386 15345 15397 15399
= 1 15389
+ 69 1
* 112 15402
+ 12442 444
= 15403 15404
spec 10041 59 10042
spec 15405 5 15406
subst 15401 15387 15383 15407 15399
subst 15385 15387 15346 15400 15408
= 15381 11542
refl 15379
law 15411
subst 15410 82 83 1744 15412
subst 15382 15383 15346 15409 15413
mulS 69 1
law 15415
subst 15378 15379 15346 15414 15416
intro 15417
gen 15418
mp 15349 15376 15419
gen 15420
gen 15421
mp 87 15343 15422
intro 15423
+ 112 17
* 15425 5
= 15426 1
* 1 18
* 5 15425
= 15429 1
+ 5465 64
+ 9823 9847
= 15432 1
+ 70 64
+ 148 9847
= 15435 14174
spec 66 1 1744
spec 65 5 15437
refl 15434
law 15439
subst 15436 64 59 15438 15440
+ 1 9847
= 15432 15442
spec 65 17 15437
refl 15431
law 15445
subst 15443 5465 70 15444 15446
subst 15433 15434 77 15441 15447
* 5 113
+ 9823 59
= 15449 15450
spec 73 17 9258
spec 15451 5 15452
subst 15430 15431 77 15448 15453
* 15425 1
* 1 15425
= 15455 15456
spec 66 18 1744
spec 15457 1 15458
subst 15427 15428 77 15454 15459
gen 15460
gen 15461
gen 15462
mp 81 15424 15463
intro 15464
* 17 14558
* 17 193
+ 69 15467
= 15466 15468
imp 72 15469
all 15470
* 5 11770
+ 59 15357
= 15472 15473
ind 72
* 17 1839
= 15476 1
= 69 1
+ 59 0
+ 69 0
= 15480 15402
refl 15479
law 15482
subst 15481 0 15357 15371 15483
= 1 15480
add0 59
law 15486
subst 15485 15479 59 15487 15483
subst 15478 15479 15473 15484 15488
= 15476 70
refl 15472
law 15491
subst 15490 11770 1 11774 15492
subst 15477 59 15473 15489 15493
mp 15474 15475 15494
* 112 14572
= 15496 1
* 17 9
s 18
* 112 15499
= 15500 1
+ 68 17
* 112 18
+ 15503 112
= 15504 1
+ 71 17
+ 531 148
+ 15507 112
= 15508 1
+ 70 17
+ 69 15510
+ 148 112
+ 531 15512
+ 531 1
= 15513 15514
* 112 6
= 1 15516
mulS 17 1
law 15518
refl 15467
law 15520
subst 15517 15467 15510 15519 15521
refl 15511
law 15523
subst 15515 15510 15467 15522 15524
+ 15507 1
+ 531 14174
= 15526 15527
+ 3838 5
+ 15529 1
+ 3838 8
= 15530 15531
all 15532
spec 23 69 1744
spec 15533 70 15534
spec 15528 17 15535
subst 15509 15511 15468 15525 15536
= 15504 4224
refl 15502
law 15539
subst 15538 68 71 1744 15540
subst 15505 15506 15468 15537 15541
mulS 17 8
law 15543
subst 15501 15502 15468 15542 15544
= 15496 444
addS 5 1
law 15547
refl 15466
law 15549
subst 15546 14558 9 15548 15550
subst 15497 15498 15468 15545 15551
intro 15552
gen 15553
mp 15471 15495 15554
gen 15555
gen 15556
mp 75 15465 15557
intro 15558
= 15345 13302
imp 65 15560
all 15561
= 15351 48
ind 65
= 15357 1
* 0 5
= 1 15566
spec 49 1 1744
refl 48
law 15569
subst 15567 48 0 15568 15570
subst 15565 0 48 15571 15361
mp 15563 15564 15572
= 15391 1
= 15388 1
+ 64 5
* 6 17
= 1 15577
spec 62 1 1744
spec 61 5 15579
refl 13302
law 15581
subst 15578 13302 15576 15580 15582
= 15388 42
refl 15386
law 15585
subst 15584 59 64 1744 15586
subst 15575 15576 13302 15583 15587
subst 15574 15386 13302 15588 15394
intro 15589
gen 15590
mp 15562 15573 15591
gen 15592
mp 67 15559 15593
intro 15594
* 6 193
+ 15345 193
= 15596 15597
imp 61 15598
all 15599
+ 15351 0
= 13426 15601
ind 61
= 13430 1
+ 15357 0
= 1 15605
add0 15351
law 15607
refl 15601
law 15609
subst 15606 15601 15351 15608 15610
subst 3209 15351 15601 15611 15364
subst 15604 0 15601 15612 13434
mp 15602 15603 15613
* 168 6
= 15615 1
+ 11993 168
= 15617 1
+ 60 6
+ 69 5
+ 15620 168
= 15621 1
+ 60 5
s 15623
+ 15620 17
s 15625
= 15626 1
+ 15386 1
s 15628
+ 15388 5
s 15630
= 15631 1
+ 15386 193
+ 15388 6
= 15634 14560
refl 15633
law 15636
subst 15635 15386 15345 15397 15637
= 1 15634
addS 15386 1
law 15640
subst 15639 15633 15629 15641 15637
subst 15632 15633 15597 15638 15642
= 15626 193
+ 15620 1
+ 15402 5
= 15645 15646
+ 623 1
+ 15514 5
= 15648 15649
all 15650
spec 29 59 1744
spec 15651 1 15652
spec 15647 5 15653
refl 15624
law 15655
subst 15644 15623 15628 15654 15656
subst 15627 15629 15597 15643 15657
addS 60 5
law 15659
subst 15622 15624 15597 15658 15660
= 15617 14564
subst 15662 58 60 1744 13551
subst 15618 15619 15597 15661 15663
mulS 6 1
law 15665
subst 15616 13549 15597 15664 15666
intro 15667
gen 15668
mp 15600 15614 15669
gen 15670
mp 63 15595 15671
intro 15672
* 51 193
= 15674 193
imp 56 15675
all 15676
* 51 0
= 15678 0
ind 56
mul0 51
law 15681
mp 15679 15680 15682
* 51 6
= 15684 1
+ 55 51
+ 244 51
= 15687 1
+ 55 0
s 15689
+ 244 0
s 15691
= 15692 1
s 55
= 245 193
refl 15694
law 15696
subst 15695 55 1 1744 15697
= 15692 193
add0 55
law 15700
refl 15690
law 15702
subst 15699 15689 55 15701 15703
subst 15693 15694 193 15698 15704
addS 55 0
law 15706
subst 15688 15690 193 15705 15707
mulS 51 1
law 15709
subst 15685 15686 193 15708 15710
intro 15711
gen 15712
mp 15677 15683 15713
mp 57 15673 15714
intro 15715
= 9205 1
+ 15351 1
+ 15357 5
= 15719 1
= 15719 13
refl 15718
law 15722
subst 15721 15351 0 15361 15723
subst 15720 2 1 15331 15724
mulS 1 0
law 15726
subst 15717 15718 1 15725 15727
gen 15728
mp 54 15716 15729
intro 15730
* 0 193
= 15732 0
imp 49 15733
all 15734
* 0 0
= 15736 0
ind 49
mul0 0
law 15739
mp 15737 15738 15740
* 0 6
= 15742 1
+ 48 0
+ 15566 0
= 15745 1
add0 48
law 15747
subst 15746 48 0 1744 15748
mulS 0 1
law 15750
subst 15743 15744 0 15749 15751
intro 15752
gen 15753
mp 15735 15741 15754
mp 50 15731 15755
intro 15756
= 113 25
imp 15758 4743
= 128 8
= 127 5
imp 15760 15761
all 15762
spec 40 17 1744
spec 15763 5 15764
spec 15759 1 15765
= 135 1
= 14620 1
spec 14 5 11766
subst 15768 13 8 15769 1744
subst 15767 42 8 15770 14656
mp 36 15766 15771
intro 15772
gen 15773
gen 15774
gen 15775
mp 47 15757 15776
intro 15777
+ 17 193
= 15779 14558
imp 15780 37
imp 38 15781
all 15782
= 1839 11770
imp 15784 104
ind 38
subst 15311 11770 1 11774 1744
subst 4576 1839 1 15787 14577
intro 15788
mp 15785 15786 15789
= 14615 9
inj 25 8
law 15792
+ 112 6
= 15794 1
subst 15795 14558 9 15548 1744
= 1 15794
addS 17 1
law 15798
refl 15779
law 15800
subst 15797 15779 14615 15799 15801
subst 14618 15779 9 15796 15802
mp 15791 15793 15803
mp 36 1744 15804
intro 15805
intro 15806
gen 15807
mp 15783 15790 15808
gen 15809
gen 15810
mp 41 15778 15811
intro 15812
+ 112 18
= 15814 1
+ 15425 5
= 15816 1
+ 9163 1
+ 17 112
+ 15819 1
= 15820 9892
spec 9111 17 9112
spec 15821 1 15822
= 15816 13
spec 4225 5 4226
refl 19
law 15826
subst 15824 18 9163 15825 15827
subst 15817 15818 31 15823 15828
= 1 15816
+ 15425 1
= 15831 9891
spec 4279 5 4280
spec 15832 1 15833
subst 15830 19 20 15834 15827
subst 15815 19 31 15829 15835
gen 15836
gen 15837
gen 15838
mp 35 15813 15839
intro 15840
+ 17 13
+ 135 17
= 1 15843
spec 4279 1 4280
spec 9110 5 15845
refl 26
law 15847
subst 15844 26 15842 15846 15848
= 15814 113
refl 20
law 15851
subst 15850 8 13 9410 15852
subst 15815 15842 26 15849 15853
subst 15817 20 26 15854 15834
gen 15855
gen 15856
gen 15857
mp 30 15841 15858
intro 15859
+ 18 193
+ 17 14558
= 15861 15862
imp 21 15863
all 15864
+ 8 0
+ 5 11770
= 15866 15867
ind 21
+ 18 0
= 15870 1
= 18 25
= 1 1839
refl 11770
law 15874
subst 15873 11770 1 11774 15875
refl 8
law 15877
subst 15872 1 11770 15876 15878
add0 8
law 15880
subst 15871 8 15867 15879 15881
mp 15868 15869 15882
+ 15425 6
= 15884 1
s 19
s 15816
= 15887 1
s 20
s 15814
= 15890 1
+ 17 9
+ 112 15499
= 15893 113
= 1 14572
subst 15895 14558 9 15548 14588
refl 15892
law 15897
subst 15894 9 14558 15896 15898
= 1 15893
addS 17 8
law 15901
subst 15900 15892 15889 15902 15898
subst 15891 15892 15862 15899 15903
= 15887 193
refl 15886
law 15906
subst 15905 19 20 1744 15907
subst 15888 15889 15862 15904 15908
addS 18 1
law 15910
subst 15885 15886 15862 15909 15911
intro 15912
gen 15913
mp 15865 15883 15914
gen 15915
gen 15916
mp 24 15860 15917
intro 15918
= 14558 11732
imp 14 15920
all 15921
= 11770 2
ind 14
+ 0 5
= 1 15925
refl 2
law 15927
subst 15926 2 1 15331 15928
subst 15309 1 2 15929 11774
mp 15923 15924 15930
= 15499 1
s 13
= 1 11735
spec 11 1 1744
spec 10 5 15935
subst 15934 11732 15933 15936 11786
= 15499 193
refl 9
law 15939
subst 15938 8 13 1744 15940
subst 15932 15933 11732 15937 15941
subst 14573 9 11732 15942 15548
intro 15943
gen 15944
mp 15922 15931 15945
gen 15946
mp 16 15919 15947
intro 15948
+ 6 193
s 14558
= 15950 15951
imp 10 15952
all 15953
+ 193 0
= 15955 11771
ind 10
+ 6 0
= 15958 1
subst 14511 1 11770 15876 14534
add0 193
law 15961
subst 15959 193 11771 15960 15962
mp 15956 15957 15963
+ 168 6
= 15965 1
s 7
s 11738
= 15968 1
s 9
s 15499
= 15971 193
refl 15970
law 15973
subst 15972 9 14558 15896 15974
= 15968 193
refl 15967
law 15977
subst 15976 7 9 1744 15978
subst 15969 15970 15951 15975 15979
addS 6 1
law 15981
subst 15966 15967 15951 15980 15982
intro 15983
gen 15984
mp 15954 15964 15985
gen 15986
mp 12 15949 15987
intro 15988
+ 0 193
= 15990 193
imp 3 15991
all 15992
+ 0 0
= 15994 0
ind 3
add0 0
law 15997
mp 15995 15996 15998
+ 0 6
= 16000 1
s 2
s 15925
= 16003 193
refl 16002
law 16005
subst 16004 2 1 1744 16006
addS 0 1
law 16008
subst 16001 16002 193 16007 16009
intro 16010
gen 16011
mp 15993 15999 16012
mp 4 15989 16013"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)))))))))))) :=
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
