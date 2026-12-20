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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 6 3
s 1
+ 8 5
v n5
= 9 10
imp 11 3
all 12
imp 13 3
v n3
+ 8 15
v n4
= 16 17
imp 14 18
+ 10 5
= 20 8
imp 21 3
all 22
imp 23 3
= 15 1
imp 24 25
imp 26 3
imp 19 27
imp 28 3
s 8
+ 30 5
* 8 0
s 32
= 31 33
imp 34 3
all 35
imp 36 3
v n2
* 5 33
+ 39 8
= 38 40
imp 41 3
all 42
imp 43 3
imp 44 3
imp 37 45
imp 46 3
s 38
+ 48 5
v n8
= 49 50
imp 51 3
all 52
imp 53 3
s 0
+ 55 5
* 48 15
s 57
= 56 58
imp 59 3
all 60
imp 61 3
* 5 58
+ 63 0
= 17 64
imp 65 3
all 66
imp 67 3
imp 68 3
imp 62 69
imp 70 3
v n10
* 0 72
s 73
+ 74 5
s 48
* 76 15
s 77
= 75 78
imp 79 3
all 80
imp 81 3
* 5 78
+ 83 73
= 17 84
imp 85 3
all 86
imp 87 3
imp 88 3
imp 82 89
imp 90 3
imp 71 91
imp 54 92
all 93
all 94
s 10
+ 96 5
v n6
s 98
* 99 0
s 100
= 97 101
imp 102 3
all 103
imp 104 3
* 5 101
+ 106 10
= 38 107
imp 108 3
all 109
imp 110 3
imp 111 3
imp 105 112
imp 113 3
imp 114 3
imp 95 115
imp 116 3
imp 117 3
imp 47 118
imp 119 3
imp 120 3
all 121
imp 122 3
imp 123 3
all 124
imp 125 3
v n9
= 49 127
imp 128 3
all 129
imp 130 3
imp 131 92
all 132
all 133
s 17
+ 135 5
v n7
s 137
* 138 0
s 139
= 136 140
imp 141 3
all 142
imp 143 3
* 5 140
+ 145 17
= 38 146
imp 147 3
all 148
imp 149 3
imp 150 3
imp 144 151
imp 152 3
imp 153 3
imp 134 154
imp 155 3
imp 156 3
imp 47 157
imp 158 3
imp 159 3
all 160
imp 161 3
imp 162 3
all 163
imp 164 3
= 10 1
imp 166 6
= 9 98
imp 168 3
all 169
imp 170 3
= 56 137
imp 172 3
all 173
imp 174 3
* 98 0
+ 176 5
= 177 38
imp 178 3
imp 175 179
imp 180 3
imp 181 3
all 182
imp 183 3
imp 171 184
imp 185 3
imp 167 186
imp 187 3
= 38 5
imp 188 189
imp 165 190
imp 126 191
imp 29 192
all 193
all 194
all 195
all 196
imp 7 197
imp 4 198
all 199
all 200"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 0
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 7 127
imp 295 89
all 296
imp 297 89
* 112 17
+ 299 1
= 300 127
imp 301 89
imp 298 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
imp 288 191
+ 148 1
= 313 127
imp 314 89
imp 298 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 294 320
imp 321 89
imp 312 322
imp 323 89
imp 324 104
imp 311 325
all 326
all 327
all 328
all 329
= 7 112
imp 331 89
all 332
imp 333 89
+ 69 1
= 335 112
imp 336 89
imp 334 337
imp 338 89
imp 339 311
all 340
all 341
all 342
all 343
= 169 253
imp 345 89
all 346
imp 347 89
* 253 1
+ 349 17
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 253
imp 358 89
all 359
imp 360 89
+ 349 5
= 362 127
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 104
imp 357 370
all 371
all 372
all 373
all 374
* 168 112
s 376
= 7 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 5
= 127 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
* 377 1
+ 391 5
= 392 127
imp 393 89
all 394
imp 395 89
imp 396 89
imp 381 397
imp 398 89
imp 390 399
all 400
all 401
all 402
all 403
* 253 127
s 405
= 169 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 17
= 232 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
= 7 406
imp 420 89
all 421
imp 422 89
+ 411 5
= 232 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 104
imp 419 432
all 433
all 434
all 435
all 436
all 437
s 51
+ 439 1
* 51 5
s 441
= 440 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 51
= 17 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
= 169 0
imp 456 89
all 457
imp 458 89
v n6
* 5 460
s 461
+ 462 1
s 168
* 464 112
s 465
= 463 466
imp 467 89
all 468
imp 469 89
* 1 466
+ 471 461
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
imp 390 479
imp 459 480
all 481
all 482
= 254 442
imp 484 89
all 485
imp 486 89
+ 447 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 89
imp 483 496
imp 497 89
imp 498 89
imp 455 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
= 1 51
imp 507 508
all 509
all 510
= 216 6
imp 512 89
all 513
imp 514 89
all 515
= 362 17
imp 517 89
all 518
imp 519 89
imp 520 89
imp 361 521
imp 522 89
imp 523 89
all 524
imp 525 89
all 526
all 527
imp 399 390
all 529
all 530
all 531
all 532
imp 390 89
all 534
imp 535 89
all 536
all 537
all 538
s 460
= 169 540
imp 541 89
all 542
imp 543 89
v n7
* 5 545
s 546
+ 547 1
= 548 466
imp 549 89
all 550
imp 551 89
+ 471 546
= 127 553
imp 554 89
all 555
imp 556 89
imp 557 89
imp 552 558
imp 559 89
imp 390 560
imp 544 561
all 562
all 563
s 230
* 565 5
s 566
= 254 567
imp 568 89
all 569
imp 570 89
* 1 567
+ 572 112
= 17 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
imp 580 89
imp 564 581
imp 582 89
imp 583 89
imp 455 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 589 89
all 590
imp 591 89
= 169 545
imp 593 89
all 594
imp 595 89
v n8
* 5 597
s 598
+ 599 1
= 600 466
imp 601 89
all 602
imp 603 89
+ 471 598
= 127 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
imp 390 612
imp 596 613
all 614
all 615
* 233 5
s 617
= 254 618
imp 619 89
all 620
imp 621 89
* 1 618
+ 623 112
= 17 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 622 629
imp 630 89
imp 631 89
imp 616 632
imp 633 89
imp 634 89
imp 455 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 640 89
all 641
imp 642 89
* 1 112
= 5 644
imp 645 89
imp 643 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 592 651
all 652
all 653
all 654
= 231 618
imp 656 89
all 657
imp 658 89
+ 623 127
= 17 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 659 665
imp 666 89
imp 667 89
imp 616 668
imp 669 89
imp 670 89
imp 455 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 643 104
imp 679 680
all 681
all 682
all 683
all 684
= 216 17
imp 686 89
all 687
imp 688 89
= 216 69
imp 690 89
all 691
imp 692 89
imp 220 693
imp 689 694
all 695
all 696
* 112 1
= 698 17
imp 699 89
all 700
imp 701 89
= 698 69
imp 703 89
all 704
imp 705 89
imp 702 706
all 707
all 708
all 709
imp 173 108
all 711
all 712
= 25 69
imp 714 89
all 715
imp 716 89
imp 220 717
all 718
all 719
= 8 112
imp 721 89
all 722
imp 723 89
= 59 17
imp 725 89
all 726
imp 727 89
imp 724 728
imp 220 729
all 730
imp 121 89
imp 731 732
imp 733 89
imp 734 89
imp 220 735
imp 736 89
imp 737 89
all 738
imp 739 89
all 740
all 741
* 5 5
* 5 743
s 744
= 58 745
imp 746 89
all 747
imp 748 89
imp 220 749
all 750
* 299 59
* 148 70
= 752 753
all 754
all 755
all 756
all 757
= 216 127
imp 759 89
all 760
imp 761 89
= 8 127
imp 763 89
all 764
imp 765 89
= 59 232
imp 767 89
all 768
imp 769 89
imp 766 770
imp 220 771
all 772
= 25 112
imp 774 89
all 775
imp 776 89
* 168 232
s 778
* 779 5
* 253 232
s 781
* 782 1
s 783
= 780 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 226 791
imp 777 792
imp 773 793
imp 762 794
all 795
all 796
all 797
all 798
s 70
* 5 800
+ 801 1
* 17 802
s 803
s 69
* 805 800
= 804 806
all 807
all 808
all 809
= 59 112
imp 811 89
all 812
imp 813 89
imp 204 814
imp 220 815
all 816
* 6 127
s 818
* 819 1
* 406 17
s 821
= 820 822
imp 823 89
all 824
imp 825 89
imp 334 826
all 827
imp 828 89
all 829
imp 830 89
imp 817 831
imp 689 832
all 833
all 834
s 349
+ 299 5
* 836 837
+ 17 838
* 1 837
+ 840 17
* 841 253
+ 842 5
= 839 843
all 844
all 845
all 846
all 847
* 406 1
= 849 5
imp 850 89
all 851
imp 852 89
+ 232 5
= 854 412
imp 855 89
all 856
imp 857 89
imp 858 89
imp 410 859
imp 860 89
imp 853 861
imp 419 862
all 863
all 864
all 865
all 866
all 867
= 59 127
imp 869 89
all 870
imp 871 89
imp 724 872
imp 220 873
all 874
= 5 412
imp 876 89
all 877
imp 878 89
imp 879 89
imp 410 880
imp 881 89
= 169 232
imp 883 89
all 884
imp 885 89
* 168 460
s 887
= 7 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 5
= 545 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 112 894
imp 902 89
all 903
imp 904 89
imp 905 89
imp 892 906
imp 907 89
imp 901 908
imp 886 909
all 910
all 911
imp 912 89
imp 882 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 724 918
imp 875 919
imp 294 920
all 921
all 922
all 923
all 924
imp 390 766
all 926
all 927
all 928
all 929
= 128 5
imp 931 89
all 932
imp 933 89
* 168 127
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 112 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 901 949
imp 886 950
all 951
all 952
imp 953 89
all 954
imp 955 89
imp 934 956
imp 731 957
imp 220 958
all 959
all 960
all 961
all 962
s 238
= 254 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 112
= 17 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
= 169 460
imp 978 89
all 979
imp 980 89
* 168 545
s 982
= 7 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 5
= 597 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 996 390
imp 981 997
all 998
all 999
imp 1000 89
imp 977 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
all 1009
all 1010
all 1011
all 1012
* 168 597
s 1014
= 7 1015
imp 1016 89
all 1017
imp 1018 89
v n9
* 1 1015
+ 1021 5
= 1020 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1019 1027
imp 1028 89
imp 1029 901
imp 886 1030
all 1031
all 1032
= 169 112
imp 1034 89
all 1035
imp 1036 89
= 232 942
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 940 1042
imp 1043 89
imp 1044 901
imp 1037 1045
imp 1033 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
imp 981 561
all 1055
all 1056
imp 977 89
imp 1057 1058
imp 1059 89
imp 1060 89
imp 455 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
* 112 232
s 1070
+ 1071 1
= 1072 567
imp 1073 89
all 1074
imp 1075 89
+ 572 1070
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 1084 89
imp 564 1085
imp 1086 89
imp 1087 89
imp 455 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1069 1096
all 1097
all 1098
all 1099
s 545
= 169 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 613
all 1106
all 1107
s 233
* 1109 5
s 1110
= 254 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 112
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 89
imp 1108 1125
imp 1126 89
imp 1127 89
imp 455 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
* 5 112
= 1 1137
imp 1136 1138
imp 679 1139
all 1140
all 1141
all 1142
all 1143
= 232 0
imp 1145 191
= 216 460
imp 1147 89
all 1148
imp 1149 89
= 7 545
imp 1151 89
all 1152
imp 1153 89
* 460 5
+ 1155 1
= 1156 17
imp 1157 89
imp 1154 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1150 1163
imp 1164 89
imp 1146 1165
imp 1166 89
imp 1145 288
* 460 112
+ 1169 1
= 1170 17
imp 1171 89
imp 1154 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1150 1177
imp 1178 89
imp 1168 1179
imp 1180 89
= 460 0
= 112 0
imp 1182 1183
= 216 545
imp 1185 89
all 1186
imp 1187 89
= 7 597
imp 1189 89
all 1190
imp 1191 89
* 545 127
+ 1193 1
= 1194 112
imp 1195 89
imp 1192 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1188 1201
imp 1202 89
imp 1184 1203
imp 1204 89
imp 1182 191
* 545 5
+ 1207 1
= 1208 112
imp 1209 89
imp 1192 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1188 1215
imp 1216 89
imp 1206 1217
imp 1218 89
= 112 1
imp 1219 1220
imp 1205 1221
= 545 0
imp 1223 289
= 216 597
imp 1225 89
all 1226
imp 1227 89
= 7 1020
imp 1229 89
all 1230
imp 1231 89
* 597 17
+ 1233 1
= 1234 127
imp 1235 89
imp 1232 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1228 1241
imp 1242 89
imp 1224 1243
imp 1244 89
imp 1223 191
* 597 5
+ 1247 1
= 1248 127
imp 1249 89
imp 1232 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1228 1255
imp 1256 89
imp 1246 1257
imp 1258 89
imp 1259 104
imp 1245 1260
all 1261
= 300 232
imp 1263 89
imp 298 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 294 1269
imp 1270 89
imp 290 1271
imp 1272 89
= 313 232
imp 1274 89
imp 298 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 294 1280
imp 1281 89
imp 312 1282
imp 1283 89
imp 1284 104
imp 1273 1285
all 1286
all 1287
hyp
spec 329 5 1289
spec 1288 232 1290
spec 1262 17 1291
spec 1222 1 1292
* 232 17
+ 1294 0
= 1295 5
imp 1296 89
imp 1150 1297
imp 1298 89
imp 1174 1205
imp 1212 1245
all 1301
= 335 127
imp 1303 89
imp 334 1304
imp 1305 89
imp 1306 1273
all 1307
all 1308
spec 343 5 1289
spec 1309 232 1310
spec 1302 17 1311
spec 1300 0 1312
= 0 232
imp 1314 89
= 2 460
imp 1316 89
all 1317
imp 1318 89
= 0 1
imp 1320 89
imp 1321 220
imp 97 1322
spec 210 0 1289
spec 1323 232 1324
spec 97 232 1289
mp 1319 1325 1326
refl 0
law 1328
subst 191 0 232 1289 1329
mp 1145 1289 1330
intro 1331
mp 1315 1327 1332
mp 1150 1289 1333
+ 1169 0
= 1335 1
* 17 232
= 1 17
s 597
= 169 1339
imp 1340 89
all 1341
imp 1342 89
v n10
* 5 1344
s 1345
+ 1346 1
= 1347 466
imp 1348 89
all 1349
imp 1350 89
+ 471 1345
= 127 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 390 1359
imp 1343 1360
all 1361
all 1362
s 540
* 1364 5
s 1365
= 231 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 127
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 89
imp 1363 1380
imp 1381 89
imp 1382 89
imp 455 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
= 169 597
imp 1392 89
all 1393
imp 1394 89
imp 1395 1360
all 1396
all 1397
+ 233 1
* 540 5
s 1400
= 1399 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 232
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 455 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 169 1020
imp 1427 89
all 1428
imp 1429 89
v n11
* 5 1431
s 1432
+ 1433 1
= 1434 466
imp 1435 89
all 1436
imp 1437 89
+ 471 1432
= 127 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1438 1444
imp 1445 89
imp 390 1446
imp 1430 1447
all 1448
all 1449
+ 540 1
* 1101 5
s 1452
= 1451 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 460
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1466 89
imp 1450 1467
imp 1468 89
imp 1469 89
imp 455 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
s 1020
= 169 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 1447
all 1484
all 1485
s 1101
* 1487 5
s 1488
= 254 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 112
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
imp 1502 89
imp 1486 1503
imp 1504 89
imp 1505 89
imp 455 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
* 112 460
= 1 1515
imp 1514 1516
imp 1478 1517
= 169 1344
imp 1519 89
all 1520
imp 1521 89
v n12
* 5 1523
s 1524
+ 1525 1
= 1526 466
imp 1527 89
all 1528
imp 1529 89
+ 471 1524
= 127 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1530 1536
imp 1537 89
imp 390 1538
imp 1522 1539
all 1540
all 1541
* 1339 5
s 1543
= 231 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 127
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1542 1558
imp 1559 89
imp 1560 89
imp 455 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
s 1344
= 169 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 1539
all 1575
all 1576
s 1339
* 1578 5
s 1579
= 254 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 112
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 89
imp 1577 1594
imp 1595 89
imp 1596 89
imp 455 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1 546
imp 1605 1606
imp 1569 1607
all 1608
v n13
* 5 1610
s 1611
+ 1612 1
= 1613 466
imp 1614 89
all 1615
imp 1616 89
+ 471 1611
= 127 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 390 1625
imp 596 1626
all 1627
all 1628
imp 1629 668
imp 1630 89
imp 1631 89
imp 455 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1105 1626
all 1641
all 1642
imp 1643 1125
imp 1644 89
imp 1645 89
imp 455 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
= 1 598
imp 1654 1655
imp 1640 1656
all 1657
all 1658
spec 1143 232 1289
spec 1659 112 1660
spec 1609 17 1661
spec 1518 5 1662
mp 1426 1663 1289
imp 886 1447
all 1665
all 1666
* 253 5
s 1668
= 1399 1669
imp 1670 89
all 1671
imp 1672 89
* 1 1669
+ 1674 232
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1673 1680
imp 1681 89
imp 1682 89
imp 1667 1683
imp 1684 89
imp 1685 89
imp 455 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
= 1 230
= 230 1
+ 51 112
= 216 232
imp 1698 89
all 1699
imp 1700 89
= 1697 127
imp 1701 1702
+ 232 1
= 1704 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 1183
imp 1709 89
imp 1703 1710
mp 1703 1289 1289
intro 1712
intro 1713
mp 1711 1289 1714
intro 1715
dne 1716
= 0 127
imp 1718 89
= 2 232
imp 1720 89
all 1721
imp 1722 89
spec 1323 127 1324
spec 97 127 1289
mp 1723 1724 1725
= 127 0
subst 191 0 127 1289 1329
mp 1727 1289 1728
intro 1729
mp 1719 1726 1730
mp 1701 1717 1731
+ 112 51
+ 1 127
= 128 1734
spec 15 112 1289
spec 1735 51 1736
+ 127 51
= 1 1738
= 1738 1
+ 112 0
s 1741
+ 127 0
s 1743
= 1744 193
add0 112
law 1746
refl 1742
law 1748
subst 1745 1741 112 1747 1749
addS 112 0
law 1751
subst 1740 1742 253 1750 1752
refl 1733
law 1754
subst 1739 1733 253 1753 1755
subst 1696 1733 1697 1737 1756
subst 1696 1697 127 1732 1757
refl 253
law 1759
subst 1695 253 127 1758 1760
subst 1694 127 253 1761 1289
mp 1391 1664 1762
refl 5
law 1764
subst 1338 5 1337 1763 1765
+ 1337 0
add0 1337
law 1768
+ 1 0
= 1335 1770
* 460 1
* 1 460
= 1772 1773
spec 66 232 1289
spec 1774 17 1775
refl 1295
law 1777
subst 1771 1294 1337 1776 1778
subst 1336 1767 1337 1769 1779
subst 1336 1337 5 1766 1780
mp 1296 1334 1781
intro 1782
mp 1299 1313 1783
mp 1181 1293 1784
mp 1167 1785 1289
intro 1786
intro 1787
intro 1788
intro 1789
gen 1790
gen 1791
gen 1792
gen 1793
intro 1794
intro 1795
gen 1796
gen 1797
intro 1798
* 127 460
s 1800
+ 1801 1
= 1802 1111
imp 1803 89
all 1804
imp 1805 89
+ 1116 1800
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 89
imp 1108 1815
imp 1816 89
imp 1817 89
imp 455 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
* 5 1020
s 1827
+ 1828 1
= 1829 466
imp 1830 89
all 1831
imp 1832 89
+ 471 1827
= 127 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 390 1841
imp 1343 1842
all 1843
all 1844
imp 1845 1380
imp 1846 89
imp 1847 89
imp 455 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
= 254 1366
imp 1857 89
all 1858
imp 1859 89
+ 1371 112
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1845 1869
imp 1870 89
imp 1871 89
imp 455 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 104
imp 1856 1881
imp 1483 1360
all 1883
all 1884
= 231 1489
imp 1886 89
all 1887
imp 1888 89
+ 1494 127
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
imp 1897 89
imp 1885 1898
imp 1899 89
imp 1900 89
imp 455 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1885 1503
imp 1910 89
imp 1911 89
imp 455 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 104
imp 1909 1921
all 1922
imp 596 1447
all 1924
all 1925
imp 1926 668
imp 1927 89
imp 1928 89
imp 455 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1926 632
imp 1938 89
imp 1939 89
imp 455 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 104
imp 1937 1949
all 1950
all 1951
spec 684 112 1289
spec 1952 168 1953
spec 1923 1 1954
spec 1882 1137 1955
mp 1136 1956 1289
imp 1395 1842
all 1958
all 1959
= 254 1401
imp 1961 89
all 1962
imp 1963 89
+ 1406 112
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 89
imp 1960 1973
imp 1974 89
imp 1975 89
imp 455 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
* 112 545
s 1985
+ 1986 1
= 1987 1366
imp 1988 89
all 1989
imp 1990 89
+ 1371 1985
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1845 2000
imp 2001 89
imp 2002 89
imp 455 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 1984 2011
imp 981 1360
all 2013
all 2014
imp 2015 1058
imp 2016 89
imp 2017 89
imp 455 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 544 1360
all 2027
all 2028
* 112 597
s 2030
+ 2031 1
= 2032 567
imp 2033 89
all 2034
imp 2035 89
+ 572 2030
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 2044 89
imp 2029 2045
imp 2046 89
imp 2047 89
imp 455 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2026 2056
all 2057
spec 1099 112 1289
spec 2058 17 2059
spec 2012 5 2060
mp 679 2061 1289
mp 1826 1957 2062
intro 2063
intro 2064
gen 2065
gen 2066
gen 2067
gen 2068
mp 1144 1799 2069
intro 2070
* 232 545
s 2072
+ 2073 1
= 2074 1366
imp 2075 89
all 2076
imp 2077 89
+ 1371 2072
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2078 2084
imp 2085 89
imp 2086 89
imp 1845 2087
imp 2088 89
imp 2089 89
imp 455 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
= 7 779
imp 2099 89
all 2100
imp 2101 89
* 1 779
+ 2103 5
= 460 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 390
imp 1343 2112
all 2113
all 2114
imp 2115 89
imp 2086 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 901 390
imp 1483 2124
all 2125
all 2126
imp 2127 89
imp 1502 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
* 17 127
= 1020 989
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 987 2142
imp 2143 89
imp 2144 390
imp 981 2145
all 2146
all 2147
imp 2148 89
imp 977 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
all 2157
all 2158
spec 1012 5 1289
spec 2159 1 2160
spec 1010 253 2161
spec 2136 2137 2162
* 460 597
s 2164
+ 2165 1
= 2166 1489
imp 2167 89
all 2168
imp 2169 89
+ 1494 2164
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 89
imp 1885 2179
imp 2180 89
imp 2181 89
imp 455 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 1574 1447
all 2191
all 2192
* 545 1020
s 2194
+ 2195 1
= 2196 1580
imp 2197 89
all 2198
imp 2199 89
+ 1585 2194
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 2193 2209
imp 2210 89
imp 2211 89
imp 455 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 112 448
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 446 2225
imp 2226 89
= 232 383
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 381 2232
imp 2233 89
= 232 1352
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 1351 2239
imp 2240 89
imp 2234 2241
imp 1483 2242
all 2243
all 2244
= 112 2171
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2170 2250
imp 2251 89
imp 2252 89
imp 2245 2253
imp 2254 89
imp 2255 89
imp 2227 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
spec 2218 5 1289
spec 2259 1 1289
* 51 112
s 2264
= 440 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 51
= 127 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
= 216 540
imp 2279 89
all 2280
imp 2281 89
= 216 1101
imp 2283 89
all 2284
imp 2285 89
* 51 127
s 2287
= 7 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 5
= 232 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
* 51 17
s 2302
= 7 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 5
= 112 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2301 2316
imp 2286 2317
spec 2114 0 1289
spec 2318 51 2319
spec 515 232 1289
mp 2282 2320 2321
mp 2278 2322 1289
mp 455 1289 2323
= 5 545
imp 2325 89
* 464 232
s 2327
= 1829 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 1827
= 460 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
+ 464 1
= 2342 1339
imp 2343 89
all 2344
imp 2345 89
s 253
+ 2347 1
= 2348 1479
imp 2349 89
all 2350
imp 2351 89
* 2347 460
s 2353
= 7 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 5
= 545 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
* 2347 127
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 232 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2367 2382
imp 2352 2383
* 1 597
imp 996 2111
imp 1574 2386
all 2387
spec 2388 6 1289
spec 2384 2385 2389
= 254 5
imp 2391 89
all 2392
imp 2393 89
= 2348 6
imp 2395 89
all 2396
imp 2397 89
imp 2394 2398
spec 175 6 1289
spec 2399 545 2400
mp 1395 2401 1289
mp 2346 2390 2402
= 254 1020
imp 2404 89
all 2405
imp 2406 89
* 253 460
s 2408
= 7 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 5
= 545 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
= 1347 2354
imp 2423 89
all 2424
imp 2425 89
+ 2359 1345
= 545 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2426 2432
imp 2433 89
imp 2422 2434
imp 2407 2435
* 464 545
s 2437
= 1434 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 1432
= 597 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 996 2451
imp 1522 2452
all 2453
spec 2454 5 1289
spec 2436 1 2455
mp 1395 2456 1289
all 2388
s 1431
= 169 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 1030
all 2464
all 2465
= 254 1479
imp 2467 89
all 2468
imp 2469 89
imp 431 2422
imp 2470 2471
imp 2466 2472
s 1523
= 169 2474
imp 2475 89
all 2476
imp 2477 89
* 168 1020
s 2479
= 7 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 5
= 1344 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
imp 2493 996
imp 2478 2494
all 2495
all 2496
imp 2111 996
imp 1574 2498
imp 2497 2499
all 2500
* 168 1344
s 2502
= 7 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 5
= 1431 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 1029
imp 886 2517
all 2518
all 2519
imp 901 1029
imp 1037 2521
imp 2520 2522
all 2523
all 2524
* 168 1431
s 2526
= 7 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 5
= 1523 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
= 1344 894
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 892 2545
imp 2546 89
imp 2540 2547
imp 886 2548
all 2549
all 2550
= 597 942
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 940 2556
imp 2557 89
imp 2558 2493
imp 1037 2559
imp 2551 2560
all 2561
all 2562
all 2563
* 168 1523
s 2565
= 7 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 5
= 1610 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 901
imp 886 2580
all 2581
all 2582
imp 1044 2516
imp 1037 2584
imp 2583 2585
all 2586
all 2587
all 2588
all 2589
v n14
= 2591 1022
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 1019 2596
imp 2597 89
imp 2598 901
imp 886 2599
all 2600
all 2601
= 1523 894
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 892 2607
imp 2608 89
imp 1044 2609
imp 1037 2610
imp 2602 2611
all 2612
all 2613
all 2614
all 2615
all 2616
spec 1053 232 1289
spec 2617 127 2618
spec 2590 112 2619
spec 2564 17 2620
spec 2525 1101 2621
spec 2501 5 2622
spec 2473 1 2623
mp 2458 2624 1289
mp 1343 2625 1289
mp 390 2626 1289
mp 2111 2457 2627
mp 2341 2403 2628
intro 2629
= 25 597
imp 2631 89
all 2632
imp 2633 89
imp 277 2394
imp 121 2635
spec 210 5 1289
spec 2636 545 2637
= 254 6
imp 2639 89
all 2640
imp 2641 89
imp 2642 121
spec 712 5 1289
spec 2643 545 2644
mp 1343 2645 1289
mp 2634 2638 2646
mp 2326 2647 1289
mp 1395 2630 2648
mp 1841 1289 2649
intro 2650
* 17 1344
s 2652
+ 2653 1
s 6
* 2655 127
s 2656
= 2654 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 2652
= 232 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
subst 1338 5 545 1289 1765
s 1479
* 2672 127
s 2673
= 1347 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 1345
= 232 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
* 1339 112
s 2688
= 7 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 5
= 127 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
+ 1101 1
= 2703 2689
imp 2704 89
all 2705
imp 2706 89
+ 2694 545
= 127 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2707 2713
imp 2714 89
+ 1339 1
* 1479 127
s 2717
= 2716 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 597
= 232 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
= 7 2718
imp 2732 89
all 2733
imp 2734 89
+ 2723 5
= 232 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
= 545 1
imp 2743 2744
imp 2731 2745
* 1570 232
s 2747
= 169 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 17
= 460 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 7 2748
imp 2762 89
all 2763
imp 2764 89
+ 2753 5
= 460 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 104
imp 2761 2774
all 2775
= 169 2409
imp 2777 89
all 2778
imp 2779 89
+ 2414 17
= 545 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2422 104
imp 2788 2789
all 2790
all 2791
= 597 412
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 410 2797
imp 2798 89
= 597 424
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 423 2804
imp 2805 89
imp 2806 104
imp 2799 2807
all 2808
all 2809
all 2810
spec 437 112 1289
spec 2811 17 2812
spec 2792 545 2813
spec 2776 460 2814
spec 2746 1 2815
* 1339 232
s 2817
= 2703 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 545
= 460 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
= 2716 1339
imp 2832 89
all 2833
imp 2834 89
+ 1479 1
= 2836 1479
imp 2837 89
all 2838
imp 2839 89
* 1479 460
s 2841
= 7 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 5
= 545 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 2743
imp 2840 2856
spec 2388 545 1289
spec 2857 460 2858
spec 92 1101 1289
mp 2835 2859 2860
mp 2831 2861 1289
mp 2715 2816 2862
= 169 819
imp 2864 89
all 2865
imp 2866 89
* 1 819
+ 2868 17
= 232 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
subst 2876 5 545 1289 1289
mp 2702 2863 2877
subst 2687 460 1 2878 1289
subst 2670 545 5 2671 2879
mp 1841 1289 2880
intro 2881
mp 2326 2651 2882
intro 2883
dne 2884
intro 2885
intro 2886
gen 2887
gen 2888
mp 1845 1289 2889
mp 2086 2890 1289
intro 2891
mp 2089 2324 2892
intro 2893
mp 2092 2263 2894
intro 2895
mp 2261 2262 2896
intro 2897
intro 2898
mp 2115 1289 1289
intro 2900
intro 2901
mp 2117 1289 2902
intro 2903
dne 2904
mp 2115 2899 2905
intro 2906
mp 2086 1289 1289
intro 2908
intro 2909
mp 2117 1289 2910
intro 2911
dne 2912
mp 2086 2907 2913
intro 2914
mp 2118 2915 1289
mp 2220 1289 2916
intro 2917
gen 2918
mp 2120 1289 2919
intro 2920
dne 2921
mp 2190 1289 2922
intro 2923
gen 2924
mp 2123 2163 2925
intro 2926
dne 2927
intro 2928
mp 977 1289 1289
intro 2930
intro 2931
mp 1059 1289 2932
intro 2933
dne 2934
mp 977 2929 2935
intro 2936
mp 1057 1289 1289
intro 2938
intro 2939
mp 1059 1289 2940
intro 2941
dne 2942
mp 1057 2937 2943
intro 2944
mp 1060 1289 1289
intro 2946
intro 2947
mp 1062 1289 2948
intro 2949
dne 2950
mp 1060 2945 2951
intro 2952
mp 455 1289 1289
intro 2954
intro 2955
mp 1062 1289 2956
intro 2957
dne 2958
mp 455 2953 2959
intro 2960
mp 1063 2961 1289
mp 2098 1289 2962
intro 2963
gen 2964
mp 1065 1289 2965
intro 2966
dne 2967
mp 1826 1289 2968
intro 2969
gen 2970
mp 1068 1289 2971
intro 2972
dne 2973
intro 2974
gen 2975
gen 2976
gen 2977
mp 1100 2071 2978
intro 2979
* 253 545
s 2981
= 7 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 5
= 597 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
all 2996
imp 1029 89
all 2998
imp 2999 89
= 1344 383
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 381 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
all 3010
spec 538 460 1289
spec 3011 232 3012
spec 3000 5 3013
= 169 2982
imp 3015 89
all 3016
imp 3017 89
+ 2987 17
= 597 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
* 230 597
s 3027
= 7 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 5
= 1020 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
= 169 782
imp 3042 89
all 3043
imp 3044 89
* 1 782
+ 3046 17
= 460 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
= 7 782
imp 3055 89
all 3056
imp 3057 89
+ 3046 5
= 460 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
* 230 460
s 3067
= 169 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 17
= 545 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
= 7 3068
imp 3082 89
all 3083
imp 3084 89
+ 3073 5
= 545 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 104
imp 3081 3094
* 233 545
s 3096
= 169 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 17
= 597 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
= 7 3097
imp 3111 89
all 3112
imp 3113 89
+ 3102 5
= 597 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 104
imp 3110 3123
all 3124
* 253 597
s 3126
= 169 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 17
= 1020 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
= 7 3127
imp 3141 89
all 3142
imp 3143 89
+ 3132 5
= 1020 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 104
imp 3140 3153
all 3154
all 3155
= 1344 412
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 410 3161
imp 3162 89
= 1344 424
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 423 3168
imp 3169 89
imp 3170 104
imp 3163 3171
all 3172
all 3173
all 3174
spec 437 232 1289
spec 3175 127 3176
spec 3156 17 3177
spec 3125 1 3178
spec 3095 5 3179
= 254 127
imp 3181 89
all 3182
imp 3183 89
= 231 232
imp 3185 89
all 3186
imp 3187 89
imp 3041 3093
imp 3188 3189
imp 981 2494
all 3191
spec 3192 17 1289
spec 3190 1 3193
mp 3184 3194 1289
mp 2995 3195 1289
mp 3066 3180 3196
mp 3054 3197 1289
subst 3041 1 5 3198 1289
mp 3026 1289 3199
intro 3200
gen 3201
mp 2997 3014 3202
intro 3203
dne 3204
intro 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
gen 3212
gen 3213
gen 3214
mp 1054 2980 3215
intro 3216
imp 766 728
imp 220 3218
all 3219
+ 232 17
+ 3221 1
= 3222 5
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3220 3227
imp 3228 89
imp 3229 89
imp 220 3230
imp 3231 89
imp 3232 89
all 3233
+ 460 112
+ 3235 1
= 3236 5
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 731 3241
imp 3242 89
imp 3243 89
imp 220 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
spec 741 113 1289
spec 3249 5 3250
imp 1029 390
imp 596 3252
all 3253
all 3254
imp 3255 89
imp 667 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 996 949
imp 981 3265
all 3266
all 3267
imp 3268 89
all 3269
= 1704 5
imp 3271 89
all 3272
imp 3273 89
= 8 232
imp 3275 89
all 3276
imp 3277 89
imp 3278 728
imp 220 3279
all 3280
+ 460 1
= 3282 5
imp 3283 89
all 3284
imp 3285 89
imp 1029 949
imp 596 3287
all 3288
all 3289
imp 3290 89
all 3291
imp 3292 89
imp 3286 3293
imp 3281 3294
imp 220 3295
+ 545 1
= 3297 5
imp 3298 89
all 3299
imp 3300 89
imp 2493 949
imp 886 3302
all 3303
all 3304
imp 3305 89
all 3306
imp 3307 89
imp 3301 3308
imp 731 3309
imp 220 3310
all 3311
+ 597 1
= 3313 5
imp 3314 89
all 3315
imp 3316 89
= 1431 894
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 892 3322
imp 3323 89
imp 3324 949
imp 886 3325
all 3326
all 3327
imp 3328 89
all 3329
imp 3330 89
imp 3317 3331
imp 731 3332
imp 220 3333
all 3334
all 3335
spec 962 127 1289
spec 3336 112 3337
spec 3312 17 3338
spec 3296 1 3339
mp 220 3340 1289
mp 3220 3341 1289
= 1704 3221
imp 3343 89
all 3344
imp 3345 89
= 3282 3235
imp 3347 89
all 3348
imp 3349 89
imp 3240 3286
imp 3350 3351
= 3297 17
imp 3353 89
all 3354
imp 3355 89
imp 108 3301
imp 3356 3357
all 3358
+ 127 5
spec 125 127 1289
spec 3359 3360 3361
spec 3352 1 3362
= 3360 3360
spec 3344 5 1289
refl 3360
law 3366
mp 3364 3365 3367
intro 3368
mp 3346 3363 3369
mp 3226 3370 1289
mp 3274 3342 3371
imp 2493 390
imp 1395 3373
all 3374
all 3375
imp 3376 89
imp 1414 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
* 233 112
s 3386
= 231 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 127
= 5 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
= 127 2104
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 2102 3405
imp 3406 89
= 112 2104
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 2102 3412
imp 3413 89
imp 3407 3414
imp 596 3415
all 3416
all 3417
imp 3418 89
imp 3400 3419
imp 3420 89
imp 3421 89
all 3422
imp 3278 814
imp 220 3424
all 3425
= 8 460
imp 3427 89
all 3428
imp 3429 89
imp 3430 872
imp 220 3431
all 3432
* 540 127
s 3434
= 169 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 17
= 5 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
= 232 894
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 892 3453
imp 3454 89
imp 3455 908
imp 1395 3456
all 3457
all 3458
imp 3459 89
imp 3448 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 724 3465
imp 3433 3466
imp 294 3467
imp 724 770
imp 220 3469
all 3470
= 5 3047
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3045 3476
imp 3477 89
= 460 989
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 987 3483
imp 3484 89
= 112 989
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 987 3490
imp 3491 89
imp 3485 3492
imp 886 3493
all 3494
all 3495
imp 3496 89
imp 3478 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 766 3502
imp 3471 3503
imp 762 3504
all 3505
spec 924 1 1289
spec 923 5 3507
spec 3506 112 3508
spec 3468 17 3509
mp 689 3510 1289
mp 3426 3511 1289
= 3236 17
imp 3513 89
all 3514
imp 3515 89
= 113 3235
imp 3517 89
all 3518
imp 3519 89
+ 545 127
= 128 3521
imp 3522 89
all 3523
imp 3524 89
+ 3521 1
= 3526 5
imp 3527 89
all 3528
imp 3529 89
imp 3530 934
imp 3525 3531
= 1704 17
imp 3533 89
all 3534
imp 3535 89
imp 108 3274
imp 3536 3537
all 3538
spec 125 17 1289
spec 3539 3221 3540
spec 3532 5 3541
+ 17 232
= 3543 3221
spec 3518 232 1289
+ 1 112
= 113 3546
spec 15 17 1289
spec 3547 232 3548
mp 3544 3545 3549
intro 3550
mp 3520 3542 3551
mp 3516 3552 1289
mp 117 3512 3553
imp 2516 390
imp 1430 3555
all 3556
all 3557
imp 3558 89
imp 1466 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
spec 3565 1 1289
imp 1029 3414
imp 596 3569
all 3570
all 3571
imp 3572 89
imp 3400 3573
imp 3574 89
spec 3380 17 1289
mp 3400 1289 1289
= 254 597
imp 3578 89
all 3579
imp 3580 89
= 232 2415
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 2413 3586
imp 3587 89
= 127 2415
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 2413 3593
imp 3594 89
imp 3588 3595
imp 3581 3596
= 232 989
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 987 3602
imp 3603 89
imp 3485 3604
imp 1430 3605
all 3606
spec 3607 5 1289
spec 3597 1 3608
mp 596 3609 1289
* 253 1020
s 3611
= 7 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 5
= 1344 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 3588
imp 3581 3626
imp 2516 3485
imp 1430 3628
all 3629
spec 3630 5 1289
spec 3627 1 3631
mp 596 3632 1289
mp 1029 3633 1289
mp 3407 3610 3634
intro 3635
intro 3636
gen 3637
gen 3638
mp 3572 3577 3639
intro 3640
mp 3575 3576 3641
intro 3642
mp 3382 3568 3643
intro 3644
intro 3645
mp 3418 1289 1289
intro 3647
intro 3648
mp 3420 1289 3649
intro 3650
dne 3651
mp 3418 3646 3652
intro 3653
intro 3577
intro 3655
mp 3420 1289 3656
intro 3657
dne 3658
mp 3400 3654 3659
intro 3660
mp 3421 3661 1289
mp 3567 1289 3662
intro 3663
gen 3664
mp 3423 3554 3665
intro 3666
dne 3667
mp 3385 1289 3668
intro 3669
gen 3670
mp 3270 3372 3671
intro 3672
dne 3673
intro 3674
mp 3226 1289 1289
intro 3676
intro 3677
mp 3228 1289 3678
intro 3679
dne 3680
mp 3226 3675 3681
intro 3682
mp 3220 1289 1289
intro 3684
intro 3685
mp 3228 1289 3686
intro 3687
dne 3688
mp 3220 3683 3689
intro 3690
mp 3229 1289 1289
intro 3692
intro 3693
mp 3231 1289 3694
intro 3695
dne 3696
mp 3229 3691 3697
intro 3698
mp 220 1289 1289
intro 3700
intro 3701
mp 3231 1289 3702
intro 3703
dne 3704
mp 220 3699 3705
intro 3706
mp 3232 3707 1289
mp 3264 1289 3708
intro 3709
gen 3710
mp 3234 3251 3711
intro 3712
dne 3713
gen 3714
gen 3715
gen 3716
gen 3717
mp 1013 3217 3718
intro 3719
= 169 127
imp 3721 89
all 3722
imp 3723 89
imp 996 3414
imp 3724 3725
all 3726
all 3727
imp 3728 89
all 3729
imp 3730 89
imp 724 3731
all 3732
= 25 17
imp 3734 89
all 3735
imp 3736 89
spec 3732 5 1289
spec 92 5 1289
mp 3737 3738 3739
intro 3740
= 169 230
imp 3742 89
all 3743
imp 3744 89
imp 3745 3725
all 3746
all 3747
imp 3748 89
all 3749
imp 3750 89
imp 334 3751
imp 3732 3752
all 3753
= 2 17
imp 3755 89
all 3756
imp 3757 89
imp 459 950
all 3759
all 3760
imp 3761 89
all 3762
imp 3763 89
imp 3758 3764
ind 3732
= 0 383
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 381 3771
imp 3772 89
imp 2111 3773
imp 459 3774
all 3775
all 3776
spec 3762 0 1289
= 169 17
imp 3779 89
all 3780
imp 3781 89
spec 181 5 1289
= 254 0
imp 3784 89
all 3785
imp 3786 89
imp 97 2394
imp 3787 3788
= 231 17
imp 3790 89
all 3791
imp 3792 89
= 231 5
imp 3794 89
all 3795
imp 3796 89
imp 108 3797
imp 3793 3798
all 3799
spec 125 6 1289
spec 3800 0 3801
spec 3789 5 3802
mp 459 3803 1289
spec 97 5 1289
mp 3758 3804 3805
mp 3782 3783 3806
intro 3807
dne 3808
intro 3809
intro 3810
gen 3811
gen 3812
mp 3777 3778 3813
intro 3814
intro 3815
mp 3765 3766 3816
mp 724 1289 1289
= 169 233
imp 3819 89
all 3820
imp 3821 89
imp 1029 908
imp 3822 3823
all 3824
all 3825
imp 3826 89
all 3827
imp 3828 89
imp 2422 89
all 3830
imp 996 89
all 3832
imp 3833 89
= 1020 383
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 381 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
all 3844
spec 538 232 1289
spec 3845 127 3846
spec 3834 5 3847
imp 2493 3492
imp 544 3849
all 3850
all 3851
imp 3852 89
all 3853
imp 3854 89
* 230 232
s 3856
= 169 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 17
= 5 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
imp 3604 3492
imp 981 3871
all 3872
all 3873
imp 3874 89
imp 3870 3875
imp 3876 89
imp 3877 89
all 3878
= 59 460
imp 3880 89
all 3881
imp 3882 89
imp 3278 3883
imp 220 3884
all 3885
* 233 460
s 3887
= 169 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 17
= 5 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
= 460 1022
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 1019 3906
imp 3907 89
= 112 1022
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 1019 3913
imp 3914 89
imp 3908 3915
imp 596 3916
all 3917
all 3918
imp 3919 89
imp 3901 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3278 3925
imp 3886 3926
imp 1701 3927
= 59 545
imp 3929 89
all 3930
imp 3931 89
imp 724 3932
imp 220 3933
all 3934
= 5 3019
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3018 3940
imp 3941 89
= 545 2486
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 2484 3947
imp 3948 89
= 112 2486
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 2484 3954
imp 3955 89
imp 3949 3956
imp 886 3957
all 3958
all 3959
imp 3960 89
imp 3942 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3430 3966
imp 3935 3967
imp 1150 3968
all 3969
= 597 894
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 892 3975
imp 3976 89
imp 3977 908
imp 886 3978
all 3979
all 3980
imp 3981 89
imp 882 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 724 3987
imp 875 3988
imp 294 3989
all 3990
all 3991
spec 924 5 1289
spec 3992 112 3993
spec 3970 17 3994
spec 3928 1 3995
mp 762 3996 1289
= 8 545
imp 3998 89
all 3999
imp 4000 89
imp 4001 3883
imp 220 4002
spec 4003 1 1289
mp 220 4004 1289
= 128 460
imp 4006 89
all 4007
imp 4008 89
= 25 232
imp 4010 89
all 4011
imp 4012 89
imp 3274 108
imp 4013 4014
spec 125 1 1289
spec 124 112 4016
spec 4015 232 4017
mp 766 4018 1289
mp 4009 4019 1289
mp 3430 4005 4020
intro 4021
intro 4022
gen 4023
mp 773 3997 4024
= 3297 127
imp 4026 89
all 4027
imp 4028 89
imp 3317 108
imp 2634 4030
spec 124 460 4016
spec 4031 112 4032
* 230 545
s 4034
= 7 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 5
= 597 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
= 8 597
imp 4049 89
all 4050
imp 4051 89
imp 4048 4052
= 8 1020
imp 4054 89
all 4055
imp 4056 89
imp 1029 4057
all 4058
= 8 1344
imp 4060 89
all 4061
imp 4062 89
imp 3007 4063
all 4064
all 4065
spec 929 460 1289
spec 4066 232 4067
spec 4059 17 4068
spec 4053 1 4069
mp 2422 4070 1289
mp 4001 4033 4071
mp 4029 4072 1289
mp 766 4025 4073
imp 2516 3915
imp 1105 4075
all 4076
all 4077
imp 4078 89
all 4079
imp 4080 89
spec 4079 1 1289
= 5 232
imp 4083 89
= 254 545
imp 4085 89
all 4086
imp 4087 89
= 460 3145
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 3144 4093
imp 4094 89
= 127 3145
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 3144 4100
imp 4101 89
imp 4095 4102
imp 4088 4103
= 232 2486
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 2484 4109
imp 4110 89
imp 3949 4111
imp 1395 4112
all 4113
spec 4114 5 1289
spec 4104 1 4115
mp 981 4116 1289
* 253 1344
s 4118
= 7 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 5
= 1431 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
imp 4132 4095
imp 4088 4133
imp 2540 3949
imp 1395 4135
all 4136
spec 4137 5 1289
spec 4134 1 4138
mp 981 4139 1289
mp 2493 4140 1289
mp 3604 4117 4141
intro 4142
= 25 460
imp 4144 89
all 4145
imp 4146 89
spec 2636 232 2637
spec 2643 232 2644
mp 544 4149 1289
mp 4147 4148 4150
mp 4084 4151 1289
mp 981 4143 4152
mp 3492 1289 4153
intro 4154
* 6 597
s 4156
= 169 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 17
= 127 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
subst 1338 5 232 1289 1765
* 540 1020
s 4172
= 7 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 5
= 1344 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
* 1101 597
s 4187
= 7 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 5
= 127 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 231 4173
imp 4202 89
all 4203
imp 4204 89
+ 4178 127
= 1344 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
* 1101 1344
s 4214
= 1399 4215
imp 4216 89
all 4217
imp 4218 89
* 1 4215
+ 4220 232
= 1431 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4219 4226
imp 4227 89
= 7 4215
imp 4229 89
all 4230
imp 4231 89
+ 4220 5
= 1431 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
= 127 1
imp 4240 4241
imp 4228 4242
* 1339 1431
s 4244
= 169 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 17
= 1523 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
= 7 4245
imp 4259 89
all 4260
imp 4261 89
+ 4250 5
= 1523 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 104
imp 4258 4271
all 4272
* 253 1523
s 4274
= 169 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 17
= 1610 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
= 7 4275
imp 4289 89
all 4290
imp 4291 89
+ 4280 5
= 1610 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4292 4298
imp 4299 89
imp 4300 104
imp 4288 4301
all 4302
all 4303
= 2591 412
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 410 4309
imp 4310 89
= 2591 424
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 423 4316
imp 4317 89
imp 4318 104
imp 4311 4319
all 4320
all 4321
all 4322
spec 437 1020 1289
spec 4323 597 4324
spec 4304 232 4325
spec 4273 112 4326
spec 4243 1 4327
mp 4213 4328 1289
mp 4186 4329 1289
subst 4201 112 1 4330 1289
intro 4331
* 6 1344
s 4333
= 169 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 17
= 1431 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
= 1 460
refl 232
law 4349
subst 4348 232 5 4171 4350
subst 4347 5 232 4351 1289
mp 4186 4332 4352
subst 4170 232 5 4171 4353
mp 3492 1289 4354
intro 4355
mp 4084 4155 4356
intro 4357
dne 4358
intro 4359
intro 4360
gen 4361
gen 4362
mp 3852 4082 4363
intro 4364
intro 4365
mp 3874 1289 1289
intro 4367
intro 4368
mp 3876 1289 4369
intro 4370
dne 4371
mp 3874 4366 4372
intro 4373
mp 3870 1289 1289
intro 4375
intro 4376
mp 3876 1289 4377
intro 4378
dne 4379
mp 3870 4374 4380
intro 4381
mp 3877 4382 1289
mp 4081 1289 4383
intro 4384
gen 4385
mp 3879 4074 4386
intro 4387
dne 4388
mp 3855 1289 4389
intro 4390
gen 4391
mp 3831 3848 4392
intro 4393
dne 4394
mp 3829 1289 4395
intro 4396
gen 4397
mp 3730 3818 4398
intro 4399
dne 4400
intro 4401
= 25 168
imp 4403 89
all 4404
imp 4405 89
imp 186 108
imp 4406 4407
spec 124 193 4016
spec 4408 17 4409
spec 102 1 1289
mp 102 4410 4411
mp 334 4412 1289
mp 724 4402 4413
intro 4414
intro 4415
gen 4416
mp 3754 3817 4417
mp 3733 3741 4418
intro 4419
intro 4420
intro 4421
gen 4422
gen 4423
gen 4424
gen 4425
mp 963 3720 4426
intro 4427
mp 387 1289 1289
intro 4429
intro 4430
mp 389 1289 4431
intro 4432
dne 4433
+ 5 382
= 4435 127
spec 4011 382 1289
* 5 406
+ 17 4438
= 4439 1
= 1 232
refl 127
law 4442
subst 4441 127 383 1289 4443
= 25 42
spec 15 5 1289
spec 4445 382 4446
subst 4440 383 127 4444 4447
mp 4436 4437 4448
intro 4449
mp 4013 1289 4450
intro 4451
gen 4452
mp 386 4434 4453
intro 4454
dne 4455
intro 4456
gen 4457
gen 4458
gen 4459
gen 4460
mp 930 4428 4461
intro 4462
* 6 232
s 4464
* 4465 1
* 3857 17
s 4467
= 4466 4468
imp 4469 89
all 4470
imp 4471 89
imp 298 4472
all 4473
imp 4474 89
all 4475
imp 204 770
imp 220 4477
all 4478
* 6 460
s 4480
* 4481 1
* 2409 17
s 4483
= 4482 4484
imp 4485 89
all 4486
imp 4487 89
imp 334 4488
all 4489
imp 4490 89
all 4491
imp 4492 89
imp 4479 4493
imp 762 4494
spec 834 17 1289
spec 4495 5 4496
mp 294 4497 1289
mp 875 4498 1289
= 254 3857
imp 4500 89
all 4501
imp 4502 89
+ 3862 112
= 5 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 996 3492
imp 981 4512
all 4513
all 4514
imp 4515 89
imp 4511 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
* 406 5
s 4522
* 405 232
+ 4524 17
* 4523 4525
+ 232 4526
= 4527 412
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 410 4532
imp 4533 89
* 3888 112
s 4535
* 3887 545
+ 4537 127
* 4536 4538
+ 545 4539
= 4540 894
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 892 4545
imp 4546 89
imp 901 4547
imp 886 4548
all 4549
all 4550
imp 4551 89
imp 4534 4552
imp 4553 89
s 391
* 376 127
+ 4556 5
* 4555 4557
+ 127 4558
spec 4519 4559 1289
= 25 405
imp 4561 89
all 4562
imp 4563 89
imp 121 2642
spec 175 5 1289
spec 4565 376 4566
= 128 405
imp 4568 89
all 4569
imp 4570 89
= 25 127
imp 4572 89
all 4573
imp 4574 89
= 113 232
imp 4576 89
all 4577
imp 4578 89
imp 3274 121
imp 4579 4580
= 128 17
imp 4582 89
all 4583
imp 4584 89
imp 108 934
imp 4585 4586
all 4587
spec 125 5 1289
spec 4588 112 4589
spec 4581 376 4590
mp 4575 4591 1289
+ 2287 1
= 4593 405
imp 4594 89
all 4595
imp 4596 89
= 128 2287
imp 4598 89
all 4599
imp 4600 89
* 51 232
= 1704 4602
imp 4603 89
all 4604
imp 4605 89
+ 4602 1
= 4607 5
imp 4608 89
all 4609
imp 4610 89
imp 4611 3274
imp 4606 4612
= 3282 17
imp 4614 89
all 4615
imp 4616 89
imp 108 3286
imp 4617 4618
all 4619
spec 125 112 1289
spec 4620 2264 4621
spec 4613 376 4622
= 112 2264
imp 4241 3274
spec 110 112 1289
spec 4625 2264 4626
= 1 2287
spec 56 112 1289
refl 2264
law 4630
subst 4628 2264 112 4629 4631
mp 4624 4627 4632
mp 4601 4623 4633
= 128 127
imp 4635 89
all 4636
imp 4637 89
= 216 253
imp 4639 89
all 4640
imp 4641 89
= 216 230
imp 4643 89
all 4644
imp 4645 89
= 4607 238
imp 4647 89
all 4648
imp 4649 89
imp 3274 4650
imp 4646 4651
= 216 233
imp 4653 89
all 4654
imp 4655 89
+ 2302 1
= 4657 617
imp 4658 89
all 4659
imp 4660 89
imp 108 4661
imp 4656 4662
all 4663
= 4657 148
imp 4665 89
all 4666
imp 4667 89
imp 108 4668
imp 294 4669
all 4670
all 4671
spec 157 51 1289
spec 4672 168 4673
spec 4664 112 4674
spec 4652 112 4675
spec 515 17 1289
mp 4642 4676 4677
spec 92 112 1289
mp 4638 4678 4679
mp 4597 4634 4680
mp 4571 4592 4681
mp 4564 4567 4682
mp 410 1289 4683
* 1 4557
+ 4685 127
* 4686 377
+ 4687 5
= 4559 4688
spec 4529 4686 1289
s 849
* 4691 4525
+ 232 4692
* 1 4525
+ 4694 232
* 4695 406
+ 4696 17
= 4693 4697
* 3857 1
s 4699
* 3856 460
+ 4701 5
* 4700 4702
+ 460 4703
* 1 4702
+ 4705 460
* 4706 3857
+ 4707 5
= 4704 4708
all 4709
* 3888 1
s 4711
* 3887 17
+ 4713 5
* 4712 4714
+ 17 4715
* 1 4714
+ 4717 17
* 4718 3888
+ 4719 5
= 4716 4720
all 4721
all 4722
spec 847 376 1289
spec 4723 127 4724
spec 4710 5 4725
spec 4698 1 4726
mp 4689 4690 4727
intro 4728
mp 4531 4684 4729
intro 4730
mp 4534 1289 4731
* 888 1
= 4733 4539
imp 4734 89
all 4735
imp 4736 89
* 2982 1
= 4738 5
imp 4739 89
all 4740
imp 4741 89
+ 597 5
= 4743 3019
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 3018 4748
imp 4749 89
imp 4742 4750
imp 3026 4751
+ 4701 112
* 4468 4753
= 169 3028
imp 4755 89
all 4756
imp 4757 89
+ 3033 17
= 1020 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
* 3028 1
= 4767 5
imp 4768 89
all 4769
imp 4770 89
+ 1020 5
= 4772 4759
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4758 4777
imp 4778 89
imp 4771 4779
imp 4766 4780
all 4781
= 169 3612
imp 4783 89
all 4784
imp 4785 89
+ 3617 17
= 1344 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
* 3612 1
= 4795 5
imp 4796 89
all 4797
imp 4798 89
+ 1344 5
= 4800 4787
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4786 4805
imp 4806 89
imp 4799 4807
imp 4794 4808
all 4809
all 4810
= 1431 412
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 410 4816
imp 4817 89
+ 1431 5
= 4819 412
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 410 4824
imp 4825 89
imp 853 4826
imp 4818 4827
all 4828
all 4829
all 4830
spec 867 460 1289
spec 4831 232 4832
spec 4811 5 4833
spec 4782 1 4834
spec 4752 4754 4835
mp 901 4836 1289
= 4733 4536
imp 4838 89
all 4839
imp 4840 89
* 540 545
s 4842
* 4843 127
s 4844
= 4738 4845
imp 4846 89
all 4847
imp 4848 89
* 4845 5
= 4738 4850
imp 4851 89
all 4852
imp 4853 89
imp 4849 4854
= 4767 17
imp 4856 89
all 4857
imp 4858 89
= 4767 69
imp 4860 89
all 4861
imp 4862 89
imp 4859 4863
all 4864
spec 709 4465 1289
spec 4865 4468 4866
spec 4855 4753 4867
= 7 460
imp 4869 89
all 4870
imp 4871 89
* 6 545
s 4873
* 4874 1
= 4875 4845
imp 4876 89
all 4877
imp 4878 89
imp 4872 4879
spec 4880 5 1289
mp 886 4881 1289
mp 4841 4868 4882
mp 4737 4837 4883
intro 4884
intro 4885
gen 4886
gen 4887
mp 4551 4732 4888
intro 4889
mp 4554 4560 4890
intro 4891
mp 4521 1289 4892
intro 4893
gen 4894
mp 4476 4499 4895
intro 4896
dne 4897
intro 4898
intro 4899
intro 4900
gen 4901
gen 4902
gen 4903
gen 4904
mp 925 4463 4905
intro 4906
mp 410 1289 1289
intro 4908
intro 4909
mp 418 1289 4910
intro 4911
dne 4912
mp 410 1289 4913
mp 416 1289 1289
intro 4915
intro 4916
mp 418 1289 4917
intro 4918
dne 4919
+ 460 17
= 4921 4504
imp 4922 89
all 4923
imp 4924 89
= 4699 17
imp 4926 89
all 4927
+ 545 112
+ 3893 127
= 4929 4930
imp 4931 89
all 4932
imp 4933 89
* 8 3857
+ 4935 112
= 4921 4936
spec 4932 8 1289
* 18 3888
+ 4939 127
= 3546 4940
* 5 3857
+ 4942 112
= 1 545
refl 460
law 4945
subst 4944 460 4943 1289 4946
* 17 3888
+ 4948 127
+ 4949 1
= 4950 4940
= 1 112
* 3888 5
= 1 4953
refl 4699
law 4955
subst 4954 4699 17 1289 4956
refl 17
law 4958
subst 4952 17 4699 4957 4959
+ 4949 4953
= 4961 1
* 127 232
* 1 4963
* 1 232
* 5 4963
* 5 232
+ 4967 112
+ 4966 4968
+ 5 4969
+ 4965 4970
+ 4964 4971
+ 1 4972
= 1 4940
= 4940 1
+ 4966 4967
+ 5 4976
+ 4965 4977
+ 4964 4978
+ 1 4979
+ 4980 112
* 232 460
* 5 4982
* 17 4982
* 17 460
+ 4984 4985
+ 17 4986
+ 461 4987
+ 4983 4988
+ 5 4989
+ 4990 127
= 4991 1
+ 4979 112
+ 1 4993
+ 4989 127
+ 5 4995
= 4996 8
= 4995 1
+ 4978 112
+ 4964 4999
+ 4988 127
+ 4983 5001
+ 4983 1
= 5002 5003
= 5001 1
+ 4977 112
+ 4965 5006
+ 4987 127
+ 461 5008
+ 461 1
= 5009 5010
= 5008 1
+ 4976 112
+ 5 5013
+ 4986 127
+ 17 5015
= 5016 25
+ 4986 1
+ 4985 1
+ 4984 5019
= 5018 5020
* 460 545
* 112 5022
+ 5023 5
+ 5024 1
+ 5023 8
= 5025 5026
all 5027
spec 23 4966 1289
spec 5028 4967 5029
spec 5021 112 5030
refl 5014
law 5032
subst 5017 5013 4969 5031 5033
+ 4987 1
+ 17 5018
= 5035 5036
+ 112 8
= 159 5038
all 5039
spec 23 5 1289
spec 5040 4976 5041
spec 5037 112 5042
subst 5012 5014 4970 5034 5043
refl 5007
law 5045
subst 5011 5006 4970 5044 5046
+ 4988 1
+ 461 5035
= 5048 5049
* 17 545
+ 5051 5
+ 5052 1
+ 5051 8
= 5053 5054
all 5055
spec 23 4965 1289
spec 5056 4977 5057
spec 5050 112 5058
subst 5005 5007 4971 5047 5059
refl 5000
law 5061
subst 5004 4999 4971 5060 5062
+ 4989 1
+ 4983 5048
= 5064 5065
* 17 5022
+ 5067 5
+ 5068 1
+ 5067 8
= 5069 5070
all 5071
spec 23 4964 1289
spec 5072 4978 5073
spec 5066 112 5074
subst 4998 5000 4972 5063 5075
refl 4994
law 5077
subst 4997 4993 4972 5076 5078
+ 4990 1
+ 5 5064
= 5080 5081
spec 23 1 1289
spec 22 4979 5083
spec 5082 112 5084
subst 4992 4994 4973 5079 5085
= 4940 1734
= 4939 1
+ 4963 232
+ 51 5089
* 13 5090
+ 5 17
+ 4982 460
+ 51 5093
* 5092 5094
= 5095 1
+ 4964 4965
+ 1 5097
+ 5098 4977
+ 4983 461
+ 5 5100
+ 5101 4987
= 5102 1
+ 5097 4977
+ 1 5104
+ 5100 4987
+ 5 5106
= 5107 8
+ 5100 1
+ 4983 5010
= 5109 5110
spec 5072 4965 5073
spec 5111 4977 5112
refl 5105
law 5114
subst 5108 5104 4979 5113 5115
+ 5101 1
+ 5 5109
= 5117 5118
spec 22 5097 5083
spec 5119 4977 5120
subst 5103 5105 4980 5116 5121
* 1 5090
* 5 5090
+ 5123 5124
* 5 5094
* 17 5094
+ 5126 5127
= 5128 1
+ 5098 5124
+ 5101 5127
= 5131 5117
= 5127 1
* 5 51
* 5 5089
+ 5134 5135
* 17 51
* 17 5093
+ 5137 5138
= 5139 1
+ 5 5135
+ 17 5138
= 5142 25
+ 4982 1
* 17 5144
+ 4984 70
= 5145 5146
* 112 8
+ 148 698
= 5148 5149
all 5150
spec 74 5 1289
spec 5151 4963 5152
spec 5147 232 5153
refl 5141
law 5155
subst 5143 5135 4976 5154 5156
+ 1 5138
= 5139 5158
spec 53 5 1289
refl 5136
law 5161
subst 5159 5134 5 5160 5162
subst 5140 5141 4977 5157 5163
* 17 216
+ 5137 70
= 5165 5166
spec 5151 51 5152
spec 5167 5089 5168
subst 5133 5136 4977 5164 5169
refl 5130
law 5171
subst 5132 5124 4977 5170 5172
+ 1 5127
= 5128 5174
= 5126 1
* 1 5089
+ 52 5177
* 5 5093
+ 5134 5179
= 5180 1
+ 1 5177
+ 5 5179
= 5183 8
* 5 5144
+ 4983 59
= 5185 5186
spec 74 1 1289
spec 73 4963 5188
spec 5187 232 5189
refl 5182
law 5191
subst 5184 5177 5097 5190 5192
+ 1 5179
= 5180 5194
spec 53 1 1289
refl 5178
law 5197
subst 5195 52 1 5196 5198
subst 5181 5182 5098 5193 5199
* 5 216
+ 5134 59
= 5201 5202
spec 73 51 5188
spec 5203 5089 5204
subst 5176 5178 5098 5200 5205
refl 5125
law 5207
subst 5175 5123 5098 5206 5208
subst 5129 5130 5099 5173 5209
* 5092 1
+ 59 70
= 5211 5212
spec 80 1 1289
spec 79 5 5214
spec 5213 5090 5215
subst 5096 5125 5099 5210 5216
subst 5096 5099 4980 5122 5217
* 13 3857
* 5092 3888
= 5220 5211
= 3888 1
+ 5089 51
+ 5093 51
= 5224 1
+ 51 232
+ 4963 5226
+ 4982 216
+ 51 5144
= 5228 5229
+ 5022 8
+ 5022 1
+ 5 5232
= 5231 5233
all 5234
spec 34 4963 1289
spec 5235 51 5236
spec 5230 232 5237
+ 232 51
+ 4963 5239
+ 460 51
+ 4982 5241
= 5242 5144
+ 1 460
= 3282 5244
spec 15 232 1289
spec 5245 51 5246
refl 5240
law 5248
subst 5243 5239 5226 5247 5249
+ 5093 1
+ 4982 3282
= 5251 5252
+ 5022 5
+ 5254 1
= 5255 5231
all 5256
spec 23 4963 1289
spec 5257 232 5258
spec 5253 51 5259
subst 5225 5240 5227 5250 5260
subst 5225 5227 5090 5238 5261
s 5089
= 1 5224
+ 5089 0
s 5265
+ 5093 0
s 5267
= 5268 193
add0 5089
law 5270
refl 5266
law 5272
subst 5269 5265 5089 5271 5273
addS 5089 0
law 5275
subst 5225 5266 5263 5274 5276
refl 5223
law 5278
subst 5264 5223 5263 5277 5279
= 3888 193
= 3887 1
+ 51 127
* 5283 232
* 5226 460
= 5285 1
+ 232 4963
spec 5245 4963 5246
+ 4602 4963
* 51 460
+ 5290 4982
+ 1 4982
= 5291 5292
spec 56 232 1289
refl 5289
law 5295
subst 5293 4602 232 5294 5296
* 5226 1
* 232 1
+ 55 5299
= 5298 5300
+ 51 5
* 5302 1
+ 55 59
= 5303 5304
all 5305
spec 80 51 1289
spec 5306 127 5307
spec 5301 232 5308
subst 5286 5289 5287 5297 5309
subst 5286 5287 5089 5288 5310
= 3887 1773
= 233 1
+ 1 232
= 1704 5314
spec 15 127 1289
spec 5315 51 5316
= 1 5239
= 5239 1
+ 232 0
s 5320
= 5321 193
add0 127
law 5323
refl 1744
law 5325
subst 5322 1743 127 5324 5326
addS 127 0
law 5328
subst 5319 1744 230 5327 5329
refl 1738
law 5331
subst 5318 1738 230 5330 5332
subst 5313 1738 5283 5317 5333
refl 3856
law 5335
subst 5312 230 5283 5334 5336
subst 5282 5284 5089 5311 5337
refl 3857
law 5339
subst 5281 3856 5089 5338 5340
subst 5222 5263 5223 5280 5341
subst 5222 5223 5090 5262 5342
refl 5219
law 5344
subst 5221 3857 5090 5343 5345
= 4939 3893
spec 4445 1 4446
refl 4935
law 5349
subst 5347 8 13 5348 5350
subst 5088 5219 5091 5346 5351
subst 5088 5091 4980 5218 5352
refl 4936
law 5354
subst 5087 4935 4980 5353 5355
subst 4975 4981 4973 5086 5356
subst 4974 4936 4973 5357 5355
+ 4970 5098
+ 4985 127
+ 4984 5360
+ 17 5361
+ 5362 5101
= 5363 1
+ 4965 4969
+ 4964 5365
+ 1 5366
+ 5 5367
+ 461 5361
+ 4983 5369
+ 5 5370
+ 17 5371
= 5372 1
+ 5 5366
+ 1 5374
+ 17 5370
+ 5 5376
= 5377 8
= 5376 1
+ 5 5365
+ 4964 5380
+ 17 5369
+ 4983 5382
= 5383 5003
+ 17 5010
+ 461 25
= 5385 5386
+ 5 113
= 5038 5388
all 5389
spec 34 5 1289
spec 5390 4965 5391
spec 5387 4969 5392
refl 5381
law 5394
subst 5384 5380 4971 5393 5395
+ 17 5003
+ 4983 25
= 5397 5398
spec 5390 4964 5391
spec 5399 5365 5400
subst 5379 5381 4972 5396 5401
refl 5375
law 5403
subst 5378 5374 4972 5402 5404
spec 5390 1 5391
spec 32 5366 5406
subst 5373 5375 4973 5405 5407
+ 4969 5098
+ 5 5409
+ 5361 5101
+ 17 5411
= 5412 25
= 5411 1
+ 4965 4968
+ 4964 5415
+ 1 5416
+ 4966 5417
+ 461 5360
+ 4983 5419
+ 5 5420
+ 4984 5421
= 5422 1
+ 4966 5416
+ 1 5424
+ 4984 5420
+ 5 5426
= 5427 8
= 5426 1
+ 4966 5415
+ 4964 5430
+ 4984 5419
+ 4983 5432
= 5433 5003
+ 4984 5010
+ 4984 1
+ 461 5436
= 5435 5437
+ 5023 1
+ 5 5439
= 5026 5440
all 5441
spec 34 4966 1289
spec 5442 4965 5443
spec 5438 4968 5444
refl 5431
law 5446
subst 5434 5430 5365 5445 5447
+ 4984 5003
+ 4983 5436
= 5449 5450
spec 5442 4964 5443
spec 5451 5415 5452
subst 5429 5431 5366 5448 5453
refl 5425
law 5455
subst 5428 5424 5366 5454 5456
+ 4984 8
+ 5 5436
= 5458 5459
spec 5442 1 5443
spec 5460 5416 5461
subst 5423 5425 5367 5457 5462
+ 4968 5098
+ 4966 5464
+ 5360 5101
+ 4984 5466
= 5467 5436
= 5466 1
+ 4965 112
+ 4964 5470
+ 1 5471
+ 4967 5472
+ 461 127
+ 4983 5474
+ 5 5475
+ 4985 5476
= 5477 1
+ 4967 5471
+ 1 5479
+ 4985 5475
+ 5 5481
= 5482 8
= 5481 1
+ 4967 5470
+ 4964 5485
+ 4985 5474
+ 4983 5487
= 5488 5003
+ 4985 5010
+ 461 5019
= 5490 5491
+ 1985 8
+ 1985 1
+ 5 5494
= 5493 5495
all 5496
spec 34 4967 1289
spec 5497 4965 5498
spec 5492 112 5499
refl 5486
law 5501
subst 5489 5485 5415 5500 5502
+ 4985 5003
+ 4983 5019
= 5504 5505
spec 5497 4964 5498
spec 5506 5470 5507
subst 5484 5486 5416 5503 5508
refl 5480
law 5510
subst 5483 5479 5416 5509 5511
+ 4985 8
+ 5 5019
= 5513 5514
spec 5497 1 5498
spec 5515 5471 5516
subst 5478 5480 5417 5512 5517
+ 112 5098
+ 4967 5519
+ 127 5101
+ 4985 5521
= 5522 5019
= 5521 1
+ 112 5097
+ 1 5525
+ 127 5100
+ 5 5527
= 5528 8
= 5527 1
+ 112 4965
+ 4964 5531
+ 127 461
+ 4983 5533
= 5534 5003
spec 1735 4965 1736
refl 5532
law 5537
subst 5535 5531 5470 5536 5538
+ 127 5003
+ 4983 128
= 5540 5541
+ 232 8
+ 5 1704
= 5543 5544
all 5545
spec 34 112 1289
spec 5546 4964 5547
spec 5542 4965 5548
subst 5530 5532 5471 5539 5549
refl 5526
law 5551
subst 5529 5525 5471 5550 5552
+ 127 8
+ 5 128
= 5554 5555
spec 5546 1 5547
spec 5556 5097 5557
subst 5524 5526 5472 5553 5558
refl 5520
law 5560
subst 5523 5519 5472 5559 5561
+ 5360 1
+ 4985 128
= 5563 5564
+ 1985 5
+ 5566 1
= 5567 5493
all 5568
spec 23 4967 1289
spec 5569 112 5570
spec 5565 5098 5571
subst 5469 5520 5473 5562 5572
subst 5469 5473 5417 5518 5573
refl 5465
law 5575
subst 5468 5464 5417 5574 5576
+ 5361 1
+ 4984 5563
= 5578 5579
spec 5028 4968 5029
spec 5580 5098 5581
subst 5414 5465 5418 5577 5582
subst 5414 5418 5367 5463 5583
refl 5410
law 5585
subst 5413 5409 5367 5584 5586
+ 5362 1
+ 17 5578
= 5588 5589
spec 5040 4969 5041
spec 5590 5098 5591
subst 5364 5410 5368 5587 5592
subst 5364 5368 4973 5408 5593
+ 4970 4699
+ 5362 4953
= 5596 5588
= 4953 1
* 5090 1
* 5094 5
= 5600 1
* 5089 1
+ 55 5602
* 5093 5
+ 441 5604
= 5605 1
+ 1 5602
+ 5 5604
= 5608 8
= 5604 1
* 4963 1
+ 5611 5299
* 4982 5
+ 5613 1155
= 5614 1
+ 4964 5299
+ 4983 1155
= 5617 5003
spec 1774 1 1775
refl 5616
law 5620
subst 5618 5299 4965 5619 5621
+ 1 1155
= 5614 5623
= 5613 1
* 127 4965
* 232 461
= 5627 1
* 1 127
* 5629 232
* 4967 1
* 5 5299
= 5631 5632
spec 86 1 1289
spec 85 127 5634
spec 5633 232 5635
* 127 1
* 5637 232
* 232 5
* 5639 460
= 5640 1773
= 5299 4965
spec 66 127 1289
spec 5642 1 5643
refl 5638
law 5645
subst 5641 5637 5629 5644 5646
= 1 5640
* 5639 1
* 232 59
= 5649 5650
* 1155 1
* 460 59
= 5652 5653
all 5654
spec 86 127 1289
spec 5655 1 5656
spec 5651 232 5657
subst 5648 5638 5626 5658 5646
subst 5628 5638 5630 5647 5659
subst 5628 5630 4964 5636 5660
* 127 5299
* 232 1155
= 5663 5299
refl 5662
law 5665
subst 5664 5299 4965 5619 5666
* 4982 1
* 232 1772
= 5668 5669
spec 5655 232 5656
spec 5670 1 5671
subst 5625 5662 5626 5667 5672
subst 5625 5626 4964 5661 5673
refl 5612
law 5675
subst 5624 5611 4964 5674 5676
subst 5615 5616 5097 5622 5677
* 5093 1
+ 5668 1772
= 5679 5680
* 5254 1
* 5022 1
+ 5683 59
= 5682 5684
all 5685
spec 80 4963 1289
spec 5686 232 5687
spec 5681 1 5688
subst 5610 5612 5097 5678 5689
refl 5607
law 5691
subst 5609 5602 5097 5690 5692
+ 1 5604
= 5605 5694
spec 56 1 1289
refl 5603
law 5697
subst 5695 55 1 5696 5698
subst 5606 5607 5098 5693 5699
* 5094 1
+ 55 5679
= 5701 5702
spec 5306 5089 5307
spec 5703 1 5704
subst 5601 5603 5098 5700 5705
= 4953 64
subst 5707 3857 5090 5343 4956
subst 5598 5599 5098 5706 5708
refl 5595
law 5710
subst 5597 4699 5098 5709 5711
+ 1 4953
= 4961 5713
= 4949 1
= 4949 1734
= 4948 1
= 4948 70
refl 4942
law 5719
subst 5718 3857 5090 5343 5720
subst 5717 5124 4977 5170 5721
refl 4943
law 5723
subst 5716 4942 4977 5722 5724
subst 5715 5006 4970 5044 5725
+ 4943 4699
refl 5727
law 5728
subst 5714 4943 4970 5726 5729
subst 4962 5595 5359 5712 5730
subst 4962 5359 4973 5594 5731
subst 4962 4973 4936 5358 5732
subst 4951 4699 17 4960 5733
subst 4941 4943 460 4947 5734
mp 4937 4938 5735
intro 5736
mp 4934 1289 5737
intro 5738
gen 5739
mp 4928 1289 5740
intro 5741
dne 5742
mp 4925 1289 5743
intro 5744
gen 5745
mp 415 4920 5746
intro 5747
dne 5748
mp 858 4914 5749
intro 5750
intro 5751
intro 5752
gen 5753
gen 5754
gen 5755
gen 5756
gen 5757
mp 868 4907 5758
intro 5759
* 964 260
+ 112 5761
= 5762 1
* 1 1137
* 17 112
* 1 5765
* 112 112
* 17 5767
* 1 5768
+ 17 5765
+ 5 5770
+ 5769 5771
+ 5766 5772
+ 5764 5773
+ 64 5774
* 5 260
+ 5776 112
* 5777 230
+ 5778 17
= 1 5779
= 5779 1
+ 5769 5770
+ 5766 5782
+ 5764 5783
+ 64 5784
+ 5785 5
* 5 17
* 5 2137
* 112 127
* 5 5789
* 127 127
* 112 5791
* 5 5792
+ 112 5789
+ 5793 5794
+ 5790 5795
+ 5788 5796
+ 5787 5797
+ 5798 17
= 5799 1
+ 5784 5
+ 64 5801
+ 5797 17
+ 5787 5803
+ 5787 1
= 5804 5805
= 5803 1
+ 5783 5
+ 5764 5808
+ 5796 17
+ 5788 5810
+ 5788 1
= 5811 5812
= 5810 1
+ 5782 5
+ 5766 5815
+ 5795 17
+ 5790 5817
+ 5790 1
= 5818 5819
= 5817 1
+ 5770 5
+ 5769 5822
+ 5794 17
+ 5793 5824
+ 5793 1
= 5825 5826
= 5824 1
+ 5 5765
+ 17 5829
+ 112 25
+ 17 113
= 5831 5832
all 5556
spec 34 17 1289
spec 5834 5 5835
spec 5833 5765 5836
+ 5765 5
+ 17 5838
+ 5789 17
+ 112 5840
= 5841 113
+ 5789 1
+ 1 5789
= 5843 5844
spec 15 5765 1289
spec 5845 5 5846
refl 5839
law 5848
subst 5842 5838 5829 5847 5849
+ 5794 1
+ 112 5843
= 5851 5852
+ 3360 1
= 5854 5554
all 5855
spec 23 17 1289
spec 5856 5765 5857
spec 5853 5 5858
subst 5828 5839 5830 5850 5859
subst 5828 5830 5771 5837 5860
refl 5823
law 5862
subst 5827 5822 5771 5861 5863
+ 5795 1
+ 5793 5851
= 5865 5866
* 232 232
* 127 5868
* 17 5869
+ 5870 5
+ 5871 1
+ 5870 8
= 5872 5873
all 5874
spec 23 5769 1289
spec 5875 5770 5876
spec 5867 5 5877
subst 5821 5823 5772 5864 5878
refl 5816
law 5880
subst 5820 5815 5772 5879 5881
+ 5796 1
+ 5790 5865
= 5883 5884
* 17 4963
+ 5886 5
+ 5887 1
+ 5886 8
= 5888 5889
all 5890
spec 23 5766 1289
spec 5891 5782 5892
spec 5885 5 5893
subst 5814 5816 5773 5882 5894
refl 5809
law 5896
subst 5813 5808 5773 5895 5897
+ 5797 1
+ 5788 5883
= 5899 5900
* 17 1070
+ 5902 5
+ 5903 1
+ 5902 8
= 5904 5905
all 5906
spec 23 5764 1289
spec 5907 5783 5908
spec 5901 5 5909
subst 5807 5809 5774 5898 5910
refl 5802
law 5912
subst 5806 5801 5774 5911 5913
+ 5798 1
+ 5787 5899
= 5915 5916
+ 5838 1
+ 5765 8
= 5918 5919
all 5920
spec 23 64 1289
spec 5921 5784 5922
spec 5917 5 5923
subst 5800 5802 5775 5914 5924
= 5779 42
= 5778 1
+ 5766 17
+ 64 5928
* 5929 1697
+ 5790 112
+ 5787 5931
* 5932 5283
= 5933 1
+ 64 5764
+ 5935 5783
+ 5787 5788
+ 5937 1
+ 5787 5812
= 5938 5939
spec 5921 5764 5922
spec 5940 5783 5941
* 64 1697
* 5928 1697
+ 5943 5944
* 5787 5283
* 5931 5283
+ 5946 5947
= 5948 1
+ 5935 5944
+ 5937 5947
= 5951 5938
= 5947 1
+ 5766 5769
+ 5954 5770
+ 5790 5793
+ 5956 1
+ 5790 5826
= 5957 5958
spec 5891 5769 5892
spec 5959 5770 5960
* 5766 1697
* 17 1697
+ 5962 5963
* 5790 5283
* 112 5283
+ 5965 5966
= 5967 1
+ 5954 5963
+ 5956 5966
= 5970 5957
= 5966 1
+ 5137 5765
* 112 51
+ 5974 5789
= 5975 5844
spec 53 17 1289
refl 5973
law 5978
subst 5976 5137 17 5977 5979
* 112 216
+ 5974 698
= 5981 5982
* 127 8
+ 269 5637
= 5984 5985
all 5986
spec 74 17 1289
spec 5987 51 5988
spec 5983 112 5989
subst 5972 5973 5770 5980 5990
refl 5969
law 5992
subst 5971 5963 5770 5991 5993
+ 1 5966
= 5967 5995
= 5965 1
* 5766 51
* 5766 112
+ 5998 5999
* 5790 51
* 5790 127
+ 6001 6002
= 6003 1
+ 5766 5999
+ 5790 6002
= 6006 5819
= 6002 1
* 5765 112
* 1 6009
* 5789 127
* 5 6011
= 6012 59
* 5789 1
* 112 5637
= 6014 6015
* 269 1
* 127 59
= 6017 6018
all 6019
spec 86 17 1289
spec 6020 112 6021
spec 6016 112 6022
refl 6010
law 6024
subst 6013 6009 5768 6023 6025
* 5790 1
* 5 6014
= 6027 6028
spec 85 5765 5634
spec 6029 112 6030
subst 6008 6010 5769 6026 6031
refl 6005
law 6033
subst 6007 5999 5769 6032 6034
+ 1 6002
= 6003 6036
spec 53 5766 1289
refl 6000
law 6039
subst 6037 5998 5766 6038 6040
subst 6004 6005 5954 6035 6041
* 5790 216
+ 6001 6027
= 6043 6044
* 5886 8
* 5886 5
* 5886 1
+ 6047 6048
= 6046 6049
all 6050
spec 74 5766 1289
spec 6051 51 6052
spec 6045 112 6053
subst 5997 6000 5954 6042 6054
refl 5964
law 6056
subst 5996 5962 5954 6055 6057
subst 5968 5969 5955 5994 6058
* 5931 1
+ 6027 698
= 6060 6061
* 5887 1
+ 6048 59
= 6063 6064
all 6065
spec 80 5766 1289
spec 6066 17 6067
spec 6062 1697 6068
subst 5953 5964 5955 6059 6069
subst 5953 5955 5783 5961 6070
refl 5950
law 6072
subst 5952 5944 5783 6071 6073
+ 1 5947
= 5948 6075
= 5946 1
* 64 51
* 64 112
+ 6078 6079
* 5787 51
* 5787 127
+ 6081 6082
= 6083 1
+ 64 6079
+ 5787 6082
= 6086 5805
* 5787 1
* 5 70
= 6088 6089
spec 85 5 5634
spec 6090 112 6091
refl 6085
law 6093
subst 6087 6079 5764 6092 6094
+ 1 6082
= 6083 6096
spec 53 64 1289
refl 6080
law 6099
subst 6097 6078 64 6098 6100
subst 6084 6085 5935 6095 6101
* 5787 216
+ 6081 6088
= 6103 6104
* 5765 8
* 5765 5
* 5765 1
+ 6107 6108
= 6106 6109
all 6110
spec 74 64 1289
spec 6111 51 6112
spec 6105 112 6113
subst 6077 6080 5935 6102 6114
refl 5945
law 6116
subst 6076 5943 5935 6115 6117
subst 5949 5950 5936 6074 6118
* 5932 1
+ 6088 6060
= 6120 6121
* 5838 1
+ 6108 59
= 6123 6124
all 6125
spec 80 64 1289
spec 6126 5928 6127
spec 6122 1697 6128
subst 5934 5945 5936 6119 6129
subst 5934 5936 5785 5942 6130
* 5929 253
* 5932 230
= 6133 6120
refl 6132
law 6135
subst 6134 253 1697 1757 6136
* 1 230
= 5778 6138
= 5777 1
+ 64 5766
+ 6141 17
+ 5787 5790
+ 6143 1
+ 5787 5819
= 6144 6145
spec 5921 5766 5922
spec 6146 17 6147
= 5777 3546
= 5776 1
* 1 5829
* 5 25
+ 5787 59
= 6152 6153
spec 73 5 5188
spec 6154 5765 6155
= 5776 59
= 260 1
= 260 42
= 5637 5629
spec 66 112 1289
spec 6160 17 6161
refl 837
law 6163
subst 6159 299 5765 6162 6164
subst 6158 5838 5829 5847 6165
refl 840
law 6167
subst 6157 837 5829 6166 6168
subst 6150 6151 6141 6156 6169
refl 841
law 6171
subst 6149 840 6141 6170 6172
subst 6140 6142 5929 6148 6173
refl 842
law 6175
subst 6139 841 5929 6174 6176
subst 5927 6132 5930 6137 6177
subst 5927 5930 5785 6131 6178
refl 843
law 6180
subst 5926 842 5785 6179 6181
subst 5781 5786 5775 5925 6182
subst 5780 843 5775 6183 6181
+ 5769 5829
+ 5766 6185
+ 5764 6186
+ 64 6187
+ 17 6188
+ 17 5789
+ 5793 6190
+ 5790 6191
+ 5788 6192
+ 5787 6193
+ 112 6194
= 6195 1
+ 17 6187
+ 64 6197
+ 112 6193
+ 5787 6199
= 6200 5805
= 6199 1
+ 17 6186
+ 5764 6203
+ 112 6192
+ 5788 6205
= 6206 5812
= 6205 1
+ 17 6185
+ 5766 6209
+ 112 6191
+ 5790 6211
= 6212 5819
= 6211 1
+ 5769 5830
+ 112 6190
+ 5793 6216
= 6217 5826
refl 6215
law 6219
subst 6218 5830 5771 5837 6220
+ 112 5826
+ 5793 113
= 6222 6223
spec 5834 5769 5835
spec 6224 5829 6225
subst 6214 6215 5772 6221 6226
refl 6210
law 6228
subst 6213 6209 5772 6227 6229
+ 112 5819
+ 5790 113
= 6231 6232
spec 5834 5766 5835
spec 6233 6185 6234
subst 6208 6210 5773 6230 6235
refl 6204
law 6237
subst 6207 6203 5773 6236 6238
+ 112 5812
+ 5788 113
= 6240 6241
spec 5834 5764 5835
spec 6242 6186 6243
subst 6202 6204 5774 6239 6244
refl 6198
law 6246
subst 6201 6197 5774 6245 6247
+ 112 5805
+ 5787 113
= 6249 6250
spec 5834 64 5835
spec 6251 6187 6252
subst 6196 6198 5775 6248 6253
= 5762 113
= 5761 1
+ 1 644
+ 51 6257
* 6258 5829
* 5 127
+ 5 6260
+ 51 6261
* 6262 6190
= 6263 1
+ 5764 5954
+ 64 6265
+ 5829 6266
+ 5788 5956
+ 5787 6268
+ 6190 6269
= 6270 1
+ 5769 5765
+ 5766 6272
+ 5764 6273
+ 64 6274
+ 5 6275
+ 5793 5789
+ 5790 6277
+ 5788 6278
+ 5787 6279
+ 17 6280
= 6281 1
+ 5 6274
+ 64 6283
+ 17 6279
+ 5787 6285
= 6286 5805
= 6285 1
+ 5 6273
+ 5764 6289
+ 17 6278
+ 5788 6291
= 6292 5812
= 6291 1
+ 5 6272
+ 5766 6295
+ 17 6277
+ 5790 6297
= 6298 5819
+ 17 5826
+ 5793 25
= 6300 6301
spec 5390 5769 5391
spec 6302 5765 6303
refl 6296
law 6305
subst 6299 6295 6185 6304 6306
+ 17 5819
+ 5790 25
= 6308 6309
spec 5390 5766 5391
spec 6310 6272 6311
subst 6294 6296 6186 6307 6312
refl 6290
law 6314
subst 6293 6289 6186 6313 6315
+ 17 5812
+ 5788 25
= 6317 6318
spec 5390 5764 5391
spec 6319 6273 6320
subst 6288 6290 6187 6316 6321
refl 6284
law 6323
subst 6287 6283 6187 6322 6324
+ 17 5805
+ 5787 25
= 6326 6327
spec 5390 64 5391
spec 6328 6274 6329
subst 6282 6284 6188 6325 6330
+ 5765 6266
+ 5 6332
+ 5789 6269
+ 17 6334
= 6335 25
= 6334 1
+ 5765 6265
+ 64 6338
+ 5789 6268
+ 5787 6340
= 6341 5805
= 6340 1
+ 5765 5954
+ 5764 6344
+ 5789 5956
+ 5788 6346
= 6347 5812
= 6346 1
+ 5765 5769
+ 5766 6350
+ 5789 5793
+ 5790 6352
= 6353 5819
spec 5845 5769 5846
refl 6351
law 6356
subst 6354 6350 6272 6355 6357
+ 5789 5819
+ 5790 5843
= 6359 6360
+ 4963 8
+ 4963 1
+ 5 6363
= 6362 6364
all 6365
spec 34 5765 1289
spec 6366 5766 6367
spec 6361 5769 6368
subst 6349 6351 6273 6358 6369
refl 6345
law 6371
subst 6348 6344 6273 6370 6372
+ 5789 5812
+ 5788 5843
= 6374 6375
spec 6366 5764 6367
spec 6376 5954 6377
subst 6343 6345 6274 6373 6378
refl 6339
law 6380
subst 6342 6338 6274 6379 6381
+ 5789 5805
+ 5787 5843
= 6383 6384
spec 6366 64 6367
spec 6385 6265 6386
subst 6337 6339 6275 6382 6387
refl 6333
law 6389
subst 6336 6332 6275 6388 6390
+ 6190 1
+ 17 5843
= 6392 6393
spec 5040 5765 5041
spec 6394 6266 6395
subst 6271 6333 6276 6391 6396
subst 6271 6276 6188 6331 6397
* 51 5829
* 6257 5829
+ 6399 6400
* 51 6190
* 6261 6190
+ 6402 6403
= 6404 1
+ 5829 6400
+ 6190 6403
= 6407 6392
= 6403 1
+ 5764 5769
+ 6141 6410
+ 5788 5793
+ 6143 6412
= 6413 1
+ 5766 6410
+ 64 6415
+ 5790 6412
+ 5787 6417
= 6418 5805
+ 5790 5812
+ 5788 5819
= 6420 6421
+ 5886 1
+ 5 6423
= 5889 6424
all 6425
spec 34 5766 1289
spec 6426 5764 6427
spec 6422 5769 6428
refl 6416
law 6430
subst 6419 6415 6265 6429 6431
spec 6146 6410 6147
subst 6414 6416 6266 6432 6433
* 644 5829
+ 6151 6435
* 5 6190
* 6260 6190
+ 6437 6438
= 6439 1
+ 6141 6435
+ 6143 6438
= 6442 6144
= 6438 1
* 644 5
* 644 5765
+ 6445 6446
* 6260 17
* 6260 5789
+ 6448 6449
= 6450 1
+ 5764 6446
+ 5788 6449
= 6453 5812
= 6449 1
* 112 5765
* 1 6456
* 127 5789
* 5 6458
= 6459 59
= 6458 1
* 299 112
* 259 127
= 6463 5629
refl 6462
law 6465
subst 6464 299 5765 6162 6466
= 1 6463
* 259 1
* 127 698
= 6469 6470
all 5651
spec 86 112 1289
spec 6472 17 6473
spec 6471 112 6474
subst 6468 6462 6456 6475 6466
subst 6461 6462 6009 6467 6476
subst 6461 6009 5768 6023 6477
refl 6457
law 6479
subst 6460 6456 5768 6478 6480
* 6260 1
* 5 5637
= 6482 6483
spec 85 112 5634
spec 6484 5765 6485
subst 6455 6457 5769 6481 6486
refl 6452
law 6488
subst 6454 6446 5769 6487 6489
+ 1 6449
= 6450 6491
= 6448 1
* 1 148
* 5 146
= 6495 59
spec 6160 5 6161
refl 6494
law 6498
subst 6496 148 1137 6497 6499
spec 6484 5 6485
subst 6493 6494 5764 6500 6501
refl 6447
law 6503
subst 6492 6445 5764 6502 6504
subst 6451 6452 6410 6490 6505
* 6260 25
+ 6448 6482
= 6507 6508
* 1337 8
* 1337 5
* 1337 1
+ 6511 6512
= 6510 6513
all 6514
spec 74 644 1289
spec 6515 5 6516
spec 6509 5765 6517
subst 6444 6447 6410 6506 6518
refl 6441
law 6520
subst 6443 6435 6410 6519 6521
+ 1 6438
= 6439 6523
refl 6436
law 6525
subst 6524 6151 6141 6156 6526
subst 6440 6441 6411 6522 6527
* 6261 1
+ 59 6482
= 6529 6530
spec 79 644 5214
spec 6531 5829 6532
subst 6409 6436 6411 6528 6533
subst 6409 6411 6266 6434 6534
refl 6406
law 6536
subst 6408 6400 6266 6535 6537
+ 1 6403
= 6404 6539
= 6402 1
* 51 5765
+ 441 6542
* 51 5789
+ 2302 6544
= 6545 1
+ 5 6542
+ 17 6544
= 6548 25
spec 56 5765 1289
refl 6547
law 6551
subst 6549 6542 5765 6550 6552
+ 1 6544
= 6545 6554
spec 56 5 1289
refl 6543
law 6557
subst 6555 441 5 6556 6558
subst 6546 6547 5829 6553 6559
* 51 25
+ 2302 55
= 6561 6562
* 51 8
+ 441 55
= 6564 6565
all 6566
spec 74 51 1289
spec 6567 5 6568
spec 6563 5765 6569
subst 6541 6543 5829 6560 6570
refl 6401
law 6572
subst 6540 6399 5829 6571 6573
subst 6405 6406 6267 6538 6574
* 6262 1
+ 55 6529
= 6576 6577
spec 5306 6257 5307
spec 6578 5829 6579
subst 6264 6401 6267 6575 6580
subst 6264 6267 6188 6398 6581
* 6258 837
* 6262 260
= 6584 6576
refl 6583
law 6586
subst 6585 837 5829 6166 6587
* 1 260
= 5761 6589
= 964 1
+ 6257 51
+ 6261 51
= 6593 1
+ 51 644
+ 1 6595
+ 5 216
+ 51 8
= 6597 6598
spec 34 1 1289
spec 33 51 6600
spec 6599 644 6601
+ 644 51
+ 1 6603
+ 6260 51
+ 5 6605
= 6606 8
+ 6260 1
+ 1 6260
= 6608 6609
spec 15 644 1289
spec 6610 51 6611
refl 6604
law 6613
subst 6607 6603 6595 6612 6614
+ 6261 1
+ 5 6608
= 6616 6617
spec 22 644 5083
spec 6618 51 6619
subst 6594 6604 6596 6615 6620
subst 6594 6596 6258 6602 6621
s 6257
= 1 6593
+ 6257 0
s 6625
+ 6261 0
s 6627
= 6628 193
add0 6257
law 6630
refl 6626
law 6632
subst 6629 6625 6257 6631 6633
addS 6257 0
law 6635
subst 6594 6626 6623 6634 6636
refl 6592
law 6638
subst 6624 6592 6623 6637 6639
= 964 193
= 238 1
* 1697 1
* 5283 5
= 6644 1
+ 55 698
+ 441 269
= 6647 1
+ 1 698
+ 5 269
= 6650 8
spec 6160 1 6161
refl 6649
law 6653
subst 6651 698 644 6652 6654
+ 1 269
= 6647 6656
refl 6646
law 6658
subst 6657 55 1 5696 6659
subst 6648 6649 6257 6655 6660
* 5283 1
+ 55 5637
= 6662 6663
spec 5306 112 5307
spec 6664 1 6665
subst 6645 6646 6257 6661 6666
= 238 64
refl 349
law 6669
subst 6668 253 1697 1757 6670
subst 6642 6643 6257 6667 6671
refl 836
law 6673
subst 6641 349 6257 6672 6674
subst 6591 6623 6592 6640 6675
subst 6591 6592 6258 6622 6676
refl 838
law 6678
subst 6590 836 6258 6677 6679
subst 6256 6583 6259 6588 6680
subst 6256 6259 6188 6582 6681
refl 839
law 6683
subst 6255 838 6188 6682 6684
subst 5763 6189 5775 6254 6685
subst 5763 5775 843 6184 6686
gen 6687
gen 6688
gen 6689
gen 6690
mp 848 5760 6691
intro 6692
imp 334 4472
all 6694
imp 6695 89
all 6696
imp 6697 89
imp 204 6698
all 6699
spec 6699 1 1289
spec 92 1 1289
mp 92 6701 6702
intro 6703
imp 361 4472
all 6705
imp 6706 89
all 6707
imp 6708 89
imp 226 6709
imp 6699 6710
all 6711
= 7 0
imp 6713 89
all 6714
imp 6715 89
imp 6716 826
all 6717
imp 6718 89
all 6719
imp 6720 89
imp 97 6721
ind 6699
* 6 112
s 6724
* 6725 1
* 377 0
s 6727
= 6726 6728
imp 6729 89
all 6730
imp 6731 89
imp 6716 6732
all 6733
spec 6719 0 1289
spec 181 1 1289
imp 97 186
imp 459 6737
= 254 17
imp 6739 89
all 6740
imp 6741 89
imp 108 2394
imp 6742 6743
all 6744
spec 125 193 1289
spec 6745 0 6746
spec 6738 1 6747
mp 6716 6748 1289
spec 97 1 1289
mp 97 6749 6750
mp 180 6736 6751
intro 6752
dne 6753
intro 6754
gen 6755
mp 6734 6735 6756
intro 6757
intro 6758
mp 6722 6723 6759
spec 4408 5 4409
mp 102 6761 4411
mp 226 6762 1289
mp 204 1289 6763
= 7 230
imp 6765 89
all 6766
imp 6767 89
* 3888 17
s 6769
= 4482 6770
imp 6771 89
all 6772
imp 6773 89
imp 6768 6774
all 6775
imp 6776 89
all 6777
imp 6778 89
* 782 5
= 6780 4700
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
= 113 112
imp 6787 89
all 6788
imp 6789 89
* 888 5
= 6791 4712
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 298 6798
imp 4638 6799
imp 3886 6800
imp 1701 6801
imp 3430 3932
imp 220 6803
all 6804
* 983 5
s 4738
= 6806 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 226 6814
imp 4013 6815
imp 6805 6816
imp 1150 6817
all 6818
= 59 597
imp 6820 89
all 6821
imp 6822 89
imp 766 6823
imp 220 6824
all 6825
* 1015 5
* 3127 1
s 6828
= 6827 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 226 6836
imp 777 6837
imp 6826 6838
imp 1188 6839
all 6840
all 6841
spec 798 112 1289
spec 6842 17 6843
spec 6819 17 6844
spec 6802 5 6845
mp 762 6846 1289
mp 773 6847 1289
spec 92 17 1289
mp 6790 6848 6849
mp 1037 6850 1289
= 7 233
imp 6852 89
all 6853
imp 6854 89
* 4843 17
s 6856
= 4875 6857
imp 6858 89
all 6859
imp 6860 89
imp 6855 6861
all 6862
imp 6863 89
all 6864
imp 6865 89
= 7 540
imp 6867 89
all 6868
imp 6869 89
* 4157 1
* 4188 17
s 6872
= 6871 6873
imp 6874 89
all 6875
imp 6876 89
imp 6870 6877
all 6878
imp 6879 89
all 6880
imp 6881 89
* 127 6857
+ 6883 17
* 4843 6884
s 6885
= 4875 6886
imp 6887 89
all 6888
imp 6889 89
imp 6855 6890
all 6891
* 17 4700
+ 6893 1
spec 6880 6894 1289
* 1015 1
= 6896 5
imp 6897 89
all 6898
imp 6899 89
s 4953
* 4536 6901
* 112 6901
+ 6903 5
* 3888 6904
s 6905
= 1 6886
* 4843 1
s 6908
* 127 6909
+ 6910 1
* 4843 6911
s 6912
* 4845 6909
= 6913 6914
* 4188 1
s 6916
* 5 6917
+ 6918 1
* 4188 6919
s 6920
* 4188 5
s 6922
* 6923 6917
= 6921 6924
all 6925
spec 809 3888 1289
spec 6926 112 6927
spec 6915 5 6928
refl 6906
law 6930
subst 6907 6906 6902 6929 6931
= 1 127
imp 6933 89
* 4845 6857
= 4875 6935
imp 6936 89
all 6937
imp 6938 89
* 4188 232
s 6940
= 6896 6941
imp 6942 89
all 6943
imp 6944 89
* 6941 5
= 6896 6946
imp 6947 89
all 6948
imp 6949 89
imp 6945 6950
= 4795 17
imp 6952 89
all 6953
imp 6954 89
= 4795 69
imp 6956 89
all 6957
imp 6958 89
imp 6955 6959
all 6960
* 193 460
s 6962
spec 709 6963 1289
spec 6961 4536 6964
spec 6951 6901 6965
= 6871 6941
imp 6967 89
all 6968
imp 6969 89
imp 4872 6970
spec 6971 1 1289
spec 210 1 1289
spec 209 127 6973
spec 712 1 1289
spec 711 127 6975
mp 6855 6976 1289
mp 3278 6974 6977
mp 6934 6978 1289
mp 268 6972 6979
mp 4879 6966 6980
mp 6939 1289 6981
intro 6982
* 4188 112
s 6984
* 6941 6985
= 6871 6986
imp 6987 89
all 6988
imp 6989 89
= 1 5
refl 1
law 6992
subst 6991 1 127 1289 6993
* 540 597
s 6995
* 6996 1
= 6997 5
imp 6998 89
all 6999
imp 7000 89
* 6901 4536
= 1 6935
* 4845 1
* 1 4845
= 7004 7005
spec 66 4536 1289
spec 7006 6901 7007
refl 6902
law 7009
subst 7003 6902 7002 7008 7010
* 3097 1
= 7012 6857
imp 7013 89
all 7014
imp 7015 89
= 6997 6985
imp 7017 89
all 7018
imp 7019 89
* 6985 5
= 6997 7021
imp 7022 89
all 7023
imp 7024 89
imp 7020 7025
* 1101 1020
s 7027
* 7028 1
= 7029 17
imp 7030 89
all 7031
imp 7032 89
= 7029 69
imp 7034 89
all 7035
imp 7036 89
imp 7033 7037
all 7038
spec 709 3068 1289
spec 7039 6901 7040
spec 7026 4536 7041
* 3068 17
= 7043 6901
spec 7014 17 1289
mp 7044 7045 1289
intro 7046
mp 7016 7042 7047
subst 7001 7002 6902 7011 7048
subst 6990 127 1 6994 7049
mp 6939 1289 7050
intro 7051
mp 6934 6983 7052
intro 7053
dne 7054
subst 6900 6902 6906 6932 7055
intro 7056
gen 7057
mp 6892 6895 7058
intro 7059
mp 6882 1289 7060
intro 7061
gen 7062
mp 6783 1289 7063
intro 7064
dne 7065
mp 6866 1289 7066
intro 7067
gen 7068
mp 6786 6851 7069
intro 7070
dne 7071
mp 6779 1289 7072
intro 7073
gen 7074
mp 6697 6764 7075
intro 7076
dne 7077
intro 7078
intro 7079
gen 7080
mp 6712 6760 7081
mp 6700 6704 7082
intro 7083
intro 7084
gen 7085
gen 7086
mp 835 6693 7087
intro 7088
s 148
* 17 7090
+ 7091 5
* 112 7092
s 7093
= 7094 1
* 17 17
* 5 7096
* 1 7097
* 1 17
+ 7099 5787
+ 7098 7100
+ 51 7101
s 299
* 7103 7090
= 1 7104
= 7104 1
+ 51 5787
+ 51 7099
* 7107 7108
+ 51 5765
+ 51 1137
* 7110 7111
= 7112 1
+ 7098 5787
+ 7108 7114
* 5 5768
+ 7116 5765
+ 7111 7117
= 7118 1
+ 7099 7114
+ 51 7120
+ 1137 7117
+ 51 7122
= 7123 216
+ 7116 1
+ 1137 7125
+ 1137 1
+ 7116 7127
= 7126 7128
+ 2137 8
+ 2137 1
+ 5 7131
= 7130 7132
all 7133
spec 34 7099 1289
spec 7134 7098 7135
spec 7129 5787 7136
refl 7121
law 7138
subst 7124 7120 7101 7137 7139
+ 7111 1
+ 51 7127
= 7141 7142
+ 5302 1
= 7144 6598
all 7145
spec 23 51 1289
spec 7146 7099 7147
spec 7143 7114 7148
subst 7119 7121 7102 7140 7149
* 51 7108
* 5787 7108
+ 7151 7152
* 51 7111
* 5765 7111
+ 7154 7155
= 7156 1
+ 7108 7152
+ 7111 7155
= 7159 7141
= 7155 1
+ 5787 7098
+ 5765 1
+ 1 5765
= 7163 7164
spec 15 5787 1289
spec 7165 7098 7166
* 5787 7099
+ 6081 7168
* 5765 51
* 5765 1137
+ 7170 7171
= 7172 1
+ 5787 7168
+ 5765 7171
= 7175 7163
= 7171 1
* 1 7096
* 5 7178
* 5 5767
* 17 7180
= 7181 1
* 64 7096
spec 6090 7096 6091
* 59 7096
* 69 5767
* 1 5767
= 7186 7187
= 70 7099
spec 66 5 1289
spec 7189 1 7190
refl 7185
law 7192
subst 7188 59 64 7191 7193
= 1 7186
* 148 1
* 112 59
= 7196 7197
all 7198
spec 86 5 1289
spec 7199 1 7200
spec 84 7096 7201
subst 7195 7185 7179 7202 7193
subst 7182 7185 7183 7194 7203
subst 7182 7183 7098 7184 7204
* 17 7099
* 5 7206
* 112 1137
* 17 7208
= 7209 70
= 7208 1
* 7099 17
* 1137 1
* 5 698
= 7213 7214
spec 85 17 5634
spec 7215 17 7216
* 70 17
* 148 112
= 7219 644
= 698 644
spec 66 17 1289
spec 7221 1 7222
refl 7218
law 7224
subst 7220 70 7099 7223 7225
= 1 7219
spec 6020 1 6021
spec 7198 17 7228
subst 7227 7218 7206 7229 7225
subst 7211 7218 7212 7226 7230
subst 7211 7212 7178 7217 7231
refl 7207
law 7233
subst 7210 7206 7178 7232 7234
* 17 698
= 6108 7236
spec 7199 17 7200
spec 7237 7099 7238
subst 7177 7207 7179 7235 7239
subst 7177 7179 7098 7205 7240
refl 7174
law 7242
subst 7176 7168 7098 7241 7243
+ 1 7171
= 7172 7245
spec 53 5787 1289
refl 7169
law 7248
subst 7246 6081 5787 7247 7249
subst 7173 7174 7162 7244 7250
* 5765 216
+ 7170 6108
= 7252 7253
* 5789 8
* 5789 5
+ 7256 6014
= 7255 7257
all 7258
spec 74 5787 1289
spec 7259 51 7260
spec 7254 7099 7261
subst 7161 7169 7162 7251 7262
subst 7161 7162 7114 7167 7263
refl 7158
law 7265
subst 7160 7152 7114 7264 7266
+ 1 7155
= 7156 7268
= 7154 1
* 51 51
* 51 7099
+ 7271 7272
* 51 1137
+ 7271 7274
= 7275 1
+ 51 7272
+ 51 7274
= 7278 216
spec 56 7099 1289
refl 7277
law 7281
subst 7279 7272 7099 7280 7282
+ 1 7274
= 7275 7284
spec 56 51 1289
refl 7273
law 7287
subst 7285 7271 51 7286 7288
subst 7276 7277 7108 7283 7289
* 51 216
+ 7271 55
= 7291 7292
spec 6567 51 6568
spec 7293 7099 7294
subst 7270 7273 7108 7290 7295
refl 7153
law 7297
subst 7269 7151 7108 7296 7298
subst 7157 7158 7115 7267 7299
* 7110 1
+ 55 6108
= 7301 7302
spec 5306 5787 5307
spec 7303 7108 7304
subst 7113 7153 7115 7300 7305
subst 7113 7115 7102 7150 7306
* 7107 800
* 7110 7090
= 7309 7301
= 7090 1
+ 7099 51
+ 1 1137
= 7127 7313
spec 15 7099 1289
spec 7314 51 7315
s 7099
+ 1137 51
= 1 7318
= 7318 1
+ 7099 0
s 7321
+ 1137 0
s 7323
= 7324 193
add0 7099
law 7326
refl 7322
law 7328
subst 7325 7321 7099 7327 7329
addS 7099 0
law 7331
subst 7320 7322 7317 7330 7332
refl 7312
law 7334
subst 7319 7312 7317 7333 7335
= 7090 193
refl 800
law 7338
subst 7337 70 7099 7223 7339
subst 7311 7317 7312 7336 7340
subst 7311 7312 7108 7316 7341
refl 7308
law 7343
subst 7310 800 7108 7342 7344
* 1 7090
= 7104 7346
= 7103 1
+ 5787 51
spec 7165 51 7166
s 5787
+ 5765 51
= 1 7352
= 7352 1
+ 5787 0
s 7355
+ 5765 0
s 7357
= 7358 193
add0 5787
law 7360
refl 7356
law 7362
subst 7359 7355 5787 7361 7363
addS 5787 0
law 7365
subst 7354 7356 7351 7364 7366
refl 7349
law 7368
subst 7353 7349 7351 7367 7369
= 7103 193
spec 7221 5 7222
refl 805
law 7373
subst 7371 69 5787 7372 7374
subst 7348 7351 7349 7370 7375
subst 7348 7349 7107 7350 7376
refl 806
law 7378
subst 7347 805 7107 7377 7379
subst 7106 7308 7109 7345 7380
subst 7106 7109 7102 7307 7381
subst 7105 806 7102 7382 7379
+ 7101 51
+ 1137 5765
+ 7116 7385
+ 7386 51
= 7387 1
+ 51 7100
+ 7098 7389
+ 7116 216
+ 51 7125
= 7391 7392
* 17 5792
+ 7394 8
+ 7394 1
+ 5 7396
= 7395 7397
all 7398
spec 34 7098 1289
spec 7399 51 7400
spec 7393 7100 7401
+ 7100 51
+ 7098 7403
+ 7385 51
+ 7116 7405
= 7406 7125
= 7405 1
+ 7099 7107
+ 1137 216
= 7410 7142
spec 7134 51 7135
spec 7411 5787 7412
+ 7099 7349
+ 1137 7352
= 7415 7127
refl 7414
law 7417
subst 7416 7349 7107 7350 7418
+ 7385 1
+ 1137 7163
= 7420 7421
+ 2137 5
+ 7423 1
= 7424 7130
all 7425
spec 23 7099 1289
spec 7426 5787 7427
spec 7422 51 7428
subst 7408 7414 7409 7419 7429
subst 7408 7409 7389 7413 7430
refl 7404
law 7432
subst 7407 7403 7389 7431 7433
+ 7386 1
+ 7116 7420
= 7435 7436
+ 7394 5
+ 7438 1
= 7439 7395
all 7440
spec 23 7098 1289
spec 7441 7100 7442
spec 7437 51 7443
subst 7388 7404 7390 7434 7444
subst 7388 7390 7102 7402 7445
s 7101
= 1 7387
+ 7101 0
s 7449
+ 7386 0
s 7451
= 7452 193
add0 7101
law 7454
refl 7450
law 7456
subst 7453 7449 7101 7455 7457
addS 7101 0
law 7459
subst 7388 7450 7447 7458 7460
refl 7384
law 7462
subst 7448 7384 7447 7461 7463
= 7094 193
= 7093 1
* 1 5787
+ 7467 5
+ 1 7468
* 17 7469
* 5 5765
+ 7471 17
+ 5 7472
* 112 7473
= 7474 1
* 17 7468
+ 70 7476
* 112 7472
+ 148 7478
= 7479 1
+ 7099 7476
+ 1137 7478
= 7482 7127
= 7478 1
* 17 7467
+ 7485 69
* 112 7471
+ 7487 299
= 7488 1
+ 7098 69
+ 7116 299
= 7491 7125
refl 7490
law 7493
subst 7492 69 5787 7372 7494
+ 1 299
= 7488 7496
= 7487 1
* 17 5787
* 1 7499
* 5 6456
= 7501 59
= 6456 1
* 5787 17
spec 7237 17 7238
* 69 17
= 6462 644
refl 7506
law 7508
subst 7507 69 5787 7372 7509
= 1 6462
* 299 1
* 112 70
= 7512 7513
spec 6020 5 6021
spec 7514 17 7515
subst 7511 7506 7499 7516 7509
subst 7503 7506 7504 7510 7517
subst 7503 7504 7097 7505 7518
refl 7500
law 7520
subst 7502 7499 7097 7519 7521
* 7099 5787
spec 7215 5787 7216
* 70 5787
* 148 5765
= 7526 5766
refl 7525
law 7528
subst 7527 70 7099 7223 7529
= 1 7526
spec 7198 5787 7228
subst 7531 7525 7485 7532 7529
subst 7498 7525 7523 7530 7533
subst 7498 7523 7500 7524 7534
subst 7498 7500 7098 7522 7535
refl 7486
law 7537
subst 7497 7485 7098 7536 7538
subst 7489 7490 7114 7495 7539
+ 7471 1
* 112 7541
+ 7487 698
= 7542 7543
spec 5987 7467 5988
spec 7544 5 7545
subst 7484 7486 7114 7540 7546
refl 7481
law 7548
subst 7483 7476 7114 7547 7549
+ 1 7478
= 7479 7551
refl 7477
law 7553
subst 7552 70 7099 7223 7554
subst 7480 7481 7120 7550 7555
spec 5987 1 5988
spec 5150 7468 7557
subst 7475 7477 7120 7556 7558
subst 7475 7120 7101 7137 7559
= 7093 698
= 7092 1
+ 7468 1
+ 7472 5
= 7564 1
+ 7467 13
+ 7471 8
+ 5 7541
= 7567 7568
* 17 5789
+ 7570 8
+ 7570 1
+ 5 7572
= 7571 7573
all 7574
spec 34 7467 1289
spec 7575 1 7576
spec 7569 5 7577
+ 7467 8
+ 7471 18
= 7580 7541
refl 7579
law 7582
subst 7581 8 13 5348 7583
+ 7472 1
+ 7471 25
= 7585 7586
+ 7570 5
+ 7588 1
= 7589 7571
all 7590
spec 23 7467 1289
spec 7591 5 7592
spec 7587 1 7593
subst 7565 7579 7566 7584 7594
subst 7565 7566 7469 7578 7595
= 7092 13
= 7091 1
* 5 7108
* 17 7111
= 7600 1
+ 5 7467
spec 4445 7467 4446
* 5 7099
+ 5134 7604
* 17 1137
+ 5137 7606
= 7607 1
+ 5 7604
+ 17 7606
= 7610 25
= 7606 1
* 64 17
spec 6090 17 6091
* 59 17
* 69 112
= 7616 644
refl 7615
law 7618
subst 7617 59 64 7191 7619
= 1 7616
spec 84 17 7201
subst 7621 7615 7604 7622 7619
subst 7612 7615 7613 7620 7623
subst 7612 7613 7467 7614 7624
refl 7609
law 7626
subst 7611 7604 7467 7625 7627
+ 1 7606
= 7607 7629
refl 7605
law 7631
subst 7630 5134 5 5160 7632
subst 7608 7609 7602 7628 7633
spec 5167 7099 5168
subst 7601 7605 7602 7634 7635
subst 7601 7602 7468 7603 7636
= 7091 70
refl 801
law 7639
subst 7638 800 7108 7342 7640
subst 7598 7599 7468 7637 7641
refl 802
law 7643
subst 7597 801 7468 7642 7644
subst 7562 7563 7469 7596 7645
refl 803
law 7647
subst 7561 802 7469 7646 7648
subst 7466 7470 7101 7560 7649
refl 804
law 7651
subst 7465 803 7101 7650 7652
subst 7095 7447 7384 7464 7653
subst 7095 7384 7102 7446 7654
subst 7095 7102 806 7383 7655
gen 7656
gen 7657
gen 7658
mp 810 7089 7659
intro 7660
* 2409 5
* 3068 1
s 7663
= 7662 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
= 58 232
imp 7672 89
all 7673
spec 3885 193 1289
spec 515 1 1289
mp 515 7675 7676
= 113 127
imp 7678 89
all 7679
imp 7680 89
imp 934 186
imp 3724 7682
spec 6745 17 6746
spec 7683 112 7684
+ 193 5
= 7686 17
spec 332 5 1289
+ 6 17
= 7689 1
+ 51 13
+ 168 5
= 1 7692
= 7692 1
+ 51 17
+ 7695 5
= 7696 1
+ 51 18
= 7698 216
refl 6598
law 7700
subst 7699 8 13 5348 7701
+ 7695 1
+ 51 25
= 7703 7704
spec 7146 5 7147
spec 7705 1 7706
subst 7697 6598 7691 7702 7707
= 7692 13
= 168 1
+ 5 51
spec 4445 51 4446
+ 17 51
= 1 7713
= 7713 1
+ 5 0
s 7716
+ 17 0
s 7718
= 7719 193
add0 5
law 7721
refl 7717
law 7723
subst 7720 7716 5 7722 7724
addS 5 0
law 7726
subst 7715 7717 6 7725 7727
refl 7711
law 7729
subst 7714 7711 6 7728 7730
subst 7710 7711 5302 7712 7731
refl 7
law 7733
subst 7709 6 5302 7732 7734
subst 7694 7144 7691 7708 7735
subst 7693 7 7691 7736 7734
+ 216 5
spec 7146 1 7147
spec 7145 5 7739
= 7689 42
= 6 1
+ 1 51
spec 15 1 1289
spec 14 51 7744
= 1 7711
= 7711 1
s 1770
= 7717 193
add0 1
law 7750
refl 7748
law 7752
subst 7749 1770 1 7751 7753
addS 1 0
law 7755
subst 7747 7748 193 7754 7756
refl 7743
law 7758
subst 7746 7743 193 7757 7759
subst 7742 7743 216 7745 7760
refl 7686
law 7762
subst 7741 193 216 7761 7763
subst 7690 7738 7691 7740 7764
subst 7690 7691 7 7737 7765
subst 7690 7 17 1289 7766
mp 7687 7688 7767
intro 7768
mp 334 7685 7769
mp 7681 7770 1289
mp 298 7677 7771
* 4035 5
s 7012
= 7773 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
* 2409 1
* 2408 2408
* 2408 7783
s 7784
= 7782 7785
imp 7786 89
all 7787
= 216 2408
imp 7789 89
all 7790
imp 7791 89
spec 750 778 1289
= 216 238
imp 7794 89
all 7795
imp 7796 89
imp 220 7797
imp 4646 7798
spec 696 168 1289
spec 7799 232 7800
mp 4642 7801 4677
mp 1150 7802 1289
mp 7792 7793 7803
* 233 597
s 7805
* 7806 5
s 6997
= 7807 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
* 230 17
* 230 4034
* 7816 7817
+ 7818 5
* 4035 7819
= 7820 7774
imp 7821 89
all 7822
imp 7823 89
* 253 2408
* 1668 7825
+ 7826 1
spec 7813 7827 1289
* 2409 7827
* 3068 7826
s 7830
= 7829 7831
spec 7822 7826 1289
= 7820 1
* 2409 7826
+ 7835 7782
* 4035 7818
+ 7837 7773
= 7838 1
+ 7835 7785
* 4034 4034
* 4034 7841
s 7842
+ 7837 7843
= 7844 1
* 887 7826
s 7846
+ 7835 7847
* 2981 7818
s 7849
+ 7837 7850
= 7851 1
+ 2409 887
* 7853 7826
s 7854
+ 4035 2981
* 7856 7818
s 7857
* 1 7818
s 7859
= 7858 7860
= 1 3097
= 3097 1
+ 253 168
* 7864 460
s 7865
+ 230 253
* 7867 545
s 7868
= 7869 1
+ 2408 887
s 7871
= 1 7856
+ 4035 1
+ 4034 1
s 7875
= 7874 7876
spec 11 2408 1289
spec 7877 887 7878
refl 7853
law 7880
subst 7873 7853 7872 7879 7881
= 7869 193
* 7867 1
+ 241 349
= 7884 7885
+ 233 5
* 7887 1
* 233 1
+ 7889 59
= 7888 7890
all 7891
spec 80 253 1289
spec 7892 168 7893
spec 7886 460 7894
refl 7866
law 7896
subst 7883 7865 7871 7895 7897
subst 7870 7872 7853 7882 7898
* 1 545
s 7900
= 3097 7901
+ 253 17
s 7903
= 1 7867
addS 253 17
law 7906
refl 7864
law 7908
subst 7905 7864 7904 7907 7909
= 233 193
+ 230 112
= 1 7912
refl 7903
law 7914
subst 7913 7903 127 1289 7915
refl 230
law 7917
subst 7911 127 7903 7916 7918
subst 5313 7904 7864 7910 7919
refl 3068
law 7921
subst 7902 230 7864 7920 7922
subst 7863 7866 7853 7899 7923
subst 7862 3068 7853 7924 7922
refl 7855
law 7926
subst 7861 7853 3068 7925 7927
+ 7835 7846
s 7929
+ 7837 7849
s 7931
= 7932 193
= 1 7857
* 7856 1
* 4035 1
* 2981 1
+ 7936 7937
= 7935 7938
+ 7806 5
* 7940 1
* 7806 1
+ 7942 59
= 7941 7943
all 7944
spec 80 2409 1289
spec 7945 887 7946
spec 7939 7826 7947
refl 7854
law 7949
subst 7934 7854 7929 7948 7950
refl 7930
law 7952
subst 7933 7929 7854 7951 7953
addS 7835 7846
law 7955
subst 7852 7930 7855 7954 7956
subst 7852 7855 7831 7928 7957
+ 7837 193
= 7844 7959
= 1 7849
= 7849 1
* 168 1668
* 460 7825
* 7963 7964
* 545 7817
* 1 7966
= 7967 7842
* 253 7816
= 1 7969
= 7969 1
* 168 5
* 253 7972
* 253 17
* 230 7974
= 7975 241
refl 7973
law 7977
subst 7976 7972 460 1289 7978
+ 7471 1137
+ 5787 7980
+ 5 7981
= 1 7975
= 7975 1
+ 5 5787
* 1697 7985
* 5283 5770
= 7987 1
+ 7985 7980
+ 5770 1
+ 17 7163
= 7990 7991
spec 5040 5787 5041
spec 7992 7980 7993
* 51 7985
* 112 7985
+ 7995 7996
* 51 5770
* 127 5770
+ 7998 7999
= 8000 1
+ 7985 7996
+ 5770 7999
= 8003 7990
= 7999 1
+ 1137 7471
+ 1 2137
= 7131 8007
spec 15 1137 1289
spec 8008 7471 8009
* 112 5787
+ 148 8011
* 127 5765
+ 146 8013
= 8014 1
+ 1137 8011
+ 2137 8013
= 8017 7131
= 8013 1
* 5 299
* 17 259
= 8021 70
refl 8020
law 8023
subst 8022 299 5765 6162 8024
* 1137 17
* 2137 1
* 17 5637
= 8027 8028
spec 7199 112 7200
spec 8029 17 8030
* 148 17
* 146 112
= 8033 644
refl 8032
law 8035
subst 8034 148 1137 6497 8036
= 1 8033
* 146 1
* 127 70
= 8039 8040
spec 6472 5 6473
spec 8041 17 8042
subst 8038 8032 8011 8043 8036
subst 8019 8032 8026 8037 8044
subst 8019 8026 8020 8031 8045
subst 8019 8020 7471 8025 8046
refl 8016
law 8048
subst 8018 8011 7471 8047 8049
+ 1 8013
= 8014 8051
refl 8012
law 8053
subst 8052 148 1137 6497 8054
subst 8015 8016 8006 8050 8055
* 127 25
+ 146 5637
= 8057 8058
* 232 8
+ 5639 5299
= 8060 8061
all 8062
spec 74 112 1289
spec 8063 5 8064
spec 8059 5787 8065
subst 8005 8012 8006 8056 8066
subst 8005 8006 7980 8010 8067
refl 8002
law 8069
subst 8004 7996 7980 8068 8070
+ 1 7999
= 8000 8072
= 7998 1
* 51 5787
+ 441 8075
+ 2302 6542
= 8077 1
+ 5 8075
+ 17 6542
= 8080 25
spec 56 5787 1289
refl 8079
law 8083
subst 8081 8075 5787 8082 8084
+ 1 6542
= 8077 8086
refl 8076
law 8088
subst 8087 441 5 6556 8089
subst 8078 8079 7985 8085 8090
spec 6563 5787 6569
subst 8074 8076 7985 8091 8092
refl 7997
law 8094
subst 8073 7995 7985 8093 8095
subst 8001 8002 7989 8071 8096
spec 6664 7985 6665
subst 7988 7997 7989 8097 8098
subst 7988 7989 7982 7994 8099
* 1697 7972
* 5283 7974
= 8102 6662
= 7974 1
* 7695 5
* 1697 17
= 8106 1
+ 441 69
+ 2302 299
= 8109 1
+ 5 69
+ 17 299
= 8112 25
refl 8111
law 8114
subst 8113 69 5787 7372 8115
= 8109 7496
refl 8108
law 8118
subst 8117 441 5 6556 8119
subst 8110 8111 7985 8116 8120
= 6643 6646
spec 5306 17 5307
spec 8122 5 8123
subst 8107 8108 7985 8121 8124
= 7974 7099
= 253 1
spec 3547 51 3548
= 1 1733
= 1733 1
= 1742 193
add0 17
law 8132
refl 7719
law 8134
subst 8131 7718 17 8133 8135
addS 17 0
law 8137
subst 8130 7719 168 8136 8138
refl 7713
law 8140
subst 8129 7713 168 8139 8141
subst 8127 7713 7695 8128 8142
refl 7972
law 8144
subst 8126 168 7695 8143 8145
subst 8104 8105 7985 8125 8146
refl 8101
law 8148
subst 8103 7972 7985 8147 8149
* 1 7974
= 7975 8151
subst 8152 253 1697 1757 7978
subst 7984 8101 7986 8150 8153
subst 7984 7986 7982 8100 8154
subst 7983 7973 7982 8155 7978
+ 5 1137
* 7695 8157
+ 17 2137
* 1697 8159
= 8160 1
+ 5787 7471
+ 8157 8162
+ 5765 7570
+ 8159 8164
= 8165 1
+ 1137 8162
+ 5 8167
+ 2137 8164
+ 17 8169
= 8170 25
= 8169 1
+ 5787 8006
+ 2137 7570
+ 5765 8174
= 8175 7163
refl 8173
law 8177
subst 8176 8006 7980 8010 8178
+ 2137 7163
+ 5765 7131
= 8180 8181
+ 1070 8
+ 1070 1
+ 5 8184
= 8183 8185
all 8186
spec 34 1137 1289
spec 8187 5787 8188
spec 8182 7471 8189
subst 8172 8173 7981 8179 8190
refl 8168
law 8192
subst 8171 8167 7981 8191 8193
+ 8159 1
+ 17 7131
= 8195 8196
spec 5040 1137 5041
spec 8197 8162 8198
subst 8166 8168 7982 8194 8199
* 51 8157
* 17 8157
+ 8201 8202
* 51 8159
* 112 8159
+ 8204 8205
= 8206 1
+ 8157 8202
+ 8159 8205
= 8209 8195
= 8205 1
+ 69 7606
* 112 2137
+ 299 8213
= 8214 1
+ 5787 7606
+ 5765 8213
= 8217 7163
= 8213 1
* 5787 112
spec 7237 112 7238
* 299 127
= 8222 5629
refl 7616
law 8224
subst 8223 69 5787 7372 8225
= 1 8222
spec 7514 112 7515
subst 8227 7616 7606 8228 8225
subst 8219 7616 8220 8226 8229
subst 8219 8220 7471 8221 8230
refl 8216
law 8232
subst 8218 7606 7471 8231 8233
+ 1 8213
= 8214 8235
refl 8212
law 8237
subst 8236 69 5787 7372 8238
subst 8215 8216 8162 8234 8239
* 112 25
+ 299 698
= 8241 8242
spec 5987 5 5988
spec 8243 1137 8244
subst 8211 8212 8162 8240 8245
refl 8208
law 8247
subst 8210 8202 8162 8246 8248
+ 1 8205
= 8206 8250
= 8204 1
+ 441 7274
* 51 2137
+ 2302 8254
= 8255 1
+ 5 7274
+ 17 8254
= 8258 25
spec 56 1137 1289
refl 8257
law 8261
subst 8259 7274 1137 8260 8262
+ 1 8254
= 8255 8264
refl 8253
law 8266
subst 8265 441 5 6556 8267
subst 8256 8257 8157 8263 8268
spec 6563 1137 6569
subst 8252 8253 8157 8269 8270
refl 8203
law 8272
subst 8251 8201 8157 8271 8273
subst 8207 8208 8163 8249 8274
spec 8122 8157 8123
subst 8161 8203 8163 8275 8276
subst 8161 8163 7982 8200 8277
* 7695 1668
* 1697 7816
= 8280 6643
= 7816 1
* 1697 5
* 5283 17
= 8284 1
+ 441 148
+ 2302 146
= 8287 1
+ 5 148
+ 17 146
= 8290 25
refl 8289
law 8292
subst 8291 148 1137 6497 8293
+ 1 146
= 8287 8295
refl 8286
law 8297
subst 8296 441 5 6556 8298
subst 8288 8289 8157 8294 8299
spec 6664 5 6665
subst 8285 8286 8157 8300 8301
= 7816 7099
refl 1668
law 8304
subst 8303 253 1697 1757 8305
subst 8282 8283 8157 8302 8306
refl 8279
law 8308
subst 8281 1668 8157 8307 8309
* 1 7816
= 7969 8311
refl 7963
law 8313
subst 8312 168 7695 8143 8314
subst 7971 8279 8158 8310 8315
subst 7971 8158 7982 8278 8316
subst 7971 7982 7973 8156 8317
subst 7971 7973 2408 7979 8318
subst 7970 7963 2408 8319 8314
* 4034 1
= 8321 7842
= 1 7966
= 7966 1
* 460 253
* 8325 2408
* 545 230
* 8327 4034
* 1 4034
= 8328 8329
* 545 1
= 8331 7900
spec 66 460 1289
spec 8332 253 8333
refl 8326
law 8335
subst 8330 8325 2408 8334 8336
= 1 8328
* 8327 1
* 545 241
= 8339 8340
* 1247 1
* 597 59
= 8342 8343
all 8344
spec 86 460 1289
spec 8345 253 8346
spec 8341 2408 8347
subst 8338 8326 7964 8348 8336
subst 8324 8326 7783 8337 8349
refl 7964
law 8351
subst 8323 7964 7783 8350 8352
refl 7784
law 8354
subst 8322 7783 7964 8353 8355
subst 7968 2408 7963 8320 8356
* 7816 1
* 2981 8358
* 7969 8331
= 8359 8360
* 3027 59
* 597 1
* 238 8363
= 8362 8364
all 8365
* 233 17
* 8367 59
* 617 70
= 8368 8369
all 8370
all 8371
spec 757 168 1289
spec 8372 460 8373
spec 8366 1668 8374
spec 8361 7825 8375
subst 7962 7965 7784 8357 8376
refl 7846
law 8378
subst 7961 7846 7784 8377 8379
refl 7840
law 8381
subst 7960 7784 7846 8380 8382
subst 7845 7848 7831 7958 8383
+ 7837 1
= 7838 8385
refl 7836
law 8387
subst 8386 7782 7785 1289 8388
subst 7839 7840 7831 8384 8389
+ 7818 1
* 4035 8391
+ 7837 7936
= 8392 8393
* 7806 8
+ 7807 7942
= 8395 8396
all 8397
spec 74 2409 1289
spec 8398 7826 8399
spec 8394 1 8400
subst 7834 7836 7831 8390 8401
mp 7832 7833 8402
intro 8403
mp 7824 7828 8404
intro 8405
mp 7815 1289 8406
intro 8407
gen 8408
mp 7788 7804 8409
intro 8410
dne 8411
mp 7781 1289 8412
intro 8413
gen 8414
mp 7674 7772 8415
intro 8416
dne 8417
mp 7671 1289 8418
intro 8419
gen 8420
mp 225 1289 8421
intro 8422
dne 8423
intro 8424
intro 8425
intro 8426
intro 8427
gen 8428
gen 8429
gen 8430
gen 8431
mp 799 7661 8432
intro 8433
* 259 69
= 8435 1
* 112 83
* 112 69
* 127 8438
= 8439 1
* 112 6089
* 146 148
= 1 8442
spec 8041 70 8042
refl 753
law 8445
subst 8443 753 8441 8444 8446
= 8439 5637
= 8438 1
* 17 148
= 1 8450
= 8450 1
= 8450 70
refl 6089
law 8454
subst 8453 70 7099 7223 8455
subst 8452 7604 7467 7625 8456
subst 8451 6089 7467 8457 8455
* 17 64
= 8011 1
* 1 69
= 8020 59
refl 8461
law 8463
subst 8462 69 5787 7372 8464
* 7099 5
spec 7215 5 7216
* 70 5
= 8032 7099
refl 8468
law 8470
subst 8469 70 7099 7223 8471
= 1 8032
spec 7198 5 7228
subst 8473 8468 8459 8474 8471
subst 8460 8468 8466 8472 8475
subst 8460 8466 8461 8467 8476
subst 8460 8461 7467 8465 8477
= 8438 698
refl 83
law 8480
subst 8479 59 64 7191 8481
subst 8449 8459 7467 8478 8482
subst 8449 7467 6089 8458 8483
refl 8437
law 8485
subst 8448 83 6089 8484 8486
subst 8440 8441 753 8447 8487
spec 6471 59 6474
subst 8436 8437 753 8488 8489
gen 8490
gen 8491
gen 8492
gen 8493
mp 758 8434 8494
intro 8495
spec 221 1 1289
mp 220 8497 1289
* 168 1
* 17 7096
s 8500
= 8499 8501
imp 8502 89
all 8503
imp 8504 89
s 59
* 6 8506
= 8507 745
spec 8503 8506 1289
s 64
* 193 8510
* 1 1
* 1 8512
s 8513
= 8511 8514
subst 1338 5 193 1289 1765
* 6 5
s 8517
* 2655 8518
= 8519 1
+ 8512 8513
+ 8512 8521
+ 8512 8522
+ 1 8523
+ 1 8524
+ 1 8525
+ 51 8526
+ 51 8527
* 193 193
* 193 8529
s 8530
* 6 6
* 6 8532
s 8533
= 1 8534
= 8534 1
+ 8527 51
+ 743 744
+ 743 8538
+ 743 8539
+ 5 8540
+ 5 8541
+ 5 8542
+ 51 8543
+ 8544 51
= 8545 1
+ 8526 51
+ 51 8547
+ 8543 51
+ 51 8549
= 8550 216
= 8549 1
+ 51 8525
+ 1 8553
spec 6599 8525 6601
+ 8525 51
+ 1 8556
+ 8542 51
+ 5 8558
= 8559 8
= 8558 1
+ 51 8524
+ 1 8562
spec 6599 8524 6601
+ 8524 51
+ 1 8565
+ 8541 51
+ 5 8567
= 8568 8
= 8567 1
+ 51 8523
+ 1 8571
spec 6599 8523 6601
+ 8523 51
+ 1 8574
+ 8540 51
+ 5 8576
= 8577 8
= 8576 1
+ 51 8522
+ 8512 8580
+ 743 216
+ 743 1
+ 51 8583
= 8582 8584
+ 7096 8
+ 7096 1
+ 5 8587
= 8586 8588
all 8589
spec 34 8512 1289
spec 8590 51 8591
spec 8585 8522 8592
+ 8522 51
+ 8512 8594
+ 8539 51
+ 743 8596
= 8597 8583
= 8596 1
+ 51 8521
+ 8512 8600
spec 8585 8521 8592
+ 8521 51
+ 8512 8603
+ 8538 51
+ 743 8605
= 8606 8583
= 8605 1
+ 51 8513
+ 8512 8609
spec 8585 8513 8592
+ 8513 51
+ 8512 8612
+ 744 51
+ 743 8614
= 8615 8583
+ 744 1
+ 1 744
= 8617 8618
spec 15 8513 1289
spec 8619 51 8620
refl 8613
law 8622
subst 8616 8612 8609 8621 8623
+ 8538 1
+ 743 8617
= 8625 8626
+ 7096 5
+ 8628 1
= 8629 8586
all 8630
spec 23 8512 1289
spec 8631 8513 8632
spec 8627 51 8633
subst 8608 8613 8610 8624 8634
subst 8608 8610 8600 8611 8635
refl 8604
law 8637
subst 8607 8603 8600 8636 8638
+ 8539 1
+ 743 8625
= 8640 8641
spec 8631 8521 8632
spec 8642 51 8643
subst 8599 8604 8601 8639 8644
subst 8599 8601 8580 8602 8645
refl 8595
law 8647
subst 8598 8594 8580 8646 8648
+ 8540 1
+ 743 8640
= 8650 8651
spec 8631 8522 8632
spec 8652 51 8653
subst 8579 8595 8581 8649 8654
subst 8579 8581 8571 8593 8655
refl 8575
law 8657
subst 8578 8574 8571 8656 8658
+ 8541 1
+ 5 8650
= 8660 8661
spec 22 8523 5083
spec 8662 51 8663
subst 8570 8575 8572 8659 8664
subst 8570 8572 8562 8573 8665
refl 8566
law 8667
subst 8569 8565 8562 8666 8668
+ 8542 1
+ 5 8660
= 8670 8671
spec 22 8524 5083
spec 8672 51 8673
subst 8561 8566 8563 8669 8674
subst 8561 8563 8553 8564 8675
refl 8557
law 8677
subst 8560 8556 8553 8676 8678
+ 8543 1
+ 5 8670
= 8680 8681
spec 22 8525 5083
spec 8682 51 8683
subst 8552 8557 8554 8679 8684
subst 8552 8554 8527 8555 8685
refl 8548
law 8687
subst 8551 8547 8527 8686 8688
+ 8544 1
+ 51 8680
= 8690 8691
spec 7146 8526 7147
spec 8692 51 8693
subst 8546 8548 8528 8689 8694
s 8527
= 1 8545
+ 8527 0
s 8698
+ 8544 0
s 8700
= 8701 193
add0 8527
law 8703
refl 8699
law 8705
subst 8702 8698 8527 8704 8706
addS 8527 0
law 8708
subst 8546 8699 8696 8707 8709
refl 8537
law 8711
subst 8697 8537 8696 8710 8712
= 8534 193
= 8533 1
+ 1 8512
+ 1 8716
+ 51 8717
* 216 8718
+ 5 743
+ 5 8720
+ 51 8721
* 5302 8722
= 8723 1
+ 1 8522
+ 8718 8725
+ 5 8539
+ 8722 8727
= 8728 1
+ 8717 8725
+ 51 8730
+ 8721 8727
+ 51 8732
= 8733 216
= 8732 1
+ 8716 8725
+ 1 8736
+ 8720 8727
+ 5 8738
= 8739 8
= 8738 1
+ 8512 8725
+ 1 8742
+ 743 8727
+ 5 8744
= 8745 8
+ 743 8
+ 5 8583
= 8747 8748
spec 8590 1 8591
spec 8749 8522 8750
refl 8743
law 8752
subst 8746 8742 8524 8751 8753
+ 8720 1
= 8755 8748
spec 22 8512 5083
spec 8756 8725 8757
subst 8741 8743 8525 8754 8758
refl 8737
law 8760
subst 8740 8736 8525 8759 8761
+ 8721 1
+ 5 8755
= 8763 8764
spec 22 8716 5083
spec 8765 8725 8766
subst 8735 8737 8526 8762 8767
refl 8731
law 8769
subst 8734 8730 8526 8768 8770
+ 8722 1
+ 51 8763
= 8772 8773
spec 7146 8717 7147
spec 8774 8725 8775
subst 8729 8731 8527 8771 8776
* 51 8718
* 1 8718
+ 8778 8779
* 51 8722
* 5 8722
+ 8781 8782
= 8783 1
+ 8718 8779
+ 8722 8782
= 8786 8772
= 8782 1
* 1 8717
+ 52 8789
* 5 8721
+ 5134 8791
= 8792 1
+ 1 8789
+ 5 8791
= 8795 8
= 8791 1
* 1 8716
+ 8512 8798
* 5 8720
+ 743 8800
= 8801 8583
* 5 8
+ 743 59
= 8803 8804
spec 73 1 5188
spec 8805 8512 8806
refl 8799
law 8808
subst 8802 8798 8521 8807 8809
spec 8805 8716 8806
subst 8797 8799 8522 8810 8811
refl 8794
law 8813
subst 8796 8789 8522 8812 8814
+ 1 8791
= 8792 8816
refl 8790
law 8818
subst 8817 52 1 5196 8819
subst 8793 8794 8725 8815 8820
spec 5203 8717 5204
subst 8788 8790 8725 8821 8822
refl 8785
law 8824
subst 8787 8779 8725 8823 8825
+ 1 8782
= 8783 8827
= 8781 1
* 51 8717
+ 7271 8830
* 51 8721
+ 7271 8832
= 8833 1
+ 51 8830
+ 51 8832
= 8836 216
= 8832 1
* 51 8716
+ 55 8839
* 51 8720
+ 441 8841
= 8842 1
+ 1 8839
+ 5 8841
= 8845 8
= 8841 1
* 51 8512
+ 55 8848
* 51 743
+ 441 8850
= 8851 1
+ 1 8848
+ 5 8850
= 8854 8
spec 56 8512 1289
refl 8853
law 8857
subst 8855 8848 8512 8856 8858
+ 1 8850
= 8851 8860
refl 8849
law 8862
subst 8861 55 1 5696 8863
subst 8852 8853 8716 8859 8864
spec 6567 1 6568
spec 6566 8512 8866
subst 8847 8849 8716 8865 8867
refl 8844
law 8869
subst 8846 8839 8716 8868 8870
+ 1 8841
= 8842 8872
refl 8840
law 8874
subst 8873 55 1 5696 8875
subst 8843 8844 8717 8871 8876
spec 6566 8716 8866
subst 8838 8840 8717 8877 8878
refl 8835
law 8880
subst 8837 8830 8717 8879 8881
+ 1 8832
= 8833 8883
refl 8831
law 8885
subst 8884 7271 51 7286 8886
subst 8834 8835 8718 8882 8887
spec 7293 8717 7294
subst 8829 8831 8718 8888 8889
refl 8780
law 8891
subst 8828 8778 8718 8890 8892
subst 8784 8785 8726 8826 8893
spec 5306 1 5307
spec 5305 8718 8895
subst 8724 8780 8726 8894 8896
subst 8724 8726 8527 8777 8897
* 216 8529
* 5302 8532
= 8900 5303
= 8532 1
* 216 216
* 5302 5302
= 8904 1
+ 216 8716
spec 7145 8716 7739
* 1 216
+ 7291 8908
* 51 5302
* 5 5302
+ 8910 8911
= 8912 1
+ 216 8908
+ 5302 8911
= 8915 7144
= 8911 1
+ 52 8512
+ 5134 743
+ 1 743
= 8919 8920
refl 8918
law 8922
subst 8921 52 1 5196 8923
spec 5203 1 5204
subst 8917 8918 8716 8924 8925
refl 8914
law 8927
subst 8916 8908 8716 8926 8928
+ 1 8911
= 8912 8930
= 8910 1
+ 7271 441
= 8933 1
+ 51 55
+ 51 441
= 8936 216
refl 8935
law 8938
subst 8937 55 1 5696 8939
+ 1 441
= 8933 8941
refl 7292
law 8943
subst 8942 7271 51 7286 8944
subst 8934 8935 216 8940 8945
spec 7293 1 7294
subst 8932 7292 216 8946 8947
refl 8909
law 8949
subst 8931 7291 216 8948 8950
subst 8913 8914 8906 8929 8951
spec 5305 216 8895
subst 8905 8909 8906 8952 8953
subst 8905 8906 8718 8907 8954
* 216 193
* 5302 6
= 8957 5303
refl 8956
law 8959
subst 8958 193 216 7761 8960
* 1 6
= 8532 8962
refl 8529
law 8964
subst 8963 193 216 7761 8965
subst 8902 8956 8903 8961 8966
subst 8902 8903 8718 8955 8967
refl 8899
law 8969
subst 8901 8529 8718 8968 8970
* 1 8532
= 8533 8972
refl 8530
law 8974
subst 8973 193 216 7761 8975
subst 8715 8899 8719 8971 8976
subst 8715 8719 8527 8898 8977
refl 8531
law 8979
subst 8714 8530 8527 8978 8980
subst 8536 8696 8537 8713 8981
subst 8536 8537 8528 8695 8982
subst 8535 8531 8528 8983 8980
+ 51 216
+ 51 8716
* 8985 8986
+ 51 5302
+ 51 8720
* 8988 8989
= 8990 1
+ 1 8725
+ 51 8992
+ 8986 8993
+ 5 8727
+ 51 8995
+ 8989 8996
= 8997 1
+ 8716 8993
+ 51 8999
+ 8720 8996
+ 51 9001
= 9002 216
= 9001 1
+ 8512 8993
+ 1 9005
+ 743 8996
+ 5 9007
= 9008 8
= 9007 1
+ 8512 8992
+ 51 9011
+ 743 8995
+ 51 9013
= 9014 216
= 9013 1
spec 8749 8725 8750
subst 9016 8743 8525 8754 9017
refl 9012
law 9019
subst 9015 9011 8525 9018 9020
spec 8585 8992 8592
subst 9010 9012 8553 9021 9022
refl 9006
law 9024
subst 9009 9005 8553 9023 9025
spec 8756 8993 8757
subst 9004 9006 8554 9026 9027
subst 9004 8554 8527 8555 9028
refl 9000
law 9030
subst 9003 8999 8527 9029 9031
+ 8989 1
+ 51 8755
= 9033 9034
spec 7146 8716 7147
spec 9035 8993 9036
subst 8998 9000 8528 9032 9037
* 51 8986
* 216 8986
+ 9039 9040
* 51 8989
* 5302 8989
+ 9042 9043
= 9044 1
+ 8986 9040
+ 8989 9043
= 9047 9033
= 9043 1
+ 1 8521
+ 8986 9050
+ 5 8538
+ 8989 9052
= 9053 1
+ 8716 9050
+ 51 9055
+ 8720 9052
+ 51 9057
= 9058 216
= 9057 1
+ 8512 9050
+ 1 9061
+ 743 9052
+ 5 9063
= 9064 8
spec 8749 8521 8750
refl 9062
law 9067
subst 9065 9061 8725 9066 9068
spec 8756 9050 8757
subst 9060 9062 8992 9069 9070
refl 9056
law 9072
subst 9059 9055 8992 9071 9073
spec 9035 9050 9036
subst 9054 9056 8993 9074 9075
* 1 8986
+ 9039 9077
* 5 8989
+ 9042 9079
= 9080 1
+ 8986 9077
+ 8989 9079
= 9083 9033
= 9079 1
+ 52 8798
+ 5134 8800
= 9087 1
+ 1 8798
+ 5 8800
= 9090 8
refl 9089
law 9092
subst 9091 8798 8521 8807 9093
+ 1 8800
= 9087 9095
refl 9086
law 9097
subst 9096 52 1 5196 9098
subst 9088 9089 9050 9094 9099
spec 5203 8716 5204
subst 9085 9086 9050 9100 9101
refl 9082
law 9103
subst 9084 9077 9050 9102 9104
+ 1 9079
= 9080 9106
= 9042 1
+ 7271 8839
+ 7271 8841
= 9110 1
+ 51 8839
+ 51 8841
= 9113 216
refl 9112
law 9115
subst 9114 8839 8716 8868 9116
= 9110 8872
refl 9109
law 9119
subst 9118 7271 51 7286 9120
subst 9111 9112 8986 9117 9121
spec 7293 8716 7294
subst 9108 9109 8986 9122 9123
refl 9078
law 9125
subst 9107 9039 8986 9124 9126
subst 9081 9082 9051 9105 9127
spec 5305 8986 8895
subst 9049 9078 9051 9128 9129
subst 9049 9051 8993 9076 9130
refl 9046
law 9132
subst 9048 9040 8993 9131 9133
+ 1 9043
= 9044 9135
refl 9041
law 9137
subst 9136 9039 8986 9124 9138
subst 9045 9046 8994 9134 9139
* 8988 1
+ 55 5303
= 9141 9142
spec 5306 216 5307
spec 9143 8986 9144
subst 8991 9041 8994 9140 9145
subst 8991 8994 8528 9038 9146
* 193 1
s 9148
* 8985 9149
* 8988 8518
= 9151 9141
= 8518 1
+ 8716 51
+ 8720 51
= 9155 1
+ 51 8512
+ 1 9157
spec 6599 8512 6601
+ 8512 51
+ 1 9160
+ 743 51
+ 5 9162
= 9163 8
= 8583 8920
spec 15 8512 1289
spec 9165 51 9166
refl 9161
law 9168
subst 9164 9160 9157 9167 9169
spec 8756 51 8757
subst 9156 9161 9158 9170 9171
subst 9156 9158 8986 9159 9172
s 8716
= 1 9155
+ 8716 0
s 9176
+ 8720 0
s 9178
= 9179 193
add0 8716
law 9181
refl 9177
law 9183
subst 9180 9176 8716 9182 9184
addS 8716 0
law 9186
subst 9156 9177 9174 9185 9187
refl 9154
law 9189
subst 9175 9154 9174 9188 9190
= 8518 193
= 8517 1
* 216 1
* 5302 5
= 9195 1
+ 55 8512
+ 441 743
= 9198 8920
refl 9197
law 9200
subst 9199 55 1 5696 9201
spec 5305 1 8895
subst 9196 9197 8716 9202 9203
= 8517 64
refl 9148
law 9206
subst 9205 193 216 7761 9207
subst 9193 9194 8716 9204 9208
refl 9149
law 9210
subst 9192 9148 8716 9209 9211
subst 9153 9174 9154 9191 9212
subst 9153 9154 8986 9173 9213
refl 9150
law 9215
subst 9152 9149 8986 9214 9216
* 1 8518
= 8519 9218
s 193
= 2655 1
+ 216 51
+ 5302 51
= 9223 1
+ 51 7743
+ 51 7711
= 9226 216
refl 9225
law 9228
subst 9227 7743 216 7745 9229
spec 7145 51 7739
subst 9224 9225 8985 9230 9231
s 216
= 1 9223
+ 216 0
s 9235
+ 5302 0
s 9237
= 9238 193
add0 216
law 9240
refl 9236
law 9242
subst 9239 9235 216 9241 9243
addS 216 0
law 9245
subst 9224 9236 9233 9244 9246
refl 9222
law 9248
subst 9234 9222 9233 9247 9249
= 2655 193
refl 9220
law 9252
subst 9251 193 216 7761 9253
subst 9221 9233 9222 9250 9254
subst 9221 9222 8985 9232 9255
* 9220 9149
refl 9257
law 9258
subst 9219 9220 8985 9256 9259
subst 8520 9150 8987 9217 9260
subst 8520 8987 8528 9147 9261
subst 8520 8528 8531 8984 9262
subst 8515 193 5 8516 9263
mp 8508 8509 9264
intro 9265
mp 8505 1289 9266
intro 9267
gen 9268
mp 196 8498 9269
intro 9270
dne 9271
intro 9272
gen 9273
mp 751 8496 9274
intro 9275
= 8 253
imp 9277 89
all 9278
imp 9279 89
imp 9280 728
imp 220 9281
all 9282
imp 9283 732
imp 9284 89
imp 9285 89
imp 220 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 740 9291
all 9292
= 8 0
imp 9294 89
all 9295
imp 9296 89
imp 9297 728
imp 220 9298
all 9299
imp 9300 200
imp 9301 89
imp 9302 89
imp 220 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
ind 740
= 59 168
imp 9310 89
all 9311
imp 9312 89
imp 9297 9313
imp 220 9314
all 9315
imp 102 89
imp 9316 9317
imp 9318 89
imp 9319 89
imp 515 9320
imp 9321 89
spec 9306 193 1289
mp 515 1289 7676
= 216 0
imp 9325 89
all 9326
imp 9327 89
spec 181 0 1289
imp 108 220
imp 689 9330
all 9331
spec 125 51 1289
spec 9332 1 9333
spec 9331 0 9334
mp 220 9335 1289
mp 9297 9336 1289
mp 9328 9329 9337
intro 9338
dne 9339
intro 9340
intro 9341
gen 9342
mp 9316 1289 9343
mp 102 9344 4411
intro 9345
mp 9319 9324 9346
intro 9347
mp 9322 9323 9348
intro 9349
mp 9308 9309 9350
= 8 230
imp 9352 89
all 9353
imp 9354 89
imp 9355 728
imp 220 9356
all 9357
imp 934 89
imp 9358 9359
imp 9360 89
imp 9361 89
imp 220 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
* 5 168
= 216 9368
imp 9369 89
all 9370
imp 9371 89
* 17 253
= 59 9373
imp 9374 89
all 9375
imp 9376 89
imp 9280 9377
imp 220 9378
all 9379
= 113 9368
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9380 9385
imp 9386 89
imp 9387 89
imp 9372 9388
imp 9389 89
spec 9365 8962 1289
= 216 168
imp 9392 89
all 9393
imp 9394 89
spec 696 1 1289
spec 695 6 9396
mp 220 9397 1289
spec 515 5 1289
mp 9395 9398 9399
mp 9372 1289 9400
= 1 168
imp 9402 89
= 70 112
imp 9404 89
all 9405
imp 9406 89
= 70 148
imp 9408 89
all 9409
imp 9410 89
imp 9407 9411
spec 709 1 1289
spec 708 5 9413
spec 9412 168 9414
imp 766 814
imp 220 9416
spec 9417 1 1289
mp 220 9418 1289
spec 711 17 6975
spec 209 168 6973
mp 9280 9421 1289
mp 9403 9422 1289
mp 361 9420 9423
mp 724 9419 9424
mp 728 9415 9425
mp 9377 1289 9426
intro 9427
= 64 9368
spec 9375 5 1289
= 7099 9373
subst 6991 1 168 1289 6993
* 1 253
= 349 9433
spec 66 168 1289
spec 9434 5 9435
subst 9431 168 1 9432 9436
mp 9429 9430 9437
intro 9438
mp 9377 1289 9439
intro 9440
mp 9403 9428 9441
intro 9442
dne 9443
intro 9444
intro 9445
gen 9446
mp 9380 1289 9447
= 8 9368
imp 9449 89
all 9450
imp 9451 89
spec 3539 1 3540
spec 4587 8962 9453
mp 121 9454 1289
spec 719 1 1289
spec 718 6 9456
mp 9395 9457 9399
mp 9452 9455 9458
mp 9384 9448 9459
intro 9460
mp 9387 9401 9461
intro 9462
mp 9390 9391 9463
intro 9464
intro 9465
mp 121 1289 1289
intro 9467
intro 9468
mp 733 1289 9469
intro 9470
dne 9471
mp 121 9466 9472
intro 9473
mp 731 1289 1289
intro 9475
intro 9476
mp 733 1289 9477
intro 9478
dne 9479
mp 731 9474 9480
intro 9481
mp 734 1289 1289
intro 9483
intro 9484
mp 736 1289 9485
intro 9486
dne 9487
mp 734 9482 9488
intro 9489
mp 736 1289 3702
intro 9491
dne 9492
mp 220 9490 9493
intro 9494
mp 737 9495 1289
mp 9367 1289 9496
intro 9497
gen 9498
mp 739 1289 9499
intro 9500
dne 9501
intro 9502
gen 9503
mp 9293 9351 9504
gen 9505
mp 742 9276 9506
intro 9507
+ 5137 1
= 9509 69
imp 9510 89
all 9511
imp 9512 89
= 25 5137
imp 9514 89
all 9515
imp 9516 89
= 113 5974
imp 9518 89
all 9519
imp 9520 89
+ 5974 1
= 9522 5
imp 9523 89
all 9524
imp 9525 89
imp 9526 121
imp 9521 9527
spec 4588 5134 4589
spec 9528 59 9529
= 5 5134
imp 276 121
spec 110 5 1289
spec 9532 5134 9533
= 1 5137
refl 5134
law 9536
subst 9535 5134 5 5160 9537
mp 9531 9534 9538
mp 9517 9530 9539
= 9522 148
imp 9541 89
all 9542
imp 9543 89
imp 220 9544
imp 6790 9545
= 147 269
imp 9547 89
all 9548
imp 9549 89
imp 108 9550
imp 4638 9551
all 9552
= 1704 112
imp 9554 89
all 9555
imp 9556 89
+ 1294 1
= 9558 148
imp 9559 89
all 9560
imp 9561 89
imp 108 9562
imp 9557 9563
all 9564
all 9565
spec 157 5 1289
spec 9566 5 9567
spec 9553 51 9568
spec 9546 1 9569
mp 3737 9570 3739
mp 220 9571 1289
mp 9513 9540 9572
intro 9573
gen 9574
gen 9575
mp 720 9508 9576
intro 9577
+ 7713 1
= 9579 7711
imp 9580 89
all 9581
imp 9582 89
= 5854 18
imp 9584 89
all 9585
imp 9586 89
imp 9587 4585
all 9588
spec 166 5 1289
spec 9589 1 9590
spec 164 51 9591
= 169 7711
imp 9593 89
all 9594
imp 9595 89
= 9579 168
imp 9597 89
all 9598
imp 9599 89
+ 1733 1
= 9601 253
imp 9602 89
all 9603
imp 9604 89
= 9601 5
imp 9606 89
all 9607
imp 9608 89
imp 2394 9609
imp 9605 9610
+ 1738 1
= 9612 17
imp 9613 89
all 9614
imp 9615 89
= 9612 5
imp 9617 89
all 9618
imp 9619 89
imp 108 9620
imp 9616 9621
all 9622
spec 125 7711 1289
spec 9623 6 9624
spec 9611 7743 9625
= 7711 6
imp 7715 9609
spec 110 7711 1289
spec 9628 6 9629
refl 6
law 9631
subst 9402 6 5302 7732 9632
subst 7715 5302 6 9633 7712
mp 9627 9630 9634
mp 9600 9626 9635
= 7 7711
imp 9637 89
all 9638
imp 9639 89
= 254 168
imp 9641 89
all 9642
imp 9643 89
imp 186 2394
imp 9644 9645
spec 3800 193 3801
spec 9646 7743 9647
mp 173 9648 1289
= 193 7743
imp 7742 186
spec 110 193 1289
spec 9651 7743 9652
subst 7746 7743 216 7745 7759
subst 7742 216 7743 9654 7761
mp 9650 9653 9655
mp 9640 9649 9656
mp 9596 9636 9657
mp 9583 9592 9658
intro 9659
gen 9660
gen 9661
mp 713 9578 9662
intro 9663
= 5637 299
imp 9665 89
all 9666
imp 9667 89
* 112 64
= 9669 69
spec 9666 64 1289
* 127 5787
= 9672 1
* 698 5
* 269 17
= 9675 7099
refl 9674
law 9677
subst 9676 698 17 1289 9678
= 1 9675
spec 6472 1 6473
spec 6019 5 9681
subst 9680 9674 9669 9682 9678
subst 9673 9674 69 9679 9683
mp 9670 9671 9684
intro 9685
mp 9668 1289 9686
intro 9687
gen 9688
mp 701 1289 9689
intro 9690
dne 9691
intro 9692
gen 9693
gen 9694
gen 9695
mp 710 9664 9696
intro 9697
+ 7271 1
= 9699 69
imp 9700 89
all 9701
imp 9702 89
= 216 7271
imp 9704 89
all 9705
imp 9706 89
= 9699 5
imp 9708 89
all 9709
imp 9710 89
imp 9711 220
imp 9707 9712
spec 9332 7271 9333
spec 9713 59 9714
= 51 7271
= 51 1
imp 9717 220
spec 110 51 1289
spec 9718 7271 9719
= 1 7271
refl 7271
law 9722
subst 9721 7271 51 7286 9723
mp 9716 9720 9724
mp 9707 9715 9725
= 9699 148
imp 9727 89
all 9728
imp 9729 89
imp 220 9730
imp 294 9731
= 4657 269
imp 9733 89
all 9734
imp 9735 89
imp 108 9736
imp 762 9737
all 9738
spec 4672 5 4673
spec 9739 51 9740
spec 9732 1 9741
mp 689 9742 1289
mp 220 9743 1289
mp 9703 9726 9744
intro 9745
intro 9746
gen 9747
gen 9748
mp 697 9698 9749
intro 9750
= 231 1111
imp 9752 89
all 9753
imp 9754 89
+ 1116 127
= 17 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9755 9761
imp 9762 89
imp 9763 89
imp 1108 9764
imp 9765 89
imp 9766 89
imp 455 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 1136 104
imp 9775 9776
all 9777
all 9778
imp 683 9779
all 9780
imp 459 561
all 9782
all 9783
= 231 442
imp 9785 89
all 9786
imp 9787 89
+ 447 127
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 9796 89
imp 9784 9797
imp 9798 89
imp 9799 89
imp 455 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9784 496
imp 9809 89
imp 9810 89
imp 455 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 104
imp 9808 9820
all 9821
all 9822
ind 683
imp 459 613
all 9825
all 9826
imp 9827 496
imp 9828 89
imp 9829 89
imp 455 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 508
spec 510 17 1289
spec 9839 1 9840
mp 9819 9841 1289
subst 6991 1 51 9842 6993
spec 9839 5 9840
mp 9808 9844 1289
subst 276 51 1 9843 9845
intro 9846
intro 9847
gen 9848
gen 9849
mp 9823 9824 9850
= 17 5629
imp 9852 89
imp 1984 9853
imp 9854 89
imp 9855 89
all 9856
imp 1430 1360
all 9858
all 9859
= 254 1453
imp 9861 89
all 9862
imp 9863 89
+ 1458 112
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 9860 9873
imp 9874 89
imp 9875 89
imp 455 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
= 5 4965
imp 9885 89
imp 9884 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 1880 9891
imp 2029 581
imp 9893 89
imp 9894 89
imp 455 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
= 5 1773
imp 9904 89
imp 1948 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9903 9910
all 9911
spec 654 112 1289
spec 9912 17 9913
spec 9892 5 9914
mp 9775 9915 1289
= 17 4965
imp 9917 89
imp 9884 9918
imp 9919 89
imp 9920 89
all 9921
imp 1522 1447
all 9923
all 9924
= 254 1544
imp 9926 89
all 9927
imp 9928 89
+ 1549 112
= 17 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
imp 9937 89
imp 9925 9938
imp 9939 89
imp 9940 89
imp 455 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 9905
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 1920 9954
imp 544 1447
all 9956
all 9957
imp 9958 581
imp 9959 89
imp 9960 89
imp 455 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 596 1539
all 9970
all 9971
imp 9972 632
imp 9973 89
imp 9974 89
imp 455 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
= 5 7900
imp 9984 89
imp 9983 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9969 9990
all 9991
spec 654 127 1289
spec 9992 112 9993
spec 9955 5 9994
mp 1856 9995 1289
= 112 17
= 4985 1
mp 9917 1289 1289
intro 9999
intro 10000
mp 9919 1289 10001
intro 10002
dne 10003
subst 4952 17 4965 10004 4959
= 4985 1773
= 231 1453
imp 10007 89
all 10008
imp 10009 89
+ 1458 127
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 9860 10019
imp 10020 89
imp 10021 89
imp 455 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
= 1399 1544
imp 10031 89
all 10032
imp 10033 89
+ 1549 232
= 17 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10034 10040
imp 10041 89
imp 10042 89
imp 9925 10043
imp 10044 89
imp 10045 89
imp 455 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 9949 276
imp 10054 10055
= 169 1431
imp 10057 89
all 10058
imp 10059 89
imp 10060 1539
all 10061
all 10062
* 1479 5
s 10064
= 231 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 127
= 17 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
imp 10078 89
imp 10063 10079
imp 10080 89
imp 10081 89
imp 455 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
= 254 10065
imp 10091 89
all 10092
imp 10093 89
+ 10070 112
= 17 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10102 89
imp 10063 10103
imp 10104 89
imp 10105 89
imp 455 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 104
imp 10090 10115
all 10116
spec 10117 5 1289
spec 10056 1 10118
= 112 4967
imp 10120 89
imp 10030 10121
mp 10030 1289 1289
intro 10123
intro 10124
mp 10122 1289 10125
intro 10126
dne 10127
mp 10030 10119 10128
mp 9884 1289 1289
intro 10130
intro 10131
mp 9919 1289 10132
intro 10133
dne 10134
mp 9884 10129 10135
refl 4967
law 10137
subst 10006 5 1 10136 10138
subst 9998 4965 17 10005 10139
mp 10120 1289 1289
intro 10141
intro 10142
mp 10122 1289 10143
intro 10144
dne 10145
subst 4241 4967 17 10140 10146
mp 9997 1289 10147
intro 10148
gen 10149
mp 9922 9996 10150
intro 10151
dne 10152
mp 37 1289 10153
intro 10154
gen 10155
mp 9857 9916 10156
intro 10157
dne 10158
intro 10159
intro 10160
gen 10161
gen 10162
intro 10163
gen 10164
mp 9781 9851 10165
gen 10166
mp 685 9751 10167
intro 10168
imp 9857 89
= 112 4965
imp 10171 89
imp 9884 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
s 8367
= 7 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 5
= 112 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
imp 10191 89
all 10192
imp 2234 89
all 10194
imp 10195 89
all 10196
spec 538 5 1289
spec 10197 1 10198
spec 536 112 10199
= 127 1773
imp 10201 89
imp 9949 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
spec 10205 1 1289
= 127 448
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 446 10213
imp 10214 89
= 460 383
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 381 10220
imp 10221 89
= 460 1834
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 1833 10227
imp 10228 89
imp 10222 10229
imp 1395 10230
all 10231
all 10232
= 169 1401
imp 10234 89
all 10235
imp 10236 89
+ 1406 17
= 127 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 10245 89
imp 10233 10246
imp 10247 89
imp 10248 89
imp 10215 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
spec 9882 17 1289
= 440 2303
imp 10256 89
all 10257
imp 10258 89
+ 2308 51
= 112 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
* 464 127
s 10268
= 600 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 598
= 232 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
imp 1044 10282
imp 596 10283
all 10284
all 10285
imp 10286 10192
imp 10287 89
imp 10288 89
imp 10267 10289
imp 10290 89
spec 10252 5 1289
mp 10267 1289 1289
= 254 1339
imp 10294 89
all 10295
imp 10296 89
* 2347 232
s 10298
= 1829 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 1827
= 460 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
imp 3066 10312
imp 10297 10313
* 464 460
s 10315
= 1347 10316
imp 10317 89
all 10318
imp 10319 89
* 1 10316
+ 10321 1345
= 545 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10320 10327
imp 10328 89
imp 901 10329
imp 1483 10330
all 10331
spec 10332 5 1289
spec 10314 1 10333
= 3297 1101
imp 10335 89
all 10336
imp 10337 89
imp 3317 2394
imp 3581 10339
spec 3800 460 3801
spec 10340 540 10341
mp 596 10342 1289
spec 102 460 1289
mp 10338 10343 10344
mp 1105 10334 10345
mp 1044 10346 1289
intro 10347
intro 10348
gen 10349
gen 10350
mp 10286 1289 10351
mp 10191 10352 1289
intro 10353
mp 10288 10293 10354
intro 10355
mp 10291 10292 10356
intro 10357
mp 10254 10255 10358
intro 10359
mp 9884 1289 10360
* 1109 17
s 10362
= 463 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 461
= 112 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
= 231 10363
imp 10377 89
all 10378
imp 10379 89
+ 10368 127
= 112 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
* 1364 112
s 10389
= 1399 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 232
= 127 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
= 7 10390
imp 10404 89
all 10405
imp 10406 89
+ 10395 5
= 127 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10407 10413
imp 10414 89
imp 10415 4241
imp 10403 10416
* 1487 127
s 10418
= 169 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 17
= 232 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
= 7 10419
imp 10433 89
all 10434
imp 10435 89
+ 10424 5
= 232 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 104
imp 10432 10445
all 10446
imp 3066 104
imp 3054 10448
all 10449
all 10450
= 545 412
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 410 10456
imp 10457 89
= 545 424
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 423 10463
imp 10464 89
imp 10465 104
imp 10458 10466
all 10467
all 10468
all 10469
spec 437 17 1289
spec 10470 5 10471
spec 10451 230 10472
spec 10447 112 10473
spec 10417 4965 10474
mp 10388 10475 1289
= 1399 233
imp 10477 89
all 10478
imp 10479 89
= 1451 540
imp 10481 89
all 10482
imp 10483 89
* 540 112
s 10485
= 7 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 5
= 127 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
= 548 10390
imp 10500 89
all 10501
imp 10502 89
+ 10395 546
= 127 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10499 10511
imp 10484 10512
imp 1105 10283
all 10514
spec 10515 127 1289
spec 10513 1 10516
spec 92 230 1289
mp 10480 10517 10518
mp 10191 10519 1289
mp 10376 10476 10520
mp 10171 10361 10521
intro 10522
mp 10174 10208 10523
intro 10524
mp 10207 1289 10525
intro 10526
gen 10527
mp 10193 10200 10528
intro 10529
dne 10530
intro 10531
mp 580 1289 1289
intro 10533
intro 10534
mp 582 1289 10535
intro 10536
dne 10537
mp 580 10532 10538
intro 10539
mp 564 1289 1289
intro 10541
intro 10542
mp 582 1289 10543
intro 10544
dne 10545
mp 564 10540 10546
intro 10547
mp 583 1289 1289
intro 10549
intro 10550
mp 585 1289 10551
intro 10552
dne 10553
mp 583 10548 10554
intro 10555
mp 585 1289 2956
intro 10557
dne 10558
mp 455 10556 10559
intro 10560
mp 586 10561 1289
mp 10177 1289 10562
intro 10563
gen 10564
mp 588 1289 10565
intro 10566
dne 10567
mp 10170 1289 10568
intro 10569
gen 10570
mp 591 1289 10571
intro 10572
dne 10573
intro 10574
gen 10575
gen 10576
gen 10577
mp 655 10169 10578
intro 10579
imp 399 89
all 10581
+ 849 5
= 10583 17
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 423 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
* 193 5
spec 527 10594 1289
spec 10593 17 10595
imp 431 89
all 10597
imp 10598 89
spec 10597 1 1289
= 10583 232
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 423 10605
imp 10606 89
imp 10607 431
* 779 1
+ 10609 5
= 10610 460
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 2102 10615
imp 10616 89
imp 10617 2111
all 10618
= 392 545
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 381 10624
imp 10625 89
= 545 383
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 381 10631
imp 10632 89
imp 10626 10633
all 10634
all 10635
spec 532 112 1289
spec 10636 17 10637
spec 10619 5 10638
spec 10608 1 10639
mp 399 10640 1289
mp 390 10600 10641
intro 10642
mp 10599 1289 10643
intro 10644
gen 10645
mp 10582 10596 10646
intro 10647
dne 10648
gen 10649
gen 10650
gen 10651
mp 539 10580 10652
intro 10653
mp 381 1289 1289
intro 10655
intro 10656
mp 398 1289 10657
intro 10658
dne 10659
mp 381 1289 10660
mp 396 1289 1289
intro 10662
intro 10663
mp 398 1289 10664
intro 10665
dne 10666
spec 414 1 1289
= 232 1
+ 4522 17
= 10670 42
= 849 411
spec 66 377 1289
spec 10672 1 10673
refl 392
law 10675
subst 10671 391 382 10674 10676
= 1 10670
subst 10678 392 127 1289 10676
subst 10669 392 383 10677 10679
mp 384 10668 10680
intro 10681
mp 416 1289 10682
intro 10683
gen 10684
mp 395 10667 10685
intro 10686
dne 10687
mp 387 10661 10688
intro 10689
intro 10690
gen 10691
gen 10692
gen 10693
gen 10694
mp 533 10654 10695
intro 10696
= 362 168
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 361 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 526 10707
all 10708
= 7 168
imp 10710 89
all 10711
imp 10712 89
+ 8499 5
= 10714 0
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10713 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
ind 526
+ 58 0
= 10726 0
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 515 10731
imp 10732 89
spec 10722 0 1289
* 193 0
+ 10735 0
= 10736 0
spec 10728 0 1289
* 6 0
+ 10739 0
= 10740 1
mul0 193
law 10742
add0 10735
law 10744
subst 10741 10735 0 10743 10745
mp 10737 10738 10746
intro 10747
mp 10730 9324 10748
intro 10749
mp 10733 10734 10750
intro 10751
mp 10724 10725 10752
+ 241 5
= 10754 253
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 6768 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
mp 520 1289 1289
intro 10765
intro 10766
mp 522 1289 10767
intro 10768
dne 10769
+ 7889 5
= 10771 230
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 6855 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
= 6 253
imp 10782 89
= 2342 230
imp 10784 89
all 10785
imp 10786 89
+ 241 168
= 10788 253
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
spec 10779 6 1289
imp 7710 89
= 2348 5
imp 10798 89
all 10799
imp 10800 89
imp 10797 10801
imp 2394 10802
spec 210 6 1289
spec 10803 253 10804
mp 3745 10805 1289
mp 10783 10806 1289
mp 10787 1289 10807
+ 349 6
= 10809 168
spec 10790 1 1289
+ 238 168
= 10812 1
s 362
+ 238 17
s 10815
= 10816 193
refl 10814
law 10818
subst 10817 362 17 1289 10819
addS 349 5
law 10821
subst 10813 10814 168 10820 10822
mp 10810 10811 10823
intro 10824
mp 10792 10808 10825
intro 10826
mp 10795 10796 10827
intro 10828
mp 10781 1289 10829
intro 10830
+ 241 0
= 10832 253
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 4646 10837
imp 10838 89
spec 10779 0 1289
spec 515 112 1289
mp 4646 1289 10841
* 253 193
+ 10843 0
= 10844 168
spec 10834 193 1289
* 230 6
+ 10847 0
= 10848 1
+ 349 253
+ 238 230
= 10851 1
+ 64 1
+ 64 168
= 10853 10854
subst 9402 6 253 1289 9632
subst 1695 253 6 10856 1760
+ 58 6
refl 10858
law 10859
subst 10855 6 253 10857 10860
subst 10852 10809 168 10823 10861
mulS 253 1
law 10863
add0 10843
law 10865
subst 10849 10843 10850 10864 10866
subst 10849 10850 168 10862 10867
mp 10845 10846 10868
intro 10869
mp 10836 10842 10870
intro 10871
mp 10839 10840 10872
intro 10873
mp 10781 1289 10874
intro 10875
mp 10783 10831 10876
intro 10877
dne 10878
mp 10781 1289 10879
intro 10880
gen 10881
mp 519 10770 10882
intro 10883
dne 10884
intro 10885
mp 361 1289 1289
intro 10887
intro 10888
mp 522 1289 10889
intro 10890
dne 10891
mp 361 10886 10892
mp 10764 1289 10893
intro 10894
gen 10895
mp 525 1289 10896
intro 10897
dne 10898
intro 10899
gen 10900
mp 10709 10753 10901
gen 10902
mp 528 10697 10903
intro 10904
imp 97 515
spec 175 0 1289
spec 10906 1 10907
mp 97 10908 6750
gen 10909
mp 516 10905 10910
intro 10911
= 5 51
= 17 51
= 231 2303
imp 10915 89
all 10916
imp 10917 89
+ 2308 127
= 112 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
imp 2316 1220
imp 10926 10927
= 169 2265
imp 10929 89
all 10930
imp 10931 89
+ 2270 17
= 127 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
= 7 2265
imp 10941 89
all 10942
imp 10943 89
+ 2270 5
= 127 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10944 10950
imp 10951 89
imp 10952 104
imp 10940 10953
all 10954
= 460 412
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 410 10960
imp 10961 89
= 460 424
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 423 10967
imp 10968 89
imp 10969 104
imp 10962 10970
all 10971
all 10972
all 10973
spec 437 5 1289
spec 10974 1 10975
spec 435 0 10976
spec 10955 17 10977
spec 10928 51 10978
mp 495 10979 1289
mp 455 10980 1289
intro 10981
mp 495 1289 1289
intro 10983
intro 10984
mp 497 1289 10985
intro 10986
dne 10987
mp 495 10982 10988
intro 10989
mp 483 1289 1289
intro 10991
intro 10992
mp 497 1289 10993
intro 10994
dne 10995
mp 483 10990 10996
intro 10997
mp 498 1289 1289
intro 10999
intro 11000
mp 500 1289 11001
intro 11002
dne 11003
mp 498 10998 11004
intro 11005
mp 500 1289 2956
intro 11007
dne 11008
mp 455 11006 11009
intro 11010
mp 501 11011 1289
mp 10914 1289 11012
intro 11013
gen 11014
mp 503 1289 11015
intro 11016
dne 11017
mp 10913 1289 11018
intro 11019
gen 11020
mp 506 1289 11021
intro 11022
dne 11023
intro 11024
gen 11025
gen 11026
mp 511 10912 11027
intro 11028
+ 849 17
= 11030 232
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 410 11035
imp 11036 89
+ 4699 112
= 11038 460
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 4503 11043
imp 11044 89
= 7 3857
imp 11046 89
all 11047
imp 11048 89
+ 4699 5
= 11050 460
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 276
imp 11045 11058
+ 4711 17
= 11060 545
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 3892 11065
imp 11066 89
= 7 3888
imp 11068 89
all 11069
imp 11070 89
+ 4711 5
= 11072 545
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 104
imp 11067 11080
all 11081
= 350 597
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 348 11087
imp 11088 89
= 362 597
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 361 11094
imp 11095 89
imp 11096 104
imp 11089 11097
all 11098
all 11099
spec 374 127 1289
spec 11100 376 11101
spec 11082 5 11102
spec 11059 1 11103
+ 3862 5
= 460 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11049 11110
imp 11111 89
imp 11112 11057
+ 4733 5
= 11114 545
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 892 11119
imp 11120 89
imp 901 11121
all 11122
= 597 383
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 381 11128
imp 11129 89
= 392 597
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 381 11135
imp 11136 89
imp 11130 11137
all 11138
all 11139
spec 403 127 1289
spec 11140 112 11141
spec 11123 17 11142
spec 11113 5 11143
mp 419 11144 1289
mp 11037 11104 11145
spec 11113 1 11143
mp 431 11147 1289
mp 10607 11146 11148
intro 11149
intro 11150
gen 11151
gen 11152
gen 11153
gen 11154
gen 11155
mp 438 11029 11156
intro 11157
mp 389 1289 10657
intro 11159
dne 11160
mp 381 1289 11161
spec 11032 1 1289
= 10670 1
subst 11164 383 127 4444 10677
mp 393 11163 11165
intro 11166
mp 11034 1289 11167
intro 11168
gen 11169
mp 386 4434 11170
intro 11171
dne 11172
mp 396 11162 11173
intro 11174
intro 11175
gen 11176
gen 11177
gen 11178
gen 11179
mp 404 11158 11180
intro 11181
imp 243 89
all 11183
= 239 10815
= 1734 3546
= 127 112
imp 11186 11187
= 5314 13
= 232 5
imp 11189 11190
all 11191
spec 46 112 1289
spec 11192 17 11193
spec 11188 238 11194
+ 8367 127
= 11196 1
= 460 1
+ 7889 112
+ 8367 112
= 11199 11200
imp 724 276
imp 121 11202
spec 214 5 1289
spec 11203 1 11204
= 254 233
imp 11206 89
all 11207
imp 11208 89
= 231 540
imp 11210 89
all 11211
imp 11212 89
+ 617 112
= 11214 460
+ 7889 127
= 11216 460
imp 11217 204
imp 11215 11218
imp 11213 11219
= 1399 1101
imp 11221 89
all 11222
imp 11223 89
+ 1400 127
= 11225 545
* 540 1
+ 11227 232
= 11228 545
imp 11229 204
imp 11226 11230
imp 11224 11231
all 11232
= 1451 1339
imp 11234 89
all 11235
imp 11236 89
+ 1452 232
= 11238 597
* 1101 1
+ 11240 17
= 11241 597
imp 11242 204
imp 11239 11243
imp 11237 11244
all 11245
all 11246
= 231 1479
imp 11248 89
all 11249
imp 11250 89
+ 1543 112
= 11252 1020
* 1339 1
+ 11254 17
= 11255 1020
imp 11256 204
imp 11253 11257
imp 11251 11258
all 11259
all 11260
all 11261
= 239 1344
= 242 1344
imp 11264 204
imp 11263 11265
imp 237 11266
all 11267
all 11268
all 11269
all 11270
spec 251 232 1289
spec 11271 127 11272
spec 11262 17 11273
spec 11247 112 11274
spec 11233 1 11275
spec 11220 5 11276
mp 11209 11277 1289
mp 243 11278 1289
mp 240 11279 1289
mp 108 11205 11280
= 1399 540
imp 11282 89
all 11283
imp 11284 89
= 11196 460
= 11199 460
imp 11287 724
imp 11286 11288
imp 11285 11289
= 1451 1101
imp 11291 89
all 11292
imp 11293 89
+ 1400 232
= 11295 545
+ 11227 127
= 11297 545
imp 11298 204
imp 11296 11299
imp 11294 11300
all 11301
= 2703 1339
imp 11303 89
all 11304
imp 11305 89
+ 1452 460
= 11307 597
imp 11308 11243
imp 11306 11309
all 11310
all 11311
spec 11262 112 11273
spec 11312 17 11313
spec 11302 5 11314
spec 11290 1 11315
mp 237 11316 1289
mp 240 11317 1289
mp 243 11318 1289
mp 204 11281 11319
subst 1338 5 1 11320 1765
subst 6991 1 5 11321 6993
refl 10815
law 11323
subst 11201 5 1 11322 11324
= 1 11214
refl 242
law 11327
subst 11326 242 232 1289 11328
subst 11198 242 10815 11325 11329
subst 11197 232 10815 11330 1289
mp 11185 11195 11331
mp 9997 1289 11332
intro 11333
gen 11334
mp 11184 1289 11335
intro 11336
dne 11337
mp 37 1289 11338
intro 11339
gen 11340
mp 353 1289 11341
intro 11342
dne 11343
intro 11344
mp 366 1289 1289
intro 11346
intro 11347
mp 368 1289 11348
intro 11349
dne 11350
mp 366 11345 11351
intro 11352
mp 368 1289 10889
intro 11354
dne 11355
mp 361 11353 11356
intro 11357
mp 369 11358 1289
intro 11359
mp 354 1289 1289
intro 11361
intro 11362
mp 356 1289 11363
intro 11364
dne 11365
mp 354 11360 11366
intro 11367
mp 348 1289 1289
intro 11369
intro 11370
mp 356 1289 11371
intro 11372
dne 11373
mp 348 11368 11374
intro 11375
mp 357 11376 1289
intro 11377
intro 11378
gen 11379
gen 11380
gen 11381
gen 11382
mp 375 11182 11383
intro 11384
= 0 17
imp 220 1321
spec 189 0 1289
spec 11387 17 11388
imp 186 220
imp 9395 11390
spec 9332 193 9333
spec 11391 17 11392
mp 515 11393 10909
mp 334 1289 1289
intro 11395
intro 11396
mp 338 1289 11397
intro 11398
dne 11399
mp 334 11394 11400
mp 294 11389 11401
subst 4952 17 0 1289 4959
mp 11386 11402 11403
intro 11404
dne 11405
intro 11406
mp 290 1289 11407
spec 305 1 1289
mp 339 11409 1289
intro 11410
intro 11411
mp 308 11408 11412
intro 11413
intro 11414
gen 11415
gen 11416
gen 11417
gen 11418
mp 344 11385 11419
intro 11420
imp 288 89
mp 308 1289 1289
intro 11423
intro 11424
mp 310 1289 11425
intro 11426
dne 11427
imp 11386 89
= 2 112
imp 11430 89
all 11431
imp 11432 89
spec 1323 17 1324
spec 97 17 1289
mp 11433 11434 11435
subst 191 0 17 1289 1329
mp 288 1289 11437
intro 11438
mp 11429 11436 11439
mp 294 11428 11440
= 147 232
imp 11442 89
imp 268 11443
imp 11444 89
imp 11445 89
all 11446
imp 1183 289
imp 11447 89
imp 762 11449
imp 11450 89
imp 11448 11451
mp 11450 1289 1289
intro 11453
intro 11454
mp 11452 1289 11455
intro 11456
dne 11457
= 0 112
imp 11459 89
= 2 127
imp 11461 89
all 11462
imp 11463 89
spec 1323 112 1324
spec 97 112 1289
mp 11464 11465 11466
subst 191 0 112 1289 1329
mp 1183 1289 11468
intro 11469
mp 11460 11467 11470
mp 762 11458 11471
imp 9997 187
+ 259 5
= 11474 232
imp 11475 89
imp 886 11476
imp 11477 89
= 254 460
imp 11479 89
all 11480
imp 11481 89
* 232 127
+ 11483 17
= 11484 460
imp 11485 89
imp 11482 11486
imp 11487 89
* 232 112
+ 11489 1
= 11490 460
imp 11491 89
imp 4872 11492
imp 11493 89
imp 11187 277
imp 11495 89
imp 11494 11496
imp 11488 11497
= 231 545
imp 11499 89
all 11500
imp 11501 89
* 460 232
+ 11503 112
= 11504 545
imp 11505 89
imp 11502 11506
imp 11507 89
= 1156 545
imp 11509 89
imp 1154 11510
imp 11511 89
imp 1220 89
imp 11190 11513
imp 11514 89
imp 11512 11515
imp 11508 11516
all 11517
* 545 460
+ 11519 17
= 11520 597
imp 11521 89
imp 3581 11522
imp 11523 89
= 1208 597
imp 11525 89
imp 1192 11526
imp 11527 89
= 460 5
imp 11529 277
imp 11530 89
imp 11528 11531
imp 11524 11532
all 11533
all 11534
* 597 112
+ 11536 17
= 11537 1020
imp 11538 89
imp 2407 11539
imp 11540 89
= 1248 1020
imp 11542 89
imp 1232 11543
imp 11544 89
imp 11545 279
imp 11541 11546
all 11547
all 11548
all 11549
= 260 1344
imp 11551 89
imp 258 11552
imp 11553 89
= 270 1344
imp 11555 89
imp 268 11556
imp 11557 89
imp 11558 279
imp 11554 11559
all 11560
all 11561
all 11562
all 11563
spec 286 232 1289
spec 11564 127 11565
spec 11550 112 11566
spec 11535 5 11567
spec 11518 17 11568
spec 11498 1 11569
mp 11478 11570 1289
mp 11445 11571 1289
mp 9997 1289 1289
intro 11573
intro 11574
mp 11473 11572 11575
intro 11576
dne 11577
intro 11578
mp 11442 1289 1289
intro 11580
intro 11581
mp 11444 1289 11582
intro 11583
dne 11584
mp 11442 11579 11585
intro 11586
mp 268 1289 1289
intro 11588
intro 11589
mp 11444 1289 11590
intro 11591
dne 11592
mp 268 11587 11593
intro 11594
mp 11445 11595 1289
mp 9997 1289 11596
intro 11597
gen 11598
mp 11447 11472 11599
intro 11600
dne 11601
intro 11602
mp 301 1289 1289
intro 11604
intro 11605
mp 303 1289 11606
intro 11607
dne 11608
mp 301 11603 11609
intro 11610
mp 298 1289 1289
intro 11612
intro 11613
mp 303 1289 11614
intro 11615
dne 11616
mp 298 11611 11617
intro 11618
mp 304 11619 1289
mp 37 1289 11620
intro 11621
gen 11622
mp 306 11441 11623
intro 11624
dne 11625
mp 104 1289 11626
intro 11627
mp 312 1289 1289
intro 11629
intro 11630
mp 323 1289 11631
intro 11632
dne 11633
mp 288 11634 1289
subst 6991 1 0 11635 6993
mp 290 1289 1289
intro 11637
intro 11638
mp 310 1289 11639
intro 11640
dne 11641
mp 288 11642 1289
subst 276 0 1 11636 11643
mp 104 1289 11644
intro 11645
mp 11422 11628 11646
intro 11647
dne 11648
intro 11649
intro 11650
gen 11651
gen 11652
gen 11653
gen 11654
mp 330 11421 11655
intro 11656
= 232 193
imp 11658 89
all 11659
spec 221 127 1289
imp 3797 220
imp 4646 11662
spec 9332 168 9333
spec 11663 127 11664
spec 10906 17 10907
mp 11433 11666 11435
mp 4642 11665 11667
mp 258 1289 1289
intro 11669
intro 11670
mp 263 1289 11671
intro 11672
dne 11673
mp 258 11668 11674
mp 1701 11661 11675
= 127 17
imp 275 89
imp 11677 11678
imp 11679 89
= 231 6
imp 11681 89
all 11682
imp 11683 89
* 193 127
+ 11685 112
= 11686 460
imp 11687 89
imp 11684 11688
imp 11689 89
* 193 17
+ 11691 5
= 11692 460
imp 11693 89
imp 173 11694
imp 11695 89
imp 3430 10669
imp 3286 11697
spec 214 127 1289
spec 11698 17 11699
+ 6724 17
= 11701 545
+ 58 127
= 11703 545
imp 11704 766
imp 11702 11705
imp 9644 11706
= 231 253
imp 11708 89
all 11709
imp 11710 89
+ 7972 112
= 11712 597
+ 8499 232
= 11714 597
imp 11715 204
imp 11713 11716
imp 11711 11717
all 11718
= 1399 230
imp 11720 89
all 11721
imp 11722 89
+ 1668 127
= 11724 1020
= 350 1020
imp 11726 204
imp 11725 11727
imp 11723 11728
all 11729
all 11730
= 239 1431
= 242 1431
imp 11733 204
imp 11732 11734
imp 237 11735
all 11736
all 11737
all 11738
all 11739
spec 251 460 1289
spec 11740 1 11741
spec 11270 5 11742
spec 11731 112 11743
spec 11719 17 11744
spec 11707 127 11745
mp 173 11746 1289
mp 11693 11747 1289
mp 11687 11748 1289
mp 9557 11700 11749
= 1399 168
imp 11751 89
all 11752
imp 11753 89
+ 4464 127
= 11755 545
+ 58 17
= 11757 545
imp 11758 3430
imp 11756 11759
imp 11754 11760
= 1451 253
imp 11762 89
all 11763
imp 11764 89
+ 7972 232
= 11766 597
+ 8499 112
= 11768 597
imp 11769 204
imp 11767 11770
imp 11765 11771
all 11772
= 2703 230
imp 11774 89
all 11775
imp 11776 89
+ 1668 460
= 11778 1020
imp 11779 11727
imp 11777 11780
all 11781
all 11782
spec 11270 112 11742
spec 11783 5 11784
spec 11773 127 11785
spec 11761 17 11786
mp 11684 11787 1289
mp 11687 11788 1289
mp 11693 11789 1289
mp 4579 11750 11790
mp 11677 1289 11791
+ 11685 5
= 11686 11793
= 1734 42
imp 11795 11677
spec 11192 5 11193
spec 11796 11685 11797
= 11755 1
= 11701 11757
subst 4441 127 17 11791 4443
refl 11692
law 11802
subst 11800 17 127 11801 11803
= 1 11701
subst 11805 11692 460 1289 11803
subst 2744 11692 11793 11804 11806
subst 11799 460 11793 11807 1289
mp 11794 11798 11808
mp 275 11792 11809
intro 11810
intro 11811
mp 11693 1289 1289
intro 11813
intro 11814
mp 11695 1289 11815
intro 11816
dne 11817
mp 11693 11812 11818
intro 11819
mp 173 1289 1289
intro 11821
intro 11822
mp 11695 1289 11823
intro 11824
dne 11825
mp 173 11820 11826
intro 11827
+ 644 17
= 11829 545
imp 11830 89
imp 2394 11831
imp 11832 89
subst 11833 232 193 1289 1289
mp 11696 11828 11834
intro 11835
mp 11687 1289 1289
intro 11837
intro 11838
mp 11689 1289 11839
intro 11840
dne 11841
mp 11687 11836 11842
intro 11843
mp 11684 1289 1289
intro 11845
intro 11846
mp 11689 1289 11847
intro 11848
dne 11849
mp 11684 11844 11850
intro 11851
= 1399 5
imp 11853 89
all 11854
imp 11855 89
+ 4965 127
= 11857 545
imp 11858 89
imp 11856 11859
imp 11860 89
subst 11861 232 193 1289 1289
mp 11690 11852 11862
mp 11680 1289 11863
intro 11864
gen 11865
mp 11660 11676 11866
intro 11867
dne 11868
intro 11869
intro 11870
gen 11871
gen 11872
gen 11873
gen 11874
gen 11875
gen 11876
mp 287 11657 11877
intro 11878
s 11196
+ 11880 1
= 11881 11196
imp 11882 89
all 11883
imp 11884 89
spec 181 239 1289
+ 11214 1
= 11887 11196
imp 11888 89
all 11889
imp 11890 89
= 11881 11214
imp 11892 89
all 11893
imp 11894 89
+ 10485 232
s 11896
+ 11897 1
* 540 17
+ 11899 127
= 11898 11900
imp 11901 89
all 11902
imp 11903 89
+ 11900 1
= 11905 5
imp 11906 89
all 11907
imp 11908 89
= 11898 5
imp 11910 89
all 11911
imp 11912 89
imp 11909 11913
imp 11904 11914
* 1101 127
+ 11916 460
s 11917
+ 11918 1
= 11919 17
imp 11920 89
all 11921
imp 11922 89
= 11919 5
imp 11924 89
all 11925
imp 11926 89
imp 108 11927
imp 11923 11928
all 11929
s 239
spec 125 11931 1289
spec 11930 242 11932
spec 11915 239 11933
+ 8367 233
+ 11935 1
= 11936 11214
imp 11937 89
all 11938
imp 11939 89
= 11881 11935
imp 11941 89
all 11942
imp 11943 89
+ 10485 540
= 11898 11945
imp 11946 89
all 11947
imp 11948 89
+ 11945 1
= 11950 5
imp 11951 89
all 11952
imp 11953 89
imp 11954 11913
imp 11949 11955
spec 11930 10851 11932
spec 11956 242 11957
+ 8367 230
+ 11959 1
= 11960 11935
imp 11961 89
all 11962
imp 11963 89
= 11881 11959
imp 11965 89
all 11966
imp 11967 89
+ 10485 233
= 11898 11969
imp 11970 89
all 11971
imp 11972 89
+ 11969 1
= 11974 5
imp 11975 89
all 11976
imp 11977 89
imp 11978 11913
imp 11973 11979
+ 238 253
spec 11930 11981 11932
spec 11980 10851 11982
= 11931 11981
= 11880 1
imp 11985 11913
spec 110 11931 1289
spec 11986 11981 11987
= 1 11959
addS 238 112
law 11990
refl 11981
law 11992
subst 11989 11981 11931 11991 11993
mp 11984 11988 11994
mp 11968 11983 11995
+ 8367 1
= 11997 8367
imp 11998 89
all 11999
imp 12000 89
+ 10485 1
= 12002 10485
imp 12003 89
all 12004
imp 12005 89
+ 10485 5
= 11974 12007
imp 12008 89
all 12009
imp 12010 89
imp 11856 12011
imp 12006 12012
+ 11916 1
= 12014 11916
imp 12015 89
all 12016
imp 12017 89
+ 11916 17
+ 12019 1
+ 11916 5
= 12020 12021
imp 12022 89
all 12023
imp 12024 89
imp 108 12025
imp 12018 12026
all 12027
+ 2817 1
= 12029 112
imp 12030 89
all 12031
imp 12032 89
+ 2817 17
+ 12034 1
= 12035 135
imp 12036 89
all 12037
imp 12038 89
imp 108 12039
imp 12033 12040
all 12041
all 12042
spec 144 238 1289
spec 12043 238 12044
spec 12028 253 12045
spec 12013 230 12046
spec 92 238 1289
mp 12001 12047 12048
mp 237 12049 1289
mp 11964 11996 12050
mp 11944 11958 12051
+ 617 1
= 12053 11214
imp 12054 89
all 12055
imp 12056 89
= 11936 617
imp 12058 89
all 12059
imp 12060 89
= 11950 11899
imp 12062 89
all 12063
imp 12064 89
+ 11899 1
= 12066 5
imp 12067 89
all 12068
imp 12069 89
imp 12070 11954
imp 12065 12071
+ 11916 1101
+ 12073 1
= 12074 17
imp 12075 89
all 12076
imp 12077 89
= 12074 5
imp 12079 89
all 12080
imp 12081 89
imp 108 12082
imp 12078 12083
all 12084
spec 125 10851 1289
spec 12085 241 12086
spec 12072 242 12087
* 233 168
+ 12089 1
= 12090 617
imp 12091 89
all 12092
imp 12093 89
= 11936 12089
imp 12095 89
all 12096
imp 12097 89
* 540 253
= 11950 12099
imp 12100 89
all 12101
imp 12102 89
+ 12099 1
= 12104 5
imp 12105 89
all 12106
imp 12107 89
imp 12108 11954
imp 12103 12109
spec 12085 10847 12086
spec 12110 241 12111
= 10851 10847
= 11935 1
imp 12114 11954
spec 110 10851 1289
spec 12115 10847 12116
= 1 12089
mulS 230 5
law 12119
refl 10847
law 12121
subst 12118 10847 10851 12120 12122
mp 12113 12117 12123
mp 12098 12112 12124
= 12104 1400
imp 12126 89
all 12127
imp 12128 89
imp 2394 12129
imp 10484 12130
= 2703 1101
imp 12132 89
all 12133
imp 12134 89
* 1101 17
+ 12136 1
= 12137 1452
imp 12138 89
all 12139
imp 12140 89
imp 108 12141
imp 12135 12142
all 12143
= 2716 112
imp 12145 89
all 12146
imp 12147 89
* 1339 17
+ 12149 1
= 12150 148
imp 12151 89
all 12152
imp 12153 89
imp 108 12154
imp 12148 12155
all 12156
all 12157
spec 157 230 1289
spec 12158 230 12159
spec 12144 6 12160
spec 12131 1 12161
mp 10480 12162 10518
mp 186 12163 1289
mp 12094 12125 12164
mp 12061 12088 12165
= 242 242
spec 12055 17 1289
mp 12167 12168 11328
intro 12169
mp 12057 12166 12170
mp 11940 12052 12171
mp 11895 11934 12172
= 242 239
= 11214 1
imp 12175 11909
spec 110 242 1289
spec 12176 239 12177
= 1 11196
refl 239
law 12180
subst 12179 239 232 1289 12181
subst 12175 232 239 12182 1289
mp 12174 12178 12183
mp 11891 12173 12184
mp 11885 11886 12185
intro 12186
imp 204 89
spec 228 1 1289
spec 227 5 12189
mp 12188 12190 1289
mp 186 12187 12191
intro 12192
dne 12193
intro 12194
intro 12195
intro 12196
gen 12197
gen 12198
gen 12199
gen 12200
gen 12201
gen 12202
mp 252 11879 12203
intro 12204
imp 6991 89
spec 209 5 6973
imp 732 724
spec 206 5 1289
spec 12208 1 12209
mp 200 12210 1289
mp 204 12207 12211
spec 9532 1 9533
subst 6991 1 5 1289 6993
mp 104 12213 12214
mp 108 1289 12215
intro 12216
mp 12206 12212 12217
intro 12218
gen 12219
gen 12220
mp 229 12205 12221
intro 12222
spec 198 1 1289
spec 11387 1 11388
mp 220 12225 1289
subst 6991 1 0 1289 6993
mp 1320 12226 12227
intro 12228
mp 192 12224 12229
intro 12230
gen 12231
mp 222 12223 12232
intro 12233
spec 3800 1 3801
spec 6744 5 12235
spec 2636 1 2637
mp 108 12237 1289
mp 187 12238 1289
mp 186 12236 12239
mp 204 12240 1289
mp 3782 3783 12241
intro 12242
dne 12243
intro 12244
intro 12245
gen 12246
gen 12247
mp 215 12234 12248
intro 12249
mp 192 12224 1289
= 231 112
imp 12252 89
all 12253
imp 12254 89
spec 12253 1 1289
+ 230 5
= 12257 1
= 1 133
refl 135
law 12260
subst 12259 135 17 1289 12261
subst 4952 17 135 12262 4959
= 12257 128
+ 51 3546
+ 112 193
+ 127 6
= 1 12267
= 12267 1
+ 112 216
+ 127 5302
= 12271 1
+ 51 113
+ 51 3360
= 12274 216
spec 1735 1 1736
refl 12273
law 12277
subst 12275 113 3546 12276 12278
+ 127 216
+ 51 128
= 12280 12281
spec 5546 51 5547
spec 12282 1 12283
subst 12272 12273 12265 12279 12284
= 12267 128
refl 12266
law 12287
subst 12286 193 216 7761 12288
subst 12269 12270 12265 12285 12289
subst 12268 12266 12265 12290 12288
+ 1697 1
+ 5283 5
= 12293 1
+ 5283 1
= 12295 12281
spec 7146 112 7147
spec 12296 1 12297
subst 12294 12273 12265 12279 12298
= 12257 13
refl 254
law 12301
subst 12300 253 1697 1757 12302
subst 12258 12292 12265 12299 12303
subst 12258 12265 12266 12291 12304
subst 12264 193 5 8516 12305
subst 12258 135 17 12263 12306
mp 6739 12256 12307
intro 12308
mp 12255 1289 12309
intro 12310
gen 12311
mp 196 12251 12312
intro 12313
dne 12314
mp 6742 1289 12315
intro 12316
= 112 113
= 1 1741
refl 7718
law 12320
subst 12319 7718 17 8133 12321
subst 12318 0 1 12227 12322
subst 1220 25 5 1289 12323
mp 37 1289 12324
intro 12325
dne 12326
mp 6742 1289 12327
intro 12328
mp 192 12317 12329
intro 12330
dne 12331
mp 6742 1289 12332
intro 12333
gen 12334
mp 107 1289 12335
intro 12336
dne 12337
intro 12338
intro 12339
gen 12340
gen 12341
mp 211 12250 12342
intro 12343
imp 186 89
= 8 168
imp 12346 89
all 12347
imp 12348 89
imp 12345 12349
all 12350
imp 206 12351
all 12352
imp 97 89
imp 12354 9297
all 12355
ind 206
mp 97 1289 6750
intro 12358
dne 12359
intro 12360
gen 12361
mp 12356 12357 12362
= 25 253
imp 12364 89
all 12365
imp 12366 89
spec 175 1 1289
spec 174 17 12368
imp 9359 766
spec 12370 1 1289
imp 934 11684
spec 175 17 1289
spec 12372 1 12373
mp 121 12374 1289
subst 3797 193 5 8516 12375
mp 6742 1289 12376
intro 12377
mp 732 12371 12378
mp 724 12369 12379
subst 9355 193 5 8516 12380
mp 12367 1289 12381
intro 12382
gen 12383
mp 196 12251 12384
intro 12385
dne 12386
mp 12349 1289 12387
intro 12388
spec 97 6 1289
subst 9280 0 1 12227 12390
mp 12349 1289 12391
intro 12392
mp 192 12389 12393
intro 12394
dne 12395
intro 12396
gen 12397
intro 12398
gen 12399
mp 12353 12363 12400
mp 207 12344 12401
intro 12402
= 193 0
imp 12404 89
= 6 193
imp 12406 89
all 12407
imp 12408 89
imp 12405 12409
imp 198 12410
all 12411
= 0 0
imp 12413 89
= 0 193
imp 12415 89
all 12416
imp 12417 89
imp 12414 12418
ind 198
mp 12413 1289 1329
intro 12421
dne 12422
intro 12423
mp 12419 12420 12424
= 193 193
spec 12407 1 1289
refl 193
law 12428
mp 12426 12427 12429
intro 12430
intro 12431
intro 12432
gen 12433
mp 12412 12425 12434
mp 199 12403 12435
intro 12436
mp 186 12236 1289
spec 110 1 1289
spec 109 5 12439
subst 1338 5 1 1289 1765
mp 6991 12440 12441
mp 204 12438 12442
mp 3782 3783 12443
intro 12444
intro 12445
gen 12446
gen 12447
mp 190 12437 12448
intro 12449
nz 1
law 12451
+ 5 193
= 12453 7716
+ 1 6
= 12455 1770
= 6 0
imp 12456 12457
+ 1 168
= 12459 13
= 168 5
imp 12460 12461
all 12462
spec 46 193 1289
spec 12463 0 12464
spec 12458 5 12465
+ 17 6
= 12467 1
= 1 7718
refl 7716
law 12470
subst 12469 7716 5 7722 12471
subst 7694 5 7716 12472 1289
+ 17 5302
= 12474 1
+ 17 216
= 12476 7704
spec 5390 51 5391
spec 12477 1 12478
subst 12475 6598 7691 7702 12479
= 12467 25
refl 12453
law 12482
subst 12481 193 216 7761 12483
subst 12468 6597 7691 12480 12484
subst 12468 7691 7 7737 12485
subst 12468 7 7716 12473 12486
mp 12454 12466 12487
mp 12404 12452 12488
mp 89 1289 12489
intro 12490
gen 12491
mp 179 1289 12492
intro 12493
dne 12494
intro 12495
gen 12496
mp 182 12450 12497
intro 12498
spec 9642 1 1289
+ 253 5
= 12501 193
= 1 135
refl 25
law 12504
subst 12503 25 5 1289 12505
subst 1338 5 25 12506 1765
= 12501 1
+ 51 42
s 25
s 135
= 1 12511
= 12511 1
+ 42 51
+ 5 112
+ 12515 51
= 12516 1
+ 1 7695
spec 6599 17 6601
+ 1 7713
+ 5 1733
= 12521 8
refl 12520
law 12523
subst 12522 7713 7695 8128 12524
+ 12515 1
= 12526 5388
spec 22 17 5083
spec 12527 51 12528
subst 12517 12520 12518 12525 12529
subst 12517 12518 12509 12519 12530
s 42
= 1 12516
+ 42 0
s 12534
+ 12515 0
s 12536
= 12537 193
add0 42
law 12539
refl 12535
law 12541
subst 12538 12534 42 12540 12542
addS 42 0
law 12544
subst 12517 12535 12532 12543 12545
refl 12514
law 12547
subst 12533 12514 12532 12546 12548
= 12511 193
spec 3547 1 3548
refl 12510
law 12552
subst 12550 25 42 12551 12553
subst 12513 12532 12514 12549 12554
subst 12513 12514 12509 12531 12555
subst 12512 12510 12509 12556 12553
+ 1697 5
= 12558 1
+ 51 135
= 12560 216
refl 7704
law 12562
subst 12561 25 42 12551 12563
= 12292 12273
spec 7146 17 7147
spec 12565 1 12566
subst 12559 7704 12509 12564 12567
= 12501 13
refl 169
law 12570
subst 12569 168 7695 8143 12571
subst 12508 7703 12509 12568 12572
subst 12508 12509 12510 12557 12573
subst 12502 25 5 12507 12574
mp 170 12500 12575
intro 12576
mp 9644 1289 12577
intro 12578
gen 12579
mp 107 1289 12580
intro 12581
dne 12582
intro 12583
gen 12584
gen 12585
mp 176 12499 12586
intro 12587
spec 130 1 1289
+ 113 5
= 12590 18
= 5854 113
= 3360 112
imp 12592 12593
= 3222 8
= 3221 5
imp 12595 12596
all 12597
spec 40 113 1289
spec 12598 17 12599
spec 12594 5 12600
+ 3360 17
= 12602 1
+ 1 12515
+ 133 5
= 1 12605
= 12605 1
+ 17 127
+ 12608 5
= 12609 1
+ 5 3546
spec 32 112 5406
+ 17 3360
= 12613 25
refl 5388
law 12615
subst 12614 113 3546 12276 12616
+ 12608 1
+ 17 128
= 12618 12619
spec 5040 112 5041
spec 12620 1 12621
subst 12610 5388 12611 12617 12622
subst 12610 12611 12604 12612 12623
= 12605 13
spec 1735 5 1736
refl 159
law 12627
subst 12625 135 12515 12626 12628
subst 12607 12526 12604 12624 12629
subst 12606 159 12604 12630 12628
+ 3546 5
+ 5 127
+ 12633 17
= 12634 1
+ 1 135
+ 5 133
= 12637 8
refl 12636
law 12639
subst 12638 135 12515 12626 12640
+ 12633 1
= 12642 5555
spec 22 112 5083
spec 12643 5 12644
subst 12635 12636 12604 12641 12645
= 12602 42
refl 12590
law 12648
subst 12647 113 3546 12276 12649
subst 12603 12632 12604 12646 12650
subst 12603 12604 159 12631 12651
subst 12603 159 18 1289 12652
mp 12591 12601 12653
mp 114 12589 12654
intro 12655
mp 132 1289 12656
intro 12657
gen 12658
mp 162 1289 12659
intro 12660
dne 12661
intro 12662
gen 12663
gen 12664
gen 12665
mp 167 12588 12666
intro 12667
= 11490 146
imp 12669 89
all 12670
imp 12671 89
* 460 127
+ 12673 1
= 12674 11489
imp 12675 89
all 12676
imp 12677 89
+ 1137 5637
+ 11489 12679
= 12680 146
spec 12676 12679 1289
+ 2137 64
+ 12673 12683
= 12684 644
= 1 4921
refl 854
law 12687
subst 12686 854 127 1289 12688
subst 4441 127 854 12689 4443
* 4921 5
+ 2137 12691
+ 12673 12692
* 4921 1
= 12693 12694
= 1 3360
refl 113
law 12697
subst 12696 113 17 1289 12698
subst 4952 17 113 12699 4959
= 12693 1
+ 1137 1070
+ 4965 12702
+ 64 12703
* 854 113
* 4921 3360
= 1 12706
= 12706 1
+ 5 232
* 12709 3546
+ 17 460
* 12711 12633
= 12712 1
+ 64 1137
+ 4965 1070
+ 12714 12715
+ 5787 2137
+ 461 1800
+ 12717 12718
= 12719 1
+ 1137 12715
+ 64 12721
+ 2137 12718
+ 5787 12723
= 12724 5805
+ 2137 5010
+ 461 7131
= 12726 12727
spec 8187 4965 8188
spec 12728 1070 12729
refl 12722
law 12731
subst 12725 12721 12703 12730 12732
+ 12717 1
+ 5787 7131
= 12734 12735
spec 5921 1137 5922
spec 12736 12715 12737
subst 12720 12722 12704 12733 12738
* 5 3546
* 232 3546
+ 12740 12741
* 17 12633
* 460 12633
+ 12743 12744
= 12745 1
+ 12714 12741
+ 12717 12744
= 12748 12734
= 12744 1
+ 5299 11489
+ 1155 12673
= 12752 1
+ 4965 11489
+ 461 12673
= 12755 5010
spec 1774 112 1775
refl 12754
law 12758
subst 12756 11489 1070 12757 12759
+ 1 12673
= 12752 12761
refl 12751
law 12763
subst 12762 5299 4965 5619 12764
subst 12753 12754 12715 12760 12765
* 460 8
+ 1155 1772
= 12767 12768
* 545 8
+ 1207 8331
= 12770 12771
all 12772
spec 74 232 1289
spec 12773 1 12774
spec 12769 112 12775
subst 12750 12751 12715 12766 12776
refl 12747
law 12778
subst 12749 12741 12715 12777 12779
+ 1 12744
= 12745 12781
= 12743 1
+ 59 1137
+ 69 2137
= 12785 8007
refl 12784
law 12787
subst 12786 59 64 7191 12788
spec 5151 1 5152
spec 72 112 12790
subst 12783 12784 12714 12789 12791
refl 12742
law 12793
subst 12782 12740 12714 12792 12794
subst 12746 12747 12716 12780 12795
* 12711 1
+ 70 1772
= 12797 12798
* 135 1
+ 698 59
= 12800 12801
all 12802
spec 80 5 1289
spec 12803 232 12804
spec 12799 3546 12805
subst 12713 12742 12716 12796 12806
subst 12713 12716 12704 12739 12807
* 12709 113
* 12711 3360
= 12810 12797
refl 12809
law 12812
subst 12811 113 3546 12276 12813
* 1 3360
= 12706 12815
spec 5245 5 5246
refl 12705
law 12818
subst 12816 854 12709 12817 12819
subst 12708 12809 12710 12814 12820
subst 12708 12710 12704 12808 12821
subst 12707 12705 12704 12822 12819
+ 4965 1137
+ 64 12824
+ 1070 12825
+ 461 2137
+ 5787 12827
+ 1800 12828
= 12829 1
+ 1070 12824
+ 64 12831
+ 1800 12827
+ 5787 12833
= 12834 5805
= 12833 1
+ 1070 1137
+ 4965 12837
+ 1800 2137
+ 461 12839
= 12840 5010
+ 1800 1
+ 1 1800
= 12842 12843
spec 15 1070 1289
spec 12844 1137 12845
refl 12838
law 12847
subst 12841 12837 12702 12846 12848
+ 1800 5010
+ 461 12842
= 12850 12851
+ 2072 8
+ 2072 1
+ 5 12854
= 12853 12855
all 12856
spec 34 1070 1289
spec 12857 4965 12858
spec 12852 1137 12859
subst 12836 12838 12703 12849 12860
refl 12832
law 12862
subst 12835 12831 12703 12861 12863
+ 1800 5805
+ 5787 12842
= 12865 12866
spec 12857 64 12858
spec 12867 12824 12868
subst 12830 12832 12704 12864 12869
* 854 1
+ 1137 12871
+ 1070 12872
+ 1800 12692
= 12874 12842
= 12692 1
+ 64 4965
+ 1137 12877
+ 5787 461
+ 2137 12879
= 12880 1
+ 1137 4965
+ 64 12882
+ 2137 461
+ 5787 12884
= 12885 5805
spec 8008 4965 8009
refl 12883
law 12888
subst 12886 12882 12824 12887 12889
+ 2137 5805
= 12891 12735
spec 8187 64 8188
spec 12892 4965 12893
subst 12881 12883 12825 12890 12894
= 12692 7131
= 12691 1
* 12709 1
* 12711 5
= 12899 1
+ 59 5299
+ 69 1155
= 12902 1
+ 64 5299
+ 5787 1155
= 12905 5805
refl 12904
law 12907
subst 12906 5299 4965 5619 12908
= 12902 5623
refl 12901
law 12911
subst 12910 59 64 7191 12912
subst 12903 12904 12877 12909 12913
spec 12799 1 12805
subst 12900 12901 12877 12914 12915
= 12691 64
refl 12871
law 12918
subst 12917 854 12709 12817 12919
subst 12897 12898 12877 12916 12920
refl 12872
law 12922
subst 12896 12871 12877 12921 12923
subst 12876 12878 12825 12895 12924
refl 12873
law 12926
subst 12875 12872 12825 12925 12927
+ 1 12692
= 12693 12929
+ 11489 12872
refl 12931
law 12932
subst 12930 11489 1070 12757 12933
subst 12701 12873 12826 12928 12934
subst 12701 12826 12704 12870 12935
subst 12701 12704 12705 12823 12936
subst 12695 113 17 12700 12937
subst 12685 854 127 12690 12938
mp 12681 12682 12939
intro 12940
mp 12678 1289 12941
intro 12942
gen 12943
mp 116 1289 12944
intro 12945
dne 12946
mp 12672 1289 12947
intro 12948
gen 12949
mp 131 1289 12950
intro 12951
dne 12952
intro 12953
intro 12954
gen 12955
gen 12956
gen 12957
gen 12958
mp 158 12668 12959
intro 12960
+ 232 112
+ 12962 1
= 12963 133
imp 12964 89
all 12965
imp 12966 89
+ 460 127
+ 12968 1
= 12969 12962
imp 12970 89
all 12971
imp 12972 89
+ 12962 8
= 12974 133
spec 12971 8 1289
+ 12968 18
= 12977 3546
+ 4921 1
= 12977 12979
= 12977 1
+ 112 232
+ 5 12982
+ 1 12983
+ 854 113
+ 4921 3360
= 1 12986
= 12986 1
+ 12709 3546
+ 12711 12633
= 12990 1
+ 1 12982
+ 5 12992
spec 32 12982 5406
+ 232 3546
+ 5 12995
+ 460 12633
+ 17 12997
= 12998 25
= 12997 1
+ 1 12962
+ 5 12968
= 13002 8
spec 5245 112 5246
refl 13001
law 13005
subst 13003 12962 12982 13004 13006
+ 460 8
+ 5 3282
= 13008 13009
+ 545 8
+ 5 3297
= 13011 13012
all 13013
spec 34 232 1289
spec 13014 1 13015
spec 13010 112 13016
subst 13000 13001 12992 13007 13017
refl 12996
law 13019
subst 12999 12995 12992 13018 13020
+ 12711 1
+ 17 3282
= 13022 13023
spec 5040 232 5041
spec 13024 3546 13025
subst 12991 12996 12993 13021 13026
subst 12991 12993 12984 12994 13027
+ 12709 113
+ 12711 3360
= 13030 13022
refl 13029
law 13032
subst 13031 113 3546 12276 13033
+ 1 3360
= 12986 13035
refl 12985
law 13037
subst 13036 854 12709 12817 13038
subst 12988 13029 12989 13034 13039
subst 12988 12989 12984 13028 13040
subst 12987 12985 12984 13041 13038
+ 12982 13
+ 127 460
+ 13044 5092
= 13045 1
+ 1 12709
+ 112 13047
+ 5 12711
+ 127 13049
= 13050 1
+ 112 12709
+ 1 13052
+ 127 12711
+ 5 13054
= 13055 8
+ 127 25
= 13057 12619
spec 5546 5 5547
spec 13058 232 13059
refl 13053
law 13061
subst 13056 13052 12983 13060 13062
spec 5556 12709 5557
subst 13051 13053 12984 13063 13064
+ 232 13
+ 112 13066
+ 460 5092
+ 127 13068
= 13069 128
= 13068 1
+ 1 854
+ 5 4921
= 13073 8
refl 13072
law 13075
subst 13074 854 12709 12817 13076
spec 13010 5 13016
subst 13071 13072 13047 13077 13078
refl 13067
law 13080
subst 13070 13066 13047 13079 13081
+ 13044 1
+ 127 3282
= 13083 13084
+ 854 1
= 13086 5543
all 13087
spec 23 112 1289
spec 13088 232 13089
spec 13085 13 13090
subst 13046 13067 13048 13082 13091
subst 13046 13048 12984 13065 13092
+ 12982 8
+ 13044 18
= 13095 13083
refl 13094
law 13097
subst 13096 8 13 5348 13098
+ 1 18
= 12977 13100
refl 12974
law 13102
subst 13101 12962 12982 13004 13103
subst 12981 13094 13043 13099 13104
subst 12981 13043 12984 13093 13105
subst 12981 12984 12985 13042 13106
subst 12980 113 17 12700 13107
subst 12978 854 127 12690 13108
mp 12975 12976 13109
intro 13110
mp 12973 1289 13111
intro 13112
gen 13113
mp 116 1289 13114
intro 13115
dne 13116
mp 12967 1289 13117
intro 13118
gen 13119
mp 131 1289 13120
intro 13121
dne 13122
intro 13123
intro 13124
gen 13125
gen 13126
gen 13127
gen 13128
mp 145 12961 13129
intro 13130
= 5554 17
spec 9555 8 1289
+ 232 18
= 13134 1
= 13134 13
= 1 3221
subst 13137 3360 112 1289 3367
refl 112
law 13139
subst 6933 112 3360 13138 13140
+ 1 12633
+ 3221 5
= 1 13143
= 13143 1
+ 3543 5
= 13146 1
+ 5 1734
spec 32 127 5406
+ 17 854
= 13150 25
spec 5315 1 5316
refl 5555
law 13153
subst 13151 128 1734 13152 13154
+ 3543 1
+ 17 1704
= 13156 13157
spec 5040 127 5041
spec 13158 1 13159
subst 13147 5555 13148 13155 13160
subst 13147 13148 13142 13149 13161
= 13143 13
spec 5315 5 5316
refl 5854
law 13165
subst 13163 3360 12633 13164 13166
subst 13145 12642 13142 13162 13167
subst 13144 5854 13142 13168 13166
+ 127 13
+ 232 5092
= 13171 1
+ 5 3221
= 13173 8
refl 13035
law 13175
subst 13174 3360 12633 13164 13176
all 13010
spec 34 127 1289
spec 13178 1 13179
spec 5545 5 13180
subst 13172 13035 13142 13177 13181
= 13134 1704
refl 5554
law 13184
subst 13183 8 13 5348 13185
subst 13135 13170 13142 13182 13186
subst 13135 13142 5854 13169 13187
subst 13136 3360 112 13141 13188
subst 13135 113 17 12700 13189
mp 13132 13133 13190
intro 13191
mp 9557 1289 13192
intro 13193
gen 13194
mp 116 1289 13195
intro 13196
dne 13197
mp 4585 1289 13198
intro 13199
gen 13200
mp 116 1289 13201
intro 13202
dne 13203
intro 13204
intro 13205
gen 13206
gen 13207
gen 13208
mp 126 13131 13209
intro 13210
= 7716 1
spec 106 0 1289
= 7718 1
subst 13214 5 1 1289 7722
mp 13212 13213 13215
intro 13216
intro 13217
gen 13218
gen 13219
mp 111 13211 13220
intro 13221
= 7743 193
spec 100 51 1289
= 1 6
subst 13225 193 216 7761 12429
subst 7747 216 193 13226 7745
mp 13223 13224 13227
intro 13228
gen 13229
mp 103 13222 13230
intro 13231
spec 95 1 1289
spec 3 1 1289
mp 3 13233 13234
intro 13235
gen 13236
mp 98 13232 13237
intro 13238
= 1770 1
spec 90 0 1289
mp 13240 13241 7751
intro 13242
gen 13243
mp 93 13239 13244
intro 13245
* 69 193
* 5 193
* 17 13248
= 13247 13249
imp 84 13250
all 13251
* 59 0
* 1 0
* 5 13254
= 13253 13255
ind 84
* 69 0
= 13258 1
* 5 0
* 17 0
= 13261 70
= 1 13260
mul0 1
law 13264
refl 13254
law 13266
subst 13263 13254 0 13265 13267
refl 13260
law 13269
subst 13262 0 13254 13268 13270
= 1 13261
mul0 5
law 13273
subst 13272 13260 0 13274 13270
subst 1320 13260 13255 13271 13275
mul0 59
law 13277
subst 13259 0 13255 13276 13278
mp 13256 13257 13279
* 299 6
= 13281 1
+ 82 69
* 299 5
+ 13284 299
= 13285 1
+ 83 69
+ 8438 299
= 13288 1
+ 59 5
* 17 13290
+ 69 17
* 112 13292
= 13293 698
* 17 6
= 1 13295
mulS 5 1
law 13297
refl 13248
law 13299
subst 13296 13248 13290 13298 13300
refl 13291
law 13302
subst 13294 13290 13248 13301 13303
= 1 13293
* 112 335
+ 8438 698
= 13306 13307
spec 5987 59 5988
spec 13308 5 13309
subst 13305 13291 13287 13310 13303
subst 13289 13291 13249 13304 13311
= 13285 7496
refl 13283
law 13314
subst 13313 82 83 1289 13315
subst 13286 13287 13249 13312 13316
mulS 69 1
law 13318
subst 13282 13283 13249 13317 13319
intro 13320
gen 13321
mp 13252 13280 13322
gen 13323
gen 13324
mp 87 13246 13325
intro 13326
+ 112 17
* 13328 5
= 13329 1
* 1 18
* 5 13328
= 13332 1
+ 7099 64
+ 1137 5787
= 13335 1
+ 70 64
+ 148 5787
= 13338 313
spec 66 1 1289
spec 65 5 13340
refl 13337
law 13342
subst 13339 64 59 13341 13343
+ 1 5787
= 13335 13345
spec 65 17 13340
refl 13334
law 13348
subst 13346 7099 70 13347 13349
subst 13336 13337 77 13344 13350
* 5 113
+ 1137 59
= 13352 13353
spec 73 17 5188
spec 13354 5 13355
subst 13333 13334 77 13351 13356
* 13328 1
* 1 13328
= 13358 13359
spec 66 18 1289
spec 13360 1 13361
subst 13330 13331 77 13357 13362
gen 13363
gen 13364
gen 13365
mp 81 13327 13366
intro 13367
* 17 12453
* 17 193
+ 69 13370
= 13369 13371
imp 72 13372
all 13373
* 5 1770
+ 59 13260
= 13375 13376
ind 72
* 17 7716
= 13379 1
= 69 1
+ 59 0
+ 69 0
= 13383 335
refl 13382
law 13385
subst 13384 0 13260 13275 13386
= 1 13383
add0 59
law 13389
subst 13388 13382 59 13390 13386
subst 13381 13382 13376 13387 13391
= 13379 70
refl 13375
law 13394
subst 13393 1770 1 7751 13395
subst 13380 59 13376 13392 13396
mp 13377 13378 13397
* 112 12467
= 13399 1
* 17 9
s 18
* 112 13402
= 13403 1
+ 68 17
* 112 18
+ 13406 112
= 13407 1
+ 71 17
+ 299 148
+ 13410 112
= 13411 1
+ 70 17
+ 69 13413
+ 148 112
+ 299 13415
= 13416 300
* 112 6
= 1 13418
mulS 17 1
law 13420
refl 13370
law 13422
subst 13419 13370 13413 13421 13423
refl 13414
law 13425
subst 13417 13413 13370 13424 13426
+ 13410 1
+ 299 313
= 13428 13429
+ 11474 1
+ 259 8
= 13431 13432
all 13433
spec 23 69 1289
spec 13434 70 13435
spec 13430 17 13436
subst 13412 13414 13371 13427 13437
= 13407 3546
refl 13405
law 13440
subst 13439 68 71 1289 13441
subst 13408 13409 13371 13438 13442
mulS 17 8
law 13444
subst 13404 13405 13371 13443 13445
= 13399 698
addS 5 1
law 13448
refl 13369
law 13450
subst 13447 12453 9 13449 13451
subst 13400 13401 13371 13446 13452
intro 13453
gen 13454
mp 13374 13398 13455
gen 13456
gen 13457
mp 75 13368 13458
intro 13459
= 13248 10594
imp 65 13461
all 13462
= 13254 48
ind 65
= 13260 1
* 0 5
= 1 13467
spec 49 1 1289
refl 48
law 13470
subst 13468 48 0 13469 13471
subst 13466 0 48 13472 13265
mp 13464 13465 13473
= 13295 1
= 13292 1
+ 64 5
* 6 17
= 1 13478
spec 62 1 1289
spec 61 5 13480
refl 10594
law 13482
subst 13479 10594 13477 13481 13483
= 13292 42
refl 13290
law 13486
subst 13485 59 64 1289 13487
subst 13476 13477 10594 13484 13488
subst 13475 13290 10594 13489 13298
intro 13490
gen 13491
mp 13463 13474 13492
gen 13493
mp 67 13460 13494
intro 13495
* 6 193
+ 13248 193
= 13497 13498
imp 61 13499
all 13500
+ 13254 0
= 10735 13502
ind 61
= 10739 1
+ 13260 0
= 1 13506
add0 13254
law 13508
refl 13502
law 13510
subst 13507 13502 13254 13509 13511
subst 1320 13254 13502 13512 13268
subst 13505 0 13502 13513 10743
mp 13503 13504 13514
* 168 6
= 13516 1
+ 7972 168
= 13518 1
+ 60 6
+ 69 5
+ 13521 168
= 13522 1
+ 60 5
s 13524
+ 13521 17
s 13526
= 13527 1
+ 13290 1
s 13529
+ 13292 5
s 13531
= 13532 1
+ 13290 193
+ 13292 6
= 13535 12455
refl 13534
law 13537
subst 13536 13290 13248 13301 13538
= 1 13535
addS 13290 1
law 13541
subst 13540 13534 13530 13542 13538
subst 13533 13534 13498 13539 13543
= 13527 193
+ 13521 1
+ 335 5
= 13546 13547
+ 837 1
+ 300 5
= 13549 13550
all 13551
spec 29 59 1289
spec 13552 1 13553
spec 13548 5 13554
refl 13525
law 13556
subst 13545 13524 13529 13555 13557
subst 13528 13530 13498 13544 13558
addS 60 5
law 13560
subst 13523 13525 13498 13559 13561
= 13518 12459
subst 13563 58 60 1289 10860
subst 13519 13520 13498 13562 13564
mulS 6 1
law 13566
subst 13517 10858 13498 13565 13567
intro 13568
gen 13569
mp 13501 13515 13570
gen 13571
mp 63 13496 13572
intro 13573
* 51 193
= 13575 193
imp 56 13576
all 13577
* 51 0
= 13579 0
ind 56
mul0 51
law 13582
mp 13580 13581 13583
* 51 6
= 13585 1
+ 55 51
+ 441 51
= 13588 1
+ 55 0
s 13590
+ 441 0
s 13592
= 13593 1
s 55
= 442 193
refl 13595
law 13597
subst 13596 55 1 1289 13598
= 13593 193
add0 55
law 13601
refl 13591
law 13603
subst 13600 13590 55 13602 13604
subst 13594 13595 193 13599 13605
addS 55 0
law 13607
subst 13589 13591 193 13606 13608
mulS 51 1
law 13610
subst 13586 13587 193 13609 13611
intro 13612
gen 13613
mp 13578 13584 13614
mp 57 13574 13615
intro 13616
= 5134 1
+ 13254 1
+ 13260 5
= 13620 1
= 13620 13
refl 13619
law 13623
subst 13622 13254 0 13265 13624
subst 13621 2 1 13234 13625
mulS 1 0
law 13627
subst 13618 13619 1 13626 13628
gen 13629
mp 54 13617 13630
intro 13631
* 0 193
= 13633 0
imp 49 13634
all 13635
* 0 0
= 13637 0
ind 49
mul0 0
law 13640
mp 13638 13639 13641
* 0 6
= 13643 1
+ 48 0
+ 13467 0
= 13646 1
add0 48
law 13648
subst 13647 48 0 1289 13649
mulS 0 1
law 13651
subst 13644 13645 0 13650 13652
intro 13653
gen 13654
mp 13636 13642 13655
mp 50 13632 13656
intro 13657
= 113 25
imp 13659 9997
= 128 8
= 127 5
imp 13661 13662
all 13663
spec 40 17 1289
spec 13664 5 13665
spec 13660 1 13666
= 135 1
= 12515 1
spec 14 5 7744
subst 13669 13 8 13670 1289
subst 13668 42 8 13671 12551
mp 36 13667 13672
intro 13673
gen 13674
gen 13675
gen 13676
mp 47 13658 13677
intro 13678
+ 17 193
= 13680 12453
imp 13681 37
imp 38 13682
all 13683
= 7716 1770
imp 13685 104
ind 38
subst 13214 1770 1 7751 1289
subst 276 7716 1 13688 12472
intro 13689
mp 13686 13687 13690
= 12510 9
inj 25 8
law 13693
+ 112 6
= 13695 1
subst 13696 12453 9 13449 1289
= 1 13695
addS 17 1
law 13699
refl 13680
law 13701
subst 13698 13680 12510 13700 13702
subst 12513 13680 9 13697 13703
mp 13692 13694 13704
mp 36 1289 13705
intro 13706
intro 13707
gen 13708
mp 13684 13691 13709
gen 13710
gen 13711
mp 41 13679 13712
intro 13713
+ 112 18
= 13715 1
+ 13328 5
= 13717 1
+ 5092 1
+ 17 112
+ 13720 1
= 13721 5832
spec 5040 17 5041
spec 13722 1 13723
= 13717 13
spec 3547 5 3548
refl 19
law 13727
subst 13725 18 5092 13726 13728
subst 13718 13719 31 13724 13729
= 1 13717
+ 13328 1
= 13732 5831
spec 5856 5 5857
spec 13733 1 13734
subst 13731 19 20 13735 13728
subst 13716 19 31 13730 13736
gen 13737
gen 13738
gen 13739
mp 35 13714 13740
intro 13741
+ 17 13
+ 135 17
= 1 13744
spec 5856 1 5857
spec 5039 5 13746
refl 26
law 13748
subst 13745 26 13743 13747 13749
= 13715 113
refl 20
law 13752
subst 13751 8 13 5348 13753
subst 13716 13743 26 13750 13754
subst 13718 20 26 13755 13735
gen 13756
gen 13757
gen 13758
mp 30 13742 13759
intro 13760
+ 18 193
+ 17 12453
= 13762 13763
imp 21 13764
all 13765
+ 8 0
+ 5 1770
= 13767 13768
ind 21
+ 18 0
= 13771 1
= 18 25
= 1 7716
refl 1770
law 13775
subst 13774 1770 1 7751 13776
refl 8
law 13778
subst 13773 1 1770 13777 13779
add0 8
law 13781
subst 13772 8 13768 13780 13782
mp 13769 13770 13783
+ 13328 6
= 13785 1
s 19
s 13717
= 13788 1
s 20
s 13715
= 13791 1
+ 17 9
+ 112 13402
= 13794 113
= 1 12467
subst 13796 12453 9 13449 12483
refl 13793
law 13798
subst 13795 9 12453 13797 13799
= 1 13794
addS 17 8
law 13802
subst 13801 13793 13790 13803 13799
subst 13792 13793 13763 13800 13804
= 13788 193
refl 13787
law 13807
subst 13806 19 20 1289 13808
subst 13789 13790 13763 13805 13809
addS 18 1
law 13811
subst 13786 13787 13763 13810 13812
intro 13813
gen 13814
mp 13766 13784 13815
gen 13816
gen 13817
mp 24 13761 13818
intro 13819
= 12453 7686
imp 14 13821
all 13822
= 1770 2
ind 14
+ 0 5
= 1 13826
refl 2
law 13828
subst 13827 2 1 13234 13829
subst 13212 1 2 13830 7751
mp 13824 13825 13831
= 13402 1
s 13
= 1 7689
spec 11 1 1289
spec 10 5 13836
subst 13835 7686 13834 13837 7763
= 13402 193
refl 9
law 13840
subst 13839 8 13 1289 13841
subst 13833 13834 7686 13838 13842
subst 12468 9 7686 13843 13449
intro 13844
gen 13845
mp 13823 13832 13846
gen 13847
mp 16 13820 13848
intro 13849
+ 6 193
s 12453
= 13851 13852
imp 10 13853
all 13854
+ 193 0
= 13856 7748
ind 10
+ 6 0
= 13859 1
subst 12406 1 1770 13777 12429
add0 193
law 13862
subst 13860 193 7748 13861 13863
mp 13857 13858 13864
+ 168 6
= 13866 1
s 7
s 7692
= 13869 1
s 9
s 13402
= 13872 193
refl 13871
law 13874
subst 13873 9 12453 13797 13875
= 13869 193
refl 13868
law 13878
subst 13877 7 9 1289 13879
subst 13870 13871 13852 13876 13880
addS 6 1
law 13882
subst 13867 13868 13852 13881 13883
intro 13884
gen 13885
mp 13855 13865 13886
gen 13887
mp 12 13850 13888
intro 13889
+ 0 193
= 13891 193
imp 3 13892
all 13893
+ 0 0
= 13895 0
ind 3
add0 0
law 13898
mp 13896 13897 13899
+ 0 6
= 13901 1
s 2
s 13826
= 13904 193
refl 13903
law 13906
subst 13905 2 1 1289 13907
addS 0 1
law 13909
subst 13902 13903 193 13908 13910
intro 13911
gen 13912
mp 13894 13900 13913
mp 4 13890 13914"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n5) + n6) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((((n0 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n5) + n6) = n4))))) → (n3 = n5))))))))))))) :=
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
