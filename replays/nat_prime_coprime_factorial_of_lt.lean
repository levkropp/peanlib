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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 11
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 1 11
s 33
= 4 34
imp 35 7
all 36
imp 37 7
* 3 34
+ 39 1
= 5 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
s 5
+ 48 3
v n6
= 49 50
imp 51 7
all 52
imp 53 7
* 48 13
s 55
= 28 56
imp 57 7
all 58
imp 59 7
v n4
* 3 56
+ 62 11
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
* 48 11
s 71
+ 72 3
s 48
* 74 13
s 75
= 73 76
imp 77 7
all 78
imp 79 7
* 3 76
+ 81 71
= 61 82
imp 83 7
all 84
imp 85 7
imp 86 7
imp 80 87
imp 88 7
imp 70 89
imp 54 90
all 91
all 92
s 13
+ 94 3
s 61
* 96 11
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 13
= 5 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 111 7
imp 93 112
imp 113 7
imp 114 7
imp 47 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
= 12 61
imp 124 7
all 125
imp 126 7
= 12 5
imp 128 7
all 129
imp 130 7
imp 131 18
imp 127 132
all 133
imp 123 134
all 135
imp 32 136
imp 26 137
all 138
all 139"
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
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 59 51
imp 280 89
all 281
imp 282 89
= 1 51
imp 283 284
all 285
s 51
+ 287 1
= 288 5
imp 289 89
all 290
imp 291 89
imp 284 89
= 1 5
imp 293 294
imp 275 295
all 296
imp 297 89
imp 292 298
imp 299 89
imp 283 89
imp 300 301
all 302
= 7 17
imp 304 89
all 305
imp 306 89
imp 215 307
all 308
all 309
s 142
+ 311 1
v n5
s 313
= 312 314
imp 315 89
all 316
imp 317 89
* 311 5
+ 319 127
= 320 313
* 311 1
+ 322 17
= 323 313
imp 324 219
imp 321 325
imp 318 326
all 327
all 328
all 329
all 330
all 331
all 332
s 127
= 184 334
imp 335 89
all 336
imp 337 89
* 334 1
+ 339 17
= 340 142
imp 341 89
all 342
imp 343 89
imp 344 89
imp 338 345
imp 346 89
= 7 334
imp 348 89
all 349
imp 350 89
+ 339 5
= 352 142
imp 353 89
all 354
imp 355 89
imp 356 89
imp 351 357
imp 358 89
imp 359 119
imp 347 360
all 361
all 362
all 363
all 364
* 183 127
s 366
= 7 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 5
= 142 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
* 367 1
+ 381 5
= 382 142
imp 383 89
all 384
imp 385 89
imp 386 89
imp 371 387
imp 388 89
imp 380 389
all 390
all 391
all 392
all 393
* 334 142
s 395
= 184 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 17
= 313 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
= 7 396
imp 410 89
all 411
imp 412 89
+ 401 5
= 313 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 413 419
imp 420 89
imp 421 119
imp 409 422
all 423
all 424
all 425
all 426
all 427
* 51 5
s 429
= 288 430
imp 431 89
all 432
imp 433 89
* 1 430
+ 435 51
= 17 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
= 184 0
imp 444 89
all 445
imp 446 89
* 183 5
s 448
+ 449 1
s 183
* 451 127
s 452
= 450 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 448
= 142 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 380 466
imp 447 467
all 468
all 469
+ 334 1
= 471 430
imp 472 89
all 473
imp 474 89
+ 435 127
= 17 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 475 481
imp 482 89
imp 483 89
imp 470 484
imp 485 89
imp 486 89
imp 443 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 284
all 496
= 246 6
imp 498 89
all 499
imp 500 89
all 501
= 352 17
imp 503 89
all 504
imp 505 89
imp 506 89
imp 351 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
imp 389 380
all 515
all 516
all 517
all 518
imp 380 89
all 520
imp 521 89
all 522
all 523
all 524
v n6
s 526
= 184 527
imp 528 89
all 529
imp 530 89
imp 531 467
all 532
all 533
s 311
* 535 5
s 536
= 471 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 127
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 534 551
imp 552 89
imp 553 89
imp 443 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
v n7
= 184 563
imp 564 89
all 565
imp 566 89
imp 567 467
all 568
all 569
* 314 5
s 571
= 471 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 127
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 89
imp 570 586
imp 587 89
imp 588 89
imp 443 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
* 183 1
= 5 598
imp 599 89
imp 597 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 562 605
all 606
all 607
imp 231 89
all 609
imp 610 89
imp 611 206
all 612
imp 275 275
imp 102 614
all 615
imp 616 89
imp 92 617
imp 618 89
imp 619 89
imp 102 620
imp 621 89
all 622
imp 250 212
all 624
= 7 127
imp 626 89
all 627
imp 628 89
+ 69 1
= 630 127
imp 631 89
imp 629 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 250 640
all 641
all 642
= 17 0
= 1 127
imp 644 645
= 246 127
imp 647 89
all 648
imp 649 89
* 127 1
+ 651 5
= 652 142
imp 653 89
all 654
imp 655 89
imp 656 89
imp 629 657
imp 658 89
imp 650 659
imp 660 89
imp 646 661
imp 662 89
imp 634 663
all 664
all 665
all 666
all 667
= 5 0
= 1 17
imp 669 670
= 246 17
imp 672 89
all 673
imp 674 89
+ 70 5
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 307 681
imp 682 89
imp 675 683
imp 684 89
imp 671 685
imp 686 89
imp 687 89
all 688
imp 689 89
all 690
all 691
imp 188 123
all 693
all 694
= 59 127
imp 696 89
all 697
imp 698 89
= 59 142
imp 700 89
all 701
imp 702 89
imp 699 275
imp 703 704
all 705
imp 706 89
imp 275 707
imp 708 89
imp 709 89
imp 699 710
imp 711 89
imp 703 275
imp 699 713
all 714
imp 715 89
imp 699 716
imp 717 89
imp 718 89
imp 275 719
imp 720 89
imp 712 721
all 722
all 723
all 724
= 651 17
imp 726 89
all 727
imp 728 89
= 651 18
imp 730 89
all 731
imp 732 89
= 651 5
imp 734 89
all 735
imp 736 89
imp 733 737
imp 729 738
all 739
all 740
all 741
imp 733 729
imp 737 743
all 744
all 745
all 746
+ 17 163
+ 0 651
= 748 749
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 261
all 757
all 758
* 313 5
+ 142 760
* 313 1
+ 127 762
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
+ 127 760
+ 17 762
= 771 772
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
= 761 772
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 779 786
imp 770 787
all 788
all 789
all 790
all 791
* 142 5
+ 127 793
* 142 1
+ 17 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 17 793
+ 127 795
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 803 812
all 813
all 814
all 815
= 795 127
imp 817 89
all 818
imp 819 89
imp 803 779
imp 820 821
all 822
all 823
all 824
all 825
imp 261 756
all 827
all 828
= 59 313
imp 830 89
all 831
imp 832 89
imp 833 275
imp 703 834
all 835
imp 836 89
imp 703 837
imp 838 89
imp 839 89
imp 699 840
imp 841 89
imp 699 834
all 843
imp 844 89
imp 703 845
imp 846 89
imp 847 89
imp 275 848
imp 849 89
imp 842 850
imp 770 851
all 852
all 853
all 854
all 855
imp 644 669
= 7 142
imp 858 89
all 859
imp 860 89
* 127 17
+ 862 1
= 863 142
imp 864 89
imp 861 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 650 870
imp 871 89
imp 857 872
imp 873 89
imp 634 874
all 875
all 876
all 877
all 878
imp 669 206
imp 675 637
imp 881 89
imp 880 882
imp 883 89
imp 884 89
all 885
imp 886 89
all 887
all 888
= 471 313
imp 890 89
all 891
imp 892 89
* 142 127
+ 894 17
= 895 313
imp 896 89
imp 893 897
imp 898 89
= 7 313
imp 900 89
all 901
imp 902 89
+ 793 1
= 904 313
imp 905 89
imp 903 906
imp 907 89
= 127 5
= 17 1
imp 910 89
imp 909 911
imp 912 89
imp 908 913
imp 899 914
all 915
all 916
all 917
all 918
all 919
all 920
imp 663 634
imp 874 922
imp 650 923
all 924
all 925
all 926
all 927
imp 663 631
imp 874 929
all 930
all 931
all 932
all 933
+ 142 651
= 748 935
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 687 942
all 943
all 944
all 945
= 127 0
= 5 17
imp 947 948
= 246 142
imp 950 89
all 951
imp 952 89
= 184 142
imp 954 89
all 955
imp 956 89
+ 795 17
= 958 127
imp 959 89
all 960
imp 961 89
imp 962 89
imp 957 963
imp 964 89
imp 953 965
imp 966 89
imp 949 967
imp 968 89
imp 833 713
all 970
imp 971 89
imp 699 972
imp 973 89
imp 974 89
imp 703 975
imp 976 89
imp 850 977
imp 969 978
all 979
all 980
all 981
all 982
= 25 127
imp 984 89
all 985
imp 986 89
imp 712 89
all 988
imp 989 89
imp 987 990
all 991
all 992
all 993
all 990
all 995
imp 261 737
imp 729 997
all 998
all 999
all 1000
* 862 1
= 1002 163
imp 1003 89
all 1004
imp 1005 89
imp 261 1006
all 1007
all 1008
all 1009
imp 644 89
imp 1006 261
imp 1011 1012
all 1013
all 1014
all 1015
= 651 313
imp 1017 89
all 1018
imp 1019 89
= 651 142
imp 1021 89
all 1022
imp 1023 89
= 59 526
imp 1025 89
all 1026
imp 1027 89
imp 833 703
imp 1028 1029
all 1030
imp 1031 89
imp 1024 1032
imp 1033 89
imp 1034 89
imp 1020 1035
imp 1036 89
* 17 313
= 59 1038
imp 1039 89
all 1040
imp 1041 89
* 17 142
= 59 1043
imp 1044 89
all 1045
imp 1046 89
* 17 127
= 59 1048
imp 1049 89
all 1050
imp 1051 89
imp 1047 1052
imp 1042 1053
imp 1037 1054
all 1055
all 1056
all 1057
all 1058
all 1059
imp 119 261
all 1061
all 1062
imp 275 284
imp 699 1064
all 1065
= 55 17
imp 1067 89
all 1068
imp 1069 89
imp 275 283
imp 699 1071
all 1072
imp 1073 89
imp 97 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1066 1079
all 1080
all 1081
= 651 69
imp 1083 89
all 1084
imp 1085 89
imp 729 1086
all 1087
all 1088
all 1089
imp 699 284
imp 275 1091
all 1092
= 59 862
imp 1094 89
all 1095
imp 1096 89
imp 1097 699
imp 699 1097
imp 1099 89
imp 1098 1100
imp 1101 89
imp 1093 1102
all 1103
all 1104
all 1105
imp 703 284
imp 275 1107
all 1108
imp 1097 275
imp 275 1097
imp 1111 89
imp 1110 1112
imp 1113 89
imp 1109 1114
all 1115
all 1116
all 1117
= 184 526
imp 1119 89
all 1120
imp 1121 89
imp 1122 467
all 1123
all 1124
s 319
= 471 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 127
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1125 1140
imp 1141 89
imp 1142 89
imp 443 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 737 132
imp 1151 1152
all 1153
all 1154
imp 300 1155
all 1156
= 795 17
imp 1158 89
all 1159
imp 1160 89
= 471 127
imp 1162 89
all 1163
imp 1164 89
hyp
spec 196 17 1166
= 471 142
imp 1168 89
all 1169
imp 1170 89
= 312 313
imp 1172 89
all 1173
imp 1174 89
+ 313 1
= 1176 5
imp 1177 89
all 1178
imp 1179 89
= 312 5
imp 1181 89
all 1182
imp 1183 89
imp 1180 1184
imp 1175 1185
+ 314 1
= 1187 17
imp 1188 89
all 1189
imp 1190 89
= 1187 5
imp 1192 89
all 1193
imp 1194 89
imp 123 1195
imp 1191 1196
all 1197
spec 140 183 1166
spec 1198 127 1199
spec 1186 17 1200
mp 1171 1201 1166
= 312 572
imp 1203 89
all 1204
imp 1205 89
+ 577 142
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 89
imp 570 1215
imp 1216 89
imp 1217 89
imp 443 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
v n8
= 184 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 467
all 1232
all 1233
* 527 5
s 1235
= 471 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 127
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1234 1250
imp 1251 89
imp 1252 89
imp 443 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
= 762 5
imp 1262 89
all 1263
imp 1264 89
= 1176 142
imp 1266 89
all 1267
imp 1268 89
imp 1265 1269
imp 1261 1270
* 526 1
= 1272 5
imp 1273 89
all 1274
imp 1275 89
+ 526 1
= 1277 17
imp 1278 89
all 1279
imp 1280 89
imp 1276 1281
imp 1151 1282
all 1283
= 288 142
imp 1285 89
all 1286
imp 1287 89
= 1 142
imp 293 1289
imp 833 1290
all 1291
imp 1292 89
imp 1288 1293
imp 1294 89
spec 1156 127 1166
mp 1295 1296 1166
spec 1284 17 1297
spec 1271 5 1298
mp 1226 1299 1166
mp 1161 1300 1166
mp 147 1202 1301
mp 1165 1167 1302
intro 1303
mp 1292 1166 1166
intro 1305
intro 1306
mp 1294 1166 1307
intro 1308
dne 1309
spec 1291 1 1310
mp 703 1311 1166
mp 293 1312 1166
subst 699 1 127 1313 1166
mp 1161 1304 1314
intro 1315
dne 1316
intro 1317
intro 1318
gen 1319
intro 1320
gen 1321
intro 1322
intro 1323
gen 1324
gen 1325
intro 1326
= 128 183
imp 1328 89
all 1329
imp 1330 89
imp 737 1331
imp 562 1332
all 1333
imp 1154 1334
all 1335
= 25 0
imp 1337 89
all 1338
imp 1339 89
imp 261 1340
imp 495 1341
all 1342
ind 1154
= 70 51
imp 1345 89
all 1346
imp 1347 89
= 288 17
imp 1349 89
all 1350
imp 1351 89
imp 293 670
imp 699 1353
all 1354
imp 1355 89
imp 1352 1356
imp 1357 89
spec 302 5 1166
mp 1358 1359 1166
spec 496 1 1166
mp 495 1361 1166
subst 737 1 51 1362 1166
mp 1348 1360 1363
intro 1364
dne 1365
intro 1366
intro 1367
gen 1368
mp 1343 1344 1369
s 563
= 184 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 467
all 1376
all 1377
s 314
* 1379 5
s 1380
= 471 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 127
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 1394 89
imp 1378 1395
imp 1396 89
imp 1397 89
imp 443 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
= 5 339
imp 1407 89
imp 1261 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1406 1413
spec 607 5 1166
spec 1414 1 1415
mp 562 1416 1166
= 143 334
imp 1418 89
all 1419
imp 1420 89
= 795 334
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
= 128 334
imp 1427 89
all 1428
imp 1429 89
= 143 5
imp 1431 89
all 1432
imp 1433 89
imp 1434 1180
imp 1269 1435
= 1277 5
imp 1437 89
all 1438
imp 1439 89
imp 123 1440
imp 1281 1441
all 1442
spec 140 127 1166
spec 1443 17 1444
spec 1436 183 1445
= 795 5
imp 1447 89
all 1448
imp 1449 89
spec 1271 1 1166
mp 597 1451 1166
* 334 5
= 795 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 1450
imp 1450 1457
imp 1459 89
imp 1458 1460
= 59 311
imp 1462 89
all 1463
imp 1464 89
imp 1465 284
imp 833 1466
all 1467
= 59 314
imp 1469 89
all 1470
imp 1471 89
imp 1472 284
imp 275 1473
all 1474
* 311 17
= 59 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 275
imp 275 1480
imp 1482 89
imp 1481 1483
imp 1484 89
imp 1475 1485
= 59 527
imp 1487 89
all 1488
imp 1489 89
imp 1490 284
imp 275 1491
all 1492
* 314 17
= 59 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 275
imp 275 1498
imp 1500 89
imp 1499 1501
imp 1502 89
imp 1493 1503
all 1504
spec 1117 183 1166
spec 1505 1 1506
spec 1486 127 1507
= 762 311
imp 1509 89
all 1510
imp 1511 89
= 1 313
imp 293 1513
imp 1028 1514
= 288 313
imp 1516 89
all 1517
imp 1518 89
all 1515
imp 1520 89
imp 1519 1521
mp 1520 1166 1166
intro 1523
intro 1524
mp 1522 1166 1525
intro 1526
dne 1527
spec 1515 1 1528
mp 833 1529 1166
mp 293 1530 1166
subst 1472 1 142 1531 1166
mp 1512 1166 1532
intro 1533
dne 1534
intro 1535
intro 1536
gen 1537
mp 1468 1508 1538
mp 1458 1166 1166
intro 1540
intro 1541
mp 1461 1539 1542
intro 1543
dne 1544
subst 1265 5 598 1166 1166
mp 1457 1545 1546
mp 1450 1452 1547
mp 147 1446 1548
spec 117 17 1166
mp 1430 1549 1550
mp 1421 1166 1551
intro 1552
= 183 0
imp 1554 89
imp 207 1180
imp 1265 1556
spec 264 127 1166
spec 1557 183 1558
mp 1425 1559 1166
nz 17
law 1561
mp 1555 1560 1562
mp 1421 1166 1563
intro 1564
mp 1426 1553 1565
intro 1566
dne 1567
intro 1568
mp 599 1166 1166
intro 1570
intro 1571
mp 601 1166 1572
intro 1573
dne 1574
mp 599 1569 1575
intro 1576
mp 597 1166 1166
intro 1578
intro 1579
mp 601 1166 1580
intro 1581
dne 1582
mp 597 1577 1583
intro 1584
mp 602 1585 1166
mp 1421 1166 1586
intro 1587
gen 1588
mp 604 1417 1589
intro 1590
dne 1591
intro 1592
intro 1593
gen 1594
intro 1595
gen 1596
mp 1336 1370 1597
intro 1598
gen 1599
mp 1157 1327 1600
intro 1601
imp 1052 275
imp 275 1052
imp 1604 89
imp 1603 1605
imp 833 284
imp 275 1607
all 1608
* 127 142
= 59 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 699
imp 699 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1609 1619
= 59 161
imp 1621 89
all 1622
imp 1623 89
imp 1624 703
imp 703 1624
imp 1626 89
imp 1625 1627
imp 1628 89
imp 1093 1629
all 1630
spec 1105 5 1166
spec 1631 17 1632
spec 1620 1 1633
mp 1109 1634 1166
mp 1603 1166 1166
intro 1636
intro 1637
mp 1606 1635 1638
intro 1639
dne 1640
* 5 17
* 1 127
= 651 1643
spec 66 17 1166
spec 1644 5 1645
subst 261 69 1642 1646 1166
mp 1052 1641 1647
intro 1648
mp 1110 1166 1649
= 1 862
refl 69
law 1652
subst 1651 69 1642 1646 1653
= 70 127
imp 1655 89
all 1656
imp 1657 89
= 70 163
imp 1659 89
all 1660
imp 1661 89
imp 1658 1662
spec 1089 1 1166
spec 1088 5 1664
spec 1663 17 1665
mp 275 1666 1166
subst 261 1642 69 1654 1667
intro 1668
mp 1111 1650 1669
intro 1670
intro 1671
gen 1672
gen 1673
gen 1674
mp 1118 1602 1675
intro 1676
* 17 51
spec 53 17 1166
= 59 163
imp 1680 89
all 1681
imp 1682 89
imp 699 283
imp 275 1684
all 1685
imp 1686 89
imp 1070 1687
imp 1688 89
imp 1689 89
imp 97 1690
imp 1691 89
= 55 127
imp 1693 89
all 1694
imp 1695 89
imp 703 283
imp 699 1697
all 1698
imp 1699 89
imp 1696 1700
imp 1701 89
imp 1702 89
imp 1070 1703
imp 1704 89
= 59 894
imp 1706 89
all 1707
imp 1708 89
* 142 51
= 59 1710
imp 1711 89
all 1712
imp 1713 89
imp 1709 1714
imp 1624 1715
imp 1705 1716
= 55 142
imp 1718 89
all 1719
imp 1720 89
imp 833 283
imp 703 1722
all 1723
imp 1724 89
imp 1721 1725
imp 1726 89
imp 1727 89
imp 1696 1728
imp 1729 89
= 59 1678
imp 1731 89
all 1732
imp 1733 89
imp 1047 1734
imp 1052 1735
imp 1730 1736
all 1737
imp 1028 703
imp 833 1739
all 1740
imp 1741 89
imp 1020 1742
imp 1743 89
imp 1744 89
imp 1024 1745
imp 1746 89
imp 1042 1052
imp 1047 1748
imp 1747 1749
all 1750
all 1751
spec 1059 1 1166
spec 1058 5 1753
spec 1752 51 1754
spec 1738 17 1755
spec 1717 1 1756
spec 1081 1 1166
spec 1080 5 1758
mp 1093 1759 1166
mp 1692 1757 1760
* 1 17
= 1762 70
spec 1681 17 1166
= 1 163
spec 1644 1 1645
refl 70
law 1767
subst 1765 70 1762 1766 1768
mp 1763 1764 1769
intro 1770
mp 1683 1761 1771
mp 1097 1772 1166
subst 261 1678 17 1679 1773
intro 1774
mp 1098 1166 1775
= 70 142
imp 1777 89
all 1778
imp 1779 89
= 70 793
imp 1781 89
all 1782
imp 1783 89
imp 1780 1784
spec 1088 17 1664
spec 1785 5 1786
mp 699 1787 1166
intro 1788
mp 1099 1776 1789
intro 1790
intro 1791
gen 1792
gen 1793
gen 1794
mp 1106 1677 1795
intro 1796
= 795 862
imp 1798 89
all 1799
imp 1800 89
* 127 64
= 1802 69
spec 1799 64 1166
* 142 1642
= 1805 1
* 651 5
* 793 17
= 1808 1762
refl 1807
law 1810
subst 1809 651 17 1166 1811
= 1 1808
* 793 1
* 142 59
= 1814 1815
* 760 1
* 313 59
= 1817 1818
all 1819
spec 86 127 1166
spec 1820 1 1821
spec 1816 5 1822
subst 1813 1807 1802 1823 1811
subst 1806 1807 69 1812 1824
mp 1803 1804 1825
intro 1826
mp 1801 1166 1827
intro 1828
gen 1829
mp 728 1166 1830
intro 1831
dne 1832
intro 1833
gen 1834
gen 1835
gen 1836
mp 1090 1797 1837
intro 1838
spec 97 5 1166
mp 1070 1166 1840
spec 97 1 1166
mp 97 1166 1842
spec 1062 1 1166
spec 1061 51 1844
imp 703 1091
spec 1846 1 1166
mp 699 1847 1166
mp 275 1848 1166
mp 284 1845 1849
intro 1850
intro 1851
gen 1852
mp 1073 1843 1853
intro 1854
mp 1076 1841 1855
intro 1856
intro 1857
gen 1858
gen 1859
mp 1082 1839 1860
intro 1861
spec 92 5 1166
subst 737 5 1 1166 1863
intro 1864
gen 1865
gen 1866
mp 1063 1862 1867
intro 1868
imp 669 89
* 127 526
= 59 1871
imp 1872 89
all 1873
imp 1874 89
* 127 313
= 59 1876
imp 1877 89
all 1878
imp 1879 89
* 142 563
= 59 1881
imp 1882 89
all 1883
imp 1884 89
* 142 526
= 59 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 275
imp 1885 1891
all 1892
imp 1893 89
imp 1880 1894
imp 1895 89
imp 1896 89
imp 1875 1897
imp 1898 89
imp 1899 89
all 1900
* 313 1227
= 59 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 704
all 1907
imp 1908 89
imp 275 1909
imp 1910 89
imp 1911 89
imp 1885 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
* 5 127
* 5 142
spec 995 1919 1166
spec 1917 1918 1920
= 70 1610
imp 1922 89
all 1923
imp 1924 89
= 651 1876
imp 1926 89
all 1927
imp 1928 89
= 651 1871
imp 1930 89
all 1931
imp 1932 89
mp 1896 1166 1166
intro 1934
intro 1935
mp 1898 1166 1936
intro 1937
dne 1938
mp 1893 1166 1166
intro 1940
intro 1941
mp 1895 1939 1942
intro 1943
dne 1944
spec 1892 17 1945
= 1038 1038
spec 1931 313 1166
refl 1038
law 1949
mp 1947 1948 1950
intro 1951
mp 1933 1946 1952
= 1043 1043
spec 1927 142 1166
refl 1043
law 1956
mp 1954 1955 1957
intro 1958
mp 1929 1953 1959
* 142 313
= 651 1961
imp 1962 89
all 1963
imp 1964 89
= 70 1961
imp 1966 89
all 1967
imp 1968 89
imp 737 1450
imp 820 1970
= 762 17
imp 1972 89
all 1973
imp 1974 89
imp 261 1265
imp 1975 1976
all 1977
spec 1000 17 1166
spec 1978 5 1979
spec 1971 1610 1980
= 651 1886
imp 1982 89
all 1983
imp 1984 89
= 651 1881
imp 1986 89
all 1987
imp 1988 89
* 313 563
= 59 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 699
imp 1906 1995
= 70 1886
imp 1997 89
all 1998
imp 1999 89
all 1996
imp 2001 89
imp 2000 2002
= 70 1881
imp 2004 89
all 2005
imp 2006 89
imp 2003 89
imp 2008 89
imp 2007 2009
mp 2008 1166 1166
intro 2011
intro 2012
mp 2010 1166 2013
intro 2014
dne 2015
mp 2001 1166 1166
intro 2017
intro 2018
mp 2003 2016 2019
intro 2020
dne 2021
spec 1996 17 2022
mp 1989 2023 1166
mp 1985 2024 1166
mp 729 1981 2025
* 313 526
= 59 2027
imp 2028 89
all 2029
imp 2030 89
* 313 17
* 2032 1
= 2033 760
imp 2034 89
all 2035
imp 2036 89
imp 261 2037
* 526 17
* 2039 1
* 526 5
= 2040 2041
imp 2042 89
all 2043
imp 2044 89
imp 261 2045
all 2046
spec 1009 127 1166
spec 2047 1 2048
spec 2038 142 2049
= 59 563
imp 2051 89
all 2052
imp 2053 89
= 59 1227
imp 2055 89
all 2056
imp 2057 89
imp 2054 1028
imp 2058 2059
= 762 526
imp 2061 89
all 2062
imp 2063 89
all 2060
imp 2065 89
imp 2064 2066
= 762 563
imp 2068 89
all 2069
imp 2070 89
imp 2067 89
imp 2072 89
imp 2071 2073
mp 2072 1166 1166
intro 2075
intro 2076
mp 2074 1166 2077
intro 2078
dne 2079
mp 2065 1166 1166
intro 2081
intro 2082
mp 2067 2080 2083
intro 2084
dne 2085
spec 2060 1 2086
= 1814 1881
imp 2088 89
all 2089
imp 2090 89
imp 947 89
= 142 0
imp 2093 89
imp 2037 261
imp 2094 2095
= 313 0
imp 2097 89
imp 2045 261
imp 2098 2099
all 2100
spec 1015 127 1166
spec 2101 1 2102
spec 2096 526 2103
mp 2092 2104 1166
= 1 793
refl 651
law 2107
subst 2106 651 5 1166 2108
mp 2007 1166 1166
intro 2110
intro 2111
mp 2010 1166 2112
intro 2113
dne 2114
subst 1906 5 651 2109 2115
mp 2091 2105 2116
mp 2054 2087 2117
= 1814 1886
imp 2119 89
all 2120
imp 2121 89
spec 2096 313 2103
mp 2092 2123 1166
mp 2000 1166 1166
intro 2125
intro 2126
mp 2003 2016 2127
intro 2128
dne 2129
subst 1994 5 651 2109 2130
mp 2122 2124 2131
mp 1028 2118 2132
mp 833 2050 2133
subst 2031 651 5 1166 2134
mp 1969 2026 2135
mp 1965 1166 2136
intro 2137
gen 2138
mp 736 1960 2139
intro 2140
dne 2141
mp 1925 1166 2142
intro 2143
gen 2144
mp 1901 1921 2145
intro 2146
dne 2147
mp 1052 1166 2148
intro 2149
= 1 1048
= 1643 0
refl 5
law 2153
subst 670 5 0 1166 2154
spec 49 17 1166
subst 2152 0 5 2155 2156
refl 1642
law 2158
subst 2151 1642 0 2157 2159
spec 102 1 1166
subst 261 0 1642 2160 2161
mp 1052 1166 2162
intro 2163
mp 1870 2150 2164
intro 2165
dne 2166
intro 2167
intro 2168
intro 2169
gen 2170
gen 2171
gen 2172
gen 2173
gen 2174
mp 1060 1869 2175
intro 2176
spec 727 1 1166
= 142 208
imp 2179 89
all 2180
spec 213 127 1166
mp 2092 2182 1166
= 163 17
* 163 208
= 2185 235
* 161 208
* 127 208
= 2187 2188
= 161 127
imp 2189 2190
* 313 127
* 2192 208
= 2193 236
= 2192 5
imp 2194 2195
all 2196
spec 244 163 1166
spec 2197 17 2198
spec 2191 1 2199
* 161 1
= 2201 651
* 161 313
= 2203 1
* 894 5
* 313 142
* 2206 17
= 2207 1
* 1 313
= 762 2209
spec 66 142 1166
spec 2210 17 2211
subst 2208 161 1043 2212 1166
* 5 1610
= 1 2207
* 1610 5
* 1961 17
= 2217 1
* 127 1919
* 142 1038
= 2220 1
* 1918 142
* 1043 1
* 17 795
= 2223 2224
* 163 1
* 127 59
= 2226 2227
all 2228
spec 86 5 1166
spec 2229 127 2230
spec 2225 142 2231
* 163 142
= 2203 2209
* 1 142
= 795 2235
spec 66 127 1166
spec 2236 5 2237
refl 2233
law 2239
subst 2234 163 1918 2238 2240
= 1 2203
* 142 70
= 2201 2243
spec 1820 5 1821
spec 2244 142 2245
subst 2242 2233 2219 2246 2240
subst 2221 2233 2222 2241 2247
subst 2221 2222 2214 2232 2248
* 127 793
* 142 2032
= 2251 795
spec 2210 5 2211
refl 2250
law 2254
subst 2252 793 1919 2253 2255
* 1961 1
* 142 762
= 2257 2258
spec 1820 142 1821
spec 2259 5 2260
subst 2218 2250 2219 2256 2261
subst 2218 2219 2214 2249 2262
= 2207 1762
spec 2210 127 2211
refl 2205
law 2266
subst 2264 894 1610 2265 2267
subst 2208 2216 2214 2263 2268
subst 2215 2205 2214 2269 2267
subst 2204 2222 2214 2232 2241
subst 2204 2214 2205 2270 2271
subst 2204 2205 1043 2213 2272
subst 2202 142 208 1166 2273
mp 2186 2200 2274
mp 2184 1166 2275
intro 2276
gen 2277
mp 2181 2183 2278
intro 2279
dne 2280
mp 258 2178 2281
intro 2282
mp 729 1166 2283
intro 2284
gen 2285
mp 1005 1166 2286
intro 2287
dne 2288
intro 2289
intro 2290
gen 2291
gen 2292
gen 2293
mp 1016 2177 2294
intro 2295
* 894 1
= 2297 161
imp 2298 89
all 2299
imp 2300 89
spec 2299 1 1166
= 2205 1
* 127 70
* 142 163
= 2305 795
refl 2304
law 2307
subst 2306 70 5 1166 2308
* 1 1048
= 1 2305
= 2305 1
* 127 1762
* 142 1918
= 2314 1
* 1 862
* 5 894
= 2317 59
spec 2236 17 2237
refl 2316
law 2320
subst 2318 862 1048 2319 2321
* 1643 17
* 1919 1
* 5 795
= 2324 2325
spec 86 1 1166
spec 85 127 2327
spec 2326 17 2328
* 651 17
* 793 127
= 2331 1643
spec 2236 1 2237
refl 2330
law 2334
subst 2332 651 1643 2333 2335
= 1 2331
spec 1816 17 1822
subst 2337 2330 2313 2338 2335
subst 2315 2330 2323 2336 2339
subst 2315 2323 2316 2329 2340
subst 2315 2316 2310 2322 2341
subst 2306 70 1762 1766 2308
subst 2312 2313 2310 2342 2343
subst 2311 2304 2310 2344 2308
* 1048 1
= 2216 1
* 17 1643
= 2219 1
* 1762 127
* 1918 1
* 5 651
= 2351 2352
spec 85 17 2327
spec 2353 127 2354
* 70 127
= 2233 2235
refl 2356
law 2358
subst 2357 70 1762 1766 2359
= 1 2233
all 1816
spec 86 17 1166
spec 2362 1 2363
spec 2228 127 2364
subst 2361 2356 2348 2365 2359
subst 2349 2356 2350 2360 2366
subst 2349 2350 2310 2355 2367
* 17 651
= 2250 651
refl 2369
law 2371
subst 2370 651 1643 2333 2372
* 1610 1
* 127 795
= 2374 2375
spec 2362 127 2363
spec 2376 1 2377
subst 2347 2369 2348 2373 2378
subst 2347 2348 2310 2368 2379
= 2205 64
refl 1002
law 2382
subst 2381 862 1048 2319 2383
subst 2303 2346 2310 2380 2384
subst 2303 2310 2304 2345 2385
subst 2303 2304 163 2309 2386
mp 1003 2302 2387
intro 2388
mp 2301 1166 2389
intro 2390
gen 2391
mp 260 1166 2392
intro 2393
dne 2394
intro 2395
gen 2396
gen 2397
gen 2398
mp 1010 2296 2399
intro 2400
= 762 127
imp 2402 89
all 2403
imp 2404 89
= 1815 17
spec 2403 59 1166
* 313 69
= 2408 1
* 2032 5
= 2410 1
= 2410 64
refl 1814
law 2413
subst 2412 793 127 1166 2414
subst 2411 651 17 1166 2415
= 1 2410
* 313 70
= 2033 2418
* 2041 1
* 526 59
= 2420 2421
all 2422
spec 86 142 1166
spec 2423 5 2424
spec 2419 1 2425
subst 2417 1814 1815 2426 2414
subst 2409 1814 17 2416 2427
mp 2406 2407 2428
intro 2429
mp 2405 1166 2430
intro 2431
gen 2432
mp 728 1166 2433
intro 2434
dne 2435
mp 1161 1166 2436
intro 2437
gen 2438
mp 728 1166 2439
intro 2440
dne 2441
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
mp 1001 2401 2447
intro 2448
= 25 17
imp 2450 89
all 2451
imp 2452 89
= 128 127
imp 2454 89
all 2455
imp 2456 89
imp 833 704
all 2458
imp 2459 89
imp 275 2460
imp 2461 89
imp 2462 89
imp 703 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2457 2468
= 25 142
imp 2470 89
all 2471
imp 2472 89
imp 2473 990
all 2474
spec 993 5 1166
spec 2475 5 2476
spec 2469 1 2477
spec 107 5 1166
mp 2453 2478 2479
gen 2480
gen 2481
mp 996 2449 2482
intro 2483
= 25 334
imp 2485 89
all 2486
imp 2487 89
imp 2488 990
all 2489
all 2490
imp 993 2491
all 2492
imp 1340 990
all 2494
all 2495
ind 993
imp 699 614
all 2498
imp 2499 89
imp 92 2500
imp 2501 89
imp 2502 89
imp 275 2503
imp 2504 89
spec 988 1 1166
= 70 17
imp 2507 89
all 2508
imp 2509 89
imp 699 699
imp 275 2511
all 2512
imp 2513 89
imp 2510 2514
imp 2515 89
imp 2516 89
imp 261 2517
imp 2518 89
spec 612 5 1166
mp 1340 2520 1166
subst 670 5 0 2521 2154
spec 622 1 1166
subst 2519 0 5 2522 2523
mp 2505 2506 2524
intro 2525
intro 2526
gen 2527
gen 2528
mp 2496 2497 2529
imp 644 294
= 652 17
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 629 2536
imp 2537 89
imp 650 2538
imp 2539 89
imp 2531 2540
imp 2541 89
imp 2542 89
all 2543
spec 691 1 1166
spec 690 5 2545
imp 977 89
all 2547
imp 2548 89
imp 850 89
all 2550
= 8 142
imp 2552 89
all 2553
imp 2554 89
= 25 313
imp 2556 89
all 2557
imp 2558 89
imp 2559 990
= 25 526
imp 2561 89
all 2562
imp 2563 89
imp 2564 990
all 2565
spec 2566 1 1166
spec 2560 17 2567
= 7 311
imp 2569 89
all 2570
imp 2571 89
spec 694 1 1166
spec 693 127 2573
= 128 311
imp 2575 89
all 2576
imp 2577 89
imp 1434 201
imp 957 2579
= 471 17
imp 2581 89
all 2582
imp 2583 89
= 471 5
imp 2585 89
all 2586
imp 2587 89
imp 123 2588
imp 2584 2589
all 2590
spec 140 208 1166
spec 2591 17 2592
spec 2580 334 2593
mp 2539 1166 1166
intro 2595
intro 2596
mp 2541 1166 2597
intro 2598
dne 2599
= 0 17
imp 2601 89
= 2 127
imp 2603 89
all 2604
imp 2605 89
= 0 1
imp 2607 89
imp 2608 250
imp 112 2609
spec 225 0 1166
spec 2610 17 2611
spec 112 17 1166
mp 2606 2612 2613
refl 0
law 2615
subst 206 0 17 1166 2616
mp 644 1166 2617
intro 2618
mp 2602 2614 2619
mp 650 2600 2620
mp 629 1166 1166
intro 2622
intro 2623
mp 2537 2621 2624
intro 2625
dne 2626
mp 629 2594 2627
mp 2578 2628 1166
mp 2572 2574 2629
mp 2555 2568 2630
imp 1028 834
all 2632
imp 2633 89
imp 703 2634
imp 2635 89
imp 2636 89
imp 833 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
spec 2640 1 1166
= 17 127
imp 2093 2644
= 246 313
imp 2646 89
all 2647
imp 2648 89
+ 762 127
= 2650 142
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 893 2655
imp 2656 89
imp 2649 2657
imp 2658 89
imp 2645 2659
imp 2660 89
imp 1028 275
imp 703 2662
all 2663
imp 2664 89
imp 833 2665
imp 2666 89
imp 2667 89
imp 699 2668
imp 2669 89
imp 2670 2639
imp 2661 2671
= 5 142
imp 2097 2673
= 246 526
imp 2675 89
all 2676
imp 2677 89
+ 1272 17
= 2679 313
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 1122 2684
imp 2685 89
imp 2678 2686
imp 2687 89
imp 2674 2688
imp 2689 89
imp 2054 275
imp 699 2691
all 2692
imp 2693 89
imp 1028 2694
imp 2695 89
imp 2696 89
imp 275 2697
imp 2698 89
imp 2054 2662
all 2700
imp 2701 89
imp 833 2702
imp 2703 89
imp 2704 89
imp 1028 2705
imp 2706 89
imp 2699 2707
imp 2690 2708
all 2709
= 526 0
imp 2711 948
= 246 563
imp 2713 89
all 2714
imp 2715 89
* 563 1
+ 2717 17
= 2718 127
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 567 2723
imp 2724 89
imp 2716 2725
imp 2726 89
imp 2712 2727
imp 2728 89
imp 2058 275
imp 699 2730
all 2731
imp 2732 89
imp 2054 2733
imp 2734 89
imp 2735 89
imp 275 2736
imp 2737 89
imp 2058 713
all 2739
imp 2740 89
imp 699 2741
imp 2742 89
imp 2743 89
imp 2054 2744
imp 2745 89
imp 2738 2746
imp 2729 2747
all 2748
all 2749
spec 982 127 1166
spec 2750 17 2751
spec 2710 5 2752
spec 2672 1 2753
mp 969 2754 1166
mp 850 2755 1166
mp 977 2643 2756
intro 2757
mp 2642 1166 2758
intro 2759
gen 2760
mp 2551 2631 2761
intro 2762
dne 2763
mp 2549 1166 2764
intro 2765
gen 2766
mp 2544 2546 2767
intro 2768
dne 2769
mp 990 1166 2770
intro 2771
subst 2519 0 5 2155 2523
mp 2505 2506 2773
intro 2774
mp 990 1166 2775
intro 2776
mp 1870 2772 2777
intro 2778
dne 2779
intro 2780
gen 2781
gen 2782
intro 2783
gen 2784
mp 2493 2530 2785
mp 994 2484 2786
intro 2787
imp 833 2662
all 2789
imp 2790 89
imp 833 2791
imp 2792 89
imp 2793 89
imp 703 2794
imp 2795 89
imp 2796 2639
imp 1028 704
all 2798
imp 2799 89
imp 275 2800
imp 2801 89
imp 2802 89
imp 833 2803
imp 2804 89
imp 699 2662
all 2806
imp 2807 89
imp 833 2808
imp 2809 89
imp 2810 89
imp 275 2811
imp 2812 89
imp 2805 2813
all 2814
spec 724 17 1166
spec 2815 127 2816
spec 2797 1 2817
+ 142 762
= 771 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
+ 142 2041
+ 313 1272
= 2827 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2670 2796
imp 2835 2836
* 563 5
+ 313 2838
+ 127 2717
= 2839 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 833 2691
all 2848
imp 2849 89
imp 1028 2850
imp 2851 89
imp 2852 89
imp 703 2853
imp 2854 89
imp 2855 2699
imp 2847 2856
all 2857
* 1227 5
+ 142 2859
* 1227 1
+ 127 2861
= 2860 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 703 2730
all 2870
imp 2871 89
imp 2054 2872
imp 2873 89
imp 2874 89
imp 699 2875
imp 2876 89
imp 2877 2738
imp 2869 2878
all 2879
all 2880
spec 855 127 1166
spec 2881 5 2882
spec 2858 17 2883
spec 2837 1 2884
imp 2093 645
+ 762 5
= 2887 142
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 903 2892
imp 2893 89
imp 2649 2894
imp 2895 89
imp 2886 2896
imp 2897 89
+ 17 2041
= 2899 2828
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2898 2906
imp 669 1289
= 676 313
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 307 2913
imp 2914 89
imp 675 2915
imp 2916 89
imp 2908 2917
imp 2918 89
+ 526 651
= 748 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2919 2927
all 2928
spec 945 17 1166
spec 2929 127 2930
spec 2907 5 2931
mp 969 2932 1166
mp 2826 2885 2933
mp 850 2934 1166
mp 842 2818 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
mp 983 2788 2942
intro 2943
imp 644 206
+ 163 1
= 2946 142
imp 2947 89
imp 861 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 650 2953
imp 2954 89
imp 2945 2955
imp 2956 89
imp 2957 89
all 2958
= 630 313
imp 2960 89
imp 629 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 675 2966
imp 2967 89
imp 880 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
spec 888 17 1166
spec 2973 5 2974
+ 313 795
= 794 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
spec 2981 1 1166
+ 5 70
* 17 0
+ 127 2986
= 2985 2987
spec 937 0 1166
= 748 1
+ 163 17
= 2991 1
* 127 0
+ 142 2993
= 1 2994
= 2994 1
+ 127 0
add0 127
law 2998
= 2994 143
mul0 17
law 3001
refl 2987
law 3003
subst 3000 2986 0 3002 3004
subst 2996 2997 127 2999 3005
subst 2995 2987 127 3006 3004
= 5 127
imp 644 3008
= 184 127
imp 3010 89
all 3011
imp 3012 89
+ 651 17
= 3014 142
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 650 3021
imp 3022 89
imp 3009 3023
imp 3024 89
imp 947 669
= 162 313
imp 3027 89
imp 903 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 953 3033
imp 3034 89
imp 3026 3035
imp 3036 89
imp 947 1289
+ 795 5
= 3039 313
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 861 3044
imp 3045 89
imp 953 3046
imp 3047 89
imp 3038 3048
imp 3049 89
imp 3050 2947
imp 3037 3051
imp 2093 669
= 7 526
imp 3054 89
all 3055
imp 3056 89
+ 2032 1
= 3058 526
imp 3059 89
imp 3057 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 2649 3065
imp 3066 89
imp 3053 3067
imp 3068 89
imp 2093 1513
= 2887 526
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 903 3075
imp 3076 89
imp 2649 3077
imp 3078 89
imp 3070 3079
imp 3080 89
imp 3081 905
imp 3069 3082
all 3083
= 863 563
imp 3085 89
imp 861 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 650 3091
imp 3092 89
imp 857 3093
imp 3094 89
= 1 526
imp 644 3096
= 652 563
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 629 3102
imp 3103 89
imp 650 3104
imp 3105 89
imp 3097 3106
imp 3107 89
= 630 526
imp 3108 3109
imp 3095 3110
all 3111
all 3112
spec 933 127 1166
spec 3113 17 3114
spec 3084 1 3115
spec 3052 5 3116
mp 2957 3117 1166
mp 3025 3118 1166
subst 2992 127 2987 3007 3119
+ 1762 5
= 1 2991
= 2991 42
refl 676
law 3124
subst 3123 70 1762 1766 3125
subst 3122 676 3121 3126 3125
+ 5 1762
= 25 42
spec 15 5 1166
spec 3129 1762 3130
= 748 25
refl 2985
law 3133
subst 3132 70 1762 1766 3134
subst 2990 3128 3121 3131 3135
subst 2990 3121 676 3127 3136
subst 2990 676 2987 3120 3137
mp 2988 2989 3138
intro 3139
mp 939 2984 3140
intro 3141
mp 2983 1166 3142
intro 3143
gen 3144
mp 2959 2975 3145
intro 3146
dne 3147
intro 3148
gen 3149
gen 3150
gen 3151
mp 946 2944 3152
intro 3153
imp 947 644
+ 894 1
= 3156 313
imp 3157 89
imp 903 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 953 3163
imp 3164 89
imp 3155 3165
imp 3166 89
imp 3050 867
imp 3167 3168
imp 953 3169
imp 3081 908
imp 3069 3171
imp 2649 3172
all 3173
imp 3109 89
imp 629 3175
imp 3176 89
imp 3108 3177
imp 3095 3178
imp 650 3179
all 3180
all 3181
spec 927 127 1166
spec 3182 17 3183
spec 3174 5 3184
spec 3170 1 3185
mp 650 3186 2620
mp 874 3187 1166
mp 663 3188 1166
mp 631 1166 1166
intro 3190
intro 3191
mp 633 3189 3192
intro 3193
dne 3194
mp 631 1166 3195
intro 3196
+ 862 5
= 3198 1
mp 646 1166 1166
intro 3200
intro 3201
mp 662 1166 3202
intro 3203
dne 3204
mp 644 3205 1166
spec 3 1 1166
= 3198 13
= 862 1
* 0 5
spec 49 5 1166
= 862 1762
subst 3212 17 0 1166 1653
subst 3209 3210 0 3211 3213
refl 630
law 3215
subst 3208 69 0 3214 3216
subst 3199 2 1 3207 3217
subst 3199 1 127 3206 3218
mp 631 1166 3219
intro 3220
mp 1011 3197 3221
intro 3222
dne 3223
intro 3224
intro 3225
gen 3226
gen 3227
gen 3228
gen 3229
mp 934 3154 3230
intro 3231
mp 871 1166 1166
intro 3233
intro 3234
mp 873 1166 3235
intro 3236
dne 3237
mp 650 3238 1166
= 3198 142
imp 3240 89
imp 957 3241
imp 3242 89
= 958 313
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 957 3248
imp 3249 89
imp 893 3245
imp 3251 89
+ 2206 1
= 3253 526
imp 3254 89
imp 3057 3255
imp 3256 89
= 127 1
imp 948 89
imp 3258 3259
= 184 313
imp 3261 89
all 3262
imp 3263 89
+ 894 5
= 3265 313
imp 3266 89
imp 3264 3267
imp 3268 89
= 471 526
imp 3270 89
all 3271
imp 3272 89
+ 2206 17
= 3274 526
imp 3275 89
imp 3273 3276
imp 3277 89
+ 760 1
= 3279 526
imp 3280 89
imp 3057 3281
imp 3282 89
= 142 5
imp 3284 911
imp 3285 89
imp 3283 3286
imp 3278 3287
= 312 563
imp 3289 89
all 3290
imp 3291 89
* 526 313
+ 3293 127
= 3294 563
imp 3295 89
imp 3292 3296
imp 3297 89
= 7 563
imp 3299 89
all 3300
imp 3301 89
+ 2041 1
= 3303 563
imp 3304 89
imp 3302 3305
imp 3306 89
= 313 5
imp 3258 89
imp 3308 3309
imp 3310 89
imp 3307 3311
imp 3298 3312
all 3313
= 471 1227
imp 3315 89
all 3316
imp 3317 89
* 563 526
+ 3319 17
= 3320 1227
imp 3321 89
imp 3318 3322
imp 3323 89
= 7 1227
imp 3325 89
all 3326
imp 3327 89
+ 2838 1
= 3329 1227
imp 3330 89
imp 3328 3331
imp 3332 89
= 526 5
imp 3334 911
imp 3335 89
imp 3333 3336
imp 3324 3337
all 3338
all 3339
v n9
= 471 3341
imp 3342 89
all 3343
imp 3344 89
* 1227 127
+ 3346 17
= 3347 3341
imp 3348 89
imp 3345 3349
imp 3350 89
= 7 3341
imp 3352 89
all 3353
imp 3354 89
+ 2859 1
= 3356 3341
imp 3357 89
imp 3355 3358
imp 3359 89
imp 3360 913
imp 3351 3361
all 3362
all 3363
all 3364
v n10
= 895 3366
imp 3367 89
imp 893 3368
imp 3369 89
= 904 3366
imp 3371 89
imp 903 3372
imp 3373 89
imp 3374 913
imp 3370 3375
all 3376
all 3377
all 3378
all 3379
spec 920 313 1166
spec 3380 142 3381
spec 3365 127 3382
spec 3340 5 3383
spec 3314 1 3384
spec 3288 17 3385
mp 3269 3386 1166
mp 3252 3387 1166
mp 948 1166 1166
intro 3389
intro 3390
mp 3260 3388 3391
intro 3392
dne 3393
subst 3257 5 17 3394 1166
intro 3395
mp 893 1166 1166
mp 3244 3397 1166
intro 3398
mp 3252 3396 3399
mp 899 1166 3400
intro 3401
gen 3402
mp 3246 1166 3403
intro 3404
dne 3405
intro 3406
mp 3247 1166 1166
intro 3408
intro 3409
mp 3249 1166 3410
intro 3411
dne 3412
mp 3247 3407 3413
intro 3414
mp 957 1166 1166
intro 3416
intro 3417
mp 3249 1166 3418
intro 3419
dne 3420
mp 957 3415 3421
intro 3422
imp 947 2673
imp 953 3250
imp 3425 89
imp 3424 3426
mp 3425 1166 1166
intro 3428
intro 3429
mp 3427 1166 3430
intro 3431
dne 3432
mp 953 3433 1166
mp 3250 3423 3434
intro 3435
mp 864 1166 1166
intro 3437
intro 3438
mp 866 1166 3439
intro 3440
dne 3441
mp 864 3436 3442
intro 3443
mp 861 1166 1166
intro 3445
intro 3446
mp 866 1166 3447
intro 3448
dne 3449
mp 861 3444 3450
intro 3451
mp 867 3452 1166
mp 3243 1166 3453
intro 3454
gen 3455
mp 869 3239 3456
intro 3457
dne 3458
intro 3459
intro 3460
intro 3461
gen 3462
gen 3463
gen 3464
gen 3465
mp 928 3232 3466
intro 3467
= 313 208
imp 3469 89
all 3470
spec 624 142 1166
= 246 334
imp 3473 89
all 3474
imp 3475 89
= 246 311
imp 3477 89
all 3478
imp 3479 89
imp 1184 250
imp 3480 3481
imp 123 250
imp 675 3483
all 3484
spec 140 51 1166
spec 3485 183 3486
spec 3482 142 3487
imp 112 501
spec 190 0 1166
spec 3489 17 3490
mp 2606 3491 2613
mp 3476 3488 3492
intro 3397
intro 3494
mp 898 1166 3495
intro 3496
dne 3497
mp 893 3493 3498
mp 2649 3472 3499
= 142 17
imp 909 89
imp 3501 3502
imp 3503 89
= 312 6
imp 3505 89
all 3506
imp 3507 89
* 208 142
+ 3509 127
= 3510 526
imp 3511 89
imp 3508 3512
imp 3513 89
* 208 17
+ 3515 5
= 3516 526
imp 3517 89
imp 188 3518
imp 3519 89
= 128 313
imp 3521 89
all 3522
imp 3523 89
= 1176 127
imp 3525 89
all 3526
imp 3527 89
= 8 526
imp 3529 89
all 3530
imp 3531 89
= 313 1
imp 3532 3533
imp 1440 3534
spec 229 142 1166
spec 3535 17 3536
= 471 183
imp 3538 89
all 3539
imp 3540 89
* 6 127
+ 3542 17
= 3543 563
+ 58 142
= 3545 563
imp 3546 2555
imp 3544 3547
imp 3541 3548
= 312 334
imp 3550 89
all 3551
imp 3552 89
+ 448 127
= 3554 1227
+ 598 313
= 3556 1227
imp 3557 219
imp 3555 3558
imp 3553 3559
all 3560
= 1187 311
imp 3562 89
all 3563
imp 3564 89
+ 1453 142
= 3566 3341
= 340 3341
imp 3568 219
imp 3567 3569
imp 3565 3570
all 3571
all 3572
= 320 3366
= 323 3366
imp 3575 219
imp 3574 3576
imp 318 3577
all 3578
all 3579
all 3580
v n11
= 320 3582
= 323 3582
imp 3584 219
imp 3583 3585
imp 318 3586
all 3587
all 3588
all 3589
all 3590
spec 332 526 1166
spec 3591 1 3592
spec 3581 5 3593
spec 3573 127 3594
spec 3561 17 3595
spec 3549 142 3596
mp 188 3597 1166
mp 3517 3598 1166
mp 3511 3599 1166
mp 3528 3537 3600
= 1187 183
imp 3602 89
all 3603
imp 3604 89
* 6 313
+ 3606 142
= 3607 563
+ 58 17
= 3609 563
imp 3610 3532
imp 3608 3611
imp 3605 3612
+ 527 1
= 3614 334
imp 3615 89
all 3616
imp 3617 89
+ 448 313
= 3619 1227
+ 598 127
= 3621 1227
imp 3622 219
imp 3620 3623
imp 3618 3624
all 3625
+ 1371 1
= 3627 311
imp 3628 89
all 3629
imp 3630 89
+ 1453 526
= 3632 3341
imp 3633 3569
imp 3631 3634
all 3635
all 3636
spec 3581 127 3593
spec 3637 5 3638
spec 3626 142 3639
spec 3613 17 3640
mp 3508 3641 1166
mp 3511 3642 1166
mp 3517 3643 1166
mp 3524 3601 3644
mp 3501 1166 3645
+ 3509 5
= 3510 3647
+ 1 142
= 3649 42
imp 3650 3501
+ 1 313
= 3652 13
imp 3653 3308
all 3654
spec 46 127 1166
spec 3655 5 3656
spec 3651 3509 3657
= 3607 1
= 563 1
= 3543 3609
refl 142
law 3662
subst 1513 142 17 3645 3663
refl 3516
law 3665
subst 3661 17 142 3664 3666
= 1 3543
subst 3668 3516 526 1166 3666
subst 3660 3516 3647 3667 3669
subst 3659 526 3647 3670 1166
mp 3648 3658 3671
mp 909 3646 3672
intro 3673
intro 3674
mp 3517 1166 1166
intro 3676
intro 3677
mp 3519 1166 3678
intro 3679
dne 3680
mp 3517 3675 3681
intro 3682
mp 188 1166 1166
intro 3684
intro 3685
mp 3519 1166 3686
intro 3687
dne 3688
mp 188 3683 3689
intro 3690
+ 1643 17
= 3692 563
imp 3693 89
imp 2588 3694
imp 3695 89
subst 3696 313 208 1166 1166
mp 3520 3691 3697
intro 3698
mp 3511 1166 1166
intro 3700
intro 3701
mp 3513 1166 3702
intro 3703
dne 3704
mp 3511 3699 3705
intro 3706
mp 3508 1166 1166
intro 3708
intro 3709
mp 3513 1166 3710
intro 3711
dne 3712
mp 3508 3707 3713
intro 3714
+ 2209 142
= 3716 563
imp 3717 89
imp 1195 3718
imp 3719 89
subst 3720 313 208 1166 1166
mp 3514 3715 3721
mp 3504 1166 3722
intro 3723
gen 3724
mp 3471 3500 3725
intro 3726
dne 3727
intro 3728
intro 3729
gen 3730
gen 3731
gen 3732
gen 3733
gen 3734
gen 3735
mp 921 3468 3736
intro 3737
= 630 142
imp 3739 89
imp 629 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 250 3748
spec 642 5 1166
spec 3749 1 3750
spec 2610 1 2611
spec 112 1 1166
mp 112 3752 3753
subst 206 0 1 1166 2616
mp 206 1166 3755
intro 3756
mp 2608 3754 3757
mp 250 3751 3758
imp 2959 89
imp 947 206
imp 908 89
all 3762
imp 3763 89
imp 953 3764
imp 3765 89
imp 3761 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
spec 3769 5 1166
imp 867 3167
imp 908 3069
all 3774
imp 3177 3095
all 3776
all 3777
spec 878 127 1166
spec 3778 17 3779
spec 3775 5 3780
spec 3773 1 3781
mp 634 3782 1166
mp 874 3772 3783
intro 3784
mp 3771 1166 3785
intro 3786
gen 3787
mp 636 1166 3788
intro 3789
dne 3790
mp 3760 1166 3791
intro 3792
gen 3793
mp 639 3759 3794
intro 3795
dne 3796
mp 887 1166 3797
intro 3798
= 0 0
imp 206 3800
* 5 0
+ 3802 1
= 3803 17
imp 3804 89
imp 307 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 250 3810
imp 3811 89
imp 3801 3812
imp 3813 89
spec 885 0 1166
intro 2616
mp 3801 1166 3816
imp 250 2608
spec 204 0 1166
spec 3818 1 3819
mp 250 3820 1166
refl 1
law 3822
subst 294 1 0 1166 3823
mp 2607 3821 3824
intro 3825
dne 3826
intro 3827
mp 3811 3817 3828
intro 3829
mp 3814 3815 3830
intro 3831
mp 887 1166 3832
intro 3833
mp 207 3799 3834
intro 3835
dne 3836
gen 3837
gen 3838
mp 889 3738 3839
intro 3840
spec 3818 17 3819
= 246 183
imp 3843 89
all 3844
imp 3845 89
imp 201 250
imp 3846 3847
spec 3485 208 3486
spec 3848 17 3849
spec 3489 1 3490
mp 112 3851 3753
mp 501 3850 3852
mp 633 1166 2624
intro 3854
dne 3855
mp 629 3853 3856
mp 650 3842 3857
refl 17
law 3859
subst 645 17 0 1166 3860
mp 2601 3858 3861
intro 3862
dne 3863
intro 3864
mp 857 1166 3865
spec 868 1 1166
mp 634 3867 1166
intro 3868
intro 3869
mp 871 3866 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 879 3841 3877
intro 3878
+ 127 69
+ 0 70
= 3880 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
spec 758 1 1166
spec 757 5 3889
+ 142 69
= 3891 3881
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
+ 142 70
= 3880 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
+ 142 163
+ 313 651
= 3907 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
+ 313 163
+ 17 651
= 3916 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 3907 3917
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3924 3931
imp 3915 3932
+ 313 793
= 3934 805
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
= 3934 796
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 803 3948
imp 3941 3949
all 3950
spec 791 1 1166
spec 790 5 3952
spec 3951 17 3953
spec 3933 0 3954
+ 127 70
= 3891 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
= 748 3908
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3924 3970
spec 815 1 1166
spec 814 17 3972
spec 3971 5 3973
= 70 313
imp 3975 89
all 3976
imp 3977 89
+ 313 2041
+ 17 1272
= 3979 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 3924
imp 3978 3988
= 651 526
imp 3990 89
all 3991
imp 3992 89
+ 127 2838
+ 17 2717
= 3994 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 803
imp 3993 4003
all 4004
spec 825 1 1166
spec 824 127 4006
spec 4005 17 4007
spec 3989 5 4008
mp 839 1166 1166
intro 4010
intro 4011
mp 841 1166 4012
intro 4013
dne 4014
mp 703 1166 1166
intro 4016
intro 4017
mp 838 4015 4018
intro 4019
dne 4020
mp 703 4009 4021
mp 770 4022 1166
mp 3963 3974 4023
mp 3906 3955 4024
spec 828 1 1166
spec 827 17 4026
mp 699 1166 1166
intro 4028
intro 4029
mp 841 1166 4030
intro 4031
dne 4032
mp 699 4027 4033
mp 3898 4025 4034
mp 3888 3890 4035
mp 275 1166 4036
mp 703 1166 4021
imp 1028 699
imp 833 4039
all 4040
imp 4041 89
imp 3978 4042
imp 4043 89
imp 4044 89
imp 1780 4045
mp 4044 1166 1166
intro 4047
intro 4048
mp 4046 1166 4049
intro 4050
dne 4051
mp 4041 1166 1166
intro 4053
intro 4054
mp 4043 4052 4055
intro 4056
dne 4057
spec 4040 1 4058
+ 313 69
= 4060 3881
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
spec 757 127 3889
= 4060 3899
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
+ 526 163
= 4076 3908
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
= 4076 3917
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3924 4090
imp 4083 4091
+ 563 793
= 4093 805
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 4093 796
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 803 4107
imp 4100 4108
all 4109
spec 790 127 3952
spec 4110 17 4111
spec 4092 0 4112
+ 313 70
= 3891 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
spec 3971 127 3973
= 70 526
imp 4123 89
all 4124
imp 4125 89
= 2839 3995
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 3924
imp 4126 4134
= 651 563
imp 4136 89
all 4137
imp 4138 89
+ 127 2859
+ 17 2861
= 4140 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 803
imp 4139 4149
all 4150
spec 824 142 4006
spec 4151 17 4152
spec 4135 127 4153
mp 833 4154 1166
+ 142 1272
= 3979 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
+ 526 2838
= 4164 3995
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
+ 17 2838
+ 526 2717
= 4172 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4171 4180
+ 17 2859
= 4182 2862
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4148 4189
all 4190
spec 815 142 1166
spec 4191 127 4192
spec 4181 17 4193
mp 4163 4194 1166
mp 2835 4155 4195
mp 4121 4122 4196
mp 4075 4113 4197
mp 699 4027 1166
mp 3898 4198 4199
mp 4067 4068 4200
mp 703 4059 4201
mp 833 4202 1166
intro 4203
intro 4204
gen 4205
mp 844 4038 4206
intro 4207
mp 847 4037 4208
intro 4209
intro 4210
intro 4211
gen 4212
gen 4213
gen 4214
gen 4215
mp 856 3879 4216
intro 4217
+ 0 795
= 794 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
+ 17 2993
= 4227 749
imp 4228 89
all 4229
imp 4230 89
spec 4224 0 1166
+ 5 2986
= 4233 3881
spec 4229 1 1166
= 4227 1
= 163 1
+ 0 163
= 1 4238
= 4238 1
+ 0 1762
spec 3 1762 1166
= 4238 2
refl 3881
law 4244
subst 4243 70 1762 1766 4245
subst 4240 4241 1762 4242 4246
subst 4239 3881 1762 4247 4245
subst 4237 1762 3881 4248 1766
subst 1765 70 5 1166 1768
subst 910 70 3881 4249 4250
+ 5 0
add0 5
law 4253
= 4227 25
refl 4233
law 4256
subst 4255 2986 0 3002 4257
subst 4236 4252 5 4254 4258
subst 4236 5 3881 4251 4259
mp 4234 4235 4260
intro 4261
mp 4231 4232 4262
intro 4263
mp 4226 1166 4264
intro 4265
gen 4266
mp 260 1166 4267
intro 4268
dne 4269
intro 4270
gen 4271
gen 4272
mp 829 4218 4273
intro 4274
+ 127 1272
= 2827 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
+ 142 2717
= 2839 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
+ 526 2859
+ 313 2861
= 4292 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
* 563 862
+ 313 4301
= 4302 4284
imp 4303 89
all 4304
imp 4305 89
spec 4298 69 1166
* 526 69
+ 142 4308
* 526 70
+ 127 4310
= 4309 4311
spec 4304 70 1166
= 4302 1
* 2039 5
+ 142 4315
* 563 127
* 4317 17
+ 313 4318
= 4319 1
+ 313 2039
= 4321 1
= 2827 1
+ 127 2040
* 4317 5
+ 142 4325
= 4326 1
* 17 526
* 1 4328
+ 4329 127
* 563 163
+ 142 4331
= 1 4332
= 4332 1
+ 127 4329
= 143 3649
spec 15 127 1166
spec 4336 4329 4337
= 4332 143
= 4331 1
* 526 1762
* 563 1918
= 4342 1
* 1 2039
* 5 4317
= 4345 59
* 1 563
= 2717 4347
spec 66 526 1166
spec 4348 17 4349
refl 4344
law 4351
subst 4346 2039 4328 4350 4352
* 1 526
* 4354 17
* 5 563
* 4356 1
* 5 2717
= 4357 4358
spec 85 526 2327
spec 4359 17 4360
* 1272 17
* 2838 127
= 4363 1643
spec 4348 1 4349
refl 4362
law 4366
subst 4364 1272 4354 4365 4367
= 1 4363
* 2838 1
* 563 59
= 4370 4371
* 2859 1
* 1227 59
= 4373 4374
all 4375
spec 86 526 1166
spec 4376 1 4377
spec 4372 17 4378
subst 4369 4362 4341 4379 4367
subst 4343 4362 4355 4368 4380
subst 4343 4355 4344 4361 4381
subst 4343 4344 4329 4353 4382
= 4331 2717
refl 4310
law 4385
subst 4384 70 1762 1766 4386
subst 4340 4341 4329 4383 4387
refl 4311
law 4389
subst 4339 4310 4329 4388 4390
subst 4334 4335 4330 4338 4391
subst 4333 4311 4330 4392 4390
= 4326 143
= 4325 1
* 4328 1
* 127 563
* 4397 5
= 4398 1
* 17 4354
* 127 4356
= 4401 1
* 1762 526
spec 2353 526 2354
* 70 526
* 163 563
= 4406 4347
refl 4405
law 4408
subst 4407 70 1762 1766 4409
= 1 4406
spec 2228 526 2364
subst 4411 4405 4400 4412 4409
subst 4402 4405 4403 4410 4413
subst 4402 4403 4329 4404 4414
* 17 1272
* 127 2838
= 4417 651
refl 4416
law 4419
subst 4418 1272 4354 4365 4420
* 4397 1
* 127 2717
= 4422 4423
spec 2362 526 2363
spec 4424 1 4425
subst 4399 4416 4400 4421 4426
subst 4399 4400 4329 4415 4427
= 4325 64
refl 2040
law 4430
subst 4429 2039 4328 4350 4431
subst 4395 4396 4329 4428 4432
refl 4324
law 4434
subst 4394 2040 4329 4433 4435
subst 4327 4335 4330 4338 4436
subst 4327 4330 4311 4393 4437
+ 142 64
= 2827 4439
= 1 4317
refl 2039
law 4442
subst 4441 2039 313 1166 4443
refl 763
law 4445
subst 4440 313 2039 4444 4446
subst 4323 4324 4311 4438 4447
subst 4322 763 4311 4448 1166
+ 313 1762
= 4319 4450
refl 4316
law 4452
subst 4451 2039 313 1166 4453
subst 4320 761 4311 4449 4454
* 5 4328
+ 4456 142
= 1 4319
+ 142 4456
= 1176 3652
spec 15 142 1166
spec 4460 4456 4461
= 4319 1176
= 4318 1
* 4328 5
* 4397 17
= 4466 1
* 5 526
* 17 4468
* 17 563
* 127 4470
= 4471 1
* 1642 526
= 2346 2369
spec 2229 17 2230
spec 4474 526 4475
* 69 526
* 862 563
= 4478 4347
refl 4477
law 4480
subst 4479 69 1642 1646 4481
= 1 4478
= 1002 2304
spec 2362 5 2363
spec 4484 526 4485
subst 4483 4477 4469 4486 4481
subst 4472 4477 4473 4482 4487
subst 4472 4473 4456 4476 4488
* 17 2041
* 563 17
* 127 4491
= 4492 651
spec 4348 5 4349
refl 4490
law 4495
subst 4493 2041 4468 4494 4496
spec 4424 5 4425
subst 4467 4490 4469 4497 4498
subst 4467 4469 4456 4489 4499
= 4318 1762
refl 4315
law 4502
subst 4501 2039 4328 4350 4503
subst 4464 4465 4456 4500 4504
subst 4463 4315 4456 4505 4453
subst 4320 4459 4457 4462 4506
subst 4458 4316 4457 4507 4453
= 4302 1176
= 4301 1
* 526 1642
* 563 1048
= 4512 1
* 5 2039
* 17 4317
= 4515 70
refl 4514
law 4517
subst 4516 2039 4328 4350 4518
* 4468 17
* 4470 1
* 17 2717
= 4521 4522
spec 2229 526 2230
spec 4523 17 4524
* 2041 17
* 4491 127
= 4527 1643
refl 4526
law 4529
subst 4528 2041 4468 4494 4530
= 1 4527
* 4491 1
* 563 70
= 4533 4534
spec 4376 5 4377
spec 4535 17 4536
subst 4532 4526 4511 4537 4530
subst 4513 4526 4520 4531 4538
subst 4513 4520 4514 4525 4539
subst 4513 4514 4456 4519 4540
= 4301 2717
refl 4308
law 4543
subst 4542 69 1642 1646 4544
subst 4510 4511 4456 4541 4545
refl 4309
law 4547
subst 4509 4308 4456 4546 4548
subst 4314 4459 4457 4462 4549
subst 4314 4457 4316 4508 4550
subst 4314 4316 4311 4455 4551
mp 4312 4313 4552
intro 4553
mp 4306 4307 4554
intro 4555
mp 4300 1166 4556
intro 4557
gen 4558
mp 766 1166 4559
intro 4560
dne 4561
mp 4291 1166 4562
intro 4563
gen 4564
mp 769 1166 4565
intro 4566
dne 4567
mp 4283 1166 4568
intro 4569
gen 4570
mp 819 1166 4571
intro 4572
dne 4573
intro 4574
intro 4575
gen 4576
gen 4577
gen 4578
gen 4579
mp 826 4275 4580
intro 4581
spec 2833 1 1166
= 796 794
spec 2821 5 1166
+ 142 2032
= 1 4586
refl 794
law 4588
subst 4587 794 796 1166 4589
mp 4584 4585 4590
intro 4591
mp 2823 4583 4592
intro 4593
mp 2835 1166 4594
intro 4595
gen 4596
mp 799 1166 4597
intro 4598
dne 4599
mp 2826 1166 4600
intro 4601
gen 4602
mp 802 1166 4603
intro 4604
dne 4605
intro 4606
gen 4607
gen 4608
gen 4609
mp 816 4582 4610
intro 4611
= 3979 4276
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
= 4164 4284
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
+ 563 2859
= 4627 4293
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
* 3341 5
+ 1227 4635
* 3341 1
+ 526 4637
= 4636 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
* 1227 148
+ 563 4646
= 4647 4293
imp 4648 89
all 4649
imp 4650 89
spec 4643 150 1166
* 563 150
+ 526 4653
* 563 25
+ 142 4655
= 4654 4656
spec 4649 25 1166
= 4647 1
+ 526 4317
+ 4660 2838
* 1227 142
+ 563 4662
* 1227 17
+ 4663 4664
= 4665 1
+ 313 4491
+ 4667 2838
+ 526 3346
+ 4669 4664
= 4670 1
+ 2839 4491
+ 526 4664
+ 4673 3346
= 4674 1
+ 4284 4491
+ 313 2859
+ 4677 3346
= 4678 1
+ 4470 142
+ 4347 4680
* 1227 150
+ 313 4682
= 1 4683
= 4683 1
+ 4347 4470
+ 142 4686
* 5 1227
* 127 1227
+ 4688 4689
+ 313 4690
= 4691 1
+ 142 4470
+ 4347 4693
+ 313 4689
+ 4688 4695
+ 4688 1
= 4696 4697
spec 4460 4470 4461
refl 4694
law 4700
subst 4698 4693 4680 4699 4701
+ 313 4697
+ 4688 1176
= 4703 4704
+ 526 8
+ 5 1277
= 4706 4707
all 4708
spec 34 142 1166
spec 4709 4347 4710
spec 4705 4470 4711
subst 4692 4694 4681 4702 4712
= 4683 1176
= 4682 1
* 563 42
+ 5 127
* 1227 4717
= 4718 1
+ 2717 4491
+ 2859 3346
= 4721 1
+ 4347 4491
+ 4688 3346
= 4724 4697
* 1 1227
= 2861 4726
spec 66 563 1166
spec 4727 17 4728
refl 4723
law 4730
subst 4725 4491 4470 4729 4731
+ 1 3346
= 4721 4733
spec 4727 1 4728
refl 4720
law 4736
subst 4734 2717 4347 4735 4737
subst 4722 4723 4686 4732 4738
* 1227 8
+ 2859 2861
= 4740 4741
* 3341 8
+ 4635 4637
= 4743 4744
all 4745
spec 74 563 1166
spec 4746 1 4747
spec 4742 17 4748
subst 4719 4720 4686 4739 4749
= 4682 2861
+ 1 127
= 128 4752
spec 15 17 1166
spec 4753 1 4754
refl 4655
law 4756
subst 4751 25 42 4755 4757
subst 4715 4716 4686 4750 4758
refl 4656
law 4760
subst 4714 4655 4686 4759 4761
subst 4685 4687 4681 4713 4762
subst 4684 4656 4681 4763 4761
+ 4347 142
+ 4765 4470
+ 4688 313
+ 4767 4689
= 4768 1
+ 4767 1
= 4770 4704
* 17 3341
+ 4772 5
+ 4773 1
+ 4772 8
= 4774 4775
all 4776
spec 23 4347 1166
spec 4777 142 4778
spec 4771 4470 4779
subst 4769 4694 4681 4702 4780
+ 4765 4491
+ 4767 3346
= 4783 4770
refl 4782
law 4785
subst 4784 4491 4470 4729 4786
= 4678 4733
= 4677 1
+ 142 4347
spec 4460 4347 4461
= 4677 1176
refl 4284
law 4793
subst 4792 2717 4347 4735 4794
subst 4789 4790 4765 4791 4795
refl 4676
law 4797
subst 4788 4284 4765 4796 4798
subst 4679 4782 4766 4787 4799
subst 4679 4766 4681 4781 4800
subst 4679 4681 4656 4764 4801
= 4674 4733
refl 4672
law 4804
subst 4803 2839 4284 1166 4805
subst 4675 4676 4656 4802 4806
+ 4470 313
+ 4356 4808
= 1 4674
+ 4356 313
+ 4811 4470
* 17 1227
+ 4813 526
+ 4814 4689
= 4815 1
+ 313 4470
+ 4356 4817
+ 526 4689
+ 4813 4819
+ 4813 1
= 4820 4821
+ 1 526
= 1277 4823
spec 15 313 1166
spec 4824 4470 4825
refl 4818
law 4827
subst 4822 4817 4808 4826 4828
+ 4814 1
+ 4813 1277
= 4830 4831
* 127 3341
+ 4833 5
+ 4834 1
+ 4833 8
= 4835 4836
all 4837
spec 23 4356 1166
spec 4838 313 4839
spec 4832 4470 4840
subst 4816 4818 4809 4829 4841
+ 4811 4491
+ 4814 3346
= 4844 4830
refl 4843
law 4846
subst 4845 4491 4470 4729 4847
= 4673 1
+ 313 4356
spec 4824 4356 4825
= 4673 1277
spec 4727 5 4728
refl 2839
law 4854
subst 4852 2838 4356 4853 4855
subst 4849 4850 4811 4851 4856
subst 4803 2839 4811 4857 4805
subst 4675 4843 4812 4848 4858
subst 4675 4812 4809 4842 4859
subst 4810 4672 4809 4860 4805
+ 4808 4356
+ 4689 526
+ 4863 4813
= 4864 1
+ 4470 4811
+ 4689 4821
+ 4689 1
+ 4813 4868
= 4867 4869
* 142 3341
+ 4871 8
+ 4871 1
+ 5 4873
= 4872 4874
all 4875
spec 34 4470 1166
spec 4876 4356 4877
spec 4870 313 4878
+ 4470 4850
+ 526 4813
+ 4689 4881
= 4882 4868
refl 4880
law 4884
subst 4883 4850 4811 4851 4885
+ 4863 1
+ 4689 1277
= 4887 4888
+ 4871 5
+ 4890 1
= 4891 4872
all 4892
spec 23 4470 1166
spec 4893 313 4894
spec 4889 4356 4895
subst 4865 4880 4866 4886 4896
subst 4865 4866 4809 4879 4897
+ 4808 2838
+ 4863 4664
= 4900 4887
refl 4899
law 4902
subst 4901 2838 4356 4853 4903
+ 1 4664
= 4670 4905
= 4669 1
= 4669 1277
refl 4667
law 4909
subst 4908 4491 4470 4729 4910
subst 4907 4817 4808 4826 4911
refl 4668
law 4913
subst 4906 4667 4808 4912 4914
subst 4671 4899 4862 4904 4915
subst 4671 4862 4809 4898 4916
subst 4671 4809 4672 4861 4917
subst 4671 4672 4656 4807 4918
= 4665 4905
refl 4661
law 4921
subst 4920 4660 4667 1166 4922
subst 4666 4668 4656 4919 4923
+ 4397 526
+ 4356 4925
= 1 4665
+ 4925 4356
* 142 1227
+ 4929 563
+ 4930 4813
= 4931 1
+ 4356 526
+ 4397 4933
+ 4929 4821
+ 4929 1
+ 4813 4936
= 4935 4937
* 313 3341
+ 4939 8
+ 4939 1
+ 5 4941
= 4940 4942
all 4943
spec 34 4397 1166
spec 4944 4356 4945
spec 4938 526 4946
+ 526 4356
+ 4397 4948
+ 563 4813
+ 4929 4950
= 4951 4936
+ 563 1
+ 1 563
= 4953 4954
spec 15 526 1166
spec 4955 4356 4956
refl 4949
law 4958
subst 4952 4948 4933 4957 4959
+ 4930 1
+ 4929 4953
= 4961 4962
+ 4939 5
+ 4964 1
= 4965 4940
all 4966
spec 23 4397 1166
spec 4967 526 4968
spec 4963 4356 4969
subst 4932 4949 4934 4960 4970
subst 4932 4934 4926 4947 4971
+ 4925 2838
+ 4930 4664
= 4974 4961
refl 4973
law 4976
subst 4975 2838 4356 4853 4977
= 4663 1
+ 526 4397
spec 4955 4397 4956
= 4663 4953
spec 4727 127 4728
refl 4660
law 4984
subst 4982 4317 4397 4983 4985
subst 4979 4980 4925 4981 4986
subst 4920 4660 4925 4987 4922
subst 4666 4973 4928 4978 4988
subst 4666 4928 4926 4972 4989
subst 4927 4661 4926 4990 4922
+ 4356 4397
+ 526 4992
+ 4813 4929
+ 563 4994
= 4995 1
+ 4356 4980
+ 563 4929
+ 4813 4998
= 4999 4821
refl 4997
law 5001
subst 5000 4980 4925 4981 5002
+ 563 4821
+ 4813 4953
= 5004 5005
+ 1227 8
+ 1227 1
+ 5 5008
= 5007 5009
all 5010
spec 34 526 1166
spec 5011 4356 5012
spec 5006 4397 5013
subst 4996 4997 4926 5003 5014
= 4647 4953
= 4646 1
* 563 4717
+ 17 142
* 1227 5019
= 5020 1
+ 2838 4317
+ 4664 4662
= 5023 1
+ 4356 4317
+ 4813 4662
= 5026 4821
refl 5025
law 5028
subst 5027 4317 4397 4983 5029
+ 1 4662
= 5023 5031
refl 5022
law 5033
subst 5032 2838 4356 4853 5034
subst 5024 5025 4992 5030 5035
* 1227 25
+ 4664 2861
= 5037 5038
spec 4746 5 4747
spec 5039 127 5040
subst 5021 5022 4992 5036 5041
= 4646 2861
spec 4336 5 4337
refl 4653
law 5045
subst 5043 150 4717 5044 5046
subst 5017 5018 4992 5042 5047
refl 4654
law 5049
subst 5016 4653 4992 5048 5050
subst 4659 4993 4926 5015 5051
subst 4659 4926 4661 4991 5052
subst 4659 4661 4656 4924 5053
mp 4657 4658 5054
intro 5055
mp 4651 4652 5056
intro 5057
mp 4645 1166 5058
intro 5059
gen 5060
mp 4287 1166 5061
intro 5062
dne 5063
mp 4634 1166 5064
intro 5065
gen 5066
mp 4290 1166 5067
intro 5068
dne 5069
mp 4626 1166 5070
intro 5071
gen 5072
mp 766 1166 5073
intro 5074
dne 5075
mp 4619 1166 5076
intro 5077
gen 5078
mp 769 1166 5079
intro 5080
dne 5081
intro 5082
intro 5083
gen 5084
gen 5085
gen 5086
gen 5087
mp 792 4612 5088
intro 5089
+ 127 161
= 795 5091
imp 5092 89
all 5093
imp 5094 89
= 795 161
imp 5096 89
all 5097
imp 5098 89
+ 142 5
= 762 5100
imp 5101 89
all 5102
imp 5103 89
= 762 142
imp 5105 89
all 5106
imp 5107 89
imp 5104 5108
imp 1265 5109
= 1272 18
imp 5111 89
all 5112
imp 5113 89
= 1272 17
imp 5115 89
all 5116
imp 5117 89
imp 5114 5118
imp 1276 5119
all 5120
spec 746 127 1166
spec 5121 17 5122
spec 5110 163 5123
= 163 163
spec 5097 5 1166
refl 163
law 5127
mp 5125 5126 5128
intro 5129
mp 5099 5124 5130
= 651 748
spec 5093 1 1166
= 793 1
= 1 5091
refl 748
law 5136
subst 5135 748 749 1166 5137
+ 0 793
= 1 5139
= 5139 1
+ 0 1643
spec 3 1643 1166
= 5139 2
refl 749
law 5145
subst 5144 651 1643 2333 5146
subst 5141 5142 1643 5143 5147
subst 5140 749 1643 5148 5146
subst 5134 1643 749 5149 2333
subst 5134 749 748 5138 5150
mp 5132 5133 5151
intro 5152
mp 5095 5131 5153
mp 820 1166 5154
intro 5155
gen 5156
mp 752 1166 5157
intro 5158
dne 5159
mp 729 1166 5160
intro 5161
gen 5162
mp 755 1166 5163
intro 5164
dne 5165
intro 5166
gen 5167
gen 5168
mp 759 5090 5169
intro 5170
+ 5 17
= 651 5172
imp 5173 89
all 5174
imp 5175 89
= 795 18
imp 5177 89
all 5178
imp 5179 89
imp 5180 1450
imp 1161 5181
= 762 18
imp 5183 89
all 5184
imp 5185 89
imp 5186 1265
imp 1975 5187
all 5188
spec 741 17 1166
spec 5189 1 5190
spec 5182 5 5191
mp 737 5192 1166
spec 3129 1 3130
subst 1450 8 13 5194 1166
mp 5176 5193 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
mp 747 5171 5201
intro 5202
+ 127 17
= 795 5204
imp 5205 89
all 5206
+ 142 127
+ 5208 1
= 5209 142
imp 5210 89
all 5211
imp 5212 89
spec 102 142 1166
subst 1276 0 17 3861 5214
intro 5215
= 128 0
imp 5217 89
all 5218
imp 5219 89
spec 612 17 1166
+ 127 142
+ 5222 1
+ 0 142
= 5223 5224
imp 5225 89
all 5226
imp 5227 89
+ 5100 1
+ 0 5
= 5229 5230
imp 5231 89
all 5232
imp 5233 89
= 143 0
imp 5235 89
all 5236
imp 5237 89
imp 5234 5238
+ 313 5
+ 5240 1
= 5241 18
imp 5242 89
all 5243
imp 5244 89
= 1176 17
imp 5246 89
all 5247
imp 5248 89
imp 5245 5249
all 5250
spec 181 17 1166
spec 5251 0 5252
spec 5239 127 5253
= 5209 5224
imp 5255 89
all 5256
imp 5257 89
= 5223 5208
imp 5259 89
all 5260
imp 5261 89
+ 142 313
+ 5263 1
+ 313 142
= 5264 5265
imp 5266 89
all 5267
imp 5268 89
+ 5265 1
= 5270 5
imp 5271 89
all 5272
imp 5273 89
= 5264 5
imp 5275 89
all 5276
imp 5277 89
imp 5274 5278
imp 5269 5279
+ 0 127
+ 313 526
+ 5282 1
= 5283 17
imp 5284 89
all 5285
imp 5286 89
= 5283 5
imp 5288 89
all 5289
imp 5290 89
imp 123 5291
imp 5287 5292
all 5293
+ 17 127
spec 140 5295 1166
spec 5294 5204 5296
spec 5280 5281 5297
= 5295 5204
= 5222 1
imp 5300 5278
spec 125 5295 1166
spec 5301 5204 5302
= 1 5208
spec 4336 17 4337
refl 5204
law 5306
subst 5304 5204 5295 5305 5307
mp 5299 5303 5308
mp 5262 5298 5309
= 143 5224
imp 5311 89
all 5312
imp 5313 89
= 5270 313
imp 5315 89
all 5316
imp 5317 89
imp 1180 5274
imp 5318 5319
+ 526 313
+ 5321 1
= 5322 17
imp 5323 89
all 5324
imp 5325 89
= 5322 5
imp 5327 89
all 5328
imp 5329 89
imp 123 5330
imp 5326 5331
all 5332
spec 140 5204 1166
spec 5333 127 5334
spec 5320 5281 5335
mp 5213 5336 1166
= 127 5281
= 142 1
imp 5339 1180
spec 125 127 1166
spec 5340 5281 5341
= 1 5224
spec 3 127 1166
refl 5281
law 5345
subst 5343 5281 127 5344 5346
mp 5338 5342 5347
mp 5314 5337 5348
mp 5258 5310 5349
mp 5228 5254 5350
mp 5220 5221 5351
mp 644 5216 5352
intro 5353
= 3279 142
imp 5355 89
all 5356
imp 5357 89
= 5209 760
imp 5359 89
all 5360
imp 5361 89
= 5270 2039
imp 5363 89
all 5364
imp 5365 89
+ 2039 1
= 5367 5
imp 5368 89
all 5369
imp 5370 89
imp 5371 5274
imp 5366 5372
spec 5333 795 5334
spec 5373 127 5374
= 5204 795
= 5208 1
imp 5377 5274
spec 125 5204 1166
spec 5378 795 5379
= 1 760
refl 795
law 5382
subst 5381 795 5204 1166 5383
mp 5376 5380 5384
mp 5362 5375 5385
= 3058 142
imp 5387 89
all 5388
imp 5389 89
= 3279 2032
imp 5391 89
all 5392
imp 5393 89
* 526 127
= 5367 5395
imp 5396 89
all 5397
imp 5398 89
+ 5395 1
= 5400 5
imp 5401 89
all 5402
imp 5403 89
imp 5404 5371
imp 5399 5405
+ 4317 1
= 5407 17
imp 5408 89
all 5409
imp 5410 89
= 5407 5
imp 5412 89
all 5413
imp 5414 89
imp 123 5415
imp 5411 5416
all 5417
spec 140 795 1166
spec 5418 793 5419
spec 5406 127 5420
= 1176 313
imp 5422 89
all 5423
imp 5424 89
= 1277 526
imp 5426 89
all 5427
imp 5428 89
= 5367 2041
imp 5430 89
all 5431
imp 5432 89
imp 123 5433
imp 5429 5434
= 4953 563
imp 5436 89
all 5437
imp 5438 89
+ 4491 1
= 5440 2838
imp 5441 89
all 5442
imp 5443 89
imp 123 5444
imp 5439 5445
all 5446
= 5008 127
imp 5448 89
all 5449
imp 5450 89
+ 4664 1
= 5452 163
imp 5453 89
all 5454
imp 5455 89
imp 123 5456
imp 5451 5457
all 5458
all 5459
spec 172 142 1166
spec 5460 142 5461
spec 5447 1 5462
spec 5435 5 5463
spec 107 142 1166
mp 5425 5464 5465
imp 136 89
= 8 127
imp 5468 89
all 5469
imp 5470 89
imp 5467 5471
spec 221 5 1166
spec 5472 1 5473
mp 215 5474 1166
mp 219 5466 5475
mp 5394 5421 5476
= 793 127
= 2032 1
imp 5479 5404
spec 125 793 1166
spec 5480 127 5481
mp 5478 5482 1166
mp 5390 5477 5483
mp 5358 5386 5484
mp 5213 5354 5485
mp 2405 1166 5486
intro 5487
= 1272 142
imp 5489 89
all 5490
imp 5491 89
spec 5490 1 1166
= 2819 5208
+ 1 2041
= 5495 3649
= 2041 142
imp 5496 5497
+ 1 4491
= 5499 13
= 4491 5
imp 5500 5501
all 5502
spec 46 762 1166
spec 5503 127 5504
spec 5498 142 5505
= 3979 1
+ 2032 762
+ 5395 2041
= 5509 1
* 313 25
* 526 150
= 5512 1
= 5512 1272
refl 5511
law 5515
subst 5514 25 5 1166 5516
subst 5513 760 5208 1166 5517
= 1 5512
* 526 128
+ 5395 1272
= 5520 5521
* 563 8
+ 2838 2717
= 5523 5524
all 5525
spec 74 313 1166
spec 5526 17 5527
spec 5522 1 5528
subst 5519 5511 5508 5529 5516
subst 5510 5511 5208 5518 5530
= 3979 5495
= 1 5395
refl 2032
law 5534
subst 5533 2032 142 1166 5535
refl 2819
law 5537
subst 5532 142 2032 5536 5538
subst 5507 5508 5208 5531 5539
mp 5494 5506 5540
mp 2402 5493 5541
intro 5542
mp 5492 1166 5543
intro 5544
gen 5545
mp 122 1166 5546
intro 5547
dne 5548
mp 2405 1166 5549
intro 5550
mp 215 5488 5551
intro 5552
dne 5553
mp 2405 1166 5554
intro 5555
gen 5556
mp 5207 1166 5557
intro 5558
dne 5559
mp 1161 1166 5560
intro 5561
gen 5562
mp 728 1166 5563
intro 5564
dne 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
mp 742 5203 5571
intro 5572
mp 709 1166 1166
intro 5574
intro 5575
mp 711 1166 5576
intro 5577
dne 5578
mp 275 1166 1166
intro 5580
intro 5581
mp 708 5579 5582
intro 5583
dne 5584
mp 275 1166 5585
mp 711 1166 4030
intro 5587
dne 5588
mp 699 1166 5589
imp 703 699
imp 833 5591
all 5592
imp 5593 89
imp 1658 5594
imp 5595 89
imp 5596 89
imp 1780 5597
mp 5596 1166 1166
intro 5599
intro 5600
mp 5598 1166 5601
intro 5602
dne 5603
mp 5593 1166 1166
intro 5605
intro 5606
mp 5595 5604 5607
intro 5608
dne 5609
spec 5592 1 5610
mp 703 5611 1166
mp 699 5612 1166
intro 5613
intro 5614
gen 5615
mp 715 5590 5616
intro 5617
mp 718 5586 5618
intro 5619
intro 5620
gen 5621
gen 5622
gen 5623
mp 725 5573 5624
intro 5625
+ 17 51
+ 5627 1
+ 5 51
= 5628 5629
imp 5630 89
all 5631
imp 5632 89
= 5229 18
imp 5634 89
all 5635
imp 5636 89
= 143 17
imp 5638 89
all 5639
imp 5640 89
imp 5637 5641
all 5642
spec 181 5 1166
spec 5643 1 5644
spec 179 51 5645
= 184 5629
imp 5647 89
all 5648
imp 5649 89
= 5628 183
imp 5651 89
all 5652
imp 5653 89
+ 127 51
+ 5655 1
= 5656 334
imp 5657 89
all 5658
imp 5659 89
= 5656 5
imp 5661 89
all 5662
imp 5663 89
imp 2588 5664
imp 5660 5665
+ 1 51
+ 142 51
+ 5668 1
= 5669 17
imp 5670 89
all 5671
imp 5672 89
= 5669 5
imp 5674 89
all 5675
imp 5676 89
imp 123 5677
imp 5673 5678
all 5679
spec 140 5629 1166
spec 5680 6 5681
spec 5666 5667 5682
= 5629 6
= 5627 1
imp 5685 5664
spec 125 5629 1166
spec 5686 6 5687
+ 51 5
= 1 183
= 183 1
spec 3129 51 3130
= 1 5627
s 4252
+ 17 0
s 5695
= 5696 208
refl 5694
law 5698
subst 5697 4252 5 4254 5699
addS 5 0
law 5701
subst 5685 5694 6 5700 5702
refl 5629
law 5704
subst 5693 5629 6 5703 5705
subst 5691 5629 5689 5692 5706
refl 6
law 5708
subst 5690 6 5689 5707 5709
subst 5685 5689 6 5710 5692
mp 5684 5688 5711
mp 5654 5683 5712
= 7 5629
imp 5714 89
all 5715
imp 5716 89
imp 201 2588
imp 3541 5718
= 312 17
imp 5720 89
all 5721
imp 5722 89
imp 123 1184
imp 5723 5724
all 5725
spec 140 6 1166
spec 5726 208 5727
spec 5719 5667 5728
mp 188 5729 1166
= 208 5667
= 6 1
imp 5732 201
spec 125 208 1166
spec 5733 5667 5734
= 1 5629
spec 15 1 1166
spec 14 51 5737
refl 5667
law 5739
subst 5736 5667 246 5738 5740
= 5629 1
+ 1 0
s 5743
= 5694 208
add0 1
law 5746
refl 5744
law 5748
subst 5745 5743 1 5747 5749
addS 1 0
law 5751
subst 5742 5744 208 5750 5752
subst 5736 5667 208 5753 5740
subst 5732 5667 246 5738 5754
subst 5732 246 5667 5741 5755
mp 5731 5735 5756
mp 5717 5730 5757
mp 5650 5713 5758
mp 5633 5646 5759
intro 5760
gen 5761
gen 5762
mp 695 5626 5763
intro 5764
imp 663 89
all 5766
imp 5767 89
imp 3050 89
all 5769
imp 5770 89
spec 5769 1 1166
imp 867 3050
imp 908 3081
all 5774
imp 3177 3108
all 5776
all 5777
spec 667 127 1166
spec 5778 17 5779
spec 5775 5 5780
spec 5773 1 5781
mp 634 5782 1166
mp 663 5772 5783
intro 5784
mp 5771 1166 5785
intro 5786
gen 5787
mp 636 1166 5788
intro 5789
dne 5790
mp 5768 1166 5791
intro 5792
gen 5793
mp 639 3759 5794
intro 5795
dne 5796
mp 690 1166 5797
intro 5798
= 5 5
imp 206 5800
+ 59 17
= 5802 17
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 201 5807
imp 5808 89
imp 250 5809
imp 5810 89
imp 5801 5811
imp 5812 89
spec 688 5 1166
intro 2154
mp 5801 1166 5815
mp 5810 5816 3828
intro 5817
mp 5813 5814 5818
intro 5819
mp 690 1166 5820
intro 5821
mp 207 5799 5822
intro 5823
dne 5824
gen 5825
gen 5826
mp 692 5765 5827
intro 5828
mp 646 1166 3865
mp 629 1166 3856
spec 654 5 1166
mp 633 1166 3192
intro 5833
dne 5834
mp 631 5832 5835
intro 5836
mp 656 5831 5837
intro 5838
intro 5839
mp 660 5830 5840
intro 5841
intro 5842
gen 5843
gen 5844
gen 5845
gen 5846
mp 668 5829 5847
intro 5848
spec 624 1 1166
mp 250 5850 1166
imp 2953 89
all 5852
imp 5853 89
imp 2966 89
all 5855
imp 5856 89
subst 670 5 208 1166 2154
= 7 183
imp 5859 89
all 5860
imp 5861 89
+ 598 5
= 5863 142
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 89
all 5871
spec 513 1 1166
spec 512 17 5873
+ 1453 1
= 5875 313
imp 5876 89
imp 2572 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 7 314
imp 5886 89
all 5887
imp 5888 89
+ 319 1
= 5890 526
imp 5891 89
imp 5889 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
spec 5898 1 1166
imp 338 5865
imp 5902 89
spec 5880 5 1166
mp 338 1166 1166
mp 5864 5905 1166
intro 5906
mp 5903 5904 5907
intro 5908
mp 5882 5901 5909
intro 5910
mp 5900 1166 5911
intro 5912
gen 5913
mp 5866 1166 5914
intro 5915
dne 5916
intro 5917
mp 5867 1166 1166
intro 5919
intro 5920
mp 5869 1166 5921
intro 5922
dne 5923
mp 5867 5918 5924
intro 5925
mp 5862 1166 1166
intro 5927
intro 5928
mp 5869 1166 5929
intro 5930
dne 5931
mp 5862 5926 5932
intro 5933
mp 5870 5934 1166
mp 5885 1166 5935
intro 5936
gen 5937
mp 5872 5874 5938
intro 5939
dne 5940
subst 5857 208 5 5858 5941
mp 5854 1166 5942
intro 5943
gen 5944
mp 211 5851 5945
intro 5946
dne 5947
intro 5948
gen 5949
gen 5950
mp 643 5849 5951
intro 5952
spec 213 1 1166
mp 207 5954 3826
intro 5955
gen 5956
mp 625 5953 5957
intro 5958
mp 102 1166 2161
spec 92 1 1166
mp 92 1166 5961
intro 1166
intro 5963
gen 5964
mp 616 5962 5965
intro 5966
mp 619 5960 5967
intro 5968
gen 5969
mp 623 5959 5970
intro 5971
spec 229 1 1166
spec 228 0 5973
mp 611 5974 1166
mp 112 5975 3753
intro 5976
gen 5977
mp 613 5972 5978
intro 5979
= 17 339
imp 5981 89
imp 1261 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
= 184 3341
imp 5988 89
all 5989
imp 5990 89
imp 5991 467
all 5992
all 5993
* 1371 5
s 5995
= 471 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 127
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 89
imp 5994 6010
imp 6011 89
imp 6012 89
imp 443 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
= 127 322
imp 6022 89
imp 6021 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
s 1494
= 7 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 5
= 127 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
imp 6042 89
all 6043
= 313 373
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 371 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
all 6054
spec 524 5 1166
spec 6055 1 6056
spec 522 127 6057
= 184 3366
imp 6059 89
all 6060
imp 6061 89
imp 6062 467
all 6063
all 6064
s 1227
* 6066 5
s 6067
= 471 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 127
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
imp 6081 89
imp 6065 6082
imp 6083 89
imp 6084 89
imp 443 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
* 314 1
= 142 6094
imp 6095 89
imp 6093 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
spec 6099 1 1166
= 142 436
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 434 6107
imp 6108 89
= 526 373
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 371 6114
imp 6115 89
= 526 459
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 457 6121
imp 6122 89
imp 6116 6123
imp 1231 6124
all 6125
all 6126
= 184 1236
imp 6128 89
all 6129
imp 6130 89
+ 1241 17
= 142 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6131 6137
imp 6138 89
imp 6139 89
imp 6127 6140
imp 6141 89
imp 6142 89
imp 6109 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
spec 6019 17 1166
* 51 17
s 6150
= 288 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 51
= 127 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
* 183 142
s 6165
= 7 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 5
= 313 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
* 451 142
s 6180
= 450 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 448
= 313 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6179 6194
imp 567 6195
all 6196
all 6197
imp 6198 6043
imp 6199 89
imp 6200 89
imp 6164 6201
imp 6202 89
spec 6146 5 1166
mp 6164 1166 1166
= 471 6066
imp 6206 89
all 6207
imp 6208 89
* 334 313
s 6210
= 7 6211
imp 6212 89
all 6213
imp 6214 89
* 1 6211
+ 6216 5
= 526 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6215 6222
imp 6223 89
s 1453
+ 6225 1
s 334
* 6227 313
s 6228
= 6226 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 1453
= 526 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6224 6242
imp 6209 6243
s 3341
= 184 6245
imp 6246 89
all 6247
imp 6248 89
* 183 526
s 6250
= 7 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 5
= 563 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
* 451 526
s 6265
= 450 6266
imp 6267 89
all 6268
imp 6269 89
* 1 6266
+ 6271 448
= 563 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6270 6277
imp 6278 89
imp 6264 6279
imp 6249 6280
all 6281
spec 6282 5 1166
spec 6244 1 6283
= 4953 1371
imp 6285 89
all 6286
imp 6287 89
= 5008 5
imp 6289 89
all 6290
imp 6291 89
imp 6292 2588
imp 3318 6293
spec 5726 526 5727
spec 6294 527 6295
mp 567 6296 1166
spec 117 526 1166
mp 6288 6297 6298
mp 1375 6284 6299
mp 6179 6300 1166
intro 6301
intro 6302
gen 6303
gen 6304
mp 6198 1166 6305
mp 6042 6306 1166
intro 6307
mp 6200 6205 6308
intro 6309
mp 6203 6204 6310
intro 6311
mp 6148 6149 6312
intro 6313
mp 6021 1166 6314
+ 572 1
* 1379 17
s 6317
= 6316 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 571
= 127 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
= 312 6318
imp 6332 89
all 6333
imp 6334 89
+ 6323 142
= 127 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6335 6341
imp 6342 89
s 527
* 6344 127
s 6345
= 1187 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 313
= 142 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
= 7 6346
imp 6360 89
all 6361
imp 6362 89
+ 6351 5
= 142 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 5339
imp 6359 6372
s 1371
* 6374 142
s 6375
= 184 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 17
= 313 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
= 7 6376
imp 6390 89
all 6391
imp 6392 89
+ 6381 5
= 313 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 6401 119
imp 6389 6402
all 6403
= 184 6211
imp 6405 89
all 6406
imp 6407 89
+ 6216 17
= 526 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6224 119
imp 6416 6417
all 6418
all 6419
= 563 402
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 400 6425
imp 6426 89
= 563 414
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 413 6432
imp 6433 89
imp 6434 119
imp 6427 6435
all 6436
all 6437
all 6438
spec 427 17 1166
spec 6439 5 6440
spec 6420 311 6441
spec 6404 127 6442
spec 6373 322 6443
mp 6343 6444 1166
= 1187 314
imp 6446 89
all 6447
imp 6448 89
= 3614 527
imp 6450 89
all 6451
imp 6452 89
* 527 127
s 6454
= 7 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 5
= 142 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
+ 1236 1
= 6469 6346
imp 6470 89
all 6471
imp 6472 89
+ 6351 1235
= 142 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
imp 6468 6481
imp 6453 6482
imp 1375 6195
all 6484
spec 6485 142 1166
spec 6483 1 6486
spec 107 311 1166
mp 6449 6487 6488
mp 6042 6489 1166
mp 6331 6445 6490
mp 6022 6315 6491
intro 6492
mp 6025 6102 6493
intro 6494
mp 6101 1166 6495
intro 6496
gen 6497
mp 6044 6058 6498
intro 6499
dne 6500
intro 6501
mp 550 1166 1166
intro 6503
intro 6504
mp 552 1166 6505
intro 6506
dne 6507
mp 550 6502 6508
intro 6509
mp 534 1166 1166
intro 6511
intro 6512
mp 552 1166 6513
intro 6514
dne 6515
mp 534 6510 6516
intro 6517
mp 553 1166 1166
intro 6519
intro 6520
mp 555 1166 6521
intro 6522
dne 6523
mp 553 6518 6524
intro 6525
mp 443 1166 1166
intro 6527
intro 6528
mp 555 1166 6529
intro 6530
dne 6531
mp 443 6526 6532
intro 6533
mp 556 6534 1166
mp 6028 1166 6535
intro 6536
gen 6537
mp 558 1166 6538
intro 6539
dne 6540
mp 5987 1166 6541
intro 6542
gen 6543
mp 561 1166 6544
intro 6545
dne 6546
intro 6547
gen 6548
gen 6549
mp 608 5980 6550
intro 6551
imp 389 89
all 6553
* 396 1
+ 6555 5
= 6556 17
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 413 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
* 208 5
spec 513 6567 1166
spec 6566 17 6568
imp 421 89
all 6570
imp 6571 89
spec 6570 1 1166
= 6556 313
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 413 6578
imp 6579 89
imp 6580 421
* 183 313
s 6582
= 7 6583
imp 6584 89
all 6585
imp 6586 89
* 6583 1
+ 6588 5
= 6589 526
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
* 1 6583
+ 6597 5
= 526 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6587 6603
imp 6604 89
imp 6596 6605
all 6606
= 382 563
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 371 6612
imp 6613 89
= 563 373
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 371 6619
imp 6620 89
imp 6614 6621
all 6622
all 6623
spec 518 127 1166
spec 6624 17 6625
spec 6607 5 6626
spec 6581 1 6627
mp 389 6628 1166
mp 380 6573 6629
intro 6630
mp 6572 1166 6631
intro 6632
gen 6633
mp 6554 6569 6634
intro 6635
dne 6636
gen 6637
gen 6638
gen 6639
mp 525 6552 6640
intro 6641
mp 371 1166 1166
intro 6643
intro 6644
mp 388 1166 6645
intro 6646
dne 6647
mp 371 1166 6648
mp 386 1166 1166
intro 6650
intro 6651
mp 388 1166 6652
intro 6653
dne 6654
spec 404 1 1166
* 396 5
+ 6657 17
= 6658 42
= 6555 401
spec 66 367 1166
spec 6660 1 6661
refl 382
law 6663
subst 6659 381 372 6662 6664
= 1 6658
subst 6666 382 142 1166 6664
subst 3533 382 373 6665 6667
mp 374 6656 6668
intro 6669
mp 406 1166 6670
intro 6671
gen 6672
mp 385 6655 6673
intro 6674
dne 6675
mp 377 6649 6676
intro 6677
intro 6678
gen 6679
gen 6680
gen 6681
gen 6682
mp 519 6642 6683
intro 6684
= 352 183
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 351 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 512 6695
all 6696
= 5863 0
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 5862 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
ind 512
+ 58 0
= 6709 0
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 501 6714
imp 6715 89
spec 6705 0 1166
spec 501 1 1166
mp 501 1166 6718
* 208 0
+ 6720 0
= 6721 0
spec 6711 0 1166
* 6 0
+ 6724 0
= 6725 1
mul0 208
law 6727
add0 6720
law 6729
subst 6726 6720 0 6728 6730
mp 6722 6723 6731
intro 6732
mp 6713 6719 6733
intro 6734
mp 6716 6717 6735
intro 6736
mp 6707 6708 6737
+ 322 5
= 6739 334
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 2572 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
mp 506 1166 1166
intro 6750
intro 6751
mp 508 1166 6752
intro 6753
dne 6754
+ 6094 5
= 6756 311
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 5889 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
= 6 334
imp 6767 89
+ 451 1
= 6769 311
imp 6770 89
all 6771
imp 6772 89
+ 322 183
= 6774 334
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
spec 6764 6 1166
= 184 311
imp 6783 89
all 6784
imp 6785 89
imp 5691 89
+ 6227 1
= 6788 5
imp 6789 89
all 6790
imp 6791 89
imp 6787 6792
imp 2588 6793
spec 225 6 1166
spec 6794 334 6795
mp 6786 6796 1166
mp 6768 6797 1166
mp 6773 1166 6798
+ 339 6
= 6800 183
spec 6776 1 1166
+ 319 183
= 6803 1
s 352
+ 319 17
s 6806
= 6807 208
refl 6805
law 6809
subst 6808 352 17 1166 6810
addS 339 5
law 6812
subst 6804 6805 183 6811 6813
mp 6801 6802 6814
intro 6815
mp 6778 6799 6816
intro 6817
mp 6781 6782 6818
intro 6819
mp 6766 1166 6820
intro 6821
+ 322 0
= 6823 334
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 3480 6828
imp 6829 89
spec 6764 0 1166
spec 501 127 1166
mp 3480 1166 6832
* 334 208
+ 6834 0
= 6835 183
spec 6825 208 1166
* 311 6
+ 6838 0
= 6839 1
+ 339 334
+ 319 311
= 6842 1
+ 64 1
+ 64 183
= 6844 6845
= 1 311
subst 5690 6 334 1166 5709
refl 334
law 6849
subst 6847 334 6 6848 6850
+ 58 6
refl 6852
law 6853
subst 6846 6 334 6851 6854
subst 6843 6800 183 6814 6855
mulS 334 1
law 6857
add0 6834
law 6859
subst 6840 6834 6841 6858 6860
subst 6840 6841 183 6856 6861
mp 6836 6837 6862
intro 6863
mp 6827 6833 6864
intro 6865
mp 6830 6831 6866
intro 6867
mp 6766 1166 6868
intro 6869
mp 6768 6822 6870
intro 6871
dne 6872
mp 6766 1166 6873
intro 6874
gen 6875
mp 505 6755 6876
intro 6877
dne 6878
intro 6879
mp 351 1166 1166
intro 6881
intro 6882
mp 508 1166 6883
intro 6884
dne 6885
mp 351 6880 6886
mp 6749 1166 6887
intro 6888
gen 6889
mp 511 1166 6890
intro 6891
dne 6892
intro 6893
gen 6894
mp 6697 6738 6895
gen 6896
mp 514 6685 6897
intro 6898
gen 3852
mp 502 6899 6900
intro 6901
= 5 51
= 17 51
= 312 6151
imp 6905 89
all 6906
imp 6907 89
+ 6156 142
= 127 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
= 7 6151
imp 6917 89
all 6918
imp 6919 89
+ 6156 5
= 127 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6920 6926
imp 6927 89
imp 6928 3258
imp 6916 6929
* 51 127
s 6931
= 184 6932
imp 6933 89
all 6934
imp 6935 89
* 1 6932
+ 6937 17
= 142 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
= 7 6932
imp 6946 89
all 6947
imp 6948 89
+ 6937 5
= 142 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 119
imp 6945 6958
all 6959
= 526 402
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 400 6965
imp 6966 89
= 526 414
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 413 6972
imp 6973 89
imp 6974 119
imp 6967 6975
all 6976
all 6977
all 6978
spec 427 5 1166
spec 6979 1 6980
spec 425 0 6981
spec 6960 17 6982
spec 6930 51 6983
mp 483 6984 1166
mp 443 6985 1166
intro 6986
mp 483 1166 1166
intro 6988
intro 6989
mp 485 1166 6990
intro 6991
dne 6992
mp 483 6987 6993
intro 6994
mp 470 1166 1166
intro 6996
intro 6997
mp 485 1166 6998
intro 6999
dne 7000
mp 470 6995 7001
intro 7002
mp 486 1166 1166
intro 7004
intro 7005
mp 488 1166 7006
intro 7007
dne 7008
mp 486 7003 7009
intro 7010
mp 488 1166 6529
intro 7012
dne 7013
mp 443 7011 7014
intro 7015
mp 489 7016 1166
mp 6904 1166 7017
intro 7018
gen 7019
mp 491 1166 7020
intro 7021
dne 7022
mp 6903 1166 7023
intro 7024
gen 7025
mp 494 1166 7026
intro 7027
dne 7028
intro 7029
gen 7030
mp 497 6902 7031
intro 7032
+ 6555 17
= 7034 313
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 400 7039
imp 7040 89
* 311 313
s 7042
= 471 7043
imp 7044 89
all 7045
imp 7046 89
* 7043 1
+ 7048 127
= 7049 526
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 7 7043
imp 7057 89
all 7058
imp 7059 89
+ 7048 5
= 7061 526
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 910
imp 7056 7069
* 314 526
s 7071
= 184 7072
imp 7073 89
all 7074
imp 7075 89
* 7072 1
+ 7077 17
= 7078 563
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
= 7 7072
imp 7086 89
all 7087
imp 7088 89
+ 7077 5
= 7090 563
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 119
imp 7085 7098
all 7099
= 340 1227
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 338 7105
imp 7106 89
= 352 1227
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 351 7112
imp 7113 89
imp 7114 119
imp 7107 7115
all 7116
all 7117
spec 364 142 1166
spec 7118 366 7119
spec 7100 5 7120
spec 7070 1 7121
* 1 7043
+ 7123 5
= 526 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7060 7129
imp 7130 89
imp 7131 7068
* 6251 1
+ 7133 5
= 7134 563
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 6255 7139
imp 7140 89
imp 6264 7141
all 7142
= 1227 373
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 371 7148
imp 7149 89
= 382 1227
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 371 7155
imp 7156 89
imp 7150 7157
all 7158
all 7159
spec 393 142 1166
spec 7160 127 7161
spec 7143 17 7162
spec 7132 5 7163
mp 409 7164 1166
mp 7041 7122 7165
spec 7132 1 7163
mp 421 7167 1166
mp 6580 7166 7168
intro 7169
intro 7170
gen 7171
gen 7172
gen 7173
gen 7174
gen 7175
mp 428 7033 7176
intro 7177
mp 379 1166 6645
intro 7179
dne 7180
mp 371 1166 7181
mp 377 1166 1166
intro 7183
intro 7184
mp 379 1166 7185
intro 7186
dne 7187
spec 7036 1 1166
= 6658 1
subst 1513 142 373 1166 3663
subst 7190 373 142 7191 6665
mp 383 7189 7192
intro 7193
mp 7038 1166 7194
intro 7195
gen 7196
mp 376 7188 7197
intro 7198
dne 7199
mp 386 7182 7200
intro 7201
intro 7202
gen 7203
gen 7204
gen 7205
gen 7206
mp 394 7178 7207
intro 7208
imp 324 89
all 7210
= 127 17
= 320 6806
= 3649 4752
= 142 127
imp 7214 7215
spec 3655 17 3656
spec 7216 319 7217
+ 1494 142
= 7219 1
= 526 1
+ 6094 127
+ 1494 127
= 7222 7223
imp 5471 910
imp 136 7225
spec 229 5 1166
spec 7226 1 7227
= 471 314
imp 7229 89
all 7230
imp 7231 89
= 312 527
imp 7233 89
all 7234
imp 7235 89
+ 571 127
= 7237 526
+ 6094 142
= 7239 526
imp 7240 219
imp 7238 7241
imp 7236 7242
= 1187 1371
imp 7244 89
all 7245
imp 7246 89
+ 1235 142
= 7248 563
* 527 1
+ 7250 313
= 7251 563
imp 7252 219
imp 7249 7253
imp 7247 7254
all 7255
= 3614 6066
imp 7257 89
all 7258
imp 7259 89
+ 5995 313
= 7261 1227
* 1371 1
+ 7263 17
= 7264 1227
imp 7265 219
imp 7262 7266
imp 7260 7267
all 7268
all 7269
= 312 6245
imp 7271 89
all 7272
imp 7273 89
+ 6067 127
= 7275 3341
* 6066 1
+ 7277 17
= 7278 3341
imp 7279 219
imp 7276 7280
imp 7274 7281
all 7282
all 7283
all 7284
all 3581
spec 332 313 1166
spec 7286 142 7287
spec 7285 17 7288
spec 7270 127 7289
spec 7256 1 7290
spec 7243 5 7291
mp 7232 7292 1166
mp 324 7293 1166
mp 321 7294 1166
mp 123 7228 7295
= 1187 527
imp 7297 89
all 7298
imp 7299 89
= 7219 526
= 7222 526
imp 7302 5471
imp 7301 7303
imp 7300 7304
= 3614 1371
imp 7306 89
all 7307
imp 7308 89
+ 1235 313
= 7310 563
+ 7250 142
= 7312 563
imp 7313 219
imp 7311 7314
imp 7309 7315
all 7316
= 3627 6066
imp 7318 89
all 7319
imp 7320 89
+ 5995 526
= 7322 1227
imp 7323 7266
imp 7321 7324
all 7325
all 7326
spec 7285 127 7288
spec 7327 17 7328
spec 7317 5 7329
spec 7305 1 7330
mp 318 7331 1166
mp 321 7332 1166
mp 324 7333 1166
mp 219 7296 7334
subst 670 5 1 7335 2154
subst 294 1 5 7336 3823
refl 6806
law 7338
subst 7224 5 1 7337 7339
= 1 7237
refl 323
law 7342
subst 7341 323 313 1166 7343
subst 7221 323 6806 7340 7344
subst 7220 313 6806 7345 1166
mp 7213 7218 7346
mp 7212 1166 7347
intro 7348
gen 7349
mp 7211 1166 7350
intro 7351
dne 7352
mp 37 1166 7353
intro 7354
gen 7355
mp 343 1166 7356
intro 7357
dne 7358
intro 7359
mp 356 1166 1166
intro 7361
intro 7362
mp 358 1166 7363
intro 7364
dne 7365
mp 356 7360 7366
intro 7367
mp 358 1166 6883
intro 7369
dne 7370
mp 351 7368 7371
intro 7372
mp 359 7373 1166
intro 7374
mp 344 1166 1166
intro 7376
intro 7377
mp 346 1166 7378
intro 7379
dne 7380
mp 344 7375 7381
intro 7382
intro 5905
intro 7384
mp 346 1166 7385
intro 7386
dne 7387
mp 338 7383 7388
intro 7389
mp 347 7390 1166
intro 7391
intro 7392
gen 7393
gen 7394
gen 7395
gen 7396
mp 365 7209 7397
intro 7398
s 7219
+ 7400 1
= 7401 7219
imp 7402 89
all 7403
imp 7404 89
spec 196 320 1166
+ 7237 1
= 7407 7219
imp 7408 89
all 7409
imp 7410 89
= 7401 7237
imp 7412 89
all 7413
imp 7414 89
+ 6454 313
s 7416
+ 7417 1
* 527 17
+ 7419 142
= 7418 7420
imp 7421 89
all 7422
imp 7423 89
+ 7420 1
= 7425 5
imp 7426 89
all 7427
imp 7428 89
= 7418 5
imp 7430 89
all 7431
imp 7432 89
imp 7429 7433
imp 7424 7434
* 1371 142
+ 7436 526
s 7437
+ 7438 1
= 7439 17
imp 7440 89
all 7441
imp 7442 89
= 7439 5
imp 7444 89
all 7445
imp 7446 89
imp 123 7447
imp 7443 7448
all 7449
s 320
spec 140 7451 1166
spec 7450 323 7452
spec 7435 320 7453
+ 1494 314
+ 7455 1
= 7456 7237
imp 7457 89
all 7458
imp 7459 89
= 7401 7455
imp 7461 89
all 7462
imp 7463 89
+ 6454 527
= 7418 7465
imp 7466 89
all 7467
imp 7468 89
+ 7465 1
= 7470 5
imp 7471 89
all 7472
imp 7473 89
imp 7474 7433
imp 7469 7475
spec 7450 6842 7452
spec 7476 323 7477
+ 1494 311
+ 7479 1
= 7480 7455
imp 7481 89
all 7482
imp 7483 89
= 7401 7479
imp 7485 89
all 7486
imp 7487 89
+ 6454 314
= 7418 7489
imp 7490 89
all 7491
imp 7492 89
+ 7489 1
= 7494 5
imp 7495 89
all 7496
imp 7497 89
imp 7498 7433
imp 7493 7499
+ 319 334
spec 7450 7501 7452
spec 7500 6842 7502
= 7451 7501
= 7400 1
imp 7505 7433
spec 125 7451 1166
spec 7506 7501 7507
= 1 7479
addS 319 127
law 7510
refl 7501
law 7512
subst 7509 7501 7451 7511 7513
mp 7504 7508 7514
mp 7488 7503 7515
+ 1494 1
= 7517 1494
imp 7518 89
all 7519
imp 7520 89
+ 6454 1
= 7522 6454
imp 7523 89
all 7524
imp 7525 89
+ 6454 5
= 7494 7527
imp 7528 89
all 7529
imp 7530 89
imp 1195 7531
imp 7526 7532
+ 7436 1
= 7534 7436
imp 7535 89
all 7536
imp 7537 89
+ 7436 17
+ 7539 1
+ 7436 5
= 7540 7541
imp 7542 89
all 7543
imp 7544 89
imp 123 7545
imp 7538 7546
all 7547
* 6066 313
+ 7549 1
= 7550 127
imp 7551 89
all 7552
imp 7553 89
+ 7549 17
+ 7555 1
= 7556 150
imp 7557 89
all 7558
imp 7559 89
imp 123 7560
imp 7554 7561
all 7562
all 7563
spec 159 319 1166
spec 7564 319 7565
spec 7548 334 7566
spec 7533 311 7567
spec 107 319 1166
mp 7521 7568 7569
mp 318 7570 1166
mp 7484 7516 7571
mp 7464 7478 7572
+ 571 1
= 7574 7237
imp 7575 89
all 7576
imp 7577 89
= 7456 571
imp 7579 89
all 7580
imp 7581 89
= 7470 7419
imp 7583 89
all 7584
imp 7585 89
+ 7419 1
= 7587 5
imp 7588 89
all 7589
imp 7590 89
imp 7591 7474
imp 7586 7592
+ 7436 1371
+ 7594 1
= 7595 17
imp 7596 89
all 7597
imp 7598 89
= 7595 5
imp 7600 89
all 7601
imp 7602 89
imp 123 7603
imp 7599 7604
all 7605
spec 140 6842 1166
spec 7606 322 7607
spec 7593 323 7608
* 314 183
+ 7610 1
= 7611 571
imp 7612 89
all 7613
imp 7614 89
= 7456 7610
imp 7616 89
all 7617
imp 7618 89
* 527 334
= 7470 7620
imp 7621 89
all 7622
imp 7623 89
+ 7620 1
= 7625 5
imp 7626 89
all 7627
imp 7628 89
imp 7629 7474
imp 7624 7630
spec 7606 6838 7607
spec 7631 322 7632
= 6842 6838
= 7455 1
imp 7635 7474
spec 125 6842 1166
spec 7636 6838 7637
= 1 7610
mulS 311 5
law 7640
refl 6838
law 7642
subst 7639 6838 6842 7641 7643
mp 7634 7638 7644
mp 7619 7633 7645
= 7625 1235
imp 7647 89
all 7648
imp 7649 89
imp 2588 7650
imp 6453 7651
= 3627 1371
imp 7653 89
all 7654
imp 7655 89
* 1371 17
+ 7657 1
= 7658 5995
imp 7659 89
all 7660
imp 7661 89
imp 123 7662
imp 7656 7663
all 7664
+ 6066 1
= 7666 127
imp 7667 89
all 7668
imp 7669 89
* 6066 17
+ 7671 1
= 7672 163
imp 7673 89
all 7674
imp 7675 89
imp 123 7676
imp 7670 7677
all 7678
all 7679
spec 172 311 1166
spec 7680 311 7681
spec 7665 6 7682
spec 7652 1 7683
mp 6449 7684 6488
mp 201 7685 1166
mp 7615 7646 7686
mp 7582 7609 7687
= 323 323
spec 7576 17 1166
mp 7689 7690 7343
intro 7691
mp 7578 7688 7692
mp 7460 7573 7693
mp 7415 7454 7694
= 323 320
= 7237 1
imp 7697 7429
spec 125 323 1166
spec 7698 320 7699
= 1 7219
refl 320
law 7702
subst 7701 320 313 1166 7703
subst 7697 313 320 7704 1166
mp 7696 7700 7705
mp 7411 7695 7706
mp 7405 7406 7707
intro 7708
imp 219 89
spec 309 1 1166
spec 308 5 7711
mp 7710 7712 1166
mp 201 7709 7713
intro 7714
dne 7715
intro 7716
intro 7717
intro 7718
gen 7719
gen 7720
gen 7721
gen 7722
gen 7723
gen 7724
mp 333 7399 7725
intro 7726
imp 294 89
spec 225 1 1166
spec 224 5 7729
mp 219 7730 5475
imp 910 136
spec 125 5 1166
spec 7732 1 7733
subst 294 1 5 1166 3823
mp 119 7734 7735
mp 123 1166 7736
intro 7737
mp 7728 7731 7738
intro 7739
gen 7740
gen 7741
mp 310 7727 7742
intro 7743
= 51 1
imp 7745 89
imp 292 7746
spec 204 51 1166
spec 7747 1 7748
mp 292 1166 1166
intro 7750
intro 7751
mp 299 1166 7752
intro 7753
dne 7754
mp 292 7749 7755
subst 294 1 51 1166 3823
mp 7745 7756 7757
intro 7758
spec 285 1 1166
mp 283 7760 1166
mp 284 7759 7761
intro 7762
intro 7763
gen 7764
mp 303 7744 7765
intro 7766
spec 278 1 1166
spec 277 51 7768
mp 283 7769 1166
mp 97 7770 1842
intro 7771
gen 7772
mp 286 7767 7773
intro 7774
imp 207 136
imp 737 7776
spec 264 5 1166
spec 7777 1 7778
mp 261 7779 1166
mp 207 7780 1166
mp 123 7228 7781
spec 264 1 1166
spec 263 5 7783
mp 275 7784 1166
mp 1870 7785 1166
mp 219 7782 7786
mp 119 1166 7787
intro 7788
subst 119 0 5 2155 1166
intro 7790
= 48 17
imp 7792 89
all 7793
imp 7794 89
spec 270 5 1166
subst 699 1 0 1166 1166
mp 7795 7796 7797
mp 669 7791 7798
subst 294 1 5 7799 3823
mp 119 1166 7800
intro 7801
mp 207 7789 7802
intro 7803
dne 7804
mp 119 1166 7805
intro 7806
subst 910 0 1 3824 1166
intro 7808
spec 270 1 1166
subst 275 5 0 1166 1166
mp 269 7810 7811
mp 206 7809 7812
mp 119 1166 7813
intro 7814
mp 1870 7807 7815
intro 7816
dne 7817
intro 7818
intro 7819
gen 7820
gen 7821
mp 279 7775 7822
intro 7823
spec 49 1 1166
= 1 3210
refl 48
law 7827
subst 7826 48 5 1166 7828
subst 910 48 0 7825 7829
mp 669 1166 7830
intro 7831
gen 7832
mp 268 1166 7833
intro 7834
dne 7835
intro 7836
gen 7837
mp 271 7824 7838
intro 7839
= 2946 17
imp 7841 89
all 7842
imp 7843 89
= 128 163
imp 7845 89
all 7846
imp 7847 89
= 143 161
imp 7849 89
all 7850
imp 7851 89
= 162 5
imp 7853 89
all 7854
imp 7855 89
imp 7856 1434
imp 7852 7857
imp 123 1180
imp 5249 7859
all 7860
spec 140 17 1166
spec 7861 70 7862
spec 7858 5 7863
= 143 793
imp 7865 89
all 7866
imp 7867 89
imp 250 7868
spec 256 17 1166
spec 7869 1 7870
mp 250 7871 3758
mp 7848 7864 7872
imp 4237 7856
spec 125 70 1166
spec 7874 5 7875
mp 258 7876 1166
mp 7844 7873 7877
intro 7878
= 163 651
subst 7880 1 0 1166 1768
subst 4237 2986 0 3002 7881
subst 910 70 0 7882 4250
mp 669 1166 7883
intro 7884
mp 207 7879 7885
mp 132 1166 7886
intro 7887
gen 7888
mp 260 1166 7889
intro 7890
dne 7891
intro 7892
intro 7893
gen 7894
gen 7895
mp 265 7840 7896
intro 7897
+ 1678 1
= 7899 69
imp 7900 89
all 7901
imp 7902 89
= 25 1678
imp 7904 89
all 7905
imp 7906 89
* 127 51
= 128 7908
imp 7909 89
all 7910
imp 7911 89
+ 7908 1
= 7913 5
imp 7914 89
all 7915
imp 7916 89
imp 7917 136
imp 7912 7918
imp 123 1434
imp 5641 7920
all 7921
* 5 51
spec 140 5 1166
spec 7922 7923 7924
spec 7919 59 7925
= 5 7923
spec 7732 7923 7733
= 1 1678
spec 53 5 1166
refl 7923
law 7931
subst 7929 7923 5 7930 7932
mp 7927 7928 7933
mp 7907 7926 7934
= 7913 163
imp 7936 89
all 7937
imp 7938 89
imp 250 7939
imp 2457 7940
= 143 142
imp 7942 89
all 7943
imp 7944 89
= 162 793
imp 7946 89
all 7947
imp 7948 89
imp 123 7949
imp 7945 7950
all 7951
= 3058 163
imp 7953 89
all 7954
imp 7955 89
imp 123 7956
imp 3528 7957
all 7958
all 7959
spec 172 5 1166
spec 7960 5 7961
spec 7952 51 7962
spec 7941 1 7963
mp 2453 7964 2479
mp 250 7965 1166
mp 7903 7935 7966
intro 7967
gen 7968
gen 7969
mp 257 7898 7970
intro 7971
imp 132 89
= 236 235
= 128 142
imp 7975 89
all 7976
imp 7977 89
= 235 2188
imp 7979 2644
imp 7978 7980
= 2188 236
imp 7982 909
imp 5641 7983
all 7984
spec 241 5 1166
spec 7985 17 7986
spec 7981 1 7987
imp 1434 89
imp 7989 2555
spec 221 17 1166
spec 7990 5 7991
mp 7973 7992 1166
mp 987 7988 7993
* 127 6
= 1 7995
refl 235
law 7997
subst 7996 235 236 1166 7998
mp 7974 7994 7999
subst 670 5 17 8000 2154
mp 37 1166 8001
intro 8002
= 2188 235
imp 8004 7212
imp 147 8005
* 142 208
= 8007 236
imp 8008 3284
imp 5249 8009
all 8010
spec 241 17 1166
spec 8011 5 8012
spec 8006 1 8013
mp 132 8014 1166
mp 237 8015 1166
mp 37 1166 8016
intro 8017
mp 7973 8003 8018
intro 8019
dne 8020
intro 8021
gen 8022
gen 8023
gen 8024
mp 245 7972 8025
intro 8026
* 1 6
= 8028 0
= 142 143
+ 142 0
= 1 8031
refl 2997
law 8033
subst 8032 2997 127 2999 8034
subst 8030 0 1 3824 8035
subst 5339 128 17 1166 8036
intro 8037
= 6844 0
+ 1642 1
= 8040 0
imp 8041 206
spec 233 64 1166
spec 8042 1 8043
+ 1642 5
= 8045 1
* 5 183
= 1 8047
mulS 1 5
law 8049
refl 8028
law 8051
subst 8048 8028 6844 8050 8052
subst 8046 8028 0 1166 8053
mp 8039 8044 8054
mp 206 8038 8055
intro 8056
+ 7995 8028
+ 7995 0
= 8058 8059
+ 1 8047
= 8061 5743
= 8047 0
imp 8062 8063
* 17 334
+ 1 8065
= 8066 13
= 8065 5
imp 8067 8068
all 8069
spec 46 8028 1166
spec 8070 0 8071
spec 8064 7995 8072
* 142 183
+ 8074 8047
= 8075 1
* 128 6
* 5100 183
= 8078 1
* 17 6
* 127 183
= 8081 1
+ 8074 0
= 1 8083
add0 7995
law 8085
refl 8059
law 8087
subst 8084 8059 7995 8086 8088
= 1 8074
refl 7995
law 8091
subst 8090 7995 8080 1166 8092
subst 8082 7995 8059 8089 8093
* 1 183
= 8078 8095
refl 8077
law 8097
subst 8096 128 17 1166 8098
subst 8079 8080 8059 8094 8099
+ 1918 127
+ 64 8101
+ 1 8102
= 1 8078
* 4752 5689
+ 5 142
+ 51 17
* 8106 8107
= 8108 1
+ 1 64
+ 8110 8101
+ 5 1642
+ 8112 1
+ 5 8040
= 8113 8114
spec 23 1 1166
spec 22 64 8116
spec 8115 8101 8117
* 1 5689
* 127 5689
+ 8119 8120
* 5 8107
* 142 8107
+ 8122 8123
= 8124 1
+ 8110 8120
+ 8112 8123
= 8127 8113
= 8123 1
+ 127 1918
spec 4336 1918 4337
+ 7908 163
+ 1710 161
= 8133 1
+ 127 163
+ 142 161
= 8136 143
refl 8135
law 8138
subst 8137 163 1918 2238 8139
+ 1 161
= 8133 8141
spec 53 127 1166
refl 8132
law 8144
subst 8142 7908 127 8143 8145
subst 8134 8135 8130 8140 8146
* 142 246
+ 1710 795
= 8148 8149
* 313 8
+ 760 762
= 8151 8152
all 8153
spec 74 127 1166
spec 8154 51 8155
spec 8150 5 8156
subst 8129 8132 8130 8147 8157
subst 8129 8130 8101 8131 8158
refl 8126
law 8160
subst 8128 8120 8101 8159 8161
+ 1 8123
= 8124 8163
= 8122 1
+ 52 64
+ 7923 1642
+ 1 1642
= 8167 8168
spec 53 1 1166
refl 8166
law 8171
subst 8169 52 1 8170 8172
* 5 246
+ 7923 59
= 8174 8175
spec 74 1 1166
spec 73 51 8177
spec 8176 5 8178
subst 8165 8166 8110 8173 8179
refl 8121
law 8181
subst 8164 8119 8110 8180 8182
subst 8125 8126 8111 8162 8183
* 8106 1
+ 59 795
= 8185 8186
spec 80 1 1166
spec 79 127 8188
spec 8187 5689 8189
subst 8109 8121 8111 8184 8190
subst 8109 8111 8103 8118 8191
* 4752 6
* 8106 183
= 8194 8185
refl 8193
law 8196
subst 8195 6 5689 5707 8197
spec 4336 1 4337
subst 8096 128 4752 8199 8098
subst 8079 8193 8105 8198 8200
subst 8079 8105 8103 8192 8201
subst 8104 8077 8103 8202 8098
+ 8101 8110
+ 1043 142
+ 8205 8112
= 8206 1
+ 64 127
+ 1 8208
+ 1918 8209
+ 1642 142
+ 5 8211
+ 1043 8212
= 8213 1
+ 1918 8208
+ 1 8215
+ 1043 8211
+ 5 8217
= 8218 8
+ 1043 8040
+ 1043 1
+ 1642 8221
= 8220 8222
+ 1876 8
+ 1876 1
+ 5 8225
= 8224 8226
all 8227
spec 34 1918 1166
spec 8228 64 8229
spec 8223 127 8230
refl 8216
law 8232
subst 8219 8215 8102 8231 8233
+ 1043 8
+ 5 8221
= 8235 8236
spec 8228 1 8229
spec 8237 8208 8238
subst 8214 8216 8103 8234 8239
+ 127 8110
+ 1918 8241
+ 142 8112
+ 1043 8243
= 8244 8221
= 8243 1
+ 127 64
+ 1 8247
+ 142 1642
+ 5 8249
= 8250 8
spec 4336 64 4337
refl 8248
law 8253
subst 8251 8247 8208 8252 8254
+ 142 8
+ 5 143
= 8256 8257
+ 313 8
+ 5 1176
= 8259 8260
all 8261
spec 34 127 1166
spec 8262 1 8263
spec 8258 64 8264
subst 8246 8248 8209 8255 8265
refl 8242
law 8267
subst 8245 8241 8209 8266 8268
+ 8205 1
+ 1043 143
= 8270 8271
+ 1876 5
+ 8273 1
= 8274 8224
all 8275
spec 23 1918 1166
spec 8276 127 8277
spec 8272 8110 8278
subst 8207 8242 8210 8269 8279
subst 8207 8210 8103 8240 8280
+ 8101 8028
+ 8205 8047
= 8283 8270
= 8047 1
= 8047 59
subst 8286 6 5689 5707 8052
subst 8285 8119 8110 8180 8287
refl 8282
law 8289
subst 8284 8028 8110 8288 8290
= 8075 8061
= 8074 1
= 8074 795
subst 8294 6 5689 5707 8092
subst 8293 8120 8101 8159 8295
refl 8058
law 8297
subst 8292 7995 8101 8296 8298
subst 8076 8282 8204 8291 8299
subst 8076 8204 8103 8281 8300
subst 8076 8103 8077 8203 8301
subst 8076 8077 8059 8100 8302
mp 8060 8073 8303
mp 8029 8057 8304
mp 7212 1166 8305
intro 8306
gen 8307
mp 131 1166 8308
intro 8309
dne 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
mp 242 8027 8316
intro 8317
+ 5 208
= 8319 0
= 208 0
imp 8320 8321
imp 232 8322
all 8323
= 5743 0
imp 8325 3800
ind 232
mp 8326 8327 3816
= 9 0
nz 8
law 8330
s 18
= 8332 1
+ 17 6
= 1 8334
addS 5 1
law 8336
refl 8319
law 8338
subst 8335 8319 9 8337 8339
subst 8333 8319 0 1166 8340
mp 8329 8331 8341
intro 8342
dne 8343
intro 8344
intro 8345
gen 8346
mp 8324 8328 8347
gen 8348
mp 234 8318 8349
intro 8350
= 184 17
imp 8352 89
all 8353
imp 8354 89
spec 196 5 1166
spec 5726 1 5727
spec 2590 5 8357
imp 911 2588
imp 136 8359
spec 225 5 1166
spec 8360 1 8361
mp 123 8362 1166
mp 202 8363 1166
mp 201 8358 8364
mp 219 8365 1166
mp 8355 8356 8366
intro 8367
dne 8368
intro 8369
intro 8370
gen 8371
gen 8372
mp 230 8351 8373
intro 8374
mp 207 5954 1166
= 312 127
imp 8377 89
all 8378
imp 8379 89
spec 8378 1 1166
+ 311 5
= 8382 1
= 1 148
refl 150
law 8385
subst 8384 150 17 1166 8386
subst 645 17 150 8387 3860
= 8382 143
+ 51 4752
+ 127 208
+ 142 6
= 1 8392
= 8392 1
+ 127 246
+ 142 5689
= 8396 1
+ 51 128
+ 51 5100
= 8399 246
refl 8398
law 8401
subst 8400 128 4752 8199 8402
+ 142 246
+ 51 143
= 8404 8405
spec 8262 51 8263
spec 8406 1 8407
subst 8397 8398 8390 8403 8408
= 8392 143
refl 8391
law 8411
subst 8410 208 246 5755 8412
subst 8394 8395 8390 8409 8413
subst 8393 8391 8390 8414 8412
+ 51 127
+ 8416 1
+ 51 142
+ 8418 5
= 8419 1
+ 8418 1
= 8421 8405
+ 5689 1
+ 51 8
= 8423 8424
all 8425
spec 23 51 1166
spec 8426 127 8427
spec 8422 1 8428
subst 8420 8398 8390 8403 8429
= 8382 13
= 311 1
spec 4336 51 4337
= 1 5668
= 5668 1
s 2997
s 8031
= 8437 208
refl 8436
law 8439
subst 8438 2997 127 2999 8440
addS 127 0
law 8442
subst 8435 8436 334 8441 8443
refl 5655
law 8445
subst 8434 5655 334 8444 8446
subst 8432 5655 8416 8433 8447
refl 471
law 8449
subst 8431 334 8416 8448 8450
subst 8383 8417 8390 8430 8451
subst 8383 8390 8391 8415 8452
subst 8389 208 5 5858 8453
subst 8383 150 17 8388 8454
mp 2581 8381 8455
intro 8456
mp 8380 1166 8457
intro 8458
gen 8459
mp 211 8376 8460
intro 8461
dne 8462
mp 2584 1166 8463
intro 8464
= 127 128
= 1 2997
add0 17
law 8468
refl 5695
law 8470
subst 8467 5695 17 8469 8471
subst 8466 0 1 3824 8472
subst 3258 25 5 1166 8473
mp 37 1166 8474
intro 8475
dne 8476
mp 2584 1166 8477
intro 8478
mp 207 8465 8479
intro 8480
dne 8481
mp 2584 1166 8482
intro 8483
gen 8484
mp 122 1166 8485
intro 8486
dne 8487
intro 8488
intro 8489
gen 8490
gen 8491
mp 226 8375 8492
intro 8493
imp 201 89
= 8 183
imp 8496 89
all 8497
imp 8498 89
imp 8495 8499
all 8500
imp 221 8501
all 8502
imp 112 89
imp 8504 611
all 8505
ind 221
mp 112 1166 3753
intro 8508
dne 8509
intro 8510
gen 8511
mp 8506 8507 8512
= 8 311
imp 8514 89
all 8515
imp 8516 89
spec 190 1 1166
spec 189 17 8518
spec 7990 1 1166
imp 1434 3508
spec 190 17 1166
spec 8521 1 8522
mp 136 8523 1166
subst 1184 208 5 5858 8524
mp 2584 1166 8525
intro 8526
mp 5467 8520 8527
mp 5471 8519 8528
subst 8517 208 5 5858 8529
mp 2488 1166 8530
intro 8531
gen 8532
mp 211 8376 8533
intro 8534
dne 8535
mp 8499 1166 8536
intro 8537
= 8 334
imp 8539 89
all 8540
imp 8541 89
spec 112 6 1166
subst 8542 0 1 3824 8543
mp 8499 1166 8544
intro 8545
mp 207 8538 8546
intro 8547
dne 8548
intro 8549
gen 8550
intro 8551
gen 8552
mp 8503 8513 8553
mp 222 8494 8554
intro 8555
imp 8321 89
= 6 208
imp 8558 89
all 8559
imp 8560 89
imp 8557 8561
imp 213 8562
all 8563
imp 3800 89
= 0 208
imp 8566 89
all 8567
imp 8568 89
imp 8565 8569
ind 213
mp 3800 1166 2616
intro 8572
dne 8573
intro 8574
mp 8570 8571 8575
= 208 208
spec 8559 1 1166
refl 208
law 8579
mp 8577 8578 8580
intro 8581
intro 8582
intro 8583
gen 8584
mp 8564 8576 8585
mp 214 8556 8586
intro 8587
mp 201 8358 1166
spec 125 1 1166
spec 124 5 8590
subst 670 5 1 1166 2154
mp 294 8591 8592
mp 219 8589 8593
mp 8355 8356 8594
intro 8595
intro 8596
gen 8597
gen 8598
mp 205 8588 8599
intro 8600
nz 1
law 8602
= 8319 4252
+ 1 6
= 8605 5743
= 6 0
imp 8606 8607
+ 1 183
= 8609 13
= 183 5
imp 8610 8611
all 8612
spec 46 208 1166
spec 8613 0 8614
spec 8608 5 8615
= 8334 1
+ 183 5
= 8618 1
= 1 5695
refl 4252
law 8621
subst 8620 4252 5 4254 8622
subst 8619 5 4252 8623 1166
+ 51 13
= 1 8618
+ 8107 5
= 8627 1
+ 51 18
= 8629 246
refl 8424
law 8631
subst 8630 8 13 5194 8632
+ 8107 1
+ 51 25
= 8634 8635
spec 8426 5 8427
spec 8636 1 8637
subst 8628 8424 8625 8633 8638
= 8618 13
refl 7
law 8641
subst 8640 6 5689 5707 8642
subst 8619 8423 8625 8639 8643
subst 8626 7 8625 8644 8642
+ 5 246
+ 17 5689
= 8647 1
+ 17 246
= 8649 8635
+ 127 8
+ 5 128
= 8651 8652
all 8653
spec 34 5 1166
spec 8654 51 8655
spec 8650 1 8656
subst 8648 8424 8625 8633 8657
= 8334 25
subst 8659 208 246 5755 8339
subst 8617 8646 8625 8658 8660
subst 8617 8625 7 8645 8661
subst 8617 7 4252 8624 8662
mp 8604 8616 8663
mp 8321 8603 8664
mp 89 1166 8665
intro 8666
gen 8667
mp 194 1166 8668
intro 8669
dne 8670
intro 8671
gen 8672
mp 197 8601 8673
intro 8674
spec 3539 1 1166
+ 334 5
= 8677 208
= 1 150
refl 25
law 8680
subst 8679 25 5 1166 8681
subst 670 5 25 8682 2154
= 8677 1
+ 51 42
s 25
s 150
= 1 8687
= 8687 1
+ 42 51
+ 4717 51
= 8691 1
+ 1 8107
= 8646 8424
spec 34 1 1166
spec 33 51 8695
spec 8694 17 8696
+ 1 5627
+ 5 5655
= 8699 8
spec 4753 51 4754
refl 8698
law 8702
subst 8700 5627 8107 8701 8703
+ 4717 1
= 8705 8652
spec 22 17 8116
spec 8706 51 8707
subst 8692 8698 8693 8704 8708
subst 8692 8693 8685 8697 8709
s 42
= 1 8691
+ 42 0
s 8713
+ 4717 0
s 8715
= 8716 208
add0 42
law 8718
refl 8714
law 8720
subst 8717 8713 42 8719 8721
addS 42 0
law 8723
subst 8692 8714 8711 8722 8724
refl 8690
law 8726
subst 8712 8690 8711 8725 8727
= 8687 208
refl 8686
law 8730
subst 8729 25 42 4755 8731
subst 8689 8711 8690 8728 8732
subst 8689 8690 8685 8710 8733
subst 8688 8686 8685 8734 8731
+ 8416 5
= 8736 1
+ 51 150
= 8738 246
refl 8635
law 8740
subst 8739 25 42 4755 8741
= 8417 8398
spec 8426 17 8427
spec 8743 1 8744
subst 8737 8635 8685 8742 8745
= 8677 13
= 334 1
= 1 5655
= 5655 1
= 8436 208
refl 5696
law 8752
subst 8751 5695 17 8469 8753
addS 17 0
law 8755
subst 8750 5696 183 8754 8756
refl 5627
law 8758
subst 8749 5627 183 8757 8759
subst 8748 5627 8107 8701 8760
refl 184
law 8762
subst 8747 183 8107 8761 8763
subst 8684 8634 8685 8746 8764
subst 8684 8685 8686 8735 8765
subst 8678 25 5 8683 8766
mp 185 8676 8767
intro 8768
mp 3541 1166 8769
intro 8770
gen 8771
mp 122 1166 8772
intro 8773
dne 8774
intro 8775
gen 8776
gen 8777
mp 191 8675 8778
intro 8779
spec 145 1 1166
+ 128 5
= 8782 18
= 5229 128
= 5100 127
imp 8784 8785
+ 313 17
+ 8787 1
= 8788 8
= 8787 5
imp 8789 8790
all 8791
spec 40 128 1166
spec 8792 17 8793
spec 8786 5 8794
+ 5100 17
= 8796 1
+ 1 4717
+ 148 5
= 1 8799
= 8799 1
+ 5019 5
= 8802 1
+ 5 4752
spec 8654 1 8655
spec 32 127 8805
+ 17 5100
= 8807 25
refl 8652
law 8809
subst 8808 128 4752 8199 8810
+ 5019 1
+ 17 143
= 8812 8813
= 174 8651
all 8815
spec 23 5 1166
spec 8816 127 8817
spec 8814 1 8818
subst 8803 8652 8804 8811 8819
subst 8803 8804 8798 8806 8820
= 8799 13
refl 174
law 8823
subst 8822 150 4717 5044 8824
subst 8801 8705 8798 8821 8825
subst 8800 174 8798 8826 8824
+ 4752 5
+ 8106 17
= 8829 1
+ 1 150
+ 5 148
= 8832 8
refl 8831
law 8834
subst 8833 150 4717 5044 8835
+ 8106 1
= 8837 8257
spec 22 127 8116
spec 8838 5 8839
subst 8830 8831 8798 8836 8840
= 8796 42
refl 8782
law 8843
subst 8842 128 4752 8199 8844
subst 8797 8828 8798 8841 8845
subst 8797 8798 174 8827 8846
subst 8797 174 18 1166 8847
mp 8783 8795 8848
mp 129 8781 8849
intro 8850
mp 147 1166 8851
intro 8852
gen 8853
mp 177 1166 8854
intro 8855
dne 8856
intro 8857
gen 8858
gen 8859
gen 8860
mp 182 8780 8861
intro 8862
+ 2192 1
= 8864 161
imp 8865 89
all 8866
imp 8867 89
* 526 142
+ 8869 1
= 8870 2192
imp 8871 89
all 8872
imp 8873 89
+ 1918 795
+ 2192 8875
= 8876 161
spec 8872 8875 1166
+ 1043 64
+ 8869 8879
= 8880 1643
+ 526 17
= 1 8882
refl 5240
law 8884
subst 8883 5240 142 1166 8885
subst 1513 142 5240 8886 3663
* 8882 5
+ 1043 8888
+ 8869 8889
* 8882 1
= 8890 8891
= 1 5100
refl 128
law 8894
subst 8893 128 17 1166 8895
subst 645 17 128 8896 3860
= 8890 1
+ 1918 1876
+ 2209 8899
+ 64 8900
* 5240 128
* 8882 5100
= 1 8903
= 8903 1
+ 5 313
* 8906 4752
+ 17 526
* 8908 8106
= 8909 1
+ 64 1918
+ 2209 1876
+ 8911 8912
+ 1642 1043
+ 4468 1886
+ 8914 8915
= 8916 1
+ 1918 8912
+ 64 8918
+ 1043 8915
+ 1642 8920
= 8921 8040
+ 4468 1
+ 1043 8923
+ 4468 8221
= 8924 8925
spec 8228 2209 8229
spec 8926 1876 8927
refl 8919
law 8929
subst 8922 8918 8900 8928 8930
+ 8914 1
= 8932 8222
+ 1048 5
+ 8934 1
+ 1048 8
= 8935 8936
all 8937
spec 23 64 1166
spec 8938 1918 8939
spec 8933 8912 8940
subst 8917 8919 8901 8931 8941
* 5 4752
* 313 4752
+ 8943 8944
* 17 8106
* 526 8106
+ 8946 8947
= 8948 1
+ 8911 8944
+ 8914 8947
= 8951 8932
= 8947 1
+ 762 2192
+ 2041 8869
= 8955 1
+ 2209 2192
+ 4468 8869
= 8958 8923
= 1272 4354
spec 66 313 1166
spec 8960 127 8961
refl 8957
law 8963
subst 8959 2192 1876 8962 8964
+ 1 8869
= 8955 8966
spec 8960 1 8961
refl 8954
law 8969
subst 8967 762 2209 8968 8970
subst 8956 8957 8912 8965 8971
* 526 8
+ 2041 1272
= 8973 8974
spec 5526 1 5527
spec 8975 127 8976
subst 8953 8954 8912 8972 8977
refl 8950
law 8979
subst 8952 8944 8912 8978 8980
+ 1 8947
= 8948 8982
= 8946 1
+ 59 1918
+ 69 1043
+ 1 1043
= 8986 8987
= 70 1762
spec 66 5 1166
spec 8989 1 8990
refl 8985
law 8992
subst 8988 59 64 8991 8993
* 127 8
+ 163 651
= 8995 8996
all 8997
spec 74 5 1166
spec 8998 1 8999
spec 72 127 9000
subst 8984 8985 8911 8994 9001
refl 8945
law 9003
subst 8983 8943 8911 9002 9004
subst 8949 8950 8913 8981 9005
* 8908 1
+ 70 1272
= 9007 9008
* 150 1
+ 651 59
= 9010 9011
all 9012
spec 80 5 1166
spec 9013 313 9014
spec 9009 4752 9015
subst 8910 8945 8913 9006 9016
subst 8910 8913 8901 8942 9017
* 8906 128
* 8908 5100
= 9020 9007
refl 9019
law 9022
subst 9021 128 4752 8199 9023
* 1 5100
= 8903 9025
spec 4824 5 4825
refl 8902
law 9028
subst 9026 5240 8906 9027 9029
subst 8905 9019 8907 9024 9030
subst 8905 8907 8901 9018 9031
subst 8904 8902 8901 9032 9029
+ 2209 1918
+ 64 9034
+ 1876 9035
+ 4468 1043
+ 1642 9037
+ 1886 9038
= 9039 1
+ 1876 9034
+ 64 9041
+ 1886 9037
+ 1642 9043
= 9044 8040
= 9043 1
+ 1876 1918
+ 2209 9047
+ 1886 1043
+ 4468 9049
= 9050 8923
+ 1886 1
+ 1 1886
= 9052 9053
spec 15 1876 1166
spec 9054 1918 9055
refl 9048
law 9057
subst 9051 9047 8899 9056 9058
+ 1886 8923
+ 4468 9052
= 9060 9061
+ 1990 8
+ 1990 1
+ 5 9064
= 9063 9065
all 9066
spec 34 1876 1166
spec 9067 2209 9068
spec 9062 1918 9069
subst 9046 9048 8900 9059 9070
refl 9042
law 9072
subst 9045 9041 8900 9071 9073
+ 1886 8040
+ 1642 9052
= 9075 9076
spec 9067 64 9068
spec 9077 9034 9078
subst 9040 9042 8901 9074 9079
* 5240 1
+ 1918 9081
+ 1876 9082
+ 1886 8889
= 9084 9052
= 8889 1
+ 64 2209
+ 1918 9087
+ 1642 4468
+ 1043 9089
= 9090 1
+ 1918 2209
+ 64 9092
+ 1043 4468
+ 1642 9094
= 9095 8040
= 8221 8987
spec 15 1918 1166
spec 9097 2209 9098
refl 9093
law 9100
subst 9096 9092 9034 9099 9101
spec 8223 2209 8230
subst 9091 9093 9035 9102 9103
= 8889 8221
= 8888 1
* 8906 1
* 8908 5
= 9108 1
+ 59 762
+ 69 2041
= 9111 1
+ 64 762
+ 1642 2041
= 9114 8040
refl 9113
law 9116
subst 9115 762 2209 8968 9117
= 9111 5495
refl 9110
law 9120
subst 9119 59 64 8991 9121
subst 9112 9113 9087 9118 9122
spec 9009 1 9015
subst 9109 9110 9087 9123 9124
= 8888 64
refl 9081
law 9127
subst 9126 5240 8906 9027 9128
subst 9106 9107 9087 9125 9129
refl 9082
law 9131
subst 9105 9081 9087 9130 9132
subst 9086 9088 9035 9104 9133
refl 9083
law 9135
subst 9085 9082 9035 9134 9136
+ 1 8889
= 8890 9138
+ 2192 9082
refl 9140
law 9141
subst 9139 2192 1876 8962 9142
subst 8898 9083 9036 9137 9143
subst 8898 9036 8901 9080 9144
subst 8898 8901 8902 9033 9145
subst 8892 128 17 8897 9146
subst 8881 5240 142 8887 9147
mp 8877 8878 9148
intro 9149
mp 8874 1166 9150
intro 9151
gen 9152
mp 131 1166 9153
intro 9154
dne 9155
mp 8868 1166 9156
intro 9157
gen 9158
mp 146 1166 9159
intro 9160
dne 9161
intro 9162
intro 9163
gen 9164
gen 9165
gen 9166
gen 9167
mp 173 8863 9168
intro 9169
+ 313 127
+ 9171 1
= 9172 148
imp 9173 89
all 9174
imp 9175 89
+ 526 142
+ 9177 1
= 9178 9171
imp 9179 89
all 9180
imp 9181 89
+ 9171 8
= 9183 148
spec 9180 8 1166
+ 9177 18
= 9186 4752
+ 8882 1
= 9186 9188
= 9186 1
+ 127 313
+ 5 9191
+ 1 9192
+ 5240 128
+ 8882 5100
= 1 9195
= 9195 1
+ 8906 4752
+ 8908 8106
= 9199 1
+ 1 9191
+ 5 9201
spec 32 9191 8805
+ 313 4752
+ 5 9204
+ 526 8106
+ 17 9206
= 9207 25
= 9206 1
+ 1 9171
+ 5 9177
= 9211 8
spec 4824 127 4825
refl 9210
law 9214
subst 9212 9171 9191 9213 9215
+ 563 8
+ 5 4953
= 9217 9218
all 9219
spec 34 313 1166
spec 9220 1 9221
spec 4708 127 9222
subst 9209 9210 9201 9216 9223
refl 9205
law 9225
subst 9208 9204 9201 9224 9226
+ 8908 1
+ 17 1277
= 9228 9229
spec 8816 313 8817
spec 9230 4752 9231
subst 9200 9205 9202 9227 9232
subst 9200 9202 9193 9203 9233
+ 8906 128
+ 8908 5100
= 9236 9228
refl 9235
law 9238
subst 9237 128 4752 8199 9239
+ 1 5100
= 9195 9241
refl 9194
law 9243
subst 9242 5240 8906 9027 9244
subst 9197 9235 9198 9240 9245
subst 9197 9198 9193 9234 9246
subst 9196 9194 9193 9247 9244
+ 9191 13
+ 142 526
+ 9250 5172
= 9251 1
+ 1 8906
+ 127 9253
+ 5 8908
+ 142 9255
= 9256 1
+ 127 8906
+ 1 9258
+ 142 8908
+ 5 9260
= 9261 8
+ 142 25
= 9263 8813
spec 8262 5 8263
spec 9264 313 9265
refl 9259
law 9267
subst 9262 9258 9192 9266 9268
spec 8258 8906 8264
subst 9257 9259 9193 9269 9270
+ 313 13
+ 127 9272
+ 526 5172
+ 142 9274
= 9275 143
= 9274 1
+ 1 5240
+ 5 8882
= 9279 8
refl 9278
law 9281
subst 9280 5240 8906 9027 9282
spec 4708 5 9222
subst 9277 9278 9253 9283 9284
refl 9273
law 9286
subst 9276 9272 9253 9285 9287
+ 9250 1
+ 142 1277
= 9289 9290
= 5241 8259
all 9292
spec 23 127 1166
spec 9293 313 9294
spec 9291 13 9295
subst 9252 9273 9254 9288 9296
subst 9252 9254 9193 9271 9297
+ 9191 8
+ 9250 18
= 9300 9289
refl 9299
law 9302
subst 9301 8 13 5194 9303
+ 1 18
= 9186 9305
refl 9183
law 9307
subst 9306 9171 9191 9213 9308
subst 9190 9299 9249 9304 9309
subst 9190 9249 9193 9298 9310
subst 9190 9193 9194 9248 9311
subst 9189 128 17 8897 9312
subst 9187 5240 142 8887 9313
mp 9184 9185 9314
intro 9315
mp 9182 1166 9316
intro 9317
gen 9318
mp 131 1166 9319
intro 9320
dne 9321
mp 9176 1166 9322
intro 9323
gen 9324
mp 146 1166 9325
intro 9326
dne 9327
intro 9328
intro 9329
gen 9330
gen 9331
gen 9332
gen 9333
mp 160 9170 9334
intro 9335
= 8256 17
spec 3526 8 1166
+ 313 18
= 9339 1
= 9339 13
= 1 8787
refl 5100
law 9343
subst 9342 5100 127 1166 9344
refl 127
law 9346
subst 1289 127 5100 9345 9347
+ 1 8106
+ 8787 5
= 1 9350
= 9350 1
+ 17 313
+ 9353 5
= 9354 1
+ 5 3649
spec 32 142 8805
+ 17 5240
= 9358 25
spec 4460 1 4461
refl 8257
law 9361
subst 9359 143 3649 9360 9362
+ 9353 1
+ 17 1176
= 9364 9365
spec 8816 142 8817
spec 9366 1 9367
subst 9355 8257 9356 9363 9368
subst 9355 9356 9349 9357 9369
= 9350 13
spec 4460 5 4461
refl 5229
law 9373
subst 9371 5100 8106 9372 9374
subst 9352 8837 9349 9370 9375
subst 9351 5229 9349 9376 9374
+ 142 13
+ 313 5172
= 9379 1
+ 5 8787
= 9381 8
refl 9241
law 9383
subst 9382 5100 8106 9372 9384
spec 4709 1 4710
spec 8261 5 9386
subst 9380 9241 9349 9385 9387
= 9339 1176
refl 8256
law 9390
subst 9389 8 13 5194 9391
subst 9340 9378 9349 9388 9392
subst 9340 9349 5229 9377 9393
subst 9341 5100 127 9348 9394
subst 9340 128 17 8897 9395
mp 9337 9338 9396
intro 9397
mp 3528 1166 9398
intro 9399
gen 9400
mp 131 1166 9401
intro 9402
dne 9403
mp 5641 1166 9404
intro 9405
gen 9406
mp 131 1166 9407
intro 9408
dne 9409
intro 9410
intro 9411
gen 9412
gen 9413
gen 9414
mp 141 9336 9415
intro 9416
= 4252 1
spec 121 0 1166
= 5695 1
subst 9420 5 1 1166 4254
mp 9418 9419 9421
intro 9422
intro 9423
gen 9424
gen 9425
mp 126 9417 9426
intro 9427
= 5667 208
spec 115 51 1166
= 1 6
subst 9431 208 246 5755 8580
subst 5742 246 208 9432 5738
mp 9429 9430 9433
intro 9434
gen 9435
mp 118 9428 9436
intro 9437
spec 110 1 1166
mp 3 9439 3207
intro 9440
gen 9441
mp 113 9438 9442
intro 9443
= 5743 1
spec 105 0 1166
mp 9445 9446 5747
intro 9447
gen 9448
mp 108 9444 9449
intro 9450
* 1 0
= 9452 0
spec 100 0 1166
mul0 1
law 9455
mp 9453 9454 9456
intro 9457
gen 9458
mp 103 9451 9459
intro 9460
spec 95 1 1166
spec 56 1 1166
mp 56 9462 9463
intro 9464
gen 9465
mp 98 9461 9466
intro 9467
spec 90 51 1166
mp 53 9469 8170
intro 9470
gen 9471
mp 93 9468 9472
intro 9473
* 69 208
* 17 236
= 9475 9476
imp 84 9477
all 9478
* 59 0
* 5 9452
= 9480 9481
ind 84
* 69 0
= 9484 1
= 2986 70
= 1 3802
refl 9452
law 9488
subst 9487 9452 0 9456 9489
refl 3802
law 9491
subst 9486 0 9452 9490 9492
= 1 2986
mul0 5
law 9495
subst 9494 3802 0 9496 9492
subst 2607 3802 9481 9493 9497
mul0 59
law 9499
subst 9485 0 9481 9498 9500
mp 9482 9483 9501
* 862 6
= 9503 1
+ 82 69
* 862 5
+ 9506 862
= 9507 1
+ 83 69
* 127 69
+ 9510 862
= 9511 1
+ 59 5
* 17 9513
+ 69 17
* 127 9515
= 9516 651
= 1 8080
mulS 5 1
law 9519
refl 236
law 9521
subst 9518 236 9513 9520 9522
refl 9514
law 9524
subst 9517 9513 236 9523 9525
= 1 9516
* 127 630
+ 9510 651
= 9528 9529
* 142 8
+ 793 795
= 9531 9532
all 9533
spec 74 17 1166
spec 9534 59 9535
spec 9530 5 9536
subst 9527 9514 9509 9537 9525
subst 9512 9514 9476 9526 9538
+ 1 862
= 9507 9540
refl 9505
law 9542
subst 9541 82 83 1166 9543
subst 9508 9509 9476 9539 9544
mulS 69 1
law 9546
subst 9504 9505 9476 9545 9547
intro 9548
gen 9549
mp 9479 9502 9550
gen 9551
gen 9552
mp 87 9474 9553
intro 9554
* 5204 5
= 9556 1
* 1 18
* 5 5204
= 9559 1
+ 1762 64
+ 1918 1642
= 9562 1
+ 70 64
+ 163 1642
= 9565 2946
spec 66 1 1166
spec 65 5 9567
refl 9564
law 9569
subst 9566 64 59 9568 9570
= 9562 8168
spec 65 17 9567
refl 9561
law 9574
subst 9572 1762 70 9573 9575
subst 9563 9564 77 9571 9576
* 5 128
+ 1918 59
= 9578 9579
spec 73 17 8177
spec 9580 5 9581
subst 9560 9561 77 9577 9582
* 5204 1
* 1 5204
= 9584 9585
spec 66 18 1166
spec 9586 1 9587
subst 9557 9558 77 9583 9588
gen 9589
gen 9590
gen 9591
mp 81 9555 9592
intro 9593
* 17 8319
+ 69 235
= 9595 9596
imp 72 9597
all 9598
* 5 5743
+ 59 3802
= 9600 9601
ind 72
* 17 4252
= 9604 1
= 69 1
+ 59 0
+ 69 0
= 9608 630
refl 9607
law 9610
subst 9609 0 3802 9497 9611
= 1 9608
add0 59
law 9614
subst 9613 9607 59 9615 9611
subst 9606 9607 9601 9612 9616
= 9604 70
refl 9600
law 9619
subst 9618 5743 1 5747 9620
subst 9605 59 9601 9617 9621
mp 9602 9603 9622
* 127 8334
= 9624 1
* 17 9
* 127 8332
= 9627 1
+ 68 17
* 127 18
+ 9630 127
= 9631 1
+ 71 17
+ 862 163
+ 9634 127
= 9635 1
+ 70 17
+ 69 9637
+ 163 127
+ 862 9639
= 9640 863
mulS 17 1
law 9642
subst 7996 235 9637 9643 7998
refl 9638
law 9645
subst 9641 9637 235 9644 9646
+ 9634 1
+ 862 2946
= 9648 9649
+ 3265 1
+ 894 8
= 9651 9652
all 9653
spec 23 69 1166
spec 9654 70 9655
spec 9650 17 9656
subst 9636 9638 9596 9647 9657
= 9631 4752
refl 9629
law 9660
subst 9659 68 71 1166 9661
subst 9632 9633 9596 9658 9662
mulS 17 8
law 9664
subst 9628 9629 9596 9663 9665
= 9624 651
refl 9595
law 9668
subst 9667 8319 9 8337 9669
subst 9625 9626 9596 9666 9670
intro 9671
gen 9672
mp 9599 9623 9673
gen 9674
gen 9675
mp 75 9594 9676
intro 9677
= 236 6567
imp 65 9679
all 9680
= 9452 48
ind 65
= 3802 1
subst 7826 48 0 7825 7828
subst 9684 0 48 9685 9456
mp 9682 9683 9686
= 8080 1
= 9515 1
+ 64 5
* 6 17
= 1 9691
spec 62 1 1166
spec 61 5 9693
refl 6567
law 9695
subst 9692 6567 9690 9694 9696
= 9515 42
refl 9513
law 9699
subst 9698 59 64 1166 9700
subst 9689 9690 6567 9697 9701
subst 9688 9513 6567 9702 9520
intro 9703
gen 9704
mp 9681 9687 9705
gen 9706
mp 67 9678 9707
intro 9708
* 6 208
+ 236 208
= 9710 9711
imp 61 9712
all 9713
+ 9452 0
= 6720 9715
ind 61
= 6724 1
+ 3802 0
= 1 9719
add0 9452
law 9721
refl 9715
law 9723
subst 9720 9715 9452 9722 9724
subst 2607 9452 9715 9725 9490
subst 9718 0 9715 9726 6728
mp 9716 9717 9727
* 183 6
= 9729 1
+ 448 183
= 9731 1
+ 60 6
+ 69 5
+ 9734 183
= 9735 1
+ 60 5
s 9737
+ 9734 17
s 9739
= 9740 1
+ 9513 1
s 9742
+ 9515 5
s 9744
= 9745 1
+ 9513 208
+ 9515 6
= 9748 8605
refl 9747
law 9750
subst 9749 9513 236 9523 9751
= 1 9748
addS 9513 1
law 9754
subst 9753 9747 9743 9755 9751
subst 9746 9747 9711 9752 9756
= 9740 208
+ 9734 1
+ 630 5
= 9759 9760
+ 3198 1
+ 863 5
= 9762 9763
all 9764
spec 29 59 1166
spec 9765 1 9766
spec 9761 5 9767
refl 9738
law 9769
subst 9758 9737 9742 9768 9770
subst 9741 9743 9711 9757 9771
addS 60 5
law 9773
subst 9736 9738 9711 9772 9774
= 9731 8609
subst 9776 58 60 1166 6854
subst 9732 9733 9711 9775 9777
mulS 6 1
law 9779
subst 9730 6852 9711 9778 9780
intro 9781
gen 9782
mp 9714 9728 9783
gen 9784
mp 63 9709 9785
intro 9786
* 51 208
= 9788 208
imp 56 9789
all 9790
* 51 0
= 9792 0
ind 56
mul0 51
law 9795
mp 9793 9794 9796
* 51 6
= 9798 1
+ 55 51
+ 429 51
= 9801 1
+ 55 0
s 9803
+ 429 0
s 9805
= 9806 1
s 55
= 430 208
refl 9808
law 9810
subst 9809 55 1 1166 9811
= 9806 208
add0 55
law 9814
refl 9804
law 9816
subst 9813 9803 55 9815 9817
subst 9807 9808 208 9812 9818
addS 55 0
law 9820
subst 9802 9804 208 9819 9821
mulS 51 1
law 9823
subst 9799 9800 208 9822 9824
intro 9825
gen 9826
mp 9791 9797 9827
mp 57 9787 9828
intro 9829
= 7923 1
+ 9452 1
+ 3802 5
= 9833 1
= 9833 13
refl 9832
law 9836
subst 9835 9452 0 9456 9837
subst 9834 2 1 3207 9838
mulS 1 0
law 9840
subst 9831 9832 1 9839 9841
gen 9842
mp 54 9830 9843
intro 9844
* 0 208
= 9846 0
imp 49 9847
all 9848
* 0 0
= 9850 0
ind 49
mul0 0
law 9853
mp 9851 9852 9854
* 0 6
= 9856 1
+ 48 0
+ 3210 0
= 9859 1
add0 48
law 9861
subst 9860 48 0 1166 9862
mulS 0 1
law 9864
subst 9857 9858 0 9863 9865
intro 9866
gen 9867
mp 9849 9855 9868
mp 50 9845 9869
intro 9870
= 128 25
imp 9872 7212
= 143 8
imp 9874 3284
all 9875
spec 40 17 1166
spec 9876 5 9877
spec 9873 1 9878
= 150 1
= 4717 1
spec 14 5 5737
subst 9881 13 8 9882 1166
subst 9880 42 8 9883 4755
mp 36 9879 9884
intro 9885
gen 9886
gen 9887
gen 9888
mp 47 9871 9889
intro 9890
+ 17 208
= 9892 8319
imp 9893 37
imp 38 9894
all 9895
= 4252 5743
imp 9897 119
ind 38
subst 9420 5743 1 5747 1166
subst 910 4252 1 9900 8623
intro 9901
mp 9898 9899 9902
= 8686 9
inj 25 8
law 9905
+ 127 6
= 9907 1
subst 9908 8319 9 8337 1166
= 1 9907
addS 17 1
law 9911
refl 9892
law 9913
subst 9910 9892 8686 9912 9914
subst 8689 9892 9 9909 9915
mp 9904 9906 9916
mp 36 1166 9917
intro 9918
intro 9919
gen 9920
mp 9896 9903 9921
gen 9922
gen 9923
mp 41 9891 9924
intro 9925
+ 127 18
= 9927 1
+ 5204 5
= 9929 1
+ 5172 1
+ 5295 1
+ 17 128
= 9932 9933
spec 8816 17 8817
spec 9934 1 9935
= 9929 13
spec 4753 5 4754
refl 19
law 9939
subst 9937 18 5172 9938 9940
subst 9930 9931 31 9936 9941
= 1 9929
+ 5204 1
+ 127 25
= 9944 9945
= 5229 8256
all 9947
spec 23 17 1166
spec 9948 5 9949
spec 9946 1 9950
subst 9943 19 20 9951 9940
subst 9928 19 31 9942 9952
gen 9953
gen 9954
gen 9955
mp 35 9926 9956
intro 9957
+ 17 13
+ 150 17
= 1 9960
spec 9948 1 9949
spec 8815 5 9962
refl 26
law 9964
subst 9961 26 9959 9963 9965
= 9927 128
refl 20
law 9968
subst 9967 8 13 5194 9969
subst 9928 9959 26 9966 9970
subst 9930 20 26 9971 9951
gen 9972
gen 9973
gen 9974
mp 30 9958 9975
intro 9976
+ 18 208
+ 17 8319
= 9978 9979
imp 21 9980
all 9981
+ 8 0
+ 5 5743
= 9983 9984
ind 21
+ 18 0
= 9987 1
= 18 25
= 1 4252
refl 5743
law 9991
subst 9990 5743 1 5747 9992
refl 8
law 9994
subst 9989 1 5743 9993 9995
add0 8
law 9997
subst 9988 8 9984 9996 9998
mp 9985 9986 9999
+ 5204 6
= 10001 1
s 19
s 9929
= 10004 1
s 20
s 9927
= 10007 1
+ 17 9
+ 127 8332
= 10010 128
refl 10009
law 10012
subst 10011 9 8319 8340 10013
= 1 10010
addS 17 8
law 10016
subst 10015 10009 10006 10017 10013
subst 10008 10009 9979 10014 10018
= 10004 208
refl 10003
law 10021
subst 10020 19 20 1166 10022
subst 10005 10006 9979 10019 10023
addS 18 1
law 10025
subst 10002 10003 9979 10024 10026
intro 10027
gen 10028
mp 9982 10000 10029
gen 10030
gen 10031
mp 24 9977 10032
intro 10033
+ 208 5
= 8319 10035
imp 14 10036
all 10037
= 5743 2
ind 14
= 1 5230
refl 2
law 10042
subst 10041 2 1 3207 10043
subst 9418 1 2 10044 5747
mp 10039 10040 10045
s 13
+ 6 17
= 1 10048
spec 11 1 1166
spec 10 5 10050
refl 10035
law 10052
subst 10049 10035 10047 10051 10053
= 8332 208
refl 9
law 10056
subst 10055 8 13 1166 10057
subst 8333 10047 10035 10054 10058
subst 8617 9 10035 10059 8337
intro 10060
gen 10061
mp 10038 10046 10062
gen 10063
mp 16 10034 10064
intro 10065
+ 6 208
s 8319
= 10067 10068
imp 10 10069
all 10070
+ 208 0
= 10072 5744
ind 10
+ 6 0
= 10075 1
subst 8558 1 5743 9993 8580
add0 208
law 10078
subst 10076 208 5744 10077 10079
mp 10073 10074 10080
+ 183 6
= 10082 1
s 7
s 8618
= 10085 1
s 9
s 8332
= 10088 208
refl 10087
law 10090
subst 10089 9 8319 8340 10091
= 10085 208
refl 10084
law 10094
subst 10093 7 9 1166 10095
subst 10086 10087 10068 10092 10096
addS 6 1
law 10098
subst 10083 10084 10068 10097 10099
intro 10100
gen 10101
mp 10071 10081 10102
gen 10103
mp 12 10066 10104
intro 10105
+ 0 208
= 10107 208
imp 3 10108
all 10109
+ 0 0
= 10111 0
ind 3
add0 0
law 10114
mp 10112 10113 10115
+ 0 6
= 10117 1
s 2
s 5230
= 10120 208
refl 10119
law 10122
subst 10121 2 1 1166 10123
addS 0 1
law 10125
subst 10118 10119 208 10124 10126
intro 10127
gen 10128
mp 10110 10116 10129
mp 4 10106 10130"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 12
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 12 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))))))) :=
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
