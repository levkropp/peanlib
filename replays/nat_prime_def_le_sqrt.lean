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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
* 5 5
+ 26 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
s 28
+ 33 3
s 5
* 35 35
= 34 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 32 41
imp 42 7
+ 12 3
= 44 5
imp 45 7
all 46
imp 47 7
imp 43 48
all 49
imp 16 7
imp 50 51
imp 10 52
all 53
imp 54 7
imp 10 55
imp 56 7
imp 25 57
imp 57 25
imp 59 7
imp 58 60
imp 61 7
all 62"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 438 304
imp 304 438
hyp
mp 291 441 441
intro 442
intro 443
mp 303 441 444
intro 445
dne 446
mp 291 441 447
imp 425 83
all 449
spec 278 5 441
= 287 106
imp 452 83
all 453
imp 454 83
= 59 121
imp 456 83
all 457
imp 458 83
= 1 106
imp 297 460
imp 459 461
all 462
imp 463 83
imp 455 464
imp 465 83
= 154 106
imp 467 83
all 468
imp 469 83
= 70 106
imp 471 83
all 472
imp 473 83
* 106 1
= 475 5
imp 476 83
all 477
imp 478 83
= 418 5
imp 480 83
all 481
imp 482 83
imp 483 305
imp 455 484
imp 479 485
spec 318 5 441
spec 486 17 487
mp 474 488 441
mp 314 489 441
= 7 106
imp 491 83
all 492
imp 493 83
= 418 153
imp 495 83
all 496
imp 497 83
imp 171 483
imp 498 499
= 321 17
imp 501 83
all 502
imp 503 83
= 321 5
imp 505 83
all 506
imp 507 83
imp 102 508
imp 504 509
all 510
spec 119 6 441
spec 511 178 512
spec 500 17 513
= 418 6
imp 515 83
all 516
imp 517 83
imp 115 518
spec 160 5 441
spec 519 1 520
= 236 121
imp 522 83
all 523
imp 524 83
= 321 230
imp 526 83
all 527
imp 528 83
imp 529 83
imp 525 530
imp 531 83
imp 532 115
spec 533 1 441
mp 425 534 441
mp 102 521 535
mp 158 514 536
= 7 121
imp 538 83
all 539
imp 540 83
imp 532 541
spec 354 17 441
mp 455 441 441
intro 544
intro 545
mp 465 441 546
intro 547
dne 548
mp 455 543 549
spec 542 1 550
mp 425 551 441
mp 494 537 552
mp 470 490 553
mp 466 554 441
mp 83 441 555
intro 556
gen 557
mp 450 451 558
intro 559
dne 560
intro 561
intro 562
intro 563
gen 564
mp 435 448 565
intro 566
intro 567
mp 440 441 568
spec 406 1 441
mp 291 570 441
mp 305 571 441
= 59 106
imp 573 83
all 574
imp 575 83
imp 532 102
all 577
v n5
= 236 579
imp 580 83
all 581
imp 582 83
s 579
+ 584 1
= 585 230
imp 586 83
all 587
imp 588 83
imp 589 83
imp 583 590
imp 591 83
imp 592 102
all 593
imp 459 83
imp 594 595
imp 291 596
spec 597 1 441
= 51 1
imp 599 83
imp 600 291
imp 384 601
spec 195 51 441
spec 602 1 603
= 0 1
imp 605 83
imp 606 384
imp 91 607
spec 195 0 441
spec 608 1 609
spec 91 1 441
mp 91 610 611
= 17 0
imp 613 83
spec 379 1 441
spec 378 17 615
= 64 17
spec 574 5 441
* 5 17
= 619 1
= 1 69
* 1 17
= 70 622
spec 66 5 441
spec 623 1 624
refl 59
law 626
subst 621 59 64 625 627
subst 620 59 17 441 628
mp 617 618 629
intro 630
mp 576 616 631
= 0 17
= 207 106
imp 634 83
all 635
imp 636 83
imp 384 606
spec 174 0 441
spec 638 17 639
= 207 286
imp 641 83
all 642
imp 643 83
imp 291 384
imp 644 645
imp 102 384
imp 329 647
all 648
spec 119 51 441
spec 649 286 650
spec 646 17 651
spec 96 51 441
mp 644 652 653
mp 455 654 441
mp 637 640 655
refl 17
law 657
subst 460 17 0 441 658
mp 633 656 659
intro 660
mp 614 632 661
refl 0
law 663
subst 176 0 1 441 664
mp 176 662 665
intro 666
mp 606 612 667
mp 384 604 668
= 5 17
= 17 1
imp 671 83
imp 483 672
spec 174 5 441
spec 673 17 674
mp 470 675 441
= 70 17
refl 1
law 678
subst 298 1 51 441 679
spec 53 5 441
subst 677 51 1 680 681
subst 621 59 5 682 627
subst 671 59 17 441 683
mp 670 676 684
intro 685
refl 51
law 687
subst 296 51 1 441 688
mp 296 686 689
intro 690
mp 600 669 691
mp 291 598 692
= 409 121
imp 694 83
all 695
imp 696 83
* 106 106
+ 698 1
= 699 579
imp 700 83
all 701
imp 702 83
imp 592 115
imp 703 704
v n6
= 409 706
imp 707 83
all 708
imp 709 83
= 236 706
imp 711 83
all 712
imp 713 83
s 706
+ 715 1
= 716 230
imp 717 83
all 718
imp 719 83
imp 720 83
imp 714 721
imp 722 83
imp 723 102
imp 710 724
all 725
spec 429 106 441
spec 726 5 727
spec 705 1 728
* 106 17
+ 730 1
= 731 121
imp 732 83
all 733
imp 734 83
= 409 730
imp 736 83
all 737
imp 738 83
* 121 106
= 699 740
imp 741 83
all 742
imp 743 83
+ 740 1
= 745 5
imp 746 83
all 747
imp 748 83
= 699 5
imp 750 83
all 751
imp 752 83
imp 749 753
imp 744 754
* 121 121
+ 756 1
= 757 17
imp 758 83
all 759
imp 760 83
= 757 5
imp 762 83
all 763
imp 764 83
imp 102 765
imp 761 766
all 767
spec 119 227 441
spec 768 69 769
spec 755 106 770
= 25 17
imp 772 83
all 773
imp 774 83
= 25 106
imp 776 83
all 777
imp 778 83
= 107 121
imp 780 83
all 781
imp 782 83
* 121 5
= 699 784
imp 785 83
all 786
imp 787 83
imp 115 788
imp 783 789
= 122 579
imp 791 83
all 792
imp 793 83
* 579 5
= 141 795
imp 796 83
all 797
imp 798 83
imp 102 799
imp 794 800
all 801
+ 579 1
= 803 106
imp 804 83
all 805
imp 806 83
* 579 17
+ 808 1
= 809 142
imp 810 83
all 811
imp 812 83
imp 102 813
imp 807 814
all 815
all 816
spec 151 5 441
spec 817 17 818
spec 802 5 819
spec 790 5 820
imp 111 83
= 122 5
imp 823 83
all 824
imp 825 83
imp 826 83
= 8 121
imp 828 83
all 829
imp 830 83
imp 827 831
spec 191 17 441
spec 832 5 833
mp 822 834 441
mp 779 821 835
spec 86 5 441
mp 775 836 837
mp 739 771 838
= 69 106
= 730 1
imp 841 749
spec 104 69 441
spec 842 106 843
mp 840 844 441
mp 735 839 845
mp 697 729 846
mp 532 847 441
intro 848
gen 849
mp 578 693 850
mp 576 851 631
mp 83 441 852
intro 853
all 533
spec 597 5 441
mp 314 856 441
= 699 121
imp 858 83
all 859
imp 860 83
= 757 579
imp 862 83
all 863
imp 864 83
imp 592 826
imp 865 866
spec 726 17 727
spec 867 1 868
= 699 730
imp 870 83
all 871
imp 872 83
= 757 740
imp 874 83
all 875
imp 876 83
imp 749 765
imp 877 878
* 579 579
+ 880 1
= 881 17
imp 882 83
all 883
imp 884 83
= 881 5
imp 886 83
all 887
imp 888 83
imp 102 889
imp 885 890
all 891
spec 119 408 441
spec 892 69 893
spec 879 106 894
= 107 106
imp 896 83
all 897
imp 898 83
= 122 121
imp 900 83
all 901
imp 902 83
= 757 784
imp 904 83
all 905
imp 906 83
imp 826 907
imp 903 908
= 803 579
imp 910 83
all 911
imp 912 83
= 809 795
imp 914 83
all 915
imp 916 83
imp 102 917
imp 913 918
all 919
+ 706 1
= 921 106
imp 922 83
all 923
imp 924 83
* 706 17
+ 926 1
= 927 142
imp 928 83
all 929
imp 930 83
imp 102 931
imp 925 932
all 933
all 934
spec 151 17 441
spec 935 17 936
spec 920 17 937
spec 909 5 938
spec 86 17 441
mp 899 939 940
mp 111 941 441
mp 873 895 942
mp 735 943 845
mp 861 869 944
mp 532 945 441
intro 946
gen 947
mp 855 857 948
mp 474 949 441
mp 83 441 950
intro 951
mp 185 854 952
intro 953
dne 954
mp 83 441 955
intro 956
gen 957
mp 294 441 958
intro 959
dne 960
intro 961
mp 219 441 441
intro 963
intro 964
mp 397 441 965
intro 966
dne 967
mp 219 962 968
intro 969
mp 397 441 444
intro 971
dne 972
mp 291 970 973
intro 974
mp 398 441 441
intro 976
intro 977
mp 400 441 978
intro 979
dne 980
mp 398 975 981
intro 982
mp 295 441 441
intro 984
intro 985
mp 400 441 986
intro 987
dne 988
mp 295 983 989
intro 990
mp 401 991 441
mp 83 441 992
intro 993
gen 994
mp 403 572 995
intro 996
dne 997
intro 998
dne 999
intro 1000
mp 435 441 441
intro 1002
intro 1003
mp 437 441 1004
intro 1005
dne 1006
mp 435 1001 1007
intro 1008
mp 437 441 444
intro 1010
dne 1011
mp 291 1009 1012
intro 1013
mp 438 1014 441
intro 1015
mp 439 569 1016
intro 1017
gen 1018
intro 1019
spec 225 1 441
spec 224 5 1021
= 418 106
imp 1023 83
all 1024
imp 1025 83
spec 166 17 441
+ 230 1
= 1028 106
imp 1029 83
all 1030
imp 1031 83
* 153 153
= 321 1033
imp 1034 83
all 1035
imp 1036 83
+ 1033 1
= 1038 5
imp 1039 83
all 1040
imp 1041 83
imp 1042 508
imp 1037 1043
= 585 17
imp 1045 83
all 1046
imp 1047 83
= 585 5
imp 1049 83
all 1050
imp 1051 83
imp 102 1052
imp 1048 1053
all 1054
* 178 178
spec 119 153 441
spec 1055 1056 1057
spec 1044 17 1058
mp 422 441 441
intro 1060
intro 1061
mp 424 441 1062
intro 1063
dne 1064
mp 422 1059 1065
= 1028 408
imp 1067 83
all 1068
imp 1069 83
= 1038 698
imp 1071 83
all 1072
imp 1073 83
imp 753 1042
imp 1074 1075
* 256 256
+ 1077 1
= 1078 17
imp 1079 83
all 1080
imp 1081 83
= 1078 5
imp 1083 83
all 1084
imp 1085 83
imp 102 1086
imp 1082 1087
all 1088
spec 119 1056 441
spec 1089 227 1090
spec 1076 17 1091
= 1038 142
imp 1093 83
all 1094
imp 1095 83
imp 171 1096
imp 470 1097
= 418 121
imp 1099 83
all 1100
imp 1101 83
* 256 17
+ 1103 1
= 1104 784
imp 1105 83
all 1106
imp 1107 83
imp 102 1108
imp 1102 1109
all 1110
* 320 17
+ 1112 1
= 1113 142
imp 1114 83
all 1115
imp 1116 83
imp 102 1117
imp 325 1118
all 1119
all 1120
spec 151 178 441
spec 1121 5 1122
spec 1111 178 1123
spec 1098 5 1124
mp 219 1125 441
mp 219 1126 441
mp 1070 1092 1127
mp 413 1128 441
mp 1032 1066 1129
mp 1026 1027 1130
intro 1131
mp 396 1022 1132
intro 1133
intro 1134
gen 1135
gen 1136
gen 1137
mp 430 1020 1138
intro 1139
spec 367 1 441
mp 291 1141 441
mp 305 1142 441
imp 494 83
imp 291 1144
imp 1145 83
imp 1146 83
imp 576 1147
imp 1148 83
imp 1149 83
all 1150
imp 1151 83
spec 1150 1 441
spec 378 5 615
mp 295 1154 441
= 0 5
spec 638 5 639
spec 646 5 651
mp 644 1158 653
mp 314 1159 441
mp 329 1157 1160
= 1 17
refl 5
law 1163
subst 1162 5 0 441 1164
mp 1156 1161 1165
intro 1166
mp 376 1155 1167
mp 176 1168 665
intro 1169
mp 606 612 1170
mp 384 604 1171
mp 296 441 689
intro 1173
mp 600 1172 1174
mp 291 441 1175
spec 195 1 441
spec 194 5 1177
spec 394 1 441
spec 393 5 1179
mp 295 1180 441
mp 376 1181 1167
mp 189 1178 1182
mp 356 1183 441
mp 219 1176 1184
intro 1185
mp 398 984 1186
intro 1187
mp 401 1153 1188
intro 1189
intro 1190
mp 356 441 441
intro 1192
intro 1193
mp 358 441 1194
intro 1195
dne 1196
mp 356 1191 1197
intro 1198
mp 297 441 441
intro 1200
intro 1201
mp 358 441 1202
intro 1203
dne 1204
mp 297 1199 1205
intro 1206
mp 359 441 441
intro 1208
intro 1209
mp 361 441 1210
intro 1211
dne 1212
mp 359 1207 1213
intro 1214
mp 361 441 986
intro 1216
dne 1217
mp 295 1215 1218
intro 1219
mp 362 1220 441
mp 1152 441 1221
intro 1222
gen 1223
mp 364 1143 1224
intro 1225
dne 1226
intro 1227
intro 1228
gen 1229
mp 407 1140 1230
intro 1231
+ 142 1
= 1233 17
imp 1234 83
all 1235
imp 1236 83
= 107 142
imp 1238 83
all 1239
imp 1240 83
= 122 140
imp 1242 83
all 1243
imp 1244 83
= 141 5
imp 1246 83
all 1247
imp 1248 83
imp 1249 826
imp 1245 1250
= 803 17
imp 1252 83
all 1253
imp 1254 83
= 803 5
imp 1256 83
all 1257
imp 1258 83
imp 102 1259
imp 1255 1260
all 1261
spec 119 17 441
spec 1262 70 1263
spec 1251 5 1264
= 122 784
imp 1266 83
all 1267
imp 1268 83
imp 384 1269
spec 390 17 441
spec 1270 1 1271
mp 176 441 665
intro 1273
mp 606 612 1274
mp 384 1272 1275
mp 1241 1265 1276
= 142 1
imp 1278 1249
spec 104 70 441
spec 1279 5 1280
mp 280 1281 441
mp 1237 1277 1282
intro 1283
* 17 0
mul0 17
law 1286
= 142 475
refl 70
law 1289
subst 1288 1 0 441 1290
subst 1278 1285 0 1287 1291
= 1 142
subst 1293 70 5 441 1290
subst 671 70 0 1292 1294
mp 375 441 1295
intro 1296
mp 177 1284 1297
mp 111 441 1298
intro 1299
gen 1300
mp 282 441 1301
intro 1302
dne 1303
intro 1304
intro 1305
gen 1306
gen 1307
mp 395 1232 1308
intro 1309
* 17 51
+ 1311 1
= 1312 69
imp 1313 83
all 1314
imp 1315 83
= 25 1311
imp 1317 83
all 1318
imp 1319 83
* 106 51
= 107 1321
imp 1322 83
all 1323
imp 1324 83
+ 1321 1
= 1326 5
imp 1327 83
all 1328
imp 1329 83
imp 1330 115
imp 1325 1331
= 122 17
imp 1333 83
all 1334
imp 1335 83
imp 102 826
imp 1336 1337
all 1338
* 5 51
spec 119 5 441
spec 1339 1340 1341
spec 1332 59 1342
= 5 1340
imp 671 115
spec 104 5 441
spec 1345 1340 1346
= 1 1311
refl 1340
law 1349
subst 1348 1340 5 681 1350
mp 1344 1347 1351
mp 1320 1343 1352
= 1326 142
imp 1354 83
all 1355
imp 1356 83
imp 384 1357
imp 899 1358
= 141 784
imp 1360 83
all 1361
imp 1362 83
imp 102 1363
imp 903 1364
all 1365
spec 817 5 818
spec 1366 51 1367
spec 1359 1 1368
mp 775 1369 837
mp 384 1370 441
mp 1316 1353 1371
intro 1372
gen 1373
gen 1374
mp 391 1310 1375
intro 1376
spec 373 1 441
subst 295 5 0 441 441
mp 372 1378 1379
mp 176 441 1380
intro 1381
intro 1382
intro 1383
gen 1384
gen 1385
mp 380 1377 1386
intro 1387
spec 49 1 441
* 0 5
= 1 1390
refl 48
law 1392
subst 1391 48 5 441 1393
subst 671 48 0 1389 1394
mp 375 441 1395
intro 1396
gen 1397
mp 371 441 1398
intro 1399
dne 1400
intro 1401
gen 1402
mp 374 1388 1403
intro 1404
imp 1162 83
imp 1406 83
imp 297 1407
imp 1408 83
imp 1409 83
imp 576 1410
imp 1411 83
imp 1412 83
all 1413
imp 1414 83
spec 1413 1 441
mp 356 1200 441
intro 1417
mp 359 984 1418
intro 1419
mp 362 1416 1420
intro 1421
mp 1415 441 1422
intro 1423
dne 1424
intro 1425
intro 1426
gen 1427
mp 301 442 1428
intro 1429
mp 304 441 1430
intro 1431
dne 1432
intro 1433
intro 1434
gen 1435
mp 368 1405 1436
intro 1437
imp 425 494
imp 455 1439
spec 351 5 441
spec 1440 1 1441
mp 314 1442 441
mp 255 1443 441
intro 1444
gen 1445
intro 1446
gen 1447
mp 355 1438 1448
intro 1449
imp 115 83
imp 1451 494
spec 221 5 441
spec 1452 1 1453
= 154 17
imp 1455 83
all 1456
imp 1457 83
spec 166 5 441
= 409 17
imp 1460 83
all 1461
imp 1462 83
= 154 408
imp 1464 83
all 1465
imp 1466 83
= 418 698
imp 1468 83
all 1469
imp 1470 83
imp 753 483
imp 1471 1472
spec 511 227 512
spec 1473 5 1474
spec 347 5 441
mp 314 1476 441
mp 1467 1475 1477
= 409 227
imp 1479 83
all 1480
imp 1481 83
= 699 408
imp 1483 83
all 1484
imp 1485 83
= 409 5
imp 1487 83
all 1488
imp 1489 83
imp 1490 753
imp 1486 1491
* 1 1
spec 768 1493 769
spec 1492 5 1494
= 699 69
imp 1496 83
all 1497
imp 1498 83
imp 115 1499
imp 111 1500
spec 817 1 818
spec 149 5 1502
spec 1501 1 1503
mp 102 1504 441
mp 102 1505 441
mp 1482 1495 1506
mp 248 441 441
intro 1508
intro 1509
mp 254 441 1510
intro 1511
dne 1512
mp 248 1507 1513
mp 1463 1478 1514
mp 1458 1459 1515
intro 1516
mp 185 1454 1517
intro 1518
intro 1519
gen 1520
gen 1521
mp 352 1450 1522
intro 1523
* 51 5
s 1525
+ 1526 1
= 1527 227
imp 1528 83
all 1529
imp 1530 83
= 7 1526
imp 1532 83
all 1533
imp 1534 83
* 51 17
s 1536
= 154 1537
imp 1538 83
all 1539
imp 1540 83
+ 1537 1
= 1542 5
imp 1543 83
all 1544
imp 1545 83
imp 1546 171
imp 1541 1547
= 418 17
imp 1549 83
all 1550
imp 1551 83
imp 102 483
imp 1552 1553
all 1554
s 55
spec 119 178 441
spec 1555 1556 1557
spec 1548 1493 1558
= 178 1556
= 6 1
imp 1561 171
spec 104 178 441
spec 1562 1556 1563
= 1 1526
= 1526 1
+ 1 51
spec 15 1 441
spec 14 51 1568
+ 5 51
= 1 1570
= 1570 1
+ 1 0
s 1573
+ 5 0
s 1575
= 1576 178
add0 1
law 1578
refl 1574
law 1580
subst 1577 1573 1 1579 1581
addS 1 0
law 1583
subst 1572 1574 178 1582 1584
refl 1567
law 1586
subst 1571 1567 178 1585 1587
= 1526 178
spec 56 1 441
refl 1556
law 1591
subst 1589 55 1 1590 1592
subst 1566 178 1567 1588 1593
subst 1566 1567 207 1569 1594
subst 1565 1556 207 1595 1592
subst 1561 1567 207 1569 1588
subst 1561 207 1556 1596 1597
mp 1560 1564 1598
mp 1535 1559 1599
= 1542 408
imp 1601 83
all 1602
imp 1603 83
imp 1490 1546
imp 1604 1605
* 51 106
s 1607
+ 1608 1
= 1609 17
imp 1610 83
all 1611
imp 1612 83
= 1609 5
imp 1614 83
all 1615
imp 1616 83
imp 102 1617
imp 1613 1618
all 1619
spec 119 1556 441
spec 1620 1493 1621
spec 1606 1493 1622
= 1542 69
imp 1624 83
all 1625
imp 1626 83
imp 102 1627
imp 329 1628
imp 314 1629
= 1542 142
imp 1631 83
all 1632
imp 1633 83
imp 102 1634
imp 329 1635
imp 455 1636
all 1637
all 1638
spec 341 51 441
spec 1639 1 1640
spec 1638 1 1641
spec 1630 1 1642
mp 291 1643 441
spec 646 1 651
mp 644 1645 653
mp 291 1646 441
mp 384 1644 1647
spec 86 1 441
mp 86 1648 1649
mp 1531 1623 1650
= 1493 1493
= 227 1
imp 1653 1490
spec 104 1493 441
spec 1654 1493 1655
refl 1493
law 1657
mp 1652 1656 1658
mp 240 1651 1659
mp 1531 1600 1660
intro 1661
gen 1662
mp 348 1524 1663
intro 1664
= 331 1112
imp 1666 83
all 1667
imp 1668 83
* 579 106
s 1670
+ 1671 1
* 584 106
= 1672 1673
imp 1674 83
all 1675
imp 1676 83
+ 1673 1
= 1678 5
imp 1679 83
all 1680
imp 1681 83
= 1672 5
imp 1683 83
all 1684
imp 1685 83
imp 1682 1686
imp 1677 1687
* 706 121
s 1689
+ 1690 1
= 1691 17
imp 1692 83
all 1693
imp 1694 83
= 1691 5
imp 1696 83
all 1697
imp 1698 83
imp 102 1699
imp 1695 1700
all 1701
* 256 5
s 142
spec 119 1704 441
spec 1702 1703 1705
spec 1688 70 1706
+ 140 51
+ 1708 1
= 1709 1112
imp 1710 83
all 1711
imp 1712 83
= 331 1708
imp 1714 83
all 1715
imp 1716 83
+ 1670 51
= 1672 1718
imp 1719 83
all 1720
imp 1721 83
+ 1718 1
= 1723 5
imp 1724 83
all 1725
imp 1726 83
imp 1727 1686
imp 1722 1728
+ 142 51
spec 1702 1730 1705
spec 1729 1703 1731
= 1704 1730
= 330 1
imp 1734 1686
spec 104 1704 441
spec 1735 1730 1736
* 5 106
+ 51 1738
= 1 1708
= 1708 1
+ 1738 51
* 17 121
+ 1743 1
+ 1 1743
= 1744 1745
spec 15 1738 441
spec 1746 51 1747
= 1708 1567
* 121 1
* 1 121
= 1750 1751
spec 66 106 441
spec 1752 5 1753
refl 1730
law 1755
subst 1749 142 1738 1754 1756
subst 1741 1742 1739 1748 1757
subst 1740 1730 1739 1758 1756
s 1738
+ 1743 51
= 1 1761
= 1761 1
+ 1738 0
s 1764
+ 1743 0
s 1766
= 1767 178
add0 1738
law 1769
refl 1765
law 1771
subst 1768 1764 1738 1770 1772
addS 1738 0
law 1774
subst 1763 1765 1760 1773 1775
refl 1742
law 1777
subst 1762 1742 1760 1776 1778
= 330 178
refl 1704
law 1781
subst 1780 142 1738 1754 1782
subst 1734 1760 1742 1779 1783
subst 1734 1742 1739 1748 1784
subst 1734 1739 1730 1759 1785
mp 1733 1737 1786
mp 1717 1732 1787
+ 140 17
+ 1789 1
= 1790 1112
imp 1791 83
all 1792
imp 1793 83
= 1709 1789
imp 1795 83
all 1796
imp 1797 83
+ 1670 106
= 1723 1799
imp 1800 83
all 1801
imp 1802 83
+ 1799 1
= 1804 5
imp 1805 83
all 1806
imp 1807 83
imp 1808 1727
imp 1803 1809
+ 1689 51
+ 1811 1
= 1812 17
imp 1813 83
all 1814
imp 1815 83
= 1812 5
imp 1817 83
all 1818
imp 1819 83
imp 102 1820
imp 1816 1821
all 1822
+ 142 5
spec 119 1730 441
spec 1823 1824 1825
spec 1810 1703 1826
= 141 140
imp 1828 83
all 1829
imp 1830 83
+ 1670 1
= 1832 1670
imp 1833 83
all 1834
imp 1835 83
+ 1670 5
= 1723 1837
imp 1838 83
all 1839
imp 1840 83
imp 384 1841
imp 1836 1842
+ 1689 1
= 1844 1689
imp 1845 83
all 1846
imp 1847 83
+ 1689 17
+ 1849 1
+ 1689 5
= 1850 1851
imp 1852 83
all 1853
imp 1854 83
imp 102 1855
imp 1848 1856
all 1857
v n7
* 1859 579
+ 1860 1
= 1861 106
imp 1862 83
all 1863
imp 1864 83
+ 1860 17
+ 1866 1
= 1867 129
imp 1868 83
all 1869
imp 1870 83
imp 102 1871
imp 1865 1872
all 1873
all 1874
spec 138 142 441
spec 1875 142 1876
spec 1858 51 1877
spec 1843 5 1878
spec 86 142 441
mp 1831 1879 1880
mp 329 1881 441
mp 1798 1827 1882
= 1824 1703
= 1789 1
imp 1885 1808
spec 104 1824 441
spec 1886 1703 1887
+ 5 1738
= 1 1112
= 1112 1
+ 51 106
* 1892 5
+ 51 121
* 1894 17
= 1895 1
+ 1525 142
+ 1536 140
= 1898 1
+ 5 142
+ 17 140
= 1901 25
refl 1900
law 1903
subst 1902 142 1738 1754 1904
+ 1 140
= 1898 1906
spec 56 5 441
refl 1897
law 1909
subst 1907 1525 5 1908 1910
subst 1899 1900 1889 1905 1911
* 1894 1
+ 55 1750
= 1913 1914
+ 51 5
* 1916 1
+ 55 59
= 1917 1918
all 1919
spec 80 51 441
spec 1920 106 1921
spec 1915 5 1922
subst 1896 1897 1889 1912 1923
= 1112 622
= 320 1
+ 106 51
+ 1 121
= 122 1928
spec 15 106 441
spec 1929 51 1930
+ 121 51
= 1 1932
= 1932 1
+ 106 0
s 1935
+ 121 0
s 1937
= 1938 178
add0 106
law 1940
refl 1936
law 1942
subst 1939 1935 106 1941 1943
addS 106 0
law 1945
subst 1934 1936 256 1944 1946
refl 1927
law 1948
subst 1933 1927 256 1947 1949
subst 1926 1927 1892 1931 1950
refl 1703
law 1952
subst 1925 256 1892 1951 1953
subst 1891 1893 1889 1924 1954
subst 1890 1703 1889 1955 1953
+ 1738 5
spec 1746 5 1747
= 1789 42
refl 1824
law 1960
subst 1959 142 1738 1754 1961
subst 1885 1957 1889 1958 1962
subst 1885 1889 1703 1956 1963
mp 1884 1888 1964
mp 1794 1883 1965
mp 1713 1788 1966
mp 1669 1707 1967
= 585 121
imp 1969 83
all 1970
imp 1971 83
= 1678 784
imp 1973 83
all 1974
imp 1975 83
imp 115 1976
imp 1972 1977
= 716 579
imp 1979 83
all 1980
imp 1981 83
* 715 17
+ 1983 1
= 1984 795
imp 1985 83
all 1986
imp 1987 83
imp 102 1988
imp 1982 1989
all 1990
s 1859
+ 1992 1
= 1993 106
imp 1994 83
all 1995
imp 1996 83
* 1992 17
+ 1998 1
= 1999 142
imp 2000 83
all 2001
imp 2002 83
imp 102 2003
imp 1997 2004
all 2005
all 2006
spec 151 256 441
spec 2007 17 2008
spec 1991 5 2009
spec 1978 1 2010
mp 325 2011 441
mp 102 2012 441
mp 1117 1968 2013
intro 2014
intro 2015
intro 2016
gen 2017
gen 2018
gen 2019
gen 2020
mp 342 1665 2021
intro 2022
= 17 51
imp 2024 83
imp 672 305
imp 2025 2026
imp 479 2027
spec 309 5 441
spec 2028 1 2029
mp 283 2030 441
= 51 5
imp 291 600
spec 174 51 441
spec 2033 5 2034
mp 314 2035 441
subst 1162 5 51 441 1164
mp 2032 2036 2037
intro 2038
mp 285 2031 2039
spec 673 1 674
mp 171 2041 441
mp 172 2040 2042
intro 2043
intro 2044
intro 2045
gen 2046
gen 2047
mp 319 2023 2048
intro 2049
mp 301 441 441
intro 2051
intro 2052
mp 303 441 2053
intro 2054
dne 2055
spec 300 5 2056
mp 283 2057 441
mp 285 2058 441
mp 98 441 2059
intro 2060
intro 2061
intro 2062
intro 2063
gen 2064
gen 2065
mp 310 2050 2066
intro 2067
= 236 153
imp 2069 83
all 2070
imp 2071 83
s 153
+ 2073 1
= 2074 230
imp 2075 83
all 2076
imp 2077 83
imp 2078 83
imp 2072 2079
imp 2080 83
imp 2081 83
all 2082
imp 2083 83
imp 278 2084
all 2085
= 236 0
imp 2087 83
all 2088
imp 2089 83
= 207 230
imp 2091 83
all 2092
imp 2093 83
imp 2094 83
imp 2090 2095
imp 2096 83
imp 2097 83
all 2098
imp 2099 83
ind 278
spec 2098 0 441
mp 215 2102 441
intro 2103
mp 2100 2101 2104
= 236 320
imp 2106 83
all 2107
imp 2108 83
s 320
+ 2110 1
= 2111 230
imp 2112 83
all 2113
imp 2114 83
imp 2115 83
imp 2109 2116
imp 2117 83
imp 2118 83
all 2119
imp 2120 83
imp 425 2121
spec 274 5 441
spec 2122 1 2123
mp 255 2124 441
mp 272 441 2125
intro 2126
gen 2127
mp 277 441 2128
intro 2129
dne 2130
intro 2131
gen 2132
mp 2086 2105 2133
mp 279 2068 2134
intro 2135
= 1028 153
imp 2137 83
all 2138
imp 2139 83
s 6
* 2141 2141
= 2074 2142
imp 2143 83
all 2144
imp 2145 83
imp 2146 83
imp 2140 2147
imp 2148 83
spec 270 178 441
* 2073 2073
= 7 2151
imp 2152 83
all 2153
imp 2154 83
imp 2155 83
imp 1042 2156
imp 2157 83
= 8 1033
imp 2159 83
all 2160
imp 2161 83
= 230 1
imp 2162 2163
imp 1042 2164
spec 199 1056 441
spec 2165 6 2166
= 262 5
imp 2168 83
all 2169
imp 2170 83
imp 2171 83
= 8 256
imp 2173 83
all 2174
imp 2175 83
imp 2172 2176
spec 225 6 441
spec 2177 1056 2178
mp 2079 2179 441
mp 2140 2167 2180
mp 252 441 441
intro 2182
intro 2183
mp 254 441 2184
intro 2185
dne 2186
mp 252 2181 2187
spec 243 178 441
subst 2158 1056 6 2188 2189
mp 2149 2150 2190
intro 2191
mp 272 441 2192
intro 2193
spec 270 1 441
= 25 153
imp 2196 83
all 2197
imp 2198 83
imp 115 1490
imp 413 2200
= 699 17
imp 2202 83
all 2203
imp 2204 83
imp 102 753
imp 2205 2206
all 2207
spec 119 1493 441
spec 2208 5 2209
spec 2201 6 2210
mp 248 2211 1513
spec 96 5 441
mp 2199 2212 2213
mp 2072 441 2214
mp 2078 2215 441
intro 2216
mp 2081 2195 2217
intro 2218
mp 272 441 2219
intro 2220
mp 2079 2194 2221
intro 2222
dne 2223
intro 2224
gen 2225
gen 2226
mp 275 2136 2227
intro 2228
spec 86 1493 441
mp 240 441 2230
spec 234 1 441
mp 234 2231 2232
intro 2233
gen 2234
mp 244 2229 2235
intro 2236
s 1493
+ 1 1
+ 2238 2239
= 2240 1056
spec 232 2239 441
+ 5 5
+ 228 2243
= 2244 1
+ 1 1493
+ 1 2246
+ 51 2247
= 1 230
* 207 207
* 1916 1916
= 2251 1
+ 207 2246
+ 1916 1
+ 51 8
= 2254 2255
all 2256
spec 23 51 441
spec 2257 1 2258
spec 2256 2246 2259
* 51 207
* 1 207
+ 2261 2262
* 51 1916
* 5 1916
+ 2264 2265
= 2266 1
+ 207 2262
+ 1916 2265
= 2269 2254
= 2265 1
+ 52 1493
+ 1340 227
+ 1 227
= 2273 2274
spec 53 1 441
refl 2272
law 2277
subst 2275 52 1 2276 2278
* 5 207
+ 1340 59
= 2280 2281
spec 74 1 441
spec 73 51 2283
spec 2282 1 2284
subst 2271 2272 2246 2279 2285
refl 2268
law 2287
subst 2270 2262 2246 2286 2288
+ 1 2265
= 2266 2290
= 2264 1
+ 208 55
+ 208 1525
= 2294 1
+ 51 55
+ 51 1525
= 2297 207
refl 2296
law 2299
subst 2298 55 1 1590 2300
+ 1 1525
= 2294 2302
spec 56 51 441
refl 2293
law 2305
subst 2303 208 51 2304 2306
subst 2295 2296 207 2301 2307
= 2261 2293
* 51 8
+ 1525 55
= 2310 2311
all 2312
spec 74 51 441
spec 2313 51 2314
spec 2309 1 2315
subst 2292 2293 207 2308 2316
refl 2263
law 2318
subst 2291 2261 207 2317 2319
subst 2267 2268 2253 2289 2320
spec 1920 1 1921
spec 1919 207 2322
subst 2252 2263 2253 2321 2323
subst 2252 2253 2248 2260 2324
* 207 178
* 1916 6
= 2327 1917
refl 2326
law 2329
subst 2328 178 207 1597 2330
* 1 6
= 230 2332
refl 1056
law 2334
subst 2333 178 207 1597 2335
subst 2163 2326 2250 2331 2336
subst 2163 2250 2248 2325 2337
subst 2249 1056 2248 2338 2335
+ 51 1493
+ 2340 2239
+ 51 227
+ 2342 2243
= 2343 1
+ 1493 2239
+ 51 2345
+ 227 2243
+ 51 2347
= 2348 207
= 2347 1
+ 1493 1
+ 1 2351
+ 227 5
+ 5 2353
= 2354 8
= 236 2274
spec 15 1493 441
spec 2356 1 2357
refl 2352
law 2359
subst 2355 2351 2246 2358 2360
+ 227 8
+ 5 236
= 2362 2363
+ 408 8
+ 5 409
= 2365 2366
all 2367
spec 34 1493 441
spec 2368 1 2369
spec 2364 1 2370
subst 2350 2352 2247 2361 2371
refl 2346
law 2373
subst 2349 2345 2247 2372 2374
+ 2342 1
+ 51 236
= 2376 2377
spec 2257 1493 2258
spec 2378 2239 2379
subst 2344 2346 2248 2375 2380
+ 1 2243
= 2244 2382
= 228 1
+ 1493 51
spec 2356 51 2357
+ 227 51
= 1 2387
= 2387 1
+ 1493 0
s 2390
+ 227 0
s 2392
= 2393 178
add0 1493
law 2395
refl 2391
law 2397
subst 2394 2390 1493 2396 2398
addS 1493 0
law 2400
subst 2389 2391 2238 2399 2401
refl 2385
law 2403
subst 2388 2385 2238 2402 2404
subst 2384 2385 2340 2386 2405
refl 2240
law 2407
subst 2383 2238 2340 2406 2408
subst 2245 2341 2248 2381 2409
subst 2245 2248 1056 2339 2410
mp 2241 2242 2411
intro 2412
gen 2413
mp 235 2237 2414
intro 2415
imp 189 83
spec 221 1 441
spec 220 5 2418
mp 2417 2419 441
mp 171 441 2420
intro 2421
dne 2422
intro 2423
gen 2424
gen 2425
mp 226 2416 2426
intro 2427
= 8 106
imp 2429 83
all 2430
imp 2431 83
imp 1451 2432
spec 191 5 441
spec 2433 1 2434
mp 185 2435 441
mp 189 1178 2436
spec 1345 1 1346
subst 298 1 5 441 679
mp 98 2438 2439
mp 102 441 2440
intro 2441
mp 356 2437 2442
intro 2443
gen 2444
gen 2445
mp 222 2428 2446
intro 2447
+ 201 0
= 2449 0
spec 204 0 441
= 2449 1
+ 0 0
add0 0
law 2454
= 2449 1573
mul0 0
law 2457
refl 2449
law 2459
subst 2456 201 0 2458 2460
subst 2452 2453 0 2455 2461
mp 2450 2451 2462
intro 2463
mp 206 441 2464
+ 51 0
= 2466 208
spec 210 0 441
= 2466 1
= 1 208
refl 208
law 2471
subst 2470 208 51 2304 2472
add0 51
law 2474
subst 2469 51 208 2473 2475
mp 2467 2468 2476
intro 2477
mp 212 2465 2478
intro 2479
mp 215 2448 2480
intro 2481
spec 511 1 512
spec 1554 5 2483
imp 672 483
imp 115 2485
spec 195 5 441
spec 2486 1 2487
mp 102 2488 441
mp 172 2489 441
mp 171 2484 2490
mp 189 2491 441
mp 1458 1459 2492
intro 2493
dne 2494
intro 2495
intro 2496
gen 2497
gen 2498
mp 200 2482 2499
intro 2500
spec 183 1 441
mp 177 2502 441
spec 323 1 441
+ 320 5
= 2505 1
= 1 127
refl 129
law 2508
subst 2507 129 17 441 2509
subst 460 17 129 2510 658
= 2505 122
subst 1162 5 178 441 1164
+ 1 106
+ 51 2514
+ 106 178
+ 121 6
= 1 2517
= 2517 1
+ 106 207
+ 121 1916
= 2521 1
+ 51 107
+ 121 5
+ 51 2524
= 2525 207
spec 1929 1 1930
refl 2523
law 2528
subst 2526 107 2514 2527 2529
+ 121 207
+ 51 122
= 2531 2532
+ 579 8
+ 5 803
= 2534 2535
all 2536
spec 34 106 441
spec 2537 51 2538
spec 2533 1 2539
subst 2522 2523 2515 2530 2540
= 2517 122
refl 2516
law 2543
subst 2542 178 207 1597 2544
subst 2519 2520 2515 2541 2545
subst 2518 2516 2515 2546 2544
+ 1892 1
+ 1894 5
= 2549 1
+ 1894 1
= 2551 2532
spec 2257 106 2258
spec 2552 1 2553
subst 2550 2523 2515 2530 2554
= 2505 13
refl 418
law 2557
subst 2556 256 1892 1951 2558
subst 2506 2548 2515 2555 2559
subst 2506 2515 2516 2547 2560
subst 2512 178 5 2513 2561
subst 2506 129 17 2511 2562
mp 1549 2504 2563
intro 2564
mp 325 441 2565
intro 2566
gen 2567
mp 181 2503 2568
intro 2569
dne 2570
mp 1552 441 2571
intro 2572
= 106 1
= 106 107
subst 298 1 0 441 679
= 1 1935
+ 17 0
add0 17
law 2579
refl 2578
law 2581
subst 2577 2578 17 2580 2582
subst 2575 0 1 2576 2583
subst 2574 25 5 441 2584
mp 37 441 2585
intro 2586
dne 2587
mp 1552 441 2588
intro 2589
mp 177 2573 2590
intro 2591
dne 2592
mp 1552 441 2593
intro 2594
gen 2595
mp 101 441 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
mp 196 2501 2603
intro 2604
= 8 153
imp 2606 83
all 2607
imp 2608 83
imp 223 2609
all 2610
imp 191 2611
all 2612
imp 91 83
= 8 0
imp 2615 83
all 2616
imp 2617 83
imp 2614 2618
all 2619
ind 191
mp 91 441 611
intro 2622
dne 2623
intro 2624
gen 2625
mp 2620 2621 2626
= 25 256
imp 2628 83
all 2629
imp 2630 83
= 8 320
imp 2632 83
all 2633
imp 2634 83
spec 160 1 441
spec 159 17 2636
spec 832 1 441
= 321 6
imp 2639 83
all 2640
imp 2641 83
imp 826 2642
spec 160 17 441
spec 2643 1 2644
mp 115 2645 441
subst 508 178 5 2513 2646
mp 1552 441 2647
intro 2648
mp 1451 2638 2649
mp 2432 2637 2650
subst 2635 178 5 2513 2651
mp 2631 441 2652
intro 2653
gen 2654
mp 181 2503 2655
intro 2656
dne 2657
mp 2609 441 2658
intro 2659
spec 91 6 441
subst 2176 0 1 2576 2661
mp 2609 441 2662
intro 2663
mp 177 2660 2664
intro 2665
dne 2666
intro 2667
gen 2668
intro 2669
gen 2670
mp 2613 2627 2671
mp 192 2605 2672
intro 2673
= 178 0
imp 2675 83
= 6 178
imp 2677 83
all 2678
imp 2679 83
imp 2676 2680
imp 183 2681
all 2682
= 0 0
imp 2684 83
= 0 178
imp 2686 83
all 2687
imp 2688 83
imp 2685 2689
ind 183
mp 2684 441 664
intro 2692
dne 2693
intro 2694
mp 2690 2691 2695
= 178 178
spec 2678 1 441
refl 178
law 2699
mp 2697 2698 2700
intro 2701
intro 2702
intro 2703
gen 2704
mp 2683 2696 2705
mp 184 2674 2706
intro 2707
mp 171 2484 441
spec 104 1 441
spec 103 5 2710
subst 1162 5 1 441 1164
mp 298 2711 2712
mp 189 2709 2713
mp 1458 1459 2714
intro 2715
intro 2716
gen 2717
gen 2718
mp 175 2708 2719
intro 2720
nz 1
law 2722
+ 5 178
= 2724 1575
+ 1 6
= 2726 1573
= 6 0
imp 2727 2728
+ 1 153
= 2730 13
= 153 5
imp 2731 2732
all 2733
spec 46 178 441
spec 2734 0 2735
spec 2729 5 2736
+ 17 6
= 2738 1
+ 153 5
= 2740 1
= 1 2578
add0 5
law 2743
refl 1575
law 2745
subst 2742 1575 5 2744 2746
subst 2741 5 1575 2747 441
+ 51 13
= 1 2740
+ 51 17
+ 2751 5
= 2752 1
+ 51 18
= 2754 207
= 25 42
spec 15 5 441
spec 2756 1 2757
refl 2255
law 2759
subst 2755 8 13 2758 2760
+ 2751 1
+ 51 25
= 2762 2763
spec 2257 5 2258
spec 2764 1 2765
subst 2753 2255 2749 2761 2766
= 2740 13
= 153 1
spec 2756 51 2757
+ 17 51
= 1 2771
= 2771 1
s 2578
= 2774 178
refl 1576
law 2776
subst 2775 1575 5 2744 2777
addS 5 0
law 2779
subst 2773 1576 6 2778 2780
refl 1570
law 2782
subst 2772 1570 6 2781 2783
subst 2769 1570 1916 2770 2784
refl 7
law 2786
subst 2768 6 1916 2785 2787
subst 2741 2254 2749 2767 2788
subst 2750 7 2749 2789 2787
+ 5 207
+ 17 1916
= 2792 1
+ 17 207
= 2794 2763
+ 106 8
+ 5 107
= 2796 2797
all 2798
spec 34 5 441
spec 2799 51 2800
spec 2795 1 2801
subst 2793 2255 2749 2761 2802
= 2738 25
refl 2724
law 2805
subst 2804 178 207 1597 2806
subst 2739 2791 2749 2803 2807
subst 2739 2749 7 2790 2808
subst 2739 7 1575 2748 2809
mp 2725 2737 2810
mp 2675 2723 2811
mp 83 441 2812
intro 2813
gen 2814
mp 164 441 2815
intro 2816
dne 2817
intro 2818
gen 2819
mp 167 2721 2820
intro 2821
spec 496 1 441
+ 256 5
= 2824 178
= 1 129
refl 25
law 2827
subst 2826 25 5 441 2828
subst 1162 5 25 2829 1164
= 2824 1
+ 51 42
s 25
s 129
= 1 2834
= 2834 1
+ 42 51
+ 5 106
+ 2838 51
= 2839 1
+ 1 2751
= 2791 2255
spec 34 1 441
spec 33 51 2843
spec 2842 17 2844
+ 1 2771
+ 5 1927
= 2847 8
= 107 2514
spec 15 17 441
spec 2849 51 2850
refl 2846
law 2852
subst 2848 2771 2751 2851 2853
+ 2838 1
= 2855 2797
spec 23 1 441
spec 22 17 2857
spec 2856 51 2858
subst 2840 2846 2841 2854 2859
subst 2840 2841 2832 2845 2860
s 42
= 1 2839
+ 42 0
s 2864
+ 2838 0
s 2866
= 2867 178
add0 42
law 2869
refl 2865
law 2871
subst 2868 2864 42 2870 2872
addS 42 0
law 2874
subst 2840 2865 2862 2873 2875
refl 2837
law 2877
subst 2863 2837 2862 2876 2878
= 2834 178
spec 2849 1 2850
refl 2833
law 2882
subst 2880 25 42 2881 2883
subst 2836 2862 2837 2879 2884
subst 2836 2837 2832 2861 2885
subst 2835 2833 2832 2886 2883
+ 1892 5
= 2888 1
+ 51 129
= 2890 207
refl 2763
law 2892
subst 2891 25 42 2881 2893
= 2548 2523
spec 2257 17 2258
spec 2895 1 2896
subst 2889 2763 2832 2894 2897
= 2824 13
= 256 1
= 1 1927
= 1927 1
= 1936 178
refl 2774
law 2904
subst 2903 2578 17 2580 2905
addS 17 0
law 2907
subst 2902 2774 153 2906 2908
refl 2771
law 2910
subst 2901 2771 153 2909 2911
subst 2900 2771 2751 2851 2912
refl 154
law 2914
subst 2899 153 2751 2913 2915
subst 2831 2762 2832 2898 2916
subst 2831 2832 2833 2887 2917
subst 2825 25 5 2830 2918
mp 155 2823 2919
intro 2920
mp 498 441 2921
intro 2922
gen 2923
mp 101 441 2924
intro 2925
dne 2926
intro 2927
gen 2928
gen 2929
mp 161 2822 2930
intro 2931
= 1832 140
imp 2933 83
all 2934
imp 2935 83
= 1844 1670
imp 2937 83
all 2938
imp 2939 83
+ 1738 1750
+ 1670 2941
= 2942 140
spec 2938 2941 441
+ 1743 64
+ 1689 2945
* 1 106
= 2946 2947
+ 579 5
= 1 579
+ 706 17
= 1 2951
refl 2949
law 2953
subst 2952 2949 121 441 2954
refl 121
law 2956
subst 2950 121 2949 2955 2957
* 2951 5
+ 1743 2959
+ 1689 2960
* 2951 1
= 2961 2962
= 1 2524
refl 107
law 2965
subst 2964 107 17 441 2966
subst 460 17 107 2967 658
= 2961 1
* 1 579
* 106 579
+ 1738 2971
+ 2970 2972
+ 64 2973
* 2949 107
* 2951 2524
= 1 2976
= 2976 1
+ 5 579
* 2979 2514
+ 17 706
+ 5 121
* 2981 2982
= 2983 1
+ 64 1738
+ 2970 2971
+ 2985 2986
+ 619 1743
* 5 706
* 121 706
+ 2989 2990
+ 2988 2991
= 2992 1
+ 1738 2986
+ 64 2994
+ 1743 2991
+ 619 2996
+ 619 1
= 2997 2998
+ 2989 1
+ 1743 3000
+ 2989 1744
= 3001 3002
+ 2971 8
+ 2971 1
+ 5 3005
= 3004 3006
all 3007
spec 34 1738 441
spec 3008 2970 3009
spec 3003 2971 3010
refl 2995
law 3012
subst 2999 2994 2973 3011 3013
+ 2988 1
+ 619 1744
= 3015 3016
* 17 106
+ 3018 5
+ 3019 1
+ 3018 8
= 3020 3021
all 3022
spec 23 64 441
spec 3023 1738 3024
spec 3017 2986 3025
subst 2993 2995 2974 3014 3026
* 5 2514
* 579 2514
+ 3028 3029
* 17 2982
* 706 2982
+ 3031 3032
= 3033 1
+ 2985 3029
+ 2988 3032
= 3036 3015
= 3032 1
* 579 1
+ 3039 1670
* 706 5
+ 3041 1689
= 3042 1
+ 2970 1670
+ 2989 1689
= 3045 3000
* 706 1
* 1 706
= 3047 3048
spec 66 579 441
spec 3049 106 3050
refl 3044
law 3052
subst 3046 1670 2971 3051 3053
+ 1 1689
= 3042 3055
spec 3049 1 3050
refl 3040
law 3058
subst 3056 3039 2970 3057 3059
subst 3043 3044 2986 3054 3060
* 706 8
+ 3041 3047
= 3062 3063
* 1859 8
* 1859 5
* 1859 1
+ 3066 3067
= 3065 3068
all 3069
spec 74 579 441
spec 3070 1 3071
spec 3064 106 3072
subst 3038 3040 2986 3061 3073
refl 3035
law 3075
subst 3037 3029 2986 3074 3076
+ 1 3032
= 3033 3078
= 3031 1
+ 59 1738
+ 69 1743
= 3082 1745
refl 3081
law 3084
subst 3083 59 64 625 3085
* 106 8
+ 142 475
= 3087 3088
all 3089
spec 74 5 441
spec 3090 1 3091
spec 72 106 3092
subst 3080 3081 2985 3086 3093
refl 3030
law 3095
subst 3079 3028 2985 3094 3096
subst 3034 3035 2987 3077 3097
* 2981 1
+ 70 3047
= 3099 3100
* 129 1
+ 475 59
= 3102 3103
all 3104
spec 80 5 441
spec 3105 579 3106
spec 3101 2514 3107
subst 2984 3030 2987 3098 3108
subst 2984 2987 2974 3027 3109
* 2979 107
* 2981 2524
= 3112 3099
refl 3111
law 3114
subst 3113 107 2514 2527 3115
* 1 2524
= 2976 3117
+ 1 706
= 921 3119
spec 15 579 441
spec 3120 5 3121
refl 2975
law 3123
subst 3118 2949 2979 3122 3124
subst 2978 3111 2980 3116 3125
subst 2978 2980 2974 3110 3126
subst 2977 2975 2974 3127 3124
+ 2970 1738
+ 64 3129
+ 2971 3130
+ 2989 1743
+ 619 3132
+ 2990 3133
= 3134 1
+ 2971 3129
+ 64 3136
+ 2990 3132
+ 619 3138
= 3139 2998
= 3138 1
+ 2971 1738
+ 2970 3142
+ 2990 1743
+ 2989 3144
= 3145 3000
+ 2990 1
+ 1 2990
= 3147 3148
spec 15 2971 441
spec 3149 1738 3150
refl 3143
law 3152
subst 3146 3142 2972 3151 3153
+ 2990 3000
+ 2989 3147
= 3155 3156
* 579 1859
+ 3158 8
+ 3158 1
+ 5 3160
= 3159 3161
all 3162
spec 34 2971 441
spec 3163 2970 3164
spec 3157 1738 3165
subst 3141 3143 2973 3154 3166
refl 3137
law 3168
subst 3140 3136 2973 3167 3169
+ 2990 2998
+ 619 3147
= 3171 3172
spec 3163 64 3164
spec 3173 3129 3174
subst 3135 3137 2974 3170 3175
* 2949 1
+ 1738 3177
+ 2971 3178
+ 2990 2960
= 3180 3147
= 2960 1
+ 64 2970
+ 1738 3183
+ 619 2989
+ 1743 3185
= 3186 1
+ 1738 2970
+ 64 3188
+ 1743 2989
+ 619 3190
= 3191 2998
spec 1746 2970 1747
refl 3189
law 3194
subst 3192 3188 3129 3193 3195
+ 1743 2998
= 3197 3016
spec 3008 64 3009
spec 3198 2970 3199
subst 3187 3189 3130 3196 3200
= 2960 1744
= 2959 1
* 2979 1
* 2981 5
= 3205 1
+ 59 3039
+ 69 3041
= 3208 1
+ 64 3039
+ 619 3041
= 3211 2998
refl 3210
law 3213
subst 3212 3039 2970 3057 3214
+ 1 3041
= 3208 3216
refl 3207
law 3218
subst 3217 59 64 625 3219
subst 3209 3210 3183 3215 3220
spec 3101 1 3107
subst 3206 3207 3183 3221 3222
= 2959 64
refl 3177
law 3225
subst 3224 2949 2979 3122 3226
subst 3203 3204 3183 3223 3227
refl 3178
law 3229
subst 3202 3177 3183 3228 3230
subst 3182 3184 3130 3201 3231
refl 3179
law 3233
subst 3181 3178 3130 3232 3234
+ 1 2960
= 2961 3236
+ 1670 3178
refl 3238
law 3239
subst 3237 1670 2971 3051 3240
subst 2969 3179 3131 3235 3241
subst 2969 3131 2974 3176 3242
subst 2969 2974 2975 3128 3243
subst 2963 107 17 2968 3244
subst 2948 2949 121 2958 3245
mp 2943 2944 3246
intro 3247
mp 2940 441 3248
intro 3249
gen 3250
mp 110 441 3251
intro 3252
dne 3253
mp 2936 441 3254
intro 3255
gen 3256
mp 125 441 3257
intro 3258
dne 3259
intro 3260
intro 3261
gen 3262
gen 3263
gen 3264
gen 3265
mp 152 2932 3266
intro 3267
+ 579 106
+ 3269 1
= 3270 127
imp 3271 83
all 3272
imp 3273 83
+ 706 121
+ 3275 1
= 3276 3269
imp 3277 83
all 3278
imp 3279 83
+ 3269 8
= 3281 127
spec 3278 8 441
+ 3275 18
= 3284 2514
+ 2951 1
= 3284 3286
= 3284 1
+ 106 579
+ 5 3289
+ 1 3290
+ 2949 107
+ 2951 2524
= 1 3293
= 3293 1
+ 2979 2514
+ 2981 2982
= 3297 1
+ 1 3289
+ 5 3299
spec 2799 1 2800
spec 32 3289 3301
+ 579 2514
+ 5 3303
+ 706 2982
+ 17 3305
= 3306 25
= 3305 1
+ 1 3269
+ 5 3275
= 3310 8
spec 3120 106 3121
refl 3309
law 3313
subst 3311 3269 3289 3312 3314
+ 706 8
+ 5 921
= 3316 3317
+ 1859 8
+ 1859 1
+ 5 3320
= 3319 3321
all 3322
spec 34 579 441
spec 3323 1 3324
spec 3318 106 3325
subst 3308 3309 3299 3315 3326
refl 3304
law 3328
subst 3307 3303 3299 3327 3329
+ 2981 1
+ 17 921
= 3331 3332
+ 129 1
= 3334 2796
all 3335
spec 23 5 441
spec 3336 579 3337
spec 3333 2514 3338
subst 3298 3304 3300 3330 3339
subst 3298 3300 3291 3302 3340
+ 2979 107
+ 2981 2524
= 3343 3331
refl 3342
law 3345
subst 3344 107 2514 2527 3346
+ 1 2524
= 3293 3348
refl 3292
law 3350
subst 3349 2949 2979 3122 3351
subst 3295 3342 3296 3347 3352
subst 3295 3296 3291 3341 3353
subst 3294 3292 3291 3354 3351
+ 3289 13
+ 121 706
+ 5 17
+ 3357 3358
= 3359 1
+ 1 2979
+ 106 3361
+ 5 2981
+ 121 3363
= 3364 1
+ 106 2979
+ 1 3366
+ 121 2981
+ 5 3368
= 3369 8
+ 121 25
+ 17 122
= 3371 3372
spec 2537 5 2538
spec 3373 579 3374
refl 3367
law 3376
subst 3370 3366 3290 3375 3377
+ 121 8
+ 5 122
= 3379 3380
spec 2537 1 2538
spec 3381 2979 3382
subst 3365 3367 3291 3378 3383
+ 579 13
+ 106 3385
+ 706 3358
+ 121 3387
= 3388 122
= 3387 1
+ 1 2949
+ 5 2951
= 3392 8
refl 3391
law 3394
subst 3393 2949 2979 3122 3395
spec 3318 5 3325
subst 3390 3391 3361 3396 3397
refl 3386
law 3399
subst 3389 3385 3361 3398 3400
+ 3357 1
+ 121 921
= 3402 3403
+ 2949 1
= 3405 2534
all 3406
spec 23 106 441
spec 3407 579 3408
spec 3404 13 3409
subst 3360 3386 3362 3401 3410
subst 3360 3362 3291 3384 3411
+ 3289 8
+ 3357 18
= 3414 3402
refl 3413
law 3416
subst 3415 8 13 2758 3417
+ 1 18
= 3284 3419
refl 3281
law 3421
subst 3420 3269 3289 3312 3422
subst 3288 3413 3356 3418 3423
subst 3288 3356 3291 3412 3424
subst 3288 3291 3292 3355 3425
subst 3287 107 17 2968 3426
subst 3285 2949 121 2958 3427
mp 3282 3283 3428
intro 3429
mp 3280 441 3430
intro 3431
gen 3432
mp 110 441 3433
intro 3434
dne 3435
mp 3274 441 3436
intro 3437
gen 3438
mp 125 441 3439
intro 3440
dne 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
gen 3447
mp 139 3268 3448
intro 3449
= 3379 17
spec 805 8 441
+ 579 18
= 3453 1
= 3453 13
= 1 121
+ 579 17
= 1 3457
refl 2524
law 3459
subst 3458 2524 106 441 3460
refl 106
law 3462
subst 3456 106 2524 3461 3463
+ 1 2982
+ 2524 1
+ 3457 5
= 1 3467
= 3467 1
+ 2982 1
+ 17 579
+ 3471 5
= 3472 1
+ 5 1928
spec 32 121 3301
+ 17 2949
= 3476 25
+ 1 579
= 803 3478
spec 15 121 441
spec 3479 1 3480
refl 3380
law 3482
subst 3477 122 1928 3481 3483
+ 3471 1
+ 17 803
= 3485 3486
spec 3336 121 3337
spec 3487 1 3488
subst 3473 3380 3474 3484 3489
subst 3473 3474 3465 3475 3490
= 3467 13
spec 3479 5 3480
refl 3466
law 3494
subst 3492 2524 2982 3493 3495
subst 3469 3470 3465 3491 3496
subst 3468 3466 3465 3497 3495
+ 121 13
+ 579 3358
= 3500 1
+ 5 3457
= 3502 8
refl 3348
law 3504
subst 3503 2524 2982 3493 3505
all 3318
spec 34 121 441
spec 3507 1 3508
spec 2536 5 3509
subst 3501 3348 3465 3506 3510
= 3453 803
refl 3379
law 3513
subst 3512 8 13 2758 3514
subst 3454 3499 3465 3511 3515
subst 3454 3465 3466 3498 3516
subst 3455 2524 106 3464 3517
subst 3454 107 17 2968 3518
mp 3451 3452 3519
intro 3520
mp 807 441 3521
intro 3522
gen 3523
mp 110 441 3524
intro 3525
dne 3526
mp 1336 441 3527
intro 3528
gen 3529
mp 110 441 3530
intro 3531
dne 3532
intro 3533
intro 3534
gen 3535
gen 3536
gen 3537
mp 120 3450 3538
intro 3539
= 1575 1
spec 100 0 441
= 2578 1
subst 3543 5 1 441 2744
mp 3541 3542 3544
intro 3545
intro 3546
gen 3547
gen 3548
mp 105 3540 3549
intro 3550
= 1567 178
spec 94 51 441
= 1 6
subst 3554 178 207 1597 2700
subst 1572 207 178 3555 1569
mp 3552 3553 3556
intro 3557
gen 3558
mp 97 3551 3559
intro 3560
spec 89 1 441
spec 3 1 441
mp 3 3562 3563
intro 3564
gen 3565
mp 92 3561 3566
intro 3567
= 1573 1
spec 84 0 441
mp 3569 3570 1579
intro 3571
gen 3572
mp 87 3568 3573
intro 3574
+ 106 17
* 3576 5
= 3577 1
* 1 18
* 5 3576
= 3580 1
+ 622 64
+ 1738 619
= 3583 1
+ 70 64
+ 142 619
= 3586 1233
spec 66 1 441
spec 65 5 3588
refl 3585
law 3590
subst 3587 64 59 3589 3591
+ 1 619
= 3583 3593
spec 65 17 3588
refl 3582
law 3596
subst 3594 622 70 3595 3597
subst 3584 3585 77 3592 3598
* 5 107
+ 1738 59
= 3600 3601
spec 73 17 2283
spec 3602 5 3603
subst 3581 3582 77 3599 3604
* 3576 1
* 1 3576
= 3606 3607
spec 66 18 441
spec 3608 1 3609
subst 3578 3579 77 3605 3610
gen 3611
gen 3612
gen 3613
mp 81 3575 3614
intro 3615
* 17 2724
* 17 178
+ 69 3618
= 3617 3619
imp 72 3620
all 3621
* 5 1573
* 5 0
+ 59 3624
= 3623 3625
ind 72
* 17 1575
= 3628 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3632 3633
= 1 1285
mul0 5
law 3636
refl 3624
law 3638
subst 3635 3624 0 3637 3639
refl 3631
law 3641
subst 3634 0 3624 3640 3642
= 1 3632
add0 59
law 3645
subst 3644 3631 59 3646 3642
subst 3630 3631 3625 3643 3647
= 3628 70
refl 3623
law 3650
subst 3649 1573 1 1579 3651
subst 3629 59 3625 3648 3652
mp 3626 3627 3653
* 106 2738
= 3655 1
* 17 9
s 18
* 106 3658
= 3659 1
+ 68 17
* 106 18
+ 3662 106
= 3663 1
+ 71 17
+ 730 142
+ 3666 106
= 3667 1
+ 70 17
+ 69 3669
+ 142 106
+ 730 3671
= 3672 731
* 106 6
= 1 3674
mulS 17 1
law 3676
refl 3618
law 3678
subst 3675 3618 3669 3677 3679
refl 3670
law 3681
subst 3673 3669 3618 3680 3682
+ 3666 1
+ 730 1233
= 3684 3685
+ 740 5
+ 3687 1
+ 740 8
= 3688 3689
all 3690
spec 23 69 441
spec 3691 70 3692
spec 3686 17 3693
subst 3668 3670 3619 3683 3694
= 3663 2514
refl 3661
law 3697
subst 3696 68 71 441 3698
subst 3664 3665 3619 3695 3699
mulS 17 8
law 3701
subst 3660 3661 3619 3700 3702
= 3655 475
addS 5 1
law 3705
refl 3617
law 3707
subst 3704 2724 9 3706 3708
subst 3656 3657 3619 3703 3709
intro 3710
gen 3711
mp 3622 3654 3712
gen 3713
gen 3714
mp 75 3616 3715
intro 3716
* 5 178
* 178 5
= 3718 3719
imp 65 3720
all 3721
* 1 0
= 3723 48
ind 65
= 3624 1
subst 1391 48 0 1389 1393
mul0 1
law 3728
subst 3726 0 48 3727 3729
mp 3724 3725 3730
* 17 6
= 3732 1
+ 59 5
+ 69 17
= 3735 1
+ 64 5
* 6 17
= 1 3738
spec 62 1 441
spec 61 5 3740
refl 3719
law 3742
subst 3739 3719 3737 3741 3743
= 3735 42
refl 3734
law 3746
subst 3745 59 64 441 3747
subst 3736 3737 3719 3744 3748
mulS 5 1
law 3750
subst 3733 3734 3719 3749 3751
intro 3752
gen 3753
mp 3722 3731 3754
gen 3755
mp 67 3717 3756
intro 3757
* 6 178
+ 3718 178
= 3759 3760
imp 61 3761
all 3762
* 178 0
+ 3723 0
= 3764 3765
ind 61
* 6 0
= 3768 1
+ 3624 0
= 1 3770
add0 3723
law 3772
refl 3765
law 3774
subst 3771 3765 3723 3773 3775
= 1 3624
refl 3723
law 3778
subst 3777 3723 0 3729 3779
subst 605 3723 3765 3776 3780
mul0 178
law 3782
subst 3769 0 3765 3781 3783
mp 3766 3767 3784
* 153 6
= 3786 1
+ 58 6
* 153 5
+ 3789 153
= 3790 1
+ 60 6
+ 69 5
+ 3793 153
= 3794 1
+ 60 5
s 3796
+ 3793 17
s 3798
= 3799 1
+ 3734 1
s 3801
+ 3735 5
s 3803
= 3804 1
+ 3734 178
+ 3735 6
= 3807 2726
= 1 3732
refl 3718
law 3810
subst 3809 3718 3734 3751 3811
refl 3806
law 3813
subst 3808 3734 3718 3812 3814
= 1 3807
addS 3734 1
law 3817
subst 3816 3806 3802 3818 3814
subst 3805 3806 3760 3815 3819
= 3799 178
+ 3793 1
+ 3633 5
= 3822 3823
+ 730 5
+ 3825 1
+ 731 5
= 3826 3827
all 3828
spec 29 59 441
spec 3829 1 3830
spec 3824 5 3831
refl 3797
law 3833
subst 3821 3796 3801 3832 3834
subst 3800 3802 3760 3820 3835
addS 60 5
law 3837
subst 3795 3797 3760 3836 3838
= 3790 2730
refl 3788
law 3841
subst 3840 58 60 441 3842
subst 3791 3792 3760 3839 3843
mulS 6 1
law 3845
subst 3787 3788 3760 3844 3846
intro 3847
gen 3848
mp 3763 3785 3849
gen 3850
mp 63 3758 3851
intro 3852
* 51 178
= 3854 178
imp 56 3855
all 3856
* 51 0
= 3858 0
ind 56
mul0 51
law 3861
mp 3859 3860 3862
* 51 6
= 3864 1
+ 55 51
+ 1525 51
= 3867 1
+ 55 0
s 3869
+ 1525 0
s 3871
= 3872 1
subst 1589 55 1 441 1592
= 3872 178
add0 55
law 3876
refl 3870
law 3878
subst 3875 3869 55 3877 3879
subst 3873 1556 178 3874 3880
addS 55 0
law 3882
subst 3868 3870 178 3881 3883
mulS 51 1
law 3885
subst 3865 3866 178 3884 3886
intro 3887
gen 3888
mp 3857 3863 3889
mp 57 3853 3890
intro 3891
= 1340 1
+ 3723 1
+ 3624 5
= 3895 1
= 3895 13
refl 3894
law 3898
subst 3897 3723 0 3729 3899
subst 3896 2 1 3563 3900
mulS 1 0
law 3902
subst 3893 3894 1 3901 3903
gen 3904
mp 54 3892 3905
intro 3906
* 0 178
= 3908 0
imp 49 3909
all 3910
= 201 0
ind 49
mp 3912 3913 2458
* 0 6
= 3915 1
+ 48 0
+ 1390 0
= 3918 1
add0 48
law 3920
subst 3919 48 0 441 3921
mulS 0 1
law 3923
subst 3916 3917 0 3922 3924
intro 3925
gen 3926
mp 3911 3914 3927
mp 50 3907 3928
intro 3929
= 107 25
= 106 17
imp 3931 3932
= 122 8
= 121 5
imp 3934 3935
all 3936
spec 40 17 441
spec 3937 5 3938
spec 3933 1 3939
= 129 1
= 2838 1
spec 14 5 1568
subst 3942 13 8 3943 441
subst 3941 42 8 3944 2881
mp 36 3940 3945
intro 3946
gen 3947
gen 3948
gen 3949
mp 47 3930 3950
intro 3951
+ 17 178
= 3953 2724
imp 3954 37
imp 38 3955
all 3956
= 1575 1573
imp 3958 98
ind 38
subst 3543 1573 1 1579 441
subst 671 1575 1 3961 2747
intro 3962
mp 3959 3960 3963
= 2833 9
inj 25 8
law 3966
+ 106 6
= 3968 1
subst 3969 2724 9 3706 441
= 1 3968
addS 17 1
law 3972
refl 3953
law 3974
subst 3971 3953 2833 3973 3975
subst 2836 3953 9 3970 3976
mp 3965 3967 3977
mp 36 441 3978
intro 3979
intro 3980
gen 3981
mp 3957 3964 3982
gen 3983
gen 3984
mp 41 3952 3985
intro 3986
+ 106 18
= 3988 1
+ 3576 5
= 3990 1
+ 3358 1
+ 17 106
+ 3993 1
+ 17 107
= 3994 3995
spec 3336 17 3337
spec 3996 1 3997
= 3990 13
spec 2849 5 2850
refl 19
law 4001
subst 3999 18 3358 4000 4002
subst 3991 3992 31 3998 4003
= 1 3990
+ 3576 1
+ 106 25
= 4006 4007
= 3466 3379
all 4009
spec 23 17 441
spec 4010 5 4011
spec 4008 1 4012
subst 4005 19 20 4013 4002
subst 3989 19 31 4004 4014
gen 4015
gen 4016
gen 4017
mp 35 3987 4018
intro 4019
+ 17 13
+ 129 17
= 1 4022
spec 4010 1 4011
spec 3335 5 4024
refl 26
law 4026
subst 4023 26 4021 4025 4027
= 3988 107
refl 20
law 4030
subst 4029 8 13 2758 4031
subst 3989 4021 26 4028 4032
subst 3991 20 26 4033 4013
gen 4034
gen 4035
gen 4036
mp 30 4020 4037
intro 4038
+ 18 178
+ 17 2724
= 4040 4041
imp 21 4042
all 4043
+ 8 0
+ 5 1573
= 4045 4046
ind 21
+ 18 0
= 4049 1
= 18 25
= 1 1575
refl 1573
law 4053
subst 4052 1573 1 1579 4054
refl 8
law 4056
subst 4051 1 1573 4055 4057
add0 8
law 4059
subst 4050 8 4046 4058 4060
mp 4047 4048 4061
+ 3576 6
= 4063 1
s 19
s 3990
= 4066 1
s 20
s 3988
= 4069 1
+ 17 9
+ 106 3658
= 4072 107
= 1 2738
subst 4074 2724 9 3706 2806
refl 4071
law 4076
subst 4073 9 2724 4075 4077
= 1 4072
addS 17 8
law 4080
subst 4079 4071 4068 4081 4077
subst 4070 4071 4041 4078 4082
= 4066 178
refl 4065
law 4085
subst 4084 19 20 441 4086
subst 4067 4068 4041 4083 4087
addS 18 1
law 4089
subst 4064 4065 4041 4088 4090
intro 4091
gen 4092
mp 4044 4062 4093
gen 4094
gen 4095
mp 24 4039 4096
intro 4097
+ 178 5
= 2724 4099
imp 14 4100
all 4101
= 1573 2
ind 14
+ 0 5
= 1 4105
refl 2
law 4107
subst 4106 2 1 3563 4108
subst 3541 1 2 4109 1579
mp 4103 4104 4110
= 3658 1
s 13
+ 6 17
= 1 4114
spec 11 1 441
spec 10 5 4116
refl 4099
law 4118
subst 4115 4099 4113 4117 4119
= 3658 178
refl 9
law 4122
subst 4121 8 13 441 4123
subst 4112 4113 4099 4120 4124
subst 2739 9 4099 4125 3706
intro 4126
gen 4127
mp 4102 4111 4128
gen 4129
mp 16 4098 4130
intro 4131
+ 6 178
s 2724
= 4133 4134
imp 10 4135
all 4136
+ 178 0
= 4138 1574
ind 10
+ 6 0
= 4141 1
subst 2677 1 1573 4055 2700
add0 178
law 4144
subst 4142 178 1574 4143 4145
mp 4139 4140 4146
+ 153 6
= 4148 1
s 7
s 2740
= 4151 1
s 9
s 3658
= 4154 178
refl 4153
law 4156
subst 4155 9 2724 4075 4157
= 4151 178
refl 4150
law 4160
subst 4159 7 9 441 4161
subst 4152 4153 4134 4158 4162
addS 6 1
law 4164
subst 4149 4150 4134 4163 4165
intro 4166
gen 4167
mp 4137 4147 4168
gen 4169
mp 12 4132 4170
intro 4171
+ 0 178
= 4173 178
imp 3 4174
all 4175
= 2453 0
ind 3
mp 4177 4178 2455
+ 0 6
= 4180 1
s 2
s 4105
= 4183 178
refl 4182
law 4185
subst 4184 2 1 441 4186
addS 0 1
law 4188
subst 4181 4182 178 4187 4189
intro 4190
gen 4191
mp 4176 4179 4192
mp 4 4172 4193"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
