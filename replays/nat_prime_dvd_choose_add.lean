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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
v n2
s 27
+ 28 3
= 29 5
imp 30 7
all 31
imp 32 7
s 11
+ 34 3
= 35 5
imp 36 7
all 37
imp 38 7
+ 5 3
+ 27 11
= 40 41
imp 42 7
all 43
imp 44 7
+ 5 27
s 46
+ 47 3
= 48 5
imp 49 7
all 50
imp 51 7
= 3 0
imp 52 53
= 40 46
imp 55 7
all 56
imp 57 7
v n6
+ 59 5
v n5
+ 59 61
= 60 62
* 1 11
s 64
= 4 65
imp 66 7
all 67
imp 68 7
* 3 65
+ 70 1
= 27 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 69 76
imp 77 7
v n11
v n10
+ 79 80
= 29 81
imp 82 7
all 83
imp 84 7
* 28 5
s 86
= 35 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 11
= 13 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
* 28 11
s 101
+ 102 3
s 28
* 104 5
s 105
= 103 106
imp 107 7
all 108
imp 109 7
* 3 106
+ 111 101
= 13 112
imp 113 7
all 114
imp 115 7
imp 116 7
imp 110 117
imp 118 7
imp 100 119
imp 85 120
all 121
all 122
s 61
+ 124 3
v n9
v n8
+ 126 127
s 128
* 129 11
s 130
= 125 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 61
= 27 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 123 145
imp 146 7
imp 147 7
imp 78 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
= 29 79
imp 157 7
all 158
imp 159 7
imp 160 120
all 161
all 162
s 13
+ 164 3
s 126
* 166 11
s 167
= 165 168
imp 169 7
all 170
imp 171 7
* 3 168
+ 173 13
= 27 174
imp 175 7
all 176
imp 177 7
imp 178 7
imp 172 179
imp 180 7
imp 181 7
imp 163 182
imp 183 7
imp 184 7
imp 78 185
imp 186 7
imp 187 7
all 188
imp 189 7
imp 190 7
all 191
imp 192 7
= 29 127
imp 194 7
all 195
imp 196 7
imp 197 120
all 198
all 199
s 5
+ 201 3
s 59
* 203 11
s 204
= 202 205
imp 206 7
all 207
imp 208 7
* 3 205
+ 210 5
= 27 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 209 216
imp 217 7
imp 218 7
imp 200 219
imp 220 7
imp 221 7
imp 78 222
imp 223 7
imp 224 7
all 225
imp 226 7
imp 227 7
all 228
imp 229 7
* 12 13
= 231 27
imp 232 7
imp 230 233
imp 234 7
imp 235 7
imp 193 236
imp 237 7
imp 238 7
imp 156 239
imp 240 7
imp 241 7
imp 63 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 250 7
all 251
imp 252 7
imp 253 7
all 254
imp 255 7
imp 58 256
imp 257 7
imp 54 258
imp 259 7
* 13 3
= 261 11
imp 262 7
all 263
imp 264 7
imp 260 265
all 266
imp 45 267
imp 39 268
imp 33 269
imp 26 270
all 271
all 272
all 273"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
* 183 5
s 282
+ 283 1
s 183
* 285 127
s 286
= 284 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 282
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
imp 281 300
imp 266 301
all 302
all 303
imp 262 89
imp 304 305
imp 306 89
imp 307 89
imp 262 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
+ 51 1
= 317 6
imp 318 89
all 319
imp 320 89
all 321
= 317 17
imp 323 89
all 324
imp 325 89
= 317 5
imp 327 89
all 328
imp 329 89
= 317 69
imp 331 89
all 332
imp 333 89
imp 330 334
imp 326 335
all 336
all 337
* 127 1
= 339 17
imp 340 89
all 341
imp 342 89
= 339 69
imp 344 89
all 345
imp 346 89
imp 343 347
all 348
all 349
all 350
imp 188 123
all 352
all 353
= 25 69
imp 355 89
all 356
imp 357 89
imp 330 358
all 359
all 360
= 8 127
imp 362 89
all 363
imp 364 89
= 59 17
imp 366 89
all 367
imp 368 89
imp 365 369
imp 330 370
all 371
imp 136 89
imp 372 373
imp 374 89
imp 375 89
imp 330 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
s 127
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 17
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
* 268 1
+ 403 5
= 404 142
imp 405 89
all 406
imp 407 89
imp 408 89
imp 272 409
imp 410 89
imp 411 281
all 412
all 413
all 414
all 415
imp 281 89
all 417
imp 418 89
all 419
all 420
all 421
imp 330 212
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 330 431
all 432
* 127 17
* 434 59
* 163 70
= 435 436
all 437
all 438
all 439
all 440
= 317 142
imp 442 89
all 443
imp 444 89
= 8 142
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 330 455
all 456
= 25 127
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 183 450
s 466
* 467 5
* 384 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 127
imp 499 89
all 500
imp 501 89
imp 219 502
imp 330 503
all 504
= 7 127
imp 506 89
all 507
imp 508 89
* 6 142
s 510
* 511 1
* 384 142
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 326 526
all 527
all 528
s 389
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 384
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 184 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 317 127
imp 576 89
all 577
imp 578 89
= 59 142
imp 580 89
all 581
imp 582 89
imp 365 583
imp 330 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 184 450
imp 594 89
all 595
imp 596 89
v n6
* 183 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 127 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 365 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 281 449
all 639
all 640
all 641
all 642
imp 215 465
all 644
all 645
s 142
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 384
imp 669 89
all 670
imp 671 89
+ 389 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 390 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 388 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 281 411
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 372 744
imp 330 745
all 746
all 747
all 748
all 749
+ 384 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 598
imp 766 89
all 767
imp 768 89
* 183 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 281
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 301
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 262 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 301
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 262 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
imp 231 89
all 905
imp 906 89
imp 907 206
all 908
imp 369 369
imp 102 910
all 911
imp 912 89
imp 92 913
imp 914 89
imp 915 89
imp 102 916
imp 917 89
all 918
+ 69 1
= 920 127
imp 921 89
imp 509 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 330 930
all 931
all 932
= 17 0
= 1 127
imp 934 935
+ 339 5
= 937 142
imp 938 89
all 939
imp 940 89
imp 941 89
imp 509 942
imp 943 89
imp 579 944
imp 945 89
imp 936 946
imp 947 89
imp 924 948
all 949
all 950
all 951
all 952
= 5 0
= 1 17
imp 954 955
+ 70 5
= 957 127
imp 958 89
all 959
imp 960 89
imp 961 89
imp 465 962
imp 963 89
imp 326 964
imp 965 89
imp 956 966
imp 967 89
imp 968 89
all 969
imp 970 89
all 971
all 972
imp 502 369
imp 583 974
all 975
imp 976 89
imp 369 977
imp 978 89
imp 979 89
imp 502 980
imp 981 89
imp 583 369
imp 502 983
all 984
imp 985 89
imp 502 986
imp 987 89
imp 988 89
imp 369 989
imp 990 89
imp 982 991
all 992
all 993
all 994
= 339 18
imp 996 89
all 997
imp 998 89
= 339 5
imp 1000 89
all 1001
imp 1002 89
imp 999 1003
imp 343 1004
all 1005
all 1006
all 1007
imp 999 343
imp 1003 1009
all 1010
all 1011
all 1012
+ 17 163
+ 0 339
= 1014 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 70 5
imp 1023 89
all 1024
imp 1025 89
imp 1022 1026
all 1027
all 1028
* 450 5
+ 142 1030
* 450 1
+ 127 1032
= 1031 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
+ 127 1030
+ 17 1032
= 1041 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
= 1031 1042
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1049 1056
imp 1040 1057
all 1058
all 1059
all 1060
all 1061
* 142 5
+ 127 1063
* 142 1
+ 17 1065
= 1064 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
+ 17 1063
+ 127 1065
= 1074 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1073 1082
all 1083
all 1084
all 1085
= 1065 127
imp 1087 89
all 1088
imp 1089 89
imp 1073 1049
imp 1090 1091
all 1092
all 1093
all 1094
all 1095
imp 1026 1022
all 1097
all 1098
imp 454 369
imp 583 1100
all 1101
imp 1102 89
imp 583 1103
imp 1104 89
imp 1105 89
imp 502 1106
imp 1107 89
imp 502 1100
all 1109
imp 1110 89
imp 583 1111
imp 1112 89
imp 1113 89
imp 369 1114
imp 1115 89
imp 1108 1116
imp 1040 1117
all 1118
all 1119
all 1120
all 1121
imp 934 954
= 7 142
imp 1124 89
all 1125
imp 1126 89
+ 434 1
= 1128 142
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 579 1135
imp 1136 89
imp 1123 1137
imp 1138 89
imp 924 1139
all 1140
all 1141
all 1142
all 1143
imp 954 206
imp 326 927
imp 1146 89
imp 1145 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
all 1152
all 1153
= 751 450
imp 1155 89
all 1156
imp 1157 89
* 142 127
+ 1159 17
= 1160 450
imp 1161 89
imp 1158 1162
imp 1163 89
= 7 450
imp 1165 89
all 1166
imp 1167 89
+ 1063 1
= 1169 450
imp 1170 89
imp 1168 1171
imp 1172 89
= 127 5
= 17 1
imp 1175 89
imp 1174 1176
imp 1177 89
imp 1173 1178
imp 1164 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
imp 948 924
imp 1139 1187
imp 579 1188
all 1189
all 1190
all 1191
all 1192
imp 948 921
imp 1139 1194
all 1195
all 1196
all 1197
all 1198
+ 142 339
= 1014 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 968 1207
all 1208
all 1209
all 1210
= 127 0
= 5 17
imp 1212 1213
= 184 142
imp 1215 89
all 1216
imp 1217 89
+ 1065 17
= 1219 127
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 445 1226
imp 1227 89
imp 1214 1228
imp 1229 89
imp 454 983
all 1231
imp 1232 89
imp 502 1233
imp 1234 89
imp 1235 89
imp 583 1236
imp 1237 89
imp 1116 1238
imp 1230 1239
all 1240
all 1241
all 1242
all 1243
imp 982 89
all 1245
imp 1246 89
imp 461 1247
all 1248
all 1249
all 1250
all 1247
all 1252
imp 1026 1003
imp 343 1254
all 1255
all 1256
all 1257
* 434 1
= 1259 163
imp 1260 89
all 1261
imp 1262 89
imp 1026 1263
all 1264
all 1265
all 1266
imp 934 89
imp 1263 1026
imp 1268 1269
all 1270
all 1271
all 1272
= 339 450
imp 1274 89
all 1275
imp 1276 89
= 339 142
imp 1278 89
all 1279
imp 1280 89
= 59 598
imp 1282 89
all 1283
imp 1284 89
imp 454 583
imp 1285 1286
all 1287
imp 1288 89
imp 1281 1289
imp 1290 89
imp 1291 89
imp 1277 1292
imp 1293 89
* 17 450
= 59 1295
imp 1296 89
all 1297
imp 1298 89
* 17 142
= 59 1300
imp 1301 89
all 1302
imp 1303 89
* 17 127
= 59 1305
imp 1306 89
all 1307
imp 1308 89
imp 1304 1309
imp 1299 1310
imp 1294 1311
all 1312
all 1313
all 1314
all 1315
all 1316
imp 119 1026
all 1318
all 1319
= 1 51
imp 369 1321
imp 502 1322
all 1323
= 55 17
imp 1325 89
all 1326
imp 1327 89
= 59 51
imp 1329 89
all 1330
imp 1331 89
imp 369 1332
imp 502 1333
all 1334
imp 1335 89
imp 97 1336
imp 1337 89
imp 1338 89
imp 1328 1339
imp 1340 89
imp 1324 1341
all 1342
all 1343
imp 502 1321
imp 369 1345
all 1346
= 59 434
imp 1348 89
all 1349
imp 1350 89
imp 1351 502
imp 502 1351
imp 1353 89
imp 1352 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
imp 207 123
imp 1026 1361
all 1362
all 1363
= 48 5
imp 1365 89
all 1366
imp 1367 89
imp 1368 206
all 1369
imp 369 119
imp 1026 1371
all 1372
all 1373
imp 1332 1321
all 1375
= 247 5
imp 1377 89
all 1378
imp 1379 89
imp 1321 89
= 1 5
imp 1381 1382
imp 369 1383
all 1384
imp 1385 89
imp 1380 1386
imp 1387 89
imp 1332 89
imp 1388 1389
all 1390
= 751 249
imp 1392 89
all 1393
imp 1394 89
+ 254 127
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 89
imp 304 1404
imp 1405 89
imp 1406 89
imp 262 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 1321
all 1416
= 751 872
imp 1418 89
all 1419
imp 1420 89
+ 877 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 866 1430
imp 1431 89
imp 1432 89
imp 262 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 184 605
imp 1442 89
all 1443
imp 1444 89
imp 1445 301
all 1446
all 1447
* 649 5
s 1449
= 751 1450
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
imp 262 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
* 183 1
= 5 1476
imp 1477 89
imp 1475 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1441 1483
all 1484
all 1485
imp 583 1321
imp 369 1487
all 1488
imp 1351 369
imp 369 1351
imp 1491 89
imp 1490 1492
imp 1493 89
imp 1489 1494
all 1495
all 1496
all 1497
imp 1003 132
imp 858 1499
all 1500
all 1501
imp 1388 1502
all 1503
= 648 1450
imp 1505 89
all 1506
imp 1507 89
+ 1455 142
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1448 1517
imp 1518 89
imp 1519 89
imp 262 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1475 119
imp 1528 1529
all 1530
all 1531
all 1532
s 605
+ 1534 1
= 1535 598
imp 1536 89
all 1537
imp 1538 89
= 142 0
imp 1539 1540
+ 598 1
= 1542 605
imp 1543 89
all 1544
imp 1545 89
+ 809 127
v n10
= 1547 1548
v n15
= 184 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 301
all 1555
all 1556
+ 649 1
v n13
s 1559
* 1560 5
s 1561
= 1558 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 450
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1557 1576
imp 1577 89
imp 1578 89
imp 262 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
v n14
= 184 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 301
all 1593
all 1594
v n12
s 1596
* 1597 5
s 1598
= 648 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 142
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1595 1613
imp 1614 89
imp 1615 89
imp 262 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 184 776
imp 1625 89
all 1626
imp 1627 89
imp 1628 301
all 1629
all 1630
* 859 5
s 1632
= 751 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 127
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1631 1647
imp 1648 89
imp 1649 89
imp 262 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
* 59 776
= 1659 17
imp 1660 89
imp 1658 1661
imp 1662 89
imp 1663 89
imp 1624 1664
imp 1665 89
imp 1666 89
imp 1587 1667
imp 1668 89
imp 1669 89
imp 1549 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1546 1684
imp 1685 89
imp 1541 1686
imp 1687 89
+ 450 127
= 1689 598
v n11
= 184 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 301
all 1696
all 1697
s 809
* 1699 5
s 1700
= 1558 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 450
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1698 1715
imp 1716 89
imp 1717 89
imp 262 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
= 184 1548
imp 1727 89
all 1728
imp 1729 89
imp 1730 301
all 1731
all 1732
s 776
* 1734 5
s 1735
= 648 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 142
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1733 1750
imp 1751 89
imp 1752 89
imp 262 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
* 59 142
= 1762 17
imp 1658 1763
imp 1761 1764
imp 1726 1765
imp 1690 1766
imp 1688 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
imp 858 1026
imp 326 1776
all 1777
all 1778
+ 776 598
= 184 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 301
all 1785
all 1786
+ 598 142
s 1788
* 1789 5
s 1790
= 751 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 127
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1787 1805
imp 1806 89
imp 1807 89
imp 262 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 1003
all 1817
all 1818
imp 858 1819
all 1820
all 1821
= 648 1633
imp 1823 89
all 1824
imp 1825 89
+ 1638 142
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 89
imp 1631 1835
imp 1836 89
imp 1837 89
imp 262 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1475 1026
imp 1846 1847
all 1848
all 1849
imp 123 1850
all 1851
all 1852
imp 858 1003
all 1854
imp 123 1855
imp 326 1856
all 1857
all 1858
= 247 450
imp 1860 89
all 1861
imp 1862 89
= 1 450
imp 1381 1864
imp 1285 1865
all 1866
imp 1867 89
imp 1863 1868
imp 1869 89
= 648 450
imp 1871 89
all 1872
imp 1873 89
+ 450 1
= 1875 17
imp 1876 89
all 1877
imp 1878 89
+ 127 17
= 1880 5
imp 1218 206
= 143 17
imp 1883 89
all 1884
imp 1885 89
+ 605 127
= 1887 450
= 1558 1736
imp 1889 89
all 1890
imp 1891 89
+ 1741 450
= 17 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
imp 1733 1901
imp 1902 89
imp 1903 89
imp 262 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
= 184 1596
imp 1913 89
all 1914
imp 1915 89
imp 1916 301
all 1917
all 1918
s 1548
* 1920 5
s 1921
= 648 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 142
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 89
imp 1919 1936
imp 1937 89
imp 1938 89
imp 262 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1763 89
imp 1658 1948
imp 1949 89
imp 1950 89
imp 1947 1951
imp 1952 89
imp 1953 89
imp 1912 1954
imp 1955 89
imp 1956 89
imp 1888 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1886 1971
imp 1972 89
imp 1882 1973
imp 1974 89
= 1032 5
imp 1976 89
all 1977
imp 1978 89
imp 1975 1979
imp 1881 1980
imp 1879 1981
imp 1158 1982
imp 1874 1983
imp 1870 1984
all 1985
all 1986
all 1987
all 1988
all 1989
s 1880
+ 1991 1
= 1992 127
imp 1993 89
all 1994
imp 1995 89
imp 1996 206
= 128 1880
imp 1998 89
all 1999
imp 2000 89
+ 598 127
+ 598 450
= 2002 2003
+ 1691 1548
= 184 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 301
all 2010
all 2011
+ 809 776
s 2013
* 2014 5
s 2015
= 1558 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 450
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2012 2030
imp 2031 89
imp 2032 89
imp 262 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 648 1701
imp 2042 89
all 2043
imp 2044 89
+ 1706 142
= 17 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 2053 89
imp 1698 2054
imp 2055 89
imp 2056 89
imp 262 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 1951
imp 2066 89
imp 2067 89
imp 2041 2068
imp 2069 89
imp 2070 89
imp 2004 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2001 2085
imp 2086 89
imp 1997 2087
imp 2088 89
= 18 18
= 143 1880
imp 2091 89
all 2092
imp 2093 89
= 751 142
imp 2095 89
all 2096
imp 2097 89
= 247 142
imp 2099 89
all 2100
imp 2101 89
= 1 142
imp 1381 2103
imp 454 2104
all 2105
imp 2106 89
imp 2102 2107
imp 2108 89
+ 142 127
= 1875 2110
imp 2111 89
all 2112
imp 2113 89
= 1880 1880
s 2110
+ 2116 1
= 2117 142
imp 2118 89
all 2119
imp 2120 89
imp 2121 206
= 143 2110
imp 2123 89
all 2124
imp 2125 89
+ 605 598
= 1887 2127
+ 1596 1691
= 184 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 301
all 2134
all 2135
+ 1548 809
s 2137
* 2138 5
s 2139
= 1558 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 450
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2136 2154
imp 2155 89
imp 2156 89
imp 262 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 1954
imp 2166 89
imp 2167 89
imp 2128 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2126 2182
imp 2183 89
imp 2122 2184
imp 2185 89
imp 2186 1979
imp 2115 2187
imp 2114 2188
imp 1158 2189
imp 1874 2190
imp 1870 2191
= 247 598
imp 2193 89
all 2194
imp 2195 89
= 59 605
imp 2197 89
all 2198
imp 2199 89
= 1 598
imp 1381 2201
imp 2200 2202
all 2203
imp 2204 89
imp 2196 2205
imp 2206 89
= 1558 598
imp 2208 89
all 2209
imp 2210 89
= 648 598
imp 2212 89
all 2213
imp 2214 89
= 1542 17
imp 2216 89
all 2217
imp 2218 89
= 2110 5
imp 597 206
+ 776 127
= 2222 450
= 184 1559
imp 2224 89
all 2225
imp 2226 89
imp 2227 301
all 2228
all 2229
s 1691
* 2231 5
s 2232
= 648 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 142
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2230 2247
imp 2248 89
imp 2249 89
imp 262 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 1951
imp 2259 89
imp 2260 89
imp 1912 2261
imp 2262 89
imp 2263 89
imp 2223 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 1879 2278
imp 2279 89
imp 2221 2280
imp 2281 89
* 598 1
= 2283 5
imp 2284 89
all 2285
imp 2286 89
imp 2282 2287
imp 2220 2288
imp 2219 2289
imp 2215 2290
imp 2211 2291
imp 2207 2292
all 2293
= 247 605
imp 2295 89
all 2296
imp 2297 89
= 59 776
imp 2299 89
all 2300
imp 2301 89
= 1 605
imp 1381 2303
imp 2302 2304
all 2305
imp 2306 89
imp 2298 2307
imp 2308 89
+ 859 1
= 2310 605
imp 2311 89
all 2312
imp 2313 89
= 751 605
imp 2315 89
all 2316
imp 2317 89
+ 605 1
= 2319 17
imp 2320 89
all 2321
imp 2322 89
+ 450 17
= 2324 5
imp 769 206
= 1547 450
imp 1624 1951
imp 2328 89
imp 2329 89
imp 1912 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2219 2347
imp 2348 89
imp 2326 2349
imp 2350 89
* 605 1
= 2352 5
imp 2353 89
all 2354
imp 2355 89
imp 2351 2356
imp 2325 2357
imp 2323 2358
imp 2318 2359
imp 2314 2360
imp 2309 2361
all 2362
all 2363
= 247 776
imp 2365 89
all 2366
imp 2367 89
= 59 809
imp 2369 89
all 2370
imp 2371 89
= 1 776
imp 1381 2373
imp 2372 2374
all 2375
imp 2376 89
imp 2368 2377
imp 2378 89
= 648 776
imp 2380 89
all 2381
imp 2382 89
= 751 776
imp 2384 89
all 2385
imp 2386 89
+ 776 1
= 2388 17
imp 2389 89
all 2390
imp 2391 89
* 776 1
= 2393 5
imp 2394 89
all 2395
imp 2396 89
imp 1975 2397
imp 1881 2398
imp 2392 2399
imp 2387 2400
imp 2383 2401
imp 2379 2402
all 2403
all 2404
all 2405
hyp
spec 1989 127 2407
spec 2406 17 2408
spec 2364 5 2409
spec 2294 18 2410
spec 2192 1 2411
mp 2109 2412 2407
mp 2098 2413 2407
mp 1218 2414 2407
mp 2094 2415 2407
refl 18
law 2417
mp 2090 2416 2418
mp 2089 2419 2407
intro 2420
gen 2421
intro 2422
intro 2423
intro 2424
intro 2425
gen 2426
gen 2427
gen 2428
intro 2429
imp 1475 89
all 2431
spec 903 5 2407
= 2283 17
imp 2434 89
all 2435
imp 2436 89
= 751 1736
imp 2438 89
all 2439
imp 2440 89
+ 1741 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 2449 89
imp 1733 2450
imp 2451 89
imp 2452 89
imp 262 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
spec 903 142 2407
= 2352 127
imp 2465 89
all 2466
imp 2467 89
= 2393 142
imp 2469 89
all 2470
imp 2471 89
= 2393 1063
imp 2473 89
all 2474
imp 2475 89
imp 2476 2472
imp 2472 2476
imp 2478 89
imp 2477 2479
imp 2372 1322
all 2481
* 450 17
= 59 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 454
imp 454 2487
imp 2489 89
imp 2488 2490
imp 2491 89
imp 1347 2492
* 598 17
= 59 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 1285
imp 1285 2498
imp 2500 89
imp 2499 2501
imp 2502 89
imp 1347 2503
all 2504
spec 1359 127 2407
spec 2505 1 2506
spec 2493 605 2507
* 809 1
= 2509 17
imp 2510 89
all 2511
imp 2512 89
= 1535 605
imp 2514 89
all 2515
imp 2516 89
spec 196 598 2407
+ 809 1
= 2519 605
imp 2520 89
all 2521
imp 2522 89
= 1535 809
imp 2524 89
all 2525
imp 2526 89
+ 1734 1
= 2528 1548
imp 2529 89
all 2530
imp 2531 89
+ 1548 1
= 2533 5
imp 2534 89
all 2535
imp 2536 89
= 2528 5
imp 2538 89
all 2539
imp 2540 89
imp 2537 2541
imp 2532 2542
+ 1699 1
= 2544 17
imp 2545 89
all 2546
imp 2547 89
= 2544 5
imp 2549 89
all 2550
imp 2551 89
imp 123 2552
imp 2548 2553
all 2554
spec 140 859 2407
spec 2555 776 2556
spec 2543 598 2557
mp 2527 2558 2407
= 751 1922
imp 2560 89
all 2561
imp 2562 89
+ 1927 127
= 17 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 89
imp 1919 2572
imp 2573 89
imp 2574 89
imp 262 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
* 1548 1
= 2584 5
imp 2585 89
all 2586
imp 2587 89
= 2533 776
imp 2589 89
all 2590
imp 2591 89
imp 2588 2592
imp 2583 2593
* 1691 1
= 2595 5
imp 2596 89
all 2597
imp 2598 89
+ 1691 1
= 2600 17
imp 2601 89
all 2602
imp 2603 89
imp 2599 2604
imp 858 2605
all 2606
= 247 809
imp 2608 89
all 2609
imp 2610 89
= 59 1548
imp 2612 89
all 2613
imp 2614 89
= 1 809
imp 1381 2616
imp 2615 2617
all 2618
imp 2619 89
imp 2611 2620
imp 2621 89
spec 1503 776 2407
mp 2622 2623 2407
spec 2607 598 2624
spec 2594 5 2625
mp 2065 2626 2407
mp 2513 2627 2407
mp 2523 2559 2628
mp 2517 2518 2629
intro 2630
mp 2619 2407 2407
intro 2632
intro 2633
mp 2621 2407 2634
intro 2635
dne 2636
spec 2618 1 2637
mp 2372 2638 2407
mp 1381 2639 2407
subst 502 1 776 2640 2407
mp 2513 2631 2641
intro 2642
dne 2643
intro 2644
intro 2645
gen 2646
mp 2482 2508 2647
mp 2477 2407 2407
intro 2649
intro 2650
mp 2480 2648 2651
intro 2652
dne 2653
* 1063 17
= 2393 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 2476
imp 2476 2659
imp 2661 89
imp 2660 2662
imp 2372 1345
all 2664
* 2483 127
= 59 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 2487
imp 2487 2670
imp 2672 89
imp 2671 2673
imp 2674 89
imp 1489 2675
* 598 127
* 2677 17
= 59 2678
imp 2679 89
all 2680
imp 2681 89
= 59 2677
imp 2683 89
all 2684
imp 2685 89
imp 2682 2686
imp 2686 2682
imp 2688 89
imp 2687 2689
imp 2690 89
imp 1347 2691
all 2692
spec 1359 339 2407
spec 2693 5 2694
spec 2676 605 2695
= 2509 127
imp 2697 89
all 2698
imp 2699 89
= 2528 776
imp 2701 89
all 2702
imp 2703 89
spec 196 605 2407
= 2519 776
imp 2706 89
all 2707
imp 2708 89
= 2528 809
imp 2710 89
all 2711
imp 2712 89
= 2544 1548
imp 2714 89
all 2715
imp 2716 89
imp 2537 2552
imp 2717 2718
+ 1920 1
= 2720 17
imp 2721 89
all 2722
imp 2723 89
= 2720 5
imp 2725 89
all 2726
imp 2727 89
imp 123 2728
imp 2724 2729
all 2730
spec 140 1534 2407
spec 2731 776 2732
spec 2719 605 2733
mp 2713 2734 2407
= 1558 1922
imp 2736 89
all 2737
imp 2738 89
+ 1927 450
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 2747 89
imp 1919 2748
imp 2749 89
imp 2750 89
imp 262 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
= 751 2233
imp 2760 89
all 2761
imp 2762 89
+ 2238 127
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 2771 89
imp 2230 2772
imp 2773 89
imp 2774 89
imp 262 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
= 2533 809
imp 2784 89
all 2785
imp 2786 89
imp 2588 2787
imp 2783 2788
spec 2607 605 2624
spec 2789 17 2790
mp 2759 2791 2407
mp 2700 2792 2407
mp 2709 2735 2793
mp 2704 2705 2794
intro 2795
subst 583 1 776 2640 2407
mp 2700 2796 2797
intro 2798
dne 2799
intro 2800
intro 2801
gen 2802
mp 2665 2696 2803
mp 2660 2407 2407
intro 2805
intro 2806
mp 2663 2804 2807
intro 2808
dne 2809
= 2509 5
imp 2811 89
all 2812
imp 2813 89
* 59 127
* 339 5
* 69 142
= 2817 1
* 5 127
* 1 2819
= 1 2655
= 2655 1
* 1 127
* 2823 5
* 5 142
* 2825 17
= 2826 1
* 1 163
* 5 161
= 2829 59
* 1 142
= 1065 2831
spec 66 127 2407
spec 2832 5 2833
refl 2828
law 2835
subst 2830 163 2819 2834 2836
* 2825 1
* 5 1065
= 2838 2839
spec 86 1 2407
spec 85 127 2841
spec 2840 5 2842
subst 2827 2828 2820 2837 2843
* 1 17
= 2655 2845
spec 2832 1 2833
refl 2816
law 2848
subst 2846 339 2823 2847 2849
subst 2822 2824 2820 2844 2850
subst 2821 2816 2820 2851 2849
* 64 127
* 5 17
* 2854 1
* 5 70
= 2855 2856
spec 85 5 2841
spec 2857 127 2858
= 2817 2831
= 70 2845
spec 66 5 2407
spec 2861 1 2862
refl 2815
law 2864
subst 2860 59 64 2863 2865
subst 2818 2853 2820 2859 2866
subst 2818 2820 2816 2852 2867
= 1 2817
= 184 809
imp 2870 89
all 2871
imp 2872 89
imp 2873 301
all 2874
all 2875
* 1534 5
s 2877
= 1558 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 450
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2876 2892
imp 2893 89
imp 2894 89
imp 262 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
= 2003 142
= 1558 605
imp 2905 89
all 2906
imp 2907 89
imp 2908 1212
= 2319 450
imp 2910 89
all 2911
imp 2912 89
+ 1548 127
= 2914 776
= 1558 2233
imp 2916 89
all 2917
imp 2918 89
+ 2238 450
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2919 2925
imp 2926 89
imp 2927 89
imp 2230 2928
imp 2929 89
imp 2930 89
imp 262 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
= 648 1562
imp 2940 89
all 2941
imp 2942 89
+ 1567 142
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
imp 2951 89
imp 1557 2952
imp 2953 89
imp 2954 89
imp 262 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
* 59 605
= 2964 17
imp 2965 89
imp 1658 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2939 2972
imp 2973 89
imp 2974 89
imp 2915 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2913 2989
imp 2990 89
imp 2909 2991
imp 2992 89
= 2310 776
imp 2994 89
all 2995
imp 2996 89
imp 2997 1540
= 2388 598
imp 2999 89
all 3000
imp 3001 89
+ 1691 127
= 3003 809
= 1558 1599
imp 3005 89
all 3006
imp 3007 89
+ 1604 450
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
imp 3016 89
imp 1595 3017
imp 3018 89
imp 3019 89
imp 262 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
v n16
= 184 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 301
all 3034
all 3035
s 1588
* 3037 5
s 3038
= 648 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 142
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3052 89
imp 3036 3053
imp 3054 89
imp 3055 89
imp 262 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 1664
imp 3065 89
imp 3066 89
imp 3028 3067
imp 3068 89
imp 3069 89
imp 3004 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3002 3084
imp 3085 89
imp 2998 3086
imp 3087 89
= 2127 450
= 2310 1736
imp 3090 89
all 3091
imp 3092 89
+ 1741 598
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 89
imp 1733 3102
imp 3103 89
imp 3104 89
imp 262 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
= 751 1701
imp 3114 89
all 3115
imp 3116 89
+ 1706 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
imp 1698 3126
imp 3127 89
imp 3128 89
imp 262 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
* 70 142
= 3138 127
imp 3137 3139
imp 2759 3140
imp 3113 3141
imp 3089 3142
imp 3088 3143
= 450 0
imp 2527 3145
+ 1596 127
= 3147 1548
v n17
= 184 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 301
all 3154
all 3155
s 1550
* 3157 5
s 3158
= 648 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 142
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3156 3173
imp 3174 89
imp 3175 89
imp 262 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
* 59 809
= 3185 17
imp 3186 89
imp 1658 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 3192 89
imp 1587 3193
imp 3194 89
imp 3195 89
imp 3148 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 2523 3210
imp 3211 89
imp 3146 3212
imp 3213 89
+ 776 605
= 3215 598
= 1535 1701
imp 3217 89
all 3218
imp 3219 89
+ 1706 605
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 3228 89
imp 1698 3229
imp 3230 89
imp 3231 89
imp 262 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
* 59 450
= 3241 142
imp 2583 3242
imp 2258 3243
imp 3240 3244
imp 3216 3245
imp 3214 3246
all 3247
= 598 0
imp 2532 3249
+ 1559 127
= 3251 1691
= 1558 3039
imp 3253 89
all 3254
imp 3255 89
+ 3044 450
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3256 3262
imp 3263 89
imp 3264 89
imp 3036 3265
imp 3266 89
imp 3267 89
imp 262 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
v n18
= 184 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 301
all 3282
all 3283
s 3029
* 3285 5
s 3286
= 648 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 142
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3284 3301
imp 3302 89
imp 3303 89
imp 262 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
* 59 1548
= 3313 17
imp 3314 89
imp 1658 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
imp 3320 89
imp 3276 3321
imp 3322 89
imp 3323 89
imp 3252 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 2592 3338
imp 3339 89
imp 3250 3340
imp 3341 89
= 2013 605
* 59 598
= 3344 17
imp 2783 3345
imp 1624 3346
imp 2759 3347
imp 3343 3348
imp 3342 3349
all 3350
all 3351
= 2544 1691
imp 3353 89
all 3354
imp 3355 89
= 605 0
imp 3356 3357
= 2600 809
imp 3359 89
all 3360
imp 3361 89
+ 1588 127
= 3363 1596
= 1558 3159
imp 3365 89
all 3366
imp 3367 89
+ 3164 450
= 17 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3375 89
imp 3376 89
imp 3156 3377
imp 3378 89
imp 3379 89
imp 262 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
v n19
= 184 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 301
all 3394
all 3395
s 3149
* 3397 5
s 3398
= 648 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 142
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3396 3413
imp 3414 89
imp 3415 89
imp 262 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
* 59 1691
= 3425 17
imp 3426 89
imp 1658 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
imp 3388 3433
imp 3434 89
imp 3435 89
imp 3364 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3362 3450
imp 3451 89
imp 3358 3452
imp 3453 89
imp 1658 2965
imp 2963 3455
imp 2939 3456
imp 2915 3457
imp 3454 3458
all 3459
all 3460
all 3461
= 2720 1596
imp 3463 89
all 3464
imp 3465 89
imp 3466 1540
+ 1596 1
= 3468 1548
imp 3469 89
all 3470
imp 3471 89
+ 1550 127
= 3473 1559
= 1558 3287
imp 3475 89
all 3476
imp 3477 89
+ 3292 450
= 17 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3478 3484
imp 3485 89
imp 3486 89
imp 3284 3487
imp 3488 89
imp 3489 89
imp 262 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
v n20
= 184 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 301
all 3504
all 3505
s 3277
* 3507 5
s 3508
= 648 3509
imp 3510 89
all 3511
imp 3512 89
* 1 3509
+ 3514 142
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
imp 3522 89
imp 3506 3523
imp 3524 89
imp 3525 89
imp 262 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 1664
imp 3535 89
imp 3536 89
imp 3498 3537
imp 3538 89
imp 3539 89
imp 3474 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3472 3554
imp 3555 89
imp 3467 3556
imp 3557 89
imp 3064 1764
imp 3028 3559
imp 3004 3560
imp 3558 3561
all 3562
all 3563
all 3564
all 3565
+ 2231 1
= 3567 598
imp 3568 89
all 3569
imp 3570 89
imp 3571 1540
= 1542 1691
imp 3573 89
all 3574
imp 3575 89
= 1547 1588
= 1558 3399
imp 3578 89
all 3579
imp 3580 89
+ 3404 450
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3396 3590
imp 3591 89
imp 3592 89
imp 262 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 1667
imp 3602 89
imp 3603 89
imp 3577 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3576 3618
imp 3619 89
imp 3572 3620
imp 3621 89
= 1689 1548
imp 1587 1765
imp 3623 3624
imp 3622 3625
all 3626
all 3627
all 3628
all 3629
all 3630
spec 1774 142 2407
spec 3631 598 3632
spec 3566 127 3633
spec 3462 450 3634
spec 3352 17 3635
spec 3248 5 3636
spec 3144 1 3637
mp 2993 3638 2407
mp 2904 3639 2407
mp 2903 3640 2407
mp 2065 3641 2407
mp 2461 3642 2407
subst 2869 2815 17 3643 2865
imp 2461 2814
= 2388 450
imp 3646 89
all 3647
imp 3648 89
= 317 776
imp 3650 89
all 3651
imp 3652 89
= 317 809
imp 3654 89
all 3655
imp 3656 89
= 2519 5
imp 3658 89
all 3659
imp 3660 89
imp 858 2588
all 3662
imp 3661 3663
imp 3657 3664
spec 1858 605 2407
spec 3665 142 3666
= 317 246
imp 3668 89
all 3669
imp 3670 89
imp 1380 330
imp 3671 3672
imp 123 330
imp 326 3674
all 3675
spec 140 51 2407
spec 3676 246 3677
spec 3673 605 3678
spec 117 51 2407
mp 3671 3679 3680
mp 2368 2407 2407
intro 3682
intro 3683
mp 2378 2407 3684
intro 3685
dne 3686
mp 2368 3681 3687
mp 3653 3667 3688
mp 3649 3689 2407
spec 3645 17 3690
mp 2903 3691 2407
subst 2814 17 2815 3644 3692
subst 2814 2815 2816 2868 3693
mp 2659 2810 3694
mp 2476 2654 3695
mp 2472 2407 3696
intro 3697
gen 3698
mp 2463 2464 3699
intro 3700
dne 3701
mp 2468 2407 3702
intro 3703
gen 3704
mp 2463 2464 3705
intro 3706
dne 3707
mp 2437 2407 3708
intro 3709
gen 3710
mp 2432 2433 3711
intro 3712
dne 3713
intro 3714
intro 3715
intro 3716
intro 3717
intro 3718
intro 3719
gen 3720
gen 3721
gen 3722
gen 3723
gen 3724
mp 1990 2430 3725
intro 3726
imp 1658 89
all 3728
spec 903 17 2407
= 1065 17
imp 3731 89
all 3732
imp 3733 89
= 1065 5
imp 3735 89
all 3736
imp 3737 89
= 1032 17
imp 3739 89
all 3740
imp 3741 89
imp 1026 1979
imp 3742 3743
imp 1026 2287
imp 2437 3745
all 3746
spec 1257 127 2407
spec 3747 1 3748
spec 3744 5 3749
= 317 450
imp 3751 89
all 3752
imp 3753 89
= 751 2878
imp 3755 89
all 3756
imp 3757 89
+ 2883 127
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 2876 3767
imp 3768 89
imp 3769 89
imp 262 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 1979
imp 3754 3779
spec 1778 127 2407
spec 3780 1 3781
mp 445 3782 2407
mp 1658 3783 2407
mp 3738 3750 3784
= 648 2878
imp 3786 89
all 3787
imp 3788 89
+ 2883 142
= 17 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3789 3795
imp 3796 89
imp 3797 89
imp 2876 3798
imp 3799 89
imp 3800 89
imp 262 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 1658 1026
imp 3809 3810
imp 3778 1026
imp 1761 3812
all 3813
= 1875 5
imp 3815 89
all 3816
imp 3817 89
imp 2065 1847
all 3819
all 3820
imp 3818 3821
spec 1852 127 2407
spec 3822 17 3823
mp 147 3824 2407
spec 3814 1 3825
spec 3811 5 3826
mp 1658 3827 2407
mp 1528 3828 2407
mp 369 3785 3829
mp 3734 2407 3830
intro 3831
gen 3832
mp 3729 3730 3833
intro 3834
dne 3835
intro 3836
gen 3837
intro 3838
intro 3839
gen 3840
gen 3841
mp 1859 3727 3842
intro 3843
+ 809 450
= 184 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 301
all 3850
all 3851
s 1887
* 3853 5
s 3854
= 648 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 142
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 262 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
+ 1548 598
= 184 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 301
all 3886
all 3887
+ 776 142
s 3889
* 3890 5
s 3891
= 751 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 127
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3888 3906
imp 3907 89
imp 3908 89
imp 262 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 3738
+ 1691 598
= 184 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 301
all 3924
all 3925
+ 809 142
s 3927
* 3928 5
s 3929
= 751 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 127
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
imp 262 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 1979
all 3956
+ 1596 598
= 184 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 301
all 3963
all 3964
+ 1548 142
s 3966
* 3967 5
s 3968
= 751 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 127
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
imp 3982 89
imp 3965 3983
imp 3984 89
imp 3985 89
imp 262 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 1003
all 3995
all 3996
imp 2461 3997
spec 1821 142 2407
spec 3998 17 3999
mp 2903 4000 2407
spec 3957 1 4001
spec 3918 5 4002
imp 597 301
all 4004
all 4005
* 384 5
s 4007
= 1558 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 450
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4006 4022
imp 4023 89
imp 4024 89
imp 262 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 1 561
refl 143
law 4035
subst 4034 143 127 2407 4036
subst 4033 127 143 4037 2407
mp 3880 4003 4038
mp 343 2407 4039
intro 4040
gen 4041
mp 146 2407 4042
intro 4043
dne 4044
intro 4045
intro 4046
gen 4047
gen 4048
intro 4049
gen 4050
gen 4051
mp 1853 3844 4052
intro 4053
+ 776 859
= 184 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 301
all 4060
all 4061
+ 598 647
s 4063
* 4064 5
s 4065
= 751 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 127
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
imp 4079 89
imp 4062 4080
imp 4081 89
imp 4082 89
imp 262 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 1003
all 4092
imp 1818 4093
all 4094
+ 605 0
= 184 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 301
all 4101
all 4102
+ 450 0
s 4104
* 4105 5
s 4106
= 751 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 127
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 4120 89
imp 4103 4121
imp 4122 89
imp 4123 89
imp 262 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 1026
all 4133
ind 1818
imp 1175 1003
spec 1319 5 2407
spec 4136 1 4137
= 1558 1633
imp 4139 89
all 4140
imp 4141 89
+ 1638 450
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 1631 4151
imp 4152 89
imp 4153 89
imp 262 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 1658 1175
imp 4162 4163
imp 3778 119
imp 3809 4165
all 4166
spec 1532 17 2407
spec 4167 5 4168
spec 4164 1 4169
mp 1528 4170 2407
= 648 4008
imp 4172 89
all 4173
imp 4174 89
+ 4013 142
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4183 89
imp 4006 4184
imp 4185 89
imp 4186 89
imp 262 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
+ 17 0
add0 17
law 4197
subst 4195 4196 17 4198 2407
mp 1475 4171 4199
mp 119 4138 4200
intro 4201
gen 4202
mp 4134 4135 4203
+ 809 605
= 184 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 301
all 4210
all 4211
+ 605 450
s 4213
* 4214 5
s 4215
= 751 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 127
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 89
imp 4212 4230
imp 4231 89
imp 4232 89
imp 262 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
s 148
* 4242 1
= 5 4243
imp 4244 89
imp 4241 4245
imp 4246 89
imp 4247 89
all 4248
s 1780
= 184 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 301
all 4255
all 4256
s 1789
* 4258 5
s 4259
= 751 4260
imp 4261 89
all 4262
imp 4263 89
* 1 4260
+ 4265 127
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4264 4271
imp 4272 89
imp 4273 89
imp 4257 4274
imp 4275 89
imp 4276 89
imp 262 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
s 4205
= 184 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 301
all 4291
all 4292
s 4214
* 4294 5
s 4295
= 751 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 127
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4293 4310
imp 4311 89
imp 4312 89
imp 262 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 1548 776
= 184 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 301
all 4327
all 4328
* 4250 5
s 4330
= 751 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 127
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
imp 4344 89
imp 4329 4345
imp 4346 89
imp 4347 89
imp 262 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
s 1689
* 4357 1
= 5 4358
imp 4359 89
imp 4356 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4321 4365
spec 1485 150 2407
spec 4366 1 4367
+ 127 6
s 150
+ 142 183
= 4371 1
+ 5 127
+ 51 4373
= 1 4242
= 4242 1
+ 4373 51
+ 17 142
+ 4378 51
= 4379 1
+ 51 127
+ 5 4381
+ 17 317
+ 51 25
= 4383 4384
+ 127 8
+ 5 128
= 4386 4387
all 4388
spec 34 5 2407
spec 4389 51 4390
spec 4385 127 4391
+ 127 51
+ 5 4393
+ 142 51
+ 17 4395
= 4396 25
+ 1 142
= 143 4398
spec 15 127 2407
spec 4399 51 4400
refl 4394
law 4402
subst 4397 4393 4381 4401 4403
+ 4378 1
+ 17 143
= 4405 4406
= 174 4386
all 4408
spec 23 5 2407
spec 4409 127 4410
spec 4407 51 4411
subst 4380 4394 4382 4404 4412
subst 4380 4382 4374 4392 4413
s 4373
= 1 4379
+ 4373 0
s 4417
+ 4378 0
s 4419
= 4420 208
add0 4373
law 4422
refl 4418
law 4424
subst 4421 4417 4373 4423 4425
addS 4373 0
law 4427
subst 4380 4418 4415 4426 4428
refl 4377
law 4430
subst 4416 4377 4415 4429 4431
= 4242 208
spec 4399 5 4400
refl 4370
law 4435
subst 4433 150 4373 4434 4436
subst 4376 4415 4377 4432 4437
subst 4376 4377 4374 4414 4438
subst 4375 4370 4374 4439 4436
+ 51 5
+ 127 4441
+ 51 17
+ 142 4443
= 4444 1
+ 51 150
+ 51 148
= 4447 317
refl 4446
law 4449
subst 4448 150 4373 4434 4450
+ 142 317
+ 51 143
= 4452 4453
+ 450 8
+ 5 1875
= 4455 4456
all 4457
spec 34 127 2407
spec 4458 51 4459
spec 4454 5 4460
subst 4445 4446 4374 4451 4461
= 4371 143
= 183 1
+ 5 51
= 25 42
spec 15 5 2407
spec 4466 51 4467
+ 17 51
= 1 4469
= 4469 1
+ 5 0
s 4472
s 4196
= 4474 208
add0 5
law 4476
refl 4473
law 4478
subst 4475 4472 5 4477 4479
addS 5 0
law 4481
subst 4471 4473 6 4480 4482
refl 4465
law 4484
subst 4470 4465 6 4483 4485
subst 4464 4465 4441 4468 4486
refl 4369
law 4488
subst 4463 6 4441 4487 4489
subst 4372 4442 4374 4462 4490
subst 4372 4374 4370 4440 4491
subst 4195 4369 4370 4492 2407
mp 4285 4368 4493
refl 5
law 4495
subst 955 5 4243 2407 4496
* 1 4242
* 5 4357
= 4499 1
+ 2845 2831
+ 1 4501
* 4357 5
= 1 4503
= 4503 1
+ 51 4378
* 4506 1
+ 127 450
+ 51 4508
* 4509 5
= 4510 1
* 4378 1
+ 55 4512
* 4508 5
+ 248 4514
= 4515 1
+ 1 4512
+ 5 4514
= 4518 8
= 4514 1
+ 70 1065
+ 163 1030
= 4522 1
+ 2845 1065
+ 2819 1030
+ 2819 1
= 4525 4526
* 1 450
= 1032 4528
spec 66 142 2407
spec 4529 1 4530
refl 4524
law 4532
subst 4527 1065 2831 4531 4533
+ 1 1030
= 4522 4535
= 339 2823
spec 66 17 2407
spec 4537 1 4538
refl 4521
law 4540
subst 4536 70 2845 4539 4541
subst 4523 4524 4501 4534 4542
* 4508 1
+ 339 1032
= 4544 4545
+ 142 5
* 4547 1
+ 1065 59
= 4548 4549
all 4550
spec 80 17 2407
spec 4551 142 4552
spec 4546 1 4553
subst 4520 4521 4501 4543 4554
refl 4517
law 4556
subst 4519 4512 4501 4555 4557
+ 1 4514
= 4515 4559
spec 56 1 2407
refl 4513
law 4562
subst 4560 55 1 4561 4563
subst 4516 4517 4502 4558 4564
* 4509 1
+ 55 4544
= 4566 4567
* 4441 1
+ 55 59
= 4569 4570
all 4571
spec 80 51 2407
spec 4572 4378 4573
spec 4568 1 4574
subst 4511 4513 4502 4565 4575
= 4503 64
= 4357 1
+ 4508 51
= 4579 1
+ 51 142
+ 17 4581
+ 127 317
+ 51 128
= 4583 4584
+ 142 8
+ 5 143
= 4586 4587
all 4588
spec 34 17 2407
spec 4589 51 4590
spec 4585 142 4591
+ 450 51
+ 127 4593
= 4594 128
+ 1 450
= 1875 4596
spec 15 142 2407
spec 4597 51 4598
refl 4396
law 4600
subst 4595 4395 4581 4599 4601
+ 4508 1
+ 127 1875
= 4603 4604
+ 4547 1
= 4606 4586
all 4607
spec 23 17 2407
spec 4608 142 4609
spec 4605 51 4610
subst 4580 4396 4582 4602 4611
subst 4580 4582 4506 4592 4612
s 4378
= 1 4579
+ 4508 0
s 4616
= 4617 208
add0 4378
law 4619
refl 4420
law 4621
subst 4618 4419 4378 4620 4622
addS 4378 0
law 4624
subst 4580 4420 4614 4623 4625
refl 4379
law 4627
subst 4615 4379 4614 4626 4628
= 4357 208
spec 4597 17 4598
refl 4242
law 4632
subst 4630 148 4378 4631 4633
subst 4578 4614 4379 4629 4634
subst 4578 4379 4506 4613 4635
refl 4243
law 4637
subst 4577 4242 4506 4636 4638
subst 4505 4507 4502 4576 4639
subst 4504 4243 4502 4640 4638
* 1 4506
* 5 4509
= 4643 1
* 1 4378
+ 52 4645
* 5 51
* 5 4508
+ 4647 4648
= 4649 1
+ 1 4645
+ 5 4648
= 4652 8
* 5 128
+ 2819 59
= 4654 4655
spec 74 1 2407
spec 73 17 4657
spec 4656 142 4658
refl 4651
law 4660
subst 4653 4645 4501 4659 4661
+ 1 4648
= 4649 4663
spec 53 1 2407
refl 4646
law 4666
subst 4664 52 1 4665 4667
subst 4650 4651 4502 4662 4668
* 5 317
+ 4647 59
= 4670 4671
spec 73 51 4657
spec 4672 4378 4673
subst 4644 4646 4502 4669 4674
= 4499 59
refl 4498
law 4677
subst 4676 4242 4506 4636 4678
subst 4500 4642 4502 4675 4679
subst 4500 4502 4243 4641 4680
= 1032 69
imp 4682 89
all 4683
imp 4684 89
imp 3742 4685
= 2283 69
imp 4687 89
all 4688
imp 4689 89
imp 2437 4690
all 4691
spec 350 127 2407
spec 4692 1 4693
spec 4686 4242 4694
imp 4356 1979
spec 4696 1 2407
mp 4241 4697 2407
mp 3738 4695 4698
subst 1979 4498 4243 4681 4699
subst 1979 4243 5 4497 4700
intro 4701
mp 4244 2407 2407
intro 4703
intro 4704
mp 4246 2407 4705
intro 4706
dne 4707
mp 4244 4702 4708
intro 4709
mp 4241 2407 2407
intro 4711
intro 4712
mp 4246 2407 4713
intro 4714
dne 4715
mp 4241 4710 4716
intro 4717
mp 4247 4718 2407
mp 3734 2407 4719
intro 4720
gen 4721
mp 4249 4494 4722
intro 4723
dne 4724
intro 4725
gen 4726
intro 4727
gen 4728
mp 4095 4204 4729
intro 4730
gen 4731
gen 4732
mp 1822 4054 4733
intro 4734
= 17 208
imp 4736 89
all 4737
spec 423 5 2407
mp 326 4739 2407
= 17 58
imp 4741 89
imp 858 4742
imp 4743 89
imp 4744 89
all 4745
= 184 649
imp 4747 89
all 4748
imp 4749 89
imp 4750 301
all 4751
all 4752
s 384
* 4754 5
s 4755
= 648 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 142
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 89
imp 4753 4770
imp 4771 89
imp 4772 89
imp 262 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
spec 1485 1 2407
spec 1484 5 4782
subst 4033 17 208 2407 2407
mp 4781 4783 4784
spec 1088 1 2407
= 1063 1
refl 17
law 4788
subst 935 17 58 2407 4789
= 1063 64
refl 339
law 4792
subst 4791 127 6 2407 4793
subst 4787 58 17 4790 4794
mp 340 4786 4795
intro 4796
intro 4797
mp 4741 2407 2407
intro 4799
intro 4800
mp 4743 2407 4801
intro 4802
dne 4803
mp 4741 4798 4804
intro 4805
mp 858 2407 2407
intro 4807
intro 4808
mp 4743 2407 4809
intro 4810
dne 4811
mp 858 4806 4812
intro 4813
mp 4744 4814 2407
mp 1090 2407 4815
intro 4816
gen 4817
mp 4746 4785 4818
intro 4819
dne 4820
mp 343 2407 4821
intro 4822
gen 4823
mp 4738 4740 4824
intro 4825
dne 4826
intro 4827
intro 4828
gen 4829
gen 4830
mp 1779 4735 4831
intro 4832
mp 1685 2407 2407
intro 4834
intro 4835
mp 1687 2407 4836
intro 4837
dne 4838
spec 1544 127 2407
mp 1690 4840 2407
intro 4841
mp 1546 4839 4842
* 69 450
= 4844 127
* 434 598
= 4846 142
* 1159 605
= 4848 450
* 450 142
* 4850 776
= 4851 598
* 598 450
* 4853 809
= 4854 1
= 2544 1562
imp 4856 89
all 4857
imp 4858 89
+ 1567 809
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 89
imp 1557 4868
imp 4869 89
imp 4870 89
imp 262 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
= 2720 3039
imp 4880 89
all 4881
imp 4882 89
+ 3044 1548
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
imp 4891 89
imp 3036 4892
imp 4893 89
imp 4894 89
imp 262 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
= 751 3039
imp 4904 89
all 4905
imp 4906 89
+ 3044 127
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 89
imp 3036 4916
imp 4917 89
imp 4918 89
imp 262 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 605 1
imp 4927 4928
imp 4903 4929
= 751 3159
imp 4931 89
all 4932
imp 4933 89
+ 3164 127
= 17 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4934 4940
imp 4941 89
imp 4942 89
imp 3156 4943
imp 4944 89
imp 4945 89
imp 262 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 119
imp 3184 4955
all 4956
spec 1532 1548 2407
spec 4957 598 4958
spec 4930 17 4959
mp 4879 4960 2407
mp 1587 4961 2407
refl 598
law 4963
subst 2303 598 17 4962 4964
* 4528 809
= 4966 127
= 2528 1599
imp 4968 89
all 4969
imp 4970 89
+ 1604 776
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
imp 4979 89
imp 1595 4980
imp 4981 89
imp 4982 89
imp 262 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 751 1562
imp 4992 89
all 4993
imp 4994 89
+ 1567 127
= 17 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
imp 5003 89
imp 1557 5004
imp 5005 89
imp 5006 89
imp 262 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
= 598 1
imp 5015 5016
imp 4879 5017
imp 4927 119
imp 3064 5019
all 5020
spec 1532 809 2407
spec 5021 450 5022
spec 5018 5 5023
mp 4991 5024 2407
mp 1624 5025 2407
refl 450
law 5027
subst 2201 450 5 5026 5028
* 70 809
= 5030 127
= 1535 1922
imp 5032 89
all 5033
imp 5034 89
+ 1927 605
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 5043 89
imp 1919 5044
imp 5045 89
imp 5046 89
imp 262 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
= 2528 2233
imp 5056 89
all 5057
imp 5058 89
+ 2238 776
= 17 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5059 5065
imp 5066 89
imp 5067 89
imp 2230 5068
imp 5069 89
imp 5070 89
imp 262 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 450 1
imp 2783 5080
imp 5079 5081
= 751 1599
imp 5083 89
all 5084
imp 5085 89
+ 1604 127
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 5094 89
imp 1595 5095
imp 5096 89
imp 5097 89
imp 262 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 119
imp 1624 5107
all 5108
spec 1532 605 2407
spec 5109 142 5110
spec 5082 1 5111
mp 5055 5112 2407
= 1547 4205
+ 1 776
= 4398 5115
= 142 776
imp 5116 5117
= 4596 13
= 450 5
imp 5119 5120
all 5121
spec 46 127 2407
spec 5122 605 5123
spec 5118 809 5124
= 3966 1
= 1 4322
refl 4205
law 5128
subst 5127 4205 1548 2407 5129
subst 5126 1548 4205 5130 2407
mp 5114 5125 5131
subst 4195 127 605 5132 2407
mp 2583 5113 5133
refl 142
law 5135
subst 1864 142 1 5134 5136
subst 5031 1 142 5137 2407
subst 4967 5 450 5029 5138
subst 4855 17 598 4965 5139
intro 5140
mp 1660 2407 2407
intro 5142
intro 5143
mp 1662 2407 5144
intro 5145
dne 5146
mp 1660 5141 5147
intro 5148
mp 1658 2407 2407
intro 5150
intro 5151
mp 1662 2407 5152
intro 5153
dne 5154
mp 1658 5149 5155
intro 5156
mp 1663 2407 2407
intro 5158
intro 5159
mp 1665 2407 5160
intro 5161
dne 5162
mp 1663 5157 5163
intro 5164
mp 1624 2407 2407
intro 5166
intro 5167
mp 1665 2407 5168
intro 5169
dne 5170
mp 1624 5165 5171
intro 5172
mp 1666 2407 2407
intro 5174
intro 5175
mp 1668 2407 5176
intro 5177
dne 5178
mp 1666 5173 5179
intro 5180
mp 1587 2407 2407
intro 5182
intro 5183
mp 1668 2407 5184
intro 5185
dne 5186
mp 1587 5181 5187
intro 5188
mp 1669 2407 2407
intro 5190
intro 5191
mp 1671 2407 5192
intro 5193
dne 5194
mp 1669 5189 5195
intro 5196
mp 1549 2407 2407
intro 5198
intro 5199
mp 1671 2407 5200
intro 5201
dne 5202
mp 1549 5197 5203
intro 5204
mp 1672 5205 2407
mp 4852 2407 5206
intro 5207
gen 5208
mp 1674 2407 5209
intro 5210
dne 5211
mp 4849 2407 5212
intro 5213
gen 5214
mp 1677 2407 5215
intro 5216
dne 5217
mp 4847 2407 5218
intro 5219
gen 5220
mp 1680 2407 5221
intro 5222
dne 5223
mp 4845 2407 5224
intro 5225
gen 5226
mp 1683 4843 5227
intro 5228
dne 5229
intro 5230
intro 5231
intro 5232
intro 5233
intro 5234
gen 5235
gen 5236
gen 5237
gen 5238
gen 5239
gen 5240
gen 5241
mp 1775 4833 5242
intro 5243
= 184 1534
imp 5245 89
all 5246
imp 5247 89
imp 5248 301
all 5249
all 5250
s 649
* 5252 5
s 5253
= 648 5254
imp 5255 89
all 5256
imp 5257 89
* 1 5254
+ 5259 142
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
imp 5267 89
imp 5251 5268
imp 5269 89
imp 5270 89
imp 262 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
= 751 5254
imp 5280 89
all 5281
imp 5282 89
+ 5259 127
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 89
imp 5251 5292
imp 5293 89
imp 5294 89
imp 262 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 119
imp 5279 5304
all 5305
all 5306
imp 1532 5307
all 5308
= 648 249
imp 5310 89
all 5311
imp 5312 89
+ 254 142
= 17 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
imp 5321 89
imp 304 5322
imp 5323 89
imp 5324 89
imp 262 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 1415 119
imp 5333 5334
all 5335
all 5336
ind 1532
spec 1416 1 2407
mp 1415 5339 2407
refl 1
law 5341
subst 1382 1 51 5340 5342
spec 1416 5 2407
mp 5333 5344 2407
subst 1175 51 1 5343 5345
intro 5346
intro 5347
gen 5348
gen 5349
mp 5337 5338 5350
= 17 389
imp 5352 89
imp 1658 5353
imp 5354 89
imp 5355 89
all 5356
= 184 1734
imp 5358 89
all 5359
imp 5360 89
imp 5361 301
all 5362
all 5363
s 859
* 5365 5
s 5366
= 751 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 127
= 17 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
imp 5380 89
imp 5364 5381
imp 5382 89
imp 5383 89
imp 262 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
= 5 657
imp 5393 89
imp 3778 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5392 5399
spec 1485 17 2407
spec 5400 5 5401
mp 5279 5402 2407
= 17 657
imp 5404 89
imp 3778 5405
imp 5406 89
imp 5407 89
all 5408
= 648 5367
imp 5410 89
all 5411
imp 5412 89
+ 5372 142
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 5364 5422
imp 5423 89
imp 5424 89
imp 262 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
= 184 1699
imp 5434 89
all 5435
imp 5436 89
imp 5437 301
all 5438
all 5439
s 1534
* 5441 5
s 5442
= 751 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 127
= 17 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
imp 5456 89
imp 5440 5457
imp 5458 89
imp 5459 89
imp 262 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
* 649 1
= 5 5469
imp 5470 89
imp 2461 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5468 5476
spec 1485 127 2407
spec 5477 5 5478
mp 5433 5479 2407
= 127 17
= 142 1
* 649 17
= 5483 1
mp 5404 2407 2407
intro 5485
intro 5486
mp 5406 2407 5487
intro 5488
dne 5489
subst 935 17 657 5490 4789
= 5483 5469
imp 2461 1175
imp 1912 5493
imp 3137 119
imp 2065 5495
all 5496
spec 5497 5 2407
spec 5494 1 5498
= 127 654
imp 5500 89
imp 3809 5501
mp 3809 2407 2407
intro 5503
intro 5504
mp 5502 2407 5505
intro 5506
dne 5507
mp 3809 5499 5508
mp 3778 2407 2407
intro 5510
intro 5511
mp 5406 2407 5512
intro 5513
dne 5514
mp 3778 5509 5515
refl 654
law 5517
subst 5492 5 1 5516 5518
subst 5484 657 17 5491 5519
mp 5500 2407 2407
intro 5521
intro 5522
mp 5502 2407 5523
intro 5524
dne 5525
subst 5482 654 17 5520 5526
mp 5481 2407 5527
intro 5528
gen 5529
mp 5409 5480 5530
intro 5531
dne 5532
mp 37 2407 5533
intro 5534
gen 5535
mp 5357 5403 5536
intro 5537
dne 5538
intro 5539
intro 5540
gen 5541
gen 5542
intro 5543
gen 5544
mp 5309 5351 5545
mp 1533 5244 5546
intro 5547
= 128 183
imp 5549 89
all 5550
imp 5551 89
imp 1003 5552
imp 1441 5553
all 5554
imp 1501 5555
all 5556
= 25 0
imp 5558 89
all 5559
imp 5560 89
imp 1026 5561
imp 1415 5562
all 5563
ind 1501
= 70 51
imp 5566 89
all 5567
imp 5568 89
= 247 17
imp 5570 89
all 5571
imp 5572 89
imp 1381 955
imp 502 5574
all 5575
imp 5576 89
imp 5573 5577
imp 5578 89
spec 1390 5 2407
mp 5579 5580 2407
subst 1003 1 51 5340 2407
mp 5569 5581 5582
intro 5583
dne 5584
intro 5585
intro 5586
gen 5587
mp 5564 5565 5588
= 5 389
imp 5590 89
imp 1658 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5303 5596
spec 1485 5 2407
spec 5597 1 5598
mp 1441 5599 2407
= 143 384
imp 5601 89
all 5602
imp 5603 89
= 1065 384
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
= 128 384
imp 5610 89
all 5611
imp 5612 89
= 1875 142
imp 5614 89
all 5615
imp 5616 89
imp 721 3818
imp 5617 5618
= 1542 5
imp 5620 89
all 5621
imp 5622 89
imp 123 5623
imp 2219 5624
all 5625
spec 140 127 2407
spec 5626 17 5627
spec 5619 183 5628
imp 1979 5617
imp 1658 5630
spec 5631 1 2407
mp 1475 5632 2407
= 1065 4007
imp 5634 89
all 5635
imp 5636 89
imp 5637 3738
imp 3738 5637
imp 5639 89
imp 5638 5640
= 59 647
imp 5642 89
all 5643
imp 5644 89
imp 5645 1321
imp 454 5646
all 5647
= 59 649
imp 5649 89
all 5650
imp 5651 89
imp 5652 1321
imp 369 5653
all 5654
* 647 17
= 59 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 369
imp 369 5660
imp 5662 89
imp 5661 5663
imp 5664 89
imp 5655 5665
= 59 859
imp 5667 89
all 5668
imp 5669 89
imp 5670 1321
imp 369 5671
all 5672
= 59 5483
imp 5674 89
all 5675
imp 5676 89
imp 5677 369
imp 369 5677
imp 5679 89
imp 5678 5680
imp 5681 89
imp 5673 5682
all 5683
spec 1497 183 2407
spec 5684 1 5685
spec 5666 127 5686
= 1032 647
imp 5688 89
all 5689
imp 5690 89
mp 1867 2407 2407
intro 5692
intro 5693
mp 1869 2407 5694
intro 5695
dne 5696
spec 1866 1 5697
mp 454 5698 2407
mp 1381 5699 2407
subst 5652 1 142 5700 2407
mp 5691 2407 5701
intro 5702
dne 5703
intro 5704
intro 5705
gen 5706
mp 5648 5687 5707
mp 5638 2407 2407
intro 5709
intro 5710
mp 5641 5708 5711
intro 5712
dne 5713
subst 1979 5 1476 2407 2407
mp 5637 5714 5715
mp 3738 5633 5716
mp 147 5629 5717
spec 117 17 2407
mp 5613 5718 5719
mp 5604 2407 5720
intro 5721
= 183 0
imp 5723 89
imp 207 3818
imp 1979 5725
spec 1363 127 2407
spec 5726 183 5727
mp 5608 5728 2407
nz 17
law 5730
mp 5724 5729 5731
mp 5604 2407 5732
intro 5733
mp 5609 5722 5734
intro 5735
dne 5736
intro 5737
mp 1477 2407 2407
intro 5739
intro 5740
mp 1479 2407 5741
intro 5742
dne 5743
mp 1477 5738 5744
intro 5745
mp 1475 2407 2407
intro 5747
intro 5748
mp 1479 2407 5749
intro 5750
dne 5751
mp 1475 5746 5752
intro 5753
mp 1480 5754 2407
mp 5604 2407 5755
intro 5756
gen 5757
mp 1482 5600 5758
intro 5759
dne 5760
intro 5761
intro 5762
gen 5763
intro 5764
gen 5765
mp 5557 5589 5766
intro 5767
gen 5768
mp 1504 5548 5769
intro 5770
imp 1309 369
imp 369 1309
imp 5773 89
imp 5772 5774
imp 454 1321
imp 369 5776
all 5777
* 127 142
= 59 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 502
imp 502 5783
imp 5785 89
imp 5784 5786
imp 5787 89
imp 5778 5788
= 59 161
imp 5790 89
all 5791
imp 5792 89
imp 5793 583
imp 583 5793
imp 5795 89
imp 5794 5796
imp 5797 89
imp 1347 5798
all 5799
spec 1359 5 2407
spec 5800 17 5801
spec 5789 1 5802
mp 1489 5803 2407
mp 5772 2407 2407
intro 5805
intro 5806
mp 5775 5804 5807
intro 5808
dne 5809
spec 4537 5 4538
subst 1026 69 2854 5811 2407
mp 1309 5810 5812
intro 5813
mp 1490 2407 5814
= 1 434
refl 69
law 5817
subst 5816 69 2854 5811 5818
= 70 127
imp 5820 89
all 5821
imp 5822 89
= 70 163
imp 5824 89
all 5825
imp 5826 89
imp 5823 5827
spec 350 1 2407
spec 349 5 5829
spec 5828 17 5830
mp 369 5831 2407
subst 1026 2854 69 5819 5832
intro 5833
mp 1491 5815 5834
intro 5835
intro 5836
gen 5837
gen 5838
gen 5839
mp 1498 5771 5840
intro 5841
imp 5357 89
= 127 657
imp 5844 89
imp 3778 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
s 5483
= 7 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 5
= 127 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
imp 5864 89
all 5865
= 450 274
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 272 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
all 5876
spec 421 5 2407
spec 5877 1 5878
spec 419 127 5879
= 142 5469
imp 5881 89
imp 2461 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
spec 5885 1 2407
= 142 255
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 253 5893
imp 5894 89
= 598 274
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 272 5900
imp 5901 89
= 598 293
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 291 5907
imp 5908 89
imp 5902 5909
imp 1628 5910
all 5911
all 5912
= 184 1633
imp 5914 89
all 5915
imp 5916 89
+ 1638 17
= 142 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
imp 5925 89
imp 5913 5926
imp 5927 89
imp 5928 89
imp 5895 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
spec 3776 17 2407
* 51 17
s 5936
= 247 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 51
= 127 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
* 285 142
s 5951
= 284 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 282
= 450 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 833 5965
imp 1445 5966
all 5967
all 5968
imp 5969 5865
imp 5970 89
imp 5971 89
imp 5950 5972
imp 5973 89
spec 5932 5 2407
mp 5950 2407 2407
= 751 1734
imp 5977 89
all 5978
imp 5979 89
= 7 470
imp 5981 89
all 5982
imp 5983 89
* 1 470
+ 5985 5
= 598 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
+ 4008 1
* 4754 450
s 5995
= 5994 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 4007
= 598 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 5993 6009
imp 5980 6010
* 285 598
s 6012
= 284 6013
imp 6014 89
all 6015
imp 6016 89
* 1 6013
+ 6018 282
= 605 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6017 6024
imp 6025 89
imp 614 6026
imp 5437 6027
all 6028
spec 6029 5 2407
spec 6011 1 6030
= 2319 1534
imp 6032 89
all 6033
imp 6034 89
= 2388 5
imp 6036 89
all 6037
imp 6038 89
= 751 5
imp 6040 89
all 6041
imp 6042 89
imp 6039 6043
imp 2387 6044
= 648 17
imp 6046 89
all 6047
imp 6048 89
= 648 5
imp 6050 89
all 6051
imp 6052 89
imp 123 6053
imp 6049 6054
all 6055
spec 140 6 2407
spec 6056 598 6057
spec 6045 859 6058
mp 1445 6059 2407
spec 117 598 2407
mp 6035 6060 6061
mp 5248 6031 6062
mp 833 6063 2407
intro 6064
intro 6065
gen 6066
gen 6067
mp 5969 2407 6068
mp 5864 6069 2407
intro 6070
mp 5971 5976 6071
intro 6072
mp 5974 5975 6073
intro 6074
mp 5934 5935 6075
intro 6076
mp 3778 2407 6077
+ 1450 1
* 5252 17
s 6080
= 6079 6081
imp 6082 89
all 6083
imp 6084 89
* 1 6081
+ 6086 1449
= 127 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6085 6092
imp 6093 89
= 648 6081
imp 6095 89
all 6096
imp 6097 89
+ 6086 142
= 127 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
* 5365 127
s 6107
= 1558 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 450
= 142 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
= 7 6108
imp 6122 89
all 6123
imp 6124 89
+ 6113 5
= 142 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6125 6131
imp 6132 89
imp 6133 5482
imp 6121 6134
* 5441 142
s 6136
= 184 6137
imp 6138 89
all 6139
imp 6140 89
* 1 6137
+ 6142 17
= 450 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6141 6148
imp 6149 89
= 7 6137
imp 6151 89
all 6152
imp 6153 89
+ 6142 5
= 450 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 119
imp 6150 6163
all 6164
= 184 470
imp 6166 89
all 6167
imp 6168 89
+ 5985 17
= 598 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6169 6175
imp 6176 89
imp 5993 119
imp 6177 6178
all 6179
all 6180
= 605 548
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 546 6186
imp 6187 89
= 605 703
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 702 6193
imp 6194 89
imp 6195 119
imp 6188 6196
all 6197
all 6198
all 6199
spec 716 17 2407
spec 6200 5 6201
spec 6181 647 6202
spec 6165 127 6203
spec 6135 657 6204
mp 6106 6205 2407
= 1558 649
imp 6207 89
all 6208
imp 6209 89
= 2310 859
imp 6211 89
all 6212
imp 6213 89
* 859 127
s 6215
= 7 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 5
= 142 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
+ 1633 1
= 6230 6108
imp 6231 89
all 6232
imp 6233 89
+ 6113 1632
= 142 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6229 6242
imp 6214 6243
imp 5248 5966
all 6245
spec 6246 142 2407
spec 6244 1 6247
spec 107 647 2407
mp 6210 6248 6249
mp 5864 6250 2407
mp 6094 6206 6251
mp 5844 6078 6252
intro 6253
mp 5847 5888 6254
intro 6255
mp 5887 2407 6256
intro 6257
gen 6258
mp 5866 5880 6259
intro 6260
dne 6261
intro 6262
mp 1429 2407 2407
intro 6264
intro 6265
mp 1431 2407 6266
intro 6267
dne 6268
mp 1429 6263 6269
intro 6270
mp 866 2407 2407
intro 6272
intro 6273
mp 1431 2407 6274
intro 6275
dne 6276
mp 866 6271 6277
intro 6278
mp 1432 2407 2407
intro 6280
intro 6281
mp 1434 2407 6282
intro 6283
dne 6284
mp 1432 6279 6285
intro 6286
mp 262 2407 2407
intro 6288
intro 6289
mp 1434 2407 6290
intro 6291
dne 6292
mp 262 6287 6293
intro 6294
mp 1435 6295 2407
mp 5850 2407 6296
intro 6297
gen 6298
mp 1437 2407 6299
intro 6300
dne 6301
mp 5843 2407 6302
intro 6303
gen 6304
mp 1440 2407 6305
intro 6306
dne 6307
intro 6308
gen 6309
gen 6310
mp 1486 5842 6311
intro 6312
= 5 51
= 17 51
= 648 5937
imp 6316 89
all 6317
imp 6318 89
+ 5942 142
= 127 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
= 7 5937
imp 6328 89
all 6329
imp 6330 89
+ 5942 5
= 127 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
= 127 1
imp 6339 6340
imp 6327 6341
* 51 127
s 6343
= 184 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 17
= 142 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
= 7 6344
imp 6358 89
all 6359
imp 6360 89
+ 6349 5
= 142 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6361 6367
imp 6368 89
imp 6369 119
imp 6357 6370
all 6371
= 598 548
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 546 6377
imp 6378 89
= 598 703
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 702 6384
imp 6385 89
imp 6386 119
imp 6379 6387
all 6388
all 6389
all 6390
spec 716 5 2407
spec 6391 1 6392
spec 714 0 6393
spec 6372 17 6394
spec 6342 51 6395
mp 1403 6396 2407
mp 262 6397 2407
intro 6398
mp 1403 2407 2407
intro 6400
intro 6401
mp 1405 2407 6402
intro 6403
dne 6404
mp 1403 6399 6405
intro 6406
mp 304 2407 2407
intro 6408
intro 6409
mp 1405 2407 6410
intro 6411
dne 6412
mp 304 6407 6413
intro 6414
mp 1406 2407 2407
intro 6416
intro 6417
mp 1408 2407 6418
intro 6419
dne 6420
mp 1406 6415 6421
intro 6422
mp 1408 2407 6290
intro 6424
dne 6425
mp 262 6423 6426
intro 6427
mp 1409 6428 2407
mp 6315 2407 6429
intro 6430
gen 6431
mp 1411 2407 6432
intro 6433
dne 6434
mp 6314 2407 6435
intro 6436
gen 6437
mp 1414 2407 6438
intro 6439
dne 6440
intro 6441
gen 6442
mp 1417 6313 6443
intro 6444
= 51 1
imp 6446 89
imp 1380 6447
spec 204 51 2407
spec 6448 1 6449
mp 1380 2407 2407
intro 6451
intro 6452
mp 1387 2407 6453
intro 6454
dne 6455
mp 1380 6450 6456
subst 1382 1 51 2407 5342
mp 6446 6457 6458
intro 6459
spec 1375 1 2407
mp 1332 6461 2407
mp 1321 6460 6462
intro 6463
intro 6464
gen 6465
mp 1391 6445 6466
intro 6467
spec 1373 1 2407
spec 1372 51 6469
mp 1332 6470 2407
spec 97 1 2407
mp 97 6471 6472
intro 6473
gen 6474
mp 1376 6468 6475
intro 6476
imp 954 89
imp 365 1175
imp 136 6479
spec 229 5 2407
spec 6480 1 6481
imp 207 136
imp 1003 6483
spec 1363 5 2407
spec 6484 1 6485
mp 1026 6486 2407
mp 207 6487 2407
mp 123 6482 6488
spec 1363 1 2407
spec 1362 5 6490
mp 369 6491 2407
mp 6478 6492 2407
mp 219 6489 6493
mp 119 2407 6494
intro 6495
subst 955 5 0 2407 4496
subst 119 0 5 6497 2407
intro 6498
= 48 17
imp 6500 89
all 6501
imp 6502 89
spec 1369 5 2407
subst 502 1 0 2407 2407
mp 6503 6504 6505
mp 954 6499 6506
subst 1382 1 5 6507 5342
mp 119 2407 6508
intro 6509
mp 207 6496 6510
intro 6511
dne 6512
mp 119 2407 6513
intro 6514
subst 1382 1 0 2407 5342
subst 1175 0 1 6516 2407
intro 6517
spec 1369 1 2407
subst 369 5 0 2407 2407
mp 1368 6519 6520
mp 206 6518 6521
mp 119 2407 6522
intro 6523
mp 6478 6515 6524
intro 6525
dne 6526
intro 6527
intro 6528
gen 6529
gen 6530
mp 1374 6477 6531
intro 6532
spec 49 1 2407
* 0 5
= 1 6535
refl 48
law 6537
subst 6536 48 5 2407 6538
subst 1175 48 0 6534 6539
mp 954 2407 6540
intro 6541
gen 6542
mp 1367 2407 6543
intro 6544
dne 6545
intro 6546
gen 6547
mp 1370 6533 6548
intro 6549
+ 163 1
= 6551 17
imp 6552 89
all 6553
imp 6554 89
= 128 163
imp 6556 89
all 6557
imp 6558 89
= 143 161
imp 6560 89
all 6561
imp 6562 89
= 162 5
imp 6564 89
all 6565
imp 6566 89
imp 6567 721
imp 6563 6568
imp 123 3818
imp 1879 6570
all 6571
spec 140 17 2407
spec 6572 70 6573
spec 6569 5 6574
= 143 1063
imp 6576 89
all 6577
imp 6578 89
imp 330 6579
spec 360 17 2407
spec 6580 1 6581
= 0 1
imp 6583 89
imp 6584 330
imp 112 6585
spec 225 0 2407
spec 6586 1 6587
spec 112 1 2407
mp 112 6588 6589
refl 0
law 6591
subst 206 0 1 2407 6592
mp 206 2407 6593
intro 6594
mp 6584 6590 6595
mp 330 6582 6596
mp 6559 6575 6597
= 163 1
imp 6599 6567
spec 125 70 2407
spec 6600 5 6601
mp 1023 6602 2407
mp 6555 6598 6603
intro 6604
* 17 0
mul0 17
law 6607
= 163 339
refl 70
law 6610
subst 6609 1 0 2407 6611
subst 6599 6606 0 6608 6612
= 1 163
subst 6614 70 5 2407 6611
subst 1175 70 0 6613 6615
mp 954 2407 6616
intro 6617
mp 207 6605 6618
mp 132 2407 6619
intro 6620
gen 6621
mp 1025 2407 6622
intro 6623
dne 6624
intro 6625
intro 6626
gen 6627
gen 6628
mp 1364 6550 6629
intro 6630
* 17 51
spec 53 17 2407
= 59 163
imp 6634 89
all 6635
imp 6636 89
imp 502 1332
imp 369 6638
all 6639
imp 6640 89
imp 1328 6641
imp 6642 89
imp 6643 89
imp 97 6644
imp 6645 89
= 55 127
imp 6647 89
all 6648
imp 6649 89
imp 583 1332
imp 502 6651
all 6652
imp 6653 89
imp 6650 6654
imp 6655 89
imp 6656 89
imp 1328 6657
imp 6658 89
= 59 1159
imp 6660 89
all 6661
imp 6662 89
* 142 51
= 59 6664
imp 6665 89
all 6666
imp 6667 89
imp 6663 6668
imp 5793 6669
imp 6659 6670
= 55 142
imp 6672 89
all 6673
imp 6674 89
imp 454 1332
imp 583 6676
all 6677
imp 6678 89
imp 6675 6679
imp 6680 89
imp 6681 89
imp 6650 6682
imp 6683 89
= 59 6632
imp 6685 89
all 6686
imp 6687 89
imp 1304 6688
imp 1309 6689
imp 6684 6690
all 6691
imp 1285 583
imp 454 6693
all 6694
imp 6695 89
imp 1277 6696
imp 6697 89
imp 6698 89
imp 1281 6699
imp 6700 89
imp 1299 1309
imp 1304 6702
imp 6701 6703
all 6704
all 6705
spec 1316 1 2407
spec 1315 5 6707
spec 6706 51 6708
spec 6692 17 6709
spec 6671 1 6710
spec 1343 1 2407
spec 1342 5 6712
mp 1347 6713 2407
mp 6646 6711 6714
= 2845 70
spec 6635 17 2407
subst 6614 70 2845 4539 6611
mp 6716 6717 6718
intro 6719
mp 6637 6715 6720
mp 1351 6721 2407
subst 1026 6632 17 6633 6722
intro 6723
mp 1352 2407 6724
= 70 142
imp 6726 89
all 6727
imp 6728 89
= 70 1063
imp 6730 89
all 6731
imp 6732 89
imp 6729 6733
spec 349 17 5829
spec 6734 5 6735
mp 502 6736 2407
intro 6737
mp 1353 6725 6738
intro 6739
intro 6740
gen 6741
gen 6742
gen 6743
mp 1360 6631 6744
intro 6745
spec 97 5 2407
mp 1328 2407 6747
mp 97 2407 6472
spec 1319 1 2407
spec 1318 51 6750
imp 583 1345
spec 6752 1 2407
mp 502 6753 2407
mp 369 6754 2407
mp 1321 6751 6755
intro 6756
intro 6757
gen 6758
mp 1335 6749 6759
intro 6760
mp 1338 6748 6761
intro 6762
intro 6763
gen 6764
gen 6765
mp 1344 6746 6766
intro 6767
spec 92 5 2407
subst 1003 5 1 2407 6769
intro 6770
gen 6771
gen 6772
mp 1320 6768 6773
intro 6774
* 127 598
= 59 6776
imp 6777 89
all 6778
imp 6779 89
* 127 450
= 59 6781
imp 6782 89
all 6783
imp 6784 89
* 142 605
= 59 6786
imp 6787 89
all 6788
imp 6789 89
* 142 598
= 59 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 369
imp 6790 6796
all 6797
imp 6798 89
imp 6785 6799
imp 6800 89
imp 6801 89
imp 6780 6802
imp 6803 89
imp 6804 89
all 6805
* 450 776
= 59 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 974
all 6812
imp 6813 89
imp 369 6814
imp 6815 89
imp 6816 89
imp 6790 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
spec 1252 2825 2407
spec 6822 2819 6823
= 70 5779
imp 6825 89
all 6826
imp 6827 89
= 339 6781
imp 6829 89
all 6830
imp 6831 89
= 339 6776
imp 6833 89
all 6834
imp 6835 89
mp 6801 2407 2407
intro 6837
intro 6838
mp 6803 2407 6839
intro 6840
dne 6841
mp 6798 2407 2407
intro 6843
intro 6844
mp 6800 6842 6845
intro 6846
dne 6847
spec 6797 17 6848
= 1295 1295
spec 6834 450 2407
refl 1295
law 6852
mp 6850 6851 6853
intro 6854
mp 6836 6849 6855
= 1300 1300
spec 6830 142 2407
refl 1300
law 6859
mp 6857 6858 6860
intro 6861
mp 6832 6856 6862
* 142 450
= 339 6864
imp 6865 89
all 6866
imp 6867 89
= 70 6864
imp 6869 89
all 6870
imp 6871 89
imp 1003 3738
imp 1090 6873
all 3744
spec 1257 17 2407
spec 6875 5 6876
spec 6874 5779 6877
= 339 6791
imp 6879 89
all 6880
imp 6881 89
= 339 6786
imp 6883 89
all 6884
imp 6885 89
* 450 605
= 59 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 502
imp 6811 6892
= 70 6791
imp 6894 89
all 6895
imp 6896 89
all 6893
imp 6898 89
imp 6897 6899
= 70 6786
imp 6901 89
all 6902
imp 6903 89
imp 6900 89
imp 6905 89
imp 6904 6906
mp 6905 2407 2407
intro 6908
intro 6909
mp 6907 2407 6910
intro 6911
dne 6912
mp 6898 2407 2407
intro 6914
intro 6915
mp 6900 6913 6916
intro 6917
dne 6918
spec 6893 17 6919
mp 6886 6920 2407
mp 6882 6921 2407
mp 343 6878 6922
* 450 598
= 59 6924
imp 6925 89
all 6926
imp 6927 89
* 2483 1
= 6929 1030
imp 6930 89
all 6931
imp 6932 89
imp 1026 6933
* 2494 1
* 598 5
= 6935 6936
imp 6937 89
all 6938
imp 6939 89
imp 1026 6940
all 6941
spec 1266 127 2407
spec 6942 1 6943
spec 6934 142 6944
imp 2200 1285
imp 2302 6946
= 1032 598
imp 6948 89
all 6949
imp 6950 89
all 6947
imp 6952 89
imp 6951 6953
= 1032 605
imp 6955 89
all 6956
imp 6957 89
imp 6954 89
imp 6959 89
imp 6958 6960
mp 6959 2407 2407
intro 6962
intro 6963
mp 6961 2407 6964
intro 6965
dne 6966
mp 6952 2407 2407
intro 6968
intro 6969
mp 6954 6967 6970
intro 6971
dne 6972
spec 6947 1 6973
* 1063 1
= 6975 6786
imp 6976 89
all 6977
imp 6978 89
imp 1212 89
imp 1540 89
imp 6933 1026
imp 6981 6982
imp 3145 89
imp 6940 1026
imp 6984 6985
all 6986
spec 1272 127 2407
spec 6987 1 6988
spec 6983 598 6989
mp 6980 6990 2407
= 1 1063
subst 6992 339 5 2407 4793
mp 6904 2407 2407
intro 6994
intro 6995
mp 6907 2407 6996
intro 6997
dne 6998
subst 6811 5 339 6993 6999
mp 6979 6991 7000
mp 2200 6974 7001
= 6975 6791
imp 7003 89
all 7004
imp 7005 89
spec 6983 450 6989
mp 6980 7007 2407
mp 6897 2407 2407
intro 7009
intro 7010
mp 6900 6913 7011
intro 7012
dne 7013
subst 6891 5 339 6993 7014
mp 7006 7008 7015
mp 1285 7002 7016
mp 454 6945 7017
subst 6928 339 5 2407 7018
mp 6872 6923 7019
mp 6868 2407 7020
intro 7021
gen 7022
mp 1002 6863 7023
intro 7024
dne 7025
mp 6828 2407 7026
intro 7027
gen 7028
mp 6806 6824 7029
intro 7030
dne 7031
mp 1309 2407 7032
intro 7033
= 1 1305
= 2823 0
spec 49 17 2407
subst 7036 0 5 6497 7037
refl 2854
law 7039
subst 7035 2854 0 7038 7040
spec 102 1 2407
subst 1026 0 2854 7041 7042
mp 1309 2407 7043
intro 7044
mp 6478 7034 7045
intro 7046
dne 7047
intro 7048
intro 7049
intro 7050
gen 7051
gen 7052
gen 7053
gen 7054
gen 7055
mp 1317 6775 7056
intro 7057
spec 341 1 2407
= 142 208
imp 7060 89
all 7061
spec 213 127 2407
mp 6980 7063 2407
= 163 17
* 163 208
= 7066 235
* 161 208
* 127 208
= 7068 7069
= 161 127
imp 7070 7071
* 450 127
* 7073 208
= 7074 236
= 7073 5
imp 7075 7076
all 7077
spec 244 163 2407
spec 7078 17 7079
spec 7072 1 7080
* 161 1
= 7082 339
* 161 450
= 7084 1
* 1159 5
* 4850 17
= 7087 1
spec 4529 17 4530
subst 7088 161 1300 7089 2407
* 5 5779
= 1 7087
* 5779 5
* 6864 17
= 7094 1
* 127 2825
* 142 1295
= 7097 1
* 2819 142
* 1300 1
* 17 1065
= 7100 7101
* 163 1
* 127 59
= 7103 7104
all 7105
spec 86 5 2407
spec 7106 127 7107
spec 7102 142 7108
* 163 142
= 7084 4528
refl 7110
law 7112
subst 7111 163 2819 2834 7113
= 1 7084
* 142 70
= 7082 7116
* 1030 1
* 450 59
= 7118 7119
all 7120
spec 86 127 2407
spec 7121 5 7122
spec 7117 142 7123
subst 7115 7110 7096 7124 7113
subst 7098 7110 7099 7114 7125
subst 7098 7099 7091 7109 7126
* 127 1063
* 142 2483
= 7129 1065
spec 4529 5 4530
refl 7128
law 7132
subst 7130 1063 2825 7131 7133
* 6864 1
* 142 1032
= 7135 7136
spec 7121 142 7122
spec 7137 5 7138
subst 7095 7128 7096 7134 7139
subst 7095 7096 7091 7127 7140
= 7087 2845
spec 4529 127 4530
refl 7086
law 7144
subst 7142 1159 5779 7143 7145
subst 7088 7093 7091 7141 7146
subst 7092 7086 7091 7147 7145
subst 7085 7099 7091 7109 7114
subst 7085 7091 7086 7148 7149
subst 7085 7086 1300 7090 7150
subst 7083 142 208 2407 7151
mp 7067 7081 7152
mp 7065 2407 7153
intro 7154
gen 7155
mp 7062 7064 7156
intro 7157
dne 7158
mp 1023 7059 7159
intro 7160
mp 343 2407 7161
intro 7162
gen 7163
mp 1262 2407 7164
intro 7165
dne 7166
intro 7167
intro 7168
gen 7169
gen 7170
gen 7171
mp 1273 7058 7172
intro 7173
* 1159 1
= 7175 161
imp 7176 89
all 7177
imp 7178 89
spec 7177 1 2407
= 7086 1
* 127 70
* 142 163
= 7183 1065
refl 7182
law 7185
subst 7184 70 5 2407 7186
* 1 1305
= 1 7183
= 7183 1
* 127 2845
* 142 2819
= 7192 1
* 1 434
* 5 1159
= 7195 59
spec 2832 17 2833
refl 7194
law 7198
subst 7196 434 1305 7197 7199
* 2823 17
spec 2840 17 2842
* 339 17
* 1063 127
= 7204 2823
refl 7203
law 7206
subst 7205 339 2823 2847 7207
= 1 7204
* 142 59
= 6975 7210
spec 7121 1 7122
spec 7211 17 7212
subst 7209 7203 7191 7213 7207
subst 7193 7203 7201 7208 7214
subst 7193 7201 7194 7202 7215
subst 7193 7194 7188 7200 7216
subst 7184 70 2845 4539 7186
subst 7190 7191 7188 7217 7218
subst 7189 7182 7188 7219 7186
* 1305 1
= 7093 1
* 17 2823
= 7096 1
* 2845 127
* 2819 1
* 5 339
= 7226 7227
spec 85 17 2841
spec 7228 127 7229
* 70 127
= 7110 2831
refl 7231
law 7233
subst 7232 70 2845 4539 7234
= 1 7110
all 7211
spec 86 17 2407
spec 7237 1 7238
spec 7105 127 7239
subst 7236 7231 7223 7240 7234
subst 7224 7231 7225 7235 7241
subst 7224 7225 7188 7230 7242
* 17 339
= 7128 339
refl 7244
law 7246
subst 7245 339 2823 2847 7247
* 5779 1
* 127 1065
= 7249 7250
spec 7237 127 7238
spec 7251 1 7252
subst 7222 7244 7223 7248 7253
subst 7222 7223 7188 7243 7254
= 7086 64
refl 1259
law 7257
subst 7256 434 1305 7197 7258
subst 7181 7221 7188 7255 7259
subst 7181 7188 7182 7220 7260
subst 7181 7182 163 7187 7261
mp 1260 7180 7262
intro 7263
mp 7179 2407 7264
intro 7265
gen 7266
mp 1025 2407 7267
intro 7268
dne 7269
intro 7270
gen 7271
gen 7272
gen 7273
mp 1267 7174 7274
intro 7275
= 1032 127
imp 7277 89
all 7278
imp 7279 89
= 7210 17
spec 7278 59 2407
* 450 69
= 7283 1
* 2483 5
= 7285 1
= 7285 64
refl 6975
law 7288
subst 7287 1063 127 2407 7289
subst 7286 339 17 2407 7290
= 1 7285
* 450 70
= 6929 7293
* 6936 1
* 598 59
= 7295 7296
all 7297
spec 86 142 2407
spec 7298 5 7299
spec 7294 1 7300
subst 7292 6975 7210 7301 7289
subst 7284 6975 17 7291 7302
mp 7281 7282 7303
intro 7304
mp 7280 2407 7305
intro 7306
gen 7307
mp 342 2407 7308
intro 7309
dne 7310
mp 3734 2407 7311
intro 7312
gen 7313
mp 342 2407 7314
intro 7315
dne 7316
intro 7317
intro 7318
gen 7319
gen 7320
gen 7321
mp 1258 7276 7322
intro 7323
= 25 17
imp 7325 89
all 7326
imp 7327 89
= 128 127
imp 7329 89
all 7330
imp 7331 89
imp 454 974
all 7333
imp 7334 89
imp 369 7335
imp 7336 89
imp 7337 89
imp 583 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7332 7343
= 25 142
imp 7345 89
all 7346
imp 7347 89
imp 7348 1247
all 7349
spec 1250 5 2407
spec 7350 5 7351
spec 7344 1 7352
spec 107 5 2407
mp 7328 7353 7354
gen 7355
gen 7356
mp 1253 7324 7357
intro 7358
= 25 384
imp 7360 89
all 7361
imp 7362 89
imp 7363 1247
all 7364
all 7365
imp 1250 7366
all 7367
imp 5561 1247
all 7369
all 7370
ind 1250
imp 502 910
all 7373
imp 7374 89
imp 92 7375
imp 7376 89
imp 7377 89
imp 369 7378
imp 7379 89
spec 1245 1 2407
= 70 17
imp 7382 89
all 7383
imp 7384 89
imp 502 502
imp 369 7386
all 7387
imp 7388 89
imp 7385 7389
imp 7390 89
imp 7391 89
imp 1026 7392
imp 7393 89
spec 908 5 2407
mp 5561 7395 2407
subst 955 5 0 7396 4496
spec 918 1 2407
subst 7394 0 5 7397 7398
mp 7380 7381 7399
intro 7400
intro 7401
gen 7402
gen 7403
mp 7371 7372 7404
imp 934 1382
= 937 17
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 509 7411
imp 7412 89
imp 579 7413
imp 7414 89
imp 7406 7415
imp 7416 89
imp 7417 89
all 7418
spec 972 1 2407
spec 971 5 7420
imp 1238 89
all 7422
imp 7423 89
imp 1116 89
all 7425
= 25 450
imp 7427 89
all 7428
imp 7429 89
imp 7430 1247
= 25 598
imp 7432 89
all 7433
imp 7434 89
imp 7435 1247
all 7436
spec 7437 1 2407
spec 7431 17 7438
= 7 647
imp 7440 89
all 7441
imp 7442 89
spec 353 1 2407
spec 352 127 7444
= 128 647
imp 7446 89
all 7447
imp 7448 89
imp 721 201
imp 1218 7450
= 751 17
imp 7452 89
all 7453
imp 7454 89
imp 123 6043
imp 7455 7456
all 7457
spec 140 208 2407
spec 7458 17 7459
spec 7451 384 7460
mp 7414 2407 2407
intro 7462
intro 7463
mp 7416 2407 7464
intro 7465
dne 7466
= 0 17
imp 7468 89
= 2 127
imp 7470 89
all 7471
imp 7472 89
spec 6586 17 6587
spec 112 17 2407
mp 7473 7474 7475
subst 206 0 17 2407 6592
mp 934 2407 7477
intro 7478
mp 7469 7476 7479
mp 579 7467 7480
mp 509 2407 2407
intro 7482
intro 7483
mp 7412 7481 7484
intro 7485
dne 7486
mp 509 7461 7487
mp 7449 7488 2407
mp 7443 7445 7489
mp 449 7439 7490
imp 1285 1100
all 7492
imp 7493 89
imp 583 7494
imp 7495 89
imp 7496 89
imp 454 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
spec 7500 1 2407
= 17 127
imp 1540 7504
+ 1032 127
= 7506 142
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 1158 7511
imp 7512 89
imp 3754 7513
imp 7514 89
imp 7505 7515
imp 7516 89
imp 1285 369
imp 583 7518
all 7519
imp 7520 89
imp 454 7521
imp 7522 89
imp 7523 89
imp 502 7524
imp 7525 89
imp 7526 7499
imp 7517 7527
= 5 142
imp 3145 7529
= 317 598
imp 7531 89
all 7532
imp 7533 89
+ 2283 17
= 7535 450
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 769 7540
imp 7541 89
imp 7534 7542
imp 7543 89
imp 7530 7544
imp 7545 89
imp 2200 369
imp 502 7547
all 7548
imp 7549 89
imp 1285 7550
imp 7551 89
imp 7552 89
imp 369 7553
imp 7554 89
imp 2200 7518
all 7556
imp 7557 89
imp 454 7558
imp 7559 89
imp 7560 89
imp 1285 7561
imp 7562 89
imp 7555 7563
imp 7546 7564
all 7565
imp 3249 1213
= 317 605
imp 7568 89
all 7569
imp 7570 89
+ 2352 17
= 7572 127
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 1445 7577
imp 7578 89
imp 7571 7579
imp 7580 89
imp 7567 7581
imp 7582 89
imp 2302 369
imp 502 7584
all 7585
imp 7586 89
imp 2200 7587
imp 7588 89
imp 7589 89
imp 369 7590
imp 7591 89
imp 2302 983
all 7593
imp 7594 89
imp 502 7595
imp 7596 89
imp 7597 89
imp 2200 7598
imp 7599 89
imp 7592 7600
imp 7583 7601
all 7602
all 7603
spec 1243 127 2407
spec 7604 17 7605
spec 7566 5 7606
spec 7528 1 7607
mp 1230 7608 2407
mp 1116 7609 2407
mp 1238 7503 7610
intro 7611
mp 7502 2407 7612
intro 7613
gen 7614
mp 7426 7491 7615
intro 7616
dne 7617
mp 7424 2407 7618
intro 7619
gen 7620
mp 7419 7421 7621
intro 7622
dne 7623
mp 1247 2407 7624
intro 7625
subst 7394 0 5 6497 7398
mp 7380 7381 7627
intro 7628
mp 1247 2407 7629
intro 7630
mp 6478 7626 7631
intro 7632
dne 7633
intro 7634
gen 7635
gen 7636
intro 7637
gen 7638
mp 7368 7405 7639
mp 1251 7359 7640
intro 7641
imp 454 7518
all 7643
imp 7644 89
imp 454 7645
imp 7646 89
imp 7647 89
imp 583 7648
imp 7649 89
imp 7650 7499
imp 1285 974
all 7652
imp 7653 89
imp 369 7654
imp 7655 89
imp 7656 89
imp 454 7657
imp 7658 89
imp 502 7518
all 7660
imp 7661 89
imp 454 7662
imp 7663 89
imp 7664 89
imp 369 7665
imp 7666 89
imp 7659 7667
all 7668
spec 994 17 2407
spec 7669 127 7670
spec 7651 1 7671
+ 142 1032
= 1041 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
+ 142 6936
+ 450 2283
= 7681 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7526 7650
imp 7689 7690
* 605 5
+ 450 7692
+ 127 2352
= 7693 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 454 7547
all 7702
imp 7703 89
imp 1285 7704
imp 7705 89
imp 7706 89
imp 583 7707
imp 7708 89
imp 7709 7555
imp 7701 7710
all 7711
* 776 5
+ 142 7713
+ 127 2393
= 7714 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 583 7584
all 7723
imp 7724 89
imp 2200 7725
imp 7726 89
imp 7727 89
imp 502 7728
imp 7729 89
imp 7730 7592
imp 7722 7731
all 7732
all 7733
spec 1121 127 2407
spec 7734 5 7735
spec 7712 17 7736
spec 7691 1 7737
imp 1540 935
+ 1032 5
= 7740 142
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 1168 7745
imp 7746 89
imp 3754 7747
imp 7748 89
imp 7739 7749
imp 7750 89
+ 17 6936
= 7752 7682
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7751 7759
imp 954 2103
= 957 450
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 465 7766
imp 7767 89
imp 326 7768
imp 7769 89
imp 7761 7770
imp 7771 89
+ 598 339
= 1014 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7772 7780
all 7781
spec 1210 17 2407
spec 7782 127 7783
spec 7760 5 7784
mp 1230 7785 2407
mp 7680 7738 7786
mp 1116 7787 2407
mp 1108 7672 7788
intro 7789
intro 7790
gen 7791
gen 7792
gen 7793
gen 7794
mp 1244 7642 7795
intro 7796
imp 934 206
= 6551 142
imp 7799 89
imp 1127 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 579 7805
imp 7806 89
imp 7798 7807
imp 7808 89
imp 7809 89
all 7810
= 920 450
imp 7812 89
imp 509 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 326 7818
imp 7819 89
imp 1145 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
spec 1153 17 2407
spec 7825 5 7826
+ 450 1065
= 1064 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
spec 7833 1 2407
+ 5 70
+ 127 6606
= 7837 7838
spec 1202 0 2407
= 1014 1
+ 163 17
= 7842 1
* 127 0
+ 142 7844
= 1 7845
= 7845 1
+ 127 0
add0 127
law 7849
= 7845 143
refl 7838
law 7852
subst 7851 6606 0 6608 7853
subst 7847 7848 127 7850 7854
subst 7846 7838 127 7855 7853
= 5 127
imp 934 7857
+ 339 17
= 7859 142
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 826 7864
imp 7865 89
imp 579 7866
imp 7867 89
imp 7858 7868
imp 7869 89
imp 1212 954
= 162 450
imp 7872 89
imp 1168 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 445 7878
imp 7879 89
imp 7871 7880
imp 7881 89
imp 1212 2103
+ 1065 5
= 7884 450
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 1127 7889
imp 7890 89
imp 445 7891
imp 7892 89
imp 7883 7893
imp 7894 89
imp 7895 7799
imp 7882 7896
imp 1540 954
= 7 598
imp 7899 89
all 7900
imp 7901 89
+ 2483 1
= 7903 598
imp 7904 89
imp 7902 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 3754 7910
imp 7911 89
imp 7898 7912
imp 7913 89
imp 1540 1864
= 7740 598
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 1168 7920
imp 7921 89
imp 3754 7922
imp 7923 89
imp 7915 7924
imp 7925 89
imp 7926 1170
imp 7914 7927
all 7928
= 1128 605
imp 7930 89
imp 1127 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 579 7936
imp 7937 89
imp 1123 7938
imp 7939 89
imp 934 2201
= 937 605
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 509 7946
imp 7947 89
imp 579 7948
imp 7949 89
imp 7941 7950
imp 7951 89
= 920 598
imp 7952 7953
imp 7940 7954
all 7955
all 7956
spec 1198 127 2407
spec 7957 17 7958
spec 7929 1 7959
spec 7897 5 7960
mp 7809 7961 2407
mp 7870 7962 2407
subst 7843 127 7838 7856 7963
+ 2845 5
= 1 7842
= 7842 42
refl 957
law 7968
subst 7967 70 2845 4539 7969
subst 7966 957 7965 7970 7969
+ 5 2845
spec 4466 2845 4467
= 1014 25
refl 7837
law 7975
subst 7974 70 2845 4539 7976
subst 7841 7972 7965 7973 7977
subst 7841 7965 957 7971 7978
subst 7841 957 7838 7964 7979
mp 7839 7840 7980
intro 7981
mp 1204 7836 7982
intro 7983
mp 7835 2407 7984
intro 7985
gen 7986
mp 7811 7827 7987
intro 7988
dne 7989
intro 7990
gen 7991
gen 7992
gen 7993
mp 1211 7797 7994
intro 7995
imp 1212 934
+ 1159 1
= 7998 450
imp 7999 89
imp 1168 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 445 8005
imp 8006 89
imp 7997 8007
imp 8008 89
imp 7895 1132
imp 8009 8010
imp 445 8011
imp 7926 1173
imp 7914 8013
imp 3754 8014
all 8015
imp 7953 89
imp 509 8017
imp 8018 89
imp 7952 8019
imp 7940 8020
imp 579 8021
all 8022
all 8023
spec 1192 127 2407
spec 8024 17 8025
spec 8016 5 8026
spec 8012 1 8027
mp 579 8028 7480
mp 1139 8029 2407
mp 948 8030 2407
mp 921 2407 2407
intro 8032
intro 8033
mp 923 8031 8034
intro 8035
dne 8036
mp 921 2407 8037
intro 8038
= 531 1
mp 936 2407 2407
intro 8041
intro 8042
mp 947 2407 8043
intro 8044
dne 8045
mp 934 8046 2407
spec 3 1 2407
= 531 13
= 434 1
spec 49 5 2407
= 434 2845
subst 8052 17 0 2407 5818
subst 8050 6535 0 8051 8053
refl 920
law 8055
subst 8049 69 0 8054 8056
subst 8040 2 1 8048 8057
subst 8040 1 127 8047 8058
mp 921 2407 8059
intro 8060
mp 1268 8039 8061
intro 8062
dne 8063
intro 8064
intro 8065
gen 8066
gen 8067
gen 8068
gen 8069
mp 1199 7996 8070
intro 8071
mp 1136 2407 2407
intro 8073
intro 8074
mp 1138 2407 8075
intro 8076
dne 8077
mp 579 8078 2407
= 531 142
imp 8080 89
imp 1218 8081
imp 8082 89
= 1219 450
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 1218 8088
imp 8089 89
imp 1158 8085
imp 8091 89
+ 4850 1
= 8093 598
imp 8094 89
imp 7902 8095
imp 8096 89
imp 1213 89
imp 6340 8098
+ 1159 5
= 8100 450
imp 8101 89
imp 597 8102
imp 8103 89
= 751 598
imp 8105 89
all 8106
imp 8107 89
+ 4850 17
= 8109 598
imp 8110 89
imp 8108 8111
imp 8112 89
+ 1030 1
= 8114 598
imp 8115 89
imp 7902 8116
imp 8117 89
= 142 5
imp 8119 1176
imp 8120 89
imp 8118 8121
imp 8113 8122
= 648 605
imp 8124 89
all 8125
imp 8126 89
+ 4853 127
= 8128 605
imp 8129 89
imp 8127 8130
imp 8131 89
= 7 605
imp 8133 89
all 8134
imp 8135 89
+ 6936 1
= 8137 605
imp 8138 89
imp 8136 8139
imp 8140 89
imp 6340 89
imp 5120 8142
imp 8143 89
imp 8141 8144
imp 8132 8145
all 8146
* 605 598
+ 8148 17
= 8149 776
imp 8150 89
imp 2387 8151
imp 8152 89
= 7 776
imp 8154 89
all 8155
imp 8156 89
+ 7692 1
= 8158 776
imp 8159 89
imp 8157 8160
imp 8161 89
= 598 5
imp 8163 1176
imp 8164 89
imp 8162 8165
imp 8153 8166
all 8167
all 8168
= 751 809
imp 8170 89
all 8171
imp 8172 89
* 776 127
+ 8174 17
= 8175 809
imp 8176 89
imp 8173 8177
imp 8178 89
= 7 809
imp 8180 89
all 8181
imp 8182 89
+ 7713 1
= 8184 809
imp 8185 89
imp 8183 8186
imp 8187 89
imp 8188 1178
imp 8179 8189
all 8190
all 8191
all 8192
= 1160 1548
imp 8194 89
imp 1158 8195
imp 8196 89
= 1169 1548
imp 8198 89
imp 1168 8199
imp 8200 89
imp 8201 1178
imp 8197 8202
all 8203
all 8204
all 8205
all 8206
spec 1185 450 2407
spec 8207 142 8208
spec 8193 127 8209
spec 8169 5 8210
spec 8147 1 8211
spec 8123 17 8212
mp 8104 8213 2407
mp 8092 8214 2407
mp 1213 2407 2407
intro 8216
intro 8217
mp 8099 8215 8218
intro 8219
dne 8220
subst 8097 5 17 8221 2407
intro 8222
mp 1158 2407 2407
mp 8084 8224 2407
intro 8225
mp 8092 8223 8226
mp 1164 2407 8227
intro 8228
gen 8229
mp 8086 2407 8230
intro 8231
dne 8232
intro 8233
mp 8087 2407 2407
intro 8235
intro 8236
mp 8089 2407 8237
intro 8238
dne 8239
mp 8087 8234 8240
intro 8241
mp 1218 2407 2407
intro 8243
intro 8244
mp 8089 2407 8245
intro 8246
dne 8247
mp 1218 8242 8248
intro 8249
imp 1212 7529
imp 445 8090
imp 8252 89
imp 8251 8253
mp 8252 2407 2407
intro 8255
intro 8256
mp 8254 2407 8257
intro 8258
dne 8259
mp 445 8260 2407
mp 8090 8250 8261
intro 8262
mp 1129 2407 2407
intro 8264
intro 8265
mp 1131 2407 8266
intro 8267
dne 8268
mp 1129 8263 8269
intro 8270
mp 1127 2407 2407
intro 8272
intro 8273
mp 1131 2407 8274
intro 8275
dne 8276
mp 1127 8271 8277
intro 8278
mp 1132 8279 2407
mp 8083 2407 8280
intro 8281
gen 8282
mp 1134 8079 8283
intro 8284
dne 8285
intro 8286
intro 8287
intro 8288
gen 8289
gen 8290
gen 8291
gen 8292
mp 1193 8072 8293
intro 8294
= 450 208
imp 8296 89
all 8297
spec 423 142 2407
= 317 384
imp 8300 89
all 8301
imp 8302 89
= 317 647
imp 8304 89
all 8305
imp 8306 89
imp 6053 330
imp 8307 8308
spec 3676 183 3677
spec 8309 142 8310
imp 112 321
spec 190 0 2407
spec 8312 17 8313
mp 7473 8314 7475
mp 8303 8311 8315
intro 8224
intro 8317
mp 1163 2407 8318
intro 8319
dne 8320
mp 1158 8316 8321
mp 3754 8299 8322
= 142 17
imp 1174 89
imp 8324 8325
imp 8326 89
= 648 6
imp 8328 89
all 8329
imp 8330 89
* 208 142
+ 8332 127
= 8333 598
imp 8334 89
imp 8331 8335
imp 8336 89
* 208 17
+ 8338 5
= 8339 598
imp 8340 89
imp 188 8341
imp 8342 89
= 128 450
imp 8344 89
all 8345
imp 8346 89
= 1875 127
imp 8348 89
all 8349
imp 8350 89
= 8 598
imp 8352 89
all 8353
imp 8354 89
imp 8355 5080
imp 5623 8356
spec 229 142 2407
spec 8357 17 8358
= 751 183
imp 8360 89
all 8361
imp 8362 89
* 6 127
+ 8364 17
= 8365 605
+ 58 142
= 8367 605
imp 8368 449
imp 8366 8369
imp 8363 8370
= 648 384
imp 8372 89
all 8373
imp 8374 89
+ 282 127
= 8376 776
+ 1476 450
= 8378 776
imp 8379 219
imp 8377 8380
imp 8375 8381
all 8382
= 1558 647
imp 8384 89
all 8385
imp 8386 89
+ 4007 142
= 8388 809
= 673 809
imp 8390 219
imp 8389 8391
imp 8387 8392
all 8393
all 8394
= 655 1548
= 658 1548
imp 8397 219
imp 8396 8398
imp 653 8399
all 8400
all 8401
all 8402
= 655 1691
= 658 1691
imp 8405 219
imp 8404 8406
imp 653 8407
all 8408
all 8409
all 8410
all 8411
spec 667 598 2407
spec 8412 1 8413
spec 8403 5 8414
spec 8395 127 8415
spec 8383 17 8416
spec 8371 142 8417
mp 188 8418 2407
mp 8340 8419 2407
mp 8334 8420 2407
mp 8351 8359 8421
= 1558 183
imp 8423 89
all 8424
imp 8425 89
* 6 450
+ 8427 142
= 8428 605
+ 58 17
= 8430 605
imp 8431 8355
imp 8429 8432
imp 8426 8433
= 2310 384
imp 8435 89
all 8436
imp 8437 89
+ 282 450
= 8439 776
+ 1476 127
= 8441 776
imp 8442 219
imp 8440 8443
imp 8438 8444
all 8445
= 1535 647
imp 8447 89
all 8448
imp 8449 89
+ 4007 598
= 8451 809
imp 8452 8391
imp 8450 8453
all 8454
all 8455
spec 8403 127 8414
spec 8456 5 8457
spec 8446 142 8458
spec 8434 17 8459
mp 8331 8460 2407
mp 8334 8461 2407
mp 8340 8462 2407
mp 8347 8422 8463
mp 8324 2407 8464
+ 8332 5
= 8333 8466
= 4398 42
imp 8468 8324
spec 5122 5 5123
spec 8469 8332 8470
= 8428 1
= 8365 8430
subst 1864 142 17 8464 5136
refl 8339
law 8475
subst 8473 17 142 8474 8476
= 1 8365
subst 8478 8339 598 2407 8476
subst 4928 8339 8466 8477 8479
subst 8472 598 8466 8480 2407
mp 8467 8471 8481
mp 1174 8465 8482
intro 8483
intro 8484
mp 8340 2407 2407
intro 8486
intro 8487
mp 8342 2407 8488
intro 8489
dne 8490
mp 8340 8485 8491
intro 8492
mp 188 2407 2407
intro 8494
intro 8495
mp 8342 2407 8496
intro 8497
dne 8498
mp 188 8493 8499
intro 8500
+ 2823 17
= 8502 605
imp 8503 89
imp 6043 8504
imp 8505 89
subst 8506 450 208 2407 2407
mp 8343 8501 8507
intro 8508
mp 8334 2407 2407
intro 8510
intro 8511
mp 8336 2407 8512
intro 8513
dne 8514
mp 8334 8509 8515
intro 8516
mp 8331 2407 2407
intro 8518
intro 8519
mp 8336 2407 8520
intro 8521
dne 8522
mp 8331 8517 8523
intro 8524
= 1558 5
imp 8526 89
all 8527
imp 8528 89
+ 4528 142
= 8530 605
imp 8531 89
imp 8529 8532
imp 8533 89
subst 8534 450 208 2407 2407
mp 8337 8525 8535
mp 8327 2407 8536
intro 8537
gen 8538
mp 8298 8323 8539
intro 8540
dne 8541
intro 8542
intro 8543
gen 8544
gen 8545
gen 8546
gen 8547
gen 8548
gen 8549
mp 1186 8295 8550
intro 8551
= 920 142
imp 8553 89
imp 509 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 330 8562
spec 932 5 2407
spec 8563 1 8564
mp 330 8565 6596
imp 7811 89
imp 1212 206
imp 1173 89
all 8569
imp 8570 89
imp 445 8571
imp 8572 89
imp 8568 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
spec 8576 5 2407
imp 1132 8009
imp 1173 7914
all 8581
imp 8019 7940
all 8583
all 8584
spec 1143 127 2407
spec 8585 17 8586
spec 8582 5 8587
spec 8580 1 8588
mp 924 8589 2407
mp 1139 8579 8590
intro 8591
mp 8578 2407 8592
intro 8593
gen 8594
mp 926 2407 8595
intro 8596
dne 8597
mp 8567 2407 8598
intro 8599
gen 8600
mp 929 8566 8601
intro 8602
dne 8603
mp 1152 2407 8604
intro 8605
= 0 0
imp 206 8607
* 5 0
+ 8609 1
= 8610 17
imp 8611 89
imp 465 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 330 8617
imp 8618 89
imp 8608 8619
imp 8620 89
spec 1150 0 2407
intro 6592
mp 8608 2407 8623
imp 330 6584
spec 204 0 2407
spec 8625 1 8626
mp 330 8627 2407
mp 6583 8628 6516
intro 8629
dne 8630
intro 8631
mp 8618 8624 8632
intro 8633
mp 8621 8622 8634
intro 8635
mp 1152 2407 8636
intro 8637
mp 207 8606 8638
intro 8639
dne 8640
gen 8641
gen 8642
mp 1154 8552 8643
intro 8644
spec 8625 17 8626
= 317 183
imp 8647 89
all 8648
imp 8649 89
imp 201 330
imp 8650 8651
spec 3676 208 3677
spec 8652 17 8653
spec 8312 1 8313
mp 112 8655 6589
mp 321 8654 8656
mp 923 2407 7484
intro 8658
dne 8659
mp 509 8657 8660
mp 579 8646 8661
subst 935 17 0 2407 4789
mp 7468 8662 8663
intro 8664
dne 8665
intro 8666
mp 1123 2407 8667
spec 1133 1 2407
mp 924 8669 2407
intro 8670
intro 8671
mp 1136 8668 8672
intro 8673
intro 8674
gen 8675
gen 8676
gen 8677
gen 8678
mp 1144 8645 8679
intro 8680
+ 127 69
+ 0 70
= 8682 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
spec 1028 1 2407
spec 1027 5 8691
+ 142 69
= 8693 8683
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
+ 142 70
= 8682 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
+ 142 163
+ 450 339
= 8709 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
+ 450 163
+ 17 339
= 8718 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
= 8709 8719
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8726 8733
imp 8717 8734
+ 450 1063
= 8736 1075
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
= 8736 1066
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 1073 8750
imp 8743 8751
all 8752
spec 1061 1 2407
spec 1060 5 8754
spec 8753 17 8755
spec 8735 0 8756
+ 127 70
= 8693 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
= 1014 8710
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8726 8772
spec 1085 1 2407
spec 1084 17 8774
spec 8773 5 8775
= 70 450
imp 8777 89
all 8778
imp 8779 89
+ 450 6936
+ 17 2283
= 8781 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 8726
imp 8780 8790
= 339 598
imp 8792 89
all 8793
imp 8794 89
+ 127 7692
+ 17 2352
= 8796 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 1073
imp 8795 8805
all 8806
spec 1095 1 2407
spec 1094 127 8808
spec 8807 17 8809
spec 8791 5 8810
mp 1105 2407 2407
intro 8812
intro 8813
mp 1107 2407 8814
intro 8815
dne 8816
mp 583 2407 2407
intro 8818
intro 8819
mp 1104 8817 8820
intro 8821
dne 8822
mp 583 8811 8823
mp 1040 8824 2407
mp 8765 8776 8825
mp 8708 8757 8826
spec 1098 1 2407
spec 1097 17 8828
mp 502 2407 2407
intro 8830
intro 8831
mp 1107 2407 8832
intro 8833
dne 8834
mp 502 8829 8835
mp 8700 8827 8836
mp 8690 8692 8837
mp 369 2407 8838
mp 583 2407 8823
imp 1285 502
imp 454 8841
all 8842
imp 8843 89
imp 8780 8844
imp 8845 89
imp 8846 89
imp 6729 8847
mp 8846 2407 2407
intro 8849
intro 8850
mp 8848 2407 8851
intro 8852
dne 8853
mp 8843 2407 2407
intro 8855
intro 8856
mp 8845 8854 8857
intro 8858
dne 8859
spec 8842 1 8860
+ 450 69
= 8862 8683
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
spec 1027 127 8691
= 8862 8701
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
+ 598 163
= 8878 8710
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
= 8878 8719
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8726 8892
imp 8885 8893
+ 605 1063
= 8895 1075
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
= 8895 1066
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 1073 8909
imp 8902 8910
all 8911
spec 1060 127 8754
spec 8912 17 8913
spec 8894 0 8914
+ 450 70
= 8693 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
spec 8773 127 8775
= 70 598
imp 8925 89
all 8926
imp 8927 89
= 7693 8797
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 8726
imp 8928 8936
= 339 605
imp 8938 89
all 8939
imp 8940 89
+ 127 7713
+ 17 2393
= 8942 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 1073
imp 8941 8951
all 8952
spec 1094 142 8808
spec 8953 17 8954
spec 8937 127 8955
mp 454 8956 2407
+ 142 2283
= 8781 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
+ 598 7692
= 8966 8797
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
+ 17 7692
+ 598 2352
= 8974 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8973 8982
+ 17 7713
= 8984 7715
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8950 8991
all 8992
spec 1085 142 2407
spec 8993 127 8994
spec 8983 17 8995
mp 8965 8996 2407
mp 7689 8957 8997
mp 8923 8924 8998
mp 8877 8915 8999
mp 502 8829 2407
mp 8700 9000 9001
mp 8869 8870 9002
mp 583 8861 9003
mp 454 9004 2407
intro 9005
intro 9006
gen 9007
mp 1110 8840 9008
intro 9009
mp 1113 8839 9010
intro 9011
intro 9012
intro 9013
gen 9014
gen 9015
gen 9016
gen 9017
mp 1122 8681 9018
intro 9019
+ 0 1065
= 1064 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
+ 17 7844
= 9029 1015
imp 9030 89
all 9031
imp 9032 89
spec 9026 0 2407
+ 5 6606
= 9035 8683
spec 9031 1 2407
= 9029 1
+ 0 163
= 1 9039
= 9039 1
+ 0 2845
spec 3 2845 2407
= 9039 2
refl 8683
law 9045
subst 9044 70 2845 4539 9046
subst 9041 9042 2845 9043 9047
subst 9040 8683 2845 9048 9046
subst 6599 2845 8683 9049 4539
subst 1175 70 8683 9050 6615
= 9029 25
refl 9035
law 9053
subst 9052 6606 0 6608 9054
subst 9038 4472 5 4477 9055
subst 9038 5 8683 9051 9056
mp 9036 9037 9057
intro 9058
mp 9033 9034 9059
intro 9060
mp 9028 2407 9061
intro 9062
gen 9063
mp 1025 2407 9064
intro 9065
dne 9066
intro 9067
gen 9068
gen 9069
mp 1099 9020 9070
intro 9071
+ 127 2283
= 7681 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
+ 142 2352
= 7693 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
+ 598 7713
+ 450 2393
= 9089 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
* 605 434
+ 450 9098
= 9099 9081
imp 9100 89
all 9101
imp 9102 89
spec 9095 69 2407
* 598 69
+ 142 9105
* 598 70
+ 127 9107
= 9106 9108
spec 9101 70 2407
= 9099 1
* 2494 5
+ 142 9112
* 605 127
* 9114 17
+ 450 9115
= 9116 1
+ 450 2494
= 9118 1
= 7681 1
+ 127 6935
* 9114 5
+ 142 9122
= 9123 1
* 17 598
* 1 9125
+ 9126 127
* 605 163
+ 142 9128
= 1 9129
= 9129 1
+ 127 9126
spec 4399 9126 4400
= 9129 143
= 9128 1
* 598 2845
* 605 2819
= 9137 1
* 1 2494
* 5 9114
= 9140 59
* 1 605
= 2352 9142
spec 66 598 2407
spec 9143 17 9144
refl 9139
law 9146
subst 9141 2494 9125 9145 9147
* 1 598
* 9149 17
* 5 605
* 9151 1
* 5 2352
= 9152 9153
spec 85 598 2841
spec 9154 17 9155
* 2283 17
* 7692 127
= 9158 2823
spec 9143 1 9144
refl 9157
law 9161
subst 9159 2283 9149 9160 9162
= 1 9158
* 7692 1
* 605 59
= 9165 9166
* 7713 1
* 776 59
= 9168 9169
all 9170
spec 86 598 2407
spec 9171 1 9172
spec 9167 17 9173
subst 9164 9157 9136 9174 9162
subst 9138 9157 9150 9163 9175
subst 9138 9150 9139 9156 9176
subst 9138 9139 9126 9148 9177
= 9128 2352
refl 9107
law 9180
subst 9179 70 2845 4539 9181
subst 9135 9136 9126 9178 9182
refl 9108
law 9184
subst 9134 9107 9126 9183 9185
subst 9131 9132 9127 9133 9186
subst 9130 9108 9127 9187 9185
= 9123 143
= 9122 1
* 9125 1
* 127 605
* 9192 5
= 9193 1
* 17 9149
* 127 9151
= 9196 1
* 2845 598
spec 7228 598 7229
* 70 598
* 163 605
= 9201 9142
refl 9200
law 9203
subst 9202 70 2845 4539 9204
= 1 9201
spec 7105 598 7239
subst 9206 9200 9195 9207 9204
subst 9197 9200 9198 9205 9208
subst 9197 9198 9126 9199 9209
* 17 2283
* 127 7692
= 9212 339
refl 9211
law 9214
subst 9213 2283 9149 9160 9215
* 9192 1
* 127 2352
= 9217 9218
spec 7237 598 7238
spec 9219 1 9220
subst 9194 9211 9195 9216 9221
subst 9194 9195 9126 9210 9222
= 9122 64
refl 6935
law 9225
subst 9224 2494 9125 9145 9226
subst 9190 9191 9126 9223 9227
refl 9121
law 9229
subst 9189 6935 9126 9228 9230
subst 9124 9132 9127 9133 9231
subst 9124 9127 9108 9188 9232
+ 142 64
= 7681 9234
= 1 9114
refl 2494
law 9237
subst 9236 2494 450 2407 9238
refl 1033
law 9240
subst 9235 450 2494 9239 9241
subst 9120 9121 9108 9233 9242
subst 9119 1033 9108 9243 2407
+ 450 2845
= 9116 9245
refl 9113
law 9247
subst 9246 2494 450 2407 9248
subst 9117 1031 9108 9244 9249
* 5 9125
+ 9251 142
= 1 9116
+ 142 9251
spec 4597 9251 4598
= 9116 1875
= 9115 1
* 9125 5
* 9192 17
= 9259 1
* 5 598
* 17 9261
* 17 605
* 127 9263
= 9264 1
* 2854 598
= 7221 7244
spec 7106 17 7107
spec 9267 598 9268
* 69 598
* 434 605
= 9271 9142
refl 9270
law 9273
subst 9272 69 2854 5811 9274
= 1 9271
= 1259 7182
spec 7237 5 7238
spec 9277 598 9278
subst 9276 9270 9262 9279 9274
subst 9265 9270 9266 9275 9280
subst 9265 9266 9251 9269 9281
* 17 6936
* 605 17
* 127 9284
= 9285 339
spec 9143 5 9144
refl 9283
law 9288
subst 9286 6936 9261 9287 9289
spec 9219 5 9220
subst 9260 9283 9262 9290 9291
subst 9260 9262 9251 9282 9292
= 9115 2845
refl 9112
law 9295
subst 9294 2494 9125 9145 9296
subst 9257 9258 9251 9293 9297
subst 9256 9112 9251 9298 9248
subst 9117 9254 9252 9255 9299
subst 9253 9113 9252 9300 9248
= 9099 1875
= 9098 1
* 598 2854
* 605 1305
= 9305 1
* 5 2494
* 17 9114
= 9308 70
refl 9307
law 9310
subst 9309 2494 9125 9145 9311
* 9261 17
* 9263 1
* 17 2352
= 9314 9315
spec 7106 598 7107
spec 9316 17 9317
* 6936 17
* 9284 127
= 9320 2823
refl 9319
law 9322
subst 9321 6936 9261 9287 9323
= 1 9320
* 9284 1
* 605 70
= 9326 9327
spec 9171 5 9172
spec 9328 17 9329
subst 9325 9319 9304 9330 9323
subst 9306 9319 9313 9324 9331
subst 9306 9313 9307 9318 9332
subst 9306 9307 9251 9312 9333
= 9098 2352
refl 9105
law 9336
subst 9335 69 2854 5811 9337
subst 9303 9304 9251 9334 9338
refl 9106
law 9340
subst 9302 9105 9251 9339 9341
subst 9111 9254 9252 9255 9342
subst 9111 9252 9113 9301 9343
subst 9111 9113 9108 9250 9344
mp 9109 9110 9345
intro 9346
mp 9103 9104 9347
intro 9348
mp 9097 2407 9349
intro 9350
gen 9351
mp 1036 2407 9352
intro 9353
dne 9354
mp 9088 2407 9355
intro 9356
gen 9357
mp 1039 2407 9358
intro 9359
dne 9360
mp 9080 2407 9361
intro 9362
gen 9363
mp 1089 2407 9364
intro 9365
dne 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
gen 9372
mp 1096 9072 9373
intro 9374
spec 7687 1 2407
= 1066 1064
spec 7675 5 2407
+ 142 2483
= 1 9379
refl 1064
law 9381
subst 9380 1064 1066 2407 9382
mp 9377 9378 9383
intro 9384
mp 7677 9376 9385
intro 9386
mp 7689 2407 9387
intro 9388
gen 9389
mp 1069 2407 9390
intro 9391
dne 9392
mp 7680 2407 9393
intro 9394
gen 9395
mp 1072 2407 9396
intro 9397
dne 9398
intro 9399
gen 9400
gen 9401
gen 9402
mp 1086 9375 9403
intro 9404
= 8781 9073
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
= 8966 9081
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
+ 605 7713
= 9420 9090
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
* 809 5
+ 776 9428
+ 598 2509
= 9429 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
* 776 148
+ 605 9438
= 9439 9090
imp 9440 89
all 9441
imp 9442 89
spec 9435 150 2407
* 605 150
+ 598 9445
* 605 25
+ 142 9447
= 9446 9448
spec 9441 25 2407
= 9439 1
+ 598 9114
+ 9452 7692
* 776 142
+ 605 9454
* 776 17
+ 9455 9456
= 9457 1
+ 450 9284
+ 9459 7692
+ 598 8174
+ 9461 9456
= 9462 1
+ 7693 9284
+ 598 9456
+ 9465 8174
= 9466 1
+ 9081 9284
+ 450 7713
+ 9469 8174
= 9470 1
+ 9263 142
+ 9142 9472
* 776 150
+ 450 9474
= 1 9475
= 9475 1
+ 9142 9263
+ 142 9478
* 5 776
* 127 776
+ 9480 9481
+ 450 9482
= 9483 1
+ 142 9263
+ 9142 9485
+ 450 9481
+ 9480 9487
+ 9480 1
= 9488 9489
spec 4597 9263 4598
refl 9486
law 9492
subst 9490 9485 9472 9491 9493
+ 450 9489
+ 9480 1875
= 9495 9496
+ 598 8
+ 5 1542
= 9498 9499
all 9500
spec 34 142 2407
spec 9501 9142 9502
spec 9497 9263 9503
subst 9484 9486 9473 9494 9504
= 9475 1875
= 9474 1
* 605 42
* 776 4373
= 9509 1
+ 2352 9284
+ 7713 8174
= 9512 1
+ 9142 9284
+ 9480 8174
= 9515 9489
* 1 776
= 2393 9517
spec 66 605 2407
spec 9518 17 9519
refl 9514
law 9521
subst 9516 9284 9263 9520 9522
+ 1 8174
= 9512 9524
spec 9518 1 9519
refl 9511
law 9527
subst 9525 2352 9142 9526 9528
subst 9513 9514 9478 9523 9529
* 776 8
+ 7713 2393
= 9531 9532
* 809 8
+ 9428 2509
= 9534 9535
all 9536
spec 74 605 2407
spec 9537 1 9538
spec 9533 17 9539
subst 9510 9511 9478 9530 9540
= 9474 2393
+ 1 127
= 128 9543
spec 15 17 2407
spec 9544 1 9545
refl 9447
law 9547
subst 9542 25 42 9546 9548
subst 9507 9508 9478 9541 9549
refl 9448
law 9551
subst 9506 9447 9478 9550 9552
subst 9477 9479 9473 9505 9553
subst 9476 9448 9473 9554 9552
+ 9142 142
+ 9556 9263
+ 9480 450
+ 9558 9481
= 9559 1
+ 9558 1
= 9561 9496
* 17 809
+ 9563 5
+ 9564 1
+ 9563 8
= 9565 9566
all 9567
spec 23 9142 2407
spec 9568 142 9569
spec 9562 9263 9570
subst 9560 9486 9473 9494 9571
+ 9556 9284
+ 9558 8174
= 9574 9561
refl 9573
law 9576
subst 9575 9284 9263 9520 9577
= 9470 9524
= 9469 1
+ 142 9142
spec 4597 9142 4598
= 9469 1875
refl 9081
law 9584
subst 9583 2352 9142 9526 9585
subst 9580 9581 9556 9582 9586
refl 9468
law 9588
subst 9579 9081 9556 9587 9589
subst 9471 9573 9557 9578 9590
subst 9471 9557 9473 9572 9591
subst 9471 9473 9448 9555 9592
= 9466 9524
refl 9464
law 9595
subst 9594 7693 9081 2407 9596
subst 9467 9468 9448 9593 9597
+ 9263 450
+ 9151 9599
= 1 9466
+ 9151 450
+ 9602 9263
* 17 776
+ 9604 598
+ 9605 9481
= 9606 1
+ 450 9263
+ 9151 9608
+ 598 9481
+ 9604 9610
+ 9604 1
= 9611 9612
+ 1 598
= 1542 9614
spec 15 450 2407
spec 9615 9263 9616
refl 9609
law 9618
subst 9613 9608 9599 9617 9619
+ 9605 1
+ 9604 1542
= 9621 9622
* 127 809
+ 9624 5
+ 9625 1
+ 9624 8
= 9626 9627
all 9628
spec 23 9151 2407
spec 9629 450 9630
spec 9623 9263 9631
subst 9607 9609 9600 9620 9632
+ 9602 9284
+ 9605 8174
= 9635 9621
refl 9634
law 9637
subst 9636 9284 9263 9520 9638
= 9465 1
+ 450 9151
spec 9615 9151 9616
= 9465 1542
spec 9518 5 9519
refl 7693
law 9645
subst 9643 7692 9151 9644 9646
subst 9640 9641 9602 9642 9647
subst 9594 7693 9602 9648 9596
subst 9467 9634 9603 9639 9649
subst 9467 9603 9600 9633 9650
subst 9601 9464 9600 9651 9596
+ 9599 9151
+ 9481 598
+ 9654 9604
= 9655 1
+ 9263 9602
+ 9481 9612
+ 9481 1
+ 9604 9659
= 9658 9660
* 142 809
+ 9662 8
+ 9662 1
+ 5 9664
= 9663 9665
all 9666
spec 34 9263 2407
spec 9667 9151 9668
spec 9661 450 9669
+ 9263 9641
+ 598 9604
+ 9481 9672
= 9673 9659
refl 9671
law 9675
subst 9674 9641 9602 9642 9676
+ 9654 1
+ 9481 1542
= 9678 9679
+ 9662 5
+ 9681 1
= 9682 9663
all 9683
spec 23 9263 2407
spec 9684 450 9685
spec 9680 9151 9686
subst 9656 9671 9657 9677 9687
subst 9656 9657 9600 9670 9688
+ 9599 7692
+ 9654 9456
= 9691 9678
refl 9690
law 9693
subst 9692 7692 9151 9644 9694
+ 1 9456
= 9462 9696
= 9461 1
= 9461 1542
refl 9459
law 9700
subst 9699 9284 9263 9520 9701
subst 9698 9608 9599 9617 9702
refl 9460
law 9704
subst 9697 9459 9599 9703 9705
subst 9463 9690 9653 9695 9706
subst 9463 9653 9600 9689 9707
subst 9463 9600 9464 9652 9708
subst 9463 9464 9448 9598 9709
= 9457 9696
refl 9453
law 9712
subst 9711 9452 9459 2407 9713
subst 9458 9460 9448 9710 9714
+ 9192 598
+ 9151 9716
= 1 9457
+ 9716 9151
* 142 776
+ 9720 605
+ 9721 9604
= 9722 1
+ 9151 598
+ 9192 9724
+ 9720 9612
+ 9720 1
+ 9604 9727
= 9726 9728
* 450 809
+ 9730 8
+ 9730 1
+ 5 9732
= 9731 9733
all 9734
spec 34 9192 2407
spec 9735 9151 9736
spec 9729 598 9737
+ 598 9151
+ 9192 9739
+ 605 9604
+ 9720 9741
= 9742 9727
+ 1 605
= 2319 9744
spec 15 598 2407
spec 9745 9151 9746
refl 9740
law 9748
subst 9743 9739 9724 9747 9749
+ 9721 1
+ 9720 2319
= 9751 9752
+ 9730 5
+ 9754 1
= 9755 9731
all 9756
spec 23 9192 2407
spec 9757 598 9758
spec 9753 9151 9759
subst 9723 9740 9725 9750 9760
subst 9723 9725 9717 9738 9761
+ 9716 7692
+ 9721 9456
= 9764 9751
refl 9763
law 9766
subst 9765 7692 9151 9644 9767
= 9455 1
+ 598 9192
spec 9745 9192 9746
= 9455 2319
spec 9518 127 9519
refl 9452
law 9774
subst 9772 9114 9192 9773 9775
subst 9769 9770 9716 9771 9776
subst 9711 9452 9716 9777 9713
subst 9458 9763 9719 9768 9778
subst 9458 9719 9717 9762 9779
subst 9718 9453 9717 9780 9713
+ 9151 9192
+ 598 9782
+ 9604 9720
+ 605 9784
= 9785 1
+ 9151 9770
+ 605 9720
+ 9604 9788
= 9789 9612
refl 9787
law 9791
subst 9790 9770 9716 9771 9792
+ 605 9612
+ 9604 2319
= 9794 9795
+ 776 8
+ 5 2388
= 9797 9798
all 9799
spec 34 598 2407
spec 9800 9151 9801
spec 9796 9192 9802
subst 9786 9787 9717 9793 9803
= 9439 2319
= 9438 1
* 605 4373
* 776 4378
= 9808 1
+ 7692 9114
+ 9456 9454
= 9811 1
+ 9151 9114
+ 9604 9454
= 9814 9612
refl 9813
law 9816
subst 9815 9114 9192 9773 9817
+ 1 9454
= 9811 9819
refl 9810
law 9821
subst 9820 7692 9151 9644 9822
subst 9812 9813 9782 9818 9823
* 776 25
+ 9456 2393
= 9825 9826
spec 9537 5 9538
spec 9827 127 9828
subst 9809 9810 9782 9824 9829
= 9438 2393
refl 9445
law 9832
subst 9831 150 4373 4434 9833
subst 9806 9807 9782 9830 9834
refl 9446
law 9836
subst 9805 9445 9782 9835 9837
subst 9451 9783 9717 9804 9838
subst 9451 9717 9453 9781 9839
subst 9451 9453 9448 9715 9840
mp 9449 9450 9841
intro 9842
mp 9443 9444 9843
intro 9844
mp 9437 2407 9845
intro 9846
gen 9847
mp 9084 2407 9848
intro 9849
dne 9850
mp 9427 2407 9851
intro 9852
gen 9853
mp 9087 2407 9854
intro 9855
dne 9856
mp 9419 2407 9857
intro 9858
gen 9859
mp 1036 2407 9860
intro 9861
dne 9862
mp 9412 2407 9863
intro 9864
gen 9865
mp 1039 2407 9866
intro 9867
dne 9868
intro 9869
intro 9870
gen 9871
gen 9872
gen 9873
gen 9874
mp 1062 9405 9875
intro 9876
+ 127 161
= 1065 9878
imp 9879 89
all 9880
imp 9881 89
= 1065 161
imp 9883 89
all 9884
imp 9885 89
= 1032 4547
imp 9887 89
all 9888
imp 9889 89
= 1032 142
imp 9891 89
all 9892
imp 9893 89
imp 9890 9894
imp 1979 9895
= 2283 18
imp 9897 89
all 9898
imp 9899 89
imp 9900 2437
imp 2287 9901
all 9902
spec 1012 127 2407
spec 9903 17 9904
spec 9896 163 9905
= 163 163
spec 9884 5 2407
refl 163
law 9909
mp 9907 9908 9910
intro 9911
mp 9886 9906 9912
= 339 1014
spec 9880 1 2407
= 1 9878
refl 1014
law 9917
subst 9916 1014 1015 2407 9918
+ 0 1063
= 1 9920
= 9920 1
+ 0 2823
spec 3 2823 2407
= 9920 2
refl 1015
law 9926
subst 9925 339 2823 2847 9927
subst 9922 9923 2823 9924 9928
subst 9921 1015 2823 9929 9927
subst 4787 2823 1015 9930 2847
subst 4787 1015 1014 9919 9931
mp 9914 9915 9932
intro 9933
mp 9882 9913 9934
mp 1090 2407 9935
intro 9936
gen 9937
mp 1018 2407 9938
intro 9939
dne 9940
mp 343 2407 9941
intro 9942
gen 9943
mp 1021 2407 9944
intro 9945
dne 9946
intro 9947
gen 9948
gen 9949
mp 1029 9877 9950
intro 9951
+ 5 17
= 339 9953
imp 9954 89
all 9955
imp 9956 89
= 1065 18
imp 9958 89
all 9959
imp 9960 89
imp 9961 3738
imp 3734 9962
= 1032 18
imp 9964 89
all 9965
imp 9966 89
imp 9967 1979
imp 3742 9968
all 9969
spec 1007 17 2407
spec 9970 1 9971
spec 9963 5 9972
mp 1003 9973 2407
spec 4466 1 4467
subst 3738 8 13 9975 2407
mp 9957 9974 9976
intro 9977
intro 9978
gen 9979
gen 9980
gen 9981
mp 1013 9952 9982
intro 9983
= 1065 1880
imp 9985 89
all 9986
+ 2110 1
= 9988 142
imp 9989 89
all 9990
imp 9991 89
spec 102 142 2407
subst 2287 0 17 8663 9993
intro 9994
= 128 0
imp 9996 89
all 9997
imp 9998 89
spec 908 17 2407
+ 127 142
+ 10001 1
+ 0 142
= 10002 10003
imp 10004 89
all 10005
imp 10006 89
+ 0 5
= 4606 10008
imp 10009 89
all 10010
imp 10011 89
= 143 0
imp 10013 89
all 10014
imp 10015 89
imp 10012 10016
+ 561 1
= 10018 18
imp 10019 89
all 10020
imp 10021 89
imp 10022 1879
all 10023
spec 181 17 2407
spec 10024 0 10025
spec 10017 127 10026
= 9988 10003
imp 10028 89
all 10029
imp 10030 89
= 10002 2110
imp 10032 89
all 10033
imp 10034 89
+ 142 450
+ 10036 1
+ 450 142
= 10037 10038
imp 10039 89
all 10040
imp 10041 89
+ 10038 1
= 10043 5
imp 10044 89
all 10045
imp 10046 89
= 10037 5
imp 10048 89
all 10049
imp 10050 89
imp 10047 10051
imp 10042 10052
+ 0 127
+ 450 598
+ 10055 1
= 10056 17
imp 10057 89
all 10058
imp 10059 89
= 10056 5
imp 10061 89
all 10062
imp 10063 89
imp 123 10064
imp 10060 10065
all 10066
+ 17 127
spec 140 10068 2407
spec 10067 1880 10069
spec 10053 10054 10070
= 10068 1880
= 10001 1
imp 10073 10051
spec 125 10068 2407
spec 10074 1880 10075
= 1 2110
spec 4399 17 4400
refl 1880
law 10079
subst 10077 1880 10068 10078 10080
mp 10072 10076 10081
mp 10035 10071 10082
= 143 10003
imp 10084 89
all 10085
imp 10086 89
= 10043 450
imp 10088 89
all 10089
imp 10090 89
imp 3818 10047
imp 10091 10092
+ 2003 1
= 10094 17
imp 10095 89
all 10096
imp 10097 89
= 10094 5
imp 10099 89
all 10100
imp 10101 89
imp 123 10102
imp 10098 10103
all 10104
spec 140 1880 2407
spec 10105 127 10106
spec 10093 10054 10107
mp 9992 10108 2407
= 127 10054
imp 5482 3818
spec 125 127 2407
spec 10111 10054 10112
= 1 10003
spec 3 127 2407
refl 10054
law 10116
subst 10114 10054 127 10115 10117
mp 10110 10113 10118
mp 10087 10109 10119
mp 10031 10083 10120
mp 10007 10027 10121
mp 9999 10000 10122
mp 934 9995 10123
intro 10124
= 8114 142
imp 10126 89
all 10127
imp 10128 89
= 9988 1030
imp 10130 89
all 10131
imp 10132 89
= 10043 2494
imp 10134 89
all 10135
imp 10136 89
+ 2494 1
= 10138 5
imp 10139 89
all 10140
imp 10141 89
imp 10142 10047
imp 10137 10143
spec 10105 1065 10106
spec 10144 127 10145
= 1880 1065
= 2110 1
imp 10148 10047
spec 125 1880 2407
spec 10149 1065 10150
= 1 1030
refl 1065
law 10153
subst 10152 1065 1880 2407 10154
mp 10147 10151 10155
mp 10133 10146 10156
= 7903 142
imp 10158 89
all 10159
imp 10160 89
= 8114 2483
imp 10162 89
all 10163
imp 10164 89
= 10138 2677
imp 10166 89
all 10167
imp 10168 89
+ 2677 1
= 10170 5
imp 10171 89
all 10172
imp 10173 89
imp 10174 10142
imp 10169 10175
+ 9114 1
= 10177 17
imp 10178 89
all 10179
imp 10180 89
= 10177 5
imp 10182 89
all 10183
imp 10184 89
imp 123 10185
imp 10181 10186
all 10187
spec 140 1065 2407
spec 10188 1063 10189
spec 10176 127 10190
= 1875 450
imp 10192 89
all 10193
imp 10194 89
= 1542 598
imp 10196 89
all 10197
imp 10198 89
= 10138 6936
imp 10200 89
all 10201
imp 10202 89
imp 123 10203
imp 10199 10204
= 2319 605
imp 10206 89
all 10207
imp 10208 89
+ 9284 1
= 10210 7692
imp 10211 89
all 10212
imp 10213 89
imp 123 10214
imp 10209 10215
all 10216
= 2388 127
imp 10218 89
all 10219
imp 10220 89
+ 9456 1
= 10222 163
imp 10223 89
all 10224
imp 10225 89
imp 123 10226
imp 10221 10227
all 10228
all 10229
spec 172 142 2407
spec 10230 142 10231
spec 10217 1 10232
spec 10205 5 10233
spec 107 142 2407
mp 10195 10234 10235
imp 373 365
spec 221 5 2407
spec 10237 1 10238
mp 215 10239 2407
mp 219 10236 10240
mp 10165 10191 10241
= 1063 127
= 2483 1
imp 10244 10174
spec 125 1063 2407
spec 10245 127 10246
mp 10243 10247 2407
mp 10161 10242 10248
mp 10129 10157 10249
mp 9992 10125 10250
mp 7280 2407 10251
intro 10252
= 2283 142
imp 10254 89
all 10255
imp 10256 89
spec 10255 1 2407
= 7673 2110
+ 1 6936
= 10260 4398
= 6936 142
imp 10261 10262
+ 1 9284
= 10264 13
= 9284 5
imp 10265 10266
all 10267
spec 46 1032 2407
spec 10268 127 10269
spec 10263 142 10270
= 8781 1
+ 2483 1032
+ 2677 6936
= 10274 1
* 450 25
* 598 150
= 10277 1
= 10277 2283
refl 10276
law 10280
subst 10279 25 5 2407 10281
subst 10278 1030 2110 2407 10282
= 1 10277
* 598 128
+ 2677 2283
= 10285 10286
* 605 8
+ 7692 2352
= 10288 10289
all 10290
spec 74 450 2407
spec 10291 17 10292
spec 10287 1 10293
subst 10284 10276 10273 10294 10281
subst 10275 10276 2110 10283 10295
= 8781 10260
= 1 2677
refl 2483
law 10299
subst 10298 2483 142 2407 10300
refl 7673
law 10302
subst 10297 142 2483 10301 10303
subst 10272 10273 2110 10296 10304
mp 10259 10271 10305
mp 7277 10258 10306
intro 10307
mp 10257 2407 10308
intro 10309
gen 10310
mp 122 2407 10311
intro 10312
dne 10313
mp 7280 2407 10314
intro 10315
mp 215 10253 10316
intro 10317
dne 10318
mp 7280 2407 10319
intro 10320
gen 10321
mp 9987 2407 10322
intro 10323
dne 10324
mp 3734 2407 10325
intro 10326
gen 10327
mp 342 2407 10328
intro 10329
dne 10330
intro 10331
intro 10332
gen 10333
gen 10334
gen 10335
mp 1008 9984 10336
intro 10337
mp 979 2407 2407
intro 10339
intro 10340
mp 981 2407 10341
intro 10342
dne 10343
mp 369 2407 2407
intro 10345
intro 10346
mp 978 10344 10347
intro 10348
dne 10349
mp 369 2407 10350
mp 981 2407 8832
intro 10352
dne 10353
mp 502 2407 10354
imp 583 502
imp 454 10356
all 10357
imp 10358 89
imp 5823 10359
imp 10360 89
imp 10361 89
imp 6729 10362
mp 10361 2407 2407
intro 10364
intro 10365
mp 10363 2407 10366
intro 10367
dne 10368
mp 10358 2407 2407
intro 10370
intro 10371
mp 10360 10369 10372
intro 10373
dne 10374
spec 10357 1 10375
mp 583 10376 2407
mp 502 10377 2407
intro 10378
intro 10379
gen 10380
mp 985 10355 10381
intro 10382
mp 988 10351 10383
intro 10384
intro 10385
gen 10386
gen 10387
gen 10388
mp 995 10338 10389
intro 10390
imp 948 89
all 10392
imp 10393 89
imp 7895 89
all 10395
imp 10396 89
spec 10395 1 2407
imp 1132 7895
imp 1173 7926
all 10400
imp 8019 7952
all 10402
all 10403
spec 952 127 2407
spec 10404 17 10405
spec 10401 5 10406
spec 10399 1 10407
mp 924 10408 2407
mp 948 10398 10409
intro 10410
mp 10397 2407 10411
intro 10412
gen 10413
mp 926 2407 10414
intro 10415
dne 10416
mp 10394 2407 10417
intro 10418
gen 10419
mp 929 8566 10420
intro 10421
dne 10422
mp 971 2407 10423
intro 10424
= 5 5
imp 206 10426
+ 59 17
= 10428 17
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 201 10433
imp 10434 89
imp 330 10435
imp 10436 89
imp 10427 10437
imp 10438 89
spec 969 5 2407
intro 4496
mp 10427 2407 10441
mp 10436 10442 8632
intro 10443
mp 10439 10440 10444
intro 10445
mp 971 2407 10446
intro 10447
mp 207 10425 10448
intro 10449
dne 10450
gen 10451
gen 10452
mp 973 10391 10453
intro 10454
mp 936 2407 8667
mp 509 2407 8660
spec 939 5 2407
mp 923 2407 8034
intro 10459
dne 10460
mp 921 10458 10461
intro 10462
mp 941 10457 10463
intro 10464
intro 10465
mp 945 10456 10466
intro 10467
intro 10468
gen 10469
gen 10470
gen 10471
gen 10472
mp 953 10455 10473
intro 10474
spec 423 1 2407
mp 330 10476 2407
imp 7805 89
all 10478
imp 10479 89
imp 7818 89
all 10481
imp 10482 89
subst 955 5 208 2407 4496
= 7 183
imp 10485 89
all 10486
imp 10487 89
+ 1476 5
= 10489 142
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10488 10494
imp 10495 89
imp 10496 89
all 10497
spec 401 1 2407
spec 400 17 10499
+ 4007 1
= 10501 450
imp 10502 89
imp 7443 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
= 7 649
imp 10512 89
all 10513
imp 10514 89
+ 654 1
= 10516 598
imp 10517 89
imp 10515 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
spec 10524 1 2407
imp 672 10491
imp 10528 89
spec 10506 5 2407
mp 672 2407 2407
mp 10490 10531 2407
intro 10532
mp 10529 10530 10533
intro 10534
mp 10508 10527 10535
intro 10536
mp 10526 2407 10537
intro 10538
gen 10539
mp 10492 2407 10540
intro 10541
dne 10542
intro 10543
mp 10493 2407 2407
intro 10545
intro 10546
mp 10495 2407 10547
intro 10548
dne 10549
mp 10493 10544 10550
intro 10551
mp 10488 2407 2407
intro 10553
intro 10554
mp 10495 2407 10555
intro 10556
dne 10557
mp 10488 10552 10558
intro 10559
mp 10496 10560 2407
mp 10511 2407 10561
intro 10562
gen 10563
mp 10498 10500 10564
intro 10565
dne 10566
subst 10483 208 5 10484 10567
mp 10480 2407 10568
intro 10569
gen 10570
mp 211 10477 10571
intro 10572
dne 10573
intro 10574
gen 10575
gen 10576
mp 933 10475 10577
intro 10578
mp 102 2407 7042
spec 92 1 2407
mp 92 2407 10581
intro 2407
intro 10583
gen 10584
mp 912 10582 10585
intro 10586
mp 915 10580 10587
intro 10588
gen 10589
mp 919 10579 10590
intro 10591
spec 229 1 2407
spec 228 0 10593
mp 907 10594 2407
mp 112 10595 6589
intro 10596
gen 10597
mp 909 10592 10598
intro 10599
imp 1441 89
all 10601
imp 10602 89
imp 903 10603
all 10604
imp 1415 89
all 10606
imp 10607 89
ind 903
spec 10606 51 2407
mp 316 10610 2407
intro 10611
mp 10608 10609 10612
imp 5303 89
all 10614
imp 10615 89
spec 10614 58 2407
* 649 127
s 10618
+ 10619 1
= 10620 5254
imp 10621 89
all 10622
imp 10623 89
+ 5259 10618
= 17 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
imp 10632 89
imp 5251 10633
imp 10634 89
imp 10635 89
imp 262 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 1475 10644
spec 899 5 2407
spec 10645 1 10646
mp 858 10647 2407
mp 897 10617 10648
intro 10649
mp 10616 2407 10650
intro 10651
gen 10652
mp 902 2407 10653
intro 10654
dne 10655
intro 10656
gen 10657
mp 10605 10613 10658
mp 904 10600 10659
intro 10660
* 649 142
s 10662
+ 10663 1
= 10664 5254
imp 10665 89
all 10666
imp 10667 89
+ 5259 10662
= 17 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10668 10674
imp 10675 89
imp 10676 89
imp 5251 10677
imp 10678 89
imp 10679 89
imp 262 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
* 859 450
s 10689
+ 10690 1
= 10691 5367
imp 10692 89
all 10693
imp 10694 89
+ 5372 10689
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 5364 10704
imp 10705 89
imp 10706 89
imp 262 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
= 7 467
imp 10716 89
all 10717
imp 10718 89
* 1 467
+ 10720 5
= 598 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10719 10726
imp 10727 89
imp 10728 281
imp 5361 10729
all 10730
all 10731
imp 10732 89
imp 10703 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 614 281
imp 5437 10741
all 10742
all 10743
imp 10744 89
imp 5456 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
* 384 17
= 809 778
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 775 10759
imp 10760 89
imp 10761 281
imp 769 10762
all 10763
all 10764
imp 10765 89
imp 765 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
all 10774
all 10775
spec 801 5 2407
spec 10776 1 10777
spec 799 384 10778
spec 10753 10754 10779
* 1534 598
s 10781
+ 10782 1
= 10783 5443
imp 10784 89
all 10785
imp 10786 89
+ 5448 10781
= 17 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
imp 10795 89
imp 5440 10796
imp 10797 89
imp 10798 89
imp 262 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
= 184 1920
imp 10808 89
all 10809
imp 10810 89
imp 10811 301
all 10812
all 10813
* 1734 605
s 10815
+ 10816 1
s 1734
* 10818 5
s 10819
= 10817 10820
imp 10821 89
all 10822
imp 10823 89
* 1 10820
+ 10825 10815
= 17 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10824 10831
imp 10832 89
imp 10833 89
imp 10814 10834
imp 10835 89
imp 10836 89
imp 262 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
= 127 255
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 253 10850
imp 10851 89
= 450 293
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 291 10857
imp 10858 89
imp 5873 10859
imp 5437 10860
all 10861
all 10862
= 127 10788
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10787 10868
imp 10869 89
imp 10870 89
imp 10863 10871
imp 10872 89
imp 10873 89
imp 10852 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
spec 10843 5 2407
spec 10877 1 2407
= 247 6344
imp 10882 89
all 10883
imp 10884 89
+ 6349 51
= 142 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
= 317 859
imp 10894 89
all 10895
imp 10896 89
= 317 1534
imp 10898 89
all 10899
imp 10900 89
* 51 142
s 10902
= 7 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 5
= 450 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 10916 6339
imp 10901 10917
spec 10731 0 2407
spec 10918 51 10919
spec 321 450 2407
mp 10897 10920 10921
mp 10893 10922 2407
mp 262 2407 10923
= 5 605
imp 10925 89
* 285 450
s 10927
= 284 10928
imp 10929 89
all 10930
imp 10931 89
* 1 10928
+ 10933 282
= 598 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10932 10939
imp 10940 89
+ 285 1
= 10942 1734
imp 10943 89
all 10944
imp 10945 89
+ 4754 1
= 10947 1699
imp 10948 89
all 10949
imp 10950 89
* 4754 598
s 10952
= 7 10953
imp 10954 89
all 10955
imp 10956 89
* 1 10953
+ 10958 5
= 605 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10957 10964
imp 10965 89
* 4754 142
s 10967
= 7 10968
imp 10969 89
all 10970
imp 10971 89
* 1 10968
+ 10973 5
= 450 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10972 10979
imp 10980 89
imp 10966 10981
imp 10951 10982
imp 785 10728
imp 10811 10984
all 10985
spec 10986 6 2407
spec 10983 58 10987
= 10947 6
imp 10989 89
all 10990
imp 10991 89
imp 6043 10992
spec 190 6 2407
spec 10993 605 10994
mp 1628 10995 2407
mp 10946 10988 10996
* 384 598
s 10998
= 7 10999
imp 11000 89
all 11001
imp 11002 89
* 1 10999
+ 11004 5
= 605 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11003 11010
imp 11011 89
= 5994 10953
imp 11013 89
all 11014
imp 11015 89
+ 10958 4007
= 605 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11012 11024
imp 8173 11025
* 285 605
s 11027
= 284 11028
imp 11029 89
all 11030
imp 11031 89
* 1 11028
+ 11033 282
= 776 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11032 11039
imp 11040 89
imp 785 11041
imp 1730 11042
all 11043
spec 11044 5 2407
spec 11026 1 11045
mp 1628 11046 2407
all 10986
= 184 2231
imp 11049 89
all 11050
imp 11051 89
imp 11052 819
all 11053
all 11054
= 751 1699
imp 11056 89
all 11057
imp 11058 89
imp 710 11012
imp 11059 11060
imp 11055 11061
= 184 1597
imp 11063 89
all 11064
imp 11065 89
* 183 809
s 11067
= 7 11068
imp 11069 89
all 11070
imp 11071 89
* 1 11068
+ 11073 5
= 1548 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11072 11079
imp 11080 89
imp 11081 785
imp 11066 11082
all 11083
all 11084
imp 10728 785
imp 10811 11086
imp 11085 11087
all 11088
* 183 1548
s 11090
= 7 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 5
= 1691 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
imp 11104 818
imp 597 11105
all 11106
all 11107
imp 614 818
imp 826 11109
imp 11108 11110
all 11111
all 11112
* 183 1691
s 11114
= 7 11115
imp 11116 89
all 11117
imp 11118 89
* 1 11115
+ 11120 5
= 1596 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11119 11126
imp 11127 89
= 1548 607
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 604 11133
imp 11134 89
imp 11128 11135
imp 597 11136
all 11137
all 11138
= 776 729
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 727 11144
imp 11145 89
imp 11146 11081
imp 826 11147
imp 11139 11148
all 11149
all 11150
all 11151
* 183 1596
s 11153
= 7 11154
imp 11155 89
all 11156
imp 11157 89
* 1 11154
+ 11159 5
= 1559 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11158 11165
imp 11166 89
imp 11167 614
imp 597 11168
all 11169
all 11170
imp 833 11104
imp 826 11172
imp 11171 11173
all 11174
all 11175
all 11176
all 11177
= 1588 811
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 808 11183
imp 11184 89
imp 11185 614
imp 597 11186
all 11187
all 11188
= 1596 607
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 604 11194
imp 11195 89
imp 833 11196
imp 826 11197
imp 11189 11198
all 11199
all 11200
all 11201
all 11202
all 11203
spec 842 450 2407
spec 11204 142 11205
spec 11178 127 11206
spec 11152 17 11207
spec 11113 1534 11208
spec 11089 5 11209
spec 11062 1 11210
mp 11048 11211 2407
mp 5361 11212 2407
mp 281 11213 2407
mp 10728 11047 11214
mp 10941 10997 11215
intro 11216
= 25 776
imp 11218 89
all 11219
imp 11220 89
imp 1176 6043
imp 136 11222
spec 225 5 2407
spec 11223 605 11224
= 751 6
imp 11226 89
all 11227
imp 11228 89
imp 11229 136
spec 353 5 2407
spec 11230 605 11231
mp 5361 11232 2407
mp 11221 11225 11233
mp 10926 11234 2407
mp 1628 11217 11235
mp 300 2407 11236
intro 11237
* 6 17
s 11239
+ 11240 1
s 6
* 11242 142
s 11243
= 11241 11244
imp 11245 89
all 11246
imp 11247 89
* 1 11244
+ 11249 11239
= 450 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11248 11255
imp 11256 89
subst 955 5 605 2407 4496
+ 1701 1
s 1699
* 11260 142
s 11261
= 11259 11262
imp 11263 89
all 11264
imp 11265 89
* 1 11262
+ 11267 1700
= 450 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11266 11273
imp 11274 89
* 1734 127
s 11276
= 7 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 5
= 142 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
= 1535 11277
imp 11291 89
all 11292
imp 11293 89
+ 11282 605
= 142 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
* 1699 142
s 11303
= 2528 11304
imp 11305 89
all 11306
imp 11307 89
* 1 11304
+ 11309 776
= 450 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11308 11315
imp 11316 89
= 7 11304
imp 11318 89
all 11319
imp 11320 89
+ 11309 5
= 450 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11321 11327
imp 11328 89
imp 11329 4928
imp 11317 11330
* 1920 450
s 11332
= 184 11333
imp 11334 89
all 11335
imp 11336 89
* 1 11333
+ 11338 17
= 598 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11337 11344
imp 11345 89
= 7 11333
imp 11347 89
all 11348
imp 11349 89
+ 11338 5
= 598 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11350 11356
imp 11357 89
imp 11358 119
imp 11346 11359
all 11360
= 184 10999
imp 11362 89
all 11363
imp 11364 89
+ 11004 17
= 605 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 11012 119
imp 11373 11374
all 11375
all 11376
= 776 548
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 546 11382
imp 11383 89
= 776 703
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 702 11389
imp 11390 89
imp 11391 119
imp 11384 11392
all 11393
all 11394
all 11395
spec 716 127 2407
spec 11396 17 11397
spec 11377 605 11398
spec 11361 598 11399
spec 11331 1 11400
* 1734 450
s 11402
= 1535 11403
imp 11404 89
all 11405
imp 11406 89
* 1 11403
+ 11408 605
= 598 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11407 11414
imp 11415 89
= 2528 1734
imp 11417 89
all 11418
imp 11419 89
= 2544 1699
imp 11421 89
all 11422
imp 11423 89
* 1699 598
s 11425
= 7 11426
imp 11427 89
all 11428
imp 11429 89
* 1 11426
+ 11431 5
= 605 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11430 11437
imp 11438 89
imp 11439 11329
imp 11424 11440
spec 10986 605 2407
spec 11441 598 11442
spec 107 1534 2407
mp 11420 11443 11444
mp 11416 11445 2407
mp 11302 11401 11446
= 184 511
imp 11448 89
all 11449
imp 11450 89
* 1 511
+ 11452 17
= 450 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11451 11458
imp 11459 89
subst 11460 5 605 2407 2407
mp 11290 11447 11461
subst 11275 598 1 11462 2407
subst 11257 605 5 11258 11463
mp 300 2407 11464
intro 11465
mp 10926 11238 11466
intro 11467
dne 11468
intro 11469
intro 11470
gen 11471
gen 11472
mp 5364 2407 11473
mp 10703 11474 2407
intro 11475
mp 10706 10924 11476
intro 11477
mp 10709 10881 11478
intro 11479
mp 10879 10880 11480
intro 11481
intro 11482
mp 10732 2407 2407
intro 11484
intro 11485
mp 10734 2407 11486
intro 11487
dne 11488
mp 10732 11483 11489
intro 11490
mp 10703 2407 2407
intro 11492
intro 11493
mp 10734 2407 11494
intro 11495
dne 11496
mp 10703 11491 11497
intro 11498
mp 10735 11499 2407
mp 10845 2407 11500
intro 11501
gen 11502
mp 10737 2407 11503
intro 11504
dne 11505
mp 10807 2407 11506
intro 11507
gen 11508
mp 10740 10780 11509
intro 11510
dne 11511
intro 11512
mp 765 2407 2407
intro 11514
intro 11515
mp 848 2407 11516
intro 11517
dne 11518
mp 765 11513 11519
intro 11520
mp 846 2407 2407
intro 11522
intro 11523
mp 848 2407 11524
intro 11525
dne 11526
mp 846 11521 11527
intro 11528
mp 849 2407 2407
intro 11530
intro 11531
mp 851 2407 11532
intro 11533
dne 11534
mp 849 11529 11535
intro 11536
mp 851 2407 6290
intro 11538
dne 11539
mp 262 11537 11540
intro 11541
mp 852 11542 2407
mp 10715 2407 11543
intro 11544
gen 11545
mp 854 2407 11546
intro 11547
dne 11548
mp 10688 2407 11549
intro 11550
gen 11551
mp 857 2407 11552
intro 11553
dne 11554
intro 11555
gen 11556
gen 11557
mp 900 10661 11558
intro 11559
* 384 605
s 11561
= 7 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 5
= 776 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 89
all 11576
imp 818 89
all 11578
imp 11579 89
= 1548 274
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 272 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
all 11590
spec 421 598 2407
spec 11591 450 11592
spec 11580 5 11593
= 184 11562
imp 11595 89
all 11596
imp 11597 89
+ 11567 17
= 776 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
* 647 776
s 11607
= 7 11608
imp 11609 89
all 11610
imp 11611 89
* 1 11608
+ 11613 5
= 809 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11612 11619
imp 11620 89
* 647 598
s 11622
= 184 11623
imp 11624 89
all 11625
imp 11626 89
* 1 11623
+ 11628 17
= 605 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
= 7 11623
imp 11637 89
all 11638
imp 11639 89
+ 11628 5
= 605 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11640 11646
imp 11647 89
imp 11648 119
imp 11636 11649
* 649 605
s 11651
= 184 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 17
= 776 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
= 7 11652
imp 11666 89
all 11667
imp 11668 89
+ 11657 5
= 776 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
imp 11677 119
imp 11665 11678
all 11679
* 384 776
s 11681
= 184 11682
imp 11683 89
all 11684
imp 11685 89
* 1 11682
+ 11687 17
= 809 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11686 11693
imp 11694 89
= 7 11682
imp 11696 89
all 11697
imp 11698 89
+ 11687 5
= 809 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 119
imp 11695 11708
all 11709
all 11710
= 1548 548
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 546 11716
imp 11717 89
= 1548 703
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 702 11723
imp 11724 89
imp 11725 119
imp 11718 11726
all 11727
all 11728
all 11729
spec 716 450 2407
spec 11730 142 11731
spec 11711 17 11732
spec 11680 1 11733
spec 11650 5 11734
imp 11621 11648
imp 1874 11736
imp 769 11082
all 11738
spec 11739 17 2407
spec 11737 1 11740
mp 2098 11741 2407
mp 11575 11742 2407
mp 5993 11735 11743
mp 6177 11744 2407
subst 11621 1 5 11745 2407
mp 11606 2407 11746
intro 11747
gen 11748
mp 11577 11594 11749
intro 11750
dne 11751
intro 11752
intro 11753
intro 11754
gen 11755
gen 11756
gen 11757
gen 11758
gen 11759
gen 11760
gen 11761
mp 843 11560 11762
intro 11763
imp 449 369
imp 330 11765
all 11766
+ 2324 1
= 11768 5
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11767 11773
imp 11774 89
imp 11775 89
imp 330 11776
imp 11777 89
imp 11778 89
all 11779
+ 2002 1
= 11781 5
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 372 11786
imp 11787 89
imp 11788 89
imp 330 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
spec 382 128 2407
spec 11794 5 11795
imp 818 281
imp 1445 11797
all 11798
all 11799
imp 11800 89
imp 1516 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 785 736
imp 769 11810
all 11811
all 11812
imp 11813 89
all 11814
= 8 450
imp 11816 89
all 11817
imp 11818 89
imp 11819 369
imp 330 11820
all 11821
imp 818 736
imp 1445 11823
all 11824
all 11825
imp 11826 89
all 11827
imp 11828 89
imp 5623 11829
imp 11822 11830
imp 330 11831
= 2319 5
imp 11833 89
all 11834
imp 11835 89
imp 11081 736
imp 597 11837
all 11838
all 11839
imp 11840 89
all 11841
imp 11842 89
imp 11836 11843
imp 372 11844
imp 330 11845
all 11846
= 1691 607
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 604 11852
imp 11853 89
imp 11854 736
imp 597 11855
all 11856
all 11857
imp 11858 89
all 11859
imp 11860 89
imp 6039 11861
imp 372 11862
imp 330 11863
all 11864
all 11865
spec 749 142 2407
spec 11866 127 11867
spec 11847 17 11868
spec 11832 1 11869
mp 330 11870 2407
mp 11767 11871 2407
= 1875 2324
imp 11873 89
all 11874
imp 11875 89
= 1542 2002
imp 11877 89
all 11878
imp 11879 89
imp 11785 5623
imp 11880 11881
imp 123 11836
imp 2323 11883
all 11884
spec 140 142 2407
spec 11885 4547 11886
spec 11882 1 11887
= 4547 4547
spec 11874 5 2407
refl 4547
law 11891
mp 11889 11890 11892
intro 11893
mp 11876 11888 11894
mp 11772 11895 2407
mp 3818 11872 11896
imp 11081 281
imp 1628 11898
all 11899
all 11900
imp 11901 89
imp 4150 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
= 648 10619
imp 11911 89
all 11912
imp 11913 89
* 1 10619
+ 11915 142
= 5 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11914 11921
imp 11922 89
= 142 10721
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 10719 11928
imp 11929 89
= 127 10721
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 10719 11935
imp 11936 89
imp 11930 11937
imp 1445 11938
all 11939
all 11940
imp 11941 89
imp 11923 11942
imp 11943 89
imp 11944 89
all 11945
imp 11819 502
imp 330 11947
all 11948
imp 8355 583
imp 330 11950
all 11951
* 859 142
s 11953
= 184 11954
imp 11955 89
all 11956
imp 11957 89
* 1 11954
+ 11959 17
= 5 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 11958 11965
imp 11966 89
= 450 607
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 604 11972
imp 11973 89
imp 11974 621
imp 1628 11975
all 11976
all 11977
imp 11978 89
imp 11967 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 365 11984
imp 11952 11985
imp 579 11986
imp 365 454
imp 330 11988
all 11989
= 5 6170
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 6169 11995
imp 11996 89
= 598 778
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 775 12002
imp 12003 89
= 127 778
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 775 12009
imp 12010 89
imp 12004 12011
imp 597 12012
all 12013
all 12014
imp 12015 89
imp 11997 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 449 12021
imp 11990 12022
imp 445 12023
all 12024
spec 637 1 2407
spec 636 5 12026
spec 12025 127 12027
spec 11987 17 12028
mp 326 12029 2407
mp 11949 12030 2407
= 11781 17
imp 12032 89
all 12033
imp 12034 89
= 128 2002
imp 12036 89
all 12037
imp 12038 89
+ 605 142
= 143 12040
imp 12041 89
all 12042
imp 12043 89
+ 12040 1
= 12045 5
imp 12046 89
all 12047
imp 12048 89
imp 12049 721
imp 12044 12050
spec 6572 2324 6573
spec 12051 5 12052
+ 17 450
= 12054 2324
spec 12037 450 2407
spec 9544 450 9545
mp 12055 12056 12057
intro 12058
mp 12039 12053 12059
mp 12035 12060 2407
mp 132 12031 12061
= 2310 2878
imp 12063 89
all 12064
imp 12065 89
+ 2883 598
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 11104 281
imp 2873 12075
all 12076
all 12077
imp 12078 89
imp 12074 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
spec 12085 1 2407
imp 818 11937
imp 1445 12089
all 12090
all 12091
imp 12092 89
imp 11923 12093
imp 12094 89
spec 11905 17 2407
mp 11923 2407 2407
= 450 11005
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 11003 12102
imp 12103 89
= 142 11005
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 11003 12109
imp 12110 89
imp 12104 12111
imp 2387 12112
= 450 778
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 775 12118
imp 12119 89
imp 12004 12120
imp 2873 12121
all 12122
spec 12123 5 2407
spec 12113 1 12124
mp 1445 12125 2407
* 384 809
s 12127
= 7 12128
imp 12129 89
all 12130
imp 12131 89
* 1 12128
+ 12133 5
= 1548 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12132 12139
imp 12140 89
imp 12141 12104
imp 2387 12142
imp 11104 12004
imp 2873 12144
all 12145
spec 12146 5 2407
spec 12143 1 12147
mp 1445 12148 2407
mp 818 12149 2407
mp 11930 12126 12150
intro 12151
intro 12152
gen 12153
gen 12154
mp 12092 12097 12155
intro 12156
mp 12095 12096 12157
intro 12158
mp 11907 12088 12159
intro 12160
intro 12161
mp 11941 2407 2407
intro 12163
intro 12164
mp 11943 2407 12165
intro 12166
dne 12167
mp 11941 12162 12168
intro 12169
intro 12097
intro 12171
mp 11943 2407 12172
intro 12173
dne 12174
mp 11923 12170 12175
intro 12176
mp 11944 12177 2407
mp 12087 2407 12178
intro 12179
gen 12180
mp 11946 12062 12181
intro 12182
dne 12183
mp 11910 2407 12184
intro 12185
gen 12186
mp 11815 11897 12187
intro 12188
dne 12189
intro 12190
mp 11772 2407 2407
intro 12192
intro 12193
mp 11774 2407 12194
intro 12195
dne 12196
mp 11772 12191 12197
intro 12198
mp 11767 2407 2407
intro 12200
intro 12201
mp 11774 2407 12202
intro 12203
dne 12204
mp 11767 12199 12205
intro 12206
mp 11775 2407 2407
intro 12208
intro 12209
mp 11777 2407 12210
intro 12211
dne 12212
mp 11775 12207 12213
intro 12214
mp 330 2407 2407
intro 12216
intro 12217
mp 11777 2407 12218
intro 12219
dne 12220
mp 330 12215 12221
intro 12222
mp 11778 12223 2407
mp 11809 2407 12224
intro 12225
gen 12226
mp 11780 11796 12227
intro 12228
dne 12229
gen 12230
gen 12231
gen 12232
gen 12233
mp 802 11764 12234
intro 12235
imp 785 11937
imp 1218 12237
all 12238
all 12239
imp 12240 89
all 12241
imp 12242 89
imp 365 12243
all 12244
spec 12244 5 2407
mp 7328 12246 7354
intro 12247
= 184 647
imp 12249 89
all 12250
imp 12251 89
imp 12252 12237
all 12253
all 12254
imp 12255 89
all 12256
imp 12257 89
imp 509 12258
imp 12244 12259
all 12260
= 2 17
imp 12262 89
all 12263
imp 12264 89
imp 266 737
all 12266
all 12267
imp 12268 89
all 12269
imp 12270 89
imp 12265 12271
ind 12244
= 0 274
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 272 12278
imp 12279 89
imp 10728 12280
imp 266 12281
all 12282
all 12283
spec 12269 0 2407
= 184 17
imp 12286 89
all 12287
imp 12288 89
spec 196 5 2407
= 751 0
imp 12291 89
all 12292
imp 12293 89
imp 112 6043
imp 12294 12295
spec 6056 0 6057
spec 12296 5 12297
mp 266 12298 2407
spec 112 5 2407
mp 12265 12299 12300
mp 12289 12290 12301
intro 12302
dne 12303
intro 12304
intro 12305
gen 12306
gen 12307
mp 12284 12285 12308
intro 12309
intro 12310
mp 12272 12273 12311
mp 365 2407 2407
imp 818 621
imp 4750 12314
all 12315
all 12316
imp 12317 89
all 12318
imp 12319 89
imp 11012 89
all 12321
imp 785 89
all 12323
imp 12324 89
= 809 274
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 272 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
all 12335
spec 421 450 2407
spec 12336 142 12337
spec 12325 5 12338
imp 11081 12011
imp 863 12340
all 12341
all 12342
imp 12343 89
all 12344
imp 12345 89
* 647 450
s 12347
= 184 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 17
= 5 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
imp 12120 12011
imp 769 12362
all 12363
all 12364
imp 12365 89
imp 12361 12366
imp 12367 89
imp 12368 89
all 12369
imp 11819 1285
imp 330 12371
all 12372
* 649 598
s 12374
= 184 12375
imp 12376 89
all 12377
imp 12378 89
* 1 12375
+ 12380 17
= 5 12381
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
imp 12379 12386
imp 12387 89
= 598 811
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 808 12393
imp 12394 89
= 127 811
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 808 12400
imp 12401 89
imp 12395 12402
imp 1445 12403
all 12404
all 12405
imp 12406 89
imp 12388 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 11819 12412
imp 12373 12413
imp 3754 12414
imp 365 2200
imp 330 12416
all 12417
= 5 11599
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 11598 12423
imp 12424 89
= 605 11074
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 11072 12430
imp 12431 89
= 127 11074
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 11072 12437
imp 12438 89
imp 12432 12439
imp 597 12440
all 12441
all 12442
imp 12443 89
imp 12425 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 8355 12449
imp 12418 12450
imp 7534 12451
all 12452
= 776 607
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 604 12458
imp 12459 89
imp 12460 621
imp 597 12461
all 12462
all 12463
imp 12464 89
imp 593 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 365 12470
imp 586 12471
imp 579 12472
all 12473
all 12474
spec 637 5 2407
spec 12475 127 12476
spec 12453 17 12477
spec 12415 1 12478
mp 445 12479 2407
= 8 605
imp 12481 89
all 12482
imp 12483 89
imp 12484 1285
imp 330 12485
spec 12486 1 2407
mp 330 12487 2407
= 143 598
imp 12489 89
all 12490
imp 12491 89
imp 3818 123
imp 7430 12493
spec 140 1 2407
spec 139 127 12495
spec 12494 450 12496
mp 449 12497 2407
mp 12492 12498 2407
mp 8355 12488 12499
intro 12500
intro 12501
gen 12502
mp 457 12480 12503
= 2319 142
imp 12505 89
all 12506
imp 12507 89
imp 6039 123
imp 11221 12509
spec 139 598 12495
spec 12510 127 12511
* 647 605
s 12513
= 7 12514
imp 12515 89
all 12516
imp 12517 89
* 1 12514
+ 12519 5
= 776 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12518 12525
imp 12526 89
= 8 776
imp 12528 89
all 12529
imp 12530 89
imp 12527 12531
= 8 809
imp 12533 89
all 12534
imp 12535 89
imp 818 12536
all 12537
= 8 1548
imp 12539 89
all 12540
imp 12541 89
imp 11587 12542
all 12543
all 12544
spec 642 598 2407
spec 12545 450 12546
spec 12538 17 12547
spec 12532 1 12548
mp 11012 12549 2407
mp 12484 12512 12550
mp 12508 12551 2407
mp 449 12504 12552
imp 11104 12402
imp 5248 12554
all 12555
all 12556
imp 12557 89
all 12558
imp 12559 89
spec 12558 1 2407
= 5 450
imp 12562 89
= 598 11700
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 11699 12568
imp 12569 89
= 142 11700
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 11699 12575
imp 12576 89
imp 12570 12577
imp 2318 12578
= 450 11074
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 11072 12584
imp 12585 89
imp 12432 12586
imp 1628 12587
all 12588
spec 12589 5 2407
spec 12579 1 12590
mp 769 12591 2407
* 384 1548
s 12593
= 7 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 5
= 1691 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
imp 12607 12570
imp 2318 12608
imp 11128 12432
imp 1628 12610
all 12611
spec 12612 5 2407
spec 12609 1 12613
mp 769 12614 2407
mp 11081 12615 2407
mp 12120 12592 12616
intro 12617
spec 11223 450 11224
spec 11230 450 11231
mp 863 12620 2407
mp 7435 12619 12621
mp 12563 12622 2407
mp 769 12618 12623
mp 12011 2407 12624
intro 12625
* 6 776
s 12627
= 184 12628
imp 12629 89
all 12630
imp 12631 89
* 1 12628
+ 12633 17
= 142 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12632 12639
imp 12640 89
subst 955 5 450 2407 4496
* 859 809
s 12643
= 7 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 5
= 1548 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
* 1534 776
s 12658
= 7 12659
imp 12660 89
all 12661
imp 12662 89
* 1 12659
+ 12664 5
= 142 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12663 12670
imp 12671 89
= 648 12644
imp 12673 89
all 12674
imp 12675 89
+ 12649 142
= 1548 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
* 1534 1548
s 12685
= 1558 12686
imp 12687 89
all 12688
imp 12689 89
* 1 12686
+ 12691 450
= 1691 12692
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12690 12697
imp 12698 89
= 7 12686
imp 12700 89
all 12701
imp 12702 89
+ 12691 5
= 1691 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 12703 12709
imp 12710 89
imp 12711 5482
imp 12699 12712
* 1734 1691
s 12714
= 184 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 17
= 1596 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
= 7 12715
imp 12729 89
all 12730
imp 12731 89
+ 12720 5
= 1596 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12732 12738
imp 12739 89
imp 12740 119
imp 12728 12741
all 12742
* 384 1596
s 12744
= 184 12745
imp 12746 89
all 12747
imp 12748 89
* 1 12745
+ 12750 17
= 1559 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12749 12756
imp 12757 89
= 7 12745
imp 12759 89
all 12760
imp 12761 89
+ 12750 5
= 1559 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12762 12768
imp 12769 89
imp 12770 119
imp 12758 12771
all 12772
all 12773
= 1588 548
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 546 12779
imp 12780 89
= 1588 703
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 702 12786
imp 12787 89
imp 12788 119
imp 12781 12789
all 12790
all 12791
all 12792
spec 716 809 2407
spec 12793 776 12794
spec 12774 450 12795
spec 12743 127 12796
spec 12713 1 12797
mp 12684 12798 2407
mp 12657 12799 2407
subst 12672 127 1 12800 2407
intro 12801
* 6 1548
s 12803
= 184 12804
imp 12805 89
all 12806
imp 12807 89
* 1 12804
+ 12809 17
= 1691 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12808 12815
imp 12816 89
subst 2201 450 5 12642 5028
subst 12817 5 450 12818 2407
mp 12657 12802 12819
subst 12641 450 5 12642 12820
mp 12011 2407 12821
intro 12822
mp 12563 12626 12823
intro 12824
dne 12825
intro 12826
intro 12827
gen 12828
gen 12829
mp 12343 12561 12830
intro 12831
intro 12832
mp 12365 2407 2407
intro 12834
intro 12835
mp 12367 2407 12836
intro 12837
dne 12838
mp 12365 12833 12839
intro 12840
mp 12361 2407 2407
intro 12842
intro 12843
mp 12367 2407 12844
intro 12845
dne 12846
mp 12361 12841 12847
intro 12848
mp 12368 12849 2407
mp 12560 2407 12850
intro 12851
gen 12852
mp 12370 12553 12853
intro 12854
dne 12855
mp 12346 2407 12856
intro 12857
gen 12858
mp 12322 12339 12859
intro 12860
dne 12861
mp 12320 2407 12862
intro 12863
gen 12864
mp 12242 12313 12865
intro 12866
dne 12867
intro 12868
= 25 183
imp 12870 89
all 12871
imp 12872 89
imp 201 123
imp 12873 12874
spec 139 208 12495
spec 12875 17 12876
spec 117 1 2407
mp 117 12877 12878
mp 509 12879 2407
mp 365 12869 12880
intro 12881
intro 12882
gen 12883
mp 12261 12312 12884
mp 12245 12248 12885
intro 12886
intro 12887
intro 12888
gen 12889
gen 12890
gen 12891
gen 12892
mp 750 12236 12893
intro 12894
+ 556 5
= 12896 450
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 702 12901
imp 12902 89
+ 556 17
= 12904 450
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 546 12909
imp 12910 89
= 751 12348
imp 12912 89
all 12913
imp 12914 89
* 12348 1
+ 12916 127
= 12917 598
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12915 12922
imp 12923 89
= 7 12348
imp 12925 89
all 12926
imp 12927 89
+ 12916 5
= 12929 598
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12928 12934
imp 12935 89
imp 12936 1175
imp 12924 12937
* 12375 1
+ 12939 17
= 12940 605
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12379 12945
imp 12946 89
= 7 12375
imp 12948 89
all 12949
imp 12950 89
+ 12939 5
= 12952 605
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
imp 12959 119
imp 12947 12960
all 12961
= 673 776
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 672 12967
imp 12968 89
= 390 776
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 388 12974
imp 12975 89
imp 12976 119
imp 12969 12977
all 12978
all 12979
spec 692 142 2407
spec 12980 267 12981
spec 12962 5 12982
spec 12938 1 12983
+ 12353 5
= 598 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 12928 12990
imp 12991 89
imp 12992 12936
* 600 1
+ 12994 5
= 12995 605
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 604 13000
imp 13001 89
imp 614 13002
all 13003
= 776 274
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 272 13009
imp 13010 89
= 404 776
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 272 13016
imp 13017 89
imp 13011 13018
all 13019
all 13020
spec 697 142 2407
spec 13021 127 13022
spec 13004 17 13023
spec 12993 5 13024
mp 555 13025 2407
mp 12911 12984 13026
spec 12993 1 13024
mp 710 13028 2407
mp 12903 13027 13029
intro 13030
intro 13031
gen 13032
gen 13033
gen 13034
gen 13035
gen 13036
mp 717 12895 13037
intro 13038
mp 272 2407 2407
intro 13040
intro 13041
mp 280 2407 13042
intro 13043
dne 13044
mp 272 2407 13045
mp 278 2407 2407
intro 13047
intro 13048
mp 280 2407 13049
intro 13050
dne 13051
spec 12906 1 2407
* 514 5
+ 13054 17
= 13055 1
subst 1864 142 274 2407 5136
= 13055 42
= 556 547
spec 66 268 2407
spec 13059 1 13060
refl 404
law 13062
subst 13058 403 273 13061 13063
subst 13056 274 142 13057 13064
mp 405 13053 13065
intro 13066
mp 12908 2407 13067
intro 13068
gen 13069
mp 277 13052 13070
intro 13071
dne 13072
mp 408 13046 13073
intro 13074
intro 13075
gen 13076
gen 13077
gen 13078
gen 13079
mp 698 13039 13080
intro 13081
imp 659 89
all 13083
+ 654 17
= 655 13085
= 4398 9543
= 142 127
imp 13087 13088
spec 5122 17 5123
spec 13089 654 13090
+ 5483 142
= 13092 1
+ 5469 127
+ 5483 127
= 13094 13095
= 751 649
imp 13097 89
all 13098
imp 13099 89
= 648 859
imp 13101 89
all 13102
imp 13103 89
+ 1449 127
= 13105 598
+ 5469 142
= 13107 598
imp 13108 219
imp 13106 13109
imp 13104 13110
= 1558 1534
imp 13112 89
all 13113
imp 13114 89
+ 1632 142
= 13116 605
* 859 1
+ 13118 450
= 13119 605
imp 13120 219
imp 13117 13121
imp 13115 13122
all 13123
= 2310 1734
imp 13125 89
all 13126
imp 13127 89
+ 2877 450
= 13129 776
* 1534 1
+ 13131 17
= 13132 776
imp 13133 219
imp 13130 13134
imp 13128 13135
all 13136
all 13137
= 648 1699
imp 13139 89
all 13140
imp 13141 89
+ 1735 127
= 13143 809
* 1734 1
+ 13145 17
= 13146 809
imp 13147 219
imp 13144 13148
imp 13142 13149
all 13150
all 13151
all 13152
all 8403
spec 667 450 2407
spec 13154 142 13155
spec 13153 17 13156
spec 13138 127 13157
spec 13124 1 13158
spec 13111 5 13159
mp 13100 13160 2407
mp 659 13161 2407
mp 656 13162 2407
mp 123 6482 13163
= 1558 859
imp 13165 89
all 13166
imp 13167 89
= 13092 598
= 13094 598
imp 13170 365
imp 13169 13171
imp 13168 13172
= 2310 1534
imp 13174 89
all 13175
imp 13176 89
+ 1632 450
= 13178 605
+ 13118 142
= 13180 605
imp 13181 219
imp 13179 13182
imp 13177 13183
all 13184
= 1535 1734
imp 13186 89
all 13187
imp 13188 89
+ 2877 598
= 13190 776
imp 13191 13134
imp 13189 13192
all 13193
all 13194
spec 13153 127 13156
spec 13195 17 13196
spec 13185 5 13197
spec 13173 1 13198
mp 653 13199 2407
mp 656 13200 2407
mp 659 13201 2407
mp 219 13164 13202
subst 955 5 1 13203 4496
subst 1382 1 5 13204 5342
refl 13085
law 13206
subst 13096 5 1 13205 13207
= 1 13105
refl 658
law 13210
subst 13209 658 450 2407 13211
subst 5016 658 13085 13208 13212
subst 13093 450 13085 13213 2407
mp 13086 13091 13214
mp 5481 2407 13215
intro 13216
gen 13217
mp 13084 2407 13218
intro 13219
dne 13220
mp 37 2407 13221
intro 13222
gen 13223
mp 676 2407 13224
intro 13225
dne 13226
intro 13227
mp 684 2407 2407
intro 13229
intro 13230
mp 686 2407 13231
intro 13232
dne 13233
mp 684 13228 13234
intro 13235
mp 388 2407 2407
intro 13237
intro 13238
mp 686 2407 13239
intro 13240
dne 13241
mp 388 13236 13242
intro 13243
mp 687 13244 2407
intro 13245
mp 677 2407 2407
intro 13247
intro 13248
mp 679 2407 13249
intro 13250
dne 13251
mp 677 13246 13252
intro 13253
intro 10531
intro 13255
mp 679 2407 13256
intro 13257
dne 13258
mp 672 13254 13259
intro 13260
mp 680 13261 2407
intro 13262
intro 13263
gen 13264
gen 13265
gen 13266
gen 13267
mp 693 13082 13268
intro 13269
s 13092
+ 13271 1
= 13272 13092
imp 13273 89
all 13274
imp 13275 89
spec 196 655 2407
+ 13105 1
= 13278 13092
imp 13279 89
all 13280
imp 13281 89
= 13272 13105
imp 13283 89
all 13284
imp 13285 89
+ 6215 450
s 13287
+ 13288 1
* 859 17
+ 13290 142
= 13289 13291
imp 13292 89
all 13293
imp 13294 89
+ 13291 1
= 13296 5
imp 13297 89
all 13298
imp 13299 89
= 13289 5
imp 13301 89
all 13302
imp 13303 89
imp 13300 13304
imp 13295 13305
* 1534 142
+ 13307 598
s 13308
+ 13309 1
= 13310 17
imp 13311 89
all 13312
imp 13313 89
= 13310 5
imp 13315 89
all 13316
imp 13317 89
imp 123 13318
imp 13314 13319
all 13320
s 655
spec 140 13322 2407
spec 13321 658 13323
spec 13306 655 13324
+ 5483 649
+ 13326 1
= 13327 13105
imp 13328 89
all 13329
imp 13330 89
= 13272 13326
imp 13332 89
all 13333
imp 13334 89
+ 6215 859
= 13289 13336
imp 13337 89
all 13338
imp 13339 89
+ 13336 1
= 13341 5
imp 13342 89
all 13343
imp 13344 89
imp 13345 13304
imp 13340 13346
+ 654 647
spec 13321 13348 13323
spec 13347 658 13349
+ 5483 647
+ 13351 1
= 13352 13326
imp 13353 89
all 13354
imp 13355 89
= 13272 13351
imp 13357 89
all 13358
imp 13359 89
+ 6215 649
= 13289 13361
imp 13362 89
all 13363
imp 13364 89
+ 13361 1
= 13366 5
imp 13367 89
all 13368
imp 13369 89
imp 13370 13304
imp 13365 13371
+ 654 384
spec 13321 13373 13323
spec 13372 13348 13374
= 13322 13373
= 13271 1
imp 13377 13304
spec 125 13322 2407
spec 13378 13373 13379
= 1 13351
addS 654 127
law 13382
refl 13373
law 13384
subst 13381 13373 13322 13383 13385
mp 13376 13380 13386
mp 13360 13375 13387
+ 5483 1
= 13389 5483
imp 13390 89
all 13391
imp 13392 89
+ 6215 1
= 13394 6215
imp 13395 89
all 13396
imp 13397 89
+ 6215 5
= 13366 13399
imp 13400 89
all 13401
imp 13402 89
imp 8529 13403
imp 13398 13404
+ 13307 1
= 13406 13307
imp 13407 89
all 13408
imp 13409 89
+ 13307 17
+ 13411 1
+ 13307 5
= 13412 13413
imp 13414 89
all 13415
imp 13416 89
imp 123 13417
imp 13410 13418
all 13419
+ 11402 1
= 13421 127
imp 13422 89
all 13423
imp 13424 89
+ 11402 17
+ 13426 1
= 13427 150
imp 13428 89
all 13429
imp 13430 89
imp 123 13431
imp 13425 13432
all 13433
all 13434
spec 159 654 2407
spec 13435 654 13436
spec 13420 384 13437
spec 13405 647 13438
spec 107 654 2407
mp 13393 13439 13440
mp 653 13441 2407
mp 13356 13388 13442
mp 13335 13350 13443
+ 1449 1
= 13445 13105
imp 13446 89
all 13447
imp 13448 89
= 13327 1449
imp 13450 89
all 13451
imp 13452 89
= 13341 13290
imp 13454 89
all 13455
imp 13456 89
+ 13290 1
= 13458 5
imp 13459 89
all 13460
imp 13461 89
imp 13462 13345
imp 13457 13463
+ 13307 1534
+ 13465 1
= 13466 17
imp 13467 89
all 13468
imp 13469 89
= 13466 5
imp 13471 89
all 13472
imp 13473 89
imp 123 13474
imp 13470 13475
all 13476
spec 140 13348 2407
spec 13477 657 13478
spec 13464 658 13479
* 649 183
+ 13481 1
= 13482 1449
imp 13483 89
all 13484
imp 13485 89
= 13327 13481
imp 13487 89
all 13488
imp 13489 89
* 859 384
= 13341 13491
imp 13492 89
all 13493
imp 13494 89
+ 13491 1
= 13496 5
imp 13497 89
all 13498
imp 13499 89
imp 13500 13345
imp 13495 13501
* 647 6
spec 13477 13503 13478
spec 13502 657 13504
= 13348 13503
= 13326 1
imp 13507 13345
spec 125 13348 2407
spec 13508 13503 13509
= 1 13481
mulS 647 5
law 13512
refl 13503
law 13514
subst 13511 13503 13348 13513 13515
mp 13506 13510 13516
mp 13490 13505 13517
= 13496 1632
imp 13519 89
all 13520
imp 13521 89
imp 6043 13522
imp 6214 13523
= 1535 1534
imp 13525 89
all 13526
imp 13527 89
* 1534 17
+ 13529 1
= 13530 2877
imp 13531 89
all 13532
imp 13533 89
imp 123 13534
imp 13528 13535
all 13536
= 2528 127
imp 13538 89
all 13539
imp 13540 89
* 1734 17
+ 13542 1
= 13543 163
imp 13544 89
all 13545
imp 13546 89
imp 123 13547
imp 13541 13548
all 13549
all 13550
spec 172 647 2407
spec 13551 647 13552
spec 13537 6 13553
spec 13524 1 13554
mp 6210 13555 6249
mp 201 13556 2407
mp 13486 13518 13557
mp 13453 13480 13558
= 658 658
spec 13447 17 2407
mp 13560 13561 13211
intro 13562
mp 13449 13559 13563
mp 13331 13444 13564
mp 13286 13325 13565
= 658 655
= 13105 1
imp 13568 13300
spec 125 658 2407
spec 13569 655 13570
= 1 13092
refl 655
law 13573
subst 13572 655 450 2407 13574
subst 13568 450 655 13575 2407
mp 13567 13571 13576
mp 13282 13566 13577
mp 13276 13277 13578
intro 13579
imp 219 89
spec 645 1 2407
spec 644 5 13582
mp 13581 13583 2407
mp 201 13580 13584
intro 13585
dne 13586
intro 13587
intro 13588
intro 13589
gen 13590
gen 13591
gen 13592
gen 13593
gen 13594
gen 13595
mp 668 13270 13596
intro 13597
imp 1382 89
spec 225 1 2407
spec 224 5 13600
mp 219 13601 10240
imp 1175 136
spec 125 5 2407
spec 13603 1 13604
subst 1382 1 5 2407 5342
mp 119 13605 13606
mp 123 2407 13607
intro 13608
mp 13599 13602 13609
intro 13610
gen 13611
gen 13612
mp 646 13598 13613
intro 13614
+ 5 273
= 13616 142
spec 7428 273 2407
* 5 514
+ 17 13619
= 13620 1
spec 4466 273 4467
subst 13621 274 142 13057 13622
mp 13617 13618 13623
intro 13624
mp 7430 2407 13625
intro 13626
gen 13627
mp 277 13052 13628
intro 13629
dne 13630
intro 13631
gen 13632
gen 13633
gen 13634
gen 13635
mp 643 13615 13636
intro 13637
s 8427
* 13639 1
* 12348 17
s 13641
= 13640 13642
imp 13643 89
all 13644
imp 13645 89
imp 1127 13646
all 13647
imp 13648 89
all 13649
imp 219 454
imp 330 13651
all 13652
* 6 598
s 13654
* 13655 1
* 10999 17
s 13657
= 13656 13658
imp 13659 89
all 13660
imp 13661 89
imp 509 13662
all 13663
imp 13664 89
all 13665
imp 13666 89
imp 13653 13667
imp 445 13668
spec 528 17 2407
spec 13669 5 13670
mp 579 13671 2407
mp 586 13672 2407
+ 12353 127
= 5 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 12915 13679
imp 13680 89
imp 785 12011
imp 769 13682
all 13683
all 13684
imp 13685 89
imp 13681 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
s 13054
* 513 450
+ 13693 17
* 13692 13694
+ 450 13695
= 13696 548
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 546 13701
imp 13702 89
* 12375 127
s 13704
* 12374 605
+ 13706 142
* 13705 13707
+ 605 13708
= 13709 607
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 604 13714
imp 13715 89
imp 614 13716
imp 597 13717
all 13718
all 13719
imp 13720 89
imp 13703 13721
imp 13722 89
s 403
* 267 142
+ 13725 5
* 13724 13726
+ 142 13727
spec 13689 13728 2407
= 25 513
imp 13730 89
all 13731
imp 13732 89
imp 136 11229
spec 190 5 2407
spec 13734 267 13735
= 143 513
imp 13737 89
all 13738
imp 13739 89
imp 3818 136
imp 8347 13741
imp 123 721
imp 1886 13743
all 13744
spec 140 5 2407
spec 13745 127 13746
spec 13742 267 13747
mp 7348 13748 2407
+ 10902 1
= 13750 513
imp 13751 89
all 13752
imp 13753 89
= 143 10902
imp 13755 89
all 13756
imp 13757 89
* 51 450
= 1875 13759
imp 13760 89
all 13761
imp 13762 89
+ 13759 1
= 13764 5
imp 13765 89
all 13766
imp 13767 89
imp 13768 3818
imp 13763 13769
spec 5626 6343 5627
spec 13770 267 13771
= 127 6343
spec 10111 6343 10112
= 1 10902
spec 56 127 2407
refl 6343
law 13777
subst 13775 6343 127 13776 13778
mp 13773 13774 13779
mp 13758 13772 13780
= 143 142
imp 13782 89
all 13783
imp 13784 89
= 13764 654
imp 13786 89
all 13787
imp 13788 89
imp 3818 13789
imp 8307 13790
= 317 649
imp 13792 89
all 13793
imp 13794 89
+ 5936 1
= 13796 1449
imp 13797 89
all 13798
imp 13799 89
imp 123 13800
imp 13795 13801
all 13802
= 13796 163
imp 13804 89
all 13805
imp 13806 89
imp 123 13807
imp 579 13808
all 13809
all 13810
spec 172 51 2407
spec 13811 183 13812
spec 13803 127 13813
spec 13791 127 13814
spec 321 17 2407
mp 8303 13815 13816
spec 107 127 2407
mp 13785 13817 13818
mp 13754 13781 13819
mp 13740 13749 13820
mp 13733 13736 13821
mp 546 2407 13822
* 1 13726
+ 13824 142
* 13825 268
+ 13826 5
= 13728 13827
spec 13698 13825 2407
s 556
* 13830 13694
+ 450 13831
* 1 13694
+ 13833 450
* 13834 514
+ 13835 17
= 13832 13836
s 12916
* 12347 598
+ 13839 5
* 13838 13840
+ 598 13841
* 1 13840
+ 13843 598
* 13844 12348
+ 13845 5
= 13842 13846
all 13847
s 12939
* 12374 17
+ 13850 5
* 13849 13851
+ 17 13852
* 1 13851
+ 13854 17
* 13855 12375
+ 13856 5
= 13853 13857
all 13858
all 13859
spec 541 267 2407
spec 13860 142 13861
spec 13848 5 13862
spec 13837 1 13863
mp 13828 13829 13864
intro 13865
mp 13700 13823 13866
intro 13867
mp 13703 2407 13868
= 12994 13708
imp 13870 89
all 13871
imp 13872 89
* 11562 1
= 13874 5
imp 13875 89
all 13876
imp 13877 89
+ 776 5
= 13879 11599
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 11598 13884
imp 13885 89
imp 13878 13886
imp 11606 13887
+ 13839 127
* 13642 13889
= 184 11608
imp 13891 89
all 13892
imp 13893 89
+ 11613 17
= 809 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13894 13900
imp 13901 89
* 11608 1
= 13903 5
imp 13904 89
all 13905
imp 13906 89
+ 809 5
= 13908 13895
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13894 13913
imp 13914 89
imp 13907 13915
imp 13902 13916
all 13917
= 184 12128
imp 13919 89
all 13920
imp 13921 89
+ 12133 17
= 1548 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13922 13928
imp 13929 89
* 12128 1
= 13931 5
imp 13932 89
all 13933
imp 13934 89
+ 1548 5
= 13936 13923
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13922 13941
imp 13942 89
imp 13935 13943
imp 13930 13944
all 13945
all 13946
= 1691 548
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 546 13952
imp 13953 89
+ 1691 5
= 13955 548
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 546 13960
imp 13961 89
imp 560 13962
imp 13954 13963
all 13964
all 13965
all 13966
spec 574 598 2407
spec 13967 450 13968
spec 13947 5 13969
spec 13918 1 13970
spec 13888 13890 13971
mp 614 13972 2407
= 12994 13705
imp 13974 89
all 13975
imp 13976 89
* 859 605
s 13978
* 13979 142
s 13980
= 13874 13981
imp 13982 89
all 13983
imp 13984 89
* 13981 5
= 13874 13986
imp 13987 89
all 13988
imp 13989 89
imp 13985 13990
= 13903 17
imp 13992 89
all 13993
imp 13994 89
= 13903 69
imp 13996 89
all 13997
imp 13998 89
imp 13995 13999
all 14000
spec 350 13639 2407
spec 14001 13642 14002
spec 13991 13889 14003
* 6 605
s 14005
* 14006 1
= 14007 13981
imp 14008 89
all 14009
imp 14010 89
imp 7902 14011
spec 14012 5 2407
mp 597 14013 2407
mp 13977 14004 14014
mp 13873 13973 14015
intro 14016
intro 14017
gen 14018
gen 14019
mp 13720 13869 14020
intro 14021
mp 13723 13729 14022
intro 14023
mp 13691 2407 14024
intro 14025
gen 14026
mp 13650 13673 14027
intro 14028
dne 14029
intro 14030
intro 14031
intro 14032
gen 14033
gen 14034
gen 14035
gen 14036
mp 638 13638 14037
intro 14038
mp 546 2407 2407
intro 14040
intro 14041
mp 554 2407 14042
intro 14043
dne 14044
mp 546 2407 14045
mp 552 2407 2407
intro 14047
intro 14048
mp 554 2407 14049
intro 14050
dne 14051
+ 598 17
= 14053 13674
imp 14054 89
all 14055
imp 14056 89
= 12916 17
imp 14058 89
all 14059
+ 12380 142
= 1887 14061
imp 14062 89
all 14063
imp 14064 89
* 8 12348
+ 14066 127
= 14053 14067
spec 14063 8 2407
* 18 12375
+ 14070 142
= 9543 14071
* 5 12348
+ 14073 127
subst 2303 598 14074 2407 4964
* 17 12375
+ 14076 142
+ 14077 1
= 14078 14071
* 12375 5
= 1 14080
refl 12916
law 14082
subst 14081 12916 17 2407 14083
subst 935 17 12916 14084 4789
+ 14077 14080
= 14086 1
* 1 6864
* 5 6864
* 5 450
+ 14090 127
+ 14089 14091
+ 5 14092
+ 4528 14093
+ 14088 14094
+ 1 14095
= 1 14071
= 14071 1
+ 14089 14090
+ 5 14099
+ 4528 14100
+ 14088 14101
+ 1 14102
+ 14103 127
* 5 6924
* 17 6924
+ 14106 9125
+ 17 14107
+ 9261 14108
+ 14105 14109
+ 5 14110
+ 14111 142
= 14112 1
+ 14102 127
+ 1 14114
+ 14110 142
+ 5 14116
= 14117 8
= 14116 1
+ 14101 127
+ 14088 14120
+ 14109 142
+ 14105 14122
+ 14105 1
= 14123 14124
= 14122 1
+ 14100 127
+ 4528 14127
+ 14108 142
+ 9261 14129
+ 9261 1
= 14130 14131
= 14129 1
+ 14099 127
+ 5 14134
+ 14107 142
+ 17 14136
= 14137 25
+ 14107 1
+ 9125 1
+ 14106 14140
= 14139 14141
* 598 605
* 127 14143
+ 14144 5
+ 14145 1
+ 14144 8
= 14146 14147
all 14148
spec 23 14089 2407
spec 14149 14090 14150
spec 14142 127 14151
refl 14135
law 14153
subst 14138 14134 14092 14152 14154
+ 14108 1
+ 17 14139
= 14156 14157
spec 4409 14099 4410
spec 14158 127 14159
subst 14133 14135 14093 14155 14160
refl 14128
law 14162
subst 14132 14127 14093 14161 14163
+ 14109 1
+ 9261 14156
= 14165 14166
+ 9263 5
+ 14168 1
+ 9263 8
= 14169 14170
all 14171
spec 23 4528 2407
spec 14172 14100 14173
spec 14167 127 14174
subst 14126 14128 14094 14164 14175
refl 14121
law 14177
subst 14125 14120 14094 14176 14178
+ 14110 1
+ 14105 14165
= 14180 14181
* 17 14143
+ 14183 5
+ 14184 1
+ 14183 8
= 14185 14186
all 14187
spec 23 14088 2407
spec 14188 14101 14189
spec 14182 127 14190
subst 14119 14121 14095 14179 14191
refl 14115
law 14193
subst 14118 14114 14095 14192 14194
+ 14111 1
+ 5 14180
= 14196 14197
spec 23 1 2407
spec 22 14102 14199
spec 14198 127 14200
subst 14113 14115 14096 14195 14201
= 14071 4398
= 14070 1
+ 6864 450
+ 51 14205
* 13 14206
+ 6924 598
+ 51 14208
* 9953 14209
= 14210 1
+ 14088 4528
+ 1 14212
+ 14213 14100
+ 14105 9261
+ 5 14215
+ 14216 14108
= 14217 1
+ 14212 14100
+ 1 14219
+ 14215 14108
+ 5 14221
= 14222 8
+ 14215 1
+ 14105 14131
= 14224 14225
spec 14188 4528 14189
spec 14226 14100 14227
refl 14220
law 14229
subst 14223 14219 14102 14228 14230
+ 14216 1
+ 5 14224
= 14232 14233
spec 22 14212 14199
spec 14234 14100 14235
subst 14218 14220 14103 14231 14236
* 1 14206
* 5 14206
+ 14238 14239
* 5 14209
* 17 14209
+ 14241 14242
= 14243 1
+ 14213 14239
+ 14216 14242
= 14246 14232
= 14242 1
* 5 14205
+ 4647 14249
* 17 14208
+ 6632 14251
= 14252 1
+ 5 14249
+ 17 14251
= 14255 25
+ 6924 1
* 17 14257
+ 14106 70
= 14258 14259
* 127 8
+ 163 339
= 14261 14262
all 14263
spec 74 5 2407
spec 14264 6864 14265
spec 14260 450 14266
refl 14254
law 14268
subst 14256 14249 14099 14267 14269
+ 1 14251
= 14252 14271
spec 53 5 2407
refl 14250
law 14274
subst 14272 4647 5 14273 14275
subst 14253 14254 14100 14270 14276
* 17 317
+ 6632 70
= 14278 14279
spec 14264 51 14265
spec 14280 14205 14281
subst 14248 14250 14100 14277 14282
refl 14245
law 14284
subst 14247 14239 14100 14283 14285
+ 1 14242
= 14243 14287
= 14241 1
* 1 14205
+ 52 14290
* 5 14208
+ 4647 14292
= 14293 1
+ 1 14290
+ 5 14292
= 14296 8
* 5 14257
+ 14105 59
= 14298 14299
spec 73 6864 4657
spec 14300 450 14301
refl 14295
law 14303
subst 14297 14290 14212 14302 14304
+ 1 14292
= 14293 14306
refl 14291
law 14308
subst 14307 52 1 4665 14309
subst 14294 14295 14213 14305 14310
spec 4672 14205 4673
subst 14289 14291 14213 14311 14312
refl 14240
law 14314
subst 14288 14238 14213 14313 14315
subst 14244 14245 14214 14286 14316
* 9953 1
+ 59 70
= 14318 14319
spec 80 1 2407
spec 79 5 14321
spec 14320 14206 14322
subst 14211 14240 14214 14317 14323
subst 14211 14214 14103 14237 14324
* 13 12348
* 9953 12375
= 14327 14318
= 12375 1
+ 14205 51
+ 14208 51
= 14331 1
+ 51 450
+ 6864 14333
+ 6924 317
+ 51 14257
= 14335 14336
+ 14143 8
+ 14143 1
+ 5 14339
= 14338 14340
all 14341
spec 34 6864 2407
spec 14342 51 14343
spec 14337 450 14344
+ 6864 4593
+ 598 51
+ 6924 14347
= 14348 14257
spec 9615 51 9616
refl 14346
law 14351
subst 14349 4593 14333 14350 14352
+ 14208 1
+ 6924 1542
= 14354 14355
+ 14143 5
+ 14357 1
= 14358 14338
all 14359
spec 23 6864 2407
spec 14360 450 14361
spec 14356 51 14362
subst 14332 14346 14334 14353 14363
subst 14332 14334 14206 14345 14364
s 14205
= 1 14331
+ 14205 0
s 14368
+ 14208 0
s 14370
= 14371 208
add0 14205
law 14373
refl 14369
law 14375
subst 14372 14368 14205 14374 14376
addS 14205 0
law 14378
subst 14332 14369 14366 14377 14379
refl 14330
law 14381
subst 14367 14330 14366 14380 14382
= 12375 208
= 12374 1
* 4581 450
* 14333 598
= 14387 1
+ 450 6864
spec 9615 6864 9616
+ 13759 6864
* 51 598
+ 14392 6924
+ 1 6924
= 14393 14394
spec 56 450 2407
refl 14391
law 14397
subst 14395 13759 450 14396 14398
* 14333 1
+ 55 1032
= 14400 14401
spec 4572 142 4573
spec 14402 450 14403
subst 14388 14391 14389 14399 14404
subst 14388 14389 14205 14390 14405
= 12374 9149
= 649 1
= 1 4593
= 4593 1
+ 142 0
s 14411
= 4105 208
add0 142
law 14414
refl 14412
law 14416
subst 14413 14411 142 14415 14417
addS 142 0
law 14419
subst 14410 14412 647 14418 14420
refl 4395
law 14422
subst 14409 4395 647 14421 14423
subst 14408 4395 4581 4599 14424
refl 12347
law 14426
subst 14407 647 4581 14425 14427
subst 14385 14386 14205 14406 14428
refl 12348
law 14430
subst 14384 12347 14205 14429 14431
subst 14329 14366 14330 14383 14432
subst 14329 14330 14206 14365 14433
refl 14326
law 14435
subst 14328 12348 14206 14434 14436
= 14070 12380
refl 14066
law 14439
subst 14438 8 13 9975 14440
subst 14204 14326 14207 14437 14441
subst 14204 14207 14103 14325 14442
refl 14067
law 14444
subst 14203 14066 14103 14443 14445
subst 14098 14104 14096 14202 14446
subst 14097 14067 14096 14447 14445
+ 14093 14213
+ 9125 142
+ 14106 14450
+ 17 14451
+ 14452 14216
= 14453 1
+ 4528 14092
+ 14088 14455
+ 1 14456
+ 5 14457
+ 9261 14451
+ 14105 14459
+ 5 14460
+ 17 14461
= 14462 1
+ 5 14456
+ 1 14464
+ 17 14460
+ 5 14466
= 14467 8
= 14466 1
+ 5 14455
+ 14088 14470
+ 17 14459
+ 14105 14472
= 14473 14124
+ 17 14131
+ 9261 25
= 14475 14476
spec 4389 4528 4390
spec 14477 14092 14478
refl 14471
law 14480
subst 14474 14470 14094 14479 14481
+ 17 14124
+ 14105 25
= 14483 14484
spec 4389 14088 4390
spec 14485 14455 14486
subst 14469 14471 14095 14482 14487
refl 14465
law 14489
subst 14468 14464 14095 14488 14490
spec 4389 1 4390
spec 32 14456 14492
subst 14463 14465 14096 14491 14493
+ 14092 14213
+ 5 14495
+ 14451 14216
+ 17 14497
= 14498 25
= 14497 1
+ 4528 14091
+ 14088 14501
+ 1 14502
+ 14089 14503
+ 9261 14450
+ 14105 14505
+ 5 14506
+ 14106 14507
= 14508 1
+ 14089 14502
+ 1 14510
+ 14106 14506
+ 5 14512
= 14513 8
= 14512 1
+ 14089 14501
+ 14088 14516
+ 14106 14505
+ 14105 14518
= 14519 14124
+ 14106 14131
+ 14106 1
+ 9261 14522
= 14521 14523
+ 14144 1
+ 5 14525
= 14147 14526
all 14527
spec 34 14089 2407
spec 14528 4528 14529
spec 14524 14091 14530
refl 14517
law 14532
subst 14520 14516 14455 14531 14533
+ 14106 14124
+ 14105 14522
= 14535 14536
spec 14528 14088 14529
spec 14537 14501 14538
subst 14515 14517 14456 14534 14539
refl 14511
law 14541
subst 14514 14510 14456 14540 14542
+ 14106 8
+ 5 14522
= 14544 14545
spec 14528 1 14529
spec 14546 14502 14547
subst 14509 14511 14457 14543 14548
+ 14091 14213
+ 14089 14550
+ 14450 14216
+ 14106 14552
= 14553 14522
= 14552 1
+ 4528 127
+ 14088 14556
+ 1 14557
+ 14090 14558
+ 9261 142
+ 14105 14560
+ 5 14561
+ 9125 14562
= 14563 1
+ 14090 14557
+ 1 14565
+ 9125 14561
+ 5 14567
= 14568 8
= 14567 1
+ 14090 14556
+ 14088 14571
+ 9125 14560
+ 14105 14573
= 14574 14124
+ 9125 14131
+ 9261 14140
= 14576 14577
+ 9192 8
+ 9192 1
+ 5 14580
= 14579 14581
all 14582
spec 34 14090 2407
spec 14583 4528 14584
spec 14578 127 14585
refl 14572
law 14587
subst 14575 14571 14501 14586 14588
+ 9125 14124
+ 14105 14140
= 14590 14591
spec 14583 14088 14584
spec 14592 14556 14593
subst 14570 14572 14502 14589 14594
refl 14566
law 14596
subst 14569 14565 14502 14595 14597
+ 9125 8
+ 5 14140
= 14599 14600
spec 14583 1 14584
spec 14601 14557 14602
subst 14564 14566 14503 14598 14603
+ 127 14213
+ 14090 14605
+ 142 14216
+ 9125 14607
= 14608 14140
= 14607 1
+ 127 14212
+ 1 14611
+ 142 14215
+ 5 14613
= 14614 8
= 14613 1
+ 127 4528
+ 14088 14617
+ 142 9261
+ 14105 14619
= 14620 14124
spec 4399 4528 4400
refl 14618
law 14623
subst 14621 14617 14556 14622 14624
+ 142 14124
+ 14105 143
= 14626 14627
spec 4458 14088 4459
spec 14628 4528 14629
subst 14616 14618 14557 14625 14630
refl 14612
law 14632
subst 14615 14611 14557 14631 14633
spec 4458 1 4459
spec 4588 14212 14635
subst 14610 14612 14558 14634 14636
refl 14606
law 14638
subst 14609 14605 14558 14637 14639
+ 14450 1
+ 9125 143
= 14641 14642
+ 9192 5
+ 14644 1
= 14645 14579
all 14646
spec 23 14090 2407
spec 14647 127 14648
spec 14643 14213 14649
subst 14555 14606 14559 14640 14650
subst 14555 14559 14503 14604 14651
refl 14551
law 14653
subst 14554 14550 14503 14652 14654
+ 14451 1
+ 14106 14641
= 14656 14657
spec 14149 14091 14150
spec 14658 14213 14659
subst 14500 14551 14504 14655 14660
subst 14500 14504 14457 14549 14661
refl 14496
law 14663
subst 14499 14495 14457 14662 14664
+ 14452 1
+ 17 14656
= 14666 14667
spec 4409 14092 4410
spec 14668 14213 14669
subst 14454 14496 14458 14665 14670
subst 14454 14458 14096 14494 14671
+ 14093 12916
+ 14452 14080
= 14674 14666
= 14080 1
* 14206 1
* 14209 5
= 14678 1
* 14205 1
+ 55 14680
* 14208 5
+ 248 14682
= 14683 1
+ 1 14680
+ 5 14682
= 14686 8
= 14682 1
+ 7135 1032
* 6924 5
+ 14690 6936
= 14691 1
+ 14088 1032
+ 14105 6936
= 14694 14124
= 2283 9149
spec 66 450 2407
spec 14696 1 14697
refl 14693
law 14699
subst 14695 1032 4528 14698 14700
= 14691 10260
= 14690 1
* 142 4528
* 450 9261
= 14705 1
* 2831 450
* 14090 1
* 5 1032
= 14708 14709
spec 85 142 2841
spec 14710 450 14711
* 1065 450
* 1030 598
= 14714 9149
refl 14713
law 14716
subst 14715 1065 2831 4531 14717
= 1 14714
spec 7298 1 7299
spec 7120 450 14720
subst 14719 14713 14704 14721 14717
subst 14706 14713 14707 14718 14722
subst 14706 14707 14088 14712 14723
* 450 6936
= 14725 1032
refl 7136
law 14727
subst 14726 1032 4528 14698 14728
* 6924 1
* 450 2283
= 14730 14731
spec 7298 450 7299
spec 14732 1 14733
subst 14703 7136 14704 14729 14734
subst 14703 14704 14088 14724 14735
refl 14689
law 14737
subst 14702 7135 14088 14736 14738
subst 14692 14693 14212 14701 14739
* 14208 1
+ 14730 2283
= 14741 14742
* 14357 1
* 14143 1
+ 14745 59
= 14744 14746
all 14747
spec 80 6864 2407
spec 14748 450 14749
spec 14743 1 14750
subst 14688 14689 14212 14740 14751
refl 14685
law 14753
subst 14687 14680 14212 14752 14754
+ 1 14682
= 14683 14756
refl 14681
law 14758
subst 14757 55 1 4561 14759
subst 14684 14685 14213 14755 14760
* 14209 1
+ 55 14741
= 14762 14763
spec 4572 14205 4573
spec 14764 1 14765
subst 14679 14681 14213 14761 14766
= 14080 64
subst 14768 12348 14206 14434 14083
subst 14676 14677 14213 14767 14769
refl 14673
law 14771
subst 14675 12916 14213 14770 14772
+ 1 14080
= 14086 14774
= 14077 1
= 14077 4398
= 14076 1
= 14076 70
refl 14073
law 14780
subst 14779 12348 14206 14434 14781
subst 14778 14239 14100 14283 14782
refl 14074
law 14784
subst 14777 14073 14100 14783 14785
subst 14776 14127 14093 14161 14786
+ 14074 12916
refl 14788
law 14789
subst 14775 14074 14093 14787 14790
subst 14087 14673 14449 14773 14791
subst 14087 14449 14096 14672 14792
subst 14087 14096 14067 14448 14793
subst 14079 12916 17 14085 14794
subst 14072 14074 598 14075 14795
mp 14068 14069 14796
intro 14797
mp 14065 2407 14798
intro 14799
gen 14800
mp 14060 2407 14801
intro 14802
dne 14803
mp 14057 2407 14804
intro 14805
gen 14806
mp 551 14052 14807
intro 14808
dne 14809
mp 565 14046 14810
intro 14811
intro 14812
intro 14813
gen 14814
gen 14815
gen 14816
gen 14817
gen 14818
mp 575 14039 14819
intro 14820
* 752 1160
+ 127 14822
= 14823 1
* 127 127
* 17 14825
* 1 14826
+ 17 1305
+ 5 14828
+ 14827 14829
+ 7188 14830
+ 2820 14831
+ 64 14832
* 5 1160
+ 14834 127
* 14835 647
+ 14836 17
= 1 14837
= 14837 1
+ 14827 14828
+ 7188 14840
+ 2820 14841
+ 64 14842
+ 14843 5
* 5 1300
* 142 142
* 127 14846
* 5 14847
+ 127 5779
+ 14848 14849
+ 7091 14850
+ 14845 14851
+ 2854 14852
+ 14853 17
= 14854 1
+ 14842 5
+ 64 14856
+ 14852 17
+ 2854 14858
+ 2854 1
= 14859 14860
= 14858 1
+ 14841 5
+ 2820 14863
+ 14851 17
+ 14845 14865
+ 14845 1
= 14866 14867
= 14865 1
+ 14840 5
+ 7188 14870
+ 14850 17
+ 7091 14872
+ 7091 1
= 14873 14874
= 14872 1
+ 14828 5
+ 14827 14877
+ 14849 17
+ 14848 14879
+ 14848 1
= 14880 14881
= 14879 1
+ 5 1305
+ 17 14884
+ 127 25
+ 17 128
= 14886 14887
spec 4589 5 4590
spec 14888 1305 14889
+ 1305 5
+ 17 14891
+ 5779 17
+ 127 14893
= 14894 128
+ 5779 1
+ 1 5779
= 14896 14897
spec 15 1305 2407
spec 14898 5 14899
refl 14892
law 14901
subst 14895 14891 14884 14900 14902
+ 14849 1
+ 127 14896
= 14904 14905
spec 4608 1305 4609
spec 14906 5 14907
subst 14883 14892 14885 14903 14908
subst 14883 14885 14829 14890 14909
refl 14878
law 14911
subst 14882 14877 14829 14910 14912
+ 14850 1
+ 14848 14904
= 14914 14915
* 450 450
* 142 14917
* 17 14918
+ 14919 5
+ 14920 1
+ 14919 8
= 14921 14922
all 14923
spec 23 14827 2407
spec 14924 14828 14925
spec 14916 5 14926
subst 14876 14878 14830 14913 14927
refl 14871
law 14929
subst 14875 14870 14830 14928 14930
+ 14851 1
+ 7091 14914
= 14932 14933
* 17 6864
+ 14935 5
+ 14936 1
+ 14935 8
= 14937 14938
all 14939
spec 23 7188 2407
spec 14940 14840 14941
spec 14934 5 14942
subst 14869 14871 14831 14931 14943
refl 14864
law 14945
subst 14868 14863 14831 14944 14946
+ 14852 1
+ 14845 14932
= 14948 14949
* 17 6781
+ 14951 5
+ 14952 1
+ 14951 8
= 14953 14954
all 14955
spec 23 2820 2407
spec 14956 14841 14957
spec 14950 5 14958
subst 14862 14864 14832 14947 14959
refl 14857
law 14961
subst 14861 14856 14832 14960 14962
+ 14853 1
+ 2854 14948
= 14964 14965
+ 14891 1
+ 1305 8
= 14967 14968
all 14969
spec 23 64 2407
spec 14970 14842 14971
spec 14966 5 14972
subst 14855 14857 14833 14963 14973
= 14837 42
= 14836 1
+ 7188 17
+ 64 14977
* 14978 4381
+ 7091 127
+ 2854 14980
* 14981 4581
= 14982 1
+ 64 2820
+ 14984 14841
+ 2854 14845
+ 14986 1
+ 2854 14867
= 14987 14988
spec 14970 2820 14971
spec 14989 14841 14990
* 64 4381
* 14977 4381
+ 14992 14993
* 2854 4581
* 14980 4581
+ 14995 14996
= 14997 1
+ 14984 14993
+ 14986 14996
= 15000 14987
= 14996 1
+ 7188 14827
+ 15003 14828
+ 7091 14848
+ 15005 1
+ 7091 14881
= 15006 15007
spec 14940 14827 14941
spec 15008 14828 15009
* 7188 4381
* 17 4381
+ 15011 15012
* 7091 4581
* 127 4581
+ 15014 15015
= 15016 1
+ 15003 15012
+ 15005 15015
= 15019 15006
= 15015 1
+ 6632 1305
* 127 51
+ 15023 5779
= 15024 14897
refl 15022
law 15026
subst 15025 6632 17 6633 15027
* 127 317
+ 15023 339
= 15029 15030
* 142 8
+ 1063 1065
= 15032 15033
all 15034
spec 74 17 2407
spec 15035 51 15036
spec 15031 127 15037
subst 15021 15022 14828 15028 15038
refl 15018
law 15040
subst 15020 15012 14828 15039 15041
+ 1 15015
= 15016 15043
= 15014 1
* 7188 51
* 7188 127
+ 15046 15047
* 7091 51
* 7091 142
+ 15049 15050
= 15051 1
+ 7188 15047
+ 7091 15050
= 15054 14874
= 15050 1
* 1305 127
* 1 15057
* 5779 142
* 5 15059
= 15060 59
spec 7251 127 7252
refl 15058
law 15063
subst 15061 15057 14826 15062 15064
* 7091 1
* 5 7249
= 15066 15067
spec 85 1305 2841
spec 15068 127 15069
subst 15056 15058 14827 15065 15070
refl 15053
law 15072
subst 15055 15047 14827 15071 15073
+ 1 15050
= 15051 15075
spec 53 7188 2407
refl 15048
law 15078
subst 15076 15046 7188 15077 15079
subst 15052 15053 15003 15074 15080
* 7091 317
+ 15049 15066
= 15082 15083
* 14935 8
* 14935 5
* 14935 1
+ 15086 15087
= 15085 15088
all 15089
spec 74 7188 2407
spec 15090 51 15091
spec 15084 127 15092
subst 15045 15048 15003 15081 15093
refl 15013
law 15095
subst 15044 15011 15003 15094 15096
subst 15017 15018 15004 15042 15097
* 14980 1
+ 15066 339
= 15099 15100
* 14936 1
+ 15087 59
= 15102 15103
all 15104
spec 80 7188 2407
spec 15105 17 15106
spec 15101 4381 15107
subst 15002 15013 15004 15098 15108
subst 15002 15004 14841 15010 15109
refl 14999
law 15111
subst 15001 14993 14841 15110 15112
+ 1 14996
= 14997 15114
= 14995 1
* 64 51
+ 15117 2853
* 2854 51
* 2854 142
+ 15119 15120
= 15121 1
+ 64 2853
+ 2854 15120
= 15124 14860
refl 15123
law 15126
subst 15125 2853 2820 2859 15127
+ 1 15120
= 15121 15129
spec 53 64 2407
refl 15118
law 15132
subst 15130 15117 64 15131 15133
subst 15122 15123 14984 15128 15134
* 2854 317
+ 15119 2855
= 15136 15137
* 1305 8
* 1305 5
+ 15140 7221
= 15139 15141
all 15142
spec 74 64 2407
spec 15143 51 15144
spec 15138 127 15145
subst 15116 15118 14984 15135 15146
refl 14994
law 15148
subst 15115 14992 14984 15147 15149
subst 14998 14999 14985 15113 15150
* 14981 1
+ 2855 15099
= 15152 15153
* 14891 1
+ 7221 59
= 15155 15156
all 15157
spec 80 64 2407
spec 15158 14977 15159
spec 15154 4381 15160
subst 14983 14994 14985 15151 15161
subst 14983 14985 14843 14991 15162
* 14978 384
* 14981 647
= 15165 15152
= 647 1
= 1 4395
= 4395 1
s 7848
= 14412 208
refl 15170
law 15172
subst 15171 7848 127 7850 15173
addS 127 0
law 15175
subst 15169 15170 384 15174 15176
refl 4393
law 15178
subst 15168 4393 384 15177 15179
subst 15167 4393 4381 4401 15180
refl 15164
law 15182
subst 15166 384 4381 15181 15183
* 1 647
= 14836 15185
= 14835 1
+ 64 7188
+ 15188 17
+ 2854 7091
+ 15190 1
+ 2854 14874
= 15191 15192
spec 14970 7188 14971
spec 15193 17 15194
= 14835 9543
= 14834 1
* 1 14884
* 5 25
+ 2854 59
= 15199 15200
spec 73 5 4657
spec 15201 1305 15202
= 14834 59
= 1160 1
= 1160 42
refl 531
law 15207
subst 15206 434 1305 7197 15208
subst 15205 14891 14884 14900 15209
refl 534
law 15211
subst 15204 531 14884 15210 15212
subst 15197 15198 15188 15203 15213
refl 535
law 15215
subst 15196 534 15188 15214 15216
subst 15187 15189 14978 15195 15217
refl 536
law 15219
subst 15186 535 14978 15218 15220
subst 14976 15164 14979 15184 15221
subst 14976 14979 14843 15163 15222
refl 537
law 15224
subst 14975 536 14843 15223 15225
subst 14839 14844 14833 14974 15226
subst 14838 537 14833 15227 15225
+ 14827 14884
+ 7188 15229
+ 2820 15230
+ 64 15231
+ 17 15232
+ 17 5779
+ 14848 15234
+ 7091 15235
+ 14845 15236
+ 2854 15237
+ 127 15238
= 15239 1
+ 17 15231
+ 64 15241
+ 127 15237
+ 2854 15243
= 15244 14860
= 15243 1
+ 17 15230
+ 2820 15247
+ 127 15236
+ 14845 15249
= 15250 14867
= 15249 1
+ 17 15229
+ 7188 15253
+ 127 15235
+ 7091 15255
= 15256 14874
= 15255 1
+ 14827 14885
+ 127 15234
+ 14848 15260
= 15261 14881
refl 15259
law 15263
subst 15262 14885 14829 14890 15264
+ 127 14881
+ 14848 128
= 15266 15267
spec 4589 14827 4590
spec 15268 14884 15269
subst 15258 15259 14830 15265 15270
refl 15254
law 15272
subst 15257 15253 14830 15271 15273
+ 127 14874
+ 7091 128
= 15275 15276
spec 4589 7188 4590
spec 15277 15229 15278
subst 15252 15254 14831 15274 15279
refl 15248
law 15281
subst 15251 15247 14831 15280 15282
+ 127 14867
+ 14845 128
= 15284 15285
spec 4589 2820 4590
spec 15286 15230 15287
subst 15246 15248 14832 15283 15288
refl 15242
law 15290
subst 15245 15241 14832 15289 15291
+ 127 14860
+ 2854 128
= 15293 15294
spec 4589 64 4590
spec 15295 15231 15296
subst 15240 15242 14833 15292 15297
= 14823 128
= 14822 1
+ 1 2823
+ 51 15301
* 15302 14884
+ 5 2825
+ 51 15304
* 15305 15234
= 15306 1
+ 2820 15003
+ 64 15308
+ 14884 15309
+ 14845 15005
+ 2854 15311
+ 15234 15312
= 15313 1
+ 14827 1305
+ 7188 15315
+ 2820 15316
+ 64 15317
+ 5 15318
+ 14848 5779
+ 7091 15320
+ 14845 15321
+ 2854 15322
+ 17 15323
= 15324 1
+ 5 15317
+ 64 15326
+ 17 15322
+ 2854 15328
= 15329 14860
= 15328 1
+ 5 15316
+ 2820 15332
+ 17 15321
+ 14845 15334
= 15335 14867
= 15334 1
+ 5 15315
+ 7188 15338
+ 17 15320
+ 7091 15340
= 15341 14874
+ 17 14881
+ 14848 25
= 15343 15344
spec 4389 14827 4390
spec 15345 1305 15346
refl 15339
law 15348
subst 15342 15338 15229 15347 15349
+ 17 14874
+ 7091 25
= 15351 15352
spec 4389 7188 4390
spec 15353 15315 15354
subst 15337 15339 15230 15350 15355
refl 15333
law 15357
subst 15336 15332 15230 15356 15358
+ 17 14867
+ 14845 25
= 15360 15361
spec 4389 2820 4390
spec 15362 15316 15363
subst 15331 15333 15231 15359 15364
refl 15327
law 15366
subst 15330 15326 15231 15365 15367
+ 17 14860
+ 2854 25
= 15369 15370
spec 4389 64 4390
spec 15371 15317 15372
subst 15325 15327 15232 15368 15373
+ 1305 15309
+ 5 15375
+ 5779 15312
+ 17 15377
= 15378 25
= 15377 1
+ 1305 15308
+ 64 15381
+ 5779 15311
+ 2854 15383
= 15384 14860
= 15383 1
+ 1305 15003
+ 2820 15387
+ 5779 15005
+ 14845 15389
= 15390 14867
= 15389 1
+ 1305 14827
+ 7188 15393
+ 5779 14848
+ 7091 15395
= 15396 14874
spec 14898 14827 14899
refl 15394
law 15399
subst 15397 15393 15315 15398 15400
+ 5779 14874
+ 7091 14896
= 15402 15403
+ 6864 8
+ 6864 1
+ 5 15406
= 15405 15407
all 15408
spec 34 1305 2407
spec 15409 7188 15410
spec 15404 14827 15411
subst 15392 15394 15316 15401 15412
refl 15388
law 15414
subst 15391 15387 15316 15413 15415
+ 5779 14867
+ 14845 14896
= 15417 15418
spec 15409 2820 15410
spec 15419 15003 15420
subst 15386 15388 15317 15416 15421
refl 15382
law 15423
subst 15385 15381 15317 15422 15424
+ 5779 14860
+ 2854 14896
= 15426 15427
spec 15409 64 15410
spec 15428 15308 15429
subst 15380 15382 15318 15425 15430
refl 15376
law 15432
subst 15379 15375 15318 15431 15433
+ 15234 1
+ 17 14896
= 15435 15436
spec 4409 1305 4410
spec 15437 15309 15438
subst 15314 15376 15319 15434 15439
subst 15314 15319 15232 15374 15440
* 51 14884
* 15301 14884
+ 15442 15443
* 51 15234
* 15304 15234
+ 15445 15446
= 15447 1
+ 14884 15443
+ 15234 15446
= 15450 15435
= 15446 1
+ 2820 14827
+ 15188 15453
+ 14845 14848
+ 15190 15455
= 15456 1
+ 7188 15453
+ 64 15458
+ 7091 15455
+ 2854 15460
= 15461 14860
+ 7091 14867
+ 14845 14874
= 15463 15464
+ 14935 1
+ 5 15466
= 14938 15467
all 15468
spec 34 7188 2407
spec 15469 2820 15470
spec 15465 14827 15471
refl 15459
law 15473
subst 15462 15458 15308 15472 15474
spec 15193 15453 15194
subst 15457 15459 15309 15475 15476
* 2823 14884
+ 15198 15478
* 5 15234
* 2825 15234
+ 15480 15481
= 15482 1
+ 15188 15478
+ 15190 15481
= 15485 15191
= 15481 1
* 2823 1305
+ 2824 15488
* 2825 5779
+ 2826 15490
= 15491 1
+ 2820 15488
+ 14845 15490
= 15494 14867
= 15490 1
* 127 1305
* 1 15497
* 142 5779
* 5 15499
= 15500 59
= 15499 1
* 434 127
* 1159 142
= 15504 2831
refl 15503
law 15506
subst 15505 434 1305 7197 15507
= 1 15504
* 142 339
= 7175 15510
spec 7121 17 7122
spec 15511 127 15512
subst 15509 15503 15497 15513 15507
subst 15502 15503 15057 15508 15514
subst 15502 15057 14826 15062 15515
refl 15498
law 15517
subst 15501 15497 14826 15516 15518
spec 2840 1305 2842
subst 15496 15498 14827 15519 15520
refl 15493
law 15522
subst 15495 15488 14827 15521 15523
+ 1 15490
= 15491 15525
refl 15489
law 15527
subst 15526 2824 2820 2844 15528
subst 15492 15493 15453 15524 15529
* 2825 25
+ 2826 2838
= 15531 15532
* 1295 8
* 1295 5
* 1295 1
+ 15535 15536
= 15534 15537
all 15538
spec 74 2823 2407
spec 15539 5 15540
spec 15533 1305 15541
subst 15487 15489 15453 15530 15542
refl 15484
law 15544
subst 15486 15478 15453 15543 15545
+ 1 15481
= 15482 15547
refl 15479
law 15549
subst 15548 15198 15188 15203 15550
subst 15483 15484 15454 15546 15551
* 15304 1
+ 59 2838
= 15553 15554
spec 79 2823 14321
spec 15555 14884 15556
subst 15452 15479 15454 15552 15557
subst 15452 15454 15309 15477 15558
refl 15449
law 15560
subst 15451 15443 15309 15559 15561
+ 1 15446
= 15447 15563
= 15445 1
* 51 1305
+ 248 15566
* 51 5779
+ 5936 15568
= 15569 1
+ 5 15566
+ 17 15568
= 15572 25
spec 56 1305 2407
refl 15571
law 15575
subst 15573 15566 1305 15574 15576
+ 1 15568
= 15569 15578
spec 56 5 2407
refl 15567
law 15581
subst 15579 248 5 15580 15582
subst 15570 15571 14884 15577 15583
* 51 25
+ 5936 55
= 15585 15586
* 51 8
+ 248 55
= 15588 15589
all 15590
spec 74 51 2407
spec 15591 5 15592
spec 15587 1305 15593
subst 15565 15567 14884 15584 15594
refl 15444
law 15596
subst 15564 15442 14884 15595 15597
subst 15448 15449 15310 15562 15598
* 15305 1
+ 55 15553
= 15600 15601
spec 4572 15301 4573
spec 15602 14884 15603
subst 15307 15444 15310 15599 15604
subst 15307 15310 15232 15441 15605
* 15302 531
* 15305 1160
= 15608 15600
refl 15607
law 15610
subst 15609 531 14884 15210 15611
* 1 1160
= 14822 15613
= 752 1
+ 15301 51
+ 15304 51
= 15617 1
+ 51 2823
+ 1 15619
+ 5 317
+ 51 8
= 15621 15622
spec 34 1 2407
spec 33 51 15624
spec 15623 2823 15625
+ 2823 51
+ 1 15627
+ 2825 51
+ 5 15629
= 15630 8
+ 2825 1
+ 1 2825
= 15632 15633
spec 15 2823 2407
spec 15634 51 15635
refl 15628
law 15637
subst 15631 15627 15619 15636 15638
+ 15304 1
+ 5 15632
= 15640 15641
spec 22 2823 14199
spec 15642 51 15643
subst 15618 15628 15620 15639 15644
subst 15618 15620 15302 15626 15645
s 15301
= 1 15617
+ 15301 0
s 15649
+ 15304 0
s 15651
= 15652 208
add0 15301
law 15654
refl 15650
law 15656
subst 15653 15649 15301 15655 15657
addS 15301 0
law 15659
subst 15618 15650 15647 15658 15660
refl 15616
law 15662
subst 15648 15616 15647 15661 15663
= 752 208
= 654 1
* 4381 1
* 4581 5
= 15668 1
+ 55 339
+ 248 1063
= 15671 1
+ 1 339
+ 5 1063
= 15674 8
refl 15673
law 15676
subst 15675 339 2823 2847 15677
+ 1 1063
= 15671 15679
refl 15670
law 15681
subst 15680 55 1 4561 15682
subst 15672 15673 15301 15678 15683
* 4581 1
+ 55 1065
= 15685 15686
spec 4572 127 4573
spec 15687 1 15688
subst 15669 15670 15301 15684 15689
= 654 64
refl 389
law 15692
subst 15691 384 4381 15181 15693
subst 15666 15667 15301 15690 15694
refl 530
law 15696
subst 15665 389 15301 15695 15697
subst 15615 15647 15616 15664 15698
subst 15615 15616 15302 15646 15699
refl 532
law 15701
subst 15614 530 15302 15700 15702
subst 15300 15607 15303 15612 15703
subst 15300 15303 15232 15606 15704
refl 533
law 15706
subst 15299 532 15232 15705 15707
subst 14824 15233 14833 15298 15708
subst 14824 14833 537 15228 15709
gen 15710
gen 15711
gen 15712
gen 15713
mp 542 14821 15714
intro 15715
imp 509 13646
all 15717
imp 15718 89
all 15719
imp 15720 89
imp 219 15721
all 15722
spec 15722 1 2407
spec 107 1 2407
mp 107 15724 15725
intro 15726
imp 388 13646
all 15728
imp 15729 89
all 15730
imp 15731 89
imp 465 15732
imp 15722 15733
all 15734
= 7 0
imp 15736 89
all 15737
imp 15738 89
imp 15739 520
all 15740
imp 15741 89
all 15742
imp 15743 89
imp 112 15744
ind 15722
s 8364
* 15747 1
* 268 0
s 15749
= 15748 15750
imp 15751 89
all 15752
imp 15753 89
imp 15739 15754
all 15755
spec 15742 0 2407
spec 196 1 2407
imp 112 201
imp 266 15759
spec 7458 0 7459
spec 15760 1 15761
mp 15739 15762 2407
mp 112 15763 6589
mp 195 15758 15764
intro 15765
dne 15766
intro 15767
gen 15768
mp 15756 15757 15769
intro 15770
intro 15771
mp 15745 15746 15772
spec 12875 5 12876
mp 117 15774 12878
mp 465 15775 2407
mp 219 2407 15776
* 12375 17
s 15778
= 13656 15779
imp 15780 89
all 15781
imp 15782 89
imp 7443 15783
all 15784
imp 15785 89
all 15786
imp 15787 89
* 470 5
= 15789 13838
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
* 600 5
= 15796 13849
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 1127 15803
imp 13785 15804
imp 12373 15805
imp 3754 15806
imp 8355 2200
imp 330 15808
all 15809
* 771 5
s 13874
= 15811 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 465 15819
imp 7430 15820
imp 15810 15821
imp 7534 15822
all 15823
imp 449 2302
imp 330 15825
all 15826
* 804 5
* 11682 1
s 15829
= 15828 15830
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 465 15837
imp 461 15838
imp 15827 15839
imp 7571 15840
all 15841
all 15842
spec 486 127 2407
spec 15843 17 15844
spec 15824 17 15845
spec 15807 5 15846
mp 445 15847 2407
mp 457 15848 2407
spec 107 17 2407
mp 7332 15849 15850
mp 826 15851 2407
* 13979 17
s 15853
= 14007 15854
imp 15855 89
all 15856
imp 15857 89
imp 10515 15858
all 15859
imp 15860 89
all 15861
imp 15862 89
= 7 859
imp 15864 89
all 15865
imp 15866 89
* 12628 1
* 12659 17
s 15869
= 15868 15870
imp 15871 89
all 15872
imp 15873 89
imp 15867 15874
all 15875
imp 15876 89
all 15877
imp 15878 89
* 142 15854
+ 15880 17
* 13979 15881
s 15882
= 14007 15883
imp 15884 89
all 15885
imp 15886 89
imp 10515 15887
all 15888
* 17 13838
+ 15890 1
spec 15877 15891 2407
* 804 1
= 15893 5
imp 15894 89
all 15895
imp 15896 89
s 14080
* 13705 15898
* 127 15898
+ 15900 5
* 12375 15901
s 15902
= 1 15883
* 13979 1
s 15905
* 142 15906
+ 15907 1
* 13979 15908
s 15909
* 13981 15906
= 15910 15911
* 12659 1
s 15913
* 5 15914
+ 15915 1
* 12659 15916
s 15917
* 12659 5
s 15919
* 15920 15914
= 15918 15921
all 15922
spec 497 12375 2407
spec 15923 127 15924
spec 15912 5 15925
refl 15903
law 15927
subst 15904 15903 15899 15926 15928
imp 2103 89
* 13981 15854
= 14007 15931
imp 15932 89
all 15933
imp 15934 89
* 12659 450
s 15936
= 15893 15937
imp 15938 89
all 15939
imp 15940 89
* 15937 5
= 15893 15942
imp 15943 89
all 15944
imp 15945 89
imp 15941 15946
= 13931 17
imp 15948 89
all 15949
imp 15950 89
= 13931 69
imp 15952 89
all 15953
imp 15954 89
imp 15951 15955
all 15956
* 208 598
s 15958
spec 350 15959 2407
spec 15957 13705 15960
spec 15947 15898 15961
= 15868 15937
imp 15963 89
all 15964
imp 15965 89
imp 7902 15966
spec 15967 1 2407
spec 224 142 13600
spec 352 142 7444
mp 10515 15970 2407
mp 11819 15969 15971
mp 15930 15972 2407
mp 1168 15968 15973
mp 14011 15962 15974
mp 15935 2407 15975
intro 15976
* 12659 127
s 15978
* 15937 15979
= 15868 15980
imp 15981 89
all 15982
imp 15983 89
subst 1382 1 142 2407 5342
* 859 776
s 15986
* 15987 1
= 15988 5
imp 15989 89
all 15990
imp 15991 89
* 15898 13705
= 1 15931
* 13981 1
* 1 13981
= 15995 15996
spec 66 13705 2407
spec 15997 15898 15998
refl 15899
law 16000
subst 15994 15899 15993 15999 16001
* 11652 1
= 16003 15854
imp 16004 89
all 16005
imp 16006 89
= 15988 15979
imp 16008 89
all 16009
imp 16010 89
* 15979 5
= 15988 16012
imp 16013 89
all 16014
imp 16015 89
imp 16011 16016
* 1534 809
s 16018
* 16019 1
= 16020 17
imp 16021 89
all 16022
imp 16023 89
= 16020 69
imp 16025 89
all 16026
imp 16027 89
imp 16024 16028
all 16029
spec 350 11623 2407
spec 16030 15898 16031
spec 16017 13705 16032
* 11623 17
= 16034 15898
spec 16005 17 2407
mp 16035 16036 2407
intro 16037
mp 16007 16033 16038
subst 15992 15993 15899 16002 16039
subst 15984 142 1 15985 16040
mp 15935 2407 16041
intro 16042
mp 15930 15977 16043
intro 16044
dne 16045
subst 15897 15899 15903 15929 16046
intro 16047
gen 16048
mp 15889 15892 16049
intro 16050
mp 15879 2407 16051
intro 16052
gen 16053
mp 15792 2407 16054
intro 16055
dne 16056
mp 15863 2407 16057
intro 16058
gen 16059
mp 15795 15852 16060
intro 16061
dne 16062
mp 15788 2407 16063
intro 16064
gen 16065
mp 15720 15777 16066
intro 16067
dne 16068
intro 16069
intro 16070
gen 16071
mp 15735 15773 16072
mp 15723 15727 16073
intro 16074
intro 16075
gen 16076
gen 16077
mp 529 15716 16078
intro 16079
s 163
* 17 16081
+ 16082 5
* 127 16083
s 16084
= 16085 1
* 17 17
* 5 16087
* 1 16088
+ 2845 2854
+ 16089 16090
+ 51 16091
s 434
* 16093 16081
= 1 16094
= 16094 1
+ 51 2854
+ 51 2845
* 16097 16098
+ 51 1305
+ 51 2819
* 16100 16101
= 16102 1
+ 16089 2854
+ 16098 16104
* 5 14826
+ 16106 1305
+ 16101 16107
= 16108 1
+ 2845 16104
+ 51 16110
+ 2819 16107
+ 51 16112
= 16113 317
+ 16106 1
+ 2819 16115
+ 16106 4526
= 16116 16117
+ 1300 8
+ 1300 1
+ 5 16120
= 16119 16121
all 16122
spec 34 2845 2407
spec 16123 16089 16124
spec 16118 2854 16125
refl 16111
law 16127
subst 16114 16110 16091 16126 16128
+ 16101 1
+ 51 4526
= 16130 16131
+ 4441 1
= 16133 15622
all 16134
spec 23 51 2407
spec 16135 2845 16136
spec 16132 16104 16137
subst 16109 16111 16092 16129 16138
* 51 16098
* 2854 16098
+ 16140 16141
* 51 16101
* 1305 16101
+ 16143 16144
= 16145 1
+ 16098 16141
+ 16101 16144
= 16148 16130
= 16144 1
+ 2854 16089
+ 1305 1
+ 1 1305
= 16152 16153
spec 15 2854 2407
spec 16154 16089 16155
* 2854 2845
+ 15119 16157
* 1305 51
* 1305 2819
+ 16159 16160
= 16161 1
+ 2854 16157
+ 1305 16160
= 16164 16152
= 16160 1
* 1 16087
* 5 16167
* 5 14825
* 17 16169
= 16170 1
* 64 16087
spec 2857 16087 2858
* 59 16087
* 69 14825
* 1 14825
= 16175 16176
refl 16174
law 16178
subst 16177 59 64 2863 16179
= 1 16175
spec 7106 1 7107
spec 84 16087 16182
subst 16181 16174 16168 16183 16179
subst 16171 16174 16172 16180 16184
subst 16171 16172 16089 16173 16185
* 17 2845
* 5 16187
* 127 2819
* 17 16189
= 16190 70
= 16189 1
* 2845 17
spec 7228 17 7229
* 70 17
* 163 127
= 16196 2823
refl 16195
law 16198
subst 16197 70 2845 4539 16199
= 1 16196
spec 7105 17 7239
subst 16201 16195 16187 16202 16199
subst 16192 16195 16193 16200 16203
subst 16192 16193 16167 16194 16204
refl 16188
law 16206
subst 16191 16187 16167 16205 16207
spec 9267 2845 9268
subst 16166 16188 16168 16208 16209
subst 16166 16168 16089 16186 16210
refl 16163
law 16212
subst 16165 16157 16089 16211 16213
+ 1 16160
= 16161 16215
spec 53 2854 2407
refl 16158
law 16218
subst 16216 15119 2854 16217 16219
subst 16162 16163 16151 16214 16220
* 1305 317
+ 16159 7221
= 16222 16223
* 5779 8
+ 7093 7249
= 16225 16226
all 16227
spec 74 2854 2407
spec 16228 51 16229
spec 16224 2845 16230
subst 16150 16158 16151 16221 16231
subst 16150 16151 16104 16156 16232
refl 16147
law 16234
subst 16149 16141 16104 16233 16235
+ 1 16144
= 16145 16237
= 16143 1
* 51 51
* 51 2845
+ 16240 16241
* 51 2819
+ 16240 16243
= 16244 1
+ 51 16241
+ 51 16243
= 16247 317
spec 56 2845 2407
refl 16246
law 16250
subst 16248 16241 2845 16249 16251
+ 1 16243
= 16244 16253
spec 56 51 2407
refl 16242
law 16256
subst 16254 16240 51 16255 16257
subst 16245 16246 16098 16252 16258
* 51 317
+ 16240 55
= 16260 16261
spec 15591 51 15592
spec 16262 2845 16263
subst 16239 16242 16098 16259 16264
refl 16142
law 16266
subst 16238 16140 16098 16265 16267
subst 16146 16147 16105 16236 16268
* 16100 1
+ 55 7221
= 16270 16271
spec 4572 2854 4573
spec 16272 16098 16273
subst 16103 16142 16105 16269 16274
subst 16103 16105 16092 16139 16275
* 16097 488
* 16100 16081
= 16278 16270
= 16081 1
+ 2845 51
+ 1 2819
= 4526 16282
spec 15 2845 2407
spec 16283 51 16284
s 2845
+ 2819 51
= 1 16287
= 16287 1
+ 2845 0
s 16290
+ 2819 0
s 16292
= 16293 208
add0 2845
law 16295
refl 16291
law 16297
subst 16294 16290 2845 16296 16298
addS 2845 0
law 16300
subst 16289 16291 16286 16299 16301
refl 16281
law 16303
subst 16288 16281 16286 16302 16304
= 16081 208
refl 488
law 16307
subst 16306 70 2845 4539 16308
subst 16280 16286 16281 16305 16309
subst 16280 16281 16098 16285 16310
refl 16277
law 16312
subst 16279 488 16098 16311 16313
* 1 16081
= 16094 16315
= 16093 1
+ 2854 51
spec 16154 51 16155
s 2854
+ 1305 51
= 1 16321
= 16321 1
+ 2854 0
s 16324
+ 1305 0
s 16326
= 16327 208
add0 2854
law 16329
refl 16325
law 16331
subst 16328 16324 2854 16330 16332
addS 2854 0
law 16334
subst 16323 16325 16320 16333 16335
refl 16318
law 16337
subst 16322 16318 16320 16336 16338
= 16093 208
refl 493
law 16341
subst 16340 69 2854 5811 16342
subst 16317 16320 16318 16339 16343
subst 16317 16318 16097 16319 16344
refl 494
law 16346
subst 16316 493 16097 16345 16347
subst 16096 16277 16099 16314 16348
subst 16096 16099 16092 16276 16349
subst 16095 494 16092 16350 16347
+ 16091 51
+ 2819 1305
+ 16106 16353
+ 16354 51
= 16355 1
+ 51 16090
+ 16089 16357
+ 16106 317
+ 51 16115
= 16359 16360
* 17 14847
+ 16362 8
+ 16362 1
+ 5 16364
= 16363 16365
all 16366
spec 34 16089 2407
spec 16367 51 16368
spec 16361 16090 16369
+ 16090 51
+ 16089 16371
+ 16353 51
+ 16106 16373
= 16374 16115
= 16373 1
+ 2845 16097
+ 2819 317
= 16378 16131
spec 16123 51 16124
spec 16379 2854 16380
+ 2845 16318
+ 2819 16321
= 16383 4526
refl 16382
law 16385
subst 16384 16318 16097 16319 16386
+ 16353 1
+ 2819 16152
= 16388 16389
+ 1300 5
+ 16391 1
= 16392 16119
all 16393
spec 23 2845 2407
spec 16394 2854 16395
spec 16390 51 16396
subst 16376 16382 16377 16387 16397
subst 16376 16377 16357 16381 16398
refl 16372
law 16400
subst 16375 16371 16357 16399 16401
+ 16354 1
+ 16106 16388
= 16403 16404
+ 16362 5
+ 16406 1
= 16407 16363
all 16408
spec 23 16089 2407
spec 16409 16090 16410
spec 16405 51 16411
subst 16356 16372 16358 16402 16412
subst 16356 16358 16092 16370 16413
s 16091
= 1 16355
+ 16091 0
s 16417
+ 16354 0
s 16419
= 16420 208
add0 16091
law 16422
refl 16418
law 16424
subst 16421 16417 16091 16423 16425
addS 16091 0
law 16427
subst 16356 16418 16415 16426 16428
refl 16352
law 16430
subst 16416 16352 16415 16429 16431
= 16085 208
= 16084 1
* 1 2854
+ 16435 5
+ 1 16436
* 17 16437
* 5 1305
+ 16439 17
+ 5 16440
* 127 16441
= 16442 1
* 17 16436
+ 70 16444
* 127 16440
+ 163 16446
= 16447 1
+ 2845 16444
+ 2819 16446
= 16450 4526
= 16446 1
* 17 16435
+ 16453 69
* 127 16439
+ 16455 434
= 16456 1
+ 16089 69
+ 16106 434
= 16459 16115
refl 16458
law 16461
subst 16460 69 2854 5811 16462
+ 1 434
= 16456 16464
= 16455 1
* 17 2854
* 1 16467
* 5 15497
= 16469 59
= 15497 1
* 2854 17
spec 9267 17 9268
* 69 17
= 15503 2823
refl 16474
law 16476
subst 16475 69 2854 5811 16477
= 1 15503
spec 9277 17 9278
subst 16479 16474 16467 16480 16477
subst 16471 16474 16472 16478 16481
subst 16471 16472 16088 16473 16482
refl 16468
law 16484
subst 16470 16467 16088 16483 16485
* 2845 2854
spec 7228 2854 7229
* 70 2854
* 163 1305
= 16490 7188
refl 16489
law 16492
subst 16491 70 2845 4539 16493
= 1 16490
spec 7105 2854 7239
subst 16495 16489 16453 16496 16493
subst 16466 16489 16487 16494 16497
subst 16466 16487 16468 16488 16498
subst 16466 16468 16089 16486 16499
refl 16454
law 16501
subst 16465 16453 16089 16500 16502
subst 16457 16458 16104 16463 16503
+ 16439 1
* 127 16505
+ 16455 339
= 16506 16507
spec 15035 16435 15036
spec 16508 5 16509
subst 16452 16454 16104 16504 16510
refl 16449
law 16512
subst 16451 16444 16104 16511 16513
+ 1 16446
= 16447 16515
refl 16445
law 16517
subst 16516 70 2845 4539 16518
subst 16448 16449 16110 16514 16519
spec 15035 1 15036
spec 14263 16436 16521
subst 16443 16445 16110 16520 16522
subst 16443 16110 16091 16126 16523
= 16084 339
= 16083 1
+ 16436 1
+ 16440 5
= 16528 1
+ 16435 13
+ 16439 8
+ 5 16505
= 16531 16532
* 17 5779
+ 16534 8
+ 16534 1
+ 5 16536
= 16535 16537
all 16538
spec 34 16435 2407
spec 16539 1 16540
spec 16533 5 16541
+ 16435 8
+ 16439 18
= 16544 16505
refl 16543
law 16546
subst 16545 8 13 9975 16547
+ 16440 1
+ 16439 25
= 16549 16550
+ 16534 5
+ 16552 1
= 16553 16535
all 16554
spec 23 16435 2407
spec 16555 5 16556
spec 16551 1 16557
subst 16529 16543 16530 16548 16558
subst 16529 16530 16437 16542 16559
= 16083 13
= 16082 1
* 5 16098
* 17 16101
= 16564 1
+ 5 16435
spec 4466 16435 4467
* 5 2845
+ 4647 16568
* 17 2819
+ 6632 16570
= 16571 1
+ 5 16568
+ 17 16570
= 16574 25
= 16570 1
* 64 17
spec 2857 17 2858
* 59 17
* 69 127
= 16580 2823
refl 16579
law 16582
subst 16581 59 64 2863 16583
= 1 16580
spec 84 17 16182
subst 16585 16579 16568 16586 16583
subst 16576 16579 16577 16584 16587
subst 16576 16577 16435 16578 16588
refl 16573
law 16590
subst 16575 16568 16435 16589 16591
+ 1 16570
= 16571 16593
refl 16569
law 16595
subst 16594 4647 5 14273 16596
subst 16572 16573 16566 16592 16597
spec 14280 2845 14281
subst 16565 16569 16566 16598 16599
subst 16565 16566 16436 16567 16600
= 16082 70
refl 489
law 16603
subst 16602 488 16098 16311 16604
subst 16562 16563 16436 16601 16605
refl 490
law 16607
subst 16561 489 16436 16606 16608
subst 16526 16527 16437 16560 16609
refl 491
law 16611
subst 16525 490 16437 16610 16612
subst 16434 16438 16091 16524 16613
refl 492
law 16615
subst 16433 491 16091 16614 16616
subst 16086 16415 16352 16432 16617
subst 16086 16352 16092 16414 16618
subst 16086 16092 494 16351 16619
gen 16620
gen 16621
gen 16622
mp 498 16080 16623
intro 16624
* 10999 5
* 11623 1
s 16627
= 16626 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
= 58 450
imp 16636 89
all 16637
spec 12372 208 2407
spec 321 1 2407
mp 321 16639 16640
= 128 142
imp 16642 89
all 16643
imp 16644 89
spec 7451 127 7460
+ 208 5
= 16647 17
spec 507 5 2407
+ 6 17
= 16650 1
+ 51 13
+ 183 5
= 1 16653
= 16653 1
+ 4443 5
= 16656 1
+ 51 18
= 16658 317
refl 15622
law 16660
subst 16659 8 13 9975 16661
+ 4443 1
= 16663 4384
spec 16135 5 16136
spec 16664 1 16665
subst 16657 15622 16652 16662 16666
= 16653 13
refl 7
law 16669
subst 16668 6 4441 4487 16670
subst 16655 16133 16652 16667 16671
subst 16654 7 16652 16672 16670
+ 317 5
spec 16135 1 16136
spec 16134 5 16675
= 16650 42
= 6 1
+ 1 51
spec 15 1 2407
spec 14 51 16680
= 1 4465
= 4465 1
+ 1 0
s 16684
= 4473 208
add0 1
law 16687
refl 16685
law 16689
subst 16686 16684 1 16688 16690
addS 1 0
law 16692
subst 16683 16685 208 16691 16693
refl 16679
law 16695
subst 16682 16679 208 16694 16696
subst 16678 16679 317 16681 16697
refl 16647
law 16699
subst 16677 208 317 16698 16700
subst 16651 16674 16652 16676 16701
subst 16651 16652 7 16673 16702
subst 16651 7 17 2407 16703
mp 16648 16649 16704
intro 16705
mp 509 16646 16706
mp 16645 16707 2407
mp 1127 16641 16708
* 12514 5
s 16003
= 16710 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
* 10999 1
* 10998 10998
* 10998 16720
s 16721
= 16719 16722
imp 16723 89
all 16724
= 317 10998
imp 16726 89
all 16727
imp 16728 89
spec 432 466 2407
= 317 654
imp 16731 89
all 16732
imp 16733 89
imp 330 16734
imp 8307 16735
spec 337 183 2407
spec 16736 450 16737
mp 8303 16738 13816
mp 7534 16739 2407
mp 16729 16730 16740
* 649 776
s 16742
* 16743 5
s 15988
= 16744 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
* 647 12513
* 5656 16753
+ 16754 5
* 12514 16755
= 16756 16711
imp 16757 89
all 16758
imp 16759 89
* 384 10998
* 4007 16761
+ 16762 1
spec 16750 16763 2407
* 10999 16763
* 11623 16762
s 16766
= 16765 16767
spec 16758 16762 2407
= 16756 1
* 10999 16762
+ 16771 16719
* 12514 16754
+ 16773 16710
= 16774 1
+ 16771 16722
* 12513 12513
* 12513 16777
s 16778
+ 16773 16779
= 16780 1
* 599 16762
s 16782
+ 16771 16783
* 11561 16754
s 16785
+ 16773 16786
= 16787 1
+ 10999 599
* 16789 16762
s 16790
+ 12514 11561
* 16792 16754
s 16793
* 1 16754
s 16795
= 16794 16796
= 1 11652
= 11652 1
+ 384 183
* 16800 598
s 16801
+ 647 384
* 16803 605
s 16804
= 16805 1
+ 10998 599
s 16807
= 1 16792
+ 12514 1
+ 12513 1
s 16811
= 16810 16812
spec 11 10998 2407
spec 16813 599 16814
refl 16789
law 16816
subst 16809 16789 16808 16815 16817
= 16805 208
* 16803 1
+ 657 389
= 16820 16821
+ 649 5
* 16823 1
+ 5469 59
= 16824 16825
all 16826
spec 80 384 2407
spec 16827 183 16828
spec 16822 598 16829
refl 16802
law 16831
subst 16819 16801 16807 16830 16832
subst 16806 16808 16789 16818 16833
s 9142
= 11652 16835
+ 384 17
s 16837
= 1 16803
addS 384 17
law 16840
refl 16800
law 16842
subst 16839 16800 16838 16841 16843
= 649 208
+ 647 127
= 1 16846
refl 16837
law 16848
subst 16847 16837 142 2407 16849
refl 647
law 16851
subst 16845 142 16837 16850 16852
subst 14408 16838 16800 16844 16853
refl 11623
law 16855
subst 16836 647 16800 16854 16856
subst 16799 16802 16789 16834 16857
subst 16798 11623 16789 16858 16856
refl 16791
law 16860
subst 16797 16789 11623 16859 16861
+ 16771 16782
s 16863
+ 16773 16785
s 16865
= 16866 208
= 1 16793
* 16792 1
* 12514 1
* 11561 1
+ 16870 16871
= 16869 16872
+ 16743 5
* 16874 1
* 16743 1
+ 16876 59
= 16875 16877
all 16878
spec 80 10999 2407
spec 16879 599 16880
spec 16873 16762 16881
refl 16790
law 16883
subst 16868 16790 16863 16882 16884
refl 16864
law 16886
subst 16867 16863 16790 16885 16887
addS 16771 16782
law 16889
subst 16788 16864 16791 16888 16890
subst 16788 16791 16767 16862 16891
+ 16773 208
= 16780 16893
= 1 16785
= 16785 1
* 183 4007
* 598 16761
* 16897 16898
* 605 16753
* 1 16900
= 16901 16778
* 384 5656
= 1 16903
= 16903 1
* 384 282
* 647 10754
= 16907 657
refl 16906
law 16909
subst 16908 282 598 2407 16910
+ 16439 2819
+ 2854 16912
+ 5 16913
= 1 16907
= 16907 1
+ 5 2854
* 4381 16917
* 4581 14828
= 16919 1
+ 16917 16912
+ 14828 1
+ 17 16152
= 16922 16923
spec 4409 2854 4410
spec 16924 16912 16925
* 51 16917
* 127 16917
+ 16927 16928
* 51 14828
* 142 14828
+ 16930 16931
= 16932 1
+ 16917 16928
+ 14828 16931
= 16935 16922
= 16931 1
+ 2819 16439
+ 1 1300
= 16120 16939
spec 15 2819 2407
spec 16940 16439 16941
* 127 2854
+ 163 16943
* 142 1305
+ 161 16945
= 16946 1
+ 2819 16943
+ 1300 16945
= 16949 16120
= 16945 1
* 5 434
* 17 1159
= 16953 70
refl 16952
law 16955
subst 16954 434 1305 7197 16956
* 2819 17
spec 7102 17 7108
* 163 17
* 161 127
= 16961 2823
refl 16960
law 16963
subst 16962 163 2819 2834 16964
= 1 16961
spec 7117 17 7123
subst 16966 16960 16943 16967 16964
subst 16951 16960 16958 16965 16968
subst 16951 16958 16952 16959 16969
subst 16951 16952 16439 16957 16970
refl 16948
law 16972
subst 16950 16943 16439 16971 16973
+ 1 16945
= 16946 16975
refl 16944
law 16977
subst 16976 163 2819 2834 16978
subst 16947 16948 16938 16974 16979
* 142 25
+ 161 1065
= 16981 16982
* 450 8
+ 1030 1032
= 16984 16985
all 16986
spec 74 127 2407
spec 16987 5 16988
spec 16983 2854 16989
subst 16937 16944 16938 16980 16990
subst 16937 16938 16912 16942 16991
refl 16934
law 16993
subst 16936 16928 16912 16992 16994
+ 1 16931
= 16932 16996
= 16930 1
* 51 2854
+ 248 16999
+ 5936 15566
= 17001 1
+ 5 16999
+ 17 15566
= 17004 25
spec 56 2854 2407
refl 17003
law 17007
subst 17005 16999 2854 17006 17008
+ 1 15566
= 17001 17010
refl 17000
law 17012
subst 17011 248 5 15580 17013
subst 17002 17003 16917 17009 17014
spec 15587 2854 15593
subst 16998 17000 16917 17015 17016
refl 16929
law 17018
subst 16997 16927 16917 17017 17019
subst 16933 16934 16921 16995 17020
spec 15687 16917 15688
subst 16920 16929 16921 17021 17022
subst 16920 16921 16914 16926 17023
* 4381 282
* 4581 10754
= 17026 15685
= 10754 1
* 4443 5
* 4381 17
= 17030 1
+ 248 69
+ 5936 434
= 17033 1
+ 5 69
+ 17 434
= 17036 25
refl 17035
law 17038
subst 17037 69 2854 5811 17039
= 17033 16464
refl 17032
law 17042
subst 17041 248 5 15580 17043
subst 17034 17035 16917 17040 17044
= 15667 15670
spec 4572 17 4573
spec 17046 5 17047
subst 17031 17032 16917 17045 17048
= 10754 2845
= 384 1
spec 9544 51 9545
= 1 4393
= 4393 1
= 15170 208
refl 4474
law 17056
subst 17055 4196 17 4198 17057
addS 17 0
law 17059
subst 17054 4474 183 17058 17060
refl 4469
law 17062
subst 17053 4469 183 17061 17063
subst 17051 4469 4443 17052 17064
refl 282
law 17066
subst 17050 183 4443 17065 17067
subst 17028 17029 16917 17049 17068
refl 17025
law 17070
subst 17027 282 16917 17069 17071
* 1 10754
= 16907 17073
subst 17074 384 4381 15181 16910
subst 16916 17025 16918 17072 17075
subst 16916 16918 16914 17024 17076
subst 16915 16906 16914 17077 16910
+ 5 2819
* 4443 17079
+ 17 1300
* 4381 17081
= 17082 1
+ 2854 16439
+ 17079 17084
+ 1305 16534
+ 17081 17086
= 17087 1
+ 2819 17084
+ 5 17089
+ 1300 17086
+ 17 17091
= 17092 25
= 17091 1
+ 2854 16938
+ 1300 16534
+ 1305 17096
= 17097 16152
refl 17095
law 17099
subst 17098 16938 16912 16942 17100
+ 1300 16152
+ 1305 16120
= 17102 17103
+ 6781 8
+ 6781 1
+ 5 17106
= 17105 17107
all 17108
spec 34 2819 2407
spec 17109 2854 17110
spec 17104 16439 17111
subst 17094 17095 16913 17101 17112
refl 17090
law 17114
subst 17093 17089 16913 17113 17115
+ 17081 1
+ 17 16120
= 17117 17118
spec 4409 2819 4410
spec 17119 17084 17120
subst 17088 17090 16914 17116 17121
* 51 17079
* 17 17079
+ 17123 17124
* 51 17081
* 127 17081
+ 17126 17127
= 17128 1
+ 17079 17124
+ 17081 17127
= 17131 17117
= 17127 1
+ 69 16570
* 127 1300
+ 434 17135
= 17136 1
+ 2854 16570
+ 1305 17135
= 17139 16152
= 17135 1
* 2854 127
spec 9267 127 9268
* 434 142
= 17144 2831
refl 16580
law 17146
subst 17145 69 2854 5811 17147
= 1 17144
spec 9277 127 9278
subst 17149 16580 16570 17150 17147
subst 17141 16580 17142 17148 17151
subst 17141 17142 16439 17143 17152
refl 17138
law 17154
subst 17140 16570 16439 17153 17155
+ 1 17135
= 17136 17157
refl 17134
law 17159
subst 17158 69 2854 5811 17160
subst 17137 17138 17084 17156 17161
* 127 25
+ 434 339
= 17163 17164
spec 15035 5 15036
spec 17165 2819 17166
subst 17133 17134 17084 17162 17167
refl 17130
law 17169
subst 17132 17124 17084 17168 17170
+ 1 17127
= 17128 17172
= 17126 1
+ 248 16243
* 51 1300
+ 5936 17176
= 17177 1
+ 5 16243
+ 17 17176
= 17180 25
spec 56 2819 2407
refl 17179
law 17183
subst 17181 16243 2819 17182 17184
+ 1 17176
= 17177 17186
refl 17175
law 17188
subst 17187 248 5 15580 17189
subst 17178 17179 17079 17185 17190
spec 15587 2819 15593
subst 17174 17175 17079 17191 17192
refl 17125
law 17194
subst 17173 17123 17079 17193 17195
subst 17129 17130 17085 17171 17196
spec 17046 17079 17047
subst 17083 17125 17085 17197 17198
subst 17083 17085 16914 17122 17199
* 4443 4007
* 4381 5656
= 17202 15667
= 5656 1
* 4381 5
* 4581 17
= 17206 1
+ 248 163
+ 5936 161
= 17209 1
+ 5 163
+ 17 161
= 17212 25
refl 17211
law 17214
subst 17213 163 2819 2834 17215
+ 1 161
= 17209 17217
refl 17208
law 17219
subst 17218 248 5 15580 17220
subst 17210 17211 17079 17216 17221
spec 15687 5 15688
subst 17207 17208 17079 17222 17223
= 5656 2845
refl 4007
law 17226
subst 17225 384 4381 15181 17227
subst 17204 17205 17079 17224 17228
refl 17201
law 17230
subst 17203 4007 17079 17229 17231
* 1 5656
= 16903 17233
refl 16897
law 17235
subst 17234 183 4443 17065 17236
subst 16905 17201 17080 17232 17237
subst 16905 17080 16914 17200 17238
subst 16905 16914 16906 17078 17239
subst 16905 16906 10998 16911 17240
subst 16904 16897 10998 17241 17236
* 12513 1
= 17243 16778
= 1 16900
= 16900 1
* 598 384
* 17247 10998
* 605 647
* 17249 12513
* 1 12513
= 17250 17251
spec 9143 384 9144
refl 17248
law 17254
subst 17252 17247 10998 17253 17255
= 1 17250
* 17249 1
* 605 657
= 17258 17259
spec 9171 384 9172
spec 17260 10998 17261
subst 17257 17248 16898 17262 17255
subst 17246 17248 16720 17256 17263
refl 16898
law 17265
subst 17245 16898 16720 17264 17266
refl 16721
law 17268
subst 17244 16720 16898 17267 17269
subst 16902 10998 16897 17242 17270
* 5656 1
* 11561 17272
* 16903 2352
= 17273 17274
* 11607 59
* 654 2393
= 17276 17277
all 17278
* 5483 59
* 1449 70
= 17280 17281
all 17282
all 17283
spec 440 183 2407
spec 17284 598 17285
spec 17279 4007 17286
spec 17275 16761 17287
subst 16896 16899 16721 17271 17288
refl 16782
law 17290
subst 16895 16782 16721 17289 17291
refl 16776
law 17293
subst 16894 16721 16782 17292 17294
subst 16781 16784 16767 16892 17295
+ 16773 1
= 16774 17297
refl 16772
law 17299
subst 17298 16719 16722 2407 17300
subst 16775 16776 16767 17296 17301
+ 16754 1
* 12514 17303
+ 16773 16870
= 17304 17305
* 16743 8
+ 16744 16876
= 17307 17308
all 17309
spec 74 10999 2407
spec 17310 16762 17311
spec 17306 1 17312
subst 16770 16772 16767 17302 17313
mp 16768 16769 17314
intro 17315
mp 16760 16764 17316
intro 17317
mp 16752 2407 17318
intro 17319
gen 17320
mp 16725 16741 17321
intro 17322
dne 17323
mp 16718 2407 17324
intro 17325
gen 17326
mp 16638 16709 17327
intro 17328
dne 17329
mp 16635 2407 17330
intro 17331
gen 17332
mp 464 2407 17333
intro 17334
dne 17335
intro 17336
intro 17337
intro 17338
intro 17339
gen 17340
gen 17341
gen 17342
gen 17343
mp 487 16625 17344
intro 17345
* 1159 69
= 17347 1
* 127 83
* 127 69
* 142 17350
= 17351 1
* 127 2856
* 161 163
= 1 17354
spec 7117 70 7123
refl 436
law 17357
subst 17355 436 17353 17356 17358
= 17351 1065
= 17350 1
* 17 163
= 1 17362
= 17362 1
= 17362 70
refl 2856
law 17366
subst 17365 70 2845 4539 17367
subst 17364 16568 16435 16589 17368
subst 17363 2856 16435 17369 17367
* 17 64
= 16943 1
* 1 69
= 16952 59
refl 17373
law 17375
subst 17374 69 2854 5811 17376
* 2845 5
spec 7228 5 7229
* 70 5
= 16960 2845
refl 17380
law 17382
subst 17381 70 2845 4539 17383
= 1 16960
spec 7105 5 7239
subst 17385 17380 17371 17386 17383
subst 17372 17380 17378 17384 17387
subst 17372 17378 17373 17379 17388
subst 17372 17373 16435 17377 17389
= 17350 339
refl 83
law 17392
subst 17391 59 64 2863 17393
subst 17361 17371 16435 17390 17394
subst 17361 16435 2856 17370 17395
refl 17349
law 17397
subst 17360 83 2856 17396 17398
subst 17352 17353 436 17359 17399
spec 15511 59 15512
subst 17348 17349 436 17400 17401
gen 17402
gen 17403
gen 17404
gen 17405
mp 441 17346 17406
intro 17407
* 17 16087
s 17409
= 1476 17410
imp 17411 89
all 17412
imp 17413 89
s 59
* 6 17415
= 17416 427
spec 17412 17415 2407
s 64
* 208 17419
* 1 1
* 1 17421
s 17422
= 17420 17423
* 6 5
s 17425
* 11242 17426
= 17427 1
+ 17421 17422
+ 17421 17429
+ 17421 17430
+ 1 17431
+ 1 17432
+ 1 17433
+ 51 17434
+ 51 17435
* 208 208
* 208 17437
s 17438
* 6 6
* 6 17440
s 17441
= 1 17442
= 17442 1
+ 17435 51
+ 425 426
+ 425 17446
+ 425 17447
+ 5 17448
+ 5 17449
+ 5 17450
+ 51 17451
+ 17452 51
= 17453 1
+ 17434 51
+ 51 17455
+ 17451 51
+ 51 17457
= 17458 317
= 17457 1
+ 51 17433
+ 1 17461
spec 15623 17433 15625
+ 17433 51
+ 1 17464
+ 17450 51
+ 5 17466
= 17467 8
= 17466 1
+ 51 17432
+ 1 17470
spec 15623 17432 15625
+ 17432 51
+ 1 17473
+ 17449 51
+ 5 17475
= 17476 8
= 17475 1
+ 51 17431
+ 1 17479
spec 15623 17431 15625
+ 17431 51
+ 1 17482
+ 17448 51
+ 5 17484
= 17485 8
= 17484 1
+ 51 17430
+ 17421 17488
+ 425 317
+ 425 1
+ 51 17491
= 17490 17492
+ 16087 8
+ 16087 1
+ 5 17495
= 17494 17496
all 17497
spec 34 17421 2407
spec 17498 51 17499
spec 17493 17430 17500
+ 17430 51
+ 17421 17502
+ 17447 51
+ 425 17504
= 17505 17491
= 17504 1
+ 51 17429
+ 17421 17508
spec 17493 17429 17500
+ 17429 51
+ 17421 17511
+ 17446 51
+ 425 17513
= 17514 17491
= 17513 1
+ 51 17422
+ 17421 17517
spec 17493 17422 17500
+ 17422 51
+ 17421 17520
+ 426 51
+ 425 17522
= 17523 17491
+ 426 1
+ 1 426
= 17525 17526
spec 15 17422 2407
spec 17527 51 17528
refl 17521
law 17530
subst 17524 17520 17517 17529 17531
+ 17446 1
+ 425 17525
= 17533 17534
+ 16087 5
+ 17536 1
= 17537 17494
all 17538
spec 23 17421 2407
spec 17539 17422 17540
spec 17535 51 17541
subst 17516 17521 17518 17532 17542
subst 17516 17518 17508 17519 17543
refl 17512
law 17545
subst 17515 17511 17508 17544 17546
+ 17447 1
+ 425 17533
= 17548 17549
spec 17539 17429 17540
spec 17550 51 17551
subst 17507 17512 17509 17547 17552
subst 17507 17509 17488 17510 17553
refl 17503
law 17555
subst 17506 17502 17488 17554 17556
+ 17448 1
+ 425 17548
= 17558 17559
spec 17539 17430 17540
spec 17560 51 17561
subst 17487 17503 17489 17557 17562
subst 17487 17489 17479 17501 17563
refl 17483
law 17565
subst 17486 17482 17479 17564 17566
+ 17449 1
+ 5 17558
= 17568 17569
spec 22 17431 14199
spec 17570 51 17571
subst 17478 17483 17480 17567 17572
subst 17478 17480 17470 17481 17573
refl 17474
law 17575
subst 17477 17473 17470 17574 17576
+ 17450 1
+ 5 17568
= 17578 17579
spec 22 17432 14199
spec 17580 51 17581
subst 17469 17474 17471 17577 17582
subst 17469 17471 17461 17472 17583
refl 17465
law 17585
subst 17468 17464 17461 17584 17586
+ 17451 1
+ 5 17578
= 17588 17589
spec 22 17433 14199
spec 17590 51 17591
subst 17460 17465 17462 17587 17592
subst 17460 17462 17435 17463 17593
refl 17456
law 17595
subst 17459 17455 17435 17594 17596
+ 17452 1
+ 51 17588
= 17598 17599
spec 16135 17434 16136
spec 17600 51 17601
subst 17454 17456 17436 17597 17602
s 17435
= 1 17453
+ 17435 0
s 17606
+ 17452 0
s 17608
= 17609 208
add0 17435
law 17611
refl 17607
law 17613
subst 17610 17606 17435 17612 17614
addS 17435 0
law 17616
subst 17454 17607 17604 17615 17617
refl 17445
law 17619
subst 17605 17445 17604 17618 17620
= 17442 208
= 17441 1
+ 1 17421
+ 1 17624
+ 51 17625
* 317 17626
+ 5 425
+ 5 17628
+ 51 17629
* 4441 17630
= 17631 1
+ 1 17430
+ 17626 17633
+ 5 17447
+ 17630 17635
= 17636 1
+ 17625 17633
+ 51 17638
+ 17629 17635
+ 51 17640
= 17641 317
= 17640 1
+ 17624 17633
+ 1 17644
+ 17628 17635
+ 5 17646
= 17647 8
= 17646 1
+ 17421 17633
+ 1 17650
+ 425 17635
+ 5 17652
= 17653 8
+ 425 8
+ 5 17491
= 17655 17656
spec 17498 1 17499
spec 17657 17430 17658
refl 17651
law 17660
subst 17654 17650 17432 17659 17661
+ 17628 1
= 17663 17656
spec 22 17421 14199
spec 17664 17633 17665
subst 17649 17651 17433 17662 17666
refl 17645
law 17668
subst 17648 17644 17433 17667 17669
+ 17629 1
+ 5 17663
= 17671 17672
spec 22 17624 14199
spec 17673 17633 17674
subst 17643 17645 17434 17670 17675
refl 17639
law 17677
subst 17642 17638 17434 17676 17678
+ 17630 1
+ 51 17671
= 17680 17681
spec 16135 17625 16136
spec 17682 17633 17683
subst 17637 17639 17435 17679 17684
* 51 17626
* 1 17626
+ 17686 17687
* 51 17630
* 5 17630
+ 17689 17690
= 17691 1
+ 17626 17687
+ 17630 17690
= 17694 17680
= 17690 1
* 1 17625
+ 52 17697
* 5 17629
+ 4647 17699
= 17700 1
+ 1 17697
+ 5 17699
= 17703 8
= 17699 1
* 1 17624
+ 17421 17706
* 5 17628
+ 425 17708
= 17709 17491
* 5 8
+ 425 59
= 17711 17712
spec 73 1 4657
spec 17713 17421 17714
refl 17707
law 17716
subst 17710 17706 17429 17715 17717
spec 17713 17624 17714
subst 17705 17707 17430 17718 17719
refl 17702
law 17721
subst 17704 17697 17430 17720 17722
+ 1 17699
= 17700 17724
refl 17698
law 17726
subst 17725 52 1 4665 17727
subst 17701 17702 17633 17723 17728
spec 4672 17625 4673
subst 17696 17698 17633 17729 17730
refl 17693
law 17732
subst 17695 17687 17633 17731 17733
+ 1 17690
= 17691 17735
= 17689 1
* 51 17625
+ 16240 17738
* 51 17629
+ 16240 17740
= 17741 1
+ 51 17738
+ 51 17740
= 17744 317
= 17740 1
* 51 17624
+ 55 17747
* 51 17628
+ 248 17749
= 17750 1
+ 1 17747
+ 5 17749
= 17753 8
= 17749 1
* 51 17421
+ 55 17756
* 51 425
+ 248 17758
= 17759 1
+ 1 17756
+ 5 17758
= 17762 8
spec 56 17421 2407
refl 17761
law 17765
subst 17763 17756 17421 17764 17766
+ 1 17758
= 17759 17768
refl 17757
law 17770
subst 17769 55 1 4561 17771
subst 17760 17761 17624 17767 17772
spec 15591 1 15592
spec 15590 17421 17774
subst 17755 17757 17624 17773 17775
refl 17752
law 17777
subst 17754 17747 17624 17776 17778
+ 1 17749
= 17750 17780
refl 17748
law 17782
subst 17781 55 1 4561 17783
subst 17751 17752 17625 17779 17784
spec 15590 17624 17774
subst 17746 17748 17625 17785 17786
refl 17743
law 17788
subst 17745 17738 17625 17787 17789
+ 1 17740
= 17741 17791
refl 17739
law 17793
subst 17792 16240 51 16255 17794
subst 17742 17743 17626 17790 17795
spec 16262 17625 16263
subst 17737 17739 17626 17796 17797
refl 17688
law 17799
subst 17736 17686 17626 17798 17800
subst 17692 17693 17634 17734 17801
spec 4572 1 4573
spec 4571 17626 17803
subst 17632 17688 17634 17802 17804
subst 17632 17634 17435 17685 17805
* 317 17437
* 4441 17440
= 17808 4569
= 17440 1
* 317 317
* 4441 4441
= 17812 1
+ 317 17624
spec 16134 17624 16675
* 1 317
+ 16260 17816
* 51 4441
* 5 4441
+ 17818 17819
= 17820 1
+ 317 17816
+ 4441 17819
= 17823 16133
= 17819 1
+ 52 17421
+ 4647 425
+ 1 425
= 17827 17828
refl 17826
law 17830
subst 17829 52 1 4665 17831
spec 4672 1 4673
subst 17825 17826 17624 17832 17833
refl 17822
law 17835
subst 17824 17816 17624 17834 17836
+ 1 17819
= 17820 17838
= 17818 1
+ 16240 248
= 17841 1
+ 51 55
+ 51 248
= 17844 317
refl 17843
law 17846
subst 17845 55 1 4561 17847
+ 1 248
= 17841 17849
refl 16261
law 17851
subst 17850 16240 51 16255 17852
subst 17842 17843 317 17848 17853
spec 16262 1 16263
subst 17840 16261 317 17854 17855
refl 17817
law 17857
subst 17839 16260 317 17856 17858
subst 17821 17822 17814 17837 17859
spec 4571 317 17803
subst 17813 17817 17814 17860 17861
subst 17813 17814 17626 17815 17862
* 317 208
* 4441 6
= 17865 4569
refl 17864
law 17867
subst 17866 208 317 16698 17868
* 1 6
= 17440 17870
refl 17437
law 17872
subst 17871 208 317 16698 17873
subst 17810 17864 17811 17869 17874
subst 17810 17811 17626 17863 17875
refl 17807
law 17877
subst 17809 17437 17626 17876 17878
* 1 17440
= 17441 17880
refl 17438
law 17882
subst 17881 208 317 16698 17883
subst 17623 17807 17627 17879 17884
subst 17623 17627 17435 17806 17885
refl 17439
law 17887
subst 17622 17438 17435 17886 17888
subst 17444 17604 17445 17621 17889
subst 17444 17445 17436 17603 17890
subst 17443 17439 17436 17891 17888
+ 51 317
+ 51 17624
* 17893 17894
+ 51 4441
+ 51 17628
* 17896 17897
= 17898 1
+ 1 17633
+ 51 17900
+ 17894 17901
+ 5 17635
+ 51 17903
+ 17897 17904
= 17905 1
+ 17624 17901
+ 51 17907
+ 17628 17904
+ 51 17909
= 17910 317
= 17909 1
+ 17421 17901
+ 1 17913
+ 425 17904
+ 5 17915
= 17916 8
= 17915 1
+ 17421 17900
+ 51 17919
+ 425 17903
+ 51 17921
= 17922 317
= 17921 1
spec 17657 17633 17658
subst 17924 17651 17433 17662 17925
refl 17920
law 17927
subst 17923 17919 17433 17926 17928
spec 17493 17900 17500
subst 17918 17920 17461 17929 17930
refl 17914
law 17932
subst 17917 17913 17461 17931 17933
spec 17664 17901 17665
subst 17912 17914 17462 17934 17935
subst 17912 17462 17435 17463 17936
refl 17908
law 17938
subst 17911 17907 17435 17937 17939
+ 17897 1
+ 51 17663
= 17941 17942
spec 16135 17624 16136
spec 17943 17901 17944
subst 17906 17908 17436 17940 17945
* 51 17894
* 317 17894
+ 17947 17948
* 51 17897
* 4441 17897
+ 17950 17951
= 17952 1
+ 17894 17948
+ 17897 17951
= 17955 17941
= 17951 1
+ 1 17429
+ 17894 17958
+ 5 17446
+ 17897 17960
= 17961 1
+ 17624 17958
+ 51 17963
+ 17628 17960
+ 51 17965
= 17966 317
= 17965 1
+ 17421 17958
+ 1 17969
+ 425 17960
+ 5 17971
= 17972 8
spec 17657 17429 17658
refl 17970
law 17975
subst 17973 17969 17633 17974 17976
spec 17664 17958 17665
subst 17968 17970 17900 17977 17978
refl 17964
law 17980
subst 17967 17963 17900 17979 17981
spec 17943 17958 17944
subst 17962 17964 17901 17982 17983
* 1 17894
+ 17947 17985
* 5 17897
+ 17950 17987
= 17988 1
+ 17894 17985
+ 17897 17987
= 17991 17941
= 17987 1
+ 52 17706
+ 4647 17708
= 17995 1
+ 1 17706
+ 5 17708
= 17998 8
refl 17997
law 18000
subst 17999 17706 17429 17715 18001
+ 1 17708
= 17995 18003
refl 17994
law 18005
subst 18004 52 1 4665 18006
subst 17996 17997 17958 18002 18007
spec 4672 17624 4673
subst 17993 17994 17958 18008 18009
refl 17990
law 18011
subst 17992 17985 17958 18010 18012
+ 1 17987
= 17988 18014
= 17950 1
+ 16240 17747
+ 16240 17749
= 18018 1
+ 51 17747
+ 51 17749
= 18021 317
refl 18020
law 18023
subst 18022 17747 17624 17776 18024
= 18018 17780
refl 18017
law 18027
subst 18026 16240 51 16255 18028
subst 18019 18020 17894 18025 18029
spec 16262 17624 16263
subst 18016 18017 17894 18030 18031
refl 17986
law 18033
subst 18015 17947 17894 18032 18034
subst 17989 17990 17959 18013 18035
spec 4571 17894 17803
subst 17957 17986 17959 18036 18037
subst 17957 17959 17901 17984 18038
refl 17954
law 18040
subst 17956 17948 17901 18039 18041
+ 1 17951
= 17952 18043
refl 17949
law 18045
subst 18044 17947 17894 18032 18046
subst 17953 17954 17902 18042 18047
* 17896 1
+ 55 4569
= 18049 18050
spec 4572 317 4573
spec 18051 17894 18052
subst 17899 17949 17902 18048 18053
subst 17899 17902 17436 17946 18054
* 208 1
s 18056
* 17893 18057
* 17896 17426
= 18059 18049
= 17426 1
+ 17624 51
+ 17628 51
= 18063 1
+ 51 17421
+ 1 18065
spec 15623 17421 15625
+ 17421 51
+ 1 18068
+ 425 51
+ 5 18070
= 18071 8
= 17491 17828
spec 15 17421 2407
spec 18073 51 18074
refl 18069
law 18076
subst 18072 18068 18065 18075 18077
spec 17664 51 17665
subst 18064 18069 18066 18078 18079
subst 18064 18066 17894 18067 18080
s 17624
= 1 18063
+ 17624 0
s 18084
+ 17628 0
s 18086
= 18087 208
add0 17624
law 18089
refl 18085
law 18091
subst 18088 18084 17624 18090 18092
addS 17624 0
law 18094
subst 18064 18085 18082 18093 18095
refl 18062
law 18097
subst 18083 18062 18082 18096 18098
= 17426 208
= 17425 1
* 317 1
* 4441 5
= 18103 1
+ 55 17421
+ 248 425
= 18106 17828
refl 18105
law 18108
subst 18107 55 1 4561 18109
spec 4571 1 17803
subst 18104 18105 17624 18110 18111
= 17425 64
refl 18056
law 18114
subst 18113 208 317 16698 18115
subst 18101 18102 17624 18112 18116
refl 18057
law 18118
subst 18100 18056 17624 18117 18119
subst 18061 18082 18062 18099 18120
subst 18061 18062 17894 18081 18121
refl 18058
law 18123
subst 18060 18057 17894 18122 18124
* 1 17426
= 17427 18126
s 208
= 11242 1
+ 317 51
+ 4441 51
= 18131 1
+ 51 16679
+ 51 4465
= 18134 317
refl 18133
law 18136
subst 18135 16679 317 16681 18137
spec 16134 51 16675
subst 18132 18133 17893 18138 18139
s 317
= 1 18131
+ 317 0
s 18143
+ 4441 0
s 18145
= 18146 208
add0 317
law 18148
refl 18144
law 18150
subst 18147 18143 317 18149 18151
addS 317 0
law 18153
subst 18132 18144 18141 18152 18154
refl 18130
law 18156
subst 18142 18130 18141 18155 18157
= 11242 208
refl 18128
law 18160
subst 18159 208 317 16698 18161
subst 18129 18141 18130 18158 18162
subst 18129 18130 17893 18140 18163
* 18128 18057
refl 18165
law 18166
subst 18127 18128 17893 18164 18167
subst 17428 18058 17895 18125 18168
subst 17428 17895 17436 18055 18169
subst 17428 17436 17439 17892 18170
subst 17424 208 5 10484 18171
mp 17417 17418 18172
intro 18173
mp 17414 2407 18174
intro 18175
gen 18176
mp 211 10477 18177
intro 18178
dne 18179
intro 18180
gen 18181
mp 433 17408 18182
intro 18183
spec 213 1 2407
mp 207 18185 8630
intro 18186
gen 18187
mp 424 18184 18188
intro 18189
imp 411 89
all 18191
= 12896 17
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 702 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
* 208 5
spec 401 18203 2407
spec 18202 17 18204
imp 710 89
all 18206
imp 18207 89
spec 18206 1 2407
imp 12903 710
* 467 1
+ 18211 5
= 18212 598
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 10719 18217
imp 18218 89
imp 18219 10728
all 18220
= 404 605
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 272 18226
imp 18227 89
= 605 274
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 272 18233
imp 18234 89
imp 18228 18235
all 18236
all 18237
spec 415 127 2407
spec 18238 17 18239
spec 18221 5 18240
spec 18210 1 18241
mp 411 18242 2407
mp 281 18209 18243
intro 18244
mp 18208 2407 18245
intro 18246
gen 18247
mp 18192 18205 18248
intro 18249
dne 18250
gen 18251
gen 18252
gen 18253
mp 422 18190 18254
intro 18255
mp 410 2407 13042
intro 18257
dne 18258
mp 272 2407 18259
mp 408 2407 2407
intro 18261
intro 18262
mp 410 2407 18263
intro 18264
dne 18265
spec 550 1 2407
= 1 13055
subst 18268 404 142 2407 13063
subst 5080 404 274 13064 18269
mp 275 18267 18270
intro 18271
mp 552 2407 18272
intro 18273
gen 18274
mp 407 18266 18275
intro 18276
dne 18277
mp 278 18260 18278
intro 18279
intro 18280
gen 18281
gen 18282
gen 18283
gen 18284
mp 416 18256 18285
intro 18286
= 390 183
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 388 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 400 18297
all 18298
= 10489 0
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 10488 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
ind 400
+ 58 0
= 18311 0
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
imp 321 18316
imp 18317 89
spec 18307 0 2407
mp 321 2407 16640
* 208 0
+ 18321 0
= 18322 0
spec 18313 0 2407
* 6 0
+ 18325 0
= 18326 1
mul0 208
law 18328
add0 18321
law 18330
subst 18327 18321 0 18329 18331
mp 18323 18324 18332
intro 18333
mp 18315 18320 18334
intro 18335
mp 18318 18319 18336
intro 18337
mp 18309 18310 18338
+ 657 5
= 18340 384
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 7443 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
mp 394 2407 2407
intro 18351
intro 18352
mp 396 2407 18353
intro 18354
dne 18355
+ 5469 5
= 18357 647
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 10515 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
= 6 384
imp 18368 89
= 10942 647
imp 18370 89
all 18371
imp 18372 89
+ 657 183
= 18374 384
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
imp 18373 18379
imp 18380 89
spec 18365 6 2407
imp 4464 89
= 10947 5
imp 18384 89
all 18385
imp 18386 89
imp 18383 18387
imp 6043 18388
spec 225 6 2407
spec 18389 384 18390
mp 12252 18391 2407
mp 18369 18392 2407
mp 18373 2407 18393
+ 389 6
= 18395 183
spec 18376 1 2407
+ 654 183
= 18398 1
s 390
s 13085
= 18401 208
refl 18400
law 18403
subst 18402 390 17 2407 18404
addS 389 5
law 18406
subst 18399 18400 183 18405 18407
mp 18396 18397 18408
intro 18409
mp 18378 18394 18410
intro 18411
mp 18381 18382 18412
intro 18413
mp 18367 2407 18414
intro 18415
+ 657 0
= 18417 384
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 8307 18422
imp 18423 89
spec 18365 0 2407
spec 321 127 2407
mp 8307 2407 18426
* 384 208
+ 18428 0
= 18429 183
spec 18419 208 2407
+ 13503 0
= 18432 1
+ 389 384
= 13348 1
+ 64 1
+ 64 183
= 18436 18437
= 1 647
= 1 183
refl 6
law 18441
subst 18440 6 384 2407 18442
refl 384
law 18444
subst 18439 384 6 18443 18445
+ 58 6
refl 18447
law 18448
subst 18438 6 384 18446 18449
subst 18435 18395 183 18408 18450
mulS 384 1
law 18452
add0 18428
law 18454
subst 18433 18428 18434 18453 18455
subst 18433 18434 183 18451 18456
mp 18430 18431 18457
intro 18458
mp 18421 18427 18459
intro 18460
mp 18424 18425 18461
intro 18462
mp 18367 2407 18463
intro 18464
mp 18369 18416 18465
intro 18466
dne 18467
mp 18367 2407 18468
intro 18469
gen 18470
mp 393 18356 18471
intro 18472
dne 18473
intro 18474
mp 396 2407 13239
intro 18476
dne 18477
mp 388 18475 18478
mp 18350 2407 18479
intro 18480
gen 18481
mp 399 2407 18482
intro 18483
dne 18484
intro 18485
gen 18486
mp 18299 18339 18487
gen 18488
mp 402 18287 18489
intro 18490
= 8 384
imp 18492 89
all 18493
imp 18494 89
imp 18495 369
imp 330 18496
all 18497
imp 18498 373
imp 18499 89
imp 18500 89
imp 330 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 381 18506
all 18507
imp 907 369
imp 330 18509
all 18510
imp 18511 215
imp 18512 89
imp 18513 89
imp 330 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
ind 381
= 59 183
imp 18521 89
all 18522
imp 18523 89
imp 907 18524
imp 330 18525
all 18526
imp 117 89
imp 18527 18528
imp 18529 89
imp 18530 89
imp 321 18531
imp 18532 89
spec 18517 208 2407
= 317 0
imp 18535 89
all 18536
imp 18537 89
spec 196 0 2407
spec 3676 1 3677
spec 3675 0 18540
mp 330 18541 2407
mp 907 18542 2407
mp 18538 18539 18543
intro 18544
dne 18545
intro 18546
intro 18547
gen 18548
mp 18527 2407 18549
mp 117 18550 12878
intro 18551
mp 18530 18320 18552
intro 18553
mp 18533 18534 18554
intro 18555
mp 18519 18520 18556
= 8 647
imp 18558 89
all 18559
imp 18560 89
imp 18561 369
imp 330 18562
all 18563
imp 721 89
imp 18564 18565
imp 18566 89
imp 18567 89
imp 330 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
* 5 183
= 317 18574
imp 18575 89
all 18576
imp 18577 89
* 17 384
= 59 18579
imp 18580 89
all 18581
imp 18582 89
imp 18495 18583
imp 330 18584
all 18585
= 128 18574
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18586 18591
imp 18592 89
imp 18593 89
imp 18578 18594
imp 18595 89
spec 18571 17870 2407
spec 337 1 2407
spec 336 6 18598
mp 330 18599 2407
spec 321 5 2407
mp 8650 18600 18601
mp 18578 2407 18602
imp 18440 89
spec 5828 183 5830
imp 449 502
imp 330 18606
spec 18607 1 2407
mp 330 18608 2407
spec 352 17 7444
spec 224 183 13600
mp 18495 18611 2407
mp 18604 18612 2407
mp 388 18610 18613
mp 365 18609 18614
mp 369 18605 18615
mp 18583 2407 18616
intro 18617
= 64 18574
spec 18581 5 2407
= 2845 18579
subst 1382 1 183 2407 5342
* 1 384
= 389 18623
spec 66 183 2407
spec 18624 5 18625
subst 18621 183 1 18622 18626
mp 18619 18620 18627
intro 18628
mp 18583 2407 18629
intro 18630
mp 18604 18618 18631
intro 18632
dne 18633
intro 18634
intro 18635
gen 18636
mp 18586 2407 18637
= 8 18574
imp 18639 89
all 18640
imp 18641 89
spec 6572 1 6573
spec 13744 17870 18643
mp 136 18644 2407
spec 360 1 2407
spec 359 6 18646
mp 8650 18647 18601
mp 18642 18645 18648
mp 18590 18638 18649
intro 18650
mp 18593 18603 18651
intro 18652
mp 18596 18597 18653
intro 18654
intro 18655
mp 136 2407 2407
intro 18657
intro 18658
mp 374 2407 18659
intro 18660
dne 18661
mp 136 18656 18662
intro 18663
mp 372 2407 2407
intro 18665
intro 18666
mp 374 2407 18667
intro 18668
dne 18669
mp 372 18664 18670
intro 18671
mp 375 2407 2407
intro 18673
intro 18674
mp 377 2407 18675
intro 18676
dne 18677
mp 375 18672 18678
intro 18679
mp 377 2407 12218
intro 18681
dne 18682
mp 330 18680 18683
intro 18684
mp 378 18685 2407
mp 18573 2407 18686
intro 18687
gen 18688
mp 380 2407 18689
intro 18690
dne 18691
intro 18692
gen 18693
mp 18508 18557 18694
gen 18695
mp 383 18491 18696
intro 18697
+ 6632 1
= 18699 69
imp 18700 89
all 18701
imp 18702 89
= 25 6632
imp 18704 89
all 18705
imp 18706 89
= 128 15023
imp 18708 89
all 18709
imp 18710 89
+ 15023 1
= 18712 5
imp 18713 89
all 18714
imp 18715 89
imp 18716 136
imp 18711 18717
spec 13745 4647 13746
spec 18718 59 18719
= 5 4647
spec 13603 4647 13604
= 1 6632
refl 4647
law 18724
subst 18723 4647 5 14273 18725
mp 18721 18722 18726
mp 18707 18720 18727
= 18712 163
imp 18729 89
all 18730
imp 18731 89
imp 330 18732
imp 7332 18733
= 162 1063
imp 18735 89
all 18736
imp 18737 89
imp 123 18738
imp 13785 18739
all 18740
= 7903 163
imp 18742 89
all 18743
imp 18744 89
imp 123 18745
imp 8351 18746
all 18747
all 18748
spec 172 5 2407
spec 18749 5 18750
spec 18741 51 18751
spec 18734 1 18752
mp 7328 18753 7354
mp 330 18754 2407
mp 18703 18728 18755
intro 18756
gen 18757
gen 18758
mp 361 18698 18759
intro 18760
+ 4469 1
= 18762 4465
imp 18763 89
all 18764
imp 18765 89
= 4606 18
imp 18767 89
all 18768
imp 18769 89
imp 18770 1886
all 18771
spec 181 5 2407
spec 18772 1 18773
spec 179 51 18774
= 184 4465
imp 18776 89
all 18777
imp 18778 89
= 18762 183
imp 18780 89
all 18781
imp 18782 89
+ 4393 1
= 18784 384
imp 18785 89
all 18786
imp 18787 89
= 18784 5
imp 18789 89
all 18790
imp 18791 89
imp 6043 18792
imp 18788 18793
+ 4395 1
= 18795 17
imp 18796 89
all 18797
imp 18798 89
= 18795 5
imp 18800 89
all 18801
imp 18802 89
imp 123 18803
imp 18799 18804
all 18805
spec 140 4465 2407
spec 18806 6 18807
spec 18794 16679 18808
= 4465 6
imp 4471 18792
spec 125 4465 2407
spec 18811 6 18812
subst 18440 6 4441 4487 18442
subst 4471 4441 6 18814 4468
mp 18810 18813 18815
mp 18783 18809 18816
= 7 4465
imp 18818 89
all 18819
imp 18820 89
imp 201 6043
imp 8363 18822
spec 6056 208 6057
spec 18823 16679 18824
mp 188 18825 2407
= 208 16679
imp 16678 201
spec 125 208 2407
spec 18828 16679 18829
subst 16682 16679 317 16681 16696
subst 16678 317 16679 18831 16698
mp 18827 18830 18832
mp 18821 18826 18833
mp 18779 18817 18834
mp 18766 18775 18835
intro 18836
gen 18837
gen 18838
mp 354 18761 18839
intro 18840
= 1065 434
imp 18842 89
all 18843
imp 18844 89
* 127 64
= 18846 69
spec 18843 64 2407
* 142 2854
= 18849 1
subst 2846 339 17 2407 2849
spec 7211 5 7212
subst 2821 2816 18846 18852 2849
subst 18850 2816 69 18851 18853
mp 18847 18848 18854
intro 18855
mp 18845 2407 18856
intro 18857
gen 18858
mp 342 2407 18859
intro 18860
dne 18861
intro 18862
gen 18863
gen 18864
gen 18865
mp 351 18841 18866
intro 18867
+ 16240 1
= 18869 69
imp 18870 89
all 18871
imp 18872 89
= 317 16240
imp 18874 89
all 18875
imp 18876 89
= 18869 5
imp 18878 89
all 18879
imp 18880 89
imp 18881 330
imp 18877 18882
spec 3676 16240 3677
spec 18883 59 18884
= 51 16240
imp 6446 330
spec 125 51 2407
spec 18887 16240 18888
= 1 16240
refl 16240
law 18891
subst 18890 16240 51 16255 18892
mp 18886 18889 18893
mp 18877 18885 18894
= 18869 163
imp 18896 89
all 18897
imp 18898 89
imp 330 18899
imp 579 18900
= 13796 1063
imp 18902 89
all 18903
imp 18904 89
imp 123 18905
imp 445 18906
all 18907
spec 13811 5 13812
spec 18908 51 18909
spec 18901 1 18910
mp 326 18911 2407
mp 330 18912 2407
mp 18873 18895 18913
intro 18914
intro 18915
gen 18916
gen 18917
mp 338 18868 18918
intro 18919
gen 8656
mp 322 18920 18921
intro 18922
= 51 255
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 253 18928
imp 18929 89
= 51 274
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 272 18935
imp 18936 89
= 51 293
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 291 18942
imp 18943 89
imp 18937 18944
imp 266 18945
all 18946
all 18947
imp 18930 89
imp 18948 18949
imp 18950 89
imp 18951 89
imp 18930 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
spec 314 51 2407
s 16240
= 247 18959
imp 18960 89
all 18961
imp 18962 89
* 1 18959
+ 18964 51
= 51 18965
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 18963 18970
imp 18971 89
* 183 51
s 18973
= 7 18974
imp 18975 89
all 18976
imp 18977 89
* 1 18974
+ 18979 5
= 51 18980
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 18978 18985
imp 18986 89
* 285 51
s 18988
= 284 18989
imp 18990 89
all 18991
imp 18992 89
* 1 18989
+ 18994 282
= 51 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
imp 18993 19000
imp 19001 89
imp 18987 19002
imp 266 19003
all 19004
all 19005
imp 18972 89
imp 19006 19007
imp 19008 89
imp 19009 89
imp 18972 19010
imp 19011 89
spec 18955 51 2407
+ 246 0
= 19014 18959
spec 18961 0 2407
= 19014 1
+ 51 51
= 1 18959
= 18959 1
= 1 19018
= 19018 1
+ 51 0
s 19023
= 19024 208
add0 51
law 19026
refl 19024
law 19028
subst 19025 19023 51 19027 19029
addS 51 0
law 19031
subst 19022 19024 246 19030 19032
refl 19018
law 19034
subst 19021 19018 246 19033 19035
= 18959 208
refl 18959
law 19038
subst 19037 16240 51 16255 19039
subst 19020 246 19018 19036 19040
subst 19019 18959 19018 19041 19039
+ 19018 0
add0 19018
law 19044
= 19014 16684
refl 19014
law 19047
subst 19046 246 19018 19036 19048
subst 19017 19043 19018 19045 19049
subst 19017 19018 18959 19042 19050
mp 19015 19016 19051
intro 19052
mp 18963 2407 19053
* 0 18959
+ 19055 51
= 51 19056
spec 18967 0 2407
= 1 19056
= 19056 1
+ 0 51
spec 3 51 2407
= 19056 16679
= 19055 1
* 0 19018
spec 49 19018 2407
= 19055 48
refl 19055
law 19068
subst 19067 18959 19018 19041 19069
subst 19064 19065 0 19066 19070
refl 19056
law 19072
subst 19063 19055 0 19071 19073
subst 19060 19061 51 19062 19074
subst 19059 19056 51 19075 19073
mp 19057 19058 19076
intro 19077
mp 18969 19054 19078
intro 19079
mp 18972 2407 19080
mp 19006 2407 12308
mp 18972 19082 19080
intro 19083
mp 19009 19081 19084
intro 19085
mp 19012 19013 19086
intro 19087
mp 18957 18958 19088
intro 19089
mp 316 18923 19090
intro 19091
imp 132 89
= 236 235
= 235 7069
imp 19095 7504
imp 16645 19096
= 7069 236
imp 19098 1174
imp 1886 19099
all 19100
spec 241 5 2407
spec 19101 17 19102
spec 19097 1 19103
imp 18565 449
spec 221 17 2407
spec 19105 5 19106
mp 19093 19107 2407
mp 461 19104 19108
* 127 6
= 1 19110
refl 235
law 19112
subst 19111 235 236 2407 19113
mp 19094 19109 19114
subst 955 5 17 19115 4496
mp 37 2407 19116
intro 19117
= 7069 235
imp 19119 5481
imp 147 19120
* 142 208
= 19122 236
imp 19123 8119
imp 1879 19124
all 19125
spec 241 17 2407
spec 19126 5 19127
spec 19121 1 19128
mp 132 19129 2407
mp 237 19130 2407
mp 37 2407 19131
intro 19132
mp 19093 19118 19133
intro 19134
dne 19135
intro 19136
gen 19137
gen 19138
gen 19139
mp 245 19092 19140
intro 19141
= 17870 0
= 142 143
= 1 14411
refl 7848
law 19146
subst 19145 7848 127 7850 19147
subst 19144 0 1 6516 19148
subst 5482 128 17 2407 19149
intro 19150
= 18436 0
= 14860 0
imp 19153 206
spec 233 64 2407
spec 19154 1 19155
+ 2854 5
= 19157 1
= 1 18574
mulS 1 5
law 19160
refl 17870
law 19162
subst 19159 17870 18436 19161 19163
subst 19158 17870 0 2407 19164
mp 19152 19156 19165
mp 206 19151 19166
intro 19167
+ 19110 17870
+ 19110 0
= 19169 19170
+ 1 18574
= 19172 16684
= 18574 0
imp 19173 19174
+ 1 18579
= 19176 13
= 18579 5
imp 19177 19178
all 19179
spec 46 17870 2407
spec 19180 0 19181
spec 19175 19110 19182
* 142 183
+ 19184 18574
= 19185 1
* 128 6
* 4547 183
= 19188 1
* 17 6
* 127 183
= 19191 1
+ 19184 0
= 1 19193
add0 19110
law 19195
refl 19170
law 19197
subst 19194 19170 19110 19196 19198
= 1 19184
refl 19110
law 19201
subst 19200 19110 19190 2407 19202
subst 19192 19110 19170 19199 19203
* 1 183
= 19188 19205
refl 19187
law 19207
subst 19206 128 17 2407 19208
subst 19189 19190 19170 19204 19209
+ 2819 127
+ 64 19211
+ 1 19212
= 1 19188
* 9543 4441
+ 5 142
* 19216 4443
= 19217 1
+ 1 64
+ 19219 19211
+ 16917 1
+ 5 14860
= 19221 19222
spec 22 64 14199
spec 19223 19211 19224
* 1 4441
* 127 4441
+ 19226 19227
* 5 4443
* 142 4443
+ 19229 19230
= 19231 1
+ 19219 19227
+ 16917 19230
= 19234 19221
= 19230 1
+ 127 2819
spec 4399 2819 4400
+ 15023 163
+ 6664 161
= 19240 1
+ 127 163
+ 142 161
= 19243 143
refl 19242
law 19245
subst 19244 163 2819 2834 19246
= 19240 17217
spec 53 127 2407
refl 19239
law 19250
subst 19248 15023 127 19249 19251
subst 19241 19242 19237 19247 19252
* 142 317
+ 6664 1065
= 19254 19255
spec 16987 51 16988
spec 19256 5 19257
subst 19236 19239 19237 19253 19258
subst 19236 19237 19211 19238 19259
refl 19233
law 19261
subst 19235 19227 19211 19260 19262
+ 1 19230
= 19231 19264
= 19229 1
+ 52 64
+ 4647 2854
+ 1 2854
= 19268 19269
refl 19267
law 19271
subst 19270 52 1 4665 19272
spec 4672 5 4673
subst 19266 19267 19219 19273 19274
refl 19228
law 19276
subst 19265 19226 19219 19275 19277
subst 19232 19233 19220 19263 19278
* 19216 1
+ 59 1065
= 19280 19281
spec 79 127 14321
spec 19282 4441 19283
subst 19218 19228 19220 19279 19284
subst 19218 19220 19213 19225 19285
* 9543 6
* 19216 183
= 19288 19280
refl 19287
law 19290
subst 19289 6 4441 4487 19291
spec 4399 1 4400
subst 19206 128 9543 19293 19208
subst 19189 19287 19215 19292 19294
subst 19189 19215 19213 19286 19295
subst 19214 19187 19213 19296 19208
+ 19211 19219
+ 1300 142
+ 19299 16917
= 19300 1
+ 64 127
+ 1 19302
+ 2819 19303
+ 2854 142
+ 5 19305
+ 1300 19306
= 19307 1
+ 2819 19302
+ 1 19309
+ 1300 19305
+ 5 19311
= 19312 8
+ 1300 14860
+ 2854 16120
= 19314 19315
spec 17109 64 17110
spec 19316 127 19317
refl 19310
law 19319
subst 19313 19309 19212 19318 19320
spec 17109 1 17110
spec 16122 19302 19322
subst 19308 19310 19213 19321 19323
+ 127 19219
+ 2819 19325
+ 142 16917
+ 1300 19327
= 19328 16120
= 19327 1
+ 127 64
+ 1 19331
+ 142 2854
+ 5 19333
= 19334 8
spec 4399 64 4400
refl 19332
law 19337
subst 19335 19331 19302 19336 19338
spec 4588 64 14635
subst 19330 19332 19303 19339 19340
refl 19326
law 19342
subst 19329 19325 19303 19341 19343
+ 19299 1
+ 1300 143
= 19345 19346
+ 6781 5
+ 19348 1
= 19349 17105
all 19350
spec 23 2819 2407
spec 19351 127 19352
spec 19347 19219 19353
subst 19301 19326 19304 19344 19354
subst 19301 19304 19213 19324 19355
+ 19211 17870
+ 19299 18574
= 19358 19345
= 18574 1
= 18574 59
subst 19361 6 4441 4487 19163
subst 19360 19226 19219 19275 19362
refl 19357
law 19364
subst 19359 17870 19219 19363 19365
= 19185 19172
= 19184 1
= 19184 1065
subst 19369 6 4441 4487 19202
subst 19368 19227 19211 19260 19370
refl 19169
law 19372
subst 19367 19110 19211 19371 19373
subst 19186 19357 19298 19366 19374
subst 19186 19298 19213 19356 19375
subst 19186 19213 19187 19297 19376
subst 19186 19187 19170 19210 19377
mp 19171 19183 19378
mp 19143 19168 19379
mp 5481 2407 19380
intro 19381
gen 19382
mp 131 2407 19383
intro 19384
dne 19385
intro 19386
intro 19387
gen 19388
gen 19389
gen 19390
mp 242 19142 19391
intro 19392
+ 5 208
= 19394 0
= 208 0
imp 19395 19396
imp 232 19397
all 19398
= 16684 0
imp 19400 8607
ind 232
mp 19401 19402 8623
= 9 0
nz 8
law 19405
s 18
= 19407 1
+ 17 6
= 1 19409
addS 5 1
law 19411
refl 19394
law 19413
subst 19410 19394 9 19412 19414
subst 19408 19394 0 2407 19415
mp 19404 19406 19416
intro 19417
dne 19418
intro 19419
intro 19420
gen 19421
mp 19399 19403 19422
gen 19423
mp 234 19393 19424
intro 19425
spec 6056 1 6057
spec 7457 5 19427
spec 11223 1 11224
mp 123 19429 2407
mp 202 19430 2407
mp 201 19428 19431
mp 219 19432 2407
mp 12289 12290 19433
intro 19434
dne 19435
intro 19436
intro 19437
gen 19438
gen 19439
mp 230 19426 19440
intro 19441
mp 207 18185 2407
= 648 127
imp 19444 89
all 19445
imp 19446 89
spec 19445 1 2407
+ 647 5
= 19449 1
= 1 148
refl 150
law 19452
subst 19451 150 17 2407 19453
subst 935 17 150 19454 4789
= 19449 143
+ 51 9543
+ 127 208
+ 142 6
= 1 19459
= 19459 1
+ 142 4441
= 19462 1
+ 51 4547
= 19464 317
refl 4584
law 19466
subst 19465 128 9543 19293 19467
spec 4454 1 4460
subst 19463 4584 19457 19468 19469
= 19459 143
refl 19458
law 19472
subst 19471 208 317 16698 19473
subst 19461 4583 19457 19470 19474
subst 19460 19458 19457 19475 19473
+ 4381 1
+ 4581 5
= 19478 1
+ 4581 1
= 19480 4453
spec 16135 127 16136
spec 19481 1 19482
subst 19479 4584 19457 19468 19483
= 19449 13
refl 751
law 19486
subst 19485 384 4381 15181 19487
subst 19450 19477 19457 19484 19488
subst 19450 19457 19458 19476 19489
subst 19456 208 5 10484 19490
subst 19450 150 17 19455 19491
mp 7452 19448 19492
intro 19493
mp 19447 2407 19494
intro 19495
gen 19496
mp 211 19443 19497
intro 19498
dne 19499
mp 7455 2407 19500
intro 19501
= 127 128
= 1 7848
refl 4196
law 19505
subst 19504 4196 17 4198 19506
subst 19503 0 1 6516 19507
subst 6340 25 5 2407 19508
mp 37 2407 19509
intro 19510
dne 19511
mp 7455 2407 19512
intro 19513
mp 207 19502 19514
intro 19515
dne 19516
mp 7455 2407 19517
intro 19518
gen 19519
mp 122 2407 19520
intro 19521
dne 19522
intro 19523
intro 19524
gen 19525
gen 19526
mp 226 19442 19527
intro 19528
imp 201 89
= 8 183
imp 19531 89
all 19532
imp 19533 89
imp 19530 19534
all 19535
imp 221 19536
all 19537
imp 112 89
imp 19539 907
all 19540
ind 221
mp 112 2407 6589
intro 19543
dne 19544
intro 19545
gen 19546
mp 19541 19542 19547
spec 190 1 2407
spec 189 17 19549
spec 19105 1 2407
imp 721 8331
spec 190 17 2407
spec 19552 1 19553
mp 136 19554 2407
subst 6053 208 5 10484 19555
mp 7455 2407 19556
intro 19557
mp 373 19551 19558
mp 365 19550 19559
subst 18561 208 5 10484 19560
mp 7363 2407 19561
intro 19562
gen 19563
mp 211 19443 19564
intro 19565
dne 19566
mp 19534 2407 19567
intro 19568
spec 112 6 2407
subst 18495 0 1 6516 19570
mp 19534 2407 19571
intro 19572
mp 207 19569 19573
intro 19574
dne 19575
intro 19576
gen 19577
intro 19578
gen 19579
mp 19538 19548 19580
mp 222 19529 19581
intro 19582
imp 19396 89
= 6 208
imp 19585 89
all 19586
imp 19587 89
imp 19584 19588
imp 213 19589
all 19590
imp 8607 89
= 0 208
imp 19593 89
all 19594
imp 19595 89
imp 19592 19596
ind 213
mp 8607 2407 6592
intro 19599
dne 19600
intro 19601
mp 19597 19598 19602
= 208 208
spec 19586 1 2407
refl 208
law 19606
mp 19604 19605 19607
intro 19608
intro 19609
intro 19610
gen 19611
mp 19591 19603 19612
mp 214 19583 19613
intro 19614
mp 201 19428 2407
spec 125 1 2407
spec 124 5 19617
subst 955 5 1 2407 4496
mp 1382 19618 19619
mp 219 19616 19620
mp 12289 12290 19621
intro 19622
intro 19623
gen 19624
gen 19625
mp 205 19615 19626
intro 19627
nz 1
law 19629
= 19394 4472
+ 1 6
= 19632 16684
= 6 0
imp 19633 19634
+ 1 183
= 19636 13
= 183 5
imp 19637 19638
all 19639
spec 46 208 2407
spec 19640 0 19641
spec 19635 5 19642
= 19409 1
= 1 4196
refl 4472
law 19646
subst 19645 4472 5 4477 19647
subst 16655 5 4472 19648 2407
+ 17 4441
= 19650 1
spec 4385 1 4391
subst 19651 15622 16652 16662 19652
= 19409 25
subst 19654 208 317 16698 19414
subst 19644 15621 16652 19653 19655
subst 19644 16652 7 16673 19656
subst 19644 7 4472 19649 19657
mp 19631 19643 19658
mp 19396 19630 19659
mp 89 2407 19660
intro 19661
gen 19662
mp 194 2407 19663
intro 19664
dne 19665
intro 19666
gen 19667
mp 197 19628 19668
intro 19669
spec 8361 1 2407
+ 384 5
= 19672 208
= 1 150
refl 25
law 19675
subst 19674 25 5 2407 19676
subst 955 5 25 19677 4496
= 19672 1
+ 51 42
s 25
= 1 4370
= 4370 1
+ 42 51
= 4377 1
+ 1 4443
spec 15623 17 15625
+ 1 4469
= 4394 8
refl 19688
law 19690
subst 19689 4469 4443 17052 19691
+ 4373 1
= 19693 4387
spec 22 17 14199
spec 19694 51 19695
subst 19685 19688 19686 19692 19696
subst 19685 19686 19680 19687 19697
s 42
= 1 4377
+ 42 0
s 19701
= 4418 208
add0 42
law 19704
refl 19702
law 19706
subst 19703 19701 42 19705 19707
addS 42 0
law 19709
subst 19685 19702 19699 19708 19710
refl 19684
law 19712
subst 19700 19684 19699 19711 19713
= 4370 208
refl 19681
law 19716
subst 19715 25 42 9546 19717
subst 19683 19699 19684 19714 19718
subst 19683 19684 19680 19698 19719
subst 19682 19681 19680 19720 19717
+ 4381 5
= 19722 1
= 4446 317
refl 4384
law 19725
subst 19724 25 42 9546 19726
= 19477 4584
spec 16135 17 16136
spec 19728 1 19729
subst 19723 4384 19680 19727 19730
= 19672 13
refl 184
law 19733
subst 19732 183 4443 17065 19734
subst 19679 16663 19680 19731 19735
subst 19679 19680 19681 19721 19736
subst 19673 25 5 19678 19737
mp 185 19671 19738
intro 19739
mp 8363 2407 19740
intro 19741
gen 19742
mp 122 2407 19743
intro 19744
dne 19745
intro 19746
gen 19747
gen 19748
mp 191 19670 19749
intro 19750
spec 145 1 2407
+ 128 5
= 19753 18
= 4606 128
= 4547 127
imp 19755 19756
= 11768 8
imp 19758 2325
all 19759
spec 40 128 2407
spec 19760 17 19761
spec 19757 5 19762
+ 4547 17
= 19764 1
+ 1 4373
+ 148 5
= 1 19767
= 19767 1
+ 4378 5
= 19770 1
+ 5 9543
spec 32 127 14492
+ 17 4547
= 19774 25
refl 4387
law 19776
subst 19775 128 9543 19293 19777
spec 4407 1 4411
subst 19771 4387 19772 19778 19779
subst 19771 19772 19766 19773 19780
= 19767 13
refl 174
law 19783
subst 19782 150 4373 4434 19784
subst 19769 19693 19766 19781 19785
subst 19768 174 19766 19786 19784
+ 9543 5
+ 19216 17
= 19789 1
+ 1 150
+ 5 148
= 19792 8
refl 19791
law 19794
subst 19793 150 4373 4434 19795
+ 19216 1
= 19797 4587
spec 22 127 14199
spec 19798 5 19799
subst 19790 19791 19766 19796 19800
= 19764 42
refl 19753
law 19803
subst 19802 128 9543 19293 19804
subst 19765 19788 19766 19801 19805
subst 19765 19766 174 19787 19806
subst 19765 174 18 2407 19807
mp 19754 19763 19808
mp 129 19752 19809
intro 19810
mp 147 2407 19811
intro 19812
gen 19813
mp 177 2407 19814
intro 19815
dne 19816
intro 19817
gen 19818
gen 19819
gen 19820
mp 182 19751 19821
intro 19822
+ 7073 1
= 19824 161
imp 19825 89
all 19826
imp 19827 89
* 598 142
+ 19829 1
= 19830 7073
imp 19831 89
all 19832
imp 19833 89
+ 2819 1065
+ 7073 19835
= 19836 161
spec 19832 19835 2407
+ 1300 64
+ 19829 19839
= 19840 2823
= 1 14053
refl 561
law 19843
subst 19842 561 142 2407 19844
subst 1864 142 561 19845 5136
* 14053 5
+ 1300 19847
+ 19829 19848
* 14053 1
= 19849 19850
= 1 4547
refl 128
law 19853
subst 19852 128 17 2407 19854
subst 935 17 128 19855 4789
= 19849 1
+ 2819 6781
+ 4528 19858
+ 64 19859
* 561 128
* 14053 4547
= 1 19862
= 19862 1
+ 5 450
* 19865 9543
+ 17 598
* 19867 19216
= 19868 1
+ 64 2819
+ 4528 6781
+ 19870 19871
+ 2854 1300
+ 9261 6791
+ 19873 19874
= 19875 1
+ 2819 19871
+ 64 19877
+ 1300 19874
+ 2854 19879
= 19880 14860
+ 1300 14131
+ 9261 16120
= 19882 19883
spec 17109 4528 17110
spec 19884 6781 19885
refl 19878
law 19887
subst 19881 19877 19859 19886 19888
+ 19873 1
= 19890 19315
spec 14970 2819 14971
spec 19891 19871 19892
subst 19876 19878 19860 19889 19893
* 5 9543
* 450 9543
+ 19895 19896
* 17 19216
* 598 19216
+ 19898 19899
= 19900 1
+ 19870 19896
+ 19873 19899
= 19903 19890
= 19899 1
+ 1032 7073
+ 6936 19829
= 19907 1
+ 4528 7073
+ 9261 19829
= 19910 14131
spec 14696 127 14697
refl 19909
law 19913
subst 19911 7073 6781 19912 19914
+ 1 19829
= 19907 19916
refl 19906
law 19918
subst 19917 1032 4528 14698 19919
subst 19908 19909 19871 19915 19920
* 598 8
+ 6936 2283
= 19922 19923
spec 10291 1 10292
spec 19924 127 19925
subst 19905 19906 19871 19921 19926
refl 19902
law 19928
subst 19904 19896 19871 19927 19929
+ 1 19899
= 19900 19931
= 19898 1
+ 59 2819
+ 69 1300
= 19935 16939
refl 19934
law 19937
subst 19936 59 64 2863 19938
spec 14264 1 14265
spec 72 127 19940
subst 19933 19934 19870 19939 19941
refl 19897
law 19943
subst 19932 19895 19870 19942 19944
subst 19901 19902 19872 19930 19945
* 19867 1
+ 70 2283
= 19947 19948
* 150 1
+ 339 59
= 19950 19951
all 19952
spec 80 5 2407
spec 19953 450 19954
spec 19949 9543 19955
subst 19869 19897 19872 19946 19956
subst 19869 19872 19860 19894 19957
* 19865 128
* 19867 4547
= 19960 19947
refl 19959
law 19962
subst 19961 128 9543 19293 19963
* 1 4547
= 19862 19965
spec 9615 5 9616
refl 19861
law 19968
subst 19966 561 19865 19967 19969
subst 19864 19959 19866 19964 19970
subst 19864 19866 19860 19958 19971
subst 19863 19861 19860 19972 19969
+ 4528 2819
+ 64 19974
+ 6781 19975
+ 9261 1300
+ 2854 19977
+ 6791 19978
= 19979 1
+ 6781 19974
+ 64 19981
+ 6791 19977
+ 2854 19983
= 19984 14860
= 19983 1
+ 6781 2819
+ 4528 19987
+ 6791 1300
+ 9261 19989
= 19990 14131
+ 6791 1
+ 1 6791
= 19992 19993
spec 15 6781 2407
spec 19994 2819 19995
refl 19988
law 19997
subst 19991 19987 19858 19996 19998
+ 6791 14131
+ 9261 19992
= 20000 20001
+ 6887 8
+ 6887 1
+ 5 20004
= 20003 20005
all 20006
spec 34 6781 2407
spec 20007 4528 20008
spec 20002 2819 20009
subst 19986 19988 19859 19999 20010
refl 19982
law 20012
subst 19985 19981 19859 20011 20013
+ 6791 14860
+ 2854 19992
= 20015 20016
spec 20007 64 20008
spec 20017 19974 20018
subst 19980 19982 19860 20014 20019
* 561 1
+ 2819 20021
+ 6781 20022
+ 6791 19848
= 20024 19992
= 19848 1
+ 64 4528
+ 2819 20027
+ 2854 9261
+ 1300 20029
= 20030 1
+ 2819 4528
+ 64 20032
+ 1300 9261
+ 2854 20034
= 20035 14860
spec 16940 4528 16941
refl 20033
law 20038
subst 20036 20032 19974 20037 20039
spec 19316 4528 19317
subst 20031 20033 19975 20040 20041
= 19848 16120
= 19847 1
* 19865 1
* 19867 5
= 20046 1
+ 59 1032
+ 69 6936
= 20049 1
+ 64 1032
+ 2854 6936
= 20052 14860
refl 20051
law 20054
subst 20053 1032 4528 14698 20055
= 20049 10260
refl 20048
law 20058
subst 20057 59 64 2863 20059
subst 20050 20051 20027 20056 20060
spec 19949 1 19955
subst 20047 20048 20027 20061 20062
= 19847 64
refl 20021
law 20065
subst 20064 561 19865 19967 20066
subst 20044 20045 20027 20063 20067
refl 20022
law 20069
subst 20043 20021 20027 20068 20070
subst 20026 20028 19975 20042 20071
refl 20023
law 20073
subst 20025 20022 19975 20072 20074
+ 1 19848
= 19849 20076
+ 7073 20022
refl 20078
law 20079
subst 20077 7073 6781 19912 20080
subst 19857 20023 19976 20075 20081
subst 19857 19976 19860 20020 20082
subst 19857 19860 19861 19973 20083
subst 19851 128 17 19856 20084
subst 19841 561 142 19846 20085
mp 19837 19838 20086
intro 20087
mp 19834 2407 20088
intro 20089
gen 20090
mp 131 2407 20091
intro 20092
dne 20093
mp 19828 2407 20094
intro 20095
gen 20096
mp 146 2407 20097
intro 20098
dne 20099
intro 20100
intro 20101
gen 20102
gen 20103
gen 20104
gen 20105
mp 173 19823 20106
intro 20107
+ 1689 1
= 20109 148
imp 20110 89
all 20111
imp 20112 89
+ 1788 1
= 20114 1689
imp 20115 89
all 20116
imp 20117 89
+ 1689 8
= 20119 148
spec 20116 8 2407
+ 1788 18
= 20122 9543
+ 14053 1
= 20122 20124
= 20122 1
+ 5 4508
+ 1 20127
+ 561 128
+ 14053 4547
= 1 20130
= 20130 1
+ 19865 9543
+ 19867 19216
= 20134 1
+ 1 4508
+ 5 20136
spec 32 4508 14492
+ 450 9543
+ 5 20139
+ 598 19216
+ 17 20141
= 20142 25
= 20141 1
+ 1 1689
+ 5 1788
= 20146 8
spec 9615 127 9616
refl 20145
law 20149
subst 20147 1689 4508 20148 20150
+ 605 8
+ 5 2319
= 20152 20153
all 20154
spec 34 450 2407
spec 20155 1 20156
spec 9500 127 20157
subst 20144 20145 20136 20151 20158
refl 20140
law 20160
subst 20143 20139 20136 20159 20161
+ 19867 1
+ 17 1542
= 20163 20164
spec 4409 450 4410
spec 20165 9543 20166
subst 20135 20140 20137 20162 20167
subst 20135 20137 20128 20138 20168
+ 19865 128
+ 19867 4547
= 20171 20163
refl 20170
law 20173
subst 20172 128 9543 19293 20174
+ 1 4547
= 20130 20176
refl 20129
law 20178
subst 20177 561 19865 19967 20179
subst 20132 20170 20133 20175 20180
subst 20132 20133 20128 20169 20181
subst 20131 20129 20128 20182 20179
+ 4508 13
+ 142 598
+ 20185 9953
= 20186 1
+ 1 19865
+ 127 20188
+ 5 19867
+ 142 20190
= 20191 1
+ 127 19865
+ 1 20193
+ 142 19867
+ 5 20195
= 20196 8
+ 142 25
= 20198 4406
spec 4458 5 4459
spec 20199 450 20200
refl 20194
law 20202
subst 20197 20193 20127 20201 20203
spec 4588 19865 14635
subst 20192 20194 20128 20204 20205
+ 450 13
+ 127 20207
+ 598 9953
+ 142 20209
= 20210 143
= 20209 1
+ 1 561
+ 5 14053
= 20214 8
refl 20213
law 20216
subst 20215 561 19865 19967 20217
spec 9500 5 20157
subst 20212 20213 20188 20218 20219
refl 20208
law 20221
subst 20211 20207 20188 20220 20222
+ 20185 1
+ 142 1542
= 20224 20225
= 10018 4455
all 20227
spec 23 127 2407
spec 20228 450 20229
spec 20226 13 20230
subst 20187 20208 20189 20223 20231
subst 20187 20189 20128 20206 20232
+ 4508 8
+ 20185 18
= 20235 20224
refl 20234
law 20237
subst 20236 8 13 9975 20238
+ 1 18
= 20122 20240
refl 20119
law 20242
subst 20241 1689 4508 20148 20243
subst 20126 20234 20184 20239 20244
subst 20126 20184 20128 20233 20245
subst 20126 20128 20129 20183 20246
subst 20125 128 17 19856 20247
subst 20123 561 142 19846 20248
mp 20120 20121 20249
intro 20250
mp 20118 2407 20251
intro 20252
gen 20253
mp 131 2407 20254
intro 20255
dne 20256
mp 20113 2407 20257
intro 20258
gen 20259
mp 146 2407 20260
intro 20261
dne 20262
intro 20263
intro 20264
gen 20265
gen 20266
gen 20267
gen 20268
mp 160 20108 20269
intro 20270
= 4586 17
spec 8349 8 2407
+ 450 18
= 20274 1
= 20274 13
= 1 2324
subst 20277 4547 127 2407 11892
refl 127
law 20279
subst 2103 127 4547 20278 20280
+ 1 19216
+ 2324 5
= 1 20283
= 20283 1
+ 12054 5
= 20286 1
+ 5 4398
spec 32 142 14492
+ 17 561
= 20290 25
spec 4597 1 4598
refl 4587
law 20293
subst 20291 143 4398 20292 20294
+ 12054 1
+ 17 1875
= 20296 20297
spec 4409 142 4410
spec 20298 1 20299
subst 20287 4587 20288 20295 20300
subst 20287 20288 20282 20289 20301
= 20283 13
spec 4597 5 4598
refl 4606
law 20305
subst 20303 4547 19216 20304 20306
subst 20285 19797 20282 20302 20307
subst 20284 4606 20282 20308 20306
+ 142 13
+ 450 9953
= 20311 1
+ 5 2324
= 20313 8
refl 20176
law 20315
subst 20314 4547 19216 20304 20316
spec 9501 1 9502
spec 4457 5 20318
subst 20312 20176 20282 20317 20319
= 20274 1875
refl 4586
law 20322
subst 20321 8 13 9975 20323
subst 20275 20310 20282 20320 20324
subst 20275 20282 4606 20309 20325
subst 20276 4547 127 20281 20326
subst 20275 128 17 19856 20327
mp 20272 20273 20328
intro 20329
mp 8351 2407 20330
intro 20331
gen 20332
mp 131 2407 20333
intro 20334
dne 20335
mp 1886 2407 20336
intro 20337
gen 20338
mp 131 2407 20339
intro 20340
dne 20341
intro 20342
intro 20343
gen 20344
gen 20345
gen 20346
mp 141 20271 20347
intro 20348
= 4472 1
spec 121 0 2407
= 4196 1
subst 20352 5 1 2407 4477
mp 20350 20351 20353
intro 20354
intro 20355
gen 20356
gen 20357
mp 126 20349 20358
intro 20359
= 16679 208
spec 115 51 2407
= 1 6
subst 20363 208 317 16698 19607
subst 16683 317 208 20364 16681
mp 20361 20362 20365
intro 20366
gen 20367
mp 118 20360 20368
intro 20369
spec 110 1 2407
mp 3 20371 8048
intro 20372
gen 20373
mp 113 20370 20374
intro 20375
= 16684 1
spec 105 0 2407
mp 20377 20378 16688
intro 20379
gen 20380
mp 108 20376 20381
intro 20382
* 1 0
= 20384 0
spec 100 0 2407
mul0 1
law 20387
mp 20385 20386 20388
intro 20389
gen 20390
mp 103 20383 20391
intro 20392
spec 95 1 2407
mp 56 20394 4561
intro 20395
gen 20396
mp 98 20393 20397
intro 20398
spec 90 51 2407
mp 53 20400 4665
intro 20401
gen 20402
mp 93 20399 20403
intro 20404
* 69 208
* 17 236
= 20406 20407
imp 84 20408
all 20409
* 59 0
* 5 20384
= 20411 20412
ind 84
* 69 0
= 20415 1
= 6606 70
= 1 8609
refl 20384
law 20419
subst 20418 20384 0 20388 20420
refl 8609
law 20422
subst 20417 0 20384 20421 20423
= 1 6606
mul0 5
law 20426
subst 20425 8609 0 20427 20423
subst 6583 8609 20412 20424 20428
mul0 59
law 20430
subst 20416 0 20412 20429 20431
mp 20413 20414 20432
* 434 6
= 20434 1
+ 82 69
* 434 5
+ 20437 434
= 20438 1
+ 83 69
+ 17350 434
= 20441 1
+ 59 5
* 17 20443
+ 69 17
* 127 20445
= 20446 339
= 1 19190
mulS 5 1
law 20449
refl 236
law 20451
subst 20448 236 20443 20450 20452
refl 20444
law 20454
subst 20447 20443 236 20453 20455
= 1 20446
* 127 920
+ 17350 339
= 20458 20459
spec 15035 59 15036
spec 20460 5 20461
subst 20457 20444 20440 20462 20455
subst 20442 20444 20407 20456 20463
= 20438 16464
refl 20436
law 20466
subst 20465 82 83 2407 20467
subst 20439 20440 20407 20464 20468
mulS 69 1
law 20470
subst 20435 20436 20407 20469 20471
intro 20472
gen 20473
mp 20410 20433 20474
gen 20475
gen 20476
mp 87 20405 20477
intro 20478
* 1880 5
= 20480 1
* 1 18
* 5 1880
= 20483 1
+ 2845 64
+ 2819 2854
= 20486 1
+ 70 64
+ 163 2854
= 20489 6551
spec 66 1 2407
spec 65 5 20491
refl 20488
law 20493
subst 20490 64 59 20492 20494
= 20486 19269
spec 65 17 20491
refl 20485
law 20498
subst 20496 2845 70 20497 20499
subst 20487 20488 77 20495 20500
spec 4656 5 4658
subst 20484 20485 77 20501 20502
* 1880 1
* 1 1880
= 20504 20505
spec 66 18 2407
spec 20506 1 20507
subst 20481 20482 77 20503 20508
gen 20509
gen 20510
gen 20511
mp 81 20479 20512
intro 20513
* 17 19394
+ 69 235
= 20515 20516
imp 72 20517
all 20518
* 5 16684
+ 59 8609
= 20520 20521
ind 72
* 17 4472
= 20524 1
= 69 1
+ 59 0
+ 69 0
= 20528 920
refl 20527
law 20530
subst 20529 0 8609 20428 20531
= 1 20528
add0 59
law 20534
subst 20533 20527 59 20535 20531
subst 20526 20527 20521 20532 20536
= 20524 70
refl 20520
law 20539
subst 20538 16684 1 16688 20540
subst 20525 59 20521 20537 20541
mp 20522 20523 20542
* 127 19409
= 20544 1
* 17 9
* 127 19407
= 20547 1
+ 68 17
* 127 18
+ 20550 127
= 20551 1
+ 71 17
+ 434 163
+ 20554 127
= 20555 1
+ 70 17
+ 69 20557
+ 163 127
+ 434 20559
= 20560 1128
mulS 17 1
law 20562
subst 19111 235 20557 20563 19113
refl 20558
law 20565
subst 20561 20557 235 20564 20566
+ 20554 1
+ 434 6551
= 20568 20569
+ 8100 1
+ 1159 8
= 20571 20572
all 20573
spec 23 69 2407
spec 20574 70 20575
spec 20570 17 20576
subst 20556 20558 20516 20567 20577
= 20551 9543
refl 20549
law 20580
subst 20579 68 71 2407 20581
subst 20552 20553 20516 20578 20582
mulS 17 8
law 20584
subst 20548 20549 20516 20583 20585
= 20544 339
refl 20515
law 20588
subst 20587 19394 9 19412 20589
subst 20545 20546 20516 20586 20590
intro 20591
gen 20592
mp 20519 20543 20593
gen 20594
gen 20595
mp 75 20514 20596
intro 20597
= 236 18203
imp 65 20599
all 20600
= 20384 48
ind 65
= 8609 1
subst 6536 48 0 6534 6538
subst 20604 0 48 20605 20388
mp 20602 20603 20606
= 19190 1
= 20445 1
+ 64 5
= 1 11239
spec 62 1 2407
spec 61 5 20612
refl 18203
law 20614
subst 20611 18203 20610 20613 20615
= 20445 42
refl 20443
law 20618
subst 20617 59 64 2407 20619
subst 20609 20610 18203 20616 20620
subst 20608 20443 18203 20621 20450
intro 20622
gen 20623
mp 20601 20607 20624
gen 20625
mp 67 20598 20626
intro 20627
* 6 208
+ 236 208
= 20629 20630
imp 61 20631
all 20632
+ 20384 0
= 18321 20634
ind 61
= 18325 1
+ 8609 0
= 1 20638
add0 20384
law 20640
refl 20634
law 20642
subst 20639 20634 20384 20641 20643
subst 6583 20384 20634 20644 20421
subst 20637 0 20634 20645 18329
mp 20635 20636 20646
* 183 6
= 20648 1
+ 282 183
= 20650 1
+ 60 6
+ 69 5
+ 20653 183
= 20654 1
+ 60 5
s 20656
+ 20653 17
s 20658
= 20659 1
+ 20443 1
s 20661
+ 20445 5
s 20663
= 20664 1
+ 20443 208
+ 20445 6
= 20667 19632
refl 20666
law 20669
subst 20668 20443 236 20453 20670
= 1 20667
addS 20443 1
law 20673
subst 20672 20666 20662 20674 20670
subst 20665 20666 20630 20671 20675
= 20659 208
+ 20653 1
+ 920 5
= 20678 20679
+ 531 1
+ 1128 5
= 20681 20682
all 20683
spec 29 59 2407
spec 20684 1 20685
spec 20680 5 20686
refl 20657
law 20688
subst 20677 20656 20661 20687 20689
subst 20660 20662 20630 20676 20690
addS 60 5
law 20692
subst 20655 20657 20630 20691 20693
= 20650 19636
subst 20695 58 60 2407 18449
subst 20651 20652 20630 20694 20696
mulS 6 1
law 20698
subst 20649 18447 20630 20697 20699
intro 20700
gen 20701
mp 20633 20647 20702
gen 20703
mp 63 20628 20704
intro 20705
* 51 208
= 20707 208
imp 56 20708
all 20709
* 51 0
= 20711 0
ind 56
mul0 51
law 20714
mp 20712 20713 20715
* 51 6
= 20717 1
+ 55 51
+ 248 51
= 20720 1
+ 55 0
s 20722
+ 248 0
s 20724
= 20725 1
s 55
= 249 208
refl 20727
law 20729
subst 20728 55 1 2407 20730
= 20725 208
add0 55
law 20733
refl 20723
law 20735
subst 20732 20722 55 20734 20736
subst 20726 20727 208 20731 20737
addS 55 0
law 20739
subst 20721 20723 208 20738 20740
mulS 51 1
law 20742
subst 20718 20719 208 20741 20743
intro 20744
gen 20745
mp 20710 20716 20746
mp 57 20706 20747
intro 20748
= 4647 1
+ 20384 1
+ 8609 5
= 20752 1
= 20752 13
refl 20751
law 20755
subst 20754 20384 0 20388 20756
subst 20753 2 1 8048 20757
mulS 1 0
law 20759
subst 20750 20751 1 20758 20760
gen 20761
mp 54 20749 20762
intro 20763
* 0 208
= 20765 0
imp 49 20766
all 20767
* 0 0
= 20769 0
ind 49
mul0 0
law 20772
mp 20770 20771 20773
* 0 6
= 20775 1
+ 48 0
+ 6535 0
= 20778 1
add0 48
law 20780
subst 20779 48 0 2407 20781
mulS 0 1
law 20783
subst 20776 20777 0 20782 20784
intro 20785
gen 20786
mp 20768 20774 20787
mp 50 20764 20788
intro 20789
= 128 25
imp 20791 5481
= 143 8
imp 20793 8119
all 20794
spec 40 17 2407
spec 20795 5 20796
spec 20792 1 20797
= 150 1
= 4373 1
spec 14 5 16680
subst 20800 13 8 20801 2407
subst 20799 42 8 20802 9546
mp 36 20798 20803
intro 20804
gen 20805
gen 20806
gen 20807
mp 47 20790 20808
intro 20809
+ 17 208
= 20811 19394
imp 20812 37
imp 38 20813
all 20814
= 4472 16684
imp 20816 119
ind 38
subst 20352 16684 1 16688 2407
subst 1175 4472 1 20819 19648
intro 20820
mp 20817 20818 20821
= 19681 9
inj 25 8
law 20824
= 4369 1
subst 20826 19394 9 19412 2407
= 1 4369
addS 17 1
law 20829
refl 20811
law 20831
subst 20828 20811 19681 20830 20832
subst 19683 20811 9 20827 20833
mp 20823 20825 20834
mp 36 2407 20835
intro 20836
intro 20837
gen 20838
mp 20815 20822 20839
gen 20840
gen 20841
mp 41 20810 20842
intro 20843
+ 127 18
= 20845 1
+ 1880 5
= 20847 1
+ 9953 1
+ 10068 1
= 20850 14887
spec 4409 17 4410
spec 20851 1 20852
= 20847 13
spec 9544 5 9545
refl 19
law 20856
subst 20854 18 9953 20855 20857
subst 20848 20849 31 20853 20858
= 1 20847
+ 1880 1
= 20861 14886
spec 4608 5 4609
spec 20862 1 20863
subst 20860 19 20 20864 20857
subst 20846 19 31 20859 20865
gen 20866
gen 20867
gen 20868
mp 35 20844 20869
intro 20870
+ 17 13
+ 150 17
= 1 20873
spec 4608 1 4609
spec 4408 5 20875
refl 26
law 20877
subst 20874 26 20872 20876 20878
= 20845 128
refl 20
law 20881
subst 20880 8 13 9975 20882
subst 20846 20872 26 20879 20883
subst 20848 20 26 20884 20864
gen 20885
gen 20886
gen 20887
mp 30 20871 20888
intro 20889
+ 18 208
+ 17 19394
= 20891 20892
imp 21 20893
all 20894
+ 8 0
+ 5 16684
= 20896 20897
ind 21
+ 18 0
= 20900 1
= 18 25
= 1 4472
refl 16684
law 20904
subst 20903 16684 1 16688 20905
refl 8
law 20907
subst 20902 1 16684 20906 20908
add0 8
law 20910
subst 20901 8 20897 20909 20911
mp 20898 20899 20912
+ 1880 6
= 20914 1
s 19
s 20847
= 20917 1
s 20
s 20845
= 20920 1
+ 17 9
+ 127 19407
= 20923 128
refl 20922
law 20925
subst 20924 9 19394 19415 20926
= 1 20923
addS 17 8
law 20929
subst 20928 20922 20919 20930 20926
subst 20921 20922 20892 20927 20931
= 20917 208
refl 20916
law 20934
subst 20933 19 20 2407 20935
subst 20918 20919 20892 20932 20936
addS 18 1
law 20938
subst 20915 20916 20892 20937 20939
intro 20940
gen 20941
mp 20895 20913 20942
gen 20943
gen 20944
mp 24 20890 20945
intro 20946
= 19394 16647
imp 14 20948
all 20949
= 16684 2
ind 14
= 1 10008
refl 2
law 20954
subst 20953 2 1 8048 20955
subst 20350 1 2 20956 16688
mp 20951 20952 20957
s 13
= 1 16650
spec 11 1 2407
spec 10 5 20961
subst 20960 16647 20959 20962 16700
= 19407 208
refl 9
law 20965
subst 20964 8 13 2407 20966
subst 19408 20959 16647 20963 20967
subst 19644 9 16647 20968 19412
intro 20969
gen 20970
mp 20950 20958 20971
gen 20972
mp 16 20947 20973
intro 20974
+ 6 208
s 19394
= 20976 20977
imp 10 20978
all 20979
+ 208 0
= 20981 16685
ind 10
+ 6 0
= 20984 1
subst 19585 1 16684 20906 19607
add0 208
law 20987
subst 20985 208 16685 20986 20988
mp 20982 20983 20989
+ 183 6
= 20991 1
s 7
s 16653
= 20994 1
s 9
s 19407
= 20997 208
refl 20996
law 20999
subst 20998 9 19394 19415 21000
= 20994 208
refl 20993
law 21003
subst 21002 7 9 2407 21004
subst 20995 20996 20977 21001 21005
addS 6 1
law 21007
subst 20992 20993 20977 21006 21008
intro 21009
gen 21010
mp 20980 20990 21011
gen 21012
mp 12 20975 21013
intro 21014
+ 0 208
= 21016 208
imp 3 21017
all 21018
+ 0 0
= 21020 0
ind 3
add0 0
law 21023
mp 21021 21022 21024
+ 0 6
= 21026 1
s 2
s 10008
= 21029 208
refl 21028
law 21031
subst 21030 2 1 2407 21032
addS 0 1
law 21034
subst 21027 21028 208 21033 21035
intro 21036
gen 21037
mp 21019 21025 21038
mp 4 21015 21039"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = (n1 + n2)) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n1 + n2)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n1 + n2)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n0 + n3) = (n1 + n2))) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n1 + n2))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n1 + n2)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n0 * n4) = n3))))))))))) :=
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
