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
* 1 5
s 26
= 4 27
imp 28 7
all 29
imp 30 7
* 3 27
+ 32 1
= 12 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 39 7
s 12
+ 41 3
v n7
= 42 43
imp 44 7
all 45
imp 46 7
s 5
+ 48 3
v n3
* 41 50
s 51
= 49 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 5
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
* 41 5
s 67
+ 68 3
s 41
* 70 50
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 67
= 57 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 66 85
imp 47 86
all 87
all 88
s 50
+ 90 3
v n5
s 92
* 93 5
s 94
= 91 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 50
= 12 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 89 109
imp 110 7
imp 111 7
imp 40 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
* 12 3
= 121 5
imp 122 7
all 123
imp 124 7
imp 120 125
all 126
+ 5 3
= 128 12
imp 129 7
all 130
imp 131 7
imp 127 132
imp 132 127
imp 134 7
imp 133 135
imp 136 7
imp 25 137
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
= 70 5
imp 905 89
all 906
imp 907 89
imp 207 123
imp 908 909
all 910
all 911
= 48 5
imp 913 89
all 914
imp 915 89
imp 916 206
all 917
imp 369 119
imp 908 919
all 920
all 921
= 59 51
imp 923 89
all 924
imp 925 89
= 1 51
imp 926 927
all 928
= 247 5
imp 930 89
all 931
imp 932 89
imp 927 89
= 1 5
imp 934 935
imp 369 936
all 937
imp 938 89
imp 933 939
imp 940 89
imp 926 89
imp 941 942
all 943
= 751 249
imp 945 89
all 946
imp 947 89
+ 254 127
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 948 954
imp 955 89
imp 956 89
imp 304 957
imp 958 89
imp 959 89
imp 262 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 927
all 969
= 751 872
imp 971 89
all 972
imp 973 89
+ 877 127
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 866 983
imp 984 89
imp 985 89
imp 262 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 184 605
imp 995 89
all 996
imp 997 89
imp 998 301
all 999
all 1000
* 649 5
s 1002
= 751 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 127
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 89
imp 1001 1017
imp 1018 89
imp 1019 89
imp 262 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
* 183 1
= 5 1029
imp 1030 89
imp 1028 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 994 1036
all 1037
all 1038
imp 231 89
all 1040
imp 1041 89
imp 1042 206
all 1043
imp 369 369
imp 102 1045
all 1046
imp 1047 89
imp 92 1048
imp 1049 89
imp 1050 89
imp 102 1051
imp 1052 89
all 1053
+ 69 1
= 1055 127
imp 1056 89
imp 509 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 330 1065
all 1066
all 1067
= 17 0
= 1 127
imp 1069 1070
+ 339 5
= 1072 142
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 509 1077
imp 1078 89
imp 579 1079
imp 1080 89
imp 1071 1081
imp 1082 89
imp 1059 1083
all 1084
all 1085
all 1086
all 1087
= 5 0
= 1 17
imp 1089 1090
+ 70 5
= 1092 127
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 465 1097
imp 1098 89
imp 326 1099
imp 1100 89
imp 1091 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
all 1106
all 1107
imp 502 369
imp 583 1109
all 1110
imp 1111 89
imp 369 1112
imp 1113 89
imp 1114 89
imp 502 1115
imp 1116 89
imp 583 369
imp 502 1118
all 1119
imp 1120 89
imp 502 1121
imp 1122 89
imp 1123 89
imp 369 1124
imp 1125 89
imp 1117 1126
all 1127
all 1128
all 1129
= 339 18
imp 1131 89
all 1132
imp 1133 89
= 339 5
imp 1135 89
all 1136
imp 1137 89
imp 1134 1138
imp 343 1139
all 1140
all 1141
all 1142
imp 1134 343
imp 1138 1144
all 1145
all 1146
all 1147
+ 17 163
+ 0 339
= 1149 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 908
all 1158
all 1159
* 450 5
+ 142 1161
* 450 1
+ 127 1163
= 1162 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
+ 127 1161
+ 17 1163
= 1172 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 1162 1173
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1180 1187
imp 1171 1188
all 1189
all 1190
all 1191
all 1192
* 142 5
+ 127 1194
* 142 1
+ 17 1196
= 1195 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
+ 17 1194
+ 127 1196
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1204 1213
all 1214
all 1215
all 1216
= 1196 127
imp 1218 89
all 1219
imp 1220 89
imp 1204 1180
imp 1221 1222
all 1223
all 1224
all 1225
all 1226
imp 908 1157
all 1228
all 1229
imp 454 369
imp 583 1231
all 1232
imp 1233 89
imp 583 1234
imp 1235 89
imp 1236 89
imp 502 1237
imp 1238 89
imp 502 1231
all 1240
imp 1241 89
imp 583 1242
imp 1243 89
imp 1244 89
imp 369 1245
imp 1246 89
imp 1239 1247
imp 1171 1248
all 1249
all 1250
all 1251
all 1252
imp 1069 1089
= 7 142
imp 1255 89
all 1256
imp 1257 89
+ 434 1
= 1259 142
imp 1260 89
imp 1258 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 579 1266
imp 1267 89
imp 1254 1268
imp 1269 89
imp 1059 1270
all 1271
all 1272
all 1273
all 1274
imp 1089 206
imp 326 1062
imp 1277 89
imp 1276 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
all 1283
all 1284
= 751 450
imp 1286 89
all 1287
imp 1288 89
* 142 127
+ 1290 17
= 1291 450
imp 1292 89
imp 1289 1293
imp 1294 89
= 7 450
imp 1296 89
all 1297
imp 1298 89
+ 1194 1
= 1300 450
imp 1301 89
imp 1299 1302
imp 1303 89
= 127 5
= 17 1
imp 1306 89
imp 1305 1307
imp 1308 89
imp 1304 1309
imp 1295 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
imp 1083 1059
imp 1270 1318
imp 579 1319
all 1320
all 1321
all 1322
all 1323
imp 1083 1056
imp 1270 1325
all 1326
all 1327
all 1328
all 1329
+ 142 339
= 1149 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1103 1338
all 1339
all 1340
all 1341
= 127 0
= 5 17
imp 1343 1344
= 184 142
imp 1346 89
all 1347
imp 1348 89
+ 1196 17
= 1350 127
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 445 1357
imp 1358 89
imp 1345 1359
imp 1360 89
imp 454 1118
all 1362
imp 1363 89
imp 502 1364
imp 1365 89
imp 1366 89
imp 583 1367
imp 1368 89
imp 1247 1369
imp 1361 1370
all 1371
all 1372
all 1373
all 1374
imp 1117 89
all 1376
imp 1377 89
imp 461 1378
all 1379
all 1380
all 1381
all 1378
all 1383
imp 908 1138
imp 343 1385
all 1386
all 1387
all 1388
* 434 1
= 1390 163
imp 1391 89
all 1392
imp 1393 89
imp 908 1394
all 1395
all 1396
all 1397
imp 1069 89
imp 1394 908
imp 1399 1400
all 1401
all 1402
all 1403
= 339 450
imp 1405 89
all 1406
imp 1407 89
= 339 142
imp 1409 89
all 1410
imp 1411 89
= 59 598
imp 1413 89
all 1414
imp 1415 89
imp 454 583
imp 1416 1417
all 1418
imp 1419 89
imp 1412 1420
imp 1421 89
imp 1422 89
imp 1408 1423
imp 1424 89
* 17 450
= 59 1426
imp 1427 89
all 1428
imp 1429 89
* 17 142
= 59 1431
imp 1432 89
all 1433
imp 1434 89
* 17 127
= 59 1436
imp 1437 89
all 1438
imp 1439 89
imp 1435 1440
imp 1430 1441
imp 1425 1442
all 1443
all 1444
all 1445
all 1446
all 1447
imp 119 908
all 1449
all 1450
imp 369 927
imp 502 1452
all 1453
= 55 17
imp 1455 89
all 1456
imp 1457 89
imp 369 926
imp 502 1459
all 1460
imp 1461 89
imp 97 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1454 1467
all 1468
all 1469
imp 502 927
imp 369 1471
all 1472
= 59 434
imp 1474 89
all 1475
imp 1476 89
imp 1477 502
imp 502 1477
imp 1479 89
imp 1478 1480
imp 1481 89
imp 1473 1482
all 1483
all 1484
all 1485
imp 583 927
imp 369 1487
all 1488
imp 1477 369
imp 369 1477
imp 1491 89
imp 1490 1492
imp 1493 89
imp 1489 1494
all 1495
all 1496
all 1497
imp 1138 132
imp 858 1499
all 1500
all 1501
imp 941 1502
all 1503
imp 858 908
imp 326 1505
all 1506
all 1507
= 648 1003
imp 1509 89
all 1510
imp 1511 89
+ 1008 142
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1001 1521
imp 1522 89
imp 1523 89
imp 262 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1028 119
imp 1532 1533
all 1534
all 1535
all 1536
+ 776 598
= 184 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 301
all 1543
all 1544
+ 598 142
s 1546
* 1547 5
s 1548
= 751 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 127
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
imp 1562 89
imp 1545 1563
imp 1564 89
imp 1565 89
imp 262 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 1138
all 1575
all 1576
imp 858 1577
all 1578
all 1579
= 184 776
imp 1581 89
all 1582
imp 1583 89
imp 1584 301
all 1585
all 1586
* 859 5
s 1588
= 648 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 142
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1587 1603
imp 1604 89
imp 1605 89
imp 262 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1028 908
imp 1614 1615
all 1616
all 1617
imp 123 1618
all 1619
all 1620
imp 858 1138
all 1622
imp 123 1623
imp 326 1624
all 1625
all 1626
all 1615
imp 219 1628
imp 1628 219
hyp
imp 1028 89
all 1632
spec 903 5 1631
= 751 1589
imp 1635 89
all 1636
imp 1637 89
+ 1594 127
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1587 1647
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
= 128 142
imp 1659 89
all 1660
imp 1661 89
imp 1138 1662
imp 1658 1663
= 1196 5
imp 1665 89
all 1666
imp 1667 89
= 143 17
imp 1669 89
all 1670
imp 1671 89
imp 1668 1672
imp 858 1673
all 1674
= 247 17
imp 1676 89
all 1677
imp 1678 89
imp 934 1090
imp 502 1680
all 1681
imp 1682 89
imp 1679 1683
imp 1684 89
spec 1503 5 1631
mp 1685 1686 1631
spec 1675 17 1687
spec 1664 1 1688
mp 1028 1689 1631
imp 1658 1138
spec 1691 1 1631
mp 1028 1692 1631
mp 908 1690 1693
mp 461 1631 1694
intro 1695
gen 1696
mp 1633 1634 1697
intro 1698
dne 1699
intro 1700
mp 1630 1631 1701
imp 858 1668
all 1703
imp 136 1704
imp 579 1705
spec 1626 5 1631
spec 1706 17 1707
= 317 246
imp 1709 89
all 1710
imp 1711 89
imp 933 330
imp 1712 1713
imp 123 330
imp 326 1715
all 1716
spec 140 51 1631
spec 1717 246 1718
spec 1714 5 1719
spec 117 51 1631
mp 1712 1720 1721
mp 1679 1631 1631
intro 1723
intro 1724
mp 1684 1631 1725
intro 1726
dne 1727
mp 1679 1722 1728
mp 326 1708 1729
mp 461 1730 1631
spec 1691 1 1731
mp 1028 1732 1631
intro 1733
gen 1734
intro 1735
mp 1629 1702 1736
intro 1737
intro 1738
gen 1739
gen 1740
intro 1741
imp 1658 89
all 1743
spec 903 17 1631
= 1196 17
imp 1746 89
all 1747
imp 1748 89
= 1163 17
imp 1750 89
all 1751
imp 1752 89
= 1163 5
imp 1754 89
all 1755
imp 1756 89
imp 908 1757
imp 1753 1758
* 598 1
= 1760 17
imp 1761 89
all 1762
imp 1763 89
= 1760 5
imp 1765 89
all 1766
imp 1767 89
imp 908 1768
imp 1764 1769
all 1770
spec 1388 127 1631
spec 1771 1 1772
spec 1759 5 1773
= 317 450
imp 1775 89
all 1776
imp 1777 89
= 184 809
imp 1779 89
all 1780
imp 1781 89
imp 1782 301
all 1783
all 1784
s 605
* 1786 5
s 1787
= 751 1788
imp 1789 89
all 1790
imp 1791 89
* 1 1788
+ 1793 127
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1792 1799
imp 1800 89
imp 1801 89
imp 1785 1802
imp 1803 89
imp 1804 89
imp 262 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 1757
imp 1778 1814
spec 1507 127 1631
spec 1815 1 1816
mp 445 1817 1631
mp 1658 1818 1631
mp 1668 1774 1819
= 648 1788
imp 1821 89
all 1822
imp 1823 89
+ 1793 142
= 17 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1824 1830
imp 1831 89
imp 1832 89
imp 1785 1833
imp 1834 89
imp 1835 89
imp 262 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1658 908
imp 1844 1845
v n10
= 184 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 301
all 1852
all 1853
s 776
* 1855 5
s 1856
= 648 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 142
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 1854 1871
imp 1872 89
imp 1873 89
imp 262 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1813 908
imp 1882 1883
all 1884
+ 450 1
= 1886 5
imp 1887 89
all 1888
imp 1889 89
v n11
= 184 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 301
all 1896
all 1897
s 809
* 1899 5
s 1900
= 648 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 142
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 89
imp 1898 1915
imp 1916 89
imp 1917 89
imp 262 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 1615
all 1927
all 1928
imp 1890 1929
spec 1620 127 1631
spec 1930 17 1931
mp 147 1932 1631
spec 1885 1 1933
spec 1846 5 1934
mp 1658 1935 1631
mp 1532 1936 1631
mp 369 1820 1937
mp 1749 1631 1938
intro 1939
gen 1940
mp 1744 1745 1941
intro 1942
dne 1943
intro 1944
gen 1945
intro 1946
intro 1947
gen 1948
gen 1949
mp 1627 1742 1950
intro 1951
+ 809 450
= 184 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 301
all 1958
all 1959
+ 605 127
s 1961
* 1962 5
s 1963
= 648 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 142
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1977 89
imp 1960 1978
imp 1979 89
imp 1980 89
imp 262 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
+ 1847 598
= 184 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 301
all 1995
all 1996
+ 776 142
s 1998
* 1999 5
s 2000
= 751 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 127
= 17 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
imp 2014 89
imp 1997 2015
imp 2016 89
imp 2017 89
imp 262 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 1668
+ 1891 598
= 184 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 301
all 2033
all 2034
+ 809 142
s 2036
* 2037 5
s 2038
= 751 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 127
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
imp 2052 89
imp 2035 2053
imp 2054 89
imp 2055 89
imp 262 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1757
all 2065
+ 649 1
= 2067 1788
imp 2068 89
all 2069
imp 2070 89
+ 1793 450
= 17 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
imp 2079 89
imp 1785 2080
imp 2081 89
imp 2082 89
imp 262 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
= 751 1857
imp 2092 89
all 2093
imp 2094 89
+ 1862 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1854 2104
imp 2105 89
imp 2106 89
imp 262 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
v n12
+ 2116 598
= 184 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 301
all 2122
all 2123
+ 1847 142
s 2125
* 2126 5
s 2127
= 751 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 127
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 2124 2142
imp 2143 89
imp 2144 89
imp 262 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 1138
all 2154
all 2155
imp 2115 2156
spec 1579 142 1631
spec 2157 17 2158
mp 2091 2159 1631
spec 2066 1 2160
spec 2027 5 2161
imp 597 301
all 2163
all 2164
* 384 5
s 2166
= 2067 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 450
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
imp 2180 89
imp 2165 2181
imp 2182 89
imp 2183 89
imp 262 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 1 561
refl 143
law 2194
subst 2193 143 127 1631 2195
subst 2192 127 143 2196 1631
mp 1989 2162 2197
mp 343 1631 2198
intro 2199
gen 2200
mp 146 1631 2201
intro 2202
dne 2203
intro 2204
intro 2205
gen 2206
gen 2207
intro 2208
gen 2209
gen 2210
mp 1621 1952 2211
intro 2212
+ 776 859
= 184 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 301
all 2219
all 2220
+ 598 647
s 2222
* 2223 5
s 2224
= 751 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 127
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
imp 2221 2239
imp 2240 89
imp 2241 89
imp 262 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1138
all 2251
imp 1576 2252
all 2253
+ 605 0
= 184 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 301
all 2260
all 2261
+ 450 0
s 2263
* 2264 5
s 2265
= 751 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 127
= 17 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
imp 2279 89
imp 2262 2280
imp 2281 89
imp 2282 89
imp 262 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 908
all 2292
ind 1576
imp 1306 1138
spec 1450 5 1631
spec 2295 1 2296
= 2067 1589
imp 2298 89
all 2299
imp 2300 89
+ 1594 450
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 2309 89
imp 1587 2310
imp 2311 89
imp 2312 89
imp 262 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 1658 1306
imp 2321 2322
imp 1813 119
imp 1844 2324
all 2325
spec 1536 17 1631
spec 2326 5 2327
spec 2323 1 2328
mp 1532 2329 1631
= 648 2167
imp 2331 89
all 2332
imp 2333 89
+ 2172 142
= 17 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 2342 89
imp 2165 2343
imp 2344 89
imp 2345 89
imp 262 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
+ 17 0
add0 17
law 2356
subst 2354 2355 17 2357 1631
mp 1028 2330 2358
mp 119 2297 2359
intro 2360
gen 2361
mp 2293 2294 2362
+ 809 605
= 184 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 301
all 2369
all 2370
+ 605 450
s 2372
* 2373 5
s 2374
= 751 2375
imp 2376 89
all 2377
imp 2378 89
* 1 2375
+ 2380 127
= 17 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2379 2386
imp 2387 89
imp 2388 89
imp 2371 2389
imp 2390 89
imp 2391 89
imp 262 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
s 148
* 2401 1
= 5 2402
imp 2403 89
imp 2400 2404
imp 2405 89
imp 2406 89
all 2407
s 1538
= 184 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 301
all 2414
all 2415
s 1547
* 2417 5
s 2418
= 751 2419
imp 2420 89
all 2421
imp 2422 89
* 1 2419
+ 2424 127
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
imp 2432 89
imp 2416 2433
imp 2434 89
imp 2435 89
imp 262 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
s 2364
= 184 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 301
all 2450
all 2451
s 2373
* 2453 5
s 2454
= 751 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 127
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2468 89
imp 2452 2469
imp 2470 89
imp 2471 89
imp 262 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
+ 1847 776
= 184 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 301
all 2486
all 2487
* 2409 5
s 2489
= 751 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 127
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2488 2504
imp 2505 89
imp 2506 89
imp 262 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
+ 450 127
s 2516
* 2517 1
= 5 2518
imp 2519 89
imp 2515 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2480 2525
spec 1038 150 1631
spec 2526 1 2527
+ 127 6
s 150
+ 142 183
= 2531 1
+ 5 127
+ 51 2533
= 1 2401
= 2401 1
+ 2533 51
+ 17 142
+ 2538 51
= 2539 1
+ 51 127
+ 5 2541
+ 17 317
+ 51 25
= 2543 2544
+ 127 8
+ 5 128
= 2546 2547
all 2548
spec 34 5 1631
spec 2549 51 2550
spec 2545 127 2551
+ 127 51
+ 5 2553
+ 142 51
+ 17 2555
= 2556 25
+ 1 142
= 143 2558
spec 15 127 1631
spec 2559 51 2560
refl 2554
law 2562
subst 2557 2553 2541 2561 2563
+ 2538 1
+ 17 143
= 2565 2566
= 174 2546
all 2568
spec 23 5 1631
spec 2569 127 2570
spec 2567 51 2571
subst 2540 2554 2542 2564 2572
subst 2540 2542 2534 2552 2573
s 2533
= 1 2539
+ 2533 0
s 2577
+ 2538 0
s 2579
= 2580 208
add0 2533
law 2582
refl 2578
law 2584
subst 2581 2577 2533 2583 2585
addS 2533 0
law 2587
subst 2540 2578 2575 2586 2588
refl 2537
law 2590
subst 2576 2537 2575 2589 2591
= 2401 208
spec 2559 5 2560
refl 2530
law 2595
subst 2593 150 2533 2594 2596
subst 2536 2575 2537 2592 2597
subst 2536 2537 2534 2574 2598
subst 2535 2530 2534 2599 2596
+ 51 5
+ 127 2601
+ 51 17
+ 142 2603
= 2604 1
+ 51 150
+ 51 148
= 2607 317
refl 2606
law 2609
subst 2608 150 2533 2594 2610
+ 142 317
+ 51 143
= 2612 2613
+ 450 8
+ 5 1886
= 2615 2616
all 2617
spec 34 127 1631
spec 2618 51 2619
spec 2614 5 2620
subst 2605 2606 2534 2611 2621
= 2531 143
= 183 1
+ 5 51
= 25 42
spec 15 5 1631
spec 2626 51 2627
+ 17 51
= 1 2629
= 2629 1
+ 5 0
s 2632
s 2355
= 2634 208
add0 5
law 2636
refl 2633
law 2638
subst 2635 2632 5 2637 2639
addS 5 0
law 2641
subst 2631 2633 6 2640 2642
refl 2625
law 2644
subst 2630 2625 6 2643 2645
subst 2624 2625 2601 2628 2646
refl 2529
law 2648
subst 2623 6 2601 2647 2649
subst 2532 2602 2534 2622 2650
subst 2532 2534 2530 2600 2651
subst 2354 2529 2530 2652 1631
mp 2444 2528 2653
refl 5
law 2655
subst 1090 5 2402 1631 2656
* 1 2401
* 5 2517
= 2659 1
* 1 17
* 1 142
+ 2661 2662
+ 1 2663
* 2517 5
= 1 2665
= 2665 1
+ 51 2538
* 2668 1
+ 127 450
+ 51 2670
* 2671 5
= 2672 1
* 2538 1
+ 55 2674
* 2670 5
+ 248 2676
= 2677 1
+ 1 2674
+ 5 2676
= 2680 8
= 2676 1
+ 70 1196
+ 163 1161
= 2684 1
+ 2661 1196
* 5 127
+ 2687 1161
+ 2687 1
= 2688 2689
* 1 450
= 1163 2691
spec 66 142 1631
spec 2692 1 2693
refl 2686
law 2695
subst 2690 1196 2662 2694 2696
+ 1 1161
= 2684 2698
* 1 127
= 339 2700
spec 66 17 1631
spec 2701 1 2702
refl 2683
law 2704
subst 2699 70 2661 2703 2705
subst 2685 2686 2663 2697 2706
* 2670 1
+ 339 1163
= 2708 2709
+ 142 5
* 2711 1
+ 1196 59
= 2712 2713
all 2714
spec 80 17 1631
spec 2715 142 2716
spec 2710 1 2717
subst 2682 2683 2663 2707 2718
refl 2679
law 2720
subst 2681 2674 2663 2719 2721
+ 1 2676
= 2677 2723
spec 56 1 1631
refl 2675
law 2726
subst 2724 55 1 2725 2727
subst 2678 2679 2664 2722 2728
* 2671 1
+ 55 2708
= 2730 2731
* 2601 1
+ 55 59
= 2733 2734
all 2735
spec 80 51 1631
spec 2736 2538 2737
spec 2732 1 2738
subst 2673 2675 2664 2729 2739
= 2665 64
= 2517 1
+ 2670 51
= 2743 1
+ 51 142
+ 17 2745
+ 127 317
+ 51 128
= 2747 2748
+ 142 8
+ 5 143
= 2750 2751
all 2752
spec 34 17 1631
spec 2753 51 2754
spec 2749 142 2755
+ 450 51
+ 127 2757
= 2758 128
+ 1 450
= 1886 2760
spec 15 142 1631
spec 2761 51 2762
refl 2556
law 2764
subst 2759 2555 2745 2763 2765
+ 2670 1
+ 127 1886
= 2767 2768
+ 2711 1
= 2770 2750
all 2771
spec 23 17 1631
spec 2772 142 2773
spec 2769 51 2774
subst 2744 2556 2746 2766 2775
subst 2744 2746 2668 2756 2776
s 2538
= 1 2743
+ 2670 0
s 2780
= 2781 208
add0 2538
law 2783
refl 2580
law 2785
subst 2782 2579 2538 2784 2786
addS 2538 0
law 2788
subst 2744 2580 2778 2787 2789
refl 2539
law 2791
subst 2779 2539 2778 2790 2792
= 2517 208
spec 2761 17 2762
refl 2401
law 2796
subst 2794 148 2538 2795 2797
subst 2742 2778 2539 2793 2798
subst 2742 2539 2668 2777 2799
refl 2402
law 2801
subst 2741 2401 2668 2800 2802
subst 2667 2669 2664 2740 2803
subst 2666 2402 2664 2804 2802
* 1 2668
* 5 2671
= 2807 1
* 1 2538
+ 52 2809
* 5 51
* 5 2670
+ 2811 2812
= 2813 1
+ 1 2809
+ 5 2812
= 2816 8
* 5 128
+ 2687 59
= 2818 2819
spec 74 1 1631
spec 73 17 2821
spec 2820 142 2822
refl 2815
law 2824
subst 2817 2809 2663 2823 2825
+ 1 2812
= 2813 2827
spec 53 1 1631
refl 2810
law 2830
subst 2828 52 1 2829 2831
subst 2814 2815 2664 2826 2832
* 5 317
+ 2811 59
= 2834 2835
spec 73 51 2821
spec 2836 2538 2837
subst 2808 2810 2664 2833 2838
= 2659 59
refl 2658
law 2841
subst 2840 2401 2668 2800 2842
subst 2660 2806 2664 2839 2843
subst 2660 2664 2402 2805 2844
= 1163 69
imp 2846 89
all 2847
imp 2848 89
imp 1753 2849
= 1760 69
imp 2851 89
all 2852
imp 2853 89
imp 1764 2854
all 2855
spec 350 127 1631
spec 2856 1 2857
spec 2850 2401 2858
imp 2515 1757
spec 2860 1 1631
mp 2400 2861 1631
mp 1668 2859 2862
subst 1757 2658 2402 2845 2863
subst 1757 2402 5 2657 2864
intro 2865
mp 2403 1631 1631
intro 2867
intro 2868
mp 2405 1631 2869
intro 2870
dne 2871
mp 2403 2866 2872
intro 2873
mp 2400 1631 1631
intro 2875
intro 2876
mp 2405 1631 2877
intro 2878
dne 2879
mp 2400 2874 2880
intro 2881
mp 2406 2882 1631
mp 1749 1631 2883
intro 2884
gen 2885
mp 2408 2654 2886
intro 2887
dne 2888
intro 2889
gen 2890
intro 2891
gen 2892
mp 2254 2363 2893
intro 2894
gen 2895
gen 2896
mp 1580 2213 2897
intro 2898
= 184 1786
imp 2900 89
all 2901
imp 2902 89
imp 2903 301
all 2904
all 2905
s 649
* 2907 5
s 2908
= 648 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 142
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
imp 2906 2923
imp 2924 89
imp 2925 89
imp 262 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
= 751 2909
imp 2935 89
all 2936
imp 2937 89
+ 2914 127
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2946 89
imp 2906 2947
imp 2948 89
imp 2949 89
imp 262 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 119
imp 2934 2959
all 2960
all 2961
imp 1536 2962
all 2963
= 648 249
imp 2965 89
all 2966
imp 2967 89
+ 254 142
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 304 2977
imp 2978 89
imp 2979 89
imp 262 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 968 119
imp 2988 2989
all 2990
all 2991
ind 1536
spec 969 1 1631
mp 968 2994 1631
refl 1
law 2996
subst 935 1 51 2995 2997
spec 969 5 1631
mp 2988 2999 1631
subst 1306 51 1 2998 3000
intro 3001
intro 3002
gen 3003
gen 3004
mp 2992 2993 3005
= 17 389
imp 3007 89
imp 1658 3008
imp 3009 89
imp 3010 89
all 3011
= 184 1855
imp 3013 89
all 3014
imp 3015 89
imp 3016 301
all 3017
all 3018
s 859
* 3020 5
s 3021
= 751 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 127
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
imp 3035 89
imp 3019 3036
imp 3037 89
imp 3038 89
imp 262 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
= 5 657
imp 3048 89
imp 1813 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3047 3054
spec 1038 17 1631
spec 3055 5 3056
mp 2934 3057 1631
= 17 657
imp 3059 89
imp 1813 3060
imp 3061 89
imp 3062 89
all 3063
= 648 3022
imp 3065 89
all 3066
imp 3067 89
+ 3027 142
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
imp 3076 89
imp 3019 3077
imp 3078 89
imp 3079 89
imp 262 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 184 1899
imp 3089 89
all 3090
imp 3091 89
imp 3092 301
all 3093
all 3094
s 1786
* 3096 5
s 3097
= 751 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 127
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
imp 3111 89
imp 3095 3112
imp 3113 89
imp 3114 89
imp 262 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
* 649 1
= 5 3124
imp 3125 89
imp 2115 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3123 3131
spec 1038 127 1631
spec 3132 5 3133
mp 3088 3134 1631
= 127 17
= 142 1
* 649 17
= 3138 1
mp 3059 1631 1631
intro 3140
intro 3141
mp 3061 1631 3142
intro 3143
dne 3144
refl 17
law 3146
subst 1070 17 657 3145 3147
= 3138 3124
= 2067 1857
imp 3150 89
all 3151
imp 3152 89
+ 1862 450
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 3161 89
imp 1854 3162
imp 3163 89
imp 3164 89
imp 262 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 2115 1306
imp 3173 3174
= 751 1901
imp 3176 89
all 3177
imp 3178 89
+ 1906 127
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 1898 3188
imp 3189 89
imp 3190 89
imp 262 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 119
imp 1926 3200
all 3201
spec 3202 5 1631
spec 3175 1 3203
= 127 654
imp 3205 89
imp 1844 3206
mp 1844 1631 1631
intro 3208
intro 3209
mp 3207 1631 3210
intro 3211
dne 3212
mp 1844 3204 3213
mp 1813 1631 1631
intro 3215
intro 3216
mp 3061 1631 3217
intro 3218
dne 3219
mp 1813 3214 3220
refl 654
law 3222
subst 3149 5 1 3221 3223
subst 3139 657 17 3148 3224
mp 3205 1631 1631
intro 3226
intro 3227
mp 3207 1631 3228
intro 3229
dne 3230
subst 3137 654 17 3225 3231
mp 3136 1631 3232
intro 3233
gen 3234
mp 3064 3135 3235
intro 3236
dne 3237
mp 37 1631 3238
intro 3239
gen 3240
mp 3012 3058 3241
intro 3242
dne 3243
intro 3244
intro 3245
gen 3246
gen 3247
intro 3248
gen 3249
mp 2964 3006 3250
mp 1537 2899 3251
intro 3252
= 17 208
imp 3254 89
all 3255
spec 423 5 1631
mp 326 3257 1631
= 17 58
imp 3259 89
imp 858 3260
imp 3261 89
imp 3262 89
all 3263
= 184 649
imp 3265 89
all 3266
imp 3267 89
imp 3268 301
all 3269
all 3270
s 384
* 3272 5
s 3273
= 648 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 142
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
imp 3287 89
imp 3271 3288
imp 3289 89
imp 3290 89
imp 262 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
spec 1038 1 1631
spec 1037 5 3300
subst 2192 17 208 1631 1631
mp 3299 3301 3302
spec 1219 1 1631
= 1194 1
subst 1070 17 58 1631 3147
= 1194 64
refl 339
law 3308
subst 3307 127 6 1631 3309
subst 3305 58 17 3306 3310
mp 340 3304 3311
intro 3312
intro 3313
mp 3259 1631 1631
intro 3315
intro 3316
mp 3261 1631 3317
intro 3318
dne 3319
mp 3259 3314 3320
intro 3321
mp 858 1631 1631
intro 3323
intro 3324
mp 3261 1631 3325
intro 3326
dne 3327
mp 858 3322 3328
intro 3329
mp 3262 3330 1631
mp 1221 1631 3331
intro 3332
gen 3333
mp 3264 3303 3334
intro 3335
dne 3336
mp 343 1631 3337
intro 3338
gen 3339
mp 3256 3258 3340
intro 3341
dne 3342
intro 3343
intro 3344
gen 3345
gen 3346
mp 1508 3253 3347
intro 3348
= 128 183
imp 3350 89
all 3351
imp 3352 89
imp 1138 3353
imp 994 3354
all 3355
imp 1501 3356
all 3357
= 25 0
imp 3359 89
all 3360
imp 3361 89
imp 908 3362
imp 968 3363
all 3364
ind 1501
= 70 51
imp 3367 89
all 3368
imp 3369 89
spec 943 5 1631
mp 1685 3371 1631
subst 1138 1 51 2995 1631
mp 3370 3372 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
mp 3365 3366 3379
= 5 389
imp 3381 89
imp 1658 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 2958 3387
spec 1038 5 1631
spec 3388 1 3389
mp 994 3390 1631
= 143 384
imp 3392 89
all 3393
imp 3394 89
= 1196 384
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
= 128 384
imp 3401 89
all 3402
imp 3403 89
= 1886 142
imp 3405 89
all 3406
imp 3407 89
imp 721 1890
imp 3408 3409
+ 598 1
= 3411 17
imp 3412 89
all 3413
imp 3414 89
= 3411 5
imp 3416 89
all 3417
imp 3418 89
imp 123 3419
imp 3415 3420
all 3421
spec 140 127 1631
spec 3422 17 3423
spec 3410 183 3424
imp 1757 3408
imp 1658 3426
spec 3427 1 1631
mp 1028 3428 1631
= 1196 2166
imp 3430 89
all 3431
imp 3432 89
imp 3433 1668
imp 1668 3433
imp 3435 89
imp 3434 3436
= 59 647
imp 3438 89
all 3439
imp 3440 89
imp 3441 927
imp 454 3442
all 3443
= 59 649
imp 3445 89
all 3446
imp 3447 89
imp 3448 927
imp 369 3449
all 3450
* 647 17
= 59 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 369
imp 369 3456
imp 3458 89
imp 3457 3459
imp 3460 89
imp 3451 3461
= 59 859
imp 3463 89
all 3464
imp 3465 89
imp 3466 927
imp 369 3467
all 3468
= 59 3138
imp 3470 89
all 3471
imp 3472 89
imp 3473 369
imp 369 3473
imp 3475 89
imp 3474 3476
imp 3477 89
imp 3469 3478
all 3479
spec 1497 183 1631
spec 3480 1 3481
spec 3462 127 3482
= 1163 647
imp 3484 89
all 3485
imp 3486 89
= 1 450
imp 934 3488
imp 1416 3489
= 247 450
imp 3491 89
all 3492
imp 3493 89
all 3490
imp 3495 89
imp 3494 3496
mp 3495 1631 1631
intro 3498
intro 3499
mp 3497 1631 3500
intro 3501
dne 3502
spec 3490 1 3503
mp 454 3504 1631
mp 934 3505 1631
subst 3448 1 142 3506 1631
mp 3487 1631 3507
intro 3508
dne 3509
intro 3510
intro 3511
gen 3512
mp 3444 3483 3513
mp 3434 1631 1631
intro 3515
intro 3516
mp 3437 3514 3517
intro 3518
dne 3519
subst 1757 5 1029 1631 1631
mp 3433 3520 3521
mp 1668 3429 3522
mp 147 3425 3523
spec 117 17 1631
mp 3404 3524 3525
mp 3395 1631 3526
intro 3527
= 183 0
imp 3529 89
imp 207 1890
imp 1757 3531
spec 911 127 1631
spec 3532 183 3533
mp 3399 3534 1631
nz 17
law 3536
mp 3530 3535 3537
mp 3395 1631 3538
intro 3539
mp 3400 3528 3540
intro 3541
dne 3542
intro 3543
mp 1030 1631 1631
intro 3545
intro 3546
mp 1032 1631 3547
intro 3548
dne 3549
mp 1030 3544 3550
intro 3551
mp 1028 1631 1631
intro 3553
intro 3554
mp 1032 1631 3555
intro 3556
dne 3557
mp 1028 3552 3558
intro 3559
mp 1033 3560 1631
mp 3395 1631 3561
intro 3562
gen 3563
mp 1035 3391 3564
intro 3565
dne 3566
intro 3567
intro 3568
gen 3569
intro 3570
gen 3571
mp 3358 3380 3572
intro 3573
gen 3574
mp 1504 3349 3575
intro 3576
imp 1440 369
imp 369 1440
imp 3579 89
imp 3578 3580
imp 454 927
imp 369 3582
all 3583
* 127 142
= 59 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 502
imp 502 3589
imp 3591 89
imp 3590 3592
imp 3593 89
imp 3584 3594
= 59 161
imp 3596 89
all 3597
imp 3598 89
imp 3599 583
imp 583 3599
imp 3601 89
imp 3600 3602
imp 3603 89
imp 1473 3604
all 3605
spec 1485 5 1631
spec 3606 17 3607
spec 3595 1 3608
mp 1489 3609 1631
mp 3578 1631 1631
intro 3611
intro 3612
mp 3581 3610 3613
intro 3614
dne 3615
* 5 17
spec 2701 5 2702
subst 908 69 3617 3618 1631
mp 1440 3616 3619
intro 3620
mp 1490 1631 3621
= 1 434
refl 69
law 3624
subst 3623 69 3617 3618 3625
= 70 127
imp 3627 89
all 3628
imp 3629 89
= 70 163
imp 3631 89
all 3632
imp 3633 89
imp 3630 3634
spec 350 1 1631
spec 349 5 3636
spec 3635 17 3637
mp 369 3638 1631
subst 908 3617 69 3626 3639
intro 3640
mp 1491 3622 3641
intro 3642
intro 3643
gen 3644
gen 3645
gen 3646
mp 1498 3577 3647
intro 3648
* 17 51
spec 53 17 1631
= 59 163
imp 3652 89
all 3653
imp 3654 89
imp 502 926
imp 369 3656
all 3657
imp 3658 89
imp 1458 3659
imp 3660 89
imp 3661 89
imp 97 3662
imp 3663 89
= 55 127
imp 3665 89
all 3666
imp 3667 89
imp 583 926
imp 502 3669
all 3670
imp 3671 89
imp 3668 3672
imp 3673 89
imp 3674 89
imp 1458 3675
imp 3676 89
= 59 1290
imp 3678 89
all 3679
imp 3680 89
* 142 51
= 59 3682
imp 3683 89
all 3684
imp 3685 89
imp 3681 3686
imp 3599 3687
imp 3677 3688
= 55 142
imp 3690 89
all 3691
imp 3692 89
imp 454 926
imp 583 3694
all 3695
imp 3696 89
imp 3693 3697
imp 3698 89
imp 3699 89
imp 3668 3700
imp 3701 89
= 59 3650
imp 3703 89
all 3704
imp 3705 89
imp 1435 3706
imp 1440 3707
imp 3702 3708
all 3709
imp 1416 583
imp 454 3711
all 3712
imp 3713 89
imp 1408 3714
imp 3715 89
imp 3716 89
imp 1412 3717
imp 3718 89
imp 1430 1440
imp 1435 3720
imp 3719 3721
all 3722
all 3723
spec 1447 1 1631
spec 1446 5 3725
spec 3724 51 3726
spec 3710 17 3727
spec 3689 1 3728
spec 1469 1 1631
spec 1468 5 3730
mp 1473 3731 1631
mp 3664 3729 3732
= 2661 70
spec 3653 17 1631
= 1 163
refl 70
law 3737
subst 3736 70 2661 2703 3738
mp 3734 3735 3739
intro 3740
mp 3655 3733 3741
mp 1477 3742 1631
subst 908 3650 17 3651 3743
intro 3744
mp 1478 1631 3745
= 70 142
imp 3747 89
all 3748
imp 3749 89
= 70 1194
imp 3751 89
all 3752
imp 3753 89
imp 3750 3754
spec 349 17 3636
spec 3755 5 3756
mp 502 3757 1631
intro 3758
mp 1479 3746 3759
intro 3760
intro 3761
gen 3762
gen 3763
gen 3764
mp 1486 3649 3765
intro 3766
spec 97 5 1631
mp 1458 1631 3768
spec 97 1 1631
mp 97 1631 3770
spec 1450 1 1631
spec 1449 51 3772
imp 583 1471
spec 3774 1 1631
mp 502 3775 1631
mp 369 3776 1631
mp 927 3773 3777
intro 3778
intro 3779
gen 3780
mp 1461 3771 3781
intro 3782
mp 1464 3769 3783
intro 3784
intro 3785
gen 3786
gen 3787
mp 1470 3767 3788
intro 3789
spec 92 5 1631
subst 1138 5 1 1631 3791
intro 3792
gen 3793
gen 3794
mp 1451 3790 3795
intro 3796
imp 1089 89
* 127 598
= 59 3799
imp 3800 89
all 3801
imp 3802 89
* 127 450
= 59 3804
imp 3805 89
all 3806
imp 3807 89
* 142 605
= 59 3809
imp 3810 89
all 3811
imp 3812 89
* 142 598
= 59 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 369
imp 3813 3819
all 3820
imp 3821 89
imp 3808 3822
imp 3823 89
imp 3824 89
imp 3803 3825
imp 3826 89
imp 3827 89
all 3828
* 450 776
= 59 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 1109
all 3835
imp 3836 89
imp 369 3837
imp 3838 89
imp 3839 89
imp 3813 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
* 5 142
spec 1383 3846 1631
spec 3845 2687 3847
= 70 3585
imp 3849 89
all 3850
imp 3851 89
= 339 3804
imp 3853 89
all 3854
imp 3855 89
= 339 3799
imp 3857 89
all 3858
imp 3859 89
mp 3824 1631 1631
intro 3861
intro 3862
mp 3826 1631 3863
intro 3864
dne 3865
mp 3821 1631 1631
intro 3867
intro 3868
mp 3823 3866 3869
intro 3870
dne 3871
spec 3820 17 3872
= 1426 1426
spec 3858 450 1631
refl 1426
law 3876
mp 3874 3875 3877
intro 3878
mp 3860 3873 3879
= 1431 1431
spec 3854 142 1631
refl 1431
law 3883
mp 3881 3882 3884
intro 3885
mp 3856 3880 3886
* 142 450
= 339 3888
imp 3889 89
all 3890
imp 3891 89
= 70 3888
imp 3893 89
all 3894
imp 3895 89
imp 1138 1668
imp 1221 3897
all 1759
spec 1388 17 1631
spec 3899 5 3900
spec 3898 3585 3901
= 339 3814
imp 3903 89
all 3904
imp 3905 89
= 339 3809
imp 3907 89
all 3908
imp 3909 89
* 450 605
= 59 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 502
imp 3834 3916
= 70 3814
imp 3918 89
all 3919
imp 3920 89
all 3917
imp 3922 89
imp 3921 3923
= 70 3809
imp 3925 89
all 3926
imp 3927 89
imp 3924 89
imp 3929 89
imp 3928 3930
mp 3929 1631 1631
intro 3932
intro 3933
mp 3931 1631 3934
intro 3935
dne 3936
mp 3922 1631 1631
intro 3938
intro 3939
mp 3924 3937 3940
intro 3941
dne 3942
spec 3917 17 3943
mp 3910 3944 1631
mp 3906 3945 1631
mp 343 3902 3946
* 450 598
= 59 3948
imp 3949 89
all 3950
imp 3951 89
* 450 17
* 3953 1
= 3954 1161
imp 3955 89
all 3956
imp 3957 89
imp 908 3958
* 598 17
* 3960 1
* 598 5
= 3961 3962
imp 3963 89
all 3964
imp 3965 89
imp 908 3966
all 3967
spec 1397 127 1631
spec 3968 1 3969
spec 3959 142 3970
= 59 605
imp 3972 89
all 3973
imp 3974 89
= 59 776
imp 3976 89
all 3977
imp 3978 89
imp 3975 1416
imp 3979 3980
= 1163 598
imp 3982 89
all 3983
imp 3984 89
all 3981
imp 3986 89
imp 3985 3987
= 1163 605
imp 3989 89
all 3990
imp 3991 89
imp 3988 89
imp 3993 89
imp 3992 3994
mp 3993 1631 1631
intro 3996
intro 3997
mp 3995 1631 3998
intro 3999
dne 4000
mp 3986 1631 1631
intro 4002
intro 4003
mp 3988 4001 4004
intro 4005
dne 4006
spec 3981 1 4007
* 1194 1
= 4009 3809
imp 4010 89
all 4011
imp 4012 89
imp 1343 89
= 142 0
imp 4015 89
imp 3958 908
imp 4016 4017
= 450 0
imp 4019 89
imp 3966 908
imp 4020 4021
all 4022
spec 1403 127 1631
spec 4023 1 4024
spec 4018 598 4025
mp 4014 4026 1631
= 1 1194
subst 4028 339 5 1631 3309
mp 3928 1631 1631
intro 4030
intro 4031
mp 3931 1631 4032
intro 4033
dne 4034
subst 3834 5 339 4029 4035
mp 4013 4027 4036
mp 3975 4008 4037
= 4009 3814
imp 4039 89
all 4040
imp 4041 89
spec 4018 450 4025
mp 4014 4043 1631
mp 3921 1631 1631
intro 4045
intro 4046
mp 3924 3937 4047
intro 4048
dne 4049
subst 3915 5 339 4029 4050
mp 4042 4044 4051
mp 1416 4038 4052
mp 454 3971 4053
subst 3952 339 5 1631 4054
mp 3896 3947 4055
mp 3892 1631 4056
intro 4057
gen 4058
mp 1137 3887 4059
intro 4060
dne 4061
mp 3852 1631 4062
intro 4063
gen 4064
mp 3829 3848 4065
intro 4066
dne 4067
mp 1440 1631 4068
intro 4069
= 1 1436
= 2700 0
subst 1090 5 0 1631 2656
spec 49 17 1631
subst 4072 0 5 4073 4074
refl 3617
law 4076
subst 4071 3617 0 4075 4077
spec 102 1 1631
subst 908 0 3617 4078 4079
mp 1440 1631 4080
intro 4081
mp 3798 4070 4082
intro 4083
dne 4084
intro 4085
intro 4086
intro 4087
gen 4088
gen 4089
gen 4090
gen 4091
gen 4092
mp 1448 3797 4093
intro 4094
spec 341 1 1631
= 142 208
imp 4097 89
all 4098
spec 213 127 1631
mp 4014 4100 1631
= 163 17
* 163 208
= 4103 235
* 161 208
* 127 208
= 4105 4106
= 161 127
imp 4107 4108
* 450 127
* 4110 208
= 4111 236
= 4110 5
imp 4112 4113
all 4114
spec 244 163 1631
spec 4115 17 4116
spec 4109 1 4117
* 161 1
= 4119 339
* 161 450
= 4121 1
* 1290 5
* 450 142
* 4124 17
= 4125 1
spec 2692 17 2693
subst 4126 161 1431 4127 1631
* 5 3585
= 1 4125
* 3585 5
* 3888 17
= 4132 1
* 127 3846
* 142 1426
= 4135 1
* 2687 142
* 1431 1
* 17 1196
= 4138 4139
* 163 1
* 127 59
= 4141 4142
all 4143
spec 86 5 1631
spec 4144 127 4145
spec 4140 142 4146
* 163 142
= 4121 2691
= 1196 2662
spec 66 127 1631
spec 4150 5 4151
refl 4148
law 4153
subst 4149 163 2687 4152 4154
= 1 4121
* 142 70
= 4119 4157
* 1161 1
* 450 59
= 4159 4160
all 4161
spec 86 127 1631
spec 4162 5 4163
spec 4158 142 4164
subst 4156 4148 4134 4165 4154
subst 4136 4148 4137 4155 4166
subst 4136 4137 4129 4147 4167
* 127 1194
* 142 3953
= 4170 1196
spec 2692 5 2693
refl 4169
law 4173
subst 4171 1194 3846 4172 4174
* 3888 1
* 142 1163
= 4176 4177
spec 4162 142 4163
spec 4178 5 4179
subst 4133 4169 4134 4175 4180
subst 4133 4134 4129 4168 4181
= 4125 2661
spec 2692 127 2693
refl 4123
law 4185
subst 4183 1290 3585 4184 4186
subst 4126 4131 4129 4182 4187
subst 4130 4123 4129 4188 4186
subst 4122 4137 4129 4147 4155
subst 4122 4129 4123 4189 4190
subst 4122 4123 1431 4128 4191
subst 4120 142 208 1631 4192
mp 4104 4118 4193
mp 4102 1631 4194
intro 4195
gen 4196
mp 4099 4101 4197
intro 4198
dne 4199
mp 905 4096 4200
intro 4201
mp 343 1631 4202
intro 4203
gen 4204
mp 1393 1631 4205
intro 4206
dne 4207
intro 4208
intro 4209
gen 4210
gen 4211
gen 4212
mp 1404 4095 4213
intro 4214
* 1290 1
= 4216 161
imp 4217 89
all 4218
imp 4219 89
spec 4218 1 1631
= 4123 1
* 127 70
* 142 163
= 4224 1196
refl 4223
law 4226
subst 4225 70 5 1631 4227
* 1 1436
= 1 4224
= 4224 1
* 127 2661
* 142 2687
= 4233 1
* 1 434
* 5 1290
= 4236 59
spec 4150 17 4151
refl 4235
law 4239
subst 4237 434 1436 4238 4240
* 2700 17
* 3846 1
* 5 1196
= 4243 4244
spec 86 1 1631
spec 85 127 4246
spec 4245 17 4247
* 339 17
* 1194 127
= 4250 2700
spec 4150 1 4151
refl 4249
law 4253
subst 4251 339 2700 4252 4254
= 1 4250
* 142 59
= 4009 4257
spec 4162 1 4163
spec 4258 17 4259
subst 4256 4249 4232 4260 4254
subst 4234 4249 4242 4255 4261
subst 4234 4242 4235 4248 4262
subst 4234 4235 4229 4241 4263
subst 4225 70 2661 2703 4227
subst 4231 4232 4229 4264 4265
subst 4230 4223 4229 4266 4227
* 1436 1
= 4131 1
* 17 2700
= 4134 1
* 2661 127
* 2687 1
* 5 339
= 4273 4274
spec 85 17 4246
spec 4275 127 4276
* 70 127
= 4148 2662
refl 4278
law 4280
subst 4279 70 2661 2703 4281
= 1 4148
all 4258
spec 86 17 1631
spec 4284 1 4285
spec 4143 127 4286
subst 4283 4278 4270 4287 4281
subst 4271 4278 4272 4282 4288
subst 4271 4272 4229 4277 4289
* 17 339
= 4169 339
refl 4291
law 4293
subst 4292 339 2700 4252 4294
* 3585 1
* 127 1196
= 4296 4297
spec 4284 127 4285
spec 4298 1 4299
subst 4269 4291 4270 4295 4300
subst 4269 4270 4229 4290 4301
= 4123 64
refl 1390
law 4304
subst 4303 434 1436 4238 4305
subst 4222 4268 4229 4302 4306
subst 4222 4229 4223 4267 4307
subst 4222 4223 163 4228 4308
mp 1391 4221 4309
intro 4310
mp 4220 1631 4311
intro 4312
gen 4313
mp 907 1631 4314
intro 4315
dne 4316
intro 4317
gen 4318
gen 4319
gen 4320
mp 1398 4215 4321
intro 4322
= 1163 127
imp 4324 89
all 4325
imp 4326 89
= 4257 17
spec 4325 59 1631
* 450 69
= 4330 1
* 3953 5
= 4332 1
= 4332 64
refl 4009
law 4335
subst 4334 1194 127 1631 4336
subst 4333 339 17 1631 4337
= 1 4332
* 450 70
= 3954 4340
* 3962 1
* 598 59
= 4342 4343
all 4344
spec 86 142 1631
spec 4345 5 4346
spec 4341 1 4347
subst 4339 4009 4257 4348 4336
subst 4331 4009 17 4338 4349
mp 4328 4329 4350
intro 4351
mp 4327 1631 4352
intro 4353
gen 4354
mp 342 1631 4355
intro 4356
dne 4357
mp 1749 1631 4358
intro 4359
gen 4360
mp 342 1631 4361
intro 4362
dne 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
mp 1389 4323 4369
intro 4370
= 25 17
imp 4372 89
all 4373
imp 4374 89
= 128 127
imp 4376 89
all 4377
imp 4378 89
imp 454 1109
all 4380
imp 4381 89
imp 369 4382
imp 4383 89
imp 4384 89
imp 583 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4379 4390
= 25 142
imp 4392 89
all 4393
imp 4394 89
imp 4395 1378
all 4396
spec 1381 5 1631
spec 4397 5 4398
spec 4391 1 4399
spec 107 5 1631
mp 4375 4400 4401
gen 4402
gen 4403
mp 1384 4371 4404
intro 4405
= 25 384
imp 4407 89
all 4408
imp 4409 89
imp 4410 1378
all 4411
all 4412
imp 1381 4413
all 4414
imp 3362 1378
all 4416
all 4417
ind 1381
imp 502 1045
all 4420
imp 4421 89
imp 92 4422
imp 4423 89
imp 4424 89
imp 369 4425
imp 4426 89
spec 1376 1 1631
= 70 17
imp 4429 89
all 4430
imp 4431 89
imp 502 502
imp 369 4433
all 4434
imp 4435 89
imp 4432 4436
imp 4437 89
imp 4438 89
imp 908 4439
imp 4440 89
spec 1043 5 1631
mp 3362 4442 1631
subst 1090 5 0 4443 2656
spec 1053 1 1631
subst 4441 0 5 4444 4445
mp 4427 4428 4446
intro 4447
intro 4448
gen 4449
gen 4450
mp 4418 4419 4451
imp 1069 935
= 1072 17
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 509 4458
imp 4459 89
imp 579 4460
imp 4461 89
imp 4453 4462
imp 4463 89
imp 4464 89
all 4465
spec 1107 1 1631
spec 1106 5 4467
imp 1369 89
all 4469
imp 4470 89
imp 1247 89
all 4472
= 25 450
imp 4474 89
all 4475
imp 4476 89
imp 4477 1378
= 25 598
imp 4479 89
all 4480
imp 4481 89
imp 4482 1378
all 4483
spec 4484 1 1631
spec 4478 17 4485
= 7 647
imp 4487 89
all 4488
imp 4489 89
spec 353 1 1631
spec 352 127 4491
= 128 647
imp 4493 89
all 4494
imp 4495 89
imp 721 201
imp 1349 4497
= 751 17
imp 4499 89
all 4500
imp 4501 89
= 751 5
imp 4503 89
all 4504
imp 4505 89
imp 123 4506
imp 4502 4507
all 4508
spec 140 208 1631
spec 4509 17 4510
spec 4498 384 4511
mp 4461 1631 1631
intro 4513
intro 4514
mp 4463 1631 4515
intro 4516
dne 4517
= 0 17
imp 4519 89
= 2 127
imp 4521 89
all 4522
imp 4523 89
= 0 1
imp 4525 89
imp 4526 330
imp 112 4527
spec 225 0 1631
spec 4528 17 4529
spec 112 17 1631
mp 4524 4530 4531
refl 0
law 4533
subst 206 0 17 1631 4534
mp 1069 1631 4535
intro 4536
mp 4520 4532 4537
mp 579 4518 4538
mp 509 1631 1631
intro 4540
intro 4541
mp 4459 4539 4542
intro 4543
dne 4544
mp 509 4512 4545
mp 4496 4546 1631
mp 4490 4492 4547
mp 449 4486 4548
imp 1416 1231
all 4550
imp 4551 89
imp 583 4552
imp 4553 89
imp 4554 89
imp 454 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
spec 4558 1 1631
= 17 127
imp 4015 4562
+ 1163 127
= 4564 142
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 1289 4569
imp 4570 89
imp 1778 4571
imp 4572 89
imp 4563 4573
imp 4574 89
imp 1416 369
imp 583 4576
all 4577
imp 4578 89
imp 454 4579
imp 4580 89
imp 4581 89
imp 502 4582
imp 4583 89
imp 4584 4557
imp 4575 4585
= 5 142
imp 4019 4587
= 317 598
imp 4589 89
all 4590
imp 4591 89
+ 1760 17
= 4593 450
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 769 4598
imp 4599 89
imp 4592 4600
imp 4601 89
imp 4588 4602
imp 4603 89
imp 3975 369
imp 502 4605
all 4606
imp 4607 89
imp 1416 4608
imp 4609 89
imp 4610 89
imp 369 4611
imp 4612 89
imp 3975 4576
all 4614
imp 4615 89
imp 454 4616
imp 4617 89
imp 4618 89
imp 1416 4619
imp 4620 89
imp 4613 4621
imp 4604 4622
all 4623
= 598 0
imp 4625 1344
= 317 605
imp 4627 89
all 4628
imp 4629 89
* 605 1
+ 4631 17
= 4632 127
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 998 4637
imp 4638 89
imp 4630 4639
imp 4640 89
imp 4626 4641
imp 4642 89
imp 3979 369
imp 502 4644
all 4645
imp 4646 89
imp 3975 4647
imp 4648 89
imp 4649 89
imp 369 4650
imp 4651 89
imp 3979 1118
all 4653
imp 4654 89
imp 502 4655
imp 4656 89
imp 4657 89
imp 3975 4658
imp 4659 89
imp 4652 4660
imp 4643 4661
all 4662
all 4663
spec 1374 127 1631
spec 4664 17 4665
spec 4624 5 4666
spec 4586 1 4667
mp 1361 4668 1631
mp 1247 4669 1631
mp 1369 4561 4670
intro 4671
mp 4560 1631 4672
intro 4673
gen 4674
mp 4473 4549 4675
intro 4676
dne 4677
mp 4471 1631 4678
intro 4679
gen 4680
mp 4466 4468 4681
intro 4682
dne 4683
mp 1378 1631 4684
intro 4685
subst 4441 0 5 4073 4445
mp 4427 4428 4687
intro 4688
mp 1378 1631 4689
intro 4690
mp 3798 4686 4691
intro 4692
dne 4693
intro 4694
gen 4695
gen 4696
intro 4697
gen 4698
mp 4415 4452 4699
mp 1382 4406 4700
intro 4701
imp 454 4576
all 4703
imp 4704 89
imp 454 4705
imp 4706 89
imp 4707 89
imp 583 4708
imp 4709 89
imp 4710 4557
imp 1416 1109
all 4712
imp 4713 89
imp 369 4714
imp 4715 89
imp 4716 89
imp 454 4717
imp 4718 89
imp 502 4576
all 4720
imp 4721 89
imp 454 4722
imp 4723 89
imp 4724 89
imp 369 4725
imp 4726 89
imp 4719 4727
all 4728
spec 1129 17 1631
spec 4729 127 4730
spec 4711 1 4731
+ 142 1163
= 1172 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
+ 142 3962
+ 450 1760
= 4741 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4584 4710
imp 4749 4750
* 605 5
+ 450 4752
+ 127 4631
= 4753 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 454 4605
all 4762
imp 4763 89
imp 1416 4764
imp 4765 89
imp 4766 89
imp 583 4767
imp 4768 89
imp 4769 4613
imp 4761 4770
all 4771
* 776 5
+ 142 4773
* 776 1
+ 127 4775
= 4774 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 583 4644
all 4784
imp 4785 89
imp 3975 4786
imp 4787 89
imp 4788 89
imp 502 4789
imp 4790 89
imp 4791 4652
imp 4783 4792
all 4793
all 4794
spec 1252 127 1631
spec 4795 5 4796
spec 4772 17 4797
spec 4751 1 4798
imp 4015 1070
+ 1163 5
= 4801 142
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 1299 4806
imp 4807 89
imp 1778 4808
imp 4809 89
imp 4800 4810
imp 4811 89
+ 17 3962
= 4813 4742
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4812 4820
= 1 142
imp 1089 4822
= 1092 450
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 465 4828
imp 4829 89
imp 326 4830
imp 4831 89
imp 4823 4832
imp 4833 89
+ 598 339
= 1149 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4834 4842
all 4843
spec 1341 17 1631
spec 4844 127 4845
spec 4821 5 4846
mp 1361 4847 1631
mp 4740 4799 4848
mp 1247 4849 1631
mp 1239 4732 4850
intro 4851
intro 4852
gen 4853
gen 4854
gen 4855
gen 4856
mp 1375 4702 4857
intro 4858
imp 1069 206
+ 163 1
= 4861 142
imp 4862 89
imp 1258 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 579 4868
imp 4869 89
imp 4860 4870
imp 4871 89
imp 4872 89
all 4873
= 1055 450
imp 4875 89
imp 509 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 326 4881
imp 4882 89
imp 1276 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
spec 1284 17 1631
spec 4888 5 4889
+ 450 1196
= 1195 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
spec 4896 1 1631
+ 5 70
* 17 0
+ 127 4901
= 4900 4902
spec 1333 0 1631
= 1149 1
+ 163 17
= 4906 1
* 127 0
+ 142 4908
= 1 4909
= 4909 1
+ 127 0
add0 127
law 4913
= 4909 143
mul0 17
law 4916
refl 4902
law 4918
subst 4915 4901 0 4917 4919
subst 4911 4912 127 4914 4920
subst 4910 4902 127 4921 4919
= 5 127
imp 1069 4923
+ 339 17
= 4925 142
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 826 4930
imp 4931 89
imp 579 4932
imp 4933 89
imp 4924 4934
imp 4935 89
imp 1343 1089
= 162 450
imp 4938 89
imp 1299 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 445 4944
imp 4945 89
imp 4937 4946
imp 4947 89
imp 1343 4822
+ 1196 5
= 4950 450
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 1258 4955
imp 4956 89
imp 445 4957
imp 4958 89
imp 4949 4959
imp 4960 89
imp 4961 4862
imp 4948 4962
imp 4015 1089
= 7 598
imp 4965 89
all 4966
imp 4967 89
+ 3953 1
= 4969 598
imp 4970 89
imp 4968 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 1778 4976
imp 4977 89
imp 4964 4978
imp 4979 89
imp 4015 3488
= 4801 598
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 1299 4986
imp 4987 89
imp 1778 4988
imp 4989 89
imp 4981 4990
imp 4991 89
imp 4992 1301
imp 4980 4993
all 4994
= 1259 605
imp 4996 89
imp 1258 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 579 5002
imp 5003 89
imp 1254 5004
imp 5005 89
= 1 598
imp 1069 5007
= 1072 605
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 509 5013
imp 5014 89
imp 579 5015
imp 5016 89
imp 5008 5017
imp 5018 89
= 1055 598
imp 5019 5020
imp 5006 5021
all 5022
all 5023
spec 1329 127 1631
spec 5024 17 5025
spec 4995 1 5026
spec 4963 5 5027
mp 4872 5028 1631
mp 4936 5029 1631
subst 4907 127 4902 4922 5030
+ 2661 5
= 1 4906
= 4906 42
refl 1092
law 5035
subst 5034 70 2661 2703 5036
subst 5033 1092 5032 5037 5036
+ 5 2661
spec 2626 2661 2627
= 1149 25
refl 4900
law 5042
subst 5041 70 2661 2703 5043
subst 4905 5039 5032 5040 5044
subst 4905 5032 1092 5038 5045
subst 4905 1092 4902 5031 5046
mp 4903 4904 5047
intro 5048
mp 1335 4899 5049
intro 5050
mp 4898 1631 5051
intro 5052
gen 5053
mp 4874 4890 5054
intro 5055
dne 5056
intro 5057
gen 5058
gen 5059
gen 5060
mp 1342 4859 5061
intro 5062
imp 1343 1069
+ 1290 1
= 5065 450
imp 5066 89
imp 1299 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 445 5072
imp 5073 89
imp 5064 5074
imp 5075 89
imp 4961 1263
imp 5076 5077
imp 445 5078
imp 4992 1304
imp 4980 5080
imp 1778 5081
all 5082
imp 5020 89
imp 509 5084
imp 5085 89
imp 5019 5086
imp 5006 5087
imp 579 5088
all 5089
all 5090
spec 1323 127 1631
spec 5091 17 5092
spec 5083 5 5093
spec 5079 1 5094
mp 579 5095 4538
mp 1270 5096 1631
mp 1083 5097 1631
mp 1056 1631 1631
intro 5099
intro 5100
mp 1058 5098 5101
intro 5102
dne 5103
mp 1056 1631 5104
intro 5105
= 531 1
mp 1071 1631 1631
intro 5108
intro 5109
mp 1082 1631 5110
intro 5111
dne 5112
mp 1069 5113 1631
spec 3 1 1631
= 531 13
= 434 1
* 0 5
spec 49 5 1631
= 434 2661
subst 5120 17 0 1631 3625
subst 5117 5118 0 5119 5121
refl 1055
law 5123
subst 5116 69 0 5122 5124
subst 5107 2 1 5115 5125
subst 5107 1 127 5114 5126
mp 1056 1631 5127
intro 5128
mp 1399 5106 5129
intro 5130
dne 5131
intro 5132
intro 5133
gen 5134
gen 5135
gen 5136
gen 5137
mp 1330 5063 5138
intro 5139
mp 1267 1631 1631
intro 5141
intro 5142
mp 1269 1631 5143
intro 5144
dne 5145
mp 579 5146 1631
= 531 142
imp 5148 89
imp 1349 5149
imp 5150 89
= 1350 450
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 1349 5156
imp 5157 89
imp 1289 5153
imp 5159 89
+ 4124 1
= 5161 598
imp 5162 89
imp 4968 5163
imp 5164 89
= 127 1
imp 1344 89
imp 5166 5167
+ 1290 5
= 5169 450
imp 5170 89
imp 597 5171
imp 5172 89
= 751 598
imp 5174 89
all 5175
imp 5176 89
+ 4124 17
= 5178 598
imp 5179 89
imp 5177 5180
imp 5181 89
+ 1161 1
= 5183 598
imp 5184 89
imp 4968 5185
imp 5186 89
= 142 5
imp 5188 1307
imp 5189 89
imp 5187 5190
imp 5182 5191
= 648 605
imp 5193 89
all 5194
imp 5195 89
* 598 450
+ 5197 127
= 5198 605
imp 5199 89
imp 5196 5200
imp 5201 89
= 7 605
imp 5203 89
all 5204
imp 5205 89
+ 3962 1
= 5207 605
imp 5208 89
imp 5206 5209
imp 5210 89
= 450 5
imp 5166 89
imp 5212 5213
imp 5214 89
imp 5211 5215
imp 5202 5216
all 5217
= 751 776
imp 5219 89
all 5220
imp 5221 89
* 605 598
+ 5223 17
= 5224 776
imp 5225 89
imp 5222 5226
imp 5227 89
= 7 776
imp 5229 89
all 5230
imp 5231 89
+ 4752 1
= 5233 776
imp 5234 89
imp 5232 5235
imp 5236 89
= 598 5
imp 5238 1307
imp 5239 89
imp 5237 5240
imp 5228 5241
all 5242
all 5243
= 751 809
imp 5245 89
all 5246
imp 5247 89
* 776 127
+ 5249 17
= 5250 809
imp 5251 89
imp 5248 5252
imp 5253 89
= 7 809
imp 5255 89
all 5256
imp 5257 89
+ 4773 1
= 5259 809
imp 5260 89
imp 5258 5261
imp 5262 89
imp 5263 1309
imp 5254 5264
all 5265
all 5266
all 5267
= 1291 1847
imp 5269 89
imp 1289 5270
imp 5271 89
= 1300 1847
imp 5273 89
imp 1299 5274
imp 5275 89
imp 5276 1309
imp 5272 5277
all 5278
all 5279
all 5280
all 5281
spec 1316 450 1631
spec 5282 142 5283
spec 5268 127 5284
spec 5244 5 5285
spec 5218 1 5286
spec 5192 17 5287
mp 5173 5288 1631
mp 5160 5289 1631
mp 1344 1631 1631
intro 5291
intro 5292
mp 5168 5290 5293
intro 5294
dne 5295
subst 5165 5 17 5296 1631
intro 5297
mp 1289 1631 1631
mp 5152 5299 1631
intro 5300
mp 5160 5298 5301
mp 1295 1631 5302
intro 5303
gen 5304
mp 5154 1631 5305
intro 5306
dne 5307
intro 5308
mp 5155 1631 1631
intro 5310
intro 5311
mp 5157 1631 5312
intro 5313
dne 5314
mp 5155 5309 5315
intro 5316
mp 1349 1631 1631
intro 5318
intro 5319
mp 5157 1631 5320
intro 5321
dne 5322
mp 1349 5317 5323
intro 5324
imp 1343 4587
imp 445 5158
imp 5327 89
imp 5326 5328
mp 5327 1631 1631
intro 5330
intro 5331
mp 5329 1631 5332
intro 5333
dne 5334
mp 445 5335 1631
mp 5158 5325 5336
intro 5337
mp 1260 1631 1631
intro 5339
intro 5340
mp 1262 1631 5341
intro 5342
dne 5343
mp 1260 5338 5344
intro 5345
mp 1258 1631 1631
intro 5347
intro 5348
mp 1262 1631 5349
intro 5350
dne 5351
mp 1258 5346 5352
intro 5353
mp 1263 5354 1631
mp 5151 1631 5355
intro 5356
gen 5357
mp 1265 5147 5358
intro 5359
dne 5360
intro 5361
intro 5362
intro 5363
gen 5364
gen 5365
gen 5366
gen 5367
mp 1324 5140 5368
intro 5369
= 450 208
imp 5371 89
all 5372
spec 423 142 1631
= 317 384
imp 5375 89
all 5376
imp 5377 89
= 317 647
imp 5379 89
all 5380
imp 5381 89
= 648 5
imp 5383 89
all 5384
imp 5385 89
imp 5386 330
imp 5382 5387
spec 1717 183 1718
spec 5388 142 5389
imp 112 321
spec 190 0 1631
spec 5391 17 5392
mp 4524 5393 4531
mp 5378 5390 5394
intro 5299
intro 5396
mp 1294 1631 5397
intro 5398
dne 5399
mp 1289 5395 5400
mp 1778 5374 5401
= 142 17
imp 1305 89
imp 5403 5404
imp 5405 89
= 648 6
imp 5407 89
all 5408
imp 5409 89
* 208 142
+ 5411 127
= 5412 598
imp 5413 89
imp 5410 5414
imp 5415 89
* 208 17
+ 5417 5
= 5418 598
imp 5419 89
imp 188 5420
imp 5421 89
= 128 450
imp 5423 89
all 5424
imp 5425 89
= 1886 127
imp 5427 89
all 5428
imp 5429 89
= 8 598
imp 5431 89
all 5432
imp 5433 89
= 450 1
imp 5434 5435
imp 3419 5436
spec 229 142 1631
spec 5437 17 5438
= 751 183
imp 5440 89
all 5441
imp 5442 89
* 6 127
+ 5444 17
= 5445 605
+ 58 142
= 5447 605
imp 5448 449
imp 5446 5449
imp 5443 5450
= 648 384
imp 5452 89
all 5453
imp 5454 89
+ 282 127
= 5456 776
+ 1029 450
= 5458 776
imp 5459 219
imp 5457 5460
imp 5455 5461
all 5462
= 2067 647
imp 5464 89
all 5465
imp 5466 89
+ 2166 142
= 5468 809
= 673 809
imp 5470 219
imp 5469 5471
imp 5467 5472
all 5473
all 5474
= 655 1847
= 658 1847
imp 5477 219
imp 5476 5478
imp 653 5479
all 5480
all 5481
all 5482
= 655 1891
= 658 1891
imp 5485 219
imp 5484 5486
imp 653 5487
all 5488
all 5489
all 5490
all 5491
spec 667 598 1631
spec 5492 1 5493
spec 5483 5 5494
spec 5475 127 5495
spec 5463 17 5496
spec 5451 142 5497
mp 188 5498 1631
mp 5419 5499 1631
mp 5413 5500 1631
mp 5430 5439 5501
= 2067 183
imp 5503 89
all 5504
imp 5505 89
* 6 450
+ 5507 142
= 5508 605
+ 58 17
= 5510 605
imp 5511 5434
imp 5509 5512
imp 5506 5513
+ 859 1
= 5515 384
imp 5516 89
all 5517
imp 5518 89
+ 282 450
= 5520 776
+ 1029 127
= 5522 776
imp 5523 219
imp 5521 5524
imp 5519 5525
all 5526
+ 1786 1
= 5528 647
imp 5529 89
all 5530
imp 5531 89
+ 2166 598
= 5533 809
imp 5534 5471
imp 5532 5535
all 5536
all 5537
spec 5483 127 5494
spec 5538 5 5539
spec 5527 142 5540
spec 5514 17 5541
mp 5410 5542 1631
mp 5413 5543 1631
mp 5419 5544 1631
mp 5426 5502 5545
mp 5403 1631 5546
+ 5411 5
= 5412 5548
= 2558 42
imp 5550 5403
= 2760 13
imp 5552 5212
all 5553
spec 46 127 1631
spec 5554 5 5555
spec 5551 5411 5556
= 5508 1
= 605 1
= 5445 5510
refl 142
law 5561
subst 3488 142 17 5546 5562
refl 5418
law 5564
subst 5560 17 142 5563 5565
= 1 5445
subst 5567 5418 598 1631 5565
subst 5559 5418 5548 5566 5568
subst 5558 598 5548 5569 1631
mp 5549 5557 5570
mp 1305 5547 5571
intro 5572
intro 5573
mp 5419 1631 1631
intro 5575
intro 5576
mp 5421 1631 5577
intro 5578
dne 5579
mp 5419 5574 5580
intro 5581
mp 188 1631 1631
intro 5583
intro 5584
mp 5421 1631 5585
intro 5586
dne 5587
mp 188 5582 5588
intro 5589
+ 2700 17
= 5591 605
imp 5592 89
imp 4506 5593
imp 5594 89
subst 5595 450 208 1631 1631
mp 5422 5590 5596
intro 5597
mp 5413 1631 1631
intro 5599
intro 5600
mp 5415 1631 5601
intro 5602
dne 5603
mp 5413 5598 5604
intro 5605
mp 5410 1631 1631
intro 5607
intro 5608
mp 5415 1631 5609
intro 5610
dne 5611
mp 5410 5606 5612
intro 5613
= 2067 5
imp 5615 89
all 5616
imp 5617 89
+ 2691 142
= 5619 605
imp 5620 89
imp 5618 5621
imp 5622 89
subst 5623 450 208 1631 1631
mp 5416 5614 5624
mp 5406 1631 5625
intro 5626
gen 5627
mp 5373 5402 5628
intro 5629
dne 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
gen 5636
gen 5637
gen 5638
mp 1317 5370 5639
intro 5640
= 1055 142
imp 5642 89
imp 509 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 330 5651
spec 1067 5 1631
spec 5652 1 5653
spec 4528 1 4529
spec 112 1 1631
mp 112 5655 5656
subst 206 0 1 1631 4534
mp 206 1631 5658
intro 5659
mp 4526 5657 5660
mp 330 5654 5661
imp 4874 89
imp 1343 206
imp 1304 89
all 5665
imp 5666 89
imp 445 5667
imp 5668 89
imp 5664 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
spec 5672 5 1631
imp 1263 5076
imp 1304 4980
all 5677
imp 5086 5006
all 5679
all 5680
spec 1274 127 1631
spec 5681 17 5682
spec 5678 5 5683
spec 5676 1 5684
mp 1059 5685 1631
mp 1270 5675 5686
intro 5687
mp 5674 1631 5688
intro 5689
gen 5690
mp 1061 1631 5691
intro 5692
dne 5693
mp 5663 1631 5694
intro 5695
gen 5696
mp 1064 5662 5697
intro 5698
dne 5699
mp 1283 1631 5700
intro 5701
= 0 0
imp 206 5703
* 5 0
+ 5705 1
= 5706 17
imp 5707 89
imp 465 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 330 5713
imp 5714 89
imp 5704 5715
imp 5716 89
spec 1281 0 1631
intro 4534
mp 5704 1631 5719
imp 330 4526
spec 204 0 1631
spec 5721 1 5722
mp 330 5723 1631
subst 935 1 0 1631 2997
mp 4525 5724 5725
intro 5726
dne 5727
intro 5728
mp 5714 5720 5729
intro 5730
mp 5717 5718 5731
intro 5732
mp 1283 1631 5733
intro 5734
mp 207 5702 5735
intro 5736
dne 5737
gen 5738
gen 5739
mp 1285 5641 5740
intro 5741
spec 5721 17 5722
= 317 183
imp 5744 89
all 5745
imp 5746 89
imp 201 330
imp 5747 5748
spec 1717 208 1718
spec 5749 17 5750
spec 5391 1 5392
mp 112 5752 5656
mp 321 5751 5753
mp 1058 1631 4542
intro 5755
dne 5756
mp 509 5754 5757
mp 579 5743 5758
subst 1070 17 0 1631 3147
mp 4519 5759 5760
intro 5761
dne 5762
intro 5763
mp 1254 1631 5764
spec 1264 1 1631
mp 1059 5766 1631
intro 5767
intro 5768
mp 1267 5765 5769
intro 5770
intro 5771
gen 5772
gen 5773
gen 5774
gen 5775
mp 1275 5742 5776
intro 5777
+ 127 69
+ 0 70
= 5779 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
spec 1159 1 1631
spec 1158 5 5788
+ 142 69
= 5790 5780
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 142 70
= 5779 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 142 163
+ 450 339
= 5806 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
+ 450 163
+ 17 339
= 5815 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
= 5806 5816
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5823 5830
imp 5814 5831
+ 450 1194
= 5833 1206
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
= 5833 1197
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 1204 5847
imp 5840 5848
all 5849
spec 1192 1 1631
spec 1191 5 5851
spec 5850 17 5852
spec 5832 0 5853
+ 127 70
= 5790 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
= 1149 5807
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5823 5869
spec 1216 1 1631
spec 1215 17 5871
spec 5870 5 5872
= 70 450
imp 5874 89
all 5875
imp 5876 89
+ 450 3962
+ 17 1760
= 5878 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 5823
imp 5877 5887
= 339 598
imp 5889 89
all 5890
imp 5891 89
+ 127 4752
+ 17 4631
= 5893 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 1204
imp 5892 5902
all 5903
spec 1226 1 1631
spec 1225 127 5905
spec 5904 17 5906
spec 5888 5 5907
mp 1236 1631 1631
intro 5909
intro 5910
mp 1238 1631 5911
intro 5912
dne 5913
mp 583 1631 1631
intro 5915
intro 5916
mp 1235 5914 5917
intro 5918
dne 5919
mp 583 5908 5920
mp 1171 5921 1631
mp 5862 5873 5922
mp 5805 5854 5923
spec 1229 1 1631
spec 1228 17 5925
mp 502 1631 1631
intro 5927
intro 5928
mp 1238 1631 5929
intro 5930
dne 5931
mp 502 5926 5932
mp 5797 5924 5933
mp 5787 5789 5934
mp 369 1631 5935
mp 583 1631 5920
imp 1416 502
imp 454 5938
all 5939
imp 5940 89
imp 5877 5941
imp 5942 89
imp 5943 89
imp 3750 5944
mp 5943 1631 1631
intro 5946
intro 5947
mp 5945 1631 5948
intro 5949
dne 5950
mp 5940 1631 1631
intro 5952
intro 5953
mp 5942 5951 5954
intro 5955
dne 5956
spec 5939 1 5957
+ 450 69
= 5959 5780
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
spec 1158 127 5788
= 5959 5798
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
+ 598 163
= 5975 5807
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 5975 5816
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5823 5989
imp 5982 5990
+ 605 1194
= 5992 1206
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 5992 1197
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 1204 6006
imp 5999 6007
all 6008
spec 1191 127 5851
spec 6009 17 6010
spec 5991 0 6011
+ 450 70
= 5790 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
spec 5870 127 5872
= 70 598
imp 6022 89
all 6023
imp 6024 89
= 4753 5894
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 5823
imp 6025 6033
= 339 605
imp 6035 89
all 6036
imp 6037 89
+ 127 4773
+ 17 4775
= 6039 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 1204
imp 6038 6048
all 6049
spec 1225 142 5905
spec 6050 17 6051
spec 6034 127 6052
mp 454 6053 1631
+ 142 1760
= 5878 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
+ 598 4752
= 6063 5894
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
+ 17 4752
+ 598 4631
= 6071 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6070 6079
+ 17 4773
= 6081 4776
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6047 6088
all 6089
spec 1216 142 1631
spec 6090 127 6091
spec 6080 17 6092
mp 6062 6093 1631
mp 4749 6054 6094
mp 6020 6021 6095
mp 5974 6012 6096
mp 502 5926 1631
mp 5797 6097 6098
mp 5966 5967 6099
mp 583 5958 6100
mp 454 6101 1631
intro 6102
intro 6103
gen 6104
mp 1241 5937 6105
intro 6106
mp 1244 5936 6107
intro 6108
intro 6109
intro 6110
gen 6111
gen 6112
gen 6113
gen 6114
mp 1253 5778 6115
intro 6116
+ 0 1196
= 1195 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
+ 17 4908
= 6126 1150
imp 6127 89
all 6128
imp 6129 89
spec 6123 0 1631
+ 5 4901
= 6132 5780
spec 6128 1 1631
= 6126 1
= 163 1
+ 0 163
= 1 6137
= 6137 1
+ 0 2661
spec 3 2661 1631
= 6137 2
refl 5780
law 6143
subst 6142 70 2661 2703 6144
subst 6139 6140 2661 6141 6145
subst 6138 5780 2661 6146 6144
subst 6136 2661 5780 6147 2703
subst 3736 70 5 1631 3738
subst 1306 70 5780 6148 6149
= 6126 25
refl 6132
law 6152
subst 6151 4901 0 4917 6153
subst 6135 2632 5 2637 6154
subst 6135 5 5780 6150 6155
mp 6133 6134 6156
intro 6157
mp 6130 6131 6158
intro 6159
mp 6125 1631 6160
intro 6161
gen 6162
mp 907 1631 6163
intro 6164
dne 6165
intro 6166
gen 6167
gen 6168
mp 1230 6117 6169
intro 6170
+ 127 1760
= 4741 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
+ 142 4631
= 4753 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
+ 598 4773
+ 450 4775
= 6188 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
* 605 434
+ 450 6197
= 6198 6180
imp 6199 89
all 6200
imp 6201 89
spec 6194 69 1631
* 598 69
+ 142 6204
* 598 70
+ 127 6206
= 6205 6207
spec 6200 70 1631
= 6198 1
* 3960 5
+ 142 6211
* 605 127
* 6213 17
+ 450 6214
= 6215 1
+ 450 3960
= 6217 1
= 4741 1
+ 127 3961
* 6213 5
+ 142 6221
= 6222 1
* 17 598
* 1 6224
+ 6225 127
* 605 163
+ 142 6227
= 1 6228
= 6228 1
+ 127 6225
spec 2559 6225 2560
= 6228 143
= 6227 1
* 598 2661
* 605 2687
= 6236 1
* 1 3960
* 5 6213
= 6239 59
* 1 605
= 4631 6241
spec 66 598 1631
spec 6242 17 6243
refl 6238
law 6245
subst 6240 3960 6224 6244 6246
* 1 598
* 6248 17
* 5 605
* 6250 1
* 5 4631
= 6251 6252
spec 85 598 4246
spec 6253 17 6254
* 1760 17
* 4752 127
= 6257 2700
spec 6242 1 6243
refl 6256
law 6260
subst 6258 1760 6248 6259 6261
= 1 6257
* 4752 1
* 605 59
= 6264 6265
* 4773 1
* 776 59
= 6267 6268
all 6269
spec 86 598 1631
spec 6270 1 6271
spec 6266 17 6272
subst 6263 6256 6235 6273 6261
subst 6237 6256 6249 6262 6274
subst 6237 6249 6238 6255 6275
subst 6237 6238 6225 6247 6276
= 6227 4631
refl 6206
law 6279
subst 6278 70 2661 2703 6280
subst 6234 6235 6225 6277 6281
refl 6207
law 6283
subst 6233 6206 6225 6282 6284
subst 6230 6231 6226 6232 6285
subst 6229 6207 6226 6286 6284
= 6222 143
= 6221 1
* 6224 1
* 127 605
* 6291 5
= 6292 1
* 17 6248
* 127 6250
= 6295 1
* 2661 598
spec 4275 598 4276
* 70 598
* 163 605
= 6300 6241
refl 6299
law 6302
subst 6301 70 2661 2703 6303
= 1 6300
spec 4143 598 4286
subst 6305 6299 6294 6306 6303
subst 6296 6299 6297 6304 6307
subst 6296 6297 6225 6298 6308
* 17 1760
* 127 4752
= 6311 339
refl 6310
law 6313
subst 6312 1760 6248 6259 6314
* 6291 1
* 127 4631
= 6316 6317
spec 4284 598 4285
spec 6318 1 6319
subst 6293 6310 6294 6315 6320
subst 6293 6294 6225 6309 6321
= 6221 64
refl 3961
law 6324
subst 6323 3960 6224 6244 6325
subst 6289 6290 6225 6322 6326
refl 6220
law 6328
subst 6288 3961 6225 6327 6329
subst 6223 6231 6226 6232 6330
subst 6223 6226 6207 6287 6331
+ 142 64
= 4741 6333
= 1 6213
refl 3960
law 6336
subst 6335 3960 450 1631 6337
refl 1164
law 6339
subst 6334 450 3960 6338 6340
subst 6219 6220 6207 6332 6341
subst 6218 1164 6207 6342 1631
+ 450 2661
= 6215 6344
refl 6212
law 6346
subst 6345 3960 450 1631 6347
subst 6216 1162 6207 6343 6348
* 5 6224
+ 6350 142
= 1 6215
+ 142 6350
spec 2761 6350 2762
= 6215 1886
= 6214 1
* 6224 5
* 6291 17
= 6358 1
* 5 598
* 17 6360
* 17 605
* 127 6362
= 6363 1
* 3617 598
= 4268 4291
spec 4144 17 4145
spec 6366 598 6367
* 69 598
* 434 605
= 6370 6241
refl 6369
law 6372
subst 6371 69 3617 3618 6373
= 1 6370
= 1390 4223
spec 4284 5 4285
spec 6376 598 6377
subst 6375 6369 6361 6378 6373
subst 6364 6369 6365 6374 6379
subst 6364 6365 6350 6368 6380
* 17 3962
* 605 17
* 127 6383
= 6384 339
spec 6242 5 6243
refl 6382
law 6387
subst 6385 3962 6360 6386 6388
spec 6318 5 6319
subst 6359 6382 6361 6389 6390
subst 6359 6361 6350 6381 6391
= 6214 2661
refl 6211
law 6394
subst 6393 3960 6224 6244 6395
subst 6356 6357 6350 6392 6396
subst 6355 6211 6350 6397 6347
subst 6216 6353 6351 6354 6398
subst 6352 6212 6351 6399 6347
= 6198 1886
= 6197 1
* 598 3617
* 605 1436
= 6404 1
* 5 3960
* 17 6213
= 6407 70
refl 6406
law 6409
subst 6408 3960 6224 6244 6410
* 6360 17
* 6362 1
* 17 4631
= 6413 6414
spec 4144 598 4145
spec 6415 17 6416
* 3962 17
* 6383 127
= 6419 2700
refl 6418
law 6421
subst 6420 3962 6360 6386 6422
= 1 6419
* 6383 1
* 605 70
= 6425 6426
spec 6270 5 6271
spec 6427 17 6428
subst 6424 6418 6403 6429 6422
subst 6405 6418 6412 6423 6430
subst 6405 6412 6406 6417 6431
subst 6405 6406 6350 6411 6432
= 6197 4631
refl 6204
law 6435
subst 6434 69 3617 3618 6436
subst 6402 6403 6350 6433 6437
refl 6205
law 6439
subst 6401 6204 6350 6438 6440
subst 6210 6353 6351 6354 6441
subst 6210 6351 6212 6400 6442
subst 6210 6212 6207 6349 6443
mp 6208 6209 6444
intro 6445
mp 6202 6203 6446
intro 6447
mp 6196 1631 6448
intro 6449
gen 6450
mp 1167 1631 6451
intro 6452
dne 6453
mp 6187 1631 6454
intro 6455
gen 6456
mp 1170 1631 6457
intro 6458
dne 6459
mp 6179 1631 6460
intro 6461
gen 6462
mp 1220 1631 6463
intro 6464
dne 6465
intro 6466
intro 6467
gen 6468
gen 6469
gen 6470
gen 6471
mp 1227 6171 6472
intro 6473
spec 4747 1 1631
= 1197 1195
spec 4735 5 1631
+ 142 3953
= 1 6478
refl 1195
law 6480
subst 6479 1195 1197 1631 6481
mp 6476 6477 6482
intro 6483
mp 4737 6475 6484
intro 6485
mp 4749 1631 6486
intro 6487
gen 6488
mp 1200 1631 6489
intro 6490
dne 6491
mp 4740 1631 6492
intro 6493
gen 6494
mp 1203 1631 6495
intro 6496
dne 6497
intro 6498
gen 6499
gen 6500
gen 6501
mp 1217 6474 6502
intro 6503
= 5878 6172
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
= 6063 6180
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
+ 605 4773
= 6519 6189
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
* 809 5
+ 776 6527
* 809 1
+ 598 6529
= 6528 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
* 776 148
+ 605 6538
= 6539 6189
imp 6540 89
all 6541
imp 6542 89
spec 6535 150 1631
* 605 150
+ 598 6545
* 605 25
+ 142 6547
= 6546 6548
spec 6541 25 1631
= 6539 1
+ 598 6213
+ 6552 4752
* 776 142
+ 605 6554
* 776 17
+ 6555 6556
= 6557 1
+ 450 6383
+ 6559 4752
+ 598 5249
+ 6561 6556
= 6562 1
+ 4753 6383
+ 598 6556
+ 6565 5249
= 6566 1
+ 6180 6383
+ 450 4773
+ 6569 5249
= 6570 1
+ 6362 142
+ 6241 6572
* 776 150
+ 450 6574
= 1 6575
= 6575 1
+ 6241 6362
+ 142 6578
* 5 776
* 127 776
+ 6580 6581
+ 450 6582
= 6583 1
+ 142 6362
+ 6241 6585
+ 450 6581
+ 6580 6587
+ 6580 1
= 6588 6589
spec 2761 6362 2762
refl 6586
law 6592
subst 6590 6585 6572 6591 6593
+ 450 6589
+ 6580 1886
= 6595 6596
+ 598 8
+ 5 3411
= 6598 6599
all 6600
spec 34 142 1631
spec 6601 6241 6602
spec 6597 6362 6603
subst 6584 6586 6573 6594 6604
= 6575 1886
= 6574 1
* 605 42
* 776 2533
= 6609 1
+ 4631 6383
+ 4773 5249
= 6612 1
+ 6241 6383
+ 6580 5249
= 6615 6589
* 1 776
= 4775 6617
spec 66 605 1631
spec 6618 17 6619
refl 6614
law 6621
subst 6616 6383 6362 6620 6622
+ 1 5249
= 6612 6624
spec 6618 1 6619
refl 6611
law 6627
subst 6625 4631 6241 6626 6628
subst 6613 6614 6578 6623 6629
* 776 8
+ 4773 4775
= 6631 6632
* 809 8
+ 6527 6529
= 6634 6635
all 6636
spec 74 605 1631
spec 6637 1 6638
spec 6633 17 6639
subst 6610 6611 6578 6630 6640
= 6574 4775
+ 1 127
= 128 6643
spec 15 17 1631
spec 6644 1 6645
refl 6547
law 6647
subst 6642 25 42 6646 6648
subst 6607 6608 6578 6641 6649
refl 6548
law 6651
subst 6606 6547 6578 6650 6652
subst 6577 6579 6573 6605 6653
subst 6576 6548 6573 6654 6652
+ 6241 142
+ 6656 6362
+ 6580 450
+ 6658 6581
= 6659 1
+ 6658 1
= 6661 6596
* 17 809
+ 6663 5
+ 6664 1
+ 6663 8
= 6665 6666
all 6667
spec 23 6241 1631
spec 6668 142 6669
spec 6662 6362 6670
subst 6660 6586 6573 6594 6671
+ 6656 6383
+ 6658 5249
= 6674 6661
refl 6673
law 6676
subst 6675 6383 6362 6620 6677
= 6570 6624
= 6569 1
+ 142 6241
spec 2761 6241 2762
= 6569 1886
refl 6180
law 6684
subst 6683 4631 6241 6626 6685
subst 6680 6681 6656 6682 6686
refl 6568
law 6688
subst 6679 6180 6656 6687 6689
subst 6571 6673 6657 6678 6690
subst 6571 6657 6573 6672 6691
subst 6571 6573 6548 6655 6692
= 6566 6624
refl 6564
law 6695
subst 6694 4753 6180 1631 6696
subst 6567 6568 6548 6693 6697
+ 6362 450
+ 6250 6699
= 1 6566
+ 6250 450
+ 6702 6362
* 17 776
+ 6704 598
+ 6705 6581
= 6706 1
+ 450 6362
+ 6250 6708
+ 598 6581
+ 6704 6710
+ 6704 1
= 6711 6712
+ 1 598
= 3411 6714
spec 15 450 1631
spec 6715 6362 6716
refl 6709
law 6718
subst 6713 6708 6699 6717 6719
+ 6705 1
+ 6704 3411
= 6721 6722
* 127 809
+ 6724 5
+ 6725 1
+ 6724 8
= 6726 6727
all 6728
spec 23 6250 1631
spec 6729 450 6730
spec 6723 6362 6731
subst 6707 6709 6700 6720 6732
+ 6702 6383
+ 6705 5249
= 6735 6721
refl 6734
law 6737
subst 6736 6383 6362 6620 6738
= 6565 1
+ 450 6250
spec 6715 6250 6716
= 6565 3411
spec 6618 5 6619
refl 4753
law 6745
subst 6743 4752 6250 6744 6746
subst 6740 6741 6702 6742 6747
subst 6694 4753 6702 6748 6696
subst 6567 6734 6703 6739 6749
subst 6567 6703 6700 6733 6750
subst 6701 6564 6700 6751 6696
+ 6699 6250
+ 6581 598
+ 6754 6704
= 6755 1
+ 6362 6702
+ 6581 6712
+ 6581 1
+ 6704 6759
= 6758 6760
* 142 809
+ 6762 8
+ 6762 1
+ 5 6764
= 6763 6765
all 6766
spec 34 6362 1631
spec 6767 6250 6768
spec 6761 450 6769
+ 6362 6741
+ 598 6704
+ 6581 6772
= 6773 6759
refl 6771
law 6775
subst 6774 6741 6702 6742 6776
+ 6754 1
+ 6581 3411
= 6778 6779
+ 6762 5
+ 6781 1
= 6782 6763
all 6783
spec 23 6362 1631
spec 6784 450 6785
spec 6780 6250 6786
subst 6756 6771 6757 6777 6787
subst 6756 6757 6700 6770 6788
+ 6699 4752
+ 6754 6556
= 6791 6778
refl 6790
law 6793
subst 6792 4752 6250 6744 6794
+ 1 6556
= 6562 6796
= 6561 1
= 6561 3411
refl 6559
law 6800
subst 6799 6383 6362 6620 6801
subst 6798 6708 6699 6717 6802
refl 6560
law 6804
subst 6797 6559 6699 6803 6805
subst 6563 6790 6753 6795 6806
subst 6563 6753 6700 6789 6807
subst 6563 6700 6564 6752 6808
subst 6563 6564 6548 6698 6809
= 6557 6796
refl 6553
law 6812
subst 6811 6552 6559 1631 6813
subst 6558 6560 6548 6810 6814
+ 6291 598
+ 6250 6816
= 1 6557
+ 6816 6250
* 142 776
+ 6820 605
+ 6821 6704
= 6822 1
+ 6250 598
+ 6291 6824
+ 6820 6712
+ 6820 1
+ 6704 6827
= 6826 6828
* 450 809
+ 6830 8
+ 6830 1
+ 5 6832
= 6831 6833
all 6834
spec 34 6291 1631
spec 6835 6250 6836
spec 6829 598 6837
+ 598 6250
+ 6291 6839
+ 605 6704
+ 6820 6841
= 6842 6827
+ 605 1
+ 1 605
= 6844 6845
spec 15 598 1631
spec 6846 6250 6847
refl 6840
law 6849
subst 6843 6839 6824 6848 6850
+ 6821 1
+ 6820 6844
= 6852 6853
+ 6830 5
+ 6855 1
= 6856 6831
all 6857
spec 23 6291 1631
spec 6858 598 6859
spec 6854 6250 6860
subst 6823 6840 6825 6851 6861
subst 6823 6825 6817 6838 6862
+ 6816 4752
+ 6821 6556
= 6865 6852
refl 6864
law 6867
subst 6866 4752 6250 6744 6868
= 6555 1
+ 598 6291
spec 6846 6291 6847
= 6555 6844
spec 6618 127 6619
refl 6552
law 6875
subst 6873 6213 6291 6874 6876
subst 6870 6871 6816 6872 6877
subst 6811 6552 6816 6878 6813
subst 6558 6864 6819 6869 6879
subst 6558 6819 6817 6863 6880
subst 6818 6553 6817 6881 6813
+ 6250 6291
+ 598 6883
+ 6704 6820
+ 605 6885
= 6886 1
+ 6250 6871
+ 605 6820
+ 6704 6889
= 6890 6712
refl 6888
law 6892
subst 6891 6871 6816 6872 6893
+ 605 6712
+ 6704 6844
= 6895 6896
+ 776 8
+ 776 1
+ 5 6899
= 6898 6900
all 6901
spec 34 598 1631
spec 6902 6250 6903
spec 6897 6291 6904
subst 6887 6888 6817 6894 6905
= 6539 6844
= 6538 1
* 605 2533
* 776 2538
= 6910 1
+ 4752 6213
+ 6556 6554
= 6913 1
+ 6250 6213
+ 6704 6554
= 6916 6712
refl 6915
law 6918
subst 6917 6213 6291 6874 6919
+ 1 6554
= 6913 6921
refl 6912
law 6923
subst 6922 4752 6250 6744 6924
subst 6914 6915 6883 6920 6925
* 776 25
+ 6556 4775
= 6927 6928
spec 6637 5 6638
spec 6929 127 6930
subst 6911 6912 6883 6926 6931
= 6538 4775
refl 6545
law 6934
subst 6933 150 2533 2594 6935
subst 6908 6909 6883 6932 6936
refl 6546
law 6938
subst 6907 6545 6883 6937 6939
subst 6551 6884 6817 6906 6940
subst 6551 6817 6553 6882 6941
subst 6551 6553 6548 6815 6942
mp 6549 6550 6943
intro 6944
mp 6543 6544 6945
intro 6946
mp 6537 1631 6947
intro 6948
gen 6949
mp 6183 1631 6950
intro 6951
dne 6952
mp 6526 1631 6953
intro 6954
gen 6955
mp 6186 1631 6956
intro 6957
dne 6958
mp 6518 1631 6959
intro 6960
gen 6961
mp 1167 1631 6962
intro 6963
dne 6964
mp 6511 1631 6965
intro 6966
gen 6967
mp 1170 1631 6968
intro 6969
dne 6970
intro 6971
intro 6972
gen 6973
gen 6974
gen 6975
gen 6976
mp 1193 6504 6977
intro 6978
+ 127 161
= 1196 6980
imp 6981 89
all 6982
imp 6983 89
= 1196 161
imp 6985 89
all 6986
imp 6987 89
= 1163 2711
imp 6989 89
all 6990
imp 6991 89
= 1163 142
imp 6993 89
all 6994
imp 6995 89
imp 6992 6996
imp 1757 6997
= 1760 18
imp 6999 89
all 7000
imp 7001 89
imp 7002 1764
imp 1768 7003
all 7004
spec 1147 127 1631
spec 7005 17 7006
spec 6998 163 7007
= 163 163
spec 6986 5 1631
refl 163
law 7011
mp 7009 7010 7012
intro 7013
mp 6988 7008 7014
= 339 1149
spec 6982 1 1631
= 1 6980
refl 1149
law 7019
subst 7018 1149 1150 1631 7020
+ 0 1194
= 1 7022
= 7022 1
+ 0 2700
spec 3 2700 1631
= 7022 2
refl 1150
law 7028
subst 7027 339 2700 4252 7029
subst 7024 7025 2700 7026 7030
subst 7023 1150 2700 7031 7029
subst 3305 2700 1150 7032 4252
subst 3305 1150 1149 7021 7033
mp 7016 7017 7034
intro 7035
mp 6984 7015 7036
mp 1221 1631 7037
intro 7038
gen 7039
mp 1153 1631 7040
intro 7041
dne 7042
mp 343 1631 7043
intro 7044
gen 7045
mp 1156 1631 7046
intro 7047
dne 7048
intro 7049
gen 7050
gen 7051
mp 1160 6979 7052
intro 7053
+ 5 17
= 339 7055
imp 7056 89
all 7057
imp 7058 89
= 1196 18
imp 7060 89
all 7061
imp 7062 89
imp 7063 1668
imp 1749 7064
= 1163 18
imp 7066 89
all 7067
imp 7068 89
imp 7069 1757
imp 1753 7070
all 7071
spec 1142 17 1631
spec 7072 1 7073
spec 7065 5 7074
mp 1138 7075 1631
spec 2626 1 2627
subst 1668 8 13 7077 1631
mp 7059 7076 7078
intro 7079
intro 7080
gen 7081
gen 7082
gen 7083
mp 1148 7054 7084
intro 7085
+ 127 17
= 1196 7087
imp 7088 89
all 7089
+ 142 127
+ 7091 1
= 7092 142
imp 7093 89
all 7094
imp 7095 89
spec 102 142 1631
subst 1768 0 17 5760 7097
intro 7098
= 128 0
imp 7100 89
all 7101
imp 7102 89
spec 1043 17 1631
+ 127 142
+ 7105 1
+ 0 142
= 7106 7107
imp 7108 89
all 7109
imp 7110 89
+ 0 5
= 2770 7112
imp 7113 89
all 7114
imp 7115 89
= 143 0
imp 7117 89
all 7118
imp 7119 89
imp 7116 7120
+ 561 1
= 7122 18
imp 7123 89
all 7124
imp 7125 89
= 1886 17
imp 7127 89
all 7128
imp 7129 89
imp 7126 7130
all 7131
spec 181 17 1631
spec 7132 0 7133
spec 7121 127 7134
= 7092 7107
imp 7136 89
all 7137
imp 7138 89
= 7106 7091
imp 7140 89
all 7141
imp 7142 89
+ 142 450
+ 7144 1
+ 450 142
= 7145 7146
imp 7147 89
all 7148
imp 7149 89
+ 7146 1
= 7151 5
imp 7152 89
all 7153
imp 7154 89
= 7145 5
imp 7156 89
all 7157
imp 7158 89
imp 7155 7159
imp 7150 7160
+ 0 127
+ 450 598
+ 7163 1
= 7164 17
imp 7165 89
all 7166
imp 7167 89
= 7164 5
imp 7169 89
all 7170
imp 7171 89
imp 123 7172
imp 7168 7173
all 7174
+ 17 127
spec 140 7176 1631
spec 7175 7087 7177
spec 7161 7162 7178
= 7176 7087
= 7105 1
imp 7181 7159
spec 125 7176 1631
spec 7182 7087 7183
= 1 7091
spec 2559 17 2560
refl 7087
law 7187
subst 7185 7087 7176 7186 7188
mp 7180 7184 7189
mp 7143 7179 7190
= 143 7107
imp 7192 89
all 7193
imp 7194 89
= 7151 450
imp 7196 89
all 7197
imp 7198 89
imp 1890 7155
imp 7199 7200
+ 598 450
+ 7202 1
= 7203 17
imp 7204 89
all 7205
imp 7206 89
= 7203 5
imp 7208 89
all 7209
imp 7210 89
imp 123 7211
imp 7207 7212
all 7213
spec 140 7087 1631
spec 7214 127 7215
spec 7201 7162 7216
mp 7096 7217 1631
= 127 7162
imp 3137 1890
spec 125 127 1631
spec 7220 7162 7221
= 1 7107
spec 3 127 1631
refl 7162
law 7225
subst 7223 7162 127 7224 7226
mp 7219 7222 7227
mp 7195 7218 7228
mp 7139 7191 7229
mp 7111 7135 7230
mp 7103 7104 7231
mp 1069 7099 7232
intro 7233
= 5183 142
imp 7235 89
all 7236
imp 7237 89
= 7092 1161
imp 7239 89
all 7240
imp 7241 89
= 7151 3960
imp 7243 89
all 7244
imp 7245 89
+ 3960 1
= 7247 5
imp 7248 89
all 7249
imp 7250 89
imp 7251 7155
imp 7246 7252
spec 7214 1196 7215
spec 7253 127 7254
= 7087 1196
= 7091 1
imp 7257 7155
spec 125 7087 1631
spec 7258 1196 7259
= 1 1161
refl 1196
law 7262
subst 7261 1196 7087 1631 7263
mp 7256 7260 7264
mp 7242 7255 7265
= 4969 142
imp 7267 89
all 7268
imp 7269 89
= 5183 3953
imp 7271 89
all 7272
imp 7273 89
* 598 127
= 7247 7275
imp 7276 89
all 7277
imp 7278 89
+ 7275 1
= 7280 5
imp 7281 89
all 7282
imp 7283 89
imp 7284 7251
imp 7279 7285
+ 6213 1
= 7287 17
imp 7288 89
all 7289
imp 7290 89
= 7287 5
imp 7292 89
all 7293
imp 7294 89
imp 123 7295
imp 7291 7296
all 7297
spec 140 1196 1631
spec 7298 1194 7299
spec 7286 127 7300
= 1886 450
imp 7302 89
all 7303
imp 7304 89
= 3411 598
imp 7306 89
all 7307
imp 7308 89
= 7247 3962
imp 7310 89
all 7311
imp 7312 89
imp 123 7313
imp 7309 7314
= 6844 605
imp 7316 89
all 7317
imp 7318 89
+ 6383 1
= 7320 4752
imp 7321 89
all 7322
imp 7323 89
imp 123 7324
imp 7319 7325
all 7326
= 6899 127
imp 7328 89
all 7329
imp 7330 89
+ 6556 1
= 7332 163
imp 7333 89
all 7334
imp 7335 89
imp 123 7336
imp 7331 7337
all 7338
all 7339
spec 172 142 1631
spec 7340 142 7341
spec 7327 1 7342
spec 7315 5 7343
spec 107 142 1631
mp 7305 7344 7345
imp 373 365
spec 221 5 1631
spec 7347 1 7348
mp 215 7349 1631
mp 219 7346 7350
mp 7274 7301 7351
= 1194 127
= 3953 1
imp 7354 7284
spec 125 1194 1631
spec 7355 127 7356
mp 7353 7357 1631
mp 7270 7352 7358
mp 7238 7266 7359
mp 7096 7234 7360
mp 4327 1631 7361
intro 7362
= 1760 142
imp 7364 89
all 7365
imp 7366 89
spec 7365 1 1631
= 4733 7091
+ 1 3962
= 7370 2558
= 3962 142
imp 7371 7372
+ 1 6383
= 7374 13
= 6383 5
imp 7375 7376
all 7377
spec 46 1163 1631
spec 7378 127 7379
spec 7373 142 7380
= 5878 1
+ 3953 1163
+ 7275 3962
= 7384 1
* 450 25
* 598 150
= 7387 1
= 7387 1760
refl 7386
law 7390
subst 7389 25 5 1631 7391
subst 7388 1161 7091 1631 7392
= 1 7387
* 598 128
+ 7275 1760
= 7395 7396
* 605 8
+ 4752 4631
= 7398 7399
all 7400
spec 74 450 1631
spec 7401 17 7402
spec 7397 1 7403
subst 7394 7386 7383 7404 7391
subst 7385 7386 7091 7393 7405
= 5878 7370
= 1 7275
refl 3953
law 7409
subst 7408 3953 142 1631 7410
refl 4733
law 7412
subst 7407 142 3953 7411 7413
subst 7382 7383 7091 7406 7414
mp 7369 7381 7415
mp 4324 7368 7416
intro 7417
mp 7367 1631 7418
intro 7419
gen 7420
mp 122 1631 7421
intro 7422
dne 7423
mp 4327 1631 7424
intro 7425
mp 215 7363 7426
intro 7427
dne 7428
mp 4327 1631 7429
intro 7430
gen 7431
mp 7090 1631 7432
intro 7433
dne 7434
mp 1749 1631 7435
intro 7436
gen 7437
mp 342 1631 7438
intro 7439
dne 7440
intro 7441
intro 7442
gen 7443
gen 7444
gen 7445
mp 1143 7086 7446
intro 7447
mp 1114 1631 1631
intro 7449
intro 7450
mp 1116 1631 7451
intro 7452
dne 7453
mp 369 1631 1631
intro 7455
intro 7456
mp 1113 7454 7457
intro 7458
dne 7459
mp 369 1631 7460
mp 1116 1631 5929
intro 7462
dne 7463
mp 502 1631 7464
imp 583 502
imp 454 7466
all 7467
imp 7468 89
imp 3630 7469
imp 7470 89
imp 7471 89
imp 3750 7472
mp 7471 1631 1631
intro 7474
intro 7475
mp 7473 1631 7476
intro 7477
dne 7478
mp 7468 1631 1631
intro 7480
intro 7481
mp 7470 7479 7482
intro 7483
dne 7484
spec 7467 1 7485
mp 583 7486 1631
mp 502 7487 1631
intro 7488
intro 7489
gen 7490
mp 1120 7465 7491
intro 7492
mp 1123 7461 7493
intro 7494
intro 7495
gen 7496
gen 7497
gen 7498
mp 1130 7448 7499
intro 7500
imp 1083 89
all 7502
imp 7503 89
imp 4961 89
all 7505
imp 7506 89
spec 7505 1 1631
imp 1263 4961
imp 1304 4992
all 7510
imp 5086 5019
all 7512
all 7513
spec 1087 127 1631
spec 7514 17 7515
spec 7511 5 7516
spec 7509 1 7517
mp 1059 7518 1631
mp 1083 7508 7519
intro 7520
mp 7507 1631 7521
intro 7522
gen 7523
mp 1061 1631 7524
intro 7525
dne 7526
mp 7504 1631 7527
intro 7528
gen 7529
mp 1064 5662 7530
intro 7531
dne 7532
mp 1106 1631 7533
intro 7534
= 5 5
imp 206 7536
+ 59 17
= 7538 17
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 201 7543
imp 7544 89
imp 330 7545
imp 7546 89
imp 7537 7547
imp 7548 89
spec 1104 5 1631
intro 2656
mp 7537 1631 7551
mp 7546 7552 5729
intro 7553
mp 7549 7550 7554
intro 7555
mp 1106 1631 7556
intro 7557
mp 207 7535 7558
intro 7559
dne 7560
gen 7561
gen 7562
mp 1108 7501 7563
intro 7564
mp 1071 1631 5764
mp 509 1631 5757
spec 1074 5 1631
mp 1058 1631 5101
intro 7569
dne 7570
mp 1056 7568 7571
intro 7572
mp 1076 7567 7573
intro 7574
intro 7575
mp 1080 7566 7576
intro 7577
intro 7578
gen 7579
gen 7580
gen 7581
gen 7582
mp 1088 7565 7583
intro 7584
spec 423 1 1631
mp 330 7586 1631
imp 4868 89
all 7588
imp 7589 89
imp 4881 89
all 7591
imp 7592 89
subst 1090 5 208 1631 2656
= 7 183
imp 7595 89
all 7596
imp 7597 89
+ 1029 5
= 7599 142
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7598 7604
imp 7605 89
imp 7606 89
all 7607
spec 401 1 1631
spec 400 17 7609
+ 2166 1
= 7611 450
imp 7612 89
imp 4490 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
= 7 649
imp 7622 89
all 7623
imp 7624 89
+ 654 1
= 7626 598
imp 7627 89
imp 7625 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
spec 7634 1 1631
imp 672 7601
imp 7638 89
spec 7616 5 1631
mp 672 1631 1631
mp 7600 7641 1631
intro 7642
mp 7639 7640 7643
intro 7644
mp 7618 7637 7645
intro 7646
mp 7636 1631 7647
intro 7648
gen 7649
mp 7602 1631 7650
intro 7651
dne 7652
intro 7653
mp 7603 1631 1631
intro 7655
intro 7656
mp 7605 1631 7657
intro 7658
dne 7659
mp 7603 7654 7660
intro 7661
mp 7598 1631 1631
intro 7663
intro 7664
mp 7605 1631 7665
intro 7666
dne 7667
mp 7598 7662 7668
intro 7669
mp 7606 7670 1631
mp 7621 1631 7671
intro 7672
gen 7673
mp 7608 7610 7674
intro 7675
dne 7676
subst 7593 208 5 7594 7677
mp 7590 1631 7678
intro 7679
gen 7680
mp 211 7587 7681
intro 7682
dne 7683
intro 7684
gen 7685
gen 7686
mp 1068 7585 7687
intro 7688
mp 102 1631 4079
spec 92 1 1631
mp 92 1631 7691
intro 1631
intro 7693
gen 7694
mp 1047 7692 7695
intro 7696
mp 1050 7690 7697
intro 7698
gen 7699
mp 1054 7689 7700
intro 7701
spec 229 1 1631
spec 228 0 7703
mp 1042 7704 1631
mp 112 7705 5656
intro 7706
gen 7707
mp 1044 7702 7708
intro 7709
imp 3012 89
= 127 657
imp 7712 89
imp 1813 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
s 3138
= 7 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 5
= 127 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
imp 7732 89
all 7733
= 450 274
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 272 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
all 7744
spec 421 5 1631
spec 7745 1 7746
spec 419 127 7747
= 142 3124
imp 7749 89
imp 2115 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
spec 7753 1 1631
= 142 255
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 253 7761
imp 7762 89
= 598 274
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 272 7768
imp 7769 89
= 598 293
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 291 7775
imp 7776 89
imp 7770 7777
imp 1584 7778
all 7779
all 7780
= 184 1589
imp 7782 89
all 7783
imp 7784 89
+ 1594 17
= 142 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 89
imp 7781 7794
imp 7795 89
imp 7796 89
imp 7763 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
spec 1811 17 1631
* 51 17
s 7804
= 247 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 51
= 127 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
* 285 142
s 7819
= 284 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 282
= 450 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
imp 833 7833
imp 998 7834
all 7835
all 7836
imp 7837 7733
imp 7838 89
imp 7839 89
imp 7818 7840
imp 7841 89
spec 7800 5 1631
mp 7818 1631 1631
= 751 1855
imp 7845 89
all 7846
imp 7847 89
= 7 470
imp 7849 89
all 7850
imp 7851 89
* 1 470
+ 7853 5
= 598 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
+ 2167 1
* 3272 450
s 7863
= 7862 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 2166
= 598 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7861 7877
imp 7848 7878
* 285 598
s 7880
= 284 7881
imp 7882 89
all 7883
imp 7884 89
* 1 7881
+ 7886 282
= 605 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7885 7892
imp 7893 89
imp 614 7894
imp 3092 7895
all 7896
spec 7897 5 1631
spec 7879 1 7898
= 6844 1786
imp 7900 89
all 7901
imp 7902 89
= 6899 5
imp 7904 89
all 7905
imp 7906 89
imp 7907 4506
imp 5222 7908
= 648 17
imp 7910 89
all 7911
imp 7912 89
imp 123 5386
imp 7913 7914
all 7915
spec 140 6 1631
spec 7916 598 7917
spec 7909 859 7918
mp 998 7919 1631
spec 117 598 1631
mp 7903 7920 7921
mp 2903 7899 7922
mp 833 7923 1631
intro 7924
intro 7925
gen 7926
gen 7927
mp 7837 1631 7928
mp 7732 7929 1631
intro 7930
mp 7839 7844 7931
intro 7932
mp 7842 7843 7933
intro 7934
mp 7802 7803 7935
intro 7936
mp 1813 1631 7937
+ 1003 1
* 2907 17
s 7940
= 7939 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 1002
= 127 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
= 648 7941
imp 7955 89
all 7956
imp 7957 89
+ 7946 142
= 127 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
* 3020 127
s 7967
= 2067 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 450
= 142 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
= 7 7968
imp 7982 89
all 7983
imp 7984 89
+ 7973 5
= 142 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
imp 7993 3137
imp 7981 7994
* 3096 142
s 7996
= 184 7997
imp 7998 89
all 7999
imp 8000 89
* 1 7997
+ 8002 17
= 450 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8001 8008
imp 8009 89
= 7 7997
imp 8011 89
all 8012
imp 8013 89
+ 8002 5
= 450 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
imp 8022 119
imp 8010 8023
all 8024
= 184 470
imp 8026 89
all 8027
imp 8028 89
+ 7853 17
= 598 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 7861 119
imp 8037 8038
all 8039
all 8040
= 605 548
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 546 8046
imp 8047 89
= 605 703
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 702 8053
imp 8054 89
imp 8055 119
imp 8048 8056
all 8057
all 8058
all 8059
spec 716 17 1631
spec 8060 5 8061
spec 8041 647 8062
spec 8025 127 8063
spec 7995 657 8064
mp 7966 8065 1631
= 2067 649
imp 8067 89
all 8068
imp 8069 89
= 5515 859
imp 8071 89
all 8072
imp 8073 89
* 859 127
s 8075
= 7 8076
imp 8077 89
all 8078
imp 8079 89
* 1 8076
+ 8081 5
= 142 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
+ 1589 1
= 8090 7968
imp 8091 89
all 8092
imp 8093 89
+ 7973 1588
= 142 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8089 8102
imp 8074 8103
imp 2903 7834
all 8105
spec 8106 142 1631
spec 8104 1 8107
spec 107 647 1631
mp 8070 8108 8109
mp 7732 8110 1631
mp 7954 8066 8111
mp 7712 7938 8112
intro 8113
mp 7715 7756 8114
intro 8115
mp 7755 1631 8116
intro 8117
gen 8118
mp 7734 7748 8119
intro 8120
dne 8121
intro 8122
mp 982 1631 1631
intro 8124
intro 8125
mp 984 1631 8126
intro 8127
dne 8128
mp 982 8123 8129
intro 8130
mp 866 1631 1631
intro 8132
intro 8133
mp 984 1631 8134
intro 8135
dne 8136
mp 866 8131 8137
intro 8138
mp 985 1631 1631
intro 8140
intro 8141
mp 987 1631 8142
intro 8143
dne 8144
mp 985 8139 8145
intro 8146
mp 262 1631 1631
intro 8148
intro 8149
mp 987 1631 8150
intro 8151
dne 8152
mp 262 8147 8153
intro 8154
mp 988 8155 1631
mp 7718 1631 8156
intro 8157
gen 8158
mp 990 1631 8159
intro 8160
dne 8161
mp 7711 1631 8162
intro 8163
gen 8164
mp 993 1631 8165
intro 8166
dne 8167
intro 8168
gen 8169
gen 8170
mp 1039 7710 8171
intro 8172
= 5 51
= 17 51
= 648 7805
imp 8176 89
all 8177
imp 8178 89
+ 7810 142
= 127 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8179 8185
imp 8186 89
= 7 7805
imp 8188 89
all 8189
imp 8190 89
+ 7810 5
= 127 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 5166
imp 8187 8200
* 51 127
s 8202
= 184 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 17
= 142 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 7 8203
imp 8217 89
all 8218
imp 8219 89
+ 8208 5
= 142 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8228 119
imp 8216 8229
all 8230
= 598 548
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 546 8236
imp 8237 89
= 598 703
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 702 8243
imp 8244 89
imp 8245 119
imp 8238 8246
all 8247
all 8248
all 8249
spec 716 5 1631
spec 8250 1 8251
spec 714 0 8252
spec 8231 17 8253
spec 8201 51 8254
mp 956 8255 1631
mp 262 8256 1631
intro 8257
mp 956 1631 1631
intro 8259
intro 8260
mp 958 1631 8261
intro 8262
dne 8263
mp 956 8258 8264
intro 8265
mp 304 1631 1631
intro 8267
intro 8268
mp 958 1631 8269
intro 8270
dne 8271
mp 304 8266 8272
intro 8273
mp 959 1631 1631
intro 8275
intro 8276
mp 961 1631 8277
intro 8278
dne 8279
mp 959 8274 8280
intro 8281
mp 961 1631 8150
intro 8283
dne 8284
mp 262 8282 8285
intro 8286
mp 962 8287 1631
mp 8175 1631 8288
intro 8289
gen 8290
mp 964 1631 8291
intro 8292
dne 8293
mp 8174 1631 8294
intro 8295
gen 8296
mp 967 1631 8297
intro 8298
dne 8299
intro 8300
gen 8301
mp 970 8173 8302
intro 8303
= 51 1
imp 8305 89
imp 933 8306
spec 204 51 1631
spec 8307 1 8308
mp 933 1631 1631
intro 8310
intro 8311
mp 940 1631 8312
intro 8313
dne 8314
mp 933 8309 8315
subst 935 1 51 1631 2997
mp 8305 8316 8317
intro 8318
spec 928 1 1631
mp 926 8320 1631
mp 927 8319 8321
intro 8322
intro 8323
gen 8324
mp 944 8304 8325
intro 8326
spec 921 1 1631
spec 920 51 8328
mp 926 8329 1631
mp 97 8330 3770
intro 8331
gen 8332
mp 929 8327 8333
intro 8334
imp 365 1306
imp 136 8336
spec 229 5 1631
spec 8337 1 8338
imp 207 136
imp 1138 8340
spec 911 5 1631
spec 8341 1 8342
mp 908 8343 1631
mp 207 8344 1631
mp 123 8339 8345
spec 911 1 1631
spec 910 5 8347
mp 369 8348 1631
mp 3798 8349 1631
mp 219 8346 8350
mp 119 1631 8351
intro 8352
subst 119 0 5 4073 1631
intro 8354
= 48 17
imp 8356 89
all 8357
imp 8358 89
spec 917 5 1631
subst 502 1 0 1631 1631
mp 8359 8360 8361
mp 1089 8355 8362
subst 935 1 5 8363 2997
mp 119 1631 8364
intro 8365
mp 207 8353 8366
intro 8367
dne 8368
mp 119 1631 8369
intro 8370
subst 1306 0 1 5725 1631
intro 8372
spec 917 1 1631
subst 369 5 0 1631 1631
mp 916 8374 8375
mp 206 8373 8376
mp 119 1631 8377
intro 8378
mp 3798 8371 8379
intro 8380
dne 8381
intro 8382
intro 8383
gen 8384
gen 8385
mp 922 8335 8386
intro 8387
spec 49 1 1631
= 1 5118
refl 48
law 8391
subst 8390 48 5 1631 8392
subst 1306 48 0 8389 8393
mp 1089 1631 8394
intro 8395
gen 8396
mp 915 1631 8397
intro 8398
dne 8399
intro 8400
gen 8401
mp 918 8388 8402
intro 8403
= 4861 17
imp 8405 89
all 8406
imp 8407 89
= 128 163
imp 8409 89
all 8410
imp 8411 89
= 143 161
imp 8413 89
all 8414
imp 8415 89
= 162 5
imp 8417 89
all 8418
imp 8419 89
imp 8420 721
imp 8416 8421
imp 123 1890
imp 7130 8423
all 8424
spec 140 17 1631
spec 8425 70 8426
spec 8422 5 8427
= 143 1194
imp 8429 89
all 8430
imp 8431 89
imp 330 8432
spec 360 17 1631
spec 8433 1 8434
mp 330 8435 5661
mp 8412 8428 8436
imp 6136 8420
spec 125 70 1631
spec 8438 5 8439
mp 905 8440 1631
mp 8408 8437 8441
intro 8442
= 163 339
subst 8444 1 0 1631 3738
subst 6136 4901 0 4917 8445
subst 1306 70 0 8446 6149
mp 1089 1631 8447
intro 8448
mp 207 8443 8449
mp 132 1631 8450
intro 8451
gen 8452
mp 907 1631 8453
intro 8454
dne 8455
intro 8456
intro 8457
gen 8458
gen 8459
mp 912 8404 8460
intro 8461
imp 994 89
all 8463
imp 8464 89
imp 903 8465
all 8466
imp 968 89
all 8468
imp 8469 89
ind 903
spec 8468 51 1631
mp 316 8472 1631
intro 8473
mp 8470 8471 8474
imp 2958 89
all 8476
imp 8477 89
spec 8476 58 1631
* 649 127
s 8480
+ 8481 1
= 8482 2909
imp 8483 89
all 8484
imp 8485 89
+ 2914 8480
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 2906 8495
imp 8496 89
imp 8497 89
imp 262 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 1028 8506
spec 899 5 1631
spec 8507 1 8508
mp 858 8509 1631
mp 897 8479 8510
intro 8511
mp 8478 1631 8512
intro 8513
gen 8514
mp 902 1631 8515
intro 8516
dne 8517
intro 8518
gen 8519
mp 8467 8475 8520
mp 904 8462 8521
intro 8522
* 649 142
s 8524
+ 8525 1
= 8526 2909
imp 8527 89
all 8528
imp 8529 89
+ 2914 8524
= 17 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
imp 8538 89
imp 2906 8539
imp 8540 89
imp 8541 89
imp 262 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
* 859 450
s 8551
+ 8552 1
= 8553 3022
imp 8554 89
all 8555
imp 8556 89
+ 3027 8551
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 8565 89
imp 3019 8566
imp 8567 89
imp 8568 89
imp 262 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
= 7 467
imp 8578 89
all 8579
imp 8580 89
* 1 467
+ 8582 5
= 598 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
imp 8590 281
imp 3016 8591
all 8592
all 8593
imp 8594 89
imp 8565 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 614 281
imp 3092 8603
all 8604
all 8605
imp 8606 89
imp 3111 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
* 384 17
= 809 778
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 775 8621
imp 8622 89
imp 8623 281
imp 769 8624
all 8625
all 8626
imp 8627 89
imp 765 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
all 8636
all 8637
spec 801 5 1631
spec 8638 1 8639
spec 799 384 8640
spec 8615 8616 8641
* 1786 598
s 8643
+ 8644 1
= 8645 3098
imp 8646 89
all 8647
imp 8648 89
+ 3103 8643
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
imp 8657 89
imp 3095 8658
imp 8659 89
imp 8660 89
imp 262 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
s 1847
= 184 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 301
all 8675
all 8676
* 1855 605
s 8678
+ 8679 1
s 1855
* 8681 5
s 8682
= 8680 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 8678
= 17 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
imp 8696 89
imp 8677 8697
imp 8698 89
imp 8699 89
imp 262 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
= 127 255
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 253 8713
imp 8714 89
= 450 293
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 291 8720
imp 8721 89
imp 7741 8722
imp 3092 8723
all 8724
all 8725
= 127 8650
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8649 8731
imp 8732 89
imp 8733 89
imp 8726 8734
imp 8735 89
imp 8736 89
imp 8715 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
spec 8706 5 1631
spec 8740 1 1631
= 247 8203
imp 8745 89
all 8746
imp 8747 89
+ 8208 51
= 142 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
= 317 859
imp 8757 89
all 8758
imp 8759 89
= 317 1786
imp 8761 89
all 8762
imp 8763 89
* 51 142
s 8765
= 7 8766
imp 8767 89
all 8768
imp 8769 89
* 1 8766
+ 8771 5
= 450 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8770 8777
imp 8778 89
imp 8779 8199
imp 8764 8780
spec 8593 0 1631
spec 8781 51 8782
spec 321 450 1631
mp 8760 8783 8784
mp 8756 8785 1631
mp 262 1631 8786
= 5 605
imp 8788 89
* 285 450
s 8790
= 284 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 282
= 598 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
+ 285 1
= 8805 1855
imp 8806 89
all 8807
imp 8808 89
+ 3272 1
= 8810 1899
imp 8811 89
all 8812
imp 8813 89
* 3272 598
s 8815
= 7 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 5
= 605 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
* 3272 142
s 8830
= 7 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 5
= 450 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
imp 8829 8844
imp 8814 8845
imp 785 8590
imp 8674 8847
all 8848
spec 8849 6 1631
spec 8846 58 8850
= 8810 6
imp 8852 89
all 8853
imp 8854 89
imp 4506 8855
spec 190 6 1631
spec 8856 605 8857
mp 1584 8858 1631
mp 8809 8851 8859
* 384 598
s 8861
= 7 8862
imp 8863 89
all 8864
imp 8865 89
* 1 8862
+ 8867 5
= 605 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8866 8873
imp 8874 89
= 7862 8816
imp 8876 89
all 8877
imp 8878 89
+ 8821 2166
= 605 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 8879 8885
imp 8886 89
imp 8875 8887
imp 5248 8888
* 285 605
s 8890
= 284 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 282
= 776 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
imp 785 8904
imp 1851 8905
all 8906
spec 8907 5 1631
spec 8889 1 8908
mp 1584 8909 1631
all 8849
s 1891
= 184 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 819
all 8917
all 8918
= 751 1899
imp 8920 89
all 8921
imp 8922 89
imp 710 8875
imp 8923 8924
imp 8919 8925
s 2116
= 184 8927
imp 8928 89
all 8929
imp 8930 89
* 183 809
s 8932
= 7 8933
imp 8934 89
all 8935
imp 8936 89
* 1 8933
+ 8938 5
= 1847 8939
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8937 8944
imp 8945 89
imp 8946 785
imp 8931 8947
all 8948
all 8949
imp 8590 785
imp 8674 8951
imp 8950 8952
all 8953
* 183 1847
s 8955
= 7 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 5
= 1891 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
imp 8969 818
imp 597 8970
all 8971
all 8972
imp 614 818
imp 826 8974
imp 8973 8975
all 8976
all 8977
* 183 1891
s 8979
= 7 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 5
= 2116 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
= 1847 607
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 604 8998
imp 8999 89
imp 8993 9000
imp 597 9001
all 9002
all 9003
= 776 729
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 727 9009
imp 9010 89
imp 9011 8946
imp 826 9012
imp 9004 9013
all 9014
all 9015
all 9016
* 183 2116
s 9018
= 7 9019
imp 9020 89
all 9021
imp 9022 89
v n13
* 1 9019
+ 9025 5
= 9024 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9023 9031
imp 9032 89
imp 9033 614
imp 597 9034
all 9035
all 9036
imp 833 8969
imp 826 9038
imp 9037 9039
all 9040
all 9041
all 9042
all 9043
v n14
= 9045 811
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 808 9050
imp 9051 89
imp 9052 614
imp 597 9053
all 9054
all 9055
= 2116 607
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 604 9061
imp 9062 89
imp 833 9063
imp 826 9064
imp 9056 9065
all 9066
all 9067
all 9068
all 9069
all 9070
spec 842 450 1631
spec 9071 142 9072
spec 9044 127 9073
spec 9017 17 9074
spec 8978 1786 9075
spec 8954 5 9076
spec 8926 1 9077
mp 8911 9078 1631
mp 3016 9079 1631
mp 281 9080 1631
mp 8590 8910 9081
mp 8804 8860 9082
intro 9083
= 25 776
imp 9085 89
all 9086
imp 9087 89
imp 1307 4506
imp 136 9089
spec 225 5 1631
spec 9090 605 9091
= 751 6
imp 9093 89
all 9094
imp 9095 89
imp 9096 136
spec 353 5 1631
spec 9097 605 9098
mp 3016 9099 1631
mp 9088 9092 9100
mp 8789 9101 1631
mp 1584 9084 9102
mp 300 1631 9103
intro 9104
* 6 17
s 9106
+ 9107 1
s 6
* 9109 142
s 9110
= 9108 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 9106
= 450 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
subst 1090 5 605 1631 2656
+ 1901 1
s 1899
* 9127 142
s 9128
= 9126 9129
imp 9130 89
all 9131
imp 9132 89
* 1 9129
+ 9134 1900
= 450 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9133 9140
imp 9141 89
* 1855 127
s 9143
= 7 9144
imp 9145 89
all 9146
imp 9147 89
* 1 9144
+ 9149 5
= 142 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9148 9155
imp 9156 89
= 5528 9144
imp 9158 89
all 9159
imp 9160 89
+ 9149 605
= 142 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9161 9167
imp 9168 89
+ 1855 1
* 1899 142
s 9171
= 9170 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 776
= 450 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
= 7 9172
imp 9186 89
all 9187
imp 9188 89
+ 9177 5
= 450 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9189 9195
imp 9196 89
imp 9197 5559
imp 9185 9198
* 8670 450
s 9200
= 184 9201
imp 9202 89
all 9203
imp 9204 89
* 1 9201
+ 9206 17
= 598 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 9205 9212
imp 9213 89
= 7 9201
imp 9215 89
all 9216
imp 9217 89
+ 9206 5
= 598 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9218 9224
imp 9225 89
imp 9226 119
imp 9214 9227
all 9228
= 184 8862
imp 9230 89
all 9231
imp 9232 89
+ 8867 17
= 605 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9233 9239
imp 9240 89
imp 8875 119
imp 9241 9242
all 9243
all 9244
= 776 548
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 546 9250
imp 9251 89
= 776 703
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 702 9257
imp 9258 89
imp 9259 119
imp 9252 9260
all 9261
all 9262
all 9263
spec 716 127 1631
spec 9264 17 9265
spec 9245 605 9266
spec 9229 598 9267
spec 9199 1 9268
* 1855 450
s 9270
= 5528 9271
imp 9272 89
all 9273
imp 9274 89
* 1 9271
+ 9276 605
= 598 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9275 9282
imp 9283 89
= 9170 1855
imp 9285 89
all 9286
imp 9287 89
+ 1899 1
= 9289 1899
imp 9290 89
all 9291
imp 9292 89
* 1899 598
s 9294
= 7 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 5
= 605 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
imp 9308 9197
imp 9293 9309
spec 8849 605 1631
spec 9310 598 9311
spec 107 1786 1631
mp 9288 9312 9313
mp 9284 9314 1631
mp 9169 9269 9315
= 184 511
imp 9317 89
all 9318
imp 9319 89
* 1 511
+ 9321 17
= 450 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9320 9327
imp 9328 89
subst 9329 5 605 1631 1631
mp 9157 9316 9330
subst 9142 598 1 9331 1631
subst 9124 605 5 9125 9332
mp 300 1631 9333
intro 9334
mp 8789 9105 9335
intro 9336
dne 9337
intro 9338
intro 9339
gen 9340
gen 9341
mp 3019 1631 9342
mp 8565 9343 1631
intro 9344
mp 8568 8787 9345
intro 9346
mp 8571 8744 9347
intro 9348
mp 8742 8743 9349
intro 9350
intro 9351
mp 8594 1631 1631
intro 9353
intro 9354
mp 8596 1631 9355
intro 9356
dne 9357
mp 8594 9352 9358
intro 9359
mp 8565 1631 1631
intro 9361
intro 9362
mp 8596 1631 9363
intro 9364
dne 9365
mp 8565 9360 9366
intro 9367
mp 8597 9368 1631
mp 8708 1631 9369
intro 9370
gen 9371
mp 8599 1631 9372
intro 9373
dne 9374
mp 8669 1631 9375
intro 9376
gen 9377
mp 8602 8642 9378
intro 9379
dne 9380
intro 9381
mp 765 1631 1631
intro 9383
intro 9384
mp 848 1631 9385
intro 9386
dne 9387
mp 765 9382 9388
intro 9389
mp 846 1631 1631
intro 9391
intro 9392
mp 848 1631 9393
intro 9394
dne 9395
mp 846 9390 9396
intro 9397
mp 849 1631 1631
intro 9399
intro 9400
mp 851 1631 9401
intro 9402
dne 9403
mp 849 9398 9404
intro 9405
mp 851 1631 8150
intro 9407
dne 9408
mp 262 9406 9409
intro 9410
mp 852 9411 1631
mp 8577 1631 9412
intro 9413
gen 9414
mp 854 1631 9415
intro 9416
dne 9417
mp 8550 1631 9418
intro 9419
gen 9420
mp 857 1631 9421
intro 9422
dne 9423
intro 9424
gen 9425
gen 9426
mp 900 8523 9427
intro 9428
* 384 605
s 9430
= 7 9431
imp 9432 89
all 9433
imp 9434 89
* 1 9431
+ 9436 5
= 776 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9435 9442
imp 9443 89
imp 9444 89
all 9445
imp 818 89
all 9447
imp 9448 89
= 1847 274
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 272 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
all 9459
spec 421 598 1631
spec 9460 450 9461
spec 9449 5 9462
= 184 9431
imp 9464 89
all 9465
imp 9466 89
+ 9436 17
= 776 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9467 9473
imp 9474 89
* 647 776
s 9476
= 7 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 5
= 809 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
* 647 598
s 9491
= 184 9492
imp 9493 89
all 9494
imp 9495 89
* 1 9492
+ 9497 17
= 605 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9496 9503
imp 9504 89
= 7 9492
imp 9506 89
all 9507
imp 9508 89
+ 9497 5
= 605 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
imp 9517 119
imp 9505 9518
* 649 605
s 9520
= 184 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 17
= 776 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
= 7 9521
imp 9535 89
all 9536
imp 9537 89
+ 9526 5
= 776 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 119
imp 9534 9547
all 9548
* 384 776
s 9550
= 184 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 17
= 809 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
= 7 9551
imp 9565 89
all 9566
imp 9567 89
+ 9556 5
= 809 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9568 9574
imp 9575 89
imp 9576 119
imp 9564 9577
all 9578
all 9579
= 1847 548
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 546 9585
imp 9586 89
= 1847 703
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 702 9592
imp 9593 89
imp 9594 119
imp 9587 9595
all 9596
all 9597
all 9598
spec 716 450 1631
spec 9599 142 9600
spec 9580 17 9601
spec 9549 1 9602
spec 9519 5 9603
= 751 142
imp 9605 89
all 9606
imp 9607 89
= 648 450
imp 9609 89
all 9610
imp 9611 89
imp 9490 9517
imp 9612 9613
imp 769 8947
all 9615
spec 9616 17 1631
spec 9614 1 9617
mp 9608 9618 1631
mp 9444 9619 1631
mp 7861 9604 9620
mp 8037 9621 1631
subst 9490 1 5 9622 1631
mp 9475 1631 9623
intro 9624
gen 9625
mp 9446 9463 9626
intro 9627
dne 9628
intro 9629
intro 9630
intro 9631
gen 9632
gen 9633
gen 9634
gen 9635
gen 9636
gen 9637
gen 9638
mp 843 9429 9639
intro 9640
imp 449 369
imp 330 9642
all 9643
+ 450 17
+ 9645 1
= 9646 5
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9644 9651
imp 9652 89
imp 9653 89
imp 330 9654
imp 9655 89
imp 9656 89
all 9657
+ 598 127
+ 9659 1
= 9660 5
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 372 9665
imp 9666 89
imp 9667 89
imp 330 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
spec 382 128 1631
spec 9673 5 9674
imp 818 281
imp 998 9676
all 9677
all 9678
imp 9679 89
imp 1520 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 785 736
imp 769 9689
all 9690
all 9691
imp 9692 89
all 9693
= 8 450
imp 9695 89
all 9696
imp 9697 89
imp 9698 369
imp 330 9699
all 9700
imp 818 736
imp 998 9702
all 9703
all 9704
imp 9705 89
all 9706
imp 9707 89
imp 3419 9708
imp 9701 9709
imp 330 9710
= 6844 5
imp 9712 89
all 9713
imp 9714 89
imp 8946 736
imp 597 9716
all 9717
all 9718
imp 9719 89
all 9720
imp 9721 89
imp 9715 9722
imp 372 9723
imp 330 9724
all 9725
= 1891 607
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 604 9731
imp 9732 89
imp 9733 736
imp 597 9734
all 9735
all 9736
imp 9737 89
all 9738
imp 9739 89
imp 7907 9740
imp 372 9741
imp 330 9742
all 9743
all 9744
spec 749 142 1631
spec 9745 127 9746
spec 9726 17 9747
spec 9711 1 9748
mp 330 9749 1631
mp 9644 9750 1631
= 1886 9645
imp 9752 89
all 9753
imp 9754 89
= 3411 9659
imp 9756 89
all 9757
imp 9758 89
imp 9664 3419
imp 9759 9760
= 6844 17
imp 9762 89
all 9763
imp 9764 89
imp 123 9715
imp 9765 9766
all 9767
spec 140 142 1631
spec 9768 2711 9769
spec 9761 1 9770
= 2711 2711
spec 9753 5 1631
refl 2711
law 9774
mp 9772 9773 9775
intro 9776
mp 9755 9771 9777
mp 9650 9778 1631
mp 1890 9751 9779
imp 8946 281
imp 1584 9781
all 9782
all 9783
imp 9784 89
imp 2309 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
= 648 8481
imp 9794 89
all 9795
imp 9796 89
* 1 8481
+ 9798 142
= 5 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
= 142 8583
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 8581 9811
imp 9812 89
= 127 8583
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 8581 9818
imp 9819 89
imp 9813 9820
imp 998 9821
all 9822
all 9823
imp 9824 89
imp 9806 9825
imp 9826 89
imp 9827 89
all 9828
imp 9698 502
imp 330 9830
all 9831
imp 5434 583
imp 330 9833
all 9834
* 859 142
s 9836
= 184 9837
imp 9838 89
all 9839
imp 9840 89
* 1 9837
+ 9842 17
= 5 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
= 450 607
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 604 9855
imp 9856 89
imp 9857 621
imp 1584 9858
all 9859
all 9860
imp 9861 89
imp 9850 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 365 9867
imp 9835 9868
imp 579 9869
imp 365 454
imp 330 9871
all 9872
= 5 8030
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 8029 9878
imp 9879 89
= 598 778
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 775 9885
imp 9886 89
= 127 778
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 775 9892
imp 9893 89
imp 9887 9894
imp 597 9895
all 9896
all 9897
imp 9898 89
imp 9880 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 449 9904
imp 9873 9905
imp 445 9906
all 9907
spec 637 1 1631
spec 636 5 9909
spec 9908 127 9910
spec 9870 17 9911
mp 326 9912 1631
mp 9832 9913 1631
= 9660 17
imp 9915 89
all 9916
imp 9917 89
= 128 9659
imp 9919 89
all 9920
imp 9921 89
+ 605 142
= 143 9923
imp 9924 89
all 9925
imp 9926 89
+ 9923 1
= 9928 5
imp 9929 89
all 9930
imp 9931 89
imp 9932 721
imp 9927 9933
spec 8425 9645 8426
spec 9934 5 9935
+ 17 450
= 9937 9645
spec 9920 450 1631
spec 6644 450 6645
mp 9938 9939 9940
intro 9941
mp 9922 9936 9942
mp 9918 9943 1631
mp 132 9914 9944
= 5515 1788
imp 9946 89
all 9947
imp 9948 89
+ 1793 598
= 17 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 9949 9955
imp 9956 89
imp 8969 281
imp 1782 9958
all 9959
all 9960
imp 9961 89
imp 9957 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
spec 9968 1 1631
imp 818 9820
imp 998 9972
all 9973
all 9974
imp 9975 89
imp 9806 9976
imp 9977 89
spec 9788 17 1631
mp 9806 1631 1631
= 450 8868
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 8866 9985
imp 9986 89
= 142 8868
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 8866 9992
imp 9993 89
imp 9987 9994
imp 5222 9995
= 450 778
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 775 10001
imp 10002 89
imp 9887 10003
imp 1782 10004
all 10005
spec 10006 5 1631
spec 9996 1 10007
mp 998 10008 1631
* 384 809
s 10010
= 7 10011
imp 10012 89
all 10013
imp 10014 89
* 1 10011
+ 10016 5
= 1847 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10015 10022
imp 10023 89
imp 10024 9987
imp 5222 10025
imp 8969 9887
imp 1782 10027
all 10028
spec 10029 5 1631
spec 10026 1 10030
mp 998 10031 1631
mp 818 10032 1631
mp 9813 10009 10033
intro 10034
intro 10035
gen 10036
gen 10037
mp 9975 9980 10038
intro 10039
mp 9978 9979 10040
intro 10041
mp 9790 9971 10042
intro 10043
intro 10044
mp 9824 1631 1631
intro 10046
intro 10047
mp 9826 1631 10048
intro 10049
dne 10050
mp 9824 10045 10051
intro 10052
intro 9980
intro 10054
mp 9826 1631 10055
intro 10056
dne 10057
mp 9806 10053 10058
intro 10059
mp 9827 10060 1631
mp 9970 1631 10061
intro 10062
gen 10063
mp 9829 9945 10064
intro 10065
dne 10066
mp 9793 1631 10067
intro 10068
gen 10069
mp 9694 9780 10070
intro 10071
dne 10072
intro 10073
mp 9650 1631 1631
intro 10075
intro 10076
mp 9652 1631 10077
intro 10078
dne 10079
mp 9650 10074 10080
intro 10081
mp 9644 1631 1631
intro 10083
intro 10084
mp 9652 1631 10085
intro 10086
dne 10087
mp 9644 10082 10088
intro 10089
mp 9653 1631 1631
intro 10091
intro 10092
mp 9655 1631 10093
intro 10094
dne 10095
mp 9653 10090 10096
intro 10097
mp 330 1631 1631
intro 10099
intro 10100
mp 9655 1631 10101
intro 10102
dne 10103
mp 330 10098 10104
intro 10105
mp 9656 10106 1631
mp 9688 1631 10107
intro 10108
gen 10109
mp 9658 9675 10110
intro 10111
dne 10112
gen 10113
gen 10114
gen 10115
gen 10116
mp 802 9641 10117
intro 10118
imp 785 9820
imp 1349 10120
all 10121
all 10122
imp 10123 89
all 10124
imp 10125 89
imp 365 10126
all 10127
spec 10127 5 1631
mp 4375 10129 4401
intro 10130
= 184 647
imp 10132 89
all 10133
imp 10134 89
imp 10135 10120
all 10136
all 10137
imp 10138 89
all 10139
imp 10140 89
imp 509 10141
imp 10127 10142
all 10143
= 2 17
imp 10145 89
all 10146
imp 10147 89
imp 266 737
all 10149
all 10150
imp 10151 89
all 10152
imp 10153 89
imp 10148 10154
ind 10127
= 0 274
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 272 10161
imp 10162 89
imp 8590 10163
imp 266 10164
all 10165
all 10166
spec 10152 0 1631
= 184 17
imp 10169 89
all 10170
imp 10171 89
spec 196 5 1631
= 751 0
imp 10174 89
all 10175
imp 10176 89
imp 112 4506
imp 10177 10178
spec 7916 0 7917
spec 10179 5 10180
mp 266 10181 1631
spec 112 5 1631
mp 10148 10182 10183
mp 10172 10173 10184
intro 10185
dne 10186
intro 10187
intro 10188
gen 10189
gen 10190
mp 10167 10168 10191
intro 10192
intro 10193
mp 10155 10156 10194
mp 365 1631 1631
imp 818 621
imp 3268 10197
all 10198
all 10199
imp 10200 89
all 10201
imp 10202 89
imp 8875 89
all 10204
imp 785 89
all 10206
imp 10207 89
= 809 274
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 272 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
all 10218
spec 421 450 1631
spec 10219 142 10220
spec 10208 5 10221
imp 8946 9894
imp 863 10223
all 10224
all 10225
imp 10226 89
all 10227
imp 10228 89
* 647 450
s 10230
= 184 10231
imp 10232 89
all 10233
imp 10234 89
* 1 10231
+ 10236 17
= 5 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10235 10242
imp 10243 89
imp 10003 9894
imp 769 10245
all 10246
all 10247
imp 10248 89
imp 10244 10249
imp 10250 89
imp 10251 89
all 10252
imp 9698 1416
imp 330 10254
all 10255
* 649 598
s 10257
= 184 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 17
= 5 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
= 598 811
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 808 10276
imp 10277 89
= 127 811
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 808 10283
imp 10284 89
imp 10278 10285
imp 998 10286
all 10287
all 10288
imp 10289 89
imp 10271 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 9698 10295
imp 10256 10296
imp 1778 10297
imp 365 3975
imp 330 10299
all 10300
= 5 9468
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 9467 10306
imp 10307 89
= 605 8939
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 8937 10313
imp 10314 89
= 127 8939
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 8937 10320
imp 10321 89
imp 10315 10322
imp 597 10323
all 10324
all 10325
imp 10326 89
imp 10308 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 5434 10332
imp 10301 10333
imp 4592 10334
all 10335
= 776 607
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 604 10341
imp 10342 89
imp 10343 621
imp 597 10344
all 10345
all 10346
imp 10347 89
imp 593 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 365 10353
imp 586 10354
imp 579 10355
all 10356
all 10357
spec 637 5 1631
spec 10358 127 10359
spec 10336 17 10360
spec 10298 1 10361
mp 445 10362 1631
= 8 605
imp 10364 89
all 10365
imp 10366 89
imp 10367 1416
imp 330 10368
spec 10369 1 1631
mp 330 10370 1631
= 143 598
imp 10372 89
all 10373
imp 10374 89
imp 1890 123
imp 4477 10376
spec 140 1 1631
spec 139 127 10378
spec 10377 450 10379
mp 449 10380 1631
mp 10375 10381 1631
mp 5434 10371 10382
intro 10383
intro 10384
gen 10385
mp 457 10363 10386
= 6844 142
imp 10388 89
all 10389
imp 10390 89
imp 7907 123
imp 9088 10392
spec 139 598 10378
spec 10393 127 10394
* 647 605
s 10396
= 7 10397
imp 10398 89
all 10399
imp 10400 89
* 1 10397
+ 10402 5
= 776 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10401 10408
imp 10409 89
= 8 776
imp 10411 89
all 10412
imp 10413 89
imp 10410 10414
= 8 809
imp 10416 89
all 10417
imp 10418 89
imp 818 10419
all 10420
= 8 1847
imp 10422 89
all 10423
imp 10424 89
imp 9456 10425
all 10426
all 10427
spec 642 598 1631
spec 10428 450 10429
spec 10421 17 10430
spec 10415 1 10431
mp 8875 10432 1631
mp 10367 10395 10433
mp 10391 10434 1631
mp 449 10387 10435
imp 8969 10285
imp 2903 10437
all 10438
all 10439
imp 10440 89
all 10441
imp 10442 89
spec 10441 1 1631
= 5 450
imp 10445 89
= 751 605
imp 10447 89
all 10448
imp 10449 89
= 598 9569
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 9568 10455
imp 10456 89
= 142 9569
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 9568 10462
imp 10463 89
imp 10457 10464
imp 10450 10465
= 450 8939
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 8937 10471
imp 10472 89
imp 10315 10473
imp 1584 10474
all 10475
spec 10476 5 1631
spec 10466 1 10477
mp 769 10478 1631
* 384 1847
s 10480
= 7 10481
imp 10482 89
all 10483
imp 10484 89
* 1 10481
+ 10486 5
= 1891 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10485 10492
imp 10493 89
imp 10494 10457
imp 10450 10495
imp 8993 10315
imp 1584 10497
all 10498
spec 10499 5 1631
spec 10496 1 10500
mp 769 10501 1631
mp 8946 10502 1631
mp 10003 10479 10503
intro 10504
spec 9090 450 9091
spec 9097 450 9098
mp 863 10507 1631
mp 4482 10506 10508
mp 10446 10509 1631
mp 769 10505 10510
mp 9894 1631 10511
intro 10512
* 6 776
s 10514
= 184 10515
imp 10516 89
all 10517
imp 10518 89
* 1 10515
+ 10520 17
= 142 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10519 10526
imp 10527 89
subst 1090 5 450 1631 2656
* 859 809
s 10530
= 7 10531
imp 10532 89
all 10533
imp 10534 89
* 1 10531
+ 10536 5
= 1847 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10535 10542
imp 10543 89
* 1786 776
s 10545
= 7 10546
imp 10547 89
all 10548
imp 10549 89
* 1 10546
+ 10551 5
= 142 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10550 10557
imp 10558 89
= 648 10531
imp 10560 89
all 10561
imp 10562 89
+ 10536 142
= 1847 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10563 10569
imp 10570 89
* 1786 1847
s 10572
= 2067 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 450
= 1891 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
= 7 10573
imp 10587 89
all 10588
imp 10589 89
+ 10578 5
= 1891 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
imp 10598 3137
imp 10586 10599
* 1855 1891
s 10601
= 184 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 17
= 2116 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
= 7 10602
imp 10616 89
all 10617
imp 10618 89
+ 10607 5
= 2116 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
imp 10627 119
imp 10615 10628
all 10629
* 384 2116
s 10631
= 184 10632
imp 10633 89
all 10634
imp 10635 89
* 1 10632
+ 10637 17
= 9024 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10636 10643
imp 10644 89
= 7 10632
imp 10646 89
all 10647
imp 10648 89
+ 10637 5
= 9024 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 119
imp 10645 10658
all 10659
all 10660
= 9045 548
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 546 10666
imp 10667 89
= 9045 703
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 702 10673
imp 10674 89
imp 10675 119
imp 10668 10676
all 10677
all 10678
all 10679
spec 716 809 1631
spec 10680 776 10681
spec 10661 450 10682
spec 10630 127 10683
spec 10600 1 10684
mp 10571 10685 1631
mp 10544 10686 1631
subst 10559 127 1 10687 1631
intro 10688
* 6 1847
s 10690
= 184 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 17
= 1891 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
refl 450
law 10705
subst 5007 450 5 10529 10706
subst 10704 5 450 10707 1631
mp 10544 10689 10708
subst 10528 450 5 10529 10709
mp 9894 1631 10710
intro 10711
mp 10446 10513 10712
intro 10713
dne 10714
intro 10715
intro 10716
gen 10717
gen 10718
mp 10226 10444 10719
intro 10720
intro 10721
mp 10248 1631 1631
intro 10723
intro 10724
mp 10250 1631 10725
intro 10726
dne 10727
mp 10248 10722 10728
intro 10729
mp 10244 1631 1631
intro 10731
intro 10732
mp 10250 1631 10733
intro 10734
dne 10735
mp 10244 10730 10736
intro 10737
mp 10251 10738 1631
mp 10443 1631 10739
intro 10740
gen 10741
mp 10253 10436 10742
intro 10743
dne 10744
mp 10229 1631 10745
intro 10746
gen 10747
mp 10205 10222 10748
intro 10749
dne 10750
mp 10203 1631 10751
intro 10752
gen 10753
mp 10125 10196 10754
intro 10755
dne 10756
intro 10757
= 25 183
imp 10759 89
all 10760
imp 10761 89
imp 201 123
imp 10762 10763
spec 139 208 10378
spec 10764 17 10765
spec 117 1 1631
mp 117 10766 10767
mp 509 10768 1631
mp 365 10758 10769
intro 10770
intro 10771
gen 10772
mp 10144 10195 10773
mp 10128 10131 10774
intro 10775
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
gen 10781
mp 750 10119 10782
intro 10783
+ 556 5
= 10785 450
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 702 10790
imp 10791 89
+ 556 17
= 10793 450
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 546 10798
imp 10799 89
= 751 10231
imp 10801 89
all 10802
imp 10803 89
* 10231 1
+ 10805 127
= 10806 598
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
= 7 10231
imp 10814 89
all 10815
imp 10816 89
+ 10805 5
= 10818 598
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
imp 10825 1306
imp 10813 10826
* 10258 1
+ 10828 17
= 10829 605
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10262 10834
imp 10835 89
= 7 10258
imp 10837 89
all 10838
imp 10839 89
+ 10828 5
= 10841 605
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10840 10846
imp 10847 89
imp 10848 119
imp 10836 10849
all 10850
= 673 776
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 672 10856
imp 10857 89
= 390 776
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 388 10863
imp 10864 89
imp 10865 119
imp 10858 10866
all 10867
all 10868
spec 692 142 1631
spec 10869 267 10870
spec 10851 5 10871
spec 10827 1 10872
+ 10236 5
= 598 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10817 10879
imp 10880 89
imp 10881 10825
* 600 1
+ 10883 5
= 10884 605
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 604 10889
imp 10890 89
imp 614 10891
all 10892
= 776 274
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 272 10898
imp 10899 89
= 404 776
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 272 10905
imp 10906 89
imp 10900 10907
all 10908
all 10909
spec 697 142 1631
spec 10910 127 10911
spec 10893 17 10912
spec 10882 5 10913
mp 555 10914 1631
mp 10800 10873 10915
spec 10882 1 10913
mp 710 10917 1631
mp 10792 10916 10918
intro 10919
intro 10920
gen 10921
gen 10922
gen 10923
gen 10924
gen 10925
mp 717 10784 10926
intro 10927
mp 272 1631 1631
intro 10929
intro 10930
mp 280 1631 10931
intro 10932
dne 10933
mp 272 1631 10934
mp 278 1631 1631
intro 10936
intro 10937
mp 280 1631 10938
intro 10939
dne 10940
spec 10795 1 1631
* 514 5
+ 10943 17
= 10944 1
subst 3488 142 274 1631 5562
= 10944 42
= 556 547
spec 66 268 1631
spec 10948 1 10949
refl 404
law 10951
subst 10947 403 273 10950 10952
subst 10945 274 142 10946 10953
mp 405 10942 10954
intro 10955
mp 10797 1631 10956
intro 10957
gen 10958
mp 277 10941 10959
intro 10960
dne 10961
mp 408 10935 10962
intro 10963
intro 10964
gen 10965
gen 10966
gen 10967
gen 10968
mp 698 10928 10969
intro 10970
imp 659 89
all 10972
+ 654 17
= 655 10974
= 2558 6643
= 142 127
imp 10976 10977
spec 5554 17 5555
spec 10978 654 10979
+ 3138 142
= 10981 1
= 598 1
+ 3124 127
+ 3138 127
= 10984 10985
= 751 649
imp 10987 89
all 10988
imp 10989 89
= 648 859
imp 10991 89
all 10992
imp 10993 89
+ 1002 127
= 10995 598
+ 3124 142
= 10997 598
imp 10998 219
imp 10996 10999
imp 10994 11000
= 2067 1786
imp 11002 89
all 11003
imp 11004 89
+ 1588 142
= 11006 605
* 859 1
+ 11008 450
= 11009 605
imp 11010 219
imp 11007 11011
imp 11005 11012
all 11013
= 5515 1855
imp 11015 89
all 11016
imp 11017 89
+ 1787 450
= 11019 776
* 1786 1
+ 11021 17
= 11022 776
imp 11023 219
imp 11020 11024
imp 11018 11025
all 11026
all 11027
= 648 1899
imp 11029 89
all 11030
imp 11031 89
+ 1856 127
= 11033 809
* 1855 1
+ 11035 17
= 11036 809
imp 11037 219
imp 11034 11038
imp 11032 11039
all 11040
all 11041
all 11042
all 5483
spec 667 450 1631
spec 11044 142 11045
spec 11043 17 11046
spec 11028 127 11047
spec 11014 1 11048
spec 11001 5 11049
mp 10990 11050 1631
mp 659 11051 1631
mp 656 11052 1631
mp 123 8339 11053
= 2067 859
imp 11055 89
all 11056
imp 11057 89
= 10981 598
= 10984 598
imp 11060 365
imp 11059 11061
imp 11058 11062
= 5515 1786
imp 11064 89
all 11065
imp 11066 89
+ 1588 450
= 11068 605
+ 11008 142
= 11070 605
imp 11071 219
imp 11069 11072
imp 11067 11073
all 11074
= 5528 1855
imp 11076 89
all 11077
imp 11078 89
+ 1787 598
= 11080 776
imp 11081 11024
imp 11079 11082
all 11083
all 11084
spec 11043 127 11046
spec 11085 17 11086
spec 11075 5 11087
spec 11063 1 11088
mp 653 11089 1631
mp 656 11090 1631
mp 659 11091 1631
mp 219 11054 11092
subst 1090 5 1 11093 2656
subst 935 1 5 11094 2997
refl 10974
law 11096
subst 10986 5 1 11095 11097
= 1 10995
refl 658
law 11100
subst 11099 658 450 1631 11101
subst 10983 658 10974 11098 11102
subst 10982 450 10974 11103 1631
mp 10975 10980 11104
mp 3136 1631 11105
intro 11106
gen 11107
mp 10973 1631 11108
intro 11109
dne 11110
mp 37 1631 11111
intro 11112
gen 11113
mp 676 1631 11114
intro 11115
dne 11116
intro 11117
mp 684 1631 1631
intro 11119
intro 11120
mp 686 1631 11121
intro 11122
dne 11123
mp 684 11118 11124
intro 11125
mp 388 1631 1631
intro 11127
intro 11128
mp 686 1631 11129
intro 11130
dne 11131
mp 388 11126 11132
intro 11133
mp 687 11134 1631
intro 11135
mp 677 1631 1631
intro 11137
intro 11138
mp 679 1631 11139
intro 11140
dne 11141
mp 677 11136 11142
intro 11143
intro 7641
intro 11145
mp 679 1631 11146
intro 11147
dne 11148
mp 672 11144 11149
intro 11150
mp 680 11151 1631
intro 11152
intro 11153
gen 11154
gen 11155
gen 11156
gen 11157
mp 693 10971 11158
intro 11159
s 10981
+ 11161 1
= 11162 10981
imp 11163 89
all 11164
imp 11165 89
spec 196 655 1631
+ 10995 1
= 11168 10981
imp 11169 89
all 11170
imp 11171 89
= 11162 10995
imp 11173 89
all 11174
imp 11175 89
+ 8075 450
s 11177
+ 11178 1
* 859 17
+ 11180 142
= 11179 11181
imp 11182 89
all 11183
imp 11184 89
+ 11181 1
= 11186 5
imp 11187 89
all 11188
imp 11189 89
= 11179 5
imp 11191 89
all 11192
imp 11193 89
imp 11190 11194
imp 11185 11195
* 1786 142
+ 11197 598
s 11198
+ 11199 1
= 11200 17
imp 11201 89
all 11202
imp 11203 89
= 11200 5
imp 11205 89
all 11206
imp 11207 89
imp 123 11208
imp 11204 11209
all 11210
s 655
spec 140 11212 1631
spec 11211 658 11213
spec 11196 655 11214
+ 3138 649
+ 11216 1
= 11217 10995
imp 11218 89
all 11219
imp 11220 89
= 11162 11216
imp 11222 89
all 11223
imp 11224 89
+ 8075 859
= 11179 11226
imp 11227 89
all 11228
imp 11229 89
+ 11226 1
= 11231 5
imp 11232 89
all 11233
imp 11234 89
imp 11235 11194
imp 11230 11236
+ 654 647
spec 11211 11238 11213
spec 11237 658 11239
+ 3138 647
+ 11241 1
= 11242 11216
imp 11243 89
all 11244
imp 11245 89
= 11162 11241
imp 11247 89
all 11248
imp 11249 89
+ 8075 649
= 11179 11251
imp 11252 89
all 11253
imp 11254 89
+ 11251 1
= 11256 5
imp 11257 89
all 11258
imp 11259 89
imp 11260 11194
imp 11255 11261
+ 654 384
spec 11211 11263 11213
spec 11262 11238 11264
= 11212 11263
= 11161 1
imp 11267 11194
spec 125 11212 1631
spec 11268 11263 11269
= 1 11241
addS 654 127
law 11272
refl 11263
law 11274
subst 11271 11263 11212 11273 11275
mp 11266 11270 11276
mp 11250 11265 11277
+ 3138 1
= 11279 3138
imp 11280 89
all 11281
imp 11282 89
+ 8075 1
= 11284 8075
imp 11285 89
all 11286
imp 11287 89
+ 8075 5
= 11256 11289
imp 11290 89
all 11291
imp 11292 89
imp 5618 11293
imp 11288 11294
+ 11197 1
= 11296 11197
imp 11297 89
all 11298
imp 11299 89
+ 11197 17
+ 11301 1
+ 11197 5
= 11302 11303
imp 11304 89
all 11305
imp 11306 89
imp 123 11307
imp 11300 11308
all 11309
+ 9270 1
= 11311 127
imp 11312 89
all 11313
imp 11314 89
+ 9270 17
+ 11316 1
= 11317 150
imp 11318 89
all 11319
imp 11320 89
imp 123 11321
imp 11315 11322
all 11323
all 11324
spec 159 654 1631
spec 11325 654 11326
spec 11310 384 11327
spec 11295 647 11328
spec 107 654 1631
mp 11283 11329 11330
mp 653 11331 1631
mp 11246 11278 11332
mp 11225 11240 11333
+ 1002 1
= 11335 10995
imp 11336 89
all 11337
imp 11338 89
= 11217 1002
imp 11340 89
all 11341
imp 11342 89
= 11231 11180
imp 11344 89
all 11345
imp 11346 89
+ 11180 1
= 11348 5
imp 11349 89
all 11350
imp 11351 89
imp 11352 11235
imp 11347 11353
+ 11197 1786
+ 11355 1
= 11356 17
imp 11357 89
all 11358
imp 11359 89
= 11356 5
imp 11361 89
all 11362
imp 11363 89
imp 123 11364
imp 11360 11365
all 11366
spec 140 11238 1631
spec 11367 657 11368
spec 11354 658 11369
* 649 183
+ 11371 1
= 11372 1002
imp 11373 89
all 11374
imp 11375 89
= 11217 11371
imp 11377 89
all 11378
imp 11379 89
* 859 384
= 11231 11381
imp 11382 89
all 11383
imp 11384 89
+ 11381 1
= 11386 5
imp 11387 89
all 11388
imp 11389 89
imp 11390 11235
imp 11385 11391
* 647 6
spec 11367 11393 11368
spec 11392 657 11394
= 11238 11393
= 11216 1
imp 11397 11235
spec 125 11238 1631
spec 11398 11393 11399
= 1 11371
mulS 647 5
law 11402
refl 11393
law 11404
subst 11401 11393 11238 11403 11405
mp 11396 11400 11406
mp 11380 11395 11407
= 11386 1588
imp 11409 89
all 11410
imp 11411 89
imp 4506 11412
imp 8074 11413
= 5528 1786
imp 11415 89
all 11416
imp 11417 89
* 1786 17
+ 11419 1
= 11420 1787
imp 11421 89
all 11422
imp 11423 89
imp 123 11424
imp 11418 11425
all 11426
= 9170 127
imp 11428 89
all 11429
imp 11430 89
* 1855 17
+ 11432 1
= 11433 163
imp 11434 89
all 11435
imp 11436 89
imp 123 11437
imp 11431 11438
all 11439
all 11440
spec 172 647 1631
spec 11441 647 11442
spec 11427 6 11443
spec 11414 1 11444
mp 8070 11445 8109
mp 201 11446 1631
mp 11376 11408 11447
mp 11343 11370 11448
= 658 658
spec 11337 17 1631
mp 11450 11451 11101
intro 11452
mp 11339 11449 11453
mp 11221 11334 11454
mp 11176 11215 11455
= 658 655
= 10995 1
imp 11458 11190
spec 125 658 1631
spec 11459 655 11460
= 1 10981
refl 655
law 11463
subst 11462 655 450 1631 11464
subst 11458 450 655 11465 1631
mp 11457 11461 11466
mp 11172 11456 11467
mp 11166 11167 11468
intro 11469
imp 219 89
spec 645 1 1631
spec 644 5 11472
mp 11471 11473 1631
mp 201 11470 11474
intro 11475
dne 11476
intro 11477
intro 11478
intro 11479
gen 11480
gen 11481
gen 11482
gen 11483
gen 11484
gen 11485
mp 668 11160 11486
intro 11487
imp 935 89
spec 225 1 1631
spec 224 5 11490
mp 219 11491 7350
imp 1306 136
spec 125 5 1631
spec 11493 1 11494
subst 935 1 5 1631 2997
mp 119 11495 11496
mp 123 1631 11497
intro 11498
mp 11489 11492 11499
intro 11500
gen 11501
gen 11502
mp 646 11488 11503
intro 11504
+ 5 273
= 11506 142
spec 4475 273 1631
* 5 514
+ 17 11509
= 11510 1
spec 2626 273 2627
subst 11511 274 142 10946 11512
mp 11507 11508 11513
intro 11514
mp 4477 1631 11515
intro 11516
gen 11517
mp 277 10941 11518
intro 11519
dne 11520
intro 11521
gen 11522
gen 11523
gen 11524
gen 11525
mp 643 11505 11526
intro 11527
s 5507
* 11529 1
* 10231 17
s 11531
= 11530 11532
imp 11533 89
all 11534
imp 11535 89
imp 1258 11536
all 11537
imp 11538 89
all 11539
imp 219 454
imp 330 11541
all 11542
* 6 598
s 11544
* 11545 1
* 8862 17
s 11547
= 11546 11548
imp 11549 89
all 11550
imp 11551 89
imp 509 11552
all 11553
imp 11554 89
all 11555
imp 11556 89
imp 11543 11557
imp 445 11558
spec 528 17 1631
spec 11559 5 11560
mp 579 11561 1631
mp 586 11562 1631
+ 10236 127
= 5 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 10804 11569
imp 11570 89
imp 785 9894
imp 769 11572
all 11573
all 11574
imp 11575 89
imp 11571 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
s 10943
* 513 450
+ 11583 17
* 11582 11584
+ 450 11585
= 11586 548
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 546 11591
imp 11592 89
* 10258 127
s 11594
* 10257 605
+ 11596 142
* 11595 11597
+ 605 11598
= 11599 607
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 604 11604
imp 11605 89
imp 614 11606
imp 597 11607
all 11608
all 11609
imp 11610 89
imp 11593 11611
imp 11612 89
s 403
* 267 142
+ 11615 5
* 11614 11616
+ 142 11617
spec 11579 11618 1631
= 25 513
imp 11620 89
all 11621
imp 11622 89
imp 136 9096
spec 190 5 1631
spec 11624 267 11625
= 143 513
imp 11627 89
all 11628
imp 11629 89
imp 1890 136
imp 5426 11631
imp 123 721
imp 1672 11633
all 11634
spec 140 5 1631
spec 11635 127 11636
spec 11632 267 11637
mp 4395 11638 1631
+ 8765 1
= 11640 513
imp 11641 89
all 11642
imp 11643 89
= 143 8765
imp 11645 89
all 11646
imp 11647 89
* 51 450
= 1886 11649
imp 11650 89
all 11651
imp 11652 89
+ 11649 1
= 11654 5
imp 11655 89
all 11656
imp 11657 89
imp 11658 1890
imp 11653 11659
spec 3422 8202 3423
spec 11660 267 11661
= 127 8202
spec 7220 8202 7221
= 1 8765
spec 56 127 1631
refl 8202
law 11667
subst 11665 8202 127 11666 11668
mp 11663 11664 11669
mp 11648 11662 11670
= 143 142
imp 11672 89
all 11673
imp 11674 89
= 11654 654
imp 11676 89
all 11677
imp 11678 89
imp 1890 11679
imp 5382 11680
= 317 649
imp 11682 89
all 11683
imp 11684 89
+ 7804 1
= 11686 1002
imp 11687 89
all 11688
imp 11689 89
imp 123 11690
imp 11685 11691
all 11692
= 11686 163
imp 11694 89
all 11695
imp 11696 89
imp 123 11697
imp 579 11698
all 11699
all 11700
spec 172 51 1631
spec 11701 183 11702
spec 11693 127 11703
spec 11681 127 11704
spec 321 17 1631
mp 5378 11705 11706
spec 107 127 1631
mp 11675 11707 11708
mp 11644 11671 11709
mp 11630 11639 11710
mp 11623 11626 11711
mp 546 1631 11712
* 1 11616
+ 11714 142
* 11715 268
+ 11716 5
= 11618 11717
spec 11588 11715 1631
s 556
* 11720 11584
+ 450 11721
* 1 11584
+ 11723 450
* 11724 514
+ 11725 17
= 11722 11726
s 10805
* 10230 598
+ 11729 5
* 11728 11730
+ 598 11731
* 1 11730
+ 11733 598
* 11734 10231
+ 11735 5
= 11732 11736
all 11737
s 10828
* 10257 17
+ 11740 5
* 11739 11741
+ 17 11742
* 1 11741
+ 11744 17
* 11745 10258
+ 11746 5
= 11743 11747
all 11748
all 11749
spec 541 267 1631
spec 11750 142 11751
spec 11738 5 11752
spec 11727 1 11753
mp 11718 11719 11754
intro 11755
mp 11590 11713 11756
intro 11757
mp 11593 1631 11758
= 10883 11598
imp 11760 89
all 11761
imp 11762 89
* 9431 1
= 11764 5
imp 11765 89
all 11766
imp 11767 89
+ 776 5
= 11769 9468
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 9467 11774
imp 11775 89
imp 11768 11776
imp 9475 11777
+ 11729 127
* 11532 11779
= 184 9477
imp 11781 89
all 11782
imp 11783 89
+ 9482 17
= 809 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
* 9477 1
= 11793 5
imp 11794 89
all 11795
imp 11796 89
+ 809 5
= 11798 11785
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 11784 11803
imp 11804 89
imp 11797 11805
imp 11792 11806
all 11807
= 184 10011
imp 11809 89
all 11810
imp 11811 89
+ 10016 17
= 1847 11813
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 11812 11818
imp 11819 89
* 10011 1
= 11821 5
imp 11822 89
all 11823
imp 11824 89
+ 1847 5
= 11826 11813
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11812 11831
imp 11832 89
imp 11825 11833
imp 11820 11834
all 11835
all 11836
= 1891 548
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 546 11842
imp 11843 89
+ 1891 5
= 11845 548
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 546 11850
imp 11851 89
imp 560 11852
imp 11844 11853
all 11854
all 11855
all 11856
spec 574 598 1631
spec 11857 450 11858
spec 11837 5 11859
spec 11808 1 11860
spec 11778 11780 11861
mp 614 11862 1631
= 10883 11595
imp 11864 89
all 11865
imp 11866 89
* 859 605
s 11868
* 11869 142
s 11870
= 11764 11871
imp 11872 89
all 11873
imp 11874 89
* 11871 5
= 11764 11876
imp 11877 89
all 11878
imp 11879 89
imp 11875 11880
= 11793 17
imp 11882 89
all 11883
imp 11884 89
= 11793 69
imp 11886 89
all 11887
imp 11888 89
imp 11885 11889
all 11890
spec 350 11529 1631
spec 11891 11532 11892
spec 11881 11779 11893
* 6 605
s 11895
* 11896 1
= 11897 11871
imp 11898 89
all 11899
imp 11900 89
imp 4968 11901
spec 11902 5 1631
mp 597 11903 1631
mp 11867 11894 11904
mp 11763 11863 11905
intro 11906
intro 11907
gen 11908
gen 11909
mp 11610 11759 11910
intro 11911
mp 11613 11619 11912
intro 11913
mp 11581 1631 11914
intro 11915
gen 11916
mp 11540 11563 11917
intro 11918
dne 11919
intro 11920
intro 11921
intro 11922
gen 11923
gen 11924
gen 11925
gen 11926
mp 638 11528 11927
intro 11928
mp 546 1631 1631
intro 11930
intro 11931
mp 554 1631 11932
intro 11933
dne 11934
mp 546 1631 11935
mp 552 1631 1631
intro 11937
intro 11938
mp 554 1631 11939
intro 11940
dne 11941
+ 598 17
= 11943 11564
imp 11944 89
all 11945
imp 11946 89
= 10805 17
imp 11948 89
all 11949
+ 10263 142
= 1961 11951
imp 11952 89
all 11953
imp 11954 89
* 8 10231
+ 11956 127
= 11943 11957
spec 11953 8 1631
* 18 10258
+ 11960 142
= 6643 11961
* 5 10231
+ 11963 127
= 1 605
refl 598
law 11966
subst 11965 598 11964 1631 11967
* 17 10258
+ 11969 142
+ 11970 1
= 11971 11961
* 10258 5
= 1 11973
refl 10805
law 11975
subst 11974 10805 17 1631 11976
subst 1070 17 10805 11977 3147
+ 11970 11973
= 11979 1
* 1 3888
* 5 3888
* 5 450
+ 11983 127
+ 11982 11984
+ 5 11985
+ 2691 11986
+ 11981 11987
+ 1 11988
= 1 11961
= 11961 1
+ 11982 11983
+ 5 11992
+ 2691 11993
+ 11981 11994
+ 1 11995
+ 11996 127
* 5 3948
* 17 3948
+ 11999 6224
+ 17 12000
+ 6360 12001
+ 11998 12002
+ 5 12003
+ 12004 142
= 12005 1
+ 11995 127
+ 1 12007
+ 12003 142
+ 5 12009
= 12010 8
= 12009 1
+ 11994 127
+ 11981 12013
+ 12002 142
+ 11998 12015
+ 11998 1
= 12016 12017
= 12015 1
+ 11993 127
+ 2691 12020
+ 12001 142
+ 6360 12022
+ 6360 1
= 12023 12024
= 12022 1
+ 11992 127
+ 5 12027
+ 12000 142
+ 17 12029
= 12030 25
+ 12000 1
+ 6224 1
+ 11999 12033
= 12032 12034
* 598 605
* 127 12036
+ 12037 5
+ 12038 1
+ 12037 8
= 12039 12040
all 12041
spec 23 11982 1631
spec 12042 11983 12043
spec 12035 127 12044
refl 12028
law 12046
subst 12031 12027 11985 12045 12047
+ 12001 1
+ 17 12032
= 12049 12050
spec 2569 11992 2570
spec 12051 127 12052
subst 12026 12028 11986 12048 12053
refl 12021
law 12055
subst 12025 12020 11986 12054 12056
+ 12002 1
+ 6360 12049
= 12058 12059
+ 6362 5
+ 12061 1
+ 6362 8
= 12062 12063
all 12064
spec 23 2691 1631
spec 12065 11993 12066
spec 12060 127 12067
subst 12019 12021 11987 12057 12068
refl 12014
law 12070
subst 12018 12013 11987 12069 12071
+ 12003 1
+ 11998 12058
= 12073 12074
* 17 12036
+ 12076 5
+ 12077 1
+ 12076 8
= 12078 12079
all 12080
spec 23 11981 1631
spec 12081 11994 12082
spec 12075 127 12083
subst 12012 12014 11988 12072 12084
refl 12008
law 12086
subst 12011 12007 11988 12085 12087
+ 12004 1
+ 5 12073
= 12089 12090
spec 23 1 1631
spec 22 11995 12092
spec 12091 127 12093
subst 12006 12008 11989 12088 12094
= 11961 2558
= 11960 1
+ 3888 450
+ 51 12098
* 13 12099
+ 3948 598
+ 51 12101
* 7055 12102
= 12103 1
+ 11981 2691
+ 1 12105
+ 12106 11993
+ 11998 6360
+ 5 12108
+ 12109 12001
= 12110 1
+ 12105 11993
+ 1 12112
+ 12108 12001
+ 5 12114
= 12115 8
+ 12108 1
+ 11998 12024
= 12117 12118
spec 12081 2691 12082
spec 12119 11993 12120
refl 12113
law 12122
subst 12116 12112 11995 12121 12123
+ 12109 1
+ 5 12117
= 12125 12126
spec 22 12105 12092
spec 12127 11993 12128
subst 12111 12113 11996 12124 12129
* 1 12099
* 5 12099
+ 12131 12132
* 5 12102
* 17 12102
+ 12134 12135
= 12136 1
+ 12106 12132
+ 12109 12135
= 12139 12125
= 12135 1
* 5 12098
+ 2811 12142
* 17 12101
+ 3650 12144
= 12145 1
+ 5 12142
+ 17 12144
= 12148 25
+ 3948 1
* 17 12150
+ 11999 70
= 12151 12152
* 127 8
+ 163 339
= 12154 12155
all 12156
spec 74 5 1631
spec 12157 3888 12158
spec 12153 450 12159
refl 12147
law 12161
subst 12149 12142 11992 12160 12162
+ 1 12144
= 12145 12164
spec 53 5 1631
refl 12143
law 12167
subst 12165 2811 5 12166 12168
subst 12146 12147 11993 12163 12169
* 17 317
+ 3650 70
= 12171 12172
spec 12157 51 12158
spec 12173 12098 12174
subst 12141 12143 11993 12170 12175
refl 12138
law 12177
subst 12140 12132 11993 12176 12178
+ 1 12135
= 12136 12180
= 12134 1
* 1 12098
+ 52 12183
* 5 12101
+ 2811 12185
= 12186 1
+ 1 12183
+ 5 12185
= 12189 8
* 5 12150
+ 11998 59
= 12191 12192
spec 73 3888 2821
spec 12193 450 12194
refl 12188
law 12196
subst 12190 12183 12105 12195 12197
+ 1 12185
= 12186 12199
refl 12184
law 12201
subst 12200 52 1 2829 12202
subst 12187 12188 12106 12198 12203
spec 2836 12098 2837
subst 12182 12184 12106 12204 12205
refl 12133
law 12207
subst 12181 12131 12106 12206 12208
subst 12137 12138 12107 12179 12209
* 7055 1
+ 59 70
= 12211 12212
spec 80 1 1631
spec 79 5 12214
spec 12213 12099 12215
subst 12104 12133 12107 12210 12216
subst 12104 12107 11996 12130 12217
* 13 10231
* 7055 10258
= 12220 12211
= 10258 1
+ 12098 51
+ 12101 51
= 12224 1
+ 51 450
+ 3888 12226
+ 3948 317
+ 51 12150
= 12228 12229
+ 12036 8
+ 12036 1
+ 5 12232
= 12231 12233
all 12234
spec 34 3888 1631
spec 12235 51 12236
spec 12230 450 12237
+ 3888 2757
+ 598 51
+ 3948 12240
= 12241 12150
spec 6715 51 6716
refl 12239
law 12244
subst 12242 2757 12226 12243 12245
+ 12101 1
+ 3948 3411
= 12247 12248
+ 12036 5
+ 12250 1
= 12251 12231
all 12252
spec 23 3888 1631
spec 12253 450 12254
spec 12249 51 12255
subst 12225 12239 12227 12246 12256
subst 12225 12227 12099 12238 12257
s 12098
= 1 12224
+ 12098 0
s 12261
+ 12101 0
s 12263
= 12264 208
add0 12098
law 12266
refl 12262
law 12268
subst 12265 12261 12098 12267 12269
addS 12098 0
law 12271
subst 12225 12262 12259 12270 12272
refl 12223
law 12274
subst 12260 12223 12259 12273 12275
= 10258 208
= 10257 1
* 2745 450
* 12226 598
= 12280 1
+ 450 3888
spec 6715 3888 6716
+ 11649 3888
* 51 598
+ 12285 3948
+ 1 3948
= 12286 12287
spec 56 450 1631
refl 12284
law 12290
subst 12288 11649 450 12289 12291
* 12226 1
+ 55 1163
= 12293 12294
spec 2736 142 2737
spec 12295 450 12296
subst 12281 12284 12282 12292 12297
subst 12281 12282 12098 12283 12298
= 10257 6248
= 649 1
= 1 2757
= 2757 1
+ 142 0
s 12304
= 2264 208
add0 142
law 12307
refl 12305
law 12309
subst 12306 12304 142 12308 12310
addS 142 0
law 12312
subst 12303 12305 647 12311 12313
refl 2555
law 12315
subst 12302 2555 647 12314 12316
subst 12301 2555 2745 2763 12317
refl 10230
law 12319
subst 12300 647 2745 12318 12320
subst 12278 12279 12098 12299 12321
refl 10231
law 12323
subst 12277 10230 12098 12322 12324
subst 12222 12259 12223 12276 12325
subst 12222 12223 12099 12258 12326
refl 12219
law 12328
subst 12221 10231 12099 12327 12329
= 11960 10263
refl 11956
law 12332
subst 12331 8 13 7077 12333
subst 12097 12219 12100 12330 12334
subst 12097 12100 11996 12218 12335
refl 11957
law 12337
subst 12096 11956 11996 12336 12338
subst 11991 11997 11989 12095 12339
subst 11990 11957 11989 12340 12338
+ 11986 12106
+ 6224 142
+ 11999 12343
+ 17 12344
+ 12345 12109
= 12346 1
+ 2691 11985
+ 11981 12348
+ 1 12349
+ 5 12350
+ 6360 12344
+ 11998 12352
+ 5 12353
+ 17 12354
= 12355 1
+ 5 12349
+ 1 12357
+ 17 12353
+ 5 12359
= 12360 8
= 12359 1
+ 5 12348
+ 11981 12363
+ 17 12352
+ 11998 12365
= 12366 12017
+ 17 12024
+ 6360 25
= 12368 12369
spec 2549 2691 2550
spec 12370 11985 12371
refl 12364
law 12373
subst 12367 12363 11987 12372 12374
+ 17 12017
+ 11998 25
= 12376 12377
spec 2549 11981 2550
spec 12378 12348 12379
subst 12362 12364 11988 12375 12380
refl 12358
law 12382
subst 12361 12357 11988 12381 12383
spec 2549 1 2550
spec 32 12349 12385
subst 12356 12358 11989 12384 12386
+ 11985 12106
+ 5 12388
+ 12344 12109
+ 17 12390
= 12391 25
= 12390 1
+ 2691 11984
+ 11981 12394
+ 1 12395
+ 11982 12396
+ 6360 12343
+ 11998 12398
+ 5 12399
+ 11999 12400
= 12401 1
+ 11982 12395
+ 1 12403
+ 11999 12399
+ 5 12405
= 12406 8
= 12405 1
+ 11982 12394
+ 11981 12409
+ 11999 12398
+ 11998 12411
= 12412 12017
+ 11999 12024
+ 11999 1
+ 6360 12415
= 12414 12416
+ 12037 1
+ 5 12418
= 12040 12419
all 12420
spec 34 11982 1631
spec 12421 2691 12422
spec 12417 11984 12423
refl 12410
law 12425
subst 12413 12409 12348 12424 12426
+ 11999 12017
+ 11998 12415
= 12428 12429
spec 12421 11981 12422
spec 12430 12394 12431
subst 12408 12410 12349 12427 12432
refl 12404
law 12434
subst 12407 12403 12349 12433 12435
+ 11999 8
+ 5 12415
= 12437 12438
spec 12421 1 12422
spec 12439 12395 12440
subst 12402 12404 12350 12436 12441
+ 11984 12106
+ 11982 12443
+ 12343 12109
+ 11999 12445
= 12446 12415
= 12445 1
+ 2691 127
+ 11981 12449
+ 1 12450
+ 11983 12451
+ 6360 142
+ 11998 12453
+ 5 12454
+ 6224 12455
= 12456 1
+ 11983 12450
+ 1 12458
+ 6224 12454
+ 5 12460
= 12461 8
= 12460 1
+ 11983 12449
+ 11981 12464
+ 6224 12453
+ 11998 12466
= 12467 12017
+ 6224 12024
+ 6360 12033
= 12469 12470
+ 6291 8
+ 6291 1
+ 5 12473
= 12472 12474
all 12475
spec 34 11983 1631
spec 12476 2691 12477
spec 12471 127 12478
refl 12465
law 12480
subst 12468 12464 12394 12479 12481
+ 6224 12017
+ 11998 12033
= 12483 12484
spec 12476 11981 12477
spec 12485 12449 12486
subst 12463 12465 12395 12482 12487
refl 12459
law 12489
subst 12462 12458 12395 12488 12490
+ 6224 8
+ 5 12033
= 12492 12493
spec 12476 1 12477
spec 12494 12450 12495
subst 12457 12459 12396 12491 12496
+ 127 12106
+ 11983 12498
+ 142 12109
+ 6224 12500
= 12501 12033
= 12500 1
+ 127 12105
+ 1 12504
+ 142 12108
+ 5 12506
= 12507 8
= 12506 1
+ 127 2691
+ 11981 12510
+ 142 6360
+ 11998 12512
= 12513 12017
spec 2559 2691 2560
refl 12511
law 12516
subst 12514 12510 12449 12515 12517
+ 142 12017
+ 11998 143
= 12519 12520
spec 2618 11981 2619
spec 12521 2691 12522
subst 12509 12511 12450 12518 12523
refl 12505
law 12525
subst 12508 12504 12450 12524 12526
spec 2618 1 2619
spec 2752 12105 12528
subst 12503 12505 12451 12527 12529
refl 12499
law 12531
subst 12502 12498 12451 12530 12532
+ 12343 1
+ 6224 143
= 12534 12535
+ 6291 5
+ 12537 1
= 12538 12472
all 12539
spec 23 11983 1631
spec 12540 127 12541
spec 12536 12106 12542
subst 12448 12499 12452 12533 12543
subst 12448 12452 12396 12497 12544
refl 12444
law 12546
subst 12447 12443 12396 12545 12547
+ 12344 1
+ 11999 12534
= 12549 12550
spec 12042 11984 12043
spec 12551 12106 12552
subst 12393 12444 12397 12548 12553
subst 12393 12397 12350 12442 12554
refl 12389
law 12556
subst 12392 12388 12350 12555 12557
+ 12345 1
+ 17 12549
= 12559 12560
spec 2569 11985 2570
spec 12561 12106 12562
subst 12347 12389 12351 12558 12563
subst 12347 12351 11989 12387 12564
+ 11986 10805
+ 12345 11973
= 12567 12559
= 11973 1
* 12099 1
* 12102 5
= 12571 1
* 12098 1
+ 55 12573
* 12101 5
+ 248 12575
= 12576 1
+ 1 12573
+ 5 12575
= 12579 8
= 12575 1
+ 4176 1163
* 3948 5
+ 12583 3962
= 12584 1
+ 11981 1163
+ 11998 3962
= 12587 12017
= 1760 6248
spec 66 450 1631
spec 12589 1 12590
refl 12586
law 12592
subst 12588 1163 2691 12591 12593
= 12584 7370
= 12583 1
* 142 2691
* 450 6360
= 12598 1
* 2662 450
* 11983 1
* 5 1163
= 12601 12602
spec 85 142 4246
spec 12603 450 12604
* 1196 450
* 1161 598
= 12607 6248
refl 12606
law 12609
subst 12608 1196 2662 2694 12610
= 1 12607
spec 4345 1 4346
spec 4161 450 12613
subst 12612 12606 12597 12614 12610
subst 12599 12606 12600 12611 12615
subst 12599 12600 11981 12605 12616
* 450 3962
= 12618 1163
refl 4177
law 12620
subst 12619 1163 2691 12591 12621
* 3948 1
* 450 1760
= 12623 12624
spec 4345 450 4346
spec 12625 1 12626
subst 12596 4177 12597 12622 12627
subst 12596 12597 11981 12617 12628
refl 12582
law 12630
subst 12595 4176 11981 12629 12631
subst 12585 12586 12105 12594 12632
* 12101 1
+ 12623 1760
= 12634 12635
* 12250 1
* 12036 1
+ 12638 59
= 12637 12639
all 12640
spec 80 3888 1631
spec 12641 450 12642
spec 12636 1 12643
subst 12581 12582 12105 12633 12644
refl 12578
law 12646
subst 12580 12573 12105 12645 12647
+ 1 12575
= 12576 12649
refl 12574
law 12651
subst 12650 55 1 2725 12652
subst 12577 12578 12106 12648 12653
* 12102 1
+ 55 12634
= 12655 12656
spec 2736 12098 2737
spec 12657 1 12658
subst 12572 12574 12106 12654 12659
= 11973 64
subst 12661 10231 12099 12327 11976
subst 12569 12570 12106 12660 12662
refl 12566
law 12664
subst 12568 10805 12106 12663 12665
+ 1 11973
= 11979 12667
= 11970 1
= 11970 2558
= 11969 1
= 11969 70
refl 11963
law 12673
subst 12672 10231 12099 12327 12674
subst 12671 12132 11993 12176 12675
refl 11964
law 12677
subst 12670 11963 11993 12676 12678
subst 12669 12020 11986 12054 12679
+ 11964 10805
refl 12681
law 12682
subst 12668 11964 11986 12680 12683
subst 11980 12566 12342 12666 12684
subst 11980 12342 11989 12565 12685
subst 11980 11989 11957 12341 12686
subst 11972 10805 17 11978 12687
subst 11962 11964 598 11968 12688
mp 11958 11959 12689
intro 12690
mp 11955 1631 12691
intro 12692
gen 12693
mp 11950 1631 12694
intro 12695
dne 12696
mp 11947 1631 12697
intro 12698
gen 12699
mp 551 11942 12700
intro 12701
dne 12702
mp 565 11936 12703
intro 12704
intro 12705
intro 12706
gen 12707
gen 12708
gen 12709
gen 12710
gen 12711
mp 575 11929 12712
intro 12713
* 752 1291
+ 127 12715
= 12716 1
* 1 2687
* 127 127
* 17 12719
* 1 12720
+ 17 1436
+ 5 12722
+ 12721 12723
+ 4229 12724
+ 12718 12725
+ 64 12726
* 5 1291
+ 12728 127
* 12729 647
+ 12730 17
= 1 12731
= 12731 1
+ 12721 12722
+ 4229 12734
+ 12718 12735
+ 64 12736
+ 12737 5
* 5 1431
* 142 142
* 127 12740
* 5 12741
+ 127 3585
+ 12742 12743
+ 4129 12744
+ 12739 12745
+ 3617 12746
+ 12747 17
= 12748 1
+ 12736 5
+ 64 12750
+ 12746 17
+ 3617 12752
+ 3617 1
= 12753 12754
= 12752 1
+ 12735 5
+ 12718 12757
+ 12745 17
+ 12739 12759
+ 12739 1
= 12760 12761
= 12759 1
+ 12734 5
+ 4229 12764
+ 12744 17
+ 4129 12766
+ 4129 1
= 12767 12768
= 12766 1
+ 12722 5
+ 12721 12771
+ 12743 17
+ 12742 12773
+ 12742 1
= 12774 12775
= 12773 1
+ 5 1436
+ 17 12778
+ 127 25
+ 17 128
= 12780 12781
spec 2753 5 2754
spec 12782 1436 12783
+ 1436 5
+ 17 12785
+ 3585 17
+ 127 12787
= 12788 128
+ 3585 1
+ 1 3585
= 12790 12791
spec 15 1436 1631
spec 12792 5 12793
refl 12786
law 12795
subst 12789 12785 12778 12794 12796
+ 12743 1
+ 127 12790
= 12798 12799
spec 2772 1436 2773
spec 12800 5 12801
subst 12777 12786 12779 12797 12802
subst 12777 12779 12723 12784 12803
refl 12772
law 12805
subst 12776 12771 12723 12804 12806
+ 12744 1
+ 12742 12798
= 12808 12809
* 450 450
* 142 12811
* 17 12812
+ 12813 5
+ 12814 1
+ 12813 8
= 12815 12816
all 12817
spec 23 12721 1631
spec 12818 12722 12819
spec 12810 5 12820
subst 12770 12772 12724 12807 12821
refl 12765
law 12823
subst 12769 12764 12724 12822 12824
+ 12745 1
+ 4129 12808
= 12826 12827
* 17 3888
+ 12829 5
+ 12830 1
+ 12829 8
= 12831 12832
all 12833
spec 23 4229 1631
spec 12834 12734 12835
spec 12828 5 12836
subst 12763 12765 12725 12825 12837
refl 12758
law 12839
subst 12762 12757 12725 12838 12840
+ 12746 1
+ 12739 12826
= 12842 12843
* 17 3804
+ 12845 5
+ 12846 1
+ 12845 8
= 12847 12848
all 12849
spec 23 12718 1631
spec 12850 12735 12851
spec 12844 5 12852
subst 12756 12758 12726 12841 12853
refl 12751
law 12855
subst 12755 12750 12726 12854 12856
+ 12747 1
+ 3617 12842
= 12858 12859
+ 12785 1
+ 1436 8
= 12861 12862
all 12863
spec 23 64 1631
spec 12864 12736 12865
spec 12860 5 12866
subst 12749 12751 12727 12857 12867
= 12731 42
= 12730 1
+ 4229 17
+ 64 12871
* 12872 2541
+ 4129 127
+ 3617 12874
* 12875 2745
= 12876 1
+ 64 12718
+ 12878 12735
+ 3617 12739
+ 12880 1
+ 3617 12761
= 12881 12882
spec 12864 12718 12865
spec 12883 12735 12884
* 64 2541
* 12871 2541
+ 12886 12887
* 3617 2745
* 12874 2745
+ 12889 12890
= 12891 1
+ 12878 12887
+ 12880 12890
= 12894 12881
= 12890 1
+ 4229 12721
+ 12897 12722
+ 4129 12742
+ 12899 1
+ 4129 12775
= 12900 12901
spec 12834 12721 12835
spec 12902 12722 12903
* 4229 2541
* 17 2541
+ 12905 12906
* 4129 2745
* 127 2745
+ 12908 12909
= 12910 1
+ 12897 12906
+ 12899 12909
= 12913 12900
= 12909 1
+ 3650 1436
* 127 51
+ 12917 3585
= 12918 12791
refl 12916
law 12920
subst 12919 3650 17 3651 12921
* 127 317
+ 12917 339
= 12923 12924
* 142 8
+ 1194 1196
= 12926 12927
all 12928
spec 74 17 1631
spec 12929 51 12930
spec 12925 127 12931
subst 12915 12916 12722 12922 12932
refl 12912
law 12934
subst 12914 12906 12722 12933 12935
+ 1 12909
= 12910 12937
= 12908 1
* 4229 51
* 4229 127
+ 12940 12941
* 4129 51
* 4129 142
+ 12943 12944
= 12945 1
+ 4229 12941
+ 4129 12944
= 12948 12768
= 12944 1
* 1436 127
* 1 12951
* 3585 142
* 5 12953
= 12954 59
spec 4298 127 4299
refl 12952
law 12957
subst 12955 12951 12720 12956 12958
* 4129 1
* 5 4296
= 12960 12961
spec 85 1436 4246
spec 12962 127 12963
subst 12950 12952 12721 12959 12964
refl 12947
law 12966
subst 12949 12941 12721 12965 12967
+ 1 12944
= 12945 12969
spec 53 4229 1631
refl 12942
law 12972
subst 12970 12940 4229 12971 12973
subst 12946 12947 12897 12968 12974
* 4129 317
+ 12943 12960
= 12976 12977
* 12829 8
* 12829 5
* 12829 1
+ 12980 12981
= 12979 12982
all 12983
spec 74 4229 1631
spec 12984 51 12985
spec 12978 127 12986
subst 12939 12942 12897 12975 12987
refl 12907
law 12989
subst 12938 12905 12897 12988 12990
subst 12911 12912 12898 12936 12991
* 12874 1
+ 12960 339
= 12993 12994
* 12830 1
+ 12981 59
= 12996 12997
all 12998
spec 80 4229 1631
spec 12999 17 13000
spec 12995 2541 13001
subst 12896 12907 12898 12992 13002
subst 12896 12898 12735 12904 13003
refl 12893
law 13005
subst 12895 12887 12735 13004 13006
+ 1 12890
= 12891 13008
= 12889 1
* 64 51
* 64 127
+ 13011 13012
* 3617 51
* 3617 142
+ 13014 13015
= 13016 1
+ 64 13012
+ 3617 13015
= 13019 12754
* 3617 1
* 5 70
= 13021 13022
spec 85 5 4246
spec 13023 127 13024
refl 13018
law 13026
subst 13020 13012 12718 13025 13027
+ 1 13015
= 13016 13029
spec 53 64 1631
refl 13013
law 13032
subst 13030 13011 64 13031 13033
subst 13017 13018 12878 13028 13034
* 3617 317
+ 13014 13021
= 13036 13037
* 1436 8
* 1436 5
+ 13040 4268
= 13039 13041
all 13042
spec 74 64 1631
spec 13043 51 13044
spec 13038 127 13045
subst 13010 13013 12878 13035 13046
refl 12888
law 13048
subst 13009 12886 12878 13047 13049
subst 12892 12893 12879 13007 13050
* 12875 1
+ 13021 12993
= 13052 13053
* 12785 1
+ 4268 59
= 13055 13056
all 13057
spec 80 64 1631
spec 13058 12871 13059
spec 13054 2541 13060
subst 12877 12888 12879 13051 13061
subst 12877 12879 12737 12885 13062
* 12872 384
* 12875 647
= 13065 13052
= 647 1
= 1 2555
= 2555 1
s 4912
= 12305 208
refl 13070
law 13072
subst 13071 4912 127 4914 13073
addS 127 0
law 13075
subst 13069 13070 384 13074 13076
refl 2553
law 13078
subst 13068 2553 384 13077 13079
subst 13067 2553 2541 2561 13080
refl 13064
law 13082
subst 13066 384 2541 13081 13083
* 1 647
= 12730 13085
= 12729 1
+ 64 4229
+ 13088 17
+ 3617 4129
+ 13090 1
+ 3617 12768
= 13091 13092
spec 12864 4229 12865
spec 13093 17 13094
= 12729 6643
= 12728 1
* 1 12778
* 5 25
+ 3617 59
= 13099 13100
spec 73 5 2821
spec 13101 1436 13102
= 12728 59
= 1291 1
= 1291 42
refl 531
law 13107
subst 13106 434 1436 4238 13108
subst 13105 12785 12778 12794 13109
refl 534
law 13111
subst 13104 531 12778 13110 13112
subst 13097 13098 13088 13103 13113
refl 535
law 13115
subst 13096 534 13088 13114 13116
subst 13087 13089 12872 13095 13117
refl 536
law 13119
subst 13086 535 12872 13118 13120
subst 12870 13064 12873 13084 13121
subst 12870 12873 12737 13063 13122
refl 537
law 13124
subst 12869 536 12737 13123 13125
subst 12733 12738 12727 12868 13126
subst 12732 537 12727 13127 13125
+ 12721 12778
+ 4229 13129
+ 12718 13130
+ 64 13131
+ 17 13132
+ 17 3585
+ 12742 13134
+ 4129 13135
+ 12739 13136
+ 3617 13137
+ 127 13138
= 13139 1
+ 17 13131
+ 64 13141
+ 127 13137
+ 3617 13143
= 13144 12754
= 13143 1
+ 17 13130
+ 12718 13147
+ 127 13136
+ 12739 13149
= 13150 12761
= 13149 1
+ 17 13129
+ 4229 13153
+ 127 13135
+ 4129 13155
= 13156 12768
= 13155 1
+ 12721 12779
+ 127 13134
+ 12742 13160
= 13161 12775
refl 13159
law 13163
subst 13162 12779 12723 12784 13164
+ 127 12775
+ 12742 128
= 13166 13167
spec 2753 12721 2754
spec 13168 12778 13169
subst 13158 13159 12724 13165 13170
refl 13154
law 13172
subst 13157 13153 12724 13171 13173
+ 127 12768
+ 4129 128
= 13175 13176
spec 2753 4229 2754
spec 13177 13129 13178
subst 13152 13154 12725 13174 13179
refl 13148
law 13181
subst 13151 13147 12725 13180 13182
+ 127 12761
+ 12739 128
= 13184 13185
spec 2753 12718 2754
spec 13186 13130 13187
subst 13146 13148 12726 13183 13188
refl 13142
law 13190
subst 13145 13141 12726 13189 13191
+ 127 12754
+ 3617 128
= 13193 13194
spec 2753 64 2754
spec 13195 13131 13196
subst 13140 13142 12727 13192 13197
= 12716 128
= 12715 1
+ 1 2700
+ 51 13201
* 13202 12778
+ 5 3846
+ 51 13204
* 13205 13134
= 13206 1
+ 12718 12897
+ 64 13208
+ 12778 13209
+ 12739 12899
+ 3617 13211
+ 13134 13212
= 13213 1
+ 12721 1436
+ 4229 13215
+ 12718 13216
+ 64 13217
+ 5 13218
+ 12742 3585
+ 4129 13220
+ 12739 13221
+ 3617 13222
+ 17 13223
= 13224 1
+ 5 13217
+ 64 13226
+ 17 13222
+ 3617 13228
= 13229 12754
= 13228 1
+ 5 13216
+ 12718 13232
+ 17 13221
+ 12739 13234
= 13235 12761
= 13234 1
+ 5 13215
+ 4229 13238
+ 17 13220
+ 4129 13240
= 13241 12768
+ 17 12775
+ 12742 25
= 13243 13244
spec 2549 12721 2550
spec 13245 1436 13246
refl 13239
law 13248
subst 13242 13238 13129 13247 13249
+ 17 12768
+ 4129 25
= 13251 13252
spec 2549 4229 2550
spec 13253 13215 13254
subst 13237 13239 13130 13250 13255
refl 13233
law 13257
subst 13236 13232 13130 13256 13258
+ 17 12761
+ 12739 25
= 13260 13261
spec 2549 12718 2550
spec 13262 13216 13263
subst 13231 13233 13131 13259 13264
refl 13227
law 13266
subst 13230 13226 13131 13265 13267
+ 17 12754
+ 3617 25
= 13269 13270
spec 2549 64 2550
spec 13271 13217 13272
subst 13225 13227 13132 13268 13273
+ 1436 13209
+ 5 13275
+ 3585 13212
+ 17 13277
= 13278 25
= 13277 1
+ 1436 13208
+ 64 13281
+ 3585 13211
+ 3617 13283
= 13284 12754
= 13283 1
+ 1436 12897
+ 12718 13287
+ 3585 12899
+ 12739 13289
= 13290 12761
= 13289 1
+ 1436 12721
+ 4229 13293
+ 3585 12742
+ 4129 13295
= 13296 12768
spec 12792 12721 12793
refl 13294
law 13299
subst 13297 13293 13215 13298 13300
+ 3585 12768
+ 4129 12790
= 13302 13303
+ 3888 8
+ 3888 1
+ 5 13306
= 13305 13307
all 13308
spec 34 1436 1631
spec 13309 4229 13310
spec 13304 12721 13311
subst 13292 13294 13216 13301 13312
refl 13288
law 13314
subst 13291 13287 13216 13313 13315
+ 3585 12761
+ 12739 12790
= 13317 13318
spec 13309 12718 13310
spec 13319 12897 13320
subst 13286 13288 13217 13316 13321
refl 13282
law 13323
subst 13285 13281 13217 13322 13324
+ 3585 12754
+ 3617 12790
= 13326 13327
spec 13309 64 13310
spec 13328 13208 13329
subst 13280 13282 13218 13325 13330
refl 13276
law 13332
subst 13279 13275 13218 13331 13333
+ 13134 1
+ 17 12790
= 13335 13336
spec 2569 1436 2570
spec 13337 13209 13338
subst 13214 13276 13219 13334 13339
subst 13214 13219 13132 13274 13340
* 51 12778
* 13201 12778
+ 13342 13343
* 51 13134
* 13204 13134
+ 13345 13346
= 13347 1
+ 12778 13343
+ 13134 13346
= 13350 13335
= 13346 1
+ 12718 12721
+ 13088 13353
+ 12739 12742
+ 13090 13355
= 13356 1
+ 4229 13353
+ 64 13358
+ 4129 13355
+ 3617 13360
= 13361 12754
+ 4129 12761
+ 12739 12768
= 13363 13364
+ 12829 1
+ 5 13366
= 12832 13367
all 13368
spec 34 4229 1631
spec 13369 12718 13370
spec 13365 12721 13371
refl 13359
law 13373
subst 13362 13358 13208 13372 13374
spec 13093 13353 13094
subst 13357 13359 13209 13375 13376
* 2700 12778
+ 13098 13378
* 5 13134
* 3846 13134
+ 13380 13381
= 13382 1
+ 13088 13378
+ 13090 13381
= 13385 13091
= 13381 1
* 2700 5
* 2700 1436
+ 13388 13389
* 3846 17
* 3846 3585
+ 13391 13392
= 13393 1
+ 12718 13389
+ 12739 13392
= 13396 12761
= 13392 1
* 127 1436
* 1 13399
* 142 3585
* 5 13401
= 13402 59
= 13401 1
* 434 127
* 1290 142
= 13406 2662
refl 13405
law 13408
subst 13407 434 1436 4238 13409
= 1 13406
* 142 339
= 4216 13412
spec 4162 17 4163
spec 13413 127 13414
subst 13411 13405 13399 13415 13409
subst 13404 13405 12951 13410 13416
subst 13404 12951 12720 12956 13417
refl 13400
law 13419
subst 13403 13399 12720 13418 13420
spec 4245 1436 4247
subst 13398 13400 12721 13421 13422
refl 13395
law 13424
subst 13397 13389 12721 13423 13425
+ 1 13392
= 13393 13427
= 13391 1
* 1 163
* 5 161
= 13431 59
refl 13430
law 13433
subst 13432 163 2687 4152 13434
spec 4245 5 4247
subst 13429 13430 12718 13435 13436
refl 13390
law 13438
subst 13428 13388 12718 13437 13439
subst 13394 13395 13353 13426 13440
* 3846 25
+ 13391 4243
= 13442 13443
* 1426 8
* 1426 5
* 1426 1
+ 13446 13447
= 13445 13448
all 13449
spec 74 2700 1631
spec 13450 5 13451
spec 13444 1436 13452
subst 13387 13390 13353 13441 13453
refl 13384
law 13455
subst 13386 13378 13353 13454 13456
+ 1 13381
= 13382 13458
refl 13379
law 13460
subst 13459 13098 13088 13103 13461
subst 13383 13384 13354 13457 13462
* 13204 1
+ 59 4243
= 13464 13465
spec 79 2700 12214
spec 13466 12778 13467
subst 13352 13379 13354 13463 13468
subst 13352 13354 13209 13377 13469
refl 13349
law 13471
subst 13351 13343 13209 13470 13472
+ 1 13346
= 13347 13474
= 13345 1
* 51 1436
+ 248 13477
* 51 3585
+ 7804 13479
= 13480 1
+ 5 13477
+ 17 13479
= 13483 25
spec 56 1436 1631
refl 13482
law 13486
subst 13484 13477 1436 13485 13487
+ 1 13479
= 13480 13489
spec 56 5 1631
refl 13478
law 13492
subst 13490 248 5 13491 13493
subst 13481 13482 12778 13488 13494
* 51 25
+ 7804 55
= 13496 13497
* 51 8
+ 248 55
= 13499 13500
all 13501
spec 74 51 1631
spec 13502 5 13503
spec 13498 1436 13504
subst 13476 13478 12778 13495 13505
refl 13344
law 13507
subst 13475 13342 12778 13506 13508
subst 13348 13349 13210 13473 13509
* 13205 1
+ 55 13464
= 13511 13512
spec 2736 13201 2737
spec 13513 12778 13514
subst 13207 13344 13210 13510 13515
subst 13207 13210 13132 13341 13516
* 13202 531
* 13205 1291
= 13519 13511
refl 13518
law 13521
subst 13520 531 12778 13110 13522
* 1 1291
= 12715 13524
= 752 1
+ 13201 51
+ 13204 51
= 13528 1
+ 51 2700
+ 1 13530
+ 5 317
+ 51 8
= 13532 13533
spec 34 1 1631
spec 33 51 13535
spec 13534 2700 13536
+ 2700 51
+ 1 13538
+ 3846 51
+ 5 13540
= 13541 8
+ 3846 1
+ 1 3846
= 13543 13544
spec 15 2700 1631
spec 13545 51 13546
refl 13539
law 13548
subst 13542 13538 13530 13547 13549
+ 13204 1
+ 5 13543
= 13551 13552
spec 22 2700 12092
spec 13553 51 13554
subst 13529 13539 13531 13550 13555
subst 13529 13531 13202 13537 13556
s 13201
= 1 13528
+ 13201 0
s 13560
+ 13204 0
s 13562
= 13563 208
add0 13201
law 13565
refl 13561
law 13567
subst 13564 13560 13201 13566 13568
addS 13201 0
law 13570
subst 13529 13561 13558 13569 13571
refl 13527
law 13573
subst 13559 13527 13558 13572 13574
= 752 208
= 654 1
* 2541 1
* 2745 5
= 13579 1
+ 55 339
+ 248 1194
= 13582 1
+ 1 339
+ 5 1194
= 13585 8
refl 13584
law 13587
subst 13586 339 2700 4252 13588
+ 1 1194
= 13582 13590
refl 13581
law 13592
subst 13591 55 1 2725 13593
subst 13583 13584 13201 13589 13594
* 2745 1
+ 55 1196
= 13596 13597
spec 2736 127 2737
spec 13598 1 13599
subst 13580 13581 13201 13595 13600
= 654 64
refl 389
law 13603
subst 13602 384 2541 13081 13604
subst 13577 13578 13201 13601 13605
refl 530
law 13607
subst 13576 389 13201 13606 13608
subst 13526 13558 13527 13575 13609
subst 13526 13527 13202 13557 13610
refl 532
law 13612
subst 13525 530 13202 13611 13613
subst 13200 13518 13203 13523 13614
subst 13200 13203 13132 13517 13615
refl 533
law 13617
subst 13199 532 13132 13616 13618
subst 12717 13133 12727 13198 13619
subst 12717 12727 537 13128 13620
gen 13621
gen 13622
gen 13623
gen 13624
mp 542 12714 13625
intro 13626
imp 509 11536
all 13628
imp 13629 89
all 13630
imp 13631 89
imp 219 13632
all 13633
spec 13633 1 1631
spec 107 1 1631
mp 107 13635 13636
intro 13637
imp 388 11536
all 13639
imp 13640 89
all 13641
imp 13642 89
imp 465 13643
imp 13633 13644
all 13645
= 7 0
imp 13647 89
all 13648
imp 13649 89
imp 13650 520
all 13651
imp 13652 89
all 13653
imp 13654 89
imp 112 13655
ind 13633
s 5444
* 13658 1
* 268 0
s 13660
= 13659 13661
imp 13662 89
all 13663
imp 13664 89
imp 13650 13665
all 13666
spec 13653 0 1631
spec 196 1 1631
imp 112 201
imp 266 13670
spec 4509 0 4510
spec 13671 1 13672
mp 13650 13673 1631
mp 112 13674 5656
mp 195 13669 13675
intro 13676
dne 13677
intro 13678
gen 13679
mp 13667 13668 13680
intro 13681
intro 13682
mp 13656 13657 13683
spec 10764 5 10765
mp 117 13685 10767
mp 465 13686 1631
mp 219 1631 13687
* 10258 17
s 13689
= 11546 13690
imp 13691 89
all 13692
imp 13693 89
imp 4490 13694
all 13695
imp 13696 89
all 13697
imp 13698 89
* 470 5
= 13700 11728
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
* 600 5
= 13707 11739
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 1258 13714
imp 11675 13715
imp 10256 13716
imp 1778 13717
imp 5434 3975
imp 330 13719
all 13720
* 771 5
s 11764
= 13722 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 465 13730
imp 4477 13731
imp 13721 13732
imp 4592 13733
all 13734
imp 449 3979
imp 330 13736
all 13737
* 804 5
* 9551 1
s 13740
= 13739 13741
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 465 13748
imp 461 13749
imp 13738 13750
imp 4630 13751
all 13752
all 13753
spec 486 127 1631
spec 13754 17 13755
spec 13735 17 13756
spec 13718 5 13757
mp 445 13758 1631
mp 457 13759 1631
spec 107 17 1631
mp 4379 13760 13761
mp 826 13762 1631
* 11869 17
s 13764
= 11897 13765
imp 13766 89
all 13767
imp 13768 89
imp 7625 13769
all 13770
imp 13771 89
all 13772
imp 13773 89
= 7 859
imp 13775 89
all 13776
imp 13777 89
* 10515 1
* 10546 17
s 13780
= 13779 13781
imp 13782 89
all 13783
imp 13784 89
imp 13778 13785
all 13786
imp 13787 89
all 13788
imp 13789 89
* 142 13765
+ 13791 17
* 11869 13792
s 13793
= 11897 13794
imp 13795 89
all 13796
imp 13797 89
imp 7625 13798
all 13799
* 17 11728
+ 13801 1
spec 13788 13802 1631
* 804 1
= 13804 5
imp 13805 89
all 13806
imp 13807 89
s 11973
* 11595 13809
* 127 13809
+ 13811 5
* 10258 13812
s 13813
= 1 13794
* 11869 1
s 13816
* 142 13817
+ 13818 1
* 11869 13819
s 13820
* 11871 13817
= 13821 13822
* 10546 1
s 13824
* 5 13825
+ 13826 1
* 10546 13827
s 13828
* 10546 5
s 13830
* 13831 13825
= 13829 13832
all 13833
spec 497 10258 1631
spec 13834 127 13835
spec 13823 5 13836
refl 13814
law 13838
subst 13815 13814 13810 13837 13839
imp 4822 89
* 11871 13765
= 11897 13842
imp 13843 89
all 13844
imp 13845 89
* 10546 450
s 13847
= 13804 13848
imp 13849 89
all 13850
imp 13851 89
* 13848 5
= 13804 13853
imp 13854 89
all 13855
imp 13856 89
imp 13852 13857
= 11821 17
imp 13859 89
all 13860
imp 13861 89
= 11821 69
imp 13863 89
all 13864
imp 13865 89
imp 13862 13866
all 13867
* 208 598
s 13869
spec 350 13870 1631
spec 13868 11595 13871
spec 13858 13809 13872
= 13779 13848
imp 13874 89
all 13875
imp 13876 89
imp 4968 13877
spec 13878 1 1631
spec 224 142 11490
spec 352 142 4491
mp 7625 13881 1631
mp 9698 13880 13882
mp 13841 13883 1631
mp 1299 13879 13884
mp 11901 13873 13885
mp 13846 1631 13886
intro 13887
* 10546 127
s 13889
* 13848 13890
= 13779 13891
imp 13892 89
all 13893
imp 13894 89
subst 935 1 142 1631 2997
* 859 776
s 13897
* 13898 1
= 13899 5
imp 13900 89
all 13901
imp 13902 89
* 13809 11595
= 1 13842
* 11871 1
* 1 11871
= 13906 13907
spec 66 11595 1631
spec 13908 13809 13909
refl 13810
law 13911
subst 13905 13810 13904 13910 13912
* 9521 1
= 13914 13765
imp 13915 89
all 13916
imp 13917 89
= 13899 13890
imp 13919 89
all 13920
imp 13921 89
* 13890 5
= 13899 13923
imp 13924 89
all 13925
imp 13926 89
imp 13922 13927
* 1786 809
s 13929
* 13930 1
= 13931 17
imp 13932 89
all 13933
imp 13934 89
= 13931 69
imp 13936 89
all 13937
imp 13938 89
imp 13935 13939
all 13940
spec 350 9492 1631
spec 13941 13809 13942
spec 13928 11595 13943
* 9492 17
= 13945 13809
spec 13916 17 1631
mp 13946 13947 1631
intro 13948
mp 13918 13944 13949
subst 13903 13904 13810 13913 13950
subst 13895 142 1 13896 13951
mp 13846 1631 13952
intro 13953
mp 13841 13888 13954
intro 13955
dne 13956
subst 13808 13810 13814 13840 13957
intro 13958
gen 13959
mp 13800 13803 13960
intro 13961
mp 13790 1631 13962
intro 13963
gen 13964
mp 13703 1631 13965
intro 13966
dne 13967
mp 13774 1631 13968
intro 13969
gen 13970
mp 13706 13763 13971
intro 13972
dne 13973
mp 13699 1631 13974
intro 13975
gen 13976
mp 13631 13688 13977
intro 13978
dne 13979
intro 13980
intro 13981
gen 13982
mp 13646 13684 13983
mp 13634 13638 13984
intro 13985
intro 13986
gen 13987
gen 13988
mp 529 13627 13989
intro 13990
s 163
* 17 13992
+ 13993 5
* 127 13994
s 13995
= 13996 1
* 17 17
* 5 13998
* 1 13999
+ 2661 3617
+ 14000 14001
+ 51 14002
s 434
* 14004 13992
= 1 14005
= 14005 1
+ 51 3617
+ 51 2661
* 14008 14009
+ 51 1436
+ 51 2687
* 14011 14012
= 14013 1
+ 14000 3617
+ 14009 14015
* 5 12720
+ 14017 1436
+ 14012 14018
= 14019 1
+ 2661 14015
+ 51 14021
+ 2687 14018
+ 51 14023
= 14024 317
+ 14017 1
+ 2687 14026
+ 14017 2689
= 14027 14028
+ 1431 8
+ 1431 1
+ 5 14031
= 14030 14032
all 14033
spec 34 2661 1631
spec 14034 14000 14035
spec 14029 3617 14036
refl 14022
law 14038
subst 14025 14021 14002 14037 14039
+ 14012 1
+ 51 2689
= 14041 14042
+ 2601 1
= 14044 13533
all 14045
spec 23 51 1631
spec 14046 2661 14047
spec 14043 14015 14048
subst 14020 14022 14003 14040 14049
* 51 14009
* 3617 14009
+ 14051 14052
* 51 14012
* 1436 14012
+ 14054 14055
= 14056 1
+ 14009 14052
+ 14012 14055
= 14059 14041
= 14055 1
+ 3617 14000
+ 1436 1
+ 1 1436
= 14063 14064
spec 15 3617 1631
spec 14065 14000 14066
* 3617 2661
+ 13014 14068
* 1436 51
* 1436 2687
+ 14070 14071
= 14072 1
+ 3617 14068
+ 1436 14071
= 14075 14063
= 14071 1
* 1 13998
* 5 14078
* 5 12719
* 17 14080
= 14081 1
* 64 13998
spec 13023 13998 13024
* 59 13998
* 69 12719
* 1 12719
= 14086 14087
= 70 2661
spec 66 5 1631
spec 14089 1 14090
refl 14085
law 14092
subst 14088 59 64 14091 14093
= 1 14086
spec 4144 1 4145
spec 84 13998 14096
subst 14095 14085 14079 14097 14093
subst 14082 14085 14083 14094 14098
subst 14082 14083 14000 14084 14099
* 17 2661
* 5 14101
* 127 2687
* 17 14103
= 14104 70
= 14103 1
* 2661 17
spec 4275 17 4276
* 70 17
* 163 127
= 14110 2700
refl 14109
law 14112
subst 14111 70 2661 2703 14113
= 1 14110
spec 4143 17 4286
subst 14115 14109 14101 14116 14113
subst 14106 14109 14107 14114 14117
subst 14106 14107 14078 14108 14118
refl 14102
law 14120
subst 14105 14101 14078 14119 14121
spec 6366 2661 6367
subst 14077 14102 14079 14122 14123
subst 14077 14079 14000 14100 14124
refl 14074
law 14126
subst 14076 14068 14000 14125 14127
+ 1 14071
= 14072 14129
spec 53 3617 1631
refl 14069
law 14132
subst 14130 13014 3617 14131 14133
subst 14073 14074 14062 14128 14134
* 1436 317
+ 14070 4268
= 14136 14137
* 3585 8
+ 4131 4296
= 14139 14140
all 14141
spec 74 3617 1631
spec 14142 51 14143
spec 14138 2661 14144
subst 14061 14069 14062 14135 14145
subst 14061 14062 14015 14067 14146
refl 14058
law 14148
subst 14060 14052 14015 14147 14149
+ 1 14055
= 14056 14151
= 14054 1
* 51 51
* 51 2661
+ 14154 14155
* 51 2687
+ 14154 14157
= 14158 1
+ 51 14155
+ 51 14157
= 14161 317
spec 56 2661 1631
refl 14160
law 14164
subst 14162 14155 2661 14163 14165
+ 1 14157
= 14158 14167
spec 56 51 1631
refl 14156
law 14170
subst 14168 14154 51 14169 14171
subst 14159 14160 14009 14166 14172
* 51 317
+ 14154 55
= 14174 14175
spec 13502 51 13503
spec 14176 2661 14177
subst 14153 14156 14009 14173 14178
refl 14053
law 14180
subst 14152 14051 14009 14179 14181
subst 14057 14058 14016 14150 14182
* 14011 1
+ 55 4268
= 14184 14185
spec 2736 3617 2737
spec 14186 14009 14187
subst 14014 14053 14016 14183 14188
subst 14014 14016 14003 14050 14189
* 14008 488
* 14011 13992
= 14192 14184
= 13992 1
+ 2661 51
+ 1 2687
= 2689 14196
spec 15 2661 1631
spec 14197 51 14198
s 2661
+ 2687 51
= 1 14201
= 14201 1
+ 2661 0
s 14204
+ 2687 0
s 14206
= 14207 208
add0 2661
law 14209
refl 14205
law 14211
subst 14208 14204 2661 14210 14212
addS 2661 0
law 14214
subst 14203 14205 14200 14213 14215
refl 14195
law 14217
subst 14202 14195 14200 14216 14218
= 13992 208
refl 488
law 14221
subst 14220 70 2661 2703 14222
subst 14194 14200 14195 14219 14223
subst 14194 14195 14009 14199 14224
refl 14191
law 14226
subst 14193 488 14009 14225 14227
* 1 13992
= 14005 14229
= 14004 1
+ 3617 51
spec 14065 51 14066
s 3617
+ 1436 51
= 1 14235
= 14235 1
+ 3617 0
s 14238
+ 1436 0
s 14240
= 14241 208
add0 3617
law 14243
refl 14239
law 14245
subst 14242 14238 3617 14244 14246
addS 3617 0
law 14248
subst 14237 14239 14234 14247 14249
refl 14232
law 14251
subst 14236 14232 14234 14250 14252
= 14004 208
refl 493
law 14255
subst 14254 69 3617 3618 14256
subst 14231 14234 14232 14253 14257
subst 14231 14232 14008 14233 14258
refl 494
law 14260
subst 14230 493 14008 14259 14261
subst 14007 14191 14010 14228 14262
subst 14007 14010 14003 14190 14263
subst 14006 494 14003 14264 14261
+ 14002 51
+ 2687 1436
+ 14017 14267
+ 14268 51
= 14269 1
+ 51 14001
+ 14000 14271
+ 14017 317
+ 51 14026
= 14273 14274
* 17 12741
+ 14276 8
+ 14276 1
+ 5 14278
= 14277 14279
all 14280
spec 34 14000 1631
spec 14281 51 14282
spec 14275 14001 14283
+ 14001 51
+ 14000 14285
+ 14267 51
+ 14017 14287
= 14288 14026
= 14287 1
+ 2661 14008
+ 2687 317
= 14292 14042
spec 14034 51 14035
spec 14293 3617 14294
+ 2661 14232
+ 2687 14235
= 14297 2689
refl 14296
law 14299
subst 14298 14232 14008 14233 14300
+ 14267 1
+ 2687 14063
= 14302 14303
+ 1431 5
+ 14305 1
= 14306 14030
all 14307
spec 23 2661 1631
spec 14308 3617 14309
spec 14304 51 14310
subst 14290 14296 14291 14301 14311
subst 14290 14291 14271 14295 14312
refl 14286
law 14314
subst 14289 14285 14271 14313 14315
+ 14268 1
+ 14017 14302
= 14317 14318
+ 14276 5
+ 14320 1
= 14321 14277
all 14322
spec 23 14000 1631
spec 14323 14001 14324
spec 14319 51 14325
subst 14270 14286 14272 14316 14326
subst 14270 14272 14003 14284 14327
s 14002
= 1 14269
+ 14002 0
s 14331
+ 14268 0
s 14333
= 14334 208
add0 14002
law 14336
refl 14332
law 14338
subst 14335 14331 14002 14337 14339
addS 14002 0
law 14341
subst 14270 14332 14329 14340 14342
refl 14266
law 14344
subst 14330 14266 14329 14343 14345
= 13996 208
= 13995 1
* 1 3617
+ 14349 5
+ 1 14350
* 17 14351
* 5 1436
+ 14353 17
+ 5 14354
* 127 14355
= 14356 1
* 17 14350
+ 70 14358
* 127 14354
+ 163 14360
= 14361 1
+ 2661 14358
+ 2687 14360
= 14364 2689
= 14360 1
* 17 14349
+ 14367 69
* 127 14353
+ 14369 434
= 14370 1
+ 14000 69
+ 14017 434
= 14373 14026
refl 14372
law 14375
subst 14374 69 3617 3618 14376
+ 1 434
= 14370 14378
= 14369 1
* 17 3617
* 1 14381
* 5 13399
= 14383 59
= 13399 1
* 3617 17
spec 6366 17 6367
* 69 17
= 13405 2700
refl 14388
law 14390
subst 14389 69 3617 3618 14391
= 1 13405
spec 6376 17 6377
subst 14393 14388 14381 14394 14391
subst 14385 14388 14386 14392 14395
subst 14385 14386 13999 14387 14396
refl 14382
law 14398
subst 14384 14381 13999 14397 14399
* 2661 3617
spec 4275 3617 4276
* 70 3617
* 163 1436
= 14404 4229
refl 14403
law 14406
subst 14405 70 2661 2703 14407
= 1 14404
spec 4143 3617 4286
subst 14409 14403 14367 14410 14407
subst 14380 14403 14401 14408 14411
subst 14380 14401 14382 14402 14412
subst 14380 14382 14000 14400 14413
refl 14368
law 14415
subst 14379 14367 14000 14414 14416
subst 14371 14372 14015 14377 14417
+ 14353 1
* 127 14419
+ 14369 339
= 14420 14421
spec 12929 14349 12930
spec 14422 5 14423
subst 14366 14368 14015 14418 14424
refl 14363
law 14426
subst 14365 14358 14015 14425 14427
+ 1 14360
= 14361 14429
refl 14359
law 14431
subst 14430 70 2661 2703 14432
subst 14362 14363 14021 14428 14433
spec 12929 1 12930
spec 12156 14350 14435
subst 14357 14359 14021 14434 14436
subst 14357 14021 14002 14037 14437
= 13995 339
= 13994 1
+ 14350 1
+ 14354 5
= 14442 1
+ 14349 13
+ 14353 8
+ 5 14419
= 14445 14446
* 17 3585
+ 14448 8
+ 14448 1
+ 5 14450
= 14449 14451
all 14452
spec 34 14349 1631
spec 14453 1 14454
spec 14447 5 14455
+ 14349 8
+ 14353 18
= 14458 14419
refl 14457
law 14460
subst 14459 8 13 7077 14461
+ 14354 1
+ 14353 25
= 14463 14464
+ 14448 5
+ 14466 1
= 14467 14449
all 14468
spec 23 14349 1631
spec 14469 5 14470
spec 14465 1 14471
subst 14443 14457 14444 14462 14472
subst 14443 14444 14351 14456 14473
= 13994 13
= 13993 1
* 5 14009
* 17 14012
= 14478 1
+ 5 14349
spec 2626 14349 2627
* 5 2661
+ 2811 14482
* 17 2687
+ 3650 14484
= 14485 1
+ 5 14482
+ 17 14484
= 14488 25
= 14484 1
* 64 17
spec 13023 17 13024
* 59 17
* 69 127
= 14494 2700
refl 14493
law 14496
subst 14495 59 64 14091 14497
= 1 14494
spec 84 17 14096
subst 14499 14493 14482 14500 14497
subst 14490 14493 14491 14498 14501
subst 14490 14491 14349 14492 14502
refl 14487
law 14504
subst 14489 14482 14349 14503 14505
+ 1 14484
= 14485 14507
refl 14483
law 14509
subst 14508 2811 5 12166 14510
subst 14486 14487 14480 14506 14511
spec 12173 2661 12174
subst 14479 14483 14480 14512 14513
subst 14479 14480 14350 14481 14514
= 13993 70
refl 489
law 14517
subst 14516 488 14009 14225 14518
subst 14476 14477 14350 14515 14519
refl 490
law 14521
subst 14475 489 14350 14520 14522
subst 14440 14441 14351 14474 14523
refl 491
law 14525
subst 14439 490 14351 14524 14526
subst 14348 14352 14002 14438 14527
refl 492
law 14529
subst 14347 491 14002 14528 14530
subst 13997 14329 14266 14346 14531
subst 13997 14266 14003 14328 14532
subst 13997 14003 494 14265 14533
gen 14534
gen 14535
gen 14536
mp 498 13991 14537
intro 14538
* 8862 5
* 9492 1
s 14541
= 14540 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
= 58 450
imp 14550 89
all 14551
spec 10255 208 1631
spec 321 1 1631
mp 321 14553 14554
spec 4498 127 4511
+ 208 5
= 14557 17
spec 507 5 1631
+ 6 17
= 14560 1
+ 51 13
+ 183 5
= 1 14563
= 14563 1
+ 2603 5
= 14566 1
+ 51 18
= 14568 317
refl 13533
law 14570
subst 14569 8 13 7077 14571
+ 2603 1
= 14573 2544
spec 14046 5 14047
spec 14574 1 14575
subst 14567 13533 14562 14572 14576
= 14563 13
refl 7
law 14579
subst 14578 6 2601 2647 14580
subst 14565 14044 14562 14577 14581
subst 14564 7 14562 14582 14580
+ 317 5
spec 14046 1 14047
spec 14045 5 14585
= 14560 42
= 6 1
+ 1 51
spec 15 1 1631
spec 14 51 14590
= 1 2625
= 2625 1
+ 1 0
s 14594
= 2633 208
add0 1
law 14597
refl 14595
law 14599
subst 14596 14594 1 14598 14600
addS 1 0
law 14602
subst 14593 14595 208 14601 14603
refl 14589
law 14605
subst 14592 14589 208 14604 14606
subst 14588 14589 317 14591 14607
refl 14557
law 14609
subst 14587 208 317 14608 14610
subst 14561 14584 14562 14586 14611
subst 14561 14562 7 14583 14612
subst 14561 7 17 1631 14613
mp 14558 14559 14614
intro 14615
mp 509 14556 14616
mp 1662 14617 1631
mp 1258 14555 14618
* 10397 5
s 13914
= 14620 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
* 8862 1
* 8861 8861
* 8861 14630
s 14631
= 14629 14632
imp 14633 89
all 14634
= 317 8861
imp 14636 89
all 14637
imp 14638 89
spec 432 466 1631
= 317 654
imp 14641 89
all 14642
imp 14643 89
imp 330 14644
imp 5382 14645
spec 337 183 1631
spec 14646 450 14647
mp 5378 14648 11706
mp 4592 14649 1631
mp 14639 14640 14650
* 649 776
s 14652
* 14653 5
s 13899
= 14654 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
* 647 10396
* 3452 14663
+ 14664 5
* 10397 14665
= 14666 14621
imp 14667 89
all 14668
imp 14669 89
* 384 8861
* 2166 14671
+ 14672 1
spec 14660 14673 1631
* 8862 14673
* 9492 14672
s 14676
= 14675 14677
spec 14668 14672 1631
= 14666 1
* 8862 14672
+ 14681 14629
* 10397 14664
+ 14683 14620
= 14684 1
+ 14681 14632
* 10396 10396
* 10396 14687
s 14688
+ 14683 14689
= 14690 1
* 599 14672
s 14692
+ 14681 14693
* 9430 14664
s 14695
+ 14683 14696
= 14697 1
+ 8862 599
* 14699 14672
s 14700
+ 10397 9430
* 14702 14664
s 14703
* 1 14664
s 14705
= 14704 14706
= 1 9521
= 9521 1
+ 384 183
* 14710 598
s 14711
+ 647 384
* 14713 605
s 14714
= 14715 1
+ 8861 599
s 14717
= 1 14702
+ 10397 1
+ 10396 1
s 14721
= 14720 14722
spec 11 8861 1631
spec 14723 599 14724
refl 14699
law 14726
subst 14719 14699 14718 14725 14727
= 14715 208
* 14713 1
+ 657 389
= 14730 14731
+ 649 5
* 14733 1
+ 3124 59
= 14734 14735
all 14736
spec 80 384 1631
spec 14737 183 14738
spec 14732 598 14739
refl 14712
law 14741
subst 14729 14711 14717 14740 14742
subst 14716 14718 14699 14728 14743
s 6241
= 9521 14745
+ 384 17
s 14747
= 1 14713
addS 384 17
law 14750
refl 14710
law 14752
subst 14749 14710 14748 14751 14753
= 649 208
+ 647 127
= 1 14756
refl 14747
law 14758
subst 14757 14747 142 1631 14759
refl 647
law 14761
subst 14755 142 14747 14760 14762
subst 12301 14748 14710 14754 14763
refl 9492
law 14765
subst 14746 647 14710 14764 14766
subst 14709 14712 14699 14744 14767
subst 14708 9492 14699 14768 14766
refl 14701
law 14770
subst 14707 14699 9492 14769 14771
+ 14681 14692
s 14773
+ 14683 14695
s 14775
= 14776 208
= 1 14703
* 14702 1
* 10397 1
* 9430 1
+ 14780 14781
= 14779 14782
+ 14653 5
* 14784 1
* 14653 1
+ 14786 59
= 14785 14787
all 14788
spec 80 8862 1631
spec 14789 599 14790
spec 14783 14672 14791
refl 14700
law 14793
subst 14778 14700 14773 14792 14794
refl 14774
law 14796
subst 14777 14773 14700 14795 14797
addS 14681 14692
law 14799
subst 14698 14774 14701 14798 14800
subst 14698 14701 14677 14772 14801
+ 14683 208
= 14690 14803
= 1 14695
= 14695 1
* 183 2166
* 598 14671
* 14807 14808
* 605 14663
* 1 14810
= 14811 14688
* 384 3452
= 1 14813
= 14813 1
* 384 282
* 647 8616
= 14817 657
refl 14816
law 14819
subst 14818 282 598 1631 14820
+ 14353 2687
+ 3617 14822
+ 5 14823
= 1 14817
= 14817 1
+ 5 3617
* 2541 14827
* 2745 12722
= 14829 1
+ 14827 14822
+ 12722 1
+ 17 14063
= 14832 14833
spec 2569 3617 2570
spec 14834 14822 14835
* 51 14827
* 127 14827
+ 14837 14838
* 51 12722
* 142 12722
+ 14840 14841
= 14842 1
+ 14827 14838
+ 12722 14841
= 14845 14832
= 14841 1
+ 2687 14353
+ 1 1431
= 14031 14849
spec 15 2687 1631
spec 14850 14353 14851
* 127 3617
+ 163 14853
* 142 1436
+ 161 14855
= 14856 1
+ 2687 14853
+ 1431 14855
= 14859 14031
= 14855 1
* 5 434
* 17 1290
= 14863 70
refl 14862
law 14865
subst 14864 434 1436 4238 14866
* 2687 17
spec 4140 17 4146
* 163 17
* 161 127
= 14871 2700
refl 14870
law 14873
subst 14872 163 2687 4152 14874
= 1 14871
spec 4158 17 4164
subst 14876 14870 14853 14877 14874
subst 14861 14870 14868 14875 14878
subst 14861 14868 14862 14869 14879
subst 14861 14862 14353 14867 14880
refl 14858
law 14882
subst 14860 14853 14353 14881 14883
+ 1 14855
= 14856 14885
refl 14854
law 14887
subst 14886 163 2687 4152 14888
subst 14857 14858 14848 14884 14889
* 142 25
+ 161 1196
= 14891 14892
* 450 8
+ 1161 1163
= 14894 14895
all 14896
spec 74 127 1631
spec 14897 5 14898
spec 14893 3617 14899
subst 14847 14854 14848 14890 14900
subst 14847 14848 14822 14852 14901
refl 14844
law 14903
subst 14846 14838 14822 14902 14904
+ 1 14841
= 14842 14906
= 14840 1
* 51 3617
+ 248 14909
+ 7804 13477
= 14911 1
+ 5 14909
+ 17 13477
= 14914 25
spec 56 3617 1631
refl 14913
law 14917
subst 14915 14909 3617 14916 14918
+ 1 13477
= 14911 14920
refl 14910
law 14922
subst 14921 248 5 13491 14923
subst 14912 14913 14827 14919 14924
spec 13498 3617 13504
subst 14908 14910 14827 14925 14926
refl 14839
law 14928
subst 14907 14837 14827 14927 14929
subst 14843 14844 14831 14905 14930
spec 13598 14827 13599
subst 14830 14839 14831 14931 14932
subst 14830 14831 14824 14836 14933
* 2541 282
* 2745 8616
= 14936 13596
= 8616 1
* 2603 5
* 2541 17
= 14940 1
+ 248 69
+ 7804 434
= 14943 1
+ 5 69
+ 17 434
= 14946 25
refl 14945
law 14948
subst 14947 69 3617 3618 14949
= 14943 14378
refl 14942
law 14952
subst 14951 248 5 13491 14953
subst 14944 14945 14827 14950 14954
= 13578 13581
spec 2736 17 2737
spec 14956 5 14957
subst 14941 14942 14827 14955 14958
= 8616 2661
= 384 1
spec 6644 51 6645
= 1 2553
= 2553 1
= 13070 208
refl 2634
law 14966
subst 14965 2355 17 2357 14967
addS 17 0
law 14969
subst 14964 2634 183 14968 14970
refl 2629
law 14972
subst 14963 2629 183 14971 14973
subst 14961 2629 2603 14962 14974
refl 282
law 14976
subst 14960 183 2603 14975 14977
subst 14938 14939 14827 14959 14978
refl 14935
law 14980
subst 14937 282 14827 14979 14981
* 1 8616
= 14817 14983
subst 14984 384 2541 13081 14820
subst 14826 14935 14828 14982 14985
subst 14826 14828 14824 14934 14986
subst 14825 14816 14824 14987 14820
+ 5 2687
* 2603 14989
+ 17 1431
* 2541 14991
= 14992 1
+ 3617 14353
+ 14989 14994
+ 1436 14448
+ 14991 14996
= 14997 1
+ 2687 14994
+ 5 14999
+ 1431 14996
+ 17 15001
= 15002 25
= 15001 1
+ 3617 14848
+ 1431 14448
+ 1436 15006
= 15007 14063
refl 15005
law 15009
subst 15008 14848 14822 14852 15010
+ 1431 14063
+ 1436 14031
= 15012 15013
+ 3804 8
+ 3804 1
+ 5 15016
= 15015 15017
all 15018
spec 34 2687 1631
spec 15019 3617 15020
spec 15014 14353 15021
subst 15004 15005 14823 15011 15022
refl 15000
law 15024
subst 15003 14999 14823 15023 15025
+ 14991 1
+ 17 14031
= 15027 15028
spec 2569 2687 2570
spec 15029 14994 15030
subst 14998 15000 14824 15026 15031
* 51 14989
* 17 14989
+ 15033 15034
* 51 14991
* 127 14991
+ 15036 15037
= 15038 1
+ 14989 15034
+ 14991 15037
= 15041 15027
= 15037 1
+ 69 14484
* 127 1431
+ 434 15045
= 15046 1
+ 3617 14484
+ 1436 15045
= 15049 14063
= 15045 1
* 3617 127
spec 6366 127 6367
* 434 142
= 15054 2662
refl 14494
law 15056
subst 15055 69 3617 3618 15057
= 1 15054
spec 6376 127 6377
subst 15059 14494 14484 15060 15057
subst 15051 14494 15052 15058 15061
subst 15051 15052 14353 15053 15062
refl 15048
law 15064
subst 15050 14484 14353 15063 15065
+ 1 15045
= 15046 15067
refl 15044
law 15069
subst 15068 69 3617 3618 15070
subst 15047 15048 14994 15066 15071
* 127 25
+ 434 339
= 15073 15074
spec 12929 5 12930
spec 15075 2687 15076
subst 15043 15044 14994 15072 15077
refl 15040
law 15079
subst 15042 15034 14994 15078 15080
+ 1 15037
= 15038 15082
= 15036 1
+ 248 14157
* 51 1431
+ 7804 15086
= 15087 1
+ 5 14157
+ 17 15086
= 15090 25
spec 56 2687 1631
refl 15089
law 15093
subst 15091 14157 2687 15092 15094
+ 1 15086
= 15087 15096
refl 15085
law 15098
subst 15097 248 5 13491 15099
subst 15088 15089 14989 15095 15100
spec 13498 2687 13504
subst 15084 15085 14989 15101 15102
refl 15035
law 15104
subst 15083 15033 14989 15103 15105
subst 15039 15040 14995 15081 15106
spec 14956 14989 14957
subst 14993 15035 14995 15107 15108
subst 14993 14995 14824 15032 15109
* 2603 2166
* 2541 3452
= 15112 13578
= 3452 1
* 2541 5
* 2745 17
= 15116 1
+ 248 163
+ 7804 161
= 15119 1
+ 5 163
+ 17 161
= 15122 25
refl 15121
law 15124
subst 15123 163 2687 4152 15125
+ 1 161
= 15119 15127
refl 15118
law 15129
subst 15128 248 5 13491 15130
subst 15120 15121 14989 15126 15131
spec 13598 5 13599
subst 15117 15118 14989 15132 15133
= 3452 2661
refl 2166
law 15136
subst 15135 384 2541 13081 15137
subst 15114 15115 14989 15134 15138
refl 15111
law 15140
subst 15113 2166 14989 15139 15141
* 1 3452
= 14813 15143
refl 14807
law 15145
subst 15144 183 2603 14975 15146
subst 14815 15111 14990 15142 15147
subst 14815 14990 14824 15110 15148
subst 14815 14824 14816 14988 15149
subst 14815 14816 8861 14821 15150
subst 14814 14807 8861 15151 15146
* 10396 1
= 15153 14688
= 1 14810
= 14810 1
* 598 384
* 15157 8861
* 605 647
* 15159 10396
* 1 10396
= 15160 15161
spec 6242 384 6243
refl 15158
law 15164
subst 15162 15157 8861 15163 15165
= 1 15160
* 15159 1
* 605 657
= 15168 15169
spec 6270 384 6271
spec 15170 8861 15171
subst 15167 15158 14808 15172 15165
subst 15156 15158 14630 15166 15173
refl 14808
law 15175
subst 15155 14808 14630 15174 15176
refl 14631
law 15178
subst 15154 14630 14808 15177 15179
subst 14812 8861 14807 15152 15180
* 3452 1
* 9430 15182
* 14813 4631
= 15183 15184
* 9476 59
* 654 4775
= 15186 15187
all 15188
* 3138 59
* 1002 70
= 15190 15191
all 15192
all 15193
spec 440 183 1631
spec 15194 598 15195
spec 15189 2166 15196
spec 15185 14671 15197
subst 14806 14809 14631 15181 15198
refl 14692
law 15200
subst 14805 14692 14631 15199 15201
refl 14686
law 15203
subst 14804 14631 14692 15202 15204
subst 14691 14694 14677 14802 15205
+ 14683 1
= 14684 15207
refl 14682
law 15209
subst 15208 14629 14632 1631 15210
subst 14685 14686 14677 15206 15211
+ 14664 1
* 10397 15213
+ 14683 14780
= 15214 15215
* 14653 8
+ 14654 14786
= 15217 15218
all 15219
spec 74 8862 1631
spec 15220 14672 15221
spec 15216 1 15222
subst 14680 14682 14677 15212 15223
mp 14678 14679 15224
intro 15225
mp 14670 14674 15226
intro 15227
mp 14662 1631 15228
intro 15229
gen 15230
mp 14635 14651 15231
intro 15232
dne 15233
mp 14628 1631 15234
intro 15235
gen 15236
mp 14552 14619 15237
intro 15238
dne 15239
mp 14549 1631 15240
intro 15241
gen 15242
mp 464 1631 15243
intro 15244
dne 15245
intro 15246
intro 15247
intro 15248
intro 15249
gen 15250
gen 15251
gen 15252
gen 15253
mp 487 14539 15254
intro 15255
* 1290 69
= 15257 1
* 127 83
* 127 69
* 142 15260
= 15261 1
* 127 13022
* 161 163
= 1 15264
spec 4158 70 4164
refl 436
law 15267
subst 15265 436 15263 15266 15268
= 15261 1196
= 15260 1
* 17 163
= 1 15272
= 15272 1
= 15272 70
refl 13022
law 15276
subst 15275 70 2661 2703 15277
subst 15274 14482 14349 14503 15278
subst 15273 13022 14349 15279 15277
* 17 64
= 14853 1
* 1 69
= 14862 59
refl 15283
law 15285
subst 15284 69 3617 3618 15286
* 2661 5
spec 4275 5 4276
* 70 5
= 14870 2661
refl 15290
law 15292
subst 15291 70 2661 2703 15293
= 1 14870
spec 4143 5 4286
subst 15295 15290 15281 15296 15293
subst 15282 15290 15288 15294 15297
subst 15282 15288 15283 15289 15298
subst 15282 15283 14349 15287 15299
= 15260 339
refl 83
law 15302
subst 15301 59 64 14091 15303
subst 15271 15281 14349 15300 15304
subst 15271 14349 13022 15280 15305
refl 15259
law 15307
subst 15270 83 13022 15306 15308
subst 15262 15263 436 15269 15309
spec 13413 59 13414
subst 15258 15259 436 15310 15311
gen 15312
gen 15313
gen 15314
gen 15315
mp 441 15256 15316
intro 15317
* 17 13998
s 15319
= 1029 15320
imp 15321 89
all 15322
imp 15323 89
s 59
* 6 15325
= 15326 427
spec 15322 15325 1631
s 64
* 208 15329
* 1 1
* 1 15331
s 15332
= 15330 15333
* 6 5
s 15335
* 9109 15336
= 15337 1
+ 15331 15332
+ 15331 15339
+ 15331 15340
+ 1 15341
+ 1 15342
+ 1 15343
+ 51 15344
+ 51 15345
* 208 208
* 208 15347
s 15348
* 6 6
* 6 15350
s 15351
= 1 15352
= 15352 1
+ 15345 51
+ 425 426
+ 425 15356
+ 425 15357
+ 5 15358
+ 5 15359
+ 5 15360
+ 51 15361
+ 15362 51
= 15363 1
+ 15344 51
+ 51 15365
+ 15361 51
+ 51 15367
= 15368 317
= 15367 1
+ 51 15343
+ 1 15371
spec 13534 15343 13536
+ 15343 51
+ 1 15374
+ 15360 51
+ 5 15376
= 15377 8
= 15376 1
+ 51 15342
+ 1 15380
spec 13534 15342 13536
+ 15342 51
+ 1 15383
+ 15359 51
+ 5 15385
= 15386 8
= 15385 1
+ 51 15341
+ 1 15389
spec 13534 15341 13536
+ 15341 51
+ 1 15392
+ 15358 51
+ 5 15394
= 15395 8
= 15394 1
+ 51 15340
+ 15331 15398
+ 425 317
+ 425 1
+ 51 15401
= 15400 15402
+ 13998 8
+ 13998 1
+ 5 15405
= 15404 15406
all 15407
spec 34 15331 1631
spec 15408 51 15409
spec 15403 15340 15410
+ 15340 51
+ 15331 15412
+ 15357 51
+ 425 15414
= 15415 15401
= 15414 1
+ 51 15339
+ 15331 15418
spec 15403 15339 15410
+ 15339 51
+ 15331 15421
+ 15356 51
+ 425 15423
= 15424 15401
= 15423 1
+ 51 15332
+ 15331 15427
spec 15403 15332 15410
+ 15332 51
+ 15331 15430
+ 426 51
+ 425 15432
= 15433 15401
+ 426 1
+ 1 426
= 15435 15436
spec 15 15332 1631
spec 15437 51 15438
refl 15431
law 15440
subst 15434 15430 15427 15439 15441
+ 15356 1
+ 425 15435
= 15443 15444
+ 13998 5
+ 15446 1
= 15447 15404
all 15448
spec 23 15331 1631
spec 15449 15332 15450
spec 15445 51 15451
subst 15426 15431 15428 15442 15452
subst 15426 15428 15418 15429 15453
refl 15422
law 15455
subst 15425 15421 15418 15454 15456
+ 15357 1
+ 425 15443
= 15458 15459
spec 15449 15339 15450
spec 15460 51 15461
subst 15417 15422 15419 15457 15462
subst 15417 15419 15398 15420 15463
refl 15413
law 15465
subst 15416 15412 15398 15464 15466
+ 15358 1
+ 425 15458
= 15468 15469
spec 15449 15340 15450
spec 15470 51 15471
subst 15397 15413 15399 15467 15472
subst 15397 15399 15389 15411 15473
refl 15393
law 15475
subst 15396 15392 15389 15474 15476
+ 15359 1
+ 5 15468
= 15478 15479
spec 22 15341 12092
spec 15480 51 15481
subst 15388 15393 15390 15477 15482
subst 15388 15390 15380 15391 15483
refl 15384
law 15485
subst 15387 15383 15380 15484 15486
+ 15360 1
+ 5 15478
= 15488 15489
spec 22 15342 12092
spec 15490 51 15491
subst 15379 15384 15381 15487 15492
subst 15379 15381 15371 15382 15493
refl 15375
law 15495
subst 15378 15374 15371 15494 15496
+ 15361 1
+ 5 15488
= 15498 15499
spec 22 15343 12092
spec 15500 51 15501
subst 15370 15375 15372 15497 15502
subst 15370 15372 15345 15373 15503
refl 15366
law 15505
subst 15369 15365 15345 15504 15506
+ 15362 1
+ 51 15498
= 15508 15509
spec 14046 15344 14047
spec 15510 51 15511
subst 15364 15366 15346 15507 15512
s 15345
= 1 15363
+ 15345 0
s 15516
+ 15362 0
s 15518
= 15519 208
add0 15345
law 15521
refl 15517
law 15523
subst 15520 15516 15345 15522 15524
addS 15345 0
law 15526
subst 15364 15517 15514 15525 15527
refl 15355
law 15529
subst 15515 15355 15514 15528 15530
= 15352 208
= 15351 1
+ 1 15331
+ 1 15534
+ 51 15535
* 317 15536
+ 5 425
+ 5 15538
+ 51 15539
* 2601 15540
= 15541 1
+ 1 15340
+ 15536 15543
+ 5 15357
+ 15540 15545
= 15546 1
+ 15535 15543
+ 51 15548
+ 15539 15545
+ 51 15550
= 15551 317
= 15550 1
+ 15534 15543
+ 1 15554
+ 15538 15545
+ 5 15556
= 15557 8
= 15556 1
+ 15331 15543
+ 1 15560
+ 425 15545
+ 5 15562
= 15563 8
+ 425 8
+ 5 15401
= 15565 15566
spec 15408 1 15409
spec 15567 15340 15568
refl 15561
law 15570
subst 15564 15560 15342 15569 15571
+ 15538 1
= 15573 15566
spec 22 15331 12092
spec 15574 15543 15575
subst 15559 15561 15343 15572 15576
refl 15555
law 15578
subst 15558 15554 15343 15577 15579
+ 15539 1
+ 5 15573
= 15581 15582
spec 22 15534 12092
spec 15583 15543 15584
subst 15553 15555 15344 15580 15585
refl 15549
law 15587
subst 15552 15548 15344 15586 15588
+ 15540 1
+ 51 15581
= 15590 15591
spec 14046 15535 14047
spec 15592 15543 15593
subst 15547 15549 15345 15589 15594
* 51 15536
* 1 15536
+ 15596 15597
* 51 15540
* 5 15540
+ 15599 15600
= 15601 1
+ 15536 15597
+ 15540 15600
= 15604 15590
= 15600 1
* 1 15535
+ 52 15607
* 5 15539
+ 2811 15609
= 15610 1
+ 1 15607
+ 5 15609
= 15613 8
= 15609 1
* 1 15534
+ 15331 15616
* 5 15538
+ 425 15618
= 15619 15401
* 5 8
+ 425 59
= 15621 15622
spec 73 1 2821
spec 15623 15331 15624
refl 15617
law 15626
subst 15620 15616 15339 15625 15627
spec 15623 15534 15624
subst 15615 15617 15340 15628 15629
refl 15612
law 15631
subst 15614 15607 15340 15630 15632
+ 1 15609
= 15610 15634
refl 15608
law 15636
subst 15635 52 1 2829 15637
subst 15611 15612 15543 15633 15638
spec 2836 15535 2837
subst 15606 15608 15543 15639 15640
refl 15603
law 15642
subst 15605 15597 15543 15641 15643
+ 1 15600
= 15601 15645
= 15599 1
* 51 15535
+ 14154 15648
* 51 15539
+ 14154 15650
= 15651 1
+ 51 15648
+ 51 15650
= 15654 317
= 15650 1
* 51 15534
+ 55 15657
* 51 15538
+ 248 15659
= 15660 1
+ 1 15657
+ 5 15659
= 15663 8
= 15659 1
* 51 15331
+ 55 15666
* 51 425
+ 248 15668
= 15669 1
+ 1 15666
+ 5 15668
= 15672 8
spec 56 15331 1631
refl 15671
law 15675
subst 15673 15666 15331 15674 15676
+ 1 15668
= 15669 15678
refl 15667
law 15680
subst 15679 55 1 2725 15681
subst 15670 15671 15534 15677 15682
spec 13502 1 13503
spec 13501 15331 15684
subst 15665 15667 15534 15683 15685
refl 15662
law 15687
subst 15664 15657 15534 15686 15688
+ 1 15659
= 15660 15690
refl 15658
law 15692
subst 15691 55 1 2725 15693
subst 15661 15662 15535 15689 15694
spec 13501 15534 15684
subst 15656 15658 15535 15695 15696
refl 15653
law 15698
subst 15655 15648 15535 15697 15699
+ 1 15650
= 15651 15701
refl 15649
law 15703
subst 15702 14154 51 14169 15704
subst 15652 15653 15536 15700 15705
spec 14176 15535 14177
subst 15647 15649 15536 15706 15707
refl 15598
law 15709
subst 15646 15596 15536 15708 15710
subst 15602 15603 15544 15644 15711
spec 2736 1 2737
spec 2735 15536 15713
subst 15542 15598 15544 15712 15714
subst 15542 15544 15345 15595 15715
* 317 15347
* 2601 15350
= 15718 2733
= 15350 1
* 317 317
* 2601 2601
= 15722 1
+ 317 15534
spec 14045 15534 14585
* 1 317
+ 14174 15726
* 51 2601
* 5 2601
+ 15728 15729
= 15730 1
+ 317 15726
+ 2601 15729
= 15733 14044
= 15729 1
+ 52 15331
+ 2811 425
+ 1 425
= 15737 15738
refl 15736
law 15740
subst 15739 52 1 2829 15741
spec 2836 1 2837
subst 15735 15736 15534 15742 15743
refl 15732
law 15745
subst 15734 15726 15534 15744 15746
+ 1 15729
= 15730 15748
= 15728 1
+ 14154 248
= 15751 1
+ 51 55
+ 51 248
= 15754 317
refl 15753
law 15756
subst 15755 55 1 2725 15757
+ 1 248
= 15751 15759
refl 14175
law 15761
subst 15760 14154 51 14169 15762
subst 15752 15753 317 15758 15763
spec 14176 1 14177
subst 15750 14175 317 15764 15765
refl 15727
law 15767
subst 15749 14174 317 15766 15768
subst 15731 15732 15724 15747 15769
spec 2735 317 15713
subst 15723 15727 15724 15770 15771
subst 15723 15724 15536 15725 15772
* 317 208
* 2601 6
= 15775 2733
refl 15774
law 15777
subst 15776 208 317 14608 15778
* 1 6
= 15350 15780
refl 15347
law 15782
subst 15781 208 317 14608 15783
subst 15720 15774 15721 15779 15784
subst 15720 15721 15536 15773 15785
refl 15717
law 15787
subst 15719 15347 15536 15786 15788
* 1 15350
= 15351 15790
refl 15348
law 15792
subst 15791 208 317 14608 15793
subst 15533 15717 15537 15789 15794
subst 15533 15537 15345 15716 15795
refl 15349
law 15797
subst 15532 15348 15345 15796 15798
subst 15354 15514 15355 15531 15799
subst 15354 15355 15346 15513 15800
subst 15353 15349 15346 15801 15798
+ 51 317
+ 51 15534
* 15803 15804
+ 51 2601
+ 51 15538
* 15806 15807
= 15808 1
+ 1 15543
+ 51 15810
+ 15804 15811
+ 5 15545
+ 51 15813
+ 15807 15814
= 15815 1
+ 15534 15811
+ 51 15817
+ 15538 15814
+ 51 15819
= 15820 317
= 15819 1
+ 15331 15811
+ 1 15823
+ 425 15814
+ 5 15825
= 15826 8
= 15825 1
+ 15331 15810
+ 51 15829
+ 425 15813
+ 51 15831
= 15832 317
= 15831 1
spec 15567 15543 15568
subst 15834 15561 15343 15572 15835
refl 15830
law 15837
subst 15833 15829 15343 15836 15838
spec 15403 15810 15410
subst 15828 15830 15371 15839 15840
refl 15824
law 15842
subst 15827 15823 15371 15841 15843
spec 15574 15811 15575
subst 15822 15824 15372 15844 15845
subst 15822 15372 15345 15373 15846
refl 15818
law 15848
subst 15821 15817 15345 15847 15849
+ 15807 1
+ 51 15573
= 15851 15852
spec 14046 15534 14047
spec 15853 15811 15854
subst 15816 15818 15346 15850 15855
* 51 15804
* 317 15804
+ 15857 15858
* 51 15807
* 2601 15807
+ 15860 15861
= 15862 1
+ 15804 15858
+ 15807 15861
= 15865 15851
= 15861 1
+ 1 15339
+ 15804 15868
+ 5 15356
+ 15807 15870
= 15871 1
+ 15534 15868
+ 51 15873
+ 15538 15870
+ 51 15875
= 15876 317
= 15875 1
+ 15331 15868
+ 1 15879
+ 425 15870
+ 5 15881
= 15882 8
spec 15567 15339 15568
refl 15880
law 15885
subst 15883 15879 15543 15884 15886
spec 15574 15868 15575
subst 15878 15880 15810 15887 15888
refl 15874
law 15890
subst 15877 15873 15810 15889 15891
spec 15853 15868 15854
subst 15872 15874 15811 15892 15893
* 1 15804
+ 15857 15895
* 5 15807
+ 15860 15897
= 15898 1
+ 15804 15895
+ 15807 15897
= 15901 15851
= 15897 1
+ 52 15616
+ 2811 15618
= 15905 1
+ 1 15616
+ 5 15618
= 15908 8
refl 15907
law 15910
subst 15909 15616 15339 15625 15911
+ 1 15618
= 15905 15913
refl 15904
law 15915
subst 15914 52 1 2829 15916
subst 15906 15907 15868 15912 15917
spec 2836 15534 2837
subst 15903 15904 15868 15918 15919
refl 15900
law 15921
subst 15902 15895 15868 15920 15922
+ 1 15897
= 15898 15924
= 15860 1
+ 14154 15657
+ 14154 15659
= 15928 1
+ 51 15657
+ 51 15659
= 15931 317
refl 15930
law 15933
subst 15932 15657 15534 15686 15934
= 15928 15690
refl 15927
law 15937
subst 15936 14154 51 14169 15938
subst 15929 15930 15804 15935 15939
spec 14176 15534 14177
subst 15926 15927 15804 15940 15941
refl 15896
law 15943
subst 15925 15857 15804 15942 15944
subst 15899 15900 15869 15923 15945
spec 2735 15804 15713
subst 15867 15896 15869 15946 15947
subst 15867 15869 15811 15894 15948
refl 15864
law 15950
subst 15866 15858 15811 15949 15951
+ 1 15861
= 15862 15953
refl 15859
law 15955
subst 15954 15857 15804 15942 15956
subst 15863 15864 15812 15952 15957
* 15806 1
+ 55 2733
= 15959 15960
spec 2736 317 2737
spec 15961 15804 15962
subst 15809 15859 15812 15958 15963
subst 15809 15812 15346 15856 15964
* 208 1
s 15966
* 15803 15967
* 15806 15336
= 15969 15959
= 15336 1
+ 15534 51
+ 15538 51
= 15973 1
+ 51 15331
+ 1 15975
spec 13534 15331 13536
+ 15331 51
+ 1 15978
+ 425 51
+ 5 15980
= 15981 8
= 15401 15738
spec 15 15331 1631
spec 15983 51 15984
refl 15979
law 15986
subst 15982 15978 15975 15985 15987
spec 15574 51 15575
subst 15974 15979 15976 15988 15989
subst 15974 15976 15804 15977 15990
s 15534
= 1 15973
+ 15534 0
s 15994
+ 15538 0
s 15996
= 15997 208
add0 15534
law 15999
refl 15995
law 16001
subst 15998 15994 15534 16000 16002
addS 15534 0
law 16004
subst 15974 15995 15992 16003 16005
refl 15972
law 16007
subst 15993 15972 15992 16006 16008
= 15336 208
= 15335 1
* 317 1
* 2601 5
= 16013 1
+ 55 15331
+ 248 425
= 16016 15738
refl 16015
law 16018
subst 16017 55 1 2725 16019
spec 2735 1 15713
subst 16014 16015 15534 16020 16021
= 15335 64
refl 15966
law 16024
subst 16023 208 317 14608 16025
subst 16011 16012 15534 16022 16026
refl 15967
law 16028
subst 16010 15966 15534 16027 16029
subst 15971 15992 15972 16009 16030
subst 15971 15972 15804 15991 16031
refl 15968
law 16033
subst 15970 15967 15804 16032 16034
* 1 15336
= 15337 16036
s 208
= 9109 1
+ 317 51
+ 2601 51
= 16041 1
+ 51 14589
+ 51 2625
= 16044 317
refl 16043
law 16046
subst 16045 14589 317 14591 16047
spec 14045 51 14585
subst 16042 16043 15803 16048 16049
s 317
= 1 16041
+ 317 0
s 16053
+ 2601 0
s 16055
= 16056 208
add0 317
law 16058
refl 16054
law 16060
subst 16057 16053 317 16059 16061
addS 317 0
law 16063
subst 16042 16054 16051 16062 16064
refl 16040
law 16066
subst 16052 16040 16051 16065 16067
= 9109 208
refl 16038
law 16070
subst 16069 208 317 14608 16071
subst 16039 16051 16040 16068 16072
subst 16039 16040 15803 16050 16073
* 16038 15967
refl 16075
law 16076
subst 16037 16038 15803 16074 16077
subst 15338 15968 15805 16035 16078
subst 15338 15805 15346 15965 16079
subst 15338 15346 15349 15802 16080
subst 15334 208 5 7594 16081
mp 15327 15328 16082
intro 16083
mp 15324 1631 16084
intro 16085
gen 16086
mp 211 7587 16087
intro 16088
dne 16089
intro 16090
gen 16091
mp 433 15318 16092
intro 16093
spec 213 1 1631
mp 207 16095 5727
intro 16096
gen 16097
mp 424 16094 16098
intro 16099
imp 411 89
all 16101
= 10785 17
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 702 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
* 208 5
spec 401 16113 1631
spec 16112 17 16114
imp 710 89
all 16116
imp 16117 89
spec 16116 1 1631
imp 10792 710
* 467 1
+ 16121 5
= 16122 598
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 8581 16127
imp 16128 89
imp 16129 8590
all 16130
= 404 605
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 272 16136
imp 16137 89
= 605 274
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 272 16143
imp 16144 89
imp 16138 16145
all 16146
all 16147
spec 415 127 1631
spec 16148 17 16149
spec 16131 5 16150
spec 16120 1 16151
mp 411 16152 1631
mp 281 16119 16153
intro 16154
mp 16118 1631 16155
intro 16156
gen 16157
mp 16102 16115 16158
intro 16159
dne 16160
gen 16161
gen 16162
gen 16163
mp 422 16100 16164
intro 16165
mp 410 1631 10931
intro 16167
dne 16168
mp 272 1631 16169
mp 408 1631 1631
intro 16171
intro 16172
mp 410 1631 16173
intro 16174
dne 16175
spec 550 1 1631
= 1 10944
subst 16178 404 142 1631 10952
subst 5435 404 274 10953 16179
mp 275 16177 16180
intro 16181
mp 552 1631 16182
intro 16183
gen 16184
mp 407 16176 16185
intro 16186
dne 16187
mp 278 16170 16188
intro 16189
intro 16190
gen 16191
gen 16192
gen 16193
gen 16194
mp 416 16166 16195
intro 16196
= 390 183
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 388 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 400 16207
all 16208
= 7599 0
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 7598 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
ind 400
+ 58 0
= 16221 0
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 321 16226
imp 16227 89
spec 16217 0 1631
mp 321 1631 14554
* 208 0
+ 16231 0
= 16232 0
spec 16223 0 1631
* 6 0
+ 16235 0
= 16236 1
mul0 208
law 16238
add0 16231
law 16240
subst 16237 16231 0 16239 16241
mp 16233 16234 16242
intro 16243
mp 16225 16230 16244
intro 16245
mp 16228 16229 16246
intro 16247
mp 16219 16220 16248
+ 657 5
= 16250 384
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 4490 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
mp 394 1631 1631
intro 16261
intro 16262
mp 396 1631 16263
intro 16264
dne 16265
+ 3124 5
= 16267 647
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 7625 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
= 6 384
imp 16278 89
= 8805 647
imp 16280 89
all 16281
imp 16282 89
+ 657 183
= 16284 384
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16283 16289
imp 16290 89
spec 16275 6 1631
imp 2624 89
= 8810 5
imp 16294 89
all 16295
imp 16296 89
imp 16293 16297
imp 4506 16298
spec 225 6 1631
spec 16299 384 16300
mp 10135 16301 1631
mp 16279 16302 1631
mp 16283 1631 16303
+ 389 6
= 16305 183
spec 16286 1 1631
+ 654 183
= 16308 1
s 390
s 10974
= 16311 208
refl 16310
law 16313
subst 16312 390 17 1631 16314
addS 389 5
law 16316
subst 16309 16310 183 16315 16317
mp 16306 16307 16318
intro 16319
mp 16288 16304 16320
intro 16321
mp 16291 16292 16322
intro 16323
mp 16277 1631 16324
intro 16325
+ 657 0
= 16327 384
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
imp 5382 16332
imp 16333 89
spec 16275 0 1631
spec 321 127 1631
mp 5382 1631 16336
* 384 208
+ 16338 0
= 16339 183
spec 16329 208 1631
+ 11393 0
= 16342 1
+ 389 384
= 11238 1
+ 64 1
+ 64 183
= 16346 16347
= 1 647
= 1 183
refl 6
law 16351
subst 16350 6 384 1631 16352
refl 384
law 16354
subst 16349 384 6 16353 16355
+ 58 6
refl 16357
law 16358
subst 16348 6 384 16356 16359
subst 16345 16305 183 16318 16360
mulS 384 1
law 16362
add0 16338
law 16364
subst 16343 16338 16344 16363 16365
subst 16343 16344 183 16361 16366
mp 16340 16341 16367
intro 16368
mp 16331 16337 16369
intro 16370
mp 16334 16335 16371
intro 16372
mp 16277 1631 16373
intro 16374
mp 16279 16326 16375
intro 16376
dne 16377
mp 16277 1631 16378
intro 16379
gen 16380
mp 393 16266 16381
intro 16382
dne 16383
intro 16384
mp 396 1631 11129
intro 16386
dne 16387
mp 388 16385 16388
mp 16260 1631 16389
intro 16390
gen 16391
mp 399 1631 16392
intro 16393
dne 16394
intro 16395
gen 16396
mp 16209 16249 16397
gen 16398
mp 402 16197 16399
intro 16400
= 8 384
imp 16402 89
all 16403
imp 16404 89
imp 16405 369
imp 330 16406
all 16407
imp 16408 373
imp 16409 89
imp 16410 89
imp 330 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 381 16416
all 16417
imp 1042 369
imp 330 16419
all 16420
imp 16421 215
imp 16422 89
imp 16423 89
imp 330 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
ind 381
= 59 183
imp 16431 89
all 16432
imp 16433 89
imp 1042 16434
imp 330 16435
all 16436
imp 117 89
imp 16437 16438
imp 16439 89
imp 16440 89
imp 321 16441
imp 16442 89
spec 16427 208 1631
= 317 0
imp 16445 89
all 16446
imp 16447 89
spec 196 0 1631
spec 1717 1 1718
spec 1716 0 16450
mp 330 16451 1631
mp 1042 16452 1631
mp 16448 16449 16453
intro 16454
dne 16455
intro 16456
intro 16457
gen 16458
mp 16437 1631 16459
mp 117 16460 10767
intro 16461
mp 16440 16230 16462
intro 16463
mp 16443 16444 16464
intro 16465
mp 16429 16430 16466
= 8 647
imp 16468 89
all 16469
imp 16470 89
imp 16471 369
imp 330 16472
all 16473
imp 721 89
imp 16474 16475
imp 16476 89
imp 16477 89
imp 330 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
* 5 183
= 317 16484
imp 16485 89
all 16486
imp 16487 89
* 17 384
= 59 16489
imp 16490 89
all 16491
imp 16492 89
imp 16405 16493
imp 330 16494
all 16495
= 128 16484
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16496 16501
imp 16502 89
imp 16503 89
imp 16488 16504
imp 16505 89
spec 16481 15780 1631
spec 337 1 1631
spec 336 6 16508
mp 330 16509 1631
spec 321 5 1631
mp 5747 16510 16511
mp 16488 1631 16512
imp 16350 89
spec 3635 183 3637
imp 449 502
imp 330 16516
spec 16517 1 1631
mp 330 16518 1631
spec 352 17 4491
spec 224 183 11490
mp 16405 16521 1631
mp 16514 16522 1631
mp 388 16520 16523
mp 365 16519 16524
mp 369 16515 16525
mp 16493 1631 16526
intro 16527
= 64 16484
spec 16491 5 1631
= 2661 16489
subst 935 1 183 1631 2997
* 1 384
= 389 16533
spec 66 183 1631
spec 16534 5 16535
subst 16531 183 1 16532 16536
mp 16529 16530 16537
intro 16538
mp 16493 1631 16539
intro 16540
mp 16514 16528 16541
intro 16542
dne 16543
intro 16544
intro 16545
gen 16546
mp 16496 1631 16547
= 8 16484
imp 16549 89
all 16550
imp 16551 89
spec 8425 1 8426
spec 11634 15780 16553
mp 136 16554 1631
spec 360 1 1631
spec 359 6 16556
mp 5747 16557 16511
mp 16552 16555 16558
mp 16500 16548 16559
intro 16560
mp 16503 16513 16561
intro 16562
mp 16506 16507 16563
intro 16564
intro 16565
mp 136 1631 1631
intro 16567
intro 16568
mp 374 1631 16569
intro 16570
dne 16571
mp 136 16566 16572
intro 16573
mp 372 1631 1631
intro 16575
intro 16576
mp 374 1631 16577
intro 16578
dne 16579
mp 372 16574 16580
intro 16581
mp 375 1631 1631
intro 16583
intro 16584
mp 377 1631 16585
intro 16586
dne 16587
mp 375 16582 16588
intro 16589
mp 377 1631 10101
intro 16591
dne 16592
mp 330 16590 16593
intro 16594
mp 378 16595 1631
mp 16483 1631 16596
intro 16597
gen 16598
mp 380 1631 16599
intro 16600
dne 16601
intro 16602
gen 16603
mp 16418 16467 16604
gen 16605
mp 383 16401 16606
intro 16607
+ 3650 1
= 16609 69
imp 16610 89
all 16611
imp 16612 89
= 25 3650
imp 16614 89
all 16615
imp 16616 89
= 128 12917
imp 16618 89
all 16619
imp 16620 89
+ 12917 1
= 16622 5
imp 16623 89
all 16624
imp 16625 89
imp 16626 136
imp 16621 16627
spec 11635 2811 11636
spec 16628 59 16629
= 5 2811
spec 11493 2811 11494
= 1 3650
refl 2811
law 16634
subst 16633 2811 5 12166 16635
mp 16631 16632 16636
mp 16617 16630 16637
= 16622 163
imp 16639 89
all 16640
imp 16641 89
imp 330 16642
imp 4379 16643
= 162 1194
imp 16645 89
all 16646
imp 16647 89
imp 123 16648
imp 11675 16649
all 16650
= 4969 163
imp 16652 89
all 16653
imp 16654 89
imp 123 16655
imp 5430 16656
all 16657
all 16658
spec 172 5 1631
spec 16659 5 16660
spec 16651 51 16661
spec 16644 1 16662
mp 4375 16663 4401
mp 330 16664 1631
mp 16613 16638 16665
intro 16666
gen 16667
gen 16668
mp 361 16608 16669
intro 16670
+ 2629 1
= 16672 2625
imp 16673 89
all 16674
imp 16675 89
= 2770 18
imp 16677 89
all 16678
imp 16679 89
imp 16680 1672
all 16681
spec 181 5 1631
spec 16682 1 16683
spec 179 51 16684
= 184 2625
imp 16686 89
all 16687
imp 16688 89
= 16672 183
imp 16690 89
all 16691
imp 16692 89
+ 2553 1
= 16694 384
imp 16695 89
all 16696
imp 16697 89
= 16694 5
imp 16699 89
all 16700
imp 16701 89
imp 4506 16702
imp 16698 16703
+ 2555 1
= 16705 17
imp 16706 89
all 16707
imp 16708 89
= 16705 5
imp 16710 89
all 16711
imp 16712 89
imp 123 16713
imp 16709 16714
all 16715
spec 140 2625 1631
spec 16716 6 16717
spec 16704 14589 16718
= 2625 6
imp 2631 16702
spec 125 2625 1631
spec 16721 6 16722
subst 16350 6 2601 2647 16352
subst 2631 2601 6 16724 2628
mp 16720 16723 16725
mp 16693 16719 16726
= 7 2625
imp 16728 89
all 16729
imp 16730 89
imp 201 4506
imp 5443 16732
spec 7916 208 7917
spec 16733 14589 16734
mp 188 16735 1631
= 208 14589
imp 14588 201
spec 125 208 1631
spec 16738 14589 16739
subst 14592 14589 317 14591 14606
subst 14588 317 14589 16741 14608
mp 16737 16740 16742
mp 16731 16736 16743
mp 16689 16727 16744
mp 16676 16685 16745
intro 16746
gen 16747
gen 16748
mp 354 16671 16749
intro 16750
= 1196 434
imp 16752 89
all 16753
imp 16754 89
* 127 64
= 16756 69
spec 16753 64 1631
* 142 3617
= 16759 1
* 339 5
* 1194 17
= 16762 2661
refl 16761
law 16764
subst 16763 339 17 1631 16765
= 1 16762
spec 4258 5 4259
subst 16767 16761 16756 16768 16765
subst 16760 16761 69 16766 16769
mp 16757 16758 16770
intro 16771
mp 16755 1631 16772
intro 16773
gen 16774
mp 342 1631 16775
intro 16776
dne 16777
intro 16778
gen 16779
gen 16780
gen 16781
mp 351 16751 16782
intro 16783
+ 14154 1
= 16785 69
imp 16786 89
all 16787
imp 16788 89
= 317 14154
imp 16790 89
all 16791
imp 16792 89
= 16785 5
imp 16794 89
all 16795
imp 16796 89
imp 16797 330
imp 16793 16798
spec 1717 14154 1718
spec 16799 59 16800
= 51 14154
imp 8305 330
spec 125 51 1631
spec 16803 14154 16804
= 1 14154
refl 14154
law 16807
subst 16806 14154 51 14169 16808
mp 16802 16805 16809
mp 16793 16801 16810
= 16785 163
imp 16812 89
all 16813
imp 16814 89
imp 330 16815
imp 579 16816
= 11686 1194
imp 16818 89
all 16819
imp 16820 89
imp 123 16821
imp 445 16822
all 16823
spec 11701 5 11702
spec 16824 51 16825
spec 16817 1 16826
mp 326 16827 1631
mp 330 16828 1631
mp 16789 16811 16829
intro 16830
intro 16831
gen 16832
gen 16833
mp 338 16784 16834
intro 16835
gen 5753
mp 322 16836 16837
intro 16838
= 51 255
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 253 16844
imp 16845 89
= 51 274
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 272 16851
imp 16852 89
= 51 293
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 291 16858
imp 16859 89
imp 16853 16860
imp 266 16861
all 16862
all 16863
imp 16846 89
imp 16864 16865
imp 16866 89
imp 16867 89
imp 16846 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
spec 314 51 1631
s 14154
= 247 16875
imp 16876 89
all 16877
imp 16878 89
* 1 16875
+ 16880 51
= 51 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 16879 16886
imp 16887 89
* 183 51
s 16889
= 7 16890
imp 16891 89
all 16892
imp 16893 89
* 1 16890
+ 16895 5
= 51 16896
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 16894 16901
imp 16902 89
* 285 51
s 16904
= 284 16905
imp 16906 89
all 16907
imp 16908 89
* 1 16905
+ 16910 282
= 51 16911
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 16909 16916
imp 16917 89
imp 16903 16918
imp 266 16919
all 16920
all 16921
imp 16888 89
imp 16922 16923
imp 16924 89
imp 16925 89
imp 16888 16926
imp 16927 89
spec 16871 51 1631
+ 246 0
= 16930 16875
spec 16877 0 1631
= 16930 1
+ 51 51
= 1 16875
= 16875 1
= 1 16934
= 16934 1
+ 51 0
s 16939
= 16940 208
add0 51
law 16942
refl 16940
law 16944
subst 16941 16939 51 16943 16945
addS 51 0
law 16947
subst 16938 16940 246 16946 16948
refl 16934
law 16950
subst 16937 16934 246 16949 16951
= 16875 208
refl 16875
law 16954
subst 16953 14154 51 14169 16955
subst 16936 246 16934 16952 16956
subst 16935 16875 16934 16957 16955
+ 16934 0
add0 16934
law 16960
= 16930 14594
refl 16930
law 16963
subst 16962 246 16934 16952 16964
subst 16933 16959 16934 16961 16965
subst 16933 16934 16875 16958 16966
mp 16931 16932 16967
intro 16968
mp 16879 1631 16969
* 0 16875
+ 16971 51
= 51 16972
spec 16883 0 1631
= 1 16972
= 16972 1
+ 0 51
spec 3 51 1631
= 16972 14589
= 16971 1
* 0 16934
spec 49 16934 1631
= 16971 48
refl 16971
law 16984
subst 16983 16875 16934 16957 16985
subst 16980 16981 0 16982 16986
refl 16972
law 16988
subst 16979 16971 0 16987 16989
subst 16976 16977 51 16978 16990
subst 16975 16972 51 16991 16989
mp 16973 16974 16992
intro 16993
mp 16885 16970 16994
intro 16995
mp 16888 1631 16996
mp 16922 1631 10191
mp 16888 16998 16996
intro 16999
mp 16925 16997 17000
intro 17001
mp 16928 16929 17002
intro 17003
mp 16873 16874 17004
intro 17005
mp 316 16839 17006
intro 17007
imp 132 89
= 236 235
= 235 4106
imp 17011 4562
imp 1662 17012
= 4106 236
imp 17014 1305
imp 1672 17015
all 17016
spec 241 5 1631
spec 17017 17 17018
spec 17013 1 17019
imp 16475 449
spec 221 17 1631
spec 17021 5 17022
mp 17009 17023 1631
mp 461 17020 17024
* 127 6
= 1 17026
refl 235
law 17028
subst 17027 235 236 1631 17029
mp 17010 17025 17030
subst 1090 5 17 17031 2656
mp 37 1631 17032
intro 17033
= 4106 235
imp 17035 3136
imp 147 17036
* 142 208
= 17038 236
imp 17039 5188
imp 7130 17040
all 17041
spec 241 17 1631
spec 17042 5 17043
spec 17037 1 17044
mp 132 17045 1631
mp 237 17046 1631
mp 37 1631 17047
intro 17048
mp 17009 17034 17049
intro 17050
dne 17051
intro 17052
gen 17053
gen 17054
gen 17055
mp 245 17008 17056
intro 17057
= 15780 0
= 142 143
= 1 12304
refl 4912
law 17062
subst 17061 4912 127 4914 17063
subst 17060 0 1 5725 17064
subst 3137 128 17 1631 17065
intro 17066
= 16346 0
= 12754 0
imp 17069 206
spec 233 64 1631
spec 17070 1 17071
+ 3617 5
= 17073 1
= 1 16484
mulS 1 5
law 17076
refl 15780
law 17078
subst 17075 15780 16346 17077 17079
subst 17074 15780 0 1631 17080
mp 17068 17072 17081
mp 206 17067 17082
intro 17083
+ 17026 15780
+ 17026 0
= 17085 17086
+ 1 16484
= 17088 14594
= 16484 0
imp 17089 17090
+ 1 16489
= 17092 13
= 16489 5
imp 17093 17094
all 17095
spec 46 15780 1631
spec 17096 0 17097
spec 17091 17026 17098
* 142 183
+ 17100 16484
= 17101 1
* 128 6
* 2711 183
= 17104 1
* 17 6
* 127 183
= 17107 1
+ 17100 0
= 1 17109
add0 17026
law 17111
refl 17086
law 17113
subst 17110 17086 17026 17112 17114
= 1 17100
refl 17026
law 17117
subst 17116 17026 17106 1631 17118
subst 17108 17026 17086 17115 17119
* 1 183
= 17104 17121
refl 17103
law 17123
subst 17122 128 17 1631 17124
subst 17105 17106 17086 17120 17125
+ 2687 127
+ 64 17127
+ 1 17128
= 1 17104
* 6643 2601
+ 5 142
* 17132 2603
= 17133 1
+ 1 64
+ 17135 17127
+ 14827 1
+ 5 12754
= 17137 17138
spec 22 64 12092
spec 17139 17127 17140
* 1 2601
* 127 2601
+ 17142 17143
* 5 2603
* 142 2603
+ 17145 17146
= 17147 1
+ 17135 17143
+ 14827 17146
= 17150 17137
= 17146 1
+ 127 2687
spec 2559 2687 2560
+ 12917 163
+ 3682 161
= 17156 1
+ 127 163
+ 142 161
= 17159 143
refl 17158
law 17161
subst 17160 163 2687 4152 17162
= 17156 15127
spec 53 127 1631
refl 17155
law 17166
subst 17164 12917 127 17165 17167
subst 17157 17158 17153 17163 17168
* 142 317
+ 3682 1196
= 17170 17171
spec 14897 51 14898
spec 17172 5 17173
subst 17152 17155 17153 17169 17174
subst 17152 17153 17127 17154 17175
refl 17149
law 17177
subst 17151 17143 17127 17176 17178
+ 1 17146
= 17147 17180
= 17145 1
+ 52 64
+ 2811 3617
+ 1 3617
= 17184 17185
refl 17183
law 17187
subst 17186 52 1 2829 17188
spec 2836 5 2837
subst 17182 17183 17135 17189 17190
refl 17144
law 17192
subst 17181 17142 17135 17191 17193
subst 17148 17149 17136 17179 17194
* 17132 1
+ 59 1196
= 17196 17197
spec 79 127 12214
spec 17198 2601 17199
subst 17134 17144 17136 17195 17200
subst 17134 17136 17129 17141 17201
* 6643 6
* 17132 183
= 17204 17196
refl 17203
law 17206
subst 17205 6 2601 2647 17207
spec 2559 1 2560
subst 17122 128 6643 17209 17124
subst 17105 17203 17131 17208 17210
subst 17105 17131 17129 17202 17211
subst 17130 17103 17129 17212 17124
+ 17127 17135
+ 1431 142
+ 17215 14827
= 17216 1
+ 64 127
+ 1 17218
+ 2687 17219
+ 3617 142
+ 5 17221
+ 1431 17222
= 17223 1
+ 2687 17218
+ 1 17225
+ 1431 17221
+ 5 17227
= 17228 8
+ 1431 12754
+ 3617 14031
= 17230 17231
spec 15019 64 15020
spec 17232 127 17233
refl 17226
law 17235
subst 17229 17225 17128 17234 17236
spec 15019 1 15020
spec 14033 17218 17238
subst 17224 17226 17129 17237 17239
+ 127 17135
+ 2687 17241
+ 142 14827
+ 1431 17243
= 17244 14031
= 17243 1
+ 127 64
+ 1 17247
+ 142 3617
+ 5 17249
= 17250 8
spec 2559 64 2560
refl 17248
law 17253
subst 17251 17247 17218 17252 17254
spec 2752 64 12528
subst 17246 17248 17219 17255 17256
refl 17242
law 17258
subst 17245 17241 17219 17257 17259
+ 17215 1
+ 1431 143
= 17261 17262
+ 3804 5
+ 17264 1
= 17265 15015
all 17266
spec 23 2687 1631
spec 17267 127 17268
spec 17263 17135 17269
subst 17217 17242 17220 17260 17270
subst 17217 17220 17129 17240 17271
+ 17127 15780
+ 17215 16484
= 17274 17261
= 16484 1
= 16484 59
subst 17277 6 2601 2647 17079
subst 17276 17142 17135 17191 17278
refl 17273
law 17280
subst 17275 15780 17135 17279 17281
= 17101 17088
= 17100 1
= 17100 1196
subst 17285 6 2601 2647 17118
subst 17284 17143 17127 17176 17286
refl 17085
law 17288
subst 17283 17026 17127 17287 17289
subst 17102 17273 17214 17282 17290
subst 17102 17214 17129 17272 17291
subst 17102 17129 17103 17213 17292
subst 17102 17103 17086 17126 17293
mp 17087 17099 17294
mp 17059 17084 17295
mp 3136 1631 17296
intro 17297
gen 17298
mp 131 1631 17299
intro 17300
dne 17301
intro 17302
intro 17303
gen 17304
gen 17305
gen 17306
mp 242 17058 17307
intro 17308
+ 5 208
= 17310 0
= 208 0
imp 17311 17312
imp 232 17313
all 17314
= 14594 0
imp 17316 5703
ind 232
mp 17317 17318 5719
= 9 0
nz 8
law 17321
s 18
= 17323 1
+ 17 6
= 1 17325
addS 5 1
law 17327
refl 17310
law 17329
subst 17326 17310 9 17328 17330
subst 17324 17310 0 1631 17331
mp 17320 17322 17332
intro 17333
dne 17334
intro 17335
intro 17336
gen 17337
mp 17315 17319 17338
gen 17339
mp 234 17309 17340
intro 17341
spec 7916 1 7917
spec 4508 5 17343
spec 9090 1 9091
mp 123 17345 1631
mp 202 17346 1631
mp 201 17344 17347
mp 219 17348 1631
mp 10172 10173 17349
intro 17350
dne 17351
intro 17352
intro 17353
gen 17354
gen 17355
mp 230 17342 17356
intro 17357
mp 207 16095 1631
= 648 127
imp 17360 89
all 17361
imp 17362 89
spec 17361 1 1631
+ 647 5
= 17365 1
= 1 148
refl 150
law 17368
subst 17367 150 17 1631 17369
subst 1070 17 150 17370 3147
= 17365 143
+ 51 6643
+ 127 208
+ 142 6
= 1 17375
= 17375 1
+ 142 2601
= 17378 1
+ 51 2711
= 17380 317
refl 2748
law 17382
subst 17381 128 6643 17209 17383
spec 2614 1 2620
subst 17379 2748 17373 17384 17385
= 17375 143
refl 17374
law 17388
subst 17387 208 317 14608 17389
subst 17377 2747 17373 17386 17390
subst 17376 17374 17373 17391 17389
+ 2541 1
+ 2745 5
= 17394 1
+ 2745 1
= 17396 2613
spec 14046 127 14047
spec 17397 1 17398
subst 17395 2748 17373 17384 17399
= 17365 13
refl 751
law 17402
subst 17401 384 2541 13081 17403
subst 17366 17393 17373 17400 17404
subst 17366 17373 17374 17392 17405
subst 17372 208 5 7594 17406
subst 17366 150 17 17371 17407
mp 4499 17364 17408
intro 17409
mp 17363 1631 17410
intro 17411
gen 17412
mp 211 17359 17413
intro 17414
dne 17415
mp 4502 1631 17416
intro 17417
= 127 128
= 1 4912
refl 2355
law 17421
subst 17420 2355 17 2357 17422
subst 17419 0 1 5725 17423
subst 5166 25 5 1631 17424
mp 37 1631 17425
intro 17426
dne 17427
mp 4502 1631 17428
intro 17429
mp 207 17418 17430
intro 17431
dne 17432
mp 4502 1631 17433
intro 17434
gen 17435
mp 122 1631 17436
intro 17437
dne 17438
intro 17439
intro 17440
gen 17441
gen 17442
mp 226 17358 17443
intro 17444
imp 201 89
= 8 183
imp 17447 89
all 17448
imp 17449 89
imp 17446 17450
all 17451
imp 221 17452
all 17453
imp 112 89
imp 17455 1042
all 17456
ind 221
mp 112 1631 5656
intro 17459
dne 17460
intro 17461
gen 17462
mp 17457 17458 17463
spec 190 1 1631
spec 189 17 17465
spec 17021 1 1631
imp 721 5410
spec 190 17 1631
spec 17468 1 17469
mp 136 17470 1631
subst 5386 208 5 7594 17471
mp 4502 1631 17472
intro 17473
mp 373 17467 17474
mp 365 17466 17475
subst 16471 208 5 7594 17476
mp 4410 1631 17477
intro 17478
gen 17479
mp 211 17359 17480
intro 17481
dne 17482
mp 17450 1631 17483
intro 17484
spec 112 6 1631
subst 16405 0 1 5725 17486
mp 17450 1631 17487
intro 17488
mp 207 17485 17489
intro 17490
dne 17491
intro 17492
gen 17493
intro 17494
gen 17495
mp 17454 17464 17496
mp 222 17445 17497
intro 17498
imp 17312 89
= 6 208
imp 17501 89
all 17502
imp 17503 89
imp 17500 17504
imp 213 17505
all 17506
imp 5703 89
= 0 208
imp 17509 89
all 17510
imp 17511 89
imp 17508 17512
ind 213
mp 5703 1631 4534
intro 17515
dne 17516
intro 17517
mp 17513 17514 17518
= 208 208
spec 17502 1 1631
refl 208
law 17522
mp 17520 17521 17523
intro 17524
intro 17525
intro 17526
gen 17527
mp 17507 17519 17528
mp 214 17499 17529
intro 17530
mp 201 17344 1631
spec 125 1 1631
spec 124 5 17533
subst 1090 5 1 1631 2656
mp 935 17534 17535
mp 219 17532 17536
mp 10172 10173 17537
intro 17538
intro 17539
gen 17540
gen 17541
mp 205 17531 17542
intro 17543
nz 1
law 17545
= 17310 2632
+ 1 6
= 17548 14594
= 6 0
imp 17549 17550
+ 1 183
= 17552 13
= 183 5
imp 17553 17554
all 17555
spec 46 208 1631
spec 17556 0 17557
spec 17551 5 17558
= 17325 1
= 1 2355
refl 2632
law 17562
subst 17561 2632 5 2637 17563
subst 14565 5 2632 17564 1631
+ 17 2601
= 17566 1
spec 2545 1 2551
subst 17567 13533 14562 14572 17568
= 17325 25
subst 17570 208 317 14608 17330
subst 17560 13532 14562 17569 17571
subst 17560 14562 7 14583 17572
subst 17560 7 2632 17565 17573
mp 17547 17559 17574
mp 17312 17546 17575
mp 89 1631 17576
intro 17577
gen 17578
mp 194 1631 17579
intro 17580
dne 17581
intro 17582
gen 17583
mp 197 17544 17584
intro 17585
spec 5441 1 1631
+ 384 5
= 17588 208
= 1 150
refl 25
law 17591
subst 17590 25 5 1631 17592
subst 1090 5 25 17593 2656
= 17588 1
+ 51 42
s 25
= 1 2530
= 2530 1
+ 42 51
= 2537 1
+ 1 2603
spec 13534 17 13536
+ 1 2629
= 2554 8
refl 17604
law 17606
subst 17605 2629 2603 14962 17607
+ 2533 1
= 17609 2547
spec 22 17 12092
spec 17610 51 17611
subst 17601 17604 17602 17608 17612
subst 17601 17602 17596 17603 17613
s 42
= 1 2537
+ 42 0
s 17617
= 2578 208
add0 42
law 17620
refl 17618
law 17622
subst 17619 17617 42 17621 17623
addS 42 0
law 17625
subst 17601 17618 17615 17624 17626
refl 17600
law 17628
subst 17616 17600 17615 17627 17629
= 2530 208
refl 17597
law 17632
subst 17631 25 42 6646 17633
subst 17599 17615 17600 17630 17634
subst 17599 17600 17596 17614 17635
subst 17598 17597 17596 17636 17633
+ 2541 5
= 17638 1
= 2606 317
refl 2544
law 17641
subst 17640 25 42 6646 17642
= 17393 2748
spec 14046 17 14047
spec 17644 1 17645
subst 17639 2544 17596 17643 17646
= 17588 13
refl 184
law 17649
subst 17648 183 2603 14975 17650
subst 17595 14573 17596 17647 17651
subst 17595 17596 17597 17637 17652
subst 17589 25 5 17594 17653
mp 185 17587 17654
intro 17655
mp 5443 1631 17656
intro 17657
gen 17658
mp 122 1631 17659
intro 17660
dne 17661
intro 17662
gen 17663
gen 17664
mp 191 17586 17665
intro 17666
spec 145 1 1631
+ 128 5
= 17669 18
= 2770 128
= 2711 127
imp 17671 17672
= 9646 8
= 9645 5
imp 17674 17675
all 17676
spec 40 128 1631
spec 17677 17 17678
spec 17673 5 17679
+ 2711 17
= 17681 1
+ 1 2533
+ 148 5
= 1 17684
= 17684 1
+ 2538 5
= 17687 1
+ 5 6643
spec 32 127 12385
+ 17 2711
= 17691 25
refl 2547
law 17693
subst 17692 128 6643 17209 17694
spec 2567 1 2571
subst 17688 2547 17689 17695 17696
subst 17688 17689 17683 17690 17697
= 17684 13
refl 174
law 17700
subst 17699 150 2533 2594 17701
subst 17686 17609 17683 17698 17702
subst 17685 174 17683 17703 17701
+ 6643 5
+ 17132 17
= 17706 1
+ 1 150
+ 5 148
= 17709 8
refl 17708
law 17711
subst 17710 150 2533 2594 17712
+ 17132 1
= 17714 2751
spec 22 127 12092
spec 17715 5 17716
subst 17707 17708 17683 17713 17717
= 17681 42
refl 17669
law 17720
subst 17719 128 6643 17209 17721
subst 17682 17705 17683 17718 17722
subst 17682 17683 174 17704 17723
subst 17682 174 18 1631 17724
mp 17670 17680 17725
mp 129 17668 17726
intro 17727
mp 147 1631 17728
intro 17729
gen 17730
mp 177 1631 17731
intro 17732
dne 17733
intro 17734
gen 17735
gen 17736
gen 17737
mp 182 17667 17738
intro 17739
+ 4110 1
= 17741 161
imp 17742 89
all 17743
imp 17744 89
* 598 142
+ 17746 1
= 17747 4110
imp 17748 89
all 17749
imp 17750 89
+ 2687 1196
+ 4110 17752
= 17753 161
spec 17749 17752 1631
+ 1431 64
+ 17746 17756
= 17757 2700
= 1 11943
refl 561
law 17760
subst 17759 561 142 1631 17761
subst 3488 142 561 17762 5562
* 11943 5
+ 1431 17764
+ 17746 17765
* 11943 1
= 17766 17767
= 1 2711
refl 128
law 17770
subst 17769 128 17 1631 17771
subst 1070 17 128 17772 3147
= 17766 1
+ 2687 3804
+ 2691 17775
+ 64 17776
* 561 128
* 11943 2711
= 1 17779
= 17779 1
+ 5 450
* 17782 6643
+ 17 598
* 17784 17132
= 17785 1
+ 64 2687
+ 2691 3804
+ 17787 17788
+ 3617 1431
+ 6360 3814
+ 17790 17791
= 17792 1
+ 2687 17788
+ 64 17794
+ 1431 17791
+ 3617 17796
= 17797 12754
+ 1431 12024
+ 6360 14031
= 17799 17800
spec 15019 2691 15020
spec 17801 3804 17802
refl 17795
law 17804
subst 17798 17794 17776 17803 17805
+ 17790 1
= 17807 17231
spec 12864 2687 12865
spec 17808 17788 17809
subst 17793 17795 17777 17806 17810
* 5 6643
* 450 6643
+ 17812 17813
* 17 17132
* 598 17132
+ 17815 17816
= 17817 1
+ 17787 17813
+ 17790 17816
= 17820 17807
= 17816 1
+ 1163 4110
+ 3962 17746
= 17824 1
+ 2691 4110
+ 6360 17746
= 17827 12024
spec 12589 127 12590
refl 17826
law 17830
subst 17828 4110 3804 17829 17831
+ 1 17746
= 17824 17833
refl 17823
law 17835
subst 17834 1163 2691 12591 17836
subst 17825 17826 17788 17832 17837
* 598 8
+ 3962 1760
= 17839 17840
spec 7401 1 7402
spec 17841 127 17842
subst 17822 17823 17788 17838 17843
refl 17819
law 17845
subst 17821 17813 17788 17844 17846
+ 1 17816
= 17817 17848
= 17815 1
+ 59 2687
+ 69 1431
= 17852 14849
refl 17851
law 17854
subst 17853 59 64 14091 17855
spec 12157 1 12158
spec 72 127 17857
subst 17850 17851 17787 17856 17858
refl 17814
law 17860
subst 17849 17812 17787 17859 17861
subst 17818 17819 17789 17847 17862
* 17784 1
+ 70 1760
= 17864 17865
* 150 1
+ 339 59
= 17867 17868
all 17869
spec 80 5 1631
spec 17870 450 17871
spec 17866 6643 17872
subst 17786 17814 17789 17863 17873
subst 17786 17789 17777 17811 17874
* 17782 128
* 17784 2711
= 17877 17864
refl 17876
law 17879
subst 17878 128 6643 17209 17880
* 1 2711
= 17779 17882
spec 6715 5 6716
refl 17778
law 17885
subst 17883 561 17782 17884 17886
subst 17781 17876 17783 17881 17887
subst 17781 17783 17777 17875 17888
subst 17780 17778 17777 17889 17886
+ 2691 2687
+ 64 17891
+ 3804 17892
+ 6360 1431
+ 3617 17894
+ 3814 17895
= 17896 1
+ 3804 17891
+ 64 17898
+ 3814 17894
+ 3617 17900
= 17901 12754
= 17900 1
+ 3804 2687
+ 2691 17904
+ 3814 1431
+ 6360 17906
= 17907 12024
+ 3814 1
+ 1 3814
= 17909 17910
spec 15 3804 1631
spec 17911 2687 17912
refl 17905
law 17914
subst 17908 17904 17775 17913 17915
+ 3814 12024
+ 6360 17909
= 17917 17918
+ 3911 8
+ 3911 1
+ 5 17921
= 17920 17922
all 17923
spec 34 3804 1631
spec 17924 2691 17925
spec 17919 2687 17926
subst 17903 17905 17776 17916 17927
refl 17899
law 17929
subst 17902 17898 17776 17928 17930
+ 3814 12754
+ 3617 17909
= 17932 17933
spec 17924 64 17925
spec 17934 17891 17935
subst 17897 17899 17777 17931 17936
* 561 1
+ 2687 17938
+ 3804 17939
+ 3814 17765
= 17941 17909
= 17765 1
+ 64 2691
+ 2687 17944
+ 3617 6360
+ 1431 17946
= 17947 1
+ 2687 2691
+ 64 17949
+ 1431 6360
+ 3617 17951
= 17952 12754
spec 14850 2691 14851
refl 17950
law 17955
subst 17953 17949 17891 17954 17956
spec 17232 2691 17233
subst 17948 17950 17892 17957 17958
= 17765 14031
= 17764 1
* 17782 1
* 17784 5
= 17963 1
+ 59 1163
+ 69 3962
= 17966 1
+ 64 1163
+ 3617 3962
= 17969 12754
refl 17968
law 17971
subst 17970 1163 2691 12591 17972
= 17966 7370
refl 17965
law 17975
subst 17974 59 64 14091 17976
subst 17967 17968 17944 17973 17977
spec 17866 1 17872
subst 17964 17965 17944 17978 17979
= 17764 64
refl 17938
law 17982
subst 17981 561 17782 17884 17983
subst 17961 17962 17944 17980 17984
refl 17939
law 17986
subst 17960 17938 17944 17985 17987
subst 17943 17945 17892 17959 17988
refl 17940
law 17990
subst 17942 17939 17892 17989 17991
+ 1 17765
= 17766 17993
+ 4110 17939
refl 17995
law 17996
subst 17994 4110 3804 17829 17997
subst 17774 17940 17893 17992 17998
subst 17774 17893 17777 17937 17999
subst 17774 17777 17778 17890 18000
subst 17768 128 17 17773 18001
subst 17758 561 142 17763 18002
mp 17754 17755 18003
intro 18004
mp 17751 1631 18005
intro 18006
gen 18007
mp 131 1631 18008
intro 18009
dne 18010
mp 17745 1631 18011
intro 18012
gen 18013
mp 146 1631 18014
intro 18015
dne 18016
intro 18017
intro 18018
gen 18019
gen 18020
gen 18021
gen 18022
mp 173 17740 18023
intro 18024
+ 2516 1
= 18026 148
imp 18027 89
all 18028
imp 18029 89
+ 1546 1
= 18031 2516
imp 18032 89
all 18033
imp 18034 89
+ 2516 8
= 18036 148
spec 18033 8 1631
+ 1546 18
= 18039 6643
+ 11943 1
= 18039 18041
= 18039 1
+ 5 2670
+ 1 18044
+ 561 128
+ 11943 2711
= 1 18047
= 18047 1
+ 17782 6643
+ 17784 17132
= 18051 1
+ 1 2670
+ 5 18053
spec 32 2670 12385
+ 450 6643
+ 5 18056
+ 598 17132
+ 17 18058
= 18059 25
= 18058 1
+ 1 2516
+ 5 1546
= 18063 8
spec 6715 127 6716
refl 18062
law 18066
subst 18064 2516 2670 18065 18067
+ 605 8
+ 5 6844
= 18069 18070
all 18071
spec 34 450 1631
spec 18072 1 18073
spec 6600 127 18074
subst 18061 18062 18053 18068 18075
refl 18057
law 18077
subst 18060 18056 18053 18076 18078
+ 17784 1
+ 17 3411
= 18080 18081
spec 2569 450 2570
spec 18082 6643 18083
subst 18052 18057 18054 18079 18084
subst 18052 18054 18045 18055 18085
+ 17782 128
+ 17784 2711
= 18088 18080
refl 18087
law 18090
subst 18089 128 6643 17209 18091
+ 1 2711
= 18047 18093
refl 18046
law 18095
subst 18094 561 17782 17884 18096
subst 18049 18087 18050 18092 18097
subst 18049 18050 18045 18086 18098
subst 18048 18046 18045 18099 18096
+ 2670 13
+ 142 598
+ 18102 7055
= 18103 1
+ 1 17782
+ 127 18105
+ 5 17784
+ 142 18107
= 18108 1
+ 127 17782
+ 1 18110
+ 142 17784
+ 5 18112
= 18113 8
+ 142 25
= 18115 2566
spec 2618 5 2619
spec 18116 450 18117
refl 18111
law 18119
subst 18114 18110 18044 18118 18120
spec 2752 17782 12528
subst 18109 18111 18045 18121 18122
+ 450 13
+ 127 18124
+ 598 7055
+ 142 18126
= 18127 143
= 18126 1
+ 1 561
+ 5 11943
= 18131 8
refl 18130
law 18133
subst 18132 561 17782 17884 18134
spec 6600 5 18074
subst 18129 18130 18105 18135 18136
refl 18125
law 18138
subst 18128 18124 18105 18137 18139
+ 18102 1
+ 142 3411
= 18141 18142
= 7122 2615
all 18144
spec 23 127 1631
spec 18145 450 18146
spec 18143 13 18147
subst 18104 18125 18106 18140 18148
subst 18104 18106 18045 18123 18149
+ 2670 8
+ 18102 18
= 18152 18141
refl 18151
law 18154
subst 18153 8 13 7077 18155
+ 1 18
= 18039 18157
refl 18036
law 18159
subst 18158 2516 2670 18065 18160
subst 18043 18151 18101 18156 18161
subst 18043 18101 18045 18150 18162
subst 18043 18045 18046 18100 18163
subst 18042 128 17 17773 18164
subst 18040 561 142 17763 18165
mp 18037 18038 18166
intro 18167
mp 18035 1631 18168
intro 18169
gen 18170
mp 131 1631 18171
intro 18172
dne 18173
mp 18030 1631 18174
intro 18175
gen 18176
mp 146 1631 18177
intro 18178
dne 18179
intro 18180
intro 18181
gen 18182
gen 18183
gen 18184
gen 18185
mp 160 18025 18186
intro 18187
= 2750 17
spec 5428 8 1631
+ 450 18
= 18191 1
= 18191 13
= 1 9645
subst 18194 2711 127 1631 9775
refl 127
law 18196
subst 4822 127 2711 18195 18197
+ 1 17132
+ 9645 5
= 1 18200
= 18200 1
+ 9937 5
= 18203 1
+ 5 2558
spec 32 142 12385
+ 17 561
= 18207 25
spec 2761 1 2762
refl 2751
law 18210
subst 18208 143 2558 18209 18211
+ 9937 1
+ 17 1886
= 18213 18214
spec 2569 142 2570
spec 18215 1 18216
subst 18204 2751 18205 18212 18217
subst 18204 18205 18199 18206 18218
= 18200 13
spec 2761 5 2762
refl 2770
law 18222
subst 18220 2711 17132 18221 18223
subst 18202 17714 18199 18219 18224
subst 18201 2770 18199 18225 18223
+ 142 13
+ 450 7055
= 18228 1
+ 5 9645
= 18230 8
refl 18093
law 18232
subst 18231 2711 17132 18221 18233
spec 6601 1 6602
spec 2617 5 18235
subst 18229 18093 18199 18234 18236
= 18191 1886
refl 2750
law 18239
subst 18238 8 13 7077 18240
subst 18192 18227 18199 18237 18241
subst 18192 18199 2770 18226 18242
subst 18193 2711 127 18198 18243
subst 18192 128 17 17773 18244
mp 18189 18190 18245
intro 18246
mp 5430 1631 18247
intro 18248
gen 18249
mp 131 1631 18250
intro 18251
dne 18252
mp 1672 1631 18253
intro 18254
gen 18255
mp 131 1631 18256
intro 18257
dne 18258
intro 18259
intro 18260
gen 18261
gen 18262
gen 18263
mp 141 18188 18264
intro 18265
= 2632 1
spec 121 0 1631
= 2355 1
subst 18269 5 1 1631 2637
mp 18267 18268 18270
intro 18271
intro 18272
gen 18273
gen 18274
mp 126 18266 18275
intro 18276
= 14589 208
spec 115 51 1631
= 1 6
subst 18280 208 317 14608 17523
subst 14593 317 208 18281 14591
mp 18278 18279 18282
intro 18283
gen 18284
mp 118 18277 18285
intro 18286
spec 110 1 1631
mp 3 18288 5115
intro 18289
gen 18290
mp 113 18287 18291
intro 18292
= 14594 1
spec 105 0 1631
mp 18294 18295 14598
intro 18296
gen 18297
mp 108 18293 18298
intro 18299
* 1 0
= 18301 0
spec 100 0 1631
mul0 1
law 18304
mp 18302 18303 18305
intro 18306
gen 18307
mp 103 18300 18308
intro 18309
spec 95 1 1631
mp 56 18311 2725
intro 18312
gen 18313
mp 98 18310 18314
intro 18315
spec 90 51 1631
mp 53 18317 2829
intro 18318
gen 18319
mp 93 18316 18320
intro 18321
* 69 208
* 17 236
= 18323 18324
imp 84 18325
all 18326
* 59 0
* 5 18301
= 18328 18329
ind 84
* 69 0
= 18332 1
= 4901 70
= 1 5705
refl 18301
law 18336
subst 18335 18301 0 18305 18337
refl 5705
law 18339
subst 18334 0 18301 18338 18340
= 1 4901
mul0 5
law 18343
subst 18342 5705 0 18344 18340
subst 4525 5705 18329 18341 18345
mul0 59
law 18347
subst 18333 0 18329 18346 18348
mp 18330 18331 18349
* 434 6
= 18351 1
+ 82 69
* 434 5
+ 18354 434
= 18355 1
+ 83 69
+ 15260 434
= 18358 1
+ 59 5
* 17 18360
+ 69 17
* 127 18362
= 18363 339
= 1 17106
mulS 5 1
law 18366
refl 236
law 18368
subst 18365 236 18360 18367 18369
refl 18361
law 18371
subst 18364 18360 236 18370 18372
= 1 18363
* 127 1055
+ 15260 339
= 18375 18376
spec 12929 59 12930
spec 18377 5 18378
subst 18374 18361 18357 18379 18372
subst 18359 18361 18324 18373 18380
= 18355 14378
refl 18353
law 18383
subst 18382 82 83 1631 18384
subst 18356 18357 18324 18381 18385
mulS 69 1
law 18387
subst 18352 18353 18324 18386 18388
intro 18389
gen 18390
mp 18327 18350 18391
gen 18392
gen 18393
mp 87 18322 18394
intro 18395
* 7087 5
= 18397 1
* 1 18
* 5 7087
= 18400 1
+ 2661 64
+ 2687 3617
= 18403 1
+ 70 64
+ 163 3617
= 18406 4861
spec 66 1 1631
spec 65 5 18408
refl 18405
law 18410
subst 18407 64 59 18409 18411
= 18403 17185
spec 65 17 18408
refl 18402
law 18415
subst 18413 2661 70 18414 18416
subst 18404 18405 77 18412 18417
spec 2820 5 2822
subst 18401 18402 77 18418 18419
* 7087 1
* 1 7087
= 18421 18422
spec 66 18 1631
spec 18423 1 18424
subst 18398 18399 77 18420 18425
gen 18426
gen 18427
gen 18428
mp 81 18396 18429
intro 18430
* 17 17310
+ 69 235
= 18432 18433
imp 72 18434
all 18435
* 5 14594
+ 59 5705
= 18437 18438
ind 72
* 17 2632
= 18441 1
= 69 1
+ 59 0
+ 69 0
= 18445 1055
refl 18444
law 18447
subst 18446 0 5705 18345 18448
= 1 18445
add0 59
law 18451
subst 18450 18444 59 18452 18448
subst 18443 18444 18438 18449 18453
= 18441 70
refl 18437
law 18456
subst 18455 14594 1 14598 18457
subst 18442 59 18438 18454 18458
mp 18439 18440 18459
* 127 17325
= 18461 1
* 17 9
* 127 17323
= 18464 1
+ 68 17
* 127 18
+ 18467 127
= 18468 1
+ 71 17
+ 434 163
+ 18471 127
= 18472 1
+ 70 17
+ 69 18474
+ 163 127
+ 434 18476
= 18477 1259
mulS 17 1
law 18479
subst 17027 235 18474 18480 17029
refl 18475
law 18482
subst 18478 18474 235 18481 18483
+ 18471 1
+ 434 4861
= 18485 18486
+ 5169 1
+ 1290 8
= 18488 18489
all 18490
spec 23 69 1631
spec 18491 70 18492
spec 18487 17 18493
subst 18473 18475 18433 18484 18494
= 18468 6643
refl 18466
law 18497
subst 18496 68 71 1631 18498
subst 18469 18470 18433 18495 18499
mulS 17 8
law 18501
subst 18465 18466 18433 18500 18502
= 18461 339
refl 18432
law 18505
subst 18504 17310 9 17328 18506
subst 18462 18463 18433 18503 18507
intro 18508
gen 18509
mp 18436 18460 18510
gen 18511
gen 18512
mp 75 18431 18513
intro 18514
= 236 16113
imp 65 18516
all 18517
= 18301 48
ind 65
= 5705 1
subst 8390 48 0 8389 8392
subst 18521 0 48 18522 18305
mp 18519 18520 18523
= 17106 1
= 18362 1
+ 64 5
= 1 9106
spec 62 1 1631
spec 61 5 18529
refl 16113
law 18531
subst 18528 16113 18527 18530 18532
= 18362 42
refl 18360
law 18535
subst 18534 59 64 1631 18536
subst 18526 18527 16113 18533 18537
subst 18525 18360 16113 18538 18367
intro 18539
gen 18540
mp 18518 18524 18541
gen 18542
mp 67 18515 18543
intro 18544
* 6 208
+ 236 208
= 18546 18547
imp 61 18548
all 18549
+ 18301 0
= 16231 18551
ind 61
= 16235 1
+ 5705 0
= 1 18555
add0 18301
law 18557
refl 18551
law 18559
subst 18556 18551 18301 18558 18560
subst 4525 18301 18551 18561 18338
subst 18554 0 18551 18562 16239
mp 18552 18553 18563
* 183 6
= 18565 1
+ 282 183
= 18567 1
+ 60 6
+ 69 5
+ 18570 183
= 18571 1
+ 60 5
s 18573
+ 18570 17
s 18575
= 18576 1
+ 18360 1
s 18578
+ 18362 5
s 18580
= 18581 1
+ 18360 208
+ 18362 6
= 18584 17548
refl 18583
law 18586
subst 18585 18360 236 18370 18587
= 1 18584
addS 18360 1
law 18590
subst 18589 18583 18579 18591 18587
subst 18582 18583 18547 18588 18592
= 18576 208
+ 18570 1
+ 1055 5
= 18595 18596
+ 531 1
+ 1259 5
= 18598 18599
all 18600
spec 29 59 1631
spec 18601 1 18602
spec 18597 5 18603
refl 18574
law 18605
subst 18594 18573 18578 18604 18606
subst 18577 18579 18547 18593 18607
addS 60 5
law 18609
subst 18572 18574 18547 18608 18610
= 18567 17552
subst 18612 58 60 1631 16359
subst 18568 18569 18547 18611 18613
mulS 6 1
law 18615
subst 18566 16357 18547 18614 18616
intro 18617
gen 18618
mp 18550 18564 18619
gen 18620
mp 63 18545 18621
intro 18622
* 51 208
= 18624 208
imp 56 18625
all 18626
* 51 0
= 18628 0
ind 56
mul0 51
law 18631
mp 18629 18630 18632
* 51 6
= 18634 1
+ 55 51
+ 248 51
= 18637 1
+ 55 0
s 18639
+ 248 0
s 18641
= 18642 1
s 55
= 249 208
refl 18644
law 18646
subst 18645 55 1 1631 18647
= 18642 208
add0 55
law 18650
refl 18640
law 18652
subst 18649 18639 55 18651 18653
subst 18643 18644 208 18648 18654
addS 55 0
law 18656
subst 18638 18640 208 18655 18657
mulS 51 1
law 18659
subst 18635 18636 208 18658 18660
intro 18661
gen 18662
mp 18627 18633 18663
mp 57 18623 18664
intro 18665
= 2811 1
+ 18301 1
+ 5705 5
= 18669 1
= 18669 13
refl 18668
law 18672
subst 18671 18301 0 18305 18673
subst 18670 2 1 5115 18674
mulS 1 0
law 18676
subst 18667 18668 1 18675 18677
gen 18678
mp 54 18666 18679
intro 18680
* 0 208
= 18682 0
imp 49 18683
all 18684
* 0 0
= 18686 0
ind 49
mul0 0
law 18689
mp 18687 18688 18690
* 0 6
= 18692 1
+ 48 0
+ 5118 0
= 18695 1
add0 48
law 18697
subst 18696 48 0 1631 18698
mulS 0 1
law 18700
subst 18693 18694 0 18699 18701
intro 18702
gen 18703
mp 18685 18691 18704
mp 50 18681 18705
intro 18706
= 128 25
imp 18708 3136
= 143 8
imp 18710 5188
all 18711
spec 40 17 1631
spec 18712 5 18713
spec 18709 1 18714
= 150 1
= 2533 1
spec 14 5 14590
subst 18717 13 8 18718 1631
subst 18716 42 8 18719 6646
mp 36 18715 18720
intro 18721
gen 18722
gen 18723
gen 18724
mp 47 18707 18725
intro 18726
+ 17 208
= 18728 17310
imp 18729 37
imp 38 18730
all 18731
= 2632 14594
imp 18733 119
ind 38
subst 18269 14594 1 14598 1631
subst 1306 2632 1 18736 17564
intro 18737
mp 18734 18735 18738
= 17597 9
inj 25 8
law 18741
= 2529 1
subst 18743 17310 9 17328 1631
= 1 2529
addS 17 1
law 18746
refl 18728
law 18748
subst 18745 18728 17597 18747 18749
subst 17599 18728 9 18744 18750
mp 18740 18742 18751
mp 36 1631 18752
intro 18753
intro 18754
gen 18755
mp 18732 18739 18756
gen 18757
gen 18758
mp 41 18727 18759
intro 18760
+ 127 18
= 18762 1
+ 7087 5
= 18764 1
+ 7055 1
+ 7176 1
= 18767 12781
spec 2569 17 2570
spec 18768 1 18769
= 18764 13
spec 6644 5 6645
refl 19
law 18773
subst 18771 18 7055 18772 18774
subst 18765 18766 31 18770 18775
= 1 18764
+ 7087 1
= 18778 12780
spec 2772 5 2773
spec 18779 1 18780
subst 18777 19 20 18781 18774
subst 18763 19 31 18776 18782
gen 18783
gen 18784
gen 18785
mp 35 18761 18786
intro 18787
+ 17 13
+ 150 17
= 1 18790
spec 2772 1 2773
spec 2568 5 18792
refl 26
law 18794
subst 18791 26 18789 18793 18795
= 18762 128
refl 20
law 18798
subst 18797 8 13 7077 18799
subst 18763 18789 26 18796 18800
subst 18765 20 26 18801 18781
gen 18802
gen 18803
gen 18804
mp 30 18788 18805
intro 18806
+ 18 208
+ 17 17310
= 18808 18809
imp 21 18810
all 18811
+ 8 0
+ 5 14594
= 18813 18814
ind 21
+ 18 0
= 18817 1
= 18 25
= 1 2632
refl 14594
law 18821
subst 18820 14594 1 14598 18822
refl 8
law 18824
subst 18819 1 14594 18823 18825
add0 8
law 18827
subst 18818 8 18814 18826 18828
mp 18815 18816 18829
+ 7087 6
= 18831 1
s 19
s 18764
= 18834 1
s 20
s 18762
= 18837 1
+ 17 9
+ 127 17323
= 18840 128
refl 18839
law 18842
subst 18841 9 17310 17331 18843
= 1 18840
addS 17 8
law 18846
subst 18845 18839 18836 18847 18843
subst 18838 18839 18809 18844 18848
= 18834 208
refl 18833
law 18851
subst 18850 19 20 1631 18852
subst 18835 18836 18809 18849 18853
addS 18 1
law 18855
subst 18832 18833 18809 18854 18856
intro 18857
gen 18858
mp 18812 18830 18859
gen 18860
gen 18861
mp 24 18807 18862
intro 18863
= 17310 14557
imp 14 18865
all 18866
= 14594 2
ind 14
= 1 7112
refl 2
law 18871
subst 18870 2 1 5115 18872
subst 18267 1 2 18873 14598
mp 18868 18869 18874
s 13
= 1 14560
spec 11 1 1631
spec 10 5 18878
subst 18877 14557 18876 18879 14610
= 17323 208
refl 9
law 18882
subst 18881 8 13 1631 18883
subst 17324 18876 14557 18880 18884
subst 17560 9 14557 18885 17328
intro 18886
gen 18887
mp 18867 18875 18888
gen 18889
mp 16 18864 18890
intro 18891
+ 6 208
s 17310
= 18893 18894
imp 10 18895
all 18896
+ 208 0
= 18898 14595
ind 10
+ 6 0
= 18901 1
subst 17501 1 14594 18823 17523
add0 208
law 18904
subst 18902 208 14595 18903 18905
mp 18899 18900 18906
+ 183 6
= 18908 1
s 7
s 14563
= 18911 1
s 9
s 17323
= 18914 208
refl 18913
law 18916
subst 18915 9 17310 17331 18917
= 18911 208
refl 18910
law 18920
subst 18919 7 9 1631 18921
subst 18912 18913 18894 18918 18922
addS 6 1
law 18924
subst 18909 18910 18894 18923 18925
intro 18926
gen 18927
mp 18897 18907 18928
gen 18929
mp 12 18892 18930
intro 18931
+ 0 208
= 18933 208
imp 3 18934
all 18935
+ 0 0
= 18937 0
ind 3
add0 0
law 18940
mp 18938 18939 18941
+ 0 6
= 18943 1
s 2
s 7112
= 18946 208
refl 18945
law 18948
subst 18947 2 1 1631 18949
addS 0 1
law 18951
subst 18944 18945 208 18950 18952
intro 18953
gen 18954
mp 18936 18942 18955
mp 4 18932 18956"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 9 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False))) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 * n3) = n2)))) → (∃ n2 : Nat, ((n1 + n2) = n0))) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))))) :=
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
