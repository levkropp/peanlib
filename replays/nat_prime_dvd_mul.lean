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
* 5 3
v n2
* 28 11
= 27 29
imp 30 7
all 31
imp 32 7
= 27 28
imp 34 7
all 35
imp 36 7
imp 37 7
= 27 11
imp 39 7
all 40
imp 41 7
imp 38 42
imp 33 43
imp 43 33
imp 45 7
imp 44 46
imp 47 7
imp 26 48
all 49
all 50
all 51"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 398 89
imp 825 406
imp 826 792
imp 792 826
hyp
imp 792 406
imp 406 792
imp 831 89
imp 830 832
imp 372 797
all 834
imp 507 765
imp 249 836
all 837
= 59 156
imp 839 89
all 840
imp 841 89
imp 842 249
imp 249 842
imp 844 89
imp 843 845
imp 846 89
imp 838 847
all 848
spec 823 5 829
spec 849 1 850
spec 821 17 851
imp 765 89
= 1 137
imp 853 854
imp 507 855
s 51
+ 857 1
= 858 137
imp 859 89
all 860
imp 861 89
all 856
imp 863 89
imp 862 864
mp 863 829 829
intro 866
intro 867
mp 865 829 868
intro 869
dne 870
spec 856 1 871
mp 372 872 829
mp 853 873 829
subst 372 1 122 874 829
mp 494 829 875
intro 876
dne 877
intro 878
intro 879
gen 880
mp 835 852 881
mp 830 829 829
intro 883
intro 884
mp 833 882 885
intro 886
dne 887
mp 792 888 829
intro 889
intro 890
mp 828 829 891
= 469 5
imp 893 89
all 894
imp 895 89
= 1 69
* 1 17
= 70 898
spec 66 5 829
spec 899 1 900
refl 59
law 902
subst 897 59 64 901 903
= 469 17
imp 905 89
all 906
imp 907 89
= 469 69
imp 909 89
all 910
imp 911 89
imp 908 912
= 436 17
imp 914 89
all 915
imp 916 89
= 436 69
imp 918 89
all 919
imp 920 89
imp 917 921
all 922
spec 795 17 829
spec 923 1 924
spec 913 5 925
mp 825 829 829
mp 406 926 927
subst 896 64 59 904 928
mp 792 829 929
intro 930
= 469 158
imp 932 89
all 933
imp 934 89
imp 494 935
spec 923 5 924
spec 936 1 937
mp 398 938 829
mp 792 829 939
intro 940
mp 825 931 941
intro 942
dne 943
intro 944
mp 827 892 945
intro 946
intro 947
gen 948
gen 949
gen 950
intro 951
imp 753 249
imp 249 753
imp 954 89
imp 953 955
* 122 137
= 59 957
imp 958 89
all 959
imp 960 89
imp 961 368
imp 368 961
imp 963 89
imp 962 964
imp 965 89
imp 838 966
imp 842 372
imp 372 842
imp 969 89
imp 968 970
imp 971 89
imp 799 972
all 973
spec 811 5 829
spec 974 17 975
spec 967 1 976
mp 815 977 829
mp 953 829 829
intro 979
intro 980
mp 956 978 981
intro 982
dne 983
* 5 17
* 1 122
= 316 986
spec 66 17 829
spec 987 5 988
subst 429 69 985 989 829
mp 753 984 990
intro 991
mp 816 829 992
= 1 536
refl 69
law 995
subst 994 69 985 989 996
= 70 122
imp 998 89
all 999
imp 1000 89
= 70 158
imp 1002 89
all 1003
imp 1004 89
imp 1001 1005
spec 795 1 829
spec 794 5 1007
spec 1006 17 1008
mp 249 1009 829
subst 429 985 69 997 1010
intro 1011
mp 817 993 1012
intro 1013
intro 1014
gen 1015
gen 1016
gen 1017
mp 824 952 1018
intro 1019
* 17 51
spec 53 17 829
= 59 158
imp 1023 89
all 1024
imp 1025 89
imp 368 776
imp 249 1027
all 1028
imp 1029 89
imp 772 1030
imp 1031 89
imp 1032 89
imp 97 1033
imp 1034 89
= 55 122
imp 1036 89
all 1037
imp 1038 89
imp 372 776
imp 368 1040
all 1041
imp 1042 89
imp 1039 1043
imp 1044 89
imp 1045 89
imp 772 1046
imp 1047 89
= 59 594
imp 1049 89
all 1050
imp 1051 89
* 137 51
= 59 1053
imp 1054 89
all 1055
imp 1056 89
imp 1052 1057
imp 842 1058
imp 1048 1059
= 55 137
imp 1061 89
all 1062
imp 1063 89
imp 507 776
imp 372 1065
all 1066
imp 1067 89
imp 1064 1068
imp 1069 89
imp 1070 89
imp 1039 1071
imp 1072 89
= 59 1021
imp 1074 89
all 1075
imp 1076 89
imp 748 1077
imp 753 1078
imp 1073 1079
all 1080
imp 729 372
imp 507 1082
all 1083
imp 1084 89
imp 720 1085
imp 1086 89
imp 1087 89
imp 724 1088
imp 1089 89
imp 743 753
imp 748 1091
imp 1090 1092
all 1093
all 1094
spec 760 1 829
spec 759 5 1096
spec 1095 51 1097
spec 1081 17 1098
spec 1060 1 1099
spec 787 1 829
spec 786 5 1101
mp 799 1102 829
mp 1035 1100 1103
= 898 70
spec 1024 17 829
= 1 158
spec 987 1 988
refl 70
law 1109
subst 1107 70 898 1108 1110
mp 1105 1106 1111
intro 1112
mp 1026 1104 1113
mp 803 1114 829
subst 429 1021 17 1022 1115
intro 1116
mp 804 829 1117
= 70 137
imp 1119 89
all 1120
imp 1121 89
= 70 467
imp 1123 89
all 1124
imp 1125 89
imp 1122 1126
spec 794 17 1007
spec 1127 5 1128
mp 368 1129 829
intro 1130
mp 805 1118 1131
intro 1132
intro 1133
gen 1134
gen 1135
gen 1136
mp 812 1020 1137
intro 1138
= 469 536
imp 1140 89
all 1141
imp 1142 89
* 122 64
= 1144 69
spec 1141 64 829
* 137 985
= 1147 1
* 316 5
* 467 17
= 1150 898
refl 1149
law 1152
subst 1151 316 17 829 1153
= 1 1150
* 467 1
* 137 59
= 1156 1157
* 434 1
* 433 59
= 1159 1160
all 1161
spec 86 122 829
spec 1162 1 1163
spec 1158 5 1164
subst 1155 1149 1144 1165 1153
subst 1148 1149 69 1154 1166
mp 1145 1146 1167
intro 1168
mp 1143 829 1169
intro 1170
gen 1171
mp 397 829 1172
intro 1173
dne 1174
intro 1175
gen 1176
gen 1177
gen 1178
mp 796 1139 1179
intro 1180
spec 97 5 829
mp 772 829 1182
spec 97 1 829
mp 97 829 1184
spec 763 1 829
spec 762 51 1186
spec 834 1 829
mp 368 1188 829
mp 249 1189 829
mp 765 1187 1190
intro 1191
intro 1192
gen 1193
mp 779 1185 1194
intro 1195
mp 782 1183 1196
intro 1197
intro 1198
gen 1199
gen 1200
mp 788 1181 1201
intro 1202
spec 92 5 829
subst 406 5 1 829 1204
intro 1205
gen 1206
gen 1207
mp 764 1203 1208
intro 1209
imp 334 89
* 122 725
= 59 1212
imp 1213 89
all 1214
imp 1215 89
* 122 433
= 59 1217
imp 1218 89
all 1219
imp 1220 89
v n7
* 137 1222
= 59 1223
imp 1224 89
all 1225
imp 1226 89
* 137 725
= 59 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 249
imp 1227 1233
all 1234
imp 1235 89
imp 1221 1236
imp 1237 89
imp 1238 89
imp 1216 1239
imp 1240 89
imp 1241 89
all 1242
v n8
* 433 1244
= 59 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 373
all 1250
imp 1251 89
imp 249 1252
imp 1253 89
imp 1254 89
imp 1227 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
* 5 122
* 5 137
spec 695 1262 829
spec 1260 1261 1263
= 70 957
imp 1265 89
all 1266
imp 1267 89
= 316 1217
imp 1269 89
all 1270
imp 1271 89
= 316 1212
imp 1273 89
all 1274
imp 1275 89
mp 1238 829 829
intro 1277
intro 1278
mp 1240 829 1279
intro 1280
dne 1281
mp 1235 829 829
intro 1283
intro 1284
mp 1237 1282 1285
intro 1286
dne 1287
spec 1234 17 1288
= 739 739
spec 1274 433 829
refl 739
law 1292
mp 1290 1291 1293
intro 1294
mp 1276 1289 1295
= 744 744
spec 1270 137 829
refl 744
law 1299
mp 1297 1298 1300
intro 1301
mp 1272 1296 1302
* 137 433
= 316 1304
imp 1305 89
all 1306
imp 1307 89
= 70 1304
imp 1309 89
all 1310
imp 1311 89
imp 406 896
imp 494 1313
= 436 5
imp 1315 89
all 1316
imp 1317 89
imp 429 1318
imp 917 1319
all 1320
spec 700 17 829
spec 1321 5 1322
spec 1314 957 1323
= 316 1228
imp 1325 89
all 1326
imp 1327 89
= 316 1223
imp 1329 89
all 1330
imp 1331 89
* 433 1222
= 59 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 368
imp 1249 1338
= 70 1228
imp 1340 89
all 1341
imp 1342 89
all 1339
imp 1344 89
imp 1343 1345
= 70 1223
imp 1347 89
all 1348
imp 1349 89
imp 1346 89
imp 1351 89
imp 1350 1352
mp 1351 829 829
intro 1354
intro 1355
mp 1353 829 1356
intro 1357
dne 1358
mp 1344 829 829
intro 1360
intro 1361
mp 1346 1359 1362
intro 1363
dne 1364
spec 1339 17 1365
mp 1332 1366 829
mp 1328 1367 829
mp 398 1324 1368
* 433 725
= 59 1370
imp 1371 89
all 1372
imp 1373 89
* 433 17
* 1375 1
= 1376 434
imp 1377 89
all 1378
imp 1379 89
imp 429 1380
* 725 17
* 1382 1
* 725 5
= 1383 1384
imp 1385 89
all 1386
imp 1387 89
imp 429 1388
all 1389
spec 709 122 829
spec 1390 1 1391
spec 1381 137 1392
= 59 1222
imp 1394 89
all 1395
imp 1396 89
= 59 1244
imp 1398 89
all 1399
imp 1400 89
imp 1397 729
imp 1401 1402
= 436 725
imp 1404 89
all 1405
imp 1406 89
all 1403
imp 1408 89
imp 1407 1409
= 436 1222
imp 1411 89
all 1412
imp 1413 89
imp 1410 89
imp 1415 89
imp 1414 1416
mp 1415 829 829
intro 1418
intro 1419
mp 1417 829 1420
intro 1421
dne 1422
mp 1408 829 829
intro 1424
intro 1425
mp 1410 1423 1426
intro 1427
dne 1428
spec 1403 1 1429
= 1156 1223
imp 1431 89
all 1432
imp 1433 89
imp 647 89
= 137 0
imp 1436 89
imp 1380 429
imp 1437 1438
= 433 0
imp 1440 89
imp 1388 429
imp 1441 1442
all 1443
spec 715 122 829
spec 1444 1 1445
spec 1439 725 1446
mp 1435 1447 829
= 1 467
refl 316
law 1450
subst 1449 316 5 829 1451
mp 1350 829 829
intro 1453
intro 1454
mp 1353 829 1455
intro 1456
dne 1457
subst 1249 5 316 1452 1458
mp 1434 1448 1459
mp 1397 1430 1460
= 1156 1228
imp 1462 89
all 1463
imp 1464 89
spec 1439 433 1446
mp 1435 1466 829
mp 1343 829 829
intro 1468
intro 1469
mp 1346 1359 1470
intro 1471
dne 1472
subst 1337 5 316 1452 1473
mp 1465 1467 1474
mp 729 1461 1475
mp 507 1393 1476
subst 1374 316 5 829 1477
mp 1312 1369 1478
mp 1308 829 1479
intro 1480
gen 1481
mp 405 1303 1482
intro 1483
dne 1484
mp 1268 829 1485
intro 1486
gen 1487
mp 1243 1264 1488
intro 1489
dne 1490
mp 753 829 1491
intro 1492
= 1 749
= 986 0
refl 5
law 1496
subst 335 5 0 829 1497
spec 49 17 829
subst 1495 0 5 1498 1499
refl 985
law 1501
subst 1494 985 0 1500 1502
spec 102 1 829
subst 429 0 985 1503 1504
mp 753 829 1505
intro 1506
mp 1211 1493 1507
intro 1508
dne 1509
intro 1510
intro 1511
intro 1512
gen 1513
gen 1514
gen 1515
gen 1516
gen 1517
mp 761 1210 1518
intro 1519
spec 396 1 829
= 137 203
imp 1522 89
all 1523
spec 208 122 829
mp 1435 1525 829
= 158 17
* 158 203
= 1528 230
* 156 203
* 122 203
= 1530 1531
= 156 122
imp 1532 1533
* 433 122
* 1535 203
= 1536 231
= 1535 5
imp 1537 1538
all 1539
spec 239 158 829
spec 1540 17 1541
spec 1534 1 1542
* 156 1
= 1544 316
* 156 433
= 1546 1
* 594 5
* 433 137
* 1549 17
= 1550 1
* 1 433
= 436 1552
spec 66 137 829
spec 1553 17 1554
subst 1551 156 744 1555 829
* 5 957
= 1 1550
* 957 5
* 1304 17
= 1560 1
* 122 1262
* 137 739
= 1563 1
* 1261 137
* 744 1
* 17 469
= 1566 1567
* 158 1
* 122 59
= 1569 1570
all 1571
spec 86 5 829
spec 1572 122 1573
spec 1568 137 1574
* 158 137
= 1546 1552
* 1 137
= 469 1578
spec 66 122 829
spec 1579 5 1580
refl 1576
law 1582
subst 1577 158 1261 1581 1583
= 1 1546
* 137 70
= 1544 1586
spec 1162 5 1163
spec 1587 137 1588
subst 1585 1576 1562 1589 1583
subst 1564 1576 1565 1584 1590
subst 1564 1565 1557 1575 1591
* 122 467
* 137 1375
= 1594 469
spec 1553 5 1554
refl 1593
law 1597
subst 1595 467 1262 1596 1598
* 1304 1
* 137 436
= 1600 1601
spec 1162 137 1163
spec 1602 5 1603
subst 1561 1593 1562 1599 1604
subst 1561 1562 1557 1592 1605
= 1550 898
spec 1553 122 1554
refl 1548
law 1609
subst 1607 594 957 1608 1610
subst 1551 1559 1557 1606 1611
subst 1558 1548 1557 1612 1610
subst 1547 1565 1557 1575 1584
subst 1547 1557 1548 1613 1614
subst 1547 1548 744 1556 1615
subst 1545 137 203 829 1616
mp 1529 1543 1617
mp 1527 829 1618
intro 1619
gen 1620
mp 1524 1526 1621
intro 1622
dne 1623
mp 426 1521 1624
intro 1625
mp 398 829 1626
intro 1627
gen 1628
mp 705 829 1629
intro 1630
dne 1631
intro 1632
intro 1633
gen 1634
gen 1635
gen 1636
mp 716 1520 1637
intro 1638
* 594 1
= 1640 156
imp 1641 89
all 1642
imp 1643 89
spec 1642 1 829
= 1548 1
* 122 70
* 137 158
= 1648 469
refl 1647
law 1650
subst 1649 70 5 829 1651
* 1 749
= 1 1648
= 1648 1
* 122 898
* 137 1261
= 1657 1
* 1 536
* 5 594
= 1660 59
spec 1579 17 1580
refl 1659
law 1663
subst 1661 536 749 1662 1664
* 986 17
* 1262 1
* 5 469
= 1667 1668
spec 86 1 829
spec 85 122 1670
spec 1669 17 1671
* 316 17
* 467 122
= 1674 986
spec 1579 1 1580
refl 1673
law 1677
subst 1675 316 986 1676 1678
= 1 1674
spec 1158 17 1164
subst 1680 1673 1656 1681 1678
subst 1658 1673 1666 1679 1682
subst 1658 1666 1659 1672 1683
subst 1658 1659 1653 1665 1684
subst 1649 70 898 1108 1651
subst 1655 1656 1653 1685 1686
subst 1654 1647 1653 1687 1651
* 749 1
= 1559 1
* 17 986
= 1562 1
* 898 122
* 1261 1
* 5 316
= 1694 1695
spec 85 17 1670
spec 1696 122 1697
* 70 122
= 1576 1578
refl 1699
law 1701
subst 1700 70 898 1108 1702
= 1 1576
all 1158
spec 86 17 829
spec 1705 1 1706
spec 1571 122 1707
subst 1704 1699 1691 1708 1702
subst 1692 1699 1693 1703 1709
subst 1692 1693 1653 1698 1710
* 17 316
= 1593 316
refl 1712
law 1714
subst 1713 316 986 1676 1715
* 957 1
* 122 469
= 1717 1718
spec 1705 122 1706
spec 1719 1 1720
subst 1690 1712 1691 1716 1721
subst 1690 1691 1653 1711 1722
= 1548 64
refl 702
law 1725
subst 1724 536 749 1662 1726
subst 1646 1689 1653 1723 1727
subst 1646 1653 1647 1688 1728
subst 1646 1647 158 1652 1729
mp 703 1645 1730
intro 1731
mp 1644 829 1732
intro 1733
gen 1734
mp 428 829 1735
intro 1736
dne 1737
intro 1738
gen 1739
gen 1740
gen 1741
mp 710 1639 1742
intro 1743
= 436 122
imp 1745 89
all 1746
imp 1747 89
= 1157 17
spec 1746 59 829
* 433 69
= 1751 1
* 1375 5
= 1753 1
= 1753 64
refl 1156
law 1756
subst 1755 467 122 829 1757
subst 1754 316 17 829 1758
= 1 1753
* 433 70
= 1376 1761
* 1384 1
* 725 59
= 1763 1764
all 1765
spec 86 137 829
spec 1766 5 1767
spec 1762 1 1768
subst 1760 1156 1157 1769 1757
subst 1752 1156 17 1759 1770
mp 1749 1750 1771
intro 1772
mp 1748 829 1773
intro 1774
gen 1775
mp 397 829 1776
intro 1777
dne 1778
mp 908 829 1779
intro 1780
gen 1781
mp 397 829 1782
intro 1783
dne 1784
intro 1785
intro 1786
gen 1787
gen 1788
gen 1789
mp 701 1744 1790
intro 1791
= 25 17
imp 1793 89
all 1794
imp 1795 89
= 123 122
imp 1797 89
all 1798
imp 1799 89
imp 507 373
all 1801
imp 1802 89
imp 249 1803
imp 1804 89
imp 1805 89
imp 372 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1800 1811
= 25 137
imp 1813 89
all 1814
imp 1815 89
imp 1816 690
all 1817
spec 693 5 829
spec 1818 5 1819
spec 1812 1 1820
spec 107 5 829
mp 1796 1821 1822
gen 1823
gen 1824
mp 696 1792 1825
intro 1826
= 25 272
imp 1828 89
all 1829
imp 1830 89
imp 1831 690
all 1832
all 1833
imp 693 1834
all 1835
= 25 0
imp 1837 89
all 1838
imp 1839 89
imp 1840 690
all 1841
all 1842
ind 693
imp 368 250
all 1845
imp 1846 89
imp 92 1847
imp 1848 89
imp 1849 89
imp 249 1850
imp 1851 89
spec 688 1 829
= 70 17
imp 1854 89
all 1855
imp 1856 89
imp 368 368
imp 249 1858
all 1859
imp 1860 89
imp 1857 1861
imp 1862 89
imp 1863 89
imp 429 1864
imp 1865 89
spec 244 5 829
mp 1840 1867 829
subst 335 5 0 1868 1497
spec 258 1 829
subst 1866 0 5 1869 1870
mp 1852 1853 1871
intro 1872
intro 1873
gen 1874
gen 1875
mp 1843 1844 1876
= 1 5
imp 309 1878
= 317 17
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 294 1884
imp 1885 89
imp 315 1886
imp 1887 89
imp 1879 1888
imp 1889 89
imp 1890 89
all 1891
spec 360 1 829
spec 359 5 1893
imp 677 89
all 1895
imp 1896 89
imp 524 89
all 1898
= 8 137
imp 1900 89
all 1901
imp 1902 89
= 25 433
imp 1904 89
all 1905
imp 1906 89
imp 1907 690
= 25 725
imp 1909 89
all 1910
imp 1911 89
imp 1912 690
all 1913
spec 1914 1 829
spec 1908 17 1915
= 7 567
imp 1917 89
all 1918
imp 1919 89
spec 363 1 829
spec 362 122 1921
= 123 567
imp 1923 89
all 1924
imp 1925 89
= 138 5
imp 1927 89
all 1928
imp 1929 89
imp 1930 196
imp 657 1931
= 589 17
imp 1933 89
all 1934
imp 1935 89
= 589 5
imp 1937 89
all 1938
imp 1939 89
imp 118 1940
imp 1936 1941
all 1942
spec 135 203 829
spec 1943 17 1944
spec 1932 272 1945
mp 1887 829 829
intro 1947
intro 1948
mp 1889 829 1949
intro 1950
dne 1951
= 0 17
imp 1953 89
= 2 122
imp 1955 89
all 1956
imp 1957 89
= 0 1
imp 1959 89
imp 1960 264
imp 112 1961
spec 220 0 829
spec 1962 17 1963
spec 112 17 829
mp 1958 1964 1965
refl 0
law 1967
subst 201 0 17 829 1968
mp 309 829 1969
intro 1970
mp 1954 1966 1971
mp 315 1952 1972
mp 294 829 829
intro 1974
intro 1975
mp 1885 1973 1976
intro 1977
dne 1978
mp 294 1946 1979
mp 1926 1980 829
mp 1920 1922 1981
mp 1903 1916 1982
imp 729 508
all 1984
imp 1985 89
imp 372 1986
imp 1987 89
imp 1988 89
imp 507 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 1992 1 829
= 17 122
imp 1436 1996
= 260 433
imp 1998 89
all 1999
imp 2000 89
+ 436 122
= 2002 137
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 593 2007
imp 2008 89
imp 2001 2009
imp 2010 89
imp 1997 2011
imp 2012 89
imp 729 249
imp 372 2014
all 2015
imp 2016 89
imp 507 2017
imp 2018 89
imp 2019 89
imp 368 2020
imp 2021 89
imp 2022 1991
imp 2013 2023
= 5 137
imp 1440 2025
= 260 725
imp 2027 89
all 2028
imp 2029 89
= 179 725
imp 2031 89
all 2032
imp 2033 89
* 725 1
+ 2035 17
= 2036 433
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2030 2043
imp 2044 89
imp 2026 2045
imp 2046 89
imp 1397 249
imp 368 2048
all 2049
imp 2050 89
imp 729 2051
imp 2052 89
imp 2053 89
imp 249 2054
imp 2055 89
imp 1397 2014
all 2057
imp 2058 89
imp 507 2059
imp 2060 89
imp 2061 89
imp 729 2062
imp 2063 89
imp 2056 2064
imp 2047 2065
all 2066
= 725 0
imp 2068 648
= 260 1222
imp 2070 89
all 2071
imp 2072 89
= 179 1222
imp 2074 89
all 2075
imp 2076 89
* 1222 1
+ 2078 17
= 2079 122
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2073 2086
imp 2087 89
imp 2069 2088
imp 2089 89
imp 1401 249
imp 368 2091
all 2092
imp 2093 89
imp 1397 2094
imp 2095 89
imp 2096 89
imp 249 2097
imp 2098 89
imp 1401 382
all 2100
imp 2101 89
imp 368 2102
imp 2103 89
imp 2104 89
imp 1397 2105
imp 2106 89
imp 2099 2107
imp 2090 2108
all 2109
all 2110
spec 682 122 829
spec 2111 17 2112
spec 2067 5 2113
spec 2024 1 2114
mp 669 2115 829
mp 524 2116 829
mp 677 1995 2117
intro 2118
mp 1994 829 2119
intro 2120
gen 2121
mp 1899 1983 2122
intro 2123
dne 2124
mp 1897 829 2125
intro 2126
gen 2127
mp 1892 1894 2128
intro 2129
dne 2130
mp 690 829 2131
intro 2132
subst 1866 0 5 1498 1870
mp 1852 1853 2134
intro 2135
mp 690 829 2136
intro 2137
mp 1211 2133 2138
intro 2139
dne 2140
intro 2141
gen 2142
gen 2143
intro 2144
gen 2145
mp 1836 1877 2146
mp 694 1827 2147
intro 2148
imp 507 2014
all 2150
imp 2151 89
imp 507 2152
imp 2153 89
imp 2154 89
imp 372 2155
imp 2156 89
imp 2157 1991
imp 729 373
all 2159
imp 2160 89
imp 249 2161
imp 2162 89
imp 2163 89
imp 507 2164
imp 2165 89
imp 368 2014
all 2167
imp 2168 89
imp 507 2169
imp 2170 89
imp 2171 89
imp 249 2172
imp 2173 89
imp 2166 2174
all 2175
spec 393 17 829
spec 2176 122 2177
spec 2158 1 2178
+ 137 436
= 445 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
+ 137 1384
+ 433 2035
= 2188 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2022 2157
imp 2196 2197
* 1222 5
+ 433 2199
+ 122 2078
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 507 2048
all 2209
imp 2210 89
imp 729 2211
imp 2212 89
imp 2213 89
imp 372 2214
imp 2215 89
imp 2216 2056
imp 2208 2217
all 2218
* 1244 5
+ 137 2220
* 1244 1
+ 122 2222
= 2221 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 372 2091
all 2231
imp 2232 89
imp 1397 2233
imp 2234 89
imp 2235 89
imp 368 2236
imp 2237 89
imp 2238 2099
imp 2230 2239
all 2240
all 2241
spec 529 122 829
spec 2242 5 2243
spec 2219 17 2244
spec 2198 1 2245
imp 1436 310
+ 436 5
= 2248 137
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 603 2253
imp 2254 89
imp 2001 2255
imp 2256 89
imp 2247 2257
imp 2258 89
+ 17 1384
= 2260 2189
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2259 2267
imp 334 854
= 345 433
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 344 2274
imp 2275 89
imp 340 2276
imp 2277 89
imp 2269 2278
imp 2279 89
+ 725 316
= 417 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2280 2288
all 2289
spec 645 17 829
spec 2290 122 2291
spec 2268 5 2292
mp 669 2293 829
mp 2187 2246 2294
mp 524 2295 829
mp 516 2179 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
gen 2302
mp 683 2149 2303
intro 2304
imp 309 201
+ 158 1
= 2307 137
imp 2308 89
imp 535 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 315 2314
imp 2315 89
imp 2306 2316
imp 2317 89
imp 2318 89
all 2319
= 295 433
imp 2321 89
imp 294 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 340 2327
imp 2328 89
imp 554 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
spec 562 17 829
spec 2334 5 2335
+ 433 469
= 468 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
spec 2342 1 829
+ 5 70
* 17 0
+ 122 2347
= 2346 2348
spec 637 0 829
= 417 1
+ 158 17
= 2352 1
* 122 0
+ 137 2354
= 1 2355
= 2355 1
+ 122 0
add0 122
law 2359
= 2355 138
mul0 17
law 2362
refl 2348
law 2364
subst 2361 2347 0 2363 2365
subst 2357 2358 122 2360 2366
subst 2356 2348 122 2367 2365
= 5 122
imp 309 2369
= 179 122
imp 2371 89
all 2372
imp 2373 89
+ 316 17
= 2375 137
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 315 2382
imp 2383 89
imp 2370 2384
imp 2385 89
imp 647 334
= 157 433
imp 2388 89
imp 603 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 653 2394
imp 2395 89
imp 2387 2396
imp 2397 89
imp 647 854
+ 469 5
= 2400 433
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 535 2405
imp 2406 89
imp 653 2407
imp 2408 89
imp 2399 2409
imp 2410 89
imp 2411 2308
imp 2398 2412
imp 1436 334
= 7 725
imp 2415 89
all 2416
imp 2417 89
+ 1375 1
= 2419 725
imp 2420 89
imp 2418 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2001 2426
imp 2427 89
imp 2414 2428
imp 2429 89
= 1 433
imp 1436 2431
= 2248 725
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 603 2437
imp 2438 89
imp 2001 2439
imp 2440 89
imp 2432 2441
imp 2442 89
imp 2443 605
imp 2430 2444
all 2445
= 537 1222
imp 2447 89
imp 535 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 315 2453
imp 2454 89
imp 531 2455
imp 2456 89
= 1 725
imp 309 2458
= 317 1222
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 294 2464
imp 2465 89
imp 315 2466
imp 2467 89
imp 2459 2468
imp 2469 89
= 295 725
imp 2470 2471
imp 2457 2472
all 2473
all 2474
spec 633 122 829
spec 2475 17 2476
spec 2446 1 2477
spec 2413 5 2478
mp 2318 2479 829
mp 2386 2480 829
subst 2353 122 2348 2368 2481
+ 898 5
= 1 2352
= 2352 42
refl 345
law 2486
subst 2485 70 898 1108 2487
subst 2484 345 2483 2488 2487
+ 5 898
= 25 42
spec 15 5 829
spec 2491 898 2492
= 417 25
refl 2346
law 2495
subst 2494 70 898 1108 2496
subst 2351 2490 2483 2493 2497
subst 2351 2483 345 2489 2498
subst 2351 345 2348 2482 2499
mp 2349 2350 2500
intro 2501
mp 639 2345 2502
intro 2503
mp 2344 829 2504
intro 2505
gen 2506
mp 2320 2336 2507
intro 2508
dne 2509
intro 2510
gen 2511
gen 2512
gen 2513
mp 646 2305 2514
intro 2515
imp 647 309
+ 594 1
= 2518 433
imp 2519 89
imp 603 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 653 2525
imp 2526 89
imp 2517 2527
imp 2528 89
imp 2411 541
imp 2529 2530
imp 653 2531
imp 2443 608
imp 2430 2533
imp 2001 2534
all 2535
imp 2471 89
imp 294 2537
imp 2538 89
imp 2470 2539
imp 2457 2540
imp 315 2541
all 2542
all 2543
spec 627 122 829
spec 2544 17 2545
spec 2536 5 2546
spec 2532 1 2547
mp 315 2548 1972
mp 548 2549 829
mp 328 2550 829
mp 296 829 829
intro 2552
intro 2553
mp 298 2551 2554
intro 2555
dne 2556
mp 296 829 2557
intro 2558
+ 536 5
= 2560 1
mp 311 829 829
intro 2562
intro 2563
mp 327 829 2564
intro 2565
dne 2566
mp 309 2567 829
spec 3 1 829
= 2560 13
= 536 1
* 0 5
spec 49 5 829
= 536 898
subst 2574 17 0 829 996
subst 2571 2572 0 2573 2575
refl 295
law 2577
subst 2570 69 0 2576 2578
subst 2561 2 1 2569 2579
subst 2561 1 122 2568 2580
mp 296 829 2581
intro 2582
mp 711 2559 2583
intro 2584
dne 2585
intro 2586
intro 2587
gen 2588
gen 2589
gen 2590
gen 2591
mp 634 2516 2592
intro 2593
mp 545 829 829
intro 2595
intro 2596
mp 547 829 2597
intro 2598
dne 2599
mp 315 2600 829
= 2560 137
imp 2602 89
imp 657 2603
imp 2604 89
= 658 433
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 657 2610
imp 2611 89
imp 593 2607
imp 2613 89
+ 1549 1
= 2615 725
imp 2616 89
imp 2418 2617
imp 2618 89
= 122 1
imp 648 89
imp 2620 2621
= 179 433
imp 2623 89
all 2624
imp 2625 89
+ 594 5
= 2627 433
imp 2628 89
imp 2626 2629
imp 2630 89
= 589 725
imp 2632 89
all 2633
imp 2634 89
+ 1549 17
= 2636 725
imp 2637 89
imp 2635 2638
imp 2639 89
+ 434 1
= 2641 725
imp 2642 89
imp 2418 2643
imp 2644 89
= 137 5
imp 2646 611
imp 2647 89
imp 2645 2648
imp 2640 2649
= 568 1222
imp 2651 89
all 2652
imp 2653 89
* 725 433
+ 2655 122
= 2656 1222
imp 2657 89
imp 2654 2658
imp 2659 89
= 7 1222
imp 2661 89
all 2662
imp 2663 89
+ 1384 1
= 2665 1222
imp 2666 89
imp 2664 2667
imp 2668 89
= 433 5
imp 2620 89
imp 2670 2671
imp 2672 89
imp 2669 2673
imp 2660 2674
all 2675
= 589 1244
imp 2677 89
all 2678
imp 2679 89
* 1222 725
+ 2681 17
= 2682 1244
imp 2683 89
imp 2680 2684
imp 2685 89
= 7 1244
imp 2687 89
all 2688
imp 2689 89
+ 2199 1
= 2691 1244
imp 2692 89
imp 2690 2693
imp 2694 89
= 725 5
imp 2696 611
imp 2697 89
imp 2695 2698
imp 2686 2699
all 2700
all 2701
v n9
= 589 2703
imp 2704 89
all 2705
imp 2706 89
* 1244 122
+ 2708 17
= 2709 2703
imp 2710 89
imp 2707 2711
imp 2712 89
= 7 2703
imp 2714 89
all 2715
imp 2716 89
+ 2220 1
= 2718 2703
imp 2719 89
imp 2717 2720
imp 2721 89
imp 2722 613
imp 2713 2723
all 2724
all 2725
all 2726
v n10
= 595 2728
imp 2729 89
imp 593 2730
imp 2731 89
= 604 2728
imp 2733 89
imp 603 2734
imp 2735 89
imp 2736 613
imp 2732 2737
all 2738
all 2739
all 2740
all 2741
spec 620 433 829
spec 2742 137 2743
spec 2727 122 2744
spec 2702 5 2745
spec 2676 1 2746
spec 2650 17 2747
mp 2631 2748 829
mp 2614 2749 829
mp 648 829 829
intro 2751
intro 2752
mp 2622 2750 2753
intro 2754
dne 2755
subst 2619 5 17 2756 829
intro 2757
mp 593 829 829
mp 2606 2759 829
intro 2760
mp 2614 2758 2761
mp 599 829 2762
intro 2763
gen 2764
mp 2608 829 2765
intro 2766
dne 2767
intro 2768
mp 2609 829 829
intro 2770
intro 2771
mp 2611 829 2772
intro 2773
dne 2774
mp 2609 2769 2775
intro 2776
mp 657 829 829
intro 2778
intro 2779
mp 2611 829 2780
intro 2781
dne 2782
mp 657 2777 2783
intro 2784
imp 647 2025
imp 653 2612
imp 2787 89
imp 2786 2788
mp 2787 829 829
intro 2790
intro 2791
mp 2789 829 2792
intro 2793
dne 2794
mp 653 2795 829
mp 2612 2785 2796
intro 2797
mp 538 829 829
intro 2799
intro 2800
mp 540 829 2801
intro 2802
dne 2803
mp 538 2798 2804
intro 2805
mp 535 829 829
intro 2807
intro 2808
mp 540 829 2809
intro 2810
dne 2811
mp 535 2806 2812
intro 2813
mp 541 2814 829
mp 2605 829 2815
intro 2816
gen 2817
mp 543 2601 2818
intro 2819
dne 2820
intro 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
gen 2827
mp 628 2594 2828
intro 2829
= 433 203
imp 2831 89
all 2832
spec 265 137 829
= 260 272
imp 2835 89
all 2836
imp 2837 89
= 260 567
imp 2839 89
all 2840
imp 2841 89
= 568 5
imp 2843 89
all 2844
imp 2845 89
imp 2846 264
imp 2842 2847
imp 118 264
imp 340 2849
all 2850
spec 135 51 829
spec 2851 178 2852
spec 2848 137 2853
imp 112 270
spec 185 0 829
spec 2855 17 2856
mp 1958 2857 1965
mp 2838 2854 2858
intro 2759
intro 2860
mp 598 829 2861
intro 2862
dne 2863
mp 593 2859 2864
mp 2001 2834 2865
= 137 17
imp 609 89
imp 2867 2868
imp 2869 89
= 568 6
imp 2871 89
all 2872
imp 2873 89
* 203 137
+ 2875 122
= 2876 725
imp 2877 89
imp 2874 2878
imp 2879 89
* 203 17
+ 2881 5
= 2882 725
imp 2883 89
imp 183 2884
imp 2885 89
= 123 433
imp 2887 89
all 2888
imp 2889 89
+ 433 1
= 2891 122
imp 2892 89
all 2893
imp 2894 89
+ 725 1
= 2896 5
imp 2897 89
all 2898
imp 2899 89
= 8 725
imp 2901 89
all 2902
imp 2903 89
= 433 1
imp 2904 2905
imp 2900 2906
spec 224 137 829
spec 2907 17 2908
= 589 178
imp 2910 89
all 2911
imp 2912 89
* 6 122
+ 2914 17
= 2915 1222
+ 58 137
= 2917 1222
imp 2918 1903
imp 2916 2919
imp 2913 2920
= 568 272
imp 2922 89
all 2923
imp 2924 89
* 178 5
+ 2926 122
= 2927 1244
* 178 1
+ 2929 433
= 2930 1244
imp 2931 214
imp 2928 2932
imp 2925 2933
all 2934
+ 569 1
= 2936 567
imp 2937 89
all 2938
imp 2939 89
* 272 5
+ 2941 137
= 2942 2703
+ 277 17
= 2944 2703
imp 2945 214
imp 2943 2946
imp 2940 2947
all 2948
all 2949
= 575 2728
= 578 2728
imp 2952 214
imp 2951 2953
imp 573 2954
all 2955
all 2956
all 2957
v n11
= 575 2959
= 578 2959
imp 2961 214
imp 2960 2962
imp 573 2963
all 2964
all 2965
all 2966
all 2967
spec 587 725 829
spec 2968 1 2969
spec 2958 5 2970
spec 2950 122 2971
spec 2935 17 2972
spec 2921 137 2973
mp 183 2974 829
mp 2883 2975 829
mp 2877 2976 829
mp 2895 2909 2977
= 2936 178
imp 2979 89
all 2980
imp 2981 89
* 6 433
+ 2983 137
= 2984 1222
+ 58 17
= 2986 1222
imp 2987 2904
imp 2985 2988
imp 2982 2989
s 725
+ 2991 1
= 2992 272
imp 2993 89
all 2994
imp 2995 89
+ 2926 433
= 2997 1244
+ 2929 122
= 2999 1244
imp 3000 214
imp 2998 3001
imp 2996 3002
all 3003
s 1222
+ 3005 1
= 3006 567
imp 3007 89
all 3008
imp 3009 89
+ 2941 725
= 3011 2703
imp 3012 2946
imp 3010 3013
all 3014
all 3015
spec 2958 122 2970
spec 3016 5 3017
spec 3004 137 3018
spec 2990 17 3019
mp 2874 3020 829
mp 2877 3021 829
mp 2883 3022 829
mp 2890 2978 3023
mp 2867 829 3024
+ 2875 5
= 2876 3026
+ 1 137
= 3028 42
imp 3029 2867
+ 1 433
= 3031 13
imp 3032 2670
all 3033
spec 46 122 829
spec 3034 5 3035
spec 3030 2875 3036
= 2984 1
= 1222 1
= 2915 2986
refl 137
law 3041
subst 2431 137 17 3024 3042
refl 2882
law 3044
subst 3040 17 137 3043 3045
= 1 2915
subst 3047 2882 725 829 3045
subst 3039 2882 3026 3046 3048
subst 3038 725 3026 3049 829
mp 3027 3037 3050
mp 609 3025 3051
intro 3052
intro 3053
mp 2883 829 829
intro 3055
intro 3056
mp 2885 829 3057
intro 3058
dne 3059
mp 2883 3054 3060
intro 3061
mp 183 829 829
intro 3063
intro 3064
mp 2885 829 3065
intro 3066
dne 3067
mp 183 3062 3068
intro 3069
+ 986 17
= 3071 1222
imp 3072 89
imp 1940 3073
imp 3074 89
subst 3075 433 203 829 829
mp 2886 3070 3076
intro 3077
mp 2877 829 829
intro 3079
intro 3080
mp 2879 829 3081
intro 3082
dne 3083
mp 2877 3078 3084
intro 3085
mp 2874 829 829
intro 3087
intro 3088
mp 2879 829 3089
intro 3090
dne 3091
mp 2874 3086 3092
intro 3093
= 2936 5
imp 3095 89
all 3096
imp 3097 89
+ 1552 137
= 3099 1222
imp 3100 89
imp 3098 3101
imp 3102 89
subst 3103 433 203 829 829
mp 2880 3094 3104
mp 2870 829 3105
intro 3106
gen 3107
mp 2833 2866 3108
intro 3109
dne 3110
intro 3111
intro 3112
gen 3113
gen 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 621 2830 3119
intro 3120
* 569 17
+ 3122 137
s 3123
+ 3124 1
= 3125 3123
imp 3126 89
all 3127
imp 3128 89
spec 191 575 829
* 569 5
+ 3131 122
+ 3132 1
= 3133 3123
imp 3134 89
all 3135
imp 3136 89
= 3125 3132
imp 3138 89
all 3139
imp 3140 89
* 2991 122
+ 3142 433
s 3143
+ 3144 1
* 2991 17
+ 3146 137
= 3145 3147
imp 3148 89
all 3149
imp 3150 89
+ 3147 1
= 3152 5
imp 3153 89
all 3154
imp 3155 89
= 3145 5
imp 3157 89
all 3158
imp 3159 89
imp 3156 3160
imp 3151 3161
* 3005 137
+ 3163 725
s 3164
+ 3165 1
= 3166 17
imp 3167 89
all 3168
imp 3169 89
= 3166 5
imp 3171 89
all 3172
imp 3173 89
imp 118 3174
imp 3170 3175
all 3176
s 575
spec 135 3178 829
spec 3177 578 3179
spec 3162 575 3180
+ 3122 569
+ 3182 1
= 3183 3132
imp 3184 89
all 3185
imp 3186 89
= 3125 3182
imp 3188 89
all 3189
imp 3190 89
+ 3142 2991
= 3145 3192
imp 3193 89
all 3194
imp 3195 89
+ 3192 1
= 3197 5
imp 3198 89
all 3199
imp 3200 89
imp 3201 3160
imp 3196 3202
+ 574 567
spec 3177 3204 3179
spec 3203 578 3205
+ 3122 567
+ 3207 1
= 3208 3182
imp 3209 89
all 3210
imp 3211 89
= 3125 3207
imp 3213 89
all 3214
imp 3215 89
+ 3142 569
= 3145 3217
imp 3218 89
all 3219
imp 3220 89
+ 3217 1
= 3222 5
imp 3223 89
all 3224
imp 3225 89
imp 3226 3160
imp 3221 3227
+ 574 272
spec 3177 3229 3179
spec 3228 3204 3230
= 3178 3229
= 3124 1
imp 3233 3160
spec 120 3178 829
spec 3234 3229 3235
= 1 3207
addS 574 122
law 3238
refl 3229
law 3240
subst 3237 3229 3178 3239 3241
mp 3232 3236 3242
mp 3216 3231 3243
+ 3122 1
= 3245 3122
imp 3246 89
all 3247
imp 3248 89
+ 3142 1
= 3250 3142
imp 3251 89
all 3252
imp 3253 89
+ 3142 5
= 3222 3255
imp 3256 89
all 3257
imp 3258 89
imp 3098 3259
imp 3254 3260
+ 3163 1
= 3262 3163
imp 3263 89
all 3264
imp 3265 89
+ 3163 17
+ 3267 1
+ 3163 5
= 3268 3269
imp 3270 89
all 3271
imp 3272 89
imp 118 3273
imp 3266 3274
all 3275
s 1244
* 3277 433
+ 3278 1
= 3279 122
imp 3280 89
all 3281
imp 3282 89
+ 3278 17
+ 3284 1
= 3285 145
imp 3286 89
all 3287
imp 3288 89
imp 118 3289
imp 3283 3290
all 3291
all 3292
spec 154 574 829
spec 3293 574 3294
spec 3276 272 3295
spec 3261 567 3296
spec 107 574 829
mp 3249 3297 3298
mp 573 3299 829
mp 3212 3244 3300
mp 3191 3206 3301
+ 3131 1
= 3303 3132
imp 3304 89
all 3305
imp 3306 89
= 3183 3131
imp 3308 89
all 3309
imp 3310 89
= 3197 3146
imp 3312 89
all 3313
imp 3314 89
+ 3146 1
= 3316 5
imp 3317 89
all 3318
imp 3319 89
imp 3320 3201
imp 3315 3321
+ 3163 3005
+ 3323 1
= 3324 17
imp 3325 89
all 3326
imp 3327 89
= 3324 5
imp 3329 89
all 3330
imp 3331 89
imp 118 3332
imp 3328 3333
all 3334
spec 135 3204 829
spec 3335 577 3336
spec 3322 578 3337
* 569 178
+ 3339 1
= 3340 3131
imp 3341 89
all 3342
imp 3343 89
= 3183 3339
imp 3345 89
all 3346
imp 3347 89
* 2991 272
= 3197 3349
imp 3350 89
all 3351
imp 3352 89
+ 3349 1
= 3354 5
imp 3355 89
all 3356
imp 3357 89
imp 3358 3201
imp 3353 3359
* 567 6
spec 3335 3361 3336
spec 3360 577 3362
= 3204 3361
= 3182 1
imp 3365 3201
spec 120 3204 829
spec 3366 3361 3367
= 1 3339
mulS 567 5
law 3370
refl 3361
law 3372
subst 3369 3361 3204 3371 3373
mp 3364 3368 3374
mp 3348 3363 3375
= 2936 569
imp 3377 89
all 3378
imp 3379 89
= 2992 2991
imp 3381 89
all 3382
imp 3383 89
* 2991 5
= 3354 3385
imp 3386 89
all 3387
imp 3388 89
imp 1940 3389
imp 3384 3390
= 3006 3005
imp 3392 89
all 3393
imp 3394 89
* 3005 17
+ 3396 1
* 3005 5
= 3397 3398
imp 3399 89
all 3400
imp 3401 89
imp 118 3402
imp 3395 3403
all 3404
+ 3277 1
= 3406 122
imp 3407 89
all 3408
imp 3409 89
* 3277 17
+ 3411 1
= 3412 158
imp 3413 89
all 3414
imp 3415 89
imp 118 3416
imp 3410 3417
all 3418
all 3419
spec 167 567 829
spec 3420 567 3421
spec 3405 6 3422
spec 3391 1 3423
spec 107 567 829
mp 3380 3424 3425
mp 196 3426 829
mp 3344 3376 3427
mp 3311 3338 3428
= 578 578
spec 3305 17 829
refl 578
law 3432
mp 3430 3431 3433
intro 3434
mp 3307 3429 3435
mp 3187 3302 3436
mp 3141 3181 3437
= 578 575
= 3132 1
imp 3440 3156
spec 120 578 829
spec 3441 575 3442
= 1 3123
refl 575
law 3445
subst 3444 575 433 829 3446
subst 3440 433 575 3447 829
mp 3439 3443 3448
mp 3137 3438 3449
mp 3129 3130 3450
intro 3451
imp 214 89
spec 565 1 829
spec 564 5 3454
mp 3453 3455 829
mp 196 3452 3456
intro 3457
dne 3458
intro 3459
intro 3460
intro 3461
gen 3462
gen 3463
gen 3464
gen 3465
gen 3466
gen 3467
mp 588 3121 3468
intro 3469
imp 1878 89
spec 220 1 829
spec 219 5 3472
imp 131 89
= 8 122
imp 3475 89
all 3476
imp 3477 89
imp 3474 3478
spec 216 5 829
spec 3479 1 3480
mp 210 3481 829
mp 214 3473 3482
imp 610 131
spec 120 5 829
spec 3484 1 3485
refl 1
law 3487
subst 1878 1 5 829 3488
mp 114 3486 3489
mp 118 829 3490
intro 3491
mp 3471 3483 3492
intro 3493
gen 3494
gen 3495
mp 566 3470 3496
intro 3497
= 295 137
imp 3499 89
imp 294 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 264 3508
spec 307 5 829
spec 3509 1 3510
spec 1962 1 1963
spec 112 1 829
mp 112 3512 3513
subst 201 0 1 829 1968
mp 201 829 3515
intro 3516
mp 1960 3514 3517
mp 264 3511 3518
imp 2320 89
imp 647 201
imp 608 89
all 3522
imp 3523 89
imp 653 3524
imp 3525 89
imp 3521 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
spec 3529 5 829
imp 541 2529
imp 608 2430
all 3534
imp 2539 2457
all 3536
all 3537
spec 552 122 829
spec 3538 17 3539
spec 3535 5 3540
spec 3533 1 3541
mp 299 3542 829
mp 548 3532 3543
intro 3544
mp 3531 829 3545
intro 3546
gen 3547
mp 301 829 3548
intro 3549
dne 3550
mp 3520 829 3551
intro 3552
gen 3553
mp 304 3519 3554
intro 3555
dne 3556
mp 561 829 3557
intro 3558
= 0 0
imp 201 3560
* 5 0
+ 3562 1
= 3563 17
imp 3564 89
imp 344 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 264 3570
imp 3571 89
imp 3561 3572
imp 3573 89
spec 559 0 829
intro 1968
mp 3561 829 3576
imp 264 1960
spec 199 0 829
spec 3578 1 3579
mp 264 3580 829
subst 1878 1 0 829 3488
mp 1959 3581 3582
intro 3583
dne 3584
intro 3585
mp 3571 3577 3586
intro 3587
mp 3574 3575 3588
intro 3589
mp 561 829 3590
intro 3591
mp 202 3559 3592
intro 3593
dne 3594
gen 3595
gen 3596
mp 563 3498 3597
intro 3598
spec 3578 17 3579
= 260 178
imp 3601 89
all 3602
imp 3603 89
imp 196 264
imp 3604 3605
spec 2851 203 2852
spec 3606 17 3607
spec 2855 1 2856
mp 112 3609 3513
mp 270 3608 3610
mp 298 829 1976
intro 3612
dne 3613
mp 294 3611 3614
mp 315 3600 3615
refl 17
law 3617
subst 310 17 0 829 3618
mp 1953 3616 3619
intro 3620
dne 3621
intro 3622
mp 531 829 3623
spec 542 1 829
mp 299 3625 829
intro 3626
intro 3627
mp 545 3624 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 553 3599 3635
intro 3636
+ 122 69
+ 0 70
= 3638 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
spec 431 1 829
spec 430 5 3647
+ 137 69
= 3649 3639
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
+ 137 70
= 3638 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
+ 137 158
+ 433 316
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
+ 433 158
+ 17 316
= 3674 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 3665 3675
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3682 3689
imp 3673 3690
+ 433 467
= 3692 479
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 3692 470
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 477 3706
imp 3699 3707
all 3708
spec 465 1 829
spec 464 5 3710
spec 3709 17 3711
spec 3691 0 3712
+ 122 70
= 3649 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 417 3666
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3682 3728
spec 489 1 829
spec 488 17 3730
spec 3729 5 3731
= 70 433
imp 3733 89
all 3734
imp 3735 89
+ 433 1384
+ 17 2035
= 3737 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 3682
imp 3736 3746
= 316 725
imp 3748 89
all 3749
imp 3750 89
+ 122 2199
+ 17 2078
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 477
imp 3751 3761
all 3762
spec 499 1 829
spec 498 122 3764
spec 3763 17 3765
spec 3747 5 3766
mp 513 829 829
intro 3768
intro 3769
mp 515 829 3770
intro 3771
dne 3772
mp 372 829 829
intro 3774
intro 3775
mp 512 3773 3776
intro 3777
dne 3778
mp 372 3767 3779
mp 444 3780 829
mp 3721 3732 3781
mp 3664 3713 3782
spec 502 1 829
spec 501 17 3784
mp 368 829 829
intro 3786
intro 3787
mp 515 829 3788
intro 3789
dne 3790
mp 368 3785 3791
mp 3656 3783 3792
mp 3646 3648 3793
mp 249 829 3794
mp 372 829 3779
imp 729 368
imp 507 3797
all 3798
imp 3799 89
imp 3736 3800
imp 3801 89
imp 3802 89
imp 1122 3803
mp 3802 829 829
intro 3805
intro 3806
mp 3804 829 3807
intro 3808
dne 3809
mp 3799 829 829
intro 3811
intro 3812
mp 3801 3810 3813
intro 3814
dne 3815
spec 3798 1 3816
+ 433 69
= 3818 3639
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
spec 430 122 3647
= 3818 3657
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
+ 725 158
= 3834 3666
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 3834 3675
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3682 3848
imp 3841 3849
+ 1222 467
= 3851 479
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
= 3851 470
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 477 3865
imp 3858 3866
all 3867
spec 464 122 3710
spec 3868 17 3869
spec 3850 0 3870
+ 433 70
= 3649 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
spec 3729 122 3731
= 70 725
imp 3881 89
all 3882
imp 3883 89
= 2200 3753
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 3682
imp 3884 3892
= 316 1222
imp 3894 89
all 3895
imp 3896 89
+ 122 2220
+ 17 2222
= 3898 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 477
imp 3897 3907
all 3908
spec 498 137 3764
spec 3909 17 3910
spec 3893 122 3911
mp 507 3912 829
+ 137 2035
= 3737 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
+ 725 2199
= 3922 3753
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
+ 17 2199
+ 725 2078
= 3930 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3929 3938
+ 17 2220
= 3940 2223
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3906 3947
all 3948
spec 489 137 829
spec 3949 122 3950
spec 3939 17 3951
mp 3921 3952 829
mp 2196 3913 3953
mp 3879 3880 3954
mp 3833 3871 3955
mp 368 3785 829
mp 3656 3956 3957
mp 3825 3826 3958
mp 372 3817 3959
mp 507 3960 829
intro 3961
intro 3962
gen 3963
mp 518 3796 3964
intro 3965
mp 521 3795 3966
intro 3967
intro 3968
intro 3969
gen 3970
gen 3971
gen 3972
gen 3973
mp 530 3637 3974
intro 3975
+ 0 469
= 468 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
+ 17 2354
= 3985 418
imp 3986 89
all 3987
imp 3988 89
spec 3982 0 829
+ 5 2347
= 3991 3639
spec 3987 1 829
= 3985 1
= 158 1
+ 0 158
= 1 3996
= 3996 1
+ 0 898
spec 3 898 829
= 3996 2
refl 3639
law 4002
subst 4001 70 898 1108 4003
subst 3998 3999 898 4000 4004
subst 3997 3639 898 4005 4003
subst 3995 898 3639 4006 1108
subst 1107 70 5 829 1110
subst 610 70 3639 4007 4008
+ 5 0
add0 5
law 4011
= 3985 25
refl 3991
law 4014
subst 4013 2347 0 2363 4015
subst 3994 4010 5 4012 4016
subst 3994 5 3639 4009 4017
mp 3992 3993 4018
intro 4019
mp 3989 3990 4020
intro 4021
mp 3984 829 4022
intro 4023
gen 4024
mp 428 829 4025
intro 4026
dne 4027
intro 4028
gen 4029
gen 4030
mp 503 3976 4031
intro 4032
+ 122 2035
= 2188 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
+ 137 2078
= 2200 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
+ 725 2220
+ 433 2222
= 4050 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
* 1222 536
+ 433 4059
= 4060 4042
imp 4061 89
all 4062
imp 4063 89
spec 4056 69 829
* 725 69
+ 137 4066
* 725 70
+ 122 4068
= 4067 4069
spec 4062 70 829
= 4060 1
* 1382 5
+ 137 4073
* 1222 122
* 4075 17
+ 433 4076
= 4077 1
+ 433 1382
= 4079 1
= 2188 1
+ 122 1383
* 4075 5
+ 137 4083
= 4084 1
* 17 725
* 1 4086
+ 4087 122
* 1222 158
+ 137 4089
= 1 4090
= 4090 1
+ 122 4087
= 138 3028
spec 15 122 829
spec 4094 4087 4095
= 4090 138
= 4089 1
* 725 898
* 1222 1261
= 4100 1
* 1 1382
* 5 4075
= 4103 59
* 1 1222
= 2078 4105
spec 66 725 829
spec 4106 17 4107
refl 4102
law 4109
subst 4104 1382 4086 4108 4110
* 1 725
* 4112 17
* 5 1222
* 4114 1
* 5 2078
= 4115 4116
spec 85 725 1670
spec 4117 17 4118
* 2035 17
* 2199 122
= 4121 986
spec 4106 1 4107
refl 4120
law 4124
subst 4122 2035 4112 4123 4125
= 1 4121
* 2199 1
* 1222 59
= 4128 4129
* 2220 1
* 1244 59
= 4131 4132
all 4133
spec 86 725 829
spec 4134 1 4135
spec 4130 17 4136
subst 4127 4120 4099 4137 4125
subst 4101 4120 4113 4126 4138
subst 4101 4113 4102 4119 4139
subst 4101 4102 4087 4111 4140
= 4089 2078
refl 4068
law 4143
subst 4142 70 898 1108 4144
subst 4098 4099 4087 4141 4145
refl 4069
law 4147
subst 4097 4068 4087 4146 4148
subst 4092 4093 4088 4096 4149
subst 4091 4069 4088 4150 4148
= 4084 138
= 4083 1
* 4086 1
* 122 1222
* 4155 5
= 4156 1
* 17 4112
* 122 4114
= 4159 1
* 898 725
spec 1696 725 1697
* 70 725
* 158 1222
= 4164 4105
refl 4163
law 4166
subst 4165 70 898 1108 4167
= 1 4164
spec 1571 725 1707
subst 4169 4163 4158 4170 4167
subst 4160 4163 4161 4168 4171
subst 4160 4161 4087 4162 4172
* 17 2035
* 122 2199
= 4175 316
refl 4174
law 4177
subst 4176 2035 4112 4123 4178
* 4155 1
* 122 2078
= 4180 4181
spec 1705 725 1706
spec 4182 1 4183
subst 4157 4174 4158 4179 4184
subst 4157 4158 4087 4173 4185
= 4083 64
refl 1383
law 4188
subst 4187 1382 4086 4108 4189
subst 4153 4154 4087 4186 4190
refl 4082
law 4192
subst 4152 1383 4087 4191 4193
subst 4085 4093 4088 4096 4194
subst 4085 4088 4069 4151 4195
+ 137 64
= 2188 4197
= 1 4075
refl 1382
law 4200
subst 4199 1382 433 829 4201
refl 437
law 4203
subst 4198 433 1382 4202 4204
subst 4081 4082 4069 4196 4205
subst 4080 437 4069 4206 829
+ 433 898
= 4077 4208
refl 4074
law 4210
subst 4209 1382 433 829 4211
subst 4078 435 4069 4207 4212
* 5 4086
+ 4214 137
= 1 4077
+ 137 4214
= 2891 3031
spec 15 137 829
spec 4218 4214 4219
= 4077 2891
= 4076 1
* 4086 5
* 4155 17
= 4224 1
* 5 725
* 17 4226
* 17 1222
* 122 4228
= 4229 1
* 985 725
= 1689 1712
spec 1572 17 1573
spec 4232 725 4233
* 69 725
* 536 1222
= 4236 4105
refl 4235
law 4238
subst 4237 69 985 989 4239
= 1 4236
= 702 1647
spec 1705 5 1706
spec 4242 725 4243
subst 4241 4235 4227 4244 4239
subst 4230 4235 4231 4240 4245
subst 4230 4231 4214 4234 4246
* 17 1384
* 1222 17
* 122 4249
= 4250 316
spec 4106 5 4107
refl 4248
law 4253
subst 4251 1384 4226 4252 4254
spec 4182 5 4183
subst 4225 4248 4227 4255 4256
subst 4225 4227 4214 4247 4257
= 4076 898
refl 4073
law 4260
subst 4259 1382 4086 4108 4261
subst 4222 4223 4214 4258 4262
subst 4221 4073 4214 4263 4211
subst 4078 4217 4215 4220 4264
subst 4216 4074 4215 4265 4211
= 4060 2891
= 4059 1
* 725 985
* 1222 749
= 4270 1
* 5 1382
* 17 4075
= 4273 70
refl 4272
law 4275
subst 4274 1382 4086 4108 4276
* 4226 17
* 4228 1
* 17 2078
= 4279 4280
spec 1572 725 1573
spec 4281 17 4282
* 1384 17
* 4249 122
= 4285 986
refl 4284
law 4287
subst 4286 1384 4226 4252 4288
= 1 4285
* 4249 1
* 1222 70
= 4291 4292
spec 4134 5 4135
spec 4293 17 4294
subst 4290 4284 4269 4295 4288
subst 4271 4284 4278 4289 4296
subst 4271 4278 4272 4283 4297
subst 4271 4272 4214 4277 4298
= 4059 2078
refl 4066
law 4301
subst 4300 69 985 989 4302
subst 4268 4269 4214 4299 4303
refl 4067
law 4305
subst 4267 4066 4214 4304 4306
subst 4072 4217 4215 4220 4307
subst 4072 4215 4074 4266 4308
subst 4072 4074 4069 4213 4309
mp 4070 4071 4310
intro 4311
mp 4064 4065 4312
intro 4313
mp 4058 829 4314
intro 4315
gen 4316
mp 440 829 4317
intro 4318
dne 4319
mp 4049 829 4320
intro 4321
gen 4322
mp 443 829 4323
intro 4324
dne 4325
mp 4041 829 4326
intro 4327
gen 4328
mp 493 829 4329
intro 4330
dne 4331
intro 4332
intro 4333
gen 4334
gen 4335
gen 4336
gen 4337
mp 500 4033 4338
intro 4339
spec 2194 1 829
= 470 468
spec 2182 5 829
+ 137 1375
= 1 4344
refl 468
law 4346
subst 4345 468 470 829 4347
mp 4342 4343 4348
intro 4349
mp 2184 4341 4350
intro 4351
mp 2196 829 4352
intro 4353
gen 4354
mp 473 829 4355
intro 4356
dne 4357
mp 2187 829 4358
intro 4359
gen 4360
mp 476 829 4361
intro 4362
dne 4363
intro 4364
gen 4365
gen 4366
gen 4367
mp 490 4340 4368
intro 4369
= 3737 4034
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 3922 4042
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
+ 1222 2220
= 4385 4051
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
* 2703 5
+ 1244 4393
* 2703 1
+ 725 4395
= 4394 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
* 1244 143
+ 1222 4404
= 4405 4051
imp 4406 89
all 4407
imp 4408 89
spec 4401 145 829
* 1222 145
+ 725 4411
* 1222 25
+ 137 4413
= 4412 4414
spec 4407 25 829
= 4405 1
+ 725 4075
+ 4418 2199
* 1244 137
+ 1222 4420
* 1244 17
+ 4421 4422
= 4423 1
+ 433 4249
+ 4425 2199
+ 725 2708
+ 4427 4422
= 4428 1
+ 2200 4249
+ 725 4422
+ 4431 2708
= 4432 1
+ 4042 4249
+ 433 2220
+ 4435 2708
= 4436 1
+ 4228 137
+ 4105 4438
* 1244 145
+ 433 4440
= 1 4441
= 4441 1
+ 4105 4228
+ 137 4444
* 5 1244
* 122 1244
+ 4446 4447
+ 433 4448
= 4449 1
+ 137 4228
+ 4105 4451
+ 433 4447
+ 4446 4453
+ 4446 1
= 4454 4455
spec 4218 4228 4219
refl 4452
law 4458
subst 4456 4451 4438 4457 4459
+ 433 4455
+ 4446 2891
= 4461 4462
+ 725 8
+ 5 2896
= 4464 4465
all 4466
spec 34 137 829
spec 4467 4105 4468
spec 4463 4228 4469
subst 4450 4452 4439 4460 4470
= 4441 2891
= 4440 1
* 1222 42
+ 5 122
* 1244 4475
= 4476 1
+ 2078 4249
+ 2220 2708
= 4479 1
+ 4105 4249
+ 4446 2708
= 4482 4455
* 1 1244
= 2222 4484
spec 66 1222 829
spec 4485 17 4486
refl 4481
law 4488
subst 4483 4249 4228 4487 4489
+ 1 2708
= 4479 4491
spec 4485 1 4486
refl 4478
law 4494
subst 4492 2078 4105 4493 4495
subst 4480 4481 4444 4490 4496
* 1244 8
+ 2220 2222
= 4498 4499
* 2703 8
+ 4393 4395
= 4501 4502
all 4503
spec 74 1222 829
spec 4504 1 4505
spec 4500 17 4506
subst 4477 4478 4444 4497 4507
= 4440 2222
+ 1 122
= 123 4510
spec 15 17 829
spec 4511 1 4512
refl 4413
law 4514
subst 4509 25 42 4513 4515
subst 4473 4474 4444 4508 4516
refl 4414
law 4518
subst 4472 4413 4444 4517 4519
subst 4443 4445 4439 4471 4520
subst 4442 4414 4439 4521 4519
+ 4105 137
+ 4523 4228
+ 4446 433
+ 4525 4447
= 4526 1
+ 4525 1
= 4528 4462
* 17 2703
+ 4530 5
+ 4531 1
+ 4530 8
= 4532 4533
all 4534
spec 23 4105 829
spec 4535 137 4536
spec 4529 4228 4537
subst 4527 4452 4439 4460 4538
+ 4523 4249
+ 4525 2708
= 4541 4528
refl 4540
law 4543
subst 4542 4249 4228 4487 4544
= 4436 4491
= 4435 1
+ 137 4105
spec 4218 4105 4219
= 4435 2891
refl 4042
law 4551
subst 4550 2078 4105 4493 4552
subst 4547 4548 4523 4549 4553
refl 4434
law 4555
subst 4546 4042 4523 4554 4556
subst 4437 4540 4524 4545 4557
subst 4437 4524 4439 4539 4558
subst 4437 4439 4414 4522 4559
= 4432 4491
refl 4430
law 4562
subst 4561 2200 4042 829 4563
subst 4433 4434 4414 4560 4564
+ 4228 433
+ 4114 4566
= 1 4432
+ 4114 433
+ 4569 4228
* 17 1244
+ 4571 725
+ 4572 4447
= 4573 1
+ 433 4228
+ 4114 4575
+ 725 4447
+ 4571 4577
+ 4571 1
= 4578 4579
+ 1 725
= 2896 4581
spec 15 433 829
spec 4582 4228 4583
refl 4576
law 4585
subst 4580 4575 4566 4584 4586
+ 4572 1
+ 4571 2896
= 4588 4589
* 122 2703
+ 4591 5
+ 4592 1
+ 4591 8
= 4593 4594
all 4595
spec 23 4114 829
spec 4596 433 4597
spec 4590 4228 4598
subst 4574 4576 4567 4587 4599
+ 4569 4249
+ 4572 2708
= 4602 4588
refl 4601
law 4604
subst 4603 4249 4228 4487 4605
= 4431 1
+ 433 4114
spec 4582 4114 4583
= 4431 2896
spec 4485 5 4486
refl 2200
law 4612
subst 4610 2199 4114 4611 4613
subst 4607 4608 4569 4609 4614
subst 4561 2200 4569 4615 4563
subst 4433 4601 4570 4606 4616
subst 4433 4570 4567 4600 4617
subst 4568 4430 4567 4618 4563
+ 4566 4114
+ 4447 725
+ 4621 4571
= 4622 1
+ 4228 4569
+ 4447 4579
+ 4447 1
+ 4571 4626
= 4625 4627
* 137 2703
+ 4629 8
+ 4629 1
+ 5 4631
= 4630 4632
all 4633
spec 34 4228 829
spec 4634 4114 4635
spec 4628 433 4636
+ 4228 4608
+ 725 4571
+ 4447 4639
= 4640 4626
refl 4638
law 4642
subst 4641 4608 4569 4609 4643
+ 4621 1
+ 4447 2896
= 4645 4646
+ 4629 5
+ 4648 1
= 4649 4630
all 4650
spec 23 4228 829
spec 4651 433 4652
spec 4647 4114 4653
subst 4623 4638 4624 4644 4654
subst 4623 4624 4567 4637 4655
+ 4566 2199
+ 4621 4422
= 4658 4645
refl 4657
law 4660
subst 4659 2199 4114 4611 4661
+ 1 4422
= 4428 4663
= 4427 1
= 4427 2896
refl 4425
law 4667
subst 4666 4249 4228 4487 4668
subst 4665 4575 4566 4584 4669
refl 4426
law 4671
subst 4664 4425 4566 4670 4672
subst 4429 4657 4620 4662 4673
subst 4429 4620 4567 4656 4674
subst 4429 4567 4430 4619 4675
subst 4429 4430 4414 4565 4676
= 4423 4663
refl 4419
law 4679
subst 4678 4418 4425 829 4680
subst 4424 4426 4414 4677 4681
+ 4155 725
+ 4114 4683
= 1 4423
+ 4683 4114
* 137 1244
+ 4687 1222
+ 4688 4571
= 4689 1
+ 4114 725
+ 4155 4691
+ 4687 4579
+ 4687 1
+ 4571 4694
= 4693 4695
* 433 2703
+ 4697 8
+ 4697 1
+ 5 4699
= 4698 4700
all 4701
spec 34 4155 829
spec 4702 4114 4703
spec 4696 725 4704
+ 725 4114
+ 4155 4706
+ 1222 4571
+ 4687 4708
= 4709 4694
+ 1222 1
+ 1 1222
= 4711 4712
spec 15 725 829
spec 4713 4114 4714
refl 4707
law 4716
subst 4710 4706 4691 4715 4717
+ 4688 1
+ 4687 4711
= 4719 4720
+ 4697 5
+ 4722 1
= 4723 4698
all 4724
spec 23 4155 829
spec 4725 725 4726
spec 4721 4114 4727
subst 4690 4707 4692 4718 4728
subst 4690 4692 4684 4705 4729
+ 4683 2199
+ 4688 4422
= 4732 4719
refl 4731
law 4734
subst 4733 2199 4114 4611 4735
= 4421 1
+ 725 4155
spec 4713 4155 4714
= 4421 4711
spec 4485 122 4486
refl 4418
law 4742
subst 4740 4075 4155 4741 4743
subst 4737 4738 4683 4739 4744
subst 4678 4418 4683 4745 4680
subst 4424 4731 4686 4736 4746
subst 4424 4686 4684 4730 4747
subst 4685 4419 4684 4748 4680
+ 4114 4155
+ 725 4750
+ 4571 4687
+ 1222 4752
= 4753 1
+ 4114 4738
+ 1222 4687
+ 4571 4756
= 4757 4579
refl 4755
law 4759
subst 4758 4738 4683 4739 4760
+ 1222 4579
+ 4571 4711
= 4762 4763
+ 1244 8
+ 1244 1
+ 5 4766
= 4765 4767
all 4768
spec 34 725 829
spec 4769 4114 4770
spec 4764 4155 4771
subst 4754 4755 4684 4761 4772
= 4405 4711
= 4404 1
* 1222 4475
+ 17 137
* 1244 4777
= 4778 1
+ 2199 4075
+ 4422 4420
= 4781 1
+ 4114 4075
+ 4571 4420
= 4784 4579
refl 4783
law 4786
subst 4785 4075 4155 4741 4787
+ 1 4420
= 4781 4789
refl 4780
law 4791
subst 4790 2199 4114 4611 4792
subst 4782 4783 4750 4788 4793
* 1244 25
+ 4422 2222
= 4795 4796
spec 4504 5 4505
spec 4797 122 4798
subst 4779 4780 4750 4794 4799
= 4404 2222
spec 4094 5 4095
refl 4411
law 4803
subst 4801 145 4475 4802 4804
subst 4775 4776 4750 4800 4805
refl 4412
law 4807
subst 4774 4411 4750 4806 4808
subst 4417 4751 4684 4773 4809
subst 4417 4684 4419 4749 4810
subst 4417 4419 4414 4682 4811
mp 4415 4416 4812
intro 4813
mp 4409 4410 4814
intro 4815
mp 4403 829 4816
intro 4817
gen 4818
mp 4045 829 4819
intro 4820
dne 4821
mp 4392 829 4822
intro 4823
gen 4824
mp 4048 829 4825
intro 4826
dne 4827
mp 4384 829 4828
intro 4829
gen 4830
mp 440 829 4831
intro 4832
dne 4833
mp 4377 829 4834
intro 4835
gen 4836
mp 443 829 4837
intro 4838
dne 4839
intro 4840
intro 4841
gen 4842
gen 4843
gen 4844
gen 4845
mp 466 4370 4846
intro 4847
+ 122 156
= 469 4849
imp 4850 89
all 4851
imp 4852 89
= 469 156
imp 4854 89
all 4855
imp 4856 89
+ 137 5
= 436 4858
imp 4859 89
all 4860
imp 4861 89
= 436 137
imp 4863 89
all 4864
imp 4865 89
imp 4862 4866
imp 1318 4867
= 2035 5
imp 4869 89
all 4870
imp 4871 89
= 2035 18
imp 4873 89
all 4874
imp 4875 89
= 2035 17
imp 4877 89
all 4878
imp 4879 89
imp 4876 4880
imp 4872 4881
all 4882
spec 415 122 829
spec 4883 17 4884
spec 4868 158 4885
= 158 158
spec 4855 5 829
refl 158
law 4889
mp 4887 4888 4890
intro 4891
mp 4857 4886 4892
= 316 417
spec 4851 1 829
= 467 1
= 1 4849
refl 417
law 4898
subst 4897 417 418 829 4899
+ 0 467
= 1 4901
= 4901 1
+ 0 986
spec 3 986 829
= 4901 2
refl 418
law 4907
subst 4906 316 986 1676 4908
subst 4903 4904 986 4905 4909
subst 4902 418 986 4910 4908
subst 4896 986 418 4911 1676
subst 4896 418 417 4900 4912
mp 4894 4895 4913
intro 4914
mp 4853 4893 4915
mp 494 829 4916
intro 4917
gen 4918
mp 421 829 4919
intro 4920
dne 4921
mp 398 829 4922
intro 4923
gen 4924
mp 424 829 4925
intro 4926
dne 4927
intro 4928
gen 4929
gen 4930
mp 432 4848 4931
intro 4932
+ 5 17
= 316 4934
imp 4935 89
all 4936
imp 4937 89
= 469 18
imp 4939 89
all 4940
imp 4941 89
imp 4942 896
imp 908 4943
= 436 18
imp 4945 89
all 4946
imp 4947 89
imp 4948 1318
imp 917 4949
all 4950
spec 410 17 829
spec 4951 1 4952
spec 4944 5 4953
mp 406 4954 829
spec 2491 1 2492
subst 896 8 13 4956 829
mp 4938 4955 4957
intro 4958
intro 4959
gen 4960
gen 4961
gen 4962
mp 416 4933 4963
intro 4964
+ 122 17
= 469 4966
imp 4967 89
all 4968
+ 137 122
+ 4970 1
= 4971 137
imp 4972 89
all 4973
imp 4974 89
spec 102 137 829
subst 4872 0 17 3619 4976
intro 4977
= 123 0
imp 4979 89
all 4980
imp 4981 89
spec 244 17 829
+ 122 137
+ 4984 1
+ 0 137
= 4985 4986
imp 4987 89
all 4988
imp 4989 89
+ 4858 1
+ 0 5
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
= 138 0
imp 4997 89
all 4998
imp 4999 89
imp 4996 5000
+ 433 5
+ 5002 1
= 5003 18
imp 5004 89
all 5005
imp 5006 89
= 2891 17
imp 5008 89
all 5009
imp 5010 89
imp 5007 5011
all 5012
spec 176 17 829
spec 5013 0 5014
spec 5001 122 5015
= 4971 4986
imp 5017 89
all 5018
imp 5019 89
= 4985 4970
imp 5021 89
all 5022
imp 5023 89
+ 137 433
+ 5025 1
+ 433 137
= 5026 5027
imp 5028 89
all 5029
imp 5030 89
+ 5027 1
= 5032 5
imp 5033 89
all 5034
imp 5035 89
= 5026 5
imp 5037 89
all 5038
imp 5039 89
imp 5036 5040
imp 5031 5041
+ 0 122
+ 433 725
+ 5044 1
= 5045 17
imp 5046 89
all 5047
imp 5048 89
= 5045 5
imp 5050 89
all 5051
imp 5052 89
imp 118 5053
imp 5049 5054
all 5055
+ 17 122
spec 135 5057 829
spec 5056 4966 5058
spec 5042 5043 5059
= 5057 4966
= 4984 1
imp 5062 5040
spec 120 5057 829
spec 5063 4966 5064
= 1 4970
spec 4094 17 4095
refl 4966
law 5068
subst 5066 4966 5057 5067 5069
mp 5061 5065 5070
mp 5024 5060 5071
= 138 4986
imp 5073 89
all 5074
imp 5075 89
= 5032 433
imp 5077 89
all 5078
imp 5079 89
= 2891 5
imp 5081 89
all 5082
imp 5083 89
imp 5084 5036
imp 5080 5085
+ 725 433
+ 5087 1
= 5088 17
imp 5089 89
all 5090
imp 5091 89
= 5088 5
imp 5093 89
all 5094
imp 5095 89
imp 118 5096
imp 5092 5097
all 5098
spec 135 4966 829
spec 5099 122 5100
spec 5086 5043 5101
mp 4975 5102 829
= 122 5043
= 137 1
imp 5105 5084
spec 120 122 829
spec 5106 5043 5107
= 1 4986
spec 3 122 829
refl 5043
law 5111
subst 5109 5043 122 5110 5112
mp 5104 5108 5113
mp 5076 5103 5114
mp 5020 5072 5115
mp 4990 5016 5116
mp 4982 4983 5117
mp 309 4978 5118
intro 5119
= 2641 137
imp 5121 89
all 5122
imp 5123 89
= 4971 434
imp 5125 89
all 5126
imp 5127 89
= 5032 1382
imp 5129 89
all 5130
imp 5131 89
+ 1382 1
= 5133 5
imp 5134 89
all 5135
imp 5136 89
imp 5137 5036
imp 5132 5138
spec 5099 469 5100
spec 5139 122 5140
= 4966 469
= 4970 1
imp 5143 5036
spec 120 4966 829
spec 5144 469 5145
= 1 434
refl 469
law 5148
subst 5147 469 4966 829 5149
mp 5142 5146 5150
mp 5128 5141 5151
= 2419 137
imp 5153 89
all 5154
imp 5155 89
= 2641 1375
imp 5157 89
all 5158
imp 5159 89
* 725 122
= 5133 5161
imp 5162 89
all 5163
imp 5164 89
+ 5161 1
= 5166 5
imp 5167 89
all 5168
imp 5169 89
imp 5170 5137
imp 5165 5171
+ 4075 1
= 5173 17
imp 5174 89
all 5175
imp 5176 89
= 5173 5
imp 5178 89
all 5179
imp 5180 89
imp 118 5181
imp 5177 5182
all 5183
spec 135 469 829
spec 5184 467 5185
spec 5172 122 5186
= 2891 433
imp 5188 89
all 5189
imp 5190 89
= 2896 725
imp 5192 89
all 5193
imp 5194 89
= 5133 1384
imp 5196 89
all 5197
imp 5198 89
imp 118 5199
imp 5195 5200
= 4711 1222
imp 5202 89
all 5203
imp 5204 89
+ 4249 1
= 5206 2199
imp 5207 89
all 5208
imp 5209 89
imp 118 5210
imp 5205 5211
all 5212
= 4766 122
imp 5214 89
all 5215
imp 5216 89
+ 4422 1
= 5218 158
imp 5219 89
all 5220
imp 5221 89
imp 118 5222
imp 5217 5223
all 5224
all 5225
spec 167 137 829
spec 5226 137 5227
spec 5213 1 5228
spec 5201 5 5229
spec 107 137 829
mp 5191 5230 5231
mp 214 5232 3482
mp 5160 5187 5233
= 467 122
= 1375 1
imp 5236 5170
spec 120 467 829
spec 5237 122 5238
mp 5235 5239 829
mp 5156 5234 5240
mp 5124 5152 5241
mp 4975 5120 5242
mp 1748 829 5243
intro 5244
= 2035 137
imp 5246 89
all 5247
imp 5248 89
spec 5247 1 829
= 2180 4970
+ 1 1384
= 5252 3028
= 1384 137
imp 5253 5254
+ 1 4249
= 5256 13
= 4249 5
imp 5257 5258
all 5259
spec 46 436 829
spec 5260 122 5261
spec 5255 137 5262
= 3737 1
+ 1375 436
+ 5161 1384
= 5266 1
* 433 25
* 725 145
= 5269 1
= 5269 2035
refl 5268
law 5272
subst 5271 25 5 829 5273
subst 5270 434 4970 829 5274
= 1 5269
* 725 123
+ 5161 2035
= 5277 5278
* 1222 8
+ 2199 2078
= 5280 5281
all 5282
spec 74 433 829
spec 5283 17 5284
spec 5279 1 5285
subst 5276 5268 5265 5286 5273
subst 5267 5268 4970 5275 5287
= 3737 5252
= 1 5161
refl 1375
law 5291
subst 5290 1375 137 829 5292
refl 2180
law 5294
subst 5289 137 1375 5293 5295
subst 5264 5265 4970 5288 5296
mp 5251 5263 5297
mp 1745 5250 5298
intro 5299
mp 5249 829 5300
intro 5301
gen 5302
mp 117 829 5303
intro 5304
dne 5305
mp 1748 829 5306
intro 5307
mp 210 5245 5308
intro 5309
dne 5310
mp 1748 829 5311
intro 5312
gen 5313
mp 4969 829 5314
intro 5315
dne 5316
mp 908 829 5317
intro 5318
gen 5319
mp 397 829 5320
intro 5321
dne 5322
intro 5323
intro 5324
gen 5325
gen 5326
gen 5327
mp 411 4965 5328
intro 5329
mp 378 829 829
intro 5331
intro 5332
mp 380 829 5333
intro 5334
dne 5335
mp 249 829 829
intro 5337
intro 5338
mp 377 5336 5339
intro 5340
dne 5341
mp 249 829 5342
mp 380 829 3788
intro 5344
dne 5345
mp 368 829 5346
imp 372 368
imp 507 5348
all 5349
imp 5350 89
imp 1001 5351
imp 5352 89
imp 5353 89
imp 1122 5354
mp 5353 829 829
intro 5356
intro 5357
mp 5355 829 5358
intro 5359
dne 5360
mp 5350 829 829
intro 5362
intro 5363
mp 5352 5361 5364
intro 5365
dne 5366
spec 5349 1 5367
mp 372 5368 829
mp 368 5369 829
intro 5370
intro 5371
gen 5372
mp 384 5347 5373
intro 5374
mp 387 5343 5375
intro 5376
intro 5377
gen 5378
gen 5379
gen 5380
mp 394 5330 5381
intro 5382
+ 17 51
+ 5384 1
+ 5 51
= 5385 5386
imp 5387 89
all 5388
imp 5389 89
= 4991 18
imp 5391 89
all 5392
imp 5393 89
= 138 17
imp 5395 89
all 5396
imp 5397 89
imp 5394 5398
all 5399
spec 176 5 829
spec 5400 1 5401
spec 174 51 5402
= 179 5386
imp 5404 89
all 5405
imp 5406 89
= 5385 178
imp 5408 89
all 5409
imp 5410 89
+ 122 51
+ 5412 1
= 5413 272
imp 5414 89
all 5415
imp 5416 89
= 5413 5
imp 5418 89
all 5419
imp 5420 89
imp 1940 5421
imp 5417 5422
+ 1 51
+ 137 51
+ 5425 1
= 5426 17
imp 5427 89
all 5428
imp 5429 89
= 5426 5
imp 5431 89
all 5432
imp 5433 89
imp 118 5434
imp 5430 5435
all 5436
spec 135 5386 829
spec 5437 6 5438
spec 5423 5424 5439
= 5386 6
= 5384 1
imp 5442 5421
spec 120 5386 829
spec 5443 6 5444
+ 51 5
= 1 178
= 178 1
spec 2491 51 2492
= 1 5384
s 4010
+ 17 0
s 5452
= 5453 203
refl 5451
law 5455
subst 5454 4010 5 4012 5456
addS 5 0
law 5458
subst 5442 5451 6 5457 5459
refl 5386
law 5461
subst 5450 5386 6 5460 5462
subst 5448 5386 5446 5449 5463
refl 6
law 5465
subst 5447 6 5446 5464 5466
subst 5442 5446 6 5467 5449
mp 5441 5445 5468
mp 5411 5440 5469
= 7 5386
imp 5471 89
all 5472
imp 5473 89
imp 196 1940
imp 2913 5475
= 568 17
imp 5477 89
all 5478
imp 5479 89
imp 118 2846
imp 5480 5481
all 5482
spec 135 6 829
spec 5483 203 5484
spec 5476 5424 5485
mp 183 5486 829
= 203 5424
= 6 1
imp 5489 196
spec 120 203 829
spec 5490 5424 5491
= 1 5386
spec 15 1 829
spec 14 51 5494
refl 5424
law 5496
subst 5493 5424 260 5495 5497
= 5386 1
+ 1 0
s 5500
= 5451 203
add0 1
law 5503
refl 5501
law 5505
subst 5502 5500 1 5504 5506
addS 1 0
law 5508
subst 5499 5501 203 5507 5509
subst 5493 5424 203 5510 5497
subst 5489 5424 260 5495 5511
subst 5489 260 5424 5498 5512
mp 5488 5492 5513
mp 5474 5487 5514
mp 5407 5470 5515
mp 5390 5403 5516
intro 5517
gen 5518
gen 5519
mp 364 5383 5520
intro 5521
imp 328 89
all 5523
imp 5524 89
imp 2411 89
all 5526
imp 5527 89
spec 5526 1 829
imp 541 2411
imp 608 2443
all 5531
imp 2539 2470
all 5533
all 5534
spec 332 122 829
spec 5535 17 5536
spec 5532 5 5537
spec 5530 1 5538
mp 299 5539 829
mp 328 5529 5540
intro 5541
mp 5528 829 5542
intro 5543
gen 5544
mp 301 829 5545
intro 5546
dne 5547
mp 5525 829 5548
intro 5549
gen 5550
mp 304 3519 5551
intro 5552
dne 5553
mp 359 829 5554
intro 5555
= 5 5
imp 201 5557
+ 59 17
= 5559 17
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 196 5564
imp 5565 89
imp 264 5566
imp 5567 89
imp 5558 5568
imp 5569 89
spec 357 5 829
intro 1497
mp 5558 829 5572
mp 5567 5573 3586
intro 5574
mp 5570 5571 5575
intro 5576
mp 359 829 5577
intro 5578
mp 202 5556 5579
intro 5580
dne 5581
gen 5582
gen 5583
mp 361 5522 5584
intro 5585
mp 311 829 3623
mp 294 829 3614
spec 319 5 829
mp 298 829 2554
intro 5590
dne 5591
mp 296 5589 5592
intro 5593
mp 321 5588 5594
intro 5595
intro 5596
mp 325 5587 5597
intro 5598
intro 5599
gen 5600
gen 5601
gen 5602
gen 5603
mp 333 5586 5604
intro 5605
spec 265 1 829
mp 264 5607 829
imp 2314 89
all 5609
imp 5610 89
imp 2327 89
all 5612
imp 5613 89
subst 335 5 203 829 1497
= 7 178
imp 5616 89
all 5617
imp 5618 89
+ 2929 5
= 5620 137
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
all 5628
spec 289 1 829
spec 288 17 5630
+ 2941 1
= 5632 433
imp 5633 89
imp 1920 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 7 569
imp 5643 89
all 5644
imp 5645 89
+ 574 1
= 5647 725
imp 5648 89
imp 5646 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
spec 5655 1 829
= 179 272
imp 5659 89
all 5660
imp 5661 89
imp 5662 5622
imp 5663 89
spec 5637 5 829
mp 5662 829 829
mp 5621 5666 829
intro 5667
mp 5664 5665 5668
intro 5669
mp 5639 5658 5670
intro 5671
mp 5657 829 5672
intro 5673
gen 5674
mp 5623 829 5675
intro 5676
dne 5677
intro 5678
mp 5624 829 829
intro 5680
intro 5681
mp 5626 829 5682
intro 5683
dne 5684
mp 5624 5679 5685
intro 5686
mp 5619 829 829
intro 5688
intro 5689
mp 5626 829 5690
intro 5691
dne 5692
mp 5619 5687 5693
intro 5694
mp 5627 5695 829
mp 5642 829 5696
intro 5697
gen 5698
mp 5629 5631 5699
intro 5700
dne 5701
subst 5614 203 5 5615 5702
mp 5611 829 5703
intro 5704
gen 5705
mp 206 5608 5706
intro 5707
dne 5708
intro 5709
gen 5710
gen 5711
mp 308 5606 5712
intro 5713
= 278 178
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 276 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 288 5724
all 5725
= 5620 0
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5619 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
ind 288
+ 58 0
= 5738 0
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 270 5743
imp 5744 89
spec 5734 0 829
spec 270 1 829
mp 270 829 5747
* 203 0
+ 5749 0
= 5750 0
spec 5740 0 829
* 6 0
+ 5753 0
= 5754 1
mul0 203
law 5756
add0 5749
law 5758
subst 5755 5749 0 5757 5759
mp 5751 5752 5760
intro 5761
mp 5742 5748 5762
intro 5763
mp 5745 5746 5764
intro 5765
mp 5736 5737 5766
+ 577 5
= 5768 272
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 1920 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
mp 282 829 829
intro 5779
intro 5780
mp 284 829 5781
intro 5782
dne 5783
* 569 1
+ 5785 5
= 5786 567
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5646 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
= 6 272
imp 5797 89
s 178
+ 5799 1
= 5800 567
imp 5801 89
all 5802
imp 5803 89
+ 577 178
= 5805 272
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
spec 5794 6 829
= 179 567
imp 5814 89
all 5815
imp 5816 89
imp 5448 89
s 272
+ 5819 1
= 5820 5
imp 5821 89
all 5822
imp 5823 89
imp 5818 5824
imp 1940 5825
spec 220 6 829
spec 5826 272 5827
mp 5817 5828 829
mp 5798 5829 829
mp 5804 829 5830
+ 277 6
= 5832 178
spec 5807 1 829
+ 574 178
= 5835 1
s 278
+ 574 17
s 5838
= 5839 203
refl 5837
law 5841
subst 5840 278 17 829 5842
addS 277 5
law 5844
subst 5836 5837 178 5843 5845
mp 5833 5834 5846
intro 5847
mp 5809 5831 5848
intro 5849
mp 5812 5813 5850
intro 5851
mp 5796 829 5852
intro 5853
+ 577 0
= 5855 272
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 2842 5860
imp 5861 89
spec 5794 0 829
spec 270 122 829
mp 2842 829 5864
* 272 203
+ 5866 0
= 5867 178
spec 5857 203 829
+ 3361 0
= 5870 1
+ 277 272
= 3204 1
+ 64 1
+ 64 178
= 5874 5875
= 1 567
subst 5447 6 272 829 5466
refl 272
law 5879
subst 5877 272 6 5878 5880
+ 58 6
refl 5882
law 5883
subst 5876 6 272 5881 5884
subst 5873 5832 178 5846 5885
mulS 272 1
law 5887
add0 5866
law 5889
subst 5871 5866 5872 5888 5890
subst 5871 5872 178 5886 5891
mp 5868 5869 5892
intro 5893
mp 5859 5865 5894
intro 5895
mp 5862 5863 5896
intro 5897
mp 5796 829 5898
intro 5899
mp 5798 5854 5900
intro 5901
dne 5902
mp 5796 829 5903
intro 5904
gen 5905
mp 281 5784 5906
intro 5907
dne 5908
intro 5909
mp 276 829 829
intro 5911
intro 5912
mp 284 829 5913
intro 5914
dne 5915
mp 276 5910 5916
mp 5778 829 5917
intro 5918
gen 5919
mp 287 829 5920
intro 5921
dne 5922
intro 5923
gen 5924
mp 5726 5767 5925
gen 5926
mp 290 5714 5927
intro 5928
gen 3610
mp 271 5929 5930
intro 5931
spec 208 1 829
mp 202 5933 3584
intro 5934
gen 5935
mp 266 5932 5936
intro 5937
mp 102 829 1504
spec 92 1 829
mp 92 829 5940
intro 829
intro 5942
gen 5943
mp 252 5941 5944
intro 5945
mp 255 5939 5946
intro 5947
gen 5948
mp 259 5938 5949
intro 5950
spec 224 1 829
spec 223 0 5952
mp 243 5953 829
mp 112 5954 3513
intro 5955
gen 5956
mp 245 5951 5957
intro 5958
imp 127 89
= 231 230
= 123 137
imp 5962 89
all 5963
imp 5964 89
= 230 1531
imp 5966 1996
imp 5965 5967
= 1531 231
imp 5969 609
imp 5398 5970
all 5971
spec 236 5 829
spec 5972 17 5973
spec 5968 1 5974
imp 1930 89
imp 5976 1903
spec 216 17 829
spec 5977 5 5978
mp 5960 5979 829
mp 687 5975 5980
* 122 6
= 1 5982
refl 230
law 5984
subst 5983 230 231 829 5985
mp 5961 5981 5986
subst 335 5 17 5987 1497
mp 37 829 5988
intro 5989
= 1531 230
= 122 17
imp 5991 5992
imp 142 5993
* 137 203
= 5995 231
imp 5996 2646
imp 5011 5997
all 5998
spec 236 17 829
spec 5999 5 6000
spec 5994 1 6001
mp 127 6002 829
mp 232 6003 829
mp 37 829 6004
intro 6005
mp 5960 5990 6006
intro 6007
dne 6008
intro 6009
gen 6010
gen 6011
gen 6012
mp 240 5959 6013
intro 6014
* 1 6
= 6016 0
= 137 138
+ 137 0
= 1 6019
refl 2358
law 6021
subst 6020 2358 122 2360 6022
subst 6018 0 1 3582 6023
subst 5105 123 17 829 6024
intro 6025
= 5874 0
+ 985 1
= 6028 0
imp 6029 201
spec 228 64 829
spec 6030 1 6031
+ 985 5
= 6033 1
* 5 178
= 1 6035
mulS 1 5
law 6037
refl 6016
law 6039
subst 6036 6016 5874 6038 6040
subst 6034 6016 0 829 6041
mp 6027 6032 6042
mp 201 6026 6043
intro 6044
+ 5982 6016
+ 5982 0
= 6046 6047
+ 1 6035
= 6049 5500
= 6035 0
imp 6050 6051
* 17 272
+ 1 6053
= 6054 13
= 6053 5
imp 6055 6056
all 6057
spec 46 6016 829
spec 6058 0 6059
spec 6052 5982 6060
* 137 178
+ 6062 6035
= 6063 1
* 123 6
* 4858 178
= 6066 1
* 17 6
* 122 178
= 6069 1
+ 6062 0
= 1 6071
add0 5982
law 6073
refl 6047
law 6075
subst 6072 6047 5982 6074 6076
= 1 6062
refl 5982
law 6079
subst 6078 5982 6068 829 6080
subst 6070 5982 6047 6077 6081
* 1 178
= 6066 6083
refl 6065
law 6085
subst 6084 123 17 829 6086
subst 6067 6068 6047 6082 6087
+ 1261 122
+ 64 6089
+ 1 6090
= 1 6066
* 4510 5446
+ 5 137
+ 51 17
* 6094 6095
= 6096 1
+ 1 64
+ 6098 6089
+ 5 985
+ 6100 1
+ 5 6028
= 6101 6102
spec 23 1 829
spec 22 64 6104
spec 6103 6089 6105
* 1 5446
* 122 5446
+ 6107 6108
* 5 6095
* 137 6095
+ 6110 6111
= 6112 1
+ 6098 6108
+ 6100 6111
= 6115 6101
= 6111 1
+ 122 1261
spec 4094 1261 4095
* 122 51
+ 6120 158
+ 1053 156
= 6122 1
+ 122 158
+ 137 156
= 6125 138
refl 6124
law 6127
subst 6126 158 1261 1581 6128
+ 1 156
= 6122 6130
spec 53 122 829
refl 6121
law 6133
subst 6131 6120 122 6132 6134
subst 6123 6124 6118 6129 6135
* 137 260
+ 1053 469
= 6137 6138
* 433 8
+ 434 436
= 6140 6141
all 6142
spec 74 122 829
spec 6143 51 6144
spec 6139 5 6145
subst 6117 6121 6118 6136 6146
subst 6117 6118 6089 6119 6147
refl 6114
law 6149
subst 6116 6108 6089 6148 6150
+ 1 6111
= 6112 6152
= 6110 1
+ 52 64
* 5 51
+ 6156 985
+ 1 985
= 6157 6158
spec 53 1 829
refl 6155
law 6161
subst 6159 52 1 6160 6162
* 5 260
+ 6156 59
= 6164 6165
spec 74 1 829
spec 73 51 6167
spec 6166 5 6168
subst 6154 6155 6098 6163 6169
refl 6109
law 6171
subst 6153 6107 6098 6170 6172
subst 6113 6114 6099 6151 6173
* 6094 1
+ 59 469
= 6175 6176
spec 80 1 829
spec 79 122 6178
spec 6177 5446 6179
subst 6097 6109 6099 6174 6180
subst 6097 6099 6091 6106 6181
* 4510 6
* 6094 178
= 6184 6175
refl 6183
law 6186
subst 6185 6 5446 5464 6187
spec 4094 1 4095
subst 6084 123 4510 6189 6086
subst 6067 6183 6093 6188 6190
subst 6067 6093 6091 6182 6191
subst 6092 6065 6091 6192 6086
+ 6089 6098
+ 744 137
+ 6195 6100
= 6196 1
+ 64 122
+ 1 6198
+ 1261 6199
+ 985 137
+ 5 6201
+ 744 6202
= 6203 1
+ 1261 6198
+ 1 6205
+ 744 6201
+ 5 6207
= 6208 8
+ 744 6028
+ 744 1
+ 985 6211
= 6210 6212
+ 1217 8
+ 1217 1
+ 5 6215
= 6214 6216
all 6217
spec 34 1261 829
spec 6218 64 6219
spec 6213 122 6220
refl 6206
law 6222
subst 6209 6205 6090 6221 6223
+ 744 8
+ 5 6211
= 6225 6226
spec 6218 1 6219
spec 6227 6198 6228
subst 6204 6206 6091 6224 6229
+ 122 6098
+ 1261 6231
+ 137 6100
+ 744 6233
= 6234 6211
= 6233 1
+ 122 64
+ 1 6237
+ 137 985
+ 5 6239
= 6240 8
spec 4094 64 4095
refl 6238
law 6243
subst 6241 6237 6198 6242 6244
+ 137 8
+ 5 138
= 6246 6247
+ 433 8
+ 5 2891
= 6249 6250
all 6251
spec 34 122 829
spec 6252 1 6253
spec 6248 64 6254
subst 6236 6238 6199 6245 6255
refl 6232
law 6257
subst 6235 6231 6199 6256 6258
+ 6195 1
+ 744 138
= 6260 6261
+ 1217 5
+ 6263 1
= 6264 6214
all 6265
spec 23 1261 829
spec 6266 122 6267
spec 6262 6098 6268
subst 6197 6232 6200 6259 6269
subst 6197 6200 6091 6230 6270
+ 6089 6016
+ 6195 6035
= 6273 6260
= 6035 1
= 6035 59
subst 6276 6 5446 5464 6040
subst 6275 6107 6098 6170 6277
refl 6272
law 6279
subst 6274 6016 6098 6278 6280
= 6063 6049
= 6062 1
= 6062 469
subst 6284 6 5446 5464 6080
subst 6283 6108 6089 6148 6285
refl 6046
law 6287
subst 6282 5982 6089 6286 6288
subst 6064 6272 6194 6281 6289
subst 6064 6194 6091 6271 6290
subst 6064 6091 6065 6193 6291
subst 6064 6065 6047 6088 6292
mp 6048 6061 6293
mp 6017 6045 6294
mp 5992 829 6295
intro 6296
gen 6297
mp 126 829 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
gen 6305
mp 237 6015 6306
intro 6307
+ 5 203
= 6309 0
= 203 0
imp 6310 6311
imp 227 6312
all 6313
= 5500 0
imp 6315 3560
ind 227
mp 6316 6317 3576
= 9 0
nz 8
law 6320
s 18
= 6322 1
+ 17 6
= 1 6324
addS 5 1
law 6326
refl 6309
law 6328
subst 6325 6309 9 6327 6329
subst 6323 6309 0 829 6330
mp 6319 6321 6331
intro 6332
dne 6333
intro 6334
intro 6335
gen 6336
mp 6314 6318 6337
gen 6338
mp 229 6308 6339
intro 6340
= 179 17
imp 6342 89
all 6343
imp 6344 89
spec 191 5 829
spec 5483 1 5484
spec 1942 5 6347
imp 611 1940
imp 131 6349
spec 220 5 829
spec 6350 1 6351
mp 118 6352 829
mp 197 6353 829
mp 196 6348 6354
mp 214 6355 829
mp 6345 6346 6356
intro 6357
dne 6358
intro 6359
intro 6360
gen 6361
gen 6362
mp 225 6341 6363
intro 6364
mp 202 5933 829
= 568 122
imp 6367 89
all 6368
imp 6369 89
spec 6368 1 829
+ 567 5
= 6372 1
= 1 143
refl 145
law 6375
subst 6374 145 17 829 6376
subst 310 17 145 6377 3618
= 6372 138
+ 51 4510
+ 122 203
+ 137 6
= 1 6382
= 6382 1
+ 122 260
+ 137 5446
= 6386 1
+ 51 123
+ 51 4858
= 6389 260
refl 6388
law 6391
subst 6390 123 4510 6189 6392
+ 137 260
+ 51 138
= 6394 6395
spec 6252 51 6253
spec 6396 1 6397
subst 6387 6388 6380 6393 6398
= 6382 138
refl 6381
law 6401
subst 6400 203 260 5512 6402
subst 6384 6385 6380 6399 6403
subst 6383 6381 6380 6404 6402
+ 51 122
+ 6406 1
+ 51 137
+ 6408 5
= 6409 1
+ 6408 1
= 6411 6395
+ 5446 1
+ 51 8
= 6413 6414
all 6415
spec 23 51 829
spec 6416 122 6417
spec 6412 1 6418
subst 6410 6388 6380 6393 6419
= 6372 13
= 567 1
spec 4094 51 4095
= 1 5425
= 5425 1
s 2358
s 6019
= 6427 203
refl 6426
law 6429
subst 6428 2358 122 2360 6430
addS 122 0
law 6432
subst 6425 6426 272 6431 6433
refl 5412
law 6435
subst 6424 5412 272 6434 6436
subst 6422 5412 6406 6423 6437
refl 589
law 6439
subst 6421 272 6406 6438 6440
subst 6373 6407 6380 6420 6441
subst 6373 6380 6381 6405 6442
subst 6379 203 5 5615 6443
subst 6373 145 17 6378 6444
mp 1933 6371 6445
intro 6446
mp 6370 829 6447
intro 6448
gen 6449
mp 206 6366 6450
intro 6451
dne 6452
mp 1936 829 6453
intro 6454
= 122 123
= 1 2358
add0 17
law 6458
refl 5452
law 6460
subst 6457 5452 17 6459 6461
subst 6456 0 1 3582 6462
subst 2620 25 5 829 6463
mp 37 829 6464
intro 6465
dne 6466
mp 1936 829 6467
intro 6468
mp 202 6455 6469
intro 6470
dne 6471
mp 1936 829 6472
intro 6473
gen 6474
mp 117 829 6475
intro 6476
dne 6477
intro 6478
intro 6479
gen 6480
gen 6481
mp 221 6365 6482
intro 6483
imp 196 89
= 8 178
imp 6486 89
all 6487
imp 6488 89
imp 6485 6489
all 6490
imp 216 6491
all 6492
imp 112 89
imp 6494 243
all 6495
ind 216
mp 112 829 3513
intro 6498
dne 6499
intro 6500
gen 6501
mp 6496 6497 6502
= 8 567
imp 6504 89
all 6505
imp 6506 89
spec 185 1 829
spec 184 17 6508
spec 5977 1 829
imp 1930 2874
spec 185 17 829
spec 6511 1 6512
mp 131 6513 829
subst 2846 203 5 5615 6514
mp 1936 829 6515
intro 6516
mp 3474 6510 6517
mp 3478 6509 6518
subst 6507 203 5 5615 6519
mp 1831 829 6520
intro 6521
gen 6522
mp 206 6366 6523
intro 6524
dne 6525
mp 6489 829 6526
intro 6527
= 8 272
imp 6529 89
all 6530
imp 6531 89
spec 112 6 829
subst 6532 0 1 3582 6533
mp 6489 829 6534
intro 6535
mp 202 6528 6536
intro 6537
dne 6538
intro 6539
gen 6540
intro 6541
gen 6542
mp 6493 6503 6543
mp 217 6484 6544
intro 6545
imp 6311 89
= 6 203
imp 6548 89
all 6549
imp 6550 89
imp 6547 6551
imp 208 6552
all 6553
imp 3560 89
= 0 203
imp 6556 89
all 6557
imp 6558 89
imp 6555 6559
ind 208
mp 3560 829 1968
intro 6562
dne 6563
intro 6564
mp 6560 6561 6565
= 203 203
spec 6549 1 829
refl 203
law 6569
mp 6567 6568 6570
intro 6571
intro 6572
intro 6573
gen 6574
mp 6554 6566 6575
mp 209 6546 6576
intro 6577
mp 196 6348 829
spec 120 1 829
spec 119 5 6580
subst 335 5 1 829 1497
mp 1878 6581 6582
mp 214 6579 6583
mp 6345 6346 6584
intro 6585
intro 6586
gen 6587
gen 6588
mp 200 6578 6589
intro 6590
nz 1
law 6592
= 6309 4010
+ 1 6
= 6595 5500
= 6 0
imp 6596 6597
+ 1 178
= 6599 13
= 178 5
imp 6600 6601
all 6602
spec 46 203 829
spec 6603 0 6604
spec 6598 5 6605
= 6324 1
+ 178 5
= 6608 1
= 1 5452
refl 4010
law 6611
subst 6610 4010 5 4012 6612
subst 6609 5 4010 6613 829
+ 51 13
= 1 6608
+ 6095 5
= 6617 1
+ 51 18
= 6619 260
refl 6414
law 6621
subst 6620 8 13 4956 6622
+ 6095 1
+ 51 25
= 6624 6625
spec 6416 5 6417
spec 6626 1 6627
subst 6618 6414 6615 6623 6628
= 6608 13
refl 7
law 6631
subst 6630 6 5446 5464 6632
subst 6609 6413 6615 6629 6633
subst 6616 7 6615 6634 6632
+ 5 260
+ 17 5446
= 6637 1
+ 17 260
= 6639 6625
+ 122 8
+ 5 123
= 6641 6642
all 6643
spec 34 5 829
spec 6644 51 6645
spec 6640 1 6646
subst 6638 6414 6615 6623 6647
= 6324 25
subst 6649 203 260 5512 6329
subst 6607 6636 6615 6648 6650
subst 6607 6615 7 6635 6651
subst 6607 7 4010 6614 6652
mp 6594 6606 6653
mp 6311 6593 6654
mp 89 829 6655
intro 6656
gen 6657
mp 189 829 6658
intro 6659
dne 6660
intro 6661
gen 6662
mp 192 6591 6663
intro 6664
spec 2911 1 829
+ 272 5
= 6667 203
= 1 145
refl 25
law 6670
subst 6669 25 5 829 6671
subst 335 5 25 6672 1497
= 6667 1
+ 51 42
s 25
s 145
= 1 6677
= 6677 1
+ 42 51
+ 4475 51
= 6681 1
+ 1 6095
= 6636 6414
spec 34 1 829
spec 33 51 6685
spec 6684 17 6686
+ 1 5384
+ 5 5412
= 6689 8
spec 4511 51 4512
refl 6688
law 6692
subst 6690 5384 6095 6691 6693
+ 4475 1
= 6695 6642
spec 22 17 6104
spec 6696 51 6697
subst 6682 6688 6683 6694 6698
subst 6682 6683 6675 6687 6699
s 42
= 1 6681
+ 42 0
s 6703
+ 4475 0
s 6705
= 6706 203
add0 42
law 6708
refl 6704
law 6710
subst 6707 6703 42 6709 6711
addS 42 0
law 6713
subst 6682 6704 6701 6712 6714
refl 6680
law 6716
subst 6702 6680 6701 6715 6717
= 6677 203
refl 6676
law 6720
subst 6719 25 42 4513 6721
subst 6679 6701 6680 6718 6722
subst 6679 6680 6675 6700 6723
subst 6678 6676 6675 6724 6721
+ 6406 5
= 6726 1
+ 51 145
= 6728 260
refl 6625
law 6730
subst 6729 25 42 4513 6731
= 6407 6388
spec 6416 17 6417
spec 6733 1 6734
subst 6727 6625 6675 6732 6735
= 6667 13
= 272 1
= 1 5412
= 5412 1
= 6426 203
refl 5453
law 6742
subst 6741 5452 17 6459 6743
addS 17 0
law 6745
subst 6740 5453 178 6744 6746
refl 5384
law 6748
subst 6739 5384 178 6747 6749
subst 6738 5384 6095 6691 6750
refl 179
law 6752
subst 6737 178 6095 6751 6753
subst 6674 6624 6675 6736 6754
subst 6674 6675 6676 6725 6755
subst 6668 25 5 6673 6756
mp 180 6666 6757
intro 6758
mp 2913 829 6759
intro 6760
gen 6761
mp 117 829 6762
intro 6763
dne 6764
intro 6765
gen 6766
gen 6767
mp 186 6665 6768
intro 6769
spec 140 1 829
+ 123 5
= 6772 18
= 4991 123
= 4858 122
imp 6774 6775
+ 433 17
+ 6777 1
= 6778 8
= 6777 5
imp 6779 6780
all 6781
spec 40 123 829
spec 6782 17 6783
spec 6776 5 6784
+ 4858 17
= 6786 1
+ 1 4475
+ 143 5
= 1 6789
= 6789 1
+ 4777 5
= 6792 1
+ 5 4510
spec 6644 1 6645
spec 32 122 6795
+ 17 4858
= 6797 25
refl 6642
law 6799
subst 6798 123 4510 6189 6800
+ 4777 1
+ 17 138
= 6802 6803
= 169 6641
all 6805
spec 23 5 829
spec 6806 122 6807
spec 6804 1 6808
subst 6793 6642 6794 6801 6809
subst 6793 6794 6788 6796 6810
= 6789 13
refl 169
law 6813
subst 6812 145 4475 4802 6814
subst 6791 6695 6788 6811 6815
subst 6790 169 6788 6816 6814
+ 4510 5
+ 6094 17
= 6819 1
+ 1 145
+ 5 143
= 6822 8
refl 6821
law 6824
subst 6823 145 4475 4802 6825
+ 6094 1
= 6827 6247
spec 22 122 6104
spec 6828 5 6829
subst 6820 6821 6788 6826 6830
= 6786 42
refl 6772
law 6833
subst 6832 123 4510 6189 6834
subst 6787 6818 6788 6831 6835
subst 6787 6788 169 6817 6836
subst 6787 169 18 829 6837
mp 6773 6785 6838
mp 124 6771 6839
intro 6840
mp 142 829 6841
intro 6842
gen 6843
mp 172 829 6844
intro 6845
dne 6846
intro 6847
gen 6848
gen 6849
gen 6850
mp 177 6770 6851
intro 6852
+ 1535 1
= 6854 156
imp 6855 89
all 6856
imp 6857 89
* 725 137
+ 6859 1
= 6860 1535
imp 6861 89
all 6862
imp 6863 89
+ 1261 469
+ 1535 6865
= 6866 156
spec 6862 6865 829
+ 744 64
+ 6859 6869
= 6870 986
+ 725 17
= 1 6872
refl 5002
law 6874
subst 6873 5002 137 829 6875
subst 2431 137 5002 6876 3042
* 6872 5
+ 744 6878
+ 6859 6879
* 6872 1
= 6880 6881
= 1 4858
refl 123
law 6884
subst 6883 123 17 829 6885
subst 310 17 123 6886 3618
= 6880 1
+ 1261 1217
+ 1552 6889
+ 64 6890
* 5002 123
* 6872 4858
= 1 6893
= 6893 1
+ 5 433
* 6896 4510
+ 17 725
* 6898 6094
= 6899 1
+ 64 1261
+ 1552 1217
+ 6901 6902
+ 985 744
+ 4226 1228
+ 6904 6905
= 6906 1
+ 1261 6902
+ 64 6908
+ 744 6905
+ 985 6910
= 6911 6028
+ 4226 1
+ 744 6913
+ 4226 6211
= 6914 6915
spec 6218 1552 6219
spec 6916 1217 6917
refl 6909
law 6919
subst 6912 6908 6890 6918 6920
+ 6904 1
= 6922 6212
+ 749 5
+ 6924 1
+ 749 8
= 6925 6926
all 6927
spec 23 64 829
spec 6928 1261 6929
spec 6923 6902 6930
subst 6907 6909 6891 6921 6931
* 5 4510
* 433 4510
+ 6933 6934
* 17 6094
* 725 6094
+ 6936 6937
= 6938 1
+ 6901 6934
+ 6904 6937
= 6941 6922
= 6937 1
+ 436 1535
+ 1384 6859
= 6945 1
+ 1552 1535
+ 4226 6859
= 6948 6913
= 2035 4112
spec 66 433 829
spec 6950 122 6951
refl 6947
law 6953
subst 6949 1535 1217 6952 6954
+ 1 6859
= 6945 6956
spec 6950 1 6951
refl 6944
law 6959
subst 6957 436 1552 6958 6960
subst 6946 6947 6902 6955 6961
* 725 8
+ 1384 2035
= 6963 6964
spec 5283 1 5284
spec 6965 122 6966
subst 6943 6944 6902 6962 6967
refl 6940
law 6969
subst 6942 6934 6902 6968 6970
+ 1 6937
= 6938 6972
= 6936 1
+ 59 1261
+ 69 744
+ 1 744
= 6976 6977
refl 6975
law 6979
subst 6978 59 64 901 6980
* 122 8
+ 158 316
= 6982 6983
all 6984
spec 74 5 829
spec 6985 1 6986
spec 72 122 6987
subst 6974 6975 6901 6981 6988
refl 6935
law 6990
subst 6973 6933 6901 6989 6991
subst 6939 6940 6903 6971 6992
* 6898 1
+ 70 2035
= 6994 6995
* 145 1
+ 316 59
= 6997 6998
all 6999
spec 80 5 829
spec 7000 433 7001
spec 6996 4510 7002
subst 6900 6935 6903 6993 7003
subst 6900 6903 6891 6932 7004
* 6896 123
* 6898 4858
= 7007 6994
refl 7006
law 7009
subst 7008 123 4510 6189 7010
* 1 4858
= 6893 7012
spec 4582 5 4583
refl 6892
law 7015
subst 7013 5002 6896 7014 7016
subst 6895 7006 6897 7011 7017
subst 6895 6897 6891 7005 7018
subst 6894 6892 6891 7019 7016
+ 1552 1261
+ 64 7021
+ 1217 7022
+ 4226 744
+ 985 7024
+ 1228 7025
= 7026 1
+ 1217 7021
+ 64 7028
+ 1228 7024
+ 985 7030
= 7031 6028
= 7030 1
+ 1217 1261
+ 1552 7034
+ 1228 744
+ 4226 7036
= 7037 6913
+ 1228 1
+ 1 1228
= 7039 7040
spec 15 1217 829
spec 7041 1261 7042
refl 7035
law 7044
subst 7038 7034 6889 7043 7045
+ 1228 6913
+ 4226 7039
= 7047 7048
+ 1333 8
+ 1333 1
+ 5 7051
= 7050 7052
all 7053
spec 34 1217 829
spec 7054 1552 7055
spec 7049 1261 7056
subst 7033 7035 6890 7046 7057
refl 7029
law 7059
subst 7032 7028 6890 7058 7060
+ 1228 6028
+ 985 7039
= 7062 7063
spec 7054 64 7055
spec 7064 7021 7065
subst 7027 7029 6891 7061 7066
* 5002 1
+ 1261 7068
+ 1217 7069
+ 1228 6879
= 7071 7039
= 6879 1
+ 64 1552
+ 1261 7074
+ 985 4226
+ 744 7076
= 7077 1
+ 1261 1552
+ 64 7079
+ 744 4226
+ 985 7081
= 7082 6028
= 6211 6977
spec 15 1261 829
spec 7084 1552 7085
refl 7080
law 7087
subst 7083 7079 7021 7086 7088
spec 6213 1552 6220
subst 7078 7080 7022 7089 7090
= 6879 6211
= 6878 1
* 6896 1
* 6898 5
= 7095 1
+ 59 436
+ 69 1384
= 7098 1
+ 64 436
+ 985 1384
= 7101 6028
refl 7100
law 7103
subst 7102 436 1552 6958 7104
= 7098 5252
refl 7097
law 7107
subst 7106 59 64 901 7108
subst 7099 7100 7074 7105 7109
spec 6996 1 7002
subst 7096 7097 7074 7110 7111
= 6878 64
refl 7068
law 7114
subst 7113 5002 6896 7014 7115
subst 7093 7094 7074 7112 7116
refl 7069
law 7118
subst 7092 7068 7074 7117 7119
subst 7073 7075 7022 7091 7120
refl 7070
law 7122
subst 7072 7069 7022 7121 7123
+ 1 6879
= 6880 7125
+ 1535 7069
refl 7127
law 7128
subst 7126 1535 1217 6952 7129
subst 6888 7070 7023 7124 7130
subst 6888 7023 6891 7067 7131
subst 6888 6891 6892 7020 7132
subst 6882 123 17 6887 7133
subst 6871 5002 137 6877 7134
mp 6867 6868 7135
intro 7136
mp 6864 829 7137
intro 7138
gen 7139
mp 126 829 7140
intro 7141
dne 7142
mp 6858 829 7143
intro 7144
gen 7145
mp 141 829 7146
intro 7147
dne 7148
intro 7149
intro 7150
gen 7151
gen 7152
gen 7153
gen 7154
mp 168 6853 7155
intro 7156
+ 433 122
+ 7158 1
= 7159 143
imp 7160 89
all 7161
imp 7162 89
+ 725 137
+ 7164 1
= 7165 7158
imp 7166 89
all 7167
imp 7168 89
+ 7158 8
= 7170 143
spec 7167 8 829
+ 7164 18
= 7173 4510
+ 6872 1
= 7173 7175
= 7173 1
+ 122 433
+ 5 7178
+ 1 7179
+ 5002 123
+ 6872 4858
= 1 7182
= 7182 1
+ 6896 4510
+ 6898 6094
= 7186 1
+ 1 7178
+ 5 7188
spec 32 7178 6795
+ 433 4510
+ 5 7191
+ 725 6094
+ 17 7193
= 7194 25
= 7193 1
+ 1 7158
+ 5 7164
= 7198 8
spec 4582 122 4583
refl 7197
law 7201
subst 7199 7158 7178 7200 7202
+ 1222 8
+ 5 4711
= 7204 7205
all 7206
spec 34 433 829
spec 7207 1 7208
spec 4466 122 7209
subst 7196 7197 7188 7203 7210
refl 7192
law 7212
subst 7195 7191 7188 7211 7213
+ 6898 1
+ 17 2896
= 7215 7216
spec 6806 433 6807
spec 7217 4510 7218
subst 7187 7192 7189 7214 7219
subst 7187 7189 7180 7190 7220
+ 6896 123
+ 6898 4858
= 7223 7215
refl 7222
law 7225
subst 7224 123 4510 6189 7226
+ 1 4858
= 7182 7228
refl 7181
law 7230
subst 7229 5002 6896 7014 7231
subst 7184 7222 7185 7227 7232
subst 7184 7185 7180 7221 7233
subst 7183 7181 7180 7234 7231
+ 7178 13
+ 137 725
+ 7237 4934
= 7238 1
+ 1 6896
+ 122 7240
+ 5 6898
+ 137 7242
= 7243 1
+ 122 6896
+ 1 7245
+ 137 6898
+ 5 7247
= 7248 8
+ 137 25
= 7250 6803
spec 6252 5 6253
spec 7251 433 7252
refl 7246
law 7254
subst 7249 7245 7179 7253 7255
spec 6248 6896 6254
subst 7244 7246 7180 7256 7257
+ 433 13
+ 122 7259
+ 725 4934
+ 137 7261
= 7262 138
= 7261 1
+ 1 5002
+ 5 6872
= 7266 8
refl 7265
law 7268
subst 7267 5002 6896 7014 7269
spec 4466 5 7209
subst 7264 7265 7240 7270 7271
refl 7260
law 7273
subst 7263 7259 7240 7272 7274
+ 7237 1
+ 137 2896
= 7276 7277
= 5003 6249
all 7279
spec 23 122 829
spec 7280 433 7281
spec 7278 13 7282
subst 7239 7260 7241 7275 7283
subst 7239 7241 7180 7258 7284
+ 7178 8
+ 7237 18
= 7287 7276
refl 7286
law 7289
subst 7288 8 13 4956 7290
+ 1 18
= 7173 7292
refl 7170
law 7294
subst 7293 7158 7178 7200 7295
subst 7177 7286 7236 7291 7296
subst 7177 7236 7180 7285 7297
subst 7177 7180 7181 7235 7298
subst 7176 123 17 6887 7299
subst 7174 5002 137 6877 7300
mp 7171 7172 7301
intro 7302
mp 7169 829 7303
intro 7304
gen 7305
mp 126 829 7306
intro 7307
dne 7308
mp 7163 829 7309
intro 7310
gen 7311
mp 141 829 7312
intro 7313
dne 7314
intro 7315
intro 7316
gen 7317
gen 7318
gen 7319
gen 7320
mp 155 7157 7321
intro 7322
= 6246 17
spec 2893 8 829
+ 433 18
= 7326 1
= 7326 13
= 1 6777
refl 4858
law 7330
subst 7329 4858 122 829 7331
refl 122
law 7333
subst 854 122 4858 7332 7334
+ 1 6094
+ 6777 5
= 1 7337
= 7337 1
+ 17 433
+ 7340 5
= 7341 1
+ 5 3028
spec 32 137 6795
+ 17 5002
= 7345 25
spec 4218 1 4219
refl 6247
law 7348
subst 7346 138 3028 7347 7349
+ 7340 1
+ 17 2891
= 7351 7352
spec 6806 137 6807
spec 7353 1 7354
subst 7342 6247 7343 7350 7355
subst 7342 7343 7336 7344 7356
= 7337 13
spec 4218 5 4219
refl 4991
law 7360
subst 7358 4858 6094 7359 7361
subst 7339 6827 7336 7357 7362
subst 7338 4991 7336 7363 7361
+ 137 13
+ 433 4934
= 7366 1
+ 5 6777
= 7368 8
refl 7228
law 7370
subst 7369 4858 6094 7359 7371
spec 4467 1 4468
spec 6251 5 7373
subst 7367 7228 7336 7372 7374
= 7326 2891
refl 6246
law 7377
subst 7376 8 13 4956 7378
subst 7327 7365 7336 7375 7379
subst 7327 7336 4991 7364 7380
subst 7328 4858 122 7335 7381
subst 7327 123 17 6887 7382
mp 7324 7325 7383
intro 7384
mp 2895 829 7385
intro 7386
gen 7387
mp 126 829 7388
intro 7389
dne 7390
mp 5398 829 7391
intro 7392
gen 7393
mp 126 829 7394
intro 7395
dne 7396
intro 7397
intro 7398
gen 7399
gen 7400
gen 7401
mp 136 7323 7402
intro 7403
= 4010 1
spec 116 0 829
= 5452 1
subst 7407 5 1 829 4012
mp 7405 7406 7408
intro 7409
intro 7410
gen 7411
gen 7412
mp 121 7404 7413
intro 7414
spec 110 1 829
mp 3 7416 2569
intro 7417
gen 7418
mp 113 7415 7419
intro 7420
= 5500 1
spec 105 0 829
mp 7422 7423 5504
intro 7424
gen 7425
mp 108 7421 7426
intro 7427
* 1 0
= 7429 0
spec 100 0 829
mul0 1
law 7432
mp 7430 7431 7433
intro 7434
gen 7435
mp 103 7428 7436
intro 7437
spec 95 1 829
spec 56 1 829
mp 56 7439 7440
intro 7441
gen 7442
mp 98 7438 7443
intro 7444
spec 90 51 829
mp 53 7446 6160
intro 7447
gen 7448
mp 93 7445 7449
intro 7450
* 69 203
* 17 231
= 7452 7453
imp 84 7454
all 7455
* 59 0
* 5 7429
= 7457 7458
ind 84
* 69 0
= 7461 1
= 2347 70
= 1 3562
refl 7429
law 7465
subst 7464 7429 0 7433 7466
refl 3562
law 7468
subst 7463 0 7429 7467 7469
= 1 2347
mul0 5
law 7472
subst 7471 3562 0 7473 7469
subst 1959 3562 7458 7470 7474
mul0 59
law 7476
subst 7462 0 7458 7475 7477
mp 7459 7460 7478
* 536 6
= 7480 1
+ 82 69
* 536 5
+ 7483 536
= 7484 1
+ 83 69
* 122 69
+ 7487 536
= 7488 1
+ 59 5
* 17 7490
+ 69 17
* 122 7492
= 7493 316
= 1 6068
mulS 5 1
law 7496
refl 231
law 7498
subst 7495 231 7490 7497 7499
refl 7491
law 7501
subst 7494 7490 231 7500 7502
= 1 7493
* 122 295
+ 7487 316
= 7505 7506
* 137 8
+ 467 469
= 7508 7509
all 7510
spec 74 17 829
spec 7511 59 7512
spec 7507 5 7513
subst 7504 7491 7486 7514 7502
subst 7489 7491 7453 7503 7515
+ 1 536
= 7484 7517
refl 7482
law 7519
subst 7518 82 83 829 7520
subst 7485 7486 7453 7516 7521
mulS 69 1
law 7523
subst 7481 7482 7453 7522 7524
intro 7525
gen 7526
mp 7456 7479 7527
gen 7528
gen 7529
mp 87 7451 7530
intro 7531
* 4966 5
= 7533 1
* 1 18
* 5 4966
= 7536 1
+ 898 64
+ 1261 985
= 7539 1
+ 70 64
+ 158 985
= 7542 2307
spec 66 1 829
spec 65 5 7544
refl 7541
law 7546
subst 7543 64 59 7545 7547
= 7539 6158
spec 65 17 7544
refl 7538
law 7551
subst 7549 898 70 7550 7552
subst 7540 7541 77 7548 7553
* 5 123
+ 1261 59
= 7555 7556
spec 73 17 6167
spec 7557 5 7558
subst 7537 7538 77 7554 7559
* 4966 1
* 1 4966
= 7561 7562
spec 66 18 829
spec 7563 1 7564
subst 7534 7535 77 7560 7565
gen 7566
gen 7567
gen 7568
mp 81 7532 7569
intro 7570
* 17 6309
+ 69 230
= 7572 7573
imp 72 7574
all 7575
* 5 5500
+ 59 3562
= 7577 7578
ind 72
* 17 4010
= 7581 1
= 69 1
+ 59 0
+ 69 0
= 7585 295
refl 7584
law 7587
subst 7586 0 3562 7474 7588
= 1 7585
add0 59
law 7591
subst 7590 7584 59 7592 7588
subst 7583 7584 7578 7589 7593
= 7581 70
refl 7577
law 7596
subst 7595 5500 1 5504 7597
subst 7582 59 7578 7594 7598
mp 7579 7580 7599
* 122 6324
= 7601 1
* 17 9
* 122 6322
= 7604 1
+ 68 17
* 122 18
+ 7607 122
= 7608 1
+ 71 17
+ 536 158
+ 7611 122
= 7612 1
+ 70 17
+ 69 7614
+ 158 122
+ 536 7616
= 7617 537
mulS 17 1
law 7619
subst 5983 230 7614 7620 5985
refl 7615
law 7622
subst 7618 7614 230 7621 7623
+ 7611 1
+ 536 2307
= 7625 7626
+ 2627 1
+ 594 8
= 7628 7629
all 7630
spec 23 69 829
spec 7631 70 7632
spec 7627 17 7633
subst 7613 7615 7573 7624 7634
= 7608 4510
refl 7606
law 7637
subst 7636 68 71 829 7638
subst 7609 7610 7573 7635 7639
mulS 17 8
law 7641
subst 7605 7606 7573 7640 7642
= 7601 316
refl 7572
law 7645
subst 7644 6309 9 6327 7646
subst 7602 7603 7573 7643 7647
intro 7648
gen 7649
mp 7576 7600 7650
gen 7651
gen 7652
mp 75 7571 7653
intro 7654
* 203 5
= 231 7656
imp 65 7657
all 7658
= 7429 48
ind 65
= 3562 1
= 1 2572
spec 49 1 829
refl 48
law 7665
subst 7663 48 0 7664 7666
subst 7662 0 48 7667 7433
mp 7660 7661 7668
= 6068 1
= 7492 1
+ 64 5
* 6 17
= 1 7673
spec 62 1 829
spec 61 5 7675
refl 7656
law 7677
subst 7674 7656 7672 7676 7678
= 7492 42
refl 7490
law 7681
subst 7680 59 64 829 7682
subst 7671 7672 7656 7679 7683
subst 7670 7490 7656 7684 7497
intro 7685
gen 7686
mp 7659 7669 7687
gen 7688
mp 67 7655 7689
intro 7690
* 6 203
+ 231 203
= 7692 7693
imp 61 7694
all 7695
+ 7429 0
= 5749 7697
ind 61
= 5753 1
+ 3562 0
= 1 7701
add0 7429
law 7703
refl 7697
law 7705
subst 7702 7697 7429 7704 7706
subst 1959 7429 7697 7707 7467
subst 7700 0 7697 7708 5757
mp 7698 7699 7709
* 178 6
= 7711 1
+ 2926 178
= 7713 1
+ 60 6
+ 69 5
+ 7716 178
= 7717 1
+ 60 5
s 7719
+ 7716 17
s 7721
= 7722 1
+ 7490 1
s 7724
+ 7492 5
s 7726
= 7727 1
+ 7490 203
+ 7492 6
= 7730 6595
refl 7729
law 7732
subst 7731 7490 231 7500 7733
= 1 7730
addS 7490 1
law 7736
subst 7735 7729 7725 7737 7733
subst 7728 7729 7693 7734 7738
= 7722 203
+ 7716 1
+ 295 5
= 7741 7742
+ 2560 1
+ 537 5
= 7744 7745
all 7746
spec 29 59 829
spec 7747 1 7748
spec 7743 5 7749
refl 7720
law 7751
subst 7740 7719 7724 7750 7752
subst 7723 7725 7693 7739 7753
addS 60 5
law 7755
subst 7718 7720 7693 7754 7756
= 7713 6599
subst 7758 58 60 829 5884
subst 7714 7715 7693 7757 7759
mulS 6 1
law 7761
subst 7712 5882 7693 7760 7762
intro 7763
gen 7764
mp 7696 7710 7765
gen 7766
mp 63 7691 7767
intro 7768
* 51 203
= 7770 203
imp 56 7771
all 7772
* 51 0
= 7774 0
ind 56
mul0 51
law 7777
mp 7775 7776 7778
* 51 6
= 7780 1
+ 55 51
* 51 5
+ 7783 51
= 7784 1
+ 55 0
s 7786
+ 7783 0
s 7788
= 7789 1
s 55
s 7783
= 7792 203
refl 7791
law 7794
subst 7793 55 1 829 7795
= 7789 203
add0 55
law 7798
refl 7787
law 7800
subst 7797 7786 55 7799 7801
subst 7790 7791 203 7796 7802
addS 55 0
law 7804
subst 7785 7787 203 7803 7805
mulS 51 1
law 7807
subst 7781 7782 203 7806 7808
intro 7809
gen 7810
mp 7773 7779 7811
mp 57 7769 7812
intro 7813
= 6156 1
+ 7429 1
+ 3562 5
= 7817 1
= 7817 13
refl 7816
law 7820
subst 7819 7429 0 7433 7821
subst 7818 2 1 2569 7822
mulS 1 0
law 7824
subst 7815 7816 1 7823 7825
gen 7826
mp 54 7814 7827
intro 7828
* 0 203
= 7830 0
imp 49 7831
all 7832
* 0 0
= 7834 0
ind 49
mul0 0
law 7837
mp 7835 7836 7838
* 0 6
= 7840 1
+ 48 0
+ 2572 0
= 7843 1
add0 48
law 7845
subst 7844 48 0 829 7846
mulS 0 1
law 7848
subst 7841 7842 0 7847 7849
intro 7850
gen 7851
mp 7833 7839 7852
mp 50 7829 7853
intro 7854
= 123 25
imp 7856 5992
= 138 8
imp 7858 2646
all 7859
spec 40 17 829
spec 7860 5 7861
spec 7857 1 7862
= 145 1
= 4475 1
spec 14 5 5494
subst 7865 13 8 7866 829
subst 7864 42 8 7867 4513
mp 36 7863 7868
intro 7869
gen 7870
gen 7871
gen 7872
mp 47 7855 7873
intro 7874
+ 17 203
= 7876 6309
imp 7877 37
imp 38 7878
all 7879
= 4010 5500
imp 7881 114
ind 38
subst 7407 5500 1 5504 829
subst 610 4010 1 7884 6613
intro 7885
mp 7882 7883 7886
= 6676 9
inj 25 8
law 7889
+ 122 6
= 7891 1
subst 7892 6309 9 6327 829
= 1 7891
addS 17 1
law 7895
refl 7876
law 7897
subst 7894 7876 6676 7896 7898
subst 6679 7876 9 7893 7899
mp 7888 7890 7900
mp 36 829 7901
intro 7902
intro 7903
gen 7904
mp 7880 7887 7905
gen 7906
gen 7907
mp 41 7875 7908
intro 7909
+ 122 18
= 7911 1
+ 4966 5
= 7913 1
+ 4934 1
+ 5057 1
+ 17 123
= 7916 7917
spec 6806 17 6807
spec 7918 1 7919
= 7913 13
spec 4511 5 4512
refl 19
law 7923
subst 7921 18 4934 7922 7924
subst 7914 7915 31 7920 7925
= 1 7913
+ 4966 1
+ 122 25
= 7928 7929
= 4991 6246
all 7931
spec 23 17 829
spec 7932 5 7933
spec 7930 1 7934
subst 7927 19 20 7935 7924
subst 7912 19 31 7926 7936
gen 7937
gen 7938
gen 7939
mp 35 7910 7940
intro 7941
+ 17 13
+ 145 17
= 1 7944
spec 7932 1 7933
spec 6805 5 7946
refl 26
law 7948
subst 7945 26 7943 7947 7949
= 7911 123
refl 20
law 7952
subst 7951 8 13 4956 7953
subst 7912 7943 26 7950 7954
subst 7914 20 26 7955 7935
gen 7956
gen 7957
gen 7958
mp 30 7942 7959
intro 7960
+ 18 203
+ 17 6309
= 7962 7963
imp 21 7964
all 7965
+ 8 0
+ 5 5500
= 7967 7968
ind 21
+ 18 0
= 7971 1
= 18 25
= 1 4010
refl 5500
law 7975
subst 7974 5500 1 5504 7976
refl 8
law 7978
subst 7973 1 5500 7977 7979
add0 8
law 7981
subst 7972 8 7968 7980 7982
mp 7969 7970 7983
+ 4966 6
= 7985 1
s 19
s 7913
= 7988 1
s 20
s 7911
= 7991 1
+ 17 9
+ 122 6322
= 7994 123
refl 7993
law 7996
subst 7995 9 6309 6330 7997
= 1 7994
addS 17 8
law 8000
subst 7999 7993 7990 8001 7997
subst 7992 7993 7963 7998 8002
= 7988 203
refl 7987
law 8005
subst 8004 19 20 829 8006
subst 7989 7990 7963 8003 8007
addS 18 1
law 8009
subst 7986 7987 7963 8008 8010
intro 8011
gen 8012
mp 7966 7984 8013
gen 8014
gen 8015
mp 24 7961 8016
intro 8017
+ 203 5
= 6309 8019
imp 14 8020
all 8021
= 5500 2
ind 14
= 1 4992
refl 2
law 8026
subst 8025 2 1 2569 8027
subst 7405 1 2 8028 5504
mp 8023 8024 8029
s 13
+ 6 17
= 1 8032
spec 11 1 829
spec 10 5 8034
refl 8019
law 8036
subst 8033 8019 8031 8035 8037
= 6322 203
refl 9
law 8040
subst 8039 8 13 829 8041
subst 6323 8031 8019 8038 8042
subst 6607 9 8019 8043 6327
intro 8044
gen 8045
mp 8022 8030 8046
gen 8047
mp 16 8018 8048
intro 8049
+ 6 203
s 6309
= 8051 8052
imp 10 8053
all 8054
+ 203 0
= 8056 5501
ind 10
+ 6 0
= 8059 1
subst 6548 1 5500 7977 6570
add0 203
law 8062
subst 8060 203 5501 8061 8063
mp 8057 8058 8064
+ 178 6
= 8066 1
s 7
s 6608
= 8069 1
s 9
s 6322
= 8072 203
refl 8071
law 8074
subst 8073 9 6309 6330 8075
= 8069 203
refl 8068
law 8078
subst 8077 7 9 829 8079
subst 8070 8071 8052 8076 8080
addS 6 1
law 8082
subst 8067 8068 8052 8081 8083
intro 8084
gen 8085
mp 8055 8065 8086
gen 8087
mp 12 8050 8088
intro 8089
+ 0 203
= 8091 203
imp 3 8092
all 8093
+ 0 0
= 8095 0
ind 3
add0 0
law 8098
mp 8096 8097 8099
+ 0 6
= 8101 1
s 2
s 4992
= 8104 203
refl 8103
law 8106
subst 8105 2 1 829 8107
addS 0 1
law 8109
subst 8102 8103 203 8108 8110
intro 8111
gen 8112
mp 8094 8100 8113
mp 4 8090 8114"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 13 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2))))))))) :=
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
