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


namespace Replay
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
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
* 5 3
= 42 11
imp 43 7
all 44
imp 45 7
= 11 3
imp 46 47
imp 47 46
imp 49 7
imp 48 50
imp 51 7
imp 41 52
imp 26 53
all 54
all 55"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 70 5
imp 133 89
all 134
imp 135 89
imp 94 136
imp 136 94
hyp
= 5 51
imp 140 89
= 59 17
imp 142 89
all 143
imp 144 89
= 1 51
imp 146 89
= 1 5
imp 147 148
imp 145 149
s 51
+ 151 1
= 152 5
imp 153 89
all 154
imp 155 89
all 150
imp 157 89
imp 156 158
mp 157 139 139
intro 160
intro 161
mp 159 139 162
intro 163
dne 164
spec 150 5 165
mp 136 166 139
= 51 5
= 152 17
imp 169 89
all 170
imp 171 89
= 51 1
imp 173 89
imp 156 174
spec 131 51 139
spec 175 5 176
= 59 102
imp 178 89
all 179
imp 180 89
= 1 17
imp 147 182
imp 181 183
all 184
imp 185 89
imp 172 186
mp 172 139 139
intro 188
intro 189
mp 187 139 190
intro 191
dne 192
mp 172 177 193
refl 5
law 195
subst 182 5 51 139 196
mp 168 194 197
intro 198
mp 141 167 199
intro 200
mp 138 139 201
* 102 1
= 203 5
imp 204 89
all 205
imp 206 89
spec 92 5 139
subst 207 5 1 139 208
intro 209
mp 137 202 210
intro 211
intro 212
intro 213
gen 214
gen 215
intro 216
= 124 17
imp 218 89
all 219
imp 220 89
spec 121 5 139
= 8 17
imp 223 89
all 224
imp 225 89
s 102
+ 227 1
= 228 17
imp 229 89
all 230
imp 231 89
= 228 5
imp 233 89
all 234
imp 235 89
imp 98 236
imp 232 237
v n4
s 239
+ 240 1
= 241 17
imp 242 89
all 243
imp 244 89
= 241 5
imp 246 89
all 247
imp 248 89
imp 98 249
imp 245 250
all 251
spec 115 6 139
spec 252 1 253
spec 238 5 254
mp 128 255 139
spec 100 1 139
spec 99 5 257
subst 182 5 1 139 196
mp 148 258 259
mp 226 256 260
mp 221 222 261
intro 262
intro 263
gen 264
gen 265
mp 132 217 266
intro 267
s 1
= 269 0
nz 1
law 271
+ 5 269
+ 5 0
= 273 274
+ 1 6
+ 1 0
= 276 277
= 6 0
imp 278 279
+ 1 123
= 281 13
= 123 5
imp 282 283
all 284
spec 46 269 139
spec 285 0 286
spec 280 5 287
+ 17 6
= 289 1
+ 123 5
= 291 1
+ 17 0
= 1 293
add0 5
law 295
refl 274
law 297
subst 294 274 5 296 298
subst 292 5 274 299 139
+ 51 13
= 1 291
+ 51 5
+ 303 1
+ 51 17
+ 305 5
= 306 1
+ 51 8
+ 51 18
+ 51 1
= 309 310
= 25 42
spec 15 5 139
spec 312 1 313
refl 308
law 315
subst 311 8 13 314 316
+ 305 1
+ 51 25
= 318 319
= 304 308
all 321
spec 23 51 139
spec 322 5 323
spec 320 1 324
subst 307 308 301 317 325
= 291 13
= 123 1
+ 5 51
spec 312 51 313
+ 17 51
= 1 331
= 331 1
s 274
s 293
= 335 269
refl 334
law 337
subst 336 274 5 296 338
addS 5 0
law 340
subst 333 334 6 339 341
refl 329
law 343
subst 332 329 6 342 344
subst 328 329 303 330 345
refl 7
law 347
subst 327 6 303 346 348
subst 292 304 301 326 349
subst 302 7 301 350 348
+ 5 310
+ 17 303
= 353 1
+ 17 310
= 355 319
+ 102 8
+ 5 103
= 357 358
all 359
spec 34 5 139
spec 360 51 361
spec 356 1 362
subst 354 308 301 317 363
= 289 25
= 6 1
+ 1 51
spec 15 1 139
spec 14 51 368
= 1 329
= 329 1
s 277
= 334 269
add0 1
law 374
refl 372
law 376
subst 373 277 1 375 377
addS 1 0
law 379
subst 371 372 269 378 380
refl 367
law 382
subst 370 367 269 381 383
subst 366 367 310 369 384
refl 273
law 386
subst 365 269 310 385 387
subst 290 352 301 364 388
subst 290 301 7 351 389
subst 290 7 274 300 390
mp 275 288 391
mp 270 272 392
mp 89 139 393
intro 394
gen 395
mp 119 139 396
intro 397
dne 398
intro 399
gen 400
mp 122 268 401
intro 402
+ 239 1
= 404 17
imp 405 89
all 406
imp 407 89
v n5
+ 409 1
= 410 102
imp 411 89
all 412
imp 413 89
+ 239 8
= 415 17
spec 412 8 139
+ 409 18
= 418 1
= 1 102
+ 239 5
= 1 421
refl 103
law 423
subst 422 103 17 139 424
refl 17
law 426
subst 420 17 103 425 427
= 418 13
= 1 239
+ 409 17
= 1 431
refl 421
law 433
subst 432 421 102 139 434
refl 102
law 436
subst 430 102 421 435 437
+ 5 239
+ 1 439
+ 421 1
+ 431 5
= 1 442
= 442 1
+ 439 1
+ 17 409
+ 446 5
= 447 1
+ 1 239
+ 5 449
spec 360 1 361
spec 32 239 451
+ 5 404
+ 409 5
+ 17 454
= 455 25
+ 1 409
= 410 457
spec 15 239 139
spec 458 1 459
refl 453
law 461
subst 456 404 449 460 462
+ 446 1
+ 17 410
= 464 465
+ 102 5
+ 467 1
= 468 357
all 469
spec 23 5 139
spec 470 239 471
spec 466 1 472
subst 448 453 450 463 473
subst 448 450 440 452 474
= 442 13
spec 458 5 459
refl 441
law 478
subst 476 421 439 477 479
subst 444 445 440 475 480
subst 443 441 440 481 479
+ 239 13
+ 5 17
+ 409 484
= 485 1
+ 1 421
+ 5 431
= 488 8
refl 487
law 490
subst 489 421 439 477 491
+ 409 8
+ 5 410
= 493 494
v n6
+ 496 8
+ 496 1
+ 5 498
= 497 499
all 500
spec 34 239 139
spec 501 1 502
spec 495 5 503
subst 486 487 440 492 504
= 418 410
refl 415
law 507
subst 506 8 13 314 508
subst 419 483 440 505 509
subst 419 440 441 482 510
subst 429 421 102 438 511
subst 419 103 17 428 512
mp 416 417 513
intro 514
mp 414 139 515
intro 516
gen 517
mp 106 139 518
intro 519
dne 520
mp 408 139 521
intro 522
gen 523
mp 106 139 524
intro 525
dne 526
intro 527
intro 528
gen 529
gen 530
gen 531
mp 116 403 532
intro 533
= 274 1
spec 96 0 139
= 293 1
subst 537 5 1 139 296
mp 535 536 538
intro 539
intro 540
gen 541
gen 542
mp 101 534 543
intro 544
spec 90 51 139
spec 53 1 139
mp 53 546 547
intro 548
gen 549
mp 93 545 550
intro 551
* 69 269
* 5 269
* 17 554
= 553 555
imp 84 556
all 557
* 59 0
* 1 0
* 5 560
= 559 561
ind 84
* 69 0
= 564 1
= 0 1
* 5 0
* 17 0
= 568 70
= 1 567
mul0 1
law 571
refl 560
law 573
subst 570 560 0 572 574
refl 567
law 576
subst 569 0 560 575 577
= 1 568
mul0 5
law 580
subst 579 567 0 581 577
subst 566 567 561 578 582
mul0 59
law 584
subst 565 0 561 583 585
mp 562 563 586
* 102 17
* 588 6
= 589 1
+ 82 69
* 588 5
+ 592 588
= 593 1
+ 83 69
* 102 69
+ 596 588
= 597 1
+ 59 5
* 17 599
+ 69 17
* 102 601
= 602 203
* 17 6
= 1 604
mulS 5 1
law 606
refl 554
law 608
subst 605 554 599 607 609
refl 600
law 611
subst 603 599 554 610 612
= 1 602
+ 69 1
* 102 615
+ 596 203
= 616 617
* 239 8
* 239 5
* 239 1
+ 620 621
= 619 622
all 623
spec 74 17 139
spec 624 59 625
spec 618 5 626
subst 614 600 595 627 612
subst 598 600 555 613 628
+ 1 588
= 593 630
refl 591
law 632
subst 631 82 83 139 633
subst 594 595 555 629 634
mulS 69 1
law 636
subst 590 591 555 635 637
intro 638
gen 639
mp 558 587 640
gen 641
gen 642
mp 87 552 643
intro 644
+ 102 17
* 646 5
= 647 1
* 1 18
* 5 646
= 650 1
* 1 17
+ 652 64
* 5 102
* 5 17
+ 654 655
= 656 1
+ 70 64
* 102 5
+ 659 655
+ 659 1
= 660 661
spec 66 1 139
spec 65 5 663
refl 658
law 665
subst 662 64 59 664 666
+ 1 655
= 656 668
spec 65 17 663
refl 653
law 671
subst 669 652 70 670 672
subst 657 658 77 667 673
* 5 103
+ 654 59
= 675 676
spec 74 1 139
spec 73 17 678
spec 677 5 679
subst 651 653 77 674 680
* 646 1
* 1 646
= 682 683
spec 66 18 139
spec 684 1 685
subst 648 649 77 681 686
gen 687
gen 688
gen 689
mp 81 645 690
intro 691
* 17 273
* 17 269
+ 69 694
= 693 695
imp 72 696
all 697
* 5 277
+ 59 567
= 699 700
ind 72
* 17 274
= 703 1
= 69 1
+ 59 0
+ 69 0
= 707 615
refl 706
law 709
subst 708 0 567 582 710
= 1 707
add0 59
law 713
subst 712 706 59 714 710
subst 705 706 700 711 715
= 703 70
refl 699
law 718
subst 717 277 1 375 719
subst 704 59 700 716 720
mp 701 702 721
* 102 289
= 723 1
* 17 9
s 18
* 102 726
= 727 1
+ 68 17
* 102 18
+ 730 102
= 731 1
+ 71 17
+ 588 659
+ 734 102
= 735 1
+ 70 17
+ 69 737
+ 659 102
+ 588 739
+ 588 1
= 740 741
* 102 6
= 1 743
mulS 17 1
law 745
refl 694
law 747
subst 744 694 737 746 748
refl 738
law 750
subst 742 737 694 749 751
+ 734 1
+ 588 661
= 753 754
* 239 102
+ 756 5
+ 757 1
+ 756 8
= 758 759
all 760
spec 23 69 139
spec 761 70 762
spec 755 17 763
subst 736 738 695 752 764
+ 1 102
= 731 766
refl 729
law 768
subst 767 68 71 139 769
subst 732 733 695 765 770
mulS 17 8
law 772
subst 728 729 695 771 773
= 723 203
addS 5 1
law 776
refl 693
law 778
subst 775 273 9 777 779
subst 724 725 695 774 780
intro 781
gen 782
mp 698 722 783
gen 784
gen 785
mp 75 692 786
intro 787
* 269 5
= 554 789
imp 65 790
all 791
= 560 48
ind 65
= 567 1
* 0 5
= 1 796
spec 49 1 139
refl 48
law 799
subst 797 48 0 798 800
subst 795 0 48 801 572
mp 793 794 802
= 604 1
= 601 1
+ 64 5
* 6 17
= 1 807
spec 62 1 139
spec 61 5 809
refl 789
law 811
subst 808 789 806 810 812
= 601 42
refl 599
law 815
subst 814 59 64 139 816
subst 805 806 789 813 817
subst 804 599 789 818 607
intro 819
gen 820
mp 792 803 821
gen 822
mp 67 788 823
intro 824
* 6 269
+ 554 269
= 826 827
imp 61 828
all 829
* 269 0
+ 560 0
= 831 832
ind 61
* 6 0
= 835 1
+ 567 0
= 1 837
add0 560
law 839
refl 832
law 841
subst 838 832 560 840 842
subst 566 560 832 843 575
mul0 269
law 845
subst 836 0 832 844 846
mp 833 834 847
* 123 6
= 849 1
+ 58 6
* 123 5
+ 852 123
= 853 1
+ 60 6
+ 69 5
+ 856 123
= 857 1
+ 60 5
s 859
+ 856 17
s 861
= 862 1
+ 599 1
s 864
+ 601 5
s 866
= 867 1
+ 599 269
+ 601 6
= 870 276
refl 869
law 872
subst 871 599 554 610 873
= 1 870
addS 599 1
law 876
subst 875 869 865 877 873
subst 868 869 827 874 878
= 862 269
+ 856 1
+ 615 5
= 881 882
+ 588 5
+ 884 1
+ 741 5
= 885 886
all 887
spec 29 59 139
spec 888 1 889
spec 883 5 890
refl 860
law 892
subst 880 859 864 891 893
subst 863 865 827 879 894
addS 60 5
law 896
subst 858 860 827 895 897
= 853 281
refl 851
law 900
subst 899 58 60 139 901
subst 854 855 827 898 902
mulS 6 1
law 904
subst 850 851 827 903 905
intro 906
gen 907
mp 830 848 908
gen 909
mp 63 825 910
intro 911
* 51 269
= 913 269
imp 56 914
all 915
* 51 0
= 917 0
ind 56
mul0 51
law 920
mp 918 919 921
* 51 6
= 923 1
+ 55 51
* 51 5
+ 926 51
= 927 1
+ 55 0
s 929
+ 926 0
s 931
= 932 1
s 55
s 926
= 935 269
refl 934
law 937
subst 936 55 1 139 938
= 932 269
add0 55
law 941
refl 930
law 943
subst 940 929 55 942 944
subst 933 934 269 939 945
addS 55 0
law 947
subst 928 930 269 946 948
mulS 51 1
law 950
subst 924 925 269 949 951
intro 952
gen 953
mp 916 922 954
mp 57 912 955
intro 956
* 5 51
= 958 1
+ 560 1
+ 567 5
= 961 1
spec 3 1 139
= 961 13
refl 960
law 965
subst 964 560 0 572 966
subst 962 2 1 963 967
mulS 1 0
law 969
subst 959 960 1 968 970
gen 971
mp 54 957 972
intro 973
* 0 269
= 975 0
imp 49 976
all 977
* 0 0
= 979 0
ind 49
mul0 0
law 982
mp 980 981 983
* 0 6
= 985 1
+ 48 0
+ 796 0
= 988 1
add0 48
law 990
subst 989 48 0 139 991
mulS 0 1
law 993
subst 986 987 0 992 994
intro 995
gen 996
mp 978 984 997
mp 50 974 998
intro 999
= 103 25
= 102 17
imp 1001 1002
= 404 8
= 239 5
imp 1004 1005
all 1006
spec 40 17 139
spec 1007 5 1008
spec 1003 1 1009
= 467 1
+ 5 102
= 1012 1
spec 14 5 368
subst 1013 13 8 1014 139
= 103 766
spec 15 17 139
spec 1016 1 1017
subst 1011 42 8 1015 1018
mp 36 1010 1019
intro 1020
gen 1021
gen 1022
gen 1023
mp 47 1000 1024
intro 1025
+ 17 269
= 1027 273
imp 1028 37
imp 38 1029
all 1030
= 274 277
imp 1032 94
ind 38
= 17 1
subst 537 277 1 375 139
subst 1035 274 1 1036 299
intro 1037
mp 1033 1034 1038
s 25
= 1040 9
inj 25 8
law 1042
s 467
= 1044 1
+ 102 6
= 1046 1
subst 1047 273 9 777 139
= 1 1046
addS 17 1
law 1050
refl 1027
law 1052
subst 1049 1027 1040 1051 1053
subst 1045 1027 9 1048 1054
mp 1041 1043 1055
mp 36 139 1056
intro 1057
intro 1058
gen 1059
mp 1031 1039 1060
gen 1061
gen 1062
mp 41 1026 1063
intro 1064
+ 102 18
= 1066 1
+ 646 5
= 1068 1
+ 484 1
+ 17 102
+ 1071 1
+ 17 103
= 1072 1073
spec 470 17 471
spec 1074 1 1075
= 1068 13
spec 1016 5 1017
refl 19
law 1079
subst 1077 18 484 1078 1080
subst 1069 1070 31 1076 1081
= 1 1068
+ 646 1
+ 102 25
= 1084 1085
= 441 415
all 1087
spec 23 17 139
spec 1088 5 1089
spec 1086 1 1090
subst 1083 19 20 1091 1080
subst 1067 19 31 1082 1092
gen 1093
gen 1094
gen 1095
mp 35 1065 1096
intro 1097
+ 17 13
+ 467 17
= 1 1100
spec 1088 1 1089
spec 469 5 1102
refl 26
law 1104
subst 1101 26 1099 1103 1105
= 1066 103
refl 20
law 1108
subst 1107 8 13 314 1109
subst 1067 1099 26 1106 1110
subst 1069 20 26 1111 1091
gen 1112
gen 1113
gen 1114
mp 30 1098 1115
intro 1116
+ 18 269
+ 17 273
= 1118 1119
imp 21 1120
all 1121
+ 8 0
+ 5 277
= 1123 1124
ind 21
+ 18 0
= 1127 1
= 18 25
= 1 274
refl 277
law 1131
subst 1130 277 1 375 1132
refl 8
law 1134
subst 1129 1 277 1133 1135
add0 8
law 1137
subst 1128 8 1124 1136 1138
mp 1125 1126 1139
+ 646 6
= 1141 1
s 19
s 1068
= 1144 1
s 20
s 1066
= 1147 1
+ 17 9
+ 102 726
= 1150 103
= 1 289
subst 1152 273 9 777 387
refl 1149
law 1154
subst 1151 9 273 1153 1155
= 1 1150
addS 17 8
law 1158
subst 1157 1149 1146 1159 1155
subst 1148 1149 1119 1156 1160
= 1144 269
refl 1143
law 1163
subst 1162 19 20 139 1164
subst 1145 1146 1119 1161 1165
addS 18 1
law 1167
subst 1142 1143 1119 1166 1168
intro 1169
gen 1170
mp 1122 1140 1171
gen 1172
gen 1173
mp 24 1117 1174
intro 1175
+ 269 5
= 273 1177
imp 14 1178
all 1179
= 277 2
ind 14
+ 0 5
= 1 1183
refl 2
law 1185
subst 1184 2 1 963 1186
subst 535 1 2 1187 375
mp 1181 1182 1188
= 726 1
s 13
+ 6 17
= 1 1192
spec 11 1 139
spec 10 5 1194
refl 1177
law 1196
subst 1193 1177 1191 1195 1197
= 726 269
refl 9
law 1200
subst 1199 8 13 139 1201
subst 1190 1191 1177 1198 1202
subst 290 9 1177 1203 777
intro 1204
gen 1205
mp 1180 1189 1206
gen 1207
mp 16 1176 1208
intro 1209
+ 6 269
s 273
= 1211 1212
imp 10 1213
all 1214
+ 269 0
= 1216 372
ind 10
+ 6 0
= 1219 1
= 6 269
refl 269
law 1222
subst 1221 1 277 1133 1223
add0 269
law 1225
subst 1220 269 372 1224 1226
mp 1217 1218 1227
+ 123 6
= 1229 1
s 7
s 291
= 1232 1
s 9
s 726
= 1235 269
refl 1234
law 1237
subst 1236 9 273 1153 1238
= 1232 269
refl 1231
law 1241
subst 1240 7 9 139 1242
subst 1233 1234 1212 1239 1243
addS 6 1
law 1245
subst 1230 1231 1212 1244 1246
intro 1247
gen 1248
mp 1215 1228 1249
gen 1250
mp 12 1210 1251
intro 1252
+ 0 269
= 1254 269
imp 3 1255
all 1256
+ 0 0
= 1258 0
ind 3
add0 0
law 1261
mp 1259 1260 1262
+ 0 6
= 1264 1
s 2
s 1183
= 1267 269
refl 1266
law 1269
subst 1268 2 1 139 1270
addS 0 1
law 1272
subst 1265 1266 269 1271 1273
intro 1274
gen 1275
mp 1257 1263 1276
mp 4 1253 1277"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1)))))))) :=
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
