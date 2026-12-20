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
= 3 2
imp 26 7
* 2 3
+ 28 1
= 5 29
imp 30 7
all 31
imp 32 7
imp 27 33
imp 25 34
all 35"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
* 0 0
+ 869 1
= 870 0
imp 871 83
all 872
imp 873 83
* 51 51
= 215 875
imp 876 83
all 877
imp 878 83
imp 879 83
imp 874 880
imp 881 83
imp 185 83
imp 883 203
all 884
all 885
* 5 5
s 887
+ 888 1
* 6 6
= 889 890
imp 891 83
all 892
imp 893 83
all 894
+ 887 1
= 896 887
imp 897 83
all 898
imp 899 83
imp 894 83
imp 900 901
imp 902 83
all 903
= 896 17
imp 905 83
all 906
imp 907 83
= 168 890
imp 909 83
all 910
imp 911 83
imp 912 83
imp 908 913
imp 914 83
= 896 227
imp 916 83
all 917
imp 918 83
s 227
+ 920 1
= 921 890
imp 922 83
all 923
imp 924 83
imp 925 83
imp 919 926
imp 927 83
imp 928 83
all 929
imp 930 83
imp 915 931
all 932
all 933
imp 915 83
all 935
imp 936 83
all 937
= 5 51
imp 939 83
+ 353 1
= 941 5
imp 942 83
all 943
imp 944 83
= 59 17
imp 946 83
all 947
imp 948 83
imp 378 83
imp 950 355
imp 949 951
all 952
imp 953 83
imp 945 954
imp 955 83
imp 956 83
imp 186 957
imp 940 958
imp 438 959
all 960
all 961
= 941 17
imp 963 83
all 964
imp 965 83
imp 185 957
imp 966 967
imp 438 968
all 969
all 970
= 470 111
imp 972 83
all 973
imp 974 83
s 145
+ 976 1
= 977 147
imp 978 83
all 979
imp 980 83
imp 107 981
imp 297 982
imp 975 983
all 984
all 985
all 986
all 987
= 7 887
imp 989 83
all 990
imp 991 83
imp 945 992
all 993
imp 915 332
imp 966 995
all 996
all 997
all 995
imp 945 999
all 1000
imp 355 83
imp 1002 83
imp 950 1003
imp 1004 83
imp 1005 83
imp 949 1006
imp 1007 83
imp 1008 83
all 1009
imp 1010 83
imp 957 1011
imp 945 1012
all 1013
= 48 5
imp 1015 83
all 1016
imp 1017 83
imp 1018 190
all 1019
imp 265 83
imp 191 1021
imp 438 1022
all 1023
all 1024
imp 332 83
imp 945 1026
imp 1027 83
imp 1028 83
imp 949 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 957 1034
imp 945 1035
all 1036
* 17 17
+ 1038 1
= 1039 111
imp 1040 83
all 1041
imp 1042 83
= 896 111
imp 1044 83
all 1045
imp 1046 83
= 492 890
imp 1048 83
all 1049
imp 1050 83
imp 1051 83
imp 1047 1052
imp 1053 83
imp 1054 107
imp 1043 1055
all 1056
all 1057
all 1058
all 1055
imp 949 83
imp 1060 1061
imp 945 1062
all 1063
imp 1064 83
imp 945 1065
imp 1066 83
imp 956 1067
imp 1067 956
imp 1069 83
imp 1068 1070
imp 1071 83
all 1072
= 59 111
imp 1074 83
all 1075
imp 1076 83
imp 1077 83
imp 203 1078
imp 945 1079
all 1080
imp 950 327
imp 1077 1082
all 1083
imp 1084 83
imp 966 1085
imp 1086 83
imp 1081 1087
imp 912 1088
imp 966 1089
all 1090
all 1091
= 941 353
imp 1093 83
all 1094
imp 1095 83
= 59 353
imp 1097 83
all 1098
imp 1099 83
= 1 353
imp 950 1101
imp 1100 1102
all 1103
imp 1104 83
imp 1096 1105
imp 1106 83
hyp
spec 867 1 1108
mp 863 1108 1108
intro 1110
intro 1111
mp 866 1109 1112
intro 1113
dne 1114
= 353 51
imp 1116 83
mp 953 1108 1108
intro 1118
intro 1119
mp 955 1108 1120
intro 1121
dne 1122
spec 952 353 1123
spec 396 1 1108
mp 392 1108 1108
intro 1126
intro 1127
mp 395 1125 1128
intro 1129
dne 1130
mp 387 1131 1108
mp 391 1124 1132
= 51 353
= 51 1
imp 1135 83
imp 945 1136
spec 188 51 1108
spec 1137 353 1138
mp 1096 1108 1108
intro 1140
intro 1141
mp 1106 1108 1142
intro 1143
dne 1144
mp 1096 1139 1145
refl 353
law 1147
subst 1101 353 51 1108 1148
mp 1134 1146 1149
intro 1150
mp 1117 1133 1151
subst 1101 353 1 1152 1148
mp 1101 1108 1153
intro 1154
mp 834 1115 1155
intro 1156
intro 1157
gen 1158
intro 1159
= 8 51
imp 1161 83
all 1162
imp 1163 83
imp 1100 83
imp 1164 1165
imp 945 1166
all 1167
s 353
+ 1169 1
* 353 353
= 1170 1171
imp 1172 83
all 1173
imp 1174 83
= 1170 890
imp 1176 83
all 1177
imp 1178 83
imp 203 1165
imp 945 1180
all 1181
imp 1182 1107
imp 1179 1183
imp 1096 1184
spec 1091 353 1108
spec 1185 51 1186
+ 353 0
= 1188 353
spec 1094 0 1108
= 1188 1
+ 51 51
= 1 1192
= 1192 1
+ 51 0
s 1195
= 1196 192
add0 51
law 1198
refl 1196
law 1200
subst 1197 1195 51 1199 1201
addS 51 0
law 1203
subst 1194 1196 353 1202 1204
refl 1192
law 1206
subst 1193 1192 353 1205 1207
subst 1101 353 1192 1208 1148
+ 1192 0
add0 1192
law 1211
+ 1 0
= 1188 1213
refl 1188
law 1215
subst 1214 353 1192 1208 1216
subst 1191 1210 1192 1212 1217
subst 1191 1192 353 1209 1218
mp 1189 1190 1219
intro 1220
mp 1096 1187 1221
+ 1169 51
= 1223 1171
spec 1173 51 1108
= 1223 1
+ 51 1192
+ 51 1227
= 1 1171
= 1171 1
* 1192 1192
= 1231 1
+ 1192 1192
+ 1192 1
+ 51 215
= 1234 1235
+ 51 5
+ 1237 1
+ 51 8
= 1238 1239
all 1240
spec 23 51 1108
spec 1241 51 1242
spec 1236 1192 1243
* 51 1192
+ 1245 1245
= 1246 1
+ 1192 1245
= 1248 1234
= 1245 1
+ 875 875
= 1251 1
+ 51 875
= 1253 215
spec 56 51 1108
refl 1253
law 1256
subst 1254 875 51 1255 1257
+ 1 875
= 1251 1259
refl 1251
law 1261
subst 1260 875 51 1255 1262
subst 1252 1253 1192 1258 1263
* 51 215
+ 875 55
= 1265 1266
* 51 8
* 51 5
+ 1269 55
= 1268 1270
all 1271
spec 74 51 1108
spec 1272 51 1273
spec 1267 51 1274
subst 1250 1251 1192 1264 1275
refl 1248
law 1277
subst 1249 1245 1192 1276 1278
+ 1 1245
= 1246 1280
refl 1246
law 1282
subst 1281 1245 1192 1276 1283
subst 1247 1248 1233 1279 1284
* 1192 1
+ 55 55
= 1286 1287
* 1237 1
+ 55 59
= 1289 1290
all 1291
spec 80 51 1108
spec 1292 51 1293
spec 1288 1192 1294
subst 1232 1246 1233 1285 1295
subst 1232 1233 1228 1244 1296
* 1192 353
= 1298 1286
refl 1298
law 1300
subst 1299 353 1192 1208 1301
* 1 353
= 1171 1303
refl 1171
law 1305
subst 1304 353 1192 1208 1306
subst 1230 1298 1231 1302 1307
subst 1230 1231 1228 1297 1308
subst 1229 1171 1228 1309 1306
+ 1227 51
= 1311 1
+ 1192 51
+ 51 1313
= 1314 215
spec 1236 51 1243
refl 1314
law 1317
subst 1315 1313 1227 1316 1318
+ 1227 1
+ 51 1234
= 1320 1321
spec 1241 1192 1242
spec 1322 51 1323
subst 1312 1314 1228 1319 1324
+ 1 51
= 1223 1326
= 1169 1
s 1192
= 1 1313
= 1313 1
s 1210
= 1332 192
refl 1332
law 1334
subst 1333 1210 1192 1212 1335
addS 1192 0
law 1337
subst 1331 1332 1329 1336 1338
refl 1313
law 1340
subst 1330 1313 1329 1339 1341
= 1169 192
refl 1169
law 1344
subst 1343 353 1192 1208 1345
subst 1328 1329 1313 1342 1346
subst 1328 1313 1227 1316 1347
refl 1223
law 1349
subst 1327 1169 1227 1348 1350
subst 1226 1311 1228 1325 1351
subst 1226 1228 1171 1310 1352
mp 1224 1225 1353
intro 1354
mp 1175 1222 1355
= 941 51
imp 1357 83
all 1358
imp 1359 83
spec 180 51 1108
imp 107 945
imp 966 1362
all 1363
spec 124 353 1108
spec 1364 1 1365
spec 1363 51 1366
mp 945 1367 1108
mp 1164 1368 1108
mp 1360 1361 1369
intro 1370
intro 1371
intro 1372
gen 1373
mp 1168 1356 1374
mp 1107 1160 1375
intro 1376
= 896 126
imp 1378 83
all 1379
imp 1380 83
= 470 890
imp 1382 83
all 1383
imp 1384 83
imp 1385 83
imp 1381 1386
imp 1387 83
imp 1388 107
all 1389
imp 1390 1078
imp 945 1391
all 1392
imp 1393 83
imp 966 1394
imp 1395 83
imp 1087 1396
imp 1396 1087
imp 1398 83
imp 1397 1399
spec 1072 5 1108
mp 1398 1108 1108
intro 1402
intro 1403
mp 1400 1401 1404
intro 1405
dne 1406
mp 966 1108 1108
= 8 111
imp 1409 83
all 1410
imp 1411 83
= 59 126
imp 1413 83
all 1414
imp 1415 83
imp 1416 83
imp 1412 1417
imp 945 1418
spec 1419 1 1108
mp 945 1420 1108
= 492 5
imp 1422 83
all 1423
imp 1424 83
imp 1425 83
imp 1426 1412
spec 885 5 1108
spec 1427 1 1428
imp 1388 83
all 1430
spec 937 17 1108
= 470 126
imp 1433 83
all 1434
imp 1435 83
spec 180 111 1108
* 227 227
+ 1438 1
= 1439 126
imp 1440 83
all 1441
imp 1442 83
= 470 1438
imp 1444 83
all 1445
imp 1446 83
+ 472 1
* 469 469
= 1448 1449
imp 1450 83
all 1451
imp 1452 83
+ 1449 1
= 1454 5
imp 1455 83
all 1456
imp 1457 83
= 1448 5
imp 1459 83
all 1460
imp 1461 83
imp 1458 1462
imp 1453 1463
s 728
+ 1465 1
= 1466 17
imp 1467 83
all 1468
imp 1469 83
= 1466 5
imp 1471 83
all 1472
imp 1473 83
imp 107 1474
imp 1470 1475
all 1476
* 167 167
spec 124 227 1108
spec 1477 1478 1479
spec 1464 111 1480
mp 1447 1481 1108
= 1439 887
imp 1483 83
all 1484
imp 1485 83
= 1454 1038
imp 1487 83
all 1488
imp 1489 83
= 1039 5
imp 1491 83
all 1492
imp 1493 83
imp 1494 1458
imp 1490 1495
* 472 472
+ 1497 1
= 1498 17
imp 1499 83
all 1500
imp 1501 83
= 1498 5
imp 1503 83
all 1504
imp 1505 83
imp 107 1506
imp 1502 1507
all 1508
* 1 1
spec 124 1478 1108
spec 1509 1510 1511
spec 1496 111 1512
= 470 17
imp 1514 83
all 1515
imp 1516 83
= 470 5
imp 1518 83
all 1519
imp 1520 83
= 1454 69
imp 1522 83
all 1523
imp 1524 83
imp 1521 1525
imp 1517 1526
= 1448 111
imp 1528 83
all 1529
imp 1530 83
* 472 17
+ 1532 1
= 1533 147
imp 1534 83
all 1535
imp 1536 83
imp 107 1537
imp 1531 1538
all 1539
= 1466 111
imp 1541 83
all 1542
imp 1543 83
* 1465 17
+ 1545 1
= 1546 147
imp 1547 83
all 1548
imp 1549 83
imp 107 1550
imp 1544 1551
all 1552
all 1553
spec 156 167 1108
spec 1554 1 1555
spec 1540 167 1556
spec 1527 1 1557
= 492 17
imp 1559 83
all 1560
imp 1561 83
imp 120 1521
imp 975 1563
= 1448 17
imp 1565 83
all 1566
imp 1567 83
imp 107 1462
imp 1568 1569
all 1570
spec 124 167 1108
spec 1571 5 1572
spec 1564 1 1573
mp 1562 1574 1108
= 896 471
imp 1576 83
all 1577
imp 1578 83
= 1448 890
imp 1580 83
all 1581
imp 1582 83
imp 1583 83
imp 1579 1584
imp 1585 83
imp 1586 120
spec 1587 1 1108
mp 1388 1588 1108
mp 107 1575 1589
mp 1425 1558 1590
mp 1425 1591 1590
mp 1486 1513 1592
mp 1381 1108 1108
intro 1594
intro 1595
mp 1387 1108 1596
intro 1597
dne 1598
mp 1381 1593 1599
mp 1443 1482 1600
mp 1436 1437 1601
mp 83 1108 1602
intro 1603
gen 1604
mp 1431 1432 1605
intro 1606
dne 1607
intro 1608
mp 883 1429 1609
mp 203 1421 1610
mp 1077 1611 1108
intro 1612
intro 1613
intro 1614
gen 1615
mp 1393 1408 1616
intro 1617
mp 1396 1407 1618
intro 1619
intro 1620
intro 1621
gen 1622
gen 1623
mp 1092 1377 1624
intro 1625
mp 945 1108 1108
intro 1627
intro 1628
mp 955 1108 1629
intro 1630
dne 1631
mp 945 1108 1632
imp 1054 83
all 1634
spec 937 5 1108
= 941 111
imp 1637 83
all 1638
imp 1639 83
imp 950 307
imp 1416 1641
all 1642
imp 1643 83
imp 1640 1644
imp 1645 83
imp 1425 957
imp 1640 1647
imp 415 1648
spec 970 5 1108
spec 1649 17 1650
mp 788 1651 1108
mp 966 1652 1108
= 492 167
imp 1654 83
all 1655
imp 1656 83
imp 185 1425
imp 1657 1658
imp 107 1521
imp 1517 1660
all 1661
spec 124 6 1108
spec 1662 192 1663
spec 1659 17 1664
= 492 6
imp 1666 83
all 1667
imp 1668 83
imp 120 1669
spec 174 5 1108
spec 1670 1 1671
imp 1388 120
spec 1673 1 1108
mp 1054 1674 1108
mp 107 1672 1675
mp 172 1665 1676
imp 1388 274
spec 1000 17 1108
mp 1640 1108 1108
intro 1680
intro 1681
mp 1645 1108 1682
intro 1683
dne 1684
mp 1640 1679 1685
spec 1678 1 1686
mp 1054 1687 1108
mp 249 1677 1688
mp 636 1653 1689
mp 1646 1690 1108
mp 83 1108 1691
intro 1692
gen 1693
mp 1635 1636 1694
intro 1695
dne 1696
intro 1697
intro 1698
intro 1699
gen 1700
mp 1064 1633 1701
intro 1702
intro 1703
mp 1068 1108 1704
spec 1036 1 1108
mp 945 1706 1108
mp 957 1707 1108
imp 1586 107
all 1709
imp 1710 1417
imp 945 1711
spec 1712 1 1108
imp 1136 945
imp 219 1714
spec 209 51 1108
spec 1715 1 1716
= 0 1
imp 1718 83
imp 1719 219
imp 96 1720
spec 209 0 1108
spec 1721 1 1722
spec 96 1 1108
mp 96 1723 1724
imp 264 83
spec 1024 1 1108
spec 1023 17 1727
= 64 17
spec 1075 5 1108
* 5 17
= 1731 1
= 1 69
* 1 17
= 70 1734
spec 66 5 1108
spec 1735 1 1736
refl 59
law 1738
subst 1733 59 64 1737 1739
subst 1732 59 17 1108 1740
mp 1729 1730 1741
intro 1742
mp 1077 1728 1743
= 0 17
imp 219 1719
spec 188 0 1108
spec 1746 17 1747
imp 945 219
imp 360 1749
imp 107 219
imp 297 1751
all 1752
spec 124 51 1108
spec 1753 353 1754
spec 1750 17 1755
spec 101 51 1108
mp 360 1756 1757
mp 1640 1758 1108
mp 270 1748 1759
refl 17
law 1761
subst 307 17 0 1108 1762
mp 1745 1760 1763
intro 1764
mp 1726 1744 1765
refl 0
law 1767
subst 190 0 1 1108 1768
mp 190 1766 1769
intro 1770
mp 1719 1725 1771
mp 219 1717 1772
= 5 17
imp 1425 514
spec 188 5 1108
spec 1775 17 1776
mp 636 1777 1108
= 70 17
refl 1
law 1780
subst 355 1 51 1108 1781
spec 53 5 1108
subst 1779 51 1 1782 1783
subst 1733 59 5 1784 1739
subst 513 59 17 1108 1785
mp 1774 1778 1786
intro 1787
refl 51
law 1789
subst 378 51 1 1108 1790
mp 378 1788 1791
intro 1792
mp 1136 1773 1793
mp 945 1713 1794
= 1039 126
imp 1796 83
all 1797
imp 1798 83
* 111 111
+ 1800 1
= 1801 471
imp 1802 83
all 1803
imp 1804 83
imp 1805 1587
= 1039 728
imp 1807 83
all 1808
imp 1809 83
= 896 728
imp 1811 83
all 1812
imp 1813 83
= 1466 890
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
imp 1814 1819
imp 1820 83
imp 1821 107
imp 1810 1822
all 1823
spec 1058 111 1108
spec 1824 5 1825
spec 1806 1 1826
all 278
imp 1828 83
= 1039 275
imp 1830 83
all 1831
imp 1832 83
= 1801 497
imp 1834 83
all 1835
imp 1836 83
+ 497 1
= 1838 5
imp 1839 83
all 1840
imp 1841 83
= 1801 5
imp 1843 83
all 1844
imp 1845 83
imp 1842 1846
imp 1837 1847
* 126 126
+ 1849 1
= 1850 17
imp 1851 83
all 1852
imp 1853 83
= 1850 5
imp 1855 83
all 1856
imp 1857 83
imp 107 1858
imp 1854 1859
all 1860
spec 124 887 1108
spec 1861 69 1862
spec 1848 111 1863
= 25 17
imp 1865 83
all 1866
imp 1867 83
= 25 111
imp 1869 83
all 1870
imp 1871 83
= 112 126
imp 1873 83
all 1874
imp 1875 83
= 1801 442
imp 1877 83
all 1878
imp 1879 83
imp 120 1880
imp 1876 1881
= 127 471
imp 1883 83
all 1884
imp 1885 83
= 146 562
imp 1887 83
all 1888
imp 1889 83
imp 107 1890
imp 1886 1891
all 1892
+ 471 1
= 1894 111
imp 1895 83
all 1896
imp 1897 83
* 471 17
+ 1899 1
= 1900 147
imp 1901 83
all 1902
imp 1903 83
imp 107 1904
imp 1898 1905
all 1906
all 1907
spec 156 5 1108
spec 1908 17 1909
spec 1893 5 1910
spec 1882 5 1911
imp 116 83
= 127 5
imp 1914 83
all 1915
imp 1916 83
imp 1917 83
= 8 126
imp 1919 83
all 1920
imp 1921 83
imp 1918 1922
spec 205 17 1108
spec 1923 5 1924
mp 1913 1925 1108
mp 1872 1912 1926
spec 91 5 1108
mp 1868 1927 1928
mp 1833 1864 1929
= 69 111
= 275 1
imp 1932 1842
spec 109 69 1108
spec 1933 111 1934
mp 1931 1935 1108
mp 1829 1930 1936
mp 1799 1827 1937
mp 1388 1938 1108
intro 1939
gen 1940
mp 1390 1795 1941
mp 1077 1942 1743
mp 83 1108 1943
intro 1944
all 1673
spec 1712 5 1108
mp 966 1947 1108
= 1801 126
imp 1949 83
all 1950
imp 1951 83
= 1850 471
imp 1953 83
all 1954
imp 1955 83
imp 1586 1917
imp 1956 1957
spec 1824 17 1825
spec 1958 1 1959
= 1801 275
imp 1961 83
all 1962
imp 1963 83
= 1850 497
imp 1965 83
all 1966
imp 1967 83
imp 1842 1858
imp 1968 1969
* 471 471
+ 1971 1
= 1972 17
imp 1973 83
all 1974
imp 1975 83
= 1972 5
imp 1977 83
all 1978
imp 1979 83
imp 107 1980
imp 1976 1981
all 1982
spec 124 1038 1108
spec 1983 69 1984
spec 1970 111 1985
= 112 111
imp 1987 83
all 1988
imp 1989 83
= 127 126
imp 1991 83
all 1992
imp 1993 83
= 1850 442
imp 1995 83
all 1996
imp 1997 83
imp 1917 1998
imp 1994 1999
= 1894 471
imp 2001 83
all 2002
imp 2003 83
= 1900 562
imp 2005 83
all 2006
imp 2007 83
imp 107 2008
imp 2004 2009
all 2010
+ 728 1
= 2012 111
imp 2013 83
all 2014
imp 2015 83
* 728 17
+ 2017 1
= 2018 147
imp 2019 83
all 2020
imp 2021 83
imp 107 2022
imp 2016 2023
all 2024
all 2025
spec 156 17 1108
spec 2026 17 2027
spec 2011 17 2028
spec 2000 5 2029
spec 91 17 1108
mp 1990 2030 2031
mp 116 2032 1108
mp 1964 1986 2033
mp 1829 2034 1936
mp 1952 1960 2035
mp 1388 2036 1108
intro 2037
gen 2038
mp 1946 1948 2039
mp 788 2040 1108
mp 83 1108 2041
intro 2042
mp 199 1945 2043
intro 2044
dne 2045
mp 83 1108 2046
intro 2047
gen 2048
mp 948 1108 2049
intro 2050
dne 2051
intro 2052
mp 332 1108 1108
intro 2054
intro 2055
mp 1027 1108 2056
intro 2057
dne 2058
mp 332 2053 2059
intro 2060
mp 1027 1108 1629
intro 2062
dne 2063
mp 945 2061 2064
intro 2065
mp 1028 1108 1108
intro 2067
intro 2068
mp 1030 1108 2069
intro 2070
dne 2071
mp 1028 2066 2072
intro 2073
mp 949 1108 1108
intro 2075
intro 2076
mp 1030 1108 2077
intro 2078
dne 2079
mp 949 2074 2080
intro 2081
mp 1031 2082 1108
mp 83 1108 2083
intro 2084
gen 2085
mp 1033 1708 2086
intro 2087
dne 2088
intro 2089
dne 2090
intro 2091
mp 1064 1108 1108
intro 2093
intro 2094
mp 1066 1108 2095
intro 2096
dne 2097
mp 1064 2092 2098
intro 2099
mp 1066 1108 1629
intro 2101
dne 2102
mp 945 2100 2103
intro 2104
mp 1067 2105 1108
intro 2106
mp 1069 1705 2107
intro 2108
gen 2109
mp 1073 1626 2110
intro 2111
spec 885 1 1108
spec 884 5 2113
= 492 111
imp 2115 83
all 2116
imp 2117 83
spec 180 17 1108
+ 890 1
= 2120 111
imp 2121 83
all 2122
imp 2123 83
= 470 1478
imp 2125 83
all 2126
imp 2127 83
+ 1478 1
= 2129 5
imp 2130 83
all 2131
imp 2132 83
imp 2133 1521
imp 2128 2134
* 192 192
spec 1571 2136 1572
spec 2135 17 2137
mp 1051 1108 1108
intro 2139
intro 2140
mp 1053 1108 2141
intro 2142
dne 2143
mp 1051 2138 2144
= 2120 1038
imp 2146 83
all 2147
imp 2148 83
= 2129 1800
imp 2150 83
all 2151
imp 2152 83
imp 1846 2133
imp 2153 2154
= 1439 17
imp 2156 83
all 2157
imp 2158 83
= 1439 5
imp 2160 83
all 2161
imp 2162 83
imp 107 2163
imp 2159 2164
all 2165
spec 124 2136 1108
spec 2166 887 2167
spec 2155 17 2168
= 2129 147
imp 2170 83
all 2171
imp 2172 83
imp 185 2173
imp 636 2174
= 492 126
imp 2176 83
all 2177
imp 2178 83
* 227 17
+ 2180 1
= 2181 442
imp 2182 83
all 2183
imp 2184 83
imp 107 2185
imp 2179 2186
all 2187
* 469 17
+ 2189 1
= 2190 147
imp 2191 83
all 2192
imp 2193 83
imp 107 2194
imp 975 2195
all 2196
all 2197
spec 156 192 1108
spec 2198 5 2199
spec 2188 192 2200
spec 2175 5 2201
mp 332 2202 1108
mp 332 2203 1108
mp 2149 2169 2204
mp 1043 2205 1108
mp 2124 2145 2206
mp 2118 2119 2207
intro 2208
mp 1026 2114 2209
intro 2210
intro 2211
gen 2212
gen 2213
gen 2214
mp 1059 2112 2215
intro 2216
spec 1013 1 1108
mp 945 2218 1108
mp 957 2219 1108
imp 249 83
imp 945 2221
imp 2222 83
imp 2223 83
imp 1077 2224
imp 2225 83
imp 2226 83
all 2227
imp 2228 83
spec 2227 1 1108
spec 1023 5 1727
mp 949 2231 1108
= 0 5
spec 1746 5 1747
spec 1750 5 1755
mp 360 2235 1757
mp 966 2236 1108
mp 297 2234 2237
refl 5
law 2239
subst 327 5 0 1108 2240
mp 2233 2238 2241
intro 2242
mp 1021 2232 2243
mp 190 2244 1769
intro 2245
mp 1719 1725 2246
mp 219 1717 2247
mp 378 1108 1791
intro 2249
mp 1136 2248 2250
mp 945 1108 2251
spec 209 1 1108
spec 208 5 2253
spec 559 1 1108
spec 558 5 2255
mp 949 2256 1108
mp 1021 2257 2243
mp 203 2254 2258
mp 1002 2259 1108
mp 332 2252 2260
intro 2261
mp 1028 2075 2262
intro 2263
mp 1031 2230 2264
intro 2265
intro 2266
mp 1002 1108 1108
intro 2268
intro 2269
mp 1004 1108 2270
intro 2271
dne 2272
mp 1002 2267 2273
intro 2274
mp 950 1108 1108
intro 2276
intro 2277
mp 1004 1108 2278
intro 2279
dne 2280
mp 950 2275 2281
intro 2282
mp 1005 1108 1108
intro 2284
intro 2285
mp 1007 1108 2286
intro 2287
dne 2288
mp 1005 2283 2289
intro 2290
mp 1007 1108 2077
intro 2292
dne 2293
mp 949 2291 2294
intro 2295
mp 1008 2296 1108
mp 2229 1108 2297
intro 2298
gen 2299
mp 1010 2220 2300
intro 2301
dne 2302
intro 2303
intro 2304
gen 2305
mp 1037 2217 2306
intro 2307
spec 1019 1 1108
subst 949 5 0 1108 1108
mp 1018 2309 2310
mp 190 1108 2311
intro 2312
intro 2313
intro 2314
gen 2315
gen 2316
mp 1025 2308 2317
intro 2318
spec 49 1 1108
= 1 675
refl 48
law 2322
subst 2321 48 5 1108 2323
subst 513 48 0 2320 2324
mp 265 1108 2325
intro 2326
gen 2327
mp 1017 1108 2328
intro 2329
dne 2330
intro 2331
gen 2332
mp 1020 2319 2333
intro 2334
imp 327 83
imp 2336 83
imp 950 2337
imp 2338 83
imp 2339 83
imp 1077 2340
imp 2341 83
imp 2342 83
all 2343
imp 2344 83
spec 2343 1 1108
mp 1002 2276 1108
intro 2347
mp 1005 2075 2348
intro 2349
mp 1008 2346 2350
intro 2351
mp 2345 1108 2352
intro 2353
dne 2354
intro 2355
intro 2356
gen 2357
mp 953 1627 2358
intro 2359
mp 956 1108 2360
intro 2361
dne 2362
intro 2363
intro 2364
gen 2365
mp 1014 2335 2366
intro 2367
imp 1054 249
imp 1640 2369
spec 997 5 1108
spec 2370 1 2371
mp 966 2372 1108
mp 915 2373 1108
intro 2374
gen 2375
intro 2376
gen 2377
mp 1001 2368 2378
intro 2379
imp 120 83
imp 2381 249
spec 467 5 1108
spec 2382 1 2383
= 168 17
imp 2385 83
all 2386
imp 2387 83
spec 180 5 1108
= 1039 17
imp 2390 83
all 2391
imp 2392 83
= 168 1038
imp 2394 83
all 2395
imp 2396 83
= 492 1800
imp 2398 83
all 2399
imp 2400 83
imp 1846 1425
imp 2401 2402
spec 1662 887 1663
spec 2403 5 2404
spec 993 5 1108
mp 966 2406 1108
mp 2397 2405 2407
= 1039 887
imp 2409 83
all 2410
imp 2411 83
= 1801 1038
imp 2413 83
all 2414
imp 2415 83
imp 1494 1846
imp 2416 2417
spec 1861 1510 1862
spec 2418 5 2419
= 1801 69
imp 2421 83
all 2422
imp 2423 83
imp 120 2424
imp 116 2425
spec 1908 1 1909
spec 154 5 2427
spec 2426 1 2428
mp 107 2429 1108
mp 107 2430 1108
mp 2412 2420 2431
mp 908 1108 1108
intro 2433
intro 2434
mp 914 1108 2435
intro 2436
dne 2437
mp 908 2432 2438
mp 2393 2408 2439
mp 2388 2389 2440
intro 2441
mp 199 2384 2442
intro 2443
intro 2444
gen 2445
gen 2446
mp 998 2380 2447
intro 2448
s 1269
+ 2450 1
= 2451 887
imp 2452 83
all 2453
imp 2454 83
= 7 2450
imp 2456 83
all 2457
imp 2458 83
* 51 17
s 2460
= 168 2461
imp 2462 83
all 2463
imp 2464 83
+ 2461 1
= 2466 5
imp 2467 83
all 2468
imp 2469 83
imp 2470 185
imp 2465 2471
imp 107 1425
imp 1562 2473
all 2474
s 55
spec 124 192 1108
spec 2475 2476 2477
spec 2472 1510 2478
= 192 2476
= 6 1
imp 2481 185
spec 109 192 1108
spec 2482 2476 2483
= 1 2450
= 2450 1
spec 15 1 1108
spec 14 51 2487
+ 5 51
= 1 2489
= 2489 1
s 1213
+ 5 0
s 2493
= 2494 192
add0 1
law 2496
refl 2492
law 2498
subst 2495 1213 1 2497 2499
addS 1 0
law 2501
subst 2491 2492 192 2500 2502
refl 1326
law 2504
subst 2490 1326 192 2503 2505
= 2450 192
spec 56 1 1108
refl 2476
law 2509
subst 2507 55 1 2508 2510
subst 2486 192 1326 2506 2511
subst 2486 1326 215 2488 2512
subst 2485 2476 215 2513 2510
subst 2481 1326 215 2488 2506
subst 2481 215 2476 2514 2515
mp 2480 2484 2516
mp 2459 2479 2517
= 2466 1038
imp 2519 83
all 2520
imp 2521 83
imp 1494 2470
imp 2522 2523
* 51 111
s 2525
+ 2526 1
= 2527 17
imp 2528 83
all 2529
imp 2530 83
= 2527 5
imp 2532 83
all 2533
imp 2534 83
imp 107 2535
imp 2531 2536
all 2537
spec 124 2476 1108
spec 2538 1510 2539
spec 2524 1510 2540
= 2466 69
imp 2542 83
all 2543
imp 2544 83
imp 107 2545
imp 297 2546
imp 966 2547
= 2466 147
imp 2549 83
all 2550
imp 2551 83
imp 107 2552
imp 297 2553
imp 1640 2554
all 2555
all 2556
spec 987 51 1108
spec 2557 1 2558
spec 2556 1 2559
spec 2548 1 2560
mp 945 2561 1108
spec 1750 1 1755
mp 360 2563 1757
mp 945 2564 1108
mp 219 2562 2565
spec 91 1 1108
mp 91 2566 2567
mp 2455 2541 2568
= 1510 1510
= 887 1
imp 2571 1494
spec 109 1510 1108
spec 2572 1510 2573
refl 1510
law 2575
mp 2570 2574 2576
mp 900 2569 2577
mp 2455 2518 2578
intro 2579
gen 2580
mp 994 2449 2581
intro 2582
= 977 2189
imp 2584 83
all 2585
imp 2586 83
* 471 111
s 2588
+ 2589 1
* 472 111
= 2590 2591
imp 2592 83
all 2593
imp 2594 83
+ 2591 1
= 2596 5
imp 2597 83
all 2598
imp 2599 83
= 2590 5
imp 2601 83
all 2602
imp 2603 83
imp 2600 2604
imp 2595 2605
* 728 126
s 2607
+ 2608 1
= 2609 17
imp 2610 83
all 2611
imp 2612 83
= 2609 5
imp 2614 83
all 2615
imp 2616 83
imp 107 2617
imp 2613 2618
all 2619
* 227 5
s 147
spec 124 2622 1108
spec 2620 2621 2623
spec 2606 70 2624
+ 145 51
+ 2626 1
= 2627 2189
imp 2628 83
all 2629
imp 2630 83
= 977 2626
imp 2632 83
all 2633
imp 2634 83
+ 2588 51
= 2590 2636
imp 2637 83
all 2638
imp 2639 83
+ 2636 1
= 2641 5
imp 2642 83
all 2643
imp 2644 83
imp 2645 2604
imp 2640 2646
+ 147 51
spec 2620 2648 2623
spec 2647 2621 2649
= 2622 2648
= 976 1
imp 2652 2604
spec 109 2622 1108
spec 2653 2648 2654
* 5 111
+ 51 2656
= 1 2626
= 2626 1
+ 2656 51
* 17 126
+ 2661 1
+ 1 2661
= 2662 2663
spec 15 2656 1108
spec 2664 51 2665
= 2626 1326
* 1 126
= 444 2668
spec 66 111 1108
spec 2669 5 2670
refl 2648
law 2672
subst 2667 147 2656 2671 2673
subst 2659 2660 2657 2666 2674
subst 2658 2648 2657 2675 2673
s 2656
+ 2661 51
= 1 2678
= 2678 1
+ 2656 0
s 2681
+ 2661 0
s 2683
= 2684 192
add0 2656
law 2686
refl 2682
law 2688
subst 2685 2681 2656 2687 2689
addS 2656 0
law 2691
subst 2680 2682 2677 2690 2692
refl 2660
law 2694
subst 2679 2660 2677 2693 2695
= 976 192
refl 2622
law 2698
subst 2697 147 2656 2671 2699
subst 2652 2677 2660 2696 2700
subst 2652 2660 2657 2666 2701
subst 2652 2657 2648 2676 2702
mp 2651 2655 2703
mp 2635 2650 2704
+ 145 17
+ 2706 1
= 2707 2189
imp 2708 83
all 2709
imp 2710 83
= 2627 2706
imp 2712 83
all 2713
imp 2714 83
+ 2588 111
= 2641 2716
imp 2717 83
all 2718
imp 2719 83
+ 2716 1
= 2721 5
imp 2722 83
all 2723
imp 2724 83
imp 2725 2645
imp 2720 2726
+ 2607 51
+ 2728 1
= 2729 17
imp 2730 83
all 2731
imp 2732 83
= 2729 5
imp 2734 83
all 2735
imp 2736 83
imp 107 2737
imp 2733 2738
all 2739
+ 147 5
spec 124 2648 1108
spec 2740 2741 2742
spec 2727 2621 2743
= 146 145
imp 2745 83
all 2746
imp 2747 83
+ 2588 1
= 2749 2588
imp 2750 83
all 2751
imp 2752 83
+ 2588 5
= 2641 2754
imp 2755 83
all 2756
imp 2757 83
imp 219 2758
imp 2753 2759
+ 2607 1
= 2761 2607
imp 2762 83
all 2763
imp 2764 83
+ 2607 17
+ 2766 1
+ 2607 5
= 2767 2768
imp 2769 83
all 2770
imp 2771 83
imp 107 2772
imp 2765 2773
all 2774
v n7
* 2776 471
+ 2777 1
= 2778 111
imp 2779 83
all 2780
imp 2781 83
+ 2777 17
+ 2783 1
= 2784 134
imp 2785 83
all 2786
imp 2787 83
imp 107 2788
imp 2782 2789
all 2790
all 2791
spec 143 147 1108
spec 2792 147 2793
spec 2775 51 2794
spec 2760 5 2795
spec 91 147 1108
mp 2748 2796 2797
mp 297 2798 1108
mp 2715 2744 2799
= 2741 2621
= 2706 1
imp 2802 2725
spec 109 2741 1108
spec 2803 2621 2804
+ 5 2656
= 1 2189
= 2189 1
+ 51 111
* 2809 5
+ 51 126
* 2811 17
= 2812 1
+ 1269 147
+ 2460 145
= 2815 1
+ 5 147
+ 17 145
= 2818 25
refl 2817
law 2820
subst 2819 147 2656 2671 2821
+ 1 145
= 2815 2823
spec 56 5 1108
refl 2814
law 2826
subst 2824 1269 5 2825 2827
subst 2816 2817 2806 2822 2828
* 2811 1
+ 55 444
= 2830 2831
spec 1292 111 1293
spec 2832 5 2833
subst 2813 2814 2806 2829 2834
= 2189 1734
= 469 1
+ 111 51
+ 1 126
= 127 2839
spec 15 111 1108
spec 2840 51 2841
+ 126 51
= 1 2843
= 2843 1
+ 111 0
s 2846
+ 126 0
s 2848
= 2849 192
add0 111
law 2851
refl 2847
law 2853
subst 2850 2846 111 2852 2854
addS 111 0
law 2856
subst 2845 2847 227 2855 2857
refl 2838
law 2859
subst 2844 2838 227 2858 2860
subst 2837 2838 2809 2842 2861
refl 2621
law 2863
subst 2836 227 2809 2862 2864
subst 2808 2810 2806 2835 2865
subst 2807 2621 2806 2866 2864
+ 2656 5
spec 2664 5 2665
= 2706 42
refl 2741
law 2871
subst 2870 147 2656 2671 2872
subst 2802 2868 2806 2869 2873
subst 2802 2806 2621 2867 2874
mp 2801 2805 2875
mp 2711 2800 2876
mp 2631 2705 2877
mp 2587 2625 2878
= 1448 126
imp 2880 83
all 2881
imp 2882 83
= 2596 442
imp 2884 83
all 2885
imp 2886 83
imp 120 2887
imp 2883 2888
= 1466 471
imp 2890 83
all 2891
imp 2892 83
= 1546 562
imp 2894 83
all 2895
imp 2896 83
imp 107 2897
imp 2893 2898
all 2899
s 2776
+ 2901 1
= 2902 111
imp 2903 83
all 2904
imp 2905 83
* 2901 17
+ 2907 1
= 2908 147
imp 2909 83
all 2910
imp 2911 83
imp 107 2912
imp 2906 2913
all 2914
all 2915
spec 156 227 1108
spec 2916 17 2917
spec 2900 5 2918
spec 2889 1 2919
mp 975 2920 1108
mp 107 2921 1108
mp 2194 2879 2922
intro 2923
intro 2924
intro 2925
gen 2926
gen 2927
gen 2928
gen 2929
mp 988 2583 2930
intro 2931
= 17 51
imp 2933 83
imp 514 957
imp 2934 2935
imp 415 2936
spec 961 5 1108
spec 2937 1 2938
mp 438 2939 1108
= 51 5
spec 1137 5 1138
mp 966 2942 1108
subst 327 5 51 1108 2240
mp 2941 2943 2944
intro 2945
mp 940 2940 2946
spec 1775 1 1776
mp 185 2948 1108
mp 186 2947 2949
intro 2950
intro 2951
intro 2952
gen 2953
gen 2954
mp 971 2932 2955
intro 2956
spec 952 5 1123
mp 438 2958 1108
mp 940 2959 1108
mp 103 1108 2960
intro 2961
intro 2962
intro 2963
intro 2964
gen 2965
gen 2966
mp 962 2957 2967
intro 2968
= 896 167
imp 2970 83
all 2971
imp 2972 83
s 167
+ 2974 1
= 2975 890
imp 2976 83
all 2977
imp 2978 83
imp 2979 83
imp 2973 2980
imp 2981 83
imp 2982 83
all 2983
imp 2984 83
imp 937 2985
all 2986
= 896 0
imp 2988 83
all 2989
imp 2990 83
= 215 890
imp 2992 83
all 2993
imp 2994 83
imp 2995 83
imp 2991 2996
imp 2997 83
imp 2998 83
all 2999
imp 3000 83
ind 937
spec 2999 0 1108
mp 882 3003 1108
intro 3004
mp 3001 3002 3005
= 896 469
imp 3007 83
all 3008
imp 3009 83
s 469
+ 3011 1
= 3012 890
imp 3013 83
all 3014
imp 3015 83
imp 3016 83
imp 3010 3017
imp 3018 83
imp 3019 83
all 3020
imp 3021 83
imp 1054 3022
spec 933 5 1108
spec 3023 1 3024
mp 915 3025 1108
mp 931 1108 3026
intro 3027
gen 3028
mp 936 1108 3029
intro 3030
dne 3031
intro 3032
gen 3033
mp 2987 3006 3034
mp 938 2969 3035
intro 3036
= 2120 167
imp 3038 83
all 3039
imp 3040 83
s 6
* 3042 3042
= 2975 3043
imp 3044 83
all 3045
imp 3046 83
imp 3047 83
imp 3041 3048
imp 3049 83
spec 929 192 1108
* 2974 2974
= 7 3052
imp 3053 83
all 3054
imp 3055 83
imp 3056 83
imp 2133 3057
imp 3058 83
= 8 1478
imp 3060 83
all 3061
imp 3062 83
= 890 1
imp 3063 3064
imp 2133 3065
spec 213 2136 1108
spec 3066 6 3067
= 921 5
imp 3069 83
all 3070
imp 3071 83
imp 3072 83
= 8 227
imp 3074 83
all 3075
imp 3076 83
imp 3073 3077
spec 885 6 1108
spec 3078 2136 3079
mp 2980 3080 1108
mp 3041 3068 3081
mp 912 1108 1108
intro 3083
intro 3084
mp 914 1108 3085
intro 3086
dne 3087
mp 912 3082 3088
spec 903 192 1108
subst 3059 2136 6 3089 3090
mp 3050 3051 3091
intro 3092
mp 931 1108 3093
intro 3094
spec 929 1 1108
= 25 167
imp 3097 83
all 3098
imp 3099 83
imp 120 1494
imp 1043 3101
= 1801 17
imp 3103 83
all 3104
imp 3105 83
imp 107 1846
imp 3106 3107
all 3108
spec 124 1510 1108
spec 3109 5 3110
spec 3102 6 3111
mp 908 3112 2438
spec 101 5 1108
mp 3100 3113 3114
mp 2973 1108 3115
mp 2979 3116 1108
intro 3117
mp 2982 3096 3118
intro 3119
mp 931 1108 3120
intro 3121
mp 2980 3095 3122
intro 3123
dne 3124
intro 3125
gen 3126
gen 3127
mp 934 3037 3128
intro 3129
spec 91 1510 1108
mp 900 1108 3131
spec 894 1 1108
mp 894 3132 3133
intro 3134
gen 3135
mp 904 3130 3136
intro 3137
s 1510
+ 3139 383
= 3140 2136
spec 892 383 1108
+ 5 5
+ 888 3143
= 3144 1
+ 1 1510
+ 1 3146
+ 51 3147
= 1 890
* 215 215
* 1237 1237
= 3151 1
+ 215 3146
spec 1241 1 1242
spec 1240 3146 3154
* 1 215
+ 1265 3156
* 51 1237
* 5 1237
+ 3158 3159
= 3160 1
+ 215 3156
+ 1237 3159
= 3163 1238
= 3159 1
+ 52 1510
* 5 51
+ 3167 887
+ 1 887
= 3168 3169
spec 53 1 1108
refl 3166
law 3172
subst 3170 52 1 3171 3173
* 5 215
+ 3167 59
= 3175 3176
spec 74 1 1108
spec 73 51 3178
spec 3177 1 3179
subst 3165 3166 3146 3174 3180
refl 3162
law 3182
subst 3164 3156 3146 3181 3183
+ 1 3159
= 3160 3185
= 3158 1
+ 875 1269
= 3188 1
+ 51 55
+ 51 1269
= 3191 215
refl 3190
law 3193
subst 3192 55 1 2508 3194
+ 1 1269
= 3188 3196
refl 1266
law 3198
subst 3197 875 51 1255 3199
subst 3189 3190 215 3195 3200
spec 1267 1 1274
subst 3187 1266 215 3201 3202
refl 3157
law 3204
subst 3186 1265 215 3203 3205
subst 3161 3162 3153 3184 3206
spec 1292 1 1293
spec 1291 215 3208
subst 3152 3157 3153 3207 3209
subst 3152 3153 3148 3155 3210
* 215 192
* 1237 6
= 3213 1289
refl 3212
law 3215
subst 3214 192 215 2515 3216
* 1 6
= 890 3218
refl 2136
law 3220
subst 3219 192 215 2515 3221
subst 3064 3212 3150 3217 3222
subst 3064 3150 3148 3211 3223
subst 3149 2136 3148 3224 3221
+ 51 1510
+ 3226 383
+ 51 887
+ 3228 3143
= 3229 1
+ 1510 383
+ 51 3231
+ 887 3143
+ 51 3233
= 3234 215
= 3233 1
+ 1510 1
+ 1 3237
+ 887 5
+ 5 3239
= 3240 8
= 896 3169
spec 15 1510 1108
spec 3242 1 3243
refl 3238
law 3245
subst 3241 3237 3146 3244 3246
+ 887 8
+ 5 896
= 3248 3249
+ 1038 8
+ 5 1039
= 3251 3252
all 3253
spec 34 1510 1108
spec 3254 1 3255
spec 3250 1 3256
subst 3236 3238 3147 3247 3257
refl 3232
law 3259
subst 3235 3231 3147 3258 3260
+ 3228 1
+ 51 896
= 3262 3263
spec 1241 1510 1242
spec 3264 383 3265
subst 3230 3232 3148 3261 3266
+ 1 3143
= 3144 3268
= 888 1
+ 1510 51
spec 3242 51 3243
+ 887 51
= 1 3273
= 3273 1
+ 1510 0
s 3276
+ 887 0
s 3278
= 3279 192
add0 1510
law 3281
refl 3277
law 3283
subst 3280 3276 1510 3282 3284
addS 1510 0
law 3286
subst 3275 3277 3139 3285 3287
refl 3271
law 3289
subst 3274 3271 3139 3288 3290
subst 3270 3271 3226 3272 3291
refl 3140
law 3293
subst 3269 3139 3226 3292 3294
subst 3145 3227 3148 3267 3295
subst 3145 3148 2136 3225 3296
mp 3141 3142 3297
intro 3298
gen 3299
mp 895 3138 3300
intro 3301
imp 203 83
spec 467 1 1108
spec 466 5 3304
mp 3303 3305 1108
mp 185 1108 3306
intro 3307
dne 3308
intro 3309
gen 3310
gen 3311
mp 886 3302 3312
intro 3313
+ 869 0
= 3315 0
spec 872 0 1108
= 3315 1
+ 0 0
add0 0
law 3320
= 3315 1213
mul0 0
law 3323
refl 3315
law 3325
subst 3322 869 0 3324 3326
subst 3318 3319 0 3321 3327
mp 3316 3317 3328
intro 3329
mp 874 1108 3330
= 1195 875
spec 877 0 1108
= 1195 1
= 1 875
refl 875
law 3336
subst 3335 875 51 1255 3337
subst 3334 51 875 3338 1199
mp 3332 3333 3339
intro 3340
mp 879 3331 3341
intro 3342
mp 882 3314 3343
intro 3344
imp 354 190
+ 843 1
= 3347 17
imp 3348 83
imp 364 3349
imp 3350 83
imp 3351 83
all 3352
imp 3353 83
imp 360 3354
imp 3355 83
imp 3346 3356
imp 3357 83
imp 3358 83
all 3359
spec 305 1 1108
spec 304 353 3361
= 17 858
imp 3363 83
all 3364
imp 3365 83
imp 354 327
= 366 111
imp 3368 83
all 3369
imp 3370 83
imp 3371 83
imp 364 3372
imp 3373 83
imp 360 3374
imp 3375 83
imp 3367 3376
imp 3377 83
imp 3378 83
all 3379
imp 818 83
all 3381
imp 3382 83
spec 348 5 1108
spec 3383 353 3384
= 111 858
imp 3386 83
all 3387
imp 3388 83
= 17 844
spec 3387 5 1108
* 353 17
+ 3392 51
= 1 3393
= 3393 1
imp 354 265
+ 3392 1
= 3397 111
imp 3398 83
imp 364 3399
imp 3400 83
imp 3401 83
all 3402
imp 3403 83
imp 360 3404
imp 3405 83
imp 3396 3406
imp 3407 83
imp 354 264
* 353 111
+ 3410 1
= 3411 126
imp 3412 83
imp 364 3413
imp 3414 83
imp 3415 83
all 3416
imp 3417 83
imp 360 3418
imp 3419 83
imp 3409 3420
imp 3421 83
imp 354 307
= 366 126
imp 3424 83
all 3425
imp 3426 83
imp 3427 83
imp 364 3428
imp 3429 83
imp 360 3430
imp 3431 83
imp 3423 3432
imp 3433 83
imp 3434 3398
imp 3422 3435
= 3397 471
imp 3437 83
imp 364 3438
imp 3439 83
imp 3440 83
all 3441
imp 3442 83
imp 360 3443
imp 3444 83
imp 3396 3445
imp 3446 83
= 1 126
imp 354 3448
= 366 471
imp 3450 83
all 3451
imp 3452 83
imp 3453 83
imp 364 3454
imp 3455 83
imp 360 3456
imp 3457 83
imp 3449 3458
imp 3459 83
= 3347 126
imp 3460 3461
imp 3447 3462
all 3463
= 276 728
imp 3465 83
imp 274 3466
imp 3467 83
imp 3468 83
all 3469
imp 3470 83
imp 270 3471
imp 3472 83
imp 266 3473
imp 3474 83
= 1 471
imp 264 3476
= 310 728
imp 3478 83
all 3479
imp 3480 83
imp 3481 83
imp 249 3482
imp 3483 83
imp 270 3484
imp 3485 83
imp 3477 3486
imp 3487 83
= 250 471
imp 3488 3489
imp 3475 3490
all 3491
all 3492
spec 536 17 1108
spec 3493 353 3494
spec 3464 5 3495
spec 3436 1 3496
mp 3408 3497 1108
mp 3378 3498 1108
= 3393 3397
imp 3434 378
= 111 383
imp 3502 83
all 3503
imp 3504 83
imp 3505 83
all 3501
imp 3506 3507
imp 3507 3506
imp 3509 83
imp 3508 3510
spec 841 17 1108
mp 3508 1108 1108
intro 3513
intro 3514
mp 3511 3512 3515
intro 3516
dne 3517
mp 3506 3518 1108
spec 3501 1 3519
mp 3378 3520 1108
subst 355 1 51 3521 1781
refl 844
law 3523
subst 3500 51 1 3522 3524
subst 3395 3347 17 3499 3525
subst 3394 844 17 3526 3524
mp 3390 3391 3527
intro 3528
mp 3389 1108 3529
intro 3530
gen 3531
mp 3380 3385 3532
intro 3533
dne 3534
mp 3366 1108 3535
intro 3536
gen 3537
mp 3360 3362 3538
intro 3539
dne 3540
intro 3541
mp 863 1108 3542
= 17 383
imp 3544 83
all 3545
imp 3546 83
imp 3547 83
subst 327 5 858 1108 2240
spec 856 1 1108
subst 834 858 5 3549 3550
mp 3548 1108 3551
intro 3552
gen 3553
mp 861 1108 3554
intro 3555
dne 3556
intro 3557
mp 864 3543 3558
intro 3559
gen 3560
mp 868 3345 3561
intro 3562
spec 850 1 1108
imp 855 849
imp 849 855
imp 3566 83
imp 3565 3567
spec 396 858 1108
mp 3565 1108 1108
intro 3570
intro 3571
mp 3568 3569 3572
intro 3573
dne 3574
mp 855 3575 1108
mp 849 3564 3576
intro 3577
gen 3578
mp 857 3563 3579
intro 3580
= 365 3393
imp 3582 83
spec 847 5 1108
spec 3583 1 3584
mp 845 3585 1108
mp 83 1108 3586
intro 3587
gen 3588
mp 847 1108 3589
intro 3590
dne 3591
intro 3592
gen 3593
mp 851 3581 3594
intro 3595
s 3393
+ 3597 1
= 3598 3393
imp 3599 83
all 3600
imp 3601 83
spec 180 844 1108
+ 3393 1
= 3604 3393
imp 3605 83
all 3606
imp 3607 83
+ 3410 51
s 3609
+ 3610 1
= 3611 3609
imp 3612 83
all 3613
imp 3614 83
+ 3609 1
= 3616 5
imp 3617 83
all 3618
imp 3619 83
= 3611 5
imp 3621 83
all 3622
imp 3623 83
imp 3620 3624
imp 3615 3625
* 353 126
+ 3627 51
s 3628
+ 3629 1
= 3630 17
imp 3631 83
all 3632
imp 3633 83
= 3630 5
imp 3635 83
all 3636
imp 3637 83
imp 107 3638
imp 3634 3639
all 3640
s 844
spec 124 3642 1108
spec 3641 844 3643
spec 3626 844 3644
* 353 167
+ 3646 1
= 3647 3393
imp 3648 83
all 3649
imp 3650 83
= 3598 3646
imp 3652 83
all 3653
imp 3654 83
* 353 227
= 3611 3656
imp 3657 83
all 3658
imp 3659 83
+ 3656 1
= 3661 5
imp 3662 83
all 3663
imp 3664 83
imp 3665 3624
imp 3660 3666
* 353 6
spec 3641 3668 3643
spec 3667 844 3669
= 3642 3668
= 3597 1
imp 3672 3624
spec 109 3642 1108
spec 3673 3668 3674
+ 51 3143
+ 51 3676
= 1 3646
= 3646 1
* 1192 1237
+ 51 17
* 1192 3681
= 3682 1
+ 1237 1237
+ 3681 3681
= 3685 1
+ 5 1237
+ 51 3687
+ 17 3681
+ 51 3689
= 3690 215
+ 17 215
+ 51 25
= 3692 3693
+ 111 8
+ 5 112
= 3695 3696
all 3697
spec 34 5 1108
spec 3698 51 3699
spec 3694 5 3700
refl 3688
law 3702
subst 3691 3687 3676 3701 3703
+ 3681 1
= 3705 3693
spec 1241 5 1242
spec 3706 1237 3707
subst 3686 3688 3677 3704 3708
+ 3158 3158
* 51 3681
+ 3711 3711
= 3712 1
+ 1237 3158
+ 3681 3711
= 3715 3705
= 3711 1
+ 875 2460
= 3718 1
+ 51 2460
= 3720 215
refl 3191
law 3722
subst 3721 1269 5 2825 3723
+ 1 2460
= 3718 3725
refl 3188
law 3727
subst 3726 875 51 1255 3728
subst 3719 3191 1237 3724 3729
spec 1267 5 1274
subst 3717 3188 1237 3730 3731
refl 3714
law 3733
subst 3716 3158 1237 3732 3734
+ 1 3711
= 3712 3736
refl 3710
law 3738
subst 3737 3158 1237 3732 3739
subst 3713 3714 3684 3735 3740
spec 1288 1237 1294
subst 3683 3710 3684 3741 3742
subst 3683 3684 3677 3709 3743
* 1192 6
* 1192 167
= 3746 1286
= 167 1
= 25 42
spec 15 5 1108
spec 3749 51 3750
+ 17 51
= 1 3752
= 3752 1
+ 17 0
s 3755
= 3756 192
add0 5
law 3758
refl 2494
law 3760
subst 3757 2493 5 3759 3761
addS 5 0
law 3763
subst 3754 2494 6 3762 3764
refl 2489
law 3766
subst 3753 2489 6 3765 3767
subst 3748 2489 1237 3751 3768
refl 3745
law 3770
subst 3747 6 1237 3769 3771
* 1 167
= 3646 3773
refl 3668
law 3775
subst 3774 353 1192 1208 3776
subst 3679 3745 3680 3772 3777
subst 3679 3680 3677 3744 3778
subst 3678 3668 3677 3779 3776
+ 3676 51
+ 17 17
+ 51 3782
+ 3783 51
= 3784 1
+ 3143 51
+ 51 3786
+ 3782 51
+ 51 3788
= 3789 215
= 3788 1
+ 5 2489
+ 17 3752
= 3793 25
refl 3792
law 3795
subst 3794 2489 1237 3751 3796
+ 3782 1
+ 17 25
= 3798 3799
= 158 3695
all 3801
spec 23 5 1108
spec 3802 5 3803
spec 3800 51 3804
subst 3791 3792 3687 3797 3805
subst 3791 3687 3676 3701 3806
refl 3787
law 3808
subst 3790 3786 3676 3807 3809
+ 3783 1
+ 51 3798
= 3811 3812
spec 1241 3143 1242
spec 3813 51 3814
subst 3785 3787 3677 3810 3815
s 3676
= 1 3784
+ 3676 0
s 3819
+ 3783 0
s 3821
= 3822 192
add0 3676
law 3824
refl 3820
law 3826
subst 3823 3819 3676 3825 3827
addS 3676 0
law 3829
subst 3785 3820 3817 3828 3830
refl 3781
law 3832
subst 3818 3781 3817 3831 3833
= 3597 192
= 3393 1326
= 3392 1
* 1192 5
* 1192 17
= 3839 1
+ 1269 1269
+ 2460 2460
= 3842 1
+ 5 1269
+ 17 2460
= 3845 25
refl 3844
law 3847
subst 3846 1269 5 2825 3848
= 3842 3725
refl 3841
law 3851
subst 3850 1269 5 2825 3852
subst 3843 3844 3143 3849 3853
spec 1288 5 1294
subst 3840 3841 3143 3854 3855
= 3392 1734
refl 843
law 3858
subst 3857 353 1192 1208 3859
subst 3837 3838 3143 3856 3860
subst 3836 843 3143 3861 3524
subst 3395 3786 3676 3807 3862
refl 3642
law 3864
subst 3835 844 3676 3863 3865
subst 3672 3817 3781 3834 3866
subst 3672 3781 3677 3816 3867
subst 3672 3677 3668 3780 3868
mp 3671 3675 3869
mp 3655 3670 3870
= 3347 3393
imp 3872 83
all 3873
imp 3874 83
= 3647 843
imp 3876 83
all 3877
imp 3878 83
= 3661 3392
imp 3880 83
all 3881
imp 3882 83
= 3397 5
imp 3884 83
all 3885
imp 3886 83
imp 3887 3665
imp 3883 3888
* 353 469
+ 3890 1
= 3891 17
imp 3892 83
all 3893
imp 3894 83
= 3891 5
imp 3896 83
all 3897
imp 3898 83
imp 107 3899
imp 3895 3900
all 3901
spec 124 3668 1108
spec 3902 365 3903
spec 3889 844 3904
= 3661 843
imp 3906 83
all 3907
imp 3908 83
imp 1425 3909
imp 1096 3910
= 3397 843
imp 3912 83
all 3913
imp 3914 83
imp 107 3915
imp 1096 3916
all 3917
= 3397 147
imp 3919 83
all 3920
imp 3921 83
imp 107 3922
imp 1640 3923
all 3924
all 3925
spec 156 353 1108
spec 3926 353 3927
spec 3918 6 3928
spec 3911 1 3929
spec 91 353 1108
mp 1096 3930 3931
mp 185 3932 3306
mp 3879 3905 3933
= 843 1
imp 3935 3887
spec 109 365 1108
spec 3936 844 3937
mp 845 3938 1108
mp 3875 3934 3939
mp 3651 3871 3940
mp 3602 3645 3941
spec 91 844 1108
mp 3608 3942 3943
mp 3602 3603 3944
mp 83 1108 3945
intro 3946
s 3392
+ 3948 1
= 3949 3392
imp 3950 83
all 3951
imp 3952 83
spec 180 843 1108
= 3397 3392
imp 3955 83
all 3956
imp 3957 83
s 3410
+ 3959 1
= 3960 3410
imp 3961 83
all 3962
imp 3963 83
= 3411 5
imp 3965 83
all 3966
imp 3967 83
= 3960 5
imp 3969 83
all 3970
imp 3971 83
imp 3968 3972
imp 3964 3973
s 3627
+ 3975 1
= 3976 17
imp 3977 83
all 3978
imp 3979 83
= 3976 5
imp 3981 83
all 3982
imp 3983 83
imp 107 3984
imp 3980 3985
all 3986
s 843
spec 124 3988 1108
spec 3987 843 3989
spec 3974 843 3990
= 3347 3392
imp 3992 83
all 3993
imp 3994 83
= 3949 843
imp 3996 83
all 3997
imp 3998 83
= 3960 3392
imp 4000 83
all 4001
imp 4002 83
imp 3887 3972
imp 4003 4004
spec 3987 365 3989
spec 4005 843 4006
= 3988 365
= 3948 1
imp 4009 3972
spec 109 3988 1108
spec 4010 365 4011
= 1 843
refl 365
law 4014
subst 4013 365 844 1108 4015
subst 3394 844 3676 3863 3524
s 3143
= 1 3788
+ 3143 0
s 4020
+ 3782 0
s 4022
= 4023 192
add0 3143
law 4025
refl 4021
law 4027
subst 4024 4020 3143 4026 4028
addS 3143 0
law 4030
subst 3791 4021 4018 4029 4031
refl 3786
law 4033
subst 4019 3786 4018 4032 4034
= 3948 192
refl 3988
law 4037
subst 4036 843 3143 3861 4038
subst 4009 4018 3786 4035 4039
subst 4009 3786 3676 3807 4040
subst 4009 3676 844 4017 4041
subst 4009 844 365 4016 4042
mp 4008 4012 4043
mp 3999 4007 4044
spec 3918 1 3928
spec 3917 5 4046
mp 1096 4047 3931
mp 203 4048 1108
mp 3995 4045 4049
mp 3953 3991 4050
spec 91 843 1108
mp 3958 4051 4052
mp 3953 3954 4053
mp 83 1108 4054
intro 4055
mp 3303 3947 4056
intro 4057
dne 4058
intro 4059
gen 4060
gen 4061
mp 848 3596 4062
intro 4063
imp 3378 379
spec 381 5 1108
spec 4065 1 4066
mp 377 4067 1108
= 365 17
imp 4069 83
all 4070
imp 4071 83
imp 3547 4072
imp 4072 3547
imp 4074 83
imp 4073 4075
spec 396 5 1108
mp 4074 1108 1108
intro 4078
intro 4079
mp 4076 4077 4080
intro 4081
dne 4082
imp 190 4072
imp 4072 190
imp 4085 83
imp 4084 4086
= 365 111
imp 4088 83
all 4089
imp 4090 83
imp 190 4091
imp 4091 190
imp 4093 83
imp 4092 4094
imp 4095 83
imp 3378 4096
= 70 126
imp 4098 83
all 4099
imp 4100 83
imp 190 4101
imp 4101 190
imp 4103 83
imp 4102 4104
imp 4105 83
imp 818 4106
all 4107
spec 796 5 1108
spec 4108 353 4109
spec 4097 1 4110
mp 377 4111 1108
mp 4084 1108 1108
intro 4113
intro 4114
mp 4087 4112 4115
intro 4116
dne 4117
mp 190 4118 1108
mp 4072 4083 4119
mp 3547 1108 4120
intro 4121
mp 191 4068 4122
intro 4123
gen 4124
intro 4125
mp 837 1108 4126
imp 377 83
all 4128
spec 348 1 1108
spec 347 353 4130
= 0 51
= 215 51
imp 4133 83
all 4134
imp 4135 83
spec 1746 51 1747
spec 225 0 1108
mp 4136 4137 4138
imp 3378 378
spec 4140 1 1108
mp 377 4141 1108
imp 3378 190
all 4143
imp 3547 4144
imp 4144 3547
imp 4146 83
imp 4145 4147
spec 832 5 1108
mp 4145 1108 1108
intro 4150
intro 4151
mp 4148 4149 4152
intro 4153
dne 4154
mp 3547 4155 1108
spec 4143 1 4156
mp 377 4157 1108
subst 355 1 0 4158 1781
subst 1718 1 51 4142 4159
mp 4132 4139 4160
mp 83 1108 4161
intro 4162
gen 4163
mp 4129 4131 4164
intro 4165
dne 4166
intro 4167
intro 4168
mp 838 4127 4169
intro 4170
gen 4171
mp 842 4064 4172
intro 4173
+ 17 843
+ 0 365
= 4175 4176
imp 4177 83
all 4178
imp 4179 83
imp 4180 83
all 4181
imp 4182 83
+ 111 69
+ 0 70
= 4184 4185
imp 4186 83
all 4187
imp 4188 83
imp 4189 83
all 4190
imp 4191 83
imp 344 190
all 4193
imp 219 4194
imp 4192 4195
spec 824 1 1108
spec 823 0 4197
spec 4196 353 4198
imp 391 4183
spec 594 353 1108
spec 4200 1 4201
mp 391 4202 1132
mp 4183 4199 4203
= 1192 353
spec 358 51 1108
mp 4205 4206 1209
intro 4207
mp 360 4204 4208
intro 4209
mp 828 1108 4210
mp 393 1108 1108
intro 4212
intro 4213
mp 395 1125 4214
intro 4215
dne 4216
imp 4183 391
spec 440 353 1108
spec 4218 1 4219
+ 111 843
= 4221 4176
imp 4222 83
all 4223
imp 4224 83
imp 4225 83
all 4226
imp 4227 83
+ 126 843
+ 17 365
= 4229 4230
imp 4231 83
all 4232
imp 4233 83
imp 4234 83
all 4235
imp 4236 83
spec 4143 1 1108
mp 377 4238 1108
+ 111 365
= 4175 4240
imp 4241 83
all 4242
imp 4243 83
imp 4244 83
all 4245
imp 4246 83
= 4221 4230
imp 4248 83
all 4249
imp 4250 83
imp 4251 83
all 4252
imp 4253 83
imp 4254 4247
all 4255
spec 464 353 1108
spec 4256 1 4257
spec 4255 5 4258
+ 126 365
= 4175 4260
imp 4261 83
all 4262
imp 4263 83
imp 4264 83
all 4265
imp 4266 83
imp 3378 4267
+ 471 309
= 426 4269
imp 4270 83
all 4271
imp 4272 83
imp 4273 83
all 4274
imp 4275 83
imp 818 4276
all 4277
spec 548 5 1108
spec 4278 353 4279
spec 4268 1 4280
mp 377 4281 1108
mp 4247 4259 4282
subst 4237 1 0 4239 4283
mp 4228 1108 4284
intro 4285
gen 4286
mp 4129 4131 4287
intro 4288
dne 4289
mp 4183 4220 4290
mp 391 4217 4291
intro 4292
mp 829 4211 4293
intro 4294
gen 4295
mp 833 4174 4296
intro 4297
= 168 126
imp 4299 83
all 4300
imp 4301 83
imp 274 103
imp 4302 4303
imp 651 4304
all 4305
spec 641 5 1108
spec 4306 1 4307
spec 639 17 4308
+ 471 147
= 4310 538
imp 4311 83
all 4312
imp 4313 83
imp 4314 83
all 4315
imp 4316 83
+ 728 444
= 443 4318
imp 4319 83
all 4320
imp 4321 83
imp 4322 83
all 4323
imp 4324 83
+ 728 442
= 4326 445
imp 4327 83
all 4328
imp 4329 83
imp 4330 83
all 4331
imp 4332 83
imp 4333 452
imp 4325 4334
+ 126 729
+ 111 731
= 4336 4337
imp 4338 83
all 4339
imp 4340 83
imp 4341 83
all 4342
imp 4343 83
+ 111 729
+ 17 731
= 4345 4346
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
= 4336 4346
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
imp 4353 4360
imp 4344 4361
all 4362
all 4363
spec 663 5 1108
spec 4364 1 4365
spec 661 111 4366
spec 4335 17 4367
imp 264 3448
= 310 471
imp 4370 83
all 4371
imp 4372 83
imp 4373 83
imp 249 4374
imp 4375 83
imp 270 4376
imp 4377 83
imp 4369 4378
imp 4379 83
= 453 4318
imp 4381 83
all 4382
imp 4383 83
imp 4384 83
all 4385
imp 4386 83
imp 4380 4387
imp 265 3476
= 333 728
imp 4390 83
all 4391
imp 4392 83
imp 4393 83
imp 332 4394
imp 4395 83
imp 297 4396
imp 4397 83
imp 4389 4398
imp 4399 83
+ 2776 309
= 426 4401
imp 4402 83
all 4403
imp 4404 83
imp 4405 83
all 4406
imp 4407 83
imp 4400 4408
all 4409
spec 548 111 1108
spec 4410 5 4411
spec 4388 1 4412
mp 818 4413 1108
mp 4276 4368 4414
mp 4317 4415 1108
mp 545 4309 4416
mp 815 1108 1108
intro 4418
intro 4419
mp 817 1108 4420
intro 4421
dne 4422
= 215 227
imp 4424 83
all 4425
imp 4426 83
= 215 469
imp 4428 83
all 4429
imp 4430 83
imp 1521 219
imp 4431 4432
spec 1753 167 1754
spec 4433 5 4434
= 2 111
imp 4436 83
all 4437
imp 4438 83
imp 96 225
spec 174 0 1108
spec 4440 17 4441
spec 96 17 1108
mp 4439 4442 4443
mp 4427 4435 4444
mp 1562 4445 1108
mp 297 4423 4446
mp 813 4447 2056
intro 4448
dne 4449
mp 332 4417 4450
mp 1562 4451 1108
intro 4452
gen 4453
intro 4454
intro 4455
gen 4456
gen 4457
gen 4458
mp 825 4298 4459
intro 4460
+ 126 147
= 4462 427
imp 4463 83
all 4464
imp 4465 83
imp 4466 83
all 4467
imp 4468 83
+ 0 444
= 453 4470
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
all 4475
imp 4476 83
imp 4477 415
spec 440 5 1108
spec 4478 17 4479
+ 471 442
= 4481 445
imp 4482 83
all 4483
imp 4484 83
imp 4485 83
all 4486
imp 4487 83
+ 17 562
= 4489 575
imp 4490 83
all 4491
imp 4492 83
imp 4493 83
all 4494
imp 4495 83
imp 651 4496
all 4497
spec 464 5 1108
spec 4498 1 4499
spec 462 17 4500
+ 471 444
= 453 4502
imp 4503 83
all 4504
imp 4505 83
imp 4506 83
all 4507
imp 4508 83
imp 321 4509
imp 265 3448
= 333 471
imp 4512 83
all 4513
imp 4514 83
imp 4515 83
imp 332 4516
imp 4517 83
imp 297 4518
imp 4519 83
imp 4511 4520
imp 4521 83
+ 728 309
= 426 4523
imp 4524 83
all 4525
imp 4526 83
imp 4527 83
all 4528
imp 4529 83
imp 4522 4530
all 4531
spec 548 17 1108
spec 4532 5 4533
spec 4510 1 4534
mp 344 4535 1108
mp 545 4501 4536
subst 4488 1 0 1108 4537
mp 4469 4480 4538
intro 4539
mp 789 1108 4540
imp 264 190
= 310 0
imp 4543 83
all 4544
imp 4545 83
imp 4546 83
imp 249 4547
imp 4548 83
imp 270 4549
imp 4550 83
imp 4542 4551
imp 4552 83
imp 4553 83
all 4554
imp 781 83
all 4556
imp 4557 83
spec 348 0 1108
spec 4558 5 4559
= 111 0
imp 4561 190
= 215 126
imp 4563 83
all 4564
imp 4565 83
+ 444 5
= 4567 0
imp 4568 83
all 4569
imp 4570 83
imp 4571 83
imp 274 4572
imp 4573 83
imp 4566 4574
imp 4575 83
imp 4562 4576
imp 4577 83
imp 4578 190
spec 783 17 1108
spec 4579 1 4580
mp 4553 4581 1108
= 4481 4470
imp 4583 83
all 4584
imp 4585 83
imp 4586 83
all 4587
imp 4588 83
imp 4589 103
imp 103 4589
imp 4591 83
imp 4590 4592
= 17 126
imp 4561 4594
+ 444 111
= 4596 471
imp 4597 83
all 4598
imp 4599 83
imp 4600 83
imp 2179 4601
imp 4602 83
imp 4566 4603
imp 4604 83
imp 4595 4605
imp 4606 83
+ 728 562
+ 0 565
= 4608 4609
imp 4610 83
all 4611
imp 4612 83
imp 4613 83
all 4614
imp 4615 83
imp 4616 513
imp 513 4616
imp 4618 83
imp 4617 4619
imp 4620 83
imp 4578 4621
imp 4607 4622
= 5 471
imp 692 4624
= 703 728
imp 4626 83
all 4627
imp 4628 83
imp 4629 83
imp 702 4630
imp 4631 83
imp 698 4632
imp 4633 83
imp 4625 4634
imp 4635 83
imp 692 190
= 716 0
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
imp 506 4642
imp 4643 83
imp 698 4644
imp 4645 83
imp 4637 4646
imp 4647 83
+ 2776 729
+ 0 731
= 4649 4650
imp 4651 83
all 4652
imp 4653 83
imp 4654 83
all 4655
imp 4656 83
imp 4657 103
imp 103 4657
imp 4659 83
imp 4658 4660
imp 4661 83
imp 4648 4662
imp 4636 4663
all 4664
= 471 0
= 5 728
imp 4666 4667
= 215 728
imp 4669 83
all 4670
imp 4671 83
= 168 728
imp 4673 83
all 4674
imp 4675 83
+ 731 17
= 4677 2776
imp 4678 83
all 4679
imp 4680 83
imp 4681 83
imp 4676 4682
imp 4683 83
imp 4672 4684
imp 4685 83
imp 4668 4686
imp 4687 83
imp 4666 327
= 7 728
imp 4690 83
all 4691
imp 4692 83
+ 731 5
= 4694 111
imp 4695 83
all 4696
imp 4697 83
imp 4698 83
imp 4693 4699
imp 4700 83
imp 4672 4701
imp 4702 83
imp 4689 4703
imp 4704 83
v n8
* 2776 5
+ 4706 4707
* 2776 1
+ 126 4709
= 4708 4710
imp 4711 83
all 4712
imp 4713 83
imp 4714 83
all 4715
imp 4716 83
imp 4717 103
imp 103 4717
imp 4719 83
imp 4718 4720
imp 4721 83
imp 4705 4722
imp 4688 4723
all 4724
all 4725
= 728 0
imp 4727 693
= 215 2776
imp 4729 83
all 4730
imp 4731 83
= 168 2776
imp 4733 83
all 4734
imp 4735 83
+ 4709 17
= 4737 126
imp 4738 83
all 4739
imp 4740 83
imp 4741 83
imp 4736 4742
imp 4743 83
imp 4732 4744
imp 4745 83
imp 4728 4746
imp 4747 83
imp 4727 327
= 7 2776
imp 4750 83
all 4751
imp 4752 83
+ 4709 5
= 4754 111
imp 4755 83
all 4756
imp 4757 83
imp 4758 83
imp 4753 4759
imp 4760 83
imp 4732 4761
imp 4762 83
imp 4749 4763
imp 4764 83
* 4706 5
+ 471 4766
* 4706 1
+ 126 4768
= 4767 4769
imp 4770 83
all 4771
imp 4772 83
imp 4773 83
all 4774
imp 4775 83
imp 4776 103
imp 103 4776
imp 4778 83
imp 4777 4779
imp 4780 83
imp 4765 4781
imp 4748 4782
all 4783
all 4784
all 4785
spec 750 17 1108
spec 4786 111 4787
spec 4726 0 4788
spec 4665 5 4789
spec 4623 1 4790
mp 764 4791 1108
mp 4553 4792 1108
mp 4590 1108 1108
intro 4794
intro 4795
mp 4593 4793 4796
intro 4797
dne 4798
= 309 126
imp 4800 83
all 4801
imp 4802 83
= 444 5
imp 4804 83
all 4805
imp 4806 83
= 4489 4609
imp 4808 83
all 4809
imp 4810 83
imp 4811 83
all 4812
imp 4813 83
imp 4807 4814
spec 594 17 1108
spec 4815 111 4816
mp 4803 4817 1108
mp 4589 4799 4818
subst 513 1 0 4582 4819
mp 265 1108 4820
intro 4821
gen 4822
mp 4555 4560 4823
intro 4824
dne 4825
intro 4826
mp 790 4541 4827
intro 4828
intro 4829
gen 4830
gen 4831
gen 4832
mp 797 4461 4833
intro 4834
= 0 0
imp 265 4836
+ 70 0
= 4838 0
imp 4839 83
all 4840
imp 4841 83
imp 4842 83
imp 297 4843
imp 4844 83
imp 297 4845
imp 4846 83
imp 4837 4847
imp 4848 83
= 753 0
imp 4850 83
all 4851
imp 4852 83
imp 4853 83
imp 636 4854
imp 4855 83
imp 270 4856
imp 4857 83
imp 266 4858
imp 4859 83
imp 4553 103
imp 4860 4861
imp 4561 265
+ 444 17
= 4864 0
imp 4865 83
all 4866
imp 4867 83
imp 4868 83
imp 4302 4869
imp 4870 83
imp 4566 4871
imp 4872 83
imp 4863 4873
imp 4874 83
imp 4578 103
imp 4875 4876
all 4877
all 4862
all 4879
spec 769 0 1108
spec 4880 5 4881
spec 4878 1 4882
spec 4862 0 4883
mp 781 4884 1108
intro 1768
mp 4837 1108 4886
mp 297 1108 1108
* 5 0
+ 4889 0
= 4890 0
spec 4840 0 1108
* 17 0
+ 4893 0
= 4894 1
= 4894 1213
mul0 5
law 4897
refl 4890
law 4899
subst 4896 4889 0 4898 4900
subst 4895 3319 0 3321 4901
mp 4891 4892 4902
intro 4903
mp 4842 4888 4904
intro 4905
intro 4906
mp 4846 4887 4907
intro 4908
mp 4849 4885 4909
intro 4910
gen 4911
gen 4912
mp 784 4835 4913
intro 4914
imp 2179 755
imp 4916 83
= 4864 471
imp 4918 83
all 4919
imp 4920 83
imp 4921 83
imp 4302 4922
imp 4923 83
= 111 17
imp 496 4919
imp 4926 83
imp 4925 83
imp 103 4928
= 470 471
imp 4930 83
all 4931
imp 4932 83
+ 442 111
= 4934 471
imp 4935 83
imp 4933 4936
imp 4937 83
= 1448 728
imp 4939 83
all 4940
imp 4941 83
+ 1899 126
= 4943 728
imp 4944 83
imp 4942 4945
imp 4946 83
+ 562 1
= 4948 728
imp 4949 83
imp 4693 4950
imp 4951 83
= 126 1
imp 4953 83
imp 37 4954
imp 4955 83
imp 4952 4956
imp 4947 4957
= 1466 2776
imp 4959 83
all 4960
imp 4961 83
* 728 111
+ 4963 471
= 4964 2776
imp 4965 83
imp 4962 4966
imp 4967 83
+ 729 1
= 4969 2776
imp 4970 83
imp 4753 4971
imp 4972 83
= 471 1
imp 4974 83
imp 512 4975
imp 4976 83
imp 4973 4977
imp 4968 4978
all 4979
= 492 4706
imp 4981 83
all 4982
imp 4983 83
* 2776 126
+ 4985 17
= 4986 4706
imp 4987 83
imp 4984 4988
imp 4989 83
= 7 4706
imp 4991 83
all 4992
imp 4993 83
+ 4707 1
= 4995 4706
imp 4996 83
imp 4994 4997
imp 4998 83
= 126 5
imp 5000 514
imp 5001 83
imp 4999 5002
imp 4990 5003
all 5004
all 5005
v n9
= 492 5007
imp 5008 83
all 5009
imp 5010 83
* 4706 111
+ 5012 17
= 5013 5007
imp 5014 83
imp 5011 5015
imp 5016 83
= 7 5007
imp 5018 83
all 5019
imp 5020 83
+ 4766 1
= 5022 5007
imp 5023 83
imp 5021 5024
imp 5025 83
imp 5026 516
imp 5017 5027
all 5028
all 5029
all 5030
v n10
= 498 5032
imp 5033 83
imp 496 5034
imp 5035 83
= 507 5032
imp 5037 83
imp 506 5038
imp 5039 83
imp 5040 516
imp 5036 5041
all 5042
all 5043
all 5044
all 5045
spec 523 471 1108
spec 5046 126 5047
spec 5031 5 5048
spec 5006 111 5049
spec 4980 1 5050
spec 4958 17 5051
mp 4938 5052 1108
mp 4927 5053 1108
mp 4925 1108 1108
intro 5055
intro 5056
mp 4929 5054 5057
intro 5058
dne 5059
intro 5060
mp 496 1108 1108
mp 4918 5062 1108
intro 5063
mp 4927 5061 5064
mp 4925 1108 5065
intro 5066
gen 5067
mp 4920 1108 5068
intro 5069
dne 5070
intro 5071
mp 4921 1108 1108
intro 5073
intro 5074
mp 4923 1108 5075
intro 5076
dne 5077
mp 4921 5072 5078
intro 5079
mp 4302 1108 1108
intro 5081
intro 5082
mp 4923 1108 5083
intro 5084
dne 5085
mp 4302 5080 5086
intro 5087
= 5 126
imp 4561 5089
imp 4566 4924
imp 5091 83
imp 5090 5092
mp 5091 1108 1108
intro 5094
intro 5095
mp 5093 1108 5096
intro 5097
dne 5098
= 0 111
imp 5100 83
= 2 126
imp 5102 83
all 5103
imp 5104 83
spec 1721 111 1722
spec 96 111 1108
mp 5105 5106 5107
subst 190 0 111 1108 1768
mp 4561 1108 5109
intro 5110
mp 5101 5108 5111
mp 4566 5099 5112
mp 4924 5088 5113
intro 5114
mp 2179 1108 1108
mp 754 5116 1108
intro 5117
mp 4917 5115 5118
mp 37 1108 5119
intro 5120
gen 5121
mp 756 1108 5122
intro 5123
dne 5124
intro 5125
mp 757 1108 1108
intro 5127
intro 5128
mp 759 1108 5129
intro 5130
dne 5131
mp 757 5126 5132
intro 5133
mp 636 1108 1108
intro 5135
intro 5136
mp 759 1108 5137
intro 5138
dne 5139
mp 636 5134 5140
intro 5141
mp 761 1108 1108
intro 5143
intro 5144
mp 763 1108 5145
intro 5146
dne 5147
imp 1745 83
spec 1721 17 1722
mp 4439 5150 4443
subst 190 0 17 1108 1768
mp 264 1108 5152
intro 5153
mp 5149 5151 5154
mp 270 5148 5155
mp 760 5142 5156
mp 103 1108 5157
intro 5158
mp 308 1108 1108
intro 5160
intro 5161
mp 320 1108 5162
intro 5163
dne 5164
mp 264 5165 1108
subst 355 1 111 5166 1781
mp 752 1108 1108
intro 5168
intro 5169
mp 763 1108 5170
intro 5171
dne 5172
mp 264 5173 1108
subst 513 111 1 5167 5174
mp 103 1108 5175
intro 5176
mp 1726 5159 5177
intro 5178
dne 5179
intro 5180
intro 5181
gen 5182
gen 5183
gen 5184
gen 5185
mp 770 4915 5186
intro 5187
imp 692 83
+ 126 4707
+ 17 4709
= 5190 5191
imp 5192 83
all 5193
imp 5194 83
imp 5195 83
all 5196
imp 5197 83
= 492 728
imp 5199 83
all 5200
imp 5201 83
imp 4693 513
imp 5202 5203
imp 5198 5204
+ 111 4766
+ 17 4768
= 5206 5207
imp 5208 83
all 5209
imp 5210 83
imp 5211 83
all 5212
imp 5213 83
imp 4753 103
imp 4736 5215
imp 5214 5216
all 5217
spec 641 126 1108
spec 5218 5 5219
spec 5205 1 5220
= 730 4346
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
all 5226
imp 5227 83
+ 471 731
= 4345 5229
imp 5230 83
all 5231
imp 5232 83
imp 5233 83
all 5234
imp 5235 83
+ 728 4709
= 5190 5237
imp 5238 83
all 5239
imp 5240 83
imp 5241 83
all 5242
imp 5243 83
+ 728 4707
= 5245 5191
imp 5246 83
all 5247
imp 5248 83
imp 5249 83
all 5250
imp 5251 83
imp 5252 5198
imp 5244 5253
+ 111 4768
= 4767 5255
imp 5256 83
all 5257
imp 5258 83
imp 5259 83
all 5260
imp 5261 83
= 4767 5207
imp 5263 83
all 5264
imp 5265 83
imp 5266 83
all 5267
imp 5268 83
imp 5214 5269
imp 5262 5270
all 5271
* 5007 5
+ 126 5273
* 5007 1
+ 111 5275
= 5274 5276
imp 5277 83
all 5278
imp 5279 83
imp 5280 83
all 5281
imp 5282 83
+ 111 5273
+ 17 5275
= 5284 5285
imp 5286 83
all 5287
imp 5288 83
imp 5289 83
all 5290
imp 5291 83
= 5274 5285
imp 5293 83
all 5294
imp 5295 83
imp 5296 83
all 5297
imp 5298 83
imp 5292 5299
imp 5283 5300
all 5301
all 5302
spec 663 126 1108
spec 5303 5 5304
spec 5272 111 5305
spec 5254 1 5306
imp 4666 3448
= 4694 471
imp 5309 83
all 5310
imp 5311 83
imp 5312 83
imp 4693 5313
imp 5314 83
imp 4672 5315
imp 5316 83
imp 5308 5317
imp 5318 83
+ 17 4707
= 5320 5237
imp 5321 83
all 5322
imp 5323 83
imp 5324 83
all 5325
imp 5326 83
imp 5319 5327
spec 4410 126 4411
spec 5328 5 5329
mp 714 5330 1108
mp 5236 5307 5331
+ 471 4709
= 5245 5333
imp 5334 83
all 5335
imp 5336 83
imp 5337 83
all 5338
imp 5339 83
+ 471 4707
= 5341 5191
imp 5342 83
all 5343
imp 5344 83
imp 5345 83
all 5346
imp 5347 83
imp 5348 5252
imp 5340 5349
+ 2776 4766
= 5351 5255
imp 5352 83
all 5353
imp 5354 83
imp 5355 83
all 5356
imp 5357 83
= 5351 5207
imp 5359 83
all 5360
imp 5361 83
imp 5362 83
all 5363
imp 5364 83
imp 5214 5365
imp 5358 5366
all 5367
spec 5303 111 5304
spec 5368 17 5369
spec 5350 1 5370
mp 739 5371 1108
+ 17 729
= 5373 732
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
all 5378
imp 5379 83
+ 111 4707
= 5381 5191
imp 5382 83
all 5383
imp 5384 83
imp 5385 83
all 5386
imp 5387 83
+ 111 4709
= 5320 5389
imp 5390 83
all 5391
imp 5392 83
imp 5393 83
all 5394
imp 5395 83
imp 5388 5396
+ 17 4766
= 5398 5255
imp 5399 83
all 5400
imp 5401 83
imp 5402 83
all 5403
imp 5404 83
imp 5214 5405
all 5406
spec 464 126 1108
spec 5407 1 5408
spec 5397 17 5409
imp 4666 307
= 4694 126
imp 5412 83
all 5413
imp 5414 83
imp 5415 83
imp 4693 5416
imp 5417 83
imp 4672 5418
imp 5419 83
imp 5411 5420
imp 5421 83
= 5320 5333
imp 5423 83
all 5424
imp 5425 83
imp 5426 83
all 5427
imp 5428 83
imp 5422 5429
spec 4532 126 4533
spec 5430 1 5431
mp 727 5432 1108
mp 5380 5410 5433
mp 4360 5372 5434
mp 5228 5332 5435
mp 4353 5221 5436
mp 711 1108 1108
intro 5438
intro 5439
mp 713 1108 5440
intro 5441
dne 5442
= 0 126
imp 5444 83
= 2 471
imp 5446 83
all 5447
imp 5448 83
spec 1721 126 1722
spec 96 126 1108
mp 5449 5450 5451
subst 190 0 126 1108 1768
mp 692 1108 5453
intro 5454
mp 5445 5452 5455
mp 698 5443 5456
mp 702 1108 1108
intro 5458
intro 5459
mp 709 5457 5460
intro 5461
dne 5462
mp 702 5437 5463
mp 724 1108 1108
intro 5465
intro 5466
mp 726 1108 5467
intro 5468
dne 5469
mp 698 5470 5456
mp 506 1108 1108
intro 5472
intro 5473
mp 722 5471 5474
intro 5475
dne 5476
mp 506 5464 5477
mp 103 1108 5478
intro 5479
mp 715 1108 1108
intro 5481
intro 5482
mp 726 1108 5483
intro 5484
dne 5485
mp 692 5486 1108
subst 355 1 17 5487 1781
+ 471 675
+ 126 48
= 5489 5490
imp 5491 83
all 5492
imp 5493 83
imp 5494 83
all 5495
imp 5496 83
imp 5497 4925
imp 4925 5497
imp 5499 83
imp 5498 5500
+ 728 675
= 5502 677
imp 5503 83
all 5504
imp 5505 83
imp 5506 83
all 5507
imp 5508 83
imp 5509 4953
imp 4953 5509
imp 5511 83
imp 5510 5512
imp 5513 83
spec 690 111 1108
spec 5514 17 5515
mp 5498 1108 1108
intro 5517
intro 5518
mp 5501 5516 5519
intro 5520
dne 5521
+ 728 69
+ 471 70
= 5523 5524
imp 5525 83
all 5526
imp 5527 83
imp 5528 83
all 5529
imp 5530 83
subst 5531 126 0 1108 1108
mp 5497 5522 5532
subst 4953 17 1 5488 5533
mp 694 1108 1108
intro 5535
intro 5536
mp 713 1108 5537
intro 5538
dne 5539
mp 692 5540 1108
subst 513 111 1 5534 5541
mp 103 1108 5542
intro 5543
mp 5189 5480 5544
intro 5545
dne 5546
intro 5547
mp 740 1108 5548
= 4345 732
imp 5550 83
all 5551
imp 5552 83
imp 5553 83
all 5554
imp 5555 83
= 730 4337
imp 5557 83
all 5558
imp 5559 83
imp 5560 83
all 5561
imp 5562 83
= 5245 4710
imp 5564 83
all 5565
imp 5566 83
imp 5567 83
all 5568
imp 5569 83
imp 5198 5252
imp 5570 5571
spec 5368 5 5369
spec 5572 17 5573
= 5320 4710
imp 5575 83
all 5576
imp 5577 83
imp 5578 83
all 5579
imp 5580 83
imp 5198 5581
spec 5407 5 5408
spec 5582 111 5583
mp 5236 5584 5331
mp 5563 5574 5585
subst 327 5 1 1108 2240
subst 5429 1 5 5587 5433
mp 5556 5586 5588
intro 5589
mp 741 5549 5590
intro 5591
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 751 5188 5599
intro 5600
* 0 17
+ 126 5602
= 5603 1
= 676 1
add0 17
law 5606
= 676 112
refl 677
law 5609
subst 5608 48 0 2320 5610
subst 5605 3755 17 5607 5611
subst 5604 677 17 5612 1108
= 1 5603
= 5603 127
spec 49 5 1108
refl 676
law 5617
subst 5615 675 0 5616 5618
subst 5604 2846 111 2852 5619
subst 5614 676 111 5620 5618
subst 4953 676 17 5613 5621
mp 4925 1108 5622
intro 5623
gen 5624
mp 680 1108 5625
intro 5626
dne 5627
mp 37 1108 5628
intro 5629
gen 5630
mp 683 1108 5631
intro 5632
dne 5633
intro 5634
mp 685 1108 5635
+ 126 675
= 5637 677
imp 5638 83
all 5639
imp 5640 83
imp 5641 83
all 5642
imp 5643 83
+ 17 675
= 5645 677
imp 5646 83
all 5647
imp 5648 83
imp 5649 83
all 5650
imp 5651 83
spec 673 0 1108
spec 5652 5 5653
subst 5644 5 1 1108 5654
intro 5655
mp 686 5636 5656
intro 5657
gen 5658
gen 5659
mp 691 5601 5660
intro 5661
+ 5 4893
+ 5 70
= 5663 5664
imp 5665 83
all 5666
imp 5667 83
spec 670 0 1108
+ 1 4889
= 5670 5670
spec 5666 0 1108
refl 5670
law 5673
mp 5671 5672 5674
intro 5675
mp 5668 5669 5676
intro 5677
gen 5678
gen 5679
mp 674 5662 5680
intro 5681
= 5341 4710
imp 5683 83
all 5684
imp 5685 83
imp 5686 83
all 5687
+ 471 4768
= 5351 5689
imp 5690 83
all 5691
imp 5692 83
imp 5693 83
all 5694
imp 5695 83
+ 4706 5273
+ 728 5275
= 5697 5698
imp 5699 83
all 5700
imp 5701 83
imp 5702 83
all 5703
imp 5704 83
* 4706 132
+ 2776 5706
= 5707 5689
imp 5708 83
all 5709
imp 5710 83
spec 5703 134 1108
* 2776 134
+ 728 5713
* 2776 25
+ 126 5715
= 5714 5716
spec 5709 25 1108
= 5707 1
* 2776 111
+ 728 5720
+ 5721 4707
* 4706 126
+ 2776 5723
* 4706 17
+ 5724 5725
= 5726 1
* 2776 17
+ 471 5728
+ 5729 4707
+ 728 5012
+ 5731 5725
= 5732 1
+ 5341 5728
+ 728 5725
+ 5735 5012
= 5736 1
+ 4710 5728
+ 4767 5012
= 5739 1
* 1 2776
* 17 2776
+ 5742 126
+ 5741 5743
* 4706 134
+ 471 5745
= 1 5746
= 5746 1
+ 5741 5742
+ 126 5749
* 5 4706
* 111 4706
+ 5751 5752
+ 471 5753
= 5754 1
+ 126 5742
+ 5741 5756
+ 471 5752
+ 5751 5758
+ 5751 1
= 5759 5760
+ 1 471
= 1894 5762
spec 15 126 1108
spec 5763 5742 5764
refl 5757
law 5766
subst 5761 5756 5743 5765 5767
+ 471 5760
+ 5751 1894
= 5769 5770
+ 728 8
+ 5 2012
= 5772 5773
all 5774
spec 34 126 1108
spec 5775 5741 5776
spec 5771 5742 5777
subst 5755 5757 5744 5768 5778
= 5746 1894
= 5745 1
* 2776 42
* 4706 623
= 5783 1
+ 4709 5728
+ 4766 5012
= 5786 1
+ 5741 5728
+ 5751 5012
= 5789 5760
* 1 4706
= 4768 5791
spec 66 2776 1108
spec 5792 17 5793
refl 5788
law 5795
subst 5790 5728 5742 5794 5796
+ 1 5012
= 5786 5798
spec 5792 1 5793
refl 5785
law 5801
subst 5799 4709 5741 5800 5802
subst 5787 5788 5749 5797 5803
* 4706 8
+ 4766 4768
= 5805 5806
* 5007 8
+ 5273 5275
= 5808 5809
all 5810
spec 74 2776 1108
spec 5811 1 5812
spec 5807 17 5813
subst 5784 5785 5749 5804 5814
= 5745 4768
+ 1 111
= 112 5817
spec 15 17 1108
spec 5818 1 5819
refl 5715
law 5821
subst 5816 25 42 5820 5822
subst 5781 5782 5749 5815 5823
refl 5716
law 5825
subst 5780 5715 5749 5824 5826
subst 5748 5750 5744 5779 5827
subst 5747 5716 5744 5828 5826
+ 5741 126
+ 5830 5742
+ 5751 471
+ 5832 5752
= 5833 1
+ 5832 1
= 5835 5770
* 17 5007
+ 5837 5
+ 5838 1
+ 5837 8
= 5839 5840
all 5841
spec 23 5741 1108
spec 5842 126 5843
spec 5836 5742 5844
subst 5834 5757 5744 5768 5845
+ 5830 5728
+ 5832 5012
= 5848 5835
refl 5847
law 5850
subst 5849 5728 5742 5794 5851
= 5739 5798
= 4767 1
+ 126 5741
spec 5763 5741 5764
= 4767 1894
refl 4710
law 5858
subst 5857 4709 5741 5800 5859
subst 5854 5855 5830 5856 5860
refl 5738
law 5862
subst 5853 4710 5830 5861 5863
subst 5740 5847 5831 5852 5864
subst 5740 5831 5744 5846 5865
subst 5740 5744 5716 5829 5866
= 5736 5798
refl 5734
law 5869
subst 5868 5341 4710 1108 5870
subst 5737 5738 5716 5867 5871
* 5 2776
+ 5742 471
+ 5873 5874
= 1 5736
+ 5873 471
+ 5877 5742
* 17 4706
+ 5879 728
+ 5880 5752
= 5881 1
+ 471 5742
+ 5873 5883
+ 728 5752
+ 5879 5885
+ 5879 1
= 5886 5887
+ 1 728
= 2012 5889
spec 15 471 1108
spec 5890 5742 5891
refl 5884
law 5893
subst 5888 5883 5874 5892 5894
+ 5880 1
+ 5879 2012
= 5896 5897
* 111 5007
+ 5899 5
+ 5900 1
+ 5899 8
= 5901 5902
all 5903
spec 23 5873 1108
spec 5904 471 5905
spec 5898 5742 5906
subst 5882 5884 5875 5895 5907
+ 5877 5728
+ 5880 5012
= 5910 5896
refl 5909
law 5912
subst 5911 5728 5742 5794 5913
= 5735 1
+ 471 5873
spec 5890 5873 5891
= 5735 2012
spec 5792 5 5793
refl 5341
law 5920
subst 5918 4707 5873 5919 5921
subst 5915 5916 5877 5917 5922
subst 5868 5341 5877 5923 5870
subst 5737 5909 5878 5914 5924
subst 5737 5878 5875 5908 5925
subst 5876 5734 5875 5926 5870
+ 5874 5873
+ 5752 728
+ 5929 5879
= 5930 1
+ 5742 5877
+ 5752 5887
+ 5752 1
+ 5879 5934
= 5933 5935
* 126 5007
+ 5937 8
+ 5937 1
+ 5 5939
= 5938 5940
all 5941
spec 34 5742 1108
spec 5942 5873 5943
spec 5936 471 5944
+ 5742 5916
+ 728 5879
+ 5752 5947
= 5948 5934
refl 5946
law 5950
subst 5949 5916 5877 5917 5951
+ 5929 1
+ 5752 2012
= 5953 5954
+ 5937 5
+ 5956 1
= 5957 5938
all 5958
spec 23 5742 1108
spec 5959 471 5960
spec 5955 5873 5961
subst 5931 5946 5932 5952 5962
subst 5931 5932 5875 5945 5963
+ 5874 4707
+ 5929 5725
= 5966 5953
refl 5965
law 5968
subst 5967 4707 5873 5919 5969
+ 1 5725
= 5732 5971
= 5731 1
= 5731 2012
refl 5729
law 5975
subst 5974 5728 5742 5794 5976
subst 5973 5883 5874 5892 5977
refl 5730
law 5979
subst 5972 5729 5874 5978 5980
subst 5733 5965 5928 5970 5981
subst 5733 5928 5875 5964 5982
subst 5733 5875 5734 5927 5983
subst 5733 5734 5716 5872 5984
= 5726 5971
refl 5722
law 5987
subst 5986 5721 5729 1108 5988
subst 5727 5730 5716 5985 5989
* 111 2776
+ 5991 728
+ 5873 5992
= 1 5726
+ 5992 5873
* 126 4706
+ 5996 2776
+ 5997 5879
= 5998 1
+ 5873 728
+ 5991 6000
+ 5996 5887
+ 5996 1
+ 5879 6003
= 6002 6004
* 471 5007
+ 6006 8
+ 6006 1
+ 5 6008
= 6007 6009
all 6010
spec 34 5991 1108
spec 6011 5873 6012
spec 6005 728 6013
+ 728 5873
+ 5991 6015
+ 2776 5879
+ 5996 6017
= 6018 6003
+ 2776 1
+ 1 2776
= 6020 6021
spec 15 728 1108
spec 6022 5873 6023
refl 6016
law 6025
subst 6019 6015 6000 6024 6026
+ 5997 1
+ 5996 6020
= 6028 6029
+ 6006 5
+ 6031 1
= 6032 6007
all 6033
spec 23 5991 1108
spec 6034 728 6035
spec 6030 5873 6036
subst 5999 6016 6001 6027 6037
subst 5999 6001 5993 6014 6038
+ 5992 4707
+ 5997 5725
= 6041 6028
refl 6040
law 6043
subst 6042 4707 5873 5919 6044
= 5724 1
+ 728 5991
spec 6022 5991 6023
= 5724 6020
spec 5792 111 5793
refl 5721
law 6051
subst 6049 5720 5991 6050 6052
subst 6046 6047 5992 6048 6053
subst 5986 5721 5992 6054 5988
subst 5727 6040 5995 6045 6055
subst 5727 5995 5993 6039 6056
subst 5994 5722 5993 6057 5988
+ 5873 5991
+ 728 6059
+ 5879 5996
+ 2776 6061
= 6062 1
+ 5873 6047
+ 2776 5996
+ 5879 6065
= 6066 5887
refl 6064
law 6068
subst 6067 6047 5992 6048 6069
+ 2776 5887
+ 5879 6020
= 6071 6072
+ 4706 8
+ 4706 1
+ 5 6075
= 6074 6076
all 6077
spec 34 728 1108
spec 6078 5873 6079
spec 6073 5991 6080
subst 6063 6064 5993 6070 6081
= 5707 6020
= 5706 1
* 2776 623
* 4706 561
= 6086 1
+ 4707 5720
+ 5725 5723
= 6089 1
+ 5873 5720
+ 5879 5723
= 6092 5887
refl 6091
law 6094
subst 6093 5720 5991 6050 6095
+ 1 5723
= 6089 6097
refl 6088
law 6099
subst 6098 4707 5873 5919 6100
subst 6090 6091 6059 6096 6101
* 4706 25
+ 5725 4768
= 6103 6104
spec 5811 5 5812
spec 6105 111 6106
subst 6087 6088 6059 6102 6107
= 5706 4768
spec 2840 5 2841
refl 5713
law 6111
subst 6109 134 623 6110 6112
subst 6084 6085 6059 6108 6113
refl 5714
law 6115
subst 6083 5713 6059 6114 6116
subst 5719 6060 5993 6082 6117
subst 5719 5993 5722 6058 6118
subst 5719 5722 5716 5990 6119
mp 5717 5718 6120
intro 6121
mp 5711 5712 6122
intro 6123
mp 5705 1108 6124
intro 6125
gen 6126
mp 5685 1108 6127
intro 6128
dne 6129
mp 5696 1108 6130
intro 6131
gen 6132
mp 5688 1108 6133
intro 6134
dne 6135
mp 5570 1108 6136
intro 6137
gen 6138
mp 578 1108 6139
intro 6140
dne 6141
mp 5563 1108 6142
intro 6143
gen 6144
mp 581 1108 6145
intro 6146
dne 6147
intro 6148
intro 6149
gen 6150
gen 6151
gen 6152
gen 6153
mp 664 5682 6154
intro 6155
imp 1412 513
imp 120 6157
spec 213 5 1108
spec 6158 1 6159
+ 5 126
= 492 6161
imp 6162 83
all 6163
imp 6164 83
imp 6165 120
imp 658 6166
+ 5 471
= 168 6168
imp 6169 83
all 6170
imp 6171 83
imp 6172 107
imp 4353 6173
all 6174
spec 631 17 1108
spec 6175 5 6176
spec 6167 1 6177
mp 452 6178 1108
= 112 623
imp 6180 83
all 6181
imp 6182 83
imp 1917 1425
imp 2179 6184
spec 1662 17 1663
spec 6185 42 6186
mp 636 6187 1108
spec 6181 1 1108
mp 3749 6189 5820
intro 6190
mp 6183 6188 6191
mp 627 6179 6192
mp 107 6160 6193
= 7 564
imp 6195 83
all 6196
imp 6197 83
= 168 6161
imp 6199 83
all 6200
imp 6201 83
imp 6202 107
imp 651 6203
spec 6175 1 6176
spec 6204 5 6205
+ 126 565
= 4489 6207
imp 6208 83
all 6209
imp 6210 83
imp 6211 83
all 6212
imp 6213 83
imp 658 6214
= 5373 4337
imp 6216 83
all 6217
imp 6218 83
imp 6219 83
all 6220
imp 6221 83
imp 4353 6222
all 6223
spec 464 17 1108
spec 6224 5 6225
spec 6215 1 6226
mp 452 6227 1108
mp 461 6206 6228
= 112 564
imp 6230 83
all 6231
imp 6232 83
imp 1917 185
imp 4302 6234
+ 5 17
spec 2475 17 2477
spec 6235 6236 6237
mp 249 6238 1108
= 18 6236
spec 6231 5 1108
spec 5818 5 5819
mp 6240 6241 6242
intro 6243
mp 6233 6239 6244
mp 6198 6229 6245
mp 203 6194 6246
intro 6247
intro 6248
intro 6249
gen 6250
gen 6251
gen 6252
mp 642 6156 6253
intro 6254
+ 623 1
= 6256 17
imp 6257 83
all 6258
imp 6259 83
= 492 561
imp 6261 83
all 6262
imp 6263 83
+ 561 1
= 6265 5
imp 6266 83
all 6267
imp 6268 83
imp 6269 1425
imp 6264 6270
spec 1662 42 1663
spec 6271 5 6272
mp 627 6273 1108
imp 185 6269
imp 651 6275
+ 17 471
+ 6277 1
= 6278 5
imp 6279 83
all 6280
imp 6281 83
imp 185 6282
imp 4353 6283
all 6284
spec 621 17 1108
spec 6285 1 6286
spec 6276 5 6287
mp 461 6288 6228
mp 199 2384 1108
mp 332 6289 6290
mp 6260 6274 6291
mp 2388 2389 6292
intro 6293
dne 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
mp 632 6255 6300
intro 6301
= 112 227
imp 6303 83
all 6304
imp 6305 83
imp 1425 120
imp 6306 6307
= 127 17
imp 6309 83
all 6310
imp 6311 83
imp 107 1917
imp 6312 6313
all 6314
spec 124 5 1108
spec 6315 6 6316
spec 6308 1 6317
mp 3100 6318 3114
mp 185 6319 1108
+ 111 126
+ 6321 1
= 6322 17
imp 6323 83
all 6324
imp 6325 83
= 158 17
imp 6327 83
all 6328
imp 6329 83
= 6322 134
imp 6331 83
all 6332
imp 6333 83
+ 126 471
+ 6335 1
= 6336 132
imp 6337 83
all 6338
imp 6339 83
= 133 5
imp 6341 83
all 6342
imp 6343 83
= 6336 5
imp 6345 83
all 6346
imp 6347 83
imp 6344 6348
imp 6340 6349
+ 471 728
+ 6351 1
= 6352 17
imp 6353 83
all 6354
imp 6355 83
= 6352 5
imp 6357 83
all 6358
imp 6359 83
imp 107 6360
imp 6356 6361
all 6362
spec 124 564 1108
spec 6363 25 6364
spec 6350 5 6365
= 1894 5
imp 6367 83
all 6368
imp 6369 83
+ 126 5
= 6336 6371
imp 6372 83
all 6373
imp 6374 83
imp 6370 6375
imp 1994 6376
+ 471 17
+ 6378 1
+ 471 5
= 6379 6380
imp 6381 83
all 6382
imp 6383 83
imp 107 6384
imp 2004 6385
all 6386
+ 728 17
+ 6388 1
= 6389 134
imp 6390 83
all 6391
imp 6392 83
imp 107 6393
imp 2016 6394
all 6395
all 6396
spec 143 17 1108
spec 6397 17 6398
spec 6387 111 6399
spec 6377 1 6400
mp 1990 6401 2031
= 565 5
imp 6403 83
all 6404
imp 6405 83
imp 191 6370
imp 6406 6407
spec 559 111 1108
spec 6408 1 6409
+ 132 565
= 574 6411
imp 6412 83
all 6413
imp 6414 83
imp 6415 83
all 6416
imp 6417 83
imp 6418 4807
imp 4807 6418
imp 6420 83
imp 6419 6421
+ 6378 731
= 730 6423
imp 6424 83
all 6425
imp 6426 83
imp 6427 83
all 6428
imp 6429 83
imp 6430 6406
imp 6406 6430
imp 6432 83
imp 6431 6433
imp 6434 83
+ 596 4709
= 5381 6436
imp 6437 83
all 6438
imp 6439 83
imp 6440 83
all 6441
imp 6442 83
= 731 5
imp 6444 83
all 6445
imp 6446 83
imp 6443 6447
imp 6447 6443
imp 6449 83
imp 6448 6450
imp 6451 83
all 6452
spec 611 111 1108
spec 6453 17 6454
spec 6435 1 6455
mp 6419 1108 1108
intro 6457
intro 6458
mp 6422 6456 6459
intro 6460
dne 6461
= 1 134
refl 25
law 6464
subst 6463 25 5 1108 6465
subst 5228 5 25 6466 1108
mp 6418 6462 6467
mp 4807 6410 6468
mp 191 6469 1108
mp 1917 6402 6470
mp 6334 6366 6471
= 134 1
imp 6473 6344
spec 109 25 1108
spec 6474 5 6475
mp 104 6476 1108
mp 6330 6472 6477
intro 6478
= 111 1
imp 6480 83
imp 1521 6481
spec 188 17 1108
spec 6482 5 6483
mp 1562 6484 1108
= 2846 1
= 2846 112
subst 355 1 0 1108 1781
refl 3755
law 6489
subst 6487 0 1 6488 6490
subst 6486 25 5 1108 6491
= 1 2846
subst 6493 3755 17 5607 6490
subst 6480 3755 5 6492 6494
mp 37 6485 6495
intro 6496
mp 191 6479 6497
mp 6326 1108 6498
intro 6499
gen 6500
mp 106 6320 6501
intro 6502
dne 6503
intro 6504
intro 6505
gen 6506
gen 6507
gen 6508
mp 622 6302 6509
intro 6510
imp 4814 4807
spec 440 17 1108
spec 6512 1 6513
+ 596 442
+ 2846 444
= 6515 6516
imp 6517 83
all 6518
imp 6519 83
imp 6520 83
all 6521
imp 6522 83
+ 564 562
+ 3755 565
= 6524 6525
imp 6526 83
all 6527
imp 6528 83
imp 6529 83
all 6530
imp 6531 83
= 643 4609
imp 6533 83
all 6534
imp 6535 83
imp 6536 83
all 6537
imp 6538 83
imp 6532 6539
+ 561 729
+ 564 731
= 6541 6542
imp 6543 83
all 6544
imp 6545 83
imp 6546 83
all 6547
imp 6548 83
imp 6549 4344
all 6550
+ 561 4707
+ 564 4709
= 6552 6553
imp 6554 83
all 6555
imp 6556 83
imp 6557 83
all 6558
imp 6559 83
= 5190 5389
imp 6561 83
all 6562
imp 6563 83
imp 6564 83
all 6565
imp 6566 83
imp 6560 6567
all 6568
all 6569
spec 586 17 1108
spec 6570 1 6571
spec 6551 0 6572
spec 6540 5 6573
+ 126 111
+ 6575 562
= 6576 644
imp 6577 83
all 6578
imp 6579 83
imp 6580 83
all 6581
imp 6582 83
= 1 3755
refl 2493
law 6585
subst 6584 2493 5 3759 6586
refl 8
law 6588
spec 6215 8 6226
mp 604 6590 1108
subst 6214 8 8 6589 6591
subst 6583 5 2493 6587 6592
mp 6523 6574 6593
mp 4477 6514 6594
intro 6595
mp 605 1108 6596
= 6515 454
imp 6598 83
all 6599
imp 6600 83
imp 6601 83
all 6602
imp 6603 83
+ 6575 565
= 4489 6605
imp 6606 83
all 6607
imp 6608 83
imp 6609 83
all 6610
imp 6611 83
imp 6583 6612
spec 6224 8 6225
spec 6613 5 6614
+ 2848 565
= 4489 6616
imp 6617 83
all 6618
imp 6619 83
imp 6620 83
all 6621
imp 6622 83
imp 6539 6532
imp 4344 6549
all 6625
imp 6567 6560
all 6627
all 6628
spec 591 17 1108
spec 6629 1 6630
spec 6626 0 6631
spec 6624 5 6632
spec 4815 1 4816
mp 415 6634 1108
mp 4477 6633 6635
subst 6623 8 8 6589 6636
subst 6583 2493 5 3759 6637
mp 6604 6615 6638
intro 6639
mp 606 6597 6640
intro 6641
gen 6642
gen 6643
gen 6644
mp 612 6511 6645
intro 6646
= 443 4470
imp 6648 83
all 6649
imp 6650 83
imp 6651 83
all 6652
imp 6653 83
* 111 0
+ 17 6655
= 6656 427
imp 6657 83
all 6658
imp 6659 83
spec 6652 0 1108
= 5663 4185
spec 6658 1 1108
= 6656 1
= 147 1
+ 0 147
= 1 6666
= 6666 1
+ 0 1734
spec 3 1734 1108
= 6666 2
* 1 111
= 309 6672
spec 66 17 1108
spec 6673 1 6674
refl 4185
law 6676
subst 6671 70 1734 6675 6677
subst 6668 6669 1734 6670 6678
subst 6667 4185 1734 6679 6677
subst 6665 1734 4185 6680 6675
= 1 147
refl 70
law 6683
subst 6682 70 5 1108 6684
subst 513 70 4185 6681 6685
= 6656 25
mul0 17
law 6688
refl 5663
law 6690
subst 6687 4893 0 6689 6691
subst 6664 2493 5 3759 6692
subst 6664 5 4185 6686 6693
mp 6662 6663 6694
intro 6695
mp 6660 6661 6696
intro 6697
mp 6654 1108 6698
intro 6699
gen 6700
mp 437 1108 6701
intro 6702
dne 6703
intro 6704
gen 6705
gen 6706
mp 595 6647 6707
intro 6708
+ 111 471
+ 6710 729
+ 6321 731
= 6711 6712
imp 6713 83
all 6714
imp 6715 83
imp 6716 83
all 6717
imp 6718 83
+ 126 728
+ 6720 4707
+ 6335 4709
= 6721 6722
imp 6723 83
all 6724
imp 6725 83
imp 6726 83
all 6727
imp 6728 83
+ 6710 2017
= 6730 6712
imp 6731 83
all 6732
imp 6733 83
spec 6727 5 1108
spec 6732 1 1108
= 6730 1
+ 17 574
+ 471 2017
+ 111 6739
= 6740 1
+ 17 575
+ 111 4336
= 6743 1
* 1 471
+ 6745 564
+ 6321 729
= 1 6747
= 6747 1
+ 564 6745
* 5 728
+ 6321 6751
= 6752 1
+ 6745 111
+ 17 6754
+ 6751 1
+ 111 6756
+ 6751 112
= 6757 6758
+ 126 8
+ 5 127
= 6760 6761
all 6762
spec 34 17 1108
spec 6763 6745 6764
spec 6759 111 6765
+ 111 6745
+ 17 6767
+ 126 6751
+ 111 6769
= 6770 112
spec 2840 6745 2841
refl 6768
law 6773
subst 6771 6767 6754 6772 6774
+ 111 127
= 6322 6776
+ 6371 1
= 6778 6760
all 6779
spec 23 17 1108
spec 6780 111 6781
spec 6777 6745 6782
subst 6753 6768 6755 6775 6783
subst 6753 6755 6746 6766 6784
= 6747 6322
* 1 728
= 731 6787
spec 66 471 1108
spec 6788 1 6789
refl 566
law 6791
subst 6786 565 6745 6790 6792
subst 6749 6750 6746 6785 6793
subst 6748 566 6746 6794 6792
= 6743 112
= 4336 1
= 4336 127
refl 575
law 6799
subst 6798 565 6745 6790 6800
subst 6797 6767 6754 6772 6801
refl 6742
law 6803
subst 6796 575 6754 6802 6804
subst 6744 6755 6746 6766 6805
subst 6744 6746 566 6795 6806
= 6740 112
refl 6738
law 6809
subst 6808 574 575 1108 6810
subst 6741 6742 566 6807 6811
* 5 471
+ 6813 561
= 1 6740
+ 6813 126
+ 17 6816
* 17 728
+ 6818 1
+ 111 6819
+ 6818 112
= 6820 6821
spec 6763 6813 6764
spec 6822 126 6823
= 6739 1
+ 126 6813
spec 5763 6813 5764
= 6739 1894
spec 6788 5 6789
refl 574
law 6830
subst 6828 562 6813 6829 6831
subst 6825 6826 6816 6827 6832
subst 6808 574 6816 6833 6810
subst 6741 6817 6814 6824 6834
subst 6815 6738 6814 6835 6810
+ 561 6813
+ 6710 6818
= 6838 1
+ 17 6826
+ 471 6818
+ 111 6841
= 6842 112
refl 6840
law 6844
subst 6843 6826 6816 6827 6845
+ 6710 1
+ 111 1894
= 6847 6848
spec 6780 126 6781
spec 6849 6813 6850
subst 6839 6840 6817 6846 6851
subst 6839 6817 6814 6824 6852
= 6730 6847
refl 563
law 6855
subst 6854 562 6813 6829 6856
subst 6737 6837 6814 6853 6857
subst 6737 6814 6738 6836 6858
subst 6737 6738 566 6812 6859
mp 567 6736 6860
intro 6861
mp 6734 6735 6862
intro 6863
mp 6729 1108 6864
intro 6865
gen 6866
mp 578 1108 6867
intro 6868
dne 6869
mp 6719 1108 6870
intro 6871
gen 6872
mp 581 1108 6873
intro 6874
dne 6875
intro 6876
gen 6877
gen 6878
gen 6879
gen 6880
mp 592 6709 6881
intro 6882
= 6739 732
imp 6884 83
all 6885
imp 6886 83
spec 5338 5 1108
spec 6885 1 1108
= 6738 6742
+ 1 6739
+ 1 4336
= 6891 6892
= 6739 4336
imp 6893 6894
+ 1 5721
= 6896 13
= 5721 5
imp 6897 6898
all 6899
spec 46 574 1108
spec 6900 575 6901
spec 6895 17 6902
= 1 6743
subst 6904 6742 6746 6806 6804
subst 6749 6746 6742 6905 6794
subst 6737 566 6742 6906 1108
= 1 6730
subst 6908 563 6814 6858 6856
subst 6741 6814 563 6909 6835
subst 6741 563 6742 6907 6910
mp 6890 6903 6911
mp 576 6889 6912
intro 6913
mp 6887 6888 6914
intro 6915
mp 5340 1108 6916
intro 6917
gen 6918
mp 569 1108 6919
intro 6920
dne 6921
mp 739 1108 6922
intro 6923
gen 6924
mp 572 1108 6925
intro 6926
dne 6927
intro 6928
gen 6929
gen 6930
gen 6931
gen 6932
mp 587 6883 6933
intro 6934
+ 147 1
= 6936 17
imp 6937 83
all 6938
imp 6939 83
= 112 147
imp 6941 83
all 6942
imp 6943 83
= 127 145
imp 6945 83
all 6946
imp 6947 83
= 146 5
imp 6949 83
all 6950
imp 6951 83
imp 6952 1917
imp 6948 6953
= 1894 17
imp 6955 83
all 6956
imp 6957 83
imp 107 6370
imp 6958 6959
all 6960
spec 124 17 1108
spec 6961 70 6962
spec 6954 5 6963
= 127 442
imp 6965 83
all 6966
imp 6967 83
imp 219 6968
spec 555 17 1108
spec 6969 1 6970
mp 190 1108 1769
intro 6972
mp 1719 1725 6973
mp 219 6971 6974
mp 6944 6964 6975
imp 6665 6952
spec 109 70 1108
spec 6977 5 6978
mp 435 6979 1108
mp 6940 6976 6980
intro 6981
= 147 309
subst 6983 1 0 1108 6684
subst 6665 4893 0 6689 6984
subst 513 70 0 6985 6685
mp 265 1108 6986
intro 6987
mp 191 6982 6988
mp 116 1108 6989
intro 6990
gen 6991
mp 437 1108 6992
intro 6993
dne 6994
intro 6995
intro 6996
gen 6997
gen 6998
mp 560 6935 6999
intro 7000
* 17 51
+ 7002 1
= 7003 69
imp 7004 83
all 7005
imp 7006 83
= 25 7002
imp 7008 83
all 7009
imp 7010 83
* 111 51
= 112 7012
imp 7013 83
all 7014
imp 7015 83
+ 7012 1
= 7017 5
imp 7018 83
all 7019
imp 7020 83
imp 7021 120
imp 7016 7022
spec 6315 3167 6316
spec 7023 59 7024
= 5 3167
imp 513 120
spec 109 5 1108
spec 7027 3167 7028
= 1 7002
refl 3167
law 7031
subst 7030 3167 5 1783 7032
mp 7026 7029 7033
mp 7011 7025 7034
= 7017 147
imp 7036 83
all 7037
imp 7038 83
imp 219 7039
imp 1990 7040
= 146 442
imp 7042 83
all 7043
imp 7044 83
imp 107 7045
imp 1994 7046
all 7047
spec 1908 5 1909
spec 7048 51 7049
spec 7041 1 7050
mp 1868 7051 1928
mp 219 7052 1108
mp 7007 7035 7053
intro 7054
gen 7055
gen 7056
mp 556 7001 7057
intro 7058
= 6936 126
imp 7060 83
imp 274 7061
imp 7062 83
imp 7063 83
all 7064
imp 7065 83
imp 270 7066
imp 7067 83
imp 4542 7068
imp 7069 83
imp 7070 83
all 7071
imp 3489 83
imp 249 7073
imp 7074 83
imp 7075 83
all 7076
imp 7077 83
imp 297 7078
imp 7079 83
imp 293 7080
imp 7081 83
imp 7082 83
all 7083
imp 7084 83
spec 305 17 1108
spec 7085 5 7086
= 443 4502
imp 7088 83
all 7089
imp 7090 83
imp 7091 83
all 7092
imp 7093 83
spec 7092 1 1108
+ 111 4893
= 5664 7096
spec 540 0 1108
= 426 1
+ 147 17
= 7100 1
+ 126 6655
= 1 7102
= 7102 1
= 7102 127
refl 7096
law 7106
subst 7105 4893 0 6689 7107
subst 7104 2846 111 2852 7108
subst 7103 7096 111 7109 7107
= 146 471
imp 7111 83
imp 506 7112
imp 7113 83
imp 7114 83
all 7115
imp 7116 83
imp 4566 7117
imp 7118 83
imp 4863 7119
imp 7120 83
imp 4561 3448
= 4567 471
imp 7123 83
all 7124
imp 7125 83
imp 7126 83
imp 274 7127
imp 7128 83
imp 4566 7129
imp 7130 83
imp 7122 7131
imp 7132 83
imp 7133 7060
imp 7121 7134
imp 692 265
= 1900 728
imp 7137 83
imp 4693 7138
imp 7139 83
imp 7140 83
all 7141
imp 7142 83
imp 698 7143
imp 7144 83
imp 7136 7145
imp 7146 83
imp 692 3476
= 716 728
imp 7149 83
all 7150
imp 7151 83
imp 7152 83
imp 506 7153
imp 7154 83
imp 698 7155
imp 7156 83
imp 7148 7157
imp 7158 83
imp 7159 508
imp 7147 7160
all 7161
= 276 2776
imp 7163 83
imp 274 7164
imp 7165 83
imp 7166 83
all 7167
imp 7168 83
imp 270 7169
imp 7170 83
imp 266 7171
imp 7172 83
= 1 728
imp 264 7174
= 310 2776
imp 7176 83
all 7177
imp 7178 83
imp 7179 83
imp 249 7180
imp 7181 83
imp 270 7182
imp 7183 83
imp 7175 7184
imp 7185 83
= 250 728
imp 7186 7187
imp 7173 7188
all 7189
all 7190
spec 536 111 1108
spec 7191 17 7192
spec 7162 1 7193
spec 7135 5 7194
mp 7070 7195 1108
mp 764 7196 1108
subst 7101 111 7096 7110 7197
+ 1734 5
= 1 7100
= 7100 42
refl 333
law 7202
subst 7201 70 1734 6675 7203
subst 7200 333 7199 7204 7203
+ 5 1734
spec 3749 1734 3750
= 426 25
refl 5664
law 7209
subst 7208 70 1734 6675 7210
subst 7099 7206 7199 7207 7211
subst 7099 7199 333 7205 7212
subst 7099 333 7096 7198 7213
mp 7097 7098 7214
intro 7215
mp 542 7095 7216
intro 7217
mp 7094 1108 7218
intro 7219
gen 7220
mp 7072 7087 7221
intro 7222
dne 7223
intro 7224
gen 7225
gen 7226
gen 7227
mp 549 7059 7228
intro 7229
imp 4561 264
= 1838 471
imp 7232 83
imp 506 7233
imp 7234 83
imp 7235 83
all 7236
imp 7237 83
imp 4566 7238
imp 7239 83
imp 7231 7240
imp 7241 83
imp 7133 280
imp 7242 7243
imp 4566 7244
imp 7159 511
imp 7147 7246
imp 698 7247
all 7248
imp 7187 83
imp 249 7250
imp 7251 83
imp 7186 7252
imp 7173 7253
imp 270 7254
all 7255
all 7256
spec 530 111 1108
spec 7257 17 7258
spec 7249 5 7259
spec 7245 1 7260
mp 270 7261 5155
mp 287 7262 1108
mp 321 7263 1108
mp 251 1108 1108
intro 7265
intro 7266
mp 253 7264 7267
intro 7268
dne 7269
mp 251 1108 7270
intro 7271
+ 275 5
= 7273 1
spec 3 1 1108
= 7273 13
= 275 1734
refl 69
law 7278
subst 7277 17 0 1108 7279
subst 1932 675 0 5616 7280
refl 250
law 7282
subst 7276 69 0 7281 7283
subst 7274 2 1 7275 7284
subst 7274 1 111 5166 7285
mp 251 1108 7286
intro 7287
mp 1726 7272 7288
intro 7289
dne 7290
intro 7291
intro 7292
gen 7293
gen 7294
gen 7295
gen 7296
mp 537 7230 7297
intro 7298
mp 284 1108 1108
intro 7300
intro 7301
mp 286 1108 7302
intro 7303
dne 7304
mp 270 7305 1108
= 7273 126
imp 7307 83
imp 4302 7308
imp 7309 83
* 471 126
+ 7311 1
= 7312 728
imp 7313 83
imp 4693 7314
imp 7315 83
imp 1774 83
imp 6480 7317
+ 497 5
= 7319 471
imp 7320 83
imp 702 7321
imp 7322 83
+ 7311 17
= 7324 728
imp 7325 83
imp 5202 7326
imp 7327 83
imp 4952 5002
imp 7328 7329
= 470 2776
imp 7331 83
all 7332
imp 7333 83
* 728 471
+ 7335 111
= 7336 2776
imp 7337 83
imp 7334 7338
imp 7339 83
= 471 5
imp 7341 6481
imp 7342 83
imp 4973 7343
imp 7340 7344
all 7345
* 2776 728
+ 7347 17
= 7348 4706
imp 7349 83
imp 4984 7350
imp 7351 83
= 728 5
imp 7353 514
imp 7354 83
imp 4999 7355
imp 7352 7356
all 7357
all 7358
spec 5031 111 5048
spec 7359 5 7360
spec 7346 1 7361
spec 7330 17 7362
mp 7323 7363 1108
mp 4927 7364 1108
mp 1774 1108 1108
intro 7366
intro 7367
mp 7318 7365 7368
intro 7369
dne 7370
subst 7316 5 17 7371 1108
intro 7372
mp 4927 7373 5064
mp 502 1108 7374
intro 7375
gen 7376
mp 4920 1108 7377
intro 7378
dne 7379
intro 7380
mp 4921 7381 5078
intro 7382
mp 4302 7383 5086
intro 7384
mp 4566 5099 1108
mp 4924 7385 7386
intro 7387
mp 277 1108 1108
intro 7389
intro 7390
mp 279 1108 7391
intro 7392
dne 7393
mp 277 7388 7394
intro 7395
mp 274 1108 1108
intro 7397
intro 7398
mp 279 1108 7399
intro 7400
dne 7401
mp 274 7396 7402
intro 7403
mp 280 7404 1108
mp 7310 1108 7405
intro 7406
gen 7407
mp 282 7306 7408
intro 7409
dne 7410
intro 7411
intro 7412
intro 7413
gen 7414
gen 7415
gen 7416
gen 7417
mp 531 7299 7418
intro 7419
= 471 192
imp 7421 83
all 7422
spec 220 126 1108
spec 4433 126 4434
mp 4427 7425 4444
intro 5062
intro 7427
mp 501 1108 7428
intro 7429
dne 7430
mp 496 7426 7431
mp 698 7424 7432
= 126 17
imp 512 83
imp 7434 7435
imp 7436 83
= 470 6
imp 7438 83
all 7439
imp 7440 83
* 192 126
+ 7442 111
= 7443 728
imp 7444 83
imp 7441 7445
imp 7446 83
* 192 17
+ 7448 5
= 7449 728
imp 7450 83
imp 172 7451
imp 7452 83
= 112 471
imp 7454 83
all 7455
imp 7456 83
= 2012 5
imp 7458 83
all 7459
imp 7460 83
= 8 728
imp 7462 83
all 7463
imp 7464 83
imp 7465 4974
imp 7461 7466
spec 213 126 1108
spec 7467 17 7468
* 6 111
+ 7470 17
= 7471 2776
+ 58 126
= 7473 2776
imp 7474 1922
imp 7472 7475
imp 1657 7476
= 470 227
imp 7478 83
all 7479
imp 7480 83
* 167 5
+ 7482 111
= 7483 4706
* 167 1
+ 7485 471
= 7486 4706
imp 7487 203
imp 7484 7488
imp 7481 7489
all 7490
= 1448 469
imp 7492 83
all 7493
imp 7494 83
+ 2621 126
= 7496 5007
+ 232 17
= 7498 5007
imp 7499 203
imp 7497 7500
imp 7495 7501
all 7502
all 7503
= 478 5032
= 481 5032
imp 7506 203
imp 7505 7507
imp 476 7508
all 7509
all 7510
all 7511
v n11
= 478 7513
= 481 7513
imp 7515 203
imp 7514 7516
imp 476 7517
all 7518
all 7519
all 7520
all 7521
spec 490 728 1108
spec 7522 1 7523
spec 7512 5 7524
spec 7504 111 7525
spec 7491 17 7526
spec 7477 126 7527
mp 172 7528 1108
mp 7450 7529 1108
mp 7444 7530 1108
mp 1898 7469 7531
= 1448 167
imp 7533 83
all 7534
imp 7535 83
* 6 471
+ 7537 126
= 7538 2776
+ 58 17
= 7540 2776
imp 7541 7465
imp 7539 7542
imp 7536 7543
= 1466 227
imp 7545 83
all 7546
imp 7547 83
+ 7482 471
= 7549 4706
+ 7485 111
= 7551 4706
imp 7552 203
imp 7550 7553
imp 7548 7554
all 7555
= 2902 469
imp 7557 83
all 7558
imp 7559 83
+ 2621 728
= 7561 5007
imp 7562 7500
imp 7560 7563
all 7564
all 7565
spec 7512 111 7524
spec 7566 5 7567
spec 7556 126 7568
spec 7544 17 7569
mp 7441 7570 1108
mp 7444 7571 1108
mp 7450 7572 1108
mp 7457 7532 7573
mp 7434 1108 7574
+ 7442 5
= 7443 7576
= 2839 42
imp 7578 7434
= 5762 13
imp 7580 7341
all 7581
spec 46 111 1108
spec 7582 5 7583
spec 7579 7442 7584
= 7538 1
= 2776 1
= 7471 7540
refl 126
law 7589
subst 3476 126 17 7574 7590
refl 7449
law 7592
subst 7588 17 126 7591 7593
= 1 7471
subst 7595 7449 728 1108 7593
subst 7587 7449 7576 7594 7596
subst 7586 728 7576 7597 1108
mp 7577 7585 7598
mp 512 7575 7599
intro 7600
intro 7601
mp 7450 1108 1108
intro 7603
intro 7604
mp 7452 1108 7605
intro 7606
dne 7607
mp 7450 7602 7608
intro 7609
mp 172 1108 1108
intro 7611
intro 7612
mp 7452 1108 7613
intro 7614
dne 7615
mp 172 7610 7616
intro 7617
+ 6672 17
= 7619 2776
imp 7620 83
imp 1425 7621
imp 7622 83
subst 7623 471 192 1108 1108
mp 7453 7618 7624
intro 7625
mp 7444 1108 1108
intro 7627
intro 7628
mp 7446 1108 7629
intro 7630
dne 7631
mp 7444 7626 7632
intro 7633
mp 7441 1108 1108
intro 7635
intro 7636
mp 7446 1108 7637
intro 7638
dne 7639
mp 7441 7634 7640
intro 7641
+ 6745 126
= 7643 2776
imp 7644 83
imp 1462 7645
imp 7646 83
subst 7647 471 192 1108 1108
mp 7447 7642 7648
mp 7437 1108 7649
intro 7650
gen 7651
mp 7423 7433 7652
intro 7653
dne 7654
intro 7655
intro 7656
gen 7657
gen 7658
gen 7659
gen 7660
gen 7661
gen 7662
mp 524 7420 7663
intro 7664
+ 1532 126
s 7666
+ 7667 1
= 7668 7666
imp 7669 83
all 7670
imp 7671 83
spec 180 478 1108
* 472 5
+ 7674 111
+ 7675 1
= 7676 7666
imp 7677 83
all 7678
imp 7679 83
= 7668 7675
imp 7681 83
all 7682
imp 7683 83
* 1465 111
+ 7685 471
s 7686
+ 7687 1
+ 1545 126
= 7688 7689
imp 7690 83
all 7691
imp 7692 83
+ 7689 1
= 7694 5
imp 7695 83
all 7696
imp 7697 83
= 7688 5
imp 7699 83
all 7700
imp 7701 83
imp 7698 7702
imp 7693 7703
* 2901 126
+ 7705 728
s 7706
+ 7707 1
= 7708 17
imp 7709 83
all 7710
imp 7711 83
= 7708 5
imp 7713 83
all 7714
imp 7715 83
imp 107 7716
imp 7712 7717
all 7718
s 478
spec 124 7720 1108
spec 7719 481 7721
spec 7704 478 7722
+ 1532 472
+ 7724 1
= 7725 7675
imp 7726 83
all 7727
imp 7728 83
= 7668 7724
imp 7730 83
all 7731
imp 7732 83
+ 7685 1465
= 7688 7734
imp 7735 83
all 7736
imp 7737 83
+ 7734 1
= 7739 5
imp 7740 83
all 7741
imp 7742 83
imp 7743 7702
imp 7738 7744
+ 477 469
spec 7719 7746 7721
spec 7745 481 7747
+ 1532 469
+ 7749 1
= 7750 7724
imp 7751 83
all 7752
imp 7753 83
= 7668 7749
imp 7755 83
all 7756
imp 7757 83
+ 7685 472
= 7688 7759
imp 7760 83
all 7761
imp 7762 83
+ 7759 1
= 7764 5
imp 7765 83
all 7766
imp 7767 83
imp 7768 7702
imp 7763 7769
+ 477 227
spec 7719 7771 7721
spec 7770 7746 7772
= 7720 7771
= 7667 1
imp 7775 7702
spec 109 7720 1108
spec 7776 7771 7777
= 1 7749
addS 477 111
law 7780
refl 7771
law 7782
subst 7779 7771 7720 7781 7783
mp 7774 7778 7784
mp 7758 7773 7785
= 1533 1532
imp 7787 83
all 7788
imp 7789 83
+ 7685 1
= 7791 7685
imp 7792 83
all 7793
imp 7794 83
+ 7685 5
= 7764 7796
imp 7797 83
all 7798
imp 7799 83
imp 1462 7800
imp 7795 7801
+ 7705 1
= 7803 7705
imp 7804 83
all 7805
imp 7806 83
+ 7705 17
+ 7808 1
+ 7705 5
= 7809 7810
imp 7811 83
all 7812
imp 7813 83
imp 107 7814
imp 7807 7815
all 7816
s 4706
* 7818 471
+ 7819 1
= 7820 111
imp 7821 83
all 7822
imp 7823 83
+ 7819 17
+ 7825 1
= 7826 134
imp 7827 83
all 7828
imp 7829 83
imp 107 7830
imp 7824 7831
all 7832
all 7833
spec 143 477 1108
spec 7834 477 7835
spec 7817 227 7836
spec 7802 469 7837
spec 91 477 1108
mp 7790 7838 7839
mp 476 7840 1108
mp 7754 7786 7841
mp 7733 7748 7842
+ 7674 1
= 7844 7675
imp 7845 83
all 7846
imp 7847 83
= 7725 7674
imp 7849 83
all 7850
imp 7851 83
= 7739 1545
imp 7853 83
all 7854
imp 7855 83
= 1546 5
imp 7857 83
all 7858
imp 7859 83
imp 7860 7743
imp 7856 7861
+ 7705 2901
+ 7863 1
= 7864 17
imp 7865 83
all 7866
imp 7867 83
= 7864 5
imp 7869 83
all 7870
imp 7871 83
imp 107 7872
imp 7868 7873
all 7874
spec 124 7746 1108
spec 7875 480 7876
spec 7862 481 7877
* 472 167
+ 7879 1
= 7880 7674
imp 7881 83
all 7882
imp 7883 83
= 7725 7879
imp 7885 83
all 7886
imp 7887 83
* 1465 227
= 7739 7889
imp 7890 83
all 7891
imp 7892 83
+ 7889 1
= 7894 5
imp 7895 83
all 7896
imp 7897 83
imp 7898 7743
imp 7893 7899
* 469 6
spec 7875 7901 7876
spec 7900 480 7902
= 7746 7901
= 7724 1
imp 7905 7743
spec 109 7746 1108
spec 7906 7901 7907
= 1 7879
mulS 469 5
law 7910
refl 7901
law 7912
subst 7909 7901 7746 7911 7913
mp 7904 7908 7914
mp 7888 7903 7915
= 1448 472
imp 7917 83
all 7918
imp 7919 83
= 1466 1465
imp 7921 83
all 7922
imp 7923 83
* 1465 5
= 7894 7925
imp 7926 83
all 7927
imp 7928 83
imp 1425 7929
imp 7924 7930
= 2902 2901
imp 7932 83
all 7933
imp 7934 83
* 2901 5
= 2908 7936
imp 7937 83
all 7938
imp 7939 83
imp 107 7940
imp 7935 7941
all 7942
+ 7818 1
= 7944 111
imp 7945 83
all 7946
imp 7947 83
* 7818 17
+ 7949 1
= 7950 147
imp 7951 83
all 7952
imp 7953 83
imp 107 7954
imp 7948 7955
all 7956
all 7957
spec 156 469 1108
spec 7958 469 7959
spec 7943 6 7960
spec 7931 1 7961
spec 91 469 1108
mp 7920 7962 7963
mp 185 7964 1108
mp 7884 7916 7965
mp 7852 7878 7966
= 481 481
spec 7846 17 1108
refl 481
law 7970
mp 7968 7969 7971
intro 7972
mp 7848 7967 7973
mp 7729 7843 7974
mp 7684 7723 7975
= 481 478
= 7675 1
imp 7978 7698
spec 109 481 1108
spec 7979 478 7980
= 1 7666
refl 478
law 7983
subst 7982 478 471 1108 7984
subst 7978 471 478 7985 1108
mp 7977 7981 7986
mp 7680 7976 7987
mp 7672 7673 7988
intro 7989
mp 185 7990 3306
intro 7991
dne 7992
intro 7993
intro 7994
intro 7995
gen 7996
gen 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 491 7665 8002
intro 8003
imp 2381 1412
spec 205 5 1108
spec 8005 1 8006
mp 199 8007 1108
mp 203 2254 8008
spec 7027 1 7028
subst 355 1 5 1108 1781
mp 103 8010 8011
mp 107 1108 8012
intro 8013
mp 1002 8009 8014
intro 8015
gen 8016
gen 8017
mp 468 8004 8018
intro 8019
= 643 6207
imp 8021 83
all 8022
imp 8023 83
imp 8024 83
all 8025
imp 8026 83
= 4336 5229
imp 8028 83
all 8029
imp 8030 83
imp 8031 83
all 8032
imp 8033 83
spec 8032 1 1108
= 445 443
spec 8022 5 1108
+ 126 1899
= 1 8038
refl 443
law 8040
subst 8039 443 445 1108 8041
mp 8036 8037 8042
intro 8043
mp 8024 8035 8044
intro 8045
mp 8034 1108 8046
intro 8047
gen 8048
mp 448 1108 8049
intro 8050
dne 8051
mp 8027 1108 8052
intro 8053
gen 8054
mp 451 1108 8055
intro 8056
dne 8057
intro 8058
gen 8059
gen 8060
gen 8061
mp 465 8020 8062
intro 8063
= 444 111
imp 8065 83
all 8066
imp 8067 83
+ 111 145
= 444 8069
imp 8070 83
all 8071
imp 8072 83
= 444 145
imp 8074 83
all 8075
imp 8076 83
= 565 6371
imp 8078 83
all 8079
imp 8080 83
= 565 126
imp 8082 83
all 8083
imp 8084 83
imp 8081 8085
imp 6406 8086
= 731 18
imp 8088 83
all 8089
imp 8090 83
= 731 17
imp 8092 83
all 8093
imp 8094 83
imp 8091 8095
imp 6447 8096
all 8097
spec 424 111 1108
spec 8098 17 8099
spec 8087 147 8100
= 147 147
spec 8075 5 1108
refl 147
law 8104
mp 8102 8103 8105
intro 8106
mp 8077 8101 8107
= 309 426
spec 8071 1 1108
= 442 1
= 1 8069
refl 426
law 8113
subst 8112 426 427 1108 8114
+ 0 442
= 1 8116
= 8116 1
+ 0 6672
spec 3 6672 1108
= 8116 2
spec 2669 1 2670
refl 427
law 8123
subst 8121 309 6672 8122 8124
subst 8118 8119 6672 8120 8125
subst 8117 427 6672 8126 8124
subst 8111 6672 427 8127 8122
subst 8111 427 426 8115 8128
mp 8109 8110 8129
intro 8130
mp 8073 8108 8131
mp 8068 1108 8132
intro 8133
gen 8134
mp 430 1108 8135
intro 8136
dne 8137
mp 407 1108 8138
intro 8139
gen 8140
mp 433 1108 8141
intro 8142
dne 8143
intro 8144
gen 8145
gen 8146
mp 441 8064 8147
intro 8148
= 309 6236
imp 8150 83
all 8151
imp 8152 83
= 444 17
imp 8154 83
all 8155
imp 8156 83
= 444 18
imp 8158 83
all 8159
imp 8160 83
imp 8161 4807
imp 8157 8162
= 565 17
imp 8164 83
all 8165
imp 8166 83
= 565 18
imp 8168 83
all 8169
imp 8170 83
imp 8171 6406
imp 8167 8172
all 8173
spec 419 17 1108
spec 8174 1 8175
spec 8163 5 8176
mp 415 8177 1108
spec 3749 1 3750
subst 4807 8 13 8179 1108
mp 8153 8178 8180
intro 8181
intro 8182
gen 8183
gen 8184
gen 8185
mp 425 8149 8186
intro 8187
= 444 596
imp 8189 83
all 8190
= 565 111
imp 8192 83
all 8193
imp 8194 83
+ 6575 1
= 8196 126
imp 8197 83
all 8198
imp 8199 83
spec 86 126 1108
subst 6447 0 17 1763 8201
intro 8202
= 112 0
imp 8204 83
all 8205
imp 8206 83
spec 402 17 1108
+ 0 126
= 6322 8209
imp 8210 83
all 8211
imp 8212 83
+ 0 5
= 6778 8214
imp 8215 83
all 8216
imp 8217 83
= 127 0
imp 8219 83
all 8220
imp 8221 83
imp 8218 8222
+ 6380 1
= 8224 18
imp 8225 83
all 8226
imp 8227 83
imp 8228 6958
all 8229
spec 165 17 1108
spec 8230 0 8231
spec 8223 111 8232
= 8196 8209
imp 8234 83
all 8235
imp 8236 83
= 6322 6575
imp 8238 83
all 8239
imp 8240 83
+ 471 126
= 6336 8242
imp 8243 83
all 8244
imp 8245 83
+ 8242 1
= 8247 5
imp 8248 83
all 8249
imp 8250 83
imp 8251 6348
imp 8246 8252
+ 0 111
spec 6363 596 6364
spec 8253 8254 8255
= 564 596
= 6321 1
imp 8258 6348
spec 109 564 1108
spec 8259 596 8260
= 1 6575
spec 2840 17 2841
refl 596
law 8264
subst 8262 596 564 8263 8265
mp 8257 8261 8266
mp 8241 8256 8267
= 127 8209
imp 8269 83
all 8270
imp 8271 83
= 8247 471
imp 8273 83
all 8274
imp 8275 83
imp 6370 8251
imp 8276 8277
+ 728 471
+ 8279 1
= 8280 17
imp 8281 83
all 8282
imp 8283 83
= 8280 5
imp 8285 83
all 8286
imp 8287 83
imp 107 8288
imp 8284 8289
all 8290
spec 124 596 1108
spec 8291 111 8292
spec 8278 8254 8293
mp 8200 8294 1108
= 111 8254
imp 4953 6370
spec 109 111 1108
spec 8297 8254 8298
= 1 8209
spec 3 111 1108
refl 8254
law 8302
subst 8300 8254 111 8301 8303
mp 8296 8299 8304
mp 8272 8295 8305
mp 8237 8268 8306
mp 8213 8233 8307
mp 8207 8208 8308
mp 264 8203 8309
intro 8310
= 4948 126
imp 8312 83
all 8313
imp 8314 83
= 8196 562
imp 8316 83
all 8317
imp 8318 83
= 8247 2017
imp 8320 83
all 8321
imp 8322 83
= 2018 5
imp 8324 83
all 8325
imp 8326 83
imp 8327 8251
imp 8323 8328
spec 8291 444 8292
spec 8329 111 8330
= 596 444
= 6575 1
imp 8333 8251
spec 109 596 1108
spec 8334 444 8335
= 1 562
refl 444
law 8338
subst 8337 444 596 1108 8339
mp 8332 8336 8340
mp 8319 8331 8341
= 1900 126
imp 8343 83
all 8344
imp 8345 83
= 4948 1899
imp 8347 83
all 8348
imp 8349 83
= 2018 4963
imp 8351 83
all 8352
imp 8353 83
+ 4963 1
= 8355 5
imp 8356 83
all 8357
imp 8358 83
imp 8359 8327
imp 8354 8360
+ 5720 1
= 8362 17
imp 8363 83
all 8364
imp 8365 83
= 8362 5
imp 8367 83
all 8368
imp 8369 83
imp 107 8370
imp 8366 8371
all 8372
spec 124 444 1108
spec 8373 442 8374
spec 8361 111 8375
= 2012 728
imp 8377 83
all 8378
imp 8379 83
= 2018 729
imp 8381 83
all 8382
imp 8383 83
imp 107 8384
imp 8380 8385
= 6020 2776
imp 8387 83
all 8388
imp 8389 83
+ 5728 1
= 8391 4707
imp 8392 83
all 8393
imp 8394 83
imp 107 8395
imp 8390 8396
all 8397
= 6075 111
imp 8399 83
all 8400
imp 8401 83
+ 5725 1
= 8403 147
imp 8404 83
all 8405
imp 8406 83
imp 107 8407
imp 8402 8408
all 8409
all 8410
spec 156 126 1108
spec 8411 126 8412
spec 8398 1 8413
spec 8386 5 8414
spec 91 126 1108
mp 2004 8415 8416
mp 203 8417 8008
mp 8350 8376 8418
= 442 111
= 1899 1
imp 8421 8359
spec 109 442 1108
spec 8422 111 8423
mp 8420 8424 1108
mp 8346 8419 8425
mp 8315 8342 8426
mp 8200 8311 8427
mp 8195 1108 8428
intro 8429
= 731 126
imp 8431 83
all 8432
imp 8433 83
spec 8432 1 1108
= 6207 6575
+ 1 729
= 8437 2839
= 729 126
imp 8438 8439
+ 1 5728
= 8441 13
= 5728 5
imp 8442 8443
all 8444
spec 46 565 1108
spec 8445 111 8446
spec 8440 126 8447
= 730 1
+ 1899 565
+ 4963 729
= 8451 1
* 471 25
* 728 134
= 8454 1
= 8454 731
refl 8453
law 8457
subst 8456 25 5 1108 8458
subst 8455 562 6575 1108 8459
= 1 8454
* 728 112
+ 4963 731
= 8462 8463
* 2776 8
+ 4707 4709
= 8465 8466
all 8467
spec 74 471 1108
spec 8468 17 8469
spec 8464 1 8470
subst 8461 8453 8450 8471 8458
subst 8452 8453 6575 8460 8472
= 730 8437
= 1 4963
refl 1899
law 8476
subst 8475 1899 126 1108 8477
refl 6207
law 8479
subst 8474 126 1899 8478 8480
subst 8449 8450 6575 8473 8481
mp 8436 8448 8482
mp 8192 8435 8483
intro 8484
mp 8434 1108 8485
intro 8486
gen 8487
mp 106 1108 8488
intro 8489
dne 8490
mp 8195 1108 8491
intro 8492
mp 199 8430 8493
intro 8494
dne 8495
mp 8195 1108 8496
intro 8497
gen 8498
mp 8191 1108 8499
intro 8500
dne 8501
mp 8157 1108 8502
intro 8503
gen 8504
mp 406 1108 8505
intro 8506
dne 8507
intro 8508
intro 8509
gen 8510
gen 8511
gen 8512
mp 420 8188 8513
intro 8514
spec 213 1 1108
spec 212 0 8516
mp 401 8517 1108
mp 96 8518 1724
intro 8519
gen 8520
mp 403 8515 8521
intro 8522
spec 4070 1 1108
subst 327 5 383 1108 2240
= 3838 1
= 3841 1
+ 1 55
= 3844 8
refl 8528
law 8530
subst 8529 55 1 2508 8531
= 3841 3196
refl 1287
law 8534
subst 8533 55 1 2508 8535
subst 8527 8528 383 8532 8536
spec 1288 1 1294
subst 8526 1287 383 8537 8538
= 843 64
subst 8540 353 1192 1208 4015
subst 3935 1286 383 8539 8541
subst 3935 383 5 8525 8542
mp 388 8524 8543
intro 8544
mp 4072 1108 8545
intro 8546
gen 8547
mp 386 1108 8548
intro 8549
dne 8550
intro 8551
mp 392 1108 8552
spec 3545 1 1108
subst 4013 365 5 1108 4015
subst 513 365 383 8542 8555
mp 384 8554 8556
intro 8557
mp 3547 1108 8558
intro 8559
gen 8560
mp 390 1108 8561
intro 8562
dne 8563
intro 8564
mp 393 8553 8565
intro 8566
gen 8567
mp 397 8523 8568
intro 8569
spec 212 51 8516
spec 351 1 1108
spec 350 51 8572
mp 374 1108 1108
intro 8574
intro 8575
mp 376 1108 8576
intro 8577
dne 8578
spec 225 51 1108
mp 360 8579 8580
mp 364 1108 1108
intro 8582
intro 8583
mp 372 8581 8584
intro 8585
dne 8586
mp 364 8573 8587
mp 1164 8571 8588
mp 219 8589 6974
intro 8590
intro 8591
gen 8592
gen 8593
mp 382 8570 8594
intro 8595
+ 3752 1
= 8597 2489
imp 8598 83
all 8599
imp 8600 83
= 6778 18
imp 8602 83
all 8603
imp 8604 83
imp 8605 6312
all 8606
spec 165 5 1108
spec 8607 1 8608
spec 163 51 8609
= 168 2489
imp 8611 83
all 8612
imp 8613 83
= 8597 167
imp 8615 83
all 8616
imp 8617 83
+ 2838 1
= 8619 227
imp 8620 83
all 8621
imp 8622 83
= 8619 5
imp 8624 83
all 8625
imp 8626 83
imp 1425 8627
imp 8623 8628
+ 2843 1
= 8630 17
imp 8631 83
all 8632
imp 8633 83
= 8630 5
imp 8635 83
all 8636
imp 8637 83
imp 107 8638
imp 8634 8639
all 8640
spec 124 2489 1108
spec 8641 6 8642
spec 8629 1326 8643
= 2489 6
imp 3754 8627
spec 109 2489 1108
spec 8646 6 8647
= 1 167
refl 6
law 8650
subst 8649 6 1237 3769 8651
subst 3754 1237 6 8652 3751
mp 8645 8648 8653
mp 8618 8644 8654
= 7 2489
imp 8656 83
all 8657
imp 8658 83
spec 1659 1326 1664
mp 172 8660 1108
= 192 1326
spec 2482 1326 2483
subst 2490 1326 215 2488 2505
subst 2481 215 1326 8664 2515
mp 8662 8663 8665
mp 8659 8661 8666
mp 8614 8655 8667
mp 8601 8610 8668
intro 8669
gen 8670
gen 8671
mp 352 8596 8672
intro 8673
= 250 126
imp 8675 83
imp 249 8676
imp 8677 83
imp 8678 83
all 8679
imp 8680 83
imp 8681 83
all 8682
imp 8683 83
imp 219 8684
spec 262 5 1108
spec 8685 1 8686
mp 219 8687 6974
imp 321 83
all 8689
imp 8690 83
imp 7133 83
all 8692
imp 8693 83
spec 8692 1 1108
imp 280 7133
imp 511 7159
all 8697
imp 7252 7186
all 8699
all 8700
spec 325 111 1108
spec 8701 17 8702
spec 8698 5 8703
spec 8696 1 8704
mp 254 8705 1108
mp 321 8695 8706
intro 8707
mp 8694 1108 8708
intro 8709
gen 8710
mp 256 1108 8711
intro 8712
dne 8713
mp 8691 1108 8714
intro 8715
gen 8716
mp 259 8688 8717
intro 8718
dne 8719
mp 347 1108 8720
intro 8721
= 5 5
imp 190 8723
+ 59 17
= 8725 17
imp 8726 83
all 8727
imp 8728 83
imp 8729 83
imp 185 8730
imp 8731 83
imp 219 8732
imp 8733 83
imp 8724 8734
imp 8735 83
spec 345 5 1108
intro 2240
mp 8724 1108 8738
spec 1746 1 1747
mp 219 8740 1108
mp 1718 8741 6488
intro 8742
dne 8743
intro 8744
mp 8733 8739 8745
intro 8746
mp 8736 8737 8747
intro 8748
mp 347 1108 8749
intro 8750
mp 191 8722 8751
intro 8752
dne 8753
gen 8754
gen 8755
mp 349 8674 8756
intro 8757
= 215 167
imp 8759 83
all 8760
imp 8761 83
imp 185 219
imp 8762 8763
spec 1753 192 1754
spec 8764 17 8765
spec 4440 1 4441
mp 96 8767 1724
mp 225 8766 8768
mp 249 1108 1108
intro 8770
intro 8771
mp 253 1108 8772
intro 8773
dne 8774
mp 249 8769 8775
mp 270 1748 8776
mp 1745 8777 1763
intro 8778
dne 8779
intro 8780
mp 308 1108 8781
mp 249 1108 8775
spec 312 5 1108
mp 253 1108 7267
intro 8785
dne 8786
mp 251 8784 8787
intro 8788
mp 314 8783 8789
intro 8790
intro 8791
mp 318 8782 8792
intro 8793
intro 8794
gen 8795
gen 8796
gen 8797
gen 8798
mp 326 8758 8799
intro 8800
imp 7072 83
imp 511 83
all 8803
imp 8804 83
imp 4566 8805
imp 8806 83
imp 4562 8807
imp 8808 83
imp 8809 83
all 8810
imp 8811 83
spec 8810 5 1108
imp 280 7242
imp 511 7147
all 8815
imp 7252 7173
all 8817
all 8818
spec 291 111 1108
spec 8819 17 8820
spec 8816 5 8821
spec 8814 1 8822
mp 254 8823 1108
mp 287 8813 8824
intro 8825
mp 8812 1108 8826
intro 8827
gen 8828
mp 256 1108 8829
intro 8830
dne 8831
mp 8802 1108 8832
intro 8833
gen 8834
mp 259 8688 8835
intro 8836
dne 8837
mp 304 1108 8838
intro 8839
imp 190 4836
+ 4889 1
= 8842 17
imp 8843 83
imp 332 8844
imp 8845 83
imp 8846 83
all 8847
imp 8848 83
imp 219 8849
imp 8850 83
imp 8841 8851
imp 8852 83
spec 302 0 1108
mp 8841 1108 4886
mp 8850 8855 8745
intro 8856
mp 8853 8854 8857
intro 8858
mp 304 1108 8859
intro 8860
mp 191 8840 8861
intro 8862
dne 8863
gen 8864
gen 8865
mp 306 8801 8866
intro 8867
mp 266 1108 8781
spec 281 1 1108
mp 254 8870 1108
intro 8871
intro 8872
mp 284 8869 8873
intro 8874
intro 8875
gen 8876
gen 8877
gen 8878
gen 8879
mp 292 8868 8880
intro 8881
spec 220 1 1108
mp 219 8883 1108
imp 7066 83
all 8885
imp 8886 83
imp 7078 83
all 8888
imp 8889 83
subst 327 5 192 1108 2240
= 7 167
imp 8892 83
all 8893
imp 8894 83
+ 7485 5
= 8896 126
imp 8897 83
all 8898
imp 8899 83
imp 8900 83
imp 8895 8901
imp 8902 83
imp 8903 83
all 8904
spec 244 1 1108
spec 243 17 8906
= 7 469
imp 8908 83
all 8909
imp 8910 83
+ 2621 1
= 8912 471
imp 8913 83
imp 8911 8914
imp 8915 83
imp 8916 83
all 8917
imp 8918 83
imp 8919 83
all 8920
imp 8921 83
= 7 472
imp 8923 83
all 8924
imp 8925 83
+ 477 1
= 8927 728
imp 8928 83
imp 8926 8929
imp 8930 83
imp 8931 83
all 8932
imp 8933 83
imp 8934 83
all 8935
imp 8936 83
spec 8935 1 1108
= 168 227
imp 8939 83
all 8940
imp 8941 83
imp 8942 8898
imp 8943 83
spec 8917 5 1108
mp 8942 1108 1108
mp 8897 8946 1108
intro 8947
mp 8944 8945 8948
intro 8949
mp 8919 8938 8950
intro 8951
mp 8937 1108 8952
intro 8953
gen 8954
mp 8899 1108 8955
intro 8956
dne 8957
intro 8958
mp 8900 1108 1108
intro 8960
intro 8961
mp 8902 1108 8962
intro 8963
dne 8964
mp 8900 8959 8965
intro 8966
mp 8895 1108 1108
intro 8968
intro 8969
mp 8902 1108 8970
intro 8971
dne 8972
mp 8895 8967 8973
intro 8974
mp 8903 8975 1108
mp 8922 1108 8976
intro 8977
gen 8978
mp 8905 8907 8979
intro 8980
dne 8981
subst 8890 192 5 8891 8982
mp 8887 1108 8983
intro 8984
gen 8985
mp 195 8884 8986
intro 8987
dne 8988
intro 8989
gen 8990
gen 8991
mp 263 8882 8992
intro 8993
= 233 167
imp 8995 83
all 8996
imp 8997 83
imp 8998 83
imp 231 8999
imp 9000 83
imp 9001 83
all 9002
imp 9003 83
imp 243 9004
all 9005
= 8896 0
imp 9007 83
all 9008
imp 9009 83
imp 9010 83
imp 8895 9011
imp 9012 83
imp 9013 83
all 9014
imp 9015 83
ind 243
+ 58 0
= 9018 0
imp 9019 83
all 9020
imp 9021 83
imp 9022 83
imp 225 9023
imp 9024 83
spec 9014 0 1108
spec 225 1 1108
mp 225 1108 9027
* 192 0
+ 9029 0
= 9030 0
spec 9020 0 1108
* 6 0
+ 9033 0
= 9034 1
mul0 192
law 9036
add0 9029
law 9038
subst 9035 9029 0 9037 9039
mp 9031 9032 9040
intro 9041
mp 9022 9028 9042
intro 9043
mp 9025 9026 9044
intro 9045
mp 9016 9017 9046
+ 480 5
= 9048 227
imp 9049 83
all 9050
imp 9051 83
imp 9052 83
imp 8911 9053
imp 9054 83
imp 9055 83
all 9056
imp 9057 83
mp 237 1108 1108
intro 9059
intro 9060
mp 239 1108 9061
intro 9062
dne 9063
* 472 1
+ 9065 5
= 9066 469
imp 9067 83
all 9068
imp 9069 83
imp 9070 83
imp 8926 9071
imp 9072 83
imp 9073 83
all 9074
imp 9075 83
= 6 227
imp 9077 83
= 2975 469
imp 9079 83
all 9080
imp 9081 83
+ 480 167
= 9083 227
imp 9084 83
all 9085
imp 9086 83
imp 9087 83
imp 9082 9088
imp 9089 83
spec 9074 6 1108
= 168 469
imp 9092 83
all 9093
imp 9094 83
imp 3748 83
imp 9096 3072
imp 1425 9097
spec 209 6 1108
spec 9098 227 9099
mp 9095 9100 1108
mp 9078 9101 1108
mp 9082 1108 9102
+ 232 6
= 9104 167
spec 9085 1 1108
+ 477 167
= 9107 1
s 233
+ 477 17
s 9110
= 9111 192
refl 9109
law 9113
subst 9112 233 17 1108 9114
addS 232 5
law 9116
subst 9108 9109 167 9115 9117
mp 9105 9106 9118
intro 9119
mp 9087 9103 9120
intro 9121
mp 9090 9091 9122
intro 9123
mp 9076 1108 9124
intro 9125
+ 480 0
= 9127 227
imp 9128 83
all 9129
imp 9130 83
imp 9131 83
imp 4431 9132
imp 9133 83
spec 9074 0 1108
spec 225 111 1108
mp 4431 1108 9136
* 227 192
+ 9138 0
= 9139 167
spec 9129 192 1108
+ 7901 0
= 9142 1
+ 232 227
= 7746 1
+ 64 1
+ 64 167
= 9146 9147
= 1 469
subst 8649 6 227 1108 8651
refl 227
law 9151
subst 9149 227 6 9150 9152
+ 58 6
refl 9154
law 9155
subst 9148 6 227 9153 9156
subst 9145 9104 167 9118 9157
mulS 227 1
law 9159
add0 9138
law 9161
subst 9143 9138 9144 9160 9162
subst 9143 9144 167 9158 9163
mp 9140 9141 9164
intro 9165
mp 9131 9137 9166
intro 9167
mp 9134 9135 9168
intro 9169
mp 9076 1108 9170
intro 9171
mp 9078 9126 9172
intro 9173
dne 9174
mp 9076 1108 9175
intro 9176
gen 9177
mp 236 9064 9178
intro 9179
dne 9180
intro 9181
mp 231 1108 1108
intro 9183
intro 9184
mp 239 1108 9185
intro 9186
dne 9187
mp 231 9182 9188
mp 9058 1108 9189
intro 9190
gen 9191
mp 242 1108 9192
intro 9193
dne 9194
intro 9195
gen 9196
mp 9006 9047 9197
gen 9198
mp 245 8994 9199
intro 9200
gen 8768
mp 226 9201 9202
intro 9203
spec 197 1 1108
mp 191 9205 8743
intro 9206
gen 9207
mp 221 9204 9208
intro 9209
spec 1662 1 1663
spec 2474 5 9211
imp 514 1425
imp 120 9213
spec 209 5 1108
spec 9214 1 9215
mp 107 9216 1108
mp 186 9217 1108
mp 185 9212 9218
mp 203 9219 1108
mp 2388 2389 9220
intro 9221
dne 9222
intro 9223
intro 9224
gen 9225
gen 9226
mp 214 9210 9227
intro 9228
mp 191 9205 1108
spec 973 1 1108
+ 469 5
= 9232 1
= 1 132
refl 134
law 9235
subst 9234 134 17 1108 9236
subst 307 17 134 9237 1762
= 9232 127
+ 51 5817
+ 111 192
+ 126 6
= 1 9242
= 9242 1
+ 111 215
+ 126 1237
= 9246 1
+ 51 112
+ 51 6371
= 9249 215
spec 2840 1 2841
refl 9248
law 9252
subst 9250 112 5817 9251 9253
+ 126 215
+ 51 127
= 9255 9256
+ 471 8
+ 5 1894
= 9258 9259
all 9260
spec 34 111 1108
spec 9261 51 9262
spec 9257 1 9263
subst 9247 9248 9240 9254 9264
= 9242 127
refl 9241
law 9267
subst 9266 192 215 2515 9268
subst 9244 9245 9240 9265 9269
subst 9243 9241 9240 9270 9268
+ 2809 1
+ 2811 5
= 9273 1
+ 2811 1
= 9275 9256
spec 1241 111 1242
spec 9276 1 9277
subst 9274 9248 9240 9254 9278
= 9232 13
refl 492
law 9281
subst 9280 227 2809 2862 9282
subst 9233 9272 9240 9279 9283
subst 9233 9240 9241 9271 9284
subst 9239 192 5 8891 9285
subst 9233 134 17 9238 9286
mp 1559 9231 9287
intro 9288
mp 975 1108 9289
intro 9290
gen 9291
mp 195 9230 9292
intro 9293
dne 9294
mp 1562 1108 9295
intro 9296
= 111 112
subst 9298 0 1 6488 6494
subst 6480 25 5 1108 9299
mp 37 1108 9300
intro 9301
dne 9302
mp 1562 1108 9303
intro 9304
mp 191 9297 9305
intro 9306
dne 9307
mp 1562 1108 9308
intro 9309
gen 9310
mp 106 1108 9311
intro 9312
dne 9313
intro 9314
intro 9315
gen 9316
gen 9317
mp 210 9229 9318
intro 9319
= 8 167
imp 9321 83
all 9322
imp 9323 83
imp 883 9324
all 9325
imp 205 9326
all 9327
imp 96 83
imp 9329 401
all 9330
ind 205
mp 96 1108 1724
intro 9333
dne 9334
intro 9335
gen 9336
mp 9331 9332 9337
= 25 227
imp 9339 83
all 9340
imp 9341 83
= 8 469
imp 9343 83
all 9344
imp 9345 83
spec 174 1 1108
spec 173 17 9347
spec 1923 1 1108
imp 1917 7441
spec 174 17 1108
spec 9350 1 9351
mp 120 9352 1108
subst 1521 192 5 8891 9353
mp 1562 1108 9354
intro 9355
mp 2381 9349 9356
mp 1412 9348 9357
subst 9346 192 5 8891 9358
mp 9342 1108 9359
intro 9360
gen 9361
mp 195 9230 9362
intro 9363
dne 9364
mp 9324 1108 9365
intro 9366
spec 96 6 1108
subst 3077 0 1 6488 9368
mp 9324 1108 9369
intro 9370
mp 191 9367 9371
intro 9372
dne 9373
intro 9374
gen 9375
intro 9376
gen 9377
mp 9328 9338 9378
mp 206 9320 9379
intro 9380
= 192 0
imp 9382 83
= 6 192
imp 9384 83
all 9385
imp 9386 83
imp 9383 9387
imp 197 9388
all 9389
imp 4836 83
= 0 192
imp 9392 83
all 9393
imp 9394 83
imp 9391 9395
ind 197
mp 4836 1108 1768
intro 9398
dne 9399
intro 9400
mp 9396 9397 9401
= 192 192
spec 9385 1 1108
refl 192
law 9405
mp 9403 9404 9406
intro 9407
intro 9408
intro 9409
gen 9410
mp 9390 9402 9411
mp 198 9381 9412
intro 9413
mp 185 9212 1108
spec 109 1 1108
spec 108 5 9416
mp 355 9417 5587
mp 203 9415 9418
mp 2388 2389 9419
intro 9420
intro 9421
gen 9422
gen 9423
mp 189 9414 9424
intro 9425
nz 1
law 9427
+ 5 192
= 9429 2493
+ 1 6
= 9431 1213
= 6 0
imp 9432 9433
+ 1 167
= 9435 13
= 167 5
imp 9436 9437
all 9438
spec 46 192 1108
spec 9439 0 9440
spec 9434 5 9441
+ 17 6
= 9443 1
+ 167 5
= 9445 1
subst 9446 5 2493 6587 1108
+ 51 13
= 1 9445
+ 3681 5
= 9450 1
+ 51 18
= 9452 215
refl 1239
law 9454
subst 9453 8 13 8179 9455
spec 3706 1 3707
subst 9451 1239 9448 9456 9457
= 9445 13
refl 7
law 9460
subst 9459 6 1237 3769 9461
subst 9446 1238 9448 9458 9462
subst 9449 7 9448 9463 9461
+ 5 215
+ 17 1237
= 9466 1
spec 3694 1 3700
subst 9467 1239 9448 9456 9468
= 9443 25
refl 9429
law 9471
subst 9470 192 215 2515 9472
subst 9444 9465 9448 9469 9473
subst 9444 9448 7 9464 9474
subst 9444 7 2493 9447 9475
mp 9430 9442 9476
mp 9382 9428 9477
mp 83 1108 9478
intro 9479
gen 9480
mp 178 1108 9481
intro 9482
dne 9483
intro 9484
gen 9485
mp 181 9426 9486
intro 9487
spec 1655 1 1108
+ 227 5
= 9490 192
subst 327 5 25 6466 2240
= 9490 1
+ 51 42
s 25
s 134
= 1 9496
= 9496 1
+ 42 51
+ 623 51
= 9500 1
+ 1 3681
= 9465 1239
spec 34 1 1108
spec 33 51 9504
spec 9503 17 9505
+ 1 3752
+ 5 2838
= 9508 8
spec 5818 51 5819
refl 9507
law 9511
subst 9509 3752 3681 9510 9512
= 6256 3696
spec 23 1 1108
spec 22 17 9515
spec 9514 51 9516
subst 9501 9507 9502 9513 9517
subst 9501 9502 9494 9506 9518
s 42
= 1 9500
+ 42 0
s 9522
+ 623 0
s 9524
= 9525 192
add0 42
law 9527
refl 9523
law 9529
subst 9526 9522 42 9528 9530
addS 42 0
law 9532
subst 9501 9523 9520 9531 9533
refl 9499
law 9535
subst 9521 9499 9520 9534 9536
= 9496 192
refl 9495
law 9539
subst 9538 25 42 5820 9540
subst 9498 9520 9499 9537 9541
subst 9498 9499 9494 9519 9542
subst 9497 9495 9494 9543 9540
+ 2809 5
= 9545 1
+ 51 134
= 9547 215
refl 3693
law 9549
subst 9548 25 42 5820 9550
= 9272 9248
spec 1241 17 1242
spec 9552 1 9553
subst 9546 3693 9494 9551 9554
= 9490 13
= 227 1
= 1 2838
= 2838 1
= 2847 192
refl 3756
law 9561
subst 9560 3755 17 5607 9562
addS 17 0
law 9564
subst 9559 3756 167 9563 9565
refl 3752
law 9567
subst 9558 3752 167 9566 9568
subst 9557 3752 3681 9510 9569
refl 168
law 9571
subst 9556 167 3681 9570 9572
subst 9493 3705 9494 9555 9573
subst 9493 9494 9495 9544 9574
subst 9491 25 5 9492 9575
mp 169 9489 9576
intro 9577
mp 1657 1108 9578
intro 9579
gen 9580
mp 106 1108 9581
intro 9582
dne 9583
intro 9584
gen 9585
gen 9586
mp 175 9488 9587
intro 9588
spec 129 1 1108
+ 112 5
= 9591 18
= 6778 112
= 6371 111
imp 9593 9594
= 6379 8
= 6378 5
imp 9596 9597
all 9598
spec 40 112 1108
spec 9599 17 9600
spec 9595 5 9601
+ 6371 17
= 9603 1
+ 1 623
+ 132 5
= 1 9606
= 9606 1
+ 561 5
= 9609 1
+ 5 5817
spec 3698 1 3699
spec 32 111 9612
+ 17 6371
= 9614 25
refl 3696
law 9616
subst 9615 112 5817 9251 9617
+ 17 127
= 6265 9619
spec 3802 111 3803
spec 9620 1 9621
subst 9610 3696 9611 9618 9622
subst 9610 9611 9605 9613 9623
= 9606 13
refl 158
law 9626
subst 9625 134 623 6110 9627
subst 9608 6256 9605 9624 9628
subst 9607 158 9605 9629 9627
+ 5817 5
+ 6161 17
= 9632 1
+ 1 134
+ 5 132
= 9635 8
refl 9634
law 9637
subst 9636 134 623 6110 9638
+ 6161 1
= 9640 6761
spec 22 111 9515
spec 9641 5 9642
subst 9633 9634 9605 9639 9643
= 9603 42
refl 9591
law 9646
subst 9645 112 5817 9251 9647
subst 9604 9631 9605 9644 9648
subst 9604 9605 158 9630 9649
subst 9604 158 18 1108 9650
mp 9592 9602 9651
mp 113 9590 9652
intro 9653
mp 131 1108 9654
intro 9655
gen 9656
mp 161 1108 9657
intro 9658
dne 9659
intro 9660
gen 9661
gen 9662
gen 9663
mp 166 9589 9664
intro 9665
= 2749 145
imp 9667 83
all 9668
imp 9669 83
= 2761 2588
imp 9671 83
all 9672
imp 9673 83
+ 2656 444
+ 2588 9675
= 9676 145
spec 9672 9675 1108
+ 2661 64
+ 2607 9679
= 9680 6672
= 1 6388
refl 6380
law 9683
subst 9682 6380 126 1108 9684
subst 3476 126 6380 9685 7590
* 6388 5
+ 2661 9687
+ 2607 9688
* 6388 1
= 9689 9690
= 1 6371
refl 112
law 9693
subst 9692 112 17 1108 9694
subst 307 17 112 9695 1762
= 9689 1
* 111 471
+ 2656 9698
+ 6745 9699
+ 64 9700
* 6380 112
* 6388 6371
= 1 9703
= 9703 1
* 6168 5817
+ 17 728
* 9707 6161
= 9708 1
+ 64 2656
+ 6745 9698
+ 9710 9711
+ 1731 2661
* 126 728
+ 6751 9714
+ 9713 9715
= 9716 1
+ 2656 9711
+ 64 9718
+ 2661 9715
+ 1731 9720
+ 1731 1
= 9721 9722
+ 2661 6756
+ 6751 2662
= 9724 9725
+ 9698 8
+ 9698 1
+ 5 9728
= 9727 9729
all 9730
spec 34 2656 1108
spec 9731 6745 9732
spec 9726 9698 9733
refl 9719
law 9735
subst 9723 9718 9700 9734 9736
+ 9713 1
+ 1731 2662
= 9738 9739
* 17 111
+ 9741 5
+ 9742 1
+ 9741 8
= 9743 9744
all 9745
spec 23 64 1108
spec 9746 2656 9747
spec 9740 9711 9748
subst 9717 9719 9701 9737 9749
* 5 5817
* 471 5817
+ 9751 9752
* 17 6161
* 728 6161
+ 9754 9755
= 9756 1
+ 9710 9752
+ 9713 9755
= 9759 9738
= 9755 1
+ 565 2588
+ 729 2607
= 9763 1
+ 6745 2588
+ 6751 2607
= 9766 6756
spec 6788 111 6789
refl 9765
law 9769
subst 9767 2588 9698 9768 9770
+ 1 2607
= 9763 9772
refl 9762
law 9774
subst 9773 565 6745 6790 9775
subst 9764 9765 9711 9771 9776
* 728 8
+ 729 731
= 9778 9779
spec 8468 1 8469
spec 9780 111 9781
subst 9761 9762 9711 9777 9782
refl 9758
law 9784
subst 9760 9752 9711 9783 9785
+ 1 9755
= 9756 9787
= 9754 1
+ 59 2656
+ 69 2661
= 9791 2663
refl 9790
law 9793
subst 9792 59 64 1737 9794
* 111 8
+ 147 309
= 9796 9797
all 9798
spec 74 5 1108
spec 9799 1 9800
spec 72 111 9801
subst 9789 9790 9710 9795 9802
refl 9753
law 9804
subst 9788 9751 9710 9803 9805
subst 9757 9758 9712 9786 9806
* 9707 1
+ 70 731
= 9808 9809
* 134 1
+ 309 59
= 9811 9812
all 9813
spec 80 5 1108
spec 9814 471 9815
spec 9810 5817 9816
subst 9709 9753 9712 9807 9817
subst 9709 9712 9701 9750 9818
* 6168 112
* 9707 6371
= 9821 9808
refl 9820
law 9823
subst 9822 112 5817 9251 9824
* 1 6371
= 9703 9826
spec 5890 5 5891
refl 9702
law 9829
subst 9827 6380 6168 9828 9830
subst 9705 9820 9706 9825 9831
subst 9705 9706 9701 9819 9832
subst 9704 9702 9701 9833 9830
+ 6745 2656
+ 64 9835
+ 9698 9836
+ 6751 2661
+ 1731 9838
+ 9714 9839
= 9840 1
+ 9698 9835
+ 64 9842
+ 9714 9838
+ 1731 9844
= 9845 9722
= 9844 1
+ 9698 2656
+ 6745 9848
+ 9714 2661
+ 6751 9850
= 9851 6756
+ 9714 1
+ 1 9714
= 9853 9854
spec 15 9698 1108
spec 9855 2656 9856
refl 9849
law 9858
subst 9852 9848 9699 9857 9859
+ 9714 6756
+ 6751 9853
= 9861 9862
* 471 2776
+ 9864 8
+ 9864 1
+ 5 9866
= 9865 9867
all 9868
spec 34 9698 1108
spec 9869 6745 9870
spec 9863 2656 9871
subst 9847 9849 9700 9860 9872
refl 9843
law 9874
subst 9846 9842 9700 9873 9875
+ 9714 9722
+ 1731 9853
= 9877 9878
spec 9869 64 9870
spec 9879 9835 9880
subst 9841 9843 9701 9876 9881
* 6380 1
+ 2656 9883
+ 9698 9884
+ 9714 9688
= 9886 9853
= 9688 1
+ 64 6745
+ 2656 9889
+ 1731 6751
+ 2661 9891
= 9892 1
+ 2656 6745
+ 64 9894
+ 2661 6751
+ 1731 9896
= 9897 9722
spec 2664 6745 2665
refl 9895
law 9900
subst 9898 9894 9835 9899 9901
+ 2661 9722
= 9903 9739
spec 9731 64 9732
spec 9904 6745 9905
subst 9893 9895 9836 9902 9906
= 9688 2662
= 9687 1
* 6168 1
* 9707 5
= 9911 1
+ 59 565
+ 69 729
= 9914 1
+ 64 565
+ 1731 729
= 9917 9722
refl 9916
law 9919
subst 9918 565 6745 6790 9920
= 9914 8437
refl 9913
law 9923
subst 9922 59 64 1737 9924
subst 9915 9916 9889 9921 9925
spec 9810 1 9816
subst 9912 9913 9889 9926 9927
= 9687 64
refl 9883
law 9930
subst 9929 6380 6168 9828 9931
subst 9909 9910 9889 9928 9932
refl 9884
law 9934
subst 9908 9883 9889 9933 9935
subst 9888 9890 9836 9907 9936
refl 9885
law 9938
subst 9887 9884 9836 9937 9939
+ 1 9688
= 9689 9941
+ 2588 9884
refl 9943
law 9944
subst 9942 2588 9698 9768 9945
subst 9697 9885 9837 9940 9946
subst 9697 9837 9701 9882 9947
subst 9697 9701 9702 9834 9948
subst 9691 112 17 9696 9949
subst 9681 6380 126 9686 9950
mp 9677 9678 9951
intro 9952
mp 9674 1108 9953
intro 9954
gen 9955
mp 115 1108 9956
intro 9957
dne 9958
mp 9670 1108 9959
intro 9960
gen 9961
mp 130 1108 9962
intro 9963
dne 9964
intro 9965
intro 9966
gen 9967
gen 9968
gen 9969
gen 9970
mp 157 9666 9971
intro 9972
+ 471 111
+ 9974 1
= 9975 132
imp 9976 83
all 9977
imp 9978 83
+ 728 126
+ 9980 1
= 9981 9974
imp 9982 83
all 9983
imp 9984 83
+ 9974 8
= 9986 132
spec 9983 8 1108
+ 9980 18
= 9989 5817
= 9989 6389
= 9989 1
+ 5 6710
+ 1 9993
+ 6380 112
+ 6388 6371
= 1 9996
= 9996 1
+ 6168 5817
+ 9707 6161
= 10000 1
+ 1 6710
+ 5 10002
spec 32 6710 9612
+ 471 5817
+ 5 10005
+ 728 6161
+ 17 10007
= 10008 25
= 10007 1
+ 1 9974
+ 5 9980
= 10012 8
spec 5890 111 5891
refl 10011
law 10015
subst 10013 9974 6710 10014 10016
+ 2776 8
+ 5 6020
= 10018 10019
all 10020
spec 34 471 1108
spec 10021 1 10022
spec 5774 111 10023
subst 10010 10011 10002 10017 10024
refl 10006
law 10026
subst 10009 10005 10002 10025 10027
+ 9707 1
+ 17 2012
= 10029 10030
spec 3802 471 3803
spec 10031 5817 10032
subst 10001 10006 10003 10028 10033
subst 10001 10003 9994 10004 10034
+ 6168 112
+ 9707 6371
= 10037 10029
refl 10036
law 10039
subst 10038 112 5817 9251 10040
+ 1 6371
= 9996 10042
refl 9995
law 10044
subst 10043 6380 6168 9828 10045
subst 9998 10036 9999 10041 10046
subst 9998 9999 9994 10035 10047
subst 9997 9995 9994 10048 10045
+ 6710 13
+ 6720 6236
= 10051 1
+ 1 6168
+ 111 10053
+ 5 9707
+ 126 10055
= 10056 1
+ 111 6168
+ 1 10058
+ 126 9707
+ 5 10060
= 10061 8
+ 126 25
= 10063 9619
spec 9261 5 9262
spec 10064 471 10065
refl 10059
law 10067
subst 10062 10058 9993 10066 10068
spec 9261 1 9262
spec 6762 6168 10070
subst 10057 10059 9994 10069 10071
+ 471 13
+ 111 10073
+ 728 6236
+ 126 10075
= 10076 127
= 10075 1
+ 1 6380
+ 5 6388
= 10080 8
refl 10079
law 10082
subst 10081 6380 6168 9828 10083
spec 5774 5 10023
subst 10078 10079 10053 10084 10085
refl 10074
law 10087
subst 10077 10073 10053 10086 10088
+ 6720 1
+ 126 2012
= 10090 10091
= 8224 9258
all 10093
spec 23 111 1108
spec 10094 471 10095
spec 10092 13 10096
subst 10052 10074 10054 10089 10097
subst 10052 10054 9994 10072 10098
+ 6710 8
+ 6720 18
= 10101 10090
refl 10100
law 10103
subst 10102 8 13 8179 10104
+ 1 18
= 9989 10106
refl 9986
law 10108
subst 10107 9974 6710 10014 10109
subst 9992 10100 10050 10105 10110
subst 9992 10050 9994 10099 10111
subst 9992 9994 9995 10049 10112
subst 9991 112 17 9696 10113
subst 9990 6380 126 9686 10114
mp 9987 9988 10115
intro 10116
mp 9985 1108 10117
intro 10118
gen 10119
mp 115 1108 10120
intro 10121
dne 10122
mp 9979 1108 10123
intro 10124
gen 10125
mp 130 1108 10126
intro 10127
dne 10128
intro 10129
intro 10130
gen 10131
gen 10132
gen 10133
gen 10134
mp 144 9973 10135
intro 10136
= 6760 17
spec 1896 8 1108
+ 471 18
= 10140 1
= 10140 13
= 1 6378
refl 6371
law 10144
subst 10143 6371 111 1108 10145
refl 111
law 10147
subst 3448 111 6371 10146 10148
+ 1 6161
+ 6378 5
= 1 10151
= 10151 1
+ 6277 5
= 10154 1
+ 5 2839
spec 32 126 9612
+ 17 6380
= 10158 25
spec 5763 1 5764
refl 6761
law 10161
subst 10159 127 2839 10160 10162
+ 17 1894
= 6278 10164
spec 3802 126 3803
spec 10165 1 10166
subst 10155 6761 10156 10163 10167
subst 10155 10156 10150 10157 10168
= 10151 13
spec 5763 5 5764
refl 6778
law 10172
subst 10170 6371 6161 10171 10173
subst 10153 9640 10150 10169 10174
subst 10152 6778 10150 10175 10173
+ 126 13
+ 471 6236
= 10178 1
+ 5 6378
= 10180 8
refl 10042
law 10182
subst 10181 6371 6161 10171 10183
spec 5775 1 5776
spec 9260 5 10185
subst 10179 10042 10150 10184 10186
= 10140 1894
refl 6760
law 10189
subst 10188 8 13 8179 10190
subst 10141 10177 10150 10187 10191
subst 10141 10150 6778 10176 10192
subst 10142 6371 111 10149 10193
subst 10141 112 17 9696 10194
mp 10138 10139 10195
intro 10196
mp 1898 1108 10197
intro 10198
gen 10199
mp 115 1108 10200
intro 10201
dne 10202
mp 6312 1108 10203
intro 10204
gen 10205
mp 115 1108 10206
intro 10207
dne 10208
intro 10209
intro 10210
gen 10211
gen 10212
gen 10213
mp 125 10137 10214
intro 10215
= 2493 1
spec 105 0 1108
= 3755 1
subst 10219 5 1 1108 3759
mp 10217 10218 10220
intro 10221
intro 10222
gen 10223
gen 10224
mp 110 10216 10225
intro 10226
= 1326 192
spec 99 51 1108
= 1 6
subst 10230 192 215 2515 9406
subst 2491 215 192 10231 2488
mp 10228 10229 10232
intro 10233
gen 10234
mp 102 10227 10235
intro 10236
spec 94 1 1108
mp 3 10238 7275
intro 10239
gen 10240
mp 97 10237 10241
intro 10242
= 1213 1
spec 89 0 1108
mp 10244 10245 2497
intro 10246
gen 10247
mp 92 10243 10248
intro 10249
* 1 0
= 10251 0
spec 84 0 1108
mul0 1
law 10254
mp 10252 10253 10255
intro 10256
gen 10257
mp 87 10250 10258
intro 10259
* 596 5
= 10261 1
* 1 18
* 5 596
= 10264 1
+ 1734 64
+ 2656 1731
= 10267 1
+ 70 64
+ 147 1731
= 10270 6936
spec 66 1 1108
spec 65 5 10272
refl 10269
law 10274
subst 10271 64 59 10273 10275
+ 1 1731
= 10267 10277
spec 65 17 10272
refl 10266
law 10280
subst 10278 1734 70 10279 10281
subst 10268 10269 77 10276 10282
* 5 112
+ 2656 59
= 10284 10285
spec 73 17 3178
spec 10286 5 10287
subst 10265 10266 77 10283 10288
* 596 1
* 1 596
= 10290 10291
spec 66 18 1108
spec 10292 1 10293
subst 10262 10263 77 10289 10294
gen 10295
gen 10296
gen 10297
mp 81 10260 10298
intro 10299
* 17 9429
* 17 192
+ 69 10302
= 10301 10303
imp 72 10304
all 10305
* 5 1213
+ 59 4889
= 10307 10308
ind 72
* 17 2493
= 10311 1
= 69 1
+ 59 0
+ 69 0
= 10315 250
= 1 4893
refl 4889
law 10318
subst 10317 4889 0 4898 10319
refl 10314
law 10321
subst 10316 0 4889 10320 10322
= 1 10315
add0 59
law 10325
subst 10324 10314 59 10326 10322
subst 10313 10314 10308 10323 10327
= 10311 70
refl 10307
law 10330
subst 10329 1213 1 2497 10331
subst 10312 59 10308 10328 10332
mp 10309 10310 10333
* 111 9443
= 10335 1
* 17 9
s 18
* 111 10338
= 10339 1
+ 68 17
* 111 18
+ 10342 111
= 10343 1
+ 71 17
+ 275 147
+ 10346 111
= 10347 1
+ 70 17
+ 69 10349
+ 147 111
+ 275 10351
= 10352 276
* 111 6
= 1 10354
mulS 17 1
law 10356
refl 10302
law 10358
subst 10355 10302 10349 10357 10359
refl 10350
law 10361
subst 10353 10349 10302 10360 10362
+ 10346 1
+ 275 6936
= 10364 10365
+ 7319 1
+ 497 8
= 10367 10368
all 10369
spec 23 69 1108
spec 10370 70 10371
spec 10366 17 10372
subst 10348 10350 10303 10363 10373
= 10343 5817
refl 10341
law 10376
subst 10375 68 71 1108 10377
subst 10344 10345 10303 10374 10378
mulS 17 8
law 10380
subst 10340 10341 10303 10379 10381
= 10335 309
addS 5 1
law 10384
refl 10301
law 10386
subst 10383 9429 9 10385 10387
subst 10336 10337 10303 10382 10388
intro 10389
gen 10390
mp 10306 10334 10391
gen 10392
gen 10393
mp 75 10300 10394
intro 10395
* 5 192
* 192 5
= 10397 10398
imp 65 10399
all 10400
= 10251 48
ind 65
= 4889 1
subst 2321 48 0 2320 2323
subst 10404 0 48 10405 10255
mp 10402 10403 10406
* 17 6
= 10408 1
+ 59 5
+ 69 17
= 10411 1
+ 64 5
* 6 17
= 1 10414
spec 62 1 1108
spec 61 5 10416
refl 10398
law 10418
subst 10415 10398 10413 10417 10419
= 10411 42
refl 10410
law 10422
subst 10421 59 64 1108 10423
subst 10412 10413 10398 10420 10424
mulS 5 1
law 10426
subst 10409 10410 10398 10425 10427
intro 10428
gen 10429
mp 10401 10407 10430
gen 10431
mp 67 10396 10432
intro 10433
* 6 192
+ 10397 192
= 10435 10436
imp 61 10437
all 10438
+ 10251 0
= 9029 10440
ind 61
= 9033 1
= 1 4890
add0 10251
law 10445
refl 10440
law 10447
subst 10444 10440 10251 10446 10448
= 1 4889
refl 10251
law 10451
subst 10450 10251 0 10255 10452
subst 1718 10251 10440 10449 10453
subst 10443 0 10440 10454 9037
mp 10441 10442 10455
* 167 6
= 10457 1
+ 7482 167
= 10459 1
+ 60 6
+ 69 5
+ 10462 167
= 10463 1
+ 60 5
s 10465
+ 10462 17
s 10467
= 10468 1
+ 10410 1
s 10470
+ 10411 5
s 10472
= 10473 1
+ 10410 192
+ 10411 6
= 10476 9431
= 1 10408
refl 10397
law 10479
subst 10478 10397 10410 10427 10480
refl 10475
law 10482
subst 10477 10410 10397 10481 10483
= 1 10476
addS 10410 1
law 10486
subst 10485 10475 10471 10487 10483
subst 10474 10475 10436 10484 10488
= 10468 192
+ 10462 1
+ 250 5
= 10491 10492
+ 7273 1
+ 276 5
= 10494 10495
all 10496
spec 29 59 1108
spec 10497 1 10498
spec 10493 5 10499
refl 10466
law 10501
subst 10490 10465 10470 10500 10502
subst 10469 10471 10436 10489 10503
addS 60 5
law 10505
subst 10464 10466 10436 10504 10506
= 10459 9435
subst 10508 58 60 1108 9156
subst 10460 10461 10436 10507 10509
mulS 6 1
law 10511
subst 10458 9154 10436 10510 10512
intro 10513
gen 10514
mp 10439 10456 10515
gen 10516
mp 63 10434 10517
intro 10518
* 51 192
= 10520 192
imp 56 10521
all 10522
* 51 0
= 10524 0
ind 56
mul0 51
law 10527
mp 10525 10526 10528
* 51 6
= 10530 1
+ 55 51
+ 1269 51
= 10533 1
+ 55 0
s 10535
+ 1269 0
s 10537
= 10538 1
subst 2507 55 1 1108 2510
= 10538 192
add0 55
law 10542
refl 10536
law 10544
subst 10541 10535 55 10543 10545
subst 10539 2476 192 10540 10546
addS 55 0
law 10548
subst 10534 10536 192 10547 10549
mulS 51 1
law 10551
subst 10531 10532 192 10550 10552
intro 10553
gen 10554
mp 10523 10529 10555
mp 57 10519 10556
intro 10557
= 3167 1
+ 10251 1
+ 4889 5
= 10561 1
= 10561 13
refl 10560
law 10564
subst 10563 10251 0 10255 10565
subst 10562 2 1 7275 10566
mulS 1 0
law 10568
subst 10559 10560 1 10567 10569
gen 10570
mp 54 10558 10571
intro 10572
* 0 192
= 10574 0
imp 49 10575
all 10576
= 869 0
ind 49
mp 10578 10579 3324
* 0 6
= 10581 1
+ 48 0
+ 675 0
= 10584 1
add0 48
law 10586
subst 10585 48 0 1108 10587
mulS 0 1
law 10589
subst 10582 10583 0 10588 10590
intro 10591
gen 10592
mp 10577 10580 10593
mp 50 10573 10594
intro 10595
= 112 25
imp 10597 4925
= 127 8
imp 10599 5000
all 10600
spec 40 17 1108
spec 10601 5 10602
spec 10598 1 10603
= 623 1
spec 14 5 2487
subst 10605 13 8 10606 1108
subst 6473 42 8 10607 5820
mp 36 10604 10608
intro 10609
gen 10610
gen 10611
gen 10612
mp 47 10596 10613
intro 10614
+ 17 192
= 10616 9429
imp 10617 37
imp 38 10618
all 10619
= 2493 1213
imp 10621 103
ind 38
subst 10219 1213 1 2497 1108
subst 513 2493 1 10624 6587
intro 10625
mp 10622 10623 10626
= 9495 9
inj 25 8
law 10629
+ 111 6
= 10631 1
subst 10632 9429 9 10385 1108
= 1 10631
addS 17 1
law 10635
refl 10616
law 10637
subst 10634 10616 9495 10636 10638
subst 9498 10616 9 10633 10639
mp 10628 10630 10640
mp 36 1108 10641
intro 10642
intro 10643
gen 10644
mp 10620 10627 10645
gen 10646
gen 10647
mp 41 10615 10648
intro 10649
+ 111 18
= 10651 1
+ 596 5
= 10653 1
+ 6236 1
+ 17 112
= 613 10656
spec 3802 17 3803
spec 10657 1 10658
= 10653 13
refl 19
law 10661
subst 10660 18 6236 6242 10662
subst 10654 10655 31 10659 10663
= 1 10653
+ 596 1
+ 111 25
= 10666 10667
spec 6780 5 6781
spec 10668 1 10669
subst 10665 19 20 10670 10662
subst 10652 19 31 10664 10671
gen 10672
gen 10673
gen 10674
mp 35 10650 10675
intro 10676
+ 17 13
+ 134 17
= 1 10679
spec 6780 1 6781
spec 3801 5 10681
refl 26
law 10683
subst 10680 26 10678 10682 10684
= 10651 112
refl 20
law 10687
subst 10686 8 13 8179 10688
subst 10652 10678 26 10685 10689
subst 10654 20 26 10690 10670
gen 10691
gen 10692
gen 10693
mp 30 10677 10694
intro 10695
+ 18 192
+ 17 9429
= 10697 10698
imp 21 10699
all 10700
+ 8 0
+ 5 1213
= 10702 10703
ind 21
+ 18 0
= 10706 1
= 18 25
= 1 2493
refl 1213
law 10710
subst 10709 1213 1 2497 10711
subst 10708 1 1213 10712 6589
add0 8
law 10714
subst 10707 8 10703 10713 10715
mp 10704 10705 10716
+ 596 6
= 10718 1
s 19
s 10653
= 10721 1
s 20
s 10651
= 10724 1
+ 17 9
+ 111 10338
= 10727 112
= 1 9443
subst 10729 9429 9 10385 9472
refl 10726
law 10731
subst 10728 9 9429 10730 10732
= 1 10727
addS 17 8
law 10735
subst 10734 10726 10723 10736 10732
subst 10725 10726 10698 10733 10737
= 10721 192
refl 10720
law 10740
subst 10739 19 20 1108 10741
subst 10722 10723 10698 10738 10742
addS 18 1
law 10744
subst 10719 10720 10698 10743 10745
intro 10746
gen 10747
mp 10701 10717 10748
gen 10749
gen 10750
mp 24 10696 10751
intro 10752
+ 192 5
= 9429 10754
imp 14 10755
all 10756
= 1213 2
ind 14
= 1 8214
refl 2
law 10761
subst 10760 2 1 7275 10762
subst 10217 1 2 10763 2497
mp 10758 10759 10764
= 10338 1
s 13
+ 6 17
= 1 10768
spec 11 1 1108
spec 10 5 10770
refl 10754
law 10772
subst 10769 10754 10767 10771 10773
= 10338 192
refl 9
law 10776
subst 10775 8 13 1108 10777
subst 10766 10767 10754 10774 10778
subst 9444 9 10754 10779 10385
intro 10780
gen 10781
mp 10757 10765 10782
gen 10783
mp 16 10753 10784
intro 10785
+ 6 192
s 9429
= 10787 10788
imp 10 10789
all 10790
+ 192 0
= 10792 2492
ind 10
+ 6 0
= 10795 1
subst 9384 1 1213 10712 9406
add0 192
law 10798
subst 10796 192 2492 10797 10799
mp 10793 10794 10800
+ 167 6
= 10802 1
s 7
s 9445
= 10805 1
s 9
s 10338
= 10808 192
refl 10807
law 10810
subst 10809 9 9429 10730 10811
= 10805 192
refl 10804
law 10814
subst 10813 7 9 1108 10815
subst 10806 10807 10788 10812 10816
addS 6 1
law 10818
subst 10803 10804 10788 10817 10819
intro 10820
gen 10821
mp 10791 10801 10822
gen 10823
mp 12 10786 10824
intro 10825
+ 0 192
= 10827 192
imp 3 10828
all 10829
= 3319 0
ind 3
mp 10831 10832 3321
+ 0 6
= 10834 1
s 2
s 8214
= 10837 192
refl 10836
law 10839
subst 10838 2 1 1108 10840
addS 0 1
law 10842
subst 10835 10836 192 10841 10843
intro 10844
gen 10845
mp 10830 10833 10846
mp 4 10826 10847"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 12
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 12 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))))) :=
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
